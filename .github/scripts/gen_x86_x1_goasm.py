#!/usr/bin/env python3
"""Generates keccak256_x1_amd64.s, the Go assembly copy of the x86_x1 kernel.

Builds without cgo cannot link the C library, so on amd64 they get the
single-node kernel (src/keccak256_x86_x1.S: one node in the general
registers, BMI1 andn and BMI2 rorx) as Go assembly. The kernel is not
written twice: this script assembles the .S, disassembles the object and
rewrites every instruction in Go's syntax, so the Go copy is the same
instruction sequence as the kernel the C library ships.

    .github/scripts/gen_x86_x1_goasm.py          # rewrite keccak256_x1_amd64.s
    .github/scripts/gen_x86_x1_goasm.py --check  # fail if it is out of date

Needs a GCC-compatible compiler ($CC, default cc) and objdump for x86-64.

What differs from the C kernel is the frame only: Go's assembler allocates
the 440 bytes and saves BP, so the kernel's pushes, pops and stack pointer
arithmetic are dropped (Go's ABI0 has no other callee-saved register), and
the arguments come from the Go frame instead of rdi, rsi, rdx. The round
constants are emitted as a read-only table from the object's .rodata.
"""
import os
import re
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
SRC = os.path.join(ROOT, "src", "keccak256_x86_x1.S")
OUT = os.path.join(ROOT, "keccak256_x1_amd64.s")
FUNC = "keccaktree_keccak256_x86_x1"
BUILD_TAG = "amd64 && !(cgo && (linux || windows))"

REG = {
    "rax": "AX", "rbx": "BX", "rcx": "CX", "rdx": "DX", "rsi": "SI", "rdi": "DI",
    "rbp": "BP", "rsp": "SP",
    **{"r%d" % i: "R%d" % i for i in range(8, 16)},
}
JCC = {"je": "JEQ", "jne": "JNE", "jb": "JCS", "jae": "JCC", "jbe": "JLS", "ja": "JHI", "jmp": "JMP"}
MEM = re.compile(r"^QWORD PTR \[(\w+)(?:\+0x([0-9a-f]+))?\]$")


def run(*cmd):
    return subprocess.run(cmd, check=True, capture_output=True, text=True).stdout


def imm(s):
    return "$%d" % int(s, 16) if s.startswith("0x") else "$%d" % int(s)


def operand(op, reloc):
    """One Intel-syntax operand in Go syntax."""
    if op in REG:
        return REG[op]
    if "[rip+0x0]" in op:
        if reloc is None:
            raise ValueError("rip-relative operand without relocation: " + op)
        return "keccakX1Const<>+%d(SB)" % reloc
    m = MEM.match(op)
    if m:
        off = int(m.group(2), 16) if m.group(2) else 0
        return "%d(%s)" % (off, REG[m.group(1)])
    if re.match(r"^(0x[0-9a-f]+|\d+)$", op):
        return imm(op)
    raise ValueError("unknown operand: " + op)


def translate(mn, ops, reloc):
    """One instruction; None for the frame instructions Go's prologue replaces."""
    if mn in ("push", "pop"):
        return None
    if mn in ("sub", "add") and ops[0] == "rsp":
        return None
    if mn == "ret":
        return "RET"
    if mn == "lea":
        if "[rip+0x0]" not in ops[1]:
            raise ValueError("lea of a non rip-relative address")
        return "LEAQ keccakX1Const<>+%d(SB), %s" % (reloc, REG[ops[0]])
    o = [operand(x, reloc) for x in ops]
    if mn in ("mov", "xor", "add", "sub", "test", "btc"):
        # Intel: op dst, src; Go: OP src, dst
        return "%sQ %s, %s" % (mn.upper(), o[1], o[0])
    if mn == "cmp":
        # Go keeps Intel's operand order for CMP
        return "CMPQ %s, %s" % (o[0], o[1])
    if mn == "dec":
        return "DECQ %s" % o[0]
    if mn == "rorx":
        # Intel: rorx dst, src, imm; Go: RORXQ $imm, src, dst
        return "RORXQ %s, %s, %s" % (o[2], o[1], o[0])
    if mn == "andn":
        # Intel: andn dst, a, b (dst = ~a & b); Go: ANDNQ b, a, dst
        return "ANDNQ %s, %s, %s" % (o[2], o[1], o[0])
    raise ValueError("unknown instruction: %s %s" % (mn, ", ".join(ops)))


def generate():
    cc = os.environ.get("CC", "cc")
    with tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR")) as tmp:
        obj = os.path.join(tmp, "x1.o")
        run(cc, "-c", SRC, "-o", obj)
        dis = run("objdump", "-dr", "-M", "intel", "--no-show-raw-insn", obj)
        rodata = os.path.join(tmp, "rodata.bin")
        run("objcopy", "-O", "binary", "--only-section=.rodata", obj, rodata)
        with open(rodata, "rb") as f:
            consts = f.read()

    insns = []  # [addr, mnemonic, operands, reloc]
    frame = None
    for line in dis.splitlines():
        m = re.match(r"^\s+([0-9a-f]+):\s+R_X86_64_PC32\s+\.rodata([+-]0x[0-9a-f]+)?$", line)
        if m:
            insns[-1][3] = int(m.group(2) or "0", 16) + 4
            continue
        m = re.match(r"^\s+([0-9a-f]+):\t(\w+)\s*(.*)$", line)
        if not m:
            continue
        ops = re.sub(r"\s+#.*$", "", m.group(3)).strip()
        ops = re.sub(r"\s*<[^>]*>$", "", ops)
        ops = [x.strip() for x in ops.split(",")] if ops else []
        insns.append([int(m.group(1), 16), m.group(2), ops, None])
        if m.group(2) == "sub" and ops[0] == "rsp":
            frame = int(ops[1], 16)
    if frame is None or not insns:
        raise SystemExit("no frame found in the disassembly of " + SRC)

    targets = sorted({int(i[2][0], 16) for i in insns if i[1] in JCC})
    label = {t: "l%d" % n for n, t in enumerate(targets)}

    out = []
    w = out.append
    w("// Code generated by .github/scripts/gen_x86_x1_goasm.py from src/keccak256_x86_x1.S. DO NOT EDIT.")
    w("")
    w("//go:build " + BUILD_TAG)
    w("")
    w("// The x86_x1 kernel (one node in the general registers, BMI1 andn and BMI2")
    w("// rorx) for builds that do not link the C library: the instruction sequence")
    w("// of src/keccak256_x86_x1.S in Go syntax. Go's frame replaces the kernel's")
    w("// own (%d bytes; BP is saved by the assembler), the arguments are loaded" % frame)
    w("// into the registers the kernel expects.")
    w("")
    w('#include "textflag.h"')
    w("")
    w("// the round constants, then 1 and 1<<63 (the kernel's .rodata)")
    for off in range(0, len(consts) - len(consts) % 8, 8):
        w("DATA keccakX1Const<>+%d(SB)/8, $0x%016x" % (off, int.from_bytes(consts[off:off + 8], "little")))
    w("GLOBL keccakX1Const<>(SB), RODATA|NOPTR, $%d" % (len(consts) - len(consts) % 8))
    w("")
    w("// func keccak256X1(output *byte, input *byte, count uint64)")
    w("TEXT ·keccak256X1(SB), 0, $%d-24" % frame)
    w("\tMOVQ output+0(FP), DI")
    w("\tMOVQ input+8(FP), SI")
    w("\tMOVQ count+16(FP), DX")
    for addr, mn, ops, reloc in insns:
        if addr in label:
            w("")
            w(label[addr] + ":")
        if mn in JCC:
            w("\t%s %s" % (JCC[mn], label[int(ops[0], 16)]))
            continue
        t = translate(mn, ops, reloc)
        if t is not None:
            w("\t" + t)
    return "\n".join(out) + "\n"


def main():
    text = generate()
    if "--check" in sys.argv[1:]:
        with open(OUT) as f:
            if f.read() != text:
                raise SystemExit(os.path.relpath(OUT, ROOT) + " is out of date: run " + sys.argv[0])
        return
    with open(OUT, "w") as f:
        f.write(text)


if __name__ == "__main__":
    main()
