#!/bin/bash
# Negative tests: asm2lean.py must refuse instruction uses outside the model's domain.
HERE=$(cd "$(dirname "$0")" && pwd); T=$(mktemp -d); fail=0
t() { # name, expected error substring, asm body
  printf '.intel_syntax noprefix\n.text\n.globl f\nf:\n%b\n' "$3" > $T/t.S
  gcc -c $T/t.S -o $T/t.o 2>$T/as.err || { echo "ASM FAIL $1: $(cat $T/as.err)"; fail=1; return; }
  if python3 -I "$HERE/../asm2lean.py" x86 $T/t.o f N >/dev/null 2>$T/err; then echo "NOT REJECTED: $1"; fail=1
  elif grep -q "$2" $T/err; then echo "rejected: $1"; else echo "WRONG ERROR $1: $(tail -1 $T/err)"; fail=1; fi
}
ok() { printf '.intel_syntax noprefix\n.text\n.globl f\nf:\n%b\n' "$2" > $T/t.S; gcc -c $T/t.S -o $T/t.o
  if python3 -I "$HERE/../asm2lean.py" x86 $T/t.o f N >/dev/null 2>$T/err; then echo "accepted: $1"; else echo "WRONGLY REJECTED $1: $(tail -1 $T/err)"; fail=1; fi; }
t "cmp negative imm" "negative immediate" "cmp rdx, -1\n je 1f\n1: ret"
t "sub negative imm" "negative immediate" "sub rdx, -8\n ret"
t "kmovw base register" "kmovw" "kmovw k1, WORD PTR [rsi]\n ret"
t "kmovw crossing a word" "kmovw" "kmovw k1, WORD PTR [rip+x+7]\n ret\n.section .rodata\nx: .quad 1, 2"
t "32-bit read at entry" "upper half" "dec ecx\n ret"
t "32-bit read after 64-bit write" "upper half" "mov ecx, 3\n mov rcx, rdx\n cmp ecx, 2\n ret"
ok "32-bit register move (mov32: zero-extending)" "mov eax, ebx\n ret"
t "cmp r32, r32 with unknown upper halves" "upper half" "cmp eax, ecx\n ret"
ok "rdpid / movzx / mov32 / cmp r32, r32" "rdpid rax\n movzx eax, al\n mov r11d, eax\n cmp eax, r11d\n ret"
t "rdpid on a cycle" "on a cycle" "1: rdpid rax\n dec rdx\n jne 1b\n ret"
t "cpuid on a cycle" "on a cycle" "1: cpuid\n dec rsi\n jne 1b\n ret"
t "setcc after an unmodelled flag write" "not modelled" "add rax, 1\n sete al\n ret"
ok "setcc after cmp" "cmp rdx, 3\n sete r10b\n ret"
t "shr r64" "unhandled" "shr rax, 3\n ret"
t "shr r32 by 32 (masked count 0)" "unhandled" "shr eax, 32\n ret"
t "movzx from ah" "gpr8" "movzx eax, ah\n ret"
t "byte store with a displacement" "byte mem" "mov BYTE PTR [r9+r11*1+3], r10b\n ret"
t "or m64 with a register" "unhandled" "or QWORD PTR [rsp], rax\n ret"
ok "stack probe" "or QWORD PTR [rsp-4096], 0\n ret"
t "32-bit add" "not modelled" "add eax, 1\n ret"
t "vector after vzeroupper" "after vzeroupper" "vzeroupper\n vpxor ymm0, ymm0, ymm1\n ret"
t "vector after vzeroupper (branch)" "after vzeroupper" "vzeroupper\n test rdx, rdx\n je 1f\n ret\n1: vmovdqu ymm0, ymm1\n ret"
t "32-bit dec of zero" "may be zero" "xor ecx, ecx\n dec ecx\n ret"
t "flags of sub on rsp" "possible pointer" "sub rsp, 8\n je 1f\n1: ret"
ok "32-bit loop counter" "mov ecx, 0xb\n1: dec ecx\n jne 1b\n ret"
ok "32-bit selector" "xor eax, eax\n test eax, eax\n je 1f\n mov eax, 2\n1: cmp eax, 2\n ret"
ok "vzeroupper then ret" "vzeroupper\n pop rbp\n ret"
ok "xmm reload after vzeroupper (Win64 epilogue)" "vzeroupper\n vmovdqu xmm6, XMMWORD PTR [rsp]\n vmovdqu xmm7, XMMWORD PTR [rsp+16]\n ret"
ok "ymm use of a reloaded register" "vzeroupper\n vmovdqu xmm6, XMMWORD PTR [rsp]\n vmovdqu YMMWORD PTR [rsp+64], ymm6\n ret"
ok "xmm store of a stale register" "vzeroupper\n vmovdqu XMMWORD PTR [rsp], xmm3\n ret"
t "ymm store of a stale register" "stale lanes" "vzeroupper\n vmovdqu YMMWORD PTR [rsp], ymm3\n ret"
t "ymm move from a stale register" "stale lanes" "vzeroupper\n vmovdqu xmm6, XMMWORD PTR [rsp]\n vmovdqa ymm6, ymm5\n ret"
t "vzeroupper in a called routine" "called routine" "call 1f\n ret\n1: vzeroupper\n ret"
t "call after vzeroupper" "after vzeroupper" "vzeroupper\n call 1f\n ret\n1: ret"
rv() { # name, expected error substring (or "OK"), asm body
  printf '.option norvc\n.attribute arch, "rv64gcv"\n.text\n.globl f\nf:\n%b\n.section .rodata\n.LRC: .quad 1, 2\n' "$3" > $T/r.S
  riscv64-linux-gnu-gcc -c $T/r.S -o $T/r.o 2>$T/as.err || { echo "ASM FAIL $1: $(cat $T/as.err)"; fail=1; return; }
  if python3 -I "$HERE/../asm2lean.py" riscv $T/r.o f N >/dev/null 2>$T/err; then
    [ "$2" = OK ] && echo "accepted: $1" || { echo "NOT REJECTED: $1"; fail=1; }
  elif [ "$2" != OK ] && grep -q "$2" $T/err; then echo "rejected: $1"; else echo "WRONG $1: $(tail -1 $T/err)"; fail=1; fi
}
rv "riscv vector shift by a register" "not a constant" " vsetvli t0, a2, e64, m1, ta, ma\n vsrl.vx v1, v2, t4\n ret"
rv "riscv vector shift by li 64" "not a constant" " vsetvli t0, a2, e64, m1, ta, ma\n li t4, 64\n vsrl.vx v1, v2, t4\n ret"
rv "riscv vector shift by li 63" OK " vsetvli t0, a2, e64, m1, ta, ma\n li t4, 63\n vsrl.vx v1, v2, t4\n ret"
rv "riscv auipc not paired" "auipc" "1: auipc t1, %pcrel_hi(.LRC)\n addi t2, t1, %pcrel_lo(1b)\n ret"
rv "riscv la pair" OK "1: auipc t1, %pcrel_hi(.LRC)\n addi t1, t1, %pcrel_lo(1b)\n ld t2, 0(t1)\n ret"
arm() {
  printf '.arch armv8.2-a+sha3\n.text\n.globl f\n.type f, %%function\nf:\n%b\n' "$3" > $T/a.S
  aarch64-linux-gnu-gcc -c $T/a.S -o $T/a.o 2>$T/as.err || { echo "ASM FAIL $1: $(cat $T/as.err)"; fail=1; return; }
  if python3 -I "$HERE/../asm2lean.py" arm $T/a.o f N >/dev/null 2>$T/err; then
    [ "$2" = OK ] && echo "accepted: $1" || { echo "NOT REJECTED: $1"; fail=1; }
  elif [ "$2" != OK ] && grep -q "$2" $T/err; then echo "rejected: $1"; else echo "WRONG $1: $(tail -1 $T/err)"; fail=1; fi
}
arm "arm vector use after ldp d" "d-register load" " ldp d8, d9, [sp], #16\n eor v0.16b, v8.16b, v9.16b\n ret"
arm "arm ldp d in the epilogue" OK " ldp d8, d9, [sp, #16]\n ldp x29, x30, [sp], #32\n ret"
rm -rf $T; exit $fail
