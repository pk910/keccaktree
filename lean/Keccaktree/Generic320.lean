import Keccaktree.Generic
/-!
# Model of the portable keccak320 kernel (`keccak320_node` of `src/keccak256_generic.c`)

The same code as `keccak256_node` (`Generic.nodeC`): the round macro `KECCAK_ROUND` (`roundC`),
round 0 with the constant `RC[0]`, the loop of two-round bodies (`loopC`), round 23; with ten
data lanes (1, 2 and 8 inverted), the domain byte `KT320_DS = 0x1f` in lane 10, the final padding
bit in lane 16 (`KT320_RATE = 136`), the constant lanes of the complemented zero state, and all
five lanes of row 0 stored (1 and 2 un-inverted).  `lean/check_tables.py` compares the absorb
and store statements below with the C source.
-/
namespace Keccaktree.Generic

/-- The absorb of `keccak320_node`: `A0 … A24` as assigned before round 0. -/
def absorbC320 (input : Nat → BitVec 8) : Lanes :=
  #v[ld64 input 0, ~~~ld64 input 8, ~~~ld64 input 16, ld64 input 24,
     ld64 input 32, ld64 input 40, ld64 input 48, ld64 input 56,
     ~~~ld64 input 64, ld64 input 72, 0x1f#64, 0, ~~~0#64, 0, 0, 0,
     0x8000000000000000#64, ~~~0#64, 0, 0, ~~~0#64, 0, 0, 0, 0]

/-- `keccak320_node(output, input)`: the 40 digest bytes of the 80-byte node. -/
def nodeC320 (input : Nat → BitVec 8) : Vector (BitVec 8) 40 :=
  let a := absorbC320 input
  let e := roundC a (RC 0)
  let e := loopC 1 e 11
  let a := roundC e (RC 23)
  Vector.ofFn fun j : Fin 40 =>
    match j.val / 8 with
    | 0 => st64 a[0] (j.val % 8)
    | 1 => st64 (~~~a[1]) (j.val % 8)
    | 2 => st64 (~~~a[2]) (j.val % 8)
    | 3 => st64 a[3] (j.val % 8)
    | _ => st64 a[4] (j.val % 8)

/-- `keccaktree_keccak320_generic(output, input, count)`: digest `k` (for `k < count`) is the hash
of the node at `input + 80 k`. -/
def hashC320 (input : Nat → BitVec 8) (k : Nat) : Vector (BitVec 8) 40 :=
  nodeC320 fun i => input (80 * k + i)

end Keccaktree.Generic
