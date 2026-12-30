import Keccaktree.Spec
/-!
# Specification of keccak320 (SHAKE256 with 40 bytes of output)

keccaktree's second hash: an 80-byte node to a 40-byte digest.  With the library's parameters
(`src/keccak_variant.h`: `KT320_DS = 0x1f`, `KT320_RATE = 136`) it is SHAKE256 (FIPS 202 §6.2)
truncated to 40 bytes: the sponge of `Keccak.Spec` (Keccak-f[1600], rate 1088 bits) with the
SHAKE suffix `1111` followed by `pad10*1`, i.e. the byte `0x1f` after the message and `0x80` in the
last byte of the rate.  Only the padding differs from `Spec.keccak256`; the permutation, the
absorption and the squeeze are the definitions of `Spec.lean`, which is unchanged.

The other parameter choices the header allows (`KT320_DS` 0x01 / 0x06, `KT320_RATE` 120) are not
specified here: the shipped libraries are built with the defaults.
-/
namespace Keccak.Spec

/-- `pad10*1` after a domain byte `ds` (the suffix bits and the first padding bit): the padded
message as a function of the byte index. -/
def paddedDs (ds : BitVec 8) (len : Nat) (m : Nat → BitVec 8) (i : Nat) : BitVec 8 :=
  if i < len then m i
  else (if i = len then ds else 0#8) ||| (if i + 1 = paddedLen len then 0x80#8 else 0#8)

/-- The keccak256 padding is the instance with domain byte `0x01`. -/
theorem padded_eq_paddedDs : padded = paddedDs 0x01#8 := rfl

/-- SHAKE256 of the `len`-byte message `m`: output byte `i`, **for `i < 136`** (the first squeezed
block; a longer output would need further permutations, which keccak320 never asks for). -/
def shake256 (len : Nat) (m : Nat → BitVec 8) : Nat → BitVec 8 :=
  squeezeByte (absorbBlocks (paddedDs 0x1f#8 len m) (paddedLen len / 136) ⟨fun _ _ => 0#64⟩)

/-- keccak320 of the `len`-byte message `m`: bytes `0 … 39` of `shake256`. -/
def keccak320 (len : Nat) (m : Nat → BitVec 8) : Nat → BitVec 8 := shake256 len m

def keccak320List (m : List UInt8) : List UInt8 :=
  let f : Nat → BitVec 8 := fun i => (m.getD i 0).toBitVec
  (List.range 40).map fun i => UInt8.ofBitVec (keccak320 m.length f i)

end Keccak.Spec
