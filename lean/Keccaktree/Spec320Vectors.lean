import Keccaktree.Spec320
import Keccaktree.SpecVectors
/-!
Known-answer tests for the keccak320 specification, computed with an independent implementation
(Python `hashlib.shake_256(m).hexdigest(40)`).  `seq n` as in `SpecVectors`; the 80 zero bytes are
also the first vector of `hash320_test.go`.
-/
namespace Keccak.Spec.Vectors

def check320 (m : List UInt8) (expect : String) : Bool := hex (keccak320List m) == expect

#guard check320 [] "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762fd75dc4ddd8c0f200"
#guard check320 (List.replicate 80 0) "e23705e003f45d695b63c3e87ab8fdc8226b493e61c42df923cc0f03b553aaafeb3e73f6eebbc399"
#guard check320 (seq 80) "eb19d230e6de83f1619925b3e90e8fc2a1fcba2e13e6d2c5e44859425593187f208f81161e34e037"
#guard check320 (seq 300) "685d9873233fd4c7ce4bb15d7b947c9841f0e5cc18847a4ef07769ccb13022be75ab878b1c49a037"

end Keccak.Spec.Vectors
