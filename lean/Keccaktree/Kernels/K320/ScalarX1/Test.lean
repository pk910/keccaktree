import Keccaktree.Kernels.K320.ArmTest
import Keccaktree.Kernels.K320.ScalarX1.Program
/-! The keccak320 twin run in the model against `Spec.keccak320` (counts covering every tail path). -/
namespace Keccaktree.Kernels.K320.ScalarX1
open Keccaktree.Kernels.K320
#eval check320 prog rodata entry 0
#eval check320 prog rodata entry 1
#eval check320 prog rodata entry 2
#eval check320 prog rodata entry 3
#eval check320 prog rodata entry 4
#eval check320 prog rodata entry 5
#eval check320 prog rodata entry 6
#eval check320 prog rodata entry 7
-- the model must compute the expected digests (CI fails otherwise)
#guard (check320 prog rodata entry 0).1 && !(check320 prog rodata entry 0).2.1
#guard (check320 prog rodata entry 1).1 && !(check320 prog rodata entry 1).2.1
#guard (check320 prog rodata entry 2).1 && !(check320 prog rodata entry 2).2.1
#guard (check320 prog rodata entry 3).1 && !(check320 prog rodata entry 3).2.1
#guard (check320 prog rodata entry 4).1 && !(check320 prog rodata entry 4).2.1
#guard (check320 prog rodata entry 5).1 && !(check320 prog rodata entry 5).2.1
#guard (check320 prog rodata entry 6).1 && !(check320 prog rodata entry 6).2.1
#guard (check320 prog rodata entry 7).1 && !(check320 prog rodata entry 7).2.1
end Keccaktree.Kernels.K320.ScalarX1
