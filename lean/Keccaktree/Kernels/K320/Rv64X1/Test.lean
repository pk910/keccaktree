import Keccaktree.Kernels.K320.RvTest
import Keccaktree.Kernels.K320.Rv64X1.Program
/-! The keccak320 twin on test vectors against `Spec.keccak320` (`check320 vlmax prog rodata entry count mi mo`). -/
namespace Keccaktree.Kernels.K320.Rv64X1
open Keccaktree.Kernels.K320.RvTest
#eval check320 2 prog rodata entry 0 0 0
#eval check320 2 prog rodata entry 1 0 0
#eval check320 2 prog rodata entry 2 0 0
#eval check320 2 prog rodata entry 3 0 0
#eval check320 2 prog rodata entry 2 1 0
#eval check320 2 prog rodata entry 2 0 3
#eval check320 2 prog rodata entry 2 5 7
#eval check320 8 prog rodata entry 1 7 1
-- the model must compute the expected digests without an error (the build fails otherwise)
#guard (check320 2 prog rodata entry 0 0 0).1 && !(check320 2 prog rodata entry 0 0 0).2.1
#guard (check320 2 prog rodata entry 1 0 0).1 && !(check320 2 prog rodata entry 1 0 0).2.1
#guard (check320 2 prog rodata entry 2 0 0).1 && !(check320 2 prog rodata entry 2 0 0).2.1
#guard (check320 2 prog rodata entry 3 0 0).1 && !(check320 2 prog rodata entry 3 0 0).2.1
#guard (check320 2 prog rodata entry 2 1 0).1 && !(check320 2 prog rodata entry 2 1 0).2.1
#guard (check320 2 prog rodata entry 2 0 3).1 && !(check320 2 prog rodata entry 2 0 3).2.1
#guard (check320 2 prog rodata entry 2 5 7).1 && !(check320 2 prog rodata entry 2 5 7).2.1
#guard (check320 8 prog rodata entry 1 7 1).1 && !(check320 8 prog rodata entry 1 7 1).2.1
end Keccaktree.Kernels.K320.Rv64X1
