import Keccaktree.Kernels.K320.RvTest
import Keccaktree.Kernels.K320.RvvZvkb.Program
/-! The keccak320 twin on test vectors against `Spec.keccak320` (`check320 vlmax prog rodata entry count mi mo`). -/
namespace Keccaktree.Kernels.K320.RvvZvkb
open Keccaktree.Kernels.K320.RvTest
#eval check320 2 prog rodata entry 0 0 0
#eval check320 2 prog rodata entry 1 0 0
#eval check320 2 prog rodata entry 2 0 0
#eval check320 2 prog rodata entry 3 0 0
#eval check320 2 prog rodata entry 5 0 0
#eval check320 4 prog rodata entry 1 0 0
#eval check320 4 prog rodata entry 4 0 0
#eval check320 4 prog rodata entry 7 0 0
#eval check320 8 prog rodata entry 3 0 0
#eval check320 8 prog rodata entry 8 0 0
#eval check320 8 prog rodata entry 11 0 0
#eval check320 2 prog rodata entry 1 1 0
#eval check320 2 prog rodata entry 3 0 3
#eval check320 2 prog rodata entry 5 5 7
#eval check320 4 prog rodata entry 3 2 0
#eval check320 4 prog rodata entry 4 0 1
#eval check320 4 prog rodata entry 9 3 6
#eval check320 8 prog rodata entry 5 1 0
#eval check320 8 prog rodata entry 8 0 5
#eval check320 8 prog rodata entry 9 7 7
#eval check320 8 prog rodata entry 17 4 2
-- the model must compute the expected digests without an error (the build fails otherwise)
#guard (check320 2 prog rodata entry 0 0 0).1 && !(check320 2 prog rodata entry 0 0 0).2.1
#guard (check320 2 prog rodata entry 1 0 0).1 && !(check320 2 prog rodata entry 1 0 0).2.1
#guard (check320 2 prog rodata entry 2 0 0).1 && !(check320 2 prog rodata entry 2 0 0).2.1
#guard (check320 2 prog rodata entry 3 0 0).1 && !(check320 2 prog rodata entry 3 0 0).2.1
#guard (check320 2 prog rodata entry 5 0 0).1 && !(check320 2 prog rodata entry 5 0 0).2.1
#guard (check320 4 prog rodata entry 1 0 0).1 && !(check320 4 prog rodata entry 1 0 0).2.1
#guard (check320 4 prog rodata entry 4 0 0).1 && !(check320 4 prog rodata entry 4 0 0).2.1
#guard (check320 4 prog rodata entry 7 0 0).1 && !(check320 4 prog rodata entry 7 0 0).2.1
#guard (check320 8 prog rodata entry 3 0 0).1 && !(check320 8 prog rodata entry 3 0 0).2.1
#guard (check320 8 prog rodata entry 8 0 0).1 && !(check320 8 prog rodata entry 8 0 0).2.1
#guard (check320 8 prog rodata entry 11 0 0).1 && !(check320 8 prog rodata entry 11 0 0).2.1
#guard (check320 2 prog rodata entry 1 1 0).1 && !(check320 2 prog rodata entry 1 1 0).2.1
#guard (check320 2 prog rodata entry 3 0 3).1 && !(check320 2 prog rodata entry 3 0 3).2.1
#guard (check320 2 prog rodata entry 5 5 7).1 && !(check320 2 prog rodata entry 5 5 7).2.1
#guard (check320 4 prog rodata entry 3 2 0).1 && !(check320 4 prog rodata entry 3 2 0).2.1
#guard (check320 4 prog rodata entry 4 0 1).1 && !(check320 4 prog rodata entry 4 0 1).2.1
#guard (check320 4 prog rodata entry 9 3 6).1 && !(check320 4 prog rodata entry 9 3 6).2.1
#guard (check320 8 prog rodata entry 5 1 0).1 && !(check320 8 prog rodata entry 5 1 0).2.1
#guard (check320 8 prog rodata entry 8 0 5).1 && !(check320 8 prog rodata entry 8 0 5).2.1
#guard (check320 8 prog rodata entry 9 7 7).1 && !(check320 8 prog rodata entry 9 7 7).2.1
#guard (check320 8 prog rodata entry 17 4 2).1 && !(check320 8 prog rodata entry 17 4 2).2.1
end Keccaktree.Kernels.K320.RvvZvkb
