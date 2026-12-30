import Keccaktree.Kernels.K320.RvLib2
import Keccaktree.Kernels.K320.RvLib4
import Keccaktree.Kernels.K320.RvLib8
/-!
# The keccak320 RISC-V library, every kernel on any number of nodes

The keccak320 analogue of `Kernels/RvLib.lean`: one table per vector length the RVV kernels are proved for,
`vlmax = VLEN/64 ∈ {2, 4, 8}` (`K320.RvLib.lib2/4/8`, and `lib2ch/4ch/8ch` under any legal vector-length
choice).  The same coverage gap as keccak256: VLEN ≥ 1024 is not covered.
-/
