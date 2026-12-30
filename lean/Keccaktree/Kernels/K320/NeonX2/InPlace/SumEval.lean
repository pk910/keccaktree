import Keccaktree.Asm.ArmAliasTrace
import Keccaktree.Kernels.K320.NeonX2.GenSE1.Seg
import Keccaktree.Kernels.K320.NeonX2.GenSH.Seg
import Keccaktree.Kernels.K320.NeonX2.GenSHa.Seg
import Keccaktree.Kernels.K320.NeonX2.GenSHb.Seg
import Keccaktree.Kernels.K320.NeonX2.GenSHc.Seg
import Keccaktree.Kernels.K320.NeonX2.GenSBe.Seg
import Keccaktree.Kernels.K320.NeonX2.GenSBo.Seg
import Keccaktree.Kernels.K320.NeonX2.GenSX.Seg
open Keccaktree.Asm Keccaktree.Asm.X86 Keccaktree.Kernels.K320.NeonX2
#eval IO.println ((repr ([GenSE1.cert0].map fun C => summ (Arm.alIsa.traceCells rodata prog C.idx C.cut))).pretty 100000000)
#eval IO.println ((repr ([GenSH.cert0].map fun C => summ (Arm.alIsa.traceCells rodata prog C.idx C.cut))).pretty 100000000)
#eval IO.println ((repr ([GenSHa.cert0].map fun C => summ (Arm.alIsa.traceCells rodata prog C.idx C.cut))).pretty 100000000)
#eval IO.println ((repr ([GenSHb.cert0].map fun C => summ (Arm.alIsa.traceCells rodata prog C.idx C.cut))).pretty 100000000)
#eval IO.println ((repr ([GenSHc.cert0].map fun C => summ (Arm.alIsa.traceCells rodata prog C.idx C.cut))).pretty 100000000)
#eval IO.println ((repr ([GenSBe.cert0, GenSBe.cert1, GenSBe.cert2, GenSBe.cert3, GenSBe.cert4, GenSBe.cert5, GenSBe.cert6, GenSBe.cert7, GenSBe.cert8, GenSBe.cert9, GenSBe.cert10, GenSBe.cert11, GenSBe.cert12, GenSBe.cert13, GenSBe.cert14, GenSBe.cert15, GenSBe.cert16, GenSBe.cert17, GenSBe.cert18, GenSBe.cert19, GenSBe.cert20, GenSBe.cert21, GenSBe.cert22, GenSBe.cert23, GenSBe.cert24].map fun C => summ (Arm.alIsa.traceCells rodata prog C.idx C.cut))).pretty 100000000)
#eval IO.println ((repr ([GenSBo.cert0, GenSBo.cert1, GenSBo.cert2, GenSBo.cert3, GenSBo.cert4, GenSBo.cert5, GenSBo.cert6, GenSBo.cert7, GenSBo.cert8, GenSBo.cert9, GenSBo.cert10, GenSBo.cert11, GenSBo.cert12, GenSBo.cert13, GenSBo.cert14, GenSBo.cert15, GenSBo.cert16, GenSBo.cert17, GenSBo.cert18, GenSBo.cert19, GenSBo.cert20, GenSBo.cert21, GenSBo.cert22, GenSBo.cert23, GenSBo.cert24].map fun C => summ (Arm.alIsa.traceCells rodata prog C.idx C.cut))).pretty 100000000)
#eval IO.println ((repr ([GenSX.cert0].map fun C => summ (Arm.alIsa.traceCells rodata prog C.idx C.cut))).pretty 100000000)
