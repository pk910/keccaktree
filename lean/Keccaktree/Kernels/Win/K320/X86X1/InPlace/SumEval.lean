import Keccaktree.Asm.AliasTrace
import Keccaktree.Kernels.Win.K320.X86X1.GenSE1.Seg
import Keccaktree.Kernels.Win.K320.X86X1.GenSE3.Seg
import Keccaktree.Kernels.Win.K320.X86X1.GenSB.Seg
import Keccaktree.Kernels.Win.K320.X86X1.GenSX.Seg
open Keccaktree.Asm Keccaktree.Asm.X86 Keccaktree.Kernels.Win.K320.X86X1
#eval IO.println ((repr ([GenSE1.cert0].map fun C => summ (traceCells rodata prog C.idx C.cut))).pretty 100000000)
#eval IO.println ((repr ([GenSE3.cert0].map fun C => summ (traceCells rodata prog C.idx C.cut))).pretty 100000000)
#eval IO.println ((repr ([GenSB.cert0, GenSB.cert1, GenSB.cert2, GenSB.cert3, GenSB.cert4, GenSB.cert5, GenSB.cert6, GenSB.cert7, GenSB.cert8, GenSB.cert9, GenSB.cert10, GenSB.cert11, GenSB.cert12, GenSB.cert13, GenSB.cert14, GenSB.cert15, GenSB.cert16, GenSB.cert17, GenSB.cert18, GenSB.cert19, GenSB.cert20, GenSB.cert21, GenSB.cert22, GenSB.cert23, GenSB.cert24].map fun C => summ (traceCells rodata prog C.idx C.cut))).pretty 100000000)
#eval IO.println ((repr ([GenSX.cert0].map fun C => summ (traceCells rodata prog C.idx C.cut))).pretty 100000000)
