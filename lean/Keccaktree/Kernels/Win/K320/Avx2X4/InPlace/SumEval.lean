import Keccaktree.Asm.AliasTrace
import Keccaktree.Kernels.Win.K320.Avx2X4.GenBaf.Seg
import Keccaktree.Kernels.Win.K320.Avx2X4.GenBat.Seg
import Keccaktree.Kernels.Win.K320.Avx2X4.GenBb.Seg
import Keccaktree.Kernels.Win.K320.Avx2X4.GenPff.Seg
import Keccaktree.Kernels.Win.K320.Avx2X4.GenX0.Seg
import Keccaktree.Kernels.Win.K320.Avx2X4.GenX1.Seg
import Keccaktree.Kernels.Win.K320.Avx2X4.GenX2.Seg
import Keccaktree.Kernels.Win.K320.Avx2X4.GenX3.Seg
open Keccaktree.Asm Keccaktree.Asm.X86 Keccaktree.Kernels.Win.K320.Avx2X4
#eval IO.println ((repr ([GenBaf.cert0, GenBaf.cert1, GenBaf.cert2, GenBaf.cert3].map fun C => summ (traceCells rodata prog C.idx C.cut))).pretty 100000000)
#eval IO.println ((repr ([GenBat.cert0, GenBat.cert1, GenBat.cert2, GenBat.cert3].map fun C => summ (traceCells rodata prog C.idx C.cut))).pretty 100000000)
#eval IO.println ((repr ([GenBb.cert0, GenBb.cert1, GenBb.cert2, GenBb.cert3, GenBb.cert4, GenBb.cert5, GenBb.cert6, GenBb.cert7, GenBb.cert8, GenBb.cert9, GenBb.cert10, GenBb.cert11, GenBb.cert12, GenBb.cert13, GenBb.cert14, GenBb.cert15, GenBb.cert16, GenBb.cert17, GenBb.cert18, GenBb.cert19, GenBb.cert20, GenBb.cert21].map fun C => summ (traceCells rodata prog C.idx C.cut))).pretty 100000000)
#eval IO.println ((repr ([GenPff.cert0].map fun C => summ (traceCells rodata prog C.idx C.cut))).pretty 100000000)
#eval IO.println ((repr ([GenX0.cert0, GenX0.cert1, GenX0.cert2, GenX0.cert3, GenX0.cert4, GenX0.cert5, GenX0.cert6, GenX0.cert7, GenX0.cert8, GenX0.cert9, GenX0.cert10, GenX0.cert11, GenX0.cert12, GenX0.cert13, GenX0.cert14, GenX0.cert15, GenX0.cert16, GenX0.cert17, GenX0.cert18, GenX0.cert19, GenX0.cert20, GenX0.cert21, GenX0.cert22, GenX0.cert23, GenX0.cert24].map fun C => summ (traceCells rodata prog C.idx C.cut))).pretty 100000000)
#eval IO.println ((repr ([GenX1.cert0, GenX1.cert1, GenX1.cert2, GenX1.cert3, GenX1.cert4, GenX1.cert5, GenX1.cert6, GenX1.cert7, GenX1.cert8, GenX1.cert9, GenX1.cert10, GenX1.cert11, GenX1.cert12, GenX1.cert13, GenX1.cert14, GenX1.cert15, GenX1.cert16, GenX1.cert17, GenX1.cert18, GenX1.cert19, GenX1.cert20, GenX1.cert21, GenX1.cert22, GenX1.cert23, GenX1.cert24].map fun C => summ (traceCells rodata prog C.idx C.cut))).pretty 100000000)
#eval IO.println ((repr ([GenX2.cert0].map fun C => summ (traceCells rodata prog C.idx C.cut))).pretty 100000000)
#eval IO.println ((repr ([GenX3.cert0].map fun C => summ (traceCells rodata prog C.idx C.cut))).pretty 100000000)
