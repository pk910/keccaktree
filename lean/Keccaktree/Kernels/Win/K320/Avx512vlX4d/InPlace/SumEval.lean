import Keccaktree.Asm.AliasTrace
import Keccaktree.Kernels.Win.K320.Avx512vlX4d.GenBaf.Seg
import Keccaktree.Kernels.Win.K320.Avx512vlX4d.GenBafm.Seg
import Keccaktree.Kernels.Win.K320.Avx512vlX4d.GenBat.Seg
import Keccaktree.Kernels.Win.K320.Avx512vlX4d.GenBatm.Seg
import Keccaktree.Kernels.Win.K320.Avx512vlX4d.GenBb.Seg
import Keccaktree.Kernels.Win.K320.Avx512vlX4d.GenPff.Seg
import Keccaktree.Kernels.Win.K320.Avx512vlX4d.GenX0.Seg
import Keccaktree.Kernels.Win.K320.Avx512vlX4d.GenX1.Seg
import Keccaktree.Kernels.Win.K320.Avx512vlX4d.GenX2.Seg
import Keccaktree.Kernels.Win.K320.Avx512vlX4d.GenX3.Seg
import Keccaktree.Kernels.Win.K320.Avx512vlX4d.GenX4.Seg
import Keccaktree.Kernels.Win.K320.Avx512vlX4d.GenX5.Seg
open Keccaktree.Asm Keccaktree.Asm.X86 Keccaktree.Kernels.Win.K320.Avx512vlX4d
#eval IO.println ((repr ([GenBaf.cert0, GenBaf.cert1, GenBaf.cert2, GenBaf.cert3, GenBaf.cert4, GenBaf.cert5].map fun C => summ (traceCells rodata prog C.idx C.cut))).pretty 100000000)
#eval IO.println ((repr ([GenBafm.cert0, GenBafm.cert1, GenBafm.cert2, GenBafm.cert3, GenBafm.cert4, GenBafm.cert5].map fun C => summ (traceCells rodata prog C.idx C.cut))).pretty 100000000)
#eval IO.println ((repr ([GenBat.cert0, GenBat.cert1, GenBat.cert2, GenBat.cert3, GenBat.cert4, GenBat.cert5].map fun C => summ (traceCells rodata prog C.idx C.cut))).pretty 100000000)
#eval IO.println ((repr ([GenBatm.cert0, GenBatm.cert1, GenBatm.cert2, GenBatm.cert3, GenBatm.cert4, GenBatm.cert5].map fun C => summ (traceCells rodata prog C.idx C.cut))).pretty 100000000)
#eval IO.println ((repr ([GenBb.cert0, GenBb.cert1, GenBb.cert2, GenBb.cert3, GenBb.cert4, GenBb.cert5, GenBb.cert6, GenBb.cert7, GenBb.cert8, GenBb.cert9, GenBb.cert10, GenBb.cert11, GenBb.cert12, GenBb.cert13, GenBb.cert14, GenBb.cert15, GenBb.cert16, GenBb.cert17, GenBb.cert18, GenBb.cert19].map fun C => summ (traceCells rodata prog C.idx C.cut))).pretty 100000000)
#eval IO.println ((repr ([GenPff.cert0].map fun C => summ (traceCells rodata prog C.idx C.cut))).pretty 100000000)
#eval IO.println ((repr ([GenX0.cert0, GenX0.cert1, GenX0.cert2, GenX0.cert3, GenX0.cert4, GenX0.cert5, GenX0.cert6, GenX0.cert7, GenX0.cert8, GenX0.cert9, GenX0.cert10, GenX0.cert11, GenX0.cert12, GenX0.cert13, GenX0.cert14, GenX0.cert15, GenX0.cert16, GenX0.cert17, GenX0.cert18, GenX0.cert19, GenX0.cert20, GenX0.cert21, GenX0.cert22, GenX0.cert23, GenX0.cert24].map fun C => summ (traceCells rodata prog C.idx C.cut))).pretty 100000000)
#eval IO.println ((repr ([GenX1.cert0, GenX1.cert1, GenX1.cert2, GenX1.cert3, GenX1.cert4, GenX1.cert5, GenX1.cert6, GenX1.cert7, GenX1.cert8, GenX1.cert9, GenX1.cert10, GenX1.cert11, GenX1.cert12, GenX1.cert13, GenX1.cert14, GenX1.cert15, GenX1.cert16, GenX1.cert17, GenX1.cert18, GenX1.cert19, GenX1.cert20, GenX1.cert21, GenX1.cert22, GenX1.cert23, GenX1.cert24].map fun C => summ (traceCells rodata prog C.idx C.cut))).pretty 100000000)
#eval IO.println ((repr ([GenX2.cert0, GenX2.cert1, GenX2.cert2, GenX2.cert3, GenX2.cert4, GenX2.cert5, GenX2.cert6, GenX2.cert7, GenX2.cert8, GenX2.cert9, GenX2.cert10, GenX2.cert11, GenX2.cert12, GenX2.cert13, GenX2.cert14, GenX2.cert15, GenX2.cert16, GenX2.cert17, GenX2.cert18, GenX2.cert19, GenX2.cert20, GenX2.cert21, GenX2.cert22, GenX2.cert23, GenX2.cert24].map fun C => summ (traceCells rodata prog C.idx C.cut))).pretty 100000000)
#eval IO.println ((repr ([GenX3.cert0, GenX3.cert1, GenX3.cert2, GenX3.cert3, GenX3.cert4, GenX3.cert5, GenX3.cert6, GenX3.cert7, GenX3.cert8, GenX3.cert9, GenX3.cert10, GenX3.cert11, GenX3.cert12, GenX3.cert13, GenX3.cert14, GenX3.cert15, GenX3.cert16, GenX3.cert17, GenX3.cert18, GenX3.cert19, GenX3.cert20, GenX3.cert21, GenX3.cert22, GenX3.cert23, GenX3.cert24].map fun C => summ (traceCells rodata prog C.idx C.cut))).pretty 100000000)
#eval IO.println ((repr ([GenX4.cert0].map fun C => summ (traceCells rodata prog C.idx C.cut))).pretty 100000000)
#eval IO.println ((repr ([GenX5.cert0].map fun C => summ (traceCells rodata prog C.idx C.cut))).pretty 100000000)
