import Keccaktree.Asm.AliasTrace
import Keccaktree.Kernels.Win.K320.Avx2X2.GenBaf.Seg
import Keccaktree.Kernels.Win.K320.Avx2X2.GenBat.Seg
import Keccaktree.Kernels.Win.K320.Avx2X2.GenBb.Seg
import Keccaktree.Kernels.Win.K320.Avx2X2.GenPff.Seg
import Keccaktree.Kernels.Win.K320.Avx2X2.GenX0.Seg
import Keccaktree.Kernels.Win.K320.Avx2X2.GenX1.Seg
open Keccaktree.Asm Keccaktree.Asm.X86 Keccaktree.Kernels.Win.K320.Avx2X2
#eval IO.println ((repr ([GenBaf.cert0, GenBaf.cert1, GenBaf.cert2].map fun C => summ (traceCells rodata prog C.idx C.cut))).pretty 100000000)
#eval IO.println ((repr ([GenBat.cert0, GenBat.cert1, GenBat.cert2].map fun C => summ (traceCells rodata prog C.idx C.cut))).pretty 100000000)
#eval IO.println ((repr ([GenBb.cert0, GenBb.cert1, GenBb.cert2, GenBb.cert3, GenBb.cert4, GenBb.cert5, GenBb.cert6, GenBb.cert7, GenBb.cert8, GenBb.cert9, GenBb.cert10, GenBb.cert11, GenBb.cert12, GenBb.cert13, GenBb.cert14, GenBb.cert15, GenBb.cert16, GenBb.cert17, GenBb.cert18, GenBb.cert19, GenBb.cert20, GenBb.cert21, GenBb.cert22].map fun C => summ (traceCells rodata prog C.idx C.cut))).pretty 100000000)
#eval IO.println ((repr ([GenPff.cert0].map fun C => summ (traceCells rodata prog C.idx C.cut))).pretty 100000000)
#eval IO.println ((repr ([GenX0.cert0].map fun C => summ (traceCells rodata prog C.idx C.cut))).pretty 100000000)
#eval IO.println ((repr ([GenX1.cert0].map fun C => summ (traceCells rodata prog C.idx C.cut))).pretty 100000000)
