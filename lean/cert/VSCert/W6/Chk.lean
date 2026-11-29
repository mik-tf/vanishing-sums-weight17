import VanishingSums.T9c
import VSCert.W6.Data
open VanishingSums VanishingSums.Search
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace VSCert.W6

theorem lp_ok : lpOK 510510 [2,3,5,7,11,13,17] 6 Lp Lb = true := by decide +kernel
theorem lpl_ok : lpLenOK Lp = true := by decide +kernel
theorem zero_ok : zeroOK 6 Cw = true := by decide +kernel
theorem sorted_ok : strictSorted Cw = true := by decide +kernel

end VSCert.W6
