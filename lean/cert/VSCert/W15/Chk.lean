import VanishingSums.T9c
import VSCert.W15.Data
open VanishingSums VanishingSums.Search
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace VSCert.W15

theorem lp_ok : lpOK 510510 [2,3,5,7,11,13,17] 15 Lp Lb = true := by decide +kernel
theorem lpl_ok : lpLenOK Lp = true := by decide +kernel
theorem zero_ok : zeroOK 15 Cw = true := by decide +kernel
theorem sorted_ok : strictSorted Cw = true := by decide +kernel

end VSCert.W15
