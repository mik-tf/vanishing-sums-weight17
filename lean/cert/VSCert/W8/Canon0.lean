import VanishingSums.T9c
import VSCert.W8.Data
open VanishingSums VanishingSums.Search
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option profiler true
set_option profiler.threshold 1000

namespace VSCert.W8

theorem canon_0_0 : canonPk 510510 8 (cOfKey 8 (Cw.getD 0 0)) = true := by decide +kernel
theorem canon_0_1 : canonPk 510510 8 (cOfKey 8 (Cw.getD 1 0)) = true := by decide +kernel
theorem canon_0_2 : canonPk 510510 8 (cOfKey 8 (Cw.getD 2 0)) = true := by decide +kernel

end VSCert.W8
