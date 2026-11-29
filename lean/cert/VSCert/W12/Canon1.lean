import VanishingSums.T9c
import VSCert.W12.Data
open VanishingSums VanishingSums.Search
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option profiler true
set_option profiler.threshold 1000

namespace VSCert.W12

theorem canon_1_0 : canonPk 510510 12 (cOfKey 12 (Cw.getD 60 0)) = true := by decide +kernel
theorem canon_1_1 : canonPk 510510 12 (cOfKey 12 (Cw.getD 61 0)) = true := by decide +kernel
theorem canon_1_2 : canonPk 510510 12 (cOfKey 12 (Cw.getD 62 0)) = true := by decide +kernel
theorem canon_1_3 : canonPk 510510 12 (cOfKey 12 (Cw.getD 63 0)) = true := by decide +kernel
theorem canon_1_4 : canonPk 510510 12 (cOfKey 12 (Cw.getD 64 0)) = true := by decide +kernel
theorem canon_1_5 : canonPk 510510 12 (cOfKey 12 (Cw.getD 65 0)) = true := by decide +kernel
theorem canon_1_6 : canonPk 510510 12 (cOfKey 12 (Cw.getD 66 0)) = true := by decide +kernel
theorem canon_1_7 : canonPk 510510 12 (cOfKey 12 (Cw.getD 67 0)) = true := by decide +kernel
theorem canon_1_8 : canonPk 510510 12 (cOfKey 12 (Cw.getD 68 0)) = true := by decide +kernel

end VSCert.W12
