import VanishingSums.T9c
import VSCert.W9.Data
open VanishingSums VanishingSums.Search
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option profiler true
set_option profiler.threshold 1000

namespace VSCert.W9

theorem canon_0_0 : canonPk 510510 9 (cOfKey 9 (Cw.getD 0 0)) = true := by decide +kernel
theorem canon_0_1 : canonPk 510510 9 (cOfKey 9 (Cw.getD 1 0)) = true := by decide +kernel
theorem canon_0_2 : canonPk 510510 9 (cOfKey 9 (Cw.getD 2 0)) = true := by decide +kernel
theorem canon_0_3 : canonPk 510510 9 (cOfKey 9 (Cw.getD 3 0)) = true := by decide +kernel

end VSCert.W9
