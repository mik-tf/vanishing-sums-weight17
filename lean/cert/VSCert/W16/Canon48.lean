import VanishingSums.T9c
import VSCert.W16.Data
open VanishingSums VanishingSums.Search
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option profiler true
set_option profiler.threshold 1000

namespace VSCert.W16

theorem canon_48_0 : canonPk 510510 16 (cOfKey 16 (Cw.getD 2880 0)) = true := by decide +kernel
theorem canon_48_1 : canonPk 510510 16 (cOfKey 16 (Cw.getD 2881 0)) = true := by decide +kernel
theorem canon_48_2 : canonPk 510510 16 (cOfKey 16 (Cw.getD 2882 0)) = true := by decide +kernel
theorem canon_48_3 : canonPk 510510 16 (cOfKey 16 (Cw.getD 2883 0)) = true := by decide +kernel
theorem canon_48_4 : canonPk 510510 16 (cOfKey 16 (Cw.getD 2884 0)) = true := by decide +kernel
theorem canon_48_5 : canonPk 510510 16 (cOfKey 16 (Cw.getD 2885 0)) = true := by decide +kernel

end VSCert.W16
