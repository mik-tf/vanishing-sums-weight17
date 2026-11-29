import VanishingSums.T9c
import VSCert.W3.Data
open VanishingSums VanishingSums.Search
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option profiler true
set_option profiler.threshold 1000

namespace VSCert.W3

theorem canon_0_0 : canonPk 510510 3 (cOfKey 3 (Cw.getD 0 0)) = true := by decide +kernel

end VSCert.W3
