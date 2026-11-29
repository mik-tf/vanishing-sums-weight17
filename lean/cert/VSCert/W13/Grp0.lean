import VanishingSums.T9c
import VSCert.W13.Data
open VanishingSums VanishingSums.Search
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option profiler true
set_option profiler.threshold 1000

namespace VSCert.W13

theorem grp_0 : grpOK 510510 [2,3,5,7,11,13,17] 13 Gc_0 = true := by decide +kernel

end VSCert.W13
