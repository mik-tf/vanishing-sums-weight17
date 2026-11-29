import VanishingSums.T9c
import VSCert.W13.Keys
open VanishingSums VanishingSums.Search
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option profiler true
set_option profiler.threshold 1000

namespace VSCert.W13

theorem cov_0 : covChunk (unionAt KBs 0) 0 (none) Cw = true := by decide +kernel

end VSCert.W13
