import VanishingSums.T9c
import VSCert.W17.Keys
open VanishingSums VanishingSums.Search
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option profiler true
set_option profiler.threshold 1000

namespace VSCert.W17

theorem cov_0 : covChunk (unionAt KBs 0) 0 (some 290494237036369022669411704896154216558019061117537312472859112838494189286158085236572824862164917) Cw = true := by decide +kernel

end VSCert.W17
