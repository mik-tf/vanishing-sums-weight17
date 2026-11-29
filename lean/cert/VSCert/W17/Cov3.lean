import VanishingSums.T9c
import VSCert.W17.Keys
open VanishingSums VanishingSums.Search
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option profiler true
set_option profiler.threshold 1000

namespace VSCert.W17

theorem cov_3 : covChunk (unionAt KBs 3) 290494237036374499349920922071428644704172807976006875624990077706928648176871751653174349896058805 (some 290494237077588485506548979125201440546752443790486242738935815937235119748339400384607801826064397) Cw = true := by decide +kernel

end VSCert.W17
