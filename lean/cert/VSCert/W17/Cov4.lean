import VanishingSums.T9c
import VSCert.W17.Keys
open VanishingSums VanishingSums.Search
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option profiler true
set_option profiler.threshold 1000

namespace VSCert.W17

theorem cov_4 : covChunk (unionAt KBs 4) 290494237077588485506548979125201440546752443790486242738935815937235119748339400384607801826064397 (some 290494237187493409370431882362928934947738297519780290125191554127956776567823838044729197723102641) Cw = true := by decide +kernel

end VSCert.W17
