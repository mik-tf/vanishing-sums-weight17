import VanishingSums.T9c
import VSCert.W17.Keys
open VanishingSums VanishingSums.Search
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option profiler true
set_option profiler.threshold 1000

namespace VSCert.W17

theorem cov_5 : covChunk (unionAt KBs 5) 290494237187493409370431882362928934947738297519780290125191554127956776567823838044729197723102641 (some 290494237187493985875762138880552697281312438048456713621464398034170818583376278928483103795021749) Cw = true := by decide +kernel

end VSCert.W17
