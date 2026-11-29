import VanishingSums.T9c
import VSCert.W17.Keys
open VanishingSums VanishingSums.Search
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option profiler true
set_option profiler.threshold 1000

namespace VSCert.W17

theorem cov_6 : covChunk (unionAt KBs 6) 290494237187493985875762138880552697281312438048456713621464398034170818583376278928483103795021749 (some 290494237187498886060837219844713996684742386639857776262208515592053666166616049704482803559148977) Cw = true := by decide +kernel

end VSCert.W17
