import VanishingSums.T9c
import VSCert.W17.Keys
open VanishingSums VanishingSums.Search
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option profiler true
set_option profiler.threshold 1000

namespace VSCert.W17

theorem cov_7 : covChunk (unionAt KBs 7) 290494237187498886060837219844713996684742386639857776262208515592053666166616049704482803559148977 (some 290494237338621543301395000923179161206674315767768908780015423275222415430970552724978827290183605) Cw = true := by decide +kernel

end VSCert.W17
