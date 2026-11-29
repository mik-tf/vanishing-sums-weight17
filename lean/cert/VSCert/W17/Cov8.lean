import VanishingSums.T9c
import VSCert.W17.Keys
open VanishingSums VanishingSums.Search
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option profiler true
set_option profiler.threshold 1000

namespace VSCert.W17

theorem cov_8 : covChunk (unionAt KBs 8) 290494237338621543301395000923179161206674315767768908780015423275222415430970552724978827290183605 (none) Cw = true := by decide +kernel

end VSCert.W17
