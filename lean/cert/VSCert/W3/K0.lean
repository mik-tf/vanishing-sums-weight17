import VanishingSums.T9c
import VSCert.W3.Data
open VanishingSums VanishingSums.Search
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option profiler true
set_option profiler.threshold 1000

namespace VSCert.W3

def KJ_0 : List CJob := [{ p := 3, a := 1, f0 := F0_0, C := C_0, b0 := 0, b1 := 1000000, c0 := 0, c1 := 1000000 }]

theorem kj_0 : KJ_0.all (cjobOK 510510 [2,3,5,7,11,13,17] 3 Lp) = true := by decide +kernel

end VSCert.W3
