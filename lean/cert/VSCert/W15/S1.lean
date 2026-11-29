import VanishingSums.T9c
import VSCert.W15.Data
open VanishingSums VanishingSums.Search
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option profiler true
set_option profiler.threshold 1000

namespace VSCert.W15

def SJ_1 : List SJob := [{ p := 11, a := 1, f0 := F0_53, C := C_53, i0 := 0, i1 := 9 },
 { p := 13, a := 1, f0 := F0_54, C := C_54, i0 := 0, i1 := 2 }]

theorem sj_1 : SJ_1.all (sjobOK 510510 [2,3,5,7,11,13,17]) = true := by decide +kernel

end VSCert.W15
