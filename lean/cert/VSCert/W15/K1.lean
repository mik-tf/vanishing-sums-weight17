import VanishingSums.T9c
import VSCert.W15.Data
open VanishingSums VanishingSums.Search
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option profiler true
set_option profiler.threshold 1000

namespace VSCert.W15

def KJ_1 : List CJob := [{ p := 7, a := 2, f0 := F0_50, C := C_50, b0 := 0, b1 := 1000000, c0 := 0, c1 := 1000000 },
 { p := 7, a := 2, f0 := F0_51, C := C_51, b0 := 0, b1 := 1000000, c0 := 0, c1 := 1000000 },
 { p := 7, a := 2, f0 := F0_52, C := C_52, b0 := 0, b1 := 1000000, c0 := 0, c1 := 1000000 },
 { p := 11, a := 1, f0 := F0_53, C := C_53, b0 := 0, b1 := 1000000, c0 := 0, c1 := 1000000 },
 { p := 13, a := 1, f0 := F0_54, C := C_54, b0 := 0, b1 := 1000000, c0 := 0, c1 := 1000000 }]

theorem kj_1 : KJ_1.all (cjobOK 510510 [2,3,5,7,11,13,17] 15 Lp) = true := by decide +kernel

end VSCert.W15
