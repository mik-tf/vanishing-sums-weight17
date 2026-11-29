import VanishingSums.T9c
import VSCert.W13.Data
open VanishingSums VanishingSums.Search
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option profiler true
set_option profiler.threshold 1000

namespace VSCert.W13

def KJ_0 : List CJob := [{ p := 3, a := 1, f0 := F0_0, C := C_0, b0 := 0, b1 := 1000000, c0 := 0, c1 := 1000000 },
 { p := 3, a := 2, f0 := F0_1, C := C_1, b0 := 0, b1 := 1000000, c0 := 0, c1 := 1000000 },
 { p := 3, a := 3, f0 := F0_2, C := C_2, b0 := 0, b1 := 1000000, c0 := 0, c1 := 1000000 },
 { p := 3, a := 4, f0 := F0_3, C := C_3, b0 := 0, b1 := 1000000, c0 := 0, c1 := 1000000 },
 { p := 5, a := 1, f0 := F0_4, C := C_4, b0 := 0, b1 := 1000000, c0 := 0, c1 := 1000000 },
 { p := 5, a := 2, f0 := F0_5, C := C_5, b0 := 0, b1 := 1000000, c0 := 0, c1 := 1000000 },
 { p := 5, a := 2, f0 := F0_6, C := C_6, b0 := 0, b1 := 1000000, c0 := 0, c1 := 1000000 },
 { p := 5, a := 2, f0 := F0_7, C := C_7, b0 := 0, b1 := 1000000, c0 := 0, c1 := 1000000 },
 { p := 5, a := 2, f0 := F0_8, C := C_8, b0 := 0, b1 := 1000000, c0 := 0, c1 := 1000000 },
 { p := 5, a := 2, f0 := F0_9, C := C_9, b0 := 0, b1 := 1000000, c0 := 0, c1 := 1000000 },
 { p := 7, a := 1, f0 := F0_10, C := C_10, b0 := 0, b1 := 1000000, c0 := 0, c1 := 1000000 },
 { p := 11, a := 1, f0 := F0_11, C := C_11, b0 := 0, b1 := 1000000, c0 := 0, c1 := 1000000 },
 { p := 13, a := 1, f0 := F0_12, C := C_12, b0 := 0, b1 := 1000000, c0 := 0, c1 := 1000000 }]

theorem kj_0 : KJ_0.all (cjobOK 510510 [2,3,5,7,11,13,17] 13 Lp) = true := by decide +kernel

end VSCert.W13
