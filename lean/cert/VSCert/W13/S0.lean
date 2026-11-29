import VanishingSums.T9c
import VSCert.W13.Data
open VanishingSums VanishingSums.Search
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option profiler true
set_option profiler.threshold 1000

namespace VSCert.W13

def SJ_0 : List SJob := [{ p := 3, a := 1, f0 := F0_0, C := C_0, i0 := 0, i1 := 1 },
 { p := 3, a := 2, f0 := F0_1, C := C_1, i0 := 0, i1 := 1 },
 { p := 3, a := 3, f0 := F0_2, C := C_2, i0 := 0, i1 := 1 },
 { p := 3, a := 4, f0 := F0_3, C := C_3, i0 := 0, i1 := 1 },
 { p := 5, a := 1, f0 := F0_4, C := C_4, i0 := 0, i1 := 2 },
 { p := 5, a := 2, f0 := F0_5, C := C_5, i0 := 0, i1 := 3 },
 { p := 5, a := 2, f0 := F0_6, C := C_6, i0 := 0, i1 := 1 },
 { p := 5, a := 2, f0 := F0_7, C := C_7, i0 := 0, i1 := 1 },
 { p := 5, a := 2, f0 := F0_8, C := C_8, i0 := 0, i1 := 3 },
 { p := 5, a := 2, f0 := F0_9, C := C_9, i0 := 0, i1 := 4 },
 { p := 7, a := 1, f0 := F0_10, C := C_10, i0 := 0, i1 := 39 },
 { p := 11, a := 1, f0 := F0_11, C := C_11, i0 := 0, i1 := 2 },
 { p := 13, a := 1, f0 := F0_12, C := C_12, i0 := 0, i1 := 1 }]

theorem sj_0 : SJ_0.all (sjobOK 510510 [2,3,5,7,11,13,17]) = true := by decide +kernel

end VSCert.W13
