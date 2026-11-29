import VanishingSums.T9c
import VSCert.W17.Data
open VanishingSums VanishingSums.Search
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option profiler true
set_option profiler.threshold 1000

namespace VSCert.W17

def TJ_0 : List TJob := [{ p := 3, a := 1, f0 := F0_0, C := C_0, pre := [], lo := 0, hi := 1000000, hints := [], keys := [] },
 { p := 3, a := 2, f0 := F0_1, C := C_1, pre := [], lo := 0, hi := 1000000, hints := [], keys := [] },
 { p := 3, a := 3, f0 := F0_2, C := C_2, pre := [], lo := 0, hi := 1000000, hints := [], keys := [] },
 { p := 3, a := 4, f0 := F0_3, C := C_3, pre := [], lo := 0, hi := 1000000, hints := [], keys := [] },
 { p := 3, a := 5, f0 := F0_4, C := C_4, pre := [], lo := 0, hi := 1000000, hints := [], keys := [] },
 { p := 5, a := 1, f0 := F0_5, C := C_5, pre := [], lo := 0, hi := 1000000, hints := [], keys := [] },
 { p := 5, a := 2, f0 := F0_6, C := C_6, pre := [], lo := 0, hi := 1000000, hints := [], keys := [] },
 { p := 5, a := 2, f0 := F0_7, C := C_7, pre := [], lo := 0, hi := 1000000, hints := [], keys := [] },
 { p := 5, a := 2, f0 := F0_8, C := C_8, pre := [], lo := 0, hi := 1000000, hints := [], keys := [] },
 { p := 5, a := 2, f0 := F0_9, C := C_9, pre := [], lo := 0, hi := 1000000, hints := [], keys := [] },
 { p := 5, a := 2, f0 := F0_10, C := C_10, pre := [], lo := 0, hi := 1000000, hints := [], keys := [] },
 { p := 5, a := 3, f0 := F0_11, C := C_11, pre := [], lo := 0, hi := 1000000, hints := [], keys := [] },
 { p := 5, a := 3, f0 := F0_12, C := C_12, pre := [], lo := 0, hi := 1000000, hints := [], keys := [] },
 { p := 5, a := 3, f0 := F0_13, C := C_13, pre := [], lo := 0, hi := 1000000, hints := [], keys := [] },
 { p := 5, a := 3, f0 := F0_14, C := C_14, pre := [], lo := 0, hi := 1000000, hints := [], keys := [] },
 { p := 5, a := 3, f0 := F0_15, C := C_15, pre := [], lo := 0, hi := 1000000, hints := [], keys := [] },
 { p := 5, a := 3, f0 := F0_16, C := C_16, pre := [], lo := 0, hi := 1000000, hints := [], keys := [] },
 { p := 5, a := 3, f0 := F0_17, C := C_17, pre := [], lo := 0, hi := 1000000, hints := [], keys := [] },
 { p := 5, a := 3, f0 := F0_18, C := C_18, pre := [], lo := 0, hi := 1000000, hints := [], keys := [] },
 { p := 5, a := 3, f0 := F0_19, C := C_19, pre := [], lo := 0, hi := 1000000, hints := [], keys := [] },
 { p := 5, a := 3, f0 := F0_20, C := C_20, pre := [], lo := 0, hi := 1000000, hints := [], keys := [] },
 { p := 5, a := 3, f0 := F0_21, C := C_21, pre := [], lo := 0, hi := 1000000, hints := [], keys := [] },
 { p := 5, a := 3, f0 := F0_22, C := C_22, pre := [], lo := 0, hi := 1000000, hints := [], keys := [] }]
def KB_0 : List (List Nat) := [[],[],[],[],[],[],[],[],[]]

theorem tj_0 : TJ_0.all (tjobOK 510510 [2,3,5,7,11,13,17] 17) = true := by decide +kernel
theorem bkt_0 : bucketOK (TJ_0.flatMap (·.keys)) ts KB_0 = true := by decide +kernel

end VSCert.W17
