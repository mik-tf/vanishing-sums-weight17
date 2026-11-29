import VanishingSums.T9c
import VSCert.W3.Data
open VanishingSums VanishingSums.Search
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option profiler true
set_option profiler.threshold 1000

namespace VSCert.W3

def TJ_0 : List TJob := [{ p := 3, a := 1, f0 := F0_0, C := C_0, pre := [], lo := 0, hi := 1000000, hints := [0], keys := [432345653445996916] }]
def KB_0 : List (List Nat) := [[432345653445996916]]

theorem tj_0 : TJ_0.all (tjobOK 510510 [2,3,5,7,11,13,17] 3) = true := by decide +kernel
theorem bkt_0 : bucketOK (TJ_0.flatMap (·.keys)) ts KB_0 = true := by decide +kernel

end VSCert.W3
