import VanishingSums.T9c
import VSCert.W15.Keys
import VSCert.W15.K0
import VSCert.W15.K1
import VSCert.W15.S0
import VSCert.W15.S1
open VanishingSums VanishingSums.Search
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option profiler true
set_option profiler.threshold 1000

namespace VSCert.W15

def Kp : List (List CJob) := [KJ_0,KJ_1]
def K : List CJob := Kp.flatten
def Sp : List (List SJob) := [SJ_0,SJ_1]
def S : List SJob := Sp.flatten

theorem plan_ok : planOK 510510 [2,3,5,7,11,13,17] 15 G T K S = true := by decide +kernel
theorem hint_ok : hintsOK 510510 T = true := by decide +kernel

end VSCert.W15
