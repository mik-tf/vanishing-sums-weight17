import VanishingSums.T9c
import VSCert.W13.Data
import VSCert.W13.T0
import VSCert.W13.T1
open VanishingSums VanishingSums.Search
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace VSCert.W13

def Ps : List (List TJob) := [TJ_0,TJ_1]
def KBs : List (List (List Nat)) := [KB_0,KB_1]
def T : List TJob := Ps.flatten

end VSCert.W13
