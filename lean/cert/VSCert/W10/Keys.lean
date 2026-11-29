import VanishingSums.T9c
import VSCert.W10.Data
import VSCert.W10.T0
open VanishingSums VanishingSums.Search
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace VSCert.W10

def Ps : List (List TJob) := [TJ_0]
def KBs : List (List (List Nat)) := [KB_0]
def T : List TJob := Ps.flatten

end VSCert.W10
