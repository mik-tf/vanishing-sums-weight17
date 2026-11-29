import VanishingSums.T9c
import VSCert.W14.Data
import VSCert.W14.T0
import VSCert.W14.T1
import VSCert.W14.T2
open VanishingSums VanishingSums.Search
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace VSCert.W14

def Ps : List (List TJob) := [TJ_0,TJ_1,TJ_2]
def KBs : List (List (List Nat)) := [KB_0,KB_1,KB_2]
def T : List TJob := Ps.flatten

end VSCert.W14
