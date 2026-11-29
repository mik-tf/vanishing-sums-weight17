import VanishingSums.T9c
import VSCert.W11.Data
import VSCert.W11.T0
open VanishingSums VanishingSums.Search
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace VSCert.W11

def Ps : List (List TJob) := [TJ_0]
def KBs : List (List (List Nat)) := [KB_0]
def T : List TJob := Ps.flatten

end VSCert.W11
