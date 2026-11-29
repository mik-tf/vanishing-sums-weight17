import VanishingSums.T9c
import VSCert.W15.Data
import VSCert.W15.T0
import VSCert.W15.T1
import VSCert.W15.T2
import VSCert.W15.T3
import VSCert.W15.T4
import VSCert.W15.T5
open VanishingSums VanishingSums.Search
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace VSCert.W15

def Ps : List (List TJob) := [TJ_0,TJ_1,TJ_2,TJ_3,TJ_4,TJ_5]
def KBs : List (List (List Nat)) := [KB_0,KB_1,KB_2,KB_3,KB_4,KB_5]
def T : List TJob := Ps.flatten

end VSCert.W15
