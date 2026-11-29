import VanishingSums.T9c
import VSCert.W16.Data
import VSCert.W16.T0
import VSCert.W16.T1
import VSCert.W16.T2
import VSCert.W16.T3
import VSCert.W16.T4
import VSCert.W16.T5
import VSCert.W16.T6
import VSCert.W16.T7
import VSCert.W16.T8
import VSCert.W16.T9
import VSCert.W16.T10
import VSCert.W16.T11
import VSCert.W16.T12
import VSCert.W16.T13
open VanishingSums VanishingSums.Search
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace VSCert.W16

def Ps : List (List TJob) := [TJ_0,TJ_1,TJ_2,TJ_3,TJ_4,TJ_5,TJ_6,TJ_7,TJ_8,TJ_9,TJ_10,TJ_11,TJ_12,TJ_13]
def KBs : List (List (List Nat)) := [KB_0,KB_1,KB_2,KB_3,KB_4,KB_5,KB_6,KB_7,KB_8,KB_9,KB_10,KB_11,KB_12,KB_13]
def T : List TJob := Ps.flatten

end VSCert.W16
