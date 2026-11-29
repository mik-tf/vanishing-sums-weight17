import VanishingSums.T9c
import VSCert.W17.Data
import VSCert.W17.T0
import VSCert.W17.T1
import VSCert.W17.T2
import VSCert.W17.T3
import VSCert.W17.T4
import VSCert.W17.T5
import VSCert.W17.T6
import VSCert.W17.T7
import VSCert.W17.T8
import VSCert.W17.T9
import VSCert.W17.T10
import VSCert.W17.T11
import VSCert.W17.T12
import VSCert.W17.T13
import VSCert.W17.T14
import VSCert.W17.T15
import VSCert.W17.T16
import VSCert.W17.T17
import VSCert.W17.T18
import VSCert.W17.T19
import VSCert.W17.T20
import VSCert.W17.T21
import VSCert.W17.T22
import VSCert.W17.T23
import VSCert.W17.T24
import VSCert.W17.T25
import VSCert.W17.T26
import VSCert.W17.T27
import VSCert.W17.T28
import VSCert.W17.T29
import VSCert.W17.T30
import VSCert.W17.T31
import VSCert.W17.T32
import VSCert.W17.T33
import VSCert.W17.T34
import VSCert.W17.T35
import VSCert.W17.T36
open VanishingSums VanishingSums.Search
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace VSCert.W17

def Ps : List (List TJob) := [TJ_0,TJ_1,TJ_2,TJ_3,TJ_4,TJ_5,TJ_6,TJ_7,TJ_8,TJ_9,TJ_10,TJ_11,TJ_12,TJ_13,TJ_14,TJ_15,TJ_16,TJ_17,TJ_18,TJ_19,TJ_20,TJ_21,TJ_22,TJ_23,TJ_24,TJ_25,TJ_26,TJ_27,TJ_28,TJ_29,TJ_30,TJ_31,TJ_32,TJ_33,TJ_34,TJ_35,TJ_36]
def KBs : List (List (List Nat)) := [KB_0,KB_1,KB_2,KB_3,KB_4,KB_5,KB_6,KB_7,KB_8,KB_9,KB_10,KB_11,KB_12,KB_13,KB_14,KB_15,KB_16,KB_17,KB_18,KB_19,KB_20,KB_21,KB_22,KB_23,KB_24,KB_25,KB_26,KB_27,KB_28,KB_29,KB_30,KB_31,KB_32,KB_33,KB_34,KB_35,KB_36]
def T : List TJob := Ps.flatten

end VSCert.W17
