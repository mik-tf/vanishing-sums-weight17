import VanishingSums.T9c
import VanishingSums.Cert
import VSCert.W9.Data
open VanishingSums VanishingSums.Search
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace VSCert.W10

def F0_0 : List Nat := [0]
def C_0 : List (List Nat) := [[0]]
def F0_1 : List Nat := [0,0]
def C_1 : List (List Nat) := [[0,0]]
def F0_2 : List Nat := [0,0,0]
def C_2 : List (List Nat) := [[0,0,0]]
def F0_3 : List Nat := [0]
def C_3 : List (List Nat) := [[0],[85085,425425]]
def F0_4 : List Nat := [0,425425]
def C_4 : List (List Nat) := [[0,425425]]
def F0_5 : List Nat := [0,340340]
def C_5 : List (List Nat) := [[0,340340]]
def F0_6 : List Nat := [0,170170]
def C_6 : List (List Nat) := [[0,170170]]
def F0_7 : List Nat := [0,85085]
def C_7 : List (List Nat) := [[0,85085]]
def F0_8 : List Nat := [0,0]
def C_8 : List (List Nat) := [[0,0]]
def F0_9 : List Nat := [0]
def C_9 : List (List Nat) := [[0],[85085,425425],[51051,153153,357357,459459]]

def Gc_0 : List Grp := [{ p := 3, a := 1, f0 := F0_0, C := C_0, split := Split.job },
 { p := 3, a := 2, f0 := F0_1, C := C_1, split := Split.job },
 { p := 3, a := 3, f0 := F0_2, C := C_2, split := Split.job },
 { p := 5, a := 1, f0 := F0_3, C := C_3, split := Split.job },
 { p := 5, a := 2, f0 := F0_4, C := C_4, split := Split.job },
 { p := 5, a := 2, f0 := F0_5, C := C_5, split := Split.job },
 { p := 5, a := 2, f0 := F0_6, C := C_6, split := Split.job },
 { p := 5, a := 2, f0 := F0_7, C := C_7, split := Split.job },
 { p := 5, a := 2, f0 := F0_8, C := C_8, split := Split.job },
 { p := 7, a := 1, f0 := F0_9, C := C_9, split := Split.job }]

def Gp : List (List Grp) := [Gc_0]
def G : List Grp := Gp.flatten

def Cw : List Nat := [15692754380103165741613762675019411444478499144265578229068,15692754407859749442926821692239964491113703032441133187045,15692754407859749444441518050297994706057769150283162959845,15692754407859749444693968005073707733214652597376013241410,15692754407860146511615132952386737599357968284083382227050,15692754407860278869359268804711657678250038448913963211975]
def ts : List Nat := [0]
def Lp : List (Nat × List (List Nat)) := [(3,[[255255,0]]),(5,[[255255,0],[340340,170170,0]]),(7,[[255255,0],[340340,170170,0],[408408,306306,204204,102102,0]])]
def Lb : List (List Nat) := VSCert.W9.Lb ++ (VSCert.W9.Cw).map (unpack 9)

end VSCert.W10
