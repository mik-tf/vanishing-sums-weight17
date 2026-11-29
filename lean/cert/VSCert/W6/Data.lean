import VanishingSums.T9c
import VanishingSums.Cert
import VSCert.W5.Data
open VanishingSums VanishingSums.Search
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace VSCert.W6

def F0_0 : List Nat := [0]
def C_0 : List (List Nat) := [[0]]
def F0_1 : List Nat := [0,0]
def C_1 : List (List Nat) := [[0,0]]
def F0_2 : List Nat := [0]
def C_2 : List (List Nat) := [[0],[85085,425425]]

def Gc_0 : List Grp := [{ p := 3, a := 1, f0 := F0_0, C := C_0, split := Split.job },
 { p := 3, a := 2, f0 := F0_1, C := C_1, split := Split.job },
 { p := 5, a := 1, f0 := F0_2, C := C_2, split := Split.job }]

def Gp : List (List Grp) := [Gc_0]
def G : List Grp := Gp.flatten

def Cw : List Nat := [124615125890621197026513296367104372]
def ts : List Nat := [0]
def Lp : List (Nat × List (List Nat)) := [(3,[[255255,0]]),(5,[[255255,0],[340340,170170,0]])]
def Lb : List (List Nat) := VSCert.W5.Lb ++ (VSCert.W5.Cw).map (unpack 5)

end VSCert.W6
