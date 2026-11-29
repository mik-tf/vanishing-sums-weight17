import VanishingSums.T9c
import VanishingSums.Cert
import VSCert.W2.Data
open VanishingSums VanishingSums.Search
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace VSCert.W3

def F0_0 : List Nat := [0]
def C_0 : List (List Nat) := [[0]]

def Gc_0 : List Grp := [{ p := 3, a := 1, f0 := F0_0, C := C_0, split := Split.job }]

def Gp : List (List Grp) := [Gc_0]
def G : List Grp := Gp.flatten

def Cw : List Nat := [432345653445996916]
def ts : List Nat := [0]
def Lp : List (Nat × List (List Nat)) := [(3,[[255255,0]])]
def Lb : List (List Nat) := VSCert.W2.Lb ++ (VSCert.W2.Cw).map (unpack 2)

end VSCert.W3
