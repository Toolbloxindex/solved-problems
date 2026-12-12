module

public import UnionClosed040111.Cert.Coverage

@[expose] public section

namespace UnionClosed040111.Cert
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-- S times n h(a/n), rounded down. Truncation at zero is valid by nonnegativity. -/
def entropyFloor (a n : Nat) :=
  n*lnLo n - (a*lnHi a + (n-a)*lnHi (n-a))

/-- The subinterval is [(k-1)/200,k/200]. The upper endpoint can equal one. -/
def lowInterval (k : Nat) : Bool :=
  let pos := (200+k)*lnHi (200+k) + (200-k)*lnHi (200-k)
  let neg := 400*lnLo 200
  let d := 200*300*k*S
  let a := (k-1)*(252*k*S + 25*entropyFloor k 200)
  Nat.ble (pos*d^2) (neg*d^2 + S*(200+k)*a^2)

def lowConstants : Bool :=
  Nat.blt (3*100000*15999*S) (59889*10000*entropyFloor 15999 16000) &&
  Nat.blt (2*lnHi 2*100*16000^2) (13*15999*(16000*lnLo 16000+15999*S)) &&
  Nat.blt (25*100*12*S) (21*99*12*S + 25*100*lnLo 10)

theorem low_intervals : ∀ j : Nat, 20 ≤ j → j < 200 → lowInterval (j+1) = true := by
  have hc : batch (fun i => lowInterval (i+21)) 180 = true := by decide +kernel
  intro j hj hj'
  have he := batch_spec hc (j-20) (by omega)
  rwa [show j-20+21 = j+1 by omega] at he

theorem low_constants : lowConstants = true := by decide +kernel

end UnionClosed040111.Cert
