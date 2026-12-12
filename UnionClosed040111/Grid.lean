module

public import UnionClosed040111.EntropyBounds

@[expose] public section

namespace UnionClosed040111.Cert
open Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000

def coord (a : ℕ) := xVal a / (N:ℝ)
def lower (a : ℕ) := low a / (S:ℝ)
def upper (a : ℕ) := high a / (S:ℝ)
def mult (a i : ℕ) := field a i 72 / (P:ℝ)
def score (r : ℕ) := entry r 3 / (P:ℝ) - 1
def feature (r : ℕ) := entry r 4 / (P:ℝ) - 1

def potential (b : Band) (x y : ℕ) :=
  mult x 1*(coord y - 59889/100000) + mult x 2*(upper y - b.lo/(N:ℝ)) +
  mult x 3*(b.hi/(N:ℝ) - lower y)

def cost (x y r u : ℕ) : ℝ :=
  let m := N^2 - xVal x*xVal y
  let a := xVal y * (N-xVal x)
  let z := a + xVal x * (N-xVal y)
  (5*countKL a z (entry r 2) + countKL u (4*m) (entry r 0) +
    countKL (5*z-u) m (entry r 1)) / (5*(N:ℝ)^2)

def kernel (x y r u : ℕ) :=
  6/7 * binEntropy (coord x * coord y) +
    4/7 * ((1-coord x * coord y)*score r - 3/2*cost x y r u)

theorem grid_bound {b : Band} {x y r u : ℕ}
    (hx : xVal x ≤ N) (hy : xVal y ≤ N) (h : checkGrid b x y r u = true) :
    (1+1/10000000)*(upper x + upper y)/2 + potential b x y + potential b y x ≤
      kernel x y r u := by
  let t := xVal x * xVal y
  let m := N^2 - t
  let a := xVal y * (N-xVal x)
  let z := a + xVal x * (N-xVal y)
  let v := 5*z-u
  have ht : t ≤ N^2 := by rw [sq]; exact Nat.mul_le_mul hx hy
  simp only [checkGrid, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq, Nat.sub_eq, Nat.pow_eq,
    Nat.mul_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hu,_⟩,hv⟩,h1⟩,h2⟩,h3⟩,hc⟩ := h
  have k1 := cost_bound a z (entry r 2) (by unfold z; omega) h1
  have k2 := cost_bound u (4*m) (entry r 0) hu h2
  have k3 := cost_bound v m (entry r 1) hv h3
  have kl := (h_enclosure t (N^2) (by exact Nat.pow_pos N_pos) ht).1
  have hm : (m:ℝ) = (N:ℝ)^2 - ↑t := by rw [show m = N^2 - t from rfl, Nat.cast_sub ht, Nat.cast_pow]
  have hxy : coord x * coord y = (t:ℝ)/↑(N^2) := by
    unfold coord t
    rw [Nat.cast_mul,Nat.cast_pow,div_mul_div_comm,sq]
  have hk : kernel x y r u = 6/7*binEntropy ((t:ℝ)/↑(N^2)) +
      4/7*((m:ℝ)/↑(N^2)*score r - 3/2*cost x y r u) := by
    rw [kernel,hxy,hm,sub_div, Nat.cast_pow,div_self (by norm_num [N])]
  have hk' : cost x y r u = (5*countKL a z (entry r 2) + countKL u (4*m) (entry r 0) +
      countKL v m (entry r 1)) / (5*(N:ℝ)^2) := rfl
  rw [hk,hk']
  have hi := (Nat.cast_le (α := ℝ)).mpr hc
  simp only [potPos,potNeg,Nat.add_eq,Nat.mul_eq] at hi
  rw [show xVal x * xVal y = t from rfl,show N^2-t=m from rfl,
    show xVal y*(N-xVal x)=a from rfl, show a+xVal x*(N-xVal y)=z from rfl,
    show 5*z-u=v from rfl] at hi
  rw [show N^2-t=m from rfl] at kl
  unfold potential mult coord lower upper score
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,N,P,S] at hi k1 k2 k3 kl ⊢
  linarith only [hi,k1,k2,k3,kl]

lemma shape_spec {b : Band} (h : Verified b) :
    ((((0 < b.lo ∧ b.lo < b.hi) ∧ 2 ≤ b.nodes) ∧ xVal (node b 0) = 0) ∧
       xVal (node b (b.nodes-1)) = N) ∧
    (∀ i, i < b.nodes → endpoint (node b i) = true) ∧
    (∀ i, i < b.nodes-1 → interval (node b i) (node b (i+1)) = true) ∧
    (∀ i, i < b.refs → feasible (refAt b i) = true) := by
  have hh := h.shape_ok
  simp only [shape,Nat.sub_eq,Nat.add_eq,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq,Nat.ble_eq] at hh
  exact ⟨hh.1.1.1,batch_spec hh.1.1.2,batch_spec hh.1.2,batch_spec hh.2⟩

lemma node_le {b : Band} (h : Verified b) {i : ℕ} (hi : i < b.nodes) :
    xVal (node b i) ≤ N := by
  have ht := (shape_spec h).2.1 i hi
  simp only [endpoint,Bool.and_eq_true,Nat.ble_eq] at ht
  exact ht.1.1

theorem pointwise {b : Band} (h : Verified b) (i j : ℕ) (hij : i ≤ j) (hj : j < b.nodes) :
    ∃ k u : ℕ, k < b.refs ∧ checkGrid b (node b i) (node b j) (refAt b k) u = true ∧
    (1+1/10000000)*(upper (node b i) + upper (node b j))/2 +
      potential b (node b i) (node b j) + potential b (node b j) (node b i) ≤
      kernel (node b i) (node b j) (refAt b k) u := by
  have hi := hij.trans_lt hj
  obtain ⟨w,hw⟩ := h.grid_ok i hi j hij hj
  change (Nat.blt (w%256) b.refs &&
    checkGrid b (node b i) (node b j) (refAt b (w%256)) (w/256)) = true at hw
  rw [Bool.and_eq_true,Nat.blt_eq] at hw
  exact ⟨_,_,hw.1,hw.2,grid_bound (node_le h hi) (node_le h hj) hw.2⟩

end
end UnionClosed040111.Cert
