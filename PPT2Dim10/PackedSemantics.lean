module

public import PPT2Dim10.Schur
public import PPT2Dim10.PackProof
public import PPT2Dim10.Choi
public import PPT2Dim10.Remainder
public import PPT2Dim10.FactorChecks

@[expose] public section

namespace QCh
open Matrix Finset
open scoped Kronecker
noncomputable section
set_option maxHeartbeats 1000000

def Same (a b : Tab) := ∀ i j : ℕ, i < 100 → j < 100 → a i j = b i j

structure Checked : Prop where
  sqtest : Same ss (prodT 100 ls ls)
  cutest : Same cs (prodT 100 ss ls)
  aptest : Same ap (prodT 308 xf yf)
  factors : every 308 factorTest = true
  errors : every 10 errRow = true

lemma total_congr {f g : ℕ → ℤ} {n : ℕ} (h : ∀ i < n, f i = g i) : total n f = total n g := by
  rw [total_range, total_range]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

lemma total_pair (f : ℕ → ℤ) :
    total 100 f = total 10 (fun i => total 10 (fun j => f (10*i+j))) := by
  have h (n : ℕ) (g : ℕ → ℤ) : total n g = ∑ i : Fin n, g i := by
    rw [total_range, Fin.sum_univ_eq_sum_range]
  simp only [h]
  rw [← Equiv.sum_comp (finProdFinEquiv : Cell ≃ Fin 100), Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change f (j.val + 10*i.val) = f (10*i.val + j.val)
  rw [Nat.add_comm]

lemma combine {x y t : Tab} (h : Same t (prodT 100 x y))
    {i j a b : ℕ} (hi : i < 10) (hj : j < 10) (ha : a < 10) (hb : b < 10) :
    unSuper t i j a b = compose (unSuper x) (unSuper y) i j a b := by
  rw [unSuper, h _ _ (by omega) (by omega), prodT, total_pair]
  rfl

lemma unwrap (A : Four) {i j a b : ℕ} (_hi : i < 10) (hj : j < 10) (_ha : a < 10) (hb : b < 10) :
    unSuper (superZ A) i j a b = A i j a b := by
  unfold unSuper superZ
  congr 1 <;> omega

lemma Checked.square {i j a b : ℕ} (h : Checked)
    (hi : i < 10) (hj : j < 10) (ha : a < 10) (hb : b < 10) :
    unSuper ss i j a b = QCh.square i j a b := by
  rw [combine h.sqtest hi hj ha hb]
  unfold QCh.square compose
  apply total_congr
  intro u hu
  apply total_congr
  intro v hv
  rw [ls, unwrap _ hi hj hu hv, unwrap _ hu hv ha hb]

lemma Checked.cube {i j a b : ℕ} (h : Checked)
    (hi : i < 10) (hj : j < 10) (ha : a < 10) (hb : b < 10) :
    unSuper cs i j a b = QCh.cube i j a b := by
  rw [combine h.cutest hi hj ha hb]
  unfold QCh.cube compose
  apply total_congr
  intro u hu
  apply total_congr
  intro v hv
  rw [h.square hi hj hu hv, ls, unwrap _ hu hv ha hb]

def products : Big ℝ := ∑ k : Fin 308, (m10 (leftF k) ⊗ₖ m10 (rightF k))

lemma Checked.products_sep (h : Checked) : Sep products := by
  apply Sep.sum
  intro k _
  have g := every_iff.mp h.factors k k.isLt
  obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp g
  have hlm : m10 (leftF k) = ((1 <<< leftShift k : ℕ) : ℝ) • m10 (leftCore k) := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, m10, mat_apply, leftF, Int.cast_mul,
      Int.cast_natCast, mul_comm]
  have hrm : m10 (rightF k) = ((1 <<< rightShift k : ℕ) : ℝ) • m10 (rightCore k) := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, m10, mat_apply, rightF, Int.cast_mul,
      Int.cast_natCast, mul_comm]
  rw [hlm, hrm]
  exact sep_kron ((checked_psd hl).smul (Nat.cast_nonneg _))
    ((checked_psd hr).smul (Nat.cast_nonneg _))

lemma Checked.approx_sep (h : Checked) : Sep (big approxFast) := by
  let X : Mat ℝ := diagonal fun i => (inFac i : ℝ)
  let Y : Mat ℝ := diagonal fun i => (outFac i : ℝ)
  convert h.products_sep.localMap X Y using 1
  let d : Cell → ℝ := fun u => (inFac u.1 : ℝ) * (outFac u.2 : ℝ)
  have e : X ⊗ₖ Y = diagonal d := by
    ext ⟨i,a⟩ ⟨j,b⟩
    simp [X, Y, d, Matrix.diagonal_apply, ite_and]
    split_ifs <;> rfl
  rw [localMap, e, diagonal_transpose]
  ext ⟨i,a⟩ ⟨j,b⟩
  have ht := h.aptest (10*i.val+j.val) (10*a.val+b.val) (by omega) (by omega)
  rw [big_apply, approxFast, unSuper, ht, prodT, mul_diagonal, diagonal_mul]
  have hi : (10*i.val+j.val)/10 = i.val := by omega
  have hj : (10*i.val+j.val)%10 = j.val := by omega
  have ha : (10*a.val+b.val)/10 = a.val := by omega
  have hb : (10*a.val+b.val)%10 = b.val := by omega
  simp only [Int.cast_mul, total_cast, xf, yf, hi, hj, ha, hb, products, Matrix.sum_apply,
    kroneckerMap_apply, m10, mat_apply, d]
  ring

end
end QCh
