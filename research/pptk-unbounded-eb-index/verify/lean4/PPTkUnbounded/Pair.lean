module
public import PPTkUnbounded.Promote

/-! Pair two independently chosen old stages. For words (i,j) and (u,v), the
label (i,v) kills the first word on the first factor and the second word
on the second factor. This supplies every cross term required by the tiles. -/

@[expose] public section
namespace PPT
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section

variable {A B I J N Q R : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype B]
  {k : ℕ} {δ : ℝ}

structure Tests (k : ℕ) (N Q I A : Type) [Fintype A] [DecidableEq A] [Fintype I] (δ : ℝ) where
  T : MapR A A
  good : Good T
  nil : T^(k+1) = 0
  e : Vec A
  d : Vec A
  x : Q → I → Vec A
  y : Q → I → Vec A
  er : RV e
  yr : ∀ q i, RV (y q i)
  dr : RV d
  xr : ∀ q i, RV (x q i)
  cover : Covers N e y
  pick : I → I → I
  zero : ∀ q i j, let H := (T^k) (proj (y q (pick i j)));
                   en H (x q i) = 0 ∧ en H (x q j) = 0
  pos : 0 < en ((T^k) (proj e)) d
  err : ∀ q, en ((T^k) (proj e)) (d - ∑ i, x q i) ≤ δ * en ((T^k) (proj e)) d

lemma pair_error {H : M A} {K : M B} (h : H.PosSemidef) (g : K.PosSemidef)
    {d : Vec A} {e : Vec B} {x : I → Vec A} {y : J → Vec B}
    (p : 0 < en H d) (q : 0 < en K e) {t : ℝ} (ht : t ≤ 1) (ht' : 10*t ≤ δ)
    (u : en H (d - ∑ i, x i) ≤ t * en H d)
    (v : en K (e - ∑ i, y i) ≤ t * en K e) :
    en (H ⊗ₖ K) (vt d e - ∑ i : I × J, vt (x i.1) (y i.2)) ≤ δ * en (H ⊗ₖ K) (vt d e) := by
  let a := ∑ i, x i
  let b := ∑ j, y j
  have eq : vt d e - ∑ i : I × J, vt (x i.1) (y i.2) = vt (d-a) e + vt a (e-b) := by
    funext w
    simp only [vt, a, b, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Fintype.sum_prod_type,
      ← mul_sum, ← sum_mul]
    ring
  have ca : en H a ≤ 4 * en H d := by
    have z := en_sub_le h d (d-a)
    rw [sub_sub_cancel] at z
    change en H (d-a) ≤ t * en H d at u
    linarith only [z,u,mul_le_mul_of_nonneg_right ht p.le]
  rw [eq, en_vt]
  apply le_trans (en_add_le (h.kronecker g) _ _)
  rw [en_vt, en_vt]
  have z := mul_le_mul ca v (en_nn g _) (by linarith)
  change en H (d-a) ≤ t * en H d at u
  change en H a * en K (e-b) ≤ 4 * en H d * (t * en K e) at z
  linarith only [mul_le_mul_of_nonneg_right u q.le, z,
    mul_le_mul_of_nonneg_right ht' (mul_pos p q).le]

variable [DecidableEq A] [DecidableEq B]

lemma par_score (T : MapR A A) (S : MapR B B) (n : ℕ)
    (x u : Vec A) (y v : Vec B) :
    en ((par T S ^ n) (proj (vt x y))) (vt u v) =
    en ((T ^ n) (proj x)) u * en ((S ^ n) (proj y)) v := by
  rw [proj_vt, par_pow, en_vt]

def pairTests {t : ℝ} (ht : t ≤ 1) (ht' : 10*t ≤ δ)
    (s : Stage k N Q I A t) (u : Stage k (N × I) R J B t) :
    Tests k N (Q × R) (I × J) (A × B) δ where
  T := par s.T u.T
  good := s.good.par u.good
  nil := by
    apply ext_kron
    intro X Y
    rw [par_pow, s.nil]
    simp
  e := vt s.e u.e
  d := vt s.d u.d
  x q i := vt (s.x q.1 i.1) (u.x q.2 i.2)
  y q i := vt (s.y q.1 i.1) (u.y q.2 i.2)
  er := s.er.vt u.er
  yr q i := (s.yr _ _).vt (u.yr _ _)
  dr := s.dr.vt u.dr
  xr q i := (s.xr _ _).vt (u.xr _ _)
  cover := s.cover.pair u.cover
  pick i j := (i.1,j.2)
  zero q i j := by
    dsimp
    rw [par_score, par_score, s.hit, u.hit, zero_mul, mul_zero]
    exact ⟨rfl,rfl⟩
  pos := by rw [par_score]; exact mul_pos s.pos u.pos
  err q := by
    rw [proj_vt, par_pow]
    exact pair_error (s.good.pow_psd _ (proj_psd _)) (u.good.pow_psd _ (proj_psd _))
      s.pos u.pos ht ht' (s.err q.1) (u.err q.2)
