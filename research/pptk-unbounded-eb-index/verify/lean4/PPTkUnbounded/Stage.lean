module
public import PPTkUnbounded.Energy

/-! Inductive invariant. For a finite family of test vectors one question must
work for every vector and every label. The index types Q and I are chosen
before the tolerance. This quantifier order allows the error from all questions
to be made small enough for a single witness. -/

@[expose] public section
namespace PPT
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section

variable {A B I Q N : Type} {k : ℕ} {δ : ℝ} [Fintype A] [DecidableEq A] [Fintype B]
  [DecidableEq B] [Fintype I] [Fintype Q]

def Covers (N : Type) (e : Vec A) (y : Q → I → Vec A) :=
  ∀ v : N → Vec A, ∃ q, ∀ n i, |e ⬝ᵥ v n| ≤ |y q i ⬝ᵥ v n|

structure Stage (k : ℕ) (N Q I A : Type) [Fintype A] [DecidableEq A] [Fintype I] (δ : ℝ) where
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
  hit : ∀ q i, en ((T^k) (proj (y q i))) (x q i) = 0
  pos : 0 < en ((T^k) (proj e)) d
  err : ∀ q, en ((T^k) (proj e)) (d - ∑ i, x q i) ≤ δ * en ((T^k) (proj e)) d

def Reach (k : ℕ) (N : Type) :=
  ∃ (Q I : Type) (_ : Fintype Q) (_ : Fintype I), ∀ δ : ℝ, 0 < δ →
    ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Nonempty A),
      Nonempty (Stage k N Q I A δ)

lemma Good.pow_psd {P : MapR A A} (h : Good P) (n : ℕ) {X : M A} (p : X.PosSemidef) :
    ((P^n) X).PosSemidef := by
  induction n with
  | zero => exact p
  | succ n ih => rw [pow_succ', Module.End.mul_apply]; exact cp_pos h.cp ih

omit [DecidableEq A] in
lemma tensor_score (u v x y : Vec A) :
    trace (atom u v * atom x y) = (u ⬝ᵥ x)^2 * (v ⬝ᵥ y)^2 := by
  rw [← en_proj, ← en_proj, atom, atom, ← mul_kronecker_mul, trace_kronecker]
  rfl

lemma total_le (f : Q → I → ℝ) (hf : ∀ q i, 0 ≤ f q i) (q : Q) :
    ∑ i, f q i ≤ ∑ r, ∑ i, f r i :=
  single_le_sum (f := fun r => ∑ i, f r i) (fun r _ => sum_nonneg fun i _ => hf r i) (mem_univ q)

lemma Stage.detect (s : Stage k Unit Q I A δ)
    (tiny : 2 * Fintype.card Q * δ < 1) : Detected (s.T^k) := by
  let f (q : Q) := s.d - ∑ i, s.x q i
  let Z (q : Q) (i : I) := atom (s.y q i) (s.x q i)
  let W := (2 * Fintype.card I : ℝ) • (∑ q, ∑ i, Z q i) +
    (2:ℝ) • (∑ q, atom s.e (f q)) - atom s.e s.d
  have P : Sep (∑ q, ∑ i, Z q i) := Sep.sum _ _ fun _ _ => Sep.sum _ _ fun _ _ => Sep.pure _ _
  have S : Sep (∑ q, atom s.e (f q)) := Sep.sum _ _ fun _ _ => Sep.pure _ _
  have D := (Sep.pure s.e s.d).ipt
  have t := (Sep.add (P.scale (show (0:ℝ) ≤ 2 * Fintype.card I by positivity))
    (S.scale (show (0:ℝ) ≤ 2 by norm_num))).ipt
  have rwit : RM W := by
    have two : Rq 2 := ⟨2,by norm_num⟩
    have rz (q : Q) (i : I) : RM (Z q i) := (s.yr q i).proj.kron (s.xr q i).proj
    have rf (q : Q) : RM (atom s.e (f q)) := s.er.proj.kron (s.dr.sub (RV.sum (s.xr q))).proj
    exact (((RM.sum fun q => RM.sum (rz q)).smul (two.mul (.nat _))).add
      ((RM.sum rf).smul two)).sub (s.er.proj.kron s.dr.proj)
  refine ⟨W, rwit, ⟨fun i j a b => congrArg₂ (· - ·) (t.fst i j a b) (D.fst i j a b),
    fun i j a b => congrArg₂ (· - ·) (t.snd i j a b) (D.snd i j a b)⟩, ?_, ?_⟩
  · intro u v
    obtain ⟨q,hq⟩ := s.cover (fun _ => u)
    have h1 : (s.e ⬝ᵥ u)^2 * (∑ i, (s.x q i ⬝ᵥ v)^2) ≤
        ∑ r, ∑ i, (s.y r i ⬝ᵥ u)^2 * (s.x r i ⬝ᵥ v)^2 := by
      rw [mul_sum]
      apply le_trans _ (total_le _ (fun r i => mul_nonneg (sq_nonneg _) (sq_nonneg _)) q)
      exact sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (sq_le_sq.mpr (hq () i)) (sq_nonneg _)
    have h2 : (s.e ⬝ᵥ u)^2 * (f q ⬝ᵥ v)^2 ≤ ∑ r, (s.e ⬝ᵥ u)^2 * (f r ⬝ᵥ v)^2 :=
      single_le_sum (f := fun r => (s.e ⬝ᵥ u)^2 * (f r ⬝ᵥ v)^2)
        (fun _ _ => by positivity) (mem_univ q)
    have h3 := en_sum_le (proj_psd v) (s.x q)
    have h4 := en_add_le (proj_psd v) (f q) (∑ i, s.x q i)
    rw [show f q + ∑ i, s.x q i = s.d from sub_add_cancel _ _] at h4
    simp only [en_proj] at h3 h4
    simp only [W, Z, sub_mul, add_mul, Matrix.smul_mul, trace_sub, trace_add, trace_smul,
      smul_eq_mul, sum_mul, trace_sum, tensor_score]
    linarith only [mul_le_mul_of_nonneg_left h4 (sq_nonneg (s.e ⬝ᵥ u)),
      mul_le_mul_of_nonneg_left h3 (sq_nonneg (s.e ⬝ᵥ u)),
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (Fintype.card I)), h2]
  · have g := sum_le_sum (s := univ) (fun q _ => s.err q)
    rw [sum_const, card_univ, nsmul_eq_mul] at g
    simp only [W, Z, sub_mul, add_mul, Matrix.smul_mul, trace_sub, trace_add, trace_smul,
      smul_eq_mul, sum_mul, trace_sum, score_atom, s.hit, sum_const_zero, mul_zero, zero_add]
    unfold f
    linarith only [g, mul_lt_mul_of_pos_right tiny s.pos]
