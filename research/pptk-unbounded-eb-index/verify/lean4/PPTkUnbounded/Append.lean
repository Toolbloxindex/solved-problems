module
public import PPTkUnbounded.Estimate

/-! Append one rectangular stage to a square map by adding a terminal sector.
The old sector follows the old powers and the new sector receives one final
application. Coordinate injections transport all tests and witnesses. -/

@[expose] public section
namespace PPT
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section

variable {A B I Q N : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype I]

def push (f : A → B) : Vec A →ₗ[ℝ] Vec B := (inc f).mulVecLin

omit [DecidableEq A] [Fintype B] in
lemma push_entry (f : A → B) (x : Vec A) (b : B) :
    push f x b = ∑ i, if b = f i then x i else 0 := by
  change ((inc f) *ᵥ x) b = _
  simp [mulVec, dotProduct, inc]

omit [DecidableEq A] [Fintype B] in
lemma RV.push (f : A → B) {x : Vec A} (h : RV x) : RV (PPT.push f x) := by
  intro b
  rw [push_entry]
  exact Rq.sum fun i => by split; exact h i; exact .zero

omit [DecidableEq A] in
lemma push_dot (f : A → B) (x : Vec A) (y : Vec B) :
    push f x ⬝ᵥ y = x ⬝ᵥ (y ∘ f) := by
  simp only [dotProduct, push_entry, sum_mul]
  rw [sum_comm]
  simp

omit [DecidableEq A] [Fintype I] in
lemma Covers.push {e : Vec A} {y : Q → I → Vec A} (h : Covers N e y) (f : A → B) :
    Covers N (PPT.push f e) (fun q i => PPT.push f (y q i)) := by
  intro v
  simp only [push_dot]
  exact h (fun n => v n ∘ f)

omit [DecidableEq A] [Fintype B] in
lemma proj_push (f : A → B) (x : Vec A) : proj (push f x) = pad f (proj x) := by
  change proj ((inc f) *ᵥ x) = _
  simp [pad_apply, proj, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

omit [DecidableEq A] in
lemma en_push (f : A → B) (H : M B) (x : Vec A) :
    en H (push f x) = en (cut f H) x := by rw [en, proj_push, cost, pad_trace_cut]; rfl

def append (T : MapR A A) (R : MapR A B) : MapR (A ⊕ B) (A ⊕ B) :=
  corner Sum.inl Sum.inl T + corner Sum.inl Sum.inr R

lemma append_pow (T : MapR A A) (R : MapR A B) (n : ℕ) (X : M (A ⊕ B)) :
    (append T R ^ (n+1)) X =
      pad Sum.inl (T ((T^n) (cut Sum.inl X))) + pad Sum.inr (R ((T^n) (cut Sum.inl X))) := by
  have e : cut Sum.inl ((append T R ^ n) X) = (T^n) (cut Sum.inl X) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ' T, Module.End.mul_apply, Module.End.mul_apply]
      simp only [append, LinearMap.add_apply, corner, LinearMap.comp_apply, map_add,
        cut_pad Sum.inl_injective, cut_pad_zero (f := (Sum.inr : B → A ⊕ B)) (g := (Sum.inl : A → A ⊕ B)) (by intros; simp),
        add_zero] at *
      rw [ih]
  rw [pow_succ', Module.End.mul_apply, ← e]
  rfl

lemma append_step {k : ℕ} (T : MapR A A) (R : MapR A B) (h : T^(k+1) = 0)
    (X : M (A ⊕ B)) :
    (append T R ^ (k+1)) X = pad Sum.inr (R ((T^k) (cut Sum.inl X))) := by
  rw [append_pow, ← Module.End.mul_apply, ← pow_succ', h, LinearMap.zero_apply, map_zero, zero_add]

lemma append_score {k : ℕ} (T : MapR A A) (R : MapR A B) (h : T^(k+1) = 0)
    (u : Vec A) (v : Vec B) :
    en ((append T R ^ (k+1)) (proj (push Sum.inl u))) (push Sum.inr v) =
    en (R ((T^k) (proj u))) v := by
  rw [proj_push,append_step T R h,cut_pad Sum.inl_injective,en_push,cut_pad Sum.inr_injective]

lemma make_next {k : ℕ} {δ : ℝ} (T : MapR A A) (R : MapR A B)
    (h : Good T) (g : Good R) (nil : T^(k+1) = 0) (e : Vec A) (d : Vec B)
    (x : Q → I → Vec B) (y : Q → I → Vec A) (dr : RV d) (xr : ∀ q i, RV (x q i))
    (er : RV e) (yr : ∀ q i, RV (y q i))
    (cover : Covers N e y)
    (hit : ∀ q i, en (R ((T^k) (proj (y q i)))) (x q i) = 0)
    (pos : 0 < en (R ((T^k) (proj e))) d)
    (err : ∀ q, en (R ((T^k) (proj e))) (d - ∑ i, x q i) ≤ δ * en (R ((T^k) (proj e))) d) :
    Nonempty (Stage (k+1) N Q I (A ⊕ B) δ) := by
  refine ⟨{
    T := append T R
    good := (h.corner _ _).add (g.corner _ _)
    nil := ?_
    e := push Sum.inl e
    d := push Sum.inr d
    x := fun q i => push Sum.inr (x q i)
    y := fun q i => push Sum.inl (y q i)
    er := er.push _
    yr := fun q i => (yr q i).push _
    dr := dr.push _
    xr := fun q i => (xr q i).push _
    cover := cover.push _
    hit := ?_
    pos := ?_
    err := ?_
  }⟩
  · apply LinearMap.ext
    intro X
    rw [append_pow, nil]; simp
  · intro q i
    rw [append_score T R nil, hit]
  · rwa [append_score T R nil]
  · intro q
    rw [← map_sum, ← map_sub, append_score T R nil, append_score T R nil]
    exact err q
