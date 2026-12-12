module
public import PPTkUnbounded.Rows

/-! Each outcome uses one control row and at most one nonbase wire. The Schur
product theorem proves positivity. Orthogonal control rows cancel exactly the
cross terms for which the shared array need not have transpose symmetry. -/

@[expose] public section
namespace PPT
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section

variable {A Q I : Type} [Fintype Q] [DecidableEq Q]

abbrev Out (Q I : Type) [Fintype Q] := Option (Groups Q × Q × Option I)
abbrev Wire (Q : Type) [Fintype Q] (A : Type) := Groups Q → A

def flag (z : Out Q I) : Vec (Option Q) :=
  match z with
  | none => unitV none
  | some (g,q,_) => rowV g.val q

def wire (z : Out Q I) (g : Groups Q) : Labels Q I :=
  match z with
  | none => none
  | some (_,_,none) => none
  | some (h,q,some i) => if g = h then some (q,i) else none

def control (C : M (A × Labels Q I)) : M (Wire Q A × Out Q I) :=
  Matrix.of fun a b => (flag a.2 ⬝ᵥ flag b.2) *
    ∏ g, C (a.1 g,wire a.2 g) (b.1 g,wire b.2 g)

lemma flag_rat (z : Out Q I) : RV (flag z) := by
  rcases z with _|⟨g,q,i⟩
  · exact unitV_r _
  · exact rowV_r (.nat _) _

omit [DecidableEq Q] in
lemma wire_eq {z : Out Q I} {g : Groups Q} {q : Q} {i : I} (h : wire z g = some (q,i)) :
    z = some (g,q,some i) := by
  rcases z with _|⟨b,a,_|j⟩ <;> simp [wire] at h
  obtain ⟨rfl,rfl,rfl⟩ := h; rfl

variable [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]

omit [DecidableEq A] [DecidableEq I] in
lemma control_psd {C : M (A × Labels Q I)} (h : C.PosSemidef) :
    (control C).PosSemidef := by
  let f (g : Groups Q) (p : Wire Q A × Out Q I) := (p.1 g,wire p.2 g)
  let U : Matrix (Option Q) (Wire Q A × Out Q I) ℝ := Matrix.of fun i p => flag p.2 i
  have t := schur_prod (fun g => C.submatrix (f g) (f g)) (fun g => h.submatrix (f g))
  exact (posSemidef_conjTranspose_mul_self U).hadamard t

omit [DecidableEq A] [DecidableEq I] in
lemma control_ipt {C : M (A × Labels Q I)} {K : M A} {X : Q → M (A × I)}
    (h : Shared K X C) (k : K.PosDef) (p : ∀ q, IPT (X q)) : IPT (control C) := by
  have first (a b : Wire Q A) (z w : Out Q I) :
      control C (a,z) (b,w) = control C (b,z) (a,w) := by
    simp only [control, of_apply]
    by_cases zero : flag z ⬝ᵥ flag w = 0
    · simp [zero]
    apply congrArg ((flag z ⬝ᵥ flag w) * ·)
    refine prod_congr rfl fun g _ => ?_
    cases e : wire z g with
    | none =>
      cases wire w g with
      | none => rw [h.base,h.base]; exact k.1.apply _ _
      | some r =>
        rcases r with ⟨q,i⟩
        rw [h.mixed,h.mixed]; exact sum_congr rfl fun _ _ => (p q).fst _ _ _ _
    | some r =>
      rcases r with ⟨q,i⟩
      cases u : wire w g with
      | none =>
        have s (a b : A) : C (a,some (q,i)) (b,none) = C (b,none) (a,some (q,i)) :=
          h.pos.1.apply _ _
        rw [s,s (b g),h.mixed,h.mixed]; exact sum_congr rfl fun _ _ => (p q).fst _ _ _ _
      | some r =>
        rcases r with ⟨r,j⟩
        have eq : q = r := by
          by_contra n
          rw [wire_eq e, wire_eq u] at zero
          exact zero (rowV_orth g.val n)
        subst r
        rw [h.same,h.same]; exact (p q).fst _ _ _ _
  exact ⟨first, fun a b z w => (first a b z w).trans ((control_psd h.pos).1.apply _ _)⟩

omit [DecidableEq I] in
lemma control_good {C : M (A × Labels Q I)} {K : M A} {X : Q → M (A × I)}
    (h : Shared K X C) (k : K.PosDef) (p : ∀ q, IPT (X q)) : Good (act (control C)) := by
  unfold Good
  rw [choi_act]
  refine ⟨?_, control_psd h.pos, control_ipt h k p⟩
  exact fun a b => (Rq.sum fun i => (flag_rat a.2 i).mul (flag_rat b.2 i)).mul
    (Rq.prod fun _ => h.rat _ _)

omit [Fintype I] [DecidableEq A] [DecidableEq I] in
lemma control_apply (C : M (A × Labels Q I)) (H : Groups Q → M A) (p : ∀ g, (H g).PosSemidef)
    (z w : Out Q I) : act (control C) (box H) z w =
    (flag z ⬝ᵥ flag w) * ∏ g, cost (H g) (part C (wire z g) (wire w g)) := by
  rw [act_apply]
  simp only [cost, trace, diag_apply, Matrix.mul_apply, part_apply, control, of_apply, box]
  have e (i j : Wire Q A) :
      (∏ g, H g (i g) (j g)) *
        ((flag z ⬝ᵥ flag w) * ∏ g, C (i g,wire z g) (j g,wire w g)) =
      (flag z ⬝ᵥ flag w) *
        ∏ g, C (i g,wire z g) (j g,wire w g) * H g (j g) (i g) := by
    rw [prod_mul_distrib]
    have s : ∏ g, H g (i g) (j g) = ∏ g, H g (j g) (i g) :=
      prod_congr rfl fun g _ => (p g).1.apply _ _
    rw [s]; ring
  simp only [e, ← mul_sum]
  exact congrArg ((flag z ⬝ᵥ flag w) * ·)
    (box_sum (fun g a b => C (a,wire z g) (b,wire w g) * H g b a))
