module
public import PPTkUnbounded.Control

/-! Evaluate the controlled map on product inputs. For a single group, the energy
of its base coordinate minus the sum of successful coordinates is the cost
of the unused part of K times explicit nonnegative factors. -/

@[expose] public section
namespace PPT
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section

variable {A Q I : Type} [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A]

def dest (g : Groups Q) (q : Q) (i : Option I) : Out Q I := some (g,q,i)
def lab (q : Q) (i : Option I) : Labels Q I := i.map (q,·)
def remV (g : Groups Q) (q : Q) : Vec (Out Q I) :=
  unitV (dest g q none) - ∑ i : I, unitV (dest g q (some i))
def nr (g : Groups Q) (q : Q) := rowV g.val q ⬝ᵥ rowV g.val q

omit [DecidableEq Q] [Fintype I] [DecidableEq I] in
lemma wire_dest (g : Groups Q) (q : Q) (i : Option I) : wire (dest g q i) g = lab q i := by
  cases i <;> simp [dest,wire,lab]

omit [DecidableEq A] [DecidableEq I] in
lemma local_entry {C : M (A × Labels Q I)} {K : M A} {X : Q → M (A × I)}
    (h : Shared K X C) (H : Groups Q → M A) (p : ∀ g, (H g).PosSemidef)
    (g : Groups Q) (q : Q) (i j : Option I) :
    act (control C) (box H) (dest g q i) (dest g q j) =
    nr g q * (cost (H g) (part C (lab q i) (lab q j)) *
      ∏ u ∈ univ.erase g, cost (H u) K) := by
  rw [control_apply _ H p, ← mul_prod_erase _ _ (mem_univ g), wire_dest, wire_dest]
  refine congrArg (nr g q * ·) (congrArg (_ * ·) (prod_congr rfl fun u hu => ?_))
  have ne := (mem_erase.mp hu).1
  have z (i : Option I) : wire (dest g q i) u = none := by cases i <;> simp [dest, wire, ne]
  rw [z,z,show part C none none = K by ext; apply h.base]

variable {D J : Type} [Fintype D] [DecidableEq D] [Fintype J]

lemma en_rem (T : M D) (p : T.PosSemidef) (b : D) (f : J → D) :
    en T (unitV b - ∑ j, unitV (f j)) = T b b - 2 * ∑ j, T b (f j) +
      ∑ i, ∑ j, T (f i) (f j) := by
  have e (i j : D) : unitV i ⬝ᵥ T *ᵥ unitV j = T i j := by simp [dotProduct, mulVec]
  have s (i : J) : T (f i) b = T b (f i) := p.1.apply _ _
  rw [en_dot, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
  simp only [Matrix.mulVec_sum, sum_dotProduct, dotProduct_sum, e, s]
  rw [show (∑ j, ∑ i, T (f i) (f j)) = ∑ i, ∑ j, T (f i) (f j) from sum_comm]
  ring

omit [DecidableEq A] in
lemma cost_rem {C : M (A × Labels Q I)} {K : M A} {X : Q → M (A × I)}
    (h : Shared K X C) {H : M A} (p : H.PosSemidef)
    (ps : (act (control C) (box fun _ => H)).PosSemidef) (g : Groups Q) (q : Q) :
    en (act (control C) (box fun _ => H)) (remV g q) =
      nr g q * ((cost H K - cost H (total (X q))) *
        ∏ _u ∈ univ.erase g, cost H K) := by
  have base : part C (lab q (none : Option I)) (lab q none) = K := by ext; apply h.base
  have mix (i : I) : part C (lab q none) (lab q (some i)) = ∑ j, part (X q) j i := by
    ext a b; rw [Matrix.sum_apply]; exact h.mixed _ _ _ _
  have both (i j : I) : part C (lab q (some i)) (lab q (some j)) = part (X q) i j := by
    ext; apply h.same
  have eq : ∑ i, ∑ j, cost H (part (X q) j i) = ∑ i, ∑ j, cost H (part (X q) i j) := sum_comm
  unfold remV
  rw [en_rem _ ps]
  simp only [local_entry h _ (fun _ => p), base, mix, both, total, cost_sum,
    ← mul_sum, ← sum_mul, eq]
  ring

omit [DecidableEq A] in
lemma cost_main {C : M (A × Labels Q I)} {K : M A} {X : Q → M (A × I)}
    (h : Shared K X C) {H : M A} (p : H.PosSemidef) :
    en (act (control C) (box fun _ => H)) (unitV none) = (cost H K) ^ Fintype.card (Groups Q) := by
  rw [en_unit, control_apply _ _ (fun _ => p)]
  have b : part C none none = K := by ext; apply h.base
  simp [wire, b, flag, dotProduct]

omit [DecidableEq A] in
lemma cost_hit {C : M (A × Labels Q I)} {K : M A} {X : Q → M (A × I)}
    (h : Shared K X C) (H : Groups Q → M A) (p : ∀ g, (H g).PosSemidef)
    (g : Groups Q) (q : Q) (i : I)
    (z : cost (H g) (part (X q) i i) = 0) :
    en (act (control C) (box H)) (unitV (dest g q (some i))) = 0 := by
  have e : part C (lab q (some i)) (lab q (some i)) = part (X q) i i := by
    ext; apply h.same
  rw [en_unit,local_entry h H p,e,z,zero_mul,mul_zero]
