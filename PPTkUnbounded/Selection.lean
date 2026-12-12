module
public import PPTkUnbounded.Append

/-! Simultaneous selection under two tensor constructions. For a pair of factors
the second choice handles every first label. For many groups each partner
is changed on a single factor, so an arbitrary input is contracted on the rest. -/

@[expose] public section
namespace PPT
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section

variable {A B I J N Q R : Type} [Fintype A] [Fintype B]

lemma Covers.pair {x : Vec A} {y : Q → I → Vec A} {u : Vec B} {w : R → J → Vec B}
    (h : Covers N x y) (g : Covers (N × I) u w) :
    Covers N (vt x u) (fun q : Q × R => fun i : I × J => vt (y q.1 i.1) (w q.2 i.2)) := by
  intro v
  let L (n : N) (a : A) := ∑ b, u b * v n (a,b)
  obtain ⟨q,hq⟩ := h L
  let D (p : N × I) (b : B) := ∑ a, y q p.2 a * v p.1 (a,b)
  obtain ⟨r,hr⟩ := g D
  have e (n : N) (z : Vec A) : vt z u ⬝ᵥ v n = z ⬝ᵥ L n := by
    simp [dotProduct, vt, L, Fintype.sum_prod_type, mul_sum, mul_assoc]
  have f (n : N) (i : I) (z : Vec B) : vt (y q i) z ⬝ᵥ v n = z ⬝ᵥ D (n,i) := by
    simp only [dotProduct, vt, D, Fintype.sum_prod_type, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  refine ⟨(q,r),?_⟩
  rintro n ⟨i,j⟩
  change |vt x u ⬝ᵥ v n| ≤ |vt (y q i) (w r j) ⬝ᵥ v n|
  rw [e,f]
  apply le_trans (hq n i)
  rw [← e,f]
  exact hr (n,i) j

variable [Fintype Q] [DecidableEq A]

def replaceOne (g : Groups Q) (x y : Vec A) (i : Groups Q) := if i = g then y else x

def nextY (e : Vec A) (y : Q → I → Vec A) (r : Groups Q → Q)
    (p : Groups Q × I) : Vec (Wire Q A) :=
  tens (replaceOne p.1 e (y (r p.1) p.2))

lemma Covers.next {e : Vec A} {y : Q → I → Vec A} (h : Covers N e y) :
    Covers N (tens (fun _ : Groups Q => e)) (nextY e y) := by
  intro v
  let V (g : Groups Q) (n : N) (a : A) := ∑ p : Wire Q A,
    if a = p g then (∏ i ∈ univ.erase g, e (p i)) * v n p else 0
  have eq (g : Groups Q) (n : N) (u : Vec A) :
      tens (replaceOne g e u) ⬝ᵥ v n = u ⬝ᵥ V g n := by
    simp only [dotProduct, V, mul_sum]
    rw [sum_comm (s := (univ : Finset A))]
    refine sum_congr rfl fun p _ => ?_
    have f : ∏ i ∈ univ.erase g, replaceOne g e u i (p i) =
        ∏ i ∈ univ.erase g, e (p i) := by
      exact prod_congr rfl fun i hi => by rw [replaceOne, ite_eq_right (mem_erase.mp hi).1]
    unfold tens
    rw [← mul_prod_erase _ _ (mem_univ g), f]
    simp [replaceOne, mul_assoc]
  choose r hr using fun g => h (V g)
  refine ⟨r,?_⟩
  rintro n ⟨g,i⟩
  change _ ≤ |tens (replaceOne g e (y (r g) i)) ⬝ᵥ v n|
  have e1 : replaceOne g e e = fun _ => e := by funext; simp [replaceOne]
  rw [eq,← e1,eq]
  exact hr g n i
