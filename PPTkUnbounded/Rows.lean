module
public import PPTkUnbounded.Tensor
public import Mathlib.Combinatorics.Pigeonhole

/-! Quadratic rational control rows. At fixed parameter the rows for distinct
questions are orthogonal. Among twice as many groups as questions plus one,
some three agree, and interpolation extracts the distinguished coordinate. -/

@[expose] public section
namespace PPT
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section

variable {Q : Type} [Fintype Q] [DecidableEq Q]

abbrev Groups (Q : Type) [Fintype Q] := Fin (Fintype.card Q * 2 + 1)

def rowV (t : ℝ) (q : Q) : Vec (Option Q)
  | none => 2 * t
  | some i => (if i = q then 1 + Fintype.card Q * t^2 else 0) - 2*t^2

lemma rowV_r {t : ℝ} (h : Rq t) (q : Q) : RV (rowV t q) := by
  have two : Rq 2 := ⟨2,by norm_num⟩
  rintro (_|i)
  · exact two.mul h
  · rw [rowV, sq]
    apply Rq.sub _ (two.mul (h.mul h))
    split
    · exact Rq.one.add ((Rq.nat _).mul (h.mul h))
    · exact .zero

lemma rowV_orth (t : ℝ) {a b : Q} (h : a ≠ b) : rowV t a ⬝ᵥ rowV t b = 0 := by
  rw [dotProduct, Fintype.sum_option]
  simp only [rowV, sub_mul, sum_sub_distrib]
  simp [mul_sub, sum_sub_distrib, h.symm]
  ring

def weight (a b c : ℝ) := (0-(b+c)) * (2*(a-b)*(a-c))⁻¹

lemma interp (a b c r s t : ℝ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    weight a b c * (r + 2*s*a + t*a^2) + weight b a c * (r + 2*s*b + t*b^2) +
      weight c a b * (r + 2*s*c + t*c^2) = s := by
  unfold weight
  rw [show b-a = -(a-b) by ring, show c-b = -(b-c) by ring, show c-a = -(a-c) by ring]
  have x := sub_ne_zero.mpr hab
  have y := sub_ne_zero.mpr hac
  have z := sub_ne_zero.mpr hbc
  field_simp
  ring

lemma triple (r : Groups Q → Q) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ r a = r b ∧ r a = r c := by
  obtain ⟨q,h⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card r
    (n := 2) (by simp [Groups])
  let s := univ.filter (fun i => r i = q)
  have he : 3 ≤ Fintype.card s := by rw [Fintype.card_coe]; exact h
  let f := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 3) ≤ Fintype.card s by simpa using he) |>.some
  let g : Fin 3 → Groups Q := fun i => (f i).val
  have inj : Function.Injective g := fun _ _ e => f.injective (Subtype.ext e)
  have e (i : Fin 3) : r (g i) = q := (mem_filter.mp (f i).property).2
  exact ⟨g 0,g 1,g 2, inj.ne (by decide), inj.ne (by decide), inj.ne (by decide),
    (e _).trans (e _).symm, (e _).trans (e _).symm⟩

lemma weights (r : Groups Q → Q) :
    ∃ l : Vec (Groups Q), RV l ∧
      ∑ g, l g • rowV g.val (r g) = unitV none := by
  obtain ⟨a,b,c,ab,ac,bc,e,f⟩ := triple r
  let w (a b c : Groups Q) := weight a.val b.val c.val
  have wr (i j k : Groups Q) : Rq (w i j k) := by
    have p (i : Groups Q) := Rq.nat i.val
    exact (Rq.zero.sub ((p j).add (p k))).mul (((Rq.mul (x := 2) ⟨2, by norm_num⟩
      ((p i).sub (p j))).mul ((p i).sub (p k))).inv)
  refine ⟨w a b c • unitV a + w b a c • unitV b + w c a b • unitV c,
    fun i => (((unitV_r a).scale (wr a b c) i).add ((unitV_r b).scale (wr b a c) i)).add
      ((unitV_r c).scale (wr c a b) i), ?_⟩
  have p := interp (a.val:ℝ) b.val c.val
  have hb : (a.val:ℝ) ≠ b.val := by exact_mod_cast (Fin.val_ne_of_ne ab)
  have hc : (a.val:ℝ) ≠ c.val := by exact_mod_cast (Fin.val_ne_of_ne ac)
  have hd : (b.val:ℝ) ≠ c.val := by exact_mod_cast (Fin.val_ne_of_ne bc)
  funext i
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib]
  simp [unitV_apply, ← e, ← f, w]
  cases i with
  | none => simpa [rowV] using p 0 1 0 hb hc hd
  | some i =>
    by_cases h : i = r a
    · simp [rowV, h]
      linarith only [p 1 0 (Fintype.card Q-2) hb hc hd]
    · simpa [rowV, h, sub_eq_add_neg] using p 0 0 (-2) hb hc hd
