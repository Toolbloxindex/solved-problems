module
public import PPTkUnbounded.Induction

/-! Public channel and witness predicates. Both fields use the same coefficient
data. The complex block inequality uses the order in which a nonnegative
complex number must have zero imaginary part. -/

@[expose] public section
namespace PPT
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section

abbrev Channel (d : ℕ) (K : Type) [Field K] := Ch (Fin d) (Fin d) K
abbrev ChoiMatrix (d : ℕ) (K : Type) := Big (Fin d) K

variable {d k : ℕ} {K : Type} [RCLike K]

/-- Every coefficient on the matrix unit basis is a rational number. -/
def RationalEntries (P : Channel d K) : Prop :=
  ∀ i j a b, ∃ q : ℚ, P (Matrix.single i j 1) a b = (q : K)

/-- The quadratic form of W is nonnegative on every product vector. -/
def BlockPositive (W : ChoiMatrix d K) : Prop :=
  W.IsHermitian ∧ ∀ u v : Fin d → K, 0 ≤ trace (W * (proj u ⊗ₖ proj v))

structure ChannelFacts (P : Channel d K) : Prop where
  rational : RationalEntries P
  cptp : CPTP P
  unital : P 1 = 1
  definite : (choi P).PosDef
  ipt : pt₁ (choi P) = choi P ∧ pt₂ (choi P) = choi P
  ppt : (pt₁ (choi P)).PosSemidef ∧ (pt₂ (choi P)).PosSemidef

structure Certified (P : Channel d K) (k : ℕ) : Prop extends ChannelFacts P where
  index : ExactIndex P k
  witness : ∃ W : ChoiMatrix d K, BlockPositive W ∧ trace (W * powerChoi P k) = -1 ∧
    ∀ i j, ∃ q : ℚ, W i j = (q : K)

/-- Power coefficients in terms of repeated function application. -/
theorem power_entry (P : Channel d K) (m : ℕ) (i j a b : Fin d) :
    powerChoi P m (i,a) (j,b) = P^[m] (Matrix.single i j 1) a b :=
  congrArg (fun X => X a b) (power_apply P m (Matrix.single i j 1))

theorem not_breaking {P : Channel d K} (h : Certified P k) :
    ¬ BreaksEntanglement (P ^ k) := fun hs => h.index.fails ((eb_iff_breaks _).mpr hs)

lemma facts {P : Channel d K} (r : RationalEntries P) (u : P 1 = 1)
    (t : ∀ X, trace (P X) = trace X) (p : (choi P).PosDef) (i : IPT (choi P)) :
    ChannelFacts P := by
  refine ⟨r,⟨cp_of_choi _ p.posSemidef,t⟩,u,p,i.eq,?_⟩
  rw [i.eq.1,i.eq.2]; exact ⟨p.posSemidef,p.posSemidef⟩

lemma hermitian {W : ChoiMatrix d ℝ} (t : IPT W) : W.IsHermitian := by
  unfold Matrix.IsHermitian
  ext ⟨i,a⟩ ⟨j,b⟩
  exact (t.fst j i b a).trans (t.snd i j b a)

lemma complex_block {W : ChoiMatrix d ℝ} (t : IPT W) (p : Block W) : BlockPositive (cx W) := by
  constructor
  · unfold Matrix.IsHermitian
    ext ⟨i,a⟩ ⟨j,b⟩
    simp [show W (j,b) (i,a) = W (i,a) (j,b) from (t.fst j i b a).trans (t.snd i j b a)]
  · intro u v
    have e := block_complex t p u v
    change 0 ≤ trace (cx W * atom u v)
    rw [pair_real t] at e ⊢
    exact ⟨e,rfl⟩

theorem certify {P : Channel d ℝ} (h : Balanced P k) (p : (choi P).PosDef) :
    Certified P k ∧ Certified (complexify P) k := by
  have r : RationalEntries P := by
    intro i j a b
    obtain ⟨q,hq⟩ := h.good.1 (i,a) (j,b)
    exact ⟨q,hq.symm⟩
  have f := facts r h.unital h.tp p h.good.2.2
  have c : choi (complexify P) = cx (choi P) := choi_act _
  have g : ChannelFacts (complexify P) := by
    apply facts _ _ (tp_cx P h.tp)
    · rw [c]; exact cx_pos p
    · rw [c]; exact h.good.2.2.cx
    · intro i j a b
      obtain ⟨q,hq⟩ := r i j a b
      refine ⟨q,?_⟩
      change choi (complexify P) (i,a) (j,b) = _
      rw [c, cx_apply]
      change (↑(P (Matrix.single i j 1) a b) : ℂ) = _
      rw [hq]; simp
    · rw [← map_one cx, extends_real, h.unital, map_one]
  obtain ⟨W,w,t,b,n⟩ := h.wit.normal (h.good.power_rat k)
  have wR (i j) : ∃ q : ℚ, W i j = (q : ℝ) := by
    obtain ⟨q,hq⟩ := w i j
    exact ⟨q,hq.symm⟩
  have wC (i j) : ∃ q : ℚ, cx W i j = (q : ℂ) := by
    obtain ⟨q,hq⟩ := wR i j
    exact ⟨q,by simp [hq]⟩
  have nc : trace (cx W * choi (complexify P ^ k)) = -1 := by
    rw [power_cx, ← map_mul, cx_trace, n]; simp
  have hf : ¬ EB (P ^ k) := by
    intro e
    have a := nonneg_real b e
    rw [n] at a
    norm_num at a
  have hg : ¬ EB (complexify P ^ k) := by
    intro e
    have a := nonneg_complex b t e
    rw [nc] at a
    norm_num at a
  have hs : EB (complexify P ^ (k+1)) := by
    rw [EB, power_cx]; exact Sep.cx h.eb
  exact ⟨⟨f, exactIndex_of_gap f.cptp.1 hf h.eb, W, ⟨hermitian t,b⟩,n,wR⟩,
    ⟨g, exactIndex_of_gap g.cptp.1 hg hs, cx W, complex_block t b,nc,wC⟩⟩
