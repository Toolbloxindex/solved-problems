module

public import Kanakubo.MeshQuiver
public import Kanakubo.MonomialCrystal
public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Finite-Dimensional Quotients and Proposition 4 (Symmetric Type)

This file formalizes the linear-algebraic inequalities (5)–(7) and **Proposition 4** of
`RESULT-3.md` (§3):
- `exists_hyperplane_containing`: codimension-1 subspace `KC' ≤ KC` containing `S < KC`;
- `three_term_pos_bound`: eq. (6), bounding the coefficient `c_v` above by
  `dim (KC / im R_K)` via exactness of `A →[L] B →[R] C`;
- `three_term_neg_bound`: eq. (7), bounding `dim (ker L_V)` below by `-c_v`;
- `exists_codim_one_quotient_of_ker`: lifting a 1-dimensional line in `ker L_V` to a
  subrepresentation quotient dropping `dim V_p` by 1;
- `Subrep`, `Subrep.FiniteTotalDim`, `Subrep.form`: subrepresentations `K ≤ P` whose quotient
  `V = P / K` has finite total dimension, and associated forms `f_V = x_b - ∑ (dim V_u) β_u^A`;
- `symmetric_proposition4`: **Proposition 4 of `RESULT-3.md`** over an arbitrary field `K`;
- `symmetric_orbit_eq`: field-free specialization proving `SignedOrbit = PosOrbit = Trop(M_{s,k,ι})`,
  layer-`s` nonnegativity, and nonnegative root-factor expansions for every symmetric GCM `A`,
  every adapted sequence `ι`, and every seed `b = (s, k)`.
-/

@[expose] public section

namespace Kanakubo

open Finset

section LinearAlgebraBounds

variable {K : Type*} [Field K]

/-- Given `S ≤ KC ≤ C` in a finite-dimensional vector space `C` with `dim S < dim KC`,
there exists a hyperplane `KC'` of `KC` containing `S` (so `dim (C / KC') = dim (C / KC) + 1`). -/
lemma exists_hyperplane_containing {C : Type*} [AddCommGroup C] [Module K C] [Module.Finite K C]
    {S KC : Submodule K C} (hS : S ≤ KC)
    (hlt : Module.finrank K S < Module.finrank K KC) :
    ∃ KC' : Submodule K C, S ≤ KC' ∧ KC' ≤ KC ∧
      Module.finrank K (C ⧸ KC') = Module.finrank K (C ⧸ KC) + 1 := by
  let S_in : Submodule K KC := S.comap KC.subtype
  have hS_fin : Module.finrank K S_in = Module.finrank K S := by
    have hrange : LinearMap.range (KC.subtype.comp S_in.subtype) = S := by
      rw [LinearMap.range_comp, Submodule.range_subtype, Submodule.map_comap_eq,
        Submodule.range_subtype, inf_eq_right.mpr hS]
    rw [← hrange]
    exact (LinearEquiv.ofInjective (KC.subtype.comp S_in.subtype)
      (KC.injective_subtype.comp S_in.injective_subtype)).finrank_eq
  let Q := KC ⧸ S_in
  have hQ_pos : 0 < Module.finrank K Q := by
    have hq : Module.finrank K Q + Module.finrank K S_in = Module.finrank K KC :=
      Submodule.finrank_quotient_add_finrank S_in
    omega
  have hQ_nontriv : Nontrivial Q := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    have := Module.finrank_zero_of_subsingleton (R := K) (M := Q)
    omega
  let B := Module.Basis.ofVectorSpace K Q
  obtain ⟨q₀, hq₀⟩ := exists_ne (0 : Q)
  have hrepr_ne : B.repr q₀ ≠ 0 := fun h0 => hq₀ (B.repr.injective (by simpa using h0))
  obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hrepr_ne
  let φ : Q →ₗ[K] K := (Finsupp.lapply i₀).comp B.repr.toLinearMap
  let ψ : KC →ₗ[K] K := φ.comp S_in.mkQ
  have hψ_surj : Function.Surjective ψ := by
    intro c
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective S_in (B i₀)
    refine ⟨c • x, ?_⟩
    rw [map_smul]
    change c • (B.repr (Submodule.Quotient.mk x) i₀) = c
    rw [hx, B.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  have hrange_ψ : Module.finrank K (LinearMap.range ψ) = 1 := by
    rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top, Module.finrank_self]
  let H : Submodule K KC := LinearMap.ker ψ
  have hH_dim : Module.finrank K H + 1 = Module.finrank K KC := by
    have hrn : Module.finrank K (LinearMap.range ψ) + Module.finrank K H = Module.finrank K KC :=
      LinearMap.finrank_range_add_finrank_ker ψ
    omega
  let KC' : Submodule K C := H.map KC.subtype
  have hS_le : S ≤ KC' := by
    intro x hx
    refine ⟨⟨x, hS hx⟩, ?_, rfl⟩
    change ⟨x, hS hx⟩ ∈ LinearMap.ker ψ
    rw [LinearMap.mem_ker]
    change φ (Submodule.Quotient.mk ⟨x, hS hx⟩) = 0
    have hmem : (⟨x, hS hx⟩ : KC) ∈ S_in := hx
    rw [(Submodule.Quotient.mk_eq_zero S_in).mpr hmem, map_zero]
  have hKC'_le : KC' ≤ KC := by
    rintro x ⟨y, _, rfl⟩
    exact y.2
  have hKC'_dim : Module.finrank K KC' = Module.finrank K H := by
    have hrange : LinearMap.range (KC.subtype.comp H.subtype) = KC' := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    rw [← hrange]
    exact (LinearEquiv.ofInjective (KC.subtype.comp H.subtype)
      (KC.injective_subtype.comp H.injective_subtype)).finrank_eq.symm
  have hq1 := Submodule.finrank_quotient_add_finrank KC
  have hq2 := Submodule.finrank_quotient_add_finrank KC'
  refine ⟨KC', hS_le, hKC'_le, by omega⟩

/-- Equation (6) of `RESULT-3.md`: for an exact three-term complex `A →[L] B →[R] C` with
`dim (coker R) = w` and compatible subspaces `KA, KB, KC`,
`w + dim(B/KB) - dim(A/KA) - dim(C/KC) ≤ dim(KC) - dim(R(KB))`. -/
lemma three_term_pos_bound
    {A B C : Type*}
    [AddCommGroup A] [Module K A] [Module.Finite K A]
    [AddCommGroup B] [Module K B] [Module.Finite K B]
    [AddCommGroup C] [Module K C] [Module.Finite K C]
    (L : A →ₗ[K] B) (R : B →ₗ[K] C)
    (KA : Submodule K A) (KB : Submodule K B) (KC : Submodule K C)
    (w : ℕ)
    (h_exact : LinearMap.ker R = LinearMap.range L)
    (h_coker : Module.finrank K (C ⧸ LinearMap.range R) = w)
    (hLA : KA.map L ≤ KB)
    (hRB : KB.map R ≤ KC) :
    (w : ℤ) + (Module.finrank K (B ⧸ KB) : ℤ) -
        (Module.finrank K (A ⧸ KA) : ℤ) - (Module.finrank K (C ⧸ KC) : ℤ) ≤
      (Module.finrank K KC : ℤ) - (Module.finrank K (KB.map R) : ℤ) := by
  have hA := Submodule.finrank_quotient_add_finrank KA
  have hB := Submodule.finrank_quotient_add_finrank KB
  have hC := Submodule.finrank_quotient_add_finrank KC
  have hrL := LinearMap.finrank_range_add_finrank_ker L
  have hrR := LinearMap.finrank_range_add_finrank_ker R
  have hcR := Submodule.finrank_quotient_add_finrank (LinearMap.range R)
  have hkerR_eq : Module.finrank K (LinearMap.ker R) = Module.finrank K (LinearMap.range L) := by
    rw [h_exact]
  -- Restrict L to KA and R to KB
  let L_K : KA →ₗ[K] B := L.comp KA.subtype
  let R_K : KB →ₗ[K] C := R.comp KB.subtype
  have hrange_LK : LinearMap.range L_K = KA.map L := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hrange_RK : LinearMap.range R_K = KB.map R := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hrLK := LinearMap.finrank_range_add_finrank_ker L_K
  have hrRK := LinearMap.finrank_range_add_finrank_ker R_K
  rw [hrange_LK] at hrLK
  rw [hrange_RK] at hrRK
  -- ker L_K injects into ker L
  have hker_le : Module.finrank K (LinearMap.ker L_K) ≤ Module.finrank K (LinearMap.ker L) := by
    let f : LinearMap.ker L_K →ₗ[K] LinearMap.ker L :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hf_inj : Function.Injective f := by
      intro x y hxy
      have hval : (f x).1 = (f y).1 := congrArg Subtype.val hxy
      exact Subtype.ext (Subtype.ext hval)
    exact LinearMap.finrank_le_finrank_of_injective hf_inj
  -- KA.map L injects into ker R_K (since R ∘ L = 0 and KA.map L ≤ KB)
  have hRL_le : Module.finrank K (KA.map L) ≤ Module.finrank K (LinearMap.ker R_K) := by
    let g : KA.map L →ₗ[K] LinearMap.ker R_K :=
      { toFun := fun y =>
          ⟨⟨y.1, hLA y.2⟩, by
            rcases y.2 with ⟨a, _, ha⟩
            rw [LinearMap.mem_ker]
            change R y.1 = 0
            rw [← ha]
            have hmem : L a ∈ LinearMap.ker R := by
              rw [h_exact]
              exact ⟨a, rfl⟩
            exact hmem⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hg_inj : Function.Injective g := by
      intro x y hxy
      exact Subtype.ext (congrArg (fun z => z.1.1) hxy)
    exact LinearMap.finrank_le_finrank_of_injective hg_inj
  have _ := hRB
  omega

/-- Equation (7) of `RESULT-3.md`: for a complex `A →[L] B →[R] C` (`R ∘ L = 0`) with
`dim (coker R) = w` and quotient maps `L_V : A/KA → B/KB`, `R_V : B/KB → C/KC`,
`dim(A/KA) - dim(B/KB) + dim(C/KC) - w ≤ dim(ker L_V)`. -/
lemma three_term_neg_bound
    {A B C : Type*}
    [AddCommGroup A] [Module K A] [Module.Finite K A]
    [AddCommGroup B] [Module K B] [Module.Finite K B]
    [AddCommGroup C] [Module K C] [Module.Finite K C]
    (L : A →ₗ[K] B) (R : B →ₗ[K] C)
    (KA : Submodule K A) (KB : Submodule K B) (KC : Submodule K C)
    (w : ℕ)
    (h_comp : R.comp L = 0)
    (h_coker : Module.finrank K (C ⧸ LinearMap.range R) = w)
    (hLA : KA.map L ≤ KB)
    (hRB : KB.map R ≤ KC) :
    let L_V : (A ⧸ KA) →ₗ[K] (B ⧸ KB) :=
      Submodule.mapQ KA KB L (Submodule.map_le_iff_le_comap.mp hLA)
    (Module.finrank K (A ⧸ KA) : ℤ) - (Module.finrank K (B ⧸ KB) : ℤ) +
        (Module.finrank K (C ⧸ KC) : ℤ) - (w : ℤ) ≤
      (Module.finrank K (LinearMap.ker L_V) : ℤ) := by
  intro L_V
  let R_V : (B ⧸ KB) →ₗ[K] (C ⧸ KC) :=
    Submodule.mapQ KB KC R (Submodule.map_le_iff_le_comap.mp hRB)
  -- R_V ∘ L_V = 0, so range L_V ≤ ker R_V
  have hcomp_V : LinearMap.range L_V ≤ LinearMap.ker R_V := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective KA x
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk (R (L a)) = (0 : C ⧸ KC)
    have h0 : R (L a) = 0 := by
      have := congrArg (fun f => f a) h_comp
      simpa using this
    rw [h0, Submodule.Quotient.mk_zero]
  have hrange_le : Module.finrank K (LinearMap.range L_V) ≤ Module.finrank K (LinearMap.ker R_V) :=
    Submodule.finrank_mono hcomp_V
  -- Surjection C / range R → (C / KC) / range R_V gives dim(coker R_V) ≤ w
  let π : C →ₗ[K] ((C ⧸ KC) ⧸ LinearMap.range R_V) :=
    (LinearMap.range R_V).mkQ.comp KC.mkQ
  have hker_π : LinearMap.range R ≤ LinearMap.ker π := by
    rintro _ ⟨b, rfl⟩
    rw [LinearMap.mem_ker]
    change (LinearMap.range R_V).mkQ (KC.mkQ (R b)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨KB.mkQ b, rfl⟩
  let qπ : (C ⧸ LinearMap.range R) →ₗ[K] ((C ⧸ KC) ⧸ LinearMap.range R_V) :=
    Submodule.liftQ (LinearMap.range R) π hker_π
  have hqπ_surj : Function.Surjective qπ := by
    intro z
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range R_V) z
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective KC y
    exact ⟨(LinearMap.range R).mkQ c, rfl⟩
  have hcoker_le : Module.finrank K ((C ⧸ KC) ⧸ LinearMap.range R_V) ≤ w := by
    rw [← h_coker]
    exact LinearMap.finrank_le_finrank_of_surjective hqπ_surj
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range R_V)
  have h2 := LinearMap.finrank_range_add_finrank_ker R_V
  have h3 := LinearMap.finrank_range_add_finrank_ker L_V
  omega

/-- Lifting a 1-dimensional line in `ker L_V` to a submodule `KA' ≥ KA` with `KA'.map L ≤ KB`
and `dim (A / KA') + 1 = dim (A / KA)`. -/
lemma exists_codim_one_quotient_of_ker
    {A B : Type*}
    [AddCommGroup A] [Module K A] [Module.Finite K A]
    [AddCommGroup B] [Module K B] [Module.Finite K B]
    (L : A →ₗ[K] B) (KA : Submodule K A) (KB : Submodule K B)
    (hLA : KA.map L ≤ KB)
    (hpos : 0 < Module.finrank K
      (LinearMap.ker (Submodule.mapQ KA KB L (Submodule.map_le_iff_le_comap.mp hLA)))) :
    ∃ KA' : Submodule K A, KA ≤ KA' ∧ KA'.map L ≤ KB ∧
      Module.finrank K (A ⧸ KA') + 1 = Module.finrank K (A ⧸ KA) := by
  let L_V := Submodule.mapQ KA KB L (Submodule.map_le_iff_le_comap.mp hLA)
  have hpos' : 0 < Module.finrank K (LinearMap.ker L_V) := hpos
  have hnt : Nontrivial (LinearMap.ker L_V) := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    have h0 := Module.finrank_zero_of_subsingleton (R := K) (M := LinearMap.ker L_V)
    omega
  obtain ⟨⟨x, hx_ker⟩, hx_ne⟩ := exists_ne (0 : LinearMap.ker L_V)
  have hx0 : x ≠ 0 := fun h => hx_ne (Subtype.ext h)
  let line : Submodule K (A ⧸ KA) := K ∙ x
  let KA' : Submodule K A := line.comap KA.mkQ
  have hKA_le : KA ≤ KA' := by
    intro a ha
    change KA.mkQ a ∈ line
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero KA).mpr ha]
    exact Submodule.zero_mem _
  have hKA'_map : KA'.map L ≤ KB := by
    rintro _ ⟨a, ha, rfl⟩
    have hmem : KA.mkQ a ∈ line := ha
    rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    have hzero : L_V (KA.mkQ a) = 0 := by
      rw [← hc, map_smul, LinearMap.mem_ker.mp hx_ker, smul_zero]
    have hmk : KB.mkQ (L a) = 0 := hzero
    exact (Submodule.Quotient.mk_eq_zero KB).mp hmk
  -- Quotient equivalence A ⧸ KA' ≃ₗ[K] (A ⧸ KA) ⧸ line
  let qmap : A →ₗ[K] ((A ⧸ KA) ⧸ line) := line.mkQ.comp KA.mkQ
  have hker_qmap : LinearMap.ker qmap = KA' := by
    ext a
    simp [qmap, KA', LinearMap.mem_ker, Submodule.mem_comap]
  have hsurj_qmap : Function.Surjective qmap :=
    (Submodule.Quotient.mk_surjective line).comp (Submodule.Quotient.mk_surjective KA)
  let e : (A ⧸ KA') ≃ₗ[K] ((A ⧸ KA) ⧸ line) :=
    (Submodule.quotEquivOfEq KA' (LinearMap.ker qmap) hker_qmap.symm).trans
      (LinearMap.quotKerEquivOfSurjective qmap hsurj_qmap)
  have hline_dim : Module.finrank K line = 1 := finrank_span_singleton hx0
  have hquot_dim := Submodule.finrank_quotient_add_finrank line
  refine ⟨KA', hKA_le, hKA'_map, ?_⟩
  rw [e.finrank_eq]
  omega

end LinearAlgebraBounds

section Subrepresentations

variable {I : Type*} [Fintype I] [DecidableEq I]
variable (K : Type*) [Field K]

/-- A subrepresentation `S ≤ P` of the mesh-quotient path representation `P` (`RESULT-3.md` §3). -/
structure Subrep {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι) (b : ℕ × I) where
  space : ∀ v : ℕ × I, Submodule K (PathRep K hA b v)
  closed : ∀ {z v : ℕ × I} (δ : Arrow A ι hA.valid z v),
    (space z).map (P_arrow K hA b δ) ≤ space v

variable {K}

/-- Dimension vector `n_v = dim (P_v / S_v)` of the quotient `V = P / S`. -/
noncomputable def Subrep.dimVec {A : SymmGCM I} {ι : ℕ → I} {hA : IsAdapted A.toGCM ι} {b : ℕ × I}
    (S : Subrep K hA b) (v : ℕ × I) : ℕ :=
  Module.finrank K (PathRep K hA b v ⧸ S.space v)

/-- Finite total dimension condition: only finitely many vertices have nonzero quotient space. -/
def Subrep.FiniteTotalDim {A : SymmGCM I} {ι : ℕ → I} {hA : IsAdapted A.toGCM ι} {b : ℕ × I}
    (S : Subrep K hA b) : Prop :=
  Set.Finite {v : ℕ × I | S.dimVec v ≠ 0}

/-- Dimension vector packaged as a finitely supported function `(ℕ × I) →₀ ℕ`. -/
noncomputable def Subrep.dimFinsupp {A : SymmGCM I} {ι : ℕ → I} {hA : IsAdapted A.toGCM ι}
    {b : ℕ × I} (S : Subrep K hA b) (hfin : S.FiniteTotalDim) : (ℕ × I) →₀ ℕ :=
  Finsupp.ofSupportFinite S.dimVec hfin

@[simp]
lemma Subrep.dimFinsupp_apply {A : SymmGCM I} {ι : ℕ → I} {hA : IsAdapted A.toGCM ι}
    {b : ℕ × I} (S : Subrep K hA b) (hfin : S.FiniteTotalDim) (v : ℕ × I) :
    S.dimFinsupp hfin v = S.dimVec v := rfl

/-- Associated linear form `f_V = x_b - ∑_u (dim V_u) β_u^A` (`RESULT-3.md` Proposition 4). -/
noncomputable def Subrep.form {A : SymmGCM I} {ι : ℕ → I} {hA : IsAdapted A.toGCM ι} {b : ℕ × I}
    (S : Subrep K hA b) (hfin : S.FiniteTotalDim) : Form I :=
  xCoord b - (S.dimFinsupp hfin).sum (fun u c => (c : ℤ) • betaDouble A.toGCM ι hA.valid u)

/-- The zero quotient `V = P / P = 0` (`S_v = ⊤` at every vertex). -/
noncomputable def Subrep.top {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι) (b : ℕ × I) :
    Subrep K hA b where
  space _ := ⊤
  closed _ := le_top

lemma Subrep.top_dimVec {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι) (b v : ℕ × I) :
    (Subrep.top (K := K) hA b).dimVec v = 0 := by
  unfold Subrep.dimVec Subrep.top
  have : Subsingleton (PathRep K hA b v ⧸ (⊤ : Submodule K (PathRep K hA b v))) :=
    Submodule.Quotient.subsingleton_iff.mpr rfl
  exact Module.finrank_zero_of_subsingleton

lemma Subrep.top_finiteTotalDim {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι)
    (b : ℕ × I) : (Subrep.top (K := K) hA b).FiniteTotalDim := by
  unfold Subrep.FiniteTotalDim
  have heq : {v : ℕ × I | (Subrep.top (K := K) hA b).dimVec v ≠ 0} = ∅ := by
    ext v
    simp [Subrep.top_dimVec]
  rw [heq]
  exact Set.finite_empty

lemma Subrep.top_form {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι) (b : ℕ × I) :
    (Subrep.top (K := K) hA b).form (Subrep.top_finiteTotalDim hA b) = xCoord b := by
  unfold Subrep.form
  have h0 : (Subrep.top (K := K) hA b).dimFinsupp (Subrep.top_finiteTotalDim hA b) = 0 := by
    ext v
    exact Subrep.top_dimVec hA b v
  rw [h0, Finsupp.sum_zero_index, sub_zero]

lemma Subrep.dimVec_eq_zero_of_layer_lt {A : SymmGCM I} {ι : ℕ → I} {hA : IsAdapted A.toGCM ι}
    {b : ℕ × I} (S : Subrep K hA b) {v : ℕ × I} (hlt : v.1 < b.1) : S.dimVec v = 0 := by
  unfold Subrep.dimVec
  have := pathRep_subsingleton_of_layer_lt K hA hlt
  have : Subsingleton (PathRep K hA b v ⧸ S.space v) :=
    ⟨fun x y => by
      obtain ⟨x', rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨y', rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [Subsingleton.elim x' y']⟩
  exact Module.finrank_zero_of_subsingleton

lemma Subrep.dimFinsupp_support_ge {A : SymmGCM I} {ι : ℕ → I} {hA : IsAdapted A.toGCM ι}
    {b : ℕ × I} (S : Subrep K hA b) (hfin : S.FiniteTotalDim) :
    ∀ u ∈ (S.dimFinsupp hfin).support, b.1 ≤ u.1 := by
  intro u hu
  by_contra hlt
  have hne : S.dimVec u ≠ 0 := Finsupp.mem_support_iff.mp hu
  exact hne (S.dimVec_eq_zero_of_layer_lt (lt_of_not_ge hlt))

/-- Middle submodule `M_K(v) = ⨁_{γ : z → v} S_z ≤ M_P(v)`. -/
noncomputable def Subrep.midSub {A : SymmGCM I} {ι : ℕ → I} {hA : IsAdapted A.toGCM ι} {b : ℕ × I}
    (S : Subrep K hA b) (v : ℕ × I) : Submodule K (M_P K hA b v) :=
  Submodule.pi Set.univ (fun γ : InArrow A ι hA.valid v => S.space γ.src)

lemma Subrep.midSub_map_R {A : SymmGCM I} {ι : ℕ → I} {hA : IsAdapted A.toGCM ι} {b : ℕ × I}
    (S : Subrep K hA b) (v : ℕ × I) :
    (S.midSub v).map (R_P K hA b v) ≤ S.space v := by
  rintro _ ⟨f, hf, rfl⟩
  change (∑ γ : InArrow A ι hA.valid v, P_arrow K hA b γ.toArrow (f γ)) ∈ S.space v
  apply Submodule.sum_mem
  intro γ _
  exact S.closed γ.toArrow ⟨f γ, hf γ trivial, rfl⟩

lemma Subrep.space_map_L_succ {A : SymmGCM I} {ι : ℕ → I} {hA : IsAdapted A.toGCM ι} {b : ℕ × I}
    (S : Subrep K hA b) (tp : ℕ) (i : I) :
    (S.space (tp, i)).map (L_P_succ K hA b tp i) ≤ S.midSub (tp + 1, i) := by
  rintro _ ⟨x, hx, rfl⟩ γ _
  exact S.closed γ.pair ⟨x, hx, rfl⟩

/-- Middle space `M_P(v)` is finite-dimensional over `K`. -/
instance M_P_finite {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι) (b v : ℕ × I) :
    Module.Finite K (M_P K hA b v) :=
  Module.Finite.pi

/-- `dim (M_P(v) / M_K(v)) = ∑_{γ : InArrow v} dim V_{γ.src}`. -/
lemma Subrep.finrank_quot_midSub {A : SymmGCM I} {ι : ℕ → I} {hA : IsAdapted A.toGCM ι} {b : ℕ × I}
    (S : Subrep K hA b) (v : ℕ × I) :
    Module.finrank K (M_P K hA b v ⧸ S.midSub v) =
      ∑ γ : InArrow A ι hA.valid v, S.dimVec γ.src := by
  let q : M_P K hA b v →ₗ[K] (∀ γ : InArrow A ι hA.valid v, PathRep K hA b γ.src ⧸ S.space γ.src) :=
    { toFun := fun f γ => (S.space γ.src).mkQ (f γ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker : LinearMap.ker q = S.midSub v := by
    ext f
    simp only [LinearMap.mem_ker, Subrep.midSub, Submodule.mem_pi, Set.mem_univ, forall_true_left,
      funext_iff, Pi.zero_apply]
    constructor
    · intro h γ
      exact (Submodule.Quotient.mk_eq_zero _).mp (h γ)
    · intro h γ
      exact (Submodule.Quotient.mk_eq_zero _).mpr (h γ)
  have hsurj : Function.Surjective q := by
    intro g
    choose f hf using fun γ => Submodule.Quotient.mk_surjective (S.space γ.src) (g γ)
    exact ⟨f, funext hf⟩
  let e := (Submodule.quotEquivOfEq (S.midSub v) (LinearMap.ker q) hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective q hsurj)
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  rfl

/-- **Equation (5) of `RESULT-3.md`**: exact coefficient of `x_v` in `f_V`. -/
lemma Subrep.form_apply {A : SymmGCM I} {ι : ℕ → I} {hA : IsAdapted A.toGCM ι} {b : ℕ × I}
    (S : Subrep K hA b) (hfin : S.FiniteTotalDim) (v : ℕ × I) :
    (S.form hfin) v =
      (if v = b then (1 : ℤ) else 0) +
      ((∑ γ : InArrow A ι hA.valid v, S.dimVec γ.src : ℕ) : ℤ) -
      (match v.1 with | 0 => 0 | tp + 1 => (S.dimVec (tp, v.2) : ℤ)) -
      (S.dimVec v : ℤ) := by
  unfold Subrep.form
  rw [Finsupp.sub_apply, xCoord_apply]
  have hxb : (if b = v then (1 : ℤ) else 0) = (if v = b then 1 else 0) := by
    by_cases h : v = b
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hxb]
  -- Evaluate the finite sum ∑ u, (S.dimVec u : ℤ) * betaDouble u v
  let n := S.dimFinsupp hfin
  have hsum_eval :
      (n.sum fun u c => (c : ℤ) • betaDouble A.toGCM ι hA.valid u) v =
        (S.dimVec v : ℤ) +
        (match v.1 with | 0 => 0 | tp + 1 => (S.dimVec (tp, v.2) : ℤ)) -
        ((∑ γ : InArrow A ι hA.valid v, S.dimVec γ.src : ℕ) : ℤ) := by
    -- Enlarge the sum over `n.support` to include `v`, `v^-`, and all incoming sources `(v.1 - p, j)`
    let T : Finset (ℕ × I) :=
      n.support ∪ {v} ∪ (match v.1 with | 0 => ∅ | tp + 1 => {(tp, v.2)}) ∪
        Finset.univ.image (fun j : I => (v.1 - offset ι hA.valid v.2 j, j))
    have hT : (n.sum fun u c => (c : ℤ) • betaDouble A.toGCM ι hA.valid u) v =
        ∑ u ∈ T, (S.dimVec u : ℤ) * betaDouble A.toGCM ι hA.valid u v := by
      simp only [Finsupp.sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_subset
      · intro u hu
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hu))
      · intro u _ hunot
        have h0 : n u = 0 := Finsupp.notMem_support_iff.mp hunot
        change (n u : ℤ) * betaDouble A.toGCM ι hA.valid u v = 0
        rw [h0]
        simp
    rw [hT]
    simp_rw [betaDouble_apply, mul_add, Finset.sum_add_distrib]
    -- Part 1: ∑ u ∈ T, dimVec u * (if u = v then 1 else 0) = dimVec v
    have hp1 : (∑ u ∈ T, (S.dimVec u : ℤ) * if u = v then 1 else 0) = (S.dimVec v : ℤ) := by
      have hvT : v ∈ T :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self v)))
      rw [Finset.sum_eq_single v]
      · simp
      · intro u _ hne; simp [hne]
      · intro h; exact absurd hvT h
    -- Part 2: ∑ u ∈ T, dimVec u * (if (u.1 + 1, u.2) = v then 1 else 0)
    have hp2 : (∑ u ∈ T, (S.dimVec u : ℤ) * if (u.1 + 1, u.2) = v then 1 else 0) =
        match v.1 with | 0 => 0 | tp + 1 => (S.dimVec (tp, v.2) : ℤ) := by
      rcases v with ⟨tv, iv⟩
      cases tv with
      | zero =>
        apply Finset.sum_eq_zero
        intro u _
        have hne : (u.1 + 1, u.2) ≠ (0, iv) := fun h => by have := (Prod.mk.inj h).1; omega
        simp [hne]
      | succ tp =>
        have hpT : (tp, iv) ∈ T :=
          Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
        rw [Finset.sum_eq_single (tp, iv)]
        · simp
        · intro u _ hne
          have hne' : (u.1 + 1, u.2) ≠ (tp + 1, iv) := by
            intro h
            exact hne (Prod.ext (Nat.succ.inj (Prod.mk.inj h).1) (Prod.mk.inj h).2)
          simp [hne']
        · intro h; exact absurd hpT h
    -- Part 3: ∑ u ∈ T, dimVec u * (if A u.2 v.2 < 0 ∧ u.1 + offset v.2 u.2 = v.1 then A u.2 v.2 else 0)
    have hp3 :
        (∑ u ∈ T, (S.dimVec u : ℤ) *
          if A.entry u.2 v.2 < 0 ∧ u.1 + offset ι hA.valid v.2 u.2 = v.1 then
            A.entry u.2 v.2 else 0) =
        -((∑ γ : InArrow A ι hA.valid v, S.dimVec γ.src : ℕ) : ℤ) := by
      rw [sum_inArrow, Nat.cast_sum, ← Finset.sum_neg_distrib]
      -- Each color j : I contributes at most one vertex u = (v.1 - offset v.2 j, j) ∈ T
      have hterm_T : ∀ u ∈ T,
          (S.dimVec u : ℤ) *
            (if A.entry u.2 v.2 < 0 ∧ u.1 + offset ι hA.valid v.2 u.2 = v.1 then
              A.entry u.2 v.2 else 0) =
          if A.entry v.2 u.2 < 0 ∧ offset ι hA.valid v.2 u.2 ≤ v.1 ∧
              u.1 = v.1 - offset ι hA.valid v.2 u.2 then
            -((A.toGCM.mult v.2 u.2 * S.dimVec (v.1 - offset ι hA.valid v.2 u.2, u.2) : ℕ) : ℤ)
          else 0 := by
        intro u _
        have hsym : A.entry u.2 v.2 = A.entry v.2 u.2 := A.symm u.2 v.2
        rw [hsym]
        by_cases hc : A.entry v.2 u.2 < 0 ∧ u.1 + offset ι hA.valid v.2 u.2 = v.1
        · have hc' : A.entry v.2 u.2 < 0 ∧ offset ι hA.valid v.2 u.2 ≤ v.1 ∧
              u.1 = v.1 - offset ι hA.valid v.2 u.2 := ⟨hc.1, by omega, by omega⟩
          rw [ite_eq_left hc, ite_eq_left hc']
          have hpair : (v.1 - offset ι hA.valid v.2 u.2, u.2) = u := Prod.ext hc'.2.2.symm rfl
          rw [hpair, Nat.cast_mul, A.toGCM.int_mult_of_neg hc.1]
          ring
        · have hc' : ¬ (A.entry v.2 u.2 < 0 ∧ offset ι hA.valid v.2 u.2 ≤ v.1 ∧
              u.1 = v.1 - offset ι hA.valid v.2 u.2) := by
            rintro ⟨h1, h2, h3⟩
            exact hc ⟨h1, by omega⟩
          rw [ite_eq_right hc, ite_eq_right hc', mul_zero]
      rw [Finset.sum_congr rfl hterm_T]
      -- Match filtered sum over T with filtered sum over I via j ↦ (v.1 - offset v.2 j, j)
      rw [← Finset.sum_filter]
      have hrhs :
          (∑ j : I,
            -((if A.entry v.2 j < 0 ∧ offset ι hA.valid v.2 j ≤ v.1 then
              A.toGCM.mult v.2 j * S.dimVec (v.1 - offset ι hA.valid v.2 j, j)
            else 0 : ℕ) : ℤ)) =
          ∑ j ∈ Finset.univ.filter (fun j : I => A.entry v.2 j < 0 ∧ offset ι hA.valid v.2 j ≤ v.1),
            -((A.toGCM.mult v.2 j * S.dimVec (v.1 - offset ι hA.valid v.2 j, j) : ℕ) : ℤ) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> simp
      rw [hrhs]
      refine Finset.sum_nbij (fun u => u.2) ?_ ?_ ?_ ?_
      · intro u hu
        have hcond := (Finset.mem_filter.mp hu).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond.1, hcond.2.1⟩
      · intro u₁ hu₁ u₂ hu₂ heq
        dsimp only at heq
        have h1 := (Finset.mem_filter.mp hu₁).2.2.2
        have h2 := (Finset.mem_filter.mp hu₂).2.2.2
        exact Prod.ext (by rw [h1, h2, heq]) heq
      · intro j hj
        have hcond := (Finset.mem_filter.mp hj).2
        refine ⟨(v.1 - offset ι hA.valid v.2 j, j), ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨?_, hcond.1, hcond.2, rfl⟩
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      · intro u _; rfl
    rw [hp1, hp2, hp3]
    ring
  rw [hsum_eval]
  ring

/-- Helper: modifying `S.space` at a single vertex `v₀` preserves `FiniteTotalDim` and updates
`dimVec` only at `v₀`. -/
private lemma update_finiteTotalDim {A : SymmGCM I} {ι : ℕ → I} {hA : IsAdapted A.toGCM ι}
    {b : ℕ × I} (S S' : Subrep K hA b) (hfin : S.FiniteTotalDim) (v₀ : ℕ × I)
    (hother : ∀ u : ℕ × I, u ≠ v₀ → S'.space u = S.space u) :
    S'.FiniteTotalDim := by
  have hsub : {v : ℕ × I | S'.dimVec v ≠ 0} ⊆ insert v₀ {v : ℕ × I | S.dimVec v ≠ 0} := by
    intro v hv
    by_cases heq : v = v₀
    · subst heq
      exact Set.mem_insert _ _
    · refine Set.mem_insert_of_mem v₀ ?_
      change S.dimVec v ≠ 0
      unfold Subrep.dimVec at hv ⊢
      rw [← hother v heq]
      exact hv
  exact (hfin.insert v₀).subset hsub

/-- **Positive move (`RESULT-3.md` eq. (6))**: if `c_v > 0`, replacing `K_v` by a hyperplane
containing `im R_K` produces a subrepresentation realizing `f_V - β_v^A`. -/
lemma subrep_pos_move {A : SymmGCM I} {ι : ℕ → I} {hA : IsAdapted A.toGCM ι} {b : ℕ × I}
    (S : Subrep K hA b) (hfin : S.FiniteTotalDim) (v : ℕ × I)
    (hpos : 0 < (S.form hfin) v) :
    ∃ (S' : Subrep K hA b) (hfin' : S'.FiniteTotalDim),
      S'.form hfin' = S.form hfin - betaDouble A.toGCM ι hA.valid v := by
  have hcoeff := S.form_apply hfin v
  have hmid_dim := S.finrank_quot_midSub v
  have hlt : Module.finrank K ((S.midSub v).map (R_P K hA b v)) < Module.finrank K (S.space v) := by
    rcases v with ⟨tv, iv⟩
    cases tv with
    | zero =>
      have hbound := three_term_pos_bound (K := K)
        (0 : (Fin 0 → K) →ₗ[K] M_P K hA b (0, iv)) (R_P K hA b (0, iv))
        (⊥ : Submodule K (Fin 0 → K)) (S.midSub (0, iv)) (S.space (0, iv))
        (if (0, iv) = b then 1 else 0)
        (by rw [ker_R_P_zero, LinearMap.range_zero])
        (finrank_coker_R_P K hA b (0, iv))
        (by simp)
        (S.midSub_map_R (0, iv))
      have hunit_dim : Module.finrank K ((Fin 0 → K) ⧸ (⊥ : Submodule K (Fin 0 → K))) = 0 :=
        Module.finrank_zero_of_subsingleton
      rw [hunit_dim] at hbound
      dsimp only at hcoeff
      rw [← hmid_dim] at hcoeff
      unfold Subrep.dimVec at hcoeff
      rw [hcoeff] at hpos
      have hltZ : (Module.finrank K ((S.midSub (0, iv)).map (R_P K hA b (0, iv))) : ℤ) <
          (Module.finrank K (S.space (0, iv)) : ℤ) := by
        by_cases hvb : (0, iv) = b <;>
          simp only [hvb, ↓reduceIte, Nat.cast_one, Nat.cast_zero] at hpos hbound <;> linarith
      exact_mod_cast hltZ
    | succ tp =>
      have hbound := three_term_pos_bound (K := K)
        (L_P_succ K hA b tp iv) (R_P K hA b (tp + 1, iv))
        (S.space (tp, iv)) (S.midSub (tp + 1, iv)) (S.space (tp + 1, iv))
        (if (tp + 1, iv) = b then 1 else 0)
        (ker_R_P_succ K hA b tp iv)
        (finrank_coker_R_P K hA b (tp + 1, iv))
        (S.space_map_L_succ tp iv)
        (S.midSub_map_R (tp + 1, iv))
      dsimp only at hcoeff
      rw [← hmid_dim] at hcoeff
      unfold Subrep.dimVec at hcoeff
      rw [hcoeff] at hpos
      have hltZ : (Module.finrank K ((S.midSub (tp + 1, iv)).map (R_P K hA b (tp + 1, iv))) : ℤ) <
          (Module.finrank K (S.space (tp + 1, iv)) : ℤ) := by
        by_cases hvb : (tp + 1, iv) = b <;>
          simp only [hvb, ↓reduceIte, Nat.cast_one, Nat.cast_zero] at hpos hbound <;> linarith
      exact_mod_cast hltZ
  obtain ⟨K'v, hR_le, hK'_le, hK'_dim⟩ :=
    exists_hyperplane_containing (S.midSub_map_R v) hlt
  let S' : Subrep K hA b :=
    { space := fun u => if h : u = v then h ▸ K'v else S.space u
      closed := by
        intro z u δ
        by_cases huv : u = v
        · subst huv
          have hzv : z ≠ u := fun heq => by
            subst heq
            exact lt_irrefl _ (isEdge_posOf_lt hA δ.edge)
          simp only [↓reduceDIte, dite_eq_right hzv]
          refine arrow_rec_inArrow (v := u)
            (P := fun z δ => (S.space z).map (P_arrow K hA b δ) ≤ K'v) ?_ δ
          intro γ
          rintro _ ⟨x, hx, rfl⟩
          apply hR_le
          refine ⟨Pi.single (M := fun γ' : InArrow A ι hA.valid u => PathRep K hA b γ'.src) γ x,
            ?_, ?_⟩
          · intro γ' _
            by_cases heq : γ' = γ
            · subst heq; simp [hx]
            · simp [Pi.single_eq_of_ne heq]
          · change (∑ γ' : InArrow A ι hA.valid u,
              P_arrow K hA b γ'.toArrow
                (Pi.single (M := fun γ' => PathRep K hA b γ'.src) γ x γ')) = _
            rw [Finset.sum_eq_single γ]
            · simp
            · intro γ' _ hne; simp [Pi.single_eq_of_ne hne]
            · intro h; exact absurd (Finset.mem_univ γ) h
        · simp only [dite_eq_right huv]
          by_cases hzv : z = v
          · subst hzv
            simp only [↓reduceDIte]
            exact le_trans (Submodule.map_mono hK'_le) (S.closed δ)
          · simp only [dite_eq_right hzv]
            exact S.closed δ }
  have hS'_other : ∀ u, u ≠ v → S'.space u = S.space u := fun u h => dite_eq_right h
  have hfin' : S'.FiniteTotalDim := update_finiteTotalDim S S' hfin v hS'_other
  have hdim_eq : S'.dimFinsupp hfin' = S.dimFinsupp hfin + Finsupp.single v 1 := by
    ext u
    rw [Finsupp.add_apply, Finsupp.single_apply, Subrep.dimFinsupp_apply, Subrep.dimFinsupp_apply]
    by_cases huv : u = v
    · subst huv
      rw [ite_eq_left rfl]
      have hsp : S'.space u = K'v := dite_eq_left rfl
      unfold Subrep.dimVec
      rw [hsp]
      exact hK'_dim
    · rw [ite_eq_right (Ne.symm huv), add_zero]
      unfold Subrep.dimVec
      rw [hS'_other u huv]
  refine ⟨S', hfin', ?_⟩
  unfold Subrep.form
  rw [hdim_eq]
  have hsum_add := Finsupp.sum_add_index' (f := S.dimFinsupp hfin) (g := Finsupp.single v 1)
    (h := fun u (c : ℕ) => (c : ℤ) • betaDouble A.toGCM ι hA.valid u)
    (fun _ => by simp) (fun _ c₁ c₂ => by push_cast; rw [add_zsmul])
  rw [hsum_add, Finsupp.sum_single_index (by simp), Nat.cast_one, one_zsmul]
  abel

/-- **Negative bound (`RESULT-3.md` eq. (7))**: at layer `b.1` (and at every first occurrence),
`c_v ≥ 0`. -/
lemma subrep_layer_nonneg {A : SymmGCM I} {ι : ℕ → I} {hA : IsAdapted A.toGCM ι} {b : ℕ × I}
    (S : Subrep K hA b) (hfin : S.FiniteTotalDim) (v : ℕ × I)
    (hv : v.1 = 0 ∨ v.1 = b.1) : 0 ≤ (S.form hfin) v := by
  have hcoeff := S.form_apply hfin v
  have hmid_dim := S.finrank_quot_midSub v
  rcases v with ⟨tv, iv⟩
  cases tv with
  | zero =>
    have hbound := three_term_neg_bound (K := K)
      (0 : (Fin 0 → K) →ₗ[K] M_P K hA b (0, iv)) (R_P K hA b (0, iv))
      (⊥ : Submodule K (Fin 0 → K)) (S.midSub (0, iv)) (S.space (0, iv))
      (if (0, iv) = b then 1 else 0)
      (by ext; simp)
      (finrank_coker_R_P K hA b (0, iv))
      (by simp)
      (S.midSub_map_R (0, iv))
    dsimp only at hbound
    have hker0 : Module.finrank K (LinearMap.ker (Submodule.mapQ (⊥ : Submodule K (Fin 0 → K))
        (S.midSub (0, iv)) (0 : (Fin 0 → K) →ₗ[K] M_P K hA b (0, iv))
        (Submodule.map_le_iff_le_comap.mp (by simp)))) = 0 :=
      Module.finrank_zero_of_subsingleton
    have hunit0 : Module.finrank K ((Fin 0 → K) ⧸ (⊥ : Submodule K (Fin 0 → K))) = 0 :=
      Module.finrank_zero_of_subsingleton
    rw [hker0, hunit0] at hbound
    dsimp only at hcoeff
    rw [← hmid_dim] at hcoeff
    unfold Subrep.dimVec at hcoeff
    rw [hcoeff]
    by_cases hvb : (0, iv) = b <;>
      simp only [hvb, ↓reduceIte, Nat.cast_one, Nat.cast_zero] at hbound ⊢ <;> linarith
  | succ tp =>
    have htp_lt : tp < b.1 := by
      rcases hv with h0 | hb
      · omega
      · dsimp only at hb; omega
    have hsub := pathRep_subsingleton_of_layer_lt K hA (b := b) (v := (tp, iv)) htp_lt
    have hqsub : Subsingleton (PathRep K hA b (tp, iv) ⧸ S.space (tp, iv)) :=
      ⟨fun x y => by
        obtain ⟨x', rfl⟩ := Submodule.Quotient.mk_surjective _ x
        obtain ⟨y', rfl⟩ := Submodule.Quotient.mk_surjective _ y
        rw [Subsingleton.elim x' y']⟩
    have hbound := three_term_neg_bound (K := K)
      (L_P_succ K hA b tp iv) (R_P K hA b (tp + 1, iv))
      (S.space (tp, iv)) (S.midSub (tp + 1, iv)) (S.space (tp + 1, iv))
      (if (tp + 1, iv) = b then 1 else 0)
      (R_P_comp_L_P_succ K hA b tp iv)
      (finrank_coker_R_P K hA b (tp + 1, iv))
      (S.space_map_L_succ tp iv)
      (S.midSub_map_R (tp + 1, iv))
    dsimp only at hbound
    have hker0 : Module.finrank K (LinearMap.ker (Submodule.mapQ (S.space (tp, iv))
        (S.midSub (tp + 1, iv)) (L_P_succ K hA b tp iv)
        (Submodule.map_le_iff_le_comap.mp (S.space_map_L_succ tp iv)))) = 0 :=
      Module.finrank_zero_of_subsingleton
    have hpred0 : Module.finrank K (PathRep K hA b (tp, iv) ⧸ S.space (tp, iv)) = 0 :=
      Module.finrank_zero_of_subsingleton
    rw [hker0, hpred0] at hbound
    dsimp only at hcoeff
    rw [← hmid_dim] at hcoeff
    unfold Subrep.dimVec at hcoeff
    rw [hpred0] at hcoeff
    rw [hcoeff]
    by_cases hvb : (tp + 1, iv) = b <;>
      simp only [hvb, ↓reduceIte, Nat.cast_one, Nat.cast_zero] at hbound ⊢ <;> linarith

/-- **Negative move (`RESULT-3.md` eq. (7))**: if `c_{(tp + 1, i)} < 0`, quotienting by a line
in `ker L_V` at `p = (tp, i)` yields a subrepresentation realizing `f_V + β_p^A`. -/
lemma subrep_neg_move {A : SymmGCM I} {ι : ℕ → I} {hA : IsAdapted A.toGCM ι} {b : ℕ × I}
    (S : Subrep K hA b) (hfin : S.FiniteTotalDim) (tp : ℕ) (i : I)
    (hneg : (S.form hfin) (tp + 1, i) < 0) :
    ∃ (S' : Subrep K hA b) (hfin' : S'.FiniteTotalDim),
      S'.form hfin' = S.form hfin + betaDouble A.toGCM ι hA.valid (tp, i) := by
  have hcoeff := S.form_apply hfin (tp + 1, i)
  have hmid_dim := S.finrank_quot_midSub (tp + 1, i)
  have hbound := three_term_neg_bound (K := K)
    (L_P_succ K hA b tp i) (R_P K hA b (tp + 1, i))
    (S.space (tp, i)) (S.midSub (tp + 1, i)) (S.space (tp + 1, i))
    (if (tp + 1, i) = b then 1 else 0)
    (R_P_comp_L_P_succ K hA b tp i)
    (finrank_coker_R_P K hA b (tp + 1, i))
    (S.space_map_L_succ tp i)
    (S.midSub_map_R (tp + 1, i))
  dsimp only at hcoeff hbound
  rw [← hmid_dim] at hcoeff
  unfold Subrep.dimVec at hcoeff
  rw [hcoeff] at hneg
  have hker_pos : 0 < Module.finrank K
      (LinearMap.ker (Submodule.mapQ (S.space (tp, i)) (S.midSub (tp + 1, i))
        (L_P_succ K hA b tp i) (Submodule.map_le_iff_le_comap.mp (S.space_map_L_succ tp i)))) := by
    have hposZ : (0 : ℤ) < (Module.finrank K
        (LinearMap.ker (Submodule.mapQ (S.space (tp, i)) (S.midSub (tp + 1, i))
          (L_P_succ K hA b tp i) (Submodule.map_le_iff_le_comap.mp (S.space_map_L_succ tp i)))) : ℤ) := by
      by_cases hvb : (tp + 1, i) = b <;>
        simp only [hvb, ↓reduceIte, Nat.cast_one, Nat.cast_zero] at hneg hbound <;> linarith
    exact_mod_cast hposZ
  obtain ⟨K'p, hKp_le, hKp_map, hKp_dim⟩ :=
    exists_codim_one_quotient_of_ker (L_P_succ K hA b tp i)
      (S.space (tp, i)) (S.midSub (tp + 1, i)) (S.space_map_L_succ tp i) hker_pos
  -- Build S' by replacing S.space (tp, i) with K'p
  let S' : Subrep K hA b :=
    { space := fun u => if h : u = (tp, i) then h ▸ K'p else S.space u
      closed := by
        intro z u δ
        by_cases hzp : z = (tp, i)
        · subst hzp
          have hup : u ≠ (tp, i) := fun heq => by
            subst heq
            exact lt_irrefl _ (isEdge_posOf_lt hA δ.edge)
          simp only [↓reduceDIte, dite_eq_right hup]
          -- Every outgoing arrow out of (tp, i) is paired with some γ : InArrow (tp + 1, i)!
          refine arrow_rec_outArrow (tp := tp) (i := i)
            (P := fun u δ => K'p.map (P_arrow K hA b δ) ≤ S.space u) ?_ δ
          intro γ
          rintro _ ⟨x, hx, rfl⟩
          exact hKp_map ⟨x, hx, rfl⟩ γ trivial
        · simp only [dite_eq_right hzp]
          by_cases hup : u = (tp, i)
          · subst hup
            simp only [↓reduceDIte]
            exact le_trans (S.closed δ) hKp_le
          · simp only [dite_eq_right hup]
            exact S.closed δ }
  have hS'_other : ∀ u, u ≠ (tp, i) → S'.space u = S.space u := fun u h => dite_eq_right h
  have hfin' : S'.FiniteTotalDim := update_finiteTotalDim S S' hfin (tp, i) hS'_other
  have hdim_eq : S.dimFinsupp hfin = S'.dimFinsupp hfin' + Finsupp.single (tp, i) 1 := by
    ext u
    rw [Finsupp.add_apply, Finsupp.single_apply, Subrep.dimFinsupp_apply, Subrep.dimFinsupp_apply]
    by_cases hup : u = (tp, i)
    · subst hup
      rw [ite_eq_left rfl]
      have hsp : S'.space (tp, i) = K'p := dite_eq_left rfl
      unfold Subrep.dimVec
      rw [hsp]
      exact hKp_dim.symm
    · rw [ite_eq_right (Ne.symm hup), add_zero]
      unfold Subrep.dimVec
      rw [hS'_other u hup]
  refine ⟨S', hfin', ?_⟩
  unfold Subrep.form
  rw [hdim_eq]
  have hsum_add := Finsupp.sum_add_index' (f := S'.dimFinsupp hfin') (g := Finsupp.single (tp, i) 1)
    (h := fun u (c : ℕ) => (c : ℤ) • betaDouble A.toGCM ι hA.valid u)
    (fun _ => by simp) (fun _ c₁ c₂ => by push_cast; rw [add_zsmul])
  rw [hsum_add, Finsupp.sum_single_index (by simp), Nat.cast_one, one_zsmul]
  abel

end Subrepresentations

section Proposition4

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Proposition 4 (`RESULT-3.md` §3)** over an arbitrary field `K`:
For any symmetric GCM `A`, adapted sequence `ι`, and seed `b = (s, k)`, the set `W` of forms
`f_V = x_b - ∑_u (dim V_u) β_u^A` over finite-total-dimension quotients `V = P / S` of the
mesh-quotient path representation `P` equals `U(b) = U^+(b) = Trop(M_{s,k,ι})`. -/
theorem symmetric_proposition4 (K : Type*) [Field K] {A : SymmGCM I} {ι : ℕ → I}
    (hA : IsAdapted A.toGCM ι) (b : ℕ × I) :
    let W : Set (Form I) :=
      {φ | ∃ (S : Subrep K hA b) (hfin : S.FiniteTotalDim), φ = S.form hfin}
    W = {φ | SignedOrbit A.toGCM ι hA.valid b φ} ∧
    {φ | SignedOrbit A.toGCM ι hA.valid b φ} = {φ | PosOrbit A.toGCM ι hA.valid b φ} ∧
    {φ | PosOrbit A.toGCM ι hA.valid b φ} =
      trop '' {X | MonomialComp A.toGCM ι hA.valid b.1 b.2 X} := by
  intro W
  apply lemma3_orbit_eq hA b W
  · exact ⟨Subrep.top hA b, Subrep.top_finiteTotalDim hA b, (Subrep.top_form hA b).symm⟩
  · rintro u φ ⟨S, hfin, rfl⟩
    unfold unitAction
    by_cases hpos : 0 < (S.form hfin) u
    · rw [ite_eq_left hpos]
      obtain ⟨S', hfin', hEq⟩ := subrep_pos_move S hfin u hpos
      exact ⟨S', hfin', hEq.symm⟩
    · rw [ite_eq_right hpos]
      by_cases hneg : (S.form hfin) u < 0
      · rw [ite_eq_left hneg]
        rcases u with ⟨tu, iu⟩
        cases tu with
        | zero => exact ⟨S, hfin, rfl⟩
        | succ tp =>
          obtain ⟨S', hfin', hEq⟩ := subrep_neg_move S hfin tp iu hneg
          exact ⟨S', hfin', hEq.symm⟩
      · rw [ite_eq_right hneg]
        exact ⟨S, hfin, rfl⟩
  · rintro φ ⟨S, hfin, rfl⟩ j
    exact subrep_layer_nonneg S hfin (b.1, j) (Or.inr rfl)
  · rintro φ ⟨S, hfin, rfl⟩
    exact ⟨S.dimFinsupp hfin, S.dimFinsupp_support_ge hfin, rfl⟩

/-- Field-free summary of Proposition 4 (instantiating `K = ℚ`) for use in symmetrizable descent:
for every symmetric GCM `A`, adapted sequence `ι`, and seed `b = (s, k)`:
1. `U^+(b) = U(b) = Trop(M_{s,k,ι})`;
2. Every `φ ∈ U^+(b)` has nonnegative coefficients at layer `s`;
3. Every `φ ∈ U^+(b)` expands as `x_b - ∑_{u.1 ≥ s} n_u β_u^A` (`n_u ∈ ℕ`, finitely supported). -/
theorem symmetric_orbit_summary {A : SymmGCM I} {ι : ℕ → I} (hA : IsAdapted A.toGCM ι)
    (b : ℕ × I) :
    ({φ | SignedOrbit A.toGCM ι hA.valid b φ} = {φ | PosOrbit A.toGCM ι hA.valid b φ}) ∧
    ({φ | PosOrbit A.toGCM ι hA.valid b φ} =
      trop '' {X | MonomialComp A.toGCM ι hA.valid b.1 b.2 X}) ∧
    (∀ φ, PosOrbit A.toGCM ι hA.valid b φ → ∀ j : I, 0 ≤ φ (b.1, j)) ∧
    (∀ φ, PosOrbit A.toGCM ι hA.valid b φ →
      ∃ n : (ℕ × I) →₀ ℕ, (∀ u ∈ n.support, b.1 ≤ u.1) ∧
        φ = xCoord b - n.sum (fun u c => (c : ℤ) • betaDouble A.toGCM ι hA.valid u)) := by
  have h4 := symmetric_proposition4 ℚ hA b
  rcases h4 with ⟨hW_Signed, hSigned_Pos, hPos_M⟩
  refine ⟨hSigned_Pos, hPos_M, ?_, ?_⟩
  · intro φ hφ j
    have hmem : φ ∈ {ψ | ∃ (S : Subrep ℚ hA b) (hfin : S.FiniteTotalDim), ψ = S.form hfin} := by
      rw [hW_Signed, hSigned_Pos]
      exact hφ
    rcases hmem with ⟨S, hfin, rfl⟩
    exact subrep_layer_nonneg S hfin (b.1, j) (Or.inr rfl)
  · intro φ hφ
    have hmem : φ ∈ {ψ | ∃ (S : Subrep ℚ hA b) (hfin : S.FiniteTotalDim), ψ = S.form hfin} := by
      rw [hW_Signed, hSigned_Pos]
      exact hφ
    rcases hmem with ⟨S, hfin, rfl⟩
    exact ⟨S.dimFinsupp hfin, S.dimFinsupp_support_ge hfin, rfl⟩

end Proposition4

end Kanakubo
