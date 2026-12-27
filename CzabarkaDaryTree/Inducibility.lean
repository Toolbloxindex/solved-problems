module

public import CzabarkaDaryTree.LowerBound
public import Mathlib.Order.LiminfLimsup

/-!
# Inducibility of Rooted Topological Trees, Theorem 1(c), and Corollaries 1 & 2

This module defines the faithful asymptotic inducibility functionals `strictInducibility`
(`i_d`), `dAryInducibility` (`I_d`), and `topoInducibility` (`J`) via `Filter.limsup`
over the filter `treeFilter P` of trees satisfying `P` with leaf count tending to infinity.
It proves:
- `inducibility_E63_exact` (Theorem 1(c)): `i_d(E_6^3) = I_d(E_6^3) = J(E_6^3) = 15/121`
  for every `d >= 3`;
- `theorem_1_main`: unified statement combining parts (a), (b), and (c) of Theorem 1;
- `disproof_CDSW20_conj1` (Corollary 1): refutation of Conjecture 1 of Czabarka et al. (2020)
  for every `d >= 3`;
- `affirmative_DW19_question2` (Corollary 2): affirmative resolution of Question 2 of
  Dossou-Olory and Wagner (2019);
- `strictInducibility_two_E63` and `dAryInducibility_two_E63`: sharpness at `d = 2`.
-/

@[expose] public section

namespace CzabarkaDaryTree

open TopoTree

/-- Filter of finite rooted topological trees satisfying predicate `P` with leaf count
tending to infinity. -/
def treeFilter (P : TopoTree → Prop) : Filter TopoTree :=
  Filter.comap TopoTree.leafCount Filter.atTop ⊓ Filter.principal {T | P T}

/-- Inducibility of pattern tree `D` over host trees satisfying `P`, defined literally as
`limsup_{|T| -> infinity, P(T)} gamma(D, T)`. -/
noncomputable def inducibilityClass (P : TopoTree → Prop) (D : TopoTree) : ℝ :=
  Filter.limsup (TopoTree.density D) (treeFilter P)

/-- Strictly `d`-ary inducibility `i_d(D)`. -/
noncomputable def strictInducibility (d : ℕ) (D : TopoTree) : ℝ :=
  inducibilityClass (TopoTree.IsStrictlyDAry d) D

/-- `d`-ary inducibility `I_d(D)`. -/
noncomputable def dAryInducibility (d : ℕ) (D : TopoTree) : ℝ :=
  inducibilityClass (TopoTree.IsDAry d) D

/-- Unrestricted topological inducibility `J(D)`. -/
noncomputable def topoInducibility (D : TopoTree) : ℝ :=
  inducibilityClass (fun _ => True) D

theorem eventually_treeFilter {P Q : TopoTree → Prop} :
    (∀ᶠ T in treeFilter P, Q T) ↔ ∃ N : ℕ, ∀ T : TopoTree, N ≤ T.leafCount → P T → Q T := by
  unfold treeFilter
  rw [Filter.eventually_inf_principal, Filter.eventually_comap, Filter.eventually_atTop]
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨N, fun T hT hP => hN T.leafCount hT T rfl hP⟩
  · rintro ⟨N, hN⟩
    exact ⟨N, fun n hn T hTn hP => hN T (hTn ▸ hn) hP⟩

theorem treeFilter_neBot_iff {P : TopoTree → Prop} :
    (treeFilter P).NeBot ↔ ∀ N : ℕ, ∃ T : TopoTree, N ≤ T.leafCount ∧ P T := by
  rw [Filter.neBot_iff, ne_eq, ← Filter.eventually_false_iff_eq_bot, eventually_treeFilter]
  push Not
  simp

private theorem density_set_nonempty (P : TopoTree → Prop) (D : TopoTree) :
    {a : ℝ | ∀ᶠ T in treeFilter P, density D T ≤ a}.Nonempty := by
  refine ⟨1, ?_⟩
  rw [Set.mem_ofPred_eq, eventually_treeFilter]
  exact ⟨0, fun T _ _ => density_le_one D T⟩

private theorem density_set_bddBelow {P : TopoTree → Prop} (hP : (treeFilter P).NeBot)
    (D : TopoTree) :
    BddBelow {a : ℝ | ∀ᶠ T in treeFilter P, density D T ≤ a} := by
  refine ⟨0, fun a ha => ?_⟩
  rw [Set.mem_ofPred_eq, eventually_treeFilter] at ha
  rcases ha with ⟨N, hN⟩
  obtain ⟨T, hTN, hPT⟩ := (treeFilter_neBot_iff.mp hP) N
  exact le_trans (density_nonneg D T) (hN T hTN hPT)

theorem inducibilityClass_le {P : TopoTree → Prop} (hP : (treeFilter P).NeBot)
    {D : TopoTree} {L : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ T : TopoTree, N ≤ T.leafCount → P T → density D T ≤ L + ε) :
    inducibilityClass P D ≤ L := by
  unfold inducibilityClass
  rw [Filter.limsup_eq]
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  apply csInf_le (density_set_bddBelow hP D)
  rw [Set.mem_ofPred_eq, eventually_treeFilter]
  exact h ε hε

theorem inducibilityClass_mono {P Q : TopoTree → Prop} (hP : (treeFilter P).NeBot)
    (hPQ : ∀ T : TopoTree, P T → Q T) (D : TopoTree) :
    inducibilityClass P D ≤ inducibilityClass Q D := by
  unfold inducibilityClass
  rw [Filter.limsup_eq, Filter.limsup_eq]
  apply csInf_le_csInf (density_set_bddBelow hP D) (density_set_nonempty Q D)
  intro a ha
  rw [Set.mem_ofPred_eq, eventually_treeFilter] at ha ⊢
  rcases ha with ⟨N, hN⟩
  exact ⟨N, fun T hTN hPT => hN T hTN (hPQ T hPT)⟩

theorem le_inducibilityClass_of_seq {P : TopoTree → Prop} {D : TopoTree} {L : ℝ}
    (seq : ℕ → TopoTree)
    (hP : ∀ h : ℕ, P (seq h))
    (hleaf : ∀ N : ℕ, ∃ h0 : ℕ, ∀ h : ℕ, h0 ≤ h → N ≤ (seq h).leafCount)
    (hdens : ∀ ε : ℝ, 0 < ε → ∃ h0 : ℕ, ∀ h : ℕ, h0 ≤ h → L - ε ≤ density D (seq h)) :
    L ≤ inducibilityClass P D := by
  unfold inducibilityClass
  rw [Filter.limsup_eq]
  apply le_csInf (density_set_nonempty P D)
  intro a ha
  rw [Set.mem_ofPred_eq, eventually_treeFilter] at ha
  rcases ha with ⟨N, hN⟩
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  obtain ⟨h1, hh1⟩ := hleaf N
  obtain ⟨h2, hh2⟩ := hdens ε hε
  set h := max h1 h2
  have h1' : N ≤ (seq h).leafCount := hh1 h (le_max_left h1 h2)
  have h2' : L - ε ≤ density D (seq h) := hh2 h (le_max_right h1 h2)
  have h3' : density D (seq h) ≤ a := hN (seq h) h1' (hP h)
  linarith

theorem inducibilityClass_eq_zero_of_eq_zero {P : TopoTree → Prop} (hP : (treeFilter P).NeBot)
    {D : TopoTree} (h0 : ∀ T : TopoTree, P T → density D T = 0) :
    inducibilityClass P D = 0 := by
  apply le_antisymm
  · unfold inducibilityClass
    rw [Filter.limsup_eq]
    apply csInf_le (density_set_bddBelow hP D)
    rw [Set.mem_ofPred_eq, eventually_treeFilter]
    exact ⟨0, fun T _ hPT => by rw [h0 T hPT]⟩
  · unfold inducibilityClass
    rw [Filter.limsup_eq]
    apply le_csInf (density_set_nonempty P D)
    intro a ha
    rw [Set.mem_ofPred_eq, eventually_treeFilter] at ha
    rcases ha with ⟨N, hN⟩
    obtain ⟨T, hTN, hPT⟩ := (treeFilter_neBot_iff.mp hP) N
    exact le_trans (density_nonneg D T) (hN T hTN hPT)

/-! ### Non-triviality (`NeBot`) of the tree filters -/

theorem treeFilter_isStrictlyDAry_neBot {d : ℕ} (hd : 2 ≤ d) :
    (treeFilter (TopoTree.IsStrictlyDAry d)).NeBot := by
  rw [treeFilter_neBot_iff]
  intro N
  by_cases hd2 : d = 2
  · subst hd2
    refine ⟨completeBinary N, ?_, completeBinary_isStrictlyDAry N⟩
    rw [completeBinary_leafCount]
    exact le_of_lt (Nat.lt_two_pow_self (n := N))
  · have hd3 : 3 ≤ d := by omega
    refine ⟨augTree d hd3 N, ?_, augTree_isStrictlyDAry d hd3 N⟩
    have h1 : N < 2 ^ N := Nat.lt_two_pow_self (n := N)
    have h2 : 2 ^ N ≤ 3 ^ N := Nat.pow_le_pow_left (by omega) N
    have h3 : 3 ^ N ≤ (augTree d hd3 N).leafCount := augTree_leafCount_ge d hd3 N
    omega

theorem treeFilter_isDAry_neBot {d : ℕ} (hd : 2 ≤ d) :
    (treeFilter (TopoTree.IsDAry d)).NeBot := by
  rw [treeFilter_neBot_iff]
  intro N
  obtain ⟨T, hTN, hstrict⟩ := (treeFilter_neBot_iff.mp (treeFilter_isStrictlyDAry_neBot hd)) N
  exact ⟨T, hTN, hstrict.isDAry⟩

theorem treeFilter_topo_neBot : (treeFilter (fun _ => True)).NeBot := by
  rw [treeFilter_neBot_iff]
  intro N
  obtain ⟨T, hTN, _⟩ := (treeFilter_neBot_iff.mp (treeFilter_isStrictlyDAry_neBot (d := 3) (by omega))) N
  exact ⟨T, hTN, trivial⟩

/-! ### Main Inducibility Theorems and Corollaries -/

/-- Upper bound `J(E_6^3) <= 15/121`. -/
theorem topoInducibility_E63_le : topoInducibility .E63 ≤ 15 / 121 := by
  apply inducibilityClass_le treeFilter_topo_neBot
  intro ε hε
  obtain ⟨N, hN⟩ := density_E63_le_asymptotic hε
  exact ⟨N, fun T hTN _ => hN T hTN⟩

/-- Matching strictly `d`-ary lower bound `i_d(E_6^3) >= 15/121` for every `d >= 3`. -/
theorem strictInducibility_E63_ge {d : ℕ} (hd : 3 ≤ d) :
    15 / 121 ≤ strictInducibility d .E63 := by
  apply le_inducibilityClass_of_seq (augTree d hd)
  · exact augTree_isStrictlyDAry d hd
  · intro N
    refine ⟨N, fun h hh => ?_⟩
    have h1 : N < 2 ^ N := Nat.lt_two_pow_self (n := N)
    have h2 : 2 ^ N ≤ 3 ^ N := Nat.pow_le_pow_left (by omega) N
    have h3 : 3 ^ N ≤ 3 ^ h := Nat.pow_le_pow_right (by omega) hh
    have h4 : 3 ^ h ≤ (augTree d hd h).leafCount := augTree_leafCount_ge d hd h
    omega
  · intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (1440 / ε)
    refine ⟨max 2 M, fun h hh => ?_⟩
    have hh2 : 2 ≤ h := le_trans (le_max_left 2 M) hh
    have hhM : M ≤ h := le_trans (le_max_right 2 M) hh
    have h3h_ge_h : (h : ℝ) ≤ (3 : ℝ) ^ h := by
      have hnat : h ≤ 3 ^ h := by
        have := Nat.lt_two_pow_self (n := h)
        have h23 : 2 ^ h ≤ 3 ^ h := Nat.pow_le_pow_left (by omega) h
        omega
      exact_mod_cast hnat
    have h3h_pos : (0 : ℝ) < (3 : ℝ) ^ h := by positivity
    have hM_le : (M : ℝ) ≤ (3 : ℝ) ^ h := by
      have : (M : ℝ) ≤ (h : ℝ) := by exact_mod_cast hhM
      linarith
    have hdiv_le : 1440 / (3 : ℝ) ^ h ≤ ε := by
      rw [div_le_iff₀ h3h_pos]
      have hgt : 1440 / ε < (3 : ℝ) ^ h := lt_of_lt_of_le hM hM_le
      have := (div_lt_iff₀ hε).mp hgt
      linarith
    have hlow := augTree_density_lower d hd hh2
    linarith

/-- **Theorem 1(c)**: For every integer `d >= 3`, the strictly `d`-ary, `d`-ary, and
unrestricted topological inducibilities of `E_6^3` all equal `15/121`. -/
theorem inducibility_E63_exact {d : ℕ} (hd : 3 ≤ d) :
    strictInducibility d .E63 = 15 / 121 ∧
    dAryInducibility d .E63 = 15 / 121 ∧
    topoInducibility .E63 = 15 / 121 := by
  have h1 : 15 / 121 ≤ strictInducibility d .E63 := strictInducibility_E63_ge hd
  have h2 : strictInducibility d .E63 ≤ dAryInducibility d .E63 :=
    inducibilityClass_mono (treeFilter_isStrictlyDAry_neBot (by omega))
      (fun _ h => h.isDAry) .E63
  have h3 : dAryInducibility d .E63 ≤ topoInducibility .E63 :=
    inducibilityClass_mono (treeFilter_isDAry_neBot (by omega)) (fun _ _ => trivial) .E63
  have h4 : topoInducibility .E63 ≤ 15 / 121 := topoInducibility_E63_le
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Unified Theorem 1**: combines parts (a), (b), and (c) into a single headline statement. -/
theorem theorem_1_main :
    (∀ T : TopoTree,
      (copyCount .E63 T : ℝ) ≤ ((T.leafCount : ℝ) ^ 6 - (T.leafCount : ℝ)) / 5808 ∧
      (2 ≤ T.leafCount →
        (copyCount .E63 T : ℝ) < ((T.leafCount : ℝ) ^ 6 - (T.leafCount : ℝ)) / 5808)) ∧
    ((∀ h : ℕ,
      let n : ℝ := (3 : ℝ) ^ h
      (copyCount .E63 (completeTernary h) : ℝ) =
        (n ^ 6 - n) / 5808 - (n ^ 5 - n) / 640 + (n ^ 4 - n) / 208 - (n ^ 3 - n) / 192) ∧
      ((fun h : ℕ => density .E63 (completeTernary h) -
        (15 / 121 + (711 / 968) * (3 : ℝ) ^ (-(h : ℤ))))
        =O[Filter.atTop] (fun h : ℕ => (3 : ℝ) ^ (-(2 * (h : ℤ))))) ∧
      Filter.Tendsto (fun h : ℕ => density .E63 (completeTernary h))
        Filter.atTop (nhds (15 / 121))) ∧
    (∀ d : ℕ, 3 ≤ d →
      strictInducibility d .E63 = 15 / 121 ∧
      dAryInducibility d .E63 = 15 / 121 ∧
      topoInducibility .E63 = 15 / 121) :=
  ⟨fun T => ⟨univ_copyCount_bound T, univ_copyCount_bound_strict⟩,
   ⟨completeTernary_copyCount_exact, completeTernary_density_asymp, completeTernary_density_tendsto⟩,
   fun _ hd => inducibility_E63_exact hd⟩

/-- **Corollary 1 (Disproof of Conjecture 1 of Czabarka et al., 2020)**:
For every fixed `d >= 3`, there exists a non-binary `d`-ary tree (namely `E_6^3`)
satisfying `i_k(D) = i_d(D)` for all `k >= d`. -/
theorem disproof_CDSW20_conj1 {d : ℕ} (hd : 3 ≤ d) :
    ¬ (∀ D : TopoTree, D.IsDAry d →
        (∀ k, d ≤ k → strictInducibility k D = strictInducibility d D) →
        D.IsBinary) := by
  intro hconj
  have hbin : TopoTree.E63.IsBinary := by
    apply hconj .E63 (E63_isDAry hd)
    intro k hk
    rw [(inducibility_E63_exact (le_trans hd hk)).1, (inducibility_E63_exact hd).1]
  exact E63_not_isBinary hbin

/-- **Corollary 2 (Affirmative resolution of Question 2 of Dossou-Olory and Wagner, 2019)**:
There exists a rooted topological tree `S` that is neither a star nor binary whose
unrestricted topological inducibility `J(S)` is explicitly determined (`15/121`). -/
theorem affirmative_DW19_question2 :
    ∃ S : TopoTree, ¬ S.IsStar ∧ ¬ S.IsBinary ∧ topoInducibility S = 15 / 121 :=
  ⟨.E63, E63_not_isStar, E63_not_isBinary, (inducibility_E63_exact (d := 3) (by omega)).2.2⟩

/-- Sharpness of `d >= 3`: binary (strictly 2-ary) inducibility of `E_6^3` is `0`. -/
theorem strictInducibility_two_E63 : strictInducibility 2 .E63 = 0 := by
  apply inducibilityClass_eq_zero_of_eq_zero (treeFilter_isStrictlyDAry_neBot (by omega))
  intro T hT
  unfold density
  rw [copyCount_E63_of_isBinary hT.isDAry]
  simp

/-- Binary (2-ary) inducibility of `E_6^3` is `0`. -/
theorem dAryInducibility_two_E63 : dAryInducibility 2 .E63 = 0 := by
  apply inducibilityClass_eq_zero_of_eq_zero (treeFilter_isDAry_neBot (by omega))
  intro T hT
  unfold density
  rw [copyCount_E63_of_isBinary hT]
  simp

end CzabarkaDaryTree
