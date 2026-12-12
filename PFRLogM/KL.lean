module

public import PFRLogM.Ternary

@[expose] public section

namespace PFRLogM
noncomputable section

def klCost {G : Type*} [AddCommGroup G] [Fintype G] (P Z : Dist G) : ℝ :=
  sInf { r : ℝ | ∃ T : Dist G, AbsCont Z (P.conv T) ∧ r = DKL Z (P.conv T) }

def klPenalty {G : Type*} [AddCommGroup G] [Fintype G] (P Z : Dist G) : ℝ :=
  klCost P Z + (1/2)*(H Z - H P)

theorem klCost_set {G : Type*} [AddCommGroup G] [Fintype G] (P Z : Dist G) :
    let S := {r : ℝ | ∃ T : Dist G, AbsCont Z (P.conv T) ∧ r = DKL Z (P.conv T)}
    S.Nonempty ∧ BddBelow S := by
  intro S
  obtain ⟨x,hx⟩ := P.exists_pos
  have hc : AbsCont Z (P.conv (Z.translate (-x))) := by
    intro y hy
    rw [Dist.conv_p]
    apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun t => P.p t * (Z.translate (-x)).p (y-t))
      (fun t _ => mul_nonneg (P.nonneg _) ((Z.translate (-x)).nonneg _)) (Finset.mem_univ x))
    rw [Dist.translate_p,sub_neg_eq_add,sub_add_cancel]
    exact mul_pos hx hy
  exact ⟨⟨_,_,hc,rfl⟩,0,fun r ⟨_,h,hr⟩ => hr ▸ DKL_nonneg h⟩

theorem klPenalty_self {G : Type*} [AddCommGroup G] [Fintype G] (P : Dist G) :
    klPenalty P P = 0 := by
  obtain ⟨hne,hbdd⟩ := klCost_set P P
  have he : klCost P P = 0 := by
    refine le_antisymm (csInf_le hbdd ⟨Dist.dirac 0,?_,?_⟩)
      (le_csInf hne fun r ⟨_,h,hr⟩ => hr ▸ DKL_nonneg h)
    · rw [conv_zero]; exact fun _ h => h
    · rw [conv_zero,DKL_self]
  simp [klPenalty,he]

theorem klPenalty_twoSidedAdmissible {G : Type*} [AddCommGroup G] [Fintype G]
    (P : Dist G) : TwoSidedAdmissible (klPenalty P) where
  trans_inv := fun Z g => by
    have hminus : klCost P (Z.translate g) = klCost P Z := by
      have hset : { r : ℝ | ∃ T : Dist G, AbsCont (Z.translate g) (P.conv T) ∧
            r = DKL (Z.translate g) (P.conv T) } =
          { r : ℝ | ∃ T : Dist G, AbsCont Z (P.conv T) ∧
            r = DKL Z (P.conv T) } := by
        ext r
        constructor
        · rintro ⟨T, hT, rfl⟩
          refine ⟨T.translate (-g), ?_, ?_⟩
          · intro x hx
            have h1 : 0 < (Z.translate g).p (x + g) := by simpa [Dist.translate_p] using hx
            have h2 := hT (x + g) h1
            rwa [Dist.conv_translate_right, Dist.translate_p, sub_neg_eq_add]
          · unfold DKL
            rw [Dist.conv_translate_right]
            refine (Equiv.sum_comp (Equiv.addRight g)
              (fun x => (Z.translate g).p x * Real.logb 2 ((Z.translate g).p x /
                (P.conv T).p x))).symm.trans ?_
            refine Finset.sum_congr rfl (fun x _ => ?_)
            simp [Dist.translate_p]
        · rintro ⟨T, hT, rfl⟩
          refine ⟨T.translate g, ?_, ?_⟩
          · intro x hx
            rw [Dist.translate_p] at hx
            rw [Dist.conv_translate_right, Dist.translate_p]
            exact hT (x - g) hx
          · unfold DKL
            rw [Dist.conv_translate_right]
            refine (Equiv.sum_comp (Equiv.addRight g)
              (fun x => (Z.translate g).p x * Real.logb 2 ((Z.translate g).p x /
                ((P.conv T).translate g).p x))).symm.trans ?_ |>.symm
            refine Finset.sum_congr rfl (fun x _ => ?_)
            simp [Dist.translate_p]
      unfold klCost
      rw [hset]
    unfold klPenalty
    rw [hminus, H_translate]
  cond_bound := fun {ι} _ μ => by
    -- Suffices to show 0 ≤ condPenalty (klCost) μ - klCost μ.fst ≤ I_mut μ
    have hdiff : condPenalty (klPenalty P) μ - klPenalty P μ.fst =
        (condPenalty (klCost P) μ - klCost P μ.fst) - (1 / 2) * I_mut μ := by
      unfold condPenalty klPenalty
      simp_rw [mul_add, Finset.sum_add_distrib]
      have hHsum : ∑ d : ι, μ.snd.p d * ((1 / 2) * (H (μ.condFst d) - H P)) =
          (1 / 2) * (H_cond μ - H P) := by
        unfold H_cond
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl (fun d _ => by ring)
        · rw [← Finset.sum_mul, μ.snd.sum_eq_one, one_mul]
      rw [hHsum, I_mut_eq_sub_cond]
      ring
    -- Lower bound: klCost μ.fst ≤ condPenalty (klCost) μ
    have hlo : klCost P μ.fst ≤ condPenalty (klCost P) μ := by
      refine le_of_forall_pos_le_add (fun ε hε => ?_)
      have hchoose : ∀ d : ι, ∃ T : Dist G, AbsCont (μ.condFst d) (P.conv T) ∧
          DKL (μ.condFst d) (P.conv T) < klCost P (μ.condFst d) + ε := by
        intro d
        have ⟨hne, _⟩ := klCost_set P (μ.condFst d)
        obtain ⟨r, ⟨T, hT, rfl⟩, hr⟩ := Real.lt_sInf_add_pos hne hε
        exact ⟨T, hT, hr⟩
      choose T hTac hTle using hchoose
      let Tmix : Dist G := Dist.mix μ.snd T
      have hmix_conv : P.conv Tmix =
          Dist.mix μ.snd (fun d => P.conv (T d)) :=
        Dist.conv_mix_right _ _ _
      have hfst_mix : μ.fst = Dist.mix μ.snd (fun d => μ.condFst d) := by
        ext g; exact (μ.sum_condFst_p g).symm
      have ⟨hac_mix, hkl_mix⟩ := DKL_mix_le μ.snd (fun d => μ.condFst d)
        (fun d => P.conv (T d)) (fun d _ => hTac d)
      rw [← hfst_mix, ← hmix_conv] at hac_mix hkl_mix
      have ⟨_, hbdd⟩ := klCost_set P μ.fst
      have h1 : klCost P μ.fst ≤ DKL μ.fst (P.conv Tmix) :=
        csInf_le hbdd ⟨Tmix, hac_mix, rfl⟩
      have h2 : ∑ d : ι, μ.snd.p d * DKL (μ.condFst d) (P.conv (T d)) ≤
          condPenalty (klCost P) μ + ε := by
        calc ∑ d : ι, μ.snd.p d * DKL (μ.condFst d) (P.conv (T d))
            ≤ ∑ d : ι, μ.snd.p d * (klCost P (μ.condFst d) + ε) :=
              Finset.sum_le_sum (fun d _ => mul_le_mul_of_nonneg_left (hTle d).le (μ.snd.nonneg d))
          _ = condPenalty (klCost P) μ + ε := by
              unfold condPenalty
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, μ.snd.sum_eq_one, one_mul]
      linarith
    -- Upper bound: condPenalty (klCost) μ ≤ klCost μ.fst + I_mut μ
    have hhi : condPenalty (klCost P) μ ≤ klCost P μ.fst + I_mut μ := by
      have ⟨hne, _⟩ := klCost_set P μ.fst
      have hle : condPenalty (klCost P) μ - I_mut μ ≤ klCost P μ.fst := by
        refine le_csInf hne (fun r ⟨T, hTac, hr⟩ => ?_)
        rw [hr]
        have ⟨hac_d, hident⟩ := DKL_cond_sub_eq_I_mut μ (P.conv T) hTac
        have hsum_le : condPenalty (klCost P) μ ≤
            ∑ d : ι, μ.snd.p d * DKL (μ.condFst d) (P.conv T) := by
          unfold condPenalty
          refine Finset.sum_le_sum (fun d _ => ?_)
          by_cases hd : 0 < μ.snd.p d
          · have ⟨_, hbdd_d⟩ := klCost_set P (μ.condFst d)
            exact mul_le_mul_of_nonneg_left (csInf_le hbdd_d ⟨T, hac_d d hd, rfl⟩) hd.le
          · have hd0 : μ.snd.p d = 0 := le_antisymm (not_lt.mp hd) (μ.snd.nonneg d)
            simp [hd0]
        linarith
      linarith
    rw [hdiff, abs_le]
    constructor <;> linarith

theorem klPenalty_uniform {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) (hA : A.Nonempty) (S : AddSubgroup G) :
    2 * klPenalty (Dist.uniform A hA) (Dist.uniformSubgroup S) =
      Real.logb 2 ((A.card : ℝ) * (Dist.subgroupFinset S).card / (maxCosetInter A S : ℝ)^2) := by
  unfold klPenalty
  rw [H_uniform]
  exact tauA_uniformSubgroup A hA S

theorem ternary_KL {G : Type*} [AddCommGroup G] [Fintype G]
    (ht : HasTorsion 3 G) (P : Dist G) :
    ∃ S : AddSubgroup G, 2 * klPenalty P (Dist.uniformSubgroup S) ≤ (747/50)*ruzsaDist P P ∧
      2 * klPenalty P (Dist.uniformSubgroup S) ≤ (747/50)*ruzsaDist P P.neg := by
  obtain ⟨hd,hs⟩ := ternary_upper
  obtain ⟨S,hS⟩ := hd.2 G ht (klPenalty P) (klPenalty_twoSidedAdmissible P) P
  obtain ⟨T,hT⟩ := hs.2 G ht (klPenalty P) (klPenalty_twoSidedAdmissible P) P
  rw [klPenalty_self,mul_zero,zero_add] at hS hT
  rcases le_total (klPenalty P (Dist.uniformSubgroup S)) (klPenalty P (Dist.uniformSubgroup T)) with h|h
  · exact ⟨S,hS,by linarith⟩
  · exact ⟨T,by linarith,hT⟩

end
end PFRLogM
