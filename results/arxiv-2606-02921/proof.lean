import OMAStatements.S_arxiv_2606_02921

open scoped LinearAlgebra

namespace OMA.S_arxiv_2606_02921

lemma isotropic_sup_span_singleton {V : Type*} [AddCommGroup V] [Module ℂ V]
    {B : LinearMap.BilinForm ℂ V} (hB : B.IsAlt) {S : Submodule ℂ V} {x : V}
    (hS : S ≤ B.orthogonal S) (hx : x ∈ B.orthogonal S) :
    S ⊔ ℂ ∙ x ≤ B.orthogonal (S ⊔ ℂ ∙ x) := by
  intro u hu
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro v hv
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hu
  obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hb
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hd
  have hca := LinearMap.BilinForm.mem_orthogonal_iff.mp (hS ha) c hc
  have hcx := LinearMap.BilinForm.mem_orthogonal_iff.mp hx c hc
  have hax := LinearMap.BilinForm.mem_orthogonal_iff.mp hx a ha
  have hxa := hB.isRefl a x hax
  simp [map_add, hca, hcx, hxa, hB x]

end OMA.S_arxiv_2606_02921

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_02921.main := by
  intro V _ _ _ B hAlt hNd K
  constructor
  · intro hK
    let candidates : Set (Submodule ℂ V) :=
      {S | B.orthogonal K ≤ S ∧ S ≤ B.orthogonal S}
    have hCandidates : candidates.Nonempty :=
      ⟨B.orthogonal K, le_rfl, LinearMap.BilinForm.orthogonal_le hK⟩
    obtain ⟨S, hS, hMax⟩ :=
      (wellFounded_gt (α := Submodule ℂ V)).has_min candidates hCandidates
    change B.orthogonal K ≤ S ∧ S ≤ B.orthogonal S at hS
    have hLag : B.orthogonal S ≤ S := by
      intro x hx
      by_contra hxs
      have hxSup : x ∈ S ⊔ ℂ ∙ x :=
        (le_sup_right : ℂ ∙ x ≤ S ⊔ ℂ ∙ x) (Submodule.mem_span_singleton_self x)
      have hStrict : S < S ⊔ ℂ ∙ x :=
        lt_of_le_not_ge le_sup_left (fun h => hxs (h hxSup))
      exact hMax (S ⊔ ℂ ∙ x)
        ⟨hS.1.trans le_sup_left, OMA.S_arxiv_2606_02921.isotropic_sup_span_singleton hAlt hS.2 hx⟩
        hStrict
    have hSK : B.orthogonal S ≤ B.orthogonal (B.orthogonal K) :=
      LinearMap.BilinForm.orthogonal_le hS.1
    rw [LinearMap.BilinForm.orthogonal_orthogonal hNd hAlt.isRefl K] at hSK
    exact ⟨S, hS.2.trans hSK, le_antisymm hS.2 hLag⟩
  · rintro ⟨S, hSK, hS⟩
    calc
      B.orthogonal K ≤ B.orthogonal S := LinearMap.BilinForm.orthogonal_le hSK
      _ = S := hS.symm
      _ ≤ K := hSK
