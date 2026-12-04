import OMAStatements.S_mo_236501

open OMA.S_mo_236501

namespace OMA

def mo236501Next (i : Index) : Index := i + 1

lemma mo236501ReflectionMem : ∀ i, reflection i ∈ refls := by decide

lemma mo236501ReflectionInj : ∀ i j, reflection i = reflection j → i = j := by decide

lemma mo236501Conjugate : ∀ i, conjugate (reflection i) = reflection (mo236501Next i) := by
  decide

lemma mo236501NextCube : ∀ i, mo236501Next (mo236501Next (mo236501Next i)) = i := by
  decide

lemma mo236501NextNe : ∀ i, i ≠ mo236501Next i := by decide

lemma mo236501Neighbors : ∀ i j, i ≠ j → mo236501Next i = j ∨ mo236501Next j = i := by
  decide

lemma mo236501IntrinsicEq (R : W → W → Prop) (hR : Intrinsic R) : onIndices R = Eq := by
  obtain ⟨hrefl, htrans, hanti, hinv⟩ := hR
  have rotate {i j : Index} (h : onIndices R i j) :
      onIndices R (mo236501Next i) (mo236501Next j) := by
    have hc := hinv _ (mo236501ReflectionMem i) _ (mo236501ReflectionMem j) h
    simpa only [mo236501Conjugate, onIndices] using hc
  have trans {i j k : Index} (hij : onIndices R i j) (hjk : onIndices R j k) :
      onIndices R i k :=
    htrans _ (mo236501ReflectionMem i) _ (mo236501ReflectionMem j)
      _ (mo236501ReflectionMem k) hij hjk
  have anti {i j : Index} (hij : onIndices R i j) (hji : onIndices R j i) : i = j :=
    mo236501ReflectionInj i j
      (hanti _ (mo236501ReflectionMem i) _ (mo236501ReflectionMem j) hij hji)
  funext i j
  apply propext
  constructor
  · intro hij
    by_contra hne
    obtain h | h := mo236501Neighbors i j hne
    · subst j
      have h₁ := rotate hij
      have h₂ := rotate h₁
      rw [mo236501NextCube] at h₂
      exact mo236501NextNe i (anti hij (trans h₁ h₂))
    · subst i
      have h₁ := rotate hij
      have h₂ := rotate h₁
      rw [mo236501NextCube] at h₂
      exact mo236501NextNe j (anti (trans h₂ h₁) hij)
  · rintro rfl
    exact hrefl _ (mo236501ReflectionMem i)

lemma mo236501IdealCount (R : Index → Index → Prop) [d : DecidableRel R] :
    idealCount R = (ideals R).card := by
  unfold idealCount
  exact congrArg (fun d' : DecidableRel R => (@ideals R d').card) (Subsingleton.elim _ _)

lemma mo236501EqIdealCount : idealCount (Eq : Index → Index → Prop) = 8 := by
  rw [mo236501IdealCount]
  decide

lemma mo236501RootIdealCount : idealCount rootLE = 5 := by
  rw [mo236501IdealCount]
  decide

end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_236501.main := by
  refine ⟨?_, ?_, mo236501RootIdealCount, ?_, ?_⟩
  · decide
  · intro R hR
    rw [mo236501IntrinsicEq R hR]
    exact mo236501EqIdealCount
  · decide
  · intro h
    have h₀₂ : labeled (reflection 0) (reflection 2) := by decide
    have hconj : ¬ labeled (conjugate (reflection 0)) (conjugate (reflection 2)) := by decide
    exact hconj (h.2.2.2 _ (mo236501ReflectionMem 0) _ (mo236501ReflectionMem 2) h₀₂)
