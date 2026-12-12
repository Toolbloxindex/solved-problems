module

public import UnionClosed040111.Coupling

@[expose] public section

namespace UnionClosed040111
open Finset Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

lemma conditioned_map {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (X : Dist α) (f : α → β) (g : α → γ) (h : β → δ) :
    Conditioned (X.map (fun x => (f x,g x))) h =
      conditional X (fun x => h (f x)) g := by
  rw [conditioned_eq,conditional_eq,Dist.map_comp,← Dist.map_snd_eq_snd,Dist.map_comp]
  rfl

namespace Choice
variable {e : ι ≃ Fin n} {X : Dist (Word ι)} (C : Choice e X)

abbrev Full := ∀ i, C.B i

def left (v : C.Full) : C.All := fun i => leftObs (v i)
def right (v : C.Full) : C.All := fun i => rightObs (v i)
def unpack (v : C.Full) : C.Samples := ((C.left v,C.right v),C.common (C.left v))

lemma unpack_eq (z : C.Samples) (hz : 0 < C.R.p z) : C.unpack (C.fuse z) = z :=
  Prod.ext (Prod.ext rfl (funext (C.right_eq z hz))) (C.copies_eq z hz).1

lemma history_eq (i : ι) (u v : C.All)
    (h : ∀ k, (e k).val < (e i).val → u k = v k) :
    history e i (C.words u) = history e i (C.words v) := by
  apply Prod.ext <;> funext k <;> by_cases hk : (e k).val < (e i).val
  · simp [history,words,past,mask,hk,h k hk]
  · simp [history,past,mask,hk]
  · simp [history,words,past,mask,hk,h k hk]
  · simp [history,past,mask,hk]

lemma prefix_eq (i : ι) (d : C.Full) (z : C.Samples) (hz : 0 < C.R.p z) :
    C.V i (C.unpack (cut e d (e i).val (C.fuse z))) = C.V i z := by
  apply Prod.ext
  · apply C.history_eq
    intro k hk
    simp only [unpack,left,cut,hk,↓reduceIte]
    rfl
  · apply C.history_eq
    intro k hk
    simp only [unpack,right,cut,hk,↓reduceIte]
    exact C.right_eq z hz k

/-- Discard private prefix information only after applying the chain rule. -/
theorem double_entropy : entropy C.R ≤ ∑ i, Conditioned (C.Z i) id := by
  obtain ⟨z⟩ := C.R.nonempty
  rw [← entropy_map_eq C.R C.fuse C.unpack C.unpack_eq,
    cut_chain (A := C.B) C.R e (C.fuse z) C.fuse]
  apply sum_le_sum
  intro i _
  rw [Z,conditioned_map C.R (fun p => C.fuse p i) (C.V i)]
  exact conditional_le (fun v => C.V i (C.unpack v)) (C.prefix_eq i (C.fuse z))

end Choice
end
end UnionClosed040111
