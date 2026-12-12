module

public import UnionClosed040111.Returns
public import UnionClosed040111.Gain

@[expose] public section

namespace UnionClosed040111
open Finset Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000

theorem Choice.gain {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {e : ι ≃ Fin n} {X : Dist (Word ι)} (C : Choice e X) : labelledGain X :=
  gain_from_sites X C.mu C.input_marginal C.W C.words C.shared_law
    (fun i => siteEntropy (phase e X i).snd (phase e X i).condFst)
    (fun i => avg ((phase e X i).snd.prod (phase e X i).snd) (fun t => entropy (C.Y i t)))
    (fun i => Conditioned (C.Z i) id) (fun _ => entropy labels)
    (fun i => ∑ j : Fin 4, Conditioned (C.Z i) (omitBit observe j))
    (forecasts_entropy e X) C.single_entropy C.double_entropy C.label_entropy
    C.return_entropy C.local_gain

theorem labelled_fin (n : ℕ) : LabelledInequality (Fin n) := by
  intro X hm
  obtain ⟨C⟩ := choices (Equiv.refl _) X hm
  exact C.gain

end
end UnionClosed040111
