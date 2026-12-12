module

public import UnionClosed040111.Assembly

@[expose] public section

namespace UnionClosed040111.Choice
open Finset Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
variable {e : ι ≃ Fin n} {X : Dist (Word ι)} (C : Choice e X)

abbrev Samples := (C.All × C.All) × Pair ι

lemma common_eq (p : C.All × Pair ι) (hp : 0 < C.W.p p) : C.common p.1 = p.2 := by
  obtain ⟨u,_,rfl⟩ := map_preimage_pos C.M (fun u => (u,C.common u)) p hp
  rfl

lemma copies_eq (z : C.Samples) (hz : 0 < C.R.p z) :
    C.common z.1.1 = z.2 ∧ C.common z.1.2 = z.2 := by
  have h1 := map_pos_at C.W.condIndepCopy (fun p => (p.1.1,p.2)) z hz
  have h2 := map_pos_at C.W.condIndepCopy (fun p => (p.1.2,p.2)) z hz
  rw [Dist.condIndepCopy_map_fst] at h1
  rw [Dist.condIndepCopy_map_snd] at h2
  exact ⟨C.common_eq _ h1,C.common_eq _ h2⟩

/-- Two private records with a single common label and a single union bit. -/
def fuse (z : C.Samples) (i : ι) : C.B i :=
  ((((z.1.1 i).1.1,(z.1.2 i).1.1),(z.1.1 i).1.2),(z.1.1 i).2)

lemma right_eq (z : C.Samples) (hz : 0 < C.R.p z) (i : ι) :
    rightObs (C.fuse z i) = z.1.2 i := by
  obtain ⟨h1,h2⟩ := C.copies_eq z hz
  have he := h1.trans h2.symm
  refine Prod.ext (Prod.ext rfl (congrFun (congrArg Prod.snd he) i)) ?_
  exact (C.presence _ i).symm.trans ((congrFun (congrArg Prod.fst he) i).trans (C.presence _ i))

def V (i : ι) (z : C.Samples) : Pair ι × Pair ι :=
  (history e i (C.words z.1.1),history e i (C.words z.1.2))

def Z (i : ι) := C.R.map (fun z => (C.fuse z i,C.V i z))

lemma left_law (i : ι) :
    (C.Z i).map (fun p => (leftObs p.1,p.2.1)) = C.single i := by
  have hh := congrArg (fun D : Dist (C.All × Pair ι) =>
    D.map (fun p => (p.1 i,history e i (C.words p.1)))) (Dist.condIndepCopy_map_fst C.W)
  rw [Dist.map_comp,W,Dist.map_comp] at hh
  rw [Z,Dist.map_comp]
  exact hh.trans (C.single_law i)

lemma right_law (i : ι) :
    (C.Z i).map (fun p => (rightObs p.1,p.2.2)) = C.single i := by
  have hh := congrArg (fun D : Dist (C.All × Pair ι) =>
    D.map (fun p => (p.1 i,history e i (C.words p.1)))) (Dist.condIndepCopy_map_snd C.W)
  rw [Dist.map_comp,W,Dist.map_comp] at hh
  rw [Z,Dist.map_comp]
  refine Eq.trans ?_ (hh.trans (C.single_law i))
  exact Dist.map_congr_on_supp (fun z hz => Prod.ext (C.right_eq z hz i) rfl)

def nodes (i : ι) := C.W.map (fun p => ((p.1 i).1.1.2,p.2))

def indicator (i : ι) (c : Pair ι) : ℝ := if c.1 i then 1 else 0

lemma charge_law (i : ι) (b : (C.J i).carrier → (C.J i).carrier → ℝ) :
    avg (C.nodes i).condIndepCopy (fun z => indicator i z.2*b z.1.1 z.1.2) =
      avg (C.Z i) (fun z => charge b z.1) := by
  rw [nodes,← private_resample C.W (fun u => (u i).1.1.2),avg_map,Z,avg_map]
  apply avg_congr
  intro z hz
  have he := congrFun (congrArg Prod.fst (C.copies_eq z hz).1) i
  rw [C.presence] at he
  by_cases hh : (z.1.1 i).2 = true <;> simp [indicator,← he,charge,fuse,hh]

theorem local_gain (i : ι) :
    7*(1+1/10000000)*siteEntropy (phase e X i).snd (phase e X i).condFst ≤
      3*(2*avg ((phase e X i).snd.prod (phase e X i).snd) (fun t => entropy (C.Y i t)) -
        Conditioned (C.Z i) id - entropy labels) +
        ∑ j : Fin 4, Conditioned (C.Z i) (omitBit observe j) :=
  (C.ok i).2.2 (C.Z i) (C.left_law i) (C.right_law i) (Pair ι) (C.nodes i)
    (indicator i) (fun _ => by unfold indicator; split <;> norm_num) (C.charge_law i)

end
end UnionClosed040111.Choice
