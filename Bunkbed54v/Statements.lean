module

public import Bunkbed54v.Counts
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

namespace Bunkbed

variable {n : ℕ}

theorem three_posts (n : ℕ) : Nat.card {v : V n // Post v} = 3 := by
  let f : Hub → {v : V n // Post v} := fun h => ⟨.inr h,h,rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b e
      exact Sum.inr.inj (congrArg Subtype.val e)
    · rintro ⟨v,h,rfl⟩
      exact ⟨h,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf),Nat.card_eq_fintype_card,Fintype.card_fin]

theorem fixed_posts (G : Board n) (ω : Sample G) (v : V n) :
    (percolated G ω).Adj (v,true) (v,false) ↔ Post v := by
  change OpenAdj G ω _ _ ↔ _
  simp [OpenAdj,Stack,Vertical,Layer]

theorem horizontal (G : Board n) (ω : Sample G) (x y : V n) (b : Bool) :
    (percolated G ω).Adj (x,b) (y,b) ↔ Selected G.edges (if b then ω.1 else ω.2) x y := by
  change OpenAdj G ω _ _ ↔ _
  cases b <;> simp [OpenAdj,Stack,Vertical,Layer]

theorem selected_iff (G : Board n) (f : Coins G.edges) (i : Fin G.edges.length) :
    Selected G.edges f (G.edges.get i).1 (G.edges.get i).2 ↔ f i = true := by
  constructor
  · rintro ⟨j,h,e⟩
    have hij := (edge_bijection G).1 (a₁ := i) (a₂ := j) (Subtype.ext (Sym2.eq_iff.mpr e))
    exact hij.symm ▸ h
  · exact fun h => ⟨i,h,.inl ⟨rfl,rfl⟩⟩

theorem hConnected : (base H54).Connected := by
  have mem (x y : V 50) (he : H54.edges.any (fun e => decide (e = (x,y))) = true) :
      (base H54).Adj x y := by
    obtain ⟨e,h,p⟩ := List.any_eq_true.mp he
    obtain ⟨i,hg⟩ := List.mem_iff_get.mp h
    exact ⟨i,by rw [hg, of_decide_eq_true p]; exact .inl ⟨rfl,rfl⟩⟩
  have path (i : ℕ) (hi : i ≤ 50) : (base H54).Reachable (pt 50 0) (pt 50 i) := by
    induction i with
    | zero => exact .rfl
    | succ i ih =>
      have h : (List.range 50).all (fun k => H54.edges.any (fun e =>
          decide (e = (pt 50 k,pt 50 (k+1))))) = true := by decide +kernel
      exact (ih (by omega)).trans (mem _ _ (List.all_eq_true.mp h i (List.mem_range.mpr hi))).reachable
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨pt 50 0,?_⟩
  rintro (i|h)
  · have eq : pt 50 i.val = .inl i := congrArg Sum.inl (Fin.ext (Nat.mod_eq_of_lt i.isLt))
    rw [← eq]
    exact path _ (by omega)
  · have hh : h = A ∨ h = B ∨ h = C := by decide +revert
    rcases hh with rfl|rfl|rfl
    · exact (mem _ _ (by decide +kernel)).reachable
    · exact (path 16 (by decide)).trans (mem _ _ (by decide +kernel)).reachable
    · exact (mem _ _ (by decide +kernel)).reachable

theorem probability_gap (G : Board n) :
    probability G true - probability G false =
      (((countSame G : ℤ) - countCross G : ℤ) : ℚ) / Fintype.card (Sample G) := by
  rw [probability,probability,← sub_div,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  rfl

theorem hProbabilityGap : probability H54 true - probability H54 false =
    -44048346544912417043202761606423595644343 / 2^260 := by
  rw [probability_gap,hGap,hSize.2.2,Nat.cast_pow]
  simp

theorem pProbabilityGap : probability P57 true - probability P57 false =
    -188535583004119652535772314039030761360823 / 2^262 := by
  rw [probability_gap,pGap,pSize.2.2,Nat.cast_pow]
  simp

end Bunkbed
