import OMAStatements.S_mo_408944

open Finset
open scoped BigOperators

lemma mo408944_connected_singleton {V : Type} (G : SimpleGraph V) (v : V) :
    (G.induce ({v} : Set V)).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨v, Set.mem_singleton v⟩, fun w => ?_⟩
  have hw : w = ⟨v, Set.mem_singleton v⟩ :=
    Subtype.ext (Set.mem_singleton_iff.mp w.property)
  rw [hw]

lemma mo408944_out_degree_le_boundary {V E : Type} [Fintype E] [DecidableEq V]
    (G : SimpleGraph V) (src dst : E → V)
    (hadj : ∀ e, G.Adj (src e) (dst e)) (v : V) :
    (univ.filter (fun e => src e = v)).card ≤
      Nat.card {e : E // src e ∈ ({v} : Set V) ∧ dst e ∉ ({v} : Set V)} := by
  classical
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  let f (e : ↥(univ.filter (fun e => src e = v))) :
      {e : E // src e ∈ ({v} : Set V) ∧ dst e ∉ ({v} : Set V)} := by
    have hs : src e.val = v := (mem_filter.mp e.property).2
    refine ⟨e.val, Set.mem_singleton_iff.mpr hs, ?_⟩
    intro hd
    exact (hadj e.val).ne (hs.trans (Set.mem_singleton_iff.mp hd).symm)
  apply Nat.card_le_card_of_injective f
  intro a b h
  apply Subtype.ext
  change (f a).val = (f b).val
  exact congrArg Subtype.val h

theorem OMA.solution : type_of% @OMA.S_mo_408944.main := by
  intro V E _ _ _ G _ src dst hconn hadj _ hbalance
  let H : Finset V := univ.filter (fun v => 3 ≤ G.degree v)
  let out (v : V) := (univ.filter (fun e => src e = v)).card
  let into (v : V) := (univ.filter (fun e => dst e = v)).card
  change ∃ S : Set V, (G.induce S).Connected ∧
    (∑ v ∈ H, (out v + into v)) ≤
      2 * H.card * Nat.card {e : E // src e ∈ S ∧ dst e ∉ S}
  by_cases hH : H.Nonempty
  · obtain ⟨v, _, hmax⟩ := Finset.exists_max_image H out hH
    refine ⟨{v}, mo408944_connected_singleton G v, ?_⟩
    calc
      (∑ w ∈ H, (out w + into w)) ≤ ∑ _w ∈ H, (out v + out v) := by
        apply Finset.sum_le_sum
        intro w hw
        have hbal : out w = into w := hbalance w
        rw [← hbal]
        exact Nat.add_le_add (hmax w hw) (hmax w hw)
      _ = 2 * H.card * out v := by
        rw [Finset.sum_const]
        change H.card * (out v + out v) = 2 * H.card * out v
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ (mo408944_out_degree_le_boundary G src dst hadj v)
  · obtain ⟨v⟩ := hconn.nonempty
    refine ⟨{v}, mo408944_connected_singleton G v, ?_⟩
    simp [Finset.not_nonempty_iff_eq_empty.mp hH]
