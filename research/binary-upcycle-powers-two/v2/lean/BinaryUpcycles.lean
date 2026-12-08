/-
Copyright (c) 2026 Tomás Correia.
Released under Apache 2.0 license.
Formalized with AI assistance (OpenAI Codex, GPT-6).
-/
import UpcycleBase
import UpcycleEuler
import Mathlib.Data.Fintype.BigOperators

namespace BinaryUpcycle

private theorem seed_at_power (r : ℕ) :
    ∃ (n : ℕ) (ι : Type) (_ : Fintype ι), n + 1 = 2 ^ (r + 3) ∧ Nonempty (Seed n ι) := by
  induction r with
  | zero => exact ⟨7, Fin 8, inferInstance, rfl, ⟨order8⟩⟩
  | succ r ih =>
    obtain ⟨n, ι, inst, hn, ⟨S⟩⟩ := ih
    refine ⟨LiftDim n, ι × Word n, inferInstance, ?_, ⟨S.double⟩⟩
    change (n + 1) + (n + 1) = _
    rw [show r.succ + 3 = (r + 3) + 1 by omega, pow_succ, ← hn]
    omega

/-- Fillmore, Goeckner, Kirsch, Martin and McGinnis, Conjecture 9.1
(DOI 10.1007/s10623-026-01841-x), proved by Correia, Theorem 1
(DOI 10.5281/zenodo.24954677).

For every integer k ≥ 2, there exists a binary universal partial cycle
of order 2^k and diamondicity one. Since k ≥ 2, the exponent ranges over
the same integers when represented as a natural number. -/
theorem fillmore_conjecture_9_1 (k : ℕ) (hk : 2 ≤ k) : ExistsUpcycle (2 ^ k) := by
  by_cases h : k = 2
  · subst k
    exact order4
  · have hs : k - 3 + 3 = k := by omega
    obtain ⟨n, ι, inst, horder, ⟨S⟩⟩ := seed_at_power (k - 3)
    rw [hs] at horder
    rw [← horder]
    exact S.seed_upcycle

/-- The window starts, each equipped with the bit at its one wildcard,
are in bijection with the binary words of length n. -/
theorem upcycle_length {n L : ℕ} {u : Fin L → Option Bool} (h : IsUpcycle n u)
    (hn : 0 < n) : L = 2 ^ (n - 1) := by
  let expand : Fin L × Bool → Word n := fun e i => (window u e.1 i).getD e.2
  have covers (e) : Covers (window u e.1) (expand e) := by
    intro i
    cases he : window u e.1 i with
    | none => exact Or.inl rfl
    | some b => right; simp [expand, he]
  have inj : Function.Injective expand := by
    rintro ⟨s, b⟩ ⟨t, c⟩ he
    obtain ⟨a, _, ha⟩ := h.2 (expand (s, b))
    have ht : Covers (window u t) (expand (s, b)) := he ▸ covers (t, c)
    have hst := (ha s (covers (s, b))).trans (ha t ht).symm
    subst t
    obtain ⟨i, hi, _⟩ := h.1 s
    exact Prod.ext rfl (by simpa [expand, hi] using congrFun he i)
  have sur : Function.Surjective expand := by
    intro w
    obtain ⟨s, hs, _⟩ := h.2 w
    obtain ⟨j, _, hj⟩ := h.1 s
    refine ⟨(s, w j), funext (fun i => ?_)⟩
    rcases hs i with hi | hi
    · have hji := hj i hi
      subst i
      simp [expand, hi]
    · simp [expand, hi]
  have hc := Fintype.card_congr (Equiv.ofBijective expand ⟨inj, sur⟩)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_pi_const] at hc
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ] at hc
  simp only [Nat.succ_sub_one]
  omega

/-- The same existence theorem with the length of the cycle specified. -/
theorem fillmore_conjecture_9_1_length (k : ℕ) (hk : 2 ≤ k) :
    ∃ u : Fin (2 ^ (2 ^ k - 1)) → Option Bool, IsUpcycle (2 ^ k) u := by
  obtain ⟨L, _, u, hu⟩ := fillmore_conjecture_9_1 k hk
  have hL := upcycle_length hu (Nat.pow_pos (by decide : 0 < 2))
  subst L
  exact ⟨u, hu⟩

#check @BinaryUpcycle.fillmore_conjecture_9_1
#check @BinaryUpcycle.fillmore_conjecture_9_1_length
#print axioms BinaryUpcycle.fillmore_conjecture_9_1
#print axioms BinaryUpcycle.fillmore_conjecture_9_1_length
#print axioms BinaryUpcycle.order4
#print axioms BinaryUpcycle.baseMatching

end BinaryUpcycle
