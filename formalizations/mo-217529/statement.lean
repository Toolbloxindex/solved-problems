import Mathlib

/-!
# Signs in reduced Artin–Tits words

Source: https://mathoverflow.net/questions/217529 (Thomas Gobet, 2015-09-05; CC BY-SA).
Credit: @Toolbloxindex

Let $\beta\in B(W,S)$. Assume that $\beta$ has two reduced braid words (i.e., words of minimal length with respect to the set $\bf{S}\cup\bf{S}^{-1}$) of the form $\sigma_{i_1}^{\varepsilon_1} \sigma_{i_2}^{\varepsilon_2}\cdots \sigma_{i_k}^{\varepsilon_k}$ and $\sigma_{i_1}^{\delta_1} \sigma_{i_2}^{\delta_2}\cdots \sigma_{i_k}^{\delta_k}$ respectively, where $i_j\in\{1,\dots,n\}$, $\varepsilon_{j},\delta_j\in\{\pm 1\}$. Then $\epsilon_j=\delta_j$ for all $j$.

Conventions: The finite Coxeter generating set is indexed by `Fin n` for `n : ℕ`,
with Lean index `0` corresponding to source index $1$. A Mathlib `CoxeterMatrix`
specifies the Coxeter system up to isomorphism. Its off-diagonal entry `0` denotes
infinite Coxeter order and gives no relation. The Artin–Tits group is Mathlib's
`PresentedGroup` with the alternating braid relations for finite off-diagonal
orders. Signs are Booleans with `true` for $+1$ and `false` for $-1$. A word is a
list of signed generators, multiplied in list order. It is reduced for a group
element if it represents that element and has minimum length among all signed
lists representing it. Word positions are indexed by `Fin k` for `k : ℕ`, with
Lean position `0` corresponding to source position $1$. The symbols $\epsilon_j$
and $\varepsilon_j$ refer to the same exponent.

Not stated here: The reduction to comparing the first exponents and the special case
where the projection to the Coxeter group remains reduced.
-/

namespace OMA.S_mo_217529

/-- The alternating sequence of the specified length starting with generator `i`. -/
def alternatingIndices {n : ℕ} (i j : Fin n) (length : ℕ) : List (Fin n) :=
  List.ofFn (fun position : Fin length => if position.val % 2 = 0 then i else j)

/-- Free-group relators equating the two alternating words of each finite braid relation. -/
def braidRelators {n : ℕ} (M : CoxeterMatrix (Fin n)) : Set (FreeGroup (Fin n)) :=
  {r | ∃ i j : Fin n, i ≠ j ∧ 0 < M.M i j ∧
    r = ((alternatingIndices i j (M.M i j)).map FreeGroup.of).prod *
      (((alternatingIndices j i (M.M i j)).map FreeGroup.of).prod)⁻¹}

/-- The Artin–Tits group presented by the braid relators of the Coxeter matrix. -/
abbrev ArtinTitsGroup {n : ℕ} (M : CoxeterMatrix (Fin n)) : Type :=
  PresentedGroup (braidRelators M)

/-- The product of a list of signed generators, read from left to right. -/
def wordValue {n : ℕ} (M : CoxeterMatrix (Fin n)) (word : List (Fin n × Bool)) :
    ArtinTitsGroup M :=
  (word.map (fun letter =>
    let generator : ArtinTitsGroup M := PresentedGroup.of letter.1
    if letter.2 then generator else generator⁻¹)).prod

/-- A signed word representing `β` that has minimum length among all representatives. -/
def IsReducedWord {n : ℕ} {M : CoxeterMatrix (Fin n)}
    (β : ArtinTitsGroup M) (word : List (Fin n × Bool)) : Prop :=
  wordValue M word = β ∧
    ∀ other : List (Fin n × Bool), (wordValue M other = β → word.length ≤ other.length)

theorem main :
    ∀ (n : ℕ) (M : CoxeterMatrix (Fin n)) (β : ArtinTitsGroup M)
      (k : ℕ) (indices : Fin k → Fin n) (ε δ : Fin k → Bool),
      (IsReducedWord β (List.ofFn (fun j => (indices j, ε j))) →
        (IsReducedWord β (List.ofFn (fun j => (indices j, δ j))) →
          ∀ j : Fin k, ε j = δ j)) := by
  sorry

end OMA.S_mo_217529
