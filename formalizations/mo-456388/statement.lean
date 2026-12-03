import Mathlib

/-!
# On the Dunford-Pettis property and multiplier algebras

Source: https://mathoverflow.net/questions/456388 (Alexander Dobrick, 2023-10-13; CC BY-SA).
Credit: @Toolbloxindex

Let $\mathcal A$ be a $C^\ast$-algebra whose dual has the Dunford-Pettis property.
Is it possible to show from that if $(y_n)_n$ and $(x_n)_n$ are sequences in $\mathcal A^\ast$ and $M(\mathcal A)$ converging to $0$ with respect to $\sigma(\mathcal A^\ast, \mathcal A^{\ast \ast})$ and $\sigma(M(\mathcal A), \mathcal A^\ast)$, respectively, then $\langle x_n, y_n \rangle \to 0$ as $n \to \infty$?

Conventions: Algebras are over $\mathbb C$ with optional units, as in Mathlib's
`NonUnitalCStarAlgebra`. Duals are continuous complex-linear duals (`StrongDual`), and the pairing
is evaluation of a bidual element on a dual element. Sequences are indexed by `ℕ` and convergence
is along `Filter.atTop`. The Dunford-Pettis property uses the weakly null sequence characterization,
with `WeakSpace` on both the space and its continuous dual. The multiplier algebra is a subtype of
the bidual. For $a\in\mathcal A$, the products $ax$ and $xa$ are evaluated on a functional by
precomposing it with left and right multiplication by $a$, respectively, then applying $x$. Each
product must be evaluation at an element of $\mathcal A$. The topology on the multiplier subtype is
the restriction of `WeakDual` on the bidual with predual $\mathcal A^\ast$. Scalars carry their usual
topology.

Not stated here: The bidual's von Neumann algebra structure, the commutative identifications via
$C_0(L)$, $\mathcal M(L)$ and $C_b(L)$, the Banach lattice argument, and the comment's
finite type I characterization and $c_0$-sum example.
-/

namespace OMA.S_mo_456388

open Filter Topology

universe u

/-- The sequential characterization of the Dunford-Pettis property: paired weakly null
sequences in a space and its continuous dual have scalar evaluations tending to zero. -/
def HasDunfordPettisProperty (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] : Prop :=
  ∀ (y : ℕ → E) (x : ℕ → StrongDual ℂ E),
    (Tendsto (fun n => (show WeakSpace ℂ E from y n)) atTop (𝓝 0)) →
    (Tendsto (fun n => (show WeakSpace ℂ (StrongDual ℂ E) from x n)) atTop (𝓝 0)) →
    Tendsto (fun n => x n (y n)) atTop (𝓝 0)

/-- The bidual elements for which left and right multiplication by every element of the
original algebra land in its canonical image in the bidual. -/
def multiplierAlgebra (A : Type u) [NonUnitalCStarAlgebra A] : Set (StrongDual ℂ (StrongDual ℂ A)) :=
  {x | ∀ a : A,
    (∃ b : A, ∀ f : StrongDual ℂ A, x (f.comp (ContinuousLinearMap.mul ℂ A a)) = f b) ∧
    (∃ c : A, ∀ f : StrongDual ℂ A, x (f.comp ((ContinuousLinearMap.mul ℂ A).flip a)) = f c)}

theorem main :
    ∀ (A : Type u) [NonUnitalCStarAlgebra A],
      (HasDunfordPettisProperty (StrongDual ℂ A)) →
      ∀ (y : ℕ → StrongDual ℂ A) (x : ℕ → multiplierAlgebra A),
        (Tendsto (fun n => (show WeakSpace ℂ (StrongDual ℂ A) from y n)) atTop (𝓝 0)) →
        (Tendsto (fun n => (show WeakDual ℂ (StrongDual ℂ A) from (x n).val)) atTop (𝓝 0)) →
        Tendsto (fun n => (x n).val (y n)) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_456388
