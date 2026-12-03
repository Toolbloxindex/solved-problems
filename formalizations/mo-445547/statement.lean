import Mathlib

/-!
# Local sections in general position

Source: https://mathoverflow.net/questions/445547 (Gael Meigniez, 2023-04-26; CC BY-SA).
Credit: @Toolbloxindex

Consider a real vector bundle of any rank over a compact manifold of any dimension. Does there exist an open cover of $M$ by the interiors of compact disks $D_i\subset M$, and over each disk a continuous section $s_i$, such that whenever $x\in D_0\cap D_1\cap\dots\cap D_p$ with $p\le n$, in the fibre over $x$, the $p$-simplex $(s_0(x),\dots,s_p(x))$ is nondegenerate? (I also want the radii of the disks to be arbitrarily small.)

Conventions: The dimension and rank are natural numbers, including zero. The base is a compact
manifold without boundary, modelled by a Mathlib charted space over real Euclidean space and
carrying a compatible metric. The bundle is a Mathlib real vector bundle with Euclidean model
fibre of the given rank. A compact disk is an embedded copy of the closed Euclidean unit ball
of the base dimension, and its interior is taken in the base. For every positive real bound,
each disk is contained in an ambient open ball of that radius. A section on a closed disk
assigns a value in the fibre at each point and is continuous as a map into the total space.
For each natural number p at most the rank, the p + 1 indices are pairwise distinct and the
p + 1 values at any common point of the closed disks are affinely independent over the reals.

Not stated here: The introductory remark about the rank-one case.
-/

namespace OMA.S_mo_445547

universe u v

/-- An embedded closed disk of dimension `d`, with its subspace topology. -/
def IsCompactDisk {M : Type u} [TopologicalSpace M] (d : ℕ) (D : Set M) : Prop :=
  Nonempty (↥D ≃ₜ ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))

theorem main :
    ∀ (d n : ℕ) (M : Type u) [MetricSpace M] [CompactSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
      (E : M → Type v) [∀ x, TopologicalSpace (E x)]
      [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
      [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
      [FiberBundle (EuclideanSpace ℝ (Fin n)) E]
      [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E],
    ∀ ε : ℝ, (0 < ε →
      ∃ (ι : Type u) (D : ι → Set M) (s : ∀ i, ∀ x : D i, E x.1),
        (∀ i, IsCompactDisk d (D i)) ∧
        (∀ i, ∃ c : M, D i ⊆ Metric.ball c ε) ∧
        (∀ x : M, ∃ i, x ∈ interior (D i)) ∧
        (∀ i, Continuous (fun x : D i =>
          (⟨x.1, s i x⟩ : Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E))) ∧
        (∀ p : ℕ, (p ≤ n →
          ∀ (i : Fin (p + 1) → ι), (Function.Injective i →
            ∀ (x : M) (hx : ∀ j, x ∈ D (i j)),
              AffineIndependent ℝ (fun j => show E x from s (i j) ⟨x, hx j⟩))))) := by
  sorry

end OMA.S_mo_445547
