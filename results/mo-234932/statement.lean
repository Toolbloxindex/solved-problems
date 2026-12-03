import Mathlib

/-!
# Images of unit vectors as a basic sequence

Source: https://mathoverflow.net/questions/234932 (Krzysztof, 2016-03-31; CC BY-SA).
Credit: @Toolbloxindex

Let one linear operator act continuously on the space $s$ of rapidly decreasing
sequences, its dual $s'$, and $\ell_2$, with a continuous inverse on $\ell_2$.
For the standard unit vectors $e_j$, the author asks, “Can we deduce $(Te_j)_j\subset s$ is a basic sequence in $s$?”

Conventions: The scalar field is real or complex, using Mathlib's `RCLike`.
Lean indices `j n : ℕ` represent source coordinate $j+1$ and exponent $n+1$.
The degree-zero bound is redundant for both sequence spaces. Weighted
boundedness uses Mathlib's $\ell^\infty$ submodule. The positive weights give
a nested family of submodules whose union consists of the sequences of
polynomial growth. The topology of $s$ comes from the weighted supremum
norms. The strong dual topology on $s'$ is induced by the bilinear series
pairing via Mathlib's `UniformOnFun` on von Neumann bounded subsets of $s$.
Mathlib's `lp` at exponent $2$ carries its norm topology. The continuous
linear restrictions agree along the coordinate inclusions into $s'$, with a
`ContinuousLinearEquiv` for the restriction to $\ell_2$. A basic sequence
is a Schauder basis of its closed linear span in $s$. Its initial finite
partial sums converge in the topology of $s$ using `Filter.Tendsto`.

Not stated here: nothing.
-/

namespace OMA.S_mo_234932

open scoped BigOperators

/-- Bounded scalar sequences as a submodule of all scalar sequences. -/
abbrev boundedSequences (𝕜 : Type*) [RCLike 𝕜] : Submodule 𝕜 (ℕ → 𝕜) :=
  lpSubmodule 𝕜 (fun _ : ℕ => 𝕜) ⊤

/-- Multiply coordinate j by the n-th power of its positive index. -/
def multiplyByWeight (𝕜 : Type*) [CommSemiring 𝕜] (n : ℕ) :
    (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜) :=
  LinearMap.pi fun j : ℕ => (((j + 1 : ℕ) : 𝕜) ^ n) • LinearMap.proj j

/-- Sequences that are bounded after multiplication by each polynomial weight. -/
def rapidSequences (𝕜 : Type*) [RCLike 𝕜] : Submodule 𝕜 (ℕ → 𝕜) :=
  boundedSequences 𝕜 ⊓ ⨅ n : ℕ, (boundedSequences 𝕜).comap (multiplyByWeight 𝕜 (n + 1))

/-- Sequences obtained from bounded sequences by multiplication by a polynomial weight. -/
def polynomialGrowthSequences (𝕜 : Type*) [RCLike 𝕜] : Submodule 𝕜 (ℕ → 𝕜) :=
  boundedSequences 𝕜 ⊔ ⨆ n : ℕ, (boundedSequences 𝕜).map (multiplyByWeight 𝕜 (n + 1))

/-- The space of scalar sequences with summable squared norms. -/
abbrev squareSummable (𝕜 : Type*) [RCLike 𝕜] :=
  ↥(lp (fun _ : ℕ => 𝕜) 2)

/-- The coordinate inclusion of rapidly decreasing sequences into the dual. -/
def rapidToDual (𝕜 : Type*) [RCLike 𝕜] :
    rapidSequences 𝕜 →ₗ[𝕜] polynomialGrowthSequences 𝕜 :=
  Submodule.inclusion
    ((inf_le_left : rapidSequences 𝕜 ≤ boundedSequences 𝕜).trans le_sup_left)

/-- The coordinate inclusion of square-summable sequences into the dual. -/
noncomputable def squareSummableToDual (𝕜 : Type*) [RCLike 𝕜] :
    squareSummable 𝕜 →ₗ[𝕜] polynomialGrowthSequences 𝕜 :=
  (Submodule.inclusion (le_sup_left : boundedSequences 𝕜 ≤ polynomialGrowthSequences 𝕜)).comp
    (lp.linearMapOfLE 𝕜 (fun _ : ℕ => 𝕜) le_top)

/-- The topology of simultaneous convergence in all weighted supremum norms. -/
noncomputable def rapidTopology (𝕜 : Type*) [RCLike 𝕜] : TopologicalSpace (rapidSequences 𝕜) :=
  TopologicalSpace.induced
    (fun (x : rapidSequences 𝕜) (n : ℕ) =>
      (⟨multiplyByWeight 𝕜 (n + 1) (x : ℕ → 𝕜),
        ((Submodule.mem_iInf _).mp x.property.2) n⟩ : lp (fun _ : ℕ => 𝕜) ⊤))
    inferInstance

/-- The strong dual topology under the pairing of polynomial-growth and rapid sequences. -/
noncomputable def dualTopology (𝕜 : Type*) [RCLike 𝕜] :
    TopologicalSpace (polynomialGrowthSequences 𝕜) :=
  letI : TopologicalSpace (rapidSequences 𝕜) := rapidTopology 𝕜
  let boundedSets : Set (Set (rapidSequences 𝕜)) := {B | Bornology.IsVonNBounded 𝕜 B}
  TopologicalSpace.induced
    (fun η : polynomialGrowthSequences 𝕜 =>
      UniformOnFun.ofFun boundedSets fun ξ : rapidSequences 𝕜 =>
        ∑' j : ℕ, (η : ℕ → 𝕜) j * (ξ : ℕ → 𝕜) j)
    inferInstance

/-- Every vector in the closed linear span has a unique convergent expansion in sequence order. -/
def IsBasicSequence {𝕜 : Type*} [RCLike 𝕜] (u : ℕ → rapidSequences 𝕜) : Prop :=
  letI : TopologicalSpace (rapidSequences 𝕜) := rapidTopology 𝕜
  ∀ x ∈ closure (↑(Submodule.span 𝕜 (Set.range u)) : Set (rapidSequences 𝕜)),
    ∃! c : ℕ → 𝕜,
      Filter.Tendsto (fun m : ℕ => ∑ j ∈ Finset.range m, c j • u j)
        Filter.atTop (nhds x)

theorem main :
    ∀ (𝕜 : Type) [RCLike 𝕜],
    letI : TopologicalSpace (rapidSequences 𝕜) := rapidTopology 𝕜
    letI : TopologicalSpace (polynomialGrowthSequences 𝕜) := dualTopology 𝕜
    ∀ (T : polynomialGrowthSequences 𝕜 →ₗ[𝕜] polynomialGrowthSequences 𝕜),
      ((∃ Ts : rapidSequences 𝕜 →L[𝕜] rapidSequences 𝕜,
          ∀ x, rapidToDual 𝕜 (Ts x) = T (rapidToDual 𝕜 x)) →
        (Continuous T →
          ((∃ T₂ : squareSummable 𝕜 ≃L[𝕜] squareSummable 𝕜,
              ∀ x, squareSummableToDual 𝕜 (T₂ x) = T (squareSummableToDual 𝕜 x)) →
            ∃ u : ℕ → rapidSequences 𝕜,
              (∀ j, rapidToDual 𝕜 (u j) =
                T (squareSummableToDual 𝕜 (lp.single 2 j 1))) ∧ IsBasicSequence u))) := by
  sorry

end OMA.S_mo_234932
