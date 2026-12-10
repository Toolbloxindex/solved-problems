# Statement Check: Chen & Zwicker (AAMAS 2024) Conjecture 1

Target: Conjecture 1 of Chen and Zwicker (AAMAS 2024, pp. 2192-2194; `arXiv:2402.05884v1`, Sec. 5, p. 20): every connected graph has a unimodal `EF1_outer` spectrum (an initial `yes` string, a single possibly empty `no` string, and an unending `yes` tail).

## Verbatim Lean 4 Declarations (`ChenZwickerEF1`, standard axioms only)

```lean
def IsConnected (G : SimpleGraph V) (S : Finset V) : Prop :=
  (G.induce (S : Set V)).Preconnected

def IsOuter [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (x : V) : Prop :=
  x ∈ S ∧ IsConnected G (S.erase x)

structure ConnectedAllocation [Fintype V] [DecidableEq V] (G : SimpleGraph V) (n : ℕ) where
  bundle : Fin n → Finset V
  connected : ∀ i, IsConnected G (bundle i)
  disjoint : Pairwise fun i j => Disjoint (bundle i) (bundle j)
  cover : Finset.univ.biUnion bundle = Finset.univ

structure MonotoneVal (G : SimpleGraph V) where
  val : Finset V → ℝ
  val_empty : val ∅ = 0
  val_nonneg : ∀ S, IsConnected G S → 0 ≤ val S
  val_mono : ∀ ⦃X Y⦄, IsConnected G X → IsConnected G Y → X ⊆ Y → val X ≤ val Y

def IsUnimodal (P : ℕ → Prop) : Prop :=
  ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧
    (∀ n, 1 ≤ n → n < a → P n) ∧
    (∀ n, a ≤ n → n < b → ¬ P n) ∧
    (∀ n, b ≤ n → P n)

theorem G8_exact_spectrum :
    YesEF1Outer G8 (AMClass G8) 1 ∧ NoPlainEF1 G8 (CAClass G8) 2 ∧
    YesEF1Outer G8 (CMClass G8) 3 ∧ NoPlainEF1 G8 (CAClass G8) 4 ∧
    YesEF1Outer G8 (AMClass G8) 5 ∧ (∀ n, 6 ≤ n → YesEF1Outer G8 (AMClass G8) n)

theorem chen_zwicker_conjecture1_false :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      G.Connected ∧
      ¬ IsUnimodal (YesEF1Outer G (CAClass G)) ∧ ¬ IsUnimodal (YesEF1Outer G (CMClass G)) ∧
      ¬ IsUnimodal (YesPlainEF1 G (CAClass G)) ∧ ¬ IsUnimodal (YesPlainEF1 G (CMClass G))
```

## Fidelity Map to Published Conjecture

- **Connectedness and empty shares:** `IsConnected` uses `Preconnected` on the induced subgraph, making `∅` vacuously connected and nonempty subsets connected in the standard sense; `ConnectedAllocation` partitions `V` with empty bundles explicitly allowed (Chen and Zwicker, Sec. 2 and Obs. 2).
- **Valuations and fairness:** `MonotoneVal` restricts nonnegativity and monotonicity strictly to connected subsets `Conn(V) → ℝ≥0`, while `MonotoneVal.ofWeights` defines additive weights on all `Finset V` so `NoPlainEF1` refutes plain `EF1` unambiguously without domain loopholes.
- **Spectrum and unimodality:** `G8_exact_spectrum`, `G8_exact_spectrum_CA`, and `G8_exact_spectrum_CM` establish `<yes, no, yes, no, YES>` on the 8-vertex, 12-edge connected graph `G_8^+`, and `chen_zwicker_conjecture1_false` refutes `IsUnimodal` under both `CA` and `CM` and both `EF1_outer` and plain `EF1`.
- **Non-vacuity controls:** `G8_control_structure`, `G8_n2_uniform_yes`, `G8_n3_w2_explicit_yes`, and `K3_unimodal_control` certify non-degeneracy of `G_8^+`, `IsConnected`, `IsOuter`, connected 2-allocations, and satisfiability of `IsUnimodal`.
