# Statement Check: Constantinescu-Elkind Conj. 1 / Conj. 22

Target: Conjecture 1 of Constantinescu and Elkind (`arXiv:2010.08637v1`, Sec. 5; AAAI 2021, 5286-5293; Conjecture 22 in *Review of Economic Design* 30, 787-813, 2026): every instance of `CC-Winner-SCG` admits an optimal $k$-tiling that is laminar.

## Verbatim Lean 4 Declarations (`SCG.lean`, pure `Init`, 0 axioms)

```lean
def Box.Has (B : Box) (i j : Nat) : Prop :=
  B.top ≤ i ∧ i ≤ B.bot ∧ B.left ≤ j ∧ j ≤ B.right

def SingleCrossing {m : Nat} (B : Box) (p : Profile m) : Prop :=
  ∀ a b i j i' j' u v, B.Has i j → B.Has i' j' →
    Between i i' u → Between j j' v →
    p i j a < p i j b → p i' j' a < p i' j' b → p u v a < p u v b

def Strict {m : Nat} (B : Box) (p : Profile m) : Prop :=
  ∀ i j, B.Has i j → ∀ ⦃a b⦄, a ≠ b → p i j a < p i j b ∨ p i j b < p i j a

def Canonical {m : Nat} (B : Box) (p : Profile m) (w : Assignment m) : Prop :=
  ∀ i j, B.Has i j → ∀ a, Active B w a → w i j ≠ a → p i j (w i j) < p i j a

inductive Laminar {m : Nat} (w : Assignment m) : Box → Prop where
  | leaf {B} : (∀ i j i' j', B.Has i j → B.Has i' j' → w i j = w i' j') → Laminar w B
  | row {B t} : B.top ≤ t → t < B.bot → RowCut B w t →
      Laminar w { B with bot := t } → Laminar w { B with top := t + 1 } → Laminar w B
  | col {B t} : B.left ≤ t → t < B.right → ColCut B w t →
      Laminar w { B with right := t } → Laminar w { B with left := t + 1 } → Laminar w B

theorem canonical_laminar {m} (B : Box) (p : Profile m) (w : Assignment m)
    (hr : B.top ≤ B.bot) (hc : B.left ≤ B.right)
    (sc : SingleCrossing B p) (strict : Strict B p) (can : Canonical B p w) : Laminar w B

theorem laminar_optimum {m} {Cost : Type u} (B : Box) (p : Profile m) (k : Nat)
    (w : Assignment m) (value : Assignment m → Cost) (leCost : Cost → Cost → Prop)
    (trans : ∀ ⦃x y z⦄, leCost x y → leCost y z → leCost x z)
    (monotone : ∀ x y, (∀ i j, B.Has i j → p i j (x i j) ≤ p i j (y i j)) →
      leCost (value x) (value y))
    (hr : B.top ≤ B.bot) (hc : B.left ≤ B.right) (sc : SingleCrossing B p)
    (strict : Strict B p) (feasible : Feasible B k w)
    (optimal : ∀ x, Feasible B k x → leCost (value w) (value x)) :
    ∃ z, Feasible B k z ∧ Laminar z B ∧ ∀ x, Feasible B k x → leCost (value z) (value x)
```

## Fidelity Map to Published Conjecture

- **Grid & profile:** `Box.Has` with `hr`, `hc` encodes any nonempty finite grid $[n_1] \times [n_2]$; `Profile m` with `Strict` encodes strict rankings of $m$ candidates; `SingleCrossing` encodes coordinate-box closure, equivalent to shortest-path single-crossing on $P_{n_1} \square P_{n_2}$.
- **Canonical assignment & laminarity:** `Canonical` assigns each voter their top-ranked active representative; `Laminar` requires recursive full guillotine cuts (`RowCut`/`ColCut`) that never split a fiber, matching Definition 4 (arXiv) / Definition 21 (RED 2026).
- **Optimality transfer:** `Feasible B k w` bounds distinct representatives by $k$; `laminar_optimum` maps any feasible optimum `w` under any pointwise rank-monotone cost (covering all weakly order-consistent misrepresentation functions) to a feasible, laminar, optimal `z`.
- **Written-only glue:** Finite existence of an initial optimum `w`, shortest-path vs. coordinate-box equivalence, and DP polynomial time are proved in the manuscript.
