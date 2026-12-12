# Statement Check: Rational `d = 10` IPT / `PPT^2` Channel with Exact EB Index 3

Target: Christandl's `PPT^2` Conjecture (2012), Chiribella-Davidson-Paulsen-Rahaman Conjecture 9.7 (`IPT^2`, *Ann. Henri Poincaré* 2023), and Tomás Correia (2026), *"A Rational IPT Quantum Channel in Dimension 10 with Entanglement-Breaking Index Three over Both Real and Complex Scalars"* (`doi:10.5281/zenodo.25113569`, concept `10.5281/zenodo.25113568`). Lowers the single-channel dimension record for both `IPT^2` and `PPT^2` from `14` down to `d = 10` with a strictly positive definite rational Choi matrix and exact entanglement-breaking index `3` over both `ℝ` and `ℂ`.

## Verbatim Lean 4 Declarations (`PPT2Dim10`, 69 files, 12,325 LOC, 60 audited decls)

```lean
-- PPT2Dim10/Main.lean (namespace QCh, D := Fin 10)
theorem dimension_ten :
    ChannelProperties Phi ∧ ChannelProperties PhiC ∧
    trace (W * choi (twice Phi)) = -1 ∧ trace (WC * choi (twice PhiC)) = -1 ∧
    IndexThree Phi ∧ IndexThree PhiC

theorem pairing_rational : trace (WQ * rationalChoi (PhiQ.comp PhiQ)) = -1
theorem entangled_real : ¬ Sep (choi (twice Phi))
theorem entangled_complex : ¬ Sep (choi (twice PhiC))
theorem cube_real : Sep (choi (thrice Phi))
theorem cube_complex : Sep (choi (thrice PhiC))

theorem cube_rank_one :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (u v : ι → D → ℝ),
      (∀ i, 0 < c i ∧ (proj (u i)).rank = 1 ∧ (proj (v i)).rank = 1 ∧
        (proj (u i) ⊗ₖ proj (v i)).rank = 1) ∧
      choi (thrice Phi) = ∑ i, c i • (proj (u i) ⊗ₖ proj (v i)) ∧
      choi (thrice PhiC) = ∑ i, c i • cx (proj (u i) ⊗ₖ proj (v i))

theorem eb_index_real : IsLeast {n : ℕ | 0 < n ∧ Sep (powerChoi Phi n)} 3
theorem eb_index_complex : IsLeast {n : ℕ | 0 < n ∧ Sep (powerChoi PhiC n)} 3
theorem operational_index_real :
    IsLeast {n : ℕ | 0 < n ∧ BreaksEntanglement (iterateChannel Phi n)} 3
theorem operational_index_complex :
    IsLeast {n : ℕ | 0 < n ∧ BreaksEntanglement (iterateChannel PhiC n)} 3
```

## Fidelity Map to Published Conjecture & Manuscript

- **Channel, Choi & IPT/PPT conventions (`Choi.lean`, `Channel.lean`, `Rational.lean`):** `D := Fin 10`, `choi P (i,a) (j,b) = P (Matrix.single i j 1) a b` (input-first Choi matrix with inverse identities `act_choi`, `choi_act`). `PhiQ`, `choiQ`, `WQ` are defined over `ℚ` and cast entrywise to `ℝ` and `ℂ`. `ChannelProperties` certifies `Matrix.PosDef` (`J(Φ) > 0`), both partial transpose invariances `pt₁`, `pt₂` (`IPT`), both partial transpose PSDs (`PPT`), complete positivity across all reference dimensions `Fin n`, and exact trace preservation (`Tr_2 J(Φ) = I_10`).
- **Complex-block-positive witness (`SpecNum.lean`, `Schur.lean`, `Complexification.lean`, `Witness.lean`, `Pairing.lean`):** Pure-kernel fraction-free elimination certifies all `8,008` (`10 x 10`) and `11,440` (`7 x 7`) minor bounds; transpose averaging lifts real product positivity to all complex products (`block_cplx`, `witness_complex`), while `pairing_real`, `pairing_rational`, and `pairing_complex` prove `Tr(W J(Φ^2)) = -1`, refuting separability of `Φ^2` over both `ℝ` and `ℂ`.
- **Cube separability & exact operational EB index 3 (`Factors.lean`, `Cube.lean`, `RankOne.lean`, `Operational.lean`):** `sep_iff_finite` and `eb_iff_breaks` identify Choi separability with operational entanglement breaking across every finite reference system `Fin n`. `cube_rank_one` constructs one shared finite positive rank-one real product decomposition for `J(Φ^3)` over both `ℝ` and `ℂ`, establishing `eb_index_real/complex` and `operational_index_real/complex` equal to `3`.
- **Axiom & build audit (`PPT2Dim10/AxiomsCheck.lean`):** Clean build (`2,777` jobs, zero warnings under `-DwarningAsError=true`, zero `sorry`, zero `native_decide`); `60/60` audited declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
