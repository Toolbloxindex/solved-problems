import OMAStatements.S_mo_419265

open Coalgebra Bialgebra
open scoped TensorProduct BigOperators
open OMA.S_mo_419265


variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

private lemma mo419265_leftCounit {h : H} {ι : Type*} (r : Repr k h ι) :
    ∑ i ∈ r.index, counit (R := k) (r.left i) • r.right i = h := by
  let f : H ⊗[k] H →ₗ[k] H :=
    (TensorProduct.lid k H).toLinearMap ∘ₗ (counit (R := k)).rTensor H
  have heq := congrArg f r.eq
  have hc := LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := k) (A := H)) h
  change (counit (R := k)).rTensor H (comul h) = (1 : k) ⊗ₜ[k] h at hc
  change f (∑ i ∈ r.index, r.left i ⊗ₜ[k] r.right i) = f (comul h) at heq
  simpa only [f, map_sum, LinearMap.comp_apply, LinearMap.rTensor_tmul,
    TensorProduct.lid_tmul, LinearEquiv.coe_coe, hc, one_smul] using heq

private lemma mo419265_counitAdj (h a : H) :
    counit (R := k) (adj (k := k) h a) =
      counit (R := k) h * counit (R := k) a := by
  let r := Repr.arbitrary k h
  have heq := congrArg (counit (R := k)) (mo419265_leftCounit r)
  have heq' : ∑ i ∈ r.index, counit (R := k) (r.left i) * counit (R := k) (r.right i) =
      counit (R := k) h := by
    simpa only [map_sum, map_smul, smul_eq_mul] using heq
  change counitAlgHom k H (∑ i ∈ r.index, r.left i * a * HopfAlgebra.antipode k (r.right i)) = _
  simp only [map_sum, map_mul, Bialgebra.counitAlgHom_apply, HopfAlgebra.counit_antipode]
  rw [← heq', Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem OMA.solution : type_of% @OMA.S_mo_419265.main := by
  intro k H _ _ _ A _ stable
  constructor
  · intro agree
    let p : A →ₐ[k] Module.End k H :=
      (Algebra.ofId k (Module.End k H)).comp ((counitAlgHom k H).comp A.val)
    let q : H →ₐ[k] Module.End k H := Algebra.lmul k H
    have compatible (h : H) (a : A) (v : H) :
        q h (p a v) = ∑ i ∈ (Repr.arbitrary k h).index,
          p ⟨_, stable ((Repr.arbitrary k h).left i) a⟩ (q ((Repr.arbitrary k h).right i) v) := by
      let r := Repr.arbitrary k h
      change h * (counit (R := k) (a : H) • v) =
        ∑ i ∈ r.index, counit (R := k) (adj (k := k) (r.left i) (a : H)) • (r.right i * v)
      simp only [mo419265_counitAdj]
      calc
        h * (counit (R := k) (a : H) • v) = counit (R := k) (a : H) • (h * v) :=
          mul_smul_comm _ _ _
        _ = counit (R := k) (a : H) •
              (∑ i ∈ r.index, (counit (R := k) (r.left i) • r.right i) * v) := by
          rw [← Finset.sum_mul, mo419265_leftCounit r]
        _ = _ := by
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [Algebra.smul_mul_assoc, smul_smul, mul_comm]
    apply le_antisymm _ bot_le
    intro x hx
    let a : A := ⟨x, hx⟩
    have ha := LinearMap.congr_fun (agree H p q compatible a) (1 : H)
    change counit (R := k) x • (1 : H) = x * 1 at ha
    rw [mul_one, ← Algebra.algebraMap_eq_smul_one] at ha
    exact Algebra.mem_bot.mpr ⟨counit (R := k) x, ha⟩
  · intro hbot V _ _ p q _ a
    have ha : (a : H) ∈ (⊥ : Subalgebra k H) := hbot ▸ a.property
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp ha
    have hc' : algebraMap k A c = a := Subtype.ext hc
    rw [← hc', p.commutes]
    change algebraMap k (Module.End k V) c = q (algebraMap k H c)
    exact (q.commutes c).symm
