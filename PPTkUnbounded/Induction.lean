module
public import PPTkUnbounded.Pair

/-! Assemble the induction with the tolerance chosen after the finite question
sets. At the target stage detect the last nonzero power, complete the cycle,
transport to Fin d, and introduce strictly positive depolarizing noise. -/

@[expose] public section
namespace PPT
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section

variable {N Q I : Type} {k : ℕ}

set_option maxHeartbeats 800000 in
lemma reach_from_tests [Fintype Q] [Fintype I]
    (source : ∀ t : ℝ, 0 < t →
      ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Nonempty A),
        Nonempty (Tests k N Q I A t)) : Reach (k+1) N := by
  classical
  refine ⟨Groups Q → Q, Groups Q × I, inferInstance, inferInstance, ?_⟩
  intro δ hd
  obtain ⟨ε,he,prec⟩ := precision Q hd
  obtain ⟨t,ht,env⟩ := envelope Q he
  obtain ⟨A,fa,da,na,⟨s⟩⟩ := source t ht
  let H := (s.T^k) (proj s.e)
  have hp : H.PosSemidef := s.good.pow_psd k (proj_psd _)
  obtain ⟨K,r,kp,kr,rr,rp,pos,le⟩ := env A I H s.d s.x hp s.dr s.xr s.pos s.err
  let X (q : Q) := tiles r (s.x q) s.pick
  have b (q : Q) : total (X q) ≤ K ∧ cost H K - cost H (total (X q)) ≤ ε * cost H K := by
    unfold X
    rw [total_tiles]
    exact le q
  refine ⟨Wire Q A ⊕ Out Q I, inferInstance, inferInstance, inferInstance,
    promote s.T s.good s.nil s.e s.y s.er s.yr s.cover prec K kp kr X
      (fun q => tiles_psd rp _ _) (fun q => tiles_r rr (s.xr q) _)
      (fun _ => tiles_ipt ..) (fun q => (b q).1) ?_ pos (fun q => (b q).2)⟩
  intro q i
  exact tiles_kill (fun j => (s.T^k) (proj (s.y q j)))
    (fun _ => s.good.pow_psd _ (proj_psd _)) r (s.x q) s.pick (s.zero q) i

lemma reach_step (ih : ∀ (N : Type) [Fintype N], Reach k N) (N : Type) [Fintype N] :
    Reach (k+1) N := by
  obtain ⟨Q,I,fq,fi,h⟩ := ih N
  obtain ⟨R,J,fr,fj,g⟩ := ih (N × I)
  apply reach_from_tests (Q := Q × R) (I := I × J)
  intro δ hd
  let t := min 1 (δ/10)
  have ht : 0 < t := by unfold t; positivity
  have hl : 10*t ≤ δ := by linarith [show t ≤ δ/10 from min_le_right _ _]
  obtain ⟨A,_,_,_,⟨s⟩⟩ := h t ht
  obtain ⟨B,_,_,_,⟨u⟩⟩ := g t ht
  exact ⟨A × B, inferInstance, inferInstance, inferInstance, ⟨pairTests (min_le_left _ _) hl s u⟩⟩

theorem reach (k : ℕ) (N : Type) [Fintype N] : Reach k N := by
  induction k generalizing N with
  | zero => exact reach_zero N
  | succ k ih => exact reach_step ih N

theorem forward (k : ℕ) :
    ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Nonempty A)
      (P : MapR A A), Good P ∧ P^(k+1) = 0 ∧ Detected (P^k) := by
  obtain ⟨Q,I,_,_,h⟩ := reach k Unit
  obtain ⟨δ,_,hd,lt⟩ := tiny_mul (by norm_num : (0:ℝ) < 1)
    (show (0:ℝ) ≤ 2 * Fintype.card Q by positivity)
  obtain ⟨A,_,_,_,⟨s⟩⟩ := h δ hd
  exact ⟨A, inferInstance, inferInstance, inferInstance, s.T, s.good, s.nil,
    s.detect (by rwa [mul_comm])⟩

theorem core (k : ℕ) :
    ∃ (d : ℕ) (_ : 0 < d) (P : MapR (Fin d) (Fin d)), Balanced P k ∧ (choi P).PosDef := by
  obtain ⟨A,_,_,_,T,h,nil,neg⟩ := forward k
  obtain ⟨S,hs⟩ := complete_cycle h nil neg
  let B := Fin (k+1) × A
  let d := Fintype.card B
  have hp : 0 < d := Fintype.card_pos
  let _ : NeZero d := ⟨hp.ne'⟩
  exact ⟨d,hp,(hs.transport (Fintype.equivFin B)).strict⟩
