import OMAStatements.S_mo_97152

open Nat.Partrec (Code)
open OMA.S_mo_97152

namespace OMA

def mo97152Candidate (t c : Code) (n s : ℕ) : Option ℕ :=
  if Code.evaln s t (Encodable.encode c) = some 0 then
    some (Nat.pair (Encodable.encode (1 : ℤ)) s)
  else if s = n then some (Nat.pair (Encodable.encode (0 : ℤ)) 0)
  else none

lemma mo97152CandidateComputable (t : Code) :
    Computable₂ (fun p : Code × ℕ => mo97152Candidate t p.1 p.2) := by
  apply Primrec.to_comp
  have he : Primrec (fun a : (Code × ℕ) × ℕ => Code.evaln a.2 t (Encodable.encode a.1.1)) :=
    Code.primrec_evaln.comp ((Primrec.snd.pair (Primrec.const t)).pair
      (Primrec.encode.comp (Primrec.fst.comp Primrec.fst)))
  have hp : Primrec (fun s : ℕ => Nat.pair (Encodable.encode (1 : ℤ)) s) := by
    exact Primrec.nat_iff.mpr (Nat.Primrec.pair (Nat.Primrec.const _) Nat.Primrec.id)
  exact Primrec.ite (Primrec.eq.comp he (Primrec.const (some 0)))
    (Primrec.option_some.comp (hp.comp Primrec.snd))
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
      (Primrec.const (some (Nat.pair (Encodable.encode (0 : ℤ)) 0))) (Primrec.const none))

lemma mo97152First {g : ℕ → Option ℕ} {m v : ℕ}
    (hm : g m = some v) (hl : ∀ i < m, g i = none) : v ∈ Nat.rfindOpt g := by
  rw [Nat.rfindOpt, Part.mem_bind_iff]
  refine ⟨m, Nat.mem_rfind.mpr ⟨?_, ?_⟩, ?_⟩
  · simp [hm]
  · intro j hj
    simp [hl j hj]
  · simp [hm]

lemma mo97152Rational (a : ℤ) (m : ℕ) :
    rationalValue (Nat.pair (Encodable.encode a) m) = (a : ℝ) / ((m : ℝ) + 1) := by
  unfold rationalValue
  rw [Nat.unpair_pair]
  change ((Denumerable.ofNat ℤ (Encodable.encode a) : ℤ) : ℝ) / _ = _
  rw [Denumerable.ofNat_encode]

noncomputable def mo97152Value (t c : Code) : ℝ := by
  classical
  exact if h : ∃ s, Code.evaln s t (Encodable.encode c) = some 0 then
    1 / ((Nat.find h : ℝ) + 1) else 0

lemma mo97152Positive (t c : Code) :
    0 < mo97152Value t c ↔ 0 ∈ t.eval (Encodable.encode c) := by
  classical
  rw [Code.evaln_complete]
  simp only [Option.mem_def]
  by_cases h : ∃ s, Code.evaln s t (Encodable.encode c) = some 0
  · rw [mo97152Value, dif_pos h]
    exact ⟨fun _ => h, fun _ => by positivity⟩
  · simp [mo97152Value, h]

lemma mo97152Represents (t c : Code)
    (hc : c.eval = fun n => Nat.rfindOpt (mo97152Candidate t c n)) :
    Represents c (fun _ => mo97152Value t c) := by
  classical
  intro x k _
  let n := Nat.pair (Encodable.encode x) k
  change ∃ v ∈ c.eval n, |rationalValue v - mo97152Value t c| ≤ 1 / ((k : ℝ) + 1)
  rw [hc]
  have hk : k ≤ n := Nat.right_le_pair _ _
  have hzero (h : ∀ s ≤ n, Code.evaln s t (Encodable.encode c) ≠ some 0) :
      Nat.pair (Encodable.encode (0 : ℤ)) 0 ∈ Nat.rfindOpt (mo97152Candidate t c n) := by
    apply mo97152First (m := n)
    · simp [mo97152Candidate, h n le_rfl]
    · intro s hs
      simp [mo97152Candidate, h s hs.le, hs.ne]
  by_cases h : ∃ s, Code.evaln s t (Encodable.encode c) = some 0
  · rw [mo97152Value, dif_pos h]
    by_cases hm : Nat.find h ≤ n
    · refine ⟨Nat.pair (Encodable.encode (1 : ℤ)) (Nat.find h), ?_, ?_⟩
      · apply mo97152First (m := Nat.find h)
        · simp [mo97152Candidate, Nat.find_spec h]
        · intro s hs
          simp [mo97152Candidate, Nat.find_min h hs, (lt_of_lt_of_le hs hm).ne]
      · rw [mo97152Rational]
        simp only [Int.cast_one, sub_self, abs_zero]
        positivity
    · refine ⟨Nat.pair (Encodable.encode (0 : ℤ)) 0,
        hzero (fun s hs => Nat.find_min h (by omega)), ?_⟩
      rw [mo97152Rational]
      have hpos : (0 : ℝ) ≤ 1 / ((Nat.find h : ℝ) + 1) := by positivity
      simp only [Int.cast_zero, zero_div, zero_sub, abs_neg, abs_of_nonneg hpos]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show k + 1 ≤ Nat.find h + 1 by omega))
  · rw [mo97152Value, dif_neg h]
    refine ⟨Nat.pair (Encodable.encode (0 : ℤ)) 0,
      hzero (fun s _ hs => h ⟨s, hs⟩), ?_⟩
    rw [mo97152Rational]
    simp only [Int.cast_zero, zero_div, sub_self, abs_zero]
    positivity

end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_97152.main := by
  rintro ⟨t, ht⟩
  have hr : Partrec₂ (fun (c : Code) (n : ℕ) =>
      Nat.rfindOpt (mo97152Candidate t c n)) :=
    Partrec.rfindOpt (mo97152CandidateComputable t)
  obtain ⟨c, hc⟩ := Code.fixed_point₂ hr
  have hrep := mo97152Represents t c hc
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  rcases ht c (fun _ => mo97152Value t c) continuous_const.continuousOn hrep with
    ⟨hyes, hpos⟩ | ⟨hno, hnpos⟩
  · have hno := (mo97152Positive t c).mp (hpos 0 h0)
    have hbad : (1 : ℕ) = 0 := Part.mem_unique hyes hno
    omega
  · exact hnpos (fun _ _ => (mo97152Positive t c).mpr hno)
