module

public import PPT2Dim10.Link
public import PPT2Dim10.PackedSemantics
public import PPT2Dim10.SeedChecks

@[expose] public section

namespace QCh

private lemma symRep_symIdx_cases_all :
    ∀ r : Fin 100, symRep (symIdx r.val) = r.val ∨ symRep (symIdx r.val) = 10 * (r.val % 10) + r.val / 10 := by
  decide

private lemma symRep_symIdx_cases {r : ℕ} (hr : r < 100) :
    symRep (symIdx r) = r ∨ symRep (symIdx r) = 10 * (r % 10) + r / 10 :=
  symRep_symIdx_cases_all ⟨r, hr⟩

private lemma ls_symRow : SymRow ls := by
  have ht := partialTests
  simp only [check4, every_iff, ptTest, Bool.and_eq_true, beq_iff_eq] at ht
  intro i hi j hj
  rcases symRep_symIdx_cases hi with h | h
  · rw [h]
  · rw [h]
    unfold ls superZ
    have h1 : (10 * (i % 10) + i / 10) / 10 = i % 10 := by omega
    have h2 : (10 * (i % 10) + i / 10) % 10 = i / 10 := by omega
    rw [h1, h2]
    exact (ht (i / 10) (by omega) (i % 10) (by omega) (j / 10) (by omega) (j % 10) (by omega)).1

private lemma ls_symCol : SymCol ls := by
  have ht := partialTests
  simp only [check4, every_iff, ptTest, Bool.and_eq_true, beq_iff_eq] at ht
  intro i hi j hj
  rcases symRep_symIdx_cases hj with h | h
  · rw [h]
  · rw [h]
    unfold ls superZ
    have h1 : (10 * (j % 10) + j / 10) / 10 = j % 10 := by omega
    have h2 : (10 * (j % 10) + j / 10) % 10 = j / 10 := by omega
    rw [h1, h2]
    exact (ht (i / 10) (by omega) (i % 10) (by omega) (j / 10) (by omega) (j % 10) (by omega)).2

private lemma xf_symRow : ∀ i < 100, ∀ k < 308, xf i k = xf (symRep (symIdx i)) k := by
  have hf := every_iff.mp blockAll
  intro i hi k hk
  rcases symRep_symIdx_cases hi with h | h
  · rw [h]
  · rw [h]
    have hsym := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hf k hk)).1).1
    simp only [sym, eqT, every_iff, beq_iff_eq] at hsym
    unfold xf leftF
    have h1 : (10 * (i % 10) + i / 10) / 10 = i % 10 := by omega
    have h2 : (10 * (i % 10) + i / 10) % 10 = i / 10 := by omega
    rw [h1, h2, hsym (i / 10) (by omega) (i % 10) (by omega)]

private lemma yf_symCol : ∀ k < 308, ∀ j < 100, yf k j = yf k (symRep (symIdx j)) := by
  have hf := every_iff.mp blockAll
  intro k hk j hj
  rcases symRep_symIdx_cases hj with h | h
  · rw [h]
  · rw [h]
    have hsym := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hf k hk)).2).1
    simp only [sym, eqT, every_iff, beq_iff_eq] at hsym
    unfold yf rightF
    have h1 : (10 * (j % 10) + j / 10) / 10 = j % 10 := by omega
    have h2 : (10 * (j % 10) + j / 10) % 10 = j / 10 := by omega
    rw [h1, h2, hsym (j / 10) (by omega) (j % 10) (by omega)]

theorem assemble (h : every 55 (multTest55 1600 308 860 xf yc ac) = true) : Checked where
  sqtest := product_ok_sym (by decide) (by decide +kernel) ls_symRow ls_symCol ls_symRow ls_symCol lsRowAll pSqAll
  cutest := product_ok_sym (by decide) (by decide +kernel) (decode55_symRow 14144 sc) (decode55_symCol 14144 sc) ls_symRow ls_symCol lsRowAll pCuAll
  aptest := product_ok55 (by decide) (by decide +kernel) xf_symRow yf_symCol yfRowAll h
  factors := blockAll
  errors := errAll

end QCh
