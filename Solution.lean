module

public import OriginalClaim

@[expose] public section

open OMA.S_arxiv_2309_01594

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma arxiv_2309_01594_no_weights (a : ℕ → ℚ) (h : IsHomotopyOnContactGenerators a) : False := by
  have hOrderZero := h (0, 0) (0, 0)
  have hOrderOne := h (1, 0) (1, 0)
  have hOrderTwo := h (2, 0) (2, 0)
  have hOffDiagonal := h (0, 2) (0, 0)
  have c00 : coefficient (0, 0) (0, 0) 0 = 2 := by decide +kernel
  have c10 : coefficient (1, 0) (1, 0) 0 = 3 := by decide +kernel
  have c11 : coefficient (1, 0) (1, 0) 1 = 6 := by decide +kernel
  have c20 : coefficient (2, 0) (2, 0) 0 = 4 := by decide +kernel
  have c21 : coefficient (2, 0) (2, 0) 1 = 16 := by decide +kernel
  have c22 : coefficient (2, 0) (2, 0) 2 = 48 := by decide +kernel
  have c30 : coefficient (0, 2) (0, 0) 0 = 1 / 3 := by decide +kernel
  have c31 : coefficient (0, 2) (0, 0) 1 = 10 := by decide +kernel
  have c32 : coefficient (0, 2) (0, 0) 2 = 48 := by decide +kernel
  norm_num [Index.order, List.range_succ, c00, c10, c11, c20, c21, c22, c30, c31, c32]
    at hOrderZero hOrderOne hOrderTwo hOffDiagonal
  linarith only [hOrderZero, hOrderOne, hOrderTwo, hOffDiagonal]

theorem OMA.disproof : ¬ (@OMA.S_arxiv_2309_01594.claim) :=
  arxiv_2309_01594_no_weights proposedWeight
