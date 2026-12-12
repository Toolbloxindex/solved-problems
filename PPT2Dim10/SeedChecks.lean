module

public import PPT2Dim10.Data

@[expose] public section

namespace QCh
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem triB : (every 10 fun i => every 10 (triTest i)) = true := by decide +kernel

theorem posConstants : (decide (0 < nu ∧ 0 < kap ∧ 0 < eta ∧ 0 < radius)) = true := by decide +kernel

theorem defectPSD : (isPSD defect) = true := by decide +kernel

-- Check one outer index at a time so the kernel can release each reduction.
private theorem everyTen {f : ℕ → Bool}
    (h0 : f 0 = true) (h1 : f 1 = true) (h2 : f 2 = true) (h3 : f 3 = true)
    (h4 : f 4 = true) (h5 : f 5 = true) (h6 : f 6 = true) (h7 : f 7 = true)
    (h8 : f 8 = true) (h9 : f 9 = true) : every 10 f = true := by
  simp [every, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

theorem balance :
    eqT 10 10 (trZ L (gramZ 10 B)) (fun i j => kap * gramZ 10 B i j) = true := by
  unfold eqT
  apply everyTen
  all_goals as_aux_lemma => decide +kernel

theorem partialTests : check4 ptTest = true := by
  unfold check4
  apply everyTen
  all_goals as_aux_lemma => decide +kernel

theorem dominance : check4 domTest = true := by
  unfold check4
  apply everyTen
  all_goals as_aux_lemma => decide +kernel

theorem hCheck0 : (every 10 fun a => every 100 fun v => H (10*0+a) v == gramZ 15 baseK (10*0+a) v) = true := by decide +kernel

theorem hCheck1 : (every 10 fun a => every 100 fun v => H (10*1+a) v == gramZ 15 baseK (10*1+a) v) = true := by decide +kernel

theorem hCheck2 : (every 10 fun a => every 100 fun v => H (10*2+a) v == gramZ 15 baseK (10*2+a) v) = true := by decide +kernel

theorem hCheck3 : (every 10 fun a => every 100 fun v => H (10*3+a) v == gramZ 15 baseK (10*3+a) v) = true := by decide +kernel

theorem hCheck4 : (every 10 fun a => every 100 fun v => H (10*4+a) v == gramZ 15 baseK (10*4+a) v) = true := by decide +kernel

theorem hCheck5 : (every 10 fun a => every 100 fun v => H (10*5+a) v == gramZ 15 baseK (10*5+a) v) = true := by decide +kernel

theorem hCheck6 : (every 10 fun a => every 100 fun v => H (10*6+a) v == gramZ 15 baseK (10*6+a) v) = true := by decide +kernel

theorem hCheck7 : (every 10 fun a => every 100 fun v => H (10*7+a) v == gramZ 15 baseK (10*7+a) v) = true := by decide +kernel

theorem hCheck8 : (every 10 fun a => every 100 fun v => H (10*8+a) v == gramZ 15 baseK (10*8+a) v) = true := by decide +kernel

theorem hCheck9 : (every 10 fun a => every 100 fun v => H (10*9+a) v == gramZ 15 baseK (10*9+a) v) = true := by decide +kernel

theorem hCheck : every 10 (fun i => every 10 fun a => every 100 fun v =>
    H (10*i+a) v == gramZ 15 baseK (10*i+a) v) = true := by
  exact everyTen hCheck0 hCheck1 hCheck2 hCheck3 hCheck4 hCheck5 hCheck6 hCheck7 hCheck8 hCheck9

end QCh
