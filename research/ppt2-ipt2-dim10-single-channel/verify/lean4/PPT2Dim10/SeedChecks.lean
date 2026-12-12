import PPT2Dim10.Data

namespace QCh
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem triB : (every 10 fun i => every 10 (triTest i)) = true := by decide +kernel

theorem posConstants : (decide (0 < nu ∧ 0 < kap ∧ 0 < eta ∧ 0 < radius)) = true := by decide +kernel

theorem defectPSD : (isPSD defect) = true := by decide +kernel

theorem balance : (eqT 10 10 (trZ L (gramZ 10 B)) (fun i j => kap * gramZ 10 B i j)) = true := by decide +kernel

theorem partialTests : (check4 ptTest) = true := by decide +kernel

theorem dominance : (check4 domTest) = true := by decide +kernel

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
  exact Bool.and_eq_true_iff.mpr ⟨hCheck9, Bool.and_eq_true_iff.mpr ⟨hCheck8, Bool.and_eq_true_iff.mpr ⟨hCheck7, Bool.and_eq_true_iff.mpr ⟨hCheck6, Bool.and_eq_true_iff.mpr ⟨hCheck5, Bool.and_eq_true_iff.mpr ⟨hCheck4, Bool.and_eq_true_iff.mpr ⟨hCheck3, Bool.and_eq_true_iff.mpr ⟨hCheck2, Bool.and_eq_true_iff.mpr ⟨hCheck1, Bool.and_eq_true_iff.mpr ⟨hCheck0, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end QCh
