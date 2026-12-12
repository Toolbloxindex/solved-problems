module

public import UnionClosed040111.Grid

@[expose] public section

namespace UnionClosed040111.Cert
open Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000

lemma coord_mem {b : Band} (h : Verified b) {i : ℕ} (hi : i < b.nodes) :
    coord (node b i) ∈ Set.Icc (0:ℝ) 1 := by
  have hn : (0:ℝ) < N := by exact_mod_cast N_pos
  exact ⟨div_nonneg (Nat.cast_nonneg _) hn.le,
    (div_le_one hn).mpr (by exact_mod_cast node_le h hi)⟩

lemma grid_interval {b : Band} (h : Verified b) (q : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    ∃ i : ℕ, i + 1 < b.nodes ∧ coord (node b i) ≤ q ∧ q ≤ coord (node b (i+1)) := by
  have hs := shape_spec h
  have hn := hs.1.1.1.2
  have h0 : coord (node b 0) ≤ q := by simpa [coord,hs.1.1.2] using hq.1
  have h1 : q ≤ coord (node b (b.nodes-1)) := by
    rw [coord, hs.1.2, div_self (by norm_num [N])]
    exact hq.2
  suffices hi : ∀ j, j < b.nodes → q ≤ coord (node b j) →
      ∃ i : ℕ, i + 1 < b.nodes ∧ coord (node b i) ≤ q ∧ q ≤ coord (node b (i+1)) from
    hi _ (by omega : b.nodes-1 < b.nodes) h1
  intro j hj hj'
  induction j with
  | zero =>
    have hh := hs.2.2.1 0 (by omega)
    simp only [interval,Bool.and_eq_true,Nat.blt_eq] at hh
    exact ⟨0,by omega,h0,hj'.trans (div_le_div_of_nonneg_right
      (by exact_mod_cast hh.1.1.le) (Nat.cast_nonneg _))⟩
  | succ j ih =>
    rcases le_total (coord (node b j)) q with he|he
    · exact ⟨j,hj,he,hj'⟩
    · exact ih (by omega) he

lemma entropy_between {a b θ q m : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hm : m ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Icc (0:ℝ) 1) (ht : θ ∈ Set.Icc (0:ℝ) 1)
    (he : q = (1-θ)*a + θ*b) :
    (1-θ)*binEntropy a + θ*binEntropy b ≤ binEntropy q ∧
    binEntropy q ≤ (1-θ)*line m a + θ*line m b := by
  constructor
  · have hh := strictConcave_binEntropy.concaveOn.2 ha hb (sub_nonneg.mpr ht.2) ht.1
      (by ring)
    rw [he]
    exact hh
  · refine (tangent_upper hq hm).trans_eq ?_
    rw [he]
    unfold line
    ring

/-- Two-point law on consecutive grid nodes, with both entropy bounds. -/
theorem round_forecast {b : Band} (h : Verified b) (q : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    ∃ (i : ℕ) (θ : ℝ), i+1 < b.nodes ∧ θ ∈ Set.Icc (0:ℝ) 1 ∧
      q = (1-θ)*coord (node b i) + θ*coord (node b (i+1)) ∧
      (1-θ)*lower (node b i) + θ*lower (node b (i+1)) ≤ binEntropy q ∧
      binEntropy q ≤ (1-θ)*upper (node b i) + θ*upper (node b (i+1)) := by
  obtain ⟨i,hi,hl,hr⟩ := grid_interval h q hq
  let x := node b i
  let y := node b (i+1)
  have hi' : i < b.nodes := by omega
  have hn : (0:ℝ) < N := by exact_mod_cast N_pos
  have hx : xVal x ≤ N := node_le h hi'
  have hy : xVal y ≤ N := node_le h hi
  have hh : interval x y = true := (shape_spec h).2.2.1 i (by omega)
  simp only [interval,Bool.and_eq_true,Nat.blt_eq,Nat.add_eq] at hh
  have he : coord x < coord y :=
    div_lt_div_of_pos_right (by exact_mod_cast hh.1.1) hn
  let θ := (q-coord x)/(coord y-coord x)
  have ht : θ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr he.le),
      (div_le_one (sub_pos.mpr he)).mpr (sub_le_sub_right hr _)⟩
  have hq' : q = (1-θ)*coord x + θ*coord y := by
    have hc : θ*(coord y-coord x) = q-coord x := div_mul_cancel₀ _ (sub_pos.mpr he).ne'
    linarith
  let m := xVal x + xVal y
  have hm : 0 < m := by unfold m; omega
  have hm' : m < 2*N := by unfold m; omega
  have hu : (m:ℝ)/(2*N) ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨by positivity, (div_lt_one (by positivity)).mpr (by exact_mod_cast hm')⟩
  have hb := entropy_between (coord_mem h hi') (coord_mem h hi) hu hq ht hq'
  have lx : lower x ≤ binEntropy (coord x) := (div_le_iff₀' scale_pos).mpr
    (endpoint_bounds ((shape_spec h).2.1 i hi')).1
  have ly : lower y ≤ binEntropy (coord y) := (div_le_iff₀' scale_pos).mpr
    (endpoint_bounds ((shape_spec h).2.1 (i+1) hi)).1
  have ux : line ((m:ℝ)/(2*N)) (coord x) ≤ upper x :=
    (le_div_iff₀' scale_pos).mpr (tangent_bound hx hm hm' hh.1.2)
  have uy : line ((m:ℝ)/(2*N)) (coord y) ≤ upper y :=
    (le_div_iff₀' scale_pos).mpr (tangent_bound hy hm hm' hh.2)
  exact ⟨i,θ,hi,ht,hq',
    (add_le_add (mul_le_mul_of_nonneg_left lx (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left ly ht.1)).trans hb.1,
    hb.2.trans (add_le_add (mul_le_mul_of_nonneg_left ux (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left uy ht.1))⟩

end
end UnionClosed040111.Cert
