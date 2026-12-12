module

public import PFRLogM.Mask
public import PFRLogM.Composition
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
The columns of the grid are indexed by pairs of residues. Permuting these pairs
implements both exchange and the shear. The two unit columns supply the pivots
for the entropy bounds.
-/

namespace PFRLogM
noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {m : ℕ} [NeZero m] {τ : Dist G → ℝ} {q : ℝ} {X Y : Dist G}

def shear (p : G × G) := (p.1,p.1+p.2)
def col (i : ZMod m × ZMod m) : G →+ G × G :=
  (scale i.1.val).prod (scale i.2.val)
def grid (m : ℕ) [NeZero m] (X : Dist G) := weighted X (col (m := m))

theorem grid_fst (X : Dist G) :
    (grid m X).fst = digits X (fun i : ZMod m × ZMod m => i.1.val) := by
  rw [← Dist.map_fst_eq_fst]
  exact weighted_map X col (AddMonoidHom.fst G G)

theorem grid_swap (X : Dist G) : (grid m X).swap = grid m X := by
  rw [← Dist.map_swap_eq_swap]
  unfold grid
  change (weighted X col).map ((AddMonoidHom.snd G G).prod (AddMonoidHom.fst G G)) = _
  rw [weighted_map]
  exact Dist.sumPi_equiv (Equiv.prodComm _ _) (fun i : ZMod m × ZMod m => X.map (col i))

theorem shear_symmetry (ht : HasTorsion m G) (X : Dist G) :
    (grid m X).map shear = grid m X := by
  let φ : G × G →+ G × G := (AddMonoidHom.fst G G).prod
    (AddMonoidHom.fst G G + AddMonoidHom.snd G G)
  let e : (ZMod m × ZMod m) ≃ ZMod m × ZMod m :=
    ⟨shear, fun p => (p.1,p.2-p.1),fun p => by simp [shear],fun p => by simp [shear]⟩
  have he (i : ZMod m × ZMod m) : φ.comp (col i) = col (e i) := by
    ext x
    · rfl
    · change i.1.val • x + i.2.val • x = (i.1+i.2).val • x
      rw [← add_smul,ZMod.val_add]
      generalize i.1.val + i.2.val = n
      conv_lhs => rw [← Nat.mod_add_div n m,add_smul,mul_comm m,mul_smul,ht x,smul_zero,add_zero]
  change (weighted X col).map φ = _
  rw [weighted_map]
  simp_rw [he]
  exact Dist.sumPi_equiv e (fun i => X.map (col i))

theorem grid_pivot (hm : 2 ≤ m) (X : Dist G) :
    ∃ Z, (grid m X).fst = X.conv Z := by
  rw [grid_fst]
  unfold digits
  rw [weighted_split _ _ ((1,0) : ZMod m × ZMod m)]
  have hid : (scale (1 : ZMod m).val : G →+ G) = AddMonoidHom.id G := by
    ext x
    simp [scale,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hm]
  rw [hid]
  change ∃ _, (X.map id).conv _ = _
  rw [Dist.map_id]
  exact ⟨_,rfl⟩

theorem grid_score (hm : 2 ≤ m) (a : Extremal τ q X Y) {T : Type*}
    [AddCommGroup T] [Fintype T] (π : G × G →+ T) :
    score q π (X.prod X) (Y.prod Y) ≤ score q π (grid m X) (grid m Y) := by
  let i : ZMod m × ZMod m := (1,0)
  let j : {k // k ≠ i} := ⟨(0,1), by
    intro he
    have h := congrArg (fun x : ZMod m × ZMod m => x.1.val) he
    simp [i,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hm] at h⟩
  let J := {k // k ≠ j}
  let f : J → G →+ G × G := fun k => col k.val.val
  have he (Z : Dist G) : grid m Z = (Z.prod Z).conv (weighted Z f) := by
    unfold grid
    rw [weighted_split _ _ i, weighted_split _ _ j,← Dist.conv_assoc]
    have h : (Z.map (col i)).conv (Z.map (col j.val)) = Z.prod Z := by
      unfold Dist.conv
      rw [← Dist.prod_map, Dist.map_comp]
      refine Eq.trans (congrArg (Z.prod Z).map ?_) (Dist.map_id _)
      funext t
      ext <;> simp [col,i,j,scale,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hm]
    rw [h]
  rw [he X,he Y]
  exact score_sum a π _ _ f

theorem width_fst (X Y : Dist G) :
    width (AddMonoidHom.fst G G) (X.prod X) (Y.prod Y) = H X + H Y - H (X.conv Y) := by
  let μ := X.prod Y
  let F : G × G → G := fun t => t.1+t.2
  have he : C (μ.prod μ) (fun t => t.1.1) (fun t => (F t.1,F t.2)) = C μ Prod.fst F := by
    rw [C_eq,C_eq,E_prod]
    have h₁ : E (μ.prod μ) ((fun t => t.1.1) ⊚ fun t => (F t.1,F t.2)) =
        E (μ.prod μ) (fun t => ((t.1.1,F t.1),F t.2)) := by
      apply E_eq <;> simp [pair,Determines] <;> aesop
    rw [h₁,E_prod μ μ (fun t => (t.1,F t)) F]
    change E μ (Prod.fst ⊚ F) + _ - _ = _
    ring
  unfold C μ at he
  rw [← map_swap_middle X X Y Y,Dist.map_comp] at he
  exact he.trans (width_id X Y)

theorem grid_projections (hm : 2 ≤ m) (a : Extremal τ q X Y) :
    let R := grid m X
    let T := grid m Y
    D R T ≤ 2*D X Y + q * (meanH R T - 2*meanH X Y) ∧
    meanH R.fst T.fst - width (AddMonoidHom.fst G G) R T ≤
      D X Y + q * (meanH R.fst T.fst - meanH X Y) := by
  intro R T
  have h := grid_score hm a (AddMonoidHom.id (G × G))
  rw [score_id,score_id] at h
  have hprod : (X.prod X).conv (Y.prod Y) = (X.conv Y).prod (X.conv Y) := by
    unfold Dist.conv
    rw [← Dist.prod_map, ← map_swap_middle X X Y Y,Dist.map_comp]
    rfl
  constructor
  · change q * meanH (X.prod X) (Y.prod Y) - D (X.prod X) (Y.prod Y) ≤ q * meanH R T - D R T at h
    unfold meanH D at *
    rw [hprod,H_prod,H_prod,H_prod] at h
    linarith
  · have hh := grid_score hm a (AddMonoidHom.fst G G)
    unfold score at hh
    rw [width_fst] at hh
    change _ - (1-q)*meanH ((X.prod X).map Prod.fst) ((Y.prod Y).map Prod.fst) ≤
      width (AddMonoidHom.fst G G) R T - (1-q)*meanH (R.map Prod.fst) (T.map Prod.fst) at hh
    simp only [Dist.map_fst_eq_fst, Dist.prod_fst] at hh
    unfold meanH D at *
    linarith

theorem grid_mask (hm : 2 ≤ m) (a : Extremal τ q X Y)
    {K : ℝ} (hK : 0 ≤ K) (hk : D X Y + q*((2*(Nat.clog 2 m:ℝ)+1)*K) ≤ K) :
    meanH (grid m X).fst (grid m Y).fst - meanH X Y ≤ (7*(Nat.clog 2 m:ℝ)-3)*K := by
  let L := Nat.clog 2 m
  let n := 2^(2*L)
  let N := copies (X.conv Y) n
  let c : ZMod m × ZMod m → ℕ := fun i => i.1.val
  have hl : 1 ≤ L := Nat.clog_pos (by decide) hm
  have hc : ∀ i, c i < 2^L := fun i => i.1.val_lt.trans_le (Nat.le_pow_clog (by decide) m)
  have hn : Fintype.card (ZMod m × ZMod m) ≤ n := by
    unfold n
    rw [Fintype.card_prod,ZMod.card,two_mul,pow_add]
    exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)
  have hh : H N ≤ meanH X Y + (2*(L:ℝ)+1)*K ∧ D N N ≤ K := long_noise a L hK hk
  have hx := digit_masking X N hh.2 hn ⟨_,copies_conv X Y n⟩ L hl c hc
  have hy := digit_masking Y N hh.2 hn ⟨copies X n,(copies_conv X Y n).trans (Dist.conv_comm _ _)⟩ L hl c hc
  rw [grid_fst,grid_fst]
  change (H (digits X c)+H (digits Y c))/2 - meanH X Y ≤ (7*(L:ℝ)-3)*K
  linarith [hh.1]

end
end PFRLogM
