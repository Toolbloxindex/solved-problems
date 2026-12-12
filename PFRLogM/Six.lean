module

public import PFRLogM.Triples

@[expose] public section

namespace PFRLogM.Ternary
noncomputable section
universe u

variable {G : Type u} [AddCommGroup G] [Fintype G]
variable {τ : Dist G → ℝ} {X Y : Dist G} {q : ℝ}

def base (τ : Dist G → ℝ) (X Y : Dist G) := (cost τ X + cost τ Y)/2
def middle (X Y : Dist G) := H2 X Y + Hd X Y - 2*meanH X Y

theorem maps_sum (X Y : Dist G) (f : Tri G → G) :
    (law X Y).map (l f + r f) = ((row X X).map f).conv ((row Y Y).map f) := by
  unfold Dist.conv
  rw [← Dist.prod_map,Dist.map_comp]
  rfl

theorem map_T (X Y : Dist G) : (law X Y).map T = X.conv Y := by
  unfold T
  rw [maps_sum,row_x,row_x]

theorem map_Q (X Y : Dist G) : (law X Y).map Q = row (X.conv Y) (X.conv Y) := by
  have he : ((X.prod X).prod (Y.prod Y)).map
      (fun p => (p.1.1 + p.2.1,p.1.2+p.2.2)) = (X.conv Y).prod (X.conv Y) := by
    unfold Dist.conv
    rw [← Dist.prod_map,← map_swap_middle X X Y Y,Dist.map_comp]
    rfl
  unfold row
  conv_rhs => rhs; rw [← he]
  unfold Dist.conv
  rw [← Dist.prod_map,← map_swap_middle X (X.prod X) Y (Y.prod Y),Dist.map_comp]
  rfl

theorem row_sums (X Y : Dist G) :
    E (law X Y) W = H (((row X X).map A).conv ((row Y Y).map A)) ∧
    C (law X Y) (l A) W = 2*H3 X Y - E (law X Y) W := by
  refine ⟨congrArg H (maps_sum X Y A),?_⟩
  have he : E (law X Y) (l A ⊚ r A) = E (row X X) A + E (row Y Y) A :=
    E_prod _ _ _ _
  unfold W H3
  rw [C_sum,he]
  ring

theorem sum_budget (ht : HasTorsion 3 G) (X Y : Dist G) :
    E (law X Y) W + C (law X Y) Z W + C (law X Y) T (Z ⊚ L) ≤ 3*H (X.conv Y) := by
  let μ := law X Y
  have h₁ : E μ (T ⊚ Z ⊚ W) = 3*H (X.conv Y) := by
    have he : μ.map (T ⊚ Z ⊚ W) = (μ.map Q).map (x ⊚ B ⊚ A) := by
      rw [Dist.map_comp]
      congr 1
      funext t
      simp only [pair,W,Z,T,Q,Function.comp_apply,l,r,x,y,z,A,B,Pi.add_apply,Prod.mk.injEq]
      exact ⟨trivial,by abel,by abel⟩
    unfold E
    rw [he,map_Q,H_map_injective _ (tri_inj ht)]
    unfold row
    rw [H_prod,H_prod]
    ring
  have h₂ : (Z ⊚ L : Six G → _) ⪰ (Z ⊚ W) := by
    intro i j h
    simp only [pair,L,Prod.mk.injEq] at h
    exact Prod.ext h.1 (congrArg₂ (· + ·) h.2.1 h.2.2)
  rw [E_pair,E_pair μ Z W] at h₁
  change E μ W + C μ Z W + C μ T (Z ⊚ L) ≤ _
  linarith [C_mono μ T h₂]

theorem prod_cost {α : Type u} [Fintype α] (ha : TwoSidedAdmissible τ)
    (X Y : Dist G) (U : Tri G → G) (J : Tri G → α) :
    let μ := law X Y
    let V := l J ⊚ r J
    C μ (l U ⊚ r U) V = C (row X X) U J + C (row Y Y) U J ∧
    C μ (l U ⊚ r U) V = C μ (l U) V + C μ (r U) V ∧
    P τ μ (l U) V = P τ (row X X) U J ∧ P τ μ (r U) V = P τ (row Y Y) U J := by
  intro μ V
  have hp : C μ (l U ⊚ r U) V = C (row X X) U J + C (row Y Y) U J :=
    C_prod _ _ U U J J
  have hl : μ.map (l U ⊚ l J) = (row X X).map (U ⊚ J) := map_left _ _ (U ⊚ J)
  have hr : μ.map (r U ⊚ r J) = (row Y Y).map (U ⊚ J) := map_right _ _ (U ⊚ J)
  have h := hp
  rw [← C_map hl,← C_map hr] at h
  obtain ⟨h₁,h₂⟩ := split_info μ (l U) (r U) (l J) (r J) h
  refine ⟨hp,by rw [h]; exact congrArg₂ (· + ·) h₁.symm h₂.symm,?_,?_⟩
  · exact (P_same ha μ (l U) (L := V) (R := l J) (fun _ _ h => (Prod.mk.inj h).1) h₁).trans (P_map τ hl)
  · exact (P_same ha μ (r U) (L := V) (R := r J) (fun _ _ h => (Prod.mk.inj h).2) h₂).trans (P_map τ hr)

theorem coords (ht : HasTorsion 3 G) (ha : TwoSidedAdmissible τ) (X Y : Dist G) :
    let μ := law X Y
    let p := base τ X Y
    C μ (l B ⊚ r B) L = 2*(Ho X Y-H3 X Y) ∧
    C μ (l B ⊚ r B) L = C μ (l B) L + C μ (r B) L ∧
    (P τ μ (l B) L + P τ μ (r B) L)/2 ≤ p + middle X Y ∧
    C μ (l x ⊚ r x) F = 2*(3*meanH X Y-Ho X Y) ∧
    C μ (l x ⊚ r x) F = C μ (l x) F + C μ (r x) F ∧
    (P τ μ (l x) F + P τ μ (r x) F)/2 ≤ p + Ho X Y - 2*meanH X Y := by
  intro μ p
  obtain ⟨h₁,h₂,h₃,h₄⟩ := prod_cost ha X Y B A
  obtain ⟨h₅,h₆,h₇,h₈⟩ := prod_cost ha X Y x (B ⊚ A)
  refine ⟨?_,h₂,?_,?_,h₆,?_⟩
  · rw [C_eq,C_eq _ B A,C_eq _ B A] at h₁
    unfold L μ H3 Ho
    rw [C_eq]; linarith only [h₁]
  · unfold μ L p base middle H2 Hd meanH
    rw [h₃,h₄]
    linarith only [P_middle ha X,P_middle ha Y]
  · rw [C_last ht,C_last ht] at h₅
    unfold μ F meanH Ho
    linarith only [h₅]
  · unfold μ F p base meanH Ho
    rw [h₇,h₈]
    linarith only [P_last ht ha X,P_last ht ha Y]

theorem three_tests (ht : HasTorsion 3 G) (a : Extremal τ q X Y) :
    let μ := law X Y
    let k := D X Y
    let h := meanH X Y
    k - q*(H3 X Y-h) ≤ E μ W - H3 X Y ∧
    k - q*middle X Y ≤ C μ Z L - (Ho X Y-H3 X Y) ∧
    k - q*(Ho X Y-2*h) ≤ C μ T F - (3*h-Ho X Y) := by
  intro μ k h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := coords ht a.adm X Y
  have hc (U : Dist G) : cost τ ((row U U).map A) ≤ cost τ U + E (row U U) A - H U := by
    unfold E
    rw [row_A]
    linarith only [(abs_le.mp (cost_conv a.adm U (U.conv U))).2]
  refine ⟨?_,?_,?_⟩
  · have hh := a.test ((row X X).map A) ((row Y Y).map A)
    rw [show μ = law X Y from rfl,(row_sums X Y).1]
    unfold D at hh
    unfold k h H3 meanH E D
    have hx := mul_le_mul_of_nonneg_left (hc X) a.pos.le
    have hy := mul_le_mul_of_nonneg_left (hc Y) a.pos.le
    unfold E at hx hy
    linarith only [hh,hx,hy]
  · have hh := a.conditional μ (l B) (r B) L h₂
    rw [← h₂,h₁] at hh
    unfold base at h₃
    unfold k Z μ
    unfold μ at hh
    linarith only [hh,mul_le_mul_of_nonneg_left h₃ a.pos.le]
  · have hh := a.conditional μ (l x) (r x) F h₅
    rw [← h₅,h₄] at hh
    unfold base at h₆
    unfold k T μ h
    unfold μ at hh
    linarith only [hh,mul_le_mul_of_nonneg_left h₆ a.pos.le]

end
end PFRLogM.Ternary
