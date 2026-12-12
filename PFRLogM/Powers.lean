module

public import PFRLogM.Projection

@[expose] public section

namespace PFRLogM
noncomputable section

variable {G S T : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup S] [Fintype S]
  [AddCommGroup T] [Fintype T]
variable {τ : Dist G → ℝ} {q : ℝ} {X Y : Dist G}

theorem Extremal.swap (a : Extremal τ q X Y) : Extremal τ q Y X := by
  unfold Extremal D at *
  rw [Dist.conv_comm,add_comm (H Y),add_comm (cost τ Y)]
  exact a

theorem conv_zero (X : Dist G) : X.conv (Dist.dirac 0) = X := by
  rw [Dist.conv_dirac,Dist.translate_zero]

theorem conv_swap (U V X Y : Dist G) :
    (U.conv V).conv (X.conv Y) = (U.conv X).conv (V.conv Y) := by
  rw [Dist.conv_assoc,← Dist.conv_assoc V,Dist.conv_comm V X,Dist.conv_assoc,Dist.conv_assoc]

theorem sum_empty {ι : Type*} [Fintype ι] [DecidableEq ι] [IsEmpty ι] (Z : ι → Dist G) :
    Dist.sumPi Z = Dist.dirac 0 := by
  have he : (fun t : ι → G => ∑ i, t i) = (fun _ => (0:G)) := by ext; simp
  unfold Dist.sumPi
  rw [he]
  classical
  ext x
  by_cases h : 0 = x
  · subst x
    simpa [Dist.map_p,Dist.dirac_p] using (Dist.pi Z).sum_eq_one
  · simp [Dist.map_p,Dist.dirac_p,h,Ne.symm h]

theorem score_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (a : Extremal τ q X Y)
    (π : S →+ T) (R R' : Dist S) (f : ι → G →+ S) :
    score q π R R' ≤ score q π (R.conv (Dist.sumPi fun i => X.map (f i)))
      (R'.conv (Dist.sumPi fun i => Y.map (f i))) := by
  suffices ∀ (n : ℕ) (g : Fin n → G →+ S) (U V : Dist S),
      score q π U V ≤ score q π (U.conv (Dist.sumPi fun i => X.map (g i)))
        (V.conv (Dist.sumPi fun i => Y.map (g i))) by
    let e := (Fintype.equivFin ι).symm
    rw [← Dist.sumPi_equiv e (fun i => X.map (f i)), ← Dist.sumPi_equiv e (fun i => Y.map (f i))]
    exact this _ (fun i => f (e i)) R R'
  intro n
  induction n with
  | zero => intro g U V; rw [sum_empty,sum_empty,conv_zero,conv_zero]
  | succ n ih =>
    intro g U V
    rw [Dist.sumPi_fin_succ,Dist.sumPi_fin_succ,← Dist.conv_assoc,← Dist.conv_assoc]
    exact (score_push a π U V (g 0)).trans (ih (fun i => g i.succ) _ _)

def copies (X : Dist G) : ℕ → Dist G
  | 0 => Dist.dirac 0
  | n+1 => (copies X n).conv X

theorem copies_add (X : Dist G) (m n : ℕ) :
    copies X (m+n) = (copies X m).conv (copies X n) := by
  induction n with
  | zero => simp [copies,conv_zero]
  | succ n ih => rw [Nat.add_succ,copies,ih,Dist.conv_assoc,← copies]

theorem copies_one (X : Dist G) : copies X 1 = X := by
  rw [copies,copies,Dist.conv_comm,conv_zero]

theorem copies_conv (X Y : Dist G) (n : ℕ) :
    copies (X.conv Y) n = (copies X n).conv (copies Y n) := by
  induction n with
  | zero => simp [copies,conv_zero]
  | succ n ih => rw [copies,ih,conv_swap,← copies,← copies]

theorem score_pair (a : Extremal τ q X Y) (R R' : Dist G) :
    score q (AddMonoidHom.id G) R R' ≤
    score q (AddMonoidHom.id G) (R.conv X) (R'.conv Y) := by
  have h := score_push a (AddMonoidHom.id G) R R' (AddMonoidHom.id G)
  change _ ≤ score _ _ (R.conv (X.map id)) (R'.conv (Y.map id)) at h
  rwa [Dist.map_id,Dist.map_id] at h

theorem score_copies (a : Extremal τ q X Y) (n : ℕ) (hn : 1 ≤ n) :
    let N := copies (X.conv Y) n
    D N N ≤ D X Y + q * (H N - meanH X Y) := by
  intro N
  let π := AddMonoidHom.id G
  have he : score q π X Y ≤ score q π N N := by
    unfold N
    clear N
    induction n, hn using Nat.le_induction with
    | base =>
      rw [copies_one]
      have h := score_pair a.swap X Y
      rwa [Dist.conv_comm Y X] at h
    | succ n _ ih =>
      let Z := copies (X.conv Y) n
      have hh := (score_pair a Z Z).trans (score_pair a.swap (Z.conv X) (Z.conv Y))
      rw [Dist.conv_assoc,Dist.conv_assoc,Dist.conv_comm Y X] at hh
      exact ih.trans hh
  unfold π at he
  rw [score_id,score_id,show meanH N N = H N by unfold meanH; ring] at he
  linarith

theorem D_nonneg (X Y : Dist G) : 0 ≤ D X Y := by rw [D_eq]; exact ruzsaDist_nonneg _ _

theorem long_noise (a : Extremal τ q X Y) (L : ℕ) {K : ℝ}
    (hK : 0 ≤ K) (hk : D X Y + q*((2*(L:ℝ)+1)*K) ≤ K) :
    let N := copies (X.conv Y) (2^(2*L))
    H N ≤ meanH X Y + (2*(L:ℝ)+1)*K ∧ D N N ≤ K := by
  have hq := a.pos.le
  have aux (i : ℕ) (hi : i ≤ 2*L) :
      H (copies (X.conv Y) (2^i)) ≤ meanH X Y + ((i:ℝ)+1)*K := by
    induction i with
    | zero =>
      rw [pow_zero,copies_one]
      have h := mul_nonneg hq (show 0 ≤ (2*(L:ℝ)+1)*K by positivity)
      unfold meanH
      unfold D at hk
      push_cast
      linarith
    | succ i ih =>
      specialize ih (by omega)
      let M := copies (X.conv Y) (2^i)
      have hi' : (i:ℝ) ≤ 2*(L:ℝ) := by exact_mod_cast (show i ≤ 2*L by omega)
      have h' : H M - meanH X Y ≤ (2*(L:ℝ)+1)*K :=
        (sub_le_iff_le_add'.mpr ih).trans (mul_le_mul_of_nonneg_right (by linarith) hK)
      have hs : D M M ≤ D X Y + q * (H M - meanH X Y) :=
        score_copies a _ (Nat.one_le_pow _ _ (by decide))
      have hb : D M M ≤ K := by linarith [mul_le_mul_of_nonneg_left h' hq]
      rw [pow_succ,mul_two,copies_add]
      change H (M.conv M) ≤ _
      change H M ≤ _ at ih
      unfold D at hb
      push_cast
      linarith
  intro N
  have ht := aux (2*L) le_rfl
  push_cast at ht
  change H N ≤ _ at ht
  refine ⟨ht,?_⟩
  have hs : D N N ≤ D X Y + q * (H N - meanH X Y) :=
    score_copies a _ (Nat.one_le_pow _ _ (by decide))
  linarith [mul_le_mul_of_nonneg_left ht hq]

end
end PFRLogM
