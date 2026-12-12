module

public import PFRLogM.Powers

@[expose] public section

/-!
The recursion separates the low bit from the remaining digits. An independent
noise law masks the low bit. Pushing the other mask through doubling costs no
extra information, including when doubling has a nontrivial kernel.
-/

namespace PFRLogM
noncomputable section

variable {G S T : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup S] [Fintype S]
  [AddCommGroup T] [Fintype T]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def weighted (X : Dist G) (f : ι → G →+ S) := Dist.sumPi fun i => X.map (f i)

theorem weighted_map (X : Dist G) (f : ι → G →+ S) (π : S →+ T) :
    (weighted X f).map π = weighted X (fun i => π.comp (f i)) := by
  unfold weighted
  rw [Dist.sumPi_map_hom]
  simp_rw [Dist.map_comp]
  rfl

theorem weighted_split (X : Dist G) (f : ι → G →+ S) (i : ι) :
    weighted X f = (X.map (f i)).conv (weighted X fun j : {j // j ≠ i} => f j.val) :=
  Dist.sumPi_single_conv _ i

theorem sumPi_const (ι : Type*) [Fintype ι] [DecidableEq ι] (X : Dist G) :
    Dist.sumPi (fun _ : ι => X) = copies X (Fintype.card ι) := by
  rw [← Dist.sumPi_equiv (Fintype.equivFin ι).symm (fun _ => X)]
  suffices ∀ n : ℕ, Dist.sumPi (fun _ : Fin n => X) = copies X n from this _
  intro n
  induction n with
  | zero => rw [sum_empty,copies]
  | succ n ih => rw [Dist.sumPi_fin_succ,ih,Dist.conv_comm,← copies]

def scale (n : ℕ) : G →+ G :=
  ⟨⟨fun x => n • x, smul_zero _⟩, fun x y => smul_add _ x y⟩

def digits (X : Dist G) (c : ι → ℕ) := weighted X fun i => scale (c i)

theorem digit_complete (X : Dist G) (c : ι → ℕ) (hc : ∀ i, c i < 2)
    (n : ℕ) (hn : Fintype.card ι ≤ n) :
    ∃ Z, copies X n = (digits X c).conv Z := by
  let I := {i // c i = 1}
  let J := {i // ¬ c i = 1}
  have hI : Fintype.card I ≤ n := (Fintype.card_subtype_le _).trans hn
  have he : digits X c = copies X (Fintype.card I) := by
    unfold digits weighted
    rw [Dist.sumPi_split (fun i => c i = 1)]
    have hi (i : I) : X.map (scale (c i.val)) = X := by
      rw [i.property]
      exact (congrArg X.map (show (scale 1 : G →+ G).toFun = id by funext x; exact one_smul ℕ x)).trans X.map_id
    have hj (i : J) : X.map (scale (c i.val)) = Dist.dirac 0 := by
      have hh := i.property
      rw [show c i.val = 0 by have := hc i.val; omega]
      ext x
      by_cases hx : 0 = x
      · subst x
        simp [scale,Dist.map_p,Dist.dirac_p,X.sum_eq_one]
      · simp [scale,Dist.map_p,Dist.dirac_p,hx,Ne.symm hx]
    simp_rw [hi,hj]
    rw [sumPi_const,sumPi_const]
    have hz (m : ℕ) : copies (Dist.dirac (0:G)) m = Dist.dirac 0 := by
      induction m with
      | zero => rfl
      | succ m ih => rw [copies,conv_zero,ih]
    rw [hz,conv_zero]
  exact ⟨copies X (n-Fintype.card I),by rw [he,← copies_add,Nat.add_sub_of_le hI]⟩

theorem conv_proj (X Y : Dist (G × G)) :
    H (X.conv Y) ≤ H ((X.map Prod.fst).conv (Y.map Prod.fst)) +
      H ((X.map Prod.snd).conv (Y.map Prod.snd)) := by
  have h := H_le_fst_add_snd (X.conv Y)
  rw [← Dist.map_fst_eq_fst,← Dist.map_snd_eq_snd] at h
  change _ ≤ H ((X.conv Y).map (AddMonoidHom.fst G G)) + H ((X.conv Y).map (AddMonoidHom.snd G G)) at h
  rw [Dist.conv_map_hom,Dist.conv_map_hom] at h
  exact h

theorem mask_pair (X : Dist (G × G)) (N M : Dist G) (φ : G × G →+ G) :
    H (((N.prod M).map φ).conv (X.map φ)) - H ((N.prod M).map φ) ≤
    (H (N.conv (X.map Prod.fst))-H N) + (H (M.conv (X.map Prod.snd))-H M) := by
  have h := hom_sum_contraction φ (N.prod M) X
  rw [Dist.conv_map_hom,H_prod] at h
  have hu := conv_proj (N.prod M) X
  rw [Dist.map_fst_eq_fst,Dist.map_snd_eq_snd,Dist.prod_fst,Dist.prod_snd] at hu
  linarith

theorem double_noise (N : Dist G) :
    H (N.conv (N.map (scale 2))) - H N ≤ 4 * D N N := by
  let μ := (N.prod N).map (fun p => (p.1+p.2,-p.2))
  have hr := ruzsa_submodularity μ N.neg
  have hL : μ.map (fun p => p.1-p.2) = N.conv (N.map (scale 2)) := by
    unfold μ Dist.conv
    rw [Dist.map_comp]
    conv_rhs => lhs; lhs; rw [← Dist.map_id N]
    rw [← Dist.prod_map,Dist.map_comp]
    congr 1
    funext p
    simp [scale,two_smul,add_assoc]
  have proj (f : G × G → G) :
      (μ.prod N.neg).map (fun p => f p.1 - p.2) = (μ.map f).conv N := by
    calc _ = ((μ.prod N.neg).map (fun p => (f p.1,id p.2))).map (fun p => p.1-p.2) := by
              rw [Dist.map_comp]; rfl
         _ = _ := by
              rw [Dist.prod_map,Dist.map_id]
              exact (Dist.sub_eq_conv_neg _ _).trans (by rw [Dist.neg_neg])
  have h₁ : μ.map Prod.fst = N.conv N := by unfold μ; rw [Dist.map_comp]; rfl
  have h₂ : μ.map Prod.snd = N.neg := by
    unfold μ
    rw [Dist.map_comp]
    exact map_right N N Neg.neg
  rw [hL,H_neg,proj Prod.fst,proj Prod.snd,h₁,h₂,Dist.conv_comm N.neg,← Dist.sub_eq_conv_neg] at hr
  have h := ruzsaDist_self_le_two_self_neg N
  rw [ruzsaDist_self_eq,ruzsaDist_self_neg_eq] at h
  unfold D
  linarith [kvm_three N N N]

theorem grow_noise (N Z : Dist G) :
    H (N.conv ((N.conv Z).map (scale 2))) - H (N.conv Z) ≤ 4 * D N N := by
  have hh := hom_sum_contraction (scale 2) N Z
  rw [Dist.conv_map_hom] at hh ⊢
  have hk := kvm_three (N.map (scale 2)) N (Z.map (scale 2))
  rw [Dist.conv_comm _ N,Dist.conv_assoc] at hk
  linarith [double_noise N]

theorem binary_masks (X N : Dist G) {K : ℝ} (hd : D N N ≤ K)
    (hbit : ∀ c : ι → ℕ, (∀ i, c i < 2) → H (N.conv (digits X c)) - H N ≤ K)
    (L : ℕ) (hl : 1 ≤ L) (c : ι → ℕ) (hc : ∀ i, c i < 2^L) :
    ∃ Z, H (N.conv Z) ≤ H N + 4*((L:ℝ)-1)*K ∧
      H ((N.conv Z).conv (digits X c)) - H (N.conv Z) ≤ (L:ℝ)*K := by
  induction L,hl using Nat.le_induction generalizing c with
  | base =>
    exact ⟨Dist.dirac 0,by simp [conv_zero],by simpa [conv_zero] using hbit c (by simpa using hc)⟩
  | succ L _ ih =>
    let u : ι → ℕ := fun i => c i % 2
    let v : ι → ℕ := fun i => c i / 2
    obtain ⟨Z,hZ,hv⟩ := ih v (fun i => Nat.div_lt_of_lt_mul (by
      rw [mul_comm,← pow_succ]; exact hc i))
    let M := N.conv Z
    let f : ι → G →+ G × G := fun i => (scale (u i)).prod (scale (v i))
    let φ := (AddMonoidHom.fst G G) + (scale 2).comp (AddMonoidHom.snd G G)
    have h := mask_pair (weighted X f) N M φ
    have he : (weighted X f).map φ = digits X c := by
      rw [weighted_map]
      unfold digits
      congr 1
      funext i
      ext x
      change u i • x + (2:ℕ) • (v i • x) = c i • x
      rw [← mul_smul,← add_smul,Nat.mod_add_div]
    have h₁ : (weighted X f).map Prod.fst = digits X u := weighted_map X f (AddMonoidHom.fst G G)
    have h₂ : (weighted X f).map Prod.snd = digits X v := weighted_map X f (AddMonoidHom.snd G G)
    have hn : (N.prod M).map φ = N.conv (M.map (scale 2)) := (push_map N M (scale 2))
    rw [he,h₁,h₂,hn] at h
    refine ⟨M.map (scale 2),?_,?_⟩
    · unfold M
      push_cast
      linarith [grow_noise N Z]
    · change H (M.conv (digits X v)) - H M ≤ _ at hv
      push_cast
      linarith only [h,hv,hbit u (fun i => Nat.mod_lt _ (by decide))]

theorem digit_masking (X N : Dist G) {K : ℝ} (hd : D N N ≤ K)
    {n : ℕ} (hn : Fintype.card ι ≤ n) (hN : ∃ Z, N = (copies X n).conv Z)
    (L : ℕ) (hl : 1 ≤ L) (c : ι → ℕ) (hc : ∀ i, c i < 2^L) :
    H (digits X c) ≤ H N + (5*(L:ℝ)-4)*K := by
  have hbit (b : ι → ℕ) (hb : ∀ i, b i < 2) : H (N.conv (digits X b)) - H N ≤ K := by
    obtain ⟨Z,hZ⟩ := digit_complete X b hb n hn
    obtain ⟨T,hT⟩ := hN
    rw [hZ,Dist.conv_assoc] at hT
    have he : (N.conv (digits X b)).conv (Z.conv T) = N.conv N := by
      rw [Dist.conv_assoc,← hT]
    have hh := H_le_H_conv_left (N.conv (digits X b)) (Z.conv T)
    rw [he] at hh
    unfold D at hd
    linarith
  obtain ⟨Z,h₁,h₂⟩ := binary_masks X N hd hbit L hl c hc
  linarith [H_le_H_conv_right (N.conv Z) (digits X c)]

end
end PFRLogM
