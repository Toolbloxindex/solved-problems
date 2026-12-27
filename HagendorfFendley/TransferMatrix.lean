module

public import HagendorfFendley.SpinChain

/-!
# Eight-Vertex Transfer Matrix, Local 8x8 Divergence Identity, and Intertwiner

This module defines Baxter's four-parameter eight-vertex $R$-matrix `rEntry a b c d`, the
monodromy matrix $R_{0,0} R_{0,1} \cdots R_{0,N-1}$, the auxiliary-trace transfer matrix
$\mathcal{T}_N(a, b, c, d)$, and the parity-odd intertwiner
$\mathcal{A}_N(a, b, c, d) = \mathcal{T}_N(a, b, c, d) - P_N \mathcal{T}_N(a, b, c, d) P_N$.

It proves:
1. Exact equivalence between the auxiliary $2 \times 2$ trace definition of $\mathcal{T}_N$ and
   the cyclic auxiliary-path sum.
2. Kernel-checked exact $8 \times 8$ local polynomial divergence identity over any commutative
   ring `R` (all 64 entries verified algebraically).
3. Sutherland's commutation $[H_N(\Phi(a,b,c,d)), \mathcal{T}_N(a,b,c,d)] = 0$ for all $N \ge 2$
   by cyclic telescoping.
4. Translation and spin-parity commutation of $\mathcal{T}_N$ and $\mathcal{A}_N$, parity
   anticommutation $P_N \mathcal{A}_N = -\mathcal{A}_N P_N$, invariance $\mathcal{A}_N(V_{N,s}^-)
   \subseteq V_{N,s}^+$, and the restricted intertwining identity $H^+ X = X H^-$.
-/

@[expose] public section

namespace HagendorfFendley

open Matrix BigOperators

/-! ### 1. Baxter's Eight-Vertex R-Matrix and Auxiliary-Trace Transfer Matrix -/

/-- Entry `⟨aOut, sOut | R(a, b, c, d) | aIn, sIn⟩` of Baxter's eight-vertex $R$-matrix. -/
def rEntry {R : Type*} [Ring R] (a b c d : R) (aOut sOut aIn sIn : Bool) : R :=
  match aOut, sOut, aIn, sIn with
  | false, false, false, false => a
  | true,  true,  true,  true  => a
  | false, true,  false, true  => b
  | true,  false, true,  false => b
  | false, true,  true,  false => c
  | true,  false, false, true  => c
  | false, false, true,  true  => d
  | true,  true,  false, false => d
  | _,     _,     _,     _     => 0

lemma rEntry_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (a b c d : R)
    (aOut sOut aIn sIn : Bool) :
    f (rEntry a b c d aOut sOut aIn sIn) = rEntry (f a) (f b) (f c) (f d) aOut sOut aIn sIn := by
  cases aOut <;> cases sOut <;> cases aIn <;> cases sIn <;> simp [rEntry]

lemma rEntry_parity_eq_zero {R : Type*} [Ring R] (a b c d : R)
    (aOut sOut aIn sIn : Bool) (h : xor aOut sOut ≠ xor aIn sIn) :
    rEntry a b c d aOut sOut aIn sIn = 0 := by
  cases aOut <;> cases sOut <;> cases aIn <;> cases sIn <;> simp_all [rEntry]

/-- Single-site eight-vertex operator $R_{0,j}(a,b,c,d)$ on $\mathbb{C}^2_0 \otimes \mathcal{H}_N$. -/
def vertexMat {R : Type*} [Ring R] (N : ℕ) (a b c d : R) (j : Fin N) :
    Matrix (Bool × Config N) (Bool × Config N) R :=
  Matrix.of fun ⟨aOut, σ⟩ ⟨aIn, τ⟩ =>
    if ∀ l : Fin N, l ≠ j → σ l = τ l then rEntry a b c d aOut (σ j) aIn (τ j) else 0

/-- Partial monodromy product $R_{0,0} R_{0,1} \cdots R_{0,k-1}$ for `k ≤ N`. -/
def monodromyPrefix {R : Type*} [Ring R] (N : ℕ) (a b c d : R) :
    (k : ℕ) → k ≤ N → Matrix (Bool × Config N) (Bool × Config N) R
  | 0, _ => 1
  | k + 1, hk =>
    monodromyPrefix N a b c d k (Nat.le_of_succ_le hk) *
      vertexMat N a b c d ⟨k, hk⟩

/-- Full monodromy matrix $R_{0,0} R_{0,1} \cdots R_{0,N-1}$ on auxiliary times physical space. -/
def monodromyMatrix {R : Type*} [Ring R] (N : ℕ) (a b c d : R) :
    Matrix (Bool × Config N) (Bool × Config N) R :=
  monodromyPrefix N a b c d N (le_refl N)

/-- Row-to-row eight-vertex transfer matrix $\mathcal{T}_N(a, b, c, d) = \operatorname{Tr}_0
(R_{0,0} \cdots R_{0,N-1})$. -/
def transferMatrix {R : Type*} [Ring R] (N : ℕ) (a b c d : R) :
    Matrix (Config N) (Config N) R :=
  Matrix.of fun σ τ => ∑ a0 : Bool, monodromyMatrix N a b c d (a0, σ) (a0, τ)

/-- Exact path-sum expansion of the prefix monodromy product `monodromyPrefix`. -/
lemma monodromyPrefix_apply {R : Type*} [CommRing R] (N : ℕ) (a b c d : R)
    (k : ℕ) (hk : k ≤ N) (a0 aEnd : Bool) (σ τ : Config N) :
    monodromyPrefix N a b c d k hk (a0, σ) (aEnd, τ) =
      if ∀ l : Fin N, k ≤ l.val → σ l = τ l then
        ∑ α : Fin (k + 1) → Bool,
          if α 0 = a0 ∧ α (Fin.last k) = aEnd then
            ∏ j : Fin k,
              rEntry a b c d (α j.castSucc) (σ ⟨j.val, by omega⟩)
                             (α j.succ) (τ ⟨j.val, by omega⟩)
          else 0
      else 0 := by
  induction k generalizing aEnd τ with
  | zero =>
    simp only [monodromyPrefix, Matrix.one_apply, Prod.mk.injEq, Nat.zero_le, forall_const,
      Finset.univ_eq_empty, Finset.prod_empty, Fin.last_zero]
    by_cases hστ : σ = τ
    · subst hστ
      have hall : ∀ l : Fin N, σ l = σ l := fun _ => rfl
      rw [ite_eq_left hall]
      simp only [and_true]
      rw [Finset.sum_eq_single (fun _ : Fin 1 => a0)]
      · simp
      · intro α _ hα
        have hne : α 0 ≠ a0 := fun h => hα (by ext i; rw [Fin.eq_zero i, h])
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hnot : ¬ ∀ l : Fin N, σ l = τ l := fun h => hστ (funext h)
      simp [hστ, hnot]
  | succ k ih =>
    simp only [monodromyPrefix, Matrix.mul_apply, Fintype.sum_prod_type, vertexMat, Matrix.of_apply]
    -- Define the unique intermediate physical configuration `ρMid`.
    let ρMid : Config N := fun l => if l = ⟨k, hk⟩ then σ ⟨k, hk⟩ else τ l
    have hsum_ρ : ∀ aMid : Bool,
        ∑ ρ : Config N,
          monodromyPrefix N a b c d k (Nat.le_of_succ_le hk) (a0, σ) (aMid, ρ) *
            (if ∀ l : Fin N, l ≠ ⟨k, hk⟩ → ρ l = τ l then
              rEntry a b c d aMid (ρ ⟨k, hk⟩) aEnd (τ ⟨k, hk⟩) else 0) =
        if ∀ l : Fin N, k + 1 ≤ l.val → σ l = τ l then
          monodromyPrefix N a b c d k (Nat.le_of_succ_le hk) (a0, σ) (aMid, ρMid) *
            rEntry a b c d aMid (σ ⟨k, hk⟩) aEnd (τ ⟨k, hk⟩)
        else 0 := by
      intro aMid
      by_cases htail : ∀ l : Fin N, k + 1 ≤ l.val → σ l = τ l
      · rw [ite_eq_left htail]
        rw [Finset.sum_eq_single ρMid]
        · have hne : ∀ l : Fin N, l ≠ ⟨k, hk⟩ → ρMid l = τ l := by
            intro l hl; simp [ρMid, hl]
          rw [ite_eq_left hne]
          simp [ρMid]
        · intro ρ _ hρ
          by_cases h1 : ∀ l : Fin N, l ≠ ⟨k, hk⟩ → ρ l = τ l
          · have h2 : ¬ ∀ l : Fin N, k ≤ l.val → σ l = ρ l := by
              intro hall
              apply hρ
              ext l
              by_cases hlk : l = ⟨k, hk⟩
              · subst hlk; simp only [ρMid, ↓reduceIte]; exact (hall ⟨k, hk⟩ (le_refl k)).symm
              · simp only [ρMid, hlk, ↓reduceIte]; exact h1 l hlk
            rw [ih (Nat.le_of_succ_le hk) aMid ρ, ite_eq_right h2, zero_mul]
          · rw [ite_eq_right h1, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right htail]
        apply Finset.sum_eq_zero
        intro ρ _
        by_cases h1 : ∀ l : Fin N, l ≠ ⟨k, hk⟩ → ρ l = τ l
        · have h2 : ¬ ∀ l : Fin N, k ≤ l.val → σ l = ρ l := by
            intro hall
            apply htail
            intro l hl
            have hne : l ≠ ⟨k, hk⟩ := fun h => by
              have hval : l.val = k := congr_arg Fin.val h
              omega
            exact (hall l (by omega)).trans (h1 l hne)
          rw [ih (Nat.le_of_succ_le hk) aMid ρ, ite_eq_right h2, zero_mul]
        · rw [ite_eq_right h1, mul_zero]
    simp_rw [hsum_ρ]
    by_cases htail : ∀ l : Fin N, k + 1 ≤ l.val → σ l = τ l
    · rw [ite_eq_left htail]
      simp_rw [ite_eq_left htail]
      have hρMid_ge : ∀ l : Fin N, k ≤ l.val → σ l = ρMid l := by
        intro l hl
        by_cases hlk : l = ⟨k, hk⟩
        · subst hlk; simp [ρMid]
        · simp only [ρMid, hlk, ↓reduceIte]
          apply htail l
          have : l.val ≠ k := fun h => hlk (Fin.ext h)
          omega
      have hρMid_lt : ∀ j : Fin k, ρMid ⟨j.val, by omega⟩ = τ ⟨j.val, by omega⟩ := by
        intro j
        have hne : (⟨j.val, by omega⟩ : Fin N) ≠ ⟨k, hk⟩ := fun h => by
          have := congr_arg Fin.val h; exact Nat.ne_of_lt j.isLt this
        simp [ρMid, hne]
      simp_rw [ih (Nat.le_of_succ_le hk) _ ρMid, ite_eq_left hρMid_ge, hρMid_lt, Finset.sum_mul]
      -- Combine `(aMid, α)` into `α' : Fin (k + 2) → Bool` via `Fin.snoc α aEnd`.
      let e : (Fin (k + 1) → Bool) × Bool ≃ (Fin (k + 2) → Bool) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun β => (Fin.init β, β (Fin.last (k + 1)))
          left_inv := fun ⟨α, bAux⟩ => by
            ext i
            · exact @Fin.snoc_castSucc _ (fun _ => Bool) bAux α i
            · exact @Fin.snoc_last _ (fun _ => Bool) bAux α
          right_inv := fun β => by
            ext i
            refine Fin.lastCases ?_ ?_ i
            · exact @Fin.snoc_last _ (fun _ => Bool) (β (Fin.last (k + 1))) (Fin.init β)
            · intro j; exact @Fin.snoc_castSucc _ (fun _ => Bool) (β (Fin.last (k + 1))) (Fin.init β) j }
      have hstep :
          ∑ aMid : Bool, ∑ α : Fin (k + 1) → Bool,
            (if α 0 = a0 ∧ α (Fin.last k) = aMid then
              ∏ j : Fin k,
                rEntry a b c d (α j.castSucc) (σ ⟨j.val, by omega⟩)
                               (α j.succ) (τ ⟨j.val, by omega⟩)
            else 0) * rEntry a b c d aMid (σ ⟨k, hk⟩) aEnd (τ ⟨k, hk⟩) =
          ∑ α : Fin (k + 1) → Bool,
            if α 0 = a0 then
              (∏ j : Fin k,
                rEntry a b c d (α j.castSucc) (σ ⟨j.val, by omega⟩)
                               (α j.succ) (τ ⟨j.val, by omega⟩)) *
              rEntry a b c d (α (Fin.last k)) (σ ⟨k, hk⟩) aEnd (τ ⟨k, hk⟩)
            else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro α _
        rw [Finset.sum_eq_single (α (Fin.last k))]
        · by_cases h0 : α 0 = a0 <;> simp [h0]
        · intro bAux _ hb
          have hne : ¬ (α 0 = a0 ∧ α (Fin.last k) = bAux) := fun h => hb h.2.symm
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hstep]
      symm
      rw [← Fintype.sum_equiv e (fun p =>
          if e p 0 = a0 ∧ e p (Fin.last (k + 1)) = aEnd then
            ∏ j : Fin (k + 1),
              rEntry a b c d (e p j.castSucc) (σ ⟨j.val, by omega⟩)
                             (e p j.succ) (τ ⟨j.val, by omega⟩)
          else 0) _ (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro α _
      rw [Finset.sum_eq_single aEnd]
      · have h0 : e (α, aEnd) 0 = α 0 :=
          @Fin.snoc_castSucc _ (fun _ => Bool) aEnd α 0
        have hlast : e (α, aEnd) (Fin.last (k + 1)) = aEnd :=
          @Fin.snoc_last _ (fun _ => Bool) aEnd α
        rw [h0, hlast]
        simp only [and_true]
        split_ifs with ha0
        · rw [Fin.prod_univ_castSucc]
          congr 1
          · apply Finset.prod_congr rfl
            intro j _
            have hc1 : e (α, aEnd) j.castSucc.castSucc = α j.castSucc :=
              @Fin.snoc_castSucc _ (fun _ => Bool) aEnd α j.castSucc
            have hc2 : e (α, aEnd) j.castSucc.succ = α j.succ := by
              have hsucc : j.castSucc.succ = j.succ.castSucc := rfl
              rw [hsucc]
              exact @Fin.snoc_castSucc _ (fun _ => Bool) aEnd α j.succ
            rw [hc1, hc2]
            simp only [Fin.val_castSucc]
          · have hc1 : e (α, aEnd) (Fin.last k).castSucc = α (Fin.last k) :=
              @Fin.snoc_castSucc _ (fun _ => Bool) aEnd α (Fin.last k)
            have hc2 : e (α, aEnd) (Fin.last k).succ = aEnd := by
              have hsucc : (Fin.last k).succ = Fin.last (k + 1) := Fin.succ_last k
              rw [hsucc]
              exact @Fin.snoc_last _ (fun _ => Bool) aEnd α
            rw [hc1, hc2]
            simp only [Fin.val_last]
        · rfl
      · intro bAux _ hb
        have hlast : e (α, bAux) (Fin.last (k + 1)) = bAux :=
          @Fin.snoc_last _ (fun _ => Bool) bAux α
        rw [hlast]
        simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right htail]
      simp_rw [ite_eq_right htail]
      simp

/-- Cyclic auxiliary-path sum formula for the eight-vertex transfer matrix. -/
theorem transferMatrix_apply_cyclic {R : Type*} [CommRing R] (N : ℕ) [NeZero N] (a b c d : R)
    (σ τ : Config N) :
    transferMatrix N a b c d σ τ =
      ∑ α : Config N, ∏ j : Fin N, rEntry a b c d (α j) (σ j) (α (j + 1)) (τ j) := by
  simp only [transferMatrix, Matrix.of_apply, monodromyMatrix, monodromyPrefix_apply]
  have htriv : ∀ l : Fin N, N ≤ l.val → σ l = τ l := fun l hl => absurd hl (not_le_of_gt l.isLt)
  simp_rw [ite_eq_left htriv]
  let e : (Fin N → Bool) × Bool ≃ (Fin (N + 1) → Bool) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun β => (Fin.init β, β (Fin.last N))
      left_inv := fun ⟨α, bAux⟩ => by
        ext i
        · exact @Fin.snoc_castSucc _ (fun _ => Bool) bAux α i
        · exact @Fin.snoc_last _ (fun _ => Bool) bAux α
      right_inv := fun β => by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · exact @Fin.snoc_last _ (fun _ => Bool) (β (Fin.last N)) (Fin.init β)
        · intro j; exact @Fin.snoc_castSucc _ (fun _ => Bool) (β (Fin.last N)) (Fin.init β) j }
  have hrew : ∀ a0 : Bool,
      (∑ α : Fin (N + 1) → Bool,
        if α 0 = a0 ∧ α (Fin.last N) = a0 then
          ∏ j : Fin N, rEntry a b c d (α j.castSucc) (σ ⟨j.val, j.isLt⟩)
                                      (α j.succ) (τ ⟨j.val, j.isLt⟩)
        else 0) =
      ∑ β : Config N,
        if β 0 = a0 then
          ∏ j : Fin N, rEntry a b c d (β j) (σ j) (β (j + 1)) (τ j)
        else 0 := by
    intro a0
    rw [← Fintype.sum_equiv e (fun p =>
        if e p 0 = a0 ∧ e p (Fin.last N) = a0 then
          ∏ j : Fin N, rEntry a b c d (e p j.castSucc) (σ j) (e p j.succ) (τ j)
        else 0) _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro β _
    rw [Finset.sum_eq_single a0]
    · have h0 : e (β, a0) 0 = β 0 := by
        have hNpos : 0 < N := NeZero.pos N
        have hz : (0 : Fin (N + 1)) = (⟨0, hNpos⟩ : Fin N).castSucc := rfl
        rw [hz]
        exact @Fin.snoc_castSucc _ (fun _ => Bool) a0 β ⟨0, hNpos⟩
      have hlast : e (β, a0) (Fin.last N) = a0 :=
        @Fin.snoc_last _ (fun _ => Bool) a0 β
      rw [h0, hlast]
      simp only [and_true]
      split_ifs with hβ0
      · apply Finset.prod_congr rfl
        intro j _
        have hc1 : e (β, a0) j.castSucc = β j :=
          @Fin.snoc_castSucc _ (fun _ => Bool) a0 β j
        have hc2 : e (β, a0) j.succ = β (j + 1) := by
          by_cases hlastj : j.val + 1 = N
          · have hjs : j.succ = Fin.last N := Fin.ext hlastj
            have hj1 : j + 1 = (0 : Fin N) := by
              ext
              simp only [Fin.val_add, Fin.val_one', Fin.val_zero]
              by_cases hN : N = 1
              · subst hN; simp
              · have hgt : 1 < N := by have := NeZero.pos N; omega
                rw [Nat.mod_eq_of_lt hgt, hlastj, Nat.mod_self]
            rw [hjs, hlast, hj1, hβ0]
          · have hlt : j.val + 1 < N := by have := j.isLt; omega
            have hjs : j.succ = (⟨j.val + 1, hlt⟩ : Fin N).castSucc := rfl
            have hj1 : j + 1 = ⟨j.val + 1, hlt⟩ := by
              ext
              have hgt : 1 < N := by omega
              simp [Fin.val_add, Nat.mod_eq_of_lt hgt, Nat.mod_eq_of_lt hlt]
            rw [hjs, hj1]
            exact @Fin.snoc_castSucc _ (fun _ => Bool) a0 β ⟨j.val + 1, hlt⟩
        rw [hc1, hc2]
      · rfl
    · intro bAux _ hb
      have hlast : e (β, bAux) (Fin.last N) = bAux :=
        @Fin.snoc_last _ (fun _ => Bool) bAux β
      rw [hlast]
      simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hrew]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro β _
  rw [Finset.sum_eq_single (β 0)]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma transferMatrix_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (N : ℕ) [NeZero N] (a b c d : R) :
    (transferMatrix N a b c d).map f = transferMatrix N (f a) (f b) (f c) (f d) := by
  ext σ τ
  simp only [Matrix.map_apply, transferMatrix_apply_cyclic, map_sum, map_prod, rEntry_map]

/-! ### 2. Exact 8x8 Local Polynomial Divergence Identity -/

/-- Two-site raw XYZ bond entry `⟨s1Out, s2Out | J_x XX + J_y YY + J_z ZZ | s1In, s2In⟩`. -/
def bondRawEntry {R : Type*} [CommRing R] (Jx Jy Jz : R)
    (s1Out s2Out s1In s2In : Bool) : R :=
  (if s1Out = !s1In ∧ s2Out = !s2In then Jx else 0) -
  (if s1Out = !s1In ∧ s2Out = !s2In then Jy * paritySign R s1In * paritySign R s2In else 0) +
  (if s1Out = s1In ∧ s2Out = s2In then Jz * paritySign R s1In * paritySign R s2In else 0)

/-- Unscaled eight-vertex coupling map $\Phi_{\mathrm{raw}}(a,b,c,d) = (2(ab+cd), 2(ab-cd),
a^2 + b^2 - c^2 - d^2)$. -/
def phiRaw {R : Type*} [CommRing R] (a b c d : R) : R × R × R :=
  (2 * (a * b + c * d), 2 * (a * b - c * d), a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2)

/-- Hagendorf-Fendley coupling map $\Phi(a,b,c,d) = (ab+cd, ab-cd, \frac{a^2+b^2-c^2-d^2}{2})$. -/
def phiCoupling {R : Type*} [CommRing R] [Algebra ℚ R] (a b c d : R) : R × R × R :=
  (a * b + c * d, a * b - c * d,
    algebraMap ℚ R (1 / 2 : ℚ) * (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2))

/-- Local divergence derivative weight matrix $R''(a,b,c,d)$ over any commutative ring `R`. -/
def rDerivRaw {R : Type*} [CommRing R] (a b c d : R) (aOut sOut aIn sIn : Bool) : R :=
  rEntry (2 * a * (c ^ 2 - d ^ 2)) (-(2 * b * (c ^ 2 - d ^ 2)))
         (2 * c * (a ^ 2 - b ^ 2)) (-(2 * d * (a ^ 2 - b ^ 2)))
         aOut sOut aIn sIn

lemma rEntry_not {R : Type*} [Ring R] (a b c d : R) (aOut sOut aIn sIn : Bool) :
    rEntry a b c d (!aOut) (!sOut) (!aIn) (!sIn) = rEntry a b c d aOut sOut aIn sIn := by
  cases aOut <;> cases sOut <;> cases aIn <;> cases sIn <;> rfl

lemma rDerivRaw_not {R : Type*} [CommRing R] (a b c d : R) (aOut sOut aIn sIn : Bool) :
    rDerivRaw a b c d (!aOut) (!sOut) (!aIn) (!sIn) = rDerivRaw a b c d aOut sOut aIn sIn :=
  rEntry_not _ _ _ _ _ _ _ _

lemma bondRawEntry_not {R : Type*} [CommRing R] (Jx Jy Jz : R) (s1Out s2Out s1In s2In : Bool) :
    bondRawEntry Jx Jy Jz (!s1Out) (!s2Out) (!s1In) (!s2In) =
      bondRawEntry Jx Jy Jz s1Out s2Out s1In s2In := by
  cases s1Out <;> cases s2Out <;> cases s1In <;> cases s2In <;>
    simp [bondRawEntry, paritySign]

private lemma local_div_ff {R : Type*} [CommRing R] (a b c d : R)
    (s2Out aIn s1In s2In : Bool) :
    let (Jx, Jy, Jz) := phiRaw a b c d
    (∑ u1 : Bool, ∑ u2 : Bool, ∑ aMid : Bool,
        bondRawEntry Jx Jy Jz false s2Out u1 u2 *
          rEntry a b c d false u1 aMid s1In *
          rEntry a b c d aMid u2 aIn s2In) -
    (∑ u1 : Bool, ∑ u2 : Bool, ∑ aMid : Bool,
        rEntry a b c d false false aMid u1 *
          rEntry a b c d aMid s2Out aIn u2 *
          bondRawEntry Jx Jy Jz u1 u2 s1In s2In) =
    (∑ aMid : Bool,
        rDerivRaw a b c d false false aMid s1In *
          rEntry a b c d aMid s2Out aIn s2In) -
    (∑ aMid : Bool,
        rEntry a b c d false false aMid s1In *
          rDerivRaw a b c d aMid s2Out aIn s2In) := by
  cases s2Out <;> cases aIn <;> cases s1In <;> cases s2In <;>
    simp only [Fintype.sum_bool, phiRaw, rEntry, rDerivRaw, bondRawEntry, paritySign,
      Bool.not_false, Bool.not_true, and_true, and_false, ite_true, ite_false,
      Bool.true_eq_false, Bool.false_eq_true, mul_zero, zero_mul, add_zero, zero_add,
      sub_zero, zero_sub, mul_one, mul_neg, neg_mul, neg_neg] <;>
    ring

private lemma local_div_ft {R : Type*} [CommRing R] (a b c d : R)
    (s2Out aIn s1In s2In : Bool) :
    let (Jx, Jy, Jz) := phiRaw a b c d
    (∑ u1 : Bool, ∑ u2 : Bool, ∑ aMid : Bool,
        bondRawEntry Jx Jy Jz true s2Out u1 u2 *
          rEntry a b c d false u1 aMid s1In *
          rEntry a b c d aMid u2 aIn s2In) -
    (∑ u1 : Bool, ∑ u2 : Bool, ∑ aMid : Bool,
        rEntry a b c d false true aMid u1 *
          rEntry a b c d aMid s2Out aIn u2 *
          bondRawEntry Jx Jy Jz u1 u2 s1In s2In) =
    (∑ aMid : Bool,
        rDerivRaw a b c d false true aMid s1In *
          rEntry a b c d aMid s2Out aIn s2In) -
    (∑ aMid : Bool,
        rEntry a b c d false true aMid s1In *
          rDerivRaw a b c d aMid s2Out aIn s2In) := by
  cases s2Out <;> cases aIn <;> cases s1In <;> cases s2In <;>
    simp only [Fintype.sum_bool, phiRaw, rEntry, rDerivRaw, bondRawEntry, paritySign,
      Bool.not_false, Bool.not_true, and_true, and_false, ite_true, ite_false,
      Bool.true_eq_false, Bool.false_eq_true, mul_zero, zero_mul, add_zero, zero_add,
      sub_zero, zero_sub, mul_one, mul_neg, neg_mul, neg_neg] <;>
    ring

private lemma local_div_tf {R : Type*} [CommRing R] (a b c d : R)
    (s2Out aIn s1In s2In : Bool) :
    let (Jx, Jy, Jz) := phiRaw a b c d
    (∑ u1 : Bool, ∑ u2 : Bool, ∑ aMid : Bool,
        bondRawEntry Jx Jy Jz false s2Out u1 u2 *
          rEntry a b c d true u1 aMid s1In *
          rEntry a b c d aMid u2 aIn s2In) -
    (∑ u1 : Bool, ∑ u2 : Bool, ∑ aMid : Bool,
        rEntry a b c d true false aMid u1 *
          rEntry a b c d aMid s2Out aIn u2 *
          bondRawEntry Jx Jy Jz u1 u2 s1In s2In) =
    (∑ aMid : Bool,
        rDerivRaw a b c d true false aMid s1In *
          rEntry a b c d aMid s2Out aIn s2In) -
    (∑ aMid : Bool,
        rEntry a b c d true false aMid s1In *
          rDerivRaw a b c d aMid s2Out aIn s2In) := by
  cases s2Out <;> cases aIn <;> cases s1In <;> cases s2In <;>
    simp only [Fintype.sum_bool, phiRaw, rEntry, rDerivRaw, bondRawEntry, paritySign,
      Bool.not_false, Bool.not_true, and_true, and_false, ite_true, ite_false,
      Bool.true_eq_false, Bool.false_eq_true, mul_zero, zero_mul, add_zero, zero_add,
      sub_zero, zero_sub, mul_one, mul_neg, neg_mul, neg_neg] <;>
    ring

private lemma local_div_tt {R : Type*} [CommRing R] (a b c d : R)
    (s2Out aIn s1In s2In : Bool) :
    let (Jx, Jy, Jz) := phiRaw a b c d
    (∑ u1 : Bool, ∑ u2 : Bool, ∑ aMid : Bool,
        bondRawEntry Jx Jy Jz true s2Out u1 u2 *
          rEntry a b c d true u1 aMid s1In *
          rEntry a b c d aMid u2 aIn s2In) -
    (∑ u1 : Bool, ∑ u2 : Bool, ∑ aMid : Bool,
        rEntry a b c d true true aMid u1 *
          rEntry a b c d aMid s2Out aIn u2 *
          bondRawEntry Jx Jy Jz u1 u2 s1In s2In) =
    (∑ aMid : Bool,
        rDerivRaw a b c d true true aMid s1In *
          rEntry a b c d aMid s2Out aIn s2In) -
    (∑ aMid : Bool,
        rEntry a b c d true true aMid s1In *
          rDerivRaw a b c d aMid s2Out aIn s2In) := by
  cases s2Out <;> cases aIn <;> cases s1In <;> cases s2In <;>
    simp only [Fintype.sum_bool, phiRaw, rEntry, rDerivRaw, bondRawEntry, paritySign,
      Bool.not_false, Bool.not_true, and_true, and_false, ite_true, ite_false,
      Bool.true_eq_false, Bool.false_eq_true, mul_zero, zero_mul, add_zero, zero_add,
      sub_zero, zero_sub, mul_one, mul_neg, neg_mul, neg_neg] <;>
    ring

/-- Kernel-checked exact $8 \times 8$ local polynomial divergence identity over any commutative
ring `R` (all 64 entries):
$[h_{12}^{\mathrm{raw}}(\Phi_{\mathrm{raw}}(a,b,c,d)), R_{01} R_{02}] =
R''_{01} R_{02} - R_{01} R''_{02}$. -/
theorem local_divergence_identity {R : Type*} [CommRing R] (a b c d : R)
    (aOut s1Out s2Out aIn s1In s2In : Bool) :
    let (Jx, Jy, Jz) := phiRaw a b c d
    (∑ u1 : Bool, ∑ u2 : Bool, ∑ aMid : Bool,
        bondRawEntry Jx Jy Jz s1Out s2Out u1 u2 *
          rEntry a b c d aOut u1 aMid s1In *
          rEntry a b c d aMid u2 aIn s2In) -
    (∑ u1 : Bool, ∑ u2 : Bool, ∑ aMid : Bool,
        rEntry a b c d aOut s1Out aMid u1 *
          rEntry a b c d aMid s2Out aIn u2 *
          bondRawEntry Jx Jy Jz u1 u2 s1In s2In) =
    (∑ aMid : Bool,
        rDerivRaw a b c d aOut s1Out aMid s1In *
          rEntry a b c d aMid s2Out aIn s2In) -
    (∑ aMid : Bool,
        rEntry a b c d aOut s1Out aMid s1In *
          rDerivRaw a b c d aMid s2Out aIn s2In) := by
  cases aOut <;> cases s1Out
  · exact local_div_ff a b c d s2Out aIn s1In s2In
  · exact local_div_ft a b c d s2Out aIn s1In s2In
  · exact local_div_tf a b c d s2Out aIn s1In s2In
  · exact local_div_tt a b c d s2Out aIn s1In s2In

/-! ### 3. Sutherland Commutation by Cyclic Telescoping -/

/-- Single bond operator $h_{k, k+1}^{\mathrm{raw}}(J_x, J_y, J_z)$ on `Config N`. -/
def bondOpRaw {R : Type*} [CommRing R] (N : ℕ) [NeZero N] (Jx Jy Jz : R) (k : Fin N) :
    Matrix (Config N) (Config N) R :=
  Jx • (sigmaX R k * sigmaX R (k + 1)) -
  Jy • (iSigmaY R k * iSigmaY R (k + 1)) +
  Jz • (sigmaZ R k * sigmaZ R (k + 1))

lemma fin_succ_ne_self {N : ℕ} [NeZero N] (hN : 2 ≤ N) (k : Fin N) : k + 1 ≠ k := by
  intro h
  have h1 : (1 : Fin N) = 0 := by simpa using congr_arg (· - k) h
  have hval := congr_arg Fin.val h1
  have hlt : 1 < N := by omega
  simp [Nat.mod_eq_of_lt hlt] at hval

lemma bondOpRaw_apply {R : Type*} [CommRing R] (N : ℕ) [NeZero N] (hN : 2 ≤ N)
    (Jx Jy Jz : R) (k : Fin N) (σ τ : Config N) :
    bondOpRaw N Jx Jy Jz k σ τ =
      if ∀ l : Fin N, l ≠ k → l ≠ k + 1 → σ l = τ l then
        bondRawEntry Jx Jy Jz (σ k) (σ (k + 1)) (τ k) (τ (k + 1))
      else 0 := by
  have hk : k + 1 ≠ k := fin_succ_ne_self hN k
  have hX : (sigmaX R k * sigmaX R (k + 1) : Matrix (Config N) (Config N) R) σ τ =
      if (∀ l : Fin N, l ≠ k → l ≠ k + 1 → σ l = τ l) ∧
         σ k = !τ k ∧ σ (k + 1) = !τ (k + 1) then 1 else 0 := by
    simp only [Matrix.mul_apply, sigmaX_apply]
    rw [Finset.sum_eq_single (Function.update τ (k + 1) (!τ (k + 1)))]
    · simp only [↓reduceIte, mul_one]
      have hiff : σ = Function.update (Function.update τ (k + 1) (!τ (k + 1))) k
            (!(Function.update τ (k + 1) (!τ (k + 1)) k)) ↔
          (∀ l : Fin N, l ≠ k → l ≠ k + 1 → σ l = τ l) ∧
            σ k = !τ k ∧ σ (k + 1) = !τ (k + 1) := by
        rw [Function.update_of_ne hk.symm]
        constructor
        · intro h
          refine ⟨fun l hlk hlk1 => ?_, ?_, ?_⟩
          · rw [h, Function.update_of_ne hlk, Function.update_of_ne hlk1]
          · rw [h, Function.update_self]
          · rw [h, Function.update_of_ne hk, Function.update_self]
        · rintro ⟨hall, h1, h2⟩
          ext l
          by_cases hlk : l = k
          · subst hlk; rw [Function.update_self]; exact h1
          · by_cases hlk1 : l = k + 1
            · subst hlk1; rw [Function.update_of_ne hk, Function.update_self]; exact h2
            · rw [Function.update_of_ne hlk, Function.update_of_ne hlk1]; exact hall l hlk hlk1
      by_cases hc : σ = Function.update (Function.update τ (k + 1) (!τ (k + 1))) k
          (!(Function.update τ (k + 1) (!τ (k + 1)) k))
      · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hiff.mpr h))]
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hY : (iSigmaY R k * iSigmaY R (k + 1) : Matrix (Config N) (Config N) R) σ τ =
      if (∀ l : Fin N, l ≠ k → l ≠ k + 1 → σ l = τ l) ∧
         σ k = !τ k ∧ σ (k + 1) = !τ (k + 1) then
        paritySign R (τ k) * paritySign R (τ (k + 1))
      else 0 := by
    simp only [Matrix.mul_apply, iSigmaY_apply]
    rw [Finset.sum_eq_single (Function.update τ (k + 1) (!τ (k + 1)))]
    · simp only [↓reduceIte]
      have hiff : σ = Function.update (Function.update τ (k + 1) (!τ (k + 1))) k
            (!(Function.update τ (k + 1) (!τ (k + 1)) k)) ↔
          (∀ l : Fin N, l ≠ k → l ≠ k + 1 → σ l = τ l) ∧
            σ k = !τ k ∧ σ (k + 1) = !τ (k + 1) := by
        rw [Function.update_of_ne hk.symm]
        constructor
        · intro h
          refine ⟨fun l hlk hlk1 => ?_, ?_, ?_⟩
          · rw [h, Function.update_of_ne hlk, Function.update_of_ne hlk1]
          · rw [h, Function.update_self]
          · rw [h, Function.update_of_ne hk, Function.update_self]
        · rintro ⟨hall, h1, h2⟩
          ext l
          by_cases hlk : l = k
          · subst hlk; rw [Function.update_self]; exact h1
          · by_cases hlk1 : l = k + 1
            · subst hlk1; rw [Function.update_of_ne hk, Function.update_self]; exact h2
            · rw [Function.update_of_ne hlk, Function.update_of_ne hlk1]; exact hall l hlk hlk1
      by_cases hc : σ = Function.update (Function.update τ (k + 1) (!τ (k + 1))) k
          (!(Function.update τ (k + 1) (!τ (k + 1)) k))
      · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc), Function.update_of_ne hk.symm]; ring
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hiff.mpr h)), zero_mul]
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hZ : (sigmaZ R k * sigmaZ R (k + 1) : Matrix (Config N) (Config N) R) σ τ =
      if (∀ l : Fin N, l ≠ k → l ≠ k + 1 → σ l = τ l) ∧
         σ k = τ k ∧ σ (k + 1) = τ (k + 1) then
        paritySign R (τ k) * paritySign R (τ (k + 1))
      else 0 := by
    simp only [sigmaZ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    have hiff : σ = τ ↔ (∀ l : Fin N, l ≠ k → l ≠ k + 1 → σ l = τ l) ∧
        σ k = τ k ∧ σ (k + 1) = τ (k + 1) := by
      constructor
      · intro h; subst h; exact ⟨fun _ _ _ => rfl, rfl, rfl⟩
      · rintro ⟨hall, h1, h2⟩
        ext l
        by_cases hlk : l = k
        · subst hlk; exact h1
        · by_cases hlk1 : l = k + 1
          · subst hlk1; exact h2
          · exact hall l hlk hlk1
    by_cases hστ : σ = τ
    · rw [ite_eq_left hστ, ite_eq_left (hiff.mp hστ), hστ]
    · rw [ite_eq_right hστ, ite_eq_right (fun h => hστ (hiff.mpr h))]
  simp only [bondOpRaw, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    hX, hY, hZ, bondRawEntry]
  by_cases hall : ∀ l : Fin N, l ≠ k → l ≠ k + 1 → σ l = τ l
  · rw [ite_eq_left hall]
    simp_rw [and_iff_right hall]
    by_cases h1 : σ k = !τ k ∧ σ (k + 1) = !τ (k + 1) <;>
      by_cases h2 : σ k = τ k ∧ σ (k + 1) = τ (k + 1) <;>
      simp [h1, h2] <;> ring
  · rw [ite_eq_right hall]
    have hnot1 : ¬ ((∀ l : Fin N, l ≠ k → l ≠ k + 1 → σ l = τ l) ∧
        σ k = !τ k ∧ σ (k + 1) = !τ (k + 1)) := fun h => hall h.1
    have hnot2 : ¬ ((∀ l : Fin N, l ≠ k → l ≠ k + 1 → σ l = τ l) ∧
        σ k = τ k ∧ σ (k + 1) = τ (k + 1)) := fun h => hall h.1
    rw [ite_eq_right hnot1, ite_eq_right hnot1, ite_eq_right hnot2]
    ring

/-- Helper matrix $D^{(k)}$ obtained by replacing the $k$-th vertex weight $R$ in $\mathcal{T}_N$
by the divergence derivative $R''$. -/
def transferDerivAt {R : Type*} [CommRing R] (N : ℕ) [NeZero N] (a b c d : R) (k : Fin N) :
    Matrix (Config N) (Config N) R :=
  Matrix.of fun σ τ =>
    ∑ α : Config N,
      ∏ j : Fin N,
        if j = k then rDerivRaw a b c d (α j) (σ j) (α (j + 1)) (τ j)
        else rEntry a b c d (α j) (σ j) (α (j + 1)) (τ j)

/-- Helper: updating a configuration at two distinct sites `k` and `k + 1`. -/
def updateTwo {N : ℕ} (σ : Config N) (k₁ k₂ : Fin N) (u₁ u₂ : Bool) : Config N :=
  Function.update (Function.update σ k₂ u₂) k₁ u₁

/-- Exact bond-level commutator $[h_{k, k+1}^{\mathrm{raw}}(\Phi_{\mathrm{raw}}), \mathcal{T}_N]
= D^{(k)} - D^{(k+1)}$ for every $N \ge 2$ and every site $k$. -/
lemma bondOpRaw_comm_transferMatrix {R : Type*} [CommRing R] (N : ℕ) [NeZero N] (hN : 2 ≤ N)
    (a b c d : R) (k : Fin N) :
    let (Jx, Jy, Jz) := phiRaw a b c d
    bondOpRaw N Jx Jy Jz k * transferMatrix N a b c d -
      transferMatrix N a b c d * bondOpRaw N Jx Jy Jz k =
    transferDerivAt N a b c d k - transferDerivAt N a b c d (k + 1) := by
  dsimp only
  set Jx := (phiRaw a b c d).1
  set Jy := (phiRaw a b c d).2.1
  set Jz := (phiRaw a b c d).2.2
  have hk : k + 1 ≠ k := fin_succ_ne_self hN k
  ext σ τ
  simp only [Matrix.sub_apply, Matrix.mul_apply, transferDerivAt, Matrix.of_apply]
  -- Simplify left sum over intermediate configuration `ρ` to a sum over `(u1, u2) : Bool × Bool`.
  have hLHS1 :
      ∑ ρ : Config N, bondOpRaw N Jx Jy Jz k σ ρ * transferMatrix N a b c d ρ τ =
      ∑ u1 : Bool, ∑ u2 : Bool,
        bondRawEntry Jx Jy Jz (σ k) (σ (k + 1)) u1 u2 *
          transferMatrix N a b c d (updateTwo σ k (k + 1) u1 u2) τ := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun ρ : Config N => ∀ l : Fin N, l ≠ k → l ≠ k + 1 → σ l = ρ l)]
    have hzero : ∑ ρ ∈ Finset.univ.filter (fun ρ : Config N =>
          ¬ ∀ l : Fin N, l ≠ k → l ≠ k + 1 → σ l = ρ l),
        bondOpRaw N Jx Jy Jz k σ ρ * transferMatrix N a b c d ρ τ = 0 := by
      apply Finset.sum_eq_zero
      intro ρ hρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ
      rw [bondOpRaw_apply N hN, ite_eq_right hρ, zero_mul]
    rw [hzero, add_zero, ← Fintype.sum_prod_type (f := fun p : Bool × Bool =>
      bondRawEntry Jx Jy Jz (σ k) (σ (k + 1)) p.1 p.2 *
        transferMatrix N a b c d (updateTwo σ k (k + 1) p.1 p.2) τ)]
    symm
    refine Finset.sum_bij (fun (p : Bool × Bool) _ => updateTwo σ k (k + 1) p.1 p.2) ?_ ?_ ?_ ?_
    · intro p _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro l hlk hlk1
      simp [updateTwo, Function.update_of_ne hlk, Function.update_of_ne hlk1]
    · intro p₁ _ p₂ _ h
      ext
      · have h1 := congr_fun h k
        simpa [updateTwo] using h1
      · have h2 := congr_fun h (k + 1)
        simpa [updateTwo, Function.update_of_ne hk] using h2
    · intro ρ hρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ
      refine ⟨(ρ k, ρ (k + 1)), Finset.mem_univ _, ?_⟩
      ext l
      by_cases hlk : l = k
      · subst hlk; simp [updateTwo]
      · by_cases hlk1 : l = k + 1
        · subst hlk1; simp [updateTwo, Function.update_of_ne hk]
        · simp [updateTwo, Function.update_of_ne hlk, Function.update_of_ne hlk1, hρ l hlk hlk1]
    · intro p _
      have hall : ∀ l : Fin N, l ≠ k → l ≠ k + 1 → σ l = updateTwo σ k (k + 1) p.1 p.2 l := by
        intro l hlk hlk1; simp [updateTwo, Function.update_of_ne hlk, Function.update_of_ne hlk1]
      rw [bondOpRaw_apply N hN, ite_eq_left hall]
      simp [updateTwo, Function.update_of_ne hk]
  have hLHS2 :
      ∑ ρ : Config N, transferMatrix N a b c d σ ρ * bondOpRaw N Jx Jy Jz k ρ τ =
      ∑ u1 : Bool, ∑ u2 : Bool,
        transferMatrix N a b c d σ (updateTwo τ k (k + 1) u1 u2) *
          bondRawEntry Jx Jy Jz u1 u2 (τ k) (τ (k + 1)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun ρ : Config N => ∀ l : Fin N, l ≠ k → l ≠ k + 1 → ρ l = τ l)]
    have hzero : ∑ ρ ∈ Finset.univ.filter (fun ρ : Config N =>
          ¬ ∀ l : Fin N, l ≠ k → l ≠ k + 1 → ρ l = τ l),
        transferMatrix N a b c d σ ρ * bondOpRaw N Jx Jy Jz k ρ τ = 0 := by
      apply Finset.sum_eq_zero
      intro ρ hρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ
      rw [bondOpRaw_apply N hN, ite_eq_right hρ, mul_zero]
    rw [hzero, add_zero, ← Fintype.sum_prod_type (f := fun p : Bool × Bool =>
      transferMatrix N a b c d σ (updateTwo τ k (k + 1) p.1 p.2) *
        bondRawEntry Jx Jy Jz p.1 p.2 (τ k) (τ (k + 1)))]
    symm
    refine Finset.sum_bij (fun (p : Bool × Bool) _ => updateTwo τ k (k + 1) p.1 p.2) ?_ ?_ ?_ ?_
    · intro p _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro l hlk hlk1
      simp [updateTwo, Function.update_of_ne hlk, Function.update_of_ne hlk1]
    · intro p₁ _ p₂ _ h
      ext
      · have h1 := congr_fun h k
        simpa [updateTwo] using h1
      · have h2 := congr_fun h (k + 1)
        simpa [updateTwo, Function.update_of_ne hk] using h2
    · intro ρ hρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ
      refine ⟨(ρ k, ρ (k + 1)), Finset.mem_univ _, ?_⟩
      ext l
      by_cases hlk : l = k
      · subst hlk; simp [updateTwo]
      · by_cases hlk1 : l = k + 1
        · subst hlk1; simp [updateTwo, Function.update_of_ne hk]
        · simp [updateTwo, Function.update_of_ne hlk, Function.update_of_ne hlk1, hρ l hlk hlk1]
    · intro p _
      have hall : ∀ l : Fin N, l ≠ k → l ≠ k + 1 → updateTwo τ k (k + 1) p.1 p.2 l = τ l := by
        intro l hlk hlk1; simp [updateTwo, Function.update_of_ne hlk, Function.update_of_ne hlk1]
      rw [bondOpRaw_apply N hN, ite_eq_left hall]
      simp [updateTwo, Function.update_of_ne hk]
  rw [hLHS1, hLHS2]
  simp_rw [transferMatrix_apply_cyclic]
  -- Split `α : Config N` at site `k + 1` via `Equiv.piSplitAt (k + 1)`.
  let rest : Finset (Fin N) := (Finset.univ.erase k).erase (k + 1)
  have hprod_split : ∀ (f : Fin N → R),
      ∏ j : Fin N, f j = f k * f (k + 1) * ∏ j ∈ rest, f j := by
    intro f
    have hk1_mem : k + 1 ∈ (Finset.univ : Finset (Fin N)).erase k :=
      Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ k),
        ← Finset.mul_prod_erase (Finset.univ.erase k) f hk1_mem, mul_assoc]
  -- Equivalence splitting `α : Config N` into `(α (k+1), α_rest)` where `α_rest` lives on `{j // j ≠ k+1}`.
  let splitAux : Bool × ({ j : Fin N // j ≠ k + 1 } → Bool) ≃ Config N :=
    (Equiv.piSplitAt (k + 1) (fun _ : Fin N => Bool)).symm
  have hsplit_val_self : ∀ (bAux : Bool) (α' : { j : Fin N // j ≠ k + 1 } → Bool),
      splitAux (bAux, α') (k + 1) = bAux := fun bAux α' => by
    simp [splitAux, Equiv.piSplitAt]
  have hsplit_val_ne : ∀ (bAux : Bool) (α' : { j : Fin N // j ≠ k + 1 } → Bool)
      (j : Fin N) (hj : j ≠ k + 1), splitAux (bAux, α') j = α' ⟨j, hj⟩ := fun bAux α' j hj => by
    simp [splitAux, Equiv.piSplitAt, hj]
  -- The product over `j ∈ rest` is independent of `bAux = α (k + 1)` and of `u1, u2`!
  let tailProd (α' : { j : Fin N // j ≠ k + 1 } → Bool) : R :=
    ∏ j ∈ rest,
      rEntry a b c d (splitAux (false, α') j) (σ j) (splitAux (false, α') (j + 1)) (τ j)
  have htail_eq : ∀ (bAux : Bool) (α' : { j : Fin N // j ≠ k + 1 } → Bool)
      (σ' τ' : Config N),
      (∀ j ∈ rest, σ' j = σ j) → (∀ j ∈ rest, τ' j = τ j) →
      ∏ j ∈ rest, rEntry a b c d (splitAux (bAux, α') j) (σ' j) (splitAux (bAux, α') (j + 1)) (τ' j) =
        tailProd α' := by
    intro bAux α' σ' τ' hσ' hτ'
    apply Finset.prod_congr rfl
    intro j hj
    have hj1 : j ≠ k + 1 := (Finset.mem_erase.mp hj).1
    have hjk : j ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have hj2 : j + 1 ≠ k + 1 := fun h => hjk (add_right_cancel h)
    rw [hsplit_val_ne bAux α' j hj1, hsplit_val_ne false α' j hj1,
        hsplit_val_ne bAux α' (j + 1) hj2, hsplit_val_ne false α' (j + 1) hj2,
        hσ' j hj, hτ' j hj]
  have h_k2_ne : k + 1 + 1 ≠ k + 1 := fin_succ_ne_self hN (k + 1)
  -- Express every term as `∑ α', (...) * tailProd α'`.
  have hT1 :
      ∑ u1 : Bool, ∑ u2 : Bool,
        bondRawEntry Jx Jy Jz (σ k) (σ (k + 1)) u1 u2 *
          ∑ α : Config N,
            ∏ j : Fin N, rEntry a b c d (α j) (updateTwo σ k (k + 1) u1 u2 j) (α (j + 1)) (τ j) =
      ∑ α' : { j : Fin N // j ≠ k + 1 } → Bool,
        (∑ u1 : Bool, ∑ u2 : Bool, ∑ aMid : Bool,
          bondRawEntry Jx Jy Jz (σ k) (σ (k + 1)) u1 u2 *
            rEntry a b c d (α' ⟨k, hk.symm⟩) u1 aMid (τ k) *
            rEntry a b c d aMid u2 (α' ⟨k + 1 + 1, h_k2_ne⟩) (τ (k + 1))) * tailProd α' := by
    have hinner : ∀ u1 u2 : Bool,
        bondRawEntry Jx Jy Jz (σ k) (σ (k + 1)) u1 u2 *
          ∑ α : Config N,
            ∏ j : Fin N, rEntry a b c d (α j) (updateTwo σ k (k + 1) u1 u2 j) (α (j + 1)) (τ j) =
        ∑ α' : { j : Fin N // j ≠ k + 1 } → Bool,
          (∑ aMid : Bool,
            bondRawEntry Jx Jy Jz (σ k) (σ (k + 1)) u1 u2 *
              rEntry a b c d (α' ⟨k, hk.symm⟩) u1 aMid (τ k) *
              rEntry a b c d aMid u2 (α' ⟨k + 1 + 1, h_k2_ne⟩) (τ (k + 1))) * tailProd α' := by
      intro u1 u2
      rw [← Fintype.sum_equiv splitAux _ _ (fun _ => rfl), Fintype.sum_prod_type,
        Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro α' _
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro aMid _
      rw [hprod_split]
      have hrest := htail_eq aMid α' (updateTwo σ k (k + 1) u1 u2) τ
        (fun j hj => by
          have hj1 : j ≠ k + 1 := (Finset.mem_erase.mp hj).1
          have hjk : j ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [updateTwo, Function.update_of_ne hjk, Function.update_of_ne hj1])
        (fun _ _ => rfl)
      rw [hrest, hsplit_val_ne aMid α' k hk.symm, hsplit_val_self aMid α',
        hsplit_val_ne aMid α' (k + 1 + 1) h_k2_ne]
      simp only [updateTwo, Function.update_self, Function.update_of_ne hk]
      ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext u2
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro α' _
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
  have hT2 :
      ∑ u1 : Bool, ∑ u2 : Bool,
        (∑ α : Config N,
            ∏ j : Fin N, rEntry a b c d (α j) (σ j) (α (j + 1)) (updateTwo τ k (k + 1) u1 u2 j)) *
          bondRawEntry Jx Jy Jz u1 u2 (τ k) (τ (k + 1)) =
      ∑ α' : { j : Fin N // j ≠ k + 1 } → Bool,
        (∑ u1 : Bool, ∑ u2 : Bool, ∑ aMid : Bool,
          rEntry a b c d (α' ⟨k, hk.symm⟩) (σ k) aMid u1 *
            rEntry a b c d aMid (σ (k + 1)) (α' ⟨k + 1 + 1, h_k2_ne⟩) u2 *
            bondRawEntry Jx Jy Jz u1 u2 (τ k) (τ (k + 1))) * tailProd α' := by
    have hinner : ∀ u1 u2 : Bool,
        (∑ α : Config N,
            ∏ j : Fin N, rEntry a b c d (α j) (σ j) (α (j + 1)) (updateTwo τ k (k + 1) u1 u2 j)) *
          bondRawEntry Jx Jy Jz u1 u2 (τ k) (τ (k + 1)) =
        ∑ α' : { j : Fin N // j ≠ k + 1 } → Bool,
          (∑ aMid : Bool,
            rEntry a b c d (α' ⟨k, hk.symm⟩) (σ k) aMid u1 *
              rEntry a b c d aMid (σ (k + 1)) (α' ⟨k + 1 + 1, h_k2_ne⟩) u2 *
              bondRawEntry Jx Jy Jz u1 u2 (τ k) (τ (k + 1))) * tailProd α' := by
      intro u1 u2
      rw [← Fintype.sum_equiv splitAux _ _ (fun _ => rfl), Fintype.sum_prod_type,
        Finset.sum_comm, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro α' _
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro aMid _
      rw [hprod_split]
      have hrest := htail_eq aMid α' σ (updateTwo τ k (k + 1) u1 u2)
        (fun _ _ => rfl)
        (fun j hj => by
          have hj1 : j ≠ k + 1 := (Finset.mem_erase.mp hj).1
          have hjk : j ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [updateTwo, Function.update_of_ne hjk, Function.update_of_ne hj1])
      rw [hrest, hsplit_val_ne aMid α' k hk.symm, hsplit_val_self aMid α',
        hsplit_val_ne aMid α' (k + 1 + 1) h_k2_ne]
      simp only [updateTwo, Function.update_self, Function.update_of_ne hk]
      ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext u2
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro α' _
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
  have hR1 :
      ∑ α : Config N,
        ∏ j : Fin N,
          (if j = k then rDerivRaw a b c d (α j) (σ j) (α (j + 1)) (τ j)
           else rEntry a b c d (α j) (σ j) (α (j + 1)) (τ j)) =
      ∑ α' : { j : Fin N // j ≠ k + 1 } → Bool,
        (∑ aMid : Bool,
          rDerivRaw a b c d (α' ⟨k, hk.symm⟩) (σ k) aMid (τ k) *
            rEntry a b c d aMid (σ (k + 1)) (α' ⟨k + 1 + 1, h_k2_ne⟩) (τ (k + 1))) *
          tailProd α' := by
    rw [← Fintype.sum_equiv splitAux _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro α' _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro aMid _
    rw [hprod_split]
    simp only [↓reduceIte, hk]
    have hrest : ∏ j ∈ rest,
        (if j = k then rDerivRaw a b c d (splitAux (aMid, α') j) (σ j) (splitAux (aMid, α') (j + 1)) (τ j)
         else rEntry a b c d (splitAux (aMid, α') j) (σ j) (splitAux (aMid, α') (j + 1)) (τ j)) =
        tailProd α' := by
      calc _ = ∏ j ∈ rest,
            rEntry a b c d (splitAux (aMid, α') j) (σ j) (splitAux (aMid, α') (j + 1)) (τ j) := by
            apply Finset.prod_congr rfl
            intro j hj
            have hjk : j ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            simp [hjk]
        _ = tailProd α' := htail_eq aMid α' σ τ (fun _ _ => rfl) (fun _ _ => rfl)
    rw [hrest, hsplit_val_ne aMid α' k hk.symm, hsplit_val_self aMid α',
      hsplit_val_ne aMid α' (k + 1 + 1) h_k2_ne]
  have hR2 :
      ∑ α : Config N,
        ∏ j : Fin N,
          (if j = k + 1 then rDerivRaw a b c d (α j) (σ j) (α (j + 1)) (τ j)
           else rEntry a b c d (α j) (σ j) (α (j + 1)) (τ j)) =
      ∑ α' : { j : Fin N // j ≠ k + 1 } → Bool,
        (∑ aMid : Bool,
          rEntry a b c d (α' ⟨k, hk.symm⟩) (σ k) aMid (τ k) *
            rDerivRaw a b c d aMid (σ (k + 1)) (α' ⟨k + 1 + 1, h_k2_ne⟩) (τ (k + 1))) *
          tailProd α' := by
    rw [← Fintype.sum_equiv splitAux _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro α' _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro aMid _
    rw [hprod_split]
    simp only [hk.symm, ↓reduceIte]
    have hrest : ∏ j ∈ rest,
        (if j = k + 1 then rDerivRaw a b c d (splitAux (aMid, α') j) (σ j) (splitAux (aMid, α') (j + 1)) (τ j)
         else rEntry a b c d (splitAux (aMid, α') j) (σ j) (splitAux (aMid, α') (j + 1)) (τ j)) =
        tailProd α' := by
      calc _ = ∏ j ∈ rest,
            rEntry a b c d (splitAux (aMid, α') j) (σ j) (splitAux (aMid, α') (j + 1)) (τ j) := by
            apply Finset.prod_congr rfl
            intro j hj
            have hj1 : j ≠ k + 1 := (Finset.mem_erase.mp hj).1
            simp [hj1]
        _ = tailProd α' := htail_eq aMid α' σ τ (fun _ _ => rfl) (fun _ _ => rfl)
    rw [hrest, hsplit_val_ne aMid α' k hk.symm, hsplit_val_self aMid α',
      hsplit_val_ne aMid α' (k + 1 + 1) h_k2_ne]
  rw [hT1, hT2, hR1, hR2, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro α' _
  rw [← sub_mul, ← sub_mul]
  congr 1
  exact local_divergence_identity a b c d
    (α' ⟨k, hk.symm⟩) (σ k) (σ (k + 1)) (α' ⟨k + 1 + 1, h_k2_ne⟩) (τ k) (τ (k + 1))

/-- Sutherland's commutation theorem (unscaled form over any commutative ring `R`, $N \ge 2$):
$[H_N^{\mathrm{raw}}(\Phi_{\mathrm{raw}}(a,b,c,d)), \mathcal{T}_N(a,b,c,d)] = 0$. -/
theorem xyzHamiltonianRaw_comm_transferMatrix {R : Type*} [CommRing R] (N : ℕ) [NeZero N]
    (hN : 2 ≤ N) (a b c d : R) :
    let (Jx, Jy, Jz) := phiRaw a b c d
    xyzHamiltonianRaw N Jx Jy Jz * transferMatrix N a b c d =
      transferMatrix N a b c d * xyzHamiltonianRaw N Jx Jy Jz := by
  dsimp only
  rw [← sub_eq_zero]
  change (∑ k : Fin N, bondOpRaw N (phiRaw a b c d).1 (phiRaw a b c d).2.1 (phiRaw a b c d).2.2 k) *
      transferMatrix N a b c d -
    transferMatrix N a b c d *
      (∑ k : Fin N, bondOpRaw N (phiRaw a b c d).1 (phiRaw a b c d).2.1 (phiRaw a b c d).2.2 k) = 0
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hstep : ∀ k : Fin N,
      bondOpRaw N (phiRaw a b c d).1 (phiRaw a b c d).2.1 (phiRaw a b c d).2.2 k *
        transferMatrix N a b c d -
      transferMatrix N a b c d *
        bondOpRaw N (phiRaw a b c d).1 (phiRaw a b c d).2.1 (phiRaw a b c d).2.2 k =
      transferDerivAt N a b c d k - transferDerivAt N a b c d (k + 1) :=
    bondOpRaw_comm_transferMatrix N hN a b c d
  simp_rw [hstep]
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact (Fintype.sum_equiv (Equiv.addRight (1 : Fin N)) _ _ (fun _ => rfl)).symm

/-- Sutherland's commutation theorem for the Hagendorf-Fendley Hamiltonian $H_N(\Phi(a,b,c,d); E_0)$
over any `ℚ`-algebra `R` and all $N \ge 2$. -/
theorem xyzHamiltonian_comm_transferMatrix {R : Type*} [CommRing R] [Algebra ℚ R]
    (N : ℕ) [NeZero N] (hN : 2 ≤ N) (a b c d E0 : R) :
    let (Jx, Jy, Jz) := phiCoupling a b c d
    xyzHamiltonian N Jx Jy Jz E0 * transferMatrix N a b c d =
      transferMatrix N a b c d * xyzHamiltonian N Jx Jy Jz E0 := by
  dsimp only
  have hscale : xyzHamiltonianRaw N (phiRaw a b c d).1 (phiRaw a b c d).2.1 (phiRaw a b c d).2.2 =
      (algebraMap ℚ R 2) •
        xyzHamiltonianRaw N (phiCoupling a b c d).1 (phiCoupling a b c d).2.1
          (phiCoupling a b c d).2.2 := by
    unfold xyzHamiltonianRaw phiRaw phiCoupling
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [smul_add, smul_sub, smul_smul]
    have h2 : algebraMap ℚ R 2 = (2 : R) := map_ofNat (algebraMap ℚ R) 2
    have h2h : algebraMap ℚ R 2 * algebraMap ℚ R (1 / 2 : ℚ) = 1 := by
      rw [← map_mul]; norm_num
    rw [← mul_assoc, h2h, one_mul, h2]
  have hraw : xyzHamiltonianRaw N (phiCoupling a b c d).1 (phiCoupling a b c d).2.1
        (phiCoupling a b c d).2.2 * transferMatrix N a b c d =
      transferMatrix N a b c d *
        xyzHamiltonianRaw N (phiCoupling a b c d).1 (phiCoupling a b c d).2.1
          (phiCoupling a b c d).2.2 := by
    have hcomm := xyzHamiltonianRaw_comm_transferMatrix N hN a b c d
    dsimp only at hcomm
    rw [hscale, Matrix.smul_mul, Matrix.mul_smul] at hcomm
    have h1 := congr_arg (algebraMap ℚ R (1 / 2 : ℚ) • ·) hcomm
    simp only [smul_smul] at h1
    have hinv : algebraMap ℚ R (1 / 2 : ℚ) * algebraMap ℚ R 2 = 1 := by
      rw [← map_mul]; norm_num
    rw [hinv, one_smul, one_smul] at h1
    exact h1
  unfold xyzHamiltonian
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hraw]

/-! ### 4. Discrete Symmetries of $\mathcal{T}_N$ and the Parity-Odd Intertwiner $\mathcal{A}_N$ -/

lemma translation_comm_transferMatrix {R : Type*} [CommRing R] (N : ℕ) [NeZero N] (a b c d : R) :
    translationMatrix R N * transferMatrix N a b c d =
      transferMatrix N a b c d * translationMatrix R N := by
  ext σ τ
  rw [translationMatrix, permMatrix_mul_left, permMatrix_mul_right,
    transferMatrix_apply_cyclic, transferMatrix_apply_cyclic]
  refine Fintype.sum_equiv (shiftPerm 1) _ _ (fun α => ?_)
  refine Fintype.prod_equiv (Equiv.addRight (1 : Fin N)) _ _ (fun j => ?_)
  simp only [Equiv.coe_addRight, shiftPerm, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
    shiftConfig, add_sub_cancel_right, sub_neg_eq_add]

lemma transferMatrix_comm_spinParity {R : Type*} [CommRing R] (N : ℕ) [NeZero N] (a b c d : R) :
    transferMatrix N a b c d * spinParityMatrix R N =
      spinParityMatrix R N * transferMatrix N a b c d := by
  ext σ τ
  simp only [spinParityMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul,
    transferMatrix_apply_cyclic, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α _
  by_cases hpar : ∀ j : Fin N, xor (α j) (σ j) = xor (α (j + 1)) (τ j)
  · have hsign : ∀ j : Fin N,
        paritySign R (α j) * paritySign R (σ j) =
          paritySign R (α (j + 1)) * paritySign R (τ j) := by
      intro j
      rw [← paritySign_xor, ← paritySign_xor, hpar j]
    have hprod : (∏ j : Fin N, paritySign R (α j)) * (∏ j : Fin N, paritySign R (σ j)) =
        (∏ j : Fin N, paritySign R (α (j + 1))) * (∏ j : Fin N, paritySign R (τ j)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun j _ => hsign j)
    have hshift : ∏ j : Fin N, paritySign R (α (j + 1)) = ∏ j : Fin N, paritySign R (α j) :=
      Fintype.prod_equiv (Equiv.addRight (1 : Fin N)) _ _ (fun _ => rfl)
    rw [hshift] at hprod
    have hsq : (∏ j : Fin N, paritySign R (α j)) * (∏ j : Fin N, paritySign R (α j)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      intro j _; exact paritySign_sq R (α j)
    have hst : ∏ j : Fin N, paritySign R (σ j) = ∏ j : Fin N, paritySign R (τ j) := by
      calc ∏ j : Fin N, paritySign R (σ j)
          = 1 * ∏ j : Fin N, paritySign R (σ j) := (one_mul _).symm
        _ = (∏ j : Fin N, paritySign R (α j)) *
              ((∏ j : Fin N, paritySign R (α j)) * ∏ j : Fin N, paritySign R (σ j)) := by
            rw [← mul_assoc, hsq]
        _ = (∏ j : Fin N, paritySign R (α j)) *
              ((∏ j : Fin N, paritySign R (α j)) * ∏ j : Fin N, paritySign R (τ j)) := by
            rw [hprod]
        _ = ∏ j : Fin N, paritySign R (τ j) := by rw [← mul_assoc, hsq, one_mul]
    rw [← prod_paritySign_eq_spinParity, ← prod_paritySign_eq_spinParity, hst, mul_comm]
  · push Not at hpar
    rcases hpar with ⟨j₀, hj₀⟩
    have hzero : ∏ j : Fin N, rEntry a b c d (α j) (σ j) (α (j + 1)) (τ j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (rEntry_parity_eq_zero a b c d _ _ _ _ hj₀)
    rw [hzero, zero_mul, mul_zero]

/-- The parity-odd transfer-matrix intertwiner $\mathcal{A}_N(a, b, c, d) =
\mathcal{T}_N(a, b, c, d) - P_N \mathcal{T}_N(a, b, c, d) P_N$. -/
def parityOddTransfer {R : Type*} [Ring R] (N : ℕ) (a b c d : R) :
    Matrix (Config N) (Config N) R :=
  transferMatrix N a b c d -
    reflectionMatrix R N * transferMatrix N a b c d * reflectionMatrix R N

lemma parityOddTransfer_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (N : ℕ) [NeZero N] (a b c d : R) :
    (parityOddTransfer N a b c d).map f = parityOddTransfer N (f a) (f b) (f c) (f d) := by
  unfold parityOddTransfer
  have hsub : ∀ A B : Matrix (Config N) (Config N) R, (A - B).map f = A.map f - B.map f := by
    intro A B; ext i j; simp [Matrix.map_apply]
  rw [hsub, matrix_map_mul, matrix_map_mul, transferMatrix_map, reflectionMatrix, reflectionMatrix,
    permMatrix_map]

lemma translation_comm_parityOddTransfer {R : Type*} [CommRing R] (N : ℕ) [NeZero N]
    (a b c d : R) :
    translationMatrix R N * parityOddTransfer N a b c d =
      parityOddTransfer N a b c d * translationMatrix R N := by
  have hTinv : permMatrix R (shiftPerm (-1)) * transferMatrix N a b c d =
      transferMatrix N a b c d * permMatrix R (shiftPerm (-1)) := by
    calc permMatrix R (shiftPerm (-1)) * transferMatrix N a b c d
        = permMatrix R (shiftPerm (-1)) * transferMatrix N a b c d *
            (translationMatrix R N * permMatrix R (shiftPerm (-1))) := by
          rw [translation_mul_inv, Matrix.mul_one]
      _ = permMatrix R (shiftPerm (-1)) *
            (transferMatrix N a b c d * translationMatrix R N) *
            permMatrix R (shiftPerm (-1)) := by simp [Matrix.mul_assoc]
      _ = (permMatrix R (shiftPerm (-1)) * translationMatrix R N) *
            transferMatrix N a b c d * permMatrix R (shiftPerm (-1)) := by
          rw [← translation_comm_transferMatrix]; simp [Matrix.mul_assoc]
      _ = transferMatrix N a b c d * permMatrix R (shiftPerm (-1)) := by
          rw [translation_inv_mul, Matrix.one_mul]
  have hconj : translationMatrix R N *
        (reflectionMatrix R N * transferMatrix N a b c d * reflectionMatrix R N) =
      (reflectionMatrix R N * transferMatrix N a b c d * reflectionMatrix R N) *
        translationMatrix R N := by
    calc translationMatrix R N *
          (reflectionMatrix R N * transferMatrix N a b c d * reflectionMatrix R N)
        = reflectionMatrix R N *
            (reflectionMatrix R N * translationMatrix R N * reflectionMatrix R N) *
            transferMatrix N a b c d * reflectionMatrix R N := by
          simp only [← Matrix.mul_assoc, reflectionMatrix_sq, Matrix.one_mul]
      _ = reflectionMatrix R N * (permMatrix R (shiftPerm (-1)) * transferMatrix N a b c d) *
            reflectionMatrix R N := by
          rw [reflection_translation_reflection]; simp only [Matrix.mul_assoc]
      _ = reflectionMatrix R N * transferMatrix N a b c d *
            (reflectionMatrix R N * translationMatrix R N * reflectionMatrix R N) *
            reflectionMatrix R N := by
          rw [hTinv, ← reflection_translation_reflection]; simp only [Matrix.mul_assoc]
      _ = (reflectionMatrix R N * transferMatrix N a b c d * reflectionMatrix R N) *
            translationMatrix R N := by
          simp only [Matrix.mul_assoc, reflectionMatrix_sq, Matrix.mul_one]
  unfold parityOddTransfer
  rw [mul_sub, sub_mul, translation_comm_transferMatrix, hconj]

lemma parityOddTransfer_comm_spinParity {R : Type*} [CommRing R] (N : ℕ) [NeZero N]
    (a b c d : R) :
    parityOddTransfer N a b c d * spinParityMatrix R N =
      spinParityMatrix R N * parityOddTransfer N a b c d := by
  unfold parityOddTransfer
  rw [sub_mul, mul_sub, transferMatrix_comm_spinParity]
  congr 1
  calc reflectionMatrix R N * transferMatrix N a b c d * reflectionMatrix R N *
        spinParityMatrix R N
      = reflectionMatrix R N * transferMatrix N a b c d *
          (spinParityMatrix R N * reflectionMatrix R N) := by
        rw [Matrix.mul_assoc, reflection_comm_spinParity]
    _ = reflectionMatrix R N * (transferMatrix N a b c d * spinParityMatrix R N) *
          reflectionMatrix R N := by simp only [Matrix.mul_assoc]
    _ = (reflectionMatrix R N * spinParityMatrix R N) * transferMatrix N a b c d *
          reflectionMatrix R N := by
        rw [transferMatrix_comm_spinParity]; simp only [Matrix.mul_assoc]
    _ = spinParityMatrix R N *
          (reflectionMatrix R N * transferMatrix N a b c d * reflectionMatrix R N) := by
        rw [reflection_comm_spinParity]; simp only [Matrix.mul_assoc]

lemma reflection_anticomm_parityOddTransfer {R : Type*} [CommRing R] (N : ℕ) (a b c d : R) :
    reflectionMatrix R N * parityOddTransfer N a b c d =
      -(parityOddTransfer N a b c d * reflectionMatrix R N) := by
  unfold parityOddTransfer
  rw [mul_sub, sub_mul, neg_sub]
  simp only [← Matrix.mul_assoc, reflectionMatrix_sq, Matrix.one_mul]
  simp only [Matrix.mul_assoc, reflectionMatrix_sq, Matrix.mul_one]

lemma xyzHamiltonian_comm_parityOddTransfer {R : Type*} [CommRing R] [Algebra ℚ R]
    (N : ℕ) [NeZero N] (hN : 2 ≤ N) (a b c d E0 : R) :
    let (Jx, Jy, Jz) := phiCoupling a b c d
    xyzHamiltonian N Jx Jy Jz E0 * parityOddTransfer N a b c d =
      parityOddTransfer N a b c d * xyzHamiltonian N Jx Jy Jz E0 := by
  dsimp only
  set H := xyzHamiltonian N (phiCoupling a b c d).1 (phiCoupling a b c d).2.1
    (phiCoupling a b c d).2.2 E0
  have hHT : H * transferMatrix N a b c d = transferMatrix N a b c d * H :=
    xyzHamiltonian_comm_transferMatrix N hN a b c d E0
  have hHP : reflectionMatrix R N * H = H * reflectionMatrix R N :=
    xyzHamiltonian_comm_reflection N _ _ _ E0
  unfold parityOddTransfer
  rw [mul_sub, sub_mul, hHT]
  congr 1
  calc H * (reflectionMatrix R N * transferMatrix N a b c d * reflectionMatrix R N)
      = (H * reflectionMatrix R N) * transferMatrix N a b c d * reflectionMatrix R N := by
        simp only [Matrix.mul_assoc]
    _ = reflectionMatrix R N * (H * transferMatrix N a b c d) * reflectionMatrix R N := by
        rw [← hHP]; simp only [Matrix.mul_assoc]
    _ = reflectionMatrix R N * transferMatrix N a b c d * (H * reflectionMatrix R N) := by
        rw [hHT]; simp only [Matrix.mul_assoc]
    _ = (reflectionMatrix R N * transferMatrix N a b c d * reflectionMatrix R N) * H := by
        rw [← hHP]; simp only [Matrix.mul_assoc]

/-- The parity-odd transfer matrix $\mathcal{A}_N(a,b,c,d)$ maps $V_{N,s}^-$ into $V_{N,s}^+$. -/
lemma parityOddTransfer_mapsTo_VPlus {R : Type*} [CommRing R] (N : ℕ) [NeZero N] (s : Bool)
    (a b c d : R) :
    ∀ v ∈ VMinus R N s, parityOddTransfer N a b c d *ᵥ v ∈ VPlus R N s :=
  mapsTo_VMinus_to_VPlus_of_anticomm (parityOddTransfer N a b c d)
    (translation_comm_parityOddTransfer N a b c d)
    (parityOddTransfer_comm_spinParity N a b c d)
    (reflection_anticomm_parityOddTransfer N a b c d)

/-- Exact restricted matrix intertwining identity $H_{N,s}^+(\Phi(a,b,c,d)) X(a,b,c,d) =
X(a,b,c,d) H_{N,s}^-(\Phi(a,b,c,d))$ over any `ℚ`-algebra `R` and all $N \ge 2$. -/
theorem restrict_xyz_intertwine_parityOddTransfer {R : Type*} [CommRing R] [Algebra ℚ R]
    (N : ℕ) [NeZero N] (hN : 2 ≤ N) (s : Bool) (a b c d E0 : R) :
    let (Jx, Jy, Jz) := phiCoupling a b c d
    restrictPlusMat s (xyzHamiltonian N Jx Jy Jz E0) *
        restrictMinusToPlusMat s (parityOddTransfer N a b c d) =
      restrictMinusToPlusMat s (parityOddTransfer N a b c d) *
        restrictMinusMat s (xyzHamiltonian N Jx Jy Jz E0) :=
  restrict_intertwine
    (mapsTo_VPlus_of_comm _
      (xyzHamiltonian_comm_translation N _ _ _ E0)
      (xyzHamiltonian_comm_spinParity N _ _ _ E0)
      (xyzHamiltonian_comm_reflection N _ _ _ E0))
    (mapsTo_VMinus_of_comm _
      (xyzHamiltonian_comm_translation N _ _ _ E0)
      (xyzHamiltonian_comm_spinParity N _ _ _ E0)
      (xyzHamiltonian_comm_reflection N _ _ _ E0))
    (parityOddTransfer_mapsTo_VPlus N s a b c d)
    (xyzHamiltonian_comm_parityOddTransfer N hN a b c d E0)

end HagendorfFendley
