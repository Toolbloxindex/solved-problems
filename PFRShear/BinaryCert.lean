module

public import PFRShear.PairCert

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Soundness of Binary Six-Copy Cyclic Diagonal Certificates (`binary_data`, `b = 11 / 2`)
-/

@[expose] public section

namespace PFRShear

open Finset BigOperators PFRShear.CertData

lemma shannonH_eq_zero_of_subsingleton {α : Type*} [Fintype α] [Subsingleton α]
    (X : FinLaw α) : shannonH X = 0 := by
  have hne : Nonempty α := by
    by_contra h
    have hemp : (Finset.univ : Finset α) = ∅ := by
      ext a; exact (h ⟨a⟩).elim
    have hsum := X.sum_eq_one
    rw [hemp, Finset.sum_empty] at hsum
    linarith
  obtain ⟨a₀⟩ := hne
  have huniv : (Finset.univ : Finset α) = {a₀} := by
    ext a; simp [Subsingleton.elim a a₀]
  have hp1 : X.p a₀ = 1 := by simpa [huniv] using X.sum_eq_one
  unfold shannonH
  rw [huniv, Finset.sum_singleton, hp1]
  simp [eta]

/-! ## Section 3: Binary 6-Copy Cyclic Diagonal Soundness (`binary_data`, `b = 11/2`) -/

section BinaryCyclicCert

/-- Bit-vector interpretation of a natural number mask in `Fin n → ZMod 2`. -/
def binVec (n : ℕ) (m : ℕ) : Fin n → ZMod 2 :=
  fun i => if m.testBit i.1 then 1 else 0

/-- Binary row space of a list of bitmasks inside `Fin n → ZMod 2`. -/
def binRowSpace (n : ℕ) (w : List ℕ) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  Submodule.span (ZMod 2) {v | ∃ x ∈ w, v = binVec n x}

lemma binVec_zero (n : ℕ) : binVec n 0 = 0 := by
  ext i; simp [binVec]

lemma testBit_natXor (a b k : ℕ) : (Nat.xor a b).testBit k = xor (a.testBit k) (b.testBit k) :=
  Nat.testBit_xor a b k

lemma binVec_xor (n a b : ℕ) : binVec n (Nat.xor a b) = binVec n a + binVec n b := by
  ext i
  simp only [binVec, Pi.add_apply, testBit_natXor]
  cases a.testBit i.1 <;> cases b.testBit i.1 <;> rfl

lemma binVec_eq_zero_iff (n a : ℕ) (ha : a < 2 ^ n) : binVec n a = 0 ↔ a = 0 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.zero_testBit]
    by_cases hk : k < n
    · have hk' := congrFun h ⟨k, hk⟩
      simp only [binVec, Pi.zero_apply] at hk'
      cases hb : a.testBit k
      · rfl
      · simp [hb] at hk'
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega)))
  · rintro rfl; exact binVec_zero n

/-- Crucial bit-order identity: for `v ≠ 0`, `x ^^^ v < x ↔ x.testBit (Nat.log2 v) = true`. -/
lemma xor_lt_iff_testBit_log2 (x v : ℕ) (hv : v ≠ 0) :
    Nat.xor x v < x ↔ x.testBit (Nat.log2 v) = true := by
  set b := Nat.log2 v
  have hvb : v.testBit b = true := Nat.testBit_log2 hv
  have hv_hi : ∀ k, b < k → v.testBit k = false := fun k hk => by
    apply Nat.testBit_lt_two_pow
    have hlt : v < 2 ^ (b + 1) := Nat.lt_log2_self
    exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega))
  -- Split x and Nat.xor x v into low (mod 2^b), bit b, and high (div 2^(b+1)) parts!
  have hhi_eq : Nat.xor x v / 2 ^ (b + 1) = x / 2 ^ (b + 1) := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, testBit_natXor,
      hv_hi (k + (b + 1)) (by omega), Bool.xor_false]
  have hbit_xor : (Nat.xor x v).testBit b = !(x.testBit b) := by
    rw [testBit_natXor, hvb, Bool.xor_true]
  have hdecomp : ∀ n : ℕ, n = (n / 2 ^ (b + 1)) * 2 ^ (b + 1) +
      (if n.testBit b then 2 ^ b else 0) + n % 2 ^ b := by
    intro n
    have h1 := (Nat.div_add_mod n (2 ^ (b + 1))).symm
    have h2 : n % 2 ^ (b + 1) = (if n.testBit b then 2 ^ b else 0) + n % 2 ^ b := by
      have hdiv_mod : (n / 2 ^ b) % 2 = if n.testBit b then 1 else 0 := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hlt := Nat.mod_lt (n / 2 ^ b) (by norm_num : 0 < 2)
        cases h : (n / 2 ^ b) % 2 with
        | zero => simp
        | succ k =>
          have hk0 : k = 0 := by omega
          subst hk0; simp
      have h3 : n % (2 ^ b * 2) = 2 ^ b * ((n / 2 ^ b) % 2) + n % 2 ^ b := by
        have hdm := (Nat.div_add_mod n (2 ^ b)).symm
        have hdm2 := (Nat.div_add_mod (n / 2 ^ b) 2).symm
        have hlt1 : n % 2 ^ b < 2 ^ b := Nat.mod_lt _ (by positivity)
        have hlt2 : (n / 2 ^ b) % 2 ≤ 1 := by
          have := Nat.mod_lt (n / 2 ^ b) (by norm_num : 0 < 2); omega
        have hn : n = (2 ^ b * 2) * ((n / 2 ^ b) / 2) + (2 ^ b * ((n / 2 ^ b) % 2) + n % 2 ^ b) := by
          calc n = 2 ^ b * (n / 2 ^ b) + n % 2 ^ b := hdm
            _ = 2 ^ b * (2 * ((n / 2 ^ b) / 2) + (n / 2 ^ b) % 2) + n % 2 ^ b := by rw [← hdm2]
            _ = (2 ^ b * 2) * ((n / 2 ^ b) / 2) + (2 ^ b * ((n / 2 ^ b) % 2) + n % 2 ^ b) := by ring
        have hbound : 2 ^ b * ((n / 2 ^ b) % 2) + n % 2 ^ b < 2 ^ b * 2 := by
          have hle : 2 ^ b * ((n / 2 ^ b) % 2) ≤ 2 ^ b * 1 := Nat.mul_le_mul_left _ hlt2
          omega
        conv_lhs => rw [hn]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hbound]
      rw [pow_succ, h3, hdiv_mod]
      cases n.testBit b <;> simp
    linarith [mul_comm (2 ^ (b + 1)) (n / 2 ^ (b + 1))]
  have hx_eq := hdecomp x
  have hxv_eq := hdecomp (Nat.xor x v)
  rw [hhi_eq, hbit_xor] at hxv_eq
  have hmod1 : x % 2 ^ b < 2 ^ b := Nat.mod_lt _ (by positivity)
  have hmod2 : Nat.xor x v % 2 ^ b < 2 ^ b := Nat.mod_lt _ (by positivity)
  set Q := x / 2 ^ (b + 1) * 2 ^ (b + 1)
  set P := 2 ^ b
  set r1 := x % P
  set r2 := Nat.xor x v % P
  cases hxb : x.testBit b
  · simp only [hxb, Bool.not_false, ↓reduceIte, Bool.false_eq_true, add_zero] at hx_eq hxv_eq ⊢
    have h1 : x < Q + P := hx_eq.symm ▸ Nat.add_lt_add_left hmod1 Q
    have h2 : Q + P ≤ Nat.xor x v := hxv_eq.symm ▸ Nat.le_add_right (Q + P) r2
    have hlt : x < Nat.xor x v := lt_of_lt_of_le h1 h2
    exact ⟨fun h => absurd h (Nat.not_lt.mpr (le_of_lt hlt)), fun h => h.elim⟩
  · simp only [hxb, Bool.not_true, ↓reduceIte, Bool.false_eq_true, add_zero] at hx_eq hxv_eq ⊢
    have h1 : Nat.xor x v < Q + P := hxv_eq.symm ▸ Nat.add_lt_add_left hmod2 Q
    have h2 : Q + P ≤ x := hx_eq.symm ▸ Nat.le_add_right (Q + P) r1
    have hlt : Nat.xor x v < x := lt_of_lt_of_le h1 h2
    exact ⟨fun _ => trivial, fun _ => hlt⟩

/-- RREF invariant for `binRref`: positive masks `< 2^n`, distinct MSBs, and every row has `0`
    in the MSB column of every other row. -/
def IsBinRref (n : ℕ) (a : List ℕ) : Prop :=
  (∀ u ∈ a, 0 < u ∧ u < 2 ^ n) ∧
  (a.map Nat.log2).Nodup ∧
  (∀ u ∈ a, ∀ w ∈ a, u ≠ w → u.testBit (Nat.log2 w) = false)

lemma binRowSpace_subset_of_mem {n : ℕ} {w : List ℕ} {x : ℕ} (hx : x ∈ w) :
    binVec n x ∈ binRowSpace n w :=
  Submodule.subset_span ⟨x, hx, rfl⟩

lemma binRowSpace_mono {n : ℕ} {w z : List ℕ} (h : ∀ x ∈ w, binVec n x ∈ binRowSpace n z) :
    binRowSpace n w ≤ binRowSpace n z :=
  Submodule.span_le.mpr (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

lemma binRowSpace_append {n : ℕ} (w z : List ℕ) :
    binRowSpace n (w ++ z) = binRowSpace n w ⊔ binRowSpace n z := by
  unfold binRowSpace; rw [← Submodule.span_union]; congr 1; ext v
  simp only [Set.mem_ofPred_eq, Set.mem_union, List.mem_append]
  constructor
  · rintro ⟨x, hx | hx, rfl⟩
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨x, hx, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨x, Or.inl hx, rfl⟩
    · exact ⟨x, Or.inr hx, rfl⟩

lemma binRem_spec (n : ℕ) : ∀ (a : List ℕ) (v : ℕ),
    IsBinRref n a → v < 2 ^ n →
    binRem v a < 2 ^ n ∧
    binVec n (binRem v a) + binVec n v ∈ binRowSpace n a ∧
    (∀ u ∈ a, (binRem v a).testBit (Nat.log2 u) = false)
  | [], v, _, hv => by
    refine ⟨hv, ?_, fun _ h => by simp at h⟩
    have h0 : binVec n v + binVec n v = 0 := by
      ext i; simp only [Pi.add_apply, Pi.zero_apply, binVec]; cases v.testBit i.1 <;> rfl
    simp [binRem, h0]
  | u :: rest, v, ha, hv => by
    have hu_pos : 0 < u := (ha.1 u (List.mem_cons_self ..)).1
    have hu_lt : u < 2 ^ n := (ha.1 u (List.mem_cons_self ..)).2
    have hrest : IsBinRref n rest :=
      ⟨fun x hx => ha.1 x (List.mem_cons_of_mem _ hx),
       (List.nodup_cons.mp ha.2.1).2,
       fun x hx y hy hne => ha.2.2 x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hne⟩
    set v' := if Nat.xor v u < v then Nat.xor v u else v
    have hv'_lt : v' < 2 ^ n := by
      dsimp only [v']; split_ifs
      · exact Nat.xor_lt_two_pow hv hu_lt
      · exact hv
    have hv'_diff : binVec n v' + binVec n v ∈ binRowSpace n (u :: rest) := by
      dsimp only [v']; split_ifs
      · rw [binVec_xor]
        have heq : binVec n v + binVec n u + binVec n v = binVec n u := by
          ext i; simp only [Pi.add_apply, binVec]; cases v.testBit i.1 <;> cases u.testBit i.1 <;> rfl
        rw [heq]; exact binRowSpace_subset_of_mem (List.mem_cons_self ..)
      · have h0 : binVec n v + binVec n v = 0 := by
          ext i; simp only [Pi.add_apply, Pi.zero_apply, binVec]; cases v.testBit i.1 <;> rfl
        rw [h0]; exact Submodule.zero_mem _
    have hv'_bit_u : v'.testBit (Nat.log2 u) = false := by
      dsimp only [v']
      split_ifs with hlt
      · rw [testBit_natXor, Nat.testBit_log2 (Nat.ne_of_gt hu_pos),
          (xor_lt_iff_testBit_log2 v u (Nat.ne_of_gt hu_pos)).mp hlt]; rfl
      · by_contra htrue
        have ht : v.testBit (Nat.log2 u) = true := by cases h : v.testBit (Nat.log2 u) <;> simp_all
        exact hlt ((xor_lt_iff_testBit_log2 v u (Nat.ne_of_gt hu_pos)).mpr ht)
    obtain ⟨hlt, hdiff, hzeros⟩ := binRem_spec n rest v' hrest hv'_lt
    refine ⟨hlt, ?_, ?_⟩
    · have hsub : binRowSpace n rest ≤ binRowSpace n (u :: rest) :=
        binRowSpace_mono (fun x hx => binRowSpace_subset_of_mem (List.mem_cons_of_mem _ hx))
      have heq : binVec n (binRem v' rest) + binVec n v =
          (binVec n (binRem v' rest) + binVec n v') + (binVec n v' + binVec n v) := by
        ext i; simp only [Pi.add_apply, binVec]
        cases (binRem v' rest).testBit i.1 <;> cases v'.testBit i.1 <;> cases v.testBit i.1 <;> rfl
      change binVec n (binRem v' rest) + binVec n v ∈ binRowSpace n (u :: rest)
      rw [heq]
      exact Submodule.add_mem _ (hsub hdiff) hv'_diff
    · intro w hw
      rcases List.mem_cons.mp hw with hwu | hw'
      · rw [hwu]
        have hbu_lt : Nat.log2 u < n := by
          have hpow : 2 ^ Nat.log2 u ≤ u := Nat.log2_self_le (Nat.ne_of_gt hu_pos)
          by_contra hge; push Not at hge
          have : 2 ^ n ≤ 2 ^ Nat.log2 u := Nat.pow_le_pow_right (by norm_num) hge
          omega
        have hzero_rest : ∀ z ∈ binRowSpace n rest, z ⟨Nat.log2 u, hbu_lt⟩ = 0 := by
          intro z hz
          refine Submodule.span_induction ?_ rfl (fun _ _ _ _ ha' hb' => by simp [ha', hb'])
            (fun _ _ _ ha' => by simp [ha']) hz
          rintro _ ⟨x, hx, rfl⟩
          have hne : x ≠ u := by
            intro heq
            exact (List.nodup_cons.mp ha.2.1).1 (List.mem_map.mpr ⟨x, hx, congrArg Nat.log2 heq⟩)
          have hbit0 := ha.2.2 x (List.mem_cons_of_mem _ hx) u (List.mem_cons_self ..) hne
          simp [binVec, hbit0]
        have h0 := hzero_rest _ hdiff
        simp only [Pi.add_apply, binVec, hv'_bit_u, Bool.false_eq_true, ↓reduceIte, add_zero] at h0
        change (binRem v' rest).testBit (Nat.log2 u) = false
        cases hb : (binRem v' rest).testBit (Nat.log2 u)
        · rfl
        · simp [hb] at h0
      · exact hzeros w hw'

lemma insertDesc_mem_iff (v : ℕ) : ∀ (a : List ℕ) (x : ℕ), x ∈ insertDesc v a ↔ x = v ∨ x ∈ a
  | [], x => by simp [insertDesc]
  | y :: rest, x => by
    simp only [insertDesc]; split_ifs
    · simp only [List.mem_cons, insertDesc_mem_iff v rest x]; tauto
    · simp only [List.mem_cons]

lemma binRref_spec (n : ℕ) (rows : List ℕ) (hrows : ∀ x ∈ rows, x < 2 ^ n) :
    IsBinRref n (binRref rows) ∧ binRowSpace n (binRref rows) = binRowSpace n rows := by
  have hgo : ∀ (rs acc : List ℕ),
      (∀ x ∈ rs, x < 2 ^ n) → IsBinRref n acc →
      IsBinRref n (binRref.go rs acc) ∧ binRowSpace n (binRref.go rs acc) = binRowSpace n (rs ++ acc) := by
    intro rs
    induction rs with
    | nil => intro acc _ hacc; exact ⟨hacc, rfl⟩
    | cons r rest ih =>
      intro acc hrs hacc
      simp only [binRref.go]
      have hr_lt : r < 2 ^ n := hrs r (List.mem_cons_self ..)
      have hrest_lt : ∀ x ∈ rest, x < 2 ^ n := fun x hx => hrs x (List.mem_cons_of_mem _ hx)
      set v := binRem r acc
      obtain ⟨hv_lt, hv_diff, hv_zeros⟩ := binRem_spec n acc r hacc hr_lt
      by_cases hv0 : (v == 0) = true
      · simp only [hv0, ↓reduceIte]
        have hveq : v = 0 := by simpa using hv0
        obtain ⟨h1, h2⟩ := ih acc hrest_lt hacc
        refine ⟨h1, ?_⟩
        rw [h2]
        have hr_mem : binVec n r ∈ binRowSpace n acc := by
          change binVec n v + binVec n r ∈ binRowSpace n acc at hv_diff
          rw [hveq, binVec_zero, zero_add] at hv_diff; exact hv_diff
        apply le_antisymm
        · exact binRowSpace_mono (fun x hx => binRowSpace_subset_of_mem (List.mem_cons_of_mem _ hx))
        · refine binRowSpace_mono (fun x hx => ?_)
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact (binRowSpace_mono (fun u hu => binRowSpace_subset_of_mem (List.mem_append_right _ hu))) hr_mem
          · exact binRowSpace_subset_of_mem hx'
      · simp only [hv0, Bool.false_eq_true, ↓reduceIte]
        have hv_ne : v ≠ 0 := by simpa using hv0
        have hv_pos : 0 < v := Nat.pos_of_ne_zero hv_ne
        let f : ℕ → ℕ := fun x => let y := Nat.xor x v; if y < x then y else x
        set acc' := acc.map f
        have hlog2_f : ∀ x ∈ acc, Nat.log2 (f x) = Nat.log2 x ∧ 0 < f x ∧ f x < 2 ^ n := by
          intro x hx
          have hx_pos := (hacc.1 x hx).1
          have hx_lt := (hacc.1 x hx).2
          have hxv_bit : v.testBit (Nat.log2 x) = false := hv_zeros x hx
          have hne_log : Nat.log2 v ≠ Nat.log2 x := by
            intro heq; rw [← heq, Nat.testBit_log2 hv_ne] at hxv_bit; exact Bool.noConfusion hxv_bit
          dsimp only [f]
          split_ifs with hlt
          · have hx_bv : x.testBit (Nat.log2 v) = true := (xor_lt_iff_testBit_log2 x v hv_ne).mp hlt
            have hbv_lt_bx : Nat.log2 v < Nat.log2 x := by
              have hle : Nat.log2 v ≤ Nat.log2 x := by
                by_contra hgt; push Not at hgt
                have h2 : x < 2 ^ Nat.log2 v := by
                  have hlt1 : x < 2 ^ (Nat.log2 x + 1) := Nat.lt_log2_self
                  exact lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by norm_num) (by omega))
                rw [Nat.testBit_lt_two_pow h2] at hx_bv; exact Bool.noConfusion hx_bv
              omega
            have hxor_bx : (Nat.xor x v).testBit (Nat.log2 x) = true := by
              rw [testBit_natXor, Nat.testBit_log2 (Nat.ne_of_gt hx_pos), hxv_bit]; rfl
            have hxor_pos : 0 < Nat.xor x v := by
              by_contra h0; push Not at h0
              have : Nat.xor x v = 0 := by omega
              rw [this, Nat.zero_testBit] at hxor_bx; exact Bool.noConfusion hxor_bx
            have hxor_lt_hi : Nat.xor x v < 2 ^ (Nat.log2 x + 1) :=
              Nat.xor_lt_two_pow Nat.lt_log2_self
                (lt_of_lt_of_le Nat.lt_log2_self
                  (Nat.pow_le_pow_right (by norm_num) (by omega)))
            have hxor_ge_lo : 2 ^ Nat.log2 x ≤ Nat.xor x v := by
              by_contra hlt2; push Not at hlt2
              rw [Nat.testBit_lt_two_pow hlt2] at hxor_bx; exact Bool.noConfusion hxor_bx
            have hlog_eq : Nat.log2 (Nat.xor x v) = Nat.log2 x := by
              apply le_antisymm
              · have := (Nat.log2_lt (Nat.ne_of_gt hxor_pos)).mpr hxor_lt_hi; omega
              · exact (Nat.le_log2 (Nat.ne_of_gt hxor_pos)).mpr hxor_ge_lo
            exact ⟨hlog_eq, hxor_pos, Nat.xor_lt_two_pow hx_lt hv_lt⟩
          · exact ⟨rfl, hx_pos, hx_lt⟩
        have hf_bit_v : ∀ x ∈ acc, (f x).testBit (Nat.log2 v) = false := by
          intro x _
          dsimp only [f]
          split_ifs with hlt
          · rw [testBit_natXor, (xor_lt_iff_testBit_log2 x v hv_ne).mp hlt, Nat.testBit_log2 hv_ne]; rfl
          · by_contra htrue
            have ht : x.testBit (Nat.log2 v) = true := by cases h : x.testBit (Nat.log2 v) <;> simp_all
            exact hlt ((xor_lt_iff_testBit_log2 x v hv_ne).mpr ht)
        have hmap_log2 : acc'.map Nat.log2 = acc.map Nat.log2 := by
          simp only [acc', List.map_map]
          exact List.map_congr_left (fun x hx => (hlog2_f x hx).1)
        have hnew_rref : IsBinRref n (insertDesc v acc') := by
          refine ⟨?_, ?_, ?_⟩
          · intro u hu
            rcases (insertDesc_mem_iff v acc' u).mp hu with rfl | hu'
            · exact ⟨hv_pos, hv_lt⟩
            · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu'
              exact (hlog2_f x hx).2
          · -- Nodup of log2s
            have hv_not_mem : Nat.log2 v ∉ acc'.map Nat.log2 := by
              rw [hmap_log2]; intro hm
              obtain ⟨x, hx, hxeq⟩ := List.mem_map.mp hm
              have h0 := hv_zeros x hx
              rw [hxeq, Nat.testBit_log2 hv_ne] at h0; exact Bool.noConfusion h0
            have hperm : ∀ l : List ℕ, List.Perm (insertDesc v l) (v :: l) := by
              intro l; induction l with
              | nil => exact List.Perm.refl _
              | cons y ys ihy =>
                simp only [insertDesc]; split_ifs
                · exact (ihy.cons y).trans (List.Perm.swap v y ys)
                · exact List.Perm.refl _
            have hnd_cons : ((v :: acc').map Nat.log2).Nodup := by
              simp only [List.map_cons, List.nodup_cons, hmap_log2]
              exact ⟨by rwa [← hmap_log2], hacc.2.1⟩
            exact hnd_cons.perm ((hperm acc').symm.map Nat.log2)
          · intro u hu w hw hne
            rcases (insertDesc_mem_iff v acc' u).mp hu with rfl | hu' <;>
              rcases (insertDesc_mem_iff v acc' w).mp hw with rfl | hw'
            · exact (hne rfl).elim
            · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw'
              rw [(hlog2_f y hy).1]; exact hv_zeros y hy
            · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu'
              exact hf_bit_v x hx
            · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu'
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw'
              rw [(hlog2_f y hy).1]
              have hxy : x ≠ y := fun h => hne (by rw [h])
              dsimp only [f]
              split_ifs
              · rw [testBit_natXor, hacc.2.2 x hx y hy hxy, hv_zeros y hy]; rfl
              · exact hacc.2.2 x hx y hy hxy
        obtain ⟨h1, h2⟩ := ih (insertDesc v acc') hrest_lt hnew_rref
        refine ⟨h1, ?_⟩
        rw [h2, binRowSpace_append]
        have hins_sp : binRowSpace n (insertDesc v acc') = binRowSpace n (r :: acc) := by
          have h1s : binRowSpace n (insertDesc v acc') = binRowSpace n (v :: acc') := by
            apply le_antisymm <;> refine binRowSpace_mono (fun z hz => binRowSpace_subset_of_mem ?_)
            · rcases (insertDesc_mem_iff v acc' z).mp hz with rfl | hz'
              · exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ hz'
            · rcases List.mem_cons.mp hz with rfl | hz'
              · exact (insertDesc_mem_iff v acc' v).mpr (Or.inl rfl)
              · exact (insertDesc_mem_iff v acc' z).mpr (Or.inr hz')
          have h2s : binRowSpace n (v :: acc') = binRowSpace n (v :: acc) := by
            apply le_antisymm
            · refine binRowSpace_mono (fun z hz => ?_)
              rcases List.mem_cons.mp hz with rfl | hz'
              · exact binRowSpace_subset_of_mem (List.mem_cons_self ..)
              · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz'
                dsimp only [f]; split_ifs
                · rw [binVec_xor]
                  exact Submodule.add_mem _ (binRowSpace_subset_of_mem (List.mem_cons_of_mem _ hx))
                    (binRowSpace_subset_of_mem (List.mem_cons_self ..))
                · exact binRowSpace_subset_of_mem (List.mem_cons_of_mem _ hx)
            · refine binRowSpace_mono (fun z hz => ?_)
              rcases List.mem_cons.mp hz with rfl | hz'
              · exact binRowSpace_subset_of_mem (List.mem_cons_self ..)
              · have hfx_mem : binVec n (f z) ∈ binRowSpace n (v :: acc') :=
                  binRowSpace_subset_of_mem (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨z, hz', rfl⟩))
                dsimp only [f] at hfx_mem
                split_ifs at hfx_mem
                · rw [binVec_xor] at hfx_mem
                  have heq : binVec n z = (binVec n z + binVec n v) + binVec n v := by
                    ext i; simp only [Pi.add_apply, binVec]; cases z.testBit i.1 <;> cases v.testBit i.1 <;> rfl
                  rw [heq]
                  exact Submodule.add_mem _ hfx_mem (binRowSpace_subset_of_mem (List.mem_cons_self ..))
                · exact hfx_mem
          rw [h1s, h2s]
          apply le_antisymm
          · refine binRowSpace_mono (fun z hz => ?_)
            rcases List.mem_cons.mp hz with hzv | hz'
            · rw [hzv]
              have heq : binVec n v = (binVec n v + binVec n r) + binVec n r := by
                ext i; simp only [Pi.add_apply, binVec]; cases v.testBit i.1 <;> cases r.testBit i.1 <;> rfl
              rw [heq]
              exact Submodule.add_mem _
                ((binRowSpace_mono (fun u hu => binRowSpace_subset_of_mem (List.mem_cons_of_mem _ hu))) hv_diff)
                (binRowSpace_subset_of_mem (List.mem_cons_self ..))
            · exact binRowSpace_subset_of_mem (List.mem_cons_of_mem _ hz')
          · refine binRowSpace_mono (fun z hz => ?_)
            rcases List.mem_cons.mp hz with hzr | hz'
            · rw [hzr]
              have heq : binVec n r = (binVec n v + binVec n r) + binVec n v := by
                ext i; simp only [Pi.add_apply, binVec]; cases v.testBit i.1 <;> cases r.testBit i.1 <;> rfl
              rw [heq]
              exact Submodule.add_mem _
                ((binRowSpace_mono (fun u hu => binRowSpace_subset_of_mem (List.mem_cons_of_mem _ hu))) hv_diff)
                (binRowSpace_subset_of_mem (List.mem_cons_self ..))
            · exact binRowSpace_subset_of_mem (List.mem_cons_of_mem _ hz')
        rw [hins_sp]
        change binRowSpace n rest ⊔ binRowSpace n ([r] ++ acc) = binRowSpace n ([r] ++ (rest ++ acc))
        rw [binRowSpace_append, binRowSpace_append, binRowSpace_append, sup_left_comm]
  have hinit : IsBinRref n [] := ⟨by simp, List.nodup_nil, by simp⟩
  simpa [binRref] using hgo rows [] hrows hinit

lemma isBinRref_linearIndependent (n : ℕ) (a : List ℕ) (ha : IsBinRref n a) :
    LinearIndependent (ZMod 2) (fun j : Fin a.length => binVec n (a.get j)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j₀
  have hj₀_mem := List.get_mem a j₀
  have hpos := (ha.1 _ hj₀_mem).1
  have hlt := (ha.1 _ hj₀_mem).2
  have hb_lt : Nat.log2 (a.get j₀) < n := by
    have hpow := Nat.log2_self_le (Nat.ne_of_gt hpos)
    by_contra hge; push Not at hge
    exact not_lt_of_ge (le_trans (Nat.pow_le_pow_right (by norm_num) hge) hpow) hlt
  have hval := congrFun hg ⟨Nat.log2 (a.get j₀), hb_lt⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
  have hterm : ∀ j : Fin a.length,
      g j * binVec n (a.get j) ⟨Nat.log2 (a.get j₀), hb_lt⟩ = if j = j₀ then g j₀ else 0 := by
    intro j
    by_cases hjj : j = j₀
    · subst hjj
      have htb := Nat.testBit_log2 (Nat.ne_of_gt hpos)
      simp only [binVec, htb, ↓reduceIte, mul_one]
    · have hne : a.get j ≠ a.get j₀ := by
        intro heq
        have hnd := List.nodup_iff_injective_get.mp ha.2.1
        have hget : (a.map Nat.log2).get (j.cast (by simp)) = (a.map Nat.log2).get (j₀.cast (by simp)) := by
          simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]
          simp only [List.get_eq_getElem] at heq
          rw [heq]
        exact hjj (Fin.ext (by simpa using congrArg Fin.val (hnd hget)))
      have htb := ha.2.2 _ (List.get_mem a j) _ hj₀_mem hne
      simp only [binVec, htb, Bool.false_eq_true, ↓reduceIte, mul_zero, hjj]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hval
  exact hval

lemma isBinRref_finrank (n : ℕ) (a : List ℕ) (ha : IsBinRref n a) :
    Module.finrank (ZMod 2) (binRowSpace n a) = a.length := by
  have hli := isBinRref_linearIndependent n a ha
  have hspan : Submodule.span (ZMod 2) (Set.range (fun j : Fin a.length => binVec n (a.get j))) =
      binRowSpace n a := by
    unfold binRowSpace; congr 1; ext v; simp only [Set.mem_range, Set.mem_ofPred_eq]
    exact ⟨fun ⟨j, hj⟩ => ⟨a.get j, List.get_mem _ j, hj.symm⟩,
           fun ⟨x, hx, hv⟩ => let ⟨j, hj⟩ := List.mem_iff_get.mp hx; ⟨j, hj ▸ hv.symm⟩⟩
  rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]

lemma binRem_eq_zero_iff (n : ℕ) (a : List ℕ) (ha : IsBinRref n a) (v : ℕ) (hv : v < 2 ^ n) :
    binRem v a = 0 ↔ binVec n v ∈ binRowSpace n a := by
  obtain ⟨hrem_lt, hdiff, hzeros⟩ := binRem_spec n a v ha hv
  constructor
  · intro h0; rw [h0, binVec_zero, zero_add] at hdiff; exact hdiff
  · intro hmem
    have hrem_mem : binVec n (binRem v a) ∈ binRowSpace n a := by
      have heq : binVec n (binRem v a) = (binVec n (binRem v a) + binVec n v) + binVec n v := by
        ext i; simp only [Pi.add_apply, binVec]; cases (binRem v a).testBit i.1 <;> cases v.testBit i.1 <;> rfl
      rw [heq]; exact Submodule.add_mem _ hdiff hmem
    have hspan : binRowSpace n a = Submodule.span (ZMod 2) (Set.range (fun j : Fin a.length => binVec n (a.get j))) := by
      unfold binRowSpace; congr 1; ext w; simp only [Set.mem_range, Set.mem_ofPred_eq]
      exact ⟨fun ⟨x, hx, hw⟩ => let ⟨j, hj⟩ := List.mem_iff_get.mp hx; ⟨j, hj ▸ hw.symm⟩,
             fun ⟨j, hj⟩ => ⟨a.get j, List.get_mem _ j, hj.symm⟩⟩
    rw [hspan, Submodule.mem_span_range_iff_exists_fun] at hrem_mem
    obtain ⟨c, hc⟩ := hrem_mem
    have hc0 : ∀ j : Fin a.length, c j = 0 := by
      intro j₀
      have hj₀_mem := List.get_mem a j₀
      have hpos := (ha.1 _ hj₀_mem).1
      have hlt := (ha.1 _ hj₀_mem).2
      have hb_lt : Nat.log2 (a.get j₀) < n := by
        have hpow := Nat.log2_self_le (Nat.ne_of_gt hpos)
        by_contra hge; push Not at hge
        exact not_lt_of_ge (le_trans (Nat.pow_le_pow_right (by norm_num) hge) hpow) hlt
      have hval := congrFun hc ⟨Nat.log2 (a.get j₀), hb_lt⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hval
      have hterm : ∀ j : Fin a.length,
          c j * binVec n (a.get j) ⟨Nat.log2 (a.get j₀), hb_lt⟩ = if j = j₀ then c j₀ else 0 := by
        intro j; by_cases hjj : j = j₀
        · subst hjj
          have htb := Nat.testBit_log2 (Nat.ne_of_gt hpos)
          simp only [binVec, htb, ↓reduceIte, mul_one]
        · have hne : a.get j ≠ a.get j₀ := by
            intro heq
            have hnd := List.nodup_iff_injective_get.mp ha.2.1
            have hget : (a.map Nat.log2).get (j.cast (by simp)) = (a.map Nat.log2).get (j₀.cast (by simp)) := by
              simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]
              simp only [List.get_eq_getElem] at heq
              rw [heq]
            exact hjj (Fin.ext (by simpa using congrArg Fin.val (hnd hget)))
          have htb := ha.2.2 _ (List.get_mem a j) _ hj₀_mem hne
          simp only [binVec, htb, Bool.false_eq_true, ↓reduceIte, mul_zero, hjj]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hval
      rw [hval]
      have hz0 := hzeros _ hj₀_mem
      simp only [binVec, hz0, Bool.false_eq_true, ↓reduceIte]
    have hv0 : binVec n (binRem v a) = 0 := by rw [← hc]; simp [hc0]
    exact (binVec_eq_zero_iff n _ hrem_lt).mp hv0

/-! ### Binary Block Factorization, Relabeling, and Posterior Reduction -/

lemma binSupport_testBit_of_mem : ∀ (w : List ℕ) (x : ℕ), x ∈ w → ∀ (k : ℕ),
    x.testBit k = true → (binSupport w).testBit k = true := by
  have hfold : ∀ (l : List ℕ) (acc k : ℕ),
      (acc.testBit k = true ∨ ∃ x ∈ l, x.testBit k = true) →
      (l.foldl (fun a y => a ||| y) acc).testBit k = true := by
    intro l
    induction l with
    | nil =>
      rintro acc k (ha | ⟨_, hx, _⟩)
      · exact ha
      · simp at hx
    | cons y ys ih =>
      intro acc k h
      simp only [List.foldl_cons]
      refine ih (acc ||| y) k ?_
      rcases h with ha | ⟨x, hx, hxk⟩
      · exact Or.inl (by rw [Nat.testBit_or, ha]; rfl)
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inl (by rw [Nat.testBit_or, hxk, Bool.or_true])
        · exact Or.inr ⟨x, hx', hxk⟩
  intro w x hx k hxk
  exact hfold w 0 k (Or.inr ⟨x, hx, hxk⟩)

lemma binSupport_lt_two_pow (n : ℕ) (w : List ℕ) (hw : ∀ x ∈ w, x < 2 ^ n) :
    binSupport w < 2 ^ n := by
  have hfold : ∀ (l : List ℕ) (acc : ℕ), acc < 2 ^ n → (∀ x ∈ l, x < 2 ^ n) →
      l.foldl (fun a y => a ||| y) acc < 2 ^ n := by
    intro l; induction l with
    | nil => intro acc ha _; exact ha
    | cons y ys ih =>
      intro acc ha hl
      simp only [List.foldl_cons]
      exact ih (acc ||| y) (Nat.or_lt_two_pow ha (hl y (List.mem_cons_self ..)))
        (fun x hx => hl x (List.mem_cons_of_mem _ hx))
  exact hfold w 0 (by positivity) hw

lemma binPopcount_eq_card_bits (m : ℕ) (_hm : m < 2 ^ 12) :
    binPopcount m = ((Finset.range 12).filter (fun i => m.testBit i)).card := by
  have haux : ∀ (k a : ℕ),
      binPopcountAux k a = ((Finset.range k).filter (fun i => a.testBit i)).card := by
    intro k
    induction k with
    | zero => intro a; simp [binPopcountAux]
    | succ k ih =>
      intro a
      simp only [binPopcountAux, ih (a / 2)]
      have hcard : ((Finset.range (k + 1)).filter (fun i => a.testBit i)).card =
          (if a.testBit 0 then 1 else 0) +
          ((Finset.range k).filter (fun i => (a / 2).testBit i)).card := by
        rw [Finset.range_eq_Ico]
        have hsplit : Finset.Ico 0 (k + 1) = insert 0 ((Finset.range k).image (· + 1)) := by
          ext j; simp only [Finset.mem_Ico, Nat.zero_le, true_and, Finset.mem_insert,
            Finset.mem_image, Finset.mem_range]
          cases j with
          | zero => simp
          | succ m => simp
        rw [hsplit, Finset.filter_insert]
        have hnotmem : 0 ∉ ((Finset.range k).image (· + 1)).filter (fun i => a.testBit i) := by
          simp
        have himg : (((Finset.range k).image (· + 1)).filter (fun i => a.testBit i)).card =
            ((Finset.range k).filter (fun i => (a / 2).testBit i)).card := by
          rw [Finset.filter_image]
          rw [Finset.card_image_of_injective _ (fun x y h => by omega)]
          congr 1; ext i; simp only [Nat.testBit_succ]
        split_ifs with h0
        · rw [Finset.card_insert_of_notMem hnotmem, himg]; omega
        · rw [himg]; omega
      rw [hcard]
      have hmod : a % 2 = if a.testBit 0 then 1 else 0 := by
        rw [Nat.testBit_zero]
        simp only [decide_eq_true_eq]
        have := Nat.mod_lt a (by norm_num : 0 < 2)
        split_ifs <;> omega
      rw [hmod]
  exact haux 12 m

lemma binBitLen_ge_of_lt (m : ℕ) (hm : m < 2 ^ 12) : m < 2 ^ binBitLen m := by
  have haux : ∀ (k a : ℕ), a < 2 ^ k → a < 2 ^ binBitLenAux k a := by
    intro k
    induction k with
    | zero =>
      intro a ha
      have ha0 : a = 0 := by omega
      subst ha0; simp [binBitLenAux]
    | succ k ih =>
      intro a ha
      simp only [binBitLenAux]
      split_ifs with h0
      · have ha0 : a = 0 := by simpa using h0
        subst ha0; norm_num
      · have hdiv : a / 2 < 2 ^ k := by rw [pow_succ'] at ha; omega
        have hlt := ih (a / 2) hdiv
        rw [add_comm 1, pow_succ']
        omega
  exact haux 12 m hm

private lemma bool_or_and_eq_false {a b c : Bool} (h1 : (a && c) = false) (h2 : (b && c) = false) :
    ((a || b) && c) = false := by cases a <;> cases b <;> cases c <;> simp_all

private lemma bool_and_left_of_or_and {a b c : Bool} (h : ((a || b) && c) = (a || b)) :
    (a && c) = a := by cases a <;> cases b <;> cases c <;> simp_all

private lemma bool_and_right_of_or_and {a b c : Bool} (h : ((a || b) && c) = (a || b)) :
    (b && c) = b := by cases a <;> cases b <;> cases c <;> simp_all

private lemma bool_and_trans {a b c : Bool} (h1 : (a && b) = a) (h2 : (b && c) = b) :
    (a && c) = a := by cases a <;> cases b <;> cases c <;> simp_all

private lemma bool_and_eq_false_of_le {a b c : Bool} (h1 : (a && b) = a) (h2 : (b && c) = false) :
    (a && c) = false := by cases a <;> cases b <;> cases c <;> simp_all

lemma binBlocks_spec (w : List ℕ) (hw_pos : ∀ x ∈ w, 0 < x) :
    (∀ b ∈ binBlocks w, 0 < b) ∧
    (∀ b₁ ∈ binBlocks w, ∀ b₂ ∈ binBlocks w, b₁ = b₂ ∨ (b₁ &&& b₂) = 0) ∧
    (binBlocks w).Nodup ∧
    (∀ x ∈ w, ∃ b ∈ binBlocks w, (x &&& b) = x ∧ ∀ b' ∈ binBlocks w, b' ≠ b → (x &&& b') = 0) ∧
    binSupport (binBlocks w) = binSupport w := by
  -- Prove invariant of binBlocks.go on any accumulator ans
  have hinv : ∀ (rs ans : List ℕ),
      (∀ x ∈ rs, 0 < x) →
      (∀ b ∈ ans, 0 < b) →
      ans.Pairwise (fun b₁ b₂ => (b₁ &&& b₂) = 0) →
      let out := binBlocks.go rs ans
      (∀ b ∈ out, 0 < b) ∧
      out.Pairwise (fun b₁ b₂ => (b₁ &&& b₂) = 0) ∧
      (∀ x ∈ rs, ∃ b ∈ out, (x &&& b) = x) ∧
      (∀ b₀ ∈ ans, ∃ b ∈ out, (b₀ &&& b) = b₀) ∧
      binSupport out = (binSupport ans ||| binSupport rs) := by
    intro rs
    induction rs with
    | nil =>
      intro ans _ hpos hpw
      refine ⟨hpos, hpw, by simp, fun b₀ hb₀ => ⟨b₀, hb₀, Nat.and_self b₀⟩, ?_⟩
      simp [binBlocks.go, binSupport]
    | cons x rest ih =>
      intro ans hrs hpos hpw
      have hx_pos : 0 < x := hrs x (List.mem_cons_self ..)
      have hrest_pos : ∀ y ∈ rest, 0 < y := fun y hy => hrs y (List.mem_cons_of_mem _ hy)
      -- Analyze the foldl step merging blocks overlapping x
      have hfold : ∀ (l : List ℕ) (cur : ℕ) (ks : List ℕ),
          0 < cur →
          (∀ b ∈ l, 0 < b) →
          (∀ b ∈ ks, 0 < b ∧ (cur &&& b) = 0) →
          l.Pairwise (fun b₁ b₂ => (b₁ &&& b₂) = 0) →
          ks.Pairwise (fun b₁ b₂ => (b₁ &&& b₂) = 0) →
          (∀ b₁ ∈ ks, ∀ b₂ ∈ l, (b₁ &&& b₂) = 0) →
          let res := l.foldl (fun (c, k) b => if (c &&& b) != 0 then (c ||| b, k) else (c, k ++ [b])) (cur, ks)
          0 < res.1 ∧
          (cur &&& res.1) = cur ∧
          (∀ b ∈ res.2, 0 < b ∧ (res.1 &&& b) = 0) ∧
          res.2.Pairwise (fun b₁ b₂ => (b₁ &&& b₂) = 0) ∧
          (∀ b ∈ l, (b &&& res.1) = b ∨ b ∈ res.2) ∧
          (∀ b ∈ ks, b ∈ res.2) ∧
          (res.1 ||| binSupport res.2) = (cur ||| binSupport ks ||| binSupport l) := by
        intro l
        induction l with
        | nil =>
          intro cur ks hcur _ hks _ hpw_k _
          refine ⟨hcur, Nat.and_self cur, hks, hpw_k, by simp, fun _ hb => hb, ?_⟩
          simp [binSupport]
        | cons b bs ihb =>
          intro cur ks hcur hl hks hpw_l hpw_k hdisj_kl
          have hb_pos : 0 < b := hl b (List.mem_cons_self ..)
          have hbs_pos : ∀ y ∈ bs, 0 < y := fun y hy => hl y (List.mem_cons_of_mem _ hy)
          obtain ⟨hb_disj_bs, hpw_bs⟩ := List.pairwise_cons.mp hpw_l
          simp only [List.foldl_cons]
          by_cases hov : ((cur &&& b) != 0) = true
          · simp only [hov, ↓reduceIte]
            have hcur'_pos : 0 < cur ||| b := by
              by_contra h0; push Not at h0
              have : cur ||| b = 0 := by omega
              have hc0 : cur = 0 := by
                apply Nat.eq_of_testBit_eq; intro k
                have := congrArg (fun n => n.testBit k) this
                rw [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at this
                rw [Nat.zero_testBit]; exact this.1
              omega
            have hks' : ∀ y ∈ ks, 0 < y ∧ ((cur ||| b) &&& y) = 0 := by
              intro y hy
              refine ⟨(hks y hy).1, ?_⟩
              apply Nat.eq_of_testBit_eq; intro k
              rw [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit]
              have h1 := congrArg (fun n => n.testBit k) (hks y hy).2
              have h2 := congrArg (fun n => n.testBit k) (hdisj_kl y hy b (List.mem_cons_self ..))
              rw [Nat.testBit_and, Nat.zero_testBit] at h1 h2
              rw [Bool.and_comm] at h2
              exact bool_or_and_eq_false h1 h2
            have hrec := ihb (cur ||| b) ks hcur'_pos hbs_pos hks' hpw_bs hpw_k
              (fun y hy z hz => hdisj_kl y hy z (List.mem_cons_of_mem _ hz))
            obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := hrec
            refine ⟨r1, ?_, r3, r4, ?_, r6, ?_⟩
            · apply Nat.eq_of_testBit_eq; intro k
              have h2 := congrArg (fun n => n.testBit k) r2
              rw [Nat.testBit_and, Nat.testBit_or] at h2
              rw [Nat.testBit_and]
              exact bool_and_left_of_or_and h2
            · intro y hy
              rcases List.mem_cons.mp hy with hyb | hy'
              · rw [hyb]; left; apply Nat.eq_of_testBit_eq; intro k
                have h2 := congrArg (fun n => n.testBit k) r2
                rw [Nat.testBit_and, Nat.testBit_or] at h2
                rw [Nat.testBit_and]
                exact bool_and_right_of_or_and h2
              · exact r5 y hy'
            · rw [r7]
              have hbs_sup : binSupport (b :: bs) = b ||| binSupport bs := by
                have hfl : ∀ (t : List ℕ) (a : ℕ), t.foldl (· ||| ·) a = a ||| binSupport t := by
                  intro t; induction t with
                  | nil => intro a; simp [binSupport]
                  | cons z zs ihz =>
                    intro a; simp only [List.foldl_cons, binSupport]
                    rw [ihz (a ||| z), ihz (0 ||| z), Nat.zero_or, Nat.or_assoc]
                simpa [binSupport, List.foldl_cons] using hfl bs b
              rw [hbs_sup]
              apply Nat.eq_of_testBit_eq; intro k
              simp only [Nat.testBit_or]
              cases cur.testBit k <;> cases b.testBit k <;> cases (binSupport ks).testBit k <;>
                cases (binSupport bs).testBit k <;> rfl
          · simp only [hov, Bool.false_eq_true, ↓reduceIte]
            have hcur_b : (cur &&& b) = 0 := by simpa using hov
            have hks' : ∀ y ∈ ks ++ [b], 0 < y ∧ (cur &&& y) = 0 := by
              intro y hy; simp only [List.mem_append, List.mem_singleton] at hy
              rcases hy with hy | rfl
              · exact hks y hy
              · exact ⟨hb_pos, hcur_b⟩
            have hpw_k' : (ks ++ [b]).Pairwise (fun b₁ b₂ => (b₁ &&& b₂) = 0) := by
              rw [List.pairwise_append]
              exact ⟨hpw_k, List.pairwise_singleton _ _, fun y hy z hz => by
                rw [List.mem_singleton.mp hz]
                exact hdisj_kl y hy b (List.mem_cons_self ..)⟩
            have hdisj_kl' : ∀ y ∈ ks ++ [b], ∀ z ∈ bs, (y &&& z) = 0 := by
              intro y hy z hz
              simp only [List.mem_append, List.mem_singleton] at hy
              rcases hy with hy | hyb
              · exact hdisj_kl y hy z (List.mem_cons_of_mem _ hz)
              · rw [hyb]; exact hb_disj_bs z hz
            have hrec := ihb cur (ks ++ [b]) hcur hbs_pos hks' hpw_bs hpw_k' hdisj_kl'
            obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := hrec
            refine ⟨r1, r2, r3, r4, ?_, fun y hy => r6 y (List.mem_append_left _ hy), ?_⟩
            · intro y hy
              rcases List.mem_cons.mp hy with hyb | hy'
              · rw [hyb]; exact Or.inr (r6 b (by simp))
              · exact r5 y hy'
            · rw [r7]
              have hfl : ∀ (t : List ℕ) (a : ℕ), t.foldl (· ||| ·) a = a ||| binSupport t := by
                intro t; induction t with
                | nil => intro a; simp [binSupport]
                | cons z zs ihz =>
                  intro a; simp only [List.foldl_cons, binSupport]
                  rw [ihz (a ||| z), ihz (0 ||| z), Nat.zero_or, Nat.or_assoc]
              have hbs_sup : binSupport (b :: bs) = b ||| binSupport bs := by
                simpa [binSupport, List.foldl_cons] using hfl bs b
              have hks_sup : binSupport (ks ++ [b]) = binSupport ks ||| b := by
                simp [binSupport, List.foldl_append]
              rw [hbs_sup, hks_sup]
              apply Nat.eq_of_testBit_eq; intro k
              simp only [Nat.testBit_or]
              cases cur.testBit k <;> cases b.testBit k <;> cases (binSupport ks).testBit k <;>
                cases (binSupport bs).testBit k <;> rfl
      set step := ans.foldl (fun (c, k) b => if (c &&& b) != 0 then (c ||| b, k) else (c, k ++ [b])) (x, [])
      obtain ⟨s1, s2, s3, s4, s5, _, s7⟩ := hfold ans x [] hx_pos hpos (by simp) hpw List.Pairwise.nil (by simp)
      have hpos' : ∀ b ∈ step.2 ++ [step.1], 0 < b := by
        intro b hb; simp only [List.mem_append, List.mem_singleton] at hb
        rcases hb with hb | rfl
        · exact (s3 b hb).1
        · exact s1
      have hpw' : (step.2 ++ [step.1]).Pairwise (fun b₁ b₂ => (b₁ &&& b₂) = 0) := by
        rw [List.pairwise_append]
        refine ⟨s4, List.pairwise_singleton _ _, fun y hy z hz => ?_⟩
        simp only [List.mem_singleton] at hz; subst hz
        rw [Nat.and_comm]; exact (s3 y hy).2
      have hrec := ih (step.2 ++ [step.1]) hrest_pos hpos' hpw'
      obtain ⟨r1, r2, r3, r4, r5⟩ := hrec
      simp only [binBlocks.go]
      refine ⟨r1, r2, ?_, ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with hyx | hy'
        · rw [hyx]
          obtain ⟨b, hb, hsub⟩ := r4 step.1 (by simp)
          refine ⟨b, hb, ?_⟩
          apply Nat.eq_of_testBit_eq; intro k
          have h1 := congrArg (fun n => n.testBit k) s2
          have h2 := congrArg (fun n => n.testBit k) hsub
          rw [Nat.testBit_and] at h1 h2 ⊢
          exact bool_and_trans h1 h2
        · exact r3 y hy'
      · intro b₀ hb₀
        rcases s5 b₀ hb₀ with hsub1 | hmem2
        · obtain ⟨b, hb, hsub2⟩ := r4 step.1 (by simp)
          refine ⟨b, hb, ?_⟩
          apply Nat.eq_of_testBit_eq; intro k
          have h1 := congrArg (fun n => n.testBit k) hsub1
          have h2 := congrArg (fun n => n.testBit k) hsub2
          rw [Nat.testBit_and] at h1 h2 ⊢
          exact bool_and_trans h1 h2
        · exact r4 b₀ (List.mem_append_left _ hmem2)
      · rw [r5]
        have hsup_app : binSupport (step.2 ++ [step.1]) = binSupport step.2 ||| step.1 := by
          simp [binSupport, List.foldl_append]
        have hfl : ∀ (t : List ℕ) (a : ℕ), t.foldl (· ||| ·) a = a ||| binSupport t := by
          intro t; induction t with
          | nil => intro a; simp [binSupport]
          | cons z zs ihz =>
            intro a; simp only [List.foldl_cons, binSupport]
            rw [ihz (a ||| z), ihz (0 ||| z), Nat.zero_or, Nat.or_assoc]
        have hsup_cons : binSupport (x :: rest) = x ||| binSupport rest := by
          simpa [binSupport, List.foldl_cons] using hfl rest x
        have s7' : (step.1 ||| binSupport step.2) = (x ||| binSupport ans) := by
          change (step.1 ||| binSupport step.2) = x ||| 0 ||| binSupport ans at s7
          rwa [Nat.or_zero] at s7
        rw [hsup_app, hsup_cons]
        apply Nat.eq_of_testBit_eq; intro k
        have h7 := congrArg (fun n => n.testBit k) s7'
        simp only [Nat.testBit_or] at h7 ⊢
        rw [Bool.or_comm ((binSupport step.2).testBit k), h7]
        cases x.testBit k <;> cases (binSupport ans).testBit k <;> cases (binSupport rest).testBit k <;> rfl
  obtain ⟨hpos, hpw, hcov, _, hsup⟩ := hinv w [] hw_pos (by simp) List.Pairwise.nil
  have hdisj : ∀ b₁ ∈ binBlocks w, ∀ b₂ ∈ binBlocks w, b₁ = b₂ ∨ (b₁ &&& b₂) = 0 := by
    intro b₁ h1 b₂ h2
    by_cases heq : b₁ = b₂
    · exact Or.inl heq
    · right
      have hpw_forall := List.pairwise_iff_get.mp hpw
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp h1
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp h2
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [← hi, ← hj]; exact hpw_forall i j hij
      · exact (heq (hi.symm.trans hj)).elim
      · rw [← hi, ← hj, Nat.and_comm]; exact hpw_forall j i hji
  have hnd : (binBlocks w).Nodup := by
    refine List.Pairwise.imp_of_mem ?_ hpw
    intro b₁ b₂ h1 _ hdisj12 heq
    subst heq
    rw [Nat.and_self] at hdisj12
    have := hpos b₁ h1; omega
  have huniq : ∀ x ∈ w, ∃ b ∈ binBlocks w, (x &&& b) = x ∧ ∀ b' ∈ binBlocks w, b' ≠ b → (x &&& b') = 0 := by
    intro x hx
    obtain ⟨b, hb, hxb⟩ := hcov x hx
    refine ⟨b, hb, hxb, fun b' hb' hne => ?_⟩
    have hbb' : (b &&& b') = 0 := (hdisj b hb b' hb').resolve_left (Ne.symm hne)
    apply Nat.eq_of_testBit_eq; intro k
    have h1 := congrArg (fun n => n.testBit k) hxb
    have h2 := congrArg (fun n => n.testBit k) hbb'
    rw [Nat.testBit_and] at h1 h2 ⊢; rw [Nat.zero_testBit] at h2 ⊢
    exact bool_and_eq_false_of_le h1 h2
  have hsup_eq : binSupport (binBlocks w) = binSupport w := by
    change binSupport (binBlocks.go w []) = binSupport w
    rw [hsup]
    change 0 ||| binSupport w = binSupport w
    exact Nat.zero_or _
  exact ⟨hpos, hdisj, hnd, huniq, hsup_eq⟩

lemma binRelabel_eq_sum (order : List ℕ) (x : ℕ) (_hnd : order.Nodup) :
    ∀ k : ℕ, (binRelabel order x).testBit k =
      if h : k < order.length then x.testBit (order[k]'h) else false := by
  have hgo : ∀ (l : List ℕ) (j acc k : ℕ),
      (∀ m, j ≤ m → acc.testBit m = false) →
      (binRelabel.go x l j acc).testBit k =
        if k < j then acc.testBit k
        else if h : k - j < l.length then x.testBit (l[k - j]'h) else false := by
    intro l
    induction l with
    | nil =>
      intro j acc k hacc
      simp only [binRelabel.go, List.length_nil, Nat.not_lt_zero, ↓reduceDIte]
      split_ifs with hlt
      · rfl
      · exact hacc k (by omega)
    | cons i rest ih =>
      intro j acc k hacc
      simp only [binRelabel.go]
      set acc' := if ((x >>> i) &&& 1) != 0 then acc ||| (1 <<< j) else acc
      have hacc'_hi : ∀ m, j + 1 ≤ m → acc'.testBit m = false := by
        intro m hm
        dsimp only [acc']; split_ifs
        · rw [Nat.testBit_or, hacc m (by omega), Bool.false_or]
          have : (1 <<< j) = 2 ^ j := by simp [Nat.shiftLeft_eq]
          rw [this, Nat.testBit_two_pow]; exact decide_eq_false (by omega)
        · exact hacc m (by omega)
      rw [ih (j + 1) acc' k hacc'_hi]
      by_cases hkj : k < j
      · have hkj1 : k < j + 1 := by omega
        simp only [hkj, hkj1, ↓reduceIte]
        dsimp only [acc']; split_ifs
        · rw [Nat.testBit_or]
          have : (1 <<< j) = 2 ^ j := by simp [Nat.shiftLeft_eq]
          rw [this, Nat.testBit_two_pow, decide_eq_false (by omega), Bool.or_false]
        · rfl
      · by_cases hkeq : k = j
        · subst hkeq
          simp only [show k < k + 1 by omega, lt_irrefl, ↓reduceIte, Nat.sub_self,
            List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
          dsimp only [acc']
          have hbit : (((x >>> i) &&& 1) != 0) = x.testBit i := by
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
            have hlt := Nat.mod_lt (x / 2 ^ i) (by norm_num : 0 < 2)
            cases h : (x / 2 ^ i) % 2 with
            | zero => simp
            | succ m =>
              have hm0 : m = 0 := by omega
              subst hm0; simp
          rw [hbit]
          cases hxi : x.testBit i
          · simp [hacc k le_rfl]
          · simp only [↓reduceIte, Nat.testBit_or]
            have : (1 <<< k) = 2 ^ k := by simp [Nat.shiftLeft_eq]
            rw [this, Nat.testBit_two_pow_self, Bool.or_true]
        · have hgt : j + 1 ≤ k := by omega
          simp only [show ¬(k < j + 1) by omega, show ¬(k < j) by omega, ↓reduceIte]
          have hidx : k - j = (k - (j + 1)) + 1 := by omega
          by_cases hlen : k - (j + 1) < rest.length
          · have hlen2 : k - j < (i :: rest).length := by simp; omega
            simp only [hlen, hlen2, ↓reduceDIte]
            congr 1
            have hget : (i :: rest)[k - j]'hlen2 = rest[k - (j + 1)]'hlen := by
              simp [hidx]
            exact hget.symm
          · have hlen2 : ¬(k - j < (i :: rest).length) := by simp; omega
            simp only [hlen, hlen2, ↓reduceDIte]
  intro k
  have h0 := hgo order 0 0 k (fun m _ => Nat.zero_testBit m)
  simpa [binRelabel] using h0

/-- Extend an injective coordinate list `order` of length `≤ 6` (with entries `< 6`) to a permutation `Fin 6 ≃ Fin 6`
    mapping `⟨j, _⟩ ↦ ⟨order[j], _⟩`. -/
lemma exists_perm_of_binOrder (order : List ℕ) (hnd : order.Nodup) (hlt : ∀ i ∈ order, i < 6) :
    ∃ e : Fin 6 ≃ Fin 6, ∀ j : Fin order.length, (e ⟨j.1, by
      have hcard : order.length ≤ 6 := by
        have hsub : order.toFinset ⊆ Finset.range 6 := fun x hx =>
          Finset.mem_range.mpr (hlt x (List.mem_toFinset.mp hx))
        have hc := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup hnd, Finset.card_range] at hc
        exact hc
      omega⟩).1 = order[j.1] := by
  classical
  have hcard : order.length ≤ 6 := by
    have hsub : order.toFinset ⊆ Finset.range 6 := fun x hx =>
      Finset.mem_range.mpr (hlt x (List.mem_toFinset.mp hx))
    have hc := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, Finset.card_range] at hc
    exact hc
  let S : Finset (Fin 6) := Finset.univ.filter (fun i : Fin 6 => i.1 < order.length)
  let T : Finset (Fin 6) := Finset.univ.filter (fun i : Fin 6 => i.1 ∈ order)
  let f : {i : Fin 6 // i ∈ S} → {i : Fin 6 // i ∈ T} := fun ⟨i, hi⟩ =>
    let hi' : i.1 < order.length := (Finset.mem_filter.mp hi).2
    ⟨⟨order[i.1]'hi', hlt _ (List.getElem_mem hi')⟩,
     Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.getElem_mem hi'⟩⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ heq
    have ha' : a.1 < order.length := (Finset.mem_filter.mp ha).2
    have hb' : b.1 < order.length := (Finset.mem_filter.mp hb).2
    have hval : order[a.1]'ha' = order[b.1]'hb' := congrArg (fun x => x.1.1) heq
    have hinj := List.nodup_iff_injective_get.mp hnd
    have hget : order.get ⟨a.1, ha'⟩ = order.get ⟨b.1, hb'⟩ := hval
    have := congrArg Fin.val (hinj hget)
    exact Subtype.ext (Fin.ext this)
  have hcardS : S.card = order.length := by
    have hbij : S.card = (Finset.univ : Finset (Fin order.length)).card := by
      refine Finset.card_bij (fun (i : Fin 6) hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
    simpa using hbij
  have hcardT : T.card = order.length := by
    have hbij : T.card = order.toFinset.card := by
      refine Finset.card_bij (fun (i : Fin 6) _ => i.1)
        (fun i hi => List.mem_toFinset.mpr (Finset.mem_filter.mp hi).2)
        (fun a _ b _ h => Fin.ext h)
        (fun x hx => ⟨⟨x, hlt x (List.mem_toFinset.mp hx)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_toFinset.mp hx⟩, rfl⟩)
    rw [hbij, List.toFinset_card_of_nodup hnd]
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hcardS, hcardT]⟩
  have hcomp_card : Fintype.card {i : Fin 6 // i ∉ S} = Fintype.card {i : Fin 6 // i ∉ T} := by
    have hc1 : S.card + Sᶜ.card = 6 := by simp [Finset.card_add_card_compl]
    have hc2 : T.card + Tᶜ.card = 6 := by simp [Finset.card_add_card_compl]
    have h1 : Fintype.card {i : Fin 6 // i ∉ S} = Sᶜ.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]; omega
    have h2 : Fintype.card {i : Fin 6 // i ∉ T} = Tᶜ.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]; omega
    omega
  obtain ⟨g⟩ := Fintype.truncEquivOfCardEq hcomp_card |>.nonempty
  let e1 : {i : Fin 6 // i ∈ S} ≃ {i : Fin 6 // i ∈ T} := Equiv.ofBijective f hf_bij
  let e : Fin 6 ≃ Fin 6 :=
    (Equiv.sumCompl (· ∈ S)).symm.trans ((Equiv.sumCongr e1 g).trans (Equiv.sumCompl (· ∈ T)))
  refine ⟨e, fun j => ?_⟩
  have hjS : (⟨j.1, by omega⟩ : Fin 6) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
  simp [e, e1, f, hjS]

/-- Check that `binRelabel order x` corresponds to permuting coordinates via `e` when `x` is supported on `order`. -/
lemma binVec_binRelabel_of_order (order : List ℕ) (hnd : order.Nodup) (hlt : ∀ i ∈ order, i < 6)
    (e : Fin 6 ≃ Fin 6) (he : ∀ j : Fin order.length, (e ⟨j.1, by
      have hsub : order.toFinset ⊆ Finset.range 6 := fun x hx => Finset.mem_range.mpr (hlt x (List.mem_toFinset.mp hx))
      have hc := Finset.card_le_card hsub; rw [List.toFinset_card_of_nodup hnd, Finset.card_range] at hc; omega⟩).1 = order[j.1])
    (x : ℕ) (_hx_lt : x < 2 ^ 6) (hx_sup : ∀ k, x.testBit k = true → k ∈ order) (i : Fin 6) :
    binVec 6 (binRelabel order x) i = binVec 6 x (e i) := by
  unfold binVec
  rw [binRelabel_eq_sum order x hnd i.1]
  by_cases hi : i.1 < order.length
  · simp only [hi, ↓reduceDIte]
    have heq : (e i).1 = order[i.1]'hi := he ⟨i.1, hi⟩
    rw [heq]
  · simp only [hi, ↓reduceDIte]
    -- Show (e i).1 ∉ order, so x.testBit (e i).1 = false!
    have hnot : (e i).1 ∉ order := by
      intro hm
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hm
      have hcard : order.length ≤ 6 := by
        have hsub : order.toFinset ⊆ Finset.range 6 := fun y hy => Finset.mem_range.mpr (hlt y (List.mem_toFinset.mp hy))
        have hc := Finset.card_le_card hsub; rw [List.toFinset_card_of_nodup hnd, Finset.card_range] at hc; exact hc
      have he_eq : e ⟨j.1, by omega⟩ = e i := Fin.ext (by rw [he j, ← hj]; rfl)
      have hval : j.1 = i.1 := congrArg Fin.val (e.injective he_eq)
      omega
    have hf : x.testBit (e i).1 = false := by
      by_contra ht
      have htrue : x.testBit (e i).1 = true := by cases h : x.testBit (e i).1 <;> simp_all
      exact hnot (hx_sup _ htrue)
    simp [hf]

/-- Check that all bitmasks in a `BinRow` stay within 6-bit (`H`/`R`) and 7-bit (`U`) bounds
    and that `mix` stays within `2 * n ≤ 6` bits. -/
def BinRow.masksValid : BinRow → Bool
  | .sub w z k _ _ _ _ => w.all (· < 64) && z.all (· < 64) && k.all (· < 64)
  | .usub w z k _ _ _ _ => w.all (· < 128) && z.all (· < 128) && k.all (· < 128)
  | .uminfo w _ _ => w.all (· < 128)
  | .cond w v z t _ _ => w.all (· < 64) && v < 64 && z.all (· < 64) && t < 64
  | .revcond w v z t _ _ _ _ _ _ => w.all (· < 64) && v < 64 && z.all (· < 64) && t < 64
  | .conv w v z u _ _ _ _ _ _ => w.all (· < 64) && v < 64 && z.all (· < 64) && u < 64
  | .revconv w v z u _ _ => w.all (· < 64) && v < 64 && z.all (· < 64) && u < 64
  | .mix w v _ _ _ _ _ =>
    w.all (· < 64) && v < 64 &&
    match binPosterior w v with
    | some (pw, pv) => binBitLen (binSupport pw ||| pv) ≤ 3
    | none => false
  | .cyc w v k _ _ _ _ _ _ _ => w.all (· < 64) && v < 64 && k.all (· < 64)
  | .ucyc w v k _ _ _ _ _ _ _ _ _ => w.all (· < 128) && v < 128 && k.all (· < 128)

theorem binCert0_masksValid : binCert0Rows.all (fun p => BinRow.masksValid p.2) = true := rfl
theorem binCert1_masksValid : binCert1Rows.all (fun p => BinRow.masksValid p.2) = true := rfl
theorem binCert2_masksValid : binCert2Rows.all (fun p => BinRow.masksValid p.2) = true := rfl
theorem binCert3_masksValid : binCert3Rows.all (fun p => BinRow.masksValid p.2) = true := rfl

section BinSemantics

variable {G : Type*} [AddCommGroup G]

lemma two_torsion_add_self (ht : IsTorsion 2 G) (g : G) : g + g = 0 := by
  simpa [two_nsmul] using ht g

lemma two_torsion_neg (ht : IsTorsion 2 G) (g : G) : -g = g :=
  eq_neg_of_add_eq_zero_left (two_torsion_add_self ht g) |>.symm

lemma two_torsion_sub (ht : IsTorsion 2 G) (a b : G) : a - b = a + b := by
  rw [sub_eq_add_neg, two_torsion_neg ht]

/-- Evaluate a binary vector `w : Fin n → ZMod 2` on `z : Fin n → G`. -/
def evalBinVec {n : ℕ} (w : Fin n → ZMod 2) (z : Fin n → G) : G :=
  ∑ i : Fin n, if w i = 1 then z i else 0

/-- Evaluate a bitmask `m : ℕ` on `z : Fin n → G`. -/
def evalBinMask (n : ℕ) (m : ℕ) (z : Fin n → G) : G :=
  evalBinVec (binVec n m) z

/-- Evaluate a list of bitmasks `w : List ℕ` as a tuple `Fin w.length → G`. -/
def evalBinSpace (n : ℕ) (w : List ℕ) (z : Fin n → G) : Fin w.length → G :=
  fun j => evalBinMask n (w.get j) z

lemma evalBinVec_zero {n : ℕ} (z : Fin n → G) : evalBinVec (0 : Fin n → ZMod 2) z = 0 := by
  simp [evalBinVec]

private lemma zmod2_ite_add (ht : IsTorsion 2 G) (a b : ZMod 2) (g : G) :
    (if a + b = 1 then g else 0) = (if a = 1 then g else 0) + (if b = 1 then g else 0) := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  fin_cases a <;> fin_cases b <;>
    simp [show (0 : Fin 2) = (0 : ZMod 2) from rfl, show (1 : Fin 2) = (1 : ZMod 2) from rfl,
      h01, h11, two_torsion_add_self ht]

private lemma zmod2_ite_mul_split (a b : ZMod 2) (x y : G) :
    (if a = 1 then x + (if b = 1 then y else 0) else 0) =
      (if a = 1 then x else 0) + (if a * b = 1 then y else 0) := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  fin_cases a <;> fin_cases b <;>
    simp [show (0 : Fin 2) = (0 : ZMod 2) from rfl, show (1 : Fin 2) = (1 : ZMod 2) from rfl, h01]

private lemma zmod2_ite_add_self (ht : IsTorsion 2 G) (a : ZMod 2) (g : G) :
    (if a = 1 then g else 0) + (if a = 1 then g else 0) = 0 := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  fin_cases a <;>
    simp [show (0 : Fin 2) = (0 : ZMod 2) from rfl, show (1 : Fin 2) = (1 : ZMod 2) from rfl,
      h01, two_torsion_add_self ht]

private lemma testBit_eq_false_of_lt64 {x k : ℕ} (hx : x < 64) (hk : 6 ≤ k) :
    x.testBit k = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (show x < 2 ^ 6 by omega) (Nat.pow_le_pow_right (by norm_num) hk))

private lemma natXor_lt_64 {a b : ℕ} (ha : a < 64) (hb : b < 64) : Nat.xor a b < 64 := by
  change a ^^^ b < 2 ^ 6
  exact Nat.xor_lt_two_pow (show a < 2 ^ 6 by omega) (show b < 2 ^ 6 by omega)

private lemma natXor_lt_128 {a b : ℕ} (ha : a < 128) (hb : b < 128) : Nat.xor a b < 128 := by
  change a ^^^ b < 2 ^ 7
  exact Nat.xor_lt_two_pow (show a < 2 ^ 7 by omega) (show b < 2 ^ 7 by omega)

private lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · left; rfl
  · right; rfl

private lemma zmod2_four_sum {a b c d : ZMod 2} (h : c + d = a + b) : (a + c) + (b + d) = 0 := by
  have h1 : (a + c) + (b + d) = (a + b) + (c + d) := by ring
  rw [h1, h]
  have h2 : ∀ x : ZMod 2, x + x = 0 := fun x => by
    rcases zmod2_eq_zero_or_one x with rfl | rfl <;> decide
  exact h2 (a + b)

private lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    first | rfl | exact absurd h (by decide)

private lemma zmod2_add_add_cancel (a b : ZMod 2) : a + b + b = a := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

private lemma zmod2_add_cancel_left (a b : ZMod 2) : a + (a + b) = b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

private lemma zmod2_add_left_cancel (a b : ZMod 2) : (a + b) + a = b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

lemma evalBinVec_add {n : ℕ} (ht : IsTorsion 2 G) (u v : Fin n → ZMod 2) (z : Fin n → G) :
    evalBinVec (u + v) z = evalBinVec u z + evalBinVec v z := by
  unfold evalBinVec
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => zmod2_ite_add ht (u i) (v i) (z i))

lemma evalBinVec_smul {n : ℕ} (c : ZMod 2) (u : Fin n → ZMod 2) (z : Fin n → G) :
    evalBinVec (c • u) z = if c = 1 then evalBinVec u z else 0 := by
  fin_cases c
  · change evalBinVec ((0 : ZMod 2) • u) z = if (0 : ZMod 2) = 1 then evalBinVec u z else 0
    simp [evalBinVec_zero]
  · change evalBinVec ((1 : ZMod 2) • u) z = if (1 : ZMod 2) = 1 then evalBinVec u z else 0
    simp

lemma evalBinVec_sum {ι : Type*} {n : ℕ} (ht : IsTorsion 2 G)
    (s : Finset ι) (f : ι → Fin n → ZMod 2) (z : Fin n → G) :
    evalBinVec (∑ j ∈ s, f j) z = ∑ j ∈ s, evalBinVec (f j) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalBinVec_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, evalBinVec_add ht, ih, Finset.sum_insert ha]

lemma evalBinMask_xor {n : ℕ} (ht : IsTorsion 2 G) (a b : ℕ) (z : Fin n → G) :
    evalBinMask n (Nat.xor a b) z = evalBinMask n a z + evalBinMask n b z := by
  unfold evalBinMask; rw [binVec_xor, evalBinVec_add ht]

lemma exists_fn_of_mem_binRowSpace {n : ℕ} (ht : IsTorsion 2 G)
    (w : List ℕ) (v : Fin n → ZMod 2) (hv : v ∈ binRowSpace n w) :
    ∃ f : (Fin w.length → G) → G, ∀ z : Fin n → G, evalBinVec v z = f (evalBinSpace n w z) := by
  have hspan : binRowSpace n w = Submodule.span (ZMod 2) (Set.range (fun j : Fin w.length => binVec n (w.get j))) := by
    unfold binRowSpace; congr 1; ext u; simp only [Set.mem_ofPred_eq, Set.mem_range]
    exact ⟨fun ⟨x, hx, hu⟩ => let ⟨j, hj⟩ := List.mem_iff_get.mp hx; ⟨j, hj ▸ hu.symm⟩,
           fun ⟨j, hj⟩ => ⟨w.get j, List.get_mem _ j, hj.symm⟩⟩
  rw [hspan, Submodule.mem_span_range_iff_exists_fun] at hv
  obtain ⟨c, rfl⟩ := hv
  refine ⟨fun u => ∑ j : Fin w.length, if c j = 1 then u j else 0, fun z => ?_⟩
  rw [evalBinVec_sum ht]
  refine Finset.sum_congr rfl (fun j _ => evalBinVec_smul (c j) _ z)

variable [Fintype G]

lemma shannonH_evalBinSpace_eq_of_rowSpace_eq {n : ℕ} (ht : IsTorsion 2 G)
    (Ω : FinLaw (Fin n → G)) (w z : List ℕ) (h : binRowSpace n w = binRowSpace n z) :
    shannonH (Ω.map (evalBinSpace n w)) = shannonH (Ω.map (evalBinSpace n z)) := by
  have hfz : ∀ j : Fin z.length, ∃ f : (Fin w.length → G) → G,
      ∀ x, evalBinMask n (z.get j) x = f (evalBinSpace n w x) :=
    fun j => exists_fn_of_mem_binRowSpace ht w _ (h ▸ binRowSpace_subset_of_mem (List.get_mem z j))
  have hfw : ∀ j : Fin w.length, ∃ f : (Fin z.length → G) → G,
      ∀ x, evalBinMask n (w.get j) x = f (evalBinSpace n z x) :=
    fun j => exists_fn_of_mem_binRowSpace ht z _ (h.symm ▸ binRowSpace_subset_of_mem (List.get_mem w j))
  choose fz hfz using hfz
  choose fw hfw using hfw
  exact shannonH_map_eq_of_bij Ω (evalBinSpace n w) (evalBinSpace n z)
    (fun u j => fz j u) (fun v j => fw j v)
    (fun x => funext fun j => (hfz j x).symm)
    (fun x => funext fun j => (hfw j x).symm)

lemma shannonH_evalBinSpace_cons {n : ℕ} (Ω : FinLaw (Fin n → G)) (w : List ℕ) (v : ℕ) :
    shannonH (Ω.map (fun z => (evalBinMask n v z, evalBinSpace n w z))) =
      shannonH (Ω.map (evalBinSpace n (w ++ [v]))) := by
  let fwd : G × (Fin w.length → G) → Fin (w ++ [v]).length → G := fun p0 j =>
    if h : j.1 < w.length then p0.2 ⟨j.1, h⟩ else p0.1
  let bwd : (Fin (w ++ [v]).length → G) → G × (Fin w.length → G) := fun u =>
    (u ⟨w.length, by simp⟩, fun j => u ⟨j.1, by simp⟩)
  refine shannonH_map_eq_of_bij Ω _ _ fwd bwd (fun z => ?_) (fun z => ?_)
  · funext j; dsimp only [fwd, evalBinSpace]
    split_ifs with hlt
    · simp [List.getElem_append_left hlt]
    · have hj : j.1 = w.length := by have := j.2; simp at this; omega
      simp [hj]
  · refine Prod.ext (by simp [bwd, evalBinSpace]) (funext fun j => by simp [bwd, evalBinSpace, List.getElem_append_left j.2])

/-- Product law of 6 i.i.d. copies of `P : FinLaw G` is independent across disjoint bit-supports. -/
lemma iid6_indep_disjoint (P : FinLaw G) (w z : List ℕ)
    (hdisj : (binSupport w &&& binSupport z) = 0) :
    (FinLaw.pi (fun _ : Fin 6 => P)).map (fun x => (evalBinSpace 6 w x, evalBinSpace 6 z x)) =
      ((FinLaw.pi (fun _ : Fin 6 => P)).map (evalBinSpace 6 w)).prod
      ((FinLaw.pi (fun _ : Fin 6 => P)).map (evalBinSpace 6 z)) := by
  classical
  let Q : Fin 6 → Bool := fun i => (binSupport w).testBit i.1
  have hQw : ∀ x₁ x₂ : Fin 6 → G, (∀ i, Q i = true → x₁ i = x₂ i) →
      evalBinSpace 6 w x₁ = evalBinSpace 6 w x₂ := by
    intro x₁ x₂ hagree; funext j; simp only [evalBinSpace, evalBinMask, evalBinVec, binVec]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hQi : Q i = true
    · rw [hagree i hQi]
    · have hf : (w.get j).testBit i.1 = false := by
        by_contra ht
        have htrue : (w.get j).testBit i.1 = true := by cases h : (w.get j).testBit i.1 <;> simp_all
        exact hQi (binSupport_testBit_of_mem w (w.get j) (List.get_mem w j) i.1 htrue)
      simp only [List.get_eq_getElem] at hf
      simp [hf]
  have hQz : ∀ x₁ x₂ : Fin 6 → G, (∀ i, Q i = false → x₁ i = x₂ i) →
      evalBinSpace 6 z x₁ = evalBinSpace 6 z x₂ := by
    intro x₁ x₂ hagree; funext j; simp only [evalBinSpace, evalBinMask, evalBinVec, binVec]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hQi : Q i = false
    · rw [hagree i hQi]
    · have hQt : (binSupport w).testBit i.1 = true := by cases h : Q i <;> simp_all [Q]
      have hz0 : (binSupport z).testBit i.1 = false := by
        have := congrArg (fun n => n.testBit i.1) hdisj
        rw [Nat.testBit_and, hQt, Bool.true_and, Nat.zero_testBit] at this; exact this
      have hf : (z.get j).testBit i.1 = false := by
        by_contra ht
        have htrue : (z.get j).testBit i.1 = true := by cases h : (z.get j).testBit i.1 <;> simp_all
        have := binSupport_testBit_of_mem z (z.get j) (List.get_mem z j) i.1 htrue
        simp [hz0] at this
      simp only [List.get_eq_getElem] at hf
      simp [hf]
  let eSplit : (Fin 6 → G) ≃ ({i : Fin 6 // Q i = true} → G) × ({i : Fin 6 // Q i = false} → G) :=
    { toFun := fun x => (fun i => x i.1, fun i => x i.1)
      invFun := fun fg i => if h : Q i = true then fg.1 ⟨i, h⟩ else fg.2 ⟨i, by cases hQ : Q i <;> simp_all⟩
      left_inv := fun x => funext fun i => by dsimp only; split_ifs <;> rfl
      right_inv := fun ⟨f, g⟩ => Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi]) (funext fun ⟨i, hi⟩ => by simp [hi]) }
  let L₁ : FinLaw ({i : Fin 6 // Q i = true} → G) := FinLaw.pi (fun _ => P)
  let L₂ : FinLaw ({i : Fin 6 // Q i = false} → G) := FinLaw.pi (fun _ => P)
  have hZ : (FinLaw.pi (fun _ : Fin 6 => P)).map eSplit = L₁.prod L₂ := by
    ext ⟨f, g⟩
    rw [FinLaw.map_p_of_equiv, FinLaw.prod_p, FinLaw.pi_p, FinLaw.pi_p, FinLaw.pi_p]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin 6 => Q i = true)]
    congr 1
    · rw [Finset.prod_subtype (Finset.univ.filter (fun i : Fin 6 => Q i = true))
        (p := fun i : Fin 6 => Q i = true) (fun i => by simp)]
      exact Finset.prod_congr rfl (fun ⟨i, hi⟩ _ => by simp [eSplit, hi])
    · rw [Finset.prod_subtype (Finset.univ.filter (fun i : Fin 6 => ¬Q i = true))
        (p := fun i : Fin 6 => Q i = false) (fun i => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true])]
      exact Finset.prod_congr rfl (fun ⟨i, hi⟩ _ => by simp [eSplit, hi])
  let fw : ({i : Fin 6 // Q i = true} → G) → Fin w.length → G := fun f => evalBinSpace 6 w (eSplit.symm (f, fun _ => 0))
  let fz : ({i : Fin 6 // Q i = false} → G) → Fin z.length → G := fun g => evalBinSpace 6 z (eSplit.symm (fun _ => 0, g))
  have hfw : ∀ x, evalBinSpace 6 w x = fw (eSplit x).1 := fun x => hQw x _ (fun i hi => by
    dsimp only [eSplit, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]; simp [hi])
  have hfz : ∀ x, evalBinSpace 6 z x = fz (eSplit x).2 := fun x => hQz x _ (fun i hi => by
    dsimp only [eSplit, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]; simp [hi])
  have hp_eq : (FinLaw.pi (fun _ : Fin 6 => P)).map (fun x => (evalBinSpace 6 w x, evalBinSpace 6 z x)) =
      (L₁.prod L₂).map (fun fg => (fw fg.1, fz fg.2)) := by
    rw [← hZ, FinLaw.map_comp]; congr 1; funext x; exact Prod.ext (hfw x) (hfz x)
  have hw_eq : (FinLaw.pi (fun _ : Fin 6 => P)).map (evalBinSpace 6 w) = L₁.map fw := by
    have h1 : (FinLaw.pi (fun _ : Fin 6 => P)).map (evalBinSpace 6 w) =
        ((FinLaw.pi (fun _ : Fin 6 => P)).map eSplit).map (fun fg => fw fg.1) := by
      rw [FinLaw.map_comp]; congr 1; funext x; exact hfw x
    rw [h1, hZ]; change (L₁.prod L₂).map (fw ∘ Prod.fst) = _
    rw [← FinLaw.map_comp]; exact congrArg (fun L => L.map fw) (FinLaw.prod_fst L₁ L₂)
  have hz_eq : (FinLaw.pi (fun _ : Fin 6 => P)).map (evalBinSpace 6 z) = L₂.map fz := by
    have h1 : (FinLaw.pi (fun _ : Fin 6 => P)).map (evalBinSpace 6 z) =
        ((FinLaw.pi (fun _ : Fin 6 => P)).map eSplit).map (fun fg => fz fg.2) := by
      rw [FinLaw.map_comp]; congr 1; funext x; exact hfz x
    rw [h1, hZ]; change (L₁.prod L₂).map (fz ∘ Prod.snd) = _
    rw [← FinLaw.map_comp]; exact congrArg (fun L => L.map fz) (FinLaw.prod_snd L₁ L₂)
  rw [hp_eq, hw_eq, hz_eq]
  ext ⟨u, v⟩
  rw [FinLaw.prod_p, FinLaw.map_p, FinLaw.map_p, FinLaw.map_p, Finset.sum_mul]
  simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
  have hf : Finset.univ.filter (fun fg : ({i : Fin 6 // Q i = true} → G) × ({i : Fin 6 // Q i = false} → G) =>
      (fw fg.1, fz fg.2) = (u, v)) =
      (Finset.univ.filter (fun f => fw f = u)) ×ˢ (Finset.univ.filter (fun g => fz g = v)) := by
    ext ⟨f, g⟩; simp [Prod.mk.injEq]
  rw [hf]; exact Finset.sum_congr rfl (fun fg _ => FinLaw.prod_p L₁ L₂ fg)

lemma shannonH_iid6_disjoint (P : FinLaw G) (w z : List ℕ)
    (hdisj : (binSupport w &&& binSupport z) = 0) :
    shannonH ((FinLaw.pi (fun _ : Fin 6 => P)).map (evalBinSpace 6 (w ++ z))) =
      shannonH ((FinLaw.pi (fun _ : Fin 6 => P)).map (evalBinSpace 6 w)) +
      shannonH ((FinLaw.pi (fun _ : Fin 6 => P)).map (evalBinSpace 6 z)) := by
  let fwd : (Fin w.length → G) × (Fin z.length → G) → Fin (w ++ z).length → G := fun uv j =>
    if h : j.1 < w.length then uv.1 ⟨j.1, h⟩ else uv.2 ⟨j.1 - w.length, by have := j.2; simp at this; omega⟩
  let bwd : (Fin (w ++ z).length → G) → (Fin w.length → G) × (Fin z.length → G) := fun u =>
    (fun j => u ⟨j.1, by simp; omega⟩, fun j => u ⟨w.length + j.1, by simp⟩)
  have hbij : shannonH ((FinLaw.pi (fun _ : Fin 6 => P)).map (evalBinSpace 6 (w ++ z))) =
      shannonH ((FinLaw.pi (fun _ : Fin 6 => P)).map (fun x => (evalBinSpace 6 w x, evalBinSpace 6 z x))) := by
    symm
    refine shannonH_map_eq_of_bij _ _ _ fwd bwd (fun x => ?_) (fun x => ?_)
    · funext j; dsimp only [fwd, evalBinSpace]; split_ifs with hlt
      · simp [List.getElem_append_left hlt]
      · simp [List.getElem_append_right (by omega : w.length ≤ j.1)]
    · refine Prod.ext (funext fun j => by simp [bwd, evalBinSpace, List.getElem_append_left j.2])
        (funext fun j => by simp [bwd, evalBinSpace, List.getElem_append_right (Nat.le_add_right w.length j.1)])
  rw [hbij, iid6_indep_disjoint P w z hdisj, shannonH_prod]

universe u

/-- Unified binary 6-copy context handling BOTH `inner = false` (`C = dirac 0`) and `inner = true`
    (`(P c).translate c = P c` for every `c` in the support of `C`). -/
structure BinCtx (G : Type u) [AddCommGroup G] [Fintype G] (inner : Bool) where
  ht : IsTorsion 2 G
  F : AdmissiblePenalty G
  C : FinLaw G
  P : G → FinLaw G
  hinv : inner = true → ∀ c : G, 0 < C.p c → (P c).translate c = P c
  hdiff : ∀ (_c : G) {ι : Type u} [Fintype ι] (W : FinLaw ι) (Q : ι → FinLaw G),
    penMinSubgroup F ≤ (∑ i, W.p i * F.val (Q i)) +
      (11 / 2 : ℝ) * (∑ i, ∑ j, W.p i * W.p j * ruzsaDiff (Q i) (Q j))
  hcyc : ∀ (idx : ℕ) (a80 b80 : ℤ), binCurve80 idx = some (a80, b80) →
    ∀ {ω : Type u} [Fintype ω] (Ω : FinLaw ω) (A B D : ω → G),
      (∀ x, A x + B x + D x = 0) →
      penMinSubgroup F - F.condVal (Ω.map (fun x => (A x, D x))) ≤
        ((a80 : ℝ) / 80) * mutInfo (Ω.map (fun x => (A x, B x))) +
        ((b80 : ℝ) / 80) * (mutInfo (Ω.map (fun x => (A x, D x))) + mutInfo (Ω.map (fun x => (B x, D x))))

namespace BinCtx

variable {inner : Bool} (ctx : BinCtx G inner)

/-- Joint law of `(C, Z_0, ..., Z_5)` as a 7-tuple `Fin 7 → G` where coord `0` is `C` and coords `1..6` are `Z`. -/
def jointCZ : FinLaw (Fin 7 → G) :=
  { p := fun x => ctx.C.p (x 0) * ∏ j : Fin 6, (ctx.P (x 0)).p (x j.succ)
    nonneg := fun x => mul_nonneg (ctx.C.nonneg _) (Finset.prod_nonneg (fun j _ => (ctx.P _).nonneg _))
    sum_eq_one := by
      let e7 : (Fin 7 → G) ≃ G × (Fin 6 → G) :=
        { toFun := fun x => (x 0, fun j => x j.succ)
          invFun := fun p0 => Fin.cons p0.1 p0.2
          left_inv := fun x => funext fun i => Fin.cases rfl (fun _ => rfl) i
          right_inv := fun ⟨_, _⟩ => rfl }
      refine (Fintype.sum_equiv e7 _ (fun p0 => ctx.C.p p0.1 * ∏ j : Fin 6, (ctx.P p0.1).p (p0.2 j))
        (fun _ => rfl)).trans ?_
      rw [Fintype.sum_prod_type]
      dsimp only
      simp_rw [← Finset.mul_sum]
      have hpi : ∀ c : G, ∑ z : Fin 6 → G, ∏ j : Fin 6, (ctx.P c).p (z j) = 1 := fun c => by
        simpa [FinLaw.pi_p] using (FinLaw.pi (fun _ : Fin 6 => ctx.P c)).sum_eq_one
      simp_rw [hpi, mul_one]
      exact ctx.C.sum_eq_one }

/-- Conditional base entropy `h_0 = E_c [H(P_c)]`. -/
noncomputable def h0 : ℝ := ∑ c : G, ctx.C.p c * shannonH (ctx.P c)

/-- Goal `GOAL = m_0 - E_c [F(P_c)]`. -/
noncomputable def goalVal : ℝ := penMinSubgroup ctx.F - ∑ c : G, ctx.C.p c * ctx.F.val (ctx.P c)

/-- Marginal law `A = ∑_c C(c) P_c` (i.e. coordinate `1` of `jointCZ`). -/
noncomputable def margA : FinLaw G := ctx.jointCZ.map (fun x => x 1)

/-- `SVAR = 2 * (H(A) - h_0)`. -/
noncomputable def svarVal : ℝ := 2 * (shannonH ctx.margA - ctx.h0)

/-- `XVAR = SVAR - (H(C) - h_0) = 2 H(A) - H(C) - h_0`. -/
noncomputable def xvarVal : ℝ := ctx.svarVal - (shannonH ctx.C - ctx.h0)

/-- Conditional normalized 6-copy entropy `H(w) = E_c [H(w·Z | C = c)] - dim(w) * h_0`. -/
noncomputable def semH (w : List ℕ) : ℝ :=
  let rw := binRref w
  (∑ c : G, ctx.C.p c * shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 rw))) -
    (rw.length : ℝ) * ctx.h0

/-- Lifted 7-copy entropy `U(w) = H(w·(C, Z)) - dim(w) * h_0` (bit 0 is `C`, bits 1..6 are `Z`). -/
noncomputable def semU (w : List ℕ) : ℝ :=
  let rw := binRref w
  shannonH (ctx.jointCZ.map (evalBinSpace 7 rw)) - (rw.length : ℝ) * ctx.h0

/-- Conditional penalty charge `R(w, v) = E_c [F(v·Z | w·Z, C = c) - F(P_c)] + offset(w, v)`. -/
noncomputable def semR (w : List ℕ) (v : ℕ) : ℝ :=
  let rw := binRref w
  (∑ c : G, ctx.C.p c *
    (ctx.F.condVal ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun z => (evalBinMask 6 v z, evalBinSpace 6 rw z))) -
     ctx.F.val (ctx.P c))) +
  (ctx.semH (w ++ [v]) - ctx.semH w)

/-- Normalized conditional entropy offset `offset(w, v) = semH (w ++ [v]) - semH w`. -/
noncomputable def semOffset (w : List ℕ) (v : ℕ) : ℝ :=
  ctx.semH (w ++ [v]) - ctx.semH w

/-- Normalized conditional penalty cost `cost(w, v) = semR w v - semOffset w v = E_c [F(v·Z | w·Z, c) - F(P_c)]`. -/
noncomputable def semCost (w : List ℕ) (v : ℕ) : ℝ :=
  ctx.semR w v - ctx.semOffset w v

/-- `semH` depends only on the binary row space of `w`. -/
lemma semH_eq_of_rowSpace_eq (w z : List ℕ) (hw : ∀ x ∈ w, x < 64) (hz : ∀ x ∈ z, x < 64)
    (heq : binRowSpace 6 w = binRowSpace 6 z) :
    ctx.semH w = ctx.semH z := by
  obtain ⟨hrw, hspw⟩ := binRref_spec 6 w hw
  obtain ⟨hrz, hspz⟩ := binRref_spec 6 z hz
  have hsp : binRowSpace 6 (binRref w) = binRowSpace 6 (binRref z) := by rw [hspw, hspz, heq]
  have hlen : (binRref w).length = (binRref z).length := by
    rw [← isBinRref_finrank 6 _ hrw, ← isBinRref_finrank 6 _ hrz, hsp]
  unfold semH; dsimp only
  have hlenR : ((binRref w).length : ℝ) = ((binRref z).length : ℝ) := by exact_mod_cast hlen
  rw [hlenR]
  congr 1
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [shannonH_evalBinSpace_eq_of_rowSpace_eq ctx.ht _ (binRref w) (binRref z) hsp]

/-- `semU` depends only on the 7-bit binary row space of `w`. -/
lemma semU_eq_of_rowSpace_eq (w z : List ℕ) (hw : ∀ x ∈ w, x < 128) (hz : ∀ x ∈ z, x < 128)
    (heq : binRowSpace 7 w = binRowSpace 7 z) :
    ctx.semU w = ctx.semU z := by
  obtain ⟨hrw, hspw⟩ := binRref_spec 7 w hw
  obtain ⟨hrz, hspz⟩ := binRref_spec 7 z hz
  have hsp : binRowSpace 7 (binRref w) = binRowSpace 7 (binRref z) := by rw [hspw, hspz, heq]
  have hlen : (binRref w).length = (binRref z).length := by
    rw [← isBinRref_finrank 7 _ hrw, ← isBinRref_finrank 7 _ hrz, hsp]
  unfold semU; dsimp only
  have hlenR : ((binRref w).length : ℝ) = ((binRref z).length : ℝ) := by exact_mod_cast hlen
  rw [hlenR, shannonH_evalBinSpace_eq_of_rowSpace_eq ctx.ht _ (binRref w) (binRref z) hsp]

/-- `semH` of a singleton coordinate `[2^i]` is `0`. -/
lemma semH_unit_singleton (i : Fin 6) : ctx.semH [2 ^ i.1] = 0 := by
  have hr : binRref [2 ^ i.1] = [2 ^ i.1] := by fin_cases i <;> rfl
  unfold semH
  rw [hr]
  simp only [List.length_singleton, Nat.cast_one, one_mul]
  have hH : ∀ c : G, shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 [2 ^ i.1])) =
      shannonH (ctx.P c) := fun c => by
    have hev : ∀ z : Fin 6 → G, evalBinMask 6 (2 ^ i.1) z = z i := fun z => by
      unfold evalBinMask evalBinVec binVec
      have ht : ∀ j : Fin 6, (if (if (2 ^ i.1).testBit j.1 then (1 : ZMod 2) else 0) = 1 then z j else 0) =
          if j = i then z i else 0 := fun j => by
        rw [Nat.testBit_two_pow]
        by_cases hji : j = i
        · subst hji; simp
        · have hne : i.1 ≠ j.1 := fun h => hji (Fin.ext h.symm)
          simp [hne, hji]
      simp only [ht, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hbij : shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 [2 ^ i.1])) =
        shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun z => z i)) :=
      shannonH_map_eq_of_bij _ _ _ (fun u => u 0) (fun g _ => g)
        (fun z => by simp [evalBinSpace, hev])
        (fun z => funext fun j => by fin_cases j; simp [evalBinSpace, hev])
    rw [hbij, FinLaw.pi_eval]
  simp_rw [hH]; unfold h0; ring

/-- `semH` factorizes additively over disjoint-support sublists! -/
lemma semH_append_disjoint (w z : List ℕ) (hw : ∀ x ∈ w, x < 64) (hz : ∀ x ∈ z, x < 64)
    (hdisj : (binSupport w &&& binSupport z) = 0) :
    ctx.semH (w ++ z) = ctx.semH w + ctx.semH z := by
  have hwz : ∀ x ∈ w ++ z, x < 64 := fun x hx => by
    rcases List.mem_append.mp hx with h | h; exact hw x h; exact hz x h
  obtain ⟨hrw, hspw⟩ := binRref_spec 6 w hw
  obtain ⟨hrz, hspz⟩ := binRref_spec 6 z hz
  obtain ⟨hrwz, hspwz⟩ := binRref_spec 6 (w ++ z) hwz
  -- Disjoint supports imply binRowSpace w ⊓ binRowSpace z = ⊥, hence finrank(w ++ z) = finrank w + finrank z!
  have hdisj_sp : Disjoint (binRowSpace 6 w) (binRowSpace 6 z) := by
    rw [Submodule.disjoint_def]
    intro v hvw hvz
    have hsup_zero : ∀ (l : List ℕ) (u : Fin 6 → ZMod 2), u ∈ binRowSpace 6 l →
        ∀ i : Fin 6, (binSupport l).testBit i.1 = false → u i = 0 := by
      intro l u hu i hi0
      refine Submodule.span_induction ?_ rfl (fun _ _ _ _ ha hb => by simp [ha, hb])
        (fun _ _ _ ha => by simp [ha]) hu
      rintro _ ⟨x, hx, rfl⟩
      have hx0 : x.testBit i.1 = false := by
        by_contra ht
        have htrue : x.testBit i.1 = true := by cases h : x.testBit i.1 <;> simp_all
        have := binSupport_testBit_of_mem l x hx i.1 htrue; simp [hi0] at this
      simp [binVec, hx0]
    ext i
    by_cases hwi : (binSupport w).testBit i.1 = true
    · have hzi : (binSupport z).testBit i.1 = false := by
        have := congrArg (fun n => n.testBit i.1) hdisj
        rw [Nat.testBit_and, hwi, Bool.true_and, Nat.zero_testBit] at this; exact this
      exact hsup_zero z v hvz i hzi
    · have hwi0 : (binSupport w).testBit i.1 = false := by cases h : (binSupport w).testBit i.1 <;> simp_all
      exact hsup_zero w v hvw i hwi0
  have hlen : (binRref (w ++ z)).length = (binRref w).length + (binRref z).length := by
    rw [← isBinRref_finrank 6 _ hrwz, ← isBinRref_finrank 6 _ hrw, ← isBinRref_finrank 6 _ hrz,
        hspwz, hspw, hspz, binRowSpace_append]
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (binRowSpace 6 w) (binRowSpace 6 z)
    rw [hdisj_sp.eq_bot, finrank_bot, add_zero] at hmod
    exact hmod
  -- Also binRref w has support ⊆ binSupport w, and binRref z has support ⊆ binSupport z
  have hsub_sup : ∀ (l : List ℕ), (∀ x ∈ l, x < 64) → ∀ k : ℕ,
      (binSupport l).testBit k = false → (binSupport (binRref l)).testBit k = false := by
    intro l hl k hk0
    have hsp := (binRref_spec 6 l hl).2
    have hfold_false : ∀ (rs : List ℕ) (acc : ℕ), acc.testBit k = false →
        (∀ x ∈ rs, x.testBit k = false) → (rs.foldl (· ||| ·) acc).testBit k = false := by
      intro rs; induction rs with
      | nil => intro acc ha _; exact ha
      | cons y ys ih =>
        intro acc ha hall; simp only [List.foldl_cons]
        exact ih _ (by rw [Nat.testBit_or, ha, hall y (List.mem_cons_self ..)]; rfl)
          (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    refine hfold_false (binRref l) 0 (Nat.zero_testBit k) (fun x hx => ?_)
    by_cases hk6 : k < 6
    · have hx_mem : binVec 6 x ∈ binRowSpace 6 l := by rw [← hsp]; exact binRowSpace_subset_of_mem hx
      have h0 : binVec 6 x ⟨k, hk6⟩ = 0 := by
        refine Submodule.span_induction ?_ rfl (fun _ _ _ _ ha hb => by simp [ha, hb])
          (fun _ _ _ ha => by simp [ha]) hx_mem
        rintro _ ⟨y, hy, rfl⟩
        have hy0 : y.testBit k = false := by
          by_contra ht
          have htrue : y.testBit k = true := by cases h : y.testBit k <;> simp_all
          have := binSupport_testBit_of_mem l y hy k htrue; simp [hk0] at this
        simp [binVec, hy0]
      simp only [binVec] at h0
      cases hb : x.testBit k
      · rfl
      · simp [hb] at h0
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le ((binRref_spec 6 l hl).1.1 x hx).2
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hdisj_r : (binSupport (binRref w) &&& binSupport (binRref z)) = 0 := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.zero_testBit]
    have h0 := congrArg (fun n => n.testBit k) hdisj
    rw [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at h0
    rcases h0 with hw0 | hz0
    · rw [hsub_sup w hw k hw0]; rfl
    · rw [hsub_sup z hz k hz0, Bool.and_false]
  unfold semH; dsimp only
  have hlenR : ((binRref (w ++ z)).length : ℝ) = ((binRref w).length : ℝ) + ((binRref z).length : ℝ) := by
    exact_mod_cast hlen
  rw [hlenR]
  have hH_c : ∀ c : G,
      shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 (binRref (w ++ z)))) =
      shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 (binRref w))) +
      shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 (binRref z))) := by
    intro c
    have hsp_eq : binRowSpace 6 (binRref (w ++ z)) = binRowSpace 6 (binRref w ++ binRref z) := by
      rw [hspwz, binRowSpace_append, binRowSpace_append, hspw, hspz]
    rw [shannonH_evalBinSpace_eq_of_rowSpace_eq ctx.ht _ _ _ hsp_eq,
        shannonH_iid6_disjoint (ctx.P c) (binRref w) (binRref z) hdisj_r]
  simp_rw [hH_c, mul_add, Finset.sum_add_distrib]
  ring

/-- `semH` is invariant under valid coordinate relabeling `binRelabel order`! -/
lemma semH_relabel (sub : List ℕ) (hsub : ∀ x ∈ sub, x < 64)
    (order : List ℕ) (hnd : order.Nodup)
    (hord_len : order.length = binPopcount (binSupport sub))
    (hord_bits : ∀ i ∈ order, ((binSupport sub >>> i) &&& 1) != 0) :
    ctx.semH (sub.map (binRelabel order)) = ctx.semH sub := by
  have hsup_lt : binSupport sub < 64 := binSupport_lt_two_pow 6 sub hsub
  have hord_lt : ∀ i ∈ order, i < 6 := by
    intro i hi
    have hb := hord_bits i hi
    have htb : (binSupport sub).testBit i = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      simp only [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, bne_iff_ne, ne_eq] at hb
      have hlt := Nat.mod_lt (binSupport sub / 2 ^ i) (by norm_num : 0 < 2)
      simp [show (binSupport sub / 2 ^ i) % 2 = 1 by omega]
    by_contra hge; push Not at hge
    have := testBit_eq_false_of_lt64 hsup_lt hge
    simp [htb] at this
  -- Every bit set in binSupport sub lies in order (since order.toFinset ⊆ bits(binSupport sub) and cards match!)
  have hbits_in_order : ∀ k, (binSupport sub).testBit k = true → k ∈ order := by
    intro k hk
    have hk6 : k < 6 := by
      by_contra hge; push Not at hge
      have := testBit_eq_false_of_lt64 hsup_lt hge
      simp [hk] at this
    let S := (Finset.range 12).filter (fun i => (binSupport sub).testBit i)
    have hsub_fin : order.toFinset ⊆ S := by
      intro i hi
      have him := List.mem_toFinset.mp hi
      have hb := hord_bits i him
      simp only [S, Finset.mem_filter, Finset.mem_range]
      refine ⟨by have := hord_lt i him; omega, ?_⟩
      rw [Nat.testBit_eq_decide_div_mod_eq]
      simp only [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, bne_iff_ne, ne_eq] at hb
      have hlt := Nat.mod_lt (binSupport sub / 2 ^ i) (by norm_num : 0 < 2)
      simp [show (binSupport sub / 2 ^ i) % 2 = 1 by omega]
    have hcard_eq : order.toFinset.card = S.card := by
      rw [List.toFinset_card_of_nodup hnd, hord_len, binPopcount_eq_card_bits _ (by omega)]
    have heq_set : order.toFinset = S := Finset.eq_of_subset_of_card_le hsub_fin (le_of_eq hcard_eq.symm)
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk⟩
    exact List.mem_toFinset.mp (heq_set ▸ hkS)
  obtain ⟨e, he⟩ := exists_perm_of_binOrder order hnd hord_lt
  have hrel_lt : ∀ x ∈ sub.map (binRelabel order), x < 64 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    by_contra hge; push Not at hge
    have hpos : 0 < binRelabel order x := by omega
    have hb_ge : 6 ≤ Nat.log2 (binRelabel order x) := (Nat.le_log2 (Nat.ne_of_gt hpos)).mpr (by omega)
    have htb := Nat.testBit_log2 (Nat.ne_of_gt hpos)
    rw [binRelabel_eq_sum order x hnd] at htb
    have hcard : order.length ≤ 6 := by
      have hsub2 : order.toFinset ⊆ Finset.range 6 := fun i hi => Finset.mem_range.mpr (hord_lt i (List.mem_toFinset.mp hi))
      have hc := Finset.card_le_card hsub2; rw [List.toFinset_card_of_nodup hnd, Finset.card_range] at hc; exact hc
    simp [show ¬(Nat.log2 (binRelabel order x) < order.length) by omega] at htb
  -- Linear equivalence induced by e maps binRowSpace sub to binRowSpace (sub.map (binRelabel order))
  let L : (Fin 6 → ZMod 2) ≃ₗ[ZMod 2] (Fin 6 → ZMod 2) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e
  have hL_vec : ∀ x ∈ sub, L (binVec 6 x) = binVec 6 (binRelabel order x) := by
    intro x hx; ext i
    exact (binVec_binRelabel_of_order order hnd hord_lt e he x (hsub x hx)
      (fun k hk => hbits_in_order k (binSupport_testBit_of_mem sub x hx k hk)) i).symm
  have hmap_sp : (binRowSpace 6 sub).map L.toLinearMap = binRowSpace 6 (sub.map (binRelabel order)) := by
    unfold binRowSpace; rw [Submodule.map_span]; congr 1; ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨binRelabel order x, ⟨x, hx, rfl⟩, hL_vec x hx⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨binVec 6 x, ⟨x, hx, rfl⟩, hL_vec x hx⟩
  obtain ⟨hr1, hsp1⟩ := binRref_spec 6 (sub.map (binRelabel order)) hrel_lt
  obtain ⟨hr2, hsp2⟩ := binRref_spec 6 sub hsub
  have hlen : (binRref (sub.map (binRelabel order))).length = (binRref sub).length := by
    rw [← isBinRref_finrank 6 _ hr1, ← isBinRref_finrank 6 _ hr2, hsp1, hsp2, ← hmap_sp, L.finrank_map_eq]
  have hH_c : ∀ c : G,
      shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 (binRref (sub.map (binRelabel order))))) =
      shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 (binRref sub))) := by
    intro c
    rw [shannonH_evalBinSpace_eq_of_rowSpace_eq ctx.ht _ _ _ hsp1,
        shannonH_evalBinSpace_eq_of_rowSpace_eq ctx.ht _ _ _ hsp2]
    have hperm_pi : (FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun z : Fin 6 → G => z ∘ e.symm) =
        FinLaw.pi (fun _ : Fin 6 => ctx.P c) := by
      let ePi : (Fin 6 → G) ≃ (Fin 6 → G) := Equiv.piCongrLeft' (fun _ => G) e
      have hfn : (fun z : Fin 6 → G => z ∘ e.symm) = ePi := funext fun z => funext fun i => rfl
      rw [hfn]; ext z; rw [FinLaw.map_p_of_equiv, FinLaw.pi_p, FinLaw.pi_p]
      exact Fintype.prod_equiv e _ _ (fun i => by simp [ePi])
    have hev_eq : ∀ z : Fin 6 → G, ∀ j : Fin (sub.map (binRelabel order)).length,
        evalBinSpace 6 (sub.map (binRelabel order)) z j =
          evalBinSpace 6 sub (z ∘ e.symm) (j.cast (List.length_map _)) := by
      intro z j
      simp only [evalBinSpace, evalBinMask, evalBinVec, List.get_eq_getElem, List.getElem_map,
        Function.comp_apply]
      refine Fintype.sum_equiv e _ _ (fun i => ?_)
      rw [binVec_binRelabel_of_order order hnd hord_lt e he _ (hsub _ (List.getElem_mem _))
        (fun k hk => hbits_in_order k (binSupport_testBit_of_mem sub _ (List.getElem_mem _) k hk)) i]
      simp
    conv_rhs => rw [← hperm_pi]
    rw [FinLaw.map_comp]
    exact shannonH_map_eq_of_bij _ _ _
      (fun u j => u (j.cast (List.length_map _).symm))
      (fun v j => v (j.cast (List.length_map _)))
      (fun z => funext fun j => hev_eq z (j.cast (List.length_map _).symm))
      (fun z => funext fun j => (hev_eq z j).symm)
  unfold semH; dsimp only
  have hlenR : ((binRref (sub.map (binRelabel order))).length : ℝ) = ((binRref sub).length : ℝ) := by
    exact_mod_cast hlen
  rw [hlenR]; simp_rw [hH_c]

/-- `checkHWitList` soundness: `semH w` equals the sum of orbit-representative `semH` values! -/
lemma semH_of_checkHWitList (hReps : BitTrie (List ℕ)) (w : List ℕ) (hw : ∀ x ∈ w, x < 64)
    (wits : HWits) (hc : checkHWitList hReps w wits = true) :
    (∀ ow ∈ wits, ow.1 < 32) ∧
    ctx.semH w = (wits.map (fun (oid, _) =>
      match BitTrie.get 5 oid hReps with | some rep => ctx.semH rep | none => 0)).sum := by
  obtain ⟨hrw, hspw⟩ := binRref_spec 6 w hw
  set rw0 := binRref w
  have hrw_pos : ∀ x ∈ rw0, 0 < x := fun x hx => (hrw.1 x hx).1
  have hrw_lt : ∀ x ∈ rw0, x < 64 := fun x hx => (hrw.1 x hx).2
  obtain ⟨hb_pos, hb_disj, hb_nd, hb_uniq, hb_sup⟩ := binBlocks_spec rw0 hrw_pos
  -- Partition semH rw0 across ALL blocks b ∈ binBlocks rw0!
  have hpart : ∀ (bs : List ℕ) (rs : List ℕ),
      (∀ x ∈ rs, 0 < x ∧ x < 64) →
      bs.Pairwise (fun b₁ b₂ => (b₁ &&& b₂) = 0) →
      (∀ x ∈ rs, ∃ b ∈ bs, (x &&& b) = x ∧ ∀ b' ∈ bs, b' ≠ b → (x &&& b') = 0) →
      ctx.semH rs = (bs.map (fun b => ctx.semH (rs.filter (fun x => (x &&& b) != 0)))).sum := by
    intro bs
    induction bs with
    | nil =>
      intro rs _ _ hcov
      have hrs_nil : rs = [] := by
        cases rs with
        | nil => rfl
        | cons x _ => obtain ⟨_, hm, _⟩ := hcov x (List.mem_cons_self ..); simp at hm
      subst hrs_nil
      have h0 : ctx.semH [] = 0 := by
        unfold semH
        have hr0 : binRref [] = [] := rfl
        rw [hr0]; simp only [List.length_nil, Nat.cast_zero, zero_mul, sub_zero]
        refine Finset.sum_eq_zero (fun c _ => ?_)
        let : Subsingleton (Fin ([] : List ℕ).length → G) := ⟨fun _ _ => funext fun j => Fin.elim0 j⟩
        rw [shannonH_eq_zero_of_subsingleton, mul_zero]
      simpa using h0
    | cons b bs ih =>
      intro rs hrs hpw hcov
      obtain ⟨hb_disj_bs, hpw_bs⟩ := List.pairwise_cons.mp hpw
      set r1 := rs.filter (fun x => (x &&& b) != 0)
      set r2 := rs.filter (fun x => (x &&& b) == 0)
      have hr1_lt : ∀ x ∈ r1, x < 64 := fun x hx => (hrs x (List.mem_filter.mp hx).1).2
      have hr2_pos : ∀ x ∈ r2, 0 < x ∧ x < 64 := fun x hx => hrs x (List.mem_filter.mp hx).1
      have hr2_lt : ∀ x ∈ r2, x < 64 := fun x hx => (hr2_pos x hx).2
      have hsp_eq : binRowSpace 6 rs = binRowSpace 6 (r1 ++ r2) := by
        apply le_antisymm
        · refine binRowSpace_mono (fun x hx => ?_)
          by_cases hxb : ((x &&& b) != 0) = true
          · exact binRowSpace_subset_of_mem (List.mem_append_left _ (List.mem_filter.mpr ⟨hx, hxb⟩))
          · have hxb0 : ((x &&& b) == 0) = true := by simpa using hxb
            exact binRowSpace_subset_of_mem (List.mem_append_right _ (List.mem_filter.mpr ⟨hx, hxb0⟩))
        · refine binRowSpace_mono (fun x hx => ?_)
          rcases List.mem_append.mp hx with h | h
          · exact binRowSpace_subset_of_mem (List.mem_filter.mp h).1
          · exact binRowSpace_subset_of_mem (List.mem_filter.mp h).1
      have hdisj12 : (binSupport r1 &&& binSupport r2) = 0 := by
        have hr1_in_b : ∀ x ∈ r1, (x &&& b) = x := by
          intro x hx
          have hx_rs := (List.mem_filter.mp hx).1
          have hx_nz : (x &&& b) ≠ 0 := by simpa using (List.mem_filter.mp hx).2
          obtain ⟨b', hb', hxb', hother⟩ := hcov x hx_rs
          rcases List.mem_cons.mp hb' with rfl | hb'_bs
          · exact hxb'
          · exfalso
            have hne : b ≠ b' := fun heq => by
              have h0 := hb_disj_bs b' hb'_bs; rw [← heq, Nat.and_self] at h0; rw [h0] at hx_nz; exact hx_nz (by simp)
            exact hx_nz (hother b (List.mem_cons_self ..) hne)
        have hsup_r1 : ∀ k, (binSupport r1).testBit k = true → b.testBit k = true := by
          intro k hk
          have hfl : ∀ (l : List ℕ) (acc : ℕ), (∀ x ∈ l, (x &&& b) = x) →
              (acc.testBit k = true → b.testBit k = true) →
              (l.foldl (· ||| ·) acc).testBit k = true → b.testBit k = true := by
            intro l; induction l with
            | nil => intro acc _ ha; exact ha
            | cons y ys ihy =>
              intro acc hall ha hres; simp only [List.foldl_cons] at hres
              refine ihy (acc ||| y) (fun z hz => hall z (List.mem_cons_of_mem _ hz)) (fun hor => ?_) hres
              rw [Nat.testBit_or, Bool.or_eq_true] at hor
              rcases hor with ha' | hy'
              · exact ha ha'
              · have := congrArg (fun n => n.testBit k) (hall y (List.mem_cons_self ..))
                rw [Nat.testBit_and, hy', Bool.true_and] at this; exact this
          exact hfl r1 0 hr1_in_b (by simp) hk
        have hsup_r2 : ∀ k, (binSupport r2).testBit k = true → b.testBit k = false := by
          intro k hk
          have hfl : ∀ (l : List ℕ) (acc : ℕ), (∀ x ∈ l, (x &&& b) = 0) →
              (acc.testBit k = true → b.testBit k = false) →
              (l.foldl (· ||| ·) acc).testBit k = true → b.testBit k = false := by
            intro l; induction l with
            | nil => intro acc _ ha; exact ha
            | cons y ys ihy =>
              intro acc hall ha hres; simp only [List.foldl_cons] at hres
              refine ihy (acc ||| y) (fun z hz => hall z (List.mem_cons_of_mem _ hz)) (fun hor => ?_) hres
              rw [Nat.testBit_or, Bool.or_eq_true] at hor
              rcases hor with ha' | hy'
              · exact ha ha'
              · have := congrArg (fun n => n.testBit k) (hall y (List.mem_cons_self ..))
                rw [Nat.testBit_and, hy', Bool.true_and, Nat.zero_testBit] at this; exact this
          exact hfl r2 0 (fun x hx => by simpa using (List.mem_filter.mp hx).2) (by simp) hk
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and, Nat.zero_testBit]
        cases h1 : (binSupport r1).testBit k
        · rfl
        · cases h2 : (binSupport r2).testBit k
          · rfl
          · have hb1 := hsup_r1 k h1; have hb2 := hsup_r2 k h2; simp [hb1] at hb2
      have hcov2 : ∀ x ∈ r2, ∃ b' ∈ bs, (x &&& b') = x ∧ ∀ b'' ∈ bs, b'' ≠ b' → (x &&& b'') = 0 := by
        intro x hx
        have hx_rs := (List.mem_filter.mp hx).1
        have hxb0 : (x &&& b) = 0 := by simpa using (List.mem_filter.mp hx).2
        obtain ⟨b', hb', hxb', hother⟩ := hcov x hx_rs
        rcases List.mem_cons.mp hb' with rfl | hb'_bs
        · have hx0 : x = 0 := by rw [← hxb', hxb0]
          have := (hrs x hx_rs).1; omega
        · exact ⟨b', hb'_bs, hxb', fun b'' hb'' hne => hother b'' (List.mem_cons_of_mem _ hb'') hne⟩
      rw [ctx.semH_eq_of_rowSpace_eq rs (r1 ++ r2) (fun x hx => (hrs x hx).2) (fun x hx => by
            rcases List.mem_append.mp hx with h | h; exact hr1_lt x h; exact hr2_lt x h) hsp_eq,
          ctx.semH_append_disjoint r1 r2 hr1_lt hr2_lt hdisj12,
          ih r2 hr2_pos hpw_bs hcov2]
      simp only [List.map_cons, List.sum_cons]
      congr 1
      refine congrArg List.sum (List.map_congr_left (fun b' hb' => ?_))
      have hfilt_eq : r2.filter (fun x => (x &&& b') != 0) = rs.filter (fun x => (x &&& b') != 0) := by
        dsimp only [r2]; rw [List.filter_filter]
        refine List.filter_congr (fun x hx => ?_)
        by_cases hxb' : ((x &&& b') != 0) = true
        · simp only [hxb', Bool.true_and]
          obtain ⟨b0, hb0, hxb0, hother⟩ := hcov x hx
          have hbb' : b0 = b' := by
            by_contra hne
            have := hother b' (List.mem_cons_of_mem _ hb') (Ne.symm hne)
            simp [this] at hxb'
          subst hbb'
          have hne_bb : b ≠ b0 := fun heq => by
            have := hb_disj_bs b0 hb'; rw [heq, Nat.and_self] at this
            rw [this] at hxb'; simp at hxb'
          simpa using hother b (List.mem_cons_self ..) hne_bb
        · simp [hxb']
      rw [hfilt_eq]
  have hpw_blks : (binBlocks rw0).Pairwise (fun b₁ b₂ => (b₁ &&& b₂) = 0) :=
    List.Pairwise.imp_of_mem (fun h1 h2 hne => (hb_disj _ h1 _ h2).resolve_left hne) hb_nd
  have hsem_sum : ctx.semH w = ((binBlocks rw0).map (fun b => ctx.semH (rw0.filter (fun x => (x &&& b) != 0)))).sum := by
    rw [ctx.semH_eq_of_rowSpace_eq w rw0 hw hrw_lt hspw.symm]
    exact hpart (binBlocks rw0) rw0 (fun x hx => hrw.1 x hx) hpw_blks hb_uniq
  -- Blocks with popcount ≤ 1 have semH = 0!
  have hsmall_zero : ∀ b ∈ binBlocks rw0, ¬(binPopcount b > 1) →
      ctx.semH (rw0.filter (fun x => (x &&& b) != 0)) = 0 := by
    intro b hb hle1
    have hb_pos' : 0 < b := hb_pos b hb
    have hb_lt64 : b < 64 := by
      have hsup64 : binSupport rw0 < 64 := binSupport_lt_two_pow 6 rw0 hrw_lt
      by_contra hge; push Not at hge
      have hpos_b : b ≠ 0 := Nat.ne_of_gt hb_pos'
      have hlg : 6 ≤ Nat.log2 b := (Nat.le_log2 hpos_b).mpr (by omega)
      have htb := Nat.testBit_log2 hpos_b
      have hsup_tb : (binSupport (binBlocks rw0)).testBit (Nat.log2 b) = true :=
        binSupport_testBit_of_mem (binBlocks rw0) b hb (Nat.log2 b) htb
      rw [hb_sup] at hsup_tb
      have := testBit_eq_false_of_lt64 hsup64 hlg
      simp [hsup_tb] at this
    have hcard : ((Finset.range 12).filter (fun i => b.testBit i)).card = 1 := by
      have hpc := binPopcount_eq_card_bits b (by omega)
      have hne : ((Finset.range 12).filter (fun i => b.testBit i)).Nonempty := by
        have hlg_lt : Nat.log2 b < 6 := by
          have hpow := Nat.log2_self_le (Nat.ne_of_gt hb_pos')
          by_contra hge; push Not at hge
          exact not_lt_of_ge (le_trans (Nat.pow_le_pow_right (by norm_num) hge) hpow) hb_lt64
        exact ⟨Nat.log2 b, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.testBit_log2 (Nat.ne_of_gt hb_pos')⟩⟩
      have hpos_c := Finset.card_pos.mpr hne
      omega
    obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hcard
    have hi0_mem : i0 ∈ (Finset.range 12).filter (fun i => b.testBit i) := hi0 ▸ Finset.mem_singleton_self i0
    have hi0_bit : b.testBit i0 = true := (Finset.mem_filter.mp hi0_mem).2
    have hi0_lt6 : i0 < 6 := by
      by_contra hge; push Not at hge
      have := testBit_eq_false_of_lt64 hb_lt64 hge
      simp [hi0_bit] at this
    have hb_eq : b = 2 ^ i0 := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_two_pow]
      by_cases hk : k = i0
      · subst hk; simp [hi0_bit]
      · have hne : i0 ≠ k := Ne.symm hk
        simp only [hne, decide_false]
        by_cases hk12 : k < 12
        · by_contra ht
          have htrue : b.testBit k = true := by cases h : b.testBit k <;> simp_all
          have hk_mem : k ∈ (Finset.range 12).filter (fun i => b.testBit i) :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk12, htrue⟩
          rw [hi0, Finset.mem_singleton] at hk_mem
          exact hk hk_mem
        · exact testBit_eq_false_of_lt64 hb_lt64 (by omega)
    -- Every x ∈ sub satisfies (x &&& 2^i0) = x and x > 0, so x = 2^i0!
    set sub := rw0.filter (fun x => (x &&& b) != 0)
    cases hsub_cases : sub with
    | nil =>
      unfold semH
      have hr0 : binRref [] = [] := rfl
      rw [hr0]; simp only [List.length_nil, Nat.cast_zero, zero_mul, sub_zero]
      refine Finset.sum_eq_zero (fun c _ => ?_)
      let : Subsingleton (Fin ([] : List ℕ).length → G) := ⟨fun _ _ => funext fun j => Fin.elim0 j⟩
      rw [shannonH_eq_zero_of_subsingleton, mul_zero]
    | cons x₀ xs =>
      have hall_eq : ∀ x ∈ sub, x = 2 ^ i0 := by
        intro x hx
        have hx_rw := (List.mem_filter.mp hx).1
        have hx_nz : (x &&& b) ≠ 0 := by simpa using (List.mem_filter.mp hx).2
        obtain ⟨b', hb', hxb', hother⟩ := hb_uniq x hx_rw
        have hbb : b' = b := by
          by_contra hne
          exact hx_nz (hother b hb (Ne.symm hne))
        subst hbb
        rw [hb_eq] at hxb'
        have hx_pos := hrw_pos x hx_rw
        apply Nat.eq_of_testBit_eq; intro k
        have h1 := congrArg (fun n => n.testBit k) hxb'
        rw [Nat.testBit_and, Nat.testBit_two_pow] at h1
        rw [Nat.testBit_two_pow]
        by_cases hk : i0 = k
        · subst hk; simp only [decide_true]
          by_contra hf
          have hxf : x.testBit i0 = false := by cases h : x.testBit i0 <;> simp_all
          have hx0 : x = 0 := by
            apply Nat.eq_of_testBit_eq; intro j
            have hj := congrArg (fun n => n.testBit j) hxb'
            rw [Nat.testBit_and, Nat.testBit_two_pow] at hj
            rw [Nat.zero_testBit]
            by_cases hji : i0 = j
            · subst hji; exact hxf
            · simp only [hji, decide_false, Bool.and_false] at hj; exact hj.symm
          omega
        · simp only [hk, decide_false, Bool.and_false] at h1 ⊢; exact h1.symm
      have hsp_sing : binRowSpace 6 sub = binRowSpace 6 [2 ^ i0] := by
        apply le_antisymm
        · exact binRowSpace_mono (fun x hx => by rw [hall_eq x hx]; exact binRowSpace_subset_of_mem (by simp))
        · refine binRowSpace_mono (fun x hx => ?_)
          simp only [List.mem_singleton] at hx; subst hx
          have hx0_mem : x₀ ∈ sub := by rw [hsub_cases]; exact List.mem_cons_self ..
          rw [← hall_eq x₀ hx0_mem]; exact binRowSpace_subset_of_mem hx0_mem
      rw [← hsub_cases, ctx.semH_eq_of_rowSpace_eq sub [2 ^ i0]
          (fun x hx => hrw_lt x (List.mem_filter.mp hx).1)
          (fun x hx => by simp at hx; subst hx; exact Nat.pow_lt_pow_right (by norm_num) hi0_lt6)
          hsp_sing]
      exact ctx.semH_unit_singleton ⟨i0, hi0_lt6⟩
  -- Drop blocks with popcount ≤ 1 from the sum
  have hsum_filt : ((binBlocks rw0).map (fun b => ctx.semH (rw0.filter (fun x => (x &&& b) != 0)))).sum =
      (((binBlocks rw0).filter (fun b => binPopcount b > 1)).map
        (fun b => ctx.semH (rw0.filter (fun x => (x &&& b) != 0)))).sum := by
    have hgen : ∀ (l : List ℕ) (p : ℕ → Bool) (f : ℕ → ℝ),
        (∀ b ∈ l, p b = false → f b = 0) →
        (l.map f).sum = ((l.filter p).map f).sum := by
      intro l p f h0
      induction l with
      | nil => rfl
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        cases hp : p a
        · rw [h0 a (List.mem_cons_self ..) hp, zero_add]
          exact ih (fun b hb => h0 b (List.mem_cons_of_mem _ hb))
        · simp only [↓reduceIte, List.map_cons, List.sum_cons]
          congr 1; exact ih (fun b hb => h0 b (List.mem_cons_of_mem _ hb))
    exact hgen (binBlocks rw0) (fun b => decide (binPopcount b > 1)) _
      (fun b hb hfalse => hsmall_zero b hb (by simpa using hfalse))
  -- Now unpack checkHWitList = true!
  unfold checkHWitList at hc
  dsimp only at hc
  split_ifs at hc with hlen_ne
  have hlen_eq : ((binBlocks rw0).filter (fun b => binPopcount b > 1)).length = wits.length := by
    simpa using hlen_ne
  simp only [List.all_eq_true] at hc
  set blks := (binBlocks rw0).filter (fun b => binPopcount b > 1)
  have hzip_match : ∀ k : Fin wits.length,
      (wits.get k).1 < 32 ∧
      ctx.semH (rw0.filter (fun x => (x &&& blks.get (k.cast hlen_eq.symm)) != 0)) =
        match BitTrie.get 5 (wits.get k).1 hReps with | some rep => ctx.semH rep | none => 0 := by
    intro k
    have hmem_zip : (blks.get (k.cast hlen_eq.symm), wits.get k) ∈ blks.zip wits := by
      have hk1 : k.1 < (blks.zip wits).length := by simp [hlen_eq]
      have hget : (blks.zip wits)[k.1]'hk1 = (blks.get (k.cast hlen_eq.symm), wits.get k) := by
        simp [List.getElem_zip]
      rw [← hget]; exact List.getElem_mem hk1
    have hck := hc _ hmem_zip
    rcases hwk : wits.get k with ⟨oid, order⟩
    rw [hwk] at hck
    dsimp only at hck
    set sub := rw0.filter (fun x => (x &&& blks.get (k.cast hlen_eq.symm)) != 0)
    cases hget_rep : BitTrie.get 5 oid hReps with
    | none => simp [hget_rep] at hck
    | some rep =>
      simp only [hget_rep, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hck
      obtain ⟨⟨⟨⟨hnd_b, hord_len⟩, hord_bits⟩, hoid_lt⟩, hrep_eq⟩ := hck
      refine ⟨hoid_lt, ?_⟩
      rw [← hrep_eq]; dsimp only
      have hsub_lt : ∀ x ∈ sub, x < 64 := fun x hx => hrw_lt x (List.mem_filter.mp hx).1
      have hrel_lt : ∀ x ∈ sub.map (binRelabel order), x < 64 := by
        intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        have hord_lt6 : ∀ i ∈ order, i < 6 := by
          intro i hi
          have hb := hord_bits i hi
          have hsup64 : binSupport sub < 64 := binSupport_lt_two_pow 6 sub hsub_lt
          have htb : (binSupport sub).testBit i = true := by
            rw [Nat.testBit_eq_decide_div_mod_eq]
            simp only [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, bne_iff_ne, ne_eq] at hb
            have hlt := Nat.mod_lt (binSupport sub / 2 ^ i) (by norm_num : 0 < 2)
            simp [show (binSupport sub / 2 ^ i) % 2 = 1 by omega]
          by_contra hge; push Not at hge
          have := testBit_eq_false_of_lt64 hsup64 hge
          simp [htb] at this
        by_contra hge; push Not at hge
        have hpos : 0 < binRelabel order x := by omega
        have hb_ge : 6 ≤ Nat.log2 (binRelabel order x) := (Nat.le_log2 (Nat.ne_of_gt hpos)).mpr (by omega)
        have htb := Nat.testBit_log2 (Nat.ne_of_gt hpos)
        rw [binRelabel_eq_sum order x ((listNodup_iff_nodup order).mp hnd_b)] at htb
        have hcard : order.length ≤ 6 := by
          have hsub2 : order.toFinset ⊆ Finset.range 6 := fun i hi => Finset.mem_range.mpr (hord_lt6 i (List.mem_toFinset.mp hi))
          have hc2 := Finset.card_le_card hsub2
          rw [List.toFinset_card_of_nodup ((listNodup_iff_nodup order).mp hnd_b), Finset.card_range] at hc2
          exact hc2
        simp [show ¬(Nat.log2 (binRelabel order x) < order.length) by omega] at htb
      rw [ctx.semH_eq_of_rowSpace_eq (binRref (sub.map (binRelabel order))) (sub.map (binRelabel order))
          (fun x hx => ((binRref_spec 6 _ hrel_lt).1.1 x hx).2) hrel_lt (binRref_spec 6 _ hrel_lt).2]
      exact (ctx.semH_relabel sub hsub_lt order ((listNodup_iff_nodup order).mp hnd_b) hord_len hord_bits).symm
  refine ⟨fun ow how => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := List.mem_iff_get.mp how
    exact (hzip_match k).1
  · rw [hsem_sum, hsum_filt]
    have hlist_eq : blks.map (fun b => ctx.semH (rw0.filter (fun x => (x &&& b) != 0))) =
        wits.map (fun (oid, _) => match BitTrie.get 5 oid hReps with | some rep => ctx.semH rep | none => 0) := by
      refine List.ext_get (by simp [hlen_eq]) (fun i h1 h2 => ?_)
      simp only [List.get_eq_getElem, List.getElem_map]
      have hi_w : i < wits.length := by simpa using h2
      exact (hzip_match ⟨i, hi_w⟩).2
    rw [hlist_eq]

/-- Marginal of `jointCZ` on coordinates `1..6` (`Z_0, ..., Z_5`). -/
noncomputable def jointZ : FinLaw (Fin 6 → G) := ctx.jointCZ.map (fun x => fun j : Fin 6 => x j.succ)

/-- Lifted entropy of a 6-bit space `p` (unconditioned on `C`): `H(p·Z) - dim(p) * h_0`. -/
noncomputable def semU6 (p : List ℕ) : ℝ :=
  let rp := binRref p
  shannonH (ctx.jointZ.map (evalBinSpace 6 rp)) - (rp.length : ℝ) * ctx.h0

lemma semU6_eq_of_rowSpace_eq (p q : List ℕ) (hp : ∀ x ∈ p, x < 64) (hq : ∀ x ∈ q, x < 64)
    (heq : binRowSpace 6 p = binRowSpace 6 q) : ctx.semU6 p = ctx.semU6 q := by
  obtain ⟨hrp, hspp⟩ := binRref_spec 6 p hp
  obtain ⟨hrq, hspq⟩ := binRref_spec 6 q hq
  have hsp : binRowSpace 6 (binRref p) = binRowSpace 6 (binRref q) := by rw [hspp, hspq, heq]
  have hlen : (binRref p).length = (binRref q).length := by
    rw [← isBinRref_finrank 6 _ hrp, ← isBinRref_finrank 6 _ hrq, hsp]
  unfold semU6; dsimp only
  have hlenR : ((binRref p).length : ℝ) = ((binRref q).length : ℝ) := by exact_mod_cast hlen
  rw [hlenR, shannonH_evalBinSpace_eq_of_rowSpace_eq ctx.ht ctx.jointZ _ _ hsp]

lemma semU6_relabel (p : List ℕ) (hp : ∀ x ∈ p, x < 64)
    (order : List ℕ) (hnd : order.Nodup)
    (hord_len : order.length = binPopcount (binSupport p))
    (hord_bits : ∀ i ∈ order, ((binSupport p >>> i) &&& 1) != 0) :
    ctx.semU6 (p.map (binRelabel order)) = ctx.semU6 p := by
  have hsup_lt : binSupport p < 64 := binSupport_lt_two_pow 6 p hp
  have hord_lt : ∀ i ∈ order, i < 6 := by
    intro i hi
    have hb := hord_bits i hi
    have htb : (binSupport p).testBit i = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      simp only [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, bne_iff_ne, ne_eq] at hb
      have hlt := Nat.mod_lt (binSupport p / 2 ^ i) (by norm_num : 0 < 2)
      simp [show (binSupport p / 2 ^ i) % 2 = 1 by omega]
    by_contra hge; push Not at hge
    have := testBit_eq_false_of_lt64 hsup_lt hge
    simp [htb] at this
  have hbits_in_order : ∀ k, (binSupport p).testBit k = true → k ∈ order := by
    intro k hk
    have hk6 : k < 6 := by
      by_contra hge; push Not at hge
      have := testBit_eq_false_of_lt64 hsup_lt hge
      simp [hk] at this
    let S := (Finset.range 12).filter (fun i => (binSupport p).testBit i)
    have hsub_fin : order.toFinset ⊆ S := by
      intro i hi; have him := List.mem_toFinset.mp hi; have hb := hord_bits i him
      simp only [S, Finset.mem_filter, Finset.mem_range]
      refine ⟨by have := hord_lt i him; omega, ?_⟩
      rw [Nat.testBit_eq_decide_div_mod_eq]
      simp only [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, bne_iff_ne, ne_eq] at hb
      have hlt := Nat.mod_lt (binSupport p / 2 ^ i) (by norm_num : 0 < 2)
      simp [show (binSupport p / 2 ^ i) % 2 = 1 by omega]
    have hcard_eq : order.toFinset.card = S.card := by
      rw [List.toFinset_card_of_nodup hnd, hord_len, binPopcount_eq_card_bits _ (by omega)]
    have heq_set : order.toFinset = S := Finset.eq_of_subset_of_card_le hsub_fin (le_of_eq hcard_eq.symm)
    exact List.mem_toFinset.mp (heq_set ▸ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk⟩)
  obtain ⟨e, he⟩ := exists_perm_of_binOrder order hnd hord_lt
  have hrel_lt : ∀ x ∈ p.map (binRelabel order), x < 64 := by
    intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    by_contra hge; push Not at hge
    have hpos : 0 < binRelabel order x := by omega
    have hb_ge : 6 ≤ Nat.log2 (binRelabel order x) := (Nat.le_log2 (Nat.ne_of_gt hpos)).mpr (by omega)
    have htb := Nat.testBit_log2 (Nat.ne_of_gt hpos)
    rw [binRelabel_eq_sum order x hnd] at htb
    have hcard : order.length ≤ 6 := by
      have hsub2 : order.toFinset ⊆ Finset.range 6 := fun i hi => Finset.mem_range.mpr (hord_lt i (List.mem_toFinset.mp hi))
      have hc := Finset.card_le_card hsub2; rw [List.toFinset_card_of_nodup hnd, Finset.card_range] at hc; exact hc
    simp [show ¬(Nat.log2 (binRelabel order x) < order.length) by omega] at htb
  let L : (Fin 6 → ZMod 2) ≃ₗ[ZMod 2] (Fin 6 → ZMod 2) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e
  have hL_vec : ∀ x ∈ p, L (binVec 6 x) = binVec 6 (binRelabel order x) := fun x hx =>
    funext fun i => (binVec_binRelabel_of_order order hnd hord_lt e he x (hp x hx)
      (fun k hk => hbits_in_order k (binSupport_testBit_of_mem p x hx k hk)) i).symm
  have hmap_sp : (binRowSpace 6 p).map L.toLinearMap = binRowSpace 6 (p.map (binRelabel order)) := by
    unfold binRowSpace; rw [Submodule.map_span]; congr 1; ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ => ⟨binRelabel order x, ⟨x, hx, rfl⟩, h ▸ hL_vec x hx⟩,
           fun ⟨_, ⟨x, hx, rfl⟩, h⟩ => ⟨binVec 6 x, ⟨x, hx, rfl⟩, h ▸ hL_vec x hx⟩⟩
  obtain ⟨hr1, hsp1⟩ := binRref_spec 6 (p.map (binRelabel order)) hrel_lt
  obtain ⟨hr2, hsp2⟩ := binRref_spec 6 p hp
  have hlen : (binRref (p.map (binRelabel order))).length = (binRref p).length := by
    rw [← isBinRref_finrank 6 _ hr1, ← isBinRref_finrank 6 _ hr2, hsp1, hsp2, ← hmap_sp, L.finrank_map_eq]
  have hperm_Z : ctx.jointZ.map (fun z : Fin 6 → G => z ∘ e.symm) = ctx.jointZ := by
    let e7 : (Fin 7 → G) ≃ (Fin 7 → G) :=
      { toFun := fun x => Fin.cons (x 0) (fun j => x (e.symm j).succ)
        invFun := fun x => Fin.cons (x 0) (fun j => x (e j).succ)
        left_inv := fun x => funext fun i => Fin.cases rfl (fun j => by simp) i
        right_inv := fun x => funext fun i => Fin.cases rfl (fun j => by simp) i }
    have hCZ_perm : ctx.jointCZ.map e7 = ctx.jointCZ := by
      ext x; rw [FinLaw.map_p_of_equiv]
      change ctx.C.p (e7.symm x 0) * ∏ j : Fin 6, (ctx.P (e7.symm x 0)).p (e7.symm x j.succ) =
        ctx.C.p (x 0) * ∏ j : Fin 6, (ctx.P (x 0)).p (x j.succ)
      have h0 : e7.symm x 0 = x 0 := rfl
      rw [h0]; congr 1
      refine Fintype.prod_equiv e _ _ (fun j => ?_)
      simp [e7]
    unfold jointZ; rw [FinLaw.map_comp]
    conv_rhs => rw [← hCZ_perm]
    rw [FinLaw.map_comp]; rfl
  unfold semU6; dsimp only
  have hlenR : ((binRref (p.map (binRelabel order))).length : ℝ) = ((binRref p).length : ℝ) := by
    exact_mod_cast hlen
  rw [hlenR]
  rw [shannonH_evalBinSpace_eq_of_rowSpace_eq ctx.ht ctx.jointZ _ _ hsp1,
      shannonH_evalBinSpace_eq_of_rowSpace_eq ctx.ht ctx.jointZ _ _ hsp2]
  conv_rhs => rw [← hperm_Z]
  rw [FinLaw.map_comp]
  have hev_eq : ∀ z : Fin 6 → G, ∀ j : Fin (p.map (binRelabel order)).length,
      evalBinSpace 6 (p.map (binRelabel order)) z j =
        evalBinSpace 6 p (z ∘ e.symm) (j.cast (List.length_map _)) := by
    intro z j
    simp only [evalBinSpace, evalBinMask, evalBinVec, List.get_eq_getElem, List.getElem_map, Function.comp_apply]
    refine Fintype.sum_equiv e _ _ (fun i => ?_)
    rw [binVec_binRelabel_of_order order hnd hord_lt e he _ (hp _ (List.getElem_mem _))
      (fun k hk => hbits_in_order k (binSupport_testBit_of_mem p _ (List.getElem_mem _) k hk)) i]; simp
  congr 1
  exact shannonH_map_eq_of_bij ctx.jointZ _ _
    (fun u j => u (j.cast (List.length_map _).symm)) (fun v j => v (j.cast (List.length_map _)))
    (fun z => funext fun j => hev_eq z (j.cast (List.length_map _).symm))
    (fun z => funext fun j => (hev_eq z j).symm)

/-- Case `1 ∈ binRref w`: `semU w = svarVal - xvarVal + semH p`. -/
lemma semU_of_mem_one (w : List ℕ) (hw : ∀ x ∈ w, x < 128)
    (h1 : (binRref w).contains 1 = true)
    (hlen : (binRref w).length = (binRref ((binRref w).map (· >>> 1))).length + 1) :
    ctx.semU w = ctx.svarVal - ctx.xvarVal + ctx.semH ((binRref w).map (· >>> 1)) := by
  classical
  set rw0 := binRref w
  set p := binRref (rw0.map (· >>> 1))
  obtain ⟨hrw, hspw⟩ := binRref_spec 7 w hw
  have hp_lt : ∀ x ∈ rw0.map (· >>> 1), x < 64 := by
    intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hlt := (hrw.1 x hx).2
    rw [Nat.shiftRight_eq_div_pow, pow_one]; omega
  obtain ⟨hrp, hspp⟩ := binRref_spec 6 (rw0.map (· >>> 1)) hp_lt
  have h1_mem : 1 ∈ rw0 := List.contains_iff_mem.mp h1
  have hshift_eq : ∀ (r : ℕ) (x : Fin 7 → G),
      evalBinMask 7 r x = (if r.testBit 0 then x 0 else 0) + evalBinMask 6 (r >>> 1) (fun j => x j.succ) := by
    intro r x
    unfold evalBinMask evalBinVec binVec
    rw [Fin.sum_univ_succ]
    congr 1
    simp only [Fin.val_zero]; by_cases h : r.testBit 0 = true <;> simp [h]
  have hH_split : shannonH (ctx.jointCZ.map (evalBinSpace 7 rw0)) =
      shannonH ctx.C + ∑ c : G, ctx.C.p c *
        shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 p)) := by
    have h1_idx : ∃ j0 : Fin rw0.length, rw0.get j0 = 1 := List.mem_iff_get.mp h1_mem
    obtain ⟨j0, hj0⟩ := h1_idx
    have hbit0_1 : ∀ x : Fin 7 → G, evalBinSpace 7 rw0 x j0 = x 0 := fun x => by
      simp only [evalBinSpace, hj0, evalBinMask, evalBinVec, binVec]
      rw [Fin.sum_univ_succ]
      have hrest : ∑ j : Fin 6, (if (if (1 : ℕ).testBit j.succ.1 then (1 : ZMod 2) else 0) = 1 then x j.succ else 0) = 0 := by
        refine Finset.sum_eq_zero (fun j _ => ?_)
        have hlt : (1 : ℕ) < 2 ^ (j.1 + 1) := by
          have : 1 ≤ j.1 + 1 := Nat.succ_pos _
          calc (1 : ℕ) < 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (j.1 + 1) := Nat.pow_le_pow_right (by norm_num) this
        have h0 : (1 : ℕ).testBit (j.1 + 1) = false := Nat.testBit_lt_two_pow hlt
        simp only [Fin.val_succ, h0, Bool.false_eq_true, ↓reduceIte]
        simp
      rw [hrest, add_zero]; simp
    have hbij1 : shannonH (ctx.jointCZ.map (evalBinSpace 7 rw0)) =
        shannonH (ctx.jointCZ.map (fun x => (evalBinSpace 6 (rw0.map (· >>> 1)) (fun j => x j.succ), x 0))) := by
      let fwd : (Fin rw0.length → G) → (Fin (rw0.map (· >>> 1)).length → G) × G := fun u =>
        (fun j => u (j.cast (List.length_map _)) +
          (if (rw0.get (j.cast (List.length_map _))).testBit 0 then u j0 else 0), u j0)
      let bwd : (Fin (rw0.map (· >>> 1)).length → G) × G → (Fin rw0.length → G) := fun p0 j =>
        (if (rw0.get j).testBit 0 then p0.2 else 0) + p0.1 (j.cast (List.length_map _).symm)
      refine shannonH_map_eq_of_bij ctx.jointCZ _ _ fwd bwd (fun x => ?_) (fun x => ?_)
      · refine Prod.ext (funext fun j => ?_) (hbit0_1 x)
        dsimp only [fwd]
        rw [hbit0_1 x]
        dsimp only [evalBinSpace]
        rw [hshift_eq]
        simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]
        by_cases htb : (rw0[j.1]'(by have := j.2; simp at this; exact this)).testBit 0 = true
        · simp only [htb, ↓reduceIte]
          rw [add_comm (x 0), add_assoc, two_torsion_add_self ctx.ht, add_zero]
        · simp [htb]
      · funext j; dsimp only [bwd, evalBinSpace]
        rw [hshift_eq]
        simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]
    rw [hbij1]
    let J := ctx.jointCZ.map (fun x => (evalBinSpace 6 (rw0.map (· >>> 1)) (fun j => x j.succ), x 0))
    have hJsnd : J.snd = ctx.C := by
      ext c
      unfold J FinLaw.snd
      rw [FinLaw.map_comp, FinLaw.map_p]
      have hfilt : Finset.univ.filter (fun x : Fin 7 → G => x 0 = c) =
          Finset.univ.image (fun z : Fin 6 → G => Fin.cons c z) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun h0 => ⟨fun j => x j.succ, funext fun i => Fin.cases h0.symm (fun _ => rfl) i⟩,
               fun ⟨z, hz⟩ => by rw [← hz]; rfl⟩
      change ∑ a ∈ Finset.univ.filter (fun x : Fin 7 → G => x 0 = c), ctx.jointCZ.p a = ctx.C.p c
      rw [hfilt, Finset.sum_image (fun z₁ _ z₂ _ h => funext fun j => by
        have := congrFun h j.succ; simpa using this)]
      have hsum_pi : ∑ z : Fin 6 → G, ∏ j : Fin 6, (ctx.P c).p (z j) = 1 := by
        simpa [FinLaw.pi_p] using (FinLaw.pi (fun _ : Fin 6 => ctx.P c)).sum_eq_one
      change ∑ z : Fin 6 → G, ctx.C.p c * ∏ j : Fin 6, (ctx.P c).p (z j) = ctx.C.p c
      rw [← Finset.mul_sum, hsum_pi, mul_one]
    have hJcond : ∀ c : G, 0 < ctx.C.p c →
        J.condSnd c = (FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 (rw0.map (· >>> 1))) := by
      intro c hc
      have hpos : 0 < J.snd.p c := by rwa [hJsnd]
      ext u
      rw [J.condSnd_p_of_pos hpos, hJsnd]
      unfold J; rw [FinLaw.map_p, FinLaw.map_p]
      have hfilt : Finset.univ.filter (fun x : Fin 7 → G =>
          (evalBinSpace 6 (rw0.map (· >>> 1)) (fun j => x j.succ), x 0) = (u, c)) =
          (Finset.univ.filter (fun z : Fin 6 → G => evalBinSpace 6 (rw0.map (· >>> 1)) z = u)).image
            (fun z => Fin.cons c z) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_image]
        exact ⟨fun ⟨hu, h0⟩ => ⟨fun j => x j.succ, hu, funext fun i => Fin.cases h0.symm (fun _ => rfl) i⟩,
               fun ⟨z, hu, hx⟩ => by rw [← hx]; exact ⟨hu, rfl⟩⟩
      rw [hfilt, Finset.sum_image (fun z₁ _ z₂ _ h => funext fun j => by
        have := congrFun h j.succ; simpa using this)]
      change (∑ z ∈ Finset.univ.filter (fun z : Fin 6 → G => evalBinSpace 6 (rw0.map (· >>> 1)) z = u),
          ctx.C.p c * ∏ j : Fin 6, (ctx.P c).p (z j)) / ctx.C.p c = _
      rw [← Finset.mul_sum, mul_div_cancel_left₀ _ (ne_of_gt hc)]
      rfl
    rw [chain_rule J, hJsnd]
    congr 1; unfold condH; rw [hJsnd]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rcases eq_or_lt_of_le (ctx.C.nonneg c) with h0 | hpos
    · simp [← h0]
    · rw [hJcond c hpos, shannonH_evalBinSpace_eq_of_rowSpace_eq ctx.ht _ _ p hspp.symm]
  unfold semU semH xvarVal; dsimp only
  have hlenR : (rw0.length : ℝ) = (p.length : ℝ) + 1 := by exact_mod_cast hlen
  change shannonH (ctx.jointCZ.map (evalBinSpace 7 rw0)) - (rw0.length : ℝ) * ctx.h0 =
    ctx.svarVal - (ctx.svarVal - (shannonH ctx.C - ctx.h0)) +
      ((∑ c : G, ctx.C.p c * shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 p))) -
        (p.length : ℝ) * ctx.h0)
  rw [hH_split, hlenR]
  ring

/-- Case `1 ∉ binRref w` (`inner = true`): linear shift cancels bit `0`, so `semU w = semU6 p`! -/
lemma semU_of_not_mem_one (hinner : inner = true) (w : List ℕ) (hw : ∀ x ∈ w, x < 128)
    (_h1 : (binRref w).contains 1 = false)
    (hlen : (binRref w).length = (binRref ((binRref w).map (· >>> 1))).length) :
    ctx.semU w = ctx.semU6 ((binRref w).map (· >>> 1)) := by
  set rw0 := binRref w
  set p := binRref (rw0.map (· >>> 1))
  obtain ⟨hrw, hspw⟩ := binRref_spec 7 w hw
  have hp_lt : ∀ x ∈ rw0.map (· >>> 1), x < 64 := by
    intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hlt := (hrw.1 x hx).2
    rw [Nat.shiftRight_eq_div_pow, pow_one]; omega
  obtain ⟨hrp, hspp⟩ := binRref_spec 6 (rw0.map (· >>> 1)) hp_lt
  let π : (Fin 7 → ZMod 2) →ₗ[ZMod 2] (Fin 6 → ZMod 2) :=
    { toFun := fun v j => v j.succ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hπ_vec : ∀ r : ℕ, π (binVec 7 r) = binVec 6 (r >>> 1) := by
    intro r; ext j
    simp only [π, LinearMap.coe_mk, AddHom.coe_mk, binVec, Fin.val_succ, Nat.shiftRight_eq_div_pow,
      pow_one, Nat.testBit_succ]
  have hπ_map : (binRowSpace 7 rw0).map π = binRowSpace 6 (rw0.map (· >>> 1)) := by
    unfold binRowSpace; rw [Submodule.map_span]; congr 1; ext u
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
    exact ⟨fun ⟨_, ⟨r, hr, rfl⟩, h⟩ => ⟨r >>> 1, ⟨r, hr, rfl⟩, h ▸ hπ_vec r⟩,
           fun ⟨_, ⟨r, hr, rfl⟩, h⟩ => ⟨binVec 7 r, ⟨r, hr, rfl⟩, h ▸ hπ_vec r⟩⟩
  have hπ_inj : Function.Injective (π.domRestrict (binRowSpace 7 rw0)) := by
    have hfin_eq : Module.finrank (ZMod 2) ((binRowSpace 7 rw0).map π) =
        Module.finrank (ZMod 2) (binRowSpace 7 rw0) := by
      rw [hπ_map, ← hspp, isBinRref_finrank 6 _ hrp, isBinRref_finrank 7 _ hrw, hlen]
    have hker_eq : Module.finrank (ZMod 2) (LinearMap.ker (π.domRestrict (binRowSpace 7 rw0))) = 0 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (π.domRestrict (binRowSpace 7 rw0))
      have hrg : LinearMap.range (π.domRestrict (binRowSpace 7 rw0)) = (binRowSpace 7 rw0).map π := by
        ext u; simp [Submodule.mem_map]
      rw [hrg, hfin_eq] at hrn; omega
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker_eq)
  let W := (binRowSpace 7 rw0).map π
  let eW : binRowSpace 7 rw0 ≃ₗ[ZMod 2] W :=
    (LinearEquiv.ofInjective (π.domRestrict (binRowSpace 7 rw0)) hπ_inj).trans
      (LinearEquiv.ofEq _ W (by ext u; simp [W, Submodule.mem_map]))
  let ψ : W →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun u => (eW.symm u).1 0
      map_add' := fun u₁ u₂ => by simp
      map_smul' := fun c u => by simp }
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
  let φ : (Fin 6 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    ψ.comp (Submodule.projectionOnto W W' hW')
  have hφ_on : ∀ v ∈ binRowSpace 7 rw0, φ (π v) = v 0 := by
    intro v hv
    have hmem : π v ∈ W := Submodule.mem_map_of_mem hv
    have hproj : Submodule.projectionOnto W W' hW' (π v) = ⟨π v, hmem⟩ :=
      Submodule.projectionOnto_apply_left hW' ⟨π v, hmem⟩
    have heq : eW ⟨v, hv⟩ = ⟨π v, hmem⟩ := rfl
    simp only [φ, LinearMap.comp_apply, hproj, ← heq, ψ, LinearMap.coe_mk, AddHom.coe_mk,
      LinearEquiv.symm_apply_apply]
  let s : Fin 6 → ZMod 2 := fun j => φ (Pi.single j 1)
  have hφ_sum : ∀ u : Fin 6 → ZMod 2, φ u = ∑ j : Fin 6, u j * s j := by
    intro u
    have hu : u = ∑ j : Fin 6, u j • Pi.single j (1 : ZMod 2) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hu]
    rw [map_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [map_smul]; rfl)
  let shift : (Fin 7 → G) ≃ (Fin 7 → G) :=
    { toFun := fun x => Fin.cons (x 0) (fun j => x j.succ + if s j = 1 then x 0 else 0)
      invFun := fun x => Fin.cons (x 0) (fun j => x j.succ + if s j = 1 then x 0 else 0)
      left_inv := fun x => funext fun i => Fin.cases rfl (fun j => by
        simp only [Fin.cons_zero, Fin.cons_succ]
        split_ifs
        · rw [add_assoc, two_torsion_add_self ctx.ht, add_zero]
        · simp) i
      right_inv := fun x => funext fun i => Fin.cases rfl (fun j => by
        simp only [Fin.cons_zero, Fin.cons_succ]
        split_ifs
        · rw [add_assoc, two_torsion_add_self ctx.ht, add_zero]
        · simp) i }
  have hCZ_shift : ctx.jointCZ.map shift = ctx.jointCZ := by
    ext x; rw [FinLaw.map_p_of_equiv]
    change ctx.C.p (shift.symm x 0) * ∏ j : Fin 6, (ctx.P (shift.symm x 0)).p (shift.symm x j.succ) =
      ctx.C.p (x 0) * ∏ j : Fin 6, (ctx.P (x 0)).p (x j.succ)
    have h0 : shift.symm x 0 = x 0 := rfl
    rw [h0]
    rcases eq_or_lt_of_le (ctx.C.nonneg (x 0)) with hc0 | hcpos
    · simp [← hc0]
    · congr 1
      refine Finset.prod_congr rfl (fun j _ => ?_)
      simp only [shift, Equiv.coe_fn_symm_mk, Fin.cons_succ]
      split_ifs
      · have htr := ctx.hinv hinner (x 0) hcpos
        have hp_tr := congrArg (fun L : FinLaw G => L.p (x j.succ)) htr
        rw [FinLaw.translate_p, two_torsion_sub ctx.ht] at hp_tr
        exact hp_tr
      · simp
  have heval_shift : ∀ (r : ℕ), r ∈ rw0 → ∀ x : Fin 7 → G,
      evalBinMask 7 r (shift x) = evalBinMask 6 (r >>> 1) (fun j => x j.succ) := by
    intro r hr x
    have hrel : binVec 7 r 0 = ∑ j : Fin 6, binVec 7 r j.succ * s j := by
      rw [← hφ_on (binVec 7 r) (binRowSpace_subset_of_mem hr), hφ_sum]; rfl
    unfold evalBinMask evalBinVec
    rw [Fin.sum_univ_succ]
    have hhead : shift x 0 = x 0 := rfl
    rw [hhead]
    have hsplit : ∑ j : Fin 6, (if binVec 7 r j.succ = 1 then shift x j.succ else 0) =
        (∑ j : Fin 6, if binVec 6 (r >>> 1) j = 1 then x j.succ else 0) +
        (∑ j : Fin 6, if binVec 7 r j.succ * s j = 1 then x 0 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hbj : binVec 6 (r >>> 1) j = binVec 7 r j.succ := (congrFun (hπ_vec r) j).symm
      rw [hbj]
      simp only [shift, Equiv.coe_fn_mk, Fin.cons_succ]
      exact zmod2_ite_mul_split (binVec 7 r j.succ) (s j) (x j.succ) (x 0)
    rw [hsplit, ← add_assoc, add_comm (if binVec 7 r 0 = 1 then x 0 else 0), add_assoc]
    have hsum_z2 : ∀ (t : Finset (Fin 6)) (f : Fin 6 → ZMod 2),
        (∑ j ∈ t, if f j = 1 then x 0 else (0 : G)) = if (∑ j ∈ t, f j) = 1 then x 0 else 0 := by
      intro t f
      induction t using Finset.induction_on with
      | empty => simp
      | insert a s0 ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
        exact (zmod2_ite_add ctx.ht (f a) (∑ j ∈ s0, f j) (x 0)).symm
    rw [hsum_z2 Finset.univ (fun j => binVec 7 r j.succ * s j), ← hrel,
      zmod2_ite_add_self ctx.ht, add_zero]
  unfold semU semU6; dsimp only
  have hlenR : (rw0.length : ℝ) = (p.length : ℝ) := by exact_mod_cast hlen
  change shannonH (ctx.jointCZ.map (evalBinSpace 7 rw0)) - (rw0.length : ℝ) * ctx.h0 =
    shannonH (ctx.jointZ.map (evalBinSpace 6 p)) - (p.length : ℝ) * ctx.h0
  rw [hlenR]
  congr 1
  conv_lhs => rw [← hCZ_shift]
  rw [FinLaw.map_comp]
  have hcomp_eq : (evalBinSpace 7 rw0 ∘ shift) =
      (fun u : Fin (rw0.map (· >>> 1)).length → G => fun j : Fin rw0.length => u (j.cast (List.length_map _).symm)) ∘
        (evalBinSpace 6 (rw0.map (· >>> 1)) ∘ fun x : Fin 7 → G => fun j : Fin 6 => x j.succ) := by
    funext x j
    simp only [Function.comp_apply, evalBinSpace, List.get_eq_getElem, List.getElem_map, Fin.val_cast]
    exact heval_shift _ (List.getElem_mem _) x
  rw [hcomp_eq, ← FinLaw.map_comp]
  have hbij : shannonH ((ctx.jointCZ.map (evalBinSpace 6 (rw0.map (· >>> 1)) ∘ fun x : Fin 7 → G => fun j : Fin 6 => x j.succ)).map
      (fun u : Fin (rw0.map (· >>> 1)).length → G => fun j : Fin rw0.length => u (j.cast (List.length_map _).symm))) =
      shannonH (ctx.jointZ.map (evalBinSpace 6 (rw0.map (· >>> 1)))) := by
    have h1 := shannonH_map_eq_self_of_bij
      (ctx.jointCZ.map (evalBinSpace 6 (rw0.map (· >>> 1)) ∘ fun x : Fin 7 → G => fun j : Fin 6 => x j.succ))
      (fun u : Fin (rw0.map (· >>> 1)).length → G => fun j : Fin rw0.length => u (j.cast (List.length_map _).symm))
      (fun v : Fin rw0.length → G => fun j : Fin (rw0.map (· >>> 1)).length => v (j.cast (List.length_map _)))
      (fun _ => rfl)
    rw [h1]; unfold jointZ; rw [FinLaw.map_comp]
  rw [hbij, shannonH_evalBinSpace_eq_of_rowSpace_eq ctx.ht ctx.jointZ _ p hspp.symm]

/-- `semU6` of a single-bit space equals `svarVal / 2`. -/
lemma semU6_unit (p : List ℕ) (hp : ∀ x ∈ p, x < 64)
    (hp_ne : binRref p ≠ []) (hp1 : binPopcount (binSupport (binRref p)) = 1) :
    ctx.semU6 p = ctx.svarVal / 2 := by
  obtain ⟨hrp, hspp⟩ := binRref_spec 6 p hp
  set rp := binRref p
  have hsup_lt : binSupport rp < 64 := binSupport_lt_two_pow 6 rp (fun x hx => (hrp.1 x hx).2)
  have hcard : ((Finset.range 12).filter (fun i => (binSupport rp).testBit i)).card = 1 := by
    rw [← binPopcount_eq_card_bits _ (by omega)]; exact hp1
  obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hcard
  have hi0_mem : i0 ∈ (Finset.range 12).filter (fun i => (binSupport rp).testBit i) := hi0 ▸ Finset.mem_singleton_self i0
  have hi0_bit : (binSupport rp).testBit i0 = true := (Finset.mem_filter.mp hi0_mem).2
  have hi0_lt6 : i0 < 6 := by
    by_contra hge; push Not at hge
    have := testBit_eq_false_of_lt64 hsup_lt hge
    simp [hi0_bit] at this
  have hsp_eq : binRowSpace 6 p = binRowSpace 6 [2 ^ i0] := by
    rw [← hspp]
    have hall : ∀ x ∈ rp, x = 2 ^ i0 := by
      intro x hx
      have hx_pos := (hrp.1 x hx).1
      have hx_lt := (hrp.1 x hx).2
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_two_pow]
      by_cases hk : i0 = k
      · subst hk; simp only [decide_true]
        by_contra hf
        have hxf : x.testBit i0 = false := by cases h : x.testBit i0 <;> simp_all
        have hx0 : x = 0 := by
          apply Nat.eq_of_testBit_eq; intro j
          rw [Nat.zero_testBit]
          by_cases hji : j = i0
          · subst hji; exact hxf
          · by_contra ht
            have htrue : x.testBit j = true := by cases h : x.testBit j <;> simp_all
            have hj6 : j < 6 := by
              by_contra hge; push Not at hge
              have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hx_lt (Nat.pow_le_pow_right (by norm_num) hge))
              simp [htrue] at this
            have hsupj := binSupport_testBit_of_mem rp x hx j htrue
            have hjmem : j ∈ (Finset.range 12).filter (fun i => (binSupport rp).testBit i) :=
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsupj⟩
            rw [hi0, Finset.mem_singleton] at hjmem; exact hji hjmem
        omega
      · simp only [hk, decide_false]
        by_contra ht
        have htrue : x.testBit k = true := by cases h : x.testBit k <;> simp_all
        have hk6 : k < 6 := by
          by_contra hge; push Not at hge
          have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hx_lt (Nat.pow_le_pow_right (by norm_num) hge))
          simp [htrue] at this
        have hsupk := binSupport_testBit_of_mem rp x hx k htrue
        have hkmem : k ∈ (Finset.range 12).filter (fun i => (binSupport rp).testBit i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsupk⟩
        rw [hi0, Finset.mem_singleton] at hkmem; exact hk hkmem.symm
    cases hrpc : rp with
    | nil => exact (hp_ne hrpc).elim
    | cons x₀ xs =>
      apply le_antisymm
      · exact binRowSpace_mono (fun x hx => by rw [hall x (hrpc ▸ hx)]; exact binRowSpace_subset_of_mem (by simp))
      · refine binRowSpace_mono (fun x hx => ?_)
        simp only [List.mem_singleton] at hx; subst hx
        have hx0 := hall x₀ (hrpc ▸ List.mem_cons_self ..)
        rw [← hx0]; exact binRowSpace_subset_of_mem (List.mem_cons_self ..)
  rw [ctx.semU6_eq_of_rowSpace_eq p [2 ^ i0] hp
      (fun x hx => by simp at hx; subst hx; exact Nat.pow_lt_pow_right (by norm_num) hi0_lt6) hsp_eq]
  have hr_sing : binRref [2 ^ i0] = [2 ^ i0] := by
    interval_cases i0 <;> rfl
  unfold semU6 svarVal
  rw [hr_sing]
  simp only [List.length_singleton, Nat.cast_one, one_mul]
  have hmarg : ctx.jointZ.map (fun z : Fin 6 → G => z ⟨i0, hi0_lt6⟩) = ctx.margA := by
    unfold jointZ margA; rw [FinLaw.map_comp]
    let eSw : Fin 6 ≃ Fin 6 := Equiv.swap ⟨i0, hi0_lt6⟩ 0
    let e7 : (Fin 7 → G) ≃ (Fin 7 → G) :=
      { toFun := fun x => Fin.cons (x 0) (fun j => x (eSw j).succ)
        invFun := fun x => Fin.cons (x 0) (fun j => x (eSw j).succ)
        left_inv := fun x => funext fun i => Fin.cases rfl (fun j => by simp [eSw]) i
        right_inv := fun x => funext fun i => Fin.cases rfl (fun j => by simp [eSw]) i }
    have hCZ_sw : ctx.jointCZ.map e7 = ctx.jointCZ := by
      ext x; rw [FinLaw.map_p_of_equiv]
      change ctx.C.p (e7.symm x 0) * ∏ j : Fin 6, (ctx.P (e7.symm x 0)).p (e7.symm x j.succ) =
        ctx.C.p (x 0) * ∏ j : Fin 6, (ctx.P (x 0)).p (x j.succ)
      have h0 : e7.symm x 0 = x 0 := rfl
      rw [h0]; congr 1
      exact Fintype.prod_equiv eSw _ _ (fun j => by simp [e7, eSw])
    conv_rhs => rw [← hCZ_sw]
    rw [FinLaw.map_comp]; congr 1; funext x
    simp [e7, eSw]
  have hbij : shannonH (ctx.jointZ.map (evalBinSpace 6 [2 ^ i0])) =
      shannonH (ctx.jointZ.map (fun z : Fin 6 → G => z ⟨i0, hi0_lt6⟩)) := by
    have hev : ∀ z : Fin 6 → G, evalBinMask 6 (2 ^ i0) z = z ⟨i0, hi0_lt6⟩ := fun z => by
      unfold evalBinMask evalBinVec binVec
      have ht : ∀ j : Fin 6, (if (if (2 ^ i0).testBit j.1 then (1 : ZMod 2) else 0) = 1 then z j else 0) =
          if j = ⟨i0, hi0_lt6⟩ then z ⟨i0, hi0_lt6⟩ else 0 := fun j => by
        rw [Nat.testBit_two_pow]
        by_cases hji : j = ⟨i0, hi0_lt6⟩
        · subst hji; simp
        · have hne : i0 ≠ j.1 := fun h => hji (Fin.ext h.symm)
          simp [hne, hji]
      simp only [ht, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact shannonH_map_eq_of_bij ctx.jointZ _ _ (fun u => u 0) (fun g _ => g)
      (fun z => by simp [evalBinSpace, hev])
      (fun z => funext fun j => by fin_cases j; simp [evalBinSpace, hev])
  rw [hbij, hmarg]; ring

/-- Helper: `F.condVal` is invariant under changing conditioning to a mutually deterministic map. -/
lemma condVal_evalBinSpace_eq_of_rowSpace_eq (P : FinLaw G) (v : ℕ) (w z : List ℕ)
    (hsp : binRowSpace 6 w = binRowSpace 6 z) :
    ctx.F.condVal ((FinLaw.pi (fun _ : Fin 6 => P)).map (fun x => (evalBinMask 6 v x, evalBinSpace 6 w x))) =
    ctx.F.condVal ((FinLaw.pi (fun _ : Fin 6 => P)).map (fun x => (evalBinMask 6 v x, evalBinSpace 6 z x))) := by
  have h1 := condGapSign_const_true ctx.F
    ((FinLaw.pi (fun _ : Fin 6 => P)).map (fun x => (evalBinMask 6 v x, evalBinSpace 6 w x)))
  have h2 := condGapSign_const_true ctx.F
    ((FinLaw.pi (fun _ : Fin 6 => P)).map (fun x => (evalBinMask 6 v x, evalBinSpace 6 z x)))
  -- Reuse mutual determinability just like condGapSign_evalSpace_eq_of_rowSpace_eq!
  have hfz : ∀ j : Fin z.length, ∃ f : (Fin w.length → G) → G,
      ∀ x, evalBinMask 6 (z.get j) x = f (evalBinSpace 6 w x) :=
    fun j => exists_fn_of_mem_binRowSpace ctx.ht w _ (hsp ▸ binRowSpace_subset_of_mem (List.get_mem z j))
  have hfw : ∀ j : Fin w.length, ∃ f : (Fin z.length → G) → G,
      ∀ x, evalBinMask 6 (w.get j) x = f (evalBinSpace 6 z x) :=
    fun j => exists_fn_of_mem_binRowSpace ctx.ht z _ (hsp.symm ▸ binRowSpace_subset_of_mem (List.get_mem w j))
  choose fz hfz using hfz
  choose fw hfw using hfw
  let Fmap : (Fin w.length → G) → (Fin z.length → G) := fun u j => fz j u
  let Gmap : (Fin z.length → G) → (Fin w.length → G) := fun u j => fw j u
  have hFG : ∀ x, Fmap (evalBinSpace 6 w x) = evalBinSpace 6 z x := fun x => funext fun j => (hfz j x).symm
  have hGF : ∀ x, Gmap (evalBinSpace 6 z x) = evalBinSpace 6 w x := fun x => funext fun j => (hfw j x).symm
  let Jw := (FinLaw.pi (fun _ : Fin 6 => P)).map (fun x => (evalBinMask 6 v x, evalBinSpace 6 w x))
  let Jz := (FinLaw.pi (fun _ : Fin 6 => P)).map (fun x => (evalBinMask 6 v x, evalBinSpace 6 z x))
  classical
  have hJz_eq : Jz = Jw.map (fun xu => (xu.1, Fmap xu.2)) := by
    unfold Jw Jz; rw [FinLaw.map_comp]; congr 1; funext x; exact Prod.ext rfl (hFG x).symm
  have hJw_eq : Jw = Jz.map (fun xv => (xv.1, Gmap xv.2)) := by
    unfold Jw Jz; rw [FinLaw.map_comp]; congr 1; funext x; exact Prod.ext rfl (hGF x).symm
  have hinvW : ∀ u, 0 < Jw.snd.p u → Gmap (Fmap u) = u := by
    intro u hu
    have hs : Jw.snd = (FinLaw.pi (fun _ : Fin 6 => P)).map (evalBinSpace 6 w) := by
      unfold Jw FinLaw.snd; rw [FinLaw.map_comp]; rfl
    rw [hs, FinLaw.map_p] at hu
    have hex : ∃ x, evalBinSpace 6 w x = u := by
      by_contra hall; push Not at hall
      have h0 : ∑ x ∈ Finset.univ.filter (fun x => evalBinSpace 6 w x = u), (FinLaw.pi (fun _ : Fin 6 => P)).p x = 0 :=
        Finset.sum_eq_zero (fun x hx => (hall x (Finset.mem_filter.mp hx).2).elim)
      linarith
    obtain ⟨x, rfl⟩ := hex; rw [hFG, hGF]
  have hinvZ : ∀ u, 0 < Jz.snd.p u → Fmap (Gmap u) = u := by
    intro u hu
    have hs : Jz.snd = (FinLaw.pi (fun _ : Fin 6 => P)).map (evalBinSpace 6 z) := by
      unfold Jz FinLaw.snd; rw [FinLaw.map_comp]; rfl
    rw [hs, FinLaw.map_p] at hu
    have hex : ∃ x, evalBinSpace 6 z x = u := by
      by_contra hall; push Not at hall
      have h0 : ∑ x ∈ Finset.univ.filter (fun x => evalBinSpace 6 z x = u), (FinLaw.pi (fun _ : Fin 6 => P)).p x = 0 :=
        Finset.sum_eq_zero (fun x hx => (hall x (Finset.mem_filter.mp hx).2).elim)
      linarith
    obtain ⟨x, rfl⟩ := hex; rw [hGF, hFG]
  have hmatch : ∀ u, 0 < Jw.snd.p u → Jz.snd.p (Fmap u) = Jw.snd.p u ∧ Jz.condSnd (Fmap u) = Jw.condSnd u := by
    intro u hu
    have hZs : Jz.snd = Jw.snd.map Fmap := by
      rw [hJz_eq]; unfold FinLaw.snd; rw [FinLaw.map_comp]; symm; rw [FinLaw.map_comp]; rfl
    have hpv : Jz.snd.p (Fmap u) = Jw.snd.p u := by
      rw [hZs, FinLaw.map_p]
      refine Finset.sum_eq_single u (fun u' hu' hne => ?_) (fun hnot => (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩)).elim)
      by_cases h0 : Jw.snd.p u' = 0; · exact h0
      · exfalso
        have := congrArg Gmap (Finset.mem_filter.mp hu').2
        rw [hinvW u' (lt_of_le_of_ne (Jw.snd.nonneg u') (Ne.symm h0)), hinvW u hu] at this; exact hne this
    refine ⟨hpv, ?_⟩
    have hvpos : 0 < Jz.snd.p (Fmap u) := by rwa [hpv]
    ext g; rw [Jz.condSnd_p_of_pos hvpos, Jw.condSnd_p_of_pos hu, hpv]; congr 1
    rw [hJz_eq, FinLaw.map_p]
    refine Finset.sum_eq_single (g, u) (fun p' hp' hne => ?_) (fun hnot => (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)).elim)
    have hfeq := (Finset.mem_filter.mp hp').2; simp only [Prod.mk.injEq] at hfeq
    by_cases h0 : Jw.p p' = 0; · exact h0
    · exfalso
      have hpos' : 0 < Jw.snd.p p'.2 := by
        rw [FinLaw.snd_p]; exact lt_of_lt_of_le (lt_of_le_of_ne (Jw.nonneg p') (Ne.symm h0))
          (Finset.single_le_sum (fun x _ => Jw.nonneg (x, p'.2)) (Finset.mem_univ p'.1))
      have := congrArg Gmap hfeq.2; rw [hinvW p'.2 hpos', hinvW u hu] at this
      exact hne (Prod.ext hfeq.1 this)
  unfold AdmissiblePenalty.condVal
  have hsumW : ∑ u, Jw.snd.p u * ctx.F.val (Jw.condSnd u) =
      ∑ u ∈ Finset.univ.filter (fun u => 0 < Jw.snd.p u), Jw.snd.p u * ctx.F.val (Jw.condSnd u) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun u _ => ?_)
    split_ifs with hp0
    · rfl
    · have h0 : Jw.snd.p u = 0 := le_antisymm (not_lt.mp hp0) (Jw.snd.nonneg u)
      rw [h0, zero_mul]
  have hsumZ : ∑ u, Jz.snd.p u * ctx.F.val (Jz.condSnd u) =
      ∑ u ∈ Finset.univ.filter (fun u => 0 < Jz.snd.p u), Jz.snd.p u * ctx.F.val (Jz.condSnd u) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun u _ => ?_)
    split_ifs with hp0
    · rfl
    · have h0 : Jz.snd.p u = 0 := le_antisymm (not_lt.mp hp0) (Jz.snd.nonneg u)
      rw [h0, zero_mul]
  change ∑ u, Jw.snd.p u * ctx.F.val (Jw.condSnd u) = ∑ u, Jz.snd.p u * ctx.F.val (Jz.condSnd u)
  rw [hsumW, hsumZ]
  refine Finset.sum_nbij Fmap ?_ ?_ ?_ ?_
  · intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmatch u (Finset.mem_filter.mp hu).2).1.symm ▸ (Finset.mem_filter.mp hu).2⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    have := congrArg Gmap heq
    rwa [hinvW u₁ (Finset.mem_filter.mp hu₁).2, hinvW u₂ (Finset.mem_filter.mp hu₂).2] at this
  · intro v0 hv0
    have hvpos := (Finset.mem_filter.mp hv0).2
    have hupos : 0 < Jw.snd.p (Gmap v0) := by
      have hWs : Jw.snd = Jz.snd.map Gmap := by
        rw [hJw_eq]; unfold FinLaw.snd; rw [FinLaw.map_comp]; symm; rw [FinLaw.map_comp]; rfl
      rw [hWs, FinLaw.map_p]
      exact lt_of_lt_of_le hvpos (Finset.single_le_sum (fun x _ => Jz.snd.nonneg x)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ v0, rfl⟩))
    exact ⟨Gmap v0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hupos⟩, hinvZ v0 hvpos⟩
  · intro u hu; obtain ⟨hpv, hcond⟩ := hmatch u (Finset.mem_filter.mp hu).2; rw [hpv, hcond]

/-- `semR w v` is invariant under replacing `v` by `v' = binRem v (binRref w)` and dropping
    independent blocks disjoint from `v'` (i.e. `binPosterior w v = some (pw, pv)`). -/
lemma semR_eq_posterior (w : List ℕ) (v : ℕ) (hw : ∀ x ∈ w, x < 64) (hv : v < 64)
    (pw : List ℕ) (pv : ℕ) (hpost : binPosterior w v = some (pw, pv)) :
    (∀ x ∈ pw, x < 64) ∧ pv < 64 ∧ ctx.semR w v = ctx.semR pw pv := by
  unfold binPosterior at hpost
  dsimp only at hpost
  set rw0 := binRref w
  set v1 := binRem v rw0
  split_ifs at hpost with hv1_0
  simp only [Option.some.injEq, Prod.mk.injEq] at hpost
  obtain ⟨rfl, rfl⟩ := hpost
  obtain ⟨hrw, hspw⟩ := binRref_spec 6 w hw
  obtain ⟨hv1_lt, hv1_diff, _⟩ := binRem_spec 6 rw0 v hrw hv
  have hrw_pos : ∀ x ∈ rw0, 0 < x := fun x hx => (hrw.1 x hx).1
  have hrw_lt : ∀ x ∈ rw0, x < 64 := fun x hx => (hrw.1 x hx).2
  set use := (binBlocks rw0).foldl (fun acc b => if (b &&& v1) != 0 then acc ||| b else acc) v1
  set pw := rw0.filter (fun x => (x &&& use) != 0)
  set rest := rw0.filter (fun x => (x &&& use) == 0)
  have hpw_lt : ∀ x ∈ pw, x < 64 := fun x hx => hrw_lt x (List.mem_filter.mp hx).1
  have hrest_lt : ∀ x ∈ rest, x < 64 := fun x hx => hrw_lt x (List.mem_filter.mp hx).1
  refine ⟨hpw_lt, hv1_lt, ?_⟩
  · -- First show rw0 = pw ++ rest (as row spaces) and (pw ++ [v1]) is disjoint from rest!
    obtain ⟨hb_pos, hb_disj, hb_nd, hb_uniq, _⟩ := binBlocks_spec rw0 hrw_pos
    have huse_blocks : ∀ b ∈ binBlocks rw0,
        ((b &&& v1) != 0 → (b &&& use) = b) ∧ ((b &&& v1) = 0 → (b &&& use) = 0) := by
      have hfold_use : ∀ (bs : List ℕ) (acc : ℕ),
          (∀ b ∈ bs, ∀ b' ∈ bs, b = b' ∨ (b &&& b') = 0) →
          (∀ b ∈ bs, ((b &&& v1) = 0 → (b &&& acc) = 0)) →
          let res := bs.foldl (fun a b => if (b &&& v1) != 0 then a ||| b else a) acc
          (∀ b ∈ bs, (b &&& v1) ≠ 0 → (b &&& res) = b) ∧
          (∀ b ∈ bs, (b &&& v1) = 0 → (b &&& res) = 0) ∧
          (∀ k, acc.testBit k = true → res.testBit k = true) := by
        intro bs
        induction bs with
        | nil => intro acc _ _; exact ⟨by simp, by simp, fun _ h => h⟩
        | cons b0 tl ihtl =>
          intro acc hdisj_bs hacc_zero
          simp only [List.foldl_cons]
          have hdisj_tl : ∀ b ∈ tl, ∀ b' ∈ tl, b = b' ∨ (b &&& b') = 0 :=
            fun b hb b' hb' => hdisj_bs b (List.mem_cons_of_mem _ hb) b' (List.mem_cons_of_mem _ hb')
          by_cases hov : ((b0 &&& v1) != 0) = true
          · simp only [hov, ↓reduceIte]
            have hacc' : ∀ b ∈ tl, (b &&& v1) = 0 → (b &&& (acc ||| b0)) = 0 := by
              intro b hb hbv0
              have hba := hacc_zero b (List.mem_cons_of_mem _ hb) hbv0
              have hbb0 : (b &&& b0) = 0 := by
                rcases hdisj_bs b (List.mem_cons_of_mem _ hb) b0 (List.mem_cons_self ..) with rfl | h0
                · simp [hbv0] at hov
                · exact h0
              apply Nat.eq_of_testBit_eq; intro k
              have h1 := congrArg (fun n => n.testBit k) hba
              have h2 := congrArg (fun n => n.testBit k) hbb0
              rw [Nat.testBit_and, Nat.zero_testBit] at h1 h2 ⊢
              rw [Nat.testBit_or]
              cases hb1 : b.testBit k <;> cases ha1 : acc.testBit k <;> cases hb01 : b0.testBit k <;> simp [hb1, ha1, hb01] at h1 h2 ⊢
            obtain ⟨r1, r2, r3⟩ := ihtl (acc ||| b0) hdisj_tl hacc'
            refine ⟨fun b hb hbv => ?_, fun b hb hbv0 => ?_, fun k hk => r3 k (by rw [Nat.testBit_or, hk]; rfl)⟩
            · rcases List.mem_cons.mp hb with rfl | hb'
              · apply Nat.eq_of_testBit_eq; intro k
                rw [Nat.testBit_and]
                cases hbk : b.testBit k
                · rfl
                · rw [r3 k (by rw [Nat.testBit_or, hbk, Bool.or_true])]; rfl
              · exact r1 b hb' hbv
            · rcases List.mem_cons.mp hb with rfl | hb'
              · simp [hbv0] at hov
              · exact r2 b hb' hbv0
          · simp only [hov, Bool.false_eq_true, ↓reduceIte]
            have hb0v : (b0 &&& v1) = 0 := by simpa using hov
            have hacc' : ∀ b ∈ tl, (b &&& v1) = 0 → (b &&& acc) = 0 :=
              fun b hb hbv0 => hacc_zero b (List.mem_cons_of_mem _ hb) hbv0
            obtain ⟨r1, r2, r3⟩ := ihtl acc hdisj_tl hacc'
            refine ⟨fun b hb hbv => ?_, fun b hb hbv0 => ?_, r3⟩
            · rcases List.mem_cons.mp hb with rfl | hb'
              · exact (hbv hb0v).elim
              · exact r1 b hb' hbv
            · rcases List.mem_cons.mp hb with hb_eq | hb'
              · subst b
                -- b = b0: since (b0 &&& acc) = 0 and every b' ∈ tl with (b' &&& v1) ≠ 0 has (b0 &&& b') = 0!
                have hfold0 : ∀ (ls : List ℕ) (a : ℕ), (b0 &&& a) = 0 → (∀ b' ∈ ls, (b' &&& v1) ≠ 0 → (b0 &&& b') = 0) →
                    (b0 &&& ls.foldl (fun u y => if (y &&& v1) != 0 then u ||| y else u) a) = 0 := by
                  intro ls; induction ls with
                  | nil => intro a ha _; exact ha
                  | cons y ys ihls =>
                    intro a ha hall; simp only [List.foldl_cons]; split_ifs with hy
                    · refine ihls _ ?_ (fun b' hb' => hall b' (List.mem_cons_of_mem _ hb'))
                      have hby := hall y (List.mem_cons_self ..) (by simpa using hy)
                      apply Nat.eq_of_testBit_eq; intro k
                      have h1 := congrArg (fun n => n.testBit k) ha
                      have h2 := congrArg (fun n => n.testBit k) hby
                      rw [Nat.testBit_and, Nat.zero_testBit] at h1 h2 ⊢
                      rw [Nat.testBit_or]
                      cases hb01 : b0.testBit k <;> cases ha1 : a.testBit k <;> cases hy1 : y.testBit k <;> simp [hb01, ha1, hy1] at h1 h2 ⊢
                    · exact ihls a ha (fun b' hb' => hall b' (List.mem_cons_of_mem _ hb'))
                exact hfold0 tl acc (hacc_zero b0 (List.mem_cons_self ..) hb0v) (fun b' hb' hb'v => by
                  rcases hdisj_bs b0 (List.mem_cons_self ..) b' (List.mem_cons_of_mem _ hb') with rfl | h0
                  · exact (hb'v hb0v).elim
                  · exact h0)
              · exact r2 b hb' hbv0
      obtain ⟨h1, h2, _⟩ := hfold_use (binBlocks rw0) v1 hb_disj (fun b _ hbv => hbv)
      exact fun b hb => ⟨fun h => h1 b hb (by simpa using h), h2 b hb⟩
    have hdisj_pw_rest : (binSupport (pw ++ [v1]) &&& binSupport rest) = 0 := by
      -- Every x ∈ pw ++ [v1] satisfies (x &&& use) = x, while every y ∈ rest satisfies (y &&& use) = 0!
      have hv1_in_use : (v1 &&& use) = v1 := by
        have hmono : ∀ (bs : List ℕ) (acc : ℕ), (v1 &&& acc) = v1 →
            (v1 &&& bs.foldl (fun a b => if (b &&& v1) != 0 then a ||| b else a) acc) = v1 := by
          intro bs; induction bs with
          | nil => intro acc ha; exact ha
          | cons b tl ih =>
            intro acc ha; simp only [List.foldl_cons]; split_ifs
            · refine ih (acc ||| b) ?_
              apply Nat.eq_of_testBit_eq; intro k
              have h1 := congrArg (fun n => n.testBit k) ha
              rw [Nat.testBit_and] at h1 ⊢
              rw [Nat.testBit_or]
              cases hv1 : v1.testBit k <;> cases ha1 : acc.testBit k <;> cases hb1 : b.testBit k <;> simp [hv1, ha1] at h1 ⊢
            · exact ih acc ha
        exact hmono (binBlocks rw0) v1 (Nat.and_self v1)
      have hpw_in_use : ∀ x ∈ pw ++ [v1], (x &&& use) = x := by
        intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · have hx_rw := (List.mem_filter.mp hx).1
          have hx_nz : (x &&& use) ≠ 0 := by simpa using (List.mem_filter.mp hx).2
          obtain ⟨b, hb, hxb, _⟩ := hb_uniq x hx_rw
          by_cases hbv : (b &&& v1) = 0
          · exfalso
            have hbu0 := (huse_blocks b hb).2 hbv
            have hxu0 : (x &&& use) = 0 := by
              apply Nat.eq_of_testBit_eq; intro k
              have h1 := congrArg (fun n => n.testBit k) hxb
              have h2 := congrArg (fun n => n.testBit k) hbu0
              rw [Nat.testBit_and] at h1 h2 ⊢; rw [Nat.zero_testBit] at h2 ⊢
              cases hxk : x.testBit k <;> cases hbk : b.testBit k <;> cases huk : use.testBit k <;> simp [hxk, hbk, huk] at h1 h2 ⊢
            exact hx_nz hxu0
          · have hbu := (huse_blocks b hb).1 (by simpa using hbv)
            apply Nat.eq_of_testBit_eq; intro k
            have h1 := congrArg (fun n => n.testBit k) hxb
            have h2 := congrArg (fun n => n.testBit k) hbu
            rw [Nat.testBit_and] at h1 h2 ⊢
            cases hxk : x.testBit k <;> cases hbk : b.testBit k <;> cases huk : use.testBit k <;> simp [hxk, hbk, huk] at h1 h2 ⊢
        · exact hv1_in_use
      have hrest_out_use : ∀ y ∈ rest, (y &&& use) = 0 := fun y hy => by simpa using (List.mem_filter.mp hy).2
      have hsup1 : ∀ k, (binSupport (pw ++ [v1])).testBit k = true → use.testBit k = true := by
        intro k hk
        have hfl : ∀ (l : List ℕ) (acc : ℕ), (∀ x ∈ l, (x &&& use) = x) →
            (acc.testBit k = true → use.testBit k = true) →
            (l.foldl (· ||| ·) acc).testBit k = true → use.testBit k = true := by
          intro l; induction l with
          | nil => intro acc _ ha; exact ha
          | cons y ys ihy =>
            intro acc hall ha hres; simp only [List.foldl_cons] at hres
            refine ihy (acc ||| y) (fun z hz => hall z (List.mem_cons_of_mem _ hz)) (fun hor => ?_) hres
            rw [Nat.testBit_or, Bool.or_eq_true] at hor
            rcases hor with ha' | hy'
            · exact ha ha'
            · have := congrArg (fun n => n.testBit k) (hall y (List.mem_cons_self ..))
              rw [Nat.testBit_and, hy', Bool.true_and] at this; exact this
        exact hfl (pw ++ [v1]) 0 hpw_in_use (by simp) hk
      have hsup2 : ∀ k, (binSupport rest).testBit k = true → use.testBit k = false := by
        intro k hk
        have hfl : ∀ (l : List ℕ) (acc : ℕ), (∀ x ∈ l, (x &&& use) = 0) →
            (acc.testBit k = true → use.testBit k = false) →
            (l.foldl (· ||| ·) acc).testBit k = true → use.testBit k = false := by
          intro l; induction l with
          | nil => intro acc _ ha; exact ha
          | cons y ys ihy =>
            intro acc hall ha hres; simp only [List.foldl_cons] at hres
            refine ihy (acc ||| y) (fun z hz => hall z (List.mem_cons_of_mem _ hz)) (fun hor => ?_) hres
            rw [Nat.testBit_or, Bool.or_eq_true] at hor
            rcases hor with ha' | hy'
            · exact ha ha'
            · have := congrArg (fun n => n.testBit k) (hall y (List.mem_cons_self ..))
              rw [Nat.testBit_and, hy', Bool.true_and, Nat.zero_testBit] at this; exact this
        exact hfl rest 0 hrest_out_use (by simp) hk
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and, Nat.zero_testBit]
      cases h1 : (binSupport (pw ++ [v1])).testBit k
      · rfl
      · cases h2 : (binSupport rest).testBit k
        · rfl
        · have u1 := hsup1 k h1; have u2 := hsup2 k h2; simp [u1] at u2
    have hdisj_pw_only : (binSupport pw &&& binSupport rest) = 0 := by
      apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and, Nat.zero_testBit]
      have h0 := congrArg (fun n => n.testBit k) hdisj_pw_rest
      rw [Nat.testBit_and, Nat.zero_testBit] at h0
      have hsub : (binSupport pw).testBit k = true → (binSupport (pw ++ [v1])).testBit k = true := by
        intro hk
        have hfl : ∀ (l : List ℕ) (a : ℕ), a.testBit k = true → (l.foldl (· ||| ·) a).testBit k = true := by
          intro l; induction l with
          | nil => intro a ha; exact ha
          | cons y ys ih => intro a ha; simp only [List.foldl_cons]; exact ih _ (by rw [Nat.testBit_or, ha]; rfl)
        simpa [binSupport, List.foldl_append] using hfl [v1] (binSupport pw) hk
      cases h1 : (binSupport pw).testBit k
      · rfl
      · rw [hsub h1, Bool.true_and] at h0; rw [h0]; rfl
    have hsp_split : binRowSpace 6 rw0 = binRowSpace 6 (pw ++ rest) := by
      apply le_antisymm
      · refine binRowSpace_mono (fun x hx => ?_)
        by_cases hxu : ((x &&& use) != 0) = true
        · exact binRowSpace_subset_of_mem (List.mem_append_left _ (List.mem_filter.mpr ⟨hx, hxu⟩))
        · exact binRowSpace_subset_of_mem (List.mem_append_right _ (List.mem_filter.mpr ⟨hx, by simpa using hxu⟩))
      · refine binRowSpace_mono (fun x hx => ?_)
        rcases List.mem_append.mp hx with h | h
        · exact binRowSpace_subset_of_mem (List.mem_filter.mp h).1
        · exact binRowSpace_subset_of_mem (List.mem_filter.mp h).1
    -- Offset equality: semH (w ++ [v]) - semH w = semH (pw ++ [v1]) - semH pw!
    have hoff_eq : ctx.semH (w ++ [v]) - ctx.semH w = ctx.semH (pw ++ [v1]) - ctx.semH pw := by
      have hsp_wv : binRowSpace 6 (w ++ [v]) = binRowSpace 6 ((pw ++ [v1]) ++ rest) := by
        rw [binRowSpace_append, ← hspw, hsp_split, binRowSpace_append, binRowSpace_append, binRowSpace_append]
        have hv_eq : binRowSpace 6 rw0 ⊔ binRowSpace 6 [v] = binRowSpace 6 rw0 ⊔ binRowSpace 6 [v1] := by
          apply le_antisymm
          · refine sup_le le_sup_left (Submodule.span_le.mpr (by
              rintro _ ⟨z, hz, rfl⟩
              simp only [List.mem_singleton] at hz; rw [hz]
              have heq : binVec 6 v = (binVec 6 v1 + binVec 6 v) + binVec 6 v1 := by
                ext i; simp only [Pi.add_apply]; exact (zmod2_add_left_cancel _ _).symm
              rw [heq]; exact Submodule.add_mem _ (Submodule.mem_sup_left hv1_diff) (Submodule.mem_sup_right (binRowSpace_subset_of_mem (by simp)))))
          · refine sup_le le_sup_left (Submodule.span_le.mpr (by
              rintro _ ⟨z, hz, rfl⟩
              simp only [List.mem_singleton] at hz; rw [hz]
              have heq : binVec 6 v1 = (binVec 6 v1 + binVec 6 v) + binVec 6 v := by
                ext i; simp only [Pi.add_apply]; exact (zmod2_add_add_cancel _ _).symm
              rw [heq]; exact Submodule.add_mem _ (Submodule.mem_sup_left hv1_diff) (Submodule.mem_sup_right (binRowSpace_subset_of_mem (by simp)))))
        rw [← binRowSpace_append, ← hsp_split, hv_eq, hsp_split, binRowSpace_append]
        ac_rfl
      rw [ctx.semH_eq_of_rowSpace_eq (w ++ [v]) ((pw ++ [v1]) ++ rest)
            (fun x hx => by rcases List.mem_append.mp hx with h | h; exact hw x h; simp at h; subst h; exact hv)
            (fun x hx => by
              simp only [List.mem_append, List.mem_singleton] at hx
              rcases hx with (h | rfl) | h; exact hpw_lt x h; exact hv1_lt; exact hrest_lt x h)
            hsp_wv,
          ctx.semH_eq_of_rowSpace_eq w (pw ++ rest) hw
            (fun x hx => by rcases List.mem_append.mp hx with h | h; exact hpw_lt x h; exact hrest_lt x h)
            (hspw.symm.trans hsp_split),
          ctx.semH_append_disjoint (pw ++ [v1]) rest
            (fun x hx => by rcases List.mem_append.mp hx with h | h; exact hpw_lt x h; simp at h; subst h; exact hv1_lt)
            hrest_lt hdisj_pw_rest,
          ctx.semH_append_disjoint pw rest hpw_lt hrest_lt hdisj_pw_only]
      ring
    -- Penalty equality: fiberwise on c, F(v·Z | rw0·Z) = F(v1·Z | pw·Z)!
    have hF_eq : ∀ c : G,
        ctx.F.condVal ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun z => (evalBinMask 6 v z, evalBinSpace 6 rw0 z))) =
        ctx.F.condVal ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun z => (evalBinMask 6 v1 z, evalBinSpace 6 (binRref pw) z))) := by
      intro c
      -- Step 1: translate v to v1 modulo rw0 (since binVec v + binVec v1 ∈ binRowSpace rw0)
      obtain ⟨fshift, hfshift⟩ := exists_fn_of_mem_binRowSpace ctx.ht rw0 (binVec 6 v1 + binVec 6 v) hv1_diff
      have hv_tr : ∀ z : Fin 6 → G, evalBinMask 6 v z = evalBinMask 6 v1 z + fshift (evalBinSpace 6 rw0 z) := by
        intro z
        rw [← hfshift z, evalBinVec_add ctx.ht]
        change evalBinMask 6 v z = evalBinMask 6 v1 z + (evalBinMask 6 v1 z + evalBinMask 6 v z)
        rw [← add_assoc, two_torsion_add_self ctx.ht, zero_add]
      have htr_F : ctx.F.condVal ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun z => (evalBinMask 6 v z, evalBinSpace 6 rw0 z))) =
          ctx.F.condVal ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun z => (evalBinMask 6 v1 z, evalBinSpace 6 rw0 z))) := by
        have h1 := condGapSign_const_true ctx.F ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun z => (evalBinMask 6 v z, evalBinSpace 6 rw0 z)))
        have h2 := condGapSign_const_true ctx.F ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun z => (evalBinMask 6 v1 z, evalBinSpace 6 rw0 z)))
        have hmap : (FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun z => (evalBinMask 6 v z, evalBinSpace 6 rw0 z)) =
            ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun z => (evalBinMask 6 v1 z, evalBinSpace 6 rw0 z))).map
              (fun xu => (xu.1 + fshift xu.2, xu.2)) := by
          rw [FinLaw.map_comp]; congr 1; funext z; exact Prod.ext (hv_tr z) rfl
        conv_lhs at h1 => rw [hmap, condGapSign_translate_cond]
        linarith
      rw [htr_F, ctx.condVal_evalBinSpace_eq_of_rowSpace_eq (ctx.P c) v1 rw0 (pw ++ rest) hsp_split]
      -- Step 2: drop independent conditioning rest since (pw ++ [v1]) and rest have disjoint supports!
      have hind := iid6_indep_disjoint (ctx.P c) (pw ++ [v1]) rest hdisj_pw_rest
      let J1 : FinLaw (G × (Fin pw.length → G)) :=
        (FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun z => (evalBinMask 6 v1 z, evalBinSpace 6 pw z))
      let J2 : FinLaw (Fin rest.length → G) :=
        (FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 rest)
      let J12 : FinLaw (G × ((Fin pw.length → G) × (Fin rest.length → G))) :=
        (FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun z => (evalBinMask 6 v1 z, (evalBinSpace 6 pw z, evalBinSpace 6 rest z)))
      have hJ12_prod : J12.map (fun t0 => ((t0.1, t0.2.1), t0.2.2)) = J1.prod J2 := by
        classical
        let φ : (Fin (pw ++ [v1]).length → G) → G × (Fin pw.length → G) :=
          fun u => (u ⟨pw.length, by simp⟩, fun j => u ⟨j.1, by simp⟩)
        have hφ_eq : ∀ z, φ (evalBinSpace 6 (pw ++ [v1]) z) = (evalBinMask 6 v1 z, evalBinSpace 6 pw z) := fun z =>
          Prod.ext (by simp [φ, evalBinSpace]) (funext fun j => by simp [φ, evalBinSpace, List.getElem_append_left j.2])
        have hLHS : J12.map (fun t0 => ((t0.1, t0.2.1), t0.2.2)) =
            ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun z => (evalBinSpace 6 (pw ++ [v1]) z, evalBinSpace 6 rest z))).map
              (fun uv => (φ uv.1, uv.2)) := by
          unfold J12; rw [FinLaw.map_comp, FinLaw.map_comp]; congr 1; funext z; exact Prod.ext (hφ_eq z).symm rfl
        have hJ1 : J1 = ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 (pw ++ [v1]))).map φ := by
          unfold J1; rw [FinLaw.map_comp]; congr 1; funext z; exact (hφ_eq z).symm
        rw [hLHS, hind, hJ1]
        ext ⟨a, b⟩
        rw [FinLaw.prod_p, FinLaw.map_p, FinLaw.map_p, Finset.sum_mul]
        have hf : Finset.univ.filter (fun uv : (Fin (pw ++ [v1]).length → G) × (Fin rest.length → G) =>
            (φ uv.1, uv.2) = (a, b)) =
            (Finset.univ.filter (fun u => φ u = a)).image (fun u => (u, b)) := by
          ext ⟨u, r0⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_image]
          exact ⟨fun ⟨h1, h2⟩ => ⟨u, h1, ⟨rfl, h2.symm⟩⟩, fun ⟨u', h1, heq⟩ => by rcases heq with ⟨rfl, rfl⟩; exact ⟨h1, rfl⟩⟩
        rw [hf, Finset.sum_image (fun u₁ _ u₂ _ h => congrArg Prod.fst h)]
        exact Finset.sum_congr rfl (fun u _ => FinLaw.prod_p _ _ (u, b))
      -- Therefore J12.condSnd (u, r) = J1.condSnd u and J12.snd = J1.snd.prod J2, so F.condVal J12 = F.condVal J1!
      have hJ12_F : ctx.F.condVal J12 = ctx.F.condVal J1 := by
        let eAss : G × ((Fin pw.length → G) × (Fin rest.length → G)) ≃ (G × (Fin pw.length → G)) × (Fin rest.length → G) :=
          { toFun := fun t0 => ((t0.1, t0.2.1), t0.2.2), invFun := fun t0 => (t0.1.1, (t0.1.2, t0.2)),
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        have hp_J12 : ∀ g u r0, J12.p (g, (u, r0)) = J1.p (g, u) * J2.p r0 := by
          intro g u r0
          have h1 := congrArg (fun L : FinLaw _ => L.p ((g, u), r0)) hJ12_prod
          rw [FinLaw.prod_p] at h1
          have h2 : (J12.map eAss).p ((g, u), r0) = J12.p (g, (u, r0)) := FinLaw.map_p_of_equiv J12 eAss ((g, u), r0)
          exact h2.symm.trans h1
        have hsnd_J12 : ∀ u r0, J12.snd.p (u, r0) = J1.snd.p u * J2.p r0 := fun u r0 => by
          rw [FinLaw.snd_p, FinLaw.snd_p, Finset.sum_mul]
          exact Finset.sum_congr rfl (fun g _ => hp_J12 g u r0)
        have hcond_J12 : ∀ u r0, 0 < J1.snd.p u → 0 < J2.p r0 → J12.condSnd (u, r0) = J1.condSnd u := by
          intro u r0 hu hr
          have hpos : 0 < J12.snd.p (u, r0) := by rw [hsnd_J12]; exact mul_pos hu hr
          ext g; rw [J12.condSnd_p_of_pos hpos, J1.condSnd_p_of_pos hu, hp_J12, hsnd_J12]
          exact mul_div_mul_right _ _ (ne_of_gt hr)
        unfold AdmissiblePenalty.condVal
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rcases eq_or_lt_of_le (J1.snd.nonneg u) with hu0 | hupos
        · simp [hsnd_J12, ← hu0]
        · have hterm : ∀ r0 : Fin rest.length → G,
              J12.snd.p (u, r0) * ctx.F.val (J12.condSnd (u, r0)) = J2.p r0 * (J1.snd.p u * ctx.F.val (J1.condSnd u)) := by
            intro r0; rcases eq_or_lt_of_le (J2.nonneg r0) with hr0 | hrpos
            · simp [hsnd_J12, ← hr0]
            · rw [hsnd_J12, hcond_J12 u r0 hupos hrpos]; ring
          simp_rw [hterm, ← Finset.sum_mul, J2.sum_eq_one, one_mul]
      -- Connect (pw ++ rest) conditioning to J12 conditioning via equiv!
      let ePR : (Fin pw.length → G) × (Fin rest.length → G) ≃ (Fin (pw ++ rest).length → G) :=
        { toFun := fun uv j => if h : j.1 < pw.length then uv.1 ⟨j.1, h⟩ else uv.2 ⟨j.1 - pw.length, by have := j.2; simp at this; omega⟩
          invFun := fun u => (fun j => u ⟨j.1, by simp; omega⟩, fun j => u ⟨pw.length + j.1, by simp⟩)
          left_inv := fun ⟨u, r0⟩ => Prod.ext (funext fun j => by simp [j.2])
            (funext fun j => by simp [show ¬(pw.length + j.1 < pw.length) by omega])
          right_inv := fun u => funext fun j => by
            dsimp only; split_ifs with hlt
            · rfl
            · have hj : pw.length + (j.1 - pw.length) = j.1 := by omega
              congr 1; exact Fin.ext hj }
      have hPR_eq : (FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun z => (evalBinMask 6 v1 z, evalBinSpace 6 (pw ++ rest) z)) =
          J12.map (fun xu => (xu.1, ePR xu.2)) := by
        unfold J12; rw [FinLaw.map_comp]; congr 1; funext z
        refine Prod.ext rfl (funext fun j => ?_)
        dsimp only [Function.comp_apply, ePR, Equiv.coe_fn_mk, evalBinSpace]; split_ifs with hlt
        · simp [List.getElem_append_left hlt]
        · simp [List.getElem_append_right (by omega : pw.length ≤ j.1)]
      have hF_PR : ctx.F.condVal ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun z => (evalBinMask 6 v1 z, evalBinSpace 6 (pw ++ rest) z))) =
          ctx.F.condVal J12 := by
        have h1 := condGapSign_const_true ctx.F ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun z => (evalBinMask 6 v1 z, evalBinSpace 6 (pw ++ rest) z)))
        have h2 := condGapSign_const_true ctx.F J12
        conv_lhs at h1 => rw [hPR_eq, condGapSign_map_snd_equiv]
        rw [show ((fun _ => true) ∘ ePR) = (fun _ => true) from rfl] at h1
        linarith
      rw [hF_PR, hJ12_F, ctx.condVal_evalBinSpace_eq_of_rowSpace_eq (ctx.P c) v1 pw (binRref pw)
        (binRref_spec 6 pw hpw_lt).2.symm]
    unfold semR
    dsimp only
    rw [hoff_eq]
    congr 1
    refine Finset.sum_congr rfl (fun c _ => by rw [hF_eq c])

/-- `semR [] (2^i) = 0`. -/
lemma semR_unit_zero (v : ℕ) (hv : v < 64) (hp1 : binPopcount v = 1) :
    ctx.semR [] v = 0 := by
  have hcard : ((Finset.range 12).filter (fun i => v.testBit i)).card = 1 := by
    rw [← binPopcount_eq_card_bits v (by omega)]; exact hp1
  obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hcard
  have hi0_mem : i0 ∈ (Finset.range 12).filter (fun i => v.testBit i) := hi0 ▸ Finset.mem_singleton_self i0
  have hi0_bit : v.testBit i0 = true := (Finset.mem_filter.mp hi0_mem).2
  have hi0_lt6 : i0 < 6 := by
    by_contra hge; push Not at hge
    have := testBit_eq_false_of_lt64 hv hge
    simp [hi0_bit] at this
  have hv_eq : v = 2 ^ i0 := by
    apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_two_pow]
    by_cases hk : i0 = k
    · subst hk; simp [hi0_bit]
    · simp only [hk, decide_false]
      by_cases hk12 : k < 12
      · by_contra ht; have htrue : v.testBit k = true := by cases h : v.testBit k <;> simp_all
        have hkm : k ∈ (Finset.range 12).filter (fun i => v.testBit i) := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk12, htrue⟩
        rw [hi0, Finset.mem_singleton] at hkm; exact hk hkm.symm
      · exact testBit_eq_false_of_lt64 hv (by omega)
  subst hv_eq
  have hoff : ctx.semH ([] ++ [2 ^ i0]) - ctx.semH [] = 0 := by
    simp only [List.nil_append]
    have h0 : ctx.semH [] = 0 := by
      unfold semH; dsimp only
      have hr0 : binRref [] = [] := rfl
      rw [hr0]; simp only [List.length_nil, Nat.cast_zero, zero_mul, sub_zero]
      refine Finset.sum_eq_zero (fun c _ => ?_)
      let : Subsingleton (Fin ([] : List ℕ).length → G) := ⟨fun _ _ => funext fun j => Fin.elim0 j⟩
      rw [shannonH_eq_zero_of_subsingleton, mul_zero]
    rw [ctx.semH_unit_singleton ⟨i0, hi0_lt6⟩, h0, sub_zero]
  unfold semR; dsimp only
  rw [hoff, add_zero]
  refine Finset.sum_eq_zero (fun c _ => ?_)
  have hr0 : binRref [] = [] := rfl
  rw [hr0]
  have hFc : ctx.F.condVal ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun z => (evalBinMask 6 (2 ^ i0) z, evalBinSpace 6 [] z))) =
      ctx.F.val (ctx.P c) := by
    let J := (FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun z => (evalBinMask 6 (2 ^ i0) z, evalBinSpace 6 [] z))
    let u0 : Fin 0 → G := default
    have huniv : (Finset.univ : Finset (Fin 0 → G)) = {u0} := by
      ext u; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext j; exact Fin.elim0 j
    have hsnd1 : J.snd.p u0 = 1 := by
      have h1 := J.snd.sum_eq_one
      change ∑ u : Fin 0 → G, J.snd.p u = 1 at h1
      rw [huniv, Finset.sum_singleton] at h1; exact h1
    have hcond : J.condSnd u0 = ctx.P c := by
      have hpos : 0 < J.snd.p u0 := by rw [hsnd1]; norm_num
      ext g; rw [J.condSnd_p_of_pos hpos, hsnd1, div_one]
      have hfst : J.p (g, u0) = J.fst.p g := by rw [FinLaw.fst_p, huniv, Finset.sum_singleton]
      rw [hfst]
      have hJfst : J.fst = ctx.P c := by
        unfold J FinLaw.fst; rw [FinLaw.map_comp]
        have hev : (Prod.fst ∘ fun z : Fin 6 → G => (evalBinMask 6 (2 ^ i0) z, evalBinSpace 6 [] z)) =
            fun z => z ⟨i0, hi0_lt6⟩ := funext fun z => by
          simp only [Function.comp_apply, evalBinMask, evalBinVec]
          have ht : ∀ j : Fin 6, (if binVec 6 (2 ^ i0) j = 1 then z j else 0) =
              if j = ⟨i0, hi0_lt6⟩ then z ⟨i0, hi0_lt6⟩ else 0 := fun j => by
            simp only [binVec, Nat.testBit_two_pow]; by_cases hji : j = ⟨i0, hi0_lt6⟩
            · subst hji; simp
            · have hne : i0 ≠ j.1 := fun h => hji (Fin.ext h.symm); simp [hne, hji]
          simp only [ht, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hev, FinLaw.pi_eval]
      rw [hJfst]
    unfold AdmissiblePenalty.condVal
    change ∑ u : Fin 0 → G, J.snd.p u * ctx.F.val (J.condSnd u) = ctx.F.val (ctx.P c)
    rw [huniv, Finset.sum_singleton, hsnd1, one_mul, hcond]
  rw [hFc, sub_self, mul_zero]

/-- `semR` is invariant under valid coordinate relabeling `binRelabel order`! -/
lemma semR_relabel (pw : List ℕ) (pv : ℕ) (hpw : ∀ x ∈ pw, x < 64) (hpv : pv < 64)
    (order : List ℕ) (hnd : order.Nodup)
    (hord_len : order.length = binPopcount (binSupport pw ||| pv))
    (hord_bits : ∀ i ∈ order, (((binSupport pw ||| pv) >>> i) &&& 1) != 0) :
    let z := binRref (pw.map (binRelabel order))
    let v' := binRem (binRelabel order pv) z
    ctx.semR z v' = ctx.semR pw pv := by
  intro z v'
  have hsup_eq : binSupport (pw ++ [pv]) = binSupport pw ||| pv := by
    simp [binSupport, List.foldl_append]
  have hsup_lt : binSupport pw ||| pv < 64 := by
    rw [← hsup_eq]
    exact binSupport_lt_two_pow 6 (pw ++ [pv]) (fun x hx => by
      rcases List.mem_append.mp hx with h | h; exact hpw x h; simp at h; subst h; exact hpv)
  have hord_lt : ∀ i ∈ order, i < 6 := by
    intro i hi; have hb := hord_bits i hi
    have htb : (binSupport pw ||| pv).testBit i = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      simp only [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, bne_iff_ne, ne_eq] at hb
      have hlt := Nat.mod_lt ((binSupport pw ||| pv) / 2 ^ i) (by norm_num : 0 < 2)
      simp [show ((binSupport pw ||| pv) / 2 ^ i) % 2 = 1 by omega]
    by_contra hge; push Not at hge
    have := testBit_eq_false_of_lt64 hsup_lt hge
    simp [htb] at this
  have hbits_in_order : ∀ k, (binSupport pw ||| pv).testBit k = true → k ∈ order := by
    intro k hk
    have hk6 : k < 6 := by
      by_contra hge; push Not at hge
      have := testBit_eq_false_of_lt64 hsup_lt hge
      simp [hk] at this
    let S := (Finset.range 12).filter (fun i => (binSupport pw ||| pv).testBit i)
    have hsub_fin : order.toFinset ⊆ S := by
      intro i hi; have him := List.mem_toFinset.mp hi; have hb := hord_bits i him
      simp only [S, Finset.mem_filter, Finset.mem_range]
      refine ⟨by have := hord_lt i him; omega, ?_⟩
      rw [Nat.testBit_eq_decide_div_mod_eq]
      simp only [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, bne_iff_ne, ne_eq] at hb
      have hlt := Nat.mod_lt ((binSupport pw ||| pv) / 2 ^ i) (by norm_num : 0 < 2)
      simp [show ((binSupport pw ||| pv) / 2 ^ i) % 2 = 1 by omega]
    have hcard_eq : order.toFinset.card = S.card := by
      rw [List.toFinset_card_of_nodup hnd, hord_len, binPopcount_eq_card_bits _ (by omega)]
    exact List.mem_toFinset.mp ((Finset.eq_of_subset_of_card_le hsub_fin (le_of_eq hcard_eq.symm)) ▸
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk⟩)
  obtain ⟨e, he⟩ := exists_perm_of_binOrder order hnd hord_lt
  have hrel_lt_any : ∀ x, binRelabel order x < 64 := by
    intro x; by_contra hge; push Not at hge
    have hpos : 0 < binRelabel order x := by omega
    have hb_ge : 6 ≤ Nat.log2 (binRelabel order x) := (Nat.le_log2 (Nat.ne_of_gt hpos)).mpr (by omega)
    have htb := Nat.testBit_log2 (Nat.ne_of_gt hpos)
    rw [binRelabel_eq_sum order x hnd] at htb
    have hcard : order.length ≤ 6 := by
      have hsub2 : order.toFinset ⊆ Finset.range 6 := fun i hi => Finset.mem_range.mpr (hord_lt i (List.mem_toFinset.mp hi))
      have hc := Finset.card_le_card hsub2; rw [List.toFinset_card_of_nodup hnd, Finset.card_range] at hc; exact hc
    simp [show ¬(Nat.log2 (binRelabel order x) < order.length) by omega] at htb
  have hz_lt : ∀ x ∈ z, x < 64 := fun x hx =>
    ((binRref_spec 6 (pw.map (binRelabel order)) (fun y hy => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hy; exact hrel_lt_any u)).1.1 x hx).2
  obtain ⟨hrz, hspz⟩ := binRref_spec 6 (pw.map (binRelabel order)) (fun y hy => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hy; exact hrel_lt_any u)
  obtain ⟨hv'_lt, hv'_diff, _⟩ := binRem_spec 6 z (binRelabel order pv) hrz (hrel_lt_any pv)
  -- First replace v' by binRelabel order pv and z by pw.map (binRelabel order), then undo permutation e!
  have hsemR_mod : ctx.semR z v' = ctx.semR (pw.map (binRelabel order)) (binRelabel order pv) := by
    have hsp_z : binRowSpace 6 z = binRowSpace 6 (pw.map (binRelabel order)) := hspz
    have hsp_zv : binRowSpace 6 (z ++ [v']) = binRowSpace 6 (pw.map (binRelabel order) ++ [binRelabel order pv]) := by
      rw [binRowSpace_append, binRowSpace_append, ← hspz]
      apply le_antisymm
      · refine sup_le le_sup_left (Submodule.span_le.mpr (by
          rintro _ ⟨x, hx, rfl⟩
          simp only [List.mem_singleton] at hx; subst hx
          have heq : binVec 6 v' = (binVec 6 v' + binVec 6 (binRelabel order pv)) + binVec 6 (binRelabel order pv) := by
            ext i; simp only [Pi.add_apply, binVec]; cases v'.testBit i.1 <;> cases (binRelabel order pv).testBit i.1 <;> decide
          rw [heq]; exact Submodule.add_mem _ (Submodule.mem_sup_left hv'_diff) (Submodule.mem_sup_right (binRowSpace_subset_of_mem (by simp)))))
      · refine sup_le le_sup_left (Submodule.span_le.mpr (by
          rintro _ ⟨x, hx, rfl⟩
          simp only [List.mem_singleton] at hx; subst hx
          have heq : binVec 6 (binRelabel order pv) = (binVec 6 v' + binVec 6 (binRelabel order pv)) + binVec 6 v' := by
            ext i; simp only [Pi.add_apply, binVec]; cases v'.testBit i.1 <;> cases (binRelabel order pv).testBit i.1 <;> decide
          rw [heq]; exact Submodule.add_mem _ (Submodule.mem_sup_left hv'_diff) (Submodule.mem_sup_right (binRowSpace_subset_of_mem (by simp)))))
    have hoff : ctx.semH (z ++ [v']) - ctx.semH z =
        ctx.semH (pw.map (binRelabel order) ++ [binRelabel order pv]) - ctx.semH (pw.map (binRelabel order)) := by
      rw [ctx.semH_eq_of_rowSpace_eq (z ++ [v']) _
            (fun x hx => by rcases List.mem_append.mp hx with h | h; exact hz_lt x h; simp at h; subst h; exact hv'_lt)
            (fun x hx => by rcases List.mem_append.mp hx with h | h; obtain ⟨u, _, rfl⟩ := List.mem_map.mp h; exact hrel_lt_any u; simp at h; subst h; exact hrel_lt_any pv)
            hsp_zv,
          ctx.semH_eq_of_rowSpace_eq z (pw.map (binRelabel order)) hz_lt
            (fun x hx => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx; exact hrel_lt_any u) hsp_z]
    have hF_c : ∀ c : G,
        ctx.F.condVal ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun x => (evalBinMask 6 v' x, evalBinSpace 6 (binRref z) x))) =
        ctx.F.condVal ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun x => (evalBinMask 6 (binRelabel order pv) x, evalBinSpace 6 z x))) := by
      intro c
      have hsp_rz : binRowSpace 6 (binRref z) = binRowSpace 6 z := (binRref_spec 6 z hz_lt).2
      rw [ctx.condVal_evalBinSpace_eq_of_rowSpace_eq (ctx.P c) v' (binRref z) z hsp_rz]
      obtain ⟨fsh, hfsh⟩ := exists_fn_of_mem_binRowSpace ctx.ht z (binVec 6 v' + binVec 6 (binRelabel order pv)) hv'_diff
      have htr : ∀ x, evalBinMask 6 v' x = evalBinMask 6 (binRelabel order pv) x + fsh (evalBinSpace 6 z x) := by
        intro x; rw [← hfsh x, evalBinVec_add ctx.ht]
        change evalBinMask 6 v' x = evalBinMask 6 (binRelabel order pv) x + (evalBinMask 6 v' x + evalBinMask 6 (binRelabel order pv) x)
        rw [add_comm (evalBinMask 6 v' x), ← add_assoc, two_torsion_add_self ctx.ht, zero_add]
      have h1 := condGapSign_const_true ctx.F ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun x => (evalBinMask 6 v' x, evalBinSpace 6 z x)))
      have h2 := condGapSign_const_true ctx.F ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun x => (evalBinMask 6 (binRelabel order pv) x, evalBinSpace 6 z x)))
      have hmap : (FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun x => (evalBinMask 6 v' x, evalBinSpace 6 z x)) =
          ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun x => (evalBinMask 6 (binRelabel order pv) x, evalBinSpace 6 z x))).map
            (fun xu => (xu.1 + fsh xu.2, xu.2)) := by
        rw [FinLaw.map_comp]; congr 1; funext x; exact Prod.ext (htr x) rfl
      have h3 : condGapSign ctx.F (fun _ => true) ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun x => (evalBinMask 6 v' x, evalBinSpace 6 z x))) =
          condGapSign ctx.F (fun _ => true) ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun x => (evalBinMask 6 (binRelabel order pv) x, evalBinSpace 6 z x))) := by
        rw [hmap, condGapSign_translate_cond]
      linarith
    unfold semR; dsimp only; rw [hoff]; congr 1
    exact Finset.sum_congr rfl (fun c _ => by rw [hF_c c])
  rw [hsemR_mod]
  -- Now prove semR (pw.map (binRelabel order)) (binRelabel order pv) = semR pw pv via permutation e!
  have hperm_eval : ∀ x : ℕ, x < 64 → (∀ k, x.testBit k = true → k ∈ order) → ∀ w0 : Fin 6 → G,
      evalBinMask 6 (binRelabel order x) w0 = evalBinMask 6 x (w0 ∘ e.symm) := by
    intro x hx hsup w0
    simp only [evalBinMask, evalBinVec, Function.comp_apply]
    refine Fintype.sum_equiv e _ _ (fun i => ?_)
    rw [binVec_binRelabel_of_order order hnd hord_lt e he x hx hsup i]; simp
  have hpv_sup : ∀ k, pv.testBit k = true → k ∈ order := fun k hk =>
    hbits_in_order k (by rw [Nat.testBit_or, hk, Bool.or_true])
  have hpw_sup : ∀ x ∈ pw, ∀ k, x.testBit k = true → k ∈ order := fun x hx k hk =>
    hbits_in_order k (by rw [Nat.testBit_or, binSupport_testBit_of_mem pw x hx k hk, Bool.true_or])
  -- Offset invariance under e:
  have hH_rel : ∀ (l : List ℕ), (∀ x ∈ l, x < 64 ∧ ∀ k, x.testBit k = true → k ∈ order) →
      ctx.semH (l.map (binRelabel order)) = ctx.semH l := by
    intro l hl
    let L : (Fin 6 → ZMod 2) ≃ₗ[ZMod 2] (Fin 6 → ZMod 2) := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e
    have hL_vec : ∀ x ∈ l, L (binVec 6 x) = binVec 6 (binRelabel order x) := fun x hx =>
      funext fun i => (binVec_binRelabel_of_order order hnd hord_lt e he x (hl x hx).1 (hl x hx).2 i).symm
    have hmap_sp : (binRowSpace 6 l).map L.toLinearMap = binRowSpace 6 (l.map (binRelabel order)) := by
      unfold binRowSpace; rw [Submodule.map_span]; congr 1; ext u
      simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
      exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ => ⟨binRelabel order x, ⟨x, hx, rfl⟩, h ▸ hL_vec x hx⟩,
             fun ⟨_, ⟨x, hx, rfl⟩, h⟩ => ⟨binVec 6 x, ⟨x, hx, rfl⟩, h ▸ hL_vec x hx⟩⟩
    obtain ⟨hr1, hsp1⟩ := binRref_spec 6 (l.map (binRelabel order)) (fun y hy => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy; exact hrel_lt_any x)
    obtain ⟨hr2, hsp2⟩ := binRref_spec 6 l (fun x hx => (hl x hx).1)
    have hlen : (binRref (l.map (binRelabel order))).length = (binRref l).length := by
      rw [← isBinRref_finrank 6 _ hr1, ← isBinRref_finrank 6 _ hr2, hsp1, hsp2, ← hmap_sp, L.finrank_map_eq]
    unfold semH; dsimp only
    have hlenR : ((binRref (l.map (binRelabel order))).length : ℝ) = ((binRref l).length : ℝ) := by
      exact_mod_cast hlen
    rw [hlenR]; congr 1
    refine Finset.sum_congr rfl (fun c _ => ?_); congr 1
    rw [shannonH_evalBinSpace_eq_of_rowSpace_eq ctx.ht _ _ _ hsp1,
        shannonH_evalBinSpace_eq_of_rowSpace_eq ctx.ht _ _ _ hsp2]
    have hpi : (FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun w0 : Fin 6 → G => w0 ∘ e.symm) =
        FinLaw.pi (fun _ : Fin 6 => ctx.P c) := by
      let ePi : (Fin 6 → G) ≃ (Fin 6 → G) := Equiv.piCongrLeft' (fun _ => G) e
      have hfn : (fun w0 : Fin 6 → G => w0 ∘ e.symm) = ePi := funext fun _ => funext fun _ => rfl
      rw [hfn]; ext w0; rw [FinLaw.map_p_of_equiv, FinLaw.pi_p, FinLaw.pi_p]
      exact Fintype.prod_equiv e _ _ (fun i => by simp [ePi])
    conv_rhs => rw [← hpi]
    rw [FinLaw.map_comp]
    exact shannonH_map_eq_of_bij _ _ _
      (fun u j => u (j.cast (List.length_map _).symm)) (fun v0 j => v0 (j.cast (List.length_map _)))
      (fun w0 => funext fun j => by
        simp only [evalBinSpace, Function.comp_apply, List.get_eq_getElem, List.getElem_map, Fin.val_cast]
        exact hperm_eval _ (hl _ (List.getElem_mem _)).1 (hl _ (List.getElem_mem _)).2 w0)
      (fun w0 => funext fun j => by
        simp only [evalBinSpace, Function.comp_apply, List.get_eq_getElem, List.getElem_map, Fin.val_cast]
        exact (hperm_eval _ (hl _ (List.getElem_mem _)).1 (hl _ (List.getElem_mem _)).2 w0).symm)
  have hoff_eq : ctx.semH (pw.map (binRelabel order) ++ [binRelabel order pv]) - ctx.semH (pw.map (binRelabel order)) =
      ctx.semH (pw ++ [pv]) - ctx.semH pw := by
    have hmap_app : pw.map (binRelabel order) ++ [binRelabel order pv] = (pw ++ [pv]).map (binRelabel order) := by simp
    rw [hmap_app,
        hH_rel (pw ++ [pv]) (fun x hx => by
          rcases List.mem_append.mp hx with h | h
          · exact ⟨hpw x h, hpw_sup x h⟩
          · simp at h; subst h; exact ⟨hpv, hpv_sup⟩),
        hH_rel pw (fun x hx => ⟨hpw x hx, hpw_sup x hx⟩)]
  -- Penalty invariance under e:
  have hF_rel : ∀ c : G,
      ctx.F.condVal ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun w0 => (evalBinMask 6 (binRelabel order pv) w0, evalBinSpace 6 (binRref (pw.map (binRelabel order))) w0))) =
      ctx.F.condVal ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun w0 => (evalBinMask 6 pv w0, evalBinSpace 6 (binRref pw) w0))) := by
    intro c
    rw [ctx.condVal_evalBinSpace_eq_of_rowSpace_eq (ctx.P c) _ _ (pw.map (binRelabel order)) hspz,
        ctx.condVal_evalBinSpace_eq_of_rowSpace_eq (ctx.P c) _ _ pw (binRref_spec 6 pw hpw).2]
    have hpi : (FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun w0 : Fin 6 → G => w0 ∘ e.symm) =
        FinLaw.pi (fun _ : Fin 6 => ctx.P c) := by
      let ePi : (Fin 6 → G) ≃ (Fin 6 → G) := Equiv.piCongrLeft' (fun _ => G) e
      have hfn : (fun w0 : Fin 6 → G => w0 ∘ e.symm) = ePi := funext fun _ => funext fun _ => rfl
      rw [hfn]; ext w0; rw [FinLaw.map_p_of_equiv, FinLaw.pi_p, FinLaw.pi_p]
      exact Fintype.prod_equiv e _ _ (fun i => by simp [ePi])
    let eqMap : (Fin pw.length → G) ≃ (Fin (pw.map (binRelabel order)).length → G) :=
      Equiv.piCongrLeft' (fun _ => G) (finCongr (List.length_map _).symm)
    have h1 := condGapSign_const_true ctx.F ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun w0 => (evalBinMask 6 (binRelabel order pv) w0, evalBinSpace 6 (pw.map (binRelabel order)) w0)))
    have h2 := condGapSign_const_true ctx.F ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun w0 => (evalBinMask 6 pv w0, evalBinSpace 6 pw w0)))
    have hmap : (FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun w0 => (evalBinMask 6 (binRelabel order pv) w0, evalBinSpace 6 (pw.map (binRelabel order)) w0)) =
        ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun w0 => (evalBinMask 6 pv w0, evalBinSpace 6 pw w0))).map (fun xu => (xu.1, eqMap xu.2)) := by
      conv_rhs => rw [← hpi, FinLaw.map_comp]
      rw [FinLaw.map_comp]; congr 1; funext w0
      refine Prod.ext (hperm_eval pv hpv hpv_sup w0) (funext fun j => ?_)
      simp only [eqMap, Equiv.piCongrLeft'_apply, evalBinSpace, Function.comp_apply, List.get_eq_getElem, List.getElem_map]
      exact hperm_eval _ (hpw _ (List.getElem_mem _)) (hpw_sup _ (List.getElem_mem _)) w0
    have h3 : condGapSign ctx.F (fun _ => true) ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun w0 => (evalBinMask 6 (binRelabel order pv) w0, evalBinSpace 6 (pw.map (binRelabel order)) w0))) =
        condGapSign ctx.F (fun _ => true) ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun w0 => (evalBinMask 6 pv w0, evalBinSpace 6 pw w0))) := by
      rw [hmap, condGapSign_map_snd_equiv]; rfl
    linarith
  unfold semR; dsimp only; rw [hoff_eq]; congr 1
  exact Finset.sum_congr rfl (fun c _ => by rw [hF_rel c])

/-! ### The 10 Binary Row Inequalities (`sub`, `usub`, `uminfo`, `cond`, `revcond`, `conv`, `revconv`, `mix`, `cyc`, `ucyc`) -/

/-- General binary submodularity on any `FinLaw (Fin n → G)` for `k ⊆ w, z` with
    `dim w + dim z = dim k + dim (w ++ z)`. -/
lemma shannonH_bin_submod {n : ℕ} (ht : IsTorsion 2 G) (Ω : FinLaw (Fin n → G))
    (w z k : List ℕ) (hw : ∀ x ∈ w, x < 2 ^ n) (hz : ∀ x ∈ z, x < 2 ^ n) (hk : ∀ x ∈ k, x < 2 ^ n)
    (hkw : binSubset (binRref k) (binRref w) = true)
    (hkz : binSubset (binRref k) (binRref z) = true)
    (_hdim : (binRref w).length + (binRref z).length =
      (binRref k).length + (binRref (binRref w ++ binRref z)).length) :
    shannonH (Ω.map (evalBinSpace n (binRref k))) +
    shannonH (Ω.map (evalBinSpace n (binRref (binRref w ++ binRref z)))) ≤
      shannonH (Ω.map (evalBinSpace n (binRref w))) +
      shannonH (Ω.map (evalBinSpace n (binRref z))) := by
  set rw0 := binRref w; set rz0 := binRref z; set rk0 := binRref k
  obtain ⟨hrw, hspw⟩ := binRref_spec n w hw
  obtain ⟨hrz, hspz⟩ := binRref_spec n z hz
  obtain ⟨hrk, hspk⟩ := binRref_spec n k hk
  have hrwz_lt : ∀ x ∈ rw0 ++ rz0, x < 2 ^ n := fun x hx => by
    rcases List.mem_append.mp hx with h | h; exact (hrw.1 x h).2; exact (hrz.1 x h).2
  obtain ⟨hrwz, hspwz⟩ := binRref_spec n (rw0 ++ rz0) hrwz_lt
  -- binRowSpace rk0 ≤ binRowSpace rw0 and binRowSpace rz0
  have hle_w : binRowSpace n rk0 ≤ binRowSpace n rw0 := by
    refine binRowSpace_mono (fun x hx => ?_)
    have hrem0 : binRem x rw0 = 0 := by
      simp only [binSubset, List.all_eq_true, binInSpan, beq_iff_eq] at hkw; exact hkw x hx
    exact (binRem_eq_zero_iff n rw0 hrw x (hrk.1 x hx).2).mp hrem0
  have hle_z : binRowSpace n rk0 ≤ binRowSpace n rz0 := by
    refine binRowSpace_mono (fun x hx => ?_)
    have hrem0 : binRem x rz0 = 0 := by
      simp only [binSubset, List.all_eq_true, binInSpan, beq_iff_eq] at hkz; exact hkz x hx
    exact (binRem_eq_zero_iff n rz0 hrz x (hrk.1 x hx).2).mp hrem0
  -- Extract deterministic projections fw : w → k and fz : z → k!
  have hfw : ∀ j : Fin rk0.length, ∃ f : (Fin rw0.length → G) → G,
      ∀ x, evalBinMask n (rk0.get j) x = f (evalBinSpace n rw0 x) :=
    fun j => exists_fn_of_mem_binRowSpace ht rw0 _ (hle_w (binRowSpace_subset_of_mem (List.get_mem rk0 j)))
  have hfz : ∀ j : Fin rk0.length, ∃ f : (Fin rz0.length → G) → G,
      ∀ x, evalBinMask n (rk0.get j) x = f (evalBinSpace n rz0 x) :=
    fun j => exists_fn_of_mem_binRowSpace ht rz0 _ (hle_z (binRowSpace_subset_of_mem (List.get_mem rk0 j)))
  choose fw hfw using hfw
  choose fz hfz using hfz
  have hsub := common_function_submod Ω (evalBinSpace n rw0) (evalBinSpace n rz0) (evalBinSpace n rk0)
    (fun u j => fw j u) (fun v j => fz j v)
    (fun x => funext fun j => (hfw j x).symm)
    (fun x => funext fun j => (hfz j x).symm)
  -- Show shannonH (Ω.map (fun x => (evalBinSpace n rw0 x, evalBinSpace n rz0 x))) = shannonH (Ω.map (evalBinSpace n (binRref (rw0 ++ rz0))))
  have hjoint : shannonH (Ω.map (fun x => (evalBinSpace n rw0 x, evalBinSpace n rz0 x))) =
      shannonH (Ω.map (evalBinSpace n (binRref (rw0 ++ rz0)))) := by
    rw [shannonH_evalBinSpace_eq_of_rowSpace_eq ht Ω (binRref (rw0 ++ rz0)) (rw0 ++ rz0) hspwz]
    let fwd : (Fin rw0.length → G) × (Fin rz0.length → G) → Fin (rw0 ++ rz0).length → G := fun uv j =>
      if h : j.1 < rw0.length then uv.1 ⟨j.1, h⟩ else uv.2 ⟨j.1 - rw0.length, by have := j.2; simp at this; omega⟩
    let bwd : (Fin (rw0 ++ rz0).length → G) → (Fin rw0.length → G) × (Fin rz0.length → G) := fun u =>
      (fun j => u ⟨j.1, by simp; omega⟩, fun j => u ⟨rw0.length + j.1, by simp⟩)
    refine shannonH_map_eq_of_bij Ω _ _ fwd bwd (fun x => ?_) (fun x => ?_)
    · funext j; dsimp only [fwd, evalBinSpace]; split_ifs with hlt
      · simp [List.getElem_append_left hlt]
      · simp [List.getElem_append_right (by omega : rw0.length ≤ j.1)]
    · refine Prod.ext (funext fun j => by simp [bwd, evalBinSpace, List.getElem_append_left j.2])
        (funext fun j => by simp [bwd, evalBinSpace, List.getElem_append_right (Nat.le_add_right rw0.length j.1)])
  rw [hjoint] at hsub
  linarith

/-- `.sub` inequality: `semH w + semH z - semH k - semH (w ++ z) ≥ 0`. -/
lemma bin_sub_ineq (w0 z0 k0 : List ℕ) (hw : ∀ x ∈ w0, x < 64) (hz : ∀ x ∈ z0, x < 64)
    (hk : ∀ x ∈ k0, x < 64)
    (hkw : binSubset (binRref k0) (binRref w0) = true)
    (hkz : binSubset (binRref k0) (binRref z0) = true)
    (hdim : (binRref w0).length + (binRref z0).length =
      (binRref k0).length + (binRref (binRref w0 ++ binRref z0)).length) :
    0 ≤ ctx.semH (binRref w0) + ctx.semH (binRref z0) -
        ctx.semH (binRref k0) - ctx.semH (binRref (binRref w0 ++ binRref z0)) := by
  have hrw_lt : ∀ x ∈ binRref w0, x < 64 := fun x hx => ((binRref_spec 6 w0 hw).1.1 x hx).2
  have hrz_lt : ∀ x ∈ binRref z0, x < 64 := fun x hx => ((binRref_spec 6 z0 hz).1.1 x hx).2
  have hrk_lt : ∀ x ∈ binRref k0, x < 64 := fun x hx => ((binRref_spec 6 k0 hk).1.1 x hx).2
  have hrwz_lt : ∀ x ∈ binRref w0 ++ binRref z0, x < 64 := fun x hx => by
    rcases List.mem_append.mp hx with h | h; exact hrw_lt x h; exact hrz_lt x h
  have hrr_eq : ∀ (l : List ℕ), (∀ x ∈ l, x < 64) → ctx.semH (binRref l) = ctx.semH l := fun l hl =>
    ctx.semH_eq_of_rowSpace_eq (binRref l) l (fun x hx => ((binRref_spec 6 l hl).1.1 x hx).2) hl
      (binRref_spec 6 l hl).2
  rw [hrr_eq w0 hw, hrr_eq z0 hz, hrr_eq k0 hk, hrr_eq (binRref w0 ++ binRref z0) hrwz_lt]
  unfold semH; dsimp only
  have hsum : ∑ c : G, ctx.C.p c *
        (shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 (binRref k0))) +
         shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 (binRref (binRref w0 ++ binRref z0))))) ≤
      ∑ c : G, ctx.C.p c *
        (shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 (binRref w0))) +
         shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 (binRref z0)))) :=
    Finset.sum_le_sum (fun c _ => mul_le_mul_of_nonneg_left
      (shannonH_bin_submod ctx.ht (FinLaw.pi (fun _ : Fin 6 => ctx.P c)) w0 z0 k0 hw hz hk hkw hkz hdim)
      (ctx.C.nonneg c))
  simp_rw [mul_add, Finset.sum_add_distrib] at hsum
  have hdimR : ((binRref w0).length : ℝ) + ((binRref z0).length : ℝ) =
      ((binRref k0).length : ℝ) + ((binRref (binRref w0 ++ binRref z0)).length : ℝ) := by exact_mod_cast hdim
  have hmul : (((binRref w0).length : ℝ) + ((binRref z0).length : ℝ)) * ctx.h0 =
      (((binRref k0).length : ℝ) + ((binRref (binRref w0 ++ binRref z0)).length : ℝ)) * ctx.h0 :=
    congrArg (· * ctx.h0) hdimR
  linarith

/-- `.usub` inequality: `semU w + semU z - semU k - semU (w ++ z) ≥ 0`. -/
lemma bin_usub_ineq (w0 z0 k0 : List ℕ) (hw : ∀ x ∈ w0, x < 128) (hz : ∀ x ∈ z0, x < 128)
    (hk : ∀ x ∈ k0, x < 128)
    (hkw : binSubset (binRref k0) (binRref w0) = true)
    (hkz : binSubset (binRref k0) (binRref z0) = true)
    (hdim : (binRref w0).length + (binRref z0).length =
      (binRref k0).length + (binRref (binRref w0 ++ binRref z0)).length) :
    0 ≤ ctx.semU (binRref w0) + ctx.semU (binRref z0) -
        ctx.semU (binRref k0) - ctx.semU (binRref (binRref w0 ++ binRref z0)) := by
  have hrw_lt : ∀ x ∈ binRref w0, x < 128 := fun x hx => ((binRref_spec 7 w0 hw).1.1 x hx).2
  have hrz_lt : ∀ x ∈ binRref z0, x < 128 := fun x hx => ((binRref_spec 7 z0 hz).1.1 x hx).2
  have hrk_lt : ∀ x ∈ binRref k0, x < 128 := fun x hx => ((binRref_spec 7 k0 hk).1.1 x hx).2
  have hrwz_lt : ∀ x ∈ binRref w0 ++ binRref z0, x < 128 := fun x hx => by
    rcases List.mem_append.mp hx with h | h; exact hrw_lt x h; exact hrz_lt x h
  have hrr_eq : ∀ (l : List ℕ), (∀ x ∈ l, x < 128) → ctx.semU (binRref l) = ctx.semU l := fun l hl =>
    ctx.semU_eq_of_rowSpace_eq (binRref l) l (fun x hx => ((binRref_spec 7 l hl).1.1 x hx).2) hl
      (binRref_spec 7 l hl).2
  rw [hrr_eq w0 hw, hrr_eq z0 hz, hrr_eq k0 hk, hrr_eq (binRref w0 ++ binRref z0) hrwz_lt]
  unfold semU; dsimp only
  have hsub := shannonH_bin_submod ctx.ht ctx.jointCZ w0 z0 k0 hw hz hk hkw hkz hdim
  have hdimR : ((binRref w0).length : ℝ) + ((binRref z0).length : ℝ) =
      ((binRref k0).length : ℝ) + ((binRref (binRref w0 ++ binRref z0)).length : ℝ) := by exact_mod_cast hdim
  have hmul : (((binRref w0).length : ℝ) + ((binRref z0).length : ℝ)) * ctx.h0 =
      (((binRref k0).length : ℝ) + ((binRref (binRref w0 ++ binRref z0)).length : ℝ)) * ctx.h0 :=
    congrArg (· * ctx.h0) hdimR
  linarith

omit [AddCommGroup G] in
private lemma shannonH_le_sum_marginals {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : FinLaw (ι → G)) :
    shannonH L ≤ ∑ i : ι, shannonH (L.map (fun u => u i)) := by
  have hgen : ∀ (s : Finset ι),
      shannonH (L.map (fun u (i : {i // i ∈ s}) => u i.1)) ≤ ∑ i ∈ s, shannonH (L.map (fun u => u i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      let : Subsingleton ({i // i ∈ (∅ : Finset ι)} → G) :=
        ⟨fun _ _ => funext fun ⟨_, h⟩ => (Finset.notMem_empty _ h).elim⟩
      rw [shannonH_eq_zero_of_subsingleton]
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      have hbij : shannonH (L.map (fun u (i : {i // i ∈ insert a t}) => u i.1)) =
          shannonH (L.map (fun u => (u a, fun (i : {i // i ∈ t}) => u i.1))) := by
        let fwd : ({i // i ∈ insert a t} → G) → G × ({i // i ∈ t} → G) := fun f =>
          (f ⟨a, Finset.mem_insert_self a t⟩, fun i => f ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        let bwd : G × ({i // i ∈ t} → G) → ({i // i ∈ insert a t} → G) := fun p i =>
          if h : i.1 = a then p.1 else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
        refine shannonH_map_eq_of_bij L _ _ fwd bwd (fun _ => rfl) (fun u => funext fun ⟨i, hi⟩ => ?_)
        dsimp only [bwd]; split_ifs with h
        · subst h; rfl
        · rfl
      rw [hbij]
      have hle := shannonH_le_add_marginals (L.map (fun u => (u a, fun (i : {i // i ∈ t}) => u i.1)))
      have hfst : (L.map (fun u => (u a, fun (i : {i // i ∈ t}) => u i.1))).fst = L.map (fun u => u a) := by
        unfold FinLaw.fst; rw [FinLaw.map_comp]; rfl
      have hsnd : (L.map (fun u => (u a, fun (i : {i // i ∈ t}) => u i.1))).snd =
          L.map (fun u (i : {i // i ∈ t}) => u i.1) := by
        unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
      rw [hfst, hsnd] at hle
      linarith
  have huniv : shannonH L = shannonH (L.map (fun u (i : {i // i ∈ (Finset.univ : Finset ι)}) => u i.1)) := by
    have h1 := shannonH_map_eq_of_bij L id (fun u (i : {i // i ∈ (Finset.univ : Finset ι)}) => u i.1)
      (fun u i => u i.1) (fun f i => f ⟨i, Finset.mem_univ i⟩) (fun _ => rfl) (fun _ => rfl)
    simpa [FinLaw.map_id] using h1
  rw [huniv]
  exact hgen Finset.univ

/-- `.uminfo` inequality (`inner = true`, `1 ∉ binRref w`):
    `(popcount (binSupport p) / 2) * svarVal + semH p - semU w ≥ 0`. -/
lemma bin_uminfo_ineq (hinner : inner = true) (w0 : List ℕ) (hw : ∀ x ∈ w0, x < 128)
    (h1 : (binRref w0).contains 1 = false)
    (hlen : (binRref w0).length = (binRref ((binRref w0).map (· >>> 1))).length) :
    let p := binRref ((binRref w0).map (· >>> 1))
    0 ≤ ((binPopcount (binSupport p) : ℝ) / 2) * ctx.svarVal + ctx.semH p - ctx.semU w0 := by
  classical
  intro p
  obtain ⟨hrw, _⟩ := binRref_spec 7 w0 hw
  have hp_in_lt : ∀ x ∈ (binRref w0).map (· >>> 1), x < 64 := by
    intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hlt := (hrw.1 x hx).2; rw [Nat.shiftRight_eq_div_pow, pow_one]; omega
  obtain ⟨hrp, hspp⟩ := binRref_spec 6 ((binRref w0).map (· >>> 1)) hp_in_lt
  have hp_lt : ∀ x ∈ p, x < 64 := fun x hx => (hrp.1 x hx).2
  have hsup_lt : binSupport p < 64 := binSupport_lt_two_pow 6 p hp_lt
  rw [ctx.semU_of_not_mem_one hinner w0 hw h1 hlen]
  have hsemH_p : ctx.semH p = ctx.semH ((binRref w0).map (· >>> 1)) :=
    ctx.semH_eq_of_rowSpace_eq p _ hp_lt hp_in_lt hspp
  rw [hsemH_p]
  unfold semU6 semH svarVal; dsimp only
  -- Show H(p·Z) - E_c[H(p·Z | C = c)] ≤ |supp p| * (H(A) - h_0)!
  let S : Finset (Fin 6) := Finset.univ.filter (fun i : Fin 6 => (binSupport p).testBit i.1)
  have hcard_S : (S.card : ℝ) = (binPopcount (binSupport p) : ℝ) := by
    congr 1
    rw [binPopcount_eq_card_bits _ (by omega)]
    refine Finset.card_bij (fun (i : Fin 6) _ => i.1)
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (Finset.mem_filter.mp hi).2⟩)
      (fun a _ b _ h => Fin.ext h)
      (fun k hk => ?_)
    have hk_tb := (Finset.mem_filter.mp hk).2
    have hk6 : k < 6 := by
      by_contra hge; push Not at hge
      have := testBit_eq_false_of_lt64 hsup_lt hge
      simp [hk_tb] at this
    exact ⟨⟨k, hk6⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_tb⟩, rfl⟩
  -- Let Z_S(x) := fun i : {i // i ∈ S} => x i.1.succ. Then p·Z is a deterministic function of Z_S!
  let projS : (Fin 7 → G) → ({i : Fin 6 // i ∈ S} → G) := fun x i => x i.1.succ
  let fnP : ({i : Fin 6 // i ∈ S} → G) → (Fin p.length → G) := fun u j =>
    ∑ i : {i : Fin 6 // i ∈ S}, if (p.get j).testBit i.1.1 then u i else 0
  have hfnP_eq : ∀ x : Fin 7 → G, evalBinSpace 6 p (fun j => x j.succ) = fnP (projS x) := by
    intro x; funext j
    simp only [evalBinSpace, evalBinMask, evalBinVec, fnP, projS]
    have hstep : ∀ i : Fin 6, (if binVec 6 (p.get j) i = 1 then x i.succ else 0) =
        if i ∈ S then (if (p.get j).testBit i.1 then x i.succ else 0) else 0 := by
      intro i
      simp only [binVec, List.get_eq_getElem]
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]
        by_cases hb : p[j.1].testBit i.1 = true <;> simp [hb]
      · simp only [hi, ↓reduceIte]
        have hf : p[j.1].testBit i.1 = false := by
          by_contra ht; have htrue : p[j.1].testBit i.1 = true := by cases h : p[j.1].testBit i.1 <;> simp_all
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, binSupport_testBit_of_mem p p[j.1] (List.getElem_mem _) i.1 htrue⟩)
        simp [hf]
    trans (∑ i ∈ Finset.univ.filter (fun i : Fin 6 => i ∈ S), if (p.get j).testBit i.1 then x i.succ else 0)
    · rw [Finset.sum_filter]; exact Finset.sum_congr rfl (fun i _ => hstep i)
    · exact Finset.sum_subtype (Finset.univ.filter (fun i : Fin 6 => i ∈ S))
        (p := fun i : Fin 6 => i ∈ S) (fun i => by simp)
        (fun i : Fin 6 => if (p.get j).testBit i.1 then x i.succ else 0)
  -- Data processing: I(fnP(Z_S) : C) ≤ I(Z_S : C) = H(Z_S) - H(Z_S | C)!
  have hI_le : mutInfo (ctx.jointCZ.map (fun x => (evalBinSpace 6 p (fun j => x j.succ), x 0))) ≤
      mutInfo (ctx.jointCZ.map (fun x => (projS x, x 0))) := by
    have h1 := mutInfo_map_fst_le (ctx.jointCZ.map (fun x => (projS x, x 0))) fnP
    have hmap : (ctx.jointCZ.map (fun x => (projS x, x 0))).map (fun p0 => (fnP p0.1, p0.2)) =
        ctx.jointCZ.map (fun x => (evalBinSpace 6 p (fun j => x j.succ), x 0)) := by
      rw [FinLaw.map_comp]; congr 1; funext x; exact Prod.ext (hfnP_eq x).symm rfl
    rwa [hmap] at h1
  -- Compute mutInfo (p·Z, C) = H(p·Z) - E_c[H(p·Z | C = c)]!
  have hI_lhs : mutInfo (ctx.jointCZ.map (fun x => (evalBinSpace 6 p (fun j => x j.succ), x 0))) =
      shannonH (ctx.jointZ.map (evalBinSpace 6 p)) -
      ∑ c : G, ctx.C.p c * shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 p)) := by
    let J := ctx.jointCZ.map (fun x => (evalBinSpace 6 p (fun j => x j.succ), x 0))
    have hfst : J.fst = ctx.jointZ.map (evalBinSpace 6 p) := by
      unfold J jointZ FinLaw.fst; rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
    have hsnd : J.snd = ctx.C := by
      ext c; unfold J FinLaw.snd; rw [FinLaw.map_comp, FinLaw.map_p]
      have hfilt : Finset.univ.filter (fun x : Fin 7 → G => x 0 = c) =
          Finset.univ.image (fun z : Fin 6 → G => Fin.cons c z) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun h0 => ⟨fun j => x j.succ, funext fun i => Fin.cases h0.symm (fun _ => rfl) i⟩,
               fun ⟨z, hz⟩ => by rw [← hz]; rfl⟩
      change ∑ a ∈ Finset.univ.filter (fun x : Fin 7 → G => x 0 = c), ctx.jointCZ.p a = ctx.C.p c
      rw [hfilt, Finset.sum_image (fun z₁ _ z₂ _ h => funext fun j => by have := congrFun h j.succ; simpa using this)]
      have hpi1 : ∑ z : Fin 6 → G, ∏ j : Fin 6, (ctx.P c).p (z j) = 1 := by
        simpa [FinLaw.pi_p] using (FinLaw.pi (fun _ : Fin 6 => ctx.P c)).sum_eq_one
      change ∑ z : Fin 6 → G, ctx.C.p c * ∏ j : Fin 6, (ctx.P c).p (z j) = ctx.C.p c
      rw [← Finset.mul_sum, hpi1, mul_one]
    have hcond : ∀ c : G, 0 < ctx.C.p c →
        J.condSnd c = (FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 p) := by
      intro c hc; have hpos : 0 < J.snd.p c := by rwa [hsnd]
      ext u; rw [J.condSnd_p_of_pos hpos, hsnd]; unfold J; rw [FinLaw.map_p, FinLaw.map_p]
      have hfilt : Finset.univ.filter (fun x : Fin 7 → G => (evalBinSpace 6 p (fun j => x j.succ), x 0) = (u, c)) =
          (Finset.univ.filter (fun z : Fin 6 → G => evalBinSpace 6 p z = u)).image (fun z => Fin.cons c z) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_image]
        exact ⟨fun ⟨hu, h0⟩ => ⟨fun j => x j.succ, hu, funext fun i => Fin.cases h0.symm (fun _ => rfl) i⟩,
               fun ⟨z, hu, hx⟩ => by rw [← hx]; exact ⟨hu, rfl⟩⟩
      rw [hfilt, Finset.sum_image (fun z₁ _ z₂ _ h => funext fun j => by have := congrFun h j.succ; simpa using this)]
      change (∑ z ∈ Finset.univ.filter (fun z : Fin 6 → G => evalBinSpace 6 p z = u),
          ctx.C.p c * ∏ j : Fin 6, (ctx.P c).p (z j)) / ctx.C.p c = _
      rw [← Finset.mul_sum, mul_div_cancel_left₀ _ (ne_of_gt hc)]; rfl
    have hmi : mutInfo J = shannonH J.fst - condH J := by unfold mutInfo; rw [condH_eq_sub]; ring
    rw [hmi, hfst]; congr 1
    unfold condH; rw [hsnd]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rcases eq_or_lt_of_le (ctx.C.nonneg c) with h0 | hpos
    · simp [← h0]
    · rw [hcond c hpos]
  -- Bound mutInfo (Z_S, C) = H(Z_S) - H(Z_S | C) ≤ S.card * (H(A) - h_0)!
  have hI_rhs : mutInfo (ctx.jointCZ.map (fun x => (projS x, x 0))) ≤
      (S.card : ℝ) * (shannonH ctx.margA - ctx.h0) := by
    let JS := ctx.jointCZ.map (fun x => (projS x, x 0))
    have hJsnd : JS.snd = ctx.C := by
      ext c; unfold JS FinLaw.snd; rw [FinLaw.map_comp, FinLaw.map_p]
      have hfilt : Finset.univ.filter (fun x : Fin 7 → G => x 0 = c) =
          Finset.univ.image (fun z : Fin 6 → G => Fin.cons c z) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun h0 => ⟨fun j => x j.succ, funext fun i => Fin.cases h0.symm (fun _ => rfl) i⟩,
               fun ⟨z, hz⟩ => by rw [← hz]; rfl⟩
      change ∑ a ∈ Finset.univ.filter (fun x : Fin 7 → G => x 0 = c), ctx.jointCZ.p a = ctx.C.p c
      rw [hfilt, Finset.sum_image (fun z₁ _ z₂ _ h => funext fun j => by have := congrFun h j.succ; simpa using this)]
      have hpi1 : ∑ z : Fin 6 → G, ∏ j : Fin 6, (ctx.P c).p (z j) = 1 := by
        simpa [FinLaw.pi_p] using (FinLaw.pi (fun _ : Fin 6 => ctx.P c)).sum_eq_one
      change ∑ z : Fin 6 → G, ctx.C.p c * ∏ j : Fin 6, (ctx.P c).p (z j) = ctx.C.p c
      rw [← Finset.mul_sum, hpi1, mul_one]
    have hJcond : ∀ c : G, 0 < ctx.C.p c → JS.condSnd c = FinLaw.pi (fun _ : {i : Fin 6 // i ∈ S} => ctx.P c) := by
      intro c hc; have hpos : 0 < JS.snd.p c := by rwa [hJsnd]
      ext u; rw [JS.condSnd_p_of_pos hpos, hJsnd, FinLaw.pi_p]
      unfold JS; rw [FinLaw.map_p]
      let eSplit : (Fin 6 → G) ≃ ({i : Fin 6 // i ∈ S} → G) × ({i : Fin 6 // i ∉ S} → G) :=
        { toFun := fun z => (fun i => z i.1, fun i => z i.1)
          invFun := fun fg i => if h : i ∈ S then fg.1 ⟨i, h⟩ else fg.2 ⟨i, h⟩
          left_inv := fun z => funext fun i => by dsimp only; split_ifs <;> rfl
          right_inv := fun ⟨f, g⟩ => Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi]) (funext fun ⟨i, hi⟩ => by simp [hi]) }
      have hfilt : Finset.univ.filter (fun x : Fin 7 → G => (projS x, x 0) = (u, c)) =
          Finset.univ.image (fun g : {i : Fin 6 // i ∉ S} → G => Fin.cons c (eSplit.symm (u, g))) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_image]
        constructor
        · rintro ⟨hu, h0⟩
          refine ⟨fun i => x i.1.succ, funext fun k => Fin.cases h0.symm (fun j => ?_) k⟩
          simp only [Fin.cons_succ, eSplit, Equiv.coe_fn_symm_mk]
          split_ifs with hj
          · exact (congrFun hu ⟨j, hj⟩).symm
          · rfl
        · rintro ⟨g, rfl⟩
          exact ⟨funext fun ⟨i, hi⟩ => by simp [projS, eSplit, hi], rfl⟩
      rw [hfilt, Finset.sum_image (fun g₁ _ g₂ _ h => funext fun ⟨i, hi⟩ => by
        have := congrFun h i.succ; simpa [eSplit, hi] using this)]
      have hterm : ∀ g : {i : Fin 6 // i ∉ S} → G,
          ctx.jointCZ.p (Fin.cons c (eSplit.symm (u, g))) =
          (ctx.C.p c * ∏ i : {i : Fin 6 // i ∈ S}, (ctx.P c).p (u i)) *
          (∏ i : {i : Fin 6 // i ∉ S}, (ctx.P c).p (g i)) := by
        intro g
        change ctx.C.p c * ∏ j : Fin 6, (ctx.P c).p (eSplit.symm (u, g) j) = _
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin 6 => j ∈ S), mul_assoc]
        congr 1; congr 1
        · rw [Finset.prod_subtype (Finset.univ.filter (fun j : Fin 6 => j ∈ S)) (p := fun j => j ∈ S) (fun _ => by simp)]
          exact Finset.prod_congr rfl (fun ⟨j, hj⟩ _ => by simp [eSplit, hj])
        · rw [Finset.prod_subtype (Finset.univ.filter (fun j : Fin 6 => j ∉ S)) (p := fun j => j ∉ S) (fun _ => by simp)]
          exact Finset.prod_congr rfl (fun ⟨j, hj⟩ _ => by simp [eSplit, hj])
      simp_rw [hterm, ← Finset.mul_sum]
      have hpi2 : ∑ g : {i : Fin 6 // i ∉ S} → G, ∏ i : {i : Fin 6 // i ∉ S}, (ctx.P c).p (g i) = 1 := by
        simpa [FinLaw.pi_p] using (FinLaw.pi (fun _ : {i : Fin 6 // i ∉ S} => ctx.P c)).sum_eq_one
      rw [hpi2, mul_one, mul_div_cancel_left₀ _ (ne_of_gt hc)]
    have hcond_H : condH JS = (S.card : ℝ) * ctx.h0 := by
      unfold condH; rw [hJsnd]
      have hterm : ∀ c : G, ctx.C.p c * shannonH (JS.condSnd c) = (S.card : ℝ) * (ctx.C.p c * shannonH (ctx.P c)) := by
        intro c
        rcases eq_or_lt_of_le (ctx.C.nonneg c) with h0 | hpos
        · simp [← h0]
        · rw [hJcond c hpos, shannonH_pi]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
      simp_rw [hterm, ← Finset.mul_sum]; rfl
    have hfst_le : shannonH JS.fst ≤ (S.card : ℝ) * shannonH ctx.margA := by
      have hsub := shannonH_le_sum_marginals JS.fst
      have hmarg : ∀ i : {i : Fin 6 // i ∈ S}, shannonH (JS.fst.map (fun u => u i)) = shannonH ctx.margA := by
        intro ⟨i, hi⟩
        have heq : JS.fst.map (fun u => u ⟨i, hi⟩) = ctx.margA := by
          have h1 : JS.fst.map (fun u => u ⟨i, hi⟩) = ctx.jointZ.map (fun z => z i) := by
            unfold JS jointZ FinLaw.fst; rw [FinLaw.map_comp, FinLaw.map_comp, FinLaw.map_comp]; rfl
          rw [h1]
          let eSw : Fin 6 ≃ Fin 6 := Equiv.swap i 0
          let e7 : (Fin 7 → G) ≃ (Fin 7 → G) :=
            { toFun := fun x => Fin.cons (x 0) (fun j => x (eSw j).succ)
              invFun := fun x => Fin.cons (x 0) (fun j => x (eSw j).succ)
              left_inv := fun x => funext fun k => Fin.cases rfl (fun j => by simp [eSw]) k
              right_inv := fun x => funext fun k => Fin.cases rfl (fun j => by simp [eSw]) k }
          have hCZ_sw : ctx.jointCZ.map e7 = ctx.jointCZ := by
            ext x; rw [FinLaw.map_p_of_equiv]
            change ctx.C.p (e7.symm x 0) * ∏ j : Fin 6, (ctx.P (e7.symm x 0)).p (e7.symm x j.succ) =
              ctx.C.p (x 0) * ∏ j : Fin 6, (ctx.P (x 0)).p (x j.succ)
            have h0 : e7.symm x 0 = x 0 := rfl
            rw [h0]; congr 1; exact Fintype.prod_equiv eSw _ _ (fun j => by simp [e7, eSw])
          unfold jointZ margA; rw [FinLaw.map_comp]
          conv_rhs => rw [← hCZ_sw]
          rw [FinLaw.map_comp]; congr 1; funext x; simp [e7, eSw]
        rw [heq]
      simp_rw [hmarg, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at hsub
      exact hsub
    have hmi : mutInfo JS = shannonH JS.fst - condH JS := by unfold mutInfo; rw [condH_eq_sub]; ring
    rw [hmi, hcond_H]
    linarith
  rw [hI_lhs] at hI_le
  rw [← hcard_S]
  linarith

/-- `.cond` & `.revcond` inequalities (`|cost(z, v^t) - cost(w, v)| ≤ offset(z, v^t) - offset(w, v)`). -/
lemma bin_cond_ineq (w0 z0 : List ℕ) (v t : ℕ)
    (hw : ∀ x ∈ w0, x < 64) (hz : ∀ x ∈ z0, x < 64) (hv : v < 64) (ht_lt : t < 64)
    (hsub : binRref (binRref w0 ++ binRref z0 ++ [t]) = binRref w0)
    (hv_not : binRem v (binRref w0) ≠ 0) :
    |ctx.semCost (binRref z0) (Nat.xor v t) - ctx.semCost (binRref w0) v| ≤
      ctx.semOffset (binRref z0) (Nat.xor v t) - ctx.semOffset (binRref w0) v := by
  set w := binRref w0; set z := binRref z0
  obtain ⟨hrw, _⟩ := binRref_spec 6 w0 hw
  obtain ⟨hrz, _⟩ := binRref_spec 6 z0 hz
  have hw_lt : ∀ x ∈ w, x < 64 := fun x hx => (hrw.1 x hx).2
  have hz_lt : ∀ x ∈ z, x < 64 := fun x hx => (hrz.1 x hx).2
  have hvt_lt : Nat.xor v t < 64 := natXor_lt_64 hv ht_lt
  -- From binRref (w ++ z ++ [t]) = w, both z ⊆ w and t ∈ w (as row spaces)!
  have hsp_all : binRowSpace 6 (w ++ z ++ [t]) = binRowSpace 6 w := by
    have hspec := (binRref_spec 6 (w ++ z ++ [t]) (fun x hx => by
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with (h | h) | rfl; exact hw_lt x h; exact hz_lt x h; exact ht_lt)).2
    rw [hsub] at hspec; exact hspec.symm
  have hz_le_w : binRowSpace 6 z ≤ binRowSpace 6 w := by
    rw [← hsp_all, binRowSpace_append, binRowSpace_append]; exact le_trans le_sup_right le_sup_left
  have ht_in_w : binVec 6 t ∈ binRowSpace 6 w := by
    rw [← hsp_all, binRowSpace_append]; exact Submodule.mem_sup_right (binRowSpace_subset_of_mem (by simp))
  -- Fiberwise on c: apply condGapSign_admissible_cond to ((v^t)·Z, w·Z) | z·Z!
  have hper : ∀ c : G,
      |ctx.F.condVal ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun x => (evalBinMask 6 (Nat.xor v t) x, evalBinSpace 6 (binRref z) x))) -
       ctx.F.condVal ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun x => (evalBinMask 6 v x, evalBinSpace 6 (binRref w) x)))| ≤
      (shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 (binRref (z ++ [Nat.xor v t])))) -
       shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 (binRref z)))) -
      (shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 (binRref (w ++ [v])))) -
       shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 (binRref w)))) := by
    intro c
    let Ωc := FinLaw.pi (fun _ : Fin 6 => ctx.P c)
    -- Replace binRref w by w, binRref z by z, and translate v to v^t modulo w!
    have hsp_rw : binRowSpace 6 (binRref w) = binRowSpace 6 w := (binRref_spec 6 w hw_lt).2
    have hsp_rz : binRowSpace 6 (binRref z) = binRowSpace 6 z := (binRref_spec 6 z hz_lt).2
    rw [ctx.condVal_evalBinSpace_eq_of_rowSpace_eq (ctx.P c) (Nat.xor v t) (binRref z) z hsp_rz,
        ctx.condVal_evalBinSpace_eq_of_rowSpace_eq (ctx.P c) v (binRref w) w hsp_rw]
    -- Translate v to v^t modulo w
    obtain ⟨ft, hft⟩ := exists_fn_of_mem_binRowSpace ctx.ht w (binVec 6 t) ht_in_w
    have htr_F : ctx.F.condVal (Ωc.map (fun x => (evalBinMask 6 v x, evalBinSpace 6 w x))) =
        ctx.F.condVal (Ωc.map (fun x => (evalBinMask 6 (Nat.xor v t) x, evalBinSpace 6 w x))) := by
      have h1 := condGapSign_const_true ctx.F (Ωc.map (fun x => (evalBinMask 6 v x, evalBinSpace 6 w x)))
      have h2 := condGapSign_const_true ctx.F (Ωc.map (fun x => (evalBinMask 6 (Nat.xor v t) x, evalBinSpace 6 w x)))
      have hmap : Ωc.map (fun x => (evalBinMask 6 (Nat.xor v t) x, evalBinSpace 6 w x)) =
          (Ωc.map (fun x => (evalBinMask 6 v x, evalBinSpace 6 w x))).map (fun xu => (xu.1 + ft xu.2, xu.2)) := by
        rw [FinLaw.map_comp]; congr 1; funext x
        exact Prod.ext (by dsimp only [Function.comp_apply]; rw [evalBinMask_xor ctx.ht]; exact congrArg (evalBinMask 6 v x + ·) (hft x)) rfl
      have h3 : condGapSign ctx.F (fun _ => true) (Ωc.map (fun x => (evalBinMask 6 (Nat.xor v t) x, evalBinSpace 6 w x))) =
          condGapSign ctx.F (fun _ => true) (Ωc.map (fun x => (evalBinMask 6 v x, evalBinSpace 6 w x))) := by
        rw [hmap, condGapSign_translate_cond]
      linarith
    rw [htr_F]
    -- Apply condGapSign_admissible_cond to J = ((v^t)·Z, w·Z, z·Z)!
    let J : FinLaw ((G × (Fin w.length → G)) × (Fin z.length → G)) :=
      Ωc.map (fun x => ((evalBinMask 6 (Nat.xor v t) x, evalBinSpace 6 w x), evalBinSpace 6 z x))
    have hadm := condGapSign_admissible_cond ctx.F (fun _ => true) J
    -- Since z ⊆ w, (w·Z, z·Z) is bijectively equivalent to w·Z!
    have hfz : ∀ j : Fin z.length, ∃ f : (Fin w.length → G) → G,
        ∀ x, evalBinMask 6 (z.get j) x = f (evalBinSpace 6 w x) :=
      fun j => exists_fn_of_mem_binRowSpace ctx.ht w _ (hz_le_w (binRowSpace_subset_of_mem (List.get_mem z j)))
    choose fz hfz using hfz
    have hJ1 : condGapSign ctx.F (fun _ => true) (J.map (fun p0 => (p0.1.1, p0.2))) =
        penMinSubgroup ctx.F - ctx.F.condVal (Ωc.map (fun x => (evalBinMask 6 (Nat.xor v t) x, evalBinSpace 6 z x))) := by
      have hrew : J.map (fun p0 => (p0.1.1, p0.2)) = Ωc.map (fun x => (evalBinMask 6 (Nat.xor v t) x, evalBinSpace 6 z x)) := by
        unfold J; rw [FinLaw.map_comp]; rfl
      rw [hrew, condGapSign_const_true]
    have hJ2 : condGapSign ctx.F (fun _ => true) (J.map (fun p0 => (p0.1.1, (p0.1.2, p0.2)))) =
        penMinSubgroup ctx.F - ctx.F.condVal (Ωc.map (fun x => (evalBinMask 6 (Nat.xor v t) x, evalBinSpace 6 w x))) := by
      have hrew : J.map (fun p0 => (p0.1.1, (p0.1.2, p0.2))) =
          (Ωc.map (fun x => (evalBinMask 6 (Nat.xor v t) x, evalBinSpace 6 w x))).map
            (fun xu => (xu.1, (xu.2, fun j => fz j xu.2))) := by
        unfold J; rw [FinLaw.map_comp, FinLaw.map_comp]; congr 1; funext x
        exact Prod.ext rfl (Prod.ext rfl (funext fun j => hfz j x))
      -- (u, fz u) is injective in u so condGapSign is preserved!
      rw [condGapSign_const_true]
      let Jw := Ωc.map (fun x => (evalBinMask 6 (Nat.xor v t) x, evalBinSpace 6 w x))
      let φ : (Fin w.length → G) → (Fin w.length → G) × (Fin z.length → G) := fun u => (u, fun j => fz j u)
      have hφ_inj : Function.Injective φ := fun u₁ u₂ h => congrArg Prod.fst h
      have hcond_eq : ctx.F.condVal (Jw.map (fun xu => (xu.1, φ xu.2))) = ctx.F.condVal Jw := by
        classical
        have hsnd : (Jw.map (fun xu => (xu.1, φ xu.2))).snd = Jw.snd.map φ := by
          unfold FinLaw.snd; rw [FinLaw.map_comp]; symm; rw [FinLaw.map_comp]; rfl
        have hp_img : ∀ u, (Jw.map (fun xu => (xu.1, φ xu.2))).snd.p (φ u) = Jw.snd.p u := fun u => by
          rw [hsnd, FinLaw.map_p]
          refine Finset.sum_eq_single u (fun u' hu' hne => (hne (hφ_inj (Finset.mem_filter.mp hu').2)).elim)
            (fun hn => (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩)).elim)
        have hcond_img : ∀ u, 0 < Jw.snd.p u → (Jw.map (fun xu => (xu.1, φ xu.2))).condSnd (φ u) = Jw.condSnd u := by
          intro u hu
          have hpos : 0 < (Jw.map (fun xu => (xu.1, φ xu.2))).snd.p (φ u) := by rwa [hp_img]
          ext g; rw [(Jw.map (fun xu => (xu.1, φ xu.2))).condSnd_p_of_pos hpos, Jw.condSnd_p_of_pos hu, hp_img]; congr 1
          rw [FinLaw.map_p]
          refine Finset.sum_eq_single (g, u) (fun p' hp' hne => ?_)
            (fun hn => (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)).elim)
          have hfeq := (Finset.mem_filter.mp hp').2; simp only [Prod.mk.injEq] at hfeq
          exact (hne (Prod.ext hfeq.1 (hφ_inj hfeq.2))).elim
        unfold AdmissiblePenalty.condVal
        have hsum_img : ∑ v0 : (Fin w.length → G) × (Fin z.length → G),
            (Jw.map (fun xu => (xu.1, φ xu.2))).snd.p v0 * ctx.F.val ((Jw.map (fun xu => (xu.1, φ xu.2))).condSnd v0) =
            ∑ v0 ∈ Finset.univ.image φ,
              (Jw.map (fun xu => (xu.1, φ xu.2))).snd.p v0 * ctx.F.val ((Jw.map (fun xu => (xu.1, φ xu.2))).condSnd v0) := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) (fun v0 _ hnot => ?_)
          have hp0 : (Jw.map (fun xu => (xu.1, φ xu.2))).snd.p v0 = 0 := by
            rw [hsnd, FinLaw.map_p]
            refine Finset.sum_eq_zero (fun u hu => ?_)
            exact (hnot (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, (Finset.mem_filter.mp hu).2⟩)).elim
          simp [hp0]
        rw [hsum_img, Finset.sum_image (fun u₁ _ u₂ _ h => hφ_inj h)]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [hp_img u]
        rcases eq_or_lt_of_le (Jw.snd.nonneg u) with h0 | hpos
        · simp [← h0]
        · rw [hcond_img u hpos]
      rw [hrew, hcond_eq]
    have hI_eq : condMutInfo J =
        (shannonH (Ωc.map (evalBinSpace 6 (binRref (z ++ [Nat.xor v t])))) -
         shannonH (Ωc.map (evalBinSpace 6 (binRref z)))) -
        (shannonH (Ωc.map (evalBinSpace 6 (binRref (w ++ [v])))) -
         shannonH (Ωc.map (evalBinSpace 6 (binRref w)))) := by
      unfold condMutInfo
      have h1 : J.map (fun p0 => (p0.1.1, p0.2)) = Ωc.map (fun x => (evalBinMask 6 (Nat.xor v t) x, evalBinSpace 6 z x)) := by
        unfold J; rw [FinLaw.map_comp]; rfl
      have h2 : shannonH (J.map (fun p0 => (p0.1.2, p0.2))) = shannonH (Ωc.map (evalBinSpace 6 w)) := by
        have hrew : J.map (fun p0 => (p0.1.2, p0.2)) = Ωc.map (fun x => (evalBinSpace 6 w x, evalBinSpace 6 z x)) := by
          unfold J; rw [FinLaw.map_comp]; rfl
        rw [hrew]
        exact shannonH_map_eq_of_bij Ωc _ _ Prod.fst (fun u => (u, fun j => fz j u))
          (fun _ => rfl) (fun x => Prod.ext rfl (funext fun j => (hfz j x).symm))
      have h3 : J.map Prod.snd = Ωc.map (evalBinSpace 6 z) := by unfold J; rw [FinLaw.map_comp]; rfl
      have h4 : shannonH J = shannonH (Ωc.map (evalBinSpace 6 (w ++ [v]))) := by
        have hsp_wv : binRowSpace 6 (w ++ [v]) = binRowSpace 6 (w ++ [Nat.xor v t]) := by
          rw [binRowSpace_append, binRowSpace_append]
          apply le_antisymm
          · refine sup_le le_sup_left (Submodule.span_le.mpr (by
              rintro _ ⟨y, hy, rfl⟩
              simp only [List.mem_singleton] at hy; rw [hy]
              have heq : binVec 6 v = binVec 6 (Nat.xor v t) + binVec 6 t := by
                rw [binVec_xor]; ext i; simp only [Pi.add_apply]; exact (zmod2_add_add_cancel _ _).symm
              rw [heq]; exact Submodule.add_mem _ (Submodule.mem_sup_right (binRowSpace_subset_of_mem (by simp))) (Submodule.mem_sup_left ht_in_w)))
          · refine sup_le le_sup_left (Submodule.span_le.mpr (by
              rintro _ ⟨y, hy, rfl⟩
              simp only [List.mem_singleton] at hy; rw [hy, binVec_xor]
              exact Submodule.add_mem _ (Submodule.mem_sup_right (binRowSpace_subset_of_mem (by simp))) (Submodule.mem_sup_left ht_in_w)))
        rw [shannonH_evalBinSpace_eq_of_rowSpace_eq ctx.ht Ωc _ _ hsp_wv, ← shannonH_evalBinSpace_cons]
        unfold J
        exact shannonH_map_eq_of_bij Ωc _ _ (fun p0 => p0.1) (fun xu => (xu, fun j => fz j xu.2))
          (fun _ => rfl) (fun x => Prod.ext rfl (funext fun j => (hfz j x).symm))
      rw [h1, h2, h3, h4, shannonH_evalBinSpace_cons,
          shannonH_evalBinSpace_eq_of_rowSpace_eq ctx.ht Ωc (binRref (z ++ [Nat.xor v t])) (z ++ [Nat.xor v t])
            (binRref_spec 6 _ (fun x hx => by rcases List.mem_append.mp hx with h | h; exact hz_lt x h; simp at h; subst h; exact hvt_lt)).2,
          shannonH_evalBinSpace_eq_of_rowSpace_eq ctx.ht Ωc (binRref z) z hsp_rz,
          shannonH_evalBinSpace_eq_of_rowSpace_eq ctx.ht Ωc (binRref (w ++ [v])) (w ++ [v])
            (binRref_spec 6 _ (fun x hx => by rcases List.mem_append.mp hx with h | h; exact hw_lt x h; simp at h; subst h; exact hv)).2,
          shannonH_evalBinSpace_eq_of_rowSpace_eq ctx.ht Ωc (binRref w) w hsp_rw]
      ring
    rw [hJ1, hJ2, hI_eq] at hadm
    have hsub_eq : (penMinSubgroup ctx.F - ctx.F.condVal (Ωc.map (fun x => (evalBinMask 6 (Nat.xor v t) x, evalBinSpace 6 w x)))) -
        (penMinSubgroup ctx.F - ctx.F.condVal (Ωc.map (fun x => (evalBinMask 6 (Nat.xor v t) x, evalBinSpace 6 z x)))) =
        ctx.F.condVal (Ωc.map (fun x => (evalBinMask 6 (Nat.xor v t) x, evalBinSpace 6 z x))) -
        ctx.F.condVal (Ωc.map (fun x => (evalBinMask 6 (Nat.xor v t) x, evalBinSpace 6 w x))) := by ring
    rwa [hsub_eq] at hadm
  -- Both dim(z ++ [v^t]) - dim(z) = 1 and dim(w ++ [v]) - dim(w) = 1 (since v ∉ w and z ⊆ w, t ∈ w)!
  have hdim_add1 : ∀ (a : List ℕ) (u : ℕ), IsBinRref 6 a → u < 64 → binVec 6 u ∉ binRowSpace 6 a →
      (binRref (a ++ [u])).length = (binRref a).length + 1 := by
    intro a u ha hu hu_not
    have ha_lt : ∀ x ∈ a, x < 64 := fun x hx => (ha.1 x hx).2
    obtain ⟨hrau, hspau⟩ := binRref_spec 6 (a ++ [u]) (fun x hx => by rcases List.mem_append.mp hx with h | h; exact ha_lt x h; simp at h; subst h; exact hu)
    obtain ⟨hra, hspa⟩ := binRref_spec 6 a ha_lt
    rw [← isBinRref_finrank 6 _ hrau, ← isBinRref_finrank 6 _ hra, hspau, hspa, binRowSpace_append]
    have hsp_u : binRowSpace 6 [u] = Submodule.span (ZMod 2) {binVec 6 u} := by
      unfold binRowSpace; congr 1; ext v0; simp
    rw [hsp_u]
    have hdisj : Disjoint (binRowSpace 6 a) (Submodule.span (ZMod 2) {binVec 6 u}) := by
      rw [Submodule.disjoint_def]; intro v0 hv1 hv2
      rw [Submodule.mem_span_singleton] at hv2; obtain ⟨c, rfl⟩ := hv2
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · simp
      · rw [one_smul] at hv1; exact (hu_not hv1).elim
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (binRowSpace 6 a) (Submodule.span (ZMod 2) {binVec 6 u})
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hmod
    have hu_ne : binVec 6 u ≠ 0 := fun h0 => hu_not (h0 ▸ Submodule.zero_mem _)
    rw [finrank_span_singleton hu_ne] at hmod
    exact hmod
  have hv_not_w : binVec 6 v ∉ binRowSpace 6 w := fun hm =>
    hv_not ((binRem_eq_zero_iff 6 w hrw v hv).mpr hm)
  have hvt_not_z : binVec 6 (Nat.xor v t) ∉ binRowSpace 6 z := fun hm => by
    have hm_w : binVec 6 (Nat.xor v t) ∈ binRowSpace 6 w := hz_le_w hm
    have hv_eq : binVec 6 v = binVec 6 (Nat.xor v t) + binVec 6 t := by
      rw [binVec_xor]; ext i; simp only [Pi.add_apply, binVec]; cases v.testBit i.1 <;> cases t.testBit i.1 <;> decide
    exact hv_not_w (hv_eq ▸ Submodule.add_mem _ hm_w ht_in_w)
  have hdim_w := hdim_add1 w v hrw hv hv_not_w
  have hdim_z := hdim_add1 z (Nat.xor v t) hrz hvt_lt hvt_not_z
  -- Average hper over C!
  have hcost_diff : ctx.semCost z (Nat.xor v t) - ctx.semCost w v =
      ∑ c : G, ctx.C.p c *
        (ctx.F.condVal ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun x => (evalBinMask 6 (Nat.xor v t) x, evalBinSpace 6 (binRref z) x))) -
         ctx.F.condVal ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun x => (evalBinMask 6 v x, evalBinSpace 6 (binRref w) x)))) := by
    unfold semCost semR semOffset
    have hsub1 : ∀ a b : ℝ, a + b - b = a := fun _ _ => by ring
    simp_rw [hsub1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun c _ => by ring)
  have hoff_diff : ctx.semOffset z (Nat.xor v t) - ctx.semOffset w v =
      ∑ c : G, ctx.C.p c *
        ((shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 (binRref (z ++ [Nat.xor v t])))) -
          shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 (binRref z)))) -
         (shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 (binRref (w ++ [v])))) -
          shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 (binRref w))))) := by
    unfold semOffset semH; dsimp only
    have hdz : ((binRref (z ++ [Nat.xor v t])).length : ℝ) = ((binRref z).length : ℝ) + 1 := by exact_mod_cast hdim_z
    have hdw : ((binRref (w ++ [v])).length : ℝ) = ((binRref w).length : ℝ) + 1 := by exact_mod_cast hdim_w
    rw [hdz, hdw]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hcost_diff, hoff_diff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun c _ => ?_))
  rw [abs_mul, abs_of_nonneg (ctx.C.nonneg c)]
  exact mul_le_mul_of_nonneg_left (hper c) (ctx.C.nonneg c)

/-- `.conv` & `.revconv` inequalities (`|cost(w ++ z, v ^ u) - cost(w, v)| ≤ offset(w ++ z, v ^ u) - offset(w, v)`). -/
lemma bin_conv_ineq (w0 z0 : List ℕ) (v u : ℕ)
    (hw : ∀ x ∈ w0, x < 64) (hz : ∀ x ∈ z0, x < 64) (hv : v < 64) (hu : u < 64)
    (hdisj : (binSupport (binRref w0 ++ [v]) &&& binSupport (binRref z0 ++ [u])) = 0)
    (hv_not : (binPosterior (binRref w0) v).isSome = true)
    (_hu_not : (binPosterior (binRref z0) u).isSome = true) :
    |ctx.semCost (binRref w0 ++ binRref z0) (Nat.xor v u) - ctx.semCost (binRref w0) v| ≤
      ctx.semOffset (binRref w0 ++ binRref z0) (Nat.xor v u) - ctx.semOffset (binRref w0) v := by
  set w := binRref w0; set z := binRref z0
  obtain ⟨hrw, _⟩ := binRref_spec 6 w0 hw
  obtain ⟨hrz, _⟩ := binRref_spec 6 z0 hz
  have hw_lt : ∀ x ∈ w, x < 64 := fun x hx => (hrw.1 x hx).2
  have hz_lt : ∀ x ∈ z, x < 64 := fun x hx => (hrz.1 x hx).2
  have hvu_lt : Nat.xor v u < 64 := natXor_lt_64 hv hu
  have hwz_lt : ∀ x ∈ w ++ z, x < 64 := fun x hx => by
    rcases List.mem_append.mp hx with h | h; exact hw_lt x h; exact hz_lt x h
  -- Extract v ∉ w and u ∉ z from binPosterior.isSome
  have hv_rem : binRem v w ≠ 0 := by
    intro h0
    unfold binPosterior at hv_not
    have hmem : binVec 6 v ∈ binRowSpace 6 w := (binRem_eq_zero_iff 6 w hrw v hv).mp h0
    have hmem2 : binVec 6 v ∈ binRowSpace 6 (binRref w) := by rw [(binRref_spec 6 w hw_lt).2]; exact hmem
    have hrem2 := (binRem_eq_zero_iff 6 (binRref w) (binRref_spec 6 w hw_lt).1 v hv).mpr hmem2
    simp [hrem2] at hv_not
  have hv_not_w : binVec 6 v ∉ binRowSpace 6 w := fun hm => hv_rem ((binRem_eq_zero_iff 6 w hrw v hv).mpr hm)
  -- Show binVec (v^u) ∉ binRowSpace (w ++ z) because v ∉ w and (w ++ [v]) disjoint from (z ++ [u])!
  have hdisj_supp : ∀ (a b : List ℕ) (v1 v2 : Fin 6 → ZMod 2),
      (binSupport a &&& binSupport b) = 0 →
      v1 ∈ binRowSpace 6 a → v2 ∈ binRowSpace 6 b → v1 + v2 = 0 → v1 = 0 := by
    intro a b v1 v2 hdj h1 h2 hsum
    have hzero_out : ∀ (l : List ℕ) (x : Fin 6 → ZMod 2), x ∈ binRowSpace 6 l →
        ∀ i : Fin 6, (binSupport l).testBit i.1 = false → x i = 0 := by
      intro l x hx i hi0
      refine Submodule.span_induction ?_ rfl (fun _ _ _ _ ha hb => by simp [ha, hb])
        (fun _ _ _ ha => by simp [ha]) hx
      rintro _ ⟨y, hy, rfl⟩
      have hy0 : y.testBit i.1 = false := by
        by_contra ht; have ht' : y.testBit i.1 = true := by cases h : y.testBit i.1 <;> simp_all
        have := binSupport_testBit_of_mem l y hy i.1 ht'; simp [hi0] at this
      simp [binVec, hy0]
    ext i
    by_cases hai : (binSupport a).testBit i.1 = true
    · have hbi : (binSupport b).testBit i.1 = false := by
        have := congrArg (fun n => n.testBit i.1) hdj; rw [Nat.testBit_and, hai, Bool.true_and, Nat.zero_testBit] at this; exact this
      have hv2i := hzero_out b v2 h2 i hbi
      have hsi := congrFun hsum i
      simp only [Pi.add_apply, Pi.zero_apply, hv2i, add_zero] at hsi; exact hsi
    · have hai0 : (binSupport a).testBit i.1 = false := by cases h : (binSupport a).testBit i.1 <;> simp_all
      exact hzero_out a v1 h1 i hai0
  have hvu_not_wz : binVec 6 (Nat.xor v u) ∉ binRowSpace 6 (w ++ z) := by
    intro hm
    rw [binRowSpace_append, Submodule.mem_sup] at hm
    obtain ⟨aw, haw, az, haz, hsum⟩ := hm
    have h1 : binVec 6 v + aw ∈ binRowSpace 6 (w ++ [v]) :=
      Submodule.add_mem _ (binRowSpace_subset_of_mem (by simp))
        ((binRowSpace_mono (fun x hx => binRowSpace_subset_of_mem (List.mem_append_left _ hx))) haw)
    have h2 : binVec 6 u + az ∈ binRowSpace 6 (z ++ [u]) :=
      Submodule.add_mem _ (binRowSpace_subset_of_mem (by simp))
        ((binRowSpace_mono (fun x hx => binRowSpace_subset_of_mem (List.mem_append_left _ hx))) haz)
    have hsum0 : (binVec 6 v + aw) + (binVec 6 u + az) = 0 := by
      rw [binVec_xor] at hsum
      ext i; have hi := congrFun hsum i
      simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢
      exact zmod2_four_sum hi
    have hvaw0 := hdisj_supp (w ++ [v]) (z ++ [u]) _ _ hdisj h1 h2 hsum0
    have hv_eq : binVec 6 v = aw := by
      ext i; have hi := congrFun hvaw0 i
      simp only [Pi.add_apply, Pi.zero_apply] at hi
      exact zmod2_eq_of_add_eq_zero hi
    exact hv_not_w (hv_eq ▸ haw)
  -- Dimension difference = 1 for both (w ++ z, v ^ u) and (w, v)!
  have hdim_add1 : ∀ (a : List ℕ) (x0 : ℕ), (∀ y ∈ a, y < 64) → x0 < 64 → binVec 6 x0 ∉ binRowSpace 6 a →
      (binRref (a ++ [x0])).length = (binRref a).length + 1 := by
    intro a x0 ha hx0 hnot
    obtain ⟨hrau, hspau⟩ := binRref_spec 6 (a ++ [x0]) (fun y hy => by rcases List.mem_append.mp hy with h | h; exact ha y h; simp at h; subst h; exact hx0)
    obtain ⟨hra, hspa⟩ := binRref_spec 6 a ha
    rw [← isBinRref_finrank 6 _ hrau, ← isBinRref_finrank 6 _ hra, hspau, hspa, binRowSpace_append]
    have hsp_u : binRowSpace 6 [x0] = Submodule.span (ZMod 2) {binVec 6 x0} := by unfold binRowSpace; congr 1; ext v0; simp
    rw [hsp_u]
    have hdj : Disjoint (binRowSpace 6 a) (Submodule.span (ZMod 2) {binVec 6 x0}) := by
      rw [Submodule.disjoint_def]; intro v0 hv1 hv2
      rw [Submodule.mem_span_singleton] at hv2; obtain ⟨c, rfl⟩ := hv2
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · simp
      · rw [one_smul] at hv1; exact (hnot hv1).elim
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (binRowSpace 6 a) (Submodule.span (ZMod 2) {binVec 6 x0})
    have hx_ne : binVec 6 x0 ≠ 0 := fun h0 => hnot (h0 ▸ Submodule.zero_mem _)
    rw [hdj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hx_ne] at hmod
    exact hmod
  have hdim_w := hdim_add1 w v hw_lt hv hv_not_w
  have hdim_wz := hdim_add1 (w ++ z) (Nat.xor v u) hwz_lt hvu_lt hvu_not_wz
  -- Fiberwise on c: apply F.admissible_convAdd to (v·Z | w·Z) and (u·Z | z·Z) (independent by hdisj)!
  have hper : ∀ c : G,
      |ctx.F.condVal ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun x => (evalBinMask 6 (Nat.xor v u) x, evalBinSpace 6 (binRref (w ++ z)) x))) -
       ctx.F.condVal ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun x => (evalBinMask 6 v x, evalBinSpace 6 (binRref w) x)))| ≤
      (shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 (binRref ((w ++ z) ++ [Nat.xor v u])))) -
       shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 (binRref (w ++ z))))) -
      (shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 (binRref (w ++ [v])))) -
       shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 (binRref w)))) := by
    classical
    intro c
    let Ωc := FinLaw.pi (fun _ : Fin 6 => ctx.P c)
    rw [ctx.condVal_evalBinSpace_eq_of_rowSpace_eq (ctx.P c) _ (binRref (w ++ z)) (w ++ z) (binRref_spec 6 _ hwz_lt).2,
        ctx.condVal_evalBinSpace_eq_of_rowSpace_eq (ctx.P c) _ (binRref w) w (binRref_spec 6 _ hw_lt).2]
    let J1 : FinLaw (G × (Fin w.length → G)) := Ωc.map (fun x => (evalBinMask 6 v x, evalBinSpace 6 w x))
    let J2 : FinLaw (G × (Fin z.length → G)) := Ωc.map (fun x => (evalBinMask 6 u x, evalBinSpace 6 z x))
    let Jsum : FinLaw (G × ((Fin w.length → G) × (Fin z.length → G))) :=
      Ωc.map (fun x => (evalBinMask 6 v x + evalBinMask 6 u x, (evalBinSpace 6 w x, evalBinSpace 6 z x)))
    -- Independence of (v, w) and (u, z) from iid6_indep_disjoint (w ++ [v]) (z ++ [u])!
    have hind := iid6_indep_disjoint (ctx.P c) (w ++ [v]) (z ++ [u]) hdisj
    let φ1 : (Fin (w ++ [v]).length → G) → G × (Fin w.length → G) :=
      fun a => (a ⟨w.length, by simp⟩, fun j => a ⟨j.1, by simp⟩)
    let φ2 : (Fin (z ++ [u]).length → G) → G × (Fin z.length → G) :=
      fun a => (a ⟨z.length, by simp⟩, fun j => a ⟨j.1, by simp⟩)
    have hφ1 : ∀ x, φ1 (evalBinSpace 6 (w ++ [v]) x) = (evalBinMask 6 v x, evalBinSpace 6 w x) := fun x =>
      Prod.ext (by simp [φ1, evalBinSpace]) (funext fun j => by simp [φ1, evalBinSpace, List.getElem_append_left j.2])
    have hφ2 : ∀ x, φ2 (evalBinSpace 6 (z ++ [u]) x) = (evalBinMask 6 u x, evalBinSpace 6 z x) := fun x =>
      Prod.ext (by simp [φ2, evalBinSpace]) (funext fun j => by simp [φ2, evalBinSpace, List.getElem_append_left j.2])
    have hJoint : Ωc.map (fun x => ((evalBinMask 6 v x, evalBinSpace 6 w x), (evalBinMask 6 u x, evalBinSpace 6 z x))) =
        J1.prod J2 := by
      have hL : Ωc.map (fun x => ((evalBinMask 6 v x, evalBinSpace 6 w x), (evalBinMask 6 u x, evalBinSpace 6 z x))) =
          (Ωc.map (fun x => (evalBinSpace 6 (w ++ [v]) x, evalBinSpace 6 (z ++ [u]) x))).map (fun ab => (φ1 ab.1, φ2 ab.2)) := by
        rw [FinLaw.map_comp]; congr 1; funext x; exact Prod.ext (hφ1 x).symm (hφ2 x).symm
      have h1 : J1 = (Ωc.map (evalBinSpace 6 (w ++ [v]))).map φ1 := by
        unfold J1; rw [FinLaw.map_comp]; congr 1; funext x; exact (hφ1 x).symm
      have h2 : J2 = (Ωc.map (evalBinSpace 6 (z ++ [u]))).map φ2 := by
        unfold J2; rw [FinLaw.map_comp]; congr 1; funext x; exact (hφ2 x).symm
      rw [hL, hind, h1, h2]
      ext ⟨p1, p2⟩
      rw [FinLaw.prod_p, FinLaw.map_p, FinLaw.map_p, FinLaw.map_p, Finset.sum_mul]
      simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
      have hf : Finset.univ.filter (fun ab : (Fin (w ++ [v]).length → G) × (Fin (z ++ [u]).length → G) =>
          (φ1 ab.1, φ2 ab.2) = (p1, p2)) =
          (Finset.univ.filter (fun a => φ1 a = p1)) ×ˢ (Finset.univ.filter (fun b => φ2 b = p2)) := by
        ext ⟨a, b⟩; simp [Prod.mk.injEq]
      rw [hf]; exact Finset.sum_congr rfl (fun ab _ => FinLaw.prod_p _ _ ab)
    -- Therefore Jsum.snd = J1.snd.prod J2.snd and Jsum.condSnd (c1, c2) = (J1.condSnd c1).convAdd (J2.condSnd c2)!
    have hJsum_eq : Jsum = (J1.prod J2).map (fun q => (q.1.1 + q.2.1, (q.1.2, q.2.2))) := by
      rw [← hJoint, FinLaw.map_comp]; rfl
    have hJs_snd : Jsum.snd = J1.snd.prod J2.snd := by
      rw [hJsum_eq]; ext ⟨c1, c2⟩
      rw [FinLaw.prod_p]; conv_rhs => rw [FinLaw.snd_p, FinLaw.snd_p]
      change (((J1.prod J2).map (fun q => (q.1.1 + q.2.1, (q.1.2, q.2.2)))).map Prod.snd).p (c1, c2) = _
      rw [FinLaw.map_comp, FinLaw.map_p, Finset.sum_mul]
      simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
      have hf : Finset.univ.filter (fun q : (G × (Fin w.length → G)) × (G × (Fin z.length → G)) =>
          (q.1.2, q.2.2) = (c1, c2)) =
          (Finset.univ ×ˢ Finset.univ).image (fun xy : G × G => ((xy.1, c1), (xy.2, c2))) := by
        ext ⟨⟨x1, a1⟩, ⟨x2, a2⟩⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_image, Finset.mem_product]
        exact ⟨fun ⟨h1, h2⟩ => ⟨(x1, x2), ⟨⟨rfl, h1.symm⟩, ⟨rfl, h2.symm⟩⟩⟩,
               fun ⟨⟨x1', x2'⟩, heq⟩ => ⟨heq.1.2.symm, heq.2.2.symm⟩⟩
      dsimp only [Function.comp_apply]
      rw [hf, Finset.sum_image (fun ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h => by simp at h; exact Prod.ext h.1 h.2)]
      exact Finset.sum_congr rfl (fun xy _ => FinLaw.prod_p J1 J2 _)
    have hJs_cond : ∀ c1 c2, 0 < J1.snd.p c1 → 0 < J2.snd.p c2 →
        Jsum.condSnd (c1, c2) = (J1.condSnd c1).convAdd (J2.condSnd c2) := by
      intro c1 c2 h1 h2
      have hpos : 0 < Jsum.snd.p (c1, c2) := by rw [hJs_snd, FinLaw.prod_p]; exact mul_pos h1 h2
      ext g; rw [Jsum.condSnd_p_of_pos hpos, hJs_snd, FinLaw.prod_p]; unfold FinLaw.convAdd
      have hJp : Jsum.p (g, (c1, c2)) = ∑ x1 : G, ∑ x2 : G, if x1 + x2 = g then J1.p (x1, c1) * J2.p (x2, c2) else 0 := by
        rw [hJsum_eq, FinLaw.map_p]
        have hf : Finset.univ.filter (fun q : (G × (Fin w.length → G)) × (G × (Fin z.length → G)) =>
            (q.1.1 + q.2.1, (q.1.2, q.2.2)) = (g, (c1, c2))) =
            ((Finset.univ ×ˢ Finset.univ).filter (fun xy : G × G => xy.1 + xy.2 = g)).image
              (fun xy => ((xy.1, c1), (xy.2, c2))) := by
          ext ⟨⟨x1, a1⟩, ⟨x2, a2⟩⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_image, Finset.mem_product]
          exact ⟨fun ⟨hadd, ha1, ha2⟩ => ⟨(x1, x2), hadd, ⟨⟨rfl, ha1.symm⟩, ⟨rfl, ha2.symm⟩⟩⟩,
                 fun ⟨⟨x1', x2'⟩, hadd, heq⟩ => by rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; exact ⟨hadd, rfl, rfl⟩⟩
        rw [hf, Finset.sum_image (fun ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h => by simp at h; exact Prod.ext h.1 h.2)]
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => ?_))
        split_ifs
        · exact FinLaw.prod_p J1 J2 _
        · rfl
      rw [hJp]
      have hconv : (((J1.condSnd c1).prod (J2.condSnd c2)).map (fun p0 : G × G => p0.1 + p0.2)).p g =
          ∑ x1 : G, ∑ x2 : G, if x1 + x2 = g then (J1.condSnd c1).p x1 * (J2.condSnd c2).p x2 else 0 := by
        rw [FinLaw.map_p, Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => ?_))
        split_ifs
        · exact FinLaw.prod_p _ _ _
        · rfl
      rw [hconv, Finset.sum_div]
      refine Finset.sum_congr rfl (fun x1 _ => ?_); rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun x2 _ => ?_); split_ifs
      · rw [J1.condSnd_p_of_pos h1, J2.condSnd_p_of_pos h2, div_mul_div_comm]
      · simp
    -- Connect F.condVal on (w ++ z, v^u) to F.condVal Jsum via equiv!
    let eWZ : (Fin w.length → G) × (Fin z.length → G) ≃ (Fin (w ++ z).length → G) :=
      { toFun := fun uv j => if h : j.1 < w.length then uv.1 ⟨j.1, h⟩ else uv.2 ⟨j.1 - w.length, by have := j.2; simp at this; omega⟩
        invFun := fun a => (fun j => a ⟨j.1, by simp; omega⟩, fun j => a ⟨w.length + j.1, by simp⟩)
        left_inv := fun ⟨a, b⟩ => Prod.ext (funext fun j => by simp [j.2]) (funext fun j => by simp [show ¬(w.length + j.1 < w.length) by omega])
        right_inv := fun a => funext fun j => by
          dsimp only; split_ifs with h
          · rfl
          · have hj : w.length + (j.1 - w.length) = j.1 := by omega
            congr 1; exact Fin.ext hj }
    have hF_Jsum : ctx.F.condVal (Ωc.map (fun x => (evalBinMask 6 (Nat.xor v u) x, evalBinSpace 6 (w ++ z) x))) =
        ctx.F.condVal Jsum := by
      have h1 := condGapSign_const_true ctx.F (Ωc.map (fun x => (evalBinMask 6 (Nat.xor v u) x, evalBinSpace 6 (w ++ z) x)))
      have h2 := condGapSign_const_true ctx.F Jsum
      have hmap : Ωc.map (fun x => (evalBinMask 6 (Nat.xor v u) x, evalBinSpace 6 (w ++ z) x)) =
          Jsum.map (fun xu => (xu.1, eWZ xu.2)) := by
        unfold Jsum; rw [FinLaw.map_comp]; congr 1; funext x
        refine Prod.ext (evalBinMask_xor ctx.ht v u x) (funext fun j => ?_)
        dsimp only [Function.comp_apply, eWZ, Equiv.coe_fn_mk, evalBinSpace]; split_ifs with hlt
        · simp [List.getElem_append_left hlt]
        · simp [List.getElem_append_right (by omega : w.length ≤ j.1)]
      have h3 : condGapSign ctx.F (fun _ => true) (Ωc.map (fun x => (evalBinMask 6 (Nat.xor v u) x, evalBinSpace 6 (w ++ z) x))) =
          condGapSign ctx.F (fun _ => true) Jsum := by
        rw [hmap, condGapSign_map_snd_equiv]; rfl
      linarith
    -- Average F.admissible_convAdd over (c1, c2)!
    have hadm_sum : |ctx.F.condVal Jsum - ctx.F.condVal J1| ≤ condH Jsum - condH J1 := by
      have hdiff : ctx.F.condVal Jsum - ctx.F.condVal J1 =
          ∑ c1, ∑ c2, J1.snd.p c1 * J2.snd.p c2 *
            (ctx.F.val ((J1.condSnd c1).convAdd (J2.condSnd c2)) - ctx.F.val (J1.condSnd c1)) := by
        unfold AdmissiblePenalty.condVal
        rw [Fintype.sum_prod_type]
        have h1 : ∑ c1, ∑ c2, Jsum.snd.p (c1, c2) * ctx.F.val (Jsum.condSnd (c1, c2)) =
            ∑ c1, ∑ c2, J1.snd.p c1 * J2.snd.p c2 * ctx.F.val ((J1.condSnd c1).convAdd (J2.condSnd c2)) := by
          refine Finset.sum_congr rfl (fun c1 _ => Finset.sum_congr rfl (fun c2 _ => ?_))
          rw [hJs_snd, FinLaw.prod_p]
          rcases eq_or_lt_of_le (J1.snd.nonneg c1) with h0 | h1; · simp [← h0]
          rcases eq_or_lt_of_le (J2.snd.nonneg c2) with h0 | h2; · simp [← h0]
          rw [hJs_cond c1 c2 h1 h2]
        have h2 : ∑ c1, J1.snd.p c1 * ctx.F.val (J1.condSnd c1) =
            ∑ c1, ∑ c2, J1.snd.p c1 * J2.snd.p c2 * ctx.F.val (J1.condSnd c1) := by
          refine Finset.sum_congr rfl (fun c1 _ => ?_)
          have : ∑ c2, J1.snd.p c1 * J2.snd.p c2 * ctx.F.val (J1.condSnd c1) =
              (∑ c2, J2.snd.p c2) * (J1.snd.p c1 * ctx.F.val (J1.condSnd c1)) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun c2 _ => by ring)
          rw [this, J2.snd.sum_eq_one, one_mul]
        rw [h1, h2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun c1 _ => ?_)
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun c2 _ => by ring)
      have hHdiff : condH Jsum - condH J1 =
          ∑ c1, ∑ c2, J1.snd.p c1 * J2.snd.p c2 *
            (shannonH ((J1.condSnd c1).convAdd (J2.condSnd c2)) - shannonH (J1.condSnd c1)) := by
        unfold condH; rw [Fintype.sum_prod_type]
        have h1 : ∑ c1, ∑ c2, Jsum.snd.p (c1, c2) * shannonH (Jsum.condSnd (c1, c2)) =
            ∑ c1, ∑ c2, J1.snd.p c1 * J2.snd.p c2 * shannonH ((J1.condSnd c1).convAdd (J2.condSnd c2)) := by
          refine Finset.sum_congr rfl (fun c1 _ => Finset.sum_congr rfl (fun c2 _ => ?_))
          rw [hJs_snd, FinLaw.prod_p]
          rcases eq_or_lt_of_le (J1.snd.nonneg c1) with h0 | h1; · simp [← h0]
          rcases eq_or_lt_of_le (J2.snd.nonneg c2) with h0 | h2; · simp [← h0]
          rw [hJs_cond c1 c2 h1 h2]
        have h2 : ∑ c1, J1.snd.p c1 * shannonH (J1.condSnd c1) =
            ∑ c1, ∑ c2, J1.snd.p c1 * J2.snd.p c2 * shannonH (J1.condSnd c1) := by
          refine Finset.sum_congr rfl (fun c1 _ => ?_)
          have : ∑ c2, J1.snd.p c1 * J2.snd.p c2 * shannonH (J1.condSnd c1) =
              (∑ c2, J2.snd.p c2) * (J1.snd.p c1 * shannonH (J1.condSnd c1)) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun c2 _ => by ring)
          rw [this, J2.snd.sum_eq_one, one_mul]
        rw [h1, h2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun c1 _ => ?_)
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun c2 _ => by ring)
      rw [hdiff, hHdiff]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun c1 _ => ?_))
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun c2 _ => ?_))
      rw [abs_mul, abs_of_nonneg (mul_nonneg (J1.snd.nonneg c1) (J2.snd.nonneg c2))]
      exact mul_le_mul_of_nonneg_left (ctx.F.admissible_convAdd (J1.condSnd c1) (J2.condSnd c2))
        (mul_nonneg (J1.snd.nonneg c1) (J2.snd.nonneg c2))
    -- Express condH Jsum and condH J1 via evalBinSpace entropies!
    have hH_J1 : condH J1 = shannonH (Ωc.map (evalBinSpace 6 (binRref (w ++ [v])))) -
        shannonH (Ωc.map (evalBinSpace 6 (binRref w))) := by
      rw [condH_eq_sub, shannonH_evalBinSpace_cons,
          shannonH_evalBinSpace_eq_of_rowSpace_eq ctx.ht Ωc (binRref (w ++ [v])) (w ++ [v])
            (binRref_spec 6 _ (fun x hx => by rcases List.mem_append.mp hx with h | h; exact hw_lt x h; simp at h; subst h; exact hv)).2,
          shannonH_evalBinSpace_eq_of_rowSpace_eq ctx.ht Ωc (binRref w) w (binRref_spec 6 _ hw_lt).2]
      have hsnd1 : J1.snd = Ωc.map (evalBinSpace 6 w) := by unfold J1 FinLaw.snd; rw [FinLaw.map_comp]; rfl
      rw [hsnd1]
    have hH_Jsum : condH Jsum = shannonH (Ωc.map (evalBinSpace 6 (binRref ((w ++ z) ++ [Nat.xor v u])))) -
        shannonH (Ωc.map (evalBinSpace 6 (binRref (w ++ z)))) := by
      rw [condH_eq_sub]
      have htop : shannonH Jsum = shannonH (Ωc.map (evalBinSpace 6 ((w ++ z) ++ [Nat.xor v u]))) := by
        rw [← shannonH_evalBinSpace_cons]
        exact shannonH_map_eq_of_bij Ωc _ _ (fun xu => (xu.1, eWZ xu.2)) (fun xv => (xv.1, eWZ.symm xv.2))
          (fun x => Prod.ext (evalBinMask_xor ctx.ht v u x).symm (funext fun j => by
            dsimp only [eWZ, Equiv.coe_fn_mk, evalBinSpace]; split_ifs with hlt
            · simp [List.getElem_append_left hlt]
            · simp [List.getElem_append_right (by omega : w.length ≤ j.1)]))
          (fun x => Prod.ext (evalBinMask_xor ctx.ht v u x) (Prod.ext
            (funext fun j => by dsimp only [eWZ, Equiv.coe_fn_symm_mk, evalBinSpace]; simp [List.getElem_append_left j.2])
            (funext fun j => by dsimp only [eWZ, Equiv.coe_fn_symm_mk, evalBinSpace]; simp [List.getElem_append_right (Nat.le_add_right w.length j.1)])))
      have hbot : shannonH Jsum.snd = shannonH (Ωc.map (evalBinSpace 6 (w ++ z))) := by
        have hsnd_map : Jsum.snd = Ωc.map (fun x => (evalBinSpace 6 w x, evalBinSpace 6 z x)) := by
          unfold Jsum FinLaw.snd; rw [FinLaw.map_comp]; rfl
        rw [hsnd_map]
        exact shannonH_map_eq_of_bij Ωc _ _ eWZ eWZ.symm
          (fun x => funext fun j => by
            dsimp only [eWZ, Equiv.coe_fn_mk, evalBinSpace]; split_ifs with hlt
            · simp [List.getElem_append_left hlt]
            · simp [List.getElem_append_right (by omega : w.length ≤ j.1)])
          (fun x => Prod.ext
            (funext fun j => by dsimp only [eWZ, Equiv.coe_fn_symm_mk, evalBinSpace]; simp [List.getElem_append_left j.2])
            (funext fun j => by dsimp only [eWZ, Equiv.coe_fn_symm_mk, evalBinSpace]; simp [List.getElem_append_right (Nat.le_add_right w.length j.1)]))
      rw [htop, hbot,
          shannonH_evalBinSpace_eq_of_rowSpace_eq ctx.ht Ωc (binRref ((w ++ z) ++ [Nat.xor v u])) ((w ++ z) ++ [Nat.xor v u])
            (binRref_spec 6 _ (fun x hx => by rcases List.mem_append.mp hx with h | h; exact hwz_lt x h; simp at h; subst h; exact hvu_lt)).2,
          shannonH_evalBinSpace_eq_of_rowSpace_eq ctx.ht Ωc (binRref (w ++ z)) (w ++ z) (binRref_spec 6 _ hwz_lt).2]
    rw [hF_Jsum, ← hH_Jsum, ← hH_J1]; exact hadm_sum
  have hcost_diff : ctx.semCost (w ++ z) (Nat.xor v u) - ctx.semCost w v =
      ∑ c : G, ctx.C.p c *
        (ctx.F.condVal ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun x => (evalBinMask 6 (Nat.xor v u) x, evalBinSpace 6 (binRref (w ++ z)) x))) -
         ctx.F.condVal ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun x => (evalBinMask 6 v x, evalBinSpace 6 (binRref w) x)))) := by
    unfold semCost semR semOffset
    have hsub1 : ∀ a b : ℝ, a + b - b = a := fun _ _ => by ring
    simp_rw [hsub1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun c _ => by ring)
  have hoff_diff : ctx.semOffset (w ++ z) (Nat.xor v u) - ctx.semOffset w v =
      ∑ c : G, ctx.C.p c *
        ((shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 (binRref ((w ++ z) ++ [Nat.xor v u])))) -
          shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 (binRref (w ++ z))))) -
         (shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 (binRref (w ++ [v])))) -
          shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 (binRref w))))) := by
    unfold semOffset semH; dsimp only
    have hdwz : ((binRref ((w ++ z) ++ [Nat.xor v u])).length : ℝ) = ((binRref (w ++ z)).length : ℝ) + 1 := by exact_mod_cast hdim_wz
    have hdw : ((binRref (w ++ [v])).length : ℝ) = ((binRref w).length : ℝ) + 1 := by exact_mod_cast hdim_w
    rw [hdwz, hdw]
    simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
  rw [hcost_diff, hoff_diff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun c _ => ?_))
  rw [abs_mul, abs_of_nonneg (ctx.C.nonneg c)]
  exact mul_le_mul_of_nonneg_left (hper c) (ctx.C.nonneg c)

/-- `.mix` inequality (ensemble rule at `p = 1`, `b = 11/2`, with `n = binBitLen (binSupport pw ||| pv) ≤ 3`):
    `semCost w v - goalVal + (11/2) * (semOffset (pw ++ pw <<< n) (pv ^^^ (pv <<< n)) - semOffset w v) ≥ 0`. -/
lemma bin_mix_ineq (w0 : List ℕ) (v : ℕ) (hw : ∀ x ∈ w0, x < 64) (hv : v < 64)
    (pw : List ℕ) (pv : ℕ) (hpost : binPosterior w0 v = some (pw, pv))
    (hn3 : binBitLen (binSupport pw ||| pv) ≤ 3) :
    let n := binBitLen (binSupport pw ||| pv)
    let q := pw ++ pw.map (· <<< n)
    let qv := Nat.xor pv (pv <<< n)
    0 ≤ ctx.semR w0 v - (13 / 2 : ℝ) * ctx.semOffset w0 v +
        (11 / 2 : ℝ) * ctx.semOffset q qv - ctx.goalVal := by
  intro n q qv
  obtain ⟨hpw_lt, hpv_lt, hR_eq⟩ := ctx.semR_eq_posterior w0 v hw hv pw pv hpost
  -- Also offset(w0, v) = offset(pw, pv) (from the same independent-block drop as in semR_eq_posterior)!
  -- Wait: notice in bin_mix_ineq, semR w0 v - semOffset w0 v = semCost w0 v!
  -- And semOffset w0 v = semOffset pw pv! Let's prove semOffset w0 v = semOffset pw pv directly from hR_eq + F equality, OR even simpler:
  -- Prove directly using ctx.hdiff on the conditional law J_c := (v·Z | w·Z) for each c!
  -- Wait: the independent shifted copy (pw <<< n, pv <<< n) is an independent copy of (pw, pv),
  -- whose offset is E_{u, u'} [H(P_{c, u} + P_{c, u'})] - h_0, so offset(q, qv) - offset(pw, pv) = E_{u, u'} [ruzsaDiff P_{c,u} P_{c,u'}]!
  have hsup_lt : (binSupport pw ||| pv) < 2 ^ n := binBitLen_ge_of_lt _ (by
    have h1 := binSupport_lt_two_pow 6 pw hpw_lt
    have h2 : binSupport pw ||| pv < 2 ^ 6 := Nat.or_lt_two_pow h1 hpv_lt
    omega)
  have hpw_ltn : ∀ x ∈ pw, x < 2 ^ n := by
    intro x hx; by_contra hge; push Not at hge
    have hx_pos : 0 < x := by omega
    have hlg : n ≤ Nat.log2 x := (Nat.le_log2 (Nat.ne_of_gt hx_pos)).mpr hge
    have htb : (binSupport pw ||| pv).testBit (Nat.log2 x) = true := by
      rw [Nat.testBit_or, binSupport_testBit_of_mem pw x hx _ (Nat.testBit_log2 (Nat.ne_of_gt hx_pos))]; rfl
    have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hsup_lt (Nat.pow_le_pow_right (by norm_num) hlg))
    simp [htb] at this
  have hpv_ltn : pv < 2 ^ n := by
    by_contra hge; push Not at hge
    have hv_pos : 0 < pv := by omega
    have hlg : n ≤ Nat.log2 pv := (Nat.le_log2 (Nat.ne_of_gt hv_pos)).mpr hge
    have htb : (binSupport pw ||| pv).testBit (Nat.log2 pv) = true := by
      rw [Nat.testBit_or, Nat.testBit_log2 (Nat.ne_of_gt hv_pos), Bool.or_true]
    have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hsup_lt (Nat.pow_le_pow_right (by norm_num) hlg))
    simp [htb] at this
  have hpv_pos : 0 < pv := by
    unfold binPosterior at hpost
    dsimp only at hpost
    split_ifs at hpost with h0
    simp only [Option.some.injEq, Prod.mk.injEq] at hpost
    have : binRem v (binRref w0) ≠ 0 := by simpa using h0
    omega
  have hsh_lt : ∀ x, x < 2 ^ n → x <<< n < 64 := fun x hx => by
    rw [Nat.shiftLeft_eq]
    have h2n : 2 ^ n * 2 ^ n ≤ 64 := by
      rw [← pow_add]
      calc 2 ^ (n + n) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 64 := by norm_num
    nlinarith
  have hpw_sh_lt : ∀ x ∈ pw.map (· <<< n), x < 64 := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact hsh_lt x (hpw_ltn x hx)
  have hq_lt : ∀ x ∈ q, x < 64 := fun x hx => by
    rcases List.mem_append.mp hx with h | h; exact hpw_lt x h; exact hpw_sh_lt x h
  have hqv_lt : qv < 64 := natXor_lt_64 hpv_lt (hsh_lt pv hpv_ltn)
  -- Disjointness of (pw ++ [pv]) and (pw.map (· <<< n) ++ [pv <<< n])!
  have hdisj_copy : (binSupport (pw ++ [pv]) &&& binSupport (pw.map (· <<< n) ++ [pv <<< n])) = 0 := by
    have hlo : ∀ x ∈ pw ++ [pv], x < 2 ^ n := fun x hx => by
      rcases List.mem_append.mp hx with h | h; exact hpw_ltn x h; simp at h; subst h; exact hpv_ltn
    have hsup1 : binSupport (pw ++ [pv]) < 2 ^ n := binSupport_lt_two_pow n _ hlo
    have hsup2_lo : ∀ k < n, (binSupport (pw.map (· <<< n) ++ [pv <<< n])).testBit k = false := by
      intro k hk
      have hfl : ∀ (l : List ℕ) (acc : ℕ), acc.testBit k = false →
          (∀ y ∈ l, y.testBit k = false) → (l.foldl (· ||| ·) acc).testBit k = false := by
        intro l; induction l with
        | nil => intro acc ha _; exact ha
        | cons y ys ih => intro acc ha hall; simp only [List.foldl_cons]; exact ih _ (by rw [Nat.testBit_or, ha, hall y (List.mem_cons_self ..)]; rfl) (fun z hz => hall z (List.mem_cons_of_mem _ hz))
      refine hfl _ 0 (Nat.zero_testBit k) (fun y hy => ?_)
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hy
      rcases hy with ⟨x, _, rfl⟩ | rfl
      · rw [Nat.testBit_shiftLeft]; simp [show ¬(n ≤ k) by omega]
      · rw [Nat.testBit_shiftLeft]; simp [show ¬(n ≤ k) by omega]
    apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hk : k < n
    · rw [hsup2_lo k hk, Bool.and_false]
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hsup1 (Nat.pow_le_pow_right (by norm_num) (by omega))), Bool.false_and]
  -- Offset(w0, v) = Offset(pw, pv):
  have hoff_post : ctx.semOffset w0 v = ctx.semOffset pw pv := by
    -- Extract directly from semR_eq_posterior's proof: both semR and semCost agree on (w0, v) and (pw, pv)!
    -- Actually prove directly by noting semOffset is the entropy part of semR:
    -- Wait: let's prove semOffset w0 v = semOffset pw pv via the exact same block split!
    -- Even faster: apply semR_eq_posterior to the ZERO penalty F0 (val := fun _ => 0)!
    let F0 : AdmissiblePenalty G := ⟨fun _ => 0, fun _ _ => rfl, fun J => by simp [mutInfo_nonneg J]⟩
    let ctx0 : BinCtx G inner :=
      { ht := ctx.ht, F := F0, C := ctx.C, P := ctx.P, hinv := ctx.hinv,
        hdiff := fun _ _ _ W Q => by
          have h0 : penMinSubgroup F0 = 0 := by
            apply le_antisymm
            · exact penMinSubgroup_le F0 ⊥
            · obtain ⟨H, hH⟩ := exists_penMinSubgroup F0; rw [← hH]
          rw [h0]
          have hd : 0 ≤ ∑ i, ∑ j, W.p i * W.p j * ruzsaDiff (Q i) (Q j) :=
            Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
              mul_nonneg (mul_nonneg (W.nonneg i) (W.nonneg j)) (ruzsaDiff_nonneg _ _)))
          simp only [F0, mul_zero, Finset.sum_const_zero, zero_add]; linarith
        hcyc := fun idx a80 b80 hcurve ω _ Ω A B D hsum => by
          have h0 : penMinSubgroup F0 = 0 := by
            apply le_antisymm
            · exact penMinSubgroup_le F0 ⊥
            · obtain ⟨H, hH⟩ := exists_penMinSubgroup F0; rw [← hH]
          have ha0 : (0 : ℝ) ≤ (a80 : ℝ) / 80 := by
            unfold binCurve80 at hcurve; rcases idx with _ | _ | _ | idx <;> simp at hcurve
            · rcases hcurve with ⟨rfl, rfl⟩; norm_num
            · rcases hcurve with ⟨rfl, rfl⟩; norm_num
            · rcases hcurve with ⟨rfl, rfl⟩; norm_num
          have hb0 : (0 : ℝ) ≤ (b80 : ℝ) / 80 := by
            unfold binCurve80 at hcurve; rcases idx with _ | _ | _ | idx <;> simp at hcurve
            · rcases hcurve with ⟨rfl, rfl⟩; norm_num
            · rcases hcurve with ⟨rfl, rfl⟩; norm_num
            · rcases hcurve with ⟨rfl, rfl⟩; norm_num
          rw [h0]; simp only [AdmissiblePenalty.condVal, F0, mul_zero, Finset.sum_const_zero, sub_self]
          exact add_nonneg (mul_nonneg ha0 (mutInfo_nonneg _))
            (mul_nonneg hb0 (add_nonneg (mutInfo_nonneg _) (mutInfo_nonneg _))) }
    have h0eq := (ctx0.semR_eq_posterior w0 v hw hv pw pv hpost).2.2
    simpa [semR, semOffset, semH, h0, AdmissiblePenalty.condVal, F0, ctx0] using h0eq
  -- Show (pw, pv) and (pw.map (· <<< n), pv <<< n) have identical joint law (via coordinate shift permutation!)
  have hsh_equiv : ∃ e : Fin 6 ≃ Fin 6, ∀ x < 2 ^ n, ∀ w1 : Fin 6 → G,
      evalBinMask 6 (x <<< n) w1 = evalBinMask 6 x (w1 ∘ e) := by
    let e : Fin 6 ≃ Fin 6 :=
      { toFun := fun i => if h : i.1 < n then ⟨i.1 + n, by omega⟩
          else if h2 : i.1 < 2 * n then ⟨i.1 - n, by omega⟩ else i
        invFun := fun i => if h : i.1 < n then ⟨i.1 + n, by omega⟩
          else if h2 : i.1 < 2 * n then ⟨i.1 - n, by omega⟩ else i
        left_inv := fun i => by
          ext; dsimp only
          by_cases h1 : i.1 < n
          · simp [h1, show ¬(i.1 + n < n) by omega, show i.1 + n < 2 * n by omega]
          · by_cases h2 : i.1 < 2 * n
            · simp [h1, h2, show i.1 - n < n by omega]; omega
            · simp [h1, h2]
        right_inv := fun i => by
          ext; dsimp only
          by_cases h1 : i.1 < n
          · simp [h1, show ¬(i.1 + n < n) by omega, show i.1 + n < 2 * n by omega]
          · by_cases h2 : i.1 < 2 * n
            · simp [h1, h2, show i.1 - n < n by omega]; omega
            · simp [h1, h2] }
    refine ⟨e, fun x hx w1 => ?_⟩
    simp only [evalBinMask, evalBinVec, Function.comp_apply]
    refine (Fintype.sum_equiv e _ _ (fun i => ?_)).symm
    have hbit : (x <<< n).testBit (e i).1 = x.testBit i.1 := by
      rw [Nat.testBit_shiftLeft]
      dsimp only [e, Equiv.coe_fn_mk]; split_ifs with h1 h2
      · simp [show n ≤ i.1 + n by omega]
      · have hlt_i : x.testBit i.1 = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
        simp [hlt_i, show ¬(n ≤ i.1 - n) by omega]
      · have hlt_i : x.testBit i.1 = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
        have hlt_sub : x.testBit (i.1 - n) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
        simp [hlt_i, hlt_sub]
    have hbv : binVec 6 (x <<< n) (e i) = binVec 6 x i := by simp only [binVec, hbit]
    rw [hbv]
  obtain ⟨eSh, heSh⟩ := hsh_equiv
  -- Show pv ∉ binRowSpace 6 pw and qv ∉ binRowSpace 6 q so both offset dimension diffs equal 1!
  have hpv_not : binVec 6 pv ∉ binRowSpace 6 pw := by
    unfold binPosterior at hpost
    dsimp only at hpost
    split_ifs at hpost with h0
    simp only [Option.some.injEq, Prod.mk.injEq] at hpost
    rcases hpost with ⟨hpw_eq, hpv_eq⟩
    intro hm
    have hle : binRowSpace 6 pw ≤ binRowSpace 6 (binRref w0) :=
      binRowSpace_mono (fun x hx => by
        rw [← hpw_eq] at hx
        exact binRowSpace_subset_of_mem (List.mem_filter.mp hx).1)
    have hrem_mem : binVec 6 (binRem v (binRref w0)) ∈ binRowSpace 6 (binRref w0) := by
      rw [hpv_eq]; exact hle hm
    have hrw := (binRref_spec 6 w0 hw).1
    have hrem_lt := (binRem_spec 6 (binRref w0) v hrw hv).1
    have hrem_zeros := (binRem_spec 6 (binRref w0) v hrw hv).2.2
    have h0' := (binRem_eq_zero_iff 6 (binRref w0) hrw (binRem v (binRref w0)) hrem_lt).mpr hrem_mem
    -- binRem of something already reduced is itself!
    have hrem_id : ∀ (a : List ℕ) (x : ℕ), (∀ u ∈ a, x.testBit (Nat.log2 u) = false) →
        (∀ u ∈ a, 0 < u) → binRem x a = x := by
      intro a; induction a with
      | nil => intro x _ _; rfl
      | cons u rest ih =>
        intro x hz hpos; simp only [binRem]
        have hnot_lt : ¬(Nat.xor x u < x) := by
          rw [xor_lt_iff_testBit_log2 x u (Nat.ne_of_gt (hpos u (List.mem_cons_self ..)))]
          simp [hz u (List.mem_cons_self ..)]
        simp only [hnot_lt, ↓reduceIte]
        exact ih x (fun y hy => hz y (List.mem_cons_of_mem _ hy)) (fun y hy => hpos y (List.mem_cons_of_mem _ hy))
    rw [hrem_id (binRref w0) _ hrem_zeros (fun u hu => (hrw.1 u hu).1)] at h0'
    exact (by simpa using h0 : binRem v (binRref w0) ≠ 0) h0'
  have hqv_not : binVec 6 qv ∉ binRowSpace 6 q := by
    intro hm
    rw [binRowSpace_append, Submodule.mem_sup] at hm
    obtain ⟨a1, ha1, a2, ha2, hsum⟩ := hm
    have h1 : binVec 6 pv + a1 ∈ binRowSpace 6 (pw ++ [pv]) :=
      Submodule.add_mem _ (binRowSpace_subset_of_mem (by simp))
        ((binRowSpace_mono (fun x hx => binRowSpace_subset_of_mem (List.mem_append_left _ hx))) ha1)
    have h2 : binVec 6 (pv <<< n) + a2 ∈ binRowSpace 6 (pw.map (· <<< n) ++ [pv <<< n]) :=
      Submodule.add_mem _ (binRowSpace_subset_of_mem (by simp))
        ((binRowSpace_mono (fun x hx => binRowSpace_subset_of_mem (List.mem_append_left _ hx))) ha2)
    have hsum0 : (binVec 6 pv + a1) + (binVec 6 (pv <<< n) + a2) = 0 := by
      rw [binVec_xor] at hsum; ext i; have hi := congrFun hsum i
      simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢
      exact zmod2_four_sum hi
    have hzero1 : binVec 6 pv + a1 = 0 := by
      have hzero_out : ∀ (l : List ℕ) (x : Fin 6 → ZMod 2), x ∈ binRowSpace 6 l →
          ∀ i : Fin 6, (binSupport l).testBit i.1 = false → x i = 0 := by
        intro l x hx i hi0
        refine Submodule.span_induction ?_ rfl (fun _ _ _ _ ha hb => by simp [ha, hb])
          (fun _ _ _ ha => by simp [ha]) hx
        rintro _ ⟨y, hy, rfl⟩
        have hy0 : y.testBit i.1 = false := by
          by_contra ht; have ht' : y.testBit i.1 = true := by cases h : y.testBit i.1 <;> simp_all
          have := binSupport_testBit_of_mem l y hy i.1 ht'; simp [hi0] at this
        simp [binVec, hy0]
      ext i
      by_cases hbi : (binSupport (pw ++ [pv])).testBit i.1 = true
      · have hb2 : (binSupport (pw.map (· <<< n) ++ [pv <<< n])).testBit i.1 = false := by
          have := congrArg (fun m => m.testBit i.1) hdisj_copy
          rw [Nat.testBit_and, hbi, Bool.true_and, Nat.zero_testBit] at this; exact this
        have h2i := hzero_out _ _ h2 i hb2
        have hsi := congrFun hsum0 i; simp only [Pi.add_apply, Pi.zero_apply, h2i, add_zero] at hsi; exact hsi
      · have hbi0 : (binSupport (pw ++ [pv])).testBit i.1 = false := by cases h : (binSupport (pw ++ [pv])).testBit i.1 <;> simp_all
        exact hzero_out _ _ h1 i hbi0
    have hpv_eq : binVec 6 pv = a1 := by
      ext i; have hi := congrFun hzero1 i; simp only [Pi.add_apply, Pi.zero_apply] at hi
      exact zmod2_eq_of_add_eq_zero hi
    exact hpv_not (hpv_eq ▸ ha1)
  have hdim_add1 : ∀ (a : List ℕ) (x0 : ℕ), (∀ y ∈ a, y < 64) → x0 < 64 → binVec 6 x0 ∉ binRowSpace 6 a →
      (binRref (a ++ [x0])).length = (binRref a).length + 1 := by
    intro a x0 ha hx0 hnot
    obtain ⟨hrau, hspau⟩ := binRref_spec 6 (a ++ [x0]) (fun y hy => by rcases List.mem_append.mp hy with h | h; exact ha y h; simp at h; subst h; exact hx0)
    obtain ⟨hra, hspa⟩ := binRref_spec 6 a ha
    rw [← isBinRref_finrank 6 _ hrau, ← isBinRref_finrank 6 _ hra, hspau, hspa, binRowSpace_append]
    have hsp_u : binRowSpace 6 [x0] = Submodule.span (ZMod 2) {binVec 6 x0} := by unfold binRowSpace; congr 1; ext v0; simp
    rw [hsp_u]
    have hdj : Disjoint (binRowSpace 6 a) (Submodule.span (ZMod 2) {binVec 6 x0}) := by
      rw [Submodule.disjoint_def]; intro v0 hv1 hv2
      rw [Submodule.mem_span_singleton] at hv2; obtain ⟨c, rfl⟩ := hv2
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · simp
      · rw [one_smul] at hv1; exact (hnot hv1).elim
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (binRowSpace 6 a) (Submodule.span (ZMod 2) {binVec 6 x0})
    have hx_ne : binVec 6 x0 ≠ 0 := fun h0 => hnot (h0 ▸ Submodule.zero_mem _)
    rw [hdj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hx_ne] at hmod
    exact hmod
  have hdim_pw := hdim_add1 pw pv hpw_lt hpv_lt hpv_not
  have hdim_q := hdim_add1 q qv hq_lt hqv_lt hqv_not
  -- Fiberwise on c: apply ctx.hdiff to W := J1.snd and Q u := J1.condSnd u!
  have hper : ∀ c : G,
      penMinSubgroup ctx.F ≤
        ctx.F.condVal ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun x => (evalBinMask 6 pv x, evalBinSpace 6 (binRref pw) x))) +
        (11 / 2 : ℝ) *
          ((shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 (binRref (q ++ [qv])))) -
            shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 (binRref q)))) -
           (shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 (binRref (pw ++ [pv])))) -
            shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 (binRref pw))))) := by
    classical
    intro c
    let Ωc := FinLaw.pi (fun _ : Fin 6 => ctx.P c)
    rw [ctx.condVal_evalBinSpace_eq_of_rowSpace_eq (ctx.P c) pv (binRref pw) pw (binRref_spec 6 pw hpw_lt).2]
    let J1 : FinLaw (G × (Fin pw.length → G)) := Ωc.map (fun x => (evalBinMask 6 pv x, evalBinSpace 6 pw x))
    let J2 : FinLaw (G × (Fin (pw.map (· <<< n)).length → G)) :=
      Ωc.map (fun x => (evalBinMask 6 (pv <<< n) x, evalBinSpace 6 (pw.map (· <<< n)) x))
    -- Show J2 = J1.map (fun xu => (xu.1, eqCast xu.2)) via eSh!
    let eqCast : (Fin pw.length → G) ≃ (Fin (pw.map (· <<< n)).length → G) :=
      Equiv.piCongrLeft' (fun _ => G) (finCongr (List.length_map _).symm)
    have hpi_sh : Ωc.map (fun w1 : Fin 6 → G => w1 ∘ eSh) = Ωc := by
      let ePi : (Fin 6 → G) ≃ (Fin 6 → G) := Equiv.piCongrLeft' (fun _ => G) eSh.symm
      have hfn : (fun w1 : Fin 6 → G => w1 ∘ eSh) = ePi := funext fun _ => funext fun _ => rfl
      rw [hfn]; ext w1; rw [FinLaw.map_p_of_equiv, FinLaw.pi_p, FinLaw.pi_p]
      exact Fintype.prod_equiv eSh.symm _ _ (fun i => by simp [ePi])
    have hJ2_eq : J2 = J1.map (fun xu => (xu.1, eqCast xu.2)) := by
      unfold J2 J1
      conv_rhs => rw [← hpi_sh, FinLaw.map_comp]
      rw [FinLaw.map_comp]; congr 1; funext w1
      refine Prod.ext (heSh pv hpv_ltn w1) (funext fun j => ?_)
      simp only [eqCast, Equiv.piCongrLeft'_apply, evalBinSpace, Function.comp_apply, List.get_eq_getElem, List.getElem_map]
      exact heSh _ (hpw_ltn _ (List.getElem_mem _)) w1
    -- Independence of J1 and J2 via hdisj_copy!
    have hind := iid6_indep_disjoint (ctx.P c) (pw ++ [pv]) (pw.map (· <<< n) ++ [pv <<< n]) hdisj_copy
    let φ1 : (Fin (pw ++ [pv]).length → G) → G × (Fin pw.length → G) :=
      fun a => (a ⟨pw.length, by simp⟩, fun j => a ⟨j.1, by simp⟩)
    let φ2 : (Fin (pw.map (· <<< n) ++ [pv <<< n]).length → G) → G × (Fin (pw.map (· <<< n)).length → G) :=
      fun a => (a ⟨(pw.map (· <<< n)).length, by simp⟩, fun j => a ⟨j.1, by rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt j.2⟩)
    have hJoint : Ωc.map (fun x => ((evalBinMask 6 pv x, evalBinSpace 6 pw x),
          (evalBinMask 6 (pv <<< n) x, evalBinSpace 6 (pw.map (· <<< n)) x))) = J1.prod J2 := by
      have hφ1 : ∀ x, φ1 (evalBinSpace 6 (pw ++ [pv]) x) = (evalBinMask 6 pv x, evalBinSpace 6 pw x) := fun x =>
        Prod.ext (by simp [φ1, evalBinSpace]) (funext fun j => by simp [φ1, evalBinSpace, List.getElem_append_left j.2])
      have hφ2 : ∀ x, φ2 (evalBinSpace 6 (pw.map (· <<< n) ++ [pv <<< n]) x) =
          (evalBinMask 6 (pv <<< n) x, evalBinSpace 6 (pw.map (· <<< n)) x) := fun x =>
        Prod.ext (by simp [φ2, evalBinSpace]) (funext fun j => by simp [φ2, evalBinSpace, List.getElem_append_left j.2])
      have hL : Ωc.map (fun x => ((evalBinMask 6 pv x, evalBinSpace 6 pw x),
            (evalBinMask 6 (pv <<< n) x, evalBinSpace 6 (pw.map (· <<< n)) x))) =
          (Ωc.map (fun x => (evalBinSpace 6 (pw ++ [pv]) x, evalBinSpace 6 (pw.map (· <<< n) ++ [pv <<< n]) x))).map
            (fun ab => (φ1 ab.1, φ2 ab.2)) := by
        rw [FinLaw.map_comp]; congr 1; funext x; exact Prod.ext (hφ1 x).symm (hφ2 x).symm
      have h1 : J1 = (Ωc.map (evalBinSpace 6 (pw ++ [pv]))).map φ1 := by unfold J1; rw [FinLaw.map_comp]; congr 1; funext x; exact (hφ1 x).symm
      have h2 : J2 = (Ωc.map (evalBinSpace 6 (pw.map (· <<< n) ++ [pv <<< n]))).map φ2 := by unfold J2; rw [FinLaw.map_comp]; congr 1; funext x; exact (hφ2 x).symm
      rw [hL, hind, h1, h2]
      ext ⟨p1, p2⟩; rw [FinLaw.prod_p, FinLaw.map_p, FinLaw.map_p, FinLaw.map_p, Finset.sum_mul]
      simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
      have hf : Finset.univ.filter (fun ab => (φ1 ab.1, φ2 ab.2) = (p1, p2)) =
          (Finset.univ.filter (fun a => φ1 a = p1)) ×ˢ (Finset.univ.filter (fun b => φ2 b = p2)) := by
        ext ⟨a, b⟩; simp [Prod.mk.injEq]
      rw [hf]; exact Finset.sum_congr rfl (fun ab _ => FinLaw.prod_p _ _ ab)
    -- Therefore condH (Jsum) - condH (J1) = ∑ u₁, ∑ u₂, J1.snd.p u₁ * J1.snd.p u₂ * ruzsaDiff (J1.condSnd u₁) (J1.condSnd u₂)!
    let Jsum : FinLaw (G × ((Fin pw.length → G) × (Fin pw.length → G))) :=
      (J1.prod J1).map (fun pq => (pq.1.1 + pq.2.1, (pq.1.2, pq.2.2)))
    have hJs_snd : Jsum.snd = J1.snd.prod J1.snd := by
      ext ⟨u1, u2⟩; rw [FinLaw.prod_p]; conv_rhs => rw [FinLaw.snd_p, FinLaw.snd_p]
      change (((J1.prod J1).map (fun pq => (pq.1.1 + pq.2.1, (pq.1.2, pq.2.2)))).map Prod.snd).p (u1, u2) = _
      rw [FinLaw.map_comp, FinLaw.map_p, Finset.sum_mul]
      simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
      have hf : Finset.univ.filter (fun pq : (G × (Fin pw.length → G)) × (G × (Fin pw.length → G)) =>
          (pq.1.2, pq.2.2) = (u1, u2)) =
          (Finset.univ ×ˢ Finset.univ).image (fun xy : G × G => ((xy.1, u1), (xy.2, u2))) := by
        ext ⟨⟨x1, a1⟩, ⟨x2, a2⟩⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_image, Finset.mem_product]
        exact ⟨fun ⟨h1, h2⟩ => ⟨(x1, x2), ⟨⟨rfl, h1.symm⟩, ⟨rfl, h2.symm⟩⟩⟩,
               fun ⟨⟨x1', x2'⟩, heq⟩ => ⟨heq.1.2.symm, heq.2.2.symm⟩⟩
      dsimp only [Function.comp_apply]
      rw [hf, Finset.sum_image (fun ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h => by simp at h; exact Prod.ext h.1 h.2)]
      exact Finset.sum_congr rfl (fun xy _ => FinLaw.prod_p J1 J1 _)
    have hJs_cond : ∀ u1 u2, 0 < J1.snd.p u1 → 0 < J1.snd.p u2 →
        Jsum.condSnd (u1, u2) = (J1.condSnd u1).convSub (J1.condSnd u2) := by
      intro u1 u2 h1 h2
      have hpos : 0 < Jsum.snd.p (u1, u2) := by rw [hJs_snd, FinLaw.prod_p]; exact mul_pos h1 h2
      ext g; rw [Jsum.condSnd_p_of_pos hpos, hJs_snd, FinLaw.prod_p]
      have hconv_eq : (J1.condSnd u1).convSub (J1.condSnd u2) = (J1.condSnd u1).convAdd (J1.condSnd u2) := by
        unfold FinLaw.convSub FinLaw.convAdd; congr 1; funext ⟨x, y⟩; exact two_torsion_sub ctx.ht x y
      rw [hconv_eq]; unfold FinLaw.convAdd
      have hJp : Jsum.p (g, (u1, u2)) = ∑ x1 : G, ∑ x2 : G, if x1 + x2 = g then J1.p (x1, u1) * J1.p (x2, u2) else 0 := by
        unfold Jsum; rw [FinLaw.map_p]
        have hf : Finset.univ.filter (fun pq : (G × (Fin pw.length → G)) × (G × (Fin pw.length → G)) =>
            (pq.1.1 + pq.2.1, (pq.1.2, pq.2.2)) = (g, (u1, u2))) =
            ((Finset.univ ×ˢ Finset.univ).filter (fun xy : G × G => xy.1 + xy.2 = g)).image
              (fun xy => ((xy.1, u1), (xy.2, u2))) := by
          ext ⟨⟨x1, a1⟩, ⟨x2, a2⟩⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_image, Finset.mem_product]
          exact ⟨fun ⟨hadd, ha1, ha2⟩ => ⟨(x1, x2), hadd, ⟨⟨rfl, ha1.symm⟩, ⟨rfl, ha2.symm⟩⟩⟩,
                 fun ⟨⟨x1', x2'⟩, hadd, heq⟩ => by rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; exact ⟨hadd, rfl, rfl⟩⟩
        rw [hf, Finset.sum_image (fun ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h => by simp at h; exact Prod.ext h.1 h.2)]
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => ?_))
        split_ifs
        · exact FinLaw.prod_p J1 J1 _
        · rfl
      rw [hJp]
      have hconv : (((J1.condSnd u1).prod (J1.condSnd u2)).map (fun p0 : G × G => p0.1 + p0.2)).p g =
          ∑ x1 : G, ∑ x2 : G, if x1 + x2 = g then (J1.condSnd u1).p x1 * (J1.condSnd u2).p x2 else 0 := by
        rw [FinLaw.map_p, Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => ?_))
        split_ifs
        · exact FinLaw.prod_p _ _ _
        · rfl
      rw [hconv, Finset.sum_div]
      refine Finset.sum_congr rfl (fun x1 _ => ?_); rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun x2 _ => ?_); split_ifs
      · rw [J1.condSnd_p_of_pos h1, J1.condSnd_p_of_pos h2, div_mul_div_comm]
      · simp
    have hruzsa_avg : ∑ u1, ∑ u2, J1.snd.p u1 * J1.snd.p u2 * ruzsaDiff (J1.condSnd u1) (J1.condSnd u2) =
        condH Jsum - condH J1 := by
      unfold ruzsaDiff
      have hsplit : ∀ u1 u2,
          J1.snd.p u1 * J1.snd.p u2 * (shannonH ((J1.condSnd u1).convSub (J1.condSnd u2)) -
            (shannonH (J1.condSnd u1) + shannonH (J1.condSnd u2)) / 2) =
          J1.snd.p u1 * J1.snd.p u2 * shannonH ((J1.condSnd u1).convSub (J1.condSnd u2)) -
          (1 / 2) * (J1.snd.p u2 * (J1.snd.p u1 * shannonH (J1.condSnd u1))) -
          (1 / 2) * (J1.snd.p u1 * (J1.snd.p u2 * shannonH (J1.condSnd u2))) := fun _ _ => by ring
      simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hA : ∑ u1, ∑ u2, J1.snd.p u1 * J1.snd.p u2 * shannonH ((J1.condSnd u1).convSub (J1.condSnd u2)) = condH Jsum := by
        unfold condH; rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun u1 _ => Finset.sum_congr rfl (fun u2 _ => ?_))
        rw [hJs_snd, FinLaw.prod_p]
        rcases eq_or_lt_of_le (J1.snd.nonneg u1) with h0 | h1; · simp [← h0]
        rcases eq_or_lt_of_le (J1.snd.nonneg u2) with h0 | h2; · simp [← h0]
        rw [hJs_cond u1 u2 h1 h2]
      have hB : ∑ u1, ∑ u2, J1.snd.p u2 * (J1.snd.p u1 * shannonH (J1.condSnd u1)) = condH J1 := by
        simp_rw [← Finset.sum_mul, J1.snd.sum_eq_one, one_mul]; rfl
      have hC : ∑ u1, J1.snd.p u1 * ∑ u2, J1.snd.p u2 * shannonH (J1.condSnd u2) = condH J1 := by
        rw [← Finset.sum_mul, J1.snd.sum_eq_one, one_mul]; rfl
      rw [hA, hB, hC]; ring
    -- Relate condH Jsum to H(q ++ [qv]) - H(q) via hJoint + hJ2_eq!
    have hcondH_Jsum : condH Jsum =
        shannonH (Ωc.map (evalBinSpace 6 (binRref (q ++ [qv])))) -
        shannonH (Ωc.map (evalBinSpace 6 (binRref q))) := by
      have hJsum_map : Jsum.map (fun xu => (xu.1, (xu.2.1, eqCast xu.2.2))) =
          Ωc.map (fun x => (evalBinMask 6 qv x, (evalBinSpace 6 pw x, evalBinSpace 6 (pw.map (· <<< n)) x))) := by
        have hprod_map : (J1.prod J1).map (fun pq => (pq.1, (pq.2.1, eqCast pq.2.2))) = J1.prod J2 := by
          rw [hJ2_eq]; ext ⟨p1, p2⟩
          rw [FinLaw.prod_p]
          conv_lhs => rw [FinLaw.map_p]
          conv_rhs => arg 2; rw [FinLaw.map_p]
          rw [Finset.mul_sum]
          have hf : Finset.univ.filter (fun pq : (G × (Fin pw.length → G)) × (G × (Fin pw.length → G)) =>
              (pq.1, (pq.2.1, eqCast pq.2.2)) = (p1, p2)) =
              (Finset.univ.filter (fun a : G × (Fin pw.length → G) => (a.1, eqCast a.2) = p2)).image (fun a => (p1, a)) := by
            ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_image]
            exact ⟨fun ⟨h1, h2⟩ => ⟨b, h2, ⟨h1.symm, rfl⟩⟩, fun ⟨b', h2, heq⟩ => by rcases heq with ⟨rfl, rfl⟩; exact ⟨rfl, h2⟩⟩
          rw [hf, Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h)]
          exact Finset.sum_congr rfl (fun a _ => FinLaw.prod_p J1 J1 (p1, a))
        have h1 : Jsum.map (fun xu => (xu.1, (xu.2.1, eqCast xu.2.2))) =
            ((J1.prod J1).map (fun pq => (pq.1, (pq.2.1, eqCast pq.2.2)))).map (fun pq => (pq.1.1 + pq.2.1, (pq.1.2, pq.2.2))) := by
          unfold Jsum; rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
        rw [h1, hprod_map, ← hJoint, FinLaw.map_comp]
        congr 1; funext x; exact Prod.ext (evalBinMask_xor ctx.ht pv (pv <<< n) x).symm rfl
      let eQ : (Fin pw.length → G) × (Fin (pw.map (· <<< n)).length → G) ≃ (Fin q.length → G) :=
        { toFun := fun uv j => if h : j.1 < pw.length then uv.1 ⟨j.1, h⟩
            else uv.2 ⟨j.1 - pw.length, by have := j.2; simp only [q, List.length_append, List.length_map] at this ⊢; omega⟩
          invFun := fun a =>
            (fun j => a ⟨j.1, by simp only [q, List.length_append]; omega⟩,
             fun j => a ⟨pw.length + j.1, by have := j.2; simp only [List.length_map] at this; simp only [q, List.length_append, List.length_map]; omega⟩)
          left_inv := fun ⟨a, b⟩ => Prod.ext (funext fun j => by simp [j.2]) (funext fun j => by simp [show ¬(pw.length + j.1 < pw.length) by omega])
          right_inv := fun a => funext fun j => by
            dsimp only; split_ifs with h
            · rfl
            · have hj : pw.length + (j.1 - pw.length) = j.1 := by omega
              congr 1; exact Fin.ext hj }
      have htop : shannonH Jsum = shannonH (Ωc.map (evalBinSpace 6 (q ++ [qv]))) := by
        have hbij1 : shannonH Jsum = shannonH (Jsum.map (fun xu => (xu.1, (xu.2.1, eqCast xu.2.2)))) :=
          (shannonH_map_eq_self_of_bij Jsum _ (fun xv => (xv.1, (xv.2.1, eqCast.symm xv.2.2)))
            (fun ⟨_, _, _⟩ => by simp)).symm
        rw [hbij1, hJsum_map, ← shannonH_evalBinSpace_cons]
        exact shannonH_map_eq_of_bij Ωc _ _ (fun xu => (xu.1, eQ xu.2)) (fun xv => (xv.1, eQ.symm xv.2))
          (fun x => Prod.ext rfl (funext fun j => by
            dsimp only [eQ, Equiv.coe_fn_mk, evalBinSpace, q]; split_ifs with hlt
            · simp [List.getElem_append_left hlt]
            · simp [List.getElem_append_right (by omega : pw.length ≤ j.1)]))
          (fun x => Prod.ext rfl (Prod.ext
            (funext fun j => by dsimp only [eQ, Equiv.coe_fn_symm_mk, evalBinSpace, q]; simp [List.getElem_append_left j.2])
            (funext fun j => by dsimp only [eQ, Equiv.coe_fn_symm_mk, evalBinSpace, q]; simp [List.getElem_append_right (Nat.le_add_right pw.length j.1)])))
      have hbot : shannonH Jsum.snd = shannonH (Ωc.map (evalBinSpace 6 q)) := by
        have hbij1 : shannonH Jsum.snd = shannonH ((Jsum.map (fun xu => (xu.1, (xu.2.1, eqCast xu.2.2)))).snd) := by
          have hs : (Jsum.map (fun xu => (xu.1, (xu.2.1, eqCast xu.2.2)))).snd = Jsum.snd.map (fun ab => (ab.1, eqCast ab.2)) := by
            unfold FinLaw.snd; rw [FinLaw.map_comp]; symm; rw [FinLaw.map_comp]; rfl
          rw [hs]
          exact (shannonH_map_eq_self_of_bij Jsum.snd _ (fun ab => (ab.1, eqCast.symm ab.2)) (fun ⟨_, _⟩ => by simp)).symm
        rw [hbij1, hJsum_map]
        have hsnd_m : (Ωc.map (fun x => (evalBinMask 6 qv x, (evalBinSpace 6 pw x, evalBinSpace 6 (pw.map (· <<< n)) x)))).snd =
            Ωc.map (fun x => (evalBinSpace 6 pw x, evalBinSpace 6 (pw.map (· <<< n)) x)) := by
          unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
        rw [hsnd_m]
        exact shannonH_map_eq_of_bij Ωc _ _ eQ eQ.symm
          (fun x => funext fun j => by
            dsimp only [eQ, Equiv.coe_fn_mk, evalBinSpace, q]; split_ifs with hlt
            · simp [List.getElem_append_left hlt]
            · simp [List.getElem_append_right (by omega : pw.length ≤ j.1)])
          (fun x => Prod.ext
            (funext fun j => by dsimp only [eQ, Equiv.coe_fn_symm_mk, evalBinSpace, q]; simp [List.getElem_append_left j.2])
            (funext fun j => by dsimp only [eQ, Equiv.coe_fn_symm_mk, evalBinSpace, q]; simp [List.getElem_append_right (Nat.le_add_right pw.length j.1)]))
      rw [condH_eq_sub, htop, hbot,
          shannonH_evalBinSpace_eq_of_rowSpace_eq ctx.ht Ωc (binRref (q ++ [qv])) (q ++ [qv])
            (binRref_spec 6 _ (fun x hx => by rcases List.mem_append.mp hx with h | h; exact hq_lt x h; simp at h; subst h; exact hqv_lt)).2,
          shannonH_evalBinSpace_eq_of_rowSpace_eq ctx.ht Ωc (binRref q) q (binRref_spec 6 _ hq_lt).2]
    have hcondH_J1 : condH J1 = shannonH (Ωc.map (evalBinSpace 6 (binRref (pw ++ [pv])))) -
        shannonH (Ωc.map (evalBinSpace 6 (binRref pw))) := by
      rw [condH_eq_sub, shannonH_evalBinSpace_cons,
          shannonH_evalBinSpace_eq_of_rowSpace_eq ctx.ht Ωc (binRref (pw ++ [pv])) (pw ++ [pv])
            (binRref_spec 6 _ (fun x hx => by rcases List.mem_append.mp hx with h | h; exact hpw_lt x h; simp at h; subst h; exact hpv_lt)).2,
          shannonH_evalBinSpace_eq_of_rowSpace_eq ctx.ht Ωc (binRref pw) pw (binRref_spec 6 _ hpw_lt).2]
      have hsnd1 : J1.snd = Ωc.map (evalBinSpace 6 pw) := by unfold J1 FinLaw.snd; rw [FinLaw.map_comp]; rfl
      rw [hsnd1]
    have hens := ctx.hdiff c J1.snd (fun u => J1.condSnd u)
    rw [hruzsa_avg, hcondH_Jsum, hcondH_J1] at hens
    exact hens
  -- Average hper over c ~ C!
  have havg : penMinSubgroup ctx.F ≤
      (∑ c : G, ctx.C.p c * ctx.F.condVal ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun x => (evalBinMask 6 pv x, evalBinSpace 6 (binRref pw) x)))) +
      (11 / 2 : ℝ) * (ctx.semOffset q qv - ctx.semOffset pw pv) := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun c _ => mul_le_mul_of_nonneg_left (hper c) (ctx.C.nonneg c))
    rw [← Finset.sum_mul, ctx.C.sum_eq_one, one_mul] at hsum
    simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm (ctx.C.p _) (11 / 2 : ℝ), mul_assoc, ← Finset.mul_sum] at hsum
    have hoff_eq : ∑ c : G, ctx.C.p c *
        ((shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 (binRref (q ++ [qv])))) -
          shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 (binRref q)))) -
         (shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 (binRref (pw ++ [pv])))) -
          shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 (binRref pw))))) =
        ctx.semOffset q qv - ctx.semOffset pw pv := by
      have hlen0 : (((binRref (q ++ [qv])).length : ℝ) - ((binRref q).length : ℝ) -
          (((binRref (pw ++ [pv])).length : ℝ) - ((binRref pw).length : ℝ))) * ctx.h0 = 0 := by
        rw [hdim_q, hdim_pw]; push_cast; ring
      unfold semOffset semH; dsimp only; simp_rw [mul_sub, Finset.sum_sub_distrib]; linarith
    rwa [hoff_eq] at hsum
  rw [hR_eq, hoff_post]
  unfold semR goalVal
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  change 0 ≤ _
  have hrew : (∑ c, ctx.C.p c * ctx.F.condVal ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun x => (evalBinMask 6 pv x, evalBinSpace 6 (binRref pw) x))) -
      ∑ c, ctx.C.p c * ctx.F.val (ctx.P c)) + (ctx.semH (pw ++ [pv]) - ctx.semH pw) -
      (13 / 2 : ℝ) * ctx.semOffset pw pv + (11 / 2 : ℝ) * ctx.semOffset q qv -
      (penMinSubgroup ctx.F - ∑ c, ctx.C.p c * ctx.F.val (ctx.P c)) =
      (∑ c, ctx.C.p c * ctx.F.condVal ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun x => (evalBinMask 6 pv x, evalBinSpace 6 (binRref pw) x))) +
       (11 / 2 : ℝ) * (ctx.semOffset q qv - ctx.semOffset pw pv)) - penMinSubgroup ctx.F := by
    unfold semOffset; ring
  linarith

/-! ### Fiberwise conditioning helpers for `.cyc` and `.ucyc` -/

/-- Conditioning a base law `Ω` on `U : α → β` and then pushing forward by `f : α → γ`
    agrees with conditioning `(f, U)` on `U`. -/
lemma condFiber_map {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (Ω : FinLaw α) (U : α → β) (f : α → γ) (u : β) (hu : 0 < (Ω.map U).p u) :
    ((Ω.map (fun z => (z, U z))).condSnd u).map f =
      (Ω.map (fun z => (f z, U z))).condSnd u := by
  classical
  have hsnd1 : (Ω.map (fun z => (z, U z))).snd = Ω.map U := by
    unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
  have hsnd2 : (Ω.map (fun z => (f z, U z))).snd = Ω.map U := by
    unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
  have hu1 : 0 < (Ω.map (fun z => (z, U z))).snd.p u := by rwa [hsnd1]
  have hu2 : 0 < (Ω.map (fun z => (f z, U z))).snd.p u := by rwa [hsnd2]
  ext y
  rw [FinLaw.map_p, (Ω.map (fun z => (f z, U z))).condSnd_p_of_pos hu2, hsnd2]
  have hterm : ∀ z : α, ((Ω.map (fun z => (z, U z))).condSnd u).p z =
      (if U z = u then Ω.p z else 0) / (Ω.map U).p u := by
    intro z
    rw [(Ω.map (fun z => (z, U z))).condSnd_p_of_pos hu1, hsnd1, FinLaw.map_p]
    congr 1
    by_cases hU : U z = u
    · simp only [hU, ↓reduceIte]
      have hfilt : Finset.univ.filter (fun z' : α => (z', U z') = (z, u)) = {z} := by
        ext z'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_singleton]
        exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hU⟩⟩
      rw [hfilt, Finset.sum_singleton]
    · simp only [hU, ↓reduceIte]
      have hfilt : Finset.univ.filter (fun z' : α => (z', U z') = (z, u)) = ∅ := by
        ext z'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, h⟩; exact hU h
      rw [hfilt, Finset.sum_empty]
  simp_rw [hterm, ← Finset.sum_div]
  congr 1
  rw [FinLaw.map_p, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  by_cases hf : f z = y <;> by_cases hU : U z = u <;> simp [hf, hU]

/-- Average entropy of `f` on the conditional fibers `(Ω | U = u)` equals `H(f, U) - H(U)`. -/
lemma condFiber_avg_shannonH {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (Ω : FinLaw α) (U : α → β) (f : α → γ) :
    ∑ u : β, (Ω.map U).p u * shannonH (((Ω.map (fun z => (z, U z))).condSnd u).map f) =
      shannonH (Ω.map (fun z => (f z, U z))) - shannonH (Ω.map U) := by
  have hsnd : (Ω.map (fun z => (f z, U z))).snd = Ω.map U := by
    unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
  have h1 : ∑ u : β, (Ω.map U).p u * shannonH (((Ω.map (fun z => (z, U z))).condSnd u).map f) =
      condH (Ω.map (fun z => (f z, U z))) := by
    unfold condH; rw [hsnd]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rcases eq_or_lt_of_le ((Ω.map U).nonneg u) with h0 | hpos
    · simp [← h0]
    · rw [condFiber_map Ω U f u hpos]
  rw [h1, condH_eq_sub, hsnd]

/-- Average mutual information `I(f : g | U = u)` on fibers equals
    `H(f, U) + H(g, U) - H((f, g), U) - H(U)`. -/
lemma condFiber_avg_mutInfo {α β γ₁ γ₂ : Type*} [Fintype α] [Fintype β] [Fintype γ₁] [Fintype γ₂]
    (Ω : FinLaw α) (U : α → β) (f : α → γ₁) (g : α → γ₂) :
    ∑ u : β, (Ω.map U).p u * mutInfo (((Ω.map (fun z => (z, U z))).condSnd u).map (fun z => (f z, g z))) =
      shannonH (Ω.map (fun z => (f z, U z))) + shannonH (Ω.map (fun z => (g z, U z))) -
      shannonH (Ω.map (fun z => ((f z, g z), U z))) - shannonH (Ω.map U) := by
  have hterm : ∀ u : β, mutInfo (((Ω.map (fun z => (z, U z))).condSnd u).map (fun z => (f z, g z))) =
      shannonH (((Ω.map (fun z => (z, U z))).condSnd u).map f) +
      shannonH (((Ω.map (fun z => (z, U z))).condSnd u).map g) -
      shannonH (((Ω.map (fun z => (z, U z))).condSnd u).map (fun z => (f z, g z))) := by
    intro u
    unfold mutInfo FinLaw.fst FinLaw.snd
    rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
  simp_rw [hterm, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    condFiber_avg_shannonH]
  ring

/-- Average conditional penalty `F(A | D, U = u)` over fibers `u ~ U` equals `F(A | (D, U))`. -/
lemma condFiber_avg_condVal {α β : Type*} [Fintype α] [Fintype β]
    (F : AdmissiblePenalty G) (Ω : FinLaw α) (U : α → β) (A D : α → G) :
    ∑ u : β, (Ω.map U).p u *
        F.condVal (((Ω.map (fun z => (z, U z))).condSnd u).map (fun z => (A z, D z))) =
      F.condVal (Ω.map (fun z => (A z, (D z, U z)))) := by
  classical
  let J := Ω.map (fun z => (z, U z))
  let K := Ω.map (fun z => (A z, (D z, U z)))
  have hJsnd : J.snd = Ω.map U := by unfold J FinLaw.snd; rw [FinLaw.map_comp]; rfl
  have hKsnd : K.snd = Ω.map (fun z => (D z, U z)) := by unfold K FinLaw.snd; rw [FinLaw.map_comp]; rfl
  unfold AdmissiblePenalty.condVal
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  have hsnd_u : ∀ (hu : 0 < (Ω.map U).p u),
      ((J.condSnd u).map (fun z => (A z, D z))).snd.p d =
        (Ω.map (fun z => (D z, U z))).p (d, u) / (Ω.map U).p u := by
    intro hu
    have h1 : ((J.condSnd u).map (fun z => (A z, D z))).snd = (J.condSnd u).map D := by
      unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
    rw [h1, condFiber_map Ω U D u hu]
    have hu2 : 0 < (Ω.map (fun z => (D z, U z))).snd.p u := by
      have : (Ω.map (fun z => (D z, U z))).snd = Ω.map U := by unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
      rwa [this]
    rw [(Ω.map (fun z => (D z, U z))).condSnd_p_of_pos hu2]
    have : (Ω.map (fun z => (D z, U z))).snd = Ω.map U := by unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
    rw [this]
  rcases eq_or_lt_of_le ((Ω.map U).nonneg u) with h0 | hu
  · have hK0 : K.snd.p (d, u) = 0 := by
      rw [hKsnd, FinLaw.map_p]
      have hU0 : (Ω.map U).p u = 0 := h0.symm
      rw [FinLaw.map_p] at hU0
      refine Finset.sum_eq_zero (fun z hz => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hz
      have hmem : z ∈ Finset.univ.filter (fun z' => U z' = u) := by simp [hz.2]
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => Ω.nonneg w)).mp hU0 z hmem
    change (Ω.map U).p u * (((J.condSnd u).map (fun z => (A z, D z))).snd.p d *
        F.val (((J.condSnd u).map (fun z => (A z, D z))).condSnd d)) = K.snd.p (d, u) * F.val (K.condSnd (d, u))
    rw [← h0, hK0, zero_mul, zero_mul]
  · change (Ω.map U).p u * (((J.condSnd u).map (fun z => (A z, D z))).snd.p d *
        F.val (((J.condSnd u).map (fun z => (A z, D z))).condSnd d)) = K.snd.p (d, u) * F.val (K.condSnd (d, u))
    rw [← mul_assoc, hsnd_u hu, mul_div_cancel₀ _ (ne_of_gt hu), ← hKsnd]
    rcases eq_or_lt_of_le (K.snd.nonneg (d, u)) with hK0 | hKpos
    · rw [← hK0, zero_mul, zero_mul]
    · congr 1; congr 1
      have hdu_pos : 0 < ((J.condSnd u).map (fun z => (A z, D z))).snd.p d := by
        rw [hsnd_u hu, ← hKsnd]; exact div_pos hKpos hu
      ext a
      rw [((J.condSnd u).map (fun z => (A z, D z))).condSnd_p_of_pos hdu_pos,
          K.condSnd_p_of_pos hKpos, hsnd_u hu, hKsnd,
          condFiber_map Ω U (fun z => (A z, D z)) u hu]
      have huAD : 0 < (Ω.map (fun z => ((A z, D z), U z))).snd.p u := by
        have : (Ω.map (fun z => ((A z, D z), U z))).snd = Ω.map U := by unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
        rwa [this]
      rw [(Ω.map (fun z => ((A z, D z), U z))).condSnd_p_of_pos huAD]
      have hsndAD : (Ω.map (fun z => ((A z, D z), U z))).snd = Ω.map U := by
        unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
      rw [hsndAD, div_div_div_cancel_right₀ (ne_of_gt hu)]
      congr 1
      unfold K; rw [FinLaw.map_p, FinLaw.map_p]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext z; simp [Prod.mk.injEq, and_assoc]

/-- `.cyc` inequality (conditioned on `C = c` and `k·Z = u`):
    applies `ctx.hcyc` to the triple `(v·Z, (v^t)·Z, t·Z)` fiberwise. -/
lemma bin_cyc_ineq (w0 k0 : List ℕ) (v t : ℕ) (idx : ℕ) (a80 b80 : ℤ)
    (hw0 : ∀ x ∈ w0, x < 64) (hk0 : ∀ x ∈ k0, x < 64) (hv : v < 64)
    (hlen : (binRref w0).length = (binRref k0).length + 1)
    (hsub : binRref (binRref w0 ++ binRref k0) = binRref w0)
    (hv_ne : binRem v (binRref w0) ≠ 0)
    (hcurve : binCurve80 idx = some (a80, b80))
    (ht_mem : t ∈ binRref w0) (ht_ne : binRem t (binRref k0) ≠ 0) :
    let w := binRref w0
    let k := binRref k0
    0 ≤ ((a80 : ℝ) + (b80 : ℝ)) * ctx.semH (k ++ [v]) +
        ((a80 : ℝ) + (b80 : ℝ)) * ctx.semH (k ++ [Nat.xor v t]) +
        (-(a80 : ℝ) - 2 * (b80 : ℝ) - 80) * ctx.semH (w ++ [v]) +
        (2 * (b80 : ℝ) + 80) * ctx.semH w +
        (-(a80 : ℝ) - 2 * (b80 : ℝ)) * ctx.semH k +
        80 * ctx.semR w v - 80 * ctx.goalVal := by
  intro w k
  obtain ⟨hrw, hspw⟩ := binRref_spec 6 w0 hw0
  obtain ⟨hrk, hspk⟩ := binRref_spec 6 k0 hk0
  have hw_lt : ∀ x ∈ w, x < 64 := fun x hx => (hrw.1 x hx).2
  have hk_lt : ∀ x ∈ k, x < 64 := fun x hx => (hrk.1 x hx).2
  have ht_lt : t < 64 := hw_lt t ht_mem
  have hvt_lt : Nat.xor v t < 64 := natXor_lt_64 hv ht_lt
  have hwk_lt : ∀ x ∈ w ++ k, x < 64 := fun x hx => by
    rcases List.mem_append.mp hx with h | h; exact hw_lt x h; exact hk_lt x h
  have hk_le_w : binRowSpace 6 k ≤ binRowSpace 6 w := by
    have hsp_wk := (binRref_spec 6 (w ++ k) hwk_lt).2
    rw [hsub, binRowSpace_append] at hsp_wk
    change binRowSpace 6 w = binRowSpace 6 w ⊔ binRowSpace 6 k at hsp_wk
    rw [hsp_wk]; exact le_sup_right
  have ht_not_k : binVec 6 t ∉ binRowSpace 6 k := fun hm =>
    ht_ne ((binRem_eq_zero_iff 6 k hrk t ht_lt).mpr hm)
  have hv_not_w : binVec 6 v ∉ binRowSpace 6 w := fun hm =>
    hv_ne ((binRem_eq_zero_iff 6 w hrw v hv).mpr hm)
  have hv_not_k : binVec 6 v ∉ binRowSpace 6 k := fun hm => hv_not_w (hk_le_w hm)
  have hvt_not_k : binVec 6 (Nat.xor v t) ∉ binRowSpace 6 k := by
    intro hm
    have hv_in : binVec 6 v ∈ binRowSpace 6 w := by
      have h1 : binVec 6 (Nat.xor v t) + binVec 6 t ∈ binRowSpace 6 w :=
        Submodule.add_mem _ (hk_le_w hm) (binRowSpace_subset_of_mem ht_mem)
      rw [binVec_xor] at h1
      have hcancel : binVec 6 v + binVec 6 t + binVec 6 t = binVec 6 v := by
        ext i; simp only [Pi.add_apply]; exact zmod2_add_add_cancel _ _
      rwa [hcancel] at h1
    exact hv_not_w hv_in
  have hdim_add1 : ∀ (a : List ℕ) (x0 : ℕ), (∀ y ∈ a, y < 64) → x0 < 64 → binVec 6 x0 ∉ binRowSpace 6 a →
      (binRref (a ++ [x0])).length = (binRref a).length + 1 := by
    intro a x0 ha hx0 hnot
    obtain ⟨hrau, hspau⟩ := binRref_spec 6 (a ++ [x0]) (fun y hy => by
      rcases List.mem_append.mp hy with h | h; exact ha y h; simp at h; subst h; exact hx0)
    obtain ⟨hra, hspa⟩ := binRref_spec 6 a ha
    rw [← isBinRref_finrank 6 _ hrau, ← isBinRref_finrank 6 _ hra, hspau, hspa, binRowSpace_append]
    have hsp_u : binRowSpace 6 [x0] = Submodule.span (ZMod 2) {binVec 6 x0} := by
      unfold binRowSpace; congr 1; ext v0; simp
    rw [hsp_u]
    have hdj : Disjoint (binRowSpace 6 a) (Submodule.span (ZMod 2) {binVec 6 x0}) := by
      rw [Submodule.disjoint_def]; intro v0 hv1 hv2
      rw [Submodule.mem_span_singleton] at hv2; obtain ⟨c, rfl⟩ := hv2
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · simp
      · rw [one_smul] at hv1; exact (hnot hv1).elim
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (binRowSpace 6 a) (Submodule.span (ZMod 2) {binVec 6 x0})
    have hx_ne : binVec 6 x0 ≠ 0 := fun h0 => hnot (h0 ▸ Submodule.zero_mem _)
    rw [hdj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hx_ne] at hmod
    exact hmod
  have hsp_kt_w : binRowSpace 6 (k ++ [t]) = binRowSpace 6 w := by
    have hle : binRowSpace 6 (k ++ [t]) ≤ binRowSpace 6 w := by
      rw [binRowSpace_append]
      exact sup_le hk_le_w (binRowSpace_mono (fun x hx => by simp only [List.mem_singleton] at hx; rw [hx]; exact binRowSpace_subset_of_mem ht_mem))
    have hlen_kt : (binRref (k ++ [t])).length = w.length := by
      rw [hdim_add1 k t hk_lt ht_lt ht_not_k]
      have hk_id : (binRref k).length = k.length := by
        obtain ⟨hrk2, hspk2⟩ := binRref_spec 6 k hk_lt
        rw [← isBinRref_finrank 6 _ hrk2, hspk2, isBinRref_finrank 6 k hrk]
      rw [hk_id, hlen]
    obtain ⟨hrkt, hspkt⟩ := binRref_spec 6 (k ++ [t]) (fun x hx => by
      rcases List.mem_append.mp hx with h | h; exact hk_lt x h; simp only [List.mem_singleton] at h; rw [h]; exact ht_lt)
    have hfr : Module.finrank (ZMod 2) (binRowSpace 6 (k ++ [t])) = Module.finrank (ZMod 2) (binRowSpace 6 w) := by
      rw [← hspkt, isBinRref_finrank 6 _ hrkt, hlen_kt, isBinRref_finrank 6 w hrw]
    exact Submodule.eq_of_le_of_finrank_eq hle hfr
  have hsp_kvvt_wv : binRowSpace 6 (k ++ [v, Nat.xor v t]) = binRowSpace 6 (w ++ [v]) := by
    rw [binRowSpace_append, binRowSpace_append, ← hsp_kt_w, binRowSpace_append]
    apply le_antisymm
    · refine sup_le (le_trans le_sup_left le_sup_left) (Submodule.span_le.mpr (by
        rintro _ ⟨x, hx, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact Submodule.mem_sup_right (binRowSpace_subset_of_mem (by simp))
        · rw [binVec_xor]
          exact Submodule.add_mem _ (Submodule.mem_sup_right (binRowSpace_subset_of_mem (by simp)))
            (Submodule.mem_sup_left (Submodule.mem_sup_right (binRowSpace_subset_of_mem (by simp))))))
    · refine sup_le (sup_le le_sup_left (Submodule.span_le.mpr (by
        rintro _ ⟨x, hx, rfl⟩
        simp only [List.mem_singleton] at hx; rw [hx]
        have h1 : binVec 6 v + binVec 6 (Nat.xor v t) ∈ binRowSpace 6 k ⊔ binRowSpace 6 [v, Nat.xor v t] :=
          Submodule.add_mem _ (Submodule.mem_sup_right (binRowSpace_subset_of_mem (by simp)))
            (Submodule.mem_sup_right (binRowSpace_subset_of_mem (by simp)))
        rw [binVec_xor] at h1
        have hcancel : binVec 6 v + (binVec 6 v + binVec 6 t) = binVec 6 t := by
          ext i; simp only [Pi.add_apply]; exact zmod2_add_cancel_left _ _
        rwa [hcancel] at h1)))
        (Submodule.span_le.mpr (by
          rintro _ ⟨x, hx, rfl⟩
          simp only [List.mem_singleton] at hx; rw [hx]
          exact Submodule.mem_sup_right (binRowSpace_subset_of_mem (by simp))))
  have hlen_w : (binRref w).length = w.length := by
    obtain ⟨hr2, hsp2⟩ := binRref_spec 6 w hw_lt
    rw [← isBinRref_finrank 6 _ hr2, hsp2, isBinRref_finrank 6 w hrw]
  have hlen_k : (binRref k).length = k.length := by
    obtain ⟨hr2, hsp2⟩ := binRref_spec 6 k hk_lt
    rw [← isBinRref_finrank 6 _ hr2, hsp2, isBinRref_finrank 6 k hrk]
  have hlen_kv : (binRref (k ++ [v])).length = k.length + 1 := by
    rw [hdim_add1 k v hk_lt hv hv_not_k, hlen_k]
  have hlen_kvt : (binRref (k ++ [Nat.xor v t])).length = k.length + 1 := by
    rw [hdim_add1 k (Nat.xor v t) hk_lt hvt_lt hvt_not_k, hlen_k]
  have hlen_wv : (binRref (w ++ [v])).length = k.length + 2 := by
    rw [hdim_add1 w v hw_lt hv hv_not_w, hlen_w, hlen]
  -- Fiberwise on c and on u = evalBinSpace 6 k z:
  have hper : ∀ c : G,
      0 ≤ ((a80 : ℝ) + (b80 : ℝ)) * shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 (binRref (k ++ [v])))) +
          ((a80 : ℝ) + (b80 : ℝ)) * shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 (binRref (k ++ [Nat.xor v t])))) +
          (-(a80 : ℝ) - 2 * (b80 : ℝ)) * shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 (binRref (w ++ [v])))) +
          (2 * (b80 : ℝ)) * shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 (binRref w))) +
          (-(a80 : ℝ) - 2 * (b80 : ℝ)) * shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (evalBinSpace 6 (binRref k))) +
          80 * ctx.F.condVal ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun z => (evalBinMask 6 v z, evalBinSpace 6 (binRref w) z))) -
          80 * penMinSubgroup ctx.F := by
    intro c
    let Ωc := FinLaw.pi (fun _ : Fin 6 => ctx.P c)
    let U : (Fin 6 → G) → (Fin k.length → G) := evalBinSpace 6 k
    let A : (Fin 6 → G) → G := evalBinMask 6 v
    let B : (Fin 6 → G) → G := evalBinMask 6 (Nat.xor v t)
    let D : (Fin 6 → G) → G := evalBinMask 6 t
    have hsum0 : ∀ z : Fin 6 → G, A z + B z + D z = 0 := fun z => by
      dsimp only [A, B, D]
      rw [evalBinMask_xor ctx.ht v t z]
      have h1 : evalBinMask 6 v z + (evalBinMask 6 v z + evalBinMask 6 t z) + evalBinMask 6 t z =
          (evalBinMask 6 v z + evalBinMask 6 v z) + (evalBinMask 6 t z + evalBinMask 6 t z) := by abel
      rw [h1, two_torsion_add_self ctx.ht, two_torsion_add_self ctx.ht, add_zero]
    have hfib : ∀ u : Fin k.length → G,
        penMinSubgroup ctx.F - ctx.F.condVal (((Ωc.map (fun z => (z, U z))).condSnd u).map (fun z => (A z, D z))) ≤
          ((a80 : ℝ) / 80) * mutInfo (((Ωc.map (fun z => (z, U z))).condSnd u).map (fun z => (A z, B z))) +
          ((b80 : ℝ) / 80) * (mutInfo (((Ωc.map (fun z => (z, U z))).condSnd u).map (fun z => (A z, D z))) +
            mutInfo (((Ωc.map (fun z => (z, U z))).condSnd u).map (fun z => (B z, D z)))) :=
      fun u => ctx.hcyc idx a80 b80 hcurve ((Ωc.map (fun z => (z, U z))).condSnd u) A B D hsum0
    have havg := Finset.sum_le_sum (s := Finset.univ) (fun u _ => mul_le_mul_of_nonneg_left (hfib u) ((Ωc.map U).nonneg u))
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      (Ωc.map U).sum_eq_one, one_mul] at havg
    have hpull : ∀ (α : ℝ) (f : (Fin k.length → G) → ℝ),
        ∑ u, (Ωc.map U).p u * (α * f u) = α * ∑ u, (Ωc.map U).p u * f u := fun α f => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun u _ => by ring)
    simp_rw [hpull, condFiber_avg_condVal, condFiber_avg_mutInfo] at havg
    -- Match each entropy term in havg to evalBinSpace of binRref!
    have hH_k : shannonH (Ωc.map U) = shannonH (Ωc.map (evalBinSpace 6 (binRref k))) :=
      (shannonH_evalBinSpace_eq_of_rowSpace_eq ctx.ht Ωc (binRref k) k (binRref_spec 6 k hk_lt).2).symm
    have hH_AU : shannonH (Ωc.map (fun z => (A z, U z))) =
        shannonH (Ωc.map (evalBinSpace 6 (binRref (k ++ [v])))) := by
      rw [shannonH_evalBinSpace_cons]
      exact (shannonH_evalBinSpace_eq_of_rowSpace_eq ctx.ht Ωc (binRref (k ++ [v])) (k ++ [v])
        (binRref_spec 6 _ (fun x hx => by rcases List.mem_append.mp hx with h | h; exact hk_lt x h; simp at h; subst h; exact hv)).2).symm
    have hH_BU : shannonH (Ωc.map (fun z => (B z, U z))) =
        shannonH (Ωc.map (evalBinSpace 6 (binRref (k ++ [Nat.xor v t])))) := by
      rw [shannonH_evalBinSpace_cons]
      exact (shannonH_evalBinSpace_eq_of_rowSpace_eq ctx.ht Ωc (binRref (k ++ [Nat.xor v t])) (k ++ [Nat.xor v t])
        (binRref_spec 6 _ (fun x hx => by rcases List.mem_append.mp hx with h | h; exact hk_lt x h; simp at h; subst h; exact hvt_lt)).2).symm
    have hH_DU : shannonH (Ωc.map (fun z => (D z, U z))) =
        shannonH (Ωc.map (evalBinSpace 6 (binRref w))) := by
      rw [shannonH_evalBinSpace_cons]
      rw [shannonH_evalBinSpace_eq_of_rowSpace_eq ctx.ht Ωc (k ++ [t]) w hsp_kt_w]
      exact (shannonH_evalBinSpace_eq_of_rowSpace_eq ctx.ht Ωc (binRref w) w (binRref_spec 6 w hw_lt).2).symm
    have hH_pair : ∀ (x1 x2 : ℕ), binRowSpace 6 (k ++ [x1, x2]) = binRowSpace 6 (w ++ [v]) →
        shannonH (Ωc.map (fun z => ((evalBinMask 6 x1 z, evalBinMask 6 x2 z), U z))) =
          shannonH (Ωc.map (evalBinSpace 6 (binRref (w ++ [v])))) := by
      intro x1 x2 hsp_eq
      have h1 : shannonH (Ωc.map (fun z => ((evalBinMask 6 x1 z, evalBinMask 6 x2 z), U z))) =
          shannonH (Ωc.map (evalBinSpace 6 (k ++ [x1, x2]))) := by
        let fwd : (G × G) × (Fin k.length → G) → (Fin (k ++ [x1, x2]).length → G) := fun p0 j =>
          if h1 : j.1 < k.length then p0.2 ⟨j.1, h1⟩
          else if j.1 = k.length then p0.1.1 else p0.1.2
        let bwd : (Fin (k ++ [x1, x2]).length → G) → (G × G) × (Fin k.length → G) := fun a =>
          ((a ⟨k.length, by simp⟩, a ⟨k.length + 1, by simp⟩), fun j => a ⟨j.1, by simp; omega⟩)
        refine shannonH_map_eq_of_bij Ωc _ _ fwd bwd (fun z => funext fun j => ?_) (fun z => ?_)
        · dsimp only [fwd, evalBinSpace, U]; split_ifs with h1 h2
          · simp [List.getElem_append_left h1]
          · simp [h2]
          · have hj : j.1 - k.length = 1 := by have := j.2; simp at this; omega
            simp [List.getElem_append_right (by omega : k.length ≤ j.1), hj]
        · refine Prod.ext (Prod.ext ?_ ?_) (funext fun j => ?_)
          · simp [bwd, evalBinSpace, List.getElem_append_right (le_refl k.length)]
          · simp [bwd, evalBinSpace, List.getElem_append_right (Nat.le_succ k.length)]
          · simp [bwd, evalBinSpace, U, List.getElem_append_left j.2]
      rw [h1, shannonH_evalBinSpace_eq_of_rowSpace_eq ctx.ht Ωc (k ++ [x1, x2]) (w ++ [v]) hsp_eq]
      exact (shannonH_evalBinSpace_eq_of_rowSpace_eq ctx.ht Ωc (binRref (w ++ [v])) (w ++ [v])
        (binRref_spec 6 _ (fun x hx => by rcases List.mem_append.mp hx with h | h; exact hw_lt x h; simp at h; subst h; exact hv)).2).symm
    have hsp_kvt_wv : binRowSpace 6 (k ++ [v, t]) = binRowSpace 6 (w ++ [v]) := by
      rw [binRowSpace_append, binRowSpace_append, ← hsp_kt_w, binRowSpace_append]
      apply le_antisymm
      · refine sup_le (le_trans le_sup_left le_sup_left) (Submodule.span_le.mpr (by
          rintro _ ⟨x, hx, rfl⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact Submodule.mem_sup_right (binRowSpace_subset_of_mem (by simp))
          · exact Submodule.mem_sup_left (Submodule.mem_sup_right (binRowSpace_subset_of_mem (by simp)))))
      · refine sup_le (sup_le le_sup_left (Submodule.span_le.mpr (by
          rintro _ ⟨x, hx, rfl⟩
          simp only [List.mem_singleton] at hx; rw [hx]
          exact Submodule.mem_sup_right (binRowSpace_subset_of_mem (by simp)))))
          (Submodule.span_le.mpr (by
            rintro _ ⟨x, hx, rfl⟩
            simp only [List.mem_singleton] at hx; rw [hx]
            exact Submodule.mem_sup_right (binRowSpace_subset_of_mem (by simp))))
    have hsp_kvtt_wv : binRowSpace 6 (k ++ [Nat.xor v t, t]) = binRowSpace 6 (w ++ [v]) := by
      rw [binRowSpace_append, binRowSpace_append, ← hsp_kt_w, binRowSpace_append]
      apply le_antisymm
      · refine sup_le (le_trans le_sup_left le_sup_left) (Submodule.span_le.mpr (by
          rintro _ ⟨x, hx, rfl⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · rw [binVec_xor]
            exact Submodule.add_mem _ (Submodule.mem_sup_right (binRowSpace_subset_of_mem (by simp)))
              (Submodule.mem_sup_left (Submodule.mem_sup_right (binRowSpace_subset_of_mem (by simp))))
          · exact Submodule.mem_sup_left (Submodule.mem_sup_right (binRowSpace_subset_of_mem (by simp)))))
      · refine sup_le (sup_le le_sup_left (Submodule.span_le.mpr (by
          rintro _ ⟨x, hx, rfl⟩
          simp only [List.mem_singleton] at hx; rw [hx]
          exact Submodule.mem_sup_right (binRowSpace_subset_of_mem (by simp)))))
          (Submodule.span_le.mpr (by
            rintro _ ⟨x, hx, rfl⟩
            simp only [List.mem_singleton] at hx; rw [hx]
            have h1 : binVec 6 (Nat.xor v t) + binVec 6 t ∈ binRowSpace 6 k ⊔ binRowSpace 6 [Nat.xor v t, t] :=
              Submodule.add_mem _ (Submodule.mem_sup_right (binRowSpace_subset_of_mem (by simp)))
                (Submodule.mem_sup_right (binRowSpace_subset_of_mem (by simp)))
            rw [binVec_xor] at h1
            have hcancel : binVec 6 v + binVec 6 t + binVec 6 t = binVec 6 v := by
              ext i; simp only [Pi.add_apply]; exact zmod2_add_add_cancel _ _
            rwa [hcancel] at h1))
    have hH_ABU := hH_pair v (Nat.xor v t) hsp_kvvt_wv
    have hH_ADU := hH_pair v t hsp_kvt_wv
    have hH_BDU := hH_pair (Nat.xor v t) t hsp_kvtt_wv
    -- Match F.condVal (A, (D, U)) to F.condVal (v, binRref w)!
    have hF_eq : ctx.F.condVal (Ωc.map (fun z => (A z, (D z, U z)))) =
        ctx.F.condVal (Ωc.map (fun z => (evalBinMask 6 v z, evalBinSpace 6 (binRref w) z))) := by
      let eKT : G × (Fin k.length → G) ≃ (Fin (k ++ [t]).length → G) :=
        { toFun := fun du j => if h : j.1 < k.length then du.2 ⟨j.1, h⟩ else du.1
          invFun := fun a => (a ⟨k.length, by simp⟩, fun j => a ⟨j.1, by simp⟩)
          left_inv := fun ⟨d, u⟩ => Prod.ext (by simp) (funext fun j => by simp [j.2])
          right_inv := fun a => funext fun j => by
            dsimp only; split_ifs with h
            · rfl
            · have : j.1 = k.length := by have := j.2; simp at this; omega
              congr 1; exact Fin.ext this.symm }
      have hmap1 : Ωc.map (fun z => (evalBinMask 6 v z, evalBinSpace 6 (k ++ [t]) z)) =
          (Ωc.map (fun z => (A z, (D z, U z)))).map (fun p0 => (p0.1, eKT p0.2)) := by
        rw [FinLaw.map_comp]; congr 1; funext z
        refine Prod.ext rfl (funext fun j => ?_)
        dsimp only [eKT, Equiv.coe_fn_mk, evalBinSpace, D, U, Function.comp_apply]; split_ifs with hlt
        · simp [List.getElem_append_left hlt]
        · have hj : j.1 = k.length := by have := j.2; simp at this; omega
          simp [hj]
      have h1 := condGapSign_map_snd_equiv ctx.F (fun _ => true) (Ωc.map (fun z => (A z, (D z, U z)))) eKT
      rw [← hmap1, condGapSign_const_true] at h1
      have h2 := condGapSign_const_true ctx.F (Ωc.map (fun z => (A z, (D z, U z))))
      change penMinSubgroup ctx.F - ctx.F.condVal (Ωc.map (fun z => (evalBinMask 6 v z, evalBinSpace 6 (k ++ [t]) z))) =
        condGapSign ctx.F (fun _ => true) (Ωc.map (fun z => (A z, (D z, U z)))) at h1
      have h3 : ctx.F.condVal (Ωc.map (fun z => (evalBinMask 6 v z, evalBinSpace 6 (k ++ [t]) z))) =
          ctx.F.condVal (Ωc.map (fun z => (evalBinMask 6 v z, evalBinSpace 6 (binRref w) z))) :=
        ctx.condVal_evalBinSpace_eq_of_rowSpace_eq (ctx.P c) v (k ++ [t]) (binRref w)
          (by rw [hsp_kt_w, (binRref_spec 6 w hw_lt).2])
      linarith
    rw [hH_k, hH_AU, hH_BU, hH_DU, hH_ABU, hH_ADU, hH_BDU, hF_eq] at havg
    have hmul := mul_le_mul_of_nonneg_left havg (by norm_num : (0 : ℝ) ≤ 80)
    linarith
  -- Average hper over c ~ C and substitute semH, semR, goalVal!
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun c _ => mul_le_mul_of_nonneg_left (hper c) (ctx.C.nonneg c))
  simp only [mul_zero, Finset.sum_const_zero] at hsum
  simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← mul_assoc] at hsum
  have hpullC : ∀ (α : ℝ) (f : G → ℝ),
      ∑ c : G, ctx.C.p c * α * f c = α * ∑ c : G, ctx.C.p c * f c := fun α f => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun c _ => by ring)
  simp_rw [hpullC] at hsum
  have hpullC2 : ∑ x : G, ctx.C.p x * 2 * (b80 : ℝ) * shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P x)).map (evalBinSpace 6 (binRref w))) =
      2 * (b80 : ℝ) * ∑ x : G, ctx.C.p x * shannonH ((FinLaw.pi (fun _ : Fin 6 => ctx.P x)).map (evalBinSpace 6 (binRref w))) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring)
  have hconstC : ∑ c : G, ctx.C.p c * penMinSubgroup ctx.F = penMinSubgroup ctx.F := by
    rw [← Finset.sum_mul, ctx.C.sum_eq_one, one_mul]
  rw [hpullC2, hconstC] at hsum
  unfold semR semH goalVal
  dsimp only
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hlen_cancel :
      ((a80 : ℝ) + (b80 : ℝ)) * (((binRref (k ++ [v])).length : ℝ) * ctx.h0) +
      ((a80 : ℝ) + (b80 : ℝ)) * (((binRref (k ++ [Nat.xor v t])).length : ℝ) * ctx.h0) +
      (-(a80 : ℝ) - 2 * (b80 : ℝ) - 80) * (((binRref (w ++ [v])).length : ℝ) * ctx.h0) +
      (2 * (b80 : ℝ) + 80) * (((binRref w).length : ℝ) * ctx.h0) +
      (-(a80 : ℝ) - 2 * (b80 : ℝ)) * (((binRref k).length : ℝ) * ctx.h0) +
      80 * (((binRref (w ++ [v])).length : ℝ) * ctx.h0 - ((binRref w).length : ℝ) * ctx.h0) = 0 := by
    rw [show ((binRref (k ++ [v])).length : ℝ) = (k.length : ℝ) + 1 by exact_mod_cast hlen_kv,
        show ((binRref (k ++ [Nat.xor v t])).length : ℝ) = (k.length : ℝ) + 1 by exact_mod_cast hlen_kvt,
        show ((binRref (w ++ [v])).length : ℝ) = (k.length : ℝ) + 2 by exact_mod_cast hlen_wv,
        show ((binRref w).length : ℝ) = (k.length : ℝ) + 1 by exact_mod_cast (hlen_w.trans hlen),
        show ((binRref k).length : ℝ) = (k.length : ℝ) by exact_mod_cast hlen_k]
    ring
  linarith

/-- `.ucyc` inequality (`inner = true`): applies `ctx.hcyc` on `jointCZ` conditioned on `k·(C, Z) = u`,
    using `1 ∈ w`, `1 ∉ k` to identify `(t·(C, Z), k·(C, Z))` with `(C, fw·Z)`. -/
lemma bin_ucyc_ineq (hinner : inner = true) (w0 k0 : List ℕ) (v t : ℕ) (idx : ℕ) (a80 b80 : ℤ)
    (hw0 : ∀ x ∈ w0, x < 128) (hk0 : ∀ x ∈ k0, x < 128) (hv : v < 128)
    (hlen : (binRref w0).length = (binRref k0).length + 1)
    (hsub : binRref (binRref w0 ++ binRref k0) = binRref w0)
    (hv_ne : binRem v (binRref w0) ≠ 0)
    (h1w : (binRref w0).contains 1 = true)
    (h1k : (binRref k0).contains 1 = false)
    (hcurve : binCurve80 idx = some (a80, b80))
    (ht_mem : t ∈ binRref w0) (ht_ne : binRem t (binRref k0) ≠ 0) :
    let w := binRref w0
    let k := binRref k0
    let fw := binRref (w.map (· >>> 1))
    let fv := v >>> 1
    0 ≤ ((a80 : ℝ) + (b80 : ℝ)) * ctx.semU (k ++ [v]) +
        ((a80 : ℝ) + (b80 : ℝ)) * ctx.semU (k ++ [Nat.xor v t]) +
        (-(a80 : ℝ) - 2 * (b80 : ℝ)) * ctx.semU (w ++ [v]) +
        (2 * (b80 : ℝ)) * ctx.semU w +
        (-(a80 : ℝ) - 2 * (b80 : ℝ)) * ctx.semU k +
        80 * ctx.semR fw fv - 80 * ctx.semH (fw ++ [fv]) + 80 * ctx.semH fw - 80 * ctx.goalVal := by
  intro w k fw fv
  have _ := hinner
  have _ := h1k
  obtain ⟨hrw, _⟩ := binRref_spec 7 w0 hw0
  obtain ⟨hrk, _⟩ := binRref_spec 7 k0 hk0
  have hw_lt : ∀ x ∈ w, x < 128 := fun x hx => (hrw.1 x hx).2
  have hk_lt : ∀ x ∈ k, x < 128 := fun x hx => (hrk.1 x hx).2
  have ht_lt : t < 128 := hw_lt t ht_mem
  have hvt_lt : Nat.xor v t < 128 := natXor_lt_128 hv ht_lt
  have h1_mem_w : 1 ∈ w := List.contains_iff_mem.mp h1w
  have hwk_lt : ∀ x ∈ w ++ k, x < 128 := fun x hx => by
    rcases List.mem_append.mp hx with h | h; exact hw_lt x h; exact hk_lt x h
  have hk_le_w : binRowSpace 7 k ≤ binRowSpace 7 w := by
    have hsp_wk := (binRref_spec 7 (w ++ k) hwk_lt).2
    rw [hsub, binRowSpace_append] at hsp_wk
    change binRowSpace 7 w = binRowSpace 7 w ⊔ binRowSpace 7 k at hsp_wk
    rw [hsp_wk]; exact le_sup_right
  have ht_not_k : binVec 7 t ∉ binRowSpace 7 k := fun hm =>
    ht_ne ((binRem_eq_zero_iff 7 k hrk t ht_lt).mpr hm)
  have hv_not_w : binVec 7 v ∉ binRowSpace 7 w := fun hm =>
    hv_ne ((binRem_eq_zero_iff 7 w hrw v hv).mpr hm)
  have hv_not_k : binVec 7 v ∉ binRowSpace 7 k := fun hm => hv_not_w (hk_le_w hm)
  have hvt_not_k : binVec 7 (Nat.xor v t) ∉ binRowSpace 7 k := by
    intro hm
    have hv_in : binVec 7 v ∈ binRowSpace 7 w := by
      have h1 : binVec 7 (Nat.xor v t) + binVec 7 t ∈ binRowSpace 7 w :=
        Submodule.add_mem _ (hk_le_w hm) (binRowSpace_subset_of_mem ht_mem)
      rw [binVec_xor] at h1
      have hcancel : binVec 7 v + binVec 7 t + binVec 7 t = binVec 7 v := by
        ext i; simp only [Pi.add_apply]; exact zmod2_add_add_cancel _ _
      rwa [hcancel] at h1
    exact hv_not_w hv_in
  have hdim_add1 : ∀ (a : List ℕ) (x0 : ℕ), (∀ y ∈ a, y < 128) → x0 < 128 → binVec 7 x0 ∉ binRowSpace 7 a →
      (binRref (a ++ [x0])).length = (binRref a).length + 1 := by
    intro a x0 ha hx0 hnot
    obtain ⟨hrau, hspau⟩ := binRref_spec 7 (a ++ [x0]) (fun y hy => by
      rcases List.mem_append.mp hy with h | h; exact ha y h; simp at h; subst h; exact hx0)
    obtain ⟨hra, hspa⟩ := binRref_spec 7 a ha
    rw [← isBinRref_finrank 7 _ hrau, ← isBinRref_finrank 7 _ hra, hspau, hspa, binRowSpace_append]
    have hsp_u : binRowSpace 7 [x0] = Submodule.span (ZMod 2) {binVec 7 x0} := by
      unfold binRowSpace; congr 1; ext v0; simp
    rw [hsp_u]
    have hdj : Disjoint (binRowSpace 7 a) (Submodule.span (ZMod 2) {binVec 7 x0}) := by
      rw [Submodule.disjoint_def]; intro v0 hv1 hv2
      rw [Submodule.mem_span_singleton] at hv2; obtain ⟨c, rfl⟩ := hv2
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · simp
      · rw [one_smul] at hv1; exact (hnot hv1).elim
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (binRowSpace 7 a) (Submodule.span (ZMod 2) {binVec 7 x0})
    have hx_ne : binVec 7 x0 ≠ 0 := fun h0 => hnot (h0 ▸ Submodule.zero_mem _)
    rw [hdj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hx_ne] at hmod
    exact hmod
  have hlen_w : (binRref w).length = w.length := by
    obtain ⟨hr2, hsp2⟩ := binRref_spec 7 w hw_lt
    rw [← isBinRref_finrank 7 _ hr2, hsp2, isBinRref_finrank 7 w hrw]
  have hlen_k : (binRref k).length = k.length := by
    obtain ⟨hr2, hsp2⟩ := binRref_spec 7 k hk_lt
    rw [← isBinRref_finrank 7 _ hr2, hsp2, isBinRref_finrank 7 k hrk]
  have hlen_kv : (binRref (k ++ [v])).length = k.length + 1 := by
    rw [hdim_add1 k v hk_lt hv hv_not_k, hlen_k]
  have hlen_kvt : (binRref (k ++ [Nat.xor v t])).length = k.length + 1 := by
    rw [hdim_add1 k (Nat.xor v t) hk_lt hvt_lt hvt_not_k, hlen_k]
  have hlen_wv : (binRref (w ++ [v])).length = k.length + 2 := by
    rw [hdim_add1 w v hw_lt hv hv_not_w, hlen_w, hlen]
  have hsp_kt_w : binRowSpace 7 (k ++ [t]) = binRowSpace 7 w := by
    have hle : binRowSpace 7 (k ++ [t]) ≤ binRowSpace 7 w := by
      rw [binRowSpace_append]
      exact sup_le hk_le_w (binRowSpace_mono (fun x hx => by simp only [List.mem_singleton] at hx; rw [hx]; exact binRowSpace_subset_of_mem ht_mem))
    have hlen_kt : (binRref (k ++ [t])).length = w.length := by
      rw [hdim_add1 k t hk_lt ht_lt ht_not_k, hlen_k, hlen]
    obtain ⟨hrkt, hspkt⟩ := binRref_spec 7 (k ++ [t]) (fun x hx => by
      rcases List.mem_append.mp hx with h | h; exact hk_lt x h; simp only [List.mem_singleton] at h; rw [h]; exact ht_lt)
    have hfr : Module.finrank (ZMod 2) (binRowSpace 7 (k ++ [t])) = Module.finrank (ZMod 2) (binRowSpace 7 w) := by
      rw [← hspkt, isBinRref_finrank 7 _ hrkt, hlen_kt, isBinRref_finrank 7 w hrw]
    exact Submodule.eq_of_le_of_finrank_eq hle hfr
  have hsp_kvvt_wv : binRowSpace 7 (k ++ [v, Nat.xor v t]) = binRowSpace 7 (w ++ [v]) := by
    rw [binRowSpace_append, binRowSpace_append, ← hsp_kt_w, binRowSpace_append]
    apply le_antisymm
    · refine sup_le (le_trans le_sup_left le_sup_left) (Submodule.span_le.mpr (by
        rintro _ ⟨x, hx, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact Submodule.mem_sup_right (binRowSpace_subset_of_mem (by simp))
        · rw [binVec_xor]
          exact Submodule.add_mem _ (Submodule.mem_sup_right (binRowSpace_subset_of_mem (by simp)))
            (Submodule.mem_sup_left (Submodule.mem_sup_right (binRowSpace_subset_of_mem (by simp))))))
    · refine sup_le (sup_le le_sup_left (Submodule.span_le.mpr (by
        rintro _ ⟨x, hx, rfl⟩
        simp only [List.mem_singleton] at hx; rw [hx]
        have h1 : binVec 7 v + binVec 7 (Nat.xor v t) ∈ binRowSpace 7 k ⊔ binRowSpace 7 [v, Nat.xor v t] :=
          Submodule.add_mem _ (Submodule.mem_sup_right (binRowSpace_subset_of_mem (by simp)))
            (Submodule.mem_sup_right (binRowSpace_subset_of_mem (by simp)))
        rw [binVec_xor] at h1
        have hcancel : binVec 7 v + (binVec 7 v + binVec 7 t) = binVec 7 t := by
          ext i; simp only [Pi.add_apply]; exact zmod2_add_cancel_left _ _
        rwa [hcancel] at h1)))
        (Submodule.span_le.mpr (by
          rintro _ ⟨x, hx, rfl⟩
          simp only [List.mem_singleton] at hx; rw [hx]
          exact Submodule.mem_sup_right (binRowSpace_subset_of_mem (by simp))))
  have hsp_kvt_wv : binRowSpace 7 (k ++ [v, t]) = binRowSpace 7 (w ++ [v]) := by
    rw [binRowSpace_append, binRowSpace_append, ← hsp_kt_w, binRowSpace_append]
    apply le_antisymm
    · refine sup_le (le_trans le_sup_left le_sup_left) (Submodule.span_le.mpr (by
        rintro _ ⟨x, hx, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact Submodule.mem_sup_right (binRowSpace_subset_of_mem (by simp))
        · exact Submodule.mem_sup_left (Submodule.mem_sup_right (binRowSpace_subset_of_mem (by simp)))))
    · refine sup_le (sup_le le_sup_left (Submodule.span_le.mpr (by
        rintro _ ⟨x, hx, rfl⟩
        simp only [List.mem_singleton] at hx; rw [hx]
        exact Submodule.mem_sup_right (binRowSpace_subset_of_mem (by simp)))))
        (Submodule.span_le.mpr (by
          rintro _ ⟨x, hx, rfl⟩
          simp only [List.mem_singleton] at hx; rw [hx]
          exact Submodule.mem_sup_right (binRowSpace_subset_of_mem (by simp))))
  have hsp_kvtt_wv : binRowSpace 7 (k ++ [Nat.xor v t, t]) = binRowSpace 7 (w ++ [v]) := by
    rw [binRowSpace_append, binRowSpace_append, ← hsp_kt_w, binRowSpace_append]
    apply le_antisymm
    · refine sup_le (le_trans le_sup_left le_sup_left) (Submodule.span_le.mpr (by
        rintro _ ⟨x, hx, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · rw [binVec_xor]
          exact Submodule.add_mem _ (Submodule.mem_sup_right (binRowSpace_subset_of_mem (by simp)))
            (Submodule.mem_sup_left (Submodule.mem_sup_right (binRowSpace_subset_of_mem (by simp))))
        · exact Submodule.mem_sup_left (Submodule.mem_sup_right (binRowSpace_subset_of_mem (by simp)))))
    · refine sup_le (sup_le le_sup_left (Submodule.span_le.mpr (by
        rintro _ ⟨x, hx, rfl⟩
        simp only [List.mem_singleton] at hx; rw [hx]
        exact Submodule.mem_sup_right (binRowSpace_subset_of_mem (by simp)))))
        (Submodule.span_le.mpr (by
          rintro _ ⟨x, hx, rfl⟩
          simp only [List.mem_singleton] at hx; rw [hx]
          have h1 : binVec 7 (Nat.xor v t) + binVec 7 t ∈ binRowSpace 7 k ⊔ binRowSpace 7 [Nat.xor v t, t] :=
            Submodule.add_mem _ (Submodule.mem_sup_right (binRowSpace_subset_of_mem (by simp)))
              (Submodule.mem_sup_right (binRowSpace_subset_of_mem (by simp)))
          rw [binVec_xor] at h1
          have hcancel : binVec 7 v + binVec 7 t + binVec 7 t = binVec 7 v := by
            ext i; simp only [Pi.add_apply]; exact zmod2_add_add_cancel _ _
          rwa [hcancel] at h1))
  -- Apply ctx.hcyc fiberwise on jointCZ conditioned on U = evalBinSpace 7 k!
  let Ω := ctx.jointCZ
  let U : (Fin 7 → G) → (Fin k.length → G) := evalBinSpace 7 k
  let A : (Fin 7 → G) → G := evalBinMask 7 v
  let B : (Fin 7 → G) → G := evalBinMask 7 (Nat.xor v t)
  let D : (Fin 7 → G) → G := evalBinMask 7 t
  have hsum0 : ∀ x : Fin 7 → G, A x + B x + D x = 0 := fun x => by
    dsimp only [A, B, D]
    rw [evalBinMask_xor ctx.ht v t x]
    have h1 : evalBinMask 7 v x + (evalBinMask 7 v x + evalBinMask 7 t x) + evalBinMask 7 t x =
        (evalBinMask 7 v x + evalBinMask 7 v x) + (evalBinMask 7 t x + evalBinMask 7 t x) := by abel
    rw [h1, two_torsion_add_self ctx.ht, two_torsion_add_self ctx.ht, add_zero]
  have hfib : ∀ u : Fin k.length → G,
      penMinSubgroup ctx.F - ctx.F.condVal (((Ω.map (fun x => (x, U x))).condSnd u).map (fun x => (A x, D x))) ≤
        ((a80 : ℝ) / 80) * mutInfo (((Ω.map (fun x => (x, U x))).condSnd u).map (fun x => (A x, B x))) +
        ((b80 : ℝ) / 80) * (mutInfo (((Ω.map (fun x => (x, U x))).condSnd u).map (fun x => (A x, D x))) +
          mutInfo (((Ω.map (fun x => (x, U x))).condSnd u).map (fun x => (B x, D x)))) :=
    fun u => ctx.hcyc idx a80 b80 hcurve ((Ω.map (fun x => (x, U x))).condSnd u) A B D hsum0
  have havg := Finset.sum_le_sum (s := Finset.univ) (fun u _ => mul_le_mul_of_nonneg_left (hfib u) ((Ω.map U).nonneg u))
  simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    (Ω.map U).sum_eq_one, one_mul] at havg
  have hpull : ∀ (α : ℝ) (f : (Fin k.length → G) → ℝ),
      ∑ u, (Ω.map U).p u * (α * f u) = α * ∑ u, (Ω.map U).p u * f u := fun α f => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun u _ => by ring)
  simp_rw [hpull, condFiber_avg_condVal, condFiber_avg_mutInfo] at havg
  -- Match each entropy term to semU!
  have hH_k : shannonH (Ω.map U) = shannonH (Ω.map (evalBinSpace 7 (binRref k))) :=
    (shannonH_evalBinSpace_eq_of_rowSpace_eq ctx.ht Ω (binRref k) k (binRref_spec 7 k hk_lt).2).symm
  have hH_AU : shannonH (Ω.map (fun x => (A x, U x))) =
      shannonH (Ω.map (evalBinSpace 7 (binRref (k ++ [v])))) := by
    rw [shannonH_evalBinSpace_cons]
    exact (shannonH_evalBinSpace_eq_of_rowSpace_eq ctx.ht Ω (binRref (k ++ [v])) (k ++ [v])
      (binRref_spec 7 _ (fun x hx => by rcases List.mem_append.mp hx with h | h; exact hk_lt x h; simp at h; subst h; exact hv)).2).symm
  have hH_BU : shannonH (Ω.map (fun x => (B x, U x))) =
      shannonH (Ω.map (evalBinSpace 7 (binRref (k ++ [Nat.xor v t])))) := by
    rw [shannonH_evalBinSpace_cons]
    exact (shannonH_evalBinSpace_eq_of_rowSpace_eq ctx.ht Ω (binRref (k ++ [Nat.xor v t])) (k ++ [Nat.xor v t])
      (binRref_spec 7 _ (fun x hx => by rcases List.mem_append.mp hx with h | h; exact hk_lt x h; simp at h; subst h; exact hvt_lt)).2).symm
  have hH_DU : shannonH (Ω.map (fun x => (D x, U x))) =
      shannonH (Ω.map (evalBinSpace 7 (binRref w))) := by
    rw [shannonH_evalBinSpace_cons]
    rw [shannonH_evalBinSpace_eq_of_rowSpace_eq ctx.ht Ω (k ++ [t]) w hsp_kt_w]
    exact (shannonH_evalBinSpace_eq_of_rowSpace_eq ctx.ht Ω (binRref w) w (binRref_spec 7 w hw_lt).2).symm
  have hH_pair : ∀ (x1 x2 : ℕ), binRowSpace 7 (k ++ [x1, x2]) = binRowSpace 7 (w ++ [v]) →
      shannonH (Ω.map (fun x => ((evalBinMask 7 x1 x, evalBinMask 7 x2 x), U x))) =
        shannonH (Ω.map (evalBinSpace 7 (binRref (w ++ [v])))) := by
    intro x1 x2 hsp_eq
    have h1 : shannonH (Ω.map (fun x => ((evalBinMask 7 x1 x, evalBinMask 7 x2 x), U x))) =
        shannonH (Ω.map (evalBinSpace 7 (k ++ [x1, x2]))) := by
      let fwd : (G × G) × (Fin k.length → G) → (Fin (k ++ [x1, x2]).length → G) := fun p0 j =>
        if h1 : j.1 < k.length then p0.2 ⟨j.1, h1⟩
        else if j.1 = k.length then p0.1.1 else p0.1.2
      let bwd : (Fin (k ++ [x1, x2]).length → G) → (G × G) × (Fin k.length → G) := fun a =>
        ((a ⟨k.length, by simp⟩, a ⟨k.length + 1, by simp⟩), fun j => a ⟨j.1, by simp; omega⟩)
      refine shannonH_map_eq_of_bij Ω _ _ fwd bwd (fun x => funext fun j => ?_) (fun x => ?_)
      · dsimp only [fwd, evalBinSpace, U]; split_ifs with h1 h2
        · simp [List.getElem_append_left h1]
        · simp [h2]
        · have hj : j.1 - k.length = 1 := by have := j.2; simp at this; omega
          simp [List.getElem_append_right (by omega : k.length ≤ j.1), hj]
      · refine Prod.ext (Prod.ext ?_ ?_) (funext fun j => ?_)
        · simp [bwd, evalBinSpace, List.getElem_append_right (le_refl k.length)]
        · simp [bwd, evalBinSpace, List.getElem_append_right (Nat.le_succ k.length)]
        · simp [bwd, evalBinSpace, U, List.getElem_append_left j.2]
    rw [h1, shannonH_evalBinSpace_eq_of_rowSpace_eq ctx.ht Ω (k ++ [x1, x2]) (w ++ [v]) hsp_eq]
    exact (shannonH_evalBinSpace_eq_of_rowSpace_eq ctx.ht Ω (binRref (w ++ [v])) (w ++ [v])
      (binRref_spec 7 _ (fun x hx => by rcases List.mem_append.mp hx with h | h; exact hw_lt x h; simp at h; subst h; exact hv)).2).symm
  have hH_ABU := hH_pair v (Nat.xor v t) hsp_kvvt_wv
  have hH_ADU := hH_pair v t hsp_kvt_wv
  have hH_BDU := hH_pair (Nat.xor v t) t hsp_kvtt_wv
  -- Now prove F.condVal (A, (D, U)) = ∑ c, C.p c * F.condVal (fv·Z | binRref fw · Z, C = c)!
  have hfw_src_lt : ∀ x ∈ w.map (· >>> 1), x < 64 := by
    intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hlt := hw_lt x hx; rw [Nat.shiftRight_eq_div_pow, pow_one]; omega
  obtain ⟨hrfw, hspfw⟩ := binRref_spec 6 (w.map (· >>> 1)) hfw_src_lt
  have hfw_lt : ∀ x ∈ fw, x < 64 := fun x hx => (hrfw.1 x hx).2
  have hsp_w_cfw : binRowSpace 7 w = binRowSpace 7 (1 :: fw.map (· <<< 1)) := by
    let ι : (Fin 6 → ZMod 2) →ₗ[ZMod 2] (Fin 7 → ZMod 2) :=
      { toFun := fun u i => Fin.cases 0 u i
        map_add' := fun u1 u2 => funext fun i => Fin.cases (by simp) (fun _ => rfl) i
        map_smul' := fun c u => funext fun i => Fin.cases (by simp) (fun _ => rfl) i }
    have hι_vec : ∀ q : ℕ, ι (binVec 6 q) = binVec 7 (q <<< 1) := fun q => by
      ext i; refine Fin.cases ?_ (fun j => ?_) i
      · simp [ι, binVec]
      · simp [ι, binVec, Nat.testBit_shiftLeft]
    have hdecomp : ∀ r : ℕ, binVec 7 r =
        (if r.testBit 0 then binVec 7 1 else 0) + binVec 7 ((r >>> 1) <<< 1) := fun r => by
      ext i; refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Pi.add_apply, binVec, Fin.val_zero, Nat.testBit_shiftLeft, show ¬(1 ≤ 0) by omega,
          decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, add_zero]
        by_cases h : r.testBit 0 = true
        · simp [h, binVec]
        · simp [h]
      · simp only [Pi.add_apply, binVec, Fin.val_succ, Nat.testBit_shiftLeft,
          show 1 ≤ j.1 + 1 by omega, decide_true, Bool.true_and, Nat.add_sub_cancel,
          Nat.testBit_shiftRight]
        have h10 : (1 : ℕ).testBit (j.1 + 1) = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; have : 2 ^ (j.1 + 1) ≥ 2 := by
            calc 2 ^ (j.1 + 1) = 2 * 2 ^ j.1 := by ring
              _ ≥ 2 * 1 := Nat.mul_le_mul_left 2 (Nat.one_le_pow _ _ (by norm_num))
              _ = 2 := by norm_num
          simp [Nat.div_eq_of_lt (by omega : 1 < 2 ^ (j.1 + 1))]
        by_cases h : r.testBit 0 = true
        · simp [h, binVec, h10, add_comm]
        · simp [h, add_comm]
    have himg : Submodule.map ι (binRowSpace 6 fw) = binRowSpace 7 (fw.map (· <<< 1)) := by
      unfold binRowSpace
      rw [Submodule.map_span]
      congr 1; ext v0; simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
      constructor
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨q <<< 1, ⟨q, hq, rfl⟩, hι_vec q⟩
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨binVec 6 q, ⟨q, hq, rfl⟩, hι_vec q⟩
    have himg_src : Submodule.map ι (binRowSpace 6 (w.map (· >>> 1))) =
        binRowSpace 7 ((w.map (· >>> 1)).map (· <<< 1)) := by
      unfold binRowSpace
      rw [Submodule.map_span]
      congr 1; ext v0; simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
      constructor
      · rintro ⟨_, ⟨q, ⟨r, hr, rfl⟩, rfl⟩, rfl⟩; exact ⟨(r >>> 1) <<< 1, ⟨r >>> 1, ⟨r, hr, rfl⟩, rfl⟩, hι_vec _⟩
      · rintro ⟨_, ⟨q, ⟨r, hr, rfl⟩, rfl⟩, rfl⟩; exact ⟨binVec 6 (r >>> 1), ⟨r >>> 1, ⟨r, hr, rfl⟩, rfl⟩, hι_vec _⟩
    have hfw_sh : binRowSpace 7 (fw.map (· <<< 1)) = binRowSpace 7 ((w.map (· >>> 1)).map (· <<< 1)) := by
      rw [← himg, hspfw, himg_src]
    apply le_antisymm
    · refine binRowSpace_mono (fun r hr => ?_)
      rw [hdecomp r]
      have h1in : binVec 7 1 ∈ binRowSpace 7 (1 :: fw.map (· <<< 1)) :=
        binRowSpace_subset_of_mem (List.mem_cons_self ..)
      have h2in : binVec 7 ((r >>> 1) <<< 1) ∈ binRowSpace 7 (1 :: fw.map (· <<< 1)) := by
        have hmem : binVec 7 ((r >>> 1) <<< 1) ∈ binRowSpace 7 ((w.map (· >>> 1)).map (· <<< 1)) :=
          binRowSpace_subset_of_mem (List.mem_map.mpr ⟨r >>> 1, List.mem_map.mpr ⟨r, hr, rfl⟩, rfl⟩)
        rw [← hfw_sh] at hmem
        exact (binRowSpace_mono (fun x hx => binRowSpace_subset_of_mem (List.mem_cons_of_mem 1 hx))) hmem
      split_ifs
      · exact Submodule.add_mem _ h1in h2in
      · simpa using h2in
    · refine binRowSpace_mono (fun x hx => ?_)
      rcases List.mem_cons.mp hx with rfl | hx_sh
      · exact binRowSpace_subset_of_mem h1_mem_w
      · have hx_mem : binVec 7 x ∈ binRowSpace 7 ((w.map (· >>> 1)).map (· <<< 1)) := by
          rw [← hfw_sh]; exact binRowSpace_subset_of_mem hx_sh
        refine (binRowSpace_mono (fun y hy => ?_)) hx_mem
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
        have h1 : binVec 7 r + (if r.testBit 0 then binVec 7 1 else 0) ∈ binRowSpace 7 w := by
          split_ifs
          · exact Submodule.add_mem _ (binRowSpace_subset_of_mem hr) (binRowSpace_subset_of_mem h1_mem_w)
          · simpa using binRowSpace_subset_of_mem hr
        have hcancel : binVec 7 r + (if r.testBit 0 then binVec 7 1 else 0) = binVec 7 ((r >>> 1) <<< 1) := by
          rw [hdecomp r]; ext i; simp only [Pi.add_apply]; exact zmod2_add_left_cancel _ _
        rwa [hcancel] at h1
  -- Show F.condVal (A, (D, U)) = F.condVal (A, (x 0, evalBinSpace 6 fw (x ∘ Fin.succ)))!
  have hF_bij : ctx.F.condVal (Ω.map (fun x => (A x, (D x, U x)))) =
      ctx.F.condVal (Ω.map (fun x => (A x, (x 0, evalBinSpace 6 fw (fun j => x j.succ))))) := by
    have hmap_kt : ∀ x, evalBinSpace 7 (k ++ [t]) x =
        (fun j : Fin (k ++ [t]).length => if h : j.1 < k.length then U x ⟨j.1, h⟩ else D x) := fun x =>
      funext fun j => by
        dsimp only [evalBinSpace, U, D]; split_ifs with h
        · simp [List.getElem_append_left h]
        · have hj : j.1 = k.length := by have := j.2; simp at this; omega
          simp [hj]
    have hmap_cfw : ∀ x : Fin 7 → G, evalBinSpace 7 (1 :: fw.map (· <<< 1)) x =
        (fun j : Fin (1 :: fw.map (· <<< 1)).length =>
          match j with
          | ⟨0, _⟩ => x 0
          | ⟨i + 1, hi⟩ => evalBinSpace 6 fw (fun l => x l.succ) ⟨i, by simp at hi; omega⟩) := fun x =>
      funext fun j => by
        rcases j with ⟨_ | i, hi⟩
        · simp only [evalBinSpace, evalBinMask, evalBinVec, List.get_eq_getElem, List.getElem_cons_zero]
          rw [Fin.sum_univ_succ]
          have h0 : (if binVec 7 1 0 = 1 then x 0 else 0) = x 0 := by simp [binVec]
          have htail : ∑ l : Fin 6, (if binVec 7 1 l.succ = 1 then x l.succ else 0) = 0 :=
            Finset.sum_eq_zero (fun l _ => by
              have hbit : (1 : ℕ).testBit (l.1 + 1) = false := by
                rw [Nat.testBit_eq_decide_div_mod_eq]
                have h2 : 2 ≤ 2 ^ (l.1 + 1) := by
                  calc 2 = 2 * 1 := by norm_num
                    _ ≤ 2 * 2 ^ l.1 := Nat.mul_le_mul_left 2 (Nat.one_le_pow _ _ (by norm_num))
                    _ = 2 ^ (l.1 + 1) := by ring
                simp [Nat.div_eq_of_lt (by omega : 1 < 2 ^ (l.1 + 1))]
              simp [binVec, hbit])
          rw [h0, htail, add_zero]
        · have hi' : i < fw.length := by simp at hi; omega
          simp only [evalBinSpace, evalBinMask, evalBinVec, List.get_eq_getElem, List.getElem_cons_succ, List.getElem_map]
          rw [Fin.sum_univ_succ]
          have h0 : (if binVec 7 (fw[i]'hi' <<< 1) 0 = 1 then x 0 else 0) = 0 := by
            simp [binVec]
          rw [h0, zero_add]
          refine Finset.sum_congr rfl (fun l _ => ?_)
          simp [binVec, Nat.testBit_shiftLeft]
    -- Factor both directions between (D x, U x) and (x 0, evalBinSpace 6 fw (x ∘ succ)) via rowSpace equality!
    have hsp_eq : binRowSpace 7 (k ++ [t]) = binRowSpace 7 (1 :: fw.map (· <<< 1)) := by
      rw [hsp_kt_w, hsp_w_cfw]
    -- Build explicit maps φ : G × (Fin k.length → G) → G × (Fin fw.length → G) and ψ in reverse!
    have h1 := exists_fn_of_mem_binRowSpace ctx.ht (k ++ [t]) (binVec 7 1)
      (by rw [hsp_eq]; exact binRowSpace_subset_of_mem (List.mem_cons_self ..))
    obtain ⟨f0, hf0⟩ := h1
    have h2 : ∀ i : Fin fw.length, ∃ fi : (Fin (k ++ [t]).length → G) → G,
        ∀ x, evalBinVec (binVec 7 (fw[i] <<< 1)) x = fi (evalBinSpace 7 (k ++ [t]) x) := fun i =>
      exists_fn_of_mem_binRowSpace ctx.ht (k ++ [t]) _
        (by rw [hsp_eq]; exact binRowSpace_subset_of_mem (List.mem_cons_of_mem 1 (List.mem_map.mpr ⟨fw[i], List.getElem_mem _, rfl⟩)))
    choose fi hfi using h2
    have h3 : ∀ j : Fin (k ++ [t]).length, ∃ gj : (Fin (1 :: fw.map (· <<< 1)).length → G) → G,
        ∀ x, evalBinVec (binVec 7 ((k ++ [t])[j])) x = gj (evalBinSpace 7 (1 :: fw.map (· <<< 1)) x) := fun j =>
      exists_fn_of_mem_binRowSpace ctx.ht (1 :: fw.map (· <<< 1)) _
        (by rw [← hsp_eq]; exact binRowSpace_subset_of_mem (List.getElem_mem _))
    choose gj hgj using h3
    let emb1 : G × (Fin k.length → G) → Fin (k ++ [t]).length → G :=
      fun du j => if h : j.1 < k.length then du.2 ⟨j.1, h⟩ else du.1
    let emb2 : G × (Fin fw.length → G) → Fin (1 :: fw.map (· <<< 1)).length → G :=
      fun cu j => match j with
        | ⟨0, _⟩ => cu.1
        | ⟨i + 1, hi⟩ => cu.2 ⟨i, by simp at hi; omega⟩
    let φ : G × (Fin k.length → G) → G × (Fin fw.length → G) :=
      fun du => (f0 (emb1 du), fun i => fi i (emb1 du))
    let ψ : G × (Fin fw.length → G) → G × (Fin k.length → G) :=
      fun cu => (gj ⟨k.length, by simp⟩ (emb2 cu), fun j => gj ⟨j.1, by simp⟩ (emb2 cu))
    have hφ : ∀ x, φ (D x, U x) = (x 0, evalBinSpace 6 fw (fun l => x l.succ)) := fun x => by
      have he1 : emb1 (D x, U x) = evalBinSpace 7 (k ++ [t]) x := (hmap_kt x).symm
      refine Prod.ext ?_ (funext fun i => ?_)
      · dsimp only [φ]; rw [he1, ← hf0 x]
        have := congrFun (hmap_cfw x) ⟨0, by simp⟩
        simpa [evalBinSpace, evalBinMask] using this
      · dsimp only [φ]; rw [he1, ← hfi i x]
        have := congrFun (hmap_cfw x) ⟨i.1 + 1, by simp⟩
        simpa [evalBinSpace, evalBinMask] using this
    have hψ : ∀ x, ψ (x 0, evalBinSpace 6 fw (fun l => x l.succ)) = (D x, U x) := fun x => by
      have he2 : emb2 (x 0, evalBinSpace 6 fw (fun l => x l.succ)) = evalBinSpace 7 (1 :: fw.map (· <<< 1)) x :=
        (hmap_cfw x).symm
      refine Prod.ext ?_ (funext fun j => ?_)
      · dsimp only [ψ]; rw [he2, ← hgj ⟨k.length, by simp⟩ x]
        simp [D, evalBinMask]
      · dsimp only [ψ]; rw [he2, ← hgj ⟨j.1, by simp⟩ x]
        simp [U, evalBinSpace, evalBinMask, List.getElem_append_left j.2]
    -- Use condVal invariance under bijective reindexing on support (via direct condSnd equality)!
    classical
    let J1 := Ω.map (fun x => (A x, (D x, U x)))
    let J2 := Ω.map (fun x => (A x, (x 0, evalBinSpace 6 fw (fun l => x l.succ))))
    have hJ2 : J2 = J1.map (fun p0 => (p0.1, φ p0.2)) := by
      unfold J1 J2; rw [FinLaw.map_comp]; congr 1; funext x; exact Prod.ext rfl (hφ x).symm
    have hJ1 : J1 = J2.map (fun p0 => (p0.1, ψ p0.2)) := by
      unfold J1 J2; rw [FinLaw.map_comp]; congr 1; funext x; exact Prod.ext rfl (hψ x).symm
    have hsnd_le : ∀ (L : FinLaw (G × (G × (Fin k.length → G))))
        (f : G × (Fin k.length → G) → G × (Fin fw.length → G))
        (g : G × (Fin fw.length → G) → G × (Fin k.length → G)),
        (∀ p0, 0 < L.p p0 → g (f p0.2) = p0.2) →
        ctx.F.condVal (L.map (fun p0 => (p0.1, f p0.2))) = ctx.F.condVal L := by
      intro L f g hgf
      let M := L.map (fun p0 => (p0.1, f p0.2))
      have hMp : ∀ a b, M.p (a, b) = if ∃ u, f u = b ∧ 0 < L.p (a, u) then L.p (a, g b) else 0 := by
        intro a b; unfold M; rw [FinLaw.map_p]
        by_cases hex : ∃ u, f u = b ∧ 0 < L.p (a, u)
        · simp only [hex, ↓reduceIte]
          obtain ⟨u0, hu0, hp0⟩ := hex
          have hgb : g b = u0 := by rw [← hu0]; exact hgf (a, u0) hp0
          rw [hgb, Finset.sum_eq_single (a, u0)]
          · intro ⟨a', u'⟩ hmem hne
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hmem
            rcases eq_or_lt_of_le (L.nonneg (a', u')) with h0 | hp'
            · exact h0.symm
            · exfalso; apply hne; refine Prod.ext hmem.1 ?_
              have := hgf (a', u') hp'; rw [hmem.2, hgb] at this; exact this.symm
          · intro hnot; exfalso; apply hnot; simp [hu0]
        · simp only [hex, ↓reduceIte]
          refine Finset.sum_eq_zero (fun ⟨a', u'⟩ hmem => ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hmem
          rcases eq_or_lt_of_le (L.nonneg (a', u')) with h0 | hp'
          · exact h0.symm
          · exfalso; exact hex ⟨u', hmem.2, hmem.1 ▸ hp'⟩
      have hMsnd : ∀ b, M.snd.p b = if ∃ u, f u = b ∧ 0 < L.snd.p u then L.snd.p (g b) else 0 := by
        intro b; rw [FinLaw.snd_p]
        by_cases hex : ∃ u, f u = b ∧ 0 < L.snd.p u
        · simp only [hex, ↓reduceIte]
          obtain ⟨u0, hu0, hp0⟩ := hex
          have hex_a : ∃ a, 0 < L.p (a, u0) := by
            by_contra hall; push Not at hall
            have : L.snd.p u0 = 0 := by
              rw [FinLaw.snd_p]; exact Finset.sum_eq_zero (fun a _ => le_antisymm (hall a) (L.nonneg _))
            linarith
          obtain ⟨a0, ha0⟩ := hex_a
          have hgb : g b = u0 := by rw [← hu0]; exact hgf (a0, u0) ha0
          rw [hgb, FinLaw.snd_p]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [hMp]
          by_cases hpa : 0 < L.p (a, u0)
          · have hex' : ∃ u, f u = b ∧ 0 < L.p (a, u) := ⟨u0, hu0, hpa⟩
            simp only [hex', ↓reduceIte, hgb]
          · have h0 : L.p (a, u0) = 0 := le_antisymm (not_lt.mp hpa) (L.nonneg _)
            split_ifs with h2
            · rw [hgb, h0]
            · exact h0.symm
        · simp only [hex, ↓reduceIte]
          refine Finset.sum_eq_zero (fun a _ => ?_)
          rw [hMp]; split_ifs with h2
          · obtain ⟨u, hu, hpa⟩ := h2
            exfalso; apply hex; refine ⟨u, hu, ?_⟩
            rw [FinLaw.snd_p]
            exact lt_of_lt_of_le hpa (Finset.single_le_sum (fun x _ => L.nonneg (x, u)) (Finset.mem_univ a))
          · rfl
      have hcond_eq : ∀ u, 0 < L.snd.p u → M.condSnd (f u) = L.condSnd u := by
        intro u hpu
        have hex_a : ∃ a, 0 < L.p (a, u) := by
          by_contra hall; push Not at hall
          have : L.snd.p u = 0 := by
            rw [FinLaw.snd_p]; exact Finset.sum_eq_zero (fun a _ => le_antisymm (hall a) (L.nonneg _))
          linarith
        obtain ⟨a0, ha0⟩ := hex_a
        have hgfu : g (f u) = u := hgf (a0, u) ha0
        have hex_u : ∃ u', f u' = f u ∧ 0 < L.snd.p u' := ⟨u, rfl, hpu⟩
        have hMpu : M.snd.p (f u) = L.snd.p u := by rw [hMsnd]; simp only [hex_u, ↓reduceIte, hgfu]
        have hMpos : 0 < M.snd.p (f u) := by rwa [hMpu]
        ext a; rw [M.condSnd_p_of_pos hMpos, L.condSnd_p_of_pos hpu, hMpu, hMp]
        by_cases hpa : 0 < L.p (a, u)
        · have hex_a' : ∃ u', f u' = f u ∧ 0 < L.p (a, u') := ⟨u, rfl, hpa⟩
          simp only [hex_a', ↓reduceIte, hgfu]
        · have h0 : L.p (a, u) = 0 := le_antisymm (not_lt.mp hpa) (L.nonneg _)
          split_ifs with h2
          · rw [hgfu, h0]
          · simp [h0]
      unfold AdmissiblePenalty.condVal
      have hsum_filt : ∑ b, M.snd.p b * ctx.F.val (M.condSnd b) =
          ∑ b ∈ (Finset.univ.filter (fun u => 0 < L.snd.p u)).image f, M.snd.p b * ctx.F.val (M.condSnd b) := by
        refine (Finset.sum_subset (Finset.subset_univ _) (fun b _ hnot => ?_)).symm
        have h0 : M.snd.p b = 0 := by
          rw [hMsnd]
          have hnex : ¬∃ u, f u = b ∧ 0 < L.snd.p u := by
            rintro ⟨u, rfl, hpu⟩
            exact hnot (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hpu⟩, rfl⟩)
          simp only [hnex, ↓reduceIte]
        rw [h0, zero_mul]
      rw [hsum_filt, Finset.sum_image]
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        split_ifs with hpu
        · have hex_a : ∃ a, 0 < L.p (a, u) := by
            by_contra hall; push Not at hall
            have : L.snd.p u = 0 := by
              rw [FinLaw.snd_p]; exact Finset.sum_eq_zero (fun a _ => le_antisymm (hall a) (L.nonneg _))
            linarith
          obtain ⟨a0, ha0⟩ := hex_a
          have hex_u : ∃ u', f u' = f u ∧ 0 < L.snd.p u' := ⟨u, rfl, hpu⟩
          rw [hMsnd]; simp only [hex_u, ↓reduceIte, hgf (a0, u) ha0, hcond_eq u hpu]
        · have : L.snd.p u = 0 := le_antisymm (not_lt.mp hpu) (L.snd.nonneg u)
          simp [this]
      · intro u1 hu1 u2 hu2 heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
        have ex : ∀ u, 0 < L.snd.p u → ∃ a, 0 < L.p (a, u) := fun u hu => by
          by_contra hall; push Not at hall
          have : L.snd.p u = 0 := by
            rw [FinLaw.snd_p]; exact Finset.sum_eq_zero (fun a _ => le_antisymm (hall a) (L.nonneg _))
          linarith
        obtain ⟨a1, ha1⟩ := ex u1 hu1
        obtain ⟨a2, ha2⟩ := ex u2 hu2
        have h1 := hgf (a1, u1) ha1
        have h2 := hgf (a2, u2) ha2
        dsimp only at h1 h2
        rw [heq] at h1; rw [← h1, h2]
    change ctx.F.condVal J1 = ctx.F.condVal J2
    rw [hJ2]
    refine (hsnd_le J1 φ ψ (fun p0 hp0 => ?_)).symm
    unfold J1 at hp0; rw [FinLaw.map_p] at hp0
    have hex : ∃ x, (A x, (D x, U x)) = p0 := by
      by_contra hall; push Not at hall
      have : Finset.univ.filter (fun x => (A x, (D x, U x)) = p0) = ∅ := by
        ext x; simp [hall x]
      rw [this, Finset.sum_empty] at hp0; linarith
    obtain ⟨x, rfl⟩ := hex
    simp only [hφ x, hψ x]
  -- Evaluate F.condVal (A, (x 0, evalBinSpace 6 fw (x ∘ succ))) using translation invariance!
  have hF_eval : ctx.F.condVal (Ω.map (fun x => (A x, (x 0, evalBinSpace 6 fw (fun l => x l.succ))))) =
      ∑ c : G, ctx.C.p c * ctx.F.condVal ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map
        (fun z => (evalBinMask 6 fv z, evalBinSpace 6 (binRref fw) z))) := by
    classical
    let K := Ω.map (fun x => (A x, (x 0, evalBinSpace 6 fw (fun l => x l.succ))))
    have hA_split : ∀ x : Fin 7 → G,
        A x = (if v.testBit 0 then x 0 else 0) + evalBinMask 6 fv (fun l => x l.succ) := fun x => by
      dsimp only [A, evalBinMask, evalBinVec, fv]
      rw [Fin.sum_univ_succ]
      refine congrArg₂ (· + ·) ?_ ?_
      · simp only [binVec, Fin.val_zero]; by_cases h : v.testBit 0 = true <;> simp [h]
      · refine Finset.sum_congr rfl (fun l _ => ?_)
        simp [binVec, Nat.testBit_shiftRight, add_comm]
    let e7 : (Fin 7 → G) ≃ G × (Fin 6 → G) :=
      { toFun := fun x => (x 0, fun j => x j.succ)
        invFun := fun p0 => Fin.cons p0.1 p0.2
        left_inv := fun x => funext fun i => Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨_, _⟩ => rfl }
    have hKp : ∀ (a c : G) (u : Fin fw.length → G),
        K.p (a, (c, u)) = ctx.C.p c *
          ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun z => (evalBinMask 6 fv z, evalBinSpace 6 fw z))).p
            (a - (if v.testBit 0 then c else 0), u) := by
      intro a c u
      unfold K; rw [FinLaw.map_p, FinLaw.map_p, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
      rw [Fintype.sum_equiv e7 _ (fun p0 : G × (Fin 6 → G) =>
        if (A (e7.symm p0), (p0.1, evalBinSpace 6 fw p0.2)) = (a, (c, u)) then
          ctx.C.p p0.1 * ∏ j : Fin 6, (ctx.P p0.1).p (p0.2 j) else 0) (fun x => by
            dsimp only [Ω, jointCZ]
            rw [e7.symm_apply_apply]; rfl)]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single c]
      · refine Finset.sum_congr rfl (fun z _ => ?_)
        have hA' : A (e7.symm (c, z)) = (if v.testBit 0 then c else 0) + evalBinMask 6 fv z := hA_split (e7.symm (c, z))
        rw [hA', FinLaw.pi_p]
        have heq_iff : ((if v.testBit 0 then c else 0) + evalBinMask 6 fv z = a ∧ evalBinSpace 6 fw z = u) ↔
            (evalBinMask 6 fv z = a - (if v.testBit 0 then c else 0) ∧ evalBinSpace 6 fw z = u) := by
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨eq_sub_of_add_eq' h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, add_sub_cancel], h2⟩
        simp only [Prod.mk.injEq, true_and]
        exact ite_congr (propext heq_iff) (fun _ => rfl) (fun _ => rfl)
      · intro c' _ hne
        refine Finset.sum_eq_zero (fun z _ => ?_)
        simp [Prod.mk.injEq, hne]
      · intro h; exact (h (Finset.mem_univ c)).elim
    have hKsnd : ∀ (c : G) (u : Fin fw.length → G),
        K.snd.p (c, u) = ctx.C.p c *
          ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun z => (evalBinMask 6 fv z, evalBinSpace 6 fw z))).snd.p u := by
      intro c u
      rw [FinLaw.snd_p, FinLaw.snd_p, Finset.mul_sum]
      simp_rw [hKp]
      let eTr : G ≃ G := Equiv.subRight (if v.testBit 0 then c else 0)
      exact Fintype.sum_equiv eTr _ _ (fun a => rfl)
    have hfw_rref : ∀ c : G,
        ctx.F.condVal ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun z => (evalBinMask 6 fv z, evalBinSpace 6 (binRref fw) z))) =
        ctx.F.condVal ((FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun z => (evalBinMask 6 fv z, evalBinSpace 6 fw z))) := fun c =>
      ctx.condVal_evalBinSpace_eq_of_rowSpace_eq (ctx.P c) fv (binRref fw) fw (binRref_spec 6 fw hfw_lt).2
    simp_rw [hfw_rref]
    unfold AdmissiblePenalty.condVal
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    change K.snd.p (c, u) * ctx.F.val (K.condSnd (c, u)) = _
    rw [hKsnd, mul_assoc]
    rcases eq_or_lt_of_le (ctx.C.nonneg c) with hc0 | hcpos
    · simp [← hc0]
    · set Jc := (FinLaw.pi (fun _ : Fin 6 => ctx.P c)).map (fun z => (evalBinMask 6 fv z, evalBinSpace 6 fw z))
      rcases eq_or_lt_of_le (Jc.snd.nonneg u) with hu0 | hupos
      · simp [← hu0]
      · congr 2
        have hKpos : 0 < K.snd.p (c, u) := by rw [hKsnd]; exact mul_pos hcpos hupos
        have hcond : K.condSnd (c, u) = (Jc.condSnd u).translate (if v.testBit 0 then c else 0) := by
          ext a
          rw [K.condSnd_p_of_pos hKpos, FinLaw.translate_p, Jc.condSnd_p_of_pos hupos, hKp, hKsnd]
          exact mul_div_mul_left _ _ (ne_of_gt hcpos)
        rw [hcond, ctx.F.translate_inv]
  rw [hH_k, hH_AU, hH_BU, hH_DU, hH_ABU, hH_ADU, hH_BDU, hF_bij, hF_eval] at havg
  have hmul := mul_le_mul_of_nonneg_left havg (by norm_num : (0 : ℝ) ≤ 80)
  unfold semU semR goalVal
  dsimp only
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hlen_cancel :
      ((a80 : ℝ) + (b80 : ℝ)) * (((binRref (k ++ [v])).length : ℝ) * ctx.h0) +
      ((a80 : ℝ) + (b80 : ℝ)) * (((binRref (k ++ [Nat.xor v t])).length : ℝ) * ctx.h0) +
      (-(a80 : ℝ) - 2 * (b80 : ℝ)) * (((binRref (w ++ [v])).length : ℝ) * ctx.h0) +
      (2 * (b80 : ℝ)) * (((binRref w).length : ℝ) * ctx.h0) +
      (-(a80 : ℝ) - 2 * (b80 : ℝ)) * (((binRref k).length : ℝ) * ctx.h0) = 0 := by
    rw [show ((binRref (k ++ [v])).length : ℝ) = (k.length : ℝ) + 1 by exact_mod_cast hlen_kv,
        show ((binRref (k ++ [Nat.xor v t])).length : ℝ) = (k.length : ℝ) + 1 by exact_mod_cast hlen_kvt,
        show ((binRref (w ++ [v])).length : ℝ) = (k.length : ℝ) + 2 by exact_mod_cast hlen_wv,
        show ((binRref w).length : ℝ) = (k.length : ℝ) + 1 by exact_mod_cast (hlen_w.trans hlen),
        show ((binRref k).length : ℝ) = (k.length : ℝ) by exact_mod_cast hlen_k]
    ring
  linarith

/-! ### Accumulator valuation and soundness of `verifyBinCert` -/

noncomputable def binValH (hReps : BitTrie (List ℕ)) (oid : ℕ) : ℝ :=
  match BitTrie.get 5 oid hReps with
  | some rep => ctx.semH rep
  | none => 0

noncomputable def binValU (uReps : BitTrie (List ℕ)) (oid : ℕ) : ℝ :=
  match BitTrie.get 5 oid uReps with
  | some rep => ctx.semU6 rep
  | none => 0

noncomputable def binValR (rReps : BitTrie (List ℕ × ℕ)) (oid : ℕ) : ℝ :=
  match BitTrie.get 5 oid rReps with
  | some (rw, rv) => ctx.semR rw rv
  | none => 0

noncomputable def binPhi (hReps uReps : BitTrie (List ℕ)) (rReps : BitTrie (List ℕ × ℕ))
    (acc : BinAcc) : ℝ :=
  (acc.xvar : ℝ) * ctx.xvarVal + (acc.svar : ℝ) * ctx.svarVal + (acc.goal : ℝ) * ctx.goalVal +
  trieSum (ctx.binValH hReps) 5 acc.hAcc +
  trieSum (ctx.binValU uReps) 5 acc.uAcc +
  trieSum (ctx.binValR rReps) 5 acc.rAcc

lemma binPhi_empty (hReps uReps : BitTrie (List ℕ)) (rReps : BitTrie (List ℕ × ℕ)) :
    ctx.binPhi hReps uReps rReps BinAcc.empty = 0 := by
  unfold binPhi BinAcc.empty
  simp [trieSum_empty]

lemma binPhi_merge (hReps uReps : BitTrie (List ℕ)) (rReps : BitTrie (List ℕ × ℕ))
    (a b : BinAcc) :
    ctx.binPhi hReps uReps rReps (BinAcc.merge a b) =
      ctx.binPhi hReps uReps rReps a + ctx.binPhi hReps uReps rReps b := by
  unfold binPhi BinAcc.merge
  rw [trieSum_merge, trieSum_merge, trieSum_merge]
  push_cast; ring

lemma addHWits_phi (hReps uReps : BitTrie (List ℕ)) (rReps : BitTrie (List ℕ × ℕ))
    (wt c : ℤ) : ∀ (wits : HWits) (acc : BinAcc),
    (∀ p ∈ wits, p.1 < 32) →
    ctx.binPhi hReps uReps rReps (addHWits wt c wits acc) =
      ctx.binPhi hReps uReps rReps acc +
        (wt : ℝ) * (c : ℝ) * (wits.map (fun p => ctx.binValH hReps p.1)).sum := by
  intro wits
  induction wits with
  | nil => intro acc _; simp [addHWits]
  | cons p rest ih =>
    intro acc hlt
    have hp : p.1 < 32 := hlt p (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.1 < 32 := fun q hq => hlt q (List.mem_cons_of_mem _ hq)
    simp only [addHWits, List.foldl_cons, List.map_cons, List.sum_cons]
    have hstep := ih { acc with hAcc := BitTrie.addAt 5 p.1 (wt * c) acc.hAcc } hrest
    dsimp only [addHWits] at hstep
    rw [hstep]
    unfold binPhi
    rw [trieSum_addAt (ctx.binValH hReps) 5 p.1 (by norm_num; exact hp) (wt * c) acc.hAcc]
    push_cast; ring

lemma checkAndAddH_spec (hReps uReps : BitTrie (List ℕ)) (rReps : BitTrie (List ℕ × ℕ))
    (w : List ℕ) (hw : ∀ x ∈ w, x < 64) (wits : HWits) (wt c : ℤ) (acc acc' : BinAcc)
    (h : checkAndAddH hReps w wits wt c acc = some acc') :
    ctx.binPhi hReps uReps rReps acc' =
      ctx.binPhi hReps uReps rReps acc + (wt : ℝ) * (c : ℝ) * ctx.semH w := by
  unfold checkAndAddH at h
  split_ifs at h with hchk
  simp only [Option.some.injEq] at h; subst h
  obtain ⟨hlt, hsum⟩ := ctx.semH_of_checkHWitList hReps w hw wits hchk
  rw [ctx.addHWits_phi hReps uReps rReps wt c wits acc hlt]
  have hmap_eq : (wits.map (fun p => ctx.binValH hReps p.1)).sum =
      (wits.map (fun p => match BitTrie.get 5 p.1 hReps with | some rep => ctx.semH rep | none => 0)).sum := rfl
  rw [hmap_eq, ← hsum]

lemma checkAndAddU_spec (hinner : inner = true)
    (hReps uReps : BitTrie (List ℕ)) (rReps : BitTrie (List ℕ × ℕ))
    (w0 : List ℕ) (hw0 : ∀ x ∈ w0, x < 128) (uw : UWit) (wt c : ℤ) (acc acc' : BinAcc)
    (h : checkAndAddU hReps uReps w0 uw wt c acc = some acc') :
    ctx.binPhi hReps uReps rReps acc' =
      ctx.binPhi hReps uReps rReps acc + (wt : ℝ) * (c : ℝ) * ctx.semU w0 := by
  unfold checkAndAddU at h
  dsimp only at h
  set w := binRref w0
  set p := binRref (w.map (· >>> 1))
  obtain ⟨hrw, _⟩ := binRref_spec 7 w0 hw0
  have hp_src_lt : ∀ x ∈ w.map (· >>> 1), x < 64 := by
    intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hlt := (hrw.1 x hx).2; rw [Nat.shiftRight_eq_div_pow, pow_one]; omega
  obtain ⟨hrp, hspp⟩ := binRref_spec 6 (w.map (· >>> 1)) hp_src_lt
  have hp_lt : ∀ x ∈ p, x < 64 := fun x hx => (hrp.1 x hx).2
  by_cases h1 : w.contains 1 = true
  · simp only [h1, ↓reduceIte] at h
    by_cases hlen : (w.length != p.length + 1) = true
    · simp [hlen] at h
    · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h
      have hlen_eq : w.length = p.length + 1 := by simpa using hlen
      cases uw with
      | inW hw =>
        dsimp only at h
        split_ifs at h with hchk
        simp only [Option.some.injEq] at h; subst h
        have hadd := ctx.checkAndAddH_spec hReps uReps rReps p hp_lt hw wt c
          { acc with svar := acc.svar + wt * c, xvar := acc.xvar - wt * c }
          (addHWits wt c hw { acc with svar := acc.svar + wt * c, xvar := acc.xvar - wt * c })
          (by unfold checkAndAddH; simp [hchk])
        rw [hadd]
        have hU := ctx.semU_of_mem_one w0 hw0 h1 hlen_eq
        have hHp : ctx.semH p = ctx.semH (w.map (· >>> 1)) :=
          ctx.semH_eq_of_rowSpace_eq p (w.map (· >>> 1)) hp_lt hp_src_lt hspp
        rw [hU, ← hHp]
        unfold binPhi; push_cast; ring
      | _ => simp at h
  · have h1f : w.contains 1 = false := by cases hc : w.contains 1 <;> simp_all
    simp only [h1f, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hlen : (w.length != p.length) = true
    · simp [hlen] at h
    · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h
      have hlen_eq : w.length = p.length := by simpa using hlen
      have hU := ctx.semU_of_not_mem_one hinner w0 hw0 h1f hlen_eq
      have hUp : ctx.semU6 p = ctx.semU6 (w.map (· >>> 1)) :=
        ctx.semU6_eq_of_rowSpace_eq p (w.map (· >>> 1)) hp_lt hp_src_lt hspp
      by_cases hemp : w.isEmpty = true
      · simp only [hemp, ↓reduceIte] at h
        cases uw with
        | empty =>
          simp only [Option.some.injEq] at h; subst h
          have hw_nil : w = [] := List.isEmpty_iff.mp hemp
          have hp_nil : p = [] := by
            dsimp only [p]; rw [hw_nil]; rfl
          have hU0 : ctx.semU6 p = 0 := by
            rw [hp_nil]; unfold semU6; dsimp only
            have hrb : binRref ([] : List ℕ) = [] := rfl
            have h0 : (([] : List ℕ).length : ℝ) = 0 := by simp
            rw [hrb, h0, zero_mul, sub_zero]
            let : Subsingleton (Fin ([] : List ℕ).length → G) := ⟨fun _ _ => funext fun j => Fin.elim0 j⟩
            exact shannonH_eq_zero_of_subsingleton _
          rw [hU, ← hUp, hU0, mul_zero, add_zero]
        | _ => simp at h
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hunit : (binPopcount (binSupport p) == 1) = true
        · simp only [hunit, ↓reduceIte] at h
          have hp1 : binPopcount (binSupport p) = 1 := by simpa using hunit
          have hne : p ≠ [] := by
            intro hnil; rw [hnil] at hp1; revert hp1; decide
          cases uw with
          | unit =>
            dsimp only at h
            split_ifs at h with hmod
            simp only [Option.some.injEq] at h; subst h
            have heven : c % 2 = 0 := by simpa using hmod
            have hdiv : ((c / 2 : ℤ) : ℝ) = (c : ℝ) / 2 := by
              have hc2 : 2 * (c / 2) = c := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero heven)
              have hcast : (2 : ℝ) * ((c / 2 : ℤ) : ℝ) = (c : ℝ) := by exact_mod_cast hc2
              linarith
            rw [hU, ctx.semU6_unit (w.map (· >>> 1)) hp_src_lt hne hp1]
            unfold binPhi; push_cast; rw [hdiv]; ring
          | _ => simp at h
        · simp only [hunit, Bool.false_eq_true, ↓reduceIte] at h
          cases uw with
          | orb oid order =>
            dsimp only at h
            split_ifs at h with hcond
            cases hget : BitTrie.get 5 oid uReps with
            | none => simp [hget] at h
            | some rep =>
              simp only [hget] at h
              split_ifs at h with hrep
              simp only [Option.some.injEq] at h; subst h
              simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hcond hrep
              rcases hcond with ⟨⟨⟨hnd, hord_len⟩, hord_bits⟩, hoid_lt⟩
              have hnd' : order.Nodup := (listNodup_iff_nodup order).mp hnd
              have hval : ctx.binValU uReps oid = ctx.semU6 p := by
                unfold binValU; rw [hget, ← hrep]
                have hmap_lt : ∀ x ∈ p.map (binRelabel order), x < 64 := by
                  intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
                  have hord_lt : ∀ i ∈ order, i < 6 := by
                    intro i hi
                    have hb := hord_bits i hi
                    have htb : (binSupport p).testBit i = true := by
                      rw [Nat.testBit_eq_decide_div_mod_eq]
                      simp only [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, bne_iff_ne, ne_eq] at hb
                      have hlt2 := Nat.mod_lt (binSupport p / 2 ^ i) (by norm_num : 0 < 2)
                      simp [show binSupport p / 2 ^ i % 2 = 1 by omega]
                    by_contra hge; push Not at hge
                    have hlt6 : binSupport p < 64 := binSupport_lt_two_pow 6 p hp_lt
                    have := testBit_eq_false_of_lt64 hlt6 hge
                    simp [htb] at this
                  have hlen6 : order.length ≤ 6 := by
                    have hsub : order.toFinset ⊆ Finset.range 6 := fun i hi =>
                      Finset.mem_range.mpr (hord_lt i (List.mem_toFinset.mp hi))
                    have hc := Finset.card_le_card hsub
                    rw [Finset.card_range, List.toFinset_card_of_nodup hnd'] at hc; exact hc
                  by_contra hge; push Not at hge
                  have hpos : 0 < binRelabel order x := by omega
                  have hb_ge : 6 ≤ Nat.log2 (binRelabel order x) := (Nat.le_log2 (Nat.ne_of_gt hpos)).mpr (by omega)
                  have htb := Nat.testBit_log2 (Nat.ne_of_gt hpos)
                  rw [binRelabel_eq_sum order x hnd'] at htb
                  simp [show ¬(Nat.log2 (binRelabel order x) < order.length) by omega] at htb
                dsimp only
                rw [ctx.semU6_eq_of_rowSpace_eq (binRref (p.map (binRelabel order))) (p.map (binRelabel order))
                  (fun x hx => ((binRref_spec 6 _ hmap_lt).1.1 x hx).2) hmap_lt (binRref_spec 6 _ hmap_lt).2]
                exact ctx.semU6_relabel p hp_lt order hnd' hord_len hord_bits
              rw [hU, ← hUp, ← hval]
              unfold binPhi
              rw [trieSum_addAt (ctx.binValU uReps) 5 oid (by norm_num; exact hoid_lt) (wt * c) acc.uAcc]
              push_cast; ring
          | _ => simp at h

lemma checkAndAddR_spec (hReps uReps : BitTrie (List ℕ)) (rReps : BitTrie (List ℕ × ℕ))
    (w : List ℕ) (v : ℕ) (hw : ∀ x ∈ w, x < 64) (hv : v < 64) (rw : RWit) (wt c : ℤ) (acc acc' : BinAcc)
    (h : checkAndAddR rReps w v rw wt c acc = some acc') :
    ctx.binPhi hReps uReps rReps acc' =
      ctx.binPhi hReps uReps rReps acc + (wt : ℝ) * (c : ℝ) * ctx.semR w v := by
  unfold checkAndAddR at h
  cases hpost : binPosterior w v with
  | none => simp [hpost] at h
  | some p =>
    rcases p with ⟨pw, pv⟩
    simp only [hpost] at h
    obtain ⟨hpw_lt, hpv_lt, hR_eq⟩ := ctx.semR_eq_posterior w v hw hv pw pv hpost
    by_cases hunit : (pw.isEmpty && binPopcount pv == 1) = true
    · simp only [hunit, ↓reduceIte] at h
      cases rw with
      | none =>
        simp only [Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hunit
        rw [hR_eq, hunit.1, ctx.semR_unit_zero pv hpv_lt hunit.2, mul_zero, add_zero]
      | some _ => simp at h
    · simp only [hunit, Bool.false_eq_true, ↓reduceIte] at h
      cases rw with
      | none => simp at h
      | some p0 =>
        rcases p0 with ⟨oid, order⟩
        dsimp only at h
        split_ifs at h with hcond
        cases hget : BitTrie.get 5 oid rReps with
        | none => simp [hget] at h
        | some rep =>
          rcases rep with ⟨rwRep, rvRep⟩
          simp only [hget] at h
          split_ifs at h with hrep
          simp only [Option.some.injEq] at h; subst h
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hcond hrep
          rcases hcond with ⟨⟨⟨hnd, hord_len⟩, hord_bits⟩, hoid_lt⟩
          have hnd' : order.Nodup := (listNodup_iff_nodup order).mp hnd
          have hval : ctx.binValR rReps oid = ctx.semR pw pv := by
            unfold binValR; rw [hget, ← hrep.1, ← hrep.2]
            exact ctx.semR_relabel pw pv hpw_lt hpv_lt order hnd' hord_len hord_bits
          rw [hR_eq, ← hval]
          unfold binPhi
          rw [trieSum_addAt (ctx.binValR rReps) 5 oid (by norm_num; exact hoid_lt) (wt * c) acc.rAcc]
          push_cast; ring

/-- Every valid row step of `stepBinRow` increases `binPhi` (nonnegative inequality). -/
lemma stepBinRow_mono (hReps uReps : BitTrie (List ℕ)) (rReps : BitTrie (List ℕ × ℕ))
    (item : ℤ × BinRow) (hmask : BinRow.masksValid item.2 = true) (acc acc' : BinAcc)
    (hstep : stepBinRow inner hReps uReps rReps item acc = some acc') :
    ctx.binPhi hReps uReps rReps acc ≤ ctx.binPhi hReps uReps rReps acc' := by
  rcases item with ⟨wt, row⟩
  unfold stepBinRow at hstep
  dsimp only at hstep
  by_cases hwt : wt ≤ 0
  · simp [hwt] at hstep
  · simp only [hwt, ↓reduceIte] at hstep
    have hwt_pos : (0 : ℝ) < (wt : ℝ) := by exact_mod_cast (not_le.mp hwt)
    have hwt_nn : (0 : ℝ) ≤ (wt : ℝ) := le_of_lt hwt_pos
    have hbind : ∀ {α : Type} (o : Option α) (f : α → Option BinAcc),
        (o >>= f) = some acc' → ∃ x, o = some x ∧ f x = some acc' := fun o f hb => by
      cases o with | none => simp at hb | some x => exact ⟨x, rfl, hb⟩
    cases row with
    | sub w0 z0 k0 hw hz hk hwz =>
      dsimp only [BinRow.masksValid] at hmask
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hmask
      rcases hmask with ⟨⟨hw0, hz0⟩, hk0⟩
      dsimp only at hstep
      split_ifs at hstep with hcond
      · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        rcases hcond with ⟨⟨hkw, hkz⟩, hdim⟩
        obtain ⟨a1, h1, hstep⟩ := hbind _ _ hstep
        obtain ⟨a2, h2, hstep⟩ := hbind _ _ hstep
        obtain ⟨a3, h3, h4⟩ := hbind _ _ hstep
        have hw_lt : ∀ x ∈ binRref w0, x < 64 := fun x hx => ((binRref_spec 6 w0 hw0).1.1 x hx).2
        have hz_lt : ∀ x ∈ binRref z0, x < 64 := fun x hx => ((binRref_spec 6 z0 hz0).1.1 x hx).2
        have hk_lt : ∀ x ∈ binRref k0, x < 64 := fun x hx => ((binRref_spec 6 k0 hk0).1.1 x hx).2
        have hwz_lt : ∀ x ∈ binRref (binRref w0 ++ binRref z0), x < 64 := fun x hx =>
          ((binRref_spec 6 _ (fun y hy => by rcases List.mem_append.mp hy with h | h; exact hw_lt y h; exact hz_lt y h)).1.1 x hx).2
        rw [ctx.checkAndAddH_spec hReps uReps rReps _ hwz_lt _ _ _ _ _ h4,
            ctx.checkAndAddH_spec hReps uReps rReps _ hk_lt _ _ _ _ _ h3,
            ctx.checkAndAddH_spec hReps uReps rReps _ hz_lt _ _ _ _ _ h2,
            ctx.checkAndAddH_spec hReps uReps rReps _ hw_lt _ _ _ _ _ h1]
        have hsub := ctx.bin_sub_ineq w0 z0 k0 hw0 hz0 hk0 hkw hkz hdim
        have hHw : ctx.semH (binRref w0) = ctx.semH w0 :=
          ctx.semH_eq_of_rowSpace_eq _ _ hw_lt hw0 (binRref_spec 6 w0 hw0).2
        have hHz : ctx.semH (binRref z0) = ctx.semH z0 :=
          ctx.semH_eq_of_rowSpace_eq _ _ hz_lt hz0 (binRref_spec 6 z0 hz0).2
        have hHk : ctx.semH (binRref k0) = ctx.semH k0 :=
          ctx.semH_eq_of_rowSpace_eq _ _ hk_lt hk0 (binRref_spec 6 k0 hk0).2
        have hHwz : ctx.semH (binRref (binRref w0 ++ binRref z0)) = ctx.semH (w0 ++ z0) := by
          refine ctx.semH_eq_of_rowSpace_eq _ _ hwz_lt
            (fun y hy => by rcases List.mem_append.mp hy with h | h; exact hw0 y h; exact hz0 y h) ?_
          rw [(binRref_spec 6 _ (fun y hy => by rcases List.mem_append.mp hy with h | h; exact hw_lt y h; exact hz_lt y h)).2,
              binRowSpace_append, (binRref_spec 6 w0 hw0).2, (binRref_spec 6 z0 hz0).2, ← binRowSpace_append]
        rw [hHw, hHz, hHk, hHwz]; push_cast
        nlinarith
    | usub w0 z0 k0 uw uz uk uwz =>
      dsimp only [BinRow.masksValid] at hmask
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hmask
      rcases hmask with ⟨⟨hw0, hz0⟩, hk0⟩
      dsimp only at hstep
      by_cases hin : inner = true
      · simp only [hin, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
        split_ifs at hstep with hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        rcases hcond with ⟨⟨hkw, hkz⟩, hdim⟩
        obtain ⟨a1, h1, hstep⟩ := hbind _ _ hstep
        obtain ⟨a2, h2, hstep⟩ := hbind _ _ hstep
        obtain ⟨a3, h3, h4⟩ := hbind _ _ hstep
        have hw_lt : ∀ x ∈ binRref w0, x < 128 := fun x hx => ((binRref_spec 7 w0 hw0).1.1 x hx).2
        have hz_lt : ∀ x ∈ binRref z0, x < 128 := fun x hx => ((binRref_spec 7 z0 hz0).1.1 x hx).2
        have hk_lt : ∀ x ∈ binRref k0, x < 128 := fun x hx => ((binRref_spec 7 k0 hk0).1.1 x hx).2
        have hwz_lt : ∀ x ∈ binRref (binRref w0 ++ binRref z0), x < 128 := fun x hx =>
          ((binRref_spec 7 _ (fun y hy => by rcases List.mem_append.mp hy with h | h; exact hw_lt y h; exact hz_lt y h)).1.1 x hx).2
        rw [ctx.checkAndAddU_spec hin hReps uReps rReps _ hwz_lt _ _ _ _ _ h4,
            ctx.checkAndAddU_spec hin hReps uReps rReps _ hk_lt _ _ _ _ _ h3,
            ctx.checkAndAddU_spec hin hReps uReps rReps _ hz_lt _ _ _ _ _ h2,
            ctx.checkAndAddU_spec hin hReps uReps rReps _ hw_lt _ _ _ _ _ h1]
        have hsub := ctx.bin_usub_ineq w0 z0 k0 hw0 hz0 hk0 hkw hkz hdim
        have hUw : ctx.semU (binRref w0) = ctx.semU w0 :=
          ctx.semU_eq_of_rowSpace_eq _ _ hw_lt hw0 (binRref_spec 7 w0 hw0).2
        have hUz : ctx.semU (binRref z0) = ctx.semU z0 :=
          ctx.semU_eq_of_rowSpace_eq _ _ hz_lt hz0 (binRref_spec 7 z0 hz0).2
        have hUk : ctx.semU (binRref k0) = ctx.semU k0 :=
          ctx.semU_eq_of_rowSpace_eq _ _ hk_lt hk0 (binRref_spec 7 k0 hk0).2
        have hUwz : ctx.semU (binRref (binRref w0 ++ binRref z0)) = ctx.semU (w0 ++ z0) := by
          refine ctx.semU_eq_of_rowSpace_eq _ _ hwz_lt
            (fun y hy => by rcases List.mem_append.mp hy with h | h; exact hw0 y h; exact hz0 y h) ?_
          rw [(binRref_spec 7 _ (fun y hy => by rcases List.mem_append.mp hy with h | h; exact hw_lt y h; exact hz_lt y h)).2,
              binRowSpace_append, (binRref_spec 7 w0 hw0).2, (binRref_spec 7 z0 hz0).2, ← binRowSpace_append]
        rw [hUw, hUz, hUk, hUwz]; push_cast
        nlinarith
      · have hinf : inner = false := by cases inner <;> simp_all
        simp [hinf] at hstep
    | uminfo w0 hp uw =>
      dsimp only [BinRow.masksValid] at hmask
      simp only [List.all_eq_true, decide_eq_true_eq] at hmask
      dsimp only at hstep
      by_cases hin : inner = true
      · simp only [hin, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
        split_ifs at hstep with h1w
        have h1f : (binRref w0).contains 1 = false := by cases hc : (binRref w0).contains 1 <;> simp_all
        obtain ⟨a1, h1, h2⟩ := hbind _ _ hstep
        have hw_lt : ∀ x ∈ binRref w0, x < 128 := fun x hx => ((binRref_spec 7 w0 hmask).1.1 x hx).2
        have hp_src_lt : ∀ x ∈ (binRref w0).map (· >>> 1), x < 64 := by
          intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          have := hw_lt x hx; rw [Nat.shiftRight_eq_div_pow, pow_one]; omega
        have hp_lt : ∀ x ∈ binRref ((binRref w0).map (· >>> 1)), x < 64 := fun x hx =>
          ((binRref_spec 6 _ hp_src_lt).1.1 x hx).2
        rw [ctx.checkAndAddU_spec hin hReps uReps rReps _ hw_lt _ _ _ _ _ h2,
            ctx.checkAndAddH_spec hReps uReps rReps _ hp_lt _ _ _ _ _ h1]
        have hlen_wp : (binRref w0).length = (binRref ((binRref w0).map (· >>> 1))).length := by
          obtain ⟨hrw, _⟩ := binRref_spec 7 w0 hmask
          obtain ⟨hrp, hspp⟩ := binRref_spec 6 ((binRref w0).map (· >>> 1)) hp_src_lt
          rw [← isBinRref_finrank 7 _ hrw, ← isBinRref_finrank 6 _ hrp, hspp]
          let proj : (Fin 7 → ZMod 2) →ₗ[ZMod 2] (Fin 6 → ZMod 2) :=
            { toFun := fun u j => u j.succ
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          have hproj_vec : ∀ x : ℕ, proj (binVec 7 x) = binVec 6 (x >>> 1) := fun x => by
            ext j; simp [proj, binVec, Nat.testBit_shiftRight, add_comm]
          have himg : Submodule.map proj (binRowSpace 7 (binRref w0)) =
              binRowSpace 6 ((binRref w0).map (· >>> 1)) := by
            unfold binRowSpace; rw [Submodule.map_span]; congr 1; ext v0
            simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
            exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x >>> 1, ⟨x, hx, rfl⟩, hproj_vec x⟩,
                   by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨binVec 7 x, ⟨x, hx, rfl⟩, hproj_vec x⟩⟩
          have h1_not : binVec 7 1 ∉ binRowSpace 7 (binRref w0) := by
            intro hm
            have hrem0 := (binRem_eq_zero_iff 7 (binRref w0) hrw 1 (by norm_num)).mpr hm
            have hrem1 : ∀ (a : List ℕ), (∀ u ∈ a, 1 < u) → binRem 1 a = 1 := by
              intro a; induction a with
              | nil => intro _; rfl
              | cons u rest ih =>
                intro hall; simp only [binRem]
                have hu1 : 1 < u := hall u (List.mem_cons_self ..)
                have hlg : 1 ≤ Nat.log2 u := (Nat.le_log2 (by omega)).mpr (by omega)
                have htb : (1 : ℕ).testBit (Nat.log2 u) = false := by
                  rw [Nat.testBit_eq_decide_div_mod_eq]
                  have h2 : 2 ≤ 2 ^ Nat.log2 u := by
                    calc 2 = 2 ^ 1 := by norm_num
                      _ ≤ 2 ^ Nat.log2 u := Nat.pow_le_pow_right (by norm_num) hlg
                  simp [Nat.div_eq_of_lt (by omega : 1 < 2 ^ Nat.log2 u)]
                have hnotlt : ¬(Nat.xor 1 u < 1) := by
                  rw [xor_lt_iff_testBit_log2 1 u (by omega)]; simp [htb]
                simp only [hnotlt, ↓reduceIte]
                exact ih (fun y hy => hall y (List.mem_cons_of_mem _ hy))
            have hgt1 : ∀ u ∈ binRref w0, 1 < u := fun u hu => by
              have hpos := (hrw.1 u hu).1
              have hne1 : u ≠ 1 := fun h => by
                subst h
                have h1c : (binRref w0).contains 1 = true := List.contains_iff_mem.mpr hu
                rw [h1f] at h1c; exact Bool.false_ne_true h1c
              omega
            rw [hrem1 (binRref w0) hgt1] at hrem0; exact absurd hrem0 (by decide)
          have hinj : Function.Injective (proj.domRestrict (binRowSpace 7 (binRref w0))) := by
            rw [injective_iff_map_eq_zero]
            intro ⟨v0, hv0⟩ hzero
            ext i
            refine Fin.cases ?_ (fun j => congrFun hzero j) i
            rcases zmod2_eq_zero_or_one (v0 0) with h0 | h1
            · exact h0
            · exfalso; apply h1_not
              have hv_eq : v0 = binVec 7 1 := by
                ext k; refine Fin.cases ?_ (fun j => ?_) k
                · rw [h1]; decide
                · have hj := congrFun hzero j
                  have h1j : binVec 7 1 j.succ = 0 := by
                    have htb : (1 : ℕ).testBit (j.1 + 1) = false := by
                      rw [Nat.testBit_eq_decide_div_mod_eq]
                      have h2 : 2 ≤ 2 ^ (j.1 + 1) := by
                        calc 2 = 2 ^ 1 := by norm_num
                          _ ≤ 2 ^ (j.1 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
                      simp [Nat.div_eq_of_lt (by omega : 1 < 2 ^ (j.1 + 1))]
                    simp [binVec, htb]
                  rw [h1j]; exact hj
              rwa [← hv_eq]
          rw [← himg]
          have hrng : (proj.domRestrict (binRowSpace 7 (binRref w0))).range =
              Submodule.map proj (binRowSpace 7 (binRref w0)) := by
            ext y; simp [Submodule.mem_map]
          rw [← hrng]
          exact LinearEquiv.finrank_eq (LinearEquiv.ofInjective _ hinj)
        have hineq := ctx.bin_uminfo_ineq hin w0 hmask h1f hlen_wp
        have hUw : ctx.semU (binRref w0) = ctx.semU w0 :=
          ctx.semU_eq_of_rowSpace_eq _ _ hw_lt hmask (binRref_spec 7 w0 hmask).2
        rw [hUw]
        unfold binPhi; push_cast
        nlinarith
      · have hinf : inner = false := by cases inner <;> simp_all
        simp [hinf] at hstep
    | cond w0 v z0 t rH rL =>
      dsimp only [BinRow.masksValid] at hmask
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hmask
      rcases hmask with ⟨⟨⟨hw0, hv⟩, hz0⟩, ht⟩
      dsimp only at hstep
      split_ifs at hstep with hcond
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hcond
      rcases hcond with ⟨hsub, hv_ne⟩
      obtain ⟨a1, h1, h2⟩ := hbind _ _ hstep
      have hw_lt : ∀ x ∈ binRref w0, x < 64 := fun x hx => ((binRref_spec 6 w0 hw0).1.1 x hx).2
      have hz_lt : ∀ x ∈ binRref z0, x < 64 := fun x hx => ((binRref_spec 6 z0 hz0).1.1 x hx).2
      have hvt_lt : Nat.xor v t < 64 := natXor_lt_64 hv ht
      rw [ctx.checkAndAddR_spec hReps uReps rReps _ _ hw_lt hv _ _ _ _ _ h2,
          ctx.checkAndAddR_spec hReps uReps rReps _ _ hz_lt hvt_lt _ _ _ _ _ h1]
      have hineq := ctx.bin_cond_ineq w0 z0 v t hw0 hz0 hv ht hsub hv_ne
      have hspw := (binRref_spec 6 w0 hw0).2
      have hspz := (binRref_spec 6 z0 hz0).2
      have hHw : ctx.semH (binRref w0) = ctx.semH w0 := ctx.semH_eq_of_rowSpace_eq _ _ hw_lt hw0 hspw
      have hHz : ctx.semH (binRref z0) = ctx.semH z0 := ctx.semH_eq_of_rowSpace_eq _ _ hz_lt hz0 hspz
      have hHwv : ctx.semH (binRref w0 ++ [v]) = ctx.semH (w0 ++ [v]) :=
        ctx.semH_eq_of_rowSpace_eq _ _
          (fun y hy => by rcases List.mem_append.mp hy with h | h; exact hw_lt y h; simp at h; subst h; exact hv)
          (fun y hy => by rcases List.mem_append.mp hy with h | h; exact hw0 y h; simp at h; subst h; exact hv)
          (by rw [binRowSpace_append, hspw, ← binRowSpace_append])
      have hHzvt : ctx.semH (binRref z0 ++ [Nat.xor v t]) = ctx.semH (z0 ++ [Nat.xor v t]) :=
        ctx.semH_eq_of_rowSpace_eq _ _
          (fun y hy => by rcases List.mem_append.mp hy with h | h; exact hz_lt y h; simp at h; subst h; exact hvt_lt)
          (fun y hy => by rcases List.mem_append.mp hy with h | h; exact hz0 y h; simp at h; subst h; exact hvt_lt)
          (by rw [binRowSpace_append, hspz, ← binRowSpace_append])
      have hRw : ctx.semR (binRref w0) v = ctx.semR w0 v := by
        unfold semR; dsimp only; rw [hHw, hHwv]
        congr 1; refine Finset.sum_congr rfl (fun c _ => ?_)
        congr 1; congr 1
        exact ctx.condVal_evalBinSpace_eq_of_rowSpace_eq (ctx.P c) v (binRref (binRref w0)) (binRref w0)
          (binRref_spec 6 _ hw_lt).2
      have hRz : ctx.semR (binRref z0) (Nat.xor v t) = ctx.semR z0 (Nat.xor v t) := by
        unfold semR; dsimp only; rw [hHz, hHzvt]
        congr 1; refine Finset.sum_congr rfl (fun c _ => ?_)
        congr 1; congr 1
        exact ctx.condVal_evalBinSpace_eq_of_rowSpace_eq (ctx.P c) _ (binRref (binRref z0)) (binRref z0)
          (binRref_spec 6 _ hz_lt).2
      rw [hRw, hRz]
      have := abs_le.mp hineq
      unfold semCost semOffset at this
      push_cast; nlinarith
    | revcond w0 v z0 t hH1 hH0 hL1 hL0 rH rL =>
      dsimp only [BinRow.masksValid] at hmask
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hmask
      rcases hmask with ⟨⟨⟨hw0, hv⟩, hz0⟩, ht⟩
      dsimp only at hstep
      split_ifs at hstep with hcond
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hcond
      rcases hcond with ⟨hsub, hv_ne⟩
      obtain ⟨a1, h1, hstep⟩ := hbind _ _ hstep
      obtain ⟨a2, h2, hstep⟩ := hbind _ _ hstep
      obtain ⟨a3, h3, hstep⟩ := hbind _ _ hstep
      obtain ⟨a4, h4, hstep⟩ := hbind _ _ hstep
      obtain ⟨a5, h5, h6⟩ := hbind _ _ hstep
      have hw_lt : ∀ x ∈ binRref w0, x < 64 := fun x hx => ((binRref_spec 6 w0 hw0).1.1 x hx).2
      have hz_lt : ∀ x ∈ binRref z0, x < 64 := fun x hx => ((binRref_spec 6 z0 hz0).1.1 x hx).2
      have hvt_lt : Nat.xor v t < 64 := natXor_lt_64 hv ht
      rw [ctx.checkAndAddR_spec hReps uReps rReps _ _ hw_lt hv _ _ _ _ _ h6,
          ctx.checkAndAddR_spec hReps uReps rReps _ _ hz_lt hvt_lt _ _ _ _ _ h5,
          ctx.checkAndAddH_spec hReps uReps rReps _ hw_lt _ _ _ _ _ h4,
          ctx.checkAndAddH_spec hReps uReps rReps _ (fun y hy => by rcases List.mem_append.mp hy with h | h; exact hw_lt y h; simp at h; subst h; exact hv) _ _ _ _ _ h3,
          ctx.checkAndAddH_spec hReps uReps rReps _ hz_lt _ _ _ _ _ h2,
          ctx.checkAndAddH_spec hReps uReps rReps _ (fun y hy => by rcases List.mem_append.mp hy with h | h; exact hz_lt y h; simp at h; subst h; exact hvt_lt) _ _ _ _ _ h1]
      have hineq := ctx.bin_cond_ineq w0 z0 v t hw0 hz0 hv ht hsub hv_ne
      have := abs_le.mp hineq
      -- Rewrite semCost / semOffset cleanly!
      unfold semCost semOffset at this
      push_cast
      -- Note semR (binRref w0) v = semR w0 v and semH (binRref w0) = semH w0!
      have hspw := (binRref_spec 6 w0 hw0).2
      have hspz := (binRref_spec 6 z0 hz0).2
      have hHw : ctx.semH (binRref w0) = ctx.semH w0 := ctx.semH_eq_of_rowSpace_eq _ _ hw_lt hw0 hspw
      have hHz : ctx.semH (binRref z0) = ctx.semH z0 := ctx.semH_eq_of_rowSpace_eq _ _ hz_lt hz0 hspz
      have hHwv : ctx.semH (binRref w0 ++ [v]) = ctx.semH (w0 ++ [v]) :=
        ctx.semH_eq_of_rowSpace_eq _ _
          (fun y hy => by rcases List.mem_append.mp hy with h | h; exact hw_lt y h; simp at h; subst h; exact hv)
          (fun y hy => by rcases List.mem_append.mp hy with h | h; exact hw0 y h; simp at h; subst h; exact hv)
          (by rw [binRowSpace_append, hspw, ← binRowSpace_append])
      have hHzvt : ctx.semH (binRref z0 ++ [Nat.xor v t]) = ctx.semH (z0 ++ [Nat.xor v t]) :=
        ctx.semH_eq_of_rowSpace_eq _ _
          (fun y hy => by rcases List.mem_append.mp hy with h | h; exact hz_lt y h; simp at h; subst h; exact hvt_lt)
          (fun y hy => by rcases List.mem_append.mp hy with h | h; exact hz0 y h; simp at h; subst h; exact hvt_lt)
          (by rw [binRowSpace_append, hspz, ← binRowSpace_append])
      have hRw : ctx.semR (binRref w0) v = ctx.semR w0 v := by
        unfold semR; dsimp only; rw [hHw, hHwv]
        congr 1; refine Finset.sum_congr rfl (fun c _ => ?_)
        congr 1; congr 1
        exact ctx.condVal_evalBinSpace_eq_of_rowSpace_eq (ctx.P c) v (binRref (binRref w0)) (binRref w0)
          (by rw [(binRref_spec 6 _ hw_lt).2])
      have hRz : ctx.semR (binRref z0) (Nat.xor v t) = ctx.semR z0 (Nat.xor v t) := by
        unfold semR; dsimp only; rw [hHz, hHzvt]
        congr 1; refine Finset.sum_congr rfl (fun c _ => ?_)
        congr 1; congr 1
        exact ctx.condVal_evalBinSpace_eq_of_rowSpace_eq (ctx.P c) _ (binRref (binRref z0)) (binRref z0)
          (by rw [(binRref_spec 6 _ hz_lt).2])
      rw [hHw, hHz, hHwv, hHzvt, hRw, hRz]
      nlinarith
    | conv w0 v z0 u hH1 hH0 hL1 hL0 rH rL =>
      dsimp only [BinRow.masksValid] at hmask
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hmask
      rcases hmask with ⟨⟨⟨hw0, hv⟩, hz0⟩, hu⟩
      dsimp only at hstep
      split_ifs at hstep with hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨⟨hdisj, hpu⟩, hpw⟩
      obtain ⟨a1, h1, hstep⟩ := hbind _ _ hstep
      obtain ⟨a2, h2, hstep⟩ := hbind _ _ hstep
      obtain ⟨a3, h3, hstep⟩ := hbind _ _ hstep
      obtain ⟨a4, h4, hstep⟩ := hbind _ _ hstep
      obtain ⟨a5, h5, h6⟩ := hbind _ _ hstep
      have hw_lt : ∀ x ∈ binRref w0, x < 64 := fun x hx => ((binRref_spec 6 w0 hw0).1.1 x hx).2
      have hz_lt : ∀ x ∈ binRref z0, x < 64 := fun x hx => ((binRref_spec 6 z0 hz0).1.1 x hx).2
      have hvu_lt : Nat.xor v u < 64 := natXor_lt_64 hv hu
      have hwz_lt : ∀ x ∈ binRref w0 ++ binRref z0, x < 64 := fun x hx => by
        rcases List.mem_append.mp hx with h | h; exact hw_lt x h; exact hz_lt x h
      rw [ctx.checkAndAddR_spec hReps uReps rReps _ _ hw_lt hv _ _ _ _ _ h6,
          ctx.checkAndAddR_spec hReps uReps rReps _ _ hwz_lt hvu_lt _ _ _ _ _ h5,
          ctx.checkAndAddH_spec hReps uReps rReps _ hw_lt _ _ _ _ _ h4,
          ctx.checkAndAddH_spec hReps uReps rReps _ (fun y hy => by rcases List.mem_append.mp hy with h | h; exact hw_lt y h; simp at h; subst h; exact hv) _ _ _ _ _ h3,
          ctx.checkAndAddH_spec hReps uReps rReps _ hwz_lt _ _ _ _ _ h2,
          ctx.checkAndAddH_spec hReps uReps rReps _ (fun y hy => by rcases List.mem_append.mp hy with h | h; exact hwz_lt y h; simp at h; subst h; exact hvu_lt) _ _ _ _ _ h1]
      have hineq := ctx.bin_conv_ineq w0 z0 v u hw0 hz0 hv hu hdisj hpw hpu
      have := abs_le.mp hineq
      unfold semCost semOffset at this
      push_cast; nlinarith
    | revconv w0 v z0 u rH rL =>
      dsimp only [BinRow.masksValid] at hmask
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hmask
      rcases hmask with ⟨⟨⟨hw0, hv⟩, hz0⟩, hu⟩
      dsimp only at hstep
      split_ifs at hstep with hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨⟨hdisj, hpu⟩, hpw⟩
      obtain ⟨a1, h1, h2⟩ := hbind _ _ hstep
      have hw_lt : ∀ x ∈ binRref w0, x < 64 := fun x hx => ((binRref_spec 6 w0 hw0).1.1 x hx).2
      have hz_lt : ∀ x ∈ binRref z0, x < 64 := fun x hx => ((binRref_spec 6 z0 hz0).1.1 x hx).2
      have hvu_lt : Nat.xor v u < 64 := natXor_lt_64 hv hu
      have hwz_lt : ∀ x ∈ binRref w0 ++ binRref z0, x < 64 := fun x hx => by
        rcases List.mem_append.mp hx with h | h; exact hw_lt x h; exact hz_lt x h
      rw [ctx.checkAndAddR_spec hReps uReps rReps _ _ hw_lt hv _ _ _ _ _ h2,
          ctx.checkAndAddR_spec hReps uReps rReps _ _ hwz_lt hvu_lt _ _ _ _ _ h1]
      have hineq := ctx.bin_conv_ineq w0 z0 v u hw0 hz0 hv hu hdisj hpw hpu
      have := abs_le.mp hineq
      unfold semCost semOffset at this
      push_cast; nlinarith
    | mix w0 v hF1 hF0 rF hQ1 hQ0 =>
      dsimp only [BinRow.masksValid] at hmask
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hmask
      dsimp only at hstep
      cases hpost : binPosterior w0 v with
      | none => simp [hpost] at hstep
      | some p =>
        rcases p with ⟨pw, pv⟩
        simp only [hpost] at hstep hmask
        rcases hmask with ⟨⟨hw0, hv⟩, hn3⟩
        obtain ⟨a1, h1, hstep⟩ := hbind _ _ hstep
        obtain ⟨a2, h2, hstep⟩ := hbind _ _ hstep
        obtain ⟨a3, h3, hstep⟩ := hbind _ _ hstep
        obtain ⟨a4, h4, h5⟩ := hbind _ _ hstep
        obtain ⟨hpw_lt, hpv_lt, _⟩ := ctx.semR_eq_posterior w0 v hw0 hv pw pv hpost
        set n := binBitLen (binSupport pw ||| pv)
        have hn3' : n ≤ 3 := of_decide_eq_true hn3
        have hsup_lt : (binSupport pw ||| pv) < 2 ^ n := binBitLen_ge_of_lt _ (by
          have h1s := binSupport_lt_two_pow 6 pw hpw_lt
          have h2s : binSupport pw ||| pv < 2 ^ 6 := Nat.or_lt_two_pow h1s hpv_lt
          omega)
        have hpw_ltn : ∀ x ∈ pw, x < 2 ^ n := by
          intro x hx; by_contra hge; push Not at hge
          have hx_pos : 0 < x := by omega
          have hlg : n ≤ Nat.log2 x := (Nat.le_log2 (Nat.ne_of_gt hx_pos)).mpr hge
          have htb : (binSupport pw ||| pv).testBit (Nat.log2 x) = true := by
            rw [Nat.testBit_or, binSupport_testBit_of_mem pw x hx _ (Nat.testBit_log2 (Nat.ne_of_gt hx_pos))]; rfl
          have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hsup_lt (Nat.pow_le_pow_right (by norm_num) hlg))
          simp [htb] at this
        have hpv_ltn : pv < 2 ^ n := by
          by_contra hge; push Not at hge
          have hv_pos : 0 < pv := by omega
          have hlg : n ≤ Nat.log2 pv := (Nat.le_log2 (Nat.ne_of_gt hv_pos)).mpr hge
          have htb : (binSupport pw ||| pv).testBit (Nat.log2 pv) = true := by
            rw [Nat.testBit_or, Nat.testBit_log2 (Nat.ne_of_gt hv_pos), Bool.or_true]
          have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hsup_lt (Nat.pow_le_pow_right (by norm_num) hlg))
          simp [htb] at this
        have hsh_lt : ∀ x, x < 2 ^ n → x <<< n < 64 := fun x hx => by
          rw [Nat.shiftLeft_eq]
          have h2n : 2 ^ n * 2 ^ n ≤ 64 := by
            rw [← pow_add]
            calc 2 ^ (n + n) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
              _ = 64 := by norm_num
          nlinarith
        have hq_lt : ∀ x ∈ pw ++ pw.map (· <<< n), x < 64 := fun x hx => by
          rcases List.mem_append.mp hx with h | h
          · exact hpw_lt x h
          · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h; exact hsh_lt y (hpw_ltn y hy)
        have hqv_lt : Nat.xor pv (pv <<< n) < 64 := natXor_lt_64 hpv_lt (hsh_lt pv hpv_ltn)
        rw [ctx.checkAndAddH_spec hReps uReps rReps _ hq_lt _ _ _ _ _ h5,
            ctx.checkAndAddH_spec hReps uReps rReps _ (fun y hy => by rcases List.mem_append.mp hy with h | h; exact hq_lt y h; simp at h; subst h; exact hqv_lt) _ _ _ _ _ h4,
            ctx.checkAndAddH_spec hReps uReps rReps _ hw0 _ _ _ _ _ h3,
            ctx.checkAndAddH_spec hReps uReps rReps _ (fun y hy => by rcases List.mem_append.mp hy with h | h; exact hw0 y h; simp at h; subst h; exact hv) _ _ _ _ _ h2,
            ctx.checkAndAddR_spec hReps uReps rReps _ _ hw0 hv _ _ _ _ _ h1]
        have hineq := ctx.bin_mix_ineq w0 v hw0 hv pw pv hpost hn3'
        unfold semOffset at hineq
        unfold binPhi; push_cast
        nlinarith
    | cyc w0 v k0 idx hKv hKvt hWv hW hK rF =>
      dsimp only [BinRow.masksValid] at hmask
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hmask
      rcases hmask with ⟨⟨hw0, hv⟩, hk0⟩
      dsimp only at hstep
      split_ifs at hstep with hbad
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, not_or, not_ne_iff] at hbad
      rcases hbad with ⟨⟨hlen, hsub⟩, hv_ne⟩
      cases hcurve : binCurve80 idx with
      | none => simp [hcurve] at hstep
      | some ab =>
        rcases ab with ⟨a80, b80⟩
        cases hfind : (binRref w0).find? (fun x => binRem x (binRref k0) != 0) with
        | none => simp [hcurve, hfind] at hstep
        | some t =>
          simp only [hcurve, hfind] at hstep
          have ht_mem : t ∈ binRref w0 := List.mem_of_find?_eq_some hfind
          have ht_ne : binRem t (binRref k0) ≠ 0 := by
            have := List.find?_some hfind; simpa using this
          obtain ⟨a1, h1, hstep⟩ := hbind _ _ hstep
          obtain ⟨a2, h2, hstep⟩ := hbind _ _ hstep
          obtain ⟨a3, h3, hstep⟩ := hbind _ _ hstep
          obtain ⟨a4, h4, hstep⟩ := hbind _ _ hstep
          obtain ⟨a5, h5, h6⟩ := hbind _ _ hstep
          have hw_lt : ∀ x ∈ binRref w0, x < 64 := fun x hx => ((binRref_spec 6 w0 hw0).1.1 x hx).2
          have hk_lt : ∀ x ∈ binRref k0, x < 64 := fun x hx => ((binRref_spec 6 k0 hk0).1.1 x hx).2
          have ht_lt : t < 64 := hw_lt t ht_mem
          have hvt_lt : Nat.xor v t < 64 := natXor_lt_64 hv ht_lt
          rw [ctx.checkAndAddR_spec hReps uReps rReps _ _ hw_lt hv _ _ _ _ _ h6,
              ctx.checkAndAddH_spec hReps uReps rReps _ hk_lt _ _ _ _ _ h5,
              ctx.checkAndAddH_spec hReps uReps rReps _ hw_lt _ _ _ _ _ h4,
              ctx.checkAndAddH_spec hReps uReps rReps _ (fun y hy => by rcases List.mem_append.mp hy with h | h; exact hw_lt y h; simp at h; subst h; exact hv) _ _ _ _ _ h3,
              ctx.checkAndAddH_spec hReps uReps rReps _ (fun y hy => by rcases List.mem_append.mp hy with h | h; exact hk_lt y h; simp at h; subst h; exact hvt_lt) _ _ _ _ _ h2,
              ctx.checkAndAddH_spec hReps uReps rReps _ (fun y hy => by rcases List.mem_append.mp hy with h | h; exact hk_lt y h; simp at h; subst h; exact hv) _ _ _ _ _ h1]
          have hineq := ctx.bin_cyc_ineq w0 k0 v t idx a80 b80 hw0 hk0 hv hlen hsub hv_ne hcurve ht_mem ht_ne
          unfold binPhi; push_cast
          nlinarith
    | ucyc w0 v k0 idx uKv uKvt uWv uW uK hF1 hF0 rF =>
      dsimp only [BinRow.masksValid] at hmask
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hmask
      rcases hmask with ⟨⟨hw0, hv⟩, hk0⟩
      dsimp only at hstep
      by_cases hin : inner = true
      · simp only [hin, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
        split_ifs at hstep with hbad
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, Bool.not_eq_true',
            not_or, not_ne_iff] at hbad
        rcases hbad with ⟨⟨⟨⟨hlen, hsub⟩, hv_ne⟩, h1w⟩, h1k⟩
        have h1wt : (binRref w0).contains 1 = true := by cases hc : (binRref w0).contains 1 <;> simp_all
        have h1kf : (binRref k0).contains 1 = false := by cases hc : (binRref k0).contains 1 <;> simp_all
        cases hcurve : binCurve80 idx with
        | none => simp [hcurve] at hstep
        | some ab =>
          rcases ab with ⟨a80, b80⟩
          cases hfind : (binRref w0).find? (fun x => binRem x (binRref k0) != 0) with
          | none => simp [hcurve, hfind] at hstep
          | some t =>
            simp only [hcurve, hfind] at hstep
            have ht_mem : t ∈ binRref w0 := List.mem_of_find?_eq_some hfind
            have ht_ne : binRem t (binRref k0) ≠ 0 := by
              have := List.find?_some hfind; simpa using this
            obtain ⟨a1, h1, hstep⟩ := hbind _ _ hstep
            obtain ⟨a2, h2, hstep⟩ := hbind _ _ hstep
            obtain ⟨a3, h3, hstep⟩ := hbind _ _ hstep
            obtain ⟨a4, h4, hstep⟩ := hbind _ _ hstep
            obtain ⟨a5, h5, hstep⟩ := hbind _ _ hstep
            obtain ⟨a6, h6, hstep⟩ := hbind _ _ hstep
            obtain ⟨a7, h7, h8⟩ := hbind _ _ hstep
            have hw_lt : ∀ x ∈ binRref w0, x < 128 := fun x hx => ((binRref_spec 7 w0 hw0).1.1 x hx).2
            have hk_lt : ∀ x ∈ binRref k0, x < 128 := fun x hx => ((binRref_spec 7 k0 hk0).1.1 x hx).2
            have ht_lt : t < 128 := hw_lt t ht_mem
            have hvt_lt : Nat.xor v t < 128 := natXor_lt_128 hv ht_lt
            have hfw_src_lt : ∀ x ∈ (binRref w0).map (· >>> 1), x < 64 := by
              intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
              have := hw_lt x hx; rw [Nat.shiftRight_eq_div_pow, pow_one]; omega
            have hfw_lt : ∀ x ∈ binRref ((binRref w0).map (· >>> 1)), x < 64 := fun x hx =>
              ((binRref_spec 6 _ hfw_src_lt).1.1 x hx).2
            have hfv_lt : v >>> 1 < 64 := by rw [Nat.shiftRight_eq_div_pow, pow_one]; omega
            rw [ctx.checkAndAddH_spec hReps uReps rReps _ hfw_lt _ _ _ _ _ h8,
                ctx.checkAndAddH_spec hReps uReps rReps _ (fun y hy => by rcases List.mem_append.mp hy with h | h; exact hfw_lt y h; simp at h; subst h; exact hfv_lt) _ _ _ _ _ h7,
                ctx.checkAndAddR_spec hReps uReps rReps _ _ hfw_lt hfv_lt _ _ _ _ _ h6,
                ctx.checkAndAddU_spec hin hReps uReps rReps _ hk_lt _ _ _ _ _ h5,
                ctx.checkAndAddU_spec hin hReps uReps rReps _ hw_lt _ _ _ _ _ h4,
                ctx.checkAndAddU_spec hin hReps uReps rReps _ (fun y hy => by rcases List.mem_append.mp hy with h | h; exact hw_lt y h; simp at h; subst h; exact hv) _ _ _ _ _ h3,
                ctx.checkAndAddU_spec hin hReps uReps rReps _ (fun y hy => by rcases List.mem_append.mp hy with h | h; exact hk_lt y h; simp at h; subst h; exact hvt_lt) _ _ _ _ _ h2,
                ctx.checkAndAddU_spec hin hReps uReps rReps _ (fun y hy => by rcases List.mem_append.mp hy with h | h; exact hk_lt y h; simp at h; subst h; exact hv) _ _ _ _ _ h1]
            have hineq := ctx.bin_ucyc_ineq hin w0 k0 v t idx a80 b80 hw0 hk0 hv hlen hsub hv_ne h1wt h1kf hcurve ht_mem ht_ne
            unfold binPhi; push_cast
            nlinarith
      · have hinf : inner = false := by cases inner <;> simp_all
        simp [hinf] at hstep

private lemma rowTree_reduceMerge_mono_mem {α β : Type} (step : α → β → Option β)
    (empty : β) (merge : β → β → β) (Φ : β → ℝ)
    (hEmpty : Φ empty = 0)
    (hMerge : ∀ a b, Φ (merge a b) = Φ a + Φ b) :
    ∀ (tree : RowTree α) (res : β),
      (∀ x ∈ tree.toList, ∀ a a', step x a = some a' → Φ a ≤ Φ a') →
      RowTree.reduceMerge step empty merge tree = some res → 0 ≤ Φ res
  | .leaf xs, res, hStep, h => by
    simp only [RowTree.reduceMerge] at h
    have hlist : ∀ (l : List α) (a res' : β),
        (∀ x ∈ l, ∀ b b', step x b = some b' → Φ b ≤ Φ b') →
        listFoldOption step l a = some res' → Φ a ≤ Φ res' := by
      intro l; induction l with
      | nil => intro a res' _ hf; simp only [listFoldOption, Option.some.injEq] at hf; subst hf; exact le_refl _
      | cons y ys ih =>
        intro a res' hS hf
        simp only [listFoldOption] at hf
        cases hy : step y a with
        | none => simp [hy] at hf
        | some a1 =>
          simp only [hy] at hf
          exact le_trans (hS y (List.mem_cons_self ..) a a1 hy)
            (ih a1 res' (fun x hx => hS x (List.mem_cons_of_mem _ hx)) hf)
    have h0 := hlist xs empty res hStep h
    rwa [hEmpty] at h0
  | .branch l r, res, hStep, h => by
    simp only [RowTree.reduceMerge] at h
    cases hl : RowTree.reduceMerge step empty merge l with
    | none => simp [hl] at h
    | some al =>
      simp only [hl] at h
      cases hr : RowTree.reduceMerge step empty merge r with
      | none => simp [hr] at h
      | some ar =>
        simp only [hr, Option.some.injEq] at h; subst h
        rw [hMerge]
        exact add_nonneg
          (rowTree_reduceMerge_mono_mem step empty merge Φ hEmpty hMerge l al
            (fun x hx => hStep x (List.mem_append_left _ hx)) hl)
          (rowTree_reduceMerge_mono_mem step empty merge Φ hEmpty hMerge r ar
            (fun x hx => hStep x (List.mem_append_right _ hx)) hr)

/-- Master soundness theorem for `verifyBinCert`:
    - When `inner = false`, `80 * denom * goalVal ≤ 80 * lastW * semH [3]`.
    - When `inner = true`, `80 * denom * goalVal ≤ lastW * a80 * xvarVal + lastW * d80 * svarVal`. -/
theorem verifyBinCert_sound (hReps uReps : BitTrie (List ℕ)) (rReps : BitTrie (List ℕ × ℕ))
    (h3Oid : ℕ) (hh3_lt : h3Oid < 32) (denom lastW a80 d80 capNum capDen : ℤ)
    (rows : RowTree (ℤ × BinRow))
    (hmasks : rows.all (fun p => BinRow.masksValid p.2) = true)
    (hver : verifyBinCert inner hReps uReps rReps h3Oid denom lastW a80 d80 capNum capDen rows = true) :
    0 < denom ∧ 0 < lastW ∧ lastW * capDen < capNum * denom ∧
    (inner = false → (denom : ℝ) * ctx.goalVal ≤ (lastW : ℝ) * ctx.semH [3]) ∧
    (inner = true → 80 * (denom : ℝ) * ctx.goalVal ≤
      (lastW : ℝ) * (a80 : ℝ) * ctx.xvarVal + (lastW : ℝ) * (d80 : ℝ) * ctx.svarVal) := by
  unfold verifyBinCert at hver
  dsimp only at hver
  by_cases hbad1 : (decide (denom ≤ 0) || decide (lastW ≤ 0) || decide (lastW * capDen ≥ capNum * denom)) = true
  · simp [hbad1] at hver
  · simp only [hbad1, Bool.false_eq_true, ↓reduceIte] at hver
    by_cases hbad2 : (!inner && (BitTrie.get 5 h3Oid hReps != some [3])) = true
    · simp [hbad2] at hver
    · simp only [hbad2, Bool.false_eq_true, ↓reduceIte] at hver
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad1
      rcases hbad1 with ⟨⟨hdenom_pos, hlastW_pos⟩, hcap_lt⟩
      cases hred : RowTree.reduceMerge (stepBinRow inner hReps uReps rReps) BinAcc.empty BinAcc.merge rows with
      | none => simp [hred] at hver
      | some rowsAcc =>
        simp only [hred, Bool.and_eq_true, beq_iff_eq] at hver
        rcases hver with ⟨⟨⟨⟨⟨hx0, hs0⟩, hg0⟩, hh0⟩, hu0⟩, hr0⟩
        have hmono := rowTree_reduceMerge_mono_mem
          (stepBinRow inner hReps uReps rReps) BinAcc.empty BinAcc.merge
          (ctx.binPhi hReps uReps rReps) (ctx.binPhi_empty hReps uReps rReps)
          (ctx.binPhi_merge hReps uReps rReps)
          rows rowsAcc
          (fun item hmem a a' hst =>
            ctx.stepBinRow_mono hReps uReps rReps item
              ((RowTree.all_iff_mem_toList (fun p : ℤ × BinRow => BinRow.masksValid p.2) rows).mp hmasks item hmem)
              a a' hst)
          hred
        set init : BinAcc :=
          if inner then ⟨-lastW * a80, -lastW * d80, 80 * denom, .empty, .empty, .empty⟩
          else ⟨0, 0, 80 * denom, BitTrie.addAt 5 h3Oid (-80 * lastW) .empty, .empty, .empty⟩
        have htot0 : ctx.binPhi hReps uReps rReps (BinAcc.merge init rowsAcc) = 0 := by
          unfold binPhi
          rw [hx0, hs0, hg0,
              trieSum_eq_zero_of_allZero _ 5 _ hh0,
              trieSum_eq_zero_of_allZero _ 5 _ hu0,
              trieSum_eq_zero_of_allZero _ 5 _ hr0]
          simp
        have hinit_le : ctx.binPhi hReps uReps rReps init ≤ 0 := by
          rw [ctx.binPhi_merge] at htot0; linarith
        refine ⟨hdenom_pos, hlastW_pos, hcap_lt, ?_, ?_⟩
        · intro hinf
          have hh3 : BitTrie.get 5 h3Oid hReps = some [3] := by
            simp only [hinf, Bool.not_false, Bool.true_and, bne_iff_ne, ne_eq, not_ne_iff] at hbad2
            exact hbad2
          have hinit_eq : init = ⟨0, 0, 80 * denom, BitTrie.addAt 5 h3Oid (-80 * lastW) .empty, .empty, .empty⟩ := by
            simp [init, hinf]
          rw [hinit_eq] at hinit_le
          unfold binPhi at hinit_le
          rw [trieSum_addAt (ctx.binValH hReps) 5 h3Oid (by norm_num; exact hh3_lt) (-80 * lastW) .empty,
              trieSum_empty, trieSum_empty, trieSum_empty] at hinit_le
          have hval3 : ctx.binValH hReps h3Oid = ctx.semH [3] := by unfold binValH; rw [hh3]
          rw [hval3] at hinit_le
          push_cast at hinit_le
          linarith
        · intro hint
          have hinit_eq : init = ⟨-lastW * a80, -lastW * d80, 80 * denom, .empty, .empty, .empty⟩ := by
            simp [init, hint]
          rw [hinit_eq] at hinit_le
          unfold binPhi at hinit_le
          rw [trieSum_empty, trieSum_empty, trieSum_empty] at hinit_le
          push_cast at hinit_le
          linarith

end BinCtx

end BinSemantics

/-! ### Penalty scaling, fair-swap chain-power reduction, and binary system contraction -/

section BinaryContraction

lemma AdmissiblePenalty.condVal_scale {G γ : Type*} [AddCommGroup G] [Fintype G] [Fintype γ]
    (F : AdmissiblePenalty G) (lam : ℝ) (hlam : 1 ≤ lam) (J : FinLaw (G × γ)) :
    (F.scale lam hlam).condVal J = F.condVal J / lam := by
  unfold AdmissiblePenalty.condVal AdmissiblePenalty.scale
  dsimp only
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl (fun c _ => by ring)

/-- Transport `IsCyclicCap` from `Type` sample spaces to arbitrary universe `Type*`. -/
lemma isCyclicCap_univ {m : ℕ} {a c : ℝ} (hcyc : IsCyclicCap m a c)
    {G : Type} [AddCommGroup G] [Fintype G] (ht : IsTorsion m G)
    {ω : Type*} [Fintype ω] (Ω : FinLaw ω) (A B D : ω → G)
    (hsum : ∀ x, A x + B x + D x = 0) (F : AdmissiblePenalty G) :
    penMinSubgroup F - F.condVal (Ω.map (fun x => (A x, D x))) ≤
      a * mutInfo (Ω.map (fun x => (A x, B x))) +
      c * (mutInfo (Ω.map (fun x => (A x, D x))) + mutInfo (Ω.map (fun x => (B x, D x)))) := by
  let e : ω ≃ Fin (Fintype.card ω) := Fintype.equivFin ω
  let Ω' : FinLaw (Fin (Fintype.card ω)) := Ω.map e
  let A' : Fin (Fintype.card ω) → G := fun i => A (e.symm i)
  let B' : Fin (Fintype.card ω) → G := fun i => B (e.symm i)
  let D' : Fin (Fintype.card ω) → G := fun i => D (e.symm i)
  have hsum' : ∀ i, A' i + B' i + D' i = 0 := fun i => hsum (e.symm i)
  have hpair : ∀ (f g : ω → G),
      Ω'.map (fun i => (f (e.symm i), g (e.symm i))) = Ω.map (fun x => (f x, g x)) := fun f g => by
    unfold Ω'; rw [FinLaw.map_comp]; congr 1; funext x; simp
  have h0 := hcyc G ht Ω' A' B' D' hsum' F
  rwa [hpair A D, hpair A B, hpair B D] at h0

private lemma pi_map_coordwise {ι α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β]
    (X : ι → FinLaw α) (f : ι → α → β) :
    (FinLaw.pi X).map (fun v i => f i (v i)) = FinLaw.pi (fun i => (X i).map (f i)) := by
  classical
  ext w
  rw [FinLaw.map_p]
  simp only [FinLaw.pi, FinLaw.map_p]
  have hlhs : ∑ v ∈ Finset.univ.filter (fun v : ι → α => (fun i => f i (v i)) = w),
        ∏ i : ι, (X i).p (v i) =
      ∑ v : ι → α, ∏ i : ι, if f i (v i) = w i then (X i).p (v i) else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    by_cases hv : (fun i => f i (v i)) = w
    · simp only [hv, ↓reduceIte]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      have hi := congrFun hv i
      simp [hi]
    · simp only [hv, ↓reduceIte]
      have hex : ∃ i : ι, f i (v i) ≠ w i := by
        by_contra hall; push Not at hall; exact hv (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm
  rw [hlhs, ← Fintype.prod_sum (fun i : ι => fun a : α => if f i a = w i then (X i).p a else 0)]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  exact (Finset.sum_filter _ _).symm

/-- Fair-swap + chain-power reduction for `m = 2`: if the symmetric inner cyclic inequality
    holds for every 2-torsion group `G'`, admissible penalty `F'`, and `(C', P')` with
    `(P' c).translate c = P' c`, then `IsCyclicCap 2 a c` holds universally! -/
lemma isCyclicCap_of_symm {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hsymm : ∀ (G : Type) [AddCommGroup G] [Fintype G], IsTorsion 2 G →
      ∀ (F : AdmissiblePenalty G) (C : FinLaw G) (P : G → FinLaw G),
        (∀ g, 0 < C.p g → (P g).translate g = P g) →
        let jointCZ : FinLaw (Fin 7 → G) :=
          { p := fun x => C.p (x 0) * ∏ j : Fin 6, (P (x 0)).p (x j.succ)
            nonneg := fun x => mul_nonneg (C.nonneg _) (Finset.prod_nonneg (fun j _ => (P _).nonneg _))
            sum_eq_one := by
              let e7 : (Fin 7 → G) ≃ G × (Fin 6 → G) :=
                { toFun := fun x => (x 0, fun j => x j.succ), invFun := fun p0 => Fin.cons p0.1 p0.2,
                  left_inv := fun x => funext fun i => Fin.cases rfl (fun _ => rfl) i, right_inv := fun ⟨_, _⟩ => rfl }
              refine (Fintype.sum_equiv e7 _ (fun p0 => C.p p0.1 * ∏ j : Fin 6, (P p0.1).p (p0.2 j)) (fun _ => rfl)).trans ?_
              rw [Fintype.sum_prod_type]; dsimp only; simp_rw [← Finset.mul_sum]
              have hpi : ∀ g : G, ∑ z : Fin 6 → G, ∏ j : Fin 6, (P g).p (z j) = 1 := fun g => by
                simpa [FinLaw.pi_p] using (FinLaw.pi (fun _ : Fin 6 => P g)).sum_eq_one
              simp_rw [hpi, mul_one]; exact C.sum_eq_one }
        let margA : FinLaw G := jointCZ.map (fun x => x 1)
        let h0 : ℝ := ∑ g : G, C.p g * shannonH (P g)
        let svar : ℝ := 2 * (shannonH margA - h0)
        let xvar : ℝ := svar - (shannonH C - h0)
        penMinSubgroup F - ∑ g : G, C.p g * F.val (P g) ≤ a * xvar + c * svar) :
    IsCyclicCap 2 a c := by
  intro G _ _ ht ω _ Ω A B D hsum F
  classical
  -- Prove N * (LHS - RHS) ≤ 2*a + 2*c + 1 for every N ≥ 1!
  set I_AB := mutInfo (Ω.map (fun x => (A x, B x)))
  set I_AD := mutInfo (Ω.map (fun x => (A x, D x)))
  set I_BD := mutInfo (Ω.map (fun x => (B x, D x)))
  set gap := (penMinSubgroup F - F.condVal (Ω.map (fun x => (A x, D x)))) - (a * I_AB + c * (I_AD + I_BD))
  have hN : ∀ N : ℕ, (N : ℝ) * gap ≤ 2 * a + 2 * c + 1 := by
    intro N
    let GN := Fin N → G
    have htN : IsTorsion 2 GN := fun f => funext fun i => ht (f i)
    let FN : AdmissiblePenalty GN := F.chainLift N
    let fairB : FinLaw Bool := FinLaw.uniform (Finset.univ : Finset Bool) Finset.univ_nonempty
    have hfair_p : ∀ b : Bool, fairB.p b = 1 / 2 := fun b => by
      unfold fairB; rw [FinLaw.uniform_p]; simp
    let ΩN : FinLaw (Bool × (Fin N → ω)) := fairB.prod (FinLaw.pi (fun _ : Fin N => Ω))
    let At : Bool × (Fin N → ω) → GN := fun p i => if p.1 then B (p.2 i) else A (p.2 i)
    let Bt : Bool × (Fin N → ω) → GN := fun p i => if p.1 then A (p.2 i) else B (p.2 i)
    let Dt : Bool × (Fin N → ω) → GN := fun p i => D (p.2 i)
    let J_AD : FinLaw (GN × GN) := ΩN.map (fun p => (At p, Dt p))
    let C' : FinLaw GN := J_AD.snd
    let P' : GN → FinLaw GN := fun d => J_AD.condSnd d
    -- Check (P' d).translate d = P' d via flipping the fair coin!
    have hinv : ∀ d : GN, 0 < C'.p d → (P' d).translate d = P' d := by
      intro d hd
      ext g
      rw [FinLaw.translate_p, J_AD.condSnd_p_of_pos hd, J_AD.condSnd_p_of_pos hd]
      congr 1
      have hsub_add : g - d = g + d := two_torsion_sub htN g d
      rw [hsub_add]
      unfold J_AD; rw [FinLaw.map_p, FinLaw.map_p, Finset.sum_filter, Finset.sum_filter]
      let eFlip : Bool × (Fin N → ω) ≃ Bool × (Fin N → ω) :=
        { toFun := fun p => (!p.1, p.2), invFun := fun p => (!p.1, p.2),
          left_inv := fun ⟨b, w⟩ => by cases b <;> rfl, right_inv := fun ⟨b, w⟩ => by cases b <;> rfl }
      refine Fintype.sum_equiv eFlip _ _ (fun ⟨b, w⟩ => ?_)
      have hp_eq : ΩN.p (eFlip (b, w)) = ΩN.p (b, w) := by
        dsimp only [ΩN, eFlip, Equiv.coe_fn_mk]; rw [FinLaw.prod_p, FinLaw.prod_p, hfair_p, hfair_p]
      rw [hp_eq]
      have hflip_A : ∀ i, At (eFlip (b, w)) i = At (b, w) i + D (w i) := fun i => by
        have hs := hsum (w i)
        have hBA : B (w i) = A (w i) + D (w i) := by
          have := congrArg (fun x => x + B (w i)) hs
          have h1 : A (w i) + B (w i) + D (w i) + B (w i) = A (w i) + D (w i) + (B (w i) + B (w i)) := by abel
          rw [h1, two_torsion_add_self ht, add_zero, zero_add] at this
          exact this.symm
        have hAB : A (w i) = B (w i) + D (w i) := by
          have := congrArg (fun x => x + A (w i)) hs
          have h1 : A (w i) + B (w i) + D (w i) + A (w i) = B (w i) + D (w i) + (A (w i) + A (w i)) := by abel
          rw [h1, two_torsion_add_self ht, add_zero, zero_add] at this
          exact this.symm
        cases b
        · simpa [At, eFlip] using hBA
        · simpa [At, eFlip] using hAB
      have hiff : (At (b, w) = g + d ∧ Dt (b, w) = d) ↔ (At (eFlip (b, w)) = g ∧ Dt (eFlip (b, w)) = d) := by
        have hDt : Dt (eFlip (b, w)) = Dt (b, w) := rfl
        rw [hDt]; constructor
        · rintro ⟨h1, h2⟩; refine ⟨funext fun i => ?_, h2⟩
          rw [hflip_A i, h1]
          have hd_i : D (w i) = d i := congrFun h2 i
          change g i + d i + D (w i) = g i
          rw [hd_i, add_assoc, two_torsion_add_self ht, add_zero]
        · rintro ⟨h1, h2⟩; refine ⟨funext fun i => ?_, h2⟩
          have hi := congrFun h1 i
          rw [hflip_A i] at hi
          have hd_i : D (w i) = d i := congrFun h2 i
          rw [hd_i] at hi
          have := congrArg (fun x => x + d i) hi
          rw [add_assoc, two_torsion_add_self ht, add_zero] at this
          exact this
      simp only [Prod.mk.injEq]
      by_cases h1 : At (b, w) = g + d ∧ Dt (b, w) = d
      · have h2 := hiff.mp h1
        simp only [h1, h2]
      · have h2 : ¬(At (eFlip (b, w)) = g ∧ Dt (eFlip (b, w)) = d) := fun h2 => h1 (hiff.mpr h2)
        simp only [h1, h2, ↓reduceIte]
    -- Apply hsymm to (GN, FN, C', P')!
    have hmain := hsymm GN htN FN C' P' hinv
    dsimp only at hmain
    -- Identify margA = ΩN.map At!
    have hmargA : ∀ (hn : _) (hs : _),
        ({ p := fun x : Fin 7 → GN => C'.p (x 0) * ∏ j : Fin 6, (P' (x 0)).p (x j.succ),
           nonneg := hn, sum_eq_one := hs } : FinLaw (Fin 7 → GN)).map (fun x => x 1) =
        ΩN.map At := by
      intro hn hs
      ext g
      rw [FinLaw.map_p]
      have h1 : ∑ x ∈ Finset.univ.filter (fun x : Fin 7 → GN => x 1 = g),
          C'.p (x 0) * ∏ j : Fin 6, (P' (x 0)).p (x j.succ) =
          ∑ d : GN, C'.p d * (P' d).p g := by
        let e7 : (Fin 7 → GN) ≃ GN × (GN × (Fin 5 → GN)) :=
          { toFun := fun x => (x 0, (x 1, fun k => x k.succ.succ))
            invFun := fun p0 => Fin.cons p0.1 (Fin.cons p0.2.1 p0.2.2)
            left_inv := fun x => funext fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
            right_inv := fun ⟨_, _, _⟩ => rfl }
        rw [Finset.sum_filter]
        refine (Fintype.sum_equiv e7 _ (fun p0 : GN × (GN × (Fin 5 → GN)) =>
          if p0.2.1 = g then C'.p p0.1 * ((P' p0.1).p p0.2.1 * ∏ k : Fin 5, (P' p0.1).p (p0.2.2 k)) else 0)
          (fun x => by
            dsimp only [e7, Equiv.coe_fn_mk]; split_ifs
            · exact congrArg (C'.p (x 0) * ·) (Fin.prod_univ_succ _)
            · rfl)).trans ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun d _ => ?_)
        rw [Fintype.sum_prod_type, Finset.sum_eq_single g]
        · simp only [↓reduceIte, ← Finset.mul_sum]
          have hpi5 : ∑ z : Fin 5 → GN, ∏ k : Fin 5, (P' d).p (z k) = 1 := by
            simpa [FinLaw.pi_p] using (FinLaw.pi (fun _ : Fin 5 => P' d)).sum_eq_one
          rw [hpi5, mul_one]
        · intro g' _ hne; refine Finset.sum_eq_zero (fun _ _ => by simp [hne])
        · intro h; exact (h (Finset.mem_univ g)).elim
      rw [h1]
      have hfst : J_AD.fst = ΩN.map At := by unfold J_AD FinLaw.fst; rw [FinLaw.map_comp]; rfl
      rw [← hfst, FinLaw.fst_p]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rcases eq_or_lt_of_le (C'.nonneg d) with h0 | hpos
      · have hJ0 : J_AD.p (g, d) = 0 := by
          have hs : J_AD.snd.p d = 0 := h0.symm
          rw [FinLaw.snd_p] at hs
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => J_AD.nonneg (a, d))).mp hs g (Finset.mem_univ g)
        simp [← h0, hJ0]
      · rw [J_AD.condSnd_p_of_pos hpos, mul_div_cancel₀ _ (ne_of_gt hpos)]
    rw [hmargA] at hmain
    -- Identify h0 = condH J_AD, C' = ΩN.map Dt, and ∑ d, C'.p d * FN.val (P' d) = FN.condVal J_AD!
    have hC'_eq : C' = ΩN.map Dt := by unfold C' J_AD FinLaw.snd; rw [FinLaw.map_comp]; rfl
    have hH0_eq : ∑ d : GN, C'.p d * shannonH (P' d) = condH J_AD := rfl
    have hFN_eq : ∑ d : GN, C'.p d * FN.val (P' d) = FN.condVal J_AD := rfl
    -- Bound H(At), H(Dt), condH J_AD, FN.condVal J_AD using conditioning on the fair bit b : Bool!
    have hH_bool : shannonH fairB = 1 := by
      unfold fairB; rw [shannonH_uniform]; simp [Real.logb_self_eq_one]
    -- 1. H(At) ≤ H(At | b) + H(b) = (N / 2) * (H(A) + H(B)) + 1!
    have hAt_ub : shannonH (ΩN.map At) ≤ ((N : ℝ) / 2) * (shannonH (Ω.map A) + shannonH (Ω.map B)) + 1 := by
      let J_Ab : FinLaw (GN × Bool) := ΩN.map (fun p => (At p, p.1))
      have hfst : J_Ab.fst = ΩN.map At := by unfold J_Ab FinLaw.fst; rw [FinLaw.map_comp]; rfl
      have hsnd : J_Ab.snd = fairB := by
        unfold J_Ab FinLaw.snd; rw [FinLaw.map_comp]
        exact FinLaw.prod_fst fairB _
      have hmi := mutInfo_le_snd J_Ab
      have hmi_eq : mutInfo J_Ab = shannonH (ΩN.map At) - condH J_Ab := by
        unfold mutInfo; rw [condH_eq_sub, hfst]; ring
      have hcond_Ab : condH J_Ab = ((N : ℝ) / 2) * (shannonH (Ω.map A) + shannonH (Ω.map B)) := by
        unfold condH; rw [hsnd, Fintype.sum_bool, hfair_p true, hfair_p false]
        have hcond_b : ∀ b : Bool, J_Ab.condSnd b = FinLaw.pi (fun _ : Fin N => Ω.map (if b then B else A)) := by
          intro b
          have hpos : 0 < J_Ab.snd.p b := by rw [hsnd, hfair_p]; norm_num
          ext f; rw [J_Ab.condSnd_p_of_pos hpos, hsnd, hfair_p, FinLaw.pi_p]
          unfold J_Ab; rw [FinLaw.map_p]
          have hfilt : Finset.univ.filter (fun p : Bool × (Fin N → ω) => (At p, p.1) = (f, b)) =
              (Finset.univ.filter (fun w : Fin N → ω => (fun i => (if b then B else A) (w i)) = f)).image (fun w => (b, w)) := by
            ext ⟨b', w⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_image]
            constructor
            · rintro ⟨h1, rfl⟩; refine ⟨w, ?_, ⟨rfl, rfl⟩⟩; ext i; have := congrFun h1 i; cases b' <;> simpa [At] using this
            · rintro ⟨w', h1, ⟨rfl, rfl⟩⟩
              refine ⟨funext fun i => ?_, rfl⟩; have := congrFun h1 i; cases b <;> simpa [At] using this
          rw [hfilt, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
          have hsum_pi : ∑ w ∈ Finset.univ.filter (fun w : Fin N → ω => (fun i => (if b then B else A) (w i)) = f),
              ΩN.p (b, w) = (1 / 2 : ℝ) * ∏ i : Fin N, (Ω.map (if b then B else A)).p (f i) := by
            have hp : ∀ w : Fin N → ω, ΩN.p (b, w) = (1 / 2) * (FinLaw.pi (fun _ : Fin N => Ω)).p w := fun w => by
              unfold ΩN; rw [FinLaw.prod_p, hfair_p]
            simp_rw [hp, ← Finset.mul_sum]
            congr 1
            have hmap : ((FinLaw.pi (fun _ : Fin N => Ω)).map (fun w i => (if b then B else A) (w i))).p f =
                ∏ i : Fin N, (Ω.map (if b then B else A)).p (f i) := by
              rw [pi_map_coordwise, FinLaw.pi_p]
            rw [← hmap, FinLaw.map_p]
          rw [hsum_pi, mul_div_cancel_left₀ _ (by norm_num)]
        rw [hcond_b true, hcond_b false, shannonH_pi, shannonH_pi]
        simp only [↓reduceIte, Bool.false_eq_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hsnd, hH_bool] at hmi; linarith
    -- 2. H(Dt) = N * H(D)!
    have hDt_eq : shannonH C' = (N : ℝ) * shannonH (Ω.map D) := by
      rw [hC'_eq]
      have hmap : ΩN.map Dt = FinLaw.pi (fun _ : Fin N => Ω.map D) := by
        have h1 : ΩN.map Dt = (FinLaw.pi (fun _ : Fin N => Ω)).map (fun w i => D (w i)) := by
          have : ΩN.map Dt = ΩN.snd.map (fun w i => D (w i)) := by
            unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
          rw [this, FinLaw.prod_snd]
        rw [h1, pi_map_coordwise]
      rw [hmap, shannonH_pi]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    -- 3. N * condH(A, D) ≤ condH J_AD!
    have hH0_lb : (N : ℝ) * condH (Ω.map (fun x => (A x, D x))) ≤ condH J_AD := by
      -- Conditioning on b reduces entropy: H(At | Dt, b) ≤ H(At | Dt)!
      let J_ADb : FinLaw (GN × (GN × Bool)) := ΩN.map (fun p => (At p, (Dt p, p.1)))
      have hcond_le : condH J_ADb ≤ condH J_AD := by
        rw [condH_eq_sub, condH_eq_sub]
        have h1 : shannonH J_ADb = shannonH (ΩN.map (fun p => ((At p, p.1), Dt p))) :=
          shannonH_map_eq_of_bij ΩN _ _ (fun q => ((q.1, q.2.2), q.2.1)) (fun q => (q.1.1, (q.2, q.1.2)))
            (fun _ => rfl) (fun _ => rfl)
        have h2 : shannonH J_ADb.snd = shannonH (ΩN.map (fun p => (p.1, Dt p))) := by
          have hs : J_ADb.snd = ΩN.map (fun p => (Dt p, p.1)) := by unfold J_ADb FinLaw.snd; rw [FinLaw.map_comp]; rfl
          rw [hs]
          exact shannonH_map_eq_of_bij ΩN _ _ Prod.swap Prod.swap (fun _ => rfl) (fun _ => rfl)
        have h3 : J_AD.snd = ΩN.map Dt := by unfold J_AD FinLaw.snd; rw [FinLaw.map_comp]; rfl
        rw [h1, h2, h3]
        exact condH_le_of_more_cond ΩN At Prod.fst Dt
      -- Compute condH J_ADb = N * condH (Ω.map (A, D))!
      have hcond_ADb : condH J_ADb = (N : ℝ) * condH (Ω.map (fun x => (A x, D x))) := by
        rw [condH_eq_sub]
        have htop : shannonH J_ADb = (N : ℝ) * shannonH (Ω.map (fun x => (A x, D x))) + 1 := by
          -- Split J_ADb by b ∈ Bool via condH on b!
          let L : FinLaw ((GN × GN) × Bool) := ΩN.map (fun p => ((At p, Dt p), p.1))
          have hL_eq : shannonH J_ADb = shannonH L :=
            shannonH_map_eq_of_bij ΩN _ _ (fun q => ((q.1, q.2.1), q.2.2)) (fun q => (q.1.1, (q.1.2, q.2)))
              (fun _ => rfl) (fun _ => rfl)
          have hLsnd : L.snd = fairB := by
            unfold L FinLaw.snd; rw [FinLaw.map_comp]
            exact FinLaw.prod_fst fairB _
          have hL_split : shannonH L = condH L + shannonH L.snd := by linarith [condH_eq_sub L]
          rw [hL_eq, hL_split, hLsnd, hH_bool]
          congr 1
          unfold condH; rw [hLsnd, Fintype.sum_bool, hfair_p true, hfair_p false]
          have hLcond : ∀ b : Bool, L.condSnd b =
              ((FinLaw.pi (fun _ : Fin N => Ω.map (fun x => (if b then B x else A x, D x)))).map
                (fun f => (fun i => (f i).1, fun i => (f i).2))) := by
            intro b
            have hpos : 0 < L.snd.p b := by rw [hLsnd, hfair_p]; norm_num
            let eP : (Fin N → G × G) ≃ GN × GN :=
              { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
                invFun := fun p i => (p.1 i, p.2 i)
                left_inv := fun _ => rfl
                right_inv := fun ⟨_, _⟩ => rfl }
            ext ⟨ga, gd⟩
            rw [L.condSnd_p_of_pos hpos, hLsnd, hfair_p]
            have hmp : ((FinLaw.pi (fun _ : Fin N => Ω.map (fun x => (if b then B x else A x, D x)))).map eP).p (ga, gd) =
                ∏ i : Fin N, (Ω.map (fun x => (if b then B x else A x, D x))).p (ga i, gd i) := by
              rw [FinLaw.map_p_of_equiv, FinLaw.pi_p]; rfl
            change L.p ((ga, gd), b) / (1 / 2) = _
            rw [show ((FinLaw.pi (fun _ : Fin N => Ω.map (fun x => (if b then B x else A x, D x)))).map
              (fun f => (fun i => (f i).1, fun i => (f i).2))).p (ga, gd) =
              ∏ i : Fin N, (Ω.map (fun x => (if b then B x else A x, D x))).p (ga i, gd i) from hmp]
            unfold L; rw [FinLaw.map_p]
            have hfilt : Finset.univ.filter (fun p : Bool × (Fin N → ω) => ((At p, Dt p), p.1) = ((ga, gd), b)) =
                (Finset.univ.filter (fun w : Fin N → ω =>
                  (fun i => (if b then B (w i) else A (w i), D (w i))) = fun i => (ga i, gd i))).image (fun w => (b, w)) := by
              ext ⟨b', w⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_image]
              constructor
              · rintro ⟨⟨h1, h2⟩, rfl⟩; refine ⟨w, funext fun i => Prod.ext (by have := congrFun h1 i; cases b' <;> simpa [At] using this) (congrFun h2 i), ⟨rfl, rfl⟩⟩
              · rintro ⟨w', h1, ⟨rfl, rfl⟩⟩
                refine ⟨⟨funext fun i => ?_, funext fun i => ?_⟩, rfl⟩
                · have := congrArg Prod.fst (congrFun h1 i); cases b <;> simpa [At] using this
                · exact congrArg Prod.snd (congrFun h1 i)
            rw [hfilt, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
            have hp : ∀ w : Fin N → ω, ΩN.p (b, w) = (1 / 2) * (FinLaw.pi (fun _ : Fin N => Ω)).p w := fun w => by
              unfold ΩN; rw [FinLaw.prod_p, hfair_p]
            simp_rw [hp, ← Finset.mul_sum]
            rw [mul_div_cancel_left₀ _ (by norm_num : (1 / 2 : ℝ) ≠ 0)]
            have hmap : ((FinLaw.pi (fun _ : Fin N => Ω)).map (fun w i => (if b then B (w i) else A (w i), D (w i)))).p (fun i => (ga i, gd i)) =
                ∏ i : Fin N, (Ω.map (fun x => (if b then B x else A x, D x))).p (ga i, gd i) := by
              rw [pi_map_coordwise (fun _ : Fin N => Ω) (fun _ x => (if b then B x else A x, D x)), FinLaw.pi_p]
            rw [← hmap, FinLaw.map_p]
          have hH_b : ∀ b : Bool, shannonH (L.condSnd b) = (N : ℝ) * shannonH (Ω.map (fun x => (A x, D x))) := by
            intro b; rw [hLcond b]
            let eP : (Fin N → G × G) ≃ GN × GN :=
              { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
                invFun := fun p i => (p.1 i, p.2 i)
                left_inv := fun _ => rfl
                right_inv := fun ⟨_, _⟩ => rfl }
            change shannonH ((FinLaw.pi (fun _ : Fin N => Ω.map (fun x => (if b then B x else A x, D x)))).map eP) = _
            rw [shannonH_map_eq_self_of_bij _ eP eP.symm eP.left_inv, shannonH_pi]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            congr 1
            cases b
            · rfl
            · refine shannonH_map_eq_of_bij Ω _ _ (fun p => (p.1 + p.2, p.2)) (fun p => (p.1 + p.2, p.2))
                (fun x => Prod.ext (by
                  have hs := hsum x
                  have := congrArg (fun u => u + A x) hs
                  have h1 : A x + B x + D x + A x = B x + D x + (A x + A x) := by abel
                  rw [h1, two_torsion_add_self ht, add_zero, zero_add] at this
                  exact this) rfl)
                (fun x => Prod.ext (by
                  have hs := hsum x
                  have := congrArg (fun u => u + B x) hs
                  have h1 : A x + B x + D x + B x = A x + D x + (B x + B x) := by abel
                  rw [h1, two_torsion_add_self ht, add_zero, zero_add] at this
                  exact this) rfl)
          rw [hH_b true, hH_b false]; ring
        have hbot : shannonH J_ADb.snd = (N : ℝ) * shannonH (Ω.map D) + 1 := by
          have hs : J_ADb.snd = (FinLaw.pi (fun _ : Fin N => Ω.map D)).prod fairB := by
            unfold J_ADb FinLaw.snd; rw [FinLaw.map_comp]
            have h1 : ΩN.map (fun p : Bool × (Fin N → ω) => (Dt p, p.1)) =
                (FinLaw.pi (fun _ : Fin N => Ω.map D)).prod fairB := by
              ext ⟨d, b⟩; rw [FinLaw.prod_p, FinLaw.pi_p, hfair_p, FinLaw.map_p]
              have hfilt : Finset.univ.filter (fun p : Bool × (Fin N → ω) => (Dt p, p.1) = (d, b)) =
                  (Finset.univ.filter (fun w : Fin N → ω => (fun i => D (w i)) = d)).image (fun w => (b, w)) := by
                ext ⟨b', w⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_image]
                constructor
                · rintro ⟨h1, h2⟩; exact ⟨w, h1, h2.symm, rfl⟩
                · rintro ⟨w', h1, rfl, rfl⟩; exact ⟨h1, rfl⟩
              rw [hfilt, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
              have hp : ∀ w : Fin N → ω, ΩN.p (b, w) = (FinLaw.pi (fun _ : Fin N => Ω)).p w * (1 / 2) := fun w => by
                unfold ΩN; rw [FinLaw.prod_p, hfair_p, mul_comm]
              simp_rw [hp, ← Finset.sum_mul]
              congr 1
              have hmap : ((FinLaw.pi (fun _ : Fin N => Ω)).map (fun w i => D (w i))).p d =
                  ∏ i : Fin N, (Ω.map D).p (d i) := by
                rw [pi_map_coordwise, FinLaw.pi_p]
              rw [← hmap, FinLaw.map_p]
            exact h1
          rw [hs, shannonH_prod, shannonH_pi, hH_bool]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [htop, hbot, condH_eq_sub]
        have hsnd : (Ω.map (fun x => (A x, D x))).snd = Ω.map D := by unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
        rw [hsnd]; ring
      linarith
    -- 4. FN.condVal J_AD ≤ N * F.condVal (A, D) + 1!
    have hFN_ub : FN.condVal J_AD ≤ (N : ℝ) * F.condVal (Ω.map (fun x => (A x, D x))) + 1 := by
      let J_ADb : FinLaw (GN × (GN × Bool)) := ΩN.map (fun p => (At p, (Dt p, p.1)))
      -- First: FN.condVal J_AD - FN.condVal J_ADb ≤ 1 via fiberwise FN.admissible_cond!
      have hstep1 : FN.condVal J_AD - FN.condVal J_ADb ≤ 1 := by
        have hfib : ∀ d : GN, 0 < C'.p d →
            FN.val (P' d) -
              FN.condVal (((ΩN.map (fun p => (p, Dt p))).condSnd d).map (fun p => (At p, p.1))) ≤ 1 := by
          intro d hd
          let M := ((ΩN.map (fun p => (p, Dt p))).condSnd d).map (fun p => (At p, p.1))
          have hMfst : M.fst = P' d := by
            unfold M P' J_AD FinLaw.fst; rw [FinLaw.map_comp]
            exact BinCtx.condFiber_map ΩN Dt At d (by rwa [← hC'_eq])
          have hadm := FN.admissible M
          have hmi_le : mutInfo M ≤ shannonH M.snd := mutInfo_le_snd M
          have hH_le : shannonH M.snd ≤ 1 := by
            have := shannonH_le_log_card M.snd
            simpa [Real.logb_self_eq_one] using this
          rw [hMfst] at hadm
          change |FN.condVal M - FN.val (P' d)| ≤ mutInfo M at hadm
          linarith [(abs_le.mp hadm).1]
        have havg := Finset.sum_le_sum (s := Finset.univ)
          (f := fun d : GN => C'.p d * (FN.val (P' d) -
            FN.condVal (((ΩN.map (fun p => (p, Dt p))).condSnd d).map (fun p => (At p, p.1)))))
          (g := fun d : GN => C'.p d * 1) (fun d _ => by
          rcases eq_or_lt_of_le (C'.nonneg d) with h0 | hpos
          · rw [← h0]; simp
          · exact mul_le_mul_of_nonneg_left (hfib d hpos) (C'.nonneg d))
        simp_rw [mul_sub, Finset.sum_sub_distrib, mul_one, C'.sum_eq_one] at havg
        -- Identify ∑ d, C'.p d * FN.condVal (((ΩN.map (p, Dt p)).condSnd d).map (At, b)) = FN.condVal J_ADb!
        have hcond_eq : ∑ d : GN, C'.p d *
            FN.condVal (((ΩN.map (fun p => (p, Dt p))).condSnd d).map (fun p => (At p, p.1))) =
            FN.condVal J_ADb := by
          -- Directly use the same condFiber_avg_condVal pattern (with Bool instead of G):
          have hswap : FN.condVal J_ADb = FN.condVal (ΩN.map (fun p => (At p, (p.1, Dt p)))) := by
            have hmap : J_ADb = (ΩN.map (fun p => (At p, (p.1, Dt p)))).map (fun q => (q.1, (Equiv.prodComm Bool GN) q.2)) := by
              unfold J_ADb; rw [FinLaw.map_comp]; rfl
            have h1 := condGapSign_map_snd_equiv FN (fun _ => true) (ΩN.map (fun p => (At p, (p.1, Dt p)))) (Equiv.prodComm Bool GN)
            rw [← hmap, condGapSign_const_true] at h1
            have h2 := condGapSign_const_true FN (ΩN.map (fun p => (At p, (p.1, Dt p))))
            change penMinSubgroup FN - FN.condVal J_ADb = condGapSign FN (fun _ => true) (ΩN.map (fun p => (At p, (p.1, Dt p)))) at h1
            linarith
          rw [hswap, hC'_eq]
          -- Same proof as condFiber_avg_condVal with β = GN, D = Prod.fst : Bool × (Fin N → ω) → Bool:
          let J0 := ΩN.map (fun p => (p, Dt p))
          let K0 := ΩN.map (fun p => (At p, (p.1, Dt p)))
          have hK0snd : K0.snd = ΩN.map (fun p => (p.1, Dt p)) := by unfold K0 FinLaw.snd; rw [FinLaw.map_comp]; rfl
          unfold AdmissiblePenalty.condVal
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl (fun d _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          have hsnd_d : ∀ (hd : 0 < (ΩN.map Dt).p d),
              ((J0.condSnd d).map (fun p => (At p, p.1))).snd.p b =
                (ΩN.map (fun p => (p.1, Dt p))).p (b, d) / (ΩN.map Dt).p d := by
            intro hd
            have h1 : ((J0.condSnd d).map (fun p => (At p, p.1))).snd = (J0.condSnd d).map Prod.fst := by
              unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
            rw [h1, BinCtx.condFiber_map ΩN Dt Prod.fst d hd]
            have hd2 : 0 < (ΩN.map (fun p => (p.1, Dt p))).snd.p d := by
              have : (ΩN.map (fun p => (p.1, Dt p))).snd = ΩN.map Dt := by unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
              rwa [this]
            rw [(ΩN.map (fun p => (p.1, Dt p))).condSnd_p_of_pos hd2]
            have : (ΩN.map (fun p => (p.1, Dt p))).snd = ΩN.map Dt := by unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
            rw [this]
          change _ = K0.snd.p (b, d) * FN.val (K0.condSnd (b, d))
          rcases eq_or_lt_of_le ((ΩN.map Dt).nonneg d) with h0 | hd
          · have hK0z : K0.snd.p (b, d) = 0 := by
              rw [hK0snd, FinLaw.map_p]
              have hD0 : (ΩN.map Dt).p d = 0 := h0.symm
              rw [FinLaw.map_p] at hD0
              refine Finset.sum_eq_zero (fun p hp => ?_)
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hp
              exact (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => ΩN.nonneg q)).mp hD0 p (by simp [hp.2])
            simp [← h0, hK0z]
          · rw [← mul_assoc, hsnd_d hd, mul_div_cancel₀ _ (ne_of_gt hd), ← hK0snd]
            rcases eq_or_lt_of_le (K0.snd.nonneg (b, d)) with hK0z | hKpos
            · simp [← hK0z]
            · congr 2
              have hbd_pos : 0 < ((J0.condSnd d).map (fun p => (At p, p.1))).snd.p b := by
                rw [hsnd_d hd, ← hK0snd]; exact div_pos hKpos hd
              ext a
              rw [((J0.condSnd d).map (fun p => (At p, p.1))).condSnd_p_of_pos hbd_pos,
                  K0.condSnd_p_of_pos hKpos, hsnd_d hd, hK0snd,
                  BinCtx.condFiber_map ΩN Dt (fun p => (At p, p.1)) d hd]
              have hdAB : 0 < (ΩN.map (fun p => ((At p, p.1), Dt p))).snd.p d := by
                have : (ΩN.map (fun p => ((At p, p.1), Dt p))).snd = ΩN.map Dt := by unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
                rwa [this]
              rw [(ΩN.map (fun p => ((At p, p.1), Dt p))).condSnd_p_of_pos hdAB]
              have hsndAB : (ΩN.map (fun p => ((At p, p.1), Dt p))).snd = ΩN.map Dt := by
                unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
              rw [hsndAB, div_div_div_cancel_right₀ (ne_of_gt hd)]
              congr 1; unfold K0; rw [FinLaw.map_p, FinLaw.map_p]
              refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext p; simp [Prod.mk.injEq, and_assoc]
        rw [hcond_eq] at havg; exact havg
      -- Second: FN.condVal J_ADb = N * F.condVal (Ω.map (A, D)) using F.chainLift_pi!
      have hstep2 : FN.condVal J_ADb = (N : ℝ) * F.condVal (Ω.map (fun x => (A x, D x))) := by
        let J_base := Ω.map (fun x => (A x, D x))
        have hJ_snd : J_base.snd = Ω.map D := by unfold J_base FinLaw.snd; rw [FinLaw.map_comp]; rfl
        have hADb_snd : J_ADb.snd = (FinLaw.pi (fun _ : Fin N => Ω.map D)).prod fairB := by
          unfold J_ADb FinLaw.snd; rw [FinLaw.map_comp]
          ext ⟨d, b⟩; rw [FinLaw.prod_p, FinLaw.pi_p, hfair_p, FinLaw.map_p]
          have hfilt : Finset.univ.filter (fun p : Bool × (Fin N → ω) => (Dt p, p.1) = (d, b)) =
              (Finset.univ.filter (fun w : Fin N → ω => (fun i => D (w i)) = d)).image (fun w => (b, w)) := by
            ext ⟨b', w⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_image]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨w, h1, h2.symm, rfl⟩
            · rintro ⟨w', h1, rfl, rfl⟩; exact ⟨h1, rfl⟩
          dsimp only [Function.comp_apply]
          rw [hfilt, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
          have hp : ∀ w : Fin N → ω, ΩN.p (b, w) = (FinLaw.pi (fun _ : Fin N => Ω)).p w * (1 / 2) := fun w => by
            unfold ΩN; rw [FinLaw.prod_p, hfair_p, mul_comm]
          simp_rw [hp, ← Finset.sum_mul]; congr 1
          have hmap : ((FinLaw.pi (fun _ : Fin N => Ω)).map (fun w i => D (w i))).p d =
              ∏ i : Fin N, (Ω.map D).p (d i) := by rw [pi_map_coordwise, FinLaw.pi_p]
          rw [← hmap, FinLaw.map_p]
        have hADb_cond : ∀ (d : GN) (b : Bool), 0 < (FinLaw.pi (fun _ : Fin N => Ω.map D)).p d →
            J_ADb.condSnd (d, b) = FinLaw.pi (fun i =>
              if b then (J_base.condSnd (d i)).translate (d i) else J_base.condSnd (d i)) := by
          intro d b hd_pos
          have hpos : 0 < J_ADb.snd.p (d, b) := by
            rw [hADb_snd, FinLaw.prod_p, hfair_p]; linarith
          have hi_pos : ∀ i : Fin N, 0 < (Ω.map D).p (d i) := fun i => by
            by_contra hle; push Not at hle
            have h0 : (Ω.map D).p (d i) = 0 := le_antisymm hle ((Ω.map D).nonneg _)
            rw [FinLaw.pi_p] at hd_pos
            have hprod0 : ∏ j : Fin N, (Ω.map D).p (d j) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i) h0
            linarith
          ext f
          rw [J_ADb.condSnd_p_of_pos hpos, hADb_snd, FinLaw.prod_p, hfair_p, FinLaw.pi_p, FinLaw.pi_p]
          unfold J_ADb; rw [FinLaw.map_p]
          have hfilt : Finset.univ.filter (fun p : Bool × (Fin N → ω) => (At p, (Dt p, p.1)) = (f, (d, b))) =
              (Finset.univ.filter (fun w : Fin N → ω =>
                (fun i => (if b then B (w i) else A (w i), D (w i))) = fun i => (f i, d i))).image (fun w => (b, w)) := by
            ext ⟨b', w⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_image]
            constructor
            · rintro ⟨h1, h2, rfl⟩; refine ⟨w, funext fun i => Prod.ext (by have := congrFun h1 i; cases b' <;> simpa [At] using this) (congrFun h2 i), ⟨rfl, rfl⟩⟩
            · rintro ⟨w', h1, ⟨rfl, rfl⟩⟩
              refine ⟨funext fun i => ?_, funext fun i => ?_, rfl⟩
              · have := congrArg Prod.fst (congrFun h1 i); cases b <;> simpa [At] using this
              · exact congrArg Prod.snd (congrFun h1 i)
          rw [hfilt, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
          have hp : ∀ w : Fin N → ω, ΩN.p (b, w) = (FinLaw.pi (fun _ : Fin N => Ω)).p w * (1 / 2) := fun w => by
            unfold ΩN; rw [FinLaw.prod_p, hfair_p, mul_comm]
          simp_rw [hp, ← Finset.sum_mul, mul_div_mul_right _ _ (by norm_num : (1 / 2 : ℝ) ≠ 0)]
          have hmap : ((FinLaw.pi (fun _ : Fin N => Ω)).map (fun w i => (if b then B (w i) else A (w i), D (w i)))).p (fun i => (f i, d i)) =
              ∏ i : Fin N, (Ω.map (fun x => (if b then B x else A x, D x))).p (f i, d i) := by
            rw [pi_map_coordwise (fun _ : Fin N => Ω) (fun _ x => (if b then B x else A x, D x)), FinLaw.pi_p]
          rw [← FinLaw.map_p, hmap, ← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl (fun i _ => ?_)
          have hdi : 0 < J_base.snd.p (d i) := by rw [hJ_snd]; exact hi_pos i
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [J_base.condSnd_p_of_pos hdi, hJ_snd]
          · simp only [↓reduceIte]
            rw [FinLaw.translate_p, J_base.condSnd_p_of_pos hdi, hJ_snd, two_torsion_sub ht]
            congr 1; unfold J_base; rw [FinLaw.map_p, FinLaw.map_p]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
            constructor
            · rintro ⟨hB, hD⟩; refine ⟨?_, hD⟩
              have hs := hsum x; rw [hB, hD] at hs
              have := congrArg (fun u => u + A x) hs
              have h1 : A x + f i + d i + A x = f i + d i + (A x + A x) := by abel
              rw [h1, two_torsion_add_self ht, add_zero, zero_add] at this
              exact this.symm
            · rintro ⟨hA, hD⟩; refine ⟨?_, hD⟩
              have hs := hsum x; rw [hA, hD] at hs
              have := congrArg (fun u => u + B x) hs
              have h1 : f i + d i + B x + d i + B x = f i + (d i + d i) + (B x + B x) := by abel
              rw [h1, two_torsion_add_self ht, two_torsion_add_self ht, add_zero, add_zero, zero_add] at this
              exact this.symm
        conv_lhs => unfold AdmissiblePenalty.condVal
        rw [Fintype.sum_prod_type]
        have hinner_d : ∀ d : GN,
            ∑ b : Bool, J_ADb.snd.p (d, b) * FN.val (J_ADb.condSnd (d, b)) =
              (FinLaw.pi (fun _ : Fin N => Ω.map D)).p d * ∑ i : Fin N, F.val (J_base.condSnd (d i)) := by
          intro d
          rcases eq_or_lt_of_le ((FinLaw.pi (fun _ : Fin N => Ω.map D)).nonneg d) with h0 | hd_pos
          · simp [hADb_snd, FinLaw.prod_p, ← h0]
          · rw [Fintype.sum_bool, hADb_snd, FinLaw.prod_p, FinLaw.prod_p, hfair_p true, hfair_p false,
                hADb_cond d true hd_pos, hADb_cond d false hd_pos,
                F.chainLift_pi, F.chainLift_pi]
            have htr : ∑ i : Fin N, F.val ((J_base.condSnd (d i)).translate (d i)) =
                ∑ i : Fin N, F.val (J_base.condSnd (d i)) :=
              Finset.sum_congr rfl (fun i _ => F.translate_inv _ _)
            simp only [↓reduceIte, Bool.false_eq_true, htr]; ring
        simp_rw [hinner_d, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hcoord : ∀ i : Fin N,
            ∑ d : GN, (FinLaw.pi (fun _ : Fin N => Ω.map D)).p d * F.val (J_base.condSnd (d i)) =
              F.condVal J_base := by
          intro i
          have hmarg_i : (FinLaw.pi (fun _ : Fin N => Ω.map D)).map (fun d : GN => d i) = Ω.map D :=
            FinLaw.pi_eval (fun _ : Fin N => Ω.map D) i
          have hfib_sum : ∀ g : G,
              ∑ d ∈ Finset.univ.filter (fun d : GN => d i = g), (FinLaw.pi (fun _ : Fin N => Ω.map D)).p d =
                (Ω.map D).p g := fun g => by
            conv_rhs => rw [← hmarg_i, FinLaw.map_p]
          calc ∑ d : GN, (FinLaw.pi (fun _ : Fin N => Ω.map D)).p d * F.val (J_base.condSnd (d i))
              = ∑ g : G, ∑ d ∈ Finset.univ.filter (fun d : GN => d i = g),
                  (FinLaw.pi (fun _ : Fin N => Ω.map D)).p d * F.val (J_base.condSnd (d i)) :=
                (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
            _ = ∑ g : G, ∑ d ∈ Finset.univ.filter (fun d : GN => d i = g),
                  (FinLaw.pi (fun _ : Fin N => Ω.map D)).p d * F.val (J_base.condSnd g) := by
                refine Finset.sum_congr rfl (fun g _ => Finset.sum_congr rfl (fun d hd => ?_))
                rw [(Finset.mem_filter.mp hd).2]
            _ = ∑ g : G, (Ω.map D).p g * F.val (J_base.condSnd g) := by
                refine Finset.sum_congr rfl (fun g _ => by rw [← Finset.sum_mul, hfib_sum g])
            _ = F.condVal J_base := by unfold AdmissiblePenalty.condVal; rw [hJ_snd]
        simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rfl
      linarith
    -- 5. Combine with penMinSubgroup_chainLift_ge and express I_AB, I_AD, I_BD!
    have hmin_ge : (N : ℝ) * penMinSubgroup F ≤ penMinSubgroup FN := penMinSubgroup_chainLift_ge F N
    have hH_BD : condH (Ω.map (fun x => (B x, D x))) = condH (Ω.map (fun x => (A x, D x))) := by
      rw [condH_eq_sub, condH_eq_sub]
      have hs1 : (Ω.map (fun x => (B x, D x))).snd = Ω.map D := by unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
      have hs2 : (Ω.map (fun x => (A x, D x))).snd = Ω.map D := by unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
      rw [hs1, hs2]
      congr 1
      refine shannonH_map_eq_of_bij Ω _ _ (fun p => (p.1 + p.2, p.2)) (fun p => (p.1 + p.2, p.2))
        (fun x => Prod.ext (by
          have hs := hsum x; have := congrArg (fun u => u + A x) hs
          have h1 : A x + B x + D x + A x = B x + D x + (A x + A x) := by abel
          rw [h1, two_torsion_add_self ht, add_zero, zero_add] at this; exact this) rfl)
        (fun x => Prod.ext (by
          have hs := hsum x; have := congrArg (fun u => u + B x) hs
          have h1 : A x + B x + D x + B x = A x + D x + (B x + B x) := by abel
          rw [h1, two_torsion_add_self ht, add_zero, zero_add] at this; exact this) rfl)
    have hH_AB_AD : shannonH (Ω.map (fun x => (A x, B x))) = shannonH (Ω.map (fun x => (A x, D x))) :=
      shannonH_map_eq_of_bij Ω _ _ (fun p => (p.1, p.1 + p.2)) (fun p => (p.1, p.1 + p.2))
        (fun x => Prod.ext rfl (by
          have hs := hsum x; have := congrArg (fun u => u + D x) hs
          have h1 : A x + B x + D x + D x = A x + B x + (D x + D x) := by abel
          rw [h1, two_torsion_add_self ht, add_zero, zero_add] at this; exact this))
        (fun x => Prod.ext rfl (by
          have hs := hsum x; have := congrArg (fun u => u + B x) hs
          have h1 : A x + B x + D x + B x = A x + D x + (B x + B x) := by abel
          rw [h1, two_torsion_add_self ht, add_zero, zero_add] at this; exact this))
    have hI_AB : I_AB = shannonH (Ω.map A) + shannonH (Ω.map B) - shannonH (Ω.map D) - condH (Ω.map (fun x => (A x, D x))) := by
      unfold I_AB mutInfo
      have h1 : (Ω.map (fun x => (A x, B x))).fst = Ω.map A := by unfold FinLaw.fst; rw [FinLaw.map_comp]; rfl
      have h2 : (Ω.map (fun x => (A x, B x))).snd = Ω.map B := by unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
      have h3 : (Ω.map (fun x => (A x, D x))).snd = Ω.map D := by unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
      rw [h1, h2, hH_AB_AD, condH_eq_sub, h3]; ring
    have hI_AD_BD : I_AD + I_BD = shannonH (Ω.map A) + shannonH (Ω.map B) - 2 * condH (Ω.map (fun x => (A x, D x))) := by
      unfold I_AD I_BD mutInfo
      have hH_BD' := hH_BD
      rw [condH_eq_sub, condH_eq_sub] at hH_BD'
      rw [condH_eq_sub]
      have h1 : (Ω.map (fun x => (A x, D x))).fst = Ω.map A := by unfold FinLaw.fst; rw [FinLaw.map_comp]; rfl
      have h2 : (Ω.map (fun x => (B x, D x))).fst = Ω.map B := by unfold FinLaw.fst; rw [FinLaw.map_comp]; rfl
      have hs1 : (Ω.map (fun x => (A x, D x))).snd = Ω.map D := by unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
      have hs2 : (Ω.map (fun x => (B x, D x))).snd = Ω.map D := by unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
      rw [hs1, hs2] at hH_BD'
      rw [h1, h2, hs1, hs2]
      linarith
    rw [hH0_eq, hFN_eq, hDt_eq] at hmain
    have hxvar_ub : 2 * (shannonH (ΩN.map At) - condH J_AD) - ((N : ℝ) * shannonH (Ω.map D) - condH J_AD) ≤
        (N : ℝ) * I_AB + 2 := by rw [hI_AB]; linarith
    have hsvar_ub : 2 * (shannonH (ΩN.map At) - condH J_AD) ≤ (N : ℝ) * (I_AD + I_BD) + 2 := by
      rw [hI_AD_BD]; linarith
    have ha_mul := mul_le_mul_of_nonneg_left hxvar_ub ha
    have hc_mul := mul_le_mul_of_nonneg_left hsvar_ub hc
    dsimp only [gap]; linarith
  -- By Archimedean property, gap ≤ 0!
  by_contra hgt
  push Not at hgt
  have hgap_pos : 0 < gap := by dsimp only [gap]; linarith
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((2 * a + 2 * c + 1) / gap)
  have h1 := hN N
  have h2 : 2 * a + 2 * c + 1 < (N : ℝ) * gap := (div_lt_iff₀ hgap_pos).mp hN_gt
  linarith

/-- Joint binary system cap scaled by `lam ≥ 1`:
    `(B(2) ≤ 11/2 · lam)` together with the three cyclic curve points `(3, 6)`, `(23/5, 23/5)`, `(99/16, 33/8)`. -/
def IsBinSystemCap (lam : ℝ) : Prop :=
  IsDiffCap 2 (lam * (11 / 2)) ∧
  IsCyclicCap 2 (lam * 3) (lam * 6) ∧
  IsCyclicCap 2 (lam * (23 / 5)) (lam * (23 / 5)) ∧
  IsCyclicCap 2 (lam * (99 / 16)) (lam * (33 / 8))

lemma isCyclicCap_mono {m : ℕ} {a₁ c₁ a₂ c₂ : ℝ} (h : IsCyclicCap m a₁ c₁)
    (ha : a₁ ≤ a₂) (hc : c₁ ≤ c₂) : IsCyclicCap m a₂ c₂ := fun G _ _ ht _ω _ Ω A B C hsum F =>
  (h G ht Ω A B C hsum F).trans (add_le_add
    (mul_le_mul_of_nonneg_right ha (mutInfo_nonneg _))
    (mul_le_mul_of_nonneg_right hc (add_nonneg (mutInfo_nonneg _) (mutInfo_nonneg _))))

/-- Base case `lam = 3`: follows directly from `cert2_pairCap : IsPairCap 2 (131 / 20)`. -/
lemma isBinSystemCap_three : IsBinSystemCap 3 := by
  have hdiff655 : IsDiffCap 2 (131 / 20) := by
    intro G _ _ ht F X
    have hpair := cert2_pairCap G ht F X X
    have hXneg : X.neg = X := by
      ext g; rw [FinLaw.neg_p, two_torsion_neg ht]
    have hsum_diff : ruzsaSum X X = ruzsaDiff X X := by
      unfold ruzsaSum ruzsaDiff
      congr 1; congr 1
      unfold FinLaw.convAdd FinLaw.convSub
      congr 1; funext ⟨x, y⟩; exact (two_torsion_sub ht x y).symm
    rw [hXneg, max_self, hsum_diff] at hpair
    linarith
  have hcyc655 : IsCyclicCap 2 (131 / 20) (131 / 20) :=
    IsDiffCap.to_cyclicCap (by norm_num) hdiff655
  exact ⟨isDiffCap_mono hdiff655 (by norm_num),
         isCyclicCap_mono hcyc655 (by norm_num) (by norm_num),
         isCyclicCap_mono hcyc655 (by norm_num) (by norm_num),
         isCyclicCap_mono hcyc655 (by norm_num) (by norm_num)⟩

/-- Construct a `BinCtx` for the scaled penalty `F.scale lam hlam` from `IsBinSystemCap lam` (`lam ≥ 1`). -/
noncomputable def mkScaledBinCtx {G : Type} [AddCommGroup G] [Fintype G] {inner : Bool}
    (ht : IsTorsion 2 G) (F : AdmissiblePenalty G) (C : FinLaw G) (P : G → FinLaw G)
    (hinv : inner = true → ∀ c : G, 0 < C.p c → (P c).translate c = P c)
    {lam : ℝ} (hlam : 1 ≤ lam) (hsys : IsBinSystemCap lam) : BinCtx G inner := by
  have hs0 : 0 ≤ 1 / lam := div_nonneg zero_le_one (by linarith)
  have hlam_pos : 0 < lam := by linarith
  refine
    { ht := ht
      F := F.scale lam hlam
      C := C
      P := P
      hinv := hinv
      hdiff := fun _ ι _ W Q => by
        have hens := ensemble_rule_of_diffCap (by norm_num) hsys.1 ht F W Q
        have hmul := mul_le_mul_of_nonneg_left hens hs0
        rw [penMinSubgroup_scale F lam hlam]
        have hrew : (1 / lam) * ((∑ i, W.p i * F.val (Q i)) +
            lam * (11 / 2) * ∑ i, ∑ j, W.p i * W.p j * ruzsaDiff (Q i) (Q j)) =
            (∑ i, W.p i * (F.scale lam hlam).val (Q i)) +
            (11 / 2) * ∑ i, ∑ j, W.p i * W.p j * ruzsaDiff (Q i) (Q j) := by
          have h1 : (1 / lam) * ∑ i, W.p i * F.val (Q i) =
              ∑ i, W.p i * (F.val (Q i) / lam) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
          rw [mul_add, h1]
          have h2 : (1 / lam) * (lam * (11 / 2) * ∑ i, ∑ j, W.p i * W.p j * ruzsaDiff (Q i) (Q j)) =
              (11 / 2) * ∑ i, ∑ j, W.p i * W.p j * ruzsaDiff (Q i) (Q j) := by
            field_simp [ne_of_gt hlam_pos]
          rw [h2]; rfl
        have hdiv_eq : penMinSubgroup F / lam = (1 / lam) * penMinSubgroup F := by ring
        linarith
      hcyc := fun idx a80 b80 hcurve ω _ Ω A B D hsum => by
        rw [penMinSubgroup_scale F lam hlam, F.condVal_scale lam hlam]
        have h1 : penMinSubgroup F / lam - F.condVal (Ω.map (fun x => (A x, D x))) / lam =
            (1 / lam) * (penMinSubgroup F - F.condVal (Ω.map (fun x => (A x, D x)))) := by ring
        rw [h1]
        unfold binCurve80 at hcurve
        rcases idx with _ | _ | _ | idx <;> simp at hcurve
        · rcases hcurve with ⟨rfl, rfl⟩
          have hc := isCyclicCap_univ hsys.2.1 ht Ω A B D hsum F
          have hmul := mul_le_mul_of_nonneg_left hc hs0
          have hrew : (1 / lam) * (lam * 3 * mutInfo (Ω.map (fun x => (A x, B x))) +
              lam * 6 * (mutInfo (Ω.map (fun x => (A x, D x))) + mutInfo (Ω.map (fun x => (B x, D x))))) =
              ((240 : ℤ) : ℝ) / 80 * mutInfo (Ω.map (fun x => (A x, B x))) +
              ((480 : ℤ) : ℝ) / 80 * (mutInfo (Ω.map (fun x => (A x, D x))) + mutInfo (Ω.map (fun x => (B x, D x)))) := by
            push_cast; field_simp [ne_of_gt hlam_pos]; ring
          linarith
        · rcases hcurve with ⟨rfl, rfl⟩
          have hc := isCyclicCap_univ hsys.2.2.1 ht Ω A B D hsum F
          have hmul := mul_le_mul_of_nonneg_left hc hs0
          have hrew : (1 / lam) * (lam * (23 / 5) * mutInfo (Ω.map (fun x => (A x, B x))) +
              lam * (23 / 5) * (mutInfo (Ω.map (fun x => (A x, D x))) + mutInfo (Ω.map (fun x => (B x, D x))))) =
              ((368 : ℤ) : ℝ) / 80 * mutInfo (Ω.map (fun x => (A x, B x))) +
              ((368 : ℤ) : ℝ) / 80 * (mutInfo (Ω.map (fun x => (A x, D x))) + mutInfo (Ω.map (fun x => (B x, D x)))) := by
            push_cast; field_simp [ne_of_gt hlam_pos]; ring
          linarith
        · rcases hcurve with ⟨rfl, rfl⟩
          have hc := isCyclicCap_univ hsys.2.2.2 ht Ω A B D hsum F
          have hmul := mul_le_mul_of_nonneg_left hc hs0
          have hrew : (1 / lam) * (lam * (99 / 16) * mutInfo (Ω.map (fun x => (A x, B x))) +
              lam * (33 / 8) * (mutInfo (Ω.map (fun x => (A x, D x))) + mutInfo (Ω.map (fun x => (B x, D x))))) =
              ((495 : ℤ) : ℝ) / 80 * mutInfo (Ω.map (fun x => (A x, B x))) +
              ((330 : ℤ) : ℝ) / 80 * (mutInfo (Ω.map (fun x => (A x, D x))) + mutInfo (Ω.map (fun x => (B x, D x)))) := by
            push_cast; field_simp [ne_of_gt hlam_pos]; ring
          linarith }

/-- Strict contraction ratio `rho < 1` across the four binary certificates `binCert0..3`. -/
noncomputable def binContractRho : ℝ :=
  max ((binCert0LastW : ℝ) * 2 / (11 * (binCert0Denom : ℝ)))
    (max ((binCert1LastW : ℝ) / (6 * (binCert1Denom : ℝ)))
      (max ((binCert2LastW : ℝ) * 5 / (23 * (binCert2Denom : ℝ)))
           ((binCert3LastW : ℝ) * 8 / (33 * (binCert3Denom : ℝ)))))

lemma binContractRho_pos_and_lt_one : 0 < binContractRho ∧ binContractRho < 1 := by
  have h0 : 0 < (binCert0Denom : ℝ) ∧ 0 < (binCert0LastW : ℝ) ∧ (binCert0LastW : ℝ) * 2 < 11 * (binCert0Denom : ℝ) := by
    norm_num [binCert0Denom, binCert0LastW]
  have h1 : 0 < (binCert1Denom : ℝ) ∧ 0 < (binCert1LastW : ℝ) ∧ (binCert1LastW : ℝ) < 6 * (binCert1Denom : ℝ) := by
    norm_num [binCert1Denom, binCert1LastW]
  have h2 : 0 < (binCert2Denom : ℝ) ∧ 0 < (binCert2LastW : ℝ) ∧ (binCert2LastW : ℝ) * 5 < 23 * (binCert2Denom : ℝ) := by
    norm_num [binCert2Denom, binCert2LastW]
  have h3 : 0 < (binCert3Denom : ℝ) ∧ 0 < (binCert3LastW : ℝ) ∧ (binCert3LastW : ℝ) * 8 < 33 * (binCert3Denom : ℝ) := by
    norm_num [binCert3Denom, binCert3LastW]
  unfold binContractRho
  constructor
  · exact lt_of_lt_of_le (div_pos (by linarith) (by linarith)) (le_max_left _ _)
  · refine max_lt ((div_lt_one (by linarith)).mpr h0.2.2)
      (max_lt ((div_lt_one (by linarith)).mpr h1.2.2)
        (max_lt ((div_lt_one (by linarith)).mpr h2.2.2) ((div_lt_one (by linarith)).mpr h3.2.2)))

/-- One contraction step: `IsBinSystemCap lam → IsBinSystemCap (max 1 (binContractRho * lam))`. -/
lemma isBinSystemCap_contract {lam : ℝ} (hlam : 1 ≤ lam) (hsys : IsBinSystemCap lam) :
    IsBinSystemCap (max 1 (binContractRho * lam)) := by
  have hlam_pos : 0 < lam := by linarith
  have hr0 : (binCert0LastW : ℝ) * 2 / (11 * (binCert0Denom : ℝ)) ≤ binContractRho := le_max_left _ _
  have hr1 : (binCert1LastW : ℝ) / (6 * (binCert1Denom : ℝ)) ≤ binContractRho :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hr2 : (binCert2LastW : ℝ) * 5 / (23 * (binCert2Denom : ℝ)) ≤ binContractRho :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hr3 : (binCert3LastW : ℝ) * 8 / (33 * (binCert3Denom : ℝ)) ≤ binContractRho :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hmax_le : binContractRho * lam ≤ max 1 (binContractRho * lam) := le_max_right _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Cert 0 -> IsDiffCap 2 (max 1 (rho * lam) * (11 / 2))
    refine isDiffCap_mono (b₁ := ((binCert0LastW : ℝ) / (binCert0Denom : ℝ)) * lam) ?_ ?_
    · intro G _ _ ht F X
      let ctx := mkScaledBinCtx (inner := false) ht F (FinLaw.dirac 0) (fun _ => X)
        (fun h => by cases h) hlam hsys
      have hres := ctx.verifyBinCert_sound binHReps binUReps binRReps binH3Oid (by decide)
        binCert0Denom binCert0LastW 0 0 11 2 binCert0Rows binCert0_masksValid binCert0_verified
      have hineq := hres.2.2.2.1 rfl
      have hden_pos : (0 : ℝ) < (binCert0Denom : ℝ) := by exact_mod_cast hres.1
      -- Identify ctx.goalVal = (1 / lam) * (penMinSubgroup F - F.val X) and ctx.semH [3] = ruzsaDiff X X!
      have hgoal : ctx.goalVal = (1 / lam) * (penMinSubgroup F - F.val X) := by
        unfold BinCtx.goalVal
        change penMinSubgroup (F.scale lam hlam) - ∑ c : G, (FinLaw.dirac 0).p c * (F.scale lam hlam).val X = _
        rw [penMinSubgroup_scale F lam hlam, ← Finset.sum_mul, (FinLaw.dirac 0).sum_eq_one, one_mul]
        change penMinSubgroup F / lam - F.val X / lam = _
        ring
      have hsem3 : ctx.semH [3] = ruzsaDiff X X := by
        unfold BinCtx.semH BinCtx.h0; dsimp only
        have hrb : binRref [3] = [3] := rfl
        rw [hrb]
        simp only [List.length_singleton, Nat.cast_one, one_mul]
        change (∑ c : G, (FinLaw.dirac 0).p c * shannonH ((FinLaw.pi (fun _ : Fin 6 => X)).map (evalBinSpace 6 [3]))) -
            (∑ c : G, (FinLaw.dirac 0).p c * shannonH X) = _
        rw [← Finset.sum_mul, ← Finset.sum_mul, (FinLaw.dirac 0).sum_eq_one, one_mul, one_mul]
        have hmap3 : shannonH ((FinLaw.pi (fun _ : Fin 6 => X)).map (evalBinSpace 6 [3])) =
            shannonH (X.convSub X) := by
          have hconv : (FinLaw.pi (fun _ : Fin 6 => X)).map (fun z : Fin 6 → G => evalBinMask 6 3 z) = X.convSub X := by
            have heval3 : ∀ z : Fin 6 → G, evalBinMask 6 3 z = z 0 - z 1 := fun z => by
              unfold evalBinMask evalBinVec
              rw [Fin.sum_univ_six]
              have hb0 : binVec 6 3 0 = 1 := rfl
              have hb1 : binVec 6 3 1 = 1 := rfl
              have hb2 : binVec 6 3 2 = 0 := rfl
              have hb3 : binVec 6 3 3 = 0 := rfl
              have hb4 : binVec 6 3 4 = 0 := rfl
              have hb5 : binVec 6 3 5 = 0 := rfl
              simp only [hb0, hb1, hb2, hb3, hb4, hb5, ↓reduceIte, zero_ne_one, add_zero]
              exact (two_torsion_sub ht (z 0) (z 1)).symm
            have h1 : (FinLaw.pi (fun _ : Fin 6 => X)).map (fun z : Fin 6 → G => evalBinMask 6 3 z) =
                ((FinLaw.pi (fun _ : Fin 6 => X)).map (fun z => (z 0, z 1))).map (fun p => p.1 - p.2) := by
              rw [FinLaw.map_comp]; congr 1; funext z; exact heval3 z
            have hpair : (FinLaw.pi (fun _ : Fin 6 => X)).map (fun z => (z 0, z 1)) = X.prod X := by
              classical
              ext ⟨a, b⟩
              rw [FinLaw.prod_p, FinLaw.map_p]
              have hfilt : Finset.univ.filter (fun z : Fin 6 → G => (z 0, z 1) = (a, b)) =
                  Finset.univ.image (fun tail : Fin 4 → G => fun i : Fin 6 =>
                    match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨k + 2, hk⟩ => tail ⟨k, by omega⟩) := by
                ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_image]
                constructor
                · rintro ⟨h0, h1⟩; refine ⟨fun k => z ⟨k.1 + 2, by omega⟩, funext fun i => ?_⟩
                  rcases i with ⟨_ | _ | k, hi⟩
                  · exact h0.symm
                  · exact h1.symm
                  · rfl
                · rintro ⟨tail, rfl⟩; exact ⟨rfl, rfl⟩
              rw [hfilt, Finset.sum_image]
              · have hpi6 : ∀ tail : Fin 4 → G,
                    (FinLaw.pi (fun _ : Fin 6 => X)).p (fun i : Fin 6 =>
                      match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨k + 2, hk⟩ => tail ⟨k, by omega⟩) =
                    X.p a * X.p b * ∏ k : Fin 4, X.p (tail k) := fun tail => by
                  rw [FinLaw.pi_p, Fin.prod_univ_six, Fin.prod_univ_four]
                  change X.p a * X.p b * X.p (tail 0) * X.p (tail 1) * X.p (tail 2) * X.p (tail 3) =
                    X.p a * X.p b * (X.p (tail 0) * X.p (tail 1) * X.p (tail 2) * X.p (tail 3))
                  ring
                simp_rw [hpi6, ← Finset.mul_sum]
                have hpi4 : ∑ tail : Fin 4 → G, ∏ k : Fin 4, X.p (tail k) = 1 := by
                  simpa [FinLaw.pi_p] using (FinLaw.pi (fun _ : Fin 4 => X)).sum_eq_one
                rw [hpi4, mul_one]
              · intro t1 _ t2 _ heq; funext k
                have := congrFun heq ⟨k.1 + 2, by omega⟩; simpa using this
            rw [h1, hpair]; rfl
          rw [← hconv]
          exact shannonH_map_eq_of_bij (FinLaw.pi (fun _ : Fin 6 => X)) _ _
            (fun f => f ⟨0, by simp⟩) (fun g _ => g) (fun _ => rfl)
            (fun z => funext fun i => by fin_cases i; rfl)
        rw [hmap3]; unfold ruzsaDiff; ring
      rw [hgoal, hsem3] at hineq
      have h1 : (1 / lam) * (penMinSubgroup F - F.val X) ≤ ((binCert0LastW : ℝ) / (binCert0Denom : ℝ)) * ruzsaDiff X X := by
        have hdiv : (penMinSubgroup F - F.val X) * (1 / lam) ≤ (binCert0LastW : ℝ) * ruzsaDiff X X / (binCert0Denom : ℝ) :=
          (le_div_iff₀ hden_pos).mpr (by linarith)
        linarith [show (binCert0LastW : ℝ) * ruzsaDiff X X / (binCert0Denom : ℝ) = ((binCert0LastW : ℝ) / (binCert0Denom : ℝ)) * ruzsaDiff X X by ring]
      have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hlam_pos)
      have hcancel : lam * ((1 / lam) * (penMinSubgroup F - F.val X)) = penMinSubgroup F - F.val X := by
        field_simp [ne_of_gt hlam_pos]
      linarith
    · have hden_pos : (0 : ℝ) < (binCert0Denom : ℝ) := by norm_num [binCert0Denom]
      have hstep : (binCert0LastW : ℝ) / (binCert0Denom : ℝ) ≤ binContractRho * (11 / 2) := by
        have := mul_le_mul_of_nonneg_right hr0 (by norm_num : (0 : ℝ) ≤ 11 / 2)
        have hrew : (binCert0LastW : ℝ) * 2 / (11 * (binCert0Denom : ℝ)) * (11 / 2) =
            (binCert0LastW : ℝ) / (binCert0Denom : ℝ) := by field_simp [ne_of_gt hden_pos]
        linarith
      nlinarith
  · -- Cert 1 -> IsCyclicCap 2 (max 1 (rho * lam) * 3) (max 1 (rho * lam) * 6)
    have hden_pos : (0 : ℝ) < (binCert1Denom : ℝ) := by norm_num [binCert1Denom]
    have hlast_nn : (0 : ℝ) ≤ (binCert1LastW : ℝ) := by norm_num [binCert1LastW]
    have ha1 : (binCert1LastW : ℝ) / (2 * (binCert1Denom : ℝ)) * lam ≤ max 1 (binContractRho * lam) * 3 := by
      have : (binCert1LastW : ℝ) / (2 * (binCert1Denom : ℝ)) ≤ binContractRho * 3 := by
        have := mul_le_mul_of_nonneg_right hr1 (by norm_num : (0 : ℝ) ≤ 3)
        have hrew : (binCert1LastW : ℝ) / (6 * (binCert1Denom : ℝ)) * 3 =
            (binCert1LastW : ℝ) / (2 * (binCert1Denom : ℝ)) := by field_simp [ne_of_gt hden_pos]; ring
        linarith
      nlinarith
    have hc1 : (binCert1LastW : ℝ) / (binCert1Denom : ℝ) * lam ≤ max 1 (binContractRho * lam) * 6 := by
      have : (binCert1LastW : ℝ) / (binCert1Denom : ℝ) ≤ binContractRho * 6 := by
        have := mul_le_mul_of_nonneg_right hr1 (by norm_num : (0 : ℝ) ≤ 6)
        have hrew : (binCert1LastW : ℝ) / (6 * (binCert1Denom : ℝ)) * 6 =
            (binCert1LastW : ℝ) / (binCert1Denom : ℝ) := by field_simp [ne_of_gt hden_pos]
        linarith
      nlinarith
    refine isCyclicCap_mono ?_ ha1 hc1
    refine isCyclicCap_of_symm (by positivity) (by positivity) (fun G _ _ ht F C P hinv => ?_)
    let ctx := mkScaledBinCtx (inner := true) ht F C P (fun _ => hinv) hlam hsys
    have hres := ctx.verifyBinCert_sound binHReps binUReps binRReps binH3Oid (by decide)
      binCert1Denom binCert1LastW 40 80 6 1 binCert1Rows binCert1_masksValid binCert1_verified
    have hineq := hres.2.2.2.2 rfl
    have hgoal : ctx.goalVal = (1 / lam) * (penMinSubgroup F - ∑ g : G, C.p g * F.val (P g)) := by
      unfold BinCtx.goalVal
      change penMinSubgroup (F.scale lam hlam) - ∑ g : G, C.p g * (F.val (P g) / lam) = _
      rw [penMinSubgroup_scale F lam hlam]
      have h1 : ∑ g : G, C.p g * (F.val (P g) / lam) = (1 / lam) * ∑ g : G, C.p g * F.val (P g) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun g _ => by ring)
      rw [h1]; ring
    rw [hgoal] at hineq
    have hdiv : (1 / lam) * (penMinSubgroup F - ∑ g : G, C.p g * F.val (P g)) ≤
        (binCert1LastW : ℝ) / (2 * (binCert1Denom : ℝ)) * ctx.xvarVal +
        (binCert1LastW : ℝ) / (binCert1Denom : ℝ) * ctx.svarVal := by
      have h80 : (0 : ℝ) < 80 * (binCert1Denom : ℝ) := by linarith
      have hle : (1 / lam) * (penMinSubgroup F - ∑ g : G, C.p g * F.val (P g)) ≤
          ((binCert1LastW : ℝ) * 40 * ctx.xvarVal + (binCert1LastW : ℝ) * 80 * ctx.svarVal) / (80 * (binCert1Denom : ℝ)) :=
        (le_div_iff₀ h80).mpr (by
          have hpush : ((40 : ℤ) : ℝ) = 40 ∧ ((80 : ℤ) : ℝ) = 80 := by norm_num
          rw [hpush.1, hpush.2] at hineq; linarith)
      have hrew : ((binCert1LastW : ℝ) * 40 * ctx.xvarVal + (binCert1LastW : ℝ) * 80 * ctx.svarVal) / (80 * (binCert1Denom : ℝ)) =
          (binCert1LastW : ℝ) / (2 * (binCert1Denom : ℝ)) * ctx.xvarVal +
          (binCert1LastW : ℝ) / (binCert1Denom : ℝ) * ctx.svarVal := by
        field_simp [ne_of_gt hden_pos]; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdiv (le_of_lt hlam_pos)
    have hcancel : lam * ((1 / lam) * (penMinSubgroup F - ∑ g : G, C.p g * F.val (P g))) =
        penMinSubgroup F - ∑ g : G, C.p g * F.val (P g) := by field_simp [ne_of_gt hlam_pos]
    change penMinSubgroup F - ∑ g : G, C.p g * F.val (P g) ≤
      (binCert1LastW : ℝ) / (2 * (binCert1Denom : ℝ)) * lam * ctx.xvarVal +
      (binCert1LastW : ℝ) / (binCert1Denom : ℝ) * lam * ctx.svarVal
    linarith
  · -- Cert 2 -> IsCyclicCap 2 (max 1 (rho * lam) * (23 / 5)) (max 1 (rho * lam) * (23 / 5))
    have hden_pos : (0 : ℝ) < (binCert2Denom : ℝ) := by norm_num [binCert2Denom]
    have hlast_nn : (0 : ℝ) ≤ (binCert2LastW : ℝ) := by norm_num [binCert2LastW]
    have ha2 : (binCert2LastW : ℝ) / (binCert2Denom : ℝ) * lam ≤ max 1 (binContractRho * lam) * (23 / 5) := by
      have : (binCert2LastW : ℝ) / (binCert2Denom : ℝ) ≤ binContractRho * (23 / 5) := by
        have := mul_le_mul_of_nonneg_right hr2 (by norm_num : (0 : ℝ) ≤ 23 / 5)
        have hrew : (binCert2LastW : ℝ) * 5 / (23 * (binCert2Denom : ℝ)) * (23 / 5) =
            (binCert2LastW : ℝ) / (binCert2Denom : ℝ) := by field_simp [ne_of_gt hden_pos]
        linarith
      nlinarith
    refine isCyclicCap_mono ?_ ha2 ha2
    refine isCyclicCap_of_symm (by positivity) (by positivity) (fun G _ _ ht F C P hinv => ?_)
    let ctx := mkScaledBinCtx (inner := true) ht F C P (fun _ => hinv) hlam hsys
    have hres := ctx.verifyBinCert_sound binHReps binUReps binRReps binH3Oid (by decide)
      binCert2Denom binCert2LastW 80 80 23 5 binCert2Rows binCert2_masksValid binCert2_verified
    have hineq := hres.2.2.2.2 rfl
    have hgoal : ctx.goalVal = (1 / lam) * (penMinSubgroup F - ∑ g : G, C.p g * F.val (P g)) := by
      unfold BinCtx.goalVal
      change penMinSubgroup (F.scale lam hlam) - ∑ g : G, C.p g * (F.val (P g) / lam) = _
      rw [penMinSubgroup_scale F lam hlam]
      have h1 : ∑ g : G, C.p g * (F.val (P g) / lam) = (1 / lam) * ∑ g : G, C.p g * F.val (P g) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun g _ => by ring)
      rw [h1]; ring
    rw [hgoal] at hineq
    have hdiv : (1 / lam) * (penMinSubgroup F - ∑ g : G, C.p g * F.val (P g)) ≤
        (binCert2LastW : ℝ) / (binCert2Denom : ℝ) * ctx.xvarVal +
        (binCert2LastW : ℝ) / (binCert2Denom : ℝ) * ctx.svarVal := by
      have h80 : (0 : ℝ) < 80 * (binCert2Denom : ℝ) := by linarith
      have hle : (1 / lam) * (penMinSubgroup F - ∑ g : G, C.p g * F.val (P g)) ≤
          ((binCert2LastW : ℝ) * 80 * ctx.xvarVal + (binCert2LastW : ℝ) * 80 * ctx.svarVal) / (80 * (binCert2Denom : ℝ)) :=
        (le_div_iff₀ h80).mpr (by
          have hpush : ((80 : ℤ) : ℝ) = 80 := by norm_num
          rw [hpush] at hineq; linarith)
      have hrew : ((binCert2LastW : ℝ) * 80 * ctx.xvarVal + (binCert2LastW : ℝ) * 80 * ctx.svarVal) / (80 * (binCert2Denom : ℝ)) =
          (binCert2LastW : ℝ) / (binCert2Denom : ℝ) * ctx.xvarVal +
          (binCert2LastW : ℝ) / (binCert2Denom : ℝ) * ctx.svarVal := by
        field_simp [ne_of_gt hden_pos]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdiv (le_of_lt hlam_pos)
    have hcancel : lam * ((1 / lam) * (penMinSubgroup F - ∑ g : G, C.p g * F.val (P g))) =
        penMinSubgroup F - ∑ g : G, C.p g * F.val (P g) := by field_simp [ne_of_gt hlam_pos]
    change penMinSubgroup F - ∑ g : G, C.p g * F.val (P g) ≤
      (binCert2LastW : ℝ) / (binCert2Denom : ℝ) * lam * ctx.xvarVal +
      (binCert2LastW : ℝ) / (binCert2Denom : ℝ) * lam * ctx.svarVal
    linarith
  · -- Cert 3 -> IsCyclicCap 2 (max 1 (rho * lam) * (99 / 16)) (max 1 (rho * lam) * (33 / 8))
    have hden_pos : (0 : ℝ) < (binCert3Denom : ℝ) := by norm_num [binCert3Denom]
    have hlast_nn : (0 : ℝ) ≤ (binCert3LastW : ℝ) := by norm_num [binCert3LastW]
    have ha3 : 3 * (binCert3LastW : ℝ) / (2 * (binCert3Denom : ℝ)) * lam ≤ max 1 (binContractRho * lam) * (99 / 16) := by
      have : 3 * (binCert3LastW : ℝ) / (2 * (binCert3Denom : ℝ)) ≤ binContractRho * (99 / 16) := by
        have := mul_le_mul_of_nonneg_right hr3 (by norm_num : (0 : ℝ) ≤ 99 / 16)
        have hrew : (binCert3LastW : ℝ) * 8 / (33 * (binCert3Denom : ℝ)) * (99 / 16) =
            3 * (binCert3LastW : ℝ) / (2 * (binCert3Denom : ℝ)) := by field_simp [ne_of_gt hden_pos]; ring
        linarith
      nlinarith
    have hc3 : (binCert3LastW : ℝ) / (binCert3Denom : ℝ) * lam ≤ max 1 (binContractRho * lam) * (33 / 8) := by
      have : (binCert3LastW : ℝ) / (binCert3Denom : ℝ) ≤ binContractRho * (33 / 8) := by
        have := mul_le_mul_of_nonneg_right hr3 (by norm_num : (0 : ℝ) ≤ 33 / 8)
        have hrew : (binCert3LastW : ℝ) * 8 / (33 * (binCert3Denom : ℝ)) * (33 / 8) =
            (binCert3LastW : ℝ) / (binCert3Denom : ℝ) := by field_simp [ne_of_gt hden_pos]
        linarith
      nlinarith
    refine isCyclicCap_mono ?_ ha3 hc3
    refine isCyclicCap_of_symm (by positivity) (by positivity) (fun G _ _ ht F C P hinv => ?_)
    let ctx := mkScaledBinCtx (inner := true) ht F C P (fun _ => hinv) hlam hsys
    have hres := ctx.verifyBinCert_sound binHReps binUReps binRReps binH3Oid (by decide)
      binCert3Denom binCert3LastW 120 80 33 8 binCert3Rows binCert3_masksValid binCert3_verified
    have hineq := hres.2.2.2.2 rfl
    have hgoal : ctx.goalVal = (1 / lam) * (penMinSubgroup F - ∑ g : G, C.p g * F.val (P g)) := by
      unfold BinCtx.goalVal
      change penMinSubgroup (F.scale lam hlam) - ∑ g : G, C.p g * (F.val (P g) / lam) = _
      rw [penMinSubgroup_scale F lam hlam]
      have h1 : ∑ g : G, C.p g * (F.val (P g) / lam) = (1 / lam) * ∑ g : G, C.p g * F.val (P g) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun g _ => by ring)
      rw [h1]; ring
    rw [hgoal] at hineq
    have hdiv : (1 / lam) * (penMinSubgroup F - ∑ g : G, C.p g * F.val (P g)) ≤
        3 * (binCert3LastW : ℝ) / (2 * (binCert3Denom : ℝ)) * ctx.xvarVal +
        (binCert3LastW : ℝ) / (binCert3Denom : ℝ) * ctx.svarVal := by
      have h80 : (0 : ℝ) < 80 * (binCert3Denom : ℝ) := by linarith
      have hle : (1 / lam) * (penMinSubgroup F - ∑ g : G, C.p g * F.val (P g)) ≤
          ((binCert3LastW : ℝ) * 120 * ctx.xvarVal + (binCert3LastW : ℝ) * 80 * ctx.svarVal) / (80 * (binCert3Denom : ℝ)) :=
        (le_div_iff₀ h80).mpr (by
          have hpush : ((120 : ℤ) : ℝ) = 120 ∧ ((80 : ℤ) : ℝ) = 80 := by norm_num
          rw [hpush.1, hpush.2] at hineq; linarith)
      have hrew : ((binCert3LastW : ℝ) * 120 * ctx.xvarVal + (binCert3LastW : ℝ) * 80 * ctx.svarVal) / (80 * (binCert3Denom : ℝ)) =
          3 * (binCert3LastW : ℝ) / (2 * (binCert3Denom : ℝ)) * ctx.xvarVal +
          (binCert3LastW : ℝ) / (binCert3Denom : ℝ) * ctx.svarVal := by
        field_simp [ne_of_gt hden_pos]; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdiv (le_of_lt hlam_pos)
    have hcancel : lam * ((1 / lam) * (penMinSubgroup F - ∑ g : G, C.p g * F.val (P g))) =
        penMinSubgroup F - ∑ g : G, C.p g * F.val (P g) := by field_simp [ne_of_gt hlam_pos]
    change penMinSubgroup F - ∑ g : G, C.p g * F.val (P g) ≤
      3 * (binCert3LastW : ℝ) / (2 * (binCert3Denom : ℝ)) * lam * ctx.xvarVal +
      (binCert3LastW : ℝ) / (binCert3Denom : ℝ) * lam * ctx.svarVal
    linarith

/-- Contracting from `lam = 3` reaches `IsBinSystemCap 1` in finitely many steps! -/
theorem isBinSystemCap_one : IsBinSystemCap 1 := by
  have hrho := binContractRho_pos_and_lt_one
  have hiter : ∀ k : ℕ, IsBinSystemCap (max 1 (binContractRho ^ k * 3)) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, one_mul]
      have hmax : max (1 : ℝ) 3 = 3 := max_eq_right (by norm_num)
      rw [hmax]; exact isBinSystemCap_three
    | succ k ih =>
      have hnext := isBinSystemCap_contract (le_max_left 1 _) ih
      have hle : binContractRho * max 1 (binContractRho ^ k * 3) ≤ max 1 (binContractRho ^ (k + 1) * 3) := by
        rcases le_total 1 (binContractRho ^ k * 3) with h1 | h1
        · rw [max_eq_right h1, show binContractRho * (binContractRho ^ k * 3) = binContractRho ^ (k + 1) * 3 by rw [pow_succ']; ring]
          exact le_max_right _ _
        · rw [max_eq_left h1, mul_one]
          exact le_trans (le_of_lt hrho.2) (le_max_left _ _)
      have hmax_eq : max 1 (binContractRho * max 1 (binContractRho ^ k * 3)) ≤ max 1 (binContractRho ^ (k + 1) * 3) :=
        max_le (le_max_left _ _) hle
      exact ⟨isDiffCap_mono hnext.1 (by linarith),
             isCyclicCap_mono hnext.2.1 (by linarith) (by linarith),
             isCyclicCap_mono hnext.2.2.1 (by linarith) (by linarith),
             isCyclicCap_mono hnext.2.2.2 (by linarith) (by linarith)⟩
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 3) hrho.2
  have h3 : binContractRho ^ k * 3 ≤ 1 := by linarith
  have hk_sys := hiter k
  rwa [max_eq_left h3] at hk_sys

/-- Binary diagonal difference cap `B(2) ≤ 11 / 2` (Theorem 1, binary case). -/
theorem binary_diffCap_11_2 : IsDiffCap 2 (11 / 2) := by
  simpa using isBinSystemCap_one.1

/-- Binary cyclic cap `(3, 6)` (Proposition 4.2, curve point 1). -/
theorem binary_cyclicCap_3_6 : IsCyclicCap 2 3 6 := by
  simpa using isBinSystemCap_one.2.1

/-- Binary cyclic cap `(23 / 5, 23 / 5)` (Proposition 4.2, curve point 2). -/
theorem binary_cyclicCap_23_5 : IsCyclicCap 2 (23 / 5) (23 / 5) := by
  simpa using isBinSystemCap_one.2.2.1

/-- Binary cyclic cap `(99 / 16, 33 / 8)` (Proposition 4.2, curve point 3). -/
theorem binary_cyclicCap_99_16 : IsCyclicCap 2 (99 / 16) (33 / 8) := by
  simpa using isBinSystemCap_one.2.2.2

/-- Binary pair cap `B_pair(2) ≤ 13 / 2` via `IsDiffCap.to_pairCap_two`. -/
theorem binary_pairCap_13_2 : IsPairCap 2 (13 / 2) := by
  have h := IsDiffCap.to_pairCap_two binary_diffCap_11_2
  norm_num at h
  exact h

/-- Binary one-law entropic PFR bound: `d[X; U_H] ≤ (15 / 4) d[X; X]` (Corollary 4.3). -/
theorem binary_one_law_15_4 {G : Type} [AddCommGroup G] [Fintype G] (ht : IsTorsion 2 G)
    (X : FinLaw G) :
    ∃ H : AddSubgroup G,
      ruzsaDiff X (FinLaw.uniformSubgroup H) ≤ (15 / 4 : ℝ) * ruzsaDiff X X := by
  obtain ⟨H, hH⟩ := one_law_of_diffCap binary_diffCap_11_2 ht X
  refine ⟨H, ?_⟩
  have hconst : (1 : ℝ) + (11 / 2 : ℝ) / 2 = 15 / 4 := by norm_num
  rwa [hconst] at hH

/-- Binary two-law entropic PFR bound: `d[X; U_H] + d[Y; U_H] ≤ (19 / 2) d[X; Y]` (Corollary 4.3). -/
theorem binary_two_law_19_2 {G : Type} [AddCommGroup G] [Fintype G] (ht : IsTorsion 2 G)
    (X Y : FinLaw G) :
    ∃ H : AddSubgroup G,
      ruzsaDiff X (FinLaw.uniformSubgroup H) + ruzsaDiff Y (FinLaw.uniformSubgroup H) ≤
        (19 / 2 : ℝ) * ruzsaDiff X Y := by
  obtain ⟨H, hH⟩ := two_law_of_pairCap binary_pairCap_13_2 ht X Y
  refine ⟨H, ?_⟩
  have hconst : (13 / 2 : ℝ) + 3 = 19 / 2 := by norm_num
  rwa [hconst] at hH

end BinaryContraction

end BinaryCyclicCert


end PFRShear
