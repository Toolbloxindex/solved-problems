module

public import Std

@[expose] public section

/-! An exact-summand sufficient condition for the infinite-deletion question.
The proof only uses the Lean standard library. -/
namespace ProgressionDeletion

def Unbounded (S : Nat → Prop) : Prop := ∀ K, ∃ n, K ≤ n ∧ S n

def ExactSum (A : Nat → Prop) (k n : Nat) : Prop :=
  ∃ xs : List Nat, xs.length = k ∧ xs.sum = n ∧ ∀ x ∈ xs, A x

def Basis (A : Nat → Prop) (k : Nat) : Prop :=
  ∃ N, ∀ n, N ≤ n → ExactSum A k n

private theorem unbounded_class_aux (S : Nat → Prop) (f : Nat → Nat) (k : Nat)
    (h : Unbounded (fun x => S x ∧ f x < k)) :
    ∃ r, r < k ∧ Unbounded (fun x => S x ∧ f x = r) := by
  classical
  induction k with
  | zero =>
    obtain ⟨x, _, _, hx⟩ := h 0
    omega
  | succ k ih =>
    by_cases hk : Unbounded (fun x => S x ∧ f x = k)
    · exact ⟨k, by omega, hk⟩
    · unfold Unbounded at hk
      have hbnd := Classical.not_forall.mp hk
      obtain ⟨bound, hb⟩ := hbnd
      have h' : Unbounded (fun x => S x ∧ f x < k) := by
        intro K
        obtain ⟨x, hx, hS, hf⟩ := h (max K bound)
        have hxK := Nat.le_trans (Nat.le_max_left K bound) hx
        have hxB := Nat.le_trans (Nat.le_max_right K bound) hx
        have hne : f x ≠ k := fun he => hb ⟨x, hxB, hS, he⟩
        exact ⟨x, hxK, hS, by omega⟩
      obtain ⟨r, hr, hru⟩ := ih h'
      exact ⟨r, by omega, hru⟩

private theorem cancel_residue {a b k M : Nat} (hM : 0 < M)
    (he : (a+k) % M = (b+k) % M) : a % M = b % M := by
  have h := Nat.add_mod_eq_add_mod_right (M - k % M) he
  have hzero : (k + (M - k % M)) % M = 0 := by
    rw [← Nat.mod_add_mod k M, Nat.add_sub_cancel' (Nat.le_of_lt (Nat.mod_lt k hM))]
    exact Nat.mod_self _
  simpa only [Nat.add_assoc, Nat.add_mod a (k + _) M, Nat.add_mod b (k + _) M,
    hzero, Nat.add_zero, Nat.mod_mod] using h

/-- Repair a representation by shifting every deleted occurrence up by d. -/
private theorem repair {A B : Nat → Prop} {d : Nat}
    (partner : ∀ x, B x → A (x+d) ∧ ¬B (x+d))
    (xs : List Nat) (ha : ∀ x ∈ xs, A x) :
    ∃ (t : Nat) (ys : List Nat), t ≤ xs.length ∧ ys.length = xs.length ∧
      ys.sum = xs.sum + t*d ∧ (∀ y ∈ ys, A y ∧ ¬B y) ∧
      (t = xs.length → ∀ x ∈ xs, B x) := by
  classical
  induction xs with
  | nil => exact ⟨0, [], by simp⟩
  | cons x xs ih =>
    obtain ⟨t, ys, ht, hlen, hs, hys, hall⟩ :=
      ih (fun y hy => ha y (List.mem_cons_of_mem x hy))
    by_cases hx : B x
    · refine ⟨t+1, (x+d)::ys, by simp; omega, by simpa using hlen, ?_, ?_, ?_⟩
      · simp [hs, Nat.add_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      · simpa using And.intro (partner x hx) hys
      · intro ht'
        simp only [List.length_cons, Nat.add_right_cancel_iff] at ht'
        simpa using And.intro hx (hall ht')
    · refine ⟨t, x::ys, by simp; omega, by simpa using hlen, ?_, ?_, ?_⟩
      · simp [hs, Nat.add_assoc]
      · simpa using And.intro (And.intro (ha x (by simp)) hx) hys
      · simp; omega

private theorem sum_class {M r : Nat} (xs : List Nat) (h : ∀ x ∈ xs, x % M = r) :
    xs.sum % M = (xs.length*r) % M := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    rw [Nat.add_comm (xs.length*r), Nat.add_mod x, hx, hs, Nat.add_mod_mod]

private theorem missing_forces_class {A B : Nat → Prop} {N h d M r a n : Nat}
    (covered : ∀ m, N ≤ m → ExactSum A h m)
    (partner : ∀ x, B x → A (x+d) ∧ ¬B (x+d))
    (residue : ∀ x, B x → x % M = r)
    (ladder : ∀ j, j < h → A (a+j*d) ∧ ¬B (a+j*d))
    (large : N + (a+(h-1)*d) ≤ n)
    (missing : ¬ ExactSum (fun y => A y ∧ ¬B y) (h+1) n) :
    n % M = ((a+(h-1)*d) + h*r) % M := by
  let top := a+(h-1)*d
  obtain ⟨xs, hlen, hs, ha⟩ := covered (n-top) (by dsimp [top]; omega)
  obtain ⟨t, ys, ht, hylen, hys, hmem, hall⟩ := repair partner xs ha
  by_cases hfull : t = xs.length
  · have hsum := sum_class (M := M) (r := r) xs
        (fun x hx => residue x (hall hfull x hx))
    rw [hlen] at hsum
    have hplus := Nat.add_mod_eq_add_mod_left top hsum
    have htarget : top + xs.sum = n := by dsimp [top] at *; omega
    rw [htarget] at hplus
    exact hplus
  · let j := h-1-t
    have hj : j < h := by dsimp [j]; omega
    have htj : j + t = h-1 := by dsimp [j]; omega
    have hprod := congrArg (fun z => z*d) htj
    simp only [Nat.add_mul] at hprod
    apply False.elim (missing ?_)
    refine ⟨(a+j*d)::ys, by simp; omega, ?_, ?_⟩
    · simp only [List.sum_cons, hys, hs]
      dsimp [top] at *
      omega
    · simpa using And.intro (ladder j hj) hmem

/-- For any positive order h, two distinct h-term progressions of the same
positive step, together with unboundedly many pairs of that step, suffice. -/
theorem deletion_of_two_progressions {A : Nat → Prop} {h d a b : Nat}
    (hpos : 0 < h) (hd : 0 < d) (hab : a ≠ b)
    (basis : Basis A h)
    (pairs : Unbounded (fun x => A x ∧ A (x+d)))
    (first : ∀ j, j < h → A (a+j*d))
    (second : ∀ j, j < h → A (b+j*d)) :
    ∃ B : Nat → Prop, (∀ x, B x → A x) ∧ Unbounded B ∧
      Basis (fun x => A x ∧ ¬B x) (h+1) := by
  classical
  let stepTotal := (h-1)*d
  let M := a+b+stepTotal+d+1
  have hM : 0 < M := by dsimp [M]; omega
  have hdM : d < M := by dsimp [M]; omega
  let S := fun x => A x ∧ A (x+d)
  have hmod : Unbounded (fun x => S x ∧ x % M < M) := by
    intro K
    obtain ⟨x,hx,hs⟩ := pairs K
    exact ⟨x,hx,hs,Nat.mod_lt x hM⟩
  obtain ⟨r, _, hr⟩ := unbounded_class_aux S (fun x => x % M) M hmod
  let B := fun x => S x ∧ x % M = r ∧ M ≤ x
  have hB : Unbounded B := by
    intro K
    obtain ⟨x, hx, hs, he⟩ := hr (max K M)
    exact ⟨x, Nat.le_trans (Nat.le_max_left K M) hx, hs, he,
      Nat.le_trans (Nat.le_max_right K M) hx⟩
  have liftB : ∀ x, B x → A (x+d) ∧ ¬B (x+d) := by
    intro x hx
    refine ⟨hx.1.2, fun hx' => ?_⟩
    have he : (d+x)%M = (0+x)%M := by
      simpa [Nat.add_comm] using hx'.2.1.trans hx.2.1.symm
    have he' := cancel_residue hM he
    rw [Nat.mod_eq_of_lt hdM, Nat.zero_mod] at he'
    omega
  obtain ⟨N,hN⟩ := basis
  refine ⟨B, fun _ hx => hx.1.1, hB, N+M, ?_⟩
  intro n hn
  apply Classical.byContradiction
  intro miss
  have run (u : Nat) (hu : u = a ∨ u = b) (prog : ∀ j, j < h → A (u+j*d)) :
      n % M = ((u+stepTotal)+h*r) % M := by
    have huM : u+stepTotal < M := by rcases hu with rfl | rfl <;> dsimp [M] <;> omega
    apply missing_forces_class hN liftB (fun _ hx => hx.2.1) _ _ miss
    · intro j hj
      refine ⟨prog j hj, fun hjB => ?_⟩
      have hmul := Nat.mul_le_mul_right d (show j ≤ h-1 by omega)
      have hg : M ≤ u+j*d := hjB.2.2
      dsimp [stepTotal] at huM
      omega
    · change N+(u+stepTotal) ≤ n
      omega
  have eq := (run a (Or.inl rfl) first).symm.trans (run b (Or.inr rfl) second)
  have eq' := cancel_residue hM (cancel_residue hM eq)
  have haM : a < M := by dsimp [M]; omega
  have hbM : b < M := by dsimp [M]; omega
  rw [Nat.mod_eq_of_lt haM, Nat.mod_eq_of_lt hbM] at eq'
  exact hab eq'

#print axioms deletion_of_two_progressions

/-- Replace the deleted terms with surviving neighbors. The total increases
by either zero or one step, regardless of the number of deleted occurrences. -/
private theorem repair_balanced {A B : Nat → Prop} {d : Nat}
    (neighbors : ∀ x, B x → d ≤ x ∧
      (A (x-d) ∧ ¬B (x-d)) ∧ (A (x+d) ∧ ¬B (x+d)))
    (xs : List Nat) (ha : ∀ x ∈ xs, A x) :
    ∃ ys : List Nat, ys.length = xs.length ∧
      (ys.sum = xs.sum ∨ ys.sum = xs.sum + d) ∧ ∀ y ∈ ys, A y ∧ ¬B y := by
  classical
  induction xs with
  | nil => exact ⟨[], by simp⟩
  | cons x xs ih =>
    obtain ⟨ys, hlen, hs, hys⟩ := ih (fun y hy => ha y (List.mem_cons_of_mem x hy))
    by_cases hx : B x
    · obtain ⟨hdx, hlo, hhi⟩ := neighbors x hx
      rcases hs with hs | hs
      · refine ⟨(x+d)::ys, by simp [hlen], Or.inr ?_, ?_⟩
        · simp only [List.sum_cons, hs]
          omega
        · simpa using And.intro hhi hys
      · refine ⟨(x-d)::ys, by simp [hlen], Or.inl ?_, ?_⟩
        · simp only [List.sum_cons, hs]
          omega
        · simpa using And.intro hlo hys
    · refine ⟨x::ys, by simp [hlen], ?_, ?_⟩
      · rcases hs with hs | hs
        · exact Or.inl (by simp [hs])
        · exact Or.inr (by simp [hs, Nat.add_assoc])
      · simpa using And.intro (And.intro (ha x List.mem_cons_self) hx) hys

/-- The two surviving anchor terms absorb the residual shift. -/
theorem basis_after_balanced_deletion {A B : Nat → Prop} {h a d : Nat}
    (basis : Basis A h)
    (anchor : (A a ∧ ¬B a) ∧ (A (a+d) ∧ ¬B (a+d)))
    (neighbors : ∀ x, B x → d ≤ x ∧
      (A (x-d) ∧ ¬B (x-d)) ∧ (A (x+d) ∧ ¬B (x+d))) :
    Basis (fun y => A y ∧ ¬B y) (h+1) := by
  obtain ⟨N, hN⟩ := basis
  refine ⟨N+(a+d), ?_⟩
  intro n hn
  obtain ⟨xs, hlen, hsum, hmem⟩ := hN (n-(a+d)) (by omega)
  obtain ⟨ys, hylen, hys, hymem⟩ := repair_balanced neighbors xs hmem
  rcases hys with hys | hys
  · refine ⟨(a+d)::ys, by simp [hylen, hlen], ?_, ?_⟩
    · simp only [List.sum_cons, hys]
      omega
    · simpa using And.intro anchor.2 hymem
  · refine ⟨a::ys, by simp [hylen, hlen], ?_, ?_⟩
    · simp only [List.sum_cons, hys]
      omega
    · simpa using And.intro anchor.1 hymem

/-- An exact asymptotic basis with arbitrarily large centers of three-term
progressions of one fixed positive step admits an infinite deletion at order h+1. -/
theorem deletion_of_centers {A : Nat → Prop} {h d : Nat}
    (hd : 0 < d) (basis : Basis A h)
    (centers : Unbounded (fun x => d ≤ x ∧ A (x-d) ∧ A x ∧ A (x+d))) :
    ∃ B : Nat → Prop, (∀ x, B x → A x) ∧ Unbounded B ∧
      Basis (fun y => A y ∧ ¬B y) (h+1) := by
  let S := fun x => d ≤ x ∧ A (x-d) ∧ A x ∧ A (x+d)
  obtain ⟨a, _, ha⟩ := centers 0
  let cutoff := a + d + 1
  let color := fun x => (x / d) % 2
  have hu : Unbounded (fun x => S x ∧ color x < 2) := by
    intro bound
    obtain ⟨x, hx, hs⟩ := centers bound
    exact ⟨x, hx, hs, Nat.mod_lt _ (by decide)⟩
  obtain ⟨r, _, hr⟩ := unbounded_class_aux S color 2 hu
  let B := fun x => S x ∧ color x = r ∧ cutoff ≤ x
  have hB : Unbounded B := by
    intro bound
    obtain ⟨x, hx, hs, he⟩ := hr (max bound cutoff)
    exact ⟨x, Nat.le_trans (Nat.le_max_left _ _) hx, hs, he,
      Nat.le_trans (Nat.le_max_right _ _) hx⟩
  have separated (x : Nat) (hx : B x) (hy : B (x+d)) : False := by
    have hdiv : (x+d) / d = x / d + 1 := by
      simpa using Nat.add_mul_div_left x 1 hd
    have hx' : (x / d) % 2 = r := hx.2.1
    have hy' : ((x+d) / d) % 2 = r := hy.2.1
    rw [hdiv] at hy'
    omega
  refine ⟨B, fun x hx => hx.1.2.2.1, hB,
    basis_after_balanced_deletion (a := a) (d := d) basis ?_ ?_⟩
  · have hbelow : a < cutoff ∧ a+d < cutoff := by dsimp [cutoff]; omega
    exact ⟨⟨ha.2.2.1, fun hx => Nat.not_le_of_lt hbelow.1 hx.2.2⟩,
      ⟨ha.2.2.2, fun hx => Nat.not_le_of_lt hbelow.2 hx.2.2⟩⟩
  · intro x hx
    have hbelow := hx.1.1
    refine ⟨hbelow, ⟨hx.1.2.1, ?_⟩, ⟨hx.1.2.2.2, separated x hx⟩⟩
    intro hy
    have he : x-d+d = x := Nat.sub_add_cancel hbelow
    exact separated (x-d) hy (he.symm ▸ hx)

#print axioms basis_after_balanced_deletion
#print axioms deletion_of_centers

end ProgressionDeletion
