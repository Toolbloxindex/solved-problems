import OMAStatements.S_mo_396351

open OMA.S_mo_396351 FirstOrder
open scoped BigOperators

namespace ParityLadder

abbrev Bit := ZMod 2

def color (b : Bit) : Fin 3 := if b = 0 then 2 else 1

def bit (a : Fin 3) : Bit := if a = 1 then 1 else 0

def test (b : Bit) (a : Fin 3 → Fin 3) : Fin 3 :=
  if (∀ i, a i ≠ 0) ∧ (∑ i, bit (a i)) = b then 2 else 0

def evenOp : Operation := ⟨3, test 0⟩
def oddOp : Operation := ⟨3, test 1⟩
def symbols : Set Operation := {evenOp, oddOp}

abbrev T := Formula symbols

def evenSym : (signature symbols).Functions 3 := ⟨test 0, by
  exact Or.inl rfl⟩

def oddSym : (signature symbols).Functions 3 := ⟨test 1, by
  exact Or.inr rfl⟩

def tag (b : Bool) : Bit := if b then 1 else 0

def sym (b : Bool) : (signature symbols).Functions 3 :=
  if b then oddSym else evenSym

lemma fun_cases {n : ℕ} (f : (signature symbols).Functions n) :
    ∃ h : n = 3, ∃ b : Bool, h ▸ f = sym b := by
  have hf := f.property
  change (⟨n, f.val⟩ : Operation) = evenOp ∨ (⟨n, f.val⟩ : Operation) = oddOp at hf
  rcases hf with he | ho
  · have hn := congrArg Sigma.fst he
    change n = 3 at hn
    subst n
    exact ⟨rfl, false, Subtype.ext (eq_of_heq (Sigma.mk.inj he).2)⟩
  · have hn := congrArg Sigma.fst ho
    change n = 3 at hn
    subst n
    exact ⟨rfl, true, Subtype.ext (eq_of_heq (Sigma.mk.inj ho).2)⟩

lemma test_ne_one (b : Bit) (a : Fin 3 → Fin 3) : test b a ≠ 1 := by
  unfold test
  split <;> decide

lemma color_ne_zero (b : Bit) : color b ≠ 0 := by
  fin_cases b <;> decide

lemma bit_color (b : Bit) : bit (color b) = b := by
  fin_cases b
  · exact (by decide : bit (color 0) = 0)
  · exact (by decide : bit (color 1) = 1)

lemma color_inj : Function.Injective color := fun _ _ h => by
  simpa only [bit_color] using congrArg bit h

lemma bit_two : bit 2 = 0 := by decide

lemma test_sym (b : Bool) : (sym b).val = test (tag b) := by
  cases b <;> rfl

def app (b : Bool) (ts : Fin 3 → T) : T := .func (sym b) ts

def evalA (v : ℕ → Fin 3) (t : T) : Fin 3 :=
  @Language.Term.realize _ _ (truthAlgebra symbols) _ v t

@[simp] lemma evalA_var (v : ℕ → Fin 3) (x : ℕ) : evalA v (.var x) = v x := rfl

@[simp] lemma evalA_app (v : ℕ → Fin 3) (b : Bool) (ts : Fin 3 → T) :
    evalA v (app b ts) = test (tag b) (fun i => evalA v (ts i)) := by
  change (sym b).val _ = _
  rw [test_sym]
  rfl

def explosion (b : Bool) : Rule symbols :=
  ( {app b (fun i => .var i.val)}, .var 3 )

lemma finiteRules : HasFiniteRuleBasis symbols := by
  classical
  refine ⟨{explosion false, explosion true}, ?_⟩
  intro Γ p
  constructor
  · intro hp
    by_cases h : p ∈ Γ
    · exact .hyp h
    · by_cases hc : ∃ b ts, app b ts ∈ Γ
      · obtain ⟨b, ts, ht⟩ := hc
        let σ : ℕ → T := fun i => if hi : i < 3 then ts ⟨i, hi⟩ else p
        have hσ : (app b (fun i => .var i.val)).subst σ = app b ts := by
          change app b (fun i => σ i.val) = app b ts
          congr 1
          funext i
          simp [σ, i.isLt]
        have hr : explosion b ∈ ({explosion false, explosion true} : Finset _) := by
          cases b <;> simp
        have hd := Derives.applyRule hr σ (by
          intro q hq
          have he : q = app b (fun i => .var i.val) := Finset.mem_singleton.mp hq
          subst q
          rw [hσ]
          exact Derives.hyp ht)
        simpa [explosion, σ, Language.Term.subst] using hd
      · have hall : ∀ t ∈ Γ, ∃ x, t = Language.Term.var x := by
          intro t ht
          cases t with
          | var x => exact ⟨x, rfl⟩
          | func f ts =>
            obtain ⟨hn, b, hb⟩ := fun_cases f
            subst hn
            change f = sym b at hb
            subst f
            exact False.elim (hc ⟨b, ts, ht⟩)
        exfalso
        cases p with
        | var x =>
          let v : ℕ → Fin 3 := fun i => if i = x then 0 else 1
          have hh := hp v (fun t ht => by
            obtain ⟨i, rfl⟩ := hall t ht
            change v i = 1
            have hi : i ≠ x := fun e => h (e ▸ ht)
            simp [v, hi])
          exact (by decide : (0 : Fin 3) ≠ 1) (by simpa [v] using hh)
        | func f ts =>
          obtain ⟨hn, b, hb⟩ := fun_cases f
          subst hn
          change f = sym b at hb
          subst f
          change MatrixConsequence Γ (app b ts) at hp
          have hh := hp (fun _ => 1) (fun t ht => by
            obtain ⟨i, rfl⟩ := hall t ht
            rfl)
          change evalA (fun _ => 1) (app b ts) = 1 at hh
          rw [evalA_app] at hh
          exact test_ne_one _ _ hh
  · intro hd
    induction hd with
    | hyp h =>
      intro v hv
      exact hv _ h
    | @applyRule r hr σ _ ih =>
      intro v hv
      have hh := Finset.mem_insert.mp hr
      have hb : ∃ b, r = explosion b := by
        rcases hh with hh | hh
        · exact ⟨false, hh⟩
        · exact ⟨true, Finset.mem_singleton.mp hh⟩
      obtain ⟨b, rfl⟩ := hb
      have hbad := ih _ (Finset.mem_singleton_self _) v hv
      change evalA v (app b (fun i : Fin 3 => σ i.val)) = 1 at hbad
      rw [evalA_app] at hbad
      exact False.elim (test_ne_one _ _ hbad)

-- The ladder has two cyclic rows, with a vertical edge at each column.
abbrev Col (n : ℕ) := ZMod (n + 3)
abbrev Vertex (n : ℕ) := Col n × Bool
abbrev Edge (n : ℕ) := Col n × Option Bool

def star {n : ℕ} (v : Vertex n) : Finset (Edge n) :=
  {(v.1, some v.2), (v.1 - 1, some v.2), (v.1, none)}

def charge {n : ℕ} (v : Vertex n) : Bool := decide (v = (0, false))

def incident {n : ℕ} (D : Finset (Vertex n)) (e : Edge n) : Prop :=
  ∃ v ∈ D, e ∈ star v ∧ ∀ w ∈ D, e ∈ star w → w = v

lemma hstar {n : ℕ} (i : Col n) (s : Bool) (v : Vertex n) :
    (i, some s) ∈ star v ↔ v = (i,s) ∨ v = (i+1,s) := by
  rcases v with ⟨j,t⟩
  simp [star, Prod.mk.injEq, sub_eq_iff_eq_add, eq_comm (a := i), and_comm, eq_comm (a := s)]

lemma vstar {n : ℕ} (i : Col n) (v : Vertex n) :
    (i, none) ∈ star v ↔ v = (i,false) ∨ v = (i,true) := by
  rcases v with ⟨j,t⟩
  cases t <;> simp [star, Prod.mk.injEq, eq_comm]

lemma colOne {n : ℕ} : (1 : Col n) ≠ 0 := by
  intro h
  exact (by decide : (1 : ℕ) ≠ 0) (congrArg ZMod.val h)

lemma star_size {n : ℕ} (v : Vertex n) : (star v).card = 3 := by
  have h : v.1 ≠ v.1 - 1 := by
    intro he
    have hh := (eq_sub_iff_add_eq.mp he)
    exact colOne (add_eq_left.mp hh)
  simp [star, Finset.card_insert_of_notMem, h]

lemma starSum {n : ℕ} (a : Edge n → Bit) (v : Vertex n) :
    ∑ e ∈ star v, a e =
      a (v.1, some v.2) + a (v.1 - 1, some v.2) + a (v.1, none) := by
  have h : v.1 ≠ v.1 - 1 := by
    intro he
    exact colOne (add_eq_left.mp (eq_sub_iff_add_eq.mp he))
  simp [star, Finset.sum_insert, h, add_assoc]

lemma cycle_transition {n : ℕ} {R : Col n → Prop} (x y : Col n)
    (hx : R x) (hy : ¬ R y) :
    (∃ i, R i ∧ ¬ R (i+1)) ∧ (∃ i, R i ∧ ¬ R (i-1)) := by
  classical
  constructor
  · by_contra h
    have hs (i : Col n) (hi : R i) : R (i + 1) := by
      by_contra hi'
      exact h ⟨i, hi, hi'⟩
    have hn (k : ℕ) : R (x + k) := by
      induction k with
      | zero => simpa
      | succ k ih => simpa [Nat.cast_succ, add_assoc] using hs _ ih
    have hf := hn (y - x).val
    rw [ZMod.natCast_zmod_val] at hf
    exact hy (by convert hf using 1 <;> abel)
  · by_contra h
    have hs (i : Col n) (hi : R i) : R (i - 1) := by
      by_contra hi'
      exact h ⟨i, hi, hi'⟩
    have hn (k : ℕ) : R (x - k) := by
      induction k with
      | zero => simpa
      | succ k ih =>
        simpa [Nat.cast_succ, sub_add_eq_sub_sub] using hs _ ih
    have hf := hn (x - y).val
    rw [ZMod.natCast_zmod_val] at hf
    exact hy (by convert hf using 1 <;> abel)

lemma horizontal {n : ℕ} (D : Finset (Vertex n)) (s : Bool) (x y : Col n)
    (hx : (x,s) ∈ D) (hy : (y,s) ∉ D) :
    ∃ i j : Col n, i ≠ j ∧ incident D (i, some s) ∧ incident D (j, some s) := by
  have h := cycle_transition (R := fun i => (i,s) ∈ D) x y hx hy
  obtain ⟨⟨i, hi, hi'⟩, j, hj, hj'⟩ := h
  refine ⟨i, j-1, ?_, ?_, ?_⟩
  · intro he
    exact hj' (he ▸ hi)
  · refine ⟨(i,s), hi, (hstar _ _ _).mpr (Or.inl rfl), ?_⟩
    intro w hw he
    rcases (hstar _ _ _).mp he with he | he
    · exact he
    · exact False.elim (hi' (he ▸ hw))
  · have hh : j - 1 + 1 = j := sub_add_cancel _ _
    refine ⟨(j,s), hj, (hstar _ _ _).mpr (Or.inr (by rw [hh])), ?_⟩
    intro w hw he
    rcases (hstar _ _ _).mp he with he | he
    · exact False.elim (hj' (he ▸ hw))
    · simpa only [hh] using he

lemma vertical {n : ℕ} (D : Finset (Vertex n)) (s : Bool) (i : Col n)
    (hi : (i,s) ∈ D) (hj : (i,!s) ∉ D) : incident D (i, none) := by
  refine ⟨(i,s), hi, by simp [star], ?_⟩
  intro w hw he
  rcases (vstar _ _).mp he with he | he
  · cases s
    · exact he
    · exact False.elim (hj (he ▸ hw))
  · cases s
    · exact False.elim (hj (he ▸ hw))
    · exact he

lemma four_outside {α : Type} [DecidableEq α] (P : Finset α) (hP : P.card ≤ 3)
    {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    a ∉ P ∨ b ∉ P ∨ c ∉ P ∨ d ∉ P := by
  classical
  by_contra hh
  push Not at hh
  have hs : ({a,b,c,d} : Finset α) ⊆ P := by simpa [Finset.insert_subset_iff] using hh
  have hc := Finset.card_le_card hs
  have h₁ : a ∉ ({b,c,d} : Finset α) := by simp [hab, hac, had]
  have h₂ : b ∉ ({c,d} : Finset α) := by simp [hbc, hbd]
  have h₃ : c ∉ ({d} : Finset α) := by simp [hcd]
  rw [Finset.card_insert_of_notMem h₁, Finset.card_insert_of_notMem h₂,
    Finset.card_insert_of_notMem h₃, Finset.card_singleton] at hc
  omega

lemma row_boundary {n : ℕ} (D : Finset (Vertex n)) (P : Finset (Edge n))
    (hP : P.card ≤ 3) (y : Col n) (hy : ∀ s, (y,s) ∉ D) (s : Bool)
    (x : Col n) (hx : (x,s) ∈ D) :
    (∃ v, D = {v}) ∨ ∃ e ∉ P, incident D e := by
  obtain ⟨a,b,hab,ha,hb⟩ := horizontal D s x y hx (hy s)
  by_cases hh : ∃ z, (z,!s) ∈ D
  · obtain ⟨z,hz⟩ := hh
    obtain ⟨c,d,hcd,hc,hd⟩ := horizontal D (!s) z y hz (hy _)
    have hne (i j : Col n) : (i,some s) ≠ (j,some (!s)) := by cases s <;> simp
    have ho := four_outside P hP
      (show (a,some s) ≠ (b,some s) by simpa using hab)
      (hne a c) (hne a d) (hne b c) (hne b d)
      (show (c,some (!s)) ≠ (d,some (!s)) by simpa using hcd)
    right
    rcases ho with h | h | h | h
    · exact ⟨_,h,ha⟩
    · exact ⟨_,h,hb⟩
    · exact ⟨_,h,hc⟩
    · exact ⟨_,h,hd⟩
  · have hh' (z : Col n) : (z,!s) ∉ D := fun h => hh ⟨z,h⟩
    by_cases hz : ∃ z, z ≠ x ∧ (z,s) ∈ D
    · obtain ⟨z,hzx,hz⟩ := hz
      have hc := vertical D s x hx (hh' x)
      have hd := vertical D s z hz (hh' z)
      have hne (i j : Col n) : (i,some s) ≠ (j,none) := by simp
      have ho := four_outside P hP
        (show (a,some s) ≠ (b,some s) by simpa using hab)
        (hne a x) (hne a z) (hne b x) (hne b z)
        (show (x,(none : Option Bool)) ≠ (z,none) by simpa using hzx.symm)
      right
      rcases ho with h | h | h | h
      · exact ⟨_,h,ha⟩
      · exact ⟨_,h,hb⟩
      · exact ⟨_,h,hc⟩
      · exact ⟨_,h,hd⟩
    · left
      refine ⟨(x,s), Finset.ext fun ⟨z,t⟩ => ?_⟩
      simp only [Finset.mem_singleton]
      constructor
      · intro h
        have ht : t = s := by
          by_contra hne
          have he : t = !s := by cases s <;> cases t <;> simp_all
          exact hh' z (he ▸ h)
        subst t
        have he : z = x := by_contra fun hn => hz ⟨z,hn,h⟩
        subst z
        rfl
      · rintro ⟨⟩
        exact hx

lemma boundary {n : ℕ} (D : Finset (Vertex n)) (P : Finset (Edge n)) (hP : P.card ≤ 3)
    (y : Col n) (hy : ∀ s, (y,s) ∉ D) (hD : D.Nonempty) :
    (∃ v, D = {v}) ∨ ∃ e ∉ P, incident D e := by
  obtain ⟨⟨x,s⟩, hx⟩ := hD
  exact row_boundary D P hP y hy s x hx

def eqAt {n : ℕ} (a : Edge n → Bit) (v : Vertex n) : Prop :=
  (∑ e ∈ star v, a e) = tag (charge v)

-- Remove a vertex with a free boundary edge, then use that edge to satisfy its equation.
lemma solve {n : ℕ} (C : Finset (Vertex n)) (y : Col n) (hy : ∀ s, (y,s) ∉ C)
    (P : Finset (Edge n)) (hP : P.card ≤ 3) (a : Edge n → Bit)
    (hC : ∀ v ∈ C, star v ⊆ P → eqAt a v) :
    ∃ a', (∀ e ∈ P, a' e = a e) ∧ ∀ v ∈ C, eqAt a' v := by
  classical
  induction C using Finset.strongInductionOn
  rename_i C ih
  by_cases hne : C.Nonempty
  · have h := boundary C P hP y hy hne
    have key (e : Edge n) (he : e ∉ P) (v : Vertex n) (hv : v ∈ C)
        (hve : e ∈ star v) (hu : ∀ w ∈ C, e ∈ star w → w = v) :
        ∃ a', (∀ e ∈ P, a' e = a e) ∧ ∀ v ∈ C, eqAt a' v := by
      have hsub : C.erase v ⊂ C := Finset.erase_ssubset hv
      obtain ⟨a', hp, ha⟩ := ih _ hsub
        (fun s hs => hy s (Finset.mem_of_mem_erase hs))
        (fun w hw => hC w (Finset.mem_of_mem_erase hw))
      let a'' := Function.update a' e (tag (charge v) - ∑ f ∈ (star v).erase e, a' f)
      refine ⟨a'', ?_, ?_⟩
      · intro f hf
        change Function.update a' e _ f = _
        rw [Function.update_of_ne (show f ≠ e from fun h => he (h ▸ hf))]
        exact hp _ hf
      · intro w hw
        by_cases h : w = v
        · subst w
          unfold eqAt
          rw [← Finset.sum_erase_add _ _ hve]
          have hsum : ∑ f ∈ (star v).erase e, a'' f = ∑ f ∈ (star v).erase e, a' f := by
            apply Finset.sum_congr rfl
            intro f hf
            exact Function.update_of_ne (Finset.ne_of_mem_erase hf) _ _
          rw [hsum]
          change _ + Function.update a' e _ e = _
          rw [Function.update_self]
          abel
        · have hex : e ∉ star w := fun hh => h (hu w hw hh)
          have ho := ha w (Finset.mem_erase.mpr ⟨h,hw⟩)
          unfold eqAt at *
          rw [← ho]
          apply Finset.sum_congr rfl
          intro f hf
          have hfe : f ≠ e := fun heq => hex (heq ▸ hf)
          exact Function.update_of_ne hfe _ _
    rcases h with ⟨v,hv⟩ | ⟨e,he,v,hv,hve,hu⟩
    · by_cases hs : star v ⊆ P
      · refine ⟨a, fun _ _ => rfl, ?_⟩
        intro w hw
        have hw' : w = v := by simpa [hv] using hw
        rw [hw']
        exact hC v (by simp [hv]) hs
      · obtain ⟨e,he,he'⟩ := Finset.not_subset.mp hs
        exact key e he' v (by simp [hv]) he (by simp [hv])
    · exact key e he v hv hve hu
  · have h : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    exact ⟨a, fun _ _ => rfl, by simp [h]⟩

inductive Sample (n : ℕ) where
  | zero
  | two
  | label (e : Edge n)
  deriving DecidableEq

def into {n : ℕ} (a : Edge n → Bit) : Sample n → Fin 3
  | .zero => 0
  | .two => 2
  | .label e => color (a e)

def col {n : ℕ} : Sample n → Col n
  | .label e => e.1
  | _ => 0

def labels {n : ℕ} : Sample n → Finset (Edge n)
  | .label e => {e}
  | _ => ∅

def pins {n : ℕ} (xs : Fin 3 → Sample n) : Finset (Edge n) :=
  labels (xs 0) ∪ labels (xs 1) ∪ labels (xs 2)

lemma mem_labels {n : ℕ} (x : Sample n) (e : Edge n) :
    e ∈ labels x ↔ x = .label e := by
  cases x <;> simp [labels, eq_comm]

lemma mem_pins {n : ℕ} (xs : Fin 3 → Sample n) (e : Edge n) :
    e ∈ pins xs ↔ ∃ i, xs i = .label e := by
  simp only [pins, Finset.mem_union, mem_labels, Fin.exists_fin_succ, Fin.exists_fin_zero]
  tauto

lemma pins_size {n : ℕ} (xs : Fin 3 → Sample n) : (pins xs).card ≤ 3 := by
  have h (x : Sample n) : (labels x).card ≤ 1 := by cases x <;> simp [labels]
  have h₁ := Finset.card_union_le (labels (xs 0)) (labels (xs 1))
  have h₂ := Finset.card_union_le (labels (xs 0) ∪ labels (xs 1)) (labels (xs 2))
  have h₀ := h (xs 0)
  have h₃ := h (xs 1)
  have h₄ := h (xs 2)
  unfold pins
  omega

-- The input labels carry only the vertex equations whose entire stars are present.
noncomputable def testB {n : ℕ} (b : Bool) (xs : Fin 3 → Sample n) : Sample n :=
  open Classical in
  if (∀ i, xs i ≠ .zero) ∧
      (∀ a : Edge n → Bit, (∀ v, star v ⊆ pins xs → eqAt a v) →
        test (tag b) (into a ∘ xs) = 2) then .two else .zero

lemma even_ne_odd : evenSym ≠ oddSym := by
  intro h
  have hh := congrArg (fun (f : (signature symbols).Functions 3) => f.val (fun _ => 2)) h
  exact (by decide : test 0 (fun _ => 2) ≠ test 1 (fun _ => 2)) hh

noncomputable def mockFun {n k : ℕ} (f : (signature symbols).Functions k)
    (xs : Fin k → Sample n) : Sample n :=
  open Classical in
  if h : k = 3 then testB (decide ((h ▸ f) ≠ evenSym)) (h ▸ xs) else .zero

noncomputable abbrev mock (n : ℕ) : (signature symbols).Structure (Sample n) where
  funMap f xs := mockFun f xs
  RelMap r _ := Empty.elim r

noncomputable def evalB {n : ℕ} (v : ℕ → Sample n) (t : T) : Sample n :=
  @Language.Term.realize _ _ (mock n) _ v t

@[simp] lemma evalB_var {n : ℕ} (v : ℕ → Sample n) (x : ℕ) :
    evalB v (.var x) = v x := rfl

@[simp] lemma evalB_app {n : ℕ} (v : ℕ → Sample n) (b : Bool) (ts : Fin 3 → T) :
    evalB v (app b ts) = testB b (fun i => evalB v (ts i)) := by
  classical
  change mockFun (sym b) (fun i => evalB v (ts i)) = _
  cases b <;> simp [sym, mockFun, even_ne_odd.symm]

lemma testB_cases {n : ℕ} (b : Bool) (xs : Fin 3 → Sample n) :
    testB b xs = .zero ∨ testB b xs = .two := by
  unfold testB
  split <;> simp

lemma term_cases (t : T) : (∃ i : ℕ, t = .var i) ∨ ∃ b ts, t = app b ts := by
  cases t with
  | var i => exact Or.inl ⟨i,rfl⟩
  | func f ts =>
    obtain ⟨hn,b,hb⟩ := fun_cases f
    subst hn
    change f = sym b at hb
    subst f
    exact Or.inr ⟨b,ts,rfl⟩

def Layout {n : ℕ} (P : Finset (Edge n)) (v : ℕ → Sample n) (t : T) : Prop :=
  ∀ x ∈ t.varFinset, ∀ e, v x = .label e → e ∈ P

lemma app_layout {n : ℕ} {P : Finset (Edge n)} {v : ℕ → Sample n} {b : Bool}
    {ts : Fin 3 → T} (h : Layout P v (app b ts)) (i : Fin 3) :
    Layout P v (ts i) := by
  intro x hx e he
  apply h x _ e he
  change x ∈ (Language.func (sym b) ts).varFinset
  simp only [Language.Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨i,hx⟩

lemma all_pins {n : ℕ} {P : Finset (Edge n)} {v : ℕ → Sample n} {b : Bool}
    {ts : Fin 3 → T} (h : Layout P v (app b ts)) :
    pins (fun i => evalB v (ts i)) ⊆ P := by
  intro e he
  obtain ⟨i,hi⟩ := (mem_pins _ _).mp he
  rcases term_cases (ts i) with ⟨x,hx⟩ | ⟨c,us,hu⟩
  · have hl := app_layout h i
    rw [hx] at hi hl
    exact hl x (by simp [Language.Term.varFinset]) e hi
  · rw [hu, evalB_app] at hi
    rcases testB_cases c (fun j => evalB v (us j)) with hh | hh <;> rw [hh] at hi <;> cases hi

def active {n : ℕ} (P : Finset (Edge n)) : Finset (Vertex n) :=
  open Classical in Finset.univ.filter (fun v => star v ⊆ P)

lemma active_mem {n : ℕ} (P : Finset (Edge n)) (v : Vertex n) :
    v ∈ active P ↔ star v ⊆ P := by simp [active]

lemma transfer {n : ℕ} (P : Finset (Edge n)) (v : ℕ → Sample n) (a : Edge n → Bit)
    (ha : ∀ w ∈ active P, eqAt a w) (t : T) (ht : Layout P v t) :
    evalB v t = .two → evalA (into a ∘ v) t = 2 := by
  classical
  induction t with
  | var x =>
    intro h
    change into a (v x) = 2
    rw [evalB_var] at h
    rw [h]
    rfl
  | func f ts ih =>
    obtain ⟨hn,b,hb⟩ := fun_cases f
    subst hn
    change f = sym b at hb
    subst f
    change Layout P v (app b ts) at ht
    let xs := fun i => evalB v (ts i)
    intro h
    change evalB v (app b ts) = .two at h
    rw [evalB_app] at h
    change testB b xs = .two at h
    have hh : (∀ i, xs i ≠ .zero) ∧
        ∀ a' : Edge n → Bit, (∀ w, star w ⊆ pins xs → eqAt a' w) →
          test (tag b) (into a' ∘ xs) = 2 := by
      unfold testB at h
      split at h
      · assumption
      · cases h
    have ha' := hh.2 a (fun w hw => ha w ((active_mem _ _).mpr (hw.trans (all_pins ht))))
    change evalA (into a ∘ v) (app b ts) = 2
    rw [evalA_app, ← ha']
    congr 1
    funext i
    have hne := hh.1 i
    change evalA (into a ∘ v) (ts i) = into a (xs i)
    cases he : xs i with
    | zero => exact False.elim (hne he)
    | two => exact (ih i (app_layout ht i) he)
    | label e =>
      rcases term_cases (ts i) with ⟨x,hx⟩ | ⟨c,us,hu⟩
      · change evalB v (ts i) = .label e at he
        rw [hx, evalB_var] at he
        rw [hx, evalA_var, Function.comp_apply, he]
      · change evalB v (ts i) = .label e at he
        rw [hu, evalB_app] at he
        rcases testB_cases c (fun j => evalB v (us j)) with hh | hh <;> rw [hh] at he <;> cases he

lemma nonzero_agree {n : ℕ} (P : Finset (Edge n)) (v : ℕ → Sample n) (a : Edge n → Bit)
    (ha : ∀ w ∈ active P, eqAt a w) (t : T) (ht : Layout P v t)
    (hne : evalB v t ≠ .zero) :
    evalA (into a ∘ v) t = into a (evalB v t) := by
  rcases term_cases t with ⟨x,rfl⟩ | ⟨b,ts,rfl⟩
  · rfl
  · have hh := testB_cases b (fun i => evalB v (ts i))
    rw [← evalB_app] at hh
    rcases hh with hh | hh
    · exact False.elim (hne hh)
    · rw [hh]
      exact transfer P v a ha _ ht hh

lemma extend {n : ℕ} (P Q : Finset (Edge n)) (y : Col n)
    (hy : ∀ s, (y,s) ∉ active P) (hQ : Q.card ≤ 3) (a : Edge n → Bit)
    (ha : ∀ w, star w ⊆ Q → eqAt a w) :
    ∃ a', (∀ e ∈ Q, a' e = a e) ∧ ∀ w ∈ active P, eqAt a' w :=
  solve (active P) y hy Q hQ a (fun w _ => ha w)

lemma free_assignment {n : ℕ} (P : Finset (Edge n)) (y : Col n)
    (hy : ∀ s, (y,s) ∉ active P) :
    ∃ a, ∀ w ∈ active P, eqAt a w := by
  have h := extend P ∅ y hy (by simp) (fun _ => 0) (by
    intro w hw
    have hh := Finset.card_le_card hw
    rw [star_size] at hh
    simp at hh)
  obtain ⟨a,_,ha⟩ := h
  exact ⟨a,ha⟩

lemma test_absorb (b : Bit) (xs : Fin 3 → Fin 3) (i : Fin 3) (hi : xs i = 0) :
    test b xs = 0 := by
  unfold test
  split
  · rename_i h
    exact False.elim (h.1 i hi)
  · rfl

lemma test_range (b : Bit) (xs : Fin 3 → Fin 3) :
    test b xs = 0 ∨ test b xs = 2 := by
  unfold test
  split <;> simp

lemma reflect_zero {n : ℕ} (P : Finset (Edge n)) (v : ℕ → Sample n) (y : Col n)
    (hy : ∀ s, (y,s) ∉ active P) (t : T) (ht : Layout P v t) :
    evalB v t = .zero →
    ∃ a, (∀ w ∈ active P, eqAt a w) ∧ evalA (into a ∘ v) t = 0 := by
  classical
  induction t with
  | var x =>
    intro h
    obtain ⟨a,ha⟩ := free_assignment P y hy
    refine ⟨a,ha,?_⟩
    change v x = .zero at h
    change into a (v x) = 0
    rw [h]
    rfl
  | func f ts ih =>
    obtain ⟨hn,b,hb⟩ := fun_cases f
    subst hn
    change f = sym b at hb
    subst f
    change Layout P v (app b ts) at ht
    let xs := fun i => evalB v (ts i)
    intro h
    change evalB v (app b ts) = .zero at h
    rw [evalB_app] at h
    change testB b xs = .zero at h
    by_cases hz : ∃ i, xs i = .zero
    · obtain ⟨i,hi⟩ := hz
      obtain ⟨a,ha,he⟩ := ih i (app_layout ht i) hi
      refine ⟨a,ha,?_⟩
      change evalA (into a ∘ v) (app b ts) = 0
      rw [evalA_app]
      exact test_absorb _ _ i he
    · have hne (i : Fin 3) : xs i ≠ .zero := fun hi => hz ⟨i,hi⟩
      have hh : ¬ ∀ a : Edge n → Bit, (∀ w, star w ⊆ pins xs → eqAt a w) →
          test (tag b) (into a ∘ xs) = 2 := by
        intro hall
        unfold testB at h
        rw [if_pos ⟨hne,hall⟩] at h
        cases h
      push Not at hh
      obtain ⟨a,ha,he⟩ := hh
      obtain ⟨a',hq,ha'⟩ := extend P (pins xs) y hy (pins_size xs) a ha
      refine ⟨a',ha',?_⟩
      change evalA (into a' ∘ v) (app b ts) = 0
      rw [evalA_app]
      have heq : (fun i => evalA (into a' ∘ v) (ts i)) = into a ∘ xs := by
        funext i
        rw [nonzero_agree P v a' ha' _ (app_layout ht i) (hne i)]
        change into a' (xs i) = into a (xs i)
        cases hi : xs i with
        | zero => rfl
        | two => rfl
        | label e =>
          change color (a' e) = color (a e)
          rw [hq e ((mem_pins _ _).mpr ⟨i,hi⟩)]
      rw [heq]
      exact (test_range _ _).resolve_right he

lemma small_agreement {n : ℕ} (P Q : Finset (Edge n)) (y : Col n)
    (hy : ∀ s, (y,s) ∉ active P) (hQ : Q.card ≤ 2) (a : Edge n → Bit) :
    ∃ a', (∀ e ∈ Q, a' e = a e) ∧ ∀ w ∈ active P, eqAt a' w := by
  apply extend P Q y hy (by omega) a
  intro w hw
  have hh := Finset.card_le_card hw
  rw [star_size] at hh
  omega

lemma label_assignment {n : ℕ} (P : Finset (Edge n)) (y : Col n)
    (hy : ∀ s, (y,s) ∉ active P) (e : Edge n) :
    ∃ a, (∀ w ∈ active P, eqAt a w) ∧ a e = 1 := by
  obtain ⟨a,h,ha⟩ := small_agreement P {e} y hy (by simp) (fun _ => 1)
  exact ⟨a,ha,h e (by simp)⟩

lemma two_labels_assignment {n : ℕ} (P : Finset (Edge n)) (y : Col n)
    (hy : ∀ s, (y,s) ∉ active P) (e f : Edge n) (hef : e ≠ f) :
    ∃ a, (∀ w ∈ active P, eqAt a w) ∧ a e ≠ a f := by
  obtain ⟨a,h,ha⟩ := small_agreement P {e,f} y hy
    (by simp [Finset.card_insert_of_notMem, hef]) (fun x => if x = e then 1 else 0)
  refine ⟨a,ha,?_⟩
  rw [h e (by simp), h f (by simp)]
  simp [hef.symm]

lemma distinguishes {n : ℕ} (P : Finset (Edge n)) (v : ℕ → Sample n) (y : Col n)
    (hy : ∀ s, (y,s) ∉ active P) (t u : T) (ht : Layout P v t) (hu : Layout P v u)
    (h : evalB v t ≠ evalB v u) :
    ∃ a, evalA (into a ∘ v) t ≠ evalA (into a ∘ v) u := by
  have leftZero (r s : T) (hr : Layout P v r) (hs : Layout P v s)
      (hz : evalB v r = .zero) (hn : evalB v s ≠ .zero) :
      ∃ a, evalA (into a ∘ v) r ≠ evalA (into a ∘ v) s := by
    obtain ⟨a,ha,h0⟩ := reflect_zero P v y hy r hr hz
    refine ⟨a,?_⟩
    rw [h0, nonzero_agree P v a ha s hs hn]
    cases he : evalB v s with
    | zero => exact False.elim (hn he)
    | two => exact (by decide : (0 : Fin 3) ≠ 2)
    | label e => exact (color_ne_zero (a e)).symm
  by_cases hz : evalB v t = .zero
  · exact leftZero t u ht hu hz (fun he => h (hz.trans he.symm))
  by_cases hw : evalB v u = .zero
  · obtain ⟨a,ha⟩ := leftZero u t hu ht hw hz
    exact ⟨a,ha.symm⟩
  have liftSep (a : Edge n → Bit) (ha : ∀ w ∈ active P, eqAt a w)
      (hs : into a (evalB v t) ≠ into a (evalB v u)) :
      ∃ a, evalA (into a ∘ v) t ≠ evalA (into a ∘ v) u := by
    refine ⟨a,?_⟩
    rwa [nonzero_agree P v a ha t ht hz, nonzero_agree P v a ha u hu hw]
  cases he : evalB v t with
  | zero => exact False.elim (hz he)
  | two =>
    cases hf : evalB v u with
    | zero => exact False.elim (hw hf)
    | two => exact False.elim (h (he.trans hf.symm))
    | label f =>
      obtain ⟨a,ha,haf⟩ := label_assignment P y hy f
      apply liftSep a ha
      rw [he,hf]
      change (2 : Fin 3) ≠ color (a f)
      rw [haf]
      decide
  | label e =>
    cases hf : evalB v u with
    | zero => exact False.elim (hw hf)
    | two =>
      obtain ⟨a,ha,hae⟩ := label_assignment P y hy e
      apply liftSep a ha
      rw [he,hf]
      change color (a e) ≠ (2 : Fin 3)
      rw [hae]
      decide
    | label f =>
      have hef : e ≠ f := fun hh => h (he.trans ((congrArg Sample.label hh).trans hf.symm))
      obtain ⟨a,ha,haef⟩ := two_labels_assignment P y hy e f hef
      apply liftSep a ha
      rw [he,hf]
      exact fun hh => haef (color_inj hh)

def termPool {n : ℕ} (v : ℕ → Sample n) (X : Finset ℕ) : Finset (Edge n) :=
  X.biUnion (fun x => labels (v x))

-- A valuation of fewer variables than columns leaves a column outside the active stars.
lemma models_small {n : ℕ} (t u : T) (hs : (t.varFinset ∪ u.varFinset).card < n+3)
    (h : ∀ v, evalA v t = evalA v u) (v : ℕ → Sample n) :
    evalB v t = evalB v u := by
  classical
  let X := t.varFinset ∪ u.varFinset
  let P := termPool v X
  have hc : (X.image (col ∘ v)).card < (Finset.univ : Finset (Col n)).card := by
    rw [Finset.card_univ, ZMod.card]
    exact lt_of_le_of_lt Finset.card_image_le hs
  obtain ⟨y,_,hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  have hmissing (s : Bool) : (y,s) ∉ active P := by
    intro hh
    have he := (active_mem _ _).mp hh (show (y,some s) ∈ star (y,s) by simp [star])
    obtain ⟨x,hx,he⟩ := Finset.mem_biUnion.mp he
    have hh := (mem_labels _ _).mp he
    apply hy
    exact Finset.mem_image.mpr ⟨x,hx,by rw [Function.comp_apply,hh]; rfl⟩
  have ht : Layout P v t := fun x hx e he =>
    Finset.mem_biUnion.mpr ⟨x,Finset.mem_union_left _ hx,(mem_labels _ _).mpr he⟩
  have hu : Layout P v u := fun x hx e he =>
    Finset.mem_biUnion.mpr ⟨x,Finset.mem_union_right _ hx,(mem_labels _ _).mpr he⟩
  by_contra hn
  obtain ⟨a,ha⟩ := distinguishes P v y hmissing t u ht hu hn
  exact ha (h _)

-- Summing all vertex equations counts every edge twice and the sole odd charge once.
lemma no_global {n : ℕ} (a : Edge n → Bit) : ¬ ∀ v, eqAt a v := by
  classical
  intro h
  have hh (s : Bool) :
      (∑ i : Col n, ∑ e ∈ star (i,s), a e) = ∑ i : Col n, a (i,none) := by
    simp only [starSum, Finset.sum_add_distrib]
    have hshift : (∑ i : Col n, a (i-1,some s)) = ∑ i : Col n, a (i,some s) := by
      have hs := Equiv.sum_comp (Equiv.addRight (-1 : Col n)) (fun i => a (i,some s))
      change (∑ i : Col n, a (i + -1,some s)) = _ at hs
      simpa only [sub_eq_add_neg] using hs
    rw [hshift]
    have hz (x : Bit) : x + x = 0 := by
      fin_cases x
      · exact (by decide : (0 : Bit) + 0 = 0)
      · exact (by decide : (1 : Bit) + 1 = 0)
    rw [hz, zero_add]
  have hsum : (∑ v : Vertex n, ∑ e ∈ star v, a e) = 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_bool, hh, hh]
    generalize (∑ i : Col n, a (i,none)) = x
    fin_cases x
    · exact (by decide : (0 : Bit) + 0 = 0)
    · exact (by decide : (1 : Bit) + 1 = 0)
  have hc : (∑ v : Vertex n, tag (charge v)) = 1 := by
    simp [tag, charge]
  have ht : (∑ v : Vertex n, ∑ e ∈ star v, a e) = ∑ v : Vertex n, tag (charge v) :=
    Finset.sum_congr rfl (fun v _ => h v)
  rw [hsum,hc] at ht
  exact (by decide : (0 : Bit) ≠ 1) ht

noncomputable def code {n : ℕ} (e : Edge n) : ℕ :=
  (Fintype.equivFin (Edge n) e).val

lemma code_inj {n : ℕ} : Function.Injective (@code n) :=
  fun _ _ h => (Fintype.equivFin _).injective (Fin.ext h)

noncomputable def sampleVal (n : ℕ) (x : ℕ) : Sample n :=
  .label (Function.invFun (@code n) x)

lemma sample_code {n : ℕ} (e : Edge n) :
    sampleVal n (code e) = .label e := by
  unfold sampleVal
  rw [Function.leftInverse_invFun code_inj e]

def starTuple {n : ℕ} (v : Vertex n) : Fin 3 → Edge n :=
  ![(v.1,some v.2), (v.1-1,some v.2), (v.1,none)]

lemma pins_star {n : ℕ} (v : Vertex n) :
    pins (fun i => Sample.label (starTuple v i)) = star v := by
  ext e
  simp [pins, labels, starTuple, star]

lemma sum_starTuple {n : ℕ} (a : Edge n → Bit) (v : Vertex n) :
    (∑ i, a (starTuple v i)) = ∑ e ∈ star v, a e := by
  rw [Fin.sum_univ_three, starSum]
  simp [starTuple, add_assoc]

noncomputable def starTerm {n : ℕ} (v : Vertex n) : T :=
  app (charge v) (fun i => .var (code (starTuple v i)))

lemma starTermA {n : ℕ} (v : Vertex n) (val : ℕ → Fin 3)
    (h : evalA val (starTerm v) = 2) :
    eqAt (fun e => bit (val (code e))) v := by
  unfold starTerm at h
  rw [evalA_app] at h
  simp only [evalA_var] at h
  unfold test at h
  split at h
  · rename_i ht
    unfold eqAt
    rw [← sum_starTuple]
    exact ht.2
  · exact False.elim ((by decide : (0 : Fin 3) ≠ 2) h)

lemma starTermB {n : ℕ} (v : Vertex n) : evalB (sampleVal n) (starTerm v) = .two := by
  classical
  unfold starTerm
  rw [evalB_app]
  simp only [evalB_var, sample_code]
  unfold testB
  apply if_pos
  refine ⟨(fun i hi => by cases hi), ?_⟩
  intro a ha
  have he := ha v (by rw [pins_star])
  unfold eqAt at he
  rw [← sum_starTuple] at he
  unfold test
  apply if_pos
  exact ⟨fun i => color_ne_zero _, by simpa only [Function.comp_apply, into, bit_color] using he⟩

def combine (p q : T) : T := app false ![p,p,q]

lemma combineA (v : ℕ → Fin 3) (p q : T)
    (hp : evalA v p = 0 ∨ evalA v p = 2)
    (hq : evalA v q = 0 ∨ evalA v q = 2)
    (h : evalA v (combine p q) = 2) : evalA v p = 2 ∧ evalA v q = 2 := by
  unfold combine at h
  rw [evalA_app] at h
  unfold test at h
  split at h
  · rename_i ht
    constructor
    · exact hp.resolve_left (by simpa using ht.1 (0 : Fin 3))
    · exact hq.resolve_left (by simpa using ht.1 (2 : Fin 3))
  · exact False.elim ((by decide : (0 : Fin 3) ≠ 2) h)

lemma evalA_range (v : ℕ → Fin 3) (b : Bool) (ts : Fin 3 → T) :
    evalA v (app b ts) = 0 ∨ evalA v (app b ts) = 2 := by
  rw [evalA_app]
  exact test_range _ _

lemma testB_all_two {n : ℕ} (b : Bool) :
    testB b (fun _ => (.two : Sample n)) = if b then .zero else .two := by
  classical
  have ht (a : Edge n → Bit) : into a ∘ (fun _ : Fin 3 => Sample.two) = fun _ => 2 := rfl
  have hp : pins (fun _ => (.two : Sample n)) = ∅ := by simp [pins, labels]
  cases b
  · change testB false (fun _ => (.two : Sample n)) = .two
    unfold testB
    apply if_pos
    refine ⟨(fun _ h => by cases h), ?_⟩
    intro a _
    rw [ht]
    decide
  · change testB true (fun _ => (.two : Sample n)) = .zero
    unfold testB
    apply if_neg
    intro h
    have hh := h.2 (fun _ => 0) (by
      intro w hw
      rw [hp] at hw
      have hc := Finset.card_le_card hw
      rw [star_size,Finset.card_empty] at hc
      omega)
    rw [ht] at hh
    exact (by decide : test (tag true) (fun _ => 2) ≠ 2) hh

lemma combineB {n : ℕ} (v : ℕ → Sample n) (p q : T)
    (hp : evalB v p = .two) (hq : evalB v q = .two) :
    evalB v (combine p q) = .two := by
  unfold combine
  rw [evalB_app]
  have he : (fun i => evalB v (![p,p,q] i)) = fun _ => .two := by
    funext i
    fin_cases i
    · exact hp
    · exact hp
    · exact hq
  rw [he,testB_all_two]
  rfl

noncomputable def checks {n : ℕ} (xs : List (Vertex n)) : T :=
  xs.foldr (fun v t => combine (starTerm v) t) (starTerm (n := n) (0,false))

lemma checks_range {n : ℕ} (xs : List (Vertex n)) (v : ℕ → Fin 3) :
    evalA v (checks xs) = 0 ∨ evalA v (checks xs) = 2 := by
  cases xs with
  | nil => exact evalA_range _ _ _
  | cons x xs => exact evalA_range _ _ _

lemma checksA {n : ℕ} (xs : List (Vertex n)) (val : ℕ → Fin 3)
    (h : evalA val (checks xs) = 2) :
    ∀ v ∈ xs, eqAt (fun e => bit (val (code e))) v := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change evalA val (combine (starTerm x) (checks xs)) = 2 at h
    have hh := combineA val (starTerm x) (checks xs)
      (evalA_range _ _ _) (checks_range xs _) h
    intro v hv
    rcases List.mem_cons.mp hv with hv | hv
    · subst v
      exact starTermA _ _ hh.1
    · exact ih hh.2 _ hv

lemma checksB {n : ℕ} (xs : List (Vertex n)) :
    evalB (sampleVal n) (checks xs) = .two := by
  induction xs with
  | nil => exact starTermB (0,false)
  | cons x xs ih => exact combineB _ _ _ (starTermB x) ih

noncomputable def obstruction (n : ℕ) : Identity symbols :=
  let t := checks (Finset.univ : Finset (Vertex n)).toList
  (t, app true (fun _ => t))

lemma obstructionA (n : ℕ) : ∀ v,
    evalA v (obstruction n).1 = evalA v (obstruction n).2 := by
  intro v
  let xs := (Finset.univ : Finset (Vertex n)).toList
  have h : evalA v (checks xs) = 0 := by
    apply (checks_range xs v).resolve_right
    intro h
    exact no_global (fun e => bit (v (code e)))
      (fun w => checksA xs v h w (by simp [xs]))
  change evalA v (checks xs) = evalA v (app true (fun _ => checks xs))
  rw [h, evalA_app]
  exact (test_absorb _ _ 0 h).symm

lemma obstructionB (n : ℕ) :
    evalB (sampleVal n) (obstruction n).1 ≠ evalB (sampleVal n) (obstruction n).2 := by
  let xs := (Finset.univ : Finset (Vertex n)).toList
  change evalB (sampleVal n) (checks xs) ≠ evalB (sampleVal n) (app true (fun _ => checks xs))
  rw [evalB_app]
  simp only [checksB, testB_all_two, if_true]
  intro h
  cases h

lemma noFiniteIdentities : ¬ HasFiniteIdentityBasis symbols := by
  classical
  rintro ⟨E,hE⟩
  let size (e : Identity symbols) := (e.1.varFinset ∪ e.2.varFinset).card
  let n := E.sup size
  have hTruth (e : Identity symbols) (he : e ∈ E) :
      ∀ v, evalA v e.1 = evalA v e.2 :=
    (hE e).mpr (fun _ _ _ hb => hb e he)
  letI : Nonempty (Sample n) := ⟨.zero⟩
  letI := mock n
  have hm : ∀ e ∈ E, SatisfiesIdentity (S := symbols) (Sample n) e := by
    intro e he v
    change evalB v e.1 = evalB v e.2
    have hs : size e ≤ n := Finset.le_sup he
    exact models_small e.1 e.2 (show size e < n + 3 by omega) (hTruth e he) v
  have h := (hE (obstruction n)).mp (obstructionA n) (Sample n) hm
  exact obstructionB n (h (sampleVal n))

end ParityLadder

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_396351.main) := by
  intro h
  exact ParityLadder.noFiniteIdentities ((h ParityLadder.symbols).mpr ParityLadder.finiteRules)
