import OMAStatements.S_mo_101044

open MeasureTheory OMA.S_mo_101044

theorem mo101044_positive_cone (a b r s : ℝ) :
    (∃ i j : ℤ, 0 < a * (r + i) ^ 2 + b * (s + j) ^ 2) ↔ 0 < a ∨ 0 < b := by
  constructor
  · rintro ⟨i, j, h⟩
    by_contra hn
    push Not at hn
    have hi := mul_nonpos_of_nonpos_of_nonneg hn.1 (sq_nonneg (r + i))
    have hj := mul_nonpos_of_nonpos_of_nonneg hn.2 (sq_nonneg (s + j))
    linarith
  · intro h
    have step {u v x y : ℝ} (hu : 0 < u) :
        ∃ i : ℤ, 0 < u * (x + i) ^ 2 + v * y ^ 2 := by
      obtain ⟨i, hi⟩ := exists_int_gt (max 1 (-(v * y ^ 2) / u) - x)
      have hxi : max 1 (-(v * y ^ 2) / u) < x + i := by linarith
      have hone : 1 < x + i := lt_of_le_of_lt (le_max_left _ _) hxi
      have hb : -(v * y ^ 2) / u < (x + i) ^ 2 :=
        lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hxi (by nlinarith))
      refine ⟨i, ?_⟩
      have := (div_lt_iff₀ hu).mp hb
      nlinarith
    rcases h with ha | hb
    · obtain ⟨i, hi⟩ := step (v := b) (x := r) (y := s) ha
      exact ⟨i, 0, by simpa using hi⟩
    · obtain ⟨j, hj⟩ := step (v := a) (x := s) (y := r) hb
      exact ⟨0, j, by simpa [add_comm] using hj⟩

def mo101044_cube {d : ℕ} (x : Fin d → ℝ) : Prop :=
  ∀ i, 0 < x i ∧ x i < 1

theorem mo101044_same_unit_rep {x y : ℝ} {a : ℤ}
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) (h : x - y = a) : x = y := by
  have h₁ : (-1 : ℝ) < (a : ℝ) := by linarith [hx.1, hy.2]
  have h₂ : (a : ℝ) < 1 := by linarith [hx.2, hy.1]
  have hl : (-1 : ℤ) < a := by exact_mod_cast h₁
  have hu : a < (1 : ℤ) := by exact_mod_cast h₂
  have ha : a = 0 := by omega
  rw [ha, Int.cast_zero] at h
  exact sub_eq_zero.mp h

theorem mo101044_cube_volume (d : ℕ) :
    volume ({w | mo101044_cube w} : Set (Fin d → ℝ)) = 1 := by
  have he : ({w | mo101044_cube w} : Set (Fin d → ℝ)) =
      Set.univ.pi (fun _ => Set.Ioo (0 : ℝ) 1) := by
    ext w
    simp [mo101044_cube, Set.mem_pi]
  rw [he, volume_pi_pi]
  simp [Real.volume_Ioo]

theorem mo101044_closed_cube_volume (d : ℕ) :
    volume (Set.Icc (0 : Fin d → ℝ) 1) = 1 := by
  have he : Set.Icc (0 : Fin d → ℝ) 1 =
      Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) := by
    ext w
    simp only [Set.mem_Icc, Set.mem_pi, Set.mem_univ, true_implies]
    exact forall_and.symm
  rw [he, volume_pi_pi]
  simp [Real.volume_Icc]

namespace MoTrace

inductive Expr where
  | input
  | num (k : ℕ)
  | plus (x y : Expr)
  | times (x y : Expr)
  | rem (x y : Expr)
  | pair (x y : Expr)
  | fst (x : Expr)
  | snd (x : Expr)
  | cond (x y yes no : Expr)
  | comp (f x : Expr)

def Expr.val : Expr → ℕ → ℕ
  | .input, x => x
  | .num k, _ => k
  | .plus f g, x => f.val x + g.val x
  | .times f g, x => f.val x * g.val x
  | .rem f g, x => f.val x % g.val x
  | .pair f g, x => Nat.pair (f.val x) (g.val x)
  | .fst f, x => (f.val x).unpair.1
  | .snd f, x => (f.val x).unpair.2
  | .cond f g u v, x => if f.val x ≤ g.val x then u.val x else v.val x
  | .comp f g, x => f.val (g.val x)

def Expr.beta (f i : Expr) : Expr :=
  f.fst.rem (((i.plus (.num 1)).times f.snd).plus (.num 1))

theorem Expr.val_beta (f i : Expr) (x : ℕ) :
    (f.beta i).val x = Nat.beta (f.val x) (i.val x) := rfl

def Expr.left := Expr.input.fst
def Expr.right := Expr.input.snd

-- A witness packs a finite trace. Each challenge up to the bound checks one part of it.
def Cert (p : ℕ → Prop) : Prop :=
  ∃ b t : Expr, ∀ x, p x ↔ ∃ w, ∀ i ≤ b.val (Nat.pair x w),
    t.val (Nat.pair (Nat.pair x w) i) = 0

theorem Cert.of_iff {p q : ℕ → Prop} (hp : Cert p) (h : ∀ x, p x ↔ q x) : Cert q := by
  obtain ⟨b,t,ht⟩ := hp
  exact ⟨b,t,fun x => (h x).symm.trans (ht x)⟩

theorem Cert.sub {p : ℕ → Prop} (hp : Cert p) (f : Expr) :
    Cert (fun x => p (f.val x)) := by
  obtain ⟨b,t,ht⟩ := hp
  let a := (f.comp Expr.left).pair Expr.right
  refine ⟨b.comp a, t.comp ((a.comp Expr.left).pair Expr.right), ?_⟩
  intro x
  simpa only [Expr.val, a, Expr.left, Expr.right, Nat.unpair_pair] using ht (f.val x)

theorem cert_zero (f : Expr) : Cert (fun x => f.val x = 0) := by
  refine ⟨.num 0, f.comp Expr.left.fst, ?_⟩
  intro x
  simp only [Expr.val, Expr.left, Nat.unpair_pair, Nat.le_zero, forall_eq]
  exact ⟨fun h => ⟨0,h⟩, fun ⟨_,h⟩ => h⟩

theorem cert_eq (f g : Expr) : Cert (fun x => f.val x = g.val x) := by
  apply (cert_zero (.cond f g (.cond g f (.num 0) (.num 1)) (.num 1))).of_iff
  intro x
  simp only [Expr.val]
  split <;> (try split) <;> omega

theorem Cert.both {p q : ℕ → Prop} (hp : Cert p) (hq : Cert q) :
    Cert (fun x => p x ∧ q x) := by
  obtain ⟨b,t,ht⟩ := hp
  obtain ⟨d,u,hu⟩ := hq
  let a := Expr.left.pair Expr.right.fst
  let e := Expr.left.pair Expr.right.snd
  let check (v y z : Expr) :=
    Expr.cond Expr.right ((y.comp v).comp Expr.left)
      (z.comp ((v.comp Expr.left).pair Expr.right)) (.num 0)
  refine ⟨(b.comp a).plus (d.comp e), (check a b t).plus (check e d u), ?_⟩
  intro x
  change (p x ∧ q x) ↔ _
  rw [ht,hu]
  constructor
  · rintro ⟨⟨w,hw⟩,v,hv⟩
    refine ⟨Nat.pair w v, fun i hi => ?_⟩
    simp only [check, a, e, Expr.left, Expr.right, Expr.val, Nat.unpair_pair]
    split <;> (try split) <;> simp_all
  · rintro ⟨c,hc⟩
    simp only [check, a, e, Expr.left, Expr.right, Expr.val, Nat.unpair_pair] at hc
    constructor
    · refine ⟨c.unpair.1,fun i hi => ?_⟩
      specialize hc i (by omega)
      rw [if_pos hi] at hc
      omega
    · refine ⟨c.unpair.2,fun i hi => ?_⟩
      specialize hc i (by omega)
      rw [if_pos hi] at hc
      omega

theorem Cert.exists_pair {p : ℕ → Prop} (hp : Cert p) :
    Cert (fun x => ∃ a, p (Nat.pair x a)) := by
  obtain ⟨b,t,ht⟩ := hp
  let a := (Expr.left.pair Expr.right.fst).pair Expr.right.snd
  refine ⟨b.comp a,t.comp ((a.comp Expr.left).pair Expr.right), ?_⟩
  intro x
  simp only [ht, a, Expr.val, Expr.left, Expr.right, Nat.unpair_pair]
  constructor
  · rintro ⟨y,w,h⟩
    exact ⟨Nat.pair y w, by simpa using h⟩
  · rintro ⟨c,h⟩
    exact ⟨c.unpair.1,c.unpair.2,h⟩

theorem beta_pack (k : ℕ) (f : ℕ → ℕ) : ∃ c, ∀ j < k, Nat.beta c j = f j := by
  let l := List.ofFn fun i : Fin k => f i
  refine ⟨Nat.unbeta l, fun j hj => ?_⟩
  have hjl : j < l.length := by simpa [l] using hj
  have hz : Nat.beta (Nat.unbeta l) j = l[j] := by exact Nat.beta_unbeta_coe l ⟨j,hjl⟩
  simpa [l] using hz

theorem pair_bound (a b k : ℕ) (ha : a ≤ k) (hb : b ≤ k) :
    Nat.pair a b ≤ k*k+k+k := by
  have h₁ := Nat.mul_le_mul ha ha
  have h₂ := Nat.mul_le_mul hb hb
  unfold Nat.pair
  split <;> omega

set_option maxHeartbeats 1500000 in
theorem Cert.all_lt {p : ℕ → Prop} (hp : Cert p) (n : Expr) :
    Cert (fun x => ∀ j < n.val x, p (Nat.pair x j)) := by
  obtain ⟨b,t,ht⟩ := hp
  let x := Expr.left.fst
  let c := Expr.left.snd.fst
  let m := Expr.left.snd.snd
  let j := Expr.right.fst
  let i := Expr.right.snd
  let a := (x.pair j).pair (c.beta j)
  let reject := Expr.num 1
  let pass := Expr.num 0
  let test := Expr.cond (j.plus (.num 1)) (n.comp x)
    (.cond (b.comp a) m (.cond i (b.comp a) (t.comp (a.pair i)) pass) reject) pass
  let K := (n.comp Expr.left).plus Expr.right.snd
  refine ⟨((K.times K).plus K).plus K, test, ?_⟩
  intro v
  constructor
  · intro h
    have hh (j : Fin (n.val v)) := (ht _).mp (h j j.isLt)
    choose w hw using hh
    obtain ⟨C,hC⟩ := beta_pack (n.val v) fun j => if hj : j < n.val v then w ⟨j,hj⟩ else 0
    let M := ∑ j : Fin (n.val v), b.val (Nat.pair (Nat.pair v j) (w j))
    have hM (j : Fin (n.val v)) : b.val (Nat.pair (Nat.pair v j) (w j)) ≤ M :=
      Finset.single_le_sum (f := fun j : Fin (n.val v) => b.val (Nat.pair (Nat.pair v j) (w j)))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    refine ⟨Nat.pair C M, fun z hz => ?_⟩
    simp only [test,reject,pass,a,x,c,m,i,j,Expr.left,Expr.right,Expr.val_beta,Expr.val,
      Nat.unpair_pair]
    split
    · rename_i hlt
      have hj : z.unpair.1 < n.val v := by omega
      rw [hC _ hj, dif_pos hj, if_pos (hM ⟨_,hj⟩)]
      split
      · exact hw ⟨_,hj⟩ _ (by assumption)
      · rfl
    · rfl
  · rintro ⟨W,hW⟩ j' hj
    let M := W.unpair.2
    let C := W.unpair.1
    let bj := b.val (Nat.pair (Nat.pair v j') (Nat.beta C j'))
    have hh (i' : ℕ) (hi : i' ≤ M) :
        (if bj ≤ M then (if i' ≤ bj then
          t.val (Nat.pair (Nat.pair (Nat.pair v j') (Nat.beta C j')) i') else 0) else 1) = 0 := by
      have hK : K.val (Nat.pair v W) = n.val v + M := by
        simp [K, M, Expr.val, Expr.left, Expr.right]
      have hz := hW (Nat.pair j' i') (by
        change Nat.pair j' i' ≤ K.val _ * K.val _ + K.val _ + K.val _
        rw [hK]
        exact pair_bound _ _ _
          (show j' ≤ n.val v + M by omega) (by omega))
      simpa only [test,reject,pass,a,x,c,m,i,j,Expr.left,Expr.right,Expr.val_beta,Expr.val,
        Nat.unpair_pair, if_pos (show j'+1 ≤ n.val v by omega)] using hz
    have hb : bj ≤ M := by
      by_contra hn
      simpa [hn] using hh 0 (Nat.zero_le _)
    apply (ht _).mpr
    refine ⟨Nat.beta C j',fun i' hi => ?_⟩
    change i' ≤ bj at hi
    exact (by simpa only [if_pos hb, if_pos hi] using hh i' (hi.trans hb))

def Graph (f : ℕ → ℕ) (u : ℕ) : Prop := f u.unpair.1 = u.unpair.2

theorem graph_expr (e : Expr) : Cert (Graph e.val) :=
  cert_eq (e.comp Expr.left) Expr.right

theorem graph_pair {f g : ℕ → ℕ} (hf : Cert (Graph f)) (hg : Cert (Graph g)) :
    Cert (Graph fun n => Nat.pair (f n) (g n)) := by
  apply ((hf.sub (Expr.left.pair Expr.right.fst)).both
    (hg.sub (Expr.left.pair Expr.right.snd))).of_iff
  intro u
  simp only [Graph, Expr.val, Expr.left, Expr.right, Nat.unpair_pair]
  constructor
  · rintro ⟨hl,hr⟩
    rw [hl,hr,Nat.pair_unpair]
  · intro h
    have := congrArg Nat.unpair h
    simpa using Prod.ext_iff.mp this

theorem graph_comp {f g : ℕ → ℕ} (hf : Cert (Graph f)) (hg : Cert (Graph g)) :
    Cert (Graph fun n => f (g n)) := by
  apply (((hg.sub (Expr.left.fst.pair Expr.right)).both
    (hf.sub (Expr.right.pair Expr.left.snd))).exists_pair).of_iff
  intro u
  simp only [Graph, Expr.val, Expr.left, Expr.right, Nat.unpair_pair]
  exact ⟨fun ⟨y,h,h'⟩ => h ▸ h',fun h => ⟨_,rfl,h⟩⟩

theorem graph_prec {f g : ℕ → ℕ} (hf : Cert (Graph f)) (hg : Cert (Graph g)) :
    Cert (Graph (Nat.unpaired fun z n =>
      Nat.rec (f z) (fun j y => g (Nat.pair z (Nat.pair j y))) n)) := by
  let z := Expr.left.fst.fst
  let n := Expr.left.fst.snd
  let y := Expr.left.snd
  let w := Expr.right
  let j := Expr.right
  let w' := w.comp Expr.left
  let step := ((z.comp Expr.left).pair (j.pair (w'.beta j))).pair
    (w'.beta (j.plus (.num 1)))
  apply ((((hf.sub (z.pair (w.beta (.num 0)))).both
    (cert_eq (w.beta n) y)).both ((hg.sub step).all_lt n)).exists_pair).of_iff
  intro u
  simp only [z,n,y,w,step,j,w',Expr.val_beta,Expr.left,Expr.right,Expr.val,Graph,
    Nat.unpair_pair,Nat.unpaired]
  let Z := u.unpair.1.unpair.1
  let N := u.unpair.1.unpair.2
  let F (k : ℕ) : ℕ := Nat.rec (f Z) (fun j y => g (Nat.pair Z (Nat.pair j y))) k
  constructor
  · rintro ⟨c,⟨h0,hN⟩,hs⟩
    have he (k : ℕ) (hk : k ≤ N) : F k = Nat.beta c k := by
      induction k with
      | zero => exact h0
      | succ k ih =>
        change g (Nat.pair Z (Nat.pair k (F k))) = _
        rw [ih (by omega)]
        exact hs k (by omega)
    exact (he N le_rfl).trans hN
  · intro h
    obtain ⟨c,hc⟩ := beta_pack (N+1) F
    refine ⟨c,⟨(hc 0 (by omega)).symm,(hc N (by omega)).trans h⟩,fun k hk => ?_⟩
    change k < N at hk
    rw [hc k (by omega),hc (k+1) (by omega)]

theorem graph_primrec {f : ℕ → ℕ} (h : Nat.Primrec f) : Cert (Graph f) := by
  induction h with
  | zero => exact graph_expr (.num 0)
  | succ => exact graph_expr (.plus .input (.num 1))
  | left => exact graph_expr Expr.left
  | right => exact graph_expr Expr.right
  | pair _ _ hf hg => exact graph_pair hf hg
  | comp _ _ hf hg => exact graph_comp hf hg
  | prec _ _ hf hg => exact graph_prec hf hg

def halt (k : ℕ) := ((Denumerable.ofNat Nat.Partrec.Code k).eval 0).Dom

theorem cert_halt : Cert halt := by
  let ev (n : ℕ) := Nat.Partrec.Code.evaln n.unpair.2
    (Denumerable.ofNat Nat.Partrec.Code n.unpair.1) 0
  have hl : Primrec (fun n : ℕ => n.unpair.1) := Primrec.nat_iff.mpr Nat.Primrec.left
  have hr : Primrec (fun n : ℕ => n.unpair.2) := Primrec.nat_iff.mpr Nat.Primrec.right
  have he : Primrec ev := Nat.Partrec.Code.primrec_evaln.comp
    ((hr.pair ((Primrec.ofNat _).comp hl)).pair (Primrec.const 0))
  let f (n : ℕ) : ℕ := bif (ev n).isSome then 0 else 1
  have hf : Primrec f := (Primrec.option_isSome.comp he).cond (Primrec.const 0) (Primrec.const 1)
  apply (((graph_primrec (Primrec.nat_iff.mp hf)).sub
    (Expr.input.pair (.num 0))).exists_pair).of_iff
  intro k
  simp only [Graph, Expr.val, Nat.unpair_pair]
  constructor
  · rintro ⟨j,hj⟩
    change (bif (ev (Nat.pair k j)).isSome then 0 else 1) = (0 : ℕ) at hj
    cases h : ev (Nat.pair k j) with
    | none => simp [h] at hj
    | some a =>
      have ha : a ∈ Nat.Partrec.Code.evaln j (Denumerable.ofNat _ k) 0 := by
        simpa [ev] using h
      exact (Nat.Partrec.Code.evaln_sound ha).1
  · intro h
    obtain ⟨j,hj⟩ := Nat.Partrec.Code.evaln_complete.mp (Part.get_mem h)
    refine ⟨j, ?_⟩
    change (bif (ev (Nat.pair k j)).isSome then 0 else 1) = (0 : ℕ)
    have heq : ev (Nat.pair k j) = some (((Denumerable.ofNat Nat.Partrec.Code k).eval 0).get h) := by simpa [ev] using hj
    simp [heq]

theorem halt_hard : ¬ ComputablePred halt := by
  intro h
  obtain ⟨g,hg,hge⟩ := ComputablePred.computable_iff.mp h
  apply ComputablePred.halting_problem 0
  apply ComputablePred.computable_iff.mpr
  refine ⟨fun c => g (Encodable.encode c), hg.comp Computable.encode, ?_⟩
  funext c
  have hh := congrFun hge (Encodable.encode c)
  simpa [halt] using hh

end MoTrace

namespace MoTrace

inductive NPol (α : Type) where
  | num (k : ℕ)
  | var (i : α)
  | plus (p q : NPol α)
  | times (p q : NPol α)

def NPol.val {α : Type} : NPol α → (α → ℕ) → ℕ
  | .num k, _ => k
  | .var i, v => v i
  | .plus p q, v => p.val v + q.val v
  | .times p q, v => p.val v * q.val v

theorem NPol.mono {α : Type} (p : NPol α) {v w : α → ℕ} (h : ∀ i, v i ≤ w i) :
    p.val v ≤ p.val w := by
  induction p with
  | num => exact le_rfl
  | var i => exact h i
  | plus _ _ hp hq => exact Nat.add_le_add hp hq
  | times _ _ hp hq => exact Nat.mul_le_mul hp hq

def NPol.sub {α β : Type} (s : α → NPol β) : NPol α → NPol β
  | .num k => .num k
  | .var i => s i
  | .plus p q => (p.sub s).plus (q.sub s)
  | .times p q => (p.sub s).times (q.sub s)

@[simp] theorem NPol.val_sub {α β : Type} (s : α → NPol β) (p : NPol α) (v : β → ℕ) :
    (p.sub s).val v = p.val (fun i => (s i).val v) := by
  induction p <;> simp_all [NPol.val, NPol.sub]

inductive Test (α : Type) where
  | eq (f g : NPol α)
  | le (f g : NPol α)
  | lt (f g : NPol α)
  | both (p q : Test α)
  | either (p q : Test α)

def Test.holds {α : Type} : Test α → (α → ℕ) → Prop
  | .eq f g, v => f.val v = g.val v
  | .le f g, v => f.val v ≤ g.val v
  | .lt f g, v => f.val v < g.val v
  | .both p q, v => p.holds v ∧ q.holds v
  | .either p q, v => p.holds v ∨ q.holds v

def Test.sub {α β : Type} (s : α → NPol β) : Test α → Test β
  | .eq f g => .eq (f.sub s) (g.sub s)
  | .le f g => .le (f.sub s) (g.sub s)
  | .lt f g => .lt (f.sub s) (g.sub s)
  | .both p q => .both (p.sub s) (q.sub s)
  | .either p q => .either (p.sub s) (q.sub s)

@[simp] theorem Test.holds_sub {α β : Type} (s : α → NPol β) (p : Test α) (v : β → ℕ) :
    (p.sub s).holds v ↔ p.holds (fun i => (s i).val v) := by
  induction p <;> simp_all [Test.holds, Test.sub]

-- A true test has auxiliary natural numbers bounded by a polynomial in the inputs.
def Rep {α : Type} (P : (α → ℕ) → Prop) : Prop :=
  ∃ (β : Type) (_ : Fintype β) (B : NPol α) (t : Test (α ⊕ β)),
    ∀ v, (P v → ∃ z, (∀ j, z j ≤ B.val v) ∧ t.holds (Sum.elim v z)) ∧
      (∀ z, t.holds (Sum.elim v z) → P v)

theorem Rep.congr {α : Type} {P Q : (α → ℕ) → Prop} (hp : Rep P)
    (h : ∀ v, P v ↔ Q v) : Rep Q := by
  obtain ⟨β,fb,b,t,ht⟩ := hp
  exact ⟨β,fb,b,t,fun v => ⟨fun hq => (ht v).1 ((h v).mpr hq),
    fun z hz => (h v).mp ((ht v).2 z hz)⟩⟩

theorem rep_test {α : Type} (t : Test α) : Rep t.holds := by
  refine ⟨Empty,inferInstance,.num 0,t.sub (fun i => .var (Sum.inl i)),fun v => ?_⟩
  simp only [Test.holds_sub,NPol.val,Sum.elim_inl]
  exact ⟨fun h => ⟨Empty.elim,fun j => j.elim,h⟩,fun _ h => h⟩

theorem Rep.combine {α : Type} {P Q : (α → ℕ) → Prop} (p : Rep P) (q : Rep Q) (and : Bool) :
    Rep (fun v => if and then P v ∧ Q v else P v ∨ Q v) := by
  obtain ⟨β,fb,b,t,ht⟩ := p
  obtain ⟨γ,fc,c,u,hu⟩ := q
  let L : α ⊕ β → NPol (α ⊕ (β ⊕ γ)) :=
    Sum.elim (fun i => .var (.inl i)) (fun j => .var (.inr (.inl j)))
  let R : α ⊕ γ → NPol (α ⊕ (β ⊕ γ)) :=
    Sum.elim (fun i => .var (.inl i)) (fun j => .var (.inr (.inr j)))
  have hl v z : (t.sub L).holds (Sum.elim v z) ↔
      t.holds (Sum.elim v (fun j => z (.inl j))) := by
    rw [Test.holds_sub]
    apply iff_of_eq
    congr 1
    funext j
    cases j <;> rfl
  have hr v z : (u.sub R).holds (Sum.elim v z) ↔
      u.holds (Sum.elim v (fun j => z (.inr j))) := by
    rw [Test.holds_sub]
    apply iff_of_eq
    congr 1
    funext j
    cases j <;> rfl
  refine ⟨β ⊕ γ,inferInstance,b.plus c,if and then (t.sub L).both (u.sub R)
    else (t.sub L).either (u.sub R),fun v => ?_⟩
  have hb (z : β → ℕ) (w : γ → ℕ) (hz : ∀ i, z i ≤ b.val v) (hw : ∀ i, w i ≤ c.val v) :
      ∀ j, Sum.elim z w j ≤ (b.plus c).val v := by
    rintro (i | j)
    · exact (hz i).trans (Nat.le_add_right ..)
    · exact (hw j).trans (Nat.le_add_left ..)
  cases and <;> simp only [Bool.false_eq_true, if_false, if_true,Test.holds,hl,hr]
  · constructor
    · rintro (h | h)
      · obtain ⟨z,hz,h⟩ := (ht v).1 h
        exact ⟨_,hb z (fun _ => 0) hz (fun _ => Nat.zero_le _),Or.inl h⟩
      · obtain ⟨w,hw,h⟩ := (hu v).1 h
        exact ⟨_,hb (fun _ => 0) w (fun _ => Nat.zero_le _) hw,Or.inr h⟩
    · rintro z (h | h)
      · exact Or.inl ((ht v).2 _ h)
      · exact Or.inr ((hu v).2 _ h)
  · constructor
    · rintro ⟨h,h'⟩
      obtain ⟨z,hz,h⟩ := (ht v).1 h
      obtain ⟨w,hw,h'⟩ := (hu v).1 h'
      exact ⟨_,hb z w hz hw,h,h'⟩
    · rintro z ⟨h,h'⟩
      exact ⟨(ht v).2 _ h,(hu v).2 _ h'⟩

theorem Rep.both {α : Type} {P Q : (α → ℕ) → Prop} (p : Rep P) (q : Rep Q) :
    Rep (fun v => P v ∧ Q v) := p.combine q true

theorem Rep.either {α : Type} {P Q : (α → ℕ) → Prop} (p : Rep P) (q : Rep Q) :
    Rep (fun v => P v ∨ Q v) := p.combine q false

def extend {α A : Type} (v : α → A) (a : A) : Option α → A := Option.elim' a v

@[simp] theorem extend_none {α A : Type} (v : α → A) (a : A) : extend v a none = a := rfl
@[simp] theorem extend_some {α A : Type} (v : α → A) (a : A) (i : α) : extend v a (some i) = v i := rfl

def NPol.lift {α : Type} (p : NPol α) : NPol (Option α) := p.sub fun i => .var (some i)

@[simp] theorem NPol.val_lift {α : Type} (p : NPol α) (v : α → ℕ) (a : ℕ) :
    p.lift.val (extend v a) = p.val v := by simp [NPol.lift, NPol.val,extend]

theorem Rep.bex {α : Type} {P : (Option α → ℕ) → Prop} (h : Rep P) (cap : NPol α) :
    Rep (fun v => ∃ a ≤ cap.val v, P (extend v a)) := by
  obtain ⟨β,fb,b,t,ht⟩ := h
  let L : Option α ⊕ β → NPol (α ⊕ Option β) :=
    Sum.elim (Option.elim' (.var (.inr none)) (fun i => .var (.inl i)))
      (fun j => .var (.inr (some j)))
  let B := b.sub (Option.elim' cap (fun i => .var i))
  refine ⟨Option β,inferInstance,B.plus cap,
    (Test.le (.var (.inr none)) (cap.sub (fun i => .var (.inl i)))).both (t.sub L),fun v => ?_⟩
  have hh (z : Option β → ℕ) : (t.sub L).holds (Sum.elim v z) ↔
      t.holds (Sum.elim (extend v (z none)) (fun j => z (some j))) := by
    rw [Test.holds_sub]
    apply iff_of_eq
    congr 1
    funext i
    rcases i with (_ | i) | j <;> rfl
  simp only [Test.holds,NPol.val,NPol.val_sub,Sum.elim_inr,Sum.elim_inl,hh]
  constructor
  · rintro ⟨a,ha,hp⟩
    obtain ⟨z,hz,hz'⟩ := (ht _).1 hp
    refine ⟨extend z a,?_,ha,hz'⟩
    rintro (_ | j)
    · exact ha.trans (Nat.le_add_left ..)
    · apply (hz j).trans
      apply le_trans _ (Nat.le_add_right (B.val v) _)
      rw [show B.val v = _ from NPol.val_sub _ _ _]
      apply b.mono
      rintro (_ | i)
      · exact ha
      · exact le_rfl
  · rintro z ⟨hc,hz⟩
    exact ⟨z none,hc,(ht _).2 _ hz⟩

theorem Rep.sub {α β : Type} {P : (α → ℕ) → Prop} (hp : Rep P) (s : α → NPol β) :
    Rep (fun v => P (fun i => (s i).val v)) := by
  obtain ⟨γ,fc,b,t,ht⟩ := hp
  let S : α ⊕ γ → NPol (β ⊕ γ) :=
    Sum.elim (fun i => (s i).sub fun j => .var (.inl j)) (fun j => .var (.inr j))
  refine ⟨γ,fc,b.sub s,t.sub S,fun v => ?_⟩
  have hh (z : γ → ℕ) : (t.sub S).holds (Sum.elim v z) ↔
      t.holds (Sum.elim (fun i => (s i).val v) z) := by
    rw [Test.holds_sub]
    apply iff_of_eq
    congr 1
    funext j
    cases j <;> simp [S,NPol.val]
  simpa only [hh,NPol.val_sub] using ht (fun i => (s i).val v)

def FunRep {α : Type} (f : (α → ℕ) → ℕ) : Prop :=
  (∃ b : NPol α, ∀ v, f v ≤ b.val v) ∧
  ∀ {β : Type} (s : α → NPol β) (y : NPol β),
    Rep (fun v => f (fun i => (s i).val v) = y.val v)

theorem NPol.rep {α : Type} (p : NPol α) : FunRep p.val :=
  ⟨⟨p,fun _ => le_rfl⟩,fun s y => (rep_test (.eq (p.sub s) y)).congr (by simp [Test.holds])⟩

theorem FunRep.sub {α β : Type} {f : (α → ℕ) → ℕ} (hf : FunRep f) (s : α → NPol β) :
    FunRep (fun v => f (fun i => (s i).val v)) := by
  obtain ⟨⟨b,hb⟩,h⟩ := hf
  refine ⟨⟨b.sub s,fun v => by simpa using hb (fun i => (s i).val v)⟩,fun t y => ?_⟩
  exact (h (fun i => (s i).sub t) y).congr (by simp)

theorem FunRep.bind {α : Type} {f : (α → ℕ) → ℕ} {g : (Option α → ℕ) → ℕ}
    (hf : FunRep f) (hg : FunRep g) : FunRep (fun v => g (extend v (f v))) := by
  obtain ⟨⟨b,hb⟩,F⟩ := hf
  obtain ⟨⟨c,hc⟩,G⟩ := hg
  refine ⟨⟨c.sub (Option.elim' b NPol.var),fun v => ?_⟩,fun s y => ?_⟩
  · rw [NPol.val_sub]
    exact (hc _).trans (c.mono (by rintro (_ | i); exact hb v; exact le_rfl))
  · let S := fun i => (s i).lift
    let T := Option.elim' (.var none) S
    apply (((F S (.var none)).both (G T y.lift)).bex (b.sub s)).congr
    intro v
    have eq (a : ℕ) : (fun i => (T i).val (extend v a)) = extend (fun i => (s i).val v) a := by
      funext i
      cases i <;> simp [T,S,NPol.val]
    simp only [eq,S,NPol.val_sub,NPol.val_lift,NPol.val,extend_none]
    exact ⟨fun ⟨a,_,he,h⟩ => he.symm ▸ h,fun h => ⟨_,hb _,rfl,h⟩⟩

theorem FunRep.bin {α : Type} {f g : (α → ℕ) → ℕ} (hf : FunRep f) (hg : FunRep g)
    {op : ℕ → ℕ → ℕ} (h : ∀ {δ : Type} (a b : NPol δ), FunRep (fun v => op (a.val v) (b.val v))) :
    FunRep (fun v => op (f v) (g v)) :=
  hf.bind ((hg.sub (fun i => .var (some i))).bind
    (h (.var (some none)) (.var none)))

theorem FunRep.un {α : Type} {f : (α → ℕ) → ℕ} (hf : FunRep f)
    {op : ℕ → ℕ} (h : ∀ {δ : Type} (a : NPol δ), FunRep (fun v => op (a.val v))) :
    FunRep (fun v => op (f v)) := hf.bind (h (.var none))

theorem pair_formula {α : Type} (a b : NPol α) : FunRep (fun v => Nat.pair (a.val v) (b.val v)) := by
  let K := a.plus b
  refine ⟨⟨((K.times K).plus K).plus K, fun v => pair_bound _ _ _
    (Nat.le_add_right ..) (Nat.le_add_left ..)⟩,fun s y => ?_⟩
  let A := a.sub s
  let B := b.sub s
  apply (rep_test ((Test.both (.lt A B) (.eq ((B.times B).plus A) y)).either
    (.both (.le B A) (.eq (((A.times A).plus A).plus B) y)))).congr
  intro v
  simp only [A,B,Test.holds,NPol.val,NPol.val_sub,Nat.pair]
  split <;> omega

theorem unpair_formula {α : Type} (a : NPol α) (left : Bool) :
    FunRep (fun v => if left then (a.val v).unpair.1 else (a.val v).unpair.2) := by
  have hl (n : ℕ) := Nat.left_le_pair n.unpair.1 n.unpair.2
  have hr (n : ℕ) := Nat.right_le_pair n.unpair.1 n.unpair.2
  simp only [Nat.pair_unpair] at hl hr
  refine ⟨⟨a,fun v => by cases left <;> simp [hl,hr]⟩,fun s y => ?_⟩
  let x := a.sub s
  have help (l r : NPol (Option _)) :
      Rep (fun v => Nat.pair (l.val v) (r.val v) = x.lift.val v) := by
    simpa [NPol.val] using (pair_formula l r).2 (fun i => NPol.var i) x.lift
  cases left
  · apply ((help (.var none) y.lift).bex x).congr
    intro v
    simp only [NPol.val_lift,NPol.val,extend_none,x,NPol.val_sub,Bool.false_eq_true,if_false]
    constructor
    · rintro ⟨k,hk,h⟩
      rw [← h,Nat.unpair_pair]
    · intro h
      refine ⟨_,hl _,?_⟩
      rw [← h,Nat.pair_unpair]
  · apply ((help y.lift (.var none)).bex x).congr
    intro v
    simp only [NPol.val_lift,NPol.val,extend_none,x,NPol.val_sub,if_true]
    constructor
    · rintro ⟨k,hk,h⟩
      rw [← h,Nat.unpair_pair]
    · intro h
      refine ⟨_,hr _,?_⟩
      rw [← h,Nat.pair_unpair]

theorem rem_formula {α : Type} (a b : NPol α) : FunRep (fun v => a.val v % b.val v) := by
  refine ⟨⟨a,fun v => Nat.mod_le _ _⟩,fun s y => ?_⟩
  let A := a.sub s
  let B := b.sub s
  let F := (Test.eq B (.num 0)).both (.eq A y)
  let G := (Test.lt y.lift B.lift).both (.eq ((B.lift.times (.var none)).plus y.lift) A.lift)
  apply ((rep_test F).either ((rep_test G).bex A)).congr
  intro v
  simp only [F,G,A,B,Test.holds,NPol.val,NPol.val_lift,NPol.val_sub,extend_none]
  constructor
  · rintro (⟨hz,h⟩ | ⟨q,hq,hl,he⟩)
    · simpa [hz] using h
    · rw [← he,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hl]
  · intro he
    rw [← he]
    by_cases hz : b.val (fun i => (s i).val v) = 0
    · exact Or.inl ⟨hz,by simp [hz]⟩
    · exact Or.inr ⟨_,Nat.div_le_self _ _,Nat.mod_lt _ (Nat.pos_of_ne_zero hz),
        by rw [Nat.add_comm,Nat.mod_add_div]⟩

theorem cond_formula {α : Type} (a b y n : NPol α) :
    FunRep (fun v => if a.val v ≤ b.val v then y.val v else n.val v) := by
  refine ⟨⟨y.plus n,fun v => ?_⟩,fun s z => ?_⟩
  · change (if _ then _ else _) ≤ _
    split
    · exact Nat.le_add_right .. 
    · exact Nat.le_add_left ..
  · apply (rep_test ((Test.both (.le (a.sub s) (b.sub s)) (.eq (y.sub s) z)).either
      (.both (.lt (b.sub s) (a.sub s)) (.eq (n.sub s) z)))).congr
    intro v
    simp only [Test.holds,NPol.val_sub]
    split <;> omega

theorem Expr.funRep {α : Type} (e : Expr) {f : (α → ℕ) → ℕ} (h : FunRep f) :
    FunRep (fun v => e.val (f v)) := by
  induction e generalizing α with
  | input => exact h
  | num k => exact (NPol.num k).rep
  | plus _ _ hf hg => exact (hf h).bin (hg h) (fun a b => (a.plus b).rep)
  | times _ _ hf hg => exact (hf h).bin (hg h) (fun a b => (a.times b).rep)
  | rem _ _ hf hg => exact (hf h).bin (hg h) rem_formula
  | pair _ _ hf hg => exact (hf h).bin (hg h) pair_formula
  | fst _ hf => exact (hf h).un (op := fun n => n.unpair.1) (fun a => unpair_formula a true)
  | snd _ hf => exact (hf h).un (op := fun n => n.unpair.2) (fun a => unpair_formula a false)
  | comp _ _ hf hg => exact hf (hg h)
  | cond a b y n ha hb hy hn =>
    let S {δ : Type} (i : δ) : NPol (Option δ) := .var (some i)
    exact (ha h).bind (((hb h).sub S).bind ((((hy h).sub S).sub S).bind
      (((((hn h).sub S).sub S).sub S).bind (cond_formula (.var (some (some (some none))))
        (.var (some (some none))) (.var (some none)) (.var none)))))

theorem halt_normal :
    ∃ (β : Type) (_ : Fintype β) (B : NPol Bool) (t : Test (Bool ⊕ β)),
      ∀ k, halt k ↔ ∃ a : ℕ, ¬ ∃ z, t.holds (Sum.elim (fun i => if i then a else k) z) ∧
        ∀ j, z j ≤ B.val (fun i => if i then a else k) := by
  obtain ⟨b,t,ht⟩ := cert_halt
  let code (v : Bool → ℕ) := Nat.pair (v false) (v true)
  have hc : FunRep code := pair_formula (.var false) (.var true)
  obtain ⟨cap,hcap⟩ := (b.funRep hc).1
  let invalid := Expr.cond Expr.right (b.comp Expr.left)
    (.cond t (.num 0) (.num 0) (.num 1)) (.num 0)
  have hidx : FunRep (fun v : Option Bool → ℕ => Nat.pair (code (fun i => v (some i))) (v none)) :=
    (hc.sub (fun i => .var (some i))).bin (NPol.var none).rep pair_formula
  have hh := (invalid.funRep hidx).2 (fun i => NPol.var i) (.num 1)
  obtain ⟨β,fb,B,T,hT⟩ := hh.bex cap
  refine ⟨β,fb,B,T,fun k => ?_⟩
  rw [ht]
  apply exists_congr
  intro a
  let v : Bool → ℕ := fun i => if i then a else k
  have H := hT v
  have cv : code v = Nat.pair k a := rfl
  change (∀ i ≤ b.val (Nat.pair k a), t.val (Nat.pair (Nat.pair k a) i) = 0) ↔ _
  constructor
  · rintro hv ⟨z,hz,_⟩
    obtain ⟨i,hi,he⟩ := H.2 z hz
    change invalid.val (Nat.pair (code v) i) = 1 at he
    simp only [cv,invalid,Expr.left,Expr.right,Expr.val,Nat.unpair_pair] at he
    split at he
    · rename_i hi'
      simp [hv i hi'] at he
    · contradiction
  · intro hn i hi
    by_contra hbad
    have Hbad : invalid.val (Nat.pair (code v) i) = 1 := by
      simp [cv,invalid,Expr.val,Expr.left,Expr.right,hi,hbad]
    obtain ⟨z,hb,hz⟩ := H.1 ⟨i,hi.trans (hcap v),Hbad⟩
    exact hn ⟨z,hz,hb⟩

end MoTrace

namespace MoTrace

inductive RP {α : Type} : ((α → ℝ) → ℝ) → Prop
  | num (z : ℤ) : RP (fun _ => (z : ℝ))
  | var (i : α) : RP (fun x => x i)
  | add {f g} : RP f → RP g → RP (fun x => f x + g x)
  | sub {f g} : RP f → RP g → RP (fun x => f x - g x)
  | mul {f g} : RP f → RP g → RP (fun x => f x * g x)

theorem RP.one {α : Type} : RP (fun _ : α → ℝ => (1 : ℝ)) := by simpa using (@RP.num α 1)
theorem RP.zero {α : Type} : RP (fun _ : α → ℝ => (0 : ℝ)) := by simpa using (@RP.num α 0)
theorem RP.two {α : Type} : RP (fun _ : α → ℝ => (2 : ℝ)) := by simpa using (@RP.num α 2)

theorem RP.bind {α δ : Type} {f : (α → ℝ) → ℝ} (h : RP f) {g : α → (δ → ℝ) → ℝ}
    (hg : ∀ i, RP (g i)) : RP (fun v => f (fun i => g i v)) := by
  induction h with
  | num k => exact RP.num k
  | var i => exact hg i
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | sub _ _ h₁ h₂ => exact h₁.sub h₂
  | mul _ _ h₁ h₂ => exact h₁.mul h₂

theorem RP.rename {α δ : Type} {f : (α → ℝ) → ℝ} (h : RP f) (j : α → δ) :
    RP (fun v => f (v ∘ j)) := h.bind (fun i => RP.var (j i))

theorem RP.cont {α : Type} {f : (α → ℝ) → ℝ} (h : RP f) : Continuous f := by
  induction h <;> fun_prop

inductive OP {α : Type} : ((α → ℝ) → Prop) → Prop
  | lt {f g} : RP f → RP g → OP (fun v => f v < g v)
  | both {p q} : OP p → OP q → OP (fun v => p v ∧ q v)
  | either {p q} : OP p → OP q → OP (fun v => p v ∨ q v)

theorem OP.congr {α : Type} {p q : (α → ℝ) → Prop} (hp : OP p) (h : ∀ v, p v ↔ q v) :
    OP q := (funext fun v => propext (h v)) ▸ hp

theorem OP.all {α β : Type} [Fintype β] {p : β → (α → ℝ) → Prop} (hp : ∀ i, OP (p i)) :
    OP (fun v => ∀ i, p i v) := by
  classical
  have H (s : Finset β) : OP (fun v => ∀ i ∈ s, p i v) := by
    induction s using Finset.induction_on with
    | empty => exact (OP.lt RP.zero RP.one).congr (by simp)
    | insert i s hi ih => exact ((hp i).both ih).congr (by simp)
  exact (H Finset.univ).congr (by simp)

theorem OP.ex {α β : Type} [Fintype β] {p : β → (α → ℝ) → Prop} (hp : ∀ i, OP (p i)) :
    OP (fun v => ∃ i, p i v) := by
  classical
  have H (s : Finset β) : OP (fun v => ∃ i ∈ s, p i v) := by
    induction s using Finset.induction_on with
    | empty => exact (OP.lt RP.zero RP.zero).congr (by simp)
    | insert i s hi ih => exact ((hp i).either ih).congr (by simp)
  exact (H Finset.univ).congr (by simp)

def NPol.hi {α : Type} : NPol α → (α → ℝ) → ℝ
  | .num k, _ => k
  | .var i, v => v i
  | .plus p q, v => p.hi v + q.hi v
  | .times p q, v => p.hi v * q.hi v

-- Lower and upper polynomial evaluations enclose the value at a nearby integer tuple.
def NPol.lo {α : Type} : NPol α → (α → ℝ) → ℝ → ℝ
  | .num k, _, _ => k
  | .var i, v, r => v i - r
  | .plus p q, v, r => p.lo v r + q.lo v r
  | .times p q, v, r => p.lo v r * q.hi v + p.hi v * q.lo v r - p.hi v * q.hi v

theorem NPol.poly_hi {α δ : Type} (p : NPol α) {v : α → (δ → ℝ) → ℝ} (hv : ∀ i, RP (v i)) :
    RP (fun x => p.hi (fun i => v i x)) := by
  induction p with
  | num k => simpa [NPol.hi] using (@RP.num δ (k : ℤ))
  | var i => exact hv i
  | plus _ _ hp hq => exact hp.add hq
  | times _ _ hp hq => exact hp.mul hq

theorem NPol.poly_lo {α δ : Type} (p : NPol α) {v : α → (δ → ℝ) → ℝ} (hv : ∀ i, RP (v i))
    {r : (δ → ℝ) → ℝ} (hr : RP r) : RP (fun x => p.lo (fun i => v i x) (r x)) := by
  induction p with
  | num k => simpa [NPol.lo] using (@RP.num δ (k : ℤ))
  | var i => exact (hv i).sub hr
  | plus _ _ hp hq => exact hp.add hq
  | times p q hp hq =>
    exact ((hp.mul (q.poly_hi hv)).add ((p.poly_hi hv).mul hq)).sub
      ((p.poly_hi hv).mul (q.poly_hi hv))

theorem NPol.hi_nat {α : Type} (p : NPol α) (z : α → ℕ) :
    p.hi (fun i => (z i : ℝ)) = (p.val z : ℝ) := by
  induction p <;> simp_all [NPol.hi,NPol.val]

theorem NPol.lo_zero {α : Type} (p : NPol α) (x : α → ℝ) : p.lo x 0 = p.hi x := by
  induction p <;> simp_all [NPol.lo,NPol.hi]

theorem NPol.encloses {α : Type} (p : NPol α) (z : α → ℕ) (x : α → ℝ) (r : ℝ)
    (h : ∀ i, (z i : ℝ) ≤ x i ∧ x i ≤ z i + r) :
    p.lo x r ≤ (p.val z : ℝ) ∧ (p.val z : ℝ) ≤ p.hi x := by
  induction p with
  | num => exact ⟨le_rfl,le_rfl⟩
  | var i => exact ⟨by change x i - r ≤ (z i : ℝ); linarith [(h i).2],(h i).1⟩
  | plus p q hp hq =>
    simp only [NPol.lo,NPol.hi,NPol.val,Nat.cast_add]
    exact ⟨add_le_add hp.1 hq.1,add_le_add hp.2 hq.2⟩
  | times p q hp hq =>
    simp only [NPol.lo,NPol.hi,NPol.val,Nat.cast_mul]
    have hp0 := (Nat.cast_nonneg (α := ℝ) (p.val z)).trans hp.2
    have hq0 := (Nat.cast_nonneg (α := ℝ) (q.val z)).trans hq.2
    refine ⟨?_,mul_le_mul hp.2 hq.2 (Nat.cast_nonneg _) hp0⟩
    nlinarith [mul_le_mul_of_nonneg_right hp.1 hq0, mul_le_mul_of_nonneg_left hq.1 hp0,
      mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hq.2)]

def Test.interp {α : Type} (le : NPol α → NPol α → Prop) : Test α → Prop
  | .eq p q => le p q ∧ le q p
  | .le p q => le p q
  | .lt p q => le (p.plus (.num 1)) q
  | .both p q => p.interp le ∧ q.interp le
  | .either p q => p.interp le ∨ q.interp le

theorem Test.interp_nat {α : Type} (t : Test α) (v : α → ℕ) :
    t.interp (fun p q => p.val v ≤ q.val v) ↔ t.holds v := by
  induction t with
  | eq p q => exact le_antisymm_iff.symm
  | le p q => rfl
  | lt p q => exact Nat.lt_iff_add_one_le.symm
  | both _ _ hp hq => exact and_congr hp hq
  | either _ _ hp hq => exact or_congr hp hq

theorem Test.interp_imp {α : Type} (t : Test α) {f g : NPol α → NPol α → Prop}
    (h : ∀ p q, f p q → g p q) : t.interp f → t.interp g := by
  induction t <;> simp only [Test.interp] <;> grind

def Test.relax {α : Type} (t : Test α) (x : α → ℝ) (r : ℝ) :=
  t.interp fun p q => 2 * p.lo x r < 2 * q.hi x + 1

def Test.weak {α : Type} (t : Test α) (x : α → ℝ) (r : ℝ) :=
  t.interp fun p q => 2 * p.lo x r ≤ 2 * q.hi x + 1

theorem Test.relax_weak {α : Type} (t : Test α) (x : α → ℝ) (r : ℝ) :
    t.relax x r → t.weak x r := t.interp_imp (fun _ _ h => le_of_lt h)

theorem Test.relax_mem {α : Type} (t : Test α) (z : α → ℕ) (x : α → ℝ) (r : ℝ)
    (h : ∀ i, (z i : ℝ) ≤ x i ∧ x i ≤ z i + r) (ht : t.holds z) : t.relax x r := by
  apply t.interp_imp (f := fun p q => p.val z ≤ q.val z) _ ((t.interp_nat z).mpr ht)
  intro p q hpq
  have he : (p.val z : ℝ) ≤ q.val z := by exact_mod_cast hpq
  linarith [(p.encloses z x r h).1,(q.encloses z x r h).2]

theorem Test.weak_nat {α : Type} (t : Test α) (z : α → ℕ) (ht : t.weak (fun i => (z i : ℝ)) 0) :
    t.holds z := by
  apply (t.interp_nat z).mp (t.interp_imp _ ht)
  intro p q h
  change 2 * p.lo _ 0 ≤ 2 * q.hi _ + 1 at h
  rw [NPol.lo_zero,NPol.hi_nat,NPol.hi_nat] at h
  have h' : 2 * p.val z ≤ 2 * q.val z + 1 := by exact_mod_cast h
  omega

theorem Test.relax_op {α δ : Type} (t : Test α) {v : α → (δ → ℝ) → ℝ} (hv : ∀ i, RP (v i))
    {r : (δ → ℝ) → ℝ} (hr : RP r) : OP (fun x => t.relax (fun i => v i x) (r x)) := by
  have H (p q : NPol α) := OP.lt (RP.two.mul (p.poly_lo hv hr)) ((RP.two.mul (q.poly_hi hv)).add RP.one)
  induction t with
  | eq p q => exact (H p q).both (H q p)
  | le p q => exact H p q
  | lt p q => exact H _ q
  | both _ _ hp hq => exact hp.both hq
  | either _ _ hp hq => exact hp.either hq

theorem Test.weak_closed {α δ : Type} (t : Test α) {v : α → (δ → ℝ) → ℝ} (hv : ∀ i, RP (v i))
    {r : (δ → ℝ) → ℝ} (hr : RP r) : IsClosed {x | t.weak (fun i => v i x) (r x)} := by
  have H (p q : NPol α) := isClosed_le (RP.two.mul (p.poly_lo hv hr)).cont
    ((RP.two.mul (q.poly_hi hv)).add RP.one).cont
  induction t with
  | eq p q => exact (H p q).inter (H q p)
  | le p q => exact H p q
  | lt p q => exact H _ q
  | both _ _ hp hq => exact hp.inter hq
  | either _ _ hp hq => exact hp.union hq

end MoTrace

namespace MoTrace

def Basic {α : Type} (P : (α → ℝ) → Prop) : Prop :=
  ∃ (β γ : Type) (_ : Fintype β) (_ : Fintype γ) (p : γ → ((α ⊕ β) → ℝ) → ℝ),
    (∀ i, RP (p i)) ∧ ∀ (x : α → ℝ) (w : β → ℝ), P x ↔ ∃ z : β → ℤ, ∀ i,
      0 < p i (Sum.elim x (fun j => w j + (z j : ℝ)))

-- Two freely translated coordinates supply the squared weights for each disjunction.
theorem OP.basic {α : Type} {P : (α → ℝ) → Prop} (hp : OP P) : Basic P := by
  induction hp with
  | @lt f g hf hg =>
    refine ⟨Empty,Unit,inferInstance,inferInstance,fun _ v => g (fun i => v (.inl i)) -
      f (fun i => v (.inl i)),fun _ => (hg.rename (Sum.inl : α → α ⊕ Empty)).sub
      (hf.rename (Sum.inl : α → α ⊕ Empty)),fun x w => ?_⟩
    exact ⟨fun h => ⟨Empty.elim,fun _ => sub_pos.mpr h⟩,fun ⟨_,h⟩ => sub_pos.mp (h ())⟩
  | both _ _ ha hb =>
    obtain ⟨A,I,fa,fi,p,hp,h⟩ := ha
    obtain ⟨B,J,fb,fj,q,hq,k⟩ := hb
    let l : α ⊕ A → α ⊕ (A ⊕ B) := Sum.map id Sum.inl
    let r : α ⊕ B → α ⊕ (A ⊕ B) := Sum.map id Sum.inr
    let F : I ⊕ J → ((α ⊕ (A ⊕ B)) → ℝ) → ℝ :=
      Sum.elim (fun i v => p i (v ∘ l)) (fun j v => q j (v ∘ r))
    refine ⟨A ⊕ B,I ⊕ J,inferInstance,inferInstance,F,?_,fun x w => ?_⟩
    · rintro (i | j)
      · exact (hp i).bind fun i => RP.var (l i)
      · exact (hq j).bind fun j => RP.var (r j)
    · have hl (z : A ⊕ B → ℤ) :
          (Sum.elim x (fun j => w j + (z j : ℝ))) ∘ l =
          Sum.elim x (fun j => w (.inl j) + (z (.inl j) : ℝ)) := by funext a; cases a <;> rfl
      have hr (z : A ⊕ B → ℤ) :
          (Sum.elim x (fun j => w j + (z j : ℝ))) ∘ r =
          Sum.elim x (fun j => w (.inr j) + (z (.inr j) : ℝ)) := by funext a; cases a <;> rfl
      constructor
      · rintro ⟨h₁,h₂⟩
        obtain ⟨u,hu⟩ := (h x (fun j => w (.inl j))).mp h₁
        obtain ⟨v,hv⟩ := (k x (fun j => w (.inr j))).mp h₂
        refine ⟨Sum.elim u v,?_⟩
        rintro (i | j)
        · simpa only [F,Sum.elim_inl,hl] using hu i
        · simpa only [F,Sum.elim_inr,hr] using hv j
      · rintro ⟨z,hz⟩
        exact ⟨(h x _).mpr ⟨_,fun i => by simpa only [F,Sum.elim_inl,hl] using hz (.inl i)⟩,
          (k x _).mpr ⟨_,fun j => by simpa only [F,Sum.elim_inr,hr] using hz (.inr j)⟩⟩
  | either _ _ ha hb =>
    classical
    obtain ⟨A,I,fa,fi,p,hp,h⟩ := ha
    obtain ⟨B,J,fb,fj,q,hq,k⟩ := hb
    let D := A ⊕ (B ⊕ ((I × J) × Bool))
    let l : α ⊕ A → α ⊕ D := Sum.map id Sum.inl
    let r : α ⊕ B → α ⊕ D := Sum.map id (fun j => Sum.inr (Sum.inl j))
    let c (a : I × J) (b : Bool) : D := Sum.inr (Sum.inr (a,b))
    let F (a : I × J) (v : (α ⊕ D) → ℝ) :=
      p a.1 (v ∘ l) * (v (.inr (c a false)) * v (.inr (c a false))) +
      q a.2 (v ∘ r) * (v (.inr (c a true)) * v (.inr (c a true)))
    have rp (a : I × J) : RP (F a) :=
      (((hp _).rename l).mul ((RP.var _).mul (RP.var _))).add
      (((hq _).rename r).mul ((RP.var _).mul (RP.var _)))
    refine ⟨D,I × J,inferInstance,inferInstance,F,rp,fun x w => ?_⟩
    let U (u : A → ℤ) (i : I) := p i (Sum.elim x (fun j => w (.inl j) + (u j : ℝ)))
    let V (v : B → ℤ) (j : J) := q j (Sum.elim x (fun j => w (.inr (.inl j)) + (v j : ℝ)))
    have H (z : D → ℤ) (a : I × J) : F a (Sum.elim x (fun j => w j + (z j : ℝ))) =
        U (fun j => z (.inl j)) a.1 * (w (c a false) + (z (c a false) : ℝ)) ^ 2 +
        V (fun j => z (.inr (.inl j))) a.2 * (w (c a true) + (z (c a true) : ℝ)) ^ 2 := by
      have hl : (Sum.elim x (fun j => w j + (z j : ℝ))) ∘ l =
          Sum.elim x (fun j => w (.inl j) + (z (.inl j) : ℝ)) := by funext a; cases a <;> rfl
      have hr : (Sum.elim x (fun j => w j + (z j : ℝ))) ∘ r =
          Sum.elim x (fun j => w (.inr (.inl j)) + (z (.inr (.inl j)) : ℝ)) := by funext a; cases a <;> rfl
      simp only [F,U,V,hl,hr,pow_two,Sum.elim_inr]
    constructor
    · intro hor
      have huv : ∃ u v, ∀ a : I × J, 0 < U u a.1 ∨ 0 < V v a.2 := by
        rcases hor with h₁ | h₂
        · obtain ⟨u,hu⟩ := (h x _).mp h₁
          exact ⟨u,0,fun a => Or.inl (hu a.1)⟩
        · obtain ⟨v,hv⟩ := (k x _).mp h₂
          exact ⟨0,v,fun a => Or.inr (hv a.2)⟩
      obtain ⟨u,v,huv⟩ := huv
      have hcone (a : I × J) := (mo101044_positive_cone _ _ (w (c a false)) (w (c a true))).mpr (huv a)
      choose s t hst using hcone
      let z : D → ℤ := Sum.elim u (Sum.elim v (fun a => if a.2 then t a.1 else s a.1))
      exact ⟨z,fun a => by rw [H]; exact hst a⟩
    · rintro ⟨z,hz⟩
      have hor (i : I) (j : J) : 0 < U (fun a => z (.inl a)) i ∨
          0 < V (fun a => z (.inr (.inl a))) j := by
        apply (mo101044_positive_cone _ _ _ _).mp
        exact ⟨_,_,H z (i,j) ▸ hz (i,j)⟩
      by_cases hl : ∀ i, 0 < U (fun a => z (.inl a)) i
      · exact Or.inl ((h x _).mpr ⟨_,hl⟩)
      · push Not at hl
        obtain ⟨i,hi⟩ := hl
        exact Or.inr ((k x _).mpr ⟨_,fun j => (hor i j).resolve_left (not_lt.mpr hi)⟩)

end MoTrace

namespace MoTrace

abbrev Dim (β : Type) := Option (Option (Option β))
abbrev rad {β : Type} : Dim β := none
abbrev tag {β : Type} : Dim β := some none
abbrev digit {β : Type} (i : Option β) : Dim β := some (some i)

def inputs {A : Type} (k a : A) (i : Bool) := if i then a else k

def dataAt {β : Type} (k : ℝ) (x : Dim β → ℝ) : Bool ⊕ β → ℝ :=
  Sum.elim (inputs k (x (digit none))) (fun j => x (digit (some j)))

-- The tag selects an integer label by a reciprocal interval. The radius controls rounding.
def domain {β : Type} (B : NPol Bool) (t : Test (Bool ⊕ β)) (k : ℝ) (x : Dim β → ℝ) : Prop :=
  (0 < x rad ∧ x rad < 1) ∧
  ((1 < 4 * x rad ∨ ∃ i, x rad < x (digit i) ∧ x (digit i) < 1) ∨
    ((0 < x tag ∧ x tag < 1) ∧ 0 < x (digit none) ∧
    (2 * x (digit none) + 1) * x tag < 2 ∧ 1 < (x (digit none) + 2) * x tag ∧
    (∀ j, 0 < x (digit (some j)) ∧ 2 * x (digit (some j)) <
      2 * B.hi (inputs k (x (digit none))) + 1) ∧ t.relax (dataAt k x) (x rad)))

theorem domain_op {β : Type} [Fintype β] (B : NPol Bool) (t : Test (Bool ⊕ β)) :
    OP (fun v : Option (Dim β) → ℝ => domain B t (v none) (fun i => v (some i))) := by
  let V (i : Dim β) := @RP.var (Option (Dim β)) (some i)
  have inp (i : Bool) : RP (fun v : Option (Dim β) → ℝ =>
      inputs (v none) (v (some (digit none))) i) := by
    cases i
    · exact RP.var none
    · exact V (digit none)
  have dat (i : Bool ⊕ β) : RP (fun v : Option (Dim β) → ℝ =>
      dataAt (v none) (fun j => v (some j)) i) := by
    cases i with
    | inl i => exact inp i
    | inr j => exact V (digit (some j))
  have four : RP (fun _ : Option (Dim β) → ℝ => (4 : ℝ)) := by simpa using (@RP.num (Option (Dim β)) 4)
  apply OP.both ((OP.lt RP.zero (V rad)).both (OP.lt (V rad) RP.one))
  apply OP.either
  · exact (OP.lt RP.one (four.mul (V rad))).either (OP.ex (fun i =>
      (OP.lt (V rad) (V (digit i))).both (OP.lt (V (digit i)) RP.one)))
  · apply OP.both ((OP.lt RP.zero (V tag)).both (OP.lt (V tag) RP.one))
    apply OP.both (OP.lt RP.zero (V (digit none)))
    apply OP.both (OP.lt (((RP.two.mul (V (digit none))).add RP.one).mul (V tag)) RP.two)
    apply OP.both (OP.lt RP.one (((V (digit none)).add RP.two).mul (V tag)))
    exact (OP.all (fun j => (OP.lt RP.zero (V (digit (some j)))).both
      (OP.lt (RP.two.mul (V (digit (some j)))) ((RP.two.mul (B.poly_hi inp)).add RP.one)))).both
      (t.relax_op dat (V rad))

def inside {α : Type} (w : α → ℝ) := ∀ i, 0 < w i ∧ w i < 1

def shifted {α : Type} (w : α → ℝ) (z : α → ℤ) := fun i => w i + (z i : ℝ)

theorem choose_label (y s : ℝ) (hy : 0 < y ∧ y < 1) (hs : 0 ≤ s ∧ s ≤ 1/4) :
    ∃ a : ℕ, (2*(s+a)+1)*y < 2 ∧ 1 < (s+a+2)*y := by
  let m := ⌊1/y⌋₊
  have inv : 1 < 1/y := (lt_div_iff₀ hy.1).mpr (by linarith [hy.2])
  have hm : 1 ≤ m := (Nat.le_floor (by simpa using inv.le))
  have hlo : (m : ℝ) ≤ 1/y := Nat.floor_le (by positivity)
  have hhi : 1/y < (m : ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨m-1,?_⟩
  rw [Nat.cast_sub hm, Nat.cast_one]
  have h₁ : s + (m - 1 : ℝ) + 1/2 < 1/y := by linarith [hs.2]
  have h₂ : 1/y < s + (m - 1 : ℝ) + 2 := by linarith [hs.1]
  constructor
  · nlinarith [(lt_div_iff₀ hy.1).mp h₁]
  · exact (div_lt_iff₀ hy.1).mp h₂

theorem domain_full {β : Type} (B : NPol Bool) (t : Test (Bool ⊕ β)) (k : ℕ)
    (hbad : ∀ a : ℕ, ∃ z, t.holds (Sum.elim (inputs k a) z) ∧ ∀ j, z j ≤ B.val (inputs k a))
    (w : Dim β → ℝ) (hw : inside w) : ∃ Z, domain B t k (shifted w Z) := by
  classical
  by_cases h : 1 < 4 * w rad ∨ ∃ i, w rad < w (digit i) ∧ w (digit i) < 1
  · refine ⟨0,?_⟩
    have hz : shifted w 0 = w := by ext i; simp [shifted]
    rw [hz]
    exact ⟨hw _,Or.inl h⟩
  have hr : w rad ≤ 1/4 := by
    have := le_of_not_gt (fun h₁ => h (Or.inl h₁))
    linarith
  have hd (i : Option β) : w (digit i) ≤ w rad :=
    le_of_not_gt (fun hh => h (Or.inr ⟨i,hh,(hw _).2⟩))
  obtain ⟨a,ha,ha'⟩ := choose_label (w tag) (w (digit none)) (hw _) ⟨(hw _).1.le,(hd _).trans hr⟩
  obtain ⟨z,ht,hz⟩ := hbad a
  let Z : Dim β → ℤ := extend (extend (extend (fun i => (z i : ℤ)) (a : ℤ)) 0) 0
  let x := shifted w Z
  have xr : x rad = w rad := by simp [x,shifted,Z,rad]
  have xy : x tag = w tag := by simp [x,shifted,Z,tag]
  have xa : x (digit none) = w (digit none) + a := by simp [x,shifted,Z,digit]
  have xz (j : β) : x (digit (some j)) = w (digit (some j)) + z j := by simp [x,shifted,Z,digit]
  have henc (j : Bool ⊕ β) : ((Sum.elim (inputs k a) z j : ℕ) : ℝ) ≤ dataAt k x j ∧
      dataAt k x j ≤ (Sum.elim (inputs k a) z j : ℕ) + w rad := by
    rcases j with (_ | _) | j
    · exact ⟨le_rfl,by change (k : ℝ) ≤ k + w rad; linarith [(hw rad).1]⟩
    · change (a : ℝ) ≤ x (digit none) ∧ x (digit none) ≤ a + w rad
      rw [xa]
      constructor <;> linarith [(hw (digit none)).1,hd none]
    · change (z j : ℝ) ≤ x (digit (some j)) ∧ x (digit (some j)) ≤ z j + w rad
      rw [xz]
      constructor <;> linarith [(hw (digit (some j))).1,hd (some j)]
  have hb := (B.encloses (inputs k a) (inputs (k : ℝ) (x (digit none))) (w rad)
    (fun i => henc (.inl i))).2
  refine ⟨Z,show domain B t k x from ⟨xr ▸ hw rad,Or.inr ⟨xy ▸ hw tag,?_,?_,?_,?_,?_⟩⟩⟩
  · rw [xa]; exact add_pos_of_pos_of_nonneg (hw _).1 (Nat.cast_nonneg _)
  · rwa [xa,xy]
  · rwa [xa,xy]
  · intro j
    rw [xz]
    have hj : (z j : ℝ) ≤ B.val (inputs k a) := by exact_mod_cast hz j
    constructor
    · linarith [(hw (digit (some j))).1,Nat.cast_nonneg (α := ℝ) (z j)]
    · linarith [hd (some j)]
  · rw [xr]
    exact t.relax_mem _ _ _ henc ht

end MoTrace

namespace MoTrace

theorem NPol.hi_mono {α : Type} (p : NPol α) {v w : α → ℝ} (h₀ : ∀ i, 0 ≤ v i)
    (h : ∀ i, v i ≤ w i) : 0 ≤ p.hi v ∧ p.hi v ≤ p.hi w := by
  induction p with
  | num k => exact ⟨Nat.cast_nonneg _,le_rfl⟩
  | var i => exact ⟨h₀ i,h i⟩
  | plus _ _ hp hq => exact ⟨add_nonneg hp.1 hq.1,add_le_add hp.2 hq.2⟩
  | times _ _ hp hq => exact ⟨mul_nonneg hp.1 hq.1,mul_le_mul hp.2 hq.2 hq.1 (hp.1.trans hp.2)⟩

abbrev Off (β : Type) := Option (Option β)

def perturb {β : Type} (k a : ℕ) (z : β → ℕ) (s : Off β → ℝ) : Bool ⊕ β → ℝ :=
  Sum.elim (inputs (k : ℝ) (s (some none) + a)) (fun j => s (some (some j)) + z j)

def closureTest {β : Type} (B : NPol Bool) (t : Test (Bool ⊕ β)) (k a : ℕ)
    (z : β → ℕ) (s : Off β → ℝ) : Prop :=
  t.weak (perturb k a z s) (s none) ∧ ∀ j, 2 * (s (some (some j)) + z j) ≤
    2 * B.hi (inputs (k : ℝ) (s (some none) + a)) + 1

theorem closureTest_closed {β : Type} (B : NPol Bool) (t : Test (Bool ⊕ β)) (k a : ℕ) (z : β → ℕ) :
    IsClosed {s | closureTest B t k a z s} := by
  have cn (n : ℕ) : RP (fun _ : Off β → ℝ => (n : ℝ)) := by simpa using (@RP.num (Off β) (n : ℤ))
  have inp (i : Bool) : RP (fun s : Off β → ℝ => inputs (k : ℝ) (s (some none) + a) i) := by
    cases i
    · exact cn k
    · exact (RP.var _).add (cn a)
  have dat (i : Bool ⊕ β) : RP (fun s : Off β → ℝ => perturb k a z s i) := by
    cases i with
    | inl i => exact inp i
    | inr j => exact (RP.var _).add (cn (z j))
  apply (t.weak_closed dat (RP.var none)).inter
  change IsClosed {s : Off β → ℝ | ∀ j, 2 * (s (some (some j)) + z j) ≤
    2 * B.hi (inputs (k : ℝ) (s (some none) + a)) + 1}
  rw [Set.ofPred_forall]
  exact isClosed_iInter (fun j => isClosed_le (RP.two.mul ((RP.var _).add (cn (z j)))).cont
    ((RP.two.mul (B.poly_hi inp)).add RP.one).cont)

theorem closureTest_zero {β : Type} (B : NPol Bool) (t : Test (Bool ⊕ β)) (k a : ℕ)
    (z : β → ℕ) (h : closureTest B t k a z 0) :
    t.holds (Sum.elim (inputs k a) z) ∧ ∀ j, z j ≤ B.val (inputs k a) := by
  obtain ⟨ht,hb⟩ := h
  have eq : perturb k a z 0 = (fun i => ((Sum.elim (inputs k a) z i : ℕ) : ℝ)) := by
    funext i
    rcases i with (_ | _) | j <;> simp [perturb,inputs]
  rw [eq] at ht
  refine ⟨t.weak_nat _ ht,fun j => ?_⟩
  have he : inputs (k : ℝ) ((0 : Off β → ℝ) (some none) + a) = fun i => ((inputs k a i : ℕ) : ℝ) := by
    funext i
    cases i <;> simp [inputs]
  specialize hb j
  rw [he,NPol.hi_nat] at hb
  simp only [Pi.zero_apply,zero_add] at hb
  have hj : 2 * z j ≤ 2 * B.val (inputs k a) + 1 := by exact_mod_cast hb
  omega

theorem fixed_label (a : ℕ) (z : ℤ) (w y : ℝ) (hw : 0 < w ∧ w < 1/4) (hy : 0 < y)
    (hl : 1/((a : ℝ)+3/2) < y) (hu : y < 1/((a : ℝ)+5/4))
    (h₁ : (2*(w+z)+1)*y < 2) (h₂ : 1 < (w+z+2)*y) : z = a := by
  have hL := (div_lt_iff₀ (show 0 < (a : ℝ)+3/2 by positivity)).mp hl
  have hU := (lt_div_iff₀ (show 0 < (a : ℝ)+5/4 by positivity)).mp hu
  rcases lt_trichotomy z (a : ℤ) with hz | hz | hz
  · have hh : z + 1 ≤ (a : ℤ) := by omega
    have H : (z : ℝ)+1 ≤ a := by exact_mod_cast hh
    have hv : w+z+2 ≤ (a : ℝ)+5/4 := by linarith [hw.2]
    nlinarith [mul_le_mul_of_nonneg_right hv hy.le]
  · exact hz
  · have hh : (a : ℤ)+1 ≤ z := by omega
    have H : (a : ℝ)+1 ≤ z := by exact_mod_cast hh
    have hv : (a : ℝ)+3/2 ≤ w+z+1/2 := by linarith [hw.1]
    nlinarith [mul_le_mul_of_nonneg_right hv hy.le]

def Gap {α : Type} (P : (α → ℝ) → Prop) : Prop :=
  ∃ l u : α → ℝ, (∀ i, 0 ≤ l i ∧ l i < u i ∧ u i ≤ 1) ∧
    ∀ w, (∀ i, l i < w i ∧ w i < u i) → ∀ z, ¬P (shifted w z)

-- Near a valid label only finitely many bounded challenges can occur.
-- Their closed tests all fail at zero offset and hence on a common neighborhood.
theorem domain_gap {β : Type} [Fintype β] (B : NPol Bool) (t : Test (Bool ⊕ β)) (k a : ℕ)
    (hgood : ¬∃ z, t.holds (Sum.elim (inputs k a) z) ∧ ∀ j, z j ≤ B.val (inputs k a)) :
    Gap (domain B t k) := by
  classical
  let C := B.val (inputs k (a+1)) + 1
  have H (z : β → Fin (C+1)) : ∀ᶠ s in nhds (0 : Off β → ℝ),
      ¬closureTest B t k a (fun j => z j) s :=
    (closureTest_closed B t k a _).isOpen_compl.mem_nhds (fun h => hgood ⟨_,closureTest_zero _ _ _ _ _ h⟩)
  have H' := Filter.eventually_all.mpr H
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp H'
  let d := min (ε/4) (1/16)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have hd₁ : d ≤ ε/4 := min_le_left .. 
  have hd₂ : d ≤ 1/16 := min_le_right ..
  let yl := 1/((a : ℝ)+3/2)
  let yu := 1/((a : ℝ)+5/4)
  have hyl : 0 < yl := by dsimp [yl]; positivity
  have hyu : yl < yu := by
    apply one_div_lt_one_div_of_lt (show 0 < (a : ℝ)+5/4 by positivity)
    linarith
  have hy1 : yu ≤ 1 := (div_le_iff₀ (show 0 < (a : ℝ)+5/4 by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) a])
  let l : Dim β → ℝ := extend (extend (fun _ => 0) yl) (2*d)
  let u : Dim β → ℝ := extend (extend (fun _ => d) yu) (3*d)
  refine ⟨l,u,?_,fun w hw Z hV => ?_⟩
  · rintro (_ | (_ | i))
    · change 0 ≤ 2*d ∧ 2*d < 3*d ∧ 3*d ≤ 1
      constructor <;> (try constructor) <;> linarith
    · exact ⟨hyl.le,hyu,hy1⟩
    · exact ⟨le_rfl,hd,show d ≤ 1 by linarith⟩
  have wr : 2*d < w rad ∧ w rad < 3*d := hw rad
  have wy : yl < w tag ∧ w tag < yu := hw tag
  have wd (i : Option β) : 0 < w (digit i) ∧ w (digit i) < d := hw (digit i)
  have wr' : 0 < w rad ∧ w rad < 1 := ⟨by linarith [wr.1],by linarith [wr.2]⟩
  have wy' : 0 < w tag ∧ w tag < 1 := ⟨hyl.trans wy.1,wy.2.trans_le hy1⟩
  let x := shifted w Z
  have rep (i : Dim β) (hx : 0 < x i ∧ x i < 1) (hh : 0 < w i ∧ w i < 1) : x i = w i :=
    mo101044_same_unit_rep hx hh (show x i - w i = (Z i : ℝ) by dsimp [x,shifted]; ring)
  obtain ⟨hxr,hc⟩ := hV
  have xr := rep rad hxr wr'
  rcases hc with (h | ⟨i,hi,hu⟩) | ⟨hxy,hxa,h₁,h₂,hz,ht⟩
  · change 1 < 4 * x rad at h
    linarith [wr.2]
  · change x rad < x (digit i) at hi
    have eq := rep _ ⟨hxr.1.trans hi,hu⟩ ⟨(wd i).1,by linarith [(wd i).2]⟩
    linarith [(wd i).2,wr.1]
  · have xy := rep tag hxy wy'
    change (2*x (digit none)+1)*x tag < 2 at h₁
    change 1 < (x (digit none)+2)*x tag at h₂
    rw [xy] at h₁ h₂
    have ha := fixed_label a (Z (digit none)) _ _ ⟨(wd none).1,by linarith [(wd none).2]⟩
      wy'.1 wy.1 wy.2 h₁ h₂
    have xa : x (digit none) = w (digit none) + a := by simp [x,shifted,ha]
    have hbound := (B.hi_mono (v := inputs (k : ℝ) (x (digit none)))
      (w := fun i => ((inputs k (a+1) i : ℕ) : ℝ))
      (by rintro (_ | _); exact Nat.cast_nonneg _; exact hxa.le)
      (by rintro (_ | _); exact le_rfl; change x (digit none) ≤ ((a+1 : ℕ) : ℝ)
          rw [xa,Nat.cast_add,Nat.cast_one]; linarith [(wd none).2])).2
    rw [NPol.hi_nat] at hbound
    let z (j : β) := (Z (digit (some j))).toNat
    have hcast (j : β) : (Z (digit (some j)) : ℝ) = (z j : ℝ) := by
      have hh := (hz j).1
      change 0 < w (digit (some j)) + (Z (digit (some j)) : ℝ) at hh
      have hl : (-1 : ℝ) < (Z (digit (some j)) : ℝ) := by linarith [(wd (some j)).2]
      have hli : (-1 : ℤ) < Z (digit (some j)) := by exact_mod_cast hl
      exact_mod_cast (Int.toNat_of_nonneg (show 0 ≤ Z (digit (some j)) by omega)).symm
    have xz (j : β) : x (digit (some j)) = w (digit (some j)) + z j := by
      change w (digit (some j)) + (Z (digit (some j)) : ℝ) = _
      rw [hcast]
    have hzC (j : β) : z j < C+1 := by
      have hh := (hz j).2
      change 2*x (digit (some j)) < 2*B.hi (inputs (k : ℝ) (x (digit none))) + 1 at hh
      rw [xz] at hh
      have hl : (z j : ℝ) < (B.val (inputs k (a+1)) : ℝ) + 1 := by linarith [(wd (some j)).1]
      have hl' : z j < B.val (inputs k (a+1)) + 1 := by exact_mod_cast hl
      exact Nat.lt_succ_of_lt hl'
    let s : Off β → ℝ := extend (fun i => w (digit i)) (w rad)
    have hs : dist s 0 < ε := by
      apply (dist_pi_lt_iff hε).mpr
      rintro (_ | i)
      · change dist (w rad) 0 < ε
        rw [Real.dist_eq,sub_zero,abs_of_pos wr'.1]; linarith [wr.2]
      · change dist (w (digit i)) 0 < ε
        rw [Real.dist_eq,sub_zero,abs_of_pos (wd i).1]; linarith [(wd i).2]
    apply he hs (fun j => ⟨z j,hzC j⟩)
    have deq : perturb k a z s = dataAt k x := by
      funext i
      rcases i with (_ | _) | j
      · rfl
      · exact xa.symm
      · exact (xz j).symm
    refine ⟨?_,fun j => ?_⟩
    · change t.weak (perturb k a z s) (w rad)
      rw [deq,← xr]
      exact t.relax_weak _ _ ht
    · change 2 * (w (digit (some j)) + z j) ≤ 2 * B.hi (inputs (k : ℝ) (w (digit none) + a)) + 1
      rw [← xa,← xz]
      exact (hz j).2.le

end MoTrace

namespace MoTrace

abbrev ev {α : Type} (x : α → ℝ) := MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x

theorem RP.polynomial {α : Type} {f : (α → ℝ) → ℝ} (hf : RP f) :
    ∃ p : MvPolynomial α ℤ, ∀ x, ev x p = f x := by
  induction hf with
  | num z => exact ⟨MvPolynomial.C z,fun _ => MvPolynomial.eval₂Hom_C ..⟩
  | var i =>
    exact ⟨MvPolynomial.X i,fun x => by change MvPolynomial.eval₂ _ _ _ = _; simp⟩
  | add _ _ hp hq =>
    obtain ⟨p,hp⟩ := hp
    obtain ⟨q,hq⟩ := hq
    exact ⟨p+q,fun x => by rw [map_add,hp,hq]⟩
  | mul _ _ hp hq =>
    obtain ⟨p,hp⟩ := hp
    obtain ⟨q,hq⟩ := hq
    exact ⟨p*q,fun x => by rw [map_mul,hp,hq]⟩
  | sub _ _ hp hq =>
    obtain ⟨p,hp⟩ := hp
    obtain ⟨q,hq⟩ := hq
    exact ⟨p-q,fun x => by rw [map_sub,hp,hq]⟩

theorem power_prim (e : ℕ) : Primrec (fun k : ℕ => k^e) := by
  induction e with
  | zero => simpa using (Primrec.const (α := ℕ) 1)
  | succ e ih => simpa only [pow_succ,id_eq] using Primrec.nat_mul.comp ih Primrec.id

-- Repeating a monomial specializes its parameter exponent without changing its coefficient.
theorem code_polynomial {d : ℕ} (p : MvPolynomial (Option (Fin d)) ℤ) :
    ∃ f : ℕ → PolynomialCode, Primrec f ∧ ∀ k x,
      ev x (decodePolynomial d (f k)) = ev (extend x (k : ℝ)) p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial e a =>
    let l := List.ofFn fun i : Fin d => e (some i)
    let f := fun k : ℕ => List.replicate (k^(e none)) (a,l)
    have hmapped : Primrec (fun n : ℕ => (List.range n).map (fun _ => (a,l))) :=
      Primrec.list_map Primrec.list_range (Primrec.const (a,l))
    have rep (s : List ℕ) : s.map (fun _ => (a,l)) = List.replicate s.length (a,l) := by
      induction s with
      | nil => rfl
      | cons j s ih => simp only [List.map_cons,List.length_cons,List.replicate_succ,ih]
    have hr : Primrec (fun n => List.replicate n (a,l)) := by
      simpa only [rep,List.length_range] using hmapped
    refine ⟨f,hr.comp (power_prim _),fun k x => ?_⟩
    let m := Finsupp.equivFunOnFinite.symm fun i : Fin d => l.getD i.val 0
    have hm (i : Fin d) : m i = e (some i) := by
      change l.getD i.val 0 = _
      simp [l,List.getD_eq_getElem?_getD,i.isLt]
    change ev x (decodePolynomial d (List.replicate _ _)) = _
    simp only [decodePolynomial,List.map_replicate,List.sum_replicate,map_nsmul]
    change (k^(e none)) • MvPolynomial.eval₂ _ x (MvPolynomial.monomial m a) =
      MvPolynomial.eval₂ _ (extend x (k : ℝ)) (MvPolynomial.monomial e a)
    simp only [MvPolynomial.eval₂_monomial,nsmul_eq_mul,Nat.cast_pow]
    rw [Finsupp.prod_fintype m (fun i j => x i ^ j) (fun i => pow_zero _),
        Finsupp.prod_fintype e (fun i j => extend x (k : ℝ) i ^ j) (fun i => pow_zero _),
        Fintype.prod_option]
    simp only [hm,extend_some,extend_none]
    ring
  | add p q hp hq =>
    obtain ⟨f,hf,ef⟩ := hp
    obtain ⟨g,hg,eg⟩ := hq
    refine ⟨fun k => f k ++ g k,Primrec.list_append.comp hf hg,fun k x => ?_⟩
    have hh : decodePolynomial d (f k ++ g k) = decodePolynomial d (f k) + decodePolynomial d (g k) := by
      simp [decodePolynomial]
    rw [hh,map_add,map_add,ef,eg]

theorem code_system {γ : Type} {d : ℕ} (s : List γ)
    (F : γ → (Option (Fin d) → ℝ) → ℝ) (hF : ∀ i, RP (F i)) :
    ∃ f : ℕ → SystemCode, Primrec f ∧ ∀ k x,
      (∀ c ∈ f k, satisfies d x c) ↔ ∀ i ∈ s, 0 < F i (extend x (k : ℝ)) := by
  induction s with
  | nil => exact ⟨fun _ => [],Primrec.const _,by simp⟩
  | cons i s ih =>
    obtain ⟨g,hg,eg⟩ := ih
    obtain ⟨p,hp⟩ := (RP.zero.sub (hF i)).polynomial
    obtain ⟨h,hh,eh⟩ := code_polynomial p
    refine ⟨fun k => ((true,true),h k) :: g k,Primrec.list_cons.comp ((Primrec.const _).pair hh) hg,?_⟩
    intro k x
    simp only [List.mem_cons,forall_eq_or_imp,eg]
    apply and_congr_left
    intro _
    change ev x (decodePolynomial d (h k)) < 0 ↔ _
    rw [eh,hp]
    simp

end MoTrace

namespace MoTrace

def Rect {α : Type} (l u : α → ℝ) : Set (α → ℝ) :=
  Set.univ.pi (fun i => Set.Ioo (l i) (u i))

theorem rect_mem {α : Type} (l u w : α → ℝ) : w ∈ Rect l u ↔ ∀ i, l i < w i ∧ w i < u i := by
  simp [Rect,Set.mem_pi]

theorem volume_lt_of_gap {n : ℕ} (S : Set (Fin n → ℝ)) (hS : S ⊆ Set.Icc 0 1)
    (l u : Fin n → ℝ) (hlu : ∀ i, 0 ≤ l i ∧ l i < u i ∧ u i ≤ 1) (hg : Disjoint S (Rect l u)) :
    (volume S).toReal < 1 := by
  let G := Rect l u
  have hsub : S ∪ G ⊆ Set.Icc 0 1 := by
    rintro w (hw | hw)
    · exact hS hw
    · have h := (rect_mem l u w).mp hw
      exact ⟨fun i => (hlu i).1.trans (h i).1.le,fun i => (h i).2.le.trans (hlu i).2.2⟩
  have hopen : IsOpen G := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
  have hvol : volume S + volume G ≤ 1 := by
    rw [← measure_union hg hopen.measurableSet]
    exact (measure_mono hsub).trans (mo101044_closed_cube_volume n).le
  have hs : volume S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ((le_add_of_nonneg_right zero_le).trans hvol)
  have hG : volume G ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ((le_add_of_nonneg_left zero_le).trans hvol)
  have hn : G.Nonempty := ⟨fun i => (l i+u i)/2,(rect_mem ..).mpr (fun i => by
    have := (hlu i).2.1
    constructor <;> linarith)⟩
  have pos := ENNReal.toReal_pos (hopen.measure_pos volume hn).ne' hG
  have hsum := ENNReal.toReal_mono ENNReal.one_ne_top hvol
  rw [ENNReal.toReal_add hs hG,ENNReal.toReal_one] at hsum
  linarith

theorem volume_of_full {n : ℕ} (S : Set (Fin n → ℝ)) (hS : S ⊆ Set.Icc 0 1)
    (hf : ∀ w, inside w → w ∈ S) : (volume S).toReal = 1 := by
  have hl : volume {w : Fin n → ℝ | mo101044_cube w} ≤ volume S := measure_mono (show {w : Fin n → ℝ | mo101044_cube w} ⊆ S from fun w hw => hf w hw)
  have hu : volume S ≤ volume (Set.Icc (0 : Fin n → ℝ) 1) := measure_mono hS
  rw [mo101044_cube_volume] at hl
  rw [mo101044_closed_cube_volume] at hu
  rw [le_antisymm hu hl,ENNReal.toReal_one]

theorem realize {α : Type} [Fintype α] {P : (Option α → ℝ) → Prop} (hp : OP P) :
    ∃ (n : ℕ) (f : ℕ → SystemCode), Computable f ∧ ∀ k : ℕ,
      ((∀ w, inside w → ∃ z, P (extend (shifted w z) (k : ℝ))) →
        (volume (projectedSet n (f k))).toReal = 1) ∧
      (Gap (fun x => P (extend x (k : ℝ))) → (volume (projectedSet n (f k))).toReal < 1) := by
  classical
  obtain ⟨β,γ,fb,fc,p,rp,hs⟩ := hp.basic
  let n := Fintype.card (α ⊕ β)
  let e : (α ⊕ β) ≃ Fin n := Fintype.equivFin _
  let J : Option α ⊕ β → Option (Fin n) :=
    Sum.elim (Option.map (fun i => e (.inl i))) (fun j => some (e (.inr j)))
  let F (i : γ) (v : Option (Fin n) → ℝ) := p i (v ∘ J)
  obtain ⟨f,hf,H⟩ := code_system Finset.univ.toList F (fun i => (rp i).rename J)
  have eq (k : ℕ) (x : Fin n → ℝ) :
      extend x (k : ℝ) ∘ J =
      Sum.elim (extend (fun i => x (e (.inl i))) (k : ℝ)) (fun j => x (e (.inr j))) := by
    funext j
    rcases j with (_ | i) | j <;> rfl
  have spec (k : ℕ) (x : Fin n → ℝ) :
      (∀ c ∈ f k, satisfies n x c) ↔ ∀ i, 0 < p i
        (Sum.elim (extend (fun j => x (e (.inl j))) (k : ℝ)) (fun j => x (e (.inr j)))) := by
    simpa only [F,eq,Finset.mem_toList,Finset.mem_univ,true_implies] using H k x
  refine ⟨n,f,hf.to_comp,fun k => ⟨?_,?_⟩⟩
  · intro h
    apply volume_of_full _ (fun _ hw => hw.1)
    intro w hw
    obtain ⟨za,ha⟩ := h (fun i => w (e (.inl i))) (fun i => hw _)
    obtain ⟨zb,hb⟩ := (hs _ (fun j => w (e (.inr j)))).mp ha
    let Z : Fin n → ℤ := Sum.elim za zb ∘ e.symm
    let v := shifted w Z
    have va (i : α) : v (e (.inl i)) = w (e (.inl i)) + za i := by simp [v,shifted,Z]
    have vb (j : β) : v (e (.inr j)) = w (e (.inr j)) + zb j := by simp [v,shifted,Z]
    refine ⟨⟨fun i => (hw i).1.le,fun i => (hw i).2.le⟩,v,(spec k v).mpr ?_,Z,?_⟩
    · change ∀ i, 0 < p i (Sum.elim (extend (fun j => w (e (.inl j)) + (za j : ℝ)) (k : ℝ))
          (fun j => w (e (.inr j)) + (zb j : ℝ))) at hb
      simpa only [va,vb] using hb
    · intro i
      change w i + (Z i : ℝ) - w i = _
      ring
  · rintro ⟨l,u,hlu,hgap⟩
    let L : Fin n → ℝ := Sum.elim l (fun _ => 0) ∘ e.symm
    let U : Fin n → ℝ := Sum.elim u (fun _ => 1) ∘ e.symm
    apply volume_lt_of_gap _ (fun _ hw => hw.1) L U
    · intro i
      change 0 ≤ Sum.elim l _ (e.symm i) ∧ _ 
      dsimp only [L,U,Function.comp_apply]
      rcases e.symm i with i | j
      · exact hlu i
      · norm_num
    · apply Set.disjoint_left.mpr
      rintro w ⟨_,v,hv,Z,hZ⟩ hrect
      have hw := (rect_mem L U w).mp hrect
      let x := fun i : α => w (e (.inl i))
      let za := fun i : α => Z (e (.inl i))
      have he (j : Fin n) : v j = w j + (Z j : ℝ) := by linarith [hZ j]
      apply hgap x (fun i => by simpa [L,U,x] using hw (e (.inl i))) za
      apply (hs _ (fun j => w (e (.inr j)))).mpr
      refine ⟨fun j => Z (e (.inr j)),?_⟩
      change ∀ i, 0 < p i (Sum.elim
        (extend (fun j => w (e (.inl j)) + (Z (e (.inl j)) : ℝ)) (k : ℝ))
        (fun j => w (e (.inr j)) + (Z (e (.inr j)) : ℝ)))
      simpa only [he] using (spec k v).mp hv

end MoTrace

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_101044.main) := by
  rintro ⟨alg,hc,hs⟩
  apply MoTrace.halt_hard
  obtain ⟨β,fb,B,t,ht⟩ := MoTrace.halt_normal
  obtain ⟨n,f,hf,hr⟩ := MoTrace.realize (MoTrace.domain_op B t)
  have he (k : ℕ) : MoTrace.halt k ↔ (volume (projectedSet n (f k))).toReal < 1 := by
    constructor
    · intro hk
      obtain ⟨a,ha⟩ := (ht k).mp hk
      exact (hr k).2 (MoTrace.domain_gap B t k a ha)
    · intro hm
      by_contra hn
      have hbad (a : ℕ) : ∃ z, t.holds (Sum.elim (MoTrace.inputs k a) z) ∧
          ∀ j, z j ≤ B.val (MoTrace.inputs k a) := by
        by_contra hno
        exact hn ((ht k).mpr ⟨a,hno⟩)
      have hfull := (hr k).1 (MoTrace.domain_full B t k hbad)
      linarith
  have hin : Computable (fun k : ℕ => (n,f k,(1 : ℚ))) :=
    (Computable.const n).pair (hf.pair (Computable.const 1))
  have hd : Primrec (fun a : Option Bool => @BEq.beq (Option Bool) instBEqOfDecidableEq a (some true)) :=
    Primrec.beq.comp Primrec.id (Primrec.const _)
  apply ComputablePred.computable_iff.mpr
  refine ⟨_,hd.to_comp.comp (hc.comp hin),?_⟩
  funext k
  apply propext
  rw [he]
  have h := hs n (f k) 1
  dsimp at h
  cases e : alg (n,f k,1) with
  | none => rw [e] at h; simp [e] at *; linarith
  | some b =>
    cases b <;> rw [e] at h <;> simp [e] at * <;> linarith
