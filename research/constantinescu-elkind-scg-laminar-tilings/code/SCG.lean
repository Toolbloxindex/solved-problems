import Init

/-! Single crossing on every shortest path, expressed using coordinate intervals. -/
namespace SCG

structure Box where
  top : Nat
  bot : Nat
  left : Nat
  right : Nat

def Box.Has (B : Box) (i j : Nat) : Prop :=
  B.top ≤ i ∧ i ≤ B.bot ∧ B.left ≤ j ∧ j ≤ B.right

def Between (a b x : Nat) : Prop := (a ≤ x ∧ x ≤ b) ∨ (b ≤ x ∧ x ≤ a)

abbrev Profile (m : Nat) := Nat → Nat → Fin m → Nat
abbrev Assignment (m : Nat) := Nat → Nat → Fin m

def SingleCrossing {m : Nat} (B : Box) (p : Profile m) : Prop :=
  ∀ a b i j i' j' u v, B.Has i j → B.Has i' j' →
    Between i i' u → Between j j' v →
    p i j a < p i j b → p i' j' a < p i' j' b → p u v a < p u v b

def Strict {m : Nat} (B : Box) (p : Profile m) : Prop :=
  ∀ i j, B.Has i j → ∀ ⦃a b⦄, a ≠ b → p i j a < p i j b ∨ p i j b < p i j a

def Active {m : Nat} (B : Box) (w : Assignment m) (a : Fin m) : Prop :=
  ∃ i j, B.Has i j ∧ w i j = a

def Canonical {m : Nat} (B : Box) (p : Profile m) (w : Assignment m) : Prop :=
  ∀ i j, B.Has i j → ∀ a, Active B w a → w i j ≠ a → p i j (w i j) < p i j a

def Horizontal {m : Nat} (B : Box) (p : Profile m) (a b : Fin m) (t : Nat) : Prop :=
  ∀ i j, B.Has i j → (p i j a < p i j b ↔ i ≤ t)

def Vertical {m : Nat} (B : Box) (p : Profile m) (a b : Fin m) (t : Nat) : Prop :=
  ∀ i j, B.Has i j → (p i j a < p i j b ↔ j ≤ t)

def RowCut {m : Nat} (B : Box) (w : Assignment m) (t : Nat) : Prop :=
  ∀ i j i' j', B.Has i j → B.Has i' j' → w i j = w i' j' → (i ≤ t ↔ i' ≤ t)

def ColCut {m : Nat} (B : Box) (w : Assignment m) (t : Nat) : Prop :=
  ∀ i j i' j', B.Has i j → B.Has i' j' → w i j = w i' j' → (j ≤ t ↔ j' ≤ t)

inductive Laminar {m : Nat} (w : Assignment m) : Box → Prop where
  | leaf {B} : (∀ i j i' j', B.Has i j → B.Has i' j' → w i j = w i' j') → Laminar w B
  | row {B t} : B.top ≤ t → t < B.bot → RowCut B w t →
      Laminar w { B with bot := t } → Laminar w { B with top := t + 1 } → Laminar w B
  | col {B t} : B.left ≤ t → t < B.right → ColCut B w t →
      Laminar w { B with right := t } → Laminar w { B with left := t + 1 } → Laminar w B

private theorem flip_lt {a b : Nat} (h : a < b ∨ b < a) (hn : ¬ a < b) : b < a :=
  h.elim (fun h => False.elim (hn h)) id

private theorem self_between (i j : Nat) : Between i j i := by
  rcases Nat.le_total i j with h | h
  · exact Or.inl ⟨Nat.le_refl _, h⟩
  · exact Or.inr ⟨h, Nat.le_refl _⟩

private theorem end_between (i j : Nat) : Between i j j := by
  rcases Nat.le_total i j with h | h
  · exact Or.inl ⟨h, Nat.le_refl _⟩
  · exact Or.inr ⟨Nat.le_refl _, h⟩

private theorem upper_from_witness (q : Nat → Prop)
    (dec : ∀ i, Decidable (q i)) (n : Nat) :
    (∃ i, i ≤ n ∧ q i) → ∃ t, t ≤ n ∧ q t ∧ ∀ i, i ≤ n → q i → i ≤ t := by
  induction n with
  | zero =>
    intro ⟨i, hi, hq⟩
    have e := Nat.eq_zero_of_le_zero hi
    subst i
    exact ⟨0, Nat.le_refl _, hq, fun _ hj _ => hj⟩
  | succ n ih =>
    intro ⟨i, hi, hq⟩
    cases dec (n+1) with
    | isTrue yes => exact ⟨n+1, Nat.le_refl _, yes, fun _ hj _ => hj⟩
    | isFalse no =>
      have hn : ∀ i, i ≤ n+1 → q i → i ≤ n := by
        intro j hj hqj
        rcases Nat.eq_or_lt_of_le hj with e | lt
        · exact False.elim (no (e ▸ hqj))
        · exact Nat.le_of_lt_succ lt
      obtain ⟨t, ht, hqt, max⟩ := ih ⟨i, hn i hi hq, hq⟩
      exact ⟨t, Nat.le.step ht, hqt, fun j hj hqj => max j (hn j hj hqj) hqj⟩

private def boundedExistsDec (q : Nat → Prop)
    (dec : ∀ i, Decidable (q i)) (n : Nat) : Decidable (∃ i, i ≤ n ∧ q i) :=
  match n with
  | 0 => match dec 0 with
    | isTrue yes => isTrue ⟨0, Nat.le_refl _, yes⟩
    | isFalse no => isFalse (fun ⟨_, hi, hq⟩ => no (Nat.eq_zero_of_le_zero hi ▸ hq))
  | n+1 => match dec (n+1), boundedExistsDec q dec n with
    | isTrue yes, _ => isTrue ⟨n+1, Nat.le_refl _, yes⟩
    | _, isTrue yes =>
      isTrue (let ⟨i, hi, hq⟩ := yes; ⟨i, Nat.le.step hi, hq⟩)
    | isFalse no, isFalse absent => isFalse (fun ⟨i, hi, hq⟩ =>
      (Nat.eq_or_lt_of_le hi).elim (fun e => no (e ▸ hq))
        (fun h => absent ⟨i, Nat.le_of_lt_succ h, hq⟩))

private theorem lower_from_witness (q : Nat → Prop)
    (dec : ∀ i, Decidable (q i)) (n : Nat) :
    (∃ i, i ≤ n ∧ q i) → ∃ t, t ≤ n ∧ q t ∧ ∀ i, i ≤ n → q i → t ≤ i := by
  induction n with
  | zero =>
    intro ⟨i, hi, hq⟩
    exact ⟨i, hi, hq, fun j _ _ => Nat.le_trans hi (Nat.zero_le j)⟩
  | succ n ih =>
    intro ⟨i, hi, hq⟩
    letI := boundedExistsDec q dec n
    by_cases h : ∃ j, j ≤ n ∧ q j
    · obtain ⟨t, ht, hqt, least⟩ := ih h
      refine ⟨t, Nat.le.step ht, hqt, ?_⟩
      intro j hj hqj
      rcases Nat.le_total j n with h | h
      · exact least j h hqj
      · exact Nat.le_trans ht h
    · refine ⟨i, hi, hq, ?_⟩
      intro j hj hqj
      exact Nat.le_trans hi (Nat.lt_of_not_ge (fun hle => h ⟨j, hle, hqj⟩))

private theorem strip_horizontal {m} {B : Box} {p : Profile m} {a b : Fin m}
    (sc : SingleCrossing B p) (strict : Strict B p) (hne : a ≠ b)
    (hr : B.top ≤ B.bot) (hc : B.left ≤ B.right)
    (orig : p B.top B.left a < p B.top B.left b)
    (last : p B.bot B.left b < p B.bot B.left a) :
    ∃ t, B.top ≤ t ∧ t < B.bot ∧ Horizontal B p a b t := by
  let q := fun i => B.top ≤ i ∧ p i B.left a < p i B.left b
  obtain ⟨t, ht, ⟨htop, hqt⟩, hmax⟩ := upper_from_witness q (fun _ => inferInstanceAs (Decidable (_ ∧ _)))
    B.bot ⟨B.top, hr, Nat.le_refl _, orig⟩
  have htbot : t < B.bot := Nat.lt_of_le_of_ne ht (fun e => Nat.lt_asymm (e ▸ hqt) last)
  have region : ∀ i, B.top ≤ i → i ≤ B.bot → B.Has i B.left :=
    fun i hi hi' => ⟨hi, hi', Nat.le_refl _, hc⟩
  have atLeft : ∀ i, B.top ≤ i → i ≤ B.bot → (p i B.left a < p i B.left b ↔ i ≤ t) := by
    intro i hi hib
    exact ⟨fun h => hmax i hib ⟨hi, h⟩, fun h =>
      sc a b B.top B.left t B.left i B.left (region _ (Nat.le_refl _) hr)
        (region _ htop ht) (Or.inl ⟨hi, h⟩) (self_between ..) orig hqt⟩
  have topAll : ∀ j, B.left ≤ j → j ≤ B.right → p B.top j a < p B.top j b := by
    intro j hlj hjr
    exact flip_lt (strict _ _ ⟨Nat.le_refl _, hr, hlj, hjr⟩ (Ne.symm hne)) (fun h =>
      Nat.lt_asymm (sc b a B.top j B.bot B.left B.top B.left
        ⟨Nat.le_refl _, hr, hlj, hjr⟩ (region _ hr (Nat.le_refl _))
        (self_between ..) (end_between ..) h last) orig)
  refine ⟨t, htop, htbot, ?_⟩
  intro i j h
  constructor
  · intro hij
    exact (atLeft i h.1 h.2.1).mp (sc a b B.top B.left i j i B.left
      (region _ (Nat.le_refl _) hr) h (end_between ..) (self_between ..) orig hij)
  · intro hit
    exact sc a b B.top j i B.left i j
      ⟨Nat.le_refl _, hr, h.2.2.1, h.2.2.2⟩ (region _ h.1 h.2.1)
      (end_between ..) (self_between ..) (topAll j h.2.2.1 h.2.2.2)
      ((atLeft i h.1 h.2.1).mpr hit)

private def Box.swap (B : Box) : Box := ⟨B.left, B.right, B.top, B.bot⟩
private theorem swap_has {B : Box} {i j : Nat} (h : B.Has i j) : B.swap.Has j i :=
  ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩
private theorem swap_has_back {B : Box} {i j : Nat} (h : B.swap.Has j i) : B.Has i j :=
  ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩

private theorem swap_sc {m} {B : Box} {p : Profile m} (sc : SingleCrossing B p) :
    SingleCrossing B.swap (fun i j => p j i) := by
  intro a b i j i' j' u v h h' hu hv
  exact sc a b j i j' i' v u (swap_has_back h) (swap_has_back h') hv hu

private theorem swap_strict {m} {B : Box} {p : Profile m} (strict : Strict B p) :
    Strict B.swap (fun i j => p j i) := fun i j h _ _ ne => strict j i (swap_has_back h) ne

private theorem swap_active {m} {B : Box} {w : Assignment m} {a : Fin m} :
    Active B.swap (fun i j => w j i) a ↔ Active B w a :=
  ⟨fun ⟨i,j,h,eq⟩ => ⟨j,i,swap_has_back h,eq⟩, fun ⟨i,j,h,eq⟩ => ⟨j,i,swap_has h,eq⟩⟩

private theorem swap_canonical {m} {B : Box} {p : Profile m} {w : Assignment m}
    (can : Canonical B p w) : Canonical B.swap (fun i j => p j i) (fun i j => w j i) :=
  fun i j h a act ne => can j i (swap_has_back h) a (swap_active.mp act) ne

private theorem pair_strip {m} {B : Box} {p : Profile m} {a b : Fin m}
    (sc : SingleCrossing B p) (strict : Strict B p)
    (hr : B.top ≤ B.bot) (hc : B.left ≤ B.right)
    (orig : p B.top B.left a < p B.top B.left b)
    (opp : ∃ i j, B.Has i j ∧ p i j b < p i j a) :
    (∃ t, B.top ≤ t ∧ t < B.bot ∧ Horizontal B p a b t) ∨
    (∃ t, B.left ≤ t ∧ t < B.right ∧ Vertical B p a b t) := by
  have hne : a ≠ b := fun e => Nat.lt_irrefl _ (e ▸ orig)
  have hb : B.Has B.bot B.left := ⟨hr, Nat.le_refl _, Nat.le_refl _, hc⟩
  rcases strict _ _ hb hne with horiz | horiz
  · have vert : p B.top B.right b < p B.top B.right a := by
      refine flip_lt (strict _ _ ⟨Nat.le_refl _, hr, hc, Nat.le_refl _⟩ hne) ?_
      intro bad
      obtain ⟨i,j,h,hop⟩ := opp
      exact Nat.lt_asymm (sc a b B.bot B.left B.top B.right i j hb
        ⟨Nat.le_refl _, hr, hc, Nat.le_refl _⟩ (Or.inr ⟨h.1, h.2.1⟩)
        (Or.inl ⟨h.2.2.1, h.2.2.2⟩) horiz bad) hop
    obtain ⟨t, hlo, hhi, hv⟩ := strip_horizontal (swap_sc sc) (swap_strict strict)
      hne hc hr orig vert
    exact Or.inr ⟨t, hlo, hhi, fun i j h => hv j i (swap_has h)⟩
  · exact Or.inl (strip_horizontal sc strict hne hr hc orig horiz)

private theorem active_strip {m} {B : Box} {p : Profile m} {w : Assignment m} {a b : Fin m}
    (sc : SingleCrossing B p) (strict : Strict B p) (can : Canonical B p w)
    (hr : B.top ≤ B.bot) (hc : B.left ≤ B.right)
    (orig : p B.top B.left a < p B.top B.left b) (ha : Active B w a) (hb : Active B w b) :
    (∃ t, B.top ≤ t ∧ t < B.bot ∧ Horizontal B p a b t) ∨
    (∃ t, B.left ≤ t ∧ t < B.right ∧ Vertical B p a b t) := by
  obtain ⟨i,j,h,hw⟩ := hb
  have ne : b ≠ a := fun e => Nat.lt_irrefl _ (e ▸ orig)
  have win := can i j h a ha (fun e => ne (hw.symm.trans e))
  exact pair_strip sc strict hr hc orig ⟨i,j,h,hw ▸ win⟩

private theorem winner_lt {m} {B : Box} {p : Profile m} {w : Assignment m}
    (can : Canonical B p w) {a b : Fin m} {i j}
    (h : B.Has i j) (hw : w i j = a) (act : Active B w b) (ne : a ≠ b) :
    p i j a < p i j b := by
  subst a
  exact can i j h b act ne

private theorem next_mem {B : Box} {t : Nat} (lo : B.top ≤ t) (hi : t < B.bot)
    (hc : B.left ≤ B.right) : B.Has (t+1) B.left :=
  ⟨Nat.le.step lo, hi, Nat.le_refl _, hc⟩

private inductive Shape {m} (B : Box) (p : Profile m) (a b y : Fin m) (r : Nat) : Prop
  | top : Horizontal B p y b r → Shape B p a b y r
  | bot : Horizontal B p a y r → Shape B p a b y r
  | band (t s : Nat) : B.top ≤ t → t ≤ r → r ≤ s → s < B.bot →
      Horizontal B p a y t → Horizontal B p y b s → Shape B p a b y r

private theorem classify {m} {B : Box} {p : Profile m} {w : Assignment m}
    {a b y : Fin m} {r : Nat} (sc : SingleCrossing B p) (strict : Strict B p)
    (can : Canonical B p w) (hc : B.left ≤ B.right)
    (rlo : B.top ≤ r) (rhi : r < B.bot) (ab : Horizontal B p a b r)
    (ha : Active B w a) (hb : Active B w b) (hy : Active B w y)
    (ay : p B.top B.left a < p B.top B.left y)
    (yb : p B.top B.left y < p B.top B.left b) :
    Shape B p a b y r := by
  have hr := Nat.le_trans rlo (Nat.le_of_lt rhi)
  have nay : a ≠ y := fun e => Nat.lt_irrefl _ (e ▸ ay)
  have nyb : y ≠ b := fun e => Nat.lt_irrefl _ (e ▸ yb)
  have leftMem : ∀ i, B.top ≤ i → i ≤ B.bot → B.Has i B.left :=
    fun _ hi hi' => ⟨hi, hi', Nat.le_refl _, hc⟩
  have rightMem : ∀ i, B.top ≤ i → i ≤ B.bot → B.Has i B.right :=
    fun _ hi hi' => ⟨hi, hi', hc, Nat.le_refl _⟩
  rcases active_strip sc strict can hr hc ay ha hy with ⟨t,tlo,thi,ht⟩ | ⟨t,tlo,thi,ht⟩
  · rcases active_strip sc strict can hr hc yb hy hb with ⟨s,slo,shi,hs⟩ | ⟨s,slo,shi,hs⟩
    · obtain ⟨i,j,h,hw⟩ := hy
      have hyt := winner_lt can h hw ha (Ne.symm nay)
      have hys := winner_lt can h hw hb nyb
      have ti : t < i := Nat.lt_of_not_ge (fun hle => Nat.lt_asymm hyt ((ht i j h).mpr hle))
      have is := (hs i j h).mp hys
      have ts := Nat.lt_of_lt_of_le ti is
      have memt := leftMem t tlo (Nat.le_of_lt thi)
      have tr := (ab _ _ memt).mp (Nat.lt_trans ((ht _ _ memt).mpr (Nat.le_refl _))
        ((hs _ _ memt).mpr (Nat.le_of_lt ts)))
      have mems := next_mem slo shi hc
      have nay' : ¬ p (s+1) B.left a < p (s+1) B.left y :=
        fun h => Nat.not_le_of_lt (Nat.lt_trans ts (Nat.lt_succ_self s)) ((ht _ _ mems).mp h)
      have nyb' : ¬ p (s+1) B.left y < p (s+1) B.left b :=
        fun h => Nat.not_le_of_lt (Nat.lt_succ_self s) ((hs _ _ mems).mp h)
      have ba := Nat.lt_trans (flip_lt (strict _ _ mems nyb) nyb')
        (flip_lt (strict _ _ mems nay) nay')
      have rs : r ≤ s := Nat.le_of_lt_succ (Nat.lt_of_not_ge (fun h => Nat.lt_asymm ba ((ab _ _ mems).mpr h)))
      exact .band t s tlo tr rs shi ht hs
    · have hmem := leftMem t tlo (Nat.le_of_lt thi)
      have tr := (ab _ _ hmem).mp (Nat.lt_trans ((ht _ _ hmem).mpr (Nat.le_refl _))
        ((hs _ _ hmem).mpr slo))
      have hmem' := rightMem (t+1) (Nat.le.step tlo) thi
      have ba : p (t+1) B.right b < p (t+1) B.right a :=
        Nat.lt_trans (flip_lt (strict _ _ hmem' nyb) (fun h => Nat.not_le_of_lt shi ((hs _ _ hmem').mp h)))
          (flip_lt (strict _ _ hmem' nay)
            (fun h => Nat.not_le_of_lt (Nat.lt_succ_self t) ((ht _ _ hmem').mp h)))
      have rt : r ≤ t := Nat.le_of_lt_succ (Nat.lt_of_not_ge (fun h => Nat.lt_asymm ba ((ab _ _ hmem').mpr h)))
      exact .bot (Nat.le_antisymm tr rt ▸ ht)
  · rcases active_strip sc strict can hr hc yb hy hb with ⟨s,slo,shi,hs⟩ | ⟨s,slo,shi,hs⟩
    · have mems := leftMem s slo (Nat.le_of_lt shi)
      have sr := (ab _ _ mems).mp (Nat.lt_trans ((ht _ _ mems).mpr tlo)
        ((hs _ _ mems).mpr (Nat.le_refl _)))
      have hmem := rightMem (s+1) (Nat.le.step slo) shi
      have ba : p (s+1) B.right b < p (s+1) B.right a :=
        Nat.lt_trans (flip_lt (strict _ _ hmem nyb)
          (fun h => Nat.not_le_of_lt (Nat.lt_succ_self s) ((hs _ _ hmem).mp h)))
          (flip_lt (strict _ _ hmem nay) (fun h => Nat.not_le_of_lt thi ((ht _ _ hmem).mp h)))
      have rs : r ≤ s := Nat.le_of_lt_succ (Nat.lt_of_not_ge (fun h => Nat.lt_asymm ba ((ab _ _ hmem).mpr h)))
      exact .top (Nat.le_antisymm sr rs ▸ hs)
    · have hmem := leftMem B.bot hr (Nat.le_refl _)
      have h := (ab _ _ hmem).mp (Nat.lt_trans ((ht _ _ hmem).mpr tlo) ((hs _ _ hmem).mpr slo))
      exact False.elim (Nat.not_le_of_lt rhi h)

private def hasDec (B : Box) (i j : Nat) : Decidable (B.Has i j) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

private def activeDec {m} (B : Box) (w : Assignment m) (a : Fin m) :
    Decidable (Active B w a) := by
  let q := fun i j => B.Has i j ∧ w i j = a
  let dec (i j : Nat) : Decidable (q i j) := by
    letI := hasDec B i j
    exact inferInstanceAs (Decidable (B.Has i j ∧ w i j = a))
  have d := boundedExistsDec (fun i => ∃ j, j ≤ B.right ∧ q i j)
    (fun i => boundedExistsDec (q i) (dec i) B.right) B.bot
  exact decidable_of_iff (∃ i, i ≤ B.bot ∧ ∃ j, j ≤ B.right ∧ q i j)
    ⟨fun ⟨i,_,j,_,h,e⟩ => ⟨i,j,h,e⟩, fun ⟨i,j,h,e⟩ => ⟨i,h.2.1,j,h.2.2.2,h,e⟩⟩

private theorem choose_bottom {m} {B : Box} {p : Profile m} {w : Assignment m}
    (a : Fin m) (ha : Active B w a) :
    ∃ b, Active B w b ∧ ∀ c, Active B w c → p B.top B.left c ≤ p B.top B.left b := by
  let score := p B.top B.left
  have scan (n : Nat) (hn : n ≤ m) :
      ∃ b, Active B w b ∧ ∀ c : Fin m, c.val < n → Active B w c → score c ≤ score b := by
    induction n with
    | zero =>
      exact ⟨a,ha,fun c h _ => False.elim (Nat.not_lt_zero c.val h)⟩
    | succ n ih =>
      let x : Fin m := ⟨n,hn⟩
      obtain ⟨b,hb,old⟩ := ih (Nat.le_trans (Nat.le_succ n) hn)
      letI := activeDec B w x
      by_cases good : Active B w x
      · rcases Nat.le_total (score x) (score b) with xb | bx
        · refine ⟨b,hb,fun c hc hact => ?_⟩
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hc) with eq | lt
          · have e : c = x := Fin.eq_of_val_eq eq
            exact e.symm ▸ xb
          · exact old c lt hact
        · refine ⟨x,good,fun c hc hact => ?_⟩
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hc) with eq | lt
          · have e : c = x := Fin.eq_of_val_eq eq
            exact e.symm ▸ Nat.le_refl (score x)
          · exact Nat.le_trans (old c lt hact) bx
      · refine ⟨b,hb,fun c hc hact => ?_⟩
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hc) with eq | lt
        · have e : c = x := Fin.eq_of_val_eq eq
          exact False.elim (good (e ▸ hact))
        · exact old c lt hact
  obtain ⟨b,hb,max⟩ := scan m (Nat.le_refl _)
  exact ⟨b,hb,fun c => max c c.isLt⟩

private def Crosses {m} (B : Box) (w : Assignment m) (t : Nat) : Prop :=
  ∃ i j i' j', B.Has i j ∧ B.Has i' j' ∧ i ≤ t ∧ t < i' ∧ w i j = w i' j'

private def crossesDec {m} (B : Box) (w : Assignment m) (t : Nat) :
    Decidable (Crosses B w t) := by
  let q := fun i j i' j' => B.Has i j ∧ B.Has i' j' ∧ i ≤ t ∧ t < i' ∧ w i j = w i' j'
  have dec (i j i' j' : Nat) : Decidable (q i j i' j') := by
    letI := hasDec B i j
    letI := hasDec B i' j'
    exact inferInstanceAs (Decidable (B.Has i j ∧ B.Has i' j' ∧ i ≤ t ∧ t < i' ∧ w i j = w i' j'))
  have d₄ i j i' := boundedExistsDec (q i j i') (dec i j i') B.right
  have d₃ i j := boundedExistsDec (fun i' => ∃ j', j' ≤ B.right ∧ q i j i' j') (d₄ i j) B.bot
  have d₂ i := boundedExistsDec (fun j => ∃ i', i' ≤ B.bot ∧ ∃ j', j' ≤ B.right ∧ q i j i' j') (d₃ i) B.right
  have d₁ := boundedExistsDec (fun i => ∃ j, j ≤ B.right ∧ ∃ i', i' ≤ B.bot ∧
    ∃ j', j' ≤ B.right ∧ q i j i' j') d₂ B.bot
  exact decidable_of_iff (∃ i, i ≤ B.bot ∧ ∃ j, j ≤ B.right ∧ ∃ i', i' ≤ B.bot ∧
    ∃ j', j' ≤ B.right ∧ q i j i' j') ⟨fun ⟨i,_,j,_,i',_,j',_,h⟩ => ⟨i,j,i',j',h⟩,
    fun ⟨i,j,i',j',h⟩ => ⟨i,h.1.2.1,j,h.1.2.2.2,i',h.2.1.2.1,j',h.2.1.2.2.2,h⟩⟩

private theorem cut_of_no_cross {m} {B : Box} {w : Assignment m} {t : Nat}
    (h : ¬ Crosses B w t) : RowCut B w t := by
  intro i j i' j' hi hi' eq
  exact ⟨fun hl => Nat.le_of_not_gt (fun hr => h ⟨i,j,i',j',hi,hi',hl,hr,eq⟩),
    fun hl => Nat.le_of_not_gt (fun hr => h ⟨i',j',i,j,hi',hi,hl,hr,eq.symm⟩)⟩

private theorem fiber_interval {m} {B : Box} {p : Profile m} {w : Assignment m}
    (sc : SingleCrossing B p) (can : Canonical B p w)
    {i j i' j' u v : Nat} (hi : B.Has i j) (hi' : B.Has i' j') (hu : B.Has u v)
    (bi : Between i i' u) (bj : Between j j' v) (eq : w i j = w i' j') :
    w u v = w i j := by
  by_cases ne : w u v = w i j
  · exact ne
  · have aw : Active B w (w i j) := ⟨i,j,hi,rfl⟩
    have bw : Active B w (w u v) := ⟨u,v,hu,rfl⟩
    exact False.elim (Nat.lt_asymm (can u v hu _ aw ne)
      (sc _ _ i j i' j' u v hi hi' bi bj (can i j hi _ bw (Ne.symm ne))
        (winner_lt can hi' eq.symm bw (Ne.symm ne))))

private def Match {m} (B : Box) (p : Profile m) (a b y : Fin m) (t s : Nat) : Prop :=
  p t B.left a < p t B.left y ∧ p (t+1) B.left y < p (t+1) B.left a ∧
  p s B.left y < p s B.left b ∧ p (s+1) B.left b < p (s+1) B.left y

private theorem match_of_two {m} {B : Box} {p : Profile m} {a b y : Fin m} {t s : Nat}
    (strict : Strict B p) (hc : B.left ≤ B.right)
    (tlo : B.top ≤ t) (thi : t < B.bot) (slo : B.top ≤ s) (shi : s < B.bot)
    (ht : Horizontal B p a y t) (hs : Horizontal B p y b s) : Match B p a b y t s := by
  have either (x z : Fin m) (q : Nat) (lo : B.top ≤ q) (hi : q < B.bot)
      (h : Horizontal B p x z q) :
      p q B.left x < p q B.left z ∧ p (q+1) B.left z < p (q+1) B.left x := by
    have h1 := (h _ _ ⟨lo, Nat.le_of_lt hi, Nat.le_refl _, hc⟩).mpr (Nat.le_refl _)
    have ne : x ≠ z := fun e => Nat.lt_irrefl _ (e ▸ h1)
    have hmem := next_mem lo hi hc
    exact ⟨h1, flip_lt (strict _ _ hmem ne)
      (fun bad => Nat.not_le_of_lt (Nat.lt_succ_self q) ((h _ _ hmem).mp bad))⟩
  obtain ⟨a1,a2⟩ := either a y t tlo thi ht
  obtain ⟨b1,b2⟩ := either y b s slo shi hs
  exact ⟨a1,a2,b1,b2⟩

private theorem strip_of_two_tests {m} {B : Box} {p : Profile m} {w : Assignment m}
    {a b : Fin m} {t : Nat}
    (sc : SingleCrossing B p) (strict : Strict B p) (can : Canonical B p w)
    (hc : B.left ≤ B.right) (lo : B.top ≤ t) (hi : t < B.bot)
    (ha : Active B w a) (hb : Active B w b)
    (orig : p B.top B.left a < p B.top B.left b)
    (h1 : p t B.left a < p t B.left b)
    (h2 : p (t+1) B.left b < p (t+1) B.left a) : Horizontal B p a b t := by
  have hmem : B.Has t B.left := ⟨lo, Nat.le_of_lt hi, Nat.le_refl _, hc⟩
  have hmem' := next_mem lo hi hc
  rcases active_strip sc strict can (Nat.le_trans lo (Nat.le_of_lt hi)) hc orig ha hb with
    ⟨q,_,_,hq⟩ | ⟨q,_,_,hq⟩
  · have tq := (hq _ _ hmem).mp h1
    have qt : q ≤ t := Nat.le_of_lt_succ (Nat.lt_of_not_ge (fun bad =>
      Nat.lt_asymm h2 ((hq _ _ hmem').mpr bad)))
    exact Nat.le_antisymm qt tq ▸ hq
  · exact False.elim (Nat.lt_asymm h2 ((hq _ _ hmem').mpr ((hq _ _ hmem).mp h1)))

private def VariesByCol {m} (B : Box) (p : Profile m) (y u : Fin m) : Prop :=
  ∀ i, B.top ≤ i → i ≤ B.bot →
    ∃ j j', B.Has i j ∧ B.Has i j' ∧ p i j y < p i j u ∧ p i j' u < p i j' y

private theorem overlap_varies {m} {B : Box} {p : Profile m} {w : Assignment m}
    {y u : Fin m} {i j j' : Nat} (sc : SingleCrossing B p) (strict : Strict B p)
    (can : Canonical B p w) (h : B.Has i j) (h' : B.Has i j')
    (hy : w i j = y) (hu : w i j' = u) (ne : y ≠ u) : VariesByCol B p y u := by
  have hr := Nat.le_trans h.1 h.2.1
  have hc := Nat.le_trans h.2.2.1 h.2.2.2
  have origin : B.Has B.top B.left := ⟨Nat.le_refl _, hr, Nat.le_refl _, hc⟩
  have ly := winner_lt can h hy ⟨i,j',h',hu⟩ ne
  have lu := winner_lt can h' hu ⟨i,j,h,hy⟩ (Ne.symm ne)
  rcases strict _ _ origin ne with orig | orig
  · rcases pair_strip sc strict hr hc orig ⟨i,j',h',lu⟩ with ⟨q,_,_,hq⟩ | ⟨q,lo,hi,hq⟩
    · exact False.elim (Nat.lt_asymm lu ((hq _ _ h').mpr ((hq _ _ h).mp ly)))
    · intro v vl vh
      have l : B.Has v B.left := ⟨vl,vh,Nat.le_refl _,hc⟩
      have r : B.Has v B.right := ⟨vl,vh,hc,Nat.le_refl _⟩
      exact ⟨_,_,l,r,(hq _ _ l).mpr lo,
        flip_lt (strict _ _ r ne) (fun bad => Nat.not_le_of_lt hi ((hq _ _ r).mp bad))⟩
  · rcases pair_strip sc strict hr hc orig ⟨i,j,h,ly⟩ with ⟨q,_,_,hq⟩ | ⟨q,lo,hi,hq⟩
    · exact False.elim (Nat.lt_asymm ly ((hq _ _ h).mpr ((hq _ _ h').mp lu)))
    · intro v vl vh
      have l : B.Has v B.left := ⟨vl,vh,Nat.le_refl _,hc⟩
      have r : B.Has v B.right := ⟨vl,vh,hc,Nat.le_refl _⟩
      exact ⟨_,_,r,l,flip_lt (strict _ _ r (Ne.symm ne))
        (fun bad => Nat.not_le_of_lt hi ((hq _ _ r).mp bad)),(hq _ _ l).mpr lo⟩

private theorem equal_upper_threshold {m} {B : Box} {p : Profile m} {a y u : Fin m} {t q : Nat}
    (vary : VariesByCol B p y u)
    (tlo : B.top ≤ t) (thi : t ≤ B.bot) (qlo : B.top ≤ q) (qhi : q ≤ B.bot)
    (hy : Horizontal B p a y t) (hu : Horizontal B p a u q) : t = q := by
  apply Nat.le_antisymm
  · obtain ⟨j,_,h,_,yu,_⟩ := vary t tlo thi
    exact (hu _ _ h).mp (Nat.lt_trans ((hy _ _ h).mpr (Nat.le_refl _)) yu)
  · obtain ⟨_,j,_,h,_,uy⟩ := vary q qlo qhi
    exact (hy _ _ h).mp (Nat.lt_trans ((hu _ _ h).mpr (Nat.le_refl _)) uy)

private theorem equal_lower_threshold {m} {B : Box} {p : Profile m} {b y u : Fin m} {s q : Nat}
    (vary : VariesByCol B p y u)
    (slo : B.top ≤ s) (shi : s ≤ B.bot) (qlo : B.top ≤ q) (qhi : q ≤ B.bot)
    (hy : Horizontal B p y b s) (hu : Horizontal B p u b q) : s = q := by
  apply Nat.le_antisymm
  · obtain ⟨_,j,_,h,_,uy⟩ := vary s slo shi
    exact (hu _ _ h).mp (Nat.lt_trans uy ((hy _ _ h).mpr (Nat.le_refl _)))
  · obtain ⟨j,_,h,_,yu,_⟩ := vary q qlo qhi
    exact (hy _ _ h).mp (Nat.lt_trans yu ((hu _ _ h).mpr (Nat.le_refl _)))

private theorem horizontal_cut {m} {B : Box} {p : Profile m} {w : Assignment m}
    {a b : Fin m} {r : Nat} (sc : SingleCrossing B p) (strict : Strict B p)
    (can : Canonical B p w) (hc : B.left ≤ B.right)
    (rlo : B.top ≤ r) (rhi : r < B.bot) (ab : Horizontal B p a b r)
    (ha : Active B w a) (hb : Active B w b)
    (above : ∀ y, Active B w y → y ≠ a → p B.top B.left a < p B.top B.left y)
    (below : ∀ y, Active B w y → y ≠ b → p B.top B.left y < p B.top B.left b) :
    ∃ t, B.top ≤ t ∧ t < B.bot ∧ RowCut B w t := by
  letI := crossesDec B w r
  by_cases crossing : Crosses B w r
  · obtain ⟨i,j,i',j',hi,hi',ir,ri',same⟩ := crossing
    let x := w i j
    have hx : Active B w x := ⟨i,j,hi,rfl⟩
    have xa : x ≠ a := by
      intro e
      have ne : a ≠ b := fun h => Nat.lt_irrefl _ (h ▸ ((ab i j hi).mpr ir))
      exact Nat.not_le_of_lt ri' ((ab _ _ hi').mp (winner_lt can hi' (same.symm.trans e) hb ne))
    have xb : x ≠ b := by
      intro e
      have ne : b ≠ a := fun h => Nat.lt_irrefl _ (h ▸ ((ab i j hi).mpr ir))
      exact Nat.lt_asymm (winner_lt can hi e ha ne) ((ab i j hi).mpr ir)
    have hshape := classify sc strict can hc rlo rhi ab ha hb hx (above x hx xa) (below x hx xb)
    have seed : ∃ t s, B.top ≤ t ∧ t < r ∧ r < s ∧ s < B.bot ∧
        Horizontal B p a x t ∧ Horizontal B p x b s := by
      cases hshape with
      | top h =>
        exact False.elim (Nat.not_le_of_lt ri' ((h _ _ hi').mp (winner_lt can hi' same.symm hb xb)))
      | bot h =>
        exact False.elim (Nat.lt_asymm (can i j hi a ha xa) ((h _ _ hi).mpr ir))
      | band t s tlo tr rs shi ay yb =>
        have ti : t < i := Nat.lt_of_not_ge (fun h => Nat.lt_asymm (can i j hi a ha xa) ((ay _ _ hi).mpr h))
        have i's := (yb _ _ hi').mp (winner_lt can hi' same.symm hb xb)
        exact ⟨t,s,tlo,Nat.lt_of_lt_of_le ti ir,Nat.lt_of_lt_of_le ri' i's,shi,ay,yb⟩
    obtain ⟨t,s,tlo,tr,rs,shi,axt,xbs⟩ := seed
    have thi := Nat.lt_trans tr rhi
    have slo := Nat.le_trans rlo (Nat.le_of_lt rs)
    let q := fun v => ∃ j, j ≤ B.right ∧ B.Has v j ∧ Match B p a b (w v j) t s
    have dec (v : Nat) : Decidable (q v) :=
      boundedExistsDec _ (fun j => by
        letI := hasDec B v j
        letI : Decidable (Match B p a b (w v j) t s) :=
          inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
        exact inferInstanceAs (Decidable (B.Has v j ∧ Match B p a b (w v j) t s))) B.right
    have hxq : q i := ⟨j,hi.2.2.2,hi,match_of_two strict hc tlo thi slo shi axt xbs⟩
    obtain ⟨v,vhi,⟨jv,_,hv,mv⟩,minimal⟩ := lower_from_witness q dec B.bot ⟨i,hi.2.1,hxq⟩
    let y := w v jv
    have hy : Active B w y := ⟨v,jv,hv,rfl⟩
    have ya : y ≠ a := fun e => Nat.lt_irrefl _ (e ▸ mv.1)
    have yb : y ≠ b := fun e => Nat.lt_irrefl _ (e ▸ mv.2.2.1)
    have ayt := strip_of_two_tests sc strict can hc tlo thi ha hy (above y hy ya) mv.1 mv.2.1
    have ybs := strip_of_two_tests sc strict can hc slo shi hy hb (below y hy yb) mv.2.2.1 mv.2.2.2
    have tv : t < v := Nat.lt_of_not_ge (fun le => Nat.lt_asymm (can v jv hv a ha ya) ((ayt _ _ hv).mpr le))
    have vpos : 0 < v := Nat.lt_of_le_of_lt (Nat.zero_le t) tv
    have vnext : v-1+1 = v := Nat.succ_pred_eq_of_pos vpos
    have vlo : B.top ≤ v-1 := Nat.le_trans tlo (Nat.le_pred_of_lt tv)
    have vhip : v-1 < B.bot := Nat.lt_of_lt_of_le (Nat.pred_lt (Nat.ne_of_gt vpos)) vhi
    refine ⟨v-1,vlo,vhip,cut_of_no_cross ?_⟩
    intro ⟨k,l,k',l',hk,hk',kle,k'gt,same'⟩
    have kv : k ≤ v := Nat.le_trans kle (Nat.le_of_lt (Nat.pred_lt (Nat.ne_of_gt vpos)))
    have vk' : v ≤ k' := vnext ▸ k'gt
    have hvl : B.Has v l := ⟨hv.1,vhi,hk.2.2.1,hk.2.2.2⟩
    have eq := fiber_interval sc can hk hk' hvl (Or.inl ⟨kv,vk'⟩) (self_between ..) same'
    let u := w v l
    have hu : Active B w u := ⟨v,l,hvl,rfl⟩
    have u_ne_y : u ≠ y := by
      intro e
      have mu : Match B p a b u t s := e.symm ▸ mv
      have earlier : q k := ⟨l,hk.2.2.2,hk,eq ▸ mu⟩
      exact Nat.not_le_of_lt (Nat.lt_of_le_of_lt kle (Nat.pred_lt (Nat.ne_of_gt vpos))) (minimal k hk.2.1 earlier)
    have vary := overlap_varies sc strict can hv hvl rfl rfl (Ne.symm u_ne_y)
    have ua : u ≠ a := by
      intro e
      obtain ⟨j,j',hh,hh',hyu,huy⟩ := vary v hv.1 vhi
      have vt := (ayt v j' hh').mp (e ▸ huy)
      exact Nat.lt_asymm (e ▸ hyu) ((ayt v j hh).mpr vt)
    have ub : u ≠ b := by
      intro e
      obtain ⟨j,j',hh,hh',hyu,huy⟩ := vary v hv.1 vhi
      have vs := (ybs v j hh).mp (e ▸ hyu)
      exact Nat.lt_asymm (e ▸ huy) ((ybs v j' hh').mpr vs)
    have ushape := classify sc strict can hc rlo rhi ab ha hb hu (above u hu ua) (below u hu ub)
    have matchU : Match B p a b u t s := by
      cases ushape with
      | top h =>
        have sr := equal_lower_threshold vary slo (Nat.le_of_lt shi) rlo (Nat.le_of_lt rhi) ybs h
        exact False.elim (Nat.lt_irrefl _ (sr ▸ rs))
      | bot h =>
        have er := equal_upper_threshold vary tlo (Nat.le_of_lt thi) rlo (Nat.le_of_lt rhi) ayt h
        exact False.elim (Nat.lt_irrefl _ (er ▸ tr))
      | band t' s' tlo' tr' rs' shi' a' b' =>
        have te := equal_upper_threshold vary tlo (Nat.le_of_lt thi) tlo'
          (Nat.le_trans tr' (Nat.le_of_lt rhi)) ayt a'
        have se := equal_lower_threshold vary slo (Nat.le_of_lt shi) (Nat.le_trans rlo rs')
          (Nat.le_of_lt shi') ybs b'
        have mu := match_of_two strict hc tlo' (Nat.lt_of_le_of_lt tr' rhi) (Nat.le_trans rlo rs') shi' a' b'
        exact te.symm ▸ se.symm ▸ mu
    have earlier : q k := ⟨l,hk.2.2.2,hk,eq ▸ matchU⟩
    exact Nat.not_le_of_lt (Nat.lt_of_le_of_lt kle (Nat.pred_lt (Nat.ne_of_gt vpos))) (minimal k hk.2.1 earlier)
  · exact ⟨r,rlo,rhi,cut_of_no_cross crossing⟩

private theorem first_cut_or_leaf {m} {B : Box} {p : Profile m} {w : Assignment m}
    (sc : SingleCrossing B p) (strict : Strict B p) (can : Canonical B p w)
    (hr : B.top ≤ B.bot) (hc : B.left ≤ B.right) :
    (∀ i j i' j', B.Has i j → B.Has i' j' → w i j = w i' j') ∨
    (∃ t, B.top ≤ t ∧ t < B.bot ∧ RowCut B w t) ∨
    (∃ t, B.left ≤ t ∧ t < B.right ∧ ColCut B w t) := by
  let a := w B.top B.left
  have orig : B.Has B.top B.left := ⟨Nat.le_refl _, hr, Nat.le_refl _, hc⟩
  have ha : Active B w a := ⟨_,_,orig,rfl⟩
  obtain ⟨b,hb,max⟩ := choose_bottom (p := p) a ha
  have above : ∀ y, Active B w y → y ≠ a → p B.top B.left a < p B.top B.left y :=
    fun y hy ne => can _ _ orig y hy (Ne.symm ne)
  have below : ∀ y, Active B w y → y ≠ b → p B.top B.left y < p B.top B.left b :=
    fun _ hy ne => flip_lt (strict _ _ orig (Ne.symm ne)) (Nat.not_lt_of_ge (max _ hy))
  by_cases e : a = b
  · have all : ∀ i j, B.Has i j → w i j = a := by
      intro i j h
      by_cases ey : w i j = a
      · exact ey
      · have lb := above _ ⟨i,j,h,rfl⟩ ey
        exact False.elim (Nat.not_lt_of_ge (e.symm ▸ max _ ⟨i,j,h,rfl⟩) lb)
    exact Or.inl (fun i j i' j' h h' => (all i j h).trans (all i' j' h').symm)
  · rcases active_strip sc strict can hr hc (above b hb (Ne.symm e)) ha hb with
      ⟨r,rlo,rhi,ht⟩ | ⟨r,rlo,rhi,ht⟩
    · exact Or.inr (Or.inl (horizontal_cut sc strict can hc rlo rhi ht ha hb above below))
    · obtain ⟨t,tlo,thi,cut⟩ := horizontal_cut (swap_sc sc) (swap_strict strict)
        (swap_canonical can) hr rlo rhi (fun i j h => ht j i (swap_has_back h))
        (swap_active.mpr ha) (swap_active.mpr hb)
        (fun y hy => above y (swap_active.mp hy)) (fun y hy => below y (swap_active.mp hy))
      exact Or.inr (Or.inr ⟨t,tlo,thi,fun i j i' j' h h' eq => cut j i j' i' (swap_has h) (swap_has h') eq⟩)

private def Box.Included (S B : Box) : Prop := ∀ i j, S.Has i j → B.Has i j

private theorem restrict_sc {m} {B S : Box} {p : Profile m}
    (inc : S.Included B) (sc : SingleCrossing B p) : SingleCrossing S p := by
  intro a b i j i' j' u v h h' hu hv
  exact sc a b i j i' j' u v (inc i j h) (inc i' j' h') hu hv

private theorem restrict_strict {m} {B S : Box} {p : Profile m}
    (inc : S.Included B) (strict : Strict B p) : Strict S p :=
  fun i j h _ _ ne => strict i j (inc i j h) ne

private theorem restrict_can {m} {B S : Box} {p : Profile m} {w : Assignment m}
    (inc : S.Included B) (can : Canonical B p w) : Canonical S p w :=
  fun i j h a ⟨u,v,hh,e⟩ ne => can i j (inc i j h) a ⟨u,v,inc u v hh,e⟩ ne

-- Core's versions of these arithmetic lemmas use propositional extensionality.
private theorem shorten_end {a b c : Nat} (lo : c ≤ a) (lt : a < b) :
    a - c < b - c := by
  induction c generalizing a b with
  | zero => rw [Nat.sub_zero, Nat.sub_zero]; exact lt
  | succ c ih =>
    cases a with
    | zero => exact False.elim (Nat.not_succ_le_zero _ lo)
    | succ a =>
      cases b with
      | zero => exact False.elim (Nat.not_lt_zero _ lt)
      | succ b =>
        rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]
        exact ih (Nat.le_of_succ_le_succ lo) (Nat.lt_of_succ_lt_succ lt)

private theorem advance_start {k m n : Nat} (hm : k < m) (hn : k < n) :
    m - n < m - k := by
  induction k generalizing m n with
  | zero => rw [Nat.sub_zero]; exact Nat.sub_lt hm hn
  | succ k ih =>
    cases m with
    | zero => exact False.elim (Nat.not_lt_zero _ hm)
    | succ m =>
      cases n with
      | zero => exact False.elim (Nat.not_lt_zero _ hn)
      | succ n =>
        rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]
        exact ih (Nat.lt_of_succ_lt_succ hm) (Nat.lt_of_succ_lt_succ hn)

private def span (B : Box) : Nat := B.bot - B.top + (B.right - B.left)

/-- Every best-in-committee assignment on a finite single-crossing grid admits a
recursive guillotine dissection whose leaves are exactly its nonempty fibers. -/
theorem canonical_laminar {m} (B : Box) (p : Profile m) (w : Assignment m)
    (hr : B.top ≤ B.bot) (hc : B.left ≤ B.right)
    (sc : SingleCrossing B p) (strict : Strict B p) (can : Canonical B p w) : Laminar w B := by
  suffices general : ∀ n : Nat, ∀ S : Box, span S = n →
      S.top ≤ S.bot → S.left ≤ S.right →
      SingleCrossing S p → Strict S p → Canonical S p w → Laminar w S by
    exact general (span B) B rfl hr hc sc strict can
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro S hn hr hc sc strict can
    rcases first_cut_or_leaf sc strict can hr hc with leaf | ⟨t,lo,hi,cut⟩ | ⟨t,lo,hi,cut⟩
    · exact .leaf leaf
    · let U : Box := { S with bot := t }
      let D : Box := { S with top := t+1 }
      have incU : U.Included S := fun _ _ h => ⟨h.1,Nat.le_trans h.2.1 (Nat.le_of_lt hi),h.2.2⟩
      have incD : D.Included S := fun _ _ h => ⟨Nat.le_trans (Nat.le.step lo) h.1,h.2⟩
      have smU : span U < n := hn ▸ Nat.add_lt_add_right (shorten_end lo hi) _
      have smD : span D < n := hn ▸ Nat.add_lt_add_right
        (advance_start (Nat.lt_of_le_of_lt lo hi) (Nat.lt_of_le_of_lt lo (Nat.lt_succ_self t))) _
      exact .row lo hi cut
        (ih _ smU U rfl lo hc (restrict_sc incU sc) (restrict_strict incU strict) (restrict_can incU can))
        (ih _ smD D rfl hi hc (restrict_sc incD sc) (restrict_strict incD strict) (restrict_can incD can))
    · let L : Box := { S with right := t }
      let R : Box := { S with left := t+1 }
      have incL : L.Included S := fun _ _ h => ⟨h.1,h.2.1,h.2.2.1,Nat.le_trans h.2.2.2 (Nat.le_of_lt hi)⟩
      have incR : R.Included S := fun _ _ h => ⟨h.1,h.2.1,Nat.le_trans (Nat.le.step lo) h.2.2.1,h.2.2.2⟩
      have smL : span L < n := hn ▸ Nat.add_lt_add_left (shorten_end lo hi) _
      have smR : span R < n := hn ▸ Nat.add_lt_add_left
        (advance_start (Nat.lt_of_le_of_lt lo hi) (Nat.lt_of_le_of_lt lo (Nat.lt_succ_self t))) _
      exact .col lo hi cut
        (ih _ smL L rfl hr lo (restrict_sc incL sc) (restrict_strict incL strict) (restrict_can incL can))
        (ih _ smR R rfl hr hi (restrict_sc incR sc) (restrict_strict incR strict) (restrict_can incR can))

#print axioms canonical_laminar
#print axioms horizontal_cut
#print axioms first_cut_or_leaf
#print axioms choose_bottom
#print axioms lower_from_witness
#print axioms classify
#print axioms pair_strip
#print axioms fiber_interval

end SCG

namespace SCG

/-- A list of at most k candidates covers all representatives used on the grid. -/
def Feasible {m} (B : Box) (k : Nat) (w : Assignment m) : Prop :=
  ∃ committee : List (Fin m), committee.length ≤ k ∧
    ∀ i j, B.Has i j → w i j ∈ committee

private def best {m} (score : Fin m → Nat) (a : Fin m) (committee : List (Fin m)) : Fin m :=
  match committee with
  | [] => a
  | b :: rest => best score (if score b ≤ score a then b else a) rest

private theorem best_spec {m} (score : Fin m → Nat) (a : Fin m) (committee : List (Fin m)) :
    (best score a committee = a ∨ best score a committee ∈ committee) ∧
    score (best score a committee) ≤ score a ∧
    ∀ b, b ∈ committee → score (best score a committee) ≤ score b := by
  induction committee generalizing a with
  | nil => exact ⟨Or.inl rfl, Nat.le_refl _, fun _ h => nomatch h⟩
  | cons head rest ih =>
    by_cases h : score head ≤ score a
    · have eq : best score a (head :: rest) = best score head rest :=
        by rw [best, if_pos h]
      obtain ⟨hm,hmin,hrest⟩ := ih head
      rw [eq]
      exact ⟨Or.inr (hm.elim (fun e => e.symm ▸ List.Mem.head _) (List.Mem.tail head)),
        Nat.le_trans hmin h, fun _ hb => by
          cases hb with
          | head => exact hmin
          | tail _ hm => exact hrest _ hm⟩
    · have eq : best score a (head :: rest) = best score a rest :=
        by rw [best, if_neg h]
      obtain ⟨hm,hmin,hrest⟩ := ih a
      rw [eq]
      exact ⟨hm.elim Or.inl (fun h => Or.inr (List.Mem.tail head h)), hmin, fun _ hb => by
        cases hb with
        | head => exact Nat.le_trans hmin (Nat.le_of_lt (Nat.lt_of_not_ge h))
        | tail _ hm => exact hrest _ hm⟩

/-- Canonicalization preserves the candidate budget and weakly improves every
voter's rank. The cost comparison therefore applies to any objective monotone
under pointwise rank improvement, including any consistent additive cost. -/
theorem laminar_optimum {m} {Cost : Type u} (B : Box) (p : Profile m) (k : Nat)
    (w : Assignment m) (value : Assignment m → Cost) (leCost : Cost → Cost → Prop)
    (trans : ∀ ⦃x y z⦄, leCost x y → leCost y z → leCost x z)
    (monotone : ∀ x y, (∀ i j, B.Has i j → p i j (x i j) ≤ p i j (y i j)) →
      leCost (value x) (value y))
    (hr : B.top ≤ B.bot) (hc : B.left ≤ B.right) (sc : SingleCrossing B p)
    (strict : Strict B p) (feasible : Feasible B k w)
    (optimal : ∀ x, Feasible B k x → leCost (value w) (value x)) :
    ∃ z, Feasible B k z ∧ Laminar z B ∧ ∀ x, Feasible B k x → leCost (value z) (value x) := by
  obtain ⟨committee,hlen,cover⟩ := feasible
  let z := fun i j => best (p i j) (w i j) committee
  have coverZ : ∀ i j, B.Has i j → z i j ∈ committee := by
    intro i j h
    change best (p i j) (w i j) committee ∈ committee
    exact (best_spec (p i j) (w i j) committee).1.elim (fun e => e.symm ▸ cover i j h) id
  have hz : Canonical B p z := by
    intro i j h a ⟨i',j',h',e⟩ ne
    have mem : a ∈ committee := e ▸ coverZ i' j' h'
    have hle := (best_spec (p i j) (w i j) committee).2.2 a mem
    exact flip_lt (strict i j h (Ne.symm ne)) (Nat.not_lt_of_ge hle)
  have improve := monotone z w (fun i j _ => (best_spec (p i j) (w i j) committee).2.1)
  exact ⟨z,⟨committee,hlen,coverZ⟩,canonical_laminar B p z hr hc sc strict hz,
    fun x hx => trans improve (optimal x hx)⟩

#print axioms laminar_optimum

end SCG
