module

public import OriginalClaim

@[expose] public section

-- sprint: S64
-- Extends the construction and partial formalization from the preceding Lane B run.

open OMA.S_mo_349186

lemma mo349186_atoms_tail {A B : OrderData} {r : Challenge × ℕ} {h : History}
    (ha : agreesOnAtoms A B (r :: h) = true) :
    agreesOnAtoms A B h = true := by
  unfold agreesOnAtoms at *
  rw [List.all_eq_true] at ha ⊢
  intro i hi
  have hh := ha i (List.mem_cons_of_mem _ hi)
  rw [List.all_eq_true] at hh ⊢
  exact fun j hj => hh j (List.mem_cons_of_mem _ hj)

lemma mo349186_atoms_reachable (X : ComputableWellOrder) {A B : OrderData}
    {s : History × Challenge → ℕ}
    (win : ∀ h : History, Follows X.order A B s h →
      (∀ m : Challenge, legalChallenge X.order A B h m = true →
        legalReply A B m (s (h, m)) = true) ∧
      ((¬ ∃ m : Challenge, legalChallenge X.order A B h m = true) →
        agreesOnAtoms A B h = true))
    {h : History} (hh : Follows X.order A B s h) :
    agreesOnAtoms A B h = true := by
  classical
  have step : ∀ x : X.order.Domain, ∀ (r : Challenge × ℕ) (h : History),
      r.1.1 = x.val → Follows X.order A B s (r :: h) →
      agreesOnAtoms A B (r :: h) = true := by
    intro x
    induction x using X.wellOrder.wf.induction with
    | h x ih =>
      intro r h hx hr
      by_cases moves : ∃ m : Challenge, legalChallenge X.order A B (r :: h) m = true
      · obtain ⟨m, hm⟩ := moves
        have pair := (win (r :: h) hr).1 m hm
        have hf := Follows.next hr hm pair
        have hm' : (X.order.contains m.1 && (r :: h).all
              (fun q => X.order.precedes (m.1, q.1.1))) = true := by
          exact (Bool.and_eq_true_iff.mp hm).1
        obtain ⟨hy, hprev⟩ := Bool.and_eq_true_iff.mp hm'
        let y : X.order.Domain := ⟨m.1, hy⟩
        have hyx : X.order.lt y x := by
          change X.order.precedes (m.1, x.val) = true
          rw [← hx]
          exact List.all_eq_true.mp hprev r (by simp)
        exact mo349186_atoms_tail (ih y hyx _ _ rfl hf)
      · exact (win (r :: h) hr).2 moves
  cases h with
  | nil => rfl
  | cons r h =>
    have hc : X.order.contains r.1.1 = true := by
      cases hh with
      | next _ hm _ =>
        exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hm).1).1
    exact step ⟨_, hc⟩ _ _ rfl hh

lemma mo349186_computable_eqZero : Computable (fun n : ℕ => decide (n = 0)) := by
  obtain ⟨d, h⟩ := (@Primrec.eq ℕ _)
  have hd : d = (fun p : ℕ × ℕ => Nat.decEq p.1 p.2) :=
    Subsingleton.elim _ _
  subst d
  exact h.to_comp.comp (Computable.id.pair (Computable.const 0))

def mo349186_addTopData (A : OrderData) : OrderData :=
  ⟨fun n => bif decide (n = 0) then true else A.contains n.pred,
    fun p => bif decide (p.1 = 0) then false else
      bif decide (p.2 = 0) then true else A.precedes (p.1.pred, p.2.pred)⟩

def mo349186_old (A : OrderData) (a : A.Domain) : (mo349186_addTopData A).Domain :=
  ⟨a.val.succ, by simpa [mo349186_addTopData] using a.property⟩

def mo349186_top (A : OrderData) : (mo349186_addTopData A).Domain :=
  ⟨0, rfl⟩

lemma mo349186_old_lt_iff (A : OrderData) (a b : A.Domain) :
    (mo349186_addTopData A).lt (mo349186_old A a) (mo349186_old A b) ↔ A.lt a b := by
  simp [mo349186_old, mo349186_addTopData, OrderData.lt]

lemma mo349186_addTop_cases (A : OrderData) (a : (mo349186_addTopData A).Domain) :
    a = mo349186_top A ∨ ∃ b : A.Domain, a = mo349186_old A b := by
  obtain ⟨n, hn⟩ := a
  cases n with
  | zero => exact Or.inl (Subtype.ext rfl)
  | succ n =>
    have h : A.contains n = true := by simpa [mo349186_addTopData] using hn
    exact Or.inr ⟨⟨n, h⟩, Subtype.ext rfl⟩

lemma mo349186_old_lt_top (A : OrderData) (a : A.Domain) :
    (mo349186_addTopData A).lt (mo349186_old A a) (mo349186_top A) := by
  simp [OrderData.lt, mo349186_addTopData, mo349186_old, mo349186_top]

lemma mo349186_top_not_lt (A : OrderData) (a : (mo349186_addTopData A).Domain) :
    ¬ (mo349186_addTopData A).lt (mo349186_top A) a := by
  simp [OrderData.lt, mo349186_addTopData, mo349186_top]

def mo349186_addTop (A : ComputableWellOrder) : ComputableWellOrder where
  order := mo349186_addTopData A.order
  computableContains := mo349186_computable_eqZero.cond (Computable.const true)
    (A.computableContains.comp Primrec.pred.to_comp)
  computablePrecedes := (mo349186_computable_eqZero.comp Computable.fst).cond
    (Computable.const false) ((mo349186_computable_eqZero.comp Computable.snd).cond
      (Computable.const true) (A.computablePrecedes.comp
        ((Primrec.pred.to_comp.comp Computable.fst).pair
          (Primrec.pred.to_comp.comp Computable.snd))))
  wellOrder := {
    trichotomous := by
      intro a b hab hba
      rcases mo349186_addTop_cases A.order a with rfl | ⟨a, rfl⟩ <;>
        rcases mo349186_addTop_cases A.order b with rfl | ⟨b, rfl⟩
      · rfl
      · exact (hba (mo349186_old_lt_top _ _)).elim
      · exact (hab (mo349186_old_lt_top _ _)).elim
      · congr 1
        exact A.wellOrder.trichotomous a b
          (fun h => hab ((mo349186_old_lt_iff _ _ _).mpr h))
          (fun h => hba ((mo349186_old_lt_iff _ _ _).mpr h))
    wf := by
      have hOld (a : A.order.Domain) :
          Acc (mo349186_addTopData A.order).lt (mo349186_old A.order a) := by
        induction a using A.wellOrder.wf.induction with
        | h a ih =>
          apply Acc.intro
          intro b hb
          rcases mo349186_addTop_cases A.order b with rfl | ⟨b, rfl⟩
          · exact (mo349186_top_not_lt _ _ hb).elim
          · exact ih b ((mo349186_old_lt_iff _ _ _).mp hb)
      constructor
      intro a
      rcases mo349186_addTop_cases A.order a with rfl | ⟨a, rfl⟩
      · apply Acc.intro
        intro b hb
        rcases mo349186_addTop_cases A.order b with rfl | ⟨b, rfl⟩
        · exact (mo349186_top_not_lt _ _ hb).elim
        · exact hOld b
      · exact hOld a }

lemma mo349186_lt_addTop (A : ComputableWellOrder) :
    A.orderType < (mo349186_addTop A).orderType := by
  letI := A.wellOrder
  letI := (mo349186_addTop A).wellOrder
  let e : A.order.lt ↪r (mo349186_addTop A).order.lt :=
    ⟨⟨mo349186_old A.order, fun a b h =>
        Subtype.ext (Nat.succ.inj (congrArg Subtype.val h))⟩,
      fun {a b} => mo349186_old_lt_iff A.order a b⟩
  let f : PrincipalSeg A.order.lt (mo349186_addTop A).order.lt := {
    toRelEmbedding := e
    top := mo349186_top A.order
    mem_range_iff_rel' b := by
      rcases mo349186_addTop_cases A.order b with rfl | ⟨a, rfl⟩
      · refine iff_of_false ?_ (mo349186_top_not_lt _ _)
        rintro ⟨a, ha⟩
        exact Nat.succ_ne_zero _ (congrArg Subtype.val ha)
      · exact iff_of_true ⟨a, rfl⟩ (mo349186_old_lt_top _ _) }
  rw [ComputableWellOrder.orderType, ComputableWellOrder.orderType]
  rw [← Ordinal.typein_top f]
  exact Ordinal.typein_lt_type _ _

lemma mo349186_lt_churchKleene (A : ComputableWellOrder) :
    A.orderType < churchKleene :=
  (mo349186_lt_addTop A).trans_le
    (Ordinal.le_iSup ComputableWellOrder.orderType (mo349186_addTop A))

lemma mo349186_prim_lt : Primrec (fun p : ℕ × ℕ => decide (p.1 < p.2)) := by
  obtain ⟨d, h⟩ := Primrec.nat_lt
  have hd : d = (fun p : ℕ × ℕ => Nat.decLt p.1 p.2) :=
    Subsingleton.elim _ _
  subst d
  exact h

def mo349186_natOrder : OrderData :=
  ⟨fun _ => true, fun p => decide (p.1 < p.2)⟩

def mo349186_natClock : ComputableWellOrder where
  order := mo349186_natOrder
  computableContains := Computable.const true
  computablePrecedes := mo349186_prim_lt.to_comp
  wellOrder := {
    trichotomous a b hab hba := by
      apply Subtype.ext
      have hl : ¬ a.val < b.val := by simpa [OrderData.lt, mo349186_natOrder] using hab
      have hg : ¬ b.val < a.val := by simpa [OrderData.lt, mo349186_natOrder] using hba
      omega
    wf := by
      apply Subrelation.wf _ (InvImage.wf Subtype.val Nat.lt_wfRel.wf)
      intro a b h
      change a.val < b.val
      exact of_decide_eq_true h }

def mo349186_clock : ComputableWellOrder :=
  mo349186_addTop (mo349186_addTop (mo349186_addTop mo349186_natClock))

lemma mo349186_clock_contains (k : ℕ) : mo349186_clock.order.contains k = true := by
  obtain _ | ⟨_ | ⟨_ | k⟩⟩ := k <;> simp [mo349186_clock, mo349186_addTop,
    mo349186_addTopData, mo349186_natClock, mo349186_natOrder]

lemma mo349186_clock_01 : mo349186_clock.order.precedes (1, 0) = true := rfl
lemma mo349186_clock_02 : mo349186_clock.order.precedes (2, 0) = true := rfl
lemma mo349186_clock_12 : mo349186_clock.order.precedes (2, 1) = true := rfl

lemma mo349186_clock_fin (k t : ℕ) (ht : t < 3 ∨ k + 3 < t) :
    mo349186_clock.order.precedes (k + 3, t) = true := by
  obtain _ | ⟨_ | ⟨_ | t⟩⟩ := t <;>
    simp [mo349186_clock, mo349186_addTop, mo349186_addTopData,
      mo349186_natClock, mo349186_natOrder]
  omega

lemma mo349186_atom_lt {A B : OrderData} {h : History} {r t : Challenge × ℕ}
    (hat : agreesOnAtoms A B h = true) (hr : r ∈ h) (ht : t ∈ h) :
    A.precedes ((pairedElements r).1, (pairedElements t).1) =
      B.precedes ((pairedElements r).2, (pairedElements t).2) := by
  unfold agreesOnAtoms at hat
  have hv := List.all_eq_true.mp (List.all_eq_true.mp hat r hr) t ht
  exact eq_of_beq ((Bool.and_eq_true_iff.mp hv).2)

lemma mo349186_atom_eq {A B : OrderData} {h : History} {r t : Challenge × ℕ}
    (hat : agreesOnAtoms A B h = true) (hr : r ∈ h) (ht : t ∈ h) :
    (pairedElements r).1 = (pairedElements t).1 ↔
      (pairedElements r).2 = (pairedElements t).2 := by
  unfold agreesOnAtoms at hat
  have hv := List.all_eq_true.mp (List.all_eq_true.mp hat r hr) t ht
  have he := eq_of_beq ((Bool.and_eq_true_iff.mp hv).1)
  exact ⟨fun e => eq_of_beq (he ▸ beq_of_eq e),
    fun e => eq_of_beq (he.symm ▸ beq_of_eq e)⟩

lemma mo349186_legal (X A B : OrderData) (h : History) (k : ℕ) (side : Bool)
    (a : ℕ) (hk : X.contains k = true)
    (hc : ∀ r ∈ h, X.precedes (k, r.1.1) = true)
    (ha : (if side then A else B).contains a = true) :
    legalChallenge X A B h (k, side, a) = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨hk, List.all_eq_true.mpr hc⟩, ha⟩

def mo349186_side (side : Bool) (p : ℕ × ℕ) : ℕ :=
  if side then p.1 else p.2

structure Mo349186Play (A B : OrderData) (s : History × Challenge → ℕ) : Prop where
  reply : ∀ h : History, Follows mo349186_clock.order A B s h →
    ∀ m : Challenge, legalChallenge mo349186_clock.order A B h m = true →
      legalReply A B m (s (h, m)) = true
  atoms : ∀ h : History, Follows mo349186_clock.order A B s h →
    agreesOnAtoms A B h = true

lemma mo349186_playList {A B : OrderData} {s : History × Challenge → ℕ}
    (win : Mo349186Play A B s) (side : Bool) (l : List ℕ)
    (hl : ∀ a ∈ l, (if side then A else B).contains a = true)
    (h : History) (hh : Follows mo349186_clock.order A B s h)
    (hr : ∀ r ∈ h, r.1.1 < 3 ∨ l.length + 2 < r.1.1) :
    ∃ h' : History, Follows mo349186_clock.order A B s h' ∧ h ⊆ h' ∧
      ∀ a ∈ l, ∃ r ∈ h', mo349186_side side (pairedElements r) = a ∧
        (if side then B else A).contains (mo349186_side (!side) (pairedElements r)) = true := by
  induction l generalizing h with
  | nil => exact ⟨h, hh, List.Subset.refl _, by simp⟩
  | cons a l ih =>
    let k := l.length + 3
    let m : Challenge := (k, side, a)
    have hm : legalChallenge mo349186_clock.order A B h m = true :=
      mo349186_legal _ _ _ _ _ _ _ (mo349186_clock_contains _) (fun r hr' =>
        mo349186_clock_fin _ _ (by simpa [k, Nat.add_assoc] using hr r hr'))
        (hl a (by simp))
    have reply := win.reply h hh m hm
    let r : Challenge × ℕ := (m, s (h, m))
    obtain ⟨h', hf, hs, hp⟩ := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
      (r :: h) (Follows.next hh hm reply) (by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact Or.inr (by change l.length + 2 < k; omega)
        · exact (hr q hq).imp_right (by simp only [List.length_cons]; omega))
    refine ⟨h', hf, fun q hq => hs (List.mem_cons_of_mem _ hq), ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · refine ⟨r, hs (by simp), ?_⟩
      cases side <;> exact ⟨rfl, reply⟩
    · exact hp b hb

def mo349186_gap (A : OrderData) (a b : ℕ) : Set ℕ :=
  {x | A.contains x = true ∧ A.precedes (a, x) = true ∧ A.precedes (x, b) = true}

lemma mo349186_gap_le {A B : OrderData} {s : History × Challenge → ℕ}
    (win : Mo349186Play A B s) (side : Bool)
    {h : History} (hh : Follows mo349186_clock.order A B s h)
    (ready : ∀ q ∈ h, q.1.1 < 3)
    {r t : Challenge × ℕ} (hr : r ∈ h) (ht : t ∈ h) :
    (mo349186_gap (if side then A else B) (mo349186_side side (pairedElements r))
      (mo349186_side side (pairedElements t))).encard ≤
    (mo349186_gap (if side then B else A) (mo349186_side (!side) (pairedElements r))
      (mo349186_side (!side) (pairedElements t))).encard := by
  classical
  let S := mo349186_gap (if side then A else B) (mo349186_side side (pairedElements r))
    (mo349186_side side (pairedElements t))
  let T := mo349186_gap (if side then B else A) (mo349186_side (!side) (pairedElements r))
    (mo349186_side (!side) (pairedElements t))
  change S.encard ≤ T.encard
  by_contra! hlt
  have hf : T.encard ≠ ⊤ := ne_of_lt (hlt.trans_le le_top)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hf
  have hnS : ((n + 1 : ℕ) : ℕ∞) ≤ S.encard := by
    have he : (n : ℕ∞) < S.encard := hn ▸ hlt
    simpa using Order.succ_le_of_lt he
  obtain ⟨U, hUS, hU⟩ := Set.exists_subset_encard_eq hnS
  have hfin : U.Finite := by
    by_contra hnfin
    have := Set.encard_eq_top_iff.mpr hnfin
    simp [hU] at this
  let l := hfin.toFinset.toList
  have hl : ∀ a ∈ l, (if side then A else B).contains a = true := by
    intro a ha
    exact (hUS (by simpa [l] using ha)).1
  obtain ⟨h', hh', hs, hp⟩ :=
    mo349186_playList win side l hl h hh (fun q hq => Or.inl (ready q hq))
  have pick (x : U) : ∃ q ∈ h', mo349186_side side (pairedElements q) = x.val ∧
      (if side then B else A).contains (mo349186_side (!side) (pairedElements q)) = true :=
    hp _ (by simpa [l] using x.property)
  choose q hq hqa hqb using pick
  have hat := win.atoms h' hh'
  have mapMem (x : U) : mo349186_side (!side) (pairedElements (q x)) ∈ T := by
    obtain ⟨_, hx₁, hx₂⟩ := hUS x.property
    have p₁ := mo349186_atom_lt hat (hs hr) (hq x)
    have p₂ := mo349186_atom_lt hat (hq x) (hs ht)
    refine ⟨hqb x, ?_, ?_⟩ <;> cases side <;>
      simp only [mo349186_side, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte] at * <;> grind
  let f : U → T := fun x => ⟨_, mapMem x⟩
  have hinj : Function.Injective f := by
    intro x y he
    have he' := congrArg Subtype.val he
    have he'' := mo349186_atom_eq hat (hq x) (hq y)
    apply Subtype.ext
    cases side <;> simp only [f, mo349186_side, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte] at * <;> grind
  have hc : U.encard ≤ T.encard := ENat.card_le_card_of_injective hinj
  rw [hU, ← hn] at hc
  have hNat : n + 1 ≤ n := by exact_mod_cast hc
  omega

lemma mo349186_gap_eq {A B : OrderData} {s : History × Challenge → ℕ}
    (win : Mo349186Play A B s)
    {h : History} (hh : Follows mo349186_clock.order A B s h)
    (ready : ∀ q ∈ h, q.1.1 < 3)
    {r t : Challenge × ℕ} (hr : r ∈ h) (ht : t ∈ h) :
    (mo349186_gap A (pairedElements r).1 (pairedElements t).1).encard =
      (mo349186_gap B (pairedElements r).2 (pairedElements t).2).encard :=
  le_antisymm (mo349186_gap_le win true hh ready hr ht)
    (mo349186_gap_le win false hh ready hr ht)

lemma mo349186_comp_add : Computable (fun p : ℕ × ℕ => p.1 + p.2) :=
  Primrec.nat_add.to_comp
lemma mo349186_comp_sub : Computable (fun p : ℕ × ℕ => p.1 - p.2) :=
  Primrec.nat_sub.to_comp
lemma mo349186_comp_mul : Computable (fun p : ℕ × ℕ => p.1 * p.2) :=
  Primrec.nat_mul.to_comp
lemma mo349186_comp_div : Computable (fun p : ℕ × ℕ => p.1 / p.2) :=
  Primrec.nat_div.to_comp
lemma mo349186_comp_and : Computable (fun p : Bool × Bool => p.1 && p.2) :=
  Primrec.and.to_comp
lemma mo349186_comp_pair : Computable (fun p : ℕ × ℕ => Nat.pair p.1 p.2) :=
  Primrec.encode.to_comp
def mo349186_walk (f : ℕ → ℕ × ℕ) (x n : ℕ) : ℕ :=
  Nat.rec x (fun _ y => (f y).1) n

lemma mo349186_walk_computable {f : ℕ → ℕ × ℕ} (hf : Computable f) :
    Computable (fun p : ℕ × ℕ => mo349186_walk f p.1 p.2) :=
  Computable.nat_rec Computable.snd Computable.fst
    (((Computable.fst.comp hf).comp (Computable.snd.comp Computable.snd)).to₂)

def mo349186_recover (i j : ℕ) (f : ℕ → ℕ × ℕ) (x T : ℕ) : ℕ :=
  Nat.rec 0 (fun k r => (j * r + (f (mo349186_walk f x (T - (k + 1)))).2) / i) T

lemma mo349186_recover_computable (i j : ℕ) {f : ℕ → ℕ × ℕ} (hf : Computable f) :
    Computable (fun p : ℕ × ℕ => mo349186_recover i j f p.1 p.2) := by
  let input : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun p => p.1.1
  let fuel : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun p => p.1.2
  let index : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun p => p.2.1
  let acc : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun p => p.2.2
  have ci : Computable input := Computable.fst.comp Computable.fst
  have cf : Computable fuel := Computable.snd.comp Computable.fst
  have ck : Computable index := Computable.fst.comp Computable.snd
  have ca : Computable acc := Computable.snd.comp Computable.snd
  have cd := mo349186_comp_sub.comp
    (cf.pair (Primrec.succ.to_comp.comp ck))
  have cy := hf.comp (mo349186_walk_computable hf |>.comp (ci.pair cd))
  have cm := mo349186_comp_mul.comp ((Computable.const j).pair ca)
  have cs := mo349186_comp_add.comp (cm.pair (Computable.snd.comp cy))
  exact Computable.nat_rec Computable.snd (Computable.const 0)
    ((mo349186_comp_div.comp (cs.pair (Computable.const i))).to₂)

structure Mo349186Labels where
  valid : ℕ → Bool
  cvalid : Computable valid
  before : ℕ × ℕ → Bool
  cbefore : Computable before
  rank : ℕ → ℕ
  bound : ℕ → ℕ
  cbound : Computable bound
  rank_invalid : ∀ x, valid x = false → rank x = 0
  rank_bound : ∀ x, rank x ≤ bound x
  rank_inj : ∀ x y, valid x = true → valid y = true → rank x = rank y → x = y
  rank_onto : ∀ n, ∃ x, valid x = true ∧ rank x = n
  rank_cmp : ∀ x y, valid x = true → valid y = true →
    (before (x, y) = true ↔ rank x < rank y)
  rank_noncomp : ¬ Computable rank

lemma mo349186_labels_separate (L : Mo349186Labels) {i j : ℕ} (hi : 0 < i)
    (hij : i < j) {f : ℕ → ℕ × ℕ} (hf : Computable f)
    (ok : ∀ x, L.valid x = true →
      L.valid (f x).1 = true ∧ (f x).2 < j ∧
        i * L.rank x = j * L.rank (f x).1 + (f x).2) : False := by
  have noninc {x : ℕ} (hx : L.valid x = true) :
      L.rank (f x).1 ≤ L.rank x := by
    have := (ok x hx).2.2
    nlinarith
  have dec {x : ℕ} (hx : L.valid x = true) (hr : 0 < L.rank x) :
      L.rank (f x).1 < L.rank x := by
    have := (ok x hx).2.2
    by_contra! h
    have he := le_antisymm (noninc hx) h
    rw [he] at this
    nlinarith
  have validWalk {x : ℕ} (hx : L.valid x = true) (n : ℕ) :
      L.valid (mo349186_walk f x n) = true := by
    induction n with
    | zero => exact hx
    | succ n ih => exact (ok _ ih).1
  have walkBound {x : ℕ} (hx : L.valid x = true) (n : ℕ) :
      L.rank (mo349186_walk f x n) ≤ L.rank x - n := by
    induction n with
    | zero => simp [mo349186_walk]
    | succ n ih =>
      change L.rank (f (mo349186_walk f x n)).1 ≤ L.rank x - (n+1)
      by_cases hh : 0 < L.rank (mo349186_walk f x n)
      · have := dec (validWalk hx n) hh
        omega
      · have := noninc (validWalk hx n)
        omega
  have recover {x : ℕ} (hx : L.valid x = true) (T : ℕ) (hT : L.rank x ≤ T)
      (k : ℕ) (hk : k ≤ T) :
      (Nat.rec 0 (fun q r => (j * r +
        (f (mo349186_walk f x (T - (q + 1)))).2) / i) k) =
        L.rank (mo349186_walk f x (T - k)) := by
    induction k with
    | zero =>
      have := walkBound hx T
      simp only [Nat.rec_zero, Nat.sub_zero]
      omega
    | succ k ih =>
      change (j * _ + (f (mo349186_walk f x (T - (k + 1)))).2) / i = _
      rw [ih (by omega)]
      let n := T - (k + 1)
      have hn : T - k = n + 1 := by dsimp [n]; omega
      rw [hn]
      change (j * L.rank (f (mo349186_walk f x n)).1 +
        (f (mo349186_walk f x n)).2) / i = L.rank (mo349186_walk f x n)
      rw [← (ok _ (validWalk hx n)).2.2, Nat.mul_comm, Nat.mul_div_cancel _ hi]
  apply L.rank_noncomp
  have hc := (mo349186_recover_computable i j hf).comp (Computable.id.pair L.cbound)
  have hc' := L.cvalid.cond hc (Computable.const 0)
  convert hc' using 1
  funext x
  cases h : L.valid x with
  | false => simpa [h] using L.rank_invalid x h
  | true =>
    have hr := recover h (L.bound x) (L.rank_bound x) (L.bound x) le_rfl
    simpa [h, mo349186_recover, mo349186_walk] using hr.symm
open Nat.Partrec

lemma mo349186_prim_eq {T : Type} [Primcodable T] [DecidableEq T] :
    Primrec (fun p : T × T => decide (p.1 = p.2)) := by
  let dEq : DecidableEq T := inferInstance
  obtain ⟨d, hc⟩ := (@Primrec.eq T _)
  have he : d = fun p : T × T => dEq p.1 p.2 := by
    exact Subsingleton.elim _ _
  subst d
  exact hc

def mo349186_code (n : ℕ) : Code :=
  (Encodable.decode (α := Code) n).getD Code.zero

lemma mo349186_code_comp : Computable mo349186_code :=
  (Primrec.option_getD.comp Primrec.decode (Primrec.const Code.zero)).to_comp

def mo349186_eval0 (n k : ℕ) : Bool :=
  decide (Code.evaln k (mo349186_code n) n = some 0)

lemma mo349186_eval0_comp : Computable (fun p : ℕ × ℕ => mo349186_eval0 p.1 p.2) := by
  have hc := Code.primrec_evaln.to_comp.comp
    ((Computable.snd.pair (mo349186_code_comp.comp Computable.fst)).pair Computable.fst)
  exact mo349186_prim_eq.to_comp.comp (hc.pair (Computable.const (some 0)))

def mo349186_halts (n : ℕ) : Prop :=
  0 ∈ (mo349186_code n).eval n

lemma mo349186_no_halt_decider (f : ℕ → ℕ) (hf : Computable f)
    (test : ∀ n, f n = 0 ↔ ¬ mo349186_halts n) : False := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp hf.partrec
  let n := Encodable.encode c
  have hn : mo349186_halts n ↔ f n = 0 := by
    simp [mo349186_halts, n, mo349186_code, Encodable.encodek, hc, eq_comm]
  have h := (hn.trans (test n))
  tauto

def mo349186_first (n k : ℕ) : Bool :=
  mo349186_eval0 n k && (bif decide (k = 0) then true else !mo349186_eval0 n k.pred)

lemma mo349186_first_comp : Computable (fun p : ℕ × ℕ => mo349186_first p.1 p.2) := by
  have cp := mo349186_eval0_comp.comp
    (Computable.fst.pair (Primrec.pred.to_comp.comp Computable.snd))
  exact mo349186_comp_and.comp (mo349186_eval0_comp.pair
    ((mo349186_computable_eqZero.comp Computable.snd).cond (Computable.const true)
      (Primrec.not.to_comp.comp cp)))

lemma mo349186_eval0_mono {n i j : ℕ} (h : i ≤ j) :
    mo349186_eval0 n i = true → mo349186_eval0 n j = true := by
  simp only [mo349186_eval0, decide_eq_true_eq]
  intro hi
  have hp : 0 ∈ Code.evaln i (mo349186_code n) n := by simp [hi]
  simpa using Code.evaln_mono h hp

lemma mo349186_first_spec {n k : ℕ} :
    mo349186_first n k = true ↔ mo349186_eval0 n k = true ∧
      ∀ j < k, mo349186_eval0 n j ≠ true := by
  rw [mo349186_first, Bool.and_eq_true_iff]
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_ne_zero, decide_false, Bool.cond_false, Nat.pred_succ,
      Bool.not_eq_true', and_congr_right_iff]
    intro _
    constructor
    · intro h j hj hj'
      have := mo349186_eval0_mono (Nat.le_of_lt_succ hj) hj'
      simp_all
    · intro h
      cases he : mo349186_eval0 n k <;> simp_all

lemma mo349186_first_exists (n : ℕ) :
    mo349186_halts n ↔ ∃ k, mo349186_first n k = true := by
  constructor
  · intro hn
    obtain ⟨k, hk⟩ := Code.evaln_complete.mp hn
    have hex : ∃ k, mo349186_eval0 n k = true := ⟨k, by simpa [mo349186_eval0] using hk⟩
    exact ⟨Nat.find hex, mo349186_first_spec.mpr
      ⟨Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩⟩
  · rintro ⟨k, hk⟩
    exact Code.evaln_sound (by simpa [mo349186_eval0] using (mo349186_first_spec.mp hk).1)

lemma mo349186_first_unique {n i j : ℕ}
    (hi : mo349186_first n i = true) (hj : mo349186_first n j = true) : i = j := by
  obtain ⟨hi, hmi⟩ := mo349186_first_spec.mp hi
  obtain ⟨hj, hmj⟩ := mo349186_first_spec.mp hj
  exact le_antisymm (le_of_not_gt fun h => hmi _ h hj) (le_of_not_gt fun h => hmj _ h hi)

def mo349186_labelValid (x : ℕ) : Bool :=
  bif decide (x.unpair.2 = 0) then true else
    mo349186_first x.unpair.1 x.unpair.2.pred

lemma mo349186_labelValid_comp : Computable mo349186_labelValid := by
  have ci := Computable.fst.comp Primrec.unpair.to_comp
  have cj := Computable.snd.comp Primrec.unpair.to_comp
  exact (mo349186_computable_eqZero.comp cj).cond (Computable.const true)
    (mo349186_first_comp.comp (ci.pair (Primrec.pred.to_comp.comp cj)))

def mo349186_lexNat (p q : ℕ × ℕ) : Bool :=
  bif decide (p.1 = q.1) then decide (p.2 < q.2) else decide (p.1 < q.1)

lemma mo349186_comp_natEq : Computable (fun p : ℕ × ℕ => decide (p.1 = p.2)) :=
  (mo349186_prim_eq (T := ℕ)).to_comp

lemma mo349186_comp_natLt : Computable (fun p : ℕ × ℕ => decide (p.1 < p.2)) :=
  mo349186_prim_lt.to_comp

lemma mo349186_comp_unpair : Computable Nat.unpair := Primrec.unpair.to_comp

set_option maxHeartbeats 1500000 in
lemma mo349186_lexNat_comp : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
    mo349186_lexNat p.1 p.2) := by
  let head : (ℕ × ℕ) × (ℕ × ℕ) → ℕ × ℕ := fun p => (p.1.1, p.2.1)
  let tail : (ℕ × ℕ) × (ℕ × ℕ) → ℕ × ℕ := fun p => (p.1.2, p.2.2)
  have hc : Computable head :=
    (Computable.fst.comp Computable.fst).pair (Computable.fst.comp Computable.snd)
  have ht : Computable tail :=
    (Computable.snd.comp Computable.fst).pair (Computable.snd.comp Computable.snd)
  have h := (mo349186_comp_natEq.comp hc).cond (mo349186_comp_natLt.comp ht)
    (mo349186_comp_natLt.comp hc)
  exact h.of_eq fun _ => rfl

noncomputable def mo349186_prefix (n : ℕ) : ℕ := by
  classical
  exact ∑ j ∈ Finset.range n, if mo349186_halts j then 2 else 1

open scoped Classical in
lemma mo349186_prefix_succ (n : ℕ) :
    mo349186_prefix (n + 1) = mo349186_prefix n +
      (if mo349186_halts n then 2 else 1) := by
  classical
  exact Finset.sum_range_succ _ _

lemma mo349186_prefix_mono : StrictMono mo349186_prefix := by
  classical
  apply strictMono_nat_of_lt_succ
  intro n
  rw [mo349186_prefix_succ]
  split <;> omega

lemma mo349186_prefix_bounds (n : ℕ) : n ≤ mo349186_prefix n ∧ mo349186_prefix n ≤ 2 * n := by
  classical
  induction n with
  | zero => simp [mo349186_prefix]
  | succ n ih =>
    rw [mo349186_prefix_succ]
    split <;> omega

noncomputable def mo349186_labelRank (x : ℕ) : ℕ :=
  if mo349186_labelValid x = true then
    mo349186_prefix x.unpair.1 + (if x.unpair.2 = 0 then 0 else 1)
  else 0

lemma mo349186_label_marker (n : ℕ) :
    mo349186_labelValid (Nat.pair n 0) = true ∧
      mo349186_labelRank (Nat.pair n 0) = mo349186_prefix n := by
  simp [mo349186_labelValid, mo349186_labelRank, Nat.unpair_pair]

lemma mo349186_label_extra (n k : ℕ) (hk : mo349186_first n k = true) :
    mo349186_labelValid (Nat.pair n (k+1)) = true ∧
      mo349186_labelRank (Nat.pair n (k+1)) = mo349186_prefix n + 1 := by
  have hv : mo349186_labelValid (Nat.pair n (k + 1)) = true := by
    simpa [mo349186_labelValid, Nat.unpair_pair] using hk
  exact ⟨hv, by simp [mo349186_labelRank, hv, Nat.unpair_pair]⟩

lemma mo349186_label_rank_pos {x : ℕ} (hx : mo349186_labelValid x = true) :
    mo349186_prefix x.unpair.1 ≤ mo349186_labelRank x ∧
      mo349186_labelRank x < mo349186_prefix (x.unpair.1 + 1) := by
  classical
  rw [mo349186_labelRank, if_pos hx, mo349186_prefix_succ]
  by_cases hj : x.unpair.2 = 0
  · simp only [hj, ↓reduceIte, Nat.add_zero]
    split <;> omega
  · have hh : mo349186_halts x.unpair.1 := mo349186_first_exists _ |>.mpr
      ⟨x.unpair.2.pred, by simpa [mo349186_labelValid, hj] using hx⟩
    simp [hj, hh]

lemma mo349186_label_row {x y : ℕ} (hx : mo349186_labelValid x = true)
    (hy : mo349186_labelValid y = true) (he : x.unpair.1 = y.unpair.1)
    (h : x.unpair.2 ≠ 0) (h' : y.unpair.2 ≠ 0) : x = y := by
  have hh : mo349186_first x.unpair.1 x.unpair.2.pred = true := by
    simpa [mo349186_labelValid, h] using hx
  have hh' : mo349186_first x.unpair.1 y.unpair.2.pred = true := by
    simpa [mo349186_labelValid, h', he] using hy
  have hp := mo349186_first_unique hh hh'
  simp only [Nat.pred_eq_sub_one] at hp
  have he' : x.unpair.2 = y.unpair.2 := by omega
  rw [← Nat.pair_unpair x, ← Nat.pair_unpair y, he, he']

lemma mo349186_label_cmp {x y : ℕ} (hx : mo349186_labelValid x = true)
    (hy : mo349186_labelValid y = true) :
    mo349186_lexNat x.unpair y.unpair = true ↔
      mo349186_labelRank x < mo349186_labelRank y := by
  obtain ⟨hxl, hxu⟩ := mo349186_label_rank_pos hx
  obtain ⟨hyl, hyu⟩ := mo349186_label_rank_pos hy
  rcases lt_trichotomy x.unpair.1 y.unpair.1 with h | h | h
  · have hh := mo349186_prefix_mono.monotone (Nat.succ_le_of_lt h)
    simp [mo349186_lexNat, h, ne_of_lt h, hxu.trans_le (hh.trans hyl)]
  · have hd : decide (x.unpair.1 = y.unpair.1) = true := decide_eq_true h
    simp only [mo349186_lexNat, hd, Bool.cond_true, decide_eq_true_eq, mo349186_labelRank,
      if_pos hx, if_pos hy, h]
    by_cases h₁ : x.unpair.2 = 0 <;> by_cases h₂ : y.unpair.2 = 0
    · simp [h₁, h₂]
    · simp [h₁, h₂, Nat.pos_of_ne_zero h₂]
    · simp [h₁, h₂]
    · have he := mo349186_label_row hx hy h h₁ h₂
      simp [h₂, he]
  · have hh := mo349186_prefix_mono.monotone (Nat.succ_le_of_lt h)
    simp [mo349186_lexNat, ne_of_gt h, not_lt_of_gt h,
      not_lt_of_gt (hyu.trans_le (hh.trans hxl))]

lemma mo349186_label_inj (x y : ℕ) (hx : mo349186_labelValid x = true)
    (hy : mo349186_labelValid y = true)
    (he : mo349186_labelRank x = mo349186_labelRank y) : x = y := by
  have ha := mt (mo349186_label_cmp hx hy).mp (by simp [he])
  have hb := mt (mo349186_label_cmp hy hx).mp (by simp [he])
  by_cases h : x.unpair.1 = y.unpair.1
  · have hi : x.unpair.2 = y.unpair.2 := by
      simp only [mo349186_lexNat, h, decide_true, Bool.cond_true, decide_eq_true_eq] at ha hb
      omega
    rw [← Nat.pair_unpair x, ← Nat.pair_unpair y, h, hi]
  · simp [mo349186_lexNat, h, Ne.symm h] at ha hb
    omega

lemma mo349186_label_onto (r : ℕ) :
    ∃ x, mo349186_labelValid x = true ∧ mo349186_labelRank x = r := by
  classical
  suffices hh : ∀ n, r < mo349186_prefix n → ∃ x,
      mo349186_labelValid x = true ∧ mo349186_labelRank x = r from
    hh (r+1) (lt_of_lt_of_le (Nat.lt_succ_self _) (mo349186_prefix_bounds _).1)
  intro n
  induction n with
  | zero => simp [mo349186_prefix]
  | succ n ih =>
    intro h
    by_cases hl : r < mo349186_prefix n
    · exact ih hl
    by_cases he : r = mo349186_prefix n
    · exact ⟨Nat.pair n 0, (mo349186_label_marker n).1, (mo349186_label_marker n).2.trans he.symm⟩
    rw [mo349186_prefix_succ] at h
    by_cases hn : mo349186_halts n
    · obtain ⟨k, hk⟩ := (mo349186_first_exists n).mp hn
      have hr : r = mo349186_prefix n + 1 := by simp [hn] at h; omega
      exact ⟨Nat.pair n (k+1), (mo349186_label_extra n k hk).1,
        (mo349186_label_extra n k hk).2.trans hr.symm⟩
    · simp [hn] at h
      omega

set_option maxHeartbeats 1500000 in
noncomputable def mo349186_labels : Mo349186Labels where
  valid := mo349186_labelValid
  cvalid := mo349186_labelValid_comp
  before := fun p => mo349186_lexNat p.1.unpair p.2.unpair
  cbefore := by
    have hu : Computable (fun p : ℕ × ℕ => (p.1.unpair, p.2.unpair)) :=
      (mo349186_comp_unpair.comp Computable.fst).pair
        (mo349186_comp_unpair.comp Computable.snd)
    exact (mo349186_lexNat_comp.comp hu).of_eq fun _ => rfl
  rank := mo349186_labelRank
  bound := fun x => 2 * x.unpair.1 + 1
  cbound := mo349186_comp_add.comp
    ((mo349186_comp_mul.comp
      ((Computable.const 2).pair (Computable.fst.comp mo349186_comp_unpair))).pair
      (Computable.const 1))
  rank_invalid x h := by simp [mo349186_labelRank, h]
  rank_bound x := by
    have hp := (mo349186_prefix_bounds x.unpair.1).2
    unfold mo349186_labelRank
    split
    · split <;> omega
    · omega
  rank_inj := mo349186_label_inj
  rank_onto := mo349186_label_onto
  rank_cmp _ _ := mo349186_label_cmp
  rank_noncomp := by
    intro hc
    let f := fun n => mo349186_labelRank (Nat.pair (n+1) 0) -
      mo349186_labelRank (Nat.pair n 0) - 1
    have pair0 : Computable (fun n => Nat.pair n 0) :=
      mo349186_comp_pair.comp (Computable.id.pair (Computable.const 0))
    have hf : Computable f := mo349186_comp_sub.comp
      ((mo349186_comp_sub.comp
        ((hc.comp (pair0.comp Primrec.succ.to_comp)).pair (hc.comp pair0))).pair
        (Computable.const 1))
    apply mo349186_no_halt_decider f hf
    intro n
    classical
    dsimp [f]
    rw [(mo349186_label_marker (n+1)).2, (mo349186_label_marker n).2, mo349186_prefix_succ]
    split <;> simp_all

def mo349186_row (x : ℕ) : ℕ := x.unpair.1
def mo349186_item (x : ℕ) : ℕ := x.unpair.2.unpair.1
def mo349186_offset (x : ℕ) : ℕ := x.unpair.2.unpair.2
def mo349186_pack (n y k : ℕ) : ℕ := Nat.pair n (Nat.pair y k)

@[simp] lemma mo349186_row_pack (n y k : ℕ) : mo349186_row (mo349186_pack n y k) = n := by
  simp [mo349186_row, mo349186_pack]
@[simp] lemma mo349186_item_pack (n y k : ℕ) : mo349186_item (mo349186_pack n y k) = y := by
  simp [mo349186_item, mo349186_pack]
@[simp] lemma mo349186_offset_pack (n y k : ℕ) : mo349186_offset (mo349186_pack n y k) = k := by
  simp [mo349186_offset, mo349186_pack]
@[simp] lemma mo349186_pack_parts (x : ℕ) :
    mo349186_pack (mo349186_row x) (mo349186_item x) (mo349186_offset x) = x := by
  simp [mo349186_pack, mo349186_row, mo349186_item, mo349186_offset, Nat.pair_unpair]

lemma mo349186_row_comp : Computable mo349186_row :=
  Computable.fst.comp mo349186_comp_unpair
lemma mo349186_item_comp : Computable mo349186_item :=
  mo349186_row_comp.comp (Computable.snd.comp mo349186_comp_unpair)
lemma mo349186_offset_comp : Computable mo349186_offset :=
  Computable.snd.comp (mo349186_comp_unpair.comp (Computable.snd.comp mo349186_comp_unpair))
lemma mo349186_pack_comp (n : ℕ) : Computable (fun y => mo349186_pack n y 0) :=
  mo349186_comp_pair.comp ((Computable.const n).pair
    (mo349186_comp_pair.comp (Computable.id.pair (Computable.const 0))))

def mo349186_inflateData (L : Mo349186Labels) (C : OrderData) : OrderData where
  contains x := C.contains (mo349186_row x) && L.valid (mo349186_item x) &&
    decide (mo349186_offset x < mo349186_row x + 1)
  precedes p :=
    bif decide (mo349186_row p.1 = mo349186_row p.2) then
      bif decide (mo349186_item p.1 = mo349186_item p.2) then
        decide (mo349186_offset p.1 < mo349186_offset p.2)
      else L.before (mo349186_item p.1, mo349186_item p.2)
    else C.precedes (mo349186_row p.1, mo349186_row p.2)

def mo349186_pos (L : Mo349186Labels) (x : ℕ) : ℕ :=
  (mo349186_row x + 1) * L.rank (mo349186_item x) + mo349186_offset x

lemma mo349186_inflate_contains {L : Mo349186Labels} {C : OrderData} {x : ℕ} :
    (mo349186_inflateData L C).contains x = true ↔ C.contains (mo349186_row x) = true ∧
      L.valid (mo349186_item x) = true ∧ mo349186_offset x < mo349186_row x + 1 := by
  simp [mo349186_inflateData, Bool.and_eq_true, and_assoc]

lemma mo349186_pos_inj {L : Mo349186Labels} {C : OrderData} {x y : ℕ}
    (hx : (mo349186_inflateData L C).contains x = true)
    (hy : (mo349186_inflateData L C).contains y = true)
    (he : mo349186_row x = mo349186_row y) (hp : mo349186_pos L x = mo349186_pos L y) : x = y := by
  obtain ⟨_, hxv, hxo⟩ := mo349186_inflate_contains.mp hx
  obtain ⟨_, hyv, hyo⟩ := mo349186_inflate_contains.mp hy
  rw [← he] at hyo
  unfold mo349186_pos at hp
  rw [← he] at hp
  have hr : L.rank (mo349186_item x) = L.rank (mo349186_item y) := by
    rcases lt_trichotomy (L.rank (mo349186_item x)) (L.rank (mo349186_item y)) with h | h | h
    · exfalso
      have h' : L.rank (mo349186_item x) + 1 ≤ L.rank (mo349186_item y) := h
      nlinarith
    · exact h
    · exfalso
      have h' : L.rank (mo349186_item y) + 1 ≤ L.rank (mo349186_item x) := h
      nlinarith
  have ho : mo349186_offset x = mo349186_offset y := by rw [hr] at hp; omega
  have hi := L.rank_inj _ _ hxv hyv hr
  calc
    x = mo349186_pack (mo349186_row x) (mo349186_item x) (mo349186_offset x) :=
      (mo349186_pack_parts x).symm
    _ = mo349186_pack (mo349186_row y) (mo349186_item y) (mo349186_offset y) := by
      rw [he, hi, ho]
    _ = y := mo349186_pack_parts y

lemma mo349186_inflate_cmp_same {L : Mo349186Labels} {C : OrderData} {x y : ℕ}
    (hx : (mo349186_inflateData L C).contains x = true)
    (hy : (mo349186_inflateData L C).contains y = true)
    (he : mo349186_row x = mo349186_row y) :
    (mo349186_inflateData L C).precedes (x,y) = true ↔ mo349186_pos L x < mo349186_pos L y := by
  obtain ⟨_, hxv, hxo⟩ := mo349186_inflate_contains.mp hx
  obtain ⟨_, hyv, hyo⟩ := mo349186_inflate_contains.mp hy
  unfold mo349186_inflateData mo349186_pos
  simp only [he, decide_true, Bool.cond_true]
  by_cases hi : mo349186_item x = mo349186_item y
  · simp [hi]
  · simp only [hi, decide_false, Bool.cond_false, L.rank_cmp _ _ hxv hyv]
    constructor
    · intro h
      have h' : L.rank (mo349186_item x) + 1 ≤ L.rank (mo349186_item y) := h
      rw [he] at hxo
      nlinarith
    · intro h
      by_contra! h'
      have hn : L.rank (mo349186_item x) ≠ L.rank (mo349186_item y) :=
        fun e => hi (L.rank_inj _ _ hxv hyv e)
      have hd : L.rank (mo349186_item y) + 1 ≤ L.rank (mo349186_item x) := by omega
      nlinarith

lemma mo349186_inflate_cmp_diff {L : Mo349186Labels} {C : OrderData} {x y : ℕ}
    (he : mo349186_row x ≠ mo349186_row y) :
    (mo349186_inflateData L C).precedes (x,y) =
      C.precedes (mo349186_row x, mo349186_row y) := by
  simp [mo349186_inflateData, he]

lemma mo349186_pos_onto (L : Mo349186Labels) {C : OrderData} {n : ℕ}
    (hn : C.contains n = true) (r : ℕ) :
    ∃ x, (mo349186_inflateData L C).contains x = true ∧
      mo349186_row x = n ∧ mo349186_pos L x = r := by
  obtain ⟨y, hy, hr⟩ := L.rank_onto (r / (n+1))
  refine ⟨mo349186_pack n y (r % (n+1)), ?_, by simp, ?_⟩
  · simpa [mo349186_inflate_contains, hn, hy] using Nat.mod_lt r (Nat.succ_pos n)
  · simpa [mo349186_pos, hr, Nat.add_comm] using Nat.mod_add_div r (n+1)

set_option maxHeartbeats 2000000 in
def mo349186_inflate (L : Mo349186Labels) (C : ComputableWellOrder) : ComputableWellOrder where
  order := mo349186_inflateData L C.order
  computableContains := by
    have hr := C.computableContains.comp mo349186_row_comp
    have hi := L.cvalid.comp mo349186_item_comp
    have ho := mo349186_comp_natLt.comp (mo349186_offset_comp.pair
      (Primrec.succ.to_comp.comp mo349186_row_comp))
    exact mo349186_comp_and.comp ((mo349186_comp_and.comp (hr.pair hi)).pair ho)
  computablePrecedes := by
    have hr : Computable (fun p : ℕ × ℕ => (mo349186_row p.1, mo349186_row p.2)) :=
      (mo349186_row_comp.comp Computable.fst).pair
      (mo349186_row_comp.comp Computable.snd)
    have hi : Computable (fun p : ℕ × ℕ => (mo349186_item p.1, mo349186_item p.2)) :=
      (mo349186_item_comp.comp Computable.fst).pair
      (mo349186_item_comp.comp Computable.snd)
    have ho : Computable (fun p : ℕ × ℕ => (mo349186_offset p.1, mo349186_offset p.2)) :=
      (mo349186_offset_comp.comp Computable.fst).pair
      (mo349186_offset_comp.comp Computable.snd)
    have h := (mo349186_comp_natEq.comp hr).cond
      ((mo349186_comp_natEq.comp hi).cond (mo349186_comp_natLt.comp ho) (L.cbefore.comp hi))
      (C.computablePrecedes.comp hr)
    exact h.of_eq fun _ => rfl
  wellOrder := by
    let T := mo349186_inflateData L C.order
    let f : T.Domain → C.order.Domain × ℕ := fun x =>
      (⟨mo349186_row x.val, (mo349186_inflate_contains.mp x.property).1⟩, mo349186_pos L x.val)
    refine { trichotomous := ?trich, wf := ?wellFounded }
    case trich =>
      intro x y hxy hyx
      by_cases he : mo349186_row x.val = mo349186_row y.val
      · apply Subtype.ext
        exact mo349186_pos_inj x.property y.property he (le_antisymm
          (le_of_not_gt fun h => hyx ((mo349186_inflate_cmp_same y.property x.property he.symm).mpr h))
          (le_of_not_gt fun h => hxy ((mo349186_inflate_cmp_same x.property y.property he).mpr h)))
      · have hh := C.wellOrder.trichotomous (f x).1 (f y).1
          (fun h => hxy (by
            change T.precedes (x.val,y.val) = true
            rw [mo349186_inflate_cmp_diff he]
            exact h))
          (fun h => hyx (by
            change T.precedes (y.val,x.val) = true
            rw [mo349186_inflate_cmp_diff (Ne.symm he)]
            exact h))
        exact (he (congrArg Subtype.val hh)).elim
    case wellFounded =>
      have hAcc : ∀ a : C.order.Domain, ∀ x : T.Domain,
          mo349186_row x.val = a.val → Acc T.lt x := by
        intro a
        induction a using C.wellOrder.wf.induction with
        | h a ih =>
          intro x hx
          generalize hp : mo349186_pos L x.val = n
          induction n using Nat.strong_induction_on generalizing x with
          | h n ih' =>
            apply Acc.intro
            intro y hy
            by_cases he : mo349186_row y.val = mo349186_row x.val
            · have hlt := (mo349186_inflate_cmp_same y.property x.property he).mp hy
              exact ih' (mo349186_pos L y.val) (hp ▸ hlt) y (he.trans hx) rfl
            · let b : C.order.Domain := (f y).1
              have hlt : C.order.lt b a := by
                change C.order.precedes (mo349186_row y.val,a.val) = true
                change T.precedes (y.val,x.val) = true at hy
                rwa [mo349186_inflate_cmp_diff he, hx] at hy
              exact ih b hlt y rfl
      exact ⟨fun x => hAcc (f x).1 x rfl⟩

lemma mo349186_inflate_ge (L : Mo349186Labels) (C : ComputableWellOrder) :
    C.orderType ≤ (mo349186_inflate L C).orderType := by
  haveI := C.wellOrder
  haveI := (mo349186_inflate L C).wellOrder
  obtain ⟨z, hz, _⟩ := L.rank_onto 0
  let f : C.order.Domain → (mo349186_inflate L C).order.Domain := fun a =>
    ⟨mo349186_pack a.val z 0, mo349186_inflate_contains.mpr
      (by simpa [hz] using a.property)⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    have hh := congrArg (fun x : (mo349186_inflate L C).order.Domain =>
      mo349186_row x.val) h
    simpa [f] using hh
  let e : C.order.lt ↪r (mo349186_inflate L C).order.lt := ⟨⟨f, hf⟩, by
    intro a b
    by_cases h : a.val = b.val
    · have he : a = b := Subtype.ext h
      subst b
      exact iff_of_false ((mo349186_inflate L C).wellOrder.wf.irrefl.irrefl _)
        (C.wellOrder.wf.irrefl.irrefl _)
    · change (mo349186_inflateData L C.order).precedes
        (mo349186_pack a.val z 0, mo349186_pack b.val z 0) = true ↔ C.order.lt a b
      rw [mo349186_inflate_cmp_diff (by simpa using h)]
      simp [OrderData.lt]⟩
  exact e.ordinal_type_le

lemma mo349186_trans (A : ComputableWellOrder) {x y z : ℕ}
    (hx : A.order.contains x = true) (hy : A.order.contains y = true)
    (hz : A.order.contains z = true) (hxy : A.order.precedes (x,y) = true)
    (hyz : A.order.precedes (y,z) = true) : A.order.precedes (x,z) = true := by
  letI := A.wellOrder
  let x' : A.order.Domain := ⟨x,hx⟩
  let y' : A.order.Domain := ⟨y,hy⟩
  let z' : A.order.Domain := ⟨z,hz⟩
  exact (Ordinal.typein_lt_typein A.order.lt (a := x') (b := z')).mp
    (((Ordinal.typein_lt_typein A.order.lt (a := x') (b := y')).mpr hxy).trans
      ((Ordinal.typein_lt_typein A.order.lt (a := y') (b := z')).mpr hyz))

lemma mo349186_irrefl (A : ComputableWellOrder) {x : ℕ}
    (hx : A.order.contains x = true) : A.order.precedes (x,x) ≠ true :=
  A.wellOrder.wf.irrefl.irrefl (⟨x,hx⟩ : A.order.Domain)

lemma mo349186_gap_same (L : Mo349186Labels) (C : ComputableWellOrder) {a b : ℕ}
    (ha : (mo349186_inflateData L C.order).contains a = true)
    (hb : (mo349186_inflateData L C.order).contains b = true)
    (hrow : mo349186_row a = mo349186_row b) :
    (mo349186_gap (mo349186_inflateData L C.order) a b).encard =
      ((mo349186_pos L b - mo349186_pos L a - 1 : ℕ) : ℕ∞) := by
  classical
  let S := mo349186_gap (mo349186_inflateData L C.order) a b
  let n := mo349186_pos L b - mo349186_pos L a - 1
  have row (x : S) : mo349186_row x.val = mo349186_row a := by
    by_contra hn
    obtain ⟨hxa, hax, hxb⟩ := x.property
    rw [mo349186_inflate_cmp_diff (Ne.symm hn)] at hax
    rw [mo349186_inflate_cmp_diff (by rwa [← hrow])] at hxb
    rw [← hrow] at hxb
    have hc := (mo349186_inflate_contains.mp ha).1
    exact mo349186_irrefl C hc
      (mo349186_trans C hc (mo349186_inflate_contains.mp hxa).1 hc hax hxb)
  have interval (x : S) : mo349186_pos L a < mo349186_pos L x.val ∧
      mo349186_pos L x.val < mo349186_pos L b :=
    ⟨(mo349186_inflate_cmp_same ha x.property.1 (row x).symm).mp x.property.2.1,
     (mo349186_inflate_cmp_same x.property.1 hb ((row x).trans hrow)).mp x.property.2.2⟩
  let f : S → Fin n := fun x => ⟨mo349186_pos L x.val - mo349186_pos L a - 1, by
    have h := interval x
    dsimp [n]
    omega⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y he
      have hh := congrArg Fin.val he
      change mo349186_pos L x.val - mo349186_pos L a - 1 =
        mo349186_pos L y.val - mo349186_pos L a - 1 at hh
      apply Subtype.ext
      exact mo349186_pos_inj x.property.1 y.property.1 ((row x).trans (row y).symm)
        (by have := interval x; have := interval y; omega)
    · intro j
      obtain ⟨x, hx, hr, hp⟩ := mo349186_pos_onto L
        (mo349186_inflate_contains.mp ha).1 (mo349186_pos L a + j.val + 1)
      refine ⟨⟨x, hx, (mo349186_inflate_cmp_same ha hx hr.symm).mpr (by omega),
        (mo349186_inflate_cmp_same hx hb (hr.trans hrow)).mpr ?_⟩, ?_⟩
      · have hj := j.isLt
        dsimp [n] at hj
        omega
      · apply Fin.ext
        dsimp [f]
        omega
  change ENat.card ↑S = (n : ℕ∞)
  rw [ENat.card_congr (Equiv.ofBijective f hf), ENat.card_eq_coe_natCard]
  simp

lemma mo349186_gap_diff (L : Mo349186Labels) (C : ComputableWellOrder) {a b : ℕ}
    (ha : (mo349186_inflateData L C.order).contains a = true)
    (hrow : mo349186_row a ≠ mo349186_row b)
    (hab : (mo349186_inflateData L C.order).precedes (a,b) = true) :
    (mo349186_gap (mo349186_inflateData L C.order) a b).encard = ⊤ := by
  classical
  have row (j : ℕ) := mo349186_pos_onto L (mo349186_inflate_contains.mp ha).1
    (mo349186_pos L a + j + 1)
  choose f hfv hfr hfp using row
  apply Set.encard_eq_top_iff.mpr
  apply Set.infinite_of_injective_forall_mem (f := f)
  · intro j k he
    have hj := hfp j
    rw [he, hfp k] at hj
    omega
  · intro j
    refine ⟨hfv j, (mo349186_inflate_cmp_same ha (hfv j) (hfr j).symm).mpr (by rw [hfp]; omega), ?_⟩
    rwa [mo349186_inflate_cmp_diff (by rw [hfr]; exact hrow), hfr,
      ← mo349186_inflate_cmp_diff hrow]

structure Mo349186Match (A B : OrderData) (a b x y : ℕ) : Prop where
  eq : a = x ↔ b = y
  up : A.precedes (a,x) = B.precedes (b,y)
  down : A.precedes (x,a) = B.precedes (y,b)
  gapUp : (mo349186_gap A a x).encard = (mo349186_gap B b y).encard
  gapDown : (mo349186_gap A x a).encard = (mo349186_gap B y b).encard

lemma Mo349186Match.symm {A B : OrderData} {a b x y : ℕ}
    (h : Mo349186Match A B a b x y) : Mo349186Match B A b a y x :=
  ⟨h.eq.symm, h.up.symm, h.down.symm, h.gapUp.symm, h.gapDown.symm⟩

lemma Mo349186Match.trans {A B C : OrderData} {a b c x y z : ℕ}
    (h : Mo349186Match A B a b x y) (h' : Mo349186Match B C b c y z) :
    Mo349186Match A C a c x z :=
  ⟨h.eq.trans h'.eq, h.up.trans h'.up, h.down.trans h'.down,
    h.gapUp.trans h'.gapUp, h.gapDown.trans h'.gapDown⟩

lemma mo349186_match_history {A B : OrderData} {s : History × Challenge → ℕ}
    (win : Mo349186Play A B s) {h : History}
    (hh : Follows mo349186_clock.order A B s h) (hr : ∀ q ∈ h, q.1.1 < 3)
    {q r : Challenge × ℕ} (hq : q ∈ h) (ht : r ∈ h) :
    Mo349186Match A B (pairedElements q).1 (pairedElements q).2
      (pairedElements r).1 (pairedElements r).2 :=
  ⟨mo349186_atom_eq (win.atoms _ hh) hq ht, mo349186_atom_lt (win.atoms _ hh) hq ht,
    mo349186_atom_lt (win.atoms _ hh) ht hq, mo349186_gap_eq win hh hr hq ht,
    mo349186_gap_eq win hh hr ht hq⟩

lemma mo349186_clock_two {k : ℕ} (hk : k < 2) :
    mo349186_clock.order.precedes (2,k) = true := by
  interval_cases k <;> rfl

lemma mo349186_capture_A {A B : OrderData} {s : History × Challenge → ℕ}
    (win : Mo349186Play A B s) {h : History}
    (hh : Follows mo349186_clock.order A B s h) (hr : ∀ q ∈ h, q.1.1 < 2)
    {q : Challenge × ℕ} (hq : q ∈ h) {x : ℕ} (hx : A.contains x = true) :
    B.contains (s (h,(2,true,x))) = true ∧
      Mo349186Match A B (pairedElements q).1 (pairedElements q).2 x (s (h,(2,true,x))) := by
  have hm := mo349186_legal mo349186_clock.order A B h 2 true x (mo349186_clock_contains 2)
    (fun r hm => mo349186_clock_two (hr r hm)) hx
  have hp := win.reply _ hh _ hm
  exact ⟨hp, mo349186_match_history win (Follows.next hh hm hp) (by
    intro r hr'
    rcases List.mem_cons.mp hr' with rfl | hr'
    · change 2 < 3; decide
    · exact (hr r hr').trans (by decide)) (r := ((2, true, x), s (h, (2, true, x))))
      (List.mem_cons_of_mem _ hq) List.mem_cons_self⟩

lemma mo349186_capture_B {A B : OrderData} {s : History × Challenge → ℕ}
    (win : Mo349186Play A B s) {h : History}
    (hh : Follows mo349186_clock.order A B s h) (hr : ∀ q ∈ h, q.1.1 < 2)
    {q : Challenge × ℕ} (hq : q ∈ h) {y : ℕ} (hy : B.contains y = true) :
    A.contains (s (h,(2,false,y))) = true ∧
      Mo349186Match A B (pairedElements q).1 (pairedElements q).2 (s (h,(2,false,y))) y := by
  have hm := mo349186_legal mo349186_clock.order A B h 2 false y (mo349186_clock_contains 2)
    (fun r hm => mo349186_clock_two (hr r hm)) hy
  have hp := win.reply _ hh _ hm
  exact ⟨hp, mo349186_match_history win (Follows.next hh hm hp) (by
    intro r hr'
    rcases List.mem_cons.mp hr' with rfl | hr'
    · change 2 < 3; decide
    · exact (hr r hr').trans (by decide)) (r := ((2, false, y), s (h, (2, false, y))))
      (List.mem_cons_of_mem _ hq) List.mem_cons_self⟩

lemma mo349186_match_pos (L : Mo349186Labels) (C : ComputableWellOrder) {a b x y : ℕ}
    (ha : (mo349186_inflateData L C.order).contains a = true)
    (hb : (mo349186_inflateData L C.order).contains b = true)
    (hx : (mo349186_inflateData L C.order).contains x = true)
    (hy : (mo349186_inflateData L C.order).contains y = true)
    (hr : mo349186_row a = mo349186_row x)
    (h : Mo349186Match (mo349186_inflateData L C.order) (mo349186_inflateData L C.order) a b x y) :
    mo349186_row b = mo349186_row y ∧
      mo349186_pos L x + mo349186_pos L b = mo349186_pos L y + mo349186_pos L a := by
  rcases lt_trichotomy (mo349186_pos L a) (mo349186_pos L x) with hp | hp | hp
  · have hb' : (mo349186_inflateData L C.order).precedes (b,y) = true :=
      h.up ▸ (mo349186_inflate_cmp_same ha hx hr).mpr hp
    have hg := h.gapUp
    rw [mo349186_gap_same L C ha hx hr] at hg
    by_cases hr' : mo349186_row b = mo349186_row y
    · rw [mo349186_gap_same L C hb hy hr'] at hg
      have hd : mo349186_pos L x - mo349186_pos L a - 1 =
          mo349186_pos L y - mo349186_pos L b - 1 := by exact_mod_cast hg
      have hp' := (mo349186_inflate_cmp_same hb hy hr').mp hb'
      exact ⟨hr', by omega⟩
    · rw [mo349186_gap_diff L C hb hr' hb'] at hg
      simp at hg
  · have he := mo349186_pos_inj ha hx hr hp
    have he' := h.eq.mp he
    simp [← he, ← he', add_comm]
  · have hb' : (mo349186_inflateData L C.order).precedes (y,b) = true :=
      h.down ▸ (mo349186_inflate_cmp_same hx ha hr.symm).mpr hp
    have hg := h.gapDown
    rw [mo349186_gap_same L C hx ha hr.symm] at hg
    by_cases hr' : mo349186_row b = mo349186_row y
    · rw [mo349186_gap_same L C hy hb hr'.symm] at hg
      have hd : mo349186_pos L a - mo349186_pos L x - 1 =
          mo349186_pos L b - mo349186_pos L y - 1 := by exact_mod_cast hg
      have hp' := (mo349186_inflate_cmp_same hy hb hr'.symm).mp hb'
      exact ⟨hr', by omega⟩
    · rw [mo349186_gap_diff L C hy (Ne.symm hr') hb'] at hg
      simp at hg

set_option maxHeartbeats 600000 in
lemma mo349186_shared_label (L : Mo349186Labels) (C : ComputableWellOrder)
    {B : OrderData} {s : History × Challenge → ℕ} (hs : Computable s)
    (win : Mo349186Play (mo349186_inflateData L C.order) B s)
    {h h' : History} (hh : Follows mo349186_clock.order (mo349186_inflateData L C.order) B s h)
    (hh' : Follows mo349186_clock.order (mo349186_inflateData L C.order) B s h')
    (hr : ∀ q ∈ h, q.1.1 < 2) (hr' : ∀ q ∈ h', q.1.1 < 2)
    {q q' : Challenge × ℕ} (hq : q ∈ h) (hq' : q' ∈ h')
    (ha : (mo349186_inflateData L C.order).contains (pairedElements q).1 = true)
    (ha' : (mo349186_inflateData L C.order).contains (pairedElements q').1 = true)
    (hb : (pairedElements q).2 = (pairedElements q').2) :
    mo349186_row (pairedElements q).1 = mo349186_row (pairedElements q').1 := by
  let a := (pairedElements q).1
  let a' := (pairedElements q').1
  let R := mo349186_inflateData L C.order
  have move {h₁ h₂ : History} (h₁f : Follows mo349186_clock.order R B s h₁)
      (h₂f : Follows mo349186_clock.order R B s h₂)
      (h₁r : ∀ q ∈ h₁, q.1.1 < 2) (h₂r : ∀ q ∈ h₂, q.1.1 < 2)
      {q₁ q₂ : Challenge × ℕ} (h₁q : q₁ ∈ h₁) (h₂q : q₂ ∈ h₂)
      (h₁a : R.contains (pairedElements q₁).1 = true)
      (h₂a : R.contains (pairedElements q₂).1 = true)
      (he : (pairedElements q₁).2 = (pairedElements q₂).2)
      {x : ℕ} (hx : R.contains x = true)
      (hrow : mo349186_row (pairedElements q₁).1 = mo349186_row x) :
      let y := s (h₂,(2,false,s (h₁,(2,true,x))))
      R.contains y = true ∧ mo349186_row (pairedElements q₂).1 = mo349186_row y ∧
        mo349186_pos L x + mo349186_pos L (pairedElements q₂).1 =
          mo349186_pos L y + mo349186_pos L (pairedElements q₁).1 := by
    obtain ⟨hb₁, m₁⟩ := mo349186_capture_A win h₁f h₁r h₁q hx
    obtain ⟨hb₂, m₂⟩ := mo349186_capture_B win h₂f h₂r h₂q hb₁
    rw [he] at m₁
    exact ⟨hb₂, mo349186_match_pos L C h₁a h₂a hx hb₂ hrow (m₁.trans m₂.symm)⟩
  have zero {h₁ h₂ : History} (h₁f : Follows mo349186_clock.order R B s h₁)
      (h₂f : Follows mo349186_clock.order R B s h₂)
      (h₁r : ∀ q ∈ h₁, q.1.1 < 2) (h₂r : ∀ q ∈ h₂, q.1.1 < 2)
      {q₁ q₂ : Challenge × ℕ} (h₁q : q₁ ∈ h₁) (h₂q : q₂ ∈ h₂)
      (h₁a : R.contains (pairedElements q₁).1 = true)
      (h₂a : R.contains (pairedElements q₂).1 = true)
      (he : (pairedElements q₁).2 = (pairedElements q₂).2) :
      mo349186_pos L (pairedElements q₁).1 ≤ mo349186_pos L (pairedElements q₂).1 := by
    obtain ⟨x, hx, hrx, hp⟩ := mo349186_pos_onto L (mo349186_inflate_contains.mp h₁a).1 0
    obtain ⟨_, _, hpos⟩ := move h₁f h₂f h₁r h₂r h₁q h₂q h₁a h₂a he hx hrx.symm
    omega
  have hpos : mo349186_pos L a = mo349186_pos L a' :=
    le_antisymm (zero hh hh' hr hr' hq hq' ha ha' hb)
      (zero hh' hh hr' hr hq' hq ha' ha hb.symm)
  have no_lt {h₁ h₂ : History} (h₁f : Follows mo349186_clock.order R B s h₁)
      (h₂f : Follows mo349186_clock.order R B s h₂)
      (h₁r : ∀ q ∈ h₁, q.1.1 < 2) (h₂r : ∀ q ∈ h₂, q.1.1 < 2)
      {q₁ q₂ : Challenge × ℕ} (h₁q : q₁ ∈ h₁) (h₂q : q₂ ∈ h₂)
      (h₁a : R.contains (pairedElements q₁).1 = true)
      (h₂a : R.contains (pairedElements q₂).1 = true)
      (he : (pairedElements q₁).2 = (pairedElements q₂).2)
      (hp : mo349186_pos L (pairedElements q₁).1 = mo349186_pos L (pairedElements q₂).1) :
      ¬ mo349186_row (pairedElements q₁).1 < mo349186_row (pairedElements q₂).1 := by
    intro hlt
    let i := mo349186_row (pairedElements q₁).1
    let j := mo349186_row (pairedElements q₂).1
    let sndMove := fun x => s (h₂,(2,false,s (h₁,(2,true,mo349186_pack i x 0))))
    let f := fun x => (mo349186_item (sndMove x), mo349186_offset (sndMove x))
    have cx : Computable (fun x => s (h₁,(2,true,mo349186_pack i x 0))) :=
      hs.comp ((Computable.const h₁).pair ((Computable.const 2).pair
        ((Computable.const true).pair (mo349186_pack_comp i))))
    have cy : Computable sndMove :=
      hs.comp ((Computable.const h₂).pair ((Computable.const 2).pair
        ((Computable.const false).pair cx)))
    have cf : Computable f := (mo349186_item_comp.comp cy).pair (mo349186_offset_comp.comp cy)
    apply mo349186_labels_separate L (Nat.succ_pos i) (Nat.succ_lt_succ hlt) cf
    intro x hx
    have hv : R.contains (mo349186_pack i x 0) = true := mo349186_inflate_contains.mpr
      (by simpa [hx, i] using (mo349186_inflate_contains.mp h₁a).1)
    obtain ⟨hy, hrow, hdist⟩ := move h₁f h₂f h₁r h₂r h₁q h₂q h₁a h₂a he hv (by simp [i])
    change R.contains (sndMove x) = true at hy
    change j = mo349186_row (sndMove x) at hrow
    change mo349186_pos L (mo349186_pack i x 0) + mo349186_pos L (pairedElements q₂).1 =
      mo349186_pos L (sndMove x) + mo349186_pos L (pairedElements q₁).1 at hdist
    have hrow' := hrow.symm
    obtain ⟨_, hyv, hyo⟩ := mo349186_inflate_contains.mp hy
    refine ⟨hyv, ?_, ?_⟩
    · change mo349186_offset (sndMove x) < j + 1
      exact hrow' ▸ hyo
    · have hsame : mo349186_pos L (mo349186_pack i x 0) = mo349186_pos L (sndMove x) := by
        omega
      simpa [mo349186_pos, hrow', f] using hsame
  exact le_antisymm (le_of_not_gt (no_lt hh' hh hr' hr hq' hq ha' ha hb.symm hpos.symm))
    (le_of_not_gt (no_lt hh hh' hr hr' hq hq' ha ha' hb hpos))

lemma mo349186_trich (A : ComputableWellOrder) {x y : ℕ}
    (hx : A.order.contains x = true) (hy : A.order.contains y = true) :
    A.order.precedes (x,y) = true ∨ x = y ∨ A.order.precedes (y,x) = true := by
  by_cases h : A.order.precedes (x,y) = true
  · exact Or.inl h
  by_cases h' : A.order.precedes (y,x) = true
  · exact Or.inr (Or.inr h')
  exact Or.inr (Or.inl (congrArg Subtype.val
    (A.wellOrder.trichotomous ⟨x,hx⟩ ⟨y,hy⟩ h h')))

def mo349186_firstRound (s : History × Challenge → ℕ) (x : ℕ) : Challenge × ℕ :=
  ((0,true,x), s ([],(0,true,x)))

lemma mo349186_firstRound_legal {A B : OrderData} {s : History × Challenge → ℕ}
    (win : Mo349186Play A B s) {x : ℕ} (hx : A.contains x = true) :
    B.contains (mo349186_firstRound s x).2 = true ∧
      Follows mo349186_clock.order A B s [mo349186_firstRound s x] := by
  have hm := mo349186_legal mo349186_clock.order A B [] 0 true x
    (mo349186_clock_contains 0) (by simp) hx
  have hp := win.reply [] Follows.start _ hm
  exact ⟨hp, Follows.next Follows.start hm hp⟩

set_option maxHeartbeats 600000 in
lemma mo349186_inflate_minimal (L : Mo349186Labels) (C B : ComputableWellOrder)
    {s : History × Challenge → ℕ} (hs : Computable s)
    (win : Mo349186Play (mo349186_inflate L C).order B.order s) :
    (mo349186_inflate L C).orderType ≤ B.orderType := by
  let A := mo349186_inflate L C
  haveI := A.wellOrder
  haveI := B.wellOrder
  obtain ⟨z, hz, hz0⟩ := L.rank_onto 0
  let a := fun n => mo349186_pack n z 0
  let q := fun n => mo349186_firstRound s (a n)
  let b := fun n => (q n).2
  have ac {n : ℕ} (hn : C.order.contains n = true) : A.order.contains (a n) = true :=
    mo349186_inflate_contains.mpr (by simpa [a, hz] using hn)
  have arow (n : ℕ) : mo349186_row (a n) = n := by simp [a]
  have ap (n : ℕ) : mo349186_pos L (a n) = 0 := by simp [a, mo349186_pos, hz0]
  have bc {n : ℕ} (hn : C.order.contains n = true) : B.order.contains (b n) = true :=
    (mo349186_firstRound_legal win (ac hn)).1
  have followed {n : ℕ} (hn : C.order.contains n = true) :
      Follows mo349186_clock.order A.order B.order s [q n] :=
    (mo349186_firstRound_legal win (ac hn)).2
  have ready (n : ℕ) : ∀ r ∈ [q n], r.1.1 < 2 := by
    intro r hr
    rw [List.mem_singleton.mp hr]
    change 0 < 2
    decide
  have anchors {n m : ℕ} (hn : C.order.contains n = true) (hm : C.order.contains m = true)
      (hl : C.order.precedes (n,m) = true) :
      B.order.precedes (b n,b m) = true ∧ (mo349186_gap B.order (b n) (b m)).encard = ⊤ := by
    have hne : n ≠ m := fun e => mo349186_irrefl C hn (by simpa [e] using hl)
    let move : Challenge := (1,false,b m)
    have hlegal : legalChallenge mo349186_clock.order A.order B.order [q n] move = true :=
      mo349186_legal _ _ _ _ _ _ _ (mo349186_clock_contains 1) (by
        intro r hr
        rw [List.mem_singleton.mp hr]
        exact mo349186_clock_01) (bc hm)
    have rep := win.reply _ (followed hn) _ hlegal
    let r : Challenge × ℕ := (move, s ([q n],move))
    have reach : Follows mo349186_clock.order A.order B.order s (r :: [q n]) :=
      Follows.next (followed hn) hlegal rep
    have rr : ∀ p ∈ r :: [q n], p.1.1 < 2 := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · change 1 < 2; decide
      · exact ready _ _ hp
    have rowRep : mo349186_row (pairedElements r).1 = m := by
      have := mo349186_shared_label L C hs win reach (followed hm) rr (ready _)
        (show r ∈ r :: [q n] by simp) (show q m ∈ [q m] by simp) rep (ac hm) rfl
      exact this.trans (arow m)
    have mat := mo349186_match_history win reach (fun p hp => (rr p hp).trans (by decide))
      (show q n ∈ r :: [q n] by simp) (show r ∈ r :: [q n] by simp)
    have hdiff : mo349186_row (a n) ≠ mo349186_row (pairedElements r).1 := by simpa [arow, rowRep] using hne
    have hlt : A.order.precedes (a n,(pairedElements r).1) = true := by
      change (mo349186_inflateData L C.order).precedes _ = true
      rwa [mo349186_inflate_cmp_diff hdiff, arow, rowRep]
    have hg := mo349186_gap_diff L C (ac hn) hdiff hlt
    exact ⟨mat.up ▸ hlt, mat.gapUp.symm.trans hg⟩
  let f := fun x => s ([q (mo349186_row x)],(2,true,x))
  have matching {x : ℕ} (hx : A.order.contains x = true) :
      B.order.contains (f x) = true ∧
        Mo349186Match A.order B.order (a (mo349186_row x)) (b (mo349186_row x)) x (f x) :=
    mo349186_capture_A win (followed (mo349186_inflate_contains.mp hx).1) (ready _)
      (q := q (mo349186_row x)) (by simp) hx
  have fint {x : ℕ} (hx : A.order.contains x = true) :
      (mo349186_gap B.order (b (mo349186_row x)) (f x)).encard =
        ((mo349186_pos L x - 1 : ℕ) : ℕ∞) := by
    rw [← (matching hx).2.gapUp]
    change (mo349186_gap (mo349186_inflateData L C.order) (a (mo349186_row x)) x).encard = _
    rw [mo349186_gap_same L C
      (ac (mo349186_inflate_contains.mp hx).1) hx (arow _), ap, Nat.sub_zero]
  have fge {x : ℕ} (hx : A.order.contains x = true) :
      b (mo349186_row x) = f x ∨ B.order.precedes (b (mo349186_row x), f x) = true := by
    let n := mo349186_row x
    have hn := (mo349186_inflate_contains.mp hx).1
    by_cases hpos : mo349186_pos L x = 0
    · exact Or.inl ((matching hx).2.eq.mp (mo349186_pos_inj (ac hn) hx (arow n)
        ((ap n).trans hpos.symm)))
    · have hp : (mo349186_inflateData L C.order).precedes (a n,x) = true :=
        (mo349186_inflate_cmp_same (ac hn) hx (arow n)).mpr (by rw [ap]; omega)
      exact Or.inr ((matching hx).2.up ▸ hp)
  have subset {x y z : ℕ} (hz : B.order.contains z = true) (hy : B.order.contains y = true)
      (hle : y = z ∨ B.order.precedes (y,z) = true) :
      mo349186_gap B.order x y ⊆ mo349186_gap B.order x z := by
    rintro u ⟨hu, hxu, huy⟩
    rcases hle with rfl | h
    · exact ⟨hu,hxu,huy⟩
    · exact ⟨hu,hxu,mo349186_trans B hu hy hz huy h⟩
  have fwd {x y : ℕ} (hx : A.order.contains x = true) (hy : A.order.contains y = true)
      (hxy : A.order.precedes (x,y) = true) :
      B.order.precedes (f x,f y) = true := by
    let n := mo349186_row x
    let m := mo349186_row y
    have hn := (mo349186_inflate_contains.mp hx).1
    have hm := (mo349186_inflate_contains.mp hy).1
    rcases mo349186_trich B (matching hx).1 (matching hy).1 with h | he | h
    · exact h
    all_goals
      have hf : f y = f x ∨ B.order.precedes (f y,f x) = true := by first | exact Or.inl he.symm | exact Or.inr h
      exfalso
      by_cases hr : n = m
      · have hp := (mo349186_inflate_cmp_same hx hy hr).mp hxy
        have hby : B.order.precedes (b m,f y) = true := by
          have ha : (mo349186_inflateData L C.order).precedes (a m,y) = true :=
            (mo349186_inflate_cmp_same (ac hm) hy (arow m)).mpr (by rw [ap]; omega)
          exact (matching hy).2.up ▸ ha
        have hbEq : b (mo349186_row x) = b m := congrArg b hr
        rcases fge hx with hzero | hpos
        · rcases hf with heq | hlt
          · exact mo349186_irrefl B (bc hm) (by rw [heq, ← hzero, hbEq] at hby; exact hby)
          · have := mo349186_trans B (bc hm) (matching hy).1 (matching hx).1 hby hlt
            rw [← hzero, hbEq] at this
            exact mo349186_irrefl B (bc hm) this
        · have hs' := Set.encard_le_encard (subset (x := b m) (matching hx).1 (matching hy).1 hf)
          change (mo349186_gap B.order (b m) (f y)).encard ≤
            (mo349186_gap B.order (b m) (f x)).encard at hs'
          rw [← hr, fint hx, hr, fint hy] at hs'
          have hh : mo349186_pos L y - 1 ≤ mo349186_pos L x - 1 := by exact_mod_cast hs'
          have hxp : 0 < mo349186_pos L x := by
            have := (mo349186_inflate_cmp_same (ac hn) hx (arow n)).mp ((matching hx).2.up.symm ▸ hpos)
            rwa [ap] at this
          omega
      · have hnm : C.order.precedes (n,m) = true := by
          change (mo349186_inflateData L C.order).precedes (x,y) = true at hxy
          rwa [mo349186_inflate_cmp_diff hr] at hxy
        have hg := (anchors hn hm hnm).2
        have hbmx : b m = f x ∨ B.order.precedes (b m,f x) = true := by
          rcases fge hy with h₁ | h₁ <;> rcases hf with h₂ | h₂
          · exact Or.inl (h₁.trans h₂)
          · exact Or.inr (h₁.symm ▸ h₂)
          · exact Or.inr (h₂ ▸ h₁)
          · exact Or.inr (mo349186_trans B (bc hm) (matching hy).1 (matching hx).1 h₁ h₂)
        have hle := Set.encard_le_encard (subset (x := b n) (matching hx).1 (bc hm) hbmx)
        rw [hg, fint hx] at hle
        simp at hle
  let F : A.order.Domain → B.order.Domain := fun x => ⟨f x.val, (matching x.property).1⟩
  have inj : Function.Injective F := by
    intro x y he
    have hv : f x.val = f y.val := congrArg Subtype.val he
    rcases mo349186_trich A x.property y.property with h | h | h
    · exact (mo349186_irrefl B (matching y.property).1 (by simpa [hv] using fwd x.property y.property h)).elim
    · exact Subtype.ext h
    · exact (mo349186_irrefl B (matching y.property).1 (by simpa [hv] using fwd y.property x.property h)).elim
  let e : A.order.lt ↪r B.order.lt := ⟨⟨F,inj⟩, by
    intro x y
    refine ⟨fun h => ?_, fun h => fwd x.property y.property h⟩
    rcases mo349186_trich A x.property y.property with hx | hx | hx
    · exact hx
    · have he : x = y := Subtype.ext hx
      subst y
      exact (B.wellOrder.wf.irrefl.irrefl _ h).elim
    · have hy := fwd y.property x.property hx
      exact (mo349186_irrefl B (matching x.property).1
        (mo349186_trans B (matching x.property).1 (matching y.property).1
          (matching x.property).1 h hy)).elim⟩
  exact e.ordinal_type_le
theorem OMA.solution : @OMA.S_mo_349186.claim := by
  refine ⟨mo349186_clock, ?_⟩
  intro bound hbound
  obtain ⟨base, hbase⟩ := Ordinal.lt_iSup_iff.mp hbound
  let A := mo349186_inflate mo349186_labels base
  refine ⟨A, hbase.trans_le (mo349186_inflate_ge _ _), mo349186_lt_churchKleene A, ?_⟩
  rintro ⟨B, hB, s, hs, win⟩
  have hw : Mo349186Play A.order B.order s :=
    ⟨fun h hh => (win h hh).1, fun _ hh => mo349186_atoms_reachable _ win hh⟩
  exact hB.not_ge (mo349186_inflate_minimal mo349186_labels base B hs hw)
