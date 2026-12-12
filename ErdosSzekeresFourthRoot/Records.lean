module

public import ErdosSzekeresFourthRoot.Errors

/-! Encoding a monotone list by the positions of its entries among separators. -/

@[expose] public section
noncomputable section
namespace ES
open Finset
open scoped Classical

variable {m d A a H B L i : ℕ} {C : Finset ℕ} {f g : ℕ → ℕ} {p q : Pt} {k : Table}

def locations (C : Finset ℕ) (f : ℕ → ℕ) (a : ℕ) (j : Fin C.card) :=
  j.val + f (C.orderEmbOfFin rfl j) / a

def packed (C : Finset ℕ) (f : ℕ → ℕ) (a : ℕ) :=
  univ.image (locations C f a)

theorem packed_subset (hc : C.card ≤ L) (hf : ∀ i ∈ C, f i ≤ d) :
    packed C f a ⊆ range (L + d / a) := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact mem_range.mpr (Nat.add_lt_add_of_lt_of_le (j.isLt.trans_le hc)
    (Nat.div_le_div_right (hf _ (orderEmbOfFin_mem C rfl j))))

theorem loc_strict (C : Finset ℕ) (a : ℕ) (hf : Monotone f) :
    StrictMono (locations C f a) := by
  intro i j h
  exact Nat.add_lt_add_of_lt_of_le h (Nat.div_le_div_right
    (hf ((C.orderEmbOfFin rfl).monotone h.le)))

theorem unpack (hf : Monotone f) (hg : Monotone g)
    (he : packed C f a = packed C g a) (hi : i ∈ C) : f i / a = g i / a := by
  have hc : (packed C f a).card = C.card := by
    rw [packed, card_image_of_injective _ (loc_strict C a hf).injective]
    simp
  have heq : locations C f a = locations C g a := by
    exact (orderEmbOfFin_unique hc (fun j => mem_image_of_mem _ (mem_univ j))
      (loc_strict C a hf)).trans (orderEmbOfFin_unique hc
        (fun j => he.symm ▸ (show locations C g a j ∈ packed C g a from
          mem_image_of_mem _ (mem_univ j))) (loc_strict C a hg)).symm
  have hr : i ∈ Set.range (C.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hi
  obtain ⟨j,rfl⟩ := hr
  exact Nat.add_left_cancel (congrFun heq j)

def hits (m d H : ℕ) (f : ℕ → ℕ) : Fin (d/H) → Fin (m+1) :=
  fun l => ⟨hit m f ((l.val+1)*H),by
    unfold hit
    split
    · rename_i h; exact Nat.lt_succ_of_le (Nat.find_spec h).1
    omega⟩

theorem hits_eq (he : hits m d H f = hits m d H g) (hi : i < d/H) :
    hit m f ((i+1)*H) = hit m g ((i+1)*H) :=
  congrArg Fin.val (congrFun he ⟨i,hi⟩)

theorem passages_eq (he : hits m d H f = hits m d H g) :
    passages m d H f = passages m d H g :=
  image_congr (fun _ hi => hits_eq he (mem_range.mp hi))

theorem grid_card (m B : ℕ) : (grid m B).card ≤ m / B + 2 := by
  apply (card_insert_le _ _).trans
  exact Nat.add_le_add_right (card_image_le.trans (card_range _).le) 1

theorem checkpoint_card (A d H B : ℕ) (k : Table) (p : Pt) :
    (checkpoints A d H B k p).card ≤ A / B + 2 + d / H := by
  refine (card_union_le _ _).trans (Nat.add_le_add (grid_card A B) ?_)
  exact card_image_le.trans (card_range _).le

abbrev Code (m d H : ℕ) := (Fin (d/H) → Fin (m+1)) × Finset ℕ

def codes (m d H L a : ℕ) : Finset (Code m d H) :=
  univ ×ˢ (range (L + d / a)).powerset

theorem codes_card (m d H L a : ℕ) :
    (codes m d H L a).card = (m+1)^(d/H) * 2^(L+d/a) := by
  simp [codes]

def rCode (A d H B a : ℕ) (k : Table) (p : Pt) : Code A d H :=
  let C := checkpoints A d H B k p
  (hits A d H (full A d k p),packed C (loss C d k p) a)

theorem rCode_mem (A d H B a : ℕ) (k : Table) (p : Pt) :
    rCode A d H B a k p ∈ codes A d H (A/B + 2 + d/H) a :=
  mem_product.mpr ⟨mem_univ _,mem_powerset.mpr (packed_subset
    (checkpoint_card _ _ _ _ _ _) (fun _ _ => loss_cap))⟩

theorem rCode_check (he : rCode A d H B a k p = rCode A d H B a k q) :
    checkpoints A d H B k p = checkpoints A d H B k q :=
  congrArg (grid A B ∪ ·) (passages_eq (congrArg Prod.fst he))

theorem rCode_agree {S : Points} (he : ∀ p ∈ S, ∀ q ∈ S, rCode A d H B a k p = rCode A d H B a k q)
    (hc : ∀ p ∈ S, C = checkpoints A d H B k p) : Agree C d a k S := by
  intro p hp q hq i hi
  have hu := congrArg Prod.snd (he p hp q hq)
  simp only [rCode, ← hc p hp, ← hc q hq] at hu
  exact congrArg (· * a) (unpack (loss_mono _ _ _ _) (loss_mono _ _ _ _) hu hi)

def tCode (m d H B a : ℕ) (f : ℕ → ℕ) : Code m d H :=
  (hits m d H f, packed (grid m B) f a)

theorem grid_le (hB : 0 < B) (hi : i ∈ grid m B) : i ≤ m := by
  rcases mem_insert.mp hi with rfl|hi
  · exact le_rfl
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
  exact (Nat.le_div_iff_mul_le hB).mp (Nat.le_of_lt_succ (mem_range.mp hu))

theorem tCode_mem (hB : 0 < B) (hf : Monotone f) (he : f m = d) :
    tCode m d H B a f ∈ codes m d H (m/B + 2) a :=
  mem_product.mpr ⟨mem_univ _,mem_powerset.mpr (packed_subset
    (grid_card _ _) (fun _ hi => (hf (grid_le hB hi)).trans_eq he))⟩

theorem tCode_agree (hf : Monotone f) (hg : Monotone g)
    (he : tCode m d H B a f = tCode m d H B a g) : SameTime m d H B a f g :=
  ⟨fun _ hi => hits_eq (congrArg Prod.fst he) hi,
    fun _ hi => unpack hf hg (congrArg Prod.snd he) hi⟩

end ES
