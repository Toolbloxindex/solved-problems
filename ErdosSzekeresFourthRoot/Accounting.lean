module

public import ErdosSzekeresFourthRoot.Stage

/-! A finite sum over mask histories, each with a separate sum over fair words. -/

@[expose] public section
noncomputable section
namespace ES
open Real Finset
open scoped Classical

variable {χ n l e ε A h d H a B : ℕ} {T V j b u C : ℝ}

structure Account (χ n l e A ε : ℕ) (T V j b u C : ℝ) where
  Index : Type
  histories : Finset Index
  ok : Index → Bits → Walk → Prop
  data : ∀ i, Trace χ n e A ε T V (ok i)
  reg : Index → Random
  allWords : Index → Random
  coeff : ℝ
  nn : 0 ≤ coeff
  size : coeff * histories.card ≤ C
  boundR : ∀ i, Moment n (momentOrder l) j b (reg i)
  boundU : ∀ i, Moment n (momentOrder l) j (2*u) (fun s => 2 * allWords i s)
  count : ∀ Q, Counts χ (χ+e) Q (bill (histories ×ˢ Words n)
    (fun z => ok z.1 z.2) (fun z => ticket n V coeff (reg z.1) (allWords z.1) z.2) Q)

def startAccount (χ l e : ℕ) (T V : ℝ) :
    Account χ (χ+e) l e 0 0 T V 0 0 0 1 where
  Index := Unit
  histories := {()}
  ok := fun _ => bottom (χ+e)
  data := fun _ => initialTrace χ e T V
  reg := fun _ _ => 0
  allWords := fun _ _ => 0
  coeff := 1
  nn := zero_le_one
  size := by simp
  boundR := fun _ => Moment.const _ _ _
  boundU := fun _ => by simpa using Moment.const (χ+e) (momentOrder l) 0
  count := by
    intro Q
    simp only [bill,sum_product,sum_singleton,ticket,ite_self,exp_zero,one_mul]
    exact base_counts _ _ _

namespace Account

variable (R : Account χ n l e A ε T V j b u C)
variable (hs : Stage χ l (e+d) (ε+3*H) d h H B a T V)

def next (R : Account χ n l e A ε T V j b u C)
    (hs : Stage χ l (e+d) (ε+3*H) d h H B a T V) (hn : χ ≤ n) (hχ : 0 < χ) :
    Account χ n l (e+d) (A+a) (ε+3*H) T V (j+l)
      (b + costR χ l (e+d) (A+a) (ε+3*H) h T) (u + costU χ l (e+d) (ε+3*H) h)
      (C * stepMult (χ+(e+d)) d H B a) := by
  let m := χ+(e+d)
  let F := Mask.family m d H B a
  let β := ↥F × R.Index
  let ok := fun i : β => child (R.ok i.2) m H B a i.1.val
  let data : ∀ i, Trace χ n (e+d) (A+a) (ε+3*H) T V (ok i) :=
    fun i => (R.data i.2).extend (Mask.family_fits i.1.property)
      (fun he => (hs.low he).2) hn
  let reg := fun i : β => fun s => R.reg i.2 s +
    layerLog m h l ((data i).regularTable h) (data i).mask s
  let allW := fun i : β => fun s => R.allWords i.2 s +
    layerLog m h l (fun _ => ε+3*H) (data i).mask s
  let c := penalty m d H B a
  have hc : 0 ≤ c := penalty_nn _ _ _ _ _
  refine ⟨β,F.attach ×ˢ R.histories,ok,data,reg,allW,c*R.coeff,
    mul_nonneg hc R.nn,?_,?_,?_,?_⟩
  · rw [card_product,card_attach,Nat.cast_mul]
    change _ ≤ C * (c * (F.card : ℝ))
    have hu := mul_le_mul_of_nonneg_right R.size (mul_nonneg hc (Nat.cast_nonneg F.card))
    linarith
  · intro i
    exact (R.boundR i.2).add (hs.reg_moment hn (data i))
  · intro i
    simp only [allW,mul_add]
    exact (R.boundU i.2).add (hs.all_moment hn (data i))
  intro Q
  let I := R.histories ×ˢ Words n
  let good := fun z : R.Index × Bits => R.ok z.1 z.2
  let fee := fun z : R.Index × Bits => ticket n V R.coeff (R.reg z.1) (R.allWords z.1) z.2
  let err := fun z : Mask × R.Index × Bits => if e : z.1 ∈ F then
    (data (⟨z.1,e⟩,z.2.1)).deviation h z.2.2 else fun _ => 0
  let ref := fun z : Mask × R.Index × Bits => if e : z.1 ∈ F then
    reference m (data (⟨z.1,e⟩,z.2.1)).mask z.2.2 else fun _ => 0
  have hu : Trust m h (nodes l) (F ×ˢ I) (extendsMask m H B a good) err ref l := by
    rintro ⟨M,i,s⟩ hz v _
    have hm : M ∈ F := (mem_product.mp hz).1
    let r := data (⟨M,hm⟩,i)
    simp only [err,ref,dite_eq_left hm]
    constructor
    · have he := r.dev_le h s v
      exact (Nat.add_le_add_right (Nat.mul_le_mul_left 4 he) 2).trans (hs.small_error hχ)
    intro w hw
    exact r.trusted h s v hw
  have hpos : 0 < l := lt_of_lt_of_le (by decide) hs.large
  have hw : m ≤ width h l := by
    have h1 : m ≤ 2^l := (Nat.le_succ m).trans hs.size
    exact h1.trans (Nat.le_mul_of_pos_left _ hs.hpos)
  have hc' : ∀ Q, Counts χ (m-d) Q (bill I good fee Q) := by
    rw [show m-d=χ+e by unfold m;omega]
    exact R.count
  have hnn : ∀ i ∈ I, 0 ≤ fee i := fun i _ => mul_nonneg R.nn (exp_pos _).le
  have hN := next_counts hs.hpos hpos hw (show d ≤ m by unfold m;omega) hs.cut hs.pos hs.le
    hs.step hnn hc' hu Q
  refine Eq.mpr (congrArg (Counts χ m Q) ?_) hN
  unfold bill
  rw [sum_product,sum_product]
  rw [sum_product,← sum_attach F]
  apply sum_congr rfl
  intro M _
  rw [sum_product]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro s _
  have hx := ticket_step m n h l V R.coeff c (R.reg i) (R.allWords i) (data (M,i)) s
  simp only [err,ref,dite_eq_left M.property]
  exact congrArg (term (ok (M,i) s) Q) hx

theorem finish (R : Account χ n l e A ε T V j b u C) (hl0 : 0 < l) (hQ : j ≤ momentOrder l) (hn : n+1 ≤ 2^l) (hl : (l:ℝ)+1 ≤ V)
    (hb : 0 ≤ b) (hu : u ≤ V) :
    Counts χ (χ+e) (fun _ => True) (C * ((2:ℝ)^n * (2*exp b))) := by
  intro c P X Y x y ho hg hm hv he hw
  refine (R.count (fun _ => True) c P X Y x y ho hg hm hv he hw).trans ?_
  have hq : 0 < momentOrder l := by
    unfold momentOrder
    positivity
  unfold bill
  rw [sum_product]
  have hcost (i : R.Index) :
      ∑ s ∈ Words n, term (R.ok i s) (fun _ => True) (ticket n V R.coeff (R.reg i) (R.allWords i) s)
      ≤ R.coeff * ((2:ℝ)^n * (2*exp b)) := by
    have h1 := (R.boundR i).finish hq hQ
    have h2 := ((R.boundU i).finish hq hQ).trans (exp_le_exp.mpr (by linarith : 2*u ≤ 2*V))
    have hs := combine_means hn hl hb h1 h2
    have hle := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^n)).mp hs
    rw [mul_comm (2*exp b)] at hle
    apply le_trans _ (mul_le_mul_of_nonneg_left hle R.nn)
    rw [mul_sum]
    apply sum_le_sum
    intro s _
    unfold term ticket
    split
    · exact le_rfl
    exact mul_nonneg R.nn (exp_pos _).le
  refine (sum_le_sum (s := R.histories) (fun i _ => hcost i)).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc,mul_comm _ R.coeff]
  exact mul_le_mul_of_nonneg_right R.size (by positivity)

end Account
end ES
