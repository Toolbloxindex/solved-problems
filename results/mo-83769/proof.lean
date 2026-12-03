import OMAStatements.S_mo_83769

open OMA.S_mo_83769 MvPolynomial
open scoped BigOperators

namespace OMA.Mo83769

noncomputable section

universe u v w
variable {K : Type u} [Field K]
variable {A : Type v} {B : Type w} {ι κ τ : Type}

def Poly (c : A → ι → K) (f : A → K) : Prop :=
  ∃ p : MvPolynomial ι K, ∀ x, eval (c x) p = f x

def Reg (c : A → ι → K) (d : B → κ → K) (f : A → B) : Prop :=
  ∀ j, Poly c (fun x => d (f x) j)

def pair (c : A → ι → K) (d : B → κ → K) (x : A × B) : ι ⊕ κ → K :=
  Sum.elim (c x.1) (d x.2)

lemma poly_coord (c : A → ι → K) (i : ι) : Poly c (fun x => c x i) :=
  ⟨X i, fun _ => eval_X _⟩

lemma poly_const (c : A → ι → K) (k : K) : Poly c (fun _ => k) :=
  ⟨C k, fun _ => eval_C _⟩

lemma Poly.add {c : A → ι → K} {f g : A → K} (hf : Poly c f) (hg : Poly c g) :
    Poly c (f + g) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun x => by simp [hp, hq]⟩

lemma Poly.mul {c : A → ι → K} {f g : A → K} (hf : Poly c f) (hg : Poly c g) :
    Poly c (f * g) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun x => by simp [hp, hq]⟩

lemma Poly.comp {c : A → ι → K} {d : B → κ → K} {f : B → K} {g : A → B}
    (hf : Poly d f) (hg : Reg c d g) : Poly c (f ∘ g) := by
  classical
  obtain ⟨p, hp⟩ := hf
  choose q hq using hg
  refine ⟨eval₂Hom C q p, fun x => ?_⟩
  have hc : (eval (c x)).comp (C : K →+* MvPolynomial ι K) = RingHom.id K := by
    ext k
    simp
  change eval (c x) (eval₂ C q p) = f (g x)
  rw [eval_eval₂, hc]
  change eval (fun j => eval (c x) (q j)) p = f (g x)
  rw [show (fun j => eval (c x) (q j)) = d (g x) from funext (fun j => hq j x)]
  exact hp _

lemma Reg.comp {C₀ : Type*} {c : A → ι → K} {d : B → κ → K} {e : C₀ → τ → K}
    {f : B → C₀} {g : A → B} (hf : Reg d e f) (hg : Reg c d g) :
    Reg c e (f ∘ g) := fun j => (hf j).comp hg

lemma Reg.restrict {C₀ : Type*} {c : A → ι → K} {d : B → κ → K}
    {f : A → B} (hf : Reg c d f) (g : C₀ → A) : Reg (c ∘ g) d (f ∘ g) := by
  intro j
  obtain ⟨p, hp⟩ := hf j
  exact ⟨p, fun x => hp (g x)⟩

lemma reg_pair {C₀ : Type*} {c : A → ι → K} {d : B → κ → K} {e : C₀ → τ → K}
    {f : C₀ → A} {g : C₀ → B} (hf : Reg e c f) (hg : Reg e d g) :
    Reg e (pair c d) (fun x => (f x, g x)) := by
  intro j
  cases j with
  | inl i => exact hf i
  | inr i => exact hg i

lemma reg_fst (c : A → ι → K) (d : B → κ → K) : Reg (pair c d) c Prod.fst :=
  fun i => poly_coord (pair c d) (.inl i)

lemma reg_snd (c : A → ι → K) (d : B → κ → K) : Reg (pair c d) d Prod.snd :=
  fun i => poly_coord (pair c d) (.inr i)

lemma reg_id (c : A → ι → K) : Reg c c id := poly_coord c

lemma reg_const (c : A → ι → K) (d : B → κ → K) (b : B) : Reg c d (fun _ => b) :=
  fun j => poly_const c (d b j)

def Closed (s : Set (ι → K)) : Prop :=
  ∃ E : Set (MvPolynomial ι K), s = {x | ∀ p ∈ E, eval x p = 0}

lemma closed_inter {s t : Set (ι → K)} (hs : Closed s) (ht : Closed t) :
    Closed (s ∩ t) := by
  obtain ⟨E, rfl⟩ := hs
  obtain ⟨F, rfl⟩ := ht
  exact ⟨E ∪ F, by ext x; simp [or_imp, forall_and]⟩

lemma closed_preimage {s : Set (κ → K)} (h : Closed s) {f : (ι → K) → κ → K}
    (hf : Reg id id f) : Closed (f ⁻¹' s) := by
  classical
  obtain ⟨E, rfl⟩ := h
  have hg (p : MvPolynomial κ K) : Poly (id : (ι → K) → _) (fun x => eval (f x) p) :=
    (show Poly id (fun x => eval x p) from ⟨p, fun _ => rfl⟩).comp hf
  choose q hq using hg
  exact ⟨q '' E, by
    ext x
    change (∀ p ∈ E, eval (f x) p = 0) ↔ _
    simp only [Set.mem_ofPred_eq, Set.forall_mem_image]
    have he (p : MvPolynomial κ K) : eval x (q p) = eval (f x) p := hq p x
    simp only [he]⟩

def cl (c : A → ι → K) (s : Set A) : Set A :=
  {x | ∀ p : MvPolynomial ι K, (∀ y ∈ s, eval (c y) p = 0) → eval (c x) p = 0}

lemma subset_cl (c : A → ι → K) (s : Set A) : s ⊆ cl c s :=
  fun _ hx _ hp => hp _ hx

lemma cl_mono (c : A → ι → K) {s t : Set A} (h : s ⊆ t) : cl c s ⊆ cl c t :=
  fun _ hx p hp => hx p fun y hy => hp y (h hy)

lemma cl_map {c : A → ι → K} {d : B → κ → K} {f : A → B} (h : Reg c d f)
    {s : Set A} {t : Set B} (hst : Set.MapsTo f s t) :
    Set.MapsTo f (cl c s) (cl d t) := by
  intro x hx p hp
  obtain ⟨q, hq⟩ := (show Poly d (fun y => eval (d y) p) from ⟨p, fun _ => rfl⟩).comp h
  exact (hq x).symm.trans (hx q (fun y hy => (hq y).trans (hp _ (hst hy))))

lemma eq_cl {c : A → ι → K} {d : B → κ → K} (hd : Function.Injective d)
    {f g : A → B} (hf : Reg c d f) (hg : Reg c d g)
    {s : Set A} (h : Set.EqOn f g s) : Set.EqOn f g (cl c s) := by
  intro x hx
  apply hd
  funext j
  obtain ⟨p, hp⟩ := hf j
  obtain ⟨q, hq⟩ := hg j
  have he := hx (p - q) (fun y hy => by simp only [map_sub, hp, hq, h hy, sub_self])
  exact sub_eq_zero.mp (by simpa only [map_sub, hp, hq] using he)

lemma cl_stable [Finite ι] (c : A → ι → K) (a : ℕ → A) :
    ∃ n, ∀ m ≥ n, cl c (a '' Set.Ici n) = cl c (a '' Set.Ici m) := by
  let I (n : ℕ) : Ideal (MvPolynomial ι K) :=
    ⨅ x : Set.Ici n, RingHom.ker (eval (c (a x.1)))
  have hI : Monotone I := by
    intro n m h p hp
    simp only [I, Ideal.mem_iInf, RingHom.mem_ker] at hp ⊢
    exact fun x => hp ⟨x.1, h.trans x.2⟩
  obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition ⟨I, hI⟩
  have hi (n : ℕ) (p : MvPolynomial ι K) :
      p ∈ I n ↔ ∀ y ∈ a '' Set.Ici n, eval (c y) p = 0 := by
    simp only [I, Ideal.mem_iInf, RingHom.mem_ker, Set.forall_mem_image]
    exact Subtype.forall
  refine ⟨n, fun m hm => ?_⟩
  ext x
  change (∀ p, _ → _) ↔ (∀ p, _ → _)
  have hnm : I n = I m := hn m hm
  simp only [← hi, hnm]

lemma closed_cl (s : Set (ι → K)) : Closed (cl id s) :=
  ⟨{p | ∀ y ∈ s, eval y p = 0}, rfl⟩

lemma closed_image_cl {c : A → ι → K} (hc : Closed (Set.range c)) (s : Set A) :
    Closed (c '' cl c s) := by
  convert closed_inter hc (closed_cl (c '' s)) using 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, rfl⟩, fun p hp => hy p (fun z hz => hp _ ⟨z, hz, rfl⟩)⟩
  · rintro ⟨⟨y, rfl⟩, hy⟩
    exact ⟨y, fun p hp => hy p (by rintro _ ⟨z, hz, rfl⟩; exact hp z hz), rfl⟩

lemma cl_of_subset_closed {c : A → ι → K} {s : Set A} {t : Set (ι → K)}
    (ht : Closed t) (h : ∀ x ∈ s, c x ∈ t) : ∀ x ∈ cl c s, c x ∈ t := by
  obtain ⟨E, rfl⟩ := ht
  exact fun x hx p hp => hx p fun y hy => h y hy p hp

def specialize (b : κ → K) : MvPolynomial (ι ⊕ κ) K →+* MvPolynomial ι K :=
  eval₂Hom C (Sum.elim X (C ∘ b))

lemma eval_specialize (a : ι → K) (b : κ → K) (p : MvPolynomial (ι ⊕ κ) K) :
    eval a (specialize b p) = eval (Sum.elim a b) p := by
  have hc : (eval a).comp (C : K →+* MvPolynomial ι K) = RingHom.id K := by
    ext k
    simp
  change eval a (eval₂ C (Sum.elim X (C ∘ b)) p) = _
  rw [eval_eval₂, hc]
  congr 1
  funext j
  cases j <;> simp

lemma specialize_finite (p : MvPolynomial (ι ⊕ κ) K) :
    ∃ V : Submodule K (MvPolynomial ι K), V.FG ∧ ∀ b : κ → K, specialize b p ∈ V := by
  induction p using MvPolynomial.induction_on with
  | C k =>
    refine ⟨K ∙ C k, Submodule.fg_span_singleton _, fun b => ?_⟩
    simp [specialize, Submodule.subset_span]
  | add p q hp hq =>
    obtain ⟨V, hV, hp⟩ := hp
    obtain ⟨W, hW, hq⟩ := hq
    exact ⟨V ⊔ W, hV.sup hW, fun b => by
      rw [map_add]
      exact Submodule.add_mem_sup (hp b) (hq b)⟩
  | mul_X p j hp =>
    obtain ⟨V, hV, hp⟩ := hp
    cases j with
    | inl i =>
      let F := LinearMap.mulRight K (X i : MvPolynomial ι K)
      refine ⟨V.map F, hV.map F, fun b => ?_⟩
      rw [map_mul]
      change specialize b p * _ ∈ V.map F
      rw [show specialize b (X (Sum.inl i)) = X i by simp [specialize]]
      exact Submodule.mem_map_of_mem (f := F) (hp b)
    | inr i =>
      refine ⟨V, hV, fun b => ?_⟩
      rw [map_mul, show specialize b (X (Sum.inr i)) = C (b i) by simp [specialize], mul_comm]
      simpa only [Algebra.smul_def, algebraMap_eq] using V.smul_mem (b i) (hp b)

def evalLin (c : A → ι → K) : MvPolynomial ι K →ₗ[K] (A → K) where
  toFun p x := eval (c x) p
  map_add' p q := by ext x; simp
  map_smul' k p := by ext x; simp [Algebra.smul_def]

lemma mem_evalLin {c : A → ι → K} {f : A → K} :
    f ∈ (evalLin c).range ↔ Poly c f := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p, fun _ => rfl⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, funext hp⟩

def Amul {A : Type v} [Mul A] : A × A → A := fun x => x.1 * x.2

lemma reg_right [Mul A] {c : A → ι → K} (hm : Reg (pair c c) c Amul) (b : A) :
    Reg c c (fun x => x * b) :=
  hm.comp (reg_pair (reg_id c) (reg_const c c b))

lemma reg_left [Mul A] {c : A → ι → K} (hm : Reg (pair c c) c Amul) (b : A) :
    Reg c c (fun x => b * x) :=
  hm.comp (reg_pair (reg_const c c b) (reg_id c))

def pos (n : ℕ) : Positive := Multiplicative.ofAdd (Nat.succPNat n)

def pval (n : Positive) : ℕ := n.toAdd.val

lemma pval_pos (n : Positive) : 0 < pval n := n.toAdd.pos

lemma pos_add (n m : ℕ) : pos n * pos m = pos (n + m + 1) := by
  apply PNat.coe_injective
  change (↑(Nat.succPNat n + Nat.succPNat m) : ℕ) = (n + m + 1) + 1
  rw [PNat.add_coe]
  change n + 1 + (m + 1) = _
  omega

lemma pval_mul (n m : Positive) : pval (n * m) = pval n + pval m :=
  PNat.add_coe n.toAdd m.toAdd

lemma pos_pval (n : Positive) : pos (pval n - 1) = n := by
  apply PNat.coe_injective
  change pval n - 1 + 1 = pval n
  exact Nat.sub_add_cancel (pval_pos n)

lemma pval_injective : Function.Injective pval := PNat.coe_injective

section Orbit

variable [Semigroup A] {c : A → ι → K}
variable (m : Positive →ₙ* A)

def orbit (n : ℕ) : A := m (pos n)

lemma orbit_mul (n j : ℕ) : orbit m n * orbit m j = orbit m (n + j + 1) := by
  simp only [orbit, ← map_mul, pos_add]

def tail (c : A → ι → K) (N : ℕ) := cl c (orbit m '' Set.Ici N)

lemma orbit_mem_tail (N n : ℕ) (h : N ≤ n) : orbit m n ∈ tail m c N :=
  subset_cl c _ ⟨n, h, rfl⟩

lemma orbit_left (hm : Reg (pair c c) c Amul) (hc : Function.Injective c)
    (j N : ℕ) : Set.EqOn (fun x => orbit m j * x) (fun x => x * orbit m j) (tail m c N) :=
  eq_cl hc (reg_left hm _) (reg_right hm _) (by
    rintro _ ⟨n, _, rfl⟩
    simp only [orbit_mul, Nat.add_comm j n])

lemma orbit_right_mem (hm : Reg (pair c c) c Amul) (j N : ℕ) :
    Set.MapsTo (fun x => x * orbit m j) (tail m c N) (tail m c N) :=
  cl_map (reg_right hm _) (by
    rintro _ ⟨n, hn, rfl⟩
    change orbit m n * orbit m j ∈ _
    rw [orbit_mul]
    exact ⟨n + j + 1, by change N ≤ n at hn; change N ≤ n + j + 1; omega, rfl⟩)

lemma orbit_left_mem (hm : Reg (pair c c) c Amul) (j N : ℕ) :
    Set.MapsTo (fun x => orbit m j * x) (tail m c N) (tail m c N) :=
  cl_map (reg_left hm _) (by
    rintro _ ⟨n, hn, rfl⟩
    change orbit m j * orbit m n ∈ _
    rw [orbit_mul]
    exact ⟨j + n + 1, by change N ≤ n at hn; change N ≤ j + n + 1; omega, rfl⟩)

lemma mul_mem_tail (hm : Reg (pair c c) c Amul) (N : ℕ)
    {x y : A}
    (hx : x ∈ tail m c N) (hy : y ∈ tail m c N) : x * y ∈ tail m c N := by
  have hc (z : A) (hz : z ∈ orbit m '' Set.Ici N) : z * y ∈ tail m c N := by
    obtain ⟨n, _, rfl⟩ := hz
    exact orbit_left_mem m hm n N hy
  intro p hp
  obtain ⟨q, hq⟩ := (show Poly c (fun z => eval (c z) p) from ⟨p, fun _ => rfl⟩).comp (reg_right hm y)
  exact (hq x).symm.trans (hx q (fun z hz => (hq z).trans (hc z hz p hp)))

lemma mul_comm_tail (hm : Reg (pair c c) c Amul) (hc : Function.Injective c) (N : ℕ)
    {x y : A} (hx : x ∈ tail m c N) (hy : y ∈ tail m c N) : x * y = y * x :=
  eq_cl hc (reg_right hm y) (reg_left hm y)
    (by rintro _ ⟨n, _, rfl⟩; exact orbit_left m hm hc n N hy) hx

def orbitShift (hm : Reg (pair c c) c Amul) (N : ℕ) :
    tail m c N → tail m c N :=
  fun x => ⟨x.1 * orbit m 0, orbit_right_mem m hm 0 N x.2⟩

lemma iterate_orbitShift (hm : Reg (pair c c) c Amul) (N k : ℕ) (x : tail m c N) :
    ((orbitShift m hm N)^[k+1] x).1 = x.1 * orbit m k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change ((orbitShift m hm N)^[k+1] x).1 * orbit m 0 = _
    rw [ih, mul_assoc, orbit_mul]

-- Right translation preserves a finite-dimensional span of polynomial coordinate functions.
lemma shift_linear_inverse (hm : Reg (pair c c) c Amul) {N : ℕ}
    (hN : tail m c N = tail m c (N+1)) (j : ι) :
    ∃ p : MvPolynomial ι K,
      ∀ x : tail m c N, eval (c (x.1 * orbit m 0)) p = c x.1 j := by
  let T := tail m c N
  let d : T → ι → K := c ∘ Subtype.val
  let f : T → T := orbitShift m hm N
  let g (n : ℕ) (x : T) : K := d (f^[n] x) j
  let W : Submodule K (T → K) := Submodule.span K (Set.range g)
  obtain ⟨p, hp⟩ := hm j
  obtain ⟨V, hV, hspec⟩ := specialize_finite p
  let V' : Submodule K (T → K) := (V ⊔ K ∙ X j).map (evalLin d)
  have hV' : V'.FG := (hV.sup (Submodule.fg_span_singleton _)).map _
  have gV (n : ℕ) : g n ∈ V' := by
    cases n with
    | zero =>
      refine ⟨X j, (show K ∙ (X j : MvPolynomial ι K) ≤ V ⊔ K ∙ X j from le_sup_right) (Submodule.subset_span (by simp)), ?_⟩
      funext x
      exact eval_X _
    | succ k =>
      refine ⟨specialize (c (orbit m k)) p, (show V ≤ V ⊔ K ∙ X j from le_sup_left) (hspec _), ?_⟩
      funext x
      change eval (c x.1) (specialize (c (orbit m k)) p) = c ((f^[k+1] x).1) j
      rw [eval_specialize, iterate_orbitShift]
      exact hp (x.1, orbit m k)
  have hWV : W ≤ V' := Submodule.span_le.mpr (by rintro _ ⟨n, rfl⟩; exact gV n)
  letI : Module.Finite K V' := Module.Finite.of_fg hV'
  letI : FiniteDimensional K W := Submodule.finiteDimensional_of_le hWV
  have wpoly {w : T → K} (hw : w ∈ W) : Poly d w := by
    obtain ⟨q, _, rfl⟩ := hWV hw
    exact ⟨q, fun _ => rfl⟩
  let L : (T → K) →ₗ[K] (T → K) := LinearMap.funLeft K K f
  have hL : ∀ w ∈ W, L w ∈ W := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨n, rfl⟩ := hw
      have hh : L (g n) = g (n+1) := by funext x; exact congrArg (fun y => d y j) (Function.iterate_succ_apply f n x).symm
      rw [hh]
      exact Submodule.subset_span ⟨n+1, rfl⟩
    | zero => simpa only [map_zero] using W.zero_mem
    | add x y _ _ hx hy => simpa only [map_add] using W.add_mem hx hy
    | smul a x _ hx => simpa only [map_smul] using W.smul_mem a hx
  let L' : W →ₗ[K] W := (L.comp W.subtype).codRestrict W (fun w => hL w w.2)
  have hzero (w : W) (hw : L' w = 0) : w = 0 := by
    obtain ⟨q, hq⟩ := wpoly w.2
    apply Subtype.ext
    funext x
    have H : x.1 ∈ tail m c (N + 1) := hN ▸ x.2
    change w.1 x = 0
    rw [← hq x]
    apply H q
    rintro _ ⟨k, hk, rfl⟩
    let y : T := ⟨orbit m (k-1), orbit_mem_tail m N (k-1) (by change N + 1 ≤ k at hk; omega)⟩
    have he : (f y).1 = orbit m k := by
      change orbit m (k-1) * orbit m 0 = _
      rw [orbit_mul]
      congr 1
      change N + 1 ≤ k at hk
      omega
    rw [← he]
    exact (hq (f y)).trans (congrArg (fun z : W => z.1 y) hw)
  have hinj : Function.Injective L' := by
    intro x y he
    have hz : L' (x - y) = 0 := by rw [map_sub, he, sub_self]
    exact sub_eq_zero.mp (hzero _ hz)
  obtain ⟨w, hw⟩ := LinearMap.surjective_of_injective hinj
    (⟨g 0, Submodule.subset_span ⟨0, rfl⟩⟩ : W)
  obtain ⟨q, hq⟩ := wpoly w.2
  exact ⟨q, fun x => (hq (f x)).trans (congrArg (fun z : W => z.1 x) hw)⟩

lemma shift_surjective (hm : Reg (pair c c) c Amul) (hc : Function.Injective c)
    (hclosed : Closed (Set.range c)) {N : ℕ}
    (hN : tail m c N = tail m c (N+1)) : Function.Surjective (orbitShift m hm N) := by
  classical
  choose p hp using shift_linear_inverse m hm hN
  let r (a : A) (j : ι) := eval (c a) (p j)
  have hr : Reg c (id : (ι → K) → _) r := fun j => ⟨p j, fun _ => rfl⟩
  let s : Set A := orbit m '' Set.Ici (N+1)
  have hx (x : tail m c N) : r (orbitShift m hm N x).1 = c x.1 := funext (fun j => hp j x)
  have image_mem {a : A} (ha : a ∈ s) : ∃ y : tail m c N,
      (orbitShift m hm N y).1 = a := by
    obtain ⟨k, hk, rfl⟩ := ha
    change N + 1 ≤ k at hk
    refine ⟨⟨orbit m (k-1), orbit_mem_tail m N _ (by omega)⟩, ?_⟩
    change orbit m (k-1) * orbit m 0 = _
    rw [orbit_mul]
    congr 1
    omega
  have hmap (x : tail m c N) : r x.1 ∈ c '' tail m c N := by
    apply cl_of_subset_closed (c := r) (s := s) (closed_image_cl hclosed _)
    · intro a ha
      obtain ⟨y, hy⟩ := image_mem ha
      exact ⟨y.1, y.2, (hx y).symm.trans (congrArg r hy)⟩
    · change ∀ q : MvPolynomial ι K, _ → _
      intro q hq
      obtain ⟨v, hv⟩ := (show Poly id (fun z : ι → K => eval z q) from ⟨q, fun _ => rfl⟩).comp hr
      have he : x.1 ∈ cl c s := by
        change x.1 ∈ tail m c (N+1)
        rw [← hN]
        exact x.2
      exact (hv x.1).symm.trans (he v (fun a ha => (hv a).trans (hq _ ha)))
  have hm' := hm
  choose q hq using hm'
  let R (z : ι → K) (j : ι) := eval (Sum.elim z (c (orbit m 0))) (q j)
  have hR : Reg (id : (ι → K) → _) (id : (ι → K) → _) R :=
    fun j => ⟨specialize (c (orbit m 0)) (q j), fun z => eval_specialize z _ _⟩
  have hRc (a : A) : R (c a) = c (a * orbit m 0) :=
    funext (fun j => hq j (a, orbit m 0))
  have hrid : Set.EqOn (R ∘ r) c (cl c s) := by
    apply eq_cl (d := id) (fun _ _ h => h) (hR.comp hr) (reg_id c)
    intro a ha
    obtain ⟨y, hy⟩ := image_mem ha
    rw [← hy]
    exact (congrArg R (hx y)).trans (hRc y.1)
  intro x
  obtain ⟨y, hy, hey⟩ := hmap x
  refine ⟨⟨y, hy⟩, Subtype.ext (hc ?_)⟩
  change c (y * orbit m 0) = c x.1
  rw [← hRc, hey]
  exact hrid (by change x.1 ∈ tail m c (N+1); rw [← hN]; exact x.2)

end Orbit

def Reindex (e : ι ≃ κ) (x : ι → K) : κ → K := x ∘ e.symm

lemma reg_reindex (e : ι ≃ κ) : Reg (id : (ι → K) → _) (id : (κ → K) → _) (Reindex e) :=
  fun j => poly_coord id (e.symm j)

lemma closed_eq {f g : (ι → K) → κ → K} (hf : Reg id id f) (hg : Reg id id g) :
    Closed {x | f x = g x} := by
  classical
  choose p hp using hf
  choose q hq using hg
  refine ⟨Set.range (fun j => p j - q j), ?_⟩
  ext x
  change f x = g x ↔ _
  rw [funext_iff]
  have h₁ (j : κ) : eval x (p j) = f x j := hp j x
  have h₂ (j : κ) : eval x (q j) = g x j := hq j x
  simp only [Set.mem_ofPred_eq, Set.forall_mem_range, map_sub, h₁, h₂, sub_eq_zero]

lemma closed_singleton (x : ι → K) : Closed ({x} : Set (ι → K)) :=
  closed_eq (reg_id id) (reg_const id id x)

lemma closed_union {s t : Set (ι → K)} (hs : Closed s) (ht : Closed t) :
    Closed (s ∪ t) := by
  classical
  obtain ⟨E, rfl⟩ := hs
  obtain ⟨F, rfl⟩ := ht
  refine ⟨{p | ∃ e ∈ E, ∃ f ∈ F, p = e * f}, ?_⟩
  ext x
  constructor
  · intro hx p hp
    obtain ⟨e, he, f, hf, rfl⟩ := hp
    rw [map_mul]
    rcases hx with hx | hx
    · rw [hx e he, zero_mul]
    · rw [hx f hf, mul_zero]
  · intro hx
    by_cases h : ∀ e ∈ E, eval x e = 0
    · exact Or.inl h
    · push_neg at h
      obtain ⟨e, he, hn⟩ := h
      exact Or.inr fun f hf =>
        (mul_eq_zero.mp (by simpa only [map_mul] using hx (e * f) ⟨e, he, f, hf, rfl⟩)).resolve_left hn

lemma closed_empty : Closed (∅ : Set (ι → K)) := by
  refine ⟨{1}, ?_⟩
  ext x
  simp

lemma closed_finite {s : Set (ι → K)} (h : s.Finite) : Closed s := by
  induction s, h using Set.Finite.induction_on with
  | empty => exact closed_empty
  | @insert x s hx hs ih =>
    rw [← Set.singleton_union]
    exact closed_union (closed_singleton x) ih

lemma pair_injective {c : A → ι → K} {d : B → κ → K}
    (hc : Function.Injective c) (hd : Function.Injective d) : Function.Injective (pair c d) := by
  intro x y h
  exact Prod.ext (hc (funext fun j => congrFun h (.inl j)))
    (hd (funext fun j => congrFun h (.inr j)))

lemma closed_pair {c : A → ι → K} {d : B → κ → K}
    (hc : Closed (Set.range c)) (hd : Closed (Set.range d)) : Closed (Set.range (pair c d)) := by
  have h₁ : Closed ((fun x : ι ⊕ κ → K => x ∘ Sum.inl) ⁻¹' Set.range c) :=
    closed_preimage hc (fun j => poly_coord (id : (ι ⊕ κ → K) → _) (Sum.inl j))
  have h₂ : Closed ((fun x : ι ⊕ κ → K => x ∘ Sum.inr) ⁻¹' Set.range d) :=
    closed_preimage hd (fun j => poly_coord (id : (ι ⊕ κ → K) → _) (Sum.inr j))
  convert closed_inter h₁ h₂ using 1
  ext x
  constructor
  · rintro ⟨⟨a,b⟩, rfl⟩
    exact ⟨⟨a,rfl⟩, ⟨b,rfl⟩⟩
  · rintro ⟨⟨a,ha⟩, ⟨b,hb⟩⟩
    exact ⟨(a,b), funext (fun j => Sum.casesOn j (congrFun ha) (congrFun hb))⟩

lemma closed_locus {c : A → ι → K} (hc : Closed (Set.range c)) {d : B → κ → K}
    (hd : Function.Injective d) {f g : A → B} (hf : Reg c d f) (hg : Reg c d g) :
    Closed (Set.range (fun x : {x // f x = g x} => c x.1)) := by
  classical
  choose p hp using hf
  choose q hq using hg
  let F (z : ι → K) (j : κ) := eval z (p j)
  let G (z : ι → K) (j : κ) := eval z (q j)
  have hF : Reg id id F := fun j => ⟨p j, fun _ => rfl⟩
  have hG : Reg id id G := fun j => ⟨q j, fun _ => rfl⟩
  convert closed_inter hc (closed_eq hF hG) using 1
  ext z
  constructor
  · rintro ⟨⟨x, hx⟩, rfl⟩
    exact ⟨⟨x,rfl⟩, funext fun j => (hp j x).trans ((congrArg (fun t => d t j) hx).trans (hq j x).symm)⟩
  · rintro ⟨⟨x,rfl⟩, hx⟩
    have he : f x = g x := hd (funext fun j => (hp j x).symm.trans ((congrFun hx j).trans (hq j x)))
    exact ⟨⟨x,he⟩,rfl⟩

structure Realization (K : Type u) [Field K] (A : Type v) where
  dim : Type
  finite : Fintype dim
  coord : A → dim → K
  injective : Function.Injective coord
  closed : Closed (Set.range coord)

abbrev targetRep (S : AffineSemigroup K) : Realization K S.space.points where
  dim := Fin S.space.dim
  finite := inferInstance
  coord := Subtype.val
  injective := Subtype.val_injective
  closed := by
    change Closed (Set.range (Subtype.val : S.space.points → _))
    rw [show Set.range (Subtype.val : S.space.points → _) = S.space.points by
      ext x; exact ⟨fun ⟨y, h⟩ => h ▸ y.2, fun h => ⟨⟨x,h⟩,rfl⟩⟩]
    exact S.space.closed

def Realization.eFin (R : Realization K A) : R.dim ≃ Fin (@Fintype.card _ R.finite) :=
  @Fintype.equivFin _ R.finite

def Realization.space (R : Realization K A) : AffineSet K where
  dim := @Fintype.card _ R.finite
  points := Set.range (Reindex R.eFin ∘ R.coord)
  closed := by
    change Closed (Set.range (Reindex R.eFin ∘ R.coord))
    suffices he : Set.range (Reindex R.eFin ∘ R.coord) = Reindex R.eFin.symm ⁻¹' Set.range R.coord by
      rw [he]
      exact closed_preimage R.closed (reg_reindex R.eFin.symm)
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, by funext j; simp [Reindex]⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, by funext j; simpa [Reindex] using congrFun ha (R.eFin.symm j)⟩

def Realization.equiv (R : Realization K A) : A ≃ R.space.points :=
  Equiv.ofInjective _ (fun x y h => R.injective (funext fun j => by
    simpa [Reindex] using congrFun h (R.eFin j)))

lemma Realization.reg_encode (R : Realization K A) : Reg R.coord (Subtype.val : R.space.points → _) R.equiv :=
  (reg_reindex R.eFin).comp (reg_id R.coord)

lemma Realization.reg_decode (R : Realization K A) : Reg (Subtype.val : R.space.points → _) R.coord R.equiv.symm := by
  intro j
  refine ⟨X (R.eFin j), fun x => ?_⟩
  refine (eval_X _).trans ?_
  have h : Reindex R.eFin (R.coord (R.equiv.symm x)) = x.val :=
    congrArg Subtype.val (R.equiv.apply_symm_apply x)
  have hh : R.coord (R.equiv.symm x) j = x.val (R.eFin j) := by
    simpa [Reindex] using congrFun h (R.eFin j)
  exact hh.symm

def Realization.pack [Semigroup A] (R : Realization K A)
    (hm : Reg (pair R.coord R.coord) R.coord Amul) : AffineSemigroup K where
  space := R.space
  semigroup :=
    { mul := fun a b => R.equiv (R.equiv.symm a * R.equiv.symm b)
      mul_assoc := by
        intro a b c
        change R.equiv (R.equiv.symm (R.equiv _) * _) = R.equiv (_ * R.equiv.symm (R.equiv _))
        simp only [Equiv.symm_apply_apply, mul_assoc] }
  regularMul := by
    let d : R.space.points → _ := Subtype.val
    have h := R.reg_encode.comp (hm.comp (reg_pair
      (R.reg_decode.comp (reg_fst d d)) (R.reg_decode.comp (reg_snd d d))))
    intro j
    obtain ⟨p, hp⟩ := h j
    exact ⟨p, fun x y => hp (x,y)⟩

def Realization.toPacked [Semigroup A] (R : Realization K A)
    (hm : Reg (pair R.coord R.coord) R.coord Amul) : A ≃* (R.pack hm).space.points where
  toEquiv := R.equiv
  map_mul' x y := by change _ = R.equiv (R.equiv.symm (R.equiv x) * R.equiv.symm (R.equiv y)); simp

lemma Realization.algebraicGroup [Group A] (R : Realization K A)
    (hm : Reg (pair R.coord R.coord) R.coord Amul)
    (hi : Reg R.coord R.coord (Inv.inv : A → A)) : (R.pack hm).IsAlgebraicGroup := by
  let g : Group R.space.points := R.equiv.symm.group
  refine ⟨g, fun x y => rfl, ?_⟩
  exact R.reg_encode.comp (hi.comp R.reg_decode)

lemma target_reg (S : AffineSemigroup K) :
    Reg (pair (targetRep S).coord (targetRep S).coord) (targetRep S).coord Amul :=
  fun j => by
    obtain ⟨p,hp⟩ := S.regularMul j
    exact ⟨p, fun x => hp x.1 x.2⟩

abbrev PosTest (K : Type u) [Field K] := TestObject K Positive (fun _ => True)
abbrev IntTest (K : Type u) [Field K] :=
  TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup

def toZ : Positive →ₙ* Multiplicative ℤ where
  toFun n := Multiplicative.ofAdd (Int.ofNat (pval n))
  map_mul' n m := by
    change Int.ofNat (pval (n*m)) = Int.ofNat (pval n) + Int.ofNat (pval m)
    rw [pval_mul]
    exact Int.natCast_add _ _

def zpowMark {H : Type*} [Group H] (g : H) : Multiplicative ℤ →ₙ* H where
  toFun z := g ^ z.toAdd
  map_mul' x y := zpow_add g x.toAdd y.toAdd

abbrev Z (n : ℤ) : Multiplicative ℤ := Multiplicative.ofAdd n

-- Record that zero acts as the identity in the actual semigroup of each constructed group.
structure TailLift (S : PosTest K) where
  group : IntTest K
  hom : group.target.space.points →ₙ* S.target.space.points
  regular : group.target.space.IsRegular S.target.space hom
  one_left : ∀ x, group.mark (Z 0) * x = x
  one_right : ∀ x, x * group.mark (Z 0) = x
  cutoff : ℕ
  agrees : ∀ n : Positive, cutoff ≤ pval n → hom (group.mark (toZ n)) = S.mark n

set_option maxHeartbeats 600000 in
lemma tailLift_exists (S : PosTest K) : Nonempty (TailLift S) := by
  classical
  let A := S.target.space.points
  let c : A → _ := (targetRep S.target).coord
  have hc : Function.Injective c := (targetRep S.target).injective
  have hclosed : Closed (Set.range c) := (targetRep S.target).closed
  have hm : Reg (pair c c) c Amul := target_reg S.target
  let m := S.mark
  letI : Fintype (targetRep S.target).dim := (targetRep S.target).finite
  obtain ⟨N, hN⟩ := cl_stable c (orbit m)
  let T := tail m c N
  let d : T → _ := c ∘ Subtype.val
  letI : CommSemigroup T :=
    { mul := fun x y => ⟨x.1 * y.1, mul_mem_tail m hm N x.2 y.2⟩
      mul_assoc := fun x y z => Subtype.ext (mul_assoc x.1 y.1 z.1)
      mul_comm := fun x y => Subtype.ext (mul_comm_tail m hm hc N x.2 y.2) }
  have hT : Closed (Set.range d) := by
    convert closed_image_cl hclosed (orbit m '' Set.Ici N) using 1
    ext x
    exact ⟨fun ⟨y,h⟩ => ⟨y.1,y.2,h⟩, fun ⟨y,hy,h⟩ => ⟨⟨y,hy⟩,h⟩⟩
  have hTm : Reg (pair d d) d Amul := fun j => by
    obtain ⟨p,hp⟩ := hm j
    exact ⟨p, fun x => hp (x.1.1,x.2.1)⟩
  let f : T → T := orbitShift m hm N
  have hf : Function.Surjective f := shift_surjective m hm hc hclosed (hN (N+1) (by omega))
  let a : T := ⟨orbit m N, orbit_mem_tail m N N le_rfl⟩
  have hmul (x : T) : (f^[N+1] x) = x * a :=
    Subtype.ext (iterate_orbitShift m hm N N x)
  obtain ⟨e, he⟩ := hf.iterate (N+1) a
  have hea : e * a = a := (hmul e).symm.trans he
  have hid (x : T) : x * e = x := by
    obtain ⟨y, hy⟩ := hf.iterate (N+1) x
    have hh : y * a = x := (hmul y).symm.trans hy
    rw [← hh, mul_assoc, mul_comm a e, hea]
  letI : CommMonoid T :=
    { ‹CommSemigroup T› with
      one := e
      one_mul := fun x => (mul_comm _ _).trans (hid x)
      mul_one := hid }
  obtain ⟨b, hb⟩ := hf e
  have horbitComm (x : T) : orbit m 0 * x.1 = x.1 * orbit m 0 :=
    orbit_left m hm hc 0 N x.2
  have hunit : f e * b = (1 : T) := by
    apply Subtype.ext
    have hb' : b.1 * orbit m 0 = e.1 := congrArg Subtype.val hb
    have hee : e.1 * e.1 = e.1 := congrArg Subtype.val (hid e)
    change (e.1 * orbit m 0) * b.1 = e.1
    rw [mul_assoc, horbitComm, hb', hee]
  let g : Tˣ := ⟨f e, b, hunit, (mul_comm _ _).trans hunit⟩
  let coord : Tˣ → _ := fun x => pair d d (x.val, x.inv)
  have hcT : Function.Injective d := fun _ _ h => Subtype.ext (hc h)
  let R : Realization K Tˣ :=
    { dim := Fin S.target.space.dim ⊕ Fin S.target.space.dim
      finite := inferInstance
      coord := coord
      injective := fun _ _ h => Units.ext (congrArg Prod.fst (pair_injective hcT hcT h))
      closed := by
        have hprod := closed_pair hT hT
        have h := closed_locus hprod hcT hTm (reg_const (pair d d) d (1 : T))
        suffices he : Set.range coord = Set.range (fun x : {x : T × T // Amul x = (1 : T)} => pair d d x.1) by
          rw [he]
          exact h
        ext z
        constructor
        · rintro ⟨x,rfl⟩
          exact ⟨⟨(x.val,x.inv),x.val_inv⟩,rfl⟩
        · rintro ⟨⟨⟨x,y⟩,hxy⟩,rfl⟩
          exact ⟨⟨x,y,hxy,(mul_comm _ _).trans hxy⟩,rfl⟩ }
  have hRf : Reg coord d (fun x : Tˣ => x.val) :=
    (reg_fst d d).restrict (fun x : Tˣ => (x.val,x.inv))
  have hRi : Reg coord d (fun x : Tˣ => x.inv) :=
    (reg_snd d d).restrict (fun x : Tˣ => (x.val,x.inv))
  have hRm : Reg (pair R.coord R.coord) R.coord Amul :=
    reg_pair
      (hTm.comp (reg_pair (hRf.comp (reg_fst coord coord)) (hRf.comp (reg_snd coord coord))))
      (hTm.comp (reg_pair (hRi.comp (reg_snd coord coord)) (hRi.comp (reg_fst coord coord))))
  have hRinv : Reg R.coord R.coord (Inv.inv : Tˣ → Tˣ) := reg_pair hRi hRf
  let H := R.pack hRm
  let er := R.toPacked hRm
  let G : IntTest K := ⟨H, R.algebraicGroup hRm hRinv, er.toMulHom.comp (zpowMark g)⟩
  let F : H.space.points →ₙ* A :=
    { toFun := fun x => (er.symm x).val.val
      map_mul' := fun x y => by change ((er.symm (x*y)).val : T).1 = _; rw [map_mul]; rfl }
  have hF : H.space.IsRegular S.target.space F := hRf.comp R.reg_decode
  have h₀ : G.mark (Z 0) = er 1 := congrArg er (zpow_zero g)
  have hl (x : G.target.space.points) : G.mark (Z 0) * x = x := by
    rw [h₀]
    apply er.symm.injective
    rw [map_mul, MulEquiv.symm_apply_apply, one_mul]
  have hr (x : G.target.space.points) : x * G.mark (Z 0) = x := by
    rw [h₀]
    apply er.symm.injective
    rw [map_mul, MulEquiv.symm_apply_apply, mul_one]
  refine ⟨⟨G, F, hF, hl, hr, N+1, ?_⟩⟩
  have hg (k : ℕ) : ((g ^ (k+1)).val : T).1 = e.1 * orbit m k := by
    have h₁ : g.val.val = e.1 * orbit m 0 := rfl
    induction k with
    | zero => simpa only [zero_add, pow_one] using h₁
    | succ k ih =>
      rw [pow_succ]
      change ((g ^ (k+1)).val : T).1 * g.val.val = _
      have hke : orbit m k * e.1 = e.1 * orbit m k := orbit_left m hm hc k N e.2
      have hee : e.1 * e.1 = e.1 := congrArg Subtype.val (hid e)
      rw [ih, h₁, mul_assoc, ← mul_assoc (orbit m k), hke, mul_assoc e.1 (orbit m k),
        ← mul_assoc e.1 e.1, hee, orbit_mul]
  intro n hn
  let k := pval n - 1
  have hk : pval n = k+1 := by dsimp [k]; have := pval_pos n; omega
  have hkn : pos k = n := pos_pval n
  have hNk : N ≤ k := by omega
  change ((er.symm (er (g ^ (Int.ofNat (pval n))))).val : T).1 = _
  rw [MulEquiv.symm_apply_apply]
  change ((g ^ ((pval n : ℕ) : ℤ)).val : T).1 = _
  rw [zpow_natCast, hk, hg, ← hkn]
  exact congrArg Subtype.val (show e * (⟨orbit m k, orbit_mem_tail m N k hNk⟩ : T) =
    (⟨orbit m k, orbit_mem_tail m N k hNk⟩ : T) from one_mul _)

def delta {I : Type} [DecidableEq I] (i j : I) : K := if i = j then 1 else 0

lemma delta_inj {I : Type} [DecidableEq I] : Function.Injective (delta (K := K) (I := I)) := by
  intro i j h
  by_contra hn
  have he := congrFun h i
  simp [delta, Ne.symm hn] at he

lemma poly_discrete {I : Type} [Fintype I] [DecidableEq I] (f : I → K) : Poly delta f := by
  refine ⟨∑ j, X j * C (f j), fun i => ?_⟩
  simp [delta, Finset.sum_ite_eq]

lemma poly_slices {I : Type} [Fintype I] [DecidableEq I] {d : B → κ → K}
    {X₀ : Type*} (i : X₀ → I) (b : X₀ → B) (f : X₀ → K)
    (h : ∀ j, ∃ p : MvPolynomial κ K, ∀ x, i x = j → eval (d (b x)) p = f x) :
    Poly (fun x => pair delta d (i x,b x)) f := by
  classical
  choose p hp using h
  refine ⟨∑ j, X (.inl j) * rename Sum.inr (p j), fun x => ?_⟩
  simp [pair, delta, eval_rename, Function.comp_def, Finset.sum_ite_eq, hp _ _ rfl]

lemma closed_finite_union {I : Type*} (F : Finset I) (s : I → Set (ι → K))
    (h : ∀ i, Closed (s i)) : Closed (⋃ i ∈ F, s i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using (closed_empty (K := K) (ι := ι))
  | insert i F hi ih =>
    rw [Finset.set_biUnion_insert]
    exact closed_union (h i) ih

structure Cut (N : ℕ) where
  idx : Fin (N+1)
deriving DecidableEq, Fintype

lemma Cut.extVal {N : ℕ} {a b : Cut N} (h : a.idx.val = b.idx.val) : a = b := by
  cases a; cases b
  simp only [Fin.val_inj] at h
  cases h
  rfl

def clamp (N n : ℕ) : Cut N := ⟨⟨min N n, by omega⟩⟩

instance (N : ℕ) : Semigroup (Cut N) where
  mul a b := clamp N (a.idx.val + b.idx.val + 1)
  mul_assoc a b c := by
    apply Cut.extVal
    change min N (min N (a.idx.val + b.idx.val + 1) + c.idx.val + 1) =
      min N (a.idx.val + min N (b.idx.val + c.idx.val + 1) + 1)
    omega

def cutMark (N : ℕ) : Positive →ₙ* Cut N where
  toFun n := clamp N (pval n - 1)
  map_mul' n m := by
    apply Cut.extVal
    change min N (pval (n*m) - 1) = min N (min N (pval n-1) + min N (pval m-1) + 1)
    rw [pval_mul]
    have := pval_pos n
    have := pval_pos m
    omega

def cutRep (K : Type u) [Field K] (N : ℕ) : Realization K (Cut N) where
  dim := Cut N
  finite := inferInstance
  coord := delta
  injective := delta_inj
  closed := closed_finite (Set.finite_range _)

lemma reg_cut_mul (N : ℕ) :
    Reg (pair (cutRep K N).coord (cutRep K N).coord) (cutRep K N).coord Amul := by
  intro j
  apply poly_slices Prod.fst Prod.snd
  intro i
  obtain ⟨p,hp⟩ := poly_discrete (K := K) (fun b : Cut N => delta (i*b) j)
  exact ⟨p, fun x hx => by change x.1 = i at hx; subst i; exact hp x.2⟩

def cutEquiv (K : Type u) [Field K] (N : ℕ) :=
  (cutRep K N).toPacked (reg_cut_mul N)

def cutTest (K : Type u) [Field K] (N : ℕ) : PosTest K :=
  ⟨(cutRep K N).pack (reg_cut_mul N), trivial, (cutEquiv K N).toMulHom.comp (cutMark N)⟩

def restrictTest (G : IntTest K) : PosTest K :=
  ⟨G.target, trivial, G.mark.comp toZ⟩

lemma mark_add {A : Type*} [Semigroup A] (f : Multiplicative ℤ →ₙ* A) (a b : ℤ) :
    f (Z (a+b)) = f (Z a) * f (Z b) := map_mul f (Z a) (Z b)

lemma mark_late_eq {A : Type*} [Semigroup A] (f g : Multiplicative ℤ →ₙ* A) (N : ℕ)
    (h : ∀ n : Positive, N ≤ pval n → f (toZ n) = g (toZ n)) : f = g := by
  have hl (k : ℤ) (hk : (N : ℤ) < k) : f (Z k) = g (Z k) := by
    have hp : 0 < k.toNat := by omega
    let n : Positive := Multiplicative.ofAdd (Nat.toPNat k.toNat hp)
    have hn : pval n = k.toNat := rfl
    have ht : toZ n = Z k := Int.toNat_of_nonneg (by omega)
    rw [← ht]
    exact h n (by rw [hn]; omega)
  let k : ℤ := N+1
  have hk : f (Z k) = g (Z k) := hl k (by dsimp [k]; omega)
  have hf₀ : f (Z (-k)) * f (Z k) = f (Z 0) := by
    rw [← mark_add, neg_add_cancel]
  have hg₀ : g (Z k) * g (Z (-k)) = g (Z 0) := by
    rw [← mark_add, add_neg_cancel]
  have he₁ : f (Z 0) * g (Z 0) = f (Z 0) := by
    calc
      _ = f (Z (-k)) * (g (Z k) * g (Z 0)) := by rw [← hf₀, mul_assoc, hk]
      _ = f (Z (-k)) * f (Z k) := by rw [← mark_add, add_zero, ← hk]
      _ = _ := hf₀
  have he₂ : f (Z 0) * g (Z 0) = g (Z 0) := by
    calc
      _ = (f (Z 0) * f (Z k)) * g (Z (-k)) := by rw [← hg₀, ← mul_assoc, hk]
      _ = g (Z k) * g (Z (-k)) := by rw [← mark_add, zero_add, hk]
      _ = _ := hg₀
  have he := he₁.symm.trans he₂
  apply MulHom.ext
  intro t
  change f (Z t.toAdd) = g (Z t.toAdd)
  let q : ℤ := N + max 0 (-t.toAdd) + 1
  have hq : f (Z q) = g (Z q) := hl q (by dsimp [q]; omega)
  have hqt : f (Z (q+t.toAdd)) = g (Z (q+t.toAdd)) := hl _ (by dsimp [q]; omega)
  calc
    f (Z t.toAdd) = g (Z 0) * f (Z t.toAdd) := by rw [← he, ← mark_add, zero_add]
    _ = g (Z (-q)) * (f (Z q) * f (Z t.toAdd)) := by
      rw [hq, ← mul_assoc, ← mark_add, neg_add_cancel]
    _ = g (Z t.toAdd) := by rw [← mark_add, hqt, ← mark_add, ← add_assoc, neg_add_cancel, zero_add]

lemma lift_left {S : PosTest K} (L : TailLift S) (n : Positive)
    (x : L.group.target.space.points) :
    S.mark n * L.hom x = L.hom (L.group.mark (toZ n) * x) := by
  let k := pos L.cutoff
  have hk : L.cutoff ≤ pval k := by change L.cutoff ≤ L.cutoff + 1; omega
  have hnk : L.cutoff ≤ pval (n*k) := by rw [pval_mul]; omega
  have h : S.mark n * L.hom (L.group.mark (toZ k)) =
      L.hom (L.group.mark (toZ n) * L.group.mark (toZ k)) := by
    rw [L.agrees k hk, ← map_mul, ← map_mul, ← map_mul]
    exact (L.agrees (n*k) hnk).symm
  let y := L.group.mark (Z (-(toZ k).toAdd)) * x
  have hy : L.group.mark (toZ k) * y = x := by
    dsimp [y]
    have he := (mark_add L.group.mark (toZ k).toAdd (-(toZ k).toAdd)).symm
    rw [add_neg_cancel] at he
    have hh : L.group.mark (toZ k) * L.group.mark ((toZ k)⁻¹) = L.group.mark (Z 0) := he
    change L.group.mark (toZ k) * (L.group.mark ((toZ k)⁻¹) * x) = x
    calc
      _ = (L.group.mark (toZ k) * L.group.mark ((toZ k)⁻¹)) * x := (mul_assoc _ _ _).symm
      _ = L.group.mark (Z 0) * x := congrArg (· * x) hh
      _ = x := L.one_left x
  calc
    _ = S.mark n * L.hom (L.group.mark (toZ k) * y) := by rw [hy]
    _ = _ := by rw [map_mul, ← mul_assoc, h, ← map_mul, mul_assoc, hy]

lemma lift_right {S : PosTest K} (L : TailLift S) (n : Positive)
    (x : L.group.target.space.points) :
    L.hom x * S.mark n = L.hom (x * L.group.mark (toZ n)) := by
  let k := pos L.cutoff
  have hk : L.cutoff ≤ pval k := by change L.cutoff ≤ L.cutoff + 1; omega
  have hnk : L.cutoff ≤ pval (k*n) := by rw [pval_mul]; omega
  have h : L.hom (L.group.mark (toZ k)) * S.mark n =
      L.hom (L.group.mark (toZ k) * L.group.mark (toZ n)) := by
    rw [L.agrees k hk, ← map_mul, ← map_mul, ← map_mul]
    exact (L.agrees (k*n) hnk).symm
  let y := x * L.group.mark (Z (-(toZ k).toAdd))
  have hy : y * L.group.mark (toZ k) = x := by
    dsimp [y]
    change (x * L.group.mark (Z (-(toZ k).toAdd))) * L.group.mark (Z (toZ k).toAdd) = x
    rw [mul_assoc, ← mark_add, neg_add_cancel, L.one_right]
  calc
    _ = L.hom (y * L.group.mark (toZ k)) * S.mark n := by rw [hy]
    _ = _ := by rw [map_mul, mul_assoc, h, ← map_mul, ← mul_assoc, hy]

lemma cut_top_mul {N : ℕ} (a : Cut N) :
    clamp N N * a = clamp N N := by
  apply Cut.extVal
  change min N (min N N + a.idx.val + 1) = min N N
  omega

lemma cut_idempotent {N : ℕ} {a : Cut N} (h : a * a = a) : a = clamp N N := by
  apply Cut.extVal
  have ha := a.idx.isLt
  have he := congrArg (fun x : Cut N => x.idx.val) h
  change min N (a.idx.val + a.idx.val + 1) = a.idx.val at he
  change a.idx.val = min N N
  omega

def cutDown {N M : ℕ} (h : N ≤ M) : Cut M →ₙ* Cut N where
  toFun x := clamp N x.idx.val
  map_mul' x y := by
    apply Cut.extVal
    change min N (min M (x.idx.val + y.idx.val + 1)) =
      min N (min N x.idx.val + min N y.idx.val + 1)
    omega

-- At finite indices the group coordinate is prescribed by the marking.
abbrev Glue (N : ℕ) (G : IntTest K) :=
  {x : Cut N × G.target.space.points //
    x.1.idx.val < N → x.2 = G.mark (toZ (pos x.1.idx.val))}

instance (N : ℕ) (G : IntTest K) : Semigroup (Glue N G) where
  mul x y := ⟨x.1 * y.1, by
    intro h
    change min N (x.1.1.idx.val + y.1.1.idx.val + 1) < N at h
    have hx : x.1.1.idx.val < N := by omega
    have hy : y.1.1.idx.val < N := by omega
    change x.1.2 * y.1.2 = G.mark (toZ (pos (min N (x.1.1.idx.val + y.1.1.idx.val + 1))))
    rw [x.2 hx, y.2 hy, ← map_mul, ← map_mul, pos_add,
      min_eq_right (by omega)]⟩
  mul_assoc x y z := Subtype.ext (mul_assoc x.1 y.1 z.1)

def glueMark (N : ℕ) (G : IntTest K) : Positive →ₙ* Glue N G where
  toFun n := ⟨(cutMark N n, G.mark (toZ n)), by
    intro h
    change min N (pval n-1) < N at h
    change G.mark (toZ n) = G.mark (toZ (pos (min N (pval n-1))))
    rw [min_eq_right (by omega), pos_pval]⟩
  map_mul' n m := Subtype.ext (Prod.ext (map_mul (cutMark N) n m)
    (map_mul (G.mark.comp toZ) n m))

def gluePair (N : ℕ) (G : IntTest K) :
    Cut N × G.target.space.points → Cut N ⊕ Fin G.target.space.dim → K :=
  pair delta Subtype.val

def glueRep (N : ℕ) (G : IntTest K) : Realization K (Glue N G) where
  dim := Cut N ⊕ Fin G.target.space.dim
  finite := inferInstance
  coord := gluePair N G ∘ Subtype.val
  injective := fun _ _ h => Subtype.ext (pair_injective delta_inj Subtype.val_injective h)
  closed := by
    classical
    let d := gluePair N G
    let W (a : Cut N) : Set (Cut N ⊕ Fin G.target.space.dim → K) :=
      {z | (z ∘ Sum.inl) = delta a ∧
        (z ∘ Sum.inr) ∈ (if a.idx.val < N then { (G.mark (toZ (pos a.idx.val))).val }
          else G.target.space.points)}
    have hc (a : Cut N) : Closed (W a) := by
      apply closed_inter
      · exact closed_preimage (closed_singleton (delta a))
          (fun j => poly_coord (id : (_ → K) → _) (Sum.inl j))
      · apply closed_preimage
        · change Closed (if a.idx.val < N then { (G.mark (toZ (pos a.idx.val))).val }
              else G.target.space.points)
          split_ifs
          · exact closed_singleton _
          · exact G.target.space.closed
        · exact fun j => poly_coord (id : (_ → K) → _) (Sum.inr j)
    have hU := closed_finite_union (Finset.univ : Finset (Cut N)) W hc
    suffices he : Set.range (d ∘ (Subtype.val : Glue N G → _)) = ⋃ a ∈ Finset.univ, W a by
      exact he ▸ hU
    ext z
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_const]
    constructor
    · rintro ⟨⟨⟨a,x⟩,hx⟩,rfl⟩
      refine ⟨a, rfl, ?_⟩
      dsimp [d, gluePair, pair]
      split_ifs with h
      · exact congrArg Subtype.val (hx h)
      · exact x.2
    · rintro ⟨a,ha,hx⟩
      have hh : (z ∘ Sum.inr) ∈ G.target.space.points := by
        split_ifs at hx with h
        · rw [show (z ∘ Sum.inr) = (G.mark (toZ (pos a.idx.val))).val from hx]
          exact (G.mark _).2
        · exact hx
      let x : G.target.space.points := ⟨z ∘ Sum.inr,hh⟩
      have hg : a.idx.val < N → x = G.mark (toZ (pos a.idx.val)) := by
        intro h
        apply Subtype.ext
        exact Set.mem_singleton_iff.mp (by simpa only [if_pos h] using hx)
      refine ⟨⟨(a,x),hg⟩,funext (fun j => ?_)⟩
      cases j with
      | inl i => exact (congrFun ha i).symm
      | inr i => rfl

lemma reg_glue_mul (N : ℕ) (G : IntTest K) :
    Reg (pair (glueRep N G).coord (glueRep N G).coord) (glueRep N G).coord Amul := by
  let c := (glueRep N G).coord
  let d := (cutRep K N).coord
  let e := (targetRep G.target).coord
  have fst : Reg c d (fun x : Glue N G => x.1.1) :=
    (reg_fst d e).restrict Subtype.val
  have snd : Reg c e (fun x : Glue N G => x.1.2) :=
    (reg_snd d e).restrict Subtype.val
  have h₁ := (reg_cut_mul (K := K) N).comp
    (reg_pair (fst.comp (reg_fst c c)) (fst.comp (reg_snd c c)))
  have h₂ := (target_reg G.target).comp
    (reg_pair (snd.comp (reg_fst c c)) (snd.comp (reg_snd c c)))
  exact reg_pair h₁ h₂

def glueEquiv (N : ℕ) (G : IntTest K) := (glueRep N G).toPacked (reg_glue_mul N G)

def glueTest (N : ℕ) (G : IntTest K) : PosTest K :=
  ⟨(glueRep N G).pack (reg_glue_mul N G), trivial,
    (glueEquiv N G).toMulHom.comp (glueMark N G)⟩

def glueFst (N : ℕ) (G : IntTest K) :
    (glueTest N G).target.space.points →ₙ* (cutTest K N).target.space.points :=
  (cutEquiv K N).toMulHom.comp
    ((⟨fun x : Glue N G => x.1.1, fun _ _ => rfl⟩ : Glue N G →ₙ* Cut N).comp
      (glueEquiv N G).symm.toMulHom)

def glueSnd (N : ℕ) (G : IntTest K) :
    (glueTest N G).target.space.points →ₙ* G.target.space.points :=
  (⟨fun x : Glue N G => x.1.2, fun _ _ => rfl⟩ : Glue N G →ₙ* _).comp
    (glueEquiv N G).symm.toMulHom

lemma reg_glueFst (N : ℕ) (G : IntTest K) :
    (glueTest N G).target.space.IsRegular (cutTest K N).target.space (glueFst N G) :=
  (cutRep K N).reg_encode.comp (((reg_fst (cutRep K N).coord (targetRep G.target).coord).restrict
    (Subtype.val : Glue N G → _)).comp (glueRep N G).reg_decode)

lemma reg_glueSnd (N : ℕ) (G : IntTest K) :
    (glueTest N G).target.space.IsRegular G.target.space (glueSnd N G) :=
  ((reg_snd (cutRep K N).coord (targetRep G.target).coord).restrict
    (Subtype.val : Glue N G → _)).comp (glueRep N G).reg_decode

def glueTail (N : ℕ) (G : IntTest K) (x : G.target.space.points) :
    (glueTest N G).target.space.points :=
  glueEquiv N G ⟨(clamp N N,x),fun h => False.elim (by change min N N < N at h; omega)⟩

lemma glue_hom_tail {H G : IntTest K} {N : ℕ}
    (oneLeft : ∀ x, H.mark (Z 0) * x = x)
    (f : H.target.space.points →ₙ* (glueTest N G).target.space.points)
    (x : H.target.space.points) : glueTail N G (glueSnd N G (f x)) = f x := by
  let h := (glueEquiv N G).symm.toMulHom.comp f
  let q : Glue N G →ₙ* Cut N := ⟨fun y => y.1.1, fun _ _ => rfl⟩
  let c := q.comp h
  have he : c (H.mark (Z 0)) * c (H.mark (Z 0)) = c (H.mark (Z 0)) := by
    rw [← map_mul, ← mark_add, zero_add]
  have hx : c x = clamp N N := by
    calc
      c x = c (H.mark (Z 0)) * c x := by rw [← map_mul, oneLeft]
      _ = _ := by rw [cut_idempotent he, cut_top_mul]
  change glueEquiv N G _ = f x
  symm
  apply (MulEquiv.symm_apply_eq _).mp
  exact Subtype.ext (Prod.ext hx rfl)

def glueFold {S : PosTest K} (L : TailLift S) (N : ℕ) (hN : L.cutoff ≤ N) :
    (glueTest N L.group).target.space.points →ₙ* S.target.space.points := by
  classical
  let g (x : Glue N L.group) :=
    if x.1.1.idx.val < N then S.mark (pos x.1.1.idx.val) else L.hom x.1.2
  have hg (x y : Glue N L.group) : g (x*y) = g x * g y := by
    have hxy : (x*y).1.1.idx.val = min N (x.1.1.idx.val + y.1.1.idx.val + 1) := rfl
    by_cases h : (x*y).1.1.idx.val < N
    · have h' : x.1.1.idx.val + y.1.1.idx.val + 1 < N := by omega
      have hx : x.1.1.idx.val < N := by omega
      have hy : y.1.1.idx.val < N := by omega
      simp only [g, if_pos h, if_pos hx, if_pos hy, hxy, min_eq_right (le_of_lt h'), ← map_mul, pos_add]
    · simp only [g, if_neg h]
      by_cases hx : x.1.1.idx.val < N <;> by_cases hy : y.1.1.idx.val < N
      · simp only [if_pos hx, if_pos hy]
        change L.hom (x.1.2 * y.1.2) = _
        rw [x.2 hx, y.2 hy, ← map_mul L.group.mark, ← map_mul toZ, ← map_mul S.mark]
        apply L.agrees
        rw [pval_mul]
        change L.cutoff ≤ (x.1.1.idx.val + 1) + (y.1.1.idx.val + 1)
        omega
      · simp only [if_pos hx, if_neg hy]
        rw [lift_left]
        exact congrArg L.hom (congrArg (· * y.1.2) (x.2 hx))
      · simp only [if_neg hx, if_pos hy]
        rw [lift_right]
        exact congrArg L.hom (congrArg (x.1.2 * ·) (y.2 hy))
      · simp only [if_neg hx, if_neg hy]
        exact map_mul L.hom _ _
  exact (⟨g,hg⟩ : Glue N L.group →ₙ* _).comp (glueEquiv N L.group).symm.toMulHom

lemma glueFold_apply {S : PosTest K} (L : TailLift S) (N : ℕ) (hN : L.cutoff ≤ N)
    (x : Glue N L.group) :
    glueFold L N hN (glueEquiv N L.group x) =
      if x.1.1.idx.val < N then S.mark (pos x.1.1.idx.val) else L.hom x.1.2 := by
  let a := (glueEquiv N L.group).symm (glueEquiv N L.group x)
  exact congrArg (fun w : Glue N L.group =>
    if w.1.1.idx.val < N then S.mark (pos w.1.1.idx.val) else L.hom w.1.2)
      (show a = x from MulEquiv.symm_apply_apply _ _)

lemma glueFold_mark {S : PosTest K} (L : TailLift S) (N : ℕ) (hN : L.cutoff ≤ N)
    (n : Positive) : glueFold L N hN ((glueTest N L.group).mark n) = S.mark n := by
  change glueFold L N hN (glueEquiv N L.group (glueMark N L.group n)) = _
  rw [glueFold_apply]
  change (if min N (pval n-1) < N then S.mark (pos (min N (pval n-1)))
    else L.hom (L.group.mark (toZ n))) = _
  split_ifs with h
  · rw [min_eq_right (by omega), pos_pval]
  · exact L.agrees n (by have := pval_pos n; omega)

lemma glueFold_tail {S : PosTest K} (L : TailLift S) (N : ℕ) (hN : L.cutoff ≤ N)
    (x : L.group.target.space.points) :
    glueFold L N hN (glueTail N L.group x) = L.hom x := by
  unfold glueTail
  rw [glueFold_apply]
  change (if min N N < N then _ else _) = _
  simp

set_option maxHeartbeats 500000 in
lemma reg_glueFold {S : PosTest K} (L : TailLift S) (N : ℕ) (hN : L.cutoff ≤ N) :
    (glueTest N L.group).target.space.IsRegular S.target.space (glueFold L N hN) := by
  let c := (glueRep N L.group).coord
  let d := (targetRep S.target).coord
  let f (x : Glue N L.group) :=
    if x.1.1.idx.val < N then S.mark (pos x.1.1.idx.val) else L.hom x.1.2
  have hf : Reg c d f := by
    intro j
    apply poly_slices (fun x : Glue N L.group => x.1.1) (fun x => x.1.2)
    intro a
    by_cases ha : a.idx.val < N
    · refine ⟨C ((S.mark (pos a.idx.val)).val j), fun x hx => ?_⟩
      change eval _ (C _) = (f x).val j
      have hh : f x = S.mark (pos a.idx.val) := by
        dsimp only [f]
        rw [hx, if_pos ha]
      exact (eval_C _).trans (congrArg (fun y : S.target.space.points => y.val j) hh.symm)
    · obtain ⟨p,hp⟩ := L.regular j
      refine ⟨p, fun x hx => ?_⟩
      change eval _ p = (f x).val j
      have hh : f x = L.hom x.1.2 := by
        dsimp only [f]
        rw [hx, if_neg ha]
      exact (hp x.1.2).trans (congrArg (fun y : S.target.space.points => y.val j) hh.symm)
  have he (y : (glueTest N L.group).target.space.points) :
      glueFold L N hN y = f ((glueEquiv N L.group).symm y) := rfl
  intro j
  obtain ⟨p,hp⟩ := (hf.comp (glueRep N L.group).reg_decode) j
  exact ⟨p, fun x => (hp x).trans (congrArg (fun y : S.target.space.points => y.val j) (he x).symm)⟩

lemma eval_compat {D : Type*} [Semigroup D] {eligible : AffineSemigroup K → Prop}
    (x : completion (D := D) eligible) (t : Transition (D := D) eligible) :
    t.hom (x.val t.source) = x.val t.destination :=
  MulHom.mem_eqLocus.mp (Subsemigroup.mem_iInf.mp x.2 t)

structure Arrow (P Q : PosTest K) where
  hom : P.target.space.points →ₙ* Q.target.space.points
  regular : P.target.space.IsRegular Q.target.space hom
  marks : ∀ n, hom (P.mark n) = Q.mark n

lemma Arrow.eval {P Q : PosTest K} (f : Arrow P Q) (x : positiveCompletion K) :
    f.hom (x.val P) = x.val Q :=
  eval_compat x ⟨P,Q,f.hom,f.regular,f.marks⟩

def Arrow.comp {P Q R : PosTest K} (g : Arrow Q R) (f : Arrow P Q) : Arrow P R :=
  ⟨g.hom.comp f.hom, Reg.comp (f := g.hom) (g := f.hom) g.regular f.regular, fun n => (congrArg g.hom (f.marks n)).trans (g.marks n)⟩

def fstArrow (N : ℕ) (G : IntTest K) : Arrow (glueTest N G) (cutTest K N) :=
  ⟨glueFst N G, reg_glueFst N G, fun n => by
    change cutEquiv K N (((glueEquiv N G).symm (glueEquiv N G (glueMark N G n))).1.1) = _
    rw [MulEquiv.symm_apply_apply]
    rfl⟩

def sndArrow (N : ℕ) (G : IntTest K) : Arrow (glueTest N G) (restrictTest G) :=
  ⟨glueSnd N G, reg_glueSnd N G, fun n => by
    change ((glueEquiv N G).symm (glueEquiv N G (glueMark N G n))).1.2 = _
    rw [MulEquiv.symm_apply_apply]
    rfl⟩

def foldArrow {P : PosTest K} (L : TailLift P) (N : ℕ) (hN : L.cutoff ≤ N) :
    Arrow (glueTest N L.group) P :=
  ⟨glueFold L N hN, reg_glueFold L N hN, glueFold_mark L N hN⟩

def downArrow (N M : ℕ) (h : N ≤ M) : Arrow (cutTest K M) (cutTest K N) where
  hom := (cutEquiv K N).toMulHom.comp ((cutDown h).comp (cutEquiv K M).symm.toMulHom)
  regular := by
    have hc : Reg (cutRep K M).coord (cutRep K N).coord (cutDown h) :=
      fun j => poly_discrete (fun x => delta (cutDown h x) j)
    have hd := Reg.comp (f := cutDown h) (g := (cutRep K M).equiv.symm) hc (cutRep K M).reg_decode
    exact (cutRep K N).reg_encode.comp hd
  marks n := by
    change cutEquiv K N (cutDown h ((cutEquiv K M).symm (cutEquiv K M (cutMark M n)))) =
      cutEquiv K N (cutMark N n)
    rw [MulEquiv.symm_apply_apply]
    apply congrArg (cutEquiv K N)
    apply Cut.extVal
    change min N (min M (pval n-1)) = min N (pval n-1)
    omega

structure Joint {P Q R : PosTest K} (f : Arrow P R) (g : Arrow Q R) where
  test : PosTest K
  left : Arrow test P
  right : Arrow test Q
  eqn : ∀ x, f.hom (left.hom x) = g.hom (right.hom x)

def joint {P Q R : PosTest K} (f : Arrow P R) (g : Arrow Q R) : Joint f g := by
  let c := (targetRep P.target).coord
  let d := (targetRep Q.target).coord
  let e := (targetRep R.target).coord
  let F : P.target.space.points × Q.target.space.points →ₙ* R.target.space.points :=
    ⟨fun x => f.hom x.1, fun x y => map_mul f.hom x.1 y.1⟩
  let G : P.target.space.points × Q.target.space.points →ₙ* R.target.space.points :=
    ⟨fun x => g.hom x.2, fun x y => map_mul g.hom x.2 y.2⟩
  let D := F.eqLocus G
  let hF : Reg (pair c d) e F := (show Reg c e f.hom from f.regular).comp (reg_fst c d)
  let hG : Reg (pair c d) e G := (show Reg d e g.hom from g.regular).comp (reg_snd c d)
  let U : Realization K D :=
    { dim := Fin P.target.space.dim ⊕ Fin Q.target.space.dim
      finite := inferInstance
      coord := pair c d ∘ Subtype.val
      injective := fun _ _ h => Subtype.ext (pair_injective Subtype.val_injective Subtype.val_injective h)
      closed := closed_locus (closed_pair (targetRep P.target).closed (targetRep Q.target).closed)
        (targetRep R.target).injective hF hG }
  let p : D →ₙ* P.target.space.points := ⟨fun x => x.1.1, fun _ _ => rfl⟩
  let q : D →ₙ* Q.target.space.points := ⟨fun x => x.1.2, fun _ _ => rfl⟩
  let hp : Reg U.coord c p := (reg_fst c d).restrict Subtype.val
  let hq : Reg U.coord d q := (reg_snd c d).restrict Subtype.val
  let hm : Reg (pair U.coord U.coord) U.coord Amul :=
    reg_pair
      ((target_reg P.target).comp (reg_pair (hp.comp (reg_fst _ _)) (hp.comp (reg_snd _ _))))
      ((target_reg Q.target).comp (reg_pair (hq.comp (reg_fst _ _)) (hq.comp (reg_snd _ _))))
  let E := U.toPacked hm
  let m : Positive →ₙ* D :=
    ⟨fun n => ⟨(P.mark n,Q.mark n), (f.marks n).trans (g.marks n).symm⟩,
      fun x y => Subtype.ext (Prod.ext (map_mul P.mark x y) (map_mul Q.mark x y))⟩
  refine ⟨⟨U.pack hm, trivial, E.toMulHom.comp m⟩,
    ⟨p.comp E.symm.toMulHom, hp.comp U.reg_decode, ?_⟩,
    ⟨q.comp E.symm.toMulHom, hq.comp U.reg_decode, ?_⟩, fun x => (E.symm x).2⟩
  · intro n
    change p (E.symm (E (m n))) = _
    rw [MulEquiv.symm_apply_apply]
    rfl
  · intro n
    change q (E.symm (E (m n))) = _
    rw [MulEquiv.symm_apply_apply]
    rfl

def pickLift (P : PosTest K) : TailLift P := Classical.choice (tailLift_exists P)

def positiveToGroup (x : positiveCompletion K) : integerCompletion K :=
  ⟨fun i => x.val (restrictTest i), Subsemigroup.mem_iInf.mpr fun t =>
    MulHom.mem_eqLocus.mpr (eval_compat x ⟨restrictTest t.source, restrictTest t.destination,
      t.hom, t.regular, fun n => t.commutes (toZ n)⟩)⟩

def tailValue (g : integerCompletion K) (P : PosTest K) : P.target.space.points :=
  (pickLift P).hom (g.val (pickLift P).group)

-- A marked equalizer gives a single group lift on which both comparisons agree.
lemma glue_compare {N M : ℕ} {G H : IntTest K} {R : PosTest K}
    (f : Arrow (glueTest N G) R) (h : Arrow (glueTest M H) R) (g : integerCompletion K) :
    f.hom (glueTail N G (g.val G)) = h.hom (glueTail M H (g.val H)) := by
  let J := joint f h
  let L := pickLift J.test
  let fl := J.left.hom.comp L.hom
  let fr := J.right.hom.comp L.hom
  let gl := (glueSnd N G).comp fl
  let gr := (glueSnd M H).comp fr
  have hl : gl.comp L.group.mark = G.mark := mark_late_eq _ _ L.cutoff (fun n hn => by
    change glueSnd N G (J.left.hom (L.hom (L.group.mark (toZ n)))) = _
    rw [L.agrees n hn, J.left.marks]
    exact (sndArrow N G).marks n)
  have hr : gr.comp L.group.mark = H.mark := mark_late_eq _ _ L.cutoff (fun n hn => by
    change glueSnd M H (J.right.hom (L.hom (L.group.mark (toZ n)))) = _
    rw [L.agrees n hn, J.right.marks]
    exact (sndArrow M H).marks n)
  have el := eval_compat g
    ⟨L.group, G, gl, Reg.comp (f := glueSnd N G) (g := fl) (reg_glueSnd N G)
      (Reg.comp (f := J.left.hom) (g := L.hom) J.left.regular L.regular),
      fun z => DFunLike.congr_fun hl z⟩
  have er := eval_compat g
    ⟨L.group, H, gr, Reg.comp (f := glueSnd M H) (g := fr) (reg_glueSnd M H)
      (Reg.comp (f := J.right.hom) (g := L.hom) J.right.regular L.regular),
      fun z => DFunLike.congr_fun hr z⟩
  change gl (g.val L.group) = g.val G at el
  change gr (g.val L.group) = g.val H at er
  rw [← el, ← er]
  change f.hom (glueTail N G (glueSnd N G (fl _))) =
    h.hom (glueTail M H (glueSnd M H (fr _)))
  rw [glue_hom_tail L.one_left fl, glue_hom_tail L.one_left fr]
  exact J.eqn _

def groupIntoPositive (g : integerCompletion K) : positiveCompletion K :=
  ⟨tailValue g, Subsemigroup.mem_iInf.mpr fun t => MulHom.mem_eqLocus.mpr (by
    let P := t.source
    let Q := t.destination
    let L := pickLift P
    let M := pickLift Q
    let f : Arrow P Q := ⟨t.hom,t.regular,t.commutes⟩
    have h := glue_compare (f.comp (foldArrow L L.cutoff le_rfl))
      (foldArrow M M.cutoff le_rfl) g
    change t.hom (glueFold L L.cutoff le_rfl (glueTail L.cutoff L.group (g.val L.group))) =
      glueFold M M.cutoff le_rfl (glueTail M.cutoff M.group (g.val M.group)) at h
    rw [glueFold_tail, glueFold_tail] at h
    exact h)⟩

lemma positiveToGroup_section (g : integerCompletion K) :
    positiveToGroup (groupIntoPositive g) = g := by
  apply Subtype.ext
  funext G
  let L := pickLift (restrictTest G)
  have h : L.hom.comp L.group.mark = G.mark :=
    mark_late_eq _ _ L.cutoff (fun n hn => L.agrees n hn)
  exact eval_compat g ⟨L.group,G,L.hom,L.regular,fun z => DFunLike.congr_fun h z⟩

def code (x : positiveCompletion K) (N : ℕ) : Cut N :=
  (cutEquiv K N).symm (x.val (cutTest K N))

lemma code_down (x : positiveCompletion K) {N M : ℕ} (h : N ≤ M) :
    clamp N (code x M).idx.val = code x N := by
  have he := (downArrow N M h).eval x
  change cutEquiv K N (clamp N (code x M).idx.val) = x.val (cutTest K N) at he
  exact (((cutEquiv K N).symm_apply_eq).mpr he.symm).symm

lemma code_from_prefix (x : positiveCompletion K) {N : ℕ} (h : (code x N).idx.val < N)
    (M : ℕ) : code x M = clamp M (code x N).idx.val := by
  let L := max N M
  have h₁ := congrArg (fun c : Cut N => c.idx.val) (code_down x (M := L) (le_max_left N M))
  change min N (code x L).idx.val = (code x N).idx.val at h₁
  have he : (code x L).idx.val = (code x N).idx.val := by omega
  rw [← he]
  exact (code_down x (M := L) (le_max_right N M)).symm

lemma glue_code (x : positiveCompletion K) (N : ℕ) (G : IntTest K) :
    ((glueEquiv N G).symm (x.val (glueTest N G))).1.1 = code x N := by
  have h := (fstArrow N G).eval x
  change cutEquiv K N _ = x.val (cutTest K N) at h
  exact (((cutEquiv K N).symm_apply_eq).mpr h.symm).symm

lemma glue_group (x : positiveCompletion K) (N : ℕ) (G : IntTest K) :
    ((glueEquiv N G).symm (x.val (glueTest N G))).1.2 = (positiveToGroup x).val G :=
  (sndArrow N G).eval x

lemma code_group (g : integerCompletion K) (N : ℕ) :
    code (groupIntoPositive g) N = clamp N N := by
  let L := pickLift (cutTest K N)
  let f := (cutEquiv K N).symm.toMulHom.comp L.hom
  have h : f (L.group.mark (Z 0)) * f (L.group.mark (Z 0)) = f (L.group.mark (Z 0)) := by
    rw [← map_mul, ← mark_add, zero_add]
  change f (g.val L.group) = _
  rw [← L.one_left (g.val L.group), map_mul, cut_idempotent h, cut_top_mul]

def intoPositive : Positive ⊕ integerCompletion K → positiveCompletion K :=
  Sum.elim (completionPoint (fun _ => True)) groupIntoPositive

lemma code_positive (n : Positive) (N : ℕ) : code (intoPositive (K := K) (Sum.inl n)) N =
    clamp N (pval n-1) := by
  change (cutEquiv K N).symm (cutEquiv K N (cutMark N n)) = _
  rw [MulEquiv.symm_apply_apply]
  rfl

lemma intoPositive_inj : Function.Injective (intoPositive (K := K)) := by
  intro a b h
  cases a with
  | inl n =>
    cases b with
    | inl m =>
      let N := pval n + pval m
      have hh := congrArg (fun x => (code x N).idx.val) h
      rw [code_positive, code_positive] at hh
      change min N (pval n-1) = min N (pval m-1) at hh
      have hn := pval_pos n
      have hm := pval_pos m
      have he : pval n = pval m := by dsimp [N] at hh; omega
      exact congrArg Sum.inl (pval_injective he)
    | inr g =>
      have hh := congrArg (fun x => (code x (pval n)).idx.val) h
      change (code (intoPositive (Sum.inl n)) (pval n)).idx.val =
        (code (groupIntoPositive g) (pval n)).idx.val at hh
      rw [code_positive, code_group] at hh
      have hn := pval_pos n
      change min (pval n) (pval n-1) = min (pval n) (pval n) at hh
      omega
  | inr g =>
    cases b with
    | inl n =>
      have hh := congrArg (fun x => (code x (pval n)).idx.val) h.symm
      change (code (intoPositive (Sum.inl n)) (pval n)).idx.val =
        (code (groupIntoPositive g) (pval n)).idx.val at hh
      rw [code_positive, code_group] at hh
      have hn := pval_pos n
      change min (pval n) (pval n-1) = min (pval n) (pval n) at hh
      omega
    | inr k =>
      change groupIntoPositive g = groupIntoPositive k at h
      exact congrArg Sum.inr (by simpa only [positiveToGroup_section] using congrArg positiveToGroup h)

set_option maxHeartbeats 600000 in
lemma intoPositive_surj : Function.Surjective (intoPositive (K := K)) := by
  intro x
  classical
  by_cases h : ∃ N, (code x N).idx.val < N
  · obtain ⟨N,hN⟩ := h
    let k := (code x N).idx.val
    refine ⟨Sum.inl (pos k), Subtype.ext (funext fun P => ?_)⟩
    let L := pickLift P
    let M := max (k+1) L.cutoff
    have hLM : L.cutoff ≤ M := le_max_right _ _
    have hk : k < M := lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_left _ _)
    let w := (glueEquiv M L.group).symm (x.val (glueTest M L.group))
    have hc : w.1.1 = clamp M k := (glue_code x M L.group).trans (code_from_prefix x hN M)
    have hw : w.1.1.idx.val = k :=
      (congrArg (fun c : Cut M => c.idx.val) hc).trans (min_eq_right hk.le)
    have hh : glueFold L M hLM (x.val (glueTest M L.group)) = x.val P :=
      (foldArrow L M hLM).eval x
    have he : glueEquiv M L.group w = x.val (glueTest M L.group) := MulEquiv.apply_symm_apply _ _
    rw [← he, glueFold_apply, hw, if_pos hk] at hh
    change P.mark (pos k) = x.val P
    exact hh
  · refine ⟨Sum.inr (positiveToGroup x), Subtype.ext (funext fun P => ?_)⟩
    let L := pickLift P
    let M := L.cutoff
    let w := (glueEquiv M L.group).symm (x.val (glueTest M L.group))
    have ht : (code x M).idx.val = M := by
      have hm := (code x M).idx.isLt
      have hn : ¬ (code x M).idx.val < M := fun hh => h ⟨M,hh⟩
      omega
    have hw : w.1.1 = clamp M M := by
      rw [glue_code]
      exact Cut.extVal (ht.trans (min_self M).symm)
    have eqw : glueTail M L.group ((positiveToGroup x).val L.group) =
        x.val (glueTest M L.group) := by
      change glueEquiv M L.group _ = _
      rw [← MulEquiv.apply_symm_apply (glueEquiv M L.group) (x.val (glueTest M L.group))]
      exact congrArg (glueEquiv M L.group) (Subtype.ext (Prod.ext hw.symm (glue_group x M L.group).symm))
    change L.hom ((positiveToGroup x).val L.group) = x.val P
    rw [← glueFold_tail L M le_rfl, eqw]
    exact (foldArrow L M le_rfl).eval x

lemma intoPositive_mul (a b : Positive ⊕ integerCompletion K) :
    intoPositive (disjointMul K a b) = intoPositive a * intoPositive b := by
  apply Subtype.ext
  funext P
  let L := pickLift P
  cases a with
  | inl n =>
    cases b with
    | inl m => exact map_mul P.mark n m
    | inr g => exact (lift_left L n (g.val L.group)).symm
  | inr g =>
    cases b with
    | inl n => exact (lift_right L n (g.val L.group)).symm
    | inr h => exact map_mul L.hom (g.val L.group) (h.val L.group)

end

end OMA.Mo83769

open OMA.Mo83769 in
theorem OMA.solution : type_of% @OMA.S_mo_83769.main := by
  intro K _ _
  exact ⟨Equiv.ofBijective intoPositive ⟨intoPositive_inj, intoPositive_surj⟩, intoPositive_mul⟩
