import OMAStatements.S_mo_286960

open Matrix OMA.S_mo_286960

namespace OMA

private theorem mo286960_binary : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by
  change ∀ a : Fin 2, a = 0 ∨ a = 1
  decide

private theorem mo286960_generate {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (hA : A.det ≠ 0) : ∃ l : List (Gate n), (l.map gateMatrix).prod = A := by
  apply Matrix.diagonal_transvection_induction
    (fun M => ∃ l : List (Gate n), (l.map gateMatrix).prod = M) A
  · intro D hdet
    -- An invertible diagonal matrix over ZMod 2 is the identity.
    have hD (i : Fin n) : D i = 1 := by
      rcases mo286960_binary (D i) with hzero | hone
      · exfalso
        apply hA
        rw [← hdet, Matrix.det_diagonal]
        exact Finset.prod_eq_zero (Finset.mem_univ i) hzero
      · exact hone
    refine ⟨[], ?_⟩
    rw [show D = fun _ => 1 from funext hD, Matrix.diagonal_one]
    rfl
  · intro t
    rcases mo286960_binary t.c with hzero | hone
    · refine ⟨[], ?_⟩
      rw [Matrix.TransvectionStruct.toMatrix, hzero, Matrix.transvection_zero]
      rfl
    · refine ⟨[⟨(t.i, t.j), t.hij⟩], ?_⟩
      simp [gateMatrix, Matrix.TransvectionStruct.toMatrix, hone]
  · rintro A B ⟨l, hl⟩ ⟨m, hm⟩
    exact ⟨l ++ m, by simp only [List.map_append, List.prod_append, hl, hm]⟩

private theorem mo286960_scalar_det {n : ℕ} {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (b : Module.Basis (Fin n) (ZMod 2) F) (r : F) (hr : r ≠ 0) :
    (scalarMatrix b r).det ≠ 0 := by
  have hInv : scalarMatrix b r * scalarMatrix b r⁻¹ = 1 := by
    unfold scalarMatrix
    rw [← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_one b]
    congr 1
    apply LinearMap.ext
    intro x
    change r * (r⁻¹ * x) = x
    rw [← mul_assoc, mul_inv_cancel₀ hr, one_mul]
  intro hz
  have hd := congrArg Matrix.det hInv
  rw [Matrix.det_mul, Matrix.det_one, hz, zero_mul] at hd
  exact zero_ne_one hd

private theorem mo286960_gate_fixes_column {n : ℕ} (g : Gate n) (j : Fin n)
    (h : g.val.2 ≠ j) :
    gateMatrix g *ᵥ Pi.single j (1 : ZMod 2) = Pi.single j 1 := by
  rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul]
  ext i
  change gateMatrix g i j = _
  simp [gateMatrix, Matrix.transvection, h, Matrix.one_apply, Pi.single_apply, eq_comm]

private theorem mo286960_circuit_fixes_column {n : ℕ} (l : List (Gate n)) (j : Fin n)
    (h : ∀ g ∈ l, g.val.2 ≠ j) :
    (l.map gateMatrix).prod *ᵥ Pi.single j (1 : ZMod 2) = Pi.single j 1 := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil, Matrix.one_mulVec]
  | cons g l ih =>
    rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
    rw [ih (fun g hg => h g (List.mem_cons_of_mem _ hg))]
    exact mo286960_gate_fixes_column g j (h g (by simp))

private theorem mo286960_scalar_fixed_column {n : ℕ} {F : Type*}
    [Field F] [Algebra (ZMod 2) F] (b : Module.Basis (Fin n) (ZMod 2) F)
    (r : F) (j : Fin n)
    (h : scalarMatrix b r *ᵥ Pi.single j (1 : ZMod 2) = Pi.single j 1) : r = 1 := by
  rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul] at h
  have hb : r * b j = b j := by
    apply b.repr.injective
    ext i
    have hi := congrFun h i
    change scalarMatrix b r i j = (Pi.single j (1 : ZMod 2) : Fin n → ZMod 2) i at hi
    simpa [scalarMatrix, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply,
      Pi.single_apply, Finsupp.single_apply, eq_comm] using hi
  exact mul_right_cancel₀ (b.ne_zero j) (by rwa [one_mul])

private theorem mo286960_lower {n : ℕ} {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (b : Module.Basis (Fin n) (ZMod 2) F) (r : F) (hr : r ≠ 1)
    (l : List (Gate n)) (hl : (l.map gateMatrix).prod = scalarMatrix b r) :
    n ≤ l.length := by
  let sources := l.map fun g => g.val.2
  -- Every coordinate must occur as a gate source.
  have hall (j : Fin n) : j ∈ sources.toFinset := by
    by_contra hj
    have hmiss (g : Gate n) (hm : g ∈ l) : g.val.2 ≠ j := by
      intro he
      apply hj
      rw [List.mem_toFinset, ← he]
      exact List.mem_map.mpr ⟨g, hm, rfl⟩
    have hfix := mo286960_circuit_fixes_column l j hmiss
    rw [hl] at hfix
    exact hr (mo286960_scalar_fixed_column b r j hfix)
  have hc : Fintype.card (Fin n) ≤ sources.toFinset.card := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card fun j _ => hall j
  simpa [sources] using hc.trans (List.toFinset_card_le sources)

private theorem mo286960_upper {n : ℕ} (l : List (Gate n))
    (hmin : ∀ m : List (Gate n), (m.map gateMatrix).prod = (l.map gateMatrix).prod →
      l.length ≤ m.length) : l.length < 2 ^ (n * n) := by
  let suffix (i : Fin (l.length + 1)) := ((l.drop i).map gateMatrix).prod
  have hsplit (i : Fin (l.length + 1)) :
      ((l.take i).map gateMatrix).prod * suffix i = (l.map gateMatrix).prod := by
    dsimp [suffix]
    rw [← List.prod_append, ← List.map_append, List.take_append_drop]
  -- Equal suffix products would let us delete the intervening gates.
  have hshort (i j : Fin (l.length + 1)) (hij : i < j) (he : suffix i = suffix j) : False := by
    have hp : ((l.take i ++ l.drop j).map gateMatrix).prod = (l.map gateMatrix).prod := by
      rw [List.map_append, List.prod_append]
      change ((l.take i).map gateMatrix).prod * suffix j = _
      rw [← he, hsplit]
    have hle := hmin (l.take i ++ l.drop j) hp
    rw [List.length_append, List.length_take, List.length_drop] at hle
    have hij' : i.val < j.val := hij
    have hj : j.val < l.length + 1 := j.isLt
    omega
  have hinj : Function.Injective suffix := by
    intro i j he
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (hshort i j hij he).elim
    · exact hij
    · exact (hshort j i hij he.symm).elim
  have hc := Fintype.card_le_of_injective suffix hinj
  have hcard : Fintype.card (Matrix (Fin n) (Fin n) (ZMod 2)) = 2 ^ (n * n) := by
    change Fintype.card (Fin n → Fin n → ZMod 2) = _
    simp [← pow_mul]
  rw [Fintype.card_fin, hcard] at hc
  exact Nat.lt_iff_add_one_le.mpr hc

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_286960.main := by
  classical
  intro n F _ _ b r hr
  obtain ⟨w, hw⟩ := mo286960_generate _ (mo286960_scalar_det b r hr)
  let P (k : ℕ) := ∃ l : List (Gate n),
    (l.map gateMatrix).prod = scalarMatrix b r ∧ l.length = k
  have hex : ∃ k, P k := ⟨w.length, w, hw, rfl⟩
  obtain ⟨l, hl, hlen⟩ := Nat.find_spec hex
  have hmin (m : List (Gate n)) (hm : (m.map gateMatrix).prod = scalarMatrix b r) :
      l.length ≤ m.length := by
    rw [hlen]
    exact Nat.find_min' hex (show P m.length from ⟨m, hm, rfl⟩)
  refine ⟨l, hl, mo286960_upper l (fun m hm => hmin m (hm.trans hl)), hmin, ?_⟩
  intro hne
  exact mo286960_lower b r hne l hl
