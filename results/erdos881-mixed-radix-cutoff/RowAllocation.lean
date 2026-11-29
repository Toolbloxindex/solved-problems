import MixedRadixStatement

namespace Erdos881MixedRadix

def DigitColumn.escapes (c : DigitColumn) (row : Nat) : Prop :=
  ∃ digit, c.entries[row]? = some digit ∧ digit ≠ c.distinguished

def DigitColumn.rearranges (c d : DigitColumn) : Prop :=
  c.distinguished = d.distinguished ∧ c.entries.Perm d.entries

/-- Place a prescribed interval of departures in one column. -/
theorem DigitColumn.place_block (c : DigitColumn) (start count : Nat)
    (enough : count ≤ c.capacity) (fits : start + count ≤ c.entries.length) :
    ∃ d : DigitColumn, d.rearranges c ∧ ∀ r, start ≤ r → r < start + count → d.escapes r := by
  let off := c.entries.filter (· != c.distinguished)
  let on := c.entries.filter (fun x => !(x != c.distinguished))
  let moved := off.take count
  let rest := off.drop count ++ on
  have hcount : moved.length = count := by
    simpa [moved, List.length_take] using (Nat.min_eq_left (show count ≤ off.length from enough))
  have hperm : (moved ++ rest).Perm c.entries := by
    simpa [moved, rest, off, on, ← List.append_assoc] using
      List.filter_append_perm (· != c.distinguished) c.entries
  have hstart : start ≤ rest.length := by
    have hlen := hperm.length_eq
    simp only [List.length_append, hcount] at hlen
    omega
  have hfront : (rest.take start).length = start := by
    simp [Nat.min_eq_left hstart]
  refine ⟨⟨c.distinguished, rest.take start ++ (moved ++ rest.drop start)⟩, ⟨rfl, ?_⟩, ?_⟩
  · exact (List.perm_append_comm_assoc (rest.take start) moved (rest.drop start)).trans (by
      simpa using hperm)
  · intro r hlo hhi
    have hroff : r - start < moved.length := by omega
    refine ⟨moved[r - start], ?_, ?_⟩
    · change (rest.take start ++ (moved ++ rest.drop start))[r]? = some _
      rw [List.getElem?_append_right (by omega : (rest.take start).length ≤ r), hfront]
      rw [List.getElem?_append_left hroff, List.getElem?_eq_getElem hroff]
    · have hmoved := List.getElem_mem (l := moved) hroff
      have hoff := List.mem_of_mem_take hmoved
      simpa [off] using (List.mem_filter.mp hoff).2

inductive Rearranges : List DigitColumn → List DigitColumn → Prop
  | nil : Rearranges [] []
  | cons : c.rearranges d → Rearranges cs ds → Rearranges (c :: cs) (d :: ds)

theorem Rearranges.length_eq {left right : List DigitColumn} (rel : Rearranges left right) :
    left.length = right.length := by
  induction rel with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Rearranges.get {left right : List DigitColumn} (rel : Rearranges left right)
    (i : Nat) (hl : i < left.length) (hr : i < right.length) :
    (left[i]'hl).rearranges (right[i]'hr) := by
  induction rel generalizing i with
  | nil => simp at hl
  | cons h _ ih =>
    cases i with
    | zero => exact h
    | succ j => exact ih j (by simpa using hl) (by simpa using hr)

/-- Rearrange the columns so that consecutive row labels escape, with
    one row for each unit of available capacity until all rows are used. -/
theorem allocate_from (k start : Nat) (columns : List DigitColumn)
    (startBound : start ≤ k) (lengths : ∀ c ∈ columns, c.entries.length = k) :
    ∃ arranged, Rearranges arranged columns ∧
      ∀ r, start ≤ r → r < k → r < start + (columns.map DigitColumn.capacity).sum →
        ∃ c ∈ arranged, c.escapes r := by
  induction columns generalizing start with
  | nil => exact ⟨[], .nil, by intro r hl _ hh; simp at hh; omega⟩
  | cons c cs ih =>
    let used := min c.capacity (k - start)
    have hused : used ≤ c.capacity := Nat.min_le_left ..
    have hnext : start + used ≤ k := by
      have := Nat.min_le_right c.capacity (k - start)
      omega
    have hlen := lengths c (by simp)
    obtain ⟨d, hperm, hblock⟩ := c.place_block start used hused (by omega)
    obtain ⟨ds, hrest, hall⟩ := ih (start + used) hnext
      (fun x hx => lengths x (List.mem_cons_of_mem c hx))
    refine ⟨d :: ds, .cons hperm hrest, ?_⟩
    intro r low below high
    by_cases hinside : r < start + used
    · exact ⟨d, by simp, hblock r low hinside⟩
    · simp only [List.map_cons, List.sum_cons] at high
      have heq : used = c.capacity := by
        unfold used at hinside ⊢
        omega
      obtain ⟨x, hx, hes⟩ := hall r (by omega) below (by omega)
      exact ⟨x, List.mem_cons_of_mem d hx, hes⟩

theorem allocate_rows (k : Nat) (columns : List DigitColumn)
    (lengths : ∀ c ∈ columns, c.entries.length = k)
    (capacityBound : k ≤ (columns.map DigitColumn.capacity).sum) :
    ∃ arranged, Rearranges arranged columns ∧
      ∀ r < k, ∃ c ∈ arranged, c.escapes r := by
  obtain ⟨arranged, hperm, hcover⟩ := allocate_from k 0 columns (by omega) lengths
  exact ⟨arranged, hperm, fun r hr => hcover r (by omega) hr (by omega)⟩

def DigitColumn.trim (c : DigitColumn) : DigitColumn :=
  ⟨c.distinguished, c.entries.tail⟩

private theorem DigitColumn.capacity_trim_le (c : DigitColumn) :
    c.trim.capacity ≤ c.capacity := by
  rcases c with ⟨d, _ | ⟨x, xs⟩⟩
  · simp [DigitColumn.trim, DigitColumn.capacity]
  · by_cases h : x = d <;> simp [DigitColumn.trim, DigitColumn.capacity, h]

private theorem DigitColumn.capacity_trim_add_one (c : DigitColumn) (escapes : c.escapes 0) :
    c.trim.capacity + 1 = c.capacity := by
  rcases c with ⟨d, _ | ⟨x, xs⟩⟩
  · simp [DigitColumn.escapes] at escapes
  · have h : x ≠ d := by simpa [DigitColumn.escapes] using escapes
    simp [DigitColumn.trim, DigitColumn.capacity, h]

private theorem DigitColumn.trim_escapes (c : DigitColumn) (r : Nat) :
    c.trim.escapes r ↔ c.escapes (r + 1) := by
  rcases c with ⟨d, _ | ⟨x, xs⟩⟩ <;> simp [DigitColumn.escapes, DigitColumn.trim]

private theorem trim_sum_le (columns : List DigitColumn) :
    ((columns.map DigitColumn.trim).map DigitColumn.capacity).sum ≤
      (columns.map DigitColumn.capacity).sum := by
  induction columns with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add c.capacity_trim_le ih

private theorem trim_sum_add_one_le (columns : List DigitColumn)
    (escapeZero : ∃ c ∈ columns, c.escapes 0) :
    ((columns.map DigitColumn.trim).map DigitColumn.capacity).sum + 1 ≤
      (columns.map DigitColumn.capacity).sum := by
  induction columns with
  | nil => simp at escapeZero
  | cons c cs ih =>
    obtain ⟨x, hx, hes⟩ := escapeZero
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · have hhead := x.capacity_trim_add_one hes
      have htail := trim_sum_le cs
      omega
    · have hhead := c.capacity_trim_le
      have htail := ih ⟨x, hx, hes⟩
      omega

theorem capacity_ge_of_all_rows_escape (k : Nat) (columns : List DigitColumn)
    (allEscape : ∀ r < k, ∃ c ∈ columns, c.escapes r) :
    k ≤ (columns.map DigitColumn.capacity).sum := by
  induction k generalizing columns with
  | zero => omega
  | succ k ih =>
    have hfirst := trim_sum_add_one_le columns (allEscape 0 (by omega))
    have htail := ih (columns.map DigitColumn.trim) (by
      intro r hr
      obtain ⟨c, hc, he⟩ := allEscape (r + 1) (by omega)
      exact ⟨c.trim, List.mem_map.mpr ⟨c, hc, rfl⟩, (c.trim_escapes r).mpr he⟩)
    omega

theorem exists_row_without_escape (k : Nat) (columns : List DigitColumn)
    (capacityBound : (columns.map DigitColumn.capacity).sum < k) :
    ∃ r < k, ∀ c ∈ columns, ¬ c.escapes r := by
  classical
  by_cases h : ∃ r < k, ∀ c ∈ columns, ¬ c.escapes r
  · exact h
  · have hall : ∀ r < k, ∃ c ∈ columns, c.escapes r := by
      intro r hr
      apply Classical.byContradiction
      intro hn
      exact h ⟨r, hr, fun c hc he => hn ⟨c, hc, he⟩⟩
    have := capacity_ge_of_all_rows_escape k columns hall
    omega

#print axioms allocate_rows
#print axioms exists_row_without_escape

end Erdos881MixedRadix
