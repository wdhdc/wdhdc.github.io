import Sudoku.Defs

/-!
# Crossing the midline

The midline separates rows 0,1,2 (lower) from rows 3,4,5 (upper).
A walk crosses it at step `i` when consecutive cells lie in different halves.

The central theorem is a telescoping parity statement: the number of changes
in a `{0,1}`-valued sequence is congruent modulo 2 to the sum of its two end
values.  Consequently the crossing count is even **exactly when** the walk
starts and ends in the same half.  It is *not* always even: walks starting and
ending on opposite sides cross an odd number of times, and such walks exist.
-/

namespace Sudoku

/-- Half of a cell as a plain `Nat` (always 0 or 1). -/
def halfVal (x : Cell) : Nat := (x.half).val

theorem halfVal_lt (x : Cell) : halfVal x < 2 := (x.half).isLt

theorem halfVal_zero_or_one (x : Cell) : halfVal x = 0 ∨ halfVal x = 1 := by
  have := halfVal_lt x
  omega

/-- `CrossesAt` is exactly `halfVal` changing. -/
theorem crossesAt_iff (w : Walk) (i : Fin 35) :
    CrossesAt w i ↔ halfVal (w.pos i.castSucc) ≠ halfVal (w.pos i.succ) := by
  unfold CrossesAt halfVal
  constructor
  · intro h heq
    exact h (Fin.ext heq)
  · intro h heq
    exact h (congrArg Fin.val heq)

/-- Number of changes in `f 0, f 1, ..., f n`. -/
def changesOn (n : Nat) (f : Nat → Nat) : Nat :=
  ((List.range n).filter (fun i => decide (f i ≠ f (i + 1)))).length

theorem changesOn_succ (n : Nat) (f : Nat → Nat) :
    changesOn (n + 1) f = changesOn n f + (if f n ≠ f (n + 1) then 1 else 0) := by
  unfold changesOn
  rw [List.range_succ, List.filter_append, List.length_append]
  congr 1
  by_cases hc : f n = f (n + 1)
  · simp [hc]
  · simp [hc]

/-- Telescoping parity of the number of changes of a `{0,1}`-valued sequence. -/
theorem changesOn_parity (n : Nat) (f : Nat → Nat) (h : ∀ i, i ≤ n → f i < 2) :
    changesOn n f % 2 = (f 0 + f n) % 2 := by
  induction n with
  | zero =>
    unfold changesOn
    simp only [List.range_zero, List.filter_nil, List.length_nil]
    have := h 0 (Nat.le_refl 0)
    omega
  | succ m ih =>
    have hm : ∀ i, i ≤ m → f i < 2 := fun i hi => h i (by omega)
    have hprev := ih hm
    have h1 := h m (by omega)
    have h2 := h (m + 1) (by omega)
    by_cases hc : f m = f (m + 1)
    · have hstep : changesOn (m + 1) f = changesOn m f := by
        rw [changesOn_succ]; simp [hc]
      rw [hstep]
      omega
    · have hstep : changesOn (m + 1) f = changesOn m f + 1 := by
        rw [changesOn_succ]; simp [hc]
      rw [hstep]
      omega

/-- The half sequence of a walk, as a total function on `Nat` indices. -/
def halfSeq (w : Walk) (i : Nat) : Nat :=
  halfVal (w.pos ⟨i % 36, Nat.mod_lt _ (by decide)⟩)

theorem halfSeq_of_lt (w : Walk) (i : Nat) (hi : i < 36) :
    halfSeq w i = halfVal (w.pos ⟨i, hi⟩) := by
  have hfin : (⟨i % 36, Nat.mod_lt _ (by decide)⟩ : Fin 36) = ⟨i, hi⟩ := by
    apply Fin.ext
    show i % 36 = i
    omega
  unfold halfSeq
  rw [hfin]

theorem halfSeq_castSucc (w : Walk) (i : Fin 35) :
    halfSeq w i.val = halfVal (w.pos i.castSucc) := by
  rw [halfSeq_of_lt w i.val (by omega)]
  have : (⟨i.val, by omega⟩ : Fin 36) = i.castSucc := by
    apply Fin.ext
    rfl
  rw [this]

theorem halfSeq_succ (w : Walk) (i : Fin 35) :
    halfSeq w (i.val + 1) = halfVal (w.pos i.succ) := by
  rw [halfSeq_of_lt w (i.val + 1) (by omega)]
  have : (⟨i.val + 1, by omega⟩ : Fin 36) = i.succ := by
    apply Fin.ext
    rfl
  rw [this]

theorem crossings_eq_changesOn (w : Walk) :
    crossings w = changesOn 35 (halfSeq w) := by
  unfold crossings changesOn
  have h : (List.range 35).filter
        (fun i => if h : i < 35 then decide (CrossesAt w ⟨i, h⟩) else false)
      = (List.range 35).filter (fun i => decide (halfSeq w i ≠ halfSeq w (i + 1))) := by
    apply List.filter_congr
    intro i hi
    have hi35 : i < 35 := List.mem_range.mp hi
    rw [dite_eq_left hi35]
    show decide (CrossesAt w ⟨i, hi35⟩) = decide (halfSeq w i ≠ halfSeq w (i + 1))
    rw [decide_eq_decide, crossesAt_iff, halfSeq_of_lt w i (by omega),
      halfSeq_of_lt w (i + 1) (by omega)]
    have e1 : (⟨i, hi35⟩ : Fin 35).castSucc = (⟨i, by omega⟩ : Fin 36) := Fin.ext rfl
    have e2 : (⟨i, hi35⟩ : Fin 35).succ = (⟨i + 1, by omega⟩ : Fin 36) := Fin.ext rfl
    rw [e1, e2]
  rw [h]

/-! ## The cyclic crossing count

`crossings` counts changes on the *linear* sequence of 36 cells, so it omits
the edge from the last cell back to the first.  For a closed walk that edge
also crosses the midline, and the natural object is the *cyclic* count.  The
linear count alone is **not** even in general: the telescoping parity says
`crossings % 2 = half(last) + half(first)`, which is odd when the endpoints
lie on opposite sides.
-/

theorem halfSeq_zero (w : Walk) : halfSeq w 0 = halfVal (w.pos firstIdx) := by
  rw [halfSeq_of_lt w 0 (by decide)]
  congr 1

theorem halfSeq_35 (w : Walk) : halfSeq w 35 = halfVal (w.pos lastIdx) := by
  rw [halfSeq_of_lt w 35 (by decide)]
  congr 1

/-- The linear crossing count is congruent to the half-change on the wrap edge. -/
theorem crossings_mod_two (w : Walk) :
    crossings w % 2
      = (if halfVal (w.pos lastIdx) ≠ halfVal (w.pos firstIdx) then 1 else 0) := by
  have h1 : crossings w = changesOn 35 (halfSeq w) := crossings_eq_changesOn w
  have h2 : changesOn 35 (halfSeq w) % 2 = (halfSeq w 0 + halfSeq w 35) % 2 :=
    changesOn_parity 35 (halfSeq w) (fun i _ => halfVal_lt _)
  rw [halfSeq_zero, halfSeq_35] at h2
  have ha := halfVal_lt (w.pos firstIdx)
  have hb := halfVal_lt (w.pos lastIdx)
  rw [h1]
  by_cases h : halfVal (w.pos lastIdx) ≠ halfVal (w.pos firstIdx)
  · rw [ite_eq_left h]
    omega
  · rw [ite_eq_right h]
    omega

/-- Crossing count read cyclically: the linear count plus the wrap edge. -/
def crossingsCyclic (w : Walk) : Nat :=
  crossings w + (if halfVal (w.pos lastIdx) ≠ halfVal (w.pos firstIdx) then 1 else 0)

/-- **The cyclic crossing count of any walk is even.** -/
theorem crossingsCyclic_even (w : Walk) : crossingsCyclic w % 2 = 0 := by
  unfold crossingsCyclic
  have := crossings_mod_two w
  omega

/-! ## Both halves are inhabited

The midline would be meaningless if one half were empty.  These two little
facts name a cell in each half, and are used when explaining why a crossing
count of `0` is impossible for a walk visiting every cell.
-/

theorem halfVal_row0 (c : Fin 6) : halfVal (⟨⟨0, by decide⟩, c⟩ : Cell) = 0 := by
  decide +revert

theorem halfVal_row5 (c : Fin 6) : halfVal (⟨⟨5, by decide⟩, c⟩ : Cell) = 1 := by
  decide +revert

theorem half_exists_two : ∃ a b : Cell, halfVal a = 0 ∧ halfVal b = 1 := by
  exact ⟨_, _, halfVal_row0 ⟨0, by decide⟩, halfVal_row5 ⟨0, by decide⟩⟩

/-! ### Lower bound on the crossing count

`changesOn` is a fold whose recursion peels the last index, so this is an
induction on `n` -- bounded by 35, never over walks.  Combined with the parity
result `crossingsCyclic_even`, positivity of the crossing count upgrades to `>= 2`.
Note closedness is *not* needed: crossing twice only requires the walk to leave
one half and come back, which a visit to both halves already guarantees.
-/

/-- If nothing changes along the sequence, the sequence is constant. -/
theorem changesOn_zero_const (n : Nat) (f : Nat → Nat) (h : changesOn n f = 0) :
    ∀ i, i ≤ n → f i = f 0 := by
  induction n with
  | zero =>
    intro i hi
    have hi0 : i = 0 := by omega
    rw [hi0]
  | succ m ih =>
    intro i hi
    rw [changesOn_succ] at h
    by_cases hc : f m = f (m + 1)
    · have hm : changesOn m f = 0 := by
        simpa [hc] using h
      by_cases hi' : i ≤ m
      · exact ih hm i hi'
      · have him : i = m + 1 := by omega
        rw [him]
        exact hc.symm.trans (ih hm m (by omega))
    · have hif : (if f m ≠ f (m + 1) then 1 else 0) = 1 := by
        rw [ite_eq_left hc]
      rw [hif] at h
      omega

/-- **Theorem 3, lower bound.** A walk visiting both halves crosses the midline
at least twice. -/
theorem two_le_crossingsCyclic (w : Walk)
    (h0 : ∃ i : Fin 36, halfVal (w.pos i) = 0)
    (h1 : ∃ i : Fin 36, halfVal (w.pos i) = 1) :
    2 ≤ crossingsCyclic w := by
  have hev : crossingsCyclic w % 2 = 0 := crossingsCyclic_even w
  have hne : crossingsCyclic w ≠ 0 := by
    intro hz
    unfold crossingsCyclic at hz
    have hcross : crossings w = 0 := by omega
    have hz' : changesOn 35 (halfSeq w) = 0 := by
      rw [← crossings_eq_changesOn]
      exact hcross
    have hconst := changesOn_zero_const 35 (halfSeq w) hz'
    obtain ⟨i, hi0⟩ := h0
    obtain ⟨j, hj1⟩ := h1
    have hi' : halfSeq w i.val = 0 := by
      rw [halfSeq_of_lt w i.val i.isLt]
      exact hi0
    have hj' : halfSeq w j.val = 1 := by
      rw [halfSeq_of_lt w j.val j.isLt]
      exact hj1
    have e1 := hconst i.val (by omega)
    have e2 := hconst j.val (by omega)
    rw [hi'] at e1
    rw [hj'] at e2
    omega
  omega

/-- A walk that visits both halves crosses the midline at least once. -/
theorem crossingsCyclic_pos (w : Walk)
    (h0 : ∃ i : Fin 36, halfVal (w.pos i) = 0)
    (h1 : ∃ i : Fin 36, halfVal (w.pos i) = 1) :
    0 < crossingsCyclic w :=
  Nat.lt_of_lt_of_le (by decide) (two_le_crossingsCyclic w h0 h1)

end Sudoku
