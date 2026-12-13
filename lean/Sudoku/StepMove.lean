import Sudoku.Defs
import Sudoku.Basic
import Sudoku.Closure
import Sudoku.ClassMatrix

/-! ## How the walk moves one step at a time

`Adj` has four branches, but they collapse to two facts: consecutive cells
either keep the same row and change column, or keep the same column and
change row.  Consequently each step preserves at least one coordinate.

`class_parity` records the classical observation that a digit class is
monochrome in the checkerboard colouring: all six of its cells are reached at
step indices congruent mod 2, and `parity_step` makes parity advance by one per
step, so the parity of the cell is the same for all members of the class.
-/

namespace Sudoku
theorem adj_row_or_col {a b : Cell} (h : Adj a b) :
    (Cell.row a = Cell.row b ∧ Cell.col a ≠ Cell.col b) ∨
    (Cell.col a = Cell.col b ∧ Cell.row a ≠ Cell.row b) := by
  unfold Adj at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine ⟨h1, ?_⟩
    intro hc
    rcases h2 with h | h <;> simp [Cell.col] at hc <;> omega
  · right
    refine ⟨h1, ?_⟩
    intro hr
    rcases h2 with h | h <;> simp [Cell.row] at hr <;> omega
theorem step_row_or_col (w : Walk) (i : Fin 35) :
    Cell.row (w.pos i.castSucc) = Cell.row (w.pos i.succ) ∨
    Cell.col (w.pos i.castSucc) = Cell.col (w.pos i.succ) := by
  have h := adj_row_or_col (w.adj i)
  rcases h with ⟨a, _⟩ | ⟨a, _⟩
  · left; exact a
  · right; exact a
/-- All six cells of one digit class share the same `parity` value. -/
theorem class_parity (w : Walk) (d : Fin 6) {i j : Fin 36}
    (hi : digit i = d) (hj : digit j = d) :
    parity (w.pos i) = parity (w.pos j) := by
  apply Fin.ext
  rw [parity_step w i, parity_step w j]
  have h1 : i.val % 2 = d.val % 2 := by
    have := congrArg Fin.val hi
    simp [digit] at this
    omega
  have h2 : j.val % 2 = d.val % 2 := by
    have := congrArg Fin.val hj
    simp [digit] at this
    omega
  omega

/-! ### No U-turns

Along a run of steps that keep the row fixed, the column moves in a single
constant direction.  If it reversed, the walk would return to the cell it just
left, contradicting injectivity.  This is what forces the walk to *sweep*
rather than oscillate, and it is the key step towards closure.
-/

/-- Adjacent cells in the same row differ by one column. -/
theorem adj_row_cols {a b : Cell} (h : Adj a b) (hr : Cell.row a = Cell.row b) :
    a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val := by
  by_cases hh : a.2 = b.2
  · exfalso
    exact adj_ne h (Prod.ext hr hh)
  · unfold Adj at h
    rcases h with h' | h'
    · exact h'.2
    · exact absurd h'.1 hh
/-- Adjacent cells in the same column differ by one row. -/
theorem adj_col_rows {a b : Cell} (h : Adj a b) (hc : Cell.col a = Cell.col b) :
    a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val := by
  by_cases hh : a.1 = b.1
  · exfalso
    exact adj_ne h (Prod.ext hh hc)
  · unfold Adj at h
    rcases h with h' | h'
    · exact absurd h'.1 hh
    · exact h'.2
/-- A straight horizontal run cannot turn back on itself. -/
theorem horiz_no_uturn {a b c : Cell} (h1 : Adj a b) (h2 : Adj b c)
    (hr1 : Cell.row a = Cell.row b) (hr2 : Cell.row b = Cell.row c) (hac : a ≠ c) :
    (a.2.val + 1 = b.2.val → b.2.val + 1 = c.2.val) ∧
    (b.2.val + 1 = a.2.val → c.2.val + 1 = b.2.val) := by
  have e1 := adj_row_cols h1 hr1
  have e2 := adj_row_cols h2 hr2
  have hrow : Cell.row a = Cell.row c := hr1.trans hr2
  have contra : c.2.val = a.2.val → a = c := by
    intro hv
    exact Prod.ext hrow (Fin.ext hv.symm)
  constructor
  · intro h
    rcases e2 with g | g
    · exact g
    · exact absurd (by omega : c.2.val = a.2.val) (fun hv => hac (contra hv))
  · intro h
    rcases e2 with g | g
    · exact absurd (by omega : c.2.val = a.2.val) (fun hv => hac (contra hv))
    · exact g

/-! ### A step changes exactly one coordinate

Changing the row forces the column to stay, and vice versa; consecutive cells
are distinct because the position map is injective.  So every step is either
purely horizontal or purely vertical.
-/

/-- A step that changes the row must keep the column. -/
theorem adj_row_ne_col_eq {a b : Cell} (h : Adj a b) (hr : Cell.row a ≠ Cell.row b) :
    Cell.col a = Cell.col b := by
  unfold Adj at h
  rcases h with h' | h'
  · exact absurd h'.1 hr
  · exact h'.1
/-- A step that changes the column must keep the row. -/
theorem adj_col_ne_row_eq {a b : Cell} (h : Adj a b) (hc : Cell.col a ≠ Cell.col b) :
    Cell.row a = Cell.row b := by
  unfold Adj at h
  rcases h with h' | h'
  · exact h'.1
  · exact absurd h'.1 hc
/-- Consecutive cells are distinct. -/
theorem step_ne (w : Walk) (i : Fin 35) : w.pos i.castSucc ≠ w.pos i.succ := by
  intro h
  have : i.castSucc = i.succ := w.inj h
  have := congrArg Fin.val this
  simp at this

end Sudoku
