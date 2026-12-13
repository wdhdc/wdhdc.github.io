import Sudoku.Defs
import Sudoku.Basic
import Sudoku.DigitClass

/-!
# Row / column constraints

This file records the *hypotheses* used by Theorem 1 (closure).  The
implication `IsRowCol w -> Closed w` is **not** proved here: see
`NOTES.md`.  Only the elementary consequences that are fully proved are
stated, so that nothing in the development depends on an unproved axiom.
-/

namespace Sudoku

/-- Row constraint: digit `d` occurs exactly once in every row. -/
def IsRow (w : Walk) : Prop :=
  ∀ d : Fin 6, ∀ r : Fin 6, CountAt w d Cell.row r = 1

/-- Column constraint: digit `d` occurs exactly once in every column. -/
def IsCol (w : Walk) : Prop :=
  ∀ d : Fin 6, ∀ c : Fin 6, CountAt w d Cell.col c = 1

/-- Row plus column constraints (no box condition). -/
def IsRowCol (w : Walk) : Prop := IsRow w ∧ IsCol w

/-- Box constraint on its own. -/
def IsBox (w : Walk) : Prop :=
  ∀ d : Fin 6, ∀ b : Fin 6, CountAt w d Cell.box b = 1

/-- `IsSudoku` splits into the three families of constraints. -/
theorem isSudoku_iff (w : Walk) :
    IsSudoku w ↔ IsRow w ∧ IsCol w ∧ IsBox w := by
  constructor
  · intro h
    exact ⟨fun d r => (h d).1 r, fun d c => (h d).2.1 c, fun d b => (h d).2.2 b⟩
  · intro ⟨hr, hc, hb⟩ d
    exact ⟨hr d, hc d, hb d⟩

/-- `IsSudoku` implies the row/column constraints. -/
theorem isRowCol_of_sudoku (w : Walk) (h : IsSudoku w) : IsRowCol w := by
  rw [isSudoku_iff] at h
  exact ⟨h.1, h.2.1⟩

end Sudoku