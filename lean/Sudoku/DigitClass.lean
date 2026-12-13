import Sudoku.Defs
import Sudoku.Basic

/-!
# Digit classes

Lemmas relating `digit` (the step index mod 6) to the underlying `Fin 36`
value, and to the checkerboard parity of the cell visited at that step.
-/

namespace Sudoku

/-- Two steps carry the same digit exactly when their indices agree mod 6. -/
theorem digit_eq_iff (i j : Fin 36) : digit i = digit j ↔ i.val % 6 = j.val % 6 := by
  constructor
  · intro h
    exact congrArg Fin.val h
  · intro h
    exact Fin.ext h

/-- A step whose index is `d` mod 6 sits at `d + 6k` for some `k < 6`.
The witness is the quotient `i / 6`; `omega` discharges the identity using
the hypothesis `h` (which pins the residue) and `i.isLt`. -/
theorem mod6_factors (i : Fin 36) (d : Fin 6) (h : i.val % 6 = d.val) :
    ∃ k : Fin 6, i.val = d.val + 6 * k.val := by
  have hi : i.val < 36 := i.isLt
  have hd : d.val < 6 := d.isLt
  have hk : i.val / 6 < 6 := by omega
  refine ⟨⟨i.val / 6, hk⟩, ?_⟩
  show i.val = d.val + 6 * (i.val / 6)
  omega

/-- Equal digits imply equal checkerboard parity of the visited cells: both
parities are determined by the starting colour and the step index, and the
indices have the same parity because they have the same residue mod 6. -/
theorem same_digit_same_parity (w : Walk) {i j : Fin 36} (h : digit i = digit j) :
    parity (w.pos i) = parity (w.pos j) := by
  have h6 : i.val % 6 = j.val % 6 := (digit_eq_iff i j).mp h
  have h2 : i.val % 2 = j.val % 2 := by omega
  have hbase : (parity (w.pos 0)).val < 2 := (parity (w.pos 0)).isLt
  apply Fin.ext
  rw [parity_step w i, parity_step w j]
  omega

/-! ### Three classes on each colour

Each class is monochrome (`same_digit_same_parity`); six classes covering
eighteen cells of each colour means exactly three classes per colour.  Only the
two residues occur, so two concrete computations suffice.
-/

theorem three_even_classes_zero :
    ((List.finRange 6).filter (fun d : Fin 6 => decide (d.val % 2 = 0))).length = 3 :=
  by decide

theorem three_even_classes_one :
    ((List.finRange 6).filter (fun d : Fin 6 => decide ((1 + d.val) % 2 = 0))).length = 3 :=
  by decide

end Sudoku
