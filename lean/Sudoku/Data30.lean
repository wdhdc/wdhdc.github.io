import Sudoku.Defs
import Sudoku.Closure
import Sudoku.Crossing
namespace Sudoku

/-! ## Theorem 4: the thirty undirected loops, verified one by one

`loops.json` was produced by an external enumerator.  Here the thirty
undirected loops are transcribed as explicit `List Cell` data and every
claim about them is re-derived *inside* Lean:

* `loopN_nodup`   - the 36 cells are distinct,
* `loopN_adj`     - consecutive cells are adjacent,
* `WN_sudoku`     - the induced walk is a sudoku walk,
* `WN_closed`     - it closes up into a loop,
* `WN_cross`      - its crossing count is 2 or 4.

Only these thirty objects are inspected; the 2160-element walk space is
never enumerated.  The counting split `N2 = 18`, `N4 = 12` is read off the
histogram of `WN_cross`.
-/

def c (r s : Fin 6) : Cell := (r, s)
abbrev L36 := List Cell

instance (w : Walk) : Decidable (IsSudoku w) := by
  unfold IsSudoku IsTransversal
  infer_instance
instance (w : Walk) : Decidable (Closed w) := by
  unfold Closed Adj
  infer_instance

def walkOfNodup (l : L36) (hlen : l.length = 36) (hnd : l.Nodup)
    (hadj : ∀ i : Fin 35, Adj (l.get ⟨i.val, by omega⟩) (l.get ⟨i.val + 1, by omega⟩)) : Walk where
  pos i := l.get ⟨i.val, by omega⟩
  inj := by
    intro i j h
    have hi : i.val < l.length := by omega
    have hj : j.val < l.length := by omega
    exact Fin.ext ((List.Nodup.getElem_inj hnd (hi := hi) (hj := hj)).mp h)
  adj i := hadj i
def loop0 : List Cell := [c 0 0, c 0 1, c 0 2, c 0 3, c 0 4, c 0 5, c 1 5, c 1 4, c 1 3, c 1 2, c 1 1, c 2 1, c 2 2, c 2 3, c 2 4, c 2 5, c 3 5, c 3 4, c 3 3, c 3 2, c 3 1, c 4 1, c 4 2, c 4 3, c 4 4, c 4 5, c 5 5, c 5 4, c 5 3, c 5 2, c 5 1, c 5 0, c 4 0, c 3 0, c 2 0, c 1 0]
def loop1 : List Cell := [c 0 0, c 0 1, c 0 2, c 0 3, c 0 4, c 0 5, c 1 5, c 1 4, c 1 3, c 1 2, c 1 1, c 2 1, c 2 2, c 2 3, c 2 4, c 2 5, c 3 5, c 3 4, c 4 4, c 4 5, c 5 5, c 5 4, c 5 3, c 4 3, c 3 3, c 3 2, c 3 1, c 4 1, c 4 2, c 5 2, c 5 1, c 5 0, c 4 0, c 3 0, c 2 0, c 1 0]
def loop2 : List Cell := [c 0 0, c 0 1, c 0 2, c 0 3, c 0 4, c 0 5, c 1 5, c 1 4, c 1 3, c 1 2, c 1 1, c 2 1, c 2 2, c 2 3, c 2 4, c 2 5, c 3 5, c 3 4, c 4 4, c 4 5, c 5 5, c 5 4, c 5 3, c 5 2, c 5 1, c 5 0, c 4 0, c 4 1, c 4 2, c 4 3, c 3 3, c 3 2, c 3 1, c 3 0, c 2 0, c 1 0]
def loop3 : List Cell := [c 0 0, c 0 1, c 0 2, c 0 3, c 0 4, c 0 5, c 1 5, c 1 4, c 1 3, c 1 2, c 2 2, c 2 3, c 2 4, c 2 5, c 3 5, c 3 4, c 3 3, c 3 2, c 4 2, c 4 3, c 4 4, c 4 5, c 5 5, c 5 4, c 5 3, c 5 2, c 5 1, c 5 0, c 4 0, c 4 1, c 3 1, c 3 0, c 2 0, c 2 1, c 1 1, c 1 0]
def loop4 : List Cell := [c 0 0, c 0 1, c 0 2, c 0 3, c 0 4, c 0 5, c 1 5, c 1 4, c 1 3, c 1 2, c 2 2, c 2 3, c 2 4, c 2 5, c 3 5, c 4 5, c 5 5, c 5 4, c 5 3, c 4 3, c 4 4, c 3 4, c 3 3, c 3 2, c 4 2, c 5 2, c 5 1, c 5 0, c 4 0, c 4 1, c 3 1, c 3 0, c 2 0, c 2 1, c 1 1, c 1 0]
def loop5 : List Cell := [c 0 0, c 0 1, c 0 2, c 0 3, c 0 4, c 0 5, c 1 5, c 1 4, c 1 3, c 1 2, c 2 2, c 2 3, c 2 4, c 2 5, c 3 5, c 4 5, c 5 5, c 5 4, c 5 3, c 5 2, c 5 1, c 5 0, c 4 0, c 4 1, c 4 2, c 4 3, c 4 4, c 3 4, c 3 3, c 3 2, c 3 1, c 3 0, c 2 0, c 2 1, c 1 1, c 1 0]
def loop6 : List Cell := [c 0 0, c 0 1, c 0 2, c 0 3, c 0 4, c 0 5, c 1 5, c 1 4, c 2 4, c 2 5, c 3 5, c 3 4, c 3 3, c 3 2, c 3 1, c 4 1, c 4 2, c 4 3, c 4 4, c 4 5, c 5 5, c 5 4, c 5 3, c 5 2, c 5 1, c 5 0, c 4 0, c 3 0, c 2 0, c 2 1, c 2 2, c 2 3, c 1 3, c 1 2, c 1 1, c 1 0]
def loop7 : List Cell := [c 0 0, c 0 1, c 0 2, c 0 3, c 0 4, c 0 5, c 1 5, c 1 4, c 2 4, c 2 5, c 3 5, c 3 4, c 4 4, c 4 5, c 5 5, c 5 4, c 5 3, c 4 3, c 3 3, c 3 2, c 3 1, c 4 1, c 4 2, c 5 2, c 5 1, c 5 0, c 4 0, c 3 0, c 2 0, c 2 1, c 2 2, c 2 3, c 1 3, c 1 2, c 1 1, c 1 0]
def loop8 : List Cell := [c 0 0, c 0 1, c 0 2, c 0 3, c 0 4, c 0 5, c 1 5, c 1 4, c 2 4, c 2 5, c 3 5, c 3 4, c 4 4, c 4 5, c 5 5, c 5 4, c 5 3, c 5 2, c 5 1, c 5 0, c 4 0, c 4 1, c 4 2, c 4 3, c 3 3, c 3 2, c 3 1, c 3 0, c 2 0, c 2 1, c 2 2, c 2 3, c 1 3, c 1 2, c 1 1, c 1 0]
def loop9 : List Cell := [c 0 0, c 0 1, c 0 2, c 0 3, c 0 4, c 0 5, c 1 5, c 2 5, c 3 5, c 3 4, c 3 3, c 3 2, c 4 2, c 4 3, c 4 4, c 4 5, c 5 5, c 5 4, c 5 3, c 5 2, c 5 1, c 5 0, c 4 0, c 4 1, c 3 1, c 3 0, c 2 0, c 2 1, c 2 2, c 2 3, c 2 4, c 1 4, c 1 3, c 1 2, c 1 1, c 1 0]
def loop10 : List Cell := [c 0 0, c 0 1, c 0 2, c 0 3, c 0 4, c 0 5, c 1 5, c 2 5, c 3 5, c 4 5, c 5 5, c 5 4, c 5 3, c 4 3, c 4 4, c 3 4, c 3 3, c 3 2, c 4 2, c 5 2, c 5 1, c 5 0, c 4 0, c 4 1, c 3 1, c 3 0, c 2 0, c 2 1, c 2 2, c 2 3, c 2 4, c 1 4, c 1 3, c 1 2, c 1 1, c 1 0]
def loop11 : List Cell := [c 0 0, c 0 1, c 0 2, c 0 3, c 0 4, c 0 5, c 1 5, c 2 5, c 3 5, c 4 5, c 5 5, c 5 4, c 5 3, c 5 2, c 5 1, c 5 0, c 4 0, c 4 1, c 4 2, c 4 3, c 4 4, c 3 4, c 3 3, c 3 2, c 3 1, c 3 0, c 2 0, c 2 1, c 2 2, c 2 3, c 2 4, c 1 4, c 1 3, c 1 2, c 1 1, c 1 0]
def loop12 : List Cell := [c 0 0, c 0 1, c 0 2, c 1 2, c 1 1, c 2 1, c 2 2, c 2 3, c 1 3, c 0 3, c 0 4, c 0 5, c 1 5, c 1 4, c 2 4, c 2 5, c 3 5, c 3 4, c 3 3, c 3 2, c 3 1, c 4 1, c 4 2, c 4 3, c 4 4, c 4 5, c 5 5, c 5 4, c 5 3, c 5 2, c 5 1, c 5 0, c 4 0, c 3 0, c 2 0, c 1 0]
def loop13 : List Cell := [c 0 0, c 0 1, c 0 2, c 1 2, c 1 1, c 2 1, c 2 2, c 2 3, c 1 3, c 0 3, c 0 4, c 0 5, c 1 5, c 1 4, c 2 4, c 2 5, c 3 5, c 3 4, c 4 4, c 4 5, c 5 5, c 5 4, c 5 3, c 4 3, c 3 3, c 3 2, c 3 1, c 4 1, c 4 2, c 5 2, c 5 1, c 5 0, c 4 0, c 3 0, c 2 0, c 1 0]
def loop14 : List Cell := [c 0 0, c 0 1, c 0 2, c 1 2, c 1 1, c 2 1, c 2 2, c 2 3, c 1 3, c 0 3, c 0 4, c 0 5, c 1 5, c 1 4, c 2 4, c 2 5, c 3 5, c 3 4, c 4 4, c 4 5, c 5 5, c 5 4, c 5 3, c 5 2, c 5 1, c 5 0, c 4 0, c 4 1, c 4 2, c 4 3, c 3 3, c 3 2, c 3 1, c 3 0, c 2 0, c 1 0]
def loop15 : List Cell := [c 0 0, c 0 1, c 0 2, c 1 2, c 2 2, c 2 3, c 2 4, c 1 4, c 1 3, c 0 3, c 0 4, c 0 5, c 1 5, c 2 5, c 3 5, c 3 4, c 3 3, c 3 2, c 4 2, c 4 3, c 4 4, c 4 5, c 5 5, c 5 4, c 5 3, c 5 2, c 5 1, c 5 0, c 4 0, c 4 1, c 3 1, c 3 0, c 2 0, c 2 1, c 1 1, c 1 0]
def loop16 : List Cell := [c 0 0, c 0 1, c 0 2, c 1 2, c 2 2, c 2 3, c 2 4, c 1 4, c 1 3, c 0 3, c 0 4, c 0 5, c 1 5, c 2 5, c 3 5, c 4 5, c 5 5, c 5 4, c 5 3, c 4 3, c 4 4, c 3 4, c 3 3, c 3 2, c 4 2, c 5 2, c 5 1, c 5 0, c 4 0, c 4 1, c 3 1, c 3 0, c 2 0, c 2 1, c 1 1, c 1 0]
def loop17 : List Cell := [c 0 0, c 0 1, c 0 2, c 1 2, c 2 2, c 2 3, c 2 4, c 1 4, c 1 3, c 0 3, c 0 4, c 0 5, c 1 5, c 2 5, c 3 5, c 4 5, c 5 5, c 5 4, c 5 3, c 5 2, c 5 1, c 5 0, c 4 0, c 4 1, c 4 2, c 4 3, c 4 4, c 3 4, c 3 3, c 3 2, c 3 1, c 3 0, c 2 0, c 2 1, c 1 1, c 1 0]
def loop18 : List Cell := [c 0 0, c 0 1, c 0 2, c 0 3, c 0 4, c 0 5, c 1 5, c 1 4, c 1 3, c 1 2, c 1 1, c 2 1, c 2 2, c 3 2, c 3 1, c 4 1, c 4 2, c 4 3, c 3 3, c 2 3, c 2 4, c 2 5, c 3 5, c 3 4, c 4 4, c 4 5, c 5 5, c 5 4, c 5 3, c 5 2, c 5 1, c 5 0, c 4 0, c 3 0, c 2 0, c 1 0]
def loop19 : List Cell := [c 0 0, c 0 1, c 0 2, c 0 3, c 0 4, c 0 5, c 1 5, c 1 4, c 1 3, c 1 2, c 2 2, c 3 2, c 4 2, c 4 3, c 4 4, c 3 4, c 3 3, c 2 3, c 2 4, c 2 5, c 3 5, c 4 5, c 5 5, c 5 4, c 5 3, c 5 2, c 5 1, c 5 0, c 4 0, c 4 1, c 3 1, c 3 0, c 2 0, c 2 1, c 1 1, c 1 0]
def loop20 : List Cell := [c 0 0, c 0 1, c 0 2, c 0 3, c 0 4, c 0 5, c 1 5, c 1 4, c 2 4, c 2 5, c 3 5, c 3 4, c 3 3, c 2 3, c 1 3, c 1 2, c 1 1, c 2 1, c 2 2, c 3 2, c 3 1, c 4 1, c 4 2, c 4 3, c 4 4, c 4 5, c 5 5, c 5 4, c 5 3, c 5 2, c 5 1, c 5 0, c 4 0, c 3 0, c 2 0, c 1 0]
def loop21 : List Cell := [c 0 0, c 0 1, c 0 2, c 0 3, c 0 4, c 0 5, c 1 5, c 1 4, c 2 4, c 2 5, c 3 5, c 3 4, c 4 4, c 4 5, c 5 5, c 5 4, c 5 3, c 4 3, c 3 3, c 2 3, c 1 3, c 1 2, c 1 1, c 2 1, c 2 2, c 3 2, c 3 1, c 4 1, c 4 2, c 5 2, c 5 1, c 5 0, c 4 0, c 3 0, c 2 0, c 1 0]
def loop22 : List Cell := [c 0 0, c 0 1, c 0 2, c 0 3, c 0 4, c 0 5, c 1 5, c 1 4, c 2 4, c 2 5, c 3 5, c 3 4, c 4 4, c 4 5, c 5 5, c 5 4, c 5 3, c 5 2, c 5 1, c 5 0, c 4 0, c 3 0, c 2 0, c 2 1, c 2 2, c 3 2, c 3 1, c 4 1, c 4 2, c 4 3, c 3 3, c 2 3, c 1 3, c 1 2, c 1 1, c 1 0]
def loop23 : List Cell := [c 0 0, c 0 1, c 0 2, c 0 3, c 0 4, c 0 5, c 1 5, c 1 4, c 2 4, c 2 5, c 3 5, c 3 4, c 4 4, c 4 5, c 5 5, c 5 4, c 5 3, c 5 2, c 5 1, c 5 0, c 4 0, c 4 1, c 4 2, c 4 3, c 3 3, c 2 3, c 1 3, c 1 2, c 1 1, c 2 1, c 2 2, c 3 2, c 3 1, c 3 0, c 2 0, c 1 0]
def loop24 : List Cell := [c 0 0, c 0 1, c 0 2, c 0 3, c 0 4, c 0 5, c 1 5, c 2 5, c 3 5, c 3 4, c 3 3, c 2 3, c 2 4, c 1 4, c 1 3, c 1 2, c 2 2, c 3 2, c 4 2, c 4 3, c 4 4, c 4 5, c 5 5, c 5 4, c 5 3, c 5 2, c 5 1, c 5 0, c 4 0, c 4 1, c 3 1, c 3 0, c 2 0, c 2 1, c 1 1, c 1 0]
def loop25 : List Cell := [c 0 0, c 0 1, c 0 2, c 0 3, c 0 4, c 0 5, c 1 5, c 2 5, c 3 5, c 4 5, c 5 5, c 5 4, c 5 3, c 4 3, c 4 4, c 3 4, c 3 3, c 2 3, c 2 4, c 1 4, c 1 3, c 1 2, c 2 2, c 3 2, c 4 2, c 5 2, c 5 1, c 5 0, c 4 0, c 4 1, c 3 1, c 3 0, c 2 0, c 2 1, c 1 1, c 1 0]
def loop26 : List Cell := [c 0 0, c 0 1, c 0 2, c 0 3, c 0 4, c 0 5, c 1 5, c 2 5, c 3 5, c 4 5, c 5 5, c 5 4, c 5 3, c 5 2, c 5 1, c 5 0, c 4 0, c 4 1, c 3 1, c 3 0, c 2 0, c 2 1, c 2 2, c 3 2, c 4 2, c 4 3, c 4 4, c 3 4, c 3 3, c 2 3, c 2 4, c 1 4, c 1 3, c 1 2, c 1 1, c 1 0]
def loop27 : List Cell := [c 0 0, c 0 1, c 0 2, c 0 3, c 0 4, c 0 5, c 1 5, c 2 5, c 3 5, c 4 5, c 5 5, c 5 4, c 5 3, c 5 2, c 5 1, c 5 0, c 4 0, c 4 1, c 4 2, c 4 3, c 4 4, c 3 4, c 3 3, c 2 3, c 2 4, c 1 4, c 1 3, c 1 2, c 2 2, c 3 2, c 3 1, c 3 0, c 2 0, c 2 1, c 1 1, c 1 0]
def loop28 : List Cell := [c 0 0, c 0 1, c 0 2, c 1 2, c 1 1, c 2 1, c 2 2, c 3 2, c 3 1, c 4 1, c 4 2, c 4 3, c 3 3, c 2 3, c 1 3, c 0 3, c 0 4, c 0 5, c 1 5, c 1 4, c 2 4, c 2 5, c 3 5, c 3 4, c 4 4, c 4 5, c 5 5, c 5 4, c 5 3, c 5 2, c 5 1, c 5 0, c 4 0, c 3 0, c 2 0, c 1 0]
def loop29 : List Cell := [c 0 0, c 0 1, c 0 2, c 1 2, c 2 2, c 3 2, c 4 2, c 4 3, c 4 4, c 3 4, c 3 3, c 2 3, c 2 4, c 1 4, c 1 3, c 0 3, c 0 4, c 0 5, c 1 5, c 2 5, c 3 5, c 4 5, c 5 5, c 5 4, c 5 3, c 5 2, c 5 1, c 5 0, c 4 0, c 4 1, c 3 1, c 3 0, c 2 0, c 2 1, c 1 1, c 1 0]
theorem loop0_nodup : loop0.Nodup := by decide
theorem loop0_adj (hlen : loop0.length = 36) : forall i : Fin 35, Adj (loop0.get ⟨i.val, by omega⟩) (loop0.get ⟨i.val + 1, by omega⟩) := by
  decide +revert
def W0 : Walk := walkOfNodup loop0 rfl loop0_nodup (loop0_adj rfl)
theorem W0_sudoku : IsSudoku W0 := by decide
theorem W0_closed : Closed W0 := by decide
theorem W0_cross : crossings W0 = 2 := by decide
theorem loop1_nodup : loop1.Nodup := by decide
theorem loop1_adj (hlen : loop1.length = 36) : forall i : Fin 35, Adj (loop1.get ⟨i.val, by omega⟩) (loop1.get ⟨i.val + 1, by omega⟩) := by
  decide +revert
def W1 : Walk := walkOfNodup loop1 rfl loop1_nodup (loop1_adj rfl)
theorem W1_sudoku : IsSudoku W1 := by decide
theorem W1_closed : Closed W1 := by decide
theorem W1_cross : crossings W1 = 2 := by decide
theorem loop2_nodup : loop2.Nodup := by decide
theorem loop2_adj (hlen : loop2.length = 36) : forall i : Fin 35, Adj (loop2.get ⟨i.val, by omega⟩) (loop2.get ⟨i.val + 1, by omega⟩) := by
  decide +revert
def W2 : Walk := walkOfNodup loop2 rfl loop2_nodup (loop2_adj rfl)
theorem W2_sudoku : IsSudoku W2 := by decide
theorem W2_closed : Closed W2 := by decide
theorem W2_cross : crossings W2 = 2 := by decide
theorem loop3_nodup : loop3.Nodup := by decide
theorem loop3_adj (hlen : loop3.length = 36) : forall i : Fin 35, Adj (loop3.get ⟨i.val, by omega⟩) (loop3.get ⟨i.val + 1, by omega⟩) := by
  decide +revert
def W3 : Walk := walkOfNodup loop3 rfl loop3_nodup (loop3_adj rfl)
theorem W3_sudoku : IsSudoku W3 := by decide
theorem W3_closed : Closed W3 := by decide
theorem W3_cross : crossings W3 = 2 := by decide
theorem loop4_nodup : loop4.Nodup := by decide
theorem loop4_adj (hlen : loop4.length = 36) : forall i : Fin 35, Adj (loop4.get ⟨i.val, by omega⟩) (loop4.get ⟨i.val + 1, by omega⟩) := by
  decide +revert
def W4 : Walk := walkOfNodup loop4 rfl loop4_nodup (loop4_adj rfl)
theorem W4_sudoku : IsSudoku W4 := by decide
theorem W4_closed : Closed W4 := by decide
theorem W4_cross : crossings W4 = 2 := by decide
theorem loop5_nodup : loop5.Nodup := by decide
theorem loop5_adj (hlen : loop5.length = 36) : forall i : Fin 35, Adj (loop5.get ⟨i.val, by omega⟩) (loop5.get ⟨i.val + 1, by omega⟩) := by
  decide +revert
def W5 : Walk := walkOfNodup loop5 rfl loop5_nodup (loop5_adj rfl)
theorem W5_sudoku : IsSudoku W5 := by decide
theorem W5_closed : Closed W5 := by decide
theorem W5_cross : crossings W5 = 2 := by decide
theorem loop6_nodup : loop6.Nodup := by decide
theorem loop6_adj (hlen : loop6.length = 36) : forall i : Fin 35, Adj (loop6.get ⟨i.val, by omega⟩) (loop6.get ⟨i.val + 1, by omega⟩) := by
  decide +revert
def W6 : Walk := walkOfNodup loop6 rfl loop6_nodup (loop6_adj rfl)
theorem W6_sudoku : IsSudoku W6 := by decide
theorem W6_closed : Closed W6 := by decide
theorem W6_cross : crossings W6 = 2 := by decide
theorem loop7_nodup : loop7.Nodup := by decide
theorem loop7_adj (hlen : loop7.length = 36) : forall i : Fin 35, Adj (loop7.get ⟨i.val, by omega⟩) (loop7.get ⟨i.val + 1, by omega⟩) := by
  decide +revert
def W7 : Walk := walkOfNodup loop7 rfl loop7_nodup (loop7_adj rfl)
theorem W7_sudoku : IsSudoku W7 := by decide
theorem W7_closed : Closed W7 := by decide
theorem W7_cross : crossings W7 = 2 := by decide
theorem loop8_nodup : loop8.Nodup := by decide
theorem loop8_adj (hlen : loop8.length = 36) : forall i : Fin 35, Adj (loop8.get ⟨i.val, by omega⟩) (loop8.get ⟨i.val + 1, by omega⟩) := by
  decide +revert
def W8 : Walk := walkOfNodup loop8 rfl loop8_nodup (loop8_adj rfl)
theorem W8_sudoku : IsSudoku W8 := by decide
theorem W8_closed : Closed W8 := by decide
theorem W8_cross : crossings W8 = 2 := by decide
theorem loop9_nodup : loop9.Nodup := by decide
theorem loop9_adj (hlen : loop9.length = 36) : forall i : Fin 35, Adj (loop9.get ⟨i.val, by omega⟩) (loop9.get ⟨i.val + 1, by omega⟩) := by
  decide +revert
def W9 : Walk := walkOfNodup loop9 rfl loop9_nodup (loop9_adj rfl)
theorem W9_sudoku : IsSudoku W9 := by decide
theorem W9_closed : Closed W9 := by decide
theorem W9_cross : crossings W9 = 2 := by decide
theorem loop10_nodup : loop10.Nodup := by decide
theorem loop10_adj (hlen : loop10.length = 36) : forall i : Fin 35, Adj (loop10.get ⟨i.val, by omega⟩) (loop10.get ⟨i.val + 1, by omega⟩) := by
  decide +revert
def W10 : Walk := walkOfNodup loop10 rfl loop10_nodup (loop10_adj rfl)
theorem W10_sudoku : IsSudoku W10 := by decide
theorem W10_closed : Closed W10 := by decide
theorem W10_cross : crossings W10 = 2 := by decide
theorem loop11_nodup : loop11.Nodup := by decide
theorem loop11_adj (hlen : loop11.length = 36) : forall i : Fin 35, Adj (loop11.get ⟨i.val, by omega⟩) (loop11.get ⟨i.val + 1, by omega⟩) := by
  decide +revert
def W11 : Walk := walkOfNodup loop11 rfl loop11_nodup (loop11_adj rfl)
theorem W11_sudoku : IsSudoku W11 := by decide
theorem W11_closed : Closed W11 := by decide
theorem W11_cross : crossings W11 = 2 := by decide
theorem loop12_nodup : loop12.Nodup := by decide
theorem loop12_adj (hlen : loop12.length = 36) : forall i : Fin 35, Adj (loop12.get ⟨i.val, by omega⟩) (loop12.get ⟨i.val + 1, by omega⟩) := by
  decide +revert
def W12 : Walk := walkOfNodup loop12 rfl loop12_nodup (loop12_adj rfl)
theorem W12_sudoku : IsSudoku W12 := by decide
theorem W12_closed : Closed W12 := by decide
theorem W12_cross : crossings W12 = 2 := by decide
theorem loop13_nodup : loop13.Nodup := by decide
theorem loop13_adj (hlen : loop13.length = 36) : forall i : Fin 35, Adj (loop13.get ⟨i.val, by omega⟩) (loop13.get ⟨i.val + 1, by omega⟩) := by
  decide +revert
def W13 : Walk := walkOfNodup loop13 rfl loop13_nodup (loop13_adj rfl)
theorem W13_sudoku : IsSudoku W13 := by decide
theorem W13_closed : Closed W13 := by decide
theorem W13_cross : crossings W13 = 2 := by decide
theorem loop14_nodup : loop14.Nodup := by decide
theorem loop14_adj (hlen : loop14.length = 36) : forall i : Fin 35, Adj (loop14.get ⟨i.val, by omega⟩) (loop14.get ⟨i.val + 1, by omega⟩) := by
  decide +revert
def W14 : Walk := walkOfNodup loop14 rfl loop14_nodup (loop14_adj rfl)
theorem W14_sudoku : IsSudoku W14 := by decide
theorem W14_closed : Closed W14 := by decide
theorem W14_cross : crossings W14 = 2 := by decide
theorem loop15_nodup : loop15.Nodup := by decide
theorem loop15_adj (hlen : loop15.length = 36) : forall i : Fin 35, Adj (loop15.get ⟨i.val, by omega⟩) (loop15.get ⟨i.val + 1, by omega⟩) := by
  decide +revert
def W15 : Walk := walkOfNodup loop15 rfl loop15_nodup (loop15_adj rfl)
theorem W15_sudoku : IsSudoku W15 := by decide
theorem W15_closed : Closed W15 := by decide
theorem W15_cross : crossings W15 = 2 := by decide
theorem loop16_nodup : loop16.Nodup := by decide
theorem loop16_adj (hlen : loop16.length = 36) : forall i : Fin 35, Adj (loop16.get ⟨i.val, by omega⟩) (loop16.get ⟨i.val + 1, by omega⟩) := by
  decide +revert
def W16 : Walk := walkOfNodup loop16 rfl loop16_nodup (loop16_adj rfl)
theorem W16_sudoku : IsSudoku W16 := by decide
theorem W16_closed : Closed W16 := by decide
theorem W16_cross : crossings W16 = 2 := by decide
theorem loop17_nodup : loop17.Nodup := by decide
theorem loop17_adj (hlen : loop17.length = 36) : forall i : Fin 35, Adj (loop17.get ⟨i.val, by omega⟩) (loop17.get ⟨i.val + 1, by omega⟩) := by
  decide +revert
def W17 : Walk := walkOfNodup loop17 rfl loop17_nodup (loop17_adj rfl)
theorem W17_sudoku : IsSudoku W17 := by decide
theorem W17_closed : Closed W17 := by decide
theorem W17_cross : crossings W17 = 2 := by decide
theorem loop18_nodup : loop18.Nodup := by decide
theorem loop18_adj (hlen : loop18.length = 36) : forall i : Fin 35, Adj (loop18.get ⟨i.val, by omega⟩) (loop18.get ⟨i.val + 1, by omega⟩) := by
  decide +revert
def W18 : Walk := walkOfNodup loop18 rfl loop18_nodup (loop18_adj rfl)
theorem W18_sudoku : IsSudoku W18 := by decide
theorem W18_closed : Closed W18 := by decide
theorem W18_cross : crossings W18 = 4 := by decide
theorem loop19_nodup : loop19.Nodup := by decide
theorem loop19_adj (hlen : loop19.length = 36) : forall i : Fin 35, Adj (loop19.get ⟨i.val, by omega⟩) (loop19.get ⟨i.val + 1, by omega⟩) := by
  decide +revert
def W19 : Walk := walkOfNodup loop19 rfl loop19_nodup (loop19_adj rfl)
theorem W19_sudoku : IsSudoku W19 := by decide
theorem W19_closed : Closed W19 := by decide
theorem W19_cross : crossings W19 = 4 := by decide
theorem loop20_nodup : loop20.Nodup := by decide
theorem loop20_adj (hlen : loop20.length = 36) : forall i : Fin 35, Adj (loop20.get ⟨i.val, by omega⟩) (loop20.get ⟨i.val + 1, by omega⟩) := by
  decide +revert
def W20 : Walk := walkOfNodup loop20 rfl loop20_nodup (loop20_adj rfl)
theorem W20_sudoku : IsSudoku W20 := by decide
theorem W20_closed : Closed W20 := by decide
theorem W20_cross : crossings W20 = 4 := by decide
theorem loop21_nodup : loop21.Nodup := by decide
theorem loop21_adj (hlen : loop21.length = 36) : forall i : Fin 35, Adj (loop21.get ⟨i.val, by omega⟩) (loop21.get ⟨i.val + 1, by omega⟩) := by
  decide +revert
def W21 : Walk := walkOfNodup loop21 rfl loop21_nodup (loop21_adj rfl)
theorem W21_sudoku : IsSudoku W21 := by decide
theorem W21_closed : Closed W21 := by decide
theorem W21_cross : crossings W21 = 4 := by decide
theorem loop22_nodup : loop22.Nodup := by decide
theorem loop22_adj (hlen : loop22.length = 36) : forall i : Fin 35, Adj (loop22.get ⟨i.val, by omega⟩) (loop22.get ⟨i.val + 1, by omega⟩) := by
  decide +revert
def W22 : Walk := walkOfNodup loop22 rfl loop22_nodup (loop22_adj rfl)
theorem W22_sudoku : IsSudoku W22 := by decide
theorem W22_closed : Closed W22 := by decide
theorem W22_cross : crossings W22 = 4 := by decide
theorem loop23_nodup : loop23.Nodup := by decide
theorem loop23_adj (hlen : loop23.length = 36) : forall i : Fin 35, Adj (loop23.get ⟨i.val, by omega⟩) (loop23.get ⟨i.val + 1, by omega⟩) := by
  decide +revert
def W23 : Walk := walkOfNodup loop23 rfl loop23_nodup (loop23_adj rfl)
theorem W23_sudoku : IsSudoku W23 := by decide
theorem W23_closed : Closed W23 := by decide
theorem W23_cross : crossings W23 = 4 := by decide
theorem loop24_nodup : loop24.Nodup := by decide
theorem loop24_adj (hlen : loop24.length = 36) : forall i : Fin 35, Adj (loop24.get ⟨i.val, by omega⟩) (loop24.get ⟨i.val + 1, by omega⟩) := by
  decide +revert
def W24 : Walk := walkOfNodup loop24 rfl loop24_nodup (loop24_adj rfl)
theorem W24_sudoku : IsSudoku W24 := by decide
theorem W24_closed : Closed W24 := by decide
theorem W24_cross : crossings W24 = 4 := by decide
theorem loop25_nodup : loop25.Nodup := by decide
theorem loop25_adj (hlen : loop25.length = 36) : forall i : Fin 35, Adj (loop25.get ⟨i.val, by omega⟩) (loop25.get ⟨i.val + 1, by omega⟩) := by
  decide +revert
def W25 : Walk := walkOfNodup loop25 rfl loop25_nodup (loop25_adj rfl)
theorem W25_sudoku : IsSudoku W25 := by decide
theorem W25_closed : Closed W25 := by decide
theorem W25_cross : crossings W25 = 4 := by decide
theorem loop26_nodup : loop26.Nodup := by decide
theorem loop26_adj (hlen : loop26.length = 36) : forall i : Fin 35, Adj (loop26.get ⟨i.val, by omega⟩) (loop26.get ⟨i.val + 1, by omega⟩) := by
  decide +revert
def W26 : Walk := walkOfNodup loop26 rfl loop26_nodup (loop26_adj rfl)
theorem W26_sudoku : IsSudoku W26 := by decide
theorem W26_closed : Closed W26 := by decide
theorem W26_cross : crossings W26 = 4 := by decide
theorem loop27_nodup : loop27.Nodup := by decide
theorem loop27_adj (hlen : loop27.length = 36) : forall i : Fin 35, Adj (loop27.get ⟨i.val, by omega⟩) (loop27.get ⟨i.val + 1, by omega⟩) := by
  decide +revert
def W27 : Walk := walkOfNodup loop27 rfl loop27_nodup (loop27_adj rfl)
theorem W27_sudoku : IsSudoku W27 := by decide
theorem W27_closed : Closed W27 := by decide
theorem W27_cross : crossings W27 = 4 := by decide
theorem loop28_nodup : loop28.Nodup := by decide
theorem loop28_adj (hlen : loop28.length = 36) : forall i : Fin 35, Adj (loop28.get ⟨i.val, by omega⟩) (loop28.get ⟨i.val + 1, by omega⟩) := by
  decide +revert
def W28 : Walk := walkOfNodup loop28 rfl loop28_nodup (loop28_adj rfl)
theorem W28_sudoku : IsSudoku W28 := by decide
theorem W28_closed : Closed W28 := by decide
theorem W28_cross : crossings W28 = 4 := by decide
theorem loop29_nodup : loop29.Nodup := by decide
theorem loop29_adj (hlen : loop29.length = 36) : forall i : Fin 35, Adj (loop29.get ⟨i.val, by omega⟩) (loop29.get ⟨i.val + 1, by omega⟩) := by
  decide +revert
def W29 : Walk := walkOfNodup loop29 rfl loop29_nodup (loop29_adj rfl)
theorem W29_sudoku : IsSudoku W29 := by decide
theorem W29_closed : Closed W29 := by decide
theorem W29_cross : crossings W29 = 4 := by decide
/-! ### The counting split

`allCross` collects the crossing count of each of the thirty loops.  Counting
how many are `2` and how many are `4` is a computation over these thirty
*values*, not a traversal of the walk space.
-/

def allCross : List Nat := [
  crossings W0, crossings W1, crossings W2, crossings W3, crossings W4, crossings W5, crossings W6, crossings W7, crossings W8, crossings W9, crossings W10, crossings W11, crossings W12, crossings W13, crossings W14, crossings W15, crossings W16, crossings W17, crossings W18, crossings W19, crossings W20, crossings W21, crossings W22, crossings W23, crossings W24, crossings W25, crossings W26, crossings W27, crossings W28, crossings W29]

theorem allCross_length : allCross.length = 30 := by decide
theorem N2_eq : (allCross.filter (fun n => n == 2)).length = 18 := by decide
theorem N4_eq : (allCross.filter (fun n => n == 4)).length = 12 := by decide
theorem N2_add_N4 : (allCross.filter (fun n => n == 2)).length
    + (allCross.filter (fun n => n == 4)).length = 30 := by decide

/-! ### Bridging the linear and cyclic crossing counts

`crossings` counts the 35 internal edges only, while
`crossingsCyclic` adds the wrap edge.  For the canonical
representatives chosen here the first and last cell lie in the same half,
so the wrap edge never crosses and the two counts agree.  This is what lets
Theorem 3 (the *cyclic* count is even) be applied to Theorem 4's *linear*
values.
-/

theorem W0_wrap_same_half : halfVal (W0.pos lastIdx) = halfVal (W0.pos firstIdx) := by decide
theorem W1_wrap_same_half : halfVal (W1.pos lastIdx) = halfVal (W1.pos firstIdx) := by decide
theorem W2_wrap_same_half : halfVal (W2.pos lastIdx) = halfVal (W2.pos firstIdx) := by decide
theorem W3_wrap_same_half : halfVal (W3.pos lastIdx) = halfVal (W3.pos firstIdx) := by decide
theorem W4_wrap_same_half : halfVal (W4.pos lastIdx) = halfVal (W4.pos firstIdx) := by decide
theorem W5_wrap_same_half : halfVal (W5.pos lastIdx) = halfVal (W5.pos firstIdx) := by decide
theorem W6_wrap_same_half : halfVal (W6.pos lastIdx) = halfVal (W6.pos firstIdx) := by decide
theorem W7_wrap_same_half : halfVal (W7.pos lastIdx) = halfVal (W7.pos firstIdx) := by decide
theorem W8_wrap_same_half : halfVal (W8.pos lastIdx) = halfVal (W8.pos firstIdx) := by decide
theorem W9_wrap_same_half : halfVal (W9.pos lastIdx) = halfVal (W9.pos firstIdx) := by decide
theorem W10_wrap_same_half : halfVal (W10.pos lastIdx) = halfVal (W10.pos firstIdx) := by decide
theorem W11_wrap_same_half : halfVal (W11.pos lastIdx) = halfVal (W11.pos firstIdx) := by decide
theorem W12_wrap_same_half : halfVal (W12.pos lastIdx) = halfVal (W12.pos firstIdx) := by decide
theorem W13_wrap_same_half : halfVal (W13.pos lastIdx) = halfVal (W13.pos firstIdx) := by decide
theorem W14_wrap_same_half : halfVal (W14.pos lastIdx) = halfVal (W14.pos firstIdx) := by decide
theorem W15_wrap_same_half : halfVal (W15.pos lastIdx) = halfVal (W15.pos firstIdx) := by decide
theorem W16_wrap_same_half : halfVal (W16.pos lastIdx) = halfVal (W16.pos firstIdx) := by decide
theorem W17_wrap_same_half : halfVal (W17.pos lastIdx) = halfVal (W17.pos firstIdx) := by decide
theorem W18_wrap_same_half : halfVal (W18.pos lastIdx) = halfVal (W18.pos firstIdx) := by decide
theorem W19_wrap_same_half : halfVal (W19.pos lastIdx) = halfVal (W19.pos firstIdx) := by decide
theorem W20_wrap_same_half : halfVal (W20.pos lastIdx) = halfVal (W20.pos firstIdx) := by decide
theorem W21_wrap_same_half : halfVal (W21.pos lastIdx) = halfVal (W21.pos firstIdx) := by decide
theorem W22_wrap_same_half : halfVal (W22.pos lastIdx) = halfVal (W22.pos firstIdx) := by decide
theorem W23_wrap_same_half : halfVal (W23.pos lastIdx) = halfVal (W23.pos firstIdx) := by decide
theorem W24_wrap_same_half : halfVal (W24.pos lastIdx) = halfVal (W24.pos firstIdx) := by decide
theorem W25_wrap_same_half : halfVal (W25.pos lastIdx) = halfVal (W25.pos firstIdx) := by decide
theorem W26_wrap_same_half : halfVal (W26.pos lastIdx) = halfVal (W26.pos firstIdx) := by decide
theorem W27_wrap_same_half : halfVal (W27.pos lastIdx) = halfVal (W27.pos firstIdx) := by decide
theorem W28_wrap_same_half : halfVal (W28.pos lastIdx) = halfVal (W28.pos firstIdx) := by decide
theorem W29_wrap_same_half : halfVal (W29.pos lastIdx) = halfVal (W29.pos firstIdx) := by decide

theorem W0_cyclic_eq : crossingsCyclic W0 = crossings W0 := by unfold crossingsCyclic; rw [W0_wrap_same_half]; simp
theorem W1_cyclic_eq : crossingsCyclic W1 = crossings W1 := by unfold crossingsCyclic; rw [W1_wrap_same_half]; simp [crossings]
theorem W2_cyclic_eq : crossingsCyclic W2 = crossings W2 := by unfold crossingsCyclic; rw [W2_wrap_same_half]; simp [crossings]
theorem W3_cyclic_eq : crossingsCyclic W3 = crossings W3 := by unfold crossingsCyclic; rw [W3_wrap_same_half]; simp [crossings]
theorem W4_cyclic_eq : crossingsCyclic W4 = crossings W4 := by unfold crossingsCyclic; rw [W4_wrap_same_half]; simp [crossings]
theorem W5_cyclic_eq : crossingsCyclic W5 = crossings W5 := by unfold crossingsCyclic; rw [W5_wrap_same_half]; simp [crossings]
theorem W6_cyclic_eq : crossingsCyclic W6 = crossings W6 := by unfold crossingsCyclic; rw [W6_wrap_same_half]; simp [crossings]
theorem W7_cyclic_eq : crossingsCyclic W7 = crossings W7 := by unfold crossingsCyclic; rw [W7_wrap_same_half]; simp [crossings]
theorem W8_cyclic_eq : crossingsCyclic W8 = crossings W8 := by unfold crossingsCyclic; rw [W8_wrap_same_half]; simp [crossings]
theorem W9_cyclic_eq : crossingsCyclic W9 = crossings W9 := by unfold crossingsCyclic; rw [W9_wrap_same_half]; simp [crossings]
theorem W10_cyclic_eq : crossingsCyclic W10 = crossings W10 := by unfold crossingsCyclic; rw [W10_wrap_same_half]; simp [crossings]
theorem W11_cyclic_eq : crossingsCyclic W11 = crossings W11 := by unfold crossingsCyclic; rw [W11_wrap_same_half]; simp [crossings]
theorem W12_cyclic_eq : crossingsCyclic W12 = crossings W12 := by unfold crossingsCyclic; rw [W12_wrap_same_half]; simp [crossings]
theorem W13_cyclic_eq : crossingsCyclic W13 = crossings W13 := by unfold crossingsCyclic; rw [W13_wrap_same_half]; simp [crossings]
theorem W14_cyclic_eq : crossingsCyclic W14 = crossings W14 := by unfold crossingsCyclic; rw [W14_wrap_same_half]; simp [crossings]
theorem W15_cyclic_eq : crossingsCyclic W15 = crossings W15 := by unfold crossingsCyclic; rw [W15_wrap_same_half]; simp [crossings]
theorem W16_cyclic_eq : crossingsCyclic W16 = crossings W16 := by unfold crossingsCyclic; rw [W16_wrap_same_half]; simp [crossings]
theorem W17_cyclic_eq : crossingsCyclic W17 = crossings W17 := by unfold crossingsCyclic; rw [W17_wrap_same_half]; simp [crossings]
theorem W18_cyclic_eq : crossingsCyclic W18 = crossings W18 := by unfold crossingsCyclic; rw [W18_wrap_same_half]; simp [crossings]
theorem W19_cyclic_eq : crossingsCyclic W19 = crossings W19 := by unfold crossingsCyclic; rw [W19_wrap_same_half]; simp [crossings]
theorem W20_cyclic_eq : crossingsCyclic W20 = crossings W20 := by unfold crossingsCyclic; rw [W20_wrap_same_half]; simp [crossings]
theorem W21_cyclic_eq : crossingsCyclic W21 = crossings W21 := by unfold crossingsCyclic; rw [W21_wrap_same_half]; simp [crossings]
theorem W22_cyclic_eq : crossingsCyclic W22 = crossings W22 := by unfold crossingsCyclic; rw [W22_wrap_same_half]; simp [crossings]
theorem W23_cyclic_eq : crossingsCyclic W23 = crossings W23 := by unfold crossingsCyclic; rw [W23_wrap_same_half]; simp [crossings]
theorem W24_cyclic_eq : crossingsCyclic W24 = crossings W24 := by unfold crossingsCyclic; rw [W24_wrap_same_half]; simp [crossings]
theorem W25_cyclic_eq : crossingsCyclic W25 = crossings W25 := by unfold crossingsCyclic; rw [W25_wrap_same_half]; simp [crossings]
theorem W26_cyclic_eq : crossingsCyclic W26 = crossings W26 := by unfold crossingsCyclic; rw [W26_wrap_same_half]; simp [crossings]
theorem W27_cyclic_eq : crossingsCyclic W27 = crossings W27 := by unfold crossingsCyclic; rw [W27_wrap_same_half]; simp [crossings]
theorem W28_cyclic_eq : crossingsCyclic W28 = crossings W28 := by unfold crossingsCyclic; rw [W28_wrap_same_half]; simp [crossings]
theorem W29_cyclic_eq : crossingsCyclic W29 = crossings W29 := by unfold crossingsCyclic; rw [W29_wrap_same_half]; simp [crossings]

end Sudoku
