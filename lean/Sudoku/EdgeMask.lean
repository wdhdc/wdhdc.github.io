import Sudoku.Defs
import Sudoku.Count
import Sudoku.Rotate
import Sudoku.CountLemmas

/-!
# The edge-set invariant of a sudoku loop

`edgeMask w` is the set of the 36 grid edges used by the loop `w`, encoded as a
bit mask over the 36 * 36 ordered cell pairs.  It is the right invariant for
separating loops:

* `edgeMask_rot` : it is invariant under rotation, since a rotation walks the
  same edges in a different order;
* `edgeMasks` in `OrbitCount` shows the 30 loops have pairwise different masks.

The visited *cell* set is useless here: every sudoku loop visits all 36 cells,
so all of them share the cell mask `2^36 - 1`.
-/

namespace Sudoku

/-- The successor of an index, cyclically in `Fin 36`. -/
def cycSucc (i : Fin 36) : Fin 36 := ⟨(i.val + 1) % 36, Nat.mod_lt _ (by decide)⟩

/-- The cell `(r, c)` as a number in `[0, 36)`. -/
def cellCode (c : Cell) : Nat := c.1.val * 6 + c.2.val

/-- The unordered pair `{a, b}` of cell codes as a number in `[0, 36 * 36)`. -/
def pairIdx (a b : Nat) : Nat := Nat.min a b * 36 + Nat.max a b

/-- The set of grid edges used by a loop, as a bit mask over cell pairs. -/
def edgeMask (w : Walk) : Nat :=
  (List.finRange 36).foldl
    (fun acc i => acc ||| (1 <<< pairIdx (cellCode (w.pos i)) (cellCode (w.pos (cycSucc i))))) 0

/-- The loop `w` uses the unordered cell pair `{a, b}` as one of its edges. -/
def UsesEdge (w : Walk) (a b : Cell) : Prop :=
  ∃ i : Fin 36,
    (w.pos i = a ∧ w.pos (cycSucc i) = b) ∨ (w.pos i = b ∧ w.pos (cycSucc i) = a)

theorem cycSucc_eq_rotStep (i : Fin 36) : cycSucc i = rotStep i := by
  apply Fin.ext
  rw [rotStep_val]
  rfl

/-- Rotation commutes with taking the cyclic successor. -/
theorem cycSucc_rotIdx (k : Nat) (i : Fin 36) : rotIdx k (cycSucc i) = cycSucc (rotIdx k i) := by
  rw [cycSucc_eq_rotStep, cycSucc_eq_rotStep (rotIdx k i)]
  apply Fin.ext
  rw [rotIdx_val, rotStep_val, rotStep_val, rotIdx_val]
  omega

/-- **Rotation invariance.** A rotation of a loop uses exactly the same edges. -/
theorem edgeMask_rot (w : Walk) (hc : Closed w) (k : Nat) :
    edgeMask (rotateWalk w hc k) = edgeMask w := by
  have hpos : (rotateWalk w hc k).pos = rotatePos w k := rfl
  unfold edgeMask
  rw [hpos]
  unfold rotatePos
  simp only [cycSucc_rotIdx]
  rw [← List.foldl_map (f := rotIdx k)
      (g := fun acc (j : Fin 36) =>
        acc ||| (1 <<< pairIdx (cellCode (w.pos j)) (cellCode (w.pos (cycSucc j)))))]
  exact List.Perm.foldl_eq' (perm_map_finRange (rotIdx k) (rotIdx_injective k) (rotIdx_surjective k))
    (by intro x _ y _ z; ac_rfl) 0

end Sudoku