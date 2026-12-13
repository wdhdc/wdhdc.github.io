import Sudoku.Defs
import Sudoku.Closure
import Sudoku.Rotate
import Sudoku.Orbit
import Sudoku.Count
import Sudoku.Data30

/-!
# TASK 4, step A -- the 36 rotations of each of the 30 loops are pairwise distinct

`trace w` is the list of the 36 cells a walk visits.  For each loop
`W0` ... `W29` of `Data30.lean` we collect its 36 rotated traces and check
with `decide` that no two of them agree.  A rotation that fixes the trace
fixes the walk (`trace` determines `pos`, since `trace = map pos` on an
injective list), hence such a pair of traces can only agree when the
rotation indices agree.

This is 30 loops x 36 rotations = 1080 fixed objects, built from the
30 concrete loops already validated in `Data30.lean`.  No walk space is
searched; each `decide` compares 36 lists of 36 cells inside one loop.
-/

namespace Sudoku

/-- The trace of a walk: the list of the 36 cells it visits. -/
def trace (w : Walk) : List Cell := (List.finRange 36).map w.pos

/-- The 36 ordered traces of one loop, one per rotation. -/
def rotTraces (w : Walk) (hc : Closed w) : List (List Cell) :=
  (List.finRange 36).map (fun k : Fin 36 => trace (rotateWalk w hc k.val))

/-- The 36 rotations of loop `0` have pairwise distinct traces. -/
theorem rot0_nodup :
    (rotTraces W0 W0_closed).Nodup := by decide

/-- The 36 rotations of loop `1` have pairwise distinct traces. -/
theorem rot1_nodup :
    (rotTraces W1 W1_closed).Nodup := by decide

/-- The 36 rotations of loop `2` have pairwise distinct traces. -/
theorem rot2_nodup :
    (rotTraces W2 W2_closed).Nodup := by decide

/-- The 36 rotations of loop `3` have pairwise distinct traces. -/
theorem rot3_nodup :
    (rotTraces W3 W3_closed).Nodup := by decide

/-- The 36 rotations of loop `4` have pairwise distinct traces. -/
theorem rot4_nodup :
    (rotTraces W4 W4_closed).Nodup := by decide

/-- The 36 rotations of loop `5` have pairwise distinct traces. -/
theorem rot5_nodup :
    (rotTraces W5 W5_closed).Nodup := by decide

/-- The 36 rotations of loop `6` have pairwise distinct traces. -/
theorem rot6_nodup :
    (rotTraces W6 W6_closed).Nodup := by decide

/-- The 36 rotations of loop `7` have pairwise distinct traces. -/
theorem rot7_nodup :
    (rotTraces W7 W7_closed).Nodup := by decide

/-- The 36 rotations of loop `8` have pairwise distinct traces. -/
theorem rot8_nodup :
    (rotTraces W8 W8_closed).Nodup := by decide

/-- The 36 rotations of loop `9` have pairwise distinct traces. -/
theorem rot9_nodup :
    (rotTraces W9 W9_closed).Nodup := by decide

/-- The 36 rotations of loop `10` have pairwise distinct traces. -/
theorem rot10_nodup :
    (rotTraces W10 W10_closed).Nodup := by decide

/-- The 36 rotations of loop `11` have pairwise distinct traces. -/
theorem rot11_nodup :
    (rotTraces W11 W11_closed).Nodup := by decide

/-- The 36 rotations of loop `12` have pairwise distinct traces. -/
theorem rot12_nodup :
    (rotTraces W12 W12_closed).Nodup := by decide

/-- The 36 rotations of loop `13` have pairwise distinct traces. -/
theorem rot13_nodup :
    (rotTraces W13 W13_closed).Nodup := by decide

/-- The 36 rotations of loop `14` have pairwise distinct traces. -/
theorem rot14_nodup :
    (rotTraces W14 W14_closed).Nodup := by decide

/-- The 36 rotations of loop `15` have pairwise distinct traces. -/
theorem rot15_nodup :
    (rotTraces W15 W15_closed).Nodup := by decide

/-- The 36 rotations of loop `16` have pairwise distinct traces. -/
theorem rot16_nodup :
    (rotTraces W16 W16_closed).Nodup := by decide

/-- The 36 rotations of loop `17` have pairwise distinct traces. -/
theorem rot17_nodup :
    (rotTraces W17 W17_closed).Nodup := by decide

/-- The 36 rotations of loop `18` have pairwise distinct traces. -/
theorem rot18_nodup :
    (rotTraces W18 W18_closed).Nodup := by decide

/-- The 36 rotations of loop `19` have pairwise distinct traces. -/
theorem rot19_nodup :
    (rotTraces W19 W19_closed).Nodup := by decide

/-- The 36 rotations of loop `20` have pairwise distinct traces. -/
theorem rot20_nodup :
    (rotTraces W20 W20_closed).Nodup := by decide

/-- The 36 rotations of loop `21` have pairwise distinct traces. -/
theorem rot21_nodup :
    (rotTraces W21 W21_closed).Nodup := by decide

/-- The 36 rotations of loop `22` have pairwise distinct traces. -/
theorem rot22_nodup :
    (rotTraces W22 W22_closed).Nodup := by decide

/-- The 36 rotations of loop `23` have pairwise distinct traces. -/
theorem rot23_nodup :
    (rotTraces W23 W23_closed).Nodup := by decide

/-- The 36 rotations of loop `24` have pairwise distinct traces. -/
theorem rot24_nodup :
    (rotTraces W24 W24_closed).Nodup := by decide

/-- The 36 rotations of loop `25` have pairwise distinct traces. -/
theorem rot25_nodup :
    (rotTraces W25 W25_closed).Nodup := by decide

/-- The 36 rotations of loop `26` have pairwise distinct traces. -/
theorem rot26_nodup :
    (rotTraces W26 W26_closed).Nodup := by decide

/-- The 36 rotations of loop `27` have pairwise distinct traces. -/
theorem rot27_nodup :
    (rotTraces W27 W27_closed).Nodup := by decide

/-- The 36 rotations of loop `28` have pairwise distinct traces. -/
theorem rot28_nodup :
    (rotTraces W28 W28_closed).Nodup := by decide

/-- The 36 rotations of loop `29` have pairwise distinct traces. -/
theorem rot29_nodup :
    (rotTraces W29 W29_closed).Nodup := by decide

end Sudoku
