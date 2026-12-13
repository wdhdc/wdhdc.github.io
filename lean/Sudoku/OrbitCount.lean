import Sudoku.EdgeMask
import Sudoku.Ext_Orbit2160
import Sudoku.Count

/-!
# The 2160 oriented loops, counted without enumerating them

`Data30` supplies 30 undirected loops.  Each has 36 rotations (forward) and 36
rotations of its reversal (backward).  The two families are described here as
flat lists so that the counting statements can be *stated* cheaply; the
proofs are meant to be derived, not decided.

* `loopTraces`  : 30 * 36 = 1080 forward traces.
* `reflTraces`  : 30 * 36 = 1080 backward traces.
* `reflFree`    : for each loop, its reversal is not one of its own rotations.

The last item is the only computational input, and it ranges over the 30 loops
and their 36 rotation indices -- never over the 2160 walks.
-/

namespace Sudoku

/-- The edge masks of the 30 loops, in the order of `Data30`. -/
def edgeMasks : List Nat :=
  [edgeMask W0,
   edgeMask W1,
   edgeMask W2,
   edgeMask W3,
   edgeMask W4,
   edgeMask W5,
   edgeMask W6,
   edgeMask W7,
   edgeMask W8,
   edgeMask W9,
   edgeMask W10,
   edgeMask W11,
   edgeMask W12,
   edgeMask W13,
   edgeMask W14,
   edgeMask W15,
   edgeMask W16,
   edgeMask W17,
   edgeMask W18,
   edgeMask W19,
   edgeMask W20,
   edgeMask W21,
   edgeMask W22,
   edgeMask W23,
   edgeMask W24,
   edgeMask W25,
   edgeMask W26,
   edgeMask W27,
   edgeMask W28,
   edgeMask W29]

/-- The 1080 forward traces: the 36 rotations of each of the 30 loops. -/
def loopTraces : List (List Cell) :=
  rotTraces W0 W0_closed ++
  rotTraces W1 W1_closed ++
  rotTraces W2 W2_closed ++
  rotTraces W3 W3_closed ++
  rotTraces W4 W4_closed ++
  rotTraces W5 W5_closed ++
  rotTraces W6 W6_closed ++
  rotTraces W7 W7_closed ++
  rotTraces W8 W8_closed ++
  rotTraces W9 W9_closed ++
  rotTraces W10 W10_closed ++
  rotTraces W11 W11_closed ++
  rotTraces W12 W12_closed ++
  rotTraces W13 W13_closed ++
  rotTraces W14 W14_closed ++
  rotTraces W15 W15_closed ++
  rotTraces W16 W16_closed ++
  rotTraces W17 W17_closed ++
  rotTraces W18 W18_closed ++
  rotTraces W19 W19_closed ++
  rotTraces W20 W20_closed ++
  rotTraces W21 W21_closed ++
  rotTraces W22 W22_closed ++
  rotTraces W23 W23_closed ++
  rotTraces W24 W24_closed ++
  rotTraces W25 W25_closed ++
  rotTraces W26 W26_closed ++
  rotTraces W27 W27_closed ++
  rotTraces W28 W28_closed ++
  rotTraces W29 W29_closed

/-- The 1080 backward traces: the 36 rotations of each loop's reversal. -/
def reflTraces : List (List Cell) :=
  (List.finRange 36).map (fun k : Fin 36 => trace (reverseWalk (rotateWalk W0 W0_closed k.val))) ++
  (List.finRange 36).map (fun k : Fin 36 => trace (reverseWalk (rotateWalk W1 W1_closed k.val))) ++
  (List.finRange 36).map (fun k : Fin 36 => trace (reverseWalk (rotateWalk W2 W2_closed k.val))) ++
  (List.finRange 36).map (fun k : Fin 36 => trace (reverseWalk (rotateWalk W3 W3_closed k.val))) ++
  (List.finRange 36).map (fun k : Fin 36 => trace (reverseWalk (rotateWalk W4 W4_closed k.val))) ++
  (List.finRange 36).map (fun k : Fin 36 => trace (reverseWalk (rotateWalk W5 W5_closed k.val))) ++
  (List.finRange 36).map (fun k : Fin 36 => trace (reverseWalk (rotateWalk W6 W6_closed k.val))) ++
  (List.finRange 36).map (fun k : Fin 36 => trace (reverseWalk (rotateWalk W7 W7_closed k.val))) ++
  (List.finRange 36).map (fun k : Fin 36 => trace (reverseWalk (rotateWalk W8 W8_closed k.val))) ++
  (List.finRange 36).map (fun k : Fin 36 => trace (reverseWalk (rotateWalk W9 W9_closed k.val))) ++
  (List.finRange 36).map (fun k : Fin 36 => trace (reverseWalk (rotateWalk W10 W10_closed k.val))) ++
  (List.finRange 36).map (fun k : Fin 36 => trace (reverseWalk (rotateWalk W11 W11_closed k.val))) ++
  (List.finRange 36).map (fun k : Fin 36 => trace (reverseWalk (rotateWalk W12 W12_closed k.val))) ++
  (List.finRange 36).map (fun k : Fin 36 => trace (reverseWalk (rotateWalk W13 W13_closed k.val))) ++
  (List.finRange 36).map (fun k : Fin 36 => trace (reverseWalk (rotateWalk W14 W14_closed k.val))) ++
  (List.finRange 36).map (fun k : Fin 36 => trace (reverseWalk (rotateWalk W15 W15_closed k.val))) ++
  (List.finRange 36).map (fun k : Fin 36 => trace (reverseWalk (rotateWalk W16 W16_closed k.val))) ++
  (List.finRange 36).map (fun k : Fin 36 => trace (reverseWalk (rotateWalk W17 W17_closed k.val))) ++
  (List.finRange 36).map (fun k : Fin 36 => trace (reverseWalk (rotateWalk W18 W18_closed k.val))) ++
  (List.finRange 36).map (fun k : Fin 36 => trace (reverseWalk (rotateWalk W19 W19_closed k.val))) ++
  (List.finRange 36).map (fun k : Fin 36 => trace (reverseWalk (rotateWalk W20 W20_closed k.val))) ++
  (List.finRange 36).map (fun k : Fin 36 => trace (reverseWalk (rotateWalk W21 W21_closed k.val))) ++
  (List.finRange 36).map (fun k : Fin 36 => trace (reverseWalk (rotateWalk W22 W22_closed k.val))) ++
  (List.finRange 36).map (fun k : Fin 36 => trace (reverseWalk (rotateWalk W23 W23_closed k.val))) ++
  (List.finRange 36).map (fun k : Fin 36 => trace (reverseWalk (rotateWalk W24 W24_closed k.val))) ++
  (List.finRange 36).map (fun k : Fin 36 => trace (reverseWalk (rotateWalk W25 W25_closed k.val))) ++
  (List.finRange 36).map (fun k : Fin 36 => trace (reverseWalk (rotateWalk W26 W26_closed k.val))) ++
  (List.finRange 36).map (fun k : Fin 36 => trace (reverseWalk (rotateWalk W27 W27_closed k.val))) ++
  (List.finRange 36).map (fun k : Fin 36 => trace (reverseWalk (rotateWalk W28 W28_closed k.val))) ++
  (List.finRange 36).map (fun k : Fin 36 => trace (reverseWalk (rotateWalk W29 W29_closed k.val)))

/-- No loop equals a rotation of its own reversal. -/
def reflFree : Bool :=
  ([(rotTraces W0 W0_closed).all (fun t => !(t == trace (reverseWalk W0))),
    (rotTraces W1 W1_closed).all (fun t => !(t == trace (reverseWalk W1))),
    (rotTraces W2 W2_closed).all (fun t => !(t == trace (reverseWalk W2))),
    (rotTraces W3 W3_closed).all (fun t => !(t == trace (reverseWalk W3))),
    (rotTraces W4 W4_closed).all (fun t => !(t == trace (reverseWalk W4))),
    (rotTraces W5 W5_closed).all (fun t => !(t == trace (reverseWalk W5))),
    (rotTraces W6 W6_closed).all (fun t => !(t == trace (reverseWalk W6))),
    (rotTraces W7 W7_closed).all (fun t => !(t == trace (reverseWalk W7))),
    (rotTraces W8 W8_closed).all (fun t => !(t == trace (reverseWalk W8))),
    (rotTraces W9 W9_closed).all (fun t => !(t == trace (reverseWalk W9))),
    (rotTraces W10 W10_closed).all (fun t => !(t == trace (reverseWalk W10))),
    (rotTraces W11 W11_closed).all (fun t => !(t == trace (reverseWalk W11))),
    (rotTraces W12 W12_closed).all (fun t => !(t == trace (reverseWalk W12))),
    (rotTraces W13 W13_closed).all (fun t => !(t == trace (reverseWalk W13))),
    (rotTraces W14 W14_closed).all (fun t => !(t == trace (reverseWalk W14))),
    (rotTraces W15 W15_closed).all (fun t => !(t == trace (reverseWalk W15))),
    (rotTraces W16 W16_closed).all (fun t => !(t == trace (reverseWalk W16))),
    (rotTraces W17 W17_closed).all (fun t => !(t == trace (reverseWalk W17))),
    (rotTraces W18 W18_closed).all (fun t => !(t == trace (reverseWalk W18))),
    (rotTraces W19 W19_closed).all (fun t => !(t == trace (reverseWalk W19))),
    (rotTraces W20 W20_closed).all (fun t => !(t == trace (reverseWalk W20))),
    (rotTraces W21 W21_closed).all (fun t => !(t == trace (reverseWalk W21))),
    (rotTraces W22 W22_closed).all (fun t => !(t == trace (reverseWalk W22))),
    (rotTraces W23 W23_closed).all (fun t => !(t == trace (reverseWalk W23))),
    (rotTraces W24 W24_closed).all (fun t => !(t == trace (reverseWalk W24))),
    (rotTraces W25 W25_closed).all (fun t => !(t == trace (reverseWalk W25))),
    (rotTraces W26 W26_closed).all (fun t => !(t == trace (reverseWalk W26))),
    (rotTraces W27 W27_closed).all (fun t => !(t == trace (reverseWalk W27))),
    (rotTraces W28 W28_closed).all (fun t => !(t == trace (reverseWalk W28))),
    (rotTraces W29 W29_closed).all (fun t => !(t == trace (reverseWalk W29)))]).all id


/-! ## Counting the orbit

`reflFree` is the single computational input: for each of the 30 loops, no
rotation of the loop reproduces its reversal.  It ranges over 30 loops times 36
rotation indices, never over the 2160 walks.
-/

set_option maxRecDepth 20000 in
/-- The 30 edge masks are pairwise distinct: the 30 loops really are 30 loops. -/
theorem edgeMasks_nodup : edgeMasks.Nodup := by decide

/-- One loop contributes 36 ordered traces, one per rotation. -/
theorem rotTraces_length (w : Walk) (hc : Closed w) : (rotTraces w hc).length = 36 := by
  unfold rotTraces
  rw [List.length_map, List.length_finRange]

/-- The forward family has `30 * 36 = 1080` traces. -/
theorem loopTraces_length : loopTraces.length = 1080 := by
  simp [loopTraces, rotTraces_length, List.length_append]

/-- The backward family has `30 * 36 = 1080` traces. -/
theorem reflTraces_length : reflTraces.length = 1080 := by
  simp [reflTraces, List.length_append, List.length_map, List.length_finRange]

/-- Forward plus backward: `2160` oriented walks. -/
theorem orbit_total : (loopTraces ++ reflTraces).length = 2160 := by
  rw [List.length_append, loopTraces_length, reflTraces_length]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
/-- No loop is invariant under reversal: for each of the 30 loops, none of its
36 rotations reproduces its own reversal.  This ranges over 30 loops times 36
rotation indices, never over the 2160 walks. -/
theorem reflFree_true : reflFree = true := by decide

/-- Walks with the same trace use the same edges. -/
theorem trace_det_edgeMask {u v : Walk} (h : trace u = trace v) :
    edgeMask u = edgeMask v := by
  have hpos : ∀ i : Fin 36, u.pos i = v.pos i := by
    intro i
    exact (List.map_inj_left).mp h i (List.mem_finRange i)
  unfold edgeMask
  simp only [hpos]

end Sudoku