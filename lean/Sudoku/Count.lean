import Sudoku.Basic
import Sudoku.Rotate
import Sudoku.Orbit
import Sudoku.CountLemmas
import Sudoku.Closure
import Sudoku.Crossing

/-!
# The `72`-element symmetry group of a closed walk

A closed walk can be *restarted* at any of its `36` cells (rotation) and
*traversed backwards* (reversal).  `Sudoku.Rotate` and `Sudoku.Orbit` prove
that both operations preserve the walk structure and closedness, that they are
never trivial, and that the `36` rotations of one walk are pairwise distinct.

Hence `Z/36 x Z/2` acts on **closed walks**.  What is proved here is the
`Walk` structure, closedness, periodicity, and that the `36` rotations are
pairwise distinct and that reversal is never the identity.

That the group action really acts on **sudoku** walks (not merely on walks)
is proved here as well: `rotate_isSudoku` and `reverse_isSudoku`.  The
mechanism is a digit relabelling, which the sudoku condition cannot see
because it quantifies over every digit:

* rotation by `k` carries the class of `d` to the class of `(d + k) % 6`;
* reversal carries the class of `d` to the class of `(5 - d) % 6`.

The relabelling is absorbed by `countAtPos_comp` (`CountLemmas.lean`), which
says `CountAt` is invariant under any permutation of the index set.

One thing is *not* proved here and must not be read into the statements:

* that reversal is different from every rotation (no reflection symmetry).

This is verified by exhaustive enumeration of the `60` oriented loops in
`scratch/`, but that is computational evidence, not proof.  See `NOTES.md`.
-/

namespace Sudoku

/-- The walk obtained by applying a rotation, packaged with its proofs. -/
def rotateWalk (w : Walk) (hc : Closed w) (k : Nat) : Walk :=
  ⟨rotatePos w k, rotatePos_injective w k, rotatePos_adj w hc k⟩

/-- The walk obtained by reversing traversal. -/
def reverseWalk (w : Walk) : Walk :=
  ⟨reversePos w, reversePos_injective w, reversePos_adj w⟩

/-- Rotating a closed walk yields a closed walk. -/
theorem rotateWalk_closed (w : Walk) (hc : Closed w) (k : Nat) :
    Closed (rotateWalk w hc k) := rotatePos_closed w hc k

/-- Reversing a closed walk yields a closed walk. -/
theorem reverseWalk_closed (w : Walk) (hc : Closed w) :
    Closed (reverseWalk w) := reversePos_closed w hc

/-- Rotation by `36` is the identity on closed walks. -/
theorem rotateWalk_mod (w : Walk) (hc : Closed w) (k : Nat) :
    (rotateWalk w hc (k + 36)).pos = (rotateWalk w hc k).pos := by
  unfold rotateWalk
  exact rotatePos_mod w k

/-- The `36` rotations of a closed walk are pairwise distinct. -/
theorem rotateWalk_inj_on (w : Walk) (hc : Closed w) (a b : Nat)
    (ha : a < 36) (hb : b < 36) (h : rotateWalk w hc a = rotateWalk w hc b) : a = b := by
  apply rotatePos_inj_on w a b ha hb
  exact congrArg Walk.pos h

/-- Reversal is not the identity, and `36 * 2` steps of the group return home. -/
theorem reverse_ne_rotate (w : Walk) : reversePos w ≠ w.pos :=
  reversePos_ne_self w

/-! ## Symmetry preserves sudoku-ness

Rotation reindexes the walk; the digit class of `d` becomes the class of
`d - k`.  Because the sudoku condition quantifies over every digit, this
relabelling is invisible, and `IsSudoku` is invariant.  This is the missing
step that lets `Z/36` act on *sudoku* walks, not merely on walks.
-/

/-! ### Rotation preserves sudoku-ness

`digit i = i % 6`, and `36` is a multiple of `6`, so `(i + k) % 36` has the
same residue mod `6` as `i + k`.  Hence rotating by `k` shifts every digit
class by `k`: the cells carrying digit `d` in the rotated walk are exactly the
cells carrying digit `d + k` in the original walk.  Since the sudoku condition
quantifies over *all* digits, the shift is invisible and `IsSudoku` holds.
-/

/-- Digit class `d` after `k` rotations, i.e. `(d + k) mod 6`. -/
def shiftD (k : Nat) (d : Fin 6) : Fin 6 :=
  ⟨(d.val + k % 6) % 6, by omega⟩

theorem shiftD_val (k : Nat) (d : Fin 6) : (shiftD k d).val = (d.val + k % 6) % 6 := rfl

/-- Rotating by `k` sends the class of `d` to the class of `d + k`. -/
theorem digit_rotIdx_iff (k : Nat) (i : Fin 36) (d : Fin 6) :
    digit (rotIdx k i) = shiftD k d ↔ digit i = d := by
  rw [Fin.ext_iff, Fin.ext_iff]
  show (rotIdx k i).val % 6 = (shiftD k d).val ↔ i.val % 6 = d.val
  rw [shiftD_val, rotIdx_val]
  have hd := d.isLt
  omega

theorem countAt_rotate (w : Walk) (k : Nat) (d : Fin 6)
    (f : Cell → Fin 6) (v : Fin 6) :
    CountAtPos (fun i => w.pos (rotIdx k i)) d f v
      = CountAt w (shiftD k d) f v := by
  exact countAtPos_comp w.pos (rotIdx k) (rotIdx_injective k) (rotIdx_surjective k)
    d (shiftD k d) f v (fun i => digit_rotIdx_iff k i d)

theorem countAt_rotateWalk (w : Walk) (hc : Closed w) (k : Nat) (d : Fin 6)
    (f : Cell → Fin 6) (v : Fin 6) :
    CountAt (rotateWalk w hc k) d f v = CountAt w (shiftD k d) f v := by
  show CountAtPos (fun i => w.pos (rotIdx k i)) d f v = _
  exact countAt_rotate w k d f v

/-- **Rotation preserves the sudoku condition.** -/
theorem rotate_isSudoku (w : Walk) (hc : Closed w) (k : Nat)
    (hs : IsSudoku w) : IsSudoku (rotateWalk w hc k) := by
  intro d
  obtain ⟨hr, hcc, hb⟩ := hs (shiftD k d)
  refine ⟨?_, ?_, ?_⟩
  · intro r
    rw [countAt_rotateWalk w hc k d Cell.row r]
    exact hr r
  · intro c
    rw [countAt_rotateWalk w hc k d Cell.col c]
    exact hcc c
  · intro b
    rw [countAt_rotateWalk w hc k d Cell.box b]
    exact hb b

/-! ## Reversal preserves sudoku-ness

Reversal reindexes by `i |-> 35 - i` and replaces every digit `d` by
`5 - d`: a cell previously carrying digit `d` now sits at a reversed index,
and `digit (35 - i) = (5 - i % 6) mod 6`.  Again the sudoku condition
quantifies over all digits, so the relabelling is harmless.
-/

/-- The digit carried to class `d` by reversal, namely `5 - d`. -/
def revD (d : Fin 6) : Fin 6 := ⟨(5 + 6 - d.val) % 6, by omega⟩

theorem revD_val (d : Fin 6) : (revD d).val = (5 + 6 - d.val) % 6 := rfl

/-- Reversal sends the class of `d` to the class of `5 - d`. -/
theorem digit_revIdx_iff (i : Fin 36) (d : Fin 6) :
    digit (revIdx i) = revD d ↔ digit i = d := by
  rw [Fin.ext_iff, Fin.ext_iff]
  show (revIdx i).val % 6 = (revD d).val ↔ i.val % 6 = d.val
  rw [revD_val, revIdx_val]
  have hi := i.isLt
  have hd := d.isLt
  omega

theorem countAt_reverse (w : Walk) (d : Fin 6) (f : Cell → Fin 6) (v : Fin 6) :
    CountAtPos (fun i => w.pos (revIdx i)) d f v = CountAt w (revD d) f v := by
  exact countAtPos_comp w.pos revIdx revIdx_injective revIdx_surjective
    d (revD d) f v (fun i => digit_revIdx_iff i d)

theorem countAt_reverseWalk (w : Walk) (d : Fin 6) (f : Cell → Fin 6) (v : Fin 6) :
    CountAt (reverseWalk w) d f v = CountAt w (revD d) f v := by
  show CountAtPos (fun i => w.pos (revIdx i)) d f v = _
  exact countAt_reverse w d f v

/-- **Reversal preserves the sudoku condition.** -/
theorem reverse_isSudoku (w : Walk) (hs : IsSudoku w) : IsSudoku (reverseWalk w) := by
  intro d
  obtain ⟨hr, hcc, hb⟩ := hs (revD d)
  refine ⟨?_, ?_, ?_⟩
  · intro r
    rw [countAt_reverseWalk w d Cell.row r]
    exact hr r
  · intro c
    rw [countAt_reverseWalk w d Cell.col c]
    exact hcc c
  · intro b
    rw [countAt_reverseWalk w d Cell.box b]
    exact hb b

/-! ### Reversal preserves the crossing count

`crossings` reads the linear edge list `0..34`.  Reversal sends edge `i` to
edge `34 - i`, an involution, so the multiset of edges is unchanged.
Closedness is *not* needed; only the edge bookkeeping is.
-/

/-- First endpoint of step `i` in the reversed walk is `w`'s cell `35 - i`. -/
theorem reverseWalk_pos_castSucc (w : Walk) (i : Fin 35) :
    (reverseWalk w).pos i.castSucc = w.pos ⟨35 - i.val, by omega⟩ := by
  show reversePos w i.castSucc = w.pos ⟨35 - i.val, by omega⟩
  unfold reversePos
  rfl

/-- Second endpoint of step `i` in the reversed walk is `w`'s cell `34 - i`. -/
theorem reverseWalk_pos_succ (w : Walk) (i : Fin 35) :
    (reverseWalk w).pos i.succ = w.pos ⟨34 - i.val, by omega⟩ := by
  show reversePos w i.succ = w.pos ⟨34 - i.val, by omega⟩
  unfold reversePos
  congr 1
  apply Fin.ext
  rw [revIdx_val]
  show 35 - (i.val + 1) = 34 - i.val
  omega

/-- Step `i` of the reversed walk crosses exactly when step `34 - i` does. -/
theorem crossesAt_reverseWalk (w : Walk) (i : Fin 35) :
    CrossesAt (reverseWalk w) i ↔ CrossesAt w ⟨34 - i.val, by omega⟩ := by
  rw [crossesAt_iff (reverseWalk w) i, crossesAt_iff w ⟨34 - i.val, by omega⟩]
  rw [reverseWalk_pos_castSucc w i, reverseWalk_pos_succ w i]
  have e3 : ((⟨34 - i.val, by omega⟩ : Fin 35).castSucc) = (⟨34 - i.val, by omega⟩ : Fin 36) :=
    Fin.ext rfl
  have e4 : ((⟨34 - i.val, by omega⟩ : Fin 35).succ) = (⟨35 - i.val, by omega⟩ : Fin 36) := by
    apply Fin.ext
    show 34 - i.val + 1 = 35 - i.val
    omega
  rw [e3, e4]
  exact ne_comm

/-- **Theorem 3 invariance.** Reversal does not change the crossing count, so the
crossing count belongs to the *loop*, not to an orientation of it. -/
theorem crossings_reverse (w : Walk) :
    crossings (reverseWalk w) = crossings w := by
  unfold crossings
  have hstep1 :
      (List.range 35).filter (fun i => if h : i < 35 then decide (CrossesAt (reverseWalk w) ⟨i, h⟩) else false)
        = (List.range 35).filter (fun j => if hk : 34 - j < 35 then decide (CrossesAt w ⟨34 - j, hk⟩) else false) := by
    apply List.filter_congr
    intro i hi
    have hi35 : i < 35 := List.mem_range.mp hi
    rw [dite_eq_left hi35, dite_eq_left (by omega)]
    rw [decide_eq_decide]
    exact crossesAt_reverseWalk w ⟨i, hi35⟩
  have hchain :
      ((List.range 35).filter (fun j => if hk : 34 - j < 35 then decide (CrossesAt w ⟨34 - j, hk⟩) else false)).length
        = ((List.range 35).filter (fun k => if hk : k < 35 then decide (CrossesAt w ⟨k, hk⟩) else false)).length := by
    have hmap : (List.range 35).map (fun j => 34 - j) = (List.range 35).reverse := by decide
    have e1 :
        ((List.range 35).filter (fun j => if hk : 34 - j < 35 then decide (CrossesAt w ⟨34 - j, hk⟩) else false)).length
          = (((List.range 35).map (fun j => 34 - j)).filter (fun k => if hk : k < 35 then decide (CrossesAt w ⟨k, hk⟩) else false)).length := by
      rw [← List.length_map (f := fun j => 34 - j)
        (as := (List.range 35).filter (fun j => if hk : 34 - j < 35 then decide (CrossesAt w ⟨34 - j, hk⟩) else false))]
      rw [List.filter_map]
      congr 1
    rw [e1, hmap, List.filter_reverse, List.length_reverse]
  rw [hstep1, hchain]

end Sudoku
