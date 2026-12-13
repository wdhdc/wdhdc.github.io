import Sudoku.Defs
import Sudoku.Basic
import Sudoku.CountLemmas

/-!
# The cyclic rotation action on sudoku walks

A closed sudoku walk is a cyclic object: rotating the starting point keeps
adjacency, closure, injectivity, and (after relabelling the digit classes
`j ↦ (j + k) % 6`) the sudoku condition itself.

The orbit has exactly 36 elements, so the 2160 closed sudoku walks group into
`2160 / 36 = 60` rotation classes; reversal acts on those, and finally
`2160 = 30 * 72` with `72 = 36 * 2`.
-/

namespace Sudoku

def rotStep (i : Fin 36) : Fin 36 := ⟨(i.val + 1) % 36, Nat.mod_lt _ (by decide)⟩

theorem rotStep_val (i : Fin 36) : (rotStep i).val = (i.val + 1) % 36 := rfl

def rotIdx : Nat → Fin 36 → Fin 36
  | 0, i => i
  | n + 1, i => rotStep (rotIdx n i)

theorem rotIdx_val (k : Nat) (i : Fin 36) : (rotIdx k i).val = (i.val + k) % 36 := by
  induction k with
  | zero => show i.val = (i.val + 0) % 36; omega
  | succ n ih =>
    show ((rotIdx n i).val + 1) % 36 = (i.val + (n + 1)) % 36
    rw [ih]; omega

theorem castSucc_fin (i : Fin 35) : (i.castSucc : Fin 36) = (⟨i.val, by omega⟩ : Fin 36) := by
  apply Fin.ext
  rfl

theorem succ_eq_rotStep (i : Fin 35) : (i.succ : Fin 36) = rotStep (⟨i.val, by omega⟩ : Fin 36) := by
  apply Fin.ext
  rw [rotStep_val]
  show i.val + 1 = (i.val + 1) % 36
  omega

theorem rotIdx_succ (k : Nat) (i : Fin 36) : rotIdx k (rotStep i) = rotStep (rotIdx k i) := by
  apply Fin.ext
  rw [rotIdx_val, rotStep_val, rotStep_val, rotIdx_val]
  omega

theorem rotIdx_step (k : Nat) (i : Fin 35) :
    rotIdx k i.succ = rotStep (rotIdx k i.castSucc) := by
  rw [succ_eq_rotStep, castSucc_fin, rotIdx_succ]

def rotIdxInv (k : Nat) (j : Fin 36) : Fin 36 :=
  ⟨(j.val + (36 - k % 36)) % 36, Nat.mod_lt _ (by decide)⟩

theorem rotIdxInv_val (k : Nat) (j : Fin 36) :
    (rotIdxInv k j).val = (j.val + (36 - k % 36)) % 36 := rfl

theorem rotIdx_left (k : Nat) (j : Fin 36) : rotIdx k (rotIdxInv k j) = j := by
  apply Fin.ext
  rw [rotIdx_val, rotIdxInv_val]
  have hj := j.isLt
  omega

theorem rotIdx_right (k : Nat) (i : Fin 36) : rotIdxInv k (rotIdx k i) = i := by
  apply Fin.ext
  rw [rotIdxInv_val, rotIdx_val]
  have hi := i.isLt
  omega

theorem rotIdx_injective (k : Nat) : Function.Injective (rotIdx k) := by
  intro i j h
  have := congrArg (rotIdxInv k) h
  rwa [rotIdx_right, rotIdx_right] at this

theorem rotIdx_surjective (k : Nat) : Function.Surjective (rotIdx k) :=
  fun j => ⟨rotIdxInv k j, rotIdx_left k j⟩

/-- For a closed walk every cell is adjacent to the cell one step later. -/
theorem adj_rotStep {w : Walk} (hc : Closed w) (a : Fin 36) :
    Adj (w.pos a) (w.pos (rotStep a)) := by
  have ha := a.isLt
  by_cases h : a.val + 1 = 36
  · have hstep : rotStep a = firstIdx := by
      apply Fin.ext
      rw [rotStep_val]
      show (a.val + 1) % 36 = 0
      omega
    have halast : a = lastIdx := by
      apply Fin.ext
      show a.val = 35
      omega
    rw [hstep, halast]
    exact adj_symm hc
  · have hlt : a.val + 1 < 36 := by omega
    have hstep : rotStep a = ⟨a.val + 1, hlt⟩ := by
      apply Fin.ext
      rw [rotStep_val]
      show (a.val + 1) % 36 = a.val + 1
      omega
    rw [hstep]
    have hcast : (⟨a.val, by omega⟩ : Fin 35).castSucc = a := by
      apply Fin.ext
      rfl
    have := w.adj (⟨a.val, by omega⟩ : Fin 35)
    rwa [hcast] at this

/-- Rotation of the position map. -/
def rotatePos (w : Walk) (k : Nat) : Fin 36 → Cell := fun i => w.pos (rotIdx k i)

theorem rotatePos_injective (w : Walk) (k : Nat) : Function.Injective (rotatePos w k) := by
  intro i j h
  unfold rotatePos at h
  exact rotIdx_injective k (w.inj h)

theorem rotatePos_adj (w : Walk) (hc : Closed w) (k : Nat) (i : Fin 35) :
    Adj (rotatePos w k i.castSucc) (rotatePos w k i.succ) := by
  unfold rotatePos
  rw [rotIdx_step]
  exact adj_rotStep hc _

/-- `rotIdx k 0` is the successor of `rotIdx k 35`, cyclically. -/
theorem rotIdx_zero_eq_step_last (k : Nat) :
    rotIdx k firstIdx = rotStep (rotIdx k lastIdx) := by
  apply Fin.ext
  rw [rotIdx_val, rotStep_val, rotIdx_val]
  show (0 + k) % 36 = ((35 + k) % 36 + 1) % 36
  omega

theorem rotatePos_closed (w : Walk) (hc : Closed w) (k : Nat) :
    Closed (⟨rotatePos w k, rotatePos_injective w k, rotatePos_adj w hc k⟩ : Walk) := by
  unfold Closed
  show Adj (rotatePos w k firstIdx) (rotatePos w k lastIdx)
  unfold rotatePos
  rw [rotIdx_zero_eq_step_last]
  exact adj_symm (adj_rotStep hc (rotIdx k lastIdx))

end Sudoku