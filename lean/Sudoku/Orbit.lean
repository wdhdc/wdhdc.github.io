import Sudoku.Rotate

/-!
# Reversal and the 72-fold action

A closed walk can be started anywhere (rotation) and traversed in either
direction (reversal).  This file formalises both actions and proves that they
produce closed walks again.
-/

namespace Sudoku

/-- Index reversal: `i |-> 35 - i`. -/
def revIdx (i : Fin 36) : Fin 36 := ⟨35 - i.val, by omega⟩

theorem revIdx_val (i : Fin 36) : (revIdx i).val = 35 - i.val := rfl

theorem revIdx_involution (i : Fin 36) : revIdx (revIdx i) = i := by
  apply Fin.ext
  rw [revIdx_val, revIdx_val]
  have := i.isLt
  omega

theorem revIdx_injective : Function.Injective revIdx := by
  intro i j h
  have := congrArg revIdx h
  rwa [revIdx_involution, revIdx_involution] at this

theorem revIdx_surjective : Function.Surjective revIdx := by
  intro i
  exact ⟨revIdx i, revIdx_involution i⟩

/-- Reverse the order of a walk. -/
def reversePos (w : Walk) : Fin 36 → Cell := fun i => w.pos (revIdx i)

theorem reversePos_injective (w : Walk) : Function.Injective (reversePos w) := by
  intro i j h
  unfold reversePos at h
  exact revIdx_injective (w.inj h)

theorem reversePos_adj (w : Walk) (i : Fin 35) :
    Adj (reversePos w i.castSucc) (reversePos w i.succ) := by
  unfold reversePos
  have h1 : revIdx i.castSucc = (⟨35 - i.val, by omega⟩ : Fin 36) := by
    apply Fin.ext
    rw [revIdx_val]
    rfl
  have h2 : revIdx i.succ = (⟨34 - i.val, by omega⟩ : Fin 36) := by
    apply Fin.ext
    rw [revIdx_val]
    show 35 - (i.val + 1) = 34 - i.val
    omega
  rw [h1, h2]
  have e1 : (⟨34 - i.val, by omega⟩ : Fin 36)
      = (⟨34 - i.val, by omega⟩ : Fin 35).castSucc := by
    apply Fin.ext
    rfl
  have e2 : (⟨35 - i.val, by omega⟩ : Fin 36)
      = (⟨34 - i.val, by omega⟩ : Fin 35).succ := by
    apply Fin.ext
    show 35 - i.val = 34 - i.val + 1
    omega
  rw [e1, e2]
  exact adj_symm (w.adj (⟨34 - i.val, by omega⟩ : Fin 35))

theorem reversePos_closed (w : Walk) (hc : Closed w) :
    Closed (⟨reversePos w, reversePos_injective w, reversePos_adj w⟩ : Walk) := by
  unfold Closed
  show Adj (w.pos (revIdx firstIdx)) (w.pos (revIdx lastIdx))
  have e1 : revIdx firstIdx = lastIdx := by apply Fin.ext; rfl
  have e2 : revIdx lastIdx = firstIdx := by apply Fin.ext; rfl
  rw [e1, e2]
  exact adj_symm hc
/-- Rotation by `36` is the identity. -/
theorem rotatePos_mod (w : Walk) (k : Nat) : rotatePos w (k + 36) = rotatePos w k := by
  funext i
  unfold rotatePos
  apply congrArg w.pos
  apply Fin.ext
  rw [rotIdx_val, rotIdx_val]
  omega

/-- Rotations compose additively. -/
theorem rotatePos_add (w : Walk) (hc : Closed w) (a b : Nat) :
    rotatePos w (a + b) = rotatePos ⟨rotatePos w a, rotatePos_injective w a,
      rotatePos_adj w hc a⟩ b := by
  funext i
  unfold rotatePos
  apply congrArg w.pos
  apply Fin.ext
  rw [rotIdx_val, rotIdx_val, rotIdx_val]
  omega

/-- The `36` rotations of a walk are pairwise distinct: a rotation that fixes a
single cell is trivial, because `w.pos` is injective. -/
theorem rotatePos_inj_on (w : Walk) (a b : Nat) (ha : a < 36) (hb : b < 36)
    (h : rotatePos w a = rotatePos w b) : a = b := by
  have h0 : rotIdx a firstIdx = rotIdx b firstIdx := by
    have := congrFun h firstIdx
    unfold rotatePos at this
    exact w.inj this
  have hv := congrArg Fin.val h0
  show a = b
  have h1 := hv
  rw [rotIdx_val, rotIdx_val] at h1
  omega

/-- Reversal is an involution on *index positions*. -/
theorem reversePos_involutive (w : Walk) :
    (fun i => reversePos w (revIdx i)) = w.pos := by
  funext i
  unfold reversePos
  rw [revIdx_involution]

/-- Reversal genuinely changes the walk. -/
theorem reversePos_ne_self (w : Walk) : reversePos w ≠ w.pos := by
  intro h
  have h0 : revIdx firstIdx = firstIdx := by
    have := congrFun h firstIdx
    unfold reversePos at this
    exact w.inj this
  have hv := congrArg Fin.val h0
  rw [revIdx_val] at hv
  simp only [firstIdx, Fin.val_mk] at hv
  omega

end Sudoku
