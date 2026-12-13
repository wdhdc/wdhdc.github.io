import Sudoku.Defs

/-!
# Basic structural lemmas
-/

namespace Sudoku

/-- Checkerboard colour of a cell. -/
def parity (x : Cell) : Fin 2 := ⟨(x.1.val + x.2.val) % 2, by omega⟩

theorem parity_adj {a b : Cell} (h : Adj a b) : parity a ≠ parity b := by
  have ha1 := a.1.isLt
  have ha2 := a.2.isLt
  have hb1 := b.1.isLt
  have hb2 := b.2.isLt
  unfold Adj at h
  rintro heq
  have hv : (a.1.val + a.2.val) % 2 = (b.1.val + b.2.val) % 2 := by
    have hh := congrArg Fin.val heq
    simpa [parity] using hh
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hv1 : a.1.val = b.1.val := congrArg Fin.val h1
    rcases h2 with h | h <;> omega
  · have hv2 : a.2.val = b.2.val := congrArg Fin.val h1
    rcases h2 with h | h <;> omega

theorem parity_alt (w : Walk) (i : Fin 35) :
    parity (w.pos i.castSucc) ≠ parity (w.pos i.succ) :=
  parity_adj (w.adj i)

theorem adj_ne {a b : Cell} (h : Adj a b) : a ≠ b := by
  intro heq
  subst heq
  exact adj_irrefl a h

theorem fin2_other (a b : Fin 2) (h : a ≠ b) : b.val = (a.val + 1) % 2 := by
  have ha := a.isLt
  have hb := b.isLt
  have hne : a.val ≠ b.val := fun hv => h (Fin.ext hv)
  omega

/-- One step flips parity. -/
theorem parity_succ (w : Walk) (k : Nat) (hk : k + 1 < 36) :
    (parity (w.pos ⟨k + 1, hk⟩)).val
      = ((parity (w.pos ⟨k, by omega⟩)).val + 1) % 2 := by
  have hstep : Adj (w.pos (⟨k, by omega⟩ : Fin 35).castSucc)
      (w.pos (⟨k, by omega⟩ : Fin 35).succ) := w.adj ⟨k, by omega⟩
  have hcast : ((⟨k, by omega⟩ : Fin 35).castSucc : Fin 36) = ⟨k, by omega⟩ := rfl
  have hsucc : ((⟨k, by omega⟩ : Fin 35).succ : Fin 36) = ⟨k + 1, hk⟩ := rfl
  rw [hcast, hsucc] at hstep
  exact fin2_other _ _ (parity_adj hstep)

/-- Parity along the walk is forced by the starting cell and the step index. -/
theorem parity_step_go (w : Walk) : ∀ n : Nat, ∀ (h : n < 36),
    (parity (w.pos ⟨n, h⟩)).val = ((parity (w.pos 0)).val + n) % 2 := by
  intro n
  induction n with
  | zero =>
    intro h
    have h0 : (⟨0, h⟩ : Fin 36) = 0 := Fin.ext rfl
    rw [h0]
    have hv := (parity (w.pos 0)).isLt
    omega
  | succ k ih =>
    intro hk
    have hprev : k < 36 := by omega
    have hs := parity_succ w k hk
    have hih := ih hprev
    rw [hs, hih]
    omega

theorem parity_step (w : Walk) (i : Fin 36) :
    (parity (w.pos i)).val = ((parity (w.pos 0)).val + i.val) % 2 :=
  parity_step_go w i.val i.isLt

theorem digit_add_six (i : Fin 36) (h : i.val + 6 < 36) :
    digit ⟨i.val + 6, h⟩ = digit i := by
  unfold digit
  apply Fin.ext
  simp

theorem parity_add_six (w : Walk) (i : Fin 36) (h : i.val + 6 < 36) :
    parity (w.pos ⟨i.val + 6, h⟩) = parity (w.pos i) := by
  apply Fin.ext
  rw [parity_step]
  have hv := (parity (w.pos i)).isLt
  have := parity_step w i
  simp
  omega

end Sudoku