import Sudoku.OrbitDistinct
import Sudoku.OrbitCount

namespace Sudoku

theorem rotIdx_36_mul (q : Nat) (i : Fin 36) : rotIdx (36 * q) i = i := by
  induction q with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, rotIdx_add, rotIdx_36, ih]

theorem rotIdx_add_36_mul (m q : Nat) (i : Fin 36) : rotIdx (m + 36 * q) i = rotIdx m i := by
  rw [rotIdx_add, rotIdx_36_mul]

theorem rotIdx_mod (k : Nat) (i : Fin 36) : rotIdx k i = rotIdx (k % 36) i := by
  apply Fin.ext
  rw [rotIdx_val, rotIdx_val, Nat.add_mod, Nat.mod_eq_of_lt i.isLt]

theorem rotIdxInv_eq (k : Nat) (j : Fin 36) : rotIdxInv k j = rotIdx (36 - k % 36) j := by
  apply Fin.ext
  rw [rotIdxInv_val, rotIdx_val]

theorem thirtyfive_sq (b : Nat) : 35 * (35 * b) = b + 36 * (34 * b) := by omega

theorem revIdx_rotIdx (b : Nat) (i : Fin 36) :
    revIdx (rotIdx b i) = rotIdx (35 * b) (revIdx i) := by
  induction b with
  | zero => rfl
  | succ n ih =>
    show revIdx (rotStep (rotIdx n i)) = rotIdx (35 * (n + 1)) (revIdx i)
    rw [← cycSucc_eq_rotStep, revIdx_cycSucc, ih]
    rw [← rotIdx_add, show 35 + 35 * n = 35 * (n + 1) from by omega]

theorem finrev_eq_revIdx (i : Fin 36) : Fin.rev i = revIdx i := by
  apply Fin.ext
  rw [Fin.val_rev, revIdx_val]
  omega

theorem trace_reverseWalk (w : Walk) : trace (reverseWalk w) = (trace w).reverse := by
  unfold trace reverseWalk
  rw [← List.map_reverse, List.finRange_reverse, List.map_map]
  apply List.map_congr_left
  intro i _
  show w.pos (revIdx i) = w.pos (Fin.rev i)
  rw [finrev_eq_revIdx]

def CycEq (x y : Walk) : Prop := ∃ k : Nat, ∀ i : Fin 36, x.pos i = y.pos (rotIdx k i)

theorem cycEq_refl (x : Walk) : CycEq x x := ⟨0, fun _ => rfl⟩

theorem cycEq_symm {x y : Walk} (h : CycEq x y) : CycEq y x := by
  obtain ⟨k, hk⟩ := h
  refine ⟨36 - k % 36, fun j => ?_⟩
  rw [← rotIdxInv_eq k j]
  have h1 := hk (rotIdxInv k j)
  rw [h1, rotIdx_left]

theorem cycEq_trans {x y z : Walk} (h1 : CycEq x y) (h2 : CycEq y z) : CycEq x z := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨m, hm⟩ := h2
  refine ⟨m + k, fun i => ?_⟩
  rw [hk i, hm (rotIdx k i), rotIdx_add]

theorem cycEq_of_trace_eq {x y : Walk} (h : trace x = trace y) : CycEq x y := by
  refine ⟨0, fun i => ?_⟩
  exact (List.map_inj_left).mp h i (List.mem_finRange i)

theorem cycEq_rot_self (w : Walk) (hc : Closed w) (a : Nat) :
    CycEq w (rotateWalk w hc a) := by
  refine ⟨36 - a % 36, fun i => ?_⟩
  show w.pos i = w.pos (rotIdx a (rotIdx (36 - a % 36) i))
  rw [← rotIdxInv_eq a i, rotIdx_left]

theorem cycEq_rev_rot (w : Walk) (hc : Closed w) (b : Nat) :
    CycEq (reverseWalk (rotateWalk w hc b)) (reverseWalk w) := by
  refine ⟨35 * b, fun i => ?_⟩
  show w.pos (rotIdx b (revIdx i)) = w.pos (revIdx (rotIdx (35 * b) i))
  rw [revIdx_rotIdx, thirtyfive_sq, rotIdx_add_36_mul]

theorem exists_rot_trace_of_cycEq_rev (w : Walk) (hc : Closed w)
    (h : CycEq w (reverseWalk w)) :
    ∃ k : Fin 36, trace (reverseWalk w) = trace (rotateWalk w hc k.val) := by
  obtain ⟨s, hs⟩ := h
  have hkey : ∀ j : Fin 36, w.pos (revIdx j) = w.pos (rotIdx (35 * s) j) := by
    intro j
    have h1 := hs (revIdx j)
    have h2 : (reverseWalk w).pos (rotIdx s (revIdx j)) = w.pos (rotIdx (35 * s) j) := by
      show w.pos (revIdx (rotIdx s (revIdx j))) = w.pos (rotIdx (35 * s) j)
      rw [revIdx_rotIdx, revIdx_involution]
    rw [h1, h2]
  refine ⟨⟨(35 * s) % 36, Nat.mod_lt _ (by decide)⟩, ?_⟩
  unfold trace
  apply List.map_congr_left
  intro i _
  show w.pos (revIdx i) = w.pos (rotIdx ((35 * s) % 36) i)
  rw [← rotIdx_mod]
  exact hkey i

theorem cycEq_self_rev_false_of_reflBlock {x : {w : Walk // Closed w}}
    (h : ∀ k : Fin 36, trace (reverseWalk x.1) ≠ trace (rotateWalk x.1 x.2 k.val)) :
    ¬ CycEq x.1 (reverseWalk x.1) := by
  intro hc
  obtain ⟨k, hk⟩ := exists_rot_trace_of_cycEq_rev x.1 x.2 hc
  exact h k hk

end Sudoku