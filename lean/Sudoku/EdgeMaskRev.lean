import Sudoku.EdgeMask
import Sudoku.Orbit
import Sudoku.Ext_Orbit2160

/-!
# Reversal preserves the edge set

`edgeMask_rot` says rotation preserves `edgeMask`; this file adds the mirror
statement for reversal.  Together they show `edgeMask` depends only on the
*undirected* loop, which is what makes the 30 masks a genuine invariant of the
30 loops rather than of the 1080 oriented ones.
-/

namespace Sudoku

theorem pairIdx_comm (a b : Nat) : pairIdx a b = pairIdx b a := by
  simp only [pairIdx, Nat.min_comm, Nat.max_comm]

theorem rotIdx_add (a b : Nat) (i : Fin 36) : rotIdx (a + b) i = rotIdx a (rotIdx b i) := by
  induction a with
  | zero => show rotIdx (0 + b) i = rotIdx 0 (rotIdx b i); rw [Nat.zero_add]; rfl
  | succ n ih =>
    show rotIdx (n + 1 + b) i = rotIdx (n + 1) (rotIdx b i)
    rw [show n + 1 + b = (n + b) + 1 from by omega]
    show rotStep (rotIdx (n + b) i) = rotStep (rotIdx n (rotIdx b i))
    rw [ih]

theorem rotIdx_36 (i : Fin 36) : rotIdx 36 i = i := by
  apply Fin.ext
  rw [rotIdx_val]
  have hi := i.isLt
  omega

theorem cycSucc_predIdx (j : Fin 36) : cycSucc (rotIdx 35 j) = j := by
  rw [cycSucc_eq_rotStep, ← rotIdx_succ (k := 35)]
  rw [show rotStep j = rotIdx 1 j from rfl]
  rw [← rotIdx_add 35 1 j]
  exact rotIdx_36 j

theorem revIdx_cycSucc (i : Fin 36) : revIdx (cycSucc i) = rotIdx 35 (revIdx i) := by
  apply Fin.ext
  rw [revIdx_val, rotIdx_val, revIdx_val]
  unfold cycSucc
  simp only
  have hi := i.isLt
  omega

theorem revIdx_inj : Function.Injective revIdx := by
  intro i j h
  have hv := congrArg Fin.val h
  rw [revIdx_val, revIdx_val] at hv
  apply Fin.ext
  omega

theorem revIdx_surj : Function.Surjective revIdx := by
  intro j
  exact ⟨revIdx j, revIdx_involution j⟩

theorem edgeMask_reverse (w : Walk) : edgeMask (reverseWalk w) = edgeMask w := by
  have hpos : (reverseWalk w).pos = reversePos w := rfl
  unfold edgeMask
  rw [hpos]
  unfold reversePos
  have hstep : ∀ i : Fin 36,
      pairIdx (cellCode (w.pos (revIdx i))) (cellCode (w.pos (revIdx (cycSucc i))))
        = pairIdx (cellCode (w.pos (rotIdx 35 (revIdx i))))
            (cellCode (w.pos (cycSucc (rotIdx 35 (revIdx i))))) := by
    intro i
    rw [revIdx_cycSucc i, cycSucc_predIdx (revIdx i), pairIdx_comm]
  simp only [hstep]
  rw [← List.foldl_map (f := fun i : Fin 36 => rotIdx 35 (revIdx i))
      (g := fun acc (j : Fin 36) =>
        acc ||| (1 <<< pairIdx (cellCode (w.pos j)) (cellCode (w.pos (cycSucc j)))))]
  refine List.Perm.foldl_eq' (perm_map_finRange (fun i : Fin 36 => rotIdx 35 (revIdx i))
    (fun i j h => revIdx_inj (rotIdx_injective 35 h)) ?_) ?_ 0
  · intro j
    obtain ⟨a, ha⟩ := rotIdx_surjective 35 j
    exact ⟨revIdx a, by show rotIdx 35 (revIdx (revIdx a)) = j; rw [revIdx_involution, ha]⟩
  · intro x _ y _ z
    ac_rfl



/-! ## Two rotations of the same loop are distinguishable

`trace` records the 36 visited cells in order, and a rotation moves the whole
list.  Distinct rotation indices give distinct traces because `rotatePos` is
injective on `k < 36` (`rotatePos_inj_on`).
-/

theorem trace_rot_inj (w : Walk) (hc : Closed w) (a b : Nat) (ha : a < 36) (hb : b < 36)
    (h : trace (rotateWalk w hc a) = trace (rotateWalk w hc b)) : a = b := by
  have hpos : ∀ i : Fin 36, rotatePos w a i = rotatePos w b i := by
    intro i
    have hh := (List.map_inj_left).mp h i (List.mem_finRange i)
    simpa [trace, rotateWalk] using hh
  exact rotatePos_inj_on w a b ha hb (funext hpos)

theorem rotTraces_nodup (w : Walk) (hc : Closed w) : (rotTraces w hc).Nodup := by
  unfold rotTraces
  refine List.Pairwise.map _ ?_ (List.nodup_finRange 36)
  intro a b hab heq
  refine hab ?_
  apply Fin.ext
  exact trace_rot_inj w hc a.val b.val a.isLt b.isLt heq

end Sudoku