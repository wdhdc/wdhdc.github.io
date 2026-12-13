import Sudoku.Defs
import Sudoku.Closure

/-!
# 任务 1：同一数字类在行/列上是单射

由 `CountAt ... = 1`（每行每列恰一格）推出：同一数字 `d` 的两个格子若同行，
则必是同一格；同列同理。即每个数字类的 6 格构成一个置换矩阵。
-/

namespace Sudoku

/-- 计数为 1 时，类内任意两个落在同一目标线上的格子相同。 -/
theorem eq_of_countAt_one {w : Walk} {d : Fin 6} {f : Cell → Fin 6} {v : Fin 6}
    (h : CountAt w d f v = 1) {i j : Fin 36}
    (hi : digit i = d) (hfi : f (w.pos i) = v)
    (hj : digit j = d) (hfj : f (w.pos j) = v) : i = j := by
  unfold CountAt at h
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h
  have hi_mem : i ∈ ((List.finRange 36).filter
      (fun k => decide (digit k = d) && decide (f (w.pos k) = v))) := by
    refine List.mem_filter.mpr ⟨List.mem_finRange i, ?_⟩
    simp [hi, hfi]
  have hj_mem : j ∈ ((List.finRange 36).filter
      (fun k => decide (digit k = d) && decide (f (w.pos k) = v))) := by
    refine List.mem_filter.mpr ⟨List.mem_finRange j, ?_⟩
    simp [hj, hfj]
  rw [ha] at hi_mem hj_mem
  have hia : i = a := List.mem_singleton.mp hi_mem
  have hja : j = a := List.mem_singleton.mp hj_mem
  rw [hia, hja]

/-- 同一数字类的两格若在同行，则必是同一格。 -/
theorem class_row_inj (w : Walk) (h : IsRowCol w) (d : Fin 6) {i j : Fin 36}
    (hi : digit i = d) (hj : digit j = d)
    (hr : Cell.row (w.pos i) = Cell.row (w.pos j)) : i = j := by
  exact eq_of_countAt_one (h.1 d (Cell.row (w.pos i))) hi rfl hj hr.symm

/-- 同一数字类的两格若在同列，则必是同一格。 -/
theorem class_col_inj (w : Walk) (h : IsRowCol w) (d : Fin 6) {i j : Fin 36}
    (hi : digit i = d) (hj : digit j = d)
    (hc : Cell.col (w.pos i) = Cell.col (w.pos j)) : i = j := by
  exact eq_of_countAt_one (h.2 d (Cell.col (w.pos i))) hi rfl hj hc.symm

end Sudoku
