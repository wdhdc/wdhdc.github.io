import Sudoku.Defs
import Sudoku.Basic
import Sudoku.Closure
import Sudoku.ClassMatrix
import Sudoku.StepMove
import Sudoku.Ext_ClassInj

/-! ## Rows hold exactly six cells

`rowCells w r` is the sub-list of step indices whose cell lies in row `r`.
Two bounds meet: at most six, because the column numbers inside a row are
pairwise distinct and there are only six columns; at least six, because each
of the six digit classes is surjective onto the rows (`six_le_card_rows`) and
distinct digits force distinct indices (`class_row_inj`).  The same argument
works for columns and boxes by symmetry of the definitions.
-/

namespace Sudoku
def rowCells (w : Walk) (r : Fin 6) : List (Fin 36) :=
  (List.finRange 36).filter (fun i => decide (Cell.row (w.pos i) = r))
theorem rowCells_iff (w : Walk) (r : Fin 6) (i : Fin 36) :
    i ∈ rowCells w r ↔ Cell.row (w.pos i) = r := by
  unfold rowCells
  rw [List.mem_filter]
  exact ⟨fun h => of_decide_eq_true h.2, fun h => ⟨List.mem_finRange i, by simp [h]⟩⟩
theorem rowCells_le_six (w : Walk) (r : Fin 6) : (rowCells w r).length ≤ 6 := by
  have hnd : (rowCells w r).Nodup := List.Nodup.sublist List.filter_sublist (List.nodup_finRange 36)
  have hnd_map : ((rowCells w r).map (fun i => Cell.col (w.pos i))).Nodup := by
    apply nodup_map_of_inj_on
    · exact hnd
    · intro a ha c hc heq
      have hra : Cell.row (w.pos a) = r := (rowCells_iff w r a).mp ha
      have hrc : Cell.row (w.pos c) = r := (rowCells_iff w r c).mp hc
      exact w.inj (Prod.ext (hra.trans hrc.symm) heq)
  have h6 : ((rowCells w r).map (fun i => Cell.col (w.pos i))).length ≤ 6 := by
    have hsub : (rowCells w r).map (fun i => Cell.col (w.pos i)) ⊆ List.finRange 6 :=
      fun x _ => List.mem_finRange x
    have := List.Nodup.length_le_of_subset hnd_map hsub
    rwa [List.length_finRange] at this
  rwa [List.length_map] at h6
/-- The digit map on one row is injective, so a row holds as many cells as digits. -/
theorem rowCells_digit_inj (w : Walk) (h : IsRowCol w) (r : Fin 6) :
    ∀ a : Fin 36, a ∈ rowCells w r → ∀ b : Fin 36, b ∈ rowCells w r →
      digit a = digit b → a = b := by
  intro a ha b hb hd
  have hra : Cell.row (w.pos a) = r := (rowCells_iff w r a).mp ha
  have hrb : Cell.row (w.pos b) = r := (rowCells_iff w r b).mp hb
  exact class_row_inj w h (digit a) rfl hd.symm (hra.trans hrb.symm)
/-- Every digit appears in the row (each class is surjective onto rows). -/
theorem rowCells_has_each_digit (w : Walk) (h : IsRowCol w) (r : Fin 6) (d : Fin 6) :
    ∃ i : Fin 36, i ∈ rowCells w r ∧ digit i = d := by
  obtain ⟨i, hd, hr⟩ := six_le_card_rows w h d r
  exact ⟨i, (rowCells_iff w r i).mpr hr, hd⟩
/-- The digit map out of one row is injective. -/
theorem rowCells_digit_map_inj (w : Walk) (h : IsRowCol w) (r : Fin 6) :
    ∀ a : Fin 36, a ∈ rowCells w r → ∀ b : Fin 36, b ∈ rowCells w r →
      digit a = digit b → a = b := rowCells_digit_inj w h r
/-- Exactly six cells per row. -/
theorem rowCells_six (w : Walk) (h : IsRowCol w) (r : Fin 6) : (rowCells w r).length = 6 := by
  have hle := rowCells_le_six w r
  have hndr : (rowCells w r).Nodup := List.Nodup.sublist List.filter_sublist (List.nodup_finRange 36)
  have hnd : ((rowCells w r).map digit).Nodup :=
    nodup_map_of_inj_on digit hndr (rowCells_digit_map_inj w h r)
  have hsurj : ∀ d : Fin 6, d ∈ (rowCells w r).map digit := by
    intro d
    obtain ⟨i, hi, hd⟩ := rowCells_has_each_digit w h r d
    exact List.mem_map.mpr ⟨i, hi, hd⟩
  have hlen : ((rowCells w r).map digit).length ≤ 6 := by
    have hsub : (rowCells w r).map digit ⊆ List.finRange 6 := fun x _ => List.mem_finRange x
    have := List.Nodup.length_le_of_subset hnd hsub
    rwa [List.length_finRange] at this
  rw [List.length_map] at hlen
  have hge : 6 ≤ ((rowCells w r).map digit).length := by
    have hsub : List.finRange 6 ⊆ (rowCells w r).map digit :=
      fun d _ => hsurj d
    have := List.Nodup.length_le_of_subset (List.nodup_finRange 6) hsub
    rwa [List.length_finRange] at this
  rw [List.length_map] at hge
  omega

/-! ### The column mirror

Everything above transcribes verbatim with `Cell.row`/`Cell.col` swapped and
`class_row_inj` replaced by `class_col_inj`.  Both bundles also hold for the
2x3 boxes, but the boxes are not needed for closure: rows plus columns alone
already give it.
-/

def colCells (w : Walk) (c : Fin 6) : List (Fin 36) :=
  (List.finRange 36).filter (fun i => decide (Cell.col (w.pos i) = c))
theorem colCells_iff (w : Walk) (c : Fin 6) (i : Fin 36) :
    i ∈ colCells w c ↔ Cell.col (w.pos i) = c := by
  unfold colCells
  rw [List.mem_filter]
  exact ⟨fun h => of_decide_eq_true h.2, fun h => ⟨List.mem_finRange i, by simp [h]⟩⟩
theorem colCells_le_six (w : Walk) (c : Fin 6) : (colCells w c).length ≤ 6 := by
  have hnd : (colCells w c).Nodup :=
    List.Nodup.sublist List.filter_sublist (List.nodup_finRange 36)
  have hnd_map : ((colCells w c).map (fun i => Cell.row (w.pos i))).Nodup := by
    apply nodup_map_of_inj_on
    · exact hnd
    · intro a ha b hb heq
      have hca : Cell.col (w.pos a) = c := (colCells_iff w c a).mp ha
      have hcb : Cell.col (w.pos b) = c := (colCells_iff w c b).mp hb
      exact w.inj (Prod.ext heq (hca.trans hcb.symm))
  have h6 : ((colCells w c).map (fun i => Cell.row (w.pos i))).length ≤ 6 := by
    have hsub : (colCells w c).map (fun i => Cell.row (w.pos i)) ⊆ List.finRange 6 :=
      fun x _ => List.mem_finRange x
    have := List.Nodup.length_le_of_subset hnd_map hsub
    rwa [List.length_finRange] at this
  rwa [List.length_map] at h6
theorem colCells_has_each_digit (w : Walk) (h : IsRowCol w) (c : Fin 6) (d : Fin 6) :
    ∃ i : Fin 36, i ∈ colCells w c ∧ digit i = d := by
  obtain ⟨i, hd, hc⟩ := six_le_card_cols w h d c
  exact ⟨i, (colCells_iff w c i).mpr hc, hd⟩
theorem colCells_digit_inj (w : Walk) (h : IsRowCol w) (c : Fin 6) :
    ∀ a : Fin 36, a ∈ colCells w c → ∀ b : Fin 36, b ∈ colCells w c →
      digit a = digit b → a = b := by
  intro a ha b hb hd
  have hca : Cell.col (w.pos a) = c := (colCells_iff w c a).mp ha
  have hcb : Cell.col (w.pos b) = c := (colCells_iff w c b).mp hb
  exact class_col_inj w h (digit a) rfl hd.symm (hca.trans hcb.symm)
theorem colCells_six (w : Walk) (h : IsRowCol w) (c : Fin 6) : (colCells w c).length = 6 := by
  have hle := colCells_le_six w c
  have hndr : (colCells w c).Nodup :=
    List.Nodup.sublist List.filter_sublist (List.nodup_finRange 36)
  have hnd : ((colCells w c).map digit).Nodup :=
    nodup_map_of_inj_on digit hndr (colCells_digit_inj w h c)
  have hsurj : ∀ d : Fin 6, d ∈ (colCells w c).map digit := by
    intro d
    obtain ⟨i, hi, hd⟩ := colCells_has_each_digit w h c d
    exact List.mem_map.mpr ⟨i, hi, hd⟩
  have hge : 6 ≤ ((colCells w c).map digit).length := by
    have hsub : List.finRange 6 ⊆ (colCells w c).map digit := fun d _ => hsurj d
    have := List.Nodup.length_le_of_subset (List.nodup_finRange 6) hsub
    rwa [List.length_finRange] at this
  rw [List.length_map] at hge
  omega


/-! ### The board and the visit map

`allCells` is the fixed 36-element list of cells in row-major order.  Since
`w.pos` is injective and both lists have 36 entries, its image is everything:
every cell is visited exactly once.  Note the proof is by cardinality, not by
running through the 36 cases.
-/

def allCells : List Cell :=
  (List.finRange 36).map (fun k : Fin 36 =>
    ((⟨k.val / 6, by omega⟩ : Fin 6), (⟨k.val % 6, by omega⟩ : Fin 6)))
theorem allCells_nodup : allCells.Nodup := by
  unfold allCells
  apply nodup_map_of_inj_on
  · exact List.nodup_finRange 36
  · intro a _ b _ heq
    have h1 : a.val / 6 = b.val / 6 := congrArg (fun x : Cell => x.1.val) heq
    have h2 : a.val % 6 = b.val % 6 := congrArg (fun x : Cell => x.2.val) heq
    have ha := a.isLt
    have hb := b.isLt
    apply Fin.ext
    omega
theorem allCells_length : allCells.length = 36 := by
  unfold allCells
  rw [List.length_map, List.length_finRange]
theorem allCells_mem (r c : Fin 6) : (r, c) ∈ allCells := by
  unfold allCells
  refine List.mem_map.mpr ⟨⟨6 * r.val + c.val, by have := r.isLt; have := c.isLt; omega⟩, List.mem_finRange _, ?_⟩
  have hr := r.isLt
  have hc := c.isLt
  have e1 : (6 * r.val + c.val) / 6 = r.val := by omega
  have e2 : (6 * r.val + c.val) % 6 = c.val := by omega
  simp only [e1, e2]
theorem pos_mem_allCells (w : Walk) (i : Fin 36) : w.pos i ∈ allCells := by
  unfold allCells
  have hr := (w.pos i).1.isLt
  have hc := (w.pos i).2.isLt
  refine List.mem_map.mpr ⟨?_, List.mem_finRange _, ?_⟩
  · exact ⟨6 * (w.pos i).1.val + (w.pos i).2.val, by omega⟩
  · have e1 : (6 * (w.pos i).1.val + (w.pos i).2.val) / 6 = (w.pos i).1.val := by omega
    have e2 : (6 * (w.pos i).1.val + (w.pos i).2.val) % 6 = (w.pos i).2.val := by omega
    simp only [e1, e2]
theorem allCells_mem_pos (w : Walk) (x : Cell) : ∃ i : Fin 36, w.pos i = x := by
  have himg_nodup : ((List.finRange 36).map (fun i : Fin 36 => w.pos i)).Nodup := by
    apply nodup_map_of_inj_on
    · exact List.nodup_finRange 36
    · intro a _ b _ heq
      exact w.inj heq
  have himg_len : ((List.finRange 36).map (fun i : Fin 36 => w.pos i)).length = 36 := by
    rw [List.length_map, List.length_finRange]
  by_cases hx : x ∈ (List.finRange 36).map (fun i : Fin 36 => w.pos i)
  · obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
    exact ⟨i, hi⟩
  · have hsub : (List.finRange 36).map (fun i : Fin 36 => w.pos i) ⊆ allCells.erase x := by
      intro c hc
      have hc_all : c ∈ allCells := by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
        exact pos_mem_allCells w i
      have hc_ne : c ≠ x := by
        intro heq
        exact hx (heq ▸ hc)
      exact (List.mem_erase_of_ne hc_ne).mpr hc_all
    have hle := List.Nodup.length_le_of_subset himg_nodup hsub
    have herase : (allCells.erase x).length = 35 := by
      rw [List.length_erase_of_mem (allCells_mem x.1 x.2), allCells_length]
    rw [himg_len, herase] at hle
    omega

end Sudoku
