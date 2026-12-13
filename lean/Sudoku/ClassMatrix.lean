import Sudoku.Defs
import Sudoku.Closure
import Sudoku.CountLemmas
import Sudoku.Ext_ClassInj

/-! ## Every digit class is a permutation matrix

`classIdx d` is the list of the six step-indices at which digit `d` is filled.
Because the row and column constraints hold, the rows occupied by these six
cells are pairwise distinct -- and likewise the columns.  A 6x6 array with one
marked cell per row and per column is exactly a permutation matrix, so each
digit class *is* one.  This is the structural fact Theorem 1 is built on.

Note `nodup_map_of_inj_on`: core Lean has no `List.Nodup.map`, and a *global*
injectivity hypothesis cannot be used here because `class_row_inj` only speaks
about two indices that are both already in the class.  The restricted form is
proved by induction.
-/

namespace Sudoku
def classIdx (d : Fin 6) : List (Fin 36) :=
  (List.finRange 36).filter (fun i => decide (digit i = d))
theorem classIdx_mem {d : Fin 6} {i : Fin 36} :
    i ∈ classIdx d ↔ digit i = d := by
  unfold classIdx
  rw [List.mem_filter]
  constructor
  · rintro ⟨_, h2⟩
    simpa using h2
  · intro h
    exact ⟨List.mem_finRange i, by simp [h]⟩
theorem classIdx_length (d : Fin 6) : (classIdx d).length = 6 := sixSteps d
theorem classIdx_nodup (d : Fin 6) : (classIdx d).Nodup :=
  (List.nodup_finRange 36).filter _
theorem nodup_map_of_inj_on {α β : Type} (f : α → β)
    {l : List α} (h : l.Nodup)
    (hf : ∀ a, a ∈ l → ∀ b, b ∈ l → f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x t ih =>
    rw [List.nodup_cons] at h
    obtain ⟨hx, ht⟩ := h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih ht (fun a ha b hb => hf a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
    intro hmem
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
    have hxb : x = b := hf x (List.mem_cons_self) b (List.mem_cons_of_mem _ hb) hfb.symm
    exact hx (hxb ▸ hb)
theorem classRows_nodup (w : Walk) (h : IsRowCol w) (d : Fin 6) :
    ((classIdx d).map (fun i => Cell.row (w.pos i))).Nodup := by
  refine nodup_map_of_inj_on (fun i => Cell.row (w.pos i)) (classIdx_nodup d) ?_
  intro i hi j hj heq
  exact class_row_inj w h d (classIdx_mem.mp hi) (classIdx_mem.mp hj) heq
theorem classCols_nodup (w : Walk) (h : IsRowCol w) (d : Fin 6) :
    ((classIdx d).map (fun i => Cell.col (w.pos i))).Nodup := by
  refine nodup_map_of_inj_on (fun i => Cell.col (w.pos i)) (classIdx_nodup d) ?_
  intro i hi j hj heq
  exact class_col_inj w h d (classIdx_mem.mp hi) (classIdx_mem.mp hj) heq
/-- A digit class occupies all six rows. -/
theorem classRows_six (w : Walk) (_h : IsRowCol w) (d : Fin 6) :
    ((classIdx d).map (fun i => Cell.row (w.pos i))).length = 6 := by
  rw [List.length_map, classIdx_length]
/-! ### Surjectivity: the six cells hit every row and every column

Distinctness alone gives six *different* rows out of six possible values, so
the class also *covers* all six.  The workhorse is `fin6_avoid`: a nodup list
of `Fin 6` that omits `r` has length at most five, because it sits inside
`(List.finRange 6).erase r`, which has length five.
-/

theorem erases_length (r : Fin 6) : ((List.finRange 6).erase r).length = 5 := by decide +revert
theorem fin6_avoid (l : List (Fin 6)) (hnd : l.Nodup) (r : Fin 6) (hr : r ∉ l) :
    l.length ≤ 5 := by
  have hsub : l ⊆ (List.finRange 6).erase r := by
    intro x hx
    have hx6 : x ∈ List.finRange 6 := List.mem_finRange x
    have hxr : x ≠ r := fun h => hr (h ▸ hx)
    exact (List.mem_erase_of_ne hxr).mpr hx6
  have h := List.Nodup.length_le_of_subset hnd hsub
  rw [erases_length] at h
  exact h
theorem classRows_mem_all (w : Walk) (h : IsRowCol w) (d : Fin 6) (r : Fin 6) :
    r ∈ (classIdx d).map (fun i => Cell.row (w.pos i)) := by
  by_cases hr : r ∈ (classIdx d).map (fun i => Cell.row (w.pos i))
  · exact hr
  · have hnd := classRows_nodup w h d
    have hle : ((classIdx d).map (fun i => Cell.row (w.pos i))).length ≤ 5 := fin6_avoid _ hnd r hr
    have hlen : ((classIdx d).map (fun i => Cell.row (w.pos i))).length = 6 := classRows_six w h d
    rw [hlen] at hle
    exact absurd hle (by omega)
theorem six_le_card_rows (w : Walk) (h : IsRowCol w) (d : Fin 6) (r : Fin 6) :
    ∃ i : Fin 36, digit i = d ∧ Cell.row (w.pos i) = r := by
  obtain ⟨i, hi, hri⟩ := List.mem_map.mp (classRows_mem_all w h d r)
  exact ⟨i, classIdx_mem.mp hi, hri⟩
theorem classCols_six (w : Walk) (_h : IsRowCol w) (d : Fin 6) :
    ((classIdx d).map (fun i => Cell.col (w.pos i))).length = 6 := by
  rw [List.length_map, classIdx_length]
theorem classCols_mem_all (w : Walk) (h : IsRowCol w) (d : Fin 6) (c : Fin 6) :
    c ∈ (classIdx d).map (fun i => Cell.col (w.pos i)) := by
  by_cases hc : c ∈ (classIdx d).map (fun i => Cell.col (w.pos i))
  · exact hc
  · have hnd := classCols_nodup w h d
    have hle : ((classIdx d).map (fun i => Cell.col (w.pos i))).length ≤ 5 := fin6_avoid _ hnd c hc
    have hlen : ((classIdx d).map (fun i => Cell.col (w.pos i))).length = 6 := classCols_six w h d
    rw [hlen] at hle
    exact absurd hle (by omega)
theorem six_le_card_cols (w : Walk) (h : IsRowCol w) (d : Fin 6) (c : Fin 6) :
    ∃ i : Fin 36, digit i = d ∧ Cell.col (w.pos i) = c := by
  obtain ⟨i, hi, hci⟩ := List.mem_map.mp (classCols_mem_all w h d c)
  exact ⟨i, classIdx_mem.mp hi, hci⟩

/-! ### Finite pigeonhole over `Fin n`

An injective self-map of `Fin n` is automatically surjective.  The proof is
the standard counting argument, done without `Finset`: the image is a nodup
list of length `n` inside `finRange n`; if it missed `b` it would sit in
`(finRange n).erase b`, which has length `n - 1`, contradicting
`List.Nodup.length_le_of_subset`.  This upgrade means the permutation-matrix
structure of a digit class needs no bespoke counting per arity.
-/

theorem fin_pigeon (n : Nat) (f : Fin n → Fin n) (hf : Function.Injective f) :
    Function.Surjective f := by
  intro b
  have hnd : ((List.finRange n).map f).Nodup :=
    nodup_map_of_inj_on f (List.nodup_finRange n) (fun a _ c _ h => hf h)
  have hlen : ((List.finRange n).map f).length = n := by
    rw [List.length_map, List.length_finRange]
  have herase : ((List.finRange n).erase b).length = n - 1 := by
    rw [List.length_erase_of_mem (List.mem_finRange b), List.length_finRange]
  have hb : b ∈ (List.finRange n).map f := by
    by_cases hmem : b ∈ (List.finRange n).map f
    · exact hmem
    · exfalso
      have hsub : (List.finRange n).map f ⊆ (List.finRange n).erase b := by
        intro x hx
        have hxb : x ≠ b := fun hxb => hmem (hxb ▸ hx)
        refine (List.mem_erase_of_ne hxb).mpr ?_
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
        exact List.mem_finRange (f a)
      have hle := List.Nodup.length_le_of_subset hnd hsub
      rw [hlen, herase] at hle
      have := b.isLt
      omega
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hb
  exact ⟨a, rfl⟩

/-! ### Each digit class is a permutation matrix

Six cells, six distinct rows, six distinct columns, one cell in each.  All the
ingredients were already present (`class_row_inj`, `class_col_inj`,
`six_le_card_rows`, `six_le_card_cols`); this bundles them into the statement
the lecture actually quotes.
-/

/-- The six cells of a digit class sit in six different rows. -/
theorem class_rows_inj (w : Walk) (h : IsRowCol w) (d : Fin 6) {i j : Fin 36}
    (hi : digit i = d) (hj : digit j = d)
    (hr : Cell.row (w.pos i) = Cell.row (w.pos j)) : i = j :=
  class_row_inj w h d hi hj hr
/-- The six cells of a digit class sit in six different columns. -/
theorem class_cols_inj (w : Walk) (h : IsRowCol w) (d : Fin 6) {i j : Fin 36}
    (hi : digit i = d) (hj : digit j = d)
    (hc : Cell.col (w.pos i) = Cell.col (w.pos j)) : i = j :=
  class_col_inj w h d hi hj hc
/-- A digit class is a permutation matrix: one cell in every row, one in every column. -/
theorem class_is_permutation (w : Walk) (h : IsRowCol w) (d : Fin 6) :
    (∀ r : Fin 6, ∃ i : Fin 36, digit i = d ∧ Cell.row (w.pos i) = r)
    ∧ (∀ c : Fin 6, ∃ i : Fin 36, digit i = d ∧ Cell.col (w.pos i) = c) :=
  ⟨six_le_card_rows w h d, six_le_card_cols w h d⟩

/-! ### Uniqueness form

`six_le_card_rows` gives existence; combining it with `class_row_inj` gives the
exactly-one form the lecture uses when it says a digit *occupies* a row.
-/

theorem row_digit_exactly_one (w : Walk) (h : IsRowCol w) (r d : Fin 6) :
    ∃ i : Fin 36, digit i = d ∧ Cell.row (w.pos i) = r ∧
      ∀ j : Fin 36, digit j = d → Cell.row (w.pos j) = r → j = i := by
  obtain ⟨i, hd, hr⟩ := six_le_card_rows w h d r
  refine ⟨i, hd, hr, ?_⟩
  intro j hj hjr
  exact class_row_inj w h d hj hd (hjr.trans hr.symm)

theorem window_six (n : Nat) (hn : n + 5 < 36) (a b : Fin 6)
    (h : digit ⟨n + a.val, by omega⟩ = digit ⟨n + b.val, by omega⟩) : a = b := by
  have h6 : (n + a.val) % 6 = (n + b.val) % 6 := (digit_eq_iff _ _).mp h
  have ha := a.isLt
  have hb := b.isLt
  apply Fin.ext
  omega

/-! ### The row-to-column permutation of a digit class

Choosing one cell of digit `d` in each row and reading off its column defines a
map `Fin 6 → Fin 6`.  `class_col_inj` makes it injective; six into six is then a
permutation (`fin_pigeon`).  Six objects per digit, no search.
-/

/-- The column of a chosen digit-`d` cell in row `r`. -/
noncomputable def classPerm (w : Walk) (h : IsRowCol w) (d : Fin 6) (r : Fin 6) : Fin 6 :=
  Cell.col (w.pos (Classical.choose (six_le_card_rows w h d r)))

/-- The choice really is a cell of digit `d` sitting in row `r`. -/
theorem classPerm_spec (w : Walk) (h : IsRowCol w) (d : Fin 6) (r : Fin 6) :
    digit (Classical.choose (six_le_card_rows w h d r)) = d
    ∧ Cell.row (w.pos (Classical.choose (six_le_card_rows w h d r))) = r :=
  Classical.choose_spec (six_le_card_rows w h d r)

/-- Distinct rows give distinct columns: `classPerm` is injective. -/
theorem classPerm_inj (w : Walk) (h : IsRowCol w) (d : Fin 6) {r r' : Fin 6}
    (hr : classPerm w h d r = classPerm w h d r') : r = r' := by
  obtain ⟨hd1, hr1⟩ := classPerm_spec w h d r
  obtain ⟨hd2, hr2⟩ := classPerm_spec w h d r'
  have hcol : Cell.col (w.pos (Classical.choose (six_le_card_rows w h d r)))
      = Cell.col (w.pos (Classical.choose (six_le_card_rows w h d r'))) := by
    simpa [classPerm] using hr
  have hij : Classical.choose (six_le_card_rows w h d r)
      = Classical.choose (six_le_card_rows w h d r') :=
    class_col_inj w h d hd1 hd2 hcol
  have hrow : Cell.row (w.pos (Classical.choose (six_le_card_rows w h d r)))
      = Cell.row (w.pos (Classical.choose (six_le_card_rows w h d r'))) := by
    rw [hij]
  rw [hr1, hr2] at hrow
  exact hrow

/-- **Theorem 2 ingredient.** Each row-to-column map of a digit class is onto,
i.e. the class is a permutation matrix. -/
theorem classPerm_surj (w : Walk) (h : IsRowCol w) (d : Fin 6) (c : Fin 6) :
    ∃ r : Fin 6, classPerm w h d r = c := by
  have hsurj : Function.Surjective (classPerm w h d) :=
    fin_pigeon 6 (classPerm w h d) (fun r r' hr => classPerm_inj w h d hr)
  exact hsurj c

end Sudoku
