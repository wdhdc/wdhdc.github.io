import Sudoku.Defs

/-!
# Counting lemmas about `digit`-classes of a walk

* `sixSteps`: a fixed digit occurs at exactly 6 of the 36 positions.
* `countAt_le_six`: consequently a digit occurs at most 6 times in any walk.
* `countAt_mono`: monotonicity of `CountAt` in the value condition.
-/

namespace Sudoku

/-! ### Generic helper: a pointwise stronger condition counts no more -/

/-- If `p` implies `q` on every element of `l`, then filtering by `p` keeps at most as many
elements as filtering by `q`. -/
theorem filter_length_le_of_imp {α : Type} {p q : α → Bool} (l : List α)
    (h : ∀ a ∈ l, p a = true → q a = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  have hpq : l.filter p = (l.filter q).filter p := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro a ha
    cases hp : p a
    · simp
    · simp [h a ha hp]
  rw [hpq]
  exact List.length_filter_le _ _

/-- Exactly six of the 36 positions carry a fixed digit `d`. -/
theorem sixSteps (d : Fin 6) :
    ((List.finRange 36).filter (fun i => decide (digit i = d))).length = 6 := by
  decide +revert

/-- `CountAt` as a nested filter: first the digit condition, then the value condition. -/
theorem countAt_eq (w : Walk) (d : Fin 6) (f : Cell → Fin 6) (v : Fin 6) :
    CountAt w d f v =
      (List.filter (fun i => decide (f (w.pos i) = v))
        (List.filter (fun i => decide (digit i = d)) (List.finRange 36))).length := by
  unfold CountAt
  congr 1
  rw [List.filter_filter]
  apply List.filter_congr
  intro i _
  exact Bool.and_comm _ _

/-- A single digit occurs at most six times in any walk. -/
theorem countAt_le_six (w : Walk) (d : Fin 6) (f : Cell → Fin 6) (v : Fin 6) :
    CountAt w d f v ≤ 6 := by
  rw [countAt_eq w d f v]
  calc (List.filter (fun i => decide (f (w.pos i) = v))
          (List.filter (fun i => decide (digit i = d)) (List.finRange 36))).length
      ≤ (List.filter (fun i => decide (digit i = d)) (List.finRange 36)).length :=
        List.length_filter_le _ _
    _ = 6 := sixSteps d

/-- Monotonicity of `CountAt` in the value condition: if on every position of
digit `d` the condition `f (w.pos i) = v` implies `g (w.pos i) = u`, then
counting `(f, v)` never exceeds counting `(g, u)`. -/
theorem countAt_mono (w : Walk) (d : Fin 6) (f g : Cell → Fin 6) (v u : Fin 6)
    (h : ∀ i : Fin 36, digit i = d → f (w.pos i) = v → g (w.pos i) = u) :
    CountAt w d f v ≤ CountAt w d g u := by
  rw [countAt_eq w d f v, countAt_eq w d g u]
  refine filter_length_le_of_imp _ ?_
  intro i hi hf
  have hd : digit i = d := of_decide_eq_true (List.mem_filter.mp hi).2
  exact decide_eq_true (h i hd (of_decide_eq_true hf))

/-! ## Permutation invariance of a position count

`CountAt` only looks at the *set* of indices `i` with `digit i = d` and
`f (pos i) = v`, so reindexing the walk by a permutation of `Fin 36` does
not change the count, as long as the digit class is relabelled accordingly.
-/

/-- Mapping a nodup list by an injective function preserves nodup. -/
theorem nodup_map {α β : Type} (f : α → β) (hf : Function.Injective f)
    {l : List α} (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hm
    rw [List.mem_map] at hm
    obtain ⟨b, hb, hfb⟩ := hm
    have hba : b = a := hf hfb
    exact h.1 (hba ▸ hb)

/-- A permutation of `Fin n` permutes `List.finRange n`. -/
theorem perm_map_finRange {n : Nat} (sigma : Fin n → Fin n)
    (hinj : Function.Injective sigma) (hsurj : Function.Surjective sigma) :
    List.Perm ((List.finRange n).map sigma) (List.finRange n) := by
  rw [List.perm_ext_iff_of_nodup (nodup_map sigma hinj (List.nodup_finRange n))
    (List.nodup_finRange n)]
  intro a
  rw [List.mem_map]
  exact ⟨fun _ => List.mem_finRange a, fun _ =>
    let ⟨c, hc⟩ := hsurj a; ⟨c, List.mem_finRange c, hc⟩⟩

/-- `CountAt` depends on the position map only through its values. -/
def CountAtPos (pos : Fin 36 → Cell) (d : Fin 6) (f : Cell → Fin 6) (v : Fin 6) : Nat :=
  ((List.finRange 36).filter
    (fun i => decide (digit i = d) && decide (f (pos i) = v))).length

theorem countAt_eq_pos (w : Walk) (d : Fin 6) (f : Cell → Fin 6) (v : Fin 6) :
    CountAt w d f v = CountAtPos w.pos d f v := rfl

/-- Reindexing by a permutation of `Fin 36` leaves `CountAt` unchanged up to
relabelling the digit class. -/
theorem countAtPos_comp (pos : Fin 36 → Cell) (sigma : Fin 36 → Fin 36)
    (hinj : Function.Injective sigma) (hsurj : Function.Surjective sigma)
    (d e : Fin 6) (f : Cell → Fin 6) (v : Fin 6)
    (hdigit : ∀ i : Fin 36, digit (sigma i) = e ↔ digit i = d) :
    CountAtPos (fun i => pos (sigma i)) d f v = CountAtPos pos e f v := by
  unfold CountAtPos
  have hperm : List.Perm ((List.finRange 36).map sigma) (List.finRange 36) :=
    perm_map_finRange sigma hinj hsurj
  have key : ∀ j : Fin 36,
      (decide (digit (sigma j) = e) && decide (f (pos (sigma j)) = v))
        = (decide (digit j = d) && decide (f (pos (sigma j)) = v)) := by
    intro j
    have hd : decide (digit (sigma j) = e) = decide (digit j = d) := by
      rw [decide_eq_decide]
      exact hdigit j
    rw [hd]
  have h1 : (List.filter (fun j => decide (digit j = e) && decide (f (pos j) = v))
        (List.finRange 36)).length
      = (List.filter (fun j => decide (digit j = e) && decide (f (pos j) = v))
        ((List.finRange 36).map sigma)).length := by
    rw [List.Perm.length_eq (hperm.filter _)]
  have h2 : (List.filter (fun j => decide (digit j = e) && decide (f (pos j) = v))
        ((List.finRange 36).map sigma)).length
      = (List.filter (fun i => decide (digit (sigma i) = e)
          && decide (f (pos (sigma i)) = v)) (List.finRange 36)).length := by
    rw [List.filter_map, List.length_map]
    rfl
  have h3 : (List.filter (fun i => decide (digit (sigma i) = e)
          && decide (f (pos (sigma i)) = v)) (List.finRange 36)).length
      = (List.filter (fun i => decide (digit i = d)
          && decide (f (pos (sigma i)) = v)) (List.finRange 36)).length := by
    congr 1
    exact List.filter_congr (fun j _ => key j)
  exact h3.symm.trans (h2.symm.trans h1.symm)

end Sudoku
