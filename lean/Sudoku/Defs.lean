import Std

/-!
# 6x6 Sudoku walk: basic definitions

Formal objects:
* 36 cells: Cell = Fin 6 x Fin 6
* up/down/left/right adjacency: Adj
* walk: Fin 36 -> Cell, injective (each cell exactly once), neighbours adjacent
* digits filled in walk order: digit i = i % 6
* Sudoku constraint: each digit appears once per row/col/2x3 box
* closure: Closed; midline crossings: crossings
-/

namespace Sudoku

abbrev Cell := Fin 6 × Fin 6

def Cell.row (x : Cell) : Fin 6 := x.1
def Cell.col (x : Cell) : Fin 6 := x.2

/-- 2x3 box index 0..5: row band r/2 in {0,1,2}, col band c/3 in {0,1} -/
def Cell.box (x : Cell) : Fin 6 :=
  ⟨(x.1.val / 2) * 2 + x.2.val / 3, by
    have h1 : x.1.val / 2 ≤ 2 := by omega
    have h2 : x.2.val / 3 ≤ 1 := by omega
    omega⟩

/-- half: 0 = lower (rows 0,1,2), 1 = upper (rows 3,4,5) -/
def Cell.half (x : Cell) : Fin 2 :=
  if h : x.1.val ≤ 2 then ⟨0, by decide⟩ else ⟨1, by decide⟩

/-- Manhattan distance exactly 1 -/
def Adj (a b : Cell) : Prop :=
  (a.1 = b.1 ∧ (a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val)) ∨
  (a.2 = b.2 ∧ (a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val))

instance decAdj (a b : Cell) : Decidable (Adj a b) := by
  unfold Adj; infer_instance

theorem adj_symm {a b : Cell} (h : Adj a b) : Adj b a := by
  unfold Adj at *
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨h1.symm, ?_⟩
    rcases h2 with h | h
    · exact Or.inr h
    · exact Or.inl h
  · refine Or.inr ⟨h1.symm, ?_⟩
    rcases h2 with h | h
    · exact Or.inr h
    · exact Or.inl h

theorem adj_irrefl (a : Cell) : ¬ Adj a a := by
  unfold Adj
  rintro (⟨_, h⟩ | ⟨_, h⟩) <;> omega

structure Walk where
  pos : Fin 36 → Cell
  inj : Function.Injective pos
  adj : ∀ i : Fin 35, Adj (pos i.castSucc) (pos i.succ)

/-- digit at step i: (i mod 6) -/
def digit (i : Fin 36) : Fin 6 := ⟨i.val % 6, Nat.mod_lt _ (by decide)⟩

def CountAt (w : Walk) (d : Fin 6) (f : Cell → Fin 6) (v : Fin 6) : Nat :=
  ((List.finRange 36).filter
    (fun i => decide (digit i = d) && decide (f (w.pos i) = v))).length

def IsTransversal (w : Walk) (d : Fin 6) : Prop :=
  (∀ r : Fin 6, CountAt w d Cell.row r = 1) ∧
  (∀ c : Fin 6, CountAt w d Cell.col c = 1) ∧
  (∀ b : Fin 6, CountAt w d Cell.box b = 1)

def IsSudoku (w : Walk) : Prop := ∀ d : Fin 6, IsTransversal w d

def lastIdx : Fin 36 := ⟨35, by omega⟩
def firstIdx : Fin 36 := ⟨0, by omega⟩

def Closed (w : Walk) : Prop := Adj (w.pos firstIdx) (w.pos lastIdx)

def CrossesAt (w : Walk) (i : Fin 35) : Prop :=
  (w.pos i.castSucc).half ≠ (w.pos i.succ).half

instance decCrossesAt (w : Walk) (i : Fin 35) : Decidable (CrossesAt w i) := by
  unfold CrossesAt; infer_instance

def crossings (w : Walk) : Nat :=
  ((List.range 35).filter (fun i =>
    if h : i < 35 then decide (CrossesAt w ⟨i, h⟩) else false)).length

structure Loop where
  w : Walk
  closed : Closed w
  sudoku : IsSudoku w

end Sudoku
