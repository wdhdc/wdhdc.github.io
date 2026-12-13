import Sudoku.OrbitDistinct
namespace Sudoku

def cRotTraces (x : {w : Walk // Closed w}) : List (List Cell) := rotTraces x.1 x.2

theorem pairwise_disjoint_of_mask_nodup (l : List {w : Walk // Closed w})
    (h : (l.map (fun x => edgeMask x.1)).Nodup) :
    l.Pairwise (fun x y => ∀ t, t ∈ cRotTraces x → t ∈ cRotTraces y → False) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a as ih =>
    rw [List.map_cons] at h
    obtain ⟨hnot, htail⟩ := List.nodup_cons.mp h
    refine List.pairwise_cons.mpr ⟨?_, ih htail⟩
    intro y hy t ht1 ht2
    have hyl : edgeMask y.1 ∈ as.map (fun x => edgeMask x.1) :=
      List.mem_map.mpr ⟨y, hy, rfl⟩
    have hne : edgeMask a.1 ≠ edgeMask y.1 := by
      intro heq
      exact hnot (heq ▸ hyl)
    exact rotTraces_disjoint a.2 y.2 hne t ht1 ht2

def loopBundles : List {w : Walk // Closed w} :=
  [⟨W0, W0_closed⟩, ⟨W1, W1_closed⟩, ⟨W2, W2_closed⟩, ⟨W3, W3_closed⟩, ⟨W4, W4_closed⟩, ⟨W5, W5_closed⟩, ⟨W6, W6_closed⟩, ⟨W7, W7_closed⟩, ⟨W8, W8_closed⟩, ⟨W9, W9_closed⟩, ⟨W10, W10_closed⟩, ⟨W11, W11_closed⟩, ⟨W12, W12_closed⟩, ⟨W13, W13_closed⟩, ⟨W14, W14_closed⟩, ⟨W15, W15_closed⟩, ⟨W16, W16_closed⟩, ⟨W17, W17_closed⟩, ⟨W18, W18_closed⟩, ⟨W19, W19_closed⟩, ⟨W20, W20_closed⟩, ⟨W21, W21_closed⟩, ⟨W22, W22_closed⟩, ⟨W23, W23_closed⟩, ⟨W24, W24_closed⟩, ⟨W25, W25_closed⟩, ⟨W26, W26_closed⟩, ⟨W27, W27_closed⟩, ⟨W28, W28_closed⟩, ⟨W29, W29_closed⟩]

theorem loopBundles_mask : (loopBundles.map (fun x => edgeMask x.1)).Nodup := by
  have h : loopBundles.map (fun x => edgeMask x.1) = edgeMasks := by decide
  rw [h]; exact edgeMasks_nodup

end Sudoku