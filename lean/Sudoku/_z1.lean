import Sudoku.OrbitDistinct
namespace Sudoku

def cRotTraces (x : {w : Walk // Closed w}) : List (List Cell) := rotTraces x.1 x.2

def loopBundles : List {w : Walk // Closed w} :=
  [⟨W0, W0_closed⟩, ⟨W1, W1_closed⟩, ⟨W2, W2_closed⟩, ⟨W3, W3_closed⟩, ⟨W4, W4_closed⟩, ⟨W5, W5_closed⟩, ⟨W6, W6_closed⟩, ⟨W7, W7_closed⟩, ⟨W8, W8_closed⟩, ⟨W9, W9_closed⟩, ⟨W10, W10_closed⟩, ⟨W11, W11_closed⟩, ⟨W12, W12_closed⟩, ⟨W13, W13_closed⟩, ⟨W14, W14_closed⟩, ⟨W15, W15_closed⟩, ⟨W16, W16_closed⟩, ⟨W17, W17_closed⟩, ⟨W18, W18_closed⟩, ⟨W19, W19_closed⟩, ⟨W20, W20_closed⟩, ⟨W21, W21_closed⟩, ⟨W22, W22_closed⟩, ⟨W23, W23_closed⟩, ⟨W24, W24_closed⟩, ⟨W25, W25_closed⟩, ⟨W26, W26_closed⟩, ⟨W27, W27_closed⟩, ⟨W28, W28_closed⟩, ⟨W29, W29_closed⟩]

set_option maxRecDepth 200000 in
theorem loopTraces_eq : loopTraces = (loopBundles.map cRotTraces).flatten := by rfl

set_option maxRecDepth 200000 in
theorem reflTraces_eq : reflTraces = (loopBundles.map (fun x : {w : Walk // Closed w} => (List.finRange 36).map (fun k : Fin 36 => trace (reverseWalk (rotateWalk x.1 x.2 k.val))))).flatten := by rfl

end Sudoku