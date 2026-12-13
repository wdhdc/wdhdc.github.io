import Sudoku.EdgeMask
import Sudoku.EdgeMaskRev
import Sudoku.OrbitCount

/-!
# The 2160 walks are pairwise distinct -- by derivation, not enumeration

`decide` on the 2160-trace list does not terminate in reasonable time, and
enumerating 2160 walks is forbidden anyway.  The argument below is structural:

* `edgeMask` is invariant under rotation (`edgeMask_rot`) and reversal
  (`edgeMask_reverse`), so it is an invariant of the *undirected* loop.
* A trace shared by rotations of two different loops forces equal edge masks
  (`trace_rot_edgeMask`), contradicting the pairwise distinctness of the 30
  masks (`edgeMasks_nodup`).
* Within one loop the 36 rotations have distinct traces (`rotTraces_nodup`).
* `blocks_nodup` assembles a flat `Nodup` from pairwise-disjoint, individually
  `Nodup` blocks.

Everything reduces to `edgeMasks_nodup`: 30 numbers, inside the allowed budget.
-/

namespace Sudoku

theorem trace_rot_edgeMask {w1 w2 : Walk} (hc1 : Closed w1) (hc2 : Closed w2) (a b : Nat)
    (h : trace (rotateWalk w1 hc1 a) = trace (rotateWalk w2 hc2 b)) :
    edgeMask w1 = edgeMask w2 := by
  rw [← edgeMask_rot w1 hc1 a, ← edgeMask_rot w2 hc2 b]
  exact trace_det_edgeMask h

theorem rotTraces_disjoint {w1 w2 : Walk} (hc1 : Closed w1) (hc2 : Closed w2)
    (hne : edgeMask w1 ≠ edgeMask w2) :
    ∀ t, t ∈ rotTraces w1 hc1 → t ∈ rotTraces w2 hc2 → False := by
  intro t h1 h2
  unfold rotTraces at h1 h2
  obtain ⟨a, _, ha⟩ := List.mem_map.mp h1
  obtain ⟨b, _, hb⟩ := List.mem_map.mp h2
  exact hne (trace_rot_edgeMask hc1 hc2 a.val b.val (by rw [ha, hb]))

theorem blocks_nodup {blocks : List (List (List Cell))}
    (hinner : ∀ b ∈ blocks, b.Nodup)
    (houter : blocks.Pairwise (fun x y => ∀ t, t ∈ x → t ∈ y → False)) :
    blocks.flatten.Nodup := by
  induction blocks with
  | nil => exact List.nodup_nil
  | cons b bs ih =>
    rw [List.flatten_cons, List.nodup_append]
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp houter
    refine ⟨hinner b (by simp), ?_, ?_⟩
    · exact ih (fun x hx => hinner x (by simp [hx])) htail
    · intro a ha c hc heq
      obtain ⟨y, hy, hcy⟩ := List.mem_flatten.mp hc
      exact hhead y hy a ha (heq ▸ hcy)


/-! ## The 30 loops, as a list

`edgeMasks` is definitionally `loopWalks.map edgeMask`, so `edgeMasks_nodup`
says exactly that the 30 loops have pairwise different edge masks.
-/

def loopWalks : List Walk :=
  [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15,
   W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29]

theorem edgeMasks_eq_map : edgeMasks = loopWalks.map edgeMask := by
  simp [edgeMasks, loopWalks]

theorem loopWalks_mask_nodup : (loopWalks.map edgeMask).Nodup := by
  rw [← edgeMasks_eq_map]; exact edgeMasks_nodup

theorem loopWalks_mask_inj {i j : Nat} (hi : i < loopWalks.length) (hj : j < loopWalks.length)
    (h : edgeMask (loopWalks.get ⟨i, hi⟩) = edgeMask (loopWalks.get ⟨j, hj⟩)) : i = j := by
  have hnd := loopWalks_mask_nodup
  have hlen : i < (loopWalks.map edgeMask).length := by simpa using hi
  have hlen2 : j < (loopWalks.map edgeMask).length := by simpa using hj
  have key : (loopWalks.map edgeMask).get ⟨i, hlen⟩ = (loopWalks.map edgeMask).get ⟨j, hlen2⟩ := by
    simpa [List.getElem_map] using h
  exact (List.Nodup.getElem_inj hnd).mp key

/-! ## Assembling the 30 blocks

`loopTraces` is definitionally the flattening of the 30 rotation blocks, and the
blocks are pairwise disjoint because distinct loops have distinct edge masks.
-/

theorem trace_pos {u v : Walk} (h : trace u = trace v) : u.pos = v.pos := by
  funext i
  exact (List.map_inj_left).mp h i (List.mem_finRange i)

def cRotTraces (x : {w : Walk // Closed w}) : List (List Cell) := rotTraces x.1 x.2

def loopBundles : List {w : Walk // Closed w} :=
  [⟨W0, W0_closed⟩,
   ⟨W1, W1_closed⟩,
   ⟨W2, W2_closed⟩,
   ⟨W3, W3_closed⟩,
   ⟨W4, W4_closed⟩,
   ⟨W5, W5_closed⟩,
   ⟨W6, W6_closed⟩,
   ⟨W7, W7_closed⟩,
   ⟨W8, W8_closed⟩,
   ⟨W9, W9_closed⟩,
   ⟨W10, W10_closed⟩,
   ⟨W11, W11_closed⟩,
   ⟨W12, W12_closed⟩,
   ⟨W13, W13_closed⟩,
   ⟨W14, W14_closed⟩,
   ⟨W15, W15_closed⟩,
   ⟨W16, W16_closed⟩,
   ⟨W17, W17_closed⟩,
   ⟨W18, W18_closed⟩,
   ⟨W19, W19_closed⟩,
   ⟨W20, W20_closed⟩,
   ⟨W21, W21_closed⟩,
   ⟨W22, W22_closed⟩,
   ⟨W23, W23_closed⟩,
   ⟨W24, W24_closed⟩,
   ⟨W25, W25_closed⟩,
   ⟨W26, W26_closed⟩,
   ⟨W27, W27_closed⟩,
   ⟨W28, W28_closed⟩,
   ⟨W29, W29_closed⟩]

set_option maxRecDepth 400000 in
theorem loopTraces_eq : loopTraces = (loopBundles.map cRotTraces).flatten := by rfl

theorem pairwise_disjoint_of_mask_nodup (B : {w : Walk // Closed w} → List (List Cell))
    (hB : ∀ x y, edgeMask x.1 ≠ edgeMask y.1 → ∀ t, t ∈ B x → t ∈ B y → False)
    (l : List {w : Walk // Closed w}) (h : (l.map (fun x => edgeMask x.1)).Nodup) :
    l.Pairwise (fun x y => ∀ t, t ∈ B x → t ∈ B y → False) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
    refine List.pairwise_cons.mpr ⟨?_, ih hxs⟩
    intro y hy t h1 h2
    by_cases hne : edgeMask x.1 = edgeMask y.1
    · exfalso
      have hmem : edgeMask y.1 ∈ xs.map (fun z => edgeMask z.1) := List.mem_map.mpr ⟨y, hy, rfl⟩
      rw [← hne] at hmem
      exact hx hmem
    · exact hB x y hne t h1 h2

theorem loopBundles_mask_nodup : (loopBundles.map (fun x => edgeMask x.1)).Nodup := by
  have h : loopBundles.map (fun x => edgeMask x.1) = edgeMasks := by decide
  rw [h]
  exact edgeMasks_nodup

theorem loopBundles_pairwise :
    loopBundles.Pairwise (fun x y => ∀ t, t ∈ cRotTraces x → t ∈ cRotTraces y → False) :=
  pairwise_disjoint_of_mask_nodup cRotTraces (fun x y hne => rotTraces_disjoint x.2 y.2 hne)
    loopBundles loopBundles_mask_nodup

theorem loopTraces_nodup : loopTraces.Nodup := by
  rw [loopTraces_eq]
  refine blocks_nodup ?_ ?_
  · intro b hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb
    exact rotTraces_nodup x.1 x.2
  · exact List.Pairwise.map cRotTraces (fun x y h t ht1 ht2 => h t ht1 ht2) loopBundles_pairwise

/-! ## Rotation algebra helpers

`rotIdx k` depends only on `k % 36`, and `revIdx` intertwines rotation by `b`
with rotation by `35 * b`.  These are the two identities that let us compare a
loop with its reversal up to rotation.
-/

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

/-- Reversal reverses the trace. -/
theorem trace_reverseWalk (w : Walk) : trace (reverseWalk w) = (trace w).reverse := by
  unfold trace reverseWalk
  rw [← List.map_reverse, List.finRange_reverse, List.map_map]
  apply List.map_congr_left
  intro i _
  show w.pos (revIdx i) = w.pos (Fin.rev i)
  rw [finrev_eq_revIdx]

/-! ## Cyclic equivalence

`CycEq x y` says the two loops are the same walk read from a different cell.
It is the right notion for the reversal argument: `CycEq x (reverseWalk y)`
means the *edge set* of `x` is the edge set of `reverseWalk y`.
-/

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

/-- A self-cyclically-equivalent reversal is one of the loop's own rotations. -/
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

theorem cycEq_self_rev_false_of_free {x : {w : Walk // Closed w}}
    (h : ∀ k : Fin 36, trace (reverseWalk x.1) ≠ trace (rotateWalk x.1 x.2 k.val)) :
    ¬ CycEq x.1 (reverseWalk x.1) := by
  intro hc
  obtain ⟨k, hk⟩ := exists_rot_trace_of_cycEq_rev x.1 x.2 hc
  exact h k hk

/-! ## The backward family

`cReflTraces x` is the 36 traces of the reversal of the 36 rotations of `x`.
`reflTraces` is definitionally the flattening of the 30 such blocks.
-/

def cReflTraces (x : {w : Walk // Closed w}) : List (List Cell) :=
  (List.finRange 36).map (fun k : Fin 36 => trace (reverseWalk (rotateWalk x.1 x.2 k.val)))

set_option maxRecDepth 400000 in
theorem reflTraces_eq : reflTraces = (loopBundles.map cReflTraces).flatten := by rfl

theorem edgeMask_congr {u v : Walk} (h : u.pos = v.pos) : edgeMask u = edgeMask v := by
  unfold edgeMask
  rw [h]

/-- Blocks with different edge masks are disjoint, also on the backward side. -/
theorem cReflTraces_disjoint {x y : {w : Walk // Closed w}}
    (hne : edgeMask x.1 ≠ edgeMask y.1) (t : List Cell)
    (h1 : t ∈ cReflTraces x) (h2 : t ∈ cReflTraces y) : False := by
  unfold cReflTraces at h1 h2
  obtain ⟨a, _, ha⟩ := List.mem_map.mp h1
  obtain ⟨b, _, hb⟩ := List.mem_map.mp h2
  have htr : trace (reverseWalk (rotateWalk x.1 x.2 a.val)) =
      trace (reverseWalk (rotateWalk y.1 y.2 b.val)) := by rw [ha, hb]
  have hm := trace_det_edgeMask htr
  rw [edgeMask_reverse, edgeMask_reverse, edgeMask_rot, edgeMask_rot] at hm
  exact hne hm

/-- Within one block the reversal traces are pairwise distinct: an equality of
two of them reverses back to an equality of two rotations of the same loop. -/
theorem cReflTraces_nodup (x : {w : Walk // Closed w}) : (cReflTraces x).Nodup := by
  unfold cReflTraces
  refine List.Pairwise.map _ ?_ (List.nodup_finRange 36)
  intro p q hpq heq
  refine hpq ?_
  have h1 : (trace (rotateWalk x.1 x.2 p.val)).reverse =
      (trace (rotateWalk x.1 x.2 q.val)).reverse := by
    rw [← trace_reverseWalk, ← trace_reverseWalk]
    exact heq
  have hrev := List.reverse_inj.mp h1
  apply Fin.ext
  exact trace_rot_inj x.1 x.2 p.val q.val p.isLt q.isLt hrev

theorem reflBundles_pairwise :
    loopBundles.Pairwise (fun x y => ∀ t, t ∈ cReflTraces x → t ∈ cReflTraces y → False) :=
  pairwise_disjoint_of_mask_nodup cReflTraces (fun _ _ hne => cReflTraces_disjoint hne)
    loopBundles loopBundles_mask_nodup

theorem reflTraces_nodup : reflTraces.Nodup := by
  rw [reflTraces_eq]
  refine blocks_nodup ?_ ?_
  · intro b hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb
    exact cReflTraces_nodup x
  · exact List.Pairwise.map cReflTraces (fun x y h t ht1 ht2 => h t ht1 ht2) reflBundles_pairwise

/-! ## Forward and backward families are disjoint

A trace of `x` and a trace of the reversal of `y` that agree would make `x`
cyclically equivalent to `reverseWalk y`.  Then `x` and `y` share their edge
mask, so `x = y`, and `reflFree` rules that out.
-/

set_option maxHeartbeats 800000 in
/-- Two loops of `loopBundles` with the same edge mask are the same loop. -/
theorem loopBundles_mask_inj {x y : {w : Walk // Closed w}}
    (hx : x ∈ loopBundles) (hy : y ∈ loopBundles)
    (hm : edgeMask x.1 = edgeMask y.1) : x = y := by
  obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j, hj, hyj⟩ := List.mem_iff_getElem.mp hy
  have hm' : (loopBundles.map (fun z => edgeMask z.1))[i]'(by simpa using hi)
      = (loopBundles.map (fun z => edgeMask z.1))[j]'(by simpa using hj) := by
    simp only [List.getElem_map]
    rw [hxi, hyj]
    exact hm
  have hij : i = j := (List.Nodup.getElem_inj loopBundles_mask_nodup).mp hm'
  subst hij
  rw [← hxi, ← hyj]

/-- `reflFree` says, loop by loop, that no rotation of a loop is its reversal. -/
def reflChecks : List Bool :=
  loopBundles.map (fun x => (cRotTraces x).all (fun t => !(t == trace (reverseWalk x.1))))

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1000000 in
theorem reflFree_eq : reflFree = reflChecks.all id := by decide

theorem reflChecks_all : reflChecks.all id = true := by
  rw [← reflFree_eq]
  exact reflFree_true

theorem reflBlockFree {x : {w : Walk // Closed w}} (hx : x ∈ loopBundles) :
    ∀ k : Fin 36, trace (reverseWalk x.1) ≠ trace (rotateWalk x.1 x.2 k.val) := by
  intro k
  have h1 : (loopBundles.map (fun z =>
      (cRotTraces z).all (fun t => !(t == trace (reverseWalk z.1))))).all id = true := by
    rw [← reflChecks]
    exact reflChecks_all
  have hm : (fun z => (cRotTraces z).all (fun t => !(t == trace (reverseWalk z.1)))) x ∈
      loopBundles.map (fun z => (cRotTraces z).all (fun t => !(t == trace (reverseWalk z.1)))) :=
    List.mem_map.mpr ⟨x, hx, rfl⟩
  have h2 : (cRotTraces x).all (fun t => !(t == trace (reverseWalk x.1))) = true :=
    List.all_eq_true.mp h1 _ hm
  have hmem : trace (rotateWalk x.1 x.2 k.val) ∈ cRotTraces x := by
    unfold cRotTraces
    exact List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
  have hk : (fun t => !(t == trace (reverseWalk x.1))) (trace (rotateWalk x.1 x.2 k.val))
      = true := List.all_eq_true.mp h2 _ hmem
  have hk2 : (trace (rotateWalk x.1 x.2 k.val) == trace (reverseWalk x.1)) = false := by
    simpa using hk
  intro hcontra
  exact (beq_eq_false_iff_ne.mp hk2) hcontra.symm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 400000 in
theorem forward_refl_disjoint :
    ∀ a ∈ loopTraces, ∀ b ∈ reflTraces, a ≠ b := by
  intro a ha b hb heq
  rw [loopTraces_eq] at ha
  rw [reflTraces_eq] at hb
  obtain ⟨ba, hba, ha'⟩ := List.mem_flatten.mp ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hba
  obtain ⟨bb, hbb, hb'⟩ := List.mem_flatten.mp hb
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hbb
  unfold cRotTraces at ha'
  unfold cReflTraces at hb'
  obtain ⟨s, _, hs⟩ := List.mem_map.mp ha'
  obtain ⟨t, _, ht⟩ := List.mem_map.mp hb'
  have htr : trace (rotateWalk x.1 x.2 s.val) =
      trace (reverseWalk (rotateWalk y.1 y.2 t.val)) := by rw [hs, heq, ht]
  have hce : CycEq x.1 (reverseWalk y.1) :=
    cycEq_trans (cycEq_rot_self x.1 x.2 s.val)
      (cycEq_trans (cycEq_of_trace_eq htr) (cycEq_rev_rot y.1 y.2 t.val))
  by_cases hxy : x = y
  · subst hxy
    exact cycEq_self_rev_false_of_free (reflBlockFree hx) hce
  · apply hxy
    apply loopBundles_mask_inj hx hy
    obtain ⟨k, hk⟩ := hce
    have hpos : x.1.pos =
        (rotateWalk (reverseWalk y.1) (reverseWalk_closed y.1 y.2) k).pos := by
      funext i
      exact hk i
    rw [edgeMask_congr hpos, edgeMask_rot, edgeMask_reverse]

/-- **The 2160 oriented sudoku walks have pairwise distinct traces.** -/
theorem orbit2160_nodup : (loopTraces ++ reflTraces).Nodup := by
  refine List.nodup_append.mpr ⟨loopTraces_nodup, reflTraces_nodup, ?_⟩
  intro a ha b hb
  exact forward_refl_disjoint a ha b hb

end Sudoku