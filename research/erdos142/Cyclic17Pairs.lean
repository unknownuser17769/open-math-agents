import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! A finite certificate: every six-element subset of ZMod 17 contains a nonconstant three-term progression.
The cases are split by their first two ordered values to keep kernel reduction bounded.
-/
namespace Erdos142Cyclic17

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_0_1 : ∀ c : Fin 17, (1 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![0, 1, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_0_2 : ∀ c : Fin 17, (2 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![0, 2, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_1_2 : ∀ c : Fin 17, (2 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![1, 2, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_0_3 : ∀ c : Fin 17, (3 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![0, 3, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_1_3 : ∀ c : Fin 17, (3 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![1, 3, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_2_3 : ∀ c : Fin 17, (3 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![2, 3, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_0_4 : ∀ c : Fin 17, (4 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![0, 4, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_1_4 : ∀ c : Fin 17, (4 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![1, 4, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_2_4 : ∀ c : Fin 17, (4 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![2, 4, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_3_4 : ∀ c : Fin 17, (4 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![3, 4, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_0_5 : ∀ c : Fin 17, (5 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![0, 5, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_1_5 : ∀ c : Fin 17, (5 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![1, 5, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_2_5 : ∀ c : Fin 17, (5 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![2, 5, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_3_5 : ∀ c : Fin 17, (5 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![3, 5, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_4_5 : ∀ c : Fin 17, (5 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![4, 5, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_0_6 : ∀ c : Fin 17, (6 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![0, 6, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_1_6 : ∀ c : Fin 17, (6 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![1, 6, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_2_6 : ∀ c : Fin 17, (6 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![2, 6, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_3_6 : ∀ c : Fin 17, (6 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![3, 6, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_4_6 : ∀ c : Fin 17, (6 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![4, 6, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_5_6 : ∀ c : Fin 17, (6 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![5, 6, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_0_7 : ∀ c : Fin 17, (7 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![0, 7, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_1_7 : ∀ c : Fin 17, (7 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![1, 7, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_2_7 : ∀ c : Fin 17, (7 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![2, 7, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_3_7 : ∀ c : Fin 17, (7 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![3, 7, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_4_7 : ∀ c : Fin 17, (7 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![4, 7, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_5_7 : ∀ c : Fin 17, (7 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![5, 7, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_6_7 : ∀ c : Fin 17, (7 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![6, 7, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_0_8 : ∀ c : Fin 17, (8 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![0, 8, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_1_8 : ∀ c : Fin 17, (8 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![1, 8, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_2_8 : ∀ c : Fin 17, (8 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![2, 8, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_3_8 : ∀ c : Fin 17, (8 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![3, 8, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_4_8 : ∀ c : Fin 17, (8 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![4, 8, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_5_8 : ∀ c : Fin 17, (8 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![5, 8, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_6_8 : ∀ c : Fin 17, (8 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![6, 8, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_7_8 : ∀ c : Fin 17, (8 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![7, 8, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_0_9 : ∀ c : Fin 17, (9 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![0, 9, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_1_9 : ∀ c : Fin 17, (9 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![1, 9, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_2_9 : ∀ c : Fin 17, (9 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![2, 9, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_3_9 : ∀ c : Fin 17, (9 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![3, 9, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_4_9 : ∀ c : Fin 17, (9 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![4, 9, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_5_9 : ∀ c : Fin 17, (9 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![5, 9, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_6_9 : ∀ c : Fin 17, (9 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![6, 9, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_7_9 : ∀ c : Fin 17, (9 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![7, 9, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_8_9 : ∀ c : Fin 17, (9 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![8, 9, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_0_10 : ∀ c : Fin 17, (10 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![0, 10, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_1_10 : ∀ c : Fin 17, (10 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![1, 10, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_2_10 : ∀ c : Fin 17, (10 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![2, 10, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_3_10 : ∀ c : Fin 17, (10 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![3, 10, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_4_10 : ∀ c : Fin 17, (10 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![4, 10, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_5_10 : ∀ c : Fin 17, (10 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![5, 10, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_6_10 : ∀ c : Fin 17, (10 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![6, 10, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_7_10 : ∀ c : Fin 17, (10 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![7, 10, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_8_10 : ∀ c : Fin 17, (10 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![8, 10, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_9_10 : ∀ c : Fin 17, (10 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![9, 10, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_0_11 : ∀ c : Fin 17, (11 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![0, 11, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_1_11 : ∀ c : Fin 17, (11 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![1, 11, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_2_11 : ∀ c : Fin 17, (11 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![2, 11, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_3_11 : ∀ c : Fin 17, (11 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![3, 11, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_4_11 : ∀ c : Fin 17, (11 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![4, 11, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_5_11 : ∀ c : Fin 17, (11 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![5, 11, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_6_11 : ∀ c : Fin 17, (11 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![6, 11, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_7_11 : ∀ c : Fin 17, (11 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![7, 11, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_8_11 : ∀ c : Fin 17, (11 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![8, 11, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_9_11 : ∀ c : Fin 17, (11 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![9, 11, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_10_11 : ∀ c : Fin 17, (11 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![10, 11, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_0_12 : ∀ c : Fin 17, (12 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![0, 12, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_1_12 : ∀ c : Fin 17, (12 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![1, 12, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_2_12 : ∀ c : Fin 17, (12 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![2, 12, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_3_12 : ∀ c : Fin 17, (12 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![3, 12, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_4_12 : ∀ c : Fin 17, (12 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![4, 12, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_5_12 : ∀ c : Fin 17, (12 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![5, 12, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_6_12 : ∀ c : Fin 17, (12 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![6, 12, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_7_12 : ∀ c : Fin 17, (12 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![7, 12, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_8_12 : ∀ c : Fin 17, (12 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![8, 12, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_9_12 : ∀ c : Fin 17, (12 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![9, 12, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_10_12 : ∀ c : Fin 17, (12 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![10, 12, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem pair_11_12 : ∀ c : Fin 17, (12 : Fin 17) < c →
    ∀ d : Fin 17, c < d → ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![11, 12, (c.val : ZMod 17), d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  decide +kernel

end Erdos142Cyclic17
