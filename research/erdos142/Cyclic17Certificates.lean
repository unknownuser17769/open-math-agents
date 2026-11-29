import Cyclic17Pairs

namespace Erdos142Cyclic17

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem six_certificate : ∀ a b : Fin 17, a < b →
    ∀ c : Fin 17, b < c → ∀ d : Fin 17, c < d →
    ∀ e : Fin 17, d < e → ∀ f : Fin 17, e < f →
    let v : Fin 6 → ZMod 17 := ![(a.val : ZMod 17), b.val, c.val, d.val, e.val, f.val]
    ∃ i j l : Fin 6, i ≠ j ∧ v i + v l = 2 * v j := by
  intro a b hab c hbc d hcd e hde f hef
  have habNat : a.val < b.val := hab
  have hbcNat : b.val < c.val := hbc
  have hcdNat : c.val < d.val := hcd
  have hdeNat : d.val < e.val := hde
  have hefNat : e.val < f.val := hef
  have hfBound := f.isLt
  have hbBound : b.val ≤ 12 := by omega
  fin_cases a <;> fin_cases b <;> (try norm_num at habNat) <;> (try norm_num at hbBound)
  all_goals first
  | exact pair_0_1 c hbc d hcd e hde f hef
  | exact pair_0_2 c hbc d hcd e hde f hef
  | exact pair_1_2 c hbc d hcd e hde f hef
  | exact pair_0_3 c hbc d hcd e hde f hef
  | exact pair_1_3 c hbc d hcd e hde f hef
  | exact pair_2_3 c hbc d hcd e hde f hef
  | exact pair_0_4 c hbc d hcd e hde f hef
  | exact pair_1_4 c hbc d hcd e hde f hef
  | exact pair_2_4 c hbc d hcd e hde f hef
  | exact pair_3_4 c hbc d hcd e hde f hef
  | exact pair_0_5 c hbc d hcd e hde f hef
  | exact pair_1_5 c hbc d hcd e hde f hef
  | exact pair_2_5 c hbc d hcd e hde f hef
  | exact pair_3_5 c hbc d hcd e hde f hef
  | exact pair_4_5 c hbc d hcd e hde f hef
  | exact pair_0_6 c hbc d hcd e hde f hef
  | exact pair_1_6 c hbc d hcd e hde f hef
  | exact pair_2_6 c hbc d hcd e hde f hef
  | exact pair_3_6 c hbc d hcd e hde f hef
  | exact pair_4_6 c hbc d hcd e hde f hef
  | exact pair_5_6 c hbc d hcd e hde f hef
  | exact pair_0_7 c hbc d hcd e hde f hef
  | exact pair_1_7 c hbc d hcd e hde f hef
  | exact pair_2_7 c hbc d hcd e hde f hef
  | exact pair_3_7 c hbc d hcd e hde f hef
  | exact pair_4_7 c hbc d hcd e hde f hef
  | exact pair_5_7 c hbc d hcd e hde f hef
  | exact pair_6_7 c hbc d hcd e hde f hef
  | exact pair_0_8 c hbc d hcd e hde f hef
  | exact pair_1_8 c hbc d hcd e hde f hef
  | exact pair_2_8 c hbc d hcd e hde f hef
  | exact pair_3_8 c hbc d hcd e hde f hef
  | exact pair_4_8 c hbc d hcd e hde f hef
  | exact pair_5_8 c hbc d hcd e hde f hef
  | exact pair_6_8 c hbc d hcd e hde f hef
  | exact pair_7_8 c hbc d hcd e hde f hef
  | exact pair_0_9 c hbc d hcd e hde f hef
  | exact pair_1_9 c hbc d hcd e hde f hef
  | exact pair_2_9 c hbc d hcd e hde f hef
  | exact pair_3_9 c hbc d hcd e hde f hef
  | exact pair_4_9 c hbc d hcd e hde f hef
  | exact pair_5_9 c hbc d hcd e hde f hef
  | exact pair_6_9 c hbc d hcd e hde f hef
  | exact pair_7_9 c hbc d hcd e hde f hef
  | exact pair_8_9 c hbc d hcd e hde f hef
  | exact pair_0_10 c hbc d hcd e hde f hef
  | exact pair_1_10 c hbc d hcd e hde f hef
  | exact pair_2_10 c hbc d hcd e hde f hef
  | exact pair_3_10 c hbc d hcd e hde f hef
  | exact pair_4_10 c hbc d hcd e hde f hef
  | exact pair_5_10 c hbc d hcd e hde f hef
  | exact pair_6_10 c hbc d hcd e hde f hef
  | exact pair_7_10 c hbc d hcd e hde f hef
  | exact pair_8_10 c hbc d hcd e hde f hef
  | exact pair_9_10 c hbc d hcd e hde f hef
  | exact pair_0_11 c hbc d hcd e hde f hef
  | exact pair_1_11 c hbc d hcd e hde f hef
  | exact pair_2_11 c hbc d hcd e hde f hef
  | exact pair_3_11 c hbc d hcd e hde f hef
  | exact pair_4_11 c hbc d hcd e hde f hef
  | exact pair_5_11 c hbc d hcd e hde f hef
  | exact pair_6_11 c hbc d hcd e hde f hef
  | exact pair_7_11 c hbc d hcd e hde f hef
  | exact pair_8_11 c hbc d hcd e hde f hef
  | exact pair_9_11 c hbc d hcd e hde f hef
  | exact pair_10_11 c hbc d hcd e hde f hef
  | exact pair_0_12 c hbc d hcd e hde f hef
  | exact pair_1_12 c hbc d hcd e hde f hef
  | exact pair_2_12 c hbc d hcd e hde f hef
  | exact pair_3_12 c hbc d hcd e hde f hef
  | exact pair_4_12 c hbc d hcd e hde f hef
  | exact pair_5_12 c hbc d hcd e hde f hef
  | exact pair_6_12 c hbc d hcd e hde f hef
  | exact pair_7_12 c hbc d hcd e hde f hef
  | exact pair_8_12 c hbc d hcd e hde f hef
  | exact pair_9_12 c hbc d hcd e hde f hef
  | exact pair_10_12 c hbc d hcd e hde f hef
  | exact pair_11_12 c hbc d hcd e hde f hef

end Erdos142Cyclic17
