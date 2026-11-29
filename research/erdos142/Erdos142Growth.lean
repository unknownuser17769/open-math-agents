import RothBridge
import RothPowerObstruction

/-! Classical growth obstructions in the exact interval convention of Erdos 142.
-- uses note #183034
The strategy uses Behrend and Roth; see RothPowerObstruction for attribution.
-/
namespace Erdos142Growth
open Asymptotics Filter Real Erdos142RothBridge

theorem eventually_rpow_le (b : ℝ) (hb : b < 1) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ)^b ≤ (Erdos142.r 3 N : ℝ) := by
  simpa only [r_three_eq_roth] using RothPowerObstruction.eventually_rpow_le b hb

theorem not_isTheta_rpow (a : ℝ) :
    ¬ (fun N : ℕ => (Erdos142.r 3 N : ℝ)) =Θ[atTop] (fun N : ℕ => (N : ℝ)^a) := by
  simpa only [r_three_eq_roth] using RothPowerObstruction.not_isTheta_rpow a

theorem logarithmic_order :
    Tendsto (fun N : ℕ => log (Erdos142.r 3 N : ℝ) / log (N : ℝ)) atTop (nhds 1) := by
  simpa only [r_three_eq_roth] using RothPowerObstruction.logarithmic_order

end Erdos142Growth
