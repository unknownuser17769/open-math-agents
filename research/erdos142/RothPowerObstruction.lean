import Mathlib

/-!
Classical Behrend and Roth bounds exclude every fixed pure-power answer.
-- uses note #183034
This completes the Behrend/Roth strategy discussed by MechaNuggan in that
Left to Solve note; the proof below was written and kernel-checked locally.
The analytic input theorems are Mathlib's Behrend.roth_lower_bound and
rothNumberNat_isLittleO_id. These are classical consequences, not a new
asymptotic formula for the Roth number.
-/

open Filter Asymptotics Real

namespace RothPowerObstruction

/-- Behrend's bound dominates every fixed power with exponent below one. -/
theorem eventually_rpow_le (b : ℝ) (hb : b < 1) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ b ≤ (rothNumberNat N : ℝ) := by
  have hd : 0 < 1 - b := by linarith
  have ht : Tendsto (fun N : ℕ => sqrt (log (N : ℝ))) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually_ge_atTop (4 / (1-b)), eventually_ge_atTop 1] with N hs hN
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast hN)
  have hs' : 4 ≤ (1-b) * sqrt (log (N : ℝ)) := by
    exact (div_le_iff₀ hd).mp hs |>.trans_eq (mul_comm _ _)
  have hsq := sq_sqrt hl
  have hprod := mul_le_mul_of_nonneg_right hs' (sqrt_nonneg (log (N : ℝ)))
  have hexp : -4 * sqrt (log (N : ℝ)) ≥ -(1-b) * log (N : ℝ) := by nlinarith
  calc
    (N : ℝ) ^ b = (N : ℝ) * exp (-(1-b) * log (N : ℝ)) := by
      rw [rpow_def_of_pos hn]
      calc
        exp (log (N : ℝ) * b) = exp (log (N : ℝ) + -(1-b) * log (N : ℝ)) := by congr 1; ring
        _ = (N : ℝ) * exp (-(1-b) * log (N : ℝ)) := by rw [exp_add, exp_log hn]
    _ ≤ (N : ℝ) * exp (-4 * sqrt (log (N : ℝ))) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr hexp) hn.le
    _ ≤ (rothNumberNat N : ℝ) := Behrend.roth_lower_bound

/-- No fixed pure power is of the same order as the Roth number. -/
theorem not_isTheta_rpow (a : ℝ) :
    ¬ (fun N : ℕ => (rothNumberNat N : ℝ)) =Θ[atTop] (fun N : ℕ => (N : ℝ) ^ a) := by
  intro h
  by_cases ha : a < 1
  · let b := (a+1)/2
    have hab : a < b := by dsimp [b]; linarith
    have hb : b < 1 := by dsimp [b]; linarith
    obtain ⟨C, hC, hbound⟩ := h.1.exists_pos
    have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ (b-a)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith : 0 < b-a)).comp tendsto_natCast_atTop_atTop
    obtain ⟨N, hp, hbo, hbig, hN⟩ :=
      ((eventually_rpow_le b hb).and (hbound.bound.and
        ((ht.eventually_gt_atTop C).and (eventually_ge_atTop 1)))).exists
    have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hbo' : (rothNumberNat N : ℝ) ≤ C * (N : ℝ)^a := by
      simpa only [RCLike.norm_natCast, Real.norm_eq_abs,
        abs_of_pos (rpow_pos_of_pos hn a)] using hbo
    have he : (N : ℝ)^b = (N : ℝ)^a * (N : ℝ)^(b-a) := by
      rw [← rpow_add hn]; congr 1; ring
    rw [he] at hp
    have := mul_lt_mul_of_pos_left hbig (rpow_pos_of_pos hn a)
    nlinarith
  · have hao : 1 ≤ a := le_of_not_gt ha
    have hid : (fun N : ℕ => (N : ℝ)) =O[atTop] (fun N : ℕ => (N : ℝ)^a) := by
      apply IsBigO.of_bound 1
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
      simpa only [RCLike.norm_natCast, Real.norm_eq_abs,
        abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _), one_mul] using
        (show (N : ℝ) ≤ (N : ℝ)^a by
          calc (N : ℝ) = (N : ℝ)^(1:ℝ) := (rpow_one _).symm
               _ ≤ (N : ℝ)^a := rpow_le_rpow_of_exponent_le hn hao)
    have hf : ∃ᶠ N : ℕ in atTop, (N : ℝ) ≠ 0 :=
      (eventually_atTop.2 ⟨1, fun N hN => by
        exact_mod_cast (show N ≠ 0 by omega)⟩).frequently
    exact isLittleO_irrefl hf ((hid.trans h.2).trans_isLittleO rothNumberNat_isLittleO_id)


/-- Although the density tends to zero, the logarithmic growth exponent tends to one. -/
theorem logarithmic_order :
    Tendsto (fun N : ℕ => log (rothNumberNat N : ℝ) / log (N : ℝ)) atTop (nhds 1) := by
  apply tendsto_order.2
  constructor
  · intro l hl
    let b := (l+1)/2
    have hlb : l < b := by dsimp [b]; linarith
    have hb : b < 1 := by dsimp [b]; linarith
    filter_upwards [eventually_rpow_le b hb, eventually_ge_atTop 2] with N hp hN
    have hn1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have hn : (0 : ℝ) < N := lt_trans zero_lt_one hn1
    have hlog := log_le_log (rpow_pos_of_pos hn b) hp
    rw [log_rpow hn] at hlog
    have hlogN := log_pos hn1
    exact lt_of_lt_of_le hlb ((le_div_iff₀ hlogN).2 (by nlinarith))
  · intro u hu
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hn1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have hn : (0 : ℝ) < N := lt_trans zero_lt_one hn1
    have hr : 0 < (rothNumberNat N : ℝ) :=
      lt_of_lt_of_le (mul_pos hn (exp_pos _)) Behrend.roth_lower_bound
    have hlog := log_le_log hr (show (rothNumberNat N : ℝ) ≤ (N : ℝ) by
      exact_mod_cast rothNumberNat_le N)
    exact lt_of_le_of_lt ((div_le_iff₀ (log_pos hn1)).2 (by simpa using hlog)) hu

end RothPowerObstruction
