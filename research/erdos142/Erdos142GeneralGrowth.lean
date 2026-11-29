import RothBridge
import RothPowerObstruction

/-! Classical Behrend growth for all progression lengths at least three.
The only analytic input is the attributed Behrend/Roth helper; no new
asymptotic formula is claimed. -- uses note #183034
-/
namespace Erdos142GeneralGrowth
open Finset Erdos142 PartialCycleSupport Filter Real Asymptotics Erdos142RothBridge

theorem monotone_length {k l N : ℕ} (hk : 1 < k) (hkl : k ≤ l) : r k N ≤ r l N := by
  obtain ⟨S, hS, hfree, hr⟩ := exists_maximizer hk N
  have hl : 1 < l := lt_of_lt_of_le hk hkl
  have hf : (S : Set ℕ).IsAPOfLengthFree l := by
    apply (apFree_iff hl).mpr
    rintro ⟨a, d, hd, hm⟩
    exact (apFree_iff hk).mp hfree ⟨a, d, hd, fun i hi => hm i (lt_of_lt_of_le hi hkl)⟩
  rw [hr]
  exact card_le_r hS hf

theorem le_interval {k N : ℕ} (hk : 1 < k) : r k N ≤ N := by
  obtain ⟨S, hS, hfree, hr⟩ := exists_maximizer hk N
  rw [hr]
  simpa using card_le_card hS

theorem eventually_rpow_le (k : ℕ) (hk : 3 ≤ k) (b : ℝ) (hb : b < 1) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ)^b ≤ (r k N : ℝ) := by
  filter_upwards [RothPowerObstruction.eventually_rpow_le b hb] with N hN
  have h3 : (N : ℝ)^b ≤ (r 3 N : ℝ) := by simpa only [r_three_eq_roth] using hN
  exact h3.trans (by exact_mod_cast monotone_length (N := N) (by decide : 1 < 3) hk)

theorem logarithmic_order (k : ℕ) (hk : 3 ≤ k) :
    Tendsto (fun N : ℕ => log (r k N : ℝ) / log (N : ℝ)) atTop (nhds 1) := by
  apply tendsto_order.2
  constructor
  · intro l hl
    let b := (l+1)/2
    have hlb : l < b := by dsimp [b]; linarith
    have hb : b < 1 := by dsimp [b]; linarith
    filter_upwards [eventually_rpow_le k hk b hb, eventually_ge_atTop 2] with N hp hN
    have hn1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have hn : (0 : ℝ) < N := lt_trans zero_lt_one hn1
    have hlog := log_le_log (rpow_pos_of_pos hn b) hp
    rw [log_rpow hn] at hlog
    exact lt_of_lt_of_le hlb ((le_div_iff₀ (log_pos hn1)).2 (by nlinarith))
  · intro u hu
    filter_upwards [eventually_rpow_le k hk 0 (by norm_num), eventually_ge_atTop 2] with N hp hN
    have hn1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have hr : 0 < (r k N : ℝ) := by rw [rpow_zero] at hp; linarith
    have hlog := log_le_log hr (show (r k N : ℝ) ≤ (N : ℝ) by
      exact_mod_cast le_interval (N := N) (by omega : 1 < k))
    exact lt_of_le_of_lt ((div_le_iff₀ (log_pos hn1)).2 (by simpa using hlog)) hu

theorem not_isBigO_rpow (k : ℕ) (hk : 3 ≤ k) (a : ℝ) (ha : a < 1) :
    ¬ (fun N : ℕ => (r k N : ℝ)) =O[atTop] (fun N : ℕ => (N : ℝ)^a) := by
  intro h
  let b := (a+1)/2
  have hab : a < b := by dsimp [b]; linarith
  have hb : b < 1 := by dsimp [b]; linarith
  obtain ⟨C, hC, hbound⟩ := h.exists_pos
  have ht : Tendsto (fun N : ℕ => (N : ℝ)^(b-a)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < b-a)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hp, hbo, hbig, hN⟩ :=
    ((eventually_rpow_le k hk b hb).and (hbound.bound.and
      ((ht.eventually_gt_atTop C).and (eventually_ge_atTop 1)))).exists
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hbo' : (r k N : ℝ) ≤ C*(N : ℝ)^a := by
    simpa only [RCLike.norm_natCast, Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos hn a)] using hbo
  have he : (N : ℝ)^b = (N : ℝ)^a*(N : ℝ)^(b-a) := by
    rw [← rpow_add hn]; congr 1; ring
  rw [he] at hp
  have := mul_lt_mul_of_pos_left hbig (rpow_pos_of_pos hn a)
  nlinarith

end Erdos142GeneralGrowth
