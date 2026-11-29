import RothBridge
import Mathlib.Combinatorics.Additive.AP.Three.Defs

/-! The classical two-digit product construction for three-term-AP-free sets.
The base 2*M-1 prevents carries in sums of two low digits.
The exact occupied interval has length (2*M-1)*(N-1)+M.
This is a lower bound, not an asymptotic formula for Erdos 142.
-/
namespace Erdos142DigitProduct
open Finset Erdos142RothBridge

theorem roth_product (M N : ℕ) (hM : 0 < M) :
    rothNumberNat M * rothNumberNat N ≤ rothNumberNat ((2*M-1)*(N-1)+M) := by
  classical
  obtain ⟨S, hS, hcS, hfS⟩ := rothNumberNat_spec M
  obtain ⟨T, hT, hcT, hfT⟩ := rothNumberNat_spec N
  let code (x : ℕ × ℕ) := x.1 + (2*M-1)*x.2
  let U := (S.product T).image code
  have low (x : ℕ × ℕ) (hx : x ∈ S.product T) : x.1 < M :=
    mem_range.mp (hS (mem_product.mp hx).1)
  have high (x : ℕ × ℕ) (hx : x ∈ S.product T) : x.2 < N :=
    mem_range.mp (hT (mem_product.mp hx).2)
  have inj : Set.InjOn code (S.product T : Finset (ℕ × ℕ)) := by
    intro x hx y hy he
    have hxm : x.1 < (2*M-1) := by have := low x hx; omega
    have hym : y.1 < (2*M-1) := by have := low y hy; omega
    have hmod := congrArg (fun z => z % ((2*M-1))) he
    have hxy : x.1 = y.1 := by
      simpa [code, Nat.add_mod, Nat.mod_eq_of_lt hxm, Nat.mod_eq_of_lt hym] using hmod
    have hyx : x.2 = y.2 := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < (2*M-1) by omega)
      exact Nat.add_left_cancel (by simpa only [code, hxy] using he)
    exact Prod.ext hxy hyx
  have hcard : U.card = rothNumberNat M * rothNumberNat N := by
    dsimp only [U]
    rw [card_image_of_injOn inj, Finset.product_eq_sprod, Finset.card_product, hcS, hcT]
  have hU : U ⊆ range ((2*M-1)*(N-1)+M) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    apply mem_range.mpr
    have ha := low x hx
    have hb := high x hx
    have hxN : x.2 ≤ N-1 := by omega
    have hmono := Nat.mul_le_mul_left (2*M-1) hxN
    dsimp [code]
    nlinarith
  have hfree : ThreeAPFree (U : Set ℕ) := by
    apply threeAPFree_iff_eq_right.mpr
    intro x hx y hy z hz he
    obtain ⟨⟨a,u⟩, hau, rfl⟩ := mem_image.mp hx
    obtain ⟨⟨b,v⟩, hbv, rfl⟩ := mem_image.mp hy
    obtain ⟨⟨c,w⟩, hcw, rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hu⟩ := mem_product.mp hau
    obtain ⟨hb,hv⟩ := mem_product.mp hbv
    obtain ⟨hc,hw⟩ := mem_product.mp hcw
    have haM := mem_range.mp (hS ha)
    have hbM := mem_range.mp (hS hb)
    have hcM := mem_range.mp (hS hc)
    have ham : a < (2*M-1) := by omega
    have hbm : b < (2*M-1) := by omega
    have hcm : c < (2*M-1) := by omega
    have hac : a+c < (2*M-1) := by omega
    have hbb : b+b < (2*M-1) := by omega
    have hmod := congrArg (fun z => z % ((2*M-1))) he
    have hlo : a+c = b+b := by
      simpa [code, Nat.add_mod, Nat.mod_eq_of_lt ham, Nat.mod_eq_of_lt hbm,
        Nat.mod_eq_of_lt hcm, Nat.mod_eq_of_lt hac, Nat.mod_eq_of_lt hbb] using hmod
    have hac' := threeAPFree_iff_eq_right.mp hfS ha hb hc hlo
    change a = c at hac'
    have hab : a = b := by omega
    have hmul : ((2*M-1))*(u+w) = ((2*M-1))*(v+v) := by dsimp [code] at he; nlinarith
    have hhi : u+w = v+v := Nat.eq_of_mul_eq_mul_left (show 0 < (2*M-1) by omega) hmul
    have huw := threeAPFree_iff_eq_right.mp hfT hu hv hw hhi
    change u = w at huw
    simp only [code, hac', huw]
  rw [← hcard]
  exact hfree.le_addRothNumber hU

theorem interval_product (M N : ℕ) (hM : 0 < M) :
    Erdos142.r 3 M * Erdos142.r 3 N ≤ Erdos142.r 3 ((2*M-1)*(N-1)+M) := by
  simpa only [r_three_eq_roth] using roth_product M N hM


/-- Ambient interval length after repeated two-digit products. -/
def scale (M : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => (2*M-1)*(scale M j-1)+M

theorem scale_pos (M : ℕ) (hM : 0 < M) (j : ℕ) : 1 ≤ scale M j := by
  cases j <;> simp only [scale] <;> omega

theorem scale_formula (M : ℕ) (hM : 0 < M) (j : ℕ) :
    2*scale M j = (2*M-1)^j+1 := by
  induction j with
  | zero => simp [scale]
  | succ j ih =>
    have hL := Nat.sub_add_cancel (scale_pos M hM j)
    have hQ := Nat.sub_add_cancel (show 1 ≤ 2*M by omega)
    have hLm := congrArg (fun x => (2*M-1)*x) hL
    have hIm := congrArg (fun x => (2*M-1)*x) ih
    simp only [scale, pow_succ]
    nlinarith

theorem roth_iterate (M : ℕ) (hM : 0 < M) (j : ℕ) :
    (rothNumberNat M)^j ≤ rothNumberNat (scale M j) := by
  induction j with
  | zero => simp [scale, rothNumberNat_def, addRothNumber_singleton]
  | succ j ih =>
    calc
      (rothNumberNat M)^(j+1) = rothNumberNat M*(rothNumberNat M)^j := by
        rw [pow_succ, Nat.mul_comm]
      _ ≤ rothNumberNat M*rothNumberNat (scale M j) := Nat.mul_le_mul_left _ ih
      _ ≤ rothNumberNat (scale M (j+1)) := roth_product M (scale M j) hM

theorem interval_iterate (M : ℕ) (hM : 0 < M) (j : ℕ) :
    (Erdos142.r 3 M)^j ≤ Erdos142.r 3 (scale M j) := by
  simpa only [r_three_eq_roth] using roth_iterate M hM j

end Erdos142DigitProduct
