import PrimeDilation
import Mathlib.Combinatorics.Additive.AP.Three.Defs

/-! Identifies the interval convention in Erdos 142 with Mathlib's Roth number.
The support lemmas imported from PrimeDilation retain their original attribution.
-/
namespace Erdos142RothBridge
open Finset Erdos142 PartialCycleSupport

theorem apFree_three_iff (A : Set ℕ) : A.IsAPOfLengthFree 3 ↔ ThreeAPFree A := by
  have hf : A.IsAPOfLengthFree 3 ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 3, a+i*d ∈ A := by
    simpa using (apFree_iff (A := A) (by decide : 1 < 3))
  rw [hf, threeAPFree_iff_eq_right]
  constructor
  · intro h a ha b hb c hc heq
    rcases lt_trichotomy a c with hac | hac | hac
    · exfalso
      apply h
      refine ⟨a, b-a, by omega, ?_⟩
      intro i hi
      interval_cases i <;> try simp only [zero_mul, add_zero, one_mul]
      · exact ha
      · convert hb using 1 <;> omega
      · convert hc using 1 <;> omega
    · exact hac
    · exfalso
      apply h
      refine ⟨c, b-c, by omega, ?_⟩
      intro i hi
      interval_cases i <;> try simp only [zero_mul, add_zero, one_mul]
      · exact hc
      · convert hb using 1 <;> omega
      · convert ha using 1 <;> omega
  · intro h
    rintro ⟨a, d, hd, hm⟩
    have h0 := hm 0 (by decide)
    have h1 := hm 1 (by decide)
    have h2 := hm 2 (by decide)
    have he := h h0 h1 h2 (by omega)
    omega

theorem r_three_eq_roth (N : ℕ) : r 3 N = rothNumberNat N := by
  have hI : Icc 1 N = Ico 1 (N+1) := by ext x; simp only [mem_Icc, mem_Ico]; omega
  have hR : addRothNumber (Icc 1 N) = rothNumberNat N := by
    rw [hI, addRothNumber_Ico]
    simp
  apply le_antisymm
  · obtain ⟨S, hS, hfree, hr⟩ := exists_maximizer (by decide : 1 < 3) N
    rw [hr, ← hR]
    exact ((apFree_three_iff _).mp hfree).le_addRothNumber hS
  · obtain ⟨T, hT, hc, hf⟩ := addRothNumber_spec (Icc 1 N)
    rw [← hR, ← hc]
    exact card_le_r hT ((apFree_three_iff _).mpr hf)

end Erdos142RothBridge
