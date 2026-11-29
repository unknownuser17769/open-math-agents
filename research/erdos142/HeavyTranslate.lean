import Mathlib

/-! A translate of any finite mask captures at least its average share of a finite set. -/

namespace Erdos142PrimePartialCycle

open Finset

theorem exists_heavy_translate {α G : Type*} [DecidableEq α]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset α) (f : α → G) (T : Finset G) :
    ∃ t : G, T.card * A.card ≤ Fintype.card G * (A.filter fun x => f x + t ∈ T).card := by
  classical
  let S := A ×ˢ T
  have hg : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨0⟩
  obtain ⟨t, ht, h⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := S) (t := univ) (f := fun q : α × G => q.2 - f q.1)
    (b := (S.card : ℚ) / Fintype.card G) (fun _ _ => mem_univ _) univ_nonempty (by
      simp only [card_univ, nsmul_eq_mul]
      have hne : (Fintype.card G : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
      field_simp
      exact le_rfl)
  have hcard : (S.filter fun q => q.2 - f q.1 = t).card =
      (A.filter fun x => f x + t ∈ T).card := by
    apply card_bij (fun q _ => q.1)
    · intro q hq
      obtain ⟨hq, he⟩ := mem_filter.mp hq
      obtain ⟨hx, hy⟩ := mem_product.mp hq
      apply mem_filter.mpr
      refine ⟨hx, ?_⟩
      have he' : f q.1 + t = q.2 := by rw [← he]; abel
      rwa [he']
    · intro q hq r hr he
      have hq' := (mem_filter.mp hq).2
      have hr' := (mem_filter.mp hr).2
      apply Prod.ext he
      have hc : q.2 - f q.1 = r.2 - f q.1 := by rw [hq', he, hr']
      simpa using congrArg (fun z : G => z + f q.1) hc
    · intro x hx
      obtain ⟨hx, hm⟩ := mem_filter.mp hx
      refine ⟨(x, f x + t), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hm⟩, ?_⟩, rfl⟩
      simp
  have hgq : 0 < (Fintype.card G : ℚ) := by exact_mod_cast hg
  have hh := (div_le_iff₀ hgq).mp h
  rw [hcard] at hh
  have hs : S.card = A.card * T.card := card_product _ _
  rw [hs] at hh
  refine ⟨t, ?_⟩
  have hh' : A.card * T.card ≤ (A.filter fun x => f x + t ∈ T).card * Fintype.card G := by
    exact_mod_cast hh
  nlinarith

theorem exists_heavy_modular_mask (A : Finset ℕ) {p : ℕ} (hp : 0 < p)
    (T : Finset (ZMod p)) :
    ∃ t : ZMod p, T.card * A.card ≤
      p * (A.filter fun x : ℕ => (x : ZMod p) + t ∈ T).card := by
  letI : NeZero p := ⟨hp.ne'⟩
  simpa using exists_heavy_translate A (fun x : ℕ => (x : ZMod p)) T

end Erdos142PrimePartialCycle

