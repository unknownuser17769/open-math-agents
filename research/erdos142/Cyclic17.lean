import Cyclic17Certificates
import Mathlib

/-! The sharp maximum size of a three-term-progression-free subset of ZMod 17. -/

namespace Erdos142Cyclic17

open Finset

def Free (T : Finset (ZMod 17)) : Prop :=
  ∀ a d : ZMod 17, d ≠ 0 → ∃ i : Fin 3, a + (i.val : ZMod 17) * d ∉ T

theorem upper (T : Finset (ZMod 17)) (free : Free T) : T.card ≤ 5 := by
  classical
  by_contra! large
  let U : Finset ℕ := T.image ZMod.val
  have hinj : Set.InjOn ZMod.val (T : Set (ZMod 17)) := by
    intro x hx y hy h
    have hx' := ZMod.natCast_zmod_val x
    have hy' := ZMod.natCast_zmod_val y
    rw [h] at hx'
    exact hx'.symm.trans hy'
  have hU : U.card = T.card := card_image_of_injOn hinj
  obtain ⟨V, hVU, hV⟩ := exists_subset_card_eq (show 6 ≤ U.card by omega)
  let f : Fin 6 ↪o ℕ := V.orderEmbOfFin hV
  have mem (i : Fin 6) : (f i : ZMod 17) ∈ T := by
    obtain ⟨x, hx, hv⟩ := mem_image.mp (hVU (V.orderEmbOfFin_mem hV i))
    change x.val = f i at hv
    simpa [← hv, ZMod.natCast_zmod_val] using hx
  have bound (i : Fin 6) : f i < 17 := by
    obtain ⟨x, hx, hv⟩ := mem_image.mp (hVU (V.orderEmbOfFin_mem hV i))
    change x.val = f i at hv
    rw [← hv]
    exact ZMod.val_lt x
  let v (i : Fin 6) : Fin 17 := ⟨f i, bound i⟩
  obtain ⟨i, j, l, hij, heq⟩ := six_certificate (v 0) (v 1)
    (by exact f.strictMono (by decide)) (v 2) (by exact f.strictMono (by decide))
    (v 3) (by exact f.strictMono (by decide)) (v 4) (by exact f.strictMono (by decide))
    (v 5) (by exact f.strictMono (by decide))
  have hv : (![((v 0).val : ZMod 17), (v 1).val, (v 2).val,
      (v 3).val, (v 4).val, (v 5).val] : Fin 6 → ZMod 17) =
      fun x => (f x : ZMod 17) := by
    funext x
    fin_cases x <;> rfl
  rw [hv] at heq
  have different : (f j : ZMod 17) - (f i : ZMod 17) ≠ 0 := by
    intro hz
    have he : (f j : ZMod 17) = (f i : ZMod 17) := sub_eq_zero.mp hz
    have hh := congrArg ZMod.val he
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (bound j), Nat.mod_eq_of_lt (bound i)] at hh
    exact hij (f.injective hh).symm
  obtain ⟨t, ht⟩ := free (f i) ((f j : ZMod 17) - f i) different
  apply ht
  fin_cases t
  · simpa using mem i
  · change (f i : ZMod 17) + 1 * ((f j : ZMod 17) - f i) ∈ T
    have he : (f i : ZMod 17) + ((f j : ZMod 17) - f i) = f j := by ring
    simpa only [one_mul, he] using mem j
  · change (f i : ZMod 17) + 2 * ((f j : ZMod 17) - f i) ∈ T
    have he : (f i : ZMod 17) + 2 * ((f j : ZMod 17) - f i) = f l := by
      linear_combination -heq
    rw [he]
    exact mem l

def witness : Finset (ZMod 17) := {0, 1, 3, 7, 8}

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
theorem lower : witness.card = 5 ∧ Free witness := by
  unfold Free witness
  decide +kernel

theorem sharp : IsGreatest {n : ℕ | ∃ T : Finset (ZMod 17), T.card = n ∧ Free T} 5 := by
  refine ⟨⟨witness, lower.1, lower.2⟩, ?_⟩
  rintro n ⟨T, rfl, hT⟩
  exact upper T hT

end Erdos142Cyclic17
