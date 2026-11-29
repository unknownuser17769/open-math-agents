import PrimeMask

/-! Rounded and iterated forms of the prime cyclic-mask construction. -/

namespace Erdos142PrimeMask

open Finset Erdos142 PartialCycleSupport Erdos142PrimePartialCycle

theorem mask_dilation_rounded (k p m N : ℕ) (hp : p.Prime) (hm : 1 ≤ m)
    (hk : m * p ≤ k) (T : Finset (ZMod p))
    (hT : ∀ a d : ZMod p, d ≠ 0 → ∃ i : Fin m, a + (i.val : ZMod p) * d ∉ T) :
    (p - 1) * r k N + (T.card * r k N + p - 1) / p ≤ r k (p * N) := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hp2 := hp.two_le
  obtain ⟨A, hA, hfree, hcard⟩ := exists_maximizer (by nlinarith : 1 < k) N
  obtain ⟨t, ht⟩ := exists_heavy_modular_mask A hp.pos T
  let P (x : ℕ) : Prop := (x : ZMod p) + t ∈ T
  have mask : ∀ a d : ℕ, d % p ≠ 0 → ¬ ∀ j < m, P (a + j * d) := by
    intro a d hd hall
    have hdz : (d : ZMod p) ≠ 0 := by
      intro hz
      exact hd (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff d p).mp hz))
    obtain ⟨i, hi⟩ := hT ((a : ZMod p) + t) (d : ZMod p) hdz
    apply hi
    have hh := hall i.val i.isLt
    simpa [P, Nat.cast_add, Nat.cast_mul, add_assoc, add_left_comm, add_comm] using hh
  change T.card * A.card ≤ p * (A.filter P).card at ht
  have hc := (ceilDiv_le_iff_le_mul hp.pos).mpr ht
  change (T.card * A.card + p - 1) / p ≤ (A.filter P).card at hc
  have hb := card_le_r (expand_subset (P := P) hp.one_lt hA)
    (expand_free hp.one_lt hm hk (prime_completeResidues hp) mask hA hfree)
  rw [expand_card hp.one_lt hA, ← hcard] at hb
  rw [← hcard] at hc
  exact (Nat.add_le_add_left hc _).trans hb

theorem iterate_of_dilation {f : ℕ → ℕ} {p q : ℕ}
    (h : ∀ N, q * f N ≤ p * f (p * N)) (N j : ℕ) :
    q ^ j * f N ≤ p ^ j * f (p ^ j * N) := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      _ = q * (q ^ j * f N) := by ring
      _ ≤ q * (p ^ j * f (p ^ j * N)) := Nat.mul_le_mul_left q ih
      _ = p ^ j * (q * f (p ^ j * N)) := by ring
      _ ≤ p ^ j * (p * f (p * (p ^ j * N))) := Nat.mul_le_mul_left _ (h _)
      _ = _ := by
        rw [pow_succ']
        rw [show p * (p ^ j * N) = p * p ^ j * N by ring]
        ring

theorem mask_dilation_iterate (k p m N j : ℕ) (hp : p.Prime) (hm : 1 ≤ m)
    (hk : m * p ≤ k) (T : Finset (ZMod p))
    (hT : ∀ a d : ZMod p, d ≠ 0 → ∃ i : Fin m, a + (i.val : ZMod p) * d ∉ T) :
    (p * (p - 1) + T.card) ^ j * r k N ≤ p ^ j * r k (p ^ j * N) :=
  iterate_of_dilation (fun M => mask_dilation k p m M hp hm hk T hT) N j

theorem complement_dilation (k p N : ℕ) (hp : p.Prime) (hk : p * p ≤ k) :
    (p * p - 1) * r k N ≤ p * r k (p * N) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let T : Finset (ZMod p) := univ.erase 0
  have free : ∀ a d : ZMod p, d ≠ 0 → ∃ i : Fin p,
      a + (i.val : ZMod p) * d ∉ T := by
    intro a d hd
    let i : ZMod p := -a / d
    refine ⟨⟨i.val, ZMod.val_lt i⟩, ?_⟩
    have hz : a + (i.val : ZMod p) * d = 0 := by
      rw [ZMod.natCast_zmod_val]
      dsimp [i]
      field_simp
      ring
    rw [hz]
    simp [T]
  have hcard : T.card = p - 1 := by simp [T]
  have h := mask_dilation k p p N hp (by have := hp.two_le; omega) hk T free
  rw [hcard] at h
  have hp0 := hp.pos
  have hpp : p ≤ p * p := Nat.le_mul_of_pos_right p hp0
  have heq : p * (p - 1) + (p - 1) = p * p - 1 := by
    rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  rwa [heq] at h

end Erdos142PrimeMask

