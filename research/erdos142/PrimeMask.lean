import PrimeDilation
import HeavyTranslate

/-!
# Prime partial cycles with a cyclic progression-free mask

This generalizes the construction described in Left to Solve note 182995.
The single-residue construction is the special case of a one-point mask.
The structural argument uses the same block decoder and a progression in the
exceptional block endpoints. The averaging step comes from HeavyTranslate.
-/

namespace Erdos142PrimeMask

open Finset Erdos142 PartialCycleSupport Erdos142PrimePartialCycle

def expand (A : Finset ℕ) (p : ℕ) (P : ℕ → Prop) [DecidablePred P] : Finset ℕ :=
  ((Ico 1 p).product A).image (fun q => q.1 + p * (q.2 - 1)) ∪
    (A.filter P).image (fun x => p * x)

private lemma source {A : Finset ℕ} {p z : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hz : z ∈ expand A p P) :
    (∃ e ∈ Ico 1 p, ∃ x ∈ A, z = e + p * (x - 1)) ∨
      ∃ x ∈ A, P x ∧ z = p * x := by
  rcases mem_union.mp hz with hz | hz
  · obtain ⟨q, hq, rfl⟩ := mem_image.mp hz
    exact Or.inl ⟨q.1, (mem_product.mp hq).1, q.2, (mem_product.mp hq).2, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact Or.inr ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2, rfl⟩

private lemma decode {A : Finset ℕ} {p z N : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hp : 1 < p) (hA : A ⊆ Icc 1 N) (hz : z ∈ expand A p P) :
    (z - 1) / p + 1 ∈ A := by
  rcases source hz with ⟨e, he, x, hx, rfl⟩ | ⟨x, hx, -, rfl⟩
  · have he' := mem_Ico.mp he
    have hx' := (mem_Icc.mp (hA hx)).1
    rw [show e + p * (x - 1) - 1 = (e - 1) + p * (x - 1) by omega,
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega : e - 1 < p)]
    simpa [show x - 1 + 1 = x by omega] using hx
  · have hx' := (mem_Icc.mp (hA hx)).1
    have heq : p * x = p * (x - 1) + p := by
      calc
        _ = p * (x - 1 + 1) := by congr 1; omega
        _ = _ := by ring
    rw [show p * x - 1 = (p - 1) + p * (x - 1) by omega,
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega : p - 1 < p)]
    simpa [show x - 1 + 1 = x by omega] using hx

private lemma multiple_source {A : Finset ℕ} {p z : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hz : z ∈ expand A p P) (hzero : z % p = 0) :
    ∃ x ∈ A, P x ∧ z = p * x := by
  rcases source hz with ⟨e, he, x, hx, rfl⟩ | h
  · have he' := mem_Ico.mp he
    have hmod : (e + p * (x - 1)) % p = e := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he'.2]
    omega
  · exact h

theorem expand_subset {A : Finset ℕ} {p N : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hp : 1 < p) (hA : A ⊆ Icc 1 N) : expand A p P ⊆ Icc 1 (p * N) := by
  intro z hz
  rcases source hz with ⟨e, he, x, hx, rfl⟩ | ⟨x, hx, _, rfl⟩
  · have he' := mem_Ico.mp he
    have hx' := mem_Icc.mp (hA hx)
    have hmul : p * x = p * (x - 1) + p := by
      calc
        _ = p * (x - 1 + 1) := by congr 1; omega
        _ = _ := by ring
    have hup := Nat.mul_le_mul_left p hx'.2
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · have hx' := mem_Icc.mp (hA hx)
    exact mem_Icc.mpr ⟨by nlinarith, Nat.mul_le_mul_left p hx'.2⟩

theorem expand_card {A : Finset ℕ} {p N : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hp : 1 < p) (hA : A ⊆ Icc 1 N) :
    (expand A p P).card = (p - 1) * A.card + (A.filter P).card := by
  classical
  have inj : Set.InjOn (fun q : ℕ × ℕ => q.1 + p * (q.2 - 1)) ↑((Ico 1 p).product A) := by
    intro q hq r hr heq
    change q.1 + p * (q.2 - 1) = r.1 + p * (r.2 - 1) at heq
    obtain ⟨he, hx⟩ := mem_product.mp hq
    obtain ⟨hf, hy⟩ := mem_product.mp hr
    have he' := mem_Ico.mp he
    have hf' := mem_Ico.mp hf
    have hd := congrArg (fun z => z % p) heq
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he'.2,
      Nat.mod_eq_of_lt hf'.2] at hd
    have hm : p * (q.2 - 1) = p * (r.2 - 1) := by omega
    have hxy := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) hm
    have hx' := (mem_Icc.mp (hA hx)).1
    have hy' := (mem_Icc.mp (hA hy)).1
    exact Prod.ext hd (by omega)
  have inj' : Set.InjOn (fun x : ℕ => p * x) ↑(A.filter P) := by
    intro x hx y hy heq
    exact Nat.eq_of_mul_eq_mul_left (by omega) heq
  have disj : Disjoint
      (((Ico 1 p).product A).image fun q => q.1 + p * (q.2 - 1))
      ((A.filter P).image fun x => p * x) := by
    apply disjoint_left.mpr
    intro z hz hw
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hz
    obtain ⟨x, hx, heq⟩ := mem_image.mp hw
    have he := mem_Ico.mp (mem_product.mp hq).1
    have hd := congrArg (fun z => z % p) heq
    simp only [Nat.mul_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he.2] at hd
    omega
  rw [expand, card_union_of_disjoint disj, card_image_of_injOn inj,
    card_image_of_injOn inj', product_eq_sprod, card_product, Nat.card_Ico]

theorem expand_free {A : Finset ℕ} {k p m N : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hp : 1 < p) (hm : 1 ≤ m) (hk : m * p ≤ k)
    (complete : completeResidues p)
    (mask : ∀ a d : ℕ, d % p ≠ 0 → ¬ ∀ j < m, P (a + j * d))
    (hA : A ⊆ Icc 1 N) (freeA : (A : Set ℕ).IsAPOfLengthFree k) :
    (expand A p P : Set ℕ).IsAPOfLengthFree k := by
  have hp0 : 0 < p := by omega
  have hk2 : 1 < k := by nlinarith
  rw [apFree_iff hk2]
  rintro ⟨a, d, hd, hall⟩
  by_cases hdiv : d % p = 0
  · obtain ⟨e, rfl⟩ := Nat.dvd_of_mod_eq_zero hdiv
    have he : 0 < e := by nlinarith
    have ha : 0 < a := by
      have h := (mem_Icc.mp (expand_subset hp hA (hall 0 (by omega)))).1
      omega
    apply (apFree_iff hk2).mp freeA
    refine ⟨(a - 1) / p + 1, e, he, fun i hi => ?_⟩
    have hc := decode hp hA (hall i hi)
    have heq : (a + i * (p * e) - 1) / p + 1 = (a - 1) / p + 1 + i * e := by
      rw [show i * (p * e) = p * (i * e) by ring,
        show a + p * (i * e) - 1 = (a - 1) + p * (i * e) by omega,
        Nat.add_mul_div_left _ _ hp0]
      omega
    rwa [heq] at hc
  · obtain ⟨i, hi, hzero⟩ := complete a d hdiv
    have hpk : p ≤ k := by nlinarith
    obtain ⟨x, hx, hpx, hex⟩ := multiple_source (hall i (by omega)) hzero
    apply mask x d hdiv
    intro j hj
    have hjk : i + j * p < k := by nlinarith
    have hz : (a + (i + j * p) * d) % p = 0 := by
      rw [show a + (i + j * p) * d = (a + i * d) + p * (j * d) by ring,
        Nat.add_mod, hzero, Nat.mul_mod]
      simp
    obtain ⟨y, hy, hpy, hey⟩ := multiple_source (hall (i + j * p) hjk) hz
    have hxy : y = x + j * d := by
      apply Nat.eq_of_mul_eq_mul_left hp0
      calc
        p * y = a + (i + j * p) * d := hey.symm
        _ = (a + i * d) + p * (j * d) := by ring
        _ = p * x + p * (j * d) := by rw [hex]
        _ = p * (x + j * d) := by ring
    rwa [hxy] at hpy

theorem mask_dilation (k p m N : ℕ) (hp : p.Prime) (hm : 1 ≤ m)
    (hk : m * p ≤ k) (T : Finset (ZMod p))
    (hT : ∀ a d : ZMod p, d ≠ 0 → ∃ i : Fin m, a + (i.val : ZMod p) * d ∉ T) :
    (p * (p - 1) + T.card) * r k N ≤ p * r k (p * N) := by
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
  have hbound := card_le_r (expand_subset (P := P) hp.one_lt hA)
    (expand_free hp.one_lt hm hk (prime_completeResidues hp) mask hA hfree)
  rw [expand_card hp.one_lt hA, ← hcard] at hbound
  change T.card * A.card ≤ p * (A.filter P).card at ht
  rw [← hcard] at ht
  have hmul := Nat.mul_le_mul_left p hbound
  nlinarith

end Erdos142PrimeMask

