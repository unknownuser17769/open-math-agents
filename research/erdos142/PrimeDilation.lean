import FormalConjectures.ErdosProblems.«142»

/-!
# A prime-dilation lower bound for progression-free sets

For a prime p and k >= 2p, this file proves
  (p*p-p+1) * r k N <= p * r k (p*N).
In particular, 3 * r k N <= 2 * r k (2*N) for k >= 4.

The partial-cycle construction and AP-freeness argument are due to dwilfand-sys,
Left to Solve note 182995, source commit 1d6f80119e817e1a1993cb2715c1242cf0001507:
https://github.com/dwilfand-sys/open-math-agents/blob/1d6f80119e817e1a1993cb2715c1242cf0001507/proofs/ResearchErdos142PrimePartialCycle.R1.H1.lean

The extremizer support lemmas come from the accepted R3 reduction by mucoucah:
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos142.erdos_142.variants.lower.R3.lean

The cardinality, averaging, modular coverage and extremal recurrence proofs were
added by unknownuser17769 using Codex. This is a construction bound; it does not
determine the asymptotic order requested in Erdos142.erdos_142.variants.isTheta.

Licensed under Apache-2.0, following the source repositories.
Checked against Lean 4.33.1, formal-conjectures commit
9097e2f90e66d2f6244209cb1c07f7120d17ec53.
-/

namespace PartialCycleSupport
open Asymptotics Erdos142 Filter Real
lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, (apFree_iff hk).mpr ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU


end PartialCycleSupport

namespace Erdos142PrimePartialCycle
open Finset Erdos142
def completeResidues (p : ℕ) : Prop :=
  ∀ a d : ℕ, d % p ≠ 0 → ∃ i < p, (a + i * d) % p = 0

def partialCycle (A : Finset ℕ) (p t : ℕ) : Finset ℕ :=
  ((Ico 1 p).product A).image (fun q => q.1 + p * (q.2 - 1)) ∪
    (A.filter fun x => x % p = t).image (fun x => p * x)


end Erdos142PrimePartialCycle

namespace Erdos142PrimePartialCycle

open Finset Erdos142 PartialCycleSupport

private lemma mem_partialCycle_source {A : Finset ℕ} {p t z : ℕ}
    (hz : z ∈ partialCycle A p t) :
    (∃ e ∈ Ico 1 p, ∃ x ∈ A, z = e + p * (x - 1)) ∨
      ∃ x ∈ A, x % p = t ∧ z = p * x := by
  rw [partialCycle, mem_union] at hz
  rcases hz with hz | hz
  · obtain ⟨q, hq, rfl⟩ := mem_image.mp hz
    exact Or.inl ⟨q.1, (mem_product.mp hq).1, q.2, (mem_product.mp hq).2, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact Or.inr ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2, rfl⟩

private lemma decode_mem {A : Finset ℕ} {p t z N : ℕ} (hp : 1 < p)
    (hA : A ⊆ Icc 1 N)
    (hz : z ∈ partialCycle A p t) : (z - 1) / p + 1 ∈ A := by
  rcases mem_partialCycle_source hz with ⟨e, he, x, hx, rfl⟩ | ⟨x, hx, -, rfl⟩
  · have he' := mem_Ico.mp he
    have hxp : 0 < x := by
      by_contra! h
      have : x = 0 := by omega
      subst x
      have := (mem_Icc.mp (hA hx)).1
      omega
    have hcalc : (e + p * (x - 1) - 1) / p = x - 1 := by
      rw [show e + p * (x - 1) - 1 = (e - 1) + p * (x - 1) by omega,
        Nat.add_mul_div_left _ _ (by omega)]
      have : (e - 1) / p = 0 := Nat.div_eq_of_lt (by omega)
      omega
    rw [hcalc, show x - 1 + 1 = x by omega]
    exact hx
  · have hxp : 0 < x := by
      by_contra! h
      have : x = 0 := by omega
      subst x
      have := (mem_Icc.mp (hA hx)).1
      omega
    have hcalc : (p * x - 1) / p = x - 1 := by
      have hmul : p * x = p * (x - 1) + p := by
        calc
          p * x = p * ((x - 1) + 1) := by congr 1 <;> omega
          _ = p * (x - 1) + p := by ring
      rw [show p * x - 1 = (p - 1) + p * (x - 1) by omega,
        Nat.add_mul_div_left _ _ (by omega)]
      have : (p - 1) / p = 0 := Nat.div_eq_of_lt (by omega)
      omega
    rw [hcalc, show x - 1 + 1 = x by omega]
    exact hx

private lemma multiple_source {A : Finset ℕ} {p t z : ℕ}
    (hz : z ∈ partialCycle A p t) (hzero : z % p = 0) :
    ∃ x ∈ A, x % p = t ∧ z = p * x := by
  rcases mem_partialCycle_source hz with hcore | hextra
  · obtain ⟨e, he, x, hx, rfl⟩ := hcore
    have he' := mem_Ico.mp he
    have : (e + p * (x - 1)) % p = e := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he'.2]
    omega
  · exact hextra

theorem partialCycle_free {A : Finset ℕ} {k p t N : ℕ}
    (hp : 1 < p) (hk : 2 * p ≤ k) (complete : completeResidues p)
    (hA : A ⊆ Icc 1 N) (freeA : (A : Set ℕ).IsAPOfLengthFree k) :
    (partialCycle A p t : Set ℕ).IsAPOfLengthFree k := by
  rw [apFree_iff (by omega)]
  rintro ⟨a, d, hd, hall⟩
  by_cases hdiv : d % p = 0
  · obtain ⟨e, rfl⟩ := Nat.dvd_of_mod_eq_zero hdiv
    have he : 0 < e := by
      by_contra! hz
      have : e = 0 := by omega
      subst e
      simp at hd
    apply (apFree_iff (by omega)).mp freeA
    refine ⟨(a - 1) / p + 1, e, he, fun i hi => ?_⟩
    have hm := decode_mem hp hA (hall i hi)
    have ha : 0 < a := by
      by_contra! ha
      have : a = 0 := by omega
      subst a
      have hz := mem_partialCycle_source (hall 0 (by omega))
      rcases hz with ⟨q, hq, x, hx, hz⟩ | ⟨x, hx, ht, hz⟩
      · have := (mem_Ico.mp hq).1
        omega
      · have hxpos := (mem_Icc.mp (hA hx)).1
        have hmulpos : 0 < p * x := Nat.mul_pos (by omega) hxpos
        omega
    have hprod : i * (p * e) = p * (i * e) := by ring
    have hcalc : (a + i * (p * e) - 1) / p + 1 = (a - 1) / p + 1 + i * e := by
      rw [hprod, show a + p * (i * e) - 1 = (a - 1) + p * (i * e) by omega,
        Nat.add_mul_div_left _ _ (by omega)]
      omega
    rwa [hcalc] at hm
  · obtain ⟨i, hi, hzero⟩ := complete a d hdiv
    have hip : i + p < k := by omega
    obtain ⟨x, hx, hxt, hxval⟩ := multiple_source (hall i (by omega)) hzero
    have hzero2 : (a + (i + p) * d) % p = 0 := by
      rw [show a + (i + p) * d = (a + i * d) + p * d by ring,
        Nat.add_mod, hzero, zero_add, Nat.mul_mod]
      simp
    obtain ⟨y, hy, hyt, hyval⟩ := multiple_source (hall (i + p) hip) hzero2
    have hdiff : y = x + d := by
      have hmul : p * y = p * (x + d) := by
        calc
          p * y = a + (i + p) * d := hyval.symm
          _ = (a + i * d) + p * d := by ring
          _ = p * x + p * d := by rw [hxval]
          _ = p * (x + d) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
    have hmods : (x + d) % p = x % p := by rw [← hdiff, hyt, hxt]
    have : d % p = 0 := by
      have hc : d ≡ 0 [MOD p] := by
        apply Nat.ModEq.add_left_cancel' x
        change (x + d) % p = (x + 0) % p
        simpa using hmods
      change d % p = 0 % p at hc
      simpa using hc
    exact hdiv this

end Erdos142PrimePartialCycle


namespace Erdos142PrimePartialCycle

open Finset Erdos142 PartialCycleSupport

theorem partialCycle_card {A : Finset ℕ} {p t N : ℕ} (hp : 1 < p)
    (hA : A ⊆ Icc 1 N) :
    (partialCycle A p t).card = (p - 1) * A.card + (A.filter fun x => x % p = t).card := by
  classical
  have pos {x : ℕ} (hx : x ∈ A) : 0 < x := (mem_Icc.mp (hA hx)).1
  have core : Set.InjOn (fun q : ℕ × ℕ => q.1 + p * (q.2 - 1)) ↑((Ico 1 p).product A) := by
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
    have hxp := pos hx
    have hyp := pos hy
    exact Prod.ext hd (by omega)
  have extra : Set.InjOn (fun x : ℕ => p * x) ↑(A.filter fun x => x % p = t) := by
    intro x hx y hy h
    exact Nat.eq_of_mul_eq_mul_left (by omega) h
  have disj : Disjoint
      (((Ico 1 p).product A).image fun q => q.1 + p * (q.2 - 1))
      ((A.filter fun x => x % p = t).image fun x => p * x) := by
    apply disjoint_left.mpr
    intro z hz hw
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hz
    obtain ⟨x, hx, h⟩ := mem_image.mp hw
    have he := mem_Ico.mp (mem_product.mp hq).1
    have hd := congrArg (fun z => z % p) h
    simp only [Nat.mul_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he.2] at hd
    omega
  rw [partialCycle, card_union_of_disjoint disj, card_image_of_injOn core,
    card_image_of_injOn extra, product_eq_sprod, card_product, Nat.card_Ico]

theorem partialCycle_subset {A : Finset ℕ} {p t N : ℕ} (hp : 1 < p)
    (hA : A ⊆ Icc 1 N) : partialCycle A p t ⊆ Icc 1 (p * N) := by
  intro z hz
  rcases mem_partialCycle_source hz with ⟨e, he, x, hx, rfl⟩ | ⟨x, hx, ht, rfl⟩
  · have he' := mem_Ico.mp he
    have hx' := mem_Icc.mp (hA hx)
    have hmul : p * x = p * (x - 1) + p := by
      calc
        p * x = p * (x - 1 + 1) := by congr 1 <;> omega
        _ = p * (x - 1) + p := by ring
    have hup := Nat.mul_le_mul_left p hx'.2
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · have hx' := mem_Icc.mp (hA hx)
    exact mem_Icc.mpr ⟨by nlinarith, Nat.mul_le_mul_left p hx'.2⟩

theorem exists_heavy_residue (A : Finset ℕ) {p : ℕ} (hp : 0 < p) :
    ∃ t < p, A.card ≤ p * (A.filter fun x => x % p = t).card := by
  classical
  obtain ⟨t, ht, h⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := A) (t := range p) (f := fun x => x % p) (b := (A.card : ℚ) / p)
    (fun x _ => mem_range.mpr (Nat.mod_lt x hp))
    (nonempty_range_iff.mpr hp.ne') (by
      simp only [card_range, nsmul_eq_mul]
      have hne : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
      field_simp
      exact le_rfl)
  refine ⟨t, mem_range.mp ht, ?_⟩
  have hpq : 0 < (p : ℚ) := by exact_mod_cast hp
  have hh := (div_le_iff₀ hpq).mp h
  rw [mul_comm] at hh
  exact_mod_cast hh

theorem partialCycle_extremal (k p N : ℕ) (hp : 1 < p) (hk : 2 * p ≤ k)
    (complete : completeResidues p) :
    (p * p - p + 1) * r k N ≤ p * r k (p * N) := by
  obtain ⟨A, hA, hfree, hcard⟩ := exists_maximizer (by omega : 1 < k) N
  obtain ⟨t, ht, hheavy⟩ := exists_heavy_residue A (by omega : 0 < p)
  have hbound := card_le_r (partialCycle_subset (t := t) hp hA)
    (partialCycle_free (t := t) hp hk complete hA hfree)
  rw [partialCycle_card hp hA] at hbound
  rw [← hcard] at hbound hheavy
  have hmul := Nat.mul_le_mul_left p hbound
  have heq : (p * p - p + 1) * r k N =
      p * ((p - 1) * r k N) + r k N := by
    have hpp : p ≤ p * p := Nat.le_mul_of_pos_right p (by omega)
    have hsub : p * p - p = p * (p - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
    rw [hsub]
    ring
  rw [heq]
  nlinarith

theorem prime_completeResidues {p : ℕ} (hp : p.Prime) : completeResidues p := by
  letI : Fact p.Prime := ⟨hp⟩
  intro a d hd
  have hdz : (d : ZMod p) ≠ 0 := by
    intro hz
    exact hd (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff d p).mp hz))
  let i : ZMod p := -(a : ZMod p) / (d : ZMod p)
  refine ⟨i.val, ZMod.val_lt i, ?_⟩
  apply Nat.mod_eq_zero_of_dvd
  apply (ZMod.natCast_eq_zero_iff _ p).mp
  push_cast
  rw [ZMod.natCast_zmod_val]
  dsimp [i]
  field_simp
  ring

theorem prime_dilation_bound (k p N : ℕ) (hp : p.Prime) (hk : 2 * p ≤ k) :
    (p * p - p + 1) * r k N ≤ p * r k (p * N) :=
  partialCycle_extremal k p N hp.one_lt hk (prime_completeResidues hp)

theorem prime_dilation_rounded (k p N : ℕ) (hp : p.Prime) (hk : 2 * p ≤ k) :
    (p - 1) * r k N + (r k N + p - 1) / p ≤ r k (p * N) := by
  have hp2 := hp.two_le
  obtain ⟨A, hA, hfree, hcard⟩ := exists_maximizer (by omega : 1 < k) N
  obtain ⟨t, ht, hheavy⟩ := exists_heavy_residue A hp.pos
  have hceil := (ceilDiv_le_iff_le_mul hp.pos).mpr hheavy
  change (A.card + p - 1) / p ≤ (A.filter fun x => x % p = t).card at hceil
  have hbound := card_le_r (partialCycle_subset (t := t) hp.one_lt hA)
    (partialCycle_free (t := t) hp.one_lt hk (prime_completeResidues hp) hA hfree)
  rw [partialCycle_card hp.one_lt hA] at hbound
  rw [← hcard] at hbound hceil
  exact (Nat.add_le_add_left hceil _).trans hbound

theorem doubling_bound (k N : ℕ) (hk : 4 ≤ k) :
    3 * r k N ≤ 2 * r k (2 * N) := by
  simpa using prime_dilation_bound k 2 N (by decide) hk

theorem doubling_rounded (k N : ℕ) (hk : 4 ≤ k) :
    (3 * r k N + 1) / 2 ≤ r k (2 * N) := by
  have h := (ceilDiv_le_iff_le_mul (by decide : 0 < (2 : ℕ))).mpr
    (doubling_bound k N hk)
  change (3 * r k N + 2 - 1) / 2 ≤ r k (2 * N) at h
  omega

theorem prime_dilation_iterate (k p N j : ℕ) (hp : p.Prime) (hk : 2 * p ≤ k) :
    (p * p - p + 1) ^ j * r k N ≤ p ^ j * r k (p ^ j * N) := by
  induction j with
  | zero => simp
  | succ j ih =>
    let q := p * p - p + 1
    have hstep := prime_dilation_bound k p (p ^ j * N) hp hk
    change q * r k (p ^ j * N) ≤ p * r k (p * (p ^ j * N)) at hstep
    calc
      _ = q * (q ^ j * r k N) := by dsimp [q]; ring
      _ ≤ q * (p ^ j * r k (p ^ j * N)) := Nat.mul_le_mul_left q ih
      _ = p ^ j * (q * r k (p ^ j * N)) := by ring
      _ ≤ p ^ j * (p * r k (p * (p ^ j * N))) := Nat.mul_le_mul_left _ hstep
      _ = _ := by
        rw [pow_succ']
        rw [show p * (p ^ j * N) = p * p ^ j * N by ring]
        ring

end Erdos142PrimePartialCycle

