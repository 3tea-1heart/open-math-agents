import OMAReductions.R_mo_256498_R3
import Mathlib

-- Reduction mo-256498.R3.H1.R1 of step mo-256498.R3.H1
-- Credit: @minimumnz

namespace OMA.R_mo_256498_R3_H1_R1

/-!
A low-rank criterion for the q-TSPP identity.

Separate polynomiality of the proposed product from agreement with the
enumerator. The first question involves only the index multiset. The
second uses just ranks at most half the number of orbits, even though the
cross-multiplied polynomial has much larger degree. At those ranks the
denominator has constant term 1, so it can be cancelled coefficientwise.

The quotient is reciprocal because the two products have the same sign
under reflection. The enumerator is reciprocal for a different reason:
reflecting the complement gives a rank-reversing involution. Hence the
two polynomials agree everywhere once their lower halves agree.

Reference for the product formula: Koutschan, Kauers and Zeilberger,
https://arxiv.org/abs/1002.4384. Both inputs below remain to be proved.
-/

open OMA.S_mo_256498 Polynomial Finset
open scoped Classical

noncomputable local instance (m : ℕ) : Fintype (Orbit m) := Fintype.ofFinite _
noncomputable local instance (m : ℕ) : Fintype (PlanePartition m) := Fintype.ofFinite _

private lemma mo_factor_deg (m : ℕ) : (1 - X ^ m : ℤ[X]).natDegree ≤ m := by
  apply (Polynomial.natDegree_sub_le _ _).trans
  simp

private lemma mo_finset_deg {ι : Type} (f : ι → ℕ) (s : Finset ι) :
    (∏ i ∈ s, (1 - X ^ f i : ℤ[X])).natDegree ≤ ∑ i ∈ s, f i := by
  exact (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => mo_factor_deg (f i))

private lemma prod_deg {ι : Type} [Fintype ι] (f : ι → ℕ) :
    (∏ i, (1 - X ^ f i : ℤ[X])).natDegree ≤ ∑ i, f i :=
  mo_finset_deg f univ

private lemma prod_reflect {ι : Type} [Fintype ι] (f : ι → ℕ) :
    Polynomial.reflect (∑ i, f i) (∏ i, (1 - X ^ f i : ℤ[X])) =
      (-1 : ℤ[X]) ^ Fintype.card ι * (∏ i, (1 - X ^ f i : ℤ[X])) := by
  classical
  suffices h : ∀ s : Finset ι, Polynomial.reflect (∑ i ∈ s, f i) (∏ i ∈ s, (1 - X ^ f i : ℤ[X])) =
      (-1 : ℤ[X]) ^ s.card * (∏ i ∈ s, (1 - X ^ f i : ℤ[X])) by
    simpa only [Finset.card_univ] using h univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha, card_insert_of_notMem ha, pow_succ,
      Polynomial.reflect_mul _ _ (mo_factor_deg (f a)) (mo_finset_deg f s), ih,
      Polynomial.reflect_sub, Polynomial.reflect_one, Polynomial.reflect_monomial,
      Polynomial.revAt_le (le_refl _), Nat.sub_self, pow_zero]
    ring

private lemma enum_deg (m : ℕ) :
    (orbitEnumerator m).natDegree ≤ Fintype.card (Orbit m) := by
  unfold orbitEnumerator
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun P _ => ?_
  rw [Polynomial.natDegree_X_pow]
  exact card_le_univ P.1

-- Complement construction adapted from the reduction.
-- Credit: @ywb10150011
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-256498.R3.lean

private lemma enum_reflect (m : ℕ) :
    Polynomial.reflect (Fintype.card (Orbit m)) (orbitEnumerator m) = orbitEnumerator m := by
  classical
  let _ : Fintype (PlanePartition m) := Fintype.ofFinite _
  have hr : Function.Involutive (@reflectedOrbit m) := by
    intro p
    apply Subtype.ext
    simp [reflectedOrbit, Fin.rev_rev]
  let c : PlanePartition m → PlanePartition m := fun P =>
    ⟨univ.filter (fun p => reflectedOrbit p ∉ P.1), by
      intro p hp q h₁ h₂ h₃
      simp only [mem_filter, mem_univ, true_and] at hp ⊢
      intro hq
      exact hp (P.2 (reflectedOrbit q) hq (reflectedOrbit p)
        (Fin.rev_le_rev.mpr h₃) (Fin.rev_le_rev.mpr h₂) (Fin.rev_le_rev.mpr h₁))⟩
  have hc : Function.Involutive c := by
    intro P
    apply Subtype.ext
    ext p
    simp [c, hr p]
  have hcard (P : PlanePartition m) : (c P).1.card = Fintype.card (Orbit m) - P.1.card := by
    calc
      (c P).1.card = (univ \ P.1).card := by
        refine Finset.card_bij (fun p _ => reflectedOrbit p) ?_ ?_ ?_
        · intro p hp
          simpa [c] using hp
        · exact fun _ _ _ _ h => hr.injective h
        · intro q hq
          exact ⟨reflectedOrbit q, by simpa [c, hr q] using hq, hr q⟩
      _ = _ := by rw [card_sdiff_of_subset (subset_univ _), card_univ]
  let f : PlanePartition m → ℤ[X] := fun P => X ^ P.1.card
  change Polynomial.reflect _ (∑ P, f P) = ∑ P, f P
  calc
    _ = ∑ P, Polynomial.reflect (Fintype.card (Orbit m)) (f P) := by
      ext i
      simp only [Polynomial.coeff_reflect, Polynomial.finsetSum_coeff]
    _ = ∑ P, f (c P) := by
      refine Finset.sum_congr rfl fun P _ => ?_
      simp only [f, Polynomial.reflect_monomial, Polynomial.revAt_le (card_le_univ P.1), hcard]
    _ = _ := Equiv.sum_comp (hc.toPerm c) f

private lemma cancel_low (P Q : ℤ[X]) (N : ℕ) (hQ : Q.coeff 0 = 1)
    (h : ∀ k : ℕ, 2*k ≤ N → (P * Q).coeff k = 0) :
    ∀ k : ℕ, 2*k ≤ N → P.coeff k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have hzero : ∑ i ∈ range k, P.coeff i * Q.coeff (k - i) = 0 := by
      apply sum_eq_zero
      intro i hi
      have hil := mem_range.mp hi
      rw [ih i hil (by omega), zero_mul]
    have he := h k hk
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => P.coeff i * Q.coeff j), sum_range_succ, hzero, Nat.sub_self,
      hQ, mul_one, zero_add] at he
    exact he

private lemma reciprocal_quotient (D E P : ℤ[X]) (d n : ℕ)
    (hD : reflect d D = (-1)^n * D)
    (hE : reflect (d+n) E = (-1)^n * E)
    (hd : D.natDegree ≤ d) (he : E.natDegree ≤ d+n)
    (h0 : D.coeff 0 = 1) (hp : E = D * P) :
    P.natDegree ≤ n ∧ reflect n P = P := by
  have hne : D ≠ 0 := by
    intro h
    simp [h] at h0
  have hs : (-1 : ℤ[X]) ^ n ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have htop : D.coeff d ≠ 0 := by
    intro hz
    have heq := congrArg (fun F : ℤ[X] => F.coeff 0) hD
    change (reflect d D).coeff 0 = ((-1)^n * D).coeff 0 at heq
    rw [coeff_reflect, revAt_le (Nat.zero_le d), Nat.sub_zero, hz, mul_coeff_zero, h0,
      mul_one] at heq
    have hpow : ((-1 : ℤ[X]) ^ n).coeff 0 = (-1 : ℤ)^n := by
      change constantCoeff ((-1 : ℤ[X]) ^ n) = _
      rw [map_pow, map_neg, map_one]
    rw [hpow] at heq
    exact (pow_ne_zero n (neg_ne_zero.mpr (one_ne_zero : (1 : ℤ) ≠ 0))) heq.symm
  have hpn : P.natDegree ≤ n := by
    by_cases hp0 : P = 0
    · simp [hp0]
    rw [hp, natDegree_mul hne hp0] at he
    have := le_natDegree_of_ne_zero htop
    omega
  refine ⟨hpn, mul_left_cancel₀ (mul_ne_zero hs hne) ?_⟩
  rw [hp, reflect_mul D P hd hpn, hD, ← mul_assoc] at hE
  exact hE

private lemma lower_half (P : ℤ[X]) (n : ℕ) (hdeg : P.natDegree ≤ n)
    (href : reflect n P = P) (hl : ∀ k : ℕ, 2*k ≤ n → P.coeff k = 0) : P = 0 := by
  ext k
  rw [coeff_zero]
  by_cases hk : k ≤ n
  · by_cases hlo : 2*k ≤ n
    · exact hl k hlo
    · rw [← href, coeff_reflect, revAt_le hk]
      exact hl _ (by omega)
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

private lemma denom_zero (m : ℕ) :
    (∏ p : Orbit m, (1 - X ^ orbitIndex p : ℤ[X])).coeff 0 = 1 := by
  rw [coeff_zero_prod]
  apply prod_eq_one
  intro p _
  simp [coeff_X_pow, orbitIndex]

/-- Polynomiality of the product ratio, independent of the down-sets. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    (∏ p : Orbit m, (1 - X ^ orbitIndex p : ℤ[X])) ∣
      (∏ p : Orbit m, (1 - X ^ (orbitIndex p + 1) : ℤ[X]))

/-- Only the bottom half of the ranks, including the middle when present. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ k : ℕ, 2*k ≤ Fintype.card (Orbit m) →
    (orbitEnumerator m * (∏ p : Orbit m, (1 - X ^ orbitIndex p))).coeff k =
      (∏ p : Orbit m, (1 - X ^ (orbitIndex p + 1) : ℤ[X])).coeff k

theorem main : H1 → H2 → OMA.R_mo_256498_R3.H1 := by
  intro h₁ h₂ m hm
  let D := ∏ p : Orbit m, (1 - X ^ orbitIndex p : ℤ[X])
  let E := ∏ p : Orbit m, (1 - X ^ (orbitIndex p + 1) : ℤ[X])
  let d := ∑ p : Orbit m, orbitIndex p
  let n := Fintype.card (Orbit m)
  obtain ⟨P,hP⟩ := h₁ m hm
  change E = D * P at hP
  have hs : (∑ p : Orbit m, (orbitIndex p + 1)) = d + n := by
    simp [d, n, sum_add_distrib]
  have hE := prod_reflect (fun p : Orbit m => orbitIndex p + 1)
  have he := prod_deg (fun p : Orbit m => orbitIndex p + 1)
  rw [hs] at hE he
  obtain ⟨hdeg, href⟩ := reciprocal_quotient D E P d n
    (prod_reflect (@orbitIndex m)) hE (prod_deg (@orbitIndex m)) he (denom_zero m) hP
  have heq : orbitEnumerator m - P = 0 := by
    apply lower_half _ n
    · exact (natDegree_sub_le _ _).trans (max_le (enum_deg m) hdeg)
    · rw [reflect_sub, enum_reflect, href]
    · apply cancel_low _ D n (denom_zero m)
      intro k hk
      rw [sub_mul, mul_comm P D, ← hP, coeff_sub, sub_eq_zero]
      exact h₂ m hm k hk
  change orbitEnumerator m * D = E
  rw [sub_eq_zero.mp heq, mul_comm, ← hP]

end OMA.R_mo_256498_R3_H1_R1
