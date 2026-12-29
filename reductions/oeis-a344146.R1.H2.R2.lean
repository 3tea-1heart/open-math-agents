import OMAReductions.R_oeis_a344146_R1

-- Reduction oeis-a344146.R1.H2.R2 of step oeis-a344146.R1.H2
-- Credit: @winsid96

/-!
## A parity criterion for binary pentanomials

For a field with q elements, multiply X^(q^i) - X over the upper half of the
indices below n. The cube of this one polynomial is divisible by every
reducible polynomial of degree n and by no irreducible of degree n.

Over the binary field, expand the cube as a product of the window and its
square. Testing against a sequence satisfying the five-term recurrence
turns divisibility into a parity question. Both implications are proved.
The outstanding tasks are the even and odd degree existence questions for
these sequences, with the degree exclusions inherited from the parent.
-/

namespace OMA.R_oeis_a344146_R1_H2_R2

open Polynomial Finset

section

/-- Each block of d consecutive indices contributes another copy of
an irreducible of degree d to the product, even with arbitrary offset. -/
theorem block_dvd {K : Type*} [Field K] [Finite K] {p : K[X]} (hp : Irreducible p)
    (s e m : ℕ) (h : s + m * p.natDegree ≤ e) :
    p ^ m ∣ ∏ i ∈ Ico s e, (X ^ (Nat.card K ^ i) - X : K[X]) := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    have hd := hp.natDegree_pos
    rw [Nat.succ_mul] at h
    have hb : s + p.natDegree ≤ e := by omega
    rw [pow_succ', ← prod_Ico_consecutive _ (Nat.le_add_right s p.natDegree) hb]
    refine mul_dvd_mul ?_ (ih (s + p.natDegree) (by omega))
    let i := s + p.natDegree - 1
    have hl : i % p.natDegree < p.natDegree := Nat.mod_lt _ hd
    have hx := Nat.mod_add_div i p.natDegree
    have hj : p.natDegree * (i / p.natDegree) ∈ Ico s (s + p.natDegree) := by
      rw [mem_Ico]
      dsimp [i] at *
      omega
    exact dvd_trans (hp.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp
      (dvd_mul_right p.natDegree (i / p.natDegree))) (dvd_prod_of_mem _ hj)

end

section

/-- A single divisibility test for irreducibility over any finite field.
The window has length floor(n/2). A degree d factor of multiplicity m ≥ 2
occurs at least floor(m/2) times there. Three copies cover even a triple
factor with n = 3d, for which two copies can be insufficient. -/
theorem window_criterion {K : Type*} [Field K] [Finite K] {f : K[X]} {n : ℕ}
    (hn : 0 < n) (hdeg : f.natDegree = n) :
    Irreducible f ↔ ¬ f ∣ (∏ i ∈ Ico ((n+1)/2) n, (X ^ (Nat.card K ^ i) - X : K[X])) ^ 3 := by
  have hf : f ≠ 0 := fun he => by simp [he] at hdeg; omega
  constructor
  · intro hi h
    obtain ⟨i, hi', hfi⟩ := (hi.prime.dvd_finsetProd_iff _).mp (hi.prime.dvd_of_dvd_pow h)
    have hdi := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr hfi
    rw [hdeg] at hdi
    rw [mem_Ico] at hi'
    exact (not_le.mpr hi'.2) (Nat.le_of_dvd (by omega) hdi)
  intro h
  by_contra hnred
  apply h
  refine (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hf).mpr fun p hp => ?_
  rw [(FiniteMultiplicity.of_prime_left hp hf).emultiplicity_eq_multiplicity,
      ← pow_dvd_iff_le_emultiplicity]
  let m := multiplicity p f
  have hpm : p ^ m ∣ f := pow_multiplicity_dvd _ _
  have hd : 0 < p.natDegree := hp.irreducible.natDegree_pos
  have hb := natDegree_le_of_dvd hpm hf
  rw [natDegree_pow, hdeg] at hb
  change p ^ m ∣ _
  by_cases hm : 2 ≤ m
  · have hk := Nat.div_mul_le_self m 2
    have he : (n+1)/2 + (m/2) * p.natDegree ≤ n := by
      have hx : 2 * (m/2 * p.natDegree) ≤ n := by
        rw [← mul_assoc, mul_comm 2]
        exact (Nat.mul_le_mul_right _ hk).trans hb
      omega
    apply dvd_trans (pow_dvd_pow p (show m ≤ m/2 * 3 by omega))
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd (block_dvd hp.irreducible _ _ _ he) _
  rcases show m = 0 ∨ m = 1 by omega with he | he
  · rw [he, pow_zero]
    exact one_dvd _
  · rw [he, pow_one] at hpm ⊢
    have hlt : p.natDegree < n := by
      by_contra! hle
      rw [← hdeg] at hle
      exact hnred ((associated_of_dvd_of_natDegree_le hpm hf hle).irreducible hp.irreducible)
    apply dvd_trans _ (dvd_pow_self _ (by decide : 3 ≠ 0))
    by_cases hs : p.natDegree ≤ n/2
    · simpa only [pow_one] using
        (block_dvd hp.irreducible ((n+1)/2) n 1 (by rw [one_mul]; omega))
    have hi : p.natDegree ∈ Ico ((n+1)/2) n := mem_Ico.mpr ⟨by omega, hlt⟩
    exact dvd_trans (hp.irreducible.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp
      (dvd_refl _)) (dvd_prod_of_mem _ hi)

end

section

/-- In characteristic two the cube needs two subset choices, since squaring
only doubles the exponents. Subsets are retained even when exponents collide. -/
theorem cube_expansion (S : Finset ℕ) :
    let d := fun t : Finset ℕ => (∑ i ∈ t, 2^i : ℕ) + (S \ t).card
    (∏ i ∈ S, (X ^ (2^i) - X : (ZMod 2)[X])) ^ 3 =
      ∑ s ∈ S.powerset, ∑ t ∈ S.powerset, X ^ (d s + d t * 2) := by
  intro d
  have h : (∏ i ∈ S, (X ^ (2^i) - X : (ZMod 2)[X])) =
      ∑ t ∈ S.powerset, X ^ d t := by
    simp only [CharTwo.sub_eq_add]
    rw [Finset.prod_add (fun i : ℕ => (X ^ (2^i) : (ZMod 2)[X])) (fun _ => X) S]
    simp only [prod_pow_eq_pow_sum, prod_const, d, pow_add]
  rw [h, pow_succ', sum_pow_char 2, Finset.sum_mul]
  simp only [Finset.mul_sum, pow_add, pow_mul]

end

section

/-- Test a divisibility obstruction by a single binary linear functional.
It suffices to impose the homogeneous equations on monomial translates. -/
theorem dual_test (f P : (ZMod 2)[X]) :
    (¬ f ∣ P) ↔ ∃ L : (ZMod 2)[X] →+ ZMod 2,
      (∀ k : ℕ, L (f * X^k) = 0) ∧ L P ≠ 0 := by
  constructor
  · intro hn
    have hw : ∃ j : ℕ, (P % f).coeff j ≠ 0 := by
      by_contra! he
      apply hn
      exact EuclideanDomain.mod_eq_zero.mp (Polynomial.ext fun j => by rw [he, coeff_zero])
    obtain ⟨j, hj⟩ := hw
    let L : (ZMod 2)[X] →+ ZMod 2 := {
      toFun := fun p => (p % f).coeff j
      map_zero' := by rw [EuclideanDomain.zero_mod, coeff_zero]
      map_add' := fun p q => by rw [Polynomial.add_mod, coeff_add] }
    refine ⟨L, fun k => ?_, hj⟩
    change ((f * X ^ k) % f).coeff j = 0
    rw [EuclideanDomain.mod_eq_zero.mpr (dvd_mul_right _ _), coeff_zero]
  · rintro ⟨L, h, hP⟩ ⟨q, rfl⟩
    apply hP
    clear hP
    induction q using Polynomial.induction_on' with
    | add a b ha hb => rw [mul_add, map_add, ha, hb, add_zero]
    | monomial n z =>
      rcases (show ∀ v : ZMod 2, v = 0 ∨ v = 1 by decide) z with rfl | rfl
      · rw [monomial_zero_right, mul_zero, map_zero]
      · rw [← X_pow_eq_monomial, h]

/-- A binary sequence specifies an additive functional on polynomials. -/
theorem sequence_dual (u : ℕ → ZMod 2) :
    ∃ L : (ZMod 2)[X] →+ ZMod 2, ∀ k : ℕ, L (X^k) = u k := by
  let L : (ZMod 2)[X] →+ ZMod 2 := {
    toFun := fun p => p.sum (fun i z => z * u i)
    map_zero' := by simp
    map_add' := fun p q => sum_add_index p q _ (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _) }
  refine ⟨L, fun k => ?_⟩
  change (X ^ k : (ZMod 2)[X]).sum (fun i z => z * u i) = _
  rw [X_pow_eq_monomial, sum_monomial_index (n := k) (1 : ZMod 2) (fun i z => z * u i) (zero_mul _), one_mul]

end

section

/-- The test can be phrased solely in terms of binary recurrences. No
initial vector is prescribed. One separating bit suffices. -/
theorem pentanomial_iff {n a b c : ℕ} (hc : 0 < c) (hb : c < b) (ha : b < a) (hn : a < n) :
    Irreducible (X ^ n + X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X]) ↔
    let S := Ico ((n+1)/2) n
    let d := fun t : Finset ℕ => (∑ i ∈ t, 2^i : ℕ) + (S \ t).card
    ∃ u : ℕ → ZMod 2, (∀ k : ℕ, u (n+k) + u (a+k) + u (b+k) + u (c+k) + u k = 0) ∧
      (∑ s ∈ S.powerset, ∑ t ∈ S.powerset, u (d s + d t * 2)) ≠ 0 := by
  let f := (X ^ n + X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X])
  have hna : (X ^ n + X ^ a : (ZMod 2)[X]).natDegree = n := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by simpa using hn), natDegree_X_pow]
  have hnb : (X ^ n + X ^ a + X ^ b : (ZMod 2)[X]).natDegree = n := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by simp [hna]; omega), hna]
  have hnc : (X ^ n + X ^ a + X ^ b + X ^ c : (ZMod 2)[X]).natDegree = n := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by simp [hnb]; omega), hnb]
  have hdeg : f.natDegree = n := by
    unfold f
    rw [natDegree_add_eq_left_of_natDegree_lt (by simp [hnc]; omega), hnc]
  rw [window_criterion (by omega : 0 < n) hdeg,
    show Nat.card (ZMod 2) = 2 by simp, cube_expansion, dual_test]
  constructor
  · rintro ⟨L, hL, hw⟩
    refine ⟨fun k => L (X^k), fun k => ?_, ?_⟩
    · simpa only [f, add_mul, one_mul, ← pow_add, map_add] using hL k
    · simpa only [map_sum] using hw
  · rintro ⟨u, hu, hw⟩
    obtain ⟨L, hL⟩ := sequence_dual u
    refine ⟨L, fun k => ?_, ?_⟩
    · simpa only [f, add_mul, one_mul, ← pow_add, map_add, hL] using hu k
    · simpa only [map_sum, hL] using hw

end

def H1 : Prop :=
  ∀ n : ℕ, 5000 < n → n % 2 = 0 →
    (¬ ∃ a b : ℕ, n = 6 * (3 ^ a * 7 ^ b)) →
    (¬ ∃ a b c : ℕ, n = 8 * (3 ^ a * 5 ^ b * 17 ^ c)) →
    (¬ ∃ a b : ℕ, n = 9 * (7 ^ a * 73 ^ b)) →
    (¬ ∃ a b c : ℕ, n = 10 * (3 ^ a * 11 ^ b * 31 ^ c)) →
    (¬ ∃ a b : ℕ, n = 11 * (23 ^ a * 89 ^ b)) →
    (¬ ∃ a b c d : ℕ, n = 12 * (3 ^ a * 5 ^ b * 7 ^ c * 13 ^ d)) →
    ∃ a b c : ℕ, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧
      let S := Ico ((n+1)/2) n
      let d := fun t : Finset ℕ => (∑ i ∈ t, 2^i : ℕ) + (S \ t).card
      ∃ u : ℕ → ZMod 2, (∀ k : ℕ, u (n+k) + u (a+k) + u (b+k) + u (c+k) + u k = 0) ∧
        (∑ s ∈ S.powerset, ∑ t ∈ S.powerset, u (d s + d t * 2)) ≠ 0

def H2 : Prop :=
  ∀ n : ℕ, 5000 < n → n % 2 = 1 →
    (¬ ∃ a b : ℕ, n = 6 * (3 ^ a * 7 ^ b)) →
    (¬ ∃ a b c : ℕ, n = 8 * (3 ^ a * 5 ^ b * 17 ^ c)) →
    (¬ ∃ a b : ℕ, n = 9 * (7 ^ a * 73 ^ b)) →
    (¬ ∃ a b c : ℕ, n = 10 * (3 ^ a * 11 ^ b * 31 ^ c)) →
    (¬ ∃ a b : ℕ, n = 11 * (23 ^ a * 89 ^ b)) →
    (¬ ∃ a b c d : ℕ, n = 12 * (3 ^ a * 5 ^ b * 7 ^ c * 13 ^ d)) →
    ∃ a b c : ℕ, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧
      let S := Ico ((n+1)/2) n
      let d := fun t : Finset ℕ => (∑ i ∈ t, 2^i : ℕ) + (S \ t).card
      ∃ u : ℕ → ZMod 2, (∀ k : ℕ, u (n+k) + u (a+k) + u (b+k) + u (c+k) + u k = 0) ∧
        (∑ s ∈ S.powerset, ∑ t ∈ S.powerset, u (d s + d t * 2)) ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a344146_R1.H2 := by
  intro h₁ h₂ n hn h6 h8 h9 h10 h11 h12
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · obtain ⟨a, b, c, hc, hb, ha, h, hu⟩ := h₁ n hn he h6 h8 h9 h10 h11 h12
    exact ⟨a, b, c, hc, hb, ha, h, (pentanomial_iff hc hb ha h).mpr hu⟩
  · obtain ⟨a, b, c, hc, hb, ha, h, hu⟩ := h₂ n hn ho h6 h8 h9 h10 h11 h12
    exact ⟨a, b, c, hc, hb, ha, h, (pentanomial_iff hc hb ha h).mpr hu⟩

end OMA.R_oeis_a344146_R1_H2_R2
