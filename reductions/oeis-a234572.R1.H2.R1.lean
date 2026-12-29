import OMAReductions.R_oeis_a234572_R1

-- Reduction oeis-a234572.R1.H2.R1 of step oeis-a234572.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a234572_R1_H2_R1

open Finset PowerSeries

/- We compute the Euler product cube modulo X^(n+1). In an auxiliary Laurent
variable z, the coefficients b correspond to the antisymmetric pairs
z^(-k) − z^(k+1) in (1 − z) times the product of (1 − x^i z)(1 − x^i / z).
The recurrence avoids Laurent series and the weighted sum corresponds to
minus the derivative at one. -/
set_option maxHeartbeats 2400000 in
lemma jacobi {R : Type*} [CommRing R] (y : R) (m : ℕ) (hy : y^(m+1) = 0) :
    (∏ i ∈ range m, (1-y^(i+1)))^3 =
      ∑ k ∈ range (m+1), (2*(k : R)+1) * ((-1)^k * y^(∑ j ∈ range k, (j+1))) := by
  let prev (f : ℕ → R) (k : ℕ) : R := Nat.casesOn k (-f 0) f
  have prevZ (f : ℕ → R) : prev f 0 = -f 0 := rfl
  have prevS (f : ℕ → R) (k : ℕ) : prev f (k+1) = f k := rfl

  let step (u : R) (f : ℕ → R) (k : ℕ) : R :=
    (1 + u ^ 2) * f k - u * (prev f k + f (k+1))

  have stepEq (u : R) (f : ℕ → R) (k : ℕ) :
      step u f k = (1 + u ^ 2) * f k - u * (prev f k + f (k+1)) := rfl
  let b (x : R) (n : ℕ) : ℕ → R :=
    Nat.rec (fun k => if k = 0 then 1 else 0)
      (fun j f => step (x ^ (j+1)) f) n
  have bZ (x : R) (k : ℕ) : b x 0 k = if k = 0 then 1 else 0 := rfl
  have bS (x : R) (n : ℕ) : b x (n+1) = step (x^(n+1)) (b x n) := rfl

  let E (x : R) (n : ℕ) : R := ∏ i ∈ range n, (1 - x ^ (i+1))

  have E_succ (x : R) (n : ℕ) : E x (n+1) = E x n * (1 - x ^ (n+1)) :=
    prod_range_succ _ _

  have outside (x : R) (n k : ℕ) (h : n < k) : b x n k = 0 := by
    induction n generalizing k with
    | zero => simp [bZ, Nat.ne_of_gt h]
    | succ n ih =>
      cases k with
      | zero => omega
      | succ k =>
        rw [bS, stepEq, prevS, ih (k+1) (by omega), ih (k+1+1) (by omega)]
        change (1+(x^(n+1))^2)*0-x^(n+1)*(b x n k+0) = 0
        rw [ih k (by omega)]
        ring

  have recAlgebra (x u t a c d e : R)
      (ha : (x-u*t)*c = (x*u-t)*a)
      (hc : (1-u*t)*d = (u-t)*c)
      (hd : (1-x*u*t)*e = (u-x*t)*d) :
      (1-x*u*t)*((1+u^2)*d-u*(c+e)) =
      (x*u-t)*((1+u^2)*c-u*(a+d)) := by
    linear_combination -u * ha + (1+x*u^2) * hc - u * hd

  have recB (x : R) (n k : ℕ) :
      (1-x^(n+1)*x^(k+1))*b x n (k+1) = (x^(n+1)-x^(k+1))*b x n k := by
    induction n generalizing k with
    | zero =>
      cases k with
      | zero => simp [bZ]
      | succ k => simp [bZ]
    | succ n ih =>
      rw [bS, stepEq, stepEq, prevS, pow_succ' x (n+1)]
      apply recAlgebra
      · cases k with
        | zero => rw [prevZ]; ring
        | succ k =>
          rw [prevS, pow_succ' x (k+1)]
          linear_combination x * ih k
      · exact ih k
      · have h := ih (k+1)
        rw [pow_succ' x (k+1)] at h
        convert h using 1; ring

  have ctr (x u a c : R) (h : (1-u*x)*c = (u-x)*a) :
      (1-u*x) * ((1+u^2)*a-u*(-a+c)) = (1+u)*(1-x*u^2)*a := by
    linear_combination -u * h

  have central (x : R) (n : ℕ) :
      b x n 0 * E x n * E x (n+1) = E x (2*n+1) := by
    induction n with
    | zero => simp [bZ, E]
    | succ n ih =>
      have h := recB x n 0
      rw [pow_one] at h
      have e := ctr _ _ _ _ h
      rw [show 2*(n+1)+1 = 2*n+1+1+1 by omega, E_succ x (2*n+1+1), E_succ x (2*n+1), ← ih,
          E_succ x (n+1), bS, stepEq, prevZ, pow_succ x (n+1),
          show 2*n+1+1+1 = 1+(n+1)*2 by omega, show 2*n+1+1 = (n+1)*2 by omega,
          pow_add x 1, pow_one, pow_mul, E_succ]
      linear_combination E x n ^ 2 * (1-x^(n+1))^2 * e

  let wt (k : ℕ) : R := 2 * (k : R) + 1

  let flux (f : ℕ → R) (k : ℕ) : R :=
    (2 * (k : R) - 1)*f k - wt k * prev f k

  have fluxEq (f : ℕ → R) (k : ℕ) :
      flux f k = (2 * (k : R) - 1)*f k - wt k * prev f k := rfl

  have flux_step (u : R) (f : ℕ → R) (k : ℕ) :
      wt k * step u f k = (1-u)^2 * (wt k * f k) -
        u * (flux f (k+1) - flux f k) := by
    rw [stepEq, fluxEq, fluxEq, prevS]
    simp only [wt, Nat.cast_add, Nat.cast_one]
    ring

  have weighted (x : R) (n : ℕ) :
      ∑ k ∈ range (n+1), wt k * b x n k = E x n ^ 2 := by
    induction n with
    | zero => simp [bZ, wt, E]
    | succ n ih =>
      have h : ∑ k ∈ range (n+1+1), wt k * b x n k = E x n ^ 2 := by
        rw [sum_range_succ, outside _ _ _ (by omega), mul_zero, add_zero, ih]
      have h₀ : flux (b x n) 0 = 0 := by simp [fluxEq, wt, prevZ]
      have h₁ : flux (b x n) (n+1+1) = 0 := by
        rw [fluxEq, prevS, outside x n (n+1+1) (by omega)]
        change (2*((n+1+1 : ℕ) : R)-1)*0 - wt (n+1+1)*b x n (n+1) = 0
        rw [outside x n (n+1) (by omega)]
        ring
      rw [bS]
      simp_rw [flux_step]
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_range_sub, h₀, h₁, h, E_succ]
      ring

  have cut (x : R) (n : ℕ) (hx : x^(n+1) = 0) (m : ℕ) (hm : n ≤ m) : E x m = E x n := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m h ih =>
      rw [E_succ, ih, pow_eq_zero_of_le (Nat.succ_le_succ h) hx, sub_zero, mul_one]

  have normalized (x : R) (n : ℕ) (hx : x^(n+1) = 0) : b x n 0 * E x n = 1 := by
    have h := central x n
    rw [cut x n hx (n+1) (by omega), cut x n hx (2*n+1) (by omega)] at h
    have hu (m : ℕ) : IsUnit (E x m) := by
      induction m with
      | zero => simp [E]
      | succ i ih =>
        rw [E_succ]
        exact ih.mul ((show IsNilpotent x from ⟨_,hx⟩).pow_succ i).isUnit_one_sub
    exact (hu n).mul_left_inj.mp (by rwa [one_mul])

  let tri (k : ℕ) := ∑ j ∈ range k, (j+1)
  have triS (k : ℕ) : tri (k+1) = tri k + (k+1) := sum_range_succ _ _

  have jacobi_term (x : R) (n : ℕ) (hx : x^(n+1) = 0) (k : ℕ) :
      b x n k * E x n = (-1)^k * x ^ tri k := by
    induction k with
    | zero => simp [tri, normalized x n hx]
    | succ k ih =>
      have h := recB x n k
      rw [hx, zero_mul, sub_zero, one_mul, zero_sub] at h
      rw [h, mul_assoc, ih, triS, pow_add, pow_succ (-1 : R)]
      ring

  change E y m ^ 3 = ∑ k ∈ range (m+1), wt k * ((-1)^k * y ^ tri k)
  rw [pow_succ, ← weighted, sum_mul]
  exact sum_congr rfl fun k _ => by rw [mul_assoc, jacobi_term y m hy]

open scoped PowerSeries.WithPiTopology
open PowerSeries.WithPiTopology Filter Topology

lemma tri_double (k : ℕ) : 2 * (∑ j ∈ range k, (j+1)) = k * (k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih]
    ring

/- The Jacobi cube is supported in 0, 1, 3 modulo seven, and 0, 1 modulo five
in the respective prime fields. Frobenius then gives both partition congruences. -/
section Congruences
variable (p : ℕ)

variable [NeZero p]

/-- Transfer the finite cube identity to the support of the infinite product. -/
lemma e_support (i : ℕ) (hi : ∀ k, (∑ j ∈ range k, (j+1)) = i → p ∣ 2*k+1) :
    coeff i (pentagonalSeries (ZMod p) ^ 3) = 0 := by
  have h := (hasProd_one_sub_X_pow (ZMod p)).tendsto_prod_nat.pow 3
  have t := (tendsto_iff_coeff_tendsto _ _ _ _).mp h i
  apply tendsto_nhds_unique t
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop i] with n hni
  let F : PowerSeries (ZMod p) := ∏ j ∈ range n, (1 - X^(j+1))
  let G : PowerSeries (ZMod p) :=
    ∑ k ∈ range (n+1), C ((2*(k : ZMod p)+1) * (-1)^k) * X ^ (∑ j ∈ range k, (j+1))
  let I : Ideal (PowerSeries (ZMod p)) := Ideal.span {(X : PowerSeries (ZMod p)) ^ (n+1)}
  let π := Ideal.Quotient.mk I
  have hx : π X ^ (n+1) = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton.mpr (dvd_refl _)
  have hh : π (F ^ 3) = π G := by
    have he : π F = ∏ j ∈ range n, (1 - (π X)^(j+1)) := by simp [F]
    rw [map_pow, he, jacobi _ _ hx]
    unfold G
    rw [map_sum]
    apply sum_congr rfl
    intro k _
    simp only [map_mul, map_pow, map_add, map_ofNat, map_natCast, map_one, map_neg,
      mul_assoc]
  have hd : X ^ (n+1) ∣ F ^ 3 - G :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hh)
  have ht : coeff i (F^3) = coeff i G :=
    sub_eq_zero.mp (by simpa only [map_sub] using (X_pow_dvd_iff.mp hd i (by omega)))
  change 0 = coeff i (F^3)
  rw [ht]
  symm
  unfold G
  rw [map_sum]
  apply sum_eq_zero
  intro k _
  rw [coeff_C_mul, coeff_X_pow]
  split_ifs with he
  · have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr (hi k he.symm)
    have hw : 2*(k : ZMod p)+1 = 0 := by simpa using h0
    rw [hw, zero_mul, zero_mul]
  · exact mul_zero _

omit [NeZero p] in
lemma p_coeff (i : ℕ) :
    coeff i (Nat.Partition.genFun (fun _ _ => (1 : ZMod p))) =
      (Fintype.card (Nat.Partition i) : ZMod p) := by
  simp [Nat.Partition.coeff_genFun, Finsupp.prod]

lemma ep : pentagonalSeries (ZMod p) * (Nat.Partition.genFun (fun _ _ => (1 : ZMod p))) = 1 := by
  have h := (hasProd_one_sub_X_pow (ZMod p)).mul
    (Nat.Partition.hasProd_genFun (fun _ _ => (1 : (ZMod p))))
  apply h.unique
  apply hasProd_one.congr_fun
  intro i
  have hz : constantCoeff ((X : PowerSeries (ZMod p))^(i+1)) = 0 := by simp
  have u := one_sub_mul_tsum_pow_of_constantCoeff_eq_zero hz
  rw [(summable_pow_of_constantCoeff_eq_zero hz).tsum_eq_zero_add] at u
  simpa [pow_mul] using u

lemma fresh [Fact p.Prime] (f : PowerSeries (ZMod p)) (i : ℕ) (hi : ¬p ∣ i) : coeff i (f ^ p) = 0 := by
  have h : PowerSeries.map (frobenius (ZMod p) p) (expand p (NeZero.ne p) f) = f ^ p :=
    MvPowerSeries.map_frobenius_expand p (NeZero.ne p)
  rw [← h, coeff_map, coeff_expand_of_not_dvd _ _ _ hi, map_zero]

end Congruences

lemma tri_good (k : ℕ) (h : ¬(
    (∑ j ∈ range k, (j+1)) % 7 = 0 ∨ (∑ j ∈ range k, (j+1)) % 7 = 1 ∨
    (∑ j ∈ range k, (j+1)) % 7 = 3)) : 7 ∣ 2*k+1 := by
  have e := congrArg (fun m : ℕ => m % 7) (tri_double k)
  rw [Nat.mul_mod k (k+1), Nat.add_mod k 1] at e
  rw [Nat.dvd_iff_mod_eq_zero]
  have u : k%7 < 7 := Nat.mod_lt _ (by decide)
  generalize hr : k % 7 = r at e u
  interval_cases r <;> norm_num at e <;> omega

lemma e7 (i : ℕ) (hi : ¬(i % 7 = 0 ∨ i % 7 = 1 ∨ i % 7 = 3)) :
    coeff i (pentagonalSeries (ZMod 7) ^ 3) = 0 := by
  apply e_support
  rintro k rfl
  exact tri_good k hi

lemma six_support (n : ℕ) (hn : n % 7 = 5) :
    coeff n (pentagonalSeries (ZMod 7) ^ 3 * pentagonalSeries (ZMod 7) ^ 3) = 0 := by
  rw [coeff_mul]
  apply sum_eq_zero
  rintro ⟨i,j⟩ h
  have e : i+j = n := HasAntidiagonal.mem_antidiagonal.mp h
  by_cases hi : (i % 7 = 0 ∨ i % 7 = 1 ∨ i % 7 = 3)
  · have hj : ¬(j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 3) := by
      omega
    exact mul_eq_zero_of_right _ (e7 j hj)
  · exact mul_eq_zero_of_left (e7 i hi) _

lemma ramanujan (n : ℕ) (hn : n % 7 = 5) : 7 ∣ Fintype.card (Nat.Partition n) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let G := Nat.Partition.genFun (fun _ _ => (1 : ZMod 7))
  have hg : pentagonalSeries (ZMod 7) * G = 1 := ep 7
  have hP : G = (pentagonalSeries (ZMod 7) ^ 3 * pentagonalSeries (ZMod 7) ^ 3) * G ^ 7 := by
    calc
      G = (pentagonalSeries (ZMod 7) * G)^6 * G := by rw [hg, one_pow, one_mul]
      _ = _ := by ring
  rw [← ZMod.natCast_eq_zero_iff, ← p_coeff]
  change coeff n G = 0
  rw [hP, coeff_mul]
  apply sum_eq_zero
  rintro ⟨i,j⟩ h
  have e : i+j = n := HasAntidiagonal.mem_antidiagonal.mp h
  by_cases hj : 7 ∣ j
  · exact mul_eq_zero_of_left (six_support i (by omega)) _
  · exact mul_eq_zero_of_right _ (fresh 7 ((Nat.Partition.genFun (fun _ _ => (1 : ZMod 7)))) j hj)

lemma e5 (i : ℕ) (hi : 1 < i%5) : coeff i (pentagonalSeries (ZMod 5) ^ 3) = 0 := by
  apply e_support
  rintro k rfl
  have e := congrArg (fun m : ℕ => m % 5) (tri_double k)
  rw [Nat.mul_mod k (k+1), Nat.add_mod k 1] at e
  rw [Nat.dvd_iff_mod_eq_zero]
  have u : k%5 < 5 := Nat.mod_lt _ (by decide)
  generalize hr : k % 5 = r at e u
  interval_cases r <;> norm_num at e <;> omega

lemma e5_step (f : PowerSeries (ZMod 5)) (k : ℕ) (hf : ∀ i : ℕ, k < i%5 → coeff i f = 0)
    (n : ℕ) (hn : k+1 < n%5) :
    coeff n (f * pentagonalSeries (ZMod 5) ^ 3) = 0 := by
  rw [coeff_mul]
  apply sum_eq_zero
  rintro ⟨i,j⟩ h
  have e : i+j = n := HasAntidiagonal.mem_antidiagonal.mp h
  by_cases hi : k < i%5
  · exact mul_eq_zero_of_left (hf i hi) _
  · exact mul_eq_zero_of_right _ (e5 j (by omega))

lemma ram_five (n : ℕ) (hn : n % 5 = 4) : 5 ∣ Fintype.card (Nat.Partition n) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let A := pentagonalSeries (ZMod 5) ^ 3
  let G := Nat.Partition.genFun (fun _ _ => (1 : ZMod 5))
  have hg : pentagonalSeries (ZMod 5) * G = 1 := ep 5
  have hP : G = (A * A * A) * (G ^ 2) ^ 5 := by
    calc
      G = (pentagonalSeries (ZMod 5) * G)^9 * G := by rw [hg, one_pow, one_mul]
      _ = _ := by unfold A; ring
  rw [← ZMod.natCast_eq_zero_iff, ← p_coeff]
  change coeff n G = 0
  rw [hP, coeff_mul]
  apply sum_eq_zero
  rintro ⟨i,j⟩ h
  have e : i+j = n := HasAntidiagonal.mem_antidiagonal.mp h
  by_cases hj : 5 ∣ j
  · exact mul_eq_zero_of_left (e5_step _ 2 (e5_step _ 1 e5) i (by omega)) _
  · exact mul_eq_zero_of_right _ (fresh 5 _ j hj)

open ArithmeticFunction

/- Two one-sided estimates

Both comparisons use four times the number of even squarefree shifts with a
prime partition value. The same comparison cancels, and only composite shifts
occur in the second estimate. A bounded additive error there is harmless.

The first estimate concerns progression counts and their logarithmic moments
at moduli up to the two-fifths power of the endpoint. It asks for an unbounded
surplus along some sequence of cutoffs. -/

def H1 : Prop :=
  ∀ (X : ℕ) (C : ℝ), ∃ u : ℕ, max X 7 ≤ u ∧
    let w : ℕ → ℝ := fun r =>
      if u < r ∧ r ≤ u^5 ∧ Squarefree r ∧ (OMA.S_oeis_a234572.pt (r-1)).Prime then 1 else 0
    C + 4 * (∑ r ∈ Icc 1 (u^5) with 2 ∣ r, w r) <
      ∑ d ∈ Icc 1 u, (ArithmeticFunction.moebius d : ℝ) *
        ((∑ m ∈ Icc 1 (u^5), Real.log (m : ℝ) * w (d*m)) -
         ∑ e ∈ Icc 1 u, ArithmeticFunction.vonMangoldt e *
           ∑ m ∈ Icc 1 (u^5), w (d*e*m))

/-- An upper bound for the signed sum on products of two factors greater than u.
The inner variable is prime, the outer coefficient is a short Möbius sum. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ u : ℕ, 7 ≤ u →
    (∑ b ∈ Ioc u (u^5/(u+1)) with Squarefree b ∧ ¬5 ∣ b,
      (∑ d ∈ b.divisors with d ≤ u, (ArithmeticFunction.moebius d : ℝ)) *
      ∑ e ∈ Ioc u (u^5/b) with e.Prime ∧ ¬e ∣ b ∧ (b*e)%7 ≠ 6 ∧
        (OMA.S_oeis_a234572.pt (b*e-1)).Prime, Real.log (e : ℝ)) ≤
    C + 4 * (∑ r ∈ Icc 1 (u^5) with 2 ∣ r,
      if u < r ∧ r ≤ u^5 ∧ Squarefree r ∧ (OMA.S_oeis_a234572.pt (r-1)).Prime then (1 : ℝ) else 0)

/-- The n hook partitions have different numbers of parts. -/
lemma card_part (n : ℕ) : n ≤ Fintype.card (Nat.Partition n) := by
  let hook (k : Fin n) : Nat.Partition n := {
    parts := (k.val+1) ::ₘ Multiset.replicate (n-(k.val+1)) 1
    parts_pos := by
      intro i hi
      rcases Multiset.mem_cons.mp hi with h | h
      · omega
      · have := (Multiset.mem_replicate.mp h).2
        omega
    parts_sum := by
      simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one]
      omega
  }
  conv_lhs => rw [← Fintype.card_fin n]
  apply Fintype.card_le_of_injective hook
  intro i j h
  have h' := congrArg (fun p => p.parts.card) h
  simp only [hook, Multiset.card_cons, Multiset.card_replicate] at h'
  apply Fin.ext
  omega

set_option maxHeartbeats 3200000 in
theorem main : H1 → H2 → OMA.R_oeis_a234572_R1.H2 := by
  intro hi hj
  -- Truncate Möbius and von Mangoldt to obtain the two terms of Vaughan's identity.
  let low (u : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ := {
    toFun n := if n ≤ u then f n else 0
    map_zero' := by simp }

  have low_val (u : ℕ) (f : ArithmeticFunction ℝ) (n : ℕ) : low u f n = if n ≤ u then f n else 0 := rfl

  let M (u : ℕ) : ArithmeticFunction ℝ := low u (moebius : ArithmeticFunction ℝ)
  let T (u : ℕ) : ArithmeticFunction ℝ := low u vonMangoldt
  let B (u : ℕ) : ArithmeticFunction ℝ := M u * (zeta : ArithmeticFunction ℝ)
  let I (u : ℕ) : ArithmeticFunction ℝ :=
    M u * ArithmeticFunction.log - M u * (T u * (zeta : ArithmeticFunction ℝ))
  let J (u : ℕ) : ArithmeticFunction ℝ := (B u - 1) * (vonMangoldt - T u)

  have cancel (u : ℕ) : I u - J u = vonMangoldt - T u := by
    unfold I J B
    rw [← vonMangoldt_mul_zeta]
    ring

  have B_val (u n : ℕ) :
      B u n = ∑ d ∈ n.divisors with d ≤ u, (moebius d : ℝ) := by
    unfold B
    rw [coe_mul_zeta_apply, sum_filter]
    simp [M, low_val]

  have sub_val (f g : ArithmeticFunction ℝ) (n : ℕ) : (f-g) n = f n - g n := rfl

  have nil_B (u n : ℕ) (hn : n ≤ u) : (B u - 1) n = 0 := by
    have h : B u n = (1 : ArithmeticFunction ℝ) n := by
      rw [B_val, ← coe_moebius_mul_coe_zeta, coe_mul_zeta_apply]
      rw [filter_eq_self.mpr fun d hd => le_trans (Nat.divisor_le hd) hn]
      simp
    rw [sub_val, h, sub_self]

  have nil_T (u n : ℕ) (hn : n ≤ u) : (vonMangoldt - T u) n = 0 := by
    simp [sub_val, T, low_val, hn]

  have sq_von (r : ℕ) (hs : Squarefree r) (h : vonMangoldt r ≠ 0) : r.Prime := by
    obtain ⟨p,k,hp,hk,e⟩ := (isPrimePow_nat_iff r).mp (vonMangoldt_ne_zero_iff.mp h)
    have he : k = 1 := by
      by_contra he
      apply Nat.squarefree_iff_prime_squarefree.mp hs p hp
      rw [← e, ← sq]
      exact pow_dvd_pow _ (by omega)
    rw [← e, he, pow_one]
    exact hp

  let dot (N : ℕ) (w : ℕ → ℝ) (f : ArithmeticFunction ℝ) : ℝ :=
    ∑ r ∈ Icc 1 N, f r * w r

  have dot_sub (N : ℕ) (w : ℕ → ℝ) (f g : ArithmeticFunction ℝ) :
      dot N w (f-g) = dot N w f - dot N w g := by
    simp only [dot, sub_val, sub_mul, sum_sub_distrib]

  -- Rearrange finite divisor pairs as a sum over a box using the support of w.
  have rect (N : ℕ) (w : ℕ → ℝ) (hw : ∀ n, N < n → w n = 0) (f g : ArithmeticFunction ℝ) :
      dot N w (f*g) = ∑ a ∈ Icc 1 N, f a * ∑ b ∈ Icc 1 N, g b * w (a*b) := by
    let D := Icc 1 N ×ˢ Icc 1 N
    have he (n : ℕ) (hn : n ∈ Icc 1 N) :
        n.divisorsAntidiagonal = D.filter (fun p => p.1 * p.2 = n) := by
      obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
      ext ⟨a,b⟩
      simp only [Nat.mem_divisorsAntidiagonal, D, mem_filter, mem_product, mem_Icc]
      constructor
      · rintro ⟨e,hn'⟩
        have ha : a ≠ 0 := by intro ha; simp [ha] at e; omega
        have hb : b ≠ 0 := by intro hb; simp [hb] at e; omega
        have ha' := Nat.le_of_dvd hn1 (show a ∣ n from ⟨b,e.symm⟩)
        have hb' := Nat.le_of_dvd hn1 (show b ∣ n from ⟨a, by rw [mul_comm]; exact e.symm⟩)
        exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, e⟩
      · exact fun h => ⟨h.2, by omega⟩
    unfold dot
    calc
      _ = ∑ n ∈ Icc 1 N, ∑ p ∈ D,
          if p.1*p.2 = n then f p.1 * g p.2 * w n else 0 := by
        apply sum_congr rfl
        intro n hn
        rw [ArithmeticFunction.mul_apply, he n hn, sum_mul, sum_filter]
      _ = ∑ p ∈ D, f p.1 * g p.2 * w (p.1*p.2) := by
        rw [sum_comm]
        apply sum_congr rfl
        rintro ⟨a,b⟩ hp
        obtain ⟨ha,hb⟩ := mem_product.mp hp
        have h₁ := Nat.mul_le_mul (mem_Icc.mp ha).1 (mem_Icc.mp hb).1
        dsimp at h₁ ⊢
        rw [sum_ite_eq]
        simp only [mem_Icc]
        split_ifs with h
        · rfl
        · rw [hw _ (by omega), mul_zero]
      _ = _ := by
        rw [sum_product]
        simp_rw [mul_sum, mul_assoc]

  let lin (N u : ℕ) (w : ℕ → ℝ) : ℝ :=
    ∑ d ∈ Icc 1 u, (moebius d : ℝ) *
      ((∑ m ∈ Icc 1 N, Real.log (m : ℝ) * w (d*m)) -
       ∑ e ∈ Icc 1 u, vonMangoldt e * ∑ m ∈ Icc 1 N, w (d*e*m))

  let bil (N u : ℕ) (w : ℕ → ℝ) : ℝ :=
    ∑ b ∈ Ioc u N, (∑ d ∈ b.divisors with d ≤ u, (moebius d : ℝ)) *
      ∑ e ∈ Ioc u N, vonMangoldt e * w (b*e)

  have rect_low {N u : ℕ} (hu : u ≤ N)
      {w : ℕ → ℝ} (hw : ∀ n, N < n → w n = 0) (f g : ArithmeticFunction ℝ) :
      dot N w (low u f * g) =
      ∑ d ∈ Icc 1 u, f d * ∑ m ∈ Icc 1 N, g m * w (d*m) := by
    rw [rect N w hw]
    symm
    calc
      _ = ∑ d ∈ Icc 1 u, low u f d * ∑ m ∈ Icc 1 N, g m * w (d*m) := by
        apply sum_congr rfl
        intro d hd
        rw [low_val, if_pos (mem_Icc.mp hd).2]
      _ = _ := by
        apply sum_subset (Icc_subset_Icc (le_refl _) hu)
        intro d hd hd'
        rw [low_val, if_neg (fun he => hd' (mem_Icc.mpr ⟨(mem_Icc.mp hd).1,he⟩)), zero_mul]

  have dot_I {N u : ℕ} (hu : u ≤ N)
      {w : ℕ → ℝ} (hw : ∀ n, N < n → w n = 0) : dot N w (I u) = lin N u w := by
    unfold I M T lin
    rw [dot_sub, rect_low hu hw, rect_low hu hw, ← sum_sub_distrib]
    apply sum_congr rfl
    intro d hd
    have hd1 := (mem_Icc.mp hd).1
    have hs : ∀ n : ℕ, N < n → w (d*n) = 0 :=
      fun n hn => hw _ (lt_of_lt_of_le hn (Nat.le_mul_of_pos_left n hd1))
    rw [← mul_sub]
    congr 1
    congr 1
    change dot N (fun n => w (d*n)) (low u vonMangoldt * (zeta : ArithmeticFunction ℝ)) = _
    rw [rect_low hu (w := fun n => w (d*n)) hs]
    apply sum_congr rfl
    intro e _
    congr 1
    apply sum_congr rfl
    intro m hm
    have hm1 := (mem_Icc.mp hm).1
    simp [zeta_apply, show m ≠ 0 by omega, mul_assoc]

  have rect_high {N u : ℕ} {w : ℕ → ℝ} (hw : ∀ n, N < n → w n = 0)
      (f g : ArithmeticFunction ℝ) (hf : ∀ n, n ≤ u → f n = 0) (hg : ∀ n, n ≤ u → g n = 0) :
      dot N w (f*g) = ∑ b ∈ Ioc u N, f b * ∑ e ∈ Ioc u N, g e * w (b*e) := by
    rw [rect N w hw]
    have sub : Ioc u N ⊆ Icc 1 N := by
      intro a ha
      obtain ⟨h1,h2⟩ := mem_Ioc.mp ha
      exact mem_Icc.mpr ⟨by omega,h2⟩
    have cutzero (f : ArithmeticFunction ℝ) (h : ∀ n, n ≤ u → f n = 0) (g : ℕ → ℝ) :
        ∑ a ∈ Icc 1 N, f a * g a = ∑ a ∈ Ioc u N, f a * g a := by
      symm
      apply sum_subset sub
      intro a ha hna
      rw [h a (le_of_not_gt (fun t => hna (mem_Ioc.mpr ⟨t,(mem_Icc.mp ha).2⟩))), zero_mul]
    rw [cutzero f hf]
    exact sum_congr rfl fun b _ => by rw [cutzero g hg]

  have dot_J {N u : ℕ} (hu : 1 ≤ u)
      {w : ℕ → ℝ} (hw : ∀ n, N < n → w n = 0) : dot N w (J u) = bil N u w := by
    unfold J bil
    rw [rect_high hw _ _ (nil_B u) (nil_T u)]
    apply sum_congr rfl
    intro b hb
    have h := (mem_Ioc.mp hb).1
    rw [sub_val, B_val, one_apply, if_neg (by omega), sub_zero]
    congr 1
    apply sum_congr rfl
    intro e he
    have h' := (mem_Ioc.mp he).1
    rw [sub_val]
    unfold T
    rw [low_val, if_neg (by omega), sub_zero]

  -- Squarefree shifts allow the von Mangoldt sum to detect actual primes.
  let signal (f : ℕ → ℕ) (u r : ℕ) : ℝ :=
    if u < r ∧ r ≤ u^5 ∧ Squarefree r ∧ (f (r-1)).Prime then 1 else 0

  let evenCount (N : ℕ) (w : ℕ → ℝ) : ℝ := ∑ r ∈ Icc 1 N with 2 ∣ r, w r

  let part (n : ℕ) := Fintype.card (Nat.Partition n)

  have signal_ne {f : ℕ → ℕ} {u r : ℕ} (h : signal f u r ≠ 0) :
      u < r ∧ r ≤ u^5 ∧ Squarefree r ∧ (f (r-1)).Prime := by
    unfold signal at h
    split_ifs at h with he
    · exact he
    · contradiction

  -- Discard the two forbidden residue classes before estimating the bilinear sum.
  have restrictions {u r : ℕ} (hu : 7 ≤ u) (h : signal part u r ≠ 0) :
      ¬5 ∣ r ∧ r%7 ≠ 6 := by
    obtain ⟨hr,_,_,hp⟩ := signal_ne h
    unfold part at hp
    have hc := card_part (r-1)
    constructor
    · intro h₅
      have h' := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp
        (ram_five (r-1) (by omega))
      omega
    · intro h₇
      have h' := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hp).mp
        (ramanujan (r-1) (by omega))
      omega

  let block (u b : ℕ) : ℝ :=
    ∑ e ∈ Ioc u (u^5/b) with e.Prime ∧ ¬e ∣ b ∧ (b*e)%7 ≠ 6 ∧ (part (b*e-1)).Prime,
      Real.log (e : ℝ)

  let comp (u : ℕ) : ℝ :=
    ∑ b ∈ Ioc u (u^5/(u+1)) with Squarefree b ∧ ¬5 ∣ b,
      (∑ d ∈ b.divisors with d ≤ u, (moebius d : ℝ)) * block u b

  have inner_block {u b : ℕ} (hu : 7 ≤ u) (hb : u < b) (hs : Squarefree b) :
      (∑ e ∈ Ioc u (u^5), vonMangoldt e * signal part u (b*e)) = block u b := by
    have bp : 0 < b := by omega
    let D := (Ioc u (u^5/b)).filter
      (fun e => e.Prime ∧ ¬e ∣ b ∧ (b*e)%7 ≠ 6 ∧ (part (b*e-1)).Prime)
    have hd : D ⊆ Ioc u (u^5) := by
      intro e he
      obtain ⟨⟨h₁,h₂⟩,_⟩ := And.imp_left mem_Ioc.mp (mem_filter.mp he)
      exact mem_Ioc.mpr ⟨h₁,h₂.trans (Nat.div_le_self _ _)⟩
    symm
    calc
      _ = ∑ e ∈ D, vonMangoldt e * signal part u (b*e) := by
        apply sum_congr rfl
        intro e he
        obtain ⟨he,hp,hc,_,hq⟩ := mem_filter.mp he
        obtain ⟨he',hbe⟩ := mem_Ioc.mp he
        have hz : u < b * e := lt_of_lt_of_le he' (Nat.le_mul_of_pos_left _ bp)
        have hr : b*e ≤ u^5 := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le bp).mp hbe
        have hf : Squarefree (b * e) :=
          (Nat.squarefree_mul (hp.coprime_iff_not_dvd.mpr hc).symm).mpr
            ⟨hs,(Nat.prime_iff.mp hp).squarefree⟩
        unfold signal
        rw [if_pos ⟨hz,hr,hf,hq⟩, mul_one, vonMangoldt_apply_prime hp]
      _ = _ := by
        apply sum_subset hd
        intro e he hne
        by_contra h
        obtain ⟨hv, hw⟩ := mul_ne_zero_iff.mp h
        obtain ⟨_,hh,hs',hp⟩ := signal_ne hw
        obtain ⟨hc,_,hef⟩ := Nat.squarefree_mul_iff.mp hs'
        have he' := sq_von e hef hv
        exact hne (mem_filter.mpr ⟨mem_Ioc.mpr
          ⟨(mem_Ioc.mp he).1,(Nat.le_div_iff_mul_le bp).mpr (by rw [mul_comm]; exact hh)⟩,
          he',he'.coprime_iff_not_dvd.mp hc.symm,(restrictions hu hw).2,hp⟩)

  have composite_sum {u : ℕ} (hu : 7 ≤ u) :
      bil (u^5) u (signal part u) = comp u := by
    let D := (Ioc u (u^5/(u+1))).filter (fun b => Squarefree b ∧ ¬5 ∣ b)
    have hd : D ⊆ Ioc u (u^5) := by
      intro b hb
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp hb).1
      exact mem_Ioc.mpr ⟨h₁,h₂.trans (Nat.div_le_self _ _)⟩
    unfold bil comp
    symm
    calc
      _ = ∑ b ∈ D, (∑ d ∈ b.divisors with d ≤ u, (moebius d : ℝ)) *
          ∑ e ∈ Ioc u (u^5), vonMangoldt e * signal part u (b*e) := by
        apply sum_congr rfl
        intro b hb
        obtain ⟨hb,hs,_⟩ := mem_filter.mp hb
        rw [inner_block hu (mem_Ioc.mp hb).1 hs]
      _ = _ := by
        apply sum_subset hd
        intro b hb hne
        apply mul_eq_zero_of_right
        apply sum_eq_zero
        intro e he
        apply mul_eq_zero_of_right
        by_contra h
        obtain ⟨_,hbe,hs,_⟩ := signal_ne h
        have hd' : b ≤ u^5/(u+1) := (Nat.le_div_iff_mul_le (by omega)).mpr
          ((Nat.mul_le_mul_left b (show u+1 ≤ e from (mem_Ioc.mp he).1)).trans hbe)
        have hn : ¬5 ∣ b := fun h₅ => (restrictions hu h).1 (dvd_mul_of_dvd_left h₅ _)
        exact hne (mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hb).1,hd'⟩,
          (Nat.squarefree_mul_iff.mp hs).2.1, hn⟩)

  have balance (u : ℕ) (hu : 7 ≤ u) (f : ℕ → ℕ) :
      lin (u^5) u (signal f u) - bil (u^5) u (signal f u) =
        dot (u^5) (signal f u) vonMangoldt := by
    have hu' : u ≤ u^5 := Nat.le_self_pow (by decide) _
    have hw : ∀ n : ℕ, u^5 < n → signal f u n = 0 := by
      intro n hn
      by_contra h
      exact Nat.not_le_of_gt hn (signal_ne h).2.1
    have ht : dot (u^5) (signal f u) (T u) = 0 := by
      apply sum_eq_zero
      intro r _
      by_cases h : signal f u r = 0
      · rw [h,mul_zero]
      · unfold T
        rw [low_val,if_neg (not_le_of_gt (signal_ne h).1),zero_mul]
    rw [← dot_I hu' hw, ← dot_J (by omega : 1 ≤ u) hw, ← dot_sub, cancel,
        dot_sub, ht, sub_zero]

  have gain (u : ℕ) (hu : 7 ≤ u) (f : ℕ → ℕ)
      (h : bil (u^5) u (signal f u) < lin (u^5) u (signal f u)) :
      ∃ r : ℕ, u < r ∧ r.Prime ∧ (f (r-1)).Prime := by
    have e := sub_pos.mpr h
    rw [balance u hu f] at e
    have hex : ∃ r : ℕ, vonMangoldt r * signal f u r ≠ 0 := by
      by_contra! hn
      have hz : dot (u^5) (signal f u) vonMangoldt = 0 := sum_eq_zero fun i _ => hn i
      exact e.ne' hz
    obtain ⟨r,hr⟩ := hex
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hr
    obtain ⟨h₃,_,h₄,h₅⟩ := signal_ne h₂
    exact ⟨r,h₃,sq_von r h₄ h₁,h₅⟩

  change Set.Infinite {r : ℕ | r.Prime ∧ (part (r-1)).Prime}
  obtain ⟨C,hC⟩ := hj
  apply Set.infinite_of_forall_exists_gt
  intro X
  obtain ⟨u,hu,hI⟩ := hi X C
  obtain ⟨hx,h7⟩ := max_le_iff.mp hu
  have hJ := hC u h7
  change C + 4 * evenCount (u^5) (signal part u) < lin (u^5) u (signal part u) at hI
  change comp u ≤ C + 4 * evenCount (u^5) (signal part u) at hJ
  rw [← composite_sum h7] at hJ
  obtain ⟨r,hr,hp,hq⟩ := gain u h7 part (lt_of_le_of_lt hJ hI)
  exact ⟨r,⟨hp,hq⟩,lt_of_le_of_lt hx hr⟩

end OMA.R_oeis_a234572_R1_H2_R1
