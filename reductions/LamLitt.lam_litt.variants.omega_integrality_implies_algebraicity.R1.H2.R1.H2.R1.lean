import OMAReductions.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R1_H2_R1

-- Reduction LamLitt.lam_litt.variants.omega_integrality_implies_algebraicity.R1.H2.R1.H2.R1 of step LamLitt.lam_litt.variants.omega_integrality_implies_algebraicity.R1.H2.R1.H2
-- Credit: @winsid96

/-!
# A local Gauss criterion for the Lam–Litt array

Write b(j,r) = a(j,r)/r! and let Fᵢ be the series with these coefficients. The
recurrence is exactly Fᵢ' = Fᵢ ∑ⱼ Aᵢⱼ Fⱼ. Thus the logarithmic coefficients of Fᵢ
in positive degrees are linear combinations of the preceding b(j,r).

Suppose all b(j,r) for r < pm are p-integral. Then b(i,pm) is p-integral if and
only if the logarithmic coefficients at pm and m differ by a multiple of pm
in the local ring. This test uses only the prefix already known to be integral.
We prove it by stripping successive factors 1-cX^k and proving the congruence
for a single factor, including at 2. At indices prime to p the ODE suffices.

H1 asks for the first power of p in the difference. H2 asks for the additional
precision only at indices divisible by p² and only when the first test passes.
Both are necessary as well as sufficient together. The fixed-m input and the
uniform-in-m conclusions have the same quantifier order as in the parent.

For the global integral version of the logarithmic criterion see the proof of
OEIS A113424 in this repository. Here we work at a single prime and a single
degree with just an integral prefix. The array normalization and factorial
test come from the imported reduction of @PythonProgrammer77.
-/

namespace OMA.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R1_H2_R1_H2_R1

open Filter PowerSeries
open scoped Classical

/-- First digit. Test the logarithmic coefficients modulo p, up to and
including the first position where an ordinary coefficient could fail. -/
def H1 : Prop :=
  ∀ (ι : Type) [Fintype ι] (A : ι → ι → ℤ) (a : ι → ℕ → ℤ),
    (∀ i, a i 0 = 1) →
    (∀ i n, a i (n+1) = ∑ t ∈ Finset.HasAntidiagonal.antidiagonal n,
      (n.choose t.2 : ℤ) * a i t.1 * ∑ j, A i j * a j t.2) →
    (∀ m : ℕ, ∀ᶠ p : ℕ in atTop, p.Prime → ∀ i, (p : ℤ)^m ∣ a i (p*m)) →
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ m : ℕ, 0 < m →
      let b := fun j r => (a j r : ℚ) / r.factorial
      (∀ j, ∀ r < p*m, (b j r).den.Coprime p) →
      ∀ i,
      let d := ∑ j, (A i j : ℚ) * (b j (p*m-1) - b j (m-1))
      (d / p).den.Coprime p

/-- Lifting. Only indices divisible by p² can need extra precision. -/
def H2 : Prop :=
  ∀ (ι : Type) [Fintype ι] (A : ι → ι → ℤ) (a : ι → ℕ → ℤ),
    (∀ i, a i 0 = 1) →
    (∀ i n, a i (n+1) = ∑ t ∈ Finset.HasAntidiagonal.antidiagonal n,
      (n.choose t.2 : ℤ) * a i t.1 * ∑ j, A i j * a j t.2) →
    (∀ m : ℕ, ∀ᶠ p : ℕ in atTop, p.Prime → ∀ i, (p : ℤ)^m ∣ a i (p*m)) →
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ m : ℕ, 0 < m →
      let b := fun j r => (a j r : ℚ) / r.factorial
      (∀ j, ∀ r < p*m, (b j r).den.Coprime p) →
      ∀ i,
      let d := ∑ j, (A i j : ℚ) * (b j (p*m-1) - b j (m-1))
      p ∣ m → (d / p).den.Coprime p → (d / ((p*m : ℕ) : ℚ)).den.Coprime p

section

lemma inv_in_local {p : ℕ} (hp : p.Prime) (R : Subalgebra ℤ ℚ)
    (hr : ∀ r : ℚ, r ∈ R ↔ r.den.Coprime p)
    (n : ℕ) (hn : ¬p ∣ n) : (n : ℚ)⁻¹ ∈ R := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact hn (dvd_zero _))
  rw [hr, Rat.inv_natCast_den_of_pos hn0]
  exact (hp.coprime_iff_not_dvd.mpr hn).symm

/-- Fermat for the local subring of the rationals. -/
lemma local_fermat {p : ℕ} (hp : p.Prime) (R : Subalgebra ℤ ℚ)
    (hr : ∀ r : ℚ, r ∈ R ↔ r.den.Coprime p) (x : R) : (p : R) ∣ x ^ p - x := by
  let a : ℚ := x
  have cop := (hr a).mp x.property
  have unit := inv_in_local hp R hr a.den (hp.coprime_iff_not_dvd.mp cop.symm)
  obtain ⟨u,hu⟩ := Int.prime_dvd_pow_self_sub hp a.num
  obtain ⟨v,hv⟩ := Int.prime_dvd_pow_self_sub hp (a.den : ℤ)
  refine ⟨⟨((u : ℚ) - (v : ℚ) * a) * ((a.den : ℚ)⁻¹) ^ p,
    R.mul_mem (R.sub_mem (R.intCast_mem _) (R.mul_mem (R.intCast_mem _) x.property))
      (R.pow_mem unit _)⟩, ?_⟩
  apply Subtype.ext
  simp only [Subalgebra.coe_sub, Subalgebra.coe_pow, Subalgebra.coe_mul]
  change a ^ p - a = (p : ℚ) * (((u : ℚ) - (v : ℚ) * a) * ((a.den : ℚ)⁻¹) ^ p)
  have ueq := congrArg (fun z : ℤ => (z : ℚ)) hu
  have veq := congrArg (fun z : ℤ => (z : ℚ)) hv
  push_cast at ueq veq
  rw [inv_pow, ← mul_assoc, ← div_eq_mul_inv]
  apply (eq_div_iff (pow_ne_zero _ (by exact_mod_cast a.den_ne_zero))).mpr
  rw [sub_mul, ← mul_pow, Rat.mul_den_eq_num]
  linear_combination ueq - a * veq - Rat.mul_den_eq_num a

/-- Raising a congruence to the p-th power gains one p, also for p = 2. -/
lemma gain_prime {S : Type} [CommRing S] {p m : ℕ} {x y : S}
    (h : (p : S) * m ∣ x - y) :
    (p : S) * ((p : S) * m) ∣ x ^ p - y ^ p := by
  rw [← geom_sum₂_mul]
  exact mul_dvd_mul (dvd_geom_sum₂_self (dvd_of_mul_right_dvd h)) h

lemma local_lift {p : ℕ} (hp : p.Prime) (R : Subalgebra ℤ ℚ)
    (hr : ∀ r : ℚ, r ∈ R ↔ r.den.Coprime p) (x : R) (m : ℕ) (hm : 0 < m) :
    (p : R) * m ∣ x ^ (p * m) - x ^ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hd : p ∣ m
    · obtain ⟨k, rfl⟩ := hd
      have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
      have lt : k < p * k := by nlinarith [hp.two_le]
      have step := gain_prime (ih k lt hk)
      rw [← pow_mul, ← pow_mul, mul_comm (p * k) p, mul_comm k p] at step
      rw [Nat.cast_mul]
      exact step
    · have hf := local_fermat hp R hr (x ^ m)
      rw [← pow_mul, mul_comm m p] at hf
      obtain ⟨z,hz⟩ := hf
      let u : R := ⟨_, inv_in_local hp R hr m hd⟩
      have hu : (m : R) * u = 1 := by
        apply Subtype.ext
        change (m : ℚ) * (m : ℚ)⁻¹ = 1
        exact mul_inv_cancel₀ (by exact_mod_cast hm.ne')
      refine ⟨u * z, ?_⟩
      rw [hz, mul_assoc, ← mul_assoc (m : R), hu, one_mul]

end

section

/-- A single removed Euler factor has the required Gauss congruence.
The input d gives its logarithmic coefficients in positive degrees. -/
lemma factor_congruence {p k m : ℕ} (hp : p.Prime) (hk : 0 < k) (hm : 0 < m)
    (R : Subalgebra ℤ ℚ) (hr : ∀ r : ℚ, r ∈ R ↔ r.den.Coprime p)
    (c : ℚ) (hc : c ∈ R) (d : ℕ → ℚ)
    (hd : ∀ n, 0 < n → d n = if k ∣ n then (k : ℚ) * c ^ (n / k) else 0) :
    ∃ z ∈ R, d (p * m) - d m = ((p * m : ℕ) : ℚ) * z := by
  rw [hd _ (Nat.mul_pos hp.pos hm), hd _ hm]
  by_cases a : k ∣ m
  · obtain ⟨l, rfl⟩ := a
    have hl : 0 < l := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
    rw [show p * (k*l) = k * (p*l) by ring, if_pos (dvd_mul_right k _),
        if_pos (dvd_mul_right k _), Nat.mul_div_cancel_left _ hk, Nat.mul_div_cancel_left _ hk]
    obtain ⟨z,hz⟩ := local_lift hp R hr ⟨c,hc⟩ l hl
    have eq := congrArg (fun b : R => (b : ℚ)) hz
    simp only [Subalgebra.coe_sub, Subalgebra.coe_pow, Subalgebra.coe_mul] at eq
    change c ^ (p*l) - c ^ l = (p : ℚ) * l * (z : ℚ) at eq
    refine ⟨z, z.property, ?_⟩
    rw [← mul_sub, eq, Nat.cast_mul, Nat.cast_mul]
    ring
  rw [if_neg a, sub_zero]
  by_cases b : k ∣ p * m
  · obtain ⟨l,hl⟩ := b
    have h : ¬p ∣ l := by
      rintro ⟨r, rfl⟩
      apply a
      refine ⟨r, Nat.eq_of_mul_eq_mul_left hp.pos ?_⟩
      rw [hl]; ring
    have pos : 0 < l := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hl; exact (Nat.mul_pos hp.pos hm).ne' hl)
    rw [hl, if_pos (dvd_mul_right k _), Nat.mul_div_cancel_left _ hk]
    refine ⟨(l : ℚ)⁻¹ * c ^ l, R.mul_mem (inv_in_local hp R hr l h) (R.pow_mem hc _), ?_⟩
    rw [Nat.cast_mul, mul_assoc, ← mul_assoc (l : ℚ), mul_inv_cancel₀
      (by exact_mod_cast pos.ne'), one_mul]
  · exact ⟨0, R.zero_mem, by rw [if_neg b, mul_zero]⟩

lemma euler_coeff (F : PowerSeries ℚ) (n : ℕ) :
    coeff n (X * derivative ℚ F) = (n : ℚ) * coeff n F := by
  cases n with
  | zero => rw [coeff_zero_X_mul, Nat.cast_zero, zero_mul]
  | succ n =>
    rw [← pow_one (X : PowerSeries ℚ), coeff_X_pow_mul, coeff_derivative, Nat.cast_succ, mul_comm]

lemma remove_coeff (c : ℚ) (F : PowerSeries ℚ) (k n : ℕ) :
    coeff n ((1 - C c * X ^ k) * F) =
      coeff n F - c * (if k ≤ n then coeff (n-k) F else 0) := by
  rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_X_pow_mul']

/-- Logarithmic coefficients of the factor 1-cX^k with the minus sign removed. -/
lemma factor_series {k : ℕ} (hk : 0 < k) (c : ℚ) :
    ∃ D : PowerSeries ℚ,
      (∀ n, 0 < n → coeff n D = if k ∣ n then (k : ℚ) * c ^ (n / k) else 0) ∧
      (1 - C c * X ^ k) * D = X * derivative ℚ (C c * X ^ k) := by
  let D := PowerSeries.mk fun n => if n = 0 then 0 else
    if k ∣ n then (k : ℚ) * c ^ (n / k) else 0
  have hd (n : ℕ) (hn : 0 < n) :
      coeff n D = if k ∣ n then (k : ℚ) * c ^ (n / k) else 0 := by
    simp only [D, coeff_mk, if_neg hn.ne']
  refine ⟨D, hd, ?_⟩
  ext n
  rw [remove_coeff, euler_coeff, coeff_C_mul_X_pow]
  rcases lt_trichotomy n k with lt | eq | gt
  · rw [if_neg lt.not_ge, mul_zero, sub_zero, if_neg lt.ne, mul_zero]
    by_cases h : n = 0
    · simp [D, h]
    rw [hd n (by omega), if_neg (fun hkn => lt.not_ge (Nat.le_of_dvd (by omega) hkn))]
  · subst n
    rw [hd k hk, if_pos (dvd_refl k), Nat.div_self hk, pow_one, if_pos le_rfl,
      Nat.sub_self, if_pos rfl]
    simp [D]
  · rw [if_pos gt.le, if_neg gt.ne', mul_zero, hd n (by omega), hd (n-k) (by omega)]
    by_cases hkn : k ∣ n
    · have hsub := Nat.dvd_sub hkn (dvd_refl k)
      rw [if_pos hkn, if_pos hsub, Nat.div_eq_sub_div hk gt.le, pow_succ]
      ring
    · rw [if_neg hkn, if_neg (fun h => hkn ((Nat.dvd_sub_iff_left gt.le (dvd_refl k)).mp h))]
      ring

lemma remove_log {k : ℕ} {c : ℚ} {F B D : PowerSeries ℚ}
    (he : X * derivative ℚ F = F * B)
    (hD : (1 - C c * X ^ k) * D = X * derivative ℚ (C c * X ^ k)) :
    X * derivative ℚ ((1 - C c * X ^ k) * F) = ((1 - C c * X ^ k) * F) * (B - D) := by
  rw [Derivation.leibniz, map_sub, derivative_one]
  simp only [smul_eq_mul]
  linear_combination (1 - C c * X ^ k) * he + F * hD

/-- If a unit has no positive coefficients below N, the product with its
logarithmic derivative agrees there with the logarithmic derivative itself. -/
lemma flat_coeff {F B : PowerSeries ℚ} {N : ℕ}
    (h0 : coeff 0 F = 1) (b0 : coeff 0 B = 0)
    (flat : ∀ i, 0 < i → i < N → coeff i F = 0)
    (he : X * derivative ℚ F = F * B) (k : ℕ) (hk : k ≤ N) :
    (k : ℚ) * coeff k F = coeff k B := by
  rw [← euler_coeff, he, coeff_mul]
  rw [Finset.sum_eq_single (0,k)]
  · simp [h0]
  · rintro ⟨i,j⟩ hij ne
    have sum : i+j = k := by simpa using hij
    have pos : 0 < i := by
      by_contra! bad
      exact ne (Prod.ext (show i = 0 by omega) (show j = k by omega))
    change coeff i F * coeff j B = 0
    by_cases hj : j = 0
    · rw [hj, b0, mul_zero]
    · rw [flat i pos (by omega), zero_mul]
  · simp

lemma remove_preserves {p k m : ℕ} (hp : p.Prime) (hk : 0 < k) (hm : 0 < m)
    (R : Subalgebra ℤ ℚ) (hr : ∀ r : ℚ, r ∈ R ↔ r.den.Coprime p)
    {F B : PowerSeries ℚ} (he : X * derivative ℚ F = F * B)
    (h0 : coeff 0 F = 1)
    (jet : ∀ j < p*m, coeff j F ∈ R)
    (flat : ∀ j, 0 < j → j < k → coeff j F = 0)
    (stop : k ≤ p*m) :
    coeff (p*m) F ∈ R ↔
      ∃ z ∈ R, coeff (p*m) B - coeff m B = ((p*m : ℕ) : ℚ) * z := by
  induction stop using Nat.decreasingInduction generalizing F B with
  | self =>
    have b0 : coeff 0 B = 0 := by
      have b := congrArg (coeff 0) he
      have one := h0
      rw [coeff_zero_eq_constantCoeff] at one ⊢
      simpa [coeff_zero_eq_constantCoeff, one] using b.symm
    have atN := flat_coeff h0 b0 flat he (p*m) le_rfl
    have lt : m < p*m := by nlinarith [hp.two_le]
    have atM := flat_coeff h0 b0 flat he m lt.le
    rw [flat m hm lt, mul_zero] at atM
    rw [← atN, ← atM, sub_zero]
    constructor
    · exact fun h => ⟨_,h,rfl⟩
    · rintro ⟨z,hz,eq⟩
      have pos : ((p*m : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hp.pos hm).ne'
      rwa [mul_left_cancel₀ pos eq]
  | of_succ k lt ih =>
    let c := coeff k F
    have hc : c ∈ R := jet k lt
    obtain ⟨D,hd,hD⟩ := factor_series hk c
    let G := (1 - C c * X ^ k) * F
    have g0 : coeff 0 G = 1 := by
      dsimp only [G]
      rw [remove_coeff, if_neg (by omega), mul_zero, sub_zero, h0]
    have reg (j : ℕ) (hj : j ≤ p*m) :
        c * (if k ≤ j then coeff (j-k) F else 0) ∈ R := by
      apply R.mul_mem hc
      split
      · exact jet _ (by omega)
      · exact R.zero_mem
    have gjet (j : ℕ) (hj : j < p*m) : coeff j G ∈ R := by
      dsimp only [G]
      rw [remove_coeff]
      exact R.sub_mem (jet j hj) (reg j hj.le)
    have next (j : ℕ) (hj : 0 < j) (le : j < k+1) : coeff j G = 0 := by
      dsimp only [G]
      rw [remove_coeff]
      rcases lt_or_eq_of_le (show j ≤ k by omega) with h | h
      · rw [flat j hj h, if_neg h.not_ge, mul_zero, sub_zero]
      · subst j
        rw [if_pos le_rfl, Nat.sub_self, h0, mul_one, sub_self]
    have prev := ih (by omega) (remove_log he hD) g0 gjet next
    obtain ⟨z,hz,eq⟩ := factor_congruence hp hk hm R hr c hc (fun i => coeff i D) hd
    have equiv : coeff (p*m) F ∈ R ↔ coeff (p*m) G ∈ R := by
      dsimp only [G]
      rw [remove_coeff]
      exact ⟨fun h => R.sub_mem h (reg (p*m) le_rfl), fun h => by
        simpa using R.add_mem h (reg (p*m) le_rfl)⟩
    rw [equiv, prev, map_sub, map_sub]
    constructor
    · rintro ⟨w,hw,ew⟩
      refine ⟨w + z, R.add_mem hw hz, ?_⟩
      linear_combination ew + eq
    · rintro ⟨w,hw,ew⟩
      refine ⟨w - z, R.sub_mem hw hz, ?_⟩
      linear_combination ew - eq

/-- Reverse the parent's coefficient calculation for the given array. -/
lemma from_array {ι : Type} [Fintype ι] (A : ι → ι → ℤ) (a : ι → ℕ → ℤ)
    (ha : ∀ i, a i 0 = 1)
    (recA : ∀ i n, a i (n+1) = ∑ t ∈ Finset.HasAntidiagonal.antidiagonal n,
      (n.choose t.2 : ℤ) * a i t.1 * ∑ j, A i j * a j t.2) :
    ∃ F : ι → PowerSeries ℚ, (∀ i, coeff 0 (F i) = 1) ∧
      (∀ i, derivative ℚ (F i) = F i * ∑ j, (A i j : ℚ) • F j) ∧
      (∀ i n, coeff n (F i) = (a i n : ℚ) / n.factorial) := by
  let F (i : ι) := PowerSeries.mk fun n => (a i n : ℚ) / n.factorial
  have scale (i : ι) (n : ℕ) : (n.factorial : ℚ) * coeff n (F i) = a i n := by
    dsimp only [F]
    rw [coeff_mk, mul_div_cancel₀ _ (by exact_mod_cast (Nat.factorial_ne_zero n))]
  refine ⟨F, fun i => by simp [F,ha], ?_, fun _ _ => coeff_mk _ _⟩
  intro i
  ext n
  apply mul_left_cancel₀ (show (n.factorial : ℚ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero n)
  rw [coeff_derivative, coeff_mul]
  have first : (n.factorial : ℚ) * (coeff (n + 1) (F i) * (n + 1)) = a i (n+1) := by
    rw [← scale, Nat.factorial_succ]
    push_cast
    ring
  rw [first, recA, Finset.mul_sum]
  push_cast
  simp only [map_sum, coeff_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hn : t.1 + t.2 = n := by simpa using ht
  rw [← hn, ← Nat.add_choose_mul_factorial_mul_factorial]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← scale i t.1, ← scale j t.2]
  ring

/-- The next coefficient at pm is p-integral exactly when the logarithmic
coefficient difference is divisible by pm in the local ring. -/
lemma gauss_step {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (R : Subalgebra ℤ ℚ) (hr : ∀ r : ℚ, r ∈ R ↔ r.den.Coprime p)
    {F B : PowerSeries ℚ} (he : X * derivative ℚ F = F * B)
    (h0 : coeff 0 F = 1) (jet : ∀ j < p*m, coeff j F ∈ R) :
    coeff (p*m) F ∈ R ↔ (coeff (p*m) B - coeff m B) / ((p*m : ℕ) : ℚ) ∈ R := by
  have pos := Nat.mul_pos hp.pos hm
  have hn : ((p*m : ℕ) : ℚ) ≠ 0 := by exact_mod_cast pos.ne'
  rw [remove_preserves hp (by decide : 0 < 1) hm R hr he h0 jet
    (fun _ h h' => by omega) pos]
  constructor
  · rintro ⟨z,hz,eq⟩
    rwa [eq, mul_div_cancel_left₀ _ hn]
  · exact fun h => ⟨_,h,(mul_div_cancel₀ _ hn).symm⟩

lemma logarithmic_step {ι : Type} [Fintype ι] (A : ι → ι → ℤ) (F : ι → PowerSeries ℚ)
    (h0 : ∀ i, coeff 0 (F i) = 1)
    (he : ∀ i, derivative ℚ (F i) = F i * ∑ j, (A i j : ℚ) • F j)
    {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (R : Subalgebra ℤ ℚ) (hr : ∀ r : ℚ, r ∈ R ↔ r.den.Coprime p)
    (jet : ∀ j, ∀ r < p*m, coeff r (F j) ∈ R) (i : ι) :
    coeff (p*m) (F i) ∈ R ↔
      (∑ j, (A i j : ℚ) * (coeff (p*m-1) (F j) - coeff (m-1) (F j))) /
        ((p*m : ℕ) : ℚ) ∈ R := by
  let B := X * ∑ j, (A i j : ℚ) • F j
  have eq : X * derivative ℚ (F i) = F i * B := by
    dsimp only [B]; rw [he]; ring
  have cx (r : ℕ) (h : 0 < r) :
      coeff r B = ∑ j, (A i j : ℚ) * coeff (r-1) (F j) := by
    dsimp only [B]
    rw [← pow_one (X : PowerSeries ℚ), coeff_X_pow_mul', if_pos (show 1 ≤ r from h), map_sum]
    simp only [coeff_smul, smul_eq_mul]
  rw [gauss_step hp hm R hr eq (h0 i) (jet i), cx _ (Nat.mul_pos hp.pos hm), cx _ hm,
    ← Finset.sum_sub_distrib]
  simp only [mul_sub]

lemma regular_index {ι : Type} [Fintype ι] (A : ι → ι → ℤ) (F : ι → PowerSeries ℚ)
    (he : ∀ i, derivative ℚ (F i) = F i * ∑ j, (A i j : ℚ) • F j)
    {p n : ℕ} (hp : p.Prime) (hn : ¬ p ∣ n)
    (R : Subalgebra ℤ ℚ) (hr : ∀ r : ℚ, r ∈ R ↔ r.den.Coprime p)
    (jet : ∀ j, ∀ r < n, coeff r (F j) ∈ R) (i : ι) :
    coeff n (F i) ∈ R := by
  have inv := inv_in_local hp R hr n hn
  have nonzero : (n : ℚ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by rintro rfl; exact hn (dvd_zero _))
  have val : (n : ℚ) * coeff n (F i) ∈ R := by
    rw [← euler_coeff, he, ← pow_one (X : PowerSeries ℚ), coeff_X_pow_mul']
    split
    · rename_i h
      rw [coeff_mul]
      apply R.sum_mem
      intro t ht
      have e : t.1 + t.2 = n - 1 := by simpa using ht
      apply R.mul_mem (jet i _ (by omega))
      rw [map_sum]
      refine R.sum_mem fun j _ => ?_
      rw [coeff_smul, smul_eq_mul]
      exact R.mul_mem (R.intCast_mem _) (jet j _ (by omega))
    · exact R.zero_mem
  simpa only [← mul_assoc, inv_mul_cancel₀ nonzero, one_mul] using R.mul_mem inv val

end

section

/-- At a candidate first bad index, only earlier entries of the given integer
array occur in the congruence on the right. -/
lemma array_step {ι : Type} [Fintype ι] (A : ι → ι → ℤ) (a : ι → ℕ → ℤ)
    (ha : ∀ i, a i 0 = 1)
    (recA : ∀ i n, a i (n+1) = ∑ t ∈ Finset.HasAntidiagonal.antidiagonal n,
      (n.choose t.2 : ℤ) * a i t.1 * ∑ j, A i j * a j t.2)
    {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (jet : ∀ j, ∀ r < p*m, ((a j r : ℚ) / r.factorial).den.Coprime p) (i : ι) :
    let b := fun j r => (a j r : ℚ) / r.factorial
    let d := ∑ j, (A i j : ℚ) * (b j (p*m-1) - b j (m-1))
    (b i (p*m)).den.Coprime p ↔ (d / ((p*m : ℕ) : ℚ)).den.Coprime p := by
  obtain ⟨F,h0,he,co⟩ := from_array A a ha recA
  obtain ⟨R,hr⟩ := OMA.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R1_H2_R1.prime_algebras
  have good (j : ι) (r : ℕ) (lt : r < p*m) : coeff r (F j) ∈ R p := by
    rw [hr, co]
    exact jet j r lt
  have step := logarithmic_step A F h0 he hp hm (R p) (hr p) good i
  simp only [hr, co] at step
  exact step

lemma array_regular {ι : Type} [Fintype ι] (A : ι → ι → ℤ) (a : ι → ℕ → ℤ)
    (ha : ∀ i, a i 0 = 1)
    (recA : ∀ i n, a i (n+1) = ∑ t ∈ Finset.HasAntidiagonal.antidiagonal n,
      (n.choose t.2 : ℤ) * a i t.1 * ∑ j, A i j * a j t.2)
    {p r : ℕ} (hp : p.Prime) (hn : ¬ p ∣ r)
    (jet : ∀ j, ∀ t < r, ((a j t : ℚ) / t.factorial).den.Coprime p) (i : ι) :
    ((a i r : ℚ) / r.factorial).den.Coprime p := by
  obtain ⟨F,_,he,co⟩ := from_array A a ha recA
  obtain ⟨R,hr⟩ := OMA.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R1_H2_R1.prime_algebras
  rw [← co, ← hr]
  apply regular_index A F he hp hn _ (hr p) _ i
  intro j t lt
  rw [hr, co]
  exact jet j t lt

lemma factorial_bridge (x : ℤ) (n : ℕ) {p : ℕ} (hp : p.Prime) :
    ((x : ℚ) / n.factorial).den.Coprime p ↔
      (p : ℤ) ^ (n.factorial.factorization p) ∣ x := by
  apply OMA.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R1_H2_R1.factorial_test _ _ _ _ hp
  exact mul_div_cancel₀ _ (by exact_mod_cast Nat.factorial_ne_zero n)

lemma weaken_digit {p m : ℕ} (_hp : p.Prime) (hm : 0 < m) (d : ℚ)
    (h : (d / ((p*m : ℕ) : ℚ)).den.Coprime p) : (d / p).den.Coprime p := by
  obtain ⟨R,hr⟩ := OMA.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R1_H2_R1.prime_algebras
  rw [← hr] at h ⊢
  have nz : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have eq : d / (p : ℚ) = d / ((p*m : ℕ) : ℚ) * m := by
    rw [Nat.cast_mul, ← div_div, div_mul_cancel₀ _ nz]
  rw [eq]
  exact (R p).mul_mem h ((R p).natCast_mem _)

lemma use_digit {p m : ℕ} (hp : p.Prime) (hn : ¬ p ∣ m) (d : ℚ)
    (h : (d / p).den.Coprime p) : (d / ((p*m : ℕ) : ℚ)).den.Coprime p := by
  obtain ⟨R,hr⟩ := OMA.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R1_H2_R1.prime_algebras
  rw [← hr] at h ⊢
  rw [Nat.cast_mul, ← div_div, div_eq_mul_inv _ (m : ℚ)]
  exact (R p).mul_mem h (inv_in_local hp _ (hr p) m hn)

theorem main : H1 → H2 → OMA.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R1_H2_R1.H2 := by
  intro digit lift ι inst A a ha recA win
  filter_upwards [digit ι A a ha recA win, lift ι A a ha recA win] with p first more
  intro hp
  have allTerms (r : ℕ) (i : ι) : ((a i r : ℚ) / r.factorial).den.Coprime p := by
    induction r using Nat.strong_induction_on generalizing i with
    | h r ih =>
      have jet (j : ι) (t : ℕ) (lt : t < r) :
          ((a j t : ℚ) / t.factorial).den.Coprime p := ih t lt j
      by_cases z : r = 0
      · subst r; simp [ha]
      by_cases hd : p ∣ r
      · obtain ⟨m,rfl⟩ := hd
        have hm : 0 < m := by
          by_contra! zero
          rw [Nat.eq_zero_of_le_zero zero, mul_zero] at z
          contradiction
        apply (array_step A a ha recA hp hm jet i).mpr
        have one := first hp m hm jet i
        by_cases h : p ∣ m
        · exact more hp m hm jet i h one
        · exact use_digit hp h _ one
      · exact array_regular A a ha recA hp hd jet i
  exact fun i m => (factorial_bridge _ _ hp).mp (allTerms (p*m) i)

/-- Both tests are also necessary. Their prime cutoffs may differ. -/
theorem congruence_iff : OMA.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R1_H2_R1.H2 ↔ H1 ∧ H2 := by
  refine ⟨fun result => ⟨?_,?_⟩, fun h => main h.1 h.2⟩
  · intro ι inst A a ha recA win
    filter_upwards [result ι A a ha recA win] with p full
    intro hp m hm b jet i d
    apply weaken_digit hp hm
    apply (array_step A a ha recA hp hm jet i).mp
    exact (factorial_bridge _ _ hp).mpr (full hp i m)
  · intro ι inst A a ha recA win
    filter_upwards [result ι A a ha recA win] with p full
    intro hp m hm b jet i d _ _
    apply (array_step A a ha recA hp hm jet i).mp
    exact (factorial_bridge _ _ hp).mpr (full hp i m)

end

end OMA.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R1_H2_R1_H2_R1
