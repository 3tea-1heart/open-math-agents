import OMAReductions.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_R1_H2_R1

-- Reduction MaximalPrimeGap.shanks_maximal_prime_gap_conjecture.R1.H2.R1.H2.R2 of step MaximalPrimeGap.shanks_maximal_prime_gap_conjecture.R1.H2.R1.H2
-- Credit: @GTXFerrari
-- Source: D. Shanks, On maximal gaps between successive primes, Math. Comp. 18 (1964), 646–651.

/-!
# A relative moment criterion on a sparse sequence of scales

At x = exp(m²), write S(a) for the sum of the a-th powers of the
gaps divided by m⁴ before taking powers. Only the starting prime
has to be below x.

H1 says the critical sum S(m²) does not become exponentially small
on the m² scale. H2 asks for a relative upper bound on a lower moment
compared with 1 + S(m²). The change in order may vary with the sample
but must be at least a fixed fraction of m². Both inputs are conjectural.

There is no absolute upper estimate for S(m²). An unusually large gap
can increase the reference value in H2. The argument obtains a lower
bound at every real cutoff even though the ratios of successive sample
cutoffs grow without bound.
-/

namespace OMA.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_R1_H2_R1_H2_R2

open Filter Finset

/-- A subexponential loss suffices to absorb the added unit. -/
def H1 : Prop :=
  ∀ d : ℝ, 0 < d → ∀ k : ℕ, 0 < k → ∀ᶠ m : ℕ in atTop,
    let s := range (Nat.primeCounting' ⌈Real.exp ((m : ℝ)^2)⌉₊)
    let A := ∑ i ∈ s, ((primeGap i : ℝ) / (m : ℝ)^4) ^ (m^2 : ℕ)
    1 + A ≤ (1+d)^(m^2 / k) * A

/-- A bound for one lower moment per sample, with a macroscopic drop in order. -/
def H2 : Prop :=
  ∀ d : ℝ, 0 < d → ∃ k : ℕ, 0 < k ∧ ∀ᶠ m : ℕ in atTop,
    let s := range (Nat.primeCounting' ⌈Real.exp ((m : ℝ)^2)⌉₊)
    let A := ∑ i ∈ s, ((primeGap i : ℝ) / (m : ℝ)^4) ^ (m^2 : ℕ)
    ∃ j : ℕ, m^2 ≤ k*j ∧ j ≤ m^2 ∧
      (∑ i ∈ s, ((primeGap i : ℝ) / (m : ℝ)^4) ^ (m^2-j)) ≤ (1+d)^j * (1+A)

lemma moment_compare (s : Finset ℕ) (f : ℕ → ℝ) (u : ℝ) (k j : ℕ) (h : j ≤ k)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ u) :
    (∑ i ∈ s, f i ^ k) ≤ u ^ j * ∑ i ∈ s, f i ^ (k-j) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨ha,hb⟩ := hf i hi
  calc
    f i ^ k = f i ^ j * f i ^ (k-j) := by rw [← pow_add, Nat.add_sub_of_le h]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hb _) (pow_nonneg ha _)

/-- A finite comparison independent of the choice of sample and scale. -/
lemma force_max {A B u b : ℝ} {n k j : ℕ} (hn : 0 < n) (hkj : n ≤ k*j)
    (hu : 0 ≤ u) (hb : 1 ≤ b) (ha : 0 ≤ A)
    (h₁ : 1 + A ≤ b^(n/k) * A) (h₂ : B ≤ b^j * (1+A))
    (hc : A ≤ u^j * B) : 1 ≤ b^2 * u := by
  have hj : j ≠ 0 := by intro he; simp [he] at hkj; omega
  have hA : 0 < A := by
    rcases eq_or_lt_of_le ha with he | h
    · rw [← he] at h₁
      norm_num at h₁
    · exact h
  have hb0 : 0 ≤ b := by linarith
  have hbase : 1 + A ≤ b^j * A := h₁.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (Nat.div_le_of_le_mul hkj)) ha)
  have hh : A ≤ (b^2 * u)^j * A := by
    calc
      A ≤ u^j * B := hc
      _ ≤ u^j * (b^j * (1+A)) := mul_le_mul_of_nonneg_left h₂ (pow_nonneg hu _)
      _ ≤ u^j * (b^j * (b^j * A)) := by gcongr
      _ = (b^2 * u)^j * A := by rw [mul_pow, ← pow_mul, Nat.mul_comm 2, pow_mul]; ring
  by_contra! h
  exact hh.not_gt (by simpa only [one_mul] using
    mul_lt_mul_of_pos_right (pow_lt_one₀ (by positivity) h hj) hA)

lemma sampled (h₁ : H1) (h₂ : H2) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ m : ℕ in atTop,
      (m : ℝ)^4 ≤ (1+d)^2 * (sup_primeGap (Real.exp ((m : ℝ)^2)) : ℝ) := by
  obtain ⟨k,hk,hk'⟩ := h₂ d hd
  filter_upwards [h₁ d hd k hk, hk', eventually_ge_atTop 1] with m hA hB hm
  let s := range (Nat.primeCounting' ⌈Real.exp ((m : ℝ)^2)⌉₊)
  let f := fun i => (primeGap i : ℝ) / (m : ℝ)^4
  let G : ℝ := (sup_primeGap (Real.exp ((m : ℝ)^2)) : ℝ)
  obtain ⟨j, hj, hle, hlow⟩ := hB
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  have hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ G / (m : ℝ)^4 := by
    intro i hi
    have hi' : primeGap i ≤ s.sup primeGap := Finset.le_sup hi
    refine ⟨div_nonneg (Nat.cast_nonneg _) (by positivity), ?_⟩
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hi') (by positivity)
  have hnon : 0 ≤ ∑ i ∈ s, f i ^ (m^2 : ℕ) :=
    Finset.sum_nonneg fun i hi => pow_nonneg (hf i hi).1 _
  have hu : 0 ≤ G / (m : ℝ)^4 := div_nonneg (Nat.cast_nonneg _) (by positivity)
  have h := force_max (by positivity) hj hu (show 1 ≤ 1+d by linarith) hnon hA hlow
    (moment_compare s f _ _ j hle hf)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul] at h
  exact h

/-- A deterministic estimate for the loss between samples. -/
lemma slack {ε d : ℝ} (he : 0 < ε) (he' : ε < 1/2) (hd : d = ε/6) :
    (1-ε) * (1+d)^6 ≤ 1 := by
  have hb := one_add_mul_le_pow (show -2 ≤ -d by linarith) 6
  norm_num at hb
  have ha : 1-ε ≤ (1-d)^6 := by rw [sub_eq_add_neg]; linarith
  have ht : 0 ≤ (1-d) * (1+d) :=
    mul_nonneg (by linarith) (by linarith)
  calc
    _ ≤ (1-d)^6 * (1+d)^6 := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = ((1-d)*(1+d))^6 := (mul_pow _ _ _).symm
    _ ≤ 1 := pow_le_one₀ ht (by nlinarith [sq_nonneg d])

lemma interpolate (F : ℝ → ℝ) (hF : Monotone F) {ε d : ℝ} (he : 0 < ε)
    (he' : ε < 1/2) (hd : d = ε/6)
    (hs : ∀ᶠ m : ℕ in atTop, (m : ℝ)^4 ≤ (1+d)^2 * F (Real.exp ((m : ℝ)^2))) :
    ∀ᶠ x : ℝ in atTop, (1-ε) * (Real.log x)^2 ≤ F x := by
  have hd0 : 0 < d := by linarith
  obtain ⟨N,hN⟩ := eventually_atTop.1 hs
  obtain ⟨K,hK⟩ := exists_nat_ge (1/d)
  let R := max N K
  filter_upwards [eventually_ge_atTop (Real.exp ((R : ℝ)^2))] with x hx
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
  have hR := (Real.le_log_iff_exp_le hx0).mpr hx
  have hl : 0 ≤ Real.log x := (sq_nonneg _).trans hR
  let m := ⌊Real.sqrt (Real.log x)⌋₊
  have hm : R ≤ m := Nat.le_floor ((Real.le_sqrt (Nat.cast_nonneg _) hl).mpr hR)
  have hNm := (le_max_left N K).trans hm
  have hKm := (le_max_right N K).trans hm
  have ht : 1 ≤ (m : ℝ) * d := (div_le_iff₀ hd0).mp (hK.trans (Nat.cast_le.mpr hKm))
  have hleft : Real.exp ((m : ℝ)^2) ≤ x :=
    (Real.le_log_iff_exp_le hx0).mp ((Real.le_sqrt (Nat.cast_nonneg m) hl).mp
      (Nat.floor_le (Real.sqrt_nonneg _)))
  have hright : Real.sqrt (Real.log x) ≤ (1+d) * (m : ℝ) := by
    apply (Nat.lt_floor_add_one (Real.sqrt (Real.log x))).le.trans
    change (m : ℝ) + 1 ≤ _
    nlinarith
  have hu : Real.log x ≤ ((1+d) * (m : ℝ))^2 := by
    simpa only [Real.sq_sqrt hl] using
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hright 2
  apply le_of_mul_le_mul_left _ (show 0 < (1+d)^2 by positivity)
  calc
    (1+d)^2 * ((1-ε) * (Real.log x)^2)
        ≤ (1+d)^2 * ((1-ε) * (((1+d)*(m : ℝ))^2)^2) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hu _) (by linarith)) (sq_nonneg _)
    _ = ((1-ε)*(1+d)^6) * (m : ℝ)^4 := by ring
    _ ≤ 1 * (m : ℝ)^4 := mul_le_mul_of_nonneg_right (slack he he' hd) (by positivity)
    _ = (m : ℝ)^4 := one_mul _
    _ ≤ (1+d)^2 * F (Real.exp ((m : ℝ)^2)) := hN m hNm
    _ ≤ (1+d)^2 * F x := mul_le_mul_of_nonneg_left (hF hleft) (sq_nonneg _)

theorem main : H1 → H2 → OMA.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_R1_H2_R1.H2 := by
  intro h₁ h₂ ε he he'
  exact interpolate (fun x => (sup_primeGap x : ℝ))
    (fun _ _ h => Nat.cast_le.mpr (sup_primeGap_mono h)) he he' rfl
    (sampled h₁ h₂ (by positivity))

end OMA.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_R1_H2_R1_H2_R2
