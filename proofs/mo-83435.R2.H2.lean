import OMAReductions.R_mo_83435_R2

/-!
The conditional step only. Exponentiate a linear relation to separate primes,
then use the given independence hypothesis and specialize a polynomial.
-/

-- Credit: @qwe75983 with OpenAI Codex
-- Credit: @Stewasev, proofs/mo-83435.R1.H1.lean, for the valuation argument
-- adapted below to arbitrary injective prime families.

open Finset MvPolynomial

private lemma valuation_product {ι : Type} (r : ℕ) [Fact r.Prime] (p : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (c : ι → ℤ) (s : Finset ι) :
    padicValRat r (∏ i ∈ s, (p i : ℚ) ^ c i) =
      ∑ i ∈ s, c i * padicValRat r (p i : ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hn : ∀ i, (p i : ℚ) ≠ 0 := fun i => by exact_mod_cast (hp i).ne_zero
    rw [prod_insert ha, sum_insert ha,
      padicValRat.mul (zpow_ne_zero _ (hn a)) (prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hn i)),
      padicValRat.zpow, ih]

private lemma prime_logs {ι : Type} (p : ι → ℕ) (inj : Function.Injective p)
    (hp : ∀ i, (p i).Prime) :
    LinearIndependent ℚ (fun i => (Real.log (p i : ℝ) : ℂ)) := by
  classical
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, linearIndependent_iff']
  intro s c h j hj
  have hr : ∑ i ∈ s, (c i : ℝ) * Real.log (p i : ℝ) = 0 := by
    apply Complex.ofReal_injective
    simpa [zsmul_eq_mul] using h
  have hpos : ∀ i, (0 : ℝ) < p i := fun i => by exact_mod_cast (hp i).pos
  have hprod : ∏ i ∈ s, (p i : ℚ) ^ c i = 1 := by
    have hl : Real.log (∏ i ∈ s, (p i : ℝ) ^ c i) = 0 := by
      rw [Real.log_prod]
      · simpa [Real.log_zpow] using hr
      · exact fun i _ => (zpow_pos (hpos i) _).ne'
    have hh := Real.eq_one_of_pos_of_log_eq_zero
      (prod_pos (s := s) fun i _ => zpow_pos (hpos i) (c i)) hl
    apply Rat.cast_injective (α := ℝ)
    push_cast
    exact hh
  let _ : Fact (p j).Prime := ⟨hp j⟩
  have hv := congrArg (padicValRat (p j)) hprod
  rw [valuation_product _ p hp, padicValRat.one, sum_eq_single j] at hv
  · rw [padicValRat.self (hp j).one_lt] at hv
    simpa using hv
  · intro i _ hi
    have hn : ¬ p j ∣ p i := fun hd =>
      hi (inj ((Nat.prime_dvd_prime_iff_eq (hp j) (hp i)).mp hd).symm)
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hn]
    simp
  · exact fun h => (h hj).elim

private lemma log_exp_alg (p : ℕ) (hp : p.Prime) :
    Complex.exp (Real.log (p : ℝ) : ℂ) ∈ algebraicClosure ℚ ℂ := by
  rw [← Complex.ofReal_exp, Real.exp_log (by exact_mod_cast hp.pos), Complex.ofReal_natCast]
  exact natCast_mem _ _

theorem OMA.solution : OMA.R_mo_83435_R2.H2 := by
  intro h q hq
  let p := Nat.nth Nat.Prime
  let x : ℕ → ℂ := fun i => (Real.log (p i : ℝ) : ℂ)
  have ha : AlgebraicIndependent ℚ x :=
    (h ℕ x (fun i => log_exp_alg _ (Nat.prime_nth_prime i))
      (prime_logs p (Nat.nth_injective Nat.infinite_setOfPred_prime) Nat.prime_nth_prime)).restrictScalars
        (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective
  rw [linearIndependent_iff']
  intro s c hc j hj
  let P : MvPolynomial ℕ ℚ := ∑ i ∈ s, C (c i) * X i ^ q
  have he : aeval x P = 0 := by
    simpa [P, x, p, Rat.smul_def] using congrArg Complex.ofReal hc
  have hz := ha.eq_zero_of_aeval_eq_zero P he
  let unit : ℕ → ℚ := fun i => if i = j then 1 else 0
  have hu := congrArg (aeval unit) hz
  simpa [P, unit, zero_pow (show q ≠ 0 by omega), hj, apply_ite] using hu
