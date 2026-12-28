import OMAReductions.R_mse_1088563_R2
import Mathlib

/-!
# Direct Bridge Proof `mse-1088563.R2.H2`

-/

open MvPolynomial in
theorem OMA.solution : OMA.R_mse_1088563_R2.H2 :=
  fun h p q n hp hq hpq _ hirr ⟨m, hm⟩ => by
  let v (r : {r : ℕ // r.Prime}) := Real.log r.1
  have lq := (Real.log_pos (mod_cast hq.one_lt : (1 : ℝ) < q)).ne'
  have e (r) : Complex.exp (v r) = (r.1 : ℂ) :=
    mod_cast Real.exp_log (mod_cast r.2.pos)
  have li : LinearIndependent ℚ fun r => (v r : ℂ) := by
    rw [← LinearIndependent.iff_fractionRing ℤ, linearIndependent_iff']
    intro s g hg i hi
    have : Fact i.1.Prime := ⟨i.2⟩
    have h1 : ∏ r ∈ s, (r.1 : ℚ) ^ g r = 1 := by
      apply Rat.cast_injective (α := ℂ)
      simpa [Complex.exp_sum, Complex.exp_int_mul, e] using congrArg Complex.exp hg
    replace h1 := congrArg (Rat.AbsoluteValue.padic i.1) h1
    rw [map_prod, map_one, Finset.prod_eq_single_of_mem i hi fun r _ hr =>
      have : Fact r.1.Prime := ⟨r.2⟩
      by simp [padicNorm.padicNorm_of_prime_of_ne (Subtype.coe_injective.ne hr.symm)]] at h1
    simpa [zpow_eq_one_iff_right₀, i.2.ne_one] using h1
  have ai : AlgebraicIndependent ℚ v :=
    .of_comp (IsScalarTower.toAlgHom ℚ ℝ ℂ) <|
      (h _ _ (fun r => by simp [e]) li).restrictScalars (algebraMap ℚ _).injective
  let f (a : ℕ) := a.factorization.subtypeDomain Nat.Prime
  have hf (a : ℕ) : (f a).sum (fun r t => t * v r) = Real.log a := by
    rw [Real.log_nat_eq_sum_factorization a]
    exact Finsupp.sum_subtypeDomain_index (v := a.factorization) (h := fun r t => (t : ℝ) * Real.log r) fun _ => Nat.prime_of_mem_primeFactors
  let L (a : ℕ) := (f a).sum fun r t => t • (X r : MvPolynomial _ ℚ)
  have hP : L n * X ⟨p, hp⟩ = L m.natAbs * X ⟨q, hq⟩ := ai (by
    have := congrArg Real.log hm
    rw [Real.log_rpow (mod_cast hp.pos), Real.logb, div_mul_eq_mul_div,
      div_eq_iff lq] at this
    simpa [L, map_finsuppSum, hf] using this)
  have h0 (r) (hr : f n r ≠ 0) : r.1 = q := by
    apply_fun aeval fun r => if r.1 = q then (0 : ℚ) else 1 at hP
    simp [L, map_finsuppSum, hpq] at hP
    simpa [hr] using (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 hP r (by simpa)
  refine hirr ⟨n.factorization q, ?_⟩
  rw [Real.logb, ← hf n, Finsupp.sum_eq_single ⟨q, hq⟩ (fun r hr hrq => absurd (Subtype.ext (h0 r hr)) hrq) (by simp),
    mul_div_cancel_right₀ _ lq]
  exact Rat.cast_natCast _
