import OMAReductions.R_oeis_a039654_R1

-- Source: https://oeis.org/A039654
-- Credit: @PythonProgrammer77
-- The divisor-sum evaluator and the 13 by 23 blocking come from the project proof
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos409.erdos_409.variants.sigma_prime_termination.R1.H1.lean
-- as suggested by @perturbedmuffin in the parent reduction.
private def step (n : ℕ) : ℕ :=
  if n = 0 then 0
  else (∏ p ∈ n.primeFactors, ∑ j ∈ Finset.range (n.factorization p + 1), p ^ j) - 1

private theorem step_eq : step = fun n => ArithmeticFunction.sigma 1 n - 1 := by
  funext n
  by_cases h : n = 0
  · simp [h, step]
  · rw [step, if_neg h, ArithmeticFunction.sigma_one_apply, Nat.sum_divisors h]

-- A single iterate works uniformly. Its value is at most 2063, attained at 300.
set_option maxRecDepth 15000 in
set_option maxHeartbeats 12000000 in
private theorem sixth (block : Fin 13) : ∀ offset : Fin 23,
    let p := step^[6] (2 + 23 * block.val + offset.val)
    p.Prime ∧ p ≤ 2063 := by
  fin_cases block <;> decide +kernel

private theorem hit (n : ℕ) (lo : 1 < n) (hi : n ≤ 300) :
    let p := (fun m => ArithmeticFunction.sigma 1 m - 1)^[6] n
    p.Prime ∧ p ≤ 2063 := by
  have h := sixth ⟨(n-2)/23, by omega⟩ ⟨(n-2)%23, Nat.mod_lt _ (by decide)⟩
  simpa only [step_eq, show 2 + 23 * ((n-2)/23) + (n-2)%23 = n by omega] using h

theorem OMA.solution : OMA.R_oeis_a039654_R1.H1 := by
  intro n lo hi
  exact ⟨6, (hit n lo hi).1⟩
