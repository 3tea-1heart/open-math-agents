import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R3

-- Credit: @bigdegenenergy
-- The smooth-number argument and clique bound adapt the root reduction by @perturbedmuffin.

namespace OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R3_H2_R1

open Filter OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees

private theorem small_prime_block (B : ℕ) (m : ℕ → ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, (∀ p : ℕ, p.Prime → p ∣ n → p ≤ B) →
      ∃ p : ℕ, p.Prime ∧ p ≤ B ∧ p ^ m p ∣ n ∧ B + 3 ≤ n / p ^ m p := by
  classical
  let U := ∏ p ∈ B.primesLE, p ^ m p
  refine ⟨(B + 3) * (U + 1), ?_⟩
  intro n hn hsmooth
  have hUpos : 0 < (B + 3) * (U + 1) := by positivity
  have hn0 : n ≠ 0 := Nat.ne_of_gt (hUpos.trans_le hn)
  have hsub : n.primeFactors ⊆ B.primesLE := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨hsmooth p (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp), Nat.prime_of_mem_primeFactors hp⟩
  have hpos : ∀ p ∈ B.primesLE, 1 ≤ p ^ m p :=
    fun p hp => Nat.one_le_pow _ _ (Nat.prime_of_mem_primesLE hp).pos
  have hex : ∃ p ∈ n.primeFactors, m p ≤ n.factorization p := by
    by_contra! h
    have hle : n ≤ U := calc
      n = _ := Nat.prod_primeFactors_pow_factorization hn0
      _ ≤ ∏ p ∈ n.primeFactors, p ^ m p := Finset.prod_le_prod' fun p hp =>
        Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (h p hp).le
      _ ≤ U := Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hp _ => hpos p hp
    have hbound : U + 1 ≤ (B + 3) * (U + 1) := by
      simpa using Nat.mul_le_mul_right (U + 1) (show 1 ≤ B + 3 by omega)
    omega
  obtain ⟨p, hp, hpow⟩ := hex
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hUB : p ^ m p ≤ U := Finset.single_le_prod' hpos (hsub hp)
  refine ⟨p, hprime, (Nat.mem_primesLE.mp (hsub hp)).1,
    (hprime.pow_dvd_iff_le_factorization hn0).mpr hpow, ?_⟩
  apply (Nat.le_div_iff_mul_le (pow_pos hprime.pos _)).mpr
  exact (Nat.mul_le_mul_left (B + 3) (hUB.trans (Nat.le_succ U))).trans hn

private theorem cheap_prime_power_of_clique (a : ℕ → ℕ)
    (hcayley : ∀ k : ℕ, 3 ≤ k → a (k ^ (k - 2)) ≤ k)
    (ε : ℝ) (hε : 0 < ε) (p : ℕ) (hp : p.Prime) :
    ∃ m : ℕ, 3 ≤ p ^ m ∧ (a (p ^ m) : ℝ) ≤ ε * Real.log (p ^ m : ℕ) := by
  have hlog : 0 < Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  obtain ⟨u, hu⟩ := exists_nat_gt (3 / (ε * Real.log p))
  let j := u+2
  let k := p^j
  have hj : 2 ≤ j := by dsimp [j]; omega
  have hk4 : 4 ≤ k := by
    calc
      4 = 2 ^ 2 := by decide
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp.two_le 2
      _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj
  have h3 : 3 ≤ ε*(j:ℝ)*Real.log p := by
    have h : 3 < (u:ℝ) * (ε * Real.log p) := (div_lt_iff₀ (mul_pos hε hlog)).mp hu
    have hle : (u:ℝ) ≤ j := by exact_mod_cast (show u ≤ j by dsimp [j]; omega)
    have hmul := mul_le_mul_of_nonneg_right hle (mul_pos hε hlog).le
    linarith only [h, hmul]
  let m := j*(k-2)
  have hpow : p^m = k^(k-2) := by dsimp [m,k]; rw [pow_mul]
  refine ⟨m, ?_, ?_⟩
  · rw [hpow]
    calc
      3 ≤ k := by omega
      _ = k^1 := by simp
      _ ≤ k^(k-2) := Nat.pow_le_pow_right (by omega) (by omega)
  · have hab : (a (p^m):ℝ) ≤ k := by exact_mod_cast (hpow ▸ hcayley k (by omega) : a (p^m) ≤ k)
    have hk : (k:ℝ) ≤ 3*((k-2:ℕ):ℝ) := by exact_mod_cast (show k ≤ 3*(k-2) by omega)
    have hprod := mul_le_mul_of_nonneg_right h3 (show 0 ≤ ((k-2:ℕ):ℝ) by positivity)
    push_cast [Real.log_pow]
    dsimp only [m]
    push_cast only [Nat.cast_mul]
    linarith only [hab, hk, hprod]

private theorem splitComposite (ε : ℝ) (hε : 0 < ε)
    (hclique : ∀ k : ℕ, 3 ≤ k →
      numSpanningTrees (⊤ : SimpleGraph (Fin k)) = k ^ (k - 2))
    (hshort : ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop,
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧
        (n = p * q ∨ ∃ r : ℕ, r.Prime ∧ n = p * q * r)) →
      (α n : ℝ) ≤ c * Real.log (n : ℝ)) :
    ∃ N : ℕ, ∀ n ≥ N, ¬ n.Prime →
      (α n : ℝ) ≤ ε * Real.log (n : ℝ) ∨
      ∃ d q : ℕ, 3 ≤ d ∧ 3 ≤ q ∧ ¬q.Prime ∧
        n = d * q ∧ (α d : ℝ) ≤ ε * Real.log (d : ℝ) := by
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp (hshort ε hε)
  have hcayley (k : ℕ) (hk : 3 ≤ k) : α (k ^ (k - 2)) ≤ k :=
    Nat.sInf_le ⟨⊤, hclique k hk⟩
  have hex (p : ℕ) : ∃ m : ℕ, p.Prime →
      3 ≤ p ^ m ∧ (α (p ^ m) : ℝ) ≤ ε * Real.log (p ^ m : ℕ) := by
    by_cases hp : p.Prime
    · obtain ⟨m, hm⟩ := cheap_prime_power_of_clique α hcayley ε hε p hp
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun hp' => (hp hp').elim⟩
  choose m hm using hex
  obtain ⟨N, hN⟩ := small_prime_block B m
  refine ⟨max 4 (max B N), fun n hn hnp => ?_⟩
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
  have hnB : B ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  by_cases hs : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ B
  · obtain ⟨p, hp, _, hd, hq⟩ := hN n
      ((le_max_right _ _).trans ((le_max_right _ _).trans hn)) hs
    have hqp : ¬ (n / p ^ m p).Prime := by
      intro hprime
      have hqle := hs _ hprime ⟨p ^ m p, by
        rw [Nat.mul_comm, Nat.mul_div_cancel' hd]⟩
      omega
    exact Or.inr ⟨p ^ m p, n / p ^ m p, (hm p hp).1, by omega, hqp,
      (Nat.mul_div_cancel' hd).symm, (hm p hp).2⟩
  · push Not at hs
    obtain ⟨p, hp, ⟨u, rfl⟩, hpB⟩ := hs
    have hu0 : u ≠ 0 := by
      intro hu
      simp [hu] at hn4
    have hu1 : u ≠ 1 := by
      intro hu
      exact hnp (by simpa [hu] using hp)
    obtain ⟨q, hq, ⟨v, rfl⟩⟩ := Nat.exists_prime_and_dvd hu1
    by_cases hv1 : v = 1
    · left
      exact hB _ hnB ⟨p, q, hp, hq, Or.inl (by simp [hv1])⟩
    by_cases hvp : v.Prime
    · left
      exact hB _ hnB ⟨p, q, hp, hq, Or.inr ⟨v, hvp, (Nat.mul_assoc p q v).symm⟩⟩
    right
    have hd : p ≤ p * q := by
      simpa using Nat.mul_le_mul_left p hq.one_lt.le
    have hv0 : v ≠ 0 := by
      intro hv
      exact hu0 (by simp [hv])
    have hv2 : v ≠ 2 := fun hv => hvp (hv ▸ Nat.prime_two)
    have hd3 : 3 ≤ p * q := by
      have hh := Nat.mul_le_mul hp.two_le hq.two_le
      omega
    exact ⟨p * q, v, hd3, by omega, hvp, (Nat.mul_assoc p q v).symm,
      hB _ (hpB.le.trans hd) ⟨p, q, hp, hq, Or.inl rfl⟩⟩

-- A bridge joins two realizations and multiplies their spanning-tree counts.
def H1 : Prop := ∀ d q : ℕ, 3 ≤ d → 3 ≤ q → α (d*q) ≤ α d + α q

-- Complete graphs realize arbitrarily cheap fixed-prime blocks.
def H2 : Prop := ∀ k : ℕ, 3 ≤ k →
  numSpanningTrees (⊤ : SimpleGraph (Fin k)) = k ^ (k - 2)

-- Only products of two or three primes remain. Composites with four or more
-- prime factors are handled by removing a cheap divisor with a composite quotient.
def H3 : Prop := ∀ c : ℝ, 0 < c →
  ∀ᶠ n : ℕ in atTop, (∃ p q : ℕ, p.Prime ∧ q.Prime ∧
    (n = p * q ∨ ∃ r : ℕ, r.Prime ∧ n = p * q * r)) → (α n : ℝ) ≤ c * Real.log (n : ℝ)

theorem main : H1 → H2 → H3 → OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R3.H2 := by
  intro hmul hclique hshort c hc
  let ε := c / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨N, hN⟩ := splitComposite ε hε hclique hshort
  let C : ℕ := ∑ i ∈ Finset.range N, α i
  have hbound : ∀ n : ℕ, 3 ≤ n → ¬n.Prime →
      (α n : ℝ) ≤ ε * Real.log (n : ℝ) + C := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn hp
      by_cases hnN : n < N
      · have hcap : α n ≤ C := Finset.single_le_sum (fun i _ => Nat.zero_le (α i))
          (Finset.mem_range.mpr hnN)
        have hlog := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega) : (1 : ℝ) ≤ n)
        exact (show (α n : ℝ) ≤ C by exact_mod_cast hcap).trans
          (le_add_of_nonneg_left (mul_nonneg hε.le hlog))
      · rcases hN n (by omega) hp with hgood | ⟨d, q, hd, hq, hqp, rfl, hgood⟩
        · exact hgood.trans (le_add_of_nonneg_right (by positivity))
        · have hlt : q < d * q := by nlinarith [Nat.mul_le_mul_right q hd]
          have hind := ih q hlt hq hqp
          have hprod : (α (d * q) : ℝ) ≤ (α d : ℝ) + α q := by
            exact_mod_cast hmul d q hd hq
          rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (by omega : d ≠ 0))
            (by exact_mod_cast (by omega : q ≠ 0))]
          linarith only [hgood, hind, hprod]
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 3, hlog.eventually_ge_atTop ((C : ℝ) / ε)] with n hn hL hnprime
  have hC := (div_le_iff₀ hε).mp hL
  have h := hbound n hn hnprime
  dsimp [ε] at hC h
  linarith only [hC, h]

end OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R3_H2_R1
