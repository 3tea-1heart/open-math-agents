import OMAReductions.R_wp_existence_of_perfect_cuboids_and_associated_cuboid_conjectures_R1_H2_R1

-- Step wp-existence-of-perfect-cuboids-and-associated-cuboid-conjectures.R1.H2.R1.H1
-- Credit: @qwe75983 with OpenAI Codex

/-! The product gives the sum of two exponents and the gcd gives their minimum. -/

theorem OMA.solution :
    OMA.R_wp_existence_of_perfect_cuboids_and_associated_cuboid_conjectures_R1_H2_R1.H1 := by
  intro m n hm hn hprod hgcd
  obtain ⟨a, ha⟩ := (isSquare_iff_exists_sq _).mp hprod
  obtain ⟨b, hb⟩ := (isSquare_iff_exists_sq _).mp hgcd
  have parity (p : ℕ) : m.factorization p % 2 = 0 ∧ n.factorization p % 2 = 0 := by
    have s := congrArg (fun t : ℕ => t.factorization p) ha
    have g := congrArg (fun t : ℕ => t.factorization p) hb
    simp only [Nat.factorization_mul hm.ne' hn.ne', Nat.factorization_gcd hm.ne' hn.ne',
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.inf_apply] at s g
    change min (m.factorization p) (n.factorization p) = 2 * b.factorization p at g
    omega
  have rebuild (r : ℕ) (hr : 0 < r) (even : ∀ p, r.factorization p % 2 = 0) : IsSquare r := by
    refine (isSquare_iff_exists_sq _).mpr ⟨∏ p ∈ r.primeFactors, p ^ (r.factorization p / 2), ?_⟩
    rw [← Finset.prod_pow]
    refine (Nat.prod_primeFactors_pow_factorization hr.ne').trans (Finset.prod_congr rfl ?_)
    intro p _
    rw [← pow_mul, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (even p))]
  exact ⟨rebuild m hm fun p => (parity p).1, rebuild n hn fun p => (parity p).2⟩
