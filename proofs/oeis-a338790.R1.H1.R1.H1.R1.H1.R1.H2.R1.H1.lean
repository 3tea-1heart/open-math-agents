import OMAReductions.R_oeis_a338790_R1_H1_R1_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a338790 ArithmeticFunction

private def isPrimeB (n : ℕ) : Bool :=
  2 ≤ n && (List.range n).all (fun d => d < 2 || n % d != 0)

private lemma isPrimeB_iff {n : ℕ} : isPrimeB n = true ↔ n.Prime := by
  unfold isPrimeB
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨h2, hall⟩
    rw [Nat.prime_def_lt]
    refine ⟨h2, fun d hd hdvd => ?_⟩
    have h := hall d (List.mem_range.mpr hd)
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at h
    rcases h with hlt | hne
    · have hd0 : d ≠ 0 := by rintro rfl; simp at hdvd; omega
      omega
    · exact absurd (Nat.mod_eq_zero_of_dvd hdvd) hne
  · intro hp
    refine ⟨hp.two_le, fun d hd => ?_⟩
    have hdn : d < n := List.mem_range.mp hd
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
    by_cases hd2 : d < 2
    · left; exact hd2
    · right
      intro hmod
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2 <;> omega

private def radB (n : ℕ) : ℕ :=
  ((List.range (n + 1)).filter (fun p => isPrimeB p && n % p == 0)).prod

private def sigmaB (n : ℕ) : ℕ :=
  ((List.range (n + 1)).filter (fun d => d != 0 && n % d == 0)).sum

private lemma rad_eq_radB {n : ℕ} (hn : n ≠ 0) : rad n = radB n := by
  unfold rad radB
  have hnodup : ((List.range (n + 1)).filter (fun p => isPrimeB p && n % p == 0)).Nodup :=
    List.Nodup.filter _ List.nodup_range
  have heq : n.primeFactors = ((List.range (n + 1)).filter (fun p => isPrimeB p && n % p == 0)).toFinset := by
    ext p
    simp only [Nat.mem_primeFactors, List.mem_toFinset, List.mem_filter, List.mem_range,
      Bool.and_eq_true, beq_iff_eq, isPrimeB_iff]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd), hp, Nat.mod_eq_zero_of_dvd hdvd⟩
    · rintro ⟨_, hp, hmod⟩
      exact ⟨hp, Nat.dvd_of_mod_eq_zero hmod, hn⟩
  rw [heq, List.prod_toFinset _ hnodup]; simp

private lemma sigma_eq_sigmaB {n : ℕ} (hn : n ≠ 0) : ArithmeticFunction.sigma 1 n = sigmaB n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  unfold sigmaB
  have hnodup : ((List.range (n + 1)).filter (fun d => d != 0 && n % d == 0)).Nodup :=
    List.Nodup.filter _ List.nodup_range
  have heq : n.divisors = ((List.range (n + 1)).filter (fun d => d != 0 && n % d == 0)).toFinset := by
    ext d
    simp only [Nat.mem_divisors, List.mem_toFinset, List.mem_filter, List.mem_range,
      Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    constructor
    · rintro ⟨hdvd, _⟩
      have hd0 : d ≠ 0 := fun h => by subst h; simp at hdvd; exact hn hdvd
      exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd), hd0, Nat.mod_eq_zero_of_dvd hdvd⟩
    · rintro ⟨_, _, hmod⟩
      exact ⟨Nat.dvd_of_mod_eq_zero hmod, hn⟩
  rw [heq, List.sum_toFinset _ hnodup]; simp

private lemma check_14 :
    ([306, 338, 342, 350, 378, 414, 450, 486, 490, 522, 550, 558, 578, 594] : List ℕ).all
      (fun n => radB n * radB n != sigmaB n) = true := by
  decide +kernel

theorem OMA.solution :
    OMA.R_oeis_a338790_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi h4 ⟨q, hqp, hqdvd⟩ hrad _ _
  exfalso
  have hq2 : 2 ≤ q := hqp.two_le
  have hqne2 : q ≠ 2 := by intro heq; subst heq; omega
  have hqle : q ^ 2 ≤ 600 := le_trans (Nat.le_of_dvd (by omega) hqdvd) hhi
  have hq17 : q ≤ 17 := by
    by_contra hc
    have h18 : 18 ≤ q := by omega
    have h19 : 19 ≤ q := by
      by_contra h19c
      have : q = 18 := by omega
      subst this; exact absurd hqp (by decide)
    have h361 : 19 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left h19 2
    have hmul : 2 * q ^ 2 ≤ n := by
      obtain ⟨k, hk⟩ := hqdvd
      have hk2 : 2 ≤ k := by
        by_contra hklt
        have : k = 0 ∨ k = 1 := by omega
        rcases this with rfl | rfl
        · omega
        · have : n = q ^ 2 := by omega
          have hqodd : q % 2 = 1 := by rcases hqp.eq_two_or_odd with rfl | h <;> omega
          have : q ^ 2 % 4 = 1 := by
            have : q = 2 * (q / 2) + 1 := by omega
            rw [this]; ring_nf; omega
          omega
      nlinarith
    omega
  have hqcases : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 := by
    have hlt : q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 10 ∨
        q = 11 ∨ q = 12 ∨ q = 13 ∨ q = 14 ∨ q = 15 ∨ q = 16 ∨ q = 17 := by omega
    rcases hlt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hqp (by decide)
    · exact Or.inr (Or.inl rfl)
    · exact absurd hqp (by decide)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact absurd hqp (by decide)
    · exact absurd hqp (by decide)
    · exact absurd hqp (by decide)
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact absurd hqp (by decide)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact absurd hqp (by decide)
    · exact absurd hqp (by decide)
    · exact absurd hqp (by decide)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hmem : n ∈ ([306, 338, 342, 350, 378, 414, 450, 486, 490, 522, 550, 558, 578, 594] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hqcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (obtain ⟨k, hk⟩ := hqdvd; norm_num at hk; omega)
  have hchk := List.all_eq_true.mp check_14 n hmem
  simp only [bne_iff_ne] at hchk
  rw [rad_eq_radB (by omega), sigma_eq_sigmaB (by omega), sq] at hrad
  exact hchk hrad
