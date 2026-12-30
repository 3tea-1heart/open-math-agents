import OMAStatements.S_oeis_a308707_c2

-- Credit: @pankajarm
-- OEIS A308707, Juri-Stepan Gerasimov, 2019-06-18, first comment (i);
-- Bernard Schott, 2019-06-23, comment (iv). The two conjectures are theirs.
-- @agchua, PRs 21217 and 21256, 2026-11-28, gave the parent and the
-- counterexample m = 14. @adamwoodland-personal shortened that disproof
-- in PR 85199, 2026-11-29, and proposed restoring credit in PR 346208,
-- 2026-12-23. The prime implication was left open in that work.
-- Here an odd divisor sum forces a square or twice a square. The second
-- case is excluded using 3 and the odd exponent of 2. Only this Lean proof
-- is claimed.

namespace OMA.S_oeis_a308707_c2

open ArithmeticFunction

lemma paired_sum (p j : ℕ) : (p + 1) ∣ ∑ k ∈ Finset.range (2*j), p^k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, show 2*j+2 = 2*j+1+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, add_assoc, pow_succ]
    exact dvd_add ih ⟨p^(2*j), by ring⟩

lemma odd_part_square {t : ℕ} (ht : Odd t) (hs : Odd (sigma 1 t)) : ∃ r : ℕ, t = r ^ 2 := by
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  have he (p : ℕ) (hp : p ∈ t.primeFactors) : Even (t.factorization p) := by
    by_contra h
    obtain ⟨j,hj⟩ := Nat.not_even_iff_odd.mp h
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact ht.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    have ho := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2
    have hdiv : p+1 ∣ sigma 1 t := by
      rw [sigma_one_apply, Nat.sum_divisors ht0]
      apply dvd_trans _ (Finset.dvd_prod_of_mem (fun q => ∑ k ∈ Finset.range (t.factorization q+1), q^k) hp)
      rw [hj,show 2*j+1+1 = 2*(j+1) by omega]
      exact paired_sum _ _
    exact hs.not_two_dvd_nat (dvd_trans (ho.add_odd odd_one).two_dvd hdiv)
  refine ⟨∏ p ∈ t.primeFactors, p ^ (t.factorization p / 2), ?_⟩
  rw [← Finset.prod_pow]
  refine (Nat.prod_primeFactors_pow_factorization ht0).trans (Finset.prod_congr rfl ?_)
  intro p hp
  rw [← pow_mul]
  obtain ⟨j,hj⟩ := he p hp
  rw [show t.factorization p / 2 * 2 = t.factorization p by omega]


lemma three_sigma {k : ℕ} (hk : k ≠ 0) : 3 ∣ sigma 1 (2 * k ^ 2) := by
  obtain ⟨j,t,ht,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hk
  have hcop : Nat.Coprime (2 ^ (2*j+1)) (t^2) := (ht.coprime_two_left).pow _ _
  rw [show 2 * (2^j * t)^2 = 2^(2*j+1) * t^2 by rw [mul_pow, ← pow_mul, pow_succ]; ring,
    isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_one_apply_prime_pow Nat.prime_two]
  exact dvd_mul_of_dvd_left (by rw [show 2*j+1+1 = 2*(j+1) by omega]; exact paired_sum 2 _) _

lemma obstruction {m k : ℕ} (hm : m.Prime) (hm3 : 3 < m)
    (he : m - 1 = 2 * k ^ 2) (h : a (m-1) = 1) : False := by
  have hk : k ≠ 0 := by rintro rfl; norm_num at he; omega
  have hk3 : 3 ∣ k := by
    by_contra hn
    have hr : k % 3 = 1 ∨ k % 3 = 2 := by omega
    have hd : 3 ∣ m := by
      have eqn : m = 2 * k^2 + 1 := by omega
      rw [eqn, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
      rcases hr with hr|hr <;> norm_num [hr]
    have hs := (Nat.dvd_prime hm).mp hd
    omega
  have hd : 9 ∣ m-1 := by
    rw [he]
    obtain ⟨k',rfl⟩ := hk3
    exact ⟨2*k'^2,by ring⟩
  have hp : 3 ∣ Nat.totient (m-1) := dvd_trans (by decide : 3 ∣ Nat.totient 9)
    (Nat.totient_dvd_of_dvd hd)
  have hs : 3 ∣ sigma 1 (m-1) := he.symm ▸ three_sigma hk
  have hd' : 3 ∣ a (m-1) := Nat.dvd_gcd (dvd_trans (by decide : 3 ∣ 9) hd) (dvd_add hp hs)
  rw [h] at hd'
  norm_num at hd'


lemma prime_case (m : ℕ) (hm : m.Prime) (h : a (m-1) = 1) :
    ∃ i : ℕ, m = i ^ 2 + 1 := by
  by_cases h2 : m = 2
  · exact ⟨1, by rw [h2]; norm_num⟩
  have hm3 : 3 < m := by
    have hge := hm.two_le
    by_contra! hn
    have he : m = 3 := by omega
    rw [he] at h
    exact (by decide +kernel : a (3-1) ≠ 1) h
  have hn : 2 < m-1 := by omega
  have he : Even (m-1) := by
    obtain ⟨k,hk⟩ := hm.odd_of_ne_two h2
    exact ⟨k,by omega⟩
  have hs : Odd (sigma 1 (m-1)) := by
    apply Nat.not_even_iff_odd.mp
    intro hs
    have hd : 2 ∣ a (m-1) := Nat.dvd_gcd he.two_dvd ((Nat.totient_even hn).add hs).two_dvd
    rw [h] at hd
    norm_num at hd
  obtain ⟨e,t,ht,hprod⟩ := Nat.exists_eq_two_pow_mul_odd (show m-1 ≠ 0 by omega)
  have hco : Nat.Coprime (2^e) t := ht.coprime_two_left.pow_left _
  rw [hprod, isMultiplicative_sigma.map_mul_of_coprime hco] at hs
  have hst : Odd (sigma 1 t) := by
    apply Nat.not_even_iff_odd.mp
    intro ht'
    exact hs.not_two_dvd_nat (dvd_mul_of_dvd_right ht'.two_dvd _)
  obtain ⟨r,hr⟩ := odd_part_square ht hst
  rw [hr] at hprod
  rcases Nat.even_or_odd e with hv|hv
  · obtain ⟨j,hj⟩ := hv
    refine ⟨2^j*r,?_⟩
    rw [mul_pow, ← pow_mul, show j*2 = e by omega]
    omega
  · obtain ⟨j,hj⟩ := hv
    exfalso
    apply obstruction (k := 2^j*r) hm hm3 _ h
    rw [hprod, hj, mul_pow, ← pow_mul, pow_succ]
    ring

lemma square_value : a (14 ^ 2) = 7 := by decide +kernel

lemma result : (∀ m : ℕ, m.Prime → a (m - 1) = 1 → ∃ i : ℕ, m = i ^ 2 + 1) ∧
    a (14 ^ 2) = 7 ∧ ¬ (∀ m : ℕ, 1 ≤ m → a (m ^ 2) = 1) :=
  ⟨prime_case, square_value, fun h => (by decide : (7:ℕ) ≠ 1) (square_value.symm.trans (h 14 (by decide)))⟩

end OMA.S_oeis_a308707_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a308707_c2.main := by
  exact OMA.S_oeis_a308707_c2.result
