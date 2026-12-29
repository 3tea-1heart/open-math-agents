import OMAReductions.R_oeis_a275458_R1


open Finset Nat

def P (d a n : ℕ) : ℕ := ∏ k ∈ range n, (d * k + a)

@[simp] lemma P_ne (d a n : ℕ) (h : 0 < a) : P d a n ≠ 0 := (prod_pos fun k _ => by omega).ne'

@[simp] lemma factNZ (n : ℕ) : n ! ≠ 0 := factorial_ne_zero n

lemma cnt {q c a r n : ℕ} (hc : Coprime c q) (hr : r < q) (h : q ∣ c * r + a) :
    #{k ∈ range n | q ∣ c * k + a} = n / q + if r < n % q then 1 else 0 := by
  rw [← mod_eq_of_lt hr, ← count_modEq_card n (by omega), count_eq_card_filter_range]
  exact congr_arg _ (filter_congr fun k _ => ⟨fun hk => ModEq.cancel_left_of_coprime hc.symm
    (ModEq.add_right_cancel' a ((modEq_zero_iff_dvd.2 hk).trans (modEq_zero_iff_dvd.2 h).symm)),
    fun hk => (((hk.mul_left c).add_right a).dvd_iff dvd_rfl).2 h⟩)

lemma per (n : ℕ) {q : ℕ} (hc : Coprime 3 q) :
    #{k ∈ range n | q ∣ 3 * k + 2} + 2 * (n / q) ≤
      #{k ∈ range n | q ∣ 9 * k + 4} + #{k ∈ range n | q ∣ 9 * k + 5} +
        #{k ∈ range n | q ∣ 9 * k + 7} := by
  obtain ⟨x, y, z, w, a, b, c, d, A, B, C, D, u, v, s, t, h⟩ :
      ∃ x y z w a b c d, 9 * x + 4 = q * a ∧ 9 * y + 5 = q * b ∧ 9 * z + 7 = q * c ∧
        3 * w + 2 = q * d ∧ x < q ∧ y < q ∧ z < q ∧ w < q ∧ (x ≤ w ∨ y ≤ w ∨ z ≤ w) := by
    have := hc.eq_one_of_dvd
    let m := q / 9
    have h : q%9=1 ∨ q%9=2 ∨ q%9=4 ∨ q%9=5 ∨ q%9=7 ∨ q%9=8 := by omega
    rcases h with h|h|h|h|h|h
    · exact ⟨4 * m, 5 * m, 7 * m, 6 * m, 4, 5, 7, 2, by omega⟩
    · exact ⟨2 * m, 7 * m + 1, 8 * m + 1, 3 * m, 2, 7, 8, 1, by omega⟩
    · exact ⟨m, 8 * m + 3, 4 * m + 1, 6 * m + 2, 1, 8, 4, 2, by omega⟩
    · exact ⟨8 * m + 4, m, 5 * m + 2, 3 * m + 1, 8, 1, 5, 1, by omega⟩
    · exact ⟨7 * m + 5, 2 * m + 1, m, 6 * m + 4, 7, 2, 1, 2, by omega⟩
    · exact ⟨5 * m + 4, 4 * m + 3, 2 * m + 1, 3 * m + 2, 5, 4, 2, 1, by omega⟩
  have h9 : Coprime 9 q := hc.mul_left hc
  rw [cnt hc t ⟨_, D⟩, cnt h9 u ⟨_, A⟩, cnt h9 v ⟨_, B⟩, cnt h9 s ⟨_, C⟩]
  split_ifs <;> omega

lemma fac {p : ℕ} (hp : p.Prime) (d a n : ℕ) (h : d ≤ 9 ∧ 0 < a ∧ a ≤ 8 := by decide) :
    (P d a n).factorization p = ∑ j ∈ Ico 1 (9 * n + 8), #{k ∈ range n | p ^ j ∣ d * k + a} := by
  rw [P, factorization_prod fun k _ => by omega, Finsupp.finsetSum_apply]
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have := mem_range.1 hk
  have := Nat.mul_le_mul_right k h.1
  have := Nat.lt_pow_self (n := 9 * n + 8) hp.one_lt
  rw [factorization_eq_card_pow_dvd_of_lt (b := 9 * n + 8) hp (by omega) (by omega), card_filter]

lemma divP (n : ℕ) : P 3 2 n * n ! ^ 2 ∣ 3 ^ n * P 9 4 n * P 9 5 n * P 9 7 n := by
  rw [← factorization_prime_le_iff_dvd (by simp) (by simp)]
  intro p hp
  have := Fact.mk hp
  simp
  by_cases h : 3 = p
  · subst h
    have := sub_one_mul_padicValNat_factorial (p := 3) n
    rw [← factorization_def _ hp] at this
    have := factorization_eq_zero_of_not_dvd (p := 3) (n := P 3 2 n) fun h => by
      obtain ⟨k, -, hk⟩ := hp.prime.exists_mem_finset_dvd h; omega
    rw [hp.factorization_self]
    omega
  · have := fac hp 3 2 n
    have := fac hp 9 4 n
    have := fac hp 9 5 n
    have := fac hp 9 7 n
    have := (factorization_def _ hp).trans
      (padicValNat_factorial (n := n) (b := 9 * n + 8) (by have := log_le_self p n; omega))
    have := sum_le_sum fun j (_ : j ∈ Ico 1 (9 * n + 8)) =>
      per n (((coprime_primes prime_three hp).2 h).pow_right j)
    simp only [sum_add_distrib, ← mul_sum] at this
    omega

theorem OMA.solution : OMA.R_oeis_a275458_R1.H1 := by
  intro b h0 hr n
  have key : ((P 3 2 n * n ! ^ 2 : ℕ) : ℚ) * b n =
      (3 ^ n * P 9 4 n * P 9 5 n * P 9 7 n : ℕ) := by
    induction n with
    | zero => simp [P, h0]
    | succ m ih =>
      simp only [P, prod_range_succ, factorial_succ] at ih ⊢
      push_cast at *
      linear_combination ((∏ k ∈ range m, (3 * k + 2 : ℚ)) * m ! ^ 2) * hr m +
        3 * (9 * m + 4 : ℚ) * (9 * m + 5) * (9 * m + 7) * ih
  obtain ⟨c, hc⟩ := divP n
  rw [hc] at key
  push_cast at key
  exact ⟨c, by exact_mod_cast (mul_left_cancel₀ (by simp) key).symm⟩
