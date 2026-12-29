import FormalConjectures.Wikipedia.ErdosMoser
import Mathlib

/-
# Erdős–Moser equation: Moser's 1953 odd-exponent, mod-8, and squarefree congruence obstructions

The Erdős–Moser conjecture asserts that the only positive integer solution to
$$S_k(m) = \sum_{i=1}^{m-1} i^k = m^k$$
is $(k, m) = (1, 3)$.

Unlike `R1` (which left the odd-exponent case unproved as `H1`), in the glue of `R2` we prove
four classical theorems of Leo Moser (1953, *Scripta Math.* 19, 84–88) completely:
1. **Odd-exponent theorem** (`odd_exponent_sol`): for every odd $k > 0$, $S_k(m) = m^k$ forces
   $k = 1$ and $m = 3$ (by pairing $i$ with $m - 1 - i$ modulo $m - 1$ to force $(m - 1) \mid 2$).
2. **Quadratic exclusion** (`ne_two_of_sol`): $k = 2$ has no solution (since
   $6 S_2(m) = m(m - 1)(2m - 1) = 6m^2$ gives $2m^2 - 9m + 1 = 0$), hence $k \ge 4$ is even.
3. **Modulo-8 obstruction** (`mod_eight_of_even`): for even $k \ge 2$, $S_k(m) \equiv \lfloor m/2 \rfloor \pmod 4$,
   forcing $m \equiv 0 \pmod 8$ or $m \equiv 3 \pmod 8$.
4. **Moser's primary-pseudoperfect / Giuga-type theorem** (`moser_prime_dvd`, `squarefree_sub_one`):
   for every prime $p \mid (m - 1)$, we have $(p - 1) \mid k$ and $p \mid \left(\frac{m - 1}{p} + 1\right)$;
   in particular, $m - 1$ is **squarefree** (and satisfies the primary pseudoperfect / Giuga
   congruence $\sum_{p \mid m - 1} \frac{1}{p} + \frac{1}{m - 1} \in \mathbb{Z}$).

We then split the remaining even $k \ge 4$ case along Moser's parity dichotomy for $m$:
- `H1`: $m \equiv 0 \pmod 8$ (so $m - 1$ is odd squarefree), with all Moser congruences supplied,
- `H2`: $m \equiv 3 \pmod 8$ (so $m - 1 \equiv 2 \pmod 8$ is even squarefree), with all Moser
  congruences supplied.
-/

namespace OMA.R_ErdosMoser_erdos_moser_conjecture_R2

open ErdosMoser

/-- **Even-$m$ branch ($8 \mid m$):** no even $k \ge 4$ and positive $m \equiv 0 \pmod 8$ with
$m - 1$ squarefree and every prime $p \mid (m - 1)$ satisfying $(p - 1) \mid k$ and
$p \mid ((m - 1)/p + 1)$ solves $S_k(m) = m^k$.

Here $m - 1$ is an odd squarefree integer satisfying Moser's Giuga-type congruence
$p \mid ((m - 1)/p + 1)$ for all primes $p \mid (m - 1)$. -/
def H1 : Prop :=
  ∀ k m : ℕ, Even k → 4 ≤ k → 0 < m → m % 8 = 0 →
    Squarefree (m - 1) →
    (∀ p : ℕ, p.Prime → p ∣ m - 1 → (p - 1) ∣ k ∧ p ∣ (m - 1) / p + 1) →
    powerSum k m ≠ m ^ k

/-- **Odd-$m$ branch ($m \equiv 3 \pmod 8$):** no even $k \ge 4$ and positive $m \equiv 3 \pmod 8$
with $m - 1$ squarefree and every prime $p \mid (m - 1)$ satisfying $(p - 1) \mid k$ and
$p \mid ((m - 1)/p + 1)$ solves $S_k(m) = m^k$.

Here $m - 1 \equiv 2 \pmod 8$ is an even squarefree integer (a primary pseudoperfect number
when combined with the remaining Moser congruences). -/
def H2 : Prop :=
  ∀ k m : ℕ, Even k → 4 ≤ k → 0 < m → m % 8 = 3 →
    Squarefree (m - 1) →
    (∀ p : ℕ, p.Prime → p ∣ m - 1 → (p - 1) ∣ k ∧ p ∣ (m - 1) / p + 1) →
    powerSum k m ≠ m ^ k

/- ### 1. Basic identities for `powerSum` -/

lemma powerSum_eq_sum_range {k m : ℕ} (hk : 0 < k) :
    powerSum k m = ∑ i ∈ Finset.range m, i ^ k := by
  unfold powerSum
  cases m with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ', Nat.zero_pow hk, add_zero]
    refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Ico] at hi; exact Finset.mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ h
      simp only [Finset.mem_Ico] at hi₁ hi₂
      omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      simp only [Finset.mem_Ico] at hi
      congr 1; omega

lemma three_le_m {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (h : powerSum k m = m ^ k) : 3 ≤ m := by
  by_contra hlt
  have h12 : m = 1 ∨ m = 2 := by omega
  rcases h12 with rfl | rfl
  · simp [powerSum] at h
  · have hps : powerSum k 2 = 1 := by simp [powerSum]
    rw [hps] at h
    have h2k : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega

/- ### 2. Moser's odd-exponent theorem -/

lemma odd_exponent_sol {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (hodd : Odd k)
    (h : powerSum k m = m ^ k) : k = 1 ∧ m = 3 := by
  have hm3 : 3 ≤ m := three_le_m hk hm h
  -- In ZMod (m - 1), 2 * powerSum k m = ∑_{i=0}^{m-1} (i^k + (m - 1 - i)^k) = 0
  have h2S : (m - 1) ∣ 2 * powerSum k m := by
    rw [← ZMod.natCast_eq_zero_iff]
    rw [powerSum_eq_sum_range hk]
    have hrev : ∑ i ∈ Finset.range m, i ^ k = ∑ i ∈ Finset.range m, (m - 1 - i) ^ k := by
      refine Finset.sum_bij (fun i _ => m - 1 - i) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_range] at hi₁ hi₂
        omega
      · intro j hj
        simp only [Finset.mem_range] at hj
        exact ⟨m - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i hi
        simp only [Finset.mem_range] at hi
        congr 1; omega
    have hsum : 2 * ∑ i ∈ Finset.range m, i ^ k =
        ∑ i ∈ Finset.range m, (i ^ k + (m - 1 - i) ^ k) := by
      rw [two_mul, Finset.sum_add_distrib, ← hrev]
    rw [hsum, Nat.cast_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_range] at hi
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow]
    have hcast : ((m - 1 - i : ℕ) : ZMod (m - 1)) = -(i : ZMod (m - 1)) := by
      rw [Nat.cast_sub (by omega : i ≤ m - 1), ZMod.natCast_self, zero_sub]
    rw [hcast, Odd.neg_pow hodd, add_neg_cancel]
  rw [h] at h2S
  have hcop : Nat.Coprime (m - 1) m := by
    have heq : m = (m - 1) + 1 := by omega
    rw [heq]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hdvd2 : (m - 1) ∣ 2 := (hcop.pow_right k).dvd_of_dvd_mul_right h2S
  have hm_eq3 : m = 3 := by
    have hle : m - 1 ≤ 2 := Nat.le_of_dvd (by omega) hdvd2
    omega
  subst hm_eq3
  refine ⟨?_, rfl⟩
  -- For m = 3: 1^k + 2^k = 3^k forces k = 1
  have hps3 : powerSum k 3 = 1 + 2 ^ k := by
    rw [powerSum_eq_sum_range hk]
    simp [Finset.sum_range_succ, Nat.zero_pow hk]
  rw [hps3] at h
  by_contra hk1
  have hk2 : 2 ≤ k := by omega
  have hlt : ∀ n : ℕ, 2 ≤ n → 1 + 2 ^ n < 3 ^ n := by
    intro n
    induction n with
    | zero => intro h0; omega
    | succ n ih =>
      intro hn
      by_cases hn1 : n = 1
      · subst hn1; decide
      · have ih' := ih (by omega)
        rw [pow_succ, pow_succ]
        omega
  have := hlt k hk2
  omega

/- ### 3. Exclusion of k = 2 -/

lemma ne_two_of_sol {m : ℕ} (hm : 0 < m) (h : powerSum 2 m = m ^ 2) : False := by
  have hsum : ∀ n : ℕ, 6 * (∑ i ∈ Finset.range n, i ^ 2) = n * (n - 1) * (2 * n - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.mul_add, ih]
      cases n with
      | zero => simp
      | succ n =>
        simp only [Nat.add_sub_cancel]
        have h1 : 2 * (n + 1 + 1) - 1 = 2 * n + 3 := by omega
        have h2 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
        rw [h1, h2]
        ring
  have h6 : 6 * powerSum 2 m = m * (m - 1) * (2 * m - 1) := by
    rw [powerSum_eq_sum_range (by omega : 0 < 2), hsum]
  rw [h] at h6
  have hm3 : 3 ≤ m := three_le_m (by omega) hm h
  have hmul : m * (6 * m) = m * ((m - 1) * (2 * m - 1)) := by
    calc m * (6 * m) = 6 * m ^ 2 := by ring
      _ = m * (m - 1) * (2 * m - 1) := h6
      _ = m * ((m - 1) * (2 * m - 1)) := by ring
  have hcancel : 6 * m = (m - 1) * (2 * m - 1) := Nat.eq_of_mul_eq_mul_left hm hmul
  have hsub : (m - 1) * (2 * m - 1) + 3 * m = 2 * m ^ 2 + 1 := by
    zify [show 1 ≤ m by omega, show 1 ≤ 2 * m by omega]
    ring
  have h9 : 9 * m = 2 * m ^ 2 + 1 := by omega
  have hm4 : m ≤ 4 := by nlinarith
  interval_cases m <;> omega

/- ### 4. Modulo-8 obstruction for even k ≥ 2 -/

lemma mod_eight_of_even {k m : ℕ} (hk : 2 ≤ k) (heven : Even k)
    (h : powerSum k m = m ^ k) : m % 8 = 0 ∨ m % 8 = 3 := by
  -- For even k ≥ 2: i^k % 4 = 1 if i is odd, 0 if i is even
  have hpow4 : ∀ i : ℕ, i ^ k % 4 = i % 2 := by
    intro i
    obtain ⟨t, rfl⟩ := heven
    have ht : 1 ≤ t := by omega
    rw [← two_mul, pow_mul, Nat.pow_mod]
    have hsq : i ^ 2 % 4 = i % 2 := by
      have : i % 4 < 4 := Nat.mod_lt i (by omega)
      rw [Nat.pow_mod]
      have h2 : i % 2 = (i % 4) % 2 := by omega
      rw [h2]
      interval_cases (i % 4) <;> decide
    rw [hsq]
    rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
    · rw [h0, zero_pow (by omega)]; simp
    · rw [h1, one_pow]; decide
  -- Therefore powerSum k m % 4 = (m / 2) % 4
  have hsum4 : ∀ n : ℕ, (∑ i ∈ Finset.range n, i ^ k) % 4 = (n / 2) % 4 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.add_mod, ih, hpow4]
      omega
  have hS4 : powerSum k m % 4 = (m / 2) % 4 := by
    rw [powerSum_eq_sum_range (by omega : 0 < k), hsum4]
  rw [h, hpow4] at hS4
  have h1 : m % 2 = (m % 8) % 2 := by omega
  have h2 : (m / 2) % 4 = (m % 8) / 2 := by omega
  rw [h1, h2] at hS4
  have hlt8 : m % 8 < 8 := Nat.mod_lt m (by omega)
  interval_cases (m % 8) <;> simp_all

/- ### 5. Moser's prime-divisor congruence and squarefreeness of m - 1 -/

lemma sum_pow_zmod_prime {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    (∑ i ∈ Finset.range p, (i : ZMod p) ^ k) =
      if (p - 1) ∣ k then (-1 : ZMod p) else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  -- Rewrite range p as ZMod p
  have hsum_univ : (∑ i ∈ Finset.range p, (i : ZMod p) ^ k) = ∑ x : ZMod p, x ^ k := by
    refine Finset.sum_bij (fun i _ => (i : ZMod p)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_range] at hi₁ hi₂
      have hm := (ZMod.natCast_eq_natCast_iff i₁ i₂ p).mp heq
      rw [Nat.ModEq, Nat.mod_eq_of_lt hi₁, Nat.mod_eq_of_lt hi₂] at hm
      exact hm
    · intro x _
      refine ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
    · intro _ _; rfl
  rw [hsum_univ]
  split_ifs with hdiv
  · -- (p - 1) ∣ k: every nonzero x : ZMod p satisfies x ^ k = 1
    obtain ⟨t, rfl⟩ := hdiv
    have hsplit : ∑ x : ZMod p, x ^ ((p - 1) * t) =
        (0 : ZMod p) ^ ((p - 1) * t) + ∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ ((p - 1) * t) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    rw [hsplit, zero_pow (by omega), zero_add]
    have hall1 : ∀ x ∈ Finset.univ.erase (0 : ZMod p), x ^ ((p - 1) * t) = (1 : ZMod p) := by
      intro x hx
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      rw [pow_mul, ZMod.pow_card_sub_one_eq_one hx0, one_pow]
    rw [Finset.sum_congr rfl hall1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.erase (0 : ZMod p)).card = p - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    rw [hcard, Nat.cast_sub hp.one_lt.le, ZMod.natCast_self, Nat.cast_one, zero_sub]
  · -- ¬ (p - 1) ∣ k: use a generator g of (ZMod p)ˣ
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hgk_ne1 : (g : ZMod p) ^ k ≠ 1 := by
      intro h1
      have hgu : g ^ k = 1 := by
        apply Units.ext
        simpa using h1
      have hord : orderOf g = p - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
            ZMod.card_units_eq_totient, Nat.totient_prime hp]
      exact hdiv (hord ▸ orderOf_dvd_of_pow_eq_one hgu)
    have hmul : (g : ZMod p) ^ k * (∑ x : ZMod p, x ^ k) = ∑ x : ZMod p, x ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun x _ => (g : ZMod p) * x) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x₁ _ x₂ _ h
        exact mul_left_cancel₀ g.ne_zero h
      · intro y _
        exact ⟨↑g⁻¹ * y, Finset.mem_univ _, by
          rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]⟩
      · intro x _; rw [mul_pow]
    have hzero : ((g : ZMod p) ^ k - 1) * (∑ x : ZMod p, x ^ k) = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hgk_ne1)

lemma moser_prime_dvd {k m p : ℕ} (hk : 0 < k) (hm : 0 < m)
    (h : powerSum k m = m ^ k) (hp : p.Prime) (hpm : p ∣ m - 1) :
    (p - 1) ∣ k ∧ p ∣ (m - 1) / p + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨q, hq⟩ := hpm
  have hq_eq : (m - 1) / p = q := by rw [hq, Nat.mul_div_cancel_left q hp.pos]
  -- Evaluate powerSum k m in ZMod p as q * ∑_{r < p} r^k
  have hS_mod : (powerSum k m : ZMod p) = (q : ZMod p) * (∑ r ∈ Finset.range p, (r : ZMod p) ^ k) := by
    rw [powerSum_eq_sum_range hk]
    have hm_eq : m = p * q + 1 := by omega
    rw [hm_eq, Finset.sum_range_succ, Nat.cast_add, Nat.cast_pow, Nat.cast_sum]
    have hlast : ((p * q : ℕ) : ZMod p) ^ k = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_pow (by omega)]
    rw [hlast, add_zero]
    -- Split range (p * q) into q blocks of length p
    have hblock : ∀ t : ℕ, (∑ i ∈ Finset.range (p * t), (i : ZMod p) ^ k) =
        (t : ZMod p) * (∑ r ∈ Finset.range p, (r : ZMod p) ^ k) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Nat.mul_succ, Finset.sum_range_add, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
    simp only [Nat.cast_pow]
    exact hblock q
  -- On the other hand, powerSum k m = m ^ k ≡ 1 ^ k = 1 (mod p)
  have hm_zmod : (m : ZMod p) = 1 := by
    have hm_eq : m = p * q + 1 := by omega
    rw [hm_eq, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, Nat.cast_one]
  have hS_one : (powerSum k m : ZMod p) = 1 := by
    rw [h, Nat.cast_pow, hm_zmod, one_pow]
  rw [hS_one, sum_pow_zmod_prime hp hk] at hS_mod
  by_cases hdiv : (p - 1) ∣ k
  · simp only [if_pos hdiv] at hS_mod
    refine ⟨hdiv, ?_⟩
    rw [hq_eq, ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one]
    have : (q : ZMod p) + 1 = 0 := by
      calc (q : ZMod p) + 1 = (q : ZMod p) + (q : ZMod p) * (-1 : ZMod p) := by rw [← hS_mod]
        _ = 0 := by ring
    exact this
  · simp only [if_neg hdiv, mul_zero] at hS_mod
    exact absurd hS_mod one_ne_zero

lemma squarefree_sub_one {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (h : powerSum k m = m ^ k) : Squarefree (m - 1) := by
  have hm3 : 3 ≤ m := three_le_m hk hm h
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hp2
  have hpm : p ∣ m - 1 := dvd_trans (dvd_mul_left p p) hp2
  have hcong := (moser_prime_dvd hk hm h hp hpm).2
  have hp_dvd_q : p ∣ (m - 1) / p := by
    obtain ⟨t, ht⟩ := hp2
    refine ⟨t, ?_⟩
    rw [ht, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
  have hp_dvd_1 : p ∣ 1 := (Nat.dvd_add_right hp_dvd_q).mp hcong
  exact hp.not_dvd_one hp_dvd_1

/- ### 6. Main reduction -/

theorem main : H1 → H2 → type_of% @ErdosMoser.erdos_moser_conjecture := by
  intro h1 h2 k m hk hm h
  rcases Nat.even_or_odd k with heven | hodd
  · exfalso
    have hk_ne2 : k ≠ 2 := fun hk2 => by subst hk2; exact ne_two_of_sol hm h
    have hk4 : 4 ≤ k := by
      obtain ⟨t, rfl⟩ := heven
      omega
    have hsf : Squarefree (m - 1) := squarefree_sub_one hk hm h
    have hmos : ∀ p : ℕ, p.Prime → p ∣ m - 1 → (p - 1) ∣ k ∧ p ∣ (m - 1) / p + 1 :=
      fun p hp hpm => moser_prime_dvd hk hm h hp hpm
    rcases mod_eight_of_even (by omega) heven h with hm0 | hm3
    · exact h1 k m heven hk4 hm hm0 hsf hmos h
    · exact h2 k m heven hk4 hm hm3 hsf hmos h
  · exact odd_exponent_sol hk hm hodd h

end OMA.R_ErdosMoser_erdos_moser_conjecture_R2
