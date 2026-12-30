import FormalConjectures.OEIS.«108301»
import Mathlib

/-
# Digital sum of Fermat numbers: carry-free reduction, mod-9 periodicity, and Lucas primality split

For $n \ge 0$, let $a(n) = s_{10}(2^{2^n} + 1)$ be the base-$10$ digit sum of the $n$-th Fermat
number $F_n = 2^{2^n} + 1$ (OEIS A108301). Direct computation shows that $a(12), \dots, a(24)$ are
all composite:
- $a(12) = 5624$, $a(13) = 11120$, $a(14) = 22166$, $a(15) = 44222$, $a(16) = 88262$,
- $a(17) = 176180$, $a(18) = 353042$, $a(19) = 707648$, $a(20) = 1419974$,
- $a(21) = 2836751$, $a(22) = 5679620$, $a(23) = 11365592$, $a(24) = 22723865$.

In the glue we establish three structural properties of $a(n)$:
1. **Carry-free identity** (`fermat_digits_carry_free`): for every $n \ge 2$, $2^{2^n} \equiv 6 \pmod{10}$,
   so adding $1$ causes no base-$10$ carry and
   $$a(n) = s_{10}(2^{2^n}) + 1.$$
2. **Exact mod-$9$ periodicity** (`fermat_digit_sum_mod_nine`): for every $n \ge 1$,
   $a(n) \equiv 5 \pmod 9$ when $n$ is odd, and $a(n) \equiv 8 \pmod 9$ when $n \ge 2$ is even.
3. **Automatic lower bound and $3$-coprimality** (`fermat_digit_sum_ge_five_and_not_dvd_three`):
   for every $n \ge 1$, $5 \le a(n)$ and $3 \nmid a(n)$.

We then split `OeisA108301.conjecture` into:
- `H1`: existence of $n > 11$ and a Lucas primality witness $g$ for the odd integer
  $s = s_{10}(2^{2^n}) + 1$,
- `H2`: Lucas's primality criterion (1876) for odd integers $s \ge 5$ coprime to $3$ (a known
  classical theorem, provable in Mathlib via `(ZMod s)ˣ` and Lagrange's theorem).
-/

namespace OMA.R_OeisA108301_conjecture_R2

open OeisA108301

/-- **Lucas witness for a Fermat digit sum:** there exists $n > 11$ and an integer $g$ such that
$s = s_{10}(2^{2^n}) + 1$ is odd, $g^{s - 1} \equiv 1 \pmod s$, and $g^{(s - 1) / q} \not\equiv 1 \pmod s$
for every prime $q \mid (s - 1)$.

Because the glue proves $a(n) = s_{10}(2^{2^n}) + 1$, $a(n) \ge 5$, and $3 \nmid a(n)$ for all
$n \ge 2$, any such pair $(n, g)$ certifies primality of $a(n)$ via Lucas's criterion (`H2`).
Since $a(n) \approx 4.5 \cdot 2^n \log_{10} 2$, finding a witness beyond $n = 24$ requires
searching Fermat numbers with tens of millions of decimal digits. -/
def H1 : Prop :=
  ∃ n > 11,
    let s := (Nat.digits 10 (2 ^ 2 ^ n)).sum + 1
    Odd s ∧ ∃ g : ℕ, g ^ (s - 1) % s = 1 ∧
      ∀ q : ℕ, q.Prime → q ∣ (s - 1) → g ^ ((s - 1) / q) % s ≠ 1

/-- **Lucas primality criterion (1876):** if an odd integer $s \ge 5$ with $3 \nmid s$ admits a
base $g$ with $g^{s - 1} \equiv 1 \pmod s$ and $g^{(s - 1) / q} \not\equiv 1 \pmod s$ for every
prime $q \mid (s - 1)$, then $s$ is prime.

This is a self-contained classical theorem: the hypotheses force the multiplicative order of
$g \bmod s$ to equal $s - 1$, so $|(\mathbb{Z}/s\mathbb{Z})^\times| = \varphi(s) \ge s - 1$,
which forces $s$ to be prime. -/
def H2 : Prop :=
  ∀ s : ℕ, 5 ≤ s → Odd s → ¬ (3 ∣ s) →
    (∃ g : ℕ, g ^ (s - 1) % s = 1 ∧
      ∀ q : ℕ, q.Prime → q ∣ (s - 1) → g ^ ((s - 1) / q) % s ≠ 1) →
    s.Prime

/- ### 1. Exact mod-10 and carry-free identity for `2 ^ 2 ^ n + 1` -/

lemma two_pow_two_pow_mod_ten {n : ℕ} (hn : 2 ≤ n) : 2 ^ 2 ^ n % 10 = 6 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => decide
  | succ k ih =>
    have hexp : 2 ^ (2 + (k + 1)) = 2 ^ (2 + k) * 2 := by
      rw [← Nat.add_assoc, pow_succ]
    rw [hexp, pow_mul, Nat.pow_mod, ih (by omega)]

lemma fermat_digits_carry_free {n : ℕ} (hn : 2 ≤ n) :
    a n = (Nat.digits 10 (2 ^ 2 ^ n)).sum + 1 := by
  unfold a
  have hmod : 2 ^ 2 ^ n % 10 = 6 := two_pow_two_pow_mod_ten hn
  have hpos : 0 < 2 ^ 2 ^ n := by positivity
  have hpos1 : 0 < 2 ^ 2 ^ n + 1 := by positivity
  rw [Nat.digits_def' (by omega : 1 < 10) hpos,
      Nat.digits_def' (by omega : 1 < 10) hpos1]
  have hdiv : (2 ^ 2 ^ n + 1) / 10 = 2 ^ 2 ^ n / 10 := by omega
  have hmod1 : (2 ^ 2 ^ n + 1) % 10 = 7 := by omega
  simp only [List.sum_cons, hdiv, hmod, hmod1]
  omega

/- ### 2. Exact mod-9 periodicity and lower bound for `a n` -/

lemma two_pow_two_pow_mod_nine :
    ∀ n : ℕ, 1 ≤ n →
      (Odd n → 2 ^ 2 ^ n % 9 = 4) ∧ (Even n → 2 ≤ n → 2 ^ 2 ^ n % 9 = 7) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ k ih =>
    intro _
    by_cases hk : k = 0
    · subst hk
      refine ⟨fun _ => by decide, fun _ h2 => by omega⟩
    · have hk1 : 1 ≤ k := by omega
      have hrec := ih hk1
      have hsq : 2 ^ 2 ^ (k + 1) % 9 = (2 ^ 2 ^ k % 9) ^ 2 % 9 := by
        rw [pow_succ, pow_mul, Nat.pow_mod]
      refine ⟨fun hodd => ?_, fun heven _ => ?_⟩
      · have hk_even : Even k := by
          rcases Nat.even_or_odd k with he | ho
          · exact he
          · exfalso
            obtain ⟨m, hm⟩ := ho
            obtain ⟨r, hr⟩ := hodd
            omega
        have hk2 : 2 ≤ k := by
          rcases hk_even with ⟨m, hm⟩
          omega
        rw [hsq, hrec.2 hk_even hk2]; decide
      · have hk_odd : Odd k := by
          rcases Nat.even_or_odd k with he | ho
          · exfalso
            obtain ⟨m, hm⟩ := he
            obtain ⟨r, hr⟩ := heven
            omega
          · exact ho
        rw [hsq, hrec.1 hk_odd]; decide

lemma fermat_digit_sum_mod_nine {n : ℕ} (hn : 1 ≤ n) :
    (Odd n → a n % 9 = 5) ∧ (Even n → 2 ≤ n → a n % 9 = 8) := by
  have hmod9 : a n % 9 = (2 ^ 2 ^ n + 1) % 9 := by
    unfold a
    exact (Nat.modEq_nine_digits_sum (2 ^ 2 ^ n + 1)).symm
  have hpow := two_pow_two_pow_mod_nine n hn
  refine ⟨fun hodd => ?_, fun heven h2 => ?_⟩
  · rw [hmod9, Nat.add_mod, hpow.1 hodd]
  · rw [hmod9, Nat.add_mod, hpow.2 heven h2]

lemma fermat_digit_sum_ge_five_and_not_dvd_three {n : ℕ} (hn : 1 ≤ n) :
    5 ≤ a n ∧ ¬ (3 ∣ a n) := by
  have h9 := fermat_digit_sum_mod_nine hn
  rcases Nat.even_or_odd n with he | ho
  · have h2 : 2 ≤ n := by rcases he with ⟨m, hm⟩; omega
    have h8 := h9.2 he h2
    refine ⟨?_, ?_⟩
    · have := Nat.mod_le (a n) 9
      omega
    · intro h3
      obtain ⟨q, hq⟩ := h3
      omega
  · have h5 := h9.1 ho
    refine ⟨?_, ?_⟩
    · have := Nat.mod_le (a n) 9
      omega
    · intro h3
      obtain ⟨q, hq⟩ := h3
      omega

/- ### 3. Main reduction -/

theorem main : H1 → H2 → type_of% @OeisA108301.conjecture := by
  intro h1 h2
  obtain ⟨n, hn, hodd, hluc⟩ := h1
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hcf : a n = (Nat.digits 10 (2 ^ 2 ^ n)).sum + 1 := fermat_digits_carry_free hn2
  have ⟨hge5, hndvd3⟩ := fermat_digit_sum_ge_five_and_not_dvd_three hn1
  rw [hcf] at hge5 hndvd3
  exact ⟨n, hn, hcf ▸ h2 _ hge5 hodd hndvd3 hluc⟩

end OMA.R_OeisA108301_conjecture_R2
