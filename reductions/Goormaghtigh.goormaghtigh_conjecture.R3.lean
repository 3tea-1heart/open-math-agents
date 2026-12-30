import FormalConjectures.Wikipedia.Goormaghtigh
import Mathlib

/-
# Goormaghtigh conjecture: Ramanujan–Nagell reduction and Mersenne/general-base split

The Goormaghtigh conjecture (1917) states that the only integers with at least two nontrivial
repunit representations ($\ge 3$ digits) are $31 = 11111_2 = 111_5$ and
$8191 = 1111111111111_2 = 111_{90}$.

Distinct from `R1` (which split by $m = 3$ with $n$ odd/even vs. $m \ge 4$) and `R2` (which kept
all solutions together in the open core), `R3` isolates the **Ramanujan–Nagell Diophantine
equation** $u^2 + 7 = 2^k$ responsible for both known Goormaghtigh numbers.

In the glue we prove:
1. **Strict base-exponent monotonicity** (`digits_lt_of_base_lt`): if $2 \le y < x$ and
   $\text{repunit}(x, m) = \text{repunit}(y, n)$ with $m, n \ge 3$, then $m < n$.
2. **LCM divisibility and base-2 parity obstruction** (`lcm_dvd_repunit_sub_one`,
   `base_two_parity`): $\operatorname{lcm}(x, y) \mid (N - 1)$, and when $y = 2$ we must have
   `Odd m ∨ Even x`.
3. **Exact Ramanujan–Nagell bridge** (`ramanujan_nagell_bridge`): when $y = 2$ and $m = 3$,
   setting $u = 2x + 1$ and $k = n + 2$ yields $u^2 + 7 = 2^k$ with $u \ge 7$ odd and $k \ge 7$,
   and the two Ramanujan–Nagell solutions $(11, 7)$ and $(181, 15)$ recover $N = 31$ and
   $N = 8191$.

We then split the conjecture into:
- `H1`: **Nagell's theorem (1948)** on the Ramanujan–Nagell equation $u^2 + 7 = 2^k$ for odd
  $u \ge 7$ and $k \ge 7$ (a celebrated, self-contained theorem proved in the literature),
- `H2`: **Mersenne repunits with $\ge 4$ digits** ($y = 2$, $x \ge 3$, $4 \le m < n$,
  `Odd m ∨ Even x`, and $x \mid (2^n - 2)$; the Balasubramanian–Shorey / Bugeaud–Shorey regime),
- `H3`: **General bases $y \ge 3$** ($3 \le y < x$, $3 \le m < n$, and
  $\operatorname{lcm}(x, y) \mid (\text{repunit}(x, m) - 1)$).
-/

namespace OMA.R_Goormaghtigh_goormaghtigh_conjecture_R3

open Goormaghtigh

/-- **Ramanujan–Nagell theorem (Nagell 1948):** the only solutions to $u^2 + 7 = 2^k$ in integers
with $u \ge 7$ odd and $k \ge 7$ are $(u, k) = (11, 7)$ and $(u, k) = (181, 15)$.

Nagell (1948) proved this using unique factorization in $\mathbb{Z}[(1 + \sqrt{-7})/2]$ and
elementary congruences; the glue translates the $(y = 2, m = 3)$ case of Goormaghtigh directly
into this equation and recovers $N = 31$ and $N = 8191$. -/
def H1 : Prop :=
  ∀ u k : ℕ, Odd u → 7 ≤ u → 7 ≤ k → u ^ 2 + 7 = 2 ^ k →
    (u = 11 ∧ k = 7) ∨ (u = 181 ∧ k = 15)

/-- **Mersenne-repunit regime ($y = 2$, $m \ge 4$):** no $x \ge 3$ and $4 \le m < n$ with
`Odd m ∨ Even x` and $x \mid (2^n - 2)$ satisfy $\text{repunit}(x, m) = 2^n - 1$.

Here $2^n - 1$ is a repunit of at least $4$ digits in base $x \ge 3$. -/
def H2 : Prop :=
  ∀ x m n : ℕ, 3 ≤ x → 4 ≤ m → m < n →
    (Odd m ∨ Even x) → x ∣ (2 ^ n - 2) →
    repunit x m ≠ repunit 2 n

/-- **General-base regime ($y \ge 3$):** no $3 \le y < x$ and $3 \le m < n$ with
$\operatorname{lcm}(x, y) \mid (\text{repunit}(x, m) - 1)$ satisfy
$\text{repunit}(x, m) = \text{repunit}(y, n)$. -/
def H3 : Prop :=
  ∀ x y m n : ℕ, 3 ≤ y → y < x → 3 ≤ m → m < n →
    Nat.lcm x y ∣ (repunit x m - 1) →
    repunit x m ≠ repunit y n

/- ### 1. Basic properties of `repunit` -/

lemma repunit_two (n : ℕ) : repunit 2 n = 2 ^ n - 1 := by
  unfold repunit
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    omega

lemma repunit_three_digits (x : ℕ) : repunit x 3 = x ^ 2 + x + 1 := by
  unfold repunit
  simp [Finset.sum_range_succ]
  ring

lemma repunit_strictMono_base {y x m : ℕ} (hyx : y < x) (hm : 2 ≤ m) :
    repunit y m < repunit x m := by
  unfold repunit
  refine Finset.sum_lt_sum (fun i _ => Nat.pow_le_pow_left hyx.le i) ?_
  refine ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
  simpa using hyx

lemma repunit_mono_digits {x m n : ℕ} (hmn : m ≤ n) :
    repunit x m ≤ repunit x n := by
  unfold repunit
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hmn)

lemma digits_lt_of_base_lt {x y m n : ℕ} (hyx : y < x) (hm : 3 ≤ m)
    (heq : repunit x m = repunit y n) : m < n := by
  by_contra hle
  have hnm : n ≤ m := by omega
  have h1 : repunit y n ≤ repunit y m := repunit_mono_digits hnm
  have h2 : repunit y m < repunit x m := repunit_strictMono_base hyx (by omega)
  omega

lemma base_dvd_repunit_sub_one {x m : ℕ} (hm : 1 ≤ m) :
    x ∣ (repunit x m - 1) := by
  unfold repunit
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm 1 k, Finset.sum_range_succ']
  simp only [pow_zero, Nat.add_sub_cancel]
  refine Finset.dvd_sum fun i _ => ?_
  rw [pow_succ]
  exact dvd_mul_left x _

lemma lcm_dvd_repunit_sub_one {x y m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (heq : repunit x m = repunit y n) :
    Nat.lcm x y ∣ (repunit x m - 1) := by
  refine Nat.lcm_dvd (base_dvd_repunit_sub_one hm) ?_
  rw [heq]
  exact base_dvd_repunit_sub_one hn

lemma base_two_parity {x m n : ℕ} (hn : 1 ≤ n) (heq : repunit x m = repunit 2 n) :
    Odd m ∨ Even x := by
  by_contra h
  push Not at h
  have hm_even : Even m := Nat.not_odd_iff_even.mp h.1
  have hx_odd : Odd x := Nat.not_even_iff_odd.mp h.2
  have hrep_even : Even (repunit x m) := by
    unfold repunit
    obtain ⟨t, rfl⟩ := hm_even
    rw [← two_mul]
    have hloop : ∀ k : ℕ, Even (∑ i ∈ Finset.range (2 * k), x ^ i) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.mul_succ, Finset.sum_range_add]
        refine Even.add ih ?_
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        exact Odd.add_odd hx_odd.pow hx_odd.pow
    exact hloop t
  rw [heq, repunit_two] at hrep_even
  have h2n_even : Even (2 ^ n) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm 1 k, pow_succ]
    exact ⟨2 ^ k, by ring⟩
  have h2n_ge1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
  obtain ⟨a, ha⟩ := hrep_even
  obtain ⟨b, hb⟩ := h2n_even
  omega

/- ### 2. Ramanujan–Nagell bridge for (y = 2, m = 3) -/

lemma ramanujan_nagell_bridge (h1 : H1) {x n : ℕ} (hx : 3 ≤ x) (hn : 3 < n)
    (heq : repunit x 3 = repunit 2 n) :
    repunit x 3 = 31 ∨ repunit x 3 = 8191 := by
  rw [repunit_three_digits, repunit_two] at heq
  have h2n_ge1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
  have hne4 : n ≠ 4 := by
    intro h4
    subst h4
    have : x ^ 2 + x + 1 = 15 := by simpa using heq
    have hx4 : x ≤ 4 := by nlinarith
    interval_cases x <;> omega
  have hn5 : 5 ≤ n := by omega
  have hrn : (2 * x + 1) ^ 2 + 7 = 2 ^ (n + 2) := by
    have hpow : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [pow_add]; ring
    rw [hpow]
    have h4 : 4 * (x ^ 2 + x + 1) + 4 = 4 * 2 ^ n := by omega
    have hring : (2 * x + 1) ^ 2 + 7 = 4 * (x ^ 2 + x + 1) + 4 := by ring
    omega
  have hodd : Odd (2 * x + 1) := ⟨x, rfl⟩
  rcases h1 (2 * x + 1) (n + 2) hodd (by omega) (by omega) hrn with ⟨hu, _⟩ | ⟨hu, _⟩
  · left
    have hx5 : x = 5 := by omega
    rw [hx5, repunit_three_digits]; norm_num
  · right
    have hx90 : x = 90 := by omega
    rw [hx90, repunit_three_digits]; norm_num

/- ### 3. Main reduction -/

theorem main : H1 → H2 → H3 → type_of% @Goormaghtigh.goormaghtigh_conjecture := by
  intro h1 h2 h3 N hN
  obtain ⟨b₁, b₂, d₁, d₂, hb₁, hb₂, hne, hd₁, hd₂, hrep₁, hrep₂⟩ := hN
  -- Order the two bases as y < x with corresponding digit counts n > m
  have hord : ∃ x y m n : ℕ, 2 ≤ y ∧ y < x ∧ 3 ≤ m ∧ 3 ≤ n ∧
      repunit x m = N ∧ repunit y n = N := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨b₂, b₁, d₂, d₁, hb₁, hlt, hd₂, hd₁, hrep₂, hrep₁⟩
    · exact ⟨b₁, b₂, d₁, d₂, hb₂, hgt, hd₁, hd₂, hrep₁, hrep₂⟩
  obtain ⟨x, y, m, n, hy2, hyx, hm3, hn3, hxN, hyN⟩ := hord
  have heq : repunit x m = repunit y n := hxN.trans hyN.symm
  have hmn : m < n := digits_lt_of_base_lt hyx hm3 heq
  by_cases hy_eq2 : y = 2
  · subst hy_eq2
    by_cases hm_eq3 : m = 3
    · subst hm_eq3
      rw [← hxN]
      exact ramanujan_nagell_bridge h1 (by omega) hmn heq
    · exfalso
      have hm4 : 4 ≤ m := by omega
      have hpar : Odd m ∨ Even x := base_two_parity (by omega) heq
      have hxdvd : x ∣ (2 ^ n - 2) := by
        have h1' : x ∣ (repunit x m - 1) := base_dvd_repunit_sub_one (by omega)
        rw [heq, repunit_two] at h1'
        have hsub : (2 ^ n - 1) - 1 = 2 ^ n - 2 := by omega
        rwa [hsub] at h1'
      exact h2 x m n (by omega) hm4 hmn hpar hxdvd heq
  · exfalso
    have hy3 : 3 ≤ y := by omega
    have hlcm : Nat.lcm x y ∣ (repunit x m - 1) := lcm_dvd_repunit_sub_one (by omega) (by omega) heq
    exact h3 x y m n hy3 hyx hm3 hmn hlcm heq

end OMA.R_Goormaghtigh_goormaghtigh_conjecture_R3
