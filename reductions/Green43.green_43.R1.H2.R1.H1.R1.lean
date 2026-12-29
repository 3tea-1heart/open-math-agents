import OMAReductions.R_Green43_green_43_R1_H2_R1

-- Reduction Green43.green_43.R1.H2.R1.H1.R1 of step Green43.green_43.R1.H2.R1.H1
-- Credit: @winsid96

/-!
# Green 43 at exponent 0.51

Theorem classical_exponent gives the unconditional exponent 0.98 − ε
for every ε > 0. Theorem through_forty_nine proves the assigned
inequality for every 1 ≤ k ≤ 49 without using either hypothesis.

Let r(n) count primes in the indicated window, restricted to p ≤ N,
whose selected progressions contain n. We use the incidence supply
from the proof of Green43.green_43.R2.H1. Each ordered pair of distinct
primes can meet at most once, since their product is at least N. Hence
the sum of r(n)(r(n) − 1) is at most 4 N^1.02.

Above multiplicity 2 N^0.0202 this bounds the incidence mass by
4 N^0.9998. At multiplicity at most 2 N^0.003 the size of the support
pays for the mass. Only the two intermediate bands remain. We ask for a
pair bound in the first and an incidence bound in the second. These
sufficient conditions are open. They imply the exponent 0.9968, enough
for k = 300. The full problem allows arbitrarily large k.
-/

namespace OMA.R_Green43_green_43_R1_H2_R1_H1_R1

open Finset Filter Classical

/-- Count ordered pairs of primes meeting at points of moderate multiplicity.
Only a saving on this part of the pair count is needed. -/
def H1 : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ a : ℕ → ℤ,
    let x := (N : ℝ) ^ (0.51 : ℝ)
    let r := fun n : ℤ => (((range (N + 1)).filter fun p =>
      Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) < 2 * x ∧ (p : ℤ) ∣ (n - a p)).card : ℝ)
    (∑ n ∈ (Icc (1 : ℤ) N).filter (fun n =>
        2 * (N : ℝ) ^ (0.003 : ℝ) < r n ∧ r n ≤ (N : ℝ) ^ (0.01 : ℝ)),
      r n * (r n - 1)) ≤ (N : ℝ) ^ (1.0028 : ℝ)

/-- In the higher band it suffices to bound the incidence mass itself.
Points above the displayed range are already controlled unconditionally. -/
def H2 : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ a : ℕ → ℤ,
    let x := (N : ℝ) ^ (0.51 : ℝ)
    let r := fun n : ℤ => (((range (N + 1)).filter fun p =>
      Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) < 2 * x ∧ (p : ℤ) ∣ (n - a p)).card : ℝ)
    (∑ n ∈ (Icc (1 : ℤ) N).filter (fun n =>
        (N : ℝ) ^ (0.01 : ℝ) < r n ∧ r n ≤ 2 * (N : ℝ) ^ (0.0202 : ℝ)),
      r n) ≤ (N : ℝ) ^ (0.9998 : ℝ)

section

-- Incidence supply adapted from the proof of Green43.green_43.R2.H1.
-- The original file credits daniel0tgc (PR #188866).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8a1fe9c76856fba078a5ccf127d92c40e9f48c59/proofs/Green43.green_43.R2.H1.lean#L6-L72 (via LTS Wiki)
open Nat in
-- Proof of the incidence supply bound via a quantitative Bertrand argument.
/-- Quantitative Bertrand bound: the central binomial coefficient is at most
`(2n)^sqrt(2n) * 4^(2n/3)` times the product of the primes in `(n, 2n]`. -/
theorem centralBinom_le_mul_prod_primes (n : ℕ) (n_large : 2 < n) :
    centralBinom n ≤ (2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) *
      ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p := by
  have n_pos : 0 < n := (Nat.zero_le _).trans_lt n_large
  have n2_pos : 1 ≤ 2 * n := mul_pos (zero_lt_two' ℕ) n_pos
  let f x := x ^ n.centralBinom.factorization x
  have hsub : Finset.range (2 * n / 3 + 1) ⊆ Finset.range (2 * n + 1) :=
    Finset.range_subset_range.mpr (by omega)
  have hsplit : centralBinom n = (∏ x ∈ Finset.range (2 * n / 3 + 1), f x) *
      ∏ x ∈ Finset.range (2 * n + 1) \ Finset.range (2 * n / 3 + 1), f x := by
    rw [mul_comm, Finset.prod_sdiff hsub]
    exact (n.prod_pow_factorization_centralBinom).symm
  rw [hsplit]
  apply mul_le_mul'
  · let S := {p ∈ Finset.range (2 * n / 3 + 1) | Nat.Prime p}
    have : ∏ x ∈ S, f x = ∏ x ∈ Finset.range (2 * n / 3 + 1), f x := by
      refine Finset.prod_filter_of_ne fun p _ h => ?_
      contrapose h; dsimp only [f]
      rw [factorization_eq_zero_of_not_prime n.centralBinom h, _root_.pow_zero]
    rw [← this, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ sqrt (2 * n))]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
      · exact pow_factorization_choose_le (mul_pos two_pos n_pos)
      have : (Finset.Icc 1 (sqrt (2 * n))).card = sqrt (2 * n) := by
        rw [card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine pow_right_mono₀ n2_pos ((Finset.card_le_card fun x hx => ?_).trans this.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
        refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (sqrt_lt'.mp <| not_le.1 h2)
      refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
      exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le
  · -- the part above 2n/3: only primes in (n, 2n] contribute, each with exponent at most one
    let T := Finset.range (2 * n + 1) \ Finset.range (2 * n / 3 + 1)
    have h1 : ∏ x ∈ T, f x = ∏ x ∈ T.filter (fun x => x.Prime ∧ n < x), f x := by
      refine (Finset.prod_filter_of_ne fun p hp h => ?_).symm
      by_contra hcon
      apply h
      dsimp only [f]
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hp
      by_cases hpp : p.Prime
      · have hpn : p ≤ n := by
          by_contra h'
          exact hcon ⟨hpp, by omega⟩
        rw [factorization_centralBinom_of_two_mul_self_lt_three_mul n_large hpn (by omega),
          _root_.pow_zero]
      · rw [factorization_eq_zero_of_not_prime n.centralBinom hpp, _root_.pow_zero]
    rw [h1]
    refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨_, hpp, hnp⟩ := Finset.mem_filter.1 hp
      refine (pow_right_mono₀ hpp.one_lt.le ?_).trans (pow_one p).le
      apply Nat.factorization_choose_le_one
      nlinarith [hnp, n_large]
    · refine Finset.prod_le_prod_of_subset_of_one_le' ?_ ?_
      · intro p hp
        obtain ⟨hT, hpp, hnp⟩ := Finset.mem_filter.1 hp
        rw [Finset.mem_sdiff, Finset.mem_range] at hT
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hnp, by omega⟩, hpp⟩
      · exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8a1fe9c76856fba078a5ccf127d92c40e9f48c59/proofs/Green43.green_43.R2.H1.lean#L76-L89 (via LTS Wiki)
theorem four_pow_lt_of_primes (n : ℕ) (hn : 4 ≤ n) :
    4 ^ n < n * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) *
      (2 * n) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card) := by
  have h1 := Nat.four_pow_lt_mul_centralBinom n hn
  have h2 := centralBinom_le_mul_prod_primes n (by omega)
  have h3 : ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p
      ≤ (2 * n) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card := by
    apply Finset.prod_le_pow_card
    intro p hp
    exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
  calc 4 ^ n < n * Nat.centralBinom n := h1
    _ ≤ n * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) *
          ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p) := Nat.mul_le_mul_left _ h2
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8a1fe9c76856fba078a5ccf127d92c40e9f48c59/proofs/Green43.green_43.R2.H1.lean#L92-L118 (via LTS Wiki)
theorem card_residue_ge (p N : ℕ) (hp : 0 < p) (a : ℤ) :
    N / p ≤ ((Finset.Icc (1 : ℤ) N).filter (fun n => (p : ℤ) ∣ n - a)).card := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have key : ∀ k ∈ Finset.range (N / p),
      ((a - 1) % p + 1 + (k : ℤ) * p) ∈ (Finset.Icc (1 : ℤ) N).filter (fun n => (p : ℤ) ∣ n - a) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have h0 := Int.emod_nonneg (a - 1) hp'.ne'
    have h1 := Int.emod_lt_of_pos (a - 1) hp'
    have hk0 : (0 : ℤ) ≤ (k : ℤ) * p := by positivity
    have hkN : ((k : ℤ) + 1) * p ≤ N := by
      have : (k + 1) * p ≤ N := (Nat.mul_le_mul_right p hk).trans (Nat.div_mul_le_self N p)
      exact_mod_cast this
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by linarith, by nlinarith⟩, ?_⟩
    have e : (a - 1) % p + 1 + (k : ℤ) * p - a = (p : ℤ) * ((k : ℤ) - (a - 1) / p) := by
      have := Int.emod_add_mul_ediv (a - 1) p
      linarith
    rw [e]
    exact dvd_mul_right _ _
  have := Finset.card_le_card_of_injOn (fun k : ℕ => (a - 1) % p + 1 + (k : ℤ) * p) key
    (by
      intro k1 _ k2 _ h
      have h' : (k1 : ℤ) * p = (k2 : ℤ) * p := by simpa using h
      have := mul_right_cancel₀ hp'.ne' h'
      exact_mod_cast this)
  simpa using this

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8a1fe9c76856fba078a5ccf127d92c40e9f48c59/proofs/Green43.green_43.R2.H1.lean#L121-L178 (via LTS Wiki)
theorem prime_count_real (m c : ℕ) (hm : 7400000 ≤ m)
    (h : 4 ^ m < m * ((2 * m) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3) * (2 * m) ^ c)) :
    (m : ℝ) ≤ 5 * c * Real.log (2 * m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h2m : (0 : ℝ) < 2 * m := by positivity
  have hR : ((4 : ℝ) ^ m) < m * ((2 * m) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3) * (2 * m) ^ c) := by
    exact_mod_cast h
  have hlog := Real.log_lt_log (by positivity) hR
  rw [Real.log_mul hm0.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_pow] at hlog
  set L := Real.log (2 * m) with hL
  set t := (2 * (m : ℝ)) ^ ((1 : ℝ) / 4) with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg h2m.le _
  have ht4 : t ^ 4 = 2 * m := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul h2m.le]; norm_num
  have hLt : L ≤ 4 * t := by
    have := Real.log_le_rpow_div h2m.le (by norm_num : (0 : ℝ) < 1 / 4)
    rw [hL, ht]; linarith
  have hmR : (7400000 : ℝ) ≤ m := by exact_mod_cast hm
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hlogm : Real.log m ≤ L := Real.log_le_log hm0 (by linarith)
  have hsq : ((Nat.sqrt (2 * m) : ℕ) : ℝ) ≤ t ^ 2 := by
    have h1 : ((Nat.sqrt (2 * m) : ℕ) : ℝ) ≤ Real.sqrt ((2 * m : ℕ) : ℝ) := Real.nat_sqrt_le_real_sqrt
    have h2 : Real.sqrt ((2 * m : ℕ) : ℝ) = t ^ 2 := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
      push_cast
      nlinarith
    linarith
  have hdiv : (((2 * m / 3 : ℕ)) : ℝ) ≤ 2 * m / 3 := by
    have : ((2 * m / 3 : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) / 3 := Nat.cast_div_le
    push_cast at this; linarith
  have hlog4 : (1.38 : ℝ) < Real.log 4 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]; have := Real.log_two_gt_d9; linarith
  have hlog4pos : 0 < Real.log 4 := by linarith
  have ht62 : 62 ≤ t := by
    by_contra hlt
    rw [not_le] at hlt
    have : t ^ 4 < 62 ^ 4 := by gcongr
    have hm' : (7400000 : ℝ) ≤ m := by exact_mod_cast hm
    rw [ht4] at this; norm_num at this; linarith
  -- combine
  have hA : (m : ℝ) * Real.log 4 < Real.log m + (t ^ 2 * L + (2 * m / 3) * Real.log 4 + c * L) := by
    have a1 : ((Nat.sqrt (2 * m) : ℕ) : ℝ) * L ≤ t ^ 2 * L := mul_le_mul_of_nonneg_right hsq hL0
    have a2 : (((2 * m / 3 : ℕ)) : ℝ) * Real.log 4 ≤ (2 * m / 3) * Real.log 4 :=
      mul_le_mul_of_nonneg_right hdiv hlog4pos.le
    linarith
  have hB : t ^ 2 * L ≤ 4 * t ^ 3 := by nlinarith [sq_nonneg t]
  have hC : 4 * t + 4 * t ^ 3 ≤ 0.13 * t ^ 4 := by nlinarith [sq_nonneg t, mul_nonneg ht0 ht0, pow_nonneg ht0 3]
  have hcL : (m : ℝ) / 5 ≤ c * L := by
    have : (m : ℝ) * Real.log 4 / 3 - (4 * t + 4 * t ^ 3) < c * L := by nlinarith
    have h46 : (m : ℝ) * 1.38 / 3 ≤ (m : ℝ) * Real.log 4 / 3 := by nlinarith
    rw [ht4] at hC
    linarith
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8a1fe9c76856fba078a5ccf127d92c40e9f48c59/proofs/Green43.green_43.R2.H1.lean#L181-L285 (via LTS Wiki)
open Filter in
theorem supply :
  ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ a : ℕ → ℤ,
    let x := (N : ℝ) ^ (0.51 : ℝ)
    let r := fun n : ℤ => ((Finset.range (N + 1)).filter fun p =>
      Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) < 2 * x ∧ (p : ℤ) ∣ (n - a p)).card
    (N : ℝ) ^ (1 - δ) ≤ ∑ n ∈ Finset.Icc (1 : ℤ) N, (r n : ℝ) := by
  intro δ hδ
  have T49 : Tendsto (fun N : ℕ => (N : ℝ) ^ (0.49 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have T51 : Tendsto (fun N : ℕ => (N : ℝ) ^ (0.51 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have E3 : ∀ᶠ N : ℕ in atTop, 20 * Real.log N ≤ (N : ℝ) ^ δ := by
    have h1 := (isLittleO_log_rpow_atTop hδ).def (by norm_num : (0 : ℝ) < 1 / 20)
    have h2 := tendsto_natCast_atTop_atTop.eventually h1
    filter_upwards [h2, eventually_ge_atTop 1] with N h hN
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    rw [Real.norm_of_nonneg (Real.log_nonneg hN'), Real.norm_of_nonneg (by positivity)] at h
    linarith
  filter_upwards [T51.eventually_ge_atTop 7400001, T49.eventually_ge_atTop 4, E3,
    eventually_ge_atTop 1] with N h51 h49 h3 hN1
  intro a x r
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hx0 : 0 < x := Real.rpow_pos_of_pos hN0 _
  have hxN : x * (N : ℝ) ^ (0.49 : ℝ) = N := by
    show (N : ℝ) ^ (0.51 : ℝ) * (N : ℝ) ^ (0.49 : ℝ) = N
    rw [← Real.rpow_add hN0]; norm_num
  have h4x : 4 * x ≤ N := by nlinarith
  set m := ⌊x⌋₊ with hmdef
  have hmx : (m : ℝ) ≤ x := Nat.floor_le hx0.le
  have hxm : x < m + 1 := Nat.lt_floor_add_one x
  have hx51 : (7400001 : ℝ) ≤ x := h51
  have hm : 7400000 ≤ m := Nat.le_floor (by push_cast; linarith)
  have hmR : (7400000 : ℝ) ≤ m := by exact_mod_cast hm
  set P := (Finset.Ioc m (2 * m)).filter Nat.Prime with hP
  set c := P.card with hcdef
  have hc : (m : ℝ) ≤ 5 * c * Real.log (2 * m) :=
    prime_count_real m c hm (four_pow_lt_of_primes m (by omega))
  -- discrete part
  have hr : ∀ n : ℤ, (P.filter (fun p : ℕ => (p : ℤ) ∣ n - a p)).card ≤ r n := by
    intro n
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hpP, hdvd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpI, hpp⟩ := Finset.mem_filter.mp hpP
    obtain ⟨hp1, hp2⟩ := Finset.mem_Ioc.mp hpI
    have hp1R : (m : ℝ) + 1 ≤ p := by exact_mod_cast hp1
    have hne : p ≠ 2 * m := by
      rintro rfl
      have := (Nat.prime_mul_iff.mp hpp)
      rcases this with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    have hp2R : (p : ℝ) + 1 ≤ 2 * m := by
      have : p + 1 ≤ 2 * m := by omega
      exact_mod_cast this
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hpp, by linarith, by linarith, hdvd⟩
    have : (p : ℝ) < (N : ℝ) + 1 := by linarith
    exact_mod_cast this
  have hswap : ∑ n ∈ Finset.Icc (1 : ℤ) N, (P.filter (fun p : ℕ => (p : ℤ) ∣ n - a p)).card
      = ∑ p ∈ P, ((Finset.Icc (1 : ℤ) N).filter (fun n => (p : ℤ) ∣ n - a p)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hlow : c * (N / (2 * m)) ≤ ∑ n ∈ Finset.Icc (1 : ℤ) N, r n := by
    calc c * (N / (2 * m)) = ∑ _p ∈ P, N / (2 * m) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ p ∈ P, ((Finset.Icc (1 : ℤ) N).filter (fun n => (p : ℤ) ∣ n - a p)).card := by
          apply Finset.sum_le_sum
          intro p hp
          obtain ⟨hpI, hpp⟩ := Finset.mem_filter.mp hp
          obtain ⟨hp1, hp2⟩ := Finset.mem_Ioc.mp hpI
          exact (Nat.div_le_div_left hp2 hpp.pos).trans (card_residue_ge p N hpp.pos (a p))
      _ = ∑ n ∈ Finset.Icc (1 : ℤ) N, (P.filter (fun p : ℕ => (p : ℤ) ∣ n - a p)).card := hswap.symm
      _ ≤ ∑ n ∈ Finset.Icc (1 : ℤ) N, r n := Finset.sum_le_sum fun n _ => hr n
  -- real part
  have hcast : ((c * (N / (2 * m)) : ℕ) : ℝ) ≤ ∑ n ∈ Finset.Icc (1 : ℤ) N, (r n : ℝ) := by
    have : ((c * (N / (2 * m)) : ℕ) : ℝ) ≤ ((∑ n ∈ Finset.Icc (1 : ℤ) N, r n : ℕ) : ℝ) := by
      exact_mod_cast hlow
    rwa [Nat.cast_sum] at this
  refine le_trans ?_ hcast
  set q := N / (2 * m) with hq
  have hm0 : (0 : ℝ) < m := by linarith
  set L := Real.log (2 * m) with hL
  have hLpos : 0 < L := Real.log_pos (by linarith)
  have hLN : L ≤ Real.log N := Real.log_le_log (by positivity) (by linarith)
  have hqlow : (N : ℝ) / (2 * m) - 1 < q := by
    have h := Nat.lt_div_mul_add (a := N) (b := 2 * m) (by omega)
    have h' : (N : ℝ) < (q : ℝ) * (2 * m) + 2 * m := by exact_mod_cast h
    rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
    linarith
  have hq4 : (N : ℝ) / (4 * m) ≤ q := by
    have hu : 1 ≤ (N : ℝ) / (4 * m) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have e : (N : ℝ) / (2 * m) = 2 * ((N : ℝ) / (4 * m)) := by
      field_simp
      ring
    linarith
  have hcq : (N : ℝ) ≤ 20 * L * (c * q) := by
    have h1 : (N : ℝ) / (4 * m) * (20 * L * c) ≤ 20 * L * (c * q) := by
      have : 0 ≤ 20 * L * c := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hq4 this]
    have h2 : (N : ℝ) ≤ (N : ℝ) / (4 * m) * (20 * L * c) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have hpow : (N : ℝ) ^ (1 - δ) = N / (N : ℝ) ^ δ := by
    rw [Real.rpow_sub hN0, Real.rpow_one]
  have hNd : 0 < (N : ℝ) ^ δ := Real.rpow_pos_of_pos hN0 _
  rw [hpow, div_le_iff₀ hNd]
  push_cast
  have hcq0 : (0 : ℝ) ≤ c * q := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (show 20 * L ≤ (N : ℝ) ^ δ by linarith) hcq0]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8a1fe9c76856fba078a5ccf127d92c40e9f48c59/proofs/Green43.green_43.R1.H1.lean#L14-L17 (via LTS Wiki)
theorem key_pow (N : ℕ) : ((N : ℝ) ^ (0.51 : ℝ)) ^ (100 : ℕ) = (N : ℝ) ^ (51 : ℕ) := by
  rw [← Real.rpow_natCast ((N : ℝ) ^ (0.51 : ℝ)) 100, ← Real.rpow_mul (Nat.cast_nonneg N),
    ← Real.rpow_natCast (N : ℝ) 51]
  norm_num

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8a1fe9c76856fba078a5ccf127d92c40e9f48c59/proofs/Green43.green_43.R1.H1.lean#L19-L22 (via LTS Wiki)
theorem E1 (N p : ℕ) : (N : ℝ) ^ (0.51 : ℝ) ≤ (p : ℝ) ↔ N ^ 51 ≤ p ^ 100 := by
  have hx : (0 : ℝ) ≤ (N : ℝ) ^ (0.51 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  rw [← pow_le_pow_iff_left₀ hx (Nat.cast_nonneg p) (by norm_num : (100 : ℕ) ≠ 0), key_pow]
  norm_cast

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8a1fe9c76856fba078a5ccf127d92c40e9f48c59/proofs/Green43.green_43.R1.H1.lean#L24-L28 (via LTS Wiki)
theorem E2 (N p : ℕ) : (p : ℝ) < 2 * (N : ℝ) ^ (0.51 : ℝ) ↔ p ^ 100 < 2 ^ 100 * N ^ 51 := by
  have hx : (0 : ℝ) ≤ 2 * (N : ℝ) ^ (0.51 : ℝ) := by positivity
  rw [← pow_lt_pow_iff_left₀ (Nat.cast_nonneg p) hx (by norm_num : (100 : ℕ) ≠ 0), mul_pow,
    key_pow]
  norm_cast

end

section

/-- Distinct primes meeting at two points would have product strictly below N. -/
lemma unique_meeting {N p q : ℕ} {n m : ℤ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hmul : N ≤ p * q) (hn : n ∈ Icc (1 : ℤ) N) (hm : m ∈ Icc (1 : ℤ) N)
    (hdp : (p : ℤ) ∣ n - m) (hdq : (q : ℤ) ∣ n - m) : n = m := by
  have hd : p * q ∣ (n - m).natAbs :=
    ((Nat.coprime_primes hp hq).mpr hne).mul_dvd_of_dvd_of_dvd
      (Int.natCast_dvd.mp hdp) (Int.natCast_dvd.mp hdq)
  rw [mem_Icc] at hn hm
  by_contra h
  have := Nat.le_of_dvd (show 0 < (n - m).natAbs by omega) hd
  omega

lemma window_product {N p q : ℕ} (hN : 1 ≤ N)
    (hp : (N : ℝ) ^ (0.51 : ℝ) ≤ (p : ℝ))
    (hq : (N : ℝ) ^ (0.51 : ℝ) ≤ (q : ℝ)) : N ≤ p * q := by
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h : (N : ℝ) ≤ (p : ℝ) * q := by
    calc
      (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (N : ℝ) ^ ((0.51 : ℝ) + 0.51) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      _ ≤ (p : ℝ) * q := by
        rw [Real.rpow_add (by positivity)]
        exact mul_le_mul hp hq (by positivity) (by positivity)
  exact_mod_cast h

/-- Count ordered pairs by their unique meeting point. -/
theorem collision_bound {S : Finset ℤ} {P : Finset ℕ} {R : ℤ → Finset ℕ}
    (hsub : ∀ n ∈ S, R n ⊆ P)
    (huniq : ∀ n ∈ S, ∀ m ∈ S, ∀ p ∈ R n, ∀ q ∈ R n,
      p ≠ q → p ∈ R m → q ∈ R m → n = m) :
    ∑ n ∈ S, ((R n).card : ℝ) * ((R n).card - 1 : ℝ) ≤ (P.card : ℝ) ^ 2 := by
  have dis : (S : Set ℤ).PairwiseDisjoint fun n => (R n).offDiag := by
    intro n hn m hm hne
    apply disjoint_left.mpr
    rintro ⟨p, q⟩ hp hq
    obtain ⟨hnp, hnq, hpq⟩ := mem_offDiag.mp hp
    obtain ⟨hmp, hmq, _⟩ := mem_offDiag.mp hq
    exact hne (huniq n hn m hm p hnp q hnq hpq hmp hmq)
  have hbound : ∑ n ∈ S, (R n).offDiag.card ≤ P.card ^ 2 := by
    rw [← card_biUnion dis, sq, ← card_product]
    apply card_le_card
    intro t ht
    obtain ⟨n, hn, ht⟩ := mem_biUnion.mp ht
    obtain ⟨h1, h2, _⟩ := mem_offDiag.mp ht
    exact mem_product.mpr ⟨hsub n hn h1, hsub n hn h2⟩
  have he (n : ℤ) : ((R n).card : ℝ) * ((R n).card - 1 : ℝ) =
      ((R n).offDiag.card : ℝ) := by
    rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
    ring
  simp_rw [he]
  exact_mod_cast hbound

lemma window_size {N : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ (p : ℝ) < 2 * (N : ℝ) ^ (0.51 : ℝ)) :
    (P.card : ℝ) ^ 2 ≤ 4 * (N : ℝ) ^ (1.02 : ℝ) := by
  let x := (N : ℝ) ^ (0.51 : ℝ)
  have hx : 0 ≤ x := by unfold x; positivity
  have hs : P ⊆ Icc 1 ⌊2 * x⌋₊ := by
    intro p hp
    exact mem_Icc.mpr ⟨(hP p hp).1.pos, Nat.le_floor (hP p hp).2.le⟩
  have hc : P.card ≤ ⌊2 * x⌋₊ := by
    simpa [Nat.card_Icc] using card_le_card hs
  have hc' : (P.card : ℝ) ≤ 2 * x :=
    (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
  calc
    (P.card : ℝ) ^ 2 ≤ (2 * x) ^ 2 := by gcongr
    _ = 4 * (N : ℝ) ^ (1.02 : ℝ) := by
      rw [show (1.02 : ℝ) = 0.51 + 0.51 by norm_num,
        Real.rpow_add_of_nonneg (Nat.cast_nonneg N) (by norm_num) (by norm_num)]
      unfold x
      ring

end

section

/-- Uniform control of all ordered pairs, including points hit by every prime.
The support uses a finite prime range and embeds into the target union. -/
theorem finite_estimates (N : ℕ) (hN : 1 ≤ N) (a : ℕ → ℤ) :
    let x := (N : ℝ) ^ (0.51 : ℝ)
    let r := fun n : ℤ => (((range (N + 1)).filter fun p =>
      Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) < 2 * x ∧ (p : ℤ) ∣ (n - a p)).card : ℝ)
    let S := Icc (1 : ℤ) N
    (∑ n ∈ S, r n * (r n - 1)) ≤ 4 * (N : ℝ) ^ (1.02 : ℝ) ∧
      (S.filter fun n => 0 < r n).card ≤
        ((Icc (1 : ℤ) (N : ℤ)).filter fun n => ∃ p, Nat.Prime p ∧
      N ^ 51 ≤ p ^ 100 ∧ p ^ 100 < 2 ^ 100 * N ^ 51 ∧ (p : ℤ) ∣ (n - a p)).card := by
  intro x r S
  let P := (range (N + 1)).filter fun p =>
    Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) < 2 * x
  let R := fun n : ℤ => (range (N + 1)).filter fun p =>
    Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) < 2 * x ∧ (p : ℤ) ∣ (n - a p)
  have hsub : ∀ n ∈ S, R n ⊆ P := by
    intro n _ p hp
    obtain ⟨h, hp, h1, h2, _⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨h, hp, h1, h2⟩
  constructor
  · refine le_trans (collision_bound hsub ?_) (window_size ?_)
    · intro n hn m hm p hp q hq hne hp' hq'
      obtain ⟨_, hpp, hpl, _, hpd⟩ := mem_filter.mp hp
      obtain ⟨_, hqp, hql, _, hqd⟩ := mem_filter.mp hq
      have hd := dvd_sub hpd (mem_filter.mp hp').2.2.2.2
      have he := dvd_sub hqd (mem_filter.mp hq').2.2.2.2
      simp only [sub_sub_sub_cancel_right] at hd he
      exact unique_meeting hpp hqp hne (window_product hN hpl hql) hn hm hd he
    · intro p hp
      obtain ⟨_, hpp, _, hpu⟩ := mem_filter.mp hp
      exact ⟨hpp, hpu⟩
  · apply card_le_card
    intro n hn
    obtain ⟨hn, hr⟩ := mem_filter.mp hn
    have hne : 0 < (R n).card := Nat.cast_pos.mp (show (0 : ℝ) < (R n).card from hr)
    obtain ⟨p, hp⟩ := card_pos.mp hne
    obtain ⟨_, hpp, h1, h2, hd⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hn, p, hpp, (E1 N p).mp h1, (E2 N p).mp h2, hd⟩

end

section

/-- Four ranges for the multiplicity. Above twice H the global pair count
pays for the entire mass. Above twice T and up to B only local pairs
are charged. For B < r ≤ 2H the incidence mass is charged directly.
Taking B = 2T = 2H removes both intermediate terms. -/
lemma trim_mass {S : Finset ℤ} (r : ℤ → ℝ) (hr : ∀ n, 0 ≤ r n)
    (hgap : ∀ n, r n = 0 ∨ 1 ≤ r n) {T B H : ℝ} (ht : 1 ≤ T) (hh : 1 ≤ H) :
    (∑ n ∈ S, r n) ≤ 2 * T * ((S.filter fun n => 0 < r n).card : ℝ) +
      (∑ n ∈ S.filter (fun n => 2 * T < r n ∧ r n ≤ B), r n * (r n - 1)) / T +
      (∑ n ∈ S.filter (fun n => B < r n ∧ r n ≤ 2 * H), r n) +
      (∑ n ∈ S, r n * (r n - 1)) / H := by
  have ht0 : 0 < T := by linarith
  have hh0 : 0 < H := by linarith
  rw [show 2 * T * ((S.filter fun n => 0 < r n).card : ℝ) =
    ∑ _n ∈ S.filter (fun n => 0 < r n), 2 * T by simp [mul_comm]]
  simp only [sum_filter, Finset.sum_div, ← sum_add_distrib]
  apply sum_le_sum
  intro n _
  have hp := hr n
  have ep : 0 ≤ r n * (r n - 1) := by
    rcases hgap n with hn | hn
    · simp [hn]
    · exact mul_nonneg hp (sub_nonneg.mpr hn)
  have nonnegT := div_nonneg ep ht0.le
  have nonnegH := div_nonneg ep hh0.le
  by_cases h : r n ≤ 2 * T
  · split_ifs <;> (try rw [zero_div]) <;> linarith
  by_cases hb : r n ≤ B
  · have hcost : r n ≤ r n * (r n - 1) / T := by
      rw [le_div_iff₀ ht0]
      exact mul_le_mul_of_nonneg_left (by linarith) hp
    rw [if_pos (And.intro (lt_of_not_ge h) hb)]
    split_ifs <;> linarith
  by_cases hu : r n ≤ 2 * H
  · rw [if_pos (And.intro (lt_of_not_ge hb) hu)]
    split_ifs <;> (try rw [zero_div]) <;> linarith
  have hcost : r n ≤ r n * (r n - 1) / H := by
    rw [le_div_iff₀ hh0]
    exact mul_le_mul_of_nonneg_left (by linarith) hp
  split_ifs <;> (try rw [zero_div]) <;> linarith

end

section

lemma compare_masses {x δ t D E F C : ℝ} (hx : 1 ≤ x) (h : 8 ≤ x ^ δ)
    (hE : E ≤ x ^ (1 - 2 * δ + t)) (hF : F ≤ x ^ (1 - 2 * δ))
    (hC : C ≤ 4 * x ^ (1.02 : ℝ))
    (hm : x ^ (1 - δ) ≤ 2 * x ^ t * D + E / x ^ t + F + C / x ^ (0.02 + 2 * δ)) :
    x ^ (1 - 2 * δ - t) ≤ D := by
  have hx0 : 0 < x := by linarith
  have ht : 0 < x ^ t := Real.rpow_pos_of_pos hx0 _
  have h1 : E / x ^ t ≤ x ^ (1 - 2 * δ) := by
    rw [div_le_iff₀ ht, ← Real.rpow_add hx0]
    exact hE
  have h2 : C / x ^ (0.02 + 2 * δ) ≤ 4 * x ^ (1 - 2 * δ) := by
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hx0 _), mul_assoc, ← Real.rpow_add hx0,
      show 1 - 2 * δ + (0.02 + 2 * δ) = (1.02 : ℝ) by ring]
    exact hC
  have h3 : 8 * x ^ (1 - 2 * δ) ≤ x ^ (1 - δ) := by
    have hh := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hx0.le (1 - 2 * δ))
    rwa [← Real.rpow_add hx0, show δ + (1 - 2 * δ) = 1 - δ by ring] at hh
  rw [Real.rpow_sub hx0, div_le_iff₀ ht]
  linarith only [hm, h1, h2, h3, hF]

/-- Return to the integer formulation without taking a root or rounding. -/
lemma integer_bound {N C k : ℕ} {b : ℝ} (hN : 1 ≤ N) (hk : 1 ≤ k)
    (hb : (k : ℝ) - 1 ≤ b * k) (hc : (N : ℝ) ^ b ≤ C) : N ^ (k - 1) ≤ C ^ k := by
  have h : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hk' : ((k - 1 : ℕ) : ℝ) ≤ b * k := by
    rw [Nat.cast_sub hk, Nat.cast_one]
    exact hb
  have hreal : (N : ℝ) ^ (k - 1) ≤ (C : ℝ) ^ k := by
    calc
      (N : ℝ) ^ (k - 1) = (N : ℝ) ^ ((k - 1 : ℕ) : ℝ) :=
        (Real.rpow_natCast _ _).symm
      _ ≤ (N : ℝ) ^ (b * (k : ℝ)) := Real.rpow_le_rpow_of_exponent_le h hk'
      _ = ((N : ℝ) ^ b) ^ k := Real.rpow_mul_natCast (by positivity) _ _
      _ ≤ (C : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hc _
  exact_mod_cast hreal

end

/-- A reduction valid at any positive loss δ and any lower multiplicity
threshold N^t. Only two sums on intermediate ranges need to be bounded. -/
theorem truncate_bound (δ t : ℝ) (hd : 0 < δ) (ht : 0 ≤ t) :
    ∀ᶠ N : ℕ in atTop, ∀ a : ℕ → ℤ,
    let x := (N : ℝ) ^ (0.51 : ℝ)
    let r := fun n : ℤ => (((range (N + 1)).filter fun p =>
      Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) < 2 * x ∧ (p : ℤ) ∣ (n - a p)).card : ℝ)
    let S := Icc (1 : ℤ) N
    ∀ B : ℝ,
    (∑ n ∈ S.filter (fun n => 2 * (N : ℝ) ^ t < r n ∧ r n ≤ B),
        r n * (r n - 1)) ≤ (N : ℝ) ^ (1 - 2 * δ + t) →
    (∑ n ∈ S.filter (fun n => B < r n ∧ r n ≤ 2 * (N : ℝ) ^ (0.02 + 2 * δ)),
        r n) ≤ (N : ℝ) ^ (1 - 2 * δ) →
    (N : ℝ) ^ (1 - 2 * δ - t) ≤ (((Icc (1 : ℤ) (N : ℤ)).filter fun n => ∃ p, Nat.Prime p ∧
      N ^ 51 ≤ p ^ 100 ∧ p ^ 100 < 2 ^ 100 * N ^ 51 ∧ (p : ℤ) ∣ (n - a p)).card : ℝ) := by
  have hlim : Tendsto (fun N : ℕ => (N : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop
  filter_upwards [supply δ hd, hlim.eventually_ge_atTop 8, eventually_ge_atTop 1]
    with N hm h8 hN
  intro a x r S B he hf
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have ht1 : 1 ≤ (N : ℝ) ^ t := Real.one_le_rpow h1 ht
  have hh : 1 ≤ (N : ℝ) ^ (0.02 + 2 * δ) := Real.one_le_rpow h1 (by linarith)
  have hnonneg : ∀ n, 0 ≤ r n := by intro n; unfold r; positivity
  have hint : ∀ n, r n = 0 ∨ 1 ≤ r n := by
    intro n
    unfold r
    norm_cast
    omega
  obtain ⟨hc, hsub⟩ := finite_estimates N hN a
  have hmass : (N : ℝ) ^ (1 - δ) ≤ ∑ n ∈ S, r n := hm a
  have hbound := hmass.trans (trim_mass (S := S) (B := B) r hnonneg hint ht1 hh)
  have hsmall := compare_masses h1 h8 he hf hc hbound
  exact hsmall.trans (Nat.cast_le.mpr hsub)

/-- Unconditional estimate for the exact 0.51 window and all choices
of residues. No bound on either intermediate sum is assumed. -/
theorem classical_exponent (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a : ℕ → ℤ,
      (N : ℝ) ^ (0.98 - ε) ≤ (((Icc (1 : ℤ) (N : ℤ)).filter fun n => ∃ p, Nat.Prime p ∧
      N ^ 51 ≤ p ^ 100 ∧ p ^ 100 < 2 ^ 100 * N ^ 51 ∧ (p : ℤ) ∣ (n - a p)).card : ℝ) := by
  let δ := ε / 4
  have hd : 0 < δ := by unfold δ; positivity
  let t := (0.02 : ℝ) + 2 * δ
  have ht : 0 ≤ t := by unfold t; positivity
  filter_upwards [truncate_bound δ t hd ht] with N h
  intro a
  rw [show (0.98 : ℝ) - ε = 1 - 2 * δ - t by unfold t δ; ring]
  have empty_band (x y : ℝ) : (x < y ∧ y ≤ x) ↔ False :=
    iff_false_intro fun hy => (not_lt_of_ge hy.2) hy.1
  apply h a (2 * (N : ℝ) ^ t) <;>
    simp only [t, empty_band, filter_false, sum_empty] <;> positivity

/-- In particular, the first forty-nine cases of the assigned step follow. -/
theorem through_forty_nine (k : ℕ) (hk : 0 < k) (hk' : k ≤ 49) :
    ∀ᶠ N : ℕ in atTop, ∀ a : ℕ → ℤ, N ^ (k - 1) ≤ ((Icc (1 : ℤ) (N : ℤ)).filter fun n => ∃ p, Nat.Prime p ∧
      N ^ 51 ≤ p ^ 100 ∧ p ^ 100 < 2 ^ 100 * N ^ 51 ∧ (p : ℤ) ∣ (n - a p)).card ^ k := by
  filter_upwards [classical_exponent 0.0004 (by norm_num), eventually_ge_atTop 1]
    with N h hN
  intro a
  have h49 : (k : ℝ) ≤ 49 := by exact_mod_cast hk'
  exact integer_bound (b := 0.98 - 0.0004) hN hk (by linarith) (h a)

theorem main : H1 → H2 → OMA.R_Green43_green_43_R1_H2_R1.H1 := by
  intro h1 h2 k hk hk'
  by_cases hsmall : k ≤ 49
  · exact through_forty_nine k hk hsmall
  filter_upwards [h1, h2, truncate_bound 0.0001 0.003 (by norm_num) (by norm_num),
    eventually_ge_atTop 1] with N he hf h hN
  intro a
  have hb : (k : ℝ) ≤ 300 := by exact_mod_cast hk'
  apply integer_bound (b := 1 - 2 * 0.0001 - 0.003) hN hk (by linarith)
  apply h a ((N : ℝ) ^ (0.01 : ℝ))
  · rw [show (1 : ℝ) - 2 * 0.0001 + 0.003 = 1.0028 by norm_num]
    exact he a
  · rw [show (1 : ℝ) - 2 * 0.0001 = 0.9998 by norm_num,
      show (0.02 : ℝ) + 2 * 0.0001 = 0.0202 by norm_num]
    exact hf a

end OMA.R_Green43_green_43_R1_H2_R1_H1_R1
