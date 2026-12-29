import FormalConjectures.ErdosProblems.«470»

/-
# 每个充分大的区间 (4 · 8^k, 24 · 8^k) 都含有原始怪数

将 Hiphex 的素数估计与 Msninmx 的约数分解直接结合。
从补集得到的两个系数不需要上界，因此不需要分类讨论素数间距。
下列文件来自 Left to Solve，按 Apache-2.0 许可改写。
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f07a4d4bd7eef99767b3e3f0d3f0803cbd3085f4/proofs/Erdos470.erdos_470.parts.ii.R3.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f07a4d4bd7eef99767b3e3f0d3f0803cbd3085f4/reductions/Erdos470.erdos_470.parts.ii.R3.H2.R3.H2.R2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f07a4d4bd7eef99767b3e3f0d3f0803cbd3085f4/reductions/Erdos470.erdos_470.parts.ii.R3.H2.R3.H2.R2.H1.R1.lean

-- The divisor-sum and proper-divisor bounds adapt the R2.H1 proof by ivillar.
-- The subset decomposition comes from biondadave’s proof of the conditional prime-gap variant.
open Finset

namespace OMA.R_Erdos470_erdos_470_parts_ii_R4

section DivisorSums

theorem sig_mul {m n : ℕ} (h : m.Coprime n) :
    (∑ i ∈ (m * n).divisors, i) = (∑ i ∈ m.divisors, i) * ∑ i ∈ n.divisors, i := by
  simp only [← ArithmeticFunction.sigma_one_apply]
  exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

theorem sig_prime {p : ℕ} (hp : p.Prime) : (∑ i ∈ p.divisors, i) = p + 1 := by
  rw [hp.sum_divisors]

theorem sig_two_pow (i : ℕ) : (∑ x ∈ (2 ^ i).divisors, x) + 1 = 2 ^ (i + 1) := by
  rw [Nat.sum_divisors_prime_pow Nat.prime_two]
  induction i with
  | zero => simp
  | succ j ih => rw [sum_range_succ, pow_succ 2 (j + 1)]; omega

theorem cop_two_pow {p : ℕ} (hp : p.Prime) (h2 : 2 < p) (i : ℕ) : (2 ^ i).Coprime p :=
  Nat.Coprime.pow_left i ((Nat.coprime_primes Nat.prime_two hp).2 (by omega))

theorem aux (s M K p q : ℕ) (hs : s + 1 = M) (hM : M ≤ K) (hp : 2 * K < p) (hq : 2 * K < q) :
    s * (p + 1) * (q + 1) ≤ M * p * q := by
  subst hs
  have h1 : 2 * K + 1 ≤ p := hp
  have h2 : 2 * K + 1 ≤ q := hq
  zify at *
  have e1 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)
  have e2 := mul_le_mul_of_nonneg_right hM (show (0 : ℤ) ≤ p + q + 1 by positivity)
  nlinarith

theorem not_weird_of {d : ℕ} (h : 2 * d ≥ ∑ x ∈ d.divisors, x) : ¬ d.Weird := by
  rintro ⟨ha, -⟩
  rw [Nat.abundant_iff_sum_divisors] at ha
  omega

-- A set of divisors of 2^k * p * q sums to A0 + p * B + q * C, where A0 is a
-- sum of distinct divisors of 2^k.
lemma decomp (k p q : ℕ) (hp : p.Prime) (hq : q.Prime) (t : Finset ℕ)
    (ht : t ⊆ (2 ^ k * p * q).divisors) :
    ∃ A0 B C : ℕ, ∑ d ∈ t, d = A0 + p * B + q * C ∧ A0 + 1 ≤ 2 ^ (k + 1) := by
  have e1 : ∑ d ∈ t.filter (fun d => p ∣ d), d = p * ∑ d ∈ t.filter (fun d => p ∣ d), d / p := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.mem_filter] at hd
    exact (Nat.mul_div_cancel' hd.2).symm
  have e2 : ∑ d ∈ (t.filter (fun d => ¬ p ∣ d)).filter (fun d => q ∣ d), d =
      q * ∑ d ∈ (t.filter (fun d => ¬ p ∣ d)).filter (fun d => q ∣ d), d / q := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.mem_filter] at hd
    exact (Nat.mul_div_cancel' hd.2).symm
  have hsub : (t.filter (fun d => ¬ p ∣ d)).filter (fun d => ¬ q ∣ d) ⊆ (2 ^ k).divisors := by
    intro d hd
    simp only [Finset.mem_filter] at hd
    obtain ⟨⟨hdt, hnp⟩, hnq⟩ := hd
    have hdn := Nat.dvd_of_mem_divisors (ht hdt)
    have hcp : Nat.Coprime d p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnp).symm
    have hcq : Nat.Coprime d q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hnq).symm
    have h1 : d ∣ 2 ^ k * p := Nat.Coprime.dvd_of_dvd_mul_right hcq hdn
    have h2 : d ∣ 2 ^ k := Nat.Coprime.dvd_of_dvd_mul_right hcp h1
    exact Nat.mem_divisors.mpr ⟨h2, by positivity⟩
  refine ⟨∑ d ∈ (t.filter (fun d => ¬ p ∣ d)).filter (fun d => ¬ q ∣ d), d,
    ∑ d ∈ t.filter (fun d => p ∣ d), d / p,
    ∑ d ∈ (t.filter (fun d => ¬ p ∣ d)).filter (fun d => q ∣ d), d / q, ?_, ?_⟩
  · rw [← Finset.sum_filter_add_sum_filter_not t (fun d => p ∣ d),
      ← Finset.sum_filter_add_sum_filter_not (t.filter (fun d => ¬ p ∣ d)) (fun d => q ∣ d),
      e1, e2]
    ring
  · calc ∑ d ∈ (t.filter (fun d => ¬ p ∣ d)).filter (fun d => ¬ q ∣ d), d + 1
        ≤ ∑ d ∈ (2 ^ k).divisors, d + 1 :=
          Nat.add_le_add_right (Finset.sum_le_sum_of_subset hsub) 1
      _ = 2 ^ (k + 1) := sig_two_pow k

/-- 只限制纯二次幂项的系数即可排除补集表示。 -/
theorem primitive_of_excess (k p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hNp : 2 ^ (k + 1) < p) (hpq' : p < q)
    (hAB : 2 ^ (k + 1) * p * q < (2 ^ (k + 1) - 1) * (p + 1) * (q + 1))
    (hblock : ∀ a b c : ℕ, a < 2 ^ (k + 1) →
      (2 ^ (k + 1) - 1) * (p + 1) * (q + 1) - 2 ^ (k + 1) * p * q ≠ a + b*p + c*q) :
    Erdos470.PrimitiveWeird (2 ^ k * p * q) := by
  have hpq := hpq'.ne
  have hNq := hNp.trans hpq'
  set N := 2 ^ (k + 1) with hN
  have hK : N = 2 * 2 ^ k := by rw [hN, pow_succ]; ring
  have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2p : 2 < p := by omega
  have h2q : 2 < q := by omega
  have cp : (2 ^ k).Coprime p := cop_two_pow hp h2p k
  have cq : (2 ^ k * p).Coprime q :=
    Nat.Coprime.mul_left (cop_two_pow hq h2q k) ((Nat.coprime_primes hp hq).2 hpq)
  have s2k := sig_two_pow k
  -- sigma of n
  have hsig : (∑ i ∈ (2 ^ k * p * q).divisors, i) = (N - 1) * (p + 1) * (q + 1) := by
    rw [sig_mul cq, sig_mul cp, sig_prime hp, sig_prime hq]
    have : (∑ x ∈ (2 ^ k).divisors, x) = N - 1 := by omega
    rw [this]
  have hB : N * p * q = 2 * (2 ^ k * p * q) := by rw [hK]; ring
  set A := (N - 1) * (p + 1) * (q + 1) with hA
  set n := 2 ^ k * p * q with hn
  have hpd : (∑ i ∈ n.properDivisors, i) + n = A := by
    rw [← hsig, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- abundant
    rw [Nat.abundant_iff_sum_divisors, hsig]
    omega
  · -- not pseudoperfect
    rintro ⟨-, s, hs, hsum⟩
    set T := n.properDivisors \ s with hT
    have hTs : (∑ i ∈ T, i) + n + n = A := by
      rw [← hpd, ← Finset.sum_sdiff hs, hsum]
    have hsub : T ⊆ n.divisors := fun _ hd =>
      Nat.properDivisors_subset_divisors (Finset.sdiff_subset hd)
    obtain ⟨a, b, c, habc, ha⟩ := decomp k p q hp hq T hsub
    apply hblock a b c (by omega)
    rw [mul_comm b p, mul_comm c q]
    omega
  · -- proper divisors are not weird
    intro d hd
    rw [Nat.mem_properDivisors] at hd
    obtain ⟨hdn, hdlt⟩ := hd
    obtain ⟨y, z, hy, hz, rfl⟩ := dvd_mul.1 hdn
    obtain ⟨u, v, hu, hv, rfl⟩ := dvd_mul.1 hy
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hu
    have si := sig_two_pow i
    have hMi : 2 ^ (i + 1) ≤ N := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hM2 : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
    rcases (Nat.dvd_prime hp).1 hv with h1 | h1 <;> rcases (Nat.dvd_prime hq).1 hz with h2 | h2 <;>
      rw [h1, h2] at hdlt ⊢
    · apply not_weird_of
      simp only [mul_one]
      omega
    · apply not_weird_of
      rw [mul_one, sig_mul (cop_two_pow hq h2q i), sig_prime hq]
      set s := ∑ x ∈ (2 ^ i).divisors, x
      nlinarith
    · apply not_weird_of
      rw [mul_one, sig_mul (cop_two_pow hp h2p i), sig_prime hp]
      set s := ∑ x ∈ (2 ^ i).divisors, x
      nlinarith
    · apply not_weird_of
      have cpi : (2 ^ i * p).Coprime q :=
        Nat.Coprime.mul_left (cop_two_pow hq h2q i) ((Nat.coprime_primes hp hq).2 hpq)
      rw [sig_mul cpi, sig_mul (cop_two_pow hp h2p i), sig_prime hp, sig_prime hq]
      have hik : i < k := by
        rcases Nat.lt_or_ge i k with h | h
        · exact h
        · exfalso; have : i = k := by omega
          subst this; omega
      have hMk : 2 ^ (i + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := aux (∑ x ∈ (2 ^ i).divisors, x) (2 ^ (i + 1)) (2 ^ k) p q si hMk (by omega) (by omega)
      rw [hM2] at this
      linarith

end DivisorSums

open Filter Real
open scoped Classical

/-- 在任意固定的对数区间内，对所有子区间、周期权及多项式范围内的频率一致估计。 -/
def H1 : Prop :=
  let E := fun t : ℝ => Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (t:ℂ))
  ∀ (q : ℕ) (δ a b C t ε : ℝ), 0 < q → 0 < δ → δ ≤ a → a ≤ b → 0 < t → 0 < ε →
    ∀ᶠ X : ℕ in atTop, ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b →
    ∀ ξ : ℕ → ℂ, (∀ i, ‖ξ i‖ ≤ 1) → (∀ i j, i % q = j % q → ξ i = ξ j) →
    ∀ u : ℝ, t ≤ |u| → |u| ≤ (X:ℝ)^C →
    let r := fun n : ℕ => if ∀ p : ℕ, p.Prime → p ≤ ⌊(X:ℝ)^δ⌋₊ → ¬p ∣ n then (1:ℝ) else 0
    ‖∑ n ∈ Ioc ⌊(X:ℝ)^x⌋₊ ⌊(X:ℝ)^y⌋₊, (r n:ℂ)*ξ n*E (u*log (n:ℝ))/n‖ ≤ ε

/-- 从粗糙数的消去估计过渡到短区间内素数的二次相位检验。 -/
def H2 : Prop :=
  let E := fun t : ℝ => Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (t:ℂ))
  (∀ (q : ℕ) (δ a b C t ε : ℝ), 0 < q → 0 < δ → δ ≤ a → a ≤ b → 0 < t → 0 < ε →
    ∀ᶠ X : ℕ in atTop, ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b →
    ∀ ξ : ℕ → ℂ, (∀ i, ‖ξ i‖ ≤ 1) → (∀ i j, i % q = j % q → ξ i = ξ j) →
    ∀ u : ℝ, t ≤ |u| → |u| ≤ (X:ℝ)^C →
    let r := fun n : ℕ => if ∀ p : ℕ, p.Prime → p ≤ ⌊(X:ℝ)^δ⌋₊ → ¬p ∣ n then (1:ℝ) else 0
    ‖∑ n ∈ Ioc ⌊(X:ℝ)^x⌋₊ ⌊(X:ℝ)^y⌋₊, (r n:ℂ)*ξ n*E (u*log (n:ℝ))/n‖ ≤ ε) →
  ∀ (e T ε : ℝ), 0 < e → e ≤ 0.001 → 1 ≤ T → 0 < ε →
    ∀ (p : ℤ) (q : ℕ), 1 ≤ q → ∀ᶠ X : ℕ in atTop,
    ∀ (H u v : ℕ) (b : ℝ), (X:ℝ)^(0.665:ℝ) ≤ H → (H:ℝ) ≤ (X:ℝ)^((2:ℝ)/3-e) →
    X-4*H ≤ u → u ≤ v → v ≤ X+4*H → |b| ≤ T*H/X →
    let f := fun n : ℕ => if n ∈ Ioc u v then
      E ((p:ℝ)/q*((n:ℝ)-X)^2/(2*X)+b*((n:ℝ)-X))/H else 0
    let S := Ioc 0 (X^2)
    ‖(log (X:ℝ):ℂ)*(∑ n ∈ S with n.Prime, f n) - ∑ n ∈ S, f n‖ ≤ ε

/-- 对与二次相位相关性小的函数估计粗糙数乘积上的双线性和。 -/
def H3 : Prop :=
  let E := fun t : ℝ => Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (t:ℂ))
  ∀ (δ ε : ℝ) (K : ℕ), 0 < δ → δ ≤ 0.001 → (K:ℝ)*δ = 2 → 0 < ε →
    ∃ (e : ℝ) (T : ℕ), 0 < e ∧ e ≤ 0.001 ∧ 1 ≤ T ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (H : ℕ) (g : ℕ → ℝ) (L : ℝ),
    (X:ℝ)^((2:ℝ)/3-e) ≤ H → (H:ℝ) ≤ (X:ℝ)^((2:ℝ)/3-e/2) →
    let S := Icc (X-3*H) (X+3*H)
    3*H < X → (∀ x, g x ≠ 0 → x ∈ S) → (∀ x, |g x| ≤ 192) →
    (∀ x, |g (x+1)-g x| ≤ L) → L ≤ 10^8*(H:ℝ)/X →
    (∀ q : ℕ, 1 ≤ q → q ≤ T → ∀ p : ℤ, p.natAbs ≤ T →
      ∀ b : ℝ, |b| ≤ T*((3*H:ℕ):ℝ)/X →
      ‖∑ n ∈ S, (g n:ℂ)*(let y := (n:ℝ)-↑(X-3*H); E ((p:ℝ)/(2*q*X)*y^2+b*y))‖ ≤ ((3*H:ℕ):ℝ)/T) →
    let A := ((Icc 1 ⌊(X:ℝ)^(0.64:ℝ)⌋₊).filter
      (fun n => ∀ p : ℕ, p.Prime → p ≤ ⌊(X:ℝ)^δ⌋₊ → ¬p ∣ n)).filter (1 < ·)
    ∀ k < K, log (X:ℝ)*‖∑ v ∈ Fintype.piFinset (fun _ : Fin (k+1) => A),
      (g (∏ i, v i):ℂ)/H‖ ≤ ε

/-- 两种估计给出接近 2M 的一对素数，使盈余没有所需形式的表示。 -/
def H4 : Prop :=
  let E := fun t : ℝ => Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (t:ℂ))
  (∀ (e T ε : ℝ), 0 < e → e ≤ 0.001 → 1 ≤ T → 0 < ε →
    ∀ (p : ℤ) (q : ℕ), 1 ≤ q → ∀ᶠ X : ℕ in atTop,
    ∀ (H u v : ℕ) (b : ℝ), (X:ℝ)^(0.665:ℝ) ≤ H → (H:ℝ) ≤ (X:ℝ)^((2:ℝ)/3-e) →
    X-4*H ≤ u → u ≤ v → v ≤ X+4*H → |b| ≤ T*H/X →
    let f := fun n : ℕ => if n ∈ Ioc u v then
      E ((p:ℝ)/q*((n:ℝ)-X)^2/(2*X)+b*((n:ℝ)-X))/H else 0
    let S := Ioc 0 (X^2)
    ‖(log (X:ℝ):ℂ)*(∑ n ∈ S with n.Prime, f n) - ∑ n ∈ S, f n‖ ≤ ε) →
  (∀ (δ ε : ℝ) (K : ℕ), 0 < δ → δ ≤ 0.001 → (K:ℝ)*δ = 2 → 0 < ε →
    ∃ (e : ℝ) (T : ℕ), 0 < e ∧ e ≤ 0.001 ∧ 1 ≤ T ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (H : ℕ) (g : ℕ → ℝ) (L : ℝ),
    (X:ℝ)^((2:ℝ)/3-e) ≤ H → (H:ℝ) ≤ (X:ℝ)^((2:ℝ)/3-e/2) →
    let S := Icc (X-3*H) (X+3*H)
    3*H < X → (∀ x, g x ≠ 0 → x ∈ S) → (∀ x, |g x| ≤ 192) →
    (∀ x, |g (x+1)-g x| ≤ L) → L ≤ 10^8*(H:ℝ)/X →
    (∀ q : ℕ, 1 ≤ q → q ≤ T → ∀ p : ℤ, p.natAbs ≤ T →
      ∀ b : ℝ, |b| ≤ T*((3*H:ℕ):ℝ)/X →
      ‖∑ n ∈ S, (g n:ℂ)*(let y := (n:ℝ)-↑(X-3*H); E ((p:ℝ)/(2*q*X)*y^2+b*y))‖ ≤ ((3*H:ℕ):ℝ)/T) →
    let A := ((Icc 1 ⌊(X:ℝ)^(0.64:ℝ)⌋₊).filter
      (fun n => ∀ p : ℕ, p.Prime → p ≤ ⌊(X:ℝ)^δ⌋₊ → ¬p ∣ n)).filter (1 < ·)
    ∀ k < K, log (X:ℝ)*‖∑ v ∈ Fintype.piFinset (fun _ : Fin (k+1) => A),
      (g (∏ i, v i):ℂ)/H‖ ≤ ε) →
  ∀ᶠ M : ℕ in atTop, ∃ p q : ℕ,
    p.Prime ∧ q.Prime ∧ M < p ∧ p < q ∧ p < 2*M ∧ q < 3*M ∧
    M*p*q < (M-1)*(p+1)*(q+1) ∧
    ∀ a b c : ℕ, a < M → (M-1)*(p+1)*(q+1) - M*p*q ≠ a + b*p + c*q

/-- 对所有充分大的 k，在互不相交的区间中各构造一个原始怪数。 -/
theorem geometric_intervals (hc : H1) (ht : H2) (hb : H3) (hw : H4) :
    ∀ᶠ k : ℕ in atTop, ∃ n : ℕ, 4 * 8^k < n ∧ n < 24 * 8^k ∧ Erdos470.PrimitiveWeird n := by
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (hw (ht hc) hb)
  filter_upwards [eventually_ge_atTop Y] with k hk
  let M := 2 ^ (k+1)
  have hm : k+1 < M := Nat.lt_two_pow_self
  obtain ⟨p,q,hp,hq,hmp,hpq,hp',hq',hab,havoid⟩ := hY M (by omega)
  have hbase : 2^k * M * M = 4 * 8^k := by
    unfold M
    rw [pow_succ, show (8:ℕ) = 2^3 by norm_num, pow_right_comm 2 3 k]
    ring
  refine ⟨2^k*p*q, ?_, ?_, primitive_of_excess k p q hp hq hmp hpq hab havoid⟩
  · rw [← hbase]
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hmp (show 0 < 2^k by positivity))
      (hmp.trans hpq).le (by omega)
  · calc
      _ < 2^k*(2*M)*(3*M) := by
        exact Nat.mul_lt_mul_of_lt_of_le
          (Nat.mul_lt_mul_of_pos_left hp' (show 0 < 2^k by positivity)) hq'.le (hq.pos.trans hq')
      _ = 6*(2^k*M*M) := by ring
      _ = 24*8^k := by rw [hbase]; ring

theorem main : H1 → H2 → H3 → H4 → type_of% @Erdos470.erdos_470.parts.ii := by
  intro hc ht hb hw
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  obtain ⟨k, ⟨n, hn, -, hmem⟩, hk⟩ :=
    ((geometric_intervals hc ht hb hw).and (eventually_ge_atTop B)).exists
  have hpow : k < 8^k :=
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide) k)
  have hle : n ≤ B := hB hmem
  omega

end OMA.R_Erdos470_erdos_470_parts_ii_R4
