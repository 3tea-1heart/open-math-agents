import FormalConjectures.ErdosProblems.«291»
import Mathlib

/-!
调和数的约分、Kronecker 逼近与区间覆盖改编自 Cinna Davis 的
https://github.com/1337isnot1337/solved-conjectures/blob/main/lean/Conjectures/ShiuHarmonicDenominators.lean
https://itsdavis.com/solved-conjectures/results/shiu-harmonic-denominators/proof/
下文另证所需的倒对数频率结论。公开代码使用的 MIT 许可如下。

MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

namespace ShiuHarmonicDenominators
open Finset
noncomputable section

/- `PDiv p q`: the rational `q` lies in `p ℤ_(p)`. -/
def PDiv (p : ℕ) (q : ℚ) : Prop := ∃ a b : ℤ, ¬ (p : ℤ) ∣ b ∧ q = (p : ℚ) * a / b

lemma ne_zero_of_not_dvd {p : ℕ} {b : ℤ} (h : ¬ (p : ℤ) ∣ b) : (b : ℚ) ≠ 0 := by
  intro hb; apply h; rw [Int.cast_eq_zero.mp hb]; exact dvd_zero _

lemma PDiv.zero {p : ℕ} (hp : p.Prime) : PDiv p 0 :=
  ⟨0, 1, fun h => hp.not_dvd_one (by exact_mod_cast h), by simp⟩

lemma PDiv.add {p : ℕ} (hp : p.Prime) {q r : ℚ} (hq : PDiv p q) (hr : PDiv p r) :
    PDiv p (q + r) := by
  obtain ⟨a, b, hb, rfl⟩ := hq
  obtain ⟨c, d, hd, rfl⟩ := hr
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  refine ⟨a * d + c * b, b * d, fun h => (hpi.dvd_or_dvd h).elim hb hd, ?_⟩
  have := ne_zero_of_not_dvd hb
  have := ne_zero_of_not_dvd hd
  push_cast
  field_simp

lemma PDiv.sum {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, PDiv p (f i)) : PDiv p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PDiv.zero hp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (mem_insert_self a s)).add hp (ih fun i hi => h i (mem_insert_of_mem hi))

lemma PDiv.of_two_mul {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {q : ℚ} (h : PDiv p (2 * q)) :
    PDiv p q := by
  obtain ⟨a, b, hb, hq⟩ := h
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  refine ⟨a, 2 * b, fun h => (hpi.dvd_or_dvd h).elim ?_ hb, ?_⟩
  · intro h2
    have : p ∣ 2 := by exact_mod_cast h2
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  · have := ne_zero_of_not_dvd hb
    push_cast
    rw [eq_div_iff (by positivity)] at hq ⊢
    linear_combination hq

/- Splitting `q * H_n` into the multiples of `q` and the rest. -/
lemma mul_harmonic (q : ℕ) (hq : 0 < q) (n : ℕ) :
    (q : ℚ) * harmonic n = harmonic (n / q) +
      ∑ i ∈ range n, (if q ∣ (i + 1) then 0 else (q : ℚ) / (i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ, mul_add, ih, Finset.sum_range_succ, Nat.succ_div]
    by_cases hd : q ∣ n + 1
    · obtain ⟨c, hc⟩ := hd
      have hd' : q ∣ n + 1 := ⟨c, hc⟩
      have hn : n / q + 1 = c := by
        have h1 := Nat.succ_div (a := n) (b := q)
        simp only [hd', ↓reduceIte] at h1
        have : (n + 1) / q = c := by rw [hc]; exact Nat.mul_div_cancel_left c hq
        omega
      simp only [hd', ↓reduceIte, add_zero]
      rw [hn, ← hn, harmonic_succ, hn]
      have hcq : ((n : ℚ) + 1) = (q : ℚ) * c := by exact_mod_cast hc
      have hc0 : (c : ℚ) ≠ 0 := by
        rintro h0; rw [h0, mul_zero] at hcq; linarith [(n.cast_nonneg : (0:ℚ) ≤ n)]
      have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
      push_cast
      rw [hcq]; field_simp; ring
    · simp only [hd, ↓reduceIte, add_zero]
      push_cast; ring

lemma pdiv_term {p : ℕ} (hp : p.Prime) {m : ℕ} {i : ℕ} (hi : i ≠ 0) (h : ¬ p ^ m ∣ i) :
    PDiv p (((p ^ m : ℕ) : ℚ) / (i : ℚ)) := by
  obtain ⟨e, c, hc, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hi p hp.one_lt.ne'
  have hem : e < m := by
    by_contra hle
    exact h (Dvd.dvd.mul_right (pow_dvd_pow p (not_lt.mp hle)) c)
  refine ⟨(p : ℤ) ^ (m - 1 - e), c, fun h' => hc (by exact_mod_cast h'), ?_⟩
  have hc0 : (c : ℚ) ≠ 0 := by
    intro h0; apply hc; rw [Nat.cast_eq_zero.mp h0]; exact dvd_zero _
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hm : m = 1 + (m - 1 - e) + e := by omega
  push_cast
  rw [hm, pow_add, pow_add]
  have h3 : 1 + (m - 1 - e) + e - 1 - e = m - 1 - e := by omega
  rw [div_eq_div_iff (by positivity) hc0]
  have : (1 + (1 + (m - 1 - e) + e - 1 - e)) = 1 + (m - 1 - e) := by omega
  simp only [h3, pow_one]
  ring

lemma pdiv_pow_mul_harmonic {p : ℕ} (hp : p.Prime) (m n : ℕ)
    (h : PDiv p (harmonic (n / p ^ m))) : PDiv p (((p ^ m : ℕ) : ℚ) * harmonic n) := by
  rw [mul_harmonic (p ^ m) (pow_pos hp.pos m) n]
  refine h.add hp (PDiv.sum hp _ _ fun i _ => ?_)
  split_ifs with hd
  · exact PDiv.zero hp
  · have := pdiv_term hp (Nat.succ_ne_zero i) hd
    push_cast at this ⊢
    exact this

lemma not_dvd_den_of_pdiv {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : 1 ≤ m) {x : ℚ}
    (h : PDiv p (((p ^ m : ℕ) : ℚ) * x)) : ¬ p ^ m ∣ x.den := by
  obtain ⟨a, b, hb, hx⟩ := h
  have hb0 := ne_zero_of_not_dvd hb
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hx' : x = (a : ℚ) / ((((p : ℤ) ^ (m - 1) * b : ℤ)) : ℚ) := by
    have hm' : m = (m - 1) + 1 := by omega
    push_cast at hx ⊢
    rw [hm', pow_succ] at hx
    field_simp
    field_simp at hx
    linear_combination hx
  have hden : ((x.den : ℕ) : ℤ) ∣ (p : ℤ) ^ (m - 1) * b := by
    have := Rat.den_dvd a ((p : ℤ) ^ (m - 1) * b)
    rwa [Rat.divInt_eq_div, ← hx'] at this
  intro hdvd
  have h1 : ((p : ℤ) ^ (m - 1)) * p ∣ (p : ℤ) ^ (m - 1) * b := by
    have : ((p ^ m : ℕ) : ℤ) ∣ ((x.den : ℕ) : ℤ) := by exact_mod_cast hdvd
    refine dvd_trans ?_ (dvd_trans this hden)
    push_cast
    rw [← pow_succ]
    have : m - 1 + 1 = m := by omega
    rw [this]
  have hpm : ((p : ℤ) ^ (m - 1)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  exact hb ((mul_dvd_mul_iff_left hpm).mp h1)

lemma lcmUpTo_ne_zero (n : ℕ) : Erdos291.L n ≠ 0 := by
  unfold Erdos291.L
  rw [Ne, Finset.lcm_eq_zero_iff]
  simp

lemma dvd_lcmUpTo {n d : ℕ} (h1 : 1 ≤ d) (h2 : d ≤ n) : d ∣ Erdos291.L n :=
  Finset.dvd_lcm (s := Finset.Icc 1 n) (f := id) (Finset.mem_Icc.mpr ⟨h1, h2⟩)

lemma harmonic_eq_range (n : ℕ) : harmonic n = ∑ i ∈ range n, 1 / ((i : ℚ) + 1) := by
  unfold harmonic; push_cast; simp [one_div]

lemma den_dvd_lcmUpTo (n : ℕ) : (harmonic n).den ∣ Erdos291.L n := by
  set L := Erdos291.L n
  set N : ℕ := ∑ i ∈ range n, L / (i + 1) with hN
  have hL : (L : ℚ) ≠ 0 := by exact_mod_cast lcmUpTo_ne_zero n
  have key : harmonic n = (N : ℚ) / (L : ℚ) := by
    rw [eq_div_iff hL, harmonic_eq_range, Finset.sum_mul, hN, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hd : (i + 1) ∣ L := dvd_lcmUpTo (by omega) (by simp at hi; omega)
    rw [Nat.cast_div hd (by positivity)]
    push_cast
    field_simp
  have := Rat.den_dvd (N : ℤ) (L : ℤ)
  rw [Rat.divInt_eq_div] at this
  simp only [Int.cast_natCast] at this
  rw [← key] at this
  exact_mod_cast this

/- The prime-witness lemma: a prime divisor of the numerator of `H_k` cancels from the
denominator of `H_n` throughout the cell `[k p^m, (k+1) p^m)`. -/
theorem den_lt_lcmUpTo_of_witness {n p m k : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hpk : PDiv p (harmonic k)) (h1 : k * p ^ m ≤ n) (h2 : n < (k + 1) * p ^ m) :
    (harmonic n).den < Erdos291.L n := by
  have hdiv : n / p ^ m = k := Nat.div_eq_of_lt_le h1 h2
  have hpd : PDiv p (((p ^ m : ℕ) : ℚ) * harmonic n) :=
    pdiv_pow_mul_harmonic hp m n (by rw [hdiv]; exact hpk)
  have hnd := not_dvd_den_of_pdiv hp hm hpd
  have hpL : p ^ m ∣ Erdos291.L n :=
    dvd_lcmUpTo (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero))
      (le_trans (Nat.le_mul_of_pos_left _ hk) h1)
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (lcmUpTo_ne_zero n)) (den_dvd_lcmUpTo n)
  refine lt_of_le_of_ne hle fun heq => hnd ?_
  rw [heq]; exact hpL

lemma pdiv_harmonic_pred {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : PDiv p (harmonic (p - 1)) := by
  apply PDiv.of_two_mul hp hp2
  have hrefl : ∑ i ∈ range (p - 1), 1 / ((i : ℚ) + 1) =
      ∑ i ∈ range (p - 1), 1 / (((p - 1 - i : ℕ) : ℚ)) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp at hi
    congr 1
    have : p - 1 - 1 - i + 1 = p - 1 - i := by omega
    exact_mod_cast this
  have h2 : 2 * harmonic (p - 1) =
      ∑ i ∈ range (p - 1), (p : ℚ) * 1 / (((i + 1) * (p - 1 - i) : ℕ) : ℚ) := by
    have e1 := harmonic_eq_range (p - 1)
    have e2 := e1.trans hrefl
    rw [two_mul]
    nth_rewrite 1 [e1]
    rw [e2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp at hi
    have hpi : ((p - 1 - i : ℕ) : ℚ) = (p : ℚ) - 1 - i := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    have h0 : (p : ℚ) - 1 - i ≠ 0 := by
      rw [← hpi]; exact_mod_cast (show p - 1 - i ≠ 0 by omega)
    push_cast
    rw [hpi]
    field_simp
    ring
  rw [h2]
  refine PDiv.sum hp _ _ fun i hi => ?_
  simp at hi
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  refine ⟨1, ((i + 1) * (p - 1 - i) : ℕ), ?_, by push_cast; ring⟩
  push_cast
  intro hd
  rcases hpi.dvd_or_dvd hd with h | h
  · have : p ∣ i + 1 := by exact_mod_cast h
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) this
  · have : p ∣ p - 1 - i := by exact_mod_cast h
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) this

lemma one_lt_harmonic {k : ℕ} (hk : 2 ≤ k) : 1 < harmonic k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [harmonic_succ]
  | succ k _ ih =>
    rw [harmonic_succ]
    have : (0 : ℚ) < (↑(k + 1))⁻¹ := by positivity
    linarith

lemma exists_pdiv_harmonic {k : ℕ} (hk : 2 ≤ k) : ∃ p, p.Prime ∧ PDiv p (harmonic k) := by
  set q := harmonic k
  have hq : 1 < q := one_lt_harmonic hk
  have hden : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have hnum : (q.den : ℤ) < q.num := by
    have h := Rat.num_div_den q
    rw [← h, lt_div_iff₀ hden, one_mul] at hq
    exact_mod_cast hq
  have hne : q.num.natAbs ≠ 1 := by
    have := q.den_pos; omega
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hpz : (p : ℤ) ∣ q.num := Int.natCast_dvd.mpr hpd
  obtain ⟨a, ha⟩ := hpz
  refine ⟨p, hp, a, q.den, ?_, ?_⟩
  · intro h
    have h' : p ∣ q.den := by exact_mod_cast h
    exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hpd q.reduced) h')
  · nth_rewrite 1 [← Rat.num_div_den q]
    rw [ha]; push_cast; ring

/- ## Kronecker's theorem (continuous form), proved via Bohr's mean-value argument -/

/- Kronecker's simultaneous approximation theorem, continuous form. -/
def KroneckerContinuous : Prop :=
  ∀ (ι : Type) [Fintype ι] (ω θ : ι → ℝ), LinearIndependent ℚ ω →
    ∀ ε : ℝ, 0 < ε → ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧ ∀ i, ∃ z : ℤ, |t * ω i - θ i - z| < ε

section Kronecker

open Complex in
/- `ex x = exp(2 π i x)`. -/
noncomputable def ex (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

lemma ex_add (x y : ℝ) : ex (x + y) = ex x * ex y := by
  unfold ex; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma ex_zero : ex 0 = 1 := by simp [ex]

lemma norm_ex (x : ℝ) : ‖ex x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma ex_re (x : ℝ) : (ex x).re = Real.cos (2 * Real.pi * x) := Complex.exp_ofReal_mul_I_re _

lemma ex_im (x : ℝ) : (ex x).im = Real.sin (2 * Real.pi * x) := Complex.exp_ofReal_mul_I_im _

lemma conj_ex (x : ℝ) : (starRingEnd ℂ) (ex x) = ex (-x) := by
  unfold ex
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

lemma ex_nat_mul (l : ℕ) (x : ℝ) : ex (l * x) = ex x ^ l := by
  induction l with
  | zero => simp [ex_zero]
  | succ l ih => rw [pow_succ, ← ih, ← ex_add]; congr 1; push_cast; ring

lemma ex_sum {α : Type*} (s : Finset α) (g : α → ℝ) : ex (∑ a ∈ s, g a) = ∏ a ∈ s, ex (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ex_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ex_add, ih]

lemma ex_ne_one {x : ℝ} (h0 : x ≠ 0) (h1 : |x| < 1) : ex x ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  rw [ex_re, Complex.one_re] at hre
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp hre
  have hx : x = n := by
    have := Real.pi_pos
    nlinarith
  rw [hx] at h1 h0
  have : n = 0 := by
    have : |n| < 1 := by exact_mod_cast h1
    exact Int.abs_lt_one_iff.mp this
  exact h0 (by simp [this])

lemma norm_one_add_ex_sq (x : ℝ) : ‖1 + ex x‖ ^ 2 = 2 + 2 * Real.cos (2 * Real.pi * x) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, ex_re, ex_im]
  nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * x)]

lemma cos_le_of_far {ε x : ℝ} (hε : 0 ≤ ε) (h : ∀ z : ℤ, ε ≤ |x - z|) :
    Real.cos (2 * Real.pi * x) ≤ Real.cos (2 * Real.pi * ε) := by
  set y := x - round x
  have hy1 : |y| ≤ 1 / 2 := abs_sub_round x
  have hy2 : ε ≤ |y| := h (round x)
  have hpi := Real.pi_pos
  have e1 : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * |y|) := by
    have : 2 * Real.pi * x = 2 * Real.pi * y + (round x : ℤ) * (2 * Real.pi) := by
      simp only [y]; ring
    rw [this, Real.cos_add_int_mul_two_pi, ← Real.cos_abs (2 * Real.pi * y), abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  rw [e1]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)

/- Cauchy–Schwarz for fibres of a map between finite types. -/
lemma card_sq_le_card_mul_coincidences {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (g : α → β) :
    ((Fintype.card α : ℝ)) ^ 2 ≤
      (Fintype.card β : ℝ) * ∑ a, ∑ a', (if g a = g a' then (1 : ℝ) else 0) := by
  classical
  set N : β → ℝ := fun b => ((Finset.univ.filter (fun a => g a = b)).card : ℝ) with hN
  have h1 : (Fintype.card α : ℝ) = ∑ b, N b := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := g) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    push_cast; rfl
  have h2 : ∑ a, ∑ a', (if g a = g a' then (1 : ℝ) else 0) = ∑ b, N b ^ 2 := by
    have h3 : ∀ a, ∑ a', (if g a = g a' then (1 : ℝ) else 0) = N (g a) := by
      intro a
      rw [Finset.sum_boole]
      simp only [hN]
      congr 2
      ext a'; simp [eq_comm]
    simp_rw [h3]
    rw [← Finset.sum_fiberwise Finset.univ g (fun a => N (g a))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => N b) (fun a ha => by
      rw [(Finset.mem_filter.mp ha).2])]
    rw [Finset.sum_const, nsmul_eq_mul, sq]
  rw [h1, h2]
  have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset β)) (f := N)
  simpa [Finset.card_univ] using this

section Bohr

variable {ι : Type} [Fintype ι] (ω θ : ι → ℝ)

/- Frequencies extended by a zero frequency at `none`. -/
def ωo (o : Option ι) : ℝ := o.elim 0 ω

lemma ωo_eq [DecidableEq ι] (o : Option ι) :
    ωo ω o = ∑ j, (if o = some j then ω j else 0) := by
  cases o with
  | none => simp [ωo]
  | some i => simp [ωo]

/- `Λ w = ∑ₗ ω_{w l}` for a word `w`. -/
def Lam {k : ℕ} (w : Fin k → Option ι) : ℝ := ∑ l, ωo ω (w l)

/- Letter counts of a word. -/
def cnt [DecidableEq ι] {k : ℕ} (w : Fin k → Option ι) (j : ι) : Fin (k + 1) :=
  ⟨(Finset.univ.filter (fun l => w l = some j)).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩

lemma Lam_eq [DecidableEq ι] {k : ℕ} (w : Fin k → Option ι) :
    Lam ω w = ∑ j, ((cnt w j : ℕ) : ℝ) * ω j := by
  unfold Lam
  simp_rw [ωo_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter]
  simp [cnt]

lemma Lam_ne_of_cnt_ne [DecidableEq ι] (hind : LinearIndependent ℚ ω) {k : ℕ}
    {w w' : Fin k → Option ι} (h : cnt w ≠ cnt w') : Lam ω w ≠ Lam ω w' := by
  intro hL
  apply h
  have key := Fintype.linearIndependent_iff.mp hind
    (fun j => ((cnt w j : ℕ) : ℚ) - ((cnt w' j : ℕ) : ℚ)) (by
      rw [Lam_eq, Lam_eq] at hL
      simp only [Rat.smul_def]
      push_cast
      simp only [sub_mul, Finset.sum_sub_distrib]
      linarith)
  funext j
  have := key j
  apply Fin.ext
  exact_mod_cast sub_eq_zero.mp this

end Bohr

/- Bohr's mean-value argument: the bad event cannot persist for all large `t`. -/
set_option maxHeartbeats 1600000 in
theorem kronecker_aux {ι : Type} [Fintype ι] (ω θ : ι → ℝ) (hind : LinearIndependent ℚ ω)
    {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) (T : ℝ)
    (hbad : ∀ t, T ≤ t → ∃ i, ∀ z : ℤ, ε ≤ |t * ω i - θ i - z|) : False := by
  classical
  obtain ⟨i0, -⟩ := hbad T le_rfl
  set n := Fintype.card ι with hn
  have hn1 : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨i0⟩
  have hpi := Real.pi_pos
  set c := Real.cos (2 * Real.pi * ε) with hc
  have hc1 : c < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by nlinarith)
      (by positivity : (0 : ℝ) < 2 * Real.pi * ε)
    simpa using this
  set β := Real.sqrt (2 + 2 * c) with hβ
  have hβ2 : β < 2 := by
    rw [hβ, Real.sqrt_lt' (by norm_num)]; linarith
  set M : ℝ := max ((n : ℝ) - 1 + β) 1 with hM
  have hMlt : M < n + 1 := by
    rw [hM, max_lt_iff]; constructor
    · linarith
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      linarith
  have hM1 : 1 ≤ M := le_max_right _ _
  -- the function f
  let z : ℝ → Option ι → ℂ := fun t o => ex (t * ωo ω o - ωo θ o)
  let f : ℝ → ℂ := fun t => ∑ o, z t o
  have hF1 : ∀ t, T ≤ t → ‖f t‖ ≤ M := by
    intro t ht
    obtain ⟨i, hi⟩ := hbad t ht
    have hz0 : z t none = 1 := by simp [z, ωo, ex_zero]
    have hfi : f t = (1 + z t (some i)) + ∑ j ∈ Finset.univ.erase i, z t (some j) := by
      simp only [f]
      rw [Fintype.sum_option, hz0, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_assoc]
    have hb : ‖1 + z t (some i)‖ ≤ β := by
      have hsq : ‖1 + z t (some i)‖ ^ 2 ≤ 2 + 2 * c := by
        have := norm_one_add_ex_sq (t * ω i - θ i)
        simp only [z, ωo, Option.elim] at this ⊢
        rw [this]
        have := cos_le_of_far hε.le hi
        linarith
      rw [← Real.sqrt_sq (norm_nonneg (1 + z t (some i)))]
      exact Real.sqrt_le_sqrt hsq
    have hrest : ‖∑ j ∈ Finset.univ.erase i, z t (some j)‖ ≤ (n : ℝ) - 1 := by
      refine (norm_sum_le _ _).trans ?_
      simp only [z, norm_ex, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [← hn, Nat.cast_sub hn1]; simp
    rw [hfi]
    refine (norm_add_le _ _).trans ?_
    calc ‖1 + z t (some i)‖ + ‖∑ j ∈ Finset.univ.erase i, z t (some j)‖
        ≤ β + ((n : ℝ) - 1) := add_le_add hb hrest
      _ ≤ M := by rw [hM]; exact le_trans (by linarith) (le_max_left _ _)
  -- choose k
  set r : ℝ := (((n : ℝ) + 1) / M) ^ 2 with hr
  have hr1 : 1 < r := by
    rw [hr]
    have : 1 < ((n : ℝ) + 1) / M := by rw [one_lt_div (by linarith)]; exact hMlt
    nlinarith
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ((k : ℝ) + 1) ^ n < r ^ k := by
    have ht := tendsto_pow_const_div_const_pow_of_one_lt n hr1
    have hev := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / r by positivity)))
    obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.mp hev
    refine ⟨K0, ?_⟩
    have h := hK0 (K0 + 1) (by omega)
    have hrpos : 0 < r := by linarith
    rw [div_lt_div_iff₀ (by positivity) hrpos, one_mul] at h
    push_cast at h
    rw [pow_succ] at h
    nlinarith [pow_pos hrpos K0]
  -- words
  let Λ : (Fin k → Option ι) → ℝ := fun w => Lam ω w
  let Φ : (Fin k → Option ι) → ℝ := fun w => Lam θ w
  let u : (Fin k → Option ι) → ℝ → ℂ := fun w t => ex (t * Λ w - Φ w)
  have hF2 : ∀ t, f t ^ k = ∑ w, u w t := by
    intro t
    simp only [f]
    rw [Finset.sum_pow', Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [u, z, Λ, Φ, Lam]
    rw [← ex_sum]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hcntEq : ∀ w w' : Fin k → Option ι, cnt w = cnt w' → Λ w = Λ w' ∧ Φ w = Φ w' := by
    intro w w' h
    constructor <;> simp only [Λ, Φ, Lam_eq, h]
  set S0 : ℝ := ∑ w : Fin k → Option ι, ∑ w' : Fin k → Option ι, |Λ w - Λ w'| with hS0
  have hS0nn : 0 ≤ S0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  set h : ℝ := 1 / (1 + S0) with hh
  have hhpos : 0 < h := by positivity
  have hsmall : ∀ w w', |h * (Λ w - Λ w')| < 1 := by
    intro w w'
    have hle : |Λ w - Λ w'| ≤ S0 := by
      have h1 : |Λ w - Λ w'| ≤ ∑ w'', |Λ w - Λ w''| :=
        Finset.single_le_sum (f := fun w'' => |Λ w - Λ w''|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ w')
      have h2 : ∑ w'', |Λ w - Λ w''| ≤ S0 :=
        Finset.single_le_sum (f := fun w => ∑ w'', |Λ w - Λ w''|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ w)
      linarith
    rw [abs_mul, abs_of_pos hhpos, hh, one_div, inv_mul_lt_iff₀ (by positivity)]
    linarith
  let rr : (Fin k → Option ι) → (Fin k → Option ι) → ℂ := fun w w' => ex (h * (Λ w - Λ w'))
  have hrr : ∀ w w', cnt w ≠ cnt w' → rr w w' ≠ 1 := by
    intro w w' hne
    apply ex_ne_one _ (hsmall w w')
    exact mul_ne_zero hhpos.ne' (sub_ne_zero.mpr (Lam_ne_of_cnt_ne ω hind hne))
  set B : ℝ := ∑ w, ∑ w', (if cnt w = cnt w' then 0 else 2 / ‖rr w w' - 1‖) with hB
  set E : ℝ := ∑ w : Fin k → Option ι, ∑ w' : Fin k → Option ι,
    (if cnt w = cnt w' then (1 : ℝ) else 0) with hE
  have hF6 : (((n : ℝ) + 1) ^ k) ^ 2 ≤ ((k : ℝ) + 1) ^ n * E := by
    have := card_sq_le_card_mul_coincidences (α := Fin k → Option ι) (β := ι → Fin (k + 1))
      (fun w => cnt w)
    simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_fin] at this
    push_cast at this
    convert this using 2
  have hsqre : ∀ P : ℂ, ‖P‖ ^ 2 = (P * (starRingEnd ℂ) P).re := fun P => by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  have hexp : ∀ t, ‖f t‖ ^ (2 * k) = ∑ w, ∑ w', (u w t * (starRingEnd ℂ) (u w' t)).re := by
    intro t
    rw [pow_mul', ← norm_pow, hF2 t, hsqre, map_sum, Finset.sum_mul_sum, Complex.re_sum]
    simp_rw [Complex.re_sum]
  have hpair : ∀ S : ℕ, ∀ w w', (S : ℝ) * (if cnt w = cnt w' then 1 else 0) -
      (if cnt w = cnt w' then 0 else 2 / ‖rr w w' - 1‖) ≤
      ∑ l ∈ Finset.range S, (u w (T + l * h) * (starRingEnd ℂ) (u w' (T + l * h))).re := by
    intro S w w'
    have hprod : ∀ t, u w t * (starRingEnd ℂ) (u w' t) =
        ex (t * (Λ w - Λ w') - (Φ w - Φ w')) := by
      intro t; simp only [u]; rw [conj_ex, ← ex_add]; congr 1; ring
    by_cases heq : cnt w = cnt w'
    · obtain ⟨h1, h2⟩ := hcntEq w w' heq
      simp only [heq, ↓reduceIte, mul_one, sub_zero, hprod, h1, h2, sub_self, mul_zero,
        ex_zero, Complex.one_re, Finset.sum_const, Finset.card_range, nsmul_eq_mul, le_refl]
    · simp only [heq, ↓reduceIte, mul_zero, zero_sub]
      have hgeo : ∑ l ∈ Finset.range S, (u w (T + l * h) * (starRingEnd ℂ) (u w' (T + l * h))) =
          ex (T * (Λ w - Λ w') - (Φ w - Φ w')) * ∑ l ∈ Finset.range S, rr w w' ^ l := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
        rw [hprod]
        show _ = _ * (ex (h * (Λ w - Λ w'))) ^ l
        rw [← ex_nat_mul, ← ex_add]; congr 1; ring
      rw [← Complex.re_sum, hgeo]
      have hnorm : ‖ex (T * (Λ w - Λ w') - (Φ w - Φ w')) * ∑ l ∈ Finset.range S, rr w w' ^ l‖
          ≤ 2 / ‖rr w w' - 1‖ := by
        rw [norm_mul, norm_ex, one_mul, geom_sum_eq (hrr w w' heq), norm_div]
        gcongr
        calc ‖rr w w' ^ S - 1‖ ≤ ‖rr w w' ^ S‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_pow]; simp only [rr, norm_ex, one_pow, norm_one]; norm_num
      have := Complex.abs_re_le_norm
        (ex (T * (Λ w - Λ w') - (Φ w - Φ w')) * ∑ l ∈ Finset.range S, rr w w' ^ l)
      have := neg_abs_le
        (ex (T * (Λ w - Λ w') - (Φ w - Φ w')) * ∑ l ∈ Finset.range S, rr w w' ^ l).re
      linarith
  have hF7 : ∀ S : ℕ, (S : ℝ) * E - B ≤ ∑ l ∈ Finset.range S, ‖f (T + l * h)‖ ^ (2 * k) := by
    intro S
    calc (S : ℝ) * E - B = ∑ w, ∑ w', ((S : ℝ) * (if cnt w = cnt w' then 1 else 0) -
          (if cnt w = cnt w' then 0 else 2 / ‖rr w w' - 1‖)) := by
          rw [hE, hB, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      _ ≤ ∑ w, ∑ w', ∑ l ∈ Finset.range S,
          (u w (T + l * h) * (starRingEnd ℂ) (u w' (T + l * h))).re :=
          Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun w' _ => hpair S w w'
      _ = ∑ w, ∑ l ∈ Finset.range S, ∑ w',
          (u w (T + l * h) * (starRingEnd ℂ) (u w' (T + l * h))).re :=
          Finset.sum_congr rfl fun w _ => Finset.sum_comm
      _ = ∑ l ∈ Finset.range S, ∑ w, ∑ w',
          (u w (T + l * h) * (starRingEnd ℂ) (u w' (T + l * h))).re := Finset.sum_comm
      _ = ∑ l ∈ Finset.range S, ‖f (T + l * h)‖ ^ (2 * k) :=
          Finset.sum_congr rfl fun l _ => (hexp _).symm
  have hF8 : ∀ S : ℕ, ∑ l ∈ Finset.range S, ‖f (T + l * h)‖ ^ (2 * k) ≤ (S : ℝ) * M ^ (2 * k) := by
    intro S
    calc _ ≤ ∑ l ∈ Finset.range S, M ^ (2 * k) := Finset.sum_le_sum fun l _ =>
            pow_le_pow_left₀ (norm_nonneg _)
              (hF1 _ (by have : (0 : ℝ) ≤ l * h := by positivity
                         linarith)) _
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hM0 : (0 : ℝ) < M := by linarith
  have hEM : M ^ (2 * k) < E := by
    have hkpos : (0 : ℝ) < ((k : ℝ) + 1) ^ n := by positivity
    have hrk : r ^ k * M ^ (2 * k) = (((n : ℝ) + 1) ^ k) ^ 2 := by
      rw [hr, ← pow_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hM0.ne')]
      ring
    have h1 : ((k : ℝ) + 1) ^ n * M ^ (2 * k) < ((k : ℝ) + 1) ^ n * E := by
      calc ((k : ℝ) + 1) ^ n * M ^ (2 * k) < r ^ k * M ^ (2 * k) :=
            mul_lt_mul_of_pos_right hk (pow_pos hM0 _)
        _ ≤ _ := by rw [hrk]; exact hF6
    exact lt_of_mul_lt_mul_left h1 hkpos.le
  obtain ⟨S, hS⟩ := exists_nat_gt (B / (E - M ^ (2 * k)))
  have h1 := (hF7 S).trans (hF8 S)
  have hpos : 0 < E - M ^ (2 * k) := by linarith
  rw [div_lt_iff₀ hpos] at hS
  nlinarith

/- **Kronecker's theorem** (continuous form), proved here. -/
theorem kronecker : KroneckerContinuous := by
  intro ι _ ω θ hind ε hε T
  by_contra hcon
  push Not at hcon
  exact kronecker_aux ω θ hind (ε := min ε (1 / 4)) (lt_min hε (by norm_num)) (min_le_right _ _) T
    (fun t ht => by
      obtain ⟨i, hi⟩ := hcon t ht
      exact ⟨i, fun z => le_trans (min_le_left _ _) (hi z)⟩)

end Kronecker

/- ## The transcendence input -/

/- Fresh frequencies: every finite-dimensional `ℚ`-subspace of `ℝ` contains `1 / log p` for only
finitely many primes `p`. -/
def FreshPrimes : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ),
    {p : ℕ | p.Prime ∧ 1 / Real.log p ∈ Submodule.span ℚ (Set.range v)}.Finite

/- Logarithms of distinct primes are `ℚ`-linearly independent (unique factorisation). -/
lemma log_primes_indep (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (c : ℕ → ℚ)
    (h : ∑ p ∈ T, (c p : ℝ) * Real.log p = 0) : ∀ p ∈ T, c p = 0 := by
  set D : ℕ := ∏ p ∈ T, (c p).den with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => (c p).den_nz
  have hdvd : ∀ p ∈ T, (c p).den ∣ D := fun p hp => Finset.dvd_prod_of_mem _ hp
  set zc : ℕ → ℤ := fun p => (c p).num * ((D / (c p).den : ℕ) : ℤ) with hzc
  have hzcq : ∀ p ∈ T, (zc p : ℚ) = c p * D := by
    intro p hp
    simp only [hzc]
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div (hdvd p hp) (by exact_mod_cast (c p).den_nz)]
    have : ((c p).den : ℚ) ≠ 0 := by exact_mod_cast (c p).den_nz
    rw [← Rat.mul_den_eq_num]
    field_simp
  have hsum : ∑ p ∈ T, (zc p : ℝ) * Real.log p = 0 := by
    have : ∀ p ∈ T, (zc p : ℝ) * Real.log p = (D : ℝ) * ((c p : ℝ) * Real.log p) := by
      intro p hp
      have h1 : ((zc p : ℚ) : ℝ) = ((c p * D : ℚ) : ℝ) := by rw [hzcq p hp]
      push_cast at h1
      rw [h1]; ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, h, mul_zero]
  set A : ℕ := ∏ p ∈ T, p ^ (zc p).toNat with hA
  set B : ℕ := ∏ p ∈ T, p ^ (-zc p).toNat with hB
  have hpos : ∀ p ∈ T, (0 : ℝ) < p := fun p hp => by exact_mod_cast (hT p hp).pos
  have hAB : A = B := by
    have hA0 : (0 : ℝ) < A := by
      rw [hA]; push_cast; exact Finset.prod_pos fun p hp => pow_pos (hpos p hp) _
    have hB0 : (0 : ℝ) < B := by
      rw [hB]; push_cast; exact Finset.prod_pos fun p hp => pow_pos (hpos p hp) _
    have hlog : Real.log A = Real.log B := by
      rw [hA, hB]; push_cast
      rw [Real.log_prod (fun p hp => (pow_pos (hpos p hp) _).ne'),
        Real.log_prod (fun p hp => (pow_pos (hpos p hp) _).ne')]
      simp only [Real.log_pow]
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hsum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← sub_mul]
      congr 1
      have := Int.toNat_sub_toNat_neg (zc p)
      exact_mod_cast this
    have := Real.log_injOn_pos (Set.mem_Ioi.mpr hA0) (Set.mem_Ioi.mpr hB0) hlog
    exact_mod_cast this
  have hfac : ∀ (e : ℕ → ℕ) (q : ℕ), q ∈ T → (∏ p ∈ T, p ^ e p).factorization q = e q := by
    intro e q hq
    rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (hT p hp).ne_zero)]
    rw [Finset.sum_apply']
    simp only [Nat.factorization_pow]
    rw [Finset.sum_eq_single q]
    · simp [(hT q hq).factorization_self]
    · intro p hp hpq
      simp [(hT p hp).factorization, hpq]
    · intro h; exact absurd hq h
  intro q hq
  have h1 := hfac (fun p => (zc p).toNat) q hq
  have h2 := hfac (fun p => (-zc p).toNat) q hq
  rw [← hA] at h1; rw [← hB] at h2
  rw [hAB, h2] at h1
  have hz : zc q = 0 := by
    have := Int.toNat_sub_toNat_neg (zc q)
    omega
  have := hzcq q hq
  rw [hz] at this
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD0
  push_cast at this
  rcases mul_eq_zero.mp this.symm with h | h
  · exact h
  · exact absurd h hD'

lemma log_prime_pos {p : ℕ} (hp : p.Prime) : 0 < Real.log p :=
  Real.log_pos (by exact_mod_cast hp.one_lt)

lemma cast_lt_imp_le {a b : ℕ} (h : (a : ℝ) < b) : a ≤ b := by
  exact_mod_cast h.le

/- The covering step of the proof: given the approximations, every integer in `[2R, KR]` has a
non-full harmonic denominator. -/
set_option maxHeartbeats 1600000 in
theorem cover {K : ℕ} (hK : 3 ≤ K) {R η : ℝ} (hR : 0 < R) (hη : 0 < η) (hη2 : η < 1 / 2)
    (pk : ℕ → ℕ) (hpk : ∀ k, 2 ≤ k → k < K → (pk k).Prime ∧ PDiv (pk k) (harmonic k))
    (mk : ℕ → ℕ)
    (hmk : ∀ k, 2 ≤ k → k < K → 1 ≤ mk k ∧ |((pk k : ℝ)) ^ (mk k) - R| ≤ η / K * R)
    (sj : ℕ → ℕ) (hsj : ∀ j, 2 ≤ j → j ≤ K → (sj j).Prime ∧ 3 ≤ sj j)
    (hj : ℕ → ℕ)
    (hhj : ∀ j, 2 ≤ j → j ≤ K → 1 ≤ hj j ∧
      ((sj j : ℝ) - 1) * (sj j : ℝ) ^ (hj j) < (j - η) * R ∧
      (j + η) * R < (sj j : ℝ) ^ (hj j + 1))
    (n : ℕ) (hn1 : 2 * R ≤ n) (hn2 : (n : ℝ) ≤ K * R) : (harmonic n).den < Erdos291.L n := by
  by_cases hb : ∃ j, 2 ≤ j ∧ j ≤ K ∧ |(n : ℝ) - j * R| ≤ η * R
  · obtain ⟨j, hj2, hjK, hjn⟩ := hb
    obtain ⟨hsp, hs3⟩ := hsj j hj2 hjK
    obtain ⟨hh1, hlo, hhi⟩ := hhj j hj2 hjK
    set s := sj j
    set h := hj j
    rw [abs_le] at hjn
    have hlo' : ((s - 1) * s ^ h : ℕ) < (n : ℝ) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ s)]
      nlinarith
    have hhi' : (n : ℝ) < ((s - 1 + 1) * s ^ h : ℕ) := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ s), ← pow_succ']
      push_cast
      nlinarith
    exact den_lt_lcmUpTo_of_witness hsp hh1 (by omega) (pdiv_harmonic_pred hsp (by omega))
      (cast_lt_imp_le hlo') (by exact_mod_cast hhi')
  · push Not at hb
    set k := ⌊(n : ℝ) / R⌋₊ with hk
    have hnR : 0 ≤ (n : ℝ) / R := by positivity
    have hk1 : (k : ℝ) * R ≤ n := by
      have := Nat.floor_le hnR
      rwa [le_div_iff₀ hR] at this
    have hk2 : (n : ℝ) < (k + 1) * R := by
      have := Nat.lt_floor_add_one ((n : ℝ) / R)
      rwa [div_lt_iff₀ hR] at this
    have hk2' : 2 ≤ k := by
      apply Nat.le_floor
      rw [le_div_iff₀ hR]; push_cast; linarith
    have hkK : k ≤ K := by
      have : (k : ℝ) ≤ K := by
        by_contra hc; push Not at hc
        have : (K : ℝ) + 1 ≤ k := by exact_mod_cast (show K + 1 ≤ k by exact_mod_cast hc)
        nlinarith
      exact_mod_cast this
    have hkK' : k < K := by
      rcases lt_or_eq_of_le hkK with h | h
      · exact h
      · exfalso
        have h1 := hb k hk2' hkK
        have hkr : (k : ℝ) = K := by exact_mod_cast h
        have : (n : ℝ) = k * R := by rw [hkr] at hk1 ⊢; linarith
        rw [this, sub_self, abs_zero] at h1
        nlinarith [mul_pos hη hR]
    have hlow : η * R < (n : ℝ) - k * R := by
      have := hb k hk2' hkK
      rwa [abs_of_nonneg (by linarith)] at this
    have hup : η * R < (k + 1) * R - n := by
      have := hb (k + 1) (by omega) (by omega)
      push_cast at this
      rwa [abs_of_neg (by linarith), neg_sub] at this
    obtain ⟨hpp, hpd⟩ := hpk k hk2' hkK'
    obtain ⟨hm1, hmq⟩ := hmk k hk2' hkK'
    set q := (pk k) ^ (mk k)
    have hq : |(q : ℝ) - R| ≤ η / K * R := by simpa [q] using hmq
    rw [abs_le] at hq
    have hK0 : (0 : ℝ) < K := by positivity
    have hkKr : (k : ℝ) < K := by exact_mod_cast hkK'
    have hk1K : (k : ℝ) + 1 ≤ K := by exact_mod_cast hkK'
    have e1 : (k : ℝ) * (η / K * R) ≤ η * R := by
      rw [show (k : ℝ) * (η / K * R) = (k / K) * (η * R) by ring]
      have : (k : ℝ) / K ≤ 1 := by rw [div_le_one hK0]; linarith
      nlinarith [mul_pos hη hR]
    have e2 : ((k : ℝ) + 1) * (η / K * R) ≤ η * R := by
      rw [show ((k : ℝ) + 1) * (η / K * R) = ((k + 1) / K) * (η * R) by ring]
      have : ((k : ℝ) + 1) / K ≤ 1 := by rw [div_le_one hK0]; linarith
      nlinarith [mul_pos hη hR]
    have hlo' : ((k * q : ℕ) : ℝ) < n := by
      push_cast; nlinarith
    have hhi' : (n : ℝ) < ((k + 1) * q : ℕ) := by
      push_cast; nlinarith
    exact den_lt_lcmUpTo_of_witness hpp hm1 (by omega) hpd (cast_lt_imp_le hlo')
      (by exact_mod_cast hhi')

/- ## Choosing frequencies and approximations -/

lemma int_mul_den {q : ℚ} {D : ℕ} (h : q.den ∣ D) :
    (((q.num * ((D / q.den : ℕ) : ℤ)) : ℤ) : ℚ) = q * D := by
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div h (by exact_mod_cast q.den_nz)]
  have : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  rw [← Rat.mul_den_eq_num]
  field_simp

/- A finite family of reals lies in the `ℤ`-span of a `ℚ`-linearly independent family. -/
lemma int_basis {m : ℕ} (y : Fin m → ℝ) : ∃ (r : ℕ) (b : Fin r → ℝ), LinearIndependent ℚ b ∧
    ∀ k, ∃ A : Fin r → ℤ, y k = ∑ i, (A i : ℝ) * b i := by
  classical
  set U := Submodule.span ℚ (Set.range y) with hU
  have : Module.Finite ℚ U := Module.Finite.span_of_finite ℚ (Set.finite_range y)
  set r := Module.finrank ℚ U with hr
  let Bs : Module.Basis (Fin r) ℚ U := Module.finBasis ℚ U
  have hy : ∀ k, y k ∈ U := fun k => Submodule.subset_span ⟨k, rfl⟩
  let c : Fin m → Fin r → ℚ := fun k => Bs.repr ⟨y k, hy k⟩
  set D : ℕ := ∏ k, ∏ i, (c k i).den with hD
  have hD0 : (D : ℝ) ≠ 0 := by
    have : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ =>
      Finset.prod_ne_zero_iff.mpr fun i _ => (c k i).den_nz
    exact_mod_cast this
  have hdvd : ∀ k i, (c k i).den ∣ D := fun k i =>
    dvd_trans (Finset.dvd_prod_of_mem (fun i => (c k i).den) (Finset.mem_univ i))
      (Finset.dvd_prod_of_mem (fun k => ∏ i, (c k i).den) (Finset.mem_univ k))
  refine ⟨r, fun i => (Bs i : ℝ) / D, ?_, fun k =>
    ⟨fun i => (c k i).num * ((D / (c k i).den : ℕ) : ℤ), ?_⟩⟩
  · have h1 : LinearIndependent ℚ (fun i => (Bs i : ℝ)) :=
      Bs.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
    rw [Fintype.linearIndependent_iff] at h1 ⊢
    intro g hg
    apply h1 g
    have : ∑ i, g i • (Bs i : ℝ) = D * ∑ i, g i • ((Bs i : ℝ) / D) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Rat.smul_def]
      field_simp
    rw [this, hg, mul_zero]
  · have h1 := Bs.sum_repr ⟨y k, hy k⟩
    have h2 := congrArg (fun x : U => (x : ℝ)) h1
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    refine h2.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [Rat.smul_def, ← Rat.cast_intCast, int_mul_den (hdvd k i), Rat.cast_mul,
      Rat.cast_natCast]
    simp only [c]
    field_simp

/- Inductive choice of fresh boundary primes whose reciprocal logarithms extend a linearly
independent family. -/
lemma fresh_extend (hF : FreshPrimes) {r : ℕ} (b : Fin r → ℝ) (hb : LinearIndependent ℚ b) :
    ∀ M : ℕ, ∃ (s : Fin M → ℕ) (V : Fin (r + M) → ℝ), (∀ j, (s j).Prime ∧ 3 ≤ s j) ∧
      LinearIndependent ℚ V ∧ (∀ i : Fin r, V (Fin.castAdd M i) = b i) ∧
      (∀ j : Fin M, V (Fin.natAdd r j) = 1 / Real.log (s j))
  | 0 => ⟨Fin.elim0, b, fun j => j.elim0, hb, fun _ => rfl, fun j => j.elim0⟩
  | M + 1 => by
    obtain ⟨s, V, hs, hV, hVb, hVs⟩ := fresh_extend hF b hb M
    obtain ⟨B, hB⟩ := (hF (r + M) V).bddAbove
    obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (max (B + 1) 3)
    have hpnot : 1 / Real.log p ∉ Submodule.span ℚ (Set.range V) := by
      intro hmem
      have : p ≤ B := hB ⟨hp, hmem⟩
      omega
    refine ⟨Fin.snoc s p, Fin.snoc V (1 / Real.log p), ?_, ?_, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [Fin.snoc_last]; exact ⟨hp, by omega⟩
      · simp only [Fin.snoc_castSucc]; exact hs j
    · exact linearIndependent_finSnoc.mpr ⟨hV, hpnot⟩
    · intro i
      have : (Fin.castAdd (M + 1) i : Fin (r + (M + 1))) = Fin.castSucc (Fin.castAdd M i) :=
        Fin.ext rfl
      rw [this, Fin.snoc_castSucc, hVb]
    · intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · have : (Fin.natAdd r (Fin.last M) : Fin (r + (M + 1))) = Fin.last (r + M) := Fin.ext rfl
        rw [this]; simp only [Fin.snoc_last]; exact Fin.snoc_last (α := fun _ => ℝ) _ _
      · have : (Fin.natAdd r (Fin.castSucc j) : Fin (r + (M + 1))) =
            Fin.castSucc (Fin.natAdd r j) := Fin.ext rfl
        rw [this, Fin.snoc_castSucc, Fin.snoc_castSucc, hVs]

lemma exp_mul_log_nat {p : ℕ} (hp : 0 < p) (m : ℕ) :
    Real.exp (m * Real.log p) = (p : ℝ) ^ m := by
  rw [Real.exp_nat_mul, Real.exp_log (by exact_mod_cast hp)]

lemma exp_err_bounds {x δ : ℝ} (hδ : δ ≤ 1) (hx : |x| ≤ δ) :
    1 - 2 * δ ≤ Real.exp x ∧ Real.exp x ≤ 1 + 2 * δ := by
  have h := Real.abs_exp_sub_one_le (hx.trans hδ)
  rw [abs_le] at h
  constructor <;> nlinarith [abs_nonneg x]

/- Interior approximation: `R = e^t` is close to a positive power of `p`. -/
lemma interior_approx {p : ℕ} (hp : p.Prime) {t δ : ℝ} {Z : ℤ} (hδ : δ ≤ 1) (ht : 1 < t)
    (h : |t - Z * Real.log p| ≤ δ) :
    1 ≤ Z.toNat ∧ |(p : ℝ) ^ (Z.toNat) - Real.exp t| ≤ 2 * δ * Real.exp t := by
  have hlp := log_prime_pos hp
  rw [abs_le] at h
  have hZpos : 0 < Z := by
    have : (0 : ℝ) < Z * Real.log p := by linarith
    have : (0 : ℝ) < Z := pos_of_mul_pos_left this hlp.le
    exact_mod_cast this
  have hZ : ((Z.toNat : ℕ) : ℝ) = Z := by
    have := Int.toNat_of_nonneg hZpos.le
    exact_mod_cast this
  refine ⟨by omega, ?_⟩
  rw [← exp_mul_log_nat hp.pos, hZ]
  have hx : |Z * Real.log p - t| ≤ δ := by rw [abs_le]; constructor <;> linarith
  obtain ⟨h1, h2⟩ := exp_err_bounds hδ hx
  have he : Real.exp (Z * Real.log p) = Real.exp t * Real.exp (Z * Real.log p - t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he, abs_le]
  have := Real.exp_pos t
  constructor <;> nlinarith

/- Boundary approximation: `j R` is close to `(s - 1/2) s^h`. -/
set_option maxHeartbeats 1600000 in
lemma boundary_approx {s j : ℕ} (hs : 3 ≤ s) (hj : 2 ≤ j) {t η δ Smax : ℝ} {Z : ℤ}
    (hη : 0 < η) (hηS : η * Smax ≤ 1 / 8) (hsS : (s : ℝ) ≤ Smax) (hδ0 : 0 ≤ δ)
    (hδη : 2 * δ ≤ η / 3) (hη1 : η ≤ 1) (ht : Real.log Smax + 2 ≤ t)
    (h : |t + Real.log j - Real.log ((s : ℝ) - 1 / 2) - Z * Real.log s| < δ) :
    1 ≤ Z.toNat ∧ ((s : ℝ) - 1) * (s : ℝ) ^ (Z.toNat) < (j - η) * Real.exp t ∧
      (j + η) * Real.exp t < (s : ℝ) ^ (Z.toNat + 1) := by
  have hs3 : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hlogs : 0 < Real.log s := Real.log_pos (by linarith)
  set w : ℝ := (s : ℝ) - 1 / 2 with hw
  have hw0 : 0 < w := by linarith
  have hlogw : Real.log w ≤ Real.log Smax := Real.log_le_log hw0 (by linarith)
  have hlogj : 0 ≤ Real.log j := Real.log_nonneg (by linarith)
  have hδ1 : δ ≤ 1 := by linarith
  rw [abs_lt] at h
  have hZpos : 0 < Z := by
    have : (0 : ℝ) < Z * Real.log s := by linarith
    have : (0 : ℝ) < Z := pos_of_mul_pos_left this hlogs.le
    exact_mod_cast this
  have hZ : ((Z.toNat : ℕ) : ℝ) = Z := by
    have := Int.toNat_of_nonneg hZpos.le
    exact_mod_cast this
  refine ⟨by omega, ?_⟩
  set P : ℝ := (s : ℝ) ^ (Z.toNat) with hP
  have hP0 : 0 < P := by positivity
  have hPe : P = Real.exp (Z * Real.log s) := by
    rw [hP, ← exp_mul_log_nat (by omega : 0 < s), hZ]
  set err := t + Real.log j - Real.log w - Z * Real.log s with herr
  have herr' : |err| ≤ δ := by rw [abs_le]; constructor <;> linarith
  obtain ⟨hE1, hE2⟩ := exp_err_bounds hδ1 herr'
  have hJ : (j : ℝ) * Real.exp t = w * P * Real.exp err := by
    rw [hPe]
    have : Real.exp t = Real.exp (Real.log w + Z * Real.log s + err - Real.log j) := by
      congr 1; rw [herr]; ring
    rw [this, Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log hw0,
      Real.exp_log (by linarith)]
    field_simp
  set R := Real.exp t
  have hR0 : 0 < R := Real.exp_pos t
  have hηw : η * w < 1 / 8 := by
    have h1 : η * (s : ℝ) ≤ η * Smax := mul_le_mul_of_nonneg_left hsS hη.le
    have h2 : η * w = η * s - η / 2 := by rw [hw]; ring
    linarith
  have hjR : 0 ≤ η * R * ((j : ℝ) / 2 - 1) := mul_nonneg (by positivity) (by linarith)
  have hw1 : (s : ℝ) - 1 < w * (1 - η) := by
    have e : w * (1 - η) = w - η * w := by ring
    rw [e]; linarith
  have hw2 : w * (1 + η) < (s : ℝ) := by
    have e : w * (1 + η) = w + η * w := by ring
    rw [e]; linarith
  have h3 : 1 - η ≤ (1 - 2 * δ) * (1 - η / 2) := by
    have e : (1 - 2 * δ) * (1 - η / 2) = 1 - η / 2 - 2 * δ + δ * η := by ring
    have : 0 ≤ δ * η := mul_nonneg hδ0 hη.le
    rw [e]; linarith
  have h3' : (1 + 2 * δ) * (1 + η / 2) ≤ 1 + η := by
    have e : (1 + 2 * δ) * (1 + η / 2) = 1 + η / 2 + 2 * δ + δ * η := by ring
    have : δ * η ≤ δ := mul_le_of_le_one_right hδ0 hη1
    rw [e]; linarith
  have hnn : 0 ≤ w * P * (1 - η / 2) := by
    have : 0 ≤ 1 - η / 2 := by linarith
    positivity
  have hnn' : 0 ≤ w * P * (1 + η / 2) := by positivity
  constructor
  · calc ((s : ℝ) - 1) * P < w * (1 - η) * P := mul_lt_mul_of_pos_right hw1 hP0
      _ ≤ w * ((1 - 2 * δ) * (1 - η / 2)) * P :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hw0.le) hP0.le
      _ = (w * P * (1 - η / 2)) * (1 - 2 * δ) := by ring
      _ ≤ (w * P * (1 - η / 2)) * Real.exp err := mul_le_mul_of_nonneg_left hE1 hnn
      _ = ((j : ℝ) * R) * (1 - η / 2) := by rw [hJ]; ring
      _ = (j - η) * R - η * R * ((j : ℝ) / 2 - 1) := by ring
      _ ≤ (j - η) * R := by linarith
  · calc (j + η) * R = (j : ℝ) * R * (1 + η / 2) - η * R * ((j : ℝ) / 2 - 1) := by ring
      _ ≤ (j : ℝ) * R * (1 + η / 2) := by linarith
      _ = (w * P * (1 + η / 2)) * Real.exp err := by rw [hJ]; ring
      _ ≤ (w * P * (1 + η / 2)) * (1 + 2 * δ) := mul_le_mul_of_nonneg_left hE2 hnn'
      _ = w * ((1 + 2 * δ) * (1 + η / 2)) * P := by ring
      _ ≤ w * (1 + η) * P :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3' hw0.le) hP0.le
      _ < (s : ℝ) * P := mul_lt_mul_of_pos_right hw2 hP0
      _ = (s : ℝ) ^ (Z.toNat + 1) := by rw [pow_succ, hP]; ring

/- ## The gap theorem -/

/- **Gap theorem**, from Kronecker's theorem and the fresh-frequency lemma: for every integer
`K ≥ 3` there are arbitrarily large `R` such that every integer `n ∈ [2R, KR]` has
`d_n < L_n`. -/
set_option maxHeartbeats 1600000 in
theorem gap_of_kronecker_fresh (hKr : KroneckerContinuous) (hF : FreshPrimes) (K : ℕ)
    (hK3 : 3 ≤ K) (X : ℝ) : ∃ R : ℝ, X ≤ R ∧ 0 < R ∧ ∀ n : ℕ, 2 * R ≤ n → (n : ℝ) ≤ K * R →
      (harmonic n).den < Erdos291.L n := by
  classical
  have hex : ∀ k : ℕ, ∃ p, p.Prime ∧ (2 ≤ k → PDiv p (harmonic k)) := by
    intro k
    by_cases hk : 2 ≤ k
    · obtain ⟨p, hp, hpd⟩ := exists_pdiv_harmonic hk; exact ⟨p, hp, fun _ => hpd⟩
    · exact ⟨2, Nat.prime_two, fun h => absurd h hk⟩
  choose pk hpk using hex
  obtain ⟨r, b, hb, hA⟩ := int_basis (fun k : Fin K => 1 / Real.log (pk k))
  choose A hA using hA
  obtain ⟨s, V, hs, hV, hVb, hVs⟩ := fresh_extend hF b hb (K + 1)
  -- constants
  set Smax : ℝ := ∑ j, (s j : ℝ) with hSmax
  have hsS : ∀ j, (s j : ℝ) ≤ Smax := fun j =>
    Finset.single_le_sum (f := fun j => (s j : ℝ)) (fun _ _ => by positivity) (Finset.mem_univ j)
  have hS3 : (3 : ℝ) ≤ Smax := le_trans (by exact_mod_cast (hs 0).2) (hsS 0)
  set η : ℝ := 1 / (8 * Smax) with hη
  have hη0 : 0 < η := by positivity
  have hηS : η * Smax ≤ 1 / 8 := le_of_eq (by rw [hη]; field_simp)
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]; linarith
  have hη2 : η < 1 / 2 := by
    rw [hη, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hK0 : (0 : ℝ) < K := by positivity
  have hK3r : (3 : ℝ) ≤ K := by exact_mod_cast hK3
  set δ : ℝ := η / (2 * K) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have h2δ : 2 * δ = η / K := by rw [hδ]; field_simp
  have hδη : 2 * δ ≤ η / 3 := by
    rw [h2δ]; exact div_le_div_of_nonneg_left hη0.le (by norm_num) hK3r
  have hδ1 : δ ≤ 1 := by
    have : η / 3 ≤ 1 / 3 := by linarith
    linarith
  set Cp : ℝ := ∑ k : Fin K, (∑ i, |(A k i : ℝ)| + 1) * Real.log (pk k) with hCp
  have hCp0 : 0 ≤ Cp := Finset.sum_nonneg fun k _ =>
    mul_nonneg (by positivity) (log_prime_pos (hpk k).1).le
  set Cs : ℝ := ∑ j, Real.log (s j) with hCs
  have hCs0 : 0 ≤ Cs := Finset.sum_nonneg fun j _ => (log_prime_pos (hs j).1).le
  set ε : ℝ := δ / (1 + Cp + Cs) with hε
  have hδpos : 0 < δ := by positivity
  have hεpos : 0 < ε := by positivity
  have hεCp : ε * Cp ≤ δ := by
    rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  have hεCs : ε * Cs ≤ δ := by
    rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  let θ : Fin (r + (K + 1)) → ℝ := Fin.addCases (fun _ => 0)
    (fun j => (Real.log ((s j : ℝ) - 1 / 2) - Real.log ((j : ℕ) : ℝ)) / Real.log (s j))
  obtain ⟨t, ht, hz⟩ := hKr (Fin (r + (K + 1))) V θ hV ε hεpos (max X (Real.log Smax + 2))
  choose z hz using hz
  have htX : X ≤ t := le_trans (le_max_left _ _) ht
  have htS : Real.log Smax + 2 ≤ t := le_trans (le_max_right _ _) ht
  have hlogS : 0 < Real.log Smax := Real.log_pos (by linarith)
  have ht1 : 1 < t := by linarith
  -- interior exponents
  let Zk : Fin K → ℤ := fun k => ∑ i, A k i * z (Fin.castAdd (K + 1) i)
  have hZk : ∀ k : Fin K, |t - Zk k * Real.log (pk k)| ≤ δ := by
    intro k
    have hlp := log_prime_pos (hpk k).1
    have h1 : |t * (1 / Real.log (pk k)) - Zk k| ≤ ε * ∑ i, |(A k i : ℝ)| := by
      rw [hA k]
      have : t * ∑ i, (A k i : ℝ) * b i - (Zk k : ℝ) =
          ∑ i, (A k i : ℝ) * (t * b i - z (Fin.castAdd (K + 1) i)) := by
        simp only [Zk]; push_cast
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      have hzi := hz (Fin.castAdd (K + 1) i)
      rw [hVb i] at hzi
      simp only [θ, Fin.addCases_left, sub_zero] at hzi
      rw [mul_comm ε]
      exact mul_le_mul_of_nonneg_left hzi.le (abs_nonneg _)
    have e : t - Zk k * Real.log (pk k) =
        Real.log (pk k) * (t * (1 / Real.log (pk k)) - Zk k) := by
      field_simp
    have hterm : (∑ i, |(A k i : ℝ)|) * Real.log (pk k) ≤ Cp := by
      calc _ ≤ (∑ i, |(A k i : ℝ)| + 1) * Real.log (pk k) := by nlinarith
        _ ≤ Cp := Finset.single_le_sum
            (f := fun k : Fin K => (∑ i, |(A k i : ℝ)| + 1) * Real.log (pk k))
            (fun k _ => mul_nonneg (by positivity) (log_prime_pos (hpk k).1).le)
            (Finset.mem_univ k)
    rw [e, abs_mul, abs_of_pos hlp]
    calc Real.log (pk k) * |t * (1 / Real.log (pk k)) - Zk k|
        ≤ Real.log (pk k) * (ε * ∑ i, |(A k i : ℝ)|) := mul_le_mul_of_nonneg_left h1 hlp.le
      _ = ε * ((∑ i, |(A k i : ℝ)|) * Real.log (pk k)) := by ring
      _ ≤ ε * Cp := mul_le_mul_of_nonneg_left hterm hεpos.le
      _ ≤ δ := hεCp
  -- boundary exponents
  have hZj : ∀ j : Fin (K + 1), |t + Real.log ((j : ℕ) : ℝ) - Real.log ((s j : ℝ) - 1 / 2) -
      z (Fin.natAdd r j) * Real.log (s j)| < δ := by
    intro j
    have hls := log_prime_pos (hs j).1
    have hzj := hz (Fin.natAdd r j)
    rw [hVs j] at hzj
    simp only [θ, Fin.addCases_right] at hzj
    have e : t + Real.log ((j : ℕ) : ℝ) - Real.log ((s j : ℝ) - 1 / 2) -
        z (Fin.natAdd r j) * Real.log (s j) = Real.log (s j) * (t * (1 / Real.log (s j)) -
        (Real.log ((s j : ℝ) - 1 / 2) - Real.log ((j : ℕ) : ℝ)) / Real.log (s j) -
        z (Fin.natAdd r j)) := by
      field_simp; ring
    have hterm : Real.log (s j) ≤ Cs :=
      Finset.single_le_sum (f := fun j => Real.log (s j))
        (fun j _ => (log_prime_pos (hs j).1).le) (Finset.mem_univ j)
    rw [e, abs_mul, abs_of_pos hls]
    calc _ < Real.log (s j) * ε := mul_lt_mul_of_pos_left hzj hls
      _ ≤ Cs * ε := mul_le_mul_of_nonneg_right hterm hεpos.le
      _ ≤ δ := by rw [mul_comm]; exact hεCs
  -- assemble
  refine ⟨Real.exp t, le_trans htX (by linarith [Real.add_one_le_exp t]), Real.exp_pos t, ?_⟩
  intro n hn1 hn2
  refine cover hK3 (Real.exp_pos t) hη0 hη2 pk (fun k hk _ => ⟨(hpk k).1, (hpk k).2 hk⟩)
    (fun k => if h : k < K then (Zk ⟨k, h⟩).toNat else 0) ?_
    (fun j => if h : j < K + 1 then s ⟨j, h⟩ else 3) ?_
    (fun j => if h : j < K + 1 then (z (Fin.natAdd r ⟨j, h⟩)).toNat else 0) ?_ n hn1 hn2
  · intro k hk2 hkK
    simp only [hkK, ↓reduceDIte]
    obtain ⟨h1, h2⟩ := interior_approx (hpk k).1 hδ1 ht1 (hZk ⟨k, hkK⟩)
    refine ⟨h1, h2.trans (le_of_eq ?_)⟩
    rw [h2δ]
  · intro j hj2 hjK
    have hj : j < K + 1 := by omega
    simp only [hj, ↓reduceDIte]
    exact hs ⟨j, hj⟩
  · intro j hj2 hjK
    have hj : j < K + 1 := by omega
    simp only [hj, ↓reduceDIte]
    exact boundary_approx (hs ⟨j, hj⟩).2 hj2 hη0 hηS (hsS _) hδ0 hδη hη1 htS (hZj ⟨j, hj⟩)

/- ## Main results -/

private lemma den_eq_of_gcd {n : ℕ} (h : Nat.gcd (Erdos291.a n) (Erdos291.L n) = 1) :
    (harmonic n).den = Erdos291.L n := by
  have hl := Nat.pos_of_ne_zero (lcmUpTo_ne_zero n)
  have he : harmonic n = (Erdos291.a n : ℚ) / (Erdos291.L n : ℚ) := by
    rw [eq_div_iff (by positivity : (Erdos291.L n:ℚ) ≠ 0), harmonic_eq_sum_Icc, sum_mul,
      Erdos291.a, Nat.cast_sum]
    apply sum_congr rfl
    intro i hi
    obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
    rw [Nat.cast_div (dvd_lcmUpTo hi1 hi2) (by positivity), div_eq_mul_inv, mul_comm]
  have hcop : (Erdos291.a n : ℤ).natAbs.Coprime (Erdos291.L n : ℤ).natAbs := by
    simpa [Nat.Coprime] using h
  have hd := Rat.den_div_eq_of_coprime (by positivity : (0 : ℤ) < Erdos291.L n) hcop
  rw [he]
  simpa using hd

noncomputable def fullDenCount (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.gcd (Erdos291.a n) (Erdos291.L n) = 1)).card

/- The weaker, eventual form of Shiu's two bounds. -/
def ShiuConjectureEventually : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
    c * x / Real.log x ≤ fullDenCount x ∧ (fullDenCount x : ℝ) ≤ C * x / Real.log x

lemma fullDenCount_eq_of_gap {R : ℝ} {K : ℕ} (hR : 0 < R) (hK : 2 ≤ K)
    (hgap : ∀ n : ℕ, 2 * R ≤ n → (n : ℝ) ≤ K * R → (harmonic n).den < Erdos291.L n) :
    fullDenCount (K * R) = fullDenCount (2 * R) := by
  unfold fullDenCount
  congr 1
  have hmono : ⌊2 * R⌋₊ ≤ ⌊(K : ℝ) * R⌋₊ := Nat.floor_le_floor (by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    nlinarith)
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, ?_⟩, h3⟩
    by_contra hlt
    push Not at hlt
    have hgt : 2 * R < n := Nat.lt_of_floor_lt hlt
    have hle : (n : ℝ) ≤ K * R := by
      have := Nat.floor_le (show (0 : ℝ) ≤ K * R by positivity)
      have h2' : (n : ℝ) ≤ ⌊(K : ℝ) * R⌋₊ := by exact_mod_cast h2
      linarith
    exact (hgap n hgt.le hle).ne (den_eq_of_gcd h3)
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, h2.trans hmono⟩, h3⟩

/- **Shiu's two bounds fail**, even in their eventual form. -/
set_option maxHeartbeats 1600000 in
theorem not_shiuConjectureEventually (hF : FreshPrimes) :
    ¬ ShiuConjectureEventually := by
  rintro ⟨c, C, hc, hC, X₀, hX⟩
  set K : ℕ := max 3 (⌈4 * C / c⌉₊ + 1) with hK
  have hK3 : 3 ≤ K := le_max_left _ _
  have hKr : 4 * C / c < K := by
    have h1 : 4 * C / c ≤ (⌈4 * C / c⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈4 * C / c⌉₊ + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast le_max_right _ _
    push_cast at h2
    linarith
  have hcK : 4 * C < c * K := by
    rw [div_lt_iff₀ hc] at hKr; linarith
  obtain ⟨R, hXR, hR, hgap⟩ := gap_of_kronecker_fresh kronecker hF K hK3 (max X₀ ((K : ℝ) + 1))
  have hRK : (K : ℝ) + 1 ≤ R := le_trans (le_max_right _ _) hXR
  have hRX : X₀ ≤ R := le_trans (le_max_left _ _) hXR
  have hK0 : (3 : ℝ) ≤ K := by exact_mod_cast hK3
  have hcount := fullDenCount_eq_of_gap hR (by omega) hgap
  obtain ⟨h1, -⟩ := hX (K * R) (by nlinarith)
  obtain ⟨-, h2⟩ := hX (2 * R) (by linarith)
  rw [hcount] at h1
  have hlt := h1.trans h2
  set a := Real.log (K * R) with ha
  set b := Real.log (2 * R) with hb
  have hb0 : 0 < b := Real.log_pos (by linarith)
  have ha0 : 0 < a := Real.log_pos (by nlinarith)
  have hab : a < 2 * b := by
    have : (K : ℝ) * R < (2 * R) ^ 2 := by nlinarith
    have h := Real.log_lt_log (by positivity) this
    rw [Real.log_pow] at h
    push_cast at h
    rw [ha, hb]; linarith
  rw [div_le_div_iff₀ ha0 hb0] at hlt
  -- c K R b < 2 C R a < 4 C R b
  have h3 : C * (2 * R) * a < C * (2 * R) * (2 * b) :=
    mul_lt_mul_of_pos_left hab (by positivity)
  have h4 : c * K * (R * b) < 4 * C * (R * b) := by nlinarith
  have h5 : c * K < 4 * C := lt_of_mul_lt_mul_right h4 (by positivity)
  linarith

/-
以下证明 FreshPrimes，只用到素数分解唯一性、初等消元和指数函数的级数展开。

设 x 是一族乘法群中的点。Sep 要求任意两点之商的不同单项式取值互异。
对至少含两个单项式的不可约多项式，分别用两点缩放变量所得的多项式互不相伴。
将两者看成首个变量的一元多项式，结式给出投影后必须满足的非零方程。
-/
section Elimination
open MvPolynomial
private abbrev MP (n : ℕ) : Type := MvPolynomial (Fin n) ℝ

set_option maxHeartbeats 1600000 in
private lemma res_nonzero {R : Type} [CommRing R] [IsDomain R]
    (f g : Polynomial R) (hp : Prime f) (hg : ¬ f ∣ g) :
    f.resultant g f.natDegree g.natDegree ≠ 0 := by
  classical
  let b := ((Polynomial.degreeLT.basis R f.natDegree).prod
    (Polynomial.degreeLT.basis R g.natDegree)).reindex finSumFinEquiv
  let c := Polynomial.degreeLT.basis R (f.natDegree + g.natDegree)
  let L := Polynomial.sylvesterMap f g le_rfl le_rfl
  intro h
  have h' : (L.toMatrix b c).det = 0 := by
    rw [show L.toMatrix b c = _ from Polynomial.toMatrix_sylvesterMap' f g le_rfl le_rfl]
    exact h
  obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h'
  obtain ⟨⟨p,q⟩,rfl⟩ := b.equivFun.surjective v
  have hz : L (p,q) = 0 := by
    apply c.equivFun.injective
    rw [map_zero]
    exact (LinearMap.toMatrix_mulVec_repr b c L (p,q)).symm.trans he
  have h0 : f * q.val + g * p.val = 0 := congrArg Subtype.val hz
  have hd : f ∣ (p.val : Polynomial R) := by
    apply (hp.dvd_or_dvd (show f ∣ g * p.val from ?_)).resolve_left hg
    rw [eq_neg_of_add_eq_zero_right h0]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  have hp0 : p.val = 0 := by
    by_contra hn
    have hlt := Polynomial.mem_degreeLT.mp p.property
    have hle := Polynomial.degree_le_of_dvd hd hn
    rw [Polynomial.degree_eq_natDegree hp.ne_zero] at hle
    exact (not_lt.mpr hle) hlt
  have hq0 : q.val = 0 := by
    rw [hp0, mul_zero, add_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left hp.ne_zero
  exact hv (by rw [show p = 0 from Subtype.ext hp0, show q = 0 from Subtype.ext hq0]
               exact map_zero b.equivFun)

private lemma deg_bound {n : ℕ} (p : MP (n+1)) :
    (finSuccEquiv ℝ n p).natDegree ≤ p.totalDegree ∧
    ∀ i, ((finSuccEquiv ℝ n p).coeff i).totalDegree ≤ p.totalDegree := by
  constructor
  · by_cases h : finSuccEquiv ℝ n p = 0
    · simp [h]
    have hn := totalDegree_coeff_finSuccEquiv_add_le p _
      (show (finSuccEquiv ℝ n p).coeff (finSuccEquiv ℝ n p).natDegree ≠ 0 from
        Polynomial.leadingCoeff_ne_zero.mpr h)
    omega
  · intro i
    by_cases h : (finSuccEquiv ℝ n p).coeff i = 0
    · simp [h]
    exact (Nat.le_add_right ..).trans (totalDegree_coeff_finSuccEquiv_add_le p i h)

set_option maxHeartbeats 1600000 in
private lemma project {n D : ℕ} (p q : MP (n+1)) (hp : Prime p) (hnd : ¬ p ∣ q)
    (hpD : p.totalDegree ≤ D) (hqD : q.totalDegree ≤ D) :
    ∃ h : MP n, h ≠ 0 ∧ h.totalDegree ≤ (D+D)*D ∧
      ∀ x, eval x p = 0 → eval x q = 0 → eval (fun i => x i.succ) h = 0 := by
  classical
  let e := finSuccEquiv ℝ n
  let f := e p
  let g := e q
  have hf : Prime f := (MulEquiv.prime_iff e.toMulEquiv).mpr hp
  have hg : ¬ f ∣ g := fun h => hnd ((map_dvd_iff e).mp h)
  have h1 := deg_bound p
  have h2 := deg_bound q
  have hm : f.natDegree ≤ D := h1.1.trans hpD
  have hn : g.natDegree ≤ D := h2.1.trans hqD
  by_cases h0 : f.natDegree = 0
  · refine ⟨f.coeff 0, ?_, ?_, ?_⟩
    · rw [← h0]; exact Polynomial.leadingCoeff_ne_zero.mpr hf.ne_zero
    · exact ((h1.2 0).trans hpD).trans (by cases D <;> nlinarith)
    · intro x hx _
      have hx' : eval (Fin.cons (x 0) (fun i => x i.succ) : Fin (n+1) → ℝ) p = 0 := by
        rw [show (Fin.cons (x 0) (fun i => x i.succ) : Fin (n+1) → ℝ) = x by
          funext j; induction j using Fin.cases <;> simp]; exact hx
      rw [eval_eq_eval_mv_eval', show finSuccEquiv ℝ n p = f from rfl,
        Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.map_C, Polynomial.eval_C] at hx'
      exact hx'
  refine ⟨_, res_nonzero f g hf hg, ?_, ?_⟩
  · rw [Polynomial.resultant, Matrix.det_apply]
    apply totalDegree_finsetSum_le
    intro σ _
    refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd ..).trans ?_)
    apply le_trans (b := ∑ _i : Fin (f.natDegree + g.natDegree), D)
    · apply Finset.sum_le_sum
      intro i _
      rw [Polynomial.sylvester, Matrix.of_apply]
      induction i using Fin.addCases <;> simp only [Fin.addCases_left, Fin.addCases_right] <;>
        split_ifs
      · exact (h2.2 _).trans hqD
      · simp
      · exact (h1.2 _).trans hpD
      · simp
    · simpa using Nat.mul_le_mul_right D (Nat.add_le_add hm hn)
  · intro x hx hy
    obtain ⟨u,v,_,_,hu⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (.inl h0)
    let a := eval (fun i : Fin n => x i.succ)
    let E := (Polynomial.evalRingHom (x 0)).comp (Polynomial.mapRingHom a)
    have ee (t : MP (n+1)) : E (e t) = eval x t := by
      change Polynomial.eval _ (Polynomial.map _ (finSuccEquiv ℝ n t)) = _
      rw [← eval_eq_eval_mv_eval']
      congr 2
      funext j
      induction j using Fin.cases <;> simp
    have hh := congrArg E hu
    rw [map_add, map_mul, map_mul, show E f = _ from ee p, show E g = _ from ee q,
      hx, hy, zero_mul, zero_mul, add_zero] at hh
    simpa [E, a] using hh.symm

variable {n : ℕ}
private def dil (x : Fin n → ℝ) : MP n →ₐ[ℝ] MP n :=
  aeval (fun i => C (x i) * X i)

private lemma dil_eval (x y : Fin n → ℝ) (p : MP n) :
    eval y (dil x p) = eval (x*y) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [dil]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp]; simp [dil]

private lemma dil_coeff (x : Fin n → ℝ) (p : MP n) (m : Fin n →₀ ℕ) :
    coeff m (dil x p) = coeff m p * ∏ i, x i ^ m i := by
  classical
  have hm (w : Fin n →₀ ℕ) (a : ℝ) :
      dil x (monomial w a) = monomial w (a * ∏ i, x i ^ w i) := by
    rw [dil, aeval_monomial, Finsupp.prod_pow, monomial_eq, Finsupp.prod_pow,
      map_mul, map_prod]
    simp only [algebraMap_eq, mul_pow, map_pow, prod_mul_distrib, mul_assoc]
  conv_lhs => rw [as_sum p]
  rw [map_sum, coeff_sum]
  simp only [hm, coeff_monomial, sum_ite_eq', mem_support_iff]
  split <;> simp_all

private lemma dil_deg (x : Fin n → ℝ) (p : MP n) :
    (dil x p).totalDegree ≤ p.totalDegree := by
  apply totalDegree_le_of_support_subset
  intro m hm
  rw [mem_support_iff, dil_coeff] at hm
  exact mem_support_iff.mpr (left_ne_zero_of_mul hm)

private lemma dil_inv (x : Fin n → ℝ) (hx : ∀ i, x i ≠ 0) (p : MP n) :
    dil x⁻¹ (dil x p) = p := by
  ext m
  simp only [dil_coeff, mul_assoc, ← prod_mul_distrib, ← mul_pow, Pi.inv_apply,
    mul_inv_cancel₀ (hx _), one_pow, prod_const_one, mul_one]

private lemma dil_prime (x : Fin n → ℝ) (hx : ∀ i, x i ≠ 0) {p : MP n} (h : Prime p) :
    Prime (dil x p) := by
  let e : MP n ≃ₐ[ℝ] MP n :=
    AlgEquiv.ofAlgHom (dil x) (dil x⁻¹)
      (by apply AlgHom.ext; intro q; change dil x (dil x⁻¹ q) = q; simpa only [inv_inv] using dil_inv x⁻¹ (fun i => inv_ne_zero (hx i)) q)
      (by apply AlgHom.ext; intro q; exact dil_inv x hx q)
  exact (MulEquiv.prime_iff e).mpr h

private def Sep {ι : Type} (x : ι → Fin n → ℝ) : Prop :=
  (∀ a i, x a i ≠ 0) ∧ ∀ a b, a ≠ b →
    Function.Injective (fun m : Fin n →₀ ℕ => ∏ i, (x a i / x b i) ^ m i)

private lemma dil_nd {ι : Type} {x : ι → Fin n → ℝ} (hx : Sep x)
    {a b : ι} (hab : a ≠ b) {p : MP n} (hp : Prime p) (hc : 1 < p.support.card) :
    ¬ dil (x a) p ∣ dil (x b) p := by
  intro h
  obtain ⟨u,hu⟩ := (dil_prime _ (hx.1 a) hp).irreducible.associated_of_dvd
    (dil_prime _ (hx.1 b) hp).irreducible h
  obtain ⟨c,hc',hc''⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  rw [hc'', mul_comm] at hu
  have he (m) (hm : m ∈ p.support) :
      (∏ i, (x a i / x b i) ^ m i) = c⁻¹ := by
    have hi := congrArg (coeff m) hu
    rw [coeff_C_mul, dil_coeff, dil_coeff, mul_left_comm] at hi
    have hk := mul_left_cancel₀ (mem_support_iff.mp hm) hi
    simp only [div_pow, prod_div_distrib]
    rw [div_eq_iff (prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hx.1 b i)), ← hk,
      inv_mul_cancel_left₀ hc'.ne_zero]
  exact (not_le.mpr hc) (card_le_one.mpr fun m hm k hk =>
    hx.2 a b hab ((he m hm).trans (he k hk).symm))

/- 把每对缩放的消元多项式相乘。在乘积的非零点上，每个素因子至多排除一个缩放。 -/
set_option maxHeartbeats 1600000 in
private lemma prime_filter {D : ℕ} {ι : Type} (B : Finset ι)
    {x : ι → Fin (n+1) → ℝ} (hx : Sep x) (p : MP (n+1)) (hp : Prime p)
    (hd : p.totalDegree ≤ D) :
    ∃ h : MP n, h ≠ 0 ∧ h.totalDegree ≤ B.card * B.card * ((D+D)*D) ∧
      ∀ y : Fin (n+1) → ℝ, (∀ i, y i ≠ 0) → eval (fun i => y i.succ) h ≠ 0 →
        (B.filter fun a => eval (x a * y) p = 0).card ≤ 1 := by
  classical
  by_cases hc : 1 < p.support.card
  · have pair (t : ι × ι) : ∃ h : MP n, h ≠ 0 ∧ h.totalDegree ≤ (D+D)*D ∧
        ∀ y : Fin (n+1) → ℝ, eval (x t.1 * y) p = 0 → eval (x t.2 * y) p = 0 →
          eval (fun i => y i.succ) h ≠ 0 → t.1 = t.2 := by
      by_cases ht : t.1 = t.2
      · exact ⟨1, one_ne_zero, by simp, fun _ _ _ _ => ht⟩
      obtain ⟨h,h0,hD,he⟩ := project _ _ (dil_prime _ (hx.1 _) hp)
        (dil_nd hx ht hp hc) ((dil_deg ..).trans hd) ((dil_deg ..).trans hd)
      exact ⟨h,h0,hD,fun y h1 h2 hn => (hn (he y (by rwa [dil_eval]) (by rwa [dil_eval]))).elim⟩
    choose h h0 hD he using pair
    refine ⟨∏ t ∈ B ×ˢ B, h t, prod_ne_zero_iff.mpr fun t _ => h0 t, ?_, ?_⟩
    · refine (totalDegree_finsetProd ..).trans ((sum_le_sum (fun t _ => hD t)).trans ?_)
      simp
    · intro y _ hy
      rw [map_prod, prod_ne_zero_iff] at hy
      refine card_le_one.mpr ?_
      intro a ha b hb
      obtain ⟨ha,h1⟩ := mem_filter.mp ha
      obtain ⟨hb,h2⟩ := mem_filter.mp hb
      exact he (a,b) y h1 h2 (hy _ (mem_product.mpr ⟨ha,hb⟩))
  · have hpos : 0 < p.support.card := card_pos.mpr (support_nonempty.mpr hp.ne_zero)
    obtain ⟨m,hm⟩ := card_eq_one.mp (show p.support.card = 1 by omega)
    have hp' := as_sum p
    rw [hm, sum_singleton] at hp'
    refine ⟨1, one_ne_zero, by simp, ?_⟩
    intro y hy _
    apply card_le_one.mpr
    intro a ha
    have h := (mem_filter.mp ha).2
    rw [hp', eval_monomial, Finsupp.prod_pow] at h
    have hm' := mem_support_iff.mp (show m ∈ p.support by simp [hm])
    exact (mul_ne_zero hm' (prod_ne_zero_iff.mpr fun i _ =>
      pow_ne_zero _ (mul_ne_zero (hx.1 a i) (hy i))) h).elim

set_option maxHeartbeats 1600000 in
private lemma filter_bound {D : ℕ} {ι : Type} (B : Finset ι)
    {x : ι → Fin (n+1) → ℝ} (hx : Sep x) (p : MP (n+1)) (hp : p ≠ 0)
    (hd : p.totalDegree ≤ D) :
    ∃ h : MP n, h ≠ 0 ∧ h.totalDegree ≤ p.totalDegree * (B.card * B.card * ((D+D)*D)) ∧
      ∀ y : Fin (n+1) → ℝ, (∀ i, y i ≠ 0) → eval (fun i => y i.succ) h ≠ 0 →
        (B.filter fun a => eval (x a * y) p = 0).card ≤ p.totalDegree := by
  classical
  induction p using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => contradiction
  | h₂ p hu =>
    refine ⟨1, one_ne_zero, by simp, ?_⟩
    intro y _ _
    have he (a : ι) := (hu.map (eval (x a * y))).ne_zero
    simp [he]
  | h₃ p q hp0 hq ih =>
    rw [totalDegree_mul_of_isDomain hq.ne_zero hp0] at hd ⊢
    have hq1 : 1 ≤ q.totalDegree := by
      by_contra! h
      have he := totalDegree_eq_zero_iff_eq_C.mp (show q.totalDegree = 0 by omega)
      have hn : coeff 0 q ≠ 0 := by
        intro h0; rw [h0, map_zero] at he; exact hq.ne_zero he
      exact hq.not_isUnit (he.symm ▸ (isUnit_iff_ne_zero.mpr hn).map C)
    obtain ⟨g,hg,hgd,hge⟩ := ih hp0 (by omega)
    obtain ⟨f,hf,hfd,hfe⟩ := prime_filter (D := D) B hx q hq (by omega)
    refine ⟨f*g, mul_ne_zero hf hg, ?_, ?_⟩
    · rw [add_mul]
      exact (totalDegree_mul ..).trans (Nat.add_le_add
        (hfd.trans (Nat.le_mul_of_pos_left _ hq1)) hgd)
    · intro y hy hfg
      rw [map_mul, mul_ne_zero_iff] at hfg
      have h1 := hfe y hy hfg.1
      have h2 := hge y hy hfg.2
      simp only [map_mul, mul_eq_zero, filter_or]
      exact (card_union_le ..).trans (Nat.add_le_add (h1.trans hq1) h2)

/- 若当前次数至多 S^a，每一步取 D+1 个缩放，投影后次数至多 S^(5a+3)。
room 给出足够的生成元数。每次仅把一个边长为 S 的盒子加到已有的指数向量上。 -/
private def room : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, a => a+1 + room d (5*a+3)

private lemma room_step {S a D : ℕ} (hs : 2 ≤ S) (hd : D ≤ S^a) :
    D * ((D+1) * (D+1) * ((D+D)*D)) ≤ S^(5*a+3) := by
  have h1 : D+D ≤ S^(a+1) := by
    rw [pow_succ, ← two_mul, mul_comm 2]; exact Nat.mul_le_mul hd hs
  have h2 : D+1 ≤ S^(a+1) := by
    have : 0 < S^a := by positivity
    rw [pow_succ]
    exact (show D+1 ≤ S^a * 2 by omega).trans (Nat.mul_le_mul_left _ hs)
  refine (Nat.mul_le_mul hd (Nat.mul_le_mul (Nat.mul_le_mul h2 h2)
    (Nat.mul_le_mul h1 hd))).trans ?_
  simp only [← pow_add]
  exact le_of_eq (congrArg (S ^ ·) (by omega))

set_option maxHeartbeats 1600000 in
private lemma nonzero_grid {m a S : ℕ} (hs : 2 ≤ S) (hm : room n a ≤ m)
    (T : (Fin m → ℕ) → Fin n → ℝ)
    (h0 : ∀ v i, T v i ≠ 0) (hadd : ∀ v w, T (v+w) = T v * T w)
    (hsep : Sep (fun v : Fin m → Fin S => T (fun i => (v i).val)))
    (p : MP n) (hp : p ≠ 0) (hd : p.totalDegree ≤ S^a) :
    ∃ v, (∀ j, v j ≤ n*S) ∧ eval (T v) p ≠ 0 := by
  classical
  induction n generalizing a with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    have he : p = C (coeff 0 p) := by
      ext m
      have : m = 0 := by ext i; exact Fin.elim0 i
      subst m; simp
    intro h
    rw [he, eval_C] at h
    rw [h, map_zero] at he
    exact hp he
  | succ n ih =>
    rw [room] at hm
    let x := fun v : Fin m → Fin S => T (fun i => (v i).val)
    let D := p.totalDegree
    have hc : D+1 ≤ (univ : Finset (Fin m → Fin S)).card := by
      simp only [card_univ, Fintype.card_fun, Fintype.card_fin]
      have h1 : S^a < S^m := pow_lt_pow_right₀ (by omega) (by omega)
      exact hd.trans_lt h1
    obtain ⟨B,_,hB⟩ := exists_subset_card_eq hc
    obtain ⟨h,hh,hdeg,hf⟩ := filter_bound (D := D) B hsep p hp le_rfl
    rw [hB] at hdeg
    let U := fun v (i : Fin n) => T v i.succ
    have hs' : Sep (fun v : Fin m → Fin S => U (fun i => (v i).val)) := by
      refine ⟨fun v i => h0 _ _, ?_⟩
      intro v w hvw r s hrs
      have he : r.cons 0 = s.cons 0 := by
        apply hsep.2 v w hvw
        simpa only [Fin.prod_univ_succ, Finsupp.cons_zero, Finsupp.cons_succ, pow_zero, one_mul]
          using hrs
      simpa using congrArg Finsupp.tail he
    obtain ⟨v,hv,hne⟩ := ih (a := 5*a+3) (by omega) U (fun _ _ => h0 _ _)
      (by intro u v; funext i; simp [U, hadd]) hs' h hh (hdeg.trans (room_step hs hd))
    have hb := hf (T v) (h0 v) hne
    have hh' : ∃ w ∈ B, eval (x w * T v) p ≠ 0 := by
      by_contra! hn
      rw [filter_eq_self.mpr hn, hB] at hb
      exact Nat.not_succ_le_self _ hb
    obtain ⟨w,_,hw⟩ := hh'
    refine ⟨(fun i => (w i).val) + v, ?_, by rw [hadd]; exact hw⟩
    intro j
    simp only [Pi.add_apply, Nat.succ_mul]
    have := hv j
    have := (w j).isLt
    omega

end Elimination

/- 对指数级数按坐标截断。将自变量的绝对值加倍后，尾项至少多出因子 2^T。 -/
section Approximation
open Filter Real
private def approxExp (T : ℕ) (x : ℝ) := ∑ i ∈ range T, x^i / i.factorial

private lemma approxBound (T : ℕ) (x : ℝ) : |approxExp T x| ≤ exp (2*|x|) := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  simp only [abs_div, abs_pow, Nat.abs_cast]
  exact (sum_le_exp_of_nonneg (abs_nonneg x) T).trans (exp_le_exp.mpr (by linarith [abs_nonneg x]))

private lemma approxDiff (T : ℕ) (x : ℝ) :
    |exp x - approxExp T x| * 2^T ≤ exp (2*|x|) := by
  have ht : Tendsto (fun n => approxExp n x) atTop (nhds (exp x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp x).tendsto_sum_nat
  apply le_of_tendsto (((ht.sub_const (approxExp T x)).abs).mul_const ((2:ℝ)^T))
  filter_upwards [eventually_ge_atTop T] with k hk
  change |approxExp k x - approxExp T x| * 2^T ≤ _
  unfold approxExp
  rw [sum_range_sub_sum_range hk]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity)).trans ?_
  rw [sum_mul]
  refine le_trans ?_ (sum_le_exp_of_nonneg (by positivity : 0 ≤ 2*|x|) k)
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_)
  · intro i hi
    have hi' := (mem_filter.mp hi).2
    rw [abs_div, abs_pow, Nat.abs_cast, div_mul_eq_mul_div, mul_pow, mul_comm (|x|^i)]
    gcongr
    norm_num
  · intros; positivity

set_option maxHeartbeats 1600000 in
private lemma prodDiff {d : ℕ} (x : Fin d → ℝ) (s : Finset (Fin d)) (T : ℕ) :
    |(∏ i ∈ s, exp (x i)) - ∏ i ∈ s, approxExp T (x i)| * 2^T ≤
      (s.card : ℝ) * ∏ i ∈ s, exp (2*|x i|) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, prod_insert hi, card_insert_of_notMem hi, Nat.cast_add,
      Nat.cast_one]
    let a := ∏ j ∈ s, exp (x j)
    let b := ∏ j ∈ s, approxExp T (x j)
    let c := ∏ j ∈ s, exp (2*|x j|)
    have ha : |a| ≤ c := by
      unfold a; rw [abs_prod]
      exact prod_le_prod (fun _ _ => abs_nonneg _) fun j _ =>
        (abs_of_pos (exp_pos _)).le.trans (exp_le_exp.mpr (by linarith [le_abs_self (x j),abs_nonneg (x j)]))
    change |exp (x i)*a - approxExp T (x i)*b| * 2^T ≤ (_+1)*(exp _*c)
    rw [show exp (x i)*a - approxExp T (x i)*b =
      (exp (x i)-approxExp T (x i))*a + approxExp T (x i)*(a-b) by ring]
    refine (mul_le_mul_of_nonneg_right (abs_add_le ..) (by positivity)).trans ?_
    rw [add_mul, abs_mul, abs_mul, mul_right_comm, mul_assoc (|approxExp T (x i)|)]
    calc
      _ ≤ exp (2*|x i|)*c + exp (2*|x i|)*((s.card : ℝ)*c) :=
        add_le_add (mul_le_mul (approxDiff ..) ha (abs_nonneg _) (exp_pos _).le)
          (mul_le_mul (approxBound ..) ih (by positivity) (exp_pos _).le)
      _ = _ := by ring

private def moments {d T : ℕ} (u : Fin d → ℝ) (k : Fin d → Fin T) : ℝ :=
  ∏ i, (u i) ^ (k i).val / (k i).val.factorial

private def weights {d T : ℕ} (v : Fin d → ℝ) (k : Fin d → Fin T) : ℝ :=
  ∏ i, (v i) ^ (k i).val

private lemma approxProd {d T : ℕ} (u v : Fin d → ℝ) :
    (∏ i, approxExp T (u i*v i)) =
      ∑ k : Fin d → Fin T, moments u k * weights v k := by
  simp only [approxExp, ← Fin.sum_univ_eq_sum_range, Fintype.prod_sum, moments, weights,
    ← prod_mul_distrib, mul_pow, div_mul_eq_mul_div]

private lemma momentBound {d T : ℕ} (u : Fin d → ℝ) (k : Fin d → Fin T) :
    |moments u k| ≤ exp (∑ i, 2*|u i|) := by
  rw [moments, abs_prod, exp_sum]
  apply prod_le_prod (fun _ _ => abs_nonneg _)
  intro i _
  rw [abs_div, abs_pow, Nat.abs_cast]
  exact (pow_div_factorial_le_exp _ (abs_nonneg _) _).trans
    (exp_le_exp.mpr (by linarith [abs_nonneg (u i)]))

private lemma weightBound {d T : ℕ} (v : Fin d → ℝ) (hv : ∀ i, |v i| ≤ 1)
    (k : Fin d → Fin T) : |weights v k| ≤ 1 := by
  rw [weights, abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) fun i _ =>
    (abs_pow ..).le.trans (pow_le_one₀ (abs_nonneg _) (hv i))

/- 系数可取 0 到 B-1 的整数。按 B^(-4) 的精度离散各个矩。
当系数个数超过矩个数的十倍时，两个不同的系数向量落在同一格。 -/
set_option maxHeartbeats 1600000 in
private lemma collision {A J : Type} [Fintype A] [Fintype J] {B : ℕ} (hb : 4 ≤ B)
    (ha : Fintype.card A ≤ B) (hc : 10 * Fintype.card J < Fintype.card A)
    (M : A → J → ℝ) (hm : ∀ i j, |M i j| ≤ B) :
    ∃ c : A → ℤ, c ≠ 0 ∧ (∀ i, |(c i : ℝ)| ≤ B) ∧
      ∀ j, |∑ i, (c i : ℝ) * M i j| * (B : ℝ)^4 ≤ 1 := by
  classical
  have hb' : (4:ℝ) ≤ B := by exact_mod_cast hb
  let F (w : A → Fin B) (j : J) := ∑ i, ((w i).val : ℝ) * M i j
  have hf (w : A → Fin B) (j : J) : |F w j| ≤ (B:ℝ)^3 := by
    refine (abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ _i : A, (B:ℝ)*B := by
        apply sum_le_sum
        intro i _
        rw [abs_mul, Nat.abs_cast]
        exact mul_le_mul (by exact_mod_cast (w i).isLt.le) (hm i j) (abs_nonneg _) (by positivity)
      _ = (Fintype.card A : ℝ) * (B*B : ℝ) := by simp
      _ ≤ (B:ℝ) * (B*B : ℝ) := by gcongr
      _ = _ := by ring
  let G (w : A → Fin B) (j : J) := (F w j + (B:ℝ)^3) * (B:ℝ)^4
  have hg w j : 0 ≤ G w j :=
    mul_nonneg (by linarith [(abs_le.mp (hf w j)).1]) (by positivity)
  have hg' w j : ⌊G w j⌋₊ < B^10 := by
    rw [Nat.floor_lt (hg w j), Nat.cast_pow]
    calc
      G w j ≤ ((B:ℝ)^3 + B^3)*(B:ℝ)^4 :=
        mul_le_mul_of_nonneg_right (add_le_add_left (abs_le.mp (hf w j)).2 _) (by positivity)
      _ = 2*(B:ℝ)^7 := by ring
      _ < (B:ℝ)^3*B^7 := by
        have : (2:ℝ) < (B:ℝ)^3 := by
          exact lt_of_lt_of_le (by norm_num : (2:ℝ) < 4^3) (by gcongr)
        gcongr
      _ = _ := by ring
  let H (w : A → Fin B) (j : J) : Fin (B^10) := ⟨_,hg' w j⟩
  have hcard : Fintype.card (J → Fin (B^10)) < Fintype.card (A → Fin B) := by
    simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul]
    exact pow_lt_pow_right₀ (by omega) hc
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt H hcard
  let c := fun i => ((a i).val : ℤ) - (b i).val
  refine ⟨c, ?_, ?_, ?_⟩
  · intro h
    apply hab
    funext i
    apply Fin.ext
    have hi := congrFun h i
    simp [c] at hi
    omega
  · intro i
    have ha' : ((a i).val : ℝ) < B := by exact_mod_cast (a i).isLt
    have hb'' : ((b i).val : ℝ) < B := by exact_mod_cast (b i).isLt
    simp only [c, Int.cast_sub, Int.cast_natCast]
    exact abs_sub_le_iff.mpr (by constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (a i).val, Nat.cast_nonneg (α := ℝ) (b i).val])
  · intro j
    have hh : ⌊G a j⌋₊ = ⌊G b j⌋₊ := congrArg Fin.val (congrFun he j)
    have h1 := Nat.lt_floor_add_one (G a j)
    have h2 := Nat.floor_le (hg a j)
    rw [hh] at h1 h2
    have eq : (∑ i, (c i : ℝ) * M i j) * (B:ℝ)^4 = G a j - G b j := by
      simp only [c, Int.cast_sub, Int.cast_natCast, sub_mul, sum_sub_distrib, G, F]
      ring
    rw [← abs_of_nonneg (show 0 ≤ (B:ℝ)^4 by positivity), ← abs_mul, eq, abs_sub_le_iff]
    constructor <;> linarith [Nat.lt_floor_add_one (G b j), Nat.floor_le (hg b j)]

/- 矩之差很小，展开余项也很小，故所得指数和在整个单位盒子上一致小于 1/B。 -/
set_option maxHeartbeats 1600000 in
private lemma small_sum {A : Type} [Fintype A] {d t B : ℕ} (hb : 4 ≤ B)
    (he : B = 2^t) (hd : d ≤ B) (ha : Fintype.card A ≤ B)
    (hc : 10 * (8*t)^d < Fintype.card A)
    (u : A → Fin d → ℝ) (hu : ∀ i, exp (∑ j, 2*|u i j|) ≤ B) :
    ∃ c : A → ℤ, c ≠ 0 ∧
      ∀ v : Fin d → ℝ, (∀ j, |v j| ≤ 1) →
      |∑ i, (c i : ℝ) * exp (∑ j, u i j * v j)| * B < 1 := by
  classical
  let J := Fin d → Fin (8*t)
  have hj : 10 * Fintype.card J < Fintype.card A := by simpa [J, Fintype.card_fun] using hc
  have hjb : Fintype.card J ≤ B := by omega
  obtain ⟨c,hc0,hcB,hm⟩ := collision hb ha hj (fun i k => moments (u i) k)
    (fun i k => (momentBound _ _).trans (hu i))
  refine ⟨c,hc0,?_⟩
  intro v hv
  let X i := exp (∑ j, u i j*v j)
  let Y i := ∏ j, approxExp (8*t) (u i j*v j)
  have hb' : (4:ℝ) ≤ B := by exact_mod_cast hb
  have hb0 : (0:ℝ) < B := by linarith
  have hxy i : |X i - Y i| * (B:ℝ)^8 ≤ (B:ℝ)*B := by
    have hi := prodDiff (fun j => u i j*v j) univ (8*t)
    rw [card_univ, Fintype.card_fin, ← exp_sum, ← exp_sum] at hi
    have hpow : (B:ℝ)^8 = 2^(8*t) := by rw [he, Nat.cast_pow, ← pow_mul, mul_comm t]; norm_num
    rw [hpow]
    refine hi.trans (mul_le_mul (by exact_mod_cast hd) (le_trans ?_ (hu i))
      (exp_pos _).le hb0.le)
    apply exp_le_exp.mpr
    apply sum_le_sum
    intro j _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) (hv j)) (by norm_num)
  have hy : |∑ i, (c i : ℝ)*Y i| * (B:ℝ)^4 ≤ B := by
    have hsum : (∑ i, (c i : ℝ)*Y i) =
        ∑ k : J, (∑ i, (c i : ℝ)*moments (u i) k)*weights v k := by
      simp only [Y, approxProd, mul_sum, sum_mul, mul_assoc]
      rw [sum_comm]
    rw [hsum]
    refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity)).trans ?_
    rw [sum_mul]
    refine (sum_le_card_nsmul _ _ 1 ?_).trans (by simpa using (show (Fintype.card J:ℝ) ≤ B by exact_mod_cast hjb))
    intro k _
    rw [abs_mul, mul_right_comm]
    exact (mul_le_of_le_one_right (by positivity) (weightBound _ hv k)).trans (hm k)
  have herr : |∑ i, (c i : ℝ)*(X i - Y i)| * (B:ℝ)^4 ≤ 1 := by
    apply le_of_mul_le_mul_right _ (show 0 < (B:ℝ)^4 by positivity)
    rw [mul_assoc, ← pow_add, one_mul]
    refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity)).trans ?_
    rw [sum_mul]
    calc
      _ ≤ ∑ _i : A, (B:ℝ)*(B*B) := by
        apply sum_le_sum
        intro i _
        rw [abs_mul, mul_assoc]
        exact mul_le_mul (hcB i) (hxy i) (by positivity) hb0.le
      _ = (Fintype.card A : ℝ) * ((B:ℝ)*(B*B)) := by simp
      _ ≤ (B:ℝ) * (B*(B*B)) := by gcongr
      _ = _ := by ring
  let V := ∑ i, (c i : ℝ) * X i
  have hk : |V| * (B:ℝ)^4 ≤ 1 + B := by
    have e : V = (∑ i, (c i : ℝ)*(X i - Y i)) + ∑ i, (c i : ℝ)*Y i := by
      simp [V, mul_sub, sum_sub_distrib]
    rw [e]
    exact (mul_le_mul_of_nonneg_right (abs_add_le ..) (by positivity)).trans
      (by rw [add_mul]; exact add_le_add herr hy)
  change |V| * (B:ℝ) < 1
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (B:ℝ)^3 by positivity)
  rw [mul_assoc, ← pow_succ', one_mul]
  exact hk.trans_lt (by nlinarith [show (0:ℝ) ≤ (B:ℝ)^2*(B-4) by exact mul_nonneg (sq_nonneg _) (by linarith)])

end Approximation

/- 矩阵 W 的各项是正有理数的对数。NoRelation 要求任一非零有理行组合
的各坐标在 ℚ 上线性无关。它保证由这些行生成的格点指数化后满足 Sep。 -/
section Lattice
open Real
private def whole (x : ℝ) : Prop := ∃ z : ℤ, (z : ℝ) = x
private lemma whole_mul {x y : ℝ} (hx : whole x) (hy : whole y) : whole (x*y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a*b, by push_cast; rfl⟩

private lemma whole_pow {x : ℝ} (hx : whole x) (k : ℕ) : whole (x^k) := by
  obtain ⟨a,rfl⟩ := hx
  exact ⟨a^k, by push_cast; rfl⟩

private lemma whole_sum {ι : Type} (s : Finset ι) (f : ι → ℝ) (h : ∀ i, whole (f i)) :
    whole (∑ i ∈ s, f i) := by
  unfold whole at h
  choose z hz using h
  exact ⟨∑ i ∈ s, z i, by simp [hz]⟩

private lemma whole_prod {ι : Type} (s : Finset ι) (f : ι → ℝ) (h : ∀ i, whole (f i)) :
    whole (∏ i ∈ s, f i) := by
  unfold whole at h
  choose z hz using h
  exact ⟨∏ i ∈ s, z i, by simp [hz]⟩

private lemma whole_zero {x : ℝ} (h : whole x) (hx : |x| < 1) : x = 0 := by
  obtain ⟨a,rfl⟩ := h
  by_contra hh
  have ha : a ≠ 0 := by exact_mod_cast hh
  exact (not_le.mpr hx) (by exact_mod_cast Int.one_le_abs ha)

variable {n m d D : ℕ}
private def kernelExp (W : Fin m → Fin n → ℝ) (v : Fin m → ℕ) (i : Fin n) : ℝ :=
  ∑ j, (v j : ℝ) * W j i

private def grid (W : Fin m → Fin n → ℝ) (v : Fin m → ℕ) (i : Fin n) : ℝ :=
  exp (kernelExp W v i)

private lemma grid_add (W : Fin m → Fin n → ℝ) (v w : Fin m → ℕ) :
    grid W (v+w) = grid W v * grid W w := by
  funext i
  simp [grid, kernelExp, add_mul, sum_add_distrib, exp_add]

private def NoRelation (W : Fin m → Fin n → ℝ) : Prop :=
  ∀ (a : Fin n → ℚ) (b : Fin m → ℚ),
    (∑ i, (a i : ℝ) * ∑ j, (b j : ℝ) * W j i) = 0 → b ≠ 0 → a = 0

private lemma grid_sep {W : Fin m → Fin n → ℝ} (hw : NoRelation W) (S : ℕ) :
    Sep (fun v : Fin m → Fin S => grid W (fun i => (v i).val)) := by
  refine ⟨fun _ _ => (exp_pos _).ne', ?_⟩
  intro v w hne a b hab
  let z i := kernelExp W (fun i => (v i).val) i - kernelExp W (fun i => (w i).val) i
  have he : (∑ i, (a i:ℝ)*z i) = ∑ i, (b i:ℝ)*z i := by
    apply exp_injective
    simpa only [exp_sum, exp_nat_mul, z, exp_sub, grid] using hab
  have hz := hw (fun i => (a i : ℚ) - b i)
    (fun j => ((v j).val : ℚ) - (w j).val) (by
      simp only [Rat.cast_sub, Rat.cast_natCast, sub_mul, sum_sub_distrib]
      exact sub_eq_zero.mpr he) (by
      intro h; apply hne; funext j; apply Fin.ext
      have h' := congrFun h j
      simpa using sub_eq_zero.mp h')
  ext i
  have h' := congrFun hz i
  simpa using sub_eq_zero.mp h'

private def monoVal (W : Fin m → Fin n → ℝ) (v : Fin m → ℕ) (a : Fin n → Fin D) :=
  exp (∑ i, ((a i).val : ℝ) * kernelExp W v i)

set_option maxHeartbeats 1600000 in
private lemma clear_den (W : Fin m → Fin n → ℝ)
    (hq : ∀ j i, ∃ q : ℚ, (q:ℝ) = exp (W j i)) :
    ∃ R : ℕ, 0 < R ∧ ∀ (D L : ℕ) (v : Fin m → ℕ), (∀ j, v j ≤ L) →
      ∀ a : Fin n → Fin D, whole ((R:ℝ)^(D*L) * monoVal W v a) := by
  choose q hq using hq
  let r := fun (i : Fin n) (j : Fin m) => (q j i).den
  refine ⟨∏ i, ∏ j, r i j, prod_pos (fun i _ => prod_pos fun j _ => (q j i).den_pos), ?_⟩
  intro D L v hv a
  have single (i : Fin n) (j : Fin m) :
      whole ((r i j : ℝ)^(D*L) * exp (W j i)^((a i).val * v j)) := by
    have hle : (a i).val * v j ≤ D*L := Nat.mul_le_mul (a i).isLt.le (hv j)
    have h : whole ((r i j:ℝ) * exp (W j i)) := by
      refine ⟨(q j i).num, ?_⟩
      unfold r
      rw [← hq, Rat.cast_def]
      have : ((q j i).den : ℝ) ≠ 0 := by exact_mod_cast (q j i).den_nz
      field_simp
    have h' : whole ((r i j:ℝ)^(D*L - (a i).val * v j)) :=
      whole_pow ⟨(r i j:ℤ), by simp⟩ _
    have hh := whole_mul h' (whole_pow h ((a i).val * v j))
    rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle] at hh
    exact hh
  simp only [monoVal, kernelExp, Nat.cast_prod, ← prod_pow, exp_sum, exp_nat_mul,
    ← prod_mul_distrib, ← pow_mul, mul_comm (v _)]
  exact whole_prod _ _ fun i => whole_prod _ _ fun j => single i j

private lemma nonzero_eval {W : Fin m → Fin n → ℝ} (hw : NoRelation W) {a S : ℕ}
    (hs : 2 ≤ S) (hm : room n a ≤ m) (hd : n * D ≤ S^a)
    (c : (Fin n → Fin D) → ℤ) (hc : c ≠ 0) :
    ∃ v : Fin m → ℕ, (∀ j, v j ≤ n*S) ∧
      (∑ i, (c i:ℝ)*monoVal W v i) ≠ 0 := by
  classical
  let e : (Fin n → Fin D) → (Fin n →₀ ℕ) :=
    fun i => Finsupp.equivFunOnFinite.symm fun j => (i j).val
  have he (i : Fin n → Fin D) (j : Fin n) : e i j = (i j).val := rfl
  have hi : Function.Injective e := by
    intro i j hij
    funext k
    exact Fin.ext (congrArg (fun r : Fin n →₀ ℕ => r k) hij)
  let p : MP n := ∑ i, MvPolynomial.monomial (e i) (c i : ℝ)
  have hp : p ≠ 0 := by
    intro h
    apply hc
    funext i
    have h' := congrArg (MvPolynomial.coeff (e i)) h
    simpa [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hi.eq_iff] using h'
  have hdeg : p.totalDegree ≤ S^a := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro i _
    refine (MvPolynomial.totalDegree_monomial_le ..).trans (le_trans ?_ hd)
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simpa using (sum_le_card_nsmul (univ : Finset (Fin n)) (fun j => e i j) D
      (fun j _ => (i j).isLt.le))
  obtain ⟨v,hv,hne⟩ := nonzero_grid hs hm (grid W) (fun _ _ => (exp_pos _).ne')
    (grid_add W) (grid_sep hw S) p hp hdeg
  refine ⟨v,hv,?_⟩
  simpa only [p, map_sum, MvPolynomial.eval_monomial, Finsupp.prod_pow, grid, he,
    monoVal, exp_sum, exp_nat_mul] using hne

/- 取 D = S^(2d+1)，t = D*S²，B = 2^t。单项式个数 D^(d+1)
比矩个数 (8t)^d 多出 S/8^d 倍，可以同时满足消元与近似两边的要求。 -/
set_option maxHeartbeats 1600000 in
private lemma parameters (d S : ℕ) (hS : 10 * 8^d < S)
    (hd : (2*d+1)*(d+1) ≤ S) (hs : 2 ≤ S) :
    let D := S^(2*d+1)
    let t := D*S^2
    let B := 2^t
    4 ≤ B ∧ d ≤ B ∧ D^(d+1) ≤ B ∧ 10*(8*t)^d < D^(d+1) ∧ (d+1)*D ≤ S^(2*d+2) := by
  dsimp only
  have h1 : d+1 ≤ S := le_trans (Nat.le_mul_of_pos_left _ (show 0 < 2*d+1 by omega)) hd
  have h2 : S ≤ S^(2*d+1)*S^2 := (Nat.le_self_pow (by decide : 2 ≠ 0) S).trans
    (Nat.le_mul_of_pos_left _ (by positivity))
  have h3 : S^(2*d+1)*S^2 < 2^(S^(2*d+1)*S^2) := Nat.lt_pow_self (by decide)
  refine ⟨?_, by omega, ?_, ?_, ?_⟩
  · exact (show 4 = 2^2 by rfl).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [← pow_mul]
    calc
      _ ≤ (2^S)^((2*d+1)*(d+1)) := Nat.pow_le_pow_left (Nat.lt_pow_self (by decide)).le _
      _ ≤ 2^(S^(2*d+1)*S^2) := by
        rw [← pow_mul]
        apply Nat.pow_le_pow_right (by decide)
        exact (Nat.mul_le_mul_left _ hd).trans (by
          rw [← sq]; exact Nat.le_mul_of_pos_left _ (by positivity))
  · rw [mul_pow, ← mul_assoc, ← pow_add, ← pow_mul, ← pow_mul]
    have e : (2*d+1)*(d+1) = (2*d+1+2)*d+1 := by ring
    rw [e, pow_succ, mul_comm _ S]
    exact Nat.mul_lt_mul_of_pos_right hS (by positivity)
  · rw [show 2*d+2 = (2*d+1)+1 by omega, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ h1

private lemma kernel_bound (W : Fin m → Fin n → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : ℕ) (v : Fin m → ℕ), (∀ j, v j ≤ n*S) →
      ∀ i, |kernelExp W v i| ≤ C*S := by
  let H i := ∑ j, |W j i|
  have hH (i) : 0 ≤ H i := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1 + (n:ℝ) * ∑ i, H i, ?_, ?_⟩
  · have : 0 ≤ ∑ i, H i := sum_nonneg fun _ _ => hH _
    positivity
  intro S v hv i
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ j, ((n:ℝ)*S)*|W j i| := by
      apply sum_le_sum
      intro j _
      rw [abs_mul,Nat.abs_cast]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hv j) (abs_nonneg _)
    _ = ((n:ℝ)*S)*H i := (mul_sum ..).symm
    _ ≤ ((n:ℝ)*S)*∑ i, H i :=
      mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => hH j) (mem_univ i)) (by positivity)
    _ ≤ _ := by nlinarith [Nat.cast_nonneg (α := ℝ) S]

private lemma log_capacity {S D : ℕ} {H : ℝ} (hh : 2*H ≤ S) :
    H*D*S ≤ log ((2^(D*S^2) : ℕ) : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow, Nat.cast_mul, Nat.cast_pow]
  have hle : H ≤ (S:ℝ)*log 2 := by
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) S]
  calc
    _ ≤ ((S:ℝ)*log 2)*D*S := by gcongr
    _ = _ := by ring

private lemma hyper_sum (W : Fin m → Fin (d+1) → ℝ) (β : Fin d → ℝ)
    (hh : ∀ j, W j 0 = ∑ i : Fin d, β i * W j i.succ) (v : Fin m → ℕ)
    (a : Fin (d+1) → Fin D) (r : ℝ) (hr : 0 < r) :
    monoVal W v a = exp (∑ i : Fin d,
      ((((a i.succ).val:ℝ) + (a 0).val * β i) * r) * (kernelExp W v i.succ / r)) := by
  have h : kernelExp W v 0 = ∑ i : Fin d, β i * kernelExp W v i.succ := by
    simp only [kernelExp, hh, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intros; ring
  rw [monoVal, Fin.sum_univ_succ, h, mul_sum, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intros
  field_simp
  ring

/- 若所有行同处一个过原点的超平面，指数和只需 d 个变量。
消元给出一个非零值，清分母所需因子至多为 B。所得非零整数绝对值小于 1，矛盾。 -/
set_option maxHeartbeats 1600000 in
private lemma obstruction {W : Fin m → Fin (d+1) → ℝ}
    (hm : room (d+1) (2*d+2) ≤ m) (hw : NoRelation W)
    (hq : ∀ j i, ∃ q : ℚ, (q:ℝ) = exp (W j i))
    (β : Fin d → ℝ) (hh : ∀ j, W j 0 = ∑ i : Fin d, β i * W j i.succ) : False := by
  obtain ⟨R,hR,hden⟩ := clear_den W hq
  obtain ⟨C,hC,hker⟩ := kernel_bound W
  let H := (∑ i, 2*(1 + |β i|)) * C
  let G := ((d:ℝ)+1)*log R
  obtain ⟨S,hS,h1,h2,h3,h4⟩ : ∃ S : ℕ, 2 ≤ S ∧ 10*8^d < S ∧
      (2*d+1)*(d+1) ≤ S ∧ 2*H ≤ S ∧ 2*G ≤ S := by
    refine ⟨2 + 10*8^d + (2*d+1)*(d+1) + ⌈2*H⌉₊ + ⌈2*G⌉₊, by omega, by omega,
      by omega, (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈2*H⌉₊ ≤ _ by omega)),
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈2*G⌉₊ ≤ _ by omega))⟩
  let D := S^(2*d+1)
  let t := D*S^2
  let B := 2^t
  obtain ⟨hb,hd,ha,hc,hdeg⟩ := parameters d S h1 h2 hS
  have hb0 : (0:ℝ) < B := Nat.cast_pos.mpr (by unfold B; positivity)
  let A := Fin (d+1) → Fin D
  let u (a : A) (i : Fin d) := (((a i.succ).val : ℝ) + (a 0).val*β i)*(C*S)
  have hu (a : A) : exp (∑ i, 2*|u a i|) ≤ B := by
    apply (le_log_iff_exp_le hb0).mp
    refine le_trans ?_ (log_capacity (D := D) h3)
    calc
      _ ≤ ∑ i, 2 * ((D:ℝ) + D*|β i|)*(C*S) := by
        apply sum_le_sum
        intro i _
        unfold u
        rw [abs_mul, abs_of_pos (show 0 < C*S by positivity), ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine (abs_add_le ..).trans ?_
        rw [abs_mul, Nat.abs_cast, Nat.abs_cast]
        exact add_le_add (by exact_mod_cast (a i.succ).isLt.le)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast (a 0).isLt.le) (abs_nonneg _))
      _ = H*D*S := by
        unfold H
        simp only [sum_mul]
        apply sum_congr rfl
        intros; ring
  have ha' : Fintype.card A ≤ B := by simpa [A, Fintype.card_fun] using ha
  have hc' : 10*(8*t)^d < Fintype.card A := by simpa [A, Fintype.card_fun] using hc
  obtain ⟨c,hc0,hsmall⟩ := small_sum (B := B) hb rfl hd ha' hc' u hu
  obtain ⟨v,hv,hne⟩ := nonzero_eval hw hS hm hdeg c hc0
  let Q := (R:ℝ)^(D*((d+1)*S))
  have hq0 : 0 < Q := by unfold Q; positivity
  have hqb : Q ≤ B := by
    apply (log_le_log_iff hq0 hb0).mp
    unfold Q
    rw [log_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    exact (show _ = G*D*S by unfold G; ring).le.trans (log_capacity h4)
  let V := ∑ a, (c a:ℝ) * monoVal W v a
  have hwV : whole (Q*V) := by
    unfold V
    rw [mul_sum]
    apply whole_sum
    intro a
    rw [mul_left_comm]
    exact whole_mul ⟨c a,rfl⟩ (hden _ _ v hv a)
  have hlt : |V| * (B:ℝ) < 1 := by
    have hv' (i : Fin d) : |kernelExp W v i.succ / (C*S)| ≤ 1 := by
      rw [abs_div, abs_of_pos (show 0 < C*S by positivity), div_le_one (by positivity)]
      exact hker S v hv _
    unfold V
    simp_rw [hyper_sum W β hh v _ (C*S) (by positivity)]
    exact hsmall _ hv'
  apply hne
  apply (mul_eq_zero.mp (whole_zero hwV ?_)).resolve_left hq0.ne'
  rw [abs_mul, abs_of_pos hq0, mul_comm]
  exact (mul_le_mul_of_nonneg_left hqb (abs_nonneg _)).trans_lt hlt

end Lattice

/- 在含无穷多个素数倒对数的有理子空间中选维数最小的一个。
去掉有限多个素数后余下的频率仍张成全空间，因此能选出任意多组互不相交的生成集。 -/
section Frequencies
open Real
private def freq (p : ℕ) : ℝ := 1 / log p
private def rich (U : Submodule ℚ ℝ) : Prop :=
  {p : ℕ | p.Prime ∧ freq p ∈ U}.Infinite

private lemma minimal_space (V : Submodule ℚ ℝ) [Module.Finite ℚ V] (hV : rich V) :
    ∃ U : Submodule ℚ ℝ, Module.Finite ℚ U ∧ rich U ∧
      ∀ W : Submodule ℚ ℝ, W ≤ U → rich W → W = U := by
  classical
  let P (n : ℕ) := ∃ U : Submodule ℚ ℝ, Module.Finite ℚ U ∧ rich U ∧ Module.finrank ℚ U = n
  have h : ∃ n, P n := ⟨_,V,inferInstance,hV,rfl⟩
  obtain ⟨U,hU,hu,hr⟩ := Nat.find_spec h
  refine ⟨U,hU,hu,?_⟩
  intro W hw hrw
  have hwf : Module.Finite ℚ W :=
    Module.Finite.of_injective (Submodule.inclusion hw) (Submodule.inclusion_injective hw)
  exact Submodule.eq_of_le_of_finrank_le hw (hr.le.trans (Nat.find_min' h ⟨W,hwf,hrw,rfl⟩))

private lemma blocks (U : Submodule ℚ ℝ) [Module.Finite ℚ U] (hu : rich U)
    (hmin : ∀ W : Submodule ℚ ℝ, W ≤ U → rich W → W = U)
    (y : ℕ → U) (hy : ∀ p, freq p ∈ U → (y p : ℝ) = freq p)
    (p₀ : ℕ) (m : ℕ) :
    ∃ B : Fin m → Finset ℕ,
      (∀ j, Submodule.span ℚ (y '' (B j : Set ℕ)) = ⊤) ∧
      (∀ j p, p ∈ B j → p.Prime ∧ freq p ∈ U ∧ p ≠ p₀) ∧
      ∀ j k p, p ∈ B j → p ∈ B k → j = k := by
  classical
  induction m with
  | zero => exact ⟨Fin.elim0,fun j => j.elim0,fun j => j.elim0,fun j => j.elim0⟩
  | succ m ih =>
    obtain ⟨B,hB,hP,hdis⟩ := ih
    let F := insert p₀ (univ.biUnion B)
    let S := {p : ℕ | p.Prime ∧ freq p ∈ U} \ (F : Set ℕ)
    have hs : S.Infinite := Set.Infinite.sdiff hu F.finite_toSet
    let T := Submodule.span ℚ (y '' S)
    have ht : T = ⊤ := by
      have he : T.map U.subtype = U := by
        apply hmin
        · rintro _ ⟨z,_,rfl⟩
          exact z.property
        · apply hs.mono
          intro p hp
          exact ⟨hp.1.1, y p, Submodule.subset_span ⟨p,hp,rfl⟩, hy p hp.1.2⟩
      apply top_unique
      intro z _
      have hz : (z : ℝ) ∈ T.map U.subtype := he.symm ▸ z.property
      obtain ⟨w,hw,heq⟩ := hz
      exact (show w = z from Subtype.ext heq) ▸ hw
    have hfg : T.FG := by rw [ht]; exact Module.Finite.fg_top
    obtain ⟨s,hsub,hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hfg
    obtain ⟨t,hts,htf,himage⟩ := s.finite_toSet.exists_subset_finite_image_eq hsub
    let b := htf.toFinset
    have hb : (b : Set ℕ) = t := htf.coe_toFinset
    have hbf (p) (hp : p ∈ b) : p ∈ S := hts (by rw [← hb]; exact hp)
    have hnew (j : Fin m) (p) (hp : p ∈ b) (hp' : p ∈ B j) : False :=
      (hbf p hp).2 (mem_insert_of_mem (mem_biUnion.mpr ⟨j,mem_univ _,hp'⟩))
    refine ⟨Fin.cons b B, ?_, ?_, ?_⟩
    · intro j
      induction j using Fin.cases with
      | zero => rw [Fin.cons_zero,hb,himage,← hspan]; exact ht
      | succ j => rw [Fin.cons_succ]; exact hB j
    · intro j p
      induction j using Fin.cases with
      | zero =>
        rw [Fin.cons_zero]
        intro hp
        have h := hbf p hp
        exact ⟨h.1.1,h.1.2,fun he => h.2 (he ▸ mem_insert_self ..)⟩
      | succ j => rw [Fin.cons_succ]; exact hP j p
    · intro j k p
      induction j using Fin.cases <;> induction k using Fin.cases <;>
        simp only [Fin.cons_zero,Fin.cons_succ]
      · intros; trivial
      · exact fun h h' => (hnew _ _ h h').elim
      · exact fun h h' => (hnew _ _ h' h).elim
      · exact fun h h' => congrArg Fin.succ (hdis _ _ p h h')

private lemma coord_test {U : Submodule ℚ ℝ} {n : ℕ}
    (E : Module.Basis (Fin n) ℚ U) (a : Fin n → ℚ) (y : ℕ → U) (B : Finset ℕ)
    (hB : Submodule.span ℚ (y '' (B : Set ℕ)) = ⊤)
    (ha : ∀ p ∈ B, ∑ i, a i * E.repr (y p) i = 0) : a = 0 := by
  have h (z : U) : ∑ i, a i * E.repr z i = 0 := by
    have hz : z ∈ Submodule.span ℚ (y '' (B : Set ℕ)) := by simp [hB]
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p,hp,rfl⟩ := hx
      exact ha p hp
    | zero => simp
    | add x y _ _ hx hy => simp [mul_add, sum_add_distrib, hx, hy]
    | smul c x _ hx =>
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_left_comm (a _) c,
        ← mul_sum, hx, mul_zero]
  funext i
  simpa [Finsupp.single_apply] using h (E i)

private lemma weighted_log {m n : ℕ} (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (w : Fin m → ℕ → ℤ) (z : ℕ → Fin n → ℤ)
    (sep : ∀ (a : Fin n → ℚ) (b : Fin m → ℚ), b ≠ 0 →
      (∀ p ∈ P, (∑ i, a i * z p i) * (∑ j, b j * w j p) = 0) → a = 0) :
    NoRelation (fun j i => ∑ p ∈ P, ((w j p * z p i : ℤ):ℝ) * log p) := by
  intro a b h hb
  apply sep a b hb
  apply log_primes_indep P hp (fun p => (∑ i, a i * z p i) * (∑ j, b j * w j p))
  simp only [Rat.cast_mul, Rat.cast_sum, Rat.cast_intCast, sum_mul, mul_sum]
  simp only [Int.cast_mul, mul_sum] at h
  rw [sum_comm] at h
  rw [sum_comm]
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intros; ring

/- 将各频率的有理坐标统一乘 D 清分母，所得向量再乘对应的 log p。
它们与基向量的内积均为 D。每组求和后减去相同份数的基准向量，内积变为零。
素数对数的有理线性无关性与各组的张成性保证 NoRelation。 -/
set_option maxHeartbeats 1600000 in
private lemma no_finite {U : Submodule ℚ ℝ} [Module.Finite ℚ U] (hu : rich U)
    (hmin : ∀ W : Submodule ℚ ℝ, W ≤ U → rich W → W = U)
    {d : ℕ} (E : Module.Basis (Fin (d+1)) ℚ U) : False := by
  classical
  obtain ⟨p₀,hp₀,hpU⟩ := Set.Infinite.nonempty hu
  let y (p : ℕ) : U := if h : freq p ∈ U then ⟨freq p,h⟩ else 0
  have hy (p : ℕ) (hp : freq p ∈ U) : (y p:ℝ) = freq p := by simp [y,hp]
  let m := room (d+1) (2*d+2)
  obtain ⟨B,hB,hPB,hdis⟩ := blocks U hu hmin y hy p₀ m
  let P := insert p₀ (univ.biUnion B)
  have hpP : p₀ ∈ P := mem_insert_self ..
  have hBP (j : Fin m) : B j ⊆ P := fun p hp =>
    mem_insert_of_mem (mem_biUnion.mpr ⟨j,mem_univ _,hp⟩)
  have hp (p : ℕ) (h : p ∈ P) : p.Prime ∧ freq p ∈ U := by
    rcases mem_insert.mp h with rfl | h
    · exact ⟨hp₀,hpU⟩
    obtain ⟨j,_,h⟩ := mem_biUnion.mp h
    exact ⟨(hPB j p h).1, (hPB j p h).2.1⟩
  let r p i := E.repr (y p) i
  let D : ℕ := ∏ p ∈ P, ∏ i, (r p i).den
  have hd : D ≠ 0 := prod_ne_zero_iff.mpr fun p _ =>
    prod_ne_zero_iff.mpr fun i _ => (r p i).den_nz
  let z p i := (r p i).num * ((D / (r p i).den : ℕ):ℤ)
  have hz p (h : p ∈ P) i : (z p i:ℚ) = r p i * D := by
    apply int_mul_den
    exact dvd_trans (dvd_prod_of_mem (fun i => (r p i).den) (mem_univ i))
      (dvd_prod_of_mem (fun p => ∏ i, (r p i).den) h)
  let w (j : Fin m) (p : ℕ) : ℤ :=
    (if p ∈ B j then 1 else 0) - (if p = p₀ then (B j).card else 0 : ℤ)
  have hw j : ∑ p ∈ P, w j p = 0 := by
    simp only [w, sum_sub_distrib, sum_boole, sum_ite_eq', hpP, if_true]
    rw [show P.filter (fun p => p ∈ B j) = B j by
      ext p; simp only [mem_filter]; exact and_iff_right_of_imp (hBP j (x := p))]
    exact sub_self _
  let W (j : Fin m) (i : Fin (d+1)) :=
    ∑ p ∈ P, ((w j p * z p i : ℤ):ℝ) * log p
  have hrel : NoRelation W := by
    apply weighted_log P (fun p h => (hp p h).1) w z
    intro a b hb hab
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hb
    change b j ≠ 0 at hj
    apply coord_test E a y (B j) (hB j)
    intro p h
    have hmem := hBP j h
    have hne := (hPB j p h).2.2
    have hw' : (∑ k, b k * (w k p : ℚ)) = b j := by
      rw [sum_eq_single j]
      · simp [w, h, hne]
      · intro k _ hk
        have hk' : p ∉ B k := fun hk'' => hk (hdis k j p hk'' h)
        simp [w,hk',hne]
      · simp
    have h0 := hab p hmem
    rw [hw'] at h0
    have h1 := (mul_eq_zero.mp h0).resolve_right hj
    simp only [hz p hmem, ← mul_assoc, ← sum_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_right (by exact_mod_cast hd)
  have hrat (j i) : ∃ q : ℚ, (q:ℝ) = exp (W j i) := by
    refine ⟨∏ p ∈ P, (p:ℚ)^(w j p * z p i), ?_⟩
    rw [Rat.cast_prod, show W j i = _ from rfl, exp_sum]
    apply prod_congr rfl
    intro p h
    have hpos : (0:ℝ) < p := by exact_mod_cast (hp p h).1.pos
    rw [Rat.cast_zpow, Rat.cast_natCast, ← log_zpow, exp_log (by positivity)]
  let α i := (E i : ℝ)
  have hα p (h : p ∈ P) :
      ∑ i, α i * ((z p i : ℝ) * log p) = D := by
    have h1 := congrArg (fun x : U => (x : ℝ)) (E.sum_repr (y p))
    simp only [Submodule.coe_sum, Submodule.coe_smul, Rat.smul_def, hy p (hp p h).2] at h1
    calc
      _ = (∑ i, (r p i:ℝ)*α i) * D * log p := by
        simp only [sum_mul]
        apply sum_congr rfl
        intro i _
        rw [← Rat.cast_intCast, hz p h, Rat.cast_mul, Rat.cast_natCast]
        ring
      _ = freq p * D * log p := by rw [show (∑ i, (r p i:ℝ)*α i) = freq p from h1]
      _ = _ := by
        have : log p ≠ 0 := (log_prime_pos (hp p h).1).ne'
        unfold freq
        field_simp
  have hplane j : ∑ i, α i * W j i = 0 := by
    unfold W
    simp only [mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ p ∈ P, (w j p:ℝ)*D := by
        apply sum_congr rfl
        intro p h
        rw [← hα p h, mul_sum]
        apply sum_congr rfl
        intro i _
        push_cast
        ring
      _ = _ := by rw [← sum_mul, ← Int.cast_sum, hw]; simp
  have ha0 : α 0 ≠ 0 := fun he => E.ne_zero 0 (Subtype.ext he)
  apply obstruction (W := W) (by exact le_rfl) hrel hrat (fun i => -α i.succ / α 0)
  intro j
  have h := hplane j
  rw [Fin.sum_univ_succ] at h
  apply mul_left_cancel₀ ha0
  rw [eq_neg_of_add_eq_zero_left h, ← sum_neg_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  field_simp

private theorem fresh : FreshPrimes := by
  classical
  intro n v
  let V := Submodule.span ℚ (Set.range v)
  have : Module.Finite ℚ V := Module.Finite.span_of_finite ℚ (Set.finite_range v)
  by_contra h
  obtain ⟨U,hU,hu,hmin⟩ := minimal_space V h
  obtain ⟨p,hp,hU'⟩ := Set.Infinite.nonempty hu
  have hne : freq p ≠ 0 := div_ne_zero one_ne_zero (log_prime_pos hp).ne'
  have : Nontrivial U := ⟨⟨⟨freq p,hU'⟩,0,fun h => hne (congrArg Subtype.val h)⟩⟩
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := ℚ) (M := U)).ne'
  exact no_finite hu hmin ((Module.finBasis ℚ U).reindex (finCongr hd))

end Frequencies

end
end ShiuHarmonicDenominators

open ShiuHarmonicDenominators Filter Real

set_option maxHeartbeats 1600000 in
theorem OMA.disproof : ¬ (type_of% @Erdos291.erdos_291.variants.shiu_heuristic_asymptotic) := by
  intro h
  apply not_shiuConjectureEventually fresh
  obtain ⟨C,hC,hu⟩ := h.isBigO.exists_pos
  obtain ⟨D,hD,hl⟩ := h.isBigO_symm.exists_pos
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hu.bound.and hl.bound)
  refine ⟨1/(2*D),2*C, by positivity, by positivity, (N:ℝ)+2, ?_⟩
  intro x hx
  let n := ⌊x⌋₊
  have hxn : x < (n:ℝ)+1 := Nat.lt_floor_add_one x
  have hn : 2 ≤ (n:ℝ) := by
    have ha : 2 ≤ n := Nat.le_floor (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) N])
    exact_mod_cast ha
  have hnx : (n:ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx2 : x ≤ 2*(n:ℝ) := by linarith
  have hx0 : 0 < x := by linarith
  have hn0 : (0:ℝ) < n := by linarith
  have hlx : 0 < log x := log_pos (by linarith)
  have hln : 0 < log n := log_pos (by linarith)
  have hlo : log n ≤ log x := log_le_log hn0 hnx
  have hhi : log x ≤ 2*log n := by
    have ht := log_le_log hx0 (show x ≤ (n:ℝ)^2 by nlinarith)
    rw [Real.log_pow] at ht
    norm_num at ht
    exact ht
  have hb := hN n (Nat.le_floor (by linarith))
  change ‖(fullDenCount x:ℝ)‖ ≤ C * ‖(n:ℝ)/log n‖ ∧
    ‖(n:ℝ)/log n‖ ≤ D * ‖(fullDenCount x:ℝ)‖ at hb
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hb
  constructor
  · calc
      _ ≤ ((1:ℝ)/D) * ((n:ℝ)/log n) := by
        field_simp
        nlinarith [mul_le_mul_of_nonneg_right hx2 hln.le,
          mul_le_mul_of_nonneg_left hlo hn0.le]
      _ ≤ _ := by rw [one_div, inv_mul_le_iff₀ hD]; exact hb.2
  · refine hb.1.trans ?_
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hhi hn0.le, mul_le_mul_of_nonneg_right hnx hln.le]
