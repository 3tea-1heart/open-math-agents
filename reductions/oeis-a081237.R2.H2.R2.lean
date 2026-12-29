import OMAReductions.R_oeis_a081237_R2

-- Reduction oeis-a081237.R2.H2.R2 of step oeis-a081237.R2.H2
-- Credit: @winsid96
-- Source: https://oeis.org/A081237

/-!
For the first n odd arguments, odd_mertens bounds the signed sum
of μ above by 0.074n and sparse bounds its zero count by 0.209n
when n ≥ 100000. Both estimates are unconditional.

For t = ⌊2n/(2i+1)⌋ put A(t) = ⌊(t+1)/2⌋. The μ-weighted sum
of A(⌊t/j⌋) over i < n is 1 for 1 ≤ j ≤ 2n by divisor inversion.
Combine these identities with coefficients proportional to μ(j)
for odd j < 33. Choose the coefficient of j = 33 to cancel the
linear term. The resulting weight is constant up to t = 32.
Bound the deviation on 33 ≤ t ≤ 600 by a step function, then
use the zero slope and a half-unit rounding bound for the tail.

For eligible n the open inputs are the finite check H1 and a
lower bound H2 for the reflected correlation. Without the desired
pair, the sum of the products (1-μ(a))(1-μ(2n-a)) over odd a
is at most four times the zero count plus 4 for the diagonal.
The three estimates together contradict this.
-/

namespace OMA.R_oeis_a081237_R2_H2_R2

open Finset ArithmeticFunction

/-- The finite range of the negative-sign step. -/
def H1 : Prop := ∀ n : ℕ, 21 < n → n < 100000 → Squarefree n → moebius n = -1 →
  (∀ p ∈ n.primeFactors, ((range p).filter
    (fun q => q.Prime ∧ (2*p-q).Prime)).card ≤ (n/p).primeFactors.card) →
  ∃ k : ℕ, 0 < k ∧ k < n ∧ moebius (n-k) = -1 ∧ moebius (n+k) = -1

/-- One lower bound on the correlation at the remaining centres. -/
def H2 : Prop := ∀ n : ℕ, 100000 ≤ n → Squarefree n → moebius n = -1 →
  (∀ p ∈ n.primeFactors, ((range p).filter
    (fun q => q.Prime ∧ (2*p-q).Prime)).card ≤ (n/p).primeFactors.card) →
  -15 * (n:ℤ) ≤ 1000 * (∑ i ∈ range n, moebius (2*i+1)*moebius (2*(n-1-i)+1))

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f8133a52ae1264e0ca207f7615249a788915640f/proofs/mo-194124.lean#L55-L59 (via LTS Wiki)
-- Credit: @xor2k for the divisor sum argument.
lemma mu_divisor_sum (k : ℕ) :
    ∑ j ∈ k.divisors, moebius j = if k = 1 then 1 else 0 := by
  have he := congrArg (fun f : ArithmeticFunction ℤ => f k) moebius_mul_coe_zeta
  simpa only [coe_mul_zeta_apply, one_apply] using he

lemma odd_divisor_sum {n r : ℕ} (hr : r < n) :
    (∑ i ∈ range n, if 2*i+1 ∣ 2*r+1 then moebius (2*i+1) else 0)
      = if r = 0 then 1 else 0 := by
  rw [← sum_filter, ← show (if 2*r+1 = 1 then (1:ℤ) else 0) =
    (if r = 0 then 1 else 0) by split_ifs <;> omega, ← mu_divisor_sum]
  refine sum_bij (fun i _ => 2*i+1) ?_ ?_ ?_ (by intros; rfl)
  · intro i hi
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hi).2,by omega⟩
  · intro i hi j hj he
    omega
  · intro d hd
    have hd' := Nat.dvd_of_mem_divisors hd
    have hle := Nat.le_of_dvd (by omega : 0 < 2*r+1) hd'
    obtain ⟨k,hk⟩ := (show Odd (2*r+1) from ⟨r,rfl⟩).of_dvd_nat hd'
    exact ⟨k, mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [← hk]⟩,hk.symm⟩

lemma odd_count (n j : ℕ) (hj : 0 < j) :
    (∑ i ∈ range n, if j ≤ 2*n/(2*i+1) then (1:ℤ) else 0) =
      (((2*n/j+1)/2 : ℕ) : ℤ) := by
  have eq : (range n).filter (fun i => j ≤ 2*n/(2*i+1)) = range ((2*n/j+1)/2) := by
    ext i
    rw [mem_filter, mem_range,mem_range,Nat.le_div_iff_mul_le (by omega),
      mul_comm j, ← Nat.le_div_iff_mul_le hj]
    have := Nat.div_le_self (2*n) j
    omega
  rw [sum_boole, eq, card_range]

end

section

lemma odd_fiber (x i : ℕ) :
    (∑ r ∈ range ((x+1)/2), if 2*i+1 ∣ 2*r+1 then moebius (2*i+1) else 0)
      = moebius (2*i+1) * (((x/(2*i+1)+1)/2 : ℕ) : ℤ) := by
  have hsum : moebius (2*i+1) * (((x/(2*i+1)+1)/2 : ℕ) : ℤ) =
      ∑ _ ∈ range ((x/(2*i+1)+1)/2), moebius (2*i+1) := by
    rw [sum_const,card_range,nsmul_eq_mul,mul_comm]
  rw [hsum, ← sum_filter]
  symm
  have hp : 0 < 2*i+1 := by omega
  have he (k : ℕ) : 2*((2*i+1)*k+i)+1 = (2*k+1)*(2*i+1) := by ring
  refine sum_bij (fun k _ => (2*i+1)*k+i) ?_ ?_ ?_ (by intros; rfl)
  · intro k hk
    have ht := (Nat.le_div_iff_mul_le hp).mp
      (show 2*k+1 ≤ x/(2*i+1) by have := mem_range.mp hk; omega)
    rw [← he] at ht
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), by rw [he]; exact dvd_mul_left _ _⟩
  · intro k hk l hl hkl
    exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_right_cancel hkl)
  · intro r hr
    obtain ⟨hr,hd⟩ := mem_filter.mp hr
    have hr' := mem_range.mp hr
    obtain ⟨v,hv⟩ := hd
    have ho : Odd ((2*i+1)*v) := hv ▸ (show Odd (2*r+1) from ⟨r,rfl⟩)
    obtain ⟨k,hk⟩ := ho.of_dvd_nat (show v ∣ (2*i+1)*v from dvd_mul_left _ _)
    rw [hk,mul_comm (2*i+1),← he] at hv
    have ht := (Nat.le_div_iff_mul_le hp).mpr
      (show (2*k+1)*(2*i+1) ≤ x by rw [← he]; omega)
    exact ⟨k,mem_range.mpr (by omega),by omega⟩

/-- The odd divisor convolution evaluated at a dilated cutoff. -/
lemma odd_convolution (n j : ℕ) (hj : 0 < j) (hjn : j ≤ 2*n) :
    (∑ i ∈ range n, moebius (2*i+1) * ((((2*n/(2*i+1))/j+1)/2 : ℕ) : ℤ)) = 1 := by
  have ht : 1 ≤ 2*n/j := (Nat.le_div_iff_mul_le hj).mpr (by simpa)
  have he (i : ℕ) : 2*n/(2*i+1)/j = 2*n/j/(2*i+1) := by
    rw [Nat.div_div_eq_div_mul, mul_comm (2*i+1), ← Nat.div_div_eq_div_mul]
  simp_rw [he, ← odd_fiber]
  rw [sum_comm]
  have hl := Nat.div_le_self (2*n) j
  rw [sum_congr rfl (fun r hr => odd_divisor_sum (n := n) (r := r)
    (by have := mem_range.mp hr; omega))]
  simp [show 0 < (2*n/j+1)/2 by omega]

end

section

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2500 in
/-- The linear combination of odd counts has zero slope. On each
interval the second function bounds its error in sixteenths. -/
lemma envelope (t : ℕ) (ht : 0 < t) :
    let f : ℕ → ℤ := fun u => 3038795305 * ((((u/1+1)/2 : ℕ) : ℤ) - (((u/3+1)/2 : ℕ) : ℤ) - (((u/5+1)/2 : ℕ) : ℤ)
        - (((u/7+1)/2 : ℕ) : ℤ) - (((u/11+1)/2 : ℕ) : ℤ) - (((u/13+1)/2 : ℕ) : ℤ)
        + (((u/15+1)/2 : ℕ) : ℤ) - (((u/17+1)/2 : ℕ) : ℤ) - (((u/19+1)/2 : ℕ) : ℤ)
        + (((u/21+1)/2 : ℕ) : ℤ) - (((u/23+1)/2 : ℕ) : ℤ) - (((u/29+1)/2 : ℕ) : ℤ)
        - (((u/31+1)/2 : ℕ) : ℤ))
      - 4872504583 * (((u/33+1)/2 : ℕ) : ℤ)
    let g : ℕ → ℤ := fun u => 42 * (if 33 ≤ u then (1:ℤ) else 0) + 16 * (if 35 ≤ u then (1:ℤ) else 0)
      - 16 * (if 37 ≤ u then (1:ℤ) else 0) + 16 * (if 39 ≤ u then (1:ℤ) else 0)
      - 16 * (if 41 ≤ u then (1:ℤ) else 0) - 16 * (if 43 ≤ u then (1:ℤ) else 0)
      - 16 * (if 47 ≤ u then (1:ℤ) else 0) + 16 * (if 51 ≤ u then (1:ℤ) else 0)
      + 16 * (if 57 ≤ u then (1:ℤ) else 0) - 16 * (if 59 ≤ u then (1:ℤ) else 0)
      - 16 * (if 71 ≤ u then (1:ℤ) else 0) + 13 * (if 83 ≤ u then (1:ℤ) else 0)
      - 13 * (if 85 ≤ u then (1:ℤ) else 0) + 32 * (if 93 ≤ u then (1:ℤ) else 0)
      + 26 * (if 99 ≤ u then (1:ℤ) else 0) - 32 * (if 103 ≤ u then (1:ℤ) else 0)
      - 16 * (if 127 ≤ u then (1:ℤ) else 0) + 25 * (if 165 ≤ u then (1:ℤ) else 0)
      - 16 * (if 179 ≤ u then (1:ℤ) else 0) + 20 * (if 221 ≤ u then (1:ℤ) else 0)
      - 23 * (if 367 ≤ u then (1:ℤ) else 0) + 29 * (if 429 ≤ u then (1:ℤ) else 0)
      + 78 * (if 601 ≤ u then (1:ℤ) else 0)
    16 * |3038795305 - f t| ≤ 3038795305 * g t := by
  intro f g
  by_cases h : t < 601
  · have low : ∀ k : Fin 601, 0 < k.val →
        16 * |3038795305 - f k.val| ≤ 3038795305 * g k.val := by
      unfold f g
      decide +kernel
    exact low ⟨t,h⟩ ht
  · have hg : g t = 133 := by
      unfold g
      simp only [if_pos (show 33 ≤ t by omega),
        if_pos (show 35 ≤ t by omega),
        if_pos (show 37 ≤ t by omega),
        if_pos (show 39 ≤ t by omega),
        if_pos (show 41 ≤ t by omega),
        if_pos (show 43 ≤ t by omega),
        if_pos (show 47 ≤ t by omega),
        if_pos (show 51 ≤ t by omega),
        if_pos (show 57 ≤ t by omega),
        if_pos (show 59 ≤ t by omega),
        if_pos (show 71 ≤ t by omega),
        if_pos (show 83 ≤ t by omega),
        if_pos (show 85 ≤ t by omega),
        if_pos (show 93 ≤ t by omega),
        if_pos (show 99 ≤ t by omega),
        if_pos (show 103 ≤ t by omega),
        if_pos (show 127 ≤ t by omega),
        if_pos (show 165 ≤ t by omega),
        if_pos (show 179 ≤ t by omega),
        if_pos (show 221 ≤ t by omega),
        if_pos (show 367 ≤ t by omega),
        if_pos (show 429 ≤ t by omega),
        if_pos (show 601 ≤ t by omega)]
      norm_num
    rw [hg]
    have hab : -22188421774 ≤ f t ∧ f t ≤ 22188421774 := by
      have h1 : -1 ≤ 2 * (((t/1+1)/2 : ℕ) : ℤ) - (t : ℤ) ∧
          2 * (((t/1+1)/2 : ℕ) : ℤ) - (t : ℤ) ≤ 1 := by omega
      have h3 : -3 ≤ 6 * (((t/3+1)/2 : ℕ) : ℤ) - (t : ℤ) ∧
          6 * (((t/3+1)/2 : ℕ) : ℤ) - (t : ℤ) ≤ 3 := by omega
      have h5 : -5 ≤ 10 * (((t/5+1)/2 : ℕ) : ℤ) - (t : ℤ) ∧
          10 * (((t/5+1)/2 : ℕ) : ℤ) - (t : ℤ) ≤ 5 := by omega
      have h7 : -7 ≤ 14 * (((t/7+1)/2 : ℕ) : ℤ) - (t : ℤ) ∧
          14 * (((t/7+1)/2 : ℕ) : ℤ) - (t : ℤ) ≤ 7 := by omega
      have h11 : -11 ≤ 22 * (((t/11+1)/2 : ℕ) : ℤ) - (t : ℤ) ∧
          22 * (((t/11+1)/2 : ℕ) : ℤ) - (t : ℤ) ≤ 11 := by omega
      have h13 : -13 ≤ 26 * (((t/13+1)/2 : ℕ) : ℤ) - (t : ℤ) ∧
          26 * (((t/13+1)/2 : ℕ) : ℤ) - (t : ℤ) ≤ 13 := by omega
      have h15 : -15 ≤ 30 * (((t/15+1)/2 : ℕ) : ℤ) - (t : ℤ) ∧
          30 * (((t/15+1)/2 : ℕ) : ℤ) - (t : ℤ) ≤ 15 := by omega
      have h17 : -17 ≤ 34 * (((t/17+1)/2 : ℕ) : ℤ) - (t : ℤ) ∧
          34 * (((t/17+1)/2 : ℕ) : ℤ) - (t : ℤ) ≤ 17 := by omega
      have h19 : -19 ≤ 38 * (((t/19+1)/2 : ℕ) : ℤ) - (t : ℤ) ∧
          38 * (((t/19+1)/2 : ℕ) : ℤ) - (t : ℤ) ≤ 19 := by omega
      have h21 : -21 ≤ 42 * (((t/21+1)/2 : ℕ) : ℤ) - (t : ℤ) ∧
          42 * (((t/21+1)/2 : ℕ) : ℤ) - (t : ℤ) ≤ 21 := by omega
      have h23 : -23 ≤ 46 * (((t/23+1)/2 : ℕ) : ℤ) - (t : ℤ) ∧
          46 * (((t/23+1)/2 : ℕ) : ℤ) - (t : ℤ) ≤ 23 := by omega
      have h29 : -29 ≤ 58 * (((t/29+1)/2 : ℕ) : ℤ) - (t : ℤ) ∧
          58 * (((t/29+1)/2 : ℕ) : ℤ) - (t : ℤ) ≤ 29 := by omega
      have h31 : -31 ≤ 62 * (((t/31+1)/2 : ℕ) : ℤ) - (t : ℤ) ∧
          62 * (((t/31+1)/2 : ℕ) : ℤ) - (t : ℤ) ≤ 31 := by omega
      have h33 : -33 ≤ 66 * (((t/33+1)/2 : ℕ) : ℤ) - (t : ℤ) ∧
          66 * (((t/33+1)/2 : ℕ) : ℤ) - (t : ℤ) ≤ 33 := by omega
      unfold f
      constructor
      · linarith only [h1.1, h3.2, h5.2, h7.2, h11.2, h13.2, h15.1, h17.2, h19.2, h21.1, h23.2, h29.2, h31.2, h33.2]
      · linarith only [h1.2, h3.1, h5.1, h7.1, h11.1, h13.1, h15.2, h17.1, h19.1, h21.2, h23.1, h29.1, h31.1, h33.1]
    have hft : |3038795305 - f t| ≤ 25227217079 := abs_le.mpr (by constructor <;> linarith only [hab.1,hab.2])
    linarith only [hft]

end

section

set_option maxHeartbeats 1000000 in
lemma weight_sum (n : ℕ) (hn : 100000 ≤ n) :
    let f : ℕ → ℤ := fun u => 3038795305 * ((((u/1+1)/2 : ℕ) : ℤ) - (((u/3+1)/2 : ℕ) : ℤ) - (((u/5+1)/2 : ℕ) : ℤ)
        - (((u/7+1)/2 : ℕ) : ℤ) - (((u/11+1)/2 : ℕ) : ℤ) - (((u/13+1)/2 : ℕ) : ℤ)
        + (((u/15+1)/2 : ℕ) : ℤ) - (((u/17+1)/2 : ℕ) : ℤ) - (((u/19+1)/2 : ℕ) : ℤ)
        + (((u/21+1)/2 : ℕ) : ℤ) - (((u/23+1)/2 : ℕ) : ℤ) - (((u/29+1)/2 : ℕ) : ℤ)
        - (((u/31+1)/2 : ℕ) : ℤ))
      - 4872504583 * (((u/33+1)/2 : ℕ) : ℤ)
    ∑ i ∈ range n, moebius (2*i+1) * f (2*n/(2*i+1)) = -26144071718 := by
  intro f
  have pull (t : ℕ) (m : ℤ) : m * f t =
      3038795305 * (m * (((t/1+1)/2 : ℕ) : ℤ) - m * (((t/3+1)/2 : ℕ) : ℤ)
        - m * (((t/5+1)/2 : ℕ) : ℤ) - m * (((t/7+1)/2 : ℕ) : ℤ)
        - m * (((t/11+1)/2 : ℕ) : ℤ) - m * (((t/13+1)/2 : ℕ) : ℤ)
        + m * (((t/15+1)/2 : ℕ) : ℤ) - m * (((t/17+1)/2 : ℕ) : ℤ)
        - m * (((t/19+1)/2 : ℕ) : ℤ) + m * (((t/21+1)/2 : ℕ) : ℤ)
        - m * (((t/23+1)/2 : ℕ) : ℤ) - m * (((t/29+1)/2 : ℕ) : ℤ)
        - m * (((t/31+1)/2 : ℕ) : ℤ))
      - 4872504583 * (m * (((t/33+1)/2 : ℕ) : ℤ)) := by
    unfold f
    ring
  simp_rw [pull]
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum]
  rw [odd_convolution n 1 (by decide) (by omega),
    odd_convolution n 3 (by decide) (by omega),
    odd_convolution n 5 (by decide) (by omega),
    odd_convolution n 7 (by decide) (by omega),
    odd_convolution n 11 (by decide) (by omega),
    odd_convolution n 13 (by decide) (by omega),
    odd_convolution n 15 (by decide) (by omega),
    odd_convolution n 17 (by decide) (by omega),
    odd_convolution n 19 (by decide) (by omega),
    odd_convolution n 21 (by decide) (by omega),
    odd_convolution n 23 (by decide) (by omega),
    odd_convolution n 29 (by decide) (by omega),
    odd_convolution n 31 (by decide) (by omega),
    odd_convolution n 33 (by decide) (by omega)]
  norm_num

set_option maxHeartbeats 1500000 in
lemma charge_sum (n : ℕ) (hn : 100000 ≤ n) :
    let g : ℕ → ℤ := fun u => 42 * (if 33 ≤ u then (1:ℤ) else 0) + 16 * (if 35 ≤ u then (1:ℤ) else 0)
      - 16 * (if 37 ≤ u then (1:ℤ) else 0) + 16 * (if 39 ≤ u then (1:ℤ) else 0)
      - 16 * (if 41 ≤ u then (1:ℤ) else 0) - 16 * (if 43 ≤ u then (1:ℤ) else 0)
      - 16 * (if 47 ≤ u then (1:ℤ) else 0) + 16 * (if 51 ≤ u then (1:ℤ) else 0)
      + 16 * (if 57 ≤ u then (1:ℤ) else 0) - 16 * (if 59 ≤ u then (1:ℤ) else 0)
      - 16 * (if 71 ≤ u then (1:ℤ) else 0) + 13 * (if 83 ≤ u then (1:ℤ) else 0)
      - 13 * (if 85 ≤ u then (1:ℤ) else 0) + 32 * (if 93 ≤ u then (1:ℤ) else 0)
      + 26 * (if 99 ≤ u then (1:ℤ) else 0) - 32 * (if 103 ≤ u then (1:ℤ) else 0)
      - 16 * (if 127 ≤ u then (1:ℤ) else 0) + 25 * (if 165 ≤ u then (1:ℤ) else 0)
      - 16 * (if 179 ≤ u then (1:ℤ) else 0) + 20 * (if 221 ≤ u then (1:ℤ) else 0)
      - 23 * (if 367 ≤ u then (1:ℤ) else 0) + 29 * (if 429 ≤ u then (1:ℤ) else 0)
      + 78 * (if 601 ≤ u then (1:ℤ) else 0)
    1000 * (∑ i ∈ range n, g (2*n/(2*i+1))) ≤ 1184*(n:ℤ) := by
  intro g
  unfold g
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum]
  rw [odd_count n 33 (by decide),
    odd_count n 35 (by decide),
    odd_count n 37 (by decide),
    odd_count n 39 (by decide),
    odd_count n 41 (by decide),
    odd_count n 43 (by decide),
    odd_count n 47 (by decide),
    odd_count n 51 (by decide),
    odd_count n 57 (by decide),
    odd_count n 59 (by decide),
    odd_count n 71 (by decide),
    odd_count n 83 (by decide),
    odd_count n 85 (by decide),
    odd_count n 93 (by decide),
    odd_count n 99 (by decide),
    odd_count n 103 (by decide),
    odd_count n 127 (by decide),
    odd_count n 165 (by decide),
    odd_count n 179 (by decide),
    odd_count n 221 (by decide),
    odd_count n 367 (by decide),
    odd_count n 429 (by decide),
    odd_count n 601 (by decide)]
  omega

end

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f8133a52ae1264e0ca207f7615249a788915640f/reductions/oeis-a081237.R1.H2.R2.lean#L19-L106 (via LTS Wiki)
-- Credit: @minimumnz. Enlarged the explicit sum and tightened the rounding bound.
set_option maxHeartbeats 1200000 in
lemma recip (N : ℕ) (hn : 30 ≤ N) :
    (∑ i ∈ range N, if (2*i+3).Prime then 1/(((2*i+3:ℕ):ℚ)^2) else 0)
      + 1/(4*((N:ℚ)+1)) ≤ 415/2000 := by
  induction N,hn using Nat.le_induction with
  | base =>
    norm_num [Finset.sum_range_succ]
  | succ n hn ih =>
    rw [sum_range_succ,add_assoc]
    refine le_trans (add_le_add_right ?_ _) ih
    have upper : 1/(2*(n:ℚ)+3)^2 + 1/(4*((n:ℚ)+1+1)) ≤ 1/(4*((n:ℚ)+1)) := by
      field_simp
      nlinarith
    push_cast
    split
    · exact upper
    · exact le_trans (add_le_add_left (by positivity) _) upper

lemma mult_count (n p : ℕ) (h : Odd p) :
    (((range n).filter (fun i => p^2 ∣ 2*i+1)).card : ℚ) ≤ n*(1/(p:ℚ)^2)+1/2 := by
  have hp : 0 < p := h.pos
  let m := (2*n+p^2)/(2*p^2)
  let f := fun j => (p^2*(2*j+1))/2
  have sub : (range n).filter (fun i => p^2 ∣ 2*i+1) ⊆ (range m).image f := by
    intro i hi
    obtain ⟨hi,k,hk⟩ := mem_filter.mp hi
    have hin := mem_range.mp hi
    have ho : Odd k := by
      have hk' : Odd (p^2*k) := hk ▸ (show Odd (2*i+1) from ⟨i,rfl⟩)
      exact (Nat.odd_mul.mp hk').2
    obtain ⟨j,rfl⟩ := ho
    refine mem_image.mpr ⟨j,mem_range.mpr ?_,by dsimp [f]; omega⟩
    unfold m
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2*p^2)).mpr
    nlinarith only [hk,hin]
  have hle : ((range n).filter (fun i => p^2 ∣ 2*i+1)).card ≤ m :=
    (card_le_card sub).trans (card_image_le.trans_eq (card_range m))
  apply le_trans (Nat.cast_le (α:=ℚ) |>.mpr hle)
  have hh : 2*(p:ℚ)^2*m ≤ 2*n+(p:ℚ)^2 := by
    exact_mod_cast Nat.mul_div_le (2*n+p^2) (2*p^2)
  field_simp
  linarith

lemma sparse (n : ℕ) (hn : 100000 ≤ n) :
    (#{i ∈ range n | moebius (2*i+1) = 0} : ℚ) ≤ (209/1000)*n := by
  let R := (2*n).sqrt/2
  have hr : 200 ≤ R := by
    have : 400 ≤ (2*n).sqrt := Nat.le_sqrt.mpr (by omega)
    unfold R; omega
  have hl : 400*R ≤ n := by
    have h1 : 2*R ≤ (2*n).sqrt := by unfold R; omega
    have h2 := (Nat.mul_self_le_mul_self h1).trans (Nat.sqrt_le (2*n))
    nlinarith
  let F := fun i => if (2*i+3).Prime then (range n).filter (fun j => (2*i+3)^2 ∣ 2*j+1) else ∅
  have sub : (range n).filter (fun j => moebius (2*j+1) = 0) ⊆ (range R).biUnion F := by
    intro j hj
    obtain ⟨hj,hz⟩ := mem_filter.mp hj
    have hlt := mem_range.mp hj
    have hns : ¬ Squarefree (2*j+1) := fun h => moebius_ne_zero_iff_squarefree.mpr h hz
    rw [Nat.squarefree_iff_prime_squarefree] at hns
    push Not at hns
    obtain ⟨p,hp,hd⟩ := hns
    have hne : p ≠ 2 := by intro h; subst p; omega
    have hs := Nat.le_sqrt.mpr ((Nat.le_of_dvd (by omega : 0 < 2*j+1) hd).trans (by omega : 2*j+1 ≤ 2*n))
    obtain ⟨a,he⟩ := hp.odd_of_ne_two hne
    have ht := hp.two_le
    have hpa : 2*(a-1)+3=p := by omega
    refine mem_biUnion.mpr ⟨a-1,mem_range.mpr (by unfold R; omega),?_⟩
    dsimp [F]
    rw [hpa,if_pos hp,sq]
    exact mem_filter.mpr ⟨hj,hd⟩
  have hsize := (card_le_card sub).trans card_biUnion_le
  have hq : (400:ℚ)*R ≤ n := by exact_mod_cast hl
  have he := recip R (by omega)
  calc
    _ ≤ ∑ i ∈ range R, ((F i).card : ℚ) := by exact_mod_cast hsize
    _ ≤ ∑ i ∈ range R, ((n:ℚ)*(if (2*i+3).Prime then 1/(((2*i+3:ℕ):ℚ)^2) else 0)+1/2) := by
      apply sum_le_sum
      intro i hi
      dsimp [F]
      split
      · exact mult_count n _ ⟨i+1,by omega⟩
      · simp
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_range,nsmul_eq_mul]
      have hh := mul_le_mul_of_nonneg_left he (by positivity : (0:ℚ) ≤ n)
      nlinarith only [hh,hq,show (0:ℚ) ≤ (n:ℚ)*(1/(4*(R+1:ℚ))) by positivity,Nat.cast_nonneg (α:=ℚ) n]

end

section

set_option maxHeartbeats 1200000 in
/-- An unconditional upper bound for the odd Mertens sum. The
restriction to 100000 comes only from absorbing the rounding errors. -/
lemma odd_mertens (n : ℕ) (hn : 100000 ≤ n) :
    1000 * (∑ i ∈ range n, moebius (2*i+1)) ≤ 74*(n:ℤ) := by
  let f : ℕ → ℤ := fun u => 3038795305 * ((((u/1+1)/2 : ℕ) : ℤ) - (((u/3+1)/2 : ℕ) : ℤ) - (((u/5+1)/2 : ℕ) : ℤ)
        - (((u/7+1)/2 : ℕ) : ℤ) - (((u/11+1)/2 : ℕ) : ℤ) - (((u/13+1)/2 : ℕ) : ℤ)
        + (((u/15+1)/2 : ℕ) : ℤ) - (((u/17+1)/2 : ℕ) : ℤ) - (((u/19+1)/2 : ℕ) : ℤ)
        + (((u/21+1)/2 : ℕ) : ℤ) - (((u/23+1)/2 : ℕ) : ℤ) - (((u/29+1)/2 : ℕ) : ℤ)
        - (((u/31+1)/2 : ℕ) : ℤ))
      - 4872504583 * (((u/33+1)/2 : ℕ) : ℤ)
  let g : ℕ → ℤ := fun u => 42 * (if 33 ≤ u then (1:ℤ) else 0) + 16 * (if 35 ≤ u then (1:ℤ) else 0)
      - 16 * (if 37 ≤ u then (1:ℤ) else 0) + 16 * (if 39 ≤ u then (1:ℤ) else 0)
      - 16 * (if 41 ≤ u then (1:ℤ) else 0) - 16 * (if 43 ≤ u then (1:ℤ) else 0)
      - 16 * (if 47 ≤ u then (1:ℤ) else 0) + 16 * (if 51 ≤ u then (1:ℤ) else 0)
      + 16 * (if 57 ≤ u then (1:ℤ) else 0) - 16 * (if 59 ≤ u then (1:ℤ) else 0)
      - 16 * (if 71 ≤ u then (1:ℤ) else 0) + 13 * (if 83 ≤ u then (1:ℤ) else 0)
      - 13 * (if 85 ≤ u then (1:ℤ) else 0) + 32 * (if 93 ≤ u then (1:ℤ) else 0)
      + 26 * (if 99 ≤ u then (1:ℤ) else 0) - 32 * (if 103 ≤ u then (1:ℤ) else 0)
      - 16 * (if 127 ≤ u then (1:ℤ) else 0) + 25 * (if 165 ≤ u then (1:ℤ) else 0)
      - 16 * (if 179 ≤ u then (1:ℤ) else 0) + 20 * (if 221 ≤ u then (1:ℤ) else 0)
      - 23 * (if 367 ≤ u then (1:ℤ) else 0) + 29 * (if 429 ≤ u then (1:ℤ) else 0)
      + 78 * (if 601 ≤ u then (1:ℤ) else 0)
  have hf : ∑ i ∈ range n, moebius (2*i+1) * f (2*n/(2*i+1)) = -26144071718 :=
    weight_sum n hn
  have hg : 1000 * (∑ i ∈ range n, g (2*n/(2*i+1))) ≤ 1184*(n:ℤ) :=
    charge_sum n hn
  have hp (i : ℕ) (hi : i ∈ range n) :
      16 * (3038795305 * moebius (2*i+1) - moebius (2*i+1) * f (2*n/(2*i+1))) ≤
      3038795305 * g (2*n/(2*i+1)) := by
    let t := 2*n/(2*i+1)
    have ht : 1 ≤ t :=
      (Nat.le_div_iff_mul_le (by omega : 0 < 2*i+1)).mpr (by have := mem_range.mp hi; omega)
    have h : 16 * |3038795305 - f t| ≤ 3038795305 * g t := envelope t ht
    change 16 * (3038795305 * moebius (2*i+1) - moebius (2*i+1) * f t) ≤ 3038795305 * g t
    rw [mul_comm 3038795305 (moebius _), ← mul_sub]
    apply le_trans _ h
    apply mul_le_mul_of_nonneg_left _ (by decide)
    exact le_trans (le_abs_self _) (by
      rw [abs_mul]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (abs_moebius_le_one (n := 2*i+1)) (abs_nonneg (3038795305 - f t)))
  have hh := sum_le_sum hp
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, ← mul_sum, hf] at hh
  omega


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f8133a52ae1264e0ca207f7615249a788915640f/reductions/oeis-a081237.R1.H2.R2.lean#L339-L384 (via LTS Wiki)
-- Credit: @minimumnz. Adapted the pointwise inequality to the new estimates.
lemma point (x y : ℤ) (i n : ℕ) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (h : x = -1 → y = -1 → i = n/2) :
    1+x*y-x-y ≤ 2*(if x=0 then (1:ℤ) else 0) +
    2*(if y=0 then (1:ℤ) else 0)+4*(if i=n/2 then (1:ℤ) else 0) := by
  rw [abs_le] at hx hy
  obtain ⟨hxl,hxu⟩ := hx
  obtain ⟨hyl,hyu⟩ := hy
  interval_cases x <;> interval_cases y <;> split_ifs <;> norm_num at *
  omega

lemma big (n : ℕ) (hn : 100000 ≤ n)
    (h₂ : -15 * (n:ℤ) ≤ 1000 * (∑ i ∈ range n, moebius (2*i+1)*moebius (2*(n-1-i)+1))) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ moebius (n-k) = -1 ∧ moebius (n+k) = -1 := by
  by_contra none
  let m := fun i : ℕ => moebius (2*i+1)
  let z := fun i : ℕ => if m i = 0 then (1:ℤ) else 0
  have hh : (∑ i ∈ range n, (1+m i*m (n-1-i)-m i-m (n-1-i))) ≤
      ∑ i ∈ range n, (2*z i+2*z (n-1-i)+4*(if i=n/2 then (1:ℤ) else 0)) := by
    apply sum_le_sum
    intro i hi
    rw [mem_range] at hi
    apply point _ _ _ _ abs_moebius_le_one abs_moebius_le_one
    intro ha hb
    by_cases ht : 2*i+1 < n
    · exfalso
      apply none
      refine ⟨n-(2*i+1),by omega,by omega,?_,?_⟩
      · rwa [show n-(n-(2*i+1))=2*i+1 by omega]
      · rwa [show n+(n-(2*i+1))=2*(n-1-i)+1 by omega]
    by_cases hu : n < 2*i+1
    · exfalso
      apply none
      refine ⟨2*i+1-n,by omega,by omega,?_,?_⟩
      · rwa [show n-(2*i+1-n)=2*(n-1-i)+1 by omega]
      · rwa [show n+(2*i+1-n)=2*i+1 by omega]
    omega
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,
    mul_one,sum_range_reflect m n,sum_range_reflect z n,sum_ite_eq',mem_range,
    if_pos (show n/2 < n by omega)] at hh
  have he : 1000 * #{i ∈ range n | moebius (2*i+1) = 0} ≤ 209*n := by
    exact_mod_cast (show (1000:ℚ) * #{i ∈ range n | moebius (2*i+1) = 0} ≤ 209*n by
      linarith [sparse n hn])
  dsimp [z,m] at hh
  simp only [sum_boole] at hh
  have h₁ := odd_mertens n hn
  omega

end

theorem main : H1 → H2 → OMA.R_oeis_a081237_R2.H2 := by
  intro h₁ h₂ n hn hs hm hq
  rcases lt_or_ge n 100000 with h|h
  · exact h₁ n hn h hs hm hq
  · exact big n h (h₂ n h hs hm hq)

end OMA.R_oeis_a081237_R2_H2_R2
