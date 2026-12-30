import OMAReductions.R_oeis_a081237_R2

-- Reduction oeis-a081237.R2.H1.R1 of step oeis-a081237.R2.H1
-- Credit: @winsid96
-- Source: https://oeis.org/A081237

/-!
A bound on the union of the two reflected sets of zeros allows the
correlation of μ(a) and μ(2n-a), for odd 0 < a < 2n, to be as low as
−n/10. At n ≥ 1000000 with 9 ∤ n, that bound on the correlation
suffices for a pair of either prescribed sign. The open inputs ask
for the finite range and the correlation estimate on the restricted
positive centres in the parent.

Count multiples of 9 first. A multiple of an odd prime square p²
with p ≥ 5 needs to be counted only if both endpoints avoid 9.
Two different residue classes modulo 9 are thus excluded, saving
at least 2⌊n/(9p²)⌋ positions by CRT. The lemma cover bounds the
resulting count on one side by 0.188n. The reflected union therefore
has size at most 0.376n.

For the other estimate, combine odd divisor identities with coefficients
μ(j) at odd j < 33 and −4872504583/3038795305 at j = 33 to cancel the
linear term. The resulting weight equals 1 up to 32. Bound its error
by a step function up to 600 and a uniform rounding estimate beyond.
Here the triangle inequality gives a two-sided bound of 0.073n on the
absolute odd Mertens sum.

The divisor identities and weight come from my negative-sign submission
linked below. The two-sided estimate, reflected sieve and simultaneous
conclusion for both signs are proved here.
-/

namespace OMA.R_oeis_a081237_R2_H1_R1

open Finset ArithmeticFunction

/-- The finite range of the positive-sign step. -/
def H1 : Prop := ∀ n : ℕ, 21 < n → n < 1000000 → Squarefree n → moebius n = 1 →
  (∀ p ∈ n.primeFactors, ((range p).filter
    (fun q => q.Prime ∧ (2*p-q).Prime)).card ≤ (n/p).primeFactors.card) →
  ∃ k : ℕ, 0 < k ∧ k < n ∧ moebius (n-k) = 1 ∧ moebius (n+k) = 1

/-- One lower bound on the correlation at the remaining centres. -/
def H2 : Prop := ∀ n : ℕ, 1000000 ≤ n → Squarefree n → moebius n = 1 →
  (∀ p ∈ n.primeFactors, ((range p).filter
    (fun q => q.Prime ∧ (2*p-q).Prime)).card ≤ (n/p).primeFactors.card) →
  -(n:ℤ) ≤ 10 * (∑ i ∈ range n, moebius (2*i+1)*moebius (2*(n-1-i)+1))

-- Source: https://github.com/winsid96/open-math-agents/blob/3f21d3334934b7736b98bbe533285804eee9d20e/reductions/oeis-a081237.R2.H2.R2.lean
-- Credit: @winsid96. Adapted the odd convolution and error bounds.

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
lemma weight_sum (n : ℕ) (hn : 1000000 ≤ n) :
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
lemma charge_sum (n : ℕ) (hn : 1000000 ≤ n) :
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
    1000 * (∑ i ∈ range n, g (2*n/(2*i+1))) ≤ 1167*(n:ℤ) := by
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

/-- In each full block there is a multiple of p² in each chosen class
of indices modulo 9. Here i indexes the odd argument 2i+1. -/
lemma ninth (n p r : ℕ) (hp : Odd p) (hcop : p.Coprime 3) :
    n / (p^2*9) ≤ #{i ∈ range n | p^2 ∣ 2*i+1 ∧ i%9 = r%9} := by
  obtain ⟨a,ha⟩ := (show Odd (p^2) from hp.pow)
  have hp2 : 0 < p^2 := pow_pos hp.pos _
  have hc : (p^2).Coprime 9 := hcop.pow 2 2
  let z := Nat.chineseRemainder hc a r
  have hz : z.val < p^2*9 := Nat.chineseRemainder_lt_mul hc a r hp2.ne' (by decide)
  let d := p^2*9
  have hpos : 0 < d := by unfold d; positivity
  let f := fun j : ℕ => z.val + d*j
  rw [← card_range (n / (p^2*9))]
  apply card_le_card_of_injOn f
  · intro j hj
    have hle : d*(j+1) ≤ n := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hpos).mp (mem_range.mp hj)
    have he : f j ≡ z.val [MOD d] := by
      have h0 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right d j)
      simpa only [add_zero] using h0.add_left z.val
    refine mem_filter.mpr ⟨mem_range.mpr ?_,?_,?_⟩
    · have hzd : z.val < d := hz
      unfold f
      rw [mul_add,mul_one] at hle
      omega
    · have hx : f j ≡ a [MOD p^2] :=
        (he.of_dvd (dvd_mul_right _ _)).trans z.property.1
      apply Nat.modEq_zero_iff_dvd.mp
      have hy := (hx.mul_left 2).add_right 1
      rw [← ha] at hy
      exact hy.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
    · exact (he.of_dvd (dvd_mul_left 9 (p^2))).trans z.property.2
  · intro i _ j _ hij
    exact Nat.eq_of_mul_eq_mul_left hpos (Nat.add_left_cancel hij)

end

section

set_option maxHeartbeats 1200000 in
/-- A two-sided bound for the odd Mertens sum. The
restriction to 1000000 comes only from absorbing the rounding errors. -/
lemma odd_mertens (n : ℕ) (hn : 1000000 ≤ n) :
    1000 * |∑ i ∈ range n, moebius (2*i+1)| ≤ 73*(n:ℤ) := by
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
  have hg : 1000 * (∑ i ∈ range n, g (2*n/(2*i+1))) ≤ 1167*(n:ℤ) :=
    charge_sum n hn
  let E := fun i : ℕ => 3038795305 * moebius (2*i+1) -
    moebius (2*i+1) * f (2*n/(2*i+1))
  have hp (i : ℕ) (hi : i ∈ range n) :
      16 * |E i| ≤ 3038795305 * g (2*n/(2*i+1)) := by
    let t := 2*n/(2*i+1)
    have ht : 1 ≤ t :=
      (Nat.le_div_iff_mul_le (by omega : 0 < 2*i+1)).mpr (by have := mem_range.mp hi; omega)
    have h : 16 * |3038795305 - f t| ≤ 3038795305 * g t := envelope t ht
    change 16 * |3038795305 * moebius (2*i+1) - moebius (2*i+1) * f t| ≤ 3038795305 * g t
    rw [mul_comm 3038795305 (moebius _), ← mul_sub,abs_mul]
    apply le_trans _ h
    apply mul_le_mul_of_nonneg_left _ (by decide)
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (abs_moebius_le_one (n := 2*i+1)) (abs_nonneg (3038795305 - f t))
  have hh := sum_le_sum hp
  rw [← mul_sum, ← mul_sum] at hh
  have he := (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs E (range n))
    (by decide : (0:ℤ) ≤ 16)).trans hh
  dsimp only [E] at he
  rw [sum_sub_distrib, ← mul_sum, hf] at he
  simp only [abs_eq_max_neg,max_def] at he ⊢
  split_ifs at he ⊢ <;> omega

end

section

lemma surviving (n p : ℕ) (hn : ¬9 ∣ n) (hp : Odd p) (hc : p.Coprime 3) :
    (#{i ∈ range n | p^2 ∣ 2*i+1 ∧ ¬9 ∣ 2*i+1 ∧ ¬9 ∣ 2*(n-1-i)+1} : ℚ) ≤
      (7/9) * n * (1/(p:ℚ)^2) + 5/2 := by
  let L := (range n).filter fun i => p^2 ∣ 2*i+1 ∧ i%9=4%9
  let R := (range n).filter fun i => p^2 ∣ 2*i+1 ∧ i%9=(n+4)%9
  let T := (range n).filter fun i => p^2 ∣ 2*i+1 ∧ ¬9 ∣ 2*i+1 ∧ ¬9 ∣ 2*(n-1-i)+1
  let A := (range n).filter fun i => p^2 ∣ 2*i+1
  have hd : Disjoint L R := by
    rw [disjoint_left]
    intro i hi hj
    simp only [L,R,mem_filter,mem_range] at hi hj
    omega
  have ht : Disjoint T (L ∪ R) := by
    rw [disjoint_left]
    intro i hi hj
    simp only [L,R,T,mem_filter,mem_range,mem_union] at hi hj
    omega
  have hs : T ∪ (L ∪ R) ⊆ A := by
    intro i hi
    simp only [T,L,R,A,mem_union,mem_filter] at hi ⊢
    rcases hi with ⟨hi,hp,_⟩ | ⟨hi,hp,_⟩ | ⟨hi,hp,_⟩ <;> exact ⟨hi,hp⟩
  have h := card_le_card hs
  rw [card_union_of_disjoint ht,card_union_of_disjoint hd] at h
  have hle : T.card+(n/(p^2*9)+n/(p^2*9)) ≤ A.card :=
    (Nat.add_le_add_left (Nat.add_le_add (ninth n p 4 hp hc) (ninth n p (n+4) hp hc)) T.card).trans h
  have hp0 := hp.pos
  have hl : (n:ℚ) * (1/(p:ℚ)^2)/9 ≤ (n/(p^2*9):ℕ) + (1:ℚ) := by
    have e : (n:ℚ) < (((n/(p^2*9) : ℕ) : ℚ)+1)*((p:ℚ)^2*9) := by
      exact_mod_cast (Nat.div_lt_iff_lt_mul (show 0 < p^2*9 by positivity)).mp
        (Nat.lt_succ_self (n/(p^2*9)))
    field_simp
    linarith
  have hh : (T.card : ℚ) + ((n/(p^2*9):ℕ) + ((n/(p^2*9):ℕ):ℚ)) ≤ A.card :=
    by exact_mod_cast hle
  have ha : (A.card : ℚ) ≤ n*(1/(p:ℚ)^2)+1/2 := mult_count n p hp
  change (T.card:ℚ) ≤ _
  linarith only [hl,hh,ha]

end

section

lemma later_primes (R : ℕ) (hr : 30 ≤ R) :
    (∑ i ∈ range R, if (2*i+5).Prime then 1/(((2*i+5:ℕ):ℚ)^2) else 0) ≤
      415/2000 - 1/9 := by
  have h := recip (R+1) (by omega)
  rw [sum_range_succ'] at h
  have h' := (le_add_of_nonneg_right (by positivity)).trans h
  simp only [mul_add,mul_one,add_assoc] at h'
  norm_num at h' ⊢
  linarith only [h']

set_option maxHeartbeats 800000 in
/-- Charge every multiple of nine first. For every other prime square,
retain only the positions not covered at either end. -/
lemma cover (n : ℕ) (hn : 1000000 ≤ n) (h9 : ¬ 9 ∣ n) :
    (#{j ∈ range n | 9 ∣ 2*j+1 ∨
      (moebius (2*j+1) = 0 ∧ ¬9 ∣ 2*j+1 ∧ ¬9 ∣ 2*(n-1-j)+1)} : ℚ) ≤
      (188/1000)*n := by
  let R := (2*n).sqrt/2
  have hr : 700 ≤ R := by
    have : 1400 ≤ (2*n).sqrt := Nat.le_sqrt.mpr (by omega)
    unfold R; omega
  have hl : 1400*R ≤ n := by
    have h1 : 2*R ≤ (2*n).sqrt := by unfold R; omega
    have h2 := (Nat.mul_self_le_mul_self h1).trans (Nat.sqrt_le (2*n))
    nlinarith
  let F := fun i => if (2*i+5).Prime then
    (range n).filter (fun j => (2*i+5)^2 ∣ 2*j+1 ∧ ¬9 ∣ 2*j+1 ∧ ¬9 ∣ 2*(n-1-j)+1)
    else ∅
  let A := (range n).filter fun i => 9 ∣ 2*i+1
  have sub : (range n).filter (fun j => 9 ∣ 2*j+1 ∨
      (moebius (2*j+1) = 0 ∧ ¬9 ∣ 2*j+1 ∧ ¬9 ∣ 2*(n-1-j)+1)) ⊆
      A ∪ (range R).biUnion F := by
    intro j hj
    obtain ⟨hj,hz|⟨hz,ha,hb⟩⟩ := mem_filter.mp hj
    · exact mem_union_left _ (mem_filter.mpr ⟨hj,hz⟩)
    apply mem_union_right
    have hlt := mem_range.mp hj
    have hns : ¬ Squarefree (2*j+1) := fun h => moebius_ne_zero_iff_squarefree.mpr h hz
    rw [Nat.squarefree_iff_prime_squarefree] at hns
    push Not at hns
    obtain ⟨p,hp,hd⟩ := hns
    have hne : p ≠ 2 := by intro h; subst p; omega
    have hne3 : p ≠ 3 := by intro h; subst p; exact ha hd
    have hs := Nat.le_sqrt.mpr ((Nat.le_of_dvd (by omega : 0 < 2*j+1) hd).trans (by omega : 2*j+1 ≤ 2*n))
    obtain ⟨a,he⟩ := hp.odd_of_ne_two hne
    have ht := hp.two_le
    have hpa : 2*(a-2)+5=p := by omega
    refine mem_biUnion.mpr ⟨a-2,mem_range.mpr (by unfold R; omega),?_⟩
    dsimp [F]
    rw [hpa,if_pos hp,sq]
    exact mem_filter.mpr ⟨hj,hd,ha,hb⟩
  have hsize := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le A.card))
  have hq : (1400:ℚ)*R ≤ n := by exact_mod_cast hl
  have he := later_primes R (by omega)
  have h3 : (A.card:ℚ) ≤ n*(1/(3:ℚ)^2)+1/2 := mult_count n 3 (by decide)
  calc
    _ ≤ (A.card:ℚ) + ∑ i ∈ range R, ((F i).card : ℚ) := by exact_mod_cast hsize
    _ ≤ (A.card:ℚ) + ∑ i ∈ range R, ((7/9:ℚ)*n*
        (if (2*i+5).Prime then 1/(((2*i+5:ℕ):ℚ)^2) else 0)+5/2) := by
      apply add_le_add_right
      apply sum_le_sum
      intro i hi
      dsimp [F]
      split
      next hp =>
        exact surviving n _ h9 ⟨i+2,by omega⟩ ((Nat.coprime_primes hp Nat.prime_three).mpr (by omega))
      next => norm_num
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_range,nsmul_eq_mul]
      have hh := mul_le_mul_of_nonneg_left he (by positivity : (0:ℚ) ≤ (7/9:ℚ)*n)
      linarith only [hh,hq,h3,show (1000000:ℚ) ≤ n by exact_mod_cast hn]

end

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f8133a52ae1264e0ca207f7615249a788915640f/reductions/oeis-a081237.R1.H2.R2.lean#L339-L384 (via LTS Wiki)
-- Credit: @minimumnz. Adapted the pointwise inequality to the new estimates.
lemma point (x y s z : ℤ) (i n : ℕ) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hs : s = 1 ∨ s = -1) (hz : 0 ≤ z) (he : x = 0 ∨ y = 0 → 1 ≤ z)
    (h : x = s → y = s → i = n/2) :
    1+x*y+s*x+s*y ≤ 2*z+4*(if i=n/2 then (1:ℤ) else 0) := by
  rw [abs_le] at hx hy
  obtain ⟨hxl,hxu⟩ := hx
  obtain ⟨hyl,hyu⟩ := hy
  rcases hs with rfl|rfl <;> interval_cases x <;> interval_cases y <;>
    split_ifs <;> norm_num at * <;> omega

set_option maxHeartbeats 650000 in
/-- One correlation bound supplies both signs, independently of the
value at n or any restrictions on the prime divisors of n. -/
lemma both (n : ℕ) (hn : 1000000 ≤ n) (h9 : ¬9 ∣ n)
    (h₂ : -(n:ℤ) ≤ 10 * (∑ i ∈ range n, moebius (2*i+1)*moebius (2*(n-1-i)+1)))
    (s : ℤ) (hs : s = 1 ∨ s = -1) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ moebius (n-k) = s ∧ moebius (n+k) = s := by
  by_contra none
  let m := fun i : ℕ => moebius (2*i+1)
  let z := fun i : ℕ => if 9 ∣ 2*i+1 ∨
    (m i = 0 ∧ ¬9 ∣ 2*i+1 ∧ ¬9 ∣ 2*(n-1-i)+1) then (1:ℤ) else 0
  have hz (i : ℕ) : 0 ≤ z i := by unfold z; split <;> norm_num
  have hh : (∑ i ∈ range n, (1+m i*m (n-1-i)+s*m i+s*m (n-1-i))) ≤
      ∑ i ∈ range n, (2*(z i+z (n-1-i))+4*(if i=n/2 then (1:ℤ) else 0)) := by
    apply sum_le_sum
    intro i hi
    rw [mem_range] at hi
    apply point _ _ _ _ _ _ abs_moebius_le_one abs_moebius_le_one hs (add_nonneg (hz i) (hz _))
    · intro he
      dsimp only [z]
      rw [show n-1-(n-1-i) = i by omega]
      change m i = 0 ∨ m (n-1-i) = 0 at he
      rcases he with he|he <;> split_ifs <;> omega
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
  simp only [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,
    mul_one,sum_range_reflect m n,sum_range_reflect z n,sum_ite_eq',mem_range,
    if_pos (show n/2 < n by omega)] at hh
  have he : 1000 * #{i ∈ range n | 9 ∣ 2*i+1 ∨
      (moebius (2*i+1) = 0 ∧ ¬9 ∣ 2*i+1 ∧ ¬9 ∣ 2*(n-1-i)+1)} ≤ 188*n := by
    exact_mod_cast (show (1000:ℚ) * #{i ∈ range n | 9 ∣ 2*i+1 ∨
      (moebius (2*i+1) = 0 ∧ ¬9 ∣ 2*i+1 ∧ ¬9 ∣ 2*(n-1-i)+1)} ≤ 188*n by
      linarith [cover n hn h9])
  dsimp [z,m] at hh
  simp only [sum_boole] at hh
  have h₁ := odd_mertens n hn
  simp only [abs_eq_max_neg,max_def] at h₁
  rcases hs with rfl|rfl <;> simp only [neg_mul,one_mul] at hh <;> split at h₁ <;> omega

end

theorem main : H1 → H2 → OMA.R_oeis_a081237_R2.H1 := by
  intro h₁ h₂ n hn hs hm hq
  rcases lt_or_ge n 1000000 with h|h
  · exact h₁ n hn h hs hm hq
  · have h9 : ¬ 9 ∣ n := by
      intro hd
      have he := Nat.isUnit_iff.mp (hs 3 hd)
      omega
    exact both n h h9 (h₂ n h hs hm hq) 1 (Or.inl rfl)

end OMA.R_oeis_a081237_R2_H1_R1
