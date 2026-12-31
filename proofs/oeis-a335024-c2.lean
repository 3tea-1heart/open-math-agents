import OMAStatements.S_oeis_a335024_c2
import Mathlib

namespace OMA.P_oeis_a335024_c2

open OMA.S_oeis_a335024_c2 Finset

/-! ### The criterion -/

lemma g_mul_den (n : ℕ) : g n * (harmonic n).den = n.factorial := by
  set x := harmonic n with hx
  have hS : ((∑ i ∈ Finset.Icc 1 n, n.factorial / i : ℕ) : ℚ) = n.factorial * x := by
    rw [hx, harmonic_eq_sum_Icc, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    rw [Nat.cast_div (Nat.dvd_factorial (by omega) hi.2)
      (Nat.cast_ne_zero.2 (by omega)), div_eq_mul_inv]
  set S := ∑ i ∈ Finset.Icc 1 n, n.factorial / i with hSd
  have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have h1 : (S : ℤ) * x.den = n.factorial * x.num := by
    have : (S : ℚ) * x.den = n.factorial * x.num := by
      rw [hS, mul_assoc, Rat.mul_den_eq_num]
    exact_mod_cast this
  have h2 : (x.den : ℤ) ∣ n.factorial := by
    have h3 : (x.den : ℤ) ∣ n.factorial * x.num := ⟨S, by rw [← h1]; ring⟩
    refine IsCoprime.dvd_of_dvd_mul_right ?_ h3
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    exact x.reduced
  obtain ⟨c, hc⟩ := Int.natCast_dvd_natCast.1 h2
  have h4 : S = c * x.num.natAbs := by
    have h5 : (S : ℤ) = c * x.num := by
      have h6 : (x.den : ℤ) ≠ 0 := by exact_mod_cast x.den_nz
      apply mul_right_cancel₀ h6
      rw [h1, hc]; push_cast; ring
    have := congrArg Int.natAbs h5
    rwa [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at this
  have h7 : g n = c := by
    unfold g
    rw [← hSd, h4, hc, mul_comm x.den c, Nat.gcd_mul_left, Nat.gcd_comm]
    rw [show Nat.gcd x.num.natAbs x.den = 1 from x.reduced, mul_one]
  rw [h7, hc, mul_comm]

lemma crit (n : ℕ) : a n = 1 ↔ Nat.Coprime (n + 1) (harmonic n).den := by
  set x := harmonic n with hx
  set y := harmonic (n + 1) with hy
  have hxy : y = x + (((n + 1 : ℕ) : ℚ))⁻¹ := harmonic_succ n
  have h1 := g_mul_den n
  have h2 := g_mul_den (n + 1)
  rw [← hx] at h1
  rw [← hy, Nat.factorial_succ, ← h1] at h2
  have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hn : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hyf : y = ((x.num * (n + 1 : ℕ) + x.den : ℤ) : ℚ) / (((n + 1 : ℕ) * x.den : ℕ) : ℤ) := by
    rw [hxy]; nth_rewrite 1 [← Rat.num_div_den x]; push_cast; push_cast at hn; field_simp
  have hdv : y.den ∣ (n + 1) * x.den := by
    have := Rat.den_dvd (x.num * (n + 1 : ℕ) + x.den : ℤ) (((n + 1 : ℕ) * x.den : ℕ) : ℤ)
    rw [Rat.divInt_eq_div, ← hyf] at this
    exact Int.natCast_dvd_natCast.1 this
  obtain ⟨t, ht⟩ := hdv
  have hyp : 0 < y.den := y.den_pos
  have hgp : 0 < g n := Nat.gcd_pos_of_pos_left _ (Nat.factorial_pos n)
  have h3 : g (n + 1) = g n * t := by
    apply Nat.eq_of_mul_eq_mul_right hyp
    rw [h2]
    calc (n + 1) * (g n * x.den) = g n * ((n + 1) * x.den) := by ring
      _ = _ := by rw [ht]; ring
  have h4 : a n = t := by unfold a; rw [h3, Nat.mul_div_cancel_left _ hgp]
  rw [h4]
  constructor
  · rintro rfl
    by_contra h5
    obtain ⟨q, hq, ⟨m, hm⟩, ⟨d, hdd⟩⟩ := Nat.Prime.not_coprime_iff_dvd.1 h5
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
    have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hdd)
    have h6 : y = ((x.num * m + d : ℤ) : ℚ) / ((m * (q * d) : ℕ) : ℤ) := by
      rw [hyf, hm, hdd]
      have : (m : ℚ) ≠ 0 := by positivity
      have : (d : ℚ) ≠ 0 := by positivity
      push_cast; field_simp
    have h7 := Rat.den_dvd (x.num * m + d : ℤ) ((m * (q * d) : ℕ) : ℤ)
    rw [Rat.divInt_eq_div, ← h6] at h7
    have h8 := Nat.le_of_dvd (Nat.mul_pos hm0 (Nat.mul_pos hq.pos hd0)) (Int.natCast_dvd_natCast.1 h7)
    rw [mul_one, hm, hdd] at ht
    rw [← ht] at h8
    have := hq.two_le
    nlinarith [Nat.mul_pos hm0 (Nat.mul_pos hq.pos hd0)]
  · intro h5
    have h6 : y.den = (n + 1) * x.den := by
      have h7 := Rat.den_div_eq_of_coprime (a := x.num * (n + 1 : ℕ) + x.den) (b := (((n + 1) * x.den : ℕ) : ℤ))
        (by exact_mod_cast Nat.mul_pos (Nat.succ_pos n) x.den_pos) ?_
      · rw [← hyf] at h7; exact_mod_cast h7
      · rw [Int.natAbs_natCast]
        have hc : IsCoprime ((n + 1 : ℕ) : ℤ) (x.den : ℤ) := Nat.isCoprime_iff_coprime.2 h5
        have hr : IsCoprime x.num (x.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 x.reduced
        have h8 : IsCoprime (x.num * (n + 1 : ℕ) + x.den) (((n + 1 : ℕ) : ℤ) * (x.den : ℤ)) := by
          refine IsCoprime.mul_right ?_ ?_
          · have := (hc.symm).add_mul_left_left x.num
            rwa [add_comm, mul_comm ((n + 1 : ℕ) : ℤ)] at this
          · have := (hr.mul_left hc).add_mul_left_left 1
            rwa [mul_one] at this
        have h9 := Int.isCoprime_iff_gcd_eq_one.1 h8
        rw [← Nat.cast_mul] at h9
        exact h9
    rw [h6] at ht
    have h10 : 0 < (n + 1) * x.den := Nat.mul_pos (Nat.succ_pos n) x.den_pos
    exact (Nat.eq_of_mul_eq_mul_left h10 (by rw [mul_one]; exact ht)).symm

/-! ### Divisibility of rational numbers by powers of p -/

section pad
variable (p : ℕ) [hp : Fact p.Prime]

/-- `x` is divisible by `p^j` among the rationals with denominator prime to `p`. -/
def D (j : ℤ) (x : ℚ) : Prop := padicNorm p x ≤ (p : ℚ) ^ (-j)

variable {p}

lemma pq : (0 : ℚ) < p := by exact_mod_cast hp.out.pos
lemma pq1 : (1 : ℚ) ≤ p := by exact_mod_cast hp.out.one_le

lemma D.mono {i j : ℤ} {x : ℚ} (h : D p j x) (hij : i ≤ j) : D p i x :=
  h.trans (zpow_le_zpow_right₀ pq1 (by omega))

lemma D.add {j : ℤ} {x y : ℚ} (hx : D p j x) (hy : D p j y) : D p j (x + y) :=
  padicNorm.nonarchimedean.trans (max_le hx hy)

lemma D.sub {j : ℤ} {x y : ℚ} (hx : D p j x) (hy : D p j y) : D p j (x - y) :=
  padicNorm.sub.trans (max_le hx hy)

lemma D.sum {ι : Type} {s : Finset ι} {f : ι → ℚ} {j : ℤ} (h : ∀ i ∈ s, D p j (f i)) : D p j (∑ i ∈ s, f i) :=
  padicNorm.sum_le' h (zpow_nonneg pq.le _)

lemma D.mul {i j : ℤ} {x y : ℚ} (hx : D p i x) (hy : D p j y) : D p (i + j) (x * y) := by
  unfold D
  rw [padicNorm.mul, neg_add, zpow_add₀ pq.ne']
  exact mul_le_mul hx hy (padicNorm.nonneg _) (zpow_nonneg pq.le _)

lemma D_int (z : ℤ) : D p 0 z := by unfold D; simpa using padicNorm.of_int z

lemma D_nat (z : ℕ) : D p 0 z := by unfold D; simpa using padicNorm.of_nat z

lemma D_p : D p 1 (p : ℚ) := by unfold D; rw [padicNorm.padicNorm_p_of_prime, zpow_neg_one]

lemma D_pinv : D p (-1) ((p : ℚ)⁻¹) := by
  unfold D
  rw [← one_div, padicNorm.div, padicNorm.one, padicNorm.padicNorm_p_of_prime]; simp

lemma D_ppow (k : ℕ) : D p k ((p : ℚ) ^ k) := by
  induction k with
  | zero => simpa using D_nat (p := p) 1
  | succ k ih => rw [pow_succ]; push_cast; exact ih.mul D_p

lemma D_inv {u : ℕ} (hu : ¬ p ∣ u) : D p 0 ((u : ℚ)⁻¹) := by
  unfold D
  rw [← one_div, padicNorm.div, padicNorm.one, (padicNorm.nat_eq_one_iff u).2 hu]; simp

lemma D_cancel {u : ℕ} (hu : ¬ p ∣ u) {j : ℤ} {x : ℚ} (h : D p j (u * x)) : D p j x := by
  have h0 : (u : ℚ) ≠ 0 := by rintro h; exact hu (by rw [Nat.cast_eq_zero.1 h]; exact dvd_zero p)
  have := (D_inv hu).mul h
  rwa [zero_add, inv_mul_cancel_left₀ h0] at this

lemma D_den (x : ℚ) : D p 0 x ↔ ¬ p ∣ x.den := by
  constructor
  · intro h h1
    have h2 : ¬ (p : ℤ) ∣ x.num := fun h3 =>
      Nat.Prime.not_dvd_one hp.out (x.reduced ▸ Nat.dvd_gcd (Int.natCast_dvd.1 h3) h1)
    have h3 := (padicNorm.int_eq_one_iff (p := p) x.num).2 h2
    have h4 := (padicNorm.nat_lt_one_iff (p := p) x.den).2 h1
    unfold D at h
    rw [neg_zero, zpow_zero] at h
    have h5 : padicNorm p x * padicNorm p x.den = 1 := by rw [← padicNorm.mul, Rat.mul_den_eq_num, h3]
    nlinarith [padicNorm.nonneg (p := p) x, padicNorm.nonneg (p := p) (x.den : ℚ)]
  · intro h
    have := (D_int (p := p) x.num).mul (D_inv h)
    rwa [← div_eq_mul_inv, Rat.num_div_den, add_zero] at this

lemma D_num {x : ℚ} (hx : ¬ p ∣ x.den) (j : ℕ) : D p j x ↔ (p : ℤ) ^ j ∣ x.num := by
  have h := padicNorm.dvd_iff_norm_le (p := p) (n := j) (z := x.num)
  push_cast at h
  rw [h, ← Rat.mul_den_eq_num x, padicNorm.mul, (padicNorm.nat_eq_one_iff x.den).2 hx, mul_one]; rfl

/-! ### Harmonic numbers at prime powers -/

variable (p) in
/-- Sum of the inverses of the numbers below `p^i` that are prime to `p`. -/
def S (i : ℕ) : ℚ := ∑ u ∈ (range (p ^ i)).filter (fun u => ¬ p ∣ u), (u : ℚ)⁻¹

variable (p) in
def h (k : ℕ) : ℚ := harmonic (p ^ k - 1)

lemma h_eq (k : ℕ) : h p k = ∑ u ∈ range (p ^ k), (u : ℚ)⁻¹ := by
  have h1 : p ^ k = p ^ k - 1 + 1 := (Nat.succ_pred_eq_of_pos (pow_pos hp.out.pos k)).symm
  rw [h1, Finset.sum_range_succ']
  simp [h, harmonic]

lemma h_succ (k : ℕ) : h p (k + 1) = S p (k + 1) + (p : ℚ)⁻¹ * h p k := by
  rw [h_eq, h_eq, ← Finset.sum_filter_add_sum_filter_not (range (p ^ (k + 1))) (fun u => ¬ p ∣ u)]
  congr 1
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun v _ => p * v) ?_ ?_ ?_ ?_
  · intro v hv
    rw [mem_range] at hv
    simp only [mem_filter, mem_range, not_not]
    exact ⟨by rw [pow_succ, mul_comm]; exact Nat.mul_lt_mul_of_pos_right hv hp.out.pos, dvd_mul_right _ _⟩
  · intro v _ w _ hvw; exact Nat.eq_of_mul_eq_mul_left hp.out.pos hvw
  · intro u hu
    simp only [mem_filter, mem_range, not_not] at hu
    obtain ⟨hu, v, rfl⟩ := hu
    refine ⟨v, ?_, rfl⟩
    rw [pow_succ, mul_comm (p ^ k)] at hu
    exact mem_range.2 (Nat.lt_of_mul_lt_mul_left hu)
  · intro v _; push_cast; rw [mul_inv]

lemma S_zero (i : ℕ) : D p 0 (S p i) := D.sum fun u hu => D_inv (mem_filter.1 hu).2

lemma two_S (i : ℕ) (hi : 1 ≤ i) : 2 * S p i =
    (p : ℚ) ^ i * ∑ u ∈ (range (p ^ i)).filter (fun u => ¬ p ∣ u), (u : ℚ)⁻¹ * ((p ^ i - u : ℕ) : ℚ)⁻¹ := by
  have hd : p ∣ p ^ i := dvd_pow_self p (by omega)
  have h1 : S p i = ∑ u ∈ (range (p ^ i)).filter (fun u => ¬ p ∣ u), ((p ^ i - u : ℕ) : ℚ)⁻¹ := by
    unfold S
    have h2 : ∀ u ∈ (range (p ^ i)).filter (fun u => ¬ p ∣ u),
        p ^ i - u ∈ (range (p ^ i)).filter (fun u => ¬ p ∣ u) := by
      intro u hu
      rw [mem_filter, mem_range] at hu ⊢
      have h3 : u ≠ 0 := by rintro rfl; exact hu.2 (dvd_zero p)
      refine ⟨by omega, fun h4 => hu.2 ?_⟩
      have := Nat.dvd_sub hd h4
      rwa [Nat.sub_sub_self hu.1.le] at this
    refine Finset.sum_bij' (fun u _ => p ^ i - u) (fun u _ => p ^ i - u) h2 h2 ?_ ?_ ?_
    · intro u hu; exact Nat.sub_sub_self (mem_range.1 (mem_filter.1 hu).1).le
    · intro u hu; exact Nat.sub_sub_self (mem_range.1 (mem_filter.1 hu).1).le
    · intro u hu; rw [Nat.sub_sub_self (mem_range.1 (mem_filter.1 hu).1).le]
  rw [two_mul]
  nth_rewrite 2 [h1]
  unfold S
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [mem_filter, mem_range] at hu
  have h3 : (u : ℚ) ≠ 0 := by
    have : u ≠ 0 := by rintro rfl; exact hu.2 (dvd_zero p)
    exact_mod_cast this
  have h4 : ((p ^ i - u : ℕ) : ℚ) ≠ 0 := by
    have : p ^ i - u ≠ 0 := by omega
    exact_mod_cast this
  have h5 : (p : ℚ) ^ i = u + ((p ^ i - u : ℕ) : ℚ) := by rw [Nat.cast_sub hu.1.le]; push_cast; ring
  rw [h5]; field_simp; ring

lemma nd_sub {i u : ℕ} (hi : 1 ≤ i) (hu : u ∈ (range (p ^ i)).filter (fun u => ¬ p ∣ u)) : ¬ p ∣ p ^ i - u := by
  rw [mem_filter, mem_range] at hu
  intro h4
  have := Nat.dvd_sub (dvd_pow_self p (by omega : i ≠ 0)) h4
  rw [Nat.sub_sub_self hu.1.le] at this
  exact hu.2 this

lemma nd_two (h2 : p ≠ 2) : ¬ p ∣ 2 := fun h => h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h)

lemma S_D (h2 : p ≠ 2) (i : ℕ) (hi : 1 ≤ i) : D p i (S p i) := by
  refine D_cancel (nd_two h2) ?_
  push_cast
  rw [two_S i hi, ← add_zero (i : ℤ)]
  refine (D_ppow i).mul (D.sum fun u hu => ?_)
  have := (D_inv (mem_filter.1 hu).2).mul (D_inv (nd_sub hi hu))
  rwa [add_zero] at this

lemma sq_sum (h2 : p ≠ 2) (h3 : p ≠ 3) :
    D p 1 (∑ u ∈ (range (p ^ 1)).filter (fun u => ¬ p ∣ u), (u : ℚ)⁻¹ * (u : ℚ)⁻¹) := by
  rw [pow_one]
  set A := (range p).filter (fun u => ¬ p ∣ u) with hA
  set T := ∑ u ∈ A, (u : ℚ)⁻¹ * (u : ℚ)⁻¹ with hT
  have hm : ∀ u ∈ A, 2 * u % p ∈ A := by
    intro u hu
    rw [hA, mem_filter, mem_range] at hu ⊢
    refine ⟨Nat.mod_lt _ hp.out.pos, fun h => ?_⟩
    rcases (Nat.Prime.dvd_mul hp.out).1 ((Nat.dvd_mod_iff dvd_rfl).1 h) with h | h
    · exact nd_two h2 h
    · exact hu.2 h
  have hinj : ∀ u ∈ A, ∀ v ∈ A, 2 * u % p = 2 * v % p → u = v := by
    intro u hu v hv huv
    rw [hA, mem_filter, mem_range] at hu hv
    have hc : Nat.Coprime p 2 := (Nat.Prime.coprime_iff_not_dvd hp.out).2 (nd_two h2)
    have := Nat.ModEq.cancel_left_of_coprime hc huv
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hu.1, Nat.mod_eq_of_lt hv.1] at this
  have himg : A.image (fun u => 2 * u % p) = A := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨u, hu, rfl⟩ := mem_image.1 hx; exact hm u hu
    · rw [Finset.card_image_of_injOn fun u hu v hv => hinj u hu v hv]
  have h4 : T = ∑ u ∈ A, ((2 * u % p : ℕ) : ℚ)⁻¹ * ((2 * u % p : ℕ) : ℚ)⁻¹ := by
    rw [hT]
    nth_rewrite 1 [← himg]
    rw [Finset.sum_image fun u hu v hv => hinj u hu v hv]
  have h5 : D p 1 (((2 * 2 : ℕ) : ℚ) * T - T) := by
    nth_rewrite 1 [h4]
    rw [Finset.mul_sum, hT, ← Finset.sum_sub_distrib]
    refine D.sum fun u hu => ?_
    have hx := hm u hu
    rw [hA, mem_filter, mem_range] at hu hx
    set x := 2 * u % p with hxd
    set t := 2 * u / p
    have h6 : (2 * u : ℚ) = p * t + x := by exact_mod_cast (Nat.div_add_mod (2 * u) p).symm
    have hu0 : (u : ℚ) ≠ 0 := by
      have : u ≠ 0 := by rintro rfl; exact hu.2 (dvd_zero p)
      exact_mod_cast this
    have hx0 : (x : ℚ) ≠ 0 := by
      have : x ≠ 0 := by intro h; exact hx.2 (h ▸ dvd_zero p)
      exact_mod_cast this
    have h7 : ((2 * 2 : ℕ) : ℚ) * ((x : ℚ)⁻¹ * (x : ℚ)⁻¹) - (u : ℚ)⁻¹ * (u : ℚ)⁻¹ =
        p * ((((t * (2 * u + x) : ℕ) : ℚ)) * (((x : ℚ)⁻¹ * (x : ℚ)⁻¹) * ((u : ℚ)⁻¹ * (u : ℚ)⁻¹))) := by
      have h8 : (p : ℚ) * t = 2 * u - x := by linarith
      push_cast
      field_simp
      linear_combination (-(2 * (u : ℚ) + x)) * h8
    rw [h7]
    have i1 := (D_inv hx.2).mul (D_inv hx.2)
    have i2 := (D_inv hu.2).mul (D_inv hu.2)
    have := D_p.mul ((D_nat (p := p) (t * (2 * u + x))).mul (i1.mul i2))
    exact this.mono (by norm_num)
  have h9 : ((2 * 2 : ℕ) : ℚ) * T - T = ((3 : ℕ) : ℚ) * T := by push_cast; ring
  rw [h9] at h5
  exact D_cancel (fun h => h3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).1 h)) h5

/-- Wolstenholme's theorem. -/
lemma S_one (h2 : p ≠ 2) (h3 : p ≠ 3) : D p 2 (S p 1) := by
  refine D_cancel (nd_two h2) ?_
  push_cast
  rw [two_S 1 le_rfl, show (2 : ℤ) = ((1 : ℕ) : ℤ) + 1 by norm_num]
  refine (D_ppow 1).mul ?_
  have h4 : D p 1 (∑ u ∈ (range (p ^ 1)).filter (fun u => ¬ p ∣ u),
      ((u : ℚ)⁻¹ * ((p ^ 1 - u : ℕ) : ℚ)⁻¹ + (u : ℚ)⁻¹ * (u : ℚ)⁻¹)) := by
    refine D.sum fun u hu => ?_
    have hv := nd_sub le_rfl hu
    rw [mem_filter, mem_range] at hu
    have hu0 : (u : ℚ) ≠ 0 := by
      have : u ≠ 0 := by rintro rfl; exact hu.2 (dvd_zero p)
      exact_mod_cast this
    have hv0 : ((p ^ 1 - u : ℕ) : ℚ) ≠ 0 := by
      have : p ^ 1 - u ≠ 0 := by omega
      exact_mod_cast this
    have h5 : (p : ℚ) = u + ((p ^ 1 - u : ℕ) : ℚ) := by rw [Nat.cast_sub hu.1.le]; push_cast; ring
    have h6 : (u : ℚ)⁻¹ * ((p ^ 1 - u : ℕ) : ℚ)⁻¹ + (u : ℚ)⁻¹ * (u : ℚ)⁻¹ =
        p * (((u : ℚ)⁻¹ * (u : ℚ)⁻¹) * ((p ^ 1 - u : ℕ) : ℚ)⁻¹) := by
      have h7 : ((p ^ 1 - u : ℕ) : ℚ) = p - u := by linarith
      rw [h7] at hv0 ⊢; field_simp; ring
    rw [h6]
    exact (D_p.mul (((D_inv hu.2).mul (D_inv hu.2)).mul (D_inv hv))).mono (by norm_num)
  have h7 := h4.sub (sq_sum h2 h3)
  rw [Finset.sum_add_distrib, add_sub_cancel_right] at h7
  exact h7

/-- One step down. -/
lemma step (k : ℕ) (j : ℤ) (hS : D p j (S p (k + 1))) : D p j (h p (k + 1)) ↔ D p (j + 1) (h p k) := by
  have hp0 : (p : ℚ) ≠ 0 := pq.ne'
  rw [h_succ]
  constructor
  · intro h1
    have h2 := D_p.mul (h1.sub hS)
    rwa [add_sub_cancel_left, mul_inv_cancel_left₀ hp0, add_comm] at h2
  · intro h1
    have h2 := D_pinv.mul h1
    refine hS.add (h2.mono (by omega))

lemma h_zero : h p 0 = 0 := by simp [h]

lemma h_one : h p 1 = S p 1 := by rw [h_succ, h_zero, mul_zero, add_zero]

lemma a_iff (k : ℕ) (hk : 1 ≤ k) : a (p ^ k - 1) = 1 ↔ D p 0 (h p k) := by
  rw [crit, Nat.sub_add_cancel (pow_pos hp.out.pos k), D_den, ← Nat.Prime.coprime_iff_not_dvd hp.out]
  exact Nat.coprime_pow_left_iff (by omega) _ _

lemma wol : D p 3 (h p 1) ↔ (p : ℤ) ^ 3 ∣ (harmonic (p - 1)).num := by
  have h1 : D p 0 (h p 1) := by rw [h_one]; exact S_zero 1
  have h2 := D_num ((D_den _).1 h1) 3
  unfold h at h2 ⊢
  rw [pow_one] at h2 ⊢
  exact_mod_cast h2

lemma D_zero_down (k : ℕ) (h1 : D p 0 (h p (k + 1))) : D p 0 (h p k) :=
  ((step k 0 (S_zero _)).1 h1).mono (by norm_num)

lemma chain (h2 : p ≠ 2) (k : ℕ) : D p 0 (h p (k + 4)) ↔ D p 2 (h p (k + 2)) := by
  rw [step (k + 3) 0 (S_zero _), step (k + 2) (0 + 1) ((S_D h2 (k + 3) (by omega)).mono (by push_cast; omega))]
  norm_num

lemma bottom (h2 : p ≠ 2) : D p 2 (h p 2) ↔ D p 3 (h p 1) := by
  rw [step 1 2 ((S_D h2 2 (by omega)).mono (by norm_num))]; norm_num

lemma down (h2 : p ≠ 2) (k : ℕ) (h1 : D p 2 (h p (k + 2))) : D p 2 (h p 2) := by
  induction k with
  | zero => exact h1
  | succ k ih =>
    refine ih ?_
    exact ((step (k + 2) 2 ((S_D h2 (k + 3) (by omega)).mono (by push_cast; omega))).1 h1).mono (by norm_num)

end pad

lemma two_bad (k : ℕ) (hk : 2 ≤ k) : ¬ D 2 0 (h 2 k) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction k with
  | zero =>
    rw [D_den]
    have : (h 2 (2 + 0)).den = 6 := by unfold h; norm_num [harmonic, Finset.sum_range_succ]
    rw [this]; norm_num
  | succ k ih => exact fun h1 => ih (by omega) (D_zero_down _ h1)

theorem partB (p k : ℕ) (hp : p.Prime) (h1 : 1 ≤ k) (h3 : k ≤ 3) : a (p ^ k - 1) = 1 ↔ k < p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [a_iff k h1]
  by_cases h2 : p = 2
  · subst h2
    constructor
    · intro h; by_contra h4; exact two_bad k (by omega) h
    · intro h
      obtain rfl : k = 1 := by omega
      rw [h_one]; exact S_zero 1
  have hS1 := S_D h2 1 le_rfl
  have hS2 := S_D h2 2 (by omega)
  have k1 : D p 0 (h p 1) := by rw [h_one]; exact S_zero 1
  have k2 : D p 0 (h p 2) := (step 1 0 (S_zero _)).2 (by rw [h_one]; exact hS1)
  have k3 : D p 0 (h p 3) ↔ D p 2 (h p 1) := by
    rw [step 2 0 (S_zero _), step 1 (0 + 1) (hS2.mono (by norm_num))]; norm_num
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  by_cases h4 : p = 3
  · subst h4
    interval_cases k
    · exact iff_of_true k1 (by norm_num)
    · exact iff_of_true k2 (by norm_num)
    · refine iff_of_false (fun h6 => ?_) (by norm_num)
      have h5 := (D_num ((D_den _).1 k1) 2).1 (by exact_mod_cast k3.1 h6)
      have : (h 3 1).num = 3 := by unfold h; norm_num [harmonic, Finset.sum_range_succ]
      rw [this] at h5; norm_num at h5
  · refine iff_of_true ?_ (by omega)
    interval_cases k
    · exact k1
    · exact k2
    · exact k3.2 (by rw [h_one]; exact S_one h2 h4)

theorem partD (p k : ℕ) (hp : p.Prime) (h4 : 4 ≤ k) (h1 : a (p ^ k - 1) = 1) :
    (p : ℤ) ^ 3 ∣ (harmonic (p - 1)).num := by
  have : Fact p.Prime := ⟨hp⟩
  rw [a_iff k (by omega)] at h1
  by_cases h2 : p = 2
  · subst h2; exact absurd h1 (two_bad k (by omega))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h4
  exact wol.1 ((bottom h2).1 (down h2 k ((chain h2 k).1 h1)))

theorem partC (p : ℕ) (hp : p.Prime) : a (p ^ 4 - 1) = 1 ↔ (p : ℤ) ^ 3 ∣ (harmonic (p - 1)).num := by
  refine ⟨partD p 4 hp le_rfl, fun h1 => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  by_cases h2 : p = 2
  · subst h2; norm_num [harmonic, Finset.sum_range_succ] at h1
  rw [a_iff 4 (by omega)]
  exact (chain h2 0).2 ((bottom h2).2 (wol.2 h1))

theorem partE : ¬ (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ k < p ∧ n + 1 = p ^ k)) := by
  intro h1
  have h2 := (h1 (5 ^ 4 - 1) (by norm_num)).2 ⟨5, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have h3 := partD 5 4 (by norm_num) le_rfl h2
  have h4 : (harmonic (5 - 1)).num = 25 := by norm_num [harmonic, Finset.sum_range_succ]
  rw [h4] at h3; norm_num at h3

end OMA.P_oeis_a335024_c2

open OMA.P_oeis_a335024_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a335024_c2.main :=
  ⟨fun n _ => crit n, partB, partC, partD, partE⟩
