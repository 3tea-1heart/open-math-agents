import OMAReductions.R_Erdos50_erdos_50_R2_H1_R1

/-! Divisor weights for one-sided increments of the totient distribution. -/

-- Reduction Erdos50.erdos_50.R2.H1.R1.H1.R1 of step Erdos50.erdos_50.R2.H1.R1.H1
-- Credit: @dronhond

namespace OMA.R_Erdos50_erdos_50_R2_H1_R1_H1_R1

open Set Filter Topology

/- An arithmetic criterion at irrational points below one half.
For Q = m!, the mass attached to d | Q is exactly φ(Q / d) / Q. We work with
left intervals, so the strict cutoff in the distribution is preserved.
At m comparable to h^(-4), the approximation error is of order h².
The two estimates below are open. The first only needs a sequence of scales
and discards small divisors. The second controls the remaining large tail. -/

/-- Sparse mass from moderate divisors at arbitrarily fine scales. -/
def H1 : Prop :=
  ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), Irrational x →
    (∃ C > (0 : ℝ), ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ → ∀ D : Finset ℕ,
      (∀ d ∈ D, 0 < d) → (∀ d ∈ D, ∏ p ∈ d.primeFactors, p = d) →
      (∀ d ∈ D, ∀ p ∈ d.primeFactors, h * (p : ℝ) < 1) →
      (∀ d ∈ D, |(d.totient : ℝ) / d - x| ≤ h) →
      (∑ d ∈ D, (d : ℝ)⁻¹) ≤ C * h * (1 + Real.log h⁻¹)) →
    ∀ A : ℕ, 0 < A → ∀ ε > (0 : ℝ), ∃ K > (0 : ℝ), ∀ δ > (0 : ℝ),
      ∃ (h : ℝ) (m : ℕ), 0 < h ∧ h < δ ∧
        1 ≤ (m : ℝ) * (h ^ 2) ^ 2 ∧ (m : ℝ) * (h ^ 2) ^ 2 ≤ 2 ∧
        ∀ D : Finset ℕ, (∀ d ∈ D, d ∣ m.factorial ∧
          x - h ≤ (d.totient : ℝ) / d ∧ (d.totient : ℝ) / d < x ∧
          K ≤ (d : ℝ) * h * (1 + Real.log h⁻¹) ∧ d ≤ m ^ A) →
          (∑ d ∈ D, ((m.factorial / d).totient : ℝ)) ≤ ε * h * (m.factorial : ℝ)

/-- Uniform smallness of the mass beyond a sufficiently large power of m. -/
def H2 : Prop :=
  ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), Irrational x →
    (∃ C > (0 : ℝ), ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ → ∀ D : Finset ℕ,
      (∀ d ∈ D, 0 < d) → (∀ d ∈ D, ∏ p ∈ d.primeFactors, p = d) →
      (∀ d ∈ D, ∀ p ∈ d.primeFactors, h * (p : ℝ) < 1) →
      (∀ d ∈ D, |(d.totient : ℝ) / d - x| ≤ h) →
      (∑ d ∈ D, (d : ℝ)⁻¹) ≤ C * h * (1 + Real.log h⁻¹)) →
    ∀ ε > (0 : ℝ), ∃ A : ℕ, 0 < A ∧ ∃ δ > (0 : ℝ), ∀ h : ℝ, 0 < h → h < δ →
      ∀ m : ℕ, 1 ≤ (m : ℝ) * (h ^ 2) ^ 2 → (m : ℝ) * (h ^ 2) ^ 2 ≤ 2 →
        ∀ D : Finset ℕ, (∀ d ∈ D, d ∣ m.factorial ∧
          x - h ≤ (d.totient : ℝ) / d ∧ (d.totient : ℝ) / d < x ∧ m ^ A < d) →
          (∑ d ∈ D, ((m.factorial / d).totient : ℝ)) ≤ ε * h * (m.factorial : ℝ)

-- Periodic truncation adapted from the following proof, found via LTS Wiki.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/33d510b198687228c8ec25fcd6b34ea0936163a8/proofs/Erdos50.erdos_50.R1.H1.R1.H1.R1.H1.lean
namespace PhiTruncation
private lemma phi_product (n : ℕ) :
    (n.totient : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  push_cast at h
  exact h

private lemma gap : ∀ s : Finset ℕ, 1 - ∏ p ∈ s, (1 - (p : ℝ)⁻¹) ≤ ∑ p ∈ s, (p : ℝ)⁻¹ := by
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hle (q : ℕ) : (q : ℝ)⁻¹ ≤ 1 := by
      by_cases hq : q = 0
      · simp [hq]
      · have hq' : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero hq
        simpa [one_div] using (one_div_le_one_div_of_le (by norm_num) hq')
    have hprod : (∏ q ∈ s, (1 - (q : ℝ)⁻¹)) ≤ 1 :=
      Finset.prod_le_one (fun q _ => sub_nonneg.mpr (hle q)) (fun q _ => sub_le_self _ (by positivity))
    rw [Finset.prod_insert hp, Finset.sum_insert hp]
    have h := mul_le_mul_of_nonneg_left hprod (show 0 ≤ (p : ℝ)⁻¹ by positivity)
    nlinarith only [ih, h]

private lemma reciprocal_square_tail {m N : ℕ} (hm : m ≤ N) (hm0 : m ≠ 0) :
    (∑ p ∈ Finset.Ico (m + 1) (N + 1), (p : ℝ)⁻¹ ^ 2) ≤ (m : ℝ)⁻¹ := by
  let u (p : ℕ) := -((p - 1 : ℕ) : ℝ)⁻¹
  calc
    _ ≤ ∑ p ∈ Finset.Ico (m + 1) (N + 1), (u (p + 1) - u p) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have h1 : 0 < p - 1 := by have := (Finset.mem_Ico.mp hp).1; omega
      have h1' : (0 : ℝ) < (p - 1 : ℕ) := by exact_mod_cast h1
      have h2 : (0 : ℝ) < p := by have := (Finset.mem_Ico.mp hp).1; exact_mod_cast (by omega : 0 < p)
      have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      simp only [u, Nat.add_sub_cancel, hcast]
      rw [inv_pow, ← one_div]
      apply (div_le_iff₀ (sq_pos_of_pos h2)).mpr
      have hpos : 0 < (p : ℝ) - 1 := by linarith
      field_simp [hpos.ne', h2.ne']
      nlinarith
    _ = (m : ℝ)⁻¹ - (N : ℝ)⁻¹ := by
      rw [Finset.sum_Ico_sub (f := u) (Nat.succ_le_succ hm)]
      simp [u, sub_eq_add_neg, add_comm]
    _ ≤ _ := sub_le_self _ (by positivity)

private lemma finite_large_divisor_average {m N : ℕ} (hm : m ≤ N) (hm0 : m ≠ 0) :
    (∑ n ∈ (Finset.range (N + 1)).filter (fun n => n ≠ 0),
      ∑ p ∈ Finset.Ico (m + 1) (N + 1), if p ∣ n then (p : ℝ)⁻¹ else 0)
      ≤ (N : ℝ) * (m : ℝ)⁻¹ := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ p ∈ Finset.Ico (m + 1) (N + 1), ((N / p : ℕ) : ℝ) * (p : ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter,
        Nat.card_multiples']
    _ ≤ ∑ p ∈ Finset.Ico (m + 1) (N + 1), (N : ℝ) * (p : ℝ)⁻¹ ^ 2 := by
      refine Finset.sum_le_sum fun p _ => ?_
      calc
        _ ≤ ((N : ℝ) / p) * (p : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right Nat.cast_div_le (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (reciprocal_square_tail hm hm0) (by positivity)

private lemma one_sub_inv_nonneg (p : ℕ) : 0 ≤ 1 - (p : ℝ)⁻¹ := by
  by_cases hp : p = 0
  · simp [hp]
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast Nat.pos_of_ne_zero hp
  have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hp'
  simpa [one_div, sub_nonneg] using h

private lemma partialDensity_count (A : Set ℕ) [DecidablePred (· ∈ A)] (b : ℕ) :
    A.partialDensity Set.univ b =
      (((Finset.range b).filter (fun n => n ∈ A)).card : ℝ) / b := by
  classical
  have hs : A ∩ Set.Iio b = ((Finset.range b).filter (fun n => n ∈ A) : Set ℕ) := by
    ext n
    simp [and_comm]
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, hs,
    Set.ncard_coe_finset, Nat.ncard_Iio]

private lemma compare {m N n : ℕ} (hn : n ≠ 0) (hlt : n < N) :
    let d := n.gcd m.factorial
    (n.totient : ℝ) / n ≤ (d.totient : ℝ) / d ∧
    (d.totient : ℝ) / d - (n.totient : ℝ) / n ≤
      ∑ p ∈ Finset.Ico (m+1) (N+1), if p ∣ n then (p : ℝ)⁻¹ else 0 := by
  intro d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hn)
  let S := n.primeFactors \ d.primeFactors
  have sub : d.primeFactors ⊆ n.primeFactors :=
    Nat.primeFactors_mono (Nat.gcd_dvd_left ..) hn
  have hs : S ⊆ Finset.Ico (m+1) (N+1) := by
    intro p hp
    obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp h
    have gt : m < p := lt_of_not_ge fun le => h' (Nat.mem_primeFactors.mpr
      ⟨pr, Nat.dvd_gcd dv (Nat.dvd_factorial pr.pos le), hd.ne'⟩)
    exact Finset.mem_Ico.mpr ⟨gt, (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) dv).trans_lt
      (by omega)⟩
  let P := fun s : Finset ℕ => ∏ p ∈ s, (1 - (p : ℝ)⁻¹)
  have ub (s : Finset ℕ) : P s ≤ 1 :=
    Finset.prod_le_one (fun p _ => one_sub_inv_nonneg p) (fun p _ => sub_le_self _ (by positivity))
  have lb : 0 ≤ P d.primeFactors := Finset.prod_nonneg fun p _ => one_sub_inv_nonneg p
  rw [phi_product, phi_product, mul_div_cancel_left₀ _ (by exact_mod_cast hn),
    mul_div_cancel_left₀ _ (by exact_mod_cast hd.ne'),
    ← Finset.prod_sdiff sub]
  change P S * P d.primeFactors ≤ P d.primeFactors ∧ P d.primeFactors - P S * P d.primeFactors ≤ _
  refine ⟨mul_le_of_le_one_left lb (ub S), ?_⟩
  calc
    _ = (1 - P S) * P d.primeFactors := by ring
    _ ≤ 1 - P S := mul_le_of_le_one_right (sub_nonneg.mpr (ub S)) (ub _)
    _ ≤ ∑ p ∈ S, (p : ℝ)⁻¹ := gap S
    _ = ∑ p ∈ S, if p ∣ n then (p : ℝ)⁻¹ else 0 := by
      exact Finset.sum_congr rfl fun p hp =>
        (if_pos (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hp).1).2.1).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs fun p _ _ => by split_ifs <;> positivity

private lemma period (Q k : ℕ) (a : ℕ → ℝ) :
    (∑ n ∈ Finset.range (k*Q), a (n.gcd Q)) =
      k * ∑ n ∈ Finset.range Q, a (n.gcd Q) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.gcd_mul_right_add_left]

private lemma periodic_count (Q k : ℕ) (c : ℝ) :
    let B (Q : ℕ) (c : ℝ) (N : ℕ) :=
      (Finset.range N).filter fun n => ((n.gcd Q).totient : ℝ) < c * (n.gcd Q)
    ((B Q c (k*Q)).card : ℝ) = k * ((B Q c Q).card : ℝ) := by
  intro B
  simpa [B, ← Finset.sum_filter] using
    period Q k (fun d => if (d.totient : ℝ) < c * d then (1 : ℝ) else 0)

private lemma bounds (m N : ℕ) (e c : ℝ) (he : 0 < e)
    (hm : 1 ≤ (m : ℝ) * e ^ 2) (hN : m ≤ N) :
    let A (c : ℝ) := {n : ℕ | (n.totient : ℝ) < c * n}
    let B (Q : ℕ) (c : ℝ) (N : ℕ) :=
      (Finset.range N).filter fun n => ((n.gcd Q).totient : ℝ) < c * (n.gcd Q)
    (A (c-e)).partialDensity univ N ≤ ((B m.factorial c N).card : ℝ) / N + e ∧
    ((B m.factorial c N).card : ℝ) / N ≤ (A c).partialDensity univ N + 1 / N := by
  intro A B
  classical
  have hm0 : m ≠ 0 := by rintro rfl; norm_num at hm
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  let T := B m.factorial c N
  let C := fun t => (Finset.range N).filter fun n => n ∈ A t
  let W := fun n : ℕ => ∑ p ∈ Finset.Ico (m+1) (N+1), if p ∣ n then (p : ℝ)⁻¹ else 0
  have aux (n : ℕ) (hn : n < N) (hn0 : n ≠ 0) :
      (n ∈ T → n ∈ C c) ∧ (n ∈ C (c-e) → n ∉ T → e ≤ W n) := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hd : (0 : ℝ) < n.gcd m.factorial := by
      exact_mod_cast Nat.gcd_pos_of_pos_left m.factorial (Nat.pos_of_ne_zero hn0)
    obtain ⟨u,v⟩ := compare (m := m) hn0 hn
    simp only [T, B, C, A, Finset.mem_filter, Finset.mem_range, hn, true_and,
      Set.mem_ofPred_eq, ← div_lt_iff₀ hn', ← div_lt_iff₀ hd, not_lt]
    constructor
    · exact fun h => u.trans_lt h
    · intro h g
      unfold W
      linarith only [v,h,g]
  rw [partialDensity_count, partialDensity_count]
  constructor
  · let D := C (c-e) \ T
    have hd (n : ℕ) (hn : n ∈ D) : n < N ∧ n ≠ 0 ∧ e ≤ W n := by
      obtain ⟨h,g⟩ := Finset.mem_sdiff.mp hn
      have lt := Finset.mem_range.mp (Finset.mem_filter.mp h).1
      have nz : n ≠ 0 := by rintro rfl; have z := (Finset.mem_filter.mp h).2; simp [A] at z
      exact ⟨lt,nz,(aux n lt nz).2 h g⟩
    have cost : (D.card : ℝ) * e ≤ N * (m : ℝ)⁻¹ := by
      calc
        _ = ∑ _n ∈ D, e := by simp
        _ ≤ ∑ n ∈ D, W n := Finset.sum_le_sum fun n h => (hd n h).2.2
        _ ≤ _ := by
          refine le_trans ?_ (finite_large_divisor_average hN hm0)
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact fun n h => Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr ((hd n h).1.trans (by omega)), (hd n h).2.1⟩
          · intro n _ _
            unfold W
            exact Finset.sum_nonneg fun p _ => by split_ifs <;> positivity
    have small : (D.card : ℝ) ≤ N * e := by
      apply le_of_mul_le_mul_right _ he
      rw [mul_assoc, ← sq]
      exact cost.trans (mul_le_mul_of_nonneg_left
        ((inv_le_iff_one_le_mul₀ (by positivity : (0 : ℝ) < m)).mpr (by rwa [mul_comm])) hNr.le)
    have card : (C (c-e)).card ≤ T.card + D.card := by
      unfold D
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := C (c-e)) (s₂ := T))
      have := Finset.card_sdiff_add_card_inter (C (c-e)) T
      omega
    change ((C (c-e)).card : ℝ) / N ≤ (T.card : ℝ) / N + e
    rw [div_le_iff₀ hNr, add_mul, div_mul_cancel₀ _ hNr.ne']
    have h : ((C (c-e)).card : ℝ) ≤ T.card + (D.card : ℝ) := by exact_mod_cast card
    linarith
  · have sub : T ⊆ insert 0 (C c) := by
      intro n h
      by_cases hn : n = 0
      · simp [hn]
      exact Finset.mem_insert_of_mem ((aux n
        (Finset.mem_range.mp (Finset.mem_filter.mp h).1) hn).1 h)
    change (T.card : ℝ) / N ≤ ((C c).card : ℝ) / N + 1 / N
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hNr.le
    exact_mod_cast (Finset.card_le_card sub).trans (Finset.card_insert_le ..)

private lemma approximation {f : ℝ → ℝ} (hf : Erdos50.IsDistributionOfPhiRatio f)
    (m : ℕ) (e : ℝ) (he : 0 < e) (hm : 1 ≤ (m : ℝ) * e ^ 2)
    (c : ℝ) (hc : c ∈ Icc e (1 : ℝ)) :
    let Q := m.factorial
    let r := (((Finset.range Q).filter fun n =>
      ((n.gcd Q).totient : ℝ) < c * (n.gcd Q)).card : ℝ) / Q
    f (c - e) - e ≤ r ∧ r ≤ f c := by
  let A (c : ℝ) := {n : ℕ | (n.totient : ℝ) < c * n}
  let B (Q : ℕ) (c : ℝ) (N : ℕ) :=
      (Finset.range N).filter fun n => ((n.gcd Q).totient : ℝ) < c * (n.gcd Q)
  let Q := m.factorial
  have hQ : 0 < Q := Nat.factorial_pos m
  let r := ((B Q c Q).card : ℝ) / Q
  change f (c-e) - e ≤ r ∧ r ≤ f c
  have seq : Tendsto (fun k : ℕ => k * Q) atTop atTop := by
    refine tendsto_atTop_mono' _ (.of_forall fun k => ?_) tendsto_id
    exact Nat.le_mul_of_pos_right k hQ
  have ev : ∀ᶠ k : ℕ in atTop,
      (A (c-e)).partialDensity univ (k*Q) ≤ r + e ∧
      r ≤ (A c).partialDensity univ (k*Q) + 1 / (k*Q : ℕ) := by
    filter_upwards [seq.eventually (eventually_ge_atTop m), eventually_gt_atTop 0] with k hk hk0
    have eq : ((B Q c (k*Q)).card : ℝ) / (k*Q : ℕ) = r := by
      have pe : ((B Q c (k*Q)).card : ℝ) = k * ((B Q c Q).card : ℝ) :=
        periodic_count Q k c
      rw [pe, Nat.cast_mul, mul_div_mul_left _ _ (by positivity : (k : ℝ) ≠ 0)]
    rw [← eq]
    exact bounds m _ e c he hm hk
  have lo : (A (c-e)).HasDensity (f (c-e)) := hf _ ⟨sub_nonneg.mpr hc.1,
    (sub_le_self _ he.le).trans hc.2⟩
  have hi : (A c).HasDensity (f c) := hf _ ⟨he.le.trans hc.1,hc.2⟩
  unfold Set.HasDensity at lo hi
  constructor
  · exact sub_le_iff_le_add.mpr (le_of_tendsto (lo.comp seq) (ev.mono fun _ h => h.1))
  · have lim := (hi.comp seq).add ((tendsto_const_div_atTop_nhds_zero_nat 1).comp seq)
    rw [add_zero] at lim
    exact ge_of_tendsto lim (ev.mono fun _ h => h.2)

end PhiTruncation

open PhiTruncation

-- Two auxiliary estimates from @mucoucah in the ancestor reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/558366f5467cea4f78bb2a041ac21c38ac3116db/reductions/Erdos50.erdos_50.R2.lean
private lemma derivative_band_error {f : ℝ → ℝ} {x y : ℝ}
    (hd : HasDerivWithinAt f y (Icc 0 1) x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      |u - x| < δ → |v - x| < δ →
      |f v - f u - y * (v - u)| ≤ ε * (|u - x| + |v - x|) := by
  obtain ⟨δ, hδ, hloc⟩ := Metric.mem_nhdsWithin_iff.mp (hd.isLittleO.def hε)
  have herror (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) (hzδ : |z - x| < δ) :
      |f z - f x - (z - x) * y| ≤ ε * |z - x| := by
    have hb : z ∈ Metric.ball x δ := by
      simpa only [Metric.mem_ball, Real.dist_eq] using hzδ
    have h := hloc ⟨hb, hz⟩
    change ‖f z - f x - (z - x) • y‖ ≤ ε * ‖z - x‖ at h
    simpa only [Real.norm_eq_abs, smul_eq_mul] using h
  refine ⟨δ, hδ, fun u hu v hv huδ hvδ => ?_⟩
  calc
    _ = |(f v - f x - (v - x) * y) - (f u - f x - (u - x) * y)| := by
      congr 1
      ring
    _ ≤ |f v - f x - (v - x) * y| + |f u - f x - (u - x) * y| :=
      abs_sub _ _
    _ ≤ _ := by
      rw [mul_add, add_comm (ε * |u - x|)]
      exact add_le_add (herror v hv hvδ) (herror u hu huδ)

private lemma scale_log_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    a * (1 + Real.log a⁻¹) ≤ b * (1 + Real.log b⁻¹) := by
  have hb0 := ha.trans_le hab
  have hdiv := Real.log_le_sub_one_of_pos (div_pos hb0 ha)
  rw [Real.log_div hb0.ne' ha.ne'] at hdiv
  have hmul := mul_le_mul_of_nonneg_left hdiv ha.le
  rw [mul_sub, mul_sub, mul_one, ← mul_div_assoc, mul_div_cancel_left₀ _ ha.ne'] at hmul
  have hl := mul_nonneg (sub_nonneg.mpr hab) (neg_nonneg.mpr (Real.log_nonpos hb0.le hb))
  simp only [Real.log_inv]
  nlinarith only [hmul, hl]

/-- Each gcd fiber has φ(Q/d) elements. The difference of strict cutoffs
includes the left endpoint and excludes the right endpoint. -/
private lemma band_count (Q : ℕ) (hQ : 0 < Q) (x h : ℝ) (hh : 0 < h) :
    let F := fun c : ℝ => (((Finset.range Q).filter fun n =>
      ((n.gcd Q).totient : ℝ) < c * (n.gcd Q)).card : ℝ) / Q
    let D := Q.divisors.filter (fun d : ℕ => x - h ≤ (d.totient : ℝ) / d ∧
      (d.totient : ℝ) / d < x)
    (F x - F (x - h)) * Q = ∑ d ∈ D, ((Q / d).totient : ℝ) := by
  intro F D
  let U := (Finset.range Q).filter fun n => ((n.gcd Q).totient : ℝ) < x * (n.gcd Q)
  let L := (Finset.range Q).filter fun n => ((n.gcd Q).totient : ℝ) < (x - h) * (n.gcd Q)
  have sub : L ⊆ U := by
    intro n hn
    obtain ⟨hr, hl⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hr, hl.trans_le
      (mul_le_mul_of_nonneg_right (sub_le_self x hh.le) (Nat.cast_nonneg _))⟩
  have eq : U \ L = (Finset.range Q).filter (fun n => Q.gcd n ∈ D) := by
    ext n
    have hd : 0 < (Q.gcd n : ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_left n hQ
    have hmem : Q.gcd n ∈ Q.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left .., hQ.ne'⟩
    simp only [U, L, D, Finset.mem_sdiff, Finset.mem_filter, Nat.gcd_comm n Q,
      hmem, true_and, le_div_iff₀ hd, div_lt_iff₀ hd]
    constructor
    · rintro ⟨⟨hn, hu⟩, hl⟩
      exact ⟨hn, not_lt.mp fun t => hl ⟨hn, t⟩, hu⟩
    · rintro ⟨hn, hl, hu⟩
      exact ⟨⟨hn, hu⟩, fun t => (not_lt.mpr hl) t.2⟩
  have hg := Finset.sum_card_fiberwise_eq_card_filter (Finset.range Q) D (fun n => Q.gcd n)
  change ((U.card : ℝ) / Q - (L.card : ℝ) / Q) * Q = _
  rw [← sub_div, div_mul_cancel₀ _ (by positivity : (Q : ℝ) ≠ 0),
    ← Nat.cast_sub (Finset.card_le_card sub), ← Finset.card_sdiff_of_subset sub,
    eq, ← hg, Nat.cast_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdvd : d ∣ Q := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
  rw [Nat.totient_div_of_dvd hdvd]

/- A positive derivative forces a uniform lower bound on a finite sum over
divisors, with no limit in the conclusion once h is small. -/
set_option maxHeartbeats 1000000 in
private lemma weighted_lower {f : ℝ → ℝ} (hf : Erdos50.IsDistributionOfPhiRatio f)
    {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1 / 2)) (hy : 0 < y)
    (hd : HasDerivWithinAt f y (Icc 0 1) x) :
    ∃ δ > (0 : ℝ), ∀ h : ℝ, 0 < h → h < δ → ∀ m : ℕ, 1 ≤ (m : ℝ) * (h ^ 2) ^ 2 →
      let D := m.factorial.divisors.filter (fun d : ℕ =>
        x - h ≤ (d.totient : ℝ) / d ∧ (d.totient : ℝ) / d < x)
      y / 4 * h * (m.factorial : ℝ) ≤ ∑ d ∈ D, ((m.factorial / d).totient : ℝ) := by
  obtain ⟨r, hr, err⟩ := derivative_band_error hd (show 0 < y / 8 by positivity)
  have hx0 := hx.1
  have hx1 : x ≤ 1 := by linarith [hx.2]
  refine ⟨min (1/4) (min (x/2) (min (y/8) r)), by positivity, ?_⟩
  intro h hh hsmall m hm D
  obtain ⟨h1, hrest⟩ := lt_min_iff.mp hsmall
  obtain ⟨h2, hrest'⟩ := lt_min_iff.mp hrest
  obtain ⟨h3, h4⟩ := lt_min_iff.mp hrest'
  have he : 0 < h ^ 2 := by positivity
  have he4 : h ^ 2 ≤ h / 4 := by nlinarith only [mul_lt_mul_of_pos_right h1 hh]
  have hey : h ^ 2 ≤ y * h / 8 := by nlinarith only [mul_lt_mul_of_pos_right h3 hh]
  have hl : x - h ∈ Icc (h ^ 2) 1 := ⟨by linarith, by linarith⟩
  have hu : x ∈ Icc (h ^ 2) 1 := ⟨by linarith, hx1⟩
  have hlu : |x - h - x| = h := by rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos hh]
  have hvu : |x - h ^ 2 - x| = h ^ 2 := by
    rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos he]
  have hdiff := (abs_le.mp (err (x - h) ⟨by linarith, by linarith⟩
    (x - h ^ 2) ⟨by linarith, by linarith⟩ (by rwa [hlu]) (by rw [hvu]; linarith))).1
  rw [hlu, hvu] at hdiff
  let Q := m.factorial
  let F := fun c : ℝ => (((Finset.range Q).filter fun n =>
    ((n.gcd Q).totient : ℝ) < c * (n.gcd Q)).card : ℝ) / Q
  have top : f (x - h ^ 2) - h ^ 2 ≤ F x := (approximation hf m _ he hm x hu).1
  have bot : F (x - h) ≤ f (x - h) := (approximation hf m _ he hm (x - h) hl).2
  have mainBound : y / 4 * h ≤ F x - F (x - h) := by
    linarith only [hdiff, top, bot, hey, mul_le_mul_of_nonneg_left he4 hy.le, mul_pos hy hh]
  have cardEq : (F x - F (x - h)) * Q = ∑ d ∈ D, ((Q / d).totient : ℝ) :=
    band_count Q (Nat.factorial_pos m) x h hh
  exact (mul_le_mul_of_nonneg_right mainBound (Nat.cast_nonneg Q)).trans_eq cardEq

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos50_erdos_50_R2_H1_R1.H1 := by
  intro med tail f hf _g _hg _high _low _mono x hx _notRatio hIrr sep localBd
  rintro ⟨y, hy, hd⟩
  have he : 0 < y / 16 := by positivity
  obtain ⟨A, hA, r, hr, large⟩ := tail x hx hIrr localBd _ he
  obtain ⟨K, hK, moderate⟩ := med x hx hIrr localBd A hA _ he
  obtain ⟨s, hs, gap⟩ := sep K hK
  obtain ⟨t, ht, lower⟩ := weighted_lower (f := f) hf hx hy hd
  obtain ⟨h, m, hh, hsmall, hm, hm', mid⟩ :=
    moderate (min 1 (min r (min s t))) (by positivity)
  obtain ⟨h1, hrest⟩ := lt_min_iff.mp hsmall
  obtain ⟨hr', hrest'⟩ := lt_min_iff.mp hrest
  obtain ⟨hs', ht'⟩ := lt_min_iff.mp hrest'
  let Q := m.factorial
  let D := Q.divisors.filter (fun d : ℕ =>
    x - h ≤ (d.totient : ℝ) / d ∧ (d.totient : ℝ) / d < x)
  let w := fun d : ℕ => ((Q / d).totient : ℝ)
  have qpos : 0 < Q := Nat.factorial_pos _
  have low : y / 4 * h * (Q : ℝ) ≤ ∑ d ∈ D, w d := lower h hh ht' m hm
  have hmids : (∑ d ∈ D.filter (fun d => d ≤ m ^ A), w d) ≤ y / 16 * h * (Q : ℝ) := by
    apply mid
    intro d hmem
    obtain ⟨hdD, hdA⟩ := Finset.mem_filter.mp hmem
    obtain ⟨hdQ, l, u⟩ := Finset.mem_filter.mp hdD
    have div := (Nat.mem_divisors.mp hdQ).1
    have dpos : 0 < d := Nat.pos_of_dvd_of_pos div qpos
    refine ⟨div, l, u, ?_, hdA⟩
    have ha : 0 < |(d.totient : ℝ) / d - x| := abs_pos.mpr (sub_ne_zero.mpr u.ne)
    have hab : |(d.totient : ℝ) / d - x| ≤ h := by
      rw [abs_of_neg (sub_neg.mpr u)]
      linarith only [l]
    refine (gap d dpos ha (hab.trans_lt hs')).trans ?_
    rw [mul_assoc, mul_assoc (d : ℝ) h]
    exact mul_le_mul_of_nonneg_left (scale_log_mono ha hab h1.le) (Nat.cast_nonneg _)
  have htails : (∑ d ∈ D.filter (fun d => ¬ d ≤ m ^ A), w d) ≤ y / 16 * h * (Q : ℝ) := by
    apply large h hh hr' m hm hm'
    intro d hmem
    obtain ⟨hdD, hdA⟩ := Finset.mem_filter.mp hmem
    obtain ⟨hdQ, l, u⟩ := Finset.mem_filter.mp hdD
    exact ⟨(Nat.mem_divisors.mp hdQ).1, l, u, lt_of_not_ge hdA⟩
  have total := add_le_add hmids htails
  rw [Finset.sum_filter_add_sum_filter_not D (fun d => d ≤ m ^ A) w] at total
  linarith only [low, total, show 0 < y * h * (Q : ℝ) by positivity]

end OMA.R_Erdos50_erdos_50_R2_H1_R1_H1_R1
