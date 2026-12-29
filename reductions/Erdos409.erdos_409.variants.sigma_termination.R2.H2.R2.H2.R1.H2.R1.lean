import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R2_H2_R1

/-!
Fixed-length windows for the iteration x ↦ σ₁(x) − 1.

For every fixed L and R we prove that eventually
x(n+L)^R ≤ x(n)^(R+1). This follows by summing reciprocal divisors,
then absorbing a fixed power of the logarithm at the *terminal* height.
It holds for every strictly increasing orbit above one.

If all the prime powers exceeding the D-th root threshold divide a
common M ≤ x(n+L)^C, then at most CD different primes are involved.
Taking R = CD+1 removes the rounding loss completely. Thus a single
recurring cutoff gap and separate common-multiple estimates, whose
constants may depend on the cutoff, suffice for the uniform list size.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R2_H2_R1_H2_R1

open ArithmeticFunction Finset Filter
open scoped ArithmeticFunction.sigma Nat

/-- One cutoff D. For any finer threshold and any length, intervals
without intermediate prime powers recur with bounded waiting time. -/
def H1 : Prop :=
  ∀ x : ℕ → ℕ, 300 < x 0 → StrictMono x → (∀ i, 1 < x i) →
    (∀ i, x (i+1)+1 = σ 1 (x i)) → (∀ i, ¬ IsPrimePow (x i)) →
    (∀ i, IsSquare (x i) ∨ ∃ p e u : ℕ, p.Prime ∧ p % 12 = 1 ∧
      (e % 12 = 1 ∨ e % 12 = 9) ∧ p.Coprime u ∧ x i = p^e * u^2) →
    ∃ D : ℕ, 0 < D ∧ ∀ E L : ℕ, 0 < E → ∃ W : ℕ, ∀ᶠ n : ℕ in atTop,
      ∃ a ∈ Icc n (n+W), ∀ j ∈ Icc a (a+L), ∀ p ∈ (x j).primeFactors,
        (p ^ (x j).factorization p) ^ E ≤ x j ∨ x j < (p ^ (x j).factorization p) ^ D

/-- At a fixed threshold, control a common multiple over arbitrarily
long late windows. The exponent C is allowed to depend on D. -/
def H2 : Prop :=
  ∀ x : ℕ → ℕ, 300 < x 0 → StrictMono x → (∀ i, 1 < x i) →
    (∀ i, x (i+1)+1 = σ 1 (x i)) → (∀ i, ¬ IsPrimePow (x i)) →
    (∀ i, IsSquare (x i) ∨ ∃ p e u : ℕ, p.Prime ∧ p % 12 = 1 ∧
      (e % 12 = 1 ∨ e % 12 = 9) ∧ p.Coprime u ∧ x i = p^e * u^2) →
    ∀ D : ℕ, 0 < D → ∃ C : ℕ, ∀ L N : ℕ, ∃ n ≥ N, ∃ M : ℕ,
      0 < M ∧ M ≤ x (n+L) ^ C ∧ ∀ j ∈ Icc n (n+L), ∀ p ∈ (x j).primeFactors,
        x j < (p ^ (x j).factorization p) ^ D → p ^ (x j).factorization p ∣ M

lemma sigma_log (n : ℕ) : (σ 1 n : ℝ) ≤ (n : ℝ) * (1 + Real.log n) := by
  have sub : n.divisors ⊆ Icc 1 n :=
    fun _ hd => mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩
  rw [sigma_one_apply, ← Nat.sum_div_divisors n (fun d => d), Nat.cast_sum]
  calc
    _ ≤ ∑ d ∈ n.divisors, (n : ℝ) * (d : ℝ)⁻¹ := by
      refine sum_le_sum fun d hd => ?_
      have hp : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
      rw [← div_eq_mul_inv, le_div_iff₀ hp]
      exact_mod_cast Nat.div_mul_le_self n d
    _ ≤ ∑ d ∈ Icc 1 n, (n : ℝ) * (d : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      simpa [harmonic_eq_sum_Icc] using harmonic_le_one_add_log n

lemma absorb (m : ℕ) :
    ∀ᶠ y : ℝ in atTop, (1 + Real.log y) ^ m ≤ y := by
  have h := (Real.isLittleO_pow_exp_atTop (n := m)).bound
    (show 0 < (Real.exp 1)⁻¹ by positivity)
  have top : Tendsto (fun y : ℝ => 1 + Real.log y) atTop atTop :=
    tendsto_atTop_mono (fun y => le_add_of_nonneg_left zero_le_one) Real.tendsto_log_atTop
  filter_upwards [top.eventually h, eventually_gt_atTop (0 : ℝ)] with y hy hy0
  change ‖(1 + Real.log y) ^ m‖ ≤ _ * ‖Real.exp (1 + Real.log y)‖ at hy
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_add, Real.exp_log hy0,
    inv_mul_cancel_left₀ (Real.exp_pos _).ne'] at hy
  exact (le_abs_self _).trans hy

/-- The estimate has no restrictions on the shapes of the terms. -/
lemma window_height {x : ℕ → ℕ} (mono : StrictMono x) (pos : ∀ i, 1 < x i)
    (step : ∀ i, x (i+1) + 1 = σ 1 (x i)) (L R : ℕ) :
    ∀ᶠ n : ℕ in atTop, x (n+L) ^ R ≤ x n ^ (R+1) := by
  have top : Tendsto (fun n : ℕ => (x (n+L) : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact tendsto_atTop_mono (fun n => mono.monotone (Nat.le_add_right n L)) mono.tendsto_atTop
  filter_upwards [top.eventually (absorb (L * (R+1)))] with n hn
  let X := (x (n+L) : ℝ)
  let F := 1 + Real.log X
  have xp : 1 < X := by dsimp only [X]; exact_mod_cast pos (n+L)
  have fp : 0 ≤ F := add_nonneg zero_le_one (Real.log_nonneg xp.le)
  have along (i : ℕ) (hi : i ≤ L) : (x (n+i) : ℝ) ≤ (x n : ℝ) * F ^ i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have le : (x (n+i) : ℝ) ≤ X := by
        dsimp only [X]
        exact_mod_cast mono.monotone (Nat.add_le_add_left (by omega : i ≤ L) n)
      have pp : (0 : ℝ) < x (n+i) := by exact_mod_cast (Nat.zero_lt_of_lt (pos (n+i)))
      rw [pow_succ, ← mul_assoc]
      calc
        _ ≤ (σ 1 (x (n+i)) : ℝ) := by
          exact_mod_cast (show x (n+i.succ) ≤ σ 1 (x (n+i)) by rw [← step]; exact Nat.le_succ _)
        _ ≤ _ := (sigma_log _).trans (mul_le_mul (ih (by omega))
          (add_le_add_right (Real.log_le_log pp le) _)
          (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast (pos (n+i)).le)))
          (by positivity))
  have final : X ^ R ≤ (x n : ℝ) ^ (R+1) := by
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans xp)
    calc
      X ^ R * X = X ^ (R+1) := (pow_succ X R).symm
      _ ≤ ((x n : ℝ) * F ^ L) ^ (R+1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (along L le_rfl) _
      _ = (x n : ℝ) ^ (R+1) * F ^ (L * (R+1)) := by rw [mul_pow, pow_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hn (by positivity)
  dsimp only [X] at final
  exact_mod_cast final

/-- Sharp integer bound. The terminal height may exceed the first one. -/
lemma support_bound {X Y M C D : ℕ} (hx : 1 < X) (hm : 0 < M) (cap : M ≤ Y ^ C)
    (drift : Y ^ (C*D+1) ≤ X ^ (C*D+1+1)) :
    (M.primeFactors.filter fun p => X < (p ^ M.factorization p) ^ D).card ≤ C*D := by
  let s := M.primeFactors.filter fun p => X < (p ^ M.factorization p) ^ D
  have all : (∏ p ∈ s, p ^ M.factorization p) ≤ M := by
    refine le_trans (b := ∏ p ∈ M.primeFactors, p ^ M.factorization p) ?_
      (Nat.prod_primeFactors_pow_factorization hm.ne').ge
    apply prod_le_prod_of_subset_of_one_le' (filter_subset _ _)
    intro p hp _
    exact Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
  have count : X ^ s.card ≤ Y ^ (C*D) := by
    calc
      _ = ∏ _p ∈ s, X := (prod_const X).symm
      _ ≤ ∏ p ∈ s, (p ^ M.factorization p) ^ D :=
        prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ hp => (mem_filter.mp hp).2.le)
      _ ≤ _ := by
        rw [prod_pow, pow_mul]
        exact Nat.pow_le_pow_left (all.trans cap) _
  change s.card ≤ C*D
  by_contra! h
  have bound := Nat.pow_le_pow_left ((Nat.pow_le_pow_right (by omega : 0 < X) h).trans count)
    (C*D+1)
  rw [← pow_mul, ← pow_mul, mul_comm (C*D), pow_mul Y] at bound
  have bad := bound.trans (Nat.pow_le_pow_left drift (C*D))
  rw [← pow_mul] at bad
  have := (Nat.pow_le_pow_iff_right hx).mp bad
  nlinarith

lemma pad {s : Finset ℕ} {k : ℕ} (pr : ∀ p ∈ s, Nat.Prime p) (le : s.card ≤ k) :
    ∃ P : Finset ℕ, P.card = k ∧ (∀ p ∈ P, Nat.Prime p) ∧ s ⊆ P := by
  induction k, le using Nat.le_induction with
  | base => exact ⟨s, rfl, pr, Subset.rfl⟩
  | succ k _ ih =>
    obtain ⟨P, size, good, sub⟩ := ih
    obtain ⟨p, big, prime⟩ := Nat.exists_infinite_primes (P.sup id + 1)
    have fresh : p ∉ P := fun h => (Nat.not_succ_le_self _) (big.trans (le_sup (f := id) h))
    refine ⟨insert p P, by rw [card_insert_of_notMem fresh, size], ?_,
      sub.trans (subset_insert _ _)⟩
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact prime
    · exact good q hq

/-- Conversely, at a single threshold a known exceptional list gives a
common multiple with exponent exactly the size of the list. This direction
requires only monotonicity and positivity, with no recurrence. -/
lemma common_of_list {x : ℕ → ℕ} (mono : Monotone x) (pos : ∀ i, 0 < x i)
    {n L D : ℕ} {P : Finset ℕ} (pr : ∀ p ∈ P, Nat.Prime p)
    (small : ∀ j ∈ Icc n (n+L), ∀ p ∈ (x j).primeFactors \ P,
      (p ^ (x j).factorization p) ^ D ≤ x j) :
    ∃ M : ℕ, 0 < M ∧ M ≤ x (n+L) ^ P.card ∧
      ∀ j ∈ Icc n (n+L), ∀ p ∈ (x j).primeFactors,
        x j < (p ^ (x j).factorization p) ^ D → p ^ (x j).factorization p ∣ M := by
  let Y := x (n+L)
  refine ⟨∏ p ∈ P, p ^ Nat.log p Y, prod_pos (fun p hp => pow_pos (pr p hp).pos _), ?_, ?_⟩
  · rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun p _ => Nat.pow_log_le_self p (pos (n+L)).ne')
  intro j hj p hp big
  have hP : p ∈ P := by
    by_contra hn
    exact big.not_ge (small j hj p (mem_sdiff.mpr ⟨hp, hn⟩))
  have le : p ^ (x j).factorization p ≤ Y :=
    (Nat.le_of_dvd (pos j) (Nat.ordProj_dvd (x j) p)).trans (mono (mem_Icc.mp hj).2)
  exact (pow_dvd_pow p (Nat.le_log_of_pow_le (pr p hP).one_lt le)).trans
    (dvd_prod_of_mem (fun q => q ^ Nat.log q Y) hP)

theorem main : H1 → H2 → OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R2_H2_R1.H2 := by
  intro h₁ h₂ x init mono pos step comp shape
  obtain ⟨D, hd, recur⟩ := h₁ x init mono pos step comp shape
  obtain ⟨C, blocks⟩ := h₂ x init mono pos step comp shape D hd
  refine ⟨C*D, ?_⟩
  intro L E N he
  obtain ⟨W, gap⟩ := recur E L he
  obtain ⟨b, late⟩ := eventually_atTop.1
    (gap.and (window_height mono pos step (W+L) (C*D+1)))
  obtain ⟨n, hn, M, hm, cap, common⟩ := blocks (W+L) (max b N)
  obtain ⟨ha, drift⟩ := late n (by omega)
  obtain ⟨a, hna, free⟩ := ha
  obtain ⟨na, an⟩ := mem_Icc.mp hna
  have bound := support_bound (C := C) (D := D) (pos n) hm cap drift
  obtain ⟨P, size, prime, sub⟩ :=
    pad (fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1) bound
  refine ⟨a, by omega, P, size, prime, ?_⟩
  intro j hj p hp
  obtain ⟨aj, ja⟩ := mem_Icc.mp hj
  obtain ⟨hx, out⟩ := mem_sdiff.mp hp
  rcases free j hj p hx with small | big
  · exact small
  exfalso
  have dvd := common j (mem_Icc.mpr ⟨by omega, by omega⟩) p hx big
  have pp := Nat.prime_of_mem_primeFactors hx
  have le := (pp.pow_dvd_iff_le_factorization hm.ne').mp dvd
  obtain ⟨_, px, nz⟩ := Nat.mem_primeFactors.mp hx
  have pm : p ∣ M := dvd_trans (dvd_pow_self p (pp.factorization_pos_of_dvd nz px).ne') dvd
  apply out
  apply sub
  refine mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp, pm, hm.ne'⟩, ?_⟩
  exact ((mono.monotone (na.trans aj)).trans_lt big).trans_le
    (Nat.pow_le_pow_left (Nat.pow_le_pow_right pp.pos le) _)

end OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R2_H2_R1_H2_R1
