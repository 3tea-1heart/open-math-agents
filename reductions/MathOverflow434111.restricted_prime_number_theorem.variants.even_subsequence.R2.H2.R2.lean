import OMAReductions.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R2

/-!
# A Selberg symmetry bound for the even prime sums

The two new hypotheses are one-sided estimates. The first concerns a signed
divisor sum, the second a nonnegative convolution supported on composite
arguments. Their difference bounds the prime contribution. A logarithmic
cutoff in the index preserves the leading constant, using only S(2k) ≥ k².
No uniform estimate for prime counts in shorter intervals is required.
-/

-- Credit: @Cube-Oakley
namespace OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R2_H2_R2

open MathOverflow434111 Finset Filter ArithmeticFunction
open scoped ArithmeticFunction Classical

-- Selberg’s identity, copied from the merged reduction for MO 516812.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/221f49f3299965ac9763a55254922755969d6a37/reductions/mo-516812.R2.H1.R1.lean#L25-L51 (via LTS Wiki)
lemma selberg (n : ℕ) :
    (∑ d ∈ n.divisors, (moebius d : ℝ) * Real.log (n / d : ℕ)^2) =
      Λ n * Real.log n + (Λ * Λ) n := by
  let F : ArithmeticFunction ℝ := ⟨fun x => Λ x * Real.log x, by simp⟩
  let G : ArithmeticFunction ℝ := F + Λ * Λ
  have aux (m : ℕ) : (G * zeta) m = Real.log m ^ 2 := by
    unfold G
    rw [add_mul, mul_assoc, vonMangoldt_mul_zeta, ArithmeticFunction.add_apply,
      coe_mul_zeta_apply, ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun a b => Λ a * ArithmeticFunction.log b),
      ← sum_add_distrib]
    calc
      _ = ∑ i ∈ m.divisors, Λ i * Real.log m := by
        refine sum_congr rfl fun i hi => ?_
        obtain ⟨hd, hm⟩ := Nat.mem_divisors.mp hi
        have hi' : (i : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hm)).ne'
        change Λ i * Real.log i + Λ i * Real.log (m / i : ℕ) = _
        rw [Nat.cast_div hd hi', Real.log_div (by exact_mod_cast hm) hi']
        ring
      _ = _ := by rw [← sum_mul, vonMangoldt_sum, sq]
  have inv : ((moebius : ArithmeticFunction ℝ) * (G * zeta)) n = G n := by
    rw [mul_comm, mul_assoc, coe_zeta_mul_coe_moebius, mul_one]
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun i j => (moebius : ArithmeticFunction ℝ) i * (G * zeta) j)] at inv
  simp only [intCoe_apply, aux] at inv
  exact inv

-- For k ≥ 1, the second half of the sum alone gives a quadratic bound.
private lemma lower (k : ℕ) (hk : 1 ≤ k) : k^2 < S (2*k) := by
  unfold S
  rw [two_mul, sum_range_add]
  have h : (∑ _i ∈ range k, (k+2)) ≤ ∑ i ∈ range k, Nat.nth Nat.Prime (k+i) := by
    refine sum_le_sum fun i _ => ?_
    have := Nat.add_two_le_nth_prime (k+i)
    omega
  simp only [sum_const, card_range, smul_eq_mul] at h
  apply lt_of_lt_of_le _ (Nat.le_add_left _ _)
  nlinarith

-- Use the first omitted prime for the upper bound. This is the
-- minFac argument in the parent reduction with the endpoint moved by one.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/221f49f3299965ac9763a55254922755969d6a37/reductions/MathOverflow434111.restricted_prime_number_theorem.variants.even_subsequence.R2.lean#L57-L94 (via LTS Wiki)
private lemma prime_of_rough (k : ℕ) (hk : 1 ≤ k)
    (hr : ∀ i < 2*k, ¬ Nat.nth Nat.Prime i ∣ S (2*k)) : Nat.Prime (S (2*k)) := by
  let n := 2*k
  let p := Nat.nth Nat.Prime n
  have hp : n < p := lt_of_lt_of_le (by omega) (Nat.add_two_le_nth_prime n)
  have small : S n < p^2 := by
    calc
      S n ≤ ∑ _i ∈ range n, p := by
        apply sum_le_sum
        exact fun i hi => (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr
          (mem_range.mp hi).le
      _ = n*p := by simp
      _ < p^2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right hp (by omega)
  have hN : 1 < S n := lt_of_le_of_lt (one_le_pow₀ hk) (lower k hk)
  change Nat.Prime (S n)
  by_contra hc
  have hq := Nat.minFac_prime hN.ne'
  have hlt : (S n).minFac < p :=
    lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (lt_of_le_of_lt
      (Nat.minFac_sq_le_self (by omega) hc) small)
  rw [← Nat.nth_count hq, Nat.nth_lt_nth Nat.infinite_setOfPred_prime] at hlt
  exact hr _ hlt ((Nat.nth_count hq).symm ▸ Nat.minFac_dvd (S n))

-- Once k exceeds m/(log m)^2, log k is arbitrarily close to log m
-- in relative terms. Only a lower bound is needed.
private lemma late_log {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, (m:ℝ) / (Real.log m)^2 < k →
      (1-δ) * Real.log m ≤ Real.log k := by
  have hl : Tendsto (fun m : ℕ => Real.log (m:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,
    hl.eventually (Real.isLittleO_log_id_atTop.bound (half_pos hd))] with m hm ha
  intro k hk
  have hm' : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hm0 := zero_lt_one.trans hm'
  have hp := Real.log_pos hm'
  have b := Real.log_le_log (by positivity) hk.le
  rw [Real.log_div hm0.ne' (by positivity), Real.log_pow] at b
  simp only [id_eq, Real.norm_eq_abs, abs_of_pos hp] at ha
  norm_num at b
  linarith [le_abs_self (Real.log (Real.log m))]

private lemma small_indices {r : ℝ} (hr : 0 ≤ r) (A : Finset ℕ)
    (ha : ∀ k ∈ A, 1 ≤ k) : ((A.filter (fun k : ℕ => (k:ℝ) ≤ r)).card : ℝ) ≤ r := by
  have h : A.filter (fun k : ℕ => (k:ℝ) ≤ r) ⊆ Icc (1:ℕ) ⌊r⌋₊ := by
    intro k hk
    obtain ⟨a,b⟩ := mem_filter.mp hk
    exact mem_Icc.mpr ⟨ha k a,Nat.le_floor b⟩
  have t := card_le_card h
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at t
  apply le_trans _ (Nat.floor_le hr)
  exact_mod_cast t

-- Work first with arbitrary index sets. The contribution below the
-- cutoff costs δ m/log m. Every later hit carries nearly 4(log m)^2.
private lemma transfer (A : ℕ → Finset ℕ) (w : ℕ → ℝ)
    (hA : ∀ m, A m ⊆ Icc 1 m)
    (hw : ∀ k, 0 ≤ w k)
    (hit : ∀ m, ∀ k ∈ A m, 4 * Real.log k ^ 2 ≤ w k)
    (bound : ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ in atTop,
      (∑ k ∈ Icc 1 m, w k) ≤ (4 + 2*δ) * m * Real.log m)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ((A m).card : ℝ) ≤ (1 + ε) * ((m:ℝ) / Real.log m) := by
  let δ := min (ε/5) (1/8)
  have hd : 0 < δ := by unfold δ; positivity
  have hd8 : δ ≤ 1/8 := min_le_right _ _
  have hd5 : 5*δ ≤ ε := by linarith [show δ ≤ ε/5 from min_le_left _ _]
  have hl : Tendsto (fun m : ℕ => Real.log (m:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [bound δ hd, late_log hd, hl.eventually (eventually_ge_atTop (1/δ))]
    with m hB hlate hlm
  let L := Real.log m
  change 1/δ ≤ L at hlm
  have hL : 0 < L := lt_of_lt_of_le (by positivity) hlm
  let r := (m:ℝ) / L^2
  have hr : 0 ≤ r := by unfold r; positivity
  let E := (A m).filter (fun k : ℕ => (k:ℝ) ≤ r)
  let T := (A m).filter (fun k : ℕ => ¬ (k:ℝ) ≤ r)
  have small : (E.card:ℝ) ≤ δ * (m / L) := by
    apply (small_indices hr (A m) (fun k hk => (mem_Icc.mp (hA m hk)).1)).trans
    have le := (div_le_iff₀ hd).mp hlm
    change (m:ℝ) / L^2 ≤ _
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α := ℝ) m)]
  have hm : (T.card:ℝ) * (4 * ((1-δ)*L)^2) ≤ (4+2*δ) * m * L := by
    calc
      _ = ∑ _k ∈ T, 4 * ((1-δ)*L)^2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ T, w k := by
        apply sum_le_sum
        intro k hk
        obtain ⟨a,b⟩ := mem_filter.mp hk
        have t : 0 ≤ (1-δ)*L := mul_nonneg (by linarith) hL.le
        apply le_trans _ (hit m k a)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t (hlate k (lt_of_not_ge b)) 2)
          (by norm_num)
      _ ≤ ∑ k ∈ Icc 1 m, w k :=
        sum_le_sum_of_subset_of_nonneg (Subset.trans (filter_subset _ _) (hA m))
          (fun i _ _ => hw i)
      _ ≤ _ := hB
  have c : 4+2*δ ≤ (1+4*δ) * (4*(1-δ)^2) := by
    nlinarith [mul_nonneg hd.le (show 0 ≤ 1-8*δ by linarith),
      mul_nonneg hd.le (sq_nonneg δ)]
  have big : (T.card:ℝ) ≤ (1+4*δ) * (m / L) := by
    have hpos : 0 < 1-δ := by linarith
    apply le_of_mul_le_mul_right _ (show 0 < 4 * ((1-δ)*L)^2 by positivity)
    apply hm.trans
    calc
      _ ≤ (1+4*δ) * (4*(1-δ)^2) * m * L :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c (by positivity)) hL.le
      _ = _ := by field_simp
  have cards : (E.card:ℝ) + T.card = (A m).card := by
    exact_mod_cast (card_filter_add_card_filter_not (s := A m) (fun k : ℕ => (k:ℝ) ≤ r))
  rw [← cards]
  change _ ≤ (1+ε) * ((m:ℝ) / L)
  linarith [mul_le_mul_of_nonneg_right hd5 (show 0 ≤ (m:ℝ)/L by positivity)]

/-- Upper bound for the Selberg divisor weight on the even prime sums. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ in Filter.atTop,
    (∑ k ∈ Finset.Icc 1 m, ∑ d ∈ (S (2*k)).divisors,
      (ArithmeticFunction.moebius d : ℝ) * Real.log (S (2*k) / d : ℕ)^2)
      ≤ (8 + δ) * m * Real.log m

/-- Lower bound for the contribution of ordered factorizations
into two prime powers. Prime arguments make no contribution here. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ in Filter.atTop,
    (4 - δ) * m * Real.log m ≤ ∑ k ∈ Finset.Icc 1 m,
      (ArithmeticFunction.vonMangoldt * ArithmeticFunction.vonMangoldt) (S (2*k))

theorem main : H1 → H2 → OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R2.H2 := by
  intro h1 h2 ε he
  let A (m : ℕ) := (Icc 1 m).filter
    (fun k => ∀ i < 2*k, ¬ Nat.nth Nat.Prime i ∣ S (2*k))
  let w (k : ℕ) := Λ (S (2*k)) * Real.log (S (2*k))
  refine transfer A w (fun _ => filter_subset _ _) ?_ ?_ ?_ ε he
  · intro k
    exact mul_nonneg vonMangoldt_nonneg (Real.log_natCast_nonneg _)
  · intro m k hk
    obtain ⟨a,b⟩ := mem_filter.mp hk
    have h := (mem_Icc.mp a).1
    have hs : (k:ℝ)^2 ≤ (S (2*k):ℝ) := by exact_mod_cast (lower k h).le
    have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hl := Real.log_le_log (by positivity) hs
    rw [Real.log_pow, Nat.cast_ofNat] at hl
    unfold w
    rw [vonMangoldt_apply_prime (prime_of_rough k h b)]
    have t := pow_le_pow_left₀
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Real.log_natCast_nonneg k)) hl 2
    linarith only [t]
  · intro δ hd
    filter_upwards [h1 δ hd, h2 δ hd] with m hs hb
    simp_rw [selberg] at hs
    rw [sum_add_distrib] at hs
    unfold w
    linarith only [hs,hb]

end OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R2_H2_R2
