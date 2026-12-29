import OMAReductions.R_erdos_970_R1_H1_R1_H3_R1

/-!
## Uniform lower estimate for an arbitrary translate

Apply the exponential Brun sieve on the primes through w. Its error
is measured against V(w), whereas the requested bound uses V(z).
An elementary estimate for the quotient gives V(w)/V(z) ≤ C d² when
w^d ≤ z < (w+1)^d. The exponential error then permits a single,
sufficiently large choice of d before z or the translate is fixed.

The auxiliary results through brun_sieve_one_sided below are from
@carterleffen's proof for Erdős 687, commit
8f28ef159670fc0b6fca72fc12a84ca132752313, Apache-2.0,
proofs/Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.lean
(lines 29–1922). The Mertens estimates there use OMALib.Mertens.
-/

namespace Erdos687H3P1.Mertens
open Finset Real

/-
# Mertens first theorem and elementary Abel summation corollaries

Adapted from `OMALib.Mertens` (Mertens first theorem via Legendre factorial valuation and
`Chebyshev.theta_le_log4_mul_x`), followed by discrete Abel summation bounds for
`∑ 1 / (p * log p)`, `∑ 1 / p`, `∑ log p / p`, and Euler product ratios.
-/

lemma log_factorial_eq_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

lemma div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

lemma real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

lemma log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

lemma log_factorial_ge (N : ℕ) : N * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div hNp.ne' hf.ne', Real.log_pow] at h2
  linarith

lemma summable_log_div_mul_sub_one :
    Summable (fun n : ℕ => Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      apply div_nonneg (Real.log_nonneg (by linarith))
      nlinarith
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have hlog : Real.log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        Real.log_le_rpow_div hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← Real.rpow_add hn]; norm_num; ring
      have hpos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn _
      have hden : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden0 : 0 < (n : ℝ) * n / 2 := by positivity
      calc Real.log n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ Real.log n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) hden0 hden
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right hlog hden0.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hsq]; field_simp; ring

lemma sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) ≤ Real.log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

noncomputable def primePowerConst : ℝ := ∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))

lemma sum_log_div_mul_sub_one_le (s : Finset ℕ) :
    ∑ p ∈ s, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ primePowerConst := by
  apply summable_log_div_mul_sub_one.sum_le_tsum s
  intro n _
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (Real.log_nonneg (by linarith))
    nlinarith

lemma sum_log_div_ge_nat (N : ℕ) :
    Real.log N - 1 - primePowerConst ≤ ∑ p ∈ Nat.primesLE N, Real.log p / p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := sum_log_div_mul_sub_one_le ∅
    simp at this ⊢
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : Real.log (N.factorial : ℝ) ≤
      ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hpp N
    have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hpp.one_lt.le]; simp
    rw [h3] at h2
    have h4 : (N : ℝ) / ((p : ℝ) - 1) = (N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
      N * (∑ p ∈ Nat.primesLE N, Real.log p / p +
        ∑ p ∈ Nat.primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hsplit] at key
  have hK := sum_log_div_mul_sub_one_le (Nat.primesLE N)
  have hf := log_factorial_ge N
  have : (N : ℝ) * (Real.log N - 1 - primePowerConst) ≤ N * ∑ p ∈ Nat.primesLE N, Real.log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

lemma primePowerConst_nonneg : 0 ≤ primePowerConst := by
  have := sum_log_div_mul_sub_one_le ∅
  simpa using this

noncomputable def CM : ℝ := Real.log 4 + 1 + primePowerConst

lemma CM_pos : 0 < CM := by
  have h1 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h2 := primePowerConst_nonneg
  unfold CM
  linarith

lemma abs_sum_log_div_sub_log_le_nat (N : ℕ) :
    |∑ p ∈ Nat.primesLE N, Real.log p / p - Real.log N| ≤ CM := by
  have h1 := sum_log_div_le_nat N
  have h2 := sum_log_div_ge_nat N
  have h3 := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]; unfold CM; constructor <;> linarith

lemma sum_Ioc_sub_prev (g : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) :
    ∑ n ∈ Finset.Ioc A B, (g n - g (n - 1)) = g B - g A := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIoc : Finset.Ioc A (k + 1) = insert (k + 1) (Finset.Ioc A k) := by
      ext x; simp only [mem_Ioc, mem_insert]; omega
    rw [hIoc, Finset.sum_insert (by simp), ih]
    simp only [Nat.add_sub_cancel]
    ring

/-- Discrete Abel summation bound for bounded error sequences weighted by a nonneg antitone `f`. -/
lemma abel_error_sum_le {E f : ℕ → ℝ} {C : ℝ} {A B : ℕ} (hAB : A ≤ B)
    (hE : ∀ n, A ≤ n → n ≤ B → |E n| ≤ C)
    (hf_nn : ∀ n, A ≤ n → n ≤ B → 0 ≤ f n)
    (hf_anti : ∀ n, A ≤ n → n < B → f (n + 1) ≤ f n) :
    ∑ n ∈ Finset.Ioc A B, (E n - E (n - 1)) * f n ≤ 2 * C * f A := by
  have htel : ∀ m, A ≤ m →
      ∑ n ∈ Finset.Ioc A m, (E n - E (n - 1)) * f n =
        E m * f m - E A * f A + ∑ n ∈ Finset.Ico A m, E n * (f n - f (n + 1)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ j hj ihj =>
      have hIoc : Finset.Ioc A (j + 1) = insert (j + 1) (Finset.Ioc A j) := by
        ext x; simp only [mem_Ioc, mem_insert]; omega
      have hIco : Finset.Ico A (j + 1) = insert j (Finset.Ico A j) := by
        ext x; simp only [mem_Ico, mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp), hIco, Finset.sum_insert (by simp), ihj]
      simp only [Nat.add_sub_cancel]
      ring
  rw [htel B hAB]
  have hsum_le : ∑ n ∈ Finset.Ico A B, E n * (f n - f (n + 1)) ≤
      ∑ n ∈ Finset.Ico A B, C * (f n - f (n + 1)) := by
    apply Finset.sum_le_sum
    intro n hn
    have hn' := mem_Ico.mp hn
    have hdiff : 0 ≤ f n - f (n + 1) := sub_nonneg.mpr (hf_anti n hn'.1 hn'.2)
    have hEn : E n ≤ C := (abs_le.mp (hE n hn'.1 hn'.2.le)).2
    exact mul_le_mul_of_nonneg_right hEn hdiff
  have htelesc : ∑ n ∈ Finset.Ico A B, C * (f n - f (n + 1)) = C * (f A - f B) := by
    rw [← Finset.mul_sum]
    congr 1
    have hsub : ∀ m, A ≤ m → ∑ n ∈ Finset.Ico A m, (f n - f (n + 1)) = f A - f m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ j hj ihj =>
        have hIco : Finset.Ico A (j + 1) = insert j (Finset.Ico A j) := by
          ext x; simp only [mem_Ico, mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), ihj]
        ring
    exact hsub B hAB
  have h1 : E B * f B ≤ C * f B :=
    mul_le_mul_of_nonneg_right (abs_le.mp (hE B hAB le_rfl)).2 (hf_nn B hAB le_rfl)
  have h2 : -E A * f A ≤ C * f A := by
    have := (abs_le.mp (hE A le_rfl hAB)).1
    have := hf_nn A le_rfl hAB
    nlinarith
  linarith

lemma sum_primes_Ioc_weighted_eq {f : ℕ → ℝ} {A B : ℕ} :
    ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (Real.log p / p) * f p =
      ∑ n ∈ Finset.Ioc A B,
        ((∑ p ∈ Nat.primesLE n, Real.log p / p) -
         (∑ p ∈ Nat.primesLE (n - 1), Real.log p / p)) * f n := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  have hn1 : 1 ≤ n := by have := (mem_Ioc.mp hn).1; omega
  have hstep : Nat.primesLE n =
      if n.Prime then insert n (Nat.primesLE (n - 1)) else Nat.primesLE (n - 1) := by
    ext p
    split_ifs with hp
    · simp only [Nat.mem_primesLE, mem_insert]
      constructor
      · rintro ⟨hpn, hpp⟩
        rcases eq_or_lt_of_le hpn with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨by omega, hpp⟩
      · rintro (rfl | ⟨hpn, hpp⟩)
        · exact ⟨le_rfl, hp⟩
        · exact ⟨by omega, hpp⟩
    · simp only [Nat.mem_primesLE]
      constructor
      · rintro ⟨hpn, hpp⟩
        refine ⟨?_, hpp⟩
        rcases eq_or_lt_of_le hpn with rfl | hlt
        · exact absurd hpp hp
        · omega
      · rintro ⟨hpn, hpp⟩
        exact ⟨by omega, hpp⟩
  rw [hstep]
  split_ifs with hp
  · have hnot : n ∉ Nat.primesLE (n - 1) := by
      rw [Nat.mem_primesLE]; omega
    rw [Finset.sum_insert hnot, add_sub_cancel_right]
  · simp

lemma sum_inv_p_Ioc_le {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (p : ℝ)⁻¹ ≤
      Real.log (Real.log B / Real.log A) + 2 * CM / Real.log A := by
  let f : ℕ → ℝ := fun n => 1 / Real.log n
  let E : ℕ → ℝ := fun n => (∑ p ∈ Nat.primesLE n, Real.log p / p) - Real.log n
  have hrewrite : ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (p : ℝ)⁻¹ =
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (Real.log p / p) * f p := by
    apply Finset.sum_congr rfl
    intro p hp
    have hpp := (mem_filter.mp hp).2
    have hlp : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast hpp.one_lt)).ne'
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.pos.ne'
    dsimp [f]
    field_simp
  rw [hrewrite, sum_primes_Ioc_weighted_eq]
  have hsplit : ∑ n ∈ Finset.Ioc A B,
      ((∑ p ∈ Nat.primesLE n, Real.log p / p) -
        (∑ p ∈ Nat.primesLE (n - 1), Real.log p / p)) * f n =
      (∑ n ∈ Finset.Ioc A B, (Real.log n - Real.log (n - 1 : ℕ)) * f n) +
      (∑ n ∈ Finset.Ioc A B, (E n - E (n - 1)) * f n) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    dsimp [E]
    ring
  rw [hsplit]
  have hmain : ∑ n ∈ Finset.Ioc A B, (Real.log n - Real.log (n - 1 : ℕ)) * f n ≤
      Real.log (Real.log B / Real.log A) := by
    have hle : ∑ n ∈ Finset.Ioc A B, (Real.log n - Real.log (n - 1 : ℕ)) * f n ≤
        ∑ n ∈ Finset.Ioc A B, (Real.log (Real.log n) - Real.log (Real.log (n - 1 : ℕ))) := by
      apply Finset.sum_le_sum
      intro n hn
      have hnA : A < n := (mem_Ioc.mp hn).1
      have hnm1 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n - 1 by omega)
      have hl1 : 0 < Real.log (n - 1 : ℕ) := Real.log_pos (by linarith)
      have hl2 : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have hrat_pos : 0 < Real.log n / Real.log (n - 1 : ℕ) := div_pos hl2 hl1
      have h1 : 1 - (Real.log n / Real.log (n - 1 : ℕ))⁻¹ ≤
          Real.log (Real.log n / Real.log (n - 1 : ℕ)) := by
        have h := Real.add_one_le_exp (-Real.log (Real.log n / Real.log (n - 1 : ℕ)))
        rw [Real.exp_neg, Real.exp_log hrat_pos] at h
        linarith
      rw [Real.log_div hl2.ne' hl1.ne'] at h1
      dsimp [f]
      have heq : (Real.log n - Real.log (n - 1 : ℕ)) * (1 / Real.log n) =
          1 - (Real.log n / Real.log (n - 1 : ℕ))⁻¹ := by
        field_simp
      rwa [heq]
    have htel := sum_Ioc_sub_prev (fun n => Real.log (Real.log (n : ℝ))) hAB
    have hlA : 0 < Real.log A := Real.log_pos (by exact_mod_cast (show 1 < A by omega))
    have hlB : 0 < Real.log B := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
    rw [Real.log_div hlB.ne' hlA.ne']
    exact hle.trans_eq htel
  have herr : ∑ n ∈ Finset.Ioc A B, (E n - E (n - 1)) * f n ≤ 2 * CM / Real.log A := by
    have h1 := abel_error_sum_le (E := E) (f := f) (C := CM) hAB
      (fun n _ _ => abs_sum_log_div_sub_log_le_nat n)
      (fun n hn _ => by
        dsimp [f]
        have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
        positivity)
      (fun n hn _ => by
        dsimp [f]
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (hA.trans hn)
        have hl1 : 0 < Real.log n := Real.log_pos (by linarith)
        have hle : Real.log n ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
          Real.log_le_log (by linarith) (by exact_mod_cast Nat.le_succ n)
        exact div_le_div_of_nonneg_left zero_le_one hl1 hle)
    have heq : 2 * CM * f A = 2 * CM / Real.log A := by dsimp [f]; ring
    linarith
  linarith


lemma one_sub_inv_inv_le_exp_two {p : ℕ} (hp : 2 ≤ p) :
    (1 - (p : ℝ)⁻¹)⁻¹ ≤ Real.exp (2 * (p : ℝ)⁻¹) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hinv_le : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
  have h1sub_pos : 0 < 1 - (p : ℝ)⁻¹ := by linarith
  have h1 : (1 - (p : ℝ)⁻¹)⁻¹ ≤ 1 + 2 * (p : ℝ)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ h1sub_pos]
    have hsq : (p : ℝ)⁻¹ * (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ * (p : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right hinv_le (by positivity)
    nlinarith
  exact h1.trans (by linarith [Real.add_one_le_exp (2 * (p : ℝ)⁻¹)])


lemma eulerProd_pos (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    0 < ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by
  apply Finset.prod_pos
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
  have : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
  linarith


end Erdos687H3P1.Mertens

namespace Erdos687H3P1.BrunSieve

open Finset Real Erdos687H3P1.Mertens

private lemma alternating_choose_sum {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) =
      (-1 : ℝ) ^ m * ((n - 1).choose m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hpas : n.choose (m + 1) = (n - 1).choose m + (n - 1).choose (m + 1) := by
      have h := Nat.choose_succ_succ (n - 1) m
      rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hn] at h
      exact h
    have hpas_r : (n.choose (m + 1) : ℝ) = ((n - 1).choose m : ℝ) + ((n - 1).choose (m + 1) : ℝ) := by
      exact_mod_cast hpas
    rw [hpas_r, pow_succ (-1 : ℝ) m]
    ring

private lemma alternating_powerset_eq (B : Finset ℕ) (M : ℕ) :
    ∑ D ∈ B.powerset.filter (fun D => D.card ≤ M), (-1 : ℝ) ^ D.card =
      ∑ j ∈ Finset.range (M + 1), (-1 : ℝ) ^ j * (B.card.choose j : ℝ) := by
  have hpart : B.powerset.filter (fun D => D.card ≤ M) =
      (Finset.range (M + 1)).biUnion (fun j => B.powersetCard j) := by
    ext D
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
    constructor
    · rintro ⟨hDB, hcard⟩
      exact ⟨D.card, by omega, hDB, rfl⟩
    · rintro ⟨j, hj, hDB, rfl⟩
      exact ⟨hDB, by omega⟩
  have hpw : (Finset.range (M + 1) : Set ℕ).PairwiseDisjoint (fun j => B.powersetCard j) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro D hDi hDj
    have hi := (mem_powersetCard.mp hDi).2
    have hj := (mem_powersetCard.mp hDj).2
    exact hij (hi.symm.trans hj)
  rw [hpart, Finset.sum_biUnion hpw]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hconst : ∑ D ∈ B.powersetCard j, (-1 : ℝ) ^ D.card =
      ∑ _D ∈ B.powersetCard j, (-1 : ℝ) ^ j :=
    Finset.sum_congr rfl fun D hD => by rw [(mem_powersetCard.mp hD).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, mul_comm]

private lemma icc_succ_eq_insert {a b : ℕ} (h : a ≤ b + 1) :
    Icc a (b + 1) = insert (b + 1) (Icc a b) := by
  ext x
  simp only [mem_Icc, mem_insert]
  omega

private def brunCap (upper : Bool) (b : ℕ → ℕ) (i : ℕ) : ℕ :=
  if upper then 2 * b i else 2 * b i - 1

private def brunPredIco (upper : Bool) (Q : ℕ → Finset ℕ) (b : ℕ → ℕ) (i : ℕ) (D : Finset ℕ) : Prop :=
  ∀ j ∈ Ico 1 i, (D ∩ Q j).card ≤ brunCap upper b j

private instance instDecidableBrunPredIco (upper : Bool) (Q : ℕ → Finset ℕ) (b : ℕ → ℕ) (i : ℕ) :
    DecidablePred (brunPredIco upper Q b i) :=
  fun _ => Finset.decidableDforallFinset

private def brunPred (upper : Bool) (Q : ℕ → Finset ℕ) (b : ℕ → ℕ) (r : ℕ) (D : Finset ℕ) : Prop :=
  ∀ i ∈ Icc 1 r, (D ∩ Q i).card ≤ brunCap upper b i

private instance instDecidableBrunPred (upper : Bool) (Q : ℕ → Finset ℕ) (b : ℕ → ℕ) (r : ℕ) :
    DecidablePred (brunPred upper Q b r) :=
  fun _ => Finset.decidableDforallFinset

/-- Unified Brun pointwise bound: for `upper = true`, the truncated inclusion-exclusion sum
upper-bounds `1_{B = ∅}`; for `upper = false`, it lower-bounds `1_{B = ∅}`. -/
private lemma brun_pointwise (upper : Bool) (P : ℕ → Finset ℕ) (b : ℕ → ℕ)
    (hb1 : 1 ≤ b 1) (hb_mono : ∀ i, 1 ≤ i → b i ≤ b (i + 1))
    (hdisj : ∀ i j, 1 ≤ i → 1 ≤ j → i ≠ j → Disjoint (P i) (P j)) :
    ∀ (r : ℕ) (B : Finset ℕ), B ⊆ (Icc 1 r).biUnion P →
      let sgn : ℝ := if upper then 1 else -1
      0 ≤ sgn * (∑ D ∈ B.powerset.filter (brunPred upper (fun k => (Icc 1 k).biUnion P) b r),
          (-1 : ℝ) ^ D.card - (if B = ∅ then (1 : ℝ) else 0)) := by
  have hb_ge1 : ∀ k, 1 ≤ k → 1 ≤ b k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hb1
    | succ m hm ih => exact ih.trans (hb_mono m hm)
  have hcap_mono : ∀ i, 1 ≤ i → brunCap upper b i ≤ brunCap upper b (i + 1) := by
    intro i hi
    have := hb_mono i hi
    cases upper <;> dsimp [brunCap] <;> omega
  intro r
  induction r with
  | zero =>
    intro B hB
    have hBe : B = ∅ := by
      rw [Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.biUnion_empty] at hB
      exact Finset.subset_empty.mp hB
    subst hBe
    have hfilt : (∅ : Finset ℕ).powerset.filter
        (brunPred upper (fun k => (Icc 1 k).biUnion P) b 0) = {∅} := by
      ext D; simp [brunPred]
    dsimp only
    rw [hfilt]; simp
  | succ r ih =>
    intro B hB
    let Q : ℕ → Finset ℕ := fun k => (Icc 1 k).biUnion P
    have hQsucc : Q (r + 1) = Q r ∪ P (r + 1) := by
      dsimp [Q]
      rw [icc_succ_eq_insert (by omega : 1 ≤ r + 1), Finset.biUnion_insert, Finset.union_comm]
    have hQdisj : Disjoint (Q r) (P (r + 1)) := by
      rw [Finset.disjoint_left]
      intro x hxQ hxP
      rw [mem_biUnion] at hxQ
      obtain ⟨j, hj, hxj⟩ := hxQ
      have hj_mem := mem_Icc.mp hj
      exact Finset.disjoint_left.mp (hdisj j (r + 1) hj_mem.1 (by omega) (by omega)) hxj hxP
    let B' := B ∩ Q r
    let B₁ := B ∩ P (r + 1)
    have hB_union : B = B' ∪ B₁ := by
      ext x
      simp only [B', B₁, mem_union, mem_inter]
      constructor
      · intro hxB
        have hxQ : x ∈ Q (r + 1) := hB hxB
        rw [hQsucc, mem_union] at hxQ
        rcases hxQ with h | h
        · exact Or.inl ⟨hxB, h⟩
        · exact Or.inr ⟨hxB, h⟩
      · rintro (⟨hxB, _⟩ | ⟨hxB, _⟩) <;> exact hxB
    by_cases hB₁_empty : B₁ = ∅
    · have hBeq : B = B' := by rw [hB_union, hB₁_empty, Finset.union_empty]
      have hB_sub : B ⊆ Q r := by rw [hBeq]; exact Finset.inter_subset_right
      have hfilt_eq :
          B.powerset.filter (brunPred upper Q b (r + 1)) =
          B.powerset.filter (brunPred upper Q b r) := by
        ext D
        simp only [mem_filter, mem_powerset, brunPred]
        constructor
        · rintro ⟨hDB, hall⟩
          exact ⟨hDB, fun i hi => hall i (mem_Icc.mpr ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans (Nat.le_succ r)⟩)⟩
        · rintro ⟨hDB, hall⟩
          refine ⟨hDB, fun i hi => ?_⟩
          have hi' := mem_Icc.mp hi
          by_cases hir : i ≤ r
          · exact hall i (mem_Icc.mpr ⟨hi'.1, hir⟩)
          · have hieq : i = r + 1 := by omega
            subst hieq
            have hDsub : D ⊆ Q r := hDB.trans hB_sub
            have hDQ : D ∩ Q (r + 1) = D := by
              rw [hQsucc]
              exact Finset.inter_eq_left.mpr (hDsub.trans Finset.subset_union_left)
            rw [hDQ]
            by_cases hr0 : r = 0
            · subst hr0
              have hDe : D = ∅ := by
                dsimp [Q] at hDsub
                rw [Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.biUnion_empty] at hDsub
                exact Finset.subset_empty.mp hDsub
              subst hDe
              simp only [Finset.card_empty]
              exact Nat.zero_le _
            · have hr1 : 1 ≤ r := by omega
              have hDr := hall r (mem_Icc.mpr ⟨hr1, le_rfl⟩)
              rw [Finset.inter_eq_left.mpr hDsub] at hDr
              exact hDr.trans (hcap_mono r hr1)
      dsimp only
      change 0 ≤ (if upper then (1 : ℝ) else -1) *
        (∑ D ∈ B.powerset.filter (brunPred upper Q b (r + 1)), (-1 : ℝ) ^ D.card -
          if B = ∅ then 1 else 0)
      rw [hfilt_eq]
      exact ih B hB_sub
    · have hB₁_ne : B₁.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB₁_empty
      have hB_ne : B ≠ ∅ := by
        intro h
        obtain ⟨x, hx⟩ := hB₁_ne
        simp [B₁, h] at hx
      dsimp only
      rw [if_neg hB_ne, sub_zero]
      let M := brunCap upper b (r + 1)
      have hM_sgn : (if upper then (1 : ℝ) else -1) * (-1 : ℝ) ^ M = 1 := by
        cases upper
        · simp only [Bool.false_eq_true, ↓reduceIte, M, brunCap]
          have hbr1 : 1 ≤ b (r + 1) := hb_ge1 (r + 1) (by omega)
          have hMeq : 2 * b (r + 1) - 1 = 2 * (b (r + 1) - 1) + 1 := by omega
          rw [hMeq, pow_succ, pow_mul]; norm_num
        · simp only [↓reduceIte, M, brunCap, one_mul]
          rw [pow_mul]; norm_num
      let F_prev := B'.powerset.filter (brunPred upper Q b r)
      let F_full := B.powerset.filter (brunPred upper Q b (r + 1))
      let S_sig := F_prev.sigma fun D' => B₁.powerset.filter (fun D₁ => D₁.card ≤ M - D'.card)
      have hD'_le_M : ∀ D' ∈ F_prev, D'.card ≤ M := by
        intro D' hD'
        have hD'sub : D' ⊆ Q r := (mem_powerset.mp (mem_filter.mp hD').1).trans Finset.inter_subset_right
        by_cases hr0 : r = 0
        · subst hr0
          dsimp [Q] at hD'sub
          rw [Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.biUnion_empty] at hD'sub
          rw [Finset.subset_empty.mp hD'sub]
          simp [M]
        · have hr1 : 1 ≤ r := by omega
          have h := (mem_filter.mp hD').2 r (mem_Icc.mpr ⟨hr1, le_rfl⟩)
          rw [Finset.inter_eq_left.mpr hD'sub] at h
          exact h.trans (hcap_mono r hr1)
      have hbij : ∑ D ∈ F_full, (-1 : ℝ) ^ D.card =
          ∑ x ∈ S_sig, (-1 : ℝ) ^ (x.1 ∪ x.2).card := by
        refine (Finset.sum_nbij (fun x => x.1 ∪ x.2) ?_ ?_ ?_ ?_).symm
        · intro x hx
          rw [mem_sigma] at hx
          obtain ⟨hD', hD₁⟩ := hx
          have hD'p := mem_filter.mp hD'
          have hD₁p := mem_filter.mp hD₁
          have hD'B' : x.1 ⊆ B' := mem_powerset.mp hD'p.1
          have hD₁B₁ : x.2 ⊆ B₁ := mem_powerset.mp hD₁p.1
          have hdisj_x : Disjoint x.1 x.2 :=
            Disjoint.mono (hD'B'.trans Finset.inter_subset_right)
              (hD₁B₁.trans Finset.inter_subset_right) hQdisj
          refine mem_filter.mpr ⟨mem_powerset.mpr ?_, fun i hi => ?_⟩
          · rw [hB_union]; exact Finset.union_subset_union hD'B' hD₁B₁
          · have hi' := mem_Icc.mp hi
            by_cases hir : i ≤ r
            · have hQi_sub : Q i ⊆ Q r :=
                Finset.biUnion_subset_biUnion_of_subset_left P (Finset.Icc_subset_Icc_right hir)
              have hdisj_2 : Disjoint x.2 (Q i) :=
                Disjoint.mono (hD₁B₁.trans Finset.inter_subset_right) hQi_sub hQdisj.symm
              have hinter : (x.1 ∪ x.2) ∩ Q i = x.1 ∩ Q i := by
                rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hdisj_2,
                  Finset.union_empty]
              rw [hinter]
              exact hD'p.2 i (mem_Icc.mpr ⟨hi'.1, hir⟩)
            · have hieq : i = r + 1 := by omega
              subst hieq
              have hsub_Q : x.1 ∪ x.2 ⊆ Q (r + 1) := by
                rw [hQsucc]
                exact Finset.union_subset_union (hD'B'.trans Finset.inter_subset_right)
                  (hD₁B₁.trans Finset.inter_subset_right)
              rw [Finset.inter_eq_left.mpr hsub_Q, Finset.card_union_of_disjoint hdisj_x]
              have h1 := hD'_le_M x.1 hD'
              have h2 : x.2.card ≤ M - x.1.card := hD₁p.2
              change x.1.card + x.2.card ≤ M
              omega
        · intro x hx y hy hxy
          rw [mem_coe, mem_sigma] at hx hy
          have hx1 : x.1 ⊆ Q r := (mem_powerset.mp (mem_filter.mp hx.1).1).trans Finset.inter_subset_right
          have hx2 : x.2 ⊆ P (r + 1) := (mem_powerset.mp (mem_filter.mp hx.2).1).trans Finset.inter_subset_right
          have hy1 : y.1 ⊆ Q r := (mem_powerset.mp (mem_filter.mp hy.1).1).trans Finset.inter_subset_right
          have hy2 : y.2 ⊆ P (r + 1) := (mem_powerset.mp (mem_filter.mp hy.2).1).trans Finset.inter_subset_right
          have heq1 : x.1 = y.1 := by
            have := congrArg (· ∩ Q r) hxy
            simpa only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hx1,
              Finset.inter_eq_left.mpr hy1,
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hx2 hQdisj.symm),
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hy2 hQdisj.symm),
              Finset.union_empty] using this
          have heq2 : x.2 = y.2 := by
            have := congrArg (· ∩ P (r + 1)) hxy
            simpa only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hx2,
              Finset.inter_eq_left.mpr hy2,
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hx1 hQdisj),
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hy1 hQdisj),
              Finset.empty_union] using this
          exact Sigma.ext heq1 (heq_of_eq heq2)
        · intro D hD
          rw [mem_coe] at hD
          have hDp := mem_filter.mp hD
          have hDB : D ⊆ B := mem_powerset.mp hDp.1
          let D' := D ∩ Q r
          let D₁ := D ∩ P (r + 1)
          have hD_eq : D' ∪ D₁ = D := by
            ext z
            simp only [D', D₁, mem_union, mem_inter]
            constructor
            · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
            · intro hz
              have hzQ : z ∈ Q (r + 1) := hB (hDB hz)
              rw [hQsucc, mem_union] at hzQ
              rcases hzQ with h | h
              · exact Or.inl ⟨hz, h⟩
              · exact Or.inr ⟨hz, h⟩
          have hD'mem : D' ∈ F_prev := by
            refine mem_filter.mpr ⟨mem_powerset.mpr (Finset.inter_subset_inter_right hDB), fun i hi => ?_⟩
            have hi' := mem_Icc.mp hi
            have hQi_sub : Q i ⊆ Q r :=
              Finset.biUnion_subset_biUnion_of_subset_left P (Finset.Icc_subset_Icc_right hi'.2)
            have hinter : D' ∩ Q i = D ∩ Q i := by
              dsimp [D']
              rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hQi_sub]
            rw [hinter]
            exact hDp.2 i (mem_Icc.mpr ⟨hi'.1, hi'.2.trans (Nat.le_succ r)⟩)
          have hD₁mem : D₁ ∈ B₁.powerset.filter (fun E => E.card ≤ M - D'.card) := by
            refine mem_filter.mpr ⟨mem_powerset.mpr (Finset.inter_subset_inter_right hDB), ?_⟩
            have hdisj_D : Disjoint D' D₁ :=
              Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hQdisj
            have htot := hDp.2 (r + 1) (mem_Icc.mpr ⟨by omega, le_rfl⟩)
            have hDQ : D ∩ Q (r + 1) = D := Finset.inter_eq_left.mpr (hDB.trans hB)
            rw [hDQ, ← hD_eq, Finset.card_union_of_disjoint hdisj_D] at htot
            change D₁.card ≤ M - D'.card
            dsimp [M]
            omega
          exact ⟨⟨D', D₁⟩, mem_coe.mpr (mem_sigma.mpr ⟨hD'mem, hD₁mem⟩), hD_eq⟩
        · intro _ _; rfl
      change 0 ≤ (if upper then (1 : ℝ) else -1) * ∑ D ∈ F_full, (-1 : ℝ) ^ D.card
      rw [hbij, Finset.sum_sigma, Finset.mul_sum]
      refine Finset.sum_nonneg fun D' hD' => ?_
      have hD'sub : D' ⊆ Q r := (mem_powerset.mp (mem_filter.mp hD').1).trans Finset.inter_subset_right
      have hfactor : ∑ D₁ ∈ B₁.powerset.filter (fun E => E.card ≤ M - D'.card),
          (-1 : ℝ) ^ (D' ∪ D₁).card =
          (-1 : ℝ) ^ D'.card *
            ∑ D₁ ∈ B₁.powerset.filter (fun E => E.card ≤ M - D'.card), (-1 : ℝ) ^ D₁.card := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun D₁ hD₁ => ?_
        have hD₁sub : D₁ ⊆ P (r + 1) :=
          (mem_powerset.mp (mem_filter.mp hD₁).1).trans Finset.inter_subset_right
        have hdisj_D : Disjoint D' D₁ := Disjoint.mono hD'sub hD₁sub hQdisj
        rw [Finset.card_union_of_disjoint hdisj_D, pow_add]
      rw [hfactor, alternating_powerset_eq,
        alternating_choose_sum (Finset.card_pos.mpr hB₁_ne)]
      have hrearr : (if upper then (1 : ℝ) else -1) *
          ((-1 : ℝ) ^ D'.card * ((-1 : ℝ) ^ (M - D'.card) * ((B₁.card - 1).choose (M - D'.card) : ℝ))) =
          ((if upper then (1 : ℝ) else -1) * ((-1 : ℝ) ^ D'.card * (-1 : ℝ) ^ (M - D'.card))) *
            ((B₁.card - 1).choose (M - D'.card) : ℝ) := by ring
      rw [hrearr, ← pow_add, Nat.add_sub_of_le (hD'_le_M D' hD'), hM_sgn, one_mul]
      exact Nat.cast_nonneg _

/-- Counting elements of `[1, y]` in a fixed residue class modulo `d > 0` has error at most `1`. -/
lemma count_modEq_Icc_error {d : ℕ} (hd : 0 < d) (k y : ℕ) :
    |(((Icc 1 y).filter fun m => m ≡ k [MOD d]).card : ℝ) - (y : ℝ) / (d : ℝ)| ≤ 1 := by
  let r := k % d
  let r' := if r = 0 then d else r
  have hr_lt : r < d := Nat.mod_lt k hd
  have hr'1 : 1 ≤ r' := by dsimp [r', r]; split_ifs <;> omega
  have hr'd : r' ≤ d := by dsimp [r', r]; split_ifs <;> omega
  have hr'mod : r' % d = r := by
    dsimp [r', r]
    split_ifs with h
    · rw [Nat.mod_self, h]
    · exact Nat.mod_eq_of_lt hr_lt
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  by_cases hyr : y < r'
  · have hemp : ((Icc 1 y).filter fun m => m ≡ k [MOD d]) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro m hm
      rw [mem_filter, mem_Icc] at hm
      have hmod : m % d = r := hm.2
      have hm_lt : m < d := by omega
      have hmr : m = r := by rwa [Nat.mod_eq_of_lt hm_lt] at hmod
      dsimp [r'] at hyr
      split_ifs at hyr with h0 <;> omega
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg,
      abs_of_nonneg (by positivity), div_le_one hd_pos]
    exact_mod_cast (show y ≤ d by omega)
  · push Not at hyr
    let q := (y - r') / d
    have hcard : ((Icc 1 y).filter fun m => m ≡ k [MOD d]).card = q + 1 := by
      have himg : ((Icc 1 y).filter fun m => m ≡ k [MOD d]) =
          (Finset.range (q + 1)).image (fun j => j * d + r') := by
        ext m
        simp only [mem_filter, mem_Icc, mem_image, mem_range]
        constructor
        · rintro ⟨⟨hm1, hmy⟩, hmod⟩
          have hmr' : r' ≤ m := by
            by_contra hlt
            push Not at hlt
            have hm_lt_d : m < d := by omega
            have := Nat.mod_eq_of_lt hm_lt_d
            have hmd : m % d = r := hmod
            dsimp [r'] at hlt
            split_ifs at hlt with h0 <;> omega
          have hdvd : d ∣ m - r' := by
            have h1 : m ≡ r' [MOD d] := hmod.trans (Nat.ModEq.symm (by
              change r' % d = k % d; exact hr'mod))
            exact (Nat.modEq_iff_dvd' hmr').mp h1.symm
          obtain ⟨j, hj⟩ := hdvd
          have hmeq : j * d + r' = m := by rw [Nat.mul_comm]; omega
          refine ⟨j, ?_, hmeq⟩
          have hj_le : j ≤ q := by
            dsimp [q]; exact (Nat.le_div_iff_mul_le hd).mpr (by omega)
          omega
        · rintro ⟨j, hj, rfl⟩
          have hj_le : j ≤ q := by omega
          have hmul : j * d ≤ y - r' := by
            have hqmul : q * d ≤ y - r' := Nat.div_mul_le_self (y - r') d
            exact (Nat.mul_le_mul_right d hj_le).trans hqmul
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          change (j * d + r') % d = k % d
          rw [Nat.mul_add_mod_self_right, hr'mod]
      rw [himg, Finset.card_image_of_injective _ (fun j₁ j₂ h => by
        exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_right_cancel h)), Finset.card_range]
    rw [hcard, abs_le]
    have hlo_nat : q * d ≤ y := (Nat.div_mul_le_self (y - r') d).trans (Nat.sub_le y r')
    have hhi_nat : y < (q + 2) * d := by
      have hlt : y - r' < (q + 1) * d := by
        dsimp [q]
        rw [Nat.add_mul, Nat.one_mul]
        have hdm : ((y - r') / d) * d + (y - r') % d = y - r' := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod (y - r') d
        have := Nat.mod_lt (y - r') hd
        omega
      rw [show q + 2 = (q + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
      omega
    have hlo : (q : ℝ) ≤ (y : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]; exact_mod_cast hlo_nat
    have hhi : (y : ℝ) / (d : ℝ) ≤ (q : ℝ) + 2 := by
      rw [div_le_iff₀ hd_pos]
      have : (y : ℝ) < ((q + 2 : ℕ) : ℝ) * (d : ℝ) := by exact_mod_cast hhi_nat
      push_cast at this; linarith
    push_cast
    constructor <;> linarith

private lemma finset_prod_dvd_of_nat_coprime {D : Finset ℕ} {n : ℕ}
    (hcop : Set.Pairwise (D : Set ℕ) (Function.onFun Nat.Coprime id))
    (hdvd : ∀ p ∈ D, p ∣ n) : (∏ p ∈ D, p) ∣ n := by
  induction D using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.prod_cons]
    have hcop_s : Set.Pairwise (s : Set ℕ) (Function.onFun Nat.Coprime id) :=
      hcop.mono fun x hx => Finset.mem_coe.mpr (Finset.mem_cons_of_mem (Finset.mem_coe.mp hx))
    have hs_dvd : (∏ p ∈ s, p) ∣ n := ih hcop_s (fun p hp => hdvd p (Finset.mem_cons_of_mem hp))
    have ha_dvd : a ∣ n := hdvd a (Finset.mem_cons_self a s)
    have ha_cop : Nat.Coprime a (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right fun p hp =>
        hcop (Finset.mem_coe.mpr (Finset.mem_cons_self a s))
          (Finset.mem_coe.mpr (Finset.mem_cons_of_mem hp))
          (fun heq => has (heq ▸ hp))
    exact ha_cop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd

/-- Chinese remainder theorem equivalence for a finite set of primes. -/
lemma exists_crt_residue {D : Finset ℕ} (hD : ∀ p ∈ D, p.Prime) (a : ℕ → ℕ) :
    ∃ k : ℕ, ∀ m : ℕ, (∀ p ∈ D, m ≡ a p [MOD p]) ↔ m ≡ k [MOD (∏ p ∈ D, p)] := by
  let d := ∏ p ∈ D, p
  have hs : ∀ p ∈ D, id p ≠ 0 := fun p hp => (hD p hp).ne_zero
  have pp : Set.Pairwise (D : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (hD p hp) (hD q hq)).2 hpq
  let k := Nat.chineseRemainderOfFinset a id D hs pp
  refine ⟨k, fun m => ?_⟩
  constructor
  · intro hm
    have hmk : ∀ p ∈ D, m ≡ (k : ℕ) [MOD p] := fun p hp => (hm p hp).trans (k.2 p hp).symm
    rcases le_total (k : ℕ) m with hle | hle
    · apply Nat.ModEq.symm
      apply (Nat.modEq_iff_dvd' hle).mpr
      exact finset_prod_dvd_of_nat_coprime pp fun p hp => (Nat.modEq_iff_dvd' hle).mp (hmk p hp).symm
    · apply (Nat.modEq_iff_dvd' hle).mpr
      exact finset_prod_dvd_of_nat_coprime pp fun p hp => (Nat.modEq_iff_dvd' hle).mp (hmk p hp)
  · intro hmd p hp
    have hpd : p ∣ d := Finset.dvd_prod_of_mem id hp
    exact (hmd.of_dvd hpd).trans (k.2 p hp)

/-- Chinese remainder theorem count of simultaneous residue hits in `[1, y]`. -/
private lemma crt_count_sub_div_le_one {D : Finset ℕ} (hD : ∀ p ∈ D, p.Prime)
    (a : ℕ → ℕ) (y : ℕ) :
    |(((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ) -
      (y : ℝ) * (∏ p ∈ D, (p : ℝ)⁻¹)| ≤ 1 := by
  let d := ∏ p ∈ D, p
  have hd_pos : 0 < d := Finset.prod_pos fun p hp => (hD p hp).pos
  obtain ⟨k, hk⟩ := exists_crt_residue hD a
  have hfilt : ((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]) =
      ((Icc 1 y).filter fun m => m ≡ k [MOD d]) := by
    ext m; simp only [mem_filter]; exact and_congr_right fun _ => hk m
  have hprod : (y : ℝ) * (∏ p ∈ D, (p : ℝ)⁻¹) = (y : ℝ) / (d : ℝ) := by
    rw [div_eq_mul_inv]; congr 1; dsimp [d]; rw [Nat.cast_prod, Finset.prod_inv_distrib]
  rw [hfilt, hprod]
  exact count_modEq_Icc_error hd_pos k y

private lemma eulerProd_eq_powerset_sum (S : Finset ℕ) :
    ∏ p ∈ S, (1 - (p : ℝ)⁻¹) =
      ∑ D ∈ S.powerset, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹) := by
  have h1 : ∏ p ∈ S, (1 - (p : ℝ)⁻¹) = ∏ p ∈ S, (-(p : ℝ)⁻¹ + 1) :=
    Finset.prod_congr rfl fun _ _ => by ring
  rw [h1, Finset.prod_add]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_neg]

private lemma eulerProd_ge_inv {z : ℕ} (hz : 1 ≤ z) :
    (z : ℝ)⁻¹ ≤ ∏ p ∈ (range (z + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹) := by
  have htele : ∏ n ∈ Icc 2 z, (1 - (n : ℝ)⁻¹) = (z : ℝ)⁻¹ := by
    induction z, hz using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.prod_Icc_succ_top (by omega : 2 ≤ m + 1), ih]
      have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
      push_cast; field_simp; ring
  rw [← htele]
  have hsub : (range (z + 1)).filter Nat.Prime ⊆ Icc 2 z := by
    intro p hp
    rw [mem_filter, mem_range] at hp
    exact mem_Icc.mpr ⟨hp.2.two_le, by omega⟩
  rw [← Finset.prod_sdiff hsub]
  have hle1 : ∏ n ∈ Icc 2 z \ (range (z + 1)).filter Nat.Prime, (1 - (n : ℝ)⁻¹) ≤ 1 := by
    apply Finset.prod_le_one
    · intro n hn
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (mem_Icc.mp (mem_sdiff.mp hn).1).1
      have hinv : (n : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hn2
      linarith
    · intro n _; have : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
      linarith
  have hpos : 0 ≤ ∏ p ∈ (range (z + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹) :=
    (eulerProd_pos _ fun _ hp => (mem_filter.mp hp).2).le
  calc (∏ n ∈ Icc 2 z \ (range (z + 1)).filter Nat.Prime, (1 - (n : ℝ)⁻¹)) *
        (∏ p ∈ (range (z + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹))
      ≤ 1 * (∏ p ∈ (range (z + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹)) :=
        mul_le_mul_of_nonneg_right hle1 hpos
    _ = _ := one_mul _

/-- Rankin's trick bound on the tail of reciprocal products over subsets of size `≥ m`. -/
private lemma brun_tail_bound (Q : Finset ℕ) (m : ℕ) :
    ∑ D ∈ Q.powerset.filter (fun D => m ≤ D.card), (∏ p ∈ D, (p : ℝ)⁻¹) ≤
      Real.exp (-(m : ℝ) + Real.exp 1 * ∑ p ∈ Q, (p : ℝ)⁻¹) := by
  have h1 : ∑ D ∈ Q.powerset.filter (fun D => m ≤ D.card), (∏ p ∈ D, (p : ℝ)⁻¹) ≤
      Real.exp (-(m : ℝ)) *
        ∑ D ∈ Q.powerset, (∏ p ∈ D, (Real.exp 1 * (p : ℝ)⁻¹)) := by
    rw [Finset.mul_sum]
    calc ∑ D ∈ Q.powerset.filter (fun D => m ≤ D.card), (∏ p ∈ D, (p : ℝ)⁻¹)
        ≤ ∑ D ∈ Q.powerset.filter (fun D => m ≤ D.card),
            Real.exp (-(m : ℝ)) * (∏ p ∈ D, (Real.exp 1 * (p : ℝ)⁻¹)) := by
          refine Finset.sum_le_sum fun D hD => ?_
          have hmD : (m : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast (mem_filter.mp hD).2
          rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_nat_mul, mul_one,
            ← mul_assoc, ← Real.exp_add]
          have hexp_ge1 : (1 : ℝ) ≤ Real.exp (-(m : ℝ) + (D.card : ℝ)) :=
            Real.one_le_exp (by linarith)
          have hprod_nn : 0 ≤ ∏ p ∈ D, (p : ℝ)⁻¹ := Finset.prod_nonneg fun _ _ => by positivity
          calc ∏ p ∈ D, (p : ℝ)⁻¹ = 1 * ∏ p ∈ D, (p : ℝ)⁻¹ := (one_mul _).symm
            _ ≤ Real.exp (-(m : ℝ) + (D.card : ℝ)) * ∏ p ∈ D, (p : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right hexp_ge1 hprod_nn
      _ ≤ ∑ D ∈ Q.powerset, Real.exp (-(m : ℝ)) * (∏ p ∈ D, (Real.exp 1 * (p : ℝ)⁻¹)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => ?_
          positivity
  have h2 : ∑ D ∈ Q.powerset, (∏ p ∈ D, (Real.exp 1 * (p : ℝ)⁻¹)) =
      ∏ p ∈ Q, (1 + Real.exp 1 * (p : ℝ)⁻¹) := by
    have hadd := Finset.prod_add (fun p : ℕ => Real.exp 1 * (p : ℝ)⁻¹) (fun _ => (1 : ℝ)) Q
    have hcomm : ∏ p ∈ Q, (1 + Real.exp 1 * (p : ℝ)⁻¹) =
        ∏ p ∈ Q, (Real.exp 1 * (p : ℝ)⁻¹ + 1) :=
      Finset.prod_congr rfl fun _ _ => add_comm _ _
    rw [hcomm, hadd]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [Finset.prod_const_one, mul_one]
  have h3 : ∏ p ∈ Q, (1 + Real.exp 1 * (p : ℝ)⁻¹) ≤
      Real.exp (Real.exp 1 * ∑ p ∈ Q, (p : ℝ)⁻¹) := by
    rw [Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_le_prod
    · intro _ _; positivity
    · intro p _; linarith [Real.add_one_le_exp (Real.exp 1 * (p : ℝ)⁻¹)]
  calc ∑ D ∈ Q.powerset.filter (fun D => m ≤ D.card), (∏ p ∈ D, (p : ℝ)⁻¹)
      ≤ Real.exp (-(m : ℝ)) * Real.exp (Real.exp 1 * ∑ p ∈ Q, (p : ℝ)⁻¹) :=
        h1.trans (mul_le_mul_of_nonneg_left (h2.le.trans h3) (by positivity))
    _ = Real.exp (-(m : ℝ) + Real.exp 1 * ∑ p ∈ Q, (p : ℝ)⁻¹) := (Real.exp_add _ _).symm

/-- Distinct finite sets of primes have distinct products. -/
private lemma prime_finset_prod_injOn (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Set.InjOn (fun D : Finset ℕ => ∏ p ∈ D, p) (P.powerset : Set (Finset ℕ)) := by
  intro D₁ hD₁ D₂ hD₂ heq
  have hD₁p : ∀ p ∈ D₁, p.Prime := fun p hp => hP p (mem_powerset.mp (mem_coe.mp hD₁) hp)
  have hD₂p : ∀ p ∈ D₂, p.Prime := fun p hp => hP p (mem_powerset.mp (mem_coe.mp hD₂) hp)
  dsimp only at heq
  ext p
  constructor
  · intro hp
    have hdvd : p ∣ ∏ q ∈ D₂, q := by rw [← heq]; exact Finset.dvd_prod_of_mem id hp
    obtain ⟨q, hq, hpq⟩ := ((hD₁p p hp).prime.dvd_finsetProd_iff id).mp hdvd
    have hpeq : p = q := ((hD₂p q hq).eq_one_or_self_of_dvd p hpq).resolve_left (hD₁p p hp).ne_one
    rwa [hpeq]
  · intro hp
    have hdvd : p ∣ ∏ q ∈ D₁, q := by rw [heq]; exact Finset.dvd_prod_of_mem id hp
    obtain ⟨q, hq, hpq⟩ := ((hD₂p p hp).prime.dvd_finsetProd_iff id).mp hdvd
    have hpeq : p = q := ((hD₁p q hq).eq_one_or_self_of_dvd p hpq).resolve_left (hD₂p p hp).ne_one
    rwa [hpeq]

/-- Summation by parts identity for Brun's dyadic block exponents. -/
private lemma brun_dyadic_weight_bound (b K : ℕ) :
    ∀ r : ℕ, 1 ≤ r →
      ((2 * b + 2 * K * r : ℝ) / (2 : ℝ) ^ (r - 1)) +
        ∑ i ∈ Icc 1 (r - 1), ((2 * b + 2 * K * i : ℝ) / (2 : ℝ) ^ i) =
      (2 * b + 4 * K : ℝ) - (2 * K : ℝ) / (2 : ℝ) ^ (r - 1) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => simp; ring
  | succ m hm ih =>
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub]
    have hIcc : Icc 1 m = insert m (Icc 1 (m - 1)) := by
      ext i; simp only [mem_Icc, mem_insert]; omega
    have hnotmem : m ∉ Icc 1 (m - 1) := by simp only [mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnotmem]
    have hpow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hm]
    have hsum_eq : ∑ i ∈ Icc 1 (m - 1), ((2 * b + 2 * K * i : ℝ) / (2 : ℝ) ^ i) =
        (2 * b + 4 * K : ℝ) - (2 * K : ℝ) / (2 : ℝ) ^ (m - 1) -
          ((2 * b + 2 * K * m : ℝ) / (2 : ℝ) ^ (m - 1)) := by linarith
    rw [hsum_eq, hpow]
    have h2m : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
    push_cast; field_simp; ring

private lemma geom_half_sum_le_one (r : ℕ) :
    ∑ i ∈ Icc 1 r, ((1 / 2 : ℝ) ^ i) ≤ 1 := by
  have heq : ∀ n : ℕ, ∑ i ∈ Icc 1 n, ((1 / 2 : ℝ) ^ i) = 1 - (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih, pow_succ]; ring
  rw [heq r]
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r := by positivity
  linarith

private lemma half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h1 : Real.exp 1 ≤ (2 : ℝ) ^ 2 := by linarith [Real.exp_one_lt_d9]
  have h2 := Real.log_le_log (Real.exp_pos 1) h1
  rw [Real.log_exp, Real.log_pow] at h2
  push_cast at h2; linarith

/-- Reciprocal prime sum over `(cut i, z]` using `Sec1_Mertens.sum_inv_p_Ioc_le`. -/
private lemma brun_block_recip_sum_le {z i : ℕ} (hz : 16 ≤ z) (hi : 1 ≤ i) :
    let L := Nat.log 2 z + 1
    let c := min z (2 ^ (L / 2 ^ i))
    ∑ q ∈ (Ioc c z).filter Nat.Prime, (q : ℝ)⁻¹ ≤ (4 * CM + 1) + 2 * (i : ℝ) := by
  intro L c
  have hlog2_pos : 0 < Real.log 2 := by linarith [half_le_log_two]
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hL_ge5 : 5 ≤ L := by
    dsimp [L]
    have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by omega : 2 ^ 4 ≤ z)
    omega
  have hc_eq : c = 2 ^ (L / 2 ^ i) := by
    dsimp [c]
    apply min_eq_right
    have hdiv : L / 2 ^ i ≤ L - 1 := by
      have h2i : 2 ≤ 2 ^ i := calc
        2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi
      have hq : L / 2 ^ i ≤ L / 2 := Nat.div_le_div_left h2i (by norm_num)
      omega
    have h1 : 2 ^ (L / 2 ^ i) ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) hdiv
    have h2 : 2 ^ (L - 1) ≤ z := by
      rw [show L - 1 = Nat.log 2 z from Nat.add_sub_cancel _ 1]
      exact Nat.pow_log_le_self 2 (by omega)
    exact h1.trans h2
  have hc_le_z : c ≤ z := min_le_left _ _
  have hz_lt_2L : (z : ℝ) < (2 : ℝ) ^ L := by
    have : z < 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) z
    exact_mod_cast this
  have hlogz_le : Real.log (z : ℝ) ≤ (L : ℝ) * Real.log 2 := by
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
    calc Real.log (z : ℝ) ≤ Real.log ((2 : ℝ) ^ L) := Real.log_le_log hz_pos hz_lt_2L.le
      _ = (L : ℝ) * Real.log 2 := Real.log_pow 2 L
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  by_cases hc2 : 2 ≤ c
  · have hq1 : 1 ≤ L / 2 ^ i := by
      by_contra h0
      push Not at h0
      have h0' : L / 2 ^ i = 0 := Nat.lt_one_iff.mp h0
      rw [h0', pow_zero] at hc_eq
      omega
    have hbase := sum_inv_p_Ioc_le hc2 hc_le_z
    have hlogc_eq : Real.log (c : ℝ) = ((L / 2 ^ i : ℕ) : ℝ) * Real.log 2 := by
      rw [hc_eq]; push_cast; rw [Real.log_pow]
    have hlogc_ge_half : (1 : ℝ) / 2 ≤ Real.log (c : ℝ) := by
      rw [hlogc_eq]
      have h1 : (1 : ℝ) ≤ ((L / 2 ^ i : ℕ) : ℝ) := by exact_mod_cast hq1
      nlinarith [half_le_log_two]
    have hlogc_pos : 0 < Real.log (c : ℝ) := by linarith
    have hratio : Real.log (z : ℝ) / Real.log (c : ℝ) ≤ (2 : ℝ) ^ (i + 1) := by
      rw [div_le_iff₀ hlogc_pos, hlogc_eq]
      have hnat : L ≤ 2 ^ (i + 1) * (L / 2 ^ i) := by
        rw [pow_succ, Nat.mul_assoc]
        have hdm := Nat.div_add_mod L (2 ^ i)
        have hmod := Nat.mod_lt L (Nat.two_pow_pos i)
        have hL_le : L ≤ 2 ^ i * (L / 2 ^ i + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        exact hL_le.trans (Nat.mul_le_mul_left _ (by omega : L / 2 ^ i + 1 ≤ 2 * (L / 2 ^ i)))
      have hnat_r : (L : ℝ) ≤ (2 : ℝ) ^ (i + 1) * ((L / 2 ^ i : ℕ) : ℝ) := by exact_mod_cast hnat
      calc Real.log (z : ℝ) ≤ (L : ℝ) * Real.log 2 := hlogz_le
        _ ≤ ((2 : ℝ) ^ (i + 1) * ((L / 2 ^ i : ℕ) : ℝ)) * Real.log 2 :=
            mul_le_mul_of_nonneg_right hnat_r hlog2_pos.le
        _ = (2 : ℝ) ^ (i + 1) * (((L / 2 ^ i : ℕ) : ℝ) * Real.log 2) := by ring
    have hlog_ratio : Real.log (Real.log (z : ℝ) / Real.log (c : ℝ)) ≤ (i : ℝ) + 1 := by
      calc Real.log (Real.log (z : ℝ) / Real.log (c : ℝ))
          ≤ Real.log ((2 : ℝ) ^ (i + 1)) := Real.log_le_log (div_pos hlogz_pos hlogc_pos) hratio
        _ = ((i + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (i + 1)
        _ ≤ (i : ℝ) + 1 := by push_cast; nlinarith
    have herr : 2 * CM / Real.log (c : ℝ) ≤ 4 * CM := by
      rw [div_le_iff₀ hlogc_pos]; have := CM_pos; nlinarith
    have hi_r : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    linarith
  · push Not at hc2
    have hdiv0 : L / 2 ^ i = 0 := by
      by_contra hne
      have h1 : 1 ≤ L / 2 ^ i := Nat.pos_of_ne_zero hne
      have h2 : 2 ≤ 2 ^ (L / 2 ^ i) := calc
        2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (L / 2 ^ i) := Nat.pow_le_pow_right (by norm_num) h1
      rw [← hc_eq] at h2; omega
    have hL_lt : L < 2 ^ i := (Nat.div_eq_zero_iff.mp hdiv0).resolve_left (Nat.two_pow_pos i).ne'
    have hsub : (Ioc c z).filter Nat.Prime ⊆
        insert 2 ((Ioc 2 z).filter Nat.Prime) := by
      intro q hq
      rw [mem_filter, mem_Ioc] at hq
      rw [mem_insert, mem_filter, mem_Ioc]
      by_cases hq2 : q = 2
      · exact Or.inl hq2
      · have := hq.2.two_le; exact Or.inr ⟨⟨by omega, hq.1.2⟩, hq.2⟩
    have h2_not : 2 ∉ (Ioc 2 z).filter Nat.Prime := by simp
    have hsum_split : ∑ q ∈ (Ioc c z).filter Nat.Prime, (q : ℝ)⁻¹ ≤
        (2 : ℝ)⁻¹ + ∑ q ∈ (Ioc 2 z).filter Nat.Prime, (q : ℝ)⁻¹ := by
      calc ∑ q ∈ (Ioc c z).filter Nat.Prime, (q : ℝ)⁻¹
          ≤ ∑ q ∈ insert 2 ((Ioc 2 z).filter Nat.Prime), (q : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = (2 : ℝ)⁻¹ + ∑ q ∈ (Ioc 2 z).filter Nat.Prime, (q : ℝ)⁻¹ := by
            rw [Finset.sum_insert h2_not]; norm_num
    have hbase := sum_inv_p_Ioc_le (show 2 ≤ 2 by norm_num) (by omega : 2 ≤ z)
    have hratio : Real.log (z : ℝ) / Real.log (2 : ℝ) ≤ (2 : ℝ) ^ i := by
      rw [div_le_iff₀ hlog2_pos]
      have hL_le : (L : ℝ) ≤ (2 : ℝ) ^ i := by exact_mod_cast hL_lt.le
      calc Real.log (z : ℝ) ≤ (L : ℝ) * Real.log 2 := hlogz_le
        _ ≤ (2 : ℝ) ^ i * Real.log 2 := mul_le_mul_of_nonneg_right hL_le hlog2_pos.le
    have hlog_ratio : Real.log (Real.log (z : ℝ) / Real.log (2 : ℝ)) ≤ (i : ℝ) := by
      calc Real.log (Real.log (z : ℝ) / Real.log (2 : ℝ))
          ≤ Real.log ((2 : ℝ) ^ i) := Real.log_le_log (div_pos hlogz_pos hlog2_pos) hratio
        _ = (i : ℝ) * Real.log 2 := Real.log_pow 2 i
        _ ≤ (i : ℝ) := by nlinarith
    have herr : 2 * CM / Real.log (2 : ℝ) ≤ 4 * CM := by
      rw [div_le_iff₀ hlog2_pos]; have := CM_pos; nlinarith [half_le_log_two]
    have hi_r : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    have hcast2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    rw [hcast2] at hbase
    linarith

/-- Product bound for every divisor set `D` retained in Brun's combinatorial sieve. -/
private lemma brun_prod_le {z b K : ℕ} (hz : 16 ≤ z)
    (D : Finset ℕ) (hD_sub : D ⊆ (range (z + 1)).filter Nat.Prime)
    (hD_brun :
      let L := Nat.log 2 z + 1
      let r := Nat.log 2 L + 1
      let cut : ℕ → ℕ := fun i => if i = 0 then z else min z (2 ^ (L / 2 ^ i))
      ∀ i ∈ Icc 1 r, (D ∩ (Ioc (cut i) z).filter Nat.Prime).card ≤ 2 * (b + K * i)) :
    ∏ p ∈ D, p ≤ z ^ (4 * b + 8 * K) := by
  let L := Nat.log 2 z + 1
  let r := Nat.log 2 L + 1
  let cut : ℕ → ℕ := fun i => if i = 0 then z else min z (2 ^ (L / 2 ^ i))
  let P : ℕ → Finset ℕ := fun i => (Ioc (cut i) (cut (i - 1))).filter Nat.Prime
  have hr_ge1 : 1 ≤ r := by dsimp [r]; omega
  have hcut_anti : Antitone cut := by
    intro i j hij
    by_cases hi0 : i = 0
    · subst hi0; dsimp only [cut]; rw [if_pos rfl]; split_ifs
      · exact le_rfl
      · exact min_le_left z _
    · have hj0 : j ≠ 0 := by omega
      dsimp only [cut]; rw [if_neg hi0, if_neg hj0]
      apply min_le_min_left z
      exact Nat.pow_le_pow_right (by norm_num)
        (Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) hij) (Nat.two_pow_pos i))
  have hcut_r : cut r = 1 := by
    dsimp [cut, r]
    have hlt : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) L
    rw [Nat.div_eq_of_lt hlt, pow_zero]
    exact min_eq_right (by omega)
  have hcut_le_pow : ∀ i : ℕ, cut i ≤ 2 ^ (L / 2 ^ i) := by
    intro i; dsimp [cut]; split_ifs with h0
    · subst h0; rw [pow_zero, Nat.div_one]
      exact le_of_lt (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) z)
    · exact min_le_right _ _
  have hP_disj : (Icc 1 r : Set ℕ).PairwiseDisjoint P := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hpi hpj
    have h1 := mem_Ioc.mp (mem_filter.mp hpi).1
    have h2 := mem_Ioc.mp (mem_filter.mp hpj).1
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : cut (j - 1) ≤ cut i := hcut_anti (by omega); omega
    · have : cut (i - 1) ≤ cut j := hcut_anti (by omega); omega
  have hP_union : ∀ k ≤ r, (Icc 1 k).biUnion P = (Ioc (cut k) z).filter Nat.Prime := by
    intro k hk
    induction k with
    | zero => simp [cut]
    | succ m hm =>
      rw [icc_succ_eq_insert (by omega : 1 ≤ m + 1), Finset.biUnion_insert, hm (by omega)]
      ext p
      simp only [P, mem_union, mem_filter, mem_Ioc, Nat.add_sub_cancel]
      have hm1 : cut (m + 1) ≤ cut m := hcut_anti (Nat.le_succ m)
      have hm2 : cut m ≤ z := hcut_anti (Nat.zero_le m)
      constructor
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, h2.trans hm2⟩, hp⟩
        · exact ⟨⟨lt_of_le_of_lt hm1 h1, h2⟩, hp⟩
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hpm : p ≤ cut m
        · exact Or.inl ⟨⟨h1, hpm⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
  have hD_part : D = (Icc 1 r).biUnion (fun i => D ∩ P i) := by
    have hfull : (range (z + 1)).filter Nat.Prime = (Icc 1 r).biUnion P := by
      rw [hP_union r le_rfl, hcut_r]
      ext p; simp only [mem_filter, mem_range, mem_Ioc]
      constructor
      · rintro ⟨hpz, hpp⟩; exact ⟨⟨hpp.one_lt, by omega⟩, hpp⟩
      · rintro ⟨⟨_, hpz⟩, hpp⟩; exact ⟨by omega, hpp⟩
    rw [← Finset.inter_biUnion, ← hfull, Finset.inter_eq_left.mpr hD_sub]
  have hDP_disj : (Icc 1 r : Set ℕ).PairwiseDisjoint (fun i => D ∩ P i) := by
    intro i hi j hj hij
    rw [Function.onFun]
    exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hP_disj hi hj hij)
  have hprod_bound : ∏ p ∈ D, p ≤ 2 ^ (∑ i ∈ Icc 1 r, (D ∩ P i).card * (L / 2 ^ (i - 1))) := by
    conv_lhs => rw [hD_part]
    rw [Finset.prod_biUnion hDP_disj, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod' fun i _ => ?_
    calc ∏ p ∈ D ∩ P i, p ≤ ∏ _p ∈ D ∩ P i, 2 ^ (L / 2 ^ (i - 1)) := by
          refine Finset.prod_le_prod' fun p hp => ?_
          have hp_le : p ≤ cut (i - 1) := (mem_Ioc.mp (mem_filter.mp (mem_inter.mp hp).2).1).2
          exact hp_le.trans (hcut_le_pow (i - 1))
      _ = (2 ^ (L / 2 ^ (i - 1))) ^ (D ∩ P i).card := Finset.prod_const _
      _ = 2 ^ ((D ∩ P i).card * (L / 2 ^ (i - 1))) := by rw [← pow_mul, Nat.mul_comm]
  let N : ℕ → ℝ := fun k => ((D ∩ (Ioc (cut k) z).filter Nat.Prime).card : ℝ)
  have hN0 : N 0 = 0 := by simp [N, cut]
  have hN_step : ∀ i ∈ Icc 1 r, ((D ∩ P i).card : ℝ) = N i - N (i - 1) := by
    intro i hi
    have hi' := mem_Icc.mp hi
    have hdisj_i : Disjoint (D ∩ (Ioc (cut (i - 1)) z).filter Nat.Prime) (D ∩ P i) := by
      rw [← hP_union (i - 1) (by omega), Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (mem_inter.mp hp1).2
      have h2 := (mem_inter.mp hp2).2
      rw [mem_biUnion] at h1
      obtain ⟨j, hj, hpj⟩ := h1
      have hj' := mem_Icc.mp hj
      exact Finset.disjoint_left.mp
        (hP_disj (mem_coe.mpr (mem_Icc.mpr ⟨hj'.1, by omega⟩)) (mem_coe.mpr hi) (by omega)) hpj h2
    have hunion_i : D ∩ (Ioc (cut i) z).filter Nat.Prime =
        (D ∩ (Ioc (cut (i - 1)) z).filter Nat.Prime) ∪ (D ∩ P i) := by
      rw [← hP_union i hi'.2, ← hP_union (i - 1) (by omega)]
      have hIcc : Icc 1 i = insert i (Icc 1 (i - 1)) := by
        ext j; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, Finset.biUnion_insert, Finset.inter_union_distrib_left, Finset.union_comm]
    have hcard_add : (D ∩ (Ioc (cut i) z).filter Nat.Prime).card =
        (D ∩ (Ioc (cut (i - 1)) z).filter Nat.Prime).card + (D ∩ P i).card := by
      rw [hunion_i, Finset.card_union_of_disjoint hdisj_i]
    have hcard_r : N i = N (i - 1) + ((D ∩ P i).card : ℝ) := by
      dsimp [N]; exact_mod_cast hcard_add
    linarith
  have hN_le : ∀ i ∈ Icc 1 r, N i ≤ (2 * b + 2 * K * i : ℝ) := by
    intro i hi
    have hle_r : N i ≤ ((2 * (b + K * i) : ℕ) : ℝ) := by dsimp [N]; exact_mod_cast hD_brun i hi
    push_cast at hle_r; linarith
  have hexp_real : ((∑ i ∈ Icc 1 r, (D ∩ P i).card * (L / 2 ^ (i - 1)) : ℕ) : ℝ) ≤
      ((2 * b + 4 * K) * L : ℝ) := by
    push_cast
    have h1 : ∑ i ∈ Icc 1 r, ((D ∩ P i).card : ℝ) * ((L / 2 ^ (i - 1) : ℕ) : ℝ) ≤
        ∑ i ∈ Icc 1 r, (N i - N (i - 1)) * ((L : ℝ) / (2 : ℝ) ^ (i - 1)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [hN_step i hi]
      have hnn : 0 ≤ N i - N (i - 1) := by rw [← hN_step i hi]; exact Nat.cast_nonneg _
      have hdiv : ((L / 2 ^ (i - 1) : ℕ) : ℝ) ≤ (L : ℝ) / (2 : ℝ) ^ (i - 1) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self L (2 ^ (i - 1))
      exact mul_le_mul_of_nonneg_left hdiv hnn
    have hsbp : ∑ i ∈ Icc 1 r, (N i - N (i - 1)) * ((L : ℝ) / (2 : ℝ) ^ (i - 1)) =
        (L : ℝ) * (N r / (2 : ℝ) ^ (r - 1) + ∑ i ∈ Icc 1 (r - 1), N i / (2 : ℝ) ^ i) := by
      have htele : ∀ n : ℕ, 1 ≤ n →
          ∑ i ∈ Icc 1 n, (N i - N (i - 1)) * ((L : ℝ) / (2 : ℝ) ^ (i - 1)) =
          (L : ℝ) * (N n / (2 : ℝ) ^ (n - 1) + ∑ i ∈ Icc 1 (n - 1), N i / (2 : ℝ) ^ i) := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => simp [hN0]; ring
        | succ m hm ih =>
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih]
          rw [show m + 1 - 1 = m by omega]
          have hIcc : Icc 1 m = insert m (Icc 1 (m - 1)) := by
            ext i; simp only [mem_Icc, mem_insert]; omega
          have hnotmem : m ∉ Icc 1 (m - 1) := by simp only [mem_Icc]; omega
          rw [hIcc, Finset.sum_insert hnotmem]
          have hpow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hm]
          rw [hpow]
          have h2m : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
          field_simp; ring
      exact htele r hr_ge1
    have h2 : N r / (2 : ℝ) ^ (r - 1) + ∑ i ∈ Icc 1 (r - 1), N i / (2 : ℝ) ^ i ≤
        (2 * b + 4 * K : ℝ) := by
      have hterm1 : N r / (2 : ℝ) ^ (r - 1) ≤ (2 * b + 2 * K * r : ℝ) / (2 : ℝ) ^ (r - 1) :=
        div_le_div_of_nonneg_right (hN_le r (mem_Icc.mpr ⟨hr_ge1, le_rfl⟩)) (by positivity)
      have hterm2 : ∑ i ∈ Icc 1 (r - 1), N i / (2 : ℝ) ^ i ≤
          ∑ i ∈ Icc 1 (r - 1), (2 * b + 2 * K * i : ℝ) / (2 : ℝ) ^ i := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := mem_Icc.mp hi
        exact div_le_div_of_nonneg_right (hN_le i (mem_Icc.mpr ⟨hi'.1, by omega⟩)) (by positivity)
      have hident := brun_dyadic_weight_bound b K r hr_ge1
      have hKnn : (0 : ℝ) ≤ (2 * K : ℝ) / (2 : ℝ) ^ (r - 1) := by positivity
      linarith
    calc ∑ i ∈ Icc 1 r, ((D ∩ P i).card : ℝ) * ((L / 2 ^ (i - 1) : ℕ) : ℝ)
        ≤ (L : ℝ) * (N r / (2 : ℝ) ^ (r - 1) + ∑ i ∈ Icc 1 (r - 1), N i / (2 : ℝ) ^ i) :=
          h1.trans_eq hsbp
      _ ≤ (L : ℝ) * (2 * b + 4 * K : ℝ) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg L)
      _ = ((2 * b + 4 * K) * L : ℝ) := by ring
  have hexp_nat : ∑ i ∈ Icc 1 r, (D ∩ P i).card * (L / 2 ^ (i - 1)) ≤ (2 * b + 4 * K) * L := by
    exact_mod_cast hexp_real
  have h2L_le : 2 ^ L ≤ z ^ 2 := by
    have h1 : 2 ^ (Nat.log 2 z) ≤ z := Nat.pow_log_le_self 2 (by omega)
    dsimp [L]; rw [pow_succ, sq]; nlinarith
  calc ∏ p ∈ D, p ≤ 2 ^ (∑ i ∈ Icc 1 r, (D ∩ P i).card * (L / 2 ^ (i - 1))) := hprod_bound
    _ ≤ 2 ^ ((2 * b + 4 * K) * L) := Nat.pow_le_pow_right (by norm_num) hexp_nat
    _ = (2 ^ L) ^ (2 * b + 4 * K) := by rw [Nat.mul_comm, pow_mul]
    _ ≤ (z ^ 2) ^ (2 * b + 4 * K) := Nat.pow_le_pow_left h2L_le _
    _ = z ^ (4 * b + 8 * K) := by rw [← pow_mul]; congr 1; ring

/-- Explicit parameters for the unified exponential Brun sieve. -/
noncomputable def kBrun0 : ℕ := ⌈2 + Real.exp 1⌉₊
noncomputable def kBrun : ℕ := kBrun0 + 1
noncomputable def aBrun : ℝ := (kBrun0 : ℝ) * (4 * CM + 1)
noncomputable def sBrun : ℕ := 16 * kBrun + 12
noncomputable def cBrun : ℝ := Real.exp (aBrun + 4 * (kBrun : ℝ) + 3) + 1

lemma cBrun_pos : 0 < cBrun := by
  unfold cBrun; positivity

lemma sBrun_ge_twelve : 12 ≤ sBrun := by
  unfold sBrun; omega

/-- Sieved count in `[1, y]` avoiding `a p (mod p)` for all primes `p ≤ z`. -/
def sievedCount (y z : ℕ) (a : ℕ → ℕ) : ℕ :=
  ((Icc 1 y).filter fun m => ∀ p ≤ z, p.Prime → ¬ (m ≡ a p [MOD p])).card

/-- Euler product up to `z`. -/
noncomputable def Vprod (z : ℕ) : ℝ :=
  ∏ p ∈ (range (z + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹)

set_option maxHeartbeats 800000 in
/-- Unified one-sided exponential Brun bound (`upper = true` gives upper bound, `upper = false`
gives lower bound). -/
private lemma brun_sieve_one_sided (upper : Bool) {z y : ℕ} {s : ℝ}
    (hz16 : 16 ≤ z) (hs : (sBrun : ℝ) ≤ s) (hzy : (z : ℝ) ^ s ≤ (y : ℝ)) (a : ℕ → ℕ) :
    let sgn : ℝ := if upper then 1 else -1
    sgn * ((sievedCount y z a : ℝ) - (y : ℝ) * Vprod z) ≤
      cBrun * Real.exp (-s / 4) * ((y : ℝ) * Vprod z) := by
  intro sgn
  have hK0 : 2 + Real.exp 1 ≤ (kBrun0 : ℝ) := Nat.le_ceil _
  let K := kBrun
  let A := aBrun
  let sNat := ⌊s⌋₊
  have hsNat_ge : sBrun ≤ sNat := Nat.le_floor hs
  have hsNat_le_s : (sNat : ℝ) ≤ s := Nat.floor_le (by have := sBrun_ge_twelve; linarith [show (12 : ℝ) ≤ (sBrun : ℝ) by exact_mod_cast this])
  have hs_lt_succ : s < (sNat : ℝ) + 1 := Nat.lt_floor_add_one s
  let b : ℕ := (sNat - 16 * K - 4) / 8
  have hb1 : 1 ≤ b := by
    dsimp [b, K]
    exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 8)).mpr (by unfold sBrun at hsNat_ge; omega)
  have hs_lo : 8 * b + 16 * K + 4 ≤ sNat := by
    have hmul : b * 8 ≤ sNat - 16 * K - 4 := Nat.div_mul_le_self (sNat - 16 * K - 4) 8
    unfold sBrun at hsNat_ge; dsimp [K] at *; omega
  have hs_hi : sNat ≤ 8 * b + 16 * K + 11 := by
    have hdm : b * 8 + (sNat - 16 * K - 4) % 8 = sNat - 16 * K - 4 := by
      dsimp [b]; rw [Nat.mul_comm]; exact Nat.div_add_mod _ 8
    have hlt : (sNat - 16 * K - 4) % 8 < 8 := Nat.mod_lt _ (by norm_num)
    unfold sBrun at hsNat_ge; dsimp [K] at *; omega
  let P_all := (range (z + 1)).filter Nat.Prime
  let L := Nat.log 2 z + 1
  let r := Nat.log 2 L + 1
  let cut : ℕ → ℕ := fun i => if i = 0 then z else min z (2 ^ (L / 2 ^ i))
  let P : ℕ → Finset ℕ := fun i => (Ioc (cut i) (cut (i - 1))).filter Nat.Prime
  let Q : ℕ → Finset ℕ := fun i => (Ioc (cut i) z).filter Nat.Prime
  let bf : ℕ → ℕ := fun i => b + K * i
  have hr_ge1 : 1 ≤ r := by dsimp [r]; omega
  have hcut_anti : Antitone cut := by
    intro i j hij
    by_cases hi0 : i = 0
    · subst hi0; dsimp only [cut]; rw [if_pos rfl]; split_ifs
      · exact le_rfl
      · exact min_le_left z _
    · have hj0 : j ≠ 0 := by omega
      dsimp only [cut]; rw [if_neg hi0, if_neg hj0]
      apply min_le_min_left z
      exact Nat.pow_le_pow_right (by norm_num)
        (Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) hij) (Nat.two_pow_pos i))
  have hcut_r : cut r = 1 := by
    dsimp [cut, r]
    have hlt : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) L
    rw [Nat.div_eq_of_lt hlt, pow_zero]
    exact min_eq_right (by omega)
  have hP_disj : ∀ i j, 1 ≤ i → 1 ≤ j → i ≠ j → Disjoint (P i) (P j) := by
    intro i j _ _ hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    have h1 := mem_Ioc.mp (mem_filter.mp hpi).1
    have h2 := mem_Ioc.mp (mem_filter.mp hpj).1
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : cut (j - 1) ≤ cut i := hcut_anti (by omega); omega
    · have : cut (i - 1) ≤ cut j := hcut_anti (by omega); omega
  have hQ_eq : ∀ k ≤ r, (Icc 1 k).biUnion P = Q k := by
    intro k hk
    induction k with
    | zero => simp [Q, cut]
    | succ m hm =>
      rw [icc_succ_eq_insert (by omega : 1 ≤ m + 1), Finset.biUnion_insert, hm (by omega)]
      ext p
      simp only [P, Q, mem_union, mem_filter, mem_Ioc, Nat.add_sub_cancel]
      have hm1 : cut (m + 1) ≤ cut m := hcut_anti (Nat.le_succ m)
      have hm2 : cut m ≤ z := hcut_anti (Nat.zero_le m)
      constructor
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, h2.trans hm2⟩, hp⟩
        · exact ⟨⟨lt_of_le_of_lt hm1 h1, h2⟩, hp⟩
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hpm : p ≤ cut m
        · exact Or.inl ⟨⟨h1, hpm⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
  have hP_all_eq : P_all = (Icc 1 r).biUnion P := by
    rw [hQ_eq r le_rfl]
    dsimp [P_all, Q]; rw [hcut_r]
    ext p; simp only [mem_filter, mem_range, mem_Ioc]
    constructor
    · rintro ⟨hpz, hpp⟩; exact ⟨⟨hpp.one_lt, by omega⟩, hpp⟩
    · rintro ⟨⟨_, hpz⟩, hpp⟩; exact ⟨by omega, hpp⟩
  let D_brun := P_all.powerset.filter (brunPred upper Q bf r)
  -- Step 1: Pointwise Brun bound summed over `m ∈ Icc 1 y`.
  have hstep1 :
      sgn * (sievedCount y z a : ℝ) ≤
      sgn * ∑ D ∈ D_brun, (-1 : ℝ) ^ D.card *
        (((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ) := by
    let B : ℕ → Finset ℕ := fun m => P_all.filter (fun p => m ≡ a p [MOD p])
    have hsurv : (sievedCount y z a : ℝ) = ∑ m ∈ Icc 1 y, (if B m = ∅ then (1 : ℝ) else 0) := by
      unfold sievedCount
      rw [Finset.sum_boole]
      congr 2; ext m
      simp only [B, P_all, mem_filter, Finset.eq_empty_iff_forall_notMem, mem_range]
      refine and_congr_right fun _ => ?_
      constructor
      · intro h p ⟨⟨hpz, hpp⟩, hmod⟩; exact h p (by omega) hpp hmod
      · intro h p hpz hpp hmod; exact h p ⟨⟨by omega, hpp⟩, hmod⟩
    have hswap :
        ∑ D ∈ D_brun, (-1 : ℝ) ^ D.card *
          (((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ) =
        ∑ m ∈ Icc 1 y, ∑ D ∈ D_brun,
          if ∀ p ∈ D, m ≡ a p [MOD p] then (-1 : ℝ) ^ D.card else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_comm]
    rw [hsurv, hswap, ← sub_nonneg, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_nonneg fun m _ => ?_
    have hBm_sub : B m ⊆ (Icc 1 r).biUnion P := by rw [← hP_all_eq]; exact Finset.filter_subset _ _
    have hfilt_eq : D_brun.filter (fun D => ∀ p ∈ D, m ≡ a p [MOD p]) =
        (B m).powerset.filter (brunPred upper (fun k => (Icc 1 k).biUnion P) bf r) := by
      ext D
      simp only [D_brun, B, brunPred, mem_filter, mem_powerset]
      constructor
      · rintro ⟨⟨hDP, hDb⟩, hDm⟩
        refine ⟨fun p hp => mem_filter.mpr ⟨hDP hp, hDm p hp⟩, fun i hi => ?_⟩
        rw [hQ_eq i (mem_Icc.mp hi).2]; exact hDb i hi
      · rintro ⟨hDB, hDb⟩
        refine ⟨⟨fun p hp => (mem_filter.mp (hDB hp)).1, fun i hi => ?_⟩,
          fun p hp => (mem_filter.mp (hDB hp)).2⟩
        rw [← hQ_eq i (mem_Icc.mp hi).2]; exact hDb i hi
    rw [← Finset.sum_filter, hfilt_eq]
    exact brun_pointwise upper P bf (by dsimp [bf]; omega)
      (fun i _ => by dsimp [bf]; rw [Nat.mul_succ]; omega) hP_disj r (B m) hBm_sub
  -- Step 2: CRT approximation for every retained divisor `D ∈ D_brun`.
  have hstep2 :
      sgn * ∑ D ∈ D_brun, (-1 : ℝ) ^ D.card *
        (((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ) ≤
      sgn * ((y : ℝ) * ∑ D ∈ D_brun, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹)) +
        (D_brun.card : ℝ) := by
    have hdiff :
        |∑ D ∈ D_brun, (-1 : ℝ) ^ D.card *
          ((((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ) -
            (y : ℝ) * (∏ p ∈ D, (p : ℝ)⁻¹))| ≤ (D_brun.card : ℝ) := by
      calc |∑ D ∈ D_brun, (-1 : ℝ) ^ D.card *
              ((((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ) -
                (y : ℝ) * (∏ p ∈ D, (p : ℝ)⁻¹))|
          ≤ ∑ D ∈ D_brun, |(-1 : ℝ) ^ D.card *
              ((((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ) -
                (y : ℝ) * (∏ p ∈ D, (p : ℝ)⁻¹))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _D ∈ D_brun, (1 : ℝ) := by
            refine Finset.sum_le_sum fun D hD => ?_
            have hDp : ∀ p ∈ D, p.Prime := fun p hp =>
              (mem_filter.mp (mem_powerset.mp (mem_filter.mp hD).1 hp)).2
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            exact crt_count_sub_div_le_one hDp a y
        _ = (D_brun.card : ℝ) := by simp
    have hrew : ∑ D ∈ D_brun, (-1 : ℝ) ^ D.card *
          ((((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ) -
            (y : ℝ) * (∏ p ∈ D, (p : ℝ)⁻¹)) =
        (∑ D ∈ D_brun, (-1 : ℝ) ^ D.card *
          (((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ)) -
        (y : ℝ) * ∑ D ∈ D_brun, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew] at hdiff
    have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; cases upper <;> norm_num
    have hmul_abs : |sgn * ((∑ D ∈ D_brun, (-1 : ℝ) ^ D.card *
          (((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ)) -
        (y : ℝ) * ∑ D ∈ D_brun, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹))| ≤ (D_brun.card : ℝ) := by
      rw [abs_mul, hsgn_abs, one_mul]; exact hdiff
    have hmul := (abs_le.mp hmul_abs).2
    linarith
  -- Step 3: Bound the truncation tail `|Vprod z - ∑_{D ∈ D_brun} (-1)^|D| w(D)|`.
  have hVz_pos : 0 < Vprod z := eulerProd_pos _ fun _ hp => (mem_filter.mp hp).2
  have htrunc :
      |Vprod z - ∑ D ∈ D_brun, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹)| ≤
        Real.exp (A - 2 * (b : ℝ)) * Vprod z := by
    have hsub_D : D_brun ⊆ P_all.powerset := Finset.filter_subset _ _
    let Bad : ℕ → Finset (Finset ℕ) := fun i =>
      P_all.powerset.filter fun D =>
        brunPredIco upper Q bf i D ∧ brunCap upper bf i + 1 ≤ (D ∩ Q i).card
    have hBad_pw : (Icc 1 r : Set ℕ).PairwiseDisjoint Bad := by
      intro i hi j hj hij
      rw [Function.onFun, Finset.disjoint_left]
      intro D hDi hDj
      have h1 := (mem_filter.mp hDi).2
      have h2 := (mem_filter.mp hDj).2
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have := h2.1 i (mem_Ico.mpr ⟨(mem_Icc.mp hi).1, hlt⟩); omega
      · have := h1.1 j (mem_Ico.mpr ⟨(mem_Icc.mp hj).1, hgt⟩); omega
    have hBad_eq : P_all.powerset \ D_brun = (Icc 1 r).biUnion Bad := by
      ext D
      simp only [Finset.mem_sdiff, mem_biUnion, D_brun, Bad, mem_filter]
      simp only [brunPred, brunPredIco]
      constructor
      · rintro ⟨hDP, hnot⟩
        let S := (Icc 1 r).filter fun i => brunCap upper bf i + 1 ≤ (D ∩ Q i).card
        have hS_ne : S.Nonempty := by
          by_contra hnone
          rw [Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem] at hnone
          refine hnot ⟨hDP, fun i hi => ?_⟩
          have hni := hnone i
          simp only [S, mem_filter, hi, true_and, not_le] at hni; omega
        let i := S.min' hS_ne
        have hi_p := mem_filter.mp (Finset.min'_mem S hS_ne)
        refine ⟨i, hi_p.1, hDP, fun j hj => ?_, hi_p.2⟩
        have hj' := mem_Ico.mp hj
        have hj_not : j ∉ S := fun hjS => (not_le_of_gt hj'.2) (Finset.min'_le S j hjS)
        have hj_icc : j ∈ Icc 1 r := mem_Icc.mpr ⟨hj'.1, hj'.2.le.trans (mem_Icc.mp hi_p.1).2⟩
        simp only [S, mem_filter, hj_icc, true_and, not_le] at hj_not; omega
      · rintro ⟨i, hi, hDP, _, hviol⟩
        refine ⟨hDP, fun h => ?_⟩
        have hle := h.2 i hi; omega
    have hdiff_eq : Vprod z - ∑ D ∈ D_brun, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹) =
        ∑ i ∈ Icc 1 r, ∑ D ∈ Bad i, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹) := by
      rw [show Vprod z = ∑ D ∈ P_all.powerset, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹) from
        eulerProd_eq_powerset_sum P_all, ← Finset.sum_sdiff hsub_D, add_sub_cancel_right,
        hBad_eq, Finset.sum_biUnion hBad_pw]
    rw [hdiff_eq]
    have hterm_i : ∀ i ∈ Icc 1 r,
        |∑ D ∈ Bad i, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹)| ≤
          Real.exp (A - 2 * (b : ℝ)) * ((1 / 2 : ℝ) ^ i) * Vprod z := by
      intro i hi
      have hi' := mem_Icc.mp hi
      let P_lo := (range (cut i + 1)).filter Nat.Prime
      have hQP_disj : Disjoint (Q i) P_lo := by
        rw [Finset.disjoint_left]
        intro p hpQ hpL
        have h1 := (mem_Ioc.mp (mem_filter.mp hpQ).1).1
        have h2 := mem_range.mp (mem_filter.mp hpL).1
        omega
      have hQP_union : Q i ∪ P_lo = P_all := by
        ext p
        simp only [Q, P_lo, P_all, mem_union, mem_filter, mem_Ioc, mem_range]
        have hcz : cut i ≤ z := hcut_anti (Nat.zero_le i)
        constructor
        · rintro (⟨⟨_, h2⟩, hp⟩ | ⟨h1, hp⟩) <;> exact ⟨by omega, hp⟩
        · rintro ⟨h1, hp⟩
          by_cases hpc : p ≤ cut i
          · exact Or.inr ⟨by omega, hp⟩
          · exact Or.inl ⟨⟨by omega, by omega⟩, hp⟩
      let A_i := (Q i).powerset.filter fun D₁ =>
        brunPredIco upper Q bf i D₁ ∧ brunCap upper bf i + 1 ≤ D₁.card
      have hfac : ∑ D ∈ Bad i, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹) =
          (∑ D₁ ∈ A_i, (-1 : ℝ) ^ D₁.card * (∏ p ∈ D₁, (p : ℝ)⁻¹)) * Vprod (cut i) := by
        rw [show Vprod (cut i) = ∑ D₂ ∈ P_lo.powerset, (-1 : ℝ) ^ D₂.card * (∏ p ∈ D₂, (p : ℝ)⁻¹) from
          eulerProd_eq_powerset_sum P_lo, Finset.sum_mul_sum, ← Finset.sum_product']
        refine (Finset.sum_nbij (fun x : Finset ℕ × Finset ℕ => x.1 ∪ x.2) ?_ ?_ ?_ ?_).symm
        · intro x hx
          rw [mem_product] at hx
          obtain ⟨hD₁, hD₂⟩ := hx
          have hD₁p := mem_filter.mp hD₁
          have hD₁Q : x.1 ⊆ Q i := mem_powerset.mp hD₁p.1
          have hD₂L : x.2 ⊆ P_lo := mem_powerset.mp hD₂
          refine mem_filter.mpr ⟨mem_powerset.mpr ?_, fun j hj => ?_, ?_⟩
          · rw [← hQP_union]; exact Finset.union_subset_union hD₁Q hD₂L
          · have hj' := mem_Ico.mp hj
            have hQj_sub : Q j ⊆ Q i := by
              intro p hp
              rw [mem_filter, mem_Ioc] at hp ⊢
              have : cut i ≤ cut j := hcut_anti hj'.2.le
              exact ⟨⟨lt_of_le_of_lt this hp.1.1, hp.1.2⟩, hp.2⟩
            have hdisj2 : Disjoint x.2 (Q j) := Disjoint.mono hD₂L hQj_sub hQP_disj.symm
            rw [Finset.union_inter_distrib_right,
              Finset.disjoint_iff_inter_eq_empty.mp hdisj2, Finset.union_empty]
            exact hD₁p.2.1 j hj
          · have hdisj2 : Disjoint x.2 (Q i) := Disjoint.mono_left hD₂L hQP_disj.symm
            rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hD₁Q,
              Finset.disjoint_iff_inter_eq_empty.mp hdisj2, Finset.union_empty]
            exact hD₁p.2.2
        · intro x hx y hy hxy
          rw [mem_coe, mem_product] at hx hy
          have hx1 : x.1 ⊆ Q i := mem_powerset.mp (mem_filter.mp hx.1).1
          have hx2 : x.2 ⊆ P_lo := mem_powerset.mp hx.2
          have hy1 : y.1 ⊆ Q i := mem_powerset.mp (mem_filter.mp hy.1).1
          have hy2 : y.2 ⊆ P_lo := mem_powerset.mp hy.2
          have heq1 : x.1 = y.1 := by
            have := congrArg (· ∩ Q i) hxy
            simpa only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hx1,
              Finset.inter_eq_left.mpr hy1,
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hx2 hQP_disj.symm),
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hy2 hQP_disj.symm),
              Finset.union_empty] using this
          have heq2 : x.2 = y.2 := by
            have := congrArg (· ∩ P_lo) hxy
            simpa only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hx2,
              Finset.inter_eq_left.mpr hy2,
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hx1 hQP_disj),
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hy1 hQP_disj),
              Finset.empty_union] using this
          exact Prod.ext heq1 heq2
        · intro D hD
          rw [mem_coe] at hD
          have hDp := mem_filter.mp hD
          have hDP : D ⊆ P_all := mem_powerset.mp hDp.1
          let D₁ := D ∩ Q i
          let D₂ := D ∩ P_lo
          have hDeq : D₁ ∪ D₂ = D := by
            rw [← Finset.inter_union_distrib_left, hQP_union, Finset.inter_eq_left.mpr hDP]
          have hD₁mem : D₁ ∈ A_i := by
            refine mem_filter.mpr ⟨mem_powerset.mpr Finset.inter_subset_right, fun j hj => ?_, hDp.2.2⟩
            have hj' := mem_Ico.mp hj
            have hQj_sub : Q j ⊆ Q i := by
              intro p hp
              rw [mem_filter, mem_Ioc] at hp ⊢
              have : cut i ≤ cut j := hcut_anti hj'.2.le
              exact ⟨⟨lt_of_le_of_lt this hp.1.1, hp.1.2⟩, hp.2⟩
            dsimp [D₁]; rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hQj_sub]
            exact hDp.2.1 j hj
          exact ⟨(D₁, D₂), mem_coe.mpr (mem_product.mpr ⟨hD₁mem, mem_powerset.mpr Finset.inter_subset_right⟩), hDeq⟩
        · intro x hx
          rw [mem_product] at hx
          have hx1 : x.1 ⊆ Q i := mem_powerset.mp (mem_filter.mp hx.1).1
          have hx2 : x.2 ⊆ P_lo := mem_powerset.mp hx.2
          have hdisj : Disjoint x.1 x.2 := Disjoint.mono hx1 hx2 hQP_disj
          rw [Finset.card_union_of_disjoint hdisj, pow_add, Finset.prod_union hdisj]; ring
      have hVcut_pos : 0 < Vprod (cut i) := eulerProd_pos _ fun _ hp => (mem_filter.mp hp).2
      rw [hfac, abs_mul, abs_of_pos hVcut_pos]
      have hAi_le : |∑ D₁ ∈ A_i, (-1 : ℝ) ^ D₁.card * (∏ p ∈ D₁, (p : ℝ)⁻¹)| ≤
          ∑ D₁ ∈ (Q i).powerset.filter (fun D₁ => 2 * bf i ≤ D₁.card),
            (∏ p ∈ D₁, (p : ℝ)⁻¹) := by
        calc |∑ D₁ ∈ A_i, (-1 : ℝ) ^ D₁.card * (∏ p ∈ D₁, (p : ℝ)⁻¹)|
            ≤ ∑ D₁ ∈ A_i, |(-1 : ℝ) ^ D₁.card * (∏ p ∈ D₁, (p : ℝ)⁻¹)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ D₁ ∈ A_i, (∏ p ∈ D₁, (p : ℝ)⁻¹) := by
              refine Finset.sum_congr rfl fun D₁ _ => ?_
              rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                abs_of_nonneg (Finset.prod_nonneg fun _ _ => by positivity)]
          _ ≤ ∑ D₁ ∈ (Q i).powerset.filter (fun D₁ => 2 * bf i ≤ D₁.card),
                (∏ p ∈ D₁, (p : ℝ)⁻¹) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
                Finset.prod_nonneg fun _ _ => by positivity)
              intro D₁ hD₁
              have h := mem_filter.mp hD₁
              have hbf1 : 1 ≤ bf i := by dsimp [bf]; omega
              have hge : 2 * bf i ≤ brunCap upper bf i + 1 := by
                cases upper <;> dsimp [brunCap] <;> omega
              exact mem_filter.mpr ⟨h.1, hge.trans h.2.2⟩
      let S_i := ∑ q ∈ Q i, (q : ℝ)⁻¹
      have hV_ratio : Vprod (cut i) ≤ Real.exp (2 * S_i) * Vprod z := by
        have hVsplit : Vprod z = Vprod (cut i) * ∏ q ∈ Q i, (1 - (q : ℝ)⁻¹) := by
          dsimp [Vprod]
          rw [show (range (z + 1)).filter Nat.Prime = Q i ∪ P_lo from hQP_union.symm,
            Finset.prod_union hQP_disj, mul_comm]
        have hQprod_pos : 0 < ∏ q ∈ Q i, (1 - (q : ℝ)⁻¹) :=
          eulerProd_pos _ fun _ hq => (mem_filter.mp hq).2
        have hQinv : (∏ q ∈ Q i, (1 - (q : ℝ)⁻¹))⁻¹ ≤ Real.exp (2 * S_i) := by
          rw [← Finset.prod_inv_distrib, Finset.mul_sum, Real.exp_sum]
          apply Finset.prod_le_prod
          · intro q hq
            have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (mem_filter.mp hq).2.two_le
            have hinv : (q : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hq2
            exact inv_nonneg.mpr (by linarith)
          · intro q hq; exact one_sub_inv_inv_le_exp_two (mem_filter.mp hq).2.two_le
        rw [hVsplit]
        calc Vprod (cut i) = Vprod (cut i) * ((∏ q ∈ Q i, (1 - (q : ℝ)⁻¹))⁻¹ *
              (∏ q ∈ Q i, (1 - (q : ℝ)⁻¹))) := by rw [inv_mul_cancel₀ hQprod_pos.ne', mul_one]
          _ ≤ Vprod (cut i) * (Real.exp (2 * S_i) * (∏ q ∈ Q i, (1 - (q : ℝ)⁻¹))) := by
              gcongr
          _ = Real.exp (2 * S_i) * (Vprod (cut i) * ∏ q ∈ Q i, (1 - (q : ℝ)⁻¹)) := by ring
      have hS_i : S_i ≤ (4 * CM + 1) + 2 * (i : ℝ) := by
        have hcut_eq : cut i = min z (2 ^ (L / 2 ^ i)) := if_neg (by omega)
        dsimp [S_i, Q]; rw [hcut_eq]; exact brun_block_recip_sum_le hz16 hi'.1
      have htail := brun_tail_bound (Q i) (2 * bf i)
      have hcomb_exp : -(2 * bf i : ℕ) + Real.exp 1 * S_i + 2 * S_i ≤
          A - 2 * (b : ℝ) - 2 * (i : ℝ) := by
        have hS_nn : 0 ≤ S_i := Finset.sum_nonneg fun _ _ => by positivity
        have h1 : (2 + Real.exp 1) * S_i ≤ (kBrun0 : ℝ) * ((4 * CM + 1) + 2 * (i : ℝ)) :=
          mul_le_mul hK0 hS_i hS_nn (by positivity)
        have hbf_cast : ((2 * bf i : ℕ) : ℝ) = 2 * (b : ℝ) + 2 * ((kBrun0 : ℝ) + 1) * (i : ℝ) := by
          dsimp [bf, K, kBrun]; push_cast; ring
        rw [hbf_cast]
        dsimp [A, aBrun]; linarith
      have hexp_half : Real.exp (-2 * (i : ℝ)) ≤ (1 / 2 : ℝ) ^ i := by
        have h2e : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
        have he_le : Real.exp (-2 : ℝ) ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h2e
        have hpow : Real.exp (-2 * (i : ℝ)) = (Real.exp (-2 : ℝ)) ^ i := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [hpow]; exact pow_le_pow_left₀ (by positivity) he_le i
      calc |∑ D₁ ∈ A_i, (-1 : ℝ) ^ D₁.card * (∏ p ∈ D₁, (p : ℝ)⁻¹)| * Vprod (cut i)
          ≤ Real.exp (-(2 * bf i : ℕ) + Real.exp 1 * S_i) * (Real.exp (2 * S_i) * Vprod z) :=
            mul_le_mul (hAi_le.trans htail) hV_ratio
              (eulerProd_pos _ fun _ hp => (mem_filter.mp hp).2).le (by positivity)
        _ = Real.exp (-(2 * bf i : ℕ) + Real.exp 1 * S_i + 2 * S_i) * Vprod z := by
            rw [← mul_assoc, ← Real.exp_add]
        _ ≤ Real.exp (A - 2 * (b : ℝ) - 2 * (i : ℝ)) * Vprod z :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hcomb_exp) hVz_pos.le
        _ = Real.exp (A - 2 * (b : ℝ)) * Real.exp (-2 * (i : ℝ)) * Vprod z := by
            rw [← Real.exp_add]; congr 2; ring
        _ ≤ Real.exp (A - 2 * (b : ℝ)) * ((1 / 2 : ℝ) ^ i) * Vprod z := by
            have h1 := mul_le_mul_of_nonneg_left hexp_half (by positivity : 0 ≤ Real.exp (A - 2 * (b : ℝ)))
            exact mul_le_mul_of_nonneg_right h1 hVz_pos.le
    calc |∑ i ∈ Icc 1 r, ∑ D ∈ Bad i, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹)|
        ≤ ∑ i ∈ Icc 1 r, |∑ D ∈ Bad i, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Icc 1 r, Real.exp (A - 2 * (b : ℝ)) * ((1 / 2 : ℝ) ^ i) * Vprod z :=
          Finset.sum_le_sum hterm_i
      _ = Real.exp (A - 2 * (b : ℝ)) * (∑ i ∈ Icc 1 r, (1 / 2 : ℝ) ^ i) * Vprod z := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ Real.exp (A - 2 * (b : ℝ)) * 1 * Vprod z := by
          have h1 := mul_le_mul_of_nonneg_left (geom_half_sum_le_one r)
            (by positivity : 0 ≤ Real.exp (A - 2 * (b : ℝ)))
          exact mul_le_mul_of_nonneg_right h1 hVz_pos.le
      _ = Real.exp (A - 2 * (b : ℝ)) * Vprod z := by rw [mul_one]
  -- Step 4: Bound `D_brun.card ≤ z ^ (4 * b + 8 * K)` using `brun_prod_le`.
  have hD_card : D_brun.card ≤ z ^ (4 * b + 8 * K) := by
    have hsub_D : D_brun ⊆ P_all.powerset := Finset.filter_subset _ _
    have hinj : Set.InjOn (fun D : Finset ℕ => ∏ p ∈ D, p) (D_brun : Set (Finset ℕ)) :=
      (prime_finset_prod_injOn P_all fun _ hp => (mem_filter.mp hp).2).mono
        (Finset.coe_subset.mpr hsub_D)
    have hmaps : Set.MapsTo (fun D : Finset ℕ => ∏ p ∈ D, p) (D_brun : Set (Finset ℕ))
        (Icc 1 (z ^ (4 * b + 8 * K)) : Set ℕ) := by
      intro D hD
      rw [mem_coe] at hD ⊢
      have hDp := mem_filter.mp hD
      have hDsub : D ⊆ P_all := mem_powerset.mp hDp.1
      have hpos : 1 ≤ ∏ p ∈ D, p :=
        Finset.prod_pos fun p hp => (mem_filter.mp (hDsub hp)).2.pos
      have hcap_le : ∀ i ∈ Icc 1 r, (D ∩ Q i).card ≤ 2 * (b + K * i) := fun i hi => by
        have h1 := hDp.2 i hi
        cases upper <;> dsimp [brunCap, bf] at h1 ⊢ <;> omega
      exact mem_Icc.mpr ⟨hpos, brun_prod_le hz16 D hDsub hcap_le⟩
    have hle := Finset.card_le_card_of_injOn (fun D : Finset ℕ => ∏ p ∈ D, p) hmaps hinj
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hle
  -- Step 5: Exponential bounds on both errors.
  have herr_trunc : Real.exp (A - 2 * (b : ℝ)) ≤
      Real.exp (A + 4 * (K : ℝ) + 3) * Real.exp (-s / 4) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hs_hi_r : (sNat : ℝ) ≤ 8 * (b : ℝ) + 16 * (K : ℝ) + 11 := by exact_mod_cast hs_hi
    linarith
  have herr_crt : (D_brun.card : ℝ) ≤ Real.exp (-s / 4) * ((y : ℝ) * Vprod z) := by
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
    have hVz_ge : (z : ℝ)⁻¹ ≤ Vprod z := eulerProd_ge_inv (by omega)
    have hlogz_ge1 : (1 : ℝ) ≤ Real.log (z : ℝ) := by
      have h1 : Real.exp 1 ≤ (z : ℝ) := by
        have : (16 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz16
        linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
    have hs_pos : 0 < s := by
      have : (12 : ℝ) ≤ (sBrun : ℝ) := by exact_mod_cast sBrun_ge_twelve
      linarith
    have hexp_le_rpow : Real.exp (s / 4) ≤ (z : ℝ) ^ (s / 4) := by
      rw [Real.rpow_def_of_pos hz_pos]
      apply Real.exp_le_exp.mpr
      nlinarith
    have hexp_sum : ((4 * b + 8 * K + 1 : ℕ) : ℝ) + s / 4 ≤ s := by
      have hlo_r : (8 * (b : ℝ) + 16 * (K : ℝ) + 4) ≤ (sNat : ℝ) := by exact_mod_cast hs_lo
      push_cast; linarith
    have hD_mul : (D_brun.card : ℝ) * (z : ℝ) * Real.exp (s / 4) ≤ (y : ℝ) := by
      have hcard_r : (D_brun.card : ℝ) ≤ (z : ℝ) ^ (4 * b + 8 * K) := by exact_mod_cast hD_card
      calc (D_brun.card : ℝ) * (z : ℝ) * Real.exp (s / 4)
          ≤ (z : ℝ) ^ (4 * b + 8 * K) * (z : ℝ) * (z : ℝ) ^ (s / 4) := by
            have h1 := mul_le_mul_of_nonneg_right hcard_r hz_pos.le
            exact mul_le_mul h1 hexp_le_rpow (Real.exp_pos _).le (by positivity)
        _ = (z : ℝ) ^ ((4 * b + 8 * K + 1 : ℕ) : ℝ) * (z : ℝ) ^ (s / 4) := by
            rw [Real.rpow_natCast, pow_succ]
        _ = (z : ℝ) ^ (((4 * b + 8 * K + 1 : ℕ) : ℝ) + s / 4) := (Real.rpow_add hz_pos _ _).symm
        _ ≤ (z : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ z by omega)) hexp_sum
        _ ≤ (y : ℝ) := hzy
    have hmul_inv := mul_le_mul_of_nonneg_right hD_mul (mul_nonneg (inv_nonneg.mpr hz_pos.le) (Real.exp_pos (-s / 4)).le)
    have hlhs : (D_brun.card : ℝ) * (z : ℝ) * Real.exp (s / 4) * ((z : ℝ)⁻¹ * Real.exp (-s / 4)) =
        (D_brun.card : ℝ) := by
      have h1 : Real.exp (s / 4) * Real.exp (-s / 4) = 1 := by
        rw [← Real.exp_add, show s / 4 + -s / 4 = 0 by ring, Real.exp_zero]
      have hz_ne : (z : ℝ) ≠ 0 := hz_pos.ne'
      calc (D_brun.card : ℝ) * (z : ℝ) * Real.exp (s / 4) * ((z : ℝ)⁻¹ * Real.exp (-s / 4))
          = (D_brun.card : ℝ) * ((z : ℝ) * (z : ℝ)⁻¹) * (Real.exp (s / 4) * Real.exp (-s / 4)) := by ring
        _ = (D_brun.card : ℝ) := by rw [mul_inv_cancel₀ hz_ne, h1, mul_one, mul_one]
    rw [hlhs] at hmul_inv
    calc (D_brun.card : ℝ) ≤ (y : ℝ) * ((z : ℝ)⁻¹ * Real.exp (-s / 4)) := hmul_inv
      _ = Real.exp (-s / 4) * ((y : ℝ) * (z : ℝ)⁻¹) := by ring
      _ ≤ Real.exp (-s / 4) * ((y : ℝ) * Vprod z) := by gcongr
  -- Step 6: Combine Steps 1-5.
  have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; cases upper <;> norm_num
  have hmain : sgn * (∑ D ∈ D_brun, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹) - Vprod z) ≤
      Real.exp (A + 4 * (K : ℝ) + 3) * Real.exp (-s / 4) * Vprod z := by
    have h1 : |sgn * (∑ D ∈ D_brun, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹) - Vprod z)| ≤
        Real.exp (A - 2 * (b : ℝ)) * Vprod z := by
      rw [abs_mul, hsgn_abs, one_mul, abs_sub_comm]; exact htrunc
    exact (abs_le.mp h1).2.trans (mul_le_mul_of_nonneg_right herr_trunc hVz_pos.le)
  have hmain_y := mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg y)
  have hcomb : sgn * ((sievedCount y z a : ℝ) - (y : ℝ) * Vprod z) ≤
      (y : ℝ) * (Real.exp (A + 4 * (K : ℝ) + 3) * Real.exp (-s / 4) * Vprod z) +
        (D_brun.card : ℝ) := by
    have h12 := hstep1.trans hstep2
    linarith
  have hcb_eq : cBrun * Real.exp (-s / 4) * ((y : ℝ) * Vprod z) =
      (y : ℝ) * (Real.exp (A + 4 * (K : ℝ) + 3) * Real.exp (-s / 4) * Vprod z) +
        Real.exp (-s / 4) * ((y : ℝ) * Vprod z) := by
    dsimp [cBrun, A, K]; ring
  linarith
end Erdos687H3P1.BrunSieve

namespace ShiftedBrun
open Finset Real Filter Erdos687H3P1.Mertens Erdos687H3P1.BrunSieve

private theorem positive (z : ℕ) : 0 < Vprod z :=
  eulerProd_pos _ (fun _ hp => (mem_filter.mp hp).2)

private theorem Vprod_density (z : ℕ) :
    Vprod z = ∏ p ∈ Ioc 0 z with p.Prime, (1-(1:ℝ)/p) := by
  simp only [Vprod, one_div]
  refine prod_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [mem_filter, mem_range, mem_Ioc]
  constructor
  · rintro ⟨h,hp⟩
    exact ⟨⟨hp.pos, by omega⟩, hp⟩
  · rintro ⟨⟨_, h⟩,hp⟩
    exact ⟨by omega, hp⟩

private theorem Vprod_cut (w z : ℕ) (h : w ≤ z) :
    Vprod z = Vprod w * ∏ p ∈ Ioc w z with p.Prime, (1-(p:ℝ)⁻¹) := by
  have hr : (range (z+1)).filter Nat.Prime =
      (range (w+1)).filter Nat.Prime ∪ (Ioc w z).filter Nat.Prime := by
    ext p
    simp only [mem_filter, mem_union, mem_range, mem_Ioc]
    by_cases hp : p.Prime <;> simp [hp]
    omega
  have hd : Disjoint ((range (w+1)).filter Nat.Prime) ((Ioc w z).filter Nat.Prime) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have := mem_range.mp (mem_filter.mp hp).1
    have := (mem_Ioc.mp (mem_filter.mp hq).1).1
    omega
  rw [Vprod, hr, prod_union hd]
  rfl

private theorem quotient (w z : ℕ) (hw : 16 ≤ w) (hz : w ≤ z) :
    Vprod w ≤ exp (4*CM) * (log z / log w)^2 * Vprod z := by
  let S := (Ioc w z).filter Nat.Prime
  let Q := ∏ p ∈ S, (1-(p:ℝ)⁻¹)
  have hp : 0 < Q := eulerProd_pos S (fun _ h => (mem_filter.mp h).2)
  have hL : 1 ≤ log w := by
    have h : log 4 ≤ log w :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (show 4 ≤ w by omega))
    rw [Real.log_four_eq] at h
    linarith [Real.log_two_gt_d9]
  have hw' : 0 < log w := by linarith
  have hz' : 0 < log z := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hc : 2 * CM / log w ≤ 2 * CM := by
    rw [div_le_iff₀ hw']
    exact le_mul_of_one_le_right (by linarith [CM_pos]) hL
  have hb : Q⁻¹ ≤ exp (4*CM) * (log z / log w)^2 := calc
    _ ≤ exp (2 * ∑ p ∈ S, (p:ℝ)⁻¹) := by
      dsimp only [Q]
      rw [← Finset.prod_inv_distrib, Finset.mul_sum, Real.exp_sum]
      apply Finset.prod_le_prod
      · intro p h
        have h2 : (2:ℝ) ≤ p := by exact_mod_cast (mem_filter.mp h).2.two_le
        have := inv_anti₀ (by norm_num : (0:ℝ)<2) h2
        exact inv_nonneg.mpr (by linarith)
      · exact fun _ h => one_sub_inv_inv_le_exp_two (mem_filter.mp h).2.two_le
    _ ≤ exp (4*CM+2*log (log z/log w)) := by
      apply Real.exp_le_exp.mpr
      have hs := sum_inv_p_Ioc_le (by omega : 2 ≤ w) hz
      dsimp [S]
      linarith
    _ = _ := by
      rw [Real.exp_add, two_mul, Real.exp_add, Real.exp_log (div_pos hz' hw'), pow_two]
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (positive z).le)
  rw [Vprod_cut w z hz]
  change Vprod w ≤ Q⁻¹ * (Vprod w * Q)
  rw [mul_comm (Vprod w), inv_mul_cancel_left₀ hp.ne']

private theorem compare_products (w z d : ℕ) (hw : 16 ≤ w) (hz : w ≤ z)
    (hi : z < (w+1)^d) : Vprod w ≤ exp (4*CM)*(2*d:ℝ)^2 * Vprod z := by
  have hl : 0 < log w := Real.log_pos (by exact_mod_cast (show 1 < w by omega))
  have hu : 0 < log z := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hsq : w+1 ≤ w^2 := by nlinarith
  have ht : (z:ℝ) ≤ ((w:ℝ)^2)^d := by exact_mod_cast hi.le.trans (Nat.pow_le_pow_left hsq d)
  have hlog := Real.log_le_log (show (0:ℝ) < z by
    exact_mod_cast (show 0 < z by omega)) ht
  rw [Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog
  have hratio : log z/log w ≤ (2:ℝ)*d := by
    rw [div_le_iff₀ hl]
    linarith
  exact (quotient w z hw hz).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_pos hu hl).le hratio 2)
      (Real.exp_pos _).le) (positive z).le)

private theorem error_small (ε d : ℝ) (he : 0 < ε) (hd : 0 < d)
    (hl : 1536*cBrun*exp (4*CM)/ε ≤ d) :
    cBrun * exp (-d/4) * (exp (4*CM)*(2*d)^2) ≤ ε := by
  have h := Real.pow_div_factorial_le_exp (d/4) (by positivity) 3
  norm_num [Nat.factorial] at h
  have he' := (div_le_iff₀ he).mp hl
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_mul_eq_mul_div,
    div_le_iff₀ (Real.exp_pos _)]
  calc
    _ = (1536*cBrun*exp (4*CM)) * (d^2/384) := by ring
    _ ≤ (d*ε) * (d^2/384) := mul_le_mul_of_nonneg_right he' (by positivity)
    _ = ε * ((d/4)^3/6) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h he.le

private def avoid (A p : ℕ) := p - A % p

open scoped Classical in
private theorem translate (A Y w : ℕ) :
    sievedCount Y w (avoid A) ≤
      ((Ioc A (A+Y)).filter fun n => ∀ p : ℕ, p.Prime → p ≤ w → ¬ p ∣ n).card := by
  apply Finset.card_le_card_of_injOn (fun m => A+m)
  · intro m hm
    obtain ⟨hr,h⟩ := mem_filter.mp hm
    have ht := mem_Icc.mp hr
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by dsimp; omega, by dsimp; omega⟩, fun p hp hw hd => ?_⟩
    have ha : A + avoid A p ≡ 0 [MOD p] := by
      apply ((Nat.mod_modEq A p).symm.add_right (avoid A p)).trans
      rw [avoid, Nat.add_sub_of_le (Nat.mod_lt A hp.pos).le]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
    exact h p hw hp (Nat.ModEq.add_left_cancel (Nat.ModEq.refl A)
      ((Nat.modEq_zero_iff_dvd.mpr hd).trans ha.symm))
  · intro _ _ _ _ heq
    exact Nat.add_left_cancel heq

private theorem lower_bound (ε : ℝ) (d w z A : ℕ) (hw : 16 ≤ w) (hd : sBrun ≤ d)
    (hε : cBrun * exp (-(d:ℝ)/4) * (exp (4*CM)*(2*d:ℝ)^2) ≤ ε)
    (hlo : w^d ≤ z) (hhi : z < (w+1)^d) :
    (z:ℝ)^2 * (Vprod w - ε*Vprod z) ≤ (sievedCount (z^2) w (avoid A):ℝ) := by
  have hz := (Nat.le_self_pow (by have := sBrun_ge_twelve; omega : d ≠ 0) w).trans hlo
  have hpow : (w:ℝ)^(d:ℝ) ≤ ((z^2:ℕ):ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hlo.trans (Nat.le_self_pow (by decide : 2 ≠ 0) z)
  have h := brun_sieve_one_sided false hw (by exact_mod_cast hd : (sBrun:ℝ) ≤ d) hpow (avoid A)
  simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, Nat.cast_pow] at h
  have hc : 0 < cBrun := cBrun_pos
  have hcost : cBrun * exp (-(d:ℝ)/4) * ((z:ℝ)^2 * Vprod w) ≤
      (z:ℝ)^2 * (ε * Vprod z) := calc
    _ ≤ cBrun * exp (-(d:ℝ)/4) * ((z:ℝ)^2 * (exp (4*CM)*(2*d:ℝ)^2 * Vprod z)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (compare_products w z d hw hz hhi) (by positivity)) (by positivity)
    _ = (z:ℝ)^2 * (cBrun * exp (-(d:ℝ)/4) * (exp (4*CM)*(2*d:ℝ)^2) * Vprod z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hε (positive z).le) (by positivity)
  linarith only [h,hcost]

end ShiftedBrun

open Filter Real ShiftedBrun Erdos687H3P1.Mertens Erdos687H3P1.BrunSieve in
theorem OMA.solution : OMA.R_erdos_970_R1_H1_R1_H3_R1.H1 := by
  intro ε hε D
  let d := max D (max sBrun ⌈1536*cBrun*exp (4*CM)/ε⌉₊)
  have hd : sBrun ≤ d := le_trans (le_max_left _ _) (le_max_right _ _)
  have hp : (0:ℝ) < d := by
    exact_mod_cast (show 0 < d by have := sBrun_ge_twelve; omega)
  have he := error_small ε d hε hp ((Nat.le_ceil _).trans
    (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _))))
  refine ⟨d, le_max_left _ _, ?_⟩
  filter_upwards [eventually_ge_atTop (16^d)] with z hz
  intro w hlo hhi A
  have hw : 16 ≤ w := by
    by_contra! h
    exact hhi.not_ge ((Nat.pow_le_pow_left (show w+1 ≤ 16 by omega) d).trans hz)
  have h := lower_bound ε d w z A hw hd he hlo hhi
  rw [Vprod_density w, Vprod_density z] at h
  exact h.trans (Nat.cast_le.mpr (translate A (z^2) w))
