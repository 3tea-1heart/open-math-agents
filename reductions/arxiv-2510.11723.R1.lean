import OMAStatements.S_arxiv_2510_11723
import Mathlib

-- Reduction arxiv-2510.11723.R1: Discrete Weyl Exponential-Sum & Root-Seed Normalization
-- for Conjecture 1.6 of Andrieu-Eliahou-Vivion (2025, arXiv:2510.11723, "A Normality Conjecture
-- on Rational Base Number Systems"), completely eliminating `visits`, `Finset.filter`, `q = 1`,
-- `k = 0`, and non-root seeds, and separating simple normality (single-letter mod-q Weyl sums, H1)
-- from higher-order q-adic cylinder correlation vanishing (H2).
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- UNCONDITIONAL LEAN 4 GLUE PROVED BELOW (zero sorry):
-- 1. Complete unconditional resolution of q = 1 (all integer bases) and k = 0 (all bases & seeds),
--    normalizing to 2 <= q < p and 1 <= k.
-- 2. Backward tree descent on the strictly increasing ceiling map y |-> ceil(p*y/q): every seed
--    x >= 1 lies on the forward orbit of a root seed x0 >= 1 with `x0 = 1 ∨ q <= (q * x0) % p`
--    (having no positive predecessor), and forward orbit shifts preserve all Cesaro exponential sums.
-- 3. Andrieu-Eliahou-Vivion q-adic shift equivariance `(ceilStep p q)^[j] (x + t * q^j) =
--    (ceilStep p q)^[j] x + t * p^j`, linking residue mod q^k to length-k mod-q digit blocks.
-- 4. Exact discrete Fourier / Weyl criterion on Z / (q^k)Z via character orthogonality of
--    exp(2*pi*I * m * (u - r) / M), plus primitive-character reduction m / q^k = m' / M'
--    with M' | q^k, 2 <= M', 1 <= m' < M', and Coprime m' M'.
-- 5. Splits cleanly into:
--    * H1 (Simple Normality / Single-Letter Mod-q Weyl Criterion): primitive divisors M | q (M >= 2)
--      on root seeds.
--    * H2 (Higher-Order q-adic Cylinder / Multi-Letter Weyl Cancellation): primitive divisors
--      M | q^k with ¬ (M | q) (k >= 2) on root seeds.

namespace OMA.R_arxiv_2510_11723_R1

open Filter Finset Complex
open scoped Topology
open OMA.S_arxiv_2510_11723

/- ### Part 1: Unconditional resolution of `q = 1` and `k = 0`, and `q`-adic shift equivariance -/

private lemma visits_eq_self_of_pow_eq_one {p q x k : ℕ} (hqk : q ^ k = 1)
    (N : ℕ) (residue : Fin (q ^ k)) :
    visits p q x k N residue = N := by
  unfold visits
  have hr0 : residue.val = 0 := by have := residue.isLt; omega
  have hfilt : (Finset.range N).filter (fun j => (ceilStep p q)^[j] x % q ^ k = residue.val) =
      Finset.range N := by
    rw [Finset.filter_eq_self]
    intro j _
    rw [hr0, hqk, Nat.mod_one]
  rw [hfilt, Finset.card_range]

private lemma tendsto_of_pow_eq_one {p q x k : ℕ} (hqk : q ^ k = 1)
    (residue : Fin (q ^ k)) :
    Tendsto (fun N : ℕ => (visits p q x k N residue : ℝ) / (N : ℝ))
      atTop (𝓝 (1 / ((q ^ k : ℕ) : ℝ))) := by
  rw [hqk]
  simp only [Nat.cast_one, div_one]
  have hev : (fun N : ℕ => (visits p q x k N residue : ℝ) / (N : ℝ)) =ᶠ[atTop] fun _ => (1 : ℝ) := by
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨1, fun N hN => ?_⟩
    rw [visits_eq_self_of_pow_eq_one hqk]
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    exact div_self hN0
  exact tendsto_const_nhds.congr' hev.symm

private lemma ceilStep_add_mul {p q : ℕ} (hq : 0 < q) (x t : ℕ) :
    ceilStep p q (x + t * q) = ceilStep p q x + t * p := by
  unfold ceilStep
  have hrew : p * (x + t * q) + (q - 1) = (p * x + (q - 1)) + (t * p) * q := by ring
  rw [hrew, Nat.add_mul_div_right _ _ hq]

private lemma ceilStep_iterate_shift {p q : ℕ} (hq : 0 < q) :
    ∀ (j x t : ℕ), (ceilStep p q)^[j] (x + t * q ^ j) = (ceilStep p q)^[j] x + t * p ^ j
  | 0, x, t => by simp
  | j + 1, x, t => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 : x + t * q ^ (j + 1) = x + (t * q ^ j) * q := by ring
    rw [h1, ceilStep_add_mul hq, show t * q ^ j * p = (t * p) * q ^ j by ring,
      ceilStep_iterate_shift hq j (ceilStep p q x) (t * p)]
    ring

/- ### Part 2: Root-seed descent on `ceilStep p q` and shift invariance of Cesàro sums -/

private lemma exists_root_seed {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p) :
    ∀ x : ℕ, 0 < x →
      ∃ x₀ s : ℕ, 0 < x₀ ∧ (x₀ = 1 ∨ q ≤ (q * x₀) % p) ∧ (ceilStep p q)^[s] x₀ = x := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    by_cases hroot : x = 1 ∨ q ≤ (q * x) % p
    · exact ⟨x, 0, hx, hroot, rfl⟩
    · have hx2 : 2 ≤ x := by omega
      have hmod_lt : (q * x) % p < q := by omega
      let y : ℕ := (q * x) / p
      have hdiv : p * y + (q * x) % p = q * x := Nat.div_add_mod (q * x) p
      have hy_pos : 0 < y := by
        by_contra h0
        have hy0 : y = 0 := Nat.eq_zero_of_not_pos h0
        rw [hy0, mul_zero, zero_add] at hdiv
        have : q * 2 ≤ q * x := Nat.mul_le_mul_left q hx2
        omega
      have hy_lt : y < x := by
        have h1 : p * y ≤ q * x := by omega
        have h2 : q * x < p * x := Nat.mul_lt_mul_of_pos_right hqp hx
        have h3 : p * y < p * x := lt_of_le_of_lt h1 h2
        exact (Nat.mul_lt_mul_left (by omega : 0 < p)).mp h3
      have hstep : ceilStep p q y = x := by
        unfold ceilStep
        have hlo : x * q ≤ p * y + (q - 1) := by rw [mul_comm]; omega
        have hhi : p * y + (q - 1) ≤ x * q + q - 1 := by rw [mul_comm x q]; omega
        exact (Nat.div_eq_iff (by omega : 0 < q)).mpr ⟨hlo, hhi⟩
      obtain ⟨x₀, s, hx₀_pos, hx₀_root, hs⟩ := ih y hy_lt hy_pos
      refine ⟨x₀, s + 1, hx₀_pos, hx₀_root, ?_⟩
      rw [Function.iterate_succ_apply', hs, hstep]

private lemma tendsto_cesaro_shift {f : ℕ → ℂ} (hbd : ∀ j, ‖f j‖ ≤ 1) (s : ℕ)
    (ht : Tendsto (fun N : ℕ => (1 / (N : ℂ)) * ∑ j ∈ Finset.range N, f j) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (1 / (N : ℂ)) * ∑ j ∈ Finset.range N, f (j + s)) atTop (𝓝 0) := by
  have hdiff_zero :
      Tendsto (fun N : ℕ =>
        (1 / (N : ℂ)) * ∑ j ∈ Finset.range N, f (j + s) -
        (1 / (N : ℂ)) * ∑ j ∈ Finset.range N, f j) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N => ?_)
      (by simpa using tendsto_const_div_atTop_nhds_zero_nat (2 * (s : ℝ)))
    by_cases hN0 : N = 0
    · subst hN0; simp
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN0
    have hshift : ∑ j ∈ Finset.range N, f (j + s) = ∑ m ∈ Finset.Ico s (N + s), f m := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun j _ => by rw [add_comm]
    have h1 : ∑ m ∈ Finset.Ico 0 (N + s), f m =
        ∑ m ∈ Finset.Ico 0 N, f m + ∑ m ∈ Finset.Ico N (N + s), f m :=
      (Finset.sum_Ico_consecutive f (Nat.zero_le N) (Nat.le_add_right N s)).symm
    have h2 : ∑ m ∈ Finset.Ico 0 (N + s), f m =
        ∑ m ∈ Finset.Ico 0 s, f m + ∑ m ∈ Finset.Ico s (N + s), f m :=
      (Finset.sum_Ico_consecutive f (Nat.zero_le s) (Nat.le_add_left s N)).symm
    have hsub : ∑ j ∈ Finset.range N, f (j + s) - ∑ j ∈ Finset.range N, f j =
        ∑ m ∈ Finset.Ico N (N + s), f m - ∑ m ∈ Finset.Ico 0 s, f m := by
      rw [hshift, ← Nat.Ico_zero_eq_range]
      exact sub_eq_sub_iff_add_eq_add.mpr (by
        rw [add_comm (∑ m ∈ Finset.Ico s (N + s), f m), ← h2, h1, add_comm])
    rw [← mul_sub, hsub, norm_mul, one_div, norm_inv, Complex.norm_natCast]
    have hb1 : ‖∑ m ∈ Finset.Ico N (N + s), f m‖ ≤ (s : ℝ) :=
      le_trans (norm_sum_le _ _) (by
        calc ∑ m ∈ Finset.Ico N (N + s), ‖f m‖
            ≤ ∑ _m ∈ Finset.Ico N (N + s), (1 : ℝ) := Finset.sum_le_sum fun m _ => hbd m
          _ = (s : ℝ) := by simp)
    have hb2 : ‖∑ m ∈ Finset.Ico 0 s, f m‖ ≤ (s : ℝ) :=
      le_trans (norm_sum_le _ _) (by
        calc ∑ m ∈ Finset.Ico 0 s, ‖f m‖
            ≤ ∑ _m ∈ Finset.Ico 0 s, (1 : ℝ) := Finset.sum_le_sum fun m _ => hbd m
          _ = (s : ℝ) := by simp)
    have htri : ‖∑ m ∈ Finset.Ico N (N + s), f m - ∑ m ∈ Finset.Ico 0 s, f m‖ ≤ 2 * (s : ℝ) :=
      le_trans (norm_sub_le _ _) (by linarith)
    calc (N : ℝ)⁻¹ * ‖∑ m ∈ Finset.Ico N (N + s), f m - ∑ m ∈ Finset.Ico 0 s, f m‖
        ≤ (N : ℝ)⁻¹ * (2 * (s : ℝ)) := mul_le_mul_of_nonneg_left htri (by positivity)
      _ = 2 * (s : ℝ) / (N : ℝ) := by rw [div_eq_inv_mul]
  have hadd := hdiff_zero.add ht
  simp only [add_zero] at hadd
  exact hadd.congr fun N => sub_add_cancel _ _

/- ### Part 3: Discrete Fourier / Weyl orthogonality on `ℤ / M ℤ` and primitive character reduction -/

private noncomputable def eChar (M m u : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) * (u : ℂ) / (M : ℂ)))

private lemma norm_eChar (M m u : ℕ) : ‖eChar M m u‖ = 1 := by
  unfold eChar
  have harg : (2 * Real.pi * Complex.I * ((m : ℂ) * (u : ℂ) / (M : ℂ))) =
      ((2 * Real.pi * ((m : ℝ) * (u : ℝ) / (M : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma char_orthogonality {M : ℕ} (hM : 1 ≤ M) (u : ℕ) (r : Fin M) :
    ∑ m ∈ Finset.range M,
      Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) * ((u : ℤ) - (r.val : ℤ)) : ℤ) : ℂ) / (M : ℂ)) =
      if u % M = r.val then (M : ℂ) else 0 := by
  set d : ℤ := (u : ℤ) - (r.val : ℤ)
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (M : ℂ))
  have hterm : ∀ m : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) * d : ℤ) : ℂ) / (M : ℂ)) = ω ^ m := by
    intro m
    dsimp only [ω]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  have hMpos : (0 : ℂ) ≠ (M : ℂ) := by exact_mod_cast (by omega : 0 ≠ M)
  have hmod_iff : u % M = r.val ↔ (M : ℤ) ∣ d := by
    dsimp only [d]
    constructor
    · intro h
      have hdiv : M * (u / M) + u % M = u := Nat.div_add_mod u M
      refine ⟨(u / M : ℕ), ?_⟩
      have hZ : (M : ℤ) * (u / M : ℕ) + (r.val : ℤ) = (u : ℤ) := by
        rw [← h]; exact_mod_cast hdiv
      linarith
    · rintro ⟨t, ht⟩
      have hdiv : M * (u / M) + u % M = u := Nat.div_add_mod u M
      have hZ : (M : ℤ) * ((u / M : ℕ) - t) = (r.val : ℤ) - (u % M : ℤ) := by
        have h1 : (M : ℤ) * (u / M : ℕ) + (u % M : ℤ) = (u : ℤ) := by exact_mod_cast hdiv
        linarith
      have hlt1 : (u % M : ℤ) < (M : ℤ) := by exact_mod_cast Nat.mod_lt u (by omega)
      have hlt2 : (r.val : ℤ) < (M : ℤ) := by exact_mod_cast r.isLt
      have h01 : (0 : ℤ) ≤ (u % M : ℤ) := Nat.cast_nonneg _
      have h02 : (0 : ℤ) ≤ (r.val : ℤ) := Nat.cast_nonneg _
      have hq0 : ((u / M : ℕ) : ℤ) - t = 0 := by nlinarith
      have : (r.val : ℤ) = (u % M : ℤ) := by nlinarith
      exact_mod_cast this.symm
  by_cases hhit : u % M = r.val
  · rw [if_pos hhit]
    obtain ⟨t, ht⟩ := hmod_iff.mp hhit
    have hω1 : ω = 1 := by
      dsimp only [ω]
      rw [ht]
      push_cast
      have hmul : 2 * ↑Real.pi * Complex.I * (↑M * ↑t) / ↑M = ↑t * (2 * ↑Real.pi * Complex.I) := by
        field_simp [hMpos.symm]
      rw [hmul]
      exact Complex.exp_int_mul_two_pi_mul_I t
    simp [hω1]
  · rw [if_neg hhit]
    have hndvd : ¬ (M : ℤ) ∣ d := fun hd => hhit (hmod_iff.mpr hd)
    have hωM : ω ^ M = 1 := by
      dsimp only [ω]
      rw [← Complex.exp_nat_mul]
      have hmul : (M : ℂ) * (2 * ↑Real.pi * Complex.I * (d : ℂ) / (M : ℂ)) =
          (d : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        field_simp [hMpos.symm]
      rw [hmul]
      exact Complex.exp_int_mul_two_pi_mul_I d
    have hω_ne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨t, ht⟩
      have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
      have hdiv_eq : (d : ℂ) / (M : ℂ) = (t : ℂ) := by
        apply mul_left_cancel₀ h2pi_ne
        calc 2 * ↑Real.pi * Complex.I * ((d : ℂ) / (M : ℂ))
            = 2 * ↑Real.pi * Complex.I * (d : ℂ) / (M : ℂ) := by ring
          _ = (t : ℂ) * (2 * ↑Real.pi * Complex.I) := ht
          _ = 2 * ↑Real.pi * Complex.I * (t : ℂ) := by ring
      have hd_eq : (d : ℂ) = (M : ℂ) * (t : ℂ) := by
        rw [← hdiv_eq]; field_simp [hMpos.symm]
      have hdZ : d = (M : ℤ) * t := by exact_mod_cast hd_eq
      exact hndvd ⟨t, hdZ⟩
    have hgeom : (∑ m ∈ Finset.range M, ω ^ m) * (ω - 1) = 0 := by
      rw [geom_sum_mul, hωM, sub_self]
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω_ne)

private lemma visits_fourier_eq {p q x k : ℕ} (hqk_pos : 1 ≤ q ^ k)
    (N : ℕ) (hN : 1 ≤ N) (r : Fin (q ^ k)) :
    ((visits p q x k N r : ℝ) / (N : ℝ) : ℂ) - (1 / ((q ^ k : ℕ) : ℂ)) =
      (1 / ((q ^ k : ℕ) : ℂ)) *
        ∑ m ∈ Finset.Ico 1 (q ^ k),
          Complex.exp (-(2 * Real.pi * Complex.I * ((m : ℂ) * (r.val : ℂ) / ((q ^ k : ℕ) : ℂ)))) *
            ((1 / (N : ℂ)) * ∑ j ∈ Finset.range N, eChar (q ^ k) m ((ceilStep p q)^[j] x)) := by
  let M : ℕ := q ^ k
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hvis_cast : ((visits p q x k N r : ℝ) : ℂ) =
      ∑ j ∈ Finset.range N, (if (ceilStep p q)^[j] x % M = r.val then (1 : ℂ) else 0) := by
    unfold visits
    rw [Finset.sum_boole]
    norm_cast
  have hsum_j :
      ∑ j ∈ Finset.range N, (if (ceilStep p q)^[j] x % M = r.val then (M : ℂ) else 0) =
      (N : ℂ) + ∑ m ∈ Finset.Ico 1 M,
        Complex.exp (-(2 * Real.pi * Complex.I * ((m : ℂ) * (r.val : ℂ) / (M : ℂ)))) *
          ∑ j ∈ Finset.range N, eChar M m ((ceilStep p q)^[j] x) := by
    have h1 : ∀ j : ℕ,
        (if (ceilStep p q)^[j] x % M = r.val then (M : ℂ) else 0) =
        1 + ∑ m ∈ Finset.Ico 1 M,
          Complex.exp (-(2 * Real.pi * Complex.I * ((m : ℂ) * (r.val : ℂ) / (M : ℂ)))) *
            eChar M m ((ceilStep p q)^[j] x) := by
      intro j
      rw [← char_orthogonality hqk_pos ((ceilStep p q)^[j] x) r]
      have hrange : Finset.range M = insert 0 (Finset.Ico 1 M) := by
        ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrange, Finset.sum_insert (by simp)]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun m _ => ?_
        unfold eChar
        rw [← Complex.exp_add]
        congr 1
        dsimp only [M]
        push_cast
        ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
  set S : ℂ := ∑ m ∈ Finset.Ico 1 M,
    Complex.exp (-(2 * Real.pi * Complex.I * ((m : ℂ) * (r.val : ℂ) / (M : ℂ)))) *
      ∑ j ∈ Finset.range N, eChar M m ((ceilStep p q)^[j] x)
  have hM_mul : (M : ℂ) * ((visits p q x k N r : ℝ) : ℂ) = (N : ℂ) + S := by
    have h1 : (M : ℂ) * ((visits p q x k N r : ℝ) : ℂ) =
        ∑ j ∈ Finset.range N, (if (ceilStep p q)^[j] x % M = r.val then (M : ℂ) else 0) := by
      rw [hvis_cast, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [h1, hsum_j]
  have hpull :
      ∑ m ∈ Finset.Ico 1 M,
        Complex.exp (-(2 * Real.pi * Complex.I * ((m : ℂ) * (r.val : ℂ) / (M : ℂ)))) *
          ((1 / (N : ℂ)) * ∑ j ∈ Finset.range N, eChar M m ((ceilStep p q)^[j] x)) =
      (1 / (N : ℂ)) * S := by
    dsimp only [S]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by ring
  change ((visits p q x k N r : ℝ) / (N : ℝ) : ℂ) - 1 / (M : ℂ) =
    (1 / (M : ℂ)) *
      ∑ m ∈ Finset.Ico 1 M,
        Complex.exp (-(2 * Real.pi * Complex.I * ((m : ℂ) * (r.val : ℂ) / (M : ℂ)))) *
          ((1 / (N : ℂ)) * ∑ j ∈ Finset.range N, eChar M m ((ceilStep p q)^[j] x))
  rw [hpull]
  apply mul_left_cancel₀ hM0
  apply mul_left_cancel₀ hN0
  have hL : (N : ℂ) * ((M : ℂ) * (((visits p q x k N r : ℝ) / (N : ℝ) : ℂ) - 1 / (M : ℂ))) =
      (M : ℂ) * ((visits p q x k N r : ℝ) : ℂ) - (N : ℂ) := by
    push_cast
    field_simp [hM0, hN0]
  have hR : (N : ℂ) * ((M : ℂ) * ((1 / (M : ℂ)) * ((1 / (N : ℂ)) * S))) = S := by
    field_simp [hM0, hN0]
  rw [hL, hR, hM_mul, add_sub_cancel_left]

private lemma eChar_reduce_gcd {M m : ℕ} (hm1 : 1 ≤ m) (hmM : m < M) (u : ℕ) :
    let g := Nat.gcd m M
    eChar M m u = eChar (M / g) (m / g) u := by
  intro g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left M (by omega)
  have hgm : g * (m / g) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m M)
  have hgM : g * (M / g) = M := Nat.mul_div_cancel' (Nat.gcd_dvd_right m M)
  have hgC : (g : ℂ) ≠ 0 := by exact_mod_cast hg_pos.ne'
  have hMgC : ((M / g : ℕ) : ℂ) ≠ 0 := by
    have : 0 < M / g := by
      by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hgM; omega
    exact_mod_cast this.ne'
  unfold eChar
  congr 2
  have hmC : (m : ℂ) = (g : ℂ) * ((m / g : ℕ) : ℂ) := by exact_mod_cast hgm.symm
  have hMC : (M : ℂ) = (g : ℂ) * ((M / g : ℕ) : ℂ) := by exact_mod_cast hgM.symm
  rw [hmC, hMC]
  field_simp [hgC, hMgC]

/- ### Hypotheses H1 and H2: Pure Weyl Exponential Sums on Root Seeds (ZERO `visits`!) -/

/-- **Simple Normality / Single-Letter Mod-`q` Weyl Criterion (OPEN — rational-base digit
equidistribution).** For every coprime `2 ≤ q < p`, every root seed `x ≥ 1` (`x = 1 ∨ q ≤ (q*x) % p`),
every divisor `M ≥ 2` of `q`, and every primitive frequency `1 ≤ m < M` (`m.Coprime M`), the
Cesàro exponential sum of `(ceilStep p q)^[j] x` at `m / M` tends to `0`. -/
def H1 : Prop :=
  ∀ (p q x M m : ℕ), 2 ≤ q → q < p → p.Coprime q →
    0 < x → (x = 1 ∨ q ≤ (q * x) % p) →
    2 ≤ M → M ∣ q → 1 ≤ m → m < M → m.Coprime M →
    Tendsto (fun N : ℕ =>
        (1 / (N : ℂ)) * ∑ j ∈ Finset.range N,
          Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) * (((ceilStep p q)^[j] x : ℕ) : ℂ) / (M : ℂ))))
      atTop (𝓝 0)

/-- **Higher-Order `q`-adic Cylinder / Multi-Letter Weyl Cancellation (OPEN — upgrades simple
normality to full Borel normality of all length-`k` digit blocks).** For every coprime `2 ≤ q < p`,
every root seed `x ≥ 1` (`x = 1 ∨ q ≤ (q*x) % p`), every `k ≥ 2`, every divisor `M` of `q^k` NOT
dividing `q`, and every primitive frequency `1 ≤ m < M` (`m.Coprime M`), the Cesàro exponential
sum of `(ceilStep p q)^[j] x` at `m / M` tends to `0`. -/
def H2 : Prop :=
  ∀ (p q x k M m : ℕ), 2 ≤ q → q < p → p.Coprime q →
    0 < x → (x = 1 ∨ q ≤ (q * x) % p) →
    2 ≤ k → M ∣ q ^ k → ¬ M ∣ q → 1 ≤ m → m < M → m.Coprime M →
    Tendsto (fun N : ℕ =>
        (1 / (N : ℂ)) * ∑ j ∈ Finset.range N,
          Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) * (((ceilStep p q)^[j] x : ℕ) : ℂ) / (M : ℂ))))
      atTop (𝓝 0)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2510_11723.main := by
  intro h1 h2 p q x hq_pos hqp hcop hx_pos k residue
  by_cases hqk1 : q ^ k = 1
  · exact tendsto_of_pow_eq_one hqk1 residue
  have hq2 : 2 ≤ q := by
    by_contra hlt
    have hq1 : q = 1 := by omega
    rw [hq1, one_pow] at hqk1
    exact hqk1 rfl
  have hk1 : 1 ≤ k := by
    by_contra hlt
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero] at hqk1
    exact hqk1 rfl
  have _ := ceilStep_iterate_shift (p := p) hq_pos
  obtain ⟨x₀, s, hx₀_pos, hx₀_root, hshift_eq⟩ := exists_root_seed hq2 hqp x hx_pos
  have hqk_pos : 1 ≤ q ^ k := Nat.one_le_pow k q hq_pos
  have hchar_zero : ∀ m ∈ Finset.Ico 1 (q ^ k),
      Tendsto (fun N : ℕ =>
          (1 / (N : ℂ)) * ∑ j ∈ Finset.range N, eChar (q ^ k) m ((ceilStep p q)^[j] x))
        atTop (𝓝 0) := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    obtain ⟨hm1, hmM⟩ := hm
    set g : ℕ := Nat.gcd m (q ^ k)
    set M' : ℕ := q ^ k / g
    set m' : ℕ := m / g
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left (q ^ k) (by omega)
    have hgm : g * m' = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m (q ^ k))
    have hgM : g * M' = q ^ k := Nat.mul_div_cancel' (Nat.gcd_dvd_right m (q ^ k))
    have hm'_pos : 1 ≤ m' := by
      by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hgm; omega
    have hm'_lt : m' < M' :=
      (Nat.mul_lt_mul_left hg_pos).mp (by rw [hgm, hgM]; exact hmM)
    have hM'_ge2 : 2 ≤ M' := by omega
    have hM'_dvd : M' ∣ q ^ k := ⟨g, by rw [mul_comm, hgM]⟩
    have hcop' : m'.Coprime M' := Nat.coprime_div_gcd_div_gcd hg_pos
    have hroot_sum :
        Tendsto (fun N : ℕ =>
            (1 / (N : ℂ)) * ∑ j ∈ Finset.range N, eChar M' m' ((ceilStep p q)^[j] x₀))
          atTop (𝓝 0) := by
      by_cases hdvdq : M' ∣ q
      · exact h1 p q x₀ M' m' hq2 hqp hcop hx₀_pos hx₀_root hM'_ge2 hdvdq hm'_pos hm'_lt hcop'
      · have hk2 : 2 ≤ k := by
          by_contra hlt
          have hk_eq1 : k = 1 := by omega
          rw [hk_eq1, pow_one] at hM'_dvd
          exact hdvdq hM'_dvd
        exact h2 p q x₀ k M' m' hq2 hqp hcop hx₀_pos hx₀_root hk2 hM'_dvd hdvdq hm'_pos hm'_lt hcop'
    have hshifted := tendsto_cesaro_shift
      (f := fun j => eChar M' m' ((ceilStep p q)^[j] x₀))
      (fun j => (norm_eChar M' m' _).le) s hroot_sum
    refine hshifted.congr fun N => ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Function.iterate_add_apply, hshift_eq]
    exact (eChar_reduce_gcd hm1 hmM _).symm
  have hsum_zero :
      Tendsto (fun N : ℕ =>
          (1 / ((q ^ k : ℕ) : ℂ)) *
            ∑ m ∈ Finset.Ico 1 (q ^ k),
              Complex.exp (-(2 * Real.pi * Complex.I * ((m : ℂ) * (residue.val : ℂ) / ((q ^ k : ℕ) : ℂ)))) *
                ((1 / (N : ℂ)) * ∑ j ∈ Finset.range N, eChar (q ^ k) m ((ceilStep p q)^[j] x)))
        atTop (𝓝 0) := by
    have hs := tendsto_finsetSum (Finset.Ico 1 (q ^ k)) (fun m hm => by
      simpa using (hchar_zero m hm).const_mul
        (Complex.exp (-(2 * Real.pi * Complex.I * ((m : ℂ) * (residue.val : ℂ) / ((q ^ k : ℕ) : ℂ))))))
    simpa using hs.const_mul (1 / ((q ^ k : ℕ) : ℂ))
  have hdiffC :
      Tendsto (fun N : ℕ =>
          ((visits p q x k N residue : ℝ) / (N : ℝ) : ℂ) - (1 / ((q ^ k : ℕ) : ℂ)))
        atTop (𝓝 0) := by
    refine hsum_zero.congr' ?_
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    exact ⟨1, fun N hN => (visits_fourier_eq hqk_pos N hN residue).symm⟩
  have hdiffR :
      Tendsto (fun N : ℕ =>
          (visits p q x k N residue : ℝ) / (N : ℝ) - 1 / ((q ^ k : ℕ) : ℝ))
        atTop (𝓝 0) := by
    have hre := (Complex.continuous_re.tendsto 0).comp hdiffC
    simp only [Complex.zero_re] at hre
    refine hre.congr fun N => ?_
    have h1 :
        (((visits p q x k N residue : ℝ) / (N : ℝ) - 1 / ((q ^ k : ℕ) : ℝ) : ℝ) : ℂ) =
        ((visits p q x k N residue : ℝ) / (N : ℝ) : ℂ) - (1 / ((q ^ k : ℕ) : ℂ)) := by
      push_cast; rfl
    change (((visits p q x k N residue : ℝ) / (N : ℝ) : ℂ) - (1 / ((q ^ k : ℕ) : ℂ))).re = _
    rw [← h1, Complex.ofReal_re]
  have hfinal := hdiffR.add tendsto_const_nhds (b := 1 / ((q ^ k : ℕ) : ℝ))
  simp only [zero_add] at hfinal
  exact hfinal.congr fun N => sub_add_cancel _ _

end OMA.R_arxiv_2510_11723_R1
