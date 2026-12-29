import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Proof of `TwinPrimes.twin_primes.R2.H1.R4.H2.R1.H2.R1.H3.R1.H1.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2`.

Recovers the smooth Fejér-convolved band sum `∑ h ∈ K i, β (r+1) h * b i h * G h`:
- In the unit-weight branch (`Or.inl`), we show `‖β (r+1) h‖ ≤ 1` for every `h : ℤ` by induction.
- In the finite character branch (`Or.inr`), we expand `β (r+1) h` by exact Fourier inversion on
  `ZMod Q` (`Q = 3 * ((r+1) * R)`), identify the Fourier multiplier as `R * (‖D z‖ / R)^(2*(r+1))`
  for the Dirichlet kernel `D z = ∑ u ∈ range R, e_Q(u * z)`, bound `(‖D z‖ / R) * (1 + |z|_min)
  ≤ 1 + 6 * (r + 1)` via geometric-sum cancellation and Jordan's inequality, and close with
  Parseval's identity `∑ z : ZMod Q, ‖D z‖^2 = R * Q`.
-/

open Finset Real
open scoped BigOperators Classical ComplexConjugate

private noncomputable def beta (R : ℕ) : ℕ → ℤ → ℂ :=
  Nat.rec (fun k => if k = 0 then (R : ℂ) else 0)
    (fun _ v k => (R : ℂ)⁻¹ ^ 2 * ∑ i ∈ range R, ∑ j ∈ range R, v (k - ((i : ℤ) - j)))

private lemma beta_zero (R : ℕ) (k : ℤ) :
    beta R 0 k = if k = 0 then (R : ℂ) else 0 := rfl

private lemma beta_succ (R n : ℕ) (k : ℤ) :
    beta R (n + 1) k =
      (R : ℂ)⁻¹ ^ 2 * ∑ i ∈ range R, ∑ j ∈ range R, beta R n (k - ((i : ℤ) - j)) := rfl

private lemma norm_beta_succ_le_one {R : ℕ} (hR : 0 < R) :
    ∀ n : ℕ, ∀ k : ℤ, ‖beta R (n + 1) k‖ ≤ 1 := by
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hRne : (R : ℝ) ≠ 0 := hRpos.ne'
  intro n
  induction n with
  | zero =>
    intro k
    rw [beta_succ, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
    have hinner : ∀ i ∈ range R,
        ‖∑ j ∈ range R, beta R 0 (k - ((i : ℤ) - j))‖ ≤ (R : ℝ) := by
      intro i _
      by_cases hex : ∃ j ∈ range R, k - ((i : ℤ) - j) = 0
      · rcases hex with ⟨j₀, hj₀, hkj⟩
        rw [Finset.sum_eq_single j₀]
        · rw [beta_zero, if_pos hkj, Complex.norm_natCast]
        · intro j _ hne
          rw [beta_zero, if_neg]
          omega
        · intro hnot; exact (hnot hj₀).elim
      · push Not at hex
        have hzero : (∑ j ∈ range R, beta R 0 (k - ((i : ℤ) - j))) = 0 :=
          Finset.sum_eq_zero fun j hj => by rw [beta_zero, if_neg (hex j hj)]
        rw [hzero, norm_zero]
        positivity
    have hsum : ‖∑ i ∈ range R, ∑ j ∈ range R, beta R 0 (k - ((i : ℤ) - j))‖ ≤
        (R : ℝ) * (R : ℝ) := by
      calc
        ‖∑ i ∈ range R, ∑ j ∈ range R, beta R 0 (k - ((i : ℤ) - j))‖
            ≤ ∑ i ∈ range R, ‖∑ j ∈ range R, beta R 0 (k - ((i : ℤ) - j))‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ range R, (R : ℝ) := Finset.sum_le_sum hinner
        _ = (R : ℝ) * (R : ℝ) := by simp
    calc
      (R : ℝ)⁻¹ ^ 2 * ‖∑ i ∈ range R, ∑ j ∈ range R, beta R 0 (k - ((i : ℤ) - j))‖
          ≤ (R : ℝ)⁻¹ ^ 2 * ((R : ℝ) * (R : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := by field_simp
  | succ n ih =>
    intro k
    rw [beta_succ, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
    have hsum : ‖∑ i ∈ range R, ∑ j ∈ range R, beta R (n + 1) (k - ((i : ℤ) - j))‖ ≤
        (R : ℝ) * (R : ℝ) := by
      calc
        ‖∑ i ∈ range R, ∑ j ∈ range R, beta R (n + 1) (k - ((i : ℤ) - j))‖
            ≤ ∑ i ∈ range R, ‖∑ j ∈ range R, beta R (n + 1) (k - ((i : ℤ) - j))‖ :=
              norm_sum_le _ _
        _ ≤ ∑ i ∈ range R, ∑ j ∈ range R, ‖beta R (n + 1) (k - ((i : ℤ) - j))‖ :=
              Finset.sum_le_sum fun _ _ => norm_sum_le _ _
        _ ≤ ∑ _i ∈ range R, ∑ _j ∈ range R, (1 : ℝ) :=
              Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => ih _
        _ = (R : ℝ) * (R : ℝ) := by simp
    calc
      (R : ℝ)⁻¹ ^ 2 * ‖∑ i ∈ range R, ∑ j ∈ range R, beta R (n + 1) (k - ((i : ℤ) - j))‖
          ≤ (R : ℝ)⁻¹ ^ 2 * ((R : ℝ) * (R : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := by field_simp

private lemma beta_eq_zero_of_not_mem_Icc (R : ℕ) :
    ∀ n : ℕ, ∀ k : ℤ, k ∉ Icc (-(n * R : ℤ)) (n * R) → beta R n k = 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    rw [beta_zero, if_neg]
    intro h0
    apply hk
    simp [h0]
  | succ n ih =>
    intro k hk
    rw [beta_succ]
    have hsum : (∑ i ∈ range R, ∑ j ∈ range R, beta R n (k - ((i : ℤ) - j))) = 0 := by
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ih _ ?_
      rw [mem_range] at hi hj
      rw [mem_Icc] at hk ⊢
      have hmul : ((n + 1 : ℕ) : ℤ) * (R : ℤ) = (n : ℤ) * R + R := by push_cast; ring
      omega
    rw [hsum, mul_zero]

private lemma norm_stdAddChar {Q : ℕ} [NeZero Q] (x : ZMod Q) :
    ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

private lemma conj_stdAddChar {Q : ℕ} [NeZero Q] (x : ZMod Q) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have h1 : ZMod.stdAddChar x * ZMod.stdAddChar (-x) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have h2 : ZMod.stdAddChar x * conj (ZMod.stdAddChar x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_stdAddChar]
    norm_num
  have hne : ZMod.stdAddChar x ≠ 0 := by
    intro h0
    have := norm_stdAddChar x
    rw [h0, norm_zero] at this
    norm_num at this
  exact mul_left_cancel₀ hne (h2.trans h1.symm)

private lemma sum_stdAddChar_mul {Q : ℕ} [NeZero Q] (a : ZMod Q) :
    (∑ z : ZMod Q, ZMod.stdAddChar (a * z)) = if a = 0 then (Q : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [ZMod.card]
  · rw [if_neg ha]
    have hchar : ZMod.stdAddChar a ≠ 1 := by
      intro h1
      apply ha
      apply ZMod.injective_stdAddChar
      rw [h1, AddChar.map_zero_eq_one]
    have hshift :
        ZMod.stdAddChar a * (∑ z : ZMod Q, ZMod.stdAddChar (a * z)) =
          ∑ z : ZMod Q, ZMod.stdAddChar (a * z) := by
      rw [Finset.mul_sum]
      have hterm :
          (∑ z : ZMod Q, ZMod.stdAddChar a * ZMod.stdAddChar (a * z)) =
            ∑ z : ZMod Q, ZMod.stdAddChar (a * (z + 1)) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← AddChar.map_add_eq_mul, mul_add, mul_one, add_comm]
      rw [hterm]
      exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod Q)) _ _ (fun _ => rfl)
    have hprod :
        (ZMod.stdAddChar a - 1) * (∑ z : ZMod Q, ZMod.stdAddChar (a * z)) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hchar)

private noncomputable def dirSum (Q R : ℕ) [NeZero Q] (z : ZMod Q) : ℂ :=
  ∑ u ∈ range R, ZMod.stdAddChar ((u : ZMod Q) * z)

private lemma conj_dirSum {Q R : ℕ} [NeZero Q] (z : ZMod Q) :
    conj (dirSum Q R z) = dirSum Q R (-z) := by
  unfold dirSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [conj_stdAddChar, mul_neg]

private lemma norm_dirSum_le (Q R : ℕ) [NeZero Q] (z : ZMod Q) :
    ‖dirSum Q R z‖ ≤ (R : ℝ) := by
  unfold dirSum
  calc
    ‖∑ u ∈ range R, ZMod.stdAddChar ((u : ZMod Q) * z)‖
        ≤ ∑ u ∈ range R, ‖ZMod.stdAddChar ((u : ZMod Q) * z)‖ := norm_sum_le _ _
    _ = ∑ _u ∈ range R, (1 : ℝ) := Finset.sum_congr rfl fun u _ => norm_stdAddChar _
    _ = (R : ℝ) := by simp

private lemma fourier_beta {Q R : ℕ} [NeZero Q] (z : ZMod Q) :
    ∀ n : ℕ,
      (∑ k ∈ Icc (-(n * R : ℤ)) (n * R), beta R n k * ZMod.stdAddChar ((k : ZMod Q) * z)) =
        (R : ℂ) * ((R : ℂ)⁻¹ ^ 2 * (dirSum Q R z * dirSum Q R (-z))) ^ n := by
  intro n
  induction n with
  | zero =>
    simp [beta_zero]
  | succ n ih =>
    have hstep :
        (∑ k ∈ Icc (-((n + 1 : ℕ) * R : ℤ)) ((n + 1 : ℕ) * R),
            beta R (n + 1) k * ZMod.stdAddChar ((k : ZMod Q) * z)) =
          (R : ℂ)⁻¹ ^ 2 *
            ∑ i ∈ range R, ∑ j ∈ range R,
              ∑ k ∈ Icc (-((n + 1 : ℕ) * R : ℤ)) ((n + 1 : ℕ) * R),
                beta R n (k - ((i : ℤ) - j)) * ZMod.stdAddChar ((k : ZMod Q) * z) := by
      simp_rw [beta_succ, mul_assoc, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
    rw [hstep]
    have hshift :
        ∀ i ∈ range R, ∀ j ∈ range R,
          (∑ k ∈ Icc (-((n + 1 : ℕ) * R : ℤ)) ((n + 1 : ℕ) * R),
              beta R n (k - ((i : ℤ) - j)) * ZMod.stdAddChar ((k : ZMod Q) * z)) =
            ZMod.stdAddChar ((i : ZMod Q) * z) * ZMod.stdAddChar ((j : ZMod Q) * (-z)) *
              ∑ m ∈ Icc (-(n * R : ℤ)) (n * R), beta R n m * ZMod.stdAddChar ((m : ZMod Q) * z) := by
      intro i hi j hj
      rw [mem_range] at hi hj
      let d : ℤ := (i : ℤ) - j
      have hsub :
          (Icc (-(n * R : ℤ)) (n * R)).image (fun m => m + d) ⊆
            Icc (-((n + 1 : ℕ) * R : ℤ)) ((n + 1 : ℕ) * R) := by
        intro k hk
        rcases mem_image.mp hk with ⟨m, hm, rfl⟩
        rw [mem_Icc] at hm ⊢
        have hmul : ((n + 1 : ℕ) : ℤ) * (R : ℤ) = (n : ℤ) * R + R := by push_cast; ring
        omega
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hsub' : m + d - ((i : ℤ) - j) = m := by dsimp [d]; ring
        rw [hsub']
        have hcast : (((m + d : ℤ) : ZMod Q) * z) =
            (i : ZMod Q) * z + ((j : ZMod Q) * (-z) + (m : ZMod Q) * z) := by
          dsimp [d]
          push_cast
          ring
        rw [hcast, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
        ring
      · intro k _ hk_not
        have hm_not : k - d ∉ Icc (-(n * R : ℤ)) (n * R) := by
          intro hm
          apply hk_not
          exact mem_image.mpr ⟨k - d, hm, by ring⟩
        rw [beta_eq_zero_of_not_mem_Icc R n (k - d) hm_not, zero_mul]
    have hdouble :
        (∑ i ∈ range R, ∑ j ∈ range R,
            ∑ k ∈ Icc (-((n + 1 : ℕ) * R : ℤ)) ((n + 1 : ℕ) * R),
              beta R n (k - ((i : ℤ) - j)) * ZMod.stdAddChar ((k : ZMod Q) * z)) =
          (dirSum Q R z * dirSum Q R (-z)) *
            ∑ m ∈ Icc (-(n * R : ℤ)) (n * R), beta R n m * ZMod.stdAddChar ((m : ZMod Q) * z) := by
      calc
        (∑ i ∈ range R, ∑ j ∈ range R,
            ∑ k ∈ Icc (-((n + 1 : ℕ) * R : ℤ)) ((n + 1 : ℕ) * R),
              beta R n (k - ((i : ℤ) - j)) * ZMod.stdAddChar ((k : ZMod Q) * z))
            = ∑ i ∈ range R, ∑ j ∈ range R,
                ZMod.stdAddChar ((i : ZMod Q) * z) * ZMod.stdAddChar ((j : ZMod Q) * (-z)) *
                  ∑ m ∈ Icc (-(n * R : ℤ)) (n * R),
                    beta R n m * ZMod.stdAddChar ((m : ZMod Q) * z) :=
              Finset.sum_congr rfl fun i hi =>
                Finset.sum_congr rfl fun j hj => hshift i hi j hj
        _ = (∑ i ∈ range R, ∑ j ∈ range R,
                ZMod.stdAddChar ((i : ZMod Q) * z) * ZMod.stdAddChar ((j : ZMod Q) * (-z))) *
              ∑ m ∈ Icc (-(n * R : ℤ)) (n * R),
                beta R n m * ZMod.stdAddChar ((m : ZMod Q) * z) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul]
        _ = (dirSum Q R z * dirSum Q R (-z)) *
              ∑ m ∈ Icc (-(n * R : ℤ)) (n * R),
                beta R n m * ZMod.stdAddChar ((m : ZMod Q) * z) := by
              congr 1
              unfold dirSum
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
    rw [hdouble, ih]
    ring

private lemma beta_fourier_inversion {r R : ℕ}
    (Q : ℕ) (hQ : Q = 3 * ((r + 1) * R)) [NeZero Q]
    (h : ℤ) (hh : h.natAbs < 2 * ((r + 1) * R)) :
    beta R (r + 1) h =
      (Q : ℂ)⁻¹ * ∑ z : ZMod Q,
        (∑ k ∈ Icc (-(((r + 1) * R : ℕ) : ℤ)) (((r + 1) * R : ℕ) : ℤ),
          beta R (r + 1) k * ZMod.stdAddChar ((k : ZMod Q) * z)) *
          ZMod.stdAddChar (((-h : ℤ) : ZMod Q) * z) := by
  let N : ℕ := (r + 1) * R
  have hQne : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Q)
  have hswap :
      (∑ z : ZMod Q,
        (∑ k ∈ Icc (-(N : ℤ)) (N : ℤ),
          beta R (r + 1) k * ZMod.stdAddChar ((k : ZMod Q) * z)) *
          ZMod.stdAddChar (((-h : ℤ) : ZMod Q) * z)) =
      ∑ k ∈ Icc (-(N : ℤ)) (N : ℤ),
        beta R (r + 1) k * ∑ z : ZMod Q, ZMod.stdAddChar ((((k - h : ℤ) : ZMod Q)) * z) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    push_cast
    ring
  rw [hswap]
  have heq :
      ∀ k ∈ Icc (-(N : ℤ)) (N : ℤ),
        (((k - h : ℤ) : ZMod Q) = 0) ↔ k = h := by
    intro k hk
    rw [mem_Icc] at hk
    constructor
    · intro h0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
      rcases h0 with ⟨t, ht⟩
      have hlt : (k - h).natAbs < Q := by omega
      have hzero : k - h = 0 := by
        by_contra hne
        have htne : t ≠ 0 := by
          intro ht0
          apply hne
          rw [ht, ht0, mul_zero]
        have hge : Q ≤ (k - h).natAbs := by
          rw [ht, Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.le_mul_of_pos_right Q (Int.natAbs_pos.mpr htne)
        omega
      omega
    · rintro rfl
      simp
  have hcollapse :
      (∑ k ∈ Icc (-(N : ℤ)) (N : ℤ),
        beta R (r + 1) k * ∑ z : ZMod Q, ZMod.stdAddChar ((((k - h : ℤ) : ZMod Q)) * z)) =
      (Q : ℂ) * beta R (r + 1) h := by
    have h1 :
        (∑ k ∈ Icc (-(N : ℤ)) (N : ℤ),
          beta R (r + 1) k * ∑ z : ZMod Q, ZMod.stdAddChar ((((k - h : ℤ) : ZMod Q)) * z)) =
        ∑ k ∈ Icc (-(N : ℤ)) (N : ℤ), if k = h then (Q : ℂ) * beta R (r + 1) k else 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [sum_stdAddChar_mul]
      by_cases hkh : k = h
      · rw [if_pos ((heq k hk).mpr hkh), if_pos hkh, mul_comm]
      · rw [if_neg (mt (heq k hk).mp hkh), if_neg hkh, mul_zero]
    rw [h1, Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · have hmem' : h ∉ Icc (-((r + 1 : ℕ) * R : ℤ)) ((r + 1 : ℕ) * R) := by
        simpa [N] using hmem
      rw [beta_eq_zero_of_not_mem_Icc R (r + 1) h hmem', mul_zero]
  rw [hcollapse, inv_mul_cancel_left₀ hQne]

private lemma parseval_dirSum {Q R : ℕ} [NeZero Q] (hRQ : R < Q) :
    (∑ z : ZMod Q, ‖dirSum Q R z‖ ^ 2) = (R : ℝ) * (Q : ℝ) := by
  apply Complex.ofReal_injective
  push_cast
  have hterm : ∀ z : ZMod Q,
      ((‖dirSum Q R z‖ : ℂ) ^ 2) = dirSum Q R z * dirSum Q R (-z) := by
    intro z
    rw [← conj_dirSum, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  simp_rw [hterm]
  have hexpand :
      (∑ z : ZMod Q, dirSum Q R z * dirSum Q R (-z)) =
        ∑ u ∈ range R, ∑ v ∈ range R,
          ∑ z : ZMod Q, ZMod.stdAddChar ((((u : ℤ) - v : ℤ) : ZMod Q) * z) := by
    unfold dirSum
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← AddChar.map_add_eq_mul]
    congr 1
    push_cast
    ring
  rw [hexpand]
  have hinner :
      ∀ u ∈ range R, ∀ v ∈ range R,
        (∑ z : ZMod Q, ZMod.stdAddChar ((((u : ℤ) - v : ℤ) : ZMod Q) * z)) =
          if u = v then (Q : ℂ) else 0 := by
    intro u hu v hv
    rw [mem_range] at hu hv
    rw [sum_stdAddChar_mul]
    have hiff : (((u : ℤ) - v : ℤ) : ZMod Q) = 0 ↔ u = v := by
      constructor
      · intro h0
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
        rcases h0 with ⟨t, ht⟩
        have hlt : ((u : ℤ) - v).natAbs < Q := by omega
        have hzero : (u : ℤ) - v = 0 := by
          by_contra hne
          have htne : t ≠ 0 := by
            intro ht0
            apply hne
            rw [ht, ht0, mul_zero]
          have hge : Q ≤ ((u : ℤ) - v).natAbs := by
            rw [ht, Int.natAbs_mul, Int.natAbs_natCast]
            exact Nat.le_mul_of_pos_right Q (Int.natAbs_pos.mpr htne)
          omega
        omega
      · rintro rfl
        simp
    by_cases huv : u = v
    · rw [if_pos (hiff.mpr huv), if_pos huv]
    · rw [if_neg (mt hiff.mp huv), if_neg huv]
  calc
    (∑ u ∈ range R, ∑ v ∈ range R,
        ∑ z : ZMod Q, ZMod.stdAddChar ((((u : ℤ) - v : ℤ) : ZMod Q) * z))
        = ∑ u ∈ range R, ∑ v ∈ range R, if u = v then (Q : ℂ) else 0 :=
          Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => hinner u hu v hv
    _ = ∑ u ∈ range R, (Q : ℂ) := by
          refine Finset.sum_congr rfl fun u hu => ?_
          rw [Finset.sum_ite_eq, if_pos hu]
    _ = (R : ℂ) * (Q : ℂ) := by simp

private lemma norm_exp_mul_I_sub_one (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (θ / 2)| := by
  have hdiff :
      Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((-(θ / 2) : ℝ) : ℂ) * Complex.I) =
      2 * Complex.I * (Real.sin (θ / 2) : ℂ) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  have hfac :
      Complex.exp ((θ : ℂ) * Complex.I) - 1 =
        Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
          (2 * Complex.I * (Real.sin (θ / 2) : ℂ)) := by
    rw [← hdiff, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have h1 : ((θ / 2 : ℝ) : ℂ) * Complex.I + ((θ / 2 : ℝ) : ℂ) * Complex.I =
        (θ : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : ((θ / 2 : ℝ) : ℂ) * Complex.I + ((-(θ / 2) : ℝ) : ℂ) * Complex.I = 0 := by
      push_cast; ring
    rw [h1, h2, Complex.exp_zero]
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    norm_mul, norm_mul, Complex.norm_two, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

private lemma geom_sum_mul_sub_one (ω : ℂ) :
    ∀ n : ℕ, (∑ u ∈ range n, ω ^ u) * (ω - 1) = ω ^ n - 1
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, add_mul, geom_sum_mul_sub_one ω n]
    ring

private lemma norm_dirSum_mul_one_add_valMinAbs_le {r R Q : ℕ}
    (hR : 0 < R) (hQ : Q = 3 * ((r + 1) * R)) [NeZero Q] (z : ZMod Q) :
    (‖dirSum Q R z‖ / (R : ℝ)) * (1 + (z.valMinAbs.natAbs : ℝ)) ≤ 1 + 6 * ((r : ℝ) + 1) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (NeZero.pos Q)
  have htriv : ‖dirSum Q R z‖ / (R : ℝ) ≤ 1 :=
    (div_le_one hRpos).mpr (norm_dirSum_le Q R z)
  by_cases hz : z = 0
  · subst hz
    have h0 : ((0 : ZMod Q).valMinAbs.natAbs : ℝ) = 0 := by simp
    rw [h0, add_zero, mul_one]
    linarith [Nat.cast_nonneg (α := ℝ) r]
  · let m : ℤ := z.valMinAbs
    have hm_ne : m ≠ 0 := by
      dsimp [m]
      exact (ZMod.valMinAbs_eq_zero z).not.mpr hz
    have hm_le : m.natAbs ≤ Q / 2 := ZMod.natAbs_valMinAbs_le z
    have h2m_le : 2 * (m.natAbs : ℝ) ≤ (Q : ℝ) := by
      have hnat : 2 * m.natAbs ≤ Q := by omega
      exact_mod_cast hnat
    let θ : ℝ := 2 * Real.pi * (m : ℝ) / (Q : ℝ)
    let ω : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hω : ZMod.stdAddChar z = ω := by
      rw [← ZMod.coe_valMinAbs z, ZMod.stdAddChar_coe]
      dsimp [ω, θ, m]
      congr 1
      push_cast
      ring
    have hdir_geom : dirSum Q R z = ∑ u ∈ range R, ω ^ u := by
      unfold dirSum
      refine Finset.sum_congr rfl fun u _ => ?_
      have hpow : ZMod.stdAddChar ((u : ZMod Q) * z) = (ZMod.stdAddChar z) ^ u := by
        rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
      rw [hpow, hω]
    have hgeom : dirSum Q R z * (ω - 1) = ω ^ R - 1 := by
      rw [hdir_geom, geom_sum_mul_sub_one]
    have hnorm_ω : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hnorm_rhs : ‖ω ^ R - 1‖ ≤ 2 := by
      calc
        ‖ω ^ R - 1‖ ≤ ‖ω ^ R‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = ‖ω‖ ^ R + 1 := by rw [norm_pow, norm_one]
        _ = 2 := by rw [hnorm_ω, one_pow]; norm_num
    have hprod_le : ‖dirSum Q R z‖ * ‖ω - 1‖ ≤ 2 := by
      rw [← norm_mul, hgeom]
      exact hnorm_rhs
    have hhalf_abs : |θ / 2| = Real.pi * (m.natAbs : ℝ) / (Q : ℝ) := by
      have hθ2 : θ / 2 = Real.pi * (m : ℝ) / (Q : ℝ) := by dsimp [θ]; ring
      rw [hθ2, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hQpos]
      congr 2
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hhalf_le : |θ / 2| ≤ Real.pi / 2 := by
      rw [hhalf_abs, div_le_div_iff₀ hQpos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [Real.pi_pos, h2m_le]
    have hsin_lb : 2 * (m.natAbs : ℝ) / (Q : ℝ) ≤ |Real.sin (θ / 2)| := by
      have hj := Real.mul_abs_le_abs_sin hhalf_le
      rw [hhalf_abs] at hj
      have hsimp : 2 / Real.pi * (Real.pi * (m.natAbs : ℝ) / (Q : ℝ)) =
          2 * (m.natAbs : ℝ) / (Q : ℝ) := by
        field_simp [Real.pi_ne_zero]
      linarith
    have hω_sub_lb : 4 * (m.natAbs : ℝ) / (Q : ℝ) ≤ ‖ω - 1‖ := by
      rw [show ω = Complex.exp ((θ : ℂ) * Complex.I) from rfl, norm_exp_mul_I_sub_one]
      have h4 : 4 * (m.natAbs : ℝ) / (Q : ℝ) = 2 * (2 * (m.natAbs : ℝ) / (Q : ℝ)) := by ring
      linarith
    have hmul_lb :
        ‖dirSum Q R z‖ * (4 * (m.natAbs : ℝ) / (Q : ℝ)) ≤ 2 :=
      le_trans (mul_le_mul_of_nonneg_left hω_sub_lb (norm_nonneg _)) hprod_le
    have hQ_real : (Q : ℝ) = 3 * (((r : ℝ) + 1) * (R : ℝ)) := by
      rw [hQ]
      push_cast
      ring
    have hmain : (‖dirSum Q R z‖ / (R : ℝ)) * (m.natAbs : ℝ) ≤ 3 / 2 * ((r : ℝ) + 1) := by
      have h1 : 4 * (‖dirSum Q R z‖ * (m.natAbs : ℝ)) ≤ 2 * (Q : ℝ) := by
        have h' := (mul_le_mul_iff_left₀ hQpos).mpr hmul_lb
        have hl : (Q : ℝ) * (‖dirSum Q R z‖ * (4 * (m.natAbs : ℝ) / (Q : ℝ))) =
            4 * (‖dirSum Q R z‖ * (m.natAbs : ℝ)) := by
          field_simp [hQpos.ne']
        linarith
      have h2 : ‖dirSum Q R z‖ * (m.natAbs : ℝ) ≤ 3 / 2 * ((r : ℝ) + 1) * (R : ℝ) := by
        linarith [hQ_real]
      rw [div_mul_eq_mul_div, div_le_iff₀ hRpos]
      exact h2
    calc
      (‖dirSum Q R z‖ / (R : ℝ)) * (1 + (m.natAbs : ℝ))
          = ‖dirSum Q R z‖ / (R : ℝ) + (‖dirSum Q R z‖ / (R : ℝ)) * (m.natAbs : ℝ) := by ring
      _ ≤ 1 + 3 / 2 * ((r : ℝ) + 1) := add_le_add htriv hmain
      _ ≤ 1 + 6 * ((r : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) r]

theorem OMA.solution :
    OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro r R i G M hM hi Q _ β K0 b0 hDisj
  have hR : 0 < R := by
    by_contra hle
    have hR0 : R = 0 := by omega
    have hpos : (0 : ℝ) < 4 / 5 * (5 / 4 : ℝ) ^ i := by positivity
    rw [hR0, mul_zero, Nat.cast_zero] at hi
    linarith
  rcases hDisj with hUnit | hChar
  · exact hUnit (beta R (r + 1)) fun h _ => norm_beta_succ_le_one hR r h
  · let N : ℕ := (r + 1) * R
    let K : Finset ℤ :=
      let w := (5 / 4 : ℝ) ^ i
      let m := ⌊5 / 4 * w⌋₊
      (Icc (-(m : ℤ)) (m : ℤ)).filter (fun h : ℤ => (h.natAbs : ℝ) / w ∈ Set.Icc (4 / 5 : ℝ) (5 / 4))
    let b : ℤ → ℂ := fun h =>
      let z : ℝ := h.natAbs / (5 / 4 : ℝ) ^ i
      (smoothTransition (5 * z - 4) - smoothTransition (5 * (z / (5 / 4)) - 4) : ℝ)
    change ‖∑ h ∈ K, beta R (r + 1) h * b h * G h‖ ≤ M
    have hK_bound : ∀ h ∈ K, h.natAbs < 2 * N := by
      intro h hh
      have hmem := (mem_filter.mp hh).2
      have hwpos : (0 : ℝ) < (5 / 4 : ℝ) ^ i := by positivity
      have hle : (h.natAbs : ℝ) / (5 / 4 : ℝ) ^ i ≤ 5 / 4 := hmem.2
      have h1 : (h.natAbs : ℝ) ≤ 5 / 4 * (5 / 4 : ℝ) ^ i := (div_le_iff₀ hwpos).mp hle
      have h2 : (h.natAbs : ℝ) < (2 * N : ℕ) := by
        have hN : (4 / 5 : ℝ) * (5 / 4 : ℝ) ^ i < (N : ℝ) := by
          simpa [N] using hi
        push_cast
        linarith
      exact_mod_cast h2
    let W : ZMod Q → ℂ := fun z =>
      ∑ k ∈ Icc (-(N : ℤ)) (N : ℤ), beta R (r + 1) k * ZMod.stdAddChar ((k : ZMod Q) * z)
    have hexpand :
        (∑ h ∈ K, beta R (r + 1) h * b h * G h) =
          (Q : ℂ)⁻¹ * ∑ z : ZMod Q,
            W z * ∑ h ∈ K, ZMod.stdAddChar (((-h : ℤ) : ZMod Q) * z) * b h * G h := by
      have h1 :
          (∑ h ∈ K, beta R (r + 1) h * b h * G h) =
            ∑ h ∈ K, ((Q : ℂ)⁻¹ * ∑ z : ZMod Q,
              W z * ZMod.stdAddChar (((-h : ℤ) : ZMod Q) * z)) * b h * G h := by
        refine Finset.sum_congr rfl fun h hh => ?_
        rw [beta_fourier_inversion Q rfl h (hK_bound h hh)]
      rw [h1]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      ring
    rw [hexpand, norm_mul, norm_inv, Complex.norm_natCast]
    have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
    have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (NeZero.pos Q)
    have hRQ : R < Q := by
      change R < 3 * ((r + 1) * R)
      nlinarith
    have hCpos : (0 : ℝ) < 1 + 6 * ((r : ℝ) + 1) := by positivity
    have hW_norm : ∀ z : ZMod Q,
        ‖W z‖ = (‖dirSum Q R z‖ ^ 2 / (R : ℝ)) * (‖dirSum Q R z‖ / (R : ℝ)) ^ (2 * r) := by
      intro z
      have hWz : W z = (R : ℂ) * ((R : ℂ)⁻¹ ^ 2 * (dirSum Q R z * dirSum Q R (-z))) ^ (r + 1) := by
        simpa [W, N] using fourier_beta (Q := Q) (R := R) z (r + 1)
      rw [hWz, norm_mul, Complex.norm_natCast, norm_pow, norm_mul, norm_pow, norm_inv,
        Complex.norm_natCast, norm_mul, ← conj_dirSum, Complex.norm_conj]
      have hbase : (R : ℝ)⁻¹ ^ 2 * (‖dirSum Q R z‖ * ‖dirSum Q R z‖) =
          (‖dirSum Q R z‖ / (R : ℝ)) ^ 2 := by
        field_simp [hRpos.ne']
      rw [hbase, ← pow_mul, show 2 * (r + 1) = 2 + 2 * r by omega, pow_add, div_pow]
      field_simp [hRpos.ne']
    have hterm_le : ∀ z : ZMod Q,
        ‖W z * ∑ h ∈ K, ZMod.stdAddChar (((-h : ℤ) : ZMod Q) * z) * b h * G h‖ ≤
          (‖dirSum Q R z‖ ^ 2 / (R : ℝ)) * M := by
      intro z
      rw [norm_mul]
      have hCz := hChar z
      have h1 :
          ‖W z‖ * ‖∑ h ∈ K, ZMod.stdAddChar (((-h : ℤ) : ZMod Q) * z) * b h * G h‖ ≤
            ‖W z‖ * ((1 + (z.valMinAbs.natAbs : ℝ)) ^ (2 * r) *
              (M / (1 + 6 * ((r : ℝ) + 1)) ^ (2 * r))) :=
        mul_le_mul_of_nonneg_left hCz (norm_nonneg _)
      refine h1.trans ?_
      rw [hW_norm z]
      have hpow_le :
          (‖dirSum Q R z‖ / (R : ℝ)) ^ (2 * r) * (1 + (z.valMinAbs.natAbs : ℝ)) ^ (2 * r) ≤
            (1 + 6 * ((r : ℝ) + 1)) ^ (2 * r) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity)
          (norm_dirSum_mul_one_add_valMinAbs_le hR rfl z) (2 * r)
      have hfrac_le :
          ((‖dirSum Q R z‖ / (R : ℝ)) ^ (2 * r) * (1 + (z.valMinAbs.natAbs : ℝ)) ^ (2 * r)) /
            (1 + 6 * ((r : ℝ) + 1)) ^ (2 * r) ≤ 1 :=
        (div_le_one (pow_pos hCpos (2 * r))).mpr hpow_le
      have hrearr :
          (‖dirSum Q R z‖ ^ 2 / (R : ℝ)) * (‖dirSum Q R z‖ / (R : ℝ)) ^ (2 * r) *
            ((1 + (z.valMinAbs.natAbs : ℝ)) ^ (2 * r) *
              (M / (1 + 6 * ((r : ℝ) + 1)) ^ (2 * r))) =
          ((‖dirSum Q R z‖ ^ 2 / (R : ℝ)) * M) *
            (((‖dirSum Q R z‖ / (R : ℝ)) ^ (2 * r) * (1 + (z.valMinAbs.natAbs : ℝ)) ^ (2 * r)) /
              (1 + 6 * ((r : ℝ) + 1)) ^ (2 * r)) := by
        ring
      rw [hrearr]
      calc
        ((‖dirSum Q R z‖ ^ 2 / (R : ℝ)) * M) *
            (((‖dirSum Q R z‖ / (R : ℝ)) ^ (2 * r) * (1 + (z.valMinAbs.natAbs : ℝ)) ^ (2 * r)) /
              (1 + 6 * ((r : ℝ) + 1)) ^ (2 * r))
            ≤ ((‖dirSum Q R z‖ ^ 2 / (R : ℝ)) * M) * 1 :=
              mul_le_mul_of_nonneg_left hfrac_le (by positivity)
        _ = (‖dirSum Q R z‖ ^ 2 / (R : ℝ)) * M := mul_one _
    calc
      (Q : ℝ)⁻¹ *
          ‖∑ z : ZMod Q, W z * ∑ h ∈ K, ZMod.stdAddChar (((-h : ℤ) : ZMod Q) * z) * b h * G h‖
          ≤ (Q : ℝ)⁻¹ * ∑ z : ZMod Q,
              ‖W z * ∑ h ∈ K, ZMod.stdAddChar (((-h : ℤ) : ZMod Q) * z) * b h * G h‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (Q : ℝ)⁻¹ * ∑ z : ZMod Q, (‖dirSum Q R z‖ ^ 2 / (R : ℝ)) * M :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hterm_le z) (by positivity)
      _ = (Q : ℝ)⁻¹ * (((∑ z : ZMod Q, ‖dirSum Q R z‖ ^ 2) / (R : ℝ)) * M) := by
            rw [← Finset.sum_mul, ← Finset.sum_div]
      _ = (Q : ℝ)⁻¹ * ((((R : ℝ) * (Q : ℝ)) / (R : ℝ)) * M) := by
            rw [parseval_dirSum hRQ]
      _ = M := by field_simp [hRpos.ne', hQpos.ne']
