import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Change of twist by Abel summation, as in the proof of Lemma A.7 in Matomäki, Radziwiłł,
and Tao, An averaged form of Chowla's conjecture, arXiv:1503.05121v3, Appendix A.
Write `b n = a n * n ^ (-i c)` and `w n = n ^ (i (c - t))`. Then the sum with twist `t` is
the sum of `b n * w n`. Put `β = S m / m` and `E n = S n - n β`. Summation by parts gives
`S t m - V * S c m = β * (∑ w n - m V) - ∑ E n * (w (n + 1) - w n)`.
The first part is the power sum estimate H2. Since `|w (n + 1) - w n| ≤ |c - t| / n`, the
second part is at most `|c - t|` times the averaged Lipschitz sum of H1.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

open Finset
open scoped Classical

noncomputable section

private theorem icc_range {M : Type*} [AddCommMonoid M] (g : ℕ → M) (k : ℕ) :
    (∑ n ∈ Icc 1 k, g n) = ∑ n ∈ range k, g (n + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

private theorem abel_range (E w : ℕ → ℂ) (hE : E 0 = 0) (k : ℕ) :
    (∑ n ∈ range k, (E (n + 1) - E n) * w (n + 1)) =
      E k * w k - ∑ n ∈ range k, E n * (w (n + 1) - w n) := by
  induction k with
  | zero => simp [hE]
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

private theorem step_bound (δ : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ‖Complex.exp ((δ * Real.log ((n + 1 : ℕ) : ℝ) : ℝ) * Complex.I) -
      Complex.exp ((δ * Real.log (n : ℝ) : ℝ) * Complex.I)‖ ≤ |δ| / n := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  set x : ℝ := δ * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) with hx
  have hsplit : Complex.exp ((δ * Real.log ((n + 1 : ℕ) : ℝ) : ℝ) * Complex.I) =
      Complex.exp ((δ * Real.log (n : ℝ) : ℝ) * Complex.I) * Complex.exp (Complex.I * x) := by
    rw [← Complex.exp_add]
    congr 1
    rw [hx]
    push_cast
    ring
  rw [hsplit, show Complex.exp ((δ * Real.log (n : ℝ) : ℝ) * Complex.I) *
      Complex.exp (Complex.I * x) - Complex.exp ((δ * Real.log (n : ℝ) : ℝ) * Complex.I) =
      Complex.exp ((δ * Real.log (n : ℝ) : ℝ) * Complex.I) * (Complex.exp (Complex.I * x) - 1) by ring,
    norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  have hlog0 : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
    rw [sub_nonneg]
    apply Real.log_le_log hnr
    push_cast
    linarith
  have hlog1 : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / n := by
    rw [← Real.log_div (by positivity) hnr.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    push_cast
    field_simp
    linarith
  rw [Real.norm_eq_abs, hx, abs_mul, abs_of_nonneg hlog0]
  calc
    _ ≤ |δ| * (1 / n) := mul_le_mul_of_nonneg_left hlog1 (abs_nonneg _)
    _ = _ := by ring

private theorem glue (b : ℕ → ℂ) (hb : ∀ n, 1 ≤ n → ‖b n‖ ≤ 1) (δ : ℝ) (m : ℕ) (hm : 1 ≤ m)
    (A Bw : ℝ)
    (hE : (∑ n ∈ Icc 1 m, ‖(∑ k ∈ Icc 1 n, b k) - (n : ℂ) * ((∑ k ∈ Icc 1 m, b k) / (m : ℂ))‖ /
      (n : ℝ)) ≤ A)
    (hW : ‖(∑ n ∈ Icc 1 m, Complex.exp ((δ * Real.log (n : ℝ) : ℝ) * Complex.I)) -
        (m : ℂ) * (Complex.exp ((δ * Real.log (m : ℝ) : ℝ) * Complex.I) /
          (1 + (δ : ℂ) * Complex.I))‖ ≤ Bw) :
    ‖(∑ n ∈ Icc 1 m, b n * Complex.exp ((δ * Real.log (n : ℝ) : ℝ) * Complex.I)) -
      (Complex.exp ((δ * Real.log (m : ℝ) : ℝ) * Complex.I) / (1 + (δ : ℂ) * Complex.I)) *
        (∑ k ∈ Icc 1 m, b k)‖ ≤ Bw + |δ| * A := by
  set Bs : ℕ → ℂ := fun k => ∑ n ∈ Icc 1 k, b n with hBs
  set w : ℕ → ℂ := fun n => Complex.exp ((δ * Real.log (n : ℝ) : ℝ) * Complex.I) with hw
  set V : ℂ := Complex.exp ((δ * Real.log (m : ℝ) : ℝ) * Complex.I) / (1 + (δ : ℂ) * Complex.I)
    with hV
  set β : ℂ := Bs m / (m : ℂ) with hβ
  set E : ℕ → ℂ := fun k => Bs k - (k : ℂ) * β with hEdef
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hE0 : E 0 = 0 := by simp [hEdef, hBs]
  have hEm : E m = 0 := by
    simp only [hEdef, hβ]
    field_simp
    ring
  have hBsucc (n : ℕ) : Bs (n + 1) = Bs n + b (n + 1) := by
    simp only [hBs]
    rw [Finset.sum_Icc_succ_top (by omega)]
  have hbE (n : ℕ) : b (n + 1) = (E (n + 1) - E n) + β := by
    simp only [hEdef]
    rw [hBsucc n]
    push_cast
    ring
  have hβnorm : ‖β‖ ≤ 1 := by
    have hmr : (0 : ℝ) < m := by exact_mod_cast hm
    have hsum : ‖Bs m‖ ≤ m := by
      simp only [hBs]
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun n hn => hb n (Finset.mem_Icc.mp hn).1).trans ?_
      simp
    simp only [hβ, norm_div, Complex.norm_natCast]
    rw [div_le_one hmr]
    exact hsum
  have hident : (∑ n ∈ Icc 1 m, b n * w n) - V * Bs m =
      β * ((∑ n ∈ Icc 1 m, w n) - (m : ℂ) * V) -
        ∑ n ∈ range m, E n * (w (n + 1) - w n) := by
    have h1 : (∑ n ∈ Icc 1 m, b n * w n) = ∑ n ∈ range m, b (n + 1) * w (n + 1) :=
      icc_range (fun n => b n * w n) m
    have h2 : (∑ n ∈ Icc 1 m, w n) = ∑ n ∈ range m, w (n + 1) := icc_range w m
    have h3 : (∑ n ∈ range m, b (n + 1) * w (n + 1)) =
        β * (∑ n ∈ range m, w (n + 1)) +
          ∑ n ∈ range m, (E (n + 1) - E n) * w (n + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hbE n]
      ring
    have hBm : Bs m = (m : ℂ) * β := by
      simp only [hβ]
      field_simp
    rw [h1, h3, abel_range E w hE0 m, hEm, h2, hBm]
    ring
  have hsumE : ‖∑ n ∈ range m, E n * (w (n + 1) - w n)‖ ≤ |δ| * A := by
    refine (norm_sum_le _ _).trans ?_
    have hterm (n : ℕ) : ‖E n * (w (n + 1) - w n)‖ ≤ |δ| * (‖E n‖ / (n : ℝ)) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [hE0]
      · rw [norm_mul]
        have hs : ‖w (n + 1) - w n‖ ≤ |δ| / n := by
          simpa only [hw] using step_bound δ n hn
        calc
          _ ≤ ‖E n‖ * (|δ| / n) := mul_le_mul_of_nonneg_left hs (norm_nonneg _)
          _ = _ := by ring
    refine (Finset.sum_le_sum fun n _ => hterm n).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hle : (∑ n ∈ range m, ‖E n‖ / (n : ℝ)) ≤ ∑ n ∈ range (m + 1), ‖E n‖ / (n : ℝ) := by
      rw [Finset.sum_range_succ]
      have : 0 ≤ ‖E m‖ / (m : ℝ) := by positivity
      linarith
    refine hle.trans ?_
    rw [Finset.sum_range_succ', hE0, norm_zero, zero_div, add_zero]
    have hconv := icc_range (fun n => ‖E n‖ / (n : ℝ)) m
    rw [← hconv]
    simpa only [hEdef, hβ, hBs, Nat.cast_add, Nat.cast_one] using hE
  change ‖(∑ n ∈ Icc 1 m, b n * w n) - V * Bs m‖ ≤ Bw + |δ| * A
  rw [hident]
  refine (norm_sub_le _ _).trans ?_
  have hfirst : ‖β * ((∑ n ∈ Icc 1 m, w n) - (m : ℂ) * V)‖ ≤ Bw := by
    rw [norm_mul]
    calc
      _ ≤ 1 * ‖(∑ n ∈ Icc 1 m, w n) - (m : ℂ) * V‖ :=
        mul_le_mul_of_nonneg_right hβnorm (norm_nonneg _)
      _ ≤ Bw := by rw [one_mul]; exact hW
  linarith

/-- Averaged Lipschitz estimate for the sifted sums at the minimizing twist:
the normalized sums `S n / n` of the first `n` terms stay close to `S m / m` on average over `n ≤ m`.
This is the sifted form of the Lipschitz bound of Granville and Soundararajan used in
Matomäki, Radziwiłł, and Tao, arXiv:1503.05121v3, Appendix A. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, ∀ X h : ℝ,
    X₀ ≤ X → 10 ≤ h → h ≤ Real.exp (Real.sqrt (Real.log X)) →
    Real.log h ^ (480 : ℕ) ≤ h →
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) →
    (∀ n : ℕ, ‖f n‖ ≤ 1) →
    let d (t : ℝ) := ∑ p ∈ (Icc 1 ⌊X⌋₊).filter Nat.Prime,
      (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)
    ∀ c : ℝ, c ∈ Set.Icc (-X) X → IsMinOn d (Set.Icc (-X) X) c →
    let r := Real.log X ^ (1 / 16 : ℝ)
    let P (j : ℕ) := if j = 1 then Real.log h ^ (480 : ℕ) else
      Real.exp ((j : ℝ) ^ (4*j) * Real.log h ^ (j-1) * Real.log (Real.log h ^ (480 : ℕ)))
    let Q (j : ℕ) := if j = 1 then h else Real.exp ((j : ℝ) ^ (4*j+2) * Real.log h ^ j)
    let a (n : ℕ) := @ite ℂ
      (∀ j : ℕ, 1 ≤ j → Q j ≤ Real.exp (Real.sqrt (Real.log X)) →
        ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ P j ≤ p ∧ (p : ℝ) ≤ Q j)
      (Classical.propDecidable _) (f n) 0
    let S (m : ℕ) :=
      ∑ n ∈ Icc 1 m, a n * (n : ℂ) ^ (-((c : ℂ) * Complex.I))
    1 ≤ d c → d c < Real.log (Real.log X) / 8 →
      ∀ m : ℕ, X / 2 ≤ m → (m : ℝ) ≤ 2 * X →
        (∑ n ∈ Icc 1 m, ‖S n - (n : ℂ) * (S m / (m : ℂ))‖ / (n : ℝ)) ≤
          C * (m : ℝ) * r⁻¹ ^ 2

/-- The power sum `∑ n ^ (i δ)` over `n ≤ m` against its integral `m ^ (1 + i δ) / (1 + i δ)`,
for twists `|δ| ≤ (log X) ^ (1/16)` and `m` of size `X`. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    ∀ δ : ℝ, |δ| ≤ Real.log X ^ (1 / 16 : ℝ) →
    ∀ m : ℕ, X / 2 ≤ m → (m : ℝ) ≤ 2 * X →
      ‖(∑ n ∈ Icc 1 m, Complex.exp ((δ * Real.log (n : ℝ) : ℝ) * Complex.I)) -
        (m : ℂ) * (Complex.exp ((δ * Real.log (m : ℝ) : ℝ) * Complex.I) /
          (1 + (δ : ℂ) * Complex.I))‖ ≤ C * (m : ℝ) * (Real.log X ^ (1 / 16 : ℝ))⁻¹

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨C₁, hC₁, X₁, h₁⟩ ⟨C₂, hC₂, X₂, h₂⟩
  refine ⟨C₁ + C₂, by positivity, max X₁ (max X₂ 3), ?_⟩
  intro X h hX hh hhX hbig f hf1 hmul hf d c hc hmin r P Q a S hd1 hd2 t ht htc m hm1 hm2
  have hX1 : X₁ ≤ X := (le_max_left _ _).trans hX
  have hX2 : X₂ ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hX3 : (3 : ℝ) ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hX
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hr : 0 < r := Real.rpow_pos_of_pos hlogX _
  have hm : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  let b : ℕ → ℂ := fun n => a n * (n : ℂ) ^ (-((c : ℂ) * Complex.I))
  have hb : ∀ n, 1 ≤ n → ‖b n‖ ≤ 1 := by
    intro n hn
    have hnpos : 0 < n := hn
    have ha : ‖a n‖ ≤ 1 := by
      simp only [a]
      split_ifs
      · exact hf n
      · simp
    simp only [b, norm_mul, Complex.norm_natCast_cpow_of_pos hnpos]
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, neg_zero, Real.rpow_zero]
    simpa using ha
  have k1 : (∑ n ∈ Icc 1 m, ‖(∑ k ∈ Icc 1 n, b k) - (n : ℂ) * ((∑ k ∈ Icc 1 m, b k) / (m : ℂ))‖ /
      (n : ℝ)) ≤ C₁ * (m : ℝ) * r⁻¹ ^ 2 :=
    h₁ X h hX1 hh hhX hbig f hf1 hmul hf c hc hmin hd1 hd2 m hm1 hm2
  have hδ : |c - t| ≤ Real.log X ^ (1 / 16 : ℝ) := by rw [abs_sub_comm]; exact htc
  have k2 := h₂ X hX2 (c - t) hδ m hm1 hm2
  have hg := glue b hb (c - t) m hm _ _ k1 k2
  have hSt : S t m = ∑ n ∈ Icc 1 m, b n *
      Complex.exp (((c - t) * Real.log (n : ℝ) : ℝ) * Complex.I) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : (n : ℂ) ≠ 0 := by
      have := (Finset.mem_Icc.mp hn).1
      exact_mod_cast (show n ≠ 0 by omega)
    simp only [b]
    rw [mul_assoc]
    congr 1
    rw [Complex.cpow_def_of_ne_zero hn0, Complex.cpow_def_of_ne_zero hn0, ← Complex.exp_add]
    congr 1
    rw [← Complex.natCast_log]
    push_cast
    ring
  have hSc : S c m = ∑ k ∈ Icc 1 m, b k := rfl
  rw [hSt, hSc]
  refine hg.trans ?_
  have hfin : |c - t| * (C₁ * (m : ℝ) * r⁻¹ ^ 2) ≤ C₁ * (m : ℝ) * r⁻¹ := by
    have hmr : (0 : ℝ) ≤ C₁ * m := by positivity
    have hct : |c - t| * r⁻¹ ^ 2 ≤ r⁻¹ := by
      calc
        _ ≤ r * r⁻¹ ^ 2 := mul_le_mul_of_nonneg_right hδ (by positivity)
        _ = r⁻¹ := by field_simp
    calc
      _ = (C₁ * m) * (|c - t| * r⁻¹ ^ 2) := by ring
      _ ≤ (C₁ * m) * r⁻¹ := mul_le_mul_of_nonneg_left hct hmr
      _ = _ := by ring
  change C₂ * (m : ℝ) * r⁻¹ + |c - t| * (C₁ * (m : ℝ) * r⁻¹ ^ 2) ≤ (C₁ + C₂) * (m : ℝ) * r⁻¹
  nlinarith only [hfin]

end

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

section

-- Credit: @bigdegenenergy

/-!
Möbius inversion compares normalized sums of a multiplicative function to a
common divisor sum. In the average of these comparisons, reversing the order
of summation bounds the contribution from the omitted divisors.

Inclusion-exclusion then handles all the prime intervals. The upper bound on
the prime distance controls the Euler product. The growth of the endpoints
bounds the number of subsets needed by inclusion-exclusion.

The Mertens lemmas are reused from the sibling R3 reduction. That reduction
adapts PrimeNumberTheoremAnd, Erdos970/MertensClassical.lean, Apache-2.0,
commit c39a751132c88b6e8080b74c74023fd95b3d8be0.
-/

namespace OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1

namespace ChowlaMertens
namespace Mertens

open _root_.Real _root_.Finset _root_.Filter _root_.Asymptotics _root_.Topology
open ArithmeticFunction hiding log

lemma sum_Ioc_one_eq_sum_Ioc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf : f 1 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Ioc 0 x, f n := by
  rw [(by rfl : Ioc 0 x = Icc 1 x), ← add_sum_Ioc_eq_sum_Icc hx]
  simpa

theorem sum_log_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≤ x * log x := by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log x := by
    refine sum_le_sum fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (Nat.le_floor_iff (by linarith)|>.mp hn.2)
  _ = ⌊x⌋₊ * log x := by simp
  _ ≤ _ := by
    gcongr
    · exact log_nonneg hx
    · exact Nat.floor_le (by linarith)

lemma integral_log_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, log t ≤ log b * (b - a) := by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b, ‖log t‖ ≤ log b := by
    intro t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs, intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]

theorem sum_log_ge {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≥ x * log x - 2 * x := by
  have one_le_floor : 1 ≤ ⌊x⌋₊ := by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊, log n := by rfl
  _ = ∑ n ∈ Ico (1 + 1) (⌊ x ⌋₊ + 1), log n := by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊, log ((n + 1 : ℕ)) := by
    rw [← Finset.sum_Ico_add']
  _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
    convert MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add, intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x, log t) - log x := by
    gcongr
    grw [integral_log_le (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x * log x - x - log x := by simp only [integral_log, log_one, mul_zero, sub_zero, ge_iff_le,
    tsub_le_iff_right, sub_add_cancel, le_add_iff_nonneg_right, zero_le_one]
  _ ≥ _ := by linarith [log_le_self (by linarith : 0 ≤ x)]

theorem sum_log_eq_sum_mangoldt {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n : ℕ, log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]

theorem mangoldt_lower {x : ℝ} (hx : 1 ≤ x) :
    let E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x
    E₁Λ x  ≥ -2 := by
  intro E₁Λ
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d  ≥ x * (log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by linarith)
  _ ≥ x * log x - 2 * x :=
    sum_log_eq_sum_mangoldt ▸ sum_log_ge hx
  _ = _ := by ring

theorem mangoldt_upper {x : ℝ} (hx : 1 ≤ x) :
    let E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x
    E₁Λ x ≤ log 4 + 4 := by
  intro E₁Λ
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ x * (log x + log 4 + 4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ + 1) := by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊, log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, sum_log_eq_sum_mangoldt]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring

theorem sum_log_prime_div_eq (x : ℝ) :
    let E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x
    ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p = log x + E₁p x := by
  intro E₁p
  grind

theorem prime_le_mangoldt (x : ℝ) :
    let E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x
    let E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x
    E₁p x ≤ E₁Λ x := by
  intro E₁Λ E₁p
  unfold E₁p E₁Λ; rw [sum_filter]
  gcongr with p _
  split_ifs with hp
  · simp [vonMangoldt_apply_prime hp]
  have : 0 ≤ Λ p := vonMangoldt_nonneg
  positivity

theorem prime_error_upper {x : ℝ} (hx : 1 ≤ x) :
    let E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x
    E₁p x ≤ log 4 + 4 := by
  intro E₁p
  linarith [mangoldt_upper hx, prime_le_mangoldt x]

lemma prime_power_summand_nonnegative (p : ℕ) : 0 ≤ if p.Prime then (log p) / (p*(p-1)) else 0 := by
  split_ifs with h
  · refine div_nonneg (log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ?_)
    suffices 1 ≤ (p : ℝ) by linarith
    exact_mod_cast h.one_le
  · rfl

theorem sum_prime_powers_summable : Summable (fun p : ℕ ↦ if p.Prime then (log p) / (p*(p-1)) else 0) := by
  refine (Real.summable_one_div_nat_rpow.mpr (by norm_num: 1 < (3 : ℝ) / 2)|>.const_div
    4).of_nonneg_of_le prime_power_summand_nonnegative fun n ↦ ?_
  split_ifs with h
  · grw [Real.log_le_rpow_div (Nat.cast_nonneg _) (by norm_num : 0 < (1 : ℝ) / 2)]
    · have denom : (n : ℝ) * ((n : ℝ) - 1) ≥ n ^ 2/ 2 := by
        rw [sq, mul_div_assoc]
        gcongr
        suffices (n : ℝ) ≥ 2 by linarith
        exact_mod_cast h.two_le
      grw [denom]
      · apply le_of_eq
        rw [← Real.rpow_natCast]
        field_simp
        rw [mul_div_assoc, ← Real.rpow_sub (mod_cast h.pos)]
        norm_num
        rw [Real.rpow_neg (Nat.cast_nonneg _)]
        field
      · exact div_pos (pow_pos (mod_cast h.pos) _) (by norm_num)
    · apply mul_nonneg (Nat.cast_nonneg _)
      suffices 1 ≤ (n : ℝ) by linarith
      exact_mod_cast h.one_le
  · positivity

theorem prime_power_error_nonnegative :
    let E₁ : ℝ := ∑' p : ℕ, if p.Prime then (log p) / (p*(p-1)) else 0
    E₁ ≥ 0 := by
  intro E₁
  exact tsum_nonneg prime_power_summand_nonnegative

theorem mangoldt_le_prime_add_error {x : ℝ} (hx : 1 ≤ x) :
    let E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x
    let E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x
    let E₁ : ℝ := ∑' p : ℕ, if p.Prime then (log p) / (p*(p-1)) else 0
    E₁Λ x ≤ E₁p x + E₁ := by
  intro E₁Λ E₁p E₁
  unfold E₁Λ E₁p
  suffices ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / p + E₁ by linarith
  simp_rw [vonMangoldt_apply, ite_div, zero_div, ← sum_filter, Chebyshev.sum_PrimePow_eq_sum_sum _ (by linarith)]
  calc
  _ = ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x ^ (1 / (k : ℝ))⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    refine sum_congr rfl fun k hk ↦ sum_congr rfl fun p hp ↦ ?_
    rw [Nat.Prime.pow_minFac (by simp_all) (by simp_all; linarith)]
  _ ≤ ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    gcongr with k hk
    apply rpow_le_self_of_one_le hx
    simp only [mem_Icc] at hk
    exact div_le_one₀ (by norm_cast; linarith)|>.mpr (mod_cast hk.1)
  _ ≤ ∑ k ∈ Icc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    apply sum_le_sum_of_subset_of_nonneg
    · gcongr
      exact le_max_right ..
    · exact fun _ _ _ ↦ sum_nonneg fun _ _ ↦ (by positivity)
  _ = ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, (log p / p) + ∑ k ∈ Ioc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    rw [← add_sum_Ioc_eq_sum_Icc (le_max_left ..)]
    simp
  _ ≤ _ := by
    gcongr
    rw [sum_comm]
    conv => lhs; arg 2; ext p; arg 2; ext k; rw [← mul_one_div, Nat.cast_pow, ← one_div_pow]
    simp_rw [← mul_sum]
    calc
    _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p * (p - 1)) := by
      gcongr with p hp
      simp only [mem_filter, mem_Ioc] at hp
      conv => rhs; rw [← mul_one_div]
      gcongr
      rw [(by rfl : Ioc 1 (max 1 ⌊log x / log 2⌋₊) = Ico 2 (max 1 ⌊log x / log 2⌋₊  + 1))]
      grw [geom_sum_Ico_le_of_lt_one (by simp)]
      · apply le_of_eq
        have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.1.1.ne.symm
        field
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast hp.2.one_lt)
    _ ≤ _ := by
      rw [sum_filter]
      exact sum_prime_powers_summable.sum_le_tsum _ fun p hp ↦ prime_power_summand_nonnegative p

theorem prime_error_lower {x : ℝ} (hx : 1 ≤ x) :
    let E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x
    let E₁ : ℝ := ∑' p : ℕ, if p.Prime then (log p) / (p*(p-1)) else 0
    E₁p x ≥ -2 - E₁ := by
  intro E₁p E₁
  linarith [mangoldt_le_prime_add_error hx, mangoldt_lower hx]

theorem prime_error_bounded :
    let E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x
    let E₁ : ℝ := ∑' p : ℕ, if p.Prime then (log p) / (p*(p-1)) else 0
    ∃ c > 0, ∀ x ≥ 1, |E₁p x| ≤ c := by
  intro E₁p E₁
  have h4 : 0 ≤ log 4 := log_nonneg (by norm_num)
  refine ⟨log 4 + 6 + E₁, by linarith [prime_power_error_nonnegative], ?_⟩
  intro x hx
  exact abs_le.mpr ⟨by linarith [prime_error_lower hx], by linarith [prime_error_upper hx, prime_power_error_nonnegative]⟩

lemma sum_Ioc_one_eq_sum_Icc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf1 : f 1 = 0) (hf0 : f 0 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Icc 0 x, f n := by
  rw [sum_Ioc_one_eq_sum_Ioc_zero hx hf1, ← add_sum_Ioc_eq_sum_Icc (by linarith)]
  simpa

private theorem sum_div_log_eq {x : ℝ} (hx : 2 ≤ x) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n / log n =
      (∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n) / log x + ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊ t ⌋₊, f n) / (t * log t^2) := by
  let g : ℕ → ℝ := (fun n ↦ if n < 2 then 0 else f n)
  trans ∑ n ∈ Icc 0 ⌊ x ⌋₊, (log n)⁻¹ * g n
  · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp) (by simp)]
    refine sum_congr rfl fun n hn ↦ ?_
    have : ¬(n ≤ 1) := by simp_all
    simp [g, this]
    field
  rw [sum_mul_eq_sub_integral_mul₁ g (f := (fun n ↦ (log n)⁻¹)) (by simp [g]) (by simp [g])]
  · rw [intervalIntegral.integral_of_le hx, mul_comm, ← div_eq_mul_inv, ← sub_neg_eq_add]
    simp_rw [deriv_inv_log]
    congr 1
    · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      congr 1
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
    · rw [← MeasureTheory.integral_neg]
      refine  MeasureTheory.setIntegral_congr_fun (by measurability) fun t ht ↦ ?_
      simp only [Set.mem_Ioc] at ht
      rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      field_simp
      congr 2
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
  · intro t ht
    simp only [Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp only [Set.mem_Icc] at ht
    conv => arg 1; ext x; rw [deriv_inv_log]
    have : log t ^2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)

private theorem integrable_const_div_mul_log_sq {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ c / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  conv => arg 1; ext t; rw [← mul_one_div]
  apply MeasureTheory.Integrable.const_mul
  refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' ?_ ?_ tendsto_log_atTop.inv_tendsto_atTop.neg
  · intro t ht
    simp only [Set.mem_Ici] at ht
    have : log t ≠ 0 := by simp; grind
    have : DifferentiableAt ℝ (fun t ↦ -(log t)⁻¹) t := by
      fun_prop (disch := grind)
    convert! this.hasDerivAt using 1
    simp [deriv_inv_log]
    field
  · intro t ht
    simp only [Set.mem_Ioi] at ht
    exact one_div_nonneg.mpr <| mul_nonneg (by linarith) (sq_nonneg _)



private theorem integrable_E₁p_div_mul_log_sq {x : ℝ} (hx : 2 ≤ x) :
    let E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x
    MeasureTheory.IntegrableOn (fun x ↦ E₁p x / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  intro E₁p
  obtain ⟨c, hc1, hc2⟩ := prime_error_bounded
  apply MeasureTheory.Integrable.mono (integrable_const_div_mul_log_sq c hx)
  · exact Measurable.aestronglyMeasurable (by fun_prop (disch := apply measurable_from_top))
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div, norm_eq_abs, norm_mul, norm_pow, sq_abs, abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)

lemma deriv_log_log {x : ℝ} (hx : 1 < x) :
    deriv (fun t ↦ log (log t)) x = 1 / (x * log x) := by
  rw [deriv.log (differentiableAt_log (by linarith)) (by simp; grind), deriv_log]
  field

lemma integral_one_div_mul_log {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in 2..x, 1 / (t * log t) = log (log x) - log (log 2) := by
  rw [← intervalIntegral.integral_deriv_eq_sub (f := fun t ↦ log (log t))]
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [deriv_log_log]
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    linarith
  · intro t ht
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.intervalIntegrable ?_
    apply ContinuousOn.congr (f := (fun t ↦ 1 / (t * log t)))
    · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      have : log t ≠ 0 := by simp; grind
      fun_prop (disch := grind)
    · intro t ht
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      exact deriv_log_log (by linarith)

lemma intervalIntegrable_one_div_mul_log {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t ↦ 1 / (t * log t)) MeasureTheory.volume 2 x := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
  have : log t ≠ 0 := by simp; grind
  fun_prop (disch := grind)

private theorem integ_div_mul_log_sq {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    ∫ t in Set.Ioi x, c / (t * log t^2) = c / log x := by
    convert! MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (m := 0) (f := fun x ↦ - c / log x) ?_
      (integrable_const_div_mul_log_sq c hx) ?_ using 1
    · grind
    · intro t ht; simp at ht
      convert! HasDerivAt.fun_div (hasDerivAt_const _ (-c)) (hasDerivAt_log (by linarith)) ?_ using 1
      · grind
      simp; grind
    convert! tendsto_log_atTop.inv_tendsto_atTop.const_mul (-c) using 1
    simp

theorem sum_prime_div_eq (x : ℝ) :
    let E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x
    let M : ℝ := (∫ t in Set.Ioi 2, E₁p t / (t * log t^2)) + 1 - log (log 2)
    let E₂p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p - log (log x) - M
    ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p = log (log x) + M + E₂p x := by
  intro E₁p M E₂p
  ring

theorem reciprocal_error_formula {x : ℝ} (hx : 2 ≤ x) :
    let E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x
    let M : ℝ := (∫ t in Set.Ioi 2, E₁p t / (t * log t^2)) + 1 - log (log 2)
    let E₂p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p - log (log x) - M
    E₂p x = E₁p x / log x - ∫ t in Set.Ioi x, E₁p t / (t * log t^2) := by
  intro E₁p M E₂p
  unfold E₂p
  rw [sum_filter, ← sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp [Nat.not_prime_one])]
  have (n : ℕ) : (if Nat.Prime n then (1 : ℝ) / n else 0) = (if Nat.Prime n then log n / n else 0) / log n := by
    split_ifs with h
    · have : log n ≠ 0 := by simp; grind [h.two_le]
      field
    · simp
  simp_rw [this]
  rw [sum_div_log_eq hx, sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), ← sum_filter]
  rw [sum_log_prime_div_eq]
  have : ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, if Nat.Prime n then log ↑n / ↑n else 0) / (t * log t ^ 2) = ∫ t in 2..x, (1 / (t * log t) + E₁p t / (t * log t ^2)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), ← sum_filter, sum_log_prime_div_eq]
    field
  rw [this, intervalIntegral.integral_add]
  · rw [integral_one_div_mul_log hx, add_div, div_self (by simp; grind)]
    unfold M
    calc
    _ = E₁p x / log x + (∫ (x : ℝ) in 2..x, E₁p x / (x * log x ^ 2)) -
      ((∫ (t : ℝ) in Set.Ioi 2, E₁p t / (t * log t ^ 2))) := by ring
    _ = _ := by
      rw [← intervalIntegral.integral_interval_add_Ioi (integrable_E₁p_div_mul_log_sq (by rfl)) (integrable_E₁p_div_mul_log_sq hx)]
      ring
  · exact intervalIntegrable_one_div_mul_log hx
  · rw [intervalIntegrable_iff, Set.uIoc_of_le hx]
    exact integrable_E₁p_div_mul_log_sq (x := 2) (by rfl)|>.mono (by grind) (by rfl)

theorem reciprocal_error_bound {x : ℝ} (hx : 2 ≤ x) :
    let E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x
    let E₁ : ℝ := ∑' p : ℕ, if p.Prime then (log p) / (p*(p-1)) else 0
    let M : ℝ := (∫ t in Set.Ioi 2, E₁p t / (t * log t^2)) + 1 - log (log 2)
    let E₂p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p - log (log x) - M
    |E₂p x| ≤ (log 4 + 6 + E₁) / log x := by
  intro E₁p E₁ M E₂p
  have : 0 < log x := by apply log_pos; linarith
  have formula : E₂p x = E₁p x / log x - ∫ t in Set.Ioi x, E₁p t / (t * log t^2) :=
    reciprocal_error_formula hx
  have lo (y : ℝ) (hy : 1 ≤ y) : -2 - E₁ ≤ E₁p y := prime_error_lower hy
  have hi (y : ℝ) (hy : 1 ≤ y) : E₁p y ≤ log 4 + 4 := prime_error_upper hy
  rw [formula, abs_le']
  constructor
  · grw [hi x (by linarith)]
    have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≥ (- 2 - E₁) / log x := calc
      _ ≥ ∫ t in Set.Ioi x, (-2 - E₁) / (t * log t^2) := by
        apply MeasureTheory.setIntegral_mono_on (integrable_const_div_mul_log_sq (-2 - E₁) hx)
          (integrable_E₁p_div_mul_log_sq hx) (by measurability)
        intro y hy; simp at hy
        have : 1 < y := by linarith
        have : 0 < log y := log_pos this
        gcongr; exact prime_error_lower (by linarith)
      _ = _ := integ_div_mul_log_sq (-2 - E₁) hx
    grw [this]
    grind
  grw [← lo x (by linarith)]
  have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≤ (log 4 + 4) / log x := calc
      _ ≤ ∫ t in Set.Ioi x, (log 4 + 4) / (t * log t^2) := by
        apply MeasureTheory.setIntegral_mono_on (integrable_E₁p_div_mul_log_sq hx)
          (integrable_const_div_mul_log_sq (log 4 + 4) hx) (by measurability)
        intro y hy; simp at hy
        have : 1 < y := by linarith
        have : 0 < log y := log_pos this
        gcongr; exact prime_error_upper (by linarith)
      _ = _ := integ_div_mul_log_sq (log 4 + 4) hx
  grw [this]
  grind

theorem sum_prime_div_eq_log_log :
    let E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x
    let E₁ : ℝ := ∑' p : ℕ, if p.Prime then (log p) / (p*(p-1)) else 0
    let M : ℝ := (∫ t in Set.Ioi 2, E₁p t / (t * log t^2)) + 1 - log (log 2)
    let E₂p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p - log (log x) - M
    ∃ C, ∀ x, 2 ≤ x →
    |∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1:ℝ) / p - log (log x)| ≤ C := by
  intro E₁p E₁ M E₂p
  use |M| + (log 4 + 6 + E₁) / log 2
  intro x hx
  have hdecomp : (∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1:ℝ) / p) = log (log x) + M + E₂p x :=
    sum_prime_div_eq x
  have herror : |E₂p x| ≤ (log 4 + 6 + E₁) / log x := reciprocal_error_bound hx
  rw [hdecomp]
  calc
    _ = |M + E₂p x| := by ring_nf
    _ ≤ |M| + (log 4 + 6 + E₁) / log x := by exact (abs_add_le _ _).trans (add_le_add le_rfl herror)
    _ ≤ _ := by
      gcongr
      have : 0 < log 4 := by apply log_pos; norm_num
      linarith [prime_power_error_nonnegative]

end Mertens
end ChowlaMertens

namespace SiftedLipschitz
open Finset ArithmeticFunction
open scoped ArithmeticFunction.omega
open scoped Topology
noncomputable section

def diff (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  f * (ArithmeticFunction.moebius : ArithmeticFunction ℂ)

theorem diff_zeta (f : ArithmeticFunction ℂ) :
    diff f * (ArithmeticFunction.zeta : ArithmeticFunction ℂ) = f := by
  rw [diff, mul_assoc, coe_moebius_mul_coe_zeta, mul_one]

theorem diff_mul {f : ArithmeticFunction ℂ} (hf : f.IsMultiplicative) :
    (diff f).IsMultiplicative :=
  hf.mul isMultiplicative_moebius.intCast

theorem diff_pow (f : ArithmeticFunction ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    diff f (p ^ (k + 1)) = f (p ^ (k + 1)) - f (p ^ k) := by
  have key (j : ℕ) : f (p ^ j) = ∑ i ∈ range (j + 1), diff f (p ^ i) := by
    calc
      _ = (diff f * (ArithmeticFunction.zeta : ArithmeticFunction ℂ)) (p ^ j) := by rw [diff_zeta]
      _ = _ := by
        rw [coe_mul_zeta_apply, Nat.divisors_prime_pow hp, sum_map]
        rfl
  rw [key (k + 1), key k, sum_range_succ, add_sub_cancel_left]

theorem coprime_part (p n : ℕ) (hp : p.Prime) (hn : n ≠ 0) :
    ∃ d k : ℕ, n = p ^ k * d ∧ p.Coprime d := by
  exact ⟨_, n.factorization p, (Nat.mul_div_cancel' (Nat.ordProj_dvd n p)).symm,
    Nat.coprime_ordCompl hp hn⟩

def w (f : ArithmeticFunction ℂ) : ArithmeticFunction ℝ :=
  ⟨fun n => ‖diff f n‖, by simp⟩

theorem w_nonneg (f : ArithmeticFunction ℂ) (n : ℕ) : 0 ≤ w f n :=
  show 0 ≤ ‖diff f n‖ from norm_nonneg _

theorem w_one {f : ArithmeticFunction ℂ} (hf : f.IsMultiplicative) : w f 1 = 1 := by
  change ‖diff f 1‖ = 1
  rw [(diff_mul hf).map_one, norm_one]

theorem w_mul {f : ArithmeticFunction ℂ} (hf : f.IsMultiplicative) :
    (w f).IsMultiplicative := by
  refine ⟨w_one hf, fun h => ?_⟩
  simp only [w, coe_mk, (diff_mul hf).map_mul_of_coprime h, norm_mul]

theorem w_pow {f : ArithmeticFunction ℂ}
    (hpow : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, f (p ^ k) = f p ^ k)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    w f (p ^ (k + 1)) = ‖f p‖ ^ k * ‖1 - f p‖ := by
  change ‖diff f (p ^ (k + 1))‖ = _
  rw [diff_pow _ hp, hpow hp, hpow hp, pow_succ,
    show f p ^ k * f p - f p ^ k = f p ^ k * (f p - 1) by ring,
    norm_mul, norm_pow, norm_sub_rev]

theorem w_pow_bound {f : ArithmeticFunction ℂ} (hf : f.IsMultiplicative)
    (hpow : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, f (p ^ k) = f p ^ k)
    (hunit : ∀ p : ℕ, ‖f p‖ ≤ 1)
    {p : ℕ} (hp : p.Prime) (i j : ℕ) :
    w f (p ^ (i + j)) ≤ 2 * w f (p ^ j) := by
  cases j with
  | zero =>
    rw [pow_zero, w_one hf, add_zero, mul_one]
    cases i with
    | zero => simp [w_one hf]
    | succ i =>
      rw [w_pow hpow hp]
      have h : ‖1 - f p‖ ≤ 2 := by
        have := norm_sub_le (1 : ℂ) (f p)
        simp only [norm_one] at this
        linarith [hunit p]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hunit p))).trans h
  | succ j =>
    rw [show i + (j + 1) = (i + j) + 1 by omega, w_pow hpow hp, w_pow hpow hp, pow_add]
    have h := mul_le_of_le_one_left (by positivity : 0 ≤ ‖f p‖ ^ j * ‖1 - f p‖)
      (pow_le_one₀ (norm_nonneg _) (hunit p) (n := i))
    nlinarith only [h, show 0 ≤ ‖f p‖ ^ j * ‖1 - f p‖ by positivity]

theorem w_mangoldt {f : ArithmeticFunction ℂ} (hf : f.IsMultiplicative)
    (hpow : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, f (p ^ k) = f p ^ k)
    (hunit : ∀ p : ℕ, ‖f p‖ ≤ 1) (n : ℕ) (hn : n ≠ 0) :
    w f n * Real.log n ≤ 2 * ((w f) * ArithmeticFunction.vonMangoldt) n := by
  rw [← vonMangoldt_sum, mul_apply, Nat.sum_divisorsAntidiagonal' (fun a b => w f a * ArithmeticFunction.vonMangoldt b), mul_sum, mul_sum]
  refine sum_le_sum fun d hd => ?_
  by_cases hpw : IsPrimePow d
  · obtain ⟨p, i, hp, hi, rfl⟩ := ((isPrimePow_nat_iff d).mp hpw)
    have hdiv := (Nat.mem_divisors.mp hd).1
    obtain ⟨e, he⟩ := hdiv
    obtain ⟨a, j, haj, hpa⟩ := coprime_part p e hp (by aesop)
    have hcop : (p ^ j).Coprime a := hpa.pow_left _
    have hcop' : (p ^ (i + j)).Coprime a := hpa.pow_left _
    have hn' : n = p ^ (i + j) * a := by rw [he, haj, pow_add, mul_assoc]
    have he' : n / p ^ i = e := by rw [he, Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
    rw [he', hn', haj, (w_mul hf).map_mul_of_coprime hcop, (w_mul hf).map_mul_of_coprime hcop']
    have hi := mul_le_mul_of_nonneg_right (w_pow_bound hf hpow hunit hp i j) (w_nonneg f a)
    have hr := mul_le_mul_of_nonneg_right hi (vonMangoldt_nonneg (n := p ^ i))
    convert hr using 1 <;> ring
  · simp [vonMangoldt_eq_zero_iff.mpr hpw]

def weight (f : ArithmeticFunction ℂ) (m : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 m, w f n / (n : ℝ)

theorem weight_nonneg (f : ArithmeticFunction ℂ) (m : ℕ) : 0 ≤ weight f m := by
  exact sum_nonneg fun _ _ => div_nonneg (w_nonneg _ _) (by positivity)

theorem weight_mono (f : ArithmeticFunction ℂ) : Monotone (weight f) := by
  intro m n h
  exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right h)
    (fun i _ _ => div_nonneg (w_nonneg _ _) (by positivity))

theorem w_sum_log {f : ArithmeticFunction ℂ} (hf : f.IsMultiplicative)
    (hpow : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, f (p ^ k) = f p ^ k)
    (hunit : ∀ p : ℕ, ‖f p‖ ≤ 1) (m : ℕ) :
    (∑ n ∈ Ioc 0 m, w f n * Real.log n) ≤
      2 * (Real.log 4 + 4) * (m : ℝ) * weight f m := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 m, 2 * (w f * ArithmeticFunction.vonMangoldt) n :=
      sum_le_sum fun n hn => w_mangoldt hf hpow hunit n (Nat.ne_of_gt (mem_Ioc.mp hn).1)
    _ = 2 * ∑ n ∈ Ioc 0 m, w f n * Chebyshev.psi (↑(m / n) : ℝ) := by
      rw [← mul_sum, sum_Ioc_mul_eq_sum_sum]
      simp [Chebyshev.psi]
    _ ≤ 2 * ∑ n ∈ Ioc 0 m, w f n * ((Real.log 4 + 4) * ((m / n : ℕ) : ℝ)) := by
      gcongr with n hn
      · exact w_nonneg _ _
      · exact Chebyshev.psi_le_const_mul_self (by positivity)
    _ ≤ 2 * ∑ n ∈ Ioc 0 m, w f n * ((Real.log 4 + 4) * ((m : ℝ) / n)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left Nat.cast_div_le
          (add_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)) (by norm_num)))
        (w_nonneg _ _)
    _ = _ := by
      unfold weight
      simp only [mul_sum]
      refine sum_congr rfl fun _ _ => ?_
      ring
def total (f : ArithmeticFunction ℂ) (m : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 m, w f n

def countConstant : ℝ := 2 + 4 * (Real.log 4 + 4)

theorem countConstant_pos : 0 < countConstant := by
  unfold countConstant
  linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]

theorem log_le_twice_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  rw [Real.sqrt_eq_rpow]
  convert Real.log_le_rpow_div (le_trans zero_le_one hx) (by norm_num : (0 : ℝ) < 1 / 2) using 1 <;> ring

theorem total_div_le_weight (f : ArithmeticFunction ℂ) (m : ℕ) :
    total f m / (m : ℝ) ≤ weight f m := by
  unfold total weight
  rw [sum_div]
  refine sum_le_sum fun n hn => ?_
  have h := mem_Ioc.mp hn
  exact div_le_div_of_nonneg_left (w_nonneg _ _) (by exact_mod_cast h.1) (by exact_mod_cast h.2)

theorem total_div_le {f : ArithmeticFunction ℂ} (hf : f.IsMultiplicative)
    (hpow : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, f (p ^ k) = f p ^ k)
    (hunit : ∀ p : ℕ, ‖f p‖ ≤ 1) (m : ℕ) (hm : 2 ≤ m) :
    total f m / (m : ℝ) ≤ countConstant * weight f m / Real.log m := by
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hm0 : (0 : ℝ) < m := by positivity
  have hl : 0 < Real.log (m : ℝ) := Real.log_pos hm1
  have hs : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 hm0
  have h : total f m ≤ Real.sqrt m * weight f m +
      (2 / Real.log m) * (∑ n ∈ Ioc 0 m, w f n * Real.log n) := by
    unfold total weight
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun n hn => ?_
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast ((mem_Ioc.mp hn).1 : 1 ≤ n)
    have hn0 : (0 : ℝ) < n := by positivity
    by_cases hns : (n : ℝ) ≤ Real.sqrt m
    · have hmain : w f n ≤ Real.sqrt m * (w f n / (n : ℝ)) := by
        rw [← mul_div_assoc, le_div_iff₀ hn0, mul_comm (Real.sqrt _)]
        exact mul_le_mul_of_nonneg_left hns (w_nonneg _ _)
      have hrest : 0 ≤ (2 / Real.log m) * (w f n * Real.log n) :=
        mul_nonneg (by positivity) (mul_nonneg (w_nonneg _ _) (Real.log_nonneg hn1))
      linarith
    · have hlog := Real.log_le_log hs (le_of_not_ge hns)
      rw [Real.log_sqrt hm0.le] at hlog
      have hmain : w f n ≤ (2 / Real.log m) * (w f n * Real.log n) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hl]
        nlinarith only [mul_le_mul_of_nonneg_left hlog (w_nonneg f n)]
      have hrest : 0 ≤ Real.sqrt m * (w f n / (n : ℝ)) :=
        mul_nonneg hs.le (div_nonneg (w_nonneg _ _) hn0.le)
      linarith
  have hfirst : Real.sqrt m * weight f m ≤ (2 * (m : ℝ) / Real.log m) * weight f m := by
    apply mul_le_mul_of_nonneg_right _ (weight_nonneg _ _)
    rw [le_div_iff₀ hl]
    calc
      _ ≤ Real.sqrt m * (2 * Real.sqrt m) :=
        mul_le_mul_of_nonneg_left (log_le_twice_sqrt hm1.le) hs.le
      _ = _ := by nlinarith only [Real.sq_sqrt hm0.le]
  have hsecond := mul_le_mul_of_nonneg_left (w_sum_log hf hpow hunit m)
    (show 0 ≤ 2 / Real.log (m : ℝ) by positivity)
  rw [div_le_iff₀ hm0]
  calc
    _ ≤ (2 * (m : ℝ) / Real.log m) * weight f m +
        (2 / Real.log m) * (2 * (Real.log 4 + 4) * (m : ℝ) * weight f m) :=
      h.trans (add_le_add hfirst hsecond)
    _ = _ := by unfold countConstant; ring

def mean (f : ArithmeticFunction ℂ) (n : ℕ) : ℂ :=
  (∑ i ∈ Ioc 0 n, f i) / (n : ℂ)

def center (f : ArithmeticFunction ℂ) (m : ℕ) : ℂ :=
  ∑ d ∈ Ioc 0 m, diff f d / (d : ℂ)

theorem mean_eq (f : ArithmeticFunction ℂ) (n : ℕ) :
    mean f n = ∑ d ∈ Ioc 0 n, diff f d * (((n / d : ℕ) : ℂ) / (n : ℂ)) := by
  unfold mean
  have hh := sum_Ioc_mul_eq_sum_sum (diff f) (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n
  rw [diff_zeta] at hh
  rw [hh, sum_div]
  refine sum_congr rfl fun d _ => ?_
  have hz : ∑ i ∈ Ioc 0 (n / d), (ArithmeticFunction.zeta : ArithmeticFunction ℂ) i =
      ((n / d : ℕ) : ℂ) := by
    simpa only [Nat.cast_sum, ArithmeticFunction.natCoe_apply] using
      congrArg (fun a : ℕ => (a : ℂ)) (ArithmeticFunction.sum_Ioc_zeta (n / d))
  rw [hz, mul_div_assoc]

theorem floor_err (n d : ℕ) (hn : 0 < n) (hd : 0 < d) :
    ‖(((n / d : ℕ) : ℂ) / (n : ℂ)) - 1 / (d : ℂ)‖ ≤ 1 / (n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hupper : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := Nat.cast_div_le
  have hlower : (n : ℝ) / (d : ℝ) ≤ ((n / d : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ hdR]
    exact_mod_cast (show n ≤ (n / d + 1) * d by
      rw [Nat.add_mul, one_mul]
      exact (Nat.lt_div_mul_add hd).le)
  let v : ℝ := (((n / d : ℕ) : ℝ) - (n : ℝ) / (d : ℝ)) / (n : ℝ)
  have heq : (((n / d : ℕ) : ℂ) / (n : ℂ)) - 1 / (d : ℂ) = Complex.ofReal v := by
    dsimp only [v]
    push_cast
    field_simp [(show (n : ℂ) ≠ 0 by exact_mod_cast hn.ne')]
  rw [heq, Complex.norm_real, Real.norm_eq_abs]
  dsimp only [v]
  rw [abs_div, abs_of_pos hnR]
  apply div_le_div_of_nonneg_right _ hnR.le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem mean_center (f : ArithmeticFunction ℂ) {n : ℕ} (hn : 0 < n) :
    ‖mean f n - center f n‖ ≤ total f n / (n : ℝ) := by
  unfold center total
  rw [mean_eq, ← sum_sub_distrib, sum_div]
  refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
  rw [show diff f d * (((n / d : ℕ) : ℂ) / (n : ℂ)) - diff f d / (d : ℂ) =
    diff f d * ((((n / d : ℕ) : ℂ) / (n : ℂ)) - 1 / (d : ℂ)) by ring, norm_mul]
  exact (mul_le_mul_of_nonneg_left (floor_err _ _ hn (mem_Ioc.mp hd).1) (norm_nonneg _)).trans_eq
    (by change ‖diff f d‖ * (1 / (n : ℝ)) = _; rw [mul_one_div]; rfl)

theorem center_dist (f : ArithmeticFunction ℂ) {n m : ℕ} (hnm : n ≤ m) :
    ‖center f n - center f m‖ ≤ ∑ d ∈ Ioc n m, w f d / (d : ℝ) := by
  unfold center
  rw [← sum_Ioc_consecutive (fun d => diff f d / (d : ℂ)) zero_le hnm, sub_add_cancel_left, norm_neg]
  exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun _ _ => by rw [norm_div, Complex.norm_natCast]; rfl)

theorem sum_tails (f : ArithmeticFunction ℂ) (m : ℕ) :
    (∑ n ∈ Ioc 0 m, ∑ d ∈ Ioc n m, w f d / (d : ℝ)) ≤ total f m := by
  have expand (n : ℕ) :
      (∑ d ∈ Ioc n m, w f d / (d : ℝ)) =
        ∑ d ∈ Ioc 0 m, if n < d then w f d / (d : ℝ) else 0 := by
    rw [← sum_filter]
    congr 1
    ext d
    simp only [mem_Ioc, mem_filter]
    omega
  simp_rw [expand]
  rw [sum_comm]
  unfold total
  refine sum_le_sum fun d hd => ?_
  rw [← sum_filter]
  have hset : (Ioc 0 m).filter (fun n => n < d) = Ioc 0 (d - 1) := by
    have := mem_Ioc.mp hd
    ext n
    simp only [mem_Ioc, mem_filter]
    omega
  rw [hset, sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
  have hdR : (0 : ℝ) < d := by exact_mod_cast (mem_Ioc.mp hd).1
  calc
    _ ≤ (d : ℝ) * (w f d / (d : ℝ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le d 1)
        (div_nonneg (w_nonneg _ _) hdR.le)
    _ = _ := by field_simp

theorem mean_drift {f : ArithmeticFunction ℂ} (hf : f.IsMultiplicative)
    (hpow : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, f (p ^ k) = f p ^ k)
    (hunit : ∀ p : ℕ, ‖f p‖ ≤ 1) (m : ℕ) (hm : 2 ≤ m) :
    (∑ n ∈ Ioc 0 m, ‖mean f n - mean f m‖) ≤
      (2 + 4 * countConstant) * (m : ℝ) * weight f m / Real.log m := by
  have hmR : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hlog : 0 < Real.log (m : ℝ) := Real.log_pos hmR
  have hsqrt : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 (by positivity)
  let k := m.sqrt
  have hkm : k ≤ m := Nat.sqrt_le_self _
  have hk : (k : ℝ) ≤ Real.sqrt (m : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (show k ^ 2 ≤ m by simpa [pow_two, k] using Nat.sqrt_le m)
  have hhead : (∑ n ∈ Ioc 0 k, total f n / (n : ℝ)) ≤ (k : ℝ) * weight f m := by
    refine (sum_le_sum fun n hn =>
      (total_div_le_weight f n).trans (weight_mono f ((mem_Ioc.mp hn).2.trans hkm))).trans_eq ?_
    simp [nsmul_eq_mul]
  have htail : (∑ n ∈ Ioc k m, total f n / (n : ℝ)) ≤
      (m : ℝ) * (2 * countConstant * weight f m / Real.log m) := by
    have hconst : 0 ≤ (2 * countConstant * weight f m / Real.log m) :=
      div_nonneg (mul_nonneg (by positivity [countConstant_pos]) (weight_nonneg _ _)) hlog.le
    calc
      _ ≤ ∑ _n ∈ Ioc k m, (2 * countConstant * weight f m / Real.log m) := by
        refine sum_le_sum fun n hn => ?_
        have hns : Real.sqrt (m : ℝ) ≤ n := by
          apply Real.sqrt_le_iff.mpr
          refine ⟨by positivity, ?_⟩
          exact_mod_cast (show m ≤ n ^ 2 by
            have := Nat.lt_succ_sqrt m
            have hklt := (mem_Ioc.mp hn).1
            rw [pow_two]
            exact (lt_of_lt_of_le this (Nat.mul_le_mul hklt hklt)).le)
        have hn2 : 2 ≤ n := by
          have hk1 : 1 ≤ k := Nat.le_sqrt.mpr (by omega)
          have := (mem_Ioc.mp hn).1
          omega
        have hlen := Real.log_le_log hsqrt hns
        rw [Real.log_sqrt (by positivity : 0 ≤ (m : ℝ))] at hlen
        have hnl : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
        calc
          _ ≤ countConstant * weight f n / Real.log n := total_div_le hf hpow hunit n hn2
          _ ≤ countConstant * weight f m / (Real.log m / 2) := by
            exact (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (weight_mono f (mem_Ioc.mp hn).2) countConstant_pos.le)
                hnl.le).trans (div_le_div_of_nonneg_left
                  (mul_nonneg countConstant_pos.le (weight_nonneg _ _)) (by positivity) hlen)
          _ = _ := by ring
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, Nat.card_Ioc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m k) hconst
  have hkerr : (k : ℝ) * weight f m ≤ 2 * (m : ℝ) * weight f m / Real.log m := by
    rw [le_div_iff₀ hlog]
    have hklog : (k : ℝ) * Real.log m ≤ 2 * (m : ℝ) := by
      calc
        _ ≤ Real.sqrt m * (2 * Real.sqrt m) :=
          mul_le_mul hk (log_le_twice_sqrt hmR.le) hlog.le hsqrt.le
        _ = _ := by nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ m by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hklog (weight_nonneg f m)]
  have hcenter (n : ℕ) (hn : n ∈ Ioc 0 m) :
      ‖mean f n - mean f m‖ ≤ total f n / (n : ℝ) +
        (∑ d ∈ Ioc n m, w f d / (d : ℝ)) + total f m / (m : ℝ) := by
    have hid : mean f n - mean f m =
      ((mean f n - center f n) + (center f n - center f m)) - (mean f m - center f m) := by ring
    rw [hid]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (mean_center f (mem_Ioc.mp hn).1) (center_dist f (mem_Ioc.mp hn).2)))
      (mean_center f (by omega)))
  calc
    _ ≤ ∑ n ∈ Ioc 0 m, (total f n / (n : ℝ) +
      (∑ d ∈ Ioc n m, w f d / (d : ℝ)) + total f m / (m : ℝ)) := sum_le_sum hcenter
    _ ≤ (2 * (m : ℝ) * weight f m / Real.log m +
        (m : ℝ) * (2 * countConstant * weight f m / Real.log m)) + total f m + total f m := by
      rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero,
        ← sum_Ioc_consecutive (f := fun n => total f n / (n : ℝ)) zero_le hkm]
      apply add_le_add (add_le_add (add_le_add (hhead.trans hkerr) htail) (sum_tails _ _))
      apply le_of_eq
      field_simp
    _ ≤ _ := by
      have htotal : total f m ≤ countConstant * weight f m / Real.log m * (m : ℝ) :=
        (div_le_iff₀ (by positivity : (0 : ℝ) < m)).mp (total_div_le hf hpow hunit m hm)
      ring_nf at htotal ⊢
      linarith only [htotal]
end
end SiftedLipschitz

namespace SiftedLipschitz
open Finset ArithmeticFunction
noncomputable section

def weightTerm (f : ArithmeticFunction ℂ) (n : ℕ) : ℝ :=
  w f n / (n : ℝ)

theorem weightTerm_nonneg (f : ArithmeticFunction ℂ) (n : ℕ) :
    0 ≤ weightTerm f n := div_nonneg (w_nonneg _ _) (by positivity)

theorem tail_sum_le (m : ℕ) (hm : 1 ≤ m) :
    (∑ n ∈ Ioc 1 m, 2 / ((n : ℝ) * ((n : ℝ) - 1))) = 2 - 2 / (m : ℝ) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm' : 1 ≤ m
    · rw [sum_Ioc_succ_top hm', ih hm', Nat.cast_succ]
      have hmR : (0 : ℝ) < m := by exact_mod_cast hm'
      field_simp [hmR.ne']
      <;> ring
    · have : m = 0 := by omega
      subst m
      norm_num

theorem local_series {f : ArithmeticFunction ℂ} (hf : f.IsMultiplicative)
    (hpow : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, f (p ^ k) = f p ^ k)
    (hunit : ∀ p : ℕ, ‖f p‖ ≤ 1)
    {p : ℕ} (hp : p.Prime) :
    Summable (fun k : ℕ => weightTerm f (p ^ k)) ∧
    (∑' k : ℕ, weightTerm f (p ^ k)) ≤
      Real.exp (‖1 - f p‖ / (p : ℝ) + 2 / ((p : ℝ) * ((p : ℝ) - 1))) := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by positivity
  let B (k : ℕ) : ℝ := (‖1 - f p‖ / (p : ℝ)) * ((p : ℝ)⁻¹) ^ k
  have hdom (k : ℕ) : weightTerm f (p ^ (k + 1)) ≤ B k := by
    rw [weightTerm, w_pow hpow hp, Nat.cast_pow]
    calc
      _ ≤ ‖1 - f p‖ / (p : ℝ) ^ (k + 1) :=
        div_le_div_of_nonneg_right
          (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hunit p)))
          (by positivity)
      _ = B k := by simp only [B, pow_succ, inv_pow]; ring
  have hgeo : Summable (fun k : ℕ => ((p : ℝ)⁻¹) ^ k) :=
    summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hpR)
  have hB : Summable B := hgeo.mul_left _
  have hs : Summable (fun k : ℕ => weightTerm f (p ^ k)) :=
    (summable_nat_add_iff 1).mp (Summable.of_nonneg_of_le (fun _ => weightTerm_nonneg _ _) hdom hB)
  refine ⟨hs, ?_⟩
  have htail := Summable.tsum_le_tsum hdom ((summable_nat_add_iff 1).mpr hs) hB
  have hgeom : (∑' k, B k) = ‖1 - f p‖ / ((p : ℝ) - 1) := by
    simp only [B, tsum_mul_left, tsum_geometric_of_lt_one (by positivity : 0 ≤ (p : ℝ)⁻¹)
      (inv_lt_one_of_one_lt₀ hpR)]
    field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]
  rw [hgeom] at htail
  have hprime : ‖1 - f p‖ ≤ 2 := by
    have := norm_sub_le (1 : ℂ) (f p)
    simp only [norm_one] at this
    linarith [hunit p]
  have hsplit : ‖1 - f p‖ / ((p : ℝ) - 1) ≤
      ‖1 - f p‖ / (p : ℝ) + 2 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    calc
      _ = ‖1 - f p‖ / (p : ℝ) + ‖1 - f p‖ / ((p : ℝ) * ((p : ℝ) - 1)) := by
        field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]
        <;> ring
      _ ≤ _ := add_le_add le_rfl
        (div_le_div_of_nonneg_right hprime (mul_nonneg hp0.le (sub_nonneg.mpr hpR.le)))
  rw [hs.tsum_eq_zero_add]
  simp only [pow_zero, weightTerm, w_one hf, Nat.cast_one, div_one] at ⊢
  refine (add_le_add le_rfl (htail.trans hsplit)).trans ?_
  rw [add_comm 1]
  exact Real.add_one_le_exp
    (‖1 - f p‖ / (p : ℝ) + 2 / ((p : ℝ) * ((p : ℝ) - 1)))

theorem weight_le_exp {f : ArithmeticFunction ℂ} (hf : f.IsMultiplicative)
    (hpow : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, f (p ^ k) = f p ^ k)
    (hunit : ∀ p : ℕ, ‖f p‖ ≤ 1) (m : ℕ) (hm : 1 ≤ m) :
    weight f m ≤ Real.exp (2 + ∑ p ∈ (m + 1).primesBelow, ‖1 - f p‖ / (p : ℝ)) := by
  have hf1 : weightTerm f 1 = 1 := by simp [weightTerm, w_one hf]
  have hfm {a b : ℕ} (hab : a.Coprime b) :
      weightTerm f (a * b) = weightTerm f a * weightTerm f b := by
    simp [weightTerm, (w_mul hf).map_mul_of_coprime hab, mul_div_mul_comm]
  have hseries {p : ℕ} (hp : p.Prime) : Summable (fun k : ℕ => ‖weightTerm f (p ^ k)‖) := by
    simp only [Real.norm_eq_abs, abs_of_nonneg (weightTerm_nonneg _ _)]
    exact (local_series hf hpow hunit hp).1
  have hsum := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum hf1 hfm
    hseries (m + 1)).2
  have hsm (n : ℕ) (hn : n ∈ Ioc 0 m) : n ∈ (m + 1).smoothNumbers :=
    Nat.mem_smoothNumbers_of_lt (mem_Ioc.mp hn).1 (Nat.lt_succ_of_le (mem_Ioc.mp hn).2)
  have hle : weight f m ≤ ∏ p ∈ (m + 1).primesBelow, ∑' k : ℕ, weightTerm f (p ^ k) := by
    change (∑ n ∈ Ioc 0 m, weightTerm f n) ≤ _
    rw [← Finset.sum_subtype_of_mem _ hsm]
    exact sum_le_hasSum _ (fun n _ => weightTerm_nonneg _ _) hsum
  refine hle.trans ?_
  calc
    _ ≤ ∏ p ∈ (m + 1).primesBelow,
        Real.exp (‖1 - f p‖ / (p : ℝ) + 2 / ((p : ℝ) * ((p : ℝ) - 1))) := by
      refine prod_le_prod (fun p _ => tsum_nonneg fun _ => weightTerm_nonneg _ _) fun p hp => ?_
      exact (local_series hf hpow hunit (Nat.mem_primesBelow.mp hp).2).2
    _ ≤ _ := by
      rw [← Real.exp_sum, sum_add_distrib, Real.exp_le_exp]
      have hsub : (m + 1).primesBelow ⊆ Ioc 1 m := by
        intro p hp
        obtain ⟨hpm, hprime⟩ := Nat.mem_primesBelow.mp hp
        exact mem_Ioc.mpr ⟨hprime.one_lt, Nat.le_of_lt_succ hpm⟩
      have hc := sum_le_sum_of_subset_of_nonneg hsub
        (f := fun n : ℕ => 2 / ((n : ℝ) * ((n : ℝ) - 1))) (fun n hn _ => by
          have hnR : (1 : ℝ) < n := by exact_mod_cast (mem_Ioc.mp hn).1
          positivity)
      rw [tail_sum_le m hm] at hc
      linarith [show (0 : ℝ) ≤ 2 / (m : ℝ) by positivity]

theorem reciprocal_prime_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 2 ≤ x →
    (∑ p ∈ (⌊x⌋₊ + 1).primesBelow, (1 : ℝ) / p) ≤ Real.log (Real.log x) + K := by
  obtain ⟨K, hK⟩ := ChowlaMertens.Mertens.sum_prime_div_eq_log_log
  refine ⟨max K 0, le_max_right _ _, fun x hx => ?_⟩
  have hs : (⌊x⌋₊ + 1).primesBelow = (Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primesBelow, mem_filter, mem_Ioc]
    exact ⟨fun h => ⟨⟨h.2.pos, Nat.le_of_lt_succ h.1⟩, h.2⟩,
      fun h => ⟨Nat.lt_succ_of_le h.1.2, h.2⟩⟩
  rw [hs]
  have hh := (le_abs_self _).trans (hK x hx)
  linarith [le_max_left K 0]

theorem norm_linear {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖1 - z‖ ≤ 1 / 3 + (3 / 2) * (1 - z.re) := by
  have hn : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  have he : ‖1 - z‖ ^ 2 = 1 - 2 * z.re + ‖z‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    ring
  nlinarith only [he, hn, sq_nonneg (‖1 - z‖ - 2 / 3)]

end
end SiftedLipschitz

namespace SiftedLipschitz
open Finset ArithmeticFunction
noncomputable section

open scoped Classical

def avoid (B : ℕ → Prop) (n : ℕ) : Prop :=
  ¬ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ B p

def cut (f : ArithmeticFunction ℂ) (B : ℕ → Prop) : ArithmeticFunction ℂ :=
  ⟨fun n => if avoid B n then f n else 0, by split <;> simp⟩

theorem cut_apply (f : ArithmeticFunction ℂ) (B : ℕ → Prop) (n : ℕ) :
    cut f B n = if avoid B n then f n else 0 := rfl

theorem avoid_mul (B : ℕ → Prop) (m n : ℕ) :
    avoid B (m * n) ↔ avoid B m ∧ avoid B n := by
  simp only [avoid, not_exists]
  constructor
  · intro h
    exact ⟨fun p ⟨hp, hd, hB⟩ => h p ⟨hp, dvd_mul_of_dvd_left hd n, hB⟩,
      fun p ⟨hp, hd, hB⟩ => h p ⟨hp, dvd_mul_of_dvd_right hd m, hB⟩⟩
  · rintro ⟨hm, hn⟩ p ⟨hp, hd, hB⟩
    exact (hp.dvd_mul.mp hd).elim (fun h => hm p ⟨hp, h, hB⟩) (fun h => hn p ⟨hp, h, hB⟩)

theorem cut_one (f : ArithmeticFunction ℂ) (hf : f 1 = 1) (B : ℕ → Prop) :
    cut f B 1 = 1 := by
  rw [cut_apply, if_pos ?_, hf]
  rintro ⟨p, hp, hd, _⟩
  exact hp.ne_one (Nat.dvd_one.mp hd)

theorem cut_mul {f : ArithmeticFunction ℂ} (hf : ∀ a b : ℕ, f (a * b) = f a * f b)
    (B : ℕ → Prop) (a b : ℕ) :
    cut f B (a * b) = cut f B a * cut f B b := by
  simp only [cut_apply, avoid_mul, hf]
  by_cases ha : avoid B a <;> by_cases hb : avoid B b <;> simp [ha, hb]

theorem cut_prime (f : ArithmeticFunction ℂ) (B : ℕ → Prop) {p : ℕ} (hp : p.Prime) :
    cut f B p = if B p then 0 else f p := by
  have he : avoid B p ↔ ¬ B p := by
    constructor
    · exact fun h hB => h ⟨p, hp, dvd_rfl, hB⟩
    · rintro h ⟨q, hq, hd, hB⟩
      rcases (Nat.dvd_prime hp).mp hd with rfl | rfl
      · exact hq.ne_one rfl
      · exact h hB
  rw [cut_apply, he]
  by_cases h : B p <;> simp [h]

theorem cut_norm {f : ArithmeticFunction ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (B : ℕ → Prop) (n : ℕ) :
    ‖cut f B n‖ ≤ 1 := by
  rw [cut_apply]
  split
  · exact hf n
  · simp

def primes (m : ℕ) : Finset ℕ := (m + 1).primesBelow

theorem mem_primes {p m : ℕ} : p ∈ primes m ↔ p ≤ m ∧ p.Prime := by
  simp [primes, Nat.mem_primesBelow]

theorem prime_tail_dist {f : ArithmeticFunction ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {X : ℝ} (hX : 0 < X) {m : ℕ} (hm : (m : ℝ) ≤ 2 * X) :
    (∑ p ∈ primes m, (1 - (f p).re) / (p : ℝ)) ≤
      (∑ p ∈ primes ⌊X⌋₊, (1 - (f p).re) / (p : ℝ)) + 4 := by
  let a (p : ℕ) : ℝ := (1 - (f p).re) / (p : ℝ)
  have ha0 (p : ℕ) : 0 ≤ a p := by
    unfold a
    exact div_nonneg (sub_nonneg.mpr ((Complex.re_le_norm _).trans (hf _))) (by positivity)
  have ha2 (p : ℕ) (hp : X < (p : ℝ)) : a p ≤ 2 / X := by
    have hre := (le_abs_self (-(f p).re)).trans (by simpa using Complex.abs_re_le_norm (f p))
    have hnum : 1 - (f p).re ≤ 2 := by linarith [hf p]
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
      (div_le_div_of_nonneg_left (by norm_num) hX hp.le)
  have hsplit := sum_filter_add_sum_filter_not (s := primes m) (p := fun p => p ≤ ⌊X⌋₊) a
  change (∑ p ∈ primes m, a p) ≤ (∑ p ∈ primes ⌊X⌋₊, a p) + 4
  rw [← hsplit]
  apply add_le_add
  · apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => ha0 p)
    intro p hp
    exact mem_primes.mpr ⟨(mem_filter.mp hp).2, (mem_primes.mp (mem_filter.mp hp).1).2⟩
  · have hcard : ((primes m).filter (fun p => ¬p ≤ ⌊X⌋₊)).card ≤ m := by
      have hsub : (primes m).filter (fun p => ¬p ≤ ⌊X⌋₊) ⊆ Ioc 0 m := by
        intro p hp
        have hp' := mem_primes.mp (mem_filter.mp hp).1
        exact mem_Ioc.mpr ⟨hp'.2.pos, hp'.1⟩
      simpa using card_le_card hsub
    calc
      _ ≤ ∑ _p ∈ (primes m).filter (fun p => ¬p ≤ ⌊X⌋₊), 2 / X := by
        refine sum_le_sum fun p hp => ha2 p ?_
        exact lt_of_not_ge fun hx => (mem_filter.mp hp).2 ((Nat.le_floor_iff hX.le).mpr hx)
      _ ≤ (m : ℝ) * (2 / X) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ ≤ 4 := by
        rw [← mul_div_assoc, div_le_iff₀ hX]
        linarith

theorem capped_prime_sums {K X : ℝ}
    (hK : ∀ x : ℝ, 2 ≤ x → (∑ p ∈ primes ⌊x⌋₊, (1 : ℝ) / p) ≤ Real.log (Real.log x) + K)
    (hX : 4 ≤ X) (m : ℕ) (hm : (m : ℝ) ≤ 2 * X)
    (B : ℕ → Prop) (hB : ∀ p, B p → (p : ℝ) ≤ Real.exp (Real.sqrt (Real.log X))) :
    (∑ p ∈ primes m, (1 : ℝ) / p) ≤ Real.log (Real.log X) + K + 1 ∧
      (∑ p ∈ (primes m).filter B, (1 : ℝ) / p) ≤ Real.log (Real.log X) / 2 + K := by
  have hX0 : 0 < X := by linarith
  have hlX : 0 < Real.log X := Real.log_pos (by linarith)
  have hmul : 0 < 2 * X := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog2X := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ X by linarith)
  have hcap : (2 : ℝ) ≤ Real.exp (Real.sqrt (Real.log X)) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_le_exp]
    apply Real.le_sqrt_of_sq_le
    nlinarith only [hlog2X, mul_nonneg hlog2.le (sub_nonneg.mpr hlog2le)]
  constructor
  · have hsub : primes m ⊆ primes ⌊2 * X⌋₊ := fun p hp =>
      mem_primes.mpr ⟨(mem_primes.mp hp).1.trans ((Nat.le_floor_iff hmul.le).mpr hm),
        (mem_primes.mp hp).2⟩
    have hsmall : (∑ p ∈ primes m, (1 : ℝ) / p) ≤ ∑ p ∈ primes ⌊2 * X⌋₊, (1 : ℝ) / p :=
      sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
    have hbound := hsmall.trans (hK (2 * X) (by linarith))
    have hlog : Real.log (Real.log (2 * X)) ≤ Real.log (Real.log X) + 1 := by
      calc
        _ ≤ Real.log (2 * Real.log X) := by
          apply Real.log_le_log (Real.log_pos (by linarith))
          rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hX0.ne']
          linarith
        _ ≤ _ := by
          rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hlX.ne']
          linarith
    linarith
  · have hsub : (primes m).filter B ⊆ primes ⌊Real.exp (Real.sqrt (Real.log X))⌋₊ := by
      intro p hp
      exact mem_primes.mpr ⟨(Nat.le_floor_iff (Real.exp_pos _).le).mpr (hB p (mem_filter.mp hp).2),
        (mem_primes.mp (mem_filter.mp hp).1).2⟩
    have hsmall : (∑ p ∈ (primes m).filter B, (1 : ℝ) / p) ≤
        ∑ p ∈ primes ⌊Real.exp (Real.sqrt (Real.log X))⌋₊, (1 : ℝ) / p :=
      sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
    have hbound := hsmall.trans (hK _ hcap)
    rwa [Real.log_exp, Real.log_sqrt hlX.le] at hbound

theorem cut_weight {K X : ℝ}
    (hK : ∀ x : ℝ, 2 ≤ x → (∑ p ∈ primes ⌊x⌋₊, (1 : ℝ) / p) ≤ Real.log (Real.log x) + K)
    (hX : 4 ≤ X) (m : ℕ) (hm₀ : 1 ≤ m) (hm : (m : ℝ) ≤ 2 * X)
    (f : ArithmeticFunction ℂ) (hf₁ : f 1 = 1)
    (hf_mul : ∀ a b : ℕ, f (a * b) = f a * f b) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hd : (∑ p ∈ primes ⌊X⌋₊, (1 - (f p).re) / (p : ℝ)) ≤ Real.log (Real.log X) / 8)
    (B : ℕ → Prop) (hB : ∀ p, B p → (p : ℝ) ≤ Real.exp (Real.sqrt (Real.log X))) :
    weight (cut f B) m ≤ Real.exp (K + 9) * Real.log X ^ (55 / 64 : ℝ) := by
  have hmul := cut_mul hf_mul B
  have hone := cut_one f hf₁ B
  have hpow (p k : ℕ) : cut f B (p ^ k) = cut f B p ^ k := by
    induction k with
    | zero => simp [hone]
    | succ k ih => rw [pow_succ, hmul, ih, pow_succ]
  have hw := weight_le_exp (f := cut f B) ⟨hone, fun _ => hmul _ _⟩
    (fun {p} _ k => hpow p k) (cut_norm hf B) m hm₀
  have hbound (p : ℕ) (hp : p.Prime) : ‖1 - cut f B p‖ / (p : ℝ) ≤
      (1 / 3 : ℝ) * (1 / (p : ℝ)) +
      (if B p then (2 / 3 : ℝ) * (1 / (p : ℝ)) else 0) +
      (3 / 2 : ℝ) * ((1 - (f p).re) / (p : ℝ)) := by
    have hpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hval : 0 ≤ 1 - (f p).re :=
       sub_nonneg.mpr ((Complex.re_le_norm _).trans (hf p))
    rw [cut_prime f B hp]
    by_cases h : B p
    · simp only [if_pos h, sub_zero, norm_one]
      have : 0 ≤ (3 / 2 : ℝ) * ((1 - (f p).re) / (p : ℝ)) := by positivity
      linarith
    · simp only [if_neg h, add_zero]
      have hh := div_le_div_of_nonneg_right (norm_linear (hf p)) hpos.le
      linarith only [hh,
        show (1 / 3 + 3 / 2 * (1 - (f p).re)) / (p : ℝ) =
          (1 / 3 : ℝ) * (1 / (p : ℝ)) +
            (3 / 2 : ℝ) * ((1 - (f p).re) / (p : ℝ)) by ring]
  have htotal : (∑ p ∈ primes m, ‖1 - cut f B p‖ / (p : ℝ)) ≤
      (1 / 3 : ℝ) * (∑ p ∈ primes m, (1 : ℝ) / p) +
      (2 / 3 : ℝ) * (∑ p ∈ (primes m).filter B, (1 : ℝ) / p) +
      (3 / 2 : ℝ) * (∑ p ∈ primes m, (1 - (f p).re) / (p : ℝ)) := by
    simp only [mul_sum, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    by_cases h : B p <;> simpa [h] using hbound p (mem_primes.mp hp).2
  have htail := prime_tail_dist hf (show 0 < X by linarith) hm
  obtain ⟨hbig, hsmall⟩ := capped_prime_sums hK hX m hm B hB
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hLL : 0 ≤ Real.log (Real.log X) := by
    have hh : Real.log 4 ≤ Real.log X := Real.log_le_log (by norm_num) hX
    have hh' : (1 : ℝ) ≤ Real.log 4 := by
      have := Real.log_two_gt_d9
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
      linarith
    exact Real.log_nonneg (hh'.trans hh)
  refine hw.trans ?_
  rw [Real.rpow_def_of_pos hL, ← Real.exp_add, Real.exp_le_exp]
  change 2 + (∑ p ∈ primes m, ‖1 - cut f B p‖ / (p : ℝ)) ≤ _
  linarith

end
end SiftedLipschitz

namespace SiftedLipschitz
open Finset ArithmeticFunction
noncomputable section
open scoped Classical

def sift (f : ArithmeticFunction ℂ) (J : Finset ℕ) (B : ℕ → ℕ → Prop) :
    ArithmeticFunction ℂ :=
  ⟨fun n => if ∀ j ∈ J, ¬avoid (B j) n then f n else 0, by split <;> simp⟩

theorem sift_expand (f : ArithmeticFunction ℂ) (J : Finset ℕ) (B : ℕ → ℕ → Prop) (n : ℕ) :
    sift f J B n = ∑ I ∈ J.powerset, (-1 : ℂ) ^ I.card * cut f (fun p => ∃ j ∈ I, B j p) n := by
  let g (j : ℕ) : ℂ := if avoid (B j) n then 1 else 0
  have hg (I : Finset ℕ) :
      (∏ j ∈ I, g j) = if ∀ j ∈ I, avoid (B j) n then 1 else 0 := by
    split_ifs with h
    · exact prod_eq_one fun j hj => if_pos (h j hj)
    · push Not at h
      obtain ⟨j, hj, hj'⟩ := h
      exact prod_eq_zero hj (if_neg hj')
  have hsplit : (∏ j ∈ J, (1 - g j)) = if ∀ j ∈ J, ¬avoid (B j) n then 1 else 0 := by
    split_ifs with h
    · exact prod_eq_one fun j hj => by simp [g, h j hj]
    · push Not at h
      obtain ⟨j, hj, hj'⟩ := h
      exact prod_eq_zero hj (by simp [g, hj'])
  have havoid (I : Finset ℕ) :
      avoid (fun p => ∃ j ∈ I, B j p) n ↔ ∀ j ∈ I, avoid (B j) n := by
    constructor
    · rintro h j hj ⟨p, hp, hd, hB⟩
      exact h ⟨p, hp, hd, j, hj, hB⟩
    · rintro h ⟨p, hp, hd, j, hj, hB⟩
      exact h j hj ⟨p, hp, hd, hB⟩
  calc
    _ = (∏ j ∈ J, (1 - g j)) * f n := by
      change (if ∀ j ∈ J, ¬avoid (B j) n then f n else 0) = _
      rw [hsplit]
      split <;> simp
    _ = _ := by
      rw [prod_sub (fun _ => (1 : ℂ)) g, sum_mul]
      refine sum_congr rfl fun I _ => ?_
      rw [cut_apply, havoid, hg, prod_const_one, mul_one, mul_assoc]
      split <;> simp

theorem mean_expand (f : ArithmeticFunction ℂ) (J : Finset ℕ) (B : ℕ → ℕ → Prop) (n : ℕ) :
    mean (sift f J B) n =
      ∑ I ∈ J.powerset, (-1 : ℂ) ^ I.card * mean (cut f (fun p => ∃ j ∈ I, B j p)) n := by
  simp only [mean, sift_expand]
  rw [sum_comm, sum_div]
  simp only [← mul_sum, mul_div_assoc]

theorem sift_drift (f : ArithmeticFunction ℂ) (J : Finset ℕ) (B : ℕ → ℕ → Prop)
    (m : ℕ) (D : ℝ)
    (hD : ∀ I ∈ J.powerset,
      (∑ n ∈ Ioc 0 m, ‖mean (cut f (fun p => ∃ j ∈ I, B j p)) n -
        mean (cut f (fun p => ∃ j ∈ I, B j p)) m‖) ≤ D) :
    (∑ n ∈ Ioc 0 m, ‖mean (sift f J B) n - mean (sift f J B) m‖) ≤ (2 : ℝ) ^ J.card * D := by
  have hp (n : ℕ) : ‖mean (sift f J B) n - mean (sift f J B) m‖ ≤
      ∑ I ∈ J.powerset, ‖mean (cut f (fun p => ∃ j ∈ I, B j p)) n -
        mean (cut f (fun p => ∃ j ∈ I, B j p)) m‖ := by
    rw [mean_expand, mean_expand, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun I _ => ?_)
    rw [← mul_sub, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc
    _ ≤ ∑ n ∈ Ioc 0 m, ∑ I ∈ J.powerset,
        ‖mean (cut f (fun p => ∃ j ∈ I, B j p)) n -
          mean (cut f (fun p => ∃ j ∈ I, B j p)) m‖ := sum_le_sum fun n _ => hp n
    _ ≤ _ := by
      rw [sum_comm]
      refine (sum_le_sum hD).trans_eq ?_
      simp [nsmul_eq_mul, card_powerset]

def cap (X : ℝ) : ℕ :=
  256 + ⌊Real.log (Real.log X) / (64 * Real.log 2)⌋₊

theorem loglog_nonneg {X : ℝ} (hX : 4 ≤ X) : 0 ≤ Real.log (Real.log X) := by
  have hh : Real.log 4 ≤ Real.log X := Real.log_le_log (by norm_num) hX
  have hh' : (1 : ℝ) ≤ Real.log 4 := by
    have := Real.log_two_gt_d9
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith
  exact Real.log_nonneg (hh'.trans hh)

theorem cap_bound {X : ℝ} (hX : 4 ≤ X) :
    (2 : ℝ) ^ cap X ≤ (2 : ℝ) ^ 256 * Real.log X ^ (1 / 64 : ℝ) := by
  unfold cap
  rw [pow_add]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  gcongr 1
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.rpow_def_of_pos hL, Real.exp_le_exp]
  have hh := Nat.floor_le (div_nonneg (loglog_nonneg hX) (by positivity : 0 ≤ 64 * Real.log 2))
  have hh' := (le_div_iff₀ (show 0 < 64 * Real.log 2 by positivity)).mp hh
  linarith only [hh']

theorem active_le_cap {X h : ℝ} (hX : 4 ≤ X) (hh : 10 ≤ h) {j : ℕ}
    (hj : 1 ≤ j)
    (hQ : (if j = 1 then h else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log h ^ j)) ≤
      Real.exp (Real.sqrt (Real.log X))) : j ≤ cap X := by
  by_cases hj' : 256 ≤ j
  · have hj1 : j ≠ 1 := by omega
    rw [if_neg hj1, Real.exp_le_exp] at hQ
    have hh1 : 1 ≤ Real.log h := by
      have hh' : Real.log 4 ≤ Real.log h := Real.log_le_log (by norm_num) (by linarith)
      have hh'' : (1 : ℝ) ≤ Real.log 4 := by
        have := Real.log_two_gt_d9
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
        linarith
      exact hh''.trans hh'
    have hpower : (2 : ℝ) ^ (32 * j) ≤ Real.sqrt (Real.log X) := by
      refine le_trans ?_ hQ
      rw [pow_mul]
      calc
        _ = (256 : ℝ) ^ (4 * j) := by
          rw [pow_mul]
          norm_num
        _ ≤ (j : ℝ) ^ (4 * j) := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hj') _
        _ ≤ (j : ℝ) ^ (4 * j + 2) * Real.log h ^ j := by
          have hjR : 1 ≤ (j : ℝ) := by exact_mod_cast hj
          exact (pow_le_pow_right₀ hjR (by omega)).trans
            (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hh1))
    have hL : 0 < Real.log X := Real.log_pos (by linarith)
    have hhlog := Real.log_le_log (by positivity) hpower
    rw [Real.log_pow, Real.log_sqrt hL.le] at hhlog
    push_cast at hhlog
    have hl2 : 0 < 64 * Real.log 2 := by positivity
    have hcmp : (j : ℝ) ≤ Real.log (Real.log X) / (64 * Real.log 2) :=
      (le_div_iff₀ hl2).mpr (by linarith only [hhlog])
    have hfloor := (Nat.le_floor_iff (div_nonneg (loglog_nonneg hX) hl2.le)).mpr hcmp
    unfold cap
    omega
  · unfold cap
    omega

def twist (f : ℕ → ℂ) (c : ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else f n * (n : ℂ) ^ (-((c : ℂ) * Complex.I)), if_pos rfl⟩

theorem twist_apply (f : ℕ → ℂ) (c : ℝ) {n : ℕ} (hn : n ≠ 0) :
    twist f c n = f n * (n : ℂ) ^ (-((c : ℂ) * Complex.I)) := if_neg hn

theorem twist_one {f : ℕ → ℂ} (hf : f 1 = 1) (c : ℝ) : twist f c 1 = 1 := by
  rw [twist_apply f c (by decide : (1 : ℕ) ≠ 0), hf, Nat.cast_one, Complex.one_cpow, mul_one]

theorem twist_mul {f : ℕ → ℂ} (hf : ∀ a b : ℕ, f (a * b) = f a * f b)
    (c : ℝ) (a b : ℕ) :
    twist f c (a * b) = twist f c a * twist f c b := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  rw [twist_apply _ _ (mul_ne_zero ha hb), twist_apply _ _ ha, twist_apply _ _ hb, hf,
    Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  ring

theorem twist_norm {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (c : ℝ) (n : ℕ) :
    ‖twist f c n‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [twist_apply _ _ hn.ne', norm_mul, Complex.norm_natCast_cpow_of_pos hn]
  simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, neg_zero, Real.rpow_zero]
  simpa using hf n

theorem twist_exp (f : ℕ → ℂ) (c : ℝ) {p : ℕ} (hp : p ≠ 0) :
    twist f c p = f p * Complex.exp (-Complex.I * c * Real.log (p : ℝ)) := by
  rw [twist_apply _ _ hp, Complex.cpow_def_of_ne_zero (by exact_mod_cast hp),
    ← Complex.natCast_log]
  congr 2
  ring

theorem unnormalize (S : ℕ → ℂ) {n m : ℕ} (hn : n ≠ 0) :
    ‖S n - (n : ℂ) * (S m / (m : ℂ))‖ / (n : ℝ) =
      ‖S n / (n : ℂ) - S m / (m : ℂ)‖ := by
  rw [← Complex.norm_natCast, ← norm_div, sub_div]
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  congr 1
  field_simp

end
end SiftedLipschitz

end OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1

open Finset
open scoped Classical
open OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1.SiftedLipschitz

theorem omaChildProof0 : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  obtain ⟨K, _, hK⟩ := reciprocal_prime_bound
  let A : ℝ := 2 + 4 * countConstant
  let C : ℝ := 2 * (2 : ℝ) ^ 256 * A * Real.exp (K + 9)
  have hA : 0 < A := by unfold A; linarith [countConstant_pos]
  refine ⟨C, by unfold C; positivity, 4, ?_⟩
  intro X h hX hh hhX hbig f hf1 hf_mul hf d c hc hmin r P Q a S hd1 hd2 m hm hm'
  have hm2 : 2 ≤ m := by
    have : (2 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hm0 : (0 : ℝ) < m := by positivity
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  have hlogcmp : Real.log X ≤ 2 * Real.log (m : ℝ) := by
    rw [← Nat.cast_two (R := ℝ), ← Real.log_pow]
    apply Real.log_le_log (by linarith)
    nlinarith only [hm, mul_nonneg hm0.le (sub_nonneg.mpr hmR)]
  let b := twist f c
  have hb := twist_norm hf c
  have hb1 := twist_one hf1 c
  have hbmul := twist_mul hf_mul c
  have hd : (∑ p ∈ primes ⌊X⌋₊, (1 - (b p).re) / (p : ℝ)) ≤ Real.log (Real.log X) / 8 := by
    have hset : primes ⌊X⌋₊ = (Icc 1 ⌊X⌋₊).filter Nat.Prime := by
      ext p
      simp only [mem_primes, mem_Icc, mem_filter]
      exact ⟨fun h => ⟨⟨h.2.one_le, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
    rw [hset]
    calc
      _ = d c := by
        dsimp only [d]
        refine sum_congr rfl fun p hp => ?_
        rw [show b p = f p * Complex.exp (-Complex.I * c * Real.log (p : ℝ)) from
          twist_exp f c (mem_filter.mp hp).2.ne_zero]
      _ ≤ _ := hd2.le
  let J := (Icc 1 (cap X)).filter fun j => Q j ≤ Real.exp (Real.sqrt (Real.log X))
  let B (j p : ℕ) : Prop := P j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q j
  have hJ (j : ℕ) :
      j ∈ J ↔ 1 ≤ j ∧ Q j ≤ Real.exp (Real.sqrt (Real.log X)) := by
    simp only [J, mem_filter, mem_Icc]
    refine ⟨fun hj => ⟨hj.1.1, hj.2⟩, fun hj => ⟨⟨hj.1, ?_⟩, hj.2⟩⟩
    apply active_le_cap hX hh hj.1
    exact hj.2
  have hJcard : J.card ≤ cap X := by
    simpa only [Nat.card_Icc, add_tsub_cancel_right] using
      card_le_card (filter_subset (fun j => Q j ≤ Real.exp (Real.sqrt (Real.log X))) (Icc 1 (cap X)))
  have hJpow : (2 : ℝ) ^ J.card ≤ (2 : ℝ) ^ 256 * Real.log X ^ (1 / 64 : ℝ) :=
    (pow_le_pow_right₀ (by norm_num) hJcard).trans (cap_bound hX)
  have htest (n : ℕ) :
      (∀ j ∈ J, ¬avoid (B j) n) ↔
      (∀ j : ℕ, 1 ≤ j → Q j ≤ Real.exp (Real.sqrt (Real.log X)) →
        ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ P j ≤ p ∧ (p : ℝ) ≤ Q j) := by
    simp only [avoid, not_not, hJ, and_imp, B]
  have hS (n : ℕ) : S n = ∑ k ∈ Ioc 0 n, sift b J B k := by
    have hset : Icc 1 n = Ioc 0 n := by ext k; simp only [mem_Icc, mem_Ioc]; omega
    dsimp only [S]
    rw [hset]
    refine sum_congr rfl fun k hk => ?_
    change a k * (k : ℂ) ^ (-((c : ℂ) * Complex.I)) =
      if ∀ j ∈ J, ¬avoid (B j) k then b k else 0
    dsimp only [a]
    by_cases hp : ∀ j ∈ J, ¬avoid (B j) k
    · rw [if_pos hp, if_pos ((htest k).mp hp)]
      exact (twist_apply _ _ (mem_Ioc.mp hk).1.ne').symm
    · rw [if_neg hp, if_neg (fun h => hp ((htest k).mpr h)), zero_mul]
  have hmean (n : ℕ) : S n / (n : ℂ) = mean (sift b J B) n := by rw [hS, mean]
  let D : ℝ := A * (m : ℝ) * (Real.exp (K + 9) * Real.log X ^ (55 / 64 : ℝ)) / Real.log m
  have hD0 : 0 ≤ D := by unfold D; positivity
  have hD (I : Finset ℕ) (hI : I ∈ J.powerset) :
      (∑ n ∈ Ioc 0 m, ‖mean (cut b (fun p => ∃ j ∈ I, B j p)) n -
        mean (cut b (fun p => ∃ j ∈ I, B j p)) m‖) ≤ D := by
    let E (p : ℕ) : Prop := ∃ j ∈ I, B j p
    have hE (p : ℕ) (hp : E p) : (p : ℝ) ≤ Real.exp (Real.sqrt (Real.log X)) := by
      obtain ⟨j, hj, hp⟩ := hp
      exact hp.2.trans ((hJ j).mp ((mem_powerset.mp hI) hj)).2
    have hmul := cut_mul hbmul E
    have hone := cut_one b hb1 E
    have hpow (p i : ℕ) : cut b E (p ^ i) = cut b E p ^ i := by
      induction i with
      | zero => simp [hone]
      | succ i ih => rw [pow_succ, hmul, ih, pow_succ]
    have hw := cut_weight hK hX m (by omega) hm' b hb1 hbmul hb hd E hE
    refine (mean_drift (f := cut b E) ⟨hone, fun _ => hmul _ _⟩
      (fun {p} _ k => hpow p k) (cut_norm hb E) m hm2).trans ?_
    unfold D
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ A * (m : ℝ))) hlogm.le
  have hpow : Real.log X ^ (1 / 64 : ℝ) * Real.log X ^ (55 / 64 : ℝ) =
      Real.log X ^ (7 / 8 : ℝ) := by
    rw [← Real.rpow_add hL]
    norm_num
  have hr : Real.log X ^ (7 / 8 : ℝ) / Real.log X = r⁻¹ ^ 2 := by
    dsimp only [r]
    rw [← Real.rpow_neg hL.le, ← Real.rpow_mul_natCast hL.le]
    rw [← Real.rpow_sub_one hL.ne']
    norm_num
  have hfinal : (2 : ℝ) ^ J.card * D ≤ C * (m : ℝ) * r⁻¹ ^ 2 := by
    calc
      _ ≤ ((2 : ℝ) ^ 256 * Real.log X ^ (1 / 64 : ℝ)) * D :=
        mul_le_mul_of_nonneg_right hJpow hD0
      _ = ((2 : ℝ) ^ 256 * A * Real.exp (K + 9) * (m : ℝ)) *
          (Real.log X ^ (7 / 8 : ℝ) / Real.log m) := by
        unfold D
        rw [← hpow]
        ring
      _ ≤ ((2 : ℝ) ^ 256 * A * Real.exp (K + 9) * (m : ℝ)) *
          (2 * (Real.log X ^ (7 / 8 : ℝ) / Real.log X)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_iff₀ hlogm]
        have haux : (1 : ℝ) ≤ 2 * Real.log m / Real.log X :=
          (le_div_iff₀ hL).mpr (by simpa only [one_mul] using hlogcmp)
        have haux' := mul_le_mul_of_nonneg_left haux (Real.rpow_nonneg hL.le (7 / 8 : ℝ))
        convert haux' using 1 <;> ring
      _ = _ := by rw [hr]; unfold C; ring
  have hset : Icc 1 m = Ioc 0 m := by ext n; simp only [mem_Icc, mem_Ioc]; omega
  rw [hset]
  refine le_trans (le_of_eq (sum_congr rfl fun n hn => ?_)) ((sift_drift b J B m D hD).trans hfinal)
  rw [unnormalize S (mem_Ioc.mp hn).1.ne', hmean n, hmean m]

end

section

-- Credit: @bigdegenenergy

/-! Sum against integral for `n ^ (i δ)`: a mean value bound on each unit interval,
with the antiderivative `y ^ (1 + i δ) / (1 + i δ)`, and a harmonic sum bound. -/

open Finset

namespace OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2

noncomputable section

private theorem exp_diff (a b : ℝ) :
    ‖Complex.exp ((b : ℂ) * Complex.I) - Complex.exp ((a : ℂ) * Complex.I)‖ ≤ |b - a| := by
  have hsplit : Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((a : ℂ) * Complex.I) * Complex.exp (Complex.I * ((b - a : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hsplit, show Complex.exp ((a : ℂ) * Complex.I) * Complex.exp (Complex.I * ((b - a : ℝ) : ℂ)) -
      Complex.exp ((a : ℂ) * Complex.I) =
      Complex.exp ((a : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((b - a : ℝ) : ℂ)) - 1) by ring,
    norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private theorem cpow_eq_exp (δ y : ℝ) (hy : 0 < y) :
    (y : ℂ) ^ ((δ : ℂ) * Complex.I) = Complex.exp ((δ * Real.log y : ℝ) * Complex.I) := by
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  rw [Complex.cpow_def_of_ne_zero hy0, ← Complex.ofReal_log hy.le]
  congr 1
  push_cast
  ring

private theorem harm_le (M : ℕ) (hM : 1 ≤ M) :
    (∑ k ∈ range M, (1 : ℝ) / ((k : ℝ) + 1)) ≤ 1 + Real.log M := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    rw [Finset.sum_range_succ]
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have hkey : (1 : ℝ) / ((M : ℝ) + 1) ≤ Real.log ((M + 1 : ℕ) : ℝ) - Real.log M := by
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < M / ((M : ℝ) + 1) by positivity)
      rw [Real.log_div hMr.ne' (by positivity)] at h1
      push_cast
      have : (M : ℝ) / ((M : ℝ) + 1) - 1 = -(1 / ((M : ℝ) + 1)) := by
        field_simp
        ring
      linarith
    linarith

/-- One step of the comparison between the sum and the integral. -/
private theorem one_step (δ : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    ‖((n : ℝ) : ℂ) ^ ((δ : ℂ) * Complex.I) -
      ((((n : ℝ) : ℂ) ^ ((δ : ℂ) * Complex.I + 1) / ((δ : ℂ) * Complex.I + 1)) -
        ((((n : ℝ) - 1 : ℝ) : ℂ) ^ ((δ : ℂ) * Complex.I + 1) / ((δ : ℂ) * Complex.I + 1)))‖ ≤
      |δ| / ((n : ℝ) - 1) := by
  set s : ℂ := (δ : ℂ) * Complex.I with hs
  have hs1 : s ≠ -1 := by
    intro h
    have := congrArg Complex.re h
    simp [hs] at this
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let G : ℝ → ℂ := fun y => (y : ℂ) ^ (s + 1) / (s + 1) - (y : ℂ) * ((n : ℝ) : ℂ) ^ s
  have hderiv : ∀ y ∈ Set.Icc ((n : ℝ) - 1) n,
      HasDerivWithinAt G ((y : ℂ) ^ s - ((n : ℝ) : ℂ) ^ s) (Set.Icc ((n : ℝ) - 1) n) y := by
    intro y hy
    have hy0 : y ≠ 0 := by linarith [hy.1]
    have h1 := hasDerivAt_ofReal_cpow_const' hy0 hs1
    have h2 : HasDerivAt (fun y : ℝ => (y : ℂ) * ((n : ℝ) : ℂ) ^ s) (((n : ℝ) : ℂ) ^ s) y := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const (((n : ℝ) : ℂ) ^ s)
    exact (h1.sub h2).hasDerivWithinAt
  have hbound : ∀ y ∈ Set.Ico ((n : ℝ) - 1) n,
      ‖(y : ℂ) ^ s - ((n : ℝ) : ℂ) ^ s‖ ≤ |δ| / ((n : ℝ) - 1) := by
    intro y hy
    have hypos : 0 < y := by linarith [hy.1]
    rw [hs, cpow_eq_exp δ y hypos, cpow_eq_exp δ n (by linarith)]
    rw [norm_sub_rev]
    refine (exp_diff _ _).trans ?_
    have hlog : Real.log y ≤ Real.log n := Real.log_le_log hypos hy.2.le
    have hlog2 : Real.log n - Real.log y ≤ 1 / ((n : ℝ) - 1) := by
      rw [← Real.log_div (by linarith) hypos.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [div_sub_one hypos.ne', div_le_div_iff₀ hypos (by linarith)]
      nlinarith [hy.1, hy.2]
    rw [show δ * Real.log n - δ * Real.log y = δ * (Real.log n - Real.log y) by ring, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ Real.log n - Real.log y)]
    calc
      _ ≤ |δ| * (1 / ((n : ℝ) - 1)) := mul_le_mul_of_nonneg_left hlog2 (abs_nonneg _)
      _ = _ := by ring
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound n
    (Set.right_mem_Icc.mpr (by linarith))
  have hG : G n - G ((n : ℝ) - 1) = -(((n : ℝ) : ℂ) ^ s -
      ((((n : ℝ) : ℂ) ^ (s + 1) / (s + 1)) -
        ((((n : ℝ) - 1 : ℝ) : ℂ) ^ (s + 1) / (s + 1)))) := by
    simp only [G]
    push_cast
    ring
  rw [hG, norm_neg] at hmvt
  calc
    _ ≤ |δ| / ((n : ℝ) - 1) * ((n : ℝ) - ((n : ℝ) - 1)) := hmvt
    _ = _ := by ring

private theorem sum_compare (δ : ℝ) (M : ℕ) :
    ‖(∑ n ∈ Icc 1 (M + 1), ((n : ℝ) : ℂ) ^ ((δ : ℂ) * Complex.I)) -
      (((M + 1 : ℕ) : ℝ) : ℂ) ^ ((δ : ℂ) * Complex.I + 1) / ((δ : ℂ) * Complex.I + 1)‖ ≤
      2 + |δ| * ∑ k ∈ range M, (1 : ℝ) / ((k : ℝ) + 1) := by
  set s : ℂ := (δ : ℂ) * Complex.I with hs
  induction M with
  | zero =>
    simp only [zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Complex.ofReal_one,
      Complex.one_cpow, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    have hre : (s + 1).re = 1 := by simp [hs]
    have hnorm : 1 ≤ ‖s + 1‖ := by
      have := Complex.abs_re_le_norm (s + 1)
      rw [hre, abs_one] at this
      exact this
    have hinv : ‖(1 : ℂ) / (s + 1)‖ ≤ 1 := by
      rw [norm_div, norm_one]
      exact (div_le_one (by linarith)).mpr hnorm
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖(1 : ℂ) / (s + 1)‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ]
    have hstep := one_step δ (M + 2) (by omega)
    have hcast : ((M + 2 : ℕ) : ℝ) - 1 = ((M + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast] at hstep
    have hstep' : ‖(((M + 2 : ℕ) : ℝ) : ℂ) ^ s - ((((M + 2 : ℕ) : ℝ) : ℂ) ^ (s + 1) / (s + 1) -
        (((M + 1 : ℕ) : ℝ) : ℂ) ^ (s + 1) / (s + 1))‖ ≤ |δ| / ((M + 1 : ℕ) : ℝ) := hstep
    have hdecomp : (∑ n ∈ Icc 1 (M + 1), ((n : ℝ) : ℂ) ^ s) + (((M + 1 + 1 : ℕ) : ℝ) : ℂ) ^ s -
        (((M + 1 + 1 : ℕ) : ℝ) : ℂ) ^ (s + 1) / (s + 1) =
        ((∑ n ∈ Icc 1 (M + 1), ((n : ℝ) : ℂ) ^ s) -
          (((M + 1 : ℕ) : ℝ) : ℂ) ^ (s + 1) / (s + 1)) +
        ((((M + 2 : ℕ) : ℝ) : ℂ) ^ s - ((((M + 2 : ℕ) : ℝ) : ℂ) ^ (s + 1) / (s + 1) -
          (((M + 1 : ℕ) : ℝ) : ℂ) ^ (s + 1) / (s + 1))) := by
      ring
    rw [hdecomp]
    refine (norm_add_le _ _).trans ?_
    calc
      _ ≤ (2 + |δ| * ∑ k ∈ range M, (1 : ℝ) / ((k : ℝ) + 1)) + |δ| / ((M + 1 : ℕ) : ℝ) :=
        add_le_add ih hstep'
      _ = _ := by push_cast; ring

end

end OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2

open OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2

theorem omaChildProof1 : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  refine ⟨1, one_pos, 10 ^ 7, ?_⟩
  intro X hX δ hδ m hm1 hm2
  have hX1 : (1 : ℝ) < X := by linarith
  have hL : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  set L := Real.log X with hLdef
  set r := L ^ (1 / 16 : ℝ) with hr
  have hrpos : 0 < r := Real.rpow_pos_of_pos (by linarith) _
  have hrL : r ≤ L := by
    have := Real.rpow_le_rpow_of_exponent_le hL (show (1 / 16 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at this
    rw [hr]
    exact this
  have hm : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
  have hc := sum_compare δ M
  have hmr : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  have hrew1 : (∑ n ∈ Icc 1 (M + 1), Complex.exp ((δ * Real.log (n : ℝ) : ℝ) * Complex.I)) =
      ∑ n ∈ Icc 1 (M + 1), ((n : ℝ) : ℂ) ^ ((δ : ℂ) * Complex.I) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have : (0 : ℝ) < n := by
      have := (Finset.mem_Icc.mp hn).1
      exact_mod_cast (show 0 < n by omega)
    rw [cpow_eq_exp δ n this]
  have hrew2 : ((M + 1 : ℕ) : ℂ) * (Complex.exp ((δ * Real.log ((M + 1 : ℕ) : ℝ) : ℝ) * Complex.I) /
      (1 + (δ : ℂ) * Complex.I)) =
      (((M + 1 : ℕ) : ℝ) : ℂ) ^ ((δ : ℂ) * Complex.I + 1) / ((δ : ℂ) * Complex.I + 1) := by
    have h0 : (((M + 1 : ℕ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hmr.ne'
    rw [Complex.cpow_add _ _ h0, Complex.cpow_one, cpow_eq_exp δ _ hmr]
    push_cast
    ring
  rw [hrew1, hrew2]
  refine hc.trans ?_
  have hharm : (∑ k ∈ range M, (1 : ℝ) / ((k : ℝ) + 1)) ≤ 2 + L := by
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp only [Finset.range_zero, Finset.sum_empty]
      linarith
    · refine (harm_le M hM).trans ?_
      have hMX : (M : ℝ) ≤ 2 * X := by
        have : (M : ℝ) + 1 ≤ 2 * X := by exact_mod_cast hm2
        linarith
      have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
      have h1 := Real.log_le_log hMpos hMX
      rw [Real.log_mul (by norm_num) (by linarith)] at h1
      have h2 := Real.log_two_lt_d9
      linarith
  have hδL : |δ| ≤ L := hδ.trans hrL
  have hmain : 2 + |δ| * ∑ k ∈ range M, (1 : ℝ) / ((k : ℝ) + 1) ≤ 2 + L * (2 + L) := by
    have := mul_le_mul hδL hharm (by positivity) (by linarith)
    linarith
  -- L ^ 3 ≤ 216 * sqrt X
  have hLsqrt : L ≤ 6 * X ^ (1 / 6 : ℝ) := by
    have := Real.log_le_rpow_div (show (0 : ℝ) ≤ X by linarith) (show (0 : ℝ) < 1 / 6 by norm_num)
    rw [hLdef]
    linarith [show X ^ (1 / 6 : ℝ) / (1 / 6) = 6 * X ^ (1 / 6 : ℝ) by ring]
  have hY : (X ^ (1 / 6 : ℝ)) ^ 3 = Real.sqrt X := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), Real.sqrt_eq_rpow]
    norm_num
  have hsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt (by linarith)
  have hsqbig : (3000 : ℝ) ≤ Real.sqrt X := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hL3 : L ^ 3 ≤ 216 * Real.sqrt X := by
    have h0 : 0 ≤ L := by linarith
    calc
      L ^ 3 ≤ (6 * X ^ (1 / 6 : ℝ)) ^ 3 := pow_le_pow_left₀ h0 hLsqrt 3
      _ = 216 * (X ^ (1 / 6 : ℝ)) ^ 3 := by ring
      _ = _ := by rw [hY]
  have hmX : X / 2 ≤ ((M + 1 : ℕ) : ℝ) := hm1
  -- goal: 2 + L*(1+L) ≤ 1 * m * r⁻¹
  have hgoal : (2 + L * (2 + L)) * r ≤ ((M + 1 : ℕ) : ℝ) := by
    have h1 : (2 + L * (2 + L)) * r ≤ (2 + L * (2 + L)) * L :=
      mul_le_mul_of_nonneg_left hrL (by positivity)
    have hq : 1 ≤ L ^ 2 := one_le_pow₀ hL
    have hA : L ≤ L ^ 3 := by
      calc
        L = L * 1 := by ring
        _ ≤ L * L ^ 2 := mul_le_mul_of_nonneg_left hq (by linarith)
        _ = L ^ 3 := by ring
    have hB : L ^ 2 ≤ L ^ 3 := by
      calc
        L ^ 2 = L ^ 2 * 1 := by ring
        _ ≤ L ^ 2 * L := mul_le_mul_of_nonneg_left hL (by positivity)
        _ = L ^ 3 := by ring
    have h2 : (2 + L * (2 + L)) * L ≤ 5 * L ^ 3 := by
      have : (2 + L * (2 + L)) * L = 2 * L + 2 * L ^ 2 + L ^ 3 := by ring
      linarith
    have h3 : (3000 : ℝ) * Real.sqrt X ≤ Real.sqrt X * Real.sqrt X :=
      mul_le_mul_of_nonneg_right hsqbig (Real.sqrt_nonneg X)
    linarith
  refine hmain.trans ?_
  rw [one_mul, ← div_eq_mul_inv, le_div_iff₀ hrpos]
  exact hgoal

end

theorem OMA.solution : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 :=
  OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.main _root_.omaChildProof0 _root_.omaChildProof1
