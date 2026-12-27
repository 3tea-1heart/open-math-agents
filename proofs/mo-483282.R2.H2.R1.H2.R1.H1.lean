import OMAReductions.R_mo_483282_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_483282_R2_H2_R1_H2_R1_H1

open Set Filter
open OMA.S_mo_483282 (Point Coefficients partialAt christoffel)
open scoped ContDiff BigOperators Topology Matrix Classical

noncomputable section

/-! Section 1: Catalan Majorant Sequence -/

def cat : ℕ → ℝ
  | 0 => 0
  | n + 1 => 2 * (catalan n : ℝ) / (4 : ℝ) ^ (n + 1)

lemma cat_zero : cat 0 = 0 := rfl

lemma cat_nonneg (n : ℕ) : 0 ≤ cat n := by
  cases n with
  | zero => simp [cat]
  | succ n => unfold cat; positivity

lemma cat_one : cat 1 = 1 / 2 := by
  simp [cat]; norm_num

lemma cat_recur (n : ℕ) :
    2 * ((n + 2 : ℕ) : ℝ) * cat (n + 2) = (2 * (n : ℝ) + 1) * cat (n + 1) := by
  simp only [cat]
  have h1 : ((n + 2 : ℕ) : ℝ) * (catalan (n + 1) : ℝ) = (Nat.centralBinom (n + 1) : ℝ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom (n + 1)
  have h2 : ((n + 1 : ℕ) : ℝ) * (Nat.centralBinom (n + 1) : ℝ) =
      2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  have h3 : ((n + 1 : ℕ) : ℝ) * (catalan n : ℝ) = (Nat.centralBinom n : ℝ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  have h4 : ((n + 2 : ℕ) : ℝ) * (catalan (n + 1) : ℝ) =
      2 * (2 * (n : ℝ) + 1) * (catalan n : ℝ) := by
    have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hpos
    calc ((n + 1 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) * (catalan (n + 1) : ℝ))
        = ((n + 1 : ℕ) : ℝ) * (Nat.centralBinom (n + 1) : ℝ) := by rw [h1]
      _ = 2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := h2
      _ = 2 * (2 * (n : ℝ) + 1) * (((n + 1 : ℕ) : ℝ) * (catalan n : ℝ)) := by rw [h3]
      _ = ((n + 1 : ℕ) : ℝ) * (2 * (2 * (n : ℝ) + 1) * (catalan n : ℝ)) := by ring
  have hp : (4 : ℝ) ^ (n + 2) = 4 * (4 : ℝ) ^ (n + 1) := by ring
  rw [hp]
  have hpow : (4 : ℝ) ^ (n + 1) ≠ 0 := by positivity
  field_simp [hpow]
  linarith

lemma cat_le_one (n : ℕ) : cat n ≤ 1 := by
  induction n with
  | zero => simp [cat]
  | succ n ih =>
    cases n with
    | zero => rw [cat_one]; norm_num
    | succ m =>
      have hrec := cat_recur m
      have hpos : (0 : ℝ) < 2 * ((m + 2 : ℕ) : ℝ) := by positivity
      have hle : (2 * (m : ℝ) + 1) * cat (m + 1) ≤ 2 * ((m + 2 : ℕ) : ℝ) * 1 := by
        have hc : 0 ≤ cat (m + 1) := cat_nonneg _
        have h1 : 2 * (m : ℝ) + 1 ≤ 2 * ((m + 2 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith
      nlinarith

lemma cat_ge_pow (n : ℕ) (hn : 1 ≤ n) : (1 / 4 : ℝ) ^ n ≤ cat n := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [cat]
    have hc : (1 : ℝ) ≤ (catalan m : ℝ) := by
      have : 0 < catalan m := by
        have h := succ_mul_catalan_eq_centralBinom m
        have hb := Nat.centralBinom_pos m
        by_contra h0
        have hm0 : catalan m = 0 := by omega
        rw [hm0, mul_zero] at h
        omega
      exact_mod_cast this
    rw [one_div, inv_pow]
    have hpow : (0 : ℝ) < (4 : ℝ) ^ (m + 1) := by positivity
    rw [div_eq_mul_inv]
    nlinarith [inv_pos.mpr hpow]

lemma cat_conv (n : ℕ) (hn : 2 ≤ n) :
    ∑ j ∈ Finset.range (n + 1), cat j * cat (n - j) = 2 * cat n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [cat_zero, Nat.sub_self, mul_zero, zero_mul, add_zero]
  have hcat : (catalan (m + 1) : ℝ) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, (catalan ij.1 : ℝ) * (catalan ij.2 : ℝ) := by
    exact_mod_cast catalan_succ' m
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (catalan a : ℝ) * (catalan b : ℝ))] at hcat
  calc ∑ j ∈ Finset.range (m + 1), cat (j + 1) * cat (m + 2 - (j + 1))
      = ∑ j ∈ Finset.range (m + 1),
        4 * ((catalan j : ℝ) * (catalan (m - j) : ℝ)) / (4 : ℝ) ^ (m + 2) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hsub : m + 2 - (j + 1) = (m - j) + 1 := by omega
          rw [hsub]
          simp only [cat]
          have hpow : (4 : ℝ) ^ (j + 1) * (4 : ℝ) ^ (m - j + 1) = (4 : ℝ) ^ (m + 2) := by
            rw [← pow_add]; congr 1; omega
          rw [div_mul_div_comm, hpow]
          ring
    _ = 4 * (∑ j ∈ Finset.range (m + 1), (catalan j : ℝ) * (catalan (m - j) : ℝ)) / (4 : ℝ) ^ (m + 2) := by
          rw [← Finset.sum_div, ← Finset.mul_sum]
    _ = 4 * (catalan (m + 1) : ℝ) / (4 : ℝ) ^ (m + 2) := by rw [← hcat]
    _ = 2 * cat (m + 2) := by simp only [cat]; ring

def gSeq (n : ℕ) : ℝ := if n = 0 then 1 else cat n
def gDerivSeq (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ) * cat (n + 1)

lemma gSeq_nonneg (n : ℕ) : 0 ≤ gSeq n := by
  unfold gSeq; split_ifs <;> [norm_num; exact cat_nonneg n]

lemma gSeq_le_one (n : ℕ) : gSeq n ≤ 1 := by
  unfold gSeq; split_ifs <;> [norm_num; exact cat_le_one n]

lemma gDerivSeq_nonneg (n : ℕ) : 0 ≤ gDerivSeq n := by
  unfold gDerivSeq; exact mul_nonneg (Nat.cast_nonneg _) (cat_nonneg _)

lemma gSeq_le_two_gDeriv (n : ℕ) : gSeq n ≤ 2 * gDerivSeq n := by
  cases n with
  | zero => simp [gSeq, gDerivSeq, cat_one]
  | succ m =>
    simp only [gSeq, Nat.succ_ne_zero, ↓reduceIte, gDerivSeq]
    have hrec := cat_recur m
    have hc : 0 ≤ cat (m + 1) := cat_nonneg _
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith

lemma gSeq_conv_le (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), gSeq j * gSeq (n - j) ≤ 4 * gSeq n := by
  cases n with
  | zero => simp [gSeq]
  | succ m =>
    cases m with
    | zero =>
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [gSeq, cat_one]; norm_num
    | succ k =>
      have hconv := cat_conv (k + 2) (by omega)
      have hsplit : ∑ j ∈ Finset.range (k + 3), gSeq j * gSeq (k + 2 - j) =
          2 * cat (k + 2) + ∑ j ∈ Finset.range (k + 3), cat j * cat (k + 2 - j) := by
        conv_lhs => rw [Finset.sum_range_succ, Finset.sum_range_succ']
        conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [gSeq, cat_zero, Nat.sub_self, Nat.sub_zero, ↓reduceIte, Nat.succ_ne_zero,
          mul_one, one_mul, zero_mul, add_zero]
        have hmid : ∑ j ∈ Finset.range (k + 1),
            cat (j + 1) * (if k + 2 - (j + 1) = 0 then (1 : ℝ) else cat (k + 2 - (j + 1))) =
            ∑ j ∈ Finset.range (k + 1), cat (j + 1) * cat (k + 2 - (j + 1)) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjlt : j < k + 1 := Finset.mem_range.mp hj
          have hne : k + 2 - (j + 1) ≠ 0 := by omega
          simp only [hne, ↓reduceIte]
        rw [hmid]; ring
      rw [hsplit, hconv]
      simp only [gSeq, Nat.succ_ne_zero, ↓reduceIte]
      linarith

lemma gSeq_mul_gDeriv_le (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), gSeq j * gDerivSeq (n - j) ≤ 2 * gDerivSeq n := by
  cases n with
  | zero => simp [gSeq, gDerivSeq, cat_one]; norm_num
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [gSeq, ↓reduceIte, Nat.sub_zero, one_mul]
    have hsum_eq : ∑ j ∈ Finset.range (m + 1),
        (if j + 1 = 0 then (1 : ℝ) else cat (j + 1)) * gDerivSeq (m + 1 - (j + 1)) =
        gDerivSeq (m + 1) := by
      have hconv := cat_conv (m + 2) (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_succ'] at hconv
      simp only [cat_zero, Nat.sub_self, mul_zero, zero_mul, add_zero] at hconv
      have h1 : ∑ j ∈ Finset.range (m + 1), cat (j + 1) * gDerivSeq (m - j) =
          ∑ j ∈ Finset.range (m + 1), ((m + 1 - j : ℕ) : ℝ) * (cat (j + 1) * cat (m + 1 - j)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub : m - j + 1 = m + 1 - j := by omega
        simp only [gDerivSeq, hsub]; ring
      have h2 : ∑ j ∈ Finset.range (m + 1), ((j + 1 : ℕ) : ℝ) * (cat (j + 1) * cat (m + 1 - j)) =
          ∑ j ∈ Finset.range (m + 1), ((m + 1 - j : ℕ) : ℝ) * (cat (j + 1) * cat (m + 1 - j)) := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have ha : m + 1 - 1 - j + 1 = m + 1 - j := by omega
        have hb : m + 1 - (m + 1 - 1 - j) = j + 1 := by omega
        rw [ha, hb]; ring
      have h3 : 2 * ∑ j ∈ Finset.range (m + 1), cat (j + 1) * gDerivSeq (m - j) =
          ((m + 2 : ℕ) : ℝ) * ∑ j ∈ Finset.range (m + 1), cat (j + 1) * cat (m + 1 - j) := by
        rw [h1, two_mul]
        nth_rw 1 [← h2]
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hadd : ((j + 1 : ℕ) : ℝ) + ((m + 1 - j : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := by
          exact_mod_cast (show (j + 1) + (m + 1 - j) = m + 2 by omega)
        rw [← add_mul, hadd]
      have hsub_eq : ∀ j ∈ Finset.range (m + 1),
          (if j + 1 = 0 then (1 : ℝ) else cat (j + 1)) * gDerivSeq (m + 1 - (j + 1)) =
          cat (j + 1) * gDerivSeq (m - j) := by
        intro j _; simp
      rw [Finset.sum_congr rfl hsub_eq]
      have hconv' : ∑ j ∈ Finset.range (m + 1), cat (j + 1) * cat (m + 1 - j) = 2 * cat (m + 2) := by
        rw [← hconv]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 2; omega
      rw [hconv'] at h3
      simp only [gDerivSeq] at *
      linarith
    rw [hsum_eq]; linarith

/-! Section 2: Multivariate Formal Power Series and Majorants -/

abbrev MultiIdx (d : ℕ) := Fin d → ℕ
abbrev FPS (d : ℕ) := MultiIdx d → ℝ

def totalDeg {d : ℕ} (γ : MultiIdx d) : ℕ := ∑ i, γ i

def degSet (d n : ℕ) : Finset (MultiIdx d) :=
  (Fintype.piFinset fun _ : Fin d => Finset.range (n + 1)).filter (fun γ => totalDeg γ = n)

lemma mem_degSet {d n : ℕ} {γ : MultiIdx d} : γ ∈ degSet d n ↔ totalDeg γ = n := by
  simp only [degSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
  intro h i
  have hle : γ i ≤ totalDeg γ := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

def fpsOne {d : ℕ} : FPS d := fun γ => if γ = 0 then 1 else 0

def fpsMul {d : ℕ} (f g : FPS d) : FPS d :=
  fun γ => ∑ γ₁ ∈ Finset.Iic γ, f γ₁ * g (γ - γ₁)

def fpsDeriv {d : ℕ} (i : Fin d) (f : FPS d) : FPS d :=
  fun γ => ((γ i + 1 : ℕ) : ℝ) * f (Function.update γ i (γ i + 1))

def MajorizesLe {d : ℕ} (P : MultiIdx d → Prop) (F f : FPS d) : Prop :=
  ∀ γ, P γ → |f γ| ≤ F γ

lemma MajorizesLe.nonneg {d : ℕ} {P : MultiIdx d → Prop} {F f : FPS d}
    (h : MajorizesLe P F f) {γ} (hγ : P γ) : 0 ≤ F γ :=
  (abs_nonneg _).trans (h γ hγ)

lemma MajorizesLe.le {d : ℕ} {P : MultiIdx d → Prop} {F G f : FPS d}
    (h : MajorizesLe P F f) (hFG : ∀ γ, P γ → F γ ≤ G γ) : MajorizesLe P G f :=
  fun γ hγ => (h γ hγ).trans (hFG γ hγ)

lemma MajorizesLe.add {d : ℕ} {P : MultiIdx d → Prop} {F G f g : FPS d}
    (hf : MajorizesLe P F f) (hg : MajorizesLe P G g) :
    MajorizesLe P (F + G) (f + g) := fun γ hγ =>
  (abs_add_le _ _).trans (add_le_add (hf γ hγ) (hg γ hγ))

lemma MajorizesLe.sub {d : ℕ} {P : MultiIdx d → Prop} {F G f g : FPS d}
    (hf : MajorizesLe P F f) (hg : MajorizesLe P G g) :
    MajorizesLe P (F + G) (f - g) := fun γ hγ =>
  (abs_sub _ _).trans (add_le_add (hf γ hγ) (hg γ hγ))

lemma MajorizesLe.neg {d : ℕ} {P : MultiIdx d → Prop} {F f : FPS d}
    (hf : MajorizesLe P F f) : MajorizesLe P F (-f) := fun γ hγ => by
  simpa using hf γ hγ

lemma MajorizesLe.smul {d : ℕ} {P : MultiIdx d → Prop} {F f : FPS d} (c : ℝ)
    (hf : MajorizesLe P F f) : MajorizesLe P (|c| • F) (c • f) := fun γ hγ => by
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hf γ hγ) (abs_nonneg c)

lemma MajorizesLe.sum {d : ℕ} {ι : Type*} {s : Finset ι} {P : MultiIdx d → Prop}
    {F f : ι → FPS d} (h : ∀ a ∈ s, MajorizesLe P (F a) (f a)) :
    MajorizesLe P (∑ a ∈ s, F a) (∑ a ∈ s, f a) := fun γ hγ => by
  simp only [Finset.sum_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => h a ha γ hγ)

lemma MajorizesLe.mul {d : ℕ} {P : MultiIdx d → Prop}
    (hdown : ∀ γ γ₁, P γ → γ₁ ≤ γ → P γ₁ ∧ P (γ - γ₁))
    {F G f g : FPS d} (hf : MajorizesLe P F f) (hg : MajorizesLe P G g) :
    MajorizesLe P (fpsMul F G) (fpsMul f g) := fun γ hγ => by
  unfold fpsMul
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ₁ hγ₁ => ?_)
  have hle : γ₁ ≤ γ := Finset.mem_Iic.mp hγ₁
  have ⟨h1, h2⟩ := hdown γ γ₁ hγ hle
  rw [abs_mul]
  exact mul_le_mul (hf γ₁ h1) (hg (γ - γ₁) h2) (abs_nonneg _) (hf.nonneg h1)

lemma MajorizesLe.deriv {d : ℕ} {P : MultiIdx d → Prop} {i : Fin d}
    (hstep : ∀ γ, P γ → P (Function.update γ i (γ i + 1)))
    {F f : FPS d} (hf : MajorizesLe P F f) :
    MajorizesLe P (fpsDeriv i F) (fpsDeriv i f) := fun γ hγ => by
  unfold fpsDeriv
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hf _ (hstep γ hγ)) (Nat.cast_nonneg _)

/-! 1D to Multivariate Majorant Lift -/

def multCoeff {d : ℕ} (γ : MultiIdx d) : ℝ :=
  ((totalDeg γ).factorial : ℝ) / (∏ i : Fin d, ((γ i).factorial : ℝ))

def liftFPS {d : ℕ} (w : Fin d → ℝ) (a : ℕ → ℝ) : FPS d :=
  fun γ => a (totalDeg γ) * multCoeff γ * (∏ i : Fin d, (w i) ^ (γ i))

lemma multCoeff_pos {d : ℕ} (γ : MultiIdx d) : 0 < multCoeff γ := by
  unfold multCoeff
  apply div_pos
  · exact_mod_cast Nat.factorial_pos _
  · apply Finset.prod_pos; intro i _; exact_mod_cast Nat.factorial_pos _

lemma prod_factorial_le_factorial_sum_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∏ i ∈ s, (f i).factorial ≤ (∑ i ∈ s, f i).factorial := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hmul : (f a).factorial * (∑ i ∈ s, f i).factorial ≤ (f a + ∑ i ∈ s, f i).factorial := by
      have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (f a) (∑ i ∈ s, f i))
      rw [Nat.add_sub_cancel_left] at hch
      have hpos : 1 ≤ (f a + ∑ i ∈ s, f i).choose (f a) :=
        Nat.choose_pos (Nat.le_add_right _ _)
      calc (f a).factorial * (∑ i ∈ s, f i).factorial
          = 1 * (f a).factorial * (∑ i ∈ s, f i).factorial := by ring
        _ ≤ (f a + ∑ i ∈ s, f i).choose (f a) * (f a).factorial * (∑ i ∈ s, f i).factorial := by
            gcongr
        _ = (f a + ∑ i ∈ s, f i).factorial := hch
    exact (Nat.mul_le_mul_left _ ih).trans hmul

lemma multCoeff_ge_one {d : ℕ} (γ : MultiIdx d) : 1 ≤ multCoeff γ := by
  unfold multCoeff
  have hpos : (0 : ℝ) < ∏ i : Fin d, ((γ i).factorial : ℝ) := by
    apply Finset.prod_pos; intro i _; exact_mod_cast Nat.factorial_pos _
  rw [one_le_div hpos]
  exact_mod_cast prod_factorial_le_factorial_sum_nat Finset.univ γ

lemma liftFPS_nonneg {d : ℕ} {w : Fin d → ℝ} {a : ℕ → ℝ}
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ n, 0 ≤ a n) (γ : MultiIdx d) :
    0 ≤ liftFPS w a γ := by
  unfold liftFPS
  apply mul_nonneg (mul_nonneg (ha _) (multCoeff_pos γ).le)
  exact Finset.prod_nonneg fun i _ => pow_nonneg (hw i) _

lemma liftFPS_mono {d : ℕ} {w : Fin d → ℝ} {a b : ℕ → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hab : ∀ n, a n ≤ b n) (γ : MultiIdx d) :
    liftFPS w a γ ≤ liftFPS w b γ := by
  unfold liftFPS
  have h1 : 0 ≤ multCoeff γ * (∏ i : Fin d, (w i) ^ (γ i)) :=
    mul_nonneg (multCoeff_pos γ).le (Finset.prod_nonneg fun i _ => pow_nonneg (hw i) _)
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right (hab _) h1

lemma liftFPS_smul {d : ℕ} (w : Fin d → ℝ) (c : ℝ) (a : ℕ → ℝ) :
    c • liftFPS w a = liftFPS w (fun n => c * a n) := by
  ext γ; simp [liftFPS, mul_assoc]

lemma totalDeg_update {d : ℕ} (γ : MultiIdx d) (i : Fin d) (v : ℕ) :
    totalDeg (Function.update γ i v) + γ i = totalDeg γ + v := by
  unfold totalDeg
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ γ (Finset.mem_univ i)]
  simp only [Function.update_self]
  have hsum : ∑ j ∈ Finset.univ.erase i, Function.update γ i v j =
      ∑ j ∈ Finset.univ.erase i, γ j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    exact Function.update_of_ne (Finset.ne_of_mem_erase hj) v γ
  rw [hsum]; omega

lemma liftFPS_deriv {d : ℕ} (w : Fin d → ℝ) (a : ℕ → ℝ) (i : Fin d) :
    fpsDeriv i (liftFPS w a) = liftFPS w (fun n => w i * ((n + 1 : ℕ) : ℝ) * a (n + 1)) := by
  ext γ
  unfold fpsDeriv liftFPS multCoeff
  have hdeg : totalDeg (Function.update γ i (γ i + 1)) = totalDeg γ + 1 := by
    have := totalDeg_update γ i (γ i + 1); omega
  rw [hdeg]
  have hfac_prod : (∏ j : Fin d, ((Function.update γ i (γ i + 1) j).factorial : ℝ)) =
      ((γ i + 1 : ℕ) : ℝ) * (∏ j : Fin d, ((γ j).factorial : ℝ)) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ (fun j => ((γ j).factorial : ℝ)) (Finset.mem_univ i)]
    simp only [Function.update_self, Nat.factorial_succ, Nat.cast_mul]
    have hrest : ∏ j ∈ Finset.univ.erase i, ((Function.update γ i (γ i + 1) j).factorial : ℝ) =
        ∏ j ∈ Finset.univ.erase i, ((γ j).factorial : ℝ) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest]; ring
  have hpow_prod : (∏ j : Fin d, (w j) ^ (Function.update γ i (γ i + 1) j)) =
      w i * (∏ j : Fin d, (w j) ^ (γ j)) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ (fun j => (w j) ^ (γ j)) (Finset.mem_univ i)]
    simp only [Function.update_self, pow_succ']
    have hrest : ∏ j ∈ Finset.univ.erase i, (w j) ^ (Function.update γ i (γ i + 1) j) =
        ∏ j ∈ Finset.univ.erase i, (w j) ^ (γ j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest]; ring
  rw [hfac_prod, hpow_prod, Nat.factorial_succ, Nat.cast_mul]
  have hne1 : ((γ i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne2 : (∏ j : Fin d, ((γ j).factorial : ℝ)) ≠ 0 := by
    apply ne_of_gt; apply Finset.prod_pos; intro j _; exact_mod_cast Nat.factorial_pos _
  field_simp [hne1, hne2]

/-! Multivariate Vandermonde identity -/
lemma sum_choose_multi {d : ℕ} (γ : MultiIdx d) (k : ℕ) :
    ∑ γ₁ ∈ (Finset.Iic γ).filter (fun γ₁ => totalDeg γ₁ = k),
      (∏ i : Fin d, (γ i).choose (γ₁ i)) = (totalDeg γ).choose k := by
  induction d generalizing k with
  | zero =>
    have hγ : γ = 0 := Subsingleton.elim _ _
    subst hγ
    have hIic : Finset.Iic (0 : MultiIdx 0) = {0} := by
      ext x; simp [Subsingleton.elim x 0]
    rw [hIic]
    simp only [totalDeg, Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty]
    by_cases hk : k = 0
    · subst hk; simp
    · simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk), Ne.symm hk]
  | succ d ih =>
    -- Split off the last coordinate
    have hdeg_eq : totalDeg γ = totalDeg (Fin.init γ) + γ (Fin.last d) := by
      unfold totalDeg; rw [Fin.sum_univ_castSucc]; rfl
    rw [hdeg_eq, Nat.add_choose_eq]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => (totalDeg (Fin.init γ)).choose a * (γ (Fin.last d)).choose b)]
    -- Rewrite each term using ih
    have hstep : ∑ a ∈ Finset.range (k + 1),
        (totalDeg (Fin.init γ)).choose a * (γ (Fin.last d)).choose (k - a) =
        ∑ a ∈ Finset.range (k + 1),
          ∑ γ₁ ∈ (Finset.Iic (Fin.init γ)).filter (fun x => totalDeg x = a),
            (∏ i : Fin d, (Fin.init γ i).choose (γ₁ i)) * (γ (Fin.last d)).choose (k - a) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← ih (Fin.init γ) a, Finset.sum_mul]
    rw [hstep]
    -- Now match with the LHS by splitting γ₁ into (Fin.init γ₁, γ₁ (Fin.last d))
    symm
    have hfilt : ∑ a ∈ Finset.range (k + 1),
        ∑ γ₁ ∈ (Finset.Iic (Fin.init γ)).filter (fun x => totalDeg x = a),
          (∏ i : Fin d, (Fin.init γ i).choose (γ₁ i)) * (γ (Fin.last d)).choose (k - a) =
        ∑ a ∈ Finset.range (k + 1),
          ∑ γ₁ ∈ ((Finset.Iic (Fin.init γ)).filter (fun x => totalDeg x = a)).filter
              (fun _ => k - a ≤ γ (Fin.last d)),
            (∏ i : Fin d, (Fin.init γ i).choose (γ₁ i)) * (γ (Fin.last d)).choose (k - a) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with h
      · rfl
      · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le h)]
    rw [hfilt]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => Fin.snoc p.2 (k - p.1)) ?_ ?_ ?_ ?_
    · intro ⟨a, x⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_Iic] at hp ⊢
      refine ⟨fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [hp.2.2]
        · simpa [Fin.init] using (hp.2.1.1 j)
      · unfold totalDeg
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have : ∑ i : Fin d, x i = a := hp.2.1.2
        omega
    · intro ⟨a₁, x₁⟩ hp₁ ⟨a₂, x₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_Iic] at hp₁ hp₂
      have hx : x₁ = x₂ := by
        ext j
        have := congrFun heq j.castSucc
        simpa using this
      subst hx
      have ha : a₁ = a₂ := by rw [← hp₁.2.1.2, hp₂.2.1.2]
      subst ha; rfl
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_Iic] at hy
      have hdeg_y : totalDeg (Fin.init y) + y (Fin.last d) = k := by
        have : totalDeg y = totalDeg (Fin.init y) + y (Fin.last d) := by
          unfold totalDeg; rw [Fin.sum_univ_castSucc]; rfl
        omega
      have hlast : y (Fin.last d) ≤ γ (Fin.last d) := hy.1 (Fin.last d)
      refine ⟨⟨totalDeg (Fin.init y), Fin.init y⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_Iic]
        refine ⟨by omega, ⟨⟨fun j => hy.1 j.castSucc, trivial⟩, by omega⟩⟩
      · ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp; omega
        · simp [Fin.init]
    · intro ⟨a, x⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_Iic] at hp
      rw [Fin.prod_univ_castSucc]
      simp [Fin.init]

lemma liftFPS_mul {d : ℕ} (w : Fin d → ℝ) (a b : ℕ → ℝ) :
    fpsMul (liftFPS w a) (liftFPS w b) =
      liftFPS w (fun n => ∑ j ∈ Finset.range (n + 1), a j * b (n - j)) := by
  ext γ
  unfold fpsMul liftFPS
  -- Group γ₁ ∈ Iic γ by j = totalDeg γ₁ ∈ range (totalDeg γ + 1)
  have hgroup : ∑ γ₁ ∈ Finset.Iic γ,
      a (totalDeg γ₁) * multCoeff γ₁ * (∏ i, (w i) ^ (γ₁ i)) *
      (b (totalDeg (γ - γ₁)) * multCoeff (γ - γ₁) * (∏ i, (w i) ^ ((γ - γ₁) i))) =
      ∑ j ∈ Finset.range (totalDeg γ + 1),
        ∑ γ₁ ∈ (Finset.Iic γ).filter (fun x => totalDeg x = j),
          a j * b (totalDeg γ - j) * (multCoeff γ₁ * multCoeff (γ - γ₁)) *
          (∏ i, (w i) ^ (γ i)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := totalDeg) (t := Finset.range (totalDeg γ + 1))]
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun γ₁ hγ₁ => ?_
      simp only [Finset.mem_filter, Finset.mem_Iic] at hγ₁
      have hdeg_sub : totalDeg (γ - γ₁) = totalDeg γ - j := by
        have hadd : totalDeg γ₁ + totalDeg (γ - γ₁) = totalDeg γ := by
          unfold totalDeg
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Pi.sub_apply]
          exact Nat.add_sub_of_le (hγ₁.1 i)
        omega
      have hprod : (∏ i : Fin d, (w i) ^ (γ₁ i)) * (∏ i : Fin d, (w i) ^ ((γ - γ₁) i)) =
          ∏ i : Fin d, (w i) ^ (γ i) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_add]; simp only [Pi.sub_apply, Nat.add_sub_of_le (hγ₁.1 i)]
      rw [hγ₁.2, hdeg_sub]
      calc a j * multCoeff γ₁ * (∏ i, w i ^ γ₁ i) *
            (b (totalDeg γ - j) * multCoeff (γ - γ₁) * (∏ i, w i ^ (γ - γ₁) i))
          = a j * b (totalDeg γ - j) * (multCoeff γ₁ * multCoeff (γ - γ₁)) *
            ((∏ i, w i ^ γ₁ i) * (∏ i, w i ^ (γ - γ₁) i)) := by ring
        _ = _ := by rw [hprod]
    · intro γ₁ hγ₁
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact Finset.sum_le_sum fun i _ => (Finset.mem_Iic.mp hγ₁) i
  rw [hgroup]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : j ≤ totalDeg γ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  congr 1
  congr 1
  -- Show ∑_{γ₁ ≤ γ, |γ₁| = j} multCoeff γ₁ * multCoeff (γ - γ₁) = multCoeff γ
  have hvand : (∑ γ₁ ∈ (Finset.Iic γ).filter (fun x => totalDeg x = j),
      (∏ i : Fin d, ((γ i).choose (γ₁ i) : ℝ))) = ((totalDeg γ).choose j : ℝ) := by
    exact_mod_cast sum_choose_multi γ j
  have hterm : ∀ γ₁ ∈ (Finset.Iic γ).filter (fun x => totalDeg x = j),
      multCoeff γ₁ * multCoeff (γ - γ₁) =
        ((j.factorial : ℝ) * ((totalDeg γ - j).factorial : ℝ) / (∏ i, ((γ i).factorial : ℝ))) *
        (∏ i : Fin d, ((γ i).choose (γ₁ i) : ℝ)) := by
    intro γ₁ hγ₁
    simp only [Finset.mem_filter, Finset.mem_Iic] at hγ₁
    have hdeg_sub : totalDeg (γ - γ₁) = totalDeg γ - j := by
      have hadd : totalDeg γ₁ + totalDeg (γ - γ₁) = totalDeg γ := by
        unfold totalDeg; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Nat.add_sub_of_le (hγ₁.1 i)
      omega
    unfold multCoeff
    rw [hγ₁.2, hdeg_sub]
    have hchoose : (∏ i : Fin d, ((γ i).choose (γ₁ i) : ℝ)) *
        ((∏ i : Fin d, ((γ₁ i).factorial : ℝ)) * (∏ i : Fin d, (((γ - γ₁) i).factorial : ℝ))) =
        ∏ i : Fin d, ((γ i).factorial : ℝ) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply]
      have hc := Nat.choose_mul_factorial_mul_factorial (hγ₁.1 i)
      have hc' : ((γ i).choose (γ₁ i) : ℝ) * (((γ₁ i).factorial : ℝ) * (((γ i - γ₁ i).factorial : ℝ))) =
          ((γ i).factorial : ℝ) := by
        have : ((γ i).choose (γ₁ i) * (γ₁ i).factorial * (γ i - γ₁ i).factorial : ℕ) = (γ i).factorial := hc
        have hcast : (((γ i).choose (γ₁ i) * (γ₁ i).factorial * (γ i - γ₁ i).factorial : ℕ) : ℝ) =
            ((γ i).factorial : ℝ) := by exact_mod_cast this
        push_cast at hcast; linarith
      exact hc'
    have hne1 : (∏ i : Fin d, ((γ₁ i).factorial : ℝ)) ≠ 0 := by
      apply ne_of_gt; apply Finset.prod_pos; intro i _; exact_mod_cast Nat.factorial_pos _
    have hne2 : (∏ i : Fin d, (((γ - γ₁) i).factorial : ℝ)) ≠ 0 := by
      apply ne_of_gt; apply Finset.prod_pos; intro i _; exact_mod_cast Nat.factorial_pos _
    have hne3 : (∏ i : Fin d, ((γ i).factorial : ℝ)) ≠ 0 := by
      apply ne_of_gt; apply Finset.prod_pos; intro i _; exact_mod_cast Nat.factorial_pos _
    field_simp [hne1, hne2, hne3]
    rw [← hchoose]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hvand]
  unfold multCoeff
  have hch : ((totalDeg γ).choose j : ℝ) * ((j.factorial : ℝ) * ((totalDeg γ - j).factorial : ℝ)) =
      ((totalDeg γ).factorial : ℝ) := by
    have hc := Nat.choose_mul_factorial_mul_factorial hjle
    have hcast : (((totalDeg γ).choose j * j.factorial * (totalDeg γ - j).factorial : ℕ) : ℝ) =
        ((totalDeg γ).factorial : ℝ) := by exact_mod_cast hc
    push_cast at hcast; linarith
  have hne : (∏ i : Fin d, ((γ i).factorial : ℝ)) ≠ 0 := by
    apply ne_of_gt; apply Finset.prod_pos; intro i _; exact_mod_cast Nat.factorial_pos _
  field_simp [hne]
  linarith

lemma sum_degSet_liftFPS {d : ℕ} (w : Fin d → ℝ) (a : ℕ → ℝ) (n : ℕ) :
    ∑ γ ∈ degSet d n, liftFPS w a γ = a n * (∑ i : Fin d, w i) ^ n := by
  have hfactor : ∑ γ ∈ degSet d n, liftFPS w a γ =
      a n * ∑ γ ∈ degSet d n, multCoeff γ * (∏ i : Fin d, (w i) ^ (γ i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    simp only [liftFPS, mem_degSet.mp hγ, mul_assoc]
  rw [hfactor]; congr 1
  clear hfactor
  induction d generalizing n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    cases n with
    | zero =>
      have hdeg : degSet 0 0 = {0} := by
        ext γ; simp [mem_degSet, totalDeg, Subsingleton.elim γ 0]
      rw [hdeg]; simp [multCoeff, totalDeg]
    | succ m =>
      have hdeg : degSet 0 (m + 1) = ∅ := by
        ext γ; simp [mem_degSet, totalDeg]
      rw [hdeg]; simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc, add_pow]
    have hrhs : ∑ m ∈ Finset.range (n + 1),
        (∑ i : Fin d, w i.castSucc) ^ m * (w (Fin.last d)) ^ (n - m) * (n.choose m : ℝ) =
        ∑ m ∈ Finset.range (n + 1),
          ∑ x ∈ degSet d m,
            multCoeff x * (∏ i : Fin d, (w i.castSucc) ^ (x i)) *
            ((w (Fin.last d)) ^ (n - m) * (n.choose m : ℝ)) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← ih (fun i => w i.castSucc) m, mul_assoc, Finset.sum_mul]
    rw [hrhs, Finset.sum_sigma']
    symm
    refine Finset.sum_bij (fun p _ => Fin.snoc p.2 (n - p.1)) ?_ ?_ ?_ ?_
    · intro ⟨m, x⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range, mem_degSet] at hp ⊢
      unfold totalDeg; rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have : ∑ i : Fin d, x i = m := hp.2
      omega
    · intro ⟨m₁, x₁⟩ hp₁ ⟨m₂, x₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_range, mem_degSet] at hp₁ hp₂
      have hx : x₁ = x₂ := by ext j; simpa using congrFun heq j.castSucc
      subst hx
      have hm : m₁ = m₂ := by rw [← hp₁.2, hp₂.2]
      subst hm; rfl
    · intro y hy
      rw [mem_degSet] at hy
      have hdy : totalDeg (Fin.init y) + y (Fin.last d) = n := by
        have : totalDeg y = totalDeg (Fin.init y) + y (Fin.last d) := by
          unfold totalDeg; rw [Fin.sum_univ_castSucc]; rfl
        omega
      refine ⟨⟨totalDeg (Fin.init y), Fin.init y⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range, mem_degSet]
        exact ⟨by omega, trivial⟩
      · ext i; refine Fin.lastCases ?_ (fun j => ?_) i
        · simp; omega
        · simp [Fin.init]
    · intro ⟨m, x⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range, mem_degSet] at hp
      have hmle : m ≤ n := Nat.lt_succ_iff.mp hp.1
      have hdeg_s : totalDeg (Fin.snoc x (n - m)) = n := by
        unfold totalDeg; rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have : ∑ i : Fin d, x i = m := hp.2
        omega
      unfold multCoeff
      rw [hdeg_s, hp.2, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have hch : (n.choose m : ℝ) * ((m.factorial : ℝ) * ((n - m).factorial : ℝ)) =
          (n.factorial : ℝ) := by
        have hc := Nat.choose_mul_factorial_mul_factorial hmle
        have hcast : ((n.choose m * m.factorial * (n - m).factorial : ℕ) : ℝ) = (n.factorial : ℝ) := by
          exact_mod_cast hc
        push_cast at hcast; linarith
      have hne1 : (∏ i : Fin d, ((x i).factorial : ℝ)) ≠ 0 := by
        apply ne_of_gt; apply Finset.prod_pos; intro i _; exact_mod_cast Nat.factorial_pos _
      have hne2 : ((n - m).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      field_simp [hne1, hne2]
      rw [← hch]; ring

/-! Section 3: Evaluating FPS, Analyticity, Multiplication, and Partial Derivatives -/

def HasGeoBound {d : ℕ} (f : FPS d) (C R : ℝ) : Prop :=
  0 ≤ C ∧ 0 < R ∧ ∀ n : ℕ, ∑ γ ∈ degSet d n, |f γ| ≤ C * R ^ n

lemma HasGeoBound.mono_R {d : ℕ} {f : FPS d} {C R R' : ℝ}
    (h : HasGeoBound f C R) (hRR' : R ≤ R') : HasGeoBound f C R' := by
  refine ⟨h.1, h.2.1.trans_le hRR', fun n => (h.2.2 n).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.2.1.le hRR' n) h.1

lemma HasGeoBound.of_majorizes_liftFPS {d : ℕ} {w : Fin d → ℝ} {M : ℝ} {f : FPS d}
    (hM : 0 ≤ M) (hWpos : 0 < ∑ i, w i)
    (hmaj : MajorizesLe (fun _ => True) (liftFPS w (fun n => M * gSeq n)) f) :
    HasGeoBound f M (∑ i, w i) := by
  refine ⟨hM, hWpos, fun n => ?_⟩
  calc ∑ γ ∈ degSet d n, |f γ|
      ≤ ∑ γ ∈ degSet d n, liftFPS w (fun k => M * gSeq k) γ :=
        Finset.sum_le_sum fun γ _ => hmaj γ trivial
    _ = (M * gSeq n) * (∑ i, w i) ^ n := sum_degSet_liftFPS w _ n
    _ ≤ M * (∑ i, w i) ^ n := by
        have h1 : M * gSeq n ≤ M * 1 := mul_le_mul_of_nonneg_left (gSeq_le_one n) hM
        rw [mul_one] at h1
        exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hWpos.le n)

lemma HasGeoBound.add {d : ℕ} {f g : FPS d} {C₁ C₂ R : ℝ}
    (hf : HasGeoBound f C₁ R) (hg : HasGeoBound g C₂ R) :
    HasGeoBound (f + g) (C₁ + C₂) R := by
  refine ⟨add_nonneg hf.1 hg.1, hf.2.1, fun n => ?_⟩
  calc ∑ γ ∈ degSet d n, |(f + g) γ|
      ≤ ∑ γ ∈ degSet d n, (|f γ| + |g γ|) := Finset.sum_le_sum fun γ _ => abs_add_le _ _
    _ = (∑ γ ∈ degSet d n, |f γ|) + (∑ γ ∈ degSet d n, |g γ|) := Finset.sum_add_distrib
    _ ≤ C₁ * R ^ n + C₂ * R ^ n := add_le_add (hf.2.2 n) (hg.2.2 n)
    _ = (C₁ + C₂) * R ^ n := by ring

lemma HasGeoBound.smul {d : ℕ} {f : FPS d} {C R : ℝ} (c : ℝ)
    (hf : HasGeoBound f C R) : HasGeoBound (c • f) (|c| * C) R := by
  refine ⟨mul_nonneg (abs_nonneg c) hf.1, hf.2.1, fun n => ?_⟩
  calc ∑ γ ∈ degSet d n, |(c • f) γ|
      = |c| * ∑ γ ∈ degSet d n, |f γ| := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun γ _ => by simp [abs_mul]
    _ ≤ |c| * (C * R ^ n) := mul_le_mul_of_nonneg_left (hf.2.2 n) (abs_nonneg c)
    _ = (|c| * C) * R ^ n := by ring

lemma HasGeoBound.deriv {d : ℕ} {f : FPS d} {C R : ℝ} (α : Fin d)
    (hf : HasGeoBound f C R) : HasGeoBound (fpsDeriv α f) (2 * C * R) (2 * R) := by
  refine ⟨by positivity [hf.1, hf.2.1.le], by linarith [hf.2.1], fun n => ?_⟩
  have h1 : ∑ γ ∈ degSet d n, |fpsDeriv α f γ| ≤
      ((n + 1 : ℕ) : ℝ) * ∑ γ ∈ degSet d (n + 1), |f γ| := by
    have hmap : ∑ γ ∈ degSet d n, |fpsDeriv α f γ| ≤
        ∑ γ ∈ degSet d n, ((n + 1 : ℕ) : ℝ) * |f (Function.update γ α (γ α + 1))| := by
      refine Finset.sum_le_sum fun γ hγ => ?_
      unfold fpsDeriv
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hle : γ α ≤ n := by
        have := Finset.single_le_sum (fun i _ => Nat.zero_le (γ i)) (Finset.mem_univ α)
        rw [← totalDeg, mem_degSet.mp hγ] at this; exact this
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hle) (abs_nonneg _)
    refine hmap.trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hinj : Set.InjOn (fun γ : MultiIdx d => Function.update γ α (γ α + 1)) (degSet d n) := by
      intro γ₁ _ γ₂ _ heq
      ext i
      by_cases hi : i = α
      · subst hi
        have := congrFun heq i; simp at this; omega
      · have := congrFun heq i; simpa [Function.update_of_ne hi] using this
    have himg : (degSet d n).image (fun γ : MultiIdx d => Function.update γ α (γ α + 1)) ⊆ degSet d (n + 1) := by
      intro γ' hγ'
      rcases Finset.mem_image.mp hγ' with ⟨γ, hγ, rfl⟩
      rw [mem_degSet] at hγ ⊢
      have := totalDeg_update γ α (γ α + 1); omega
    calc ∑ γ ∈ degSet d n, |f (Function.update γ α (γ α + 1))|
        = ∑ γ' ∈ (degSet d n).image (fun γ => Function.update γ α (γ α + 1)), |f γ'| :=
          (Finset.sum_image (f := fun γ' => |f γ'|) (fun x hx y hy h => hinj hx hy h)).symm
      _ ≤ ∑ γ' ∈ degSet d (n + 1), |f γ'| :=
          Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => abs_nonneg _)
  have hpow : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n + 1)).le
  calc ∑ γ ∈ degSet d n, |fpsDeriv α f γ|
      ≤ ((n + 1 : ℕ) : ℝ) * (C * R ^ (n + 1)) := h1.trans (mul_le_mul_of_nonneg_left (hf.2.2 (n + 1)) (Nat.cast_nonneg _))
    _ ≤ (2 : ℝ) ^ (n + 1) * (C * R ^ (n + 1)) := mul_le_mul_of_nonneg_right hpow (by positivity [hf.1, hf.2.1.le])
    _ = (2 * C * R) * (2 * R) ^ n := by ring

def homog {d : ℕ} (f : FPS d) (n : ℕ) (x : Fin d → ℝ) : ℝ :=
  ∑ γ ∈ degSet d n, f γ * ∏ i : Fin d, (x i) ^ (γ i)

noncomputable def fpsEval {d : ℕ} (f : FPS d) (x : Fin d → ℝ) : ℝ :=
  ∑' n, homog f n x

lemma abs_prod_pow_le {d : ℕ} (γ : MultiIdx d) (x : Fin d → ℝ) :
    |∏ i : Fin d, (x i) ^ (γ i)| ≤ ‖x‖ ^ (totalDeg γ) := by
  rw [Finset.abs_prod]
  calc ∏ i : Fin d, |(x i) ^ (γ i)|
      = ∏ i : Fin d, |x i| ^ (γ i) := Finset.prod_congr rfl fun i _ => abs_pow _ _
    _ ≤ ∏ i : Fin d, ‖x‖ ^ (γ i) :=
        Finset.prod_le_prod (fun i _ => pow_nonneg (abs_nonneg _) _)
          (fun i _ => pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm x i) _)
    _ = ‖x‖ ^ (totalDeg γ) := by rw [Finset.prod_pow_eq_pow_sum]; rfl

lemma abs_homog_le {d : ℕ} {f : FPS d} {C R : ℝ} (hf : HasGeoBound f C R) (n : ℕ) (x : Fin d → ℝ) :
    |homog f n x| ≤ C * (R * ‖x‖) ^ n := by
  unfold homog
  calc |∑ γ ∈ degSet d n, f γ * ∏ i : Fin d, (x i) ^ (γ i)|
      ≤ ∑ γ ∈ degSet d n, |f γ * ∏ i : Fin d, (x i) ^ (γ i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ γ ∈ degSet d n, |f γ| * ‖x‖ ^ n := by
        refine Finset.sum_le_sum fun γ hγ => ?_
        rw [abs_mul, ← mem_degSet.mp hγ]
        exact mul_le_mul_of_nonneg_left (abs_prod_pow_le γ x) (abs_nonneg _)
    _ = (∑ γ ∈ degSet d n, |f γ|) * ‖x‖ ^ n := (Finset.sum_mul _ _ _).symm
    _ ≤ (C * R ^ n) * ‖x‖ ^ n := mul_le_mul_of_nonneg_right (hf.2.2 n) (pow_nonneg (norm_nonneg x) n)
    _ = C * (R * ‖x‖) ^ n := by rw [mul_pow]; ring

lemma summable_norm_homog {d : ℕ} {f : FPS d} {C R : ℝ}
    (hf : HasGeoBound f C R) {x : Fin d → ℝ} (hx : ‖x‖ < 1 / R) :
    Summable (fun n => ‖homog f n x‖) := by
  have hr : R * ‖x‖ < 1 := by
    have := mul_lt_mul_of_pos_left hx hf.2.1
    rwa [mul_one_div_cancel hf.2.1.ne'] at this
  have hgeo : Summable (fun n => C * (R * ‖x‖) ^ n) :=
    (summable_geometric_of_lt_one (mul_nonneg hf.2.1.le (norm_nonneg x)) hr).mul_left C
  exact hgeo.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => abs_homog_le hf n x)

/-! Analyticity of `fpsEval` via `FormalMultilinearSeries` -/

def multiIdxList {d : ℕ} (γ : MultiIdx d) : List (Fin d) :=
  (List.finRange d).flatMap (fun i => List.replicate (γ i) i)

lemma length_multiIdxList {d : ℕ} (γ : MultiIdx d) :
    (multiIdxList γ).length = totalDeg γ := by
  unfold multiIdxList totalDeg
  rw [List.length_flatMap]
  simp only [List.length_replicate]
  rw [Fin.sum_univ_def]

lemma prod_map_flatMap_replicate {d : ℕ} (γ : MultiIdx d) (x : Fin d → ℝ) (l : List (Fin d)) :
    ((l.flatMap (fun i => List.replicate (γ i) i)).map x).prod =
      (l.map (fun i => (x i) ^ (γ i))).prod := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp [List.flatMap_cons, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate, ih]

lemma prod_multiIdxList {d : ℕ} (γ : MultiIdx d) (x : Fin d → ℝ) :
    ((multiIdxList γ).map x).prod = ∏ i : Fin d, (x i) ^ (γ i) := by
  unfold multiIdxList
  rw [prod_map_flatMap_replicate, Fin.prod_univ_def]

noncomputable def listCML {d : ℕ} (l : List (Fin d)) :
    ContinuousMultilinearMap ℝ (fun _ : Fin l.length => (Fin d → ℝ)) ℝ :=
  (ContinuousMultilinearMap.mkPiRing ℝ (Fin l.length) (1 : ℝ)).compContinuousLinearMap
    (fun k => ContinuousLinearMap.proj (R := ℝ) (l.get k))

lemma listCML_apply_diag {d : ℕ} (l : List (Fin d)) (x : Fin d → ℝ) :
    listCML l (fun _ => x) = (l.map x).prod := by
  simp only [listCML, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_one]
  rw [← List.prod_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp

lemma norm_listCML_le_one {d : ℕ} (l : List (Fin d)) : ‖listCML l‖ ≤ 1 := by
  apply ContinuousMultilinearMap.opNorm_le_bound zero_le_one
  intro m
  simp only [listCML, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_one,
    Real.norm_eq_abs, Finset.abs_prod, one_mul]
  exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun k _ => norm_le_pi_norm (m k) (l.get k))

noncomputable def monomialCML {d n : ℕ} (γ : MultiIdx d) (h : totalDeg γ = n) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => (Fin d → ℝ)) ℝ :=
  (listCML (multiIdxList γ)).domDomCongr (finCongr ((length_multiIdxList γ).trans h))

lemma monomialCML_apply_diag {d n : ℕ} (γ : MultiIdx d) (h : totalDeg γ = n) (x : Fin d → ℝ) :
    monomialCML γ h (fun _ => x) = ∏ i : Fin d, (x i) ^ (γ i) := by
  unfold monomialCML
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  have heq : (fun i : Fin (multiIdxList γ).length => (fun _ : Fin n => x) ((finCongr ((length_multiIdxList γ).trans h)) i)) =
      fun _ => x := rfl
  rw [heq, listCML_apply_diag, prod_multiIdxList]

lemma norm_monomialCML_le_one {d n : ℕ} (γ : MultiIdx d) (h : totalDeg γ = n) :
    ‖monomialCML γ h‖ ≤ 1 := by
  unfold monomialCML
  rw [ContinuousMultilinearMap.norm_domDomCongr]
  exact norm_listCML_le_one _

noncomputable def fpsSeries {d : ℕ} (f : FPS d) :
    FormalMultilinearSeries ℝ (Fin d → ℝ) ℝ :=
  fun n => ∑ γ ∈ (degSet d n).attach, f γ.1 • monomialCML γ.1 (mem_degSet.mp γ.2)

lemma fpsSeries_apply_diag {d : ℕ} (f : FPS d) (n : ℕ) (x : Fin d → ℝ) :
    fpsSeries f n (fun _ => x) = homog f n x := by
  unfold fpsSeries homog
  rw [ContinuousMultilinearMap.sum_apply]
  simp only [ContinuousMultilinearMap.smul_apply, smul_eq_mul, monomialCML_apply_diag]
  exact Finset.sum_attach (degSet d n) (fun γ => f γ * ∏ i : Fin d, (x i) ^ (γ i))

lemma norm_fpsSeries_le {d : ℕ} {f : FPS d} {C R : ℝ} (hf : HasGeoBound f C R) (n : ℕ) :
    ‖fpsSeries f n‖ ≤ C * R ^ n := by
  unfold fpsSeries
  calc ‖∑ γ ∈ (degSet d n).attach, f γ.1 • monomialCML γ.1 (mem_degSet.mp γ.2)‖
      ≤ ∑ γ ∈ (degSet d n).attach, ‖f γ.1 • monomialCML γ.1 (mem_degSet.mp γ.2)‖ := norm_sum_le _ _
    _ ≤ ∑ γ ∈ (degSet d n).attach, |f γ.1| := by
        refine Finset.sum_le_sum fun γ _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (norm_monomialCML_le_one _ _)
    _ = ∑ γ ∈ degSet d n, |f γ| := Finset.sum_attach (degSet d n) (fun γ => |f γ|)
    _ ≤ C * R ^ n := hf.2.2 n

lemma fpsSeries_radius_ge {d : ℕ} {f : FPS d} {C R : ℝ} (hf : HasGeoBound f C R) :
    ENNReal.ofReal (1 / (2 * R)) ≤ (fpsSeries f).radius := by
  let r : NNReal := ⟨1 / (2 * R), by positivity [hf.2.1.le]⟩
  have hr : ENNReal.ofReal (1 / (2 * R)) = (r : ENNReal) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (by positivity [hf.2.1.le])]
    rfl
  rw [hr]
  refine (fpsSeries f).le_radius_of_bound C (r := r) fun n => ?_
  have h1 : ‖fpsSeries f n‖ * (r : ℝ) ^ n ≤ (C * R ^ n) * (1 / (2 * R)) ^ n :=
    mul_le_mul_of_nonneg_right (norm_fpsSeries_le hf n) (pow_nonneg r.coe_nonneg n)
  refine h1.trans ?_
  have h2 : (C * R ^ n) * (1 / (2 * R)) ^ n = C * (1 / 2 : ℝ) ^ n := by
    rw [mul_assoc, ← mul_pow]
    congr 2; field_simp [hf.2.1.ne']
  rw [h2]
  exact mul_le_of_le_one_right hf.1 (pow_le_one₀ (by norm_num) (by norm_num))

lemma fpsEval_analyticOnNhd {d : ℕ} {f : FPS d} {C R : ℝ} (hf : HasGeoBound f C R) :
    AnalyticOnNhd ℝ (fpsEval f) (Metric.ball (0 : Fin d → ℝ) (1 / (2 * R))) := by
  have heq : fpsEval f = (fpsSeries f).sum := by
    ext x
    unfold fpsEval FormalMultilinearSeries.sum
    exact tsum_congr fun n => (fpsSeries_apply_diag f n x).symm
  rw [heq]
  refine (fpsSeries f).analyticOnNhd.mono ?_
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  rw [Metric.mem_eball, edist_zero_right]
  calc (‖x‖ₑ : ENNReal) = ENNReal.ofReal ‖x‖ := ofReal_norm_eq_enorm x |>.symm
    _ < ENNReal.ofReal (1 / (2 * R)) := ENNReal.ofReal_lt_ofReal_iff (by positivity [hf.2.1]) |>.mpr hx
    _ ≤ (fpsSeries f).radius := fpsSeries_radius_ge hf

/-! Algebraic operations on `fpsEval` -/

lemma fpsEval_add {d : ℕ} {f g : FPS d} {C₁ C₂ R : ℝ}
    (hf : HasGeoBound f C₁ R) (hg : HasGeoBound g C₂ R)
    {x : Fin d → ℝ} (hx : ‖x‖ < 1 / R) :
    fpsEval (f + g) x = fpsEval f x + fpsEval g x := by
  have hhom : ∀ n, homog (f + g) n x = homog f n x + homog g n x := fun n => by
    unfold homog; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun γ _ => by simp [add_mul]
  unfold fpsEval
  simp_rw [hhom]
  exact (summable_norm_homog hf hx).of_norm.tsum_add (summable_norm_homog hg hx).of_norm

lemma fpsEval_sub {d : ℕ} {f g : FPS d} {C₁ C₂ R : ℝ}
    (hf : HasGeoBound f C₁ R) (hg : HasGeoBound g C₂ R)
    {x : Fin d → ℝ} (hx : ‖x‖ < 1 / R) :
    fpsEval (f - g) x = fpsEval f x - fpsEval g x := by
  have hhom : ∀ n, homog (f - g) n x = homog f n x - homog g n x := fun n => by
    unfold homog; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun γ _ => by simp [sub_mul]
  unfold fpsEval
  simp_rw [hhom]
  exact (summable_norm_homog hf hx).of_norm.tsum_sub (summable_norm_homog hg hx).of_norm

lemma fpsEval_neg {d : ℕ} (f : FPS d) (x : Fin d → ℝ) :
    fpsEval (-f) x = -fpsEval f x := by
  have hhom : ∀ n, homog (-f) n x = -homog f n x := fun n => by
    unfold homog; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun γ _ => by simp
  unfold fpsEval; simp_rw [hhom]; exact tsum_neg

lemma fpsEval_smul {d : ℕ} (c : ℝ) (f : FPS d) (x : Fin d → ℝ) :
    fpsEval (c • f) x = c * fpsEval f x := by
  have hhom : ∀ n, homog (c • f) n x = c * homog f n x := fun n => by
    unfold homog; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun γ _ => by simp [mul_assoc]
  unfold fpsEval; simp_rw [hhom]; exact tsum_mul_left

lemma fpsEval_zero {d : ℕ} (x : Fin d → ℝ) : fpsEval (0 : FPS d) x = 0 := by
  unfold fpsEval homog; simp

lemma fpsEval_one {d : ℕ} (x : Fin d → ℝ) : fpsEval (fpsOne : FPS d) x = 1 := by
  have h0 : homog (fpsOne : FPS d) 0 x = 1 := by
    have hdeg0 : degSet d 0 = {0} := by
      ext γ; simp only [mem_degSet, Finset.mem_singleton, totalDeg]
      constructor
      · intro h; ext i
        have := Finset.sum_eq_zero_iff.mp h i (Finset.mem_univ i)
        simpa using this
      · rintro rfl; simp
    unfold homog; rw [hdeg0]; simp [fpsOne]
  have hn : ∀ n, n ≠ 0 → homog (fpsOne : FPS d) n x = 0 := by
    intro n hn; unfold homog
    refine Finset.sum_eq_zero fun γ hγ => ?_
    have hne : γ ≠ 0 := by
      rintro rfl; rw [mem_degSet] at hγ; simp [totalDeg] at hγ; exact hn hγ.symm
    simp [fpsOne, hne]
  unfold fpsEval
  rw [tsum_eq_single 0 hn, h0]

lemma homog_fpsMul {d : ℕ} (f g : FPS d) (n : ℕ) (x : Fin d → ℝ) :
    homog (fpsMul f g) n x = ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, homog f kl.1 x * homog g kl.2 x := by
  unfold homog fpsMul
  have hlhs : ∑ γ ∈ degSet d n, (∑ γ₁ ∈ Finset.Iic γ, f γ₁ * g (γ - γ₁)) * ∏ i, x i ^ γ i =
      ∑ p ∈ (degSet d n).sigma (fun γ => Finset.Iic γ), f p.2 * g (p.1 - p.2) * ∏ i, x i ^ p.1 i := by
    calc ∑ γ ∈ degSet d n, (∑ γ₁ ∈ Finset.Iic γ, f γ₁ * g (γ - γ₁)) * ∏ i, x i ^ γ i
        = ∑ γ ∈ degSet d n, ∑ γ₁ ∈ Finset.Iic γ, f γ₁ * g (γ - γ₁) * ∏ i, x i ^ γ i :=
          Finset.sum_congr rfl fun γ _ => Finset.sum_mul _ _ _
      _ = _ := Finset.sum_sigma' _ _ _
  rw [hlhs]
  symm
  calc ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
        (∑ γ₁ ∈ degSet d kl.1, f γ₁ * ∏ i, x i ^ γ₁ i) *
        (∑ γ₂ ∈ degSet d kl.2, g γ₂ * ∏ i, x i ^ γ₂ i)
      = ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
        ∑ γ₁ ∈ degSet d kl.1, ∑ γ₂ ∈ degSet d kl.2,
          (f γ₁ * g γ₂) * ∏ i, x i ^ (γ₁ i + γ₂ i) := by
        refine Finset.sum_congr rfl fun kl _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun γ₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ₂ _ => ?_
        have hp : (∏ i : Fin d, x i ^ γ₁ i) * (∏ i : Fin d, x i ^ γ₂ i) =
            ∏ i : Fin d, x i ^ (γ₁ i + γ₂ i) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ => (pow_add _ _ _).symm
        calc (f γ₁ * ∏ i, x i ^ γ₁ i) * (g γ₂ * ∏ i, x i ^ γ₂ i)
            = (f γ₁ * g γ₂) * ((∏ i, x i ^ γ₁ i) * (∏ i, x i ^ γ₂ i)) := by ring
          _ = _ := by rw [hp]
    _ = ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
          ∑ q ∈ degSet d kl.1 ×ˢ degSet d kl.2, (f q.1 * g q.2) * ∏ i, x i ^ (q.1 i + q.2 i) := by
        refine Finset.sum_congr rfl fun kl _ => (Finset.sum_product' _ _ _).symm
    _ = ∑ p ∈ ((Finset.HasAntidiagonal.antidiagonal n).sigma (fun kl => degSet d kl.1 ×ˢ degSet d kl.2)),
          (f p.2.1 * g p.2.2) * ∏ i, x i ^ (p.2.1 i + p.2.2 i) := Finset.sum_sigma' _ _ _
    _ = ∑ p ∈ (degSet d n).sigma (fun γ => Finset.Iic γ),
          f p.2 * g (p.1 - p.2) * ∏ i, x i ^ p.1 i := by
        refine Finset.sum_bij (fun p _ => ⟨p.2.1 + p.2.2, p.2.1⟩) ?_ ?_ ?_ ?_
        · intro ⟨⟨k, l⟩, ⟨γ₁, γ₂⟩⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_product, mem_degSet, Finset.mem_Iic] at hp ⊢
          have hkl : k + l = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp.1
          refine ⟨?_, fun i => Nat.le_add_right _ _⟩
          change ∑ i : Fin d, (γ₁ i + γ₂ i) = n
          rw [Finset.sum_add_distrib]
          have h1 : ∑ i, γ₁ i = k := hp.2.1
          have h2 : ∑ i, γ₂ i = l := hp.2.2
          omega
        · intro ⟨⟨k₁, l₁⟩, ⟨a₁, b₁⟩⟩ hp₁ ⟨⟨k₂, l₂⟩, ⟨a₂, b₂⟩⟩ hp₂ heq
          simp only [Finset.mem_sigma, Finset.mem_product, mem_degSet] at hp₁ hp₂
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          have ha : a₁ = a₂ := heq.2
          subst ha
          have hb : b₁ = b₂ := by
            ext i; have := congrFun heq.1 i; simp only [Pi.add_apply] at this; omega
          subst hb
          have hk : k₁ = k₂ := by rw [← hp₁.2.1, hp₂.2.1]
          have hl : l₁ = l₂ := by rw [← hp₁.2.2, hp₂.2.2]
          subst hk; subst hl; rfl
        · intro ⟨γ, γ₁⟩ hq
          simp only [Finset.mem_sigma, mem_degSet, Finset.mem_Iic] at hq
          have hadd : γ₁ + (γ - γ₁) = γ := by ext i; exact Nat.add_sub_of_le (hq.2 i)
          have hdeg : totalDeg γ₁ + totalDeg (γ - γ₁) = n := by
            rw [← hq.1]; unfold totalDeg; rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => Nat.add_sub_of_le (hq.2 i)
          refine ⟨⟨⟨totalDeg γ₁, totalDeg (γ - γ₁)⟩, ⟨γ₁, γ - γ₁⟩⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_product, mem_degSet]
            exact ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr hdeg, trivial, trivial⟩
          · simp only [Sigma.mk.inj_iff, heq_eq_eq]; exact ⟨hadd, trivial⟩
        · intro ⟨⟨k, l⟩, ⟨γ₁, γ₂⟩⟩ _
          have hsub : γ₁ + γ₂ - γ₁ = γ₂ := by ext i; simp
          rw [hsub]
          rfl

lemma fpsEval_mul {d : ℕ} {f g : FPS d} {C₁ C₂ R : ℝ}
    (hf : HasGeoBound f C₁ R) (hg : HasGeoBound g C₂ R)
    {x : Fin d → ℝ} (hx : ‖x‖ < 1 / R) :
    fpsEval (fpsMul f g) x = fpsEval f x * fpsEval g x := by
  unfold fpsEval
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_norm_homog hf hx) (summable_norm_homog hg hx)]
  exact tsum_congr fun n => homog_fpsMul f g n x

/-! Term-by-term coordinate differentiation of `fpsEval` -/

lemma hasDerivAt_homog_line {d : ℕ} (f : FPS d) (n : ℕ) (x : Fin d → ℝ) (α : Fin d) (s : ℝ) :
    HasDerivAt (fun t : ℝ => homog f (n + 1) (x + t • (Pi.single α (1 : ℝ) : Fin d → ℝ)))
      (homog (fpsDeriv α f) n (x + s • (Pi.single α (1 : ℝ) : Fin d → ℝ))) s := by
  unfold homog
  have hterm : ∀ γ ∈ degSet d (n + 1),
      HasDerivAt (fun t : ℝ => f γ * ∏ i : Fin d, ((x + t • (Pi.single α (1 : ℝ) : Fin d → ℝ)) i) ^ (γ i))
        (if γ α = 0 then 0 else
          f γ * (((γ α : ℕ) : ℝ) * (x α + s) ^ (γ α - 1)) *
            ∏ i ∈ Finset.univ.erase α, (x i) ^ (γ i)) s := by
    intro γ _
    have hsplit : ∀ t : ℝ, ∏ i : Fin d, ((x + t • (Pi.single α (1 : ℝ) : Fin d → ℝ)) i) ^ (γ i) =
        (x α + t) ^ (γ α) * ∏ i ∈ Finset.univ.erase α, (x i) ^ (γ i) := by
      intro t
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ α)]
      congr 1
      · simp
      · refine Finset.prod_congr rfl fun i hi => ?_
        simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
    simp_rw [hsplit]
    split_ifs with h0
    · simp only [h0, pow_zero, one_mul]
      exact hasDerivAt_const s _
    · have hd1 : HasDerivAt (fun t : ℝ => x α + t) 1 s := by
        simpa using (hasDerivAt_const s (x α)).fun_add (hasDerivAt_id s)
      have hd2 := hd1.pow (γ α)
      simp only [mul_one] at hd2
      have hd3 := (hd2.mul_const (∏ i ∈ Finset.univ.erase α, (x i) ^ (γ i))).const_mul (f γ)
      exact hd3.congr_deriv (by ring)
  have hsum := HasDerivAt.fun_sum hterm
  refine hsum.congr_deriv ?_
  -- Match the nonzero-α terms of degSet d (n + 1) with degSet d n via update γ α (γ α + 1)
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
  symm
  refine Finset.sum_bij (fun γ _ => Function.update γ α (γ α + 1)) ?_ ?_ ?_ ?_
  · intro γ hγ
    simp only [Finset.mem_filter, mem_degSet] at hγ ⊢
    refine ⟨?_, ?_⟩
    · have := totalDeg_update γ α (γ α + 1); omega
    · simp
  · intro γ₁ _ γ₂ _ heq
    ext i
    by_cases hi : i = α
    · subst hi; have := congrFun heq i; simp at this; omega
    · have := congrFun heq i; simpa [Function.update_of_ne hi] using this
  · intro γ hγ
    simp only [Finset.mem_filter, mem_degSet] at hγ
    refine ⟨Function.update γ α (γ α - 1), ?_, ?_⟩
    · rw [mem_degSet]
      have := totalDeg_update γ α (γ α - 1); omega
    · ext i
      by_cases hi : i = α
      · subst hi; simp; omega
      · simp [Function.update_of_ne hi]
  · intro γ hγ
    unfold fpsDeriv
    have hsplit : ∏ i : Fin d, ((x + s • (Pi.single α (1 : ℝ) : Fin d → ℝ)) i) ^ (γ i) =
        (x α + s) ^ (γ α) * ∏ i ∈ Finset.univ.erase α, (x i) ^ (γ i) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ α)]
      congr 1
      · simp
      · refine Finset.prod_congr rfl fun i hi => ?_
        simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hsplit]
    have herase : ∏ i ∈ Finset.univ.erase α, (x i) ^ (Function.update γ α (γ α + 1) i) =
        ∏ i ∈ Finset.univ.erase α, (x i) ^ (γ i) :=
      Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    simp only [Function.update_self, Nat.add_sub_cancel, herase]
    ring

lemma fpsEval_sum {d : ℕ} {ι : Type*} (s : Finset ι) {f : ι → FPS d} {C R : ℝ}
    (hf : ∀ a ∈ s, HasGeoBound (f a) C R) {x : Fin d → ℝ} (hx : ‖x‖ < 1 / R) :
    fpsEval (∑ a ∈ s, f a) x = ∑ a ∈ s, fpsEval (f a) x := by
  have hhom : ∀ n, homog (∑ a ∈ s, f a) n x = ∑ a ∈ s, homog (f a) n x := fun n => by
    unfold homog
    simp_rw [Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  unfold fpsEval
  simp_rw [hhom]
  exact Summable.tsum_finsetSum fun a ha => (summable_norm_homog (hf a ha) hx).of_norm

lemma fpsEval_deriv {d : ℕ} {f : FPS d} {C R : ℝ} (hf : HasGeoBound f C R)
    {x : Fin d → ℝ} (hx : x ∈ Metric.ball (0 : Fin d → ℝ) (1 / (4 * R))) (α : Fin d) :
    fderiv ℝ (fpsEval f) x (Pi.single α 1) = fpsEval (fpsDeriv α f) x := by
  have hR : 0 < R := hf.2.1
  have hxnorm : ‖x‖ < 1 / (4 * R) := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hx2 : x ∈ Metric.ball (0 : Fin d → ℝ) (1 / (2 * R)) := by
    rw [Metric.mem_ball, dist_zero_right]
    refine hxnorm.trans ?_
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; linarith
  let δ : ℝ := (1 / (4 * R) - ‖x‖) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let ρ : ℝ := (1 / (4 * R) + ‖x‖) / 2
  have hρ_nonneg : 0 ≤ ρ := by
    dsimp [ρ]
    have h1 : 0 < 1 / (4 * R) := by positivity
    linarith [norm_nonneg x]
  have h2Rρ : 2 * R * ρ < 1 := by
    have hρ_lt : ρ < 1 / (4 * R) := by dsimp [ρ]; linarith
    have h1 : 2 * R * ρ < 2 * R * (1 / (4 * R)) := mul_lt_mul_of_pos_left hρ_lt (by linarith)
    have h2 : 2 * R * (1 / (4 * R)) = 1 / 2 := by field_simp [hR.ne']; ring
    linarith
  have hball : ∀ s ∈ Metric.ball (0 : ℝ) δ, ‖x + s • Pi.single α (1 : ℝ)‖ ≤ ρ := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    have hsingle : ‖(Pi.single α (1 : ℝ) : Fin d → ℝ)‖ ≤ 1 := by
      rw [Pi.norm_single]; norm_num
    have hstep : ‖x + s • Pi.single α (1 : ℝ)‖ ≤ ‖x‖ + |s| := by
      calc ‖x + s • Pi.single α (1 : ℝ)‖
          ≤ ‖x‖ + ‖s • Pi.single α (1 : ℝ)‖ := norm_add_le _ _
        _ = ‖x‖ + |s| * ‖(Pi.single α (1 : ℝ) : Fin d → ℝ)‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖x‖ + |s| * 1 := by gcongr
        _ = ‖x‖ + |s| := by ring
    dsimp [ρ, δ] at hs ⊢
    linarith
  have hfd : HasGeoBound (fpsDeriv α f) (2 * C * R) (2 * R) := hf.deriv α
  let g : ℕ → ℝ → ℝ := fun n s => homog f n (x + s • Pi.single α 1)
  let g' : ℕ → ℝ → ℝ := fun n s =>
    match n with
    | 0 => 0
    | m + 1 => homog (fpsDeriv α f) m (x + s • Pi.single α 1)
  let u : ℕ → ℝ := fun n =>
    match n with
    | 0 => 0
    | m + 1 => (2 * C * R) * (2 * R * ρ) ^ m
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact (summable_geometric_of_lt_one (by positivity) h2Rρ).mul_left (2 * C * R)
  have hg : ∀ n s, s ∈ Metric.ball (0 : ℝ) δ → HasDerivAt (g n) (g' n s) s := by
    intro n s _
    cases n with
    | zero =>
      have hconst : g 0 = fun _ => f 0 := by
        ext t; simp only [g, homog]
        have hdeg0 : degSet d 0 = {0} := by
          ext γ; simp only [mem_degSet, Finset.mem_singleton, totalDeg]
          constructor
          · intro h; ext i; exact Finset.sum_eq_zero_iff.mp h i (Finset.mem_univ i)
          · rintro rfl; simp
        rw [hdeg0]; simp
      rw [hconst]; exact hasDerivAt_const s (f 0)
    | succ m =>
      exact hasDerivAt_homog_line f m x α s
  have hg' : ∀ n s, s ∈ Metric.ball (0 : ℝ) δ → ‖g' n s‖ ≤ u n := by
    intro n s hs
    cases n with
    | zero => simp [g', u]
    | succ m =>
      simp only [g', u, Real.norm_eq_abs]
      have h1 := abs_homog_le hfd m (x + s • Pi.single α 1)
      have h2 : (2 * R * ‖x + s • Pi.single α (1 : ℝ)‖) ^ m ≤ (2 * R * ρ) ^ m :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hball s hs) (by positivity)) m
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity [hf.1, hR.le]))
  have hg0 : Summable (fun n => g n 0) := by
    have hxlt : ‖x‖ < 1 / R := hxnorm.trans (by
      rw [div_lt_div_iff₀ (by linarith) hR]; linarith)
    simpa [g] using (summable_norm_homog hf hxlt).of_norm
  have hd_tsum := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) δ).isPreconnected hg hg' (Metric.mem_ball_self hδ) hg0
    (Metric.mem_ball_self hδ)
  have hd_fderiv : HasDerivAt (fun s : ℝ => fpsEval f (x + s • (Pi.single α (1 : ℝ) : Fin d → ℝ)))
      (fderiv ℝ (fpsEval f) x (Pi.single α 1)) 0 := by
    have hdiff : DifferentiableAt ℝ (fpsEval f) x :=
      (fpsEval_analyticOnNhd hf x hx2).differentiableAt
    have hline : HasDerivAt (fun s : ℝ => x + s • (Pi.single α (1 : ℝ) : Fin d → ℝ)) (Pi.single α (1 : ℝ)) 0 := by
      have h1 := (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single α (1 : ℝ)))
      exact h1.congr_deriv (by simp)
    have hdiff' : HasFDerivAt (fpsEval f) (fderiv ℝ (fpsEval f) x) (x + (0 : ℝ) • (Pi.single α (1 : ℝ) : Fin d → ℝ)) := by
      simpa using hdiff.hasFDerivAt
    exact hdiff'.comp_hasDerivAt 0 hline
  have heq_val := hd_fderiv.unique hd_tsum
  rw [heq_val]
  have hsum_g' : Summable (fun n => g' n 0) :=
    (hu.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hg' n 0 (Metric.mem_ball_self hδ))).of_norm
  rw [hsum_g'.tsum_eq_zero_add]
  simp [g', fpsEval]

/-! Section 4: Explicit Initial Data, Formal PDE Solution, Majorant & Identities -/

lemma fpsMul_comm {d : ℕ} (f g : FPS d) : fpsMul f g = fpsMul g f := by
  ext γ; unfold fpsMul
  refine Finset.sum_bij (fun γ₁ _ => γ - γ₁) ?_ ?_ ?_ ?_
  · intro γ₁ hγ₁; rw [Finset.mem_Iic] at hγ₁ ⊢; intro i; exact Nat.sub_le _ _
  · intro a ha b hb heq
    rw [Finset.mem_Iic] at ha hb
    ext i
    have h1 : a i ≤ γ i := ha i
    have h2 : b i ≤ γ i := hb i
    have h3 : γ i - a i = γ i - b i := congrFun heq i
    omega
  · intro γ₂ hγ₂
    rw [Finset.mem_Iic] at hγ₂
    refine ⟨γ - γ₂, Finset.mem_Iic.mpr (fun i => Nat.sub_le _ _), ?_⟩
    ext i; have h : γ₂ i ≤ γ i := hγ₂ i; simp only [Pi.sub_apply]; omega
  · intro γ₁ hγ₁
    rw [Finset.mem_Iic] at hγ₁
    have hsub : γ - (γ - γ₁) = γ₁ := by
      ext i; have h : γ₁ i ≤ γ i := hγ₁ i; simp only [Pi.sub_apply]; omega
    rw [hsub, mul_comm]

lemma fpsMul_assoc {d : ℕ} (f g h : FPS d) : fpsMul (fpsMul f g) h = fpsMul f (fpsMul g h) := by
  ext γ; unfold fpsMul
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨a, b⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Iic] at hp ⊢
    exact ⟨fun i => (hp.2 i).trans (hp.1 i), fun i => Nat.sub_le_sub_right (hp.1 i) (b i)⟩
  · intro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_Iic] at hp₁ hp₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨hb, hsub⟩; subst hb
    have ha : a₁ = a₂ := by
      ext i
      have h1 : b₁ i ≤ a₁ i := hp₁.2 i
      have h2 : b₁ i ≤ a₂ i := hp₂.2 i
      have h3 : a₁ i - b₁ i = a₂ i - b₁ i := congrFun hsub i
      omega
    subst ha; rfl
  · intro ⟨b, c⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_Iic] at hq
    refine ⟨⟨b + c, b⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Iic]
      refine ⟨fun i => ?_, fun i => Nat.le_add_right _ _⟩
      have h1 : b i ≤ γ i := hq.1 i
      have h2 : c i ≤ γ i - b i := hq.2 i
      simp only [Pi.add_apply]; omega
    · simp only [Sigma.mk.inj_iff, heq_eq_eq]
      exact ⟨trivial, by ext i; simp⟩
  · intro ⟨a, b⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Iic] at hp
    have hsub : γ - b - (a - b) = γ - a := by
      ext i
      have h1 : a i ≤ γ i := hp.1 i
      have h2 : b i ≤ a i := hp.2 i
      simp only [Pi.sub_apply]; omega
    rw [hsub, mul_assoc]

lemma fpsMul_add {d : ℕ} (f g h : FPS d) : fpsMul f (g + h) = fpsMul f g + fpsMul f h := by
  ext γ; simp [fpsMul, mul_add, Finset.sum_add_distrib]

lemma add_fpsMul {d : ℕ} (f g h : FPS d) : fpsMul (f + g) h = fpsMul f h + fpsMul g h := by
  ext γ; simp [fpsMul, add_mul, Finset.sum_add_distrib]

lemma fpsMul_zero {d : ℕ} (f : FPS d) : fpsMul f 0 = 0 := by ext γ; simp [fpsMul]
lemma zero_fpsMul {d : ℕ} (f : FPS d) : fpsMul 0 f = 0 := by ext γ; simp [fpsMul]

lemma fpsMul_one {d : ℕ} (f : FPS d) : fpsMul f fpsOne = f := by
  ext γ; unfold fpsMul fpsOne
  rw [Finset.sum_eq_single γ]
  · simp
  · intro b hb hne
    have hsub : γ - b ≠ 0 := by
      intro h0; apply hne; ext i
      have h1 : b i ≤ γ i := (Finset.mem_Iic.mp hb) i
      have h2 : γ i - b i = 0 := congrFun h0 i
      omega
    simp [hsub]
  · intro h; exact absurd (Finset.mem_Iic.mpr le_rfl) h

lemma one_fpsMul {d : ℕ} (f : FPS d) : fpsMul fpsOne f = f := by
  rw [fpsMul_comm, fpsMul_one]

lemma fpsMul_neg {d : ℕ} (f g : FPS d) : fpsMul f (-g) = -fpsMul f g := by
  ext γ; simp [fpsMul, Finset.sum_neg_distrib]

lemma neg_fpsMul {d : ℕ} (f g : FPS d) : fpsMul (-f) g = -fpsMul f g := by
  ext γ; simp [fpsMul, Finset.sum_neg_distrib]

lemma fpsMul_smul {d : ℕ} (c : ℝ) (f g : FPS d) : fpsMul f (c • g) = c • fpsMul f g := by
  ext γ; simp only [fpsMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma smul_fpsMul {d : ℕ} (c : ℝ) (f g : FPS d) : fpsMul (c • f) g = c • fpsMul f g := by
  ext γ; simp only [fpsMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma fpsDeriv_comm {d : ℕ} (i j : Fin d) (f : FPS d) :
    fpsDeriv i (fpsDeriv j f) = fpsDeriv j (fpsDeriv i f) := by
  ext γ; unfold fpsDeriv
  by_cases hij : i = j
  · subst hij; rfl
  · rw [Function.update_of_ne (Ne.symm hij), Function.update_of_ne hij,
        Function.update_comm hij]
    ring

lemma fpsDeriv_mul {d : ℕ} (i : Fin d) (f g : FPS d) :
    fpsDeriv i (fpsMul f g) = fpsMul (fpsDeriv i f) g + fpsMul f (fpsDeriv i g) := by
  ext γ
  simp only [fpsDeriv, fpsMul, Pi.add_apply]
  set γ' := Function.update γ i (γ i + 1)
  have h1 : ∑ γ₁ ∈ Finset.Iic γ, ((γ₁ i + 1 : ℕ) : ℝ) * f (Function.update γ₁ i (γ₁ i + 1)) * g (γ - γ₁) =
      ∑ δ ∈ (Finset.Iic γ').filter (fun δ => 1 ≤ δ i), (δ i : ℝ) * f δ * g (γ' - δ) := by
    refine Finset.sum_bij (fun γ₁ _ => Function.update γ₁ i (γ₁ i + 1)) ?_ ?_ ?_ ?_
    · intro γ₁ hγ₁
      rw [Finset.mem_Iic] at hγ₁
      rw [Finset.mem_filter, Finset.mem_Iic]
      refine ⟨fun k => ?_, by simp⟩
      by_cases hk : k = i
      · subst hk; simp [γ', hγ₁ k]
      · simp [γ', Function.update_of_ne hk, hγ₁ k]
    · intro a _ b _ heq
      ext k; by_cases hk : k = i
      · subst hk; have := congrFun heq k; simp at this; omega
      · have := congrFun heq k; simpa [Function.update_of_ne hk] using this
    · intro δ hδ
      rw [Finset.mem_filter, Finset.mem_Iic] at hδ
      refine ⟨Function.update δ i (δ i - 1), ?_, ?_⟩
      · rw [Finset.mem_Iic]; intro k
        by_cases hk : k = i
        · subst hk; have := hδ.1 k; simp [γ'] at this; simp; omega
        · have := hδ.1 k; simpa [γ', Function.update_of_ne hk] using this
      · ext k; by_cases hk : k = i
        · subst hk; simp; omega
        · simp [Function.update_of_ne hk]
    · intro γ₁ hγ₁
      have hsub : γ' - Function.update γ₁ i (γ₁ i + 1) = γ - γ₁ := by
        ext k; by_cases hk : k = i
        · subst hk; simp [γ']
        · simp [γ', Function.update_of_ne hk]
      simp [hsub]
  have h2 : ∑ γ₁ ∈ Finset.Iic γ, f γ₁ * (((γ - γ₁) i + 1 : ℕ) : ℝ) * g (Function.update (γ - γ₁) i ((γ - γ₁) i + 1)) =
      ∑ δ ∈ (Finset.Iic γ').filter (fun δ => δ i ≤ γ i), ((γ' i - δ i : ℕ) : ℝ) * f δ * g (γ' - δ) := by
    refine Finset.sum_bij (fun γ₁ _ => γ₁) ?_ ?_ ?_ ?_
    · intro γ₁ hγ₁
      rw [Finset.mem_Iic] at hγ₁
      rw [Finset.mem_filter, Finset.mem_Iic]
      refine ⟨fun k => ?_, hγ₁ i⟩
      by_cases hk : k = i
      · subst hk; simp [γ']; have h : γ₁ k ≤ γ k := hγ₁ k; omega
      · simp [γ', Function.update_of_ne hk, hγ₁ k]
    · intro _ _ _ _ h; exact h
    · intro δ hδ
      rw [Finset.mem_filter, Finset.mem_Iic] at hδ
      refine ⟨δ, ?_, rfl⟩
      rw [Finset.mem_Iic]; intro k
      by_cases hk : k = i
      · subst hk; exact hδ.2
      · have := hδ.1 k; simpa [γ', Function.update_of_ne hk] using this
    · intro γ₁ hγ₁
      rw [Finset.mem_Iic] at hγ₁
      have hsub : γ' - γ₁ = Function.update (γ - γ₁) i ((γ - γ₁) i + 1) := by
        ext k; by_cases hk : k = i
        · subst hk; simp [γ']; have h : γ₁ k ≤ γ k := hγ₁ k; omega
        · simp [γ', Function.update_of_ne hk]
      have hcoeff : γ' i - γ₁ i = (γ - γ₁) i + 1 := by
        simp [γ']; have h : γ₁ i ≤ γ i := hγ₁ i; omega
      rw [hsub, hcoeff]; ring
  have h1' : ∑ δ ∈ (Finset.Iic γ').filter (fun δ => 1 ≤ δ i), (δ i : ℝ) * f δ * g (γ' - δ) =
      ∑ δ ∈ Finset.Iic γ', (δ i : ℝ) * f δ * g (γ' - δ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun δ _ => ?_
    split_ifs with h
    · rfl
    · have : δ i = 0 := by omega
      simp [this]
  have h2' : ∑ δ ∈ (Finset.Iic γ').filter (fun δ => δ i ≤ γ i), ((γ' i - δ i : ℕ) : ℝ) * f δ * g (γ' - δ) =
      ∑ δ ∈ Finset.Iic γ', ((γ' i - δ i : ℕ) : ℝ) * f δ * g (γ' - δ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun δ hδ => ?_
    split_ifs with h
    · rfl
    · have hle := (Finset.mem_Iic.mp hδ) i
      have : γ' i - δ i = 0 := by simp [γ'] at hle ⊢; omega
      simp [this]
  have h2_rew : ∑ γ₁ ∈ Finset.Iic γ, f γ₁ * ((((γ - γ₁) i + 1 : ℕ) : ℝ) * g (Function.update (γ - γ₁) i ((γ - γ₁) i + 1))) =
      ∑ γ₁ ∈ Finset.Iic γ, f γ₁ * (((γ - γ₁) i + 1 : ℕ) : ℝ) * g (Function.update (γ - γ₁) i ((γ - γ₁) i + 1)) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [h2_rew, h1, h1', h2, h2', ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun δ hδ => ?_
  have hle : δ i ≤ γ' i := (Finset.mem_Iic.mp hδ) i
  have hadd : (δ i : ℝ) + ((γ' i - δ i : ℕ) : ℝ) = ((γ i + 1 : ℕ) : ℝ) := by
    have : δ i + (γ' i - δ i) = γ i + 1 := by simp [γ'] at hle ⊢; omega
    exact_mod_cast this
  calc ((γ i + 1 : ℕ) : ℝ) * (f δ * g (γ' - δ))
      = ((δ i : ℝ) + ((γ' i - δ i : ℕ) : ℝ)) * (f δ * g (γ' - δ)) := by rw [hadd]
    _ = (δ i : ℝ) * f δ * g (γ' - δ) + ((γ' i - δ i : ℕ) : ℝ) * f δ * g (γ' - δ) := by ring

/-! Explicit power series for `exp (u / (1 + t * u))` and initial data -/

def expCoeff (p q : ℕ) : ℝ :=
  if p = 0 ∧ q = 0 then 1
  else if p < q then (-1 : ℝ) ^ p * (((q - 1).choose p : ℕ) : ℝ) / (((q - p).factorial : ℕ) : ℝ)
  else 0

def expSeries : FPS 6 := fun γ =>
  if γ 0 = 0 ∧ γ 3 = 0 ∧ γ 4 = 0 ∧ γ 5 = 0 then expCoeff (γ 1) (γ 2) else 0

lemma abs_expCoeff_le (p q : ℕ) : |expCoeff p q| ≤ (2 : ℝ) ^ (p + q) := by
  unfold expCoeff
  split_ifs with h1 h2
  · simp [h1.1, h1.2]
  · rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    have hfac : (1 : ℝ) ≤ (((q - p).factorial : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (q - p)
    have hch : (((q - 1).choose p : ℕ) : ℝ) ≤ (2 : ℝ) ^ (q - 1) := by
      have hnat : (q - 1).choose p ≤ 2 ^ (q - 1) := by
        rw [← Nat.sum_range_choose (q - 1)]
        by_cases hp : p ≤ q - 1
        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
        · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
      exact_mod_cast hnat
    have hpow : (2 : ℝ) ^ (q - 1) ≤ (2 : ℝ) ^ (p + q) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact (div_le_self (Nat.cast_nonneg _) hfac).trans (hch.trans hpow)
  · simp

lemma abs_expSeries_le (γ : MultiIdx 6) : |expSeries γ| ≤ (2 : ℝ) ^ (totalDeg γ) := by
  unfold expSeries
  split_ifs with h
  · refine (abs_expCoeff_le (γ 1) (γ 2)).trans ?_
    have hdeg : γ 1 + γ 2 ≤ totalDeg γ := by
      unfold totalDeg; rw [Fin.sum_univ_six]; omega
    exact pow_le_pow_right₀ (by norm_num) hdeg
  · simp

lemma binom_exp_ident (a b : ℕ) (hb : 1 ≤ b) (hba : b < a) :
    ((a + 2 : ℕ) : ℝ) * ((a + 1).choose (b + 1) : ℝ) -
    2 * ((a + 1 : ℕ) : ℝ) * (a.choose b : ℝ) +
    (a : ℝ) * ((a - 1).choose (b - 1) : ℝ) =
    ((a + 1 - b : ℕ) : ℝ) * (a.choose (b + 1) : ℝ) := by
  have h1 : ((a + 1 : ℕ) : ℝ) * (a.choose b : ℝ) = ((a + 1).choose (b + 1) : ℝ) * ((b + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq a b
  have h2 : (a : ℝ) * ((a - 1).choose (b - 1) : ℝ) = (a.choose b : ℝ) * (b : ℝ) := by
    have := Nat.add_one_mul_choose_eq (a - 1) (b - 1)
    have ha : a - 1 + 1 = a := by omega
    have hbb : b - 1 + 1 = b := by omega
    rw [ha, hbb] at this
    exact_mod_cast this
  have h3 : ((a + 1).choose (b + 1) : ℝ) = (a.choose b : ℝ) + (a.choose (b + 1) : ℝ) := by
    exact_mod_cast Nat.choose_succ_succ a b
  have hcast1 : ((a + 2 : ℕ) : ℝ) = (a : ℝ) + 2 := by push_cast; ring
  have hcast2 : ((a + 1 : ℕ) : ℝ) = (a : ℝ) + 1 := by push_cast; ring
  have hcast3 : ((b + 1 : ℕ) : ℝ) = (b : ℝ) + 1 := by push_cast; ring
  have hcast4 : ((a + 1 - b : ℕ) : ℝ) = (a : ℝ) + 1 - (b : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast2, hcast3, h3] at h1
  rw [hcast1, hcast2, hcast4, h3]
  nlinarith

def monoFPS {d : ℕ} (δ : MultiIdx d) : FPS d := fun γ => if γ = δ then 1 else 0

lemma fpsMul_monoFPS {d : ℕ} (δ : MultiIdx d) (f : FPS d) (γ : MultiIdx d) :
    fpsMul (monoFPS δ) f γ = if δ ≤ γ then f (γ - δ) else 0 := by
  unfold fpsMul monoFPS
  split_ifs with h
  · rw [Finset.sum_eq_single δ]
    · simp
    · intro b _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_Iic.mpr h) hnot
  · refine Finset.sum_eq_zero fun b hb => ?_
    have hne : b ≠ δ := by rintro rfl; exact h (Finset.mem_Iic.mp hb)
    simp [hne]

def expPolyQ : FPS 6 :=
  fpsOne + (2 : ℝ) • monoFPS ![0, 1, 1, 0, 0, 0] + monoFPS ![0, 2, 2, 0, 0, 0]

lemma expSeries_ode_fps : fpsMul expPolyQ (fpsDeriv 2 expSeries) = expSeries := by
  ext γ
  simp only [expPolyQ, add_fpsMul, one_fpsMul, smul_fpsMul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    fpsMul_monoFPS]
  by_cases hother : γ 0 = 0 ∧ γ 3 = 0 ∧ γ 4 = 0 ∧ γ 5 = 0
  · rcases hother with ⟨h0, h3, h4, h5⟩
    have ht0 : fpsDeriv 2 expSeries γ = ((γ 2 + 1 : ℕ) : ℝ) * expCoeff (γ 1) (γ 2 + 1) := by
      simp [fpsDeriv, expSeries, h0, h3, h4, h5]
    have ht1 : (if (![0, 1, 1, 0, 0, 0] : MultiIdx 6) ≤ γ then
          fpsDeriv 2 expSeries (γ - (![0, 1, 1, 0, 0, 0] : MultiIdx 6)) else 0) =
        if 1 ≤ γ 1 ∧ 1 ≤ γ 2 then (γ 2 : ℝ) * expCoeff (γ 1 - 1) (γ 2) else 0 := by
      have hle : ((![0, 1, 1, 0, 0, 0] : MultiIdx 6) ≤ γ) ↔ (1 ≤ γ 1 ∧ 1 ≤ γ 2) := by
        constructor
        · intro h; exact ⟨h 1, h 2⟩
        · intro ⟨hp, hq⟩ i; fin_cases i <;> simp [hp, hq]
      by_cases h12 : 1 ≤ γ 1 ∧ 1 ≤ γ 2
      · rw [if_pos (hle.mpr h12), if_pos h12]
        let δ : MultiIdx 6 := γ - (![0, 1, 1, 0, 0, 0] : MultiIdx 6)
        have hδ (i : Fin 6) : δ i = γ i - (![0, 1, 1, 0, 0, 0] : MultiIdx 6) i := rfl
        have hd0 : δ 0 = 0 := by rw [hδ]; change γ 0 - 0 = 0; omega
        have hd1 : δ 1 = γ 1 - 1 := by rw [hδ]; rfl
        have hd2 : δ 2 + 1 = γ 2 := by have : δ 2 = γ 2 - 1 := rfl; omega
        have hd3 : δ 3 = 0 := by rw [hδ]; change γ 3 - 0 = 0; omega
        have hd4 : δ 4 = 0 := by rw [hδ]; change γ 4 - 0 = 0; omega
        have hd5 : δ 5 = 0 := by rw [hδ]; change γ 5 - 0 = 0; omega
        change fpsDeriv 2 expSeries δ = _
        unfold fpsDeriv expSeries
        simp only [Function.update_of_ne (by decide : (0 : Fin 6) ≠ 2),
          Function.update_of_ne (by decide : (1 : Fin 6) ≠ 2),
          Function.update_of_ne (by decide : (3 : Fin 6) ≠ 2),
          Function.update_of_ne (by decide : (4 : Fin 6) ≠ 2),
          Function.update_of_ne (by decide : (5 : Fin 6) ≠ 2),
          Function.update_self, hd0, hd1, hd2, hd3, hd4, hd5, and_self, ↓reduceIte]
      · rw [if_neg (fun h => h12 (hle.mp h)), if_neg h12]
    have ht2 : (if (![0, 2, 2, 0, 0, 0] : MultiIdx 6) ≤ γ then
          fpsDeriv 2 expSeries (γ - (![0, 2, 2, 0, 0, 0] : MultiIdx 6)) else 0) =
        if 2 ≤ γ 1 ∧ 2 ≤ γ 2 then ((γ 2 - 1 : ℕ) : ℝ) * expCoeff (γ 1 - 2) (γ 2 - 1) else 0 := by
      have hle : ((![0, 2, 2, 0, 0, 0] : MultiIdx 6) ≤ γ) ↔ (2 ≤ γ 1 ∧ 2 ≤ γ 2) := by
        constructor
        · intro h; exact ⟨h 1, h 2⟩
        · intro ⟨hp, hq⟩ i; fin_cases i <;> simp [hp, hq]
      by_cases h12 : 2 ≤ γ 1 ∧ 2 ≤ γ 2
      · rw [if_pos (hle.mpr h12), if_pos h12]
        let δ : MultiIdx 6 := γ - (![0, 2, 2, 0, 0, 0] : MultiIdx 6)
        have hδ (i : Fin 6) : δ i = γ i - (![0, 2, 2, 0, 0, 0] : MultiIdx 6) i := rfl
        have hd0 : δ 0 = 0 := by rw [hδ]; change γ 0 - 0 = 0; omega
        have hd1 : δ 1 = γ 1 - 2 := by rw [hδ]; rfl
        have hd2 : δ 2 + 1 = γ 2 - 1 := by have : δ 2 = γ 2 - 2 := rfl; omega
        have hd3 : δ 3 = 0 := by rw [hδ]; change γ 3 - 0 = 0; omega
        have hd4 : δ 4 = 0 := by rw [hδ]; change γ 4 - 0 = 0; omega
        have hd5 : δ 5 = 0 := by rw [hδ]; change γ 5 - 0 = 0; omega
        change fpsDeriv 2 expSeries δ = _
        unfold fpsDeriv expSeries
        simp only [Function.update_of_ne (by decide : (0 : Fin 6) ≠ 2),
          Function.update_of_ne (by decide : (1 : Fin 6) ≠ 2),
          Function.update_of_ne (by decide : (3 : Fin 6) ≠ 2),
          Function.update_of_ne (by decide : (4 : Fin 6) ≠ 2),
          Function.update_of_ne (by decide : (5 : Fin 6) ≠ 2),
          Function.update_self, hd0, hd1, hd2, hd3, hd4, hd5, and_self, ↓reduceIte]
      · rw [if_neg (fun h => h12 (hle.mp h)), if_neg h12]
    have hrhs : expSeries γ = expCoeff (γ 1) (γ 2) := by simp [expSeries, h0, h3, h4, h5]
    rw [ht0, ht1, ht2, hrhs]
    generalize γ 1 = p
    generalize γ 2 = q
    -- Case analysis on p and q
    by_cases hp0 : p = 0
    · subst hp0
      cases q with
      | zero => simp [expCoeff]
      | succ q' =>
        rw [if_neg (by omega), if_neg (by omega)]
        simp only [mul_zero, add_zero, expCoeff, Nat.succ_ne_zero, and_false, ↓reduceIte,
          Nat.zero_lt_succ, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero,
          Nat.factorial_succ, Nat.cast_mul]
        have hne1 : ((q' + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have hne2 : ((q' + 1).factorial : ℝ) ≠ 0 := by positivity
        field_simp [hne1, hne2]
    · by_cases hgt : q < p
      · have ht0' : expCoeff p (q + 1) = 0 := by
          unfold expCoeff; rw [if_neg (by omega), if_neg (by omega)]
        have ht1' : (if 1 ≤ p ∧ 1 ≤ q then (q : ℝ) * expCoeff (p - 1) q else 0) = 0 := by
          split_ifs with h
          · have : expCoeff (p - 1) q = 0 := by unfold expCoeff; rw [if_neg (by omega), if_neg (by omega)]
            simp [this]
          · rfl
        have ht2' : (if 2 ≤ p ∧ 2 ≤ q then ((q - 1 : ℕ) : ℝ) * expCoeff (p - 2) (q - 1) else 0) = 0 := by
          split_ifs with h
          · have : expCoeff (p - 2) (q - 1) = 0 := by unfold expCoeff; rw [if_neg (by omega), if_neg (by omega)]
            simp [this]
          · rfl
        have hrhs' : expCoeff p q = 0 := by
          unfold expCoeff; rw [if_neg (by omega), if_neg (by omega)]
        rw [ht0', ht1', ht2', hrhs']; ring
      · by_cases heq : p = q
        · subst heq
          by_cases hp1 : p = 1
          · subst hp1; simp [expCoeff]
          · have hp2 : 2 ≤ p := by omega
            have hsub1 : p - 1 < p := by omega
            have hsub2 : p - 2 < p - 1 := by omega
            have hlt0 : p < p + 1 := by omega
            have h1 : 1 ≤ p ∧ 1 ≤ p := ⟨by omega, by omega⟩
            have h2 : 2 ≤ p ∧ 2 ≤ p := ⟨hp2, hp2⟩
            rw [if_pos h1, if_pos h2]
            simp only [expCoeff, hp0, false_and, and_false, hlt0, lt_irrefl,
              show ¬ (p - 1 = 0 ∧ p = 0) by omega, show ¬ (p - 2 = 0 ∧ p - 1 = 0) by omega,
              hsub1, hsub2, ↓reduceIte]
            have hc0 : (p + 1 - 1).choose p = 1 := by simp
            have hc1 : (p - 1).choose (p - 1) = 1 := Nat.choose_self _
            have hc2 : (p - 1 - 1).choose (p - 2) = 1 := by
              have : p - 1 - 1 = p - 2 := by omega
              rw [this]; exact Nat.choose_self _
            have hf0 : p + 1 - p = 1 := by omega
            have hf1 : p - (p - 1) = 1 := by omega
            have hf2 : p - 1 - (p - 2) = 1 := by omega
            rw [hc0, hc1, hc2, hf0, hf1, hf2]
            simp only [Nat.cast_one, mul_one, Nat.factorial_one, div_one]
            have hpow1 : (-1 : ℝ) ^ p = (-1 : ℝ) ^ (p - 2) := by
              conv_lhs => rw [show p = (p - 2) + 2 by omega, pow_add]; ring
            have hpow2 : (-1 : ℝ) ^ (p - 1) = -((-1 : ℝ) ^ (p - 2)) := by
              conv_lhs => rw [show p - 1 = (p - 2) + 1 by omega, pow_succ]; ring
            have hq1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
            rw [hpow1, hpow2, hq1]; push_cast; ring
        · -- 1 ≤ p < q
          have hpq : p < q := by omega
          by_cases hp1 : p = 1
          · subst hp1
            have hq2 : 2 ≤ q := by omega
            have h1 : 1 ≤ 1 ∧ 1 ≤ q := ⟨le_rfl, by omega⟩
            have h2 : ¬ (2 ≤ 1 ∧ 2 ≤ q) := by omega
            rw [if_pos h1, if_neg h2, add_zero]
            have hqne0 : q ≠ 0 := by omega
            simp only [expCoeff, show ¬ (1 = 0 ∧ q = 0) by omega,
              show ¬ (1 = 0 ∧ q + 1 = 0) by omega, hqne0, and_false,
              hpq, show 1 < q + 1 by omega, show 1 - 1 < q by omega, ↓reduceIte]
            simp only [Nat.sub_self, pow_zero, pow_one, one_mul, Nat.choose_zero_right, Nat.cast_one,
              Nat.add_sub_cancel, Nat.choose_one_right, Nat.sub_zero]
            have hqsub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
            have hfac : ((q.factorial : ℕ) : ℝ) = (q : ℝ) * (((q - 1).factorial : ℕ) : ℝ) := by
              have : q.factorial = q * (q - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
              exact_mod_cast this
            rw [hqsub, hfac]
            have hqne : (q : ℝ) ≠ 0 := by positivity
            have hfne : (((q - 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hqne, hfne]; push_cast; ring
          · -- 2 ≤ p < q
            have hp2 : 2 ≤ p := by omega
            have hq3 : 3 ≤ q := by omega
            have h1 : 1 ≤ p ∧ 1 ≤ q := ⟨by omega, by omega⟩
            have h2 : 2 ≤ p ∧ 2 ≤ q := ⟨hp2, by omega⟩
            rw [if_pos h1, if_pos h2]
            simp only [expCoeff, hp0, false_and, hpq,
              show p < q + 1 by omega, show p - 1 < q by omega, show p - 2 < q - 1 by omega,
              show ¬ (p - 1 = 0 ∧ q = 0) by omega, show ¬ (p - 2 = 0 ∧ q - 1 = 0) by omega, ↓reduceIte]
            have hden1 : q - (p - 1) = q + 1 - p := by omega
            have hden2 : q - 1 - (p - 2) = q + 1 - p := by omega
            have hch0 : q + 1 - 1 = q := by omega
            have hch2 : q - 1 - 1 = q - 2 := by omega
            rw [hden1, hden2, hch0, hch2]
            have hpow1 : (-1 : ℝ) ^ p = (-1 : ℝ) ^ (p - 2) := by
              conv_lhs => rw [show p = (p - 2) + 2 by omega, pow_add]; ring
            have hpow2 : (-1 : ℝ) ^ (p - 1) = -((-1 : ℝ) ^ (p - 2)) := by
              conv_lhs => rw [show p - 1 = (p - 2) + 1 by omega, pow_succ]; ring
            have hfac : (((q + 1 - p).factorial : ℕ) : ℝ) =
                ((q + 1 - p : ℕ) : ℝ) * (((q - p).factorial : ℕ) : ℝ) := by
              have : (q + 1 - p).factorial = (q + 1 - p) * (q - p).factorial := by
                have hsub : q + 1 - p = (q - p) + 1 := by omega
                rw [hsub, Nat.factorial_succ]
              exact_mod_cast this
            have hbi := binom_exp_ident (q - 1) (p - 1) (by omega) (by omega)
            have ha1 : q - 1 + 2 = q + 1 := by omega
            have ha2 : q - 1 + 1 = q := by omega
            have hb1 : p - 1 + 1 = p := by omega
            have ha3 : q - 1 - 1 = q - 2 := by omega
            have hb2 : p - 1 - 1 = p - 2 := by omega
            rw [ha1, ha2, hb1, ha3, hb2, hden1] at hbi
            have hfne1 : (((q - p).factorial : ℕ) : ℝ) ≠ 0 := by positivity
            have hfne2 : ((q + 1 - p : ℕ) : ℝ) ≠ 0 := by
              have : 0 < q + 1 - p := by omega
              positivity
            rw [hfac, hpow1, hpow2]
            field_simp [hfne1, hfne2]
            linear_combination hbi
  · have hzero : expSeries γ = 0 := by simp [expSeries, hother]
    have ht0 : fpsDeriv 2 expSeries γ = 0 := by
      simp [fpsDeriv, expSeries, hother]
    have ht1 : (if (![0, 1, 1, 0, 0, 0] : MultiIdx 6) ≤ γ then
          fpsDeriv 2 expSeries (γ - (![0, 1, 1, 0, 0, 0] : MultiIdx 6)) else 0) = 0 := by
      split_ifs with h
      · let δ : MultiIdx 6 := γ - (![0, 1, 1, 0, 0, 0] : MultiIdx 6)
        have hnot : ¬ (δ 0 = 0 ∧ δ 3 = 0 ∧ δ 4 = 0 ∧ δ 5 = 0) := by
          intro ⟨a0, a3, a4, a5⟩; apply hother
          exact ⟨a0, a3, a4, a5⟩
        change fpsDeriv 2 expSeries δ = 0
        unfold fpsDeriv expSeries
        simp only [Function.update_of_ne (by decide : (0 : Fin 6) ≠ 2),
          Function.update_of_ne (by decide : (3 : Fin 6) ≠ 2),
          Function.update_of_ne (by decide : (4 : Fin 6) ≠ 2),
          Function.update_of_ne (by decide : (5 : Fin 6) ≠ 2), hnot, ↓reduceIte, mul_zero]
      · rfl
    have ht2 : (if (![0, 2, 2, 0, 0, 0] : MultiIdx 6) ≤ γ then
          fpsDeriv 2 expSeries (γ - (![0, 2, 2, 0, 0, 0] : MultiIdx 6)) else 0) = 0 := by
      split_ifs with h
      · let δ : MultiIdx 6 := γ - (![0, 2, 2, 0, 0, 0] : MultiIdx 6)
        have hnot : ¬ (δ 0 = 0 ∧ δ 3 = 0 ∧ δ 4 = 0 ∧ δ 5 = 0) := by
          intro ⟨a0, a3, a4, a5⟩; apply hother
          exact ⟨a0, a3, a4, a5⟩
        change fpsDeriv 2 expSeries δ = 0
        unfold fpsDeriv expSeries
        simp only [Function.update_of_ne (by decide : (0 : Fin 6) ≠ 2),
          Function.update_of_ne (by decide : (3 : Fin 6) ≠ 2),
          Function.update_of_ne (by decide : (4 : Fin 6) ≠ 2),
          Function.update_of_ne (by decide : (5 : Fin 6) ≠ 2), hnot, ↓reduceIte, mul_zero]
      · rfl
    rw [hzero, ht0, ht1, ht2]; ring

lemma HasGeoBound_monoFPS {d : ℕ} (δ : MultiIdx d) :
    HasGeoBound (monoFPS δ) 1 1 := by
  refine ⟨zero_le_one, zero_lt_one, fun n => ?_⟩
  rw [one_pow, mul_one]
  by_cases h : totalDeg δ = n
  · rw [Finset.sum_eq_single δ]
    · simp [monoFPS]
    · intro γ _ hne; simp [monoFPS, hne]
    · intro hnot; exact absurd (mem_degSet.mpr h) hnot
  · have : ∑ γ ∈ degSet d n, |monoFPS δ γ| = 0 := by
      refine Finset.sum_eq_zero fun γ hγ => ?_
      have hne : γ ≠ δ := by rintro rfl; exact h (mem_degSet.mp hγ)
      simp [monoFPS, hne]
    rw [this]; norm_num

lemma fpsEval_monoFPS {d : ℕ} (δ : MultiIdx d) (x : Fin d → ℝ) :
    fpsEval (monoFPS δ) x = ∏ i : Fin d, (x i) ^ (δ i) := by
  unfold fpsEval
  rw [tsum_eq_single (totalDeg δ)]
  · unfold homog
    rw [Finset.sum_eq_single δ]
    · simp [monoFPS]
    · intro γ _ hne; simp [monoFPS, hne]
    · intro hnot; exact absurd (mem_degSet.mpr rfl) hnot
  · intro n hn; unfold homog
    refine Finset.sum_eq_zero fun γ hγ => ?_
    have hne : γ ≠ δ := by rintro rfl; exact hn (mem_degSet.mp hγ).symm
    simp [monoFPS, hne]

lemma expSeries_hasGeoBound : HasGeoBound expSeries 1 48 := by
  have hmaj : MajorizesLe (fun _ => True) (liftFPS (fun _ : Fin 6 => (8 : ℝ)) (fun n => 1 * gSeq n)) expSeries := by
    intro γ _
    refine (abs_expSeries_le γ).trans ?_
    dsimp only [liftFPS]
    rw [one_mul]
    have hprod : (∏ _i : Fin 6, (8 : ℝ) ^ (γ _i)) = (8 : ℝ) ^ (totalDeg γ) := by
      rw [Finset.prod_pow_eq_pow_sum]; rfl
    rw [hprod]
    cases hdeg : totalDeg γ with
    | zero =>
      have hγ0 : γ = 0 := by
        ext i
        have := Finset.single_le_sum (fun j _ => Nat.zero_le (γ j)) (Finset.mem_univ i)
        rw [← totalDeg, hdeg] at this
        simp only [Pi.zero_apply]; omega
      subst hγ0; simp [gSeq, multCoeff, totalDeg]
    | succ m =>
      have hcat : (1 / 4 : ℝ) ^ (m + 1) ≤ gSeq (m + 1) := by
        simpa [gSeq] using cat_ge_pow (m + 1) (by omega)
      have hmc : 1 ≤ multCoeff γ := multCoeff_ge_one γ
      have h1 : (2 : ℝ) ^ (m + 1) = (1 / 4 : ℝ) ^ (m + 1) * 1 * (8 : ℝ) ^ (m + 1) := by
        rw [mul_one, ← mul_pow]; norm_num
      rw [h1]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hcat hmc zero_le_one (gSeq_nonneg _)) (by positivity)
  have hgb := HasGeoBound.of_majorizes_liftFPS zero_le_one (by norm_num) hmaj
  have hsum : (∑ _i : Fin 6, (8 : ℝ)) = 48 := by norm_num
  rwa [hsum] at hgb

lemma fpsEval_expSeries (a t u y z w : ℝ)
    (hnorm : ‖(![a, t, u, y, z, w] : Fin 6 → ℝ)‖ < 1 / (4 * 48)) :
    fpsEval expSeries ![a, t, u, y, z, w] = Real.exp (u / (1 + t * u)) := by
  -- First note fpsEval expSeries only depends on t and u
  have hdep : ∀ x₁ x₂ : Fin 6 → ℝ, x₁ 1 = x₂ 1 → x₁ 2 = x₂ 2 →
      fpsEval expSeries x₁ = fpsEval expSeries x₂ := by
    intro x₁ x₂ h1 h2
    unfold fpsEval homog
    refine tsum_congr fun n => Finset.sum_congr rfl fun γ _ => ?_
    unfold expSeries
    split_ifs with h
    · congr 1
      rw [Fin.prod_univ_six, Fin.prod_univ_six]
      simp [h.1, h.2.1, h.2.2.1, h.2.2.2, h1, h2]
    · simp
  rw [hdep ![a, t, u, y, z, w] ![0, t, u, 0, 0, 0] rfl rfl]
  let r : ℝ := 1 / (4 * 48)
  have hr_pos : 0 < r := by norm_num [r]
  have ht_lt : |t| < r := by
    have := (norm_le_pi_norm (![a, t, u, y, z, w] : Fin 6 → ℝ) 1).trans_lt hnorm
    simpa [Real.norm_eq_abs, r] using this
  have hu_lt : |u| < r := by
    have := (norm_le_pi_norm (![a, t, u, y, z, w] : Fin 6 → ℝ) 2).trans_lt hnorm
    simpa [Real.norm_eq_abs, r] using this
  let E : ℝ → ℝ := fun s => fpsEval expSeries ![0, t, s, 0, 0, 0]
  have hball : ∀ s ∈ Metric.ball (0 : ℝ) r,
      (![0, t, s, 0, 0, 0] : Fin 6 → ℝ) ∈ Metric.ball (0 : Fin 6 → ℝ) (1 / (4 * 48)) := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr_pos]
    intro i; fin_cases i <;> simp [Real.norm_eq_abs, hr_pos, ht_lt, hs]
  have hden_pos : ∀ s ∈ Metric.ball (0 : ℝ) r, 0 < 1 + t * s := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    have h1 : |t * s| < r * r := by rw [abs_mul]; exact mul_lt_mul'' ht_lt hs (abs_nonneg _) (abs_nonneg _)
    have h2 : r * r < 1 := by norm_num [r]
    have h3 : -(t * s) ≤ |t * s| := neg_le_abs _
    linarith
  have hE_deriv : ∀ s ∈ Metric.ball (0 : ℝ) r,
      HasDerivAt E (E s / (1 + t * s) ^ 2) s := by
    intro s hs
    have hx := hball s hs
    have hx2 : (![0, t, s, 0, 0, 0] : Fin 6 → ℝ) ∈ Metric.ball (0 : Fin 6 → ℝ) (1 / (2 * 48)) :=
      Metric.ball_subset_ball (by norm_num) hx
    have hxnorm : ‖(![0, t, s, 0, 0, 0] : Fin 6 → ℝ)‖ < 1 / 48 := by
      have : ‖(![0, t, s, 0, 0, 0] : Fin 6 → ℝ)‖ < 1 / (4 * 48) := by
        simpa [Metric.mem_ball, dist_zero_right] using hx
      linarith
    have hdiff : DifferentiableAt ℝ (fpsEval expSeries) ![0, t, s, 0, 0, 0] :=
      (fpsEval_analyticOnNhd expSeries_hasGeoBound _ hx2).differentiableAt
    have hline : HasDerivAt (fun v : ℝ => (![0, t, v, 0, 0, 0] : Fin 6 → ℝ)) (Pi.single 2 (1 : ℝ)) s := by
      have heq : (fun v : ℝ => (![0, t, v, 0, 0, 0] : Fin 6 → ℝ)) =
          fun v => (![0, t, 0, 0, 0, 0] : Fin 6 → ℝ) + v • (Pi.single 2 (1 : ℝ) : Fin 6 → ℝ) := by
        ext v i; fin_cases i <;> simp
      rw [heq]
      have hadd := (hasDerivAt_const s (![0, t, 0, 0, 0, 0] : Fin 6 → ℝ)).fun_add
        ((hasDerivAt_id s).smul_const (Pi.single 2 (1 : ℝ)))
      exact hadd.congr_deriv (by simp)
    have hcomp : HasDerivAt E (fderiv ℝ (fpsEval expSeries) ![0, t, s, 0, 0, 0] (Pi.single 2 1)) s := by
      change HasDerivAt (fpsEval expSeries ∘ fun v : ℝ => (![0, t, v, 0, 0, 0] : Fin 6 → ℝ)) _ s
      exact hdiff.hasFDerivAt.comp_hasDerivAt s hline
    rw [fpsEval_deriv expSeries_hasGeoBound hx 2] at hcomp
    -- Use expSeries_ode_fps evaluated at ![0, t, s, 0, 0, 0]
    have h1 : HasGeoBound (fpsOne : FPS 6) 1 96 :=
      (HasGeoBound_monoFPS (0 : MultiIdx 6)).mono_R (by norm_num : (1 : ℝ) ≤ 96)
    have h2 : HasGeoBound ((2 : ℝ) • monoFPS ![0, 1, 1, 0, 0, 0]) 2 96 := by
      simpa using ((HasGeoBound_monoFPS (![0, 1, 1, 0, 0, 0] : MultiIdx 6)).smul 2).mono_R (by norm_num : (1 : ℝ) ≤ 96)
    have h3 : HasGeoBound (monoFPS ![0, 2, 2, 0, 0, 0]) 1 96 :=
      (HasGeoBound_monoFPS (![0, 2, 2, 0, 0, 0] : MultiIdx 6)).mono_R (by norm_num : (1 : ℝ) ≤ 96)
    have hgb_Q : HasGeoBound expPolyQ 4 96 := by
      have := (h1.add h2).add h3
      simpa [expPolyQ, (by norm_num : (1 : ℝ) + 2 + 1 = 4)] using this
    have hgb_dE : HasGeoBound (fpsDeriv 2 expSeries) (2 * 1 * 48) 96 := by
      simpa [(by norm_num : (2 : ℝ) * 48 = 96)] using expSeries_hasGeoBound.deriv 2
    have hx96 : ‖(![0, t, s, 0, 0, 0] : Fin 6 → ℝ)‖ < 1 / 96 := by
      have : ‖(![0, t, s, 0, 0, 0] : Fin 6 → ℝ)‖ < 1 / (4 * 48) := by
        simpa [Metric.mem_ball, dist_zero_right] using hx
      linarith
    have hode := congrArg (fun f => fpsEval f ![0, t, s, 0, 0, 0]) expSeries_ode_fps
    rw [fpsEval_mul hgb_Q hgb_dE hx96] at hode
    have hQval : fpsEval expPolyQ ![0, t, s, 0, 0, 0] = (1 + t * s) ^ 2 := by
      unfold expPolyQ
      rw [fpsEval_add (h1.add h2) h3 hx96, fpsEval_add h1 h2 hx96, fpsEval_one,
          fpsEval_smul, fpsEval_monoFPS, fpsEval_monoFPS, Fin.prod_univ_six, Fin.prod_univ_six]
      simp; ring
    rw [hQval] at hode
    have hden_ne : (1 + t * s) ^ 2 ≠ 0 := pow_ne_zero 2 (hden_pos s hs).ne'
    have hval : fpsEval (fpsDeriv 2 expSeries) ![0, t, s, 0, 0, 0] = E s / (1 + t * s) ^ 2 := by
      rw [eq_div_iff hden_ne]; linarith
    rwa [hval] at hcomp
  let Q : ℝ → ℝ := fun s => E s * Real.exp (-(s / (1 + t * s)))
  have hQ_deriv : ∀ s ∈ Metric.ball (0 : ℝ) r, HasDerivAt Q 0 s := by
    intro s hs
    have hden_ne : 1 + t * s ≠ 0 := (hden_pos s hs).ne'
    have hd1 : HasDerivAt (fun v : ℝ => v / (1 + t * v)) (1 / (1 + t * s) ^ 2) s := by
      have hd_den : HasDerivAt (fun v : ℝ => 1 + t * v) t s := by
        exact ((hasDerivAt_const s (1 : ℝ)).fun_add ((hasDerivAt_id s).const_mul t)).congr_deriv (by ring)
      have hd_div := (hasDerivAt_id' s).div hd_den hden_ne
      exact hd_div.congr_deriv (by field_simp [hden_ne]; ring)
    have hd_exp : HasDerivAt (fun v : ℝ => Real.exp (-(v / (1 + t * v))))
        (Real.exp (-(s / (1 + t * s))) * (-(1 / (1 + t * s) ^ 2))) s :=
      (hd1.neg).exp
    have hd_prod := (hE_deriv s hs).mul hd_exp
    exact hd_prod.congr_deriv (by ring)
  have hQ_const : Q u = Q 0 := by
    have hconv : Convex ℝ (Metric.ball (0 : ℝ) r) := convex_ball 0 r
    exact hconv.is_const_of_fderivWithin_eq_zero
      (fun s hs => (hQ_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hs, (hQ_deriv s hs).hasFDerivAt.fderiv]
        ext v; simp)
      (by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hu_lt)
      (Metric.mem_ball_self hr_pos)
  have hE0 : E 0 = 1 := by
    unfold E fpsEval
    rw [tsum_eq_single 0]
    · have hdeg0 : degSet 6 0 = {0} := by
        ext γ; simp only [mem_degSet, Finset.mem_singleton, totalDeg]
        constructor
        · intro h; ext i; exact Finset.sum_eq_zero_iff.mp h i (Finset.mem_univ i)
        · rintro rfl; simp
      unfold homog; rw [hdeg0]; simp [expSeries, expCoeff]
    · intro n hn; unfold homog
      refine Finset.sum_eq_zero fun γ hγ => ?_
      unfold expSeries
      split_ifs with h
      · have hne0 : ¬ (γ 1 = 0 ∧ γ 2 = 0) := by
          intro ⟨h1, h2⟩; rw [mem_degSet] at hγ
          have : totalDeg γ = 0 := by unfold totalDeg; rw [Fin.sum_univ_six]; omega
          omega
        by_cases hq0 : γ 2 = 0
        · by_cases hp0 : γ 1 = 0
          · exact absurd ⟨hp0, hq0⟩ hne0
          · simp [expCoeff, hq0, hp0]
        · rw [Fin.prod_univ_six]; simp [zero_pow hq0]
      · simp
  simp only [Q, hE0, zero_div, neg_zero, Real.exp_zero, mul_one] at hQ_const
  calc E u = E u * Real.exp (-(u / (1 + t * u))) * Real.exp (u / (1 + t * u)) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = 1 * Real.exp (u / (1 + t * u)) := by rw [hQ_const]
    _ = Real.exp (u / (1 + t * u)) := one_mul _

/-! Section 4b: Initial Data FPS, PDE System, Formal Solution, Majorant & Identities -/

def flat4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

lemma flat4_symm (i j : Fin 4) : flat4 i j = flat4 j i := by
  fin_cases i <;> fin_cases j <;> rfl

lemma flat4_mul_flat4 : flat4 * flat4 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [flat4, Matrix.mul_apply, Fin.sum_univ_four]

def f0FPS : FPS 6 := fpsMul (monoFPS (Pi.single 0 1)) expSeries
def f1FPS : FPS 6 := fpsDeriv 2 f0FPS
def f2FPS : FPS 6 := fpsDeriv 2 f1FPS
def f3FPS : FPS 6 := fpsDeriv 2 f2FPS

def q2FPS (i j : Fin 4) : FPS 6 :=
  if i = 0 ∧ j = 0 then (2 : ℝ) • f0FPS
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then (-2 : ℝ) • fpsMul (monoFPS (Pi.single 3 1)) f1FPS
  else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then -fpsMul (monoFPS ![0, 0, 0, 2, 1, 0]) f3FPS
  else if i = 3 ∧ j = 3 then -fpsMul (monoFPS ![0, 0, 0, 2, 0, 0]) f2FPS
  else 0

lemma q2FPS_symm (i j : Fin 4) : q2FPS i j = q2FPS j i := by
  fin_cases i <;> fin_cases j <;> rfl

lemma abs_fpsMul_monoFPS_le {d : ℕ} (δ : MultiIdx d) {f : FPS d} {C R : ℝ}
    (hC : 0 ≤ C) (hR : 1 ≤ R) (hf : ∀ γ, |f γ| ≤ C * R ^ (totalDeg γ)) (γ : MultiIdx d) :
    |fpsMul (monoFPS δ) f γ| ≤ C * R ^ (totalDeg γ) := by
  rw [fpsMul_monoFPS]
  split_ifs with h
  · refine (hf (γ - δ)).trans ?_
    have hdeg : totalDeg (γ - δ) ≤ totalDeg γ := by
      unfold totalDeg; exact Finset.sum_le_sum fun i _ => Nat.sub_le _ _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hdeg) hC
  · rw [abs_zero]; exact mul_nonneg hC (pow_nonneg (zero_le_one.trans hR) _)

lemma abs_fpsDeriv_le {d : ℕ} (α : Fin d) {f : FPS d} {C R : ℝ}
    (hC : 0 ≤ C) (hR : 1 ≤ R) (hf : ∀ γ, |f γ| ≤ C * R ^ (totalDeg γ)) (γ : MultiIdx d) :
    |fpsDeriv α f γ| ≤ (2 * C * R) * (2 * R) ^ (totalDeg γ) := by
  unfold fpsDeriv
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have hdeg : totalDeg (Function.update γ α (γ α + 1)) = totalDeg γ + 1 := by
    have := totalDeg_update γ α (γ α + 1); omega
  have hle : γ α + 1 ≤ totalDeg γ + 1 := by
    have := Finset.single_le_sum (fun i _ => Nat.zero_le (γ i)) (Finset.mem_univ α)
    rw [← totalDeg] at this; omega
  have hpow : ((γ α + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (totalDeg γ + 1) := by
    exact_mod_cast hle.trans (Nat.lt_two_pow_self (n := totalDeg γ + 1)).le
  calc ((γ α + 1 : ℕ) : ℝ) * |f (Function.update γ α (γ α + 1))|
      ≤ (2 : ℝ) ^ (totalDeg γ + 1) * (C * R ^ (totalDeg γ + 1)) := by
        apply mul_le_mul hpow (by rw [← hdeg]; exact hf _) (abs_nonneg _) (by positivity)
    _ = (2 * C * R) * (2 * R) ^ (totalDeg γ) := by
        rw [mul_pow, pow_succ, pow_succ]; ring

lemma abs_f0FPS_le (γ : MultiIdx 6) : |f0FPS γ| ≤ 1 * (2 : ℝ) ^ (totalDeg γ) := by
  unfold f0FPS
  exact abs_fpsMul_monoFPS_le (Pi.single 0 1) zero_le_one (by norm_num)
    (fun δ => by simpa using abs_expSeries_le δ) γ

lemma abs_f1FPS_le (γ : MultiIdx 6) : |f1FPS γ| ≤ 4 * (4 : ℝ) ^ (totalDeg γ) := by
  unfold f1FPS
  have h := abs_fpsDeriv_le 2 zero_le_one (by norm_num) abs_f0FPS_le γ
  norm_num at h; exact h

lemma abs_f2FPS_le (γ : MultiIdx 6) : |f2FPS γ| ≤ 32 * (8 : ℝ) ^ (totalDeg γ) := by
  unfold f2FPS
  have h := abs_fpsDeriv_le 2 (by norm_num) (by norm_num) abs_f1FPS_le γ
  norm_num at h; exact h

lemma abs_f3FPS_le (γ : MultiIdx 6) : |f3FPS γ| ≤ 512 * (16 : ℝ) ^ (totalDeg γ) := by
  unfold f3FPS
  have h := abs_fpsDeriv_le 2 (by norm_num) (by norm_num) abs_f2FPS_le γ
  norm_num at h; exact h

lemma abs_q2FPS_le (i j : Fin 4) (γ : MultiIdx 6) :
    |q2FPS i j γ| ≤ 1024 * (16 : ℝ) ^ (totalDeg γ) := by
  unfold q2FPS
  split_ifs
  · simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 := abs_f0FPS_le γ
    have h2 : (2 : ℝ) ^ (totalDeg γ) ≤ (16 : ℝ) ^ (totalDeg γ) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 16) (totalDeg γ)]
  · simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 := abs_fpsMul_monoFPS_le (Pi.single 3 1) (by norm_num) (by norm_num) abs_f1FPS_le γ
    have h2 : (4 : ℝ) ^ (totalDeg γ) ≤ (16 : ℝ) ^ (totalDeg γ) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 16) (totalDeg γ)]
  · simp only [Pi.neg_apply, abs_neg]
    have h1 := abs_fpsMul_monoFPS_le ![0, 0, 0, 2, 1, 0] (by norm_num) (by norm_num) abs_f3FPS_le γ
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 16) (totalDeg γ)]
  · simp only [Pi.neg_apply, abs_neg]
    have h1 := abs_fpsMul_monoFPS_le ![0, 0, 0, 2, 0, 0] (by norm_num) (by norm_num) abs_f2FPS_le γ
    have h2 : (8 : ℝ) ^ (totalDeg γ) ≤ (16 : ℝ) ^ (totalDeg γ) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 16) (totalDeg γ)]
  · simp

/-! Variable indexing and PDE RHS -/

inductive VarIdx
  | h (i j : Fin 4)
  | v (i j : Fin 4)
  | H (i j : Fin 4)
  | p (α : Fin 3) (i j : Fin 4)
  deriving DecidableEq

def pAt (u : VarIdx → FPS 6) (k i j : Fin 4) : FPS 6 :=
  if h : k.val = 0 then 0 else u (.p ⟨k.val - 1, by omega⟩ i j)

def dpAt (u : VarIdx → FPS 6) (a b i j : Fin 4) : FPS 6 :=
  if ha : a.val = 0 then 0
  else if hb : b.val = 0 then 0
  else fpsDeriv ⟨a.val + 1, by omega⟩ (u (.p ⟨b.val - 1, by omega⟩ i j))

def dHAt (u : VarIdx → FPS 6) (k i j : Fin 4) : FPS 6 :=
  - ∑ m : Fin 4, ∑ n : Fin 4, fpsMul (u (.H i m)) (fpsMul (pAt u k m n) (u (.H n j)))

def gam4At (u : VarIdx → FPS 6) (l i j : Fin 4) : FPS 6 :=
  (1 / 2 : ℝ) • ∑ m : Fin 4, fpsMul (u (.H l m)) (pAt u i j m + pAt u j i m - pAt u m i j)

def ric4At (u : VarIdx → FPS 6) (i j : Fin 4) : FPS 6 :=
  (∑ k : Fin 4, ∑ m : Fin 4,
    (1 / 2 : ℝ) • (fpsMul (dHAt u k k m) (pAt u i j m + pAt u j i m - pAt u m i j) +
      fpsMul (u (.H k m)) (dpAt u k i j m + dpAt u k j i m - dpAt u k m i j))) -
  (∑ a : Fin 4, ∑ b : Fin 4,
    (1 / 2 : ℝ) • (fpsMul (dHAt u i a b) (pAt u j a b) +
      fpsMul (u (.H a b)) ((1 / 2 : ℝ) • (dpAt u i j a b + dpAt u j i a b)))) +
  (∑ k : Fin 4, ∑ l : Fin 4,
    (fpsMul (gam4At u k k l) (gam4At u l i j) - fpsMul (gam4At u k i l) (gam4At u l k j)))

def pdeRHS (u : VarIdx → FPS 6) : VarIdx → FPS 6
  | .h i j => u (.v i j)
  | .p α i j => fpsDeriv ⟨α.val + 2, by omega⟩ (u (.v i j))
  | .H i j => - ∑ m : Fin 4, ∑ n : Fin 4, fpsMul (u (.H i m)) (fpsMul (u (.v m n)) (u (.H n j)))
  | .v i j =>
      (2 : ℝ) • ric4At u i j +
      (∑ m : Fin 4, ∑ n : Fin 4, fpsMul (u (.v i m)) (fpsMul (u (.H m n)) (u (.v n j)))) -
      (1 / 2 : ℝ) • fpsMul (∑ m : Fin 4, ∑ n : Fin 4, fpsMul (u (.H m n)) (u (.v n m))) (u (.v i j))

def initData : VarIdx → FPS 6
  | .h i j => flat4 i j • fpsOne
  | .v i j => q2FPS i j
  | .H i j => flat4 i j • fpsOne
  | .p _ _ _ => 0

def solUpTo : ℕ → VarIdx → FPS 6
  | 0, idx => fun γ => if γ 5 = 0 then initData idx γ else 0
  | k + 1, idx => fun γ =>
      if γ 5 ≤ k then solUpTo k idx γ
      else if γ 5 = k + 1 then
        ((k + 1 : ℕ) : ℝ)⁻¹ * pdeRHS (solUpTo k) idx (Function.update γ 5 k)
      else 0

def sol (idx : VarIdx) : FPS 6 := fun γ => solUpTo (γ 5) idx γ

lemma solUpTo_eq_sol (k : ℕ) (idx : VarIdx) (γ : MultiIdx 6) (h : γ 5 ≤ k) :
    solUpTo k idx γ = sol idx γ := by
  induction k with
  | zero =>
    have h0 : γ 5 = 0 := Nat.le_zero.mp h
    simp [sol, h0]
  | succ k ih =>
    by_cases hle : γ 5 ≤ k
    · unfold solUpTo; rw [if_pos hle]; exact ih hle
    · have heq : γ 5 = k + 1 := by omega
      simp [sol, heq]

lemma fpsMul_congr_le {k : ℕ} {f₁ f₂ g₁ g₂ : FPS 6}
    (hf : ∀ γ, γ 5 ≤ k → f₁ γ = f₂ γ) (hg : ∀ γ, γ 5 ≤ k → g₁ γ = g₂ γ)
    {γ : MultiIdx 6} (hγ : γ 5 ≤ k) :
    fpsMul f₁ g₁ γ = fpsMul f₂ g₂ γ := by
  unfold fpsMul
  refine Finset.sum_congr rfl fun γ₁ hγ₁ => ?_
  have h1 : γ₁ 5 ≤ k := (Finset.mem_Iic.mp hγ₁ 5).trans hγ
  have h2 : (γ - γ₁) 5 ≤ k := (Nat.sub_le _ _).trans hγ
  rw [hf γ₁ h1, hg (γ - γ₁) h2]

lemma fpsDeriv_congr_le {k : ℕ} {α : Fin 6} (hα : α ≠ 5) {f₁ f₂ : FPS 6}
    (hf : ∀ γ, γ 5 ≤ k → f₁ γ = f₂ γ) {γ : MultiIdx 6} (hγ : γ 5 ≤ k) :
    fpsDeriv α f₁ γ = fpsDeriv α f₂ γ := by
  unfold fpsDeriv
  have h5 : Function.update γ α (γ α + 1) 5 ≤ k := by
    rw [Function.update_of_ne (Ne.symm hα)]; exact hγ
  rw [hf _ h5]

lemma pAt_congr_le {k : ℕ} {u₁ u₂ : VarIdx → FPS 6}
    (hu : ∀ idx γ, γ 5 ≤ k → u₁ idx γ = u₂ idx γ)
    (a i j : Fin 4) {γ : MultiIdx 6} (hγ : γ 5 ≤ k) :
    pAt u₁ a i j γ = pAt u₂ a i j γ := by
  unfold pAt
  split_ifs
  · rfl
  · exact hu _ γ hγ

lemma dpAt_congr_le {k : ℕ} {u₁ u₂ : VarIdx → FPS 6}
    (hu : ∀ idx γ, γ 5 ≤ k → u₁ idx γ = u₂ idx γ)
    (a b i j : Fin 4) {γ : MultiIdx 6} (hγ : γ 5 ≤ k) :
    dpAt u₁ a b i j γ = dpAt u₂ a b i j γ := by
  unfold dpAt
  split_ifs with ha hb
  · rfl
  · rfl
  · exact fpsDeriv_congr_le (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (fun δ hδ => hu _ δ hδ) hγ

lemma dHAt_congr_le {k : ℕ} {u₁ u₂ : VarIdx → FPS 6}
    (hu : ∀ idx γ, γ 5 ≤ k → u₁ idx γ = u₂ idx γ)
    (a i j : Fin 4) {γ : MultiIdx 6} (hγ : γ 5 ≤ k) :
    dHAt u₁ a i j γ = dHAt u₂ a i j γ := by
  unfold dHAt
  simp only [Pi.neg_apply, Finset.sum_apply]; congr 1
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  exact fpsMul_congr_le (fun δ hδ => hu _ δ hδ)
    (fun δ hδ => fpsMul_congr_le (fun e he => pAt_congr_le hu a m n he) (fun e he => hu _ e he) hδ) hγ

lemma gam4At_congr_le {k : ℕ} {u₁ u₂ : VarIdx → FPS 6}
    (hu : ∀ idx γ, γ 5 ≤ k → u₁ idx γ = u₂ idx γ)
    (l i j : Fin 4) {γ : MultiIdx 6} (hγ : γ 5 ≤ k) :
    gam4At u₁ l i j γ = gam4At u₂ l i j γ := by
  unfold gam4At
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]; congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  exact fpsMul_congr_le (fun δ hδ => hu _ δ hδ)
    (fun δ hδ => by
      simp only [Pi.add_apply, Pi.sub_apply]
      rw [pAt_congr_le hu i j m hδ, pAt_congr_le hu j i m hδ, pAt_congr_le hu m i j hδ]) hγ

lemma ric4At_congr_le {k : ℕ} {u₁ u₂ : VarIdx → FPS 6}
    (hu : ∀ idx γ, γ 5 ≤ k → u₁ idx γ = u₂ idx γ)
    (i j : Fin 4) {γ : MultiIdx 6} (hγ : γ 5 ≤ k) :
    ric4At u₁ i j γ = ric4At u₂ i j γ := by
  have ht1 : (∑ a : Fin 4, ∑ m : Fin 4,
      (1 / 2 : ℝ) * (fpsMul (dHAt u₁ a a m) (pAt u₁ i j m + pAt u₁ j i m - pAt u₁ m i j) γ +
        fpsMul (u₁ (.H a m)) (dpAt u₁ a i j m + dpAt u₁ a j i m - dpAt u₁ a m i j) γ)) =
      ∑ a : Fin 4, ∑ m : Fin 4,
      (1 / 2 : ℝ) * (fpsMul (dHAt u₂ a a m) (pAt u₂ i j m + pAt u₂ j i m - pAt u₂ m i j) γ +
        fpsMul (u₂ (.H a m)) (dpAt u₂ a i j m + dpAt u₂ a j i m - dpAt u₂ a m i j) γ) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => ?_
    have h1 : fpsMul (dHAt u₁ a a m) (pAt u₁ i j m + pAt u₁ j i m - pAt u₁ m i j) γ =
        fpsMul (dHAt u₂ a a m) (pAt u₂ i j m + pAt u₂ j i m - pAt u₂ m i j) γ :=
      fpsMul_congr_le (fun δ hδ => dHAt_congr_le hu a a m hδ)
        (fun δ hδ => by
          simp only [Pi.add_apply, Pi.sub_apply]
          rw [pAt_congr_le hu i j m hδ, pAt_congr_le hu j i m hδ, pAt_congr_le hu m i j hδ]) hγ
    have h2 : fpsMul (u₁ (.H a m)) (dpAt u₁ a i j m + dpAt u₁ a j i m - dpAt u₁ a m i j) γ =
        fpsMul (u₂ (.H a m)) (dpAt u₂ a i j m + dpAt u₂ a j i m - dpAt u₂ a m i j) γ :=
      fpsMul_congr_le (fun δ hδ => hu _ δ hδ)
        (fun δ hδ => by
          simp only [Pi.add_apply, Pi.sub_apply]
          rw [dpAt_congr_le hu a i j m hδ, dpAt_congr_le hu a j i m hδ, dpAt_congr_le hu a m i j hδ]) hγ
    rw [h1, h2]
  have ht2 : (∑ a : Fin 4, ∑ b : Fin 4,
      (1 / 2 : ℝ) * (fpsMul (dHAt u₁ i a b) (pAt u₁ j a b) γ +
        fpsMul (u₁ (.H a b)) ((1 / 2 : ℝ) • (dpAt u₁ i j a b + dpAt u₁ j i a b)) γ)) =
      ∑ a : Fin 4, ∑ b : Fin 4,
      (1 / 2 : ℝ) * (fpsMul (dHAt u₂ i a b) (pAt u₂ j a b) γ +
        fpsMul (u₂ (.H a b)) ((1 / 2 : ℝ) • (dpAt u₂ i j a b + dpAt u₂ j i a b)) γ) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have h1 := fpsMul_congr_le (fun δ hδ => dHAt_congr_le hu i a b hδ) (fun δ hδ => pAt_congr_le hu j a b hδ) hγ
    have h2 : fpsMul (u₁ (.H a b)) ((1 / 2 : ℝ) • (dpAt u₁ i j a b + dpAt u₁ j i a b)) γ =
        fpsMul (u₂ (.H a b)) ((1 / 2 : ℝ) • (dpAt u₂ i j a b + dpAt u₂ j i a b)) γ :=
      fpsMul_congr_le (fun δ hδ => hu _ δ hδ)
        (fun δ hδ => by
          simp only [Pi.smul_apply, Pi.add_apply]
          rw [dpAt_congr_le hu i j a b hδ, dpAt_congr_le hu j i a b hδ]) hγ
    rw [h1, h2]
  have ht3 : (∑ a : Fin 4, ∑ l : Fin 4,
      (fpsMul (gam4At u₁ a a l) (gam4At u₁ l i j) γ - fpsMul (gam4At u₁ a i l) (gam4At u₁ l a j) γ)) =
      ∑ a : Fin 4, ∑ l : Fin 4,
      (fpsMul (gam4At u₂ a a l) (gam4At u₂ l i j) γ - fpsMul (gam4At u₂ a i l) (gam4At u₂ l a j) γ) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
    have h1 := fpsMul_congr_le (fun δ hδ => gam4At_congr_le hu a a l hδ) (fun δ hδ => gam4At_congr_le hu l i j hδ) hγ
    have h2 := fpsMul_congr_le (fun δ hδ => gam4At_congr_le hu a i l hδ) (fun δ hδ => gam4At_congr_le hu l a j hδ) hγ
    rw [h1, h2]
  unfold ric4At
  simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [ht1, ht2, ht3]

lemma pdeRHS_congr_le {k : ℕ} {u₁ u₂ : VarIdx → FPS 6}
    (hu : ∀ idx γ, γ 5 ≤ k → u₁ idx γ = u₂ idx γ)
    (idx : VarIdx) {γ : MultiIdx 6} (hγ : γ 5 ≤ k) :
    pdeRHS u₁ idx γ = pdeRHS u₂ idx γ := by
  cases idx with
  | h i j => exact hu _ γ hγ
  | p α i j =>
    exact fpsDeriv_congr_le (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (fun δ hδ => hu _ δ hδ) hγ
  | H i j =>
    unfold pdeRHS; simp only [Pi.neg_apply, Finset.sum_apply]; congr 1
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    exact fpsMul_congr_le (fun δ hδ => hu _ δ hδ)
      (fun δ hδ => fpsMul_congr_le (fun e he => hu _ e he) (fun e he => hu _ e he) hδ) hγ
  | v i j =>
    have h1 := ric4At_congr_le hu i j hγ
    have h2 : (∑ m : Fin 4, ∑ n : Fin 4, fpsMul (u₁ (.v i m)) (fpsMul (u₁ (.H m n)) (u₁ (.v n j))) γ) =
        ∑ m : Fin 4, ∑ n : Fin 4, fpsMul (u₂ (.v i m)) (fpsMul (u₂ (.H m n)) (u₂ (.v n j))) γ :=
      Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ =>
        fpsMul_congr_le (fun δ hδ => hu _ δ hδ)
          (fun δ hδ => fpsMul_congr_le (fun e he => hu _ e he) (fun e he => hu _ e he) hδ) hγ
    have h3 : fpsMul (∑ m : Fin 4, ∑ n : Fin 4, fpsMul (u₁ (.H m n)) (u₁ (.v n m))) (u₁ (.v i j)) γ =
        fpsMul (∑ m : Fin 4, ∑ n : Fin 4, fpsMul (u₂ (.H m n)) (u₂ (.v n m))) (u₂ (.v i j)) γ :=
      fpsMul_congr_le (fun δ hδ => by
        simp only [Finset.sum_apply]
        exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ =>
          fpsMul_congr_le (fun e he => hu _ e he) (fun e he => hu _ e he) hδ)
        (fun δ hδ => hu _ δ hδ) hγ
    unfold pdeRHS
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    rw [h1, h2, h3]

lemma sol_pde (idx : VarIdx) : fpsDeriv 5 (sol idx) = pdeRHS sol idx := by
  ext γ
  set k := γ 5
  have h5 : Function.update γ 5 (k + 1) 5 = k + 1 := by simp
  have hupd : Function.update (Function.update γ 5 (k + 1)) 5 k = γ := by
    ext i; by_cases hi : i = 5
    · subst hi; simp [k]
    · simp [Function.update_of_ne hi]
  have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  calc fpsDeriv 5 (sol idx) γ
      = ((k + 1 : ℕ) : ℝ) * solUpTo (k + 1) idx (Function.update γ 5 (k + 1)) := by
          unfold fpsDeriv; conv_lhs => unfold sol; rw [h5]
    _ = ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ)⁻¹ * pdeRHS (solUpTo k) idx γ) := by
          congr 1; unfold solUpTo
          rw [if_neg (by omega : ¬ (Function.update γ 5 (k + 1) 5 ≤ k)), if_pos h5, hupd]
    _ = pdeRHS (solUpTo k) idx γ := by rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    _ = pdeRHS sol idx γ := pdeRHS_congr_le (fun idx' δ hδ => solUpTo_eq_sol k idx' δ hδ) idx le_rfl

lemma sol_at_zero (idx : VarIdx) (γ : MultiIdx 6) (h : γ 5 = 0) :
    sol idx γ = initData idx γ := by
  simp [sol, h, solUpTo]

/-! Majorant Bound for `sol` -/

def majM : ℝ := 1024
def majR : ℝ := 64
def majL : ℝ := (10 : ℝ) ^ 15
def majW : Fin 6 → ℝ := ![majR, majR, majR, majR, majR, majL]

def W_maj : FPS 6 := liftFPS majW (fun n => majM * gSeq n)
def D_maj : FPS 6 := liftFPS majW gDerivSeq

lemma majW_nonneg (i : Fin 6) : 0 ≤ majW i := by
  fin_cases i <;> norm_num [majW, majR, majL]

lemma W_maj_le_D_maj (γ : MultiIdx 6) : W_maj γ ≤ (2 * majM) * D_maj γ := by
  have h1 : (2 * majM) * D_maj γ = liftFPS majW (fun n => (2 * majM) * gDerivSeq n) γ := by
    rw [← liftFPS_smul]; rfl
  rw [h1]
  refine liftFPS_mono majW_nonneg (fun n => ?_) γ
  have := gSeq_le_two_gDeriv n
  have hM : 0 ≤ majM := by norm_num [majM]
  nlinarith

lemma fpsMul_W_maj_le (γ : MultiIdx 6) : fpsMul W_maj W_maj γ ≤ (4 * majM) * W_maj γ := by
  unfold W_maj
  rw [liftFPS_mul]
  have h1 : (4 * majM) * liftFPS majW (fun n => majM * gSeq n) γ =
      liftFPS majW (fun n => (4 * majM) * (majM * gSeq n)) γ := by
    dsimp only [liftFPS]; ring
  rw [h1]
  refine liftFPS_mono majW_nonneg (fun n => ?_) γ
  have hconv := gSeq_conv_le n
  have hsum : ∑ j ∈ Finset.range (n + 1), (majM * gSeq j) * (majM * gSeq (n - j)) =
      majM ^ 2 * ∑ j ∈ Finset.range (n + 1), gSeq j * gSeq (n - j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  have hM : 0 ≤ majM ^ 2 := by positivity
  nlinarith

lemma fpsMul_W_maj_D_maj_le (γ : MultiIdx 6) :
    fpsMul W_maj D_maj γ ≤ (2 * majM) * D_maj γ := by
  unfold W_maj D_maj
  rw [liftFPS_mul]
  have h1 : (2 * majM) * liftFPS majW gDerivSeq γ =
      liftFPS majW (fun n => (2 * majM) * gDerivSeq n) γ := by
    dsimp only [liftFPS]; ring
  rw [h1]
  refine liftFPS_mono majW_nonneg (fun n => ?_) γ
  have hconv := gSeq_mul_gDeriv_le n
  have hsum : ∑ j ∈ Finset.range (n + 1), (majM * gSeq j) * gDerivSeq (n - j) =
      majM * ∑ j ∈ Finset.range (n + 1), gSeq j * gDerivSeq (n - j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  have hM : 0 ≤ majM := by norm_num [majM]
  nlinarith

lemma fpsDeriv_W_maj_space (α : Fin 6) (hα : α ≠ 5) :
    fpsDeriv α W_maj = (majM * majR) • D_maj := by
  unfold W_maj D_maj
  rw [liftFPS_deriv, liftFPS_smul]
  have hw : majW α = majR := by fin_cases α <;> first | contradiction | rfl
  rw [hw]
  congr 1; ext n; simp only [gDerivSeq, gSeq, Nat.succ_ne_zero, ↓reduceIte]; ring

lemma fpsDeriv_W_maj_time : fpsDeriv 5 W_maj = (majM * majL) • D_maj := by
  unfold W_maj D_maj
  rw [liftFPS_deriv, liftFPS_smul]
  have hw : majW 5 = majL := rfl
  rw [hw]
  congr 1; ext n; simp only [gDerivSeq, gSeq, Nat.succ_ne_zero, ↓reduceIte]; ring

lemma D_maj_nonneg (γ : MultiIdx 6) : 0 ≤ D_maj γ :=
  liftFPS_nonneg majW_nonneg gDerivSeq_nonneg γ

lemma W_maj_nonneg (γ : MultiIdx 6) : 0 ≤ W_maj γ :=
  liftFPS_nonneg majW_nonneg (fun n => mul_nonneg (by norm_num [majM]) (gSeq_nonneg n)) γ

lemma sol_majorized_step (k : ℕ) :
    ∀ idx γ, γ 5 ≤ k → |sol idx γ| ≤ W_maj γ := by
  induction k with
  | zero =>
    intro idx γ hγ
    have h0 : γ 5 = 0 := Nat.le_zero.mp hγ
    rw [sol_at_zero idx γ h0]
    -- Show |initData idx γ| ≤ 1024 * 16^(totalDeg γ) ≤ W_maj γ
    have hinit : |initData idx γ| ≤ 1024 * (16 : ℝ) ^ (totalDeg γ) := by
      cases idx with
      | h i j =>
        simp only [initData, fpsOne, Pi.smul_apply, smul_eq_mul]
        split_ifs with hγ0
        · rw [mul_one, hγ0]
          have hfl : |flat4 i j| ≤ 1 := by fin_cases i <;> fin_cases j <;> norm_num [flat4]
          have hdeg0 : totalDeg (0 : MultiIdx 6) = 0 := by simp [totalDeg]
          rw [hdeg0]; linarith
        · simp
      | H i j =>
        simp only [initData, fpsOne, Pi.smul_apply, smul_eq_mul]
        split_ifs with hγ0
        · rw [mul_one, hγ0]
          have hfl : |flat4 i j| ≤ 1 := by fin_cases i <;> fin_cases j <;> norm_num [flat4]
          have hdeg0 : totalDeg (0 : MultiIdx 6) = 0 := by simp [totalDeg]
          rw [hdeg0]; linarith
        · simp
      | v i j => exact abs_q2FPS_le i j γ
      | p _ _ _ => simp [initData]
    refine hinit.trans ?_
    dsimp only [W_maj, liftFPS]
    have hprod : (∏ i : Fin 6, (majW i) ^ (γ i)) = majR ^ (totalDeg γ) := by
      have hsub : ∏ i : Fin 6, (majW i) ^ (γ i) = ∏ i : Fin 6, majR ^ (γ i) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        fin_cases i <;> first | rfl | (simp [h0])
      rw [hsub, Finset.prod_pow_eq_pow_sum]; rfl
    rw [hprod]
    cases hdeg : totalDeg γ with
    | zero =>
      have hγ0 : γ = 0 := by
        ext i; have := Finset.single_le_sum (fun j _ => Nat.zero_le (γ j)) (Finset.mem_univ i)
        rw [← totalDeg, hdeg] at this; simp only [Pi.zero_apply]; omega
      subst hγ0; norm_num [majM, majR, gSeq, multCoeff, totalDeg]
    | succ m =>
      have hcat : (1 / 4 : ℝ) ^ (m + 1) ≤ gSeq (m + 1) := by
        simpa [gSeq] using cat_ge_pow (m + 1) (by omega)
      have hmc : 1 ≤ multCoeff γ := multCoeff_ge_one γ
      have hpow : (16 : ℝ) ^ (m + 1) = (1 / 4 : ℝ) ^ (m + 1) * majR ^ (m + 1) := by
        rw [← mul_pow]; norm_num [majR]
      rw [hpow]
      have h1 : (1 / 4 : ℝ) ^ (m + 1) * 1 ≤ gSeq (m + 1) * multCoeff γ :=
        mul_le_mul hcat hmc zero_le_one (gSeq_nonneg _)
      have h2 : 1024 * ((1 / 4 : ℝ) ^ (m + 1) * majR ^ (m + 1)) =
          majM * ((1 / 4 : ℝ) ^ (m + 1) * 1) * majR ^ (m + 1) := by norm_num [majM]; ring
      rw [h2]
      have h3 : majM * ((1 / 4 : ℝ) ^ (m + 1) * 1) ≤ majM * (gSeq (m + 1) * multCoeff γ) :=
        mul_le_mul_of_nonneg_left h1 (by norm_num [majM])
      have h4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg (by norm_num [majR] : (0 : ℝ) ≤ majR) (m + 1))
      linarith
  | succ k ih =>
    intro idx γ hγ
    by_cases hle : γ 5 ≤ k
    · exact ih idx γ hle
    · have h5 : γ 5 = k + 1 := by omega
      set γ' := Function.update γ 5 k
      have hγ' : γ' 5 ≤ k := by simp [γ']
      have hupd : Function.update γ' 5 (γ' 5 + 1) = γ := by
        ext i; by_cases hi : i = 5
        · subst hi; simp [γ', h5]
        · simp [γ', Function.update_of_ne hi]
      have hpde := congrFun (sol_pde idx) γ'
      unfold fpsDeriv at hpde
      have hγ'5 : γ' 5 = k := by simp [γ']
      rw [hupd, hγ'5] at hpde
      have hstep_maj : |pdeRHS sol idx γ'| ≤ (majM * majL) * D_maj γ' := by
        let P : MultiIdx 6 → Prop := fun δ => δ 5 ≤ k
        have hdown : ∀ δ δ₁, P δ → δ₁ ≤ δ → P δ₁ ∧ P (δ - δ₁) := fun δ δ₁ hδ hle =>
          ⟨(hle 5).trans hδ, (Nat.sub_le _ _).trans hδ⟩
        have hstep_sp : ∀ α : Fin 6, α ≠ 5 → ∀ δ, P δ → P (Function.update δ α (δ α + 1)) :=
          fun α hα δ hδ => by simpa [P, Function.update_of_ne (Ne.symm hα)] using hδ
        have hsol : ∀ idx', MajorizesLe P W_maj (sol idx') := fun idx' δ hδ => ih idx' δ hδ
        have hp_maj : ∀ a i j, MajorizesLe P W_maj (pAt sol a i j) := by
          intro a i j δ hδ; unfold pAt; split_ifs
          · simp [W_maj_nonneg]
          · exact hsol _ δ hδ
        have hdp_maj : ∀ a b i j, MajorizesLe P ((majM * majR) • D_maj) (dpAt sol a b i j) := by
          intro a b i j δ hδ; unfold dpAt; split_ifs with ha hb
          · simp only [Pi.zero_apply, abs_zero, Pi.smul_apply, smul_eq_mul]
            exact mul_nonneg (by norm_num [majM, majR]) (D_maj_nonneg δ)
          · simp only [Pi.zero_apply, abs_zero, Pi.smul_apply, smul_eq_mul]
            exact mul_nonneg (by norm_num [majM, majR]) (D_maj_nonneg δ)
          · have hne : (⟨a.val + 1, by omega⟩ : Fin 6) ≠ 5 := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            have := (hsol (.p ⟨b.val - 1, by omega⟩ i j)).deriv (hstep_sp _ hne) δ hδ
            rwa [fpsDeriv_W_maj_space _ hne] at this
        have hW2 : ∀ δ, fpsMul W_maj W_maj δ ≤ (4 * majM) * W_maj δ := fpsMul_W_maj_le
        have hW3 : ∀ δ, fpsMul W_maj (fpsMul W_maj W_maj) δ ≤ (16 * majM ^ 2) * W_maj δ := by
          intro δ
          have h1 : fpsMul W_maj (fpsMul W_maj W_maj) δ ≤ fpsMul W_maj ((4 * majM) • W_maj) δ := by
            unfold fpsMul
            refine Finset.sum_le_sum fun δ₁ _ =>
              mul_le_mul_of_nonneg_left (hW2 _) (W_maj_nonneg _)
          rw [fpsMul_smul] at h1
          have h2 := mul_le_mul_of_nonneg_left (hW2 δ) (by norm_num [majM] : 0 ≤ 4 * majM)
          simp only [Pi.smul_apply, smul_eq_mul] at h1
          linarith
        have hWD : ∀ δ, fpsMul W_maj ((majM * majR) • D_maj) δ ≤ (2 * majM ^ 2 * majR) * D_maj δ := by
          intro δ
          rw [fpsMul_smul]; simp only [Pi.smul_apply, smul_eq_mul]
          have := mul_le_mul_of_nonneg_left (fpsMul_W_maj_D_maj_le δ) (by norm_num [majM, majR] : 0 ≤ majM * majR)
          linarith
        have hdH_maj : ∀ a i j, MajorizesLe P ((256 * majM ^ 2) • W_maj) (dHAt sol a i j) := by
          intro a i j
          unfold dHAt
          refine (MajorizesLe.sum fun m _ => MajorizesLe.sum fun n _ =>
            (hsol _).mul hdown ((hp_maj a m n).mul hdown (hsol _))).neg.le fun δ _ => ?_
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          calc ∑ _m : Fin 4, ∑ _n : Fin 4, fpsMul W_maj (fpsMul W_maj W_maj) δ
              ≤ ∑ _m : Fin 4, ∑ _n : Fin 4, (16 * majM ^ 2) * W_maj δ :=
                Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hW3 δ
            _ = (256 * majM ^ 2) * W_maj δ := by simp; ring
        have hgam_maj : ∀ l i j, MajorizesLe P ((24 * majM) • W_maj) (gam4At sol l i j) := by
          intro l i j
          unfold gam4At
          have hinner : ∀ m : Fin 4, MajorizesLe P ((3 : ℝ) • fpsMul W_maj W_maj)
              (fpsMul (sol (.H l m)) (pAt sol i j m + pAt sol j i m - pAt sol m i j)) := by
            intro m
            have h3 : MajorizesLe P ((3 : ℝ) • W_maj) (pAt sol i j m + pAt sol j i m - pAt sol m i j) :=
              (((hp_maj i j m).add (hp_maj j i m)).sub (hp_maj m i j)).le fun δ _ => by
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring_nf; rfl
            simpa [fpsMul_smul] using (hsol _).mul hdown h3
          refine ((MajorizesLe.sum fun m _ => hinner m).smul (1 / 2)).le fun δ _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          have hsum : ∑ _m : Fin 4, (3 : ℝ) * fpsMul W_maj W_maj δ ≤ ∑ _m : Fin 4, (3 : ℝ) * ((4 * majM) * W_maj δ) :=
            Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (hW2 δ) (by norm_num)
          have hcard : (∑ _m : Fin 4, (3 : ℝ) * ((4 * majM) * W_maj δ)) = 48 * majM * W_maj δ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; ring
          linarith
        cases idx with
        | h i j =>
          have h1 := (hsol (.v i j) γ' hγ').trans (W_maj_le_D_maj γ')
          have h2 : (2 * majM) * D_maj γ' ≤ (majM * majL) * D_maj γ' :=
            mul_le_mul_of_nonneg_right (by norm_num [majM, majL]) (D_maj_nonneg γ')
          exact h1.trans h2
        | p α i j =>
          have hne : (⟨α.val + 2, by omega⟩ : Fin 6) ≠ 5 := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have h1 := (hsol (.v i j)).deriv (hstep_sp _ hne) γ' hγ'
          rw [fpsDeriv_W_maj_space _ hne] at h1
          simp only [Pi.smul_apply, smul_eq_mul] at h1
          have h2 : (majM * majR) * D_maj γ' ≤ (majM * majL) * D_maj γ' :=
            mul_le_mul_of_nonneg_right (by norm_num [majM, majR, majL]) (D_maj_nonneg γ')
          exact h1.trans h2
        | H i j =>
          have h1 : MajorizesLe P ((256 * majM ^ 2) • W_maj) (pdeRHS sol (.H i j)) := by
            unfold pdeRHS
            refine (MajorizesLe.sum fun m _ => MajorizesLe.sum fun n _ =>
              (hsol _).mul hdown ((hsol _).mul hdown (hsol _))).neg.le fun δ _ => ?_
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            calc ∑ _m : Fin 4, ∑ _n : Fin 4, fpsMul W_maj (fpsMul W_maj W_maj) δ
                ≤ ∑ _m : Fin 4, ∑ _n : Fin 4, (16 * majM ^ 2) * W_maj δ :=
                  Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hW3 δ
              _ = (256 * majM ^ 2) * W_maj δ := by simp; ring
          have h2 := h1 γ' hγ'
          simp only [Pi.smul_apply, smul_eq_mul] at h2
          have h3 := mul_le_mul_of_nonneg_left (W_maj_le_D_maj γ') (by norm_num [majM] : 0 ≤ 256 * majM ^ 2)
          have h4 : (512 * majM ^ 3) * D_maj γ' ≤ (majM * majL) * D_maj γ' :=
            mul_le_mul_of_nonneg_right (by norm_num [majM, majL]) (D_maj_nonneg γ')
          linarith
        | v i j =>
          -- Bound ric4At
          have hric : |ric4At sol i j γ'| ≤ (212992 * majM ^ 4 + 64 * majM ^ 2 * majR) * D_maj γ' := by
            have ht1 : MajorizesLe P ((49152 * majM ^ 4 + 48 * majM ^ 2 * majR) • D_maj)
                (∑ a : Fin 4, ∑ m : Fin 4, (1 / 2 : ℝ) •
                  (fpsMul (dHAt sol a a m) (pAt sol i j m + pAt sol j i m - pAt sol m i j) +
                   fpsMul (sol (.H a m)) (dpAt sol a i j m + dpAt sol a j i m - dpAt sol a m i j))) := by
              have hterm : ∀ a m : Fin 4, MajorizesLe P ((3072 * majM ^ 4 + 3 * majM ^ 2 * majR) • D_maj)
                  ((1 / 2 : ℝ) • (fpsMul (dHAt sol a a m) (pAt sol i j m + pAt sol j i m - pAt sol m i j) +
                   fpsMul (sol (.H a m)) (dpAt sol a i j m + dpAt sol a j i m - dpAt sol a m i j))) := by
                intro a m
                have hp3 : MajorizesLe P ((3 : ℝ) • W_maj) (pAt sol i j m + pAt sol j i m - pAt sol m i j) :=
                  (((hp_maj i j m).add (hp_maj j i m)).sub (hp_maj m i j)).le fun δ _ => by
                    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring_nf; rfl
                have hdp3 : MajorizesLe P ((3 : ℝ) • ((majM * majR) • D_maj))
                    (dpAt sol a i j m + dpAt sol a j i m - dpAt sol a m i j) :=
                  (((hdp_maj a i j m).add (hdp_maj a j i m)).sub (hdp_maj a m i j)).le fun δ _ => by
                    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring_nf; rfl
                have ha1 := (hdH_maj a a m).mul hdown hp3
                have ha2 := (hsol (.H a m)).mul hdown hdp3
                refine ((ha1.add ha2).smul (1 / 2)).le fun δ _ => ?_
                simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, smul_fpsMul, fpsMul_smul,
                  abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
                have hW2d := hW2 δ
                have hWDd' : fpsMul W_maj D_maj δ ≤ 2 * majM * D_maj δ := fpsMul_W_maj_D_maj_le δ
                have hWd := W_maj_le_D_maj δ
                have h1 : 256 * majM ^ 2 * (3 * fpsMul W_maj W_maj δ) ≤
                    256 * majM ^ 2 * (3 * (4 * majM * W_maj δ)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW2d (by norm_num)) (by positivity)
                have h2 : 256 * majM ^ 2 * (3 * (4 * majM * W_maj δ)) ≤
                    256 * majM ^ 2 * (3 * (4 * majM * (2 * majM * D_maj δ))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWd (by norm_num [majM])) (by norm_num)) (by positivity)
                have h3 : majM * majR * fpsMul W_maj D_maj δ ≤ majM * majR * (2 * majM * D_maj δ) :=
                  mul_le_mul_of_nonneg_left hWDd' (by norm_num [majM, majR])
                linarith
              refine (MajorizesLe.sum fun a _ => MajorizesLe.sum fun m _ => hterm a m).le fun δ _ => ?_
              simp only [Finset.sum_apply]
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, Pi.smul_apply, smul_eq_mul, Nat.cast_ofNat]
              linarith
            have ht2 : MajorizesLe P ((16384 * majM ^ 4 + 16 * majM ^ 2 * majR) • D_maj)
                (∑ a : Fin 4, ∑ b : Fin 4, (1 / 2 : ℝ) •
                  (fpsMul (dHAt sol i a b) (pAt sol j a b) +
                   fpsMul (sol (.H a b)) ((1 / 2 : ℝ) • (dpAt sol i j a b + dpAt sol j i a b)))) := by
              have hterm : ∀ a b : Fin 4, MajorizesLe P ((1024 * majM ^ 4 + majM ^ 2 * majR) • D_maj)
                  ((1 / 2 : ℝ) • (fpsMul (dHAt sol i a b) (pAt sol j a b) +
                   fpsMul (sol (.H a b)) ((1 / 2 : ℝ) • (dpAt sol i j a b + dpAt sol j i a b)))) := by
                intro a b
                have hdp2 : MajorizesLe P ((majM * majR) • D_maj)
                    ((1 / 2 : ℝ) • (dpAt sol i j a b + dpAt sol j i a b)) :=
                  (((hdp_maj i j a b).add (hdp_maj j i a b)).smul (1 / 2)).le fun δ _ => by
                    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply,
                      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring_nf; rfl
                have ha1 := (hdH_maj i a b).mul hdown (hp_maj j a b)
                have ha2 := (hsol (.H a b)).mul hdown hdp2
                refine ((ha1.add ha2).smul (1 / 2)).le fun δ _ => ?_
                simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, smul_fpsMul,
                  abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
                have hW2d := hW2 δ
                have hWDd := hWD δ
                have hWd := W_maj_le_D_maj δ
                have h1 : 256 * majM ^ 2 * fpsMul W_maj W_maj δ ≤
                    256 * majM ^ 2 * (4 * majM * W_maj δ) :=
                  mul_le_mul_of_nonneg_left hW2d (by positivity)
                have h2 : 256 * majM ^ 2 * (4 * majM * W_maj δ) ≤
                    256 * majM ^ 2 * (4 * majM * (2 * majM * D_maj δ)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWd (by norm_num [majM])) (by positivity)
                linarith
              refine (MajorizesLe.sum fun a _ => MajorizesLe.sum fun b _ => hterm a b).le fun δ _ => ?_
              simp only [Finset.sum_apply]
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, Pi.smul_apply, smul_eq_mul, Nat.cast_ofNat]
              linarith
            have ht3 : MajorizesLe P ((147456 * majM ^ 4) • D_maj)
                (∑ a : Fin 4, ∑ l : Fin 4,
                  (fpsMul (gam4At sol a a l) (gam4At sol l i j) - fpsMul (gam4At sol a i l) (gam4At sol l a j))) := by
              have hterm : ∀ a l : Fin 4, MajorizesLe P ((9216 * majM ^ 4) • D_maj)
                  (fpsMul (gam4At sol a a l) (gam4At sol l i j) - fpsMul (gam4At sol a i l) (gam4At sol l a j)) := by
                intro a l
                have ha1 := (hgam_maj a a l).mul hdown (hgam_maj l i j)
                have ha2 := (hgam_maj a i l).mul hdown (hgam_maj l a j)
                refine (ha1.sub ha2).le fun δ _ => ?_
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_fpsMul, fpsMul_smul]
                have hW2d := hW2 δ
                have hWd := W_maj_le_D_maj δ
                have h1 : 24 * majM * (24 * majM * fpsMul W_maj W_maj δ) ≤
                    24 * majM * (24 * majM * (4 * majM * W_maj δ)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW2d (by norm_num [majM])) (by norm_num [majM])
                have h2 : 24 * majM * (24 * majM * (4 * majM * W_maj δ)) ≤
                    24 * majM * (24 * majM * (4 * majM * (2 * majM * D_maj δ))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWd (by norm_num [majM])) (by norm_num [majM])) (by norm_num [majM])
                linarith
              refine (MajorizesLe.sum fun a _ => MajorizesLe.sum fun l _ => hterm a l).le fun δ _ => ?_
              simp only [Finset.sum_apply]
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, Pi.smul_apply, smul_eq_mul, Nat.cast_ofNat]
              linarith
            have htot := ((ht1.sub ht2).add ht3) γ' hγ'
            change |ric4At sol i j γ'| ≤ _ at htot
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at htot
            linarith
          have hvHv : |∑ m : Fin 4, ∑ n : Fin 4, fpsMul (sol (.v i m)) (fpsMul (sol (.H m n)) (sol (.v n j))) γ'| ≤
              (512 * majM ^ 3) * D_maj γ' := by
            have h1 : MajorizesLe P ((256 * majM ^ 2) • W_maj)
                (∑ m : Fin 4, ∑ n : Fin 4, fpsMul (sol (.v i m)) (fpsMul (sol (.H m n)) (sol (.v n j)))) := by
              refine (MajorizesLe.sum fun m _ => MajorizesLe.sum fun n _ =>
                (hsol _).mul hdown ((hsol _).mul hdown (hsol _))).le fun δ _ => ?_
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              calc ∑ _m : Fin 4, ∑ _n : Fin 4, fpsMul W_maj (fpsMul W_maj W_maj) δ
                  ≤ ∑ _m : Fin 4, ∑ _n : Fin 4, (16 * majM ^ 2) * W_maj δ :=
                    Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hW3 δ
                _ = (256 * majM ^ 2) * W_maj δ := by simp; ring
            have h2 := h1 γ' hγ'
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
            have h3 := mul_le_mul_of_nonneg_left (W_maj_le_D_maj γ') (by norm_num [majM] : 0 ≤ 256 * majM ^ 2)
            linarith
          have htrv : |((1 / 2 : ℝ) • fpsMul (∑ m : Fin 4, ∑ n : Fin 4, fpsMul (sol (.H m n)) (sol (.v n m))) (sol (.v i j))) γ'| ≤
              (256 * majM ^ 3) * D_maj γ' := by
            have htr : MajorizesLe P ((64 * majM) • W_maj)
                (∑ m : Fin 4, ∑ n : Fin 4, fpsMul (sol (.H m n)) (sol (.v n m))) := by
              refine (MajorizesLe.sum fun m _ => MajorizesLe.sum fun n _ => (hsol _).mul hdown (hsol _)).le fun δ _ => ?_
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              calc ∑ _m : Fin 4, ∑ _n : Fin 4, fpsMul W_maj W_maj δ
                  ≤ ∑ _m : Fin 4, ∑ _n : Fin 4, (4 * majM) * W_maj δ :=
                    Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hW2 δ
                _ = (64 * majM) * W_maj δ := by simp; ring
            have h1 := ((htr.mul hdown (hsol (.v i j))).smul (1 / 2)) γ' hγ'
            simp only [Pi.smul_apply, smul_eq_mul, smul_fpsMul,
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1
            have hW2d := hW2 γ'
            have hWd := W_maj_le_D_maj γ'
            have hM : 0 ≤ majM := by norm_num [majM]
            simp only [Pi.smul_apply, smul_eq_mul]
            calc |1 / 2 * fpsMul (∑ m : Fin 4, ∑ n : Fin 4, fpsMul (sol (.H m n)) (sol (.v n m))) (sol (.v i j)) γ'|
                ≤ 1 / 2 * (64 * majM * fpsMul W_maj W_maj γ') := h1
              _ ≤ 1 / 2 * (64 * majM * (4 * majM * W_maj γ')) := by nlinarith
              _ ≤ 1 / 2 * (64 * majM * (4 * majM * (2 * majM * D_maj γ'))) := by
                  have hM2 : 0 ≤ 128 * majM ^ 2 := by positivity
                  linarith [mul_le_mul_of_nonneg_left hWd hM2]
              _ = (256 * majM ^ 3) * D_maj γ' := by ring
          unfold pdeRHS
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hvHv htrv ⊢
          have habs : |(2 * ric4At sol i j γ' + ∑ m, ∑ n, fpsMul (sol (.v i m)) (fpsMul (sol (.H m n)) (sol (.v n j))) γ') -
              1 / 2 * fpsMul (∑ m, ∑ n, fpsMul (sol (.H m n)) (sol (.v n m))) (sol (.v i j)) γ'| ≤
              2 * |ric4At sol i j γ'| + |∑ m, ∑ n, fpsMul (sol (.v i m)) (fpsMul (sol (.H m n)) (sol (.v n j))) γ'| +
              |1 / 2 * fpsMul (∑ m, ∑ n, fpsMul (sol (.H m n)) (sol (.v n m))) (sol (.v i j)) γ'| := by
            have h1 := abs_sub (2 * ric4At sol i j γ' + ∑ m, ∑ n, fpsMul (sol (.v i m)) (fpsMul (sol (.H m n)) (sol (.v n j))) γ')
              (1 / 2 * fpsMul (∑ m, ∑ n, fpsMul (sol (.H m n)) (sol (.v n m))) (sol (.v i j)) γ')
            have h2 := abs_add_le (2 * ric4At sol i j γ') (∑ m, ∑ n, fpsMul (sol (.v i m)) (fpsMul (sol (.H m n)) (sol (.v n j))) γ')
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h2
            linarith
          have hbig : 2 * (212992 * majM ^ 4 + 64 * majM ^ 2 * majR) + 512 * majM ^ 3 + 256 * majM ^ 3 ≤ majM * majL := by
            norm_num [majM, majR, majL]
          have hfin := mul_le_mul_of_nonneg_right hbig (D_maj_nonneg γ')
          linarith
      -- Conclude |sol idx γ| ≤ W_maj γ from hpde and hstep_maj
      have hW_deriv := congrFun fpsDeriv_W_maj_time γ'
      unfold fpsDeriv at hW_deriv
      rw [hupd, hγ'5] at hW_deriv
      simp only [Pi.smul_apply, smul_eq_mul] at hW_deriv
      have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have habs_lhs : ((k + 1 : ℕ) : ℝ) * |sol idx γ| = |pdeRHS sol idx γ'| := by
        rw [← hpde, abs_mul, abs_of_pos hpos]
      have hle_final : ((k + 1 : ℕ) : ℝ) * |sol idx γ| ≤ ((k + 1 : ℕ) : ℝ) * W_maj γ := by
        rw [habs_lhs, hW_deriv]; exact hstep_maj
      exact le_of_mul_le_mul_left hle_final hpos

lemma sol_hasGeoBound (idx : VarIdx) : HasGeoBound (sol idx) majM (5 * majR + majL) := by
  have hsum : ∑ i : Fin 6, majW i = 5 * majR + majL := by
    rw [Fin.sum_univ_six]; simp [majW]; ring
  have hWpos : 0 < ∑ i : Fin 6, majW i := by rw [hsum]; norm_num [majR, majL]
  have hgb := HasGeoBound.of_majorizes_liftFPS (by norm_num [majM]) hWpos
    (fun γ _ => sol_majorized_step (γ 5) idx γ le_rfl)
  rwa [hsum] at hgb

/-! Formal Algebraic Identities on `sol`: Symmetry, `p = ∂ h`, and `H * h = I` -/

lemma fpsMul_sum_left {d : ℕ} {ι : Type*} (s : Finset ι) (F : ι → FPS d) (G : FPS d) :
    fpsMul (∑ a ∈ s, F a) G = ∑ a ∈ s, fpsMul (F a) G := by
  ext γ; unfold fpsMul; simp only [Finset.sum_apply, Finset.sum_mul]; exact Finset.sum_comm

lemma fpsMul_sum_right {d : ℕ} {ι : Type*} (s : Finset ι) (F : FPS d) (G : ι → FPS d) :
    fpsMul F (∑ a ∈ s, G a) = ∑ a ∈ s, fpsMul F (G a) := by
  ext γ; unfold fpsMul; simp only [Finset.sum_apply, Finset.mul_sum]; exact Finset.sum_comm

lemma ric4At_symm_le {k : ℕ} (u : VarIdx → FPS 6)
    (hH : ∀ δ, δ 5 ≤ k → ∀ i j, u (.H i j) δ = u (.H j i) δ)
    (hp : ∀ δ, δ 5 ≤ k → ∀ α i j, u (.p α i j) δ = u (.p α j i) δ)
    (i j : Fin 4) {γ' : MultiIdx 6} (hγ' : γ' 5 ≤ k) :
    ric4At u i j γ' = ric4At u j i γ' := by
  have hp_sym : ∀ a i j δ, δ 5 ≤ k → pAt u a i j δ = pAt u a j i δ := by
    intro a i j δ hδ; unfold pAt
    split_ifs
    · rfl
    · exact hp δ hδ _ i j
  have hdp_sym : ∀ a b i j δ, δ 5 ≤ k → dpAt u a b i j δ = dpAt u a b j i δ := by
    intro a b i j δ hδ; unfold dpAt
    split_ifs with ha hb
    · rfl
    · rfl
    · unfold fpsDeriv
      have hne5 : (⟨a.val + 1, by omega⟩ : Fin 6) ≠ 5 := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have h5' : Function.update δ ⟨a.val + 1, by omega⟩ (δ ⟨a.val + 1, by omega⟩ + 1) 5 ≤ k := by
        rw [Function.update_of_ne (Ne.symm hne5)]; exact hδ
      rw [hp _ h5' _ i j]
  have hgam_sym : ∀ l i j δ, δ 5 ≤ k → gam4At u l i j δ = gam4At u l j i δ := by
    intro l i j δ hδ; unfold gam4At
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]; congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    refine fpsMul_congr_le (fun _ _ => rfl) (fun e he => ?_) hδ
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [hp_sym m i j e he]; ring
  unfold ric4At; simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : (∑ a : Fin 4, ∑ m : Fin 4, (1 / 2 : ℝ) *
      (fpsMul (dHAt u a a m) (pAt u i j m + pAt u j i m - pAt u m i j) γ' +
       fpsMul (u (.H a m)) (dpAt u a i j m + dpAt u a j i m - dpAt u a m i j) γ')) =
      ∑ a : Fin 4, ∑ m : Fin 4, (1 / 2 : ℝ) *
      (fpsMul (dHAt u a a m) (pAt u j i m + pAt u i j m - pAt u m j i) γ' +
       fpsMul (u (.H a m)) (dpAt u a j i m + dpAt u a i j m - dpAt u a m j i) γ') := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => ?_
    congr 1; congr 1
    · exact fpsMul_congr_le (fun _ _ => rfl) (fun e he => by
        simp only [Pi.add_apply, Pi.sub_apply]; rw [hp_sym m i j e he]; ring) hγ'
    · exact fpsMul_congr_le (fun _ _ => rfl) (fun e he => by
        simp only [Pi.add_apply, Pi.sub_apply]; rw [hdp_sym a m i j e he]; ring) hγ'
  have h2 : (∑ a : Fin 4, ∑ b : Fin 4, (1 / 2 : ℝ) *
      (fpsMul (dHAt u i a b) (pAt u j a b) γ' +
       fpsMul (u (.H a b)) ((1 / 2 : ℝ) • (dpAt u i j a b + dpAt u j i a b)) γ')) =
      ∑ a : Fin 4, ∑ b : Fin 4, (1 / 2 : ℝ) *
      (fpsMul (dHAt u j a b) (pAt u i a b) γ' +
       fpsMul (u (.H a b)) ((1 / 2 : ℝ) • (dpAt u j i a b + dpAt u i j a b)) γ') := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · have hexp : ∀ r s : Fin 4,
          (∑ a : Fin 4, ∑ b : Fin 4, (1 / 2 : ℝ) * fpsMul (dHAt u r a b) (pAt u s a b) γ') =
          -(1 / 2 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4,
            fpsMul (fpsMul (u (.H a m)) (pAt u r m n)) (fpsMul (u (.H n b)) (pAt u s a b)) γ' := by
        intro r s
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hdH_pt : fpsMul (dHAt u r a b) (pAt u s a b) γ' =
            - ∑ m : Fin 4, ∑ n : Fin 4,
              fpsMul (fpsMul (u (.H a m)) (pAt u r m n)) (fpsMul (u (.H n b)) (pAt u s a b)) γ' := by
          unfold dHAt
          rw [neg_fpsMul]; simp only [Pi.neg_apply]; congr 1
          have hL1 : ∀ (F : Fin 4 → FPS 6) (G : FPS 6), fpsMul (∑ m : Fin 4, F m) G γ' = ∑ m : Fin 4, fpsMul (F m) G γ' :=
            fun F G => by rw [fpsMul_sum_left]; simp only [Finset.sum_apply]
          rw [hL1]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [hL1]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [fpsMul_assoc, fpsMul_assoc, ← fpsMul_assoc (u (.H a m)) (pAt u r m n)]
        rw [hdH_pt]; ring
      rw [hexp i j, hexp j i]
      apply congrArg (fun z : ℝ => -(1 / 2 : ℝ) * z)
      have hswap : ∀ F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ,
          (∑ a, ∑ b, ∑ m, ∑ n, F a b m n) = ∑ m, ∑ n, ∑ a, ∑ b, F a b m n := by
        intro F
        calc ∑ a, ∑ b, ∑ m, ∑ n, F a b m n
            = ∑ a, ∑ m, ∑ b, ∑ n, F a b m n := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ m, ∑ a, ∑ b, ∑ n, F a b m n := Finset.sum_comm
          _ = ∑ m, ∑ a, ∑ n, ∑ b, F a b m n := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ m, ∑ n, ∑ a, ∑ b, F a b m n := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hswap]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ =>
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hrearr : ∀ A B C D : FPS 6, fpsMul (fpsMul A B) (fpsMul C D) = fpsMul (fpsMul A C) (fpsMul B D) := by
        intro A B C D
        rw [fpsMul_assoc, ← fpsMul_assoc B C D, fpsMul_comm B C, fpsMul_assoc C B D, ← fpsMul_assoc]
      calc fpsMul (fpsMul (u (.H a m)) (pAt u i m n)) (fpsMul (u (.H n b)) (pAt u j a b)) γ'
          = fpsMul (fpsMul (u (.H a m)) (u (.H n b))) (fpsMul (pAt u i m n) (pAt u j a b)) γ' := by rw [hrearr]
        _ = fpsMul (fpsMul (u (.H m a)) (u (.H b n))) (fpsMul (pAt u i m n) (pAt u j a b)) γ' :=
            fpsMul_congr_le
              (fun e he => fpsMul_congr_le (fun d hd => hH d hd a m) (fun d hd => hH d hd n b) he)
              (fun _ _ => rfl) hγ'
        _ = fpsMul (fpsMul (u (.H m a)) (u (.H b n))) (fpsMul (pAt u j a b) (pAt u i m n)) γ' := by
            rw [fpsMul_comm (pAt u i m n) (pAt u j a b)]
        _ = fpsMul (fpsMul (u (.H m a)) (pAt u j a b)) (fpsMul (u (.H b n)) (pAt u i m n)) γ' := by rw [hrearr]
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [add_comm (dpAt u i j a b)]
  have h3 : (∑ a : Fin 4, ∑ l : Fin 4,
      (fpsMul (gam4At u a a l) (gam4At u l i j) γ' - fpsMul (gam4At u a i l) (gam4At u l a j) γ')) =
      ∑ a : Fin 4, ∑ l : Fin 4,
      (fpsMul (gam4At u a a l) (gam4At u l j i) γ' - fpsMul (gam4At u a j l) (gam4At u l a i) γ') := by
    simp_rw [Finset.sum_sub_distrib]
    refine congrArg₂ (· - ·) ?_ ?_
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ =>
        fpsMul_congr_le (fun _ _ => rfl) (fun e he => hgam_sym l i j e he) hγ'
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
      rw [fpsMul_comm]
      exact fpsMul_congr_le (fun e he => hgam_sym a l j e he)
        (fun e he => hgam_sym l i a e he) hγ'
  rw [h1, h2, h3]

lemma sol_symm_step (k : ℕ) :
    ∀ γ, γ 5 ≤ k →
      (∀ i j, sol (.h i j) γ = sol (.h j i) γ) ∧
      (∀ i j, sol (.v i j) γ = sol (.v j i) γ) ∧
      (∀ i j, sol (.H i j) γ = sol (.H j i) γ) ∧
      (∀ α i j, sol (.p α i j) γ = sol (.p α j i) γ) := by
  induction k with
  | zero =>
    intro γ hγ
    have h0 : γ 5 = 0 := Nat.le_zero.mp hγ
    refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_, fun α i j => ?_⟩
    · simp [sol_at_zero _ _ h0, initData, flat4_symm]
    · simp [sol_at_zero _ _ h0, initData, q2FPS_symm]
    · simp [sol_at_zero _ _ h0, initData, flat4_symm]
    · simp [sol_at_zero _ _ h0, initData]
  | succ k ih =>
    intro γ hγ
    by_cases hle : γ 5 ≤ k
    · exact ih γ hle
    · have h5 : γ 5 = k + 1 := by omega
      set γ' := Function.update γ 5 k
      have hγ' : γ' 5 ≤ k := by simp [γ']
      have hupd : Function.update γ' 5 (γ' 5 + 1) = γ := by
        ext i; by_cases hi : i = 5
        · subst hi; simp [γ', h5]
        · simp [γ', Function.update_of_ne hi]
      have hγ'5 : γ' 5 = k := by simp [γ']
      have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hstep : ∀ idx, ((k + 1 : ℕ) : ℝ) * sol idx γ = pdeRHS sol idx γ' := fun idx => by
        have := congrFun (sol_pde idx) γ'
        unfold fpsDeriv at this; rwa [hupd, hγ'5] at this
      refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_, fun α i j => ?_⟩
      · apply mul_left_cancel₀ hne; rw [hstep, hstep]; exact (ih γ' hγ').2.1 i j
      · apply mul_left_cancel₀ hne; rw [hstep, hstep]
        unfold pdeRHS; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
        have hvHv : (∑ m : Fin 4, ∑ n : Fin 4, fpsMul (sol (.v i m)) (fpsMul (sol (.H m n)) (sol (.v n j))) γ') =
            ∑ m : Fin 4, ∑ n : Fin 4, fpsMul (sol (.v j m)) (fpsMul (sol (.H m n)) (sol (.v n i))) γ' := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
          calc fpsMul (sol (.v i n)) (fpsMul (sol (.H n m)) (sol (.v m j))) γ'
              = fpsMul (fpsMul (sol (.v i n)) (sol (.H n m))) (sol (.v m j)) γ' := by rw [fpsMul_assoc]
            _ = fpsMul (sol (.v m j)) (fpsMul (sol (.H n m)) (sol (.v i n))) γ' := by
                  rw [fpsMul_comm, fpsMul_comm (sol (.v i n))]
            _ = fpsMul (sol (.v j m)) (fpsMul (sol (.H m n)) (sol (.v n i))) γ' :=
                  fpsMul_congr_le (fun e he => (ih e he).2.1 m j)
                    (fun e he => fpsMul_congr_le (fun d hd => (ih d hd).2.2.1 n m)
                      (fun d hd => (ih d hd).2.1 i n) he) hγ'
        have htr : fpsMul (∑ m : Fin 4, ∑ n : Fin 4, fpsMul (sol (.H m n)) (sol (.v n m))) (sol (.v i j)) γ' =
            fpsMul (∑ m : Fin 4, ∑ n : Fin 4, fpsMul (sol (.H m n)) (sol (.v n m))) (sol (.v j i)) γ' :=
          fpsMul_congr_le (fun _ _ => rfl) (fun e he => (ih e he).2.1 i j) hγ'
        have hric : ric4At sol i j γ' = ric4At sol j i γ' :=
          ric4At_symm_le sol (fun δ hδ => (ih δ hδ).2.2.1) (fun δ hδ => (ih δ hδ).2.2.2) i j hγ'
        rw [hric, hvHv, htr]
      · apply mul_left_cancel₀ hne; rw [hstep, hstep]
        unfold pdeRHS; simp only [Pi.neg_apply, Finset.sum_apply]; congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
        calc fpsMul (sol (.H i n)) (fpsMul (sol (.v n m)) (sol (.H m j))) γ'
            = fpsMul (fpsMul (sol (.H i n)) (sol (.v n m))) (sol (.H m j)) γ' := by rw [fpsMul_assoc]
          _ = fpsMul (sol (.H m j)) (fpsMul (sol (.v n m)) (sol (.H i n))) γ' := by
                rw [fpsMul_comm, fpsMul_comm (sol (.H i n))]
          _ = fpsMul (sol (.H j m)) (fpsMul (sol (.v m n)) (sol (.H n i))) γ' :=
                fpsMul_congr_le (fun e he => (ih e he).2.2.1 m j)
                  (fun e he => fpsMul_congr_le (fun d hd => (ih d hd).2.1 n m)
                    (fun d hd => (ih d hd).2.2.1 i n) he) hγ'
      · apply mul_left_cancel₀ hne; rw [hstep, hstep]
        simp only [pdeRHS, fpsDeriv]
        have hne5 : (⟨α.val + 2, by omega⟩ : Fin 6) ≠ 5 := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have h5' : Function.update γ' ⟨α.val + 2, by omega⟩ (γ' ⟨α.val + 2, by omega⟩ + 1) 5 ≤ k := by
          rw [Function.update_of_ne (Ne.symm hne5)]; exact hγ'
        rw [(ih _ h5').2.1 i j]

lemma sol_p_eq_deriv (α : Fin 3) (i j : Fin 4) :
    sol (.p α i j) = fpsDeriv ⟨α.val + 2, by omega⟩ (sol (.h i j)) := by
  ext γ
  cases hk : γ 5 with
  | zero =>
    rw [sol_at_zero _ _ hk]
    simp only [initData, Pi.zero_apply]
    unfold fpsDeriv
    have hne5 : (⟨α.val + 2, by omega⟩ : Fin 6) ≠ 5 := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have h5' : Function.update γ ⟨α.val + 2, by omega⟩ (γ ⟨α.val + 2, by omega⟩ + 1) 5 = 0 := by
      rw [Function.update_of_ne (Ne.symm hne5)]; exact hk
    rw [sol_at_zero _ _ h5']
    have hne0 : Function.update γ ⟨α.val + 2, by omega⟩ (γ ⟨α.val + 2, by omega⟩ + 1) ≠ 0 := by
      intro h0
      have := congrFun h0 ⟨α.val + 2, by omega⟩
      simp at this
    simp [initData, fpsOne, hne0]
  | succ k =>
    set γ' := Function.update γ 5 k
    have hupd : Function.update γ' 5 (γ' 5 + 1) = γ := by
      ext m; by_cases hm : m = 5
      · subst hm; simp [γ', hk]
      · simp [γ', Function.update_of_ne hm]
    have hγ'5 : γ' 5 = k := by simp [γ']
    have hp1 := congrFun (sol_pde (.p α i j)) γ'
    have hp2 := congrFun (congrArg (fpsDeriv ⟨α.val + 2, by omega⟩) (sol_pde (.h i j))) γ'
    rw [fpsDeriv_comm] at hp2
    have heq : fpsDeriv 5 (sol (.p α i j)) γ' = fpsDeriv 5 (fpsDeriv ⟨α.val + 2, by omega⟩ (sol (.h i j))) γ' := by
      rw [hp1, hp2]; rfl
    unfold fpsDeriv at heq
    rw [hupd, hγ'5] at heq
    have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    exact mul_left_cancel₀ hne heq

lemma fpsMul_sub_right {d : ℕ} (f g h : FPS d) :
    fpsMul f (g - h) = fpsMul f g - fpsMul f h := by
  ext e; simp [fpsMul, mul_sub, Finset.sum_sub_distrib]

lemma mat_inv_ode_ident (H v h : Fin 4 → Fin 4 → FPS 6) (i j : Fin 4) :
    (∑ m : Fin 4, (fpsMul (- ∑ a : Fin 4, ∑ b : Fin 4, fpsMul (H i a) (fpsMul (v a b) (H b m))) (h m j) +
      fpsMul (H i m) (v m j))) =
    ∑ a : Fin 4, ∑ b : Fin 4, fpsMul (fpsMul (H i a) (v a b))
      ((if b = j then fpsOne else 0) - ∑ m : Fin 4, fpsMul (H b m) (h m j)) := by
  ext δ
  simp only [Finset.sum_apply, Pi.add_apply]
  have hpart1 : (∑ m : Fin 4, fpsMul (- ∑ a : Fin 4, ∑ b : Fin 4, fpsMul (H i a) (fpsMul (v a b) (H b m))) (h m j) δ) =
      - ∑ a : Fin 4, ∑ b : Fin 4, fpsMul (fpsMul (H i a) (v a b)) (∑ m : Fin 4, fpsMul (H b m) (h m j)) δ := by
    have hstep_m : ∀ m : Fin 4,
        fpsMul (- ∑ a : Fin 4, ∑ b : Fin 4, fpsMul (H i a) (fpsMul (v a b) (H b m))) (h m j) δ =
        - ∑ a : Fin 4, ∑ b : Fin 4, fpsMul (fpsMul (H i a) (v a b)) (fpsMul (H b m) (h m j)) δ := by
      intro m
      rw [neg_fpsMul, fpsMul_sum_left]; simp only [Pi.neg_apply, Finset.sum_apply]; congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [fpsMul_sum_left]; simp only [Finset.sum_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [fpsMul_assoc, fpsMul_assoc, ← fpsMul_assoc (H i a) (v a b)]
    simp_rw [hstep_m, Finset.sum_neg_distrib]
    congr 1
    calc ∑ m : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, fpsMul (fpsMul (H i a) (v a b)) (fpsMul (H b m) (h m j)) δ
        = ∑ a : Fin 4, ∑ m : Fin 4, ∑ b : Fin 4, fpsMul (fpsMul (H i a) (v a b)) (fpsMul (H b m) (h m j)) δ :=
          Finset.sum_comm
      _ = ∑ a : Fin 4, ∑ b : Fin 4, ∑ m : Fin 4, fpsMul (fpsMul (H i a) (v a b)) (fpsMul (H b m) (h m j)) δ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a : Fin 4, ∑ b : Fin 4, fpsMul (fpsMul (H i a) (v a b)) (∑ m : Fin 4, fpsMul (H b m) (h m j)) δ :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
            rw [fpsMul_sum_right]; simp only [Finset.sum_apply]
  have hpart2 : (∑ m : Fin 4, fpsMul (H i m) (v m j) δ) =
      ∑ a : Fin 4, ∑ b : Fin 4, fpsMul (fpsMul (H i a) (v a b)) (if b = j then fpsOne else 0) δ := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single j]
    · simp [fpsMul_one]
    · intro b _ hbj; simp [hbj, fpsMul_zero]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  have hrhs : (∑ a : Fin 4, ∑ b : Fin 4, fpsMul (fpsMul (H i a) (v a b))
        ((if b = j then fpsOne else 0) - ∑ m : Fin 4, fpsMul (H b m) (h m j)) δ) =
      (∑ a : Fin 4, ∑ b : Fin 4, fpsMul (fpsMul (H i a) (v a b)) (if b = j then fpsOne else 0) δ) -
      (∑ a : Fin 4, ∑ b : Fin 4, fpsMul (fpsMul (H i a) (v a b)) (∑ m : Fin 4, fpsMul (H b m) (h m j)) δ) := by
    simp_rw [fpsMul_sub_right, Pi.sub_apply, Finset.sum_sub_distrib]
  rw [Finset.sum_add_distrib, hpart1, hpart2, hrhs]; ring

lemma sol_H_mul_h_step (k : ℕ) :
    ∀ γ, γ 5 ≤ k → ∀ i j : Fin 4,
      (∑ m : Fin 4, fpsMul (sol (.H i m)) (sol (.h m j))) γ = (if i = j then fpsOne else 0) γ := by
  let D : Fin 4 → Fin 4 → FPS 6 := fun i j =>
    (if i = j then fpsOne else 0) - ∑ m : Fin 4, fpsMul (sol (.H i m)) (sol (.h m j))
  suffices hD : ∀ γ, γ 5 ≤ k → ∀ i j : Fin 4, D i j γ = 0 by
    intro γ hγ i j; have := hD γ hγ i j; simp only [D, Pi.sub_apply] at this; linarith
  induction k with
  | zero =>
    intro γ hγ i j
    have h0 : γ 5 = 0 := Nat.le_zero.mp hγ
    simp only [D, Pi.sub_apply, Finset.sum_apply]
    have hmul : ∀ m : Fin 4, fpsMul (sol (.H i m)) (sol (.h m j)) γ =
        (flat4 i m * flat4 m j) * fpsOne γ := by
      intro m
      have heq : fpsMul (sol (.H i m)) (sol (.h m j)) γ =
          fpsMul (flat4 i m • fpsOne) (flat4 m j • fpsOne) γ :=
        fpsMul_congr_le (fun δ hδ => sol_at_zero _ δ (Nat.le_zero.mp hδ))
          (fun δ hδ => sol_at_zero _ δ (Nat.le_zero.mp hδ)) hγ
      rw [heq, smul_fpsMul, fpsMul_smul, fpsMul_one]
      simp [mul_assoc]
    simp_rw [hmul, ← Finset.sum_mul]
    have hfl : ∑ m : Fin 4, flat4 i m * flat4 m j = if i = j then 1 else 0 := by
      have := congrFun (congrFun flat4_mul_flat4 i) j
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    rw [hfl]
    split_ifs <;> simp
  | succ k ih =>
    intro γ hγ i j
    by_cases hle : γ 5 ≤ k
    · exact ih γ hle i j
    · have h5 : γ 5 = k + 1 := by omega
      set γ' := Function.update γ 5 k
      have hγ' : γ' 5 ≤ k := by simp [γ']
      have hupd : Function.update γ' 5 (γ' 5 + 1) = γ := by
        ext r; by_cases hr : r = 5
        · subst hr; simp [γ', h5]
        · simp [γ', Function.update_of_ne hr]
      have hγ'5 : γ' 5 = k := by simp [γ']
      have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hdD : fpsDeriv 5 (D i j) =
          - ∑ a : Fin 4, ∑ b : Fin 4, fpsMul (fpsMul (sol (.H i a)) (sol (.v a b))) (D b j) := by
        have hd_one : fpsDeriv 5 (if i = j then (fpsOne : FPS 6) else 0) = 0 := by
          ext δ; split_ifs <;> unfold fpsDeriv
          · have hne0 : Function.update δ 5 (δ 5 + 1) ≠ 0 := by
              intro h; have := congrFun h 5; simp at this
            simp [fpsOne, hne0]
          · simp
        have hd_sum : fpsDeriv 5 (∑ m : Fin 4, fpsMul (sol (.H i m)) (sol (.h m j))) =
            ∑ m : Fin 4, (fpsMul (fpsDeriv 5 (sol (.H i m))) (sol (.h m j)) +
              fpsMul (sol (.H i m)) (fpsDeriv 5 (sol (.h m j)))) := by
          ext δ
          simp only [fpsDeriv, Finset.sum_apply, Pi.add_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          have := congrFun (fpsDeriv_mul 5 (sol (.H i m)) (sol (.h m j))) δ
          simpa [fpsDeriv] using this
        have hsub : fpsDeriv 5 (D i j) =
            fpsDeriv 5 (if i = j then (fpsOne : FPS 6) else 0) -
            fpsDeriv 5 (∑ m : Fin 4, fpsMul (sol (.H i m)) (sol (.h m j))) := by
          ext δ; simp [D, fpsDeriv, mul_sub]
        rw [hsub, hd_one, zero_sub, hd_sum]
        congr 1
        have hrew : (∑ m : Fin 4, (fpsMul (fpsDeriv 5 (sol (.H i m))) (sol (.h m j)) +
            fpsMul (sol (.H i m)) (fpsDeriv 5 (sol (.h m j))))) =
            ∑ m : Fin 4, (fpsMul (- ∑ a : Fin 4, ∑ b : Fin 4,
              fpsMul (sol (.H i a)) (fpsMul (sol (.v a b)) (sol (.H b m)))) (sol (.h m j)) +
              fpsMul (sol (.H i m)) (sol (.v m j))) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [sol_pde (.H i m), sol_pde (.h m j)]; rfl
        rw [hrew]
        exact mat_inv_ode_ident (fun a b => sol (.H a b)) (fun a b => sol (.v a b)) (fun a b => sol (.h a b)) i j
      have hval := congrFun hdD γ'
      unfold fpsDeriv at hval
      rw [hupd, hγ'5] at hval
      have hrhs_zero : (- ∑ a : Fin 4, ∑ b : Fin 4,
          fpsMul (fpsMul (sol (.H i a)) (sol (.v a b))) (D b j)) γ' = 0 := by
        simp only [Pi.neg_apply, Finset.sum_apply, neg_eq_zero]
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        unfold fpsMul
        refine Finset.sum_eq_zero fun δ₁ hδ₁ => ?_
        have hsub : (γ' - δ₁) 5 ≤ k := (Nat.sub_le _ _).trans hγ'
        rw [ih (γ' - δ₁) hsub b j, mul_zero]
      rw [hrhs_zero] at hval
      exact (mul_eq_zero.mp hval).resolve_left hne

lemma sol_H_mul_h (i j : Fin 4) :
    ∑ m : Fin 4, fpsMul (sol (.H i m)) (sol (.h m j)) = if i = j then fpsOne else 0 := by
  ext γ; exact sol_H_mul_h_step (γ 5) γ le_rfl i j

/-! Section 5: Formal Ricci Identities, Evaluation on Ball, and Proof of H1 -/

lemma sol_h_symm (i j : Fin 4) : sol (.h i j) = sol (.h j i) := by
  ext γ; exact (sol_symm_step (γ 5) γ le_rfl).1 i j

lemma sol_v_symm (i j : Fin 4) : sol (.v i j) = sol (.v j i) := by
  ext γ; exact (sol_symm_step (γ 5) γ le_rfl).2.1 i j

lemma sol_H_symm (i j : Fin 4) : sol (.H i j) = sol (.H j i) := by
  ext γ; exact (sol_symm_step (γ 5) γ le_rfl).2.2.1 i j

lemma sol_p_symm (α : Fin 3) (i j : Fin 4) : sol (.p α i j) = sol (.p α j i) := by
  ext γ; exact (sol_symm_step (γ 5) γ le_rfl).2.2.2 α i j

lemma pAt_symm (k i j : Fin 4) : pAt sol k i j = pAt sol k j i := by
  unfold pAt
  split_ifs
  · rfl
  · exact sol_p_symm _ i j

lemma sol_h_mul_H (i j : Fin 4) :
    ∑ m : Fin 4, fpsMul (sol (.h i m)) (sol (.H m j)) = if i = j then fpsOne else 0 := by
  have h1 := sol_H_mul_h j i
  have h2 : (∑ m : Fin 4, fpsMul (sol (.h i m)) (sol (.H m j))) =
      ∑ m : Fin 4, fpsMul (sol (.H j m)) (sol (.h m i)) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [fpsMul_comm, sol_H_symm m j, sol_h_symm i m]
  rw [h2, h1]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

lemma fpsDeriv_add {d : ℕ} (α : Fin d) (f g : FPS d) :
    fpsDeriv α (f + g) = fpsDeriv α f + fpsDeriv α g := by
  ext γ; simp [fpsDeriv, mul_add]

lemma fpsDeriv_sub {d : ℕ} (α : Fin d) (f g : FPS d) :
    fpsDeriv α (f - g) = fpsDeriv α f - fpsDeriv α g := by
  ext γ; simp [fpsDeriv, mul_sub]

lemma fpsDeriv_smul {d : ℕ} (α : Fin d) (c : ℝ) (f : FPS d) :
    fpsDeriv α (c • f) = c • fpsDeriv α f := by
  ext γ; simp [fpsDeriv]; ring

lemma fpsDeriv_sum {d : ℕ} {ι : Type*} (s : Finset ι) (α : Fin d) (f : ι → FPS d) :
    fpsDeriv α (∑ a ∈ s, f a) = ∑ a ∈ s, fpsDeriv α (f a) := by
  ext γ; simp [fpsDeriv, Finset.mul_sum]

lemma fpsDeriv_zero {d : ℕ} (α : Fin d) : fpsDeriv α (0 : FPS d) = 0 := by
  ext γ; simp [fpsDeriv]

lemma fpsDeriv_one {d : ℕ} (α : Fin d) : fpsDeriv α (fpsOne : FPS d) = 0 := by
  ext γ; unfold fpsDeriv fpsOne
  have hne : Function.update γ α (γ α + 1) ≠ 0 := by
    intro h; have := congrFun h α; simp at this
  simp [hne]

lemma pAt_eq_deriv (k : Fin 4) (hk : k.val ≠ 0) (i j : Fin 4) :
    pAt sol k i j = fpsDeriv ⟨k.val + 1, by omega⟩ (sol (.h i j)) := by
  unfold pAt
  rw [dif_neg hk, sol_p_eq_deriv]
  have hidx : (⟨k.val - 1 + 2, by omega⟩ : Fin 6) = ⟨k.val + 1, by omega⟩ := by
    ext; dsimp; omega
  rw [hidx]

lemma dpAt_comm (a b i j : Fin 4) : dpAt sol a b i j = dpAt sol b a i j := by
  unfold dpAt
  split_ifs with ha hb hb'
  · rfl
  · rfl
  · rfl
  · have h1 := sol_p_eq_deriv ⟨b.val - 1, by omega⟩ i j
    have h2 := sol_p_eq_deriv ⟨a.val - 1, by omega⟩ i j
    have ha_eq : (⟨a.val - 1 + 2, by omega⟩ : Fin 6) = ⟨a.val + 1, by omega⟩ := by ext; dsimp; omega
    have hb_eq : (⟨b.val - 1 + 2, by omega⟩ : Fin 6) = ⟨b.val + 1, by omega⟩ := by ext; dsimp; omega
    rw [h1, h2, ha_eq, hb_eq, fpsDeriv_comm]

lemma sol_deriv_H (k : Fin 4) (hk : k.val ≠ 0) (i l : Fin 4) :
    fpsDeriv ⟨k.val + 1, by omega⟩ (sol (.H i l)) = dHAt sol k i l := by
  let α : Fin 6 := ⟨k.val + 1, by omega⟩
  have hdiff : ∀ j : Fin 4,
      ∑ m : Fin 4, (fpsMul (fpsDeriv α (sol (.H i m))) (sol (.h m j)) +
        fpsMul (sol (.H i m)) (pAt sol k m j)) = 0 := by
    intro j
    have h0 := congrArg (fpsDeriv α) (sol_H_mul_h i j)
    have hrhs : fpsDeriv α (if i = j then (fpsOne : FPS 6) else 0) = 0 := by
      split_ifs <;> [exact fpsDeriv_one α; exact fpsDeriv_zero α]
    rw [fpsDeriv_sum, hrhs] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [fpsDeriv_mul, pAt_eq_deriv k hk m j]
  -- Multiply hdiff j on the right by sol (.H j l) and sum over j
  have hsum : ∑ j : Fin 4, fpsMul (∑ m : Fin 4, (fpsMul (fpsDeriv α (sol (.H i m))) (sol (.h m j)) +
      fpsMul (sol (.H i m)) (pAt sol k m j))) (sol (.H j l)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hdiff j, zero_fpsMul]
  ext γ
  have hval := congrFun hsum γ
  simp only [Finset.sum_apply, Pi.zero_apply] at hval
  have hexp : (∑ j : Fin 4, fpsMul (∑ m : Fin 4, (fpsMul (fpsDeriv α (sol (.H i m))) (sol (.h m j)) +
      fpsMul (sol (.H i m)) (pAt sol k m j))) (sol (.H j l)) γ) =
      fpsDeriv α (sol (.H i l)) γ +
      ∑ m : Fin 4, ∑ n : Fin 4, fpsMul (sol (.H i m)) (fpsMul (pAt sol k m n) (sol (.H n l))) γ := by
    have hsplit : ∀ j : Fin 4,
        fpsMul (∑ m : Fin 4, (fpsMul (fpsDeriv α (sol (.H i m))) (sol (.h m j)) +
          fpsMul (sol (.H i m)) (pAt sol k m j))) (sol (.H j l)) γ =
        (∑ m : Fin 4, fpsMul (fpsDeriv α (sol (.H i m))) (fpsMul (sol (.h m j)) (sol (.H j l))) γ) +
        (∑ m : Fin 4, fpsMul (sol (.H i m)) (fpsMul (pAt sol k m j) (sol (.H j l))) γ) := by
      intro j
      rw [fpsMul_sum_left]; simp only [Finset.sum_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [add_fpsMul, fpsMul_assoc, fpsMul_assoc]; rfl
    simp_rw [hsplit, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Finset.sum_comm]
      have hcoll : ∀ m : Fin 4,
          (∑ j : Fin 4, fpsMul (fpsDeriv α (sol (.H i m))) (fpsMul (sol (.h m j)) (sol (.H j l))) γ) =
          fpsMul (fpsDeriv α (sol (.H i m))) (if m = l then fpsOne else 0) γ := by
        intro m
        have hR1 : fpsMul (fpsDeriv α (sol (.H i m))) (∑ j : Fin 4, fpsMul (sol (.h m j)) (sol (.H j l))) γ =
            ∑ j : Fin 4, fpsMul (fpsDeriv α (sol (.H i m))) (fpsMul (sol (.h m j)) (sol (.H j l))) γ := by
          rw [fpsMul_sum_right]; simp only [Finset.sum_apply]
        rw [← hR1, sol_h_mul_H m l]
      simp_rw [hcoll]
      rw [Finset.sum_eq_single l]
      · simp [fpsMul_one]
      · intro m _ hml; simp [hml, fpsMul_zero]
      · intro hnot; exact absurd (Finset.mem_univ l) hnot
    · exact Finset.sum_comm
  rw [hexp] at hval
  unfold dHAt
  simp only [Pi.neg_apply, Finset.sum_apply]
  linarith

lemma sum_gam4At_trace (j : Fin 4) :
    ∑ k : Fin 4, gam4At sol k k j =
      (1 / 2 : ℝ) • ∑ a : Fin 4, ∑ b : Fin 4, fpsMul (sol (.H a b)) (pAt sol j a b) := by
  ext γ
  unfold gam4At
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  apply congrArg (fun z : ℝ => (1 / 2 : ℝ) * z)
  have hsplit : ∀ k : Fin 4,
      (∑ m : Fin 4, fpsMul (sol (.H k m)) (pAt sol k j m + pAt sol j k m - pAt sol m k j) γ) =
      (∑ m : Fin 4, fpsMul (sol (.H k m)) (pAt sol j k m) γ) +
      ((∑ m : Fin 4, fpsMul (sol (.H k m)) (pAt sol k j m) γ) -
       (∑ m : Fin 4, fpsMul (sol (.H k m)) (pAt sol m k j) γ)) := by
    intro k
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hlin : fpsMul (sol (.H k m)) (pAt sol k j m + pAt sol j k m - pAt sol m k j) =
        fpsMul (sol (.H k m)) (pAt sol j k m) +
        (fpsMul (sol (.H k m)) (pAt sol k j m) - fpsMul (sol (.H k m)) (pAt sol m k j)) := by
      rw [fpsMul_sub_right, fpsMul_add]; ext δ; simp; ring
    rw [hlin]; rfl
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hcancel : (∑ k : Fin 4, ∑ m : Fin 4, fpsMul (sol (.H k m)) (pAt sol k j m) γ) =
      ∑ k : Fin 4, ∑ m : Fin 4, fpsMul (sol (.H k m)) (pAt sol m k j) γ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
    rw [sol_H_symm m k, pAt_symm m j k]
  linarith

lemma fpsDeriv_pAt (a b i j : Fin 4) (ha : a.val ≠ 0) :
    fpsDeriv ⟨a.val + 1, by omega⟩ (pAt sol b i j) = dpAt sol a b i j := by
  unfold pAt dpAt
  rw [dif_neg ha]
  split_ifs with hb
  · exact fpsDeriv_zero _
  · rfl

lemma dHAt_zero (i j : Fin 4) : dHAt sol 0 i j = 0 := by
  ext γ; unfold dHAt pAt; simp [fpsMul_zero, zero_fpsMul]

lemma dpAt_zero_left (b i j : Fin 4) : dpAt sol 0 b i j = 0 := by
  ext γ; unfold dpAt; simp

lemma dpAt_zero_right (a i j : Fin 4) : dpAt sol a 0 i j = 0 := by
  ext γ; unfold dpAt; split_ifs with h1 h2
  · rfl
  · rfl
  · exfalso; exact h2 rfl

lemma gam4_deriv_eq_ric4At (i j : Fin 4) :
    (∑ k : Fin 4, if hk : k.val = 0 then (0 : FPS 6) else fpsDeriv ⟨k.val + 1, by omega⟩ (gam4At sol k i j)) -
    (if hi : i.val = 0 then (0 : FPS 6) else fpsDeriv ⟨i.val + 1, by omega⟩ (∑ k : Fin 4, gam4At sol k k j)) +
    (∑ k : Fin 4, ∑ l : Fin 4, (fpsMul (gam4At sol k k l) (gam4At sol l i j) - fpsMul (gam4At sol k i l) (gam4At sol l k j))) =
    ric4At sol i j := by
  have h1 : (∑ k : Fin 4, if hk : k.val = 0 then (0 : FPS 6) else fpsDeriv ⟨k.val + 1, by omega⟩ (gam4At sol k i j)) =
      ∑ k : Fin 4, ∑ m : Fin 4, (1 / 2 : ℝ) •
        (fpsMul (dHAt sol k k m) (pAt sol i j m + pAt sol j i m - pAt sol m i j) +
         fpsMul (sol (.H k m)) (dpAt sol k i j m + dpAt sol k j i m - dpAt sol k m i j)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · have hk0 : k = 0 := Fin.ext hk
      subst hk0
      symm
      refine Finset.sum_eq_zero fun m _ => ?_
      simp [dHAt_zero, dpAt_zero_left, zero_fpsMul, fpsMul_zero]
    · unfold gam4At
      rw [fpsDeriv_smul, fpsDeriv_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1
      rw [fpsDeriv_mul, sol_deriv_H k hk k m, fpsDeriv_sub, fpsDeriv_add,
          fpsDeriv_pAt k i j m hk, fpsDeriv_pAt k j i m hk, fpsDeriv_pAt k m i j hk]
  have h2 : (if hi : i.val = 0 then (0 : FPS 6) else fpsDeriv ⟨i.val + 1, by omega⟩ (∑ k : Fin 4, gam4At sol k k j)) =
      ∑ a : Fin 4, ∑ b : Fin 4, (1 / 2 : ℝ) •
        (fpsMul (dHAt sol i a b) (pAt sol j a b) +
         fpsMul (sol (.H a b)) ((1 / 2 : ℝ) • (dpAt sol i j a b + dpAt sol j i a b))) := by
    split_ifs with hi
    · have hi0 : i = 0 := Fin.ext hi
      subst hi0
      symm
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      simp [dHAt_zero, dpAt_zero_left, dpAt_zero_right, zero_fpsMul, fpsMul_zero]
    · rw [sum_gam4At_trace j, fpsDeriv_smul, fpsDeriv_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [fpsDeriv_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1
      rw [fpsDeriv_mul, sol_deriv_H i hi a b, fpsDeriv_pAt i j a b hi]
      have havg : (1 / 2 : ℝ) • (dpAt sol i j a b + dpAt sol j i a b) = dpAt sol i j a b := by
        rw [dpAt_comm j i a b]; ext δ; simp; ring
      rw [havg]
  rw [h1, h2]; rfl

/-! Majorant bounds for `gam4At sol` and quadratic products -/

def R_sol : ℝ := 5 * majR + majL
def eps_sol : ℝ := 1 / (8 * R_sol)

lemma R_sol_pos : 0 < R_sol := by norm_num [R_sol, majR, majL]
lemma eps_sol_pos : 0 < eps_sol := by unfold eps_sol; exact div_pos zero_lt_one (by linarith [R_sol_pos])

lemma sol_mul_hasGeoBound (idx₁ idx₂ : VarIdx) :
    HasGeoBound (fpsMul (sol idx₁) (sol idx₂)) (4 * majM ^ 2) R_sol := by
  have hmaj : MajorizesLe (fun _ => True) (liftFPS majW (fun n => (4 * majM ^ 2) * gSeq n))
      (fpsMul (sol idx₁) (sol idx₂)) := by
    intro γ _
    have hdown : ∀ δ δ₁ : MultiIdx 6, True → δ₁ ≤ δ → True ∧ True := fun _ _ _ _ => ⟨trivial, trivial⟩
    have h1 := (MajorizesLe.mul hdown (fun δ _ => sol_majorized_step (δ 5) idx₁ δ le_rfl)
      (fun δ _ => sol_majorized_step (δ 5) idx₂ δ le_rfl)) γ trivial
    refine h1.trans ((fpsMul_W_maj_le γ).trans ?_)
    dsimp only [W_maj, liftFPS]; apply le_of_eq; ring
  have hsum : ∑ i : Fin 6, majW i = R_sol := by
    rw [Fin.sum_univ_six]; simp [majW, R_sol]; ring
  have hgb := HasGeoBound.of_majorizes_liftFPS (by norm_num [majM]) (by rw [hsum]; exact R_sol_pos) hmaj
  rwa [hsum] at hgb

lemma gam4At_hasGeoBound (l i j : Fin 4) :
    HasGeoBound (gam4At sol l i j) (24 * majM ^ 2) R_sol := by
  have hmaj : MajorizesLe (fun _ => True) (liftFPS majW (fun n => (24 * majM ^ 2) * gSeq n))
      (gam4At sol l i j) := by
    intro γ _
    have hdown : ∀ δ δ₁ : MultiIdx 6, True → δ₁ ≤ δ → True ∧ True := fun _ _ _ _ => ⟨trivial, trivial⟩
    have hsol : ∀ idx', MajorizesLe (fun _ => True) W_maj (sol idx') := fun idx' δ _ =>
      sol_majorized_step (δ 5) idx' δ le_rfl
    have hp_maj : ∀ a r s, MajorizesLe (fun _ => True) W_maj (pAt sol a r s) := by
      intro a r s δ _; unfold pAt; split_ifs
      · simp [W_maj_nonneg]
      · exact hsol _ δ trivial
    have hinner : ∀ m : Fin 4, MajorizesLe (fun _ => True) ((3 : ℝ) • fpsMul W_maj W_maj)
        (fpsMul (sol (.H l m)) (pAt sol i j m + pAt sol j i m - pAt sol m i j)) := by
      intro m
      have h3 : MajorizesLe (fun _ => True) ((3 : ℝ) • W_maj) (pAt sol i j m + pAt sol j i m - pAt sol m i j) :=
        (((hp_maj i j m).add (hp_maj j i m)).sub (hp_maj m i j)).le fun δ _ => by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring_nf; rfl
      simpa [fpsMul_smul] using (hsol _).mul hdown h3
    have h1 := ((MajorizesLe.sum (s := Finset.univ) fun m _ => hinner m).smul (1 / 2)) γ trivial
    change |gam4At sol l i j γ| ≤ _ at h1
    refine h1.trans ?_
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hsum : ∑ _m : Fin 4, (3 : ℝ) * fpsMul W_maj W_maj γ ≤ ∑ _m : Fin 4, (3 : ℝ) * ((4 * majM) * W_maj γ) :=
      Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (fpsMul_W_maj_le γ) (by norm_num)
    have hcard : (∑ _m : Fin 4, (3 : ℝ) * ((4 * majM) * W_maj γ)) = 48 * majM * W_maj γ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; ring
    have heq : liftFPS majW (fun n => (24 * majM ^ 2) * gSeq n) γ = 24 * majM * W_maj γ := by
      dsimp only [W_maj, liftFPS]; ring
    rw [heq]; linarith
  have hsum : ∑ i : Fin 6, majW i = R_sol := by
    rw [Fin.sum_univ_six]; simp [majW, R_sol]; ring
  have hgb := HasGeoBound.of_majorizes_liftFPS (by norm_num [majM]) (by rw [hsum]; exact R_sol_pos) hmaj
  rwa [hsum] at hgb

/-! Embedding `((ℝ × ℝ) × Point 5) → Point 6` -/

def embed6 (a t : ℝ) (x : Point 5) : Fin 6 → ℝ := ![a, t, x 1, x 2, x 3, x 4]

def embedCLM : ((ℝ × ℝ) × Point 5) →L[ℝ] (Fin 6 → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    match i with
    | ⟨0, _⟩ => (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (Point 5))
    | ⟨1, _⟩ => (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (Point 5))
    | ⟨2, _⟩ => (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 5)).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (Point 5))
    | ⟨3, _⟩ => (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 5)).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (Point 5))
    | ⟨4, _⟩ => (ContinuousLinearMap.proj (R := ℝ) (3 : Fin 5)).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (Point 5))
    | ⟨5, _⟩ => (ContinuousLinearMap.proj (R := ℝ) (4 : Fin 5)).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (Point 5))

lemma embedCLM_apply (p : (ℝ × ℝ) × Point 5) : embedCLM p = embed6 p.1.1 p.1.2 p.2 := by
  ext i; fin_cases i <;> rfl

lemma embed6_mem_ball {a t r : ℝ} {x : Point 5}
    (ha : a ∈ Metric.ball (0 : ℝ) r) (ht : t ∈ Metric.ball (0 : ℝ) r) (hx : x ∈ Metric.ball (0 : Point 5) r) :
    embed6 a t x ∈ Metric.ball (0 : Fin 6 → ℝ) r := by
  rw [Metric.mem_ball, dist_zero_right] at ha ht hx ⊢
  have hr : 0 < r := (norm_nonneg a).trans_lt ha
  rw [pi_norm_lt_iff hr]
  intro i
  fin_cases i
  · exact ha
  · exact ht
  · exact (norm_le_pi_norm x 1).trans_lt hx
  · exact (norm_le_pi_norm x 2).trans_lt hx
  · exact (norm_le_pi_norm x 3).trans_lt hx
  · exact (norm_le_pi_norm x 4).trans_lt hx

def embedXLin : Point 5 →L[ℝ] (Fin 6 → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    match i with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => ContinuousLinearMap.proj (R := ℝ) (1 : Fin 5)
    | ⟨3, _⟩ => ContinuousLinearMap.proj (R := ℝ) (2 : Fin 5)
    | ⟨4, _⟩ => ContinuousLinearMap.proj (R := ℝ) (3 : Fin 5)
    | ⟨5, _⟩ => ContinuousLinearMap.proj (R := ℝ) (4 : Fin 5)

lemma embed6_eq_affine (a t : ℝ) (x : Point 5) :
    embed6 a t x = ![a, t, 0, 0, 0, 0] + embedXLin x := by
  ext i; fin_cases i <;> simp [embed6, embedXLin]

lemma embedXLin_single_zero : embedXLin (Pi.single (0 : Fin 5) 1) = 0 := by
  ext i; fin_cases i <;> simp [embedXLin]

lemma embedXLin_single_pos (k : Fin 5) (hk : k.val ≠ 0) :
    embedXLin (Pi.single k 1) = Pi.single ⟨k.val + 1, by omega⟩ (1 : ℝ) := by
  fin_cases k
  · exfalso; exact hk rfl
  · ext i; fin_cases i <;> simp [embedXLin]
  · ext i; fin_cases i <;> simp [embedXLin]
  · ext i; fin_cases i <;> simp [embedXLin]
  · ext i; fin_cases i <;> simp [embedXLin]

lemma partialAt_fpsEval_embed6_zero {f : FPS 6} {C R : ℝ} (hf : HasGeoBound f C R)
    {a t : ℝ} {x : Point 5} (hmem : embed6 a t x ∈ Metric.ball (0 : Fin 6 → ℝ) (1 / (4 * R))) :
    partialAt (fun y => fpsEval f (embed6 a t y)) x 0 = 0 := by
  have hmem2 : embed6 a t x ∈ Metric.ball (0 : Fin 6 → ℝ) (1 / (2 * R)) :=
    Metric.ball_subset_ball (by
      have hR := hf.2.1; rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith) hmem
  have hdiff : HasFDerivAt (fpsEval f) (fderiv ℝ (fpsEval f) (embed6 a t x)) (embed6 a t x) :=
    (fpsEval_analyticOnNhd hf _ hmem2).differentiableAt.hasFDerivAt
  have haff : HasFDerivAt (fun y => embed6 a t y) embedXLin x := by
    have heq : (fun y => embed6 a t y) = fun y => ![a, t, 0, 0, 0, 0] + embedXLin y := by
      ext y; exact congrFun (embed6_eq_affine a t y) _
    rw [heq]
    have h1 := (hasFDerivAt_const (![a, t, 0, 0, 0, 0] : Fin 6 → ℝ) x).fun_add embedXLin.hasFDerivAt
    simpa only [zero_add] using h1
  have hcomp := hdiff.comp x haff
  unfold partialAt
  change fderiv ℝ ((fpsEval f) ∘ fun y => embed6 a t y) x (Pi.single 0 1) = 0
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, embedXLin_single_zero, map_zero]

lemma partialAt_fpsEval_embed6_pos {f : FPS 6} {C R : ℝ} (hf : HasGeoBound f C R)
    {a t : ℝ} {x : Point 5} (hmem : embed6 a t x ∈ Metric.ball (0 : Fin 6 → ℝ) (1 / (4 * R)))
    (k : Fin 5) (hk : k.val ≠ 0) :
    partialAt (fun y => fpsEval f (embed6 a t y)) x k =
      fpsEval (fpsDeriv ⟨k.val + 1, by omega⟩ f) (embed6 a t x) := by
  have hmem2 : embed6 a t x ∈ Metric.ball (0 : Fin 6 → ℝ) (1 / (2 * R)) :=
    Metric.ball_subset_ball (by
      have hR := hf.2.1; rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith) hmem
  have hdiff : HasFDerivAt (fpsEval f) (fderiv ℝ (fpsEval f) (embed6 a t x)) (embed6 a t x) :=
    (fpsEval_analyticOnNhd hf _ hmem2).differentiableAt.hasFDerivAt
  have haff : HasFDerivAt (fun y => embed6 a t y) embedXLin x := by
    have heq : (fun y => embed6 a t y) = fun y => ![a, t, 0, 0, 0, 0] + embedXLin y := by
      ext y; exact congrFun (embed6_eq_affine a t y) _
    rw [heq]
    have h1 := (hasFDerivAt_const (![a, t, 0, 0, 0, 0] : Fin 6 → ℝ) x).fun_add embedXLin.hasFDerivAt
    simpa only [zero_add] using h1
  have hcomp := hdiff.comp x haff
  unfold partialAt
  change fderiv ℝ ((fpsEval f) ∘ fun y => embed6 a t y) x (Pi.single k 1) = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, embedXLin_single_pos k hk]
  exact fpsEval_deriv hf hmem ⟨k.val + 1, by omega⟩

/-! Block-diagonal 5x5 metric and its inverse -/

def blockDiag5 (M : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j =>
    Fin.lastCases
      (Fin.lastCases (1 : ℝ) (fun _ => 0) j)
      (fun i' => Fin.lastCases (0 : ℝ) (fun j' => M i' j') j)
      i

lemma blockDiag5_castSucc_castSucc (M : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    blockDiag5 M i.castSucc j.castSucc = M i j := by
  simp only [blockDiag5, Matrix.of_apply, Fin.lastCases_castSucc]

lemma blockDiag5_castSucc_last (M : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 4) :
    blockDiag5 M i.castSucc (Fin.last 4) = 0 := by
  simp only [blockDiag5, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]

lemma blockDiag5_castSucc_four (M : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 4) :
    blockDiag5 M i.castSucc 4 = 0 := blockDiag5_castSucc_last M i

lemma blockDiag5_last_castSucc (M : Matrix (Fin 4) (Fin 4) ℝ) (j : Fin 4) :
    blockDiag5 M (Fin.last 4) j.castSucc = 0 := by
  simp only [blockDiag5, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]

lemma blockDiag5_four_castSucc (M : Matrix (Fin 4) (Fin 4) ℝ) (j : Fin 4) :
    blockDiag5 M 4 j.castSucc = 0 := blockDiag5_last_castSucc M j

lemma blockDiag5_last_last (M : Matrix (Fin 4) (Fin 4) ℝ) :
    blockDiag5 M (Fin.last 4) (Fin.last 4) = 1 := by
  simp only [blockDiag5, Matrix.of_apply, Fin.lastCases_last]

lemma blockDiag5_four_four (M : Matrix (Fin 4) (Fin 4) ℝ) :
    blockDiag5 M 4 4 = 1 := blockDiag5_last_last M

lemma blockDiag5_mul (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    blockDiag5 A * blockDiag5 B = blockDiag5 (A * B) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
  · simp only [blockDiag5_last_castSucc, blockDiag5_castSucc_last, blockDiag5_last_last,
      zero_mul, Finset.sum_const_zero, zero_add, mul_one]
  · simp only [blockDiag5_last_castSucc, blockDiag5_castSucc_castSucc, blockDiag5_last_last,
      zero_mul, Finset.sum_const_zero, zero_add, mul_zero]
  · simp only [blockDiag5_castSucc_castSucc, blockDiag5_castSucc_last, blockDiag5_last_last,
      mul_zero, Finset.sum_const_zero, zero_add, zero_mul]
  · simp only [blockDiag5_castSucc_castSucc, blockDiag5_castSucc_last, blockDiag5_last_castSucc,
      mul_zero, add_zero, Matrix.mul_apply]

lemma blockDiag5_one : blockDiag5 (1 : Matrix (Fin 4) (Fin 4) ℝ) = 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
  · simp only [blockDiag5_last_last, Matrix.one_apply_eq]
  · have hne : Fin.last 4 ≠ j'.castSucc := (Fin.castSucc_ne_last j').symm
    simp only [blockDiag5_last_castSucc, Matrix.one_apply, hne, ↓reduceIte]
  · have hne : i'.castSucc ≠ Fin.last 4 := Fin.castSucc_ne_last i'
    simp only [blockDiag5_castSucc_last, Matrix.one_apply, hne, ↓reduceIte]
  · simp only [blockDiag5_castSucc_castSucc, Matrix.one_apply, Fin.castSucc_inj]

def hMat (a t : ℝ) (x : Point 5) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => fpsEval (sol (.h i j)) (embed6 a t x)

def HMat (a t : ℝ) (x : Point 5) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => fpsEval (sol (.H i j)) (embed6 a t x)

def G_sol (a t : ℝ) (x : Point 5) : Matrix (Fin 5) (Fin 5) ℝ :=
  blockDiag5 (hMat a t x)

lemma eps_sol_le_div_four : eps_sol ≤ 1 / (4 * R_sol) := by
  unfold eps_sol; have := R_sol_pos; rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith

lemma eps_sol_lt_div_one : eps_sol < 1 / R_sol := by
  unfold eps_sol; have := R_sol_pos; rw [div_lt_div_iff₀ (by linarith) this]; linarith

lemma G_sol_inv {a t : ℝ} {x : Point 5}
    (ha : a ∈ Metric.ball (0 : ℝ) eps_sol) (ht : t ∈ Metric.ball (0 : ℝ) eps_sol)
    (hx : x ∈ Metric.ball (0 : Point 5) eps_sol) :
    (G_sol a t x)⁻¹ = blockDiag5 (HMat a t x) := by
  have hmem := embed6_mem_ball ha ht hx
  have hnorm : ‖embed6 a t x‖ < 1 / R_sol := by
    have : ‖embed6 a t x‖ < eps_sol := by simpa [Metric.mem_ball, dist_zero_right] using hmem
    exact this.trans eps_sol_lt_div_one
  have hmul4 : HMat a t x * hMat a t x = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hev := congrArg (fun f => fpsEval f (embed6 a t x)) (sol_H_mul_h i j)
    rw [fpsEval_sum Finset.univ (fun m _ => sol_mul_hasGeoBound (.H i m) (.h m j)) hnorm] at hev
    have hterm : ∀ m : Fin 4, fpsEval (fpsMul (sol (.H i m)) (sol (.h m j))) (embed6 a t x) =
        HMat a t x i m * hMat a t x m j := fun m =>
      fpsEval_mul (sol_hasGeoBound (.H i m)) (sol_hasGeoBound (.h m j)) hnorm
    simp_rw [hterm] at hev
    rw [hev]
    split_ifs <;> [exact fpsEval_one _; exact fpsEval_zero _]
  have hmul5 : blockDiag5 (HMat a t x) * G_sol a t x = 1 := by
    unfold G_sol; rw [blockDiag5_mul, hmul4, blockDiag5_one]
  exact Matrix.inv_eq_left_inv hmul5

/-! Explicit Christoffel FPS and exact identification with `christoffel (G_sol a t)` -/

def chrFPS (l i j : Fin 5) : FPS 6 :=
  Fin.lastCases
    (Fin.lastCases 0 (fun i' => Fin.lastCases 0 (fun j' => (-(1 / 2 : ℝ)) • sol (.v i' j')) j) i)
    (fun l' =>
      Fin.lastCases
        (Fin.lastCases 0 (fun j' => (1 / 2 : ℝ) • ∑ m : Fin 4, fpsMul (sol (.H l' m)) (sol (.v j' m))) j)
        (fun i' =>
          Fin.lastCases
            ((1 / 2 : ℝ) • ∑ m : Fin 4, fpsMul (sol (.H l' m)) (sol (.v i' m)))
            (fun j' => gam4At sol l' i' j')
            j)
        i)
    l

lemma chrFPS_last_last (j : Fin 5) : chrFPS (Fin.last 4) (Fin.last 4) j = 0 := by
  simp only [chrFPS, Fin.lastCases_last]

lemma chrFPS_last_castSucc_last (i' : Fin 4) : chrFPS (Fin.last 4) i'.castSucc (Fin.last 4) = 0 := by
  simp only [chrFPS, Fin.lastCases_last, Fin.lastCases_castSucc]

lemma chrFPS_last_castSucc_castSucc (i' j' : Fin 4) :
    chrFPS (Fin.last 4) i'.castSucc j'.castSucc = (-(1 / 2 : ℝ)) • sol (.v i' j') := by
  simp only [chrFPS, Fin.lastCases_last, Fin.lastCases_castSucc]

lemma chrFPS_castSucc_last_last (l' : Fin 4) : chrFPS l'.castSucc (Fin.last 4) (Fin.last 4) = 0 := by
  simp only [chrFPS, Fin.lastCases_castSucc, Fin.lastCases_last]

lemma chrFPS_castSucc_last_castSucc (l' j' : Fin 4) :
    chrFPS l'.castSucc (Fin.last 4) j'.castSucc =
      (1 / 2 : ℝ) • ∑ m : Fin 4, fpsMul (sol (.H l' m)) (sol (.v j' m)) := by
  simp only [chrFPS, Fin.lastCases_castSucc, Fin.lastCases_last]

lemma chrFPS_castSucc_castSucc_last (l' i' : Fin 4) :
    chrFPS l'.castSucc i'.castSucc (Fin.last 4) =
      (1 / 2 : ℝ) • ∑ m : Fin 4, fpsMul (sol (.H l' m)) (sol (.v i' m)) := by
  simp only [chrFPS, Fin.lastCases_castSucc, Fin.lastCases_last]

lemma chrFPS_castSucc_castSucc_castSucc (l' i' j' : Fin 4) :
    chrFPS l'.castSucc i'.castSucc j'.castSucc = gam4At sol l' i' j' := by
  simp only [chrFPS, Fin.lastCases_castSucc]

lemma chrFPS_hasGeoBound (l i j : Fin 5) : ∃ C, HasGeoBound (chrFPS l i j) C R_sol := by
  have h0 : ∃ C, HasGeoBound (0 : FPS 6) C R_sol :=
    ⟨0, le_rfl, R_sol_pos, fun n => by simp⟩
  have hsum : ∀ l' k' : Fin 4, ∃ C, HasGeoBound ((1 / 2 : ℝ) • ∑ m : Fin 4, fpsMul (sol (.H l' m)) (sol (.v k' m))) C R_sol := by
    intro l' k'
    have h4 : HasGeoBound (∑ m : Fin 4, fpsMul (sol (.H l' m)) (sol (.v k' m))) (16 * majM ^ 2) R_sol := by
      refine ⟨by positivity, R_sol_pos, fun n => ?_⟩
      calc ∑ γ ∈ degSet 6 n, |(∑ m : Fin 4, fpsMul (sol (.H l' m)) (sol (.v k' m))) γ|
          ≤ ∑ γ ∈ degSet 6 n, ∑ m : Fin 4, |fpsMul (sol (.H l' m)) (sol (.v k' m)) γ| :=
            Finset.sum_le_sum fun γ _ => by simp only [Finset.sum_apply]; exact Finset.abs_sum_le_sum_abs _ _
        _ = ∑ m : Fin 4, ∑ γ ∈ degSet 6 n, |fpsMul (sol (.H l' m)) (sol (.v k' m)) γ| := Finset.sum_comm
        _ ≤ ∑ _m : Fin 4, (4 * majM ^ 2) * R_sol ^ n :=
            Finset.sum_le_sum fun m _ => (sol_mul_hasGeoBound (.H l' m) (.v k' m)).2.2 n
        _ = (16 * majM ^ 2) * R_sol ^ n := by simp; ring
    exact ⟨|(1 / 2 : ℝ)| * (16 * majM ^ 2), h4.smul (1 / 2)⟩
  refine Fin.lastCases ?_ (fun l' => ?_) l
  · refine Fin.lastCases ?_ (fun i' => ?_) i
    · rw [chrFPS_last_last]; exact h0
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · rw [chrFPS_last_castSucc_last]; exact h0
      · rw [chrFPS_last_castSucc_castSucc]
        exact ⟨|-(1 / 2 : ℝ)| * majM, (sol_hasGeoBound (.v i' j')).smul (-(1 / 2))⟩
  · refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · rw [chrFPS_castSucc_last_last]; exact h0
      · rw [chrFPS_castSucc_last_castSucc]; exact hsum l' j'
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · rw [chrFPS_castSucc_castSucc_last]; exact hsum l' i'
      · rw [chrFPS_castSucc_castSucc_castSucc]; exact ⟨24 * majM ^ 2, gam4At_hasGeoBound l' i' j'⟩

lemma partialAt_G_sol {a t : ℝ} {x : Point 5}
    (ha : a ∈ Metric.ball (0 : ℝ) eps_sol) (ht : t ∈ Metric.ball (0 : ℝ) eps_sol)
    (hx : x ∈ Metric.ball (0 : Point 5) eps_sol) :
    (∀ i j : Fin 5, partialAt (fun y => G_sol a t y i j) x 0 = 0) ∧
    (∀ i j : Fin 4, ∀ k : Fin 4,
      partialAt (fun y => G_sol a t y i.castSucc j.castSucc) x k.castSucc =
        fpsEval (pAt sol k i j) (embed6 a t x)) ∧
    (∀ i j : Fin 4,
      partialAt (fun y => G_sol a t y i.castSucc j.castSucc) x (Fin.last 4) =
        fpsEval (sol (.v i j)) (embed6 a t x)) ∧
    (∀ i : Fin 5, ∀ k : Fin 5, partialAt (fun y => G_sol a t y i (Fin.last 4)) x k = 0) ∧
    (∀ j : Fin 5, ∀ k : Fin 5, partialAt (fun y => G_sol a t y (Fin.last 4) j) x k = 0) := by
  have hmem : embed6 a t x ∈ Metric.ball (0 : Fin 6 → ℝ) (1 / (4 * R_sol)) :=
    Metric.ball_subset_ball eps_sol_le_div_four (embed6_mem_ball ha ht hx)
  have hconst_last_r : ∀ i : Fin 5, ∀ k : Fin 5, partialAt (fun y => G_sol a t y i (Fin.last 4)) x k = 0 := by
    intro i k
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp only [G_sol, blockDiag5_last_last, partialAt]; rw [(hasFDerivAt_const (1 : ℝ) x).fderiv]; rfl
    · simp only [G_sol, blockDiag5_castSucc_last, partialAt]; rw [(hasFDerivAt_const (0 : ℝ) x).fderiv]; rfl
  have hconst_last_l : ∀ j : Fin 5, ∀ k : Fin 5, partialAt (fun y => G_sol a t y (Fin.last 4) j) x k = 0 := by
    intro j k
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp only [G_sol, blockDiag5_last_last, partialAt]; rw [(hasFDerivAt_const (1 : ℝ) x).fderiv]; rfl
    · simp only [G_sol, blockDiag5_last_castSucc, partialAt]; rw [(hasFDerivAt_const (0 : ℝ) x).fderiv]; rfl
  refine ⟨?_, ?_, ?_, hconst_last_r, hconst_last_l⟩
  · intro i j
    refine Fin.lastCases (hconst_last_l j 0) (fun i' => ?_) i
    refine Fin.lastCases (hconst_last_r i'.castSucc 0) (fun j' => ?_) j
    have heq : (fun y => G_sol a t y i'.castSucc j'.castSucc) = fun y => fpsEval (sol (.h i' j')) (embed6 a t y) := by
      ext y; simp only [G_sol, hMat, blockDiag5_castSucc_castSucc, Matrix.of_apply]
    rw [heq]; exact partialAt_fpsEval_embed6_zero (sol_hasGeoBound (.h i' j')) hmem
  · intro i j k
    have heq : (fun y => G_sol a t y i.castSucc j.castSucc) = fun y => fpsEval (sol (.h i j)) (embed6 a t y) := by
      ext y; simp only [G_sol, hMat, blockDiag5_castSucc_castSucc, Matrix.of_apply]
    rw [heq]
    by_cases hk : k.val = 0
    · have hk0 : k = 0 := Fin.ext hk; subst hk0
      change partialAt (fun y => fpsEval (sol (.h i j)) (embed6 a t y)) x 0 = _
      rw [partialAt_fpsEval_embed6_zero (sol_hasGeoBound (.h i j)) hmem]
      simp [pAt, fpsEval_zero]
    · have hne : k.castSucc.val ≠ 0 := by simpa using hk
      rw [partialAt_fpsEval_embed6_pos (sol_hasGeoBound (.h i j)) hmem k.castSucc hne]
      congr 1
      have hidx : (⟨k.castSucc.val + 1, by omega⟩ : Fin 6) = ⟨k.val + 1, by omega⟩ := rfl
      rw [hidx, pAt_eq_deriv k hk i j]
  · intro i j
    have heq : (fun y => G_sol a t y i.castSucc j.castSucc) = fun y => fpsEval (sol (.h i j)) (embed6 a t y) := by
      ext y; simp only [G_sol, hMat, blockDiag5_castSucc_castSucc, Matrix.of_apply]
    rw [heq, partialAt_fpsEval_embed6_pos (sol_hasGeoBound (.h i j)) hmem (Fin.last 4) (by decide)]
    have h5 : (⟨(Fin.last 4 : Fin 5).val + 1, by omega⟩ : Fin 6) = 5 := rfl
    rw [h5, sol_pde (.h i j)]; rfl

lemma christoffel_G_sol_eq {a t : ℝ} {x : Point 5}
    (ha : a ∈ Metric.ball (0 : ℝ) eps_sol) (ht : t ∈ Metric.ball (0 : ℝ) eps_sol)
    (hx : x ∈ Metric.ball (0 : Point 5) eps_sol) (l i j : Fin 5) :
    christoffel (G_sol a t) x l i j = fpsEval (chrFPS l i j) (embed6 a t x) := by
  have hmem := embed6_mem_ball ha ht hx
  have hnorm : ‖embed6 a t x‖ < 1 / R_sol :=
    (by simpa [Metric.mem_ball, dist_zero_right] using hmem : ‖embed6 a t x‖ < eps_sol).trans eps_sol_lt_div_one
  have hinv := G_sol_inv ha ht hx
  have ⟨_, hp_tang, hp_last, hcl_r, hcl_l⟩ := partialAt_G_sol ha ht hx
  unfold christoffel
  rw [hinv, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun l' => ?_) l
  · simp only [blockDiag5_last_castSucc, zero_mul, Finset.sum_const_zero, zero_add,
      blockDiag5_last_last, one_mul, hcl_r, add_zero, zero_sub]
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · rw [chrFPS_last_last, hcl_l, neg_zero, zero_div, fpsEval_zero]
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · rw [chrFPS_last_castSucc_last, hcl_r, neg_zero, zero_div, fpsEval_zero]
      · rw [chrFPS_last_castSucc_castSucc, hp_last i' j', fpsEval_smul]; ring
  · simp only [blockDiag5_castSucc_last, zero_mul, add_zero, blockDiag5_castSucc_castSucc]
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · rw [chrFPS_castSucc_last_last, fpsEval_zero]
        have hzero : ∀ m : Fin 4,
            HMat a t x l' m * (partialAt (fun y => G_sol a t y (Fin.last 4) m.castSucc) x (Fin.last 4) +
              partialAt (fun y => G_sol a t y (Fin.last 4) m.castSucc) x (Fin.last 4) -
              partialAt (fun y => G_sol a t y (Fin.last 4) (Fin.last 4)) x m.castSucc) = 0 := fun m => by
          rw [hcl_l, hcl_r]; ring
        simp_rw [hzero]; simp
      · rw [chrFPS_castSucc_last_castSucc, fpsEval_smul]
        rw [fpsEval_sum Finset.univ (fun m _ => sol_mul_hasGeoBound (.H l' m) (.v j' m)) hnorm]
        have hterm : ∀ m : Fin 4,
            HMat a t x l' m * (partialAt (fun y => G_sol a t y j'.castSucc m.castSucc) x (Fin.last 4) +
              partialAt (fun y => G_sol a t y (Fin.last 4) m.castSucc) x j'.castSucc -
              partialAt (fun y => G_sol a t y (Fin.last 4) j'.castSucc) x m.castSucc) =
            fpsEval (fpsMul (sol (.H l' m)) (sol (.v j' m))) (embed6 a t x) := by
          intro m
          rw [hp_last j' m, hcl_l, hcl_l, add_zero, sub_zero,
              fpsEval_mul (sol_hasGeoBound (.H l' m)) (sol_hasGeoBound (.v j' m)) hnorm]
          rfl
        simp_rw [hterm]; ring
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · rw [chrFPS_castSucc_castSucc_last, fpsEval_smul]
        rw [fpsEval_sum Finset.univ (fun m _ => sol_mul_hasGeoBound (.H l' m) (.v i' m)) hnorm]
        have hterm : ∀ m : Fin 4,
            HMat a t x l' m * (partialAt (fun y => G_sol a t y (Fin.last 4) m.castSucc) x i'.castSucc +
              partialAt (fun y => G_sol a t y i'.castSucc m.castSucc) x (Fin.last 4) -
              partialAt (fun y => G_sol a t y i'.castSucc (Fin.last 4)) x m.castSucc) =
            fpsEval (fpsMul (sol (.H l' m)) (sol (.v i' m))) (embed6 a t x) := by
          intro m
          rw [hp_last i' m, hcl_l, hcl_r, zero_add, sub_zero,
              fpsEval_mul (sol_hasGeoBound (.H l' m)) (sol_hasGeoBound (.v i' m)) hnorm]
          rfl
        simp_rw [hterm]; ring
      · rw [chrFPS_castSucc_castSucc_castSucc]
        unfold gam4At
        rw [fpsEval_smul]
        have hgb_p : ∀ k r s : Fin 4, HasGeoBound (pAt sol k r s) majM R_sol := by
          intro k r s; unfold pAt; split_ifs
          · exact ⟨by norm_num [majM], R_sol_pos, fun n => by simp; exact mul_nonneg (by norm_num [majM]) (pow_nonneg R_sol_pos.le n)⟩
          · exact sol_hasGeoBound _
        have hgb_term : ∀ m : Fin 4, HasGeoBound (fpsMul (sol (.H l' m)) (pAt sol i' j' m + pAt sol j' i' m - pAt sol m i' j'))
            (12 * majM ^ 2) R_sol := by
          intro m
          have hmaj : MajorizesLe (fun _ => True) (liftFPS majW (fun n => (12 * majM ^ 2) * gSeq n))
              (fpsMul (sol (.H l' m)) (pAt sol i' j' m + pAt sol j' i' m - pAt sol m i' j')) := by
            intro γ _
            have hdown : ∀ δ δ₁ : MultiIdx 6, True → δ₁ ≤ δ → True ∧ True := fun _ _ _ _ => ⟨trivial, trivial⟩
            have hsol : ∀ idx', MajorizesLe (fun _ => True) W_maj (sol idx') := fun idx' δ _ =>
              sol_majorized_step (δ 5) idx' δ le_rfl
            have hp_m : ∀ a r s, MajorizesLe (fun _ => True) W_maj (pAt sol a r s) := by
              intro a r s δ _; unfold pAt; split_ifs
              · simp [W_maj_nonneg]
              · exact hsol _ δ trivial
            have h3m : MajorizesLe (fun _ => True) ((3 : ℝ) • W_maj) (pAt sol i' j' m + pAt sol j' i' m - pAt sol m i' j') :=
              (((hp_m i' j' m).add (hp_m j' i' m)).sub (hp_m m i' j')).le fun δ _ => by
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring_nf; rfl
            have hm := ((hsol (.H l' m)).mul hdown h3m) γ trivial
            rw [fpsMul_smul] at hm
            simp only [Pi.smul_apply, smul_eq_mul] at hm
            refine hm.trans ?_
            have hle := mul_le_mul_of_nonneg_left (fpsMul_W_maj_le γ) (by norm_num : (0 : ℝ) ≤ 3)
            have heq : liftFPS majW (fun n => (12 * majM ^ 2) * gSeq n) γ = 12 * majM * W_maj γ := by
              dsimp only [W_maj, liftFPS]; ring
            rw [heq]; linarith
          have hsum : ∑ r : Fin 6, majW r = R_sol := by
            rw [Fin.sum_univ_six]; simp [majW, R_sol]; ring
          have hgb := HasGeoBound.of_majorizes_liftFPS (by norm_num [majM]) (by rw [hsum]; exact R_sol_pos) hmaj
          rwa [hsum] at hgb
        rw [fpsEval_sum Finset.univ (fun m _ => hgb_term m) hnorm]
        have hterm : ∀ m : Fin 4,
            HMat a t x l' m * (partialAt (fun y => G_sol a t y j'.castSucc m.castSucc) x i'.castSucc +
              partialAt (fun y => G_sol a t y i'.castSucc m.castSucc) x j'.castSucc -
              partialAt (fun y => G_sol a t y i'.castSucc j'.castSucc) x m.castSucc) =
            fpsEval (fpsMul (sol (.H l' m)) (pAt sol i' j' m + pAt sol j' i' m - pAt sol m i' j')) (embed6 a t x) := by
          intro m
          rw [hp_tang j' m i', hp_tang i' m j', hp_tang i' j' m]
          have h3 : HasGeoBound (pAt sol i' j' m + pAt sol j' i' m - pAt sol m i' j') (3 * majM) R_sol := by
            have := ((hgb_p i' j' m).add (hgb_p j' i' m)).add ((hgb_p m i' j').smul (-1))
            have hneg : pAt sol i' j' m + pAt sol j' i' m - pAt sol m i' j' =
                pAt sol i' j' m + pAt sol j' i' m + (-1 : ℝ) • pAt sol m i' j' := by
              ext δ; simp; ring
            rw [hneg]; convert this using 1; norm_num; ring
          rw [fpsEval_mul (sol_hasGeoBound (.H l' m)) h3 hnorm,
              fpsEval_sub ((hgb_p i' j' m).add (hgb_p j' i' m)) (hgb_p m i' j') hnorm,
              fpsEval_add (hgb_p i' j' m) (hgb_p j' i' m) hnorm]
          rfl
        simp_rw [hterm]; ring

/-! Main Tangential Ricci-Flatness Lemma -/

lemma HasGeoBound.zero {d : ℕ} {C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R) :
    HasGeoBound (0 : FPS d) C R :=
  ⟨hC, hR, fun n => by simp; positivity⟩

lemma HasGeoBound.sub {d : ℕ} {f g : FPS d} {Cf Cg R : ℝ}
    (hf : HasGeoBound f Cf R) (hg : HasGeoBound g Cg R) :
    HasGeoBound (f - g) (Cf + Cg) R := by
  have heq : f - g = f + (-1 : ℝ) • g := by ext δ; simp; ring
  rw [heq]
  have h := hf.add (hg.smul (-1))
  simpa using h

lemma HasGeoBound.sum {d : ℕ} {ι : Type*} (s : Finset ι) {f : ι → FPS d} {C R : ℝ}
    (hC : 0 ≤ C) (hR : 0 < R) (hf : ∀ i ∈ s, HasGeoBound (f i) C R) :
    HasGeoBound (∑ i ∈ s, f i) ((s.card : ℝ) * C) R := by
  refine ⟨by positivity, hR, fun n => ?_⟩
  calc ∑ γ ∈ degSet d n, |(∑ i ∈ s, f i) γ|
      ≤ ∑ i ∈ s, ∑ γ ∈ degSet d n, |f i γ| := by
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun γ _ => by simp only [Finset.sum_apply]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, C * R ^ n := Finset.sum_le_sum fun i hi => (hf i hi).2.2 n
    _ = ((s.card : ℝ) * C) * R ^ n := by simp [Finset.sum_const, nsmul_eq_mul]; ring

lemma HasGeoBound.mul {d : ℕ} {f g : FPS d} {Cf Cg R : ℝ}
    (hf : HasGeoBound f Cf R) (hg : HasGeoBound g Cg R) :
    HasGeoBound (fpsMul f g) (4 * Cf * Cg) (2 * R) := by
  have hCf := hf.1; have hCg := hg.1; have hR := hf.2.1
  refine ⟨by positivity, by linarith, fun n => ?_⟩
  have hle : ∑ γ ∈ degSet d n, |fpsMul f g γ| ≤
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
        (∑ γ₁ ∈ degSet d kl.1, |f γ₁|) * (∑ γ₂ ∈ degSet d kl.2, |g γ₂|) := by
    have hpt : ∀ γ, |fpsMul f g γ| ≤ fpsMul (fun δ => |f δ|) (fun δ => |g δ|) γ := fun γ => by
      unfold fpsMul
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun δ _ => by rw [abs_mul])
    have hhom := homog_fpsMul (fun δ => |f δ|) (fun δ => |g δ|) n (fun _ => 1)
    simp only [homog, one_pow, Finset.prod_const_one, mul_one] at hhom
    exact (Finset.sum_le_sum fun γ _ => hpt γ).trans hhom.le
  refine hle.trans ?_
  have hstep : ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
        (∑ γ₁ ∈ degSet d kl.1, |f γ₁|) * (∑ γ₂ ∈ degSet d kl.2, |g γ₂|) ≤
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, (Cf * R ^ kl.1) * (Cg * R ^ kl.2) :=
    Finset.sum_le_sum fun kl _ => mul_le_mul (hf.2.2 kl.1) (hg.2.2 kl.2)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  refine hstep.trans ?_
  have heq : ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, (Cf * R ^ kl.1) * (Cg * R ^ kl.2) =
      ((n + 1 : ℕ) : ℝ) * (Cf * Cg * R ^ n) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k l => (Cf * R ^ k) * (Cg * R ^ l))]
    have hcon : ∀ k ∈ Finset.range (n + 1), (Cf * R ^ k) * (Cg * R ^ (n - k)) = Cf * Cg * R ^ n := by
      intro k hk
      have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      calc (Cf * R ^ k) * (Cg * R ^ (n - k))
          = Cf * Cg * (R ^ k * R ^ (n - k)) := by ring
        _ = Cf * Cg * R ^ n := by rw [← pow_add, Nat.add_sub_of_le hkle]
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [heq]
  have hpow : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n + 1)).le
  have hpow2 : (2 : ℝ) ^ (n + 1) ≤ 4 * (2 : ℝ) ^ n := by
    rw [pow_succ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]
  calc ((n + 1 : ℕ) : ℝ) * (Cf * Cg * R ^ n)
      ≤ (4 * (2 : ℝ) ^ n) * (Cf * Cg * R ^ n) :=
        mul_le_mul_of_nonneg_right (hpow.trans hpow2) (by positivity)
    _ = (4 * Cf * Cg) * (2 * R) ^ n := by rw [mul_pow]; ring

lemma ric4At_hasGeoBound (i j : Fin 4) :
    ∃ C, HasGeoBound (ric4At sol i j) C (2 * R_sol) := by
  rw [← gam4_deriv_eq_ric4At i j]
  have hR2 : 0 < 2 * R_sol := by linarith [R_sol_pos]
  have hgb_t1 : ∀ k' : Fin 4, HasGeoBound (if hk : k'.val = 0 then (0 : FPS 6) else
      fpsDeriv ⟨k'.val + 1, by omega⟩ (gam4At sol k' i j)) (2 * (24 * majM ^ 2) * R_sol) (2 * R_sol) := by
    intro k'; split_ifs
    · exact HasGeoBound.zero (by positivity [R_sol_pos.le]) hR2
    · exact (gam4At_hasGeoBound k' i j).deriv _
  have hgb1 := HasGeoBound.sum Finset.univ (by positivity [R_sol_pos.le]) hR2 fun k' _ => hgb_t1 k'
  have hgb2 : HasGeoBound (if hi : i.val = 0 then (0 : FPS 6) else
      fpsDeriv ⟨i.val + 1, by omega⟩ (∑ k' : Fin 4, gam4At sol k' k' j))
      (2 * ((Finset.univ : Finset (Fin 4)).card * (24 * majM ^ 2)) * R_sol) (2 * R_sol) := by
    split_ifs
    · exact HasGeoBound.zero (by positivity [R_sol_pos.le]) hR2
    · exact (HasGeoBound.sum Finset.univ (by positivity) R_sol_pos fun k' _ => gam4At_hasGeoBound k' k' j).deriv _
  have hgb_diff : ∀ k' l' : Fin 4,
      HasGeoBound (fpsMul (gam4At sol k' k' l') (gam4At sol l' i j) - fpsMul (gam4At sol k' i l') (gam4At sol l' k' j))
        (4 * (24 * majM ^ 2) * (24 * majM ^ 2) + 4 * (24 * majM ^ 2) * (24 * majM ^ 2)) (2 * R_sol) :=
    fun k' l' => ((gam4At_hasGeoBound k' k' l').mul (gam4At_hasGeoBound l' i j)).sub
      ((gam4At_hasGeoBound k' i l').mul (gam4At_hasGeoBound l' k' j))
  have hgb3 := HasGeoBound.sum Finset.univ (by positivity) hR2 fun k' _ =>
    HasGeoBound.sum Finset.univ (by positivity) hR2 fun l' _ => hgb_diff k' l'
  exact ⟨_, (hgb1.sub hgb2).add hgb3⟩

lemma ric4At_eval {a t : ℝ} {x : Point 5}
    (ha : a ∈ Metric.ball (0 : ℝ) eps_sol) (ht : t ∈ Metric.ball (0 : ℝ) eps_sol)
    (hx : x ∈ Metric.ball (0 : Point 5) eps_sol) (i j : Fin 4) :
    fpsEval (ric4At sol i j) (embed6 a t x) =
      (∑ k' : Fin 4, if hk : k'.val = 0 then (0 : ℝ) else fpsEval (fpsDeriv ⟨k'.val + 1, by omega⟩ (gam4At sol k' i j)) (embed6 a t x)) -
      (if hi : i.val = 0 then (0 : ℝ) else fpsEval (fpsDeriv ⟨i.val + 1, by omega⟩ (∑ k' : Fin 4, gam4At sol k' k' j)) (embed6 a t x)) +
      (∑ k' : Fin 4, ∑ l' : Fin 4,
        (fpsEval (gam4At sol k' k' l') (embed6 a t x) * fpsEval (gam4At sol l' i j) (embed6 a t x) -
         fpsEval (gam4At sol k' i l') (embed6 a t x) * fpsEval (gam4At sol l' k' j) (embed6 a t x))) := by
  have hmem := embed6_mem_ball ha ht hx
  have hnorm : ‖embed6 a t x‖ < 1 / R_sol :=
    (by simpa [Metric.mem_ball, dist_zero_right] using hmem : ‖embed6 a t x‖ < eps_sol).trans eps_sol_lt_div_one
  have hnorm2 : ‖embed6 a t x‖ < 1 / (2 * R_sol) := by
    have : ‖embed6 a t x‖ < eps_sol := by simpa [Metric.mem_ball, dist_zero_right] using hmem
    have hlt : eps_sol < 1 / (2 * R_sol) := by
      unfold eps_sol; have := R_sol_pos; rw [div_lt_div_iff₀ (by linarith) (by linarith)]; linarith
    exact this.trans hlt
  have hR2 : 0 < 2 * R_sol := by linarith [R_sol_pos]
  rw [← gam4_deriv_eq_ric4At i j]
  have hgb_t1 : ∀ k' : Fin 4, HasGeoBound (if hk : k'.val = 0 then (0 : FPS 6) else
      fpsDeriv ⟨k'.val + 1, by omega⟩ (gam4At sol k' i j)) (2 * (24 * majM ^ 2) * R_sol) (2 * R_sol) := by
    intro k'; split_ifs
    · exact HasGeoBound.zero (by positivity [R_sol_pos.le]) hR2
    · exact (gam4At_hasGeoBound k' i j).deriv _
  have hgb1 := HasGeoBound.sum Finset.univ (by positivity [R_sol_pos.le]) hR2 fun k' _ => hgb_t1 k'
  have hgb2 : HasGeoBound (if hi : i.val = 0 then (0 : FPS 6) else
      fpsDeriv ⟨i.val + 1, by omega⟩ (∑ k' : Fin 4, gam4At sol k' k' j))
      (2 * ((Finset.univ : Finset (Fin 4)).card * (24 * majM ^ 2)) * R_sol) (2 * R_sol) := by
    split_ifs
    · exact HasGeoBound.zero (by positivity [R_sol_pos.le]) hR2
    · exact (HasGeoBound.sum Finset.univ (by positivity) R_sol_pos fun k' _ => gam4At_hasGeoBound k' k' j).deriv _
  have hgb_diff : ∀ k' l' : Fin 4,
      HasGeoBound (fpsMul (gam4At sol k' k' l') (gam4At sol l' i j) - fpsMul (gam4At sol k' i l') (gam4At sol l' k' j))
        (4 * (24 * majM ^ 2) * (24 * majM ^ 2) + 4 * (24 * majM ^ 2) * (24 * majM ^ 2)) (2 * R_sol) :=
    fun k' l' => ((gam4At_hasGeoBound k' k' l').mul (gam4At_hasGeoBound l' i j)).sub
      ((gam4At_hasGeoBound k' i l').mul (gam4At_hasGeoBound l' k' j))
  have hgb_in3 : ∀ k' : Fin 4, HasGeoBound (∑ l' : Fin 4,
      (fpsMul (gam4At sol k' k' l') (gam4At sol l' i j) - fpsMul (gam4At sol k' i l') (gam4At sol l' k' j)))
      ((Finset.univ : Finset (Fin 4)).card * (4 * (24 * majM ^ 2) * (24 * majM ^ 2) + 4 * (24 * majM ^ 2) * (24 * majM ^ 2))) (2 * R_sol) :=
    fun k' => HasGeoBound.sum Finset.univ (by positivity) hR2 fun l' _ => hgb_diff k' l'
  have hgb3 := HasGeoBound.sum Finset.univ (by positivity) hR2 fun k' _ => hgb_in3 k'
  rw [fpsEval_add (hgb1.sub hgb2) hgb3 hnorm2, fpsEval_sub hgb1 hgb2 hnorm2,
      fpsEval_sum Finset.univ (fun k' _ => hgb_t1 k') hnorm2,
      fpsEval_sum Finset.univ (fun k' _ => hgb_in3 k') hnorm2]
  refine congrArg₂ (· + ·) (congrArg₂ (· - ·) ?_ ?_) ?_
  · refine Finset.sum_congr rfl fun k' _ => ?_
    split_ifs
    · exact fpsEval_zero _
    · rfl
  · split_ifs
    · exact fpsEval_zero _
    · rfl
  · refine Finset.sum_congr rfl fun k' _ => ?_
    rw [fpsEval_sum Finset.univ (fun l' _ => hgb_diff k' l') hnorm2]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [fpsEval_sub ((gam4At_hasGeoBound k' k' l').mul (gam4At_hasGeoBound l' i j))
          ((gam4At_hasGeoBound k' i l').mul (gam4At_hasGeoBound l' k' j)) hnorm2,
        fpsEval_mul (gam4At_hasGeoBound k' k' l') (gam4At_hasGeoBound l' i j) hnorm,
        fpsEval_mul (gam4At_hasGeoBound k' i l') (gam4At_hasGeoBound l' k' j) hnorm]

lemma pdeRHS_v_eval {a t : ℝ} {x : Point 5}
    (ha : a ∈ Metric.ball (0 : ℝ) eps_sol) (ht : t ∈ Metric.ball (0 : ℝ) eps_sol)
    (hx : x ∈ Metric.ball (0 : Point 5) eps_sol) (i j : Fin 4) :
    fpsEval (pdeRHS sol (.v i j)) (embed6 a t x) =
      2 * fpsEval (ric4At sol i j) (embed6 a t x) +
      (∑ m : Fin 4, ∑ n : Fin 4,
        fpsEval (sol (.v i m)) (embed6 a t x) * (fpsEval (sol (.H m n)) (embed6 a t x) * fpsEval (sol (.v n j)) (embed6 a t x))) -
      (1 / 2 : ℝ) * (∑ m : Fin 4, ∑ n : Fin 4,
        fpsEval (sol (.H m n)) (embed6 a t x) * fpsEval (sol (.v n m)) (embed6 a t x)) * fpsEval (sol (.v i j)) (embed6 a t x) := by
  have hmem := embed6_mem_ball ha ht hx
  have hnorm : ‖embed6 a t x‖ < 1 / R_sol :=
    (by simpa [Metric.mem_ball, dist_zero_right] using hmem : ‖embed6 a t x‖ < eps_sol).trans eps_sol_lt_div_one
  have hnorm2 : ‖embed6 a t x‖ < 1 / (2 * R_sol) := by
    have : ‖embed6 a t x‖ < eps_sol := by simpa [Metric.mem_ball, dist_zero_right] using hmem
    have hlt : eps_sol < 1 / (2 * R_sol) := by
      unfold eps_sol; have := R_sol_pos; rw [div_lt_div_iff₀ (by linarith) (by linarith)]; linarith
    exact this.trans hlt
  have hR2 : 0 < 2 * R_sol := by linarith [R_sol_pos]
  have hM : 0 ≤ majM := by norm_num [majM]
  obtain ⟨C_r, hgb_r⟩ := ric4At_hasGeoBound i j
  have hgb_vHv_t : ∀ m n : Fin 4,
      HasGeoBound (fpsMul (sol (.v i m)) (fpsMul (sol (.H m n)) (sol (.v n j))))
        (4 * majM * (4 * majM ^ 2)) (2 * R_sol) :=
    fun m n => (sol_hasGeoBound (.v i m)).mul (sol_mul_hasGeoBound (.H m n) (.v n j))
  have hgb_vHv_in : ∀ m : Fin 4,
      HasGeoBound (∑ n : Fin 4, fpsMul (sol (.v i m)) (fpsMul (sol (.H m n)) (sol (.v n j))))
        ((Finset.univ : Finset (Fin 4)).card * (4 * majM * (4 * majM ^ 2))) (2 * R_sol) :=
    fun m => HasGeoBound.sum Finset.univ (by positivity) hR2 fun n _ => hgb_vHv_t m n
  have hgb_vHv := HasGeoBound.sum Finset.univ (by positivity) hR2 fun m _ => hgb_vHv_in m
  have hgb_tr_in : ∀ m : Fin 4,
      HasGeoBound (∑ n : Fin 4, fpsMul (sol (.H m n)) (sol (.v n m)))
        ((Finset.univ : Finset (Fin 4)).card * (4 * majM ^ 2)) R_sol :=
    fun m => HasGeoBound.sum Finset.univ (by positivity) R_sol_pos fun n _ => sol_mul_hasGeoBound (.H m n) (.v n m)
  have hgb_tr := HasGeoBound.sum Finset.univ (by positivity) R_sol_pos fun m _ => hgb_tr_in m
  have hgb_trv := (hgb_tr.mul (sol_hasGeoBound (.v i j))).smul (1 / 2 : ℝ)
  unfold pdeRHS
  rw [fpsEval_sub ((hgb_r.smul 2).add hgb_vHv) hgb_trv hnorm2,
      fpsEval_add (hgb_r.smul 2) hgb_vHv hnorm2,
      fpsEval_smul, fpsEval_smul,
      fpsEval_mul hgb_tr (sol_hasGeoBound (.v i j)) hnorm,
      fpsEval_sum Finset.univ (fun m _ => hgb_vHv_in m) hnorm2,
      fpsEval_sum Finset.univ (fun m _ => hgb_tr_in m) hnorm]
  have hsum1 : (∑ m : Fin 4, fpsEval (∑ n : Fin 4, fpsMul (sol (.v i m)) (fpsMul (sol (.H m n)) (sol (.v n j)))) (embed6 a t x)) =
      ∑ m : Fin 4, ∑ n : Fin 4,
        fpsEval (sol (.v i m)) (embed6 a t x) * (fpsEval (sol (.H m n)) (embed6 a t x) * fpsEval (sol (.v n j)) (embed6 a t x)) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [fpsEval_sum Finset.univ (fun n _ => hgb_vHv_t m n) hnorm2]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [fpsEval_mul (sol_hasGeoBound (.v i m)) (sol_mul_hasGeoBound (.H m n) (.v n j)) hnorm,
        fpsEval_mul (sol_hasGeoBound (.H m n)) (sol_hasGeoBound (.v n j)) hnorm]
  have hsum2 : (∑ m : Fin 4, fpsEval (∑ n : Fin 4, fpsMul (sol (.H m n)) (sol (.v n m))) (embed6 a t x)) =
      ∑ m : Fin 4, ∑ n : Fin 4,
        fpsEval (sol (.H m n)) (embed6 a t x) * fpsEval (sol (.v n m)) (embed6 a t x) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [fpsEval_sum Finset.univ (fun n _ => sol_mul_hasGeoBound (.H m n) (.v n m)) hnorm]
    refine Finset.sum_congr rfl fun n _ =>
      fpsEval_mul (sol_hasGeoBound (.H m n)) (sol_hasGeoBound (.v n m)) hnorm
  rw [hsum1, hsum2]; ring

lemma ric_G_sol_tang {a t : ℝ} {x : Point 5}
    (ha : a ∈ Metric.ball (0 : ℝ) eps_sol) (ht : t ∈ Metric.ball (0 : ℝ) eps_sol)
    (hx : x ∈ Metric.ball (0 : Point 5) eps_sol) (i j : Fin 4) :
    (∑ k : Fin 5, (partialAt (fun y => christoffel (G_sol a t) y k i.castSucc j.castSucc) x k -
      partialAt (fun y => christoffel (G_sol a t) y k k j.castSucc) x i.castSucc +
      ∑ l : Fin 5, (christoffel (G_sol a t) x k k l * christoffel (G_sol a t) x l i.castSucc j.castSucc -
        christoffel (G_sol a t) x k i.castSucc l * christoffel (G_sol a t) x l k j.castSucc))) = 0 := by
  have hmem := embed6_mem_ball ha ht hx
  have hmem4 : embed6 a t x ∈ Metric.ball (0 : Fin 6 → ℝ) (1 / (4 * R_sol)) :=
    Metric.ball_subset_ball eps_sol_le_div_four hmem
  have hnorm : ‖embed6 a t x‖ < 1 / R_sol :=
    (by simpa [Metric.mem_ball, dist_zero_right] using hmem : ‖embed6 a t x‖ < eps_sol).trans eps_sol_lt_div_one
  have hnorm2 : ‖embed6 a t x‖ < 1 / (2 * R_sol) := by
    have : ‖embed6 a t x‖ < eps_sol := by simpa [Metric.mem_ball, dist_zero_right] using hmem
    have hlt : eps_sol < 1 / (2 * R_sol) := by
      unfold eps_sol; have := R_sol_pos; rw [div_lt_div_iff₀ (by linarith) (by linarith)]; linarith
    exact this.trans hlt
  have hpd_chr : ∀ l r s m : Fin 5,
      partialAt (fun y => christoffel (G_sol a t) y l r s) x m =
      if hm : m.val = 0 then 0 else fpsEval (fpsDeriv ⟨m.val + 1, by omega⟩ (chrFPS l r s)) (embed6 a t x) := by
    intro l r s m
    have hev : (fun y => christoffel (G_sol a t) y l r s) =ᶠ[𝓝 x]
        fun y => fpsEval (chrFPS l r s) (embed6 a t y) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
      exact christoffel_G_sol_eq ha ht hy l r s
    unfold partialAt
    rw [hev.fderiv_eq]
    obtain ⟨C, hgb⟩ := chrFPS_hasGeoBound l r s
    split_ifs with hm
    · have hm0 : m = 0 := Fin.ext hm; subst hm0
      exact partialAt_fpsEval_embed6_zero hgb hmem4
    · exact partialAt_fpsEval_embed6_pos hgb hmem4 m hm
  have hchr : ∀ l r s : Fin 5, christoffel (G_sol a t) x l r s = fpsEval (chrFPS l r s) (embed6 a t x) :=
    fun l r s => christoffel_G_sol_eq ha ht hx l r s
  have hS1 : (∑ k : Fin 5, partialAt (fun y => christoffel (G_sol a t) y k i.castSucc j.castSucc) x k) =
      (∑ k' : Fin 4, if hk : k'.val = 0 then (0 : ℝ) else fpsEval (fpsDeriv ⟨k'.val + 1, by omega⟩ (gam4At sol k' i j)) (embed6 a t x)) -
      (1 / 2 : ℝ) * fpsEval (pdeRHS sol (.v i j)) (embed6 a t x) := by
    rw [Fin.sum_univ_castSucc]
    have hlast : partialAt (fun y => christoffel (G_sol a t) y (Fin.last 4) i.castSucc j.castSucc) x (Fin.last 4) =
        -(1 / 2 : ℝ) * fpsEval (pdeRHS sol (.v i j)) (embed6 a t x) := by
      rw [hpd_chr, dif_neg (by decide)]
      have h5 : (⟨(Fin.last 4 : Fin 5).val + 1, by omega⟩ : Fin 6) = 5 := rfl
      rw [h5, chrFPS_last_castSucc_castSucc, fpsDeriv_smul, sol_pde (.v i j), fpsEval_smul]
    rw [hlast]
    have hcast : ∀ k' : Fin 4,
        partialAt (fun y => christoffel (G_sol a t) y k'.castSucc i.castSucc j.castSucc) x k'.castSucc =
        if hk : k'.val = 0 then 0 else fpsEval (fpsDeriv ⟨k'.val + 1, by omega⟩ (gam4At sol k' i j)) (embed6 a t x) := by
      intro k'; rw [hpd_chr, chrFPS_castSucc_castSucc_castSucc]
      simp only [Fin.val_castSucc]
    simp_rw [hcast]; ring
  have hS2 : (∑ k : Fin 5, partialAt (fun y => christoffel (G_sol a t) y k k j.castSucc) x i.castSucc) =
      if hi : i.val = 0 then 0 else fpsEval (fpsDeriv ⟨i.val + 1, by omega⟩ (∑ k' : Fin 4, gam4At sol k' k' j)) (embed6 a t x) := by
    rw [Fin.sum_univ_castSucc]
    have hlast : partialAt (fun y => christoffel (G_sol a t) y (Fin.last 4) (Fin.last 4) j.castSucc) x i.castSucc = 0 := by
      rw [hpd_chr]; split_ifs
      · rfl
      · rw [chrFPS_last_last, fpsDeriv_zero, fpsEval_zero]
    rw [hlast, add_zero]
    have hcast : ∀ k' : Fin 4,
        partialAt (fun y => christoffel (G_sol a t) y k'.castSucc k'.castSucc j.castSucc) x i.castSucc =
        if hi : i.val = 0 then 0 else fpsEval (fpsDeriv ⟨i.val + 1, by omega⟩ (gam4At sol k' k' j)) (embed6 a t x) := by
      intro k'; rw [hpd_chr, chrFPS_castSucc_castSucc_castSucc]; simp only [Fin.val_castSucc]
    simp_rw [hcast]
    split_ifs with hi
    · simp
    · rw [fpsDeriv_sum, fpsEval_sum Finset.univ (fun k' _ => (gam4At_hasGeoBound k' k' j).deriv _) hnorm2]
  have hS3 : (∑ k : Fin 5, ∑ l : Fin 5,
      (christoffel (G_sol a t) x k k l * christoffel (G_sol a t) x l i.castSucc j.castSucc -
       christoffel (G_sol a t) x k i.castSucc l * christoffel (G_sol a t) x l k j.castSucc)) =
      (∑ k' : Fin 4, ∑ l' : Fin 4,
        (fpsEval (gam4At sol k' k' l') (embed6 a t x) * fpsEval (gam4At sol l' i j) (embed6 a t x) -
         fpsEval (gam4At sol k' i l') (embed6 a t x) * fpsEval (gam4At sol l' k' j) (embed6 a t x))) +
      (1 / 2 : ℝ) * (∑ m : Fin 4, ∑ n : Fin 4,
        fpsEval (sol (.v i m)) (embed6 a t x) * (fpsEval (sol (.H m n)) (embed6 a t x) * fpsEval (sol (.v n j)) (embed6 a t x))) -
      (1 / 4 : ℝ) * (∑ m : Fin 4, ∑ n : Fin 4,
        fpsEval (sol (.H m n)) (embed6 a t x) * fpsEval (sol (.v n m)) (embed6 a t x)) * fpsEval (sol (.v i j)) (embed6 a t x) := by
    simp_rw [hchr]
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.sum_univ_castSucc (n := 4)]
    have h44 : ∀ r : Fin 5, fpsEval (chrFPS (Fin.last 4) (Fin.last 4) r) (embed6 a t x) = 0 := fun r => by
      rw [chrFPS_last_last, fpsEval_zero]
    have h4last : ∀ r : Fin 5, fpsEval (chrFPS (Fin.last 4) r (Fin.last 4)) (embed6 a t x) = 0 := fun r =>
      Fin.lastCases (by rw [chrFPS_last_last, fpsEval_zero])
        (fun r' => by rw [chrFPS_last_castSucc_last, fpsEval_zero]) r
    have h4_tang : ∀ r s : Fin 4,
        fpsEval (chrFPS (Fin.last 4) r.castSucc s.castSucc) (embed6 a t x) =
        -(1 / 2 : ℝ) * fpsEval (sol (.v r s)) (embed6 a t x) := fun r s => by
      rw [chrFPS_last_castSucc_castSucc, fpsEval_smul]
    have hl_4 : ∀ l' r : Fin 4,
        fpsEval (chrFPS l'.castSucc r.castSucc (Fin.last 4)) (embed6 a t x) =
        (1 / 2 : ℝ) * ∑ m : Fin 4, fpsEval (sol (.H l' m)) (embed6 a t x) * fpsEval (sol (.v r m)) (embed6 a t x) := by
      intro l' r
      rw [chrFPS_castSucc_castSucc_last, fpsEval_smul,
          fpsEval_sum Finset.univ (fun m _ => sol_mul_hasGeoBound (.H l' m) (.v r m)) hnorm]
      congr 1; refine Finset.sum_congr rfl fun m _ =>
        fpsEval_mul (sol_hasGeoBound (.H l' m)) (sol_hasGeoBound (.v r m)) hnorm
    have h4_l : ∀ l' r : Fin 4,
        fpsEval (chrFPS l'.castSucc (Fin.last 4) r.castSucc) (embed6 a t x) =
        (1 / 2 : ℝ) * ∑ m : Fin 4, fpsEval (sol (.H l' m)) (embed6 a t x) * fpsEval (sol (.v r m)) (embed6 a t x) := by
      intro l' r
      rw [chrFPS_castSucc_last_castSucc, fpsEval_smul,
          fpsEval_sum Finset.univ (fun m _ => sol_mul_hasGeoBound (.H l' m) (.v r m)) hnorm]
      congr 1; refine Finset.sum_congr rfl fun m _ =>
        fpsEval_mul (sol_hasGeoBound (.H l' m)) (sol_hasGeoBound (.v r m)) hnorm
    simp only [h44, h4last, h4_tang, hl_4, h4_l, chrFPS_castSucc_castSucc_castSucc,
      zero_mul, mul_zero, zero_sub, sub_zero, add_zero]
    rw [Finset.sum_add_distrib]
    have hextra1 : (∑ k' : Fin 4,
        ((1 / 2 : ℝ) * (∑ m : Fin 4, fpsEval (sol (.H k' m)) (embed6 a t x) * fpsEval (sol (.v k' m)) (embed6 a t x)) *
          (-(1 / 2 : ℝ) * fpsEval (sol (.v i j)) (embed6 a t x)) -
        (1 / 2 : ℝ) * (∑ m : Fin 4, fpsEval (sol (.H k' m)) (embed6 a t x) * fpsEval (sol (.v i m)) (embed6 a t x)) *
          (-(1 / 2 : ℝ) * fpsEval (sol (.v k' j)) (embed6 a t x)))) =
        -(1 / 4 : ℝ) * (∑ m : Fin 4, ∑ n : Fin 4,
          fpsEval (sol (.H m n)) (embed6 a t x) * fpsEval (sol (.v n m)) (embed6 a t x)) * fpsEval (sol (.v i j)) (embed6 a t x) +
        (1 / 4 : ℝ) * (∑ m : Fin 4, ∑ n : Fin 4,
          fpsEval (sol (.v i m)) (embed6 a t x) * (fpsEval (sol (.H m n)) (embed6 a t x) * fpsEval (sol (.v n j)) (embed6 a t x))) := by
      rw [Finset.sum_sub_distrib]
      have ha_eq : (∑ k' : Fin 4,
          (1 / 2 : ℝ) * (∑ m : Fin 4, fpsEval (sol (.H k' m)) (embed6 a t x) * fpsEval (sol (.v k' m)) (embed6 a t x)) *
            (-(1 / 2 : ℝ) * fpsEval (sol (.v i j)) (embed6 a t x))) =
          -(1 / 4 : ℝ) * (∑ m : Fin 4, ∑ n : Fin 4,
            fpsEval (sol (.H m n)) (embed6 a t x) * fpsEval (sol (.v n m)) (embed6 a t x)) * fpsEval (sol (.v i j)) (embed6 a t x) := by
        have hmul : -(1 / 4 : ℝ) * (∑ m : Fin 4, ∑ n : Fin 4,
              fpsEval (sol (.H m n)) (embed6 a t x) * fpsEval (sol (.v n m)) (embed6 a t x)) * fpsEval (sol (.v i j)) (embed6 a t x) =
            ∑ k' : Fin 4, -(1 / 4 : ℝ) * (∑ m : Fin 4,
              fpsEval (sol (.H k' m)) (embed6 a t x) * fpsEval (sol (.v m k')) (embed6 a t x)) * fpsEval (sol (.v i j)) (embed6 a t x) := by
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [hmul]
        refine Finset.sum_congr rfl fun k' _ => ?_
        have hsym : ∑ m : Fin 4, fpsEval (sol (.H k' m)) (embed6 a t x) * fpsEval (sol (.v k' m)) (embed6 a t x) =
            ∑ m : Fin 4, fpsEval (sol (.H k' m)) (embed6 a t x) * fpsEval (sol (.v m k')) (embed6 a t x) :=
          Finset.sum_congr rfl fun m _ => by rw [sol_v_symm k' m]
        rw [hsym]; ring
      have hb_eq : (∑ k' : Fin 4,
          (1 / 2 : ℝ) * (∑ m : Fin 4, fpsEval (sol (.H k' m)) (embed6 a t x) * fpsEval (sol (.v i m)) (embed6 a t x)) *
            (-(1 / 2 : ℝ) * fpsEval (sol (.v k' j)) (embed6 a t x))) =
          -(1 / 4 : ℝ) * (∑ m : Fin 4, ∑ n : Fin 4,
            fpsEval (sol (.v i m)) (embed6 a t x) * (fpsEval (sol (.H m n)) (embed6 a t x) * fpsEval (sol (.v n j)) (embed6 a t x))) := by
        rw [Finset.mul_sum]
        have h1 : (∑ k' : Fin 4,
            (1 / 2 : ℝ) * (∑ m : Fin 4, fpsEval (sol (.H k' m)) (embed6 a t x) * fpsEval (sol (.v i m)) (embed6 a t x)) *
              (-(1 / 2 : ℝ) * fpsEval (sol (.v k' j)) (embed6 a t x))) =
            ∑ k' : Fin 4, ∑ m : Fin 4, -(1 / 4 : ℝ) *
              (fpsEval (sol (.v i m)) (embed6 a t x) * (fpsEval (sol (.H m k')) (embed6 a t x) * fpsEval (sol (.v k' j)) (embed6 a t x))) := by
          refine Finset.sum_congr rfl fun k' _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [sol_H_symm k' m]; ring
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => by rw [← Finset.mul_sum]
      rw [ha_eq, hb_eq]; ring
    have hextra2 : (∑ l' : Fin 4,
        -(-(1 / 2 : ℝ) * fpsEval (sol (.v i l')) (embed6 a t x) *
          ((1 / 2 : ℝ) * ∑ m : Fin 4, fpsEval (sol (.H l' m)) (embed6 a t x) * fpsEval (sol (.v j m)) (embed6 a t x)))) =
        (1 / 4 : ℝ) * (∑ m : Fin 4, ∑ n : Fin 4,
          fpsEval (sol (.v i m)) (embed6 a t x) * (fpsEval (sol (.H m n)) (embed6 a t x) * fpsEval (sol (.v n j)) (embed6 a t x))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l' _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [sol_v_symm j m]; ring
    rw [hextra1, hextra2]; ring
  have hcomb : (∑ k : Fin 5, (partialAt (fun y => christoffel (G_sol a t) y k i.castSucc j.castSucc) x k -
      partialAt (fun y => christoffel (G_sol a t) y k k j.castSucc) x i.castSucc +
      ∑ l : Fin 5, (christoffel (G_sol a t) x k k l * christoffel (G_sol a t) x l i.castSucc j.castSucc -
        christoffel (G_sol a t) x k i.castSucc l * christoffel (G_sol a t) x l k j.castSucc))) =
      (∑ k : Fin 5, partialAt (fun y => christoffel (G_sol a t) y k i.castSucc j.castSucc) x k) -
      (∑ k : Fin 5, partialAt (fun y => christoffel (G_sol a t) y k k j.castSucc) x i.castSucc) +
      (∑ k : Fin 5, ∑ l : Fin 5,
        (christoffel (G_sol a t) x k k l * christoffel (G_sol a t) x l i.castSucc j.castSucc -
         christoffel (G_sol a t) x k i.castSucc l * christoffel (G_sol a t) x l k j.castSucc)) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hcomb, hS1, hS2, hS3, pdeRHS_v_eval ha ht hx i j, ric4At_eval ha ht hx i j]
  ring

/-! Initial conditions at `x 4 = 0` -/

lemma fpsEval_at_w_zero {f g : FPS 6} {x : Fin 6 → ℝ} (hx5 : x 5 = 0)
    (heq : ∀ γ, γ 5 = 0 → f γ = g γ) (hg0 : ∀ γ, γ 5 ≠ 0 → g γ = 0) :
    fpsEval f x = fpsEval g x := by
  unfold fpsEval homog
  refine tsum_congr fun n => Finset.sum_congr rfl fun γ _ => ?_
  by_cases h5 : γ 5 = 0
  · rw [heq γ h5]
  · have hprod : ∏ i : Fin 6, (x i) ^ (γ i) = 0 := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (5 : Fin 6)), hx5, zero_pow h5, zero_mul]
    rw [hprod, mul_zero, mul_zero]

lemma q2FPS_zero_of_w_ne {i j : Fin 4} {γ : MultiIdx 6} (h5 : γ 5 ≠ 0) :
    q2FPS i j γ = 0 := by
  have hexp : ∀ δ : MultiIdx 6, δ 5 ≠ 0 → expSeries δ = 0 := fun δ h => by simp [expSeries, h]
  have hf0 : ∀ δ : MultiIdx 6, δ 5 ≠ 0 → f0FPS δ = 0 := fun δ h => by
    unfold f0FPS; rw [fpsMul_monoFPS]; split_ifs with hle
    · apply hexp; have : (δ - (Pi.single 0 1 : MultiIdx 6)) 5 = δ 5 := by simp
      omega
    · rfl
  have hderiv : ∀ f : FPS 6, (∀ δ, δ 5 ≠ 0 → f δ = 0) → ∀ δ, δ 5 ≠ 0 → fpsDeriv 2 f δ = 0 := by
    intro f hf δ h; unfold fpsDeriv
    have h5' : Function.update δ 2 (δ 2 + 1) 5 ≠ 0 := by
      rw [Function.update_of_ne (by decide : (5 : Fin 6) ≠ 2)]; exact h
    rw [hf _ h5', mul_zero]
  have hf1 : ∀ δ : MultiIdx 6, δ 5 ≠ 0 → f1FPS δ = 0 := hderiv f0FPS hf0
  have hf2 : ∀ δ : MultiIdx 6, δ 5 ≠ 0 → f2FPS δ = 0 := hderiv f1FPS hf1
  have hf3 : ∀ δ : MultiIdx 6, δ 5 ≠ 0 → f3FPS δ = 0 := hderiv f2FPS hf2
  unfold q2FPS
  split_ifs
  · simp [hf0 γ h5]
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [fpsMul_monoFPS]; split_ifs with hle
    · have : (γ - (Pi.single 3 1 : MultiIdx 6)) 5 = γ 5 := by simp
      rw [hf1 _ (by omega), mul_zero]
    · simp
  · simp only [Pi.neg_apply]; rw [fpsMul_monoFPS]; split_ifs with hle
    · have : (γ - (![0, 0, 0, 2, 1, 0] : MultiIdx 6)) 5 = γ 5 := rfl
      rw [hf3 _ (by omega), neg_zero]
    · simp
  · simp only [Pi.neg_apply]; rw [fpsMul_monoFPS]; split_ifs with hle
    · have : (γ - (![0, 0, 0, 2, 0, 0] : MultiIdx 6)) 5 = γ 5 := rfl
      rw [hf2 _ (by omega), neg_zero]
    · simp
  · rfl

lemma hasGeoBound_of_pow_bound {f : FPS 6} {C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hf : ∀ γ, |f γ| ≤ C * R ^ (totalDeg γ)) : HasGeoBound f C (24 * R) := by
  have hmaj : MajorizesLe (fun _ => True) (liftFPS (fun _ : Fin 6 => 4 * R) (fun n => C * gSeq n)) f := by
    intro γ _
    refine (hf γ).trans ?_
    dsimp only [liftFPS]
    have hprod : (∏ _i : Fin 6, (4 * R) ^ (γ _i)) = (4 * R) ^ (totalDeg γ) := by
      rw [Finset.prod_pow_eq_pow_sum]; rfl
    rw [hprod]
    cases hdeg : totalDeg γ with
    | zero =>
      have hγ0 : γ = 0 := by
        ext i; have := Finset.single_le_sum (fun j _ => Nat.zero_le (γ j)) (Finset.mem_univ i)
        rw [← totalDeg, hdeg] at this; simp only [Pi.zero_apply]; omega
      subst hγ0; simp [gSeq, multCoeff, totalDeg]
    | succ m =>
      have hcat : (1 / 4 : ℝ) ^ (m + 1) ≤ gSeq (m + 1) := by simpa [gSeq] using cat_ge_pow (m + 1) (by omega)
      have hmc : 1 ≤ multCoeff γ := multCoeff_ge_one γ
      have hpow : R ^ (m + 1) = (1 / 4 : ℝ) ^ (m + 1) * (4 * R) ^ (m + 1) := by
        rw [← mul_pow]; congr 1; ring
      rw [hpow]
      have h1 : (1 / 4 : ℝ) ^ (m + 1) * 1 ≤ gSeq (m + 1) * multCoeff γ :=
        mul_le_mul hcat hmc zero_le_one (gSeq_nonneg _)
      have h2 := mul_le_mul_of_nonneg_left h1 hC
      have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg (by linarith : 0 ≤ 4 * R) (m + 1))
      linarith
  have hsum : ∑ _i : Fin 6, (4 * R) = 24 * R := by norm_num; ring
  have hgb := HasGeoBound.of_majorizes_liftFPS hC (by rw [hsum]; positivity) hmaj
  rwa [hsum] at hgb

lemma fpsEval_q2FPS {a t : ℝ} {x : Point 5}
    (ha : a ∈ Metric.ball (0 : ℝ) eps_sol) (ht : t ∈ Metric.ball (0 : ℝ) eps_sol)
    (hx : x ∈ Metric.ball (0 : Point 5) eps_sol) (i j : Fin 4) :
    let f₀ : ℝ → ℝ := fun u => a * Real.exp (u / (1 + t * u))
    let f₁ := deriv f₀
    let f₂ := deriv f₁
    let f₃ := deriv f₂
    let q : Matrix (Fin 4) (Fin 4) ℝ :=
      !![f₀ (x 1), 0, -x 2 * f₁ (x 1), 0;
         0, 0, 0, -(x 2)^2 * x 3 * f₃ (x 1) / 2;
         -x 2 * f₁ (x 1), 0, 0, 0;
         0, -(x 2)^2 * x 3 * f₃ (x 1) / 2, 0, -(x 2)^2 * f₂ (x 1) / 2]
    fpsEval (q2FPS i j) (embed6 a t x) = 2 * q i j := by
  intro f₀ f₁ f₂ f₃ q
  have hgb0 : HasGeoBound f0FPS 1 (24 * 2) := hasGeoBound_of_pow_bound zero_le_one (by norm_num) abs_f0FPS_le
  have hgb1 : HasGeoBound f1FPS 4 (24 * 4) := hasGeoBound_of_pow_bound (by norm_num) (by norm_num) abs_f1FPS_le
  have hgb2 : HasGeoBound f2FPS 32 (24 * 8) := hasGeoBound_of_pow_bound (by norm_num) (by norm_num) abs_f2FPS_le
  have hgb3 : HasGeoBound f3FPS 512 (24 * 16) := hasGeoBound_of_pow_bound (by norm_num) (by norm_num) abs_f3FPS_le
  have heps_lt : eps_sol < 1 / (4 * (24 * 16)) := by
    unfold eps_sol R_sol majR majL; norm_num
  have hball_u : ∀ u ∈ Metric.ball (0 : ℝ) eps_sol,
      (![a, t, u, x 2, x 3, x 4] : Fin 6 → ℝ) ∈ Metric.ball (0 : Fin 6 → ℝ) eps_sol := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at ha ht hx hu ⊢
    rw [pi_norm_lt_iff eps_sol_pos]
    intro k; fin_cases k
    · exact ha
    · exact ht
    · exact hu
    · exact (norm_le_pi_norm x 2).trans_lt hx
    · exact (norm_le_pi_norm x 3).trans_lt hx
    · exact (norm_le_pi_norm x 4).trans_lt hx
  have hf0_eq : ∀ u ∈ Metric.ball (0 : ℝ) eps_sol,
      fpsEval f0FPS ![a, t, u, x 2, x 3, x 4] = f₀ u := by
    intro u hu
    have hbu := hball_u u hu
    have hnorm48 : ‖(![a, t, u, x 2, x 3, x 4] : Fin 6 → ℝ)‖ < 1 / (4 * 48) := by
      have : ‖(![a, t, u, x 2, x 3, x 4] : Fin 6 → ℝ)‖ < eps_sol := by simpa [Metric.mem_ball, dist_zero_right] using hbu
      exact this.trans (heps_lt.trans (by norm_num))
    have hnorm48' : ‖(![a, t, u, x 2, x 3, x 4] : Fin 6 → ℝ)‖ < 1 / 48 := hnorm48.trans (by norm_num)
    unfold f0FPS
    have hgb_x0 : HasGeoBound (monoFPS (Pi.single 0 1 : MultiIdx 6)) 1 48 :=
      (HasGeoBound_monoFPS (Pi.single 0 1 : MultiIdx 6)).mono_R (by norm_num)
    rw [fpsEval_mul hgb_x0 expSeries_hasGeoBound hnorm48', fpsEval_monoFPS,
        fpsEval_expSeries a t u (x 2) (x 3) (x 4) hnorm48]
    rw [Fin.prod_univ_six]; simp [f₀]
  -- Helper: deriv of fpsEval along coord 2
  have hderiv_u : ∀ (g : FPS 6) (C R : ℝ) (hgb : HasGeoBound g C R) (hR : eps_sol ≤ 1 / (4 * R))
      (u : ℝ) (hu : u ∈ Metric.ball (0 : ℝ) eps_sol),
      deriv (fun s => fpsEval g ![a, t, s, x 2, x 3, x 4]) u =
      fpsEval (fpsDeriv 2 g) ![a, t, u, x 2, x 3, x 4] := by
    intro g C R hgb hR u hu
    have hbu := Metric.ball_subset_ball hR (hball_u u hu)
    have hbu2 : (![a, t, u, x 2, x 3, x 4] : Fin 6 → ℝ) ∈ Metric.ball (0 : Fin 6 → ℝ) (1 / (2 * R)) :=
      Metric.ball_subset_ball (by have := hgb.2.1; rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith) hbu
    have hdiff : HasFDerivAt (fpsEval g) (fderiv ℝ (fpsEval g) ![a, t, u, x 2, x 3, x 4]) ![a, t, u, x 2, x 3, x 4] :=
      (fpsEval_analyticOnNhd hgb _ hbu2).differentiableAt.hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ => (![a, t, s, x 2, x 3, x 4] : Fin 6 → ℝ)) (Pi.single 2 (1 : ℝ)) u := by
      have heq : (fun s : ℝ => (![a, t, s, x 2, x 3, x 4] : Fin 6 → ℝ)) =
          fun s => (![a, t, 0, x 2, x 3, x 4] : Fin 6 → ℝ) + s • (Pi.single 2 (1 : ℝ) : Fin 6 → ℝ) := by
        ext s k; fin_cases k <;> simp
      rw [heq]
      have hadd := (hasDerivAt_const u (![a, t, 0, x 2, x 3, x 4] : Fin 6 → ℝ)).fun_add
        ((hasDerivAt_id u).smul_const (Pi.single 2 (1 : ℝ)))
      exact hadd.congr_deriv (by simp)
    have hcomp : HasDerivAt (fun s => fpsEval g ![a, t, s, x 2, x 3, x 4])
        (fderiv ℝ (fpsEval g) ![a, t, u, x 2, x 3, x 4] (Pi.single 2 1)) u := by
      change HasDerivAt (fpsEval g ∘ fun s : ℝ => (![a, t, s, x 2, x 3, x 4] : Fin 6 → ℝ)) _ u
      exact hdiff.comp_hasDerivAt u hline
    rw [hcomp.deriv, fpsEval_deriv hgb hbu 2]
  have hf1_eq : ∀ u ∈ Metric.ball (0 : ℝ) eps_sol,
      fpsEval f1FPS ![a, t, u, x 2, x 3, x 4] = f₁ u := by
    intro u hu
    have hev : (fun s => fpsEval f0FPS ![a, t, s, x 2, x 3, x 4]) =ᶠ[𝓝 u] f₀ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hu] with s hs
      exact hf0_eq s hs
    rw [show f₁ u = deriv f₀ u from rfl, ← hev.deriv_eq]
    exact (hderiv_u f0FPS 1 (24 * 2) hgb0 (heps_lt.le.trans (by norm_num)) u hu).symm
  have hf2_eq : ∀ u ∈ Metric.ball (0 : ℝ) eps_sol,
      fpsEval f2FPS ![a, t, u, x 2, x 3, x 4] = f₂ u := by
    intro u hu
    have hev : (fun s => fpsEval f1FPS ![a, t, s, x 2, x 3, x 4]) =ᶠ[𝓝 u] f₁ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hu] with s hs
      exact hf1_eq s hs
    rw [show f₂ u = deriv f₁ u from rfl, ← hev.deriv_eq]
    exact (hderiv_u f1FPS 4 (24 * 4) hgb1 (heps_lt.le.trans (by norm_num)) u hu).symm
  have hf3_eq : ∀ u ∈ Metric.ball (0 : ℝ) eps_sol,
      fpsEval f3FPS ![a, t, u, x 2, x 3, x 4] = f₃ u := by
    intro u hu
    have hev : (fun s => fpsEval f2FPS ![a, t, s, x 2, x 3, x 4]) =ᶠ[𝓝 u] f₂ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hu] with s hs
      exact hf2_eq s hs
    rw [show f₃ u = deriv f₂ u from rfl, ← hev.deriv_eq]
    exact (hderiv_u f2FPS 32 (24 * 8) hgb2 (heps_lt.le.trans (by norm_num)) u hu).symm
  have hx1 : x 1 ∈ Metric.ball (0 : ℝ) eps_sol := by
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    exact (norm_le_pi_norm x 1).trans_lt hx
  have hnorm_e : ‖embed6 a t x‖ < 1 / (24 * 16) := by
    have : ‖embed6 a t x‖ < eps_sol := by simpa [Metric.mem_ball, dist_zero_right] using embed6_mem_ball ha ht hx
    exact this.trans (heps_lt.trans (by norm_num))
  have h0_val := hf0_eq (x 1) hx1
  have h1_val := hf1_eq (x 1) hx1
  have h2_val := hf2_eq (x 1) hx1
  have h3_val := hf3_eq (x 1) hx1
  have heval0 : fpsEval ((2 : ℝ) • f0FPS) (embed6 a t x) = 2 * f₀ (x 1) := by
    rw [fpsEval_smul, show embed6 a t x = ![a, t, x 1, x 2, x 3, x 4] from rfl, h0_val]
  have heval1 : fpsEval ((-2 : ℝ) • fpsMul (monoFPS (Pi.single 3 1 : MultiIdx 6)) f1FPS) (embed6 a t x) =
      2 * (-x 2 * f₁ (x 1)) := by
    rw [fpsEval_smul,
        fpsEval_mul ((HasGeoBound_monoFPS (Pi.single 3 1 : MultiIdx 6)).mono_R (by norm_num))
          (hgb1.mono_R (by norm_num)) hnorm_e,
        fpsEval_monoFPS, Fin.prod_univ_six]
    simp only [embed6, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 6) ≠ 3),
      Pi.single_eq_of_ne (by decide : (1 : Fin 6) ≠ 3), Pi.single_eq_of_ne (by decide : (2 : Fin 6) ≠ 3),
      Pi.single_eq_of_ne (by decide : (4 : Fin 6) ≠ 3), Pi.single_eq_of_ne (by decide : (5 : Fin 6) ≠ 3),
      pow_zero, pow_one, one_mul, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
    rw [h1_val]; ring
  have heval3 : fpsEval (-fpsMul (monoFPS ![0, 0, 0, 2, 1, 0]) f3FPS) (embed6 a t x) =
      2 * (-(x 2)^2 * x 3 * f₃ (x 1) / 2) := by
    rw [fpsEval_neg,
        fpsEval_mul ((HasGeoBound_monoFPS (![0, 0, 0, 2, 1, 0] : MultiIdx 6)).mono_R (by norm_num)) hgb3 hnorm_e,
        fpsEval_monoFPS, Fin.prod_univ_six]
    simp only [embed6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, pow_zero, pow_one, one_mul, mul_one]
    rw [h3_val]; ring
  have heval2 : fpsEval (-fpsMul (monoFPS ![0, 0, 0, 2, 0, 0]) f2FPS) (embed6 a t x) =
      2 * (-(x 2)^2 * f₂ (x 1) / 2) := by
    rw [fpsEval_neg,
        fpsEval_mul ((HasGeoBound_monoFPS (![0, 0, 0, 2, 0, 0] : MultiIdx 6)).mono_R (by norm_num))
          (hgb2.mono_R (by norm_num)) hnorm_e,
        fpsEval_monoFPS, Fin.prod_univ_six]
    simp only [embed6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, pow_zero, one_mul, mul_one]
    rw [h2_val]; ring
  have hevalz : fpsEval (0 : FPS 6) (embed6 a t x) = 2 * 0 := by rw [fpsEval_zero, mul_zero]
  fin_cases i <;> fin_cases j
  · exact heval0
  · exact hevalz
  · exact heval1
  · exact hevalz
  · exact hevalz
  · exact hevalz
  · exact hevalz
  · exact heval3
  · exact heval1
  · exact hevalz
  · exact hevalz
  · exact hevalz
  · exact hevalz
  · exact heval3
  · exact hevalz
  · exact heval2

/-! Final Assembly of H1 -/

theorem H1_local_proof :
    let flat : Matrix (Fin 5) (Fin 5) ℝ :=
      !![0, 1, 0, 0, 0; 1, 0, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]
    let ric (g : Coefficients 5) (x : Point 5) (i j : Fin 5) : ℝ :=
      ∑ k, (partialAt (fun y => christoffel g y k i j) x k -
        partialAt (fun y => christoffel g y k k j) x i +
        ∑ l, (christoffel g x k k l * christoffel g x l i j -
          christoffel g x k i l * christoffel g x l k j))
    let q (a t : ℝ) (p : Point 4) : Matrix (Fin 4) (Fin 4) ℝ :=
      let f₀ : ℝ → ℝ := fun u => a * Real.exp (u / (1 + t * u))
      let f₁ := deriv f₀
      let f₂ := deriv f₁
      let f₃ := deriv f₂
      !![f₀ (p 1), 0, -p 2 * f₁ (p 1), 0;
         0, 0, 0, -(p 2)^2 * p 3 * f₃ (p 1) / 2;
         -p 2 * f₁ (p 1), 0, 0, 0;
         0, -(p 2)^2 * p 3 * f₃ (p 1) / 2, 0, -(p 2)^2 * f₂ (p 1) / 2]
    ∃ (ε : ℝ) (_ : 0 < ε) (G : ℝ → ℝ → Coefficients 5),
      (∀ i j, AnalyticOnNhd ℝ (fun p : (ℝ × ℝ) × Point 5 => G p.1.1 p.1.2 p.2 i j)
        ((Metric.ball 0 ε ×ˢ Metric.ball 0 ε) ×ˢ Metric.ball 0 ε)) ∧
      ∀ a ∈ Metric.ball (0 : ℝ) ε, ∀ t ∈ Metric.ball (0 : ℝ) ε,
        (∀ x ∈ Metric.ball (0 : Point 5) ε, (G a t x).IsSymm) ∧
        (∀ x ∈ Metric.ball (0 : Point 5) ε, G a t x 4 4 = 1 ∧ ∀ i : Fin 4, G a t x i.castSucc 4 = 0) ∧
        (∀ x ∈ Metric.ball (0 : Point 5) ε, ∀ i j, partialAt (fun y => G a t y i j) x 0 = 0) ∧
        (∀ x ∈ Metric.ball (0 : Point 5) ε, ∀ i j : Fin 4, ric (G a t) x i.castSucc j.castSucc = 0) ∧
        ∀ x ∈ Metric.ball (0 : Point 5) ε, x 4 = 0 →
          G a t x = flat ∧
          ∀ i j : Fin 4, partialAt (fun y => G a t y i.castSucc j.castSucc) x 4 =
            2 * q a t (fun k => x k.castSucc) i j := by
  refine ⟨eps_sol, eps_sol_pos, G_sol, ?_, ?_⟩
  · intro i j
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [G_sol, blockDiag5_last_last]; exact analyticOnNhd_const
      · simp only [G_sol, blockDiag5_last_castSucc]; exact analyticOnNhd_const
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [G_sol, blockDiag5_castSucc_last]; exact analyticOnNhd_const
      · intro p hp
        have heq : (fun q : (ℝ × ℝ) × Point 5 => G_sol q.1.1 q.1.2 q.2 i'.castSucc j'.castSucc) =
            fun q => fpsEval (sol (.h i' j')) (embedCLM q) := by
          ext q; simp only [G_sol, hMat, blockDiag5_castSucc_castSucc, Matrix.of_apply, embedCLM_apply]
        rw [heq]
        have hmem : embedCLM p ∈ Metric.ball (0 : Fin 6 → ℝ) (1 / (2 * R_sol)) := by
          rw [embedCLM_apply]
          have h1 := embed6_mem_ball hp.1.1 hp.1.2 hp.2
          exact Metric.ball_subset_ball (by
            unfold eps_sol; have := R_sol_pos; rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith) h1
        exact (fpsEval_analyticOnNhd (sol_hasGeoBound (.h i' j')) _ hmem).comp (embedCLM.analyticAt p)
  · intro a ha t ht
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x _
      ext i j
      simp only [Matrix.transpose_apply]
      refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [G_sol, blockDiag5_last_last]
      · simp only [G_sol, blockDiag5_castSucc_last, blockDiag5_last_castSucc]
      · simp only [G_sol, blockDiag5_castSucc_last, blockDiag5_last_castSucc]
      · simp only [G_sol, blockDiag5_castSucc_castSucc, hMat, Matrix.of_apply]
        rw [sol_h_symm j' i']
    · intro x _
      exact ⟨blockDiag5_last_last _, fun i => blockDiag5_castSucc_last _ i⟩
    · intro x hx i j
      exact (partialAt_G_sol ha ht hx).1 i j
    · intro x hx i j
      exact ric_G_sol_tang ha ht hx i j
    · intro x hx hx4
      refine ⟨?_, ?_⟩
      · ext i j
        have hflat_eq : blockDiag5 flat4 =
            !![0, 1, 0, 0, 0; 1, 0, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1] := by
          ext r s; fin_cases r <;> fin_cases s <;> rfl
        rw [← hflat_eq]
        refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp only [G_sol, blockDiag5_last_last]
        · simp only [G_sol, blockDiag5_last_castSucc]
        · simp only [G_sol, blockDiag5_castSucc_last]
        · simp only [G_sol, blockDiag5_castSucc_castSucc, hMat, Matrix.of_apply]
          have hev := fpsEval_at_w_zero (f := sol (.h i' j')) (g := flat4 i' j' • fpsOne)
            (x := embed6 a t x) hx4
            (fun γ h0 => sol_at_zero (.h i' j') γ h0)
            (fun γ h5 => by
              have hne : γ ≠ 0 := by intro h; rw [h] at h5; exact h5 rfl
              simp [fpsOne, hne])
          rw [hev, fpsEval_smul, fpsEval_one, mul_one]
      · intro i j
        change partialAt (fun y => G_sol a t y i.castSucc j.castSucc) x (Fin.last 4) = _
        rw [(partialAt_G_sol ha ht hx).2.2.1 i j]
        have hev := fpsEval_at_w_zero (f := sol (.v i j)) (g := q2FPS i j)
          (x := embed6 a t x) hx4
          (fun γ h0 => sol_at_zero (.v i j) γ h0)
          (fun γ h5 => q2FPS_zero_of_w_ne h5)
        rw [hev]
        exact fpsEval_q2FPS ha ht hx i j

end

end OMA.P_mo_483282_R2_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_483282_R2_H2_R1_H2_R1.H1 :=
  OMA.P_mo_483282_R2_H2_R1_H2_R1_H1.H1_local_proof
