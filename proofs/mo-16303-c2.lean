import OMAStatements.S_mo_16303_c2
import Mathlib

namespace OMA.P_mo_16303_c2
open OMA.S_mo_16303_c2

lemma summ_gauss {t : ℝ} (ht : 0 < t) : Summable fun m : ℤ => Real.exp (-t * (m : ℝ) ^ 2) := by
  have h := summable_pow_mul_jacobiTheta₂_term_bound 0 (T := t / Real.pi) (by positivity) 0
  refine h.congr fun m => ?_
  simp only [pow_zero, one_mul]
  congr 1
  field_simp
  ring

lemma prod_hasSum : ∀ (n : ℕ) (f : Fin n → ℤ → ℝ), (∀ i k, 0 ≤ f i k) → (∀ i, Summable (f i)) →
    HasSum (fun k : Fin n → ℤ => ∏ i, f i (k i)) (∏ i, ∑' m, f i m) := by
  intro n
  induction n with
  | zero =>
    intro f _ _
    simp [hasSum_unique]
  | succ n ih =>
    intro f h0 hs
    have h1 := ih (fun i => f i.succ) (fun i k => h0 _ _) (fun i => hs _)
    have h2 := (hs 0).hasSum
    have h3 : Summable fun x : ℤ × (Fin n → ℤ) => f 0 x.1 * ∏ i, f (Fin.succ i) (x.2 i) :=
      Summable.mul_of_nonneg (f := f 0) (g := fun y : Fin n → ℤ => ∏ i, f (Fin.succ i) (y i))
        (hs 0) h1.summable (fun k => h0 0 k)
        (fun k => Finset.prod_nonneg fun i _ => h0 _ _)
    have h4 := HasSum.mul h2 h1 h3
    rw [Fin.prod_univ_succ]
    refine ((Fin.consEquiv (fun _ : Fin (n+1) => ℤ)).hasSum_iff
      (f := fun k : Fin (n+1) → ℤ => ∏ i, f i (k i))).1 ?_
    have e : (fun k : Fin (n+1) → ℤ => ∏ i, f i (k i)) ∘ (Fin.consEquiv (fun _ : Fin (n+1) => ℤ))
        = fun x : ℤ × (Fin n → ℤ) => f 0 x.1 * ∏ i, f (Fin.succ i) (x.2 i) := by
      funext x
      simp [Fin.prod_univ_succ, Fin.consEquiv]
    rw [e]
    exact h4

noncomputable def g (c : ℤ) (T : ℝ) (k : ℤ) : ℝ :=
  Real.exp (-((k : ℝ) ^ 2 + ((k : ℝ) + c) ^ 2) / (2 * T))

lemma g_summ (c : ℤ) {T : ℝ} (hT : 0 < T) : Summable (g c T) := by
  refine Summable.of_nonneg_of_le (fun k => (Real.exp_pos _).le) (fun k => ?_)
    (summ_gauss (t := 1 / (2 * T)) (by positivity))
  unfold g
  apply Real.exp_le_exp.2
  rw [neg_div, neg_mul, neg_le_neg_iff, one_div_mul_eq_div]
  gcongr
  nlinarith [sq_nonneg ((k : ℝ) + c)]

noncomputable def th (c : ℤ) (T : ℝ) : ℝ :=
  ∑' m : ℤ, (-1 : ℝ) ^ (m * c) * Real.exp (-Real.pi ^ 2 * (m : ℝ) ^ 2 * T)

lemma g_tsum (c : ℤ) {T : ℝ} (hT : 0 < T) :
    ∑' k, g c T k = (Real.pi * T) ^ ((1 : ℝ) / 2) * Real.exp (-(c : ℝ) ^ 2 / (4 * T)) * th c T := by
  have hpi := Real.pi_pos
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have hpi' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have ha : 0 < ((1 / (Real.pi * T) : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]; positivity
  have h := Complex.tsum_exp_neg_quadratic ha (-(c : ℂ) / (2 * Real.pi * T))
  apply Complex.ofReal_injective
  have hL : ((∑' k, g c T k : ℝ) : ℂ) = Complex.exp (-(c : ℂ) ^ 2 / (2 * T)) *
      ∑' n : ℤ, Complex.exp (-Real.pi * ((1 / (Real.pi * T) : ℝ) : ℂ) * (n : ℂ) ^ 2 +
        2 * Real.pi * (-(c : ℂ) / (2 * Real.pi * T)) * n) := by
    rw [Complex.ofReal_tsum, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [← Complex.exp_add]
    unfold g
    push_cast
    congr 1
    field_simp
    ring
  have hR : (∑' n : ℤ, Complex.exp (-Real.pi / ((1 / (Real.pi * T) : ℝ) : ℂ) *
        ((n : ℂ) + Complex.I * (-(c : ℂ) / (2 * Real.pi * T))) ^ 2)) =
      Complex.exp ((c : ℂ) ^ 2 / (4 * T)) * ((th c T : ℝ) : ℂ) := by
    unfold th
    rw [Complex.ofReal_tsum, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    have h1 : (((-1 : ℝ) ^ (m * c) : ℝ) : ℂ) = Complex.exp ((m * c : ℤ) * (Real.pi * Complex.I)) := by
      rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]; push_cast; rfl
    rw [Complex.ofReal_mul, h1, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [hL, h, hR]
  have hc : (1 : ℂ) / ((1 / (Real.pi * T) : ℝ) : ℂ) ^ ((1 : ℂ) / 2) =
      (((Real.pi * T) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) := by
    have : ((1 : ℂ) / 2) = (((1 : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, ← Complex.ofReal_cpow (by positivity), one_div (Real.pi * T),
      Real.inv_rpow (by positivity)]
    push_cast
    simp
  rw [hc]
  push_cast
  have he : Complex.exp (-(c : ℂ) ^ 2 / (4 * T)) =
      Complex.exp (-(c : ℂ) ^ 2 / (2 * T)) * Complex.exp ((c : ℂ) ^ 2 / (4 * T)) := by
    rw [← Complex.exp_add]; congr 1; field_simp; ring
  rw [he]
  ring

lemma part1 (n : ℕ) {T : ℝ} (hT : 0 < T) (a : Fin n → ℤ) :
    Summable (gaussTerm a T) ∧ latticeSum a T = mainTerm a T * ∏ i, th (a i) T := by
  have h := prod_hasSum n (fun i => g (a i) T) (fun i k => (Real.exp_pos _).le)
    (fun i => g_summ (a i) hT)
  have e : (fun k : Fin n → ℤ => ∏ i, g (a i) T (k i)) = gaussTerm a T := by
    funext k
    unfold g gaussTerm
    rw [← Real.exp_sum]
    congr 1
    rw [← Finset.sum_div, ← Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [e] at h
  refine ⟨h.summable, ?_⟩
  unfold latticeSum mainTerm
  rw [h.tsum_eq, Finset.prod_congr rfl (fun i _ => g_tsum (a i) hT), Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, ← Real.exp_sum, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    ← Finset.sum_div, Finset.sum_neg_distrib]
  congr 3
  ring

lemma sgn_abs (j : ℤ) : |(-1 : ℝ) ^ j| = 1 := by
  rw [abs_zpow]; simp

lemma th_est : ∃ K : ℝ, 0 ≤ K ∧ ∀ T : ℝ, 1 ≤ T → ∀ c : ℤ,
    |th c T - 1 - 2 * (-1 : ℝ) ^ c * Real.exp (-Real.pi ^ 2 * T)| ≤
      K * Real.exp (-Real.pi ^ 2 * T) ^ 2 := by
  have hs : Summable fun m : ℤ => Real.exp (-1 * (m : ℝ) ^ 2) := summ_gauss one_pos
  refine ⟨∑' m : ℤ, Real.exp 2 * Real.exp (-1 * (m : ℝ) ^ 2), tsum_nonneg fun m => by positivity,
    fun T hT c => ?_⟩
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hp2 : 9 < Real.pi ^ 2 := by nlinarith
  set f : ℤ → ℝ := fun m => (-1 : ℝ) ^ (m * c) * Real.exp (-Real.pi ^ 2 * (m : ℝ) ^ 2 * T) with hf
  have hab : ∀ m, |f m| = Real.exp (-Real.pi ^ 2 * (m : ℝ) ^ 2 * T) := fun m => by
    simp only [hf]; rw [abs_mul, sgn_abs, one_mul, Real.abs_exp]
  have hfs : Summable f := by
    refine Summable.of_norm ?_
    simp_rw [Real.norm_eq_abs, hab]
    refine (summ_gauss (t := Real.pi ^ 2 * T) (by positivity)).congr fun m => ?_
    congr 1; ring
  have h := hfs.sum_add_tsum_subtype_compl ({0, 1, -1} : Finset ℤ)
  have h3 : ∑ m ∈ ({0, 1, -1} : Finset ℤ), f m =
      1 + 2 * (-1 : ℝ) ^ c * Real.exp (-Real.pi ^ 2 * T) := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [hf]
    have : (-1 : ℝ) ^ (-1 * c) = (-1 : ℝ) ^ c := by
      rw [neg_one_mul, zpow_neg, ← inv_zpow]; norm_num
    rw [this]
    norm_num
    ring
  have e : th c T - 1 - 2 * (-1 : ℝ) ^ c * Real.exp (-Real.pi ^ 2 * T) =
      ∑' x : {x : ℤ // x ∉ ({0, 1, -1} : Finset ℤ)}, f x := by
    have : th c T = ∑' m, f m := rfl
    rw [this, ← h, h3]; ring
  rw [e, ← tsum_mul_right]
  have hs2 : Summable fun m : ℤ => Real.exp 2 * Real.exp (-1 * (m : ℝ) ^ 2) *
      Real.exp (-Real.pi ^ 2 * T) ^ 2 := (hs.mul_left _).mul_right _
  refine le_trans ?_ (Summable.tsum_subtype_le _ {x : ℤ | x ∉ ({0, 1, -1} : Finset ℤ)}
    (fun m => by positivity) hs2)
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded (hs2.subtype _).hasSum fun x => ?_
  obtain ⟨m, hm⟩ := x
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
  rw [Real.norm_eq_abs, hab]
  simp only [Function.comp]
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hm2 : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by
    have : (4 : ℤ) ≤ m ^ 2 := by
      have : m ≤ -2 ∨ 2 ≤ m := by omega
      rcases this with h | h <;> nlinarith
    exact_mod_cast this
  have hP : 1 ≤ Real.pi ^ 2 * T := by nlinarith
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 hP) (sub_nonneg.2 hm2)]

lemma prod_est (K : ℝ) (hK : 0 ≤ K) : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
    ∀ s x : Fin n → ℝ, (∀ i, |s i| ≤ 1) → (∀ i, |x i - 1 - 2 * s i * q| ≤ K * q ^ 2) →
      |∏ i, x i - 1 - 2 * q * ∑ i, s i| ≤ C * q ^ 2 := by
  intro n
  induction n with
  | zero => exact ⟨0, le_rfl, fun q _ _ s x _ _ => by simp⟩
  | succ n ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨C * (3 + K) + K * (1 + 2 * n) + 4 * n, by positivity, fun q hq hq1 s x hs hx => ?_⟩
    have h1 := h q hq hq1 (fun i => s i.succ) (fun i => x i.succ) (fun i => hs _) (fun i => hx _)
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
    set P := ∏ i : Fin n, x i.succ
    set A := ∑ i : Fin n, s i.succ
    have hA : |A| ≤ n := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ => hs i.succ).trans ?_
      simp
    have h0 := hx 0
    have hs0 := hs 0
    have hq2 : q ^ 2 ≤ 1 := by nlinarith
    have hx0 : |x 0| ≤ 3 + K := by
      have : x 0 = (x 0 - 1 - 2 * s 0 * q) + (1 + 2 * s 0 * q) := by ring
      rw [this]
      refine (abs_add_le _ _).trans ?_
      have h5 : |1 + 2 * s 0 * q| ≤ 3 := by
        rw [abs_le] at hs0 ⊢
        constructor <;> nlinarith
      nlinarith
    have hB : |1 + 2 * q * A| ≤ 1 + 2 * n := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_one, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * q)]
      nlinarith [abs_nonneg A]
    have e : x 0 * P - 1 - 2 * q * (s 0 + A) =
        x 0 * (P - 1 - 2 * q * A) + (x 0 - 1 - 2 * s 0 * q) * (1 + 2 * q * A)
          + 4 * q ^ 2 * (s 0 * A) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have t1 : |x 0 * (P - 1 - 2 * q * A)| ≤ (3 + K) * (C * q ^ 2) := by
      rw [abs_mul]; gcongr
    have t2 : |(x 0 - 1 - 2 * s 0 * q) * (1 + 2 * q * A)| ≤ (K * q ^ 2) * (1 + 2 * n) := by
      rw [abs_mul]; gcongr
    have t3 : |4 * q ^ 2 * (s 0 * A)| ≤ 4 * q ^ 2 * (1 * n) := by
      rw [abs_mul, abs_mul (s 0), abs_of_nonneg (by positivity : 0 ≤ 4 * q ^ 2)]; gcongr
    have t4 := abs_add_le (x 0 * (P - 1 - 2 * q * A)) ((x 0 - 1 - 2 * s 0 * q) * (1 + 2 * q * A))
    nlinarith

end OMA.P_mo_16303_c2

open OMA.S_mo_16303_c2 OMA.P_mo_16303_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_16303_c2.main := by
  intro n
  refine ⟨fun T hT a => part1 n hT a, ?_⟩
  obtain ⟨K, hK, hth⟩ := th_est
  obtain ⟨C, hC, hpr⟩ := prod_est K hK n
  refine ⟨C + 2 * n, fun T hT a => ?_⟩
  have hT0 : 0 < T := by linarith
  rw [(part1 n hT0 a).2]
  have hM : 0 ≤ mainTerm a T := by unfold mainTerm; positivity
  set M := mainTerm a T
  have hq2 : Real.exp (-2 * Real.pi ^ 2 * T) = Real.exp (-Real.pi ^ 2 * T) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hq2]
  have hq0 : 0 ≤ Real.exp (-Real.pi ^ 2 * T) := (Real.exp_pos _).le
  have hq1 : Real.exp (-Real.pi ^ 2 * T) ≤ 1 := by
    apply Real.exp_le_one_iff.2
    have : 0 ≤ Real.pi ^ 2 * T := by positivity
    linarith
  have h := hpr _ hq0 hq1 (fun i => (-1 : ℝ) ^ (a i)) (fun i => th (a i) T)
    (fun i => (sgn_abs _).le) (fun i => hth T hT (a i))
  set q := Real.exp (-Real.pi ^ 2 * T)
  set P := ∏ i, th (a i) T
  set A := ∑ i, (-1 : ℝ) ^ (a i)
  have hA : |A| ≤ n := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => (sgn_abs (a i)).le).trans ?_
    simp
  constructor
  · have e : M * P - M = ((P - 1 - 2 * q * A) + 2 * q * A) * M := by ring
    rw [e, abs_mul, abs_of_nonneg hM]
    gcongr
    refine (abs_add_le _ _).trans ?_
    have t : |2 * q * A| ≤ 2 * q * n := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * q)]; gcongr
    have : C * q ^ 2 ≤ C * q := by gcongr; nlinarith
    linarith
  · have e : M * P - M - 2 * q * A * M = (P - 1 - 2 * q * A) * M := by ring
    rw [e, abs_mul, abs_of_nonneg hM]
    gcongr
    refine h.trans ?_
    have : (0 : ℝ) ≤ 2 * n * q ^ 2 := by positivity
    linarith
