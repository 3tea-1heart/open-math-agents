import OMAReductions.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R2_H1_R1_H1_R1

/-!
MacMahon's segmented numbers. Count the integers up to X = A k that are
missed by nontrivial consecutive sums. Expose one starting index at a time.
The greedy rule identifies the final survivors exactly. A product inequality
translates the losses from individual rows into a bound on the average gap.

The analytical inputs are one-sided regularity over a square-root window
and an overlap estimate. They require neither an asymptotic formula for A
nor any specific limiting constant. The row estimates early_row and late_row
are from the imported reduction of the same variant.
-/

namespace OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R2_H1_R1_H1_R1_H1_R1

open Filter Asymptotics Finset
open scoped Classical
open OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R2_H1_R1
  (early_row late_row)

/-- The average gap at k is at most a fixed multiple of every average
gap in the upper window. -/
def H1 : Prop :=
  ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ k : ℕ in atTop, ∀ i < k, (A k).sqrt ≤ i →
      (A k : ℝ) * (i + 1 : ℝ) ≤ C * (k + 1 : ℝ) * A i

/-- s t counts survivors before row t. The loss relative to the survivors
left after one more row is compared with the row's unconditioned load.
Only the positive excess is charged. -/
def H2 : Prop :=
  ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 → ∃ B : ℝ, 0 < B ∧
    ∀ᶠ k : ℕ in atTop,
    let s := fun t : ℕ => ((Icc 1 (A k)).filter fun m =>
      ∀ a < t, ∀ b < k, a < b → m ≠ ∑ j ∈ Icc a b, A j)
    let r := fun i : ℕ => (((range (A k + 1)).filter fun j =>
      i < j ∧ ∑ t ∈ Icc i j, A t ≤ A k).card : ℝ)
    (∑ i ∈ range k, max 0 (((s i).card : ℝ) / (s (i+1)).card - 1 -
      B * (r i / (A k : ℝ)))) ≤ B

lemma lower {A : ℕ → ℕ} (h : Erdos359.IsGoodFor A 1) (i : ℕ) : i + 1 ≤ A i := by
  induction i with
  | zero => simp [h.1]
  | succ i ih => exact (Nat.succ_le_succ ih).trans (h.2.1 (Nat.lt_succ_self i))

lemma no_block {A : ℕ → ℕ} (h : Erdos359.IsGoodFor A 1)
    {i a b : ℕ} (hab : a < b) : A i ≠ ∑ j ∈ Icc a b, A j := by
  by_cases hi : b < i
  · cases i with
    | zero => omega
    | succ i =>
      apply (h.2.2 i).1.2 a b
      intro j hj
      exact mem_Iic.mpr ((mem_Icc.mp hj).2.trans (by omega))
  · have hp := lower h a
    have hle := h.2.1.monotone (le_of_not_gt hi)
    have hb : b ∈ Icc a b := mem_Icc.mpr ⟨hab.le, le_rfl⟩
    have ha : a ∈ (Icc a b).erase b := mem_erase.mpr
      ⟨hab.ne, mem_Icc.mpr ⟨le_rfl, hab.le⟩⟩
    have hs := single_le_sum (f := A) (fun _ _ => Nat.zero_le _) ha
    rw [← sum_erase_add _ A hb]
    omega

lemma survivors {A : ℕ → ℕ} (h : Erdos359.IsGoodFor A 1) (k : ℕ) :
    ((Icc 1 (A k)).filter fun m =>
      ∀ a < k, ∀ b < k, a < b → m ≠ ∑ j ∈ Icc a b, A j) =
      (range (k+1)).image A := by
  ext m
  rw [mem_filter, mem_image]
  constructor
  · rintro ⟨hm, avoid⟩
    obtain ⟨hm₁, hm₂⟩ := mem_Icc.mp hm
    have exists_index : ∃ i, m ≤ A i := ⟨k, hm₂⟩
    let u := Nat.find exists_index
    have hu : u ≤ k := Nat.find_min' exists_index hm₂
    have hm' : m ≤ A u := Nat.find_spec exists_index
    have prior : ∀ j < u, A j < m :=
      fun j hj => lt_of_not_ge (Nat.find_min exists_index hj)
    refine ⟨u, mem_range.mpr (by omega), le_antisymm ?_ hm'⟩
    generalize u = v at hu prior ⊢
    cases v with
    | zero => rw [h.1]; exact hm₁
    | succ j =>
      have hj := prior j (Nat.lt_succ_self j)
      apply (h.2.2 j).2
      refine ⟨hj, ?_⟩
      intro a b sub
      by_cases hab : a ≤ b
      · have hb := mem_Iic.mp (sub (mem_Icc.mpr ⟨hab, le_rfl⟩))
        rcases hab.eq_or_lt with heq | hlt
        · subst a
          have := h.2.1.monotone hb
          simp only [Icc_self, sum_singleton]
          omega
        · exact avoid a (by omega) b (by omega) hlt
      · rw [Icc_eq_empty_of_lt (by omega), sum_empty]
        omega
  · rintro ⟨i, hi, rfl⟩
    have h0 := lower h i
    refine ⟨mem_Icc.mpr ⟨by omega, h.2.1.monotone (Nat.le_of_lt_succ (mem_range.mp hi))⟩, ?_⟩
    exact fun _ _ _ _ hab => no_block h hab

/-- Early rows cost at most 2X in total. Later rows cost a harmonic sum. -/
lemma load_bound {A : ℕ → ℕ} (h : Erdos359.IsGoodFor A 1)
    {C : ℝ} (hc : 0 < C) {k : ℕ}
    (reg : ∀ i < k, (A k).sqrt ≤ i →
      (A k : ℝ) * (i + 1 : ℝ) ≤ C * (k + 1 : ℝ) * A i) :
    let r := fun i : ℕ => (((range (A k + 1)).filter fun j =>
      i < j ∧ ∑ t ∈ Icc i j, A t ≤ A k).card : ℝ)
    (∑ i ∈ range k, r i) ≤ 2 * (A k : ℝ) + C * (k + 1 : ℝ) * (1 + Real.log k) := by
  intro r
  let y := (A k).sqrt
  let cost := fun i : ℕ => if i < y then 2 * (y : ℝ) else 0
  have early : (∑ i ∈ range k, cost i) ≤ 2 * (A k : ℝ) := by
    have sub : ((range k).filter fun i => i < y) ⊆ range y :=
      fun _ hi => mem_range.mpr (mem_filter.mp hi).2
    have size := card_le_card sub
    rw [card_range] at size
    have b : (((range k).filter fun i => i < y).card : ℝ) ≤ y := by exact_mod_cast size
    have sq : (y : ℝ) * y ≤ A k := by exact_mod_cast Nat.sqrt_le (A k)
    simp only [cost, ← sum_filter, sum_const, nsmul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α := ℝ) y)]
  have harm : (∑ i ∈ range k, ((i : ℝ) + 1)⁻¹) ≤ 1 + Real.log k := by
    simpa [harmonic] using harmonic_le_one_add_log k
  calc
    _ ≤ ∑ i ∈ range k, (cost i + C * (k + 1 : ℝ) * ((i : ℝ) + 1)⁻¹) := by
      refine sum_le_sum fun i hi => ?_
      by_cases hy : i < y
      · have b : r i ≤ 2 * (y : ℝ) := by
          dsimp only [r, y]
          exact_mod_cast early_row h.2.1.monotone (lower h) hy
        exact b.trans (le_add_of_le_of_nonneg (by simp [cost, hy]) (by positivity))
      · have hp : 0 < (A i : ℝ) := by
          exact_mod_cast (show 0 < A i by have := lower h i; omega)
        have div : r i * A i ≤ (A k : ℝ) := by
          dsimp only [r]
          exact_mod_cast (Nat.mul_le_mul_right (A i)
            (late_row h.2.1.monotone (lower h) (A k) i)).trans (Nat.div_mul_le_self _ _)
        simp only [cost, if_neg hy, zero_add, ← div_eq_mul_inv]
        apply (le_div_iff₀ (by positivity)).mpr
        apply le_of_mul_le_mul_right _ hp
        rw [mul_right_comm]
        exact (mul_le_mul_of_nonneg_right div (by positivity)).trans
          (reg i (mem_range.mp hi) (le_of_not_gt hy))
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      exact add_le_add early (mul_le_mul_of_nonneg_left harm (by positivity))

/-- One-sided excesses control the entire product of survival ratios. -/
lemma product_bound (s r : ℕ → ℝ) (pos : ∀ i, 0 < s i) (k : ℕ) (B X : ℝ)
    (h : (∑ i ∈ range k, max 0 (s i / s (i+1) - 1 - B * (r i / X))) ≤ B) :
    s 0 ≤ s k * Real.exp (B * ((∑ i ∈ range k, r i) / X) + B) := by
  let f := fun i : ℕ => s i / s (i+1) - 1
  have telesc : ∀ j : ℕ, s 0 ≤ s j * Real.exp (∑ i ∈ range j, f i) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have step : s j ≤ s (j+1) * Real.exp (f j) := by
        rw [mul_comm, ← div_le_iff₀ (pos _)]
        simpa [f] using Real.add_one_le_exp (f j)
      rw [sum_range_succ, Real.exp_add, mul_comm (Real.exp _), ← mul_assoc]
      exact ih.trans (mul_le_mul_of_nonneg_right step (Real.exp_pos _).le)
  apply (telesc k).trans
  apply mul_le_mul_of_nonneg_left _ (pos k).le
  apply Real.exp_le_exp.mpr
  apply sub_le_iff_le_add'.mp
  rw [sum_div, mul_sum, ← sum_sub_distrib]
  exact (sum_le_sum (fun i _ => le_max_right (0 : ℝ) (f i - B * (r i / X)))).trans h

/-- A finite gap inequality at a single index. -/
lemma gap_bound {A : ℕ → ℕ} (h : Erdos359.IsGoodFor A 1)
    {B C : ℝ} (hb : 0 < B) (hc : 0 < C) {k : ℕ}
    (reg : ∀ i < k, (A k).sqrt ≤ i →
      (A k : ℝ) * (i + 1 : ℝ) ≤ C * (k + 1 : ℝ) * A i)
    (overlap :
    let s := fun t : ℕ => ((Icc 1 (A k)).filter fun m =>
      ∀ a < t, ∀ b < k, a < b → m ≠ ∑ j ∈ Icc a b, A j)
    let r := fun i : ℕ => (((range (A k + 1)).filter fun j =>
      i < j ∧ ∑ t ∈ Icc i j, A t ≤ A k).card : ℝ)
    (∑ i ∈ range k, max 0 (((s i).card : ℝ) / (s (i+1)).card - 1 -
      B * (r i / (A k : ℝ)))) ≤ B) :
    (A k : ℝ) ≤ (k + 1 : ℝ) * Real.exp
      (B * ((2 * (A k : ℝ) + C * (k + 1 : ℝ) * (1 + Real.log k)) / A k) + B) := by
  let s := fun t : ℕ => ((Icc 1 (A k)).filter fun m =>
      ∀ a < t, ∀ b < k, a < b → m ≠ ∑ j ∈ Icc a b, A j)
  let r := fun i : ℕ => (((range (A k + 1)).filter fun j =>
      i < j ∧ ∑ t ∈ Icc i j, A t ≤ A k).card : ℝ)
  have hp := lower h k
  have pos : ∀ i, 0 < ((s i).card : ℝ) := by
    intro i
    have one : 1 ∈ s i := by
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
      intro a _ b _ hab
      rw [← h.1]
      exact no_block h hab
    exact_mod_cast card_pos.mpr ⟨1, one⟩
  have start : (s 0).card = A k := by simp [s, Nat.card_Icc]
  have finish : (s k).card = k + 1 := by
    dsimp only [s]
    rw [survivors h, card_image_of_injective _ h.2.1.injective, card_range]
  have ineq := product_bound (fun i => ((s i).card : ℝ)) r pos k B (A k) overlap
  rw [start, finish, Nat.cast_add, Nat.cast_one] at ineq
  refine ineq.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (load_bound h hc reg) (by positivity)) hb.le) _

theorem main : H1 → H2 →
    OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R2_H1_R1_H1_R1.H1 := by
  intro h₁ h₂ A _ h
  obtain ⟨C, hc, regular⟩ := h₁ A h
  obtain ⟨B, hb, mixed⟩ := h₂ A h
  refine isLittleO_iff.mpr ?_
  intro ε he
  let M := Real.exp (B * (2 + 2 * C / ε) + B)
  have large : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [regular, mixed, large.eventually (eventually_ge_atTop 1),
    large.eventually (eventually_ge_atTop (M / ε))] with k reg cover hl hm
  change 1 ≤ Real.log k at hl
  change M / ε ≤ Real.log k at hm
  have hk : 0 < (A k : ℝ) := by
    exact_mod_cast (show 0 < A k by have := lower h k; omega)
  have nonneg : 0 ≤ Real.log k := by linarith
  simp only [Real.norm_of_nonneg hk.le, Real.norm_of_nonneg
    (mul_nonneg (show (0 : ℝ) ≤ k + 1 by positivity) nonneg)]
  by_contra! bad
  have small :
      (2 * (A k : ℝ) + C * (k + 1 : ℝ) * (1 + Real.log k)) / A k ≤ 2 + 2 * C / ε := by
    rw [div_le_iff₀ hk, add_mul, div_mul_eq_mul_div]
    apply add_le_add_right
    rw [le_div_iff₀ he]
    calc
      _ ≤ C * (k + 1 : ℝ) * (2 * Real.log k) * ε := by
        gcongr
        linarith
      _ = 2 * C * (ε * ((k + 1 : ℝ) * Real.log k)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left bad.le (by positivity)
  have bound := gap_bound h hb hc reg cover
  have gap : (A k : ℝ) ≤ (k + 1 : ℝ) * M := by
    apply bound.trans
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (add_le_add_left (mul_le_mul_of_nonneg_left small hb.le) _)) (by positivity)
  apply bad.not_ge
  calc
    _ ≤ (k + 1 : ℝ) * M := gap
    _ ≤ (k + 1 : ℝ) * (Real.log k * ε) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ he).mp hm) (by positivity)
    _ = _ := by ring

end OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R2_H1_R1_H1_R1_H1_R1
