import OMAReductions.R_OeisA228425_conjecture_4_R1
import Mathlib

/-!
For each row, sum the prime-power weight over distinct values. A square
value gives a point on a fixed quadratic curve after completing the square.
For every exponent at least three, the base is at most the cube root of
the row bound. Grouping all powers of each base inside one divisor sum
costs at most the logarithm of that bound, independently of the exponent.
-/

namespace OMA.R_OeisA228425_conjecture_4_R1_H1_R1

open Finset Filter ArithmeticFunction

private def row (m n : ℕ) : Finset ℕ :=
  (Ico 1 n).image fun y => Nat.polygonalNumber 5 (n - y) + Nat.polygonalNumber m y

private def bound (m n : ℕ) : ℕ := (m + 5) * n ^ 2

private lemma polygon_le (m x n : ℕ) (hm : 2 ≤ m) (hx : x ≤ n) :
    Nat.polygonalNumber m x ≤ m * n ^ 2 := by
  unfold Nat.polygonalNumber
  have h := Nat.mul_le_mul (Nat.mul_le_mul_left (m - 2) hx) (show x - 1 ≤ n by omega)
  have e : (m - 2) * n * n + 2 * n ^ 2 = m * n ^ 2 := by
    rw [mul_assoc, ← sq, ← add_mul, Nat.sub_add_cancel hm]
  have := Nat.le_self_pow (by decide : 2 ≠ 0) n
  omega

private lemma row_le {m n v : ℕ} (hm : 5 < m) (hv : v ∈ row m n) :
    v ≤ bound m n := by
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
  have a := polygon_le 5 (n - y) n (by decide) (Nat.sub_le _ _)
  have b := polygon_le m y n (by omega) (mem_Ico.mp hy).2.le
  unfold bound
  rw [add_mul]
  omega

private lemma twice (m x : ℕ) (hm : 2 ≤ m) (hx : 1 ≤ x) :
    2 * (Nat.polygonalNumber m x : ℤ) =
      ((m : ℤ) - 2) * x * (x - 1 : ℤ) + 2 * x := by
  have hd : 2 ∣ (m - 2) * x * (x - 1) := by
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp (Nat.even_mul_pred_self x)) _
  have he : 2 * Nat.polygonalNumber m x = (m - 2) * x * (x - 1) + 2 * x := by
    rw [Nat.polygonalNumber, mul_add, Nat.mul_div_cancel' hd]
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hm, Nat.cast_sub hx,
    Nat.cast_ofNat, Nat.cast_one] using congrArg Nat.cast (α := ℕ) (β := ℤ) he

private lemma on_curve {m n z : ℕ} (hm : 5 < m) (hz : z ^ 2 ∈ row m n) :
    ∃ u : ℤ, u ^ 2 - 8 * (m + 1 : ℤ) * z ^ 2 =
      (6 * (n : ℤ) + m - 5) ^ 2 - 4 * (m + 1 : ℤ) * (3 * (n : ℤ) ^ 2 - n) := by
  obtain ⟨y, hy, he⟩ := mem_image.mp hz
  obtain ⟨h1, h2⟩ := mem_Ico.mp hy
  have e := congrArg (fun t : ℕ => 2 * (t : ℤ)) he
  rw [Nat.cast_add, mul_add, twice 5 _ (by decide) (by omega), twice m y (by omega) h1,
    Nat.cast_sub h2.le, Nat.cast_pow] at e
  norm_num at e
  refine ⟨2 * (m + 1 : ℤ) * y - (6 * (n : ℤ) + m - 5), ?_⟩
  linear_combination 4 * ((m : ℤ) + 1) * e

private lemma mass_union (s t : Finset ℕ) :
    ∑ v ∈ s ∪ t, vonMangoldt v ≤ (∑ v ∈ s, vonMangoldt v) + ∑ v ∈ t, vonMangoldt v := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => vonMangoldt_nonneg)

private def packets (B : ℕ) (s : Finset ℕ) :=
  s.biUnion fun p => (p ^ Nat.log p B).divisors

private lemma packets_le (B : ℕ) (hB : 0 < B) (s : Finset ℕ) :
    ∑ v ∈ packets B s, vonMangoldt v ≤ (s.card : ℝ) * Real.log B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [packets]
  | @insert p s hp ih =>
    have h : ∑ v ∈ (p ^ Nat.log p B).divisors, vonMangoldt v ≤ Real.log B := by
      rw [vonMangoldt_sum]
      by_cases h0 : p ^ Nat.log p B = 0
      · rw [h0, Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg (by exact_mod_cast hB)
      exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self p hB.ne')
    have hu : packets B (insert p s) = (p ^ Nat.log p B).divisors ∪ packets B s := by
      ext v
      simp [packets]
    rw [hu, card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one]
    apply (mass_union _ _).trans
    linarith

private lemma no_prime_bound {m n : ℕ} (hm : 5 < m) (hn : 0 < n)
    (hs : ∀ s : Finset ℕ, (∀ z ∈ s, 0 < z ∧ z ^ 2 ≤ bound m n ∧
      ∃ u : ℤ, u ^ 2 - 8 * (m + 1 : ℤ) * z ^ 2 =
        (6 * (n : ℤ) + m - 5) ^ 2 - 4 * (m + 1 : ℤ) * (3 * (n : ℤ) ^ 2 - n)) →
      s.card ≤ Nat.nthRoot 3 (bound m n))
    (h : ∀ v ∈ row m n, ¬ Nat.Prime v) :
    ∑ v ∈ row m n, vonMangoldt v ≤
      2 * (Nat.nthRoot 3 (bound m n) : ℝ) * Real.log (bound m n) := by
  classical
  let B := bound m n
  let r := Nat.nthRoot 3 B
  let s := (Icc 1 B).filter fun z => z ^ 2 ∈ row m n
  let t := s ∪ Icc 1 r
  have hB : 0 < B := by unfold B bound; positivity
  have small : s.card ≤ r := by
    apply hs
    intro z hz
    obtain ⟨hi, hz'⟩ := mem_filter.mp hz
    exact ⟨(mem_Icc.mp hi).1, row_le hm hz', on_curve hm hz'⟩
  have size : t.card ≤ 2 * r := by
    apply (card_union_le _ _).trans
    rw [Nat.card_Icc]
    omega
  let a := (row m n).filter fun v => vonMangoldt v ≠ 0
  have ha : a ⊆ packets B t := by
    intro v hv
    obtain ⟨hv', hv0⟩ := mem_filter.mp hv
    obtain ⟨p, k, hp, hk, rfl⟩ := vonMangoldt_ne_zero_iff.mp hv0
    have hp' := Nat.prime_iff.mpr hp
    have le : p ^ k ≤ B := row_le hm hv'
    have ht : p ∈ t := by
      by_cases e : k = 1
      · subst k
        rw [pow_one] at hv'
        exact (h p hv' hp').elim
      by_cases e2 : k = 2
      · subst k
        exact mem_union_left _ (mem_filter.mpr
          ⟨mem_Icc.mpr ⟨hp'.pos, (Nat.le_self_pow (by decide : 2 ≠ 0) p).trans le⟩, hv'⟩)
      exact mem_union_right _ (mem_Icc.mpr ⟨hp'.pos, (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).2
        ((Nat.pow_le_pow_right hp'.pos (by omega)).trans le)⟩)
    exact mem_biUnion.mpr ⟨p, ht, Nat.mem_divisors.mpr
      ⟨pow_dvd_pow p (Nat.le_log_of_pow_le hp'.one_lt le), pow_ne_zero _ hp'.ne_zero⟩⟩
  calc
    _ = ∑ v ∈ a, vonMangoldt v := (sum_filter_of_ne fun _ _ hv => hv).symm
    _ ≤ ∑ v ∈ packets B t, vonMangoldt v :=
      sum_le_sum_of_subset_of_nonneg ha fun _ _ _ => vonMangoldt_nonneg
    _ ≤ _ := (packets_le B hB t).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast size) (Real.log_nonneg (by exact_mod_cast hB)))

private lemma error_small (m : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, Real.log n *
      (2 * (Nat.nthRoot 3 (bound m n) : ℝ) * Real.log (bound m n)) < c * n := by
  have ht := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 6 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have lim : Tendsto (fun n : ℕ => Real.log n ^ 6 / (n : ℝ)) atTop (nhds 0) := by
    simpa [Function.comp_def] using ht
  filter_upwards [lim.eventually_lt_const (show (0 : ℝ) < c ^ 3 / (216 * (m + 5 : ℝ))
    by positivity), eventually_ge_atTop (m + 5)] with n hn hmn
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by positivity
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn0)
  have hB : 0 < bound m n := by unfold bound; positivity
  have hlog : Real.log (bound m n) ≤ 3 * Real.log n := by
    have e : bound m n ≤ n ^ 3 := by
      rw [pow_succ' n 2]
      exact Nat.mul_le_mul_right _ hmn
    have hh := Real.log_le_log (by positivity : (0 : ℝ) < bound m n)
      (show (bound m n : ℝ) ≤ (n : ℝ) ^ 3 by exact_mod_cast e)
    rw [Real.log_pow] at hh
    norm_num at hh
    exact hh
  let r : ℝ := Nat.nthRoot 3 (bound m n)
  have hr : 0 ≤ r := by unfold r; positivity
  have hr3 : r ^ 3 ≤ (m + 5 : ℝ) * (n : ℝ) ^ 2 := by
    unfold r
    exact_mod_cast (Nat.pow_nthRoot_le (n := 3) (a := bound m n) (Or.inl (by decide)))
  have key := (div_lt_div_iff₀ hn' (by positivity : (0 : ℝ) < 216 * (m + 5 : ℝ))).mp hn
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2 * r)) hl)
  apply lt_of_pow_lt_pow_left₀ 3 (by positivity)
  calc
    _ = 216 * Real.log n ^ 6 * r ^ 3 := by ring
    _ ≤ 216 * Real.log n ^ 6 * ((m + 5 : ℝ) * (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hr3 (by positivity)
    _ = (Real.log n ^ 6 * (216 * (m + 5 : ℝ))) * (n : ℝ) ^ 2 := by ring
    _ < (c ^ 3 * n) * (n : ℝ) ^ 2 := mul_lt_mul_of_pos_right key (by positivity)
    _ = _ := by ring

/-- A lower bound with a logarithmic loss, allowing variation between rows. -/
def H1 : Prop :=
  ∀ m : ℕ, 5 < m → m ≡ 0 [MOD 6] → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n : ℕ in atTop, c * n ≤ Real.log n * ∑ v ∈ (Ico 1 n).image
      (fun y => Nat.polygonalNumber 5 (n - y) + Nat.polygonalNumber m y), vonMangoldt v

/-- Sparsity of the positive second coordinates on the quadratic curve
within the height range of the row. -/
def H2 : Prop :=
  ∀ m : ℕ, 5 < m → m ≡ 0 [MOD 6] → ∀ᶠ n : ℕ in atTop,
    ∀ s : Finset ℕ, (∀ z ∈ s, 0 < z ∧ z ^ 2 ≤ (m + 5) * n ^ 2 ∧
      ∃ u : ℤ, u ^ 2 - 8 * (m + 1 : ℤ) * z ^ 2 =
        (6 * (n : ℤ) + m - 5) ^ 2 - 4 * (m + 1 : ℤ) * (3 * (n : ℤ) ^ 2 - n)) →
      s.card ≤ Nat.nthRoot 3 ((m + 5) * n ^ 2)

theorem main : H1 → H2 → OMA.R_OeisA228425_conjecture_4_R1.H1 := by
  intro mass sparse m hm hmod
  obtain ⟨c, hc, lower⟩ := mass m hm hmod
  filter_upwards [lower, sparse m hm hmod, error_small m hc, eventually_gt_atTop 0]
    with n hmass hs he hn
  have ex : ∃ v ∈ row m n, Nat.Prime v := by
    by_contra! h
    exact he.not_ge (hmass.trans (mul_le_mul_of_nonneg_left (no_prime_bound hm hn hs h)
      (Real.log_nonneg (by exact_mod_cast hn))))
  obtain ⟨v, hv, hp⟩ := ex
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
  obtain ⟨hy1, hyn⟩ := mem_Ico.mp hy
  exact ⟨n - y, y, by omega, hy1, Nat.sub_add_cancel hyn.le, hp⟩

end OMA.R_OeisA228425_conjecture_4_R1_H1_R1
