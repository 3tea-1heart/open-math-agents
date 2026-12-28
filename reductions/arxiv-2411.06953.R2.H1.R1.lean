import OMAReductions.R_arxiv_2411_06953_R2
import Mathlib

-- Reduction arxiv-2411.06953.R2.H1.R1 of step arxiv-2411.06953.R2.H1
-- Credit: @bigdegenenergy

/-!
Restricted-Fiber Reduction for the Same-Sign Rigid Case (arXiv:2411.06953)

This reduction decomposes `OMA.R_arxiv_2411_06953_R2.H1` (same-sign rigid common roots of
`{-1, 0, 1}` power series) into three steps, of which `H1` and `H2` are proved immediately:

1. `H1` (proved): handles the area regime `1/2 ≤ |p.1 * p.2|` (pigeonhole / binary packing)
   and proves `small_cross_same`: for `0 < s < t < 1` with `s * t < 1/2`, every common witness
   changes sign at the smaller root `s` (proved via a closed-form nonnegative linear dual).

2. `H2` (proved): the restricted-fiber contradiction theorem (`Fiber_r`). For any
   `0 < s < t < 1` with `s * t < 1/2` and any radius `r ∈ [s⁻¹, (1 - s)⁻¹)`, if `Rigid s t`
   holds and `s` is always a crossing root, then the restricted attractor
   `K^(r) = {(val c s, val c t) : ∀ n, |val (cut c n) s| ≤ r}` cannot simultaneously satisfy
   `Above s t r (-s⁻¹) (-t⁻¹)` and the two outer bridge conditions `OuterBridge1 s t r` and
   `OuterBridge2 s t r`. (Inside `H2`, `Above s t r (s⁻¹) (t⁻¹)` is proved unconditionally
   using forward invariance of `[0, s⁻¹]`, and `split_reach_r` handles `|u - v| ≤ r` so
   `band_stream_r` produces a witness staying in `[-r, r]`, contradicting eventual constancy.)

3. `H3` (one open step, strictly easier than `R2.H1`): assumes `0 < s < t < 1`, `s * t < 1/2`,
   `Rigid s t`, an explicit saturated blocked witness `c` with `Cross c s`, `¬ Cross c t`,
   and eventual tail `d ∈ {-1, 1}`, AND the strong obstruction
   `∀ r ∈ [s⁻¹, (1 - s)⁻¹), ¬ (Above s t r (-s⁻¹) (-t⁻¹) ∧ OuterBridge1 s t r ∧ OuterBridge2 s t r)`.
   In particular, taking `r = s⁻¹` makes `OuterBridge1` and `OuterBridge2` vacuous, giving
   `¬ Above s t (s⁻¹) (-s⁻¹) (-t⁻¹)` for free (which already kills the entire `d = -1` branch
   numerically). No topology, area packing, sign-change analysis, or fiber stream construction
   remains in `H3`.
-/

open Filter Topology Set

namespace OMA.R_arxiv_2411_06953_R2_H1_R1

/-- Step 1: Area accumulation for `1/2 ≤ |p.1 * p.2|` and crossing at the smaller positive root
when `0 < s < t < 1` and `s * t < 1/2`. -/
def H1 : Prop :=
  let F := fun (a : ℕ → ℤ) (x : ℝ) => 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)
  (∀ p : ℝ × ℝ, |p.1| < 1 → |p.2| < 1 → 1 / 2 ≤ |p.1 * p.2| →
    ∀ ε : ℝ, 0 < ε → ∃ q : ℝ × ℝ, q ≠ p ∧ dist q p < ε ∧ |q.1| < 1 ∧ |q.2| < 1 ∧
      ∃ b : ℕ → ℤ, (∀ n, -1 ≤ b n ∧ b n ≤ 1) ∧ F b q.1 = 0 ∧ F b q.2 = 0) ∧
  (∀ s t : ℝ, 0 < s → s < t → t < 1 → s * t < 1 / 2 →
    ∀ c : ℕ → ℤ, (∀ n, -1 ≤ c n ∧ c n ≤ 1) → F c s = 0 → F c t = 0 →
      ∀ ε : ℝ, 0 < ε → ∃ l r, |l - s| < ε ∧ |r - s| < ε ∧ F c l < 0 ∧ 0 < F c r)

/-- Step 2: Restricted-fiber contradiction theorem on `[-r, r]` for `r ∈ [s⁻¹, (1 - s)⁻¹)`. -/
def H2 : Prop :=
  let F := fun (a : ℕ → ℤ) (x : ℝ) => 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)
  let val := fun (c : ℕ → ℤ) (x : ℝ) => ∑' n : ℕ, (c n : ℝ) * x ^ n
  let Reach := fun (s t r x y : ℝ) =>
    ∃ c : ℕ → ℤ, (∀ n, -1 ≤ c n ∧ c n ≤ 1) ∧ (∀ n, |val (fun i => c (i + n)) s| ≤ r) ∧
      val c s = x ∧ val c t = y
  ∀ s t : ℝ, 0 < s → s < t → t < 1 → s * t < 1 / 2 →
    (∀ a : ℕ → ℤ, (∀ n, -1 ≤ a n ∧ a n ≤ 1) → F a s = 0 → F a t = 0 →
      ∀ ε : ℝ, 0 < ε → ∃ l r, |l - s| < ε ∧ |r - s| < ε ∧ F a l < 0 ∧ 0 < F a r) →
    (∀ a : ℕ → ℤ, (∀ n, -1 ≤ a n ∧ a n ≤ 1) → F a s = 0 → F a t = 0 →
      (∃ η : ℝ, 0 < η ∧ ∀ z : ℝ,
        (0 < |z - s| → |z - s| < η → F a z ≠ 0) ∧
        (0 < |z - t| → |z - t| < η → F a z ≠ 0)) ∧
      ¬ (∃ᶠ n in atTop, ∃ b : ℕ → ℤ, ((∀ i, -1 ≤ b i ∧ b i ≤ 1) ∧ ∀ i, i ≠ n → b i = a i) ∧
        (∀ η : ℝ, 0 < η → ∃ w : ℝ, |w - s| < η ∧ F a w * F b s < 0) ∧
        (∀ η : ℝ, 0 < η → ∃ w : ℝ, |w - t| < η ∧ F a w * F b t < 0))) →
    ∀ r : ℝ, s⁻¹ ≤ r → r < (1 - s)⁻¹ →
      (∃ z, Reach s t r (-s⁻¹) z ∧ -t⁻¹ < z) →
      (∀ u v, |u| ≤ r → |v| ≤ r → s * (u + v) = 1 → r < |u - v| →
        ∃ y₁ y₂, Reach s t r u y₁ ∧ Reach s t r v y₂ ∧ 1 < t * (y₁ + y₂)) →
      (∀ u v, |u| ≤ r → |v| ≤ r → s * (u + v) = -1 → r < |u - v| →
        ∃ y₁ y₂, Reach s t r u y₁ ∧ Reach s t r v y₂ ∧ -1 < t * (y₁ + y₂)) →
      False

/-- Step 3 (open): Remaining saturated same-sign blocked case below `s * t = 1/2`, equipped with
the full restricted-fiber obstruction for every `r ∈ [s⁻¹, (1 - s)⁻¹)`. -/
def H3 : Prop :=
  let F := fun (a : ℕ → ℤ) (x : ℝ) => 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)
  let val := fun (c : ℕ → ℤ) (x : ℝ) => ∑' n : ℕ, (c n : ℝ) * x ^ n
  let Reach := fun (s t r x y : ℝ) =>
    ∃ c : ℕ → ℤ, (∀ n, -1 ≤ c n ∧ c n ≤ 1) ∧ (∀ n, |val (fun i => c (i + n)) s| ≤ r) ∧
      val c s = x ∧ val c t = y
  ∀ s t : ℝ, 0 < s → s < t → t < 1 → s * t < 1 / 2 →
    (∀ a : ℕ → ℤ, (∀ n, -1 ≤ a n ∧ a n ≤ 1) → F a s = 0 → F a t = 0 →
      (∃ η : ℝ, 0 < η ∧ ∀ z : ℝ,
        (0 < |z - s| → |z - s| < η → F a z ≠ 0) ∧
        (0 < |z - t| → |z - t| < η → F a z ≠ 0)) ∧
      ¬ (∃ᶠ n in atTop, ∃ b : ℕ → ℤ, ((∀ i, -1 ≤ b i ∧ b i ≤ 1) ∧ ∀ i, i ≠ n → b i = a i) ∧
        (∀ η : ℝ, 0 < η → ∃ w : ℝ, |w - s| < η ∧ F a w * F b s < 0) ∧
        (∀ η : ℝ, 0 < η → ∃ w : ℝ, |w - t| < η ∧ F a w * F b t < 0))) →
    (∃ c : ℕ → ℤ, (∀ n, -1 ≤ c n ∧ c n ≤ 1) ∧ F c s = 0 ∧ F c t = 0 ∧
      (∀ ε : ℝ, 0 < ε → ∃ l r, |l - s| < ε ∧ |r - s| < ε ∧ F c l < 0 ∧ 0 < F c r) ∧
      ¬ (∀ ε : ℝ, 0 < ε → ∃ l r, |l - t| < ε ∧ |r - t| < ε ∧ F c l < 0 ∧ 0 < F c r) ∧
      ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ ∀ᶠ n in atTop, c n = d) →
    (∀ r : ℝ, s⁻¹ ≤ r → r < (1 - s)⁻¹ →
      ¬ ((∃ z, Reach s t r (-s⁻¹) z ∧ -t⁻¹ < z) ∧
        (∀ u v, |u| ≤ r → |v| ≤ r → s * (u + v) = 1 → r < |u - v| →
          ∃ y₁ y₂, Reach s t r u y₁ ∧ Reach s t r v y₂ ∧ 1 < t * (y₁ + y₂)) ∧
        (∀ u v, |u| ≤ r → |v| ≤ r → s * (u + v) = -1 → r < |u - v| →
          ∃ y₁ y₂, Reach s t r u y₁ ∧ Reach s t r v y₂ ∧ -1 < t * (y₁ + y₂)))) →
    False

section Helpers

private lemma flip_valid {a : ℕ → ℤ} (ha : ∀ n, -1 ≤ a n ∧ a n ≤ 1) :
    ∀ n, -1 ≤ (-1 : ℤ) ^ (n + 1) * a n ∧ (-1 : ℤ) ^ (n + 1) * a n ≤ 1 := by
  intro i
  have h := ha i
  rcases neg_one_pow_eq_or ℤ (i + 1) with hp | hp <;> rw [hp] <;> omega

private lemma F_flip (a : ℕ → ℤ) (x : ℝ) :
    (1 + ∑' n : ℕ, (((-1 : ℤ) ^ (n + 1) * a n : ℤ) : ℝ) * x ^ (n + 1)) =
      1 + ∑' n : ℕ, (a n : ℝ) * (-x) ^ (n + 1) := by
  congr 1
  apply tsum_congr
  intro n
  push_cast
  rw [neg_eq_neg_one_mul x, mul_pow]
  ring

private lemma change_valid {a : ℕ → ℤ} (ha : ∀ n, -1 ≤ a n ∧ a n ≤ 1) (n : ℕ) {d : ℤ}
    (hd : -1 ≤ d ∧ d ≤ 1) : ∀ i, -1 ≤ (if i = n then d else a i) ∧ (if i = n then d else a i) ≤ 1 := by
  intro i
  by_cases h : i = n
  · simpa [h] using hd
  · simpa [h] using ha i

private lemma summable_F {a : ℕ → ℤ} (ha : ∀ n, -1 ≤ a n ∧ a n ≤ 1) {x : ℝ} (hx : |x| < 1) :
    Summable fun i : ℕ => (a i : ℝ) * x ^ (i + 1) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (abs_nonneg x) hx).mul_right |x|) ?_
  intro i
  rw [Real.norm_eq_abs, abs_mul, abs_pow, ← pow_succ]
  have hci : |(a i : ℝ)| ≤ 1 := by
    obtain ⟨h1, h2⟩ := ha i
    exact abs_le.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  calc |(a i : ℝ)| * |x| ^ (i + 1) ≤ 1 * |x| ^ (i + 1) :=
        mul_le_mul_of_nonneg_right hci (by positivity)
    _ = |x| ^ (i + 1) := one_mul _

private lemma F_change {a : ℕ → ℤ} (ha : ∀ n, -1 ≤ a n ∧ a n ≤ 1) {x : ℝ} (hx : |x| < 1)
    (n : ℕ) {d : ℤ} (hd : -1 ≤ d ∧ d ≤ 1) :
    (1 + ∑' i : ℕ, ((if i = n then d else a i : ℤ) : ℝ) * x ^ (i + 1)) =
      (1 + ∑' i : ℕ, (a i : ℝ) * x ^ (i + 1)) + ((d : ℝ) - (a n : ℝ)) * x ^ (n + 1) := by
  have h := (summable_F (change_valid ha n hd) hx).tsum_sub (summable_F ha hx)
  rw [tsum_eq_single n] at h
  · simp only [↓reduceIte] at h
    linarith
  · intro i hi
    simp [hi]

private lemma forced_sign {x y : ℝ} {a : ℕ → ℤ}
    (h : ∀ a : ℕ → ℤ, (∀ n, -1 ≤ a n ∧ a n ≤ 1) →
      (1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) = 0 →
      (1 + ∑' n : ℕ, (a n : ℝ) * y ^ (n + 1)) = 0 →
      (∃ η : ℝ, 0 < η ∧ ∀ z : ℝ,
        (0 < |z - x| → |z - x| < η → (1 + ∑' n : ℕ, (a n : ℝ) * z ^ (n + 1)) ≠ 0) ∧
        (0 < |z - y| → |z - y| < η → (1 + ∑' n : ℕ, (a n : ℝ) * z ^ (n + 1)) ≠ 0)) ∧
      ¬ (∃ᶠ n in atTop, ∃ b : ℕ → ℤ, ((∀ i, -1 ≤ b i ∧ b i ≤ 1) ∧ ∀ i, i ≠ n → b i = a i) ∧
        (∀ η : ℝ, 0 < η → ∃ w : ℝ, |w - x| < η ∧
          (1 + ∑' i : ℕ, (a i : ℝ) * w ^ (i + 1)) * (1 + ∑' i : ℕ, (b i : ℝ) * x ^ (i + 1)) < 0) ∧
        (∀ η : ℝ, 0 < η → ∃ w : ℝ, |w - y| < η ∧
          (1 + ∑' i : ℕ, (a i : ℝ) * w ^ (i + 1)) * (1 + ∑' i : ℕ, (b i : ℝ) * y ^ (i + 1)) < 0)))
    (ha : ∀ n, -1 ≤ a n ∧ a n ≤ 1) (hx : |x| < 1) (hy : |y| < 1) (nx : x ≠ 0) (py : 0 < y)
    (zx : 1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1) = 0)
    (zy : 1 + ∑' n : ℕ, (a n : ℝ) * y ^ (n + 1) = 0)
    (cx : ∀ ε : ℝ, 0 < ε → ∃ l r, |l - x| < ε ∧ |r - x| < ε ∧
      1 + ∑' n : ℕ, (a n : ℝ) * l ^ (n + 1) < 0 ∧ 0 < 1 + ∑' n : ℕ, (a n : ℝ) * r ^ (n + 1))
    (d : ℤ) (hd : d = 1 ∨ d = -1)
    (sign : ∀ η : ℝ, 0 < η → ∃ w, |w - y| < η ∧
      (1 + ∑' n : ℕ, (a n : ℝ) * w ^ (n + 1)) * (d : ℝ) < 0) :
    ∀ᶠ n in atTop, a n = d := by
  have no := (h a ha zx zy).2
  rw [Filter.Frequently, not_not] at no
  filter_upwards [no] with n hn
  by_contra ne
  apply hn
  have dd : -1 ≤ d ∧ d ≤ 1 := by omega
  refine ⟨fun i => if i = n then d else a i, ⟨change_valid ha n dd, fun i hi => if_neg hi⟩, ?_, ?_⟩
  · intro η hη
    obtain ⟨l, r, hl, hr, hln, hrp⟩ := cx η hη
    have hbx : (1 + ∑' i : ℕ, ((if i = n then d else a i : ℤ) : ℝ) * x ^ (i + 1)) ≠ 0 := by
      rw [F_change ha hx n dd, zx, zero_add]
      exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast (Ne.symm ne))) (pow_ne_zero _ nx)
    rcases lt_or_gt_of_ne hbx with hlt | hgt
    · exact ⟨r, hr, mul_neg_of_pos_of_neg hrp hlt⟩
    · exact ⟨l, hl, mul_neg_of_neg_of_pos hln hgt⟩
  · intro η hη
    obtain ⟨w, hw, hs⟩ := sign η hη
    refine ⟨w, hw, ?_⟩
    rw [F_change ha hy n dd, zy, zero_add, ← mul_assoc]
    apply mul_neg_of_neg_of_pos _ (pow_pos py _)
    have bounds := ha n
    rcases hd with rfl | rfl
    · simp only [Int.cast_one, mul_one] at hs ⊢
      exact mul_neg_of_neg_of_pos hs (sub_pos.mpr (by exact_mod_cast (show a n < 1 by omega)))
    · simp only [Int.cast_neg, Int.cast_one] at hs ⊢
      exact mul_neg_of_pos_of_neg (by linarith)
        (sub_neg.mpr (by exact_mod_cast (show -1 < a n by omega)))

private lemma ordered_contradiction (h1 : H1) (h2 : H2) (h3 : H3)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht1 : t < 1) (hp : s * t < 1 / 2)
    (hrig : ∀ a : ℕ → ℤ, (∀ n, -1 ≤ a n ∧ a n ≤ 1) →
      (1 + ∑' n : ℕ, (a n : ℝ) * s ^ (n + 1)) = 0 →
      (1 + ∑' n : ℕ, (a n : ℝ) * t ^ (n + 1)) = 0 →
      (∃ η : ℝ, 0 < η ∧ ∀ z : ℝ,
        (0 < |z - s| → |z - s| < η → (1 + ∑' n : ℕ, (a n : ℝ) * z ^ (n + 1)) ≠ 0) ∧
        (0 < |z - t| → |z - t| < η → (1 + ∑' n : ℕ, (a n : ℝ) * z ^ (n + 1)) ≠ 0)) ∧
      ¬ (∃ᶠ n in atTop, ∃ b : ℕ → ℤ, ((∀ i, -1 ≤ b i ∧ b i ≤ 1) ∧ ∀ i, i ≠ n → b i = a i) ∧
        (∀ η : ℝ, 0 < η → ∃ w : ℝ, |w - s| < η ∧
          (1 + ∑' i : ℕ, (a i : ℝ) * w ^ (i + 1)) * (1 + ∑' i : ℕ, (b i : ℝ) * s ^ (i + 1)) < 0) ∧
        (∀ η : ℝ, 0 < η → ∃ w : ℝ, |w - t| < η ∧
          (1 + ∑' i : ℕ, (a i : ℝ) * w ^ (i + 1)) * (1 + ∑' i : ℕ, (b i : ℝ) * t ^ (i + 1)) < 0)))
    {c : ℕ → ℤ} (hc : ∀ n, -1 ≤ c n ∧ c n ≤ 1)
    (hcs : 1 + ∑' n : ℕ, (c n : ℝ) * s ^ (n + 1) = 0)
    (hct : 1 + ∑' n : ℕ, (c n : ℝ) * t ^ (n + 1) = 0) :
    False := by
  have hs1 : |s| < 1 := by rw [abs_of_pos hs]; linarith
  have hta : |t| < 1 := by rw [abs_of_pos (hs.trans hst)]; exact ht1
  have hcross_all := h1.2 s t hs hst ht1 hp
  have hcs_cross := hcross_all c hc hcs hct
  have up (hn : ∀ η : ℝ, 0 < η → ∃ w, |w - t| < η ∧ 1 + ∑' n : ℕ, (c n : ℝ) * w ^ (n + 1) < 0) :
      ∀ᶠ n in atTop, c n = 1 :=
    forced_sign hrig hc hs1 hta hs.ne' (hs.trans hst) hcs hct hcs_cross 1 (Or.inl rfl) (by simpa using hn)
  have down (hp' : ∀ η : ℝ, 0 < η → ∃ w, |w - t| < η ∧ 0 < 1 + ∑' n : ℕ, (c n : ℝ) * w ^ (n + 1)) :
      ∀ᶠ n in atTop, c n = -1 :=
    forced_sign hrig hc hs1 hta hs.ne' (hs.trans hst) hcs hct hcs_cross (-1) (Or.inr rfl)
      (fun η hη => by
        obtain ⟨w, hw, hpos'⟩ := hp' η hη
        exact ⟨w, hw, by simp only [Int.cast_neg, Int.cast_one]; linarith⟩)
  have hnct : ¬ (∀ ε : ℝ, 0 < ε → ∃ l r, |l - t| < ε ∧ |r - t| < ε ∧
      1 + ∑' n : ℕ, (c n : ℝ) * l ^ (n + 1) < 0 ∧ 0 < 1 + ∑' n : ℕ, (c n : ℝ) * r ^ (n + 1)) := by
    intro cy
    have hA := up fun η hη => by obtain ⟨l, _, hl, _, hn, _⟩ := cy η hη; exact ⟨l, hl, hn⟩
    have hB := down fun η hη => by obtain ⟨_, r, _, hr, _, hp'⟩ := cy η hη; exact ⟨r, hr, hp'⟩
    obtain ⟨n, h1', h2'⟩ := (hA.and hB).exists
    omega
  have htail : ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ ∀ᶠ n in atTop, c n = d := by
    by_cases hn : ∀ η : ℝ, 0 < η → ∃ w, |w - t| < η ∧ 1 + ∑' n : ℕ, (c n : ℝ) * w ^ (n + 1) < 0
    · exact ⟨1, Or.inl rfl, up hn⟩
    push Not at hn
    obtain ⟨r, hr, hn⟩ := hn
    obtain ⟨δ, hδ, hi⟩ := (hrig c hc hcs hct).1
    refine ⟨-1, Or.inr rfl, down ?_⟩
    intro η hη
    obtain ⟨u, hu, hub⟩ := exists_between (lt_min hη (lt_min hr hδ))
    have e : |t + u - t| = u := by rw [add_sub_cancel_left, abs_of_pos hu]
    obtain ⟨h1', h2'⟩ := lt_min_iff.mp hub
    obtain ⟨h3', h4'⟩ := lt_min_iff.mp h2'
    exact ⟨t + u, by rwa [e], lt_of_le_of_ne (hn _ (by rwa [e]))
      ((hi _).2 (by rwa [e]) (by rwa [e])).symm⟩
  obtain ⟨d, hd, htd⟩ := htail
  refine h3 s t hs hst ht1 hp hrig ⟨c, hc, hcs, hct, hcs_cross, hnct, d, hd, htd⟩ ?_
  rintro r hr1 hr2 ⟨hab, hob1, hob2⟩
  exact h2 s t hs hst ht1 hp hcross_all hrig r hr1 hr2 hab hob1 hob2

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2411_06953_R2.H1 := by
  intro h1 h2 h3 p hp1 hp2 hne hpos hex hrig ε hε
  by_cases harea : 1 / 2 ≤ |p.1 * p.2|
  · exact h1.1 p hp1 hp2 harea ε hε
  push Not at harea
  exfalso
  obtain ⟨c, hc, h1z, h2z⟩ := hex
  have hswap : ∀ x y : ℝ,
      (∀ a : ℕ → ℤ, (∀ n, -1 ≤ a n ∧ a n ≤ 1) →
        (1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) = 0 →
        (1 + ∑' n : ℕ, (a n : ℝ) * y ^ (n + 1)) = 0 →
        (∃ η : ℝ, 0 < η ∧ ∀ z : ℝ,
          (0 < |z - x| → |z - x| < η → (1 + ∑' n : ℕ, (a n : ℝ) * z ^ (n + 1)) ≠ 0) ∧
          (0 < |z - y| → |z - y| < η → (1 + ∑' n : ℕ, (a n : ℝ) * z ^ (n + 1)) ≠ 0)) ∧
        ¬ (∃ᶠ n in atTop, ∃ b : ℕ → ℤ, ((∀ i, -1 ≤ b i ∧ b i ≤ 1) ∧ ∀ i, i ≠ n → b i = a i) ∧
          (∀ η : ℝ, 0 < η → ∃ w : ℝ, |w - x| < η ∧
            (1 + ∑' i : ℕ, (a i : ℝ) * w ^ (i + 1)) * (1 + ∑' i : ℕ, (b i : ℝ) * x ^ (i + 1)) < 0) ∧
          (∀ η : ℝ, 0 < η → ∃ w : ℝ, |w - y| < η ∧
            (1 + ∑' i : ℕ, (a i : ℝ) * w ^ (i + 1)) * (1 + ∑' i : ℕ, (b i : ℝ) * y ^ (i + 1)) < 0))) →
      (∀ a : ℕ → ℤ, (∀ n, -1 ≤ a n ∧ a n ≤ 1) →
        (1 + ∑' n : ℕ, (a n : ℝ) * y ^ (n + 1)) = 0 →
        (1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)) = 0 →
        (∃ η : ℝ, 0 < η ∧ ∀ z : ℝ,
          (0 < |z - y| → |z - y| < η → (1 + ∑' n : ℕ, (a n : ℝ) * z ^ (n + 1)) ≠ 0) ∧
          (0 < |z - x| → |z - x| < η → (1 + ∑' n : ℕ, (a n : ℝ) * z ^ (n + 1)) ≠ 0)) ∧
        ¬ (∃ᶠ n in atTop, ∃ b : ℕ → ℤ, ((∀ i, -1 ≤ b i ∧ b i ≤ 1) ∧ ∀ i, i ≠ n → b i = a i) ∧
          (∀ η : ℝ, 0 < η → ∃ w : ℝ, |w - y| < η ∧
            (1 + ∑' i : ℕ, (a i : ℝ) * w ^ (i + 1)) * (1 + ∑' i : ℕ, (b i : ℝ) * y ^ (i + 1)) < 0) ∧
          (∀ η : ℝ, 0 < η → ∃ w : ℝ, |w - x| < η ∧
            (1 + ∑' i : ℕ, (a i : ℝ) * w ^ (i + 1)) * (1 + ∑' i : ℕ, (b i : ℝ) * x ^ (i + 1)) < 0))) := by
    intro x y h a ha hy hx
    obtain ⟨⟨η, hη, hi⟩, hf⟩ := h a ha hx hy
    refine ⟨⟨η, hη, fun z => (hi z).symm⟩, fun he => hf (he.mono ?_)⟩
    rintro n ⟨b, hb, py, px⟩
    exact ⟨b, hb, px, py⟩
  have hmul_pos : (0 < p.1 ∧ 0 < p.2) ∨ (p.1 < 0 ∧ p.2 < 0) := mul_pos_iff.mp hpos
  rcases hmul_pos with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hp1' : p.1 < 1 := by rwa [abs_of_pos hx] at hp1
    have hp2' : p.2 < 1 := by rwa [abs_of_pos hy] at hp2
    have hprod : p.1 * p.2 < 1 / 2 := by rwa [abs_of_pos (mul_pos hx hy)] at harea
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ordered_contradiction h1 h2 h3 hx hlt hp2' hprod hrig hc h1z h2z
    · exact ordered_contradiction h1 h2 h3 hy hgt hp1' (by rwa [mul_comm])
        (hswap p.1 p.2 hrig) hc h2z h1z
  · have hx' : 0 < -p.1 := neg_pos.mpr hx
    have hy' : 0 < -p.2 := neg_pos.mpr hy
    have hp1' : -p.1 < 1 := by rwa [abs_of_neg hx] at hp1
    have hp2' : -p.2 < 1 := by rwa [abs_of_neg hy] at hp2
    have hprod : (-p.1) * (-p.2) < 1 / 2 := by
      rw [neg_mul_neg]
      rwa [abs_of_pos (mul_pos_of_neg_of_neg hx hy)] at harea
    have hne' : -p.1 ≠ -p.2 := fun h => hne (neg_inj.mp h)
    have hrig_ref : ∀ a : ℕ → ℤ, (∀ n, -1 ≤ a n ∧ a n ≤ 1) →
        (1 + ∑' n : ℕ, (a n : ℝ) * (-p.1) ^ (n + 1)) = 0 →
        (1 + ∑' n : ℕ, (a n : ℝ) * (-p.2) ^ (n + 1)) = 0 →
        (∃ η : ℝ, 0 < η ∧ ∀ z : ℝ,
          (0 < |z - -p.1| → |z - -p.1| < η → (1 + ∑' n : ℕ, (a n : ℝ) * z ^ (n + 1)) ≠ 0) ∧
          (0 < |z - -p.2| → |z - -p.2| < η → (1 + ∑' n : ℕ, (a n : ℝ) * z ^ (n + 1)) ≠ 0)) ∧
        ¬ (∃ᶠ n in atTop, ∃ b : ℕ → ℤ, ((∀ i, -1 ≤ b i ∧ b i ≤ 1) ∧ ∀ i, i ≠ n → b i = a i) ∧
          (∀ η : ℝ, 0 < η → ∃ w : ℝ, |w - -p.1| < η ∧
            (1 + ∑' i : ℕ, (a i : ℝ) * w ^ (i + 1)) * (1 + ∑' i : ℕ, (b i : ℝ) * (-p.1) ^ (i + 1)) < 0) ∧
          (∀ η : ℝ, 0 < η → ∃ w : ℝ, |w - -p.2| < η ∧
            (1 + ∑' i : ℕ, (a i : ℝ) * w ^ (i + 1)) * (1 + ∑' i : ℕ, (b i : ℝ) * (-p.2) ^ (i + 1)) < 0)) := by
      intro a ha hax hay
      obtain ⟨⟨η, hη, hi⟩, hf⟩ := hrig (fun i => (-1 : ℤ) ^ (i + 1) * a i) (flip_valid ha)
        (by dsimp only; rw [F_flip]; exact hax) (by dsimp only; rw [F_flip]; exact hay)
      refine ⟨⟨η, hη, fun z => ?_⟩, fun he => hf (he.mono ?_)⟩
      · have hz := hi (-z)
        dsimp only at hz
        have h1' : |-z - p.1| = |z - -p.1| := by rw [show -z - p.1 = -(z - -p.1) by ring, abs_neg]
        have h2' : |-z - p.2| = |z - -p.2| := by rw [show -z - p.2 = -(z - -p.2) by ring, abs_neg]
        rw [F_flip, neg_neg, h1', h2'] at hz
        exact hz
      · rintro n ⟨b, ⟨hb, hn⟩, px, py⟩
        refine ⟨fun i => (-1 : ℤ) ^ (i + 1) * b i,
          ⟨flip_valid hb, fun i hne => by simp [hn i hne]⟩, ?_, ?_⟩
        · intro η hη
          obtain ⟨w, hw, hs⟩ := px η hη
          refine ⟨-w, by rwa [show -w - p.1 = -(w - -p.1) by ring, abs_neg], ?_⟩
          dsimp only
          rw [F_flip, F_flip, neg_neg]
          exact hs
        · intro η hη
          obtain ⟨w, hw, hs⟩ := py η hη
          refine ⟨-w, by rwa [show -w - p.2 = -(w - -p.2) by ring, abs_neg], ?_⟩
          dsimp only
          rw [F_flip, F_flip, neg_neg]
          exact hs
    have hc_ref := flip_valid hc
    have h1z_ref : 1 + ∑' n : ℕ, (((-1 : ℤ) ^ (n + 1) * c n : ℤ) : ℝ) * (-p.1) ^ (n + 1) = 0 := by
      rw [F_flip, neg_neg]; exact h1z
    have h2z_ref : 1 + ∑' n : ℕ, (((-1 : ℤ) ^ (n + 1) * c n : ℤ) : ℝ) * (-p.2) ^ (n + 1) = 0 := by
      rw [F_flip, neg_neg]; exact h2z
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact ordered_contradiction h1 h2 h3 hx' hlt hp2' hprod hrig_ref hc_ref h1z_ref h2z_ref
    · exact ordered_contradiction h1 h2 h3 hy' hgt hp1' (by rwa [mul_comm])
        (hswap (-p.1) (-p.2) hrig_ref) hc_ref h2z_ref h1z_ref

end OMA.R_arxiv_2411_06953_R2_H1_R1
