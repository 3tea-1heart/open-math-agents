import OMAReductions.R_oeis_a002048_R1_H1_R1
import Mathlib

/-!
# From statistical lower bounds to an eventual bound for segmented numbers
Credit: @Zihanbubu. Source: https://oeis.org/A002048 (Andrews' conjecture).
Uses the lower bound split of @vmancier and the zero split of @walterreade.

The remaining estimate counts exceptional indices. It can tolerate
infinitely many exceptions at any one level. The proof uses a later
good index, with quantitative control of the change in the logarithms.
-/

namespace OMA.R_oeis_a002048_R1_H1_R1_H2_R1
open Real Filter Finset Classical

def H1 : Prop :=
  ∀ S : Set ℕ, 0 ∉ S → (∀ m : ℕ, m ∈ S ↔ 1 ≤ m ∧ ¬ ∃ x ∈ S, ∃ y ∈ S, x < y ∧ y < m ∧
        ∑ z ∈ (Finset.Icc x y).filter (· ∈ S), z = m) →
    S.Infinite

def H2 : Prop :=
  ∀ S : Set ℕ, 0 ∉ S → (∀ m : ℕ, m ∈ S ↔ 1 ≤ m ∧ ¬ ∃ x ∈ S, ∃ y ∈ S, x < y ∧ y < m ∧
        ∑ z ∈ (Finset.Icc x y).filter (· ∈ S), z = m) →
    let a := fun i => Nat.nth (· ∈ S) (i-1)
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (((range (2*n+1)).filter fun i : ℕ =>
        (i:ℝ) * log i < (1-δ) * (a i : ℝ) * log (log i)).card : ℝ) ≤ δ*n

theorem unbounded_set : H1 := by
  intro S _ rule hfin
  let t := hfin.toFinset
  let m := (∑ z ∈ t, z) + 1
  have hm : m ∈ S := by
    refine (rule m).mpr ⟨Nat.succ_pos _, ?_⟩
    rintro ⟨x, _, y, _, _, _, he⟩
    have sub : (Icc x y).filter (· ∈ S) ⊆ t := by
      intro z hz
      exact hfin.mem_toFinset.mpr (mem_filter.mp hz).2
    have h := sum_le_sum_of_subset sub (f := fun z => z)
    change (∑ z ∈ (Icc x y).filter (· ∈ S), z) ≤ ∑ z ∈ t, z at h
    unfold m at he
    omega
  have h := single_le_sum (f := fun z : ℕ => z) (fun _ _ => Nat.zero_le _)
    (show m ∈ t from hfin.mem_toFinset.mpr hm)
  exact (Nat.not_succ_le_self _) h

private lemma interpolate (x d y A B C : ℝ) (hd : 0 < d)
    (hu : d ≤ 1) (ha : 0 < A) (hb : 0 < B)
    (hy : 0 ≤ y) (hy' : y ≤ (1+d)*x) (hs : log y ≤ (1+d)*A)
    (hp : B ≤ C) (h : (1-d)*C ≤ y*log y) :
    1 - 8*d ≤ x*A / B := by
  rw [le_div_iff₀ hb]
  have g : (1-d)*B ≤ (1+d)^2*(x*A) := calc
    _ ≤ (1-d)*C := mul_le_mul_of_nonneg_left hp (by linarith)
    _ ≤ y*log y := h
    _ ≤ y*((1+d)*A) := mul_le_mul_of_nonneg_left hs hy
    _ ≤ ((1+d)*x)*((1+d)*A) := mul_le_mul_of_nonneg_right hy' (by positivity)
    _ = _ := by ring
  have sm : (1 - 8*d)*(1+d)^2 ≤ 1-d := by
    nlinarith [sq_nonneg d, show 0 < d^3 by positivity]
  apply le_of_mul_le_mul_left _ (show 0 < (1+d)^2 by positivity)
  nlinarith only [g,mul_le_mul_of_nonneg_right sm hb.le]

theorem main : H1 → H2 → OMA.R_oeis_a002048_R1_H1_R1.H2 := by
  intro h₁ h₂ S hS hr k
  have infS : (Set.ofPred (· ∈ S)).Infinite := h₁ S hS hr
  let a : ℕ → ℕ := fun j => Nat.nth (· ∈ S) (j-1)
  let d := 1 / ((k:ℝ)+1) / 8
  have hd : 0 < d := by unfold d; positivity
  have du : d ≤ 1 := by
    have hk : 0 ≤ (k:ℝ) := by positivity
    unfold d
    have hx : 1 / ((k:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  have ltend : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h₂ S hS hr d hd, ltend.eventually (eventually_gt_atTop 1),
    ltend.eventually (eventually_ge_atTop (log 2 / d)), eventually_gt_atTop 0]
    with n hN hn hl hn0
  let E := (range (2*n+1)).filter fun i : ℕ =>
    (i:ℝ)*log i < (1-d)*(a i:ℝ)*log (log i)
  change (E.card:ℝ) ≤ d*n at hN
  have he : E.card ≤ n := by
    exact_mod_cast (show (E.card : ℝ) ≤ n from
      hN.trans (mul_le_of_le_one_left (by positivity) du))
  obtain ⟨i,hi,good⟩ : ∃ i ∈ Icc n (n+E.card), i ∉ E := by
    by_contra! nh
    have bad := card_le_card (show Icc n (n+E.card) ⊆ E from fun j hj => nh j hj)
    rw [Nat.card_Icc] at bad
    omega
  obtain ⟨ni,iu⟩ := mem_Icc.mp hi
  have bound : (1-d)*(a i:ℝ)*log (log i) ≤ (i:ℝ)*log i := by
    exact le_of_not_gt (fun h => good (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩))
  have pi : 0 < (i:ℝ) := by exact_mod_cast lt_of_lt_of_le hn0 ni
  have pn : 0 < (n:ℝ) := by positivity
  have cmp : (n:ℝ) ≤ i := by exact_mod_cast ni
  have ub : (i:ℝ) ≤ (1+d)*n := by
    have ai : (i:ℝ) ≤ n + (E.card:ℝ) := by exact_mod_cast iu
    linarith
  have logi : log i ≤ (1+d)*log n := calc
    _ ≤ log (2 * (n:ℝ)) := log_le_log pi (by
      exact_mod_cast (show i ≤ 2*n by omega))
    _ = log 2 + log n := log_mul (by norm_num) pn.ne'
    _ ≤ _ := by linarith [(div_le_iff₀ hd).mp hl]
  have p₁ : 0 < log n := by linarith
  have p₂ : 0 < log (log n) := log_pos hn
  have ll : log (log n) ≤ log (log i) := log_le_log p₁ (log_le_log pn cmp)
  have an : 0 < (a n:ℝ) := by
    exact_mod_cast (show 0 < a n from ((hr _).mp (Nat.nth_mem_of_infinite infS (n-1))).1)
  have ai : (a n:ℝ) ≤ a i := by
    exact_mod_cast (Nat.nth_strictMono infS).monotone (Nat.sub_le_sub_right ni 1)
  have key : (a n:ℝ)*log (log n) ≤ (a i:ℝ)*log (log i) :=
    mul_le_mul ai ll p₂.le (an.le.trans ai)
  have hh := interpolate (n:ℝ) d i (log n) _ _ hd du p₁ (mul_pos an p₂)
    pi.le ub logi key (by rw [← mul_assoc]; exact bound)
  rw [show 8*d = 1/((k:ℝ)+1) by unfold d; ring] at hh
  exact hh

end OMA.R_oeis_a002048_R1_H1_R1_H2_R1
