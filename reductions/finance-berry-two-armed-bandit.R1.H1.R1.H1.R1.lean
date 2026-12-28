import OMAReductions.R_finance_berry_two_armed_bandit_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- The exchange and neutral-step lemmas below use the parent reduction by @TommyMaHaoKun.

namespace OMA.R_finance_berry_two_armed_bandit_R1_H1_R1_H1_R1
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R1_H1_R1 (exchange monotone_gap swap_gap tie_below)

/-- The success comparison for two pulls. -/
def H1 : Prop :=
  ∀ (p s c d : ℝ), 0 < p → p < 1 → 0 < s → 0 < c → 0 < d →
    p ≤ c / (c+d) → s+1 ≤ c+d →
    let g := fun a b u v => pullFirst 1 a b u v - pullSecond 1 a b u v
    let a := p*(s+1)
    let b := (1-p)*(s+1)
    g a b c d = 0 → 0 ≤ p*g (p*s+1) ((1-p)*s) c d + c/(c+d)*g a b (c+1) d

/-- Lower-horizon neutral comparisons propagate to shortfall control and
give a quantitative bound for the success comparison. -/
def H2 : Prop :=
  let g := fun n a b c d => pullFirst n a b c d - pullSecond n a b c d
  ∀ N : ℕ,
    (∀ k < N, ∀ (p s c d : ℝ), 0 < p → p < 1 → 0 < s → 0 < c → 0 < d →
      p ≤ c/(c+d) → s+1 ≤ c+d →
      g (k+1) (p*s) ((1-p)*s) c d ≤ 0 → g k (p*(s+1)) ((1-p)*(s+1)) c d ≤ 0) →
    (∀ (p s u c d : ℝ), 0 < p → p < 1 → 0 < s → 0 < c → 0 < d → s ≤ u → u ≤ c+d →
      max (-g N (p*s) ((1-p)*s) c d) 0 ≤ max (-g N (p*u) ((1-p)*u) c d) 0) ∧
    ∀ n : ℕ, N = n+1 →
      ∀ (p s c d : ℝ), 0 < p → p < 1 → 0 < s → 0 < c → 0 < d →
        p ≤ c/(c+d) → s+1 ≤ c+d →
        let a := p*(s+1)
        let b := (1-p)*(s+1)
        g N a b c d = 0 →
        p*(1-p)/((s+1)*(s+2)) *
          (max (g n (a+2) b c d) 0 - max (g n (a+1) (b+1) c d) 0) ≤
        p * (g N (p*s+1) ((1-p)*s) c d - g N (a+1) b c d)

/-- Only ties with at least three pulls where one more pull makes the first arm lose require a bound.
Every gap in the bound is at an ordinary posterior of the tied state.
One count lattice gives all needed gaps. The open step compares just the tie,
its one-pull extension, and two ordinary descendants one horizon shorter. -/
def H3 : Prop :=
  ∀ (n : ℕ) (p s c d : ℝ), 0 < n → 0 < p → p < 1 → 0 < s → 0 < c → 0 < d →
    p ≤ c/(c+d) → s+1 ≤ c+d →
    let g := fun k a b c d => pullFirst k a b c d - pullSecond k a b c d
    let a := p*(s+1)
    let b := (1-p)*(s+1)
    g (n+1) a b c d = 0 →
    g (n+2) a b c d < 0 →
    -g (n+2) a b c d ≤ p*(1-p)/((s+1)*(s+2)) *
      (max (g n (a+2) b c d) 0 - max (g n (a+1) (b+1) c d) 0)

lemma gap_zero (a b c d : ℝ) :
    pullFirst 0 a b c d - pullSecond 0 a b c d = a/(a+b) - c/(c+d) := by
  simp [pullFirst, pullSecond, value]

lemma success_zero :
    ∀ (p s c d : ℝ), 0 < p → p < 1 → 0 < s → 0 < c → 0 < d →
      p ≤ c/(c+d) → s+1 ≤ c+d →
      let g := fun a b u v => pullFirst 0 a b u v - pullSecond 0 a b u v
      let a := p*(s+1)
      let b := (1-p)*(s+1)
      g a b c d = 0 → 0 ≤ p*g (p*s+1) ((1-p)*s) c d + c/(c+d)*g a b (c+1) d := by
  intro p s c d hp hp' hs hc hd hm ht
  dsimp only
  have h₁ : p*(s+1) + (1-p)*(s+1) = s+1 := by ring
  have h₂ : p*s+1 + (1-p)*s = s+1 := by ring
  have h₃ : c+1+d = c+d+1 := by ring
  have h₄ : p * (s+1) / (s+1) = p := by field_simp
  simp only [gap_zero, h₁, h₂, h₃, h₄]
  intro hpq
  have eq : c/(c+d) = p := by linarith
  have hpos : 0 < c+d := add_pos hc hd
  have hpos' : 0 < s+1 := by positivity
  have hu : (p*s+1)/(s+1) - p = (1-p)/(s+1) := by
    field_simp
    ring
  have hv : p - (c+1)/(c+d+1) = -(1-p)/(c+d+1) := by
    have he := (div_eq_iff hpos.ne').mp eq
    field_simp
    linarith
  rw [eq, hu, hv, neg_div]
  have cmp := div_le_div_of_nonneg_left (sub_nonneg.mpr hp'.le) hpos'
    (show s + 1 ≤ c+d+1 by linarith)
  nlinarith only [mul_le_mul_of_nonneg_left cmp hp.le]
lemma above_tie_at (n : ℕ) (success : ∀ (p s c d : ℝ), 0 < p → p < 1 → 0 < s → 0 < c → 0 < d →
      p ≤ c/(c+d) → s+1 ≤ c+d →
      let g := fun a b u v => pullFirst n a b u v - pullSecond n a b u v
      let a := p*(s+1)
      let b := (1-p)*(s+1)
      g a b c d = 0 → 0 ≤ p*g (p*s+1) ((1-p)*s) c d + c/(c+d)*g a b (c+1) d) (p s c d : ℝ)
    (hp : 0 < p) (hp' : p < 1) (hs : 0 < s) (hc : 0 < c) (hd : 0 < d)
    (hmean : p ≤ c / (c + d)) (hmass : s + 1 ≤ c + d) :
    let g := fun (a b u v : ℝ) => pullFirst n a b u v - pullSecond n a b u v
    let a := p * (s + 1)
    let b := (1 - p) * (s + 1)
    0 < g a b c d →
    c / (c + d) * max (-g a b (c + 1) d) 0 +
      d / (c + d) * max (-g a b c (d + 1)) 0 <
      p * max (g (p * s + 1) ((1 - p) * s) c d) 0 := by
  intro g a b positive
  have hs' : 0 < s + 1 := by linarith
  obtain ⟨r, hr, hrp, tie⟩ := tie_below n p (s + 1) c d hp hs' hc hd positive
  have base := success r s c d hr (hrp.trans hp') hs hc hd
    (hrp.le.trans hmean) hmass tie
  let a₀ := r * (s + 1)
  let b₀ := (1 - r) * (s + 1)
  have ha₀ : 0 < a₀ := mul_pos hr hs'
  have hb₀ : 0 < b₀ := mul_pos (sub_pos.mpr (hrp.trans hp')) hs'
  have ha : 0 < a := mul_pos hp hs'
  have hb : 0 < b := mul_pos (sub_pos.mpr hp') hs'
  have hb' : 0 < (1 - p) * s := mul_pos (sub_pos.mpr hp') hs
  have up : g a₀ b₀ (c + 1) d ≤ 0 := by
    have x := monotone_gap n c d (c + 1) d a₀ b₀ hc hd ha₀ hb₀ (by linarith) le_rfl
    rw [swap_gap n c d a₀ b₀, swap_gap n (c + 1) d a₀ b₀] at x
    exact (neg_le_neg_iff.mp x).trans_eq tie
  have down : 0 ≤ g a b c (d + 1) := by
    have x := monotone_gap n c (d + 1) c d a b hc hd ha hb le_rfl (by linarith)
    rw [swap_gap n c (d + 1) a b, swap_gap n c d a b] at x
    exact positive.le.trans (neg_le_neg_iff.mp x)
  have up' : g a₀ b₀ (c + 1) d ≤ g a b (c + 1) d :=
    monotone_gap n a₀ b₀ a b (c + 1) d ha₀ hb (by linarith) hd
      (mul_le_mul_of_nonneg_right hrp.le hs'.le)
      (mul_le_mul_of_nonneg_right (by linarith : 1 - p ≤ 1 - r) hs'.le)
  have next : g (r * s + 1) ((1 - r) * s) c d ≤ g (p * s + 1) ((1 - p) * s) c d :=
    monotone_gap n _ _ _ _ c d (by positivity) hb' hc hd
      (by nlinarith) (by nlinarith)
  have good : 0 < g (p * s + 1) ((1 - p) * s) c d :=
    positive.trans_le (monotone_gap n a b _ _ c d ha hb' hc hd
      (by unfold a; nlinarith) (by unfold b; nlinarith))
  have budget : c / (c + d) * (-g a₀ b₀ (c + 1) d) ≤
      r * g (r * s + 1) ((1 - r) * s) c d := by
    change 0 ≤ r * g (r * s + 1) ((1 - r) * s) c d + c / (c + d) * g a₀ b₀ (c + 1) d at base
    linarith only [base]
  rw [max_eq_right (neg_nonpos.mpr down), mul_zero, add_zero, max_eq_left good.le]
  exact (mul_le_mul_of_nonneg_left (max_le (neg_le_neg up') (neg_nonneg.mpr up))
    (by positivity : 0 ≤ c / (c + d))).trans_lt
    (budget.trans_lt ((mul_le_mul_of_nonneg_left next hr.le).trans_lt
      (mul_lt_mul_of_pos_right hrp good)))
lemma neutral_step_at (n : ℕ) (success : ∀ (p s c d : ℝ), 0 < p → p < 1 → 0 < s → 0 < c → 0 < d →
      p ≤ c/(c+d) → s+1 ≤ c+d →
      let g := fun a b u v => pullFirst n a b u v - pullSecond n a b u v
      let a := p*(s+1)
      let b := (1-p)*(s+1)
      g a b c d = 0 → 0 ≤ p*g (p*s+1) ((1-p)*s) c d + c/(c+d)*g a b (c+1) d)
    (mono : ∀ (p s u c d : ℝ), 0 < p → p < 1 → 0 < s → 0 < c → 0 < d →
      s ≤ u → u ≤ c + d →
      let g := fun (r : ℝ) =>
        pullFirst n (p * r) ((1 - p) * r) c d - pullSecond n (p * r) ((1 - p) * r) c d
      max (-g s) 0 ≤ max (-g u) 0)
    (p s c d : ℝ) (hp : 0 < p) (hp' : p < 1) (hs : 0 < s) (hc : 0 < c) (hd : 0 < d)
    (hmean : p ≤ c / (c + d)) (hmass : s + 1 ≤ c + d)
    (hx : pullFirst (n + 1) (p * s) ((1 - p) * s) c d -
      pullSecond (n + 1) (p * s) ((1 - p) * s) c d ≤ 0) :
    pullFirst n (p * (s + 1)) ((1 - p) * (s + 1)) c d -
      pullSecond n (p * (s + 1)) ((1 - p) * (s + 1)) c d ≤ 0 := by
  by_contra! hy
  have cost := above_tie_at n success p s c d hp hp' hs hc hd hmean hmass hy
  have up := mono p s (s + 1) (c + 1) d hp hp' hs (by linarith) hd
    (by linarith) (by linarith)
  have down := mono p s (s + 1) c (d + 1) hp hp' hs hc (by linarith)
    (by linarith) (by linarith)
  have tot : p * s + (1 - p) * s = s := by ring
  have hr : p * s / s = p := mul_div_cancel_right₀ p hs.ne'
  rw [exchange n _ _ _ _ (by linarith) (by linarith)] at hx
  dsimp only at cost up down hx
  rw [tot, hr] at hx
  have bound := add_le_add
    (mul_le_mul_of_nonneg_left up (by positivity : 0 ≤ c / (c + d)))
    (mul_le_mul_of_nonneg_left down (by positivity : 0 ≤ d / (c + d)))
  have extra : 0 ≤ (1 - p) * s / s * max
      (pullFirst n (p * s) ((1 - p) * s + 1) c d -
       pullSecond n (p * s) ((1 - p) * s + 1) c d) 0 := by
    have h : 0 < 1 - p := by linarith
    exact mul_nonneg (by positivity) (le_max_right _ _)
  linarith only [cost, bound, extra, hx]
lemma margin_nonneg (n : ℕ) (p s c d : ℝ) (hp : 0 < p) (hp' : p < 1)
    (hs : 0 < s) (hc : 0 < c) (hd : 0 < d) :
    let g := fun a b => pullFirst n a b c d - pullSecond n a b c d
    let a := p*(s+1)
    let b := (1-p)*(s+1)
    0 ≤ p*(1-p)/((s+1)*(s+2)) * (max (g (a+2) b) 0 - max (g (a+1) (b+1)) 0) := by
  dsimp only
  apply mul_nonneg (by positivity)
  apply sub_nonneg.mpr
  apply max_le_max_right
  apply monotone_gap <;> first | positivity | linarith

lemma tie_exchange (n : ℕ) (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    let g := fun k a b c d => pullFirst k a b c d - pullSecond k a b c d
    g n a b c d = 0 →
    g (n+1) a b c d = a/(a+b)*g n (a+1) b c d + c/(c+d)*g n a b (c+1) d := by
  dsimp only
  intro tie
  have wA := monotone_gap n a b (a+1) b c d ha hb hc hd (by linarith) le_rfl
  have fA := monotone_gap n a (b+1) a b c d ha hb hc hd le_rfl (by linarith)
  have wB := monotone_gap n c d (c+1) d a b hc hd ha hb (by linarith) le_rfl
  have fB := monotone_gap n c (d+1) c d a b hc hd ha hb le_rfl (by linarith)
  rw [swap_gap n c d a b, swap_gap n (c+1) d a b] at wB
  rw [swap_gap n c (d+1) a b, swap_gap n c d a b] at fB
  rw [exchange n a b c d (add_pos ha hb) (add_pos hc hd)]
  dsimp only
  rw [max_eq_left (by linarith only [wA, tie]), max_eq_right (by linarith only [fA, tie]),
    max_eq_left (by linarith only [wB, tie]), max_eq_right (by linarith only [fB, tie])]
  ring

lemma success_succ (n : ℕ) (hn0 : 0 < n) (cut : H3)
    (replace : ∀ (p s c d : ℝ), 0 < p → p < 1 → 0 < s → 0 < c → 0 < d →
        p ≤ c/(c+d) → s+1 ≤ c+d →
        let g := fun k a b c d => pullFirst k a b c d - pullSecond k a b c d
        let a := p*(s+1)
        let b := (1-p)*(s+1)
        g (n+1) a b c d = 0 →
        p*(1-p)/((s+1)*(s+2)) *
          (max (g n (a+2) b c d) 0 - max (g n (a+1) (b+1) c d) 0) ≤
          p * (g (n+1) (p*s+1) ((1-p)*s) c d - g (n+1) (a+1) b c d)) :
    ∀ (p s c d : ℝ), 0 < p → p < 1 → 0 < s → 0 < c → 0 < d →
      p ≤ c/(c+d) → s+1 ≤ c+d →
      let g := fun a b u v => pullFirst (n+1) a b u v - pullSecond (n+1) a b u v
      let a := p*(s+1)
      let b := (1-p)*(s+1)
      g a b c d = 0 → 0 ≤ p*g (p*s+1) ((1-p)*s) c d + c/(c+d)*g a b (c+1) d := by
  intro p s c d hp hp' hs hc hd hm ht
  dsimp only
  intro tie
  let g := fun k a b c d => pullFirst k a b c d - pullSecond k a b c d
  let a := p*(s+1)
  let b := (1-p)*(s+1)
  let margin := p*(1-p)/((s+1)*(s+2)) *
    (max (g n (a+2) b c d) 0 - max (g n (a+1) (b+1) c d) 0)
  have base : g (n+2) a b c d =
      p*g (n+1) (a+1) b c d + c/(c+d)*g (n+1) a b (c+1) d := by
    have hab : a+b = s+1 := by dsimp [a, b]; ring
    have ha : 0 < a := by dsimp [a]; positivity
    have hb : 0 < b := by dsimp [b]; positivity
    have he := tie_exchange (n+1) a b c d ha hb hc hd tie
    change g (n+2) a b c d = a/(a+b)*g (n+1) (a+1) b c d + c/(c+d)*g (n+1) a b (c+1) d at he
    rwa [hab, show a/(s+1) = p by dsimp [a]; field_simp] at he
  have h : margin ≤ p*(g (n+1) (p*s+1) ((1-p)*s) c d - g (n+1) (a+1) b c d) :=
    replace p s c d hp hp' hs hc hd hm ht tie
  have hr : -g (n+2) a b c d ≤ margin := by
    rcases lt_or_ge (g (n+2) a b c d) 0 with hn | hn
    · exact cut n p s c d hn0 hp hp' hs hc hd hm ht tie hn
    · exact (neg_nonpos.mpr hn).trans (margin_nonneg n p s c d hp hp' hs hc hd)
  change 0 ≤ p*g (n+1) (p*s+1) ((1-p)*s) c d + c/(c+d)*g (n+1) a b (c+1) d
  linarith only [h, hr, base]

theorem main : H1 → H2 → H3 → OMA.R_finance_berry_two_armed_bandit_R1_H1_R1.H1 := by
  intro twoPulls shiftBound cut
  let g := fun k a b c d => pullFirst k a b c d - pullSecond k a b c d
  let SuccessAt := fun n =>
    ∀ (p s c d : ℝ), 0 < p → p < 1 → 0 < s → 0 < c → 0 < d →
      p ≤ c/(c+d) → s+1 ≤ c+d →
      let a := p*(s+1)
      let b := (1-p)*(s+1)
      g n a b c d = 0 → 0 ≤ p*g n (p*s+1) ((1-p)*s) c d + c/(c+d)*g n a b (c+1) d
  let NeutralAt := fun n =>
    ∀ (p s c d : ℝ), 0 < p → p < 1 → 0 < s → 0 < c → 0 < d →
      p ≤ c/(c+d) → s+1 ≤ c+d →
      g (n+1) (p*s) ((1-p)*s) c d ≤ 0 → g n (p*(s+1)) ((1-p)*(s+1)) c d ≤ 0
  have both : ∀ n, SuccessAt n ∧ NeutralAt n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have bound := shiftBound n (fun k hk => (ih k hk).2)
      have hs : SuccessAt n := by
        cases n with
        | zero => exact success_zero
        | succ m =>
          cases m with
          | zero => exact twoPulls
          | succ m => exact success_succ (m+1) (Nat.succ_pos m) cut (bound.2 (m+1) rfl)
      exact ⟨hs, neutral_step_at n hs bound.1⟩
  exact fun n => (both n).1

end OMA.R_finance_berry_two_armed_bandit_R1_H1_R1_H1_R1
