import OMAStatements.S_finance_berry_two_armed_bandit

-- Credit: @JasonZhu314
-- Source: https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html
-- Berry, A Bernoulli two-armed bandit (1972), Conjecture B.
-- This proves the unrestricted-mean theorem for N + 1 pulls whenever
-- N ≤ (c+d) - (a+b) + 4, including every horizon through five pulls.
-- H1 and H2 are needed only to go beyond this theorem.
namespace OMA.R_finance_berry_two_armed_bandit_R3

open OMA.S_finance_berry_two_armed_bandit

/-- Quantitative lower bound when the less informed arm has little
prior information. The bound itself is asserted for every concentration. -/
def H1 : Prop :=
  ∀ (n : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d →
    a / (a + b) = c / (c + d) → 1 ≤ n →
    let p := a / (a + b)
    p * (1 - p) * ((c+d)/(c+d+n) - n * (a+b)/(a+b+1)) ≤
      pullFirst n a b c d - pullSecond n a b c d

/-- The remaining equal-mean region has strictly ordered, close concentrations
and at least six pulls. The one-sided bound from learning the other arm
on every draw would be negative here. -/
def H2 : Prop :=
  ∀ (n : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d →
    a / (a + b) = c / (c + d) → a+b < c+d → c+d+4 < a+b+n →
    (c+d)/(c+d+n) < n * (a+b)/(a+b+1) →
    pullSecond n a b c d ≤ pullFirst n a b c d

-- The exchange identity, swap and monotonicity lemmas below are from
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/finance-berry-two-armed-bandit.R1.H1.R1.lean (via LTS Wiki)
-- Credit: @TommyMaHaoKun
-- SPDX-License-Identifier: Apache-2.0
lemma swap_value (n : ℕ) (a b c d : ℝ) : value n a b c d = value n c d a b := by
  induction n generalizing a b c d with
  | zero => rfl
  | succ n ih =>
    change max (pullFirst n a b c d) (pullSecond n a b c d) =
      max (pullFirst n c d a b) (pullSecond n c d a b)
    unfold pullFirst pullSecond
    rw [max_comm]
    rw [ih a b (c + 1) d, ih a b c (d + 1), ih (a + 1) b c d, ih a (b + 1) c d]

lemma equal_actions (n : ℕ) (c d : ℝ) :
    pullFirst n c d c d = pullSecond n c d c d := by
  unfold pullFirst pullSecond
  rw [swap_value n (c + 1) d c d, swap_value n c (d + 1) c d]

lemma after_first (n : ℕ) (a b c d : ℝ) :
    value (n + 1) a b c d =
      pullSecond n a b c d + max (pullFirst n a b c d - pullSecond n a b c d) 0 := by
  change max (pullFirst n a b c d) (pullSecond n a b c d) = _
  rcases le_total (pullFirst n a b c d) (pullSecond n a b c d) with hl | hr
  · rw [max_eq_right hl, max_eq_right (sub_nonpos.mpr hl), add_zero]
  · rw [max_eq_left hr, max_eq_left (sub_nonneg.mpr hr)]
    ring

lemma after_second (n : ℕ) (a b c d : ℝ) :
    value (n + 1) a b c d =
      pullFirst n a b c d + max (-(pullFirst n a b c d - pullSecond n a b c d)) 0 := by
  change max (pullFirst n a b c d) (pullSecond n a b c d) = _
  rw [neg_sub]
  rcases le_total (pullFirst n a b c d) (pullSecond n a b c d) with hl | hr
  · rw [max_eq_right hl, max_eq_left (sub_nonneg.mpr hl)]
    ring
  · rw [max_eq_left hr, max_eq_right (sub_nonpos.mpr hr), add_zero]

/-- Compare pulling the two arms once in either order before playing optimally. -/
lemma exchange (n : ℕ) (a b c d : ℝ) (hs : 0 < a + b) (ht : 0 < c + d) :
    let g := fun (i j k l : ℝ) => pullFirst n i j k l - pullSecond n i j k l
    pullFirst (n + 1) a b c d - pullSecond (n + 1) a b c d =
      a / (a + b) * max (g (a + 1) b c d) 0 +
      b / (a + b) * max (g a (b + 1) c d) 0 -
      (c / (c + d) * max (-g a b (c + 1) d) 0 +
       d / (c + d) * max (-g a b c (d + 1)) 0) := by
  have equal :
      a / (a + b) * (1 + pullSecond n (a + 1) b c d) +
      b / (a + b) * pullSecond n a (b + 1) c d =
      c / (c + d) * (1 + pullFirst n a b (c + 1) d) +
      d / (c + d) * pullFirst n a b c (d + 1) := by
    unfold pullFirst pullSecond
    field_simp
    ring
  dsimp only
  rw [pullFirst, pullSecond, after_first n (a + 1) b c d, after_first n a (b + 1) c d,
      after_second n a b (c + 1) d, after_second n a b c (d + 1)]
  linear_combination equal

lemma swap_gap (n : ℕ) (a b c d : ℝ) :
    pullFirst n a b c d - pullSecond n a b c d =
      -(pullFirst n c d a b - pullSecond n c d a b) := by
  unfold pullFirst pullSecond
  rw [swap_value n (a + 1) b c d, swap_value n a (b + 1) c d,
    swap_value n a b (c + 1) d, swap_value n a b c (d + 1)]
  ring

lemma avg_le {p q x y u v : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hpq : p ≤ q) (hx : x ≤ u) (hy : y ≤ v) (h : v ≤ u) :
    p * x + (1 - p) * y ≤ q * u + (1 - q) * v := by
  nlinarith only [mul_le_mul_of_nonneg_left hx hp,
    mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hp'),
    mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr h)]

/-- The first-arm advantage increases when a success parameter increases or
a failure parameter decreases. -/
lemma monotone_gap (n : ℕ) (a b u v c d : ℝ)
    (ha : 0 < a) (hv : 0 < v) (hc : 0 < c) (hd : 0 < d) (hau : a ≤ u) (hvb : v ≤ b) :
    pullFirst n a b c d - pullSecond n a b c d ≤
    pullFirst n u v c d - pullSecond n u v c d := by
  induction n generalizing a b u v c d with
  | zero =>
    have hs : 0 < a + b := by linarith
    have hr : 0 < u + v := by linarith
    have hab : a / (a + b) ≤ u / (u + v) := by
      rw [div_le_div_iff₀ hs hr]
      nlinarith only [mul_le_mul_of_nonneg_left hvb ha.le,
        mul_le_mul_of_nonneg_right hau (hv.le.trans hvb)]
    simpa [pullFirst, pullSecond, value] using (sub_le_sub hab (le_refl (c / (c + d))))
  | succ n ih =>
    have hs : 0 < a + b := by linarith
    have hr : 0 < u + v := by linarith
    have ht : 0 < c + d := by linarith
    have hab : a / (a + b) ≤ u / (u + v) := by
      rw [div_le_div_iff₀ hs hr]
      nlinarith only [mul_le_mul_of_nonneg_left hvb ha.le,
        mul_le_mul_of_nonneg_right hau (hv.le.trans hvb)]
    rw [exchange n _ _ _ _ hs ht, exchange n _ _ _ _ hr ht]
    dsimp only
    apply sub_le_sub
    · have rb : b / (a + b) = 1 - a / (a + b) := by field_simp; ring
      have rv : v / (u + v) = 1 - u / (u + v) := by field_simp; ring
      rw [rb, rv]
      apply avg_le (by positivity) ((div_le_one hs).mpr (by linarith)) hab
      · apply max_le_max_right
        apply ih <;> linarith
      · apply max_le_max_right
        apply ih <;> linarith
      · apply max_le_max_right
        apply ih <;> linarith
    · apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply max_le_max_right
        apply neg_le_neg
        apply ih <;> linarith
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply max_le_max_right
        apply neg_le_neg
        apply ih <;> linarith

/-- With two pulls left, one failure starting from a weakly smaller
mean forces a nonpositive advantage, regardless of concentrations. -/
lemma lost_one (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : a / (a+b) ≤ c / (c+d)) :
    pullFirst 1 a (b+1) c d - pullSecond 1 a (b+1) c d ≤ 0 := by
  have hs : 0 < a + b := add_pos ha hb
  have ht : 0 < c + d := add_pos hc hd
  have hx : 0 < a + (b + 1) := by linarith
  have hu : max ((a + 1) / (a + 1 + (b + 1)) - c / (c + d)) 0 ≤ 1 / (a + b) := by
    refine max_le ?_ (by positivity)
    have h₁ : (a + 1) / (a + 1 + (b + 1)) ≤ (a + 1) / (a + b) :=
      div_le_div_of_nonneg_left (by positivity) hs (by linarith)
    rw [add_div a 1 (a + b)] at h₁
    linarith
  have hl : a / (a + (b + 1 + 1)) - c / (c + d) ≤ 0 := by
    apply sub_nonpos.mpr
    exact le_trans (div_le_div_of_nonneg_left ha.le hs (by linarith)) h
  have hj (z : ℝ) :
      c / (c + d) - z ≤
        c / (c + d) * max (-(z - (c + 1) / (c + 1 + d))) 0 +
        d / (c + d) * max (-(z - c / (c + (d + 1)))) 0 := by
    calc
      _ = c / (c + d) * (-(z - (c + 1) / (c + 1 + d))) +
          d / (c + d) * (-(z - c / (c + (d + 1)))) := by
            have ht' : 0 < c + (d + 1) := by linarith
            rw [show c + 1 + d = c + (d + 1) by ring]
            field_simp
            ring
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
  rw [show (1 : ℕ) = 0 + 1 from rfl, exchange 0 a (b + 1) c d hx ht]
  simp only [pullFirst, pullSecond, value, mul_zero, add_zero, mul_one,
    max_eq_right hl]
  apply sub_nonpos.mpr
  calc
    _ ≤ a / (a + (b + 1)) * (1 / (a + b)) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = a / (a + b) - a / (a + (b + 1)) := by field_simp; ring
    _ ≤ c / (c + d) - a / (a + (b + 1)) := sub_le_sub h (le_refl _)
    _ ≤ _ := hj _

lemma between_means {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v)
    (h : u / (u + v) ≤ a / (a + b)) :
    u / (u + v) ≤ (a+u) / (a+u+(b+v)) ∧ (a+u) / (a+u+(b+v)) ≤ a / (a + b) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
  constructor <;> rw [div_le_div_iff₀ (by positivity) (by positivity)] <;> linarith

/-- Apply a history comparison at the empty histories. Split the larger
prior into a copy of the smaller and a positive multiple of that copy. -/
lemma from_comparison (n : ℕ)
    (ih : ∀ (a b c d u v : ℝ), 0 < a → 0 < b → 0 < c → 0 < d → 0 < u → 0 < v →
    u / (u + v) ≤ a / (a + b) → u / (u + v) ≤ c / (c + d) →
    c+d+n ≤ a+b+(u+v)+4 → a+b+n ≤ c+d+(u+v)+4 →
    (u / (u + v) = a / (a + b) ∨ c+d+n ≤ a+b+(u+v)+3) →
    (u / (u + v) = c / (c + d) ∨ a+b+n ≤ c+d+(u+v)+3) →
    pullFirst n (a+u) (b+v) c d - pullSecond n (a+u) (b+v) c d ≤
      pullFirst n a b (c+u) (d+v) - pullSecond n a b (c+u) (d+v))
    (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hs : a+b ≤ c+d) (hm : c / (c+d) ≤ a / (a+b)) (hr : a+b+n ≤ c+d+4) :
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  have hs' : 0 < a + b := by positivity
  have ht : 0 < c + d := by positivity
  let x := c / (c+d) * (a+b)
  let y := d / (c+d) * (a+b)
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have he : x + y = a + b := by unfold x y; field_simp
  have hxa : x ≤ a := by
    unfold x
    exact (le_div_iff₀ hs').mp hm
  have hmono := monotone_gap n x y a b c d hx hb hc hd hxa (by linarith)
  suffices h : 0 ≤ pullFirst n x y c d - pullSecond n x y c d by linarith
  rcases hs.eq_or_lt with eq | lt
  · have ex : x = c := by unfold x; rw [eq, div_mul_cancel₀ _ ht.ne']
    have ey : y = d := by linarith
    rw [ex, ey, equal_actions, sub_self]
  have hxc : x < c := by
    calc
      _ < c / (c+d) * (c+d) := mul_lt_mul_of_pos_left lt (by positivity)
      _ = c := div_mul_cancel₀ _ ht.ne'
  have hyd : y < d := by
    calc
      _ < d / (c+d) * (c+d) := mul_lt_mul_of_pos_left lt (by positivity)
      _ = d := div_mul_cancel₀ _ ht.ne'
  have hm' : (c-x) / (c-x+(d-y)) = x / (x+y) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]
    have hxy : c * y = d * x := by unfold x y; ring
    linarith
  have key := ih x y x y (c-x) (d-y) hx hy hx hy (by linarith) (by linarith)
    hm'.le hm'.le (by linarith) (by linarith) (Or.inl hm') (Or.inl hm')
  rw [show x+(c-x) = c by ring, show y+(d-y) = d by ring] at key
  have sw := swap_gap n c d x y
  linarith

lemma symmetric_exchange (n : ℕ) (a b c d : ℝ) (hs : 0 < a + b) (ht : 0 < c + d) :
    let g := fun (i j k l : ℝ) => pullFirst n i j k l - pullSecond n i j k l
    let j := fun x y z w => x / (x+y) * max (g (x+1) y z w) 0 +
      (1 - x / (x+y)) * max (g x (y+1) z w) 0
    pullFirst (n+1) a b c d - pullSecond (n+1) a b c d = j a b c d - j c d a b := by
  rw [exchange n a b c d hs ht]
  dsimp only
  rw [swap_gap n a b (c+1) d, swap_gap n a b c (d+1), neg_neg, neg_neg,
    show b / (a+b) = 1-a/(a+b) by field_simp; ring,
    show d / (c+d) = 1-c/(c+d) by field_simp; ring]

/-- Compare the expected positive parts from one more observation.
A failure crossing the reference mean is the only child outside the cone. -/
lemma compare_gain (n : ℕ)
    (ih : ∀ (a b c d u v : ℝ), 0 < a → 0 < b → 0 < c → 0 < d → 0 < u → 0 < v →
    u / (u + v) ≤ a / (a + b) → u / (u + v) ≤ c / (c + d) →
    c+d+n ≤ a+b+(u+v)+4 → a+b+n ≤ c+d+(u+v)+4 →
    (u / (u + v) = a / (a + b) ∨ c+d+n ≤ a+b+(u+v)+3) →
    (u / (u + v) = c / (c + d) ∨ a+b+n ≤ c+d+(u+v)+3) →
    pullFirst n (a+u) (b+v) c d - pullSecond n (a+u) (b+v) c d ≤
      pullFirst n a b (c+u) (d+v) - pullSecond n a b (c+u) (d+v)) :
    ∀ (a b c d u v : ℝ), 0 < a → 0 < b → 0 < c → 0 < d → 0 < u → 0 < v →
    u / (u + v) ≤ a / (a + b) → u / (u + v) ≤ c / (c + d) →
    c+d+(↑n+1) ≤ a+b+(u+v)+4 → a+b+(↑n+1) ≤ c+d+(u+v)+4 →
    (u / (u + v) = a / (a + b) ∨ c+d+(↑n+1) ≤ a+b+(u+v)+3) →
    (u / (u + v) = c / (c + d) ∨ a+b+(↑n+1) ≤ c+d+(u+v)+3) →
    let g := fun (i j k l : ℝ) => pullFirst n i j k l - pullSecond n i j k l
    let j := fun x y z w => x / (x+y) * max (g (x+1) y z w) 0 +
      (1 - x / (x+y)) * max (g x (y+1) z w) 0
    j (a+u) (b+v) c d ≤ j a b (c+u) (d+v) := by
  intro a b c d u v ha hb hc hd hu hv hma hmc hca hac sa sc
  dsimp only
  have hm := between_means ha hb hu hv hma
  have hs : u/(u+v) ≤ (a+1)/(a+1+b) := by
    apply hma.trans
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  apply avg_le (by positivity) ((div_le_one (by positivity)).mpr (by linarith)) hm.2
  · rw [show a+u+1 = a+1+u by ring]
    exact max_le_max_right _ (ih (a+1) b c d u v (by positivity) hb hc hd hu hv hs hmc
      (by linarith) (by linarith) (Or.inr (by linarith)) (sc.imp_right (by intro; linarith)))
  · rw [show b+v+1 = b+1+v by ring]
    by_cases stay : u/(u+v) ≤ a/(a+(b+1))
    · exact max_le_max_right _ (ih a (b+1) c d u v ha (by positivity) hc hd hu hv stay hmc
        (by linarith) (by linarith) (Or.inr (by linarith)) (sc.imp_right (by intro; linarith)))
    have low : (a+u)/(a+u+(b+1+v)) ≤ c/(c+d) := by
      have hdrop : a/(a+(b+1)) < u/(u+v) := lt_of_not_ge stay
      rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hdrop
      apply le_trans _ hmc
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    refine max_le (le_trans ?_ (le_max_right _ _)) (le_max_right _ _)
    by_cases ord : c+d ≤ a+u+(b+1+v)
    · have hk := from_comparison n ih c d (a+u) (b+1+v) hc hd (by positivity)
        (by positivity) ord low (by linarith)
      rw [swap_gap]
      linarith
    have nlt : (n : ℝ) < 2 := by linarith
    have nn : n < 2 := by exact_mod_cast nlt
    rcases (show n = 0 ∨ n = 1 by omega) with hn | hn
    · subst n
      simpa [pullFirst, pullSecond, value] using low
    · subst n
      norm_num at sa
      have pre : (a+u)/(a+u+(b+v)) ≤ c/(c+d) := by
        apply hm.2.trans
        rcases sa with h | h
        · exact h.symm.le.trans hmc
        · linarith
      rw [show b+1+v = b+v+1 by ring]
      exact lost_one (a+u) (b+v) c d (by positivity) (by positivity) hc hd pre
  · apply max_le_max_right
    apply monotone_gap <;> linarith

/-- The same observed counts on both sides, with an extra prior (u,v)
on opposite arms. The last two premises reserve one unit of slack once
an arm's empirical mean exceeds the reference level. -/
lemma compare_histories (n : ℕ) :
    ∀ (a b c d u v : ℝ), 0 < a → 0 < b → 0 < c → 0 < d → 0 < u → 0 < v →
    u / (u + v) ≤ a / (a + b) → u / (u + v) ≤ c / (c + d) →
    c+d+n ≤ a+b+(u+v)+4 → a+b+n ≤ c+d+(u+v)+4 →
    (u / (u + v) = a / (a + b) ∨ c+d+n ≤ a+b+(u+v)+3) →
    (u / (u + v) = c / (c + d) ∨ a+b+n ≤ c+d+(u+v)+3) →
    pullFirst n (a+u) (b+v) c d - pullSecond n (a+u) (b+v) c d ≤
      pullFirst n a b (c+u) (d+v) - pullSecond n a b (c+u) (d+v) := by
  induction n with
  | zero =>
    intro a b c d u v ha hb hc hd hu hv hma hmc _ _ _ _
    simpa [pullFirst, pullSecond, value] using
      sub_le_sub (between_means ha hb hu hv hma).2 (between_means hc hd hu hv hmc).2
  | succ n ih =>
    intro a b c d u v ha hb hc hd hu hv hma hmc hca hac sa sc
    push_cast at hca hac sa sc
    rw [symmetric_exchange n _ _ _ _ (by positivity) (by positivity),
      symmetric_exchange n a b (c+u) (d+v) (by positivity) (by positivity)]
    exact sub_le_sub (compare_gain n ih a b c d u v ha hb hc hd hu hv hma hmc hca hac sa sc)
      (compare_gain n ih c d a b u v hc hd ha hb hu hv hmc hma hac hca sc sa)

/-- Berry's conjecture up to and including 5 plus the concentration gap. -/
lemma finite_range (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hs : a+b ≤ c+d) (hm : c / (c+d) ≤ a / (a+b)) (hr : a+b+n ≤ c+d+4) :
    pullSecond n a b c d ≤ pullFirst n a b c d :=
  from_comparison n (compare_histories n) a b c d ha hb hc hd hs hm hr

theorem main : H1 → H2 → type_of% @OMA.S_finance_berry_two_armed_bandit.main := by
  intro small core n a b c d ha hb hc hd hs hm
  rcases le_or_gt (a+b+n) (c+d+4) with hr | hr
  · exact finite_range n a b c d ha hb hc hd hs hm hr
  have hs' : 0 < a + b := by positivity
  have ht : 0 < c + d := by positivity
  let x := c / (c+d) * (a+b)
  let y := d / (c+d) * (a+b)
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have he : x + y = a + b := by unfold x y; field_simp
  have hxa : x ≤ a := (le_div_iff₀ hs').mp hm
  have hmono := monotone_gap n x y a b c d hx hb hc hd hxa (by linarith)
  suffices key : pullSecond n x y c d ≤ pullFirst n x y c d by linarith
  rcases hs.eq_or_lt with eq | lt
  · have ex : x = c := by unfold x; rw [eq, div_mul_cancel₀ _ ht.ne']
    have ey : y = d := by linarith
    rw [ex, ey, equal_actions]
  have same : x / (x+y) = c / (c+d) := by
    rw [he]
    exact mul_div_cancel_right₀ _ hs'.ne'
  rcases lt_or_ge ((c+d)/(c+d+n)) (n * (x+y)/(x+y+1)) with hg | hg
  · exact core n x y c d hx hy hc hd same (by linarith) (by linarith) hg
  have hn : 1 ≤ n := by
    by_contra! h
    have : n = 0 := by omega
    subst n
    norm_num at hr
    linarith
  have lo := small n x y c d hx hy hc hd same hn
  have hp : x / (x+y) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  exact sub_nonneg.mp (le_trans (mul_nonneg (mul_nonneg (by positivity)
    (sub_nonneg.mpr hp)) (sub_nonneg.mpr hg)) lo)

end OMA.R_finance_berry_two_armed_bandit_R3
