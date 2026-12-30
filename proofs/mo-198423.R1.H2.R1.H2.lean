import OMAReductions.R_mo_198423_R1_H2_R1
-- Credit: @mjkang-estrella

/-!
# Three or more selections in a bipartite incidence network

This proves the last hypothesis `H2` (`3 ≤ M`, `2 * M < N`) of the reduction
`mo-198423.R1.H2.R1`. The argument does not use the degree bound, nor the
hypothesis that a row and a column share at most one entry.

## Outline

* A network carries a row array, a column array and one interpolated kernel per
  edge with parameter `t ∈ [0, 1]`. At `t = 1` it is the wanted sum, and at
  `t = 0` it splits into local factors.
* The local vertex arrays come from truncations of `(∑ x)^M`. They have no
  zeros on an open half plane through the origin, by Laguerre polar steps
  and a limit.
* Hence every network is free of zeros when all `|t| < 1`. Far edges
  therefore have an effect that vanishes with their distance (Schwarz lemma).
* Crossing one edge in a double cover does not increase the network sum
  (total positivity of order two and the Cauchy-Binet identity). This yields
  covers with few short closed walks whose normalised sum is no larger.
* Averaging over all covers with a calibrated type gives covers whose
  normalised sum is almost as large as the wanted bound. Together these
  bound the soft network below, and `t → 1` gives the inequality.

## Sources and credit

* Problem: MathOverflow question 198423, and Conjecture 28 of Huang, Kashyap
  and Vontobel (arXiv 2306.02280).
* The idea of comparing finite covers with a calibrated grouped model, and of
  passing through zero free interpolations, was learned from the mathematical
  exposition of the external solution by yukiiqwq245
  (https://github.com/yukiiqwq245/Math, directory Conjecture28). No code from
  that repository is used. The Lean development below is independent.
* The reduction to this step, and the case `M = 1`, are by earlier Left to Solve
  contributors. See `reductions/mo-198423.R1.H2.R1.lean`.
* The incidence section and the conversion from multisets to finite edge types
  are reused from @Qwert-ly's proof of the sibling `mo-198423.R1.H2.R1.H1`,
  which adapts @edjez's proof of `mo-198423.R1.H1` and credits the desk notes
  of @yxchen-leo.
* This step: @mjkang-estrella.
-/

section PartA
open Finset

namespace LiftStep

/-- Half plane with inner normal `u`. -/
def Hp (u : ℂ) : Set ℂ := {z | 0 < (starRingEnd ℂ u * z).re}

/-- Binomially normalised polynomial. -/
def pol (q : ℕ) (p : ℕ → ℂ) (x : ℂ) : ℂ :=
  ∑ i ∈ range (q + 1), (q.choose i : ℂ) * p i * x ^ i

lemma pol_split (q : ℕ) (p : ℕ → ℂ) (x : ℂ) :
    pol (q + 1) p x = pol q p x + x * pol q (fun i => p (i + 1)) x := by
  unfold pol
  rw [sum_range_succ' _ (q+1)]
  have h1 : ∑ i ∈ range (q + 1), ((q+1).choose (i+1) : ℂ) * p (i+1) * x ^ (i+1)
      = ∑ i ∈ range (q + 1), (q.choose (i+1) : ℂ) * p (i+1) * x ^ (i+1)
        + x * ∑ i ∈ range (q + 1), (q.choose i : ℂ) * p (i+1) * x ^ i := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.choose_succ_succ]; push_cast; ring
  rw [h1]
  have h2 : ∑ i ∈ range (q + 1), (q.choose i : ℂ) * p i * x ^ i
      = ∑ i ∈ range (q + 1), (q.choose (i+1) : ℂ) * p (i+1) * x ^ (i+1) + p 0 := by
    have := sum_range_succ' (fun i => (q.choose i : ℂ) * p i * x ^ i) (q+1)
    rw [sum_range_succ] at this
    simp at this
    simpa using this
  rw [h2]; simp; ring

/-- the polynomial as a Mathlib polynomial -/
noncomputable def polP (q : ℕ) (p : ℕ → ℂ) : Polynomial ℂ :=
  ∑ i ∈ range (q + 1), Polynomial.C ((q.choose i : ℂ) * p i) * Polynomial.X ^ i

lemma polP_eval (q p x) : (polP q p).eval x = pol q p x := by
  simp [polP, pol, Polynomial.eval_finset_sum]

lemma polP_natDegree (q p) : (polP q p).natDegree ≤ q := by
  unfold polP
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  have := mem_range.mp hi; omega

lemma polP_deriv (q p x) : (polP (q+1) p).derivative.eval x
    = (q+1) * pol q (fun i => p (i+1)) x := by
  unfold polP pol
  rw [Polynomial.derivative_sum, Polynomial.eval_finset_sum, sum_range_succ', mul_sum]
  simp only [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, pow_zero, Polynomial.derivative_one,
    mul_zero, Polynomial.eval_zero, add_zero]
  refine sum_congr rfl fun i _ => ?_
  have h : ((q+1).choose (i+1) : ℂ) * (i+1) = (q+1) * q.choose i := by
    exact_mod_cast (Nat.add_one_mul_choose_eq q i).symm
  simp only [Nat.add_sub_cancel]
  push_cast
  linear_combination (p (i+1) * x^i) * h

/-- Laguerre's polar step. -/
lemma polar_ne {u : ℂ} {q : ℕ} {p : ℕ → ℂ} (h : ∀ x ∈ Hp u, pol (q+1) p x ≠ 0)
    {x z : ℂ} (hx : x ∈ Hp u) (hz : z ∈ Hp u) :
    pol q (fun i => p i + z * p (i+1)) x ≠ 0 := by
  intro h0
  set P := polP (q+1) p with hP
  have hPx : P.eval x ≠ 0 := by rw [hP, polP_eval]; exact h x hx
  have hP0 : P ≠ 0 := by rintro h; simp [h] at hPx
  have e1 : pol q p x + z * pol q (fun i => p (i+1)) x = 0 := by
    rw [← h0]; unfold pol; rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have e2 := pol_split q p x
  have hd := (IsAlgClosed.splits P).eval_derivative_div_eval_of_ne_zero hPx
  have hdv : P.derivative.eval x = (q+1) * pol q (fun i => p (i+1)) x := polP_deriv q p x
  have hPv : P.eval x = pol (q+1) p x := polP_eval _ _ _
  -- (x - z) * P' = (q+1) P
  have key : (x - z) * P.derivative.eval x = (q+1) * P.eval x := by
    rw [hdv, hPv, e2]; linear_combination (-(q:ℂ) - 1) * e1
  set W := (P.roots.map fun r => 1 / (x - r)).sum with hW
  have key2 : (x - z) * W = q + 1 := by
    rw [← hd]; field_simp; linear_combination key
  set c := starRingEnd ℂ u with hc
  set d := (c * x).re with hdd
  have hdpos : 0 < d := hx
  have hcard : (Multiset.card P.roots : ℝ) ≤ q + 1 := by
    have := (Polynomial.card_roots' P).trans (polP_natDegree (q+1) p)
    exact_mod_cast this
  -- general inequality
  have gen : ∀ s : Multiset ℂ, (∀ r ∈ s, (c * r).re ≤ 0) →
      d * ‖(s.map fun r => 1 / (x - r)).sum‖^2 ≤
        (Multiset.card s : ℝ) * (c * starRingEnd ℂ ((s.map fun r => 1 / (x - r)).sum)).re := by
    intro s hs
    have t1 : ∀ r ∈ s, d * ‖1 / (x - r)‖^2 ≤ (c * starRingEnd ℂ (1/(x-r))).re := by
      intro r hr
      have h1 : d ≤ (c * (x - r)).re := by
        rw [mul_sub, Complex.sub_re]; have := hs r hr; linarith
      have hne : x - r ≠ 0 := by rintro h; rw [h] at h1; simp at h1; linarith
      have hn : 0 < ‖x-r‖^2 := by positivity
      have e : c * starRingEnd ℂ (1/(x-r)) = (c * (x-r)) * ((1/‖x-r‖^2 : ℝ) : ℂ) := by
        have : (starRingEnd ℂ (x-r)) * (x-r) = ((‖x-r‖^2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have h2 : starRingEnd ℂ (x-r) ≠ 0 := (map_ne_zero _).mpr hne
        have h3 : ((‖x-r‖^2:ℝ):ℂ) ≠ 0 := by exact_mod_cast hn.ne'
        rw [map_div₀, map_one, Complex.ofReal_div, ← this]
        field_simp
        simp
      rw [e, Complex.re_mul_ofReal, norm_div, norm_one, div_pow, one_pow]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    clear hs
    induction s using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
      have ih := ih fun r hr => t1 r (Multiset.mem_cons_of_mem hr)
      have h1 := t1 r (Multiset.mem_cons_self _ _)
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
      set A := 1/(x-r)
      set S := (s.map fun r => 1 / (x - r)).sum
      set m := (Multiset.card s : ℝ)
      have hm : 0 ≤ m := by positivity
      rw [map_add, mul_add, Complex.add_re]
      set a := (c * starRingEnd ℂ A).re
      set b := (c * starRingEnd ℂ S).re
      have hn : ‖A+S‖ ≤ ‖A‖+‖S‖ := norm_add_le _ _
      have hn2 : ‖A+S‖^2 ≤ (‖A‖+‖S‖)^2 := by gcongr
      push_cast
      have hb : 0 ≤ m * b := le_trans (by positivity) ih
      rcases hm.eq_or_lt with h0 | hm
      · have : s = 0 := by
          have : (Multiset.card s : ℝ) = 0 := h0.symm
          exact Multiset.card_eq_zero.mp (by exact_mod_cast this)
        have hS : S = 0 := by simp [S, this]
        have hb0 : b = 0 := by simp [b, hS]
        have hm0 : (Multiset.card s : ℝ) = 0 := h0.symm
        rw [hS, hb0, hm0]; simpa using h1
      · have hb' : d * ‖S‖^2 / m ≤ b := by rw [div_le_iff₀ hm]; linarith
        have : (m+1) * (a+b) ≥ (m+1) * (d*‖A‖^2 + d*‖S‖^2/m) := by gcongr
        have h3 : (m+1) * (d*‖A‖^2 + d*‖S‖^2/m) - d*(‖A‖+‖S‖)^2 = d * (m*‖A‖-‖S‖)^2/m := by
          field_simp; ring
        have h4 : 0 ≤ d * (m*‖A‖-‖S‖)^2/m := by positivity
        nlinarith
  have hroots : ∀ r ∈ P.roots, (c * r).re ≤ 0 := by
    intro r hr
    by_contra hcon
    push Not at hcon
    refine h r hcon ?_
    rw [← polP_eval]; exact (Polynomial.mem_roots hP0).mp hr
  have g := gen P.roots hroots
  rw [← hW] at g
  have hq : (0:ℝ) < q + 1 := by positivity
  have hWne : W ≠ 0 := by
    rintro h; rw [h, mul_zero] at key2
    exact_mod_cast (show ((q:ℂ)+1) ≠ 0 by exact_mod_cast Nat.succ_ne_zero q) key2.symm
  have hWpos : 0 < ‖W‖^2 := by positivity
  have hre : 0 ≤ (c * starRingEnd ℂ W).re := by
    by_contra hcon
    push Not at hcon
    have : (Multiset.card P.roots : ℝ) * (c * starRingEnd ℂ W).re ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hcon.le
    have : 0 < d * ‖W‖^2 := by positivity
    linarith
  have g2 : d * ‖W‖^2 ≤ (q+1) * (c * starRingEnd ℂ W).re := g.trans (by gcongr)
  -- (q+1) conj W = (x-z) |W|^2
  have e3 : ((q+1 : ℝ) : ℂ) * (c * starRingEnd ℂ W) = c * (x - z) * ((‖W‖^2 : ℝ) : ℂ) := by
    have : W * starRingEnd ℂ W = ((‖W‖^2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← this]; push_cast; linear_combination (-c * starRingEnd ℂ W) * key2
  have e4 := congrArg Complex.re e3
  rw [Complex.re_ofReal_mul, Complex.re_mul_ofReal] at e4
  rw [e4] at g2
  have : d ≤ (c * (x - z)).re := le_of_mul_le_mul_right g2 hWpos
  rw [mul_sub, Complex.sub_re] at this
  have hz' : 0 < (c * z).re := hz
  linarith

/-! ### One port -/

/-- `α (a+d) + β (b+c)` does not vanish. -/
def Port (α β : ℂ) (X Y : Set ℂ) : Prop :=
  ∀ a b c d : ℂ, (∀ x ∈ X, ∀ y ∈ Y, a + b * x + c * y + d * x * y ≠ 0) →
    α * (a + d) + β * (b + c) ≠ 0

/-- A quadratic without zeros in the open disk. -/
lemma quad_bound {a b c : ℂ} (h : ∀ s : ℂ, ‖s‖ < 1 → a + b * s + c * s^2 ≠ 0) : ‖c‖ ≤ ‖a‖ := by
  by_contra hc
  push Not at hc
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact absurd hc (not_lt.mpr (norm_nonneg _))
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (b^2 - 4*a*c) (n := 2) (by norm_num)
  set r := (-b + w) / (2*c)
  set r' := (-b - w) / (2*c)
  have hr : a + b * r + c * r^2 = 0 := by simp only [r]; field_simp; linear_combination hw
  have hr' : a + b * r' + c * r'^2 = 0 := by simp only [r']; field_simp; linear_combination hw
  have h1 : 1 ≤ ‖r‖ := by by_contra hh; exact h r (not_le.mp hh) hr
  have h2 : 1 ≤ ‖r'‖ := by by_contra hh; exact h r' (not_le.mp hh) hr'
  have : a = c * (r * r') := by simp only [r, r']; field_simp; linear_combination hw
  rw [this, norm_mul, norm_mul] at hc
  have : 1 ≤ ‖r‖ * ‖r'‖ := one_le_mul_of_one_le_of_one_le h1 h2
  nlinarith [norm_nonneg c]

lemma one_add_ne {s : ℂ} (h : ‖s‖ < 1) : 1 + s ≠ 0 := by
  intro h0
  have : s = -1 := by linear_combination h0
  rw [this] at h; simp at h

/-- quadratic trick with centre `p`. -/
lemma port_core {X Y : Set ℂ} {p p' u v : ℂ} (hv : ‖v‖ < ‖u‖)
    (hX : ∀ s : ℂ, ‖s‖ < 1 → (p - p' * s) / (1 + s) ∈ X)
    (hY : ∀ s : ℂ, ‖s‖ < 1 → (starRingEnd ℂ p - starRingEnd ℂ p' * s) / (1 + s) ∈ Y)
    (hp : p * starRingEnd ℂ p = 1) (hp' : p' * starRingEnd ℂ p' = 1)
    (hb : u * p - v * p' = u * starRingEnd ℂ p - v * starRingEnd ℂ p') :
    Port (u + v) (u * p - v * p') X Y := by
  intro a b c d h
  set P := starRingEnd ℂ p
  set P' := starRingEnd ℂ p'
  have hq : ∀ s : ℂ, ‖s‖ < 1 →
      (a + b*p + c*P + d) + (2*a + b*(p - p') + c*(P-P') - d*(p*P'+p'*P)) * s
        + (a - b*p' - c*P' + d) * s^2 ≠ 0 := by
    intro s hs
    have h1 := one_add_ne hs
    have := h _ (hX s hs) _ (hY s hs)
    intro h0
    apply this
    field_simp
    linear_combination h0 + d * hp + d * s^2 * hp'
  have hb1 := quad_bound hq
  have hb0 : a + b*p + c*P + d ≠ 0 := by simpa using hq 0 (by simp)
  have e : (u+v)*(a+d) + (u*p-v*p')*(b+c)
      = u * (a + b*p + c*P + d) + v * (a - b*p' - c*P' + d) := by
    linear_combination c * hb
  rw [e]
  intro h0
  have : ‖u * (a + b*p + c*P + d)‖ = ‖v * (a - b*p' - c*P' + d)‖ := by
    rw [eq_neg_of_add_eq_zero_left h0, norm_neg]
  rw [norm_mul, norm_mul] at this
  have h3 : 0 < ‖a + b*p + c*P + d‖ := by positivity
  nlinarith [norm_nonneg v]

/-- Complex noise in the right half plane. -/
lemma port_disk {t : ℂ} (ht : ‖t‖ < 1) : Port ((1+t)/2) ((1-t)/2) (Hp 1) (Hp 1) := by
  have H : ∀ s : ℂ, ‖s‖ < 1 → (1 - 1 * s) / (1 + s) ∈ Hp 1 := by
    intro s hs
    have h1 := one_add_ne hs
    have h2 : 0 < Complex.normSq (1+s) := Complex.normSq_pos.mpr h1
    have h3 : ‖s‖^2 < 1 := by nlinarith [norm_nonneg s]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h3
    change 0 < Complex.re _
    simp only [map_one, one_mul, Complex.div_re]
    rw [← add_div]
    apply div_pos _ h2
    simp; nlinarith
  have := port_core (X := Hp 1) (Y := Hp 1) (p := 1) (p' := 1) (u := 1/2) (v := t/2)
    (by rw [norm_div, norm_div]; simp; linarith)
    H (by simpa using H) (by simp) (by simp) (by simp)
  convert this using 1 <;> ring

/-- Real noise in tilted frames. -/
lemma port_real {α β : ℝ} (hβ : 0 < β) (hαβ : β ≤ α) {u : ℂ} (hu : 0 < u.re) :
    Port α β (Hp u) (Hp (starRingEnd ℂ u)) := by
  -- normalise
  set n := ‖u‖
  have hn : 0 < n := by
    have : u ≠ 0 := by rintro rfl; simp at hu
    positivity
  set C := u.re / n
  set S := u.im / n
  have hCS : C^2 + S^2 = 1 := by
    have : n^2 = u.re^2 + u.im^2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    simp only [C, S]; field_simp; linarith
  have hC : 0 < C := div_pos hu hn
  have hα : 0 < α := hβ.trans_le hαβ
  set σ := β / α * S
  have hba : β/α ≤ 1 := by rw [div_le_one hα]; exact hαβ
  have hba0 : 0 < β/α := div_pos hβ hα
  have hσ : σ^2 < 1 := by
    have : σ^2 ≤ S^2 := by
      simp only [σ]; rw [mul_pow]
      have : (β/α)^2 ≤ 1 := pow_le_one₀ hba0.le hba
      nlinarith [sq_nonneg S]
    nlinarith [sq_pos_of_pos hC]
  set κ := Real.sqrt (1 - σ^2)
  have hκ : 0 < κ := Real.sqrt_pos.mpr (by linarith)
  have hκ2 : κ^2 = 1 - σ^2 := Real.sq_sqrt (by linarith)
  -- p = e^{i(θ-φ)}, p' = e^{i(θ+φ)}
  set e : ℂ := ⟨C, S⟩
  set w : ℂ := ⟨κ, -σ⟩
  have he : e * starRingEnd ℂ e = 1 := by
    apply Complex.ext <;> simp [e] <;> nlinarith
  have hw : w * starRingEnd ℂ w = 1 := by
    apply Complex.ext <;> simp [w] <;> nlinarith
  have hue : u = n * e := by
    apply Complex.ext <;> simp [e, C, S] <;> field_simp
  have mem : ∀ s : ℂ, ‖s‖ < 1 → 0 < ((w - starRingEnd ℂ w * s) / (1 + s)).re := by
    intro s hs
    have h1 := one_add_ne hs
    have h2 : 0 < Complex.normSq (1+s) := Complex.normSq_pos.mpr h1
    have h3 : ‖s‖^2 < 1 := by nlinarith [norm_nonneg s]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h3
    rw [Complex.div_re, ← add_div]
    apply div_pos _ h2
    simp [w]
    nlinarith [mul_pos hκ (sub_pos.mpr h3)]
  have mem' : ∀ s : ℂ, ‖s‖ < 1 → 0 < ((starRingEnd ℂ w - w * s) / (1 + s)).re := by
    intro s hs
    have h1 := one_add_ne hs
    have h2 : 0 < Complex.normSq (1+s) := Complex.normSq_pos.mpr h1
    have h3 : ‖s‖^2 < 1 := by nlinarith [norm_nonneg s]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h3
    rw [Complex.div_re, ← add_div]
    apply div_pos _ h2
    simp [w]
    nlinarith [mul_pos hκ (sub_pos.mpr h3)]
  set A : ℝ := (α + β * C / κ) / 2
  set B : ℝ := (α - β * C / κ) / 2
  have hcore := port_core (X := Hp u) (Y := Hp (starRingEnd ℂ u)) (p := e * w)
    (p' := e * starRingEnd ℂ w) (u := (A:ℂ)) (v := (B:ℂ)) ?_ ?_ ?_ ?_ ?_ ?_
  · have h1 : (A:ℂ) + B = α := by
      rw [← Complex.ofReal_add]; congr 1; simp only [A, B]; ring
    have h2 : (A:ℂ) * (e*w) - B * (e * starRingEnd ℂ w) = β := by
      have hs : α * σ = β * S := by simp only [σ]; field_simp
      have hAB : A - B = β * C / κ := by simp only [A, B]; ring
      have hAB' : A + B = α := by simp only [A, B]; ring
      have hAB2 : (A - B) * κ = β * C := by rw [hAB]; field_simp
      apply Complex.ext
      · simp [e, w]; linear_combination C * hAB2 + S * hs + S * σ * hAB' + β * hCS
      · simp [e, w]; linear_combination S * hAB2 - C * hs - C * σ * hAB'
    rwa [h1, h2] at hcore
  · have hp : 0 < β * C / κ := by positivity
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have : 0 < A := by simp only [A]; positivity
    rw [abs_of_pos this, abs_lt]; constructor <;> simp only [A, B] <;> linarith
  · intro s hs
    change 0 < Complex.re _
    have : starRingEnd ℂ u * ((e*w - e*starRingEnd ℂ w * s)/(1+s))
        = (n:ℂ) * ((w - starRingEnd ℂ w * s)/(1+s)) := by
      rw [hue, map_mul, Complex.conj_ofReal]
      linear_combination (n * ((w - starRingEnd ℂ w * s)/(1+s))) * he
    rw [this, Complex.re_ofReal_mul]; exact mul_pos hn (mem s hs)
  · intro s hs
    change 0 < Complex.re _
    have : starRingEnd ℂ (starRingEnd ℂ u) * ((starRingEnd ℂ (e*w)
          - starRingEnd ℂ (e*starRingEnd ℂ w) * s)/(1+s))
        = (n:ℂ) * ((starRingEnd ℂ w - w * s)/(1+s)) := by
      rw [Complex.conj_conj, map_mul, map_mul, Complex.conj_conj]
      nth_rewrite 1 [hue]
      linear_combination (n * ((starRingEnd ℂ w - w * s)/(1+s))) * he
    rw [this, Complex.re_ofReal_mul]; exact mul_pos hn (mem' s hs)
  · rw [map_mul]; linear_combination (w * starRingEnd ℂ w) * he + hw
  · rw [map_mul, Complex.conj_conj]; linear_combination (w * starRingEnd ℂ w) * he + hw
  · have hs : α * σ = β * S := by simp only [σ]; field_simp
    have hAB : A - B = β * C / κ := by simp only [A, B]; ring
    have hAB' : A + B = α := by simp only [A, B]; ring
    have hAB2 : (A - B) * κ = β * C := by rw [hAB]; field_simp
    apply Complex.ext
    · simp [e, w]
    · simp [e, w]; linear_combination 2 * S * hAB2 - 2 * C * hs - 2 * C * σ * hAB'

end LiftStep

end PartA

section PartB
open Finset

namespace LiftStep

lemma pol_add (q p p' x) : pol q (fun i => p i + p' i) x = pol q p x + pol q p' x := by
  unfold pol; rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring

lemma pol_smul (q c p x) : pol q (fun i => c * p i) x = c * pol q p x := by
  unfold pol; rw [mul_sum]; exact sum_congr rfl fun i _ => by ring

/-- two variable version -/
def bi (m n : ℕ) (p : ℕ → ℕ → ℂ) (x y : ℂ) : ℂ := pol m (fun i => pol n (p i) y) x

lemma bi_swap (m n p x y) : bi m n p x y = bi n m (fun j i => p i j) y x := by
  unfold bi pol
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma bi_add (m n p p' x y) : bi m n (fun i j => p i j + p' i j) x y = bi m n p x y + bi m n p' x y := by
  unfold bi; simp only [pol_add]

lemma bi_smul (m n c p x y) : bi m n (fun i j => c * p i j) x y = c * bi m n p x y := by
  unfold bi; simp only [pol_smul]

lemma bi_polar_left {u v : ℂ} {m n p} (h : ∀ x ∈ Hp u, ∀ y ∈ Hp v, bi (m+1) n p x y ≠ 0)
    {z : ℂ} (hz : z ∈ Hp u) : ∀ x ∈ Hp u, ∀ y ∈ Hp v,
      bi m n (fun i j => p i j + z * p (i+1) j) x y ≠ 0 := by
  intro x hx y hy
  have := polar_ne (p := fun i => pol n (p i) y) (fun x hx => h x hx y hy) hx hz
  unfold bi; simpa only [pol_add, pol_smul] using this

lemma bi_polar_right {u v : ℂ} {m n p} (h : ∀ x ∈ Hp u, ∀ y ∈ Hp v, bi m (n+1) p x y ≠ 0)
    {z : ℂ} (hz : z ∈ Hp v) : ∀ x ∈ Hp u, ∀ y ∈ Hp v,
      bi m n (fun i j => p i j + z * p i (j+1)) x y ≠ 0 := by
  intro x hx y hy
  rw [bi_swap]
  exact bi_polar_left (p := fun j i => p i j) (fun y hy x hx => by
    rw [bi_swap]; exact h x hx y hy) hz y hy x hx

/-! ### Edge kernel -/
section ker
variable {A : Type*} [CommRing A]

/-- coefficient of `u^k v^l` in `(a (1+uv) + b (u+v))^q`. -/
def ker (a b : A) : ℕ → ℕ → ℕ → A
  | 0, k, l => if k = 0 ∧ l = 0 then 1 else 0
  | q+1, k, l => a * (ker a b q k l + if 1 ≤ k ∧ 1 ≤ l then ker a b q (k-1) (l-1) else 0)
      + b * ((if 1 ≤ k then ker a b q (k-1) l else 0) + if 1 ≤ l then ker a b q k (l-1) else 0)

lemma ker_zero_of_lt (a b : A) : ∀ q k l, (q < k ∨ q < l) → ker a b q k l = 0
  | 0, k, l, h => by simp [ker]; omega
  | q+1, k, l, h => by
    have ih := ker_zero_of_lt a b q
    rw [ker, ih k l (by omega)]
    split_ifs <;> (try rw [ih (k-1) (l-1) (by omega)]) <;> (try rw [ih (k-1) l (by omega)]) <;>
      (try rw [ih k (l-1) (by omega)]) <;> simp

/-- the kernel as a functional -/
def Kf (a b : A) (q : ℕ) (p : ℕ → ℕ → A) : A :=
  ∑ k ∈ range (q+1), ∑ l ∈ range (q+1), ker a b q k l * p k l

lemma Kf_succ (a b : A) (q p) : Kf a b (q+1) p =
    Kf a b q (fun k l => a * (p k l + p (k+1) (l+1)) + b * (p (k+1) l + p k (l+1))) := by
  have e1 : ∀ g : ℕ → ℕ → A, (∀ k l, (q < k ∨ q < l) → g k l = 0) → ∀ p : ℕ → ℕ → A,
      ∑ k ∈ range (q+2), ∑ l ∈ range (q+2), g k l * p k l
        = ∑ k ∈ range (q+1), ∑ l ∈ range (q+1), g k l * p k l := by
    intro g hg p
    rw [sum_range_succ]
    have : ∑ l ∈ range (q+2), g (q+1) l * p (q+1) l = 0 :=
      sum_eq_zero fun l _ => by rw [hg _ _ (Or.inl (by omega)), zero_mul]
    rw [this, add_zero]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_range_succ, hg k (q+1) (Or.inr (by omega)), zero_mul, add_zero]
  have hz := ker_zero_of_lt a b q
  set g := ker a b q
  have hs1 : ∀ k l, (q < k ∨ q < l) → g k l = 0 := hz
  have shift : ∀ f : ℕ → A, ∀ p : ℕ → A, (∀ k, q < k → f k = 0) →
      ∑ k ∈ range (q+2), (if 1 ≤ k then f (k-1) else 0) * p k
        = ∑ k ∈ range (q+1), f k * p (k+1) := by
    intro f p _
    rw [sum_range_succ']; simp
  have cut : ∀ f : ℕ → A, ∀ p : ℕ → A, (∀ k, q < k → f k = 0) →
      ∑ k ∈ range (q+2), f k * p k = ∑ k ∈ range (q+1), f k * p k := by
    intro f p h; rw [sum_range_succ, h _ (by omega)]; simp
  have t1 := e1 g hs1 p
  have t2 : ∑ k ∈ range (q+2), ∑ l ∈ range (q+2),
      (if 1 ≤ k ∧ 1 ≤ l then g (k-1) (l-1) else 0) * p k l
      = ∑ k ∈ range (q+1), ∑ l ∈ range (q+1), g k l * p (k+1) (l+1) := by
    rw [sum_range_succ']
    have : ∑ l ∈ range (q+2), (if 1 ≤ 0 ∧ 1 ≤ l then g (0-1) (l-1) else 0) * p 0 l = 0 :=
      sum_eq_zero fun l _ => by simp
    rw [this, add_zero]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_range_succ']; simp
  have t3 : ∑ k ∈ range (q+2), ∑ l ∈ range (q+2),
      (if 1 ≤ k then g (k-1) l else 0) * p k l
      = ∑ k ∈ range (q+1), ∑ l ∈ range (q+1), g k l * p (k+1) l := by
    rw [sum_range_succ']
    simp only [nonpos_iff_eq_zero, one_ne_zero, ↓reduceIte, zero_mul, sum_const_zero, add_zero]
    refine sum_congr rfl fun k _ => ?_
    simpa using cut (g k) (p (k+1)) fun l h => hs1 k l (Or.inr h)
  have t4 : ∑ k ∈ range (q+2), ∑ l ∈ range (q+2),
      (if 1 ≤ l then g k (l-1) else 0) * p k l
      = ∑ k ∈ range (q+1), ∑ l ∈ range (q+1), g k l * p k (l+1) := by
    have : ∀ k ∈ range (q+2), ∑ l ∈ range (q+2), (if 1 ≤ l then g k (l-1) else 0) * p k l
        = ∑ l ∈ range (q+1), g k l * p k (l+1) := fun k _ =>
      shift (g k) (p k) fun l h => hs1 k l (Or.inr h)
    rw [sum_congr rfl this, sum_range_succ]
    have : ∑ l ∈ range (q+1), g (q+1) l * p (q+1) (l+1) = 0 :=
      sum_eq_zero fun l _ => by rw [hs1 _ _ (Or.inl (by omega)), zero_mul]
    rw [this, add_zero]
  calc Kf a b (q+1) p
      = a * (∑ k ∈ range (q+2), ∑ l ∈ range (q+2), g k l * p k l
          + ∑ k ∈ range (q+2), ∑ l ∈ range (q+2),
            (if 1 ≤ k ∧ 1 ≤ l then g (k-1) (l-1) else 0) * p k l)
        + b * (∑ k ∈ range (q+2), ∑ l ∈ range (q+2), (if 1 ≤ k then g (k-1) l else 0) * p k l
          + ∑ k ∈ range (q+2), ∑ l ∈ range (q+2), (if 1 ≤ l then g k (l-1) else 0) * p k l) := by
        unfold Kf
        simp only [← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
        rw [ker]; ring
    _ = _ := by
        rw [t1, t2, t3, t4]; unfold Kf
        simp only [← sum_add_distrib, mul_sum]
        exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring

lemma Kf_zero (a b : A) (p) : Kf a b 0 p = p 0 0 := by simp [Kf, ker]

lemma map_ker {B : Type*} [CommRing B] (φ : A →+* B) (a b : A) :
    ∀ q k l, φ (ker a b q k l) = ker (φ a) (φ b) q k l
  | 0, k, l => by simp only [ker]; split_ifs <;> simp
  | q+1, k, l => by
    simp only [ker, map_add, map_mul, ← map_ker φ a b q]
    split_ifs <;> simp

end ker

lemma Hp_nonempty {u : ℂ} (hu : u ≠ 0) : (Hp u).Nonempty := by
  refine ⟨u, ?_⟩
  change 0 < Complex.re _
  rw [mul_comm, Complex.mul_conj]; simpa using Complex.normSq_pos.mpr hu

/-- Contracting one edge preserves non vanishing. -/
lemma edge_ne {α β u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (hp : Port α β (Hp u) (Hp v)) :
    ∀ (q : ℕ) (p : ℕ → ℕ → ℂ), (∀ x ∈ Hp u, ∀ y ∈ Hp v, bi q q p x y ≠ 0) → Kf α β q p ≠ 0
  | 0, p, h => by
    obtain ⟨x, hx⟩ := Hp_nonempty hu
    obtain ⟨y, hy⟩ := Hp_nonempty hv
    have := h x hx y hy
    rw [Kf_zero]; simpa [bi, pol] using this
  | q+1, p, h => by
    rw [Kf_succ]
    refine edge_ne hu hv hp q _ fun x hx y hy => ?_
    have h2 := hp (bi q q p x y) (bi q q (fun i j => p (i+1) j) x y)
      (bi q q (fun i j => p i (j+1)) x y) (bi q q (fun i j => p (i+1) (j+1)) x y) (by
        intro z hz w hw
        have := bi_polar_right (bi_polar_left h hz) hw x hx y hy
        intro h0
        apply this
        rw [← h0]
        simp only [mul_add, ← mul_assoc, bi_add, bi_smul, ← add_assoc]
        ring)
    simp only [bi_add, bi_smul]
    exact h2

/-! ### Minors -/

lemma pos_mem_Hp {u : ℂ} (hu : 0 < u.re) {e : ℝ} (he : 0 < e) : (e : ℂ) ∈ Hp u := by
  change 0 < Complex.re _
  rw [Complex.re_mul_ofReal]; simpa using mul_pos hu he

/-- real arrays nonvanishing in all frames -/
def Fr (m n : ℕ) (p : ℕ → ℕ → ℝ) : Prop :=
  ∀ u : ℂ, 0 < u.re → ∀ x ∈ Hp u, ∀ y ∈ Hp (starRingEnd ℂ u),
    bi m n (fun i j => (p i j : ℂ)) x y ≠ 0

lemma Fr.swap {m n p} (h : Fr m n p) : Fr n m (fun j i => p i j) := by
  intro u hu y hy x hx
  rw [bi_swap]
  exact h (starRingEnd ℂ u) (by simpa) x hx y (by simpa using hy)

lemma Fr.left {m n p} (h : Fr (m+1) n p) {e : ℝ} (he : 0 < e) :
    Fr m n (fun i j => p i j + e * p (i+1) j) := by
  intro u hu x hx y hy
  have := bi_polar_left (h u hu) (pos_mem_Hp hu he) x hx y hy
  simpa using this

lemma Fr.smul {m n p} (h : Fr m n p) {c : ℝ} (hc : c ≠ 0) : Fr m n (fun i j => c * p i j) := by
  intro u hu x hx y hy
  push_cast
  rw [bi_smul]
  exact mul_ne_zero (by exact_mod_cast hc) (h u hu x hx y hy)

lemma Fr.left' {m n p} (h : Fr (m+1) n p) {e : ℝ} (he : 0 < e) :
    Fr m n (fun i j => p (i+1) j + e * p i j) := by
  have := (h.left (inv_pos.mpr he)).smul he.ne'
  convert this using 3
  field_simp; ring

lemma minor_base {p} (h : Fr 1 1 p) : p 1 0 * p 0 1 ≤ p 0 0 * p 1 1 := by
  by_contra hc
  push Not at hc
  set a := p 0 0
  set b := p 1 0
  set c := p 0 1
  set d := p 1 1
  have hcd : 0 < c^2 + d^2 := by
    by_contra h0
    have h1 : c = 0 := by nlinarith [sq_nonneg c, sq_nonneg d]
    have h2 : d = 0 := by nlinarith [sq_nonneg c, sq_nonneg d]
    simp [h1, h2] at hc
  have hne : (c:ℂ) + d * Complex.I ≠ 0 := by
    intro h0
    have h1 := congrArg Complex.re h0
    have h2 := congrArg Complex.im h0
    simp at h1 h2
    simp [h1, h2] at hcd
  set y : ℂ := -(a + b * Complex.I) / (c + d * Complex.I)
  have hyim : y.im < 0 := by
    have : y.im = (a*d - b*c)/(c^2+d^2) := by
      simp only [y, Complex.div_im, Complex.normSq_apply]
      simp; field_simp; ring
    rw [this]; exact div_neg_of_neg_of_pos (by linarith) hcd
  -- choose frame
  obtain ⟨e, he, hey⟩ : ∃ e : ℝ, 0 < e ∧ 0 < e * y.re - y.im := by
    refine ⟨-y.im / (2*(|y.re|+1)), by have := abs_nonneg y.re; apply div_pos <;> linarith, ?_⟩
    have h1 : 0 < 2*(|y.re|+1) := by have := abs_nonneg y.re; linarith
    have h2 : -|y.re| ≤ y.re := neg_abs_le _
    have : -y.im / (2*(|y.re|+1)) * y.re - y.im = -y.im * (2*(|y.re|+1) + y.re)/(2*(|y.re|+1)) := by
      field_simp; ring
    rw [this]
    apply div_pos (mul_pos (by linarith) (by have := abs_nonneg y.re; linarith)) h1
  refine h ⟨e, 1⟩ he Complex.I ?_ y ?_ ?_
  · change 0 < Complex.re _; simp
  · change 0 < Complex.re _; simpa using hey
  · simp only [bi, pol, sum_range_succ, range_zero, sum_empty]
    have : y * (c + d * Complex.I) = -(a + b * Complex.I) := div_mul_cancel₀ _ hne
    simp
    change (a:ℂ) + c * y + (b + d*y) * Complex.I = 0
    linear_combination this

/-- limit in a quadratic -/
lemma lim_nonneg {A B C : ℝ} (h : ∀ e : ℝ, 0 < e → 0 ≤ A + B * e + C * e^2) : 0 ≤ A := by
  have h1 : Filter.Tendsto (fun e : ℝ => A + B * e + C * e^2) (nhdsWithin 0 (Set.Ioi 0)) (nhds A) := by
    have : Continuous (fun e : ℝ => A + B * e + C * e^2) := by fun_prop
    have := this.tendsto 0
    simp at this
    exact this.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with e he using h e he

lemma minor_left : ∀ (m : ℕ) (p : ℕ → ℕ → ℝ), Fr (m+1) 1 p → ∀ i ≤ m,
    p (i+1) 0 * p i 1 ≤ p i 0 * p (i+1) 1
  | 0, p, h, i, hi => by obtain rfl : i = 0 := by omega
                         exact minor_base h
  | m+1, p, h, i, hi => by
    rcases Nat.lt_or_ge i (m+1) with h1 | h1
    · have : ∀ e : ℝ, 0 < e → _ := fun e he => sub_nonneg.mpr
        (minor_left m _ (h.left he) i (by omega))
      refine sub_nonneg.mp (lim_nonneg (A := p i 0 * p (i+1) 1 - p (i+1) 0 * p i 1)
        (B := p i 0 * p (i+2) 1 + p (i+1) 0 * p (i+1) 1 - p (i+2) 0 * p i 1 - p (i+1) 0 * p (i+1) 1)
        (C := p (i+1) 0 * p (i+2) 1 - p (i+2) 0 * p (i+1) 1) fun e he => ?_)
      have := this e he
      simp only [add_assoc, Nat.reduceAdd] at this ⊢
      linarith
    · obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
      have : ∀ e : ℝ, 0 < e → _ := fun e he => sub_nonneg.mpr
        (minor_left m _ (h.left' he) j (by omega))
      refine sub_nonneg.mp (lim_nonneg (A := p (j+1) 0 * p (j+2) 1 - p (j+2) 0 * p (j+1) 1)
        (B := p (j+1) 0 * p (j+1) 1 + p j 0 * p (j+2) 1 - p (j+2) 0 * p j 1 - p (j+1) 0 * p (j+1) 1)
        (C := p j 0 * p (j+1) 1 - p (j+1) 0 * p j 1) fun e he => ?_)
      have := this e he
      simp only [add_assoc, Nat.reduceAdd] at this ⊢
      linarith

lemma minor_adj : ∀ (n m : ℕ) (p : ℕ → ℕ → ℝ), Fr (m+1) (n+1) p → ∀ i ≤ m, ∀ j ≤ n,
    p (i+1) j * p i (j+1) ≤ p i j * p (i+1) (j+1)
  | 0, m, p, h, i, hi, j, hj => by obtain rfl : j = 0 := by omega
                                   exact minor_left m p h i hi
  | n+1, m, p, h, i, hi, j, hj => by
    rcases Nat.lt_or_ge j (n+1) with h1 | h1
    · have : ∀ e : ℝ, 0 < e → _ := fun e he => sub_nonneg.mpr
        (minor_adj n m _ (h.swap.left he).swap i hi j (by omega))
      refine sub_nonneg.mp (lim_nonneg (A := p i j * p (i+1) (j+1) - p (i+1) j * p i (j+1))
        (B := p i j * p (i+1) (j+2) + p i (j+1) * p (i+1) (j+1) - p (i+1) j * p i (j+2)
          - p (i+1) (j+1) * p i (j+1))
        (C := p i (j+1) * p (i+1) (j+2) - p (i+1) (j+1) * p i (j+2)) fun e he => ?_)
      have := this e he
      simp only [add_assoc, Nat.reduceAdd] at this ⊢
      linarith
    · obtain ⟨k, rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
      have : ∀ e : ℝ, 0 < e → _ := fun e he => sub_nonneg.mpr
        (minor_adj n m _ (h.swap.left' he).swap i hi k (by omega))
      refine sub_nonneg.mp (lim_nonneg
        (A := p i (k+1) * p (i+1) (k+2) - p (i+1) (k+1) * p i (k+2))
        (B := p i (k+1) * p (i+1) (k+1) + p i k * p (i+1) (k+2) - p (i+1) (k+1) * p i (k+1)
          - p (i+1) k * p i (k+2))
        (C := p i k * p (i+1) (k+1) - p (i+1) k * p i (k+1)) fun e he => ?_)
      have := this e he
      simp only [add_assoc, Nat.reduceAdd] at this ⊢
      linarith

/-- total positivity of order two on `[0,q]²` -/
def TP2 (q : ℕ) (p : ℕ → ℕ → ℝ) : Prop :=
  ∀ i i' j j', i ≤ i' → i' ≤ q → j ≤ j' → j' ≤ q → p i' j * p i j' ≤ p i j * p i' j'

lemma tp2_of_adj {q : ℕ} {p : ℕ → ℕ → ℝ} (hpos : ∀ i ≤ q, ∀ j ≤ q, 0 < p i j)
    (h : ∀ i j, i + 1 ≤ q → j + 1 ≤ q → p (i+1) j * p i (j+1) ≤ p i j * p (i+1) (j+1)) :
    TP2 q p := by
  have h1 : ∀ i j j', i + 1 ≤ q → j ≤ j' → j' ≤ q → p (i+1) j * p i j' ≤ p i j * p (i+1) j' := by
    intro i j j' hi hj
    induction j', hj using Nat.le_induction with
    | base => intro _; rw [mul_comm]
    | succ k hk ih =>
      intro hq
      have a1 := ih (by omega)
      have a2 := h i k hi hq
      have p1 := hpos i (by omega) k (by omega)
      have p2 := hpos (i+1) (by omega) k (by omega)
      have p3 := hpos i (by omega) (k+1) (by omega)
      have p4 := hpos (i+1) (by omega) (k+1) (by omega)
      have p5 := hpos i (by omega) j (by omega)
      have p6 := hpos (i+1) (by omega) j (by omega)
      have : (p (i+1) j * p i (k+1)) * (p i k * p (i+1) k) ≤ (p i j * p (i+1) (k+1)) * (p i k * p (i+1) k) := by
        calc _ = (p (i+1) j * p i k) * (p (i+1) k * p i (k+1)) := by ring
          _ ≤ (p i j * p (i+1) k) * (p i k * p (i+1) (k+1)) := by gcongr
          _ = _ := by ring
      exact le_of_mul_le_mul_right this (by positivity)
  intro i i' j j' hi hi' hj hj'
  induction i', hi using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have a1 := ih (by omega)
    have a2 := h1 k j j' hi' hj hj'
    have p1 := hpos k (by omega) j (by omega)
    have p2 := hpos k (by omega) j' (by omega)
    have p3 := hpos i (by omega) j (by omega)
    have p4 := hpos i (by omega) j' (by omega)
    have p5 := hpos (k+1) (by omega) j (by omega)
    have p6 := hpos (k+1) (by omega) j' (by omega)
    have : (p (k+1) j * p i j') * (p k j * p k j') ≤ (p i j * p (k+1) j') * (p k j * p k j') := by
      calc _ = (p k j * p i j') * (p (k+1) j * p k j') := by ring
        _ ≤ (p i j * p k j') * (p k j * p (k+1) j') := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right this (by positivity)

lemma Fr.tp2 {q : ℕ} {p : ℕ → ℕ → ℝ} (hpos : ∀ i ≤ q, ∀ j ≤ q, 0 < p i j) (h : Fr q q p) :
    TP2 q p := by
  refine tp2_of_adj hpos fun i j hi hj => ?_
  obtain ⟨m, rfl⟩ : ∃ m, q = m+1 := ⟨q-1, by omega⟩
  exact minor_adj m m p h i (by omega) j (by omega)

/-! ### The kernel itself -/

lemma ker_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ∀ q k l, k ≤ q → l ≤ q → 0 < ker a b q k l := by
  have nn : ∀ q k l, 0 ≤ ker a b q k l := by
    intro q
    induction q with
    | zero => intro k l; simp only [ker]; split_ifs <;> norm_num
    | succ q ih =>
      intro k l; simp only [ker]
      have := ih k l; have := ih (k-1) (l-1); have := ih (k-1) l; have := ih k (l-1)
      split_ifs <;> positivity
  intro q
  induction q with
  | zero =>
    intro k l hk hl
    obtain rfl : k = 0 := by omega
    obtain rfl : l = 0 := by omega
    simp [ker]
  | succ q ih =>
    intro k l hk hl
    simp only [ker]
    have n1 := nn q k l; have n2 := nn q (k-1) (l-1); have n3 := nn q (k-1) l; have n4 := nn q k (l-1)
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · rcases Nat.eq_zero_or_pos l with rfl | hl'
      · have := ih 0 0 (by omega) (by omega); simp; positivity
      · have := ih 0 (l-1) (by omega) (by omega)
        have h : 1 ≤ l := hl'
        simp [h]; positivity
    · have h : 1 ≤ k := hk'
      rcases Nat.eq_zero_or_pos l with rfl | hl'
      · have := ih (k-1) 0 (by omega) (by omega)
        simp [h]; positivity
      · have h2 : 1 ≤ l := hl'
        have := ih (k-1) (l-1) (by omega) (by omega)
        simp [h, h2]; positivity

lemma ker_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : ∀ q k l, 0 ≤ ker a b q k l := by
  intro q
  induction q with
  | zero => intro k l; simp only [ker]; split_ifs <;> norm_num
  | succ q ih =>
    intro k l; simp only [ker]
    have := ih k l; have := ih (k-1) (l-1); have := ih (k-1) l; have := ih k (l-1)
    split_ifs <;> positivity

lemma Kf_geom {A : Type*} [CommRing A] (a b x y : A) : ∀ (q : ℕ) (c : A),
    Kf a b q (fun k l => c * (x^k * y^l)) = c * (a * (1 + x*y) + b * (x + y))^q
  | 0, c => by simp [Kf_zero]
  | q+1, c => by
    rw [Kf_succ, pow_succ' _ q, ← mul_assoc, ← Kf_geom a b x y q]
    congr 1; funext k l; ring

/-- the normalised kernel is nonvanishing in every frame -/
lemma ker_frame {a b : ℝ} (hb : 0 < b) (hab : b < a) {u x y : ℂ} (hu : 0 < u.re)
    (hx : x ∈ Hp u) (hy : y ∈ Hp (starRingEnd ℂ u)) :
    (a:ℂ) * (1 + x*y) + b * (x + y) ≠ 0 := by
  intro h0
  have hx' : 0 < u.re * x.re + u.im * x.im := by
    have : 0 < Complex.re _ := hx; simpa using this
  have hy' : 0 < u.re * y.re - u.im * y.im := by
    have : 0 < Complex.re _ := hy; simpa using this
  have h1 := congrArg Complex.re h0
  have h2 := congrArg Complex.im h0
  simp at h1 h2
  have ha : 0 < a := hb.trans hab
  -- Re( u y |b + a x|^2 )
  set X := x.re; set Y := x.im; set P := y.re; set Q := y.im; set C := u.re; set S := u.im
  have hD : 0 ≤ (b + a*X)^2 + (a*Y)^2 := by positivity
  have key : (C*P - S*Q) * ((b + a*X)^2 + (a*Y)^2)
      = -((a^2-b^2) * (C*X+S*Y) + C * (a*b*(1+X^2+Y^2) + 2*b^2*X)) := by
    linear_combination (C*(b+a*X) + S*(a*Y)) * h1 + (C*(a*Y) - S*(b+a*X)) * h2
  have h3 : 0 ≤ (C*P - S*Q) * ((b + a*X)^2 + (a*Y)^2) := by positivity
  have h4 : 0 < (a^2-b^2) * (C*X+S*Y) := mul_pos (by nlinarith) hx'
  have h5 : 0 ≤ a*b*(1+X^2+Y^2) + 2*b^2*X := by
    have e1 : 0 ≤ a*b*(1+X)^2 := by positivity
    have e2 : 0 ≤ a*b*(1-X)^2 := by positivity
    have e3 : 0 ≤ a*b*Y^2 := by positivity
    rcases le_total 0 X with h | h
    · nlinarith [mul_nonneg (mul_pos hb hb).le h, mul_nonneg (mul_pos ha hb).le h]
    · nlinarith [mul_nonneg (mul_pos hb (sub_pos.mpr hab)).le (neg_nonneg.mpr h)]
  have h6 : 0 ≤ C * (a*b*(1+X^2+Y^2) + 2*b^2*X) := mul_nonneg hu.le h5
  linarith

/-- The noise kernel is totally positive of order two. -/
lemma ker_tp2 {a b : ℝ} (hb : 0 < b) (hab : b < a) (q : ℕ) : TP2 q (ker a b q) := by
  set p : ℕ → ℕ → ℝ := fun k l => ker a b q k l / (q.choose k * q.choose l)
  have cp : ∀ k ≤ q, (0:ℝ) < q.choose k := fun k hk => by exact_mod_cast Nat.choose_pos hk
  have hfr : Fr q q p := by
    intro u hu x hx y hy
    have : bi q q (fun i j => (p i j : ℂ)) x y = Kf (a:ℂ) b q (fun k l => 1 * (x^k*y^l)) := by
      unfold bi pol Kf
      refine sum_congr rfl fun k hk => ?_
      rw [mul_assoc, mul_comm, mul_assoc, sum_mul]
      refine sum_congr rfl fun l hl => ?_
      have h1 : (q.choose k : ℂ) ≠ 0 := by
        exact_mod_cast (cp k (by have := mem_range.mp hk; omega)).ne'
      have h2 : (q.choose l : ℂ) ≠ 0 := by
        exact_mod_cast (cp l (by have := mem_range.mp hl; omega)).ne'
      have h3 : ((ker a b q k l : ℝ) : ℂ) = ker (a:ℂ) b q k l :=
        map_ker Complex.ofRealHom a b q k l
      simp only [p]; push_cast; rw [h3]; field_simp
    rw [this, Kf_geom, one_mul]
    exact pow_ne_zero _ (ker_frame hb hab hu hx hy)
  have hp : ∀ i ≤ q, ∀ j ≤ q, 0 < p i j := fun i hi j hj =>
    div_pos (ker_pos (hb.trans hab) hb q i j hi hj) (mul_pos (cp i hi) (cp j hj))
  intro i i' j j' hi hi' hj hj'
  have h := hfr.tp2 hp i i' j j' hi hi' hj hj'
  have c1 := cp i (hi.trans hi'); have c2 := cp i' hi'
  have c3 := cp j (hj.trans hj'); have c4 := cp j' hj'
  simp only [p] at h
  rw [div_mul_div_comm, div_mul_div_comm] at h
  have e : (q.choose i' * q.choose j * (q.choose i * q.choose j') : ℝ)
    = q.choose i * q.choose j * (q.choose i' * q.choose j') := by ring
  rw [e] at h
  exact (div_le_div_iff_of_pos_right (by positivity)).mp h

/-- the diagonal lower bound -/
lemma ker_diag {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : ∀ q k, a^q * q.choose k ≤ ker a b q k k := by
  intro q
  induction q with
  | zero => intro k; cases k <;> simp [ker]
  | succ q ih =>
    intro k
    simp only [ker]
    have n3 := ker_nonneg ha hb q (k-1) k; have n4 := ker_nonneg ha hb q k (k-1)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have := ih 0; simp at this ⊢; rw [pow_succ']; gcongr
    · obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
      have h1 := ih (j+1); have h2 := ih j
      simp at n3 n4 ⊢
      rw [Nat.choose_succ_succ, pow_succ']; push_cast
      calc _ = a * (a^q * q.choose (j+1) + a^q * q.choose j) := by ring
        _ ≤ a * (ker a b q (j+1) (j+1) + ker a b q j j) := by gcongr
        _ ≤ _ := by have : 0 ≤ b * (ker a b q j (j+1) + ker a b q (j+1) j) := by positivity
                    linarith

lemma ker_one {A : Type*} [CommRing A] : ∀ q k l, ker (1:A) 0 q k l = if k = l then (q.choose k : A) else 0 := by
  intro q
  induction q with
  | zero => intro k l; cases k <;> cases l <;> simp [ker]
  | succ q ih =>
    intro k l
    simp only [ker, ih]
    rcases k with _ | k <;> rcases l with _ | l <;> simp [Nat.choose_succ_succ]
    split_ifs <;> simp [add_comm]

lemma ker_half {A : Type*} [CommRing A] (h : A) : ∀ q k l,
    ker h h q k l = h^q * (q.choose k * q.choose l) := by
  intro q
  induction q with
  | zero => intro k l; cases k <;> cases l <;> simp [ker]
  | succ q ih =>
    intro k l
    simp only [ker, ih]
    rcases k with _ | k <;> rcases l with _ | l <;> simp [Nat.choose_succ_succ] <;> ring

end LiftStep

end PartB

section PartC
open Finset

namespace LiftStep

section Part
variable {F : Type} [Fintype F] [DecidableEq F]

/-- labels -/
def box (q : F → ℕ) : Finset (F → ℕ) := Fintype.piFinset fun f => range (q f + 1)

lemma mem_box {q : F → ℕ} {k : F → ℕ} : k ∈ box q ↔ ∀ f, k f ≤ q f := by
  simp [box, Fintype.mem_piFinset, Nat.lt_succ_iff]

lemma sum4 {M I J K L : Type*} [AddCommMonoid M] (a : Finset I) (b : Finset J) (c : Finset K)
    (d : Finset L) (f : I → J → K → L → M) :
    ∑ i ∈ a, ∑ j ∈ b, ∑ k ∈ c, ∑ l ∈ d, f i j k l = ∑ k ∈ c, ∑ l ∈ d, ∑ i ∈ a, ∑ j ∈ b, f i j k l := by
  have h1 : ∑ i ∈ a, ∑ j ∈ b, ∑ k ∈ c, ∑ l ∈ d, f i j k l
      = ∑ i ∈ a, ∑ k ∈ c, ∑ j ∈ b, ∑ l ∈ d, f i j k l := sum_congr rfl fun i _ => sum_comm
  rw [h1, sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have h2 : ∑ i ∈ a, ∑ j ∈ b, ∑ l ∈ d, f i j k l
      = ∑ i ∈ a, ∑ l ∈ d, ∑ j ∈ b, f i j k l := sum_congr rfl fun i _ => sum_comm
  rw [h2, sum_comm]

/-- tensor contraction -/
def SS (q : F → ℕ) (Φ : (F → ℕ) → (F → ℕ) → ℂ) (ω : F → ℕ → ℕ → ℂ) : ℂ :=
  ∑ k ∈ box q, ∑ l ∈ box q, Φ k l * ∏ f, ω f (k f) (l f)

/-- contraction with one edge cut -/
def Cut (q : F → ℕ) (Φ : (F → ℕ) → (F → ℕ) → ℂ) (ω : F → ℕ → ℕ → ℂ) (g : F) (i j : ℕ) : ℂ :=
  ∑ k ∈ box q, ∑ l ∈ box q,
    if k g = i ∧ l g = j then Φ k l * ∏ f ∈ univ.erase g, ω f (k f) (l f) else 0

lemma SS_cut (q : F → ℕ) (Φ ω) (g : F) :
    SS q Φ ω = ∑ i ∈ range (q g + 1), ∑ j ∈ range (q g + 1), ω g i j * Cut q Φ ω g i j := by
  unfold SS Cut
  simp only [mul_sum]
  rw [sum4]
  refine sum_congr rfl fun k hk => sum_congr rfl fun l hl => ?_
  rw [sum_eq_single (k g), sum_eq_single (l g)]
  · rw [if_pos ⟨rfl, rfl⟩, ← mul_prod_erase univ _ (mem_univ g)]; ring
  · intro j _ hj; rw [if_neg (by rintro ⟨_, h⟩; exact hj h.symm), mul_zero]
  · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_of_le (mem_box.mp hl g))) h
  · intro i _ hi; exact sum_eq_zero fun j _ => by
      rw [if_neg (by rintro ⟨h, _⟩; exact hi h.symm), mul_zero]
  · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_of_le (mem_box.mp hk g))) h

lemma Cut_congr (q : F → ℕ) (Φ) {ω ω' : F → ℕ → ℕ → ℂ} (g : F) (h : ∀ f ≠ g, ω f = ω' f) :
    Cut q Φ ω g = Cut q Φ ω' g := by
  funext i j; unfold Cut
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [prod_congr rfl fun f hf => by rw [h f (ne_of_mem_erase hf)]]

/-- evaluation weights -/
def ev (q : F → ℕ) (x y : F → ℂ) (f : F) (i j : ℕ) : ℂ :=
  ((q f).choose i * x f ^ i) * ((q f).choose j * y f ^ j)

lemma ev_sum (n : ℕ) (a b : ℂ) (p : ℕ → ℕ → ℂ) :
    ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), ((n.choose i * a^i) * (n.choose j * b^j)) * p i j
      = bi n n p a b := by
  unfold bi pol
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, sum_mul]
  exact sum_congr rfl fun j _ => by ring

theorem contract {q : F → ℕ} {Φ : (F → ℕ) → (F → ℕ) → ℂ} {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    {α β : F → ℂ} (hp : ∀ f, Port (α f) (β f) (Hp u) (Hp v))
    (h : ∀ x y : F → ℂ, (∀ f, x f ∈ Hp u) → (∀ f, y f ∈ Hp v) → SS q Φ (ev q x y) ≠ 0)
    (T : Finset F) : ∀ x y : F → ℂ, (∀ f, x f ∈ Hp u) → (∀ f, y f ∈ Hp v) →
      SS q Φ (fun f => if f ∈ T then ker (α f) (β f) (q f) else ev q x y f) ≠ 0 := by
  induction T using Finset.induction_on with
  | empty => simpa using h
  | insert g T hg ih =>
    intro x y hx hy
    set ω := fun f => if f ∈ insert g T then ker (α f) (β f) (q f) else ev q x y f
    rw [SS_cut q Φ _ g]
    have hωg : ω g = ker (α g) (β g) (q g) := by simp [ω]
    rw [hωg]
    refine edge_ne hu hv (hp g) (q g) (Cut q Φ ω g) fun a ha b hb => ?_
    have := ih (Function.update x g a) (Function.update y g b)
      (fun f => by by_cases hf : f = g
                   · subst hf; simpa using ha
                   · simpa [hf] using hx f)
      (fun f => by by_cases hf : f = g
                   · subst hf; simpa using hb
                   · simpa [hf] using hy f)
    rw [SS_cut q Φ _ g] at this
    simp only [hg, ↓reduceIte, ev, Function.update_self] at this
    rw [ev_sum] at this
    rwa [Cut_congr q Φ g (ω' := ω)] at this
    intro f hf
    funext i j
    simp only [ω, mem_insert, hf, false_or]
    split_ifs <;> simp [ev, hf]

/-- normalised row polynomial -/
def rowpol (q : F → ℕ) (R : (F → ℕ) → ℝ) (x : F → ℂ) : ℂ :=
  ∑ k ∈ box q, (R k : ℂ) * ∏ f, ((q f).choose (k f) * x f ^ (k f))

/-- the partition function -/
noncomputable def Z {A : Type*} [CommRing A] [Algebra ℝ A] (q : F → ℕ) (R C : (F → ℕ) → ℝ)
    (π : Equiv.Perm F) (t : F → A) : A :=
  ∑ k ∈ box q, ∑ l ∈ box q, algebraMap ℝ A (R k * C l) *
    ∏ f, ker ((1 + t f) * algebraMap ℝ A (1/2)) ((1 - t f) * algebraMap ℝ A (1/2)) (q f) (k f) (l (π f))

lemma map_Z {A B : Type*} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (φ : A →ₐ[ℝ] B)
    (q : F → ℕ) (R C) (π : Equiv.Perm F) (t : F → A) :
    φ (Z q R C π t) = Z q R C π (fun f => φ (t f)) := by
  unfold Z
  simp only [map_sum, map_mul, map_prod, AlgHom.commutes]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  congr 1
  refine prod_congr rfl fun f _ => ?_
  have := map_ker (φ : A →+* B) ((1 + t f) * algebraMap ℝ A (1/2)) ((1 - t f) * algebraMap ℝ A (1/2))
    (q f) (k f) (l (π f))
  simp only [RingHom.coe_coe, map_mul, map_add, map_sub, map_one, AlgHom.commutes] at this
  exact this

lemma Z_ofReal (q : F → ℕ) (R C) (π : Equiv.Perm F) (t : F → ℝ) :
    ((Z q R C π t : ℝ) : ℂ) = Z q R C π (fun f => (t f : ℂ)) :=
  map_Z (Algebra.ofId ℝ ℂ) q R C π t

/-- reindexing the box by a degree preserving permutation -/
lemma sum_box_comp {M : Type*} [AddCommMonoid M] {q : F → ℕ} {φ : Equiv.Perm F}
    (hφ : ∀ f, q (φ f) = q f) (g : (F → ℕ) → M) :
    ∑ k ∈ box q, g (k ∘ φ) = ∑ k ∈ box q, g k := by
  refine sum_nbij' (fun k => k ∘ φ) (fun k => k ∘ φ.symm) ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [mem_box] at hk ⊢; intro f; simpa [hφ] using hk (φ f)
  · intro k hk; rw [mem_box] at hk ⊢; intro f
    have := hk (φ.symm f); have h2 := hφ (φ.symm f)
    simp at h2 ⊢; omega
  · intro k _; funext f; simp
  · intro k _; funext f; simp
  · intro k _; rfl

lemma symm_q {q : F → ℕ} {φ : Equiv.Perm F} (hφ : ∀ f, q (φ f) = q f) (f) : q (φ.symm f) = q f := by
  have := hφ (φ.symm f); simpa using this.symm

/-- gauge transformations -/
lemma Z_gauge {A : Type*} [CommRing A] [Algebra ℝ A] {q : F → ℕ} {R C : (F → ℕ) → ℝ}
    {φ ψ : Equiv.Perm F} (hφ : ∀ f, q (φ f) = q f) (hψ : ∀ f, q (ψ f) = q f)
    (hR : ∀ k, R (k ∘ φ) = R k) (hC : ∀ k, C (k ∘ ψ) = C k)
    (π : Equiv.Perm F) (t : F → A) :
    Z q R C (ψ * π * φ⁻¹) (fun f => t (φ⁻¹ f)) = Z q R C π t := by
  symm
  unfold Z
  rw [← sum_box_comp hφ]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_box_comp hψ]
  refine sum_congr rfl fun l _ => ?_
  rw [hR, hC]
  congr 1
  rw [← Equiv.prod_comp φ⁻¹]
  refine prod_congr rfl fun f _ => ?_
  have : q (φ⁻¹ f) = q f := symm_q hφ f
  have e1 : (k ∘ φ) (φ⁻¹ f) = k f := by simp
  rw [this, e1]; rfl

/-- complex tensor form -/
lemma Z_eq_SS {q : F → ℕ} (R C) {π : Equiv.Perm F} (hπ : ∀ f, q (π f) = q f) (t : F → ℂ) :
    Z q R C π t = SS q (fun k l => ((R k * C (l ∘ π.symm) : ℝ) : ℂ))
      (fun f => ker ((1 + t f)/2) ((1 - t f)/2) (q f)) := by
  unfold Z SS
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_box_comp (symm_q hπ)]
  refine sum_congr rfl fun l _ => ?_
  simp [div_eq_mul_inv]

lemma rowpol_comp {q : F → ℕ} (C) {π : Equiv.Perm F} (hπ : ∀ f, q (π f) = q f) (y : F → ℂ) :
    rowpol q (fun l => C (l ∘ π.symm)) y = rowpol q C (y ∘ π.symm) := by
  unfold rowpol
  rw [← sum_box_comp hπ]
  refine sum_congr rfl fun l _ => ?_
  have : (l ∘ π) ∘ π.symm = l := by funext f; simp
  change (C ((l ∘ π) ∘ π.symm) : ℂ) * _ = _
  rw [this]
  congr 1
  rw [← Equiv.prod_comp π.symm]
  exact prod_congr rfl fun f _ => by simp [symm_q hπ]

lemma SS_ev (q : F → ℕ) (R C : (F → ℕ) → ℝ) (x y : F → ℂ) :
    SS q (fun k l => ((R k * C l : ℝ) : ℂ)) (ev q x y) = rowpol q R x * rowpol q C y := by
  unfold SS rowpol
  rw [sum_mul_sum]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  simp only [ev, prod_mul_distrib]; push_cast; ring

/-- nonvanishing data for the vertex polynomials -/
def NV (q : F → ℕ) (R : (F → ℕ) → ℝ) : Prop :=
  ∀ u : ℂ, 0 < u.re → ∀ x : F → ℂ, (∀ f, x f ∈ Hp u) → rowpol q R x ≠ 0

lemma base_ne {q : F → ℕ} {R C} {π : Equiv.Perm F} (hπ : ∀ f, q (π f) = q f)
    (hR : NV q R) (hC : NV q C) {u : ℂ} (hu : 0 < u.re) (x y : F → ℂ)
    (hx : ∀ f, x f ∈ Hp u) (hy : ∀ f, y f ∈ Hp (starRingEnd ℂ u)) :
    SS q (fun k l => ((R k * C (l ∘ π.symm) : ℝ) : ℂ)) (ev q x y) ≠ 0 := by
  rw [SS_ev q R (fun l => C (l ∘ π.symm)), rowpol_comp C hπ]
  exact mul_ne_zero (hR u hu x hx) (hC _ (by simpa) _ fun f => hy _)

/-- **Zero freeness.** -/
theorem Z_ne {q : F → ℕ} {R C} {π : Equiv.Perm F} (hπ : ∀ f, q (π f) = q f)
    (hR : NV q R) (hC : NV q C) {t : F → ℂ} (ht : ∀ f, ‖t f‖ < 1) : Z q R C π t ≠ 0 := by
  rw [Z_eq_SS R C hπ]
  have h1 : (1:ℂ) ∈ Hp 1 := by change 0 < Complex.re _; simp
  have := contract (q := q) (Φ := fun k l => ((R k * C (l ∘ π.symm) : ℝ) : ℂ)) (u := 1) (v := 1)
    one_ne_zero one_ne_zero (α := fun f => (1+t f)/2) (β := fun f => (1-t f)/2)
    (fun f => port_disk (ht f)) (fun x y hx hy => base_ne hπ hR hC (u := 1) (by simp) x y hx
      (by simpa using hy)) univ (fun _ => 1) (fun _ => 1) (fun _ => h1) (fun _ => h1)
  simpa using this

/-- real cut array -/
def CutR (q : F → ℕ) (Φ : (F → ℕ) → (F → ℕ) → ℝ) (ω : F → ℕ → ℕ → ℝ) (g : F) (i j : ℕ) : ℝ :=
  ∑ k ∈ box q, ∑ l ∈ box q,
    if k g = i ∧ l g = j then Φ k l * ∏ f ∈ univ.erase g, ω f (k f) (l f) else 0

theorem cut_frame {q : F → ℕ} {R C} {π : Equiv.Perm F} (hπ : ∀ f, q (π f) = q f)
    (hR : NV q R) (hC : NV q C) {a b : ℝ} (hb : 0 < b) (hab : b < a) (g : F) :
    Fr (q g) (q g) (CutR q (fun k l => R k * C (l ∘ π.symm)) (fun f => ker a b (q f)) g) := by
  intro u hu x hx y hy
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have := contract (q := q) (Φ := fun k l => ((R k * C (l ∘ π.symm) : ℝ) : ℂ)) (u := u)
    (v := starRingEnd ℂ u) hu0 (by simpa using hu0) (α := fun _ => (a:ℂ)) (β := fun _ => (b:ℂ))
    (fun f => port_real hb hab.le hu) (fun x y hx hy => base_ne hπ hR hC hu x y hx hy)
    (univ.erase g) (fun _ => x) (fun _ => y) (fun _ => hx) (fun _ => hy)
  rw [SS_cut q _ _ g] at this
  simp only [mem_erase, ne_eq, not_true_eq_false, mem_univ, and_true, ↓reduceIte, ev] at this
  rw [ev_sum] at this
  convert this using 2
  funext i j
  unfold CutR Cut
  push_cast
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  split_ifs with h
  · rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_prod]
    congr 1
    refine Finset.prod_congr rfl fun f hf => ?_
    rw [if_pos (ne_of_mem_erase hf)]
    exact map_ker Complex.ofRealHom a b _ _ _
  · rfl

end Part
end LiftStep

end PartC

section PartD
open Finset

namespace LiftStep

section Part
variable {F : Type} [Fintype F] [DecidableEq F]

/-! ### Dependence on one variable -/

open Polynomial in
lemma ker_natDegree {a b : ℂ[X]} (ha : a.natDegree ≤ 1) (hb : b.natDegree ≤ 1) :
    ∀ q k l, (ker a b q k l).natDegree ≤ q := by
  intro q
  induction q with
  | zero => intro k l; simp only [ker]; split_ifs <;> simp
  | succ q ih =>
    intro k l
    simp only [ker]
    have z : ((0:ℂ[X])).natDegree ≤ q := by simp
    have h1 : (ker a b q k l + if 1 ≤ k ∧ 1 ≤ l then ker a b q (k-1) (l-1) else 0).natDegree ≤ q :=
      natDegree_add_le_of_degree_le (ih _ _) (by split_ifs; exacts [ih _ _, z])
    have h2 : ((if 1 ≤ k then ker a b q (k-1) l else 0)
        + if 1 ≤ l then ker a b q k (l-1) else 0).natDegree ≤ q :=
      natDegree_add_le_of_degree_le (by split_ifs; exacts [ih _ _, z]) (by split_ifs; exacts [ih _ _, z])
    refine natDegree_add_le_of_degree_le ?_ ?_
    · exact (natDegree_mul_le_of_le ha h1).trans (by omega)
    · exact (natDegree_mul_le_of_le hb h2).trans (by omega)

open Polynomial in
/-- `Z` as a polynomial in the variable `g` -/
noncomputable def Zp (q : F → ℕ) (R C : (F → ℕ) → ℝ) (π : Equiv.Perm F) (t : F → ℂ) (g : F) : ℂ[X] :=
  Z q R C π (Function.update (fun f => Polynomial.C (t f)) g X)

open Polynomial in
lemma Zp_eval (q : F → ℕ) (R C) (π : Equiv.Perm F) (t : F → ℂ) (g : F) (w : ℂ) :
    (Zp q R C π t g).eval w = Z q R C π (Function.update t g w) := by
  have := map_Z ((Polynomial.aeval w : ℂ[X] →ₐ[ℂ] ℂ).restrictScalars ℝ) q R C π
    (Function.update (fun f => Polynomial.C (t f)) g X)
  simp only [AlgHom.restrictScalars_apply, Polynomial.coe_aeval_eq_eval] at this
  unfold Zp
  rw [this]
  congr 1
  funext f
  by_cases h : f = g
  · subst h; simp
  · simp [h]

open Polynomial in
lemma Zp_deg (q : F → ℕ) (R C) (π : Equiv.Perm F) (t : F → ℂ) (g : F) :
    (Zp q R C π t g).natDegree ≤ q g := by
  unfold Zp Z
  refine natDegree_sum_le_of_forall_le _ _ fun k _ => natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
  have hc : ∀ r : ℝ, (algebraMap ℝ ℂ[X] r).natDegree = 0 := fun r => by
    rw [IsScalarTower.algebraMap_apply ℝ ℂ ℂ[X]]; exact natDegree_C _
  refine (natDegree_mul_le_of_le (hc _).le (natDegree_prod_le _ _)).trans ?_
  rw [zero_add, ← add_sum_erase _ _ (mem_univ g)]
  have h0 : ∑ f ∈ univ.erase g, (ker
      ((1 + Function.update (fun f => Polynomial.C (t f)) g X f) * algebraMap ℝ ℂ[X] (1/2))
      ((1 - Function.update (fun f => Polynomial.C (t f)) g X f) * algebraMap ℝ ℂ[X] (1/2))
        (q f) (k f) (l (π f))).natDegree = 0 := by
    refine sum_eq_zero fun f hf => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hf), IsScalarTower.algebraMap_apply ℝ ℂ ℂ[X]]
    have e1 : (1 + Polynomial.C (t f)) * algebraMap ℂ ℂ[X] (algebraMap ℝ ℂ (1/2))
        = (Polynomial.C : ℂ →+* ℂ[X]) ((1 + t f) * algebraMap ℝ ℂ (1/2)) := by simp
    have e2 : (1 - Polynomial.C (t f)) * algebraMap ℂ ℂ[X] (algebraMap ℝ ℂ (1/2))
        = (Polynomial.C : ℂ →+* ℂ[X]) ((1 - t f) * algebraMap ℝ ℂ (1/2)) := by simp
    rw [e1, e2, ← map_ker]; exact natDegree_C _
  rw [h0, add_zero, Function.update_self]
  refine ker_natDegree ?_ ?_ _ _ _
  · refine (natDegree_mul_le_of_le (n := 0) (m := 1) ?_ (hc _).le)
    exact natDegree_add_le_of_degree_le (by simp) natDegree_X_le
  · refine (natDegree_mul_le_of_le (n := 0) (m := 1) ?_ (hc _).le)
    exact natDegree_sub_le_of_le natDegree_one.le natDegree_X_le

open Polynomial in
/-- Growth of a zero free polynomial in the unit disk. -/
lemma disk_bounds {P : ℂ[X]} {d : ℕ} (hd : P.natDegree ≤ d) (h : ∀ z : ℂ, ‖z‖ < 1 → P.eval z ≠ 0)
    {z : ℂ} (hz : ‖z‖ < 1) :
    ‖P.eval z‖ ≤ 2^d * ‖P.eval 0‖ ∧ (1 - ‖z‖)^d * ‖P.eval 0‖ ≤ ‖P.eval z‖ := by
  have hP : P ≠ 0 := by rintro rfl; exact h 0 (by simp) (by simp)
  have hsp := (IsAlgClosed.splits P).eq_prod_roots
  have ev : ∀ w, ‖P.eval w‖ = ‖P.leadingCoeff‖ * (P.roots.map fun r => ‖w - r‖).prod := by
    intro w
    conv_lhs => rw [hsp]
    rw [eval_mul, eval_C, norm_mul, eval_multiset_prod, Multiset.map_map]
    congr 1
    have : ∀ m : Multiset ℂ, ‖m.prod‖ = (m.map fun x => ‖x‖).prod := fun m =>
      map_multiset_prod (normHom : ℂ →*₀ ℝ) m
    rw [this, Multiset.map_map]
    simp
  have hr : ∀ r ∈ P.roots, 1 ≤ ‖r‖ := by
    intro r hr
    by_contra hc
    exact h r (not_le.mp hc) ((mem_roots hP).mp hr)
  have hc : Multiset.card P.roots ≤ d := (card_roots' P).trans hd
  have gen : ∀ s : Multiset ℂ, (∀ r ∈ s, 1 ≤ ‖r‖) →
      0 ≤ (s.map fun r => ‖(0:ℂ) - r‖).prod ∧
      (s.map fun r => ‖z - r‖).prod ≤ 2^(Multiset.card s) * (s.map fun r => ‖(0:ℂ) - r‖).prod ∧
      (1-‖z‖)^(Multiset.card s) * (s.map fun r => ‖(0:ℂ) - r‖).prod ≤ (s.map fun r => ‖z - r‖).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
      intro hs
      obtain ⟨h0, h1, h2⟩ := ih fun r hr => hs r (Multiset.mem_cons_of_mem hr)
      have hr := hs r (Multiset.mem_cons_self _ _)
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, zero_sub, norm_neg] at *
      have a1 : ‖z - r‖ ≤ 2 * ‖r‖ := (norm_sub_le _ _).trans (by linarith)
      have a2 : (1-‖z‖) * ‖r‖ ≤ ‖z - r‖ := by
        have := norm_sub_norm_le r z
        rw [norm_sub_rev] at this
        nlinarith [norm_nonneg z]
      have a3 : 0 < 1 - ‖z‖ := by linarith
      have a4 : 0 ≤ (s.map fun r => ‖z - r‖).prod :=
        Multiset.prod_nonneg fun x hx => by
          obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hx; exact norm_nonneg _
      refine ⟨by positivity, ?_, ?_⟩
      · calc _ ≤ (2*‖r‖) * (2^(Multiset.card s) * (s.map fun r => ‖r‖).prod) := by gcongr
          _ = _ := by ring
      · calc _ = ((1-‖z‖) * ‖r‖) * ((1-‖z‖)^(Multiset.card s) * (s.map fun r => ‖r‖).prod) := by ring
          _ ≤ _ := by gcongr
  obtain ⟨h0, h1, h2⟩ := gen P.roots hr
  rw [ev z, ev 0]
  have a3 : 0 < 1 - ‖z‖ := by linarith
  constructor
  · calc _ ≤ ‖P.leadingCoeff‖ * (2^(Multiset.card P.roots) * (P.roots.map fun r => ‖(0:ℂ) - r‖).prod) := by
          gcongr
      _ ≤ ‖P.leadingCoeff‖ * (2^d * (P.roots.map fun r => ‖(0:ℂ) - r‖).prod) := by
          gcongr; norm_num
      _ = _ := by ring
  · calc _ = ‖P.leadingCoeff‖ * ((1-‖z‖)^d * (P.roots.map fun r => ‖(0:ℂ) - r‖).prod) := by ring
      _ ≤ ‖P.leadingCoeff‖ * ((1-‖z‖)^(Multiset.card P.roots) * (P.roots.map fun r => ‖(0:ℂ) - r‖).prod) := by
          gcongr ?_ * (?_ * _)
          exact pow_le_pow_of_le_one a3.le (by linarith [norm_nonneg z]) hc
      _ ≤ _ := by gcongr

/-- switch off the variables in `D` -/
def off (D : Finset F) (t : F → ℂ) : F → ℂ := fun f => if f ∈ D then 0 else t f

theorem off_bounds {q : F → ℕ} {R C} {π : Equiv.Perm F} (hπ : ∀ f, q (π f) = q f)
    (hR : NV q R) (hC : NV q C) {t : F → ℂ} {ρ : ℝ} (hρ : ρ < 1) (ht : ∀ f, ‖t f‖ ≤ ρ) (D : Finset F) :
    ‖Z q R C π t‖ ≤ 2^(∑ f ∈ D, q f) * ‖Z q R C π (off D t)‖ ∧
    (1-ρ)^(∑ f ∈ D, q f) * ‖Z q R C π (off D t)‖ ≤ ‖Z q R C π t‖ := by
  induction D using Finset.induction_on with
  | empty =>
    have : off ∅ t = t := by funext f; simp [off]
    simp [this]
  | insert g D hg ih =>
    set s := off D t
    have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (ht g)
    have hs : ∀ f, ‖s f‖ < 1 := fun f => by
      simp only [s, off]; split_ifs
      · simp
      · exact (ht f).trans_lt hρ
    have e : off (insert g D) t = Function.update s g 0 := by
      funext f
      by_cases hf : f = g
      · subst hf; simp [off]
      · simp [off, s, hf]
    have sg : s g = t g := by simp [s, off, hg]
    have hz : ‖s g‖ < 1 := hs g
    have := disk_bounds (Zp_deg q R C π s g) (fun z hz' => by
      rw [Zp_eval]
      refine Z_ne hπ hR hC fun f => ?_
      by_cases hf : f = g
      · subst hf; simpa using hz'
      · simpa [hf] using hs f) hz
    rw [Zp_eval, Zp_eval, Function.update_eq_self, ← e] at this
    rw [sum_insert hg, pow_add, pow_add]
    have h1ρ : 0 < 1 - ρ := by linarith
    constructor
    · calc _ ≤ _ := ih.1
        _ ≤ 2^(∑ f ∈ D, q f) * (2^(q g) * ‖Z q R C π (off (insert g D) t)‖) := by
            gcongr; exact this.1
        _ = _ := by ring
    · calc _ = (1-ρ)^(∑ f ∈ D, q f) * ((1-ρ)^(q g) * ‖Z q R C π (off (insert g D) t)‖) := by ring
        _ ≤ (1-ρ)^(∑ f ∈ D, q f) * ‖Z q R C π s‖ := by
            gcongr
            refine le_trans ?_ this.2
            gcongr
            rw [sg]; exact ht g
        _ ≤ _ := ih.2

/-! ### Irrelevance of the matching where the noise is total -/

lemma Z_irrel {q : F → ℕ} {R C} {π π' : Equiv.Perm F} (hπ : ∀ f, q (π f) = q f)
    (hπ' : ∀ f, q (π' f) = q f) {t : F → ℂ} (h : ∀ f, t f ≠ 0 → π f = π' f) :
    Z q R C π t = Z q R C π' t := by
  unfold Z
  refine sum_congr rfl fun k _ => sum_congr rfl fun l hl => ?_
  congr 1
  -- divide by the binomials
  have hcl : ∀ f, ((q f).choose (l f) : ℂ) ≠ 0 := fun f => by
    exact_mod_cast (Nat.choose_pos (mem_box.mp hl f)).ne'
  have key : ∀ σ : Equiv.Perm F, (∀ f, q (σ f) = q f) →
      ∏ f, ker ((1 + t f) * algebraMap ℝ ℂ (1/2)) ((1 - t f) * algebraMap ℝ ℂ (1/2)) (q f) (k f) (l (σ f))
      = (∏ f, ((q f).choose (l f) : ℂ)) *
        ∏ f, ker ((1 + t f) * algebraMap ℝ ℂ (1/2)) ((1 - t f) * algebraMap ℝ ℂ (1/2)) (q f) (k f) (l (σ f))
          / ((q f).choose (l (σ f)) : ℂ) := by
    intro σ hσ
    have : ∏ f, ((q f).choose (l f) : ℂ) = ∏ f, ((q f).choose (l (σ f)) : ℂ) := by
      rw [← Equiv.prod_comp σ]; exact prod_congr rfl fun f _ => by rw [hσ]
    rw [this, ← prod_mul_distrib]
    refine prod_congr rfl fun f _ => ?_
    have h0 : ((q f).choose (l (σ f)) : ℂ) ≠ 0 := by have := hcl (σ f); rwa [hσ] at this
    field_simp
  rw [key π hπ, key π' hπ']
  congr 1
  refine prod_congr rfl fun f _ => ?_
  by_cases h0 : t f = 0
  · have a1 : ((q f).choose (l (π f)) : ℂ) ≠ 0 := by have := hcl (π f); rwa [hπ] at this
    have a2 : ((q f).choose (l (π' f)) : ℂ) ≠ 0 := by have := hcl (π' f); rwa [hπ'] at this
    simp only [h0, add_zero, sub_zero, ker_half]
    field_simp
  · rw [h f h0]

end Part

/-! ### Schwarz -/

open Polynomial in
lemma schwarz {P Q : ℂ[X]} {r : ℕ} (hd : X^r ∣ P - Q) {K ρ t : ℝ} (hρ0 : 0 < ρ) (hK : 0 ≤ K)
    (hQ : ∀ z : ℂ, ‖z‖ ≤ ρ → Q.eval z ≠ 0) (hPQ : ∀ z : ℂ, ‖z‖ ≤ ρ → ‖P.eval z‖ ≤ K * ‖Q.eval z‖)
    (ht0 : 0 ≤ t) (ht : t ≤ ρ) :
    ‖P.eval (t:ℂ)‖ ≤ (1 + (K+1) * (t/ρ)^r) * ‖Q.eval (t:ℂ)‖ := by
  obtain ⟨H, hH⟩ := hd
  have hev : ∀ z, P.eval z - Q.eval z = z^r * H.eval z := fun z => by
    have := congrArg (Polynomial.eval z) hH; simpa using this
  have hcl : closure (Metric.ball (0:ℂ) ρ) = Metric.closedBall 0 ρ := closure_ball 0 hρ0.ne'
  have main : ‖H.eval (t:ℂ) / Q.eval (t:ℂ)‖ ≤ (K+1)/ρ^r := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball (0:ℂ) ρ)
      Metric.isBounded_ball (f := fun z => H.eval z / Q.eval z) ?_ ?_ ?_
    · refine DifferentiableOn.diffContOnCl ?_
      rw [hcl]
      exact H.differentiable.differentiableOn.fun_div Q.differentiable.differentiableOn
        fun z hz => hQ z (by simpa using hz)
    · intro z hz
      rw [frontier_ball 0 hρ0.ne'] at hz
      have hz' : ‖z‖ = ρ := by simpa using hz
      have hq := norm_pos_iff.mpr (hQ z hz'.le)
      rw [norm_div, div_le_div_iff₀ hq (by positivity)]
      have h1 : ‖z^r * H.eval z‖ ≤ (K+1) * ‖Q.eval z‖ := by
        rw [← hev]
        calc _ ≤ ‖P.eval z‖ + ‖Q.eval z‖ := norm_sub_le _ _
          _ ≤ K * ‖Q.eval z‖ + ‖Q.eval z‖ := by gcongr; exact hPQ z hz'.le
          _ = _ := by ring
      rw [norm_mul, norm_pow, hz'] at h1
      linarith
    · rw [hcl]; simpa [abs_of_nonneg ht0] using ht
  have hqt : Q.eval (t:ℂ) ≠ 0 := hQ _ (by simpa [abs_of_nonneg ht0] using ht)
  have e : P.eval (t:ℂ) = Q.eval (t:ℂ) * (1 + (t:ℂ)^r * (H.eval (t:ℂ) / Q.eval (t:ℂ))) := by
    field_simp; linear_combination hev (t:ℂ)
  rw [e, norm_mul, mul_comm]
  gcongr
  calc _ ≤ ‖(1:ℂ)‖ + ‖(t:ℂ)^r * (H.eval (t:ℂ) / Q.eval (t:ℂ))‖ := norm_add_le _ _
    _ ≤ 1 + t^r * ((K+1)/ρ^r) := by
        rw [norm_one, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0]
        gcongr
    _ = _ := by rw [div_pow]; ring

/-! ### Order of vanishing from small supports -/

lemma order_of_small {E : Type} [Fintype E] [DecidableEq E] (p : MvPolynomial E ℂ) (r : ℕ)
    (h : ∀ s : E → ℂ, (univ.filter fun e => s e ≠ 0).card < r → MvPolynomial.eval s p = 0) :
    (Polynomial.X : Polynomial ℂ)^r ∣ MvPolynomial.aeval (fun _ => (Polynomial.X : Polynomial ℂ)) p := by
  have hc : ∀ n ∈ p.support, r ≤ n.support.card := by
    intro n hn
    by_contra hlt
    push Not at hlt
    set T := n.support
    set φ : MvPolynomial E ℂ →ₐ[ℂ] MvPolynomial E ℂ :=
      MvPolynomial.aeval (fun e => if e ∈ T then MvPolynomial.X e else 0)
    have h0 : φ p = 0 := by
      apply MvPolynomial.funext
      intro s
      rw [map_zero]
      have : MvPolynomial.eval s (φ p) = MvPolynomial.eval (fun e => if e ∈ T then s e else 0) p := by
        have : (MvPolynomial.aeval s).comp φ = MvPolynomial.aeval (fun e => if e ∈ T then s e else 0) := by
          ext e; simp only [φ, AlgHom.comp_apply, MvPolynomial.aeval_X]; split_ifs <;> simp
        have := DFunLike.congr_fun this p
        simpa [MvPolynomial.aeval_eq_eval] using this
      rw [this]
      apply h
      refine lt_of_le_of_lt (card_le_card ?_) hlt
      intro e he
      by_contra hh
      simp [hh] at he
    have h1 : MvPolynomial.coeff n (φ p) = MvPolynomial.coeff n p := by
      have hφ : ∀ m : E →₀ ℕ, ∀ c : ℂ, φ (MvPolynomial.monomial m c)
          = if m.support ⊆ T then MvPolynomial.monomial m c else 0 := by
        intro m c
        simp only [φ, MvPolynomial.aeval_monomial]
        split_ifs with hm
        · rw [MvPolynomial.monomial_eq]
          congr 1
          refine Finsupp.prod_congr fun e he => ?_
          rw [if_pos (hm he)]
        · obtain ⟨e, he, he'⟩ := not_subset.mp hm
          rw [Finsupp.prod, prod_eq_zero he, mul_zero]
          rw [if_neg he', zero_pow (Finsupp.mem_support_iff.mp he)]
      conv_lhs => rw [p.as_sum, map_sum, MvPolynomial.coeff_sum]
      rw [sum_eq_single n]
      · rw [hφ, if_pos (subset_refl _)]; simp
      · intro m _ hm; rw [hφ]; split_ifs
        · rw [MvPolynomial.coeff_monomial, if_neg hm]
        · simp
      · intro hn'; exact absurd hn hn'
    rw [h0, MvPolynomial.coeff_zero] at h1
    exact MvPolynomial.mem_support_iff.mp hn h1.symm
  rw [p.as_sum, map_sum]
  refine dvd_sum fun n hn => ?_
  rw [MvPolynomial.aeval_monomial]
  refine Dvd.dvd.mul_left ?_ _
  rw [Finsupp.prod, prod_pow_eq_pow_sum]
  apply pow_dvd_pow
  refine (hc n hn).trans ?_
  rw [card_eq_sum_ones]
  exact sum_le_sum fun e he => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp he)

end LiftStep

end PartD

section PartE
open Finset

namespace LiftStep

section Cov
variable {F : Type} [Fintype F] [DecidableEq F] {N : Type} [Fintype N] [DecidableEq N]

/-- vertex weights of a cover -/
def Rc (N : Type) [Fintype N] (R : (F → ℕ) → ℝ) (k : F × N → ℕ) : ℝ := ∏ i : N, R fun f => k (f, i)

/-- labels -/
def qc (N : Type) (q : F → ℕ) : F × N → ℕ := fun x => q x.1

/-- matching of a cover -/
def cv (π : Equiv.Perm F) (τ : F → Equiv.Perm N) : Equiv.Perm (F × N) where
  toFun x := (π x.1, τ x.1 x.2)
  invFun y := (π.symm y.1, (τ (π.symm y.1)).symm y.2)
  left_inv x := by simp
  right_inv y := by simp

@[simp] lemma cv_apply (π : Equiv.Perm F) (τ : F → Equiv.Perm N) (x) :
    cv π τ x = (π x.1, τ x.1 x.2) := rfl

lemma cv_q {q : F → ℕ} {π : Equiv.Perm F} (hπ : ∀ f, q (π f) = q f) (τ : F → Equiv.Perm N) (x) :
    qc N q (cv π τ x) = qc N q x := hπ x.1

lemma sum_box_cover {A : Type*} [CommSemiring A] (q : F → ℕ) (g : N → (F → ℕ) → A) :
    ∑ K ∈ box (qc N q), ∏ i, g i (fun f => K (f, i)) = ∏ i, ∑ k ∈ box q, g i k := by
  rw [prod_univ_sum]
  refine sum_nbij' (fun K i f => K (f, i)) (fun G x => G x.2 x.1) ?_ ?_ ?_ ?_ ?_
  · intro K hK; rw [mem_box] at hK; rw [Fintype.mem_piFinset]; intro i; rw [mem_box]
    intro f; exact hK (f, i)
  · intro G hG; rw [Fintype.mem_piFinset] at hG; rw [mem_box]; intro x
    exact mem_box.mp (hG x.2) x.1
  · intro K _; rfl
  · intro G _; rfl
  · intro K _; rfl

lemma rowpol_cover (q : F → ℕ) (R) (x : F × N → ℂ) :
    rowpol (qc N q) (Rc N R) x = ∏ i, rowpol q R (fun f => x (f, i)) := by
  unfold rowpol
  rw [← sum_box_cover]
  refine sum_congr rfl fun K _ => ?_
  unfold Rc
  rw [Complex.ofReal_prod, Fintype.prod_prod_type_right, ← prod_mul_distrib]
  rfl

lemma NV.cover {q : F → ℕ} {R} (h : NV q R) : NV (qc N q) (Rc N R) := by
  intro u hu x hx
  rw [rowpol_cover]
  exact prod_ne_zero_iff.mpr fun i _ => h u hu _ fun f => hx _

/-- positivity data -/
structure Sup (q : F → ℕ) (R : (F → ℕ) → ℝ) : Prop where
  nn : ∀ k, 0 ≤ R k
  ex : ∃ k ∈ box q, 0 < R k
  ext : ∀ f, ∀ i ≤ q f, ∃ k ∈ box q, k f = i ∧ 0 < R k

lemma Sup.cover {q : F → ℕ} {R} (h : Sup q R) : Sup (qc N q) (Rc N R) := by
  obtain ⟨k0, hk0, hR0⟩ := h.ex
  refine ⟨fun k => prod_nonneg fun i _ => h.nn _, ⟨fun x => k0 x.1, ?_, ?_⟩, ?_⟩
  · rw [mem_box]; intro x; exact mem_box.mp hk0 x.1
  · exact prod_pos fun i _ => hR0
  · rintro ⟨f, i⟩ a ha
    obtain ⟨k, hk, hkf, hR⟩ := h.ext f a ha
    refine ⟨fun x => if x.2 = i then k x.1 else k0 x.1, ?_, by simpa using hkf, ?_⟩
    · rw [mem_box]; intro x; split_ifs
      · exact mem_box.mp hk x.1
      · exact mem_box.mp hk0 x.1
    · refine prod_pos fun j _ => ?_
      by_cases hj : j = i <;> simp [hj, hR, hR0]

/-- matching which acts separately on each block -/
def bl (ϖ : N → Equiv.Perm F) : Equiv.Perm (F × N) where
  toFun x := (ϖ x.2 x.1, x.2)
  invFun y := ((ϖ y.2).symm y.1, y.2)
  left_inv x := by simp
  right_inv y := by simp

lemma Z_block {A : Type*} [CommRing A] [Algebra ℝ A] (q : F → ℕ) (R C) (ϖ : N → Equiv.Perm F)
    (t : F × N → A) :
    Z (qc N q) (Rc N R) (Rc N C) (bl ϖ) t = ∏ i, Z q R C (ϖ i) (fun f => t (f, i)) := by
  unfold Z
  rw [← sum_box_cover (N := N) q (fun i k => ∑ l ∈ box q, algebraMap ℝ A (R k * C l) *
    ∏ f, ker ((1 + t (f,i)) * algebraMap ℝ A (1/2)) ((1 - t (f,i)) * algebraMap ℝ A (1/2)) (q f)
      (k f) (l (ϖ i f)))]
  refine sum_congr rfl fun K _ => ?_
  rw [← sum_box_cover (N := N) q (fun i l => algebraMap ℝ A (R (fun f => K (f,i)) * C l) *
    ∏ f, ker ((1 + t (f,i)) * algebraMap ℝ A (1/2)) ((1 - t (f,i)) * algebraMap ℝ A (1/2)) (q f)
      (K (f,i)) (l (ϖ i f)))]
  refine sum_congr rfl fun L _ => ?_
  rw [prod_mul_distrib, Fintype.prod_prod_type_right]
  congr 1
  unfold Rc
  rw [← prod_mul_distrib, map_prod]

/-! ### Positivity of `Z` -/

lemma half_a (t : ℝ) : (1 + t) * algebraMap ℝ ℝ (1/2) = (1+t)/2 := by simp; ring
lemma half_b (t : ℝ) : (1 - t) * algebraMap ℝ ℝ (1/2) = (1-t)/2 := by simp; ring

lemma Z_pos {q : F → ℕ} {R C} {π : Equiv.Perm F} (hR : Sup q R) (hC : Sup q C)
    (hπ : ∀ f, q (π f) = q f) {t : F → ℝ} (h0 : ∀ f, 0 ≤ t f) (h1 : ∀ f, t f < 1) :
    0 < Z q R C π t := by
  obtain ⟨k0, hk0, hR0⟩ := hR.ex
  obtain ⟨l0, hl0, hC0⟩ := hC.ex
  have nn : ∀ k l, 0 ≤ algebraMap ℝ ℝ (R k * C l) * ∏ f, ker ((1 + t f) * algebraMap ℝ ℝ (1/2))
      ((1 - t f) * algebraMap ℝ ℝ (1/2)) (q f) (k f) (l (π f)) := fun k l => by
    refine mul_nonneg (mul_nonneg (hR.nn _) (hC.nn _)) (prod_nonneg fun f _ => ?_)
    rw [half_a, half_b]
    exact ker_nonneg (by linarith [h0 f]) (by linarith [h1 f]) _ _ _
  unfold Z
  refine sum_pos' (fun k _ => sum_nonneg fun l _ => nn k l) ⟨k0, hk0, ?_⟩
  refine sum_pos' (fun l _ => nn k0 l) ⟨l0, hl0, ?_⟩
  refine mul_pos (mul_pos hR0 hC0) (prod_pos fun f _ => ?_)
  rw [half_a, half_b]
  refine ker_pos (by linarith [h0 f]) (by linarith [h1 f]) _ _ _ (mem_box.mp hk0 f) ?_
  have := mem_box.mp hl0 (π f); rwa [hπ] at this

/-! ### Crossing one edge -/

lemma tp_ineq {n : ℕ} {c K : ℕ → ℕ → ℝ} (hc : TP2 n c) (hK : TP2 n K) :
    ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), ∑ i' ∈ range (n+1), ∑ j' ∈ range (n+1),
      c i j * c i' j' * (K i j' * K i' j) ≤
    ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), ∑ i' ∈ range (n+1), ∑ j' ∈ range (n+1),
      c i j * c i' j' * (K i j * K i' j') := by
  set A := ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), ∑ i' ∈ range (n+1), ∑ j' ∈ range (n+1),
      c i j * c i' j' * (K i j' * K i' j)
  set B := ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), ∑ i' ∈ range (n+1), ∑ j' ∈ range (n+1),
      c i j * c i' j' * (K i j * K i' j')
  have sw : ∀ f : ℕ → ℕ → ℕ → ℕ → ℝ,
      ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), ∑ i' ∈ range (n+1), ∑ j' ∈ range (n+1), f i j i' j'
      = ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), ∑ i' ∈ range (n+1), ∑ j' ∈ range (n+1), f i j' i' j := by
    intro f
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm, sum_congr rfl fun i' _ => sum_comm (s := range (n+1)) (t := range (n+1)), sum_comm]
  have hA : A = ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), ∑ i' ∈ range (n+1), ∑ j' ∈ range (n+1),
      c i j' * c i' j * (K i j * K i' j') := sw _
  have hB : B = ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), ∑ i' ∈ range (n+1), ∑ j' ∈ range (n+1),
      c i j' * c i' j * (K i j' * K i' j) := sw _
  have h : 0 ≤ (B - A) + (B - A) := by
    nth_rewrite 2 [hA, hB]
    simp only [A, B, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_nonneg fun i hi => sum_nonneg fun j hj => sum_nonneg fun i' hi' =>
      sum_nonneg fun j' hj' => ?_
    have hi := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hj := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hi' := Nat.lt_succ_iff.mp (mem_range.mp hi')
    have hj' := Nat.lt_succ_iff.mp (mem_range.mp hj')
    have e : c i j * c i' j' * (K i j * K i' j') - c i j * c i' j' * (K i j' * K i' j)
        + (c i j' * c i' j * (K i j' * K i' j) - c i j' * c i' j * (K i j * K i' j'))
        = (c i j * c i' j' - c i j' * c i' j) * (K i j * K i' j' - K i j' * K i' j) := by ring
    rw [e]
    rcases le_total i i' with h1 | h1 <;> rcases le_total j j' with h2 | h2
    · have := hc i i' j j' h1 hi' h2 hj'; have := hK i i' j j' h1 hi' h2 hj'
      apply mul_nonneg <;> nlinarith
    · have := hc i i' j' j h1 hi' h2 hj; have := hK i i' j' j h1 hi' h2 hj
      apply mul_nonneg_of_nonpos_of_nonpos <;> nlinarith
    · have := hc i' i j j' h1 hi h2 hj'; have := hK i' i j j' h1 hi h2 hj'
      apply mul_nonneg_of_nonpos_of_nonpos <;> nlinarith
    · have := hc i' i j' j h1 hi h2 hj; have := hK i' i j' j h1 hi h2 hj
      apply mul_nonneg <;> nlinarith
  linarith

/-- crossing pattern of a double cover -/
def dbl (U : Finset F) (f : F) : Equiv.Perm Bool := if f ∈ U then Equiv.boolNot else 1

lemma sum_box_bool {M : Type*} [AddCommMonoid M] (q : F → ℕ) (G : (F → ℕ) → (F → ℕ) → M) :
    ∑ K ∈ box (qc Bool q), G (fun f => K (f, false)) (fun f => K (f, true))
      = ∑ k ∈ box q, ∑ k' ∈ box q, G k k' := by
  rw [← sum_product']
  refine sum_nbij' (fun K => (fun f => K (f, false), fun f => K (f, true)))
    (fun G x => if x.2 then G.2 x.1 else G.1 x.1) ?_ ?_ ?_ ?_ ?_
  · intro K hK; rw [mem_box] at hK; rw [mem_product, mem_box, mem_box]
    exact ⟨fun f => hK (f, _), fun f => hK (f, _)⟩
  · intro G hG; rw [mem_product, mem_box, mem_box] at hG; rw [mem_box]
    rintro ⟨f, b⟩; cases b
    · exact hG.1 f
    · exact hG.2 f
  · intro K _; funext x; obtain ⟨f, b⟩ := x; cases b <;> rfl
  · intro G _; rfl
  · intro K _; rfl

theorem cross_one {q : F → ℕ} {R C} {π : Equiv.Perm F} (hπ : ∀ f, q (π f) = q f)
    (hR : NV q R) (hC : NV q C) (sR : Sup q R) (sC : Sup q C) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (g : F) :
    Z (qc Bool q) (Rc Bool R) (Rc Bool C) (cv π (dbl {g})) (fun _ => t) ≤ (Z q R C π (fun _ => t))^2 := by
  set a := (1+t)/2 with ha
  set b := (1-t)/2 with hb
  have hb0 : 0 < b := by simp only [b]; linarith
  have hab : b < a := by simp only [a, b]; linarith
  set K := ker a b (q g)
  set m : (F → ℕ) → (F → ℕ) → ℝ := fun k l => R k * C l * ∏ f ∈ univ.erase g, ker a b (q f) (k f) (l (π f))
  set c : ℕ → ℕ → ℝ := fun i j => ∑ k ∈ box q, ∑ l ∈ box q, if k g = i ∧ l (π g) = j then m k l else 0
  have hcut : c = CutR q (fun k l => R k * C (l ∘ π.symm)) (fun f => ker a b (q f)) g := by
    funext i j
    simp only [c, CutR]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_box_comp (symm_q hπ)]
    refine sum_congr rfl fun l _ => ?_
    simp [m]
  have hcF : Fr (q g) (q g) c := by rw [hcut]; exact cut_frame hπ hR hC hb0 hab g
  have mnn : ∀ k l, 0 ≤ m k l := fun k l => mul_nonneg (mul_nonneg (sR.nn _) (sC.nn _))
    (prod_nonneg fun f _ => ker_nonneg (hb0.trans hab).le hb0.le _ _ _)
  have cpos : ∀ i ≤ q g, ∀ j ≤ q g, 0 < c i j := by
    intro i hi j hj
    obtain ⟨k, hk, hki, hRk⟩ := sR.ext g i hi
    obtain ⟨l, hl, hlj, hCl⟩ := sC.ext (π g) j (by rwa [hπ])
    have nn : ∀ k l, 0 ≤ if k g = i ∧ l (π g) = j then m k l else 0 := fun k l => by
      split_ifs; exacts [mnn _ _, le_rfl]
    refine sum_pos' (fun k _ => sum_nonneg fun l _ => nn k l) ⟨k, hk, ?_⟩
    refine sum_pos' (fun l _ => nn k l) ⟨l, hl, ?_⟩
    rw [if_pos ⟨hki, hlj⟩]
    refine mul_pos (mul_pos hRk hCl) (prod_pos fun f _ => ker_pos (hb0.trans hab) hb0 _ _ _
      (mem_box.mp hk f) ?_)
    have := mem_box.mp hl (π f); rwa [hπ] at this
  have hcT : TP2 (q g) c := hcF.tp2 cpos
  have hKT : TP2 (q g) K := ker_tp2 hb0 hab (q g)
  -- fibre sums
  have fib : ∀ h : ℕ → ℕ → ℝ, ∑ k ∈ box q, ∑ l ∈ box q, m k l * h (k g) (l (π g))
      = ∑ i ∈ range (q g + 1), ∑ j ∈ range (q g + 1), c i j * h i j := by
    intro h
    simp only [c, sum_mul]
    rw [sum4]
    refine sum_congr rfl fun k hk => sum_congr rfl fun l hl => ?_
    rw [sum_eq_single (k g), sum_eq_single (l (π g))]
    · simp
    · intro j _ hj; rw [if_neg (by rintro ⟨_, h⟩; exact hj h.symm), zero_mul]
    · intro h; refine absurd (mem_range.mpr (Nat.lt_succ_of_le ?_)) h
      have := mem_box.mp hl (π g); rwa [hπ] at this
    · intro i _ hi; exact sum_eq_zero fun j _ => by
        rw [if_neg (by rintro ⟨h, _⟩; exact hi h.symm), zero_mul]
    · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_of_le (mem_box.mp hk g))) h
  have hZ : Z q R C π (fun _ => t) = ∑ i ∈ range (q g + 1), ∑ j ∈ range (q g + 1), c i j * K i j := by
    rw [← fib]
    unfold Z
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    simp only [half_a, half_b, ← ha, ← hb]
    rw [← mul_prod_erase univ _ (mem_univ g)]
    simp only [m, K, Algebra.algebraMap_self, RingHom.id_apply]; ring
  have hD : Z (qc Bool q) (Rc Bool R) (Rc Bool C) (cv π (dbl {g})) (fun _ => t)
      = ∑ i ∈ range (q g + 1), ∑ j ∈ range (q g + 1), ∑ i' ∈ range (q g + 1), ∑ j' ∈ range (q g + 1),
        c i j * c i' j' * (K i j' * K i' j) := by
    have step : Z (qc Bool q) (Rc Bool R) (Rc Bool C) (cv π (dbl {g})) (fun _ => t)
        = ∑ k ∈ box q, ∑ k' ∈ box q, ∑ l ∈ box q, ∑ l' ∈ box q,
          m k l * m k' l' * (K (k g) (l' (π g)) * K (k' g) (l (π g))) := by
      unfold Z
      refine Eq.trans ?_ (sum_box_bool q (fun k k' => ∑ l ∈ box q, ∑ l' ∈ box q,
        m k l * m k' l' * (K (k g) (l' (π g)) * K (k' g) (l (π g)))))
      refine sum_congr rfl fun kk _ => ?_
      refine Eq.trans ?_ (sum_box_bool q (fun l l' => m (fun f => kk (f, false)) l *
        m (fun f => kk (f, true)) l' * (K (kk (g, false)) (l' (π g)) * K (kk (g, true)) (l (π g)))))
      refine sum_congr rfl fun ll _ => ?_
      simp only [half_a, half_b, ← ha, ← hb]
      rw [Fintype.prod_prod_type, ← mul_prod_erase univ _ (mem_univ g)]
      have : ∀ f ∈ univ.erase g, ∏ y : Bool, ker a b (qc Bool q (f, y)) (kk (f, y)) (ll (cv π (dbl {g}) (f, y)))
          = ker a b (q f) (kk (f, false)) (ll (π f, false)) * ker a b (q f) (kk (f, true)) (ll (π f, true)) := by
        intro f hf
        rw [Fintype.prod_bool, mul_comm]
        simp [qc, dbl, ne_of_mem_erase hf]
      rw [prod_congr rfl this, prod_mul_distrib, Fintype.prod_bool]
      simp only [m, K, Rc, Fintype.prod_bool, qc, cv_apply, dbl, mem_singleton, ↓reduceIte,
        Algebra.algebraMap_self, RingHom.id_apply, Equiv.boolNot_apply, Bool.not_true, Bool.not_false]
      ring
    rw [step]
    calc _ = ∑ k ∈ box q, ∑ l ∈ box q, ∑ k' ∈ box q, ∑ l' ∈ box q,
          m k l * m k' l' * (K (k g) (l' (π g)) * K (k' g) (l (π g))) :=
          sum_congr rfl fun k _ => by rw [sum_comm]
      _ = ∑ k ∈ box q, ∑ l ∈ box q, m k l * (fun i j => ∑ i' ∈ range (q g + 1), ∑ j' ∈ range (q g + 1),
            c i' j' * (K i j' * K i' j)) (k g) (l (π g)) := by
          refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
          have e := fib (fun i' j' => K (k g) j' * K i' (l (π g)))
          beta_reduce at e ⊢
          rw [← e, mul_sum]
          refine sum_congr rfl fun k' _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun l' _ => by ring
      _ = _ := by
          refine (fib (fun i j => ∑ i' ∈ range (q g + 1), ∑ j' ∈ range (q g + 1),
            c i' j' * (K i j' * K i' j))).trans ?_
          refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
          simp only [mul_sum]
          exact sum_congr rfl fun i' _ => sum_congr rfl fun j' _ => by ring
  rw [hD, hZ]
  refine (tp_ineq hcT hKT).trans_eq ?_
  rw [sq, sum_mul_sum]
  rw [sum_congr rfl fun i _ => sum_congr rfl fun i' _ => sum_mul_sum _ _ _ _]
  rw [sum_congr rfl fun i _ => sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun i' _ =>
    sum_congr rfl fun j' _ => by ring

end Cov
end LiftStep

end PartE

section PartF
open Finset

namespace LiftStep

/-! ### Short chains -/

lemma chain_short {X : Type*} [DecidableEq X] (R : X → X → Prop) (T : Finset X)
    (hT : ∀ a b, R a b → b ∈ T) {x y : X} (h : Relation.ReflTransGen R x y) :
    ∃ n ≤ T.card, ∃ p : ℕ → X, p 0 = x ∧ p n = y ∧ ∀ i < n, R (p i) (p (i+1)) := by
  classical
  have ex : ∃ n, ∃ p : ℕ → X, p 0 = x ∧ p n = y ∧ ∀ i < n, R (p i) (p (i+1)) := by
    induction h with
    | refl => exact ⟨0, fun _ => x, rfl, rfl, by simp⟩
    | @tail b c _ hbc ih =>
      obtain ⟨n, p, h0, hn, hp⟩ := ih
      refine ⟨n+1, fun i => if i ≤ n then p i else c, by simpa using h0, by simp, ?_⟩
      intro i hi
      rcases Nat.lt_or_ge i n with h1 | h1
      · simp only [h1.le, ↓reduceIte, Nat.succ_le_iff.mpr h1]; exact hp i h1
      · obtain rfl : i = n := by omega
        simpa [hn] using hbc
  refine ⟨Nat.find ex, ?_, Nat.find_spec ex⟩
  by_contra hlt
  push Not at hlt
  set n := Nat.find ex with hn
  obtain ⟨p, h0, hpn, hp⟩ := Nat.find_spec ex
  rw [← hn] at hpn hp
  obtain ⟨i, hi, j, hj, hij, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (s := range n) (t := T)
    (f := fun i => p (i+1)) (by simpa using hlt) (fun i hi => hT _ _ (hp i (by simpa using hi)))
  have hi := mem_range.mp hi
  have hj := mem_range.mp hj
  wlog hlt' : i < j generalizing i j
  · exact this j (mem_range.mpr hj) i (mem_range.mpr hi) hij.symm he.symm hj hi (by omega)
  refine Nat.find_min ex (m := n - (j-i)) (by omega) ⟨fun k => if k ≤ i+1 then p k else p (k+(j-i)), ?_, ?_, ?_⟩
  · simpa using h0
  · by_cases h : n - (j-i) ≤ i+1
    · have : n - (j-i) = i+1 := by omega
      simp only [h, ↓reduceIte, this]
      have e : j + 1 = n := by omega
      rw [if_pos le_rfl, he, e, hpn]
    · simp only [h, ↓reduceIte]
      rw [show n - (j-i) + (j-i) = n by omega, hpn]
  · intro k hk
    rcases lt_trichotomy k (i+1) with h | h | h
    · simp only [h.le, ↓reduceIte, Nat.succ_le_iff.mpr h]; exact hp k (by omega)
    · subst h
      simp only [le_refl, ↓reduceIte, show ¬ (i+1+1 ≤ i+1) by omega]
      rw [he, show i+1+1+(j-i) = j+1+1 by omega]
      exact hp (j+1) (by omega)
    · simp only [show ¬ (k ≤ i+1) by omega, show ¬ (k+1 ≤ i+1) by omega, ↓reduceIte]
      rw [show k+1+(j-i) = k+(j-i)+1 by omega]
      exact hp _ (by omega)

section Cov
variable {F : Type} [Fintype F] [DecidableEq F] {N : Type} [Fintype N] [DecidableEq N]
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- products of local vertex functions -/
def Loc (r : F → V) (R : (F → ℕ) → ℝ) : Prop :=
  ∃ ρ : V → (F → ℕ) → ℝ, (∀ v k k', (∀ f, r f = v → k f = k' f) → ρ v k = ρ v k') ∧
    ∀ k, R k = ∏ v, ρ v k

lemma Loc.cover {r : F → V} {R} (h : Loc r R) :
    Loc (fun x : F × N => (r x.1, x.2)) (Rc N R) := by
  obtain ⟨ρ, h1, h2⟩ := h
  refine ⟨fun v k => ρ v.1 fun f => k (f, v.2), ?_, ?_⟩
  · intro v k k' hk; exact h1 _ _ _ fun f hf => hk (f, v.2) (by simp [hf])
  · intro k; unfold Rc; simp only [h2]; rw [Fintype.prod_prod_type_right]

/-- relabelling of the sheets above each vertex -/
def ga (r : F → V) (g : V → Equiv.Perm N) : Equiv.Perm (F × N) := cv 1 fun f => g (r f)

@[simp] lemma ga_apply (r : F → V) (g : V → Equiv.Perm N) (x) : ga r g x = (x.1, g (r x.1) x.2) := rfl

lemma ga_inv (r : F → V) (g : V → Equiv.Perm N) (x) :
    (ga r g)⁻¹ x = (x.1, (g (r x.1))⁻¹ x.2) := rfl

lemma Loc.gauge {r : F → V} {R} (h : Loc r R) (g : V → Equiv.Perm N) (k : F × N → ℕ) :
    Rc N R (k ∘ ga r g) = Rc N R k := by
  obtain ⟨ρ, h1, h2⟩ := h
  unfold Rc
  simp only [h2]
  rw [prod_comm, prod_comm (s := (univ : Finset N))]
  refine prod_congr rfl fun v _ => ?_
  refine Eq.trans ?_ (Equiv.prod_comp (g v) (fun i => ρ v fun f => k (f, i)))
  refine prod_congr rfl fun i _ => h1 _ _ _ fun f hf => ?_
  simp [hf]

lemma Z_cover_gauge {q : F → ℕ} {R C} {r : F → V} {c : F → W} (hR : Loc r R) (hC : Loc c C)
    {π : Equiv.Perm F} (hπ : ∀ f, q (π f) = q f) {τ τ' : F → Equiv.Perm N}
    (g : V → Equiv.Perm N) (h : W → Equiv.Perm N) {s : F → ℂ}
    (H : ∀ f, s f ≠ 0 → τ' f * g (r f) = h (c (π f)) * τ f) :
    Z (qc N q) (Rc N R) (Rc N C) (cv π τ) (fun x => s x.1) =
      Z (qc N q) (Rc N R) (Rc N C) (cv π τ') (fun x => s x.1) := by
  rw [← Z_gauge (φ := ga r g) (ψ := ga c h) (fun _ => rfl) (fun _ => rfl) (hR.gauge g) (hC.gauge h)]
  refine Z_irrel (π := ga c h * cv π τ * (ga r g)⁻¹) (fun x => ?_) (cv_q hπ τ') fun x hx => ?_
  · exact hπ x.1
  · have := H x.1 hx
    simp only [Equiv.Perm.mul_apply, ga_inv, cv_apply, ga_apply, Prod.mk.injEq, true_and]
    have e := congrArg (fun σ : Equiv.Perm N => σ ((g (r x.1))⁻¹ x.2)) this
    simpa using e.symm

/-! ### Neighbourhoods -/

/-- two edges sharing an end -/
def adj (r : F → V) (c : F → W) (x y : F) : Prop := r x = r y ∨ c x = c y

def near (r : F → V) (c : F → W) (n : ℕ) (x y : F) : Prop :=
  ∃ p : ℕ → F, p 0 = x ∧ p n = y ∧ ∀ i < n, adj r c (p i) (p (i+1))

lemma near_mono {r : F → V} {c : F → W} {n m : ℕ} (h : n ≤ m) {x y} (H : near r c n x y) :
    near r c m x y := by
  obtain ⟨p, h0, hn, hp⟩ := H
  refine ⟨fun i => p (min i n), by simpa using h0, by simpa [h] using hn, fun i _ => ?_⟩
  beta_reduce
  rcases Nat.lt_or_ge i n with h1 | h1
  · have := hp i h1
    rwa [show min i n = i by omega, show min (i+1) n = i+1 by omega]
  · rw [show min i n = n by omega, show min (i+1) n = n by omega]; exact Or.inl rfl

lemma near_symm {r : F → V} {c : F → W} {n : ℕ} {x y} (H : near r c n x y) : near r c n y x := by
  obtain ⟨p, h0, hn, hp⟩ := H
  refine ⟨fun i => p (n - i), by simpa using hn, by simpa using h0, fun i hi => ?_⟩
  have := hp (n-(i+1)) (by omega)
  rw [show n-(i+1)+1 = n-i by omega] at this
  exact this.imp Eq.symm Eq.symm

open Classical in
lemma near_card {r : F → V} {c : F → W} {Δ : ℕ} (hr : ∀ v, (univ.filter fun f => r f = v).card ≤ Δ)
    (hc : ∀ v, (univ.filter fun f => c f = v).card ≤ Δ) (x : F) (n : ℕ) :
    (univ.filter fun y => near r c n x y).card ≤ (2*Δ)^n := by
  induction n with
  | zero =>
    rw [pow_zero, card_le_one]
    intro a ha b hb
    obtain ⟨p, h0, h1, _⟩ := (mem_filter.mp ha).2
    obtain ⟨p', h0', h1', _⟩ := (mem_filter.mp hb).2
    rw [← h1, ← h1', h0, h0']
  | succ n ih =>
    have : (univ.filter fun y => near r c (n+1) x y) ⊆
        (univ.filter fun y => near r c n x y).biUnion fun z => univ.filter fun y => adj r c z y := by
      intro y hy
      obtain ⟨p, h0, h1, hp⟩ := (mem_filter.mp hy).2
      rw [mem_biUnion]
      refine ⟨p n, by simpa using ⟨p, h0, rfl, fun i hi => hp i (by omega)⟩, ?_⟩
      have := hp n (by omega)
      rw [h1] at this; simpa using this
    refine (card_le_card this).trans ((card_biUnion_le_card_mul _ _ (2*Δ) fun z _ => ?_).trans ?_)
    · have e : (univ.filter fun y => adj r c z y) =
          (univ.filter fun f => r f = r z) ∪ (univ.filter fun f => c f = c z) := by
        ext y; rw [mem_union, mem_filter, mem_filter, mem_filter]
        simp only [adj, mem_univ, true_and]
        exact or_congr eq_comm eq_comm
      rw [e]
      refine (card_union_le _ _).trans ?_
      have := hr (r z); have := hc (c z); omega
    · rw [pow_succ]; gcongr

/-! ### Two far crossings are independent up to high order -/

theorem far_eq {q : F → ℕ} {R C} {r : F → V} {c : F → W} (hR : Loc r R) (hC : Loc c C)
    {π : Equiv.Perm F} (hπ : ∀ f, q (π f) = q f) {U : Finset F} {g : F} {n : ℕ}
    (hU : ∀ u ∈ U, ¬ near r (c ∘ π) n g u) {s : F → ℂ}
    (hs : (univ.filter fun f => s f ≠ 0).card ≤ n) :
    Z (qc Bool q) (Rc Bool R) (Rc Bool C) (cv π (dbl (insert g U))) (fun x => s x.1) *
      Z (qc Bool q) (Rc Bool R) (Rc Bool C) (cv π (dbl ∅)) (fun x => s x.1) =
    Z (qc Bool q) (Rc Bool R) (Rc Bool C) (cv π (dbl U)) (fun x => s x.1) *
      Z (qc Bool q) (Rc Bool R) (Rc Bool C) (cv π (dbl {g})) (fun x => s x.1) := by
  classical
  set T := univ.filter fun f => s f ≠ 0
  set step : F → F → Prop := fun x y => y ∈ T ∧ adj r (c ∘ π) x y
  set A : Set F := {f | Relation.ReflTransGen step g f}
  have hAU : ∀ f ∈ A, f ∉ U := by
    intro f hf hfU
    obtain ⟨m, hm, p, h0, h1, hp⟩ := chain_short step T (fun a b h => h.1) hf
    exact hU f hfU (near_mono (hm.trans hs) ⟨p, h0, h1, fun i hi => (hp i hi).2⟩)
  have hgA : g ∈ A := Relation.ReflTransGen.refl
  have hAr : ∀ f ∈ T, (∃ x ∈ A, r x = r f) → f ∈ A := fun f hf ⟨x, hx, hxf⟩ =>
    Relation.ReflTransGen.tail hx ⟨hf, Or.inl hxf⟩
  have hAc : ∀ f ∈ T, (∃ x ∈ A, c (π x) = c (π f)) → f ∈ A := fun f hf ⟨x, hx, hxf⟩ =>
    Relation.ReflTransGen.tail hx ⟨hf, Or.inr hxf⟩
  set σ : V → Equiv.Perm Bool := fun v => if ∃ x ∈ A, r x = v then Equiv.boolNot else 1
  set κ : W → Equiv.Perm Bool := fun v => if ∃ x ∈ A, c (π x) = v then Equiv.boolNot else 1
  set ϖ : Bool → Equiv.Perm (F × Bool) := fun j => cv π (dbl (if j then ∅ else insert g U))
  set ϖ' : Bool → Equiv.Perm (F × Bool) := fun j => cv π (dbl (if j then {g} else U))
  have e1 := Z_block (N := Bool) (qc Bool q) (Rc Bool R) (Rc Bool C) ϖ (fun x => s x.1.1)
  have e2 := Z_block (N := Bool) (qc Bool q) (Rc Bool R) (Rc Bool C) ϖ' (fun x => s x.1.1)
  rw [Fintype.prod_bool] at e1 e2
  have key : Z (qc Bool (qc Bool q)) (Rc Bool (Rc Bool R)) (Rc Bool (Rc Bool C)) (bl ϖ) (fun x => s x.1.1)
      = Z (qc Bool (qc Bool q)) (Rc Bool (Rc Bool R)) (Rc Bool (Rc Bool C)) (bl ϖ') (fun x => s x.1.1) := by
    have hR' := hR.cover (N := Bool)
    have hC' := hC.cover (N := Bool)
    set φ := ga (N := Bool) (fun x : F × Bool => (r x.1, x.2)) (fun v => σ v.1)
    set ψ := ga (N := Bool) (fun x : F × Bool => (c x.1, x.2)) (fun v => κ v.1)
    rw [← Z_gauge (φ := φ) (ψ := ψ) (fun _ => rfl) (fun _ => rfl) (hR'.gauge _) (hC'.gauge _)]
    refine Z_irrel (fun x => ?_) (fun x => ?_) fun x hx => ?_
    · exact hπ x.1.1
    · exact hπ x.1.1
    · obtain ⟨⟨f, b⟩, j⟩ := x
      have hfT : f ∈ T := mem_filter.mpr ⟨mem_univ _, hx⟩
      simp only [Equiv.Perm.mul_apply, φ, ψ, ga_inv, ga_apply]
      by_cases hfA : f ∈ A
      · have h1 : σ (r f) = Equiv.boolNot := if_pos ⟨f, hfA, rfl⟩
        have h2 : κ (c (π f)) = Equiv.boolNot := if_pos ⟨f, hfA, rfl⟩
        have h3 := hAU f hfA
        have h4 : (Equiv.boolNot)⁻¹ j = !j := rfl
        simp only [h1, h4]
        cases j <;> simp [bl, ϖ, ϖ', h2, dbl, h3]
      · have h1 : σ (r f) = 1 := if_neg fun h => hfA (hAr f hfT h)
        have h2 : κ (c (π f)) = 1 := if_neg fun h => hfA (hAc f hfT h)
        have h3 : f ≠ g := by rintro rfl; exact hfA hgA
        simp only [h1, inv_one, Equiv.Perm.one_apply]
        cases j <;> simp [bl, ϖ, ϖ', h2, dbl, h3]
  have e3 := e1.symm.trans (key.trans e2)
  simp only [ϖ, ϖ', ↓reduceIte, Bool.false_eq_true] at e3
  linear_combination e3

/-! ### Ratio bounds -/

lemma swap_bound {q : F → ℕ} {R C} {π π' : Equiv.Perm F} (hπ : ∀ f, q (π f) = q f)
    (hπ' : ∀ f, q (π' f) = q f) (hR : NV q R) (hC : NV q C) {t : F → ℂ} {ρ : ℝ} (hρ : ρ < 1)
    (ht : ∀ f, ‖t f‖ ≤ ρ) (D : Finset F) (hD : ∀ f ∉ D, π f = π' f) {M : ℕ} (hM : ∑ f ∈ D, q f ≤ M)
    (hρ0 : 0 ≤ ρ) :
    ‖Z q R C π t‖ ≤ (2/(1-ρ))^M * ‖Z q R C π' t‖ := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have a1 := (off_bounds hπ hR hC hρ ht D).1
  have a2 := (off_bounds hπ' hR hC hρ ht D).2
  have e : Z q R C π (off D t) = Z q R C π' (off D t) := Z_irrel hπ hπ' fun f hf =>
    hD f fun h => hf (by simp [off, h])
  rw [e] at a1
  set S := ∑ f ∈ D, q f
  have b1 : ‖Z q R C π' (off D t)‖ ≤ ‖Z q R C π' t‖ / (1-ρ)^S := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have b2 : (1:ℝ) ≤ 2/(1-ρ) := by rw [le_div_iff₀ h1ρ]; linarith
  calc _ ≤ 2^S * (‖Z q R C π' t‖ / (1-ρ)^S) := a1.trans (by gcongr)
    _ = (2/(1-ρ))^S * ‖Z q R C π' t‖ := by rw [div_pow]; ring
    _ ≤ _ := by gcongr

open MvPolynomial in
/-- polynomial in the base variables outside `B` -/
noncomputable def Zm (q : F → ℕ) (R C : (F → ℕ) → ℝ) (π : Equiv.Perm F) (B : Finset F) (τ : F → Equiv.Perm N) :
    MvPolynomial F ℂ :=
  Z (qc N q) (Rc N R) (Rc N C) (cv π τ) (fun x => if x.1 ∈ B then 0 else X x.1)

lemma Zm_eval (q : F → ℕ) (R C) (π : Equiv.Perm F) (B : Finset F) (τ : F → Equiv.Perm N) (s : F → ℂ) :
    MvPolynomial.eval s (Zm q R C π B τ) =
      Z (qc N q) (Rc N R) (Rc N C) (cv π τ) (fun x => off B s x.1) := by
  have := map_Z ((MvPolynomial.aeval s : MvPolynomial F ℂ →ₐ[ℂ] ℂ).restrictScalars ℝ) (qc N q) (Rc N R)
    (Rc N C) (cv π τ) (fun x => if x.1 ∈ B then 0 else MvPolynomial.X x.1)
  simp only [AlgHom.restrictScalars_apply, MvPolynomial.aeval_eq_eval] at this
  unfold Zm
  refine Eq.trans ?_ (this.trans ?_)
  · rfl
  · congr 1
    funext x
    simp only [off]
    split_ifs <;> simp

lemma Zm_eval1 (q : F → ℕ) (R C) (π : Equiv.Perm F) (B : Finset F) (τ : F → Equiv.Perm N) (z : ℂ) :
    (MvPolynomial.aeval (fun _ => (Polynomial.X : Polynomial ℂ)) (Zm q R C π B τ)).eval z =
      Z (qc N q) (Rc N R) (Rc N C) (cv π τ) (fun x => off B (fun _ => z) x.1) := by
  rw [← Zm_eval]
  have : (Polynomial.aeval z).comp (MvPolynomial.aeval (fun _ => (Polynomial.X : Polynomial ℂ)) :
      MvPolynomial F ℂ →ₐ[ℂ] Polynomial ℂ) = MvPolynomial.aeval (fun _ => z) := by
    ext e; simp
  have := DFunLike.congr_fun this (Zm q R C π B τ)
  simpa [MvPolynomial.aeval_eq_eval, Polynomial.coe_aeval_eq_eval] using this

end Cov
end LiftStep

end PartF

section PartG
open Finset

namespace LiftStep

/-- error factor -/
noncomputable def rat (t : ℝ) (M n : ℕ) : ℝ :=
  1 + ((2/(1-(1+t)/2))^M + 1) * (t/((1+t)/2))^(n+1)

lemma rat_ge {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (M n) : 1 ≤ rat t M n := by
  unfold rat
  have : 0 < 1-(1+t)/2 := by linarith
  have : 0 ≤ ((2/(1-(1+t)/2))^M + 1) * (t/((1+t)/2))^(n+1) := by positivity
  linarith

lemma rat_lim {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (M : ℕ) {e : ℝ} (he : 0 < e) :
    ∃ n0, ∀ n ≥ n0, rat t M n ≤ 1 + e := by
  have h2 : 0 < 1-(1+t)/2 := by linarith
  set K := (2/(1-(1+t)/2))^M + 1
  have hK : 0 < K := by positivity
  set x := t/((1+t)/2)
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨n0, hn⟩ := exists_pow_lt_of_lt_one (div_pos he hK) hx1
  refine ⟨n0, fun n hn' => ?_⟩
  have : x^(n+1) ≤ x^n0 := pow_le_pow_of_le_one hx0.le hx1.le (by omega)
  have : K * x^(n+1) ≤ e := by
    calc _ ≤ K * (e/K) := by gcongr; linarith
      _ = e := by field_simp
  unfold rat; change 1 + K * x^(n+1) ≤ 1 + e; linarith

section Cov
variable {F : Type} [Fintype F] [DecidableEq F] {N : Type} [Fintype N] [DecidableEq N]
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

lemma off_norm {B : Finset F} {z : ℂ} {ρ : ℝ} (hz : ‖z‖ ≤ ρ) (f : F) : ‖off B (fun _ => z) f‖ ≤ ρ := by
  unfold off; split_ifs
  · simpa using (norm_nonneg z).trans hz
  · exact hz

/-- One more far crossing costs a factor close to one. -/
theorem cross_step {q : F → ℕ} {R C} {r : F → V} {c : F → W} (lR : Loc r R) (lC : Loc c C)
    {π : Equiv.Perm F} (hπ : ∀ f, q (π f) = q f) (hR : NV q R) (hC : NV q C) (sR : Sup q R) (sC : Sup q C)
    {Q : ℕ} (hQ : ∀ f, q f ≤ Q) {t : ℝ} (h0 : 0 < t) (h1 : t < 1)
    {U : Finset F} {g : F} {n : ℕ} (hU : ∀ u ∈ U, ¬ near r (c ∘ π) n g u) :
    Z (qc Bool q) (Rc Bool R) (Rc Bool C) (cv π (dbl (insert g U))) (fun _ => t) ≤
      rat t (4*Q) n * Z (qc Bool q) (Rc Bool R) (Rc Bool C) (cv π (dbl U)) (fun _ => t) := by
  set ρ := (1+t)/2 with hρd
  have hρ1 : ρ < 1 := by simp only [ρ]; linarith
  have hρ0 : 0 < ρ := by simp only [ρ]; linarith
  have htρ : t ≤ ρ := by simp only [ρ]; linarith
  set Y : Finset F → ℂ → ℂ := fun U z => Z (qc Bool q) (Rc Bool R) (Rc Bool C) (cv π (dbl U)) (fun _ => z)
  set y : Finset F → ℝ := fun U => Z (qc Bool q) (Rc Bool R) (Rc Bool C) (cv π (dbl U)) (fun _ => t)
  have ypos : ∀ U, 0 < y U := fun U => Z_pos sR.cover sC.cover (cv_q hπ _) (fun _ => h0.le) (fun _ => h1)
  have hYy : ∀ U, ‖Y U (t:ℂ)‖ = y U := fun U => by
    have : Y U (t:ℂ) = ((y U : ℝ) : ℂ) := (Z_ofReal _ _ _ _ _).symm
    rw [this, Complex.norm_real, Real.norm_of_nonneg (ypos U).le]
  have Yne : ∀ U z, ‖z‖ ≤ ρ → Y U z ≠ 0 := fun U z hz =>
    Z_ne (cv_q hπ _) hR.cover hC.cover fun _ => hz.trans_lt hρ1
  set pp : Finset F → Polynomial ℂ := fun U =>
    MvPolynomial.aeval (fun _ => (Polynomial.X : Polynomial ℂ)) (Zm q R C π ∅ (dbl U))
  have ppe : ∀ U z, (pp U).eval z = Y U z := fun U z => by
    simp only [pp, Zm_eval1, Y]; congr 1
  -- bound for matchings differing over `g`
  have hdiff : ∀ U U' : Finset F, (∀ f ≠ g, (f ∈ U ↔ f ∈ U')) → ∀ z, ‖z‖ ≤ ρ →
      ‖Y U z‖ ≤ (2/(1-ρ))^(2*Q) * ‖Y U' z‖ := by
    intro U U' h z hz
    refine swap_bound (cv_q hπ _) (cv_q hπ _) hR.cover hC.cover hρ1 (fun _ => hz)
      (({g} : Finset F) ×ˢ (univ : Finset Bool)) ?_ ?_ hρ0.le
    · rintro ⟨f, b⟩ hf
      have hf : f ≠ g := by rintro rfl; exact hf (mem_product.mpr ⟨mem_singleton_self _, mem_univ _⟩)
      simp [dbl, h f hf]
    · rw [sum_product]; simp [qc]; linarith [hQ g]
  have dv : (Polynomial.X : Polynomial ℂ)^(n+1) ∣ pp (insert g U) * pp ∅ - pp U * pp {g} := by
    have := order_of_small (Zm q R C π ∅ (dbl (insert g U)) * Zm q R C π ∅ (dbl ∅)
      - Zm q R C π ∅ (dbl U) * Zm q R C π ∅ (dbl {g})) (n+1) (fun s hs => by
        simp only [map_sub, map_mul, Zm_eval]
        rw [sub_eq_zero]
        have e : off (∅ : Finset F) s = s := by funext f; simp [off]
        rw [e]
        exact far_eq lR lC hπ hU (Nat.lt_succ_iff.mp hs))
    simpa only [map_sub, map_mul] using this
  have main := schwarz dv (K := (2/(1-ρ))^(4*Q)) hρ0 (by have : 0 < 1-ρ := by linarith
                                                         positivity)
    (fun z hz => by rw [Polynomial.eval_mul, ppe, ppe]; exact mul_ne_zero (Yne _ z hz) (Yne _ z hz))
    (fun z hz => by
      rw [Polynomial.eval_mul, Polynomial.eval_mul, ppe, ppe, ppe, ppe, norm_mul, norm_mul]
      have a1 := hdiff (insert g U) U (fun f hf => by simp [hf]) z hz
      have a2 := hdiff ∅ {g} (fun f hf => by simp [hf]) z hz
      have : 0 < 1-ρ := by linarith
      calc _ ≤ ((2/(1-ρ))^(2*Q) * ‖Y U z‖) * ((2/(1-ρ))^(2*Q) * ‖Y {g} z‖) := by gcongr
        _ = _ := by rw [show 4*Q = 2*Q+2*Q by ring, pow_add]; ring)
    h0.le htρ
  rw [Polynomial.eval_mul, Polynomial.eval_mul, ppe, ppe, ppe, ppe, norm_mul, norm_mul, hYy, hYy, hYy, hYy]
    at main
  have hone : y {g} ≤ y ∅ := by
    have c1 := cross_one hπ hR hC sR sC h0 h1 g
    have c2 : y ∅ = (Z q R C π (fun _ => t))^2 := by
      have := Z_block (N := Bool) q R C (fun _ => π) (fun _ => t)
      rw [Fintype.prod_bool, ← sq] at this
      rw [← this]; simp only [y]; congr 1
    rw [c2]; exact c1
  have hr := rat_ge h0 h1 (4*Q) n
  have : y (insert g U) * y ∅ ≤ (rat t (4*Q) n * y U) * y ∅ := by
    calc _ ≤ rat t (4*Q) n * (y U * y {g}) := main
      _ ≤ rat t (4*Q) n * (y U * y ∅) := by
        have := ypos U; gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_right this (ypos ∅)

theorem cross_all {q : F → ℕ} {R C} {r : F → V} {c : F → W} (lR : Loc r R) (lC : Loc c C)
    {π : Equiv.Perm F} (hπ : ∀ f, q (π f) = q f) (hR : NV q R) (hC : NV q C) (sR : Sup q R) (sC : Sup q C)
    {Q : ℕ} (hQ : ∀ f, q f ≤ Q) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) {n : ℕ} (U : Finset F)
    (hU : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ¬ near r (c ∘ π) n u v) :
    Z (qc Bool q) (Rc Bool R) (Rc Bool C) (cv π (dbl U)) (fun _ => t) ≤
      (rat t (4*Q) n)^U.card * (Z q R C π (fun _ => t))^2 := by
  induction U using Finset.induction_on with
  | empty =>
    have := Z_block (N := Bool) q R C (fun _ => π) (fun _ => t)
    rw [Fintype.prod_bool, ← sq] at this
    rw [card_empty, pow_zero, one_mul, ← this]
    apply le_of_eq; congr 1
  | insert g U hg ih =>
    have a1 := ih fun u hu v hv => hU u (mem_insert_of_mem hu) v (mem_insert_of_mem hv)
    have a2 := cross_step lR lC hπ hR hC sR sC hQ h0 h1 (U := U) (g := g) (n := n)
      fun u hu => hU g (mem_insert_self _ _) u (mem_insert_of_mem hu) (by rintro rfl; exact hg hu)
    have hr := rat_ge h0 h1 (4*Q) n
    rw [card_insert_of_notMem hg, pow_succ']
    calc _ ≤ _ := a2
      _ ≤ rat t (4*Q) n * ((rat t (4*Q) n)^U.card * (Z q R C π (fun _ => t))^2) := by gcongr
      _ = _ := by ring

/-- Off `B`, every cover is trivial over small edge sets. -/
def Triv (r : F → V) (c : F → W) (π : Equiv.Perm F) (N : Type) (L : ℕ) (B : Finset F) : Prop :=
  ∀ T : Finset F, Disjoint T B → T.card ≤ L → ∀ τ : F → Equiv.Perm N,
    ∃ (g : V → Equiv.Perm N) (h : W → Equiv.Perm N), ∀ f ∈ T, g (r f) = h (c (π f)) * τ f

theorem thin_cover {q : F → ℕ} {R C} {r : F → V} {c : F → W} (lR : Loc r R) (lC : Loc c C)
    {π : Equiv.Perm F} (hπ : ∀ f, q (π f) = q f) (hR : NV q R) (hC : NV q C)
    {Q : ℕ} (hQ : ∀ f, q f ≤ Q) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) {L : ℕ} {B : Finset F}
    (hB : Triv r c π N L B) :
    ∀ (m : ℕ) (τ : F → Equiv.Perm N), ∑ f, (τ f).support.card = m →
    ‖Z (qc N q) (Rc N R) (Rc N C) (cv π τ) (fun x => off B (fun _ => (t:ℂ)) x.1)‖ ≤
      (rat t (2*Q) L)^m * ‖Z (qc N q) (Rc N R) (Rc N C) (cv π 1) (fun x => off B (fun _ => (t:ℂ)) x.1)‖ := by
  have hr := rat_ge h0 h1 (2*Q) L
  set ρ := (1+t)/2 with hρd
  have hρ1 : ρ < 1 := by simp only [ρ]; linarith
  have hρ0 : 0 < ρ := by simp only [ρ]; linarith
  have htρ : t ≤ ρ := by simp only [ρ]; linarith
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro τ hm
  by_cases h : ∃ f i, τ f i ≠ i
  swap
  · push Not at h
    have : τ = 1 := by funext f; ext i; exact h f i
    rw [this]
    have : 1 ≤ (rat t (2*Q) L)^m := one_le_pow₀ hr
    exact le_mul_of_one_le_left (norm_nonneg _) this
  obtain ⟨g, i, hi⟩ := h
  set τ' : F → Equiv.Perm N := Function.update τ g (Equiv.swap i (τ g i) * τ g)
  have hlt : ∑ f, (τ' f).support.card < m := by
    rw [← hm]
    refine sum_lt_sum (fun f _ => ?_) ⟨g, mem_univ _, ?_⟩
    · by_cases hf : f = g
      · subst hf; simp only [τ', Function.update_self]
        exact (Equiv.Perm.card_support_swap_mul hi).le
      · simp [τ', hf]
    · simp only [τ', Function.update_self]
      exact Equiv.Perm.card_support_swap_mul hi
  have hrec := ih _ hlt τ' rfl
  set Y : (F → Equiv.Perm N) → ℂ → ℂ := fun τ z =>
    Z (qc N q) (Rc N R) (Rc N C) (cv π τ) (fun x => off B (fun _ => z) x.1)
  set pp : (F → Equiv.Perm N) → Polynomial ℂ := fun τ =>
    MvPolynomial.aeval (fun _ => (Polynomial.X : Polynomial ℂ)) (Zm q R C π B τ)
  have ppe : ∀ τ z, (pp τ).eval z = Y τ z := fun τ z => Zm_eval1 _ _ _ _ _ _ _
  have dv : (Polynomial.X : Polynomial ℂ)^(L+1) ∣ pp τ - pp τ' := by
    have := order_of_small (Zm q R C π B τ - Zm q R C π B τ') (L+1) (fun s hs => by
      simp only [map_sub, Zm_eval]
      rw [sub_eq_zero]
      have hT : ∀ τ : F → Equiv.Perm N,
          Z (qc N q) (Rc N R) (Rc N C) (cv π τ) (fun x => off B s x.1) =
          Z (qc N q) (Rc N R) (Rc N C) (cv π 1) (fun x => off B s x.1) := by
        intro τ
        obtain ⟨g, h, hgh⟩ := hB (univ.filter fun f => off B s f ≠ 0) (by
          rw [disjoint_left]; intro f hf hfB; simp [off, hfB] at hf)
          (by
            refine le_trans (card_le_card ?_) (Nat.lt_succ_iff.mp hs)
            intro f hf
            rw [mem_filter] at hf ⊢
            refine ⟨mem_univ _, fun h0 => hf.2 ?_⟩
            simp [off, h0]) τ
        refine Z_cover_gauge lR lC hπ g h fun f hf => ?_
        rw [Pi.one_apply, one_mul]; exact hgh f (by simpa using hf)
      rw [hT τ, hT τ'])
    simpa only [map_sub] using this
  have main := schwarz dv (K := (2/(1-ρ))^(2*Q)) hρ0 (by have : 0 < 1-ρ := by linarith
                                                         positivity)
    (fun z hz => by
      rw [ppe]
      exact Z_ne (cv_q hπ _) hR.cover hC.cover fun x => (off_norm hz x.1).trans_lt hρ1)
    (fun z hz => by
      rw [ppe, ppe]
      refine swap_bound (cv_q hπ _) (cv_q hπ _) hR.cover hC.cover hρ1 (fun x => off_norm hz x.1)
        {(g, i), (g, (τ g).symm i)} ?_ ?_ hρ0.le
      · rintro ⟨f, j⟩ hf
        by_cases hfg : f = g
        · subst hfg
          simp only [mem_insert, Prod.mk.injEq, true_and, mem_singleton, not_or] at hf
          simp only [cv_apply, τ', Function.update_self, Equiv.Perm.mul_apply, Prod.mk.injEq, true_and]
          rw [Equiv.swap_apply_of_ne_of_ne]
          · intro h; exact hf.2 (by rw [← h]; simp)
          · intro h; exact hf.1 ((τ f).injective h)
        · simp [τ', hfg]
      · refine (sum_le_card_nsmul _ _ Q fun x _ => hQ x.1).trans ?_
        rw [smul_eq_mul]; gcongr; exact card_le_two)
    h0.le htρ
  rw [ppe, ppe] at main
  have hmain : ‖Y τ t‖ ≤ rat t (2*Q) L * ‖Y τ' t‖ := main
  calc ‖Y τ t‖ ≤ rat t (2*Q) L * ((rat t (2*Q) L)^(∑ f, (τ' f).support.card) * ‖Y 1 t‖) := by
        refine hmain.trans ?_; gcongr
    _ = (rat t (2*Q) L)^(∑ f, (τ' f).support.card + 1) * ‖Y 1 t‖ := by rw [pow_succ]; ring
    _ ≤ _ := by gcongr; exact hlt

theorem thin_final {q : F → ℕ} {R C} {r : F → V} {c : F → W} (lR : Loc r R) (lC : Loc c C)
    {π : Equiv.Perm F} (hπ : ∀ f, q (π f) = q f) (hR : NV q R) (hC : NV q C) (sR : Sup q R) (sC : Sup q C)
    {Q : ℕ} (hQ : ∀ f, q f ≤ Q) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) {L : ℕ} {B : Finset F}
    (hB : Triv r c π N L B) (τ : F → Equiv.Perm N) :
    Z (qc N q) (Rc N R) (Rc N C) (cv π τ) (fun _ => t) ≤
      (2/(1-t))^(Q * B.card * Fintype.card N) * (rat t (2*Q) L)^(Fintype.card F * Fintype.card N)
        * (Z q R C π (fun _ => t))^(Fintype.card N) := by
  set n := Fintype.card N
  have hr := rat_ge h0 h1 (2*Q) L
  have h1t : 0 < 1 - t := by linarith
  have nt : ‖(t:ℂ)‖ ≤ t := by rw [Complex.norm_real, Real.norm_of_nonneg h0.le]
  -- real to complex
  have rc : ∀ {G : Type} [Fintype G] [DecidableEq G] (q : G → ℕ) (R C : (G → ℕ) → ℝ) (π : Equiv.Perm G),
      Sup q R → Sup q C → (∀ f, q (π f) = q f) →
      ‖Z q R C π (fun _ => (t:ℂ))‖ = Z q R C π (fun _ => t) := by
    intro G _ _ q R C π a b c
    have : Z q R C π (fun _ => (t:ℂ)) = ((Z q R C π (fun _ => t) : ℝ) : ℂ) := (Z_ofReal _ _ _ _ _).symm
    rw [this, Complex.norm_real, Real.norm_of_nonneg (Z_pos a b c (fun _ => h0.le) (fun _ => h1)).le]
  have s1 := (off_bounds (cv_q hπ τ) hR.cover hC.cover h1 (fun _ => nt) (B ×ˢ (univ : Finset N))).1
  rw [rc _ _ _ _ sR.cover sC.cover (cv_q hπ τ)] at s1
  have e1 : off (B ×ˢ (univ : Finset N)) (fun _ => (t:ℂ)) = fun x => off B (fun _ => (t:ℂ)) x.1 := by
    funext x; simp [off]
  rw [e1] at s1
  have s2 := thin_cover lR lC hπ hR hC hQ h0 h1 hB _ τ rfl
  have hsup : ∑ f, (τ f).support.card ≤ Fintype.card F * n := by
    refine (sum_le_card_nsmul _ _ n fun f _ => card_le_univ _).trans ?_
    simp
  have s3 : Z (qc N q) (Rc N R) (Rc N C) (cv π 1) (fun x => off B (fun _ => (t:ℂ)) x.1)
      = (Z q R C π (off B fun _ => (t:ℂ)))^n := by
    have := Z_block (N := N) q R C (fun _ => π) (fun x => off B (fun _ => (t:ℂ)) x.1)
    refine Eq.trans ?_ (this.trans ?_)
    · congr 1
    · change ∏ _i : N, Z q R C π (off B fun _ => (t:ℂ)) = _
      rw [prod_const, card_univ]
  rw [s3, norm_pow] at s2
  have s4 := (off_bounds hπ hR hC h1 (fun _ => nt) B).2
  rw [rc _ _ _ _ sR sC hπ] at s4
  have hS1 : ∑ x ∈ B ×ˢ (univ : Finset N), qc N q x ≤ Q * B.card * n := by
    refine (sum_le_card_nsmul _ _ Q fun x _ => hQ x.1).trans ?_
    rw [card_product, card_univ, smul_eq_mul]; apply le_of_eq; ring
  have hS2 : ∑ f ∈ B, q f ≤ Q * B.card := by
    refine (sum_le_card_nsmul _ _ Q fun x _ => hQ x).trans ?_
    rw [smul_eq_mul, mul_comm]
  set X := ‖Z q R C π (off B fun _ => (t:ℂ))‖
  have hX : X ≤ Z q R C π (fun _ => t) / (1-t)^(Q*B.card) := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    refine le_trans ?_ s4
    gcongr ?_ * _
    exact pow_le_pow_of_le_one h1t.le (by linarith) hS2
  have hzp := Z_pos sR sC hπ (t := fun _ => t) (fun _ => h0.le) (fun _ => h1)
  calc _ ≤ 2^(∑ x ∈ B ×ˢ (univ : Finset N), qc N q x) *
        ((rat t (2*Q) L)^(∑ f, (τ f).support.card) * X^n) := s1.trans (by gcongr)
    _ ≤ 2^(Q * B.card * n) * ((rat t (2*Q) L)^(Fintype.card F * n) *
        (Z q R C π (fun _ => t) / (1-t)^(Q*B.card))^n) := by
          gcongr; norm_num
    _ = _ := by
          rw [div_pow, div_pow, ← pow_mul]; ring

end Cov
end LiftStep

end PartG

section PartH
open Finset

namespace LiftStep

section Graph
variable {F : Type} [Fintype F] [DecidableEq F]
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Closed walks of length `2(j+1)`. -/
def Cl (r : F → V) (c : F → W) (j : ℕ) : Finset ((Fin (j+1) → F) × (Fin (j+1) → F)) :=
  univ.filter fun w => ∀ i, c (w.1 i) = c (w.2 i) ∧ r (w.2 i) = r (w.1 (i+1))

/-- crossing parity -/
def par (U : Finset F) {j : ℕ} (w : (Fin (j+1) → F) × (Fin (j+1) → F)) : ZMod 2 :=
  ∑ i, ((if w.1 i ∈ U then 1 else 0) + if w.2 i ∈ U then 1 else 0)

/-- number of short closed walks -/
def cnt (r : F → V) (c : F → W) (L : ℕ) : ℕ := ∑ j ∈ range L, (Cl r c j).card

/-- edges crossed oddly by a short closed walk -/
def bad (r : F → V) (c : F → W) (L : ℕ) : Finset F :=
  univ.filter fun f => ∃ j ∈ range L, ∃ w ∈ Cl r c j, par {f} w = 1

lemma cover_walks (r : F → V) (c : F → W) (π : Equiv.Perm F) (U : Finset F) (j : ℕ) :
    (Cl (fun x : F × Bool => (r x.1, x.2)) (fun x : F × Bool => (c (π x.1), dbl U x.1 x.2)) j).card
      ≤ 2 * ((Cl r (c ∘ π) j).filter fun w => par U w = 0).card := by
  set β : Bool → ZMod 2 := fun b => if b then 1 else 0
  have hβ : Function.Injective β := by decide
  have hd : ∀ f b, β (dbl U f b) = β b + if f ∈ U then 1 else 0 := by
    intro f b; unfold dbl; split_ifs <;> cases b <;> simp [β] <;> decide
  have e2 : 2 * ((Cl r (c ∘ π) j).filter fun w => par U w = 0).card
      = (((Cl r (c ∘ π) j).filter fun w => par U w = 0) ×ˢ (univ : Finset Bool)).card := by
    rw [card_product, card_univ, Fintype.card_bool, mul_comm]
  rw [e2]
  have fac : ∀ w ∈ Cl (fun x : F × Bool => (r x.1, x.2))
      (fun x : F × Bool => (c (π x.1), dbl U x.1 x.2)) j, ∀ i,
      c (π (w.1 i).1) = c (π (w.2 i).1) ∧ r (w.2 i).1 = r (w.1 (i+1)).1 ∧
      (w.2 i).2 = (w.1 (i+1)).2 ∧
      β (w.1 (i+1)).2 = β (w.1 i).2 + ((if (w.1 i).1 ∈ U then 1 else 0) + if (w.2 i).1 ∈ U then 1 else 0) := by
    intro w hw i
    have := (mem_filter.mp hw).2 i
    simp only [Prod.mk.injEq] at this
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := this
    refine ⟨h1, h3, h4, ?_⟩
    have e := congrArg β h2
    rw [hd, hd, h4] at e
    have two : ∀ x : ZMod 2, x + x = 0 := by decide
    linear_combination -e - two (if (w.2 i).1 ∈ U then 1 else 0)
  refine card_le_card_of_injOn
    (fun w => ((fun i => (w.1 i).1, fun i => (w.2 i).1), (w.1 0).2)) ?_ ?_
  · intro w hw
    have hf := fac w hw
    simp only [coe_product, Set.mem_prod, coe_filter, Set.mem_setOf_eq, coe_univ, Set.mem_univ, and_true]
    refine ⟨mem_filter.mpr ⟨mem_univ _, fun i => ⟨(hf i).1, (hf i).2.1⟩⟩, ?_⟩
    unfold par
    have : ∀ i, ((if (w.1 i).1 ∈ U then (1 : ZMod 2) else 0) + if (w.2 i).1 ∈ U then 1 else 0)
        = β (w.1 (i+1)).2 - β (w.1 i).2 := fun i => by rw [(hf i).2.2.2]; ring
    simp only [this, sum_sub_distrib]
    rw [sub_eq_zero]
    exact Equiv.sum_comp (Equiv.addRight (1 : Fin (j+1))) (fun i => β (w.1 i).2)
  · intro w hw w' hw' h
    have hf := fac w hw
    have hf' := fac w' hw'
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h1 := fun i => congrFun h1 i
    have h2 := fun i => congrFun h2 i
    have key : ∀ n : ℕ, ∀ hn : n < j+1, (w.1 ⟨n, hn⟩).2 = (w'.1 ⟨n, hn⟩).2 := by
      intro n
      induction n with
      | zero => intro _; exact h3
      | succ n ih =>
        intro hn
        have e : (⟨n+1, hn⟩ : Fin (j+1)) = ⟨n, by omega⟩ + 1 := by
          ext; rw [Fin.val_add_one_of_lt]; rw [Fin.lt_def]; simp; omega
        rw [e]
        apply hβ
        rw [(hf _).2.2.2, (hf' _).2.2.2, ih (by omega)]
        have a1 := h1 ⟨n, by omega⟩
        have a2 := h2 ⟨n, by omega⟩
        rw [a1, a2]
    refine Prod.ext (funext fun i => Prod.ext (h1 i) (key i.1 i.2))
      (funext fun i => Prod.ext (h2 i) ?_)
    rw [(hf i).2.2.1, (hf' i).2.2.1]; exact key _ _

lemma near_trans {r : F → V} {c : F → W} {n m : ℕ} {x y z : F} (h : near r c n x y)
    (h' : near r c m y z) : near r c (n+m) x z := by
  obtain ⟨p, p0, pn, hp⟩ := h
  obtain ⟨p', p0', pn', hp'⟩ := h'
  refine ⟨fun i => if i ≤ n then p i else p' (i-n), by simpa using p0, ?_, ?_⟩
  · by_cases h : m = 0
    · subst h; simp; rw [pn, ← p0', pn']
    · simp [h, pn']
  · intro i hi
    beta_reduce
    rcases lt_trichotomy i n with h | h | h
    · rw [if_pos h.le, if_pos (show i+1 ≤ n from h)]; exact hp i h
    · subst h
      rw [if_pos le_rfl, if_neg (by omega), pn, ← p0', show i+1-i = 0+1 by omega]
      exact hp' 0 (by omega)
    · rw [if_neg (by omega), if_neg (by omega), show i+1-n = (i-n)+1 by omega]
      exact hp' _ (by omega)

lemma walk_near {r : F → V} {c : F → W} {j : ℕ} {w} (hw : w ∈ Cl r c j) :
    ∀ n : ℕ, ∀ hn : n < j+1, near r c (2*n) (w.1 0) (w.1 ⟨n, hn⟩) ∧ near r c (2*n+1) (w.1 0) (w.2 ⟨n, hn⟩) := by
  have hw := (mem_filter.mp hw).2
  have one : ∀ x y, adj r c x y → near r c 1 x y := fun x y h =>
    ⟨fun i => if i = 0 then x else y, rfl, rfl, fun i hi => by
      obtain rfl : i = 0 := by omega
      simpa using h⟩
  intro n
  induction n with
  | zero =>
    intro hn
    exact ⟨⟨fun _ => w.1 0, rfl, rfl, by simp⟩, one _ _ (Or.inr (hw 0).1)⟩
  | succ n ih =>
    intro hn
    have e : (⟨n+1, hn⟩ : Fin (j+1)) = ⟨n, by omega⟩ + 1 := by
      ext; rw [Fin.val_add_one_of_lt]; rw [Fin.lt_def]; simp; omega
    have a1 : near r c (2*(n+1)) (w.1 0) (w.1 ⟨n+1, hn⟩) := by
      have := near_trans (ih (by omega)).2 (one _ (w.1 ⟨n+1, hn⟩) (Or.inl (by rw [e]; exact (hw _).2)))
      exact this
    exact ⟨a1, near_trans a1 (one _ _ (Or.inr (hw _).1))⟩

lemma walk_near' {r : F → V} {c : F → W} {L j : ℕ} (hj : j < L) {w} (hw : w ∈ Cl r c j) {x y : F}
    (hx : (∃ i, w.1 i = x) ∨ ∃ i, w.2 i = x) (hy : (∃ i, w.1 i = y) ∨ ∃ i, w.2 i = y) :
    near r c (4*L) x y := by
  have : ∀ x, ((∃ i, w.1 i = x) ∨ ∃ i, w.2 i = x) → near r c (2*L) (w.1 0) x := by
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact near_mono (by have := i.2; omega) (walk_near hw i.1 i.2).1
    · exact near_mono (by have := i.2; omega) (walk_near hw i.1 i.2).2
  exact near_mono (by omega) (near_trans (near_symm (this x hx)) (this y hy))

lemma par_ne {U : Finset F} {j : ℕ} {w : (Fin (j+1) → F) × (Fin (j+1) → F)} (h : par U w ≠ 0) :
    ∃ u ∈ U, (∃ i, w.1 i = u) ∨ ∃ i, w.2 i = u := by
  by_contra hc
  push Not at hc
  apply h
  unfold par
  refine sum_eq_zero fun i _ => ?_
  rw [if_neg fun h => (hc _ h).1 i rfl, if_neg fun h => (hc _ h).2 i rfl, add_zero]

/-- crossing far apart bad edges destroys many closed walks -/
theorem cnt_dbl (r : F → V) (c : F → W) (π : Equiv.Perm F) (L : ℕ) (U : Finset F)
    (hU : U ⊆ bad r (c ∘ π) L) (hf : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ¬ near r (c ∘ π) (4*L) u v) :
    cnt (fun x : F × Bool => (r x.1, x.2)) (fun x : F × Bool => (c (π x.1), dbl U x.1 x.2)) L + 2 * U.card
      ≤ 2 * cnt r (c ∘ π) L := by
  classical
  have h1 : U.card ≤ ∑ j ∈ range L, ((Cl r (c ∘ π) j).filter fun w => ¬ par U w = 0).card := by
    rw [← card_sigma (range L) (fun j => (Cl r (c ∘ π) j).filter fun w => ¬ par U w = 0)]
    have ch : ∀ u ∈ U, ∃ j ∈ range L, ∃ w ∈ Cl r (c ∘ π) j, par {u} w = 1 := fun u hu =>
      (mem_filter.mp (hU hu)).2
    choose! J hJ w' hw' hp' using ch
    have mem1 : ∀ u ∈ U, (∃ i, (w' u).1 i = u) ∨ ∃ i, (w' u).2 i = u := by
      intro u hu
      obtain ⟨x, hx, h⟩ := par_ne (U := {u}) (w := w' u) (by rw [hp' u hu]; decide)
      rw [mem_singleton] at hx; rwa [hx] at h
    refine card_le_card_of_injOn (fun u => ⟨J u, w' u⟩) ?_ ?_
    · intro u hu
      have hu : u ∈ U := hu
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe]
      refine ⟨hJ u hu, mem_filter.mpr ⟨hw' u hu, ?_⟩⟩
      have : par U (w' u) = par {u} (w' u) := by
        have m : ∀ x, ((∃ i, (w' u).1 i = x) ∨ ∃ i, (w' u).2 i = x) → (x ∈ U ↔ x ∈ ({u} : Finset F)) := by
          intro x hx
          rw [mem_singleton]
          constructor
          · intro hxU
            by_contra hne
            exact hf u hu x hxU (Ne.symm hne)
              (walk_near' (mem_range.mp (hJ u hu)) (hw' u hu) (mem1 u hu) hx)
          · rintro rfl; exact hu
        unfold par
        refine sum_congr rfl fun i _ => ?_
        simp only [m _ (Or.inl ⟨i, rfl⟩), m _ (Or.inr ⟨i, rfl⟩)]
      rw [this, hp' u hu]; decide
    · intro u hu v hv h
      have hu : u ∈ U := hu
      have hv : v ∈ U := hv
      by_contra hne
      set App : (Σ j : ℕ, (Fin (j+1) → F) × (Fin (j+1) → F)) → F → Prop :=
        fun s x => (∃ i, s.2.1 i = x) ∨ ∃ i, s.2.2 i = x
      have a1 : App ⟨J u, w' u⟩ v := by
        have : App ⟨J v, w' v⟩ v := mem1 v hv
        have h : (⟨J u, w' u⟩ : Σ j : ℕ, (Fin (j+1) → F) × (Fin (j+1) → F)) = ⟨J v, w' v⟩ := h
        rwa [h]
      exact hf u hu v hv hne (walk_near' (mem_range.mp (hJ u hu)) (hw' u hu) (mem1 u hu) a1)
  unfold cnt
  have h2 : ∀ j ∈ range L, (Cl (fun x : F × Bool => (r x.1, x.2))
      (fun x : F × Bool => (c (π x.1), dbl U x.1 x.2)) j).card
      ≤ 2 * ((Cl r (c ∘ π) j).filter fun w => par U w = 0).card := fun j _ => cover_walks r c π U j
  have h3 : ∑ j ∈ range L, (Cl r (c ∘ π) j).card
      = ∑ j ∈ range L, ((Cl r (c ∘ π) j).filter fun w => par U w = 0).card
        + ∑ j ∈ range L, ((Cl r (c ∘ π) j).filter fun w => ¬ par U w = 0).card := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => (card_filter_add_card_filter_not _).symm
  have h4 := sum_le_sum h2
  rw [← mul_sum] at h4
  omega

/-- Far apart subsets are large. -/
lemma exists_far (r : F → V) (c : F → W) {Δ : ℕ} (hr : ∀ v, (univ.filter fun f => r f = v).card ≤ Δ)
    (hc : ∀ v, (univ.filter fun f => c f = v).card ≤ Δ) (n : ℕ) (B : Finset F) :
    ∃ U ⊆ B, (∀ u ∈ U, ∀ v ∈ U, u ≠ v → ¬ near r c n u v) ∧ B.card ≤ U.card * (2*Δ)^n := by
  classical
  obtain ⟨U, hU, hmax⟩ := exists_max_image
    (B.powerset.filter fun U => ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ¬ near r c n u v) card ⟨∅, by simp⟩
  rw [mem_filter, mem_powerset] at hU
  refine ⟨U, hU.1, hU.2, ?_⟩
  have : B ⊆ U.biUnion fun u => univ.filter fun y => near r c n u y := by
    intro b hb
    rw [mem_biUnion]
    by_cases hbU : b ∈ U
    · exact ⟨b, hbU, mem_filter.mpr ⟨mem_univ _, ⟨fun _ => b, rfl, rfl, fun _ _ => Or.inl rfl⟩⟩⟩
    by_contra hcon
    push Not at hcon
    have hcon : ∀ u ∈ U, ¬ near r c n u b := fun u hu h => hcon u hu (mem_filter.mpr ⟨mem_univ _, h⟩)
    have := hmax (insert b U) (by
      rw [mem_filter, mem_powerset]
      refine ⟨insert_subset hb hU.1, ?_⟩
      intro u hu v hv huv
      rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
      · exact absurd rfl huv
      · exact fun h => hcon v hv' (near_symm h)
      · exact hcon u hu'
      · exact hU.2 u hu' v hv' huv)
    rw [card_insert_of_notMem hbU] at this; omega
  exact (card_le_card this).trans (card_biUnion_le_card_mul _ _ _ fun u _ => near_card hr hc u n)

/-- Away from bad edges covers are trivial on small sets. -/
theorem triv_of_bad (r : F → V) (c : F → W) (π : Equiv.Perm F) (N : Type) [Fintype N] [DecidableEq N]
    (L : ℕ) : Triv r c π N L (bad r (c ∘ π) L) := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty => intro _ _ τ; exact ⟨1, 1, by simp⟩
  | insert f T hfT ih =>
    intro hd hcard τ
    rw [card_insert_of_notMem hfT] at hcard
    rw [disjoint_insert_left] at hd
    obtain ⟨g, h, hgh⟩ := ih hd.2 (by omega) τ
    set step : V → V → Prop := fun v v' => ∃ x ∈ T, ∃ y ∈ T, r x = v ∧ c (π x) = c (π y) ∧ r y = v'
    set A : Set V := {v | Relation.ReflTransGen step (r f) v}
    set A' : Set W := {w | ∃ x ∈ T, r x ∈ A ∧ c (π x) = w}
    have hf' : c (π f) ∉ A' := by
      rintro ⟨x, hxT, hxA, hxf⟩
      obtain ⟨n, hn, p, p0, pn, hp⟩ := chain_short step (T.image r)
        (fun a b ⟨_, _, y, hy, _, _, h⟩ => mem_image.mpr ⟨y, hy, h⟩) hxA
      have hn : n ≤ T.card := hn.trans card_image_le
      haveI : Nonempty F := ⟨f⟩
      choose! X hX Y hY h1 h2 h3 using hp
      apply hd.1
      refine mem_filter.mpr ⟨mem_univ _, n, mem_range.mpr (by omega),
        (fun i => if i.1 < n then X i.1 else x, fun i => if i.1 < n then Y i.1 else f), ?_, ?_⟩
      · refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
        by_cases hi : i.1 < n
        · have e : (i+1).1 = i.1+1 := by
            rw [Fin.val_add_one_of_lt]; rw [Fin.lt_def]; simpa using hi
          simp only [hi, ↓reduceIte, Function.comp, e]
          refine ⟨h2 _ hi, ?_⟩
          split_ifs with h4
          · rw [h3 _ hi, h1 _ h4]
          · rw [h3 _ hi, show i.1+1 = n by have := i.2; omega, pn]
        · have e0 : i = Fin.last n := by ext; have := i.2; simp; omega
          have e : i + 1 = 0 := by rw [e0]; simp
          simp only [hi, ↓reduceIte, Function.comp, e, Fin.val_zero]
          refine ⟨hxf, ?_⟩
          split_ifs with h4
          · rw [h1 _ h4, p0]
          · rw [← p0, ← pn, show n = 0 by omega]
      · unfold par
        have hxf' : x ≠ f := by rintro rfl; exact hfT hxT
        rw [sum_eq_single (Fin.last n)]
        · simp [hxf']
        · intro i _ hi
          have hi : i.1 < n := by
            have := i.2
            rcases Nat.lt_or_ge i.1 n with h | h
            · exact h
            · exact absurd (by ext; simp; omega) hi
          have a1 : X i.1 ≠ f := by intro h; exact hfT (h ▸ hX _ hi)
          have a2 : Y i.1 ≠ f := by intro h; exact hfT (h ▸ hY _ hi)
          simp [hi, a1, a2]
        · simp
    set κ := h (c (π f)) * τ f * (g (r f))⁻¹
    refine ⟨fun v => if v ∈ A then κ * g v else g v, fun w => if w ∈ A' then κ * h w else h w, ?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · have : r x ∈ A := Relation.ReflTransGen.refl
      simp only [this, hf', ↓reduceIte, κ]; group
    · by_cases hxA : r x ∈ A
      · have : c (π x) ∈ A' := ⟨x, hx, hxA, rfl⟩
        simp only [hxA, this, ↓reduceIte, hgh x hx, mul_assoc]
      · have : c (π x) ∉ A' := by
          rintro ⟨y, hy, hyA, hyx⟩
          exact hxA (Relation.ReflTransGen.tail hyA ⟨y, hy, x, hx, rfl, hyx, rfl⟩)
        simp only [hxA, this, ↓reduceIte, hgh x hx]

end Graph
end LiftStep

end PartH

section PartI
open Finset

namespace LiftStep

/-- A finite bipartite system, with parameters bounding its local complexity. `m` is its size. -/
structure Sys (a Q Δ : ℕ) (κ : ℝ) : Type 1 where
  F : Type
  V : Type
  W : Type
  [iF : Fintype F]
  [dF : DecidableEq F]
  [iV : Fintype V]
  [dV : DecidableEq V]
  [iW : Fintype W]
  [dW : DecidableEq W]
  q : F → ℕ
  R : (F → ℕ) → ℝ
  C : (F → ℕ) → ℝ
  r : F → V
  c : F → W
  π : Equiv.Perm F
  m : ℕ
  hm : 0 < m
  hF : Fintype.card F ≤ a * m
  hQ : ∀ f, q f ≤ Q
  hr : ∀ v, (univ.filter fun f => r f = v).card ≤ Δ
  hc : ∀ v, (univ.filter fun f => c (π f) = v).card ≤ Δ
  hπ : ∀ f, q (π f) = q f
  lR : Loc r R
  lC : Loc c C
  nR : NV q R
  nC : NV q C
  sR : Sup q R
  sC : Sup q C
  z0 : κ ^ m ≤ Z q R C π (fun _ => (0:ℝ))

instance {a Q Δ : ℕ} {κ : ℝ} (S : Sys a Q Δ κ) : Fintype S.F := S.iF
instance {a Q Δ : ℕ} {κ : ℝ} (S : Sys a Q Δ κ) : DecidableEq S.F := S.dF
instance {a Q Δ : ℕ} {κ : ℝ} (S : Sys a Q Δ κ) : Fintype S.V := S.iV
instance {a Q Δ : ℕ} {κ : ℝ} (S : Sys a Q Δ κ) : DecidableEq S.V := S.dV
instance {a Q Δ : ℕ} {κ : ℝ} (S : Sys a Q Δ κ) : Fintype S.W := S.iW
instance {a Q Δ : ℕ} {κ : ℝ} (S : Sys a Q Δ κ) : DecidableEq S.W := S.dW

variable {a Q Δ : ℕ} {κ : ℝ}

/-- partition function at uniform noise -/
noncomputable def Sys.Zt (S : Sys a Q Δ κ) (t : ℝ) : ℝ := Z S.q S.R S.C S.π (fun _ => t)

lemma Sys.Zt_pos (S : Sys a Q Δ κ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : 0 < S.Zt t :=
  Z_pos S.sR S.sC S.hπ (fun _ => h0) (fun _ => h1)

/-- covers -/
def Sys.cov (S : Sys a Q Δ κ) (hκ : 0 < κ) (N : Type) [Fintype N] [DecidableEq N] [Nonempty N]
    (τ : S.F → Equiv.Perm N) : Sys a Q Δ κ where
  F := S.F × N
  V := S.V × N
  W := S.W × N
  q := qc N S.q
  R := Rc N S.R
  C := Rc N S.C
  r := fun x => (S.r x.1, x.2)
  c := fun x => (S.c x.1, x.2)
  π := cv S.π τ
  m := S.m * Fintype.card N
  hm := Nat.mul_pos S.hm Fintype.card_pos
  hF := by rw [Fintype.card_prod, ← mul_assoc]; exact Nat.mul_le_mul_right _ S.hF
  hQ := fun x => S.hQ x.1
  hr := by
    rintro ⟨v, i⟩
    refine (card_le_card_of_injOn Prod.fst ?_ ?_).trans (S.hr v)
    · rintro ⟨f, j⟩ h; simp at h ⊢; exact h.1
    · rintro ⟨f, j⟩ h ⟨f', j'⟩ h' e; simp at h h' e ⊢; exact ⟨e, h.2.trans h'.2.symm⟩
  hc := by
    rintro ⟨v, i⟩
    refine (card_le_card_of_injOn Prod.fst ?_ ?_).trans (S.hc v)
    · rintro ⟨f, j⟩ h; simp at h ⊢; exact h.1
    · rintro ⟨f, j⟩ h ⟨f', j'⟩ h' e
      simp at h h' e ⊢; subst e
      exact ⟨rfl, (τ f).injective (h.2.trans h'.2.symm)⟩
  hπ := cv_q S.hπ τ
  lR := S.lR.cover
  lC := S.lC.cover
  nR := S.nR.cover
  nC := S.nC.cover
  sR := S.sR.cover
  sC := S.sC.cover
  z0 := by
    have e1 : Z (qc N S.q) (Rc N S.R) (Rc N S.C) (cv S.π τ) (fun _ => (0:ℝ))
        = (Z S.q S.R S.C S.π (fun _ => (0:ℝ)))^(Fintype.card N) := by
      have h2 := Z_block (N := N) S.q S.R S.C (fun _ => S.π) (fun _ => (0:ℝ))
      rw [prod_const, card_univ] at h2
      rw [← h2]
      apply Complex.ofReal_injective
      rw [Z_ofReal, Z_ofReal]
      exact Z_irrel (π' := bl fun _ => S.π) (cv_q S.hπ τ) (fun x => S.hπ x.1) fun x hx => absurd (by simp) hx
    rw [e1, pow_mul]
    exact pow_le_pow_left₀ (pow_pos hκ _).le S.z0 _

/-- bad edges of a system -/
def Sys.Bad (S : Sys a Q Δ κ) (L : ℕ) : Finset S.F := bad S.r (S.c ∘ S.π) L

/-- closed walk count -/
def Sys.Cnt (S : Sys a Q Δ κ) (L : ℕ) : ℕ := cnt S.r (S.c ∘ S.π) L

theorem exists_thin (hκ : 0 < κ) (P : Sys a Q Δ κ → Prop)
    (hP : ∀ (S : Sys a Q Δ κ) (τ : S.F → Equiv.Perm Bool), P S → P (S.cov hκ Bool τ))
    (G : Sys a Q Δ κ) (hG : P G) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (L : ℕ) {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) :
    ∃ H : Sys a Q Δ κ, P H ∧
      Real.log (H.Zt t) / H.m ≤ (Real.log (G.Zt t) + δ * G.Cnt L) / G.m ∧
      ((H.Bad L).card : ℝ) ≤ η * H.m := by
  set Φ : Sys a Q Δ κ → ℝ := fun S => (Real.log (S.Zt t) + δ * S.Cnt L) / S.m
  obtain ⟨n0, hn0⟩ := rat_lim h0 h1 (4*Q) hδ
  set n := max n0 (4*L)
  have hrat : Real.log (rat t (4*Q) n) ≤ δ := by
    have := hn0 n (le_max_left _ _)
    have h2 := rat_ge h0 h1 (4*Q) n
    have h3 := Real.log_le_sub_one_of_pos (show 0 < rat t (4*Q) n by linarith)
    linarith
  have h1t : 0 < 1 - t := by linarith
  -- lower bound
  have low : ∀ S : Sys a Q Δ κ, Q * a * Real.log (1-t) + Real.log κ ≤ Φ S := by
    intro S
    have hm : (0:ℝ) < S.m := by exact_mod_cast S.hm
    have h2 := (off_bounds S.hπ S.nR S.nC h1 (t := fun _ => (t:ℂ))
      (fun _ => by rw [Complex.norm_real, Real.norm_of_nonneg h0.le]) univ).2
    have e1 : off (univ : Finset S.F) (fun _ => (t:ℂ)) = fun _ => ((0:ℝ):ℂ) := by funext f; simp [off]
    rw [e1, ← Z_ofReal, ← Z_ofReal, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ Z S.q S.R S.C S.π (fun _ => t) from (S.Zt_pos h0.le h1).le),
      Real.norm_of_nonneg (Z_pos S.sR S.sC S.hπ (fun _ => le_rfl) (fun _ => zero_lt_one)).le] at h2
    have h3 : (1-t)^(Q*(a*S.m)) * κ^S.m ≤ S.Zt t := by
      refine le_trans ?_ h2
      gcongr ?_ * ?_
      · apply pow_le_pow_of_le_one h1t.le (by linarith)
        refine (sum_le_card_nsmul _ _ Q fun x _ => S.hQ x).trans ?_
        rw [smul_eq_mul, mul_comm, card_univ]; exact Nat.mul_le_mul_left _ S.hF
      · exact S.z0
    have h4 := Real.log_le_log (by positivity) h3
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h4
    push_cast at h4
    simp only [Φ]
    rw [le_div_iff₀ hm]
    have : 0 ≤ δ * S.Cnt L := by positivity
    nlinarith
  set X : Set ℝ := {x | ∃ S, P S ∧ Φ S ≤ Φ G ∧ Φ S = x}
  have hXne : X.Nonempty := ⟨Φ G, G, hG, le_rfl, rfl⟩
  have hXb : BddBelow X := ⟨_, by rintro x ⟨S, _, _, rfl⟩; exact low S⟩
  set D : ℝ := ((2*Δ)^n : ℕ) + 1
  have hD : 0 < D := by positivity
  obtain ⟨x, ⟨H, hPH, hHG, rfl⟩, hx⟩ := exists_lt_of_csInf_lt hXne
    (show sInf X < sInf X + η * δ / (2*D) by have : 0 < η * δ / (2*D) := by positivity
                                             linarith)
  have hm : (0:ℝ) < H.m := by exact_mod_cast H.hm
  refine ⟨H, hPH, le_trans ?_ hHG, ?_⟩
  · simp only [Φ]; gcongr
    have : 0 ≤ δ * H.Cnt L := by positivity
    linarith
  obtain ⟨U, hUB, hUf, hUc⟩ := exists_far H.r (H.c ∘ H.π) H.hr H.hc n (H.Bad L)
  set H' := H.cov hκ Bool (dbl U)
  have c1 := cross_all H.lR H.lC H.hπ H.nR H.nC H.sR H.sC H.hQ h0 h1 U hUf
  have c1' : H'.Zt t ≤ (rat t (4*Q) n)^U.card * (H.Zt t)^2 := c1
  have c2 := cnt_dbl H.r H.c H.π L U hUB fun u hu v hv huv h =>
    hUf u hu v hv huv (near_mono (le_max_right _ _) h)
  have c2' : H'.Cnt L + 2 * U.card ≤ 2 * H.Cnt L := c2
  have c2'' : (H'.Cnt L : ℝ) + 2 * U.card ≤ 2 * H.Cnt L := by exact_mod_cast c2'
  have hZ := H.Zt_pos h0.le h1
  have hZ' := H'.Zt_pos h0.le h1
  have hrp : 0 < rat t (4*Q) n := by have := rat_ge h0 h1 (4*Q) n; linarith
  have c3 := Real.log_le_log hZ' c1'
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at c3
  push_cast at c3
  have hm' : (H'.m : ℝ) = 2 * H.m := by
    have : H'.m = H.m * Fintype.card Bool := rfl
    rw [this, Fintype.card_bool]; push_cast; ring
  have hΦ : Φ H' ≤ Φ H - δ * U.card / (2 * H.m) := by
    simp only [Φ]
    rw [hm', div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    have key : Real.log (H'.Zt t) + δ * H'.Cnt L ≤ 2 * (Real.log (H.Zt t) + δ * H.Cnt L) - δ * U.card := by
      have e1 : (U.card:ℝ) * Real.log (rat t (4*Q) n) ≤ U.card * δ := by gcongr
      have e2 : δ * (H'.Cnt L + 2 * U.card) ≤ δ * (2 * H.Cnt L) := by gcongr
      linarith
    have : (Real.log (H'.Zt t) + δ * H'.Cnt L) * (H.m * (2 * H.m))
        ≤ (2 * (Real.log (H.Zt t) + δ * H.Cnt L) - δ * U.card) * (H.m * (2 * H.m)) := by gcongr
    linarith
  have hU0 : 0 ≤ δ * U.card / (2 * H.m) := by positivity
  have hin : sInf X ≤ Φ H' := csInf_le hXb ⟨H', hP H _ hPH, by linarith, rfl⟩
  have h5 : δ * U.card / (2 * H.m) ≤ η * δ / (2*D) := by linarith
  have h6 : (U.card : ℝ) * D ≤ η * H.m := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h5
    have : δ * (U.card * D) ≤ δ * (η * H.m) := by linarith
    exact le_of_mul_le_mul_left this hδ
  have h7 : ((H.Bad L).card : ℝ) ≤ U.card * ((2*Δ)^n : ℕ) := by exact_mod_cast hUc
  refine h7.trans (le_trans ?_ h6)
  gcongr; simp [D]

end LiftStep

end PartI

section PartJ
open Finset

namespace LiftStep

section Count
variable {N ι : Type} [Fintype N] [DecidableEq N] [DecidableEq ι]

/-- fibre size -/
def fb (x : N → ι) (i : ι) : ℕ := (univ.filter fun a => x a = i).card

/-- product of factorials of the fibre sizes -/
def af (x : N → ι) : ℕ := ∏ i ∈ univ.image x, (fb x i).factorial

lemma af_pos (x : N → ι) : 0 < af x := prod_pos fun _ _ => Nat.factorial_pos _

lemma stab_card (x : N → ι) : (univ.filter fun σ : Equiv.Perm N => x ∘ σ = x).card = af x := by
  rw [← Fintype.card_subtype, DomMulAct.stabilizer_card']
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.card_subtype]; rfl

lemma coset_card {x X : N → ι} (τ : Equiv.Perm N) (h : x ∘ τ = X) :
    (univ.filter fun σ : Equiv.Perm N => x ∘ σ = X).card = af x := by
  rw [← stab_card]
  refine card_bij' (fun σ _ => σ * τ⁻¹) (fun σ _ => σ * τ) ?_ ?_ ?_ ?_
  · intro σ hσ
    have hσ := (mem_filter.mp hσ).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    funext a
    have h1 := congrFun hσ (τ⁻¹ a)
    have h2 := congrFun h (τ⁻¹ a)
    simp only [Function.comp, Equiv.Perm.mul_apply] at h1 h2 ⊢
    rw [h1, ← h2]; simp
  · intro σ hσ
    have hσ := (mem_filter.mp hσ).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    funext a
    have h1 := congrFun hσ (τ a)
    have h2 := congrFun h a
    simp only [Function.comp, Equiv.Perm.mul_apply] at h1 h2 ⊢
    rw [h1, h2]
  · intro σ _; simp
  · intro σ _; simp

lemma coset_le (x X : N → ι) : (univ.filter fun σ : Equiv.Perm N => x ∘ σ = X).card ≤ af x := by
  rcases (univ.filter fun σ : Equiv.Perm N => x ∘ σ = X).eq_empty_or_nonempty with h | ⟨τ, hτ⟩
  · rw [h]; simp
  · exact (coset_card τ (mem_filter.mp hτ).2).le

lemma exists_match {x y : N → ι} (h : ∀ i, fb x i = fb y i) : ∃ τ : Equiv.Perm N, y ∘ τ = x := by
  have e : ∀ i, Nonempty ({a // x a = i} ≃ {a // y a = i}) := fun i =>
    Fintype.card_eq.mp (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact h i)
  exact ⟨Equiv.ofFiberEquiv fun i => (e i).some, funext fun a => Equiv.ofFiberEquiv_map _ a⟩

lemma fb_comp (x : N → ι) (σ : Equiv.Perm N) (i) : fb (x ∘ σ) i = fb x i := by
  unfold fb
  refine card_bij' (fun a _ => σ a) (fun a _ => σ.symm a) ?_ ?_ ?_ ?_ <;> simp

lemma avg_le (x : N → ι) (T : Finset (N → ι)) (hT : ∀ σ : Equiv.Perm N, x ∘ σ ∈ T)
    (g : (N → ι) → ℝ) (hg : ∀ X, 0 ≤ g X) :
    ∑ σ : Equiv.Perm N, g (x ∘ σ) ≤ af x * ∑ X ∈ T, g X := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := T) (g := fun σ : Equiv.Perm N => x ∘ σ)
    (fun σ _ => hT σ), mul_sum]
  refine sum_le_sum fun X _ => ?_
  rw [sum_congr rfl fun σ hσ => by rw [(mem_filter.mp hσ).2], sum_const, nsmul_eq_mul]
  have : ((univ.filter fun σ : Equiv.Perm N => x ∘ σ = X).card : ℝ) ≤ af x := by
    exact_mod_cast coset_le x X
  exact mul_le_mul_of_nonneg_right this (hg X)

lemma sum_fb (x : N → ι) : ∑ i ∈ univ.image x, fb x i = Fintype.card N := by
  rw [← card_univ, card_eq_sum_card_image x univ]; rfl

lemma prod_fb (x : N → ι) (φ : ι → ℝ) : ∏ a, φ (x a) = ∏ i ∈ univ.image x, φ i ^ fb x i :=
  prod_comp φ x

/-- multinomial probabilities are at most one -/
lemma multi_le [Nonempty N] (x : N → ι) :
    ((Fintype.card N).factorial : ℝ) * ∏ a, ((fb x (x a) : ℝ) / Fintype.card N) ≤ af x := by
  set n := Fintype.card N
  have hn : (0:ℝ) < n := by exact_mod_cast Fintype.card_pos
  rw [prod_fb x fun i => (fb x i : ℝ) / n]
  have h1 := sum_pow_eq_sum_piAntidiag (univ.image x) (fun i => (fb x i : ℝ) / n) n
  have h0 : ∑ i ∈ univ.image x, (fb x i : ℝ) / n = 1 := by
    rw [← sum_div, div_eq_one_iff_eq hn.ne']; exact_mod_cast sum_fb x
  rw [h0, one_pow] at h1
  set k : ι → ℕ := fun i => if i ∈ univ.image x then fb x i else 0
  have hk : k ∈ piAntidiag (univ.image x) n := by
    rw [mem_piAntidiag]
    refine ⟨?_, fun i hi => by by_contra h; exact hi (if_neg h)⟩
    refine Eq.trans ?_ (sum_fb x); exact sum_congr rfl fun i hi => by simp only [k, hi, ↓reduceIte]
  have h2 := single_le_sum (f := fun k : ι → ℕ => (Nat.multinomial (univ.image x) k : ℝ) *
    ∏ i ∈ univ.image x, ((fb x i : ℝ) / n)^k i) (fun k _ => by positivity) hk
  rw [← h1] at h2
  have h3 : ∏ i ∈ univ.image x, ((fb x i : ℝ) / n)^k i = ∏ i ∈ univ.image x, ((fb x i : ℝ) / n)^fb x i :=
    prod_congr rfl fun i hi => by simp only [k, hi, ↓reduceIte]
  have h4 : af x * Nat.multinomial (univ.image x) k = n.factorial := by
    have := Nat.multinomial_spec (univ.image x) k
    have e1 : ∏ i ∈ univ.image x, (k i).factorial = af x :=
      prod_congr rfl fun i hi => by simp only [k, hi, ↓reduceIte]
    have e2 : ∑ i ∈ univ.image x, k i = n := (mem_piAntidiag.mp hk).1
    rw [e1, e2] at this; exact this
  beta_reduce at h2
  rw [h3] at h2
  have h5 : (0:ℝ) < af x := by exact_mod_cast af_pos x
  calc _ = (af x : ℝ) * (Nat.multinomial (univ.image x) k * ∏ i ∈ univ.image x, ((fb x i : ℝ) / n)^fb x i) := by
        rw [← h4]; push_cast; ring
    _ ≤ af x * 1 := by gcongr
    _ = _ := mul_one _

lemma fact_upper (c : ℕ) (hc : 0 < c) : (c.factorial : ℝ) ≤ c * Real.exp 1 * (c / Real.exp 1)^c := by
  induction c, hc using Nat.le_induction with
  | base => simp
  | succ c hc ih =>
    have hc0 : (0:ℝ) < c := by exact_mod_cast hc
    have he := Real.exp_pos 1
    -- (1+1/c)^(c+1) ≥ e
    have key : Real.exp 1 * (c:ℝ)^(c+1) ≤ ((c:ℝ)+1)^(c+1) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < ((c:ℝ)+1)/c by positivity)
      have h2 : 1 ≤ ((c:ℝ)+1) * Real.log (((c:ℝ)+1)/c) := by
        have : 1 - (((c:ℝ)+1)/c)⁻¹ = 1/((c:ℝ)+1) := by field_simp; ring
        rw [this, div_le_iff₀ (by positivity)] at h1; linarith
      have h3 : Real.exp 1 ≤ (((c:ℝ)+1)/c)^(c+1) := by
        rw [← Real.exp_log (show 0 < (((c:ℝ)+1)/c)^(c+1) by positivity), Real.log_pow]
        apply Real.exp_le_exp.mpr; push_cast; exact h2
      rw [div_pow, le_div_iff₀ (by positivity)] at h3; exact h3
    rw [Nat.factorial_succ]; push_cast
    rw [div_pow] at ih ⊢
    calc ((c:ℝ)+1) * c.factorial ≤ (c+1) * (c * Real.exp 1 * (c^c / Real.exp 1^c)) := by gcongr
      _ = (c+1) * (Real.exp 1 * (c:ℝ)^(c+1)) / Real.exp 1^c := by rw [pow_succ]; field_simp
      _ ≤ (c+1) * ((c:ℝ)+1)^(c+1) / Real.exp 1^c := by gcongr
      _ = _ := by rw [pow_succ (Real.exp 1)]; field_simp

/-- the exact type has a polynomially small probability -/
lemma multi_ge [Nonempty N] (x : N → ι) (s : Finset ι) (hs : ∀ a, x a ∈ s) :
    (af x : ℝ) * (1 / (Fintype.card N * Real.exp 1))^s.card ≤
      ((Fintype.card N).factorial : ℝ) * ∏ a, ((fb x (x a) : ℝ) / Fintype.card N) := by
  set n := Fintype.card N
  have hn : (0:ℝ) < n := by exact_mod_cast Fintype.card_pos
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast Fintype.card_pos
  have he := Real.exp_pos 1
  have he1 : (1:ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  rw [prod_fb x fun i => (fb x i : ℝ) / n]
  have hfp : ∀ i ∈ univ.image x, 0 < fb x i := fun i hi => by
    obtain ⟨a, _, rfl⟩ := mem_image.mp hi
    exact card_pos.mpr ⟨a, by simp⟩
  have hfn : ∀ i, fb x i ≤ n := fun i => card_le_univ _
  -- upper bound for the factorials
  have h1 : (af x : ℝ) ≤ ∏ i ∈ univ.image x, ((n * Real.exp 1) * (fb x i / Real.exp 1)^fb x i) := by
    unfold af; push_cast
    refine prod_le_prod (fun _ _ => by positivity) fun i hi => (fact_upper _ (hfp i hi)).trans ?_
    gcongr; exact_mod_cast hfn i
  rw [prod_mul_distrib, prod_const] at h1
  have h2 : ∏ i ∈ univ.image x, ((fb x i : ℝ) / Real.exp 1)^fb x i
      = (n / Real.exp 1)^n * ∏ i ∈ univ.image x, ((fb x i : ℝ) / n)^fb x i := by
    have hsn : ((n:ℝ) / Real.exp 1)^n = ∏ i ∈ univ.image x, ((n:ℝ) / Real.exp 1)^fb x i := by
      rw [prod_pow_eq_pow_sum, sum_fb x]
    rw [hsn, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← mul_pow]; congr 1; field_simp
  have h3 : ((n:ℝ) / Real.exp 1)^n ≤ n.factorial := by
    have := Real.pow_div_factorial_le_exp (n:ℝ) hn.le n
    rw [div_le_iff₀ (by positivity)] at this
    rw [div_pow, div_le_iff₀ (by positivity), ← Real.exp_nat_mul, mul_one, mul_comm]; exact this
  have hcard : (univ.image x).card ≤ s.card := card_le_card fun i hi => by
    obtain ⟨a, _, rfl⟩ := mem_image.mp hi; exact hs a
  have hbase : 1 ≤ (n:ℝ) * Real.exp 1 := one_le_mul_of_one_le_of_one_le hn1 he1
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  rw [h2] at h1
  set P := ∏ i ∈ univ.image x, ((fb x i : ℝ) / n)^fb x i
  have hP : 0 ≤ P := by positivity
  calc (af x : ℝ) ≤ _ := h1
    _ ≤ (n * Real.exp 1)^s.card * (n.factorial * P) := by gcongr
    _ = _ := by ring

end Count
end LiftStep

end PartJ

section PartK
open Finset

namespace LiftStep

section Cal
variable {F : Type} [Fintype F] [DecidableEq F]

/-- Calibration: exact rational laws solving the fixed point equations. -/
structure CalD (q : F → ℕ) (R C : (F → ℕ) → ℝ) (π : Equiv.Perm F) (B : ℝ) where
  μ : (F → ℕ) → ℚ
  ν : (F → ℕ) → ℚ
  u : F → ℕ → ℝ
  w : F → ℕ → ℝ
  AR : ℝ
  AC : ℝ
  lam : F → ℝ
  μ0 : ∀ k, 0 ≤ μ k
  ν0 : ∀ k, 0 ≤ ν k
  μ1 : ∑ k ∈ box q, μ k = 1
  ν1 : ∑ k ∈ box q, ν k = 1
  marg : ∀ f i, ∑ k ∈ box q, (if k f = i then μ k else 0) = ∑ l ∈ box q, if l (π f) = i then ν l else 0
  uR : ∀ k ∈ box q, R k * ∏ f, u f (k f) = AR * μ k
  wC : ∀ l ∈ box q, C l * ∏ f, w f (l f) = AC * ν l
  u0 : ∀ f, ∀ i ≤ q f, 0 < u f i
  w0 : ∀ f, ∀ i ≤ q f, 0 < w f i
  link : ∀ f, ∀ i ≤ q f, ((q f).choose i : ℝ) * ((∑ k ∈ box q, if k f = i then μ k else 0 : ℚ) : ℝ)
    = lam f * u f i * w (π f) i
  AR0 : 0 < AR
  AC0 : 0 < AC
  lam0 : ∀ f, 0 < lam f
  B0 : 0 < B
  hB : B ≤ AR * AC * ∏ f, lam f

lemma marg_cover {N : Type} [Fintype N] [DecidableEq N] {q : F → ℕ} {μ : (F → ℕ) → ℚ}
    (h1 : ∑ k ∈ box q, μ k = 1) (x : F × N) (a : ℕ) :
    ∑ K ∈ box (qc N q), (if K x = a then ∏ i, μ (fun f => K (f, i)) else 0)
      = ∑ k ∈ box q, if k x.1 = a then μ k else 0 := by
  have := sum_box_cover (N := N) q (fun i k => if i = x.2 then (if k x.1 = a then μ k else 0) else μ k)
  have hr : ∏ i, ∑ k ∈ box q, (if i = x.2 then (if k x.1 = a then μ k else 0) else μ k)
      = ∑ k ∈ box q, if k x.1 = a then μ k else 0 := by
    rw [← mul_prod_erase univ _ (mem_univ x.2)]
    have : ∏ i ∈ univ.erase x.2, ∑ k ∈ box q, (if i = x.2 then (if k x.1 = a then μ k else 0) else μ k) = 1 :=
      prod_eq_one fun i hi => by
        simp only [if_neg (ne_of_mem_erase hi)]; exact h1
    rw [this, mul_one]
    simp only [↓reduceIte]
  rw [← hr, ← this]
  refine sum_congr rfl fun K _ => ?_
  by_cases hK : K x = a
  · rw [if_pos hK]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i = x.2
    · subst hi
      have : K (x.1, x.2) = a := hK
      simp only [this, ↓reduceIte]
    · rw [if_neg hi]
  · rw [if_neg hK]
    symm
    refine prod_eq_zero (mem_univ x.2) ?_
    have : ¬ K (x.1, x.2) = a := hK
    simp only [this, ↓reduceIte]

/-- calibrations lift to covers -/
def CalD.cover {q : F → ℕ} {R C : (F → ℕ) → ℝ} {π : Equiv.Perm F} {B : ℝ} (h : CalD q R C π B)
    (N : Type) [Fintype N] [DecidableEq N] (τ : F → Equiv.Perm N) :
    CalD (qc N q) (Rc N R) (Rc N C) (cv π τ) (B ^ Fintype.card N) where
  μ := fun K => ∏ i, h.μ fun f => K (f, i)
  ν := fun K => ∏ i, h.ν fun f => K (f, i)
  u := fun x => h.u x.1
  w := fun x => h.w x.1
  AR := h.AR ^ Fintype.card N
  AC := h.AC ^ Fintype.card N
  lam := fun x => h.lam x.1
  μ0 := fun _ => prod_nonneg fun _ _ => h.μ0 _
  ν0 := fun _ => prod_nonneg fun _ _ => h.ν0 _
  μ1 := by rw [sum_box_cover q fun _ k => h.μ k]; simp [h.μ1]
  ν1 := by rw [sum_box_cover q fun _ k => h.ν k]; simp [h.ν1]
  marg := fun x a => by
    rw [marg_cover h.μ1, marg_cover h.ν1]; exact h.marg x.1 a
  uR := fun K hK => by
    rw [mem_box] at hK
    unfold Rc
    rw [Fintype.prod_prod_type_right, ← prod_mul_distrib]
    rw [prod_congr rfl fun i _ => h.uR (fun f => K (f, i)) (mem_box.mpr fun f => hK (f, i))]
    rw [prod_mul_distrib, prod_const, card_univ]; push_cast; rfl
  wC := fun K hK => by
    rw [mem_box] at hK
    unfold Rc
    rw [Fintype.prod_prod_type_right, ← prod_mul_distrib]
    rw [prod_congr rfl fun i _ => h.wC (fun f => K (f, i)) (mem_box.mpr fun f => hK (f, i))]
    rw [prod_mul_distrib, prod_const, card_univ]; push_cast; rfl
  u0 := fun x => h.u0 x.1
  w0 := fun x => h.w0 x.1
  link := fun x a ha => by rw [marg_cover h.μ1]; exact h.link x.1 a ha
  AR0 := pow_pos h.AR0 _
  AC0 := pow_pos h.AC0 _
  lam0 := fun x => h.lam0 x.1
  B0 := pow_pos h.B0 _
  hB := by
    rw [Fintype.prod_prod_type_right]
    simp only [prod_const, card_univ]
    rw [← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀ h.B0.le h.hB _

lemma exists_type {ι : Type} [DecidableEq ι] (s : Finset ι) (c : ι → ℕ) {n : ℕ} (h : ∑ i ∈ s, c i = n) :
    ∃ x : Fin n → ι, (∀ a, x a ∈ s) ∧ ∀ i ∈ s, fb x i = c i := by
  have hc : Fintype.card (Σ i : s, Fin (c i)) = Fintype.card (Fin n) := by
    simp only [Fintype.card_sigma, Fintype.card_fin]
    rw [← h]; exact sum_coe_sort s c
  obtain ⟨e⟩ := Fintype.card_eq.mp hc
  refine ⟨fun a => (e.symm a).1.1, fun a => (e.symm a).1.2, fun i hi => ?_⟩
  unfold fb
  rw [← Fintype.card_subtype, ← Fintype.card_fin (c i)]
  refine Fintype.card_congr ?_
  refine (e.symm.subtypeEquiv (p := fun a => (e.symm a).1.1 = i) (q := fun s => s.1.1 = i)
    fun a => Iff.rfl).trans ?_
  refine ⟨fun s => ⟨s.1.2.1, by have := s.1.2.2; have h := s.2; simpa only [h] using this⟩,
    fun j => ⟨⟨⟨i, hi⟩, j⟩, rfl⟩, ?_, ?_⟩
  · rintro ⟨⟨⟨i', hi'⟩, j⟩, h⟩; obtain rfl : i' = i := h; rfl
  · intro j; rfl

lemma sum_box_sheets {N : Type} [Fintype N] [DecidableEq N] {M : Type*} [AddCommMonoid M]
    (q : F → ℕ) (G : (N → F → ℕ) → M) :
    ∑ K ∈ box (qc N q), G (fun i f => K (f, i)) = ∑ X ∈ Fintype.piFinset fun _ : N => box q, G X := by
  refine sum_nbij' (fun K i f => K (f, i)) (fun G x => G x.2 x.1) ?_ ?_ ?_ ?_ ?_
  · intro K hK; rw [mem_box] at hK; rw [Fintype.mem_piFinset]; intro i; rw [mem_box]
    intro f; exact hK (f, i)
  · intro G hG; rw [Fintype.mem_piFinset] at hG; rw [mem_box]; intro x
    exact mem_box.mp (hG x.2) x.1
  · intro K _; rfl
  · intro G _; rfl
  · intro K _; rfl

variable {N : Type} [Fintype N] [DecidableEq N]

/-- the hard weight of a pair of sheet configurations -/
def TT (q : F → ℕ) (R C : (F → ℕ) → ℝ) (π : Equiv.Perm F) (τ : F → Equiv.Perm N) (X Y : N → F → ℕ) : ℝ :=
  (∏ i, R (X i)) * (∏ i, C (Y i)) *
    ∏ f, ∏ i, if X i f = Y (τ f i) (π f) then ((q f).choose (X i f) : ℝ) else 0

lemma Z_hard (q : F → ℕ) (R C : (F → ℕ) → ℝ) (π : Equiv.Perm F) (τ : F → Equiv.Perm N) :
    Z (qc N q) (Rc N R) (Rc N C) (cv π τ) (fun _ => (1:ℝ)) =
      ∑ X ∈ Fintype.piFinset fun _ : N => box q, ∑ Y ∈ Fintype.piFinset fun _ : N => box q,
        TT q R C π τ X Y := by
  unfold Z
  rw [← sum_box_sheets q (fun X => ∑ Y ∈ Fintype.piFinset fun _ : N => box q, TT q R C π τ X Y)]
  refine sum_congr rfl fun K _ => ?_
  rw [← sum_box_sheets q (fun Y => TT q R C π τ (fun i f => K (f, i)) Y)]
  refine sum_congr rfl fun L _ => ?_
  simp only [half_a, half_b]
  norm_num
  rw [Fintype.prod_prod_type]
  simp only [ker_one]
  rfl

lemma TT_nonneg {q : F → ℕ} {R C : (F → ℕ) → ℝ} (hR : ∀ k, 0 ≤ R k) (hC : ∀ k, 0 ≤ C k)
    (π : Equiv.Perm F) (τ : F → Equiv.Perm N) (X Y) : 0 ≤ TT q R C π τ X Y :=
  mul_nonneg (mul_nonneg (prod_nonneg fun _ _ => hR _) (prod_nonneg fun _ _ => hC _))
    (prod_nonneg fun _ _ => prod_nonneg fun _ _ => by split_ifs <;> positivity)

/-- summing over all matchings -/
lemma sum_TT (q : F → ℕ) (R C : (F → ℕ) → ℝ) (π : Equiv.Perm F) (X Y : N → F → ℕ)
    (h : ∀ f i, fb (fun a => X a f) i = fb (fun a => Y a (π f)) i) (σ σ' : Equiv.Perm N) :
    ∑ τ : F → Equiv.Perm N, TT q R C π τ (X ∘ σ) (Y ∘ σ') =
      (∏ i, R (X i)) * (∏ i, C (Y i)) * (∏ f, ∏ i, ((q f).choose (X i f) : ℝ)) *
        ∏ f, (af (fun a => Y a (π f)) : ℝ) := by
  have e : ∀ τ : F → Equiv.Perm N, TT q R C π τ (X ∘ σ) (Y ∘ σ') =
      (∏ i, R (X i)) * (∏ i, C (Y i)) * (∏ f, ∏ i, ((q f).choose (X i f) : ℝ)) *
        ∏ f, if (fun a => Y a (π f)) ∘ (σ' * τ f) = (fun a => X a f) ∘ σ then (1:ℝ) else 0 := by
    intro τ
    unfold TT
    rw [mul_assoc ((∏ i, R (X i)) * ∏ i, C (Y i)), ← prod_mul_distrib (s := (univ : Finset F))]
    congr 1
    · congr 1
      · exact Equiv.prod_comp σ fun i => R (X i)
      · exact Equiv.prod_comp σ' fun i => C (Y i)
    · refine prod_congr rfl fun f _ => ?_
      split_ifs with hh
      · rw [mul_one]
        refine Eq.trans ?_ (Equiv.prod_comp σ fun i => ((q f).choose (X i f) : ℝ))
        refine prod_congr rfl fun i _ => ?_
        have := congrFun hh i
        simp only [Function.comp, Equiv.Perm.mul_apply] at this ⊢
        rw [if_pos this.symm]
      · rw [mul_zero]
        obtain ⟨i, hi⟩ : ∃ i, ((fun a => Y a (π f)) ∘ (σ' * τ f)) i ≠ ((fun a => X a f) ∘ σ) i := by
          by_contra hcon; push Not at hcon; exact hh (funext hcon)
        refine prod_eq_zero (mem_univ i) (if_neg fun h => hi ?_)
        simpa using h.symm
  rw [sum_congr rfl fun τ _ => e τ, ← mul_sum]
  congr 1
  have := prod_univ_sum (fun _ : F => (univ : Finset (Equiv.Perm N)))
    (fun f ρ => if (fun a => Y a (π f)) ∘ (σ' * ρ) = (fun a => X a f) ∘ σ then (1:ℝ) else 0)
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  refine prod_congr rfl fun f _ => ?_
  rw [sum_boole]
  norm_cast
  obtain ⟨ρ, hρ⟩ := exists_match (x := (fun a => X a f) ∘ σ) (y := fun a => Y a (π f))
    fun i => by rw [fb_comp]; exact h f i
  rw [← coset_card ρ hρ]
  refine card_bij' (fun ρ _ => σ' * ρ) (fun ρ _ => σ'⁻¹ * ρ) ?_ ?_ ?_ ?_
  · intro ρ h
    have h := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_univ _, h⟩
  · intro ρ h
    have h := (mem_filter.mp h).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [mul_inv_cancel_left]; exact h
  · intro ρ _; simp
  · intro ρ _; simp

lemma alg_total {aX aY M b l ε nf PX PY w P Af S : ℝ} (hM : 0 < M) (hb : 0 ≤ b) (hbl : b ≤ l)
    (hε : 0 < ε) (hX : 0 < aX) (hY : 0 < aY) (hw : 0 ≤ w)
    (c1 : aX * ε ≤ nf * PX) (c2 : aY * ε ≤ nf * PY) (d1 : w * P = l * (PX * PY)) (d2 : M * P ≤ Af)
    (low : nf^2 * (w * Af) ≤ aX * (aY * S)) : M * (b * (ε*ε)) ≤ S := by
  have h1 : 0 < aX * ε := mul_pos hX hε
  have h2 : 0 < aY * ε := mul_pos hY hε
  have hl : 0 ≤ l := hb.trans hbl
  have total : aX * (aY * (M * (b * (ε*ε)))) ≤ aX * (aY * S) := by
    refine le_trans ?_ low
    calc aX * (aY * (M * (b * (ε*ε)))) = (M * b) * ((aX * ε) * (aY * ε)) := by ring
      _ ≤ (M * l) * ((nf * PX) * (nf * PY)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hbl hM.le)
            (mul_le_mul c1 c2 h2.le (h1.le.trans c1)) (mul_pos h1 h2).le (mul_nonneg hM.le hl)
      _ = nf^2 * (M * (l * (PX * PY))) := by ring
      _ = nf^2 * (w * (M * P)) := by rw [← d1]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left d2 hw) (sq_nonneg _)
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left total hX) hY

set_option maxHeartbeats 1000000 in
/-- **Some cover is good.** -/
theorem exists_good {q : F → ℕ} {R C : (F → ℕ) → ℝ} {π : Equiv.Perm F} {B : ℝ} (h : CalD q R C π B)
    (hπ : ∀ f, q (π f) = q f) (hR : ∀ k, 0 ≤ R k) (hC : ∀ k, 0 ≤ C k) (n0 : ℕ) :
    ∃ n > n0, ∃ τ : F → Equiv.Perm (Fin n),
      B^n * (1/(n * Real.exp 1))^(2 * (box q).card) ≤
        Z (qc (Fin n) q) (Rc (Fin n) R) (Rc (Fin n) C) (cv π τ) (fun _ => (1:ℝ)) := by
  classical
  -- common denominator
  set d : ℕ := (∏ k ∈ box q, (h.μ k).den) * ∏ k ∈ box q, (h.ν k).den
  have hd : 0 < d := Nat.mul_pos (prod_pos fun _ _ => Rat.den_pos _) (prod_pos fun _ _ => Rat.den_pos _)
  set n := d * (n0+1)
  have hnn : n0 < n := by have : 1 * (n0+1) ≤ d * (n0+1) := Nat.mul_le_mul_right _ hd
                          omega
  have hn : 0 < n := by omega
  have int : ∀ x : ℚ, 0 ≤ x → x.den ∣ n → ∃ c : ℕ, (c : ℚ) = n * x := by
    intro x hx ⟨e, he⟩
    refine ⟨e * x.num.toNat, ?_⟩
    have h1 : ((x.num.toNat : ℕ) : ℚ) = x.num := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx)
    have h2 : x * x.den = x.num := Rat.mul_den_eq_num x
    push_cast; rw [h1, ← h2, he]; push_cast; ring
  have dμ : ∀ k ∈ box q, (h.μ k).den ∣ n := fun k hk =>
    ((dvd_prod_of_mem (fun k => (h.μ k).den) hk).mul_right _).mul_right _
  have dν : ∀ k ∈ box q, (h.ν k).den ∣ n := fun k hk =>
    ((dvd_prod_of_mem (fun k => (h.ν k).den) hk).mul_left _).mul_right _
  have key : ∀ μ : (F → ℕ) → ℚ, (∀ k, 0 ≤ μ k) → ∑ k ∈ box q, μ k = 1 → (∀ k ∈ box q, (μ k).den ∣ n) →
      ∃ X : Fin n → F → ℕ, (∀ a, X a ∈ box q) ∧ ∀ k ∈ box q, (fb X k : ℚ) = n * μ k := by
    intro μ m0 m1 md
    choose! c hc using fun k hk => int (μ k) (m0 k) (md k hk)
    obtain ⟨X, h1, h2⟩ := exists_type (box q) c (n := n) (by
      have : ((∑ k ∈ box q, c k : ℕ) : ℚ) = n := by
        push_cast; rw [sum_congr rfl hc, ← mul_sum, m1, mul_one]
      exact_mod_cast this)
    exact ⟨X, h1, fun k hk => by rw [h2 k hk]; exact hc k hk⟩
  obtain ⟨X, hXb, hX⟩ := key h.μ h.μ0 h.μ1 dμ
  obtain ⟨Y, hYb, hY⟩ := key h.ν h.ν0 h.ν1 dν
  have hnQ : (n:ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  -- marginals
  have mg : ∀ (μ : (F → ℕ) → ℚ) (X : Fin n → F → ℕ), (∀ a, X a ∈ box q) →
      (∀ k ∈ box q, (fb X k : ℚ) = n * μ k) → ∀ f i,
      (fb (fun a => X a f) i : ℚ) = n * ∑ k ∈ box q, if k f = i then μ k else 0 := by
    intro μ X h1 h2 f i
    have : fb (fun a => X a f) i = ∑ k ∈ box q, if k f = i then fb X k else 0 := by
      unfold fb
      rw [card_eq_sum_card_fiberwise (f := X) (t := box q) (fun a _ => h1 a)]
      refine sum_congr rfl fun k _ => ?_
      rw [filter_filter]
      split_ifs with hk
      · congr 1; ext a; simp only [mem_filter, mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro h; exact ⟨by rw [h]; exact hk, h⟩
      · rw [card_eq_zero, filter_eq_empty_iff]
        rintro a _ ⟨h3, h4⟩; exact hk (by rw [← h4]; exact h3)
    rw [this]; push_cast; rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    split_ifs
    · exact h2 k hk
    · simp
  have hmatch : ∀ f i, fb (fun a => X a f) i = fb (fun a => Y a (π f)) i := by
    intro f i
    have a1 := mg h.μ X hXb hX f i
    have a2 := mg h.ν Y hYb hY (π f) i
    rw [h.marg f i] at a1
    exact_mod_cast a1.trans a2.symm
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set S := ∑ τ : F → Equiv.Perm (Fin n), Z (qc (Fin n) q) (Rc (Fin n) R) (Rc (Fin n) C) (cv π τ) (fun _ => (1:ℝ))
  set WX := ∏ i, R (X i)
  set WY := ∏ i, C (Y i)
  set E := ∏ f, ∏ i, ((q f).choose (X i f) : ℝ)
  set Af := ∏ f, (af (fun a => Y a (π f)) : ℝ)
  have nf : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = n.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have low : (n.factorial : ℝ)^2 * (WX * WY * E * Af) ≤ af X * (af Y * S) := by
    have e1 : ∑ σ : Equiv.Perm (Fin n), ∑ σ' : Equiv.Perm (Fin n), ∑ τ : F → Equiv.Perm (Fin n),
        TT q R C π τ (X ∘ σ) (Y ∘ σ') = (n.factorial : ℝ)^2 * (WX * WY * E * Af) := by
      rw [sum_congr rfl fun σ _ => sum_congr rfl fun σ' _ => sum_TT q R C π X Y hmatch σ σ']
      rw [sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul, nf]; ring
    rw [← e1]
    have hX' : ∀ σ : Equiv.Perm (Fin n), X ∘ σ ∈ Fintype.piFinset fun _ : Fin n => box q := fun σ =>
      Fintype.mem_piFinset.mpr fun a => hXb _
    have hY' : ∀ σ : Equiv.Perm (Fin n), Y ∘ σ ∈ Fintype.piFinset fun _ : Fin n => box q := fun σ =>
      Fintype.mem_piFinset.mpr fun a => hYb _
    have tn := fun τ X Y => TT_nonneg (q := q) hR hC π (N := Fin n) τ X Y
    calc _ ≤ ∑ σ : Equiv.Perm (Fin n), (af Y : ℝ) * ∑ Y' ∈ Fintype.piFinset fun _ : Fin n => box q,
          ∑ τ : F → Equiv.Perm (Fin n), TT q R C π τ (X ∘ σ) Y' := sum_le_sum fun σ _ =>
            avg_le Y _ hY' (fun Y' => ∑ τ : F → Equiv.Perm (Fin n), TT q R C π τ (X ∘ σ) Y')
              fun Y' => sum_nonneg fun τ _ => tn _ _ _
      _ ≤ af X * ∑ X' ∈ Fintype.piFinset fun _ : Fin n => box q, ((af Y : ℝ) *
          ∑ Y' ∈ Fintype.piFinset fun _ : Fin n => box q,
          ∑ τ : F → Equiv.Perm (Fin n), TT q R C π τ X' Y') :=
            avg_le X _ hX' (fun X' => (af Y : ℝ) * ∑ Y' ∈ Fintype.piFinset fun _ : Fin n => box q,
              ∑ τ : F → Equiv.Perm (Fin n), TT q R C π τ X' Y')
              fun X' => mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sum_nonneg fun τ _ => tn _ _ _)
      _ = _ := by
          rw [← mul_sum]
          have : S = ∑ X' ∈ Fintype.piFinset fun _ : Fin n => box q,
              ∑ Y' ∈ Fintype.piFinset fun _ : Fin n => box q,
              ∑ τ : F → Equiv.Perm (Fin n), TT q R C π τ X' Y' := by
            simp only [S, Z_hard]
            rw [sum_comm]
            refine sum_congr rfl fun X' _ => ?_
            rw [sum_comm]
          rw [this]
  -- the algebra
  have hXq : ∀ a f, X a f ≤ q f := fun a f => mem_box.mp (hXb a) f
  have hYq : ∀ a f, Y a f ≤ q f := fun a f => mem_box.mp (hYb a) f
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  set PX : ℝ := ∏ a, ((fb X (X a) : ℝ) / n)
  set PY : ℝ := ∏ a, ((fb Y (Y a) : ℝ) / n)
  set Pf : F → ℝ := fun f => ∏ a, ((fb (fun a => Y a (π f)) (Y a (π f)) : ℝ) / n)
  set UU := ∏ a, ∏ f, h.u f (X a f)
  set WW := ∏ a, ∏ f, h.w f (Y a f)
  have hUU : 0 < UU := prod_pos fun a _ => prod_pos fun f _ => h.u0 f _ (hXq a f)
  have hWW : 0 < WW := prod_pos fun a _ => prod_pos fun f _ => h.w0 f _ (hYq a f)
  have fr : ∀ (μ : (F → ℕ) → ℚ) (X : Fin n → F → ℕ), (∀ a, X a ∈ box q) →
      (∀ k ∈ box q, (fb X k : ℚ) = n * μ k) → ∀ a, ((fb X (X a) : ℝ) / n) = μ (X a) := by
    intro μ X h1 h2 a
    have := h2 _ (h1 a)
    have h3 : (fb X (X a) : ℝ) = n * μ (X a) := by exact_mod_cast this
    rw [h3]; field_simp
  have a1 : WX * UU = h.AR^n * PX := by
    simp only [WX, UU, PX]
    rw [← prod_mul_distrib, prod_congr rfl fun a _ => h.uR (X a) (hXb a), prod_mul_distrib, prod_const,
      card_univ, Fintype.card_fin]
    congr 1
    exact prod_congr rfl fun a _ => (fr h.μ X hXb hX a).symm
  have a2 : WY * WW = h.AC^n * PY := by
    simp only [WY, WW, PY]
    rw [← prod_mul_distrib, prod_congr rfl fun a _ => h.wC (Y a) (hYb a), prod_mul_distrib, prod_const,
      card_univ, Fintype.card_fin]
    congr 1
    exact prod_congr rfl fun a _ => (fr h.ν Y hYb hY a).symm
  -- moving column products to rows
  have mv : ∀ f (g : ℕ → ℝ), ∏ a, g (X a f) = ∏ a, g (Y a (π f)) := by
    intro f g
    obtain ⟨ρ, hρ⟩ := exists_match (hmatch f)
    refine Eq.trans ?_ (Equiv.prod_comp ρ fun a => g (Y a (π f)))
    exact prod_congr rfl fun a _ => by rw [← congrFun hρ a]; rfl
  have a3 : E * ∏ f, Pf f = (∏ f, h.lam f)^n * (UU * WW) := by
    have e1 : ∀ f, (∏ a, ((q f).choose (X a f) : ℝ)) * Pf f
        = h.lam f ^ n * ((∏ a, h.u f (X a f)) * ∏ a, h.w (π f) (Y a (π f))) := by
      intro f
      have : Pf f = ∏ a, ((fb (fun a => X a f) (X a f) : ℝ) / n) := by
        rw [mv f fun i => (fb (fun a => X a f) i : ℝ) / n]
        exact prod_congr rfl fun a _ => by rw [hmatch f]
      rw [this, ← mv f (h.w (π f)), ← prod_mul_distrib, ← prod_mul_distrib]
      have hc : h.lam f ^ n = ∏ _a : Fin n, h.lam f := by simp
      rw [hc, ← prod_mul_distrib]
      refine prod_congr rfl fun a _ => ?_
      have l1 := h.link f (X a f) (hXq a f)
      have l2 := mg h.μ X hXb hX f (X a f)
      have l3 : (fb (fun a => X a f) (X a f) : ℝ) = n *
          ((∑ k ∈ box q, if k f = X a f then h.μ k else 0 : ℚ) : ℝ) := by exact_mod_cast l2
      rw [l3, mul_div_cancel_left₀ _ hnR, l1]; ring
    simp only [E]
    rw [← prod_mul_distrib, prod_congr rfl fun f _ => e1 f, prod_mul_distrib, prod_mul_distrib, prod_pow]
    congr 2
    · exact prod_comm
    · rw [Equiv.prod_comp π fun f => ∏ a, h.w f (Y a f)]; exact prod_comm
  have b1 : ∀ f, (n.factorial : ℝ) * Pf f ≤ af (fun a => Y a (π f)) := fun f => by
    have := multi_le fun a => Y a (π f)
    rwa [Fintype.card_fin] at this
  have Pfpos : ∀ f, 0 < Pf f := fun f => prod_pos fun a _ => by
    refine div_pos ?_ hn0
    exact_mod_cast card_pos.mpr ⟨a, by simp⟩
  have PXpos : 0 < PX := prod_pos fun a _ => by
    refine div_pos ?_ hn0
    exact_mod_cast card_pos.mpr ⟨a, by simp⟩
  have PYpos : 0 < PY := prod_pos fun a _ => by
    refine div_pos ?_ hn0
    exact_mod_cast card_pos.mpr ⟨a, by simp⟩
  set ε : ℝ := (1/(n * Real.exp 1))^(box q).card
  have hε : 0 < ε := by positivity
  have c1 : (af X : ℝ) * ε ≤ n.factorial * PX := by
    have := multi_ge X (box q) hXb
    rwa [Fintype.card_fin] at this
  have c2 : (af Y : ℝ) * ε ≤ n.factorial * PY := by
    have := multi_ge Y (box q) hYb
    rwa [Fintype.card_fin] at this
  have hfac : (0:ℝ) < n.factorial := by positivity
  have hafX : (0:ℝ) < af X := by exact_mod_cast af_pos X
  have hafY : (0:ℝ) < af Y := by exact_mod_cast af_pos Y
  have WXn : 0 ≤ WX := prod_nonneg fun _ _ => hR _
  have WYn : 0 ≤ WY := prod_nonneg fun _ _ => hC _
  have En : 0 ≤ E := prod_nonneg fun _ _ => prod_nonneg fun _ _ => by positivity
  set Λ := h.AR * h.AC * ∏ f, h.lam f
  have d1 : WX * WY * E * ∏ f, Pf f = Λ^n * (PX * PY) := by
    have : (WX * WY * E * ∏ f, Pf f) * (UU * WW) = (Λ^n * (PX * PY)) * (UU * WW) := by
      calc _ = (WX * UU) * (WY * WW) * (E * ∏ f, Pf f) := by ring
        _ = _ := by rw [a1, a2, a3]; simp only [Λ, mul_pow]; ring
    exact mul_right_cancel₀ (mul_pos hUU hWW).ne' this
  have d2 : (n.factorial : ℝ)^(Fintype.card F) * ∏ f, Pf f ≤ Af := by
    have : (n.factorial : ℝ)^(Fintype.card F) = ∏ _f : F, (n.factorial : ℝ) := by simp
    rw [this, ← prod_mul_distrib]
    exact prod_le_prod (fun f _ => (mul_pos hfac (Pfpos f)).le) fun f _ => b1 f
  set M := (n.factorial : ℝ)^(Fintype.card F)
  have hM : 0 < M := by positivity
  have hS : M * (B^n * (ε*ε)) ≤ S :=
    alg_total hM (pow_pos h.B0 n).le (pow_le_pow_left₀ h.B0.le h.hB n) hε hafX hafY
      (mul_nonneg (mul_nonneg WXn WYn) En) c1 c2 d1 d2 low
  have hMc : M = ∑ _τ : F → Equiv.Perm (Fin n), (1:ℝ) := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun, Nat.cast_pow, nf]
  rw [hMc, sum_mul] at hS
  obtain ⟨τ, _, hτ⟩ := exists_le_of_sum_le univ_nonempty hS
  refine ⟨n, hnn, τ, ?_⟩
  rw [one_mul] at hτ
  rw [two_mul, pow_add]; exact hτ

end Cal
end LiftStep

end PartK

section PartL
open Finset

namespace LiftStep

lemma ker_hard {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (q k l : ℕ) :
    a^q * ker (1:ℝ) 0 q k l ≤ ker a b q k l := by
  rw [ker_one]
  split_ifs with h
  · subst h; exact ker_diag ha hb q k
  · rw [mul_zero]; exact ker_nonneg ha hb _ _ _

lemma Z_hard_le {F : Type} [Fintype F] [DecidableEq F] {q : F → ℕ} {R C : (F → ℕ) → ℝ}
    (hR : ∀ k, 0 ≤ R k) (hC : ∀ k, 0 ≤ C k) (π : Equiv.Perm F) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ((1+t)/2)^(∑ f, q f) * Z q R C π (fun _ => (1:ℝ)) ≤ Z q R C π (fun _ => t) := by
  unfold Z
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun l _ => ?_
  simp only [half_a, half_b]
  have e1 : ((1:ℝ)+1)/2 = 1 := by norm_num
  have e2 : ((1:ℝ)-1)/2 = 0 := by norm_num
  rw [e1, e2, ← prod_pow_eq_pow_sum, mul_left_comm, ← prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hR _) (hC _))
  refine prod_le_prod (fun f _ => mul_nonneg (by positivity) (ker_nonneg zero_le_one le_rfl _ _ _))
    fun f _ => ker_hard (by linarith) (by linarith) _ _ _

lemma ker_cont (q k l : ℕ) : Continuous fun x : ℝ × ℝ => ker x.1 x.2 q k l := by
  induction q generalizing k l with
  | zero => simp only [ker]; exact continuous_const
  | succ q ih =>
    simp only [ker]
    refine (continuous_fst.mul ((ih k l).add ?_)).add (continuous_snd.mul (Continuous.add ?_ ?_))
    all_goals split_ifs
    all_goals first | exact ih _ _ | exact continuous_const

lemma Z_cont {F : Type} [Fintype F] [DecidableEq F] (q : F → ℕ) (R C : (F → ℕ) → ℝ) (π : Equiv.Perm F) :
    Continuous fun t : ℝ => Z q R C π (fun _ => t) := by
  unfold Z
  refine continuous_finset_sum _ fun k _ => continuous_finset_sum _ fun l _ => ?_
  refine continuous_const.mul (continuous_finset_prod _ fun f _ => ?_)
  exact (ker_cont (q f) (k f) (l (π f))).comp (f := fun t : ℝ =>
    ((1 + t) * algebraMap ℝ ℝ (1/2), (1 - t) * algebraMap ℝ ℝ (1/2))) (by fun_prop)

variable {a Q Δ : ℕ} {κ : ℝ}

set_option maxHeartbeats 1000000 in
/-- the soft bound -/
theorem soft_bound (hκ : 0 < κ) {β : ℝ} (hβ : 0 < β) (G : Sys a Q Δ κ)
    (hG : Nonempty (CalD G.q G.R G.C G.π (β^G.m))) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    G.m * (Real.log β + Q * a * Real.log ((1+t)/2)) ≤ Real.log (G.Zt t) := by
  have hGm : (0:ℝ) < G.m := by exact_mod_cast G.hm
  have h1t : 0 < 1 - t := by linarith
  suffices H : ∀ e : ℝ, 0 < e →
      Real.log β + Q * a * Real.log ((1+t)/2) - (a+3) * e ≤ Real.log (G.Zt t) / G.m by
    have : Real.log β + Q * a * Real.log ((1+t)/2) ≤ Real.log (G.Zt t) / G.m := by
      refine le_of_forall_pos_le_add fun e he => ?_
      have := H (e/(a+3)) (by positivity)
      have e1 : ((a:ℝ)+3) * (e/(a+3)) = e := by field_simp
      rw [e1] at this; linarith
    rw [le_div_iff₀ hGm] at this; linarith
  intro e he
  obtain ⟨L, hL⟩ := rat_lim h0 h1 (2*Q) he
  have hrat : Real.log (rat t (2*Q) L) ≤ e := by
    have := hL L le_rfl
    have h2 := rat_ge h0 h1 (2*Q) L
    have h3 := Real.log_le_sub_one_of_pos (show 0 < rat t (2*Q) L by linarith)
    linarith
  have hratp : 0 < rat t (2*Q) L := by have := rat_ge h0 h1 (2*Q) L; linarith
  set ℓ := Real.log (2/(1-t))
  have hℓ : 0 ≤ ℓ := Real.log_nonneg (by rw [le_div_iff₀ h1t]; linarith)
  set δ := e / (G.Cnt L + 1)
  set η := e / (Q * ℓ + 1)
  have hδ : 0 < δ := by positivity
  have hη : 0 < η := by positivity
  obtain ⟨H, ⟨hcal⟩, hH1, hH2⟩ := exists_thin hκ (fun S => Nonempty (CalD S.q S.R S.C S.π (β^S.m)))
    (fun S τ ⟨h⟩ => ⟨by
      have := h.cover Bool τ
      rw [← pow_mul] at this; exact this⟩) G hG h0 h1 L hδ hη
  have hHm : (0:ℝ) < H.m := by exact_mod_cast H.hm
  -- choose the number of sheets
  set b := (box H.q).card
  have hlim : Filter.Tendsto (fun n : ℕ => (2*b:ℝ) * (Real.log n / n) + (2*b:ℝ) * (1/(n:ℝ))) Filter.atTop (nhds 0) := by
    have l1 : Filter.Tendsto (fun n : ℕ => Real.log n / n) Filter.atTop (nhds 0) := by
      have := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
      exact this
    have l2 : Filter.Tendsto (fun n : ℕ => 1/(n:ℝ)) Filter.atTop (nhds 0) := tendsto_one_div_atTop_nhds_zero_nat
    simpa using (l1.const_mul (2*b:ℝ)).add (l2.const_mul (2*b:ℝ))
  obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds he))
  obtain ⟨n, hn, τ, hτ⟩ := exists_good hcal H.hπ H.sR.nn H.sC.nn n0
  have hnp : 0 < n := by omega
  have hnR : (0:ℝ) < n := by exact_mod_cast hnp
  haveI : Nonempty (Fin n) := ⟨⟨0, hnp⟩⟩
  have hnn := hn0 n hn.le
  set z := Z (qc (Fin n) H.q) (Rc (Fin n) H.R) (Rc (Fin n) H.C) (cv H.π τ) (fun _ => t)
  have lower := Z_hard_le H.sR.cover.nn H.sC.cover.nn (q := qc (Fin n) H.q) (cv H.π τ) h0.le h1.le
  have upper := thin_final H.lR H.lC H.hπ H.nR H.nC H.sR H.sC H.hQ h0 h1
    (triv_of_bad H.r H.c H.π (Fin n) L) τ
  have hα : 0 < (1+t)/2 := by linarith
  have hα1 : (1+t)/2 ≤ 1 := by linarith
  have hsum : ∑ x, qc (Fin n) H.q x ≤ Q * (a * H.m) * n := by
    refine (sum_le_card_nsmul _ _ Q fun x _ => H.hQ x.1).trans ?_
    rw [smul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_fin]
    calc _ = Q * Fintype.card H.F * n := by ring
      _ ≤ _ := by gcongr; exact H.hF
  have e1 : (0:ℝ) < (β^H.m)^n * (1/(n * Real.exp 1))^(2*b) := by positivity
  have low2 : ((1+t)/2)^(Q * (a * H.m) * n) * ((β^H.m)^n * (1/(n * Real.exp 1))^(2*b)) ≤ z := by
    refine le_trans ?_ lower
    gcongr ?_ * ?_
    exact pow_le_pow_of_le_one hα.le hα1 hsum
  have hZ := H.Zt_pos h0.le h1
  have up2 : z ≤ (2/(1-t))^(Q * (H.Bad L).card * n) * (rat t (2*Q) L)^(Fintype.card H.F * n) * (H.Zt t)^n := by
    have := upper; rw [Fintype.card_fin] at this; exact this
  have hlog := Real.log_le_log (by positivity) (low2.trans up2)
  have h2t : 0 < 2/(1-t) := by positivity
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)] at hlog
  simp only [Real.log_pow] at hlog
  rw [one_div, Real.log_inv, Real.log_mul hnR.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlog
  push_cast at hlog
  -- estimates
  have f1 : (Fintype.card H.F : ℝ) * n * Real.log (rat t (2*Q) L) ≤ a * H.m * n * e := by
    have : (Fintype.card H.F : ℝ) ≤ a * H.m := by exact_mod_cast H.hF
    have hr0 : 0 ≤ Real.log (rat t (2*Q) L) := Real.log_nonneg (rat_ge h0 h1 _ _)
    gcongr
  have f2 : (Q:ℝ) * (H.Bad L).card * n * ℓ ≤ e * H.m * n := by
    have h3 : (Q:ℝ) * ℓ * η ≤ e := by
      simp only [η]; rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) Q) hℓ]
    calc _ ≤ (Q:ℝ) * (η * H.m) * n * ℓ := by gcongr
      _ = (Q * ℓ * η) * H.m * n := by ring
      _ ≤ _ := by gcongr
  have f3 : 2 * (b:ℝ) * (Real.log n + 1) ≤ e * n := by
    have : ((2*b:ℝ) * (Real.log n / n) + (2*b:ℝ) * (1/(n:ℝ))) * n ≤ e * n := by gcongr
    have e2 : ((2*b:ℝ) * (Real.log n / n) + (2*b:ℝ) * (1/(n:ℝ))) * n = 2 * (b:ℝ) * (Real.log n + 1) := by
      field_simp
    linarith
  have hHm1 : (1:ℝ) ≤ H.m := by exact_mod_cast H.hm
  have f3' : e * n ≤ e * H.m * n := by nlinarith [mul_pos he hnR]
  have f4 : δ * G.Cnt L / G.m ≤ e := by
    have g1 : δ * G.Cnt L ≤ e := by
      simp only [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    have g2 : (1:ℝ) ≤ G.m := by exact_mod_cast G.hm
    rw [div_le_iff₀ hGm]; nlinarith
  rw [add_div] at hH1
  have f5 : Real.log (H.Zt t) ≤ (Real.log (G.Zt t) / G.m + e) * H.m := by
    rw [← div_le_iff₀ hHm]; linarith
  set lG := Real.log (G.Zt t) / G.m
  have f6 : (n:ℝ) * Real.log (H.Zt t) ≤ n * ((lG + e) * H.m) := by gcongr
  have fin : (Real.log β + Q * a * Real.log ((1+t)/2) - (a+3) * e) * (H.m * n) ≤ lG * (H.m * n) := by
    linarith
  exact le_of_mul_le_mul_right fin (by positivity)

/-- **Main bound.** -/
theorem hard_bound (hκ : 0 < κ) {β : ℝ} (hβ : 0 < β) (G : Sys a Q Δ κ)
    (hG : Nonempty (CalD G.q G.R G.C G.π (β^G.m))) :
    β^G.m ≤ Z G.q G.R G.C G.π (fun _ => (1:ℝ)) := by
  have h : ∀ t : ℝ, 0 < t → t < 1 → (β * ((1+t)/2)^(Q*a))^G.m ≤ Z G.q G.R G.C G.π (fun _ => t) := by
    intro t h0 h1
    have hs := soft_bound hκ hβ G hG h0 h1
    have hp := G.Zt_pos h0.le h1
    have hα : 0 < (1+t)/2 := by linarith
    have : Real.log ((β * ((1+t)/2)^(Q*a))^G.m) ≤ Real.log (G.Zt t) := by
      rw [Real.log_pow, Real.log_mul hβ.ne' (by positivity), Real.log_pow]; push_cast; exact hs
    exact (Real.log_le_log_iff (by positivity) hp).mp this
  have c1 : Filter.Tendsto (fun t : ℝ => (β * ((1+t)/2)^(Q*a))^G.m) (nhdsWithin 1 (Set.Iio 1)) (nhds (β^G.m)) := by
    have : Continuous fun t : ℝ => (β * ((1+t)/2)^(Q*a))^G.m := by fun_prop
    have := this.tendsto 1
    norm_num at this
    exact this.mono_left nhdsWithin_le_nhds
  have c2 := ((Z_cont G.q G.R G.C G.π).tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1:ℝ)))
  refine le_of_tendsto_of_tendsto c1 c2 ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with t ht
  exact h t ht.1 ht.2

end LiftStep

end PartL

section PartM
open Finset

namespace LiftStep

section Star
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma box_slice {A : Type*} [AddCommMonoid A] (n : ι → ℕ) (j : ι) (g : (ι → ℕ) → A) :
    ∑ k ∈ box n, g k = ∑ i ∈ range (n j + 1), ∑ k ∈ box (Function.update n j 0), g (Function.update k j i) := by
  rw [← sum_product']
  refine sum_nbij' (fun k => (k j, Function.update k j 0)) (fun p => Function.update p.2 j p.1) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_box] at hk
    rw [mem_product, mem_range, mem_box]
    refine ⟨Nat.lt_succ_of_le (hk j), fun f => ?_⟩
    by_cases h : f = j
    · subst h; simp
    · simpa [h] using hk f
  · rintro ⟨i, k⟩ h
    rw [mem_product, mem_range, mem_box] at h
    rw [mem_box]; intro f
    by_cases hf : f = j
    · subst hf; simpa using Nat.lt_succ_iff.mp h.1
    · simpa [hf] using h.2 f
  · intro k _; simp
  · rintro ⟨i, k⟩ h
    rw [mem_product, mem_range, mem_box] at h
    have h0 : k j = 0 := by simpa using h.2 j
    have : Function.update k j 0 = k := by rw [← h0]; simp
    simp [this]
  · intro k _; simp

lemma rowpol_slice (n : ι → ℕ) (p : (ι → ℕ) → ℝ) (x : ι → ℂ) (j : ι) :
    rowpol n p x = pol (n j) (fun i => ∑ k ∈ box (Function.update n j 0), (p (Function.update k j i) : ℂ) *
      ∏ f ∈ univ.erase j, ((n f).choose (k f) * x f ^ k f)) (x j) := by
  unfold rowpol pol
  rw [box_slice n j]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_prod_erase univ _ (mem_univ j)]
  have : ∏ f ∈ univ.erase j, (((n f).choose (Function.update k j i f) : ℂ) * x f ^ (Function.update k j i f))
      = ∏ f ∈ univ.erase j, (((n f).choose (k f) : ℂ) * x f ^ k f) :=
    prod_congr rfl fun f hf => by rw [Function.update_of_ne (ne_of_mem_erase hf)]
  rw [this, Function.update_self]; ring

/-- polar step in one coordinate of a multivariate array -/
lemma NV.polar {n : ι → ℕ} {p : (ι → ℕ) → ℝ} (h : NV n p) {j : ι} {m : ℕ} (hj : n j = m+1) {e : ℝ} (he : 0 < e) :
    NV (Function.update n j m) (fun k => p k + e * p (Function.update k j (k j + 1))) := by
  intro u hu x hx
  rw [rowpol_slice _ _ _ j]
  have h1 := polar_ne (u := u) (q := m) (p := fun i => ∑ k ∈ box (Function.update n j 0), (p (Function.update k j i) : ℂ) *
      ∏ f ∈ univ.erase j, ((n f).choose (k f) * x f ^ k f)) (fun z hz => by
        have := h u hu (Function.update x j z) (fun f => by
          by_cases hf : f = j
          · subst hf; simpa using hz
          · simpa [hf] using hx f)
        rw [rowpol_slice _ _ _ j, hj, Function.update_self] at this
        have aux : ∀ k : ι → ℕ, ∏ f ∈ univ.erase j, (((n f).choose (k f) : ℂ) * (Function.update x j z f) ^ k f)
            = ∏ f ∈ univ.erase j, (((n f).choose (k f) : ℂ) * x f ^ k f) := fun k =>
          prod_congr rfl fun f hf => by rw [Function.update_of_ne (ne_of_mem_erase hf)]
        simp only [aux] at this
        exact this) (hx j) (pos_mem_Hp hu he)
  rw [Function.update_self]
  convert h1 using 2
  funext i
  rw [Function.update_idem, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  have : ∏ f ∈ univ.erase j, (((Function.update n j m f).choose (k f) : ℂ) * x f ^ k f)
      = ∏ f ∈ univ.erase j, ((n f).choose (k f) * x f ^ k f) :=
    prod_congr rfl fun f hf => by rw [Function.update_of_ne (ne_of_mem_erase hf)]
  rw [this]
  simp only [Function.update_self, Function.update_idem]
  push_cast; ring

/-- the array of `(∑ x)^M`, normalised with all degrees `M` -/
def sa (M : ℕ) (k : ι → ℕ) : ℝ := if ∑ i, k i = M then ∏ i, ((M - k i).factorial : ℝ) else 0

lemma sum_mem_Hp [Nonempty ι] {u : ℂ} {x : ι → ℂ} (hx : ∀ i, x i ∈ Hp u) : ∑ i, x i ∈ Hp u := by
  change 0 < Complex.re _
  rw [mul_sum, Complex.re_sum]
  exact sum_pos (fun i _ => hx i) univ_nonempty

lemma sa_base [Nonempty ι] (M : ℕ) : NV (fun _ : ι => M) (sa M) := by
  intro u hu x hx
  have key : (M.factorial : ℂ) * rowpol (fun _ : ι => M) (sa M) x
      = (M.factorial : ℂ)^(Fintype.card ι) * (∑ i, x i)^M := by
    rw [sum_pow_eq_sum_piAntidiag, mul_sum]
    unfold rowpol
    rw [mul_sum]
    symm
    have hsub : piAntidiag (univ : Finset ι) M ⊆ box fun _ : ι => M := by
      intro k hk
      rw [mem_piAntidiag] at hk
      rw [mem_box]; intro f
      rw [← hk.1]; exact single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (mem_univ f)
    refine (sum_congr rfl fun k hk => ?_).trans (sum_subset hsub fun k _ hk => ?_)
    · have hs := (mem_piAntidiag.mp hk).1
      have hle : ∀ i, k i ≤ M := fun i => mem_box.mp (hsub hk) i
      simp only [sa, hs, ↓reduceIte]
      rw [prod_mul_distrib]
      have e1 : ((∏ i, (k i).factorial : ℕ) : ℂ) * Nat.multinomial univ k = M.factorial := by
        have := Nat.multinomial_spec univ k
        rw [hs] at this; exact_mod_cast this
      have e2 : (M.factorial : ℂ)^(Fintype.card ι) = (∏ i, ((k i).factorial : ℂ)) *
          ((∏ i, ((M - k i).factorial : ℂ)) * ∏ i, (M.choose (k i) : ℂ)) := by
        rw [← prod_mul_distrib, ← prod_mul_distrib]
        have : (M.factorial : ℂ)^(Fintype.card ι) = ∏ _i : ι, (M.factorial : ℂ) := by simp
        rw [this]
        refine prod_congr rfl fun i _ => ?_
        have := Nat.choose_mul_factorial_mul_factorial (hle i)
        rw [← this]; push_cast; ring
      push_cast at e1 ⊢
      rw [e2, ← e1]; ring
    · have hs : ¬ ∑ i, k i = M := fun h => hk (mem_piAntidiag.mpr ⟨h, fun i _ => mem_univ i⟩)
      simp [sa, hs]
  intro h0
  rw [h0, mul_zero] at key
  have h1 : (M.factorial : ℂ) ≠ 0 := by exact_mod_cast M.factorial_ne_zero
  have h2 : ∑ i, x i ≠ 0 := by
    intro h
    have : (0:ℂ) ∈ Hp u := h ▸ sum_mem_Hp hx
    have : 0 < Complex.re _ := this
    simp at this
  exact mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2) key.symm

/-- approximations of the truncated star which are nonvanishing -/
def Appr (M : ℕ) (n : ι → ℕ) : Prop :=
  ∃ A : ℝ → (ι → ℕ) → ℝ, (∀ k, Filter.Tendsto (fun e => A e k) (nhdsWithin 0 (Set.Ioi 0)) (nhds (sa M k))) ∧
    (∀ e k, M ≤ ∑ i, k i → A e k = sa M k) ∧ ∀ e, 0 < e → NV n (A e)

lemma Appr.step {M : ℕ} {n : ι → ℕ} (h : Appr M n) {j : ι} {m : ℕ} (hj : n j = m+1) :
    Appr M (Function.update n j m) := by
  obtain ⟨A, h1, h2, h3⟩ := h
  refine ⟨fun e k => A e k + e * A e (Function.update k j (k j + 1)), ?_, ?_, fun e he => (h3 e he).polar hj he⟩
  · intro k
    have t : Filter.Tendsto (fun e : ℝ => e) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := nhdsWithin_le_nhds
    simpa using (h1 k).add (t.mul (h1 (Function.update k j (k j + 1))))
  · intro e k hk
    have hs : ∑ i, Function.update k j (k j + 1) i = ∑ i, k i + 1 := by
      rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase univ k (mem_univ j), Function.update_self,
        sum_congr rfl fun i hi => Function.update_of_ne (ne_of_mem_erase hi) _ _]; ring
    have h0 : sa M (Function.update k j (k j + 1)) = 0 := by
      rw [sa, if_neg]; omega
    simp only []
    rw [h2 e k hk, h2 e _ (by omega), h0]; ring

lemma appr_all [Nonempty ι] (M : ℕ) : ∀ (d : ℕ) (n : ι → ℕ), (∀ i, n i ≤ M) → ∑ i, (M - n i) = d → Appr M n := by
  intro d
  induction d with
  | zero =>
    intro n hn hd
    have : n = fun _ => M := by
      funext i
      have := (sum_eq_zero_iff.mp hd) i (mem_univ i)
      have := hn i; omega
    rw [this]
    exact ⟨fun _ => sa M, fun k => tendsto_const_nhds, fun _ _ _ => rfl, fun _ _ => sa_base M⟩
  | succ d ih =>
    intro n hn hd
    obtain ⟨j, -, hj⟩ : ∃ j ∈ univ, M - n j ≠ 0 := by
      by_contra hc; push Not at hc
      rw [sum_eq_zero hc] at hd; omega
    have h1 := ih (Function.update n j (n j + 1)) (fun i => by
      by_cases hi : i = j
      · subst hi; simp; omega
      · simpa [hi] using hn i) (by
      rw [← add_sum_erase _ _ (mem_univ j)] at hd ⊢
      rw [Function.update_self, sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]]
      omega)
    have := h1.step (j := j) (m := n j) (by simp)
    simpa using this

open Polynomial in
/-- **The truncated star is nonvanishing.** -/
theorem star_ne [Nonempty ι] (M : ℕ) (n : ι → ℕ) (hn : ∀ i, n i ≤ M)
    (hex : ∃ k ∈ box n, ∑ i, k i = M) : NV n (sa M) := by
  intro u hu x hx
  obtain ⟨A, h1, h2, h3⟩ := appr_all M _ n hn rfl
  set T : ℝ := ∑ k ∈ box n, sa M k * ∏ i : ι, ((n i).choose (k i) : ℝ)
  have hsa : ∀ k : ι → ℕ, 0 ≤ sa M k := fun k => by unfold sa; split_ifs <;> positivity
  have hT : 0 < T := by
    obtain ⟨k, hk, hks⟩ := hex
    refine sum_pos' (fun k _ => mul_nonneg (hsa k) (by positivity)) ⟨k, hk, ?_⟩
    rw [sa, if_pos hks]
    refine mul_pos (prod_pos fun i _ => by positivity) (prod_pos fun i _ => ?_)
    exact_mod_cast Nat.choose_pos (mem_box.mp hk i)
  obtain ⟨j0, -, hj0⟩ := exists_min_image (univ : Finset ι) (fun i => (starRingEnd ℂ u * x i).re) univ_nonempty
  set δ := (starRingEnd ℂ u * x j0).re
  have hδ : 0 < δ := hx j0
  have hu0 : 0 < ‖u‖ := by
    have : u ≠ 0 := by rintro rfl; simp at hu
    positivity
  set U : ℝ → ℂ[X] := fun e => ∑ k ∈ box n, C (((A e k * ∏ i : ι, ((n i).choose (k i) : ℝ) : ℝ) : ℂ)) *
    ∏ i : ι, (X + C (x i))^(k i)
  have hmon : ∀ k : ι → ℕ, (∏ i, (X + C (x i))^(k i)).Monic := fun k =>
    monic_prod_of_monic _ _ fun i _ => (monic_X_add_C _).pow _
  have hdeg : ∀ k : ι → ℕ, (∏ i, (X + C (x i))^(k i)).natDegree = ∑ i, k i := fun k => by
    rw [natDegree_prod_of_monic _ _ fun i _ => (monic_X_add_C _).pow _]
    exact sum_congr rfl fun i _ => by rw [natDegree_pow, natDegree_X_add_C, mul_one]
  have big : ∀ e k, M < ∑ i, k i → A e k = 0 := fun e k h => by
    rw [h2 e k h.le, sa, if_neg h.ne']
  have Udeg : ∀ e, (U e).natDegree ≤ M := fun e => by
    refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
    rcases le_or_gt (∑ i, k i) M with h | h
    · exact (natDegree_C_mul_le _ _).trans ((hdeg k).le.trans h)
    · rw [big e k h]; simp
  have Ucoef : ∀ e, (U e).coeff M = (T : ℂ) := fun e => by
    simp only [U, T, finset_sum_coeff, coeff_C_mul]
    push_cast
    refine sum_congr rfl fun k _ => ?_
    rcases lt_trichotomy (∑ i, k i) M with h | h | h
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact h), sa, if_neg h.ne]; simp
    · have := (hmon k).coeff_natDegree
      rw [hdeg, h] at this
      rw [this, h2 e k h.ge]; simp
    · rw [big e k h, sa, if_neg h.ne']; simp
  have Uev : ∀ e s, (U e).eval s = rowpol n (A e) (fun i => x i + s) := fun e s => by
    simp only [U, rowpol, eval_finset_sum, eval_mul, eval_C, eval_prod, eval_pow, eval_add, eval_X]
    refine sum_congr rfl fun k _ => ?_
    rw [prod_mul_distrib]; push_cast
    simp only [add_comm s]; ring
  have low : ∀ e, 0 < e → T * (δ/‖u‖)^M ≤ ‖rowpol n (A e) x‖ := by
    intro e he
    have hU0 : (U e).coeff M ≠ 0 := by rw [Ucoef]; exact_mod_cast hT.ne'
    have hUne : U e ≠ 0 := by rintro h; rw [h] at hU0; simp at hU0
    have hnd : (U e).natDegree = M := le_antisymm (Udeg e) (le_natDegree_of_ne_zero hU0)
    have hroot : ∀ r ∈ (U e).roots, δ/‖u‖ ≤ ‖r‖ := by
      intro r hr
      by_contra hc
      push Not at hc
      rw [lt_div_iff₀ hu0] at hc
      have := h3 e he u hu (fun i => x i + r) (fun i => by
        change 0 < Complex.re _
        rw [mul_add, Complex.add_re]
        have a1 := hj0 i (mem_univ i)
        have a2 : -(‖u‖ * ‖r‖) ≤ (starRingEnd ℂ u * r).re := by
          have := Complex.abs_re_le_norm (starRingEnd ℂ u * r)
          rw [norm_mul, Complex.norm_conj] at this
          exact (abs_le.mp this).1
        have a3 : δ ≤ (starRingEnd ℂ u * x i).re := a1
        nlinarith)
      rw [← Uev] at this
      exact this ((mem_roots hUne).mp hr)
    have hsp := (IsAlgClosed.splits (U e)).eq_prod_roots
    have hcard : Multiset.card (U e).roots = M := by
      rw [← hnd]; exact (splits_iff_card_roots.mp (IsAlgClosed.splits (U e)))
    have hv : ‖(U e).eval 0‖ = T * ((U e).roots.map fun r => ‖r‖).prod := by
      conv_lhs => rw [hsp]
      have hm : ∀ m : Multiset ℂ, ‖m.prod‖ = (m.map fun x => ‖x‖).prod := fun m =>
        map_multiset_prod (normHom : ℂ →*₀ ℝ) m
      rw [eval_mul, eval_C, norm_mul, eval_multiset_prod, Multiset.map_map, hm, Multiset.map_map]
      congr 1
      · rw [leadingCoeff, hnd, Ucoef, Complex.norm_real, Real.norm_of_nonneg hT.le]
      · simp
    have hx0 : rowpol n (A e) x = (U e).eval 0 := by rw [Uev]; simp
    rw [hx0, hv]
    have gen : ∀ s : Multiset ℂ, (∀ r ∈ s, δ/‖u‖ ≤ ‖r‖) →
        (δ/‖u‖)^(Multiset.card s) ≤ (s.map fun r => ‖r‖).prod := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons r s ih =>
        intro hs
        have a1 := ih fun r hr => hs r (Multiset.mem_cons_of_mem hr)
        have a2 := hs r (Multiset.mem_cons_self _ _)
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
        gcongr
    have := gen _ hroot
    rw [hcard] at this
    gcongr
  have lim : Filter.Tendsto (fun e => ‖rowpol n (A e) x‖) (nhdsWithin 0 (Set.Ioi 0)) (nhds ‖rowpol n (sa M) x‖) := by
    refine Filter.Tendsto.norm ?_
    unfold rowpol
    refine tendsto_finset_sum _ fun k _ => Filter.Tendsto.mul_const _ ?_
    exact (Complex.continuous_ofReal.tendsto _).comp (h1 k)
  have := ge_of_tendsto lim (by filter_upwards [self_mem_nhdsWithin] with e he using low e he)
  have hp : 0 < T * (δ/‖u‖)^M := by positivity
  exact norm_pos_iff.mp (hp.trans_le this)

end Star
end LiftStep

end PartM

section PartN
open Finset

namespace LiftStep

section Base
variable {F V : Type} [Fintype F] [DecidableEq F] [Fintype V] [DecidableEq V]

lemma sum_box_fib {A : Type*} [CommRing A] (r : F → V) (n : F → ℕ) (g : ∀ v, ({f // r f = v} → ℕ) → A) :
    ∑ k ∈ box n, ∏ v, g v (fun f => k f.1) = ∏ v, ∑ j ∈ box (fun f : {f // r f = v} => n f.1), g v j := by
  rw [prod_univ_sum]
  refine sum_nbij' (fun k v f => k f.1) (fun p f => p (r f) ⟨f, rfl⟩) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_box] at hk
    rw [Fintype.mem_piFinset]; intro v; rw [mem_box]; exact fun f => hk f.1
  · intro p hp
    rw [Fintype.mem_piFinset] at hp
    rw [mem_box]; intro f
    exact mem_box.mp (hp (r f)) ⟨f, rfl⟩
  · intro k _; rfl
  · intro p _; funext v f; obtain ⟨f, rfl⟩ := f; rfl
  · intro k _; rfl

/-- fibre-sum indicator -/
def ind (r : F → V) (M : ℕ) (x : F → ℕ) : Prop := ∀ v, ∑ f : {f // r f = v}, x f.1 = M

instance (r : F → V) (M : ℕ) (x : F → ℕ) : Decidable (ind r M x) := by unfold ind; infer_instance

lemma ind_prod {A : Type*} [CommRing A] (r : F → V) (M : ℕ) (x : F → ℕ) (w : F → A) :
    (if ind r M x then ∏ f, w f else 0) =
      ∏ v, if ∑ f : {f // r f = v}, x f.1 = M then ∏ f : {f // r f = v}, w f.1 else 0 := by
  split_ifs with h
  · rw [← Fintype.prod_fiberwise r w]
    exact prod_congr rfl fun v _ => by rw [if_pos (h v)]
  · unfold ind at h; push Not at h
    obtain ⟨v, hv⟩ := h
    exact (prod_eq_zero (mem_univ v) (if_neg hv)).symm

open Polynomial in
lemma coeff_box {ι : Type} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (M : ℕ) (w : ι → ℕ → ℚ) :
    ∑ j ∈ box n, (if ∑ i, j i = M then ∏ i, w i (j i) else 0)
      = (∏ i, ∑ a ∈ range (n i + 1), C (w i a) * X ^ a : ℚ[X]).coeff M := by
  rw [prod_univ_sum, finset_sum_coeff]
  have hb : box n = Fintype.piFinset fun i => range (n i + 1) := by
    ext k; rw [mem_box, Fintype.mem_piFinset]; simp [Nat.lt_succ_iff]
  rw [hb]
  refine sum_congr rfl fun k _ => ?_
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← map_prod, coeff_C_mul, coeff_X_pow]
  by_cases h : ∑ i, k i = M
  · simp [h]
  · rw [if_neg h, if_neg (Ne.symm h), mul_zero]

open Polynomial in
lemma gen (r : F → V) (n : F → ℕ) (M : ℕ) (w : F → ℕ → ℚ) :
    ∑ x ∈ box n, (if ind r M x then ∏ f, w f (x f) else 0)
      = ∏ v, (∏ f : {f // r f = v}, ∑ a ∈ range (n f.1 + 1), C (w f.1 a) * X ^ a : ℚ[X]).coeff M := by
  simp_rw [← coeff_box]
  rw [← sum_box_fib r n (fun v j => if ∑ i, j i = M then ∏ i, w i.1 (j i) else 0)]
  exact sum_congr rfl fun x _ => ind_prod r M x _

open Polynomial in
lemma binom_poly (b : ℕ) : (∑ a ∈ range (b+1), C ((b.choose a : ℕ) : ℚ) * X ^ a : ℚ[X]) = (1 + X)^b := by
  rw [add_comm (1 : ℚ[X]) X, add_pow]
  refine sum_congr rfl fun a _ => ?_
  simp [mul_comm]

/-- total mass -/
lemma vand (r : F → V) (b : F → ℕ) (N M : ℕ) (hb : ind r N b) :
    ∑ x ∈ box b, (if ind r M x then ∏ f, (((b f).choose (x f) : ℕ) : ℚ) else 0) = (N.choose M : ℚ)^(Fintype.card V) := by
  rw [gen r b M (fun f a => (((b f).choose a : ℕ) : ℚ))]
  simp_rw [binom_poly, prod_pow_eq_pow_sum]
  rw [prod_congr rfl fun v _ => by rw [hb v, Polynomial.coeff_one_add_X_pow]]
  simp

open Polynomial in
/-- one-coordinate marginal -/
lemma vand1 (r : F → V) (b : F → ℕ) (N M : ℕ) (hb : ind r N b) (f0 : F) (i : ℕ) (hi : i ≤ b f0) (hiM : i ≤ M) :
    (∑ x ∈ box b, if x f0 = i then (if ind r M x then ∏ f, (((b f).choose (x f) : ℕ) : ℚ) else 0) else 0) * (N.choose M : ℚ)
      = (N.choose M : ℚ)^(Fintype.card V) * ((b f0).choose i * (N - b f0).choose (M - i)) := by
  set w : F → ℕ → ℚ := fun f a => if f = f0 ∧ a ≠ i then 0 else (((b f).choose a : ℕ) : ℚ)
  have e : ∀ x : F → ℕ, (if x f0 = i then (if ind r M x then ∏ f, (((b f).choose (x f) : ℕ) : ℚ) else 0) else 0)
      = if ind r M x then ∏ f, w f (x f) else 0 := by
    intro x
    by_cases h : x f0 = i
    · rw [if_pos h]
      congr 1
      refine prod_congr rfl fun f _ => ?_
      simp only [w]
      rw [if_neg]; rintro ⟨rfl, h2⟩; exact h2 h
    · rw [if_neg h]
      have : ∏ f, w f (x f) = 0 := prod_eq_zero (mem_univ f0) (by simp [w, h])
      rw [this]; simp
  simp_rw [e]
  rw [gen r b M w]
  have P1 : ∀ f, f ≠ f0 → (∑ a ∈ range (b f + 1), C (w f a) * X ^ a : ℚ[X]) = (1+X)^(b f) := fun f hf => by
    rw [← binom_poly]; exact sum_congr rfl fun a _ => by simp [w, hf]
  have P0 : (∑ a ∈ range (b f0 + 1), C (w f0 a) * X ^ a : ℚ[X]) = C (((b f0).choose i : ℕ) : ℚ) * X ^ i := by
    rw [sum_eq_single i]
    · simp [w]
    · intro a _ ha; simp [w, ha]
    · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_of_le hi)) h
  rw [← mul_prod_erase univ _ (mem_univ (r f0))]
  have h1 : ∏ v ∈ univ.erase (r f0), (∏ f : {f // r f = v}, ∑ a ∈ range (b f.1 + 1), C (w f.1 a) * X ^ a : ℚ[X]).coeff M
      = (N.choose M : ℚ)^(Fintype.card V - 1) := by
    rw [prod_congr rfl fun v hv => by
      rw [prod_congr rfl fun f _ => P1 f.1 (fun h => ne_of_mem_erase hv (by rw [← h, f.2])),
        prod_pow_eq_pow_sum, hb v, coeff_one_add_X_pow]]
    rw [prod_const, card_erase_of_mem (mem_univ _), card_univ]
  have h2 : (∏ f : {f // r f = r f0}, ∑ a ∈ range (b f.1 + 1), C (w f.1 a) * X ^ a : ℚ[X]).coeff M
      = (b f0).choose i * (N - b f0).choose (M - i) := by
    rw [← mul_prod_erase univ _ (mem_univ (⟨f0, rfl⟩ : {f // r f = r f0})), P0,
      prod_congr rfl fun f hf => P1 f.1 (fun h => ne_of_mem_erase hf (Subtype.ext h)), prod_pow_eq_pow_sum]
    have : ∑ f ∈ univ.erase (⟨f0, rfl⟩ : {f // r f = r f0}), b f.1 = N - b f0 := by
      have := hb (r f0)
      rw [← add_sum_erase _ _ (mem_univ (⟨f0, rfl⟩ : {f // r f = r f0}))] at this
      simp only [] at this; omega
    rw [this, mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos hiM, coeff_one_add_X_pow]
  rw [h1, h2]
  have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r f0⟩
  obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero this.ne'
  rw [hc, Nat.succ_sub_one, pow_succ]; ring

lemma ex_sum (s : Finset F) (n : F → ℕ) : ∀ M, M ≤ ∑ f ∈ s, n f → ∃ k : F → ℕ, (∀ f, k f ≤ n f) ∧ ∑ f ∈ s, k f = M := by
  induction s using Finset.induction_on with
  | empty => intro M h; exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simpa using h.antisymm (by simp) |>.symm⟩
  | insert a s ha ih =>
    intro M h
    rw [sum_insert ha] at h
    obtain ⟨k, h1, h2⟩ := ih (M - min M (n a)) (by omega)
    refine ⟨Function.update k a (min M (n a)), fun f => ?_, ?_⟩
    · by_cases hf : f = a
      · subst hf; simp
      · simpa [hf] using h1 f
    · have e : ∑ f ∈ s, Function.update k a (min M (n a)) f = ∑ f ∈ s, k f :=
        sum_congr rfl fun f hf => Function.update_of_ne (ne_of_mem_of_not_mem hf ha) _ _
      rw [sum_insert ha, Function.update_self, e, h2]
      omega

lemma fib_sum (r : F → V) (v : V) (x : F → ℕ) : ∑ f : {f // r f = v}, x f.1 = ∑ f ∈ univ.filter (fun f => r f = v), x f :=
  (sum_subtype _ (fun f => by simp) x).symm

/-- feasible configuration with prescribed value -/
lemma ex_conf (r : F → V) (b : F → ℕ) (M M' : ℕ) (hb : ind r (M+M') b) (f0 : F) (i : ℕ) (h1 : i ≤ b f0) (h2 : i ≤ M)
    (h3 : b f0 - M' ≤ i) : ∃ x : F → ℕ, (∀ f, x f ≤ b f) ∧ ind r M x ∧ x f0 = i := by
  have H : ∀ v, ∃ k : F → ℕ, (∀ f, k f ≤ b f) ∧ ∑ f ∈ univ.filter (fun f => r f = v), k f = M ∧ (v = r f0 → k f0 = i) := by
    intro v
    have hv := hb v
    rw [fib_sum] at hv
    by_cases h : v = r f0
    · have hm : f0 ∈ univ.filter (fun f => r f = v) := by simp [h]
      rw [← add_sum_erase _ _ hm] at hv
      obtain ⟨k, k1, k2⟩ := ex_sum ((univ.filter (fun f => r f = v)).erase f0) b (M - i) (by omega)
      refine ⟨Function.update k f0 i, fun f => ?_, ?_, fun _ => by simp⟩
      · by_cases hf : f = f0
        · subst hf; simpa using h1
        · simpa [hf] using k1 f
      · rw [← add_sum_erase _ _ hm, Function.update_self,
          sum_congr rfl fun f hf => Function.update_of_ne (ne_of_mem_erase hf) _ _, k2]; omega
    · obtain ⟨k, k1, k2⟩ := ex_sum (univ.filter (fun f => r f = v)) b M (by omega)
      exact ⟨k, k1, k2, fun h' => absurd h' h⟩
  choose K k1 k2 k3 using H
  refine ⟨fun f => K (r f) f, fun f => k1 _ f, fun v => ?_, k3 _ rfl⟩
  rw [fib_sum r v (fun f => K (r f) f), ← k2 v]
  exact sum_congr rfl fun f hf => by rw [(mem_filter.mp hf).2]

lemma window (r : F → V) (b : F → ℕ) (M M' : ℕ) (hb : ind r (M+M') b) {x : F → ℕ} (hx : ∀ f, x f ≤ b f)
    (h : ind r M x) (f : F) : b f - M' ≤ x f ∧ x f ≤ M := by
  have h1 := h (r f)
  have h2 := hb (r f)
  rw [← add_sum_erase _ _ (mem_univ (⟨f, rfl⟩ : {g // r g = r f}))] at h1 h2
  have h3 : ∑ g ∈ univ.erase (⟨f, rfl⟩ : {g // r g = r f}), x g.1 ≤ ∑ g ∈ univ.erase (⟨f, rfl⟩ : {g // r g = r f}), b g.1 :=
    sum_le_sum fun g _ => hx g.1
  simp only [] at h1 h2
  omega

lemma cap_le {r : F → V} {b : F → ℕ} {N : ℕ} (hb : ind r N b) (f : F) : b f ≤ N := by
  rw [← hb (r f)]
  exact single_le_sum (f := fun g : {g // r g = r f} => b g.1) (fun _ _ => Nat.zero_le _) (mem_univ ⟨f, rfl⟩)

end Base
end LiftStep

end PartN

section PartO
open Finset

namespace LiftStep

section Conf
variable {F V : Type} [Fintype F] [DecidableEq F] [Fintype V] [DecidableEq V]

def lo (M' b : ℕ) : ℕ := b - M'
def qq (M M' b : ℕ) : ℕ := min b M - (b - M')

lemma qq_symm {M M' b : ℕ} (h : b ≤ M + M') : qq M' M b = qq M M' b := by unfold qq; omega

/-- local weight -/
noncomputable def al (M b x : ℕ) : ℝ := ((min b M).choose x : ℝ) * ((M - x).factorial : ℝ)

/-- row array in the common window frame -/
noncomputable def RR (r : F → V) (b : F → ℕ) (M M' : ℕ) (k : F → ℕ) : ℝ :=
  if ind r M (fun f => lo M' (b f) + k f) then
    ∏ f, al M (b f) (lo M' (b f) + k f) / ((qq M M' (b f)).choose (k f) : ℝ) else 0

lemma RR_loc (r : F → V) (b : F → ℕ) (M M' : ℕ) : Loc r (RR r b M M') := by
  refine ⟨fun v k => if ∑ f : {f // r f = v}, (lo M' (b f.1) + k f.1) = M then
    ∏ f : {f // r f = v}, al M (b f.1) (lo M' (b f.1) + k f.1) / ((qq M M' (b f.1)).choose (k f.1) : ℝ) else 0, ?_, ?_⟩
  · intro v k k' h
    have : ∀ f : {f // r f = v}, k f.1 = k' f.1 := fun f => h f.1 f.2
    simp only [this]
  · intro k; exact ind_prod r M _ _

lemma al_pos {M b x : ℕ} (h : x ≤ min b M) : 0 < al M b x :=
  mul_pos (by exact_mod_cast Nat.choose_pos h) (by positivity)

lemma RR_nn (r : F → V) (b : F → ℕ) (M M' : ℕ) (k : F → ℕ) : 0 ≤ RR r b M M' k := by
  unfold RR al; split_ifs <;> positivity

lemma RR_pos {r : F → V} {b : F → ℕ} {M M' : ℕ} (hb : ind r (M+M') b) {x : F → ℕ} (hx : ∀ f, x f ≤ b f)
    (h : ind r M x) : (fun f => x f - lo M' (b f)) ∈ box (fun f => qq M M' (b f)) ∧
      0 < RR r b M M' (fun f => x f - lo M' (b f)) := by
  have hw := window r b M M' hb hx h
  have e : (fun f => lo M' (b f) + (x f - lo M' (b f))) = x := by funext f; have := hw f; unfold lo; omega
  have hq : ∀ f, x f - lo M' (b f) ≤ qq M M' (b f) := fun f => by
    have := hw f; have := hx f; unfold qq lo; omega
  refine ⟨mem_box.mpr hq, ?_⟩
  have e' : ∀ f, lo M' (b f) + (x f - lo M' (b f)) = x f := fun f => congrFun e f
  unfold RR
  simp only [e']
  rw [if_pos h]
  refine prod_pos fun f _ => div_pos (al_pos (le_min (hx f) (hw f).2)) ?_
  exact_mod_cast Nat.choose_pos (hq f)

lemma RR_sup {r : F → V} {b : F → ℕ} {M M' : ℕ} (hb : ind r (M+M') b) : Sup (fun f => qq M M' (b f)) (RR r b M M') := by
  have ext : ∀ f, ∀ i ≤ qq M M' (b f), ∃ k ∈ box (fun f => qq M M' (b f)), k f = i ∧ 0 < RR r b M M' k := by
    intro f i hi
    have hN := cap_le hb f
    obtain ⟨x, x1, x2, x3⟩ := ex_conf r b M M' hb f (lo M' (b f) + i) (by unfold qq lo at *; omega)
      (by unfold qq lo at *; omega) (by unfold lo; omega)
    obtain ⟨h1, h2⟩ := RR_pos hb x1 x2
    exact ⟨_, h1, by simp [x3], h2⟩
  refine ⟨RR_nn r b M M', ?_, ext⟩
  have : ∃ x : F → ℕ, (∀ f, x f ≤ b f) ∧ ind r M x := by
    choose K k1 k2 using fun v => ex_sum (univ.filter (fun f => r f = v)) b M (by
      have := hb v; rw [fib_sum] at this; omega)
    refine ⟨fun f => K (r f) f, fun f => k1 _ f, fun v => ?_⟩
    rw [fib_sum r v (fun f => K (r f) f), ← k2 v]
    exact sum_congr rfl fun f hf => by rw [(mem_filter.mp hf).2]
  obtain ⟨x, x1, x2⟩ := this
  exact ⟨_, RR_pos hb x1 x2⟩

/-- change of frame -/
lemma sum_frame {A : Type*} [AddCommMonoid A] (n l : F → ℕ) (hl : ∀ f, l f ≤ n f) (G : (F → ℕ) → A)
    (h0 : ∀ x ∈ box n, (∃ f, x f < l f) → G x = 0) :
    ∑ k ∈ box (fun f => n f - l f), G (fun f => l f + k f) = ∑ x ∈ box n, G x := by
  symm
  rw [← sum_filter_add_sum_filter_not (box n) (fun x => ∀ f, l f ≤ x f)]
  rw [sum_eq_zero (s := (box n).filter fun x => ¬ ∀ f, l f ≤ x f) fun x hx => by
    rw [mem_filter] at hx
    have := hx.2; push Not at this
    exact h0 x hx.1 this, add_zero]
  refine sum_nbij' (fun x f => x f - l f) (fun k f => l f + k f) ?_ ?_ ?_ ?_ ?_
  · intro x hx; rw [mem_filter, mem_box] at hx
    rw [mem_box]; intro f; have := hx.1 f; have := hx.2 f; omega
  · intro k hk; rw [mem_box] at hk
    rw [mem_filter, mem_box]
    exact ⟨fun f => by beta_reduce; have := hk f; have := hl f; beta_reduce at *; omega, fun f => by beta_reduce; omega⟩
  · intro x hx; rw [mem_filter] at hx; funext f; have := hx.2 f; beta_reduce; omega
  · intro k _; funext f; beta_reduce; omega
  · intro x hx; rw [mem_filter] at hx; congr 1; funext f; have := hx.2 f; beta_reduce; omega

lemma ne_zero_Hp {u z : ℂ} (h : z ∈ Hp u) : z ≠ 0 := by
  rintro rfl
  have : 0 < Complex.re _ := h
  simp at this

lemma RR_nv {r : F → V} {b : F → ℕ} {M M' : ℕ} (hb : ind r (M+M') b) (hM : 0 < M) :
    NV (fun f => qq M M' (b f)) (RR r b M M') := by
  intro u hu z hz
  set n : F → ℕ := fun f => min (b f) M
  have hN := cap_le hb
  have hS : ∀ v, rowpol (fun f : {f // r f = v} => n f.1) (sa M) (fun f => z f.1) ≠ 0 := by
    intro v
    haveI : Nonempty {f // r f = v} := by
      by_contra hc
      rw [not_nonempty_iff] at hc
      have := hb v
      rw [univ_eq_empty, sum_empty] at this; omega
    refine star_ne M _ (fun f => min_le_right _ _) ?_ u hu _ (fun f => hz f.1)
    obtain ⟨k, hk, hkp⟩ := (RR_sup hb).ex
    have hi : ind r M (fun f => lo M' (b f) + k f) := by
      by_contra hc; rw [RR, if_neg hc] at hkp; exact lt_irrefl _ hkp
    refine ⟨fun f => lo M' (b f.1) + k f.1, mem_box.mpr fun f => ?_, hi v⟩
    have := mem_box.mp hk f.1
    have := hN f.1
    simp only [n, qq, lo] at *; omega
  have key : (∏ f, z f ^ (lo M' (b f))) * rowpol (fun f => qq M M' (b f)) (RR r b M M') z
      = ∏ v, rowpol (fun f : {f // r f = v} => n f.1) (sa M) (fun f => z f.1) := by
    unfold rowpol
    rw [← sum_box_fib r n (fun v j => (sa M j : ℂ) * ∏ i : {f // r f = v}, ((n i.1).choose (j i) * z i.1 ^ j i))]
    have e1 : ∀ x : F → ℕ, ∏ v, ((sa M (fun f : {f // r f = v} => x f.1) : ℂ) * ∏ i : {f // r f = v}, ((n i.1).choose (x i.1) * z i.1 ^ x i.1))
        = if ind r M x then ∏ f, ((al M (b f) (x f) : ℂ) * z f ^ x f) else 0 := by
      intro x
      rw [ind_prod]
      refine prod_congr rfl fun v _ => ?_
      unfold sa
      split_ifs with h
      · push_cast; rw [← prod_mul_distrib]
        refine prod_congr rfl fun f _ => ?_
        simp only [al, n]; push_cast; ring
      · simp
    simp_rw [e1]
    rw [← sum_frame n (fun f => lo M' (b f)) (fun f => by have := hN f; simp only [n, lo]; omega)
      (fun x => if ind r M x then ∏ f, ((al M (b f) (x f) : ℂ) * z f ^ x f) else 0)
      (fun x hx ⟨f, hf⟩ => if_neg fun h => by
        have := (window r b M M' hb (fun f => (mem_box.mp hx f).trans (min_le_left _ _)) h f).1
        simp only [lo] at hf; omega)]
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    unfold RR
    split_ifs with h
    · push_cast
      rw [← prod_mul_distrib, ← prod_mul_distrib]
      refine prod_congr rfl fun f _ => ?_
      have : ((qq M M' (b f)).choose (k f) : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (mem_box.mp hk f)).ne'
      rw [pow_add]; field_simp
    · simp
  intro h0
  rw [h0, mul_zero] at key
  exact prod_ne_zero_iff.mpr (fun v _ => hS v) key.symm

end Conf

section Rev
variable {F V : Type} [Fintype F] [DecidableEq F] [Fintype V] [DecidableEq V]

def rv (q : F → ℕ) (k : F → ℕ) : F → ℕ := fun f => q f - k f

lemma rv_mem (q k : F → ℕ) : rv q k ∈ box q := mem_box.mpr fun f => Nat.sub_le _ _
lemma rv_rv {q k : F → ℕ} (h : k ∈ box q) : rv q (rv q k) = k := by
  funext f; have := mem_box.mp h f; simp only [rv]; omega

lemma sum_rv {A : Type*} [AddCommMonoid A] (q : F → ℕ) (G : (F → ℕ) → A) :
    ∑ k ∈ box q, G (rv q k) = ∑ k ∈ box q, G k :=
  sum_nbij' (rv q) (rv q) (fun k _ => rv_mem q k) (fun k _ => rv_mem q k) (fun _ h => rv_rv h) (fun _ h => rv_rv h) fun _ _ => rfl

lemma Sup.rev {q : F → ℕ} {R} (h : Sup q R) : Sup q (fun k => R (rv q k)) := by
  refine ⟨fun k => h.nn _, ?_, ?_⟩
  · obtain ⟨k, h1, h2⟩ := h.ex
    exact ⟨rv q k, rv_mem q k, by simpa only [rv_rv h1] using h2⟩
  · intro f i hi
    obtain ⟨k, h1, h2, h3⟩ := h.ext f (q f - i) (Nat.sub_le _ _)
    exact ⟨rv q k, rv_mem q k, by simp only [rv]; omega, by simpa only [rv_rv h1] using h3⟩

lemma Loc.rev {r : F → V} {R} (q : F → ℕ) (h : Loc r R) : Loc r (fun k => R (rv q k)) := by
  obtain ⟨ρ, h1, h2⟩ := h
  exact ⟨fun v k => ρ v (rv q k), fun v k k' hk => h1 v _ _ fun f hf => by simp only [rv, hk f hf], fun k => h2 _⟩

lemma NV.rev {q : F → ℕ} {R} (h : NV q R) : NV q (fun k => R (rv q k)) := by
  intro u hu y hy
  have hy0 : ∀ f, y f ≠ 0 := fun f => ne_zero_Hp (hy f)
  have h1 := h (starRingEnd ℂ u) (by simpa using hu) (fun f => (y f)⁻¹) (fun f => by
    have a : 0 < (starRingEnd ℂ u * y f).re := hy f
    change 0 < (starRingEnd ℂ (starRingEnd ℂ u) * (y f)⁻¹).re
    rw [Complex.conj_conj, Complex.inv_def, ← mul_assoc, Complex.re_mul_ofReal]
    have e : (u * starRingEnd ℂ (y f)).re = (starRingEnd ℂ u * y f).re := by
      simp [Complex.mul_re]
    rw [e]
    exact mul_pos a (inv_pos.mpr (Complex.normSq_pos.mpr (hy0 f))))
  have key : rowpol q (fun k => R (rv q k)) y = (∏ f, y f ^ q f) * rowpol q R (fun f => (y f)⁻¹) := by
    unfold rowpol
    rw [← sum_rv q (fun k => ((R k : ℝ) : ℂ) * ∏ f, (((q f).choose (k f) : ℂ) * ((y f)⁻¹) ^ k f)), mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [mul_left_comm, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun f _ => ?_
    have hf := mem_box.mp hk f
    simp only [rv]
    rw [Nat.choose_symm hf, inv_pow]
    have : y f ^ q f = y f ^ k f * y f ^ (q f - k f) := by rw [← pow_add]; congr 1; omega
    rw [this]
    have := pow_ne_zero (q f - k f) (hy0 f)
    field_simp
  rw [key]
  exact mul_ne_zero (prod_ne_zero_iff.mpr fun f _ => pow_ne_zero _ (hy0 f)) h1

end Rev
end LiftStep

end PartO

section PartP
open Finset

namespace LiftStep

section Cal
variable {F V W : Type} [Fintype F] [DecidableEq F] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

lemma sum_win {A : Type*} [AddCommMonoid A] {r : F → V} {b : F → ℕ} {M M' : ℕ} (hb : ind r (M+M') b)
    (G : (F → ℕ) → A) (h0 : ∀ x, ¬ ind r M x → G x = 0) :
    ∑ k ∈ box (fun f => qq M M' (b f)), G (fun f => lo M' (b f) + k f) = ∑ x ∈ box b, G x := by
  have hN := cap_le hb
  have h1 := sum_frame (fun f => min (b f) M) (fun f => lo M' (b f)) (fun f => by have := hN f; simp only [lo]; omega)
    G (fun x hx ⟨f, hf⟩ => h0 x fun h => by
        have := (window r b M M' hb (fun f => (mem_box.mp hx f).trans (min_le_left _ _)) h f).1
        simp only [lo] at hf; omega)
  refine Eq.trans h1 (sum_subset (fun x hx => mem_box.mpr fun f => (mem_box.mp hx f).trans (min_le_left _ _)) ?_)
  intro x hx hx'
  refine h0 x fun h => hx' (mem_box.mpr fun f => le_min (mem_box.mp hx f) ?_)
  exact (window r b M M' hb (mem_box.mp hx) h f).2

def mu (r : F → V) (b : F → ℕ) (M M' : ℕ) (k : F → ℕ) : ℚ :=
  (if ind r M (fun f => lo M' (b f) + k f) then ∏ f, (((b f).choose (lo M' (b f) + k f) : ℕ) : ℚ) else 0)
    / ((M+M').choose M : ℚ)^(Fintype.card V)

lemma chN (M M' : ℕ) : (0:ℚ) < ((M+M').choose M : ℚ) := by exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _)

lemma mu_nn (r : F → V) (b : F → ℕ) (M M' : ℕ) (k) : 0 ≤ mu r b M M' k := by
  unfold mu; split_ifs <;> positivity

lemma mu_sum {r : F → V} {b : F → ℕ} {M M' : ℕ} (hb : ind r (M+M') b) :
    ∑ k ∈ box (fun f => qq M M' (b f)), mu r b M M' k = 1 := by
  unfold mu
  rw [← sum_div, sum_win hb (fun x => if ind r M x then ∏ f, (((b f).choose (x f) : ℕ) : ℚ) else 0) (fun x h => if_neg h),
    vand r b (M+M') M hb]
  exact div_self (pow_ne_zero _ (chN M M').ne')

lemma mu_marg {r : F → V} {b : F → ℕ} {M M' : ℕ} (hb : ind r (M+M') b) (f : F) (i : ℕ) (hi : i ≤ qq M M' (b f)) :
    ∑ k ∈ box (fun f => qq M M' (b f)), (if k f = i then mu r b M M' k else 0)
      = ((b f).choose (lo M' (b f) + i) : ℚ) * ((M + M' - b f).choose (M - (lo M' (b f) + i))) / ((M+M').choose M) := by
  have hN := cap_le hb f
  have h1 := sum_win hb (fun x => if x f = lo M' (b f) + i then
    (if ind r M x then ∏ f, (((b f).choose (x f) : ℕ) : ℚ) else 0) else 0) (fun x h => by simp [h])
  have h2 := vand1 r b (M+M') M hb f (lo M' (b f) + i) (by unfold qq lo at *; omega) (by unfold qq lo at *; omega)
  rw [← h1] at h2
  have hC := (chN M M').ne'
  have e : ∀ k : F → ℕ, (if k f = i then mu r b M M' k else 0) = (if lo M' (b f) + k f = lo M' (b f) + i then
    (if ind r M (fun f => lo M' (b f) + k f) then ∏ f, (((b f).choose (lo M' (b f) + k f) : ℕ) : ℚ) else 0) else 0)
      / ((M+M').choose M : ℚ)^(Fintype.card V) := by
    intro k
    simp only [Nat.add_left_cancel_iff]
    split_ifs with h h' <;> simp [mu, *]
  rw [sum_congr rfl fun k _ => e k, ← sum_div, div_eq_div_iff (pow_ne_zero _ hC) hC]
  rw [h2]; ring

noncomputable def uu (M M' b i : ℕ) : ℝ :=
  (b.choose (lo M' b + i) : ℝ) * ((qq M M' b).choose i : ℝ) / al M b (lo M' b + i)

lemma win_le {M M' b i : ℕ} (hN : b ≤ M + M') (hi : i ≤ qq M M' b) : lo M' b + i ≤ min b M := by
  unfold qq lo at *; omega

lemma uu_pos {M M' b i : ℕ} (hN : b ≤ M + M') (hi : i ≤ qq M M' b) : 0 < uu M M' b i := by
  have := win_le hN hi
  refine div_pos (mul_pos ?_ ?_) (al_pos this)
  · exact_mod_cast Nat.choose_pos (this.trans (min_le_left _ _))
  · exact_mod_cast Nat.choose_pos hi

lemma RR_uu {r : F → V} {b : F → ℕ} {M M' : ℕ} (hb : ind r (M+M') b) (k : F → ℕ)
    (hk : k ∈ box (fun f => qq M M' (b f))) :
    RR r b M M' k * ∏ f, uu M M' (b f) (k f) = ((M+M').choose M : ℝ)^(Fintype.card V) * (mu r b M M' k : ℚ) := by
  have hC : ((M+M').choose M : ℝ) ≠ 0 := by exact_mod_cast (chN M M').ne'
  unfold RR mu
  split_ifs with h
  · push_cast
    rw [← prod_mul_distrib, mul_div_cancel₀ _ (pow_ne_zero _ hC)]
    refine prod_congr rfl fun f _ => ?_
    have hf := mem_box.mp hk f
    have h1 := (al_pos (win_le (cap_le hb f) hf)).ne'
    have h2 : ((qq M M' (b f)).choose (k f) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hf).ne'
    unfold uu; field_simp
  · simp

noncomputable def kap (M M' b : ℕ) : ℝ :=
  ((min b M).factorial * (min b M').factorial * (M+M'-b).factorial : ℝ) / ((qq M M' b).factorial * b.factorial)

lemma kap_pos (M M' b : ℕ) : 0 < kap M M' b := by unfold kap; positivity

lemma loc_id {M M' b k : ℕ} (hN : b ≤ M + M') (hk : k ≤ qq M M' b) :
    al M b (lo M' b + k) * al M' b (b - (lo M' b + k)) * ((M+M'-b).choose (M - (lo M' b + k)) : ℝ)
      = kap M M' b * (b.choose (lo M' b + k)) * ((qq M M' b).choose k) := by
  have hx := win_le hN hk
  obtain ⟨x, hxe⟩ : ∃ x, x = lo M' b + k := ⟨_, rfl⟩
  rw [← hxe] at hx ⊢
  have a1 := Nat.choose_mul_factorial_mul_factorial hx
  have a2 := Nat.choose_mul_factorial_mul_factorial (n := min b M') (k := b - x) (by unfold lo at hxe; omega)
  have a3 := Nat.choose_mul_factorial_mul_factorial (n := M+M'-b) (k := M - x) (by unfold lo at hxe; omega)
  have a4 := Nat.choose_mul_factorial_mul_factorial (n := b) (k := x) (by omega)
  have a5 := Nat.choose_mul_factorial_mul_factorial hk
  rw [show M+M'-b-(M-x) = M' - (b-x) by unfold lo at hxe; omega] at a3
  rw [show min b M' - (b-x) = k by unfold lo at hxe; unfold qq at hk; omega] at a2
  rw [show qq M M' b - k = min b M - x by unfold lo at hxe; unfold qq at *; omega] at a5
  unfold kap al
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff (by positivity)]
  have a1' := congrArg (Nat.cast (R := ℝ)) a1
  have a2' := congrArg (Nat.cast (R := ℝ)) a2
  have a3' := congrArg (Nat.cast (R := ℝ)) a3
  have a4' := congrArg (Nat.cast (R := ℝ)) a4
  have a5' := congrArg (Nat.cast (R := ℝ)) a5
  push_cast at a1' a2' a3' a4' a5'
  rw [← a1', ← a2', ← a3', ← a4', ← a5']; ring

lemma ind_compl {s : F → W} {b : F → ℕ} {M M' : ℕ} (hb : ind s (M+M') b) {x : F → ℕ} (hx : ∀ f, x f ≤ b f) :
    ind s M' (fun f => b f - x f) ↔ ind s M x := by
  refine forall_congr' fun v => ?_
  have h1 := hb v
  have : ∑ f : {f // s f = v}, (b f.1 - x f.1) + ∑ f : {f // s f = v}, x f.1 = M + M' := by
    rw [← sum_add_distrib, ← h1]; exact sum_congr rfl fun f _ => Nat.sub_add_cancel (hx f.1)
  constructor <;> intro h <;> beta_reduce at h ⊢ <;> omega

lemma ind_comm' {s : F → W} {b : F → ℕ} {M M' : ℕ} (hb : ind s (M+M') b) : ind s (M'+M) b := by rwa [Nat.add_comm]

/-- the calibration of the base system -/
noncomputable def cal (r : F → V) (s : F → W) (b : F → ℕ) (M M' : ℕ) (hr : ind r (M+M') b) (hs : ind s (M+M') b) :
    CalD (fun f => qq M M' (b f)) (RR r b M M') (fun l => RR s b M' M (rv (fun f => qq M M' (b f)) l)) 1
      (((M+M').choose M : ℝ)^(Fintype.card V) * ((M+M').choose M : ℝ)^(Fintype.card W)
        * ∏ f, (kap M M' (b f) / ((M+M').choose M : ℝ))) := by
  have hN := cap_le hr
  have hN' : ∀ f, b f ≤ M' + M := fun f => by have := hN f; omega
  have hs' := ind_comm' hs
  have hq : (fun f => qq M' M (b f)) = fun f => qq M M' (b f) := funext fun f => qq_symm (hN f)
  have hC : (0:ℝ) < ((M+M').choose M : ℝ) := by exact_mod_cast chN M M'
  have hCe : (M'+M).choose M' = (M+M').choose M := by
    rw [Nat.add_comm M' M]; exact (Nat.choose_symm_add).symm
  refine
  { μ := mu r b M M'
    ν := fun l => mu s b M' M (rv (fun f => qq M M' (b f)) l)
    u := fun f i => uu M M' (b f) i
    w := fun f i => uu M' M (b f) (qq M M' (b f) - i)
    AR := ((M+M').choose M : ℝ)^(Fintype.card V)
    AC := ((M+M').choose M : ℝ)^(Fintype.card W)
    lam := fun f => kap M M' (b f) / ((M+M').choose M : ℝ)
    μ0 := mu_nn r b M M'
    ν0 := fun l => mu_nn s b M' M _
    μ1 := mu_sum hr
    ν1 := ?_
    marg := ?_
    uR := RR_uu hr
    wC := ?_
    u0 := fun f i hi => uu_pos (hN f) hi
    w0 := fun f i hi => uu_pos (hN' f) (by rw [qq_symm (hN f)]; exact Nat.sub_le _ _)
    link := ?_
    AR0 := pow_pos hC _
    AC0 := pow_pos hC _
    lam0 := fun f => div_pos (kap_pos _ _ _) hC
    B0 := mul_pos (mul_pos (pow_pos hC _) (pow_pos hC _)) (prod_pos fun f _ => div_pos (kap_pos _ _ _) hC)
    hB := le_rfl }
  · rw [sum_rv (fun f => qq M M' (b f)) (mu s b M' M), ← hq]; exact mu_sum hs'
  · intro f i
    rcases le_or_gt i (qq M M' (b f)) with hi | hi
    · rw [mu_marg hr f i hi]
      have e : ∑ l ∈ box (fun f => qq M M' (b f)), (if l ((1 : Equiv.Perm F) f) = i then mu s b M' M (rv (fun f => qq M M' (b f)) l) else 0)
          = ∑ l ∈ box (fun f => qq M' M (b f)), (if l f = qq M M' (b f) - i then mu s b M' M l else 0) := by
        rw [hq, ← sum_rv (fun f => qq M M' (b f)) (fun l => if l f = qq M M' (b f) - i then mu s b M' M l else 0)]
        refine sum_congr rfl fun l hl => ?_
        have := mem_box.mp hl f
        refine if_congr ?_ rfl rfl
        simp only [rv, Equiv.Perm.coe_one, id]; omega
      rw [e, mu_marg hs' f _ (by rw [qq_symm (hN f)]; exact Nat.sub_le _ _), hCe]
      have w1 := win_le (hN f) hi
      have w0 := hN f
      rw [show lo M (b f) + (qq M M' (b f) - i) = b f - (lo M' (b f) + i) by unfold lo qq at *; omega,
        Nat.choose_symm (w1.trans (min_le_left _ _)),
        show M' + M - b f = M + M' - b f by omega,
        show M' - (b f - (lo M' (b f) + i)) = (M + M' - b f) - (M - (lo M' (b f) + i)) by unfold lo at *; omega,
        Nat.choose_symm (by unfold lo at *; omega)]
    · rw [sum_eq_zero, sum_eq_zero]
      · intro l hl; exact if_neg (by have := mem_box.mp hl f; simp only [Equiv.Perm.coe_one, id]; omega)
      · intro l hl; exact if_neg (by have := mem_box.mp hl f; omega)
  · intro l _
    have := RR_uu hs' (rv (fun f => qq M M' (b f)) l) (by rw [hq]; exact rv_mem _ _)
    rw [hCe] at this
    exact this
  · intro f i hi
    rw [mu_marg hr f i hi]
    have w1 := win_le (hN f) hi
    have w0 := hN f
    have hx : lo M (b f) + (qq M M' (b f) - i) = b f - (lo M' (b f) + i) := by unfold lo qq at *; omega
    have key := loc_id (hN f) hi
    have p1 : al M (b f) (lo M' (b f) + i) ≠ 0 := (al_pos w1).ne'
    have p2 : al M' (b f) (b f - (lo M' (b f) + i)) ≠ 0 := (al_pos (by unfold lo at *; omega)).ne'
    simp only [uu, Equiv.Perm.coe_one, id, hx, qq_symm (hN f)]
    rw [Nat.choose_symm (w1.trans (min_le_left _ _)), Nat.choose_symm hi]
    push_cast
    have := hC.ne'
    field_simp
    linear_combination ((qq M M' (b f)).choose i : ℝ) * ((b f).choose (lo M' (b f) + i) : ℝ) * key

/-- **The network inequality.** -/
theorem base_bound (r : F → V) (s : F → W) (b : F → ℕ) (M M' : ℕ) (hr : ind r (M+M') b) (hs : ind s (M+M') b)
    (hM : 0 < M) (hM' : 0 < M') :
    ((M+M').choose M : ℝ)^(Fintype.card V + Fintype.card W) ≤
      ∑ x ∈ box b, if ind r M x ∧ ind s M x then
        ∏ f, (((M+M').choose M : ℝ) * ((b f).choose (x f)) / ((M+M'-b f).choose (M - x f))) else 0 := by
  have hN := cap_le hr
  have hs' := ind_comm' hs
  have hq : (fun f => qq M' M (b f)) = fun f => qq M M' (b f) := funext fun f => qq_symm (hN f)
  have hC : (0:ℝ) < ((M+M').choose M : ℝ) := by exact_mod_cast chN M M'
  set q : F → ℕ := fun f => qq M M' (b f) with hqd
  set R := RR r b M M'
  set C : (F → ℕ) → ℝ := fun l => RR s b M' M (rv q l) with hCd
  have sR : Sup q R := RR_sup hr
  have sC : Sup q C := by have := RR_sup hs'; rw [hq] at this; exact this.rev
  have nR : NV q R := RR_nv hr hM
  have nC : NV q C := by have := RR_nv hs' hM'; rw [hq] at this; exact this.rev
  have z0 : 0 < Z q R C 1 (fun _ => (0:ℝ)) := Z_pos sR sC (fun _ => rfl) (fun _ => le_rfl) (fun _ => one_pos)
  let G : Sys (Fintype.card F) M (Fintype.card F) (Z q R C 1 (fun _ => (0:ℝ))) :=
    { F := F, V := V, W := W, q := q, R := R, C := C, r := r, c := s, π := 1, m := 1
      hm := one_pos, hF := by simp
      hQ := fun f => by simp only [q, qq]; omega
      hr := fun v => card_le_univ _
      hc := fun v => card_le_univ _
      hπ := fun _ => rfl
      lR := RR_loc r b M M'
      lC := (RR_loc s b M' M).rev q
      nR := nR, nC := nC, sR := sR, sC := sC, z0 := by simp }
  have D := cal r s b M M' hr hs
  have hB := D.B0
  have main := hard_bound z0 hB G ⟨by simpa [G] using D⟩
  have main' : _ ≤ Z q R C 1 (fun _ => (1:ℝ)) := main
  change _ ^ 1 ≤ _ at main'
  rw [pow_one] at main'
  have hZ : Z q R C 1 (fun _ => (1:ℝ)) = ∑ x ∈ box b, if ind r M x ∧ ind s M x then
      ∏ f, (kap M M' (b f) * ((b f).choose (x f)) / ((M+M'-b f).choose (M - x f))) else 0 := by
    rw [← sum_win hr (fun x => if ind r M x ∧ ind s M x then
      ∏ f, (kap M M' (b f) * ((b f).choose (x f) : ℝ) / ((M+M'-b f).choose (M - x f) : ℝ)) else 0)
      (fun x h => if_neg fun h' => h h'.1)]
    unfold Z
    refine sum_congr rfl fun k hk => ?_
    have ek : ∀ l : F → ℕ, ∏ f, ker ((1 + (1:ℝ)) * algebraMap ℝ ℝ (1/2)) ((1 - (1:ℝ)) * algebraMap ℝ ℝ (1/2)) (q f) (k f) (l ((1 : Equiv.Perm F) f))
        = if k = l then ∏ f, ((q f).choose (k f) : ℝ) else 0 := by
      intro l
      have e1 : (1 + (1:ℝ)) * algebraMap ℝ ℝ (1/2) = 1 := by simp; norm_num
      have e2 : (1 - (1:ℝ)) * algebraMap ℝ ℝ (1/2) = 0 := by simp
      rw [e1, e2]
      simp_rw [ker_one]
      split_ifs with h
      · subst h; simp
      · obtain ⟨f, hf⟩ := Function.ne_iff.mp h
        exact prod_eq_zero (mem_univ f) (if_neg hf)
    simp_rw [ek]
    rw [sum_eq_single k (fun l _ hl => by rw [if_neg (Ne.symm hl), mul_zero]) (fun h => absurd hk h), if_pos rfl]
    have hk' := mem_box.mp hk
    have hx : ∀ f, lo M' (b f) + k f ≤ b f := fun f => (win_le (hN f) (hk' f)).trans (min_le_left _ _)
    have hy : (fun f => lo M (b f) + rv q k f) = fun f => b f - (lo M' (b f) + k f) := by
      funext f; have := hk' f; have := hN f; simp only [rv, q, qq, lo] at *; omega
    simp only [R, C, RR]
    rw [hy]
    simp only [ind_compl hs hx]
    by_cases h1 : ind r M (fun f => lo M' (b f) + k f)
    · by_cases h2 : ind s M (fun f => lo M' (b f) + k f)
      · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, Algebra.algebraMap_self, RingHom.id_apply, ← prod_mul_distrib, ← prod_mul_distrib]
        refine prod_congr rfl fun f _ => ?_
        have hf := hk' f
        have key := loc_id (hN f) hf
        have hyf := congrFun hy f
        beta_reduce at hyf
        rw [hyf, qq_symm (hN f)]
        have e3 : (qq M M' (b f)).choose (rv q k f) = (qq M M' (b f)).choose (k f) := Nat.choose_symm hf
        rw [e3]
        have p1 : ((qq M M' (b f)).choose (k f) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hf).ne'
        have p2 : ((M+M'-b f).choose (M - (lo M' (b f) + k f)) : ℝ) ≠ 0 := by
          have := win_le (hN f) hf; have := hN f
          exact_mod_cast (Nat.choose_pos (by unfold lo at *; omega)).ne'
        simp only [q]
        field_simp
        linear_combination key
      · simp [h2]
    · simp [h1]
  rw [hZ] at main'
  have hK : 0 < ∏ f, (kap M M' (b f) / ((M+M').choose M : ℝ)) := prod_pos fun f _ => div_pos (kap_pos _ _ _) hC
  refine le_of_mul_le_mul_right ?_ hK
  rw [pow_add]
  refine main'.trans (le_of_eq ?_)
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  split_ifs
  · rw [← prod_mul_distrib]
    refine prod_congr rfl fun f _ => ?_
    have := hC.ne'
    field_simp
  · simp

end Cal
end LiftStep

end PartP

section PartQ
namespace LiftStep
open Finset

/-! The incidence section below is reused from the OMA proof of the sibling
`mo-198423.R1.H2.R1.H1` by @Qwert-ly, which adapts @edjez's balanced proof. -/

section Incidence
variable {E : Type*} {T : Multiset (Multiset E)} {U : Multiset E}

private theorem mem_total {v : Multiset E} (hTU : T.sum = U) (hv : v ∈ T) {e : E}
    (he : e ∈ v) : e ∈ U := by
  obtain ⟨T', rfl⟩ := Multiset.exists_cons_of_mem hv
  rw [← hTU, Multiset.sum_cons]
  exact Multiset.mem_add.mpr (Or.inl he)

private theorem exists_block {e : E} (he : e ∈ T.sum) : ∃ v ∈ T, e ∈ v := by
  induction T using Multiset.induction_on with
  | empty => simp at he
  | cons v T ih =>
    rcases Multiset.mem_add.mp (Multiset.sum_cons v T ▸ he) with hv | ht
    · exact ⟨v, Multiset.mem_cons_self _ _, hv⟩
    · obtain ⟨w, hw, hew⟩ := ih ht
      exact ⟨w, Multiset.mem_cons_of_mem hw, hew⟩

private theorem eq_block_of_mem {v w : Multiset E} {e : E} (hTU : T.sum = U)
    (hU : U.Nodup) (hv : v ∈ T) (hw : w ∈ T) (hev : e ∈ v) (hew : e ∈ w) : v = w := by
  obtain ⟨T', rfl⟩ := Multiset.exists_cons_of_mem hv
  rw [← hTU, Multiset.sum_cons] at hU
  rcases Multiset.mem_cons.mp hw with rfl | hw
  · rfl
  · exact (Multiset.disjoint_left.mp (Multiset.disjoint_of_nodup_add hU) hev
      (mem_total rfl hw hew)).elim

private theorem block_nodup {v : Multiset E} (hTU : T.sum = U) (hU : U.Nodup) (hv : v ∈ T) :
    v.Nodup := by
  obtain ⟨T', rfl⟩ := Multiset.exists_cons_of_mem hv
  rw [← hTU, Multiset.sum_cons] at hU
  exact (Multiset.nodup_add.mp hU).1

private theorem blocks_nodup (hTU : T.sum = U) (hU : U.Nodup)
    (hNonempty : ∀ v ∈ T, v ≠ 0) : T.Nodup := by
  subst U
  induction T using Multiset.induction_on with
  | empty => exact Multiset.nodup_zero
  | cons v T ih =>
    rw [Multiset.sum_cons] at hU
    obtain ⟨_, hT, hDisjoint⟩ := Multiset.nodup_add.mp hU
    refine Multiset.nodup_cons.mpr ⟨?_, ih (fun w hw =>
      hNonempty w (Multiset.mem_cons_of_mem hw)) hT⟩
    intro hv
    obtain ⟨e, he⟩ := Multiset.exists_mem_of_ne_zero
      (hNonempty v (Multiset.mem_cons_self _ _))
    exact Multiset.disjoint_left.mp hDisjoint he (mem_total rfl hv he)

variable [DecidableEq E]

private theorem members_card (m : Multiset E) (hm : m.Nodup) : Fintype.card ({e // e ∈ m}) = m.card :=
  Fintype.card_of_subtype (p := fun e => e ∈ m) ⟨m, hm⟩ fun _ => Iff.rfl

private theorem members_prod {A : Type*} [CommMonoid A] (m : Multiset E) (hm : m.Nodup)
    (f : E → A) : (∏ i : {e // e ∈ m}, f i.val) = (m.map f).prod := by
  rw [Finset.prod_mem_multiset m (fun i => f i.val) f (fun _ => rfl),
    ← Multiset.toFinset_eq hm]
  rfl

private theorem members_sum {A : Type*} [AddCommMonoid A] (m : Multiset E) (hm : m.Nodup)
    (f : E → A) : (∑ i : {e // e ∈ m}, f i.val) = (m.map f).sum := by
  rw [Finset.sum_mem_multiset m (fun i => f i.val) f (fun _ => rfl),
    ← Multiset.toFinset_eq hm]
  rfl

set_option maxHeartbeats 1000000 in
private theorem partition_map (hTU : T.sum = U) (hU : U.Nodup) :
    ∃ q : {e // e ∈ U} → {v // v ∈ T},
      (∀ e, e.val ∈ (q e).val) ∧
      (∀ v, #{e | q e = v} = v.val.card) ∧
      ∀ (v : {v // v ∈ T}) (z : E → ℕ),
        (∑ i : {e // q e = v}, z i.val.val) = (v.val.map z).sum := by
  have has (e : {e // e ∈ U}) : ∃ v ∈ T, e.val ∈ v :=
    exists_block (show e.val ∈ T.sum from hTU.symm ▸ e.property)
  let q (e : {e // e ∈ U}) : {v // v ∈ T} := ⟨(has e).choose, (has e).choose_spec.1⟩
  have mem (e : {e // e ∈ U}) : e.val ∈ (q e).val := (has e).choose_spec.2
  have loc (e : {e // e ∈ U}) (v : {v // v ∈ T}) : e.val ∈ v.val ↔ q e = v := by
    constructor
    · intro he
      exact Subtype.ext (eq_block_of_mem hTU hU (q e).property v.property (mem e) he)
    · rintro rfl
      exact mem e
  let iso (v : {v // v ∈ T}) : {e // q e = v} ≃ {e // e ∈ v.val} :=
    { toFun := fun i => ⟨i.val.val, (loc i.val v).mpr i.property⟩
      invFun := fun i =>
        let edge : {e // e ∈ U} := ⟨i.val, mem_total hTU v.property i.property⟩
        ⟨edge, (loc edge v).mp i.property⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  refine ⟨q, mem, ?_, ?_⟩
  · intro v
    rw [← Fintype.card_subtype (fun e => q e = v)]
    exact (Fintype.card_congr (iso v)).trans (members_card _ (block_nodup hTU hU v.property))
  · intro v z
    rw [← members_sum v.val (block_nodup hTU hU v.property) z]
    exact Fintype.sum_equiv (iso v) _ _ (fun _ => rfl)

end Incidence

lemma cover_sum {F V W Ω : Type} [Fintype F] [DecidableEq F] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype Ω] (r : F → V) (s : F → W) (b : F → ℕ) (M : ℕ) (g : Ω → F → ℕ)
    (full : ∀ x : F → ℕ, ind r M x → ind s M x → (∀ e, x e ≤ b e) → ∃ j, ∀ e, g j e = x e)
    (T : (F → ℕ) → ℝ) (hT : ∀ x, 0 ≤ T x) :
    (∑ x ∈ box b, if ind r M x ∧ ind s M x then T x else 0) ≤ ∑ i, T (g i) := by
  classical
  rw [← sum_filter]
  set P := (box b).filter (fun x => ind r M x ∧ ind s M x)
  have h : ∀ x : P, ∃ j, g j = x.1 := fun x => by
    have h' := mem_filter.mp x.2
    obtain ⟨j, hj⟩ := full x.1 h'.2.1 h'.2.2 (mem_box.mp h'.1)
    exact ⟨j, funext hj⟩
  choose j hj using h
  have inj : Function.Injective j := fun x y e => Subtype.ext (by rw [← hj x, ← hj y, e])
  rw [← sum_coe_sort P T]
  calc ∑ x : P, T x.1 = ∑ x : P, T (g (j x)) := sum_congr rfl fun x _ => by rw [hj]
    _ = ∑ i ∈ univ.image j, T (g i) := (sum_image (f := fun i => T (g i)) (g := j) fun x _ y _ e => inj e).symm
    _ ≤ ∑ i, T (g i) := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hT _

/-- The coverage assumption suffices even with repeated enumerator entries.
The conversion follows `reduce_network` in @Qwert-ly's proof of the sibling. -/
theorem reduce (M N : ℕ) (hM : 3 ≤ M) (hn : 2 * M < N)
    (E Ω : Type) [Fintype Ω] (R S : Multiset (Multiset E))
    (b : E → ℕ) (f : Ω → E → ℕ) :
    let margin (z : E → ℕ) (m : ℕ) := ∀ t ∈ R + S, (t.map z).sum = m
    let legal (z : E → ℕ) := margin z M ∧ ∀ e ∈ R.sum, z e ≤ b e
    R.sum = S.sum → R.sum.Nodup → margin b N →
    (∀ z, legal z → ∃ i, ∀ e ∈ R.sum, f i e = z e) →
    (N.choose M : ℚ) ^ (R.card + S.card) ≤
      ∑ i, (R.sum.map fun e => (N.choose M : ℚ) *
        ((b e).choose (f i e) : ℚ) / ((N - b e).choose (M - f i e) : ℚ)).prod := by
  classical
  intro margin legal hRS hnd hcap cover
  let Edge := {e // e ∈ R.sum}
  let cap (e : Edge) := b e.val
  let g (i : Ω) (e : Edge) := f i e.val
  obtain ⟨r, _, _, rs⟩ := partition_map (T := R) rfl hnd
  obtain ⟨s, _, _, ss⟩ := partition_map (T := S) hRS.symm hnd
  have hr (v) : (∑ e : {e // r e = v}, cap e.val) = N :=
    (rs v b).trans (hcap _ (Multiset.mem_add.mpr (Or.inl v.property)))
  have hs (v) : (∑ e : {e // s e = v}, cap e.val) = N :=
    (ss v b).trans (hcap _ (Multiset.mem_add.mpr (Or.inr v.property)))
  have full (x : Edge → ℕ) (hx : ∀ v, (∑ e : {e // r e = v}, x e.val) = M)
      (hy : ∀ v, (∑ e : {e // s e = v}, x e.val) = M)
      (hz : ∀ e, x e ≤ cap e) : ∃ j, ∀ e, g j e = x e := by
    let z (e : E) := if h : e ∈ R.sum then x ⟨e,h⟩ else 0
    have val (e : Edge) : z e.val = x e := by simp [z, e.property]
    have ok : legal z := by
      refine ⟨?_, ?_⟩
      · intro t ht
        rcases Multiset.mem_add.mp ht with hr' | hs'
        · refine (rs ⟨t,hr'⟩ z).symm.trans (Eq.trans ?_ (hx ⟨t,hr'⟩))
          exact Finset.sum_congr rfl fun i _ => val i.val
        · refine (ss ⟨t,hs'⟩ z).symm.trans (Eq.trans ?_ (hy ⟨t,hs'⟩))
          exact Finset.sum_congr rfl fun i _ => val i.val
      · intro e he
        exact (val ⟨e,he⟩).trans_le (hz ⟨e,he⟩)
    obtain ⟨j,hj⟩ := cover z ok
    exact ⟨j, fun e => (hj e.val e.property).trans (val e)⟩
  have nonempty (t : Multiset E) (ht : t ∈ R + S) : t ≠ 0 := by
    intro h
    have hh := hcap t ht
    change (t.map b).sum = N at hh
    simp only [h, Multiset.map_zero, Multiset.sum_zero] at hh
    omega
  have cardR : Fintype.card {v // v ∈ R} = R.card :=
    members_card R (blocks_nodup rfl hnd fun v hv =>
      nonempty v (Multiset.mem_add.mpr (Or.inl hv)))
  have cardS : Fintype.card {v // v ∈ S} = S.card :=
    members_card S (blocks_nodup hRS.symm hnd fun v hv =>
      nonempty v (Multiset.mem_add.mpr (Or.inr hv)))
  obtain ⟨M', rfl⟩ : ∃ M', N = M + M' := ⟨N - M, by omega⟩
  have h := (base_bound r s cap M M' (fun v => hr v) (fun v => hs v) (by omega) (by omega)).trans
    (cover_sum r s cap M g (fun x h1 h2 h3 => full x h1 h2 h3)
      (fun x => ∏ e, (((M+M').choose M : ℝ) * ((cap e).choose (x e)) / ((M+M'-cap e).choose (M - x e))))
      (fun x => by positivity))
  rw [cardR, cardS] at h
  have h' : ((M+M').choose M : ℚ) ^ (R.card + S.card) ≤ ∑ i, ∏ e : Edge,
      (((M+M').choose M : ℚ) * ((cap e).choose (g i e)) / ((M+M'-cap e).choose (M - g i e))) := by
    have c : ((((M+M').choose M : ℚ) ^ (R.card + S.card) : ℚ) : ℝ) ≤ ((∑ i, ∏ e : Edge,
      (((M+M').choose M : ℚ) * ((cap e).choose (g i e)) / ((M+M'-cap e).choose (M - g i e))) : ℚ) : ℝ) := by
      push_cast; exact h
    exact Rat.cast_le.mp c
  refine h'.trans_eq (sum_congr rfl ?_)
  intro i _
  exact members_prod R.sum hnd (fun e => ((M+M').choose M : ℚ) *
    ((b e).choose (f i e) : ℚ) / ((M+M' - b e).choose (M - f i e) : ℚ))

end LiftStep

end PartQ

theorem OMA.solution : OMA.R_mo_198423_R1_H2_R1.H2 := by
  intro M N hM hn E Ω _ R S b f margin legal hRS hnd _ hcap _ _ cover
  exact LiftStep.reduce M N hM hn E Ω R S b f hRS hnd hcap cover
