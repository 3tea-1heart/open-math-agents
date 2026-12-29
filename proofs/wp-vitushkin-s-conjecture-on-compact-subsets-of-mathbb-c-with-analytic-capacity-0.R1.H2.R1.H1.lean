-- Credit: @longvvy
-- Credit: @longvvy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/wp-vitushkin-s-conjecture-on-compact-subsets-of-mathbb-c-with-analytic-capacity-0.R1.H1.R1.H2.lean
import OMAReductions.R_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0_R1_H2_R1

/-!
# Zero analytic capacity and σ-finite length

The curve theorem below, from proofs/wp-vitushkin-s-conjecture-on-compact-subsets-of-mathbb-c-with-analytic-capacity-0.R1.H1.R1.H1.lean,
gives pure unrectifiability of the entire compact set. The planar Besicovitch
theorem gives null projections in almost every direction for its compact
subsets of finite length. We pass to a countable cover by such subsets up
to a set of zero length, then integrate over the directions.
-/

/-!
## Zero analytic capacity implies pure unrectifiability

We prove the curve intersection statement for all compact sets of zero
analytic capacity. The main construction uses finite Cauchy sums.

* For a small Lipschitz perturbation of the integer lattice, symmetrize
  the weighted square sum of the discrete Cauchy transform. Positivity
  reduces bounded inputs to the constant input. Testing on successive
  chords and telescoping the logarithms of divided differences gives
  a uniform mean bound.
* Replace large inputs by averages on disjoint intervals. The resulting
  bound on truncated errors yields a dual inequality. Complex
  Hahn–Banach produces residues supported on any positive-density
  selection of the lattice, with controlled Cauchy sums at the poles.
* The maximum modulus principle bounds the rational functions outside
  small disks. After rescaling, take a common ultrafilter limit. The
  difference quotient estimates give holomorphy off the compact set,
  and the sum of the residues gives coefficient 1 at infinity.
* Rademacher's theorem and a countable partition into pieces with
  prescribed linear approximation reduce an arbitrary Lipschitz curve
  to this construction. The zero linear maps give arbitrarily small
  total image length.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology ComplexConjugate
open OMA.S_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0

namespace CurveCapacity

section

/-! ### A discrete Cauchy kernel on a perturbation of the integer lattice -/

def gap (i j : ℕ) : ℝ := |(i : ℝ) - j|

lemma gap_comm (i j : ℕ) : gap i j = gap j i := abs_sub_comm _ _

lemma gap_nonneg (i j : ℕ) : 0 ≤ gap i j := abs_nonneg _

lemma gap_tri (i j k : ℕ) : gap i k ≤ gap i j + gap j k := abs_sub_le _ _ _

lemma gap_one {i j : ℕ} (h : i ≠ j) : 1 ≤ gap i j := by
  rcases lt_or_gt_of_ne h with hlt | hlt
  · rw [gap_comm]
    apply le_trans _ (le_abs_self _)
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
    linarith
  · apply le_trans _ (le_abs_self _)
    have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hlt
    linarith

lemma gap_cast (i j : ℕ) : ‖(i : ℂ) - j‖ = gap i j := by
  rw [← Complex.ofReal_natCast i, ← Complex.ofReal_natCast j, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, gap]

def bump (r : ℝ) (a i : ℕ) : ℝ := r / (r + gap i a)^2

lemma bump_pos {r : ℝ} (hr : 0 < r) (a i : ℕ) : 0 < bump r a i := by
  have := gap_nonneg i a
  unfold bump
  positivity

/-- A bound independent of both the number of points and the scale.
The primitive is the signed distance divided by the scale plus the distance. -/
lemma bump_sum (N a : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    ∑ i ∈ Finset.range N, bump r a i ≤ 4 := by
  let F (i : ℕ) := ((i : ℝ) - a) / (r + gap i a)
  have hd (i : ℕ) : 0 < r + gap i a := by linarith [gap_nonneg i a]
  have hF (i : ℕ) : |F i| ≤ 1 := by
    unfold F
    rw [abs_div, abs_of_pos (hd i), div_le_one (hd i)]
    change gap i a ≤ _
    linarith
  have hstep (i : ℕ) :
      F (i+1) - F i = r / ((r + gap i a) * (r + gap (i+1) a)) := by
    unfold F
    have h₁' := (hd i).ne'
    have h₂' := (hd (i+1)).ne'
    rw [div_sub_div _ _ h₂' h₁', mul_comm (r + gap (i+1) a)]
    congr 1
    swap
    · exact mul_comm _ _
    rcases le_or_gt a i with h | h
    · have h₁ : (a : ℝ) ≤ i := by exact_mod_cast h
      have h₂ : (a : ℝ) ≤ ((i+1 : ℕ) : ℝ) := by push_cast; linarith
      rw [gap, gap, abs_of_nonneg (sub_nonneg.mpr h₁), abs_of_nonneg (sub_nonneg.mpr h₂)]
      push_cast
      ring
    · have h₂ : ((i+1 : ℕ) : ℝ) ≤ a := by exact_mod_cast h
      have h₁ : (i : ℝ) ≤ a := by push_cast at h₂; linarith
      rw [gap, gap, abs_of_nonpos (sub_nonpos.mpr h₁), abs_of_nonpos (sub_nonpos.mpr h₂)]
      push_cast
      ring
  calc
    _ ≤ ∑ i ∈ Finset.range N, 2 * (F (i+1) - F i) := by
      apply Finset.sum_le_sum
      intro i _
      have hx : r + gap (i+1) a ≤ 2 * (r + gap i a) := by
        have h₁ : gap (i+1) i = 1 := by simp [gap]
        linarith [gap_tri (i+1) i a, gap_nonneg i a]
      rw [hstep, bump, ← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos (hd i))
        (mul_pos (hd i) (hd (i+1)))]
      have hr' : 0 ≤ r := by linarith
      convert mul_le_mul_of_nonneg_left hx (mul_nonneg hr' (hd i).le) using 1 <;> ring
    _ ≤ 4 := by
      rw [← Finset.mul_sum, Finset.sum_range_sub]
      linarith [(abs_le.mp (hF 0)).1, (abs_le.mp (hF N)).2]

def Grid (p : ℕ → ℂ) : Prop :=
  ∀ i j : ℕ, ‖p i - p j - ((i : ℂ) - j)‖ ≤ gap i j / 100

variable {p : ℕ → ℂ}

lemma Grid.lower (hp : Grid p) (i j : ℕ) : gap i j / 2 ≤ ‖p i - p j‖ := by
  have h := norm_sub_norm_le ((i : ℂ) - j) (p i - p j)
  rw [norm_sub_rev ((i : ℂ) - j) (p i - p j), gap_cast] at h
  linarith [hp i j, gap_nonneg i j]

lemma Grid.upper (hp : Grid p) (i j : ℕ) : ‖p i - p j‖ ≤ 2 * gap i j := by
  have h := norm_sub_norm_le (p i - p j) ((i : ℂ) - j)
  rw [gap_cast] at h
  linarith [hp i j, gap_nonneg i j]

lemma Grid.sub_ne (hp : Grid p) {i j : ℕ} (h : i ≠ j) : p i - p j ≠ 0 :=
  norm_pos_iff.mp (by linarith [hp.lower i j, gap_one h])

/-- The reciprocal is zero on the diagonal. Thus a sum at a pole
automatically omits that pole's own summand. -/
def ker (p : ℕ → ℂ) (i j : ℕ) := (p i - p j)⁻¹

def tr (p : ℕ → ℂ) (s : Finset ℕ) (f : ℕ → ℂ) (i : ℕ) : ℂ :=
  ∑ j ∈ s, ker p i j * f j

lemma ker_anti (p : ℕ → ℂ) (i j : ℕ) : ker p j i = -ker p i j := by
  rw [ker, ker, ← neg_sub, inv_neg]

lemma Grid.ker_sq (hp : Grid p) (i j : ℕ) :
    ‖ker p i j‖ ^ 2 ≤ 16 * bump 1 i j := by
  by_cases he : i = j
  · subst j
    simp [ker, bump, gap]
  have h := gap_one he
  have hl := hp.lower i j
  have hn : 0 < ‖p i - p j‖ := by linarith
  rw [ker, norm_inv, inv_pow, bump, gap_comm j i, ← mul_div_assoc,
    inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ 1 + gap i j)
    (by linarith : 1 + gap i j ≤ 4 * ‖p i - p j‖) 2]

lemma tr_add (p : ℕ → ℂ) (s : Finset ℕ) (f g : ℕ → ℂ) (i : ℕ) :
    tr p s (fun j => f j + g j) i = tr p s f i + tr p s g i := by
  simp only [tr, mul_add, Finset.sum_add_distrib]

lemma tr_sub (p : ℕ → ℂ) (s : Finset ℕ) (f g : ℕ → ℂ) (i : ℕ) :
    tr p s (fun j => f j - g j) i = tr p s f i - tr p s g i := by
  simp only [tr, mul_sub, Finset.sum_sub_distrib]

lemma tr_scale (p : ℕ → ℂ) (s : Finset ℕ) (f : ℕ → ℂ) (c : ℂ) (i : ℕ) :
    tr p s (fun j => c * f j) i = c * tr p s f i := by
  simp only [tr, Finset.mul_sum, mul_left_comm c]

lemma sq_add_bound (x y : ℂ) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  nlinarith [norm_add_le x y, norm_nonneg (x+y), sq_nonneg (‖x‖ - ‖y‖)]

lemma sq_sub_bound (x y : ℂ) : ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  simpa [sub_eq_add_neg] using sq_add_bound x (-y)

end

/-! ### Symmetrization

The cyclic sum is nonnegative, including all coincidences of the three
indices. This lets us compare energies for different positive weights
without requiring an operator norm bound. -/

def pairing (x y : ℂ) : ℝ := (x * conj y).re

lemma pairing_self (x : ℂ) : pairing x x = ‖x‖ ^ 2 := by
  rw [pairing, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma pairing_inv (x y : ℂ) :
    pairing x⁻¹ y⁻¹ = pairing x y / (Complex.normSq x * Complex.normSq y) := by
  simp only [pairing, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.inv_re, Complex.inv_im]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

def turn (p : ℕ → ℂ) (i j k : ℕ) := pairing (ker p i j) (ker p i k)

def cyc (p : ℕ → ℂ) (i j k : ℕ) :=
  turn p i j k + turn p j k i + turn p k i j

lemma cyc_rot (p : ℕ → ℂ) (i j k : ℕ) : cyc p i j k = cyc p j k i := by
  unfold cyc
  ring

lemma cyc_rep (p : ℕ → ℂ) (i j : ℕ) : cyc p i j j = ‖ker p i j‖ ^ 2 := by
  have hh : ker p j j = 0 := by simp [ker]
  simp [cyc, turn, hh, pairing_self, show ∀ x, pairing 0 x = 0 by simp [pairing],
    show ∀ x, pairing x 0 = 0 by simp [pairing]]

/-- For distinct points the numerator is twice the squared determinant
of two sides, and the denominator is the product of the squared side lengths. -/
lemma cyc_formula (p : ℕ → ℂ) (i j k : ℕ) (hx : p i - p j ≠ 0)
    (hy : p j - p k ≠ 0) (hz : p i - p k ≠ 0) :
    cyc p i j k =
      2 * ((p i - p j).re * (p j - p k).im - (p i - p j).im * (p j - p k).re)^2 /
        (Complex.normSq (p i - p j) * Complex.normSq (p j - p k) *
          Complex.normSq (p i - p k)) := by
  let x := p i - p j
  let y := p j - p k
  have e₁ : p i - p k = x + y := (sub_add_sub_cancel _ _ _).symm
  have e₂ : p j - p i = -x := (neg_sub _ _).symm
  have e₃ : p k - p j = -y := (neg_sub _ _).symm
  have e₄ : p k - p i = -(x + y) := by rw [← e₁, neg_sub]
  rw [e₁] at hz
  have h₁ : Complex.normSq x ≠ 0 := (Complex.normSq_pos.mpr hx).ne'
  have h₂ : Complex.normSq y ≠ 0 := (Complex.normSq_pos.mpr hy).ne'
  have h₃ := (Complex.normSq_pos.mpr hz).ne'
  unfold cyc turn ker
  rw [e₁, e₂, e₃, e₄]
  change pairing x⁻¹ (x + y)⁻¹ + pairing y⁻¹ (-x)⁻¹ + pairing (-(x+y))⁻¹ (-y)⁻¹ =
    2 * (x.re * y.im - x.im * y.re)^2 /
      (Complex.normSq x * Complex.normSq y * Complex.normSq (x+y))
  simp only [pairing_inv, Complex.normSq_neg]
  field_simp
  simp only [pairing, Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im]
  ring

lemma cyc_nonneg (p : ℕ → ℂ) (hp : Grid p) (i j k : ℕ) : 0 ≤ cyc p i j k := by
  by_cases h₁ : i = j
  · subst j
    rw [cyc_rot, cyc_rot, cyc_rep]
    positivity
  by_cases h₂ : j = k
  · subst k
    rw [cyc_rep]
    positivity
  by_cases h₃ : i = k
  · subst k
    rw [cyc_rot, cyc_rep]
    positivity
  rw [cyc_formula p i j k (hp.sub_ne h₁) (hp.sub_ne h₂) (hp.sub_ne h₃)]
  simp only [Complex.normSq_eq_norm_sq]
  positivity

lemma sum_rot (s : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, f j k i) = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, f i j k := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

def energy (p : ℕ → ℂ) (s : Finset ℕ) (w : ℕ → ℝ) :=
  ∑ i ∈ s, w i * ‖tr p s (fun j => (w j : ℂ)) i‖ ^ 2

lemma expand_energy (p : ℕ → ℂ) (s : Finset ℕ) (w : ℕ → ℝ) :
    energy p s w =
      ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, w i * w j * w k * turn p i j k := by
  unfold energy
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← pairing_self]
  simp only [pairing, tr, map_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [turn, pairing, map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

lemma symm_energy (p : ℕ → ℂ) (s : Finset ℕ) (w : ℕ → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, w i * w j * w k * cyc p i j k) =
      3 * energy p s w := by
  let f (i j k : ℕ) := w i * w j * w k * turn p i j k
  have he (i j k : ℕ) :
      w i * w j * w k * cyc p i j k = f i j k + f j k i + f k i j := by
    unfold cyc f
    ring
  simp only [he, Finset.sum_add_distrib]
  rw [sum_rot s (fun i j k => f j k i), sum_rot s f, expand_energy]
  unfold f
  ring

def sqsum (p : ℕ → ℂ) (s : Finset ℕ) (f : ℕ → ℂ) :=
  ∑ i ∈ s, ‖tr p s f i‖ ^ 2

lemma energy_one (p : ℕ → ℂ) (s : Finset ℕ) :
    energy p s (fun _ => 1) = sqsum p s (fun _ => 1) := by
  simp [energy, sqsum]

/-- Each of the three factors in the symmetrized energy costs at most 3.
The outer weight on the left can be dropped because it is at least 1. -/
lemma energy_bound {p : ℕ → ℂ} (hp : Grid p) (s : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ i ∈ s, 1 ≤ w i ∧ w i ≤ 3) :
    sqsum p s (fun i => (w i : ℂ)) ≤ 27 * sqsum p s (fun _ => 1) := by
  have he : 3 * energy p s w ≤ 27 * (3 * energy p s (fun _ => 1)) := by
    rw [← symm_energy, ← symm_energy]
    simp only [one_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
      Finset.sum_le_sum fun k hk => ?_
    apply mul_le_mul_of_nonneg_right _ (cyc_nonneg p hp i j k)
    have hi' := hw i hi
    have hj' := hw j hj
    have hk' := hw k hk
    calc
      _ ≤ 3 * 3 * (3 : ℝ) := by
        gcongr <;> linarith
      _ = _ := by norm_num
  rw [energy_one] at he
  refine le_trans (b := energy p s w) ?_ (by linarith)
  exact Finset.sum_le_sum fun i hi => le_mul_of_one_le_left (sq_nonneg _) (hw i hi).1

lemma sqsum_add (p : ℕ → ℂ) (s : Finset ℕ) (f g : ℕ → ℂ) :
    sqsum p s (fun i => f i + g i) ≤ 2 * sqsum p s f + 2 * sqsum p s g := by
  simp only [sqsum, tr_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => sq_add_bound _ _

lemma sqsum_sub (p : ℕ → ℂ) (s : Finset ℕ) (f g : ℕ → ℂ) :
    sqsum p s (fun i => f i - g i) ≤ 2 * sqsum p s f + 2 * sqsum p s g := by
  simp only [sqsum, tr_sub, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => sq_sub_bound _ _

lemma sqsum_scale (p : ℕ → ℂ) (s : Finset ℕ) (f : ℕ → ℂ) (c : ℂ) :
    sqsum p s (fun i => c * f i) = ‖c‖^2 * sqsum p s f := by
  simp only [sqsum, tr_scale, norm_mul, mul_pow, Finset.mul_sum]

/-- Shift a real input by 2 to put its values in the interval [1,3]. -/
lemma real_bound {p : ℕ → ℂ} (hp : Grid p) (s : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ i ∈ s, |f i| ≤ 1) :
    sqsum p s (fun i => (f i : ℂ)) ≤ 62 * sqsum p s (fun _ => 1) := by
  let w (i : ℕ) := f i + 2
  have hw (i : ℕ) (hi : i ∈ s) : 1 ≤ w i ∧ w i ≤ 3 := by
    have := abs_le.mp (hf i hi)
    unfold w
    constructor <;> linarith
  have he := energy_bound hp s w hw
  have hh := sqsum_sub p s (fun i => (w i : ℂ)) (fun _ => (2 : ℂ) * 1)
  rw [sqsum_scale p s (fun _ => 1) 2] at hh
  have hfn : (fun i => (w i : ℂ) - 2 * 1) = fun i => (f i : ℂ) := by
    funext i
    simp [w]
  rw [hfn, Complex.norm_ofNat] at hh
  linarith

lemma complex_bound {p : ℕ → ℂ} (hp : Grid p) (s : Finset ℕ) (f : ℕ → ℂ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    sqsum p s f ≤ 248 * sqsum p s (fun _ => 1) := by
  have hr := real_bound hp s (fun i => (f i).re)
    (fun i hi => (Complex.abs_re_le_norm _).trans (hf i hi))
  have hi := real_bound hp s (fun i => (f i).im)
    (fun i hi => (Complex.abs_im_le_norm _).trans (hf i hi))
  have hh := sqsum_add p s (fun i => ((f i).re : ℂ)) (fun i => Complex.I * (f i).im)
  rw [sqsum_scale, Complex.norm_I] at hh
  have hfn : (fun i => ((f i).re : ℂ) + Complex.I * (f i).im) = f := by
    funext i
    rw [mul_comm, Complex.re_add_im]
  rw [hfn] at hh
  linarith

def straight (i : ℕ) : ℂ := i

lemma straight_grid : Grid straight := by
  intro i j
  simp only [straight, sub_self, norm_zero]
  exact div_nonneg (gap_nonneg _ _) (by norm_num)

/-- Only repeated indices contribute on the straight grid. -/
def diag (i j k : ℕ) : ℝ := if j = k then ‖ker straight i j‖^2 else 0

lemma straight_cyc (i j k : ℕ) :
    cyc straight i j k = diag i j k + diag j k i + diag k i j := by
  by_cases h₁ : i = j
  · subst j
    by_cases h : i = k
    · subst k
      simp [cyc_rep, diag, ker]
    rw [cyc_rot, cyc_rot, cyc_rep]
    simp [diag, h, Ne.symm h]
  by_cases h₂ : j = k
  · subst k
    rw [cyc_rep]
    simp [diag, h₁, Ne.symm h₁]
  by_cases h₃ : i = k
  · subst k
    rw [cyc_rot, cyc_rep]
    simp [diag, h₁, Ne.symm h₁]
  rw [cyc_formula _ i j k (straight_grid.sub_ne h₁) (straight_grid.sub_ne h₂)
    (straight_grid.sub_ne h₃)]
  simp [diag, straight, h₁, h₂, Ne.symm h₃]

lemma straight_bound (N : ℕ) :
    sqsum straight (Finset.range N) (fun _ => 1) ≤ 64 * N := by
  let s := Finset.range N
  have hh := symm_energy straight s (fun _ => 1)
  simp only [one_mul, straight_cyc, Finset.sum_add_distrib, energy_one] at hh
  rw [sum_rot s (fun i j k => diag j k i), sum_rot s diag] at hh
  have hb : (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, diag i j k) ≤ 64 * s.card := by
    calc
      _ ≤ ∑ _i ∈ s, (64 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        calc
          _ ≤ ∑ j ∈ s, 16 * bump 1 i j := by
            apply Finset.sum_le_sum
            intro j hj
            simpa [diag, hj] using straight_grid.ker_sq i j
          _ ≤ 64 := by
            rw [← Finset.mul_sum]
            unfold s
            linarith [bump_sum N i (r := 1) le_rfl]
      _ = _ := by simp [mul_comm]
  rw [show s.card = N by simp [s]] at hb
  change sqsum straight s _ ≤ _
  linarith

section

/-! ### Testing on successive chords

The quotients by the straight chords stay in a disk about 1. The
principal logarithm therefore telescopes, with a summable quadratic
error. We give the missing diagonal quotient the value 1. -/

def ratio (p : ℕ → ℂ) (i j : ℕ) : ℂ :=
  if i = j then 1 else (p i - p j) / ((i : ℂ) - j)

def chord (p : ℕ → ℂ) (j : ℕ) : ℂ := p (j+1) - p j

variable {p : ℕ → ℂ}

lemma ratio_mul (p : ℕ → ℂ) (i j : ℕ) : ratio p i j * ((i : ℂ) - j) = p i - p j := by
  by_cases h : i = j
  · subst j
    simp
  have hne : (i : ℂ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  rw [ratio, if_neg h, div_mul_cancel₀ _ hne]

lemma Grid.chord_near (hp : Grid p) (j : ℕ) : ‖chord p j - 1‖ ≤ 1 / 100 := by
  simpa [chord, gap] using hp (j+1) j

lemma Grid.ratio_near (hp : Grid p) (i j : ℕ) : ‖ratio p i j - 1‖ ≤ 1 / 100 := by
  by_cases h : i = j
  · simp [ratio, h]
  have hd := gap_one h
  apply le_of_mul_le_mul_right _ (by linarith : 0 < gap i j)
  rw [← gap_cast, ← norm_mul, sub_mul, one_mul, ratio_mul, gap_cast]
  linarith [hp i j]

lemma Grid.ratio_ne (hp : Grid p) (i j : ℕ) : ratio p i j ≠ 0 := by
  intro h
  have hh := hp.ratio_near i j
  rw [h] at hh
  norm_num at hh

lemma Grid.log_small (hp : Grid p) (i j : ℕ) : ‖Complex.log (ratio p i j)‖ ≤ 1 := by
  have hh := hp.ratio_near i j
  have hh' := Complex.norm_log_one_add_half_le_self (z := ratio p i j - 1) (by linarith)
  rw [add_sub_cancel] at hh'
  linarith

lemma Grid.log_diff (hp : Grid p) (i j : ℕ) :
    Complex.log (ratio p i (j+1) / ratio p i j) =
      Complex.log (ratio p i (j+1)) - Complex.log (ratio p i j) := by
  let u := Complex.log (ratio p i (j+1)) - Complex.log (ratio p i j)
  have hu : ‖u‖ ≤ 2 := (norm_sub_le _ _).trans (by
    linarith [hp.log_small i (j+1), hp.log_small i j])
  have hi := abs_le.mp ((Complex.abs_im_le_norm u).trans hu)
  have he : Complex.exp u = ratio p i (j+1) / ratio p i j := by
    unfold u
    rw [Complex.exp_sub, Complex.exp_log (hp.ratio_ne _ _),
      Complex.exp_log (hp.ratio_ne _ _)]
  rw [← he, Complex.log_exp (by linarith [Real.pi_gt_three] : -Real.pi < u.im)
    (by linarith [Real.pi_gt_three] : u.im ≤ Real.pi)]

lemma ratio_step (p : ℕ → ℂ) (i j : ℕ) :
    (ratio p i j - ratio p i (j+1)) * ((i : ℂ) - j) = chord p j - ratio p i (j+1) := by
  have h := ratio_mul p i (j+1)
  push_cast at h
  unfold chord
  linear_combination ratio_mul p i j - h

lemma Grid.ratio_change (hp : Grid p) (i j : ℕ) :
    ‖ratio p i (j+1) / ratio p i j - 1‖ * gap i j ≤ 1 / 2 := by
  have hr : 1 / 2 ≤ ‖ratio p i j‖ := by
    have hx := norm_sub_norm_le (1 : ℂ) (ratio p i j)
    rw [norm_one, norm_sub_rev] at hx
    linarith [hp.ratio_near i j]
  have hh : ‖chord p j - ratio p i (j+1)‖ ≤ 1 / 4 := by
    have he := norm_sub_le (chord p j - 1) (ratio p i (j+1) - 1)
    rw [sub_sub_sub_cancel_right] at he
    linarith [hp.chord_near j, hp.ratio_near i (j+1)]
  rw [div_sub_one (hp.ratio_ne _ _), norm_div, div_mul_eq_mul_div, norm_sub_rev,
    ← gap_cast, ← norm_mul, ratio_step, div_le_iff₀ (by linarith : 0 < ‖ratio p i j‖)]
  linarith

lemma log_quad {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖Complex.log (1 + u) - u‖ ≤ ‖u‖^2 := by
  have h₁ : (1 - ‖u‖)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    linarith
  exact (Complex.norm_log_one_add_sub_self_le (by linarith : ‖u‖ < 1)).trans
    (by linarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg ‖u‖)])

lemma ker_chord {i j : ℕ} (hp : Grid p) (hne : i ≠ j) :
    ker p i j * chord p j - ker straight i j =
      (ratio p i (j+1) / ratio p i j - 1) * (((i : ℂ) - j)⁻¹ - 1) := by
  have hd : (i : ℂ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have hr := hp.ratio_ne i j
  have hs := ratio_step p i j
  unfold ker straight
  rw [← ratio_mul, show chord p j =
    (ratio p i j - ratio p i (j+1)) * ((i : ℂ) - j) + ratio p i (j+1) by
      rw [hs, sub_add_cancel]]
  field_simp
  ring


lemma log_error_real {u d : ℝ} (hu : 0 ≤ u) (hd : 1 ≤ d) (h : u * d ≤ 1/2) :
    u^2 + u * d⁻¹ ≤ 8 * (1 / (1 + d)^2) := by
  have hd' : 0 < d := by linarith
  have huv : u ≤ d⁻¹ := by rw [← one_div, le_div_iff₀ hd']; linarith
  calc
    _ ≤ (d⁻¹)^2 + d⁻¹ * d⁻¹ := by gcongr
    _ ≤ _ := by
      field_simp
      nlinarith

lemma Grid.log_error (hp : Grid p) (i j : ℕ) :
    ‖ker p i j * chord p j - ker straight i j +
      (Complex.log (ratio p i (j+1)) - Complex.log (ratio p i j))‖ ≤ 8 * bump 1 i j := by
  by_cases he : i = j
  · subst j
    simp only [ker, sub_self, inv_zero, zero_mul, zero_add]
    apply (norm_sub_le _ _).trans
    simp only [bump, gap, sub_self, abs_zero]
    linarith [hp.log_small i (i+1), hp.log_small i i]
  let u := ratio p i (j+1) / ratio p i j - 1
  have hd := gap_one he
  have hm : ‖u‖ * gap i j ≤ 1 / 2 := hp.ratio_change i j
  have hu : ‖u‖ ≤ 1 / 2 := by nlinarith [norm_nonneg u]
  have hlog : Complex.log (ratio p i (j+1)) - Complex.log (ratio p i j) =
      Complex.log (1 + u) := by
    rw [← hp.log_diff]
    congr 1
    unfold u
    ring
  rw [ker_chord hp he, hlog]
  change ‖u * (((i : ℂ) - j)⁻¹ - 1) + Complex.log (1 + u)‖ ≤ _
  rw [show u * (((i : ℂ) - j)⁻¹ - 1) + Complex.log (1 + u) =
      Complex.log (1 + u) - u + u * ((i : ℂ) - j)⁻¹ by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_inv, gap_cast, bump, gap_comm j i]
  exact (add_le_add (log_quad hu) le_rfl).trans (log_error_real (norm_nonneg u) hd hm)

lemma Grid.test_diff (hp : Grid p) (N i : ℕ) :
    ‖tr p (Finset.range N) (chord p) i - tr straight (Finset.range N) (fun _ => 1) i‖ ≤
      34 := by
  let F (j : ℕ) := Complex.log (ratio p i j)
  let G (j : ℕ) := ker p i j * chord p j - ker straight i j
  have hh : ‖∑ j ∈ Finset.range N, (G j + (F (j+1) - F j))‖ ≤ 32 := by
    apply (norm_sum_le _ _).trans
    refine (Finset.sum_le_sum fun j _ => hp.log_error i j).trans ?_
    rw [← Finset.mul_sum]
    linarith [bump_sum N i (r := 1) le_rfl]
  rw [Finset.sum_add_distrib, Finset.sum_range_sub] at hh
  have hF : ‖F N - F 0‖ ≤ 2 := (norm_sub_le _ _).trans
    (by unfold F; linarith [hp.log_small i N, hp.log_small i 0])
  simp only [tr, mul_one, ← Finset.sum_sub_distrib]
  have htri := norm_sub_le ((∑ j ∈ Finset.range N, G j) + (F N - F 0)) (F N - F 0)
  rw [add_sub_cancel_right] at htri
  change ‖∑ j ∈ Finset.range N, G j‖ ≤ _
  linarith

end

section

/-! ### Uniform mean estimates -/

variable {p : ℕ → ℂ}

lemma Grid.test_bound (hp : Grid p) (N : ℕ) :
    sqsum p (Finset.range N) (chord p) ≤ 2440 * N := by
  let s := Finset.range N
  let f := tr p s (chord p)
  let g := tr straight s (fun _ => 1)
  have h (i : ℕ) : ‖f i‖ ^ 2 ≤ 2 * 34^2 + 2 * ‖g i‖^2 := by
    have h₁ := sq_add_bound (f i - g i) (g i)
    rw [sub_add_cancel] at h₁
    have h₂ : ‖f i - g i‖ ≤ 34 := hp.test_diff N i
    nlinarith [norm_nonneg (f i - g i)]
  change (∑ i ∈ s, ‖f i‖ ^ 2) ≤ _
  apply (Finset.sum_le_sum fun i _ => h i).trans
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    show s.card = N from Finset.card_range N]
  have h₃ : ∑ i ∈ s, ‖g i‖^2 ≤ 64 * N := straight_bound N
  linarith

/-- The chord differs from the constant input by at most 1/100.
In the quadratic estimate the resulting factor is 2 · 248 / 100² < 1. -/
lemma Grid.one_bound (hp : Grid p) (N : ℕ) :
    sqsum p (Finset.range N) (fun _ => 1) ≤ 6000 * N := by
  let s := Finset.range N
  let u (i : ℕ) := chord p i - 1
  have hu (i : ℕ) : ‖(100 : ℂ) * u i‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_ofNat]
    unfold u
    linarith [hp.chord_near i]
  have hc := complex_bound hp s (fun i => 100 * u i) (fun i _ => hu i)
  rw [sqsum_scale, Complex.norm_ofNat] at hc
  have hd := sqsum_sub p s (chord p) u
  have he : (fun i => chord p i - u i) = (fun _ => 1) := by
    funext i
    simp [u]
  rw [he] at hd
  have ht : sqsum p s (chord p) ≤ 2440 * N := hp.test_bound N
  change sqsum p s (fun _ => 1) ≤ _
  linarith [Nat.cast_nonneg (α := ℝ) N]

lemma Grid.mean_bound (hp : Grid p) (N : ℕ) (g : ℕ → ℂ)
    (hg : ∀ i ∈ Finset.range N, ‖g i‖ ≤ 1) :
    (∑ i ∈ Finset.range N, ‖tr p (Finset.range N) g i‖) ≤ 1500000 * N := by
  let s := Finset.range N
  have hb : sqsum p s g ≤ 248 * sqsum p s (fun _ => 1) := complex_bound hp _ g hg
  have h₁ : sqsum p s (fun _ => 1) ≤ 6000 * N := hp.one_bound N
  have aux (x : ℝ) : x ≤ x ^ 2 + 1 := by nlinarith [sq_nonneg (x - 1)]
  apply (Finset.sum_le_sum fun i _ => aux ‖tr p s g i‖).trans
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_range]
  change sqsum p s g + _ ≤ _
  linarith [Nat.cast_nonneg (α := ℝ) N]

end

/-! ### Replacing large values by interval averages

The loss is measured by the sum of the magnitudes truncated at 1.
Cancellation controls this sum off an enlarged interval. -/

def mass (s : Finset ℕ) (g : ℕ → ℂ) := ∑ j ∈ s, ‖g j‖

lemma mass_nonneg (s : Finset ℕ) (g : ℕ → ℂ) : 0 ≤ mass s g :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

def avg (s : Finset ℕ) (g : ℕ → ℂ) : ℂ := (∑ j ∈ s, g j) / (s.card : ℂ)

lemma avg_small (s : Finset ℕ) (g : ℕ → ℂ) (hc : 0 < s.card) :
    ‖avg s g‖ * (s.card : ℝ) ≤ mass s g := by
  rw [avg, norm_div, Complex.norm_natCast, div_mul_cancel₀ _ (by positivity : (s.card : ℝ) ≠ 0)]
  exact norm_sum_le _ _

lemma avg_const (s : Finset ℕ) (g : ℕ → ℂ) (hc : 0 < s.card) :
    (∑ _j ∈ s, avg s g) = ∑ j ∈ s, g j := by
  rw [Finset.sum_const, nsmul_eq_mul, avg,
    mul_div_cancel₀ _ (by exact_mod_cast hc.ne' : (s.card : ℂ) ≠ 0)]

lemma avg_dev (s : Finset ℕ) (g : ℕ → ℂ) (hc : 0 < s.card) :
    (∑ j ∈ s, ‖g j - avg s g‖) ≤ 2 * mass s g := by
  apply (Finset.sum_le_sum fun j _ => norm_sub_le (g j) (avg s g)).trans
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm (s.card : ℝ)]
  change mass s g + _ ≤ _
  linarith [avg_small s g hc]

lemma cancel_avg (p : ℕ → ℂ) (s : Finset ℕ) (g : ℕ → ℂ) (hc : 0 < s.card) (a i : ℕ) :
    tr p s g i - tr p s (fun _ => avg s g) i =
      ∑ j ∈ s, (ker p i j - ker p i a) * (g j - avg s g) := by
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, avg_const s g hc,
    mul_sub, tr]
  ring

lemma Grid.ker_far {p : ℕ → ℂ} (hp : Grid p) {r : ℝ} (hr : 0 < r)
    {i j a : ℕ} (h : gap j a ≤ r) (hi : 2*r < gap i a) :
    ‖ker p i j - ker p i a‖ ≤ 40 * bump r a i := by
  have h₁ : (r + gap i a) / 3 ≤ ‖p i - p a‖ := by linarith [hp.lower i a]
  have h₂ : (r + gap i a) / 6 ≤ ‖p i - p j‖ := by
    linarith [hp.lower i j, gap_tri i j a]
  have h₃ : ‖p j - p a‖ ≤ 2*r := by linarith [hp.upper j a]
  have hx : 0 < ‖p i - p j‖ := by linarith
  have hy : 0 < ‖p i - p a‖ := by linarith
  have he : ker p i j - ker p i a =
      (p j - p a) / ((p i - p j) * (p i - p a)) := by
    rw [ker, ker, inv_eq_one_div, inv_eq_one_div, div_sub_div _ _
      (norm_pos_iff.mp hx) (norm_pos_iff.mp hy)]
    ring
  rw [he, norm_div, norm_mul, bump, ← mul_div_assoc]
  have hg : 0 < r + gap i a := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hm := mul_le_mul h₂ h₁ (by positivity) hx.le
  have hm' : (r + gap i a)^2 ≤ 20 * (‖p i - p j‖ * ‖p i - p a‖) := by
    linarith [mul_pos hx hy]
  calc
    _ ≤ 2*r * (20 * (‖p i - p j‖ * ‖p i - p a‖)) := by gcongr
    _ = _ := by ring

lemma near_block {r m d : ℝ} (hr : 0 < r) (hm : r ≤ 3 * m) (hd : 0 ≤ d) (h : d ≤ 2*r) :
    1 ≤ 80 * (r / (r+d)^2) * m := by
  rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [sq_le_sq₀ (show 0 ≤ r+d by positivity) (show 0 ≤ 3*r by positivity) |>.mpr
    (by linarith : r+d ≤ 3*r)]

def loss (p : ℕ → ℂ) (N : ℕ) (s : Finset ℕ) (g h : ℕ → ℂ) :=
  ∑ i ∈ Finset.range N, min 1 ‖tr p s g i - tr p s h i‖

lemma loss_avg {p : ℕ → ℂ} (hp : Grid p) (N : ℕ) (s : Finset ℕ) (g : ℕ → ℂ)
    (hc : 0 < s.card) (hm : (s.card : ℝ) ≤ 3 * mass s g) (a : ℕ)
    (hs : ∀ j ∈ s, gap j a ≤ (s.card : ℝ)) :
    loss p N s g (fun _ => avg s g) ≤ 320 * mass s g := by
  let r := (s.card : ℝ)
  have hr : 1 ≤ r := by unfold r; exact_mod_cast hc
  have hr' : 0 < r := by linarith
  calc
    _ ≤ ∑ i ∈ Finset.range N, 80 * bump r a i * mass s g := by
      apply Finset.sum_le_sum
      intro i _
      rcases le_or_gt (gap i a) (2*r) with hi | hi
      · exact min_le_of_left_le (near_block hr' hm (gap_nonneg _ _) hi)
      apply min_le_of_right_le
      rw [cancel_avg p s g hc a i]
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ j ∈ s, (40 * bump r a i) * ‖g j - avg s g‖ := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hp.ker_far hr' (hs j hj) hi) (norm_nonneg _)
        _ ≤ 40 * bump r a i * (2 * mass s g) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (avg_dev s g hc)
            (mul_nonneg (by norm_num) (bump_pos hr' a i).le)
        _ = _ := by ring
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_right (by linarith [bump_sum N a hr]) (mass_nonneg s g)


lemma clipped_triangle (x y u v : ℂ) :
    min 1 ‖(x + y) - (u + v)‖ ≤ min 1 ‖x - u‖ + min 1 ‖y - v‖ := by
  rw [add_sub_add_comm]
  rcases le_or_gt 1 ‖x - u‖ with h|h
  · rw [min_eq_left h]
    exact min_le_of_left_le (le_add_of_nonneg_right (by positivity))
  rw [min_eq_right h.le]
  rcases le_or_gt 1 ‖y - v‖ with k|k
  · rw [min_eq_left k]
    exact min_le_of_left_le (le_add_of_nonneg_left (by positivity))
  rw [min_eq_right k.le]
  exact min_le_of_right_le (norm_add_le _ _)

lemma merge (p : ℕ → ℂ) (N : ℕ) (g : ℕ → ℂ) {a b c : ℕ} (hac : a ≤ c) (hcb : c ≤ b)
    (u v : ℕ → ℂ) :
    loss p N (Finset.Ico a b) g (fun j => if j < c then u j else v j) ≤
      loss p N (Finset.Ico a c) g u + loss p N (Finset.Ico c b) g v := by
  let h (j : ℕ) := if j < c then u j else v j
  have h₁ (i : ℕ) : tr p (Finset.Ico a c) h i = tr p (Finset.Ico a c) u i := by
    exact Finset.sum_congr rfl fun j hj => by simp [h, (Finset.mem_Ico.mp hj).2]
  have h₂ (i : ℕ) : tr p (Finset.Ico c b) h i = tr p (Finset.Ico c b) v i := by
    exact Finset.sum_congr rfl fun j hj => by
      simp [h, not_lt.mpr (Finset.mem_Ico.mp hj).1]
  have sp (f : ℕ → ℂ) (i : ℕ) :
      tr p (Finset.Ico a b) f i = tr p (Finset.Ico a c) f i + tr p (Finset.Ico c b) f i :=
    (Finset.sum_Ico_consecutive _ hac hcb).symm
  unfold loss
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sp g, sp h, h₁, h₂]
  exact clipped_triangle _ _ _ _

lemma mass_split (g : ℕ → ℂ) {a b c : ℕ} (hac : a ≤ c) (hcb : c ≤ b) :
    mass (Finset.Ico a c) g + mass (Finset.Ico c b) g = mass (Finset.Ico a b) g :=
  Finset.sum_Ico_consecutive _ hac hcb

/-- Stop bisecting when the average magnitude reaches 1/3. Then it is
still at most 1, even when the two children differ in length by one. -/
lemma block_approx {p : ℕ → ℂ} (hp : Grid p) (N : ℕ) (g : ℕ → ℂ) (n : ℕ) :
    ∀ a b : ℕ, b - a = n → mass (Finset.Ico a b) g ≤ (n : ℝ) →
    ∃ h : ℕ → ℂ, (∀ j ∈ Finset.Ico a b, ‖h j‖ ≤ 1) ∧
      loss p N (Finset.Ico a b) g h ≤ 320 * mass (Finset.Ico a b) g := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b hab hm
    let s := Finset.Ico a b
    have hs : s.card = n := by simp [s, hab]
    by_cases hn : n ≤ 1
    · refine ⟨g, fun j hj => ?_, ?_⟩
      · have h₁ : ‖g j‖ ≤ mass s g :=
          Finset.single_le_sum (f := fun k => ‖g k‖) (fun _ _ => norm_nonneg _) hj
        exact h₁.trans (hm.trans (by exact_mod_cast hn))
      · simp [loss, mass_nonneg]
    by_cases hh : (n : ℝ) ≤ 3 * mass s g
    · have hc : 0 < s.card := by omega
      refine ⟨fun _ => avg s g, fun _ _ => ?_, loss_avg hp N s g hc (by rwa [hs]) a ?_⟩
      · apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < s.card)
        rw [one_mul]
        exact (avg_small s g hc).trans (by rwa [hs])
      · intro j hj
        obtain ⟨hj₁, hj₂⟩ := Finset.mem_Ico.mp hj
        rw [gap, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hj₁)), sub_le_iff_le_add]
        exact_mod_cast (show j ≤ s.card + a by omega)
    let c := (a + b) / 2
    have hac : a ≤ c := by unfold c; omega
    have hcb : c ≤ b := by unfold c; omega
    have hl : n ≤ 3 * (c-a) := by unfold c; omega
    have hr : n ≤ 3 * (b-c) := by unfold c; omega
    have hl' : (n : ℝ) ≤ 3 * ((c-a : ℕ) : ℝ) := by exact_mod_cast hl
    have hr' : (n : ℝ) ≤ 3 * ((b-c : ℕ) : ℝ) := by exact_mod_cast hr
    have hsp : mass (Finset.Ico a c) g + mass (Finset.Ico c b) g = mass s g :=
      mass_split g hac hcb
    obtain ⟨u, hu, hU⟩ := ih (c-a) (by unfold c; omega) a c rfl
      (by linarith [mass_nonneg (Finset.Ico c b) g])
    obtain ⟨v, hv, hV⟩ := ih (b-c) (by unfold c; omega) c b rfl
      (by linarith [mass_nonneg (Finset.Ico a c) g])
    refine ⟨fun j => if j < c then u j else v j, ?_, (merge p N g hac hcb u v).trans ?_⟩
    · intro j hj
      obtain ⟨hj₁, hj₂⟩ := Finset.mem_Ico.mp hj
      change ‖if j < c then u j else v j‖ ≤ 1
      split
      · exact hu j (Finset.mem_Ico.mpr ⟨hj₁, by assumption⟩)
      · exact hv j (Finset.mem_Ico.mpr ⟨by omega, hj₂⟩)
    · exact (add_le_add hU hV).trans (by rw [← mul_add, mass_split g hac hcb])


lemma approx {p : ℕ → ℂ} (hp : Grid p) (N : ℕ) (g : ℕ → ℂ) :
    ∃ h : ℕ → ℂ, (∀ j ∈ Finset.range N, ‖h j‖ ≤ 1) ∧
      loss p N (Finset.range N) g h ≤ 320 * mass (Finset.range N) g := by
  by_cases hm : mass (Finset.range N) g ≤ (N : ℝ)
  · have hs : Finset.Ico 0 N = Finset.range N := by ext; simp
    rw [← hs] at hm ⊢
    exact block_approx hp N g N 0 N (Nat.sub_zero N) hm
  refine ⟨fun _ => 0, by simp, ?_⟩
  refine le_trans (b := ∑ _i ∈ Finset.range N, (1 : ℝ))
    (Finset.sum_le_sum fun _ _ => min_le_left _ _) ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
  linarith [Nat.cast_nonneg (α := ℝ) N]

/-! ### A lower bound for the dual problem -/

lemma clip_point {D : ℝ} (hD : 1 ≤ D) (x y : ℂ) :
    D ≤ D * ‖1 + x‖ + ‖y‖ + D * min 1 ‖(D : ℂ) * x - y‖ := by
  have h₀ : 0 ≤ D := by linarith
  rcases le_or_gt 1 ‖(D : ℂ) * x - y‖ with h|h
  · rw [min_eq_left h]
    linarith [mul_nonneg h₀ (norm_nonneg (1+x)), norm_nonneg y]
  rw [min_eq_right h.le]
  have hh : ‖(D : ℂ)‖ ≤ ‖(D : ℂ) * (1+x)‖ + ‖(D : ℂ) * x‖ := by
    have ht := norm_sub_le ((D : ℂ) * (1 + x)) ((D : ℂ) * x)
    rwa [show (D : ℂ) * (1 + x) - (D : ℂ) * x = (D : ℂ) by ring] at ht
  rw [norm_mul (D : ℂ) (1+x), Complex.norm_real, Real.norm_of_nonneg h₀] at hh
  have he := norm_add_le ((D : ℂ) * x - y) y
  rw [sub_add_cancel] at he
  linarith [le_mul_of_one_le_left (norm_nonneg ((D : ℂ)*x-y)) hD]

def cost (p : ℕ → ℂ) (s A : Finset ℕ) (z : ℂ) (g : ℕ → ℂ) :=
  (∑ i ∈ A, ‖z + tr p s g i‖) + mass s g

lemma cost_nonneg (p : ℕ → ℂ) (s A : Finset ℕ) (z : ℂ) (g : ℕ → ℂ) :
    0 ≤ cost p s A z g :=
  add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (mass_nonneg _ _)

lemma mass_scale (s : Finset ℕ) (g : ℕ → ℂ) (c : ℂ) :
    mass s (fun i => c * g i) = ‖c‖ * mass s g := by
  simp only [mass, norm_mul, Finset.mul_sum]

lemma cost_scale (p : ℕ → ℂ) (s A : Finset ℕ) (z : ℂ) (g : ℕ → ℂ) (c : ℂ) :
    cost p s A (c * z) (fun i => c * g i) = ‖c‖ * cost p s A z g := by
  unfold cost
  rw [mass_scale, mul_add ‖c‖, Finset.mul_sum]
  simp only [tr_scale, ← mul_add, norm_mul]

/-- Apply the averaging construction to D times the input. The mean
estimate uses 1500000 per grid point. The density hypothesis leaves an
extra unit per point after this term is subtracted. -/
lemma dual_one {p : ℕ → ℂ} (hp : Grid p) (N : ℕ) {A : Finset ℕ}
    (ha : A ⊆ Finset.range N) {D : ℝ} (hD : 1 ≤ D) (hd : 1500001 * (N : ℝ) ≤ D * A.card)
    (g : ℕ → ℂ) :
    (N : ℝ) ≤ (320 * D^2) * cost p (Finset.range N) A 1 g := by
  let s := Finset.range N
  let G (i : ℕ) := (D : ℂ) * g i
  obtain ⟨h, hh, hl⟩ := approx hp N G
  have h₀ : 0 ≤ D := by linarith
  have hg : mass s G = D * mass s g := by
    unfold G
    rw [mass_scale, Complex.norm_real, Real.norm_of_nonneg h₀]
  have ht : ∑ i ∈ A, ‖tr p s h i‖ ≤ 1500000 * N := by
    apply le_trans _ (hp.mean_bound N h hh)
    exact Finset.sum_le_sum_of_subset_of_nonneg ha fun _ _ _ => norm_nonneg _
  have hl' : ∑ i ∈ A, min 1 ‖tr p s G i - tr p s h i‖ ≤ 320 * (D * mass s g) := by
    rw [← hg]
    apply le_trans _ hl
    exact Finset.sum_le_sum_of_subset_of_nonneg ha fun _ _ _ => by positivity
  let L := ∑ i ∈ A, ‖1 + tr p s g i‖
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hsum :
      (∑ _i ∈ A, D) ≤ ∑ i ∈ A,
        (D * ‖1 + tr p s g i‖ + ‖tr p s h i‖ +
          D * min 1 ‖tr p s G i - tr p s h i‖) := by
    refine Finset.sum_le_sum fun i _ => ?_
    unfold G
    rw [tr_scale]
    exact clip_point hD _ _
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  change (N : ℝ) ≤ 320 * D^2 * (L + mass s g)
  have he : D * L ≤ 320 * D^2 * L :=
    mul_le_mul_of_nonneg_right (by nlinarith) hL
  unfold L at *
  linarith [mul_le_mul_of_nonneg_left hl' h₀]

lemma dual_bound {p : ℕ → ℂ} (hp : Grid p) (N : ℕ) {A : Finset ℕ}
    (ha : A ⊆ Finset.range N) {D : ℝ} (hD : 1 ≤ D) (hd : 1500001 * (N : ℝ) ≤ D * A.card)
    (z : ℂ) (g : ℕ → ℂ) :
    (N : ℝ) * ‖z‖ ≤ (320 * D^2) * cost p (Finset.range N) A z g := by
  by_cases hz : z = 0
  · rw [hz, norm_zero, mul_zero]
    exact mul_nonneg (by positivity) (cost_nonneg _ _ _ _ _)
  have h := dual_one hp N ha hD hd (fun i => z⁻¹ * g i)
  rw [← inv_mul_cancel₀ hz, cost_scale, norm_inv] at h
  have h' := mul_le_mul_of_nonneg_right h (norm_nonneg z)
  rw [mul_assoc (320 * D^2), mul_comm (‖z‖⁻¹ * _), ← mul_assoc ‖z‖,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_mul] at h'
  exact h'

/-! ### Extracting residues by complex Hahn–Banach -/

abbrev Vectors := ℕ → ℂ
abbrev Tests := (ℂ × Vectors) × Vectors

def testCost (p : Vectors) (s A : Finset ℕ) (x : Tests) :=
  (∑ i ∈ A, ‖x.1.1 + tr p s x.1.2 i - x.2 i‖) + mass s x.1.2

lemma testCost_add (p : Vectors) (s A : Finset ℕ) (x y : Tests) :
    testCost p s A (x+y) ≤ testCost p s A x + testCost p s A y := by
  unfold testCost
  rw [add_add_add_comm (∑ i ∈ A, ‖x.1.1 + tr p s x.1.2 i - x.2 i‖)]
  apply add_le_add
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    change ‖(x.1.1 + y.1.1) + tr p s (fun j => x.1.2 j + y.1.2 j) i -
      (x.2 i + y.2 i)‖ ≤ _
    rw [tr_add, add_add_add_comm, add_sub_add_comm]
    exact norm_add_le _ _
  · unfold mass
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => norm_add_le (x.1.2 i) (y.1.2 i)

lemma testCost_scale (p : Vectors) (s A : Finset ℕ) (c : ℂ) (x : Tests) :
    testCost p s A (c • x) = ‖c‖ * testCost p s A x := by
  unfold testCost
  change (∑ i ∈ A, ‖c * x.1.1 + tr p s (fun j => c * x.1.2 j) i - c * x.2 i‖) +
    mass s (fun j => c * x.1.2 j) = _
  rw [mass_scale, mul_add ‖c‖, Finset.mul_sum]
  simp only [tr_scale, ← mul_add, ← mul_sub, norm_mul]

def testSeminorm (p : Vectors) (s A : Finset ℕ) (B : ℝ) (hB : 0 ≤ B) : Seminorm ℂ Tests :=
  Seminorm.of (fun x => B * testCost p s A x)
    (fun x y => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (testCost_add p s A x y) hB)
    (fun c x => by rw [testCost_scale, mul_left_comm])

/-- Extend the functional sending ((z,g),0) to N z. The negative of
its restriction to the last coordinate pairs with the desired residues. -/
lemma dual_functional (p : Vectors) (s A : Finset ℕ) (N : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hd : ∀ z g, (N : ℝ) * ‖z‖ ≤ B * cost p s A z g) :
    ∃ H : Vectors →ₗ[ℂ] ℂ, ∀ z g y,
      ‖(N : ℂ) * z - H y‖ ≤ B * testCost p s A ((z,g),y) := by
  let U : Submodule ℂ Tests := LinearMap.ker (LinearMap.snd ℂ (ℂ × Vectors) Vectors)
  let l : U →ₗ[ℂ] ℂ :=
    { toFun := fun x => (N : ℂ) * x.val.1.1
      map_add' := fun x y => mul_add _ _ _
      map_smul' := fun c x => mul_left_comm _ _ _ }
  have hl (x : U) : ‖l x‖ ≤ testSeminorm p s A B hB x.val := by
    have hx : x.val.2 = 0 := x.property
    change ‖(N : ℂ) * x.val.1.1‖ ≤ B * testCost p s A x.val
    rw [norm_mul, Complex.norm_natCast]
    simpa only [testCost, hx, Pi.zero_apply, sub_zero, cost] using hd x.val.1.1 x.val.1.2
  obtain ⟨G,hG,hbound⟩ := Module.Dual.exists_extension_of_le_seminorm U l hl
  let H : Vectors →ₗ[ℂ] ℂ := -(G.comp (LinearMap.inr ℂ (ℂ × Vectors) Vectors))
  refine ⟨H, ?_⟩
  intro z g y
  have hg : G ((z,g),0) = (N : ℂ) * z := hG ⟨((z,g),0), rfl⟩
  have he : G ((z,g),y) = (N : ℂ) * z - H y := by
    rw [show ((z,g),y) = ((z,g),(0 : Vectors)) + ((0 : ℂ × Vectors),y) by simp,
      map_add, hg]
    change _ = _ - -G (0,y)
    rw [sub_neg_eq_add]
  rw [← he]
  exact hbound _

def unitVec (j : ℕ) : Vectors := fun i => if i = j then 1 else 0

lemma mass_unit (s : Finset ℕ) {j : ℕ} (hj : j ∈ s) : mass s (unitVec j) = 1 := by
  simp [mass, unitVec, apply_ite norm, hj]

lemma tr_unit (p : Vectors) (s : Finset ℕ) {j : ℕ} (hj : j ∈ s) (i : ℕ) :
    tr p s (unitVec j) i = ker p i j := by
  simp [tr, unitVec, hj]

lemma represent (A : Finset ℕ) (H : Vectors →ₗ[ℂ] ℂ) (B : ℝ)
    (hH : ∀ y, ‖H y‖ ≤ B * mass A y) (y : Vectors) :
    H y = ∑ j ∈ A, y j * H (unitVec j) := by
  let v := ∑ j ∈ A, y j • unitVec j
  have hm : mass A (y-v) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [v, Finset.sum_apply, unitVec, hi]
  have hh := hH (y-v)
  rw [hm, mul_zero, map_sub, norm_le_zero_iff, sub_eq_zero] at hh
  rw [hh]
  simp [v, map_sum]

/-- A constant test fixes the total residue. Unit vectors bound the
individual residues, and their transforms bound the Cauchy sums by
antisymmetry of the kernel. -/
lemma residues {p : ℕ → ℂ} (hp : Grid p) (N : ℕ) {A : Finset ℕ}
    (ha : A ⊆ Finset.range N) {D : ℝ} (hD : 1 ≤ D) (hd : 1500001 * (N : ℝ) ≤ D * A.card) :
    ∃ f : ℕ → ℂ, (∑ j ∈ A, f j) = (N : ℂ) ∧
      (∀ j ∈ A, ‖f j‖ ≤ 320 * D^2) ∧ (∀ i ∈ A, ‖tr p A f i‖ ≤ 320 * D^2) := by
  let s := Finset.range N
  let B := 320 * D^2
  obtain ⟨H,hH⟩ := dual_functional p s A N (B := B) (by unfold B; positivity)
    (dual_bound hp N ha hD hd)
  have hb (y : Vectors) : ‖H y‖ ≤ B * mass A y := by
    simpa [testCost, tr, mass] using hH 0 0 y
  let f (j : ℕ) := H (unitVec j)
  have hr (y : Vectors) := represent A H B hb y
  refine ⟨f, ?_, fun j hj => ?_, fun i hi => ?_⟩
  · have he : ‖(N : ℂ) - H (fun _ => 1)‖ ≤ 0 := by
      simpa [testCost, tr, mass] using hH 1 0 (fun _ => 1)
    rw [norm_le_zero_iff, sub_eq_zero, hr] at he
    simpa [f] using he.symm
  · simpa [mass_unit A hj] using hb (unitVec j)
  · have hi' : i ∈ s := ha hi
    have ht : ‖H (tr p s (unitVec i))‖ ≤ B := by
      simpa [testCost, mass_unit s hi'] using hH 0 (unitVec i) (tr p s (unitVec i))
    rw [hr] at ht
    have he : (∑ j ∈ A, tr p s (unitVec i) j * H (unitVec j)) = -tr p A f i := by
      rw [tr, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [tr_unit p s hi', ker_anti p i j, neg_mul]
    rw [he, norm_neg] at ht
    exact ht

/-! ### From a discrete bound to the complement of small disks -/

def cauchy (A : Finset ℕ) (p f : ℕ → ℂ) (z : ℂ) :=
  ∑ j ∈ A, (z - p j)⁻¹ * f j

lemma Grid.on_circle {p : ℕ → ℂ} (hp : Grid p) {i : ℕ} {z : ℂ}
    (hz : ‖z - p i‖ = 1/4) (j : ℕ) :
    ‖(z - p j)⁻¹ - ker p i j‖ ≤ 16 * bump 1 i j := by
  by_cases h : i = j
  · subst j
    rw [ker, sub_self, inv_zero, sub_zero, norm_inv, hz]
    norm_num [bump, gap]
  have h₁ : 1/2 ≤ ‖p i - p j‖ := by linarith [hp.lower i j, gap_one h]
  have h₂ : ‖p i - p j‖ / 2 ≤ ‖z - p j‖ := by
    have hh := norm_sub_le (z - p j) (z - p i)
    rw [sub_sub_sub_cancel_left] at hh
    linarith
  have h₃ : 0 < ‖z - p j‖ := by linarith
  have h₄ : 0 < ‖p i - p j‖ := by linarith
  apply le_trans _ (hp.ker_sq i j)
  rw [ker, inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ (norm_pos_iff.mp h₃)
    (norm_pos_iff.mp h₄), one_mul, mul_one, sub_sub_sub_cancel_right, norm_div, norm_mul,
    norm_sub_rev (p i) z, hz, norm_div, norm_one]
  field_simp
  linarith

lemma Grid.circle_bound {p f : ℕ → ℂ} (hp : Grid p) {A : Finset ℕ} {N : ℕ}
    (ha : A ⊆ Finset.range N) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ j ∈ A, ‖f j‖ ≤ B) (ht : ∀ j ∈ A, ‖tr p A f j‖ ≤ B)
    {i : ℕ} (hi : i ∈ A) {z : ℂ} (hz : ‖z - p i‖ = 1/4) :
    ‖cauchy A p f z‖ ≤ 65 * B := by
  have hb : ∑ j ∈ A, bump 1 i j ≤ 4 := by
    refine le_trans ?_ (bump_sum N i le_rfl)
    exact Finset.sum_le_sum_of_subset_of_nonneg ha fun j _ _ => (bump_pos one_pos i j).le
  have hh : ‖cauchy A p f z - tr p A f i‖ ≤ 64 * B := by
    unfold cauchy tr
    rw [← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ j ∈ A, 16 * bump 1 i j * B := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [← sub_mul, norm_mul]
        exact mul_le_mul (hp.on_circle hz j) (hf j hj) (norm_nonneg _)
          (mul_nonneg (by norm_num) (bump_pos one_pos i j).le)
      _ ≤ 64 * B := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_right (by linarith) hB
  linarith [norm_sub_norm_le (cauchy A p f z) (tr p A f i), ht i hi]

lemma cauchy_outer {p f : ℕ → ℂ} {A : Finset ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ j ∈ A, ‖f j‖ ≤ B) {z : ℂ}
    (hz : (A.card : ℝ) + 1 + (∑ j ∈ A, ‖p j‖) ≤ ‖z‖) :
    ‖cauchy A p f z‖ ≤ B := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ A, ((A.card : ℝ) + 1)⁻¹ * B := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hh : ‖p j‖ ≤ ∑ k ∈ A, ‖p k‖ :=
        Finset.single_le_sum (f := fun k => ‖p k‖) (fun _ _ => norm_nonneg _) hj
      have hn : (A.card : ℝ) + 1 ≤ ‖z - p j‖ := by
        linarith [norm_sub_norm_le z (p j)]
      rw [norm_mul, norm_inv]
      exact mul_le_mul (inv_anti₀ (by positivity) hn) (hf j hj) (norm_nonneg _) (by positivity)
    _ ≤ B := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← div_eq_mul_inv]
      exact mul_le_of_le_one_left hB ((div_le_one (by positivity)).mpr (by linarith))


lemma Grid.outside {p f : ℕ → ℂ} (hp : Grid p) {A : Finset ℕ} {N : ℕ}
    (ha : A ⊆ Finset.range N) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ j ∈ A, ‖f j‖ ≤ B) (ht : ∀ j ∈ A, ‖tr p A f j‖ ≤ B)
    {z : ℂ} (hz : ∀ j ∈ A, 1/4 ≤ ‖z - p j‖) :
    ‖cauchy A p f z‖ ≤ 65 * B := by
  let R := (A.card : ℝ) + 1 + (∑ j ∈ A, ‖p j‖) + ‖z‖
  let U := {w : ℂ | ‖w‖ ≤ R} ∩ {w : ℂ | ∀ j ∈ A, 1/4 ≤ ‖w - p j‖}
  have hc : IsClosed U := by
    apply IsClosed.inter (isClosed_le continuous_norm continuous_const)
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (by fun_prop)
  have hb : Bornology.IsBounded U := by
    apply (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hw.1
  have hd : DifferentiableOn ℂ (cauchy A p f) (closure U) := by
    rw [hc.closure_eq]
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.fun_sum
    intro j hj
    have hn : w - p j ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hw.2 j hj))
    exact ((differentiableAt_id.sub_const (p j)).inv hn).mul_const (f j)
  have hz' : z ∈ U := ⟨by
    change ‖z‖ ≤ R
    unfold R
    apply le_add_of_nonneg_left
    positivity, hz⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le hb hd.diffContOnCl ?_
    (subset_closure hz')
  intro w hw
  have hw' : w ∈ U := hc.closure_eq ▸ hw.1
  by_cases ho : R ≤ ‖w‖
  · have ht' : (A.card : ℝ) + 1 + (∑ j ∈ A, ‖p j‖) ≤ ‖w‖ :=
      (le_add_of_nonneg_right (norm_nonneg z)).trans ho
    exact (cauchy_outer hB hf ht').trans (by linarith)
  by_cases hi : ∃ j ∈ A, ‖w - p j‖ = 1/4
  · obtain ⟨j, hj, he⟩ := hi
    exact hp.circle_bound ha hB hf ht hj he
  exfalso
  apply hw.2
  rw [mem_interior_iff_mem_nhds]
  have h₁ : ∀ᶠ y in 𝓝 w, ‖y‖ < R := continuousAt_id.norm.eventually_lt_const (lt_of_not_ge ho)
  have h₂ : ∀ᶠ y in 𝓝 w, ∀ j ∈ A, 1/4 < ‖y - p j‖ := by
    rw [eventually_all_finset]
    intro j hj
    have he : 1/4 < ‖w - p j‖ := lt_of_le_of_ne (hw'.2 j hj) fun he => hi ⟨j, hj, he.symm⟩
    exact ((continuousAt_id.sub continuousAt_const).norm).eventually_const_lt he
  filter_upwards [h₁, h₂] with y hy hy'
  exact ⟨hy.le, fun j hj => (hy' j hj).le⟩

/-! ### Limits of rational functions

Control of the total variation gives a uniform remainder estimate for
difference quotients, so the same ultrafilter can be used at every point. -/

structure Packet where
  indices : Finset ℕ
  center : ℕ → ℂ
  weight : ℕ → ℂ

namespace Packet

variable (P : Packet)

def value := cauchy P.indices P.center P.weight

def derivValue (z : ℂ) :=
  ∑ j ∈ P.indices, (-((z - P.center j)⁻¹)^2) * P.weight j

def Far (z : ℂ) (d : ℝ) := ∀ j ∈ P.indices, d ≤ ‖z - P.center j‖

def Good (B R : ℝ) : Prop :=
  (∑ j ∈ P.indices, P.weight j) = 1 ∧
  (∑ j ∈ P.indices, ‖P.weight j‖) ≤ B ∧
  ∀ j ∈ P.indices, ‖P.center j‖ ≤ R

variable {P} {B R : ℝ}

lemma Good.estimate (h : P.Good B R) (g : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ j ∈ P.indices, ‖g j‖ ≤ C) :
    ‖∑ j ∈ P.indices, g j * P.weight j‖ ≤ C * B := by
  apply (norm_sum_le _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.2.1 hC)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hg j hj) (norm_nonneg _)

lemma Good.deriv_bound (h : P.Good B R) {z : ℂ} {d : ℝ} (hd : 0 < d) (hz : P.Far z d) :
    ‖P.derivValue z‖ ≤ (d⁻¹)^2 * B := by
  apply h.estimate _ (sq_nonneg _)
  intro j hj
  rw [norm_neg, norm_pow, norm_inv]
  exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hd (hz j hj)) 2

lemma remainder_identity {x t : ℂ} (hx : x ≠ 0) (ht : t ≠ 0) (hxt : x+t ≠ 0) :
    t⁻¹ * ((x+t)⁻¹ - x⁻¹) - (-(x⁻¹)^2) = t * (x⁻¹)^2 * (x+t)⁻¹ := by
  field_simp
  ring

lemma Good.remainder_bound (h : P.Good B R) {z t : ℂ} {d : ℝ}
    (hd : 0 < d) (hz : P.Far z d) (ht : t ≠ 0) (htd : ‖t‖ < d/2) :
    ‖t⁻¹ * (P.value (z+t) - P.value z) - P.derivValue z‖ ≤
      (‖t‖ * (d⁻¹)^2 * (d/2)⁻¹) * B := by
  let g (j : ℕ) := t⁻¹ * ((z+t - P.center j)⁻¹ - (z - P.center j)⁻¹) -
    (-((z - P.center j)⁻¹)^2)
  have he : t⁻¹ * (P.value (z+t) - P.value z) - P.derivValue z =
      ∑ j ∈ P.indices, g j * P.weight j := by
    unfold value cauchy derivValue
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold g
    ring
  rw [he]
  apply h.estimate g (by positivity)
  intro j hj
  let x := z - P.center j
  have hx : d ≤ ‖x‖ := hz j hj
  have hxt : d/2 ≤ ‖x+t‖ := by
    have hu := norm_sub_le (x+t) t
    rw [add_sub_cancel_right] at hu
    linarith
  unfold g
  rw [show z+t-P.center j = x+t by unfold x; ring]
  change ‖t⁻¹ * ((x+t)⁻¹ - x⁻¹) - (-(x⁻¹)^2)‖ ≤ _
  rw [remainder_identity (norm_pos_iff.mp (hd.trans_le hx)) ht
    (norm_pos_iff.mp ((half_pos hd).trans_le hxt)), norm_mul, norm_mul, norm_pow,
    norm_inv, norm_inv]
  have h₁ := inv_anti₀ hd hx
  have h₂ := inv_anti₀ (half_pos hd) hxt
  gcongr

lemma Good.at_infinity (h : P.Good B R) (hR : 0 ≤ R) {z : ℂ} (hz : R < ‖z‖) :
    ‖z * P.value z - 1‖ ≤ (R * (‖z‖ - R)⁻¹) * B := by
  let g (j : ℕ) := z * (z - P.center j)⁻¹ - 1
  have he : z * P.value z - 1 = ∑ j ∈ P.indices, g j * P.weight j := by
    unfold value cauchy
    rw [← h.1, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold g
    ring
  rw [he]
  have hpos : 0 < ‖z‖ - R := sub_pos.mpr hz
  apply h.estimate g (by positivity)
  intro j hj
  have hc := h.2.2 j hj
  have hn : ‖z‖ - R ≤ ‖z - P.center j‖ := by
    linarith [norm_sub_norm_le z (P.center j)]
  have hne := norm_pos_iff.mp (hpos.trans_le hn)
  have eq : g j = P.center j * (z - P.center j)⁻¹ := by
    unfold g
    field_simp
    ring
  rw [eq, norm_mul, norm_inv]
  exact mul_le_mul hc (inv_anti₀ hpos hn) (by positivity) hR

end Packet

abbrev uf : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))

lemma uf_le : uf ≤ atTop := Ultrafilter.of_le _

lemma converges {v : ℕ → ℂ} {M : ℝ} (hv : ∀ᶠ n in atTop, ‖v n‖ ≤ M) :
    Tendsto v uf (𝓝 (limUnder uf v)) := by
  have hm : map v uf ≤ 𝓟 (Metric.closedBall 0 M) := by
    rw [le_principal_iff, mem_map]
    change ∀ᶠ n in uf, v n ∈ Metric.closedBall 0 M
    filter_upwards [hv.filter_mono uf_le] with n hn
    rwa [Metric.mem_closedBall, dist_zero_right]
  have hc := isCompact_closedBall (0 : ℂ) M
  have h' := isCompact_iff_ultrafilter_le_nhds.mp hc
    (Ultrafilter.map v (Ultrafilter.of (atTop : Filter ℕ)))
  rw [Ultrafilter.coe_map] at h'
  obtain ⟨z, _, hz⟩ := h' hm
  exact tendsto_nhds_limUnder ⟨z, hz⟩

def limitFn (P : ℕ → Packet) (z : ℂ) := limUnder uf (fun n => (P n).value z)

/-- At each exterior point, the poles eventually stay a fixed distance
away. The difference quotient error is then uniformly linear in the step. -/
lemma limit_analytic {K : Set ℂ} (hk : IsCompact K) (P : ℕ → Packet) {B R M : ℝ}
    (hg : ∀ᶠ n in atTop, (P n).Good B R)
    (hb : ∀ z ∉ K, ∀ᶠ n in atTop, ‖(P n).value z‖ ≤ M)
    (hf : ∀ z ∉ K, ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop, (P n).Far z d) :
    AnalyticOnNhd ℂ (limitFn P) Kᶜ := by
  apply DifferentiableOn.analyticOnNhd _ hk.isClosed.isOpen_compl
  intro z hz
  obtain ⟨d, hd, hfar⟩ := hf z hz
  let D := limUnder uf fun n => (P n).derivValue z
  have hD : Tendsto (fun n => (P n).derivValue z) uf (𝓝 D) := by
    apply converges (M := (d⁻¹)^2 * B)
    filter_upwards [hg, hfar] with n hn hn'
    exact hn.deriv_bound hd hn'
  have hF (w : ℂ) (hw : w ∉ K) :
      Tendsto (fun n => (P n).value w) uf (𝓝 (limitFn P w)) := converges (hb w hw)
  suffices H : HasDerivAt (limitFn P) D z from H.differentiableAt.differentiableWithinAt
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun t : ℂ => ‖t‖ * (d⁻¹)^2 * (d/2)⁻¹ * B) (𝓝[≠] 0) (𝓝 0) := by
    have h₀ : Tendsto (fun t : ℂ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [norm_zero, zero_mul] using
      (((h₀.norm.mul_const ((d⁻¹)^2)).mul_const ((d/2)⁻¹)).mul_const B)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  have h₁ : ∀ᶠ t : ℂ in 𝓝[≠] 0, ‖t‖ < d/2 := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact (continuous_norm.tendsto (0 : ℂ)).eventually_lt_const (by simpa using half_pos hd)
  have h₂ : ∀ᶠ t : ℂ in 𝓝[≠] 0, z+t ∈ Kᶜ := by
    have h₀ : Tendsto (fun t : ℂ => z+t) (𝓝[≠] 0) (𝓝 z) := by
      simpa using (tendsto_const_nhds (x := z) (f := 𝓝[≠] (0 : ℂ))).add
        (tendsto_id.mono_left nhdsWithin_le_nhds)
    exact h₀.eventually (hk.isClosed.isOpen_compl.eventually_mem hz)
  filter_upwards [h₁, h₂, self_mem_nhdsWithin] with t ht₁ ht₂ ht₃
  change t ≠ 0 at ht₃
  rw [smul_eq_mul]
  have hlim := ((((hF (z+t) ht₂).sub (hF z hz)).const_mul t⁻¹).sub hD).norm
  refine le_of_tendsto hlim ?_
  filter_upwards [hg.filter_mono uf_le, hfar.filter_mono uf_le] with n hn hn'
  exact hn.remainder_bound hd hn' ht₃ ht₁

lemma limit_infinity {K : Set ℂ} (hk : IsCompact K) (P : ℕ → Packet) {B R M : ℝ}
    (hR : 0 ≤ R) (hg : ∀ᶠ n in atTop, (P n).Good B R)
    (hb : ∀ z ∉ K, ∀ᶠ n in atTop, ‖(P n).value z‖ ≤ M) :
    Tendsto (fun z => z * limitFn P z) (cocompact ℂ) (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun z : ℂ => ‖z‖ - R) (cocompact ℂ) atTop :=
    (tendsto_atTop_add_const_right _ (-R) tendsto_norm_cocompact_atTop).congr
      (fun z => by ring)
  have hb' : Tendsto (fun z : ℂ => R * (‖z‖ - R)⁻¹ * B) (cocompact ℂ) (𝓝 0) := by
    simpa using ((ht.inv_tendsto_atTop.const_mul R).mul_const B)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb'
  filter_upwards [hk.compl_mem_cocompact, ht.eventually_gt_atTop 0] with z hz hz'
  have hlim := (((converges (hb z hz)).const_mul z).sub_const 1).norm
  apply le_of_tendsto hlim
  filter_upwards [hg.filter_mono uf_le] with n hn
  exact hn.at_infinity hR (sub_pos.mp hz')

lemma violates_capacity {K : Set ℂ} (hk : IsCompact K) (P : ℕ → Packet) {B R M : ℝ}
    (hR : 0 ≤ R) (hM : 0 < M) (hg : ∀ᶠ n in atTop, (P n).Good B R)
    (hb : ∀ z ∉ K, ∀ᶠ n in atTop, ‖(P n).value z‖ ≤ M)
    (hf : ∀ z ∉ K, ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop, (P n).Far z d) :
    ¬ ZeroAnalyticCapacity K := by
  intro hcap
  have ha := limit_analytic hk P hg hb hf
  have hInf := limit_infinity hk P hR hg hb
  have h₀ : Tendsto (limitFn P) (cocompact ℂ) (𝓝 0) := by
    have hi : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded
    have hu := hi.mul hInf
    rw [zero_mul] at hu
    refine hu.congr' ?_
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop (0 : ℝ)] with z hz
    exact inv_mul_cancel_left₀ (norm_pos_iff.mp hz) _
  have hne : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
  let F (z : ℂ) := limitFn P z / (M : ℂ)
  have han : AnalyticOnNhd ℂ F Kᶜ := fun z hz => (ha z hz).div analyticAt_const hne
  have hbound (z : ℂ) (hz : z ∉ K) : ‖F z‖ ≤ 1 := by
    unfold F
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hM.le,
      div_le_one hM]
    exact le_of_tendsto (converges (hb z hz)).norm ((hb z hz).filter_mono uf_le)
  have hlim : Tendsto F (cocompact ℂ) (𝓝 0) := by simpa [F] using h₀.div_const (M : ℂ)
  have hf' : Tendsto (fun z => z * F z) (cocompact ℂ) (𝓝 (1 / (M : ℂ))) := by
    simpa only [F, mul_div_assoc] using hInf.div_const (M : ℂ)
  exact (div_ne_zero one_ne_zero hne) (tendsto_nhds_unique hf' (hcap F han hbound hlim))

/-! ### Sampling a set in a nearly straight parametrization -/

def Flat (q : ℝ → ℂ) : Prop :=
  ∀ x y : ℝ, ‖q x - q y - ((x : ℂ) - y)‖ ≤ |x-y| / 100

lemma Flat.upper {q : ℝ → ℂ} (hq : Flat q) (x y : ℝ) :
    ‖q x - q y‖ ≤ 2 * |x-y| := by
  have hh := norm_sub_norm_le (q x - q y) ((x : ℂ) - y)
  have he : ‖(x : ℂ) - y‖ = |x-y| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [he] at hh
  linarith [hq x y, abs_nonneg (x-y)]

def sample (q : ℝ → ℂ) (N i : ℕ) := (N : ℂ) * q ((i : ℝ) / N)

lemma Flat.grid {q : ℝ → ℂ} (hq : Flat q) {N : ℕ} (hN : 0 < N) :
    Grid (sample q N) := by
  intro i j
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hr : (0 : ℝ) < N := by exact_mod_cast hN
  let x := (i : ℝ) / N
  let y := (j : ℝ) / N
  have he : (N : ℂ) * ((x : ℂ) - y) = (i : ℂ) - j := by
    unfold x y
    push_cast
    field_simp
  have hd : (N : ℝ) * |x-y| = gap i j := by
    rw [← gap_cast, ← he, norm_mul, Complex.norm_natCast, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
  change ‖(N : ℂ) * q x - N * q y - ((i : ℂ) - j)‖ ≤ _
  rw [← he, ← mul_sub, ← mul_sub, norm_mul, Complex.norm_natCast]
  linarith [mul_le_mul_of_nonneg_left (hq x y) hr.le]

def tile (N i : ℕ) : Set ℝ := Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N)

def active (E : Set ℝ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter (fun i => ∃ x ∈ E, x ∈ tile N i)

lemma mem_active {E : Set ℝ} {N i : ℕ} :
    i ∈ active E N ↔ i ∈ Finset.range N ∧ ∃ x ∈ E, x ∈ tile N i := by
  classical
  exact Finset.mem_filter

lemma active_sub (E : Set ℝ) (N : ℕ) : active E N ⊆ Finset.range N :=
  fun _ h => (mem_active.mp h).1

lemma tile_cover {E : Set ℝ} (he : E ⊆ Ico 0 1) {N : ℕ} (hN : 0 < N) :
    E ⊆ ⋃ i ∈ active E N, tile N i := by
  intro x hx
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hx₀ : 0 ≤ x * N := mul_nonneg (he hx).1 hn.le
  let i := ⌊x * (N : ℝ)⌋₊
  have hi : i ∈ Finset.range N := by
    rw [Finset.mem_range, Nat.floor_lt hx₀]
    exact mul_lt_of_lt_one_left hn (he hx).2
  have ht : x ∈ tile N i :=
    ⟨(div_le_iff₀ hn).mpr (Nat.floor_le hx₀), (le_div_iff₀ hn).mpr (Nat.lt_floor_add_one _).le⟩
  exact mem_iUnion₂.mpr ⟨i, mem_active.mpr ⟨hi, x, hx, ht⟩, ht⟩

lemma active_count {E : Set ℝ} (he : E ⊆ Ico 0 1) {N : ℕ} (hN : 0 < N) :
    volume.real E * N ≤ ((active E N).card : ℝ) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have ht (i : ℕ) : volume (tile N i) = ENNReal.ofReal (1 / (N : ℝ)) := by
    unfold tile
    rw [Real.volume_Icc, ← sub_div, add_sub_cancel_left]
  have hu : volume E ≤ ENNReal.ofReal (((active E N).card : ℝ) / N) := by
    refine (measure_mono (tile_cover he hN)).trans ((measure_biUnion_finset_le _ _).trans ?_)
    simp only [ht, Finset.sum_const, nsmul_eq_mul]
    rw [show ((active E N).card : ℝ) / N = (active E N).card * (1 / (N : ℝ)) by ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
  rw [ENNReal.toReal_ofReal (by positivity)] at hm
  exact (le_div_iff₀ hn).mp hm

lemma active_density {E : Set ℝ} (he : E ⊆ Ico 0 1) (hE : volume E ≠ 0) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ N : ℕ, 0 < N →
      1500001 * (N : ℝ) ≤ D * (active E N).card := by
  have hfin : volume E ≠ ⊤ := ne_of_lt ((measure_mono he).trans_lt (by
    rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top))
  have hv : 0 < volume.real E := ENNReal.toReal_pos hE hfin
  refine ⟨1 + 1500001 / volume.real E, by linarith [show 0 < 1500001 / volume.real E by positivity],
    fun N hN => ?_⟩
  calc
    _ = (1500001 / volume.real E) * (volume.real E * N) := by field_simp
    _ ≤ _ := by
      have hh := active_count he hN
      gcongr
      linarith

lemma near_set {q : ℝ → ℂ} (hq : Flat q) (v : ℂ) {E : Set ℝ} {K : Set ℂ}
    (he : ∀ x ∈ E, v * q x ∈ K) {N i : ℕ} (hi : i ∈ active E N) :
    ∃ w ∈ K, ‖v * q ((i : ℝ) / N) - w‖ ≤ (2 * ‖v‖) / N := by
  obtain ⟨_, x, hx, hx₁, hx₂⟩ := mem_active.mp hi
  have hd : |(i : ℝ) / N - x| ≤ 1 / N := by
    rw [abs_of_nonpos (sub_nonpos.mpr hx₁)]
    rw [add_div] at hx₂
    linarith
  refine ⟨_, he x hx, ?_⟩
  rw [← mul_sub, norm_mul]
  calc
    _ ≤ ‖v‖ * (2 * (1 / N)) :=
      mul_le_mul_of_nonneg_left ((hq.upper _ _).trans (by gcongr)) (norm_nonneg _)
    _ = _ := by ring

/-! ### Rational functions with poles approaching the compact set -/

def pack (E : Set ℝ) (q : ℝ → ℂ) (v : ℂ) (N : ℕ) (f : ℕ → ℂ) : Packet where
  indices := active E N
  center i := v * q ((i : ℝ) / N)
  weight i := f i / (N : ℂ)

lemma pack_good {E : Set ℝ} {q : ℝ → ℂ} {v : ℂ} {K : Set ℂ} {C B : ℝ}
    (hq : Flat q) (he : ∀ x ∈ E, v * q x ∈ K) (hc : ∀ w ∈ K, ‖w‖ ≤ C)
    (hB : 0 ≤ B) {N : ℕ} (hN : 0 < N) {f : ℕ → ℂ}
    (hm : ∑ i ∈ active E N, f i = (N : ℂ)) (hf : ∀ i ∈ active E N, ‖f i‖ ≤ B) :
    (pack E q v N f).Good B (max C 0 + 2 * ‖v‖) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hn' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨?_, ?_, ?_⟩
  · change (∑ i ∈ active E N, f i / (N : ℂ)) = 1
    rw [← Finset.sum_div, hm, div_self (by exact_mod_cast hN.ne' : (N : ℂ) ≠ 0)]
  · change (∑ i ∈ active E N, ‖f i / (N : ℂ)‖) ≤ B
    calc
      _ ≤ ∑ _i ∈ active E N, B / N := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [norm_div, Complex.norm_natCast]
        exact div_le_div_of_nonneg_right (hf i hi) hn.le
      _ ≤ B := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ hn, mul_comm B]
        have hcard := Finset.card_le_card (active_sub E N)
        rw [Finset.card_range] at hcard
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB
  · intro i hi
    change ‖v * q ((i : ℝ) / N)‖ ≤ _
    obtain ⟨w, hw, hdist⟩ := near_set hq v he hi
    have hdist' : 2 * ‖v‖ / N ≤ 2 * ‖v‖ :=
      div_le_self (by positivity) hn'
    linarith [norm_sub_norm_le (v * q ((i : ℝ) / N)) w, hc w hw, le_max_left C 0]

lemma pack_far {E : Set ℝ} {q : ℝ → ℂ} {v : ℂ} {K : Set ℂ}
    (hK : IsCompact K) (hq : Flat q) (he : ∀ x ∈ E, v * q x ∈ K)
    (f : ℕ → ℕ → ℂ) (z : ℂ) (hz : z ∉ K) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ N in atTop, (pack E q v N (f N)).Far z d := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl z hz
  have ht : Tendsto (fun N : ℕ => 2 * ‖v‖ / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ⟨r/2, half_pos hr, ?_⟩
  filter_upwards [ht.eventually_lt_const (half_pos hr)] with N hN
  intro i hi
  change r/2 ≤ ‖z - v * q ((i : ℝ) / N)‖
  obtain ⟨w, hw, hdist⟩ := near_set hq v he hi
  have hzw : r ≤ ‖z - w‖ := by
    by_contra! hh
    have hw' : w ∈ Metric.ball z r := by rwa [Metric.mem_ball, dist_comm, dist_eq_norm]
    exact hb hw' hw
  have hu := norm_add_le (z - v * q ((i : ℝ) / N)) (v * q ((i : ℝ) / N) - w)
  rw [sub_add_sub_cancel] at hu
  linarith

lemma rescale_sub (q : ℝ → ℂ) {v : ℂ} (hv : v ≠ 0) (N i : ℕ) (z : ℂ) :
    (N : ℂ) / v * z - sample q N i =
      ((N : ℂ) / v) * (z - v * q ((i : ℝ) / N)) := by
  unfold sample
  field_simp

lemma pack_value (E : Set ℝ) (q : ℝ → ℂ) {v : ℂ} (hv : v ≠ 0)
    (N : ℕ) (f : ℕ → ℂ) (z : ℂ) :
    v * (pack E q v N f).value z =
      cauchy (active E N) (sample q N) f ((N : ℂ) / v * z) := by
  unfold Packet.value cauchy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [rescale_sub q hv, mul_inv_rev, inv_div]
  change v * ((z - v * q ((i : ℝ) / N))⁻¹ * (f i / N)) = _
  simp only [div_eq_mul_inv]
  ring

lemma pack_bound {E : Set ℝ} {q : ℝ → ℂ} {v : ℂ} (hv : v ≠ 0) (hq : Flat q)
    {B : ℝ} (hB : 0 ≤ B) {N : ℕ} (hN : 0 < N) {f : ℕ → ℂ}
    (hf : ∀ j ∈ active E N, ‖f j‖ ≤ B)
    (ht : ∀ i ∈ active E N, ‖tr (sample q N) (active E N) f i‖ ≤ B)
    {z : ℂ} {d : ℝ} (hd : 0 < d) (hfar : (pack E q v N f).Far z d)
    (hbig : ‖v‖ / (4 * d) ≤ N) :
    ‖(pack E q v N f).value z‖ ≤ 65 * B / ‖v‖ := by
  have hv' := norm_pos_iff.mpr hv
  rw [le_div_iff₀ hv', mul_comm, ← norm_mul, pack_value E q hv]
  apply (hq.grid hN).outside (active_sub E N) hB hf ht
  intro i hi
  rw [rescale_sub q hv, norm_mul, norm_div, Complex.norm_natCast]
  have hh : d ≤ ‖z - v * q ((i : ℝ) / N)‖ := hfar i hi
  rw [div_le_iff₀ (by positivity)] at hbig
  calc
    _ ≤ (N : ℝ) / ‖v‖ * d := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hv']
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)


/-- A positive outer measure set of parameters meets a fixed positive
fraction of the mesh intervals at every resolution. Rescale the residues
by 1/N so the coefficient at infinity stays equal to 1. -/
lemma flat_null {K : Set ℂ} (hK : IsCompact K) (hcap : ZeroAnalyticCapacity K)
    {E : Set ℝ} (hs : E ⊆ Ico 0 1) {q : ℝ → ℂ} (hq : Flat q)
    {v : ℂ} (hv : v ≠ 0) (he : ∀ x ∈ E, v * q x ∈ K) : volume E = 0 := by
  by_contra hE
  obtain ⟨D, hD, hd⟩ := active_density hs hE
  let B := 320 * D^2
  have hB : 0 < B := by
    have : 0 < D := by linarith
    unfold B
    positivity
  have hres (N : ℕ) : ∃ f : ℕ → ℂ, 0 < N →
      (∑ j ∈ active E N, f j) = (N : ℂ) ∧ (∀ j ∈ active E N, ‖f j‖ ≤ B) ∧
      (∀ i ∈ active E N, ‖tr (sample q N) (active E N) f i‖ ≤ B) := by
    by_cases hn : 0 < N
    · obtain ⟨f, hf⟩ := residues (hq.grid hn) N (active_sub E N) hD (hd N hn)
      exact ⟨f, fun _ => hf⟩
    exact ⟨0, fun h => False.elim (hn h)⟩
  choose f hf using hres
  let P (N : ℕ) := pack E q v N (f N)
  obtain ⟨C, hc⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  have hg : ∀ᶠ N in atTop, (P N).Good B (max C 0 + 2 * ‖v‖) := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact pack_good hq he hc hB.le hN (hf N hN).1 (hf N hN).2.1
  have hfar (z : ℂ) (hz : z ∉ K) : ∃ d : ℝ, 0 < d ∧ ∀ᶠ N in atTop, (P N).Far z d :=
    pack_far hK hq he f z hz
  have hv' := norm_pos_iff.mpr hv
  have hb (z : ℂ) (hz : z ∉ K) : ∀ᶠ N in atTop, ‖(P N).value z‖ ≤ 65 * B / ‖v‖ := by
    obtain ⟨d,hd',hfd⟩ := hfar z hz
    filter_upwards [eventually_gt_atTop 0, hfd, tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (‖v‖ / (4 * d)))] with N hN hn hn'
    exact pack_bound hv hq hB.le hN (hf N hN).2.1 (hf N hN).2.2 hd' hn hn'
  exact violates_capacity hK P (by positivity) (by positivity) hg hb hfar hcap

/-! ### Localization on differentiability pieces -/

lemma line_action (A : ℝ →L[ℝ] ℂ) (x : ℝ) : A x = x * A 1 := by
  have ha := A.map_smul x (1 : ℝ)
  rwa [smul_eq_mul, mul_one, Complex.real_smul] at ha

def accuracy (v : ℂ) : ℝ≥0 := (‖v‖₊ / lipschitzExtensionConstant ℂ) / 100

lemma accuracy_pos {v : ℂ} (hv : v ≠ 0) : 0 < accuracy v :=
  div_pos (div_pos (nnnorm_pos.mpr hv) (lipschitzExtensionConstant_pos ℂ)) (by norm_num)

lemma piece_null {K : Set ℂ} (hK : IsCompact K) (hcap : ZeroAnalyticCapacity K)
    {γ : ℝ → ℂ} {E : Set ℝ} (hs : E ⊆ Ico 0 1) (he : ∀ x ∈ E, γ x ∈ K)
    {A : ℝ →L[ℝ] ℂ} (hv : A 1 ≠ 0)
    (ha : ApproximatesLinearOn γ A E (accuracy (A 1))) : volume E = 0 := by
  obtain ⟨g, hg, heq⟩ := ha.lipschitzOnWith.extend_finite_dimension
  have hmul : lipschitzExtensionConstant ℂ * accuracy (A 1) = ‖A 1‖₊ / 100 := by
    rw [accuracy, ← mul_div_assoc, mul_div_cancel₀ _ (lipschitzExtensionConstant_pos ℂ).ne']
  rw [hmul] at hg
  let q (x : ℝ) := (x : ℂ) + g x / A 1
  have hq : Flat q := by
    intro x y
    have hh := hg.norm_sub_le x y
    rw [NNReal.coe_div, NNReal.coe_ofNat, coe_nnnorm, Real.norm_eq_abs] at hh
    rw [show q x - q y - ((x : ℂ) - y) = (g x - g y) / A 1 by unfold q; ring,
      norm_div, div_le_iff₀ (norm_pos_iff.mpr hv)]
    linarith
  apply flat_null hK hcap hs hq hv
  intro x hx
  have he' : γ x - A x = g x := heq hx
  have hn : A 1 * q x = γ x := by
    rw [show q x = (x : ℂ) + g x / A 1 from rfl, mul_add, mul_div_cancel₀ _ hv,
      ← he', line_action A x]
    ring
  rw [hn]
  exact he x hx

lemma image_null {C : ℝ≥0} {γ : ℝ → ℂ} (hγ : LipschitzWith C γ)
    {E : Set ℝ} (he : volume E = 0) : μH[1] (γ '' E) = 0 := by
  have hh := hγ.hausdorffMeasure_image_le (d := 1) zero_le_one E
  rw [hausdorffMeasure_real, he, mul_zero] at hh
  exact le_antisymm hh zero_le

/-- Use a relative tolerance for nonzero linear maps and an arbitrary
absolute tolerance ε for zero maps. The latter pieces have total image
length at most ε because their parameter sets lie in disjoint measurable
subsets of the unit interval. -/
lemma differentiable_pieces {K : Set ℂ} (hK : IsCompact K) (hcap : ZeroAnalyticCapacity K)
    {C : ℝ≥0} {γ : ℝ → ℂ} (hγ : LipschitzWith C γ) {s : Set ℝ}
    (hs : s ⊆ Ico 0 1) (he : ∀ x ∈ s, γ x ∈ K)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ γ x) :
    μH[1] (γ '' s) = 0 := by
  apply le_antisymm _ zero_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  rw [zero_add]
  let r (A : ℝ →L[ℝ] ℂ) := if A 1 = 0 then ε else accuracy (A 1)
  have hr (A : ℝ →L[ℝ] ℂ) : r A ≠ 0 := by
    unfold r
    split
    · exact hε.ne'
    · exact (accuracy_pos (by assumption)).ne'
  obtain ⟨t, A, hdis, hm, hcov, happ, _⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt γ s (fderiv ℝ γ)
      (fun x hx => (hd x hx).hasFDerivAt.hasFDerivWithinAt) r hr
  let u (n : ℕ) := Ico (0 : ℝ) 1 ∩ t n
  have hpieces (n : ℕ) : μH[1] (γ '' (s ∩ t n)) ≤ (ε : ℝ≥0∞) * volume (u n) := by
    have ha := happ n
    by_cases hv : A n 1 = 0
    · have hA : A n = 0 := by
        apply ContinuousLinearMap.ext
        intro x
        rw [line_action (A n) x, hv]
        simp
      have hl : LipschitzOnWith ε γ (s ∩ t n) := by
        simpa [r, hA] using ha.lipschitzOnWith
      have hi := hl.hausdorffMeasure_image_le (d := 1) zero_le_one
      rw [ENNReal.rpow_one, hausdorffMeasure_real] at hi
      have hus : s ∩ t n ⊆ u n := fun _ hx => ⟨hs hx.1, hx.2⟩
      exact hi.trans (mul_le_mul_right (measure_mono hus) _)
    · rw [show r (A n) = accuracy (A n 1) by simp [r, hv]] at ha
      have hh := piece_null hK hcap (inter_subset_left.trans hs)
        (fun x hx => he x hx.1) hv ha
      rw [image_null hγ hh]
      exact zero_le
  have hsub : γ '' s ⊆ ⋃ n, γ '' (s ∩ t n) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hcov hx)
    exact mem_iUnion.mpr ⟨n, x, ⟨hx, hn⟩, rfl⟩
  have hud : Pairwise (Function.onFun Disjoint u) :=
    fun _ _ h => (hdis h).mono inter_subset_right inter_subset_right
  have hum (n : ℕ) : MeasurableSet (u n) := measurableSet_Ico.inter (hm n)
  have hvol : volume (⋃ n, u n) ≤ 1 := by
    refine (measure_mono (iUnion_subset fun _ => inter_subset_left)).trans ?_
    simp [Real.volume_Ico]
  calc
    _ ≤ μH[1] (⋃ n, γ '' (s ∩ t n)) := measure_mono hsub
    _ ≤ ∑' n, μH[1] (γ '' (s ∩ t n)) := measure_iUnion_le _
    _ ≤ ∑' n, (ε : ℝ≥0∞) * volume (u n) := ENNReal.tsum_le_tsum hpieces
    _ ≤ ε := by
      rw [ENNReal.tsum_mul_left, ← measure_iUnion hud hum]
      exact (mul_le_mul_right hvol (ε : ℝ≥0∞)).trans_eq (mul_one _)

/-- Every compact set of zero analytic capacity meets each Lipschitz
curve in a set of zero one-dimensional Hausdorff measure. -/
theorem curve_null {K : Set ℂ} (hK : IsCompact K) (hcap : ZeroAnalyticCapacity K)
    {C : ℝ≥0} {γ : ℝ → ℂ} (hγ : LipschitzWith C γ) :
    μH[1] (K ∩ γ '' Icc 0 1) = 0 := by
  let s := {x : ℝ | x ∈ Ico 0 1 ∧ γ x ∈ K ∧ DifferentiableAt ℝ γ x}
  let bad := {x : ℝ | ¬ DifferentiableAt ℝ γ x} ∪ {1}
  have hs : μH[1] (γ '' s) = 0 := differentiable_pieces hK hcap hγ
    (fun _ hx => hx.1) (fun _ hx => hx.2.1) (fun _ hx => hx.2.2)
  have hb : volume bad = 0 := measure_union_null
    (ae_iff.mp (hγ.ae_differentiableAt (μ := volume))) (measure_singleton 1)
  apply measure_mono_null _ (measure_union_null hs (image_null hγ hb))
  rintro _ ⟨hx, t, ht, rfl⟩
  by_cases h : t ∈ bad
  · exact Or.inr (mem_image_of_mem _ h)
  apply Or.inl
  have ht' : t ≠ 1 := fun he => h (Or.inr he)
  have hd : DifferentiableAt ℝ γ t := by
    by_contra hnd
    exact h (Or.inl hnd)
  exact ⟨t, ⟨⟨ht.1, lt_of_le_of_ne ht.2 ht'⟩, hx, hd⟩, rfl⟩

end CurveCapacity

end

/-!
## The planar Besicovitch projection theorem

We use the cone and density method, as in Section 3.3 of "One-Dimensional
Rectifiable Sets" (https://doi.org/10.1017/9781009288057.004).
We require each point to be isolated in its fibre and impose an upper
bound on the mass of strips through the point.
In the angular argument we work inside compact sets of such directions,
covering their gaps by balls. For a fixed direction, a pair of points in a
narrow cone then rules out density of the projection near the first point.
-/

noncomputable section

open MeasureTheory Set Filter Metric Topology
open scoped ENNReal NNReal
open OMA.S_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0

namespace PlaneProjection

def step (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

lemma step_lim : Tendsto step atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall step_pos⟩

lemma psub (θ : ℝ) (x y : ℂ) : projection θ x - projection θ y = projection θ (x - y) := by
  simp only [projection, Complex.sub_re, Complex.sub_im]
  ring

lemma rot (θ : ℝ) (z : ℂ) :
    projection θ z ^ 2 + (z.im * Real.cos θ - z.re * Real.sin θ)^2 = ‖z‖^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, projection]
  linear_combination (z.re^2 + z.im^2) * Real.sin_sq_add_cos_sq θ

lemma plip (θ : ℝ) : LipschitzWith 1 (projection θ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, psub, NNReal.coe_one, one_mul, dist_eq_norm]
  nlinarith [rot θ (x-y), sq_abs (projection θ (x-y)), norm_nonneg (x-y),
    sq_nonneg ((x-y).im * Real.cos θ - (x-y).re * Real.sin θ)]

lemma proj_le (θ : ℝ) (S : Set ℂ) : volume (projection θ '' S) ≤ μH[1] S := by
  rw [← hausdorffMeasure_real]
  simpa using (plip θ).hausdorffMeasure_image_le (d := 1) zero_le_one S

lemma angle_change {θ φ : ℝ} {x y : ℂ} (h : projection φ y = projection φ x) :
    dist (projection θ y) (projection θ x) ≤ 2 * dist θ φ * dist y x := by
  rw [Real.dist_eq, psub, dist_eq_norm y x, Real.dist_eq]
  have hz : projection φ (y - x) = 0 := by rw [← psub, h, sub_self]
  let z := y - x
  rw [← sub_zero (projection θ (y-x)), ← hz]
  change |projection θ z - projection φ z| ≤ 2 * |θ - φ| * ‖z‖
  rw [show projection θ z - projection φ z =
    z.re * (Real.cos θ - Real.cos φ) + z.im * (Real.sin θ - Real.sin φ) by
      unfold projection; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  have h₁ := mul_le_mul (Complex.abs_re_le_norm z) (Real.abs_cos_sub_cos_le θ φ)
    (abs_nonneg _) (norm_nonneg _)
  have h₂ := mul_le_mul (Complex.abs_im_le_norm z) (Real.abs_sin_sub_sin_le θ φ)
    (abs_nonneg _) (norm_nonneg _)
  linarith

lemma small_angle (u : ℝ) : |Real.arctan u| ≤ |u| := by
  have aux (v : ℝ) (hv : 0 ≤ v) : Real.arctan v ≤ v := by
    simpa using Real.le_tan (Real.arctan_nonneg.mpr hv) (Real.arctan_lt_pi_div_two v)
  rcases le_total 0 u with hu|hu
  · rw [abs_of_nonneg hu, abs_of_nonneg (Real.arctan_nonneg.mpr hu)]
    exact aux _ hu
  · rw [abs_of_nonpos hu, abs_of_nonpos (Real.arctan_le_zero.mpr hu), ← Real.arctan_neg]
    exact aux _ (neg_nonneg.mpr hu)

lemma near_zero {θ s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/4) {x y : ℂ}
    (h : dist (projection θ y) (projection θ x) < s * dist y x) :
    ∃ φ, dist φ θ ≤ 4*s ∧ projection φ y = projection φ x := by
  rw [Real.dist_eq, psub, dist_eq_norm y x] at h
  let z := y-x
  let a := projection θ z
  let b := z.im * Real.cos θ - z.re * Real.sin θ
  change |a| < s * ‖z‖ at h
  have hab : a^2+b^2 = ‖z‖^2 := rot θ z
  have ha : |a| < ‖z‖ / 2 := by nlinarith [norm_nonneg z]
  have hb : ‖z‖ / 2 < |b| := by
    nlinarith [sq_abs a, sq_abs b, abs_nonneg b, abs_nonneg a, norm_nonneg z]
  have hbp : 0 < |b| := by linarith [norm_nonneg z]
  refine ⟨θ - Real.arctan (a/b), ?_, ?_⟩
  · rw [Real.dist_eq, sub_right_comm, sub_self, zero_sub, abs_neg]
    apply (small_angle _).trans
    rw [abs_div, div_le_iff₀ hbp]
    nlinarith
  · rw [← sub_eq_zero, psub]
    change projection (θ - Real.arctan (a/b)) z = 0
    have eq (v : ℝ) : projection (θ-v) z = a * Real.cos v - b * Real.sin v := by
      unfold a b projection
      rw [Real.cos_sub, Real.sin_sub]
      ring
    rw [eq, Real.cos_arctan, Real.sin_arctan]
    have hn := abs_pos.mp hbp
    rw [← mul_div_assoc, ← mul_div_assoc, mul_div_cancel₀ _ hn, mul_one, sub_self]

def strip (x : ℂ) (θ w : ℝ) := {y : ℂ | dist (projection θ y) (projection θ x) < w}
def cone (x : ℂ) (θ s r : ℝ) := {y : ℂ | dist y x < r ∧ dist (projection θ y) (projection θ x) < s * dist y x}

variable {K : Set ℂ} {μ : Measure ℂ} [IsFiniteMeasure μ]

def Thin (μ : Measure ℂ) (D : ℝ) (x : ℂ) (θ s : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r ≤ D → μ.real (cone x θ s r) ≤ s*r/1000

def Good (K : Set ℂ) (μ : Measure ℂ) (D M : ℝ) (x : ℂ) (θ : ℝ) : Prop :=
  (∀ w : ℝ, 0 < w → μ.real (strip x θ w) ≤ M * w) ∧
  ∀ y ∈ K, 0 < dist y x → dist y x ≤ D → projection θ y ≠ projection θ x

/-- Compact approximation also works for open sections varying in a parameter. -/
lemma real_le_of_compact {U : Set ℂ} (hu : MeasurableSet U) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ F ⊆ U, IsCompact F → μ.real F ≤ c) : μ.real U ≤ c := by
  by_contra! hn
  have hlt := (ENNReal.ofReal_lt_ofReal_iff (hc.trans_lt hn)).mpr hn
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ U)] at hlt
  obtain ⟨F, hf, hfc, hfm⟩ := hu.exists_lt_isCompact_of_ne_top (measure_ne_top μ U) hlt
  have h' := ENNReal.toReal_le_toReal (measure_ne_top μ F) (ENNReal.ofReal_ne_top (r := c))
  rw [ENNReal.toReal_ofReal hc] at h'
  exact hfm.not_ge (h'.mp (h F hf hfc))

lemma closed_section (U : (ℂ × ℝ) → Set ℂ)
    (hu : IsOpen {p : (ℂ × ℝ) × ℂ | p.2 ∈ U p.1}) {c : ℝ} (hc : 0 ≤ c) :
    IsClosed {p | μ.real (U p) ≤ c} := by
  apply isClosed_iff_frequently.mpr
  intro p hp
  have ho : IsOpen (U p) := hu.preimage (continuous_const.prodMk continuous_id)
  apply real_le_of_compact ho.measurableSet hc
  intro F hF hFc
  obtain ⟨A,B,hA,_,ha,hb,hab⟩ := generalized_tube_lemma
    (isCompact_singleton (x := p)) hFc hu (by
      rintro ⟨q,y⟩ ⟨he,hy⟩
      change q = p at he
      subst q
      exact hF hy)
  obtain ⟨q,hq,hqA⟩ := (hp.and_eventually (hA.mem_nhds (ha (mem_singleton p)))).exists
  exact (measureReal_mono (show F ⊆ U q from fun y hy => hab (show (q,y) ∈ A ×ˢ B from
    ⟨hqA,hb hy⟩))).trans hq

lemma closed_thin (μ : Measure ℂ) [IsFiniteMeasure μ] (D s : ℝ) (hs : 0 < s) :
    IsClosed {p : ℂ × ℝ | Thin μ D p.1 p.2 s} := by
  simp only [Thin, ofPred_forall]
  refine isClosed_iInter fun r => isClosed_iInter fun hr => isClosed_iInter fun _ => ?_
  apply closed_section (μ := μ) (fun p => cone p.1 p.2 s r) _ (by positivity)
  simp only [cone, ofPred_and]
  exact (isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_lt (by unfold projection; fun_prop) (by fun_prop))

lemma measurable_good (hK : IsCompact K) (μ : Measure ℂ) [IsFiniteMeasure μ]
    (D M : ℝ) (hM : 0 < M) :
    MeasurableSet {p : ℂ × ℝ | Good K μ D M p.1 p.2} := by
  have := isCompact_iff_compactSpace.mp hK
  have hi (n : ℕ) : IsClosed {p : ℂ × ℝ | ∃ y ∈ K, step n ≤ dist y p.1 ∧
      dist y p.1 ≤ D ∧ projection p.2 y = projection p.2 p.1} := by
    let S := {q : (ℂ × ℝ) × K | step n ≤ dist q.2.val q.1.1 ∧
      dist q.2.val q.1.1 ≤ D ∧ projection q.1.2 q.2.val = projection q.1.2 q.1.1}
    have hS : IsClosed S := by
      simp only [S, ofPred_and]
      exact (isClosed_le continuous_const (by fun_prop)).inter
        ((isClosed_le (by fun_prop) continuous_const).inter
          (isClosed_eq (by unfold projection; fun_prop) (by unfold projection; fun_prop)))
    convert isClosedMap_fst_of_compactSpace S hS using 1
    ext p
    constructor
    · rintro ⟨y,hy,h⟩
      exact ⟨(p,⟨y,hy⟩),h,rfl⟩
    · rintro ⟨⟨q,y⟩,h,rfl⟩
      exact ⟨y,y.property,h⟩
  simp only [Good, ofPred_and]
  apply MeasurableSet.inter
  · simp only [ofPred_forall]
    apply IsClosed.measurableSet
    refine isClosed_iInter fun w => isClosed_iInter fun hw => ?_
    apply closed_section (μ := μ) (fun p => strip p.1 p.2 w) _ (by positivity)
    change IsOpen {q : (ℂ × ℝ) × ℂ | dist (projection q.1.2 q.2) (projection q.1.2 q.1.1) < w}
    apply isOpen_lt _ continuous_const
    unfold projection
    fun_prop
  · convert (MeasurableSet.iUnion fun n => (hi n).measurableSet).compl using 1
    ext p
    simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion]
    constructor
    · rintro h ⟨n,y,hy,hd,hD,e⟩
      exact h y hy ((step_pos n).trans_le hd) hD e
    · intro h y hy hd hD e
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt hd
      exact h ⟨n,y,hy,hn.le,hD,e⟩

/-- A form of the density theorem that does not assume the set is measurable. -/
lemma density (S : Set ℝ) (ε : ℝ) (he : 0 < ε) :
    ∀ᵐ t ∂volume.restrict S, ∀ᶠ r : ℝ in 𝓝[>] 0,
      (2-ε)*r < volume.real (S ∩ closedBall t r) := by
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div volume S] with t ht
  have h := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht
  rw [ENNReal.toReal_one] at h
  filter_upwards [h.eventually (Ioi_mem_nhds (show (2-ε)/2 < 1 by linarith)),
    self_mem_nhdsWithin] with r hr hrp
  change 0 < r at hrp
  change (2-ε)/2 < (_ / _ : ℝ≥0∞).toReal at hr
  rw [ENNReal.toReal_div] at hr
  change (2-ε)/2 < volume.real (S ∩ closedBall t r) / volume.real (closedBall t r) at hr
  rw [Real.volume_real_closedBall hrp.le, lt_div_iff₀ (by positivity)] at hr
  linarith

lemma cone_open (x : ℂ) (θ s r : ℝ) : IsOpen (cone x θ s r) := by
  simp only [cone, ofPred_and]
  exact (isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_lt (by unfold projection; fun_prop) (by fun_prop))

/- Cover angular gaps by Whitney balls. Enlarging each ball gives a strip
at a good direction, and the original disjoint balls pay for the strips. -/
set_option maxHeartbeats 800000 in
lemma angular (hK : IsCompact K) (hμ : μ = (μH[1]).restrict K)
    {x : ℂ} {D M θ s : ℝ} (hM : 0 < M) (hs : 0 < s) (hs' : s ≤ 1/4)
    {F : Set ℝ} (hc : IsCompact F) (ht : θ ∈ F)
    (hg : ∀ φ ∈ F, Good K μ D M x φ)
    (hl : volume.real (closedBall θ (8*s) \ F) ≤ s/(10000*M)) :
    Thin μ D x θ s := by
  intro r hr hD
  let A := closedBall θ (4*s) \ F
  let ρ := fun a => infDist a F
  choose f hf he using fun a => hc.exists_infDist_eq_dist ⟨θ,ht⟩ a
  have hp (a : ℝ) (ha : a ∈ A) : 0 < ρ a := by
    change 0 < infDist a F
    rw [he a]
    exact dist_pos.mpr (fun e => ha.2 (e ▸ hf a))
  have hu (a : ℝ) (ha : a ∈ A) : ρ a ≤ 4*s :=
    (infDist_le_dist_of_mem ht).trans ha.1
  obtain ⟨U,hU,hd,hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    A id ρ (4*s) hu 4 (by norm_num)
  let B := fun a => strip x (f a) (10 * ρ a * r)
  have cover : cone x θ s r ∩ K ⊆ ⋃ a ∈ U, B a := by
    rintro y ⟨⟨hy,hy'⟩,hyK⟩
    have dy : 0 < dist y x := pos_of_mul_pos_right
      ((dist_nonneg (x := projection θ y) (y := projection θ x)).trans_lt hy') hs.le
    obtain ⟨φ,hφ,hφ'⟩ := near_zero hs hs' hy'
    have ha : φ ∈ A := ⟨hφ, fun h => (hg φ h).2 y hyK dy (hy.le.trans hD) hφ'⟩
    obtain ⟨a,haU,haφ⟩ := hcov φ ha
    have hdist : dist φ a < 4 * ρ a := haφ (mem_ball_self (hp φ ha))
    have hfa : dist (f a) φ < 5 * ρ a := by
      have e : ρ a = dist a (f a) := he a
      linarith [dist_triangle φ a (f a), dist_comm φ (f a)]
    refine mem_iUnion₂.mpr ⟨a,haU,?_⟩
    change dist (projection (f a) y) (projection (f a) x) < 10 * ρ a * r
    apply (angle_change hφ').trans_lt
    exact (mul_lt_mul_of_pos_right (by linarith : 2 * dist (f a) φ < 10 * ρ a) dy).trans
      (mul_lt_mul_of_pos_left hy (mul_pos (by norm_num) (hp a (hU haU))))
  have same : μ.real (cone x θ s r) = μ.real (cone x θ s r ∩ K) := by
    rw [hμ, measureReal_restrict_apply (cone_open x θ s r).measurableSet,
      measureReal_restrict_apply ((cone_open x θ s r).measurableSet.inter hK.measurableSet),
      inter_assoc, inter_self]
  rw [same]
  apply real_le_of_compact ((cone_open x θ s r).measurableSet.inter hK.measurableSet) (by positivity)
  intro L hL hLc
  have hop (a : ℝ) (_ : a ∈ U) : IsOpen (B a) :=
    isOpen_lt ((plip _).continuous.dist continuous_const) continuous_const
  obtain ⟨V,hV,hVf,hVc⟩ := hLc.elim_finite_subcover_image hop (hL.trans cover)
  let J := hVf.toFinset
  have je : (J : Set ℝ) = V := hVf.coe_toFinset
  have jU : (J : Set ℝ) ⊆ U := je ▸ hV
  have jp (a) (ha : a ∈ J) : 0 < ρ a := hp a (hU (jU ha))
  have bound : ∑ a ∈ J, 2 * ρ a ≤ s/(10000*M) := by
    have sub : (⋃ a ∈ J, ball a (ρ a)) ⊆ closedBall θ (8*s) \ F := by
      intro b hb
      obtain ⟨a,ha,hb⟩ := mem_iUnion₂.mp hb
      have ba := mem_ball.mp hb
      have ha' := hU (jU ha)
      refine ⟨mem_closedBall.mpr ?_, fun h => ba.not_ge ((infDist_le_dist_of_mem h).trans_eq (dist_comm a b))⟩
      linarith [dist_triangle b a θ, mem_closedBall.mp ha'.1, hu a ha']
    apply le_trans _ ((measureReal_mono sub (measure_ne_top_of_subset sdiff_subset
      (measure_closedBall_lt_top.ne))).trans hl)
    change U.PairwiseDisjoint (fun a => ball a (ρ a)) at hd
    rw [measureReal_biUnion_finset (μ := volume) (hd.subset jU) (fun _ _ => measurableSet_ball)
      (fun _ _ => measure_ball_lt_top.ne)]
    exact le_of_eq (Finset.sum_congr rfl fun a ha => (Real.volume_real_ball (jp a ha).le).symm)
  have hLc' : L ⊆ ⋃ a ∈ J, B a := by
    change L ⊆ ⋃ a ∈ (J : Set ℝ), B a
    rwa [je]
  calc
    μ.real L ≤ ∑ a ∈ J, μ.real (B a) :=
      (measureReal_mono (μ := μ) hLc' (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le J B)
    _ ≤ ∑ a ∈ J, (5*M*r) * (2 * ρ a) := by
      refine Finset.sum_le_sum fun a ha => ?_
      have hpa := jp a ha
      apply ((hg (f a) (hf a)).1 (10 * ρ a * r) (by positivity)).trans
      exact le_of_eq (by ring)
    _ ≤ s*r/1000 := by
      rw [← Finset.mul_sum]
      apply (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ 5*M*r)).trans
      field_simp
      norm_num

def Small (μ : Measure ℂ) (D : ℝ) (x : ℂ) (θ : ℝ) : Prop :=
  ∃ n : ℕ, ∀ m ≥ n, Thin μ D x θ (step m)

lemma measurable_small (μ : Measure ℂ) [IsFiniteMeasure μ] (D : ℝ) :
    MeasurableSet {p : ℂ × ℝ | Small μ D p.1 p.2} := by
  simp only [Small, ofPred_exists, ofPred_forall]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun m =>
    MeasurableSet.iInter fun _ => (closed_thin μ D _ (step_pos m)).measurableSet

/- A compact family of exceptional angles of positive measure would have a
density point. There the preceding gap estimate makes every small cone thin. -/
lemma no_compact_bad (hK : IsCompact K) (hμ : μ = (μH[1]).restrict K)
    (D M : ℝ) (hM : 0 < M) (x : ℂ) {F : Set ℝ} (hFc : IsCompact F) (hFp : 0 < volume F)
    (hf : ∀ θ ∈ F, Good K μ D M x θ ∧ ¬ Small μ D x θ) : False := by
  have : (ae (volume.restrict F)).NeBot := ae_neBot.mpr
    (by simpa [Measure.restrict_eq_zero] using hFp.ne')
  obtain ⟨θ,ht,hd⟩ := ((ae_restrict_mem hFc.measurableSet).and
    (density F (1 / (80000*M)) (by positivity))).exists
  apply (hf θ ht).2
  change ∃ n : ℕ, ∀ m ≥ n, Thin μ D x θ (step m)
  refine eventually_atTop.1 (show ∀ᶠ n in atTop, Thin μ D x θ (step n) from ?_)
  have htend : Tendsto (fun n => 8 * step n) atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa using (tendsto_nhdsWithin_iff.mp step_lim).1.const_mul 8,
      Eventually.of_forall fun n => mul_pos (by norm_num) (step_pos n)⟩
  filter_upwards [htend.eventually hd,
    (tendsto_nhdsWithin_iff.mp step_lim).1.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/4))]
    with n hden hsn
  refine angular hK hμ hM (step_pos n) (le_of_lt hsn) hFc ht (fun φ h => (hf φ h).1) ?_
  have hs := step_pos n
  have eq : closedBall θ (8 * step n) \ F =
      closedBall θ (8 * step n) \ (F ∩ closedBall θ (8 * step n)) := by
    ext a
    simp only [Set.mem_sdiff, mem_inter_iff]
    tauto
  rw [eq, measureReal_sdiff inter_subset_right
    (hFc.measurableSet.inter measurableSet_closedBall) measure_closedBall_lt_top.ne, Real.volume_real_closedBall (by positivity)]
  change (2 - 1/(80000*M)) * (8*step n) <
    volume.real (F ∩ closedBall θ (8*step n)) at hden
  have heq : (1/(80000*M)) * (8*step n) = step n / (10000*M) := by field_simp; ring
  linarith

lemma swap_null (μ : Measure ℂ) [IsFiniteMeasure μ] (B : Set (ℂ × ℝ))
    (hb : MeasurableSet B)
    (h : ∀ x : ℂ, ∀ F : Set ℝ, IsCompact F → 0 < volume F → (∀ θ ∈ F, (x,θ) ∈ B) → False) :
    ∀ᵐ θ : ℝ, ∀ᵐ x ∂μ, (x,θ) ∉ B := by
  refine (Measure.ae_ae_comm (μ := μ) (ν := volume)
    (p := fun x θ => (x,θ) ∉ B) hb.compl).mp ?_
  refine Eventually.of_forall fun x => ?_
  rw [ae_iff]
  simp only [not_not]
  by_contra hn
  have hh : MeasurableSet {θ : ℝ | (x,θ) ∈ B} :=
    hb.preimage (measurable_const.prodMk measurable_id)
  obtain ⟨F,hF,hFc,hFp⟩ := hh.exists_lt_isCompact (pos_iff_ne_zero.mpr hn)
  exact h x F hFc hFp hF

lemma ae_small (hK : IsCompact K) (hμ : μ = (μH[1]).restrict K)
    (D M : ℝ) (hM : 0 < M) :
    ∀ᵐ θ : ℝ, ∀ᵐ x ∂μ, Good K μ D M x θ → Small μ D x θ := by
  let B := {p : ℂ × ℝ | Good K μ D M p.1 p.2} \ {p | Small μ D p.1 p.2}
  have hb : MeasurableSet B := (measurable_good hK μ D M hM).inter (measurable_small μ D).compl
  have ha := swap_null μ B hb (fun x F hc hf hx => no_compact_bad hK hμ D M hM x hc hf hx)
  filter_upwards [ha] with θ hθ
  filter_upwards [hθ] with x hx
  exact fun hg => Classical.byContradiction fun hn => hx ⟨hg,hn⟩

def Pure (K : Set ℂ) : Prop :=
  ∀ (C : ℝ≥0) (γ : ℝ → ℂ), LipschitzWith C γ → μH[1] (K ∩ γ '' Icc 0 1) = 0

lemma curve_null (hp : Pure K) {C : ℝ≥0} {g : ℝ → ℂ} (hg : LipschitzWith C g) :
    μH[1] (K ∩ range g) = 0 := by
  have h (z : ℤ) : μH[1] (K ∩ (fun u : ℝ => g (u + z)) '' Icc 0 1) = 0 := by
    apply hp C
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa using hg.dist_le_mul (x + z) (y + z)
  refine measure_mono_null ?_ (measure_iUnion_null h)
  rintro _ ⟨hk,t,rfl⟩
  exact mem_iUnion.mpr ⟨⌊t⌋,hk,Int.fract t,⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    by simp only [Int.fract, sub_add_cancel]⟩

/-- A set missing a fixed cone lies on a Lipschitz curve. Extend the two
real coordinates of the inverse projection separately. -/
lemma graph_null (hp : Pure K) {S : Set ℂ} (hS : S ⊆ K) (θ : ℝ) {c : ℝ} (hc : 0 < c)
    (h : ∀ x ∈ S, ∀ y ∈ S, c * dist y x ≤ dist (projection θ y) (projection θ x)) :
    volume (projection θ '' S) = 0 := by
  let f := Function.invFunOn (projection θ) S
  let C : ℝ≥0 := ⟨c⁻¹, by positivity⟩
  have hleft : LeftInvOn f (projection θ) S := by
    apply InjOn.leftInvOn_invFunOn
    intro x hx y hy e
    have he := h y hy x hx
    rw [e, dist_self] at he
    exact dist_le_zero.mp (nonpos_of_mul_nonpos_right he hc)
  have aux (x : ℝ) (hx : x ∈ projection θ '' S) (y : ℝ) (hy : y ∈ projection θ '' S) :
      ‖f x - f y‖ ≤ (C : ℝ) * dist x y := by
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨b,hb,rfl⟩ := hy
    rw [hleft ha,hleft hb,← dist_eq_norm]
    exact (le_inv_mul_iff₀ hc).mpr (h b hb a ha)
  have hr : LipschitzOnWith C (fun t => (f t).re) (projection θ '' S) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (aux x hx y hy)
  have hi : LipschitzOnWith C (fun t => (f t).im) (projection θ '' S) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (aux x hx y hy)
  obtain ⟨a,ha,ea⟩ := hr.extend_real
  obtain ⟨b,hb,eb⟩ := hi.extend_real
  let g := fun t => (⟨a t, b t⟩ : ℂ)
  have hg : LipschitzWith (C+C) g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, NNReal.coe_add, add_mul]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simpa only [g, Complex.sub_re, Complex.sub_im, Real.dist_eq] using
      add_le_add (ha.dist_le_mul x y) (hb.dist_le_mul x y)
  have sub : S ⊆ K ∩ range g := by
    intro z hz
    have hz' : projection θ z ∈ projection θ '' S := mem_image_of_mem _ hz
    refine ⟨hS hz,projection θ z,?_⟩
    change (⟨a (projection θ z), b (projection θ z)⟩ : ℂ) = z
    rw [← ea hz',← eb hz']
    exact hleft hz
  exact nonpos_iff_eq_zero.mp ((proj_le θ S).trans
    (measure_mono_null sub (curve_null hp hg)).le)

lemma compare_projection (hK : IsCompact K) (hμ : μ = (μH[1]).restrict K)
    (θ : ℝ) {S U : Set ℂ} (hs : S ⊆ K) (hu : S ⊆ U) :
    volume.real (projection θ '' S) ≤ μ.real U := by
  have h : volume (projection θ '' S) ≤ μ U := by
    rw [hμ, Measure.restrict_apply' hK.measurableSet]
    exact (proj_le θ _).trans (measure_mono (subset_inter hu hs))
  exact ENNReal.toReal_mono (measure_ne_top _ _) h

/-- A near-vertical pair of almost maximal separation covers the slice
through its first endpoint by two short cones. -/
lemma pair_cover {θ s : ℝ} (hs : 0 < s) {x y z : ℂ}
    (hp : 0 < dist y x) (hy : dist (projection θ y) (projection θ x) < s/16 * dist y x)
    (hz : dist (projection θ z) (projection θ x) ≤ s * dist y x / 16)
    (hm : dist (projection θ z) (projection θ x) < s/16 * dist z x → dist z x ≤ 2 * dist y x) :
    z ∈ cone x θ s (4 * dist y x) ∪ cone y θ s (4 * dist y x) := by
  by_cases h : dist y x / 2 ≤ dist z x
  · left
    constructor
    · by_contra! hc
      have h' := hm (by nlinarith)
      linarith
    · nlinarith
  · right
    constructor
    · linarith [dist_triangle z x y, dist_comm x y]
    · have hyz : dist y x / 2 ≤ dist z y := by
        linarith [dist_triangle y z x, dist_comm z y]
      have ht := dist_triangle (projection θ z) (projection θ x) (projection θ y)
      rw [dist_comm (projection θ x) (projection θ y)] at ht
      nlinarith

lemma far_pair {S : Set ℂ} {x : ℂ} {θ s D : ℝ}
    (hb : ∀ z ∈ S, dist z x ≤ D)
    (hex : ∃ y ∈ S, dist (projection θ y) (projection θ x) < s/16 * dist y x) :
    ∃ y ∈ S, 0 < dist y x ∧ dist (projection θ y) (projection θ x) < s/16 * dist y x ∧
      ∀ z ∈ S, dist (projection θ z) (projection θ x) < s/16 * dist z x → dist z x ≤ 2 * dist y x := by
  let A := {z ∈ S | dist (projection θ z) (projection θ x) < s/16 * dist z x}
  let R := (fun z => dist z x) '' A
  have hR : BddAbove R := ⟨D, by rintro _ ⟨z,hz,rfl⟩; exact hb z hz.1⟩
  obtain ⟨a,ha,h⟩ := hex
  have ha' : dist a x ∈ R := ⟨a,⟨ha,h⟩,rfl⟩
  have hx : 0 < dist a x := dist_pos.mpr (by rintro rfl; simp at h)
  have hpos := hx.trans_le (le_csSup hR ha')
  obtain ⟨_,⟨y,hy,rfl⟩,hmax⟩ := exists_lt_of_lt_csSup
    (show R.Nonempty from ⟨_,ha'⟩) (show sSup R / 2 < sSup R by linarith)
  refine ⟨y,hy.1,by linarith,hy.2,fun z hz he => ?_⟩
  exact (le_csSup hR (show dist z x ∈ R from ⟨z,⟨hz,he⟩,rfl⟩)).trans (by linarith)

lemma density_full {S : Set ℝ} (hs : MeasurableSet S) :
    ∀ᵐ t : ℝ, t ∈ S → ∀ᶠ r : ℝ in 𝓝[>] 0, r < volume.real (S ∩ closedBall t r) := by
  apply (ae_restrict_iff' hs).mp
  simpa only [show (2:ℝ)-1 = 1 by norm_num, one_mul] using density S 1 zero_lt_one

lemma piece_null (hK : IsCompact K) (hμ : μ = (μH[1]).restrict K)
    (hp : Pure K) {S : Set ℂ} (hc : IsCompact S) (hk : S ⊆ K)
    (θ D : ℝ) (hD : 0 < D) (hb : ∀ x ∈ S, ∀ y ∈ S, dist y x ≤ D / 4)
    (n : ℕ) (hth : ∀ x ∈ S, ∀ m ≥ n, Thin μ D x θ (step m)) :
    volume (projection θ '' S) = 0 := by
  let E := fun m => {x ∈ S | ∀ y ∈ S, step m/16 * dist y x ≤ dist (projection θ y) (projection θ x)}
  have hn (m) : volume (projection θ '' E m) = 0 :=
    graph_null hp (fun _ hx => hk hx.1) θ (div_pos (step_pos m) (by norm_num))
      (fun _ hx _ hy => hx.2 _ hy.1)
  have hae : ∀ᵐ t : ℝ, t ∉ projection θ '' S := by
    have he : ∀ᵐ t : ℝ, t ∉ ⋃ m, projection θ '' E m := by
      rw [ae_iff]
      simpa only [not_not, ofPred_mem_eq] using measure_iUnion_null hn
    filter_upwards [he,density_full (hc.image (plip θ).continuous).measurableSet] with t ht hden
    intro h
    obtain ⟨δ,hδ,hδ'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hden h)
    change 0 < δ at hδ
    obtain ⟨x,hx,rfl⟩ := h
    obtain ⟨m,hm,hs⟩ := ((eventually_ge_atTop n).and
      ((tendsto_nhdsWithin_iff.mp step_lim).1.eventually
        (Iio_mem_nhds (div_pos hδ hD)))).exists
    change step m < δ / D at hs
    have hz : ∃ y ∈ S, dist (projection θ y) (projection θ x) < step m/16 * dist y x := by
      by_contra! hh
      exact ht (mem_iUnion.mpr ⟨m,x,⟨hx,hh⟩,rfl⟩)
    obtain ⟨y,hy,hp',hy',hmax⟩ := far_pair (hb x hx) hz
    let r := step m * dist y x / 16
    have hsm := step_pos m
    have hr : r ∈ Ioo 0 δ := by
      unfold r
      exact ⟨by positivity, by nlinarith [hb x hx y hy,(lt_div_iff₀ hD).mp hs]⟩
    have lower : r < volume.real ((projection θ '' S) ∩ closedBall (projection θ x) r) := hδ' hr
    rw [← image_inter_preimage] at lower
    let R := 4 * dist y x
    have hr0 : 0 < R := by unfold R; positivity
    have hrD : R ≤ D := by unfold R; linarith [hb x hx y hy]
    have sub : S ∩ projection θ ⁻¹' closedBall (projection θ x) r ⊆
        cone x θ (step m) R ∪ cone y θ (step m) R :=
      fun z hz => pair_cover hsm hp' hy' (mem_closedBall.mp hz.2) (hmax z hz.1)
    have hu := lower.trans_le (compare_projection hK hμ θ (inter_subset_left.trans hk) sub)
    have hlt := hu.trans_le (measureReal_union_le _ _)
    have hx1 := hth x hx m hm R hr0 hrD
    have hy1 := hth y hy m hm R hr0 hrD
    unfold r R at hlt
    unfold R at hx1 hy1
    nlinarith
  simpa only [ae_iff, not_not, ofPred_mem_eq] using hae

/-- Split the points into compact pieces with a common aperture threshold
and diameter at most one fourth of the radius allowed in the estimate. -/
lemma small_null (hK : IsCompact K) (hμ : μ = (μH[1]).restrict K)
    (hp : Pure K) (θ D : ℝ) (hD : 0 < D) :
    volume (projection θ '' {x ∈ K | Small μ D x θ}) = 0 := by
  obtain ⟨u,hu⟩ := TopologicalSpace.exists_dense_seq ℂ
  let S := fun i n : ℕ => K ∩ closedBall (u i) (D/8) ∩
    {x | ∀ m ≥ n, Thin μ D x θ (step m)}
  have hs (i n) : volume (projection θ '' S i n) = 0 := by
    have hc : IsClosed {x | ∀ m ≥ n, Thin μ D x θ (step m)} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun m => isClosed_iInter fun _ =>
        (closed_thin μ D _ (step_pos m)).preimage (continuous_id.prodMk continuous_const)
    refine piece_null hK hμ hp ((hK.inter_right isClosed_closedBall).inter_right hc)
      (fun _ h => h.1.1) θ D hD ?_ n (fun _ h => h.2)
    intro x hx y hy
    linarith [mem_closedBall.mp hx.1.2,mem_closedBall.mp hy.1.2,dist_triangle_right y x (u i)]
  refine measure_mono_null ?_ (measure_iUnion_null fun i => measure_iUnion_null (hs i))
  rintro _ ⟨x,⟨hx,n,hn⟩,rfl⟩
  obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp hu x (D/8) (by positivity)
  exact mem_iUnion₂.mpr ⟨i,n,x,⟨⟨hx,mem_closedBall.mpr hi.le⟩,hn⟩,rfl⟩

def slab (θ t r : ℝ) := projection θ ⁻¹' closedBall t r

lemma slab_meas (θ t r : ℝ) : MeasurableSet (slab θ t r) :=
  (plip θ).continuous.measurable measurableSet_closedBall

/-- The derivative of the projected measure is finite almost everywhere.
Enlarge the constant for the widths away from zero. -/
lemma strips_bound (μ : Measure ℂ) [IsFiniteMeasure μ] (θ : ℝ) :
    ∀ᵐ t : ℝ, ∃ N : ℕ, ∀ r : ℝ, 0 < r → μ.real (slab θ t r) ≤ ((N:ℝ)+1)*r := by
  let ν := μ.map (projection θ)
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν volume, ν.rnDeriv_lt_top volume]
    with t ht hfin
  let c := (ν.rnDeriv volume t).toReal
  have hd := (ENNReal.tendsto_toReal hfin.ne).comp ht
  have he : ∀ᶠ r : ℝ in 𝓝[>] 0, μ.real (slab θ t r) ≤ (2*(c+1))*r := by
    filter_upwards [hd.eventually (Iio_mem_nhds (show c < c+1 by linarith)),
      self_mem_nhdsWithin] with r hr hpos
    change 0 < r at hpos
    change (ν (closedBall t r) / volume (closedBall t r)).toReal < c+1 at hr
    rw [ENNReal.toReal_div] at hr
    change ν.real (closedBall t r) / volume.real (closedBall t r) < c+1 at hr
    rw [Real.volume_real_closedBall hpos.le, div_lt_iff₀ (by positivity)] at hr
    have heq : ν.real (closedBall t r) = μ.real (slab θ t r) := by
      rw [measureReal_def, Measure.map_apply (plip θ).continuous.measurable measurableSet_closedBall]
      rfl
    rw [heq] at hr
    linarith
  obtain ⟨δ,hδ,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  change 0 < δ at hδ
  obtain ⟨N,hN⟩ := exists_nat_gt (max (2*(c+1)) (μ.real univ / δ))
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hN
  refine ⟨N, fun r hr => ?_⟩
  rcases lt_or_ge r δ with hl | hl
  · exact (show μ.real (slab θ t r) ≤ 2*(c+1)*r from h ⟨hr,hl⟩).trans
      (mul_le_mul_of_nonneg_right (by linarith) hr.le)
  · apply (measureReal_mono (μ := μ) (subset_univ _)).trans
    nlinarith [(div_lt_iff₀ hδ).mp hb, Nat.cast_nonneg (α := ℝ) N]

def LocalMass (μ : Measure ℂ) (θ t : ℝ) (x : ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ r : ℝ in 𝓝[>] 0, r < μ.real (slab θ t r ∩ ball x δ)

lemma local_mass (hK : IsCompact K) (hμ : μ = (μH[1]).restrict K) (θ : ℝ) :
    ∀ᵐ t : ℝ, ∀ x ∈ K, projection θ x = t → LocalMass μ θ t x := by
  obtain ⟨u,hu⟩ := TopologicalSpace.exists_dense_seq ℂ
  let S := fun i n => K ∩ closedBall (u i) (step n)
  have h (i n : ℕ) : MeasurableSet (projection θ '' S i n) :=
    ((hK.inter_right isClosed_closedBall).image (plip θ).continuous).measurableSet
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun n => density_full (h i n)]
    with t ht
  intro x hx he δ hδ
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0 < δ/2 by positivity)
  change step n < δ/2 at hn
  obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp hu x (step n) (step_pos n)
  have sub : S i n ⊆ ball x δ := by
    intro y hy
    exact mem_ball.mpr (by linarith [dist_triangle_right y x (u i), mem_closedBall.mp hy.2])
  filter_upwards [ht i n ⟨x,⟨hx,mem_closedBall.mpr hi.le⟩,he⟩] with r hr
  rw [← image_inter_preimage] at hr
  exact hr.trans_le (compare_projection hK hμ θ (fun _ hz => hz.1.1)
    (fun _ hz => ⟨hz.2,sub hz.1⟩))

/-- If the fibre accumulates at x, every ball about x contains arbitrarily
many disjoint contributions of size at least r for small strip widths r. -/
lemma isolated (μ : Measure ℂ) [IsFiniteMeasure μ] (θ t : ℝ) (N : ℕ)
    (hb : ∀ r : ℝ, 0 < r → μ.real (slab θ t r) ≤ ((N:ℝ)+1)*r)
    (hl : ∀ x ∈ K, projection θ x = t → LocalMass μ θ t x) (x : ℂ) :
    ∃ n, ∀ y ∈ K, 0 < dist y x → dist y x ≤ step n → projection θ y ≠ t := by
  by_contra! h
  have many (m : ℕ) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ r : ℝ in 𝓝[>] 0, (m:ℝ)*r ≤ μ.real (slab θ t r ∩ ball x δ) := by
    induction m generalizing δ with
    | zero => exact Eventually.of_forall fun r => by simp [measureReal_nonneg]
    | succ m ih =>
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0 < δ/2 by positivity)
      change step n < δ/2 at hn
      obtain ⟨y,hy,hd,hD,he⟩ := h n
      let d := dist y x / 3
      have hd' : 0 < d := by unfold d; positivity
      filter_upwards [ih d hd',hl y hy he d hd'] with r hr hr'
      let A := slab θ t r ∩ ball x d
      let B := slab θ t r ∩ ball y d
      have dis : Disjoint A B := by
        rw [Set.disjoint_left]
        intro z hz hz'
        have h₁ : dist z x < dist y x / 3 := hz.2
        have h₂ : dist z y < dist y x / 3 := hz'.2
        linarith [dist_triangle_left y x z]
      have sub : A ∪ B ⊆ slab θ t r ∩ ball x δ := by
        rintro z (hz|hz)
        · exact ⟨hz.1, mem_ball.mpr (by
            have h₁ : dist z x < dist y x / 3 := hz.2
            linarith)⟩
        · exact ⟨hz.1, mem_ball.mpr (by
            have h₁ : dist z y < dist y x / 3 := hz.2
            linarith [dist_triangle z y x])⟩
      apply le_trans _ (measureReal_mono (μ := μ) sub (measure_ne_top _ _))
      rw [measureReal_union dis ((slab_meas θ t r).inter measurableSet_ball)
        (measure_ne_top _ _) (measure_ne_top _ _), Nat.cast_succ, add_mul, one_mul]
      exact add_le_add hr hr'.le
  obtain ⟨r,hr,hp⟩ := ((many (N+2) 1 zero_lt_one).and self_mem_nhdsWithin).exists
  change 0 < r at hp
  have hle := (hr.trans (measureReal_mono inter_subset_left (measure_ne_top _ _))).trans (hb r hp)
  push_cast at hle
  linarith

lemma good_values (hK : IsCompact K) (hμ : μ = (μH[1]).restrict K) (θ : ℝ) :
    ∀ᵐ t : ℝ, ∀ x ∈ K, projection θ x = t →
      ∃ n N : ℕ, Good K μ (step n) ((N:ℝ)+1) x θ := by
  filter_upwards [strips_bound μ θ, local_mass hK hμ θ] with t ht hl
  obtain ⟨N,hN⟩ := ht
  intro x _ he
  obtain ⟨n,hn⟩ := isolated μ θ t N hN hl x
  refine ⟨n,N,?_,by rwa [he]⟩
  intro r hr
  refine le_trans (measureReal_mono (μ := μ) ?_ (measure_ne_top _ _)) (hN r hr)
  intro y hy
  change dist (projection θ y) (projection θ x) < r at hy
  rw [he] at hy
  exact mem_closedBall.mpr hy.le

lemma good_null (hK : IsCompact K) (hμ : μ = (μH[1]).restrict K) (hp : Pure K)
    (θ D M : ℝ) (hD : 0 < D) (ha : ∀ᵐ x ∂μ, Good K μ D M x θ → Small μ D x θ) :
    volume (projection θ '' {x ∈ K | Good K μ D M x θ}) = 0 := by
  let E := {x | ¬ (Good K μ D M x θ → Small μ D x θ)}
  have hn : μH[1] (E ∩ K) = 0 := by
    rw [← Measure.restrict_apply' hK.measurableSet, ← hμ]
    exact ae_iff.mp ha
  have he : volume (projection θ '' (E ∩ K)) = 0 := nonpos_iff_eq_zero.mp ((proj_le _ _).trans hn.le)
  refine measure_mono_null ?_ (measure_union_null he (small_null hK hμ hp θ D hD))
  rintro _ ⟨x,⟨hx,hg⟩,rfl⟩
  by_cases h : Small μ D x θ
  · exact Or.inr ⟨x,⟨hx,h⟩,rfl⟩
  · exact Or.inl ⟨x,⟨fun a => h (a hg),hx⟩,rfl⟩

lemma projections_null (hK : IsCompact K) (hμ : μ = (μH[1]).restrict K) (hp : Pure K) :
    ∀ᵐ θ : ℝ, volume (projection θ '' K) = 0 := by
  filter_upwards [ae_all_iff.mpr fun n : ℕ => ae_all_iff.mpr fun N : ℕ =>
    ae_small hK hμ (step n) ((N:ℝ)+1) (by positivity)] with θ hθ
  have hu := measure_iUnion_null fun n : ℕ => measure_iUnion_null fun N : ℕ =>
    good_null hK hμ hp θ (step n) ((N:ℝ)+1) (step_pos n) (hθ n N)
  have ht : ∀ᵐ t : ℝ, t ∉ projection θ '' K := by
    have havoid : ∀ᵐ t : ℝ, t ∉ ⋃ n : ℕ, ⋃ N : ℕ,
        projection θ '' {x ∈ K | Good K μ (step n) ((N:ℝ)+1) x θ} := by
      rw [ae_iff]
      simpa only [not_not, ofPred_mem_eq] using hu
    filter_upwards [good_values hK hμ θ, havoid] with t hg he
    rintro ⟨x,hx,hxt⟩
    obtain ⟨n,N,hg'⟩ := hg x hx hxt
    exact he (mem_iUnion₂.mpr ⟨n,N,x,⟨hx,hg'⟩,hxt⟩)
  simpa only [ae_iff, not_not, ofPred_mem_eq] using ht

end PlaneProjection

/-! ## From finite length to σ-finite length -/

namespace PlaneProjection

lemma Pure.mono {A K : Set ℂ} (hp : Pure K) (h : A ⊆ K) : Pure A :=
  fun C γ hγ => measure_mono_null (inter_subset_inter_left _ h) (hp C γ hγ)

/-- Compact subsets exhaust a Borel set of finite length up to a null remainder. -/
lemma compact_exhaustion {A : Set ℂ} (hA : MeasurableSet A) (hf : μH[1] A < ⊤) :
    ∃ F : ℕ → Set ℂ, (∀ m, F m ⊆ A) ∧ (∀ m, IsCompact (F m)) ∧
      μH[1] (A \ ⋃ m, F m) = 0 := by
  obtain ⟨ε, -, hε, hlim⟩ := exists_seq_strictAnti_tendsto' ENNReal.zero_lt_top
  choose F hsub hc hsmall using
    fun m => hA.exists_isCompact_sdiff_lt hf.ne (hε m).1.ne'
  refine ⟨F, hsub, hc, nonpos_iff_eq_zero.mp (ge_of_tendsto' hlim ?_)⟩
  intro m
  exact (measure_mono (sdiff_subset_sdiff_right (subset_iUnion F m))).trans (hsmall m).le

/-- The remainder projects to a null set in every direction. The compact pieces
have a common full-measure set of directions with null projections. -/
lemma finite_projections_null {A : Set ℂ} (hA : MeasurableSet A) (hf : μH[1] A < ⊤)
    (hp : Pure A) : ∀ᵐ θ : ℝ, volume (projection θ '' A) = 0 := by
  obtain ⟨F, hsub, hc, hrem⟩ := compact_exhaustion hA hf
  have ha (m : ℕ) : ∀ᵐ θ : ℝ, volume (projection θ '' F m) = 0 := by
    let μ := (μH[1]).restrict (F m)
    have hfin : μH[1] (F m) < ⊤ := lt_of_le_of_lt (measure_mono (hsub m)) hf
    have : IsFiniteMeasure μ := ⟨by simpa [μ] using hfin⟩
    exact projections_null (μ := μ) (hc m) rfl (hp.mono (hsub m))
  filter_upwards [ae_all_iff.mpr ha] with θ hθ
  refine measure_mono_null (image_mono (subset_sdiff_union A (⋃ m, F m))) ?_
  rw [image_union, image_iUnion]
  exact measure_union_null (nonpos_iff_eq_zero.mp ((proj_le θ _).trans hrem.le))
    (measure_iUnion_null hθ)

/-- The covering sets may be nonmeasurable. Intersect their measurable hulls
with the original set to retain pure unrectifiability. -/
theorem sigmaFinite_projections_null {K : Set ℂ} (hK : MeasurableSet K) (hp : Pure K)
    {S : ℕ → Set ℂ} (hcov : K ⊆ ⋃ n, S n) (hf : ∀ n, μH[1] (S n) < ⊤) :
    ∀ᵐ θ : ℝ, volume (projection θ '' K) = 0 := by
  let A (n : ℕ) := K ∩ toMeasurable μH[1] (S n)
  have hsub : K ⊆ ⋃ n, A n := by
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hcov hx)
    exact mem_iUnion.mpr ⟨n, hx, subset_toMeasurable _ _ hn⟩
  have ha (n : ℕ) : ∀ᵐ θ : ℝ, volume (projection θ '' A n) = 0 := by
    have hfin : μH[1] (A n) < ⊤ := by
      refine lt_of_le_of_lt (measure_mono inter_subset_right) ?_
      rw [measure_toMeasurable]
      exact hf n
    exact finite_projections_null (hK.inter (measurableSet_toMeasurable _ _)) hfin
      (hp.mono inter_subset_left)
  filter_upwards [ae_all_iff.mpr ha] with θ hθ
  refine measure_mono_null (image_mono hsub) ?_
  rw [image_iUnion]
  exact measure_iUnion_null hθ

end PlaneProjection

theorem OMA.solution :
    OMA.R_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0_R1_H2_R1.H1 := by
  rintro K hK hcap _ _ ⟨S, hcov, hf⟩
  have hp : PlaneProjection.Pure K := fun _ _ hγ => CurveCapacity.curve_null hK hcap hγ
  have ha := PlaneProjection.sigmaFinite_projections_null hK.measurableSet hp hcov hf
  unfold favardLength
  rw [lintegral_congr_ae (ae_restrict_of_ae ha), lintegral_zero]

end
