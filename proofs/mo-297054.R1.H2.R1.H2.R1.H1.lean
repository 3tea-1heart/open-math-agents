import OMAReductions.R_mo_297054_R1_H2_R1_H2_R1
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

-- Step mo-297054.R1.H2.R1.H2.R1.H1. Credit: @wanghaozong88.
-- For prior results on gaps in the Krzyż conjecture, see Instanes, Llinares
-- and Vukotić, https://arxiv.org/abs/2610.23817 , Theorem 2 and §4, and
-- Martín, Sawyer, Uriarte-Tuero and Vukotić, https://arxiv.org/abs/1311.7668 .
-- The exponential coefficient expansion already appears in the literature.
-- Here every active path leading to n has at most three steps. Its intermediate
-- vertices split into two orthogonal families. This realizes the quadratic
-- and cubic sums by two projections and a bilinear form. A pair of scalar
-- weights bounds its norm at every mass. The result allows nonconsecutive gaps.

def pair (q : ℕ → ℂ) (r : ℕ) : Prop :=
  ∃ k, 0 < k ∧ k < r ∧ q k ≠ 0 ∧ q (r-k) ≠ 0

theorem blocked {q : ℕ → ℂ} {n i j : ℕ}
    (hs : ∀ l : List ℕ, l.sum = n → (∀ k ∈ l, 0 < k ∧ q k ≠ 0) → l.length ≤ 3) (hi : pair q i)
    (hij : i < j) (hjn : j < n) (hr : q (n-j) ≠ 0 ∨ pair q (n-j)) : q (j-i) = 0 := by
  by_contra h
  obtain ⟨a,ha,hai,hqa,hqia⟩ := hi
  rcases hr with hr|⟨b,hb,hbn,hqb,hqnb⟩
  · have := hs [a,i-a,j-i,n-j] (by simp; omega) (by simp [*])
    simp at this
  · have := hs [a,i-a,j-i,b,n-j-b] (by simp; omega) (by simp [*])
    simp at this

open Finset in
open scoped ComplexInnerProductSpace in
theorem OMA.solution : OMA.R_mo_297054_R1_H2_R1_H2_R1.H1 := by
  classical
  intro n m _ _ w u hw hu t q hmass _ hs
  have ht : 0 < t := by
    have : 0 ≤ t := sum_nonneg fun i _ => hw i
    exact pos_of_mul_pos_left ((Real.exp_pos _).trans hmass) (pow_nonneg (by linarith) _)
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  obtain ⟨h, h0, hh⟩ : ∃ h : ℝ, 0 < h ∧ h^2 = 3 :=
    ⟨Real.sqrt 3, by positivity, Real.sq_sqrt (by norm_num)⟩
  let A := 1-t+t*h/3
  let B := 1-t-t*h/3
  obtain ⟨U,V,hU,hV,hUV,hsum,hsq⟩ : ∃ U V : ℝ, 0 ≤ U ∧ 0 ≤ V ∧ 1 ≤ U*V ∧
      t*(U+V) ≤ 2*Real.exp (t-1) ∧ t*(U*A^2+V*B^2) ≤ 2*Real.exp (t-1) := by
    by_cases h1 : t ≤ 3/2
    · refine ⟨1, 1, zero_le_one, zero_le_one, by norm_num, by linarith [Real.add_one_le_exp (t-1)], ?_⟩
      simp only [A, B]
      linear_combination 2*Real.add_one_le_exp (t-1) + 8/3*mul_nonneg (sq_nonneg t) (sub_nonneg.2 h1)
        + 2*t^3/9*hh
    by_cases h3 : 3 ≤ t
    · have hz : 0 ≤ t-3 := by linarith
      have he := Real.sum_le_exp_of_nonneg (show 0 ≤ t-1 by linarith) 8
      norm_num [sum_range_succ, Nat.factorial] at he
      have hm : 2*t*(1-t+t^2/3) ≤ Real.exp (t-1) := by
        nlinarith only [he, hz, mul_nonneg hz (sq_nonneg (t-4)), sq_nonneg (t-4), pow_nonneg hz 4,
          pow_nonneg hz 5, pow_nonneg hz 6, pow_nonneg hz 7]
      refine ⟨2+h, 2-h, by positivity, by nlinarith, by linear_combination hh,
        by nlinarith only [hm, mul_nonneg (sq_nonneg t) hz], ?_⟩
      simp only [A, B]
      linear_combination 2*hm + t*(4*t^2/9+4*(1-t)*t/3)*hh
    let r := (2*t-3)/((t-1)*h)
    have hpos : 0 < t-1 := by linarith
    have hr0 : 0 ≤ r := div_nonneg (by linarith) (by positivity)
    have hfrac : r*((t-1)*h) = 2*t-3 := div_mul_cancel₀ _ (by positivity)
    have hz : 0 ≤ t-3/2 := by linarith
    have hz' : 0 ≤ 3-t := by linarith
    have he := Real.sum_le_exp_of_nonneg (show 0 ≤ (t-1)+(t-1) by linarith) 6
    rw [Real.exp_add, ← sq] at he
    norm_num [sum_range_succ, Nat.factorial] at he
    have hmid : 3*t^2*(t-1)^2 ≤ Real.exp (t-1)^2 * (-t^2+6*t-6) := by
      linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ -t^2+6*t-6 by nlinarith),
        mul_nonneg (pow_nonneg hz 6) hz', mul_nonneg (pow_nonneg hz 5) hz',
        mul_nonneg (pow_nonneg hz 4) hz', pow_nonneg hz 4, pow_nonneg hz 3, pow_nonneg hz 2, hz]
    obtain ⟨c, hc0, hc⟩ : ∃ c > 0, Real.exp (t-1) = c*t :=
      ⟨_, div_pos (Real.exp_pos _) ht, (div_mul_cancel₀ _ ht.ne').symm⟩
    rw [hc] at hmid
    have hUV : 1 ≤ c*(1+r)*(c*(1-r)) := by
      apply le_of_mul_le_mul_left (a := 3*t^2*(t-1)^2) _ (by positivity)
      linear_combination hmid + c^2*t^2*(r*((t-1)*h)+2*t-3)*hfrac - c^2*t^2*r^2*(t-1)^2*hh
    refine ⟨c*(1+r), c*(1-r), by positivity,
      (pos_of_mul_pos_right (one_pos.trans_le hUV) (by positivity)).le, hUV,
      le_of_eq (by linear_combination -2*hc), le_of_eq ?_⟩
    simp only [A, B]
    linear_combination -2*hc + c*t*(2*t^2/9)*hh - c*t*(4*t/3)*hfrac
  have young (x y : ℝ) : 2*x*y ≤ U*x^2+V*y^2 := by
    have : 0 < U := hU.lt_of_ne' fun e => by norm_num [e] at hUV
    apply le_of_mul_le_mul_left (a := U) _ this
    nlinarith only [sq_nonneg (U*x-y), mul_le_mul_of_nonneg_right hUV (sq_nonneg y)]
  let v (j : ℕ) : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 fun i => (Real.sqrt (w i) : ℂ) * u i ^ j
  have ip {a b : ℕ} (hab : a ≤ b) : ⟪v a, v b⟫ = q (b-a) :=
    KrzyzSparse.weighted_monomial_inner w u hw hu a b hab
  have diag (i : ℕ) : ⟪v i, v i⟫ = t := (ip le_rfl).trans (by simp [q, t])
  let P (s : Finset ℕ) (d : ℕ) := ∑ i ∈ s, (⟪v i, v d⟫ / t) • v i
  let X (k : ℝ) (s : Finset ℕ) (d : ℕ) := v d - P s d + (k : ℂ) • P s d
  have budget (s : Finset ℕ) (d : ℕ) (off : ∀ i ∈ s, ∀ j ∈ s, i < j → ⟪v i, v j⟫ = 0) :
      U*‖X A s d‖^2 + V*‖X B s d‖^2 ≤ 2*Real.exp (t-1) := by
    have ho : ⟪P s d, v d - P s d⟫ = 0 := by
      refine (sum_inner _ _ _).trans (sum_eq_zero fun i hi => ?_)
      have : ⟪v i, P s d⟫ = ⟪v i, v d⟫ := by
        refine (inner_sum _ _ _).trans ?_
        rw [sum_eq_single_of_mem i hi, inner_smul_right, diag, div_mul_cancel₀ _ htc]
        intro j hj hji
        have : ⟪v i, v j⟫ = 0 := by
          rcases lt_or_gt_of_ne hji with h|h
          exacts [inner_eq_zero_symm.1 (off j hj i hi h), off i hi j hj h]
        rw [inner_smul_right, this, mul_zero]
      rw [inner_smul_left, inner_sub_right, this, sub_self, mul_zero]
    have e (k : ℝ) : ‖v d - P s d + (k:ℂ) • P s d‖^2 = ‖v d - P s d‖^2 + k^2*‖P s d‖^2 := by
      rw [norm_add_sq (𝕜 := ℂ), inner_smul_right, inner_eq_zero_symm.1 ho]
      simp [norm_smul, mul_pow]
    have nv : ‖v d‖^2 = t := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), diag]
      rfl
    have split : t = ‖v d - P s d‖^2 + ‖P s d‖^2 := by simpa [nv] using e 1
    apply le_of_mul_le_mul_left (a := t) _ ht
    simp only [X, e]
    linear_combination ‖v d - P s d‖^2*hsum + ‖P s d‖^2*hsq - 2*Real.exp (t-1)*split
  let L := (Ico 1 n).filter fun i => q i ≠ 0 ∧ ¬pair q i ∧ (q (n-i) ≠ 0 ∨ pair q (n-i))
  let R := (Ico 1 n).filter fun i => pair q i ∧ q (n-i) ≠ 0
  have h2 : (t:ℂ)*(⟪P L 0, v n⟫ + ⟪v 0, P R n⟫) = ∑ j ∈ Ico 1 n, q j*q (n-j) := by
    have split : (∑ i ∈ L, q i*q (n-i)) + (∑ i ∈ R, q i*q (n-i)) = ∑ i ∈ Ico 1 n, q i*q (n-i) := by
      simp only [L, R, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      by_cases hp : pair q i <;> by_cases h1 : q i = 0 <;> by_cases h2 : q (n-i) = 0 <;> simp [*]
    simp only [P, sum_inner, inner_sum, mul_add, mul_sum, ← split]
    congr 1 <;> refine sum_congr rfl fun i hi => ?_
    all_goals
      have hin : i ≤ n := (mem_Ico.1 (mem_filter.1 hi).1).2.le
      simp only [inner_smul_left, inner_smul_right, map_div₀, inner_conj_symm, Complex.conj_ofReal,
        ip (Nat.zero_le _), ip hin, Nat.sub_zero]
      field_simp
  have h3 : (t:ℂ)^2*⟪P L 0, P R n⟫ = ∑ i ∈ Ico 1 n, ∑ k ∈ Ico 1 (n-i), q i*q k*q (n-i-k) := by
    let f (i j : ℕ) : ℂ := if i < j then q i*q (j-i)*q (n-j) else 0
    have e1 : (t:ℂ)^2*⟪P L 0, P R n⟫ = ∑ i ∈ L, ∑ j ∈ R, f i j := by
      simp only [P]
      rw [sum_inner, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [inner_sum, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hjn : j ≤ n := (mem_Ico.1 (mem_filter.1 hj).1).2.le
      simp only [inner_smul_left, inner_smul_right, map_div₀, inner_conj_symm, Complex.conj_ofReal,
        ip (Nat.zero_le _), ip hjn, Nat.sub_zero, f]
      split_ifs with h
      · rw [ip h.le]
        field_simp
      · have hji : j < i := (not_lt.1 h).lt_of_ne fun e =>
          (mem_filter.1 hi).2.2.1 (e ▸ (mem_filter.1 hj).2.1)
        rw [← inner_conj_symm, ip hji.le, blocked hs (mem_filter.1 hj).2.1 hji
          (mem_Ico.1 (mem_filter.1 hi).1).2 (mem_filter.1 hi).2.2.2]
        simp
    rw [e1, ← sum_product']
    trans ∑ i ∈ Ico 1 n, ∑ j ∈ Ico 1 n, f i j
    · rw [← sum_product']
      refine sum_subset (product_subset_product (filter_subset _ _) (filter_subset _ _))
        fun x hx hn => by_contra fun e => ?_
      obtain ⟨hij, e⟩ := ite_ne_right_iff.1 e
      simp only [mul_ne_zero_iff] at e
      simp only [mem_product, mem_Ico] at hx
      obtain ⟨⟨h1, h2⟩, h3⟩ := e
      have no : ¬pair q x.1 := fun h => h2 (blocked hs h hij hx.2.2 (Or.inl h3))
      have p2 : pair q (n-x.1) := ⟨x.2-x.1, by omega, by omega, h2,
        by rwa [show n-x.1-(x.2-x.1) = n-x.2 by omega]⟩
      exact hn (mem_product.2 ⟨mem_filter.2 ⟨mem_Ico.2 ⟨hx.1.1, by omega⟩, h1, no, Or.inr p2⟩,
        mem_filter.2 ⟨mem_Ico.2 ⟨by omega, hx.2.2⟩, ⟨x.1, by omega, hij, h1, h2⟩, h3⟩⟩)
    · refine sum_congr rfl fun i hi => ?_
      simp only [f]
      rw [← sum_filter, show (Ico 1 n).filter (i < ·) = Ico (i+1) n by ext; simp; omega,
        sum_Ico_eq_sum_range, sum_Ico_eq_sum_range]
      refine sum_congr (congr_arg range (by omega)) fun k _ => ?_
      rw [show i+1+k-i = 1+k by omega, show n-(i+1+k) = n-i-(1+k) by omega]
  have h1 : q n = ⟪v 0, v n⟫ := (ip (Nat.zero_le n)).symm
  refine (mul_le_mul_of_nonneg_left (?_ : _ ≤ 2*Real.exp (t-1)) (Real.exp_pos _).le).trans_eq ?_
  · rw [h1, ← h2, ← h3, ← norm_neg]
    refine (congr_arg norm (?_ : _ = ⟪X A L 0, X B R n⟫ + ⟪X B L 0, X A R n⟫)).trans_le
      ((norm_add_le _ _).trans ?_)
    · simp only [X, A, B, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      push_cast
      have hC : (h : ℂ)^2 = 3 := mod_cast hh
      linear_combination (2/9 : ℂ)*(t : ℂ)^2*⟪P L 0, P R n⟫*hC
    · linarith only [norm_inner_le_norm (𝕜 := ℂ) (X A L 0) (X B R n),
        norm_inner_le_norm (𝕜 := ℂ) (X B L 0) (X A R n),
        young ‖X A L 0‖ ‖X B R n‖, young ‖X A R n‖ ‖X B L 0‖,
        budget L 0 fun i hi j hj h => by
          rw [ip h.le]
          by_contra e
          exact (mem_filter.1 hj).2.2.1 ⟨i, (mem_Ico.1 (mem_filter.1 hi).1).1, h, (mem_filter.1 hi).2.1, e⟩,
        budget R n fun i hi j hj h => (ip h.le).trans (blocked hs (mem_filter.1 hi).2.1 h
          (mem_Ico.1 (mem_filter.1 hj).1).2 (Or.inl (mem_filter.1 hj).2.2))]
  · rw [mul_left_comm, ← Real.exp_add, div_eq_mul_inv, ← Real.exp_neg, show -t+(t-1) = -1 by ring]
