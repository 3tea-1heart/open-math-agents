import OMAReductions.R_OeisA115257_conjecture_R1
import Mathlib

-- Reduction OeisA115257.conjecture.R1.H2.R3 of step OeisA115257.conjecture.R1.H2
-- Credit: @dchaplinsky

namespace OMA.R_OeisA115257_conjecture_R1_H2_R3

open Polynomial OeisA115257 Finset OMA.R_OeisA115257_conjecture_R1
open scoped Classical

-- Source: https://oeis.org/A115257 (Zhi-Wei Sun)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/17075
-- Credit: @LDJAI for A115257Lift and the reduction to small rational factors.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/385661
-- Credit: @dchaplinsky for the simultaneous estimates and the earlier 20 bound.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4addeb240d04c14ba087a3ae2a019ce762e00e04/reductions/OeisA115257.conjecture.R1.H2.R1.H1.R1.lean#L556-L686 (via LTS Wiki)
-- Credit: @neurofoo, @Progren, @BigBastid for prior work on integral factors and even degrees.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/310340
-- Credit: @Antamansid for an earlier factor-degree cutoff.
-- Here a fifth-power weighted coefficient estimate gives a bound of
-- 10 d² 16^d and puts the entire reciprocal factor into a finite box.

private lemma cutoff_bernoulli (x m : ℕ) (hm : m ≤ x+1) :
    (x+1)^m * (x+1-m) ≤ x^m * (x+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have step : (x+1)*(x+1-(m+1)) ≤ x*(x+1-m) := by
      rw [show x+1-m = x+1-(m+1)+1 by omega]
      nlinarith [show x+1-(m+1) ≤ x by omega]
    rw [pow_succ,pow_succ, mul_assoc]
    calc
      _ ≤ (x+1)^m * (x*(x+1-m)) := Nat.mul_le_mul_left _ step
      _ = (x+1)^m * (x+1-m) * x := by ring
      _ ≤ x^m * (x+1) * x := Nat.mul_le_mul_right _ (ih (by omega))
      _ = _ := by ring

private lemma quarter_bernoulli (m l : ℕ) :
    m^(l+1) + (l+1)*2*m^l ≤ (m+2)^(l+1) := by
  induction l with
  | zero => simp
  | succ l ih =>
    calc
      _ ≤ m^(l+1+1) + (l+1+1)*2*m^(l+1) + 4*(l+1)*m^l := Nat.le_add_right _ _
      _ = (m^(l+1) + (l+1)*2*m^l)*(m+2) := by ring
      _ ≤ (m+2)^(l+1+1) := by
        rw [pow_succ (m+2) (l+1)]
        exact Nat.mul_le_mul_right _ ih

theorem quarter (d m n : ℕ) (hd : 1 ≤ d) (hm : m+2 ≤ 16^d) :
    4^(n/16^d) * m^n ≤ (16^d)^n := by
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero (show 8*16^i ≠ 0 by positivity)
  have he : 16^d = (l+1)*2 := by rw [hi, pow_succ, ← Nat.succ_eq_add_one l, ← hl]; ring
  have half : 2*m^(l+1) ≤ (16^d)^(l+1) := by
    calc
      _ = m^(l+1) + m*m^l := by ring
      _ ≤ m^(l+1) + (l+1)*2*m^l :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
      _ ≤ (m+2)^(l+1) := quarter_bernoulli m l
      _ ≤ (16^d)^(l+1) := Nat.pow_le_pow_left hm _
  have full : 4*m^(16^d) ≤ (16^d)^(16^d) := by
    simpa only [he, pow_mul, mul_pow, show (2:ℕ)^2 = 4 by rfl] using
      Nat.pow_le_pow_left half 2
  have chunks := Nat.pow_le_pow_left full (n/16^d)
  rw [mul_pow, ← pow_mul, ← pow_mul] at chunks
  have tail := Nat.pow_le_pow_left (show m ≤ 16^d by omega) (n%16^d)
  have both := Nat.mul_le_mul chunks tail
  rwa [mul_assoc, ← pow_add, ← pow_add, Nat.div_add_mod] at both

private lemma sharp_initial (d : ℕ) (hd : 2 ≤ d) : 10*d^2+1 < 2^(3*d) := by
  induction d,hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    rw [Nat.mul_succ 3 d, pow_add]
    calc
      _ ≤ (10*d^2+1)*2^3 := by nlinarith
      _ < _ := Nat.mul_lt_mul_of_pos_right ih (by decide)

private lemma sharp_exponential (d k : ℕ) (hd : 2 ≤ d) (hk : 10*d^2 ≤ k) :
    (4096*((k+1)*16^d)^2)^d < 4^k := by
  induction k,hk using Nat.le_induction with
  | base =>
    calc
      _ < (4096*(2^(3*d)*16^d)^2)^d := by
        have h : 0 < d := by omega
        gcongr
        exact sharp_initial d hd
      _ = 2^((12+(3*d+4*d)*2)*d) := by
        rw [show (4096:ℕ) = 2^12 by decide, show (16:ℕ) = 2^4 by decide,
          ← pow_mul, ← pow_add, ← pow_mul, ← pow_add, ← pow_mul]
      _ ≤ 2^(2*(10*d^2)) := by
        apply Nat.pow_le_pow_right (by decide)
        nlinarith
      _ = _ := by rw [pow_mul]; norm_num
  | succ k hk ih =>
    have room : 4*d ≤ k := by nlinarith
    have ratio : (k+2)^(2*d) ≤ 4*(k+1)^(2*d) := by
      apply le_of_mul_le_mul_right _ (show 0 < k+2-2*d by omega)
      calc
        _ ≤ (k+1)^(2*d) * (k+2) := cutoff_bernoulli (k+1) (2*d) (by omega)
        _ ≤ (k+1)^(2*d) * (4*(k+2-2*d)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    have factor (j : ℕ) : (4096*(j*16^d)^2)^d = (4096*(16^d)^2)^d * j^(2*d) := by
      rw [mul_pow j, ← mul_assoc, mul_right_comm, mul_pow, ← pow_mul j]
    rw [factor] at ih
    rw [factor, pow_succ 4 k]
    calc
      _ ≤ (4096*(16^d)^2)^d * (4*(k+1)^(2*d)) := Nat.mul_le_mul_left _ ratio
      _ = (4096*(16^d)^2)^d * (k+1)^(2*d) * 4 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right ih (by decide)

theorem ten_barrier (n d m : ℕ) (hd : 2 ≤ d) (hp : 0 < m)
    (hm : m+2 ≤ 16^d) (ineq : (16^d)^n ≤ (4096*(n+1)^2)^d * m^n) :
    n < 10*d^2*16^d := by
  by_contra! h
  let k := n/16^d
  have den : 0 < (16:ℕ)^d := by positivity
  have large : 10*d^2 ≤ k := (Nat.le_div_iff_mul_le den).mpr h
  have upper : n+1 ≤ (k+1)*16^d := (Nat.div_lt_iff_lt_mul den).mp (Nat.lt_succ_self k)
  have impossible : 4^k ≤ (4096*(n+1)^2)^d :=
    Nat.le_of_mul_le_mul_right ((quarter d m n (by omega) hm).trans ineq) (by positivity)
  apply (sharp_exponential d k hd large).not_ge
  exact impossible.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left upper _)) _)

private lemma radius_telescope {K : Type} [CommRing K] (n : ℕ) (c : ℕ → K) (R z : K) :
    c 0 = (1-R*z) * (∑ j ∈ range (n+1), c j * z^j) +
      (∑ j ∈ range n, (R*c j-c (j+1))*z^(j+1)) + R*c n*z^(n+1) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [sum_range_succ _ (n+1),sum_range_succ (fun j => (R*c j-c (j+1))*z^(j+1)) n]
    linear_combination ih

-- Choose R from the finite set of ratios to retain strictness at 1/16.
private lemma radius_bound (n : ℕ) (c : ℕ → ℝ) (hc : ∀ j, 0 < c j)
    (hr : ∀ j, c (j+1) < 16*c j) (z : ℂ)
    (h : ∑ j ∈ range (n+1), (c j:ℂ)*z^j = 0) : ‖z⁻¹‖ < 16 := by
  let V := (range (n+1)).image (fun j => c (j+1)/c j)
  have hv : V.Nonempty := ⟨_,mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩⟩
  let R := V.max' hv
  have pos : 0 < R ∧ R < 16 := by
    have mem : R ∈ V := max'_mem _ _
    obtain ⟨j,_,e⟩ := mem_image.mp mem
    rw [← e]
    exact ⟨div_pos (hc _) (hc _),(div_lt_iff₀ (hc _)).mpr (hr _)⟩
  have step (j : ℕ) (hj : j ∈ range n) : 0 ≤ R*c j-c (j+1) := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (hc j)).mp
    exact le_max' V _ (mem_image.mpr ⟨j,mem_range.mpr ((mem_range.mp hj).trans (by omega)),rfl⟩)
  have eq := radius_telescope n (fun j => (c j:ℂ)) R z
  rw [h,mul_zero,zero_add] at eq
  have tri := ((congrArg norm eq).le.trans (norm_add_le _ _)).trans
    (add_le_add (norm_sum_le _ _) le_rfl)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hc 0)] at tri
  have le : c 0 ≤ (∑ j ∈ range n, (R*c j-c (j+1))*‖z‖^(j+1)) + R*c n*‖z‖^(n+1) := by
    refine tri.trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
    · apply sum_congr rfl
      intro j hj
      rw [norm_mul,norm_pow,← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg (step j hj)]
    · rw [norm_mul,norm_pow,← Complex.ofReal_mul,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos (mul_pos pos.1 (hc n))]
  by_contra! big
  have nz : z ≠ 0 := by intro e; norm_num [e] at big
  rw [norm_inv,← one_div,le_div_iff₀ (norm_pos_iff.mpr nz)] at big
  have gap := sub_pos.mpr ((mul_lt_mul_of_pos_right pos.2 (norm_pos_iff.mpr nz)).trans_le big)
  have sumpos : 0 < ∑ j ∈ range (n+1), c j * ‖z‖^j :=
    sum_pos (fun j _ => mul_pos (hc j) (pow_pos (norm_pos_iff.mpr nz) j))
      ⟨0, mem_range.mpr (by omega)⟩
  linarith only [radius_telescope n c R ‖z‖,le,mul_pos gap sumpos]

private lemma radius_ratio (j : ℕ) :
    ((j+1).centralBinom:ℝ)^2 < 16*(j.centralBinom:ℝ)^2 := by
  have pos : 0 < (j.centralBinom:ℝ) := by exact_mod_cast Nat.centralBinom_pos j
  have rec' : ((j:ℝ)+1) * ((j+1).centralBinom:ℝ) =
      2 * (2*(j:ℝ)+1) * (j.centralBinom:ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ j
  rw [show 16*(j.centralBinom:ℝ)^2 = (4*(j.centralBinom:ℝ))^2 by ring]
  gcongr
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (j:ℝ)+1)
  linarith only [rec',pos]

theorem inverse_small (n : ℕ) (q : Bool) (z : ℂ)
    (h : ((if q then polyQ n else polyP n).map (algebraMap ℚ ℂ)).eval z = 0) :
    ‖z⁻¹‖ < 16 := by
  let c (j : ℕ) : ℝ := if q then (j.centralBinom:ℝ)^2/((j:ℝ)+1) else (j.centralBinom:ℝ)^2
  have pos (j : ℕ) : 0 < c j := by
    have hj : 0 < (j.centralBinom:ℝ) := by exact_mod_cast Nat.centralBinom_pos j
    unfold c
    split <;> positivity
  have ratio (j : ℕ) : c (j+1) < 16*c j := by
    unfold c
    split
    · calc
        _ ≤ ((j+1).centralBinom:ℝ)^2/((j:ℝ)+1) := by
          apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          push_cast
          linarith
        _ < _ := by
          rw [← mul_div_assoc]
          exact div_lt_div_of_pos_right (radius_ratio j) (by positivity)
    · exact radius_ratio j
  apply radius_bound n c pos ratio z
  let a (j : ℕ) : ℚ := if q then (j.centralBinom:ℚ)^2/((j:ℚ)+1) else (j.centralBinom:ℚ)^2
  have p : (if q then polyQ n else polyP n) =
      ∑ j ∈ range (n+1), C (a j) * X^j := by cases q <;> rfl
  rw [p,eval_map_algebraMap,_root_.map_sum] at h
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro j _
  rw [_root_.map_mul,aeval_C,_root_.map_pow,aeval_X]
  cases q <;> simp [a,c]

-- The central binomial recurrence leaves a nonnegative square after
-- clearing the next factor of n+2 in the induction step.
private lemma moment_next (n : ℕ) :
    4*(16:ℝ)^n ≤ ((n:ℝ)+1)*((n+1).centralBinom:ℝ)^2 := by
  induction n with
  | zero => norm_num [Nat.centralBinom]
  | succ n ih =>
    let k := n+1
    have prev : 4*(16:ℝ)^n ≤ (k:ℝ)*(k.centralBinom:ℝ)^2 := by simpa [k] using ih
    have rec' : ((k:ℝ)+1) * ((k+1).centralBinom:ℝ) =
        2 * (2*(k:ℝ)+1) * (k.centralBinom:ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    rw [pow_succ,← mul_assoc]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ)+1)
    calc
      _ ≤ ((k:ℝ)+1) * ((k:ℝ)*(k.centralBinom:ℝ)^2 * 16) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right prev (by norm_num)) (by positivity)
      _ ≤ (2 * (2*(k:ℝ)+1) * (k.centralBinom:ℝ))^2 := by
        linarith only [sq_nonneg (k.centralBinom:ℝ)]
      _ = _ := by
        rw [← rec']
        dsimp only [k]
        ring

theorem power_aux (x : ℝ) (hx : 0 ≤ x) (j n k : ℕ) (hj : j ≤ n) :
    x^j ≤ 3^k + ((j:ℝ) / n)^k * x^n := by
  by_cases zero : j = 0
  · rw [zero,pow_zero]
    exact (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3)).trans (le_add_of_nonneg_right (by positivity))
  have jp : 0 < (j:ℝ) := by positivity
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  let r := 1 + 1/(j:ℝ)
  have rp : 0 < r := by unfold r; positivity
  rcases le_total x (r^k) with small|large
  · have one : r^j ≤ 3 := by
      have exp : r ≤ Real.exp (1/(j:ℝ)) := by
        unfold r
        rw [add_comm]
        exact Real.add_one_le_exp _
      calc
        _ ≤ Real.exp (1/(j:ℝ)) ^ j := pow_le_pow_left₀ rp.le exp _
        _ = Real.exp 1 := by
          rw [← Real.exp_nat_mul, mul_one_div, div_self jp.ne']
        _ ≤ 3 := by linarith only [Real.exp_one_lt_d9]
    calc
      _ ≤ (r^k)^j := pow_le_pow_left₀ hx small _
      _ = (r^j)^k := by rw [← pow_mul,Nat.mul_comm,pow_mul]
      _ ≤ 3^k := pow_le_pow_left₀ (by positivity) one _
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have bern : (n:ℝ)/j ≤ r^(n-j) := by
      calc
        _ = 1 + (↑(n-j:ℕ):ℝ) * (1/(j:ℝ)) := by
          rw [Nat.cast_sub hj]
          field_simp
          ring
        _ ≤ _ := one_add_mul_le_pow ((by norm_num : (-2:ℝ) ≤ 0).trans (by positivity : 0 ≤ 1/(j:ℝ))) _
    have enough : ((n:ℝ)/j)^k ≤ x^(n-j) := by
      calc
        _ ≤ (r^(n-j))^k := pow_le_pow_left₀ (by positivity) bern _
        _ = (r^k)^(n-j) := by rw [← pow_mul,Nat.mul_comm,pow_mul]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) large _
    calc
      _ = ((j:ℝ)/n)^k * (x^j * ((n:ℝ)/j)^k) := by
        rw [mul_left_comm,← mul_pow,div_mul_div_cancel₀ np.ne',div_self jp.ne',one_pow,mul_one]
      _ ≤ ((j:ℝ)/n)^k * (x^j * x^(n-j)) := by gcongr
      _ = ((j:ℝ)/n)^k * x^n := by rw [← pow_add,Nat.add_sub_of_le hj]
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

theorem diff_weight (n : ℕ) (hn : 1 ≤ n) (a : ℕ → ℝ)
    (ha : ∀ j : ℕ, 0 < a j ∧ a (j+1) ≤ a j ∧
      (j:ℝ)^2 * a j ≤ ((j:ℝ)+1)^2 * a (j+1) ∧
      ((j:ℝ)+1) * (a j-a (j+1)) ≤ 2*a j) :
    3 * (∑ j ∈ range n, (a j - a (j+1)) * ((j:ℝ) / n)^5) ≤ 2*a n := by
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have mono : Monotone (fun j : ℕ => (j:ℝ)^2 * a j) := by
    apply monotone_nat_of_le_succ
    intro j
    simpa only [Nat.cast_add, Nat.cast_one] using (ha j).2.2.1
  have squares (m : ℕ) : 3 * (∑ j ∈ range m, (j:ℝ)^2) ≤ (m:ℝ)^3 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      nlinarith only [ih, Nat.cast_nonneg (α := ℝ) m]
  let B := 2*((n:ℝ)^2 * a n)
  have bp : 0 ≤ B := by
    have := (ha n).1
    unfold B
    positivity
  have term (j : ℕ) (hj : j ∈ range n) :
      (a j - a (j+1)) * ((j:ℝ) / n)^5 * (n:ℝ)^5 ≤ B * (j:ℝ)^2 := by
    have red : (j:ℝ) * (a j-a (j+1)) ≤ 2*a j := by
      linarith only [(ha j).2.1, (ha j).2.2.2]
    have cmp : (j:ℝ)^2 * a j ≤ (n:ℝ)^2 * a n := mono (mem_range.mp hj).le
    rw [mul_assoc, div_pow, div_mul_cancel₀ _ (pow_pos np 5).ne']
    calc
      _ = ((j:ℝ) * (a j-a (j+1))) * ((j:ℝ)^2 * (j:ℝ)^2) := by ring
      _ ≤ 2*a j * ((j:ℝ)^2 * (j:ℝ)^2) :=
        mul_le_mul_of_nonneg_right red (by positivity)
      _ = 2*((j:ℝ)^2 * a j) * (j:ℝ)^2 := by ring
      _ ≤ B * (j:ℝ)^2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left cmp (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg _)
  apply (mul_le_mul_iff_left₀ (pow_pos np 5)).mp
  rw [mul_assoc, Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum term) (by norm_num : (0:ℝ) ≤ 3)).trans ?_
  rw [← Finset.mul_sum, mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (squares n) bp).trans_eq (by unfold B; ring)

theorem weighted_bound (n : ℕ) (hn : 1 ≤ n) (a : ℕ → ℝ)
    (ha : ∀ j : ℕ, 0 < a j ∧ a (j+1) ≤ a j ∧
      (j:ℝ)^2 * a j ≤ ((j:ℝ)+1)^2 * a (j+1) ∧
      ((j:ℝ)+1) * (a j-a (j+1)) ≤ 2*a j)
    (h0 : a 0 = 1) (x : ℝ) (hx : 1 ≤ x)
    (le : a n * x^(n+1) ≤ 1 + ∑ j ∈ range n, (a j-a (j+1))*x^(j+1)) :
    a n * x^n ≤ 732 := by
  have xp : 0 < x := zero_lt_one.trans_le hx
  have base : a n * x^n ≤ 1 + ∑ j ∈ range n, (a j-a (j+1))*x^j := by
    apply le_of_mul_le_mul_right _ xp
    rw [mul_assoc, ← pow_succ]
    refine le.trans ?_
    rw [add_mul,one_mul,sum_mul]
    simp_rw [mul_assoc,← pow_succ]
    exact add_le_add hx le_rfl
  have mass : (∑ j ∈ range n, (a j-a (j+1))) ≤ 1 := by
    rw [sum_range_sub',h0]
    exact sub_le_self _ (ha n).1.le
  have bound : (∑ j ∈ range n, (a j-a (j+1))*x^j) ≤
      (∑ j ∈ range n, (a j-a (j+1))) * 3^5 +
      (∑ j ∈ range n, (a j-a (j+1))*((j:ℝ)/n)^5) * x^n := by
    rw [sum_mul,sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro j hj
    rw [mul_assoc (a j-a (j+1)),← mul_add]
    exact mul_le_mul_of_nonneg_left (power_aux x xp.le j n 5 (mem_range.mp hj).le)
      (sub_nonneg.mpr (ha j).2.1)
  have tail := mul_le_mul_of_nonneg_right (diff_weight n hn a ha) (pow_nonneg xp.le n)
  linarith only [base,mass,bound,tail]

theorem lower_ratio (q : Bool) (a : ℕ → ℝ)
    (ha : ∀ j : ℕ, a j = (if q then (j.centralBinom:ℝ)^2/((j:ℝ)+1)
      else (j.centralBinom:ℝ)^2) / 16^j) (j : ℕ) :
    0 < a j ∧ a (j+1) ≤ a j ∧ (j:ℝ)^2 * a j ≤ ((j:ℝ)+1)^2 * a (j+1) ∧
      ((j:ℝ)+1) * (a j-a (j+1)) ≤ 2*a j := by
  have pos (i : ℕ) : 0 < a i := by
    have hc : 0 < (i.centralBinom:ℝ) := by exact_mod_cast Nat.centralBinom_pos i
    rw [ha]
    split <;> positivity
  have rec' : ((j:ℝ)+1) * ((j+1).centralBinom:ℝ) =
      2 * (2*(j:ℝ)+1) * (j.centralBinom:ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ j
  have eq : 4*((j:ℝ)+1)*((j:ℝ)+1 + if q then 1 else 0) * a (j+1) =
      (2*(j:ℝ)+1)^2 * a j := by
    rw [ha, ha, pow_succ (16:ℝ) j, Nat.cast_add, Nat.cast_one]
    cases q <;> simp only [Bool.false_eq_true, if_false, if_true, add_zero] <;> field_simp <;>
      linarith only [congrArg (fun x : ℝ => x^2) rec']
  have pj := pos j
  have ps := pos (j+1)
  have both : 4*((j:ℝ)+1)^2 * a (j+1) ≤ (2*(j:ℝ)+1)^2 * a j ∧
      (2*(j:ℝ)+1)^2 * a j ≤ 4*((j:ℝ)+1)*((j:ℝ)+2) * a (j+1) := by
    rw [← eq, sq]
    cases q <;> simp only [Bool.false_eq_true, if_false, if_true, add_zero] <;>
      constructor <;> nlinarith
  have lo : (j:ℝ)^2 * a j ≤ ((j:ℝ)+1)^2 * a (j+1) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*((j:ℝ)+2))
    have step := mul_le_mul_of_nonneg_left both.2 (by positivity : 0 ≤ (j:ℝ)+1)
    linarith only [step, show 0 < (5*(j:ℝ)+1)*a j by positivity]
  refine ⟨pj, ?_, lo, ?_⟩
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*((j:ℝ)+1)^2)
    linarith only [both.1, show 0 < (4*(j:ℝ)+3)*a j by positivity]
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < (j:ℝ)+1)
    linarith only [lo, pj]

private lemma radius_last (n : ℕ) (a : ℕ → ℝ)
    (h0 : a 0 = 1) (pos : 0 < a n) (mono : ∀ j, a (j+1) ≤ a j)
    (z : ℂ) (h : ∑ j ∈ range (n+1), (a j:ℂ)*z^j = 0) :
    a n * ‖z‖^(n+1) ≤ 1 + ∑ j ∈ range n, (a j-a (j+1))*‖z‖^(j+1) := by
  have eq := radius_telescope n (fun j => (a j:ℂ)) 1 z
  simp only [h, mul_zero, zero_add, one_mul, h0, Complex.ofReal_one] at eq
  have t := (congrArg norm (eq_sub_of_add_eq' eq.symm)).le.trans (norm_sub_le _ _)
  rw [norm_one, norm_mul, norm_pow, Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos] at t
  refine t.trans (add_le_add le_rfl ((norm_sum_le _ _).trans (le_of_eq ?_)))
  apply sum_congr rfl
  intro j hj
  rw [norm_mul, norm_pow, ← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (mono _))]

private lemma normalized_eval (n : ℕ) (q : Bool) (z : ℂ) (a : ℕ → ℝ)
    (ha : ∀ j : ℕ, a j = (if q then (j.centralBinom:ℝ)^2/((j:ℝ)+1)
      else (j.centralBinom:ℝ)^2) / 16^j)
    (h : ((if q then polyQ n else polyP n).map (algebraMap ℚ ℂ)).eval z = 0) :
    ∑ j ∈ range (n+1), (a j:ℂ)*(16*z)^j = 0 := by
  let c (j : ℕ) : ℚ := if q then (j.centralBinom:ℚ)^2/((j:ℚ)+1) else (j.centralBinom:ℚ)^2
  have p : (if q then polyQ n else polyP n) =
      ∑ j ∈ range (n+1), C (c j) * X^j := by cases q <;> rfl
  rw [p,eval_map_algebraMap,_root_.map_sum] at h
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro j _
  rw [_root_.map_mul,aeval_C,_root_.map_pow,aeval_X,ha,mul_pow,← mul_assoc]
  cases q <;> simp [c]

private lemma central_sq_lower (n : ℕ) (hn : 1 ≤ n) :
    (16:ℝ)^n ≤ 4*(n:ℝ)*(n.centralBinom:ℝ)^2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [pow_succ]
  push_cast
  linarith only [moment_next k]

private lemma normalized_last (n : ℕ) (hn : 1 ≤ n) (q : Bool) (a : ℕ → ℝ)
    (ha : ∀ j : ℕ, a j = (if q then (j.centralBinom:ℝ)^2/((j:ℝ)+1)
      else (j.centralBinom:ℝ)^2) / 16^j) :
    1 ≤ 4*((n:ℝ)+1)^2 * a n := by
  rw [ha,← mul_div_assoc,le_div_iff₀ (by positivity : 0 < (16:ℝ)^n),one_mul]
  have low := central_sq_lower n hn
  split
  · rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)]
    nlinarith only [mul_le_mul_of_nonneg_right low (by positivity : 0 ≤ (n:ℝ)+1),
      mul_nonneg (by positivity : 0 ≤ (n:ℝ)+1) (sq_nonneg (n.centralBinom:ℝ))]
  · refine low.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by nlinarith : (n:ℝ) ≤ ((n:ℝ)+1)^2) (by norm_num)) (sq_nonneg _)

/-- Uniform near-boundary estimate from a weighted coefficient difference. -/
theorem inverse_sharp (n : ℕ) (hn : 1 ≤ n) (q : Bool) (z : ℂ) (nz : z ≠ 0)
    (h : ((if q then polyQ n else polyP n).map (algebraMap ℚ ℂ)).eval z = 0) :
    16^n ≤ 4096*((n:ℝ)+1)^2 * ‖z⁻¹‖^n := by
  let a (j : ℕ) := (if q then (j.centralBinom:ℝ)^2/((j:ℝ)+1)
    else (j.centralBinom:ℝ)^2) / 16^j
  have ha := lower_ratio q a (fun _ => rfl)
  have h0 : a 0 = 1 := by cases q <;> simp [a,Nat.centralBinom]
  have small := inverse_small n q z h
  have np := norm_pos_iff.mpr nz
  have nx : ‖16*z‖ = 16*‖z‖ := by rw [norm_mul];norm_num
  have first : 1 ≤ ‖16*z‖ := by
    rw [norm_inv] at small
    rw [nx]
    exact (inv_le_iff_one_le_mul₀ np).mp small.le
  have last := radius_last n a h0 (ha n).1 (fun j => (ha j).2.1)
    (16*z) (normalized_eval n q z a (fun _ => rfl) h)
  have b := weighted_bound n hn a ha h0 _ first last
  have low := normalized_last n hn q a (fun _ => rfl)
  rw [norm_inv,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity : 0 < ‖z‖^n),
    ← mul_pow,← nx]
  calc
    _ ≤ 4*((n:ℝ)+1)^2 * a n * ‖16*z‖^n :=
      le_mul_of_one_le_left (by positivity) low
    _ = 4*((n:ℝ)+1)^2 * (a n * ‖16*z‖^n) := mul_assoc _ _ _
    _ ≤ 4*((n:ℝ)+1)^2 * 732 := mul_le_mul_of_nonneg_left b (by positivity)
    _ ≤ _ := by linarith only [sq_nonneg ((n:ℝ)+1)]

open A115257Lift
private lemma central_nat_div (q : Bool) (k : ℕ) :
    k.centralBinom^2 / (if q then k+1 else 1) =
      k.centralBinom * (if q then catalan k else k.centralBinom) := by
  cases q
  · simp [pow_two]
  · simp only [if_true]
    apply Nat.div_eq_of_eq_mul_left (by omega)
    rw [mul_assoc,mul_comm (catalan k),succ_mul_catalan_eq_centralBinom,pow_two]

private lemma family_data (q : Bool) (a : ℕ → ℤ)
    (ea : ∀ j, a j = ((j.centralBinom^2 / (if q then j+1 else 1) : ℕ) : ℤ)) :
    a 0 = 1 ∧ (∀ j, 0 < a j) ∧ (∀ j, 0 < j → 2 ∣ a j) ∧
    ∀ n : ℕ, (if q then polyQ n else polyP n) =
      ∑ k ∈ range (n+1), C (a k : ℚ) * X^k := by
  refine ⟨by rw [ea]; cases q <;> decide, ?_, ?_, ?_⟩
  · intro j
    rw [ea,central_nat_div]
    have hc := Nat.centralBinom_pos j
    have hc' : 0 < catalan j := by
      by_contra! h
      rw [← succ_mul_catalan_eq_centralBinom,show catalan j = 0 by omega,mul_zero] at hc
      omega
    split <;> positivity
  · intro j hj
    rw [ea,central_nat_div]
    exact_mod_cast dvd_mul_of_dvd_left (Nat.two_dvd_centralBinom_of_one_le hj)
      (if q then catalan j else j.centralBinom)
  · intro n
    cases q
    · simp [polyP,ea,pow_two]
    · simp only [if_true,polyQ]
      apply sum_congr rfl
      intro k _
      apply congrArg (fun x : ℚ => C x * X^k)
      rw [ea,central_nat_div]
      simp only [if_true]
      push_cast
      have cat : ((k:ℚ)+1) * (catalan k : ℚ) = k.centralBinom := by
        exact_mod_cast succ_mul_catalan_eq_centralBinom k
      apply (div_eq_iff (by positivity : 0 < (k:ℚ)+1).ne').mpr
      rw [mul_assoc,mul_comm (catalan k:ℚ),cat,pow_two]

theorem reverse_factor (p : ℤ[X]) (hp : p.Monic) (v g : ℚ[X])
    (hv : v.reverse = p.map (Int.castRingHom ℚ)) (h0 : v.coeff 0 ≠ 0) (hd : g ∣ v) :
    ∃ f : ℤ[X], f.Monic ∧ f.natDegree = g.natDegree ∧ f ∣ p := by
  obtain ⟨d,rfl⟩ := hd
  have g0 : g.coeff 0 ≠ 0 := by
    intro e
    apply h0
    change constantCoeff (g*d) = 0
    rw [_root_.map_mul]
    change g.coeff 0 * d.coeff 0 = 0
    rw [e,zero_mul]
  have deg : g.reverse.natDegree = g.natDegree := by
    rw [reverse_natDegree,natTrailingDegree_eq_zero.mpr (Or.inr g0),Nat.sub_zero]
  rw [reverse_mul_of_domain] at hv
  have div : g.reverse ∣ p.map (algebraMap ℤ ℚ) := dvd_of_mul_right_eq _ hv
  have nz : g.reverse.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (ne_zero_of_dvd_ne_zero (hp.map _).ne_zero div)
  obtain ⟨f,eq⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hp div
  have mon : f.Monic := by
    apply monic_of_injective (IsFractionRing.injective ℤ ℚ)
    have e := congrArg leadingCoeff eq
    rw [leadingCoeff_mul,leadingCoeff_C] at e
    exact mul_right_cancel₀ nz (e.trans (one_mul _).symm)
  refine ⟨f,mon,?_,?_⟩
  · have size := congrArg natDegree eq
    rw [natDegree_mul_C nz,mon.natDegree_map,deg] at size
    exact size
  · apply hp.dvd_of_fraction_map_dvd_fraction_map (K := ℚ) mon
    exact dvd_trans (dvd_of_mul_right_eq _ eq) div

private lemma rev_root (p f : ℤ[X]) (v : ℚ[X]) (hp : p.coeff 0 ≠ 0)
    (hv : v.reverse = p.map (Int.castRingHom ℚ)) (div : f ∣ p) (z : ℂ)
    (h : (f.map (algebraMap ℤ ℂ)).eval z = 0) :
    z ≠ 0 ∧ (v.map (algebraMap ℚ ℂ)).eval z⁻¹ = 0 := by
  obtain ⟨w, hw⟩ := div
  have e : (p.map (algebraMap ℤ ℂ)).eval z = 0 := by
    rw [hw,Polynomial.map_mul,eval_mul,h,zero_mul]
  have nz : z ≠ 0 := by
    rintro rfl
    rw [← coeff_zero_eq_eval_zero, coeff_map] at e
    exact hp (by simpa using e)
  have e' : v.reverse.eval₂ (algebraMap ℚ ℂ) z = 0 := by
    rw [← eval_map,hv,Polynomial.map_map]
    rw [show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = algebraMap ℤ ℂ by ext; simp]
    exact e
  let _ : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero nz)
  refine ⟨nz,?_⟩
  rw [eval_map,← eval₂_reverse_eq_zero_iff,invOf_eq_inv,inv_inv]
  exact e'

theorem pos_reversed (a : ℕ → ℤ) (ha : ∀ j, 0 < a j) (n : ℕ) (f : ℤ[X]) (hf : f.Monic)
    (hd : 0 < f.natDegree) (div : f ∣ ∑ i ∈ range (n+1), C (a (n-i)) * X^i) :
    0 < f.coeff 0 := by
  by_contra! h
  let p := f.map (algebraMap ℤ ℝ)
  have low : p.eval 0 ≤ 0 := by
    rw [← coeff_zero_eq_eval_zero]
    unfold p
    rw [coeff_map]
    exact Int.cast_nonpos.mpr h
  have deg : 0 < p.degree := by
    unfold p
    rw [hf.degree_map]
    exact natDegree_pos_iff_degree_pos.mp hd
  have lim := p.tendsto_atTop_of_leadingCoeff_nonneg deg
    (by rw [show p.leadingCoeff = 1 from (hf.map _).leadingCoeff]; exact zero_le_one)
  obtain ⟨x,hx,high⟩ := ((Filter.eventually_ge_atTop (0:ℝ)).and
    (lim.eventually (Filter.eventually_ge_atTop 0))).exists
  obtain ⟨y,hy,zero⟩ := intermediate_value_Icc hx p.continuous.continuousOn
    (show (0:ℝ) ∈ Set.Icc (p.eval 0) (p.eval x) from ⟨low,high⟩)
  have root : aeval y f = 0 := (eval_map_algebraMap f y).symm.trans zero
  have pos : 0 < aeval y (∑ i ∈ range (n+1), C (a (n-i)) * X^i) := by
    rw [_root_.map_sum]
    simp_rw [_root_.map_mul,aeval_C,_root_.map_pow,aeval_X]
    refine sum_pos' ?_ ⟨0,mem_range.mpr (by omega),?_⟩
    · intro i _
      exact mul_nonneg (Int.cast_pos.mpr (ha _)).le (pow_nonneg hy.1 _)
    · rw [pow_zero,mul_one]
      exact Int.cast_pos.mpr (ha _)
  obtain ⟨g,eq⟩ := div
  rw [eq,_root_.map_mul,root,zero_mul] at pos
  exact lt_irrefl _ pos

theorem reversed_even (a : ℕ → ℤ) (ha : a 0 = 1) (ev : ∀ j, 0 < j → 2 ∣ a j)
    (n : ℕ) (f : ℤ[X]) (hf : f.Monic)
    (div : f ∣ ∑ i ∈ range (n+1), C (a (n-i)) * X^i) :
    f.map (Int.castRingHom (ZMod 2)) = X^f.natDegree := by
  let φ := Int.castRingHom (ZMod 2)
  have reduce : (∑ i ∈ range (n+1), C (a (n-i)) * X^i).map φ = X^n := by
    rw [Polynomial.map_sum, sum_eq_single_of_mem n (mem_range.mpr (by omega))]
    · simp [ha]
    · intro i hi ne
      have lt := mem_range.mp hi
      obtain ⟨k, hk⟩ := ev (n-i) (by omega)
      have two : φ 2 = 0 := by decide
      rw [Polynomial.map_mul, map_C, hk, _root_.map_mul, two, zero_mul, C_0, zero_mul]
  have dvd := Polynomial.map_dvd φ div
  rw [reduce] at dvd
  obtain ⟨j, _, hj⟩ := (dvd_prime_pow prime_X n).mp dvd
  have eq := eq_of_monic_of_associated (hf.map φ) (monic_X_pow j) hj
  have deg := congrArg natDegree eq
  rw [hf.natDegree_map, natDegree_X_pow] at deg
  rw [deg]
  exact eq

theorem coeff_box (p : ℂ[X]) (hp : p.Monic) (hr : ∀ z : ℂ, p.eval z = 0 → ‖z‖ < 16)
    (i : ℕ) (hi : i < p.natDegree) :
    ‖p.coeff i‖ < (p.natDegree.choose i : ℝ) * 16^(p.natDegree-i) := by
  have split := IsAlgClosed.splits p
  have ne : p.roots ≠ 0 := by
    intro empty
    have degree := split.natDegree_eq_card_roots
    rw [empty, Multiset.card_zero] at degree
    omega
  obtain ⟨z, hz, bound⟩ := Multiset.exists_max_image (fun x : ℂ => ‖x‖) ne
  have small := hr z ((mem_roots hp.ne_zero).mp hz)
  have est : ‖p.coeff i‖ ≤ ‖z‖^(p.natDegree-i) * (p.natDegree.choose i : ℝ) := by
    simpa using coeff_le_of_roots_le (f := RingHom.id ℂ) (B := ‖z‖) i hp
      (by simpa using split) (by simpa using bound)
  have pos : 0 < (p.natDegree.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi.le
  rw [mul_comm (p.natDegree.choose i : ℝ)]
  exact est.trans_lt (mul_lt_mul_of_pos_right
    (pow_lt_pow_left₀ small (norm_nonneg _) (Nat.sub_ne_zero_of_lt hi)) pos)

theorem box_product (p : ℂ[X]) (hp : p.Monic) (n : ℕ)
    (hr : ∀ z : ℂ, p.eval z = 0 → 16^n ≤ 4096*((n:ℝ)+1)^2 * ‖z‖^n) :
    ((16:ℝ)^p.natDegree)^n ≤ (4096*((n:ℝ)+1)^2)^p.natDegree * ‖p.coeff 0‖^n := by
  let B := 4096*((n:ℝ)+1)^2
  have bp : 0 ≤ B := by unfold B; positivity
  have bound (s : Multiset ℂ) (hs : ∀ z ∈ s, p.eval z = 0) :
      ((16:ℝ)^s.card)^n ≤ B^s.card * ‖s.prod‖^n := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons z s ih =>
      have hz : 16^n ≤ B * ‖z‖^n := hr z (hs z (Multiset.mem_cons_self _ _))
      have tail := ih (fun y hy => hs y (Multiset.mem_cons_of_mem hy))
      rw [Multiset.card_cons, Multiset.prod_cons, pow_succ' (16:ℝ), mul_pow,
        pow_succ' B, norm_mul, mul_pow ‖z‖ ‖s.prod‖, mul_mul_mul_comm B]
      exact mul_le_mul hz tail (by positivity) (by positivity)
  have split := IsAlgClosed.splits p
  rw [split.coeff_zero_eq_prod_roots_of_monic hp, norm_mul, norm_pow,
    norm_neg, norm_one, one_pow, one_mul, split.natDegree_eq_card_roots]
  exact bound p.roots (fun _ hz => (mem_roots hp.ne_zero).mp hz)

theorem sharp_box (n : ℕ) (hn : 1 ≤ n) (q : Bool) (p f : ℤ[X]) (hp : p.coeff 0 ≠ 0)
    (hv : (if q then polyQ n else polyP n).reverse = p.map (Int.castRingHom ℚ))
    (hf : f.Monic) (div : f ∣ p) :
    (∀ i < f.natDegree, (f.coeff i).natAbs < f.natDegree.choose i * 16^(f.natDegree-i)) ∧
    (16^f.natDegree)^n ≤ (4096*(n+1)^2)^f.natDegree * (f.coeff 0).natAbs^n := by
  let F := f.map (algebraMap ℤ ℂ)
  have root (z : ℂ) (h : F.eval z = 0) : ‖z‖ < 16 ∧
      16^n ≤ 4096*((n:ℝ)+1)^2 * ‖z‖^n := by
    obtain ⟨nz,hz⟩ := rev_root p f _ hp hv div z h
    simpa only [inv_inv] using And.intro
      (inverse_small n q z⁻¹ hz) (inverse_sharp n hn q z⁻¹ (inv_ne_zero nz) hz)
  have eq (i : ℕ) : ‖F.coeff i‖ = ((f.coeff i).natAbs:ℝ) := by
    dsimp only [F]
    rw [coeff_map]
    simp
  have deg : F.natDegree = f.natDegree := hf.natDegree_map _
  constructor
  · intro i hi
    have b := coeff_box F (hf.map _) (fun z hz => (root z hz).1) i (deg.symm ▸ hi)
    rw [eq,deg] at b
    exact_mod_cast b
  · have b := box_product F (hf.map _) n (fun z hz => (root z hz).2)
    rw [eq,deg] at b
    exact_mod_cast b

private lemma all_even (f : ℤ[X]) (h : f.map (Int.castRingHom (ZMod 2)) = X^f.natDegree)
    (i : ℕ) (hi : i < f.natDegree) : 2 ∣ f.coeff i := by
  have e := congrArg (fun p : (ZMod 2)[X] => p.coeff i) h
  simp only [coeff_map, coeff_X_pow, if_neg hi.ne,Int.coe_castRingHom] at e
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e

/-- A rational factor produces a monic integer polynomial inside a finite
coefficient box. The positive constant term is particularly constrained. -/
theorem reciprocal_box (q : Bool) (n : ℕ) (hn : 1 ≤ n) (g : ℚ[X]) (hd : 2 ≤ g.natDegree)
    (div : g ∣ (if q then polyQ n else polyP n)) :
    ∃ f : ℤ[X], f.Monic ∧ f.natDegree = g.natDegree ∧
      (∀ i < f.natDegree, 2 ∣ f.coeff i ∧
        (f.coeff i).natAbs < f.natDegree.choose i * 16^(f.natDegree-i)) ∧
      0 < f.coeff 0 ∧ (f.coeff 0).natAbs + 2 ≤ 16^f.natDegree ∧
      (16^f.natDegree)^n ≤ (4096*(n+1)^2)^f.natDegree * (f.coeff 0).natAbs^n ∧
      n < 10*f.natDegree^2*16^f.natDegree ∧
      f ∣ ∑ i ∈ range (n+1),
        C (((n-i).centralBinom^2 / (if q then n-i+1 else 1) : ℕ) : ℤ) * X^i := by
  let a (j : ℕ) := ((j.centralBinom^2 / (if q then j+1 else 1) : ℕ) : ℤ)
  let p := ∑ i ∈ range (n+1), C (a (n-i)) * X^i
  let v := if q then polyQ n else polyP n
  obtain ⟨a0,pa,ev,formula⟩ := family_data q a (fun _ => rfl)
  have mv : v.coeff 0 ≠ 0 := by
    dsimp only [v]
    rw [formula,coeff_truncRat]
    simp [a0]
  have mp : p.coeff 0 ≠ 0 := by
    dsimp only [p]
    rw [coeff_revInt]
    simpa using (pa n).ne'
  have e : v.reverse = p.map (Int.castRingHom ℚ) := by
    dsimp only [v]
    rw [formula]
    exact reverse_trunc_eq a n (pa n).ne'
  obtain ⟨f,hf,deg,df⟩ := reverse_factor p (monic_revInt a n a0) v g e mv div
  have d : 2 ≤ f.natDegree := deg.symm ▸ hd
  have pos := pos_reversed a pa n f hf (by omega) df
  have even := all_even f (reversed_even a a0 ev n f hf df)
  obtain ⟨size,prod⟩ := sharp_box n hn q p f mp e hf df
  have lim : (f.coeff 0).natAbs + 2 ≤ 16^f.natDegree := by
    have low := size 0 (by omega)
    simp only [Nat.choose_zero_right,one_mul,Nat.sub_zero] at low
    have even0 := even 0 (by omega)
    have even' : 2 ∣ (16:ℕ)^f.natDegree :=
      dvd_pow (by decide : 2 ∣ (16:ℕ)) (by omega)
    omega
  have cutoff := ten_barrier n _ _ d (Int.natAbs_pos.mpr pos.ne') lim prod
  exact ⟨f,hf,deg,fun i hi => ⟨even i hi,size i hi⟩,pos,lim,prod,cutoff,df⟩

theorem endpoint_Q (n : ℕ) :
    (∑ i ∈ range (n+1), C (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ℤ) * X^i).eval 16 =
      (2*(n:ℤ)+1)^2 * ((n.centralBinom^2 / (n+1) : ℕ) : ℤ) := by
  let a (j : ℕ) : ℤ := ((j.centralBinom^2 / (j+1) : ℕ) : ℤ)
  have clear (j : ℕ) : ((j:ℤ)+1) * a j = (j.centralBinom:ℤ)^2 := by
    have d : j+1 ∣ j.centralBinom^2 :=
      dvd_pow (Nat.succ_dvd_centralBinom j) (by decide : 2 ≠ 0)
    unfold a
    exact_mod_cast Nat.mul_div_cancel' d
  change (∑ i ∈ range (n+1), C (a (n-i)) * X^i).eval 16 = (2*(n:ℤ)+1)^2 * a n
  induction n with
  | zero => simp
  | succ n ih =>
    have peel : (∑ i ∈ range (n+1+1), C (a (n+1-i)) * X^i) =
        (∑ i ∈ range (n+1), C (a (n-i)) * X^i) * X + C (a (n+1)) := by
      rw [sum_range_succ',sum_mul]
      simp only [Nat.succ_sub_succ_eq_sub,pow_succ,mul_assoc,Nat.sub_zero,pow_zero,mul_one]
    rw [peel,eval_add,eval_mul,eval_C,eval_X,ih,Nat.cast_succ]
    have rec' : ((n:ℤ)+1) * ((n+1).centralBinom:ℤ) =
        2 * (2*(n:ℤ)+1) * (n.centralBinom:ℤ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have sqrec := congrArg (fun z : ℤ => z^2) rec'
    have next := clear (n+1)
    rw [Nat.cast_succ] at next
    apply mul_left_cancel₀ (by positivity : (n:ℤ)+1 ≠ 0)
    linear_combination -4 * sqrec - 4*((n:ℤ)+1)^2 * next + 16*(2*(n:ℤ)+1)^2 * clear n

theorem degree_family (q : Bool) (n : ℕ) :
    (if q then polyQ n else polyP n).natDegree = n := by
  let a (j : ℕ) := ((j.centralBinom^2 / (if q then j+1 else 1) : ℕ) : ℤ)
  obtain ⟨_,pa,_,formula⟩ := family_data q a (fun _ => rfl)
  rw [formula]
  exact natDegree_truncRat (fun j => (a j:ℚ)) n (by exact_mod_cast (pa n).ne')

/-- A finite quadratic test with moduli at most 23. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n < 10240 → ∀ f : ℤ[X], f.Monic → f.natDegree = 2 →
    (∀ i < f.natDegree, 2 ∣ f.coeff i ∧
      (f.coeff i).natAbs < f.natDegree.choose i * 16^(f.natDegree-i)) →
    0 < f.coeff 0 → ∃ p : ℕ, 2 ≤ p ∧ p ≤ 23 ∧
      ¬ f.map (Int.castRingHom (ZMod p)) ∣
        (∑ i ∈ range (n+1), C (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ℤ) * X^i).map
          (Int.castRingHom (ZMod p))

/-- A separate finite cubic test with the same small moduli. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n < 368640 → ∀ f : ℤ[X], f.Monic → f.natDegree = 3 →
    (∀ i < f.natDegree, 2 ∣ f.coeff i ∧
      (f.coeff i).natAbs < f.natDegree.choose i * 16^(f.natDegree-i)) →
    0 < f.coeff 0 → ∃ p : ℕ, 2 ≤ p ∧ p ≤ 23 ∧
      ¬ f.map (Int.castRingHom (ZMod p)) ∣
        (∑ i ∈ range (n+1), C (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ℤ) * X^i).map
          (Int.castRingHom (ZMod p))

/-- Higher degrees. Both endpoint divisibilities and the weighted product
bound are necessary. The modulus may depend on the candidate. -/
def H3 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (¬ ∃ j : ℕ, n = 2^j) →
    ∀ f : ℤ[X], f.Monic → 4 ≤ f.natDegree → f.natDegree ≤ n / 2 →
    n < 10*f.natDegree^2*16^f.natDegree →
    (∀ i < f.natDegree, 2 ∣ f.coeff i ∧
      (f.coeff i).natAbs < f.natDegree.choose i * 16^(f.natDegree-i)) →
    0 < f.coeff 0 → (f.coeff 0).natAbs + 2 ≤ 16^f.natDegree →
    (16^f.natDegree)^n ≤ (4096*(n+1)^2)^f.natDegree * (f.coeff 0).natAbs^n →
    f.coeff 0 ∣ ((n.centralBinom^2 / (n+1) : ℕ) : ℤ) →
    f.eval 16 ∣ (2*(n:ℤ)+1)^2 * ((n.centralBinom^2 / (n+1) : ℕ) : ℤ) →
    ∃ p : ℕ, 2 ≤ p ∧ ¬ f.map (Int.castRingHom (ZMod p)) ∣
      (∑ i ∈ range (n+1), C (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ℤ) * X^i).map
        (Int.castRingHom (ZMod p))

theorem main : H1 → H2 → H3 → OMA.R_OeisA115257_conjecture_R1.H2 := by
  intro two three large n hn hp g _ degree small div
  obtain ⟨f,hf,deg,box,pos,lim,prod,cutoff,df⟩ := reciprocal_box true n hn g degree div
  have size : f.natDegree ≤ n / 2 := by
    rw [deg,← degree_family true n]
    exact small
  rw [← deg] at degree
  let a (j : ℕ) : ℤ := ((j.centralBinom^2 / (j+1) : ℕ) : ℤ)
  let R := ∑ i ∈ range (n+1), C (a (n-i)) * X^i
  change f ∣ R at df
  have md (p : ℕ) : f.map (Int.castRingHom (ZMod p)) ∣ R.map (Int.castRingHom (ZMod p)) := by
    obtain ⟨g,e⟩ := df
    exact ⟨g.map _,by rw [e,Polynomial.map_mul]⟩
  by_cases d2 : f.natDegree = 2
  · rw [d2] at cutoff
    obtain ⟨p,_,_,no⟩ := two n (by omega) cutoff f hf d2 box pos
    exact no (md p)
  by_cases d3 : f.natDegree = 3
  · rw [d3] at cutoff
    obtain ⟨p,_,_,no⟩ := three n (by omega) cutoff f hf d3 box pos
    exact no (md p)
  have atzero : f.coeff 0 ∣ a n := by
    have d : f.coeff 0 ∣ R.coeff 0 := by
      obtain ⟨g,e⟩ := df
      rw [e,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero,eval_mul]
      exact dvd_mul_right _ _
    dsimp only [R] at d
    rw [coeff_revInt] at d
    simpa using d
  have at16 : f.eval 16 ∣ (2*(n:ℤ)+1)^2 * a n := by
    rw [show (2*(n:ℤ)+1)^2 * a n = R.eval 16 from (endpoint_Q n).symm]
    obtain ⟨g,e⟩ := df
    rw [e,eval_mul]
    exact dvd_mul_right _ _
  obtain ⟨p,_,no⟩ := large n hn hp f hf (by omega) size cutoff box pos lim prod atzero at16
  exact no (md p)

end OMA.R_OeisA115257_conjecture_R1_H2_R3
