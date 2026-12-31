import OMAStatements.S_arxiv_2603_00344
open OMA.S_arxiv_2603_00344

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/arxiv-2603.00344.R1.lean (via LTS Wiki)
/-!
For the proposed cost A, t in the defining supremum is a tilt of
the size of finite bushes. Its generating function is the smallest
fixed point of z ↦ exp(t) f(z). The two probabilistic inputs are
a scale comparison for good loops and the cost of a long decorated
line with a positive test function. The expected limit is 3 A^(2/3)/2.
-/

namespace OMA.R_arxiv_2603_00344_R1
open OMA.S_arxiv_2603_00344 Finset Filter MeasureTheory
open scoped ENNReal Topology Classical

/-- Sum over scales and optimize the combined return and obstruction costs. -/
def H1 : Prop := ∀ t R : ℕ → ℝ, Tendsto t atTop atTop → ∀ u : ℝ, 0 < u →
    (∃ G : ℝ → ℕ → ℝ, (∀ n, G 0 n = R n) ∧
    (∀ a : ℝ, 0 < a → ∀ᶠ n in atTop, G a n ≤ Real.exp (-(a^2/2) * t n)) ∧
    ∀ a b : ℝ, 0 ≤ a → a < b → ∀ᶠ n in atTop,
      G a n ≤ G b n + Real.exp (-(a^2/2 + u^3/b) * t n)) →
    ∀ b : ℝ, b < 3*u^2/2 → ∀ᶠ n in atTop, R n ≤ Real.exp (-b * t n)

/-- A finite nonnegative subsolution gives a return estimate by reversibility. -/
def H2 : Prop := ∀ μ : PMF ℕ, ∀ n : ℕ, ∀ L B : ℝ, 0 < L → 0 < B →
    ∀ E : Set Offspring, MeasurableSet E → E ⊆ {o | survives o} →
    (∀ o ∈ E, ∃ (S : Finset Vertex) (w : Vertex → ℝ),
      [] ∈ S ∧ w [] = 1 ∧ (∀ v ∈ S, present o v ∧ 0 ≤ w v) ∧
      (∀ v ∈ S, L * (neighbors o v).card * w v ≤ ∑ j ∈ neighbors o v ∩ S, w j) ∧
      (∑ v ∈ S, (neighbors o v).card * (w v)^2) ≤ B) →
    (treeLaw μ E).toReal / (treeLaw μ {o | survives o}).toReal *
      (L^(2*n)/B) ≤ annealedReturn μ (2*n)

/-- Upper estimate through loops avoiding capped forward messages.
Use scale h proportional to a divided by the cube root of time. -/
def H3 : Prop := ∀ μ : PMF ℕ,
    (∑' k : ℕ, (k : ℝ≥0∞) * μ k) < ⊤ → 1 < (∑' k : ℕ, (k : ℝ≥0∞) * μ k) →
    (μ 0 ≠ 0 ∨ μ 1 ≠ 0) →
    let f (z : ℝ) := ∑' k : ℕ, (μ k).toReal * z^k
    let g (z : ℝ) := ∑' k : ℕ, (μ k).toReal * k * z^(k-1)
    let A := ∫ x in Set.Ici (0:ℝ), sSup {t : ℝ | 0 ≤ t ∧ ∃ z : ℝ, 0 ≤ z ∧ z < 1 ∧
      Real.exp t * f z ≤ z ∧ Real.exp ((1+x^2)*t) * g z ≤ 1}
    0 < A ∧ ∀ u : ℝ, 0 < u → u^3 < A →
    let R (n : ℕ) := annealedReturn μ (2*n)
    let t (n : ℕ) := (2 * (n:ℝ))^((1:ℝ)/3)
    ∃ G : ℝ → ℕ → ℝ, (∀ n, G 0 n = R n) ∧
    (∀ a : ℝ, 0 < a → ∀ᶠ n in atTop, G a n ≤ Real.exp (-(a^2/2) * t n)) ∧
    ∀ a b : ℝ, 0 ≤ a → a < b → ∀ᶠ n in atTop,
      G a n ≤ G b n + Real.exp (-(a^2/2 + u^3/b) * t n)

/-- Survival probability of a decorated line and a subsolution supported
on the line and its finite side trees. -/
def H4 : Prop := ∀ μ : PMF ℕ,
    (∑' k : ℕ, (k : ℝ≥0∞) * μ k) < ⊤ → 1 < (∑' k : ℕ, (k : ℝ≥0∞) * μ k) →
    (μ 0 ≠ 0 ∨ μ 1 ≠ 0) →
    let f (z : ℝ) := ∑' k : ℕ, (μ k).toReal * z^k
    let g (z : ℝ) := ∑' k : ℕ, (μ k).toReal * k * z^(k-1)
    let A := ∫ x in Set.Ici (0:ℝ), sSup {t : ℝ | 0 ≤ t ∧ ∃ z : ℝ, 0 ≤ z ∧ z < 1 ∧
      Real.exp t * f z ≤ z ∧ Real.exp ((1+x^2)*t) * g z ≤ 1}
    ∀ u : ℝ, 0 < u → u^3 = A → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop,
    let t := (2 * (n:ℝ))^((1:ℝ)/3)
    ∃ (E : Set Offspring) (L B : ℝ), MeasurableSet E ∧ E ⊆ {o | survives o} ∧
    0 < L ∧ 0 < B ∧ Real.exp (-(u^2+ε)*t) ≤
      (treeLaw μ E).toReal / (treeLaw μ {o | survives o}).toReal ∧
    B ≤ Real.exp (ε*t) ∧ Real.exp (-(u^2/2+ε)*t) ≤ L^(2*n) ∧
    ∀ o ∈ E, ∃ (S : Finset Vertex) (w : Vertex → ℝ),
      [] ∈ S ∧ w [] = 1 ∧ (∀ v ∈ S, present o v ∧ 0 ≤ w v) ∧
      (∀ v ∈ S, L * (neighbors o v).card * w v ≤ ∑ j ∈ neighbors o v ∩ S, w j) ∧
      (∑ v ∈ S, (neighbors o v).card * (w v)^2) ≤ B

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2603_00344.main := by
  intro grid test upper lower μ hm hs h01
  let f (z : ℝ) := ∑' k : ℕ, (μ k).toReal * z^k
  let g (z : ℝ) := ∑' k : ℕ, (μ k).toReal * k * z^(k-1)
  let A := ∫ x in Set.Ici (0:ℝ), sSup {t : ℝ | 0 ≤ t ∧ ∃ z : ℝ, 0 ≤ z ∧ z < 1 ∧
      Real.exp t * f z ≤ z ∧ Real.exp ((1+x^2)*t) * g z ≤ 1}
  obtain ⟨hA,hgrid⟩ := upper μ hm hs h01
  change 0 < A at hA
  let u := A ^ ((1:ℝ)/3)
  have hu : 0 < u := by unfold u; positivity
  have hc : u^3 = A := by
    unfold u
    rw [← Real.rpow_natCast,← Real.rpow_mul hA.le]
    norm_num
  let t (n : ℕ) := (2 * (n:ℝ))^((1:ℝ)/3)
  let R (n : ℕ) := annealedReturn μ (2*n)
  have ht : Tendsto t atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (show (0:ℝ) < 2 by norm_num))
  have hl (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop,
      Real.exp (-(3*u^2/2 + 3*ε) * t n) ≤ R n := by
    filter_upwards [lower μ hm hs h01 u hu hc ε he] with n hn
    obtain ⟨E,L,B,me,sub,hL,hB,hp,hb,hx,hw⟩ := hn
    have d := test μ n L B hL hB E me sub hw
    refine le_trans (le_of_eq ?_) (le_trans
      (mul_le_mul hp (div_le_div₀ (by positivity) hx hB hb) (by positivity)
        (hp.trans' (Real.exp_pos _).le)) d)
    rw [← Real.exp_sub,← Real.exp_add]
    unfold t
    congr 1
    ring
  refine ⟨3*u^2/2,by positivity,?_⟩
  change Tendsto (fun n => -Real.log (R n) / t n) atTop _
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨c,hc',hc''⟩ := exists_between hb
    have cont : Continuous (fun v : ℝ => 3*v^2/2) := by fun_prop
    obtain ⟨v,hv,hv',hv''⟩ := ((show ∀ᶠ v in 𝓝[<] u, v < u from self_mem_nhdsWithin) |>.and
      ((eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hu)).and
      (cont.continuousWithinAt.eventually (lt_mem_nhds hc'')))).exists
    have hv3 : v^3 < A := by rw [← hc]; exact pow_lt_pow_left₀ hv hv'.le (by decide)
    filter_upwards [grid t R ht v hv' (hgrid v hv' hv3) c hv'',
      hl 1 one_pos,ht.eventually (eventually_gt_atTop 0)] with n hn hpos ht'
    have r := Real.log_le_log ((Real.exp_pos _).trans_le hpos) hn
    rw [Real.log_exp] at r
    rw [lt_div_iff₀ ht']
    nlinarith
  · intro b hb
    obtain ⟨ε,hε,he⟩ := exists_between (show 0 < (b-3*u^2/2)/3 by linarith)
    filter_upwards [hl ε hε,ht.eventually (eventually_gt_atTop 0)] with n hn ht'
    have r := Real.log_le_log (Real.exp_pos _) hn
    rw [Real.log_exp] at r
    rw [div_lt_iff₀ ht']
    nlinarith [mul_lt_mul_of_pos_right (show 3*u^2/2+3*ε < b by linarith) ht']

end OMA.R_arxiv_2603_00344_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/arxiv-2603.00344.R1.H3.R1.lean (via LTS Wiki)
/-!
Positivity of the action integral. A strict subcritical tilt exists
at some point of the generating function. The derivative is bounded
away from zero on the feasible set, giving an integrable majorant.
-/

namespace OMA.R_arxiv_2603_00344_R1_H3_R1
open OMA.S_arxiv_2603_00344 Finset Filter MeasureTheory
open scoped ENNReal Topology Classical

/-- A strict generating function inequality and a derivative lower bound. -/
def H1 : Prop := ∀ μ : PMF ℕ,
    (∑' k : ℕ, (k : ℝ≥0∞) * μ k) < ⊤ → 1 < (∑' k : ℕ, (k : ℝ≥0∞) * μ k) →
    (μ 0 ≠ 0 ∨ μ 1 ≠ 0) →
    let f (z : ℝ) := ∑' k : ℕ, (μ k).toReal * z^k
    let g (z : ℝ) := ∑' k : ℕ, (μ k).toReal * k * z^(k-1)
    (∃ z : ℝ, 0 ≤ z ∧ z < 1 ∧ f z < z ∧ g z < 1) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℝ, 0 ≤ z → z < 1 → f z ≤ z → c ≤ g z

/-- The pointwise tilt has positive integral by comparison with the
integrable Cauchy kernel. -/
def H2 : Prop := ∀ f g : ℝ → ℝ, (∀ z : ℝ, 0 ≤ z → 0 ≤ f z) →
    ((∃ z : ℝ, 0 ≤ z ∧ z < 1 ∧ f z < z ∧ g z < 1) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℝ, 0 ≤ z → z < 1 → f z ≤ z → c ≤ g z) →
    0 < ∫ x in Set.Ici (0:ℝ), sSup {t : ℝ | 0 ≤ t ∧ ∃ z : ℝ, 0 ≤ z ∧ z < 1 ∧
      Real.exp t * f z ≤ z ∧ Real.exp ((1+x^2)*t) * g z ≤ 1}

/-- Comparison for loops surviving the first scale but failing the next one. -/
def H3 : Prop := ∀ μ : PMF ℕ,
    (∑' k : ℕ, (k : ℝ≥0∞) * μ k) < ⊤ → 1 < (∑' k : ℕ, (k : ℝ≥0∞) * μ k) →
    (μ 0 ≠ 0 ∨ μ 1 ≠ 0) →
    let f (z : ℝ) := ∑' k : ℕ, (μ k).toReal * z^k
    let g (z : ℝ) := ∑' k : ℕ, (μ k).toReal * k * z^(k-1)
    let A := ∫ x in Set.Ici (0:ℝ), sSup {t : ℝ | 0 ≤ t ∧ ∃ z : ℝ, 0 ≤ z ∧ z < 1 ∧
      Real.exp t * f z ≤ z ∧ Real.exp ((1+x^2)*t) * g z ≤ 1}
    0 < A → ∀ u : ℝ, 0 < u → u^3 < A →
    let R (n : ℕ) := annealedReturn μ (2*n)
    let t (n : ℕ) := (2 * (n:ℝ))^((1:ℝ)/3)
    ∃ G : ℝ → ℕ → ℝ, (∀ n, G 0 n = R n) ∧
    (∀ a : ℝ, 0 < a → ∀ᶠ n in atTop, G a n ≤ Real.exp (-(a^2/2) * t n)) ∧
    ∀ a b : ℝ, 0 ≤ a → a < b → ∀ᶠ n in atTop,
      G a n ≤ G b n + Real.exp (-(a^2/2 + u^3/b) * t n)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2603_00344_R1.H3 := by
  intro pgf action loops μ hm hs h01 f g A
  have pos : 0 < A := action f g (fun z hz => tsum_nonneg fun k => by positivity) (pgf μ hm hs h01)
  exact ⟨pos,loops μ hm hs h01 pos⟩

end OMA.R_arxiv_2603_00344_R1_H3_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/arxiv-2603.00344.R1.H4.R1.lean (via LTS Wiki)
namespace OMA.R_arxiv_2603_00344_R1_H4_R1
open OMA.S_arxiv_2603_00344 Finset Filter MeasureTheory
open scoped ENNReal Topology Classical

/-- Absorb the polynomial energy and the exact power of the test value. -/
def H2 : Prop := ∀ u ε C : ℝ, 0 < u → 0 < ε → 0 < C →
    ∀ᶠ n : ℕ in atTop,
    let t := (2 * (n:ℝ))^((1:ℝ)/3)
    let L := 1 - u^2 / (2*t^2)
    0 < t ∧ 0 < L ∧ C*t ≤ Real.exp (ε*t) ∧ Real.exp (-(u^2/2+ε)*t) ≤ L^(2*n)

end OMA.R_arxiv_2603_00344_R1_H4_R1


namespace GW

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/arxiv-2603.00344.R1.H1.lean (via LTS Wiki)
open OMA.S_arxiv_2603_00344 Finset Filter MeasureTheory
open scoped ENNReal Topology Classical

theorem gridBound : OMA.R_arxiv_2603_00344_R1.H1 := by
  rintro t R ht u hu ⟨G,h0,he,hg⟩ b hb
  obtain ⟨c,hbc,hc⟩ := exists_between hb
  obtain ⟨m,hm⟩ := exists_nat_gt (4*u^2 / (3*u^2/2-c))
  have hm0 : 0 < (m:ℝ) := lt_trans (div_pos (by positivity) (by linarith)) hm
  let d := 2*u/m
  have hd : 0 < d := by unfold d; positivity
  have md : (m:ℝ)*d = 2*u := by unfold d; field_simp
  have hs : 2*u*d < 3*u^2/2-c := by
    unfold d
    rw [← mul_div_assoc,div_lt_iff₀ hm0]
    nlinarith [(div_lt_iff₀ (show 0 < 3*u^2/2-c by linarith)).mp hm]
  have cost (x : ℝ) (hx : 0 ≤ x) (h : x+d ≤ 2*u) :
      c ≤ x^2/2 + u^3/(x+d) := by
    have hz : 0 < x+d := by positivity
    have hv : 3*u^2/2 ≤ (x+d)^2/2 + u^3/(x+d) := by
      rw [← sub_le_iff_le_add',le_div_iff₀ hz]
      nlinarith [mul_nonneg (sq_nonneg (x+d-u)) (by positivity : 0 ≤ x+d+2*u)]
    nlinarith [mul_le_mul_of_nonneg_right h hd.le]
  have sum (k : ℕ) (hk : k ≤ m) : ∀ᶠ n in atTop,
      R n ≤ G ((k:ℝ)*d) n + k * Real.exp (-c * t n) := by
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      have h : (k:ℝ)*d + d ≤ 2*u := by
        rw [← md,← add_one_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hd.le
      filter_upwards [ih (by omega),hg (k*d) (k*d+d) (by positivity) (by linarith),
        ht.eventually (eventually_gt_atTop 0)] with n hn hstep hpos
      have hbnd := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (cost (k*d) (by positivity) h)) hpos.le)
      push_cast
      rw [add_one_mul]
      linarith
  filter_upwards [sum m le_rfl,he (2*u) (by positivity),
    ht.eventually (eventually_gt_atTop (Real.log (1+m)/(c-b))),
    ht.eventually (eventually_gt_atTop 0)] with n hn hlast hlarge hpos
  rw [md] at hn
  have hv := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (show -((2*u)^2/2) ≤ -c by nlinarith) hpos.le)
  calc
    R n ≤ (1+m) * Real.exp (-c*t n) := by linarith
    _ ≤ _ := by
      rw [← Real.exp_log (by positivity : (0:ℝ) < 1+m),← Real.exp_add,Real.exp_le_exp]
      nlinarith [(div_lt_iff₀ (sub_pos.mpr hbc)).mp hlarge]


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/arxiv-2603.00344.R1.H2.lean (via LTS Wiki)
section
open OMA.S_arxiv_2603_00344 Finset MeasureTheory

private theorem return_range (o : Offspring) (n : ℕ) (v : Vertex) :
    0 ≤ returnFrom o n v ∧ returnFrom o n v ≤ 1 := by
  induction n generalizing v with
  | zero =>
    rw [returnFrom]
    split_ifs <;> simp
  | succ n ih =>
    rw [returnFrom]
    exact ⟨div_nonneg (sum_nonneg fun j _ => (ih j).1) (by positivity), div_le_one_of_le₀
      ((sum_le_card_nsmul _ _ 1 fun j _ => (ih j).2).trans (by simp)) (by positivity)⟩

private theorem return_meas (n : ℕ) (v : Vertex) :
    Measurable (fun o => returnFrom o n v) := by
  induction n generalizing v with
  | zero => simp [returnFrom]
  | succ n ih =>
    let S (k : ℕ) : Finset Vertex :=
      let ch := (range k).image (fun j => j :: v)
      match v with
      | [] => ch
      | _ :: p => insert p ch
    let g (p : Offspring × ℕ) := (∑ j ∈ S p.2, returnFrom p.1 n j) / ((S p.2).card:ℝ)
    have h : Measurable g := measurable_from_prod_countable_left fun k =>
      (Finset.measurable_sum (S k) fun j _ => ih j).div_const ((S k).card:ℝ)
    exact h.comp (measurable_id.prodMk (measurable_pi_apply v))

private theorem adjacent (o : Offspring) {v j : Vertex} (h : present o v)
    (hj : j ∈ neighbors o v) : present o j ∧ v ∈ neighbors o j := by
  rcases v with _ | ⟨i, p⟩ <;> simp [neighbors] at hj
  · obtain ⟨i, hi, rfl⟩ := hj
    exact ⟨⟨h, hi⟩, by simp [neighbors]⟩
  obtain rfl | ⟨k, hk, rfl⟩ := hj
  · exact ⟨h.1, by cases j <;> simp [neighbors, h.2]⟩
  exact ⟨⟨h, hk⟩, by simp [neighbors]⟩

private theorem step_eq (o : Offspring) (n : ℕ) (v : Vertex) :
    (neighbors o v).card * returnFrom o (n+1) v = ∑ j ∈ neighbors o v, returnFrom o n j := by
  rw [returnFrom]
  exact mul_div_cancel_of_imp' fun h => by simp_all

private theorem interchange (o : Offspring) (S T : Finset Vertex)
    (hs : ∀ v ∈ S, present o v) (ht : ∀ v ∈ T, present o v) (f g : Vertex → ℝ) :
    ∑ v ∈ S, f v * ∑ j ∈ neighbors o v ∩ T, g j =
    ∑ j ∈ T, (∑ v ∈ neighbors o j ∩ S, f v) * g j := by
  simp_rw [mul_sum, sum_mul]
  exact sum_comm' fun v j => by
    simp only [mem_inter]
    exact ⟨fun ⟨a, b, c⟩ => ⟨⟨(adjacent o (hs v a) b).2, a⟩, c⟩,
      fun ⟨⟨a, b⟩, c⟩ => ⟨b, (adjacent o (ht j c) a).2, c⟩⟩

private theorem return_energy (o : Offspring) (n m : ℕ) (S : Finset Vertex)
    (hs : ∀ v ∈ S, present o v) :
    ∑ v ∈ S, (neighbors o v).card * returnFrom o n v * returnFrom o m v ≤
      (neighbors o []).card * returnFrom o (n+m) [] := by
  induction n generalizing m S with
  | zero =>
    simp only [returnFrom,zero_add,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,sum_ite_eq']
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (by positivity) (return_range _ _ _).1
  | succ n ih =>
    let T := S.biUnion (neighbors o)
    have ht (j) (hj : j ∈ T) : present o j := by
      obtain ⟨v,hv,he⟩ := mem_biUnion.mp hj
      exact (adjacent o (hs v hv) he).1
    rw [add_right_comm]
    refine ((sum_congr rfl fun v hv => ?_).trans (interchange o S T hs ht (returnFrom o m)
      (returnFrom o n))).trans_le ((sum_le_sum fun j _ => ?_).trans (ih (m+1) T ht))
    · have sub : neighbors o v ⊆ T := fun j hj => mem_biUnion.mpr ⟨v,hv,hj⟩
      rw [step_eq,inter_eq_left.mpr sub,mul_comm]
    · rw [mul_right_comm,step_eq]
      exact mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg inter_subset_left
        fun v _ _ => (return_range _ _ _).1) (return_range _ _ _).1

theorem energyBound : OMA.R_arxiv_2603_00344_R1.H2 := by
  intro μ n L B hL hB E me hE he
  let P := treeLaw μ
  have : IsProbabilityMeasure P := by unfold P treeLaw; infer_instance
  have hi : Integrable (fun o => returnFrom o (2*n) []) P :=
    .of_bound (return_meas _ _).aestronglyMeasurable 1 (ae_of_all _ fun o =>
      (Real.norm_of_nonneg (return_range _ _ _).1).trans_le (return_range _ _ _).2)
  rw [div_mul_eq_mul_div, mul_comm]
  refine div_le_div_of_nonneg_right ((setIntegral_ge_of_const_le_real me (measure_ne_top _ _)
    (fun o ho => ?_) hi.integrableOn).trans (setIntegral_mono_set hi.integrableOn
    (ae_of_all _ fun o => (return_range _ _ _).1) (ae_of_all _ hE))) (by positivity)
  obtain ⟨S,w,hr,h0,hs,hw,hm⟩ := he o ho
  let d (v) : ℝ := (neighbors o v).card
  have hd (v) : 0 ≤ d v := Nat.cast_nonneg _
  have hroot : 1 ≤ d [] := by
    obtain ⟨_|⟨i,_|_⟩,hv,hp⟩ := hE ho 1 <;> simp at hv
    exact Nat.one_le_cast.2 (card_pos.2 ⟨_, mem_image_of_mem _ (mem_range.2 hp.2)⟩)
  have pr (v) (hv : v ∈ S) := (hs v hv).1
  have a (k : ℕ) : d [] * L^k ≤ ∑ v ∈ S, d v * returnFrom o k v * w v := by
    induction k with
    | zero => simp [returnFrom,ite_mul,mul_ite,hr,h0]
    | succ k ih =>
      rw [pow_succ,← mul_assoc]
      refine (mul_le_mul_of_nonneg_right ih hL.le).trans ?_
      rw [sum_mul]
      refine (sum_le_sum fun v hv => ?_).trans ((interchange o S S pr pr (returnFrom o k)
        w).trans_le (sum_le_sum fun v hv => ?_))
      · exact Eq.trans_le (by unfold d; ring)
          (mul_le_mul_of_nonneg_left (hw v hv) (return_range _ _ _).1)
      · unfold d
        rw [step_eq]
        exact mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg inter_subset_left
          fun i _ _ => (return_range _ _ _).1) (hs v hv).2
  rw [two_mul, div_le_iff₀ hB]
  refine (le_mul_of_one_le_left (by positivity) hroot).trans
    (le_of_mul_le_mul_left ?_ (one_pos.trans_le hroot))
  calc d [] * (d [] * L^(n+n)) = (d [] * L^n)^2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (a n) 2
    _ ≤ _ := sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun v _ => mul_nonneg (mul_nonneg (hd v)
        (return_range o n v).1) (return_range o n v).1) (fun v _ => mul_nonneg (hd v)
        (sq_nonneg (w v))) fun v _ => le_of_eq (by ring)
    _ ≤ d [] * returnFrom o (n+n) [] * B := mul_le_mul (return_energy o n n S pr) hm
        (sum_nonneg fun v _ => mul_nonneg (hd v) (sq_nonneg _))
        (mul_nonneg (hd _) (return_range _ _ _).1)
    _ = _ := mul_assoc ..

end


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/arxiv-2603.00344.R1.H3.R1.H1.lean (via LTS Wiki)
open OMA.S_arxiv_2603_00344 Finset Filter MeasureTheory
open scoped ENNReal Topology Classical

private theorem secant (w z : ℝ) (hz : 0 ≤ z) (hw : z ≤ w) (k : ℕ) :
    k * z^(k-1) * (w-z) ≤ w^k-z^k := by
  rw [← geom_sum₂_mul]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hw)
  calc
    _ = ∑ _i ∈ range k, z^(k-1) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      have := mem_range.mp hi
      conv_lhs => rw [show k-1=i+(k-1-i) by omega,pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz hw i) (by positivity)

theorem strictTilt : OMA.R_arxiv_2603_00344_R1_H3_R1.H1 := by
  intro μ hm hs h01 f g
  let a (k : ℕ) := (μ k).toReal
  have ha (k) : 0 ≤ a k := ENNReal.toReal_nonneg
  have hsum : Summable a := ENNReal.summable_toReal (by rw [μ.tsum_coe]; norm_num)
  have he : ∑' k, a k = 1 := by
    unfold a
    rw [← ENNReal.tsum_toReal_eq μ.apply_ne_top,μ.tsum_coe,ENNReal.toReal_one]
  have hmean : Summable (fun k : ℕ => a k * k) := by
    simpa only [a,ENNReal.toReal_mul,ENNReal.toReal_natCast,mul_comm] using
      ENNReal.summable_toReal hm.ne
  have em : 1 < ∑' k : ℕ, a k * k := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hm.ne).mpr hs
    rw [ENNReal.tsum_toReal_eq (fun k => ENNReal.mul_ne_top (by finiteness)
      (μ.apply_ne_top k))] at this
    simpa only [a,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_one,mul_comm] using this
  have sf (x : ℝ) (hx : 0 ≤ x) (h1 : x ≤ 1) : Summable (fun k => a k * x^k) :=
    .of_nonneg_of_le (fun k => by have := ha k; positivity)
      (fun k => mul_le_of_le_one_right (ha k) (pow_le_one₀ hx h1)) hsum
  have sg (x : ℝ) (hx : 0 ≤ x) (h1 : x ≤ 1) :
      Summable (fun k : ℕ => a k * k * x^(k-1)) :=
    .of_nonneg_of_le (fun k => by have := ha k; positivity)
      (fun k => mul_le_of_le_one_right (mul_nonneg (ha k) (by positivity))
        (pow_le_one₀ hx h1)) hmean
  constructor
  · obtain ⟨S,hS⟩ := (hmean.hasSum.eventually_const_lt em).exists
    let l (x : ℝ) := ∑ k ∈ S, a k * ∑ i ∈ range k, x^i
    have l1 : 1 < l 1 := by simpa [l] using hS
    have cl : Continuous l := by unfold l; fun_prop
    obtain ⟨w,hw,h0,hl⟩ := ((show ∀ᶠ x in 𝓝[<] (1:ℝ), x < 1 from self_mem_nhdsWithin).and
      ((eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)).and
      (cl.continuousWithinAt.eventually_const_lt l1))).exists
    have fw : f w < w := by
      have h : l w * (1-w) ≤ 1 - f w := by
        have ht := (hsum.sub (sf w h0.le hw.le)).sum_le_tsum S
          (fun k _ => sub_nonneg.mpr (mul_le_of_le_one_right (ha k) (pow_le_one₀ h0.le hw.le)))
        rw [hsum.tsum_sub (sf w h0.le hw.le),he] at ht
        unfold l
        rw [sum_mul]
        refine le_trans (le_of_eq ?_) ht
        apply sum_congr rfl
        intro k _
        rw [mul_assoc,geom_sum_mul_neg]
        ring
      nlinarith
    have cont : ContinuousOn f (Set.Icc 0 w) := by
      apply continuousOn_tsum (f := fun k x => a k * x^k) (fun _ => by fun_prop) hsum
      intro k x hx
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (ha k) (pow_nonneg hx.1 k))]
      exact mul_le_of_le_one_right (ha k) (pow_le_one₀ hx.1 (hx.2.trans hw.le))
    have f0 : 0 ≤ f 0 := tsum_nonneg fun k => by positivity
    obtain ⟨z,hz,hval⟩ := intermediate_value_Icc h0.le (continuousOn_id.sub cont)
      (show (w-f w)/2 ∈ Set.Icc (id 0-f 0) (id w-f w) from by simp only [id,Set.mem_Icc]; constructor <;> linarith)
    change z - f z = _ at hval
    have zw : z < w := hz.2.lt_of_ne (by intro eq; subst z; linarith)
    refine ⟨z,hz.1,zw.trans hw,by linarith,?_⟩
    have h : g z * (w-z) ≤ f w - f z := by
      have gz := sg z hz.1 (zw.trans hw).le
      have fz := sf z hz.1 (zw.trans hw).le
      have sw := sf w h0.le hw.le
      change (∑' k : ℕ, a k * k * z^(k-1)) * (w-z) ≤
        (∑' k, a k * w^k) - ∑' k, a k * z^k
      rw [← gz.tsum_mul_right,← sw.tsum_sub fz]
      apply (gz.mul_right _).tsum_le_tsum _ (sw.sub fz)
      intro k
      have r := mul_le_mul_of_nonneg_left (secant w z hz.1 zw.le k) (ha k)
      simpa only [mul_assoc,mul_sub] using r
    nlinarith
  · rcases h01 with h0 | h1
    · obtain ⟨k,hk⟩ : ∃ k : ℕ, 0 < a k * k := by
        by_contra! h
        have : (∑' j : ℕ, a j * j) ≤ 0 := tsum_nonpos h
        linarith
      have hpos := ENNReal.toReal_pos h0 (μ.apply_ne_top _)
      refine ⟨a k * k * (a 0)^(k-1),mul_pos hk (pow_pos hpos _),?_⟩
      intro z hz h1 hf
      have le : a 0 ≤ z := by
        refine le_trans ?_ hf
        simpa [f,a] using (sf z hz h1.le).le_tsum 0 (fun i _ => mul_nonneg (ha i) (pow_nonneg hz _))
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha 0) le _) hk.le).trans
        ((sg z hz h1.le).le_tsum k (fun i _ => by have := ha i; positivity))
    · refine ⟨a 1,ENNReal.toReal_pos h1 (μ.apply_ne_top _),?_⟩
      intro z hz h1 _
      simpa [a,g] using (sg z hz h1.le).le_tsum 1 (fun i _ => by have := ha i; positivity)


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/arxiv-2603.00344.R1.H3.R1.H2.lean (via LTS Wiki)
open OMA.S_arxiv_2603_00344 Finset Filter MeasureTheory
open scoped ENNReal Topology Classical

theorem positiveAction : OMA.R_arxiv_2603_00344_R1_H3_R1.H2 := by
  rintro f g hf ⟨⟨z,hz,hz1,hf',hg'⟩,c,hc,hl⟩
  let S (x : ℝ) := {t : ℝ | 0 ≤ t ∧ ∃ w : ℝ, 0 ≤ w ∧ w < 1 ∧
    Real.exp t * f w ≤ w ∧ Real.exp ((1+x^2)*t) * g w ≤ 1}
  let θ (x : ℝ) := sSup (S x)
  have ex (x : ℝ) : ∃ t ∈ S x, 0 < t := by
    have hu : Continuous (fun t => Real.exp t * f z) := by fun_prop
    have hv : Continuous (fun t => Real.exp ((1+x^2)*t) * g z) := by fun_prop
    have a : ∀ᶠ t in 𝓝[>] (0:ℝ), Real.exp t * f z < z :=
      hu.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hf'))
    have b : ∀ᶠ t in 𝓝[>] (0:ℝ), Real.exp ((1+x^2)*t) * g z < 1 :=
      hv.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hg'))
    obtain ⟨t,ht,hu,hv⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
      (a.and b)).exists
    exact ⟨t,⟨ht.le,z,hz,hz1,hu.le,hv.le⟩,ht⟩
  have ne (x) : (S x).Nonempty := (ex x).imp fun _ h => h.1
  have ub (x : ℝ) : Real.log (1/c) * (1+x^2)⁻¹ ∈ upperBounds (S x) := by
    rintro t ⟨ht,w,hw,hw1,h1,h2⟩
    have lw := hl w hw hw1 ((le_mul_of_one_le_left (hf w hw)
      (Real.one_le_exp_iff.mpr ht)).trans h1)
    have r := Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ hc).mpr
      ((mul_le_mul_of_nonneg_left lw (Real.exp_pos _).le).trans h2))
    rw [Real.log_exp,mul_comm] at r
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact r
  have bd (x) : BddAbove (S x) := ⟨_,ub x⟩
  have pos (x) : 0 < θ x := by
    obtain ⟨t,ht,hp⟩ := ex x
    exact hp.trans_le (le_csSup (bd x) ht)
  have mono : Antitone (fun x : ℝ => θ (max x 0)) := by
    intro x y h
    apply csSup_le (ne _)
    rintro t ⟨ht,w,hw,hw1,h1,h2⟩
    apply le_csSup (bd _)
    refine ⟨ht,w,hw,hw1,h1,?_⟩
    have lw := hl w hw hw1 ((le_mul_of_one_le_left (hf w hw)
      (Real.one_le_exp_iff.mpr ht)).trans h1)
    exact le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (add_le_add_right
        (pow_le_pow_left₀ (le_max_right x 0) (max_le_max_right _ h) 2) _) ht)) (hc.le.trans lw)) h2
  have mθ : Measurable θ := by
    have e : θ = fun x => θ (max |x| 0) := by
      funext x
      simp [θ,S,sq_abs]
    exact e.symm ▸ mono.measurable.comp measurable_abs
  have int : Integrable θ volume := by
    apply (integrable_inv_one_add_sq.const_mul (Real.log (1/c))).mono' mθ.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_pos (pos x)]
    exact csSup_le (ne _) (ub x)
  apply (integral_pos_iff_support_of_nonneg (fun x => (pos x).le)
    (int.integrableOn (s := Set.Ici 0))).mpr
  rw [show Function.support θ = Set.univ from Set.eq_univ_of_forall (fun x => (pos x).ne'),
    Measure.restrict_apply_univ,Real.volume_Ici]
  exact ENNReal.zero_lt_top


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/arxiv-2603.00344.R1.H4.R1.H2.lean (via LTS Wiki)
open OMA.S_arxiv_2603_00344 Finset Filter MeasureTheory
open scoped ENNReal Topology Classical

theorem scaleBound : OMA.R_arxiv_2603_00344_R1_H4_R1.H2 := by
  intro u ε C hu he hc
  let T (n : ℕ) := (2 * (n:ℝ))^((1:ℝ)/3)
  let a := u^2/2
  have ha : 0 < a := by unfold a; positivity
  have ht : Tendsto T atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (show (0:ℝ) < 2 by norm_num))
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (2*C/ε^2)),
    ht.eventually (eventually_ge_atTop (a*(a+ε)/ε))] with n ht hc' ha'
  let t := T n
  have h : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hcub : t^3 = 2 * (n:ℝ) := by
    unfold t T
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
    norm_num
  have h' : a*(a+ε) ≤ ε*t^2 := by
    have := (div_le_iff₀ he).mp ha'
    change a*(a+ε) ≤ t*ε at this
    nlinarith [mul_le_mul_of_nonneg_right (show t ≤ t^2 by nlinarith [show 1 ≤ t from ht]) he.le]
  let L := 1 - u^2 / (2*t^2)
  have heq : L = 1 - a/t^2 := by unfold L a; ring
  have hl : Real.exp (-((a+ε)/t^2)) ≤ L := by
    rw [Real.exp_neg,heq]
    apply (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr
    have hsub : 0 ≤ 1 - a/t^2 := sub_nonneg.mpr
      ((div_le_iff₀ (by positivity)).mpr (by nlinarith))
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hsub)
    field_simp
    nlinarith
  refine ⟨h,(Real.exp_pos _).trans_le hl,?_,?_⟩
  · have c := (div_le_iff₀ (by positivity)).mp hc'
    change 2*C ≤ t*ε^2 at c
    change C*t ≤ Real.exp (ε*t)
    apply le_trans _ (Real.quadratic_le_exp_of_nonneg (by positivity))
    nlinarith [mul_le_mul_of_nonneg_right c h.le]
  · change Real.exp (-(a+ε)*t) ≤ L^(2*n)
    apply le_trans _ (pow_le_pow_left₀ (Real.exp_pos _).le hl _)
    rw [← Real.exp_nat_mul]
    push_cast
    rw [← hcub]
    apply le_of_eq
    congr 1
    field_simp


end GW
open OMA.S_arxiv_2603_00344 Finset Filter MeasureTheory
open scoped ENNReal Topology Classical

namespace GW

def child (j : ℕ) (o : Offspring) : Offspring := fun v => o (v ++ [j])

lemma child_meas (j : ℕ) : Measurable (child j) :=
  measurable_pi_lambda _ fun v => measurable_pi_apply (v ++ [j])

lemma child_present (o : Offspring) (j : ℕ) (v : Vertex) :
    present o (v ++ [j]) ↔ j < o [] ∧ present (child j o) v := by
  induction v with
  | nil => simp [present]
  | cons k v ih =>
    simp only [List.cons_append, present, ih, and_assoc, child]

def fork (k : ℕ) (E : ℕ → Set Offspring) : Set Offspring :=
  {o | o [] = k ∧ ∀ i ∈ range k, child i o ∈ E i}

lemma fork_meas {k : ℕ} {E : ℕ → Set Offspring}
    (he : ∀ i ∈ range k, MeasurableSet (E i)) : MeasurableSet (fork k E) := by
  have e : fork k E = {o : Offspring | o [] = k} ∩ ⋂ i ∈ range k, child i ⁻¹' E i := by
    ext o
    simp [fork]
  rw [e]
  exact (measurableSet_eq_fun (measurable_pi_apply _) measurable_const).inter
    (MeasurableSet.biInter (Set.to_countable _)
      fun i hi => (he i hi).preimage (child_meas i))

lemma fork_prob (μ : PMF ℕ) (k : ℕ) (E : ℕ → Set Offspring)
    (he : ∀ i ∈ range k, MeasurableSet (E i)) :
    treeLaw μ (fork k E) = μ k * ∏ i ∈ range k, treeLaw μ (E i) := by
  have : IsProbabilityMeasure (treeLaw μ) := by unfold treeLaw; infer_instance
  let f : ℕ × Vertex → Vertex := fun p =>
    if p = (k, []) then [] else p.2 ++ [p.1]
  have inj : Function.Injective f := by
    rintro ⟨i,v⟩ ⟨j,w⟩ h
    unfold f at h
    split_ifs at h with h1 h2 h3
    · exact h1.trans h2.symm
    · simp at h
    · simp at h
    · have a := congrArg List.reverse h
      simp at a
      simp [a]
  let F (o : Offspring) (i : ℕ) (v : Vertex) := o (f (i,v))
  have mf : Measurable F := measurable_pi_lambda _ fun i =>
    measurable_pi_lambda _ fun v => measurable_pi_apply _
  have mapF : (treeLaw μ).map F = Measure.infinitePi (fun _ : ℕ => treeLaw μ) := by
    let g (o : Offspring) (p : ℕ × Vertex) := o (f p)
    have mg : Measurable g := measurable_pi_lambda _ fun p => measurable_pi_apply _
    change (treeLaw μ).map ((MeasurableEquiv.curry ℕ Vertex ℕ) ∘ g) = _
    rw [← Measure.map_map (MeasurableEquiv.measurable _) mg]
    have eq : (treeLaw μ).map g = Measure.infinitePi (fun _ : ℕ × Vertex => μ.toMeasure) :=
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Vertex => μ.toMeasure) inj
    rw [eq]
    exact Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : Vertex) => μ.toMeasure)
  let R := {o : Offspring | o [] = k}
  have mr : MeasurableSet R := measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  have pr : treeLaw μ R = μ k := by
    have h := congrArg (fun ν : Measure ℕ => ν {k})
      (Measure.infinitePi_map_eval (fun _ : Vertex => μ.toMeasure) [])
    change Measure.infinitePi (fun _ : Vertex => μ.toMeasure) ((fun o : Offspring => o []) ⁻¹' {k}) = μ k
    simpa only [Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton μ k (measurableSet_singleton _)] using h
  let A (i : ℕ) := if i = k then R else E i
  have ma : ∀ i ∈ insert k (range k), MeasurableSet (A i) := by
    intro i hi
    unfold A
    split_ifs with h
    · exact mr
    · exact he _ ((mem_insert.mp hi).resolve_left h)
  have e : fork k E = F ⁻¹' Set.pi (↑(insert k (range k)) : Set ℕ) A := by
    ext o
    have aux (i : ℕ) (hi : i ∈ range k) : F o i ∈ A i ↔ child i o ∈ E i := by
      have ne := (mem_range.mp hi).ne
      simp [F, A, f, ne]
      rfl
    simp only [fork, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, mem_coe, mem_insert,
      forall_eq_or_imp]
    rw [show A k = R from if_pos rfl]
    exact and_congr (by simp [R, F, f]) (forall_congr' fun i => forall_congr' fun hi => (aux i hi).symm)
  rw [e, ← Measure.map_apply mf (MeasurableSet.pi (Set.to_countable _) ma), mapF,
    Measure.infinitePi_pi _ ma, prod_insert (by simp), show A k = R from if_pos rfl, pr]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  rw [show A i = E i from if_neg (mem_range.mp hi).ne]


lemma fork_real (μ : PMF ℕ) (k : ℕ) (E : ℕ → Set Offspring)
    (he : ∀ i ∈ range k, MeasurableSet (E i)) :
    (treeLaw μ).real (fork k E) = (μ k).toReal * ∏ i ∈ range k, (treeLaw μ).real (E i) := by
  simp only [Measure.real, fork_prob μ k E he, ENNReal.toReal_mul, ENNReal.toReal_prod]

def dead (d : ℕ) : Set Offspring := {o | ¬ ∃ v : Vertex, v.length = d ∧ present o v}

lemma dead_zero : dead 0 = ∅ := by
  ext o
  simp [dead, present]

lemma dead_step (d : ℕ) : dead (d+1) = ⋃ k, fork k (fun _ => dead d) := by
  ext o
  rw [Set.mem_iUnion]
  constructor
  · intro hd
    refine ⟨o [], rfl, ?_⟩
    intro i hi h
    obtain ⟨v,hv,hp⟩ := h
    exact hd ⟨v ++ [i], by simp [hv], (child_present o i v).2 ⟨mem_range.mp hi, hp⟩⟩
  · rintro ⟨k,hk,h⟩ ⟨v,hv,hp⟩
    induction v using List.reverseRecOn with
    | nil => simp at hv
    | append_singleton v i _ =>
      obtain ⟨hi,hp⟩ := (child_present o i v).1 hp
      exact h i (mem_range.mpr (hk ▸ hi)) ⟨v, by simpa using hv, hp⟩

lemma dead_meas (d : ℕ) : MeasurableSet (dead d) := by
  induction d with
  | zero => rw [dead_zero]; exact MeasurableSet.empty
  | succ d ih =>
    rw [dead_step]
    exact MeasurableSet.iUnion fun _ => fork_meas fun _ _ => ih

lemma dead_mono : Monotone dead := by
  apply monotone_nat_of_le_succ
  rintro d o h ⟨_ | ⟨i,v⟩,hv,hp⟩
  · simp at hv
  exact h ⟨v, by simpa using hv, hp.1⟩

lemma live_eq : {o | survives o} = (⋃ d, dead d)ᶜ := by
  ext o
  simp [survives, dead]

lemma live_meas : MeasurableSet {o | survives o} := by
  rw [live_eq]
  exact (MeasurableSet.iUnion dead_meas).compl

lemma dead_prob (μ : PMF ℕ) (d : ℕ) :
    treeLaw μ (dead (d+1)) = ∑' k : ℕ, μ k * (treeLaw μ (dead d))^k := by
  rw [dead_step, measure_iUnion]
  · apply tsum_congr
    intro k
    rw [fork_prob _ _ _ (fun _ _ => dead_meas _)]
    simp
  · intro i j hij
    exact Set.disjoint_left.mpr fun o hi hj => hij (hi.1.symm.trans hj.1)
  · exact fun _ => fork_meas fun _ _ => dead_meas _

lemma live_pos_of_tilt (μ : PMF ℕ) (z : ℝ) (hz : 0 ≤ z) (hz1 : z < 1)
    (hf : (∑' k : ℕ, (μ k).toReal * z^k) < z) :
    0 < (treeLaw μ).real {o | survives o} := by
  have : IsProbabilityMeasure (treeLaw μ) := by unfold treeLaw; infer_instance
  have hsum : Summable (fun k : ℕ => (μ k).toReal * z^k) :=
    .of_nonneg_of_le (fun k => by positivity)
      (fun k => mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hz hz1.le))
      (ENNReal.summable_toReal (by rw [μ.tsum_coe]; norm_num))
  have h (d : ℕ) : (treeLaw μ).real (dead d) ≤ z := by
    induction d with
    | zero => simpa [dead_zero] using hz
    | succ d ih =>
      have htop (k : ℕ) : μ k * treeLaw μ (dead d)^k ≠ ⊤ :=
        ENNReal.mul_ne_top (μ.apply_ne_top k) (ENNReal.pow_ne_top (measure_ne_top _ _))
      have hs := ENNReal.summable_toReal (show (∑' k, μ k * treeLaw μ (dead d)^k) ≠ ⊤ by
        rw [← dead_prob]; exact measure_ne_top _ _)
      rw [Measure.real, dead_prob, ENNReal.tsum_toReal_eq htop]
      refine (hs.tsum_le_tsum ?_ hsum).trans hf.le
      intro k
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg ih k)
        ENNReal.toReal_nonneg
  have h' : (treeLaw μ).real (⋃ d, dead d) ≤ z := by
    apply le_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_iUnion_atTop (μ := treeLaw μ) dead_mono))
    exact Eventually.of_forall h
  rw [live_eq, measureReal_compl (MeasurableSet.iUnion dead_meas), probReal_univ]
  exact sub_pos.mpr (h'.trans_lt hz1)


lemma survives_of_child (o : Offspring) (i : ℕ) (hi : i < o [])
    (h : survives (child i o)) : survives o := by
  intro d
  cases d with
  | zero => exact ⟨[],rfl,trivial⟩
  | succ d =>
    obtain ⟨v,hv,hp⟩ := h d
    exact ⟨v ++ [i], by simp [hv], (child_present o i v).mpr ⟨hi,hp⟩⟩

lemma dies_of_children (o : Offspring)
    (h : ∀ i ∈ range (o []), ¬ survives (child i o)) : ¬ survives o := by
  have aux (i : ℕ) : ∃ d, i ∈ range (o []) → child i o ∈ dead d := by
    by_cases hi : i ∈ range (o [])
    · have a := h i hi
      rw [survives,not_forall] at a
      obtain ⟨d,hd⟩ := a
      exact ⟨d,fun _ => hd⟩
    exact ⟨0,fun hi' => (hi hi').elim⟩
  choose d hd using aux
  let n := (range (o [])).sup d
  have a : o ∈ dead (n+1) := by
    rw [dead_step]
    exact Set.mem_iUnion.mpr ⟨o [],rfl,fun i hi => dead_mono
      (le_sup (f := d) hi) (hd i hi)⟩
  exact fun hs => a (hs _)

lemma child_survival (o : Offspring) :
    survives o ↔ ∃ i ∈ range (o []), survives (child i o) := by
  constructor
  · intro h
    by_contra! h'
    exact dies_of_children o h' h
  · rintro ⟨i,hi,hs⟩
    exact survives_of_child o i (mem_range.mp hi) hs

def par (w : Vertex → ℝ) : Vertex → ℝ
  | [] => 1
  | _ :: v => w v

def Cert (o : Offspring) (L r B : ℝ) : Prop :=
  ∃ (S : Finset Vertex) (w : Vertex → ℝ),
    [] ∈ S ∧ w [] = r ∧
    (∀ v ∈ S, present o v ∧ 0 ≤ w v ∧
      L * ((o v : ℝ) + 1) * w v ≤ par w v + ∑ j ∈ range (o v), w (j :: v)) ∧
    (∀ v, v ∉ S → w v = 0) ∧ (∑ v ∈ S, ((o v : ℝ) + 1) * (w v)^2) ≤ B

lemma Cert.increase {o : Offspring} {L r B D : ℝ}
    (c : Cert o L r B) (h : B ≤ D) : Cert o L r D := by
  obtain ⟨S,w,a,b,e,f,g⟩ := c
  exact ⟨S,w,a,b,e,f,g.trans h⟩

lemma Cert.zero (o : Offspring) (L : ℝ) : Cert o L 0 0 := by
  refine ⟨{[]}, fun _ => 0, by simp, rfl, ?_, fun _ _ => rfl, by simp⟩
  simp [par,present]

lemma snoc_inj (i : ℕ) : Function.Injective (fun v : Vertex => v ++ [i]) :=
  fun _ _ h => List.append_cancel_right h

lemma Cert.fork {o : Offspring} {L r B : ℝ} {a b : ℕ → ℝ}
    (hr : 0 ≤ r)
    (hs : ∀ i ∈ range (o []), Cert (child i o) L (a i) (b i))
    (hL : L * ((o [] : ℝ)+1) * r ≤ 1 + ∑ i ∈ range (o []), r * a i)
    (hb : ((o [] : ℝ)+1) * r^2 + r^2 * (∑ i ∈ range (o []), b i) ≤ B) :
    Cert o L r B := by
  let k := o []
  choose! S w h0 ha hm hz he using hs
  let T (i : ℕ) := (S i).image (fun v => v ++ [i])
  let U := (range k).biUnion T
  let W (v : Vertex) : ℝ :=
    match v.reverse with
    | [] => r
    | i :: t => if i < k then r * w i t.reverse else 0
  have W0 : W [] = r := by simp [W]
  have Wi (i : ℕ) (hi : i ∈ range k) (v : Vertex) :
      W (v ++ [i]) = r * w i v := by simp [W, mem_range.mp hi]
  have hp (i : ℕ) (hi : i ∈ range k) (v : Vertex) :
      par W (v ++ [i]) = r * par (w i) v := by
    cases v with
    | nil => simp [par, W0]
    | cons j v => exact Wi i hi v
  have hn : [] ∉ U := by simp [U,T]
  refine ⟨insert [] U, W, mem_insert_self .., W0, ?_, ?_, ?_⟩
  · intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · refine ⟨trivial,W0.symm ▸ hr,?_⟩
      rw [W0, par]
      refine hL.trans (le_of_eq (congrArg (1 + ·) (sum_congr rfl ?_)))
      intro i hi
      rw [show [i] = [] ++ [i] by rfl, Wi i hi [], ha i hi]
    · obtain ⟨i,hi,hv⟩ := mem_biUnion.mp hv
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
      obtain ⟨hpres,hw,hc⟩ := hm i hi u hu
      rw [Wi i hi, hp i hi]
      refine ⟨(child_present _ _ _).mpr ⟨mem_range.mp hi, hpres⟩, mul_nonneg hr hw, ?_⟩
      change L * (((child i o) u : ℝ) + 1) * (r * w i u) ≤
        r * par (w i) u + ∑ j ∈ range (child i o u), W ((j :: u) ++ [i])
      simp_rw [Wi i hi, ← mul_sum, ← mul_add]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hc hr
  · intro v hv
    induction v using List.reverseRecOn with
    | nil => exact (hv (mem_insert_self ..)).elim
    | append_singleton v i _ =>
      by_cases h : i < k
      · have hi := mem_range.mpr h
        have hn : v ∉ S i := fun a => hv (mem_insert_of_mem
          (mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ a⟩))
        rw [Wi i hi, hz i hi v hn, mul_zero]
      · simp [W,h]
  · have hd : Set.PairwiseDisjoint (↑(range k) : Set ℕ) T := by
      intro i _ j _ hij
      apply Finset.disjoint_left.mpr
      intro v hi hj
      obtain ⟨x,_,rfl⟩ := mem_image.mp hi
      obtain ⟨y,_,eq⟩ := mem_image.mp hj
      have h := congrArg List.reverse eq
      simp at h
      exact hij h.1.symm
    rw [sum_insert hn, W0, sum_biUnion hd]
    apply le_trans _ hb
    refine add_le_add le_rfl ?_
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    unfold T
    rw [sum_image (snoc_inj i).injOn]
    apply le_trans _ (mul_le_mul_of_nonneg_left (he i hi) (sq_nonneg r))
    rw [mul_sum]
    refine le_of_eq (sum_congr rfl fun v _ => ?_)
    rw [Wi i hi, mul_pow, mul_left_comm]
    rfl

lemma parent_out (o : Offspring) (i : ℕ) (v : Vertex) :
    v ∉ (range (o (i :: v))).image (fun j => j :: i :: v) := by
  intro h
  obtain ⟨j,_,eq⟩ := mem_image.mp h
  have := congrArg List.length eq
  simp at this
  omega

lemma kids_inj (v : Vertex) : Function.Injective (fun j : ℕ => j :: v) := by
  intro i j h
  exact (List.cons.inj h).1

lemma Cert.test {o : Offspring} {L r B : ℝ}
    (c : Cert o L r B) (hr : 1 ≤ r) (hL : 1 ≤ L*r) :
    ∃ (S : Finset Vertex) (w : Vertex → ℝ),
      [] ∈ S ∧ w [] = 1 ∧ (∀ v ∈ S, present o v ∧ 0 ≤ w v) ∧
      (∀ v ∈ S, L * (neighbors o v).card * w v ≤ ∑ j ∈ neighbors o v ∩ S, w j) ∧
      (∑ v ∈ S, (neighbors o v).card * (w v)^2) ≤ B := by
  obtain ⟨S,w,hs,hw,ha,hz,he⟩ := c
  have hrp : 0 < r := zero_lt_one.trans_le hr
  refine ⟨S,fun v => w v / r,hs,by simp [hw,hrp.ne'],?_,?_,?_⟩
  · exact fun v hv => ⟨(ha v hv).1,div_nonneg (ha v hv).2.1 hrp.le⟩
  · intro v hv
    have eq : ∑ j ∈ neighbors o v ∩ S, w j = ∑ j ∈ neighbors o v, w j :=
      sum_subset inter_subset_left fun j _ h => hz j (fun h' =>
        h (mem_inter.mpr ⟨by assumption,h'⟩))
    rw [← sum_div, eq, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hrp.le
    have hh := (ha v hv).2.2
    cases v with
    | nil =>
      simp only [neighbors,card_image_of_injective _ (kids_inj _),card_range,
        sum_image (kids_inj _).injOn,hw]
      rw [par,hw] at hh
      nlinarith
    | cons i v =>
      simp only [neighbors,card_insert_of_notMem (parent_out o i v),
        card_image_of_injective _ (kids_inj _),card_range,sum_insert (parent_out o i v),
        sum_image (kids_inj _).injOn,Nat.cast_add,Nat.cast_one]
      exact hh
  · apply le_trans _ he
    apply sum_le_sum
    intro v hv
    have deg : ((neighbors o v).card:ℝ) ≤ (o v:ℝ) + 1 := by
      cases v with
      | nil => simp [neighbors,card_image_of_injective _ (kids_inj _)]
      | cons i v => simp [neighbors,card_insert_of_notMem (parent_out o i v),card_image_of_injective _ (kids_inj _)]
    exact mul_le_mul deg (pow_le_pow_left₀ (div_nonneg (ha v hv).2.1 hrp.le)
      (div_le_self (ha v hv).2.1 hr) 2) (sq_nonneg _) (by positivity)

def node {k : ℕ} (E : Fin k → Set Offspring) : Set Offspring :=
  fork k (fun i => if h : i < k then E ⟨i,h⟩ else ∅)

lemma mem_node {k : ℕ} {E : Fin k → Set Offspring} {o : Offspring} :
    o ∈ node E ↔ o [] = k ∧ ∀ i : Fin k, child i o ∈ E i := by
  unfold node fork
  simp only [Set.mem_ofPred_eq,mem_range]
  refine and_congr_right fun _ => ⟨fun h i => ?_, fun h i hi => ?_⟩
  · simpa [i.isLt] using h i i.isLt
  · rw [dif_pos hi]
    exact h ⟨i,hi⟩

lemma node_meas {k : ℕ} (E : Fin k → Set Offspring)
    (he : ∀ i, MeasurableSet (E i)) : MeasurableSet (node E) := by
  refine fork_meas fun i hi => ?_
  rw [dif_pos (mem_range.mp hi)]
  exact he _

lemma node_prob (μ : PMF ℕ) {k : ℕ} (E : Fin k → Set Offspring)
    (he : ∀ i, MeasurableSet (E i)) :
    (treeLaw μ).real (node E) = (μ k).toReal * ∏ i, (treeLaw μ).real (E i) := by
  unfold node
  rw [fork_real, Finset.prod_fin_eq_prod_range]
  · congr 1
    exact prod_congr rfl fun i hi => by rw [dif_pos (mem_range.mp hi),dif_pos (mem_range.mp hi)]
  · intro i hi
    rw [dif_pos (mem_range.mp hi)]
    exact he _

lemma Cert.node {o : Offspring} {k : ℕ} (hk : o [] = k) {L r B : ℝ} (a b : Fin k → ℝ)
    (hr : 0 ≤ r)
    (hs : ∀ i : Fin k, Cert (child i o) L (a i) (b i))
    (hL : L * ((k : ℝ)+1) * r ≤ 1 + r * ∑ i, a i)
    (hb : ((k : ℝ)+1) * r^2 + r^2 * (∑ i, b i) ≤ B) :
    Cert o L r B := by
  refine Cert.fork (a := fun i => if hi : i < k then a ⟨i,hi⟩ else 0)
    (b := fun i => if hi : i < k then b ⟨i,hi⟩ else 0) hr ?_ ?_ ?_
  · rw [hk]
    intro i hi
    rw [dif_pos (mem_range.mp hi),dif_pos (mem_range.mp hi)]
    exact hs ⟨i,mem_range.mp hi⟩
  · rw [hk,← mul_sum,← Finset.sum_fin_eq_sum_range]
    exact hL
  · rw [hk,← Finset.sum_fin_eq_sum_range]
    exact hb

structure Bush where
  T : Type
  ft : Fintype T
  E : T → Set Offspring
  m : T → ℝ
  pos : ∀ i, 1 ≤ m i
  meas : ∀ i, MeasurableSet (E i)
  dis : ∀ o i j, o ∈ E i → o ∈ E j → i = j
  dead : ∀ i, ∀ o ∈ E i, ¬ survives o
  cert : ∀ i, ∃ B : ℝ, 0 ≤ B ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
    ∀ o ∈ E i, Cert o (1-h^2/2) (1+(m i-1/2)*h^2) B

instance (D : Bush) : Fintype D.T := D.ft

noncomputable def Bush.empty : Bush where
  T := Empty
  ft := inferInstance
  E := Empty.elim
  m := Empty.elim
  pos := fun i => i.elim
  meas := fun i => i.elim
  dis := fun _ i => i.elim
  dead := fun i => i.elim
  cert := fun i => i.elim

lemma side_ineq {k : ℕ} (m : Fin k → ℝ) (h : ℝ) :
    (1-h^2/2) * (k+1:ℝ) * (1+(1+(∑ i, m i)-1/2)*h^2) ≤
      1 + (1+(1+(∑ i, m i)-1/2)*h^2) * ∑ i, (1+(m i-1/2)*h^2) := by
  rw [sum_add_distrib, ← sum_mul, sum_sub_distrib]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  nlinarith only [sq_nonneg ((1/2+(∑ i, m i))*h^2)]

noncomputable def Bush.grow (D : Bush) (n : ℕ) : Bush where
  T := Σ k : Fin n, Fin k.val → D.T
  ft := inferInstance
  E := fun a => node (fun i => D.E (a.2 i))
  m := fun a => 1 + ∑ i, D.m (a.2 i)
  pos := by
    intro a
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => zero_le_one.trans (D.pos _))
  meas := fun a => node_meas _ fun _ => D.meas _
  dis := by
    rintro o ⟨k,a⟩ ⟨l,b⟩ ha hb
    obtain ⟨hk,ha⟩ := mem_node.mp ha
    obtain ⟨hl,hb⟩ := mem_node.mp hb
    have e : k = l := Fin.ext (hk.symm.trans hl)
    subst l
    have : a = b := funext fun i => D.dis _ _ _ (ha i) (hb i)
    rw [this]
  dead := by
    rintro ⟨k,a⟩ o ho
    obtain ⟨hk,ha⟩ := mem_node.mp ho
    apply dies_of_children
    rw [hk]
    intro j hj
    exact D.dead (a ⟨j,mem_range.mp hj⟩) _ (ha _)
  cert := by
    rintro ⟨k,a⟩
    choose b hb hc using D.cert
    let M := 1 + ∑ i, D.m (a i)
    have hM : 1 ≤ M := le_add_of_nonneg_right
      (sum_nonneg fun i _ => zero_le_one.trans (D.pos _))
    have sb : 0 ≤ ∑ i, b (a i) := sum_nonneg fun _ _ => hb _
    refine ⟨(k.val+1+(∑ i, b (a i)) : ℝ) * (1+M)^2,by positivity,?_⟩
    intro h hh h1 o ho
    obtain ⟨hk,ha⟩ := mem_node.mp ho
    have p : 0 ≤ 1+(M-1/2)*h^2 := by
      have : 0 ≤ M-1/2 := by linarith
      positivity
    refine Cert.node hk (fun i => 1+(D.m (a i)-1/2)*h^2) (fun i => b (a i))
      p (fun i => hc _ h hh h1 _ (ha i)) (side_ineq (fun i => D.m (a i)) h) ?_
    rw [mul_comm _ (∑ i, b (a i)), ← add_mul]
    have q : 1+(M-1/2)*h^2 ≤ 1+M := by
      have e := mul_le_of_le_one_right (show 0 ≤ M-1/2 by linarith) (pow_le_one₀ hh.le h1 (n := 2))
      linarith
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p q 2) (by positivity)

noncomputable def Bush.tilt (D : Bush) (μ : PMF ℕ) (t : ℝ) : ℝ :=
  ∑ i, (treeLaw μ).real (D.E i) * Real.exp (t * D.m i)

lemma Bush.tilt_grow (D : Bush) (n : ℕ) (μ : PMF ℕ) (t : ℝ) :
    (D.grow n).tilt μ t =
      Real.exp t * ∑ k ∈ range n, (μ k).toReal * (D.tilt μ t)^k := by
  change (∑ a : Σ k : Fin n, Fin k.val → D.T,
    (treeLaw μ).real (node (fun i => D.E (a.2 i))) *
      Real.exp (t * (1+ ∑ i, D.m (a.2 i)))) = _
  rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range, mul_sum]
  apply sum_congr rfl
  intro k _
  unfold Bush.tilt
  rw [Fintype.sum_pow, mul_sum, mul_sum]
  apply sum_congr rfl
  intro a _
  rw [node_prob _ _ (fun _ => D.meas _),prod_mul_distrib,mul_add, mul_one,
    Real.exp_add, mul_sum, Real.exp_sum]
  ring

abbrev Letter (D : Bush) (n : ℕ) := Σ k : Fin n, Fin (k.val+1) × (Fin k.val → D.T)

namespace Letter

variable {D : Bush} {n : ℕ}

def event (a : Letter D n) (E : Set Offspring) : Set Offspring :=
  node (a.2.1.insertNth (α := fun _ => Set Offspring) E (fun i => D.E (a.2.2 i)))

noncomputable def mass (a : Letter D n) : ℝ := 1 + ∑ i, D.m (a.2.2 i)

noncomputable def prob (μ : PMF ℕ) (a : Letter D n) : ℝ :=
  (μ (a.1.val+1)).toReal * ∏ i, (treeLaw μ).real (D.E (a.2.2 i))

lemma mass_ge (a : Letter D n) : 1 ≤ mass a :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => zero_le_one.trans (D.pos _))

lemma prob_nonneg (μ : PMF ℕ) (a : Letter D n) : 0 ≤ prob μ a :=
  mul_nonneg ENNReal.toReal_nonneg (prod_nonneg fun _ _ => measureReal_nonneg)

lemma mem {a : Letter D n} {E : Set Offspring} {o : Offspring} :
    o ∈ event a E ↔ o [] = a.1.val + 1 ∧ child a.2.1 o ∈ E ∧
      ∀ i, child (a.2.1.succAbove i) o ∈ D.E (a.2.2 i) := by
  unfold event
  rw [mem_node, a.2.1.forall_iff_succAbove]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

lemma measurable (a : Letter D n) {E : Set Offspring} (he : MeasurableSet E) :
    MeasurableSet (event a E) := by
  apply node_meas
  rw [a.2.1.forall_iff_succAbove]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  exact ⟨he,fun _ => D.meas _⟩

lemma prob_event (μ : PMF ℕ) (a : Letter D n) {E : Set Offspring} (he : MeasurableSet E) :
    (treeLaw μ).real (event a E) = prob μ a * (treeLaw μ).real E := by
  unfold event prob
  rw [node_prob, ← Fin.mul_prod_removeNth a.2.1]
  · simp only [Fin.removeNth, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    ring
  · rw [a.2.1.forall_iff_succAbove]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    exact ⟨he,fun _ => D.meas _⟩

lemma live {a : Letter D n} {E : Set Offspring} {o : Offspring}
    (he : E ⊆ {o | survives o}) (ho : o ∈ event a E) : survives o := by
  obtain ⟨hk,ha,_⟩ := mem.mp ho
  exact survives_of_child o a.2.1 (hk.symm ▸ a.2.1.isLt) (he ha)

lemma unique {a b : Letter D n} {E F : Set Offspring} {o : Offspring}
    (he : E ⊆ {o | survives o}) (ha : o ∈ event a E) (hb : o ∈ event b F) : a = b := by
  obtain ⟨k,i,u⟩ := a
  obtain ⟨l,j,v⟩ := b
  obtain ⟨hk,hi,hu⟩ := mem.mp ha
  obtain ⟨hl,hj,hv⟩ := mem.mp hb
  have e : k = l := Fin.ext (Nat.succ.inj (hk.symm.trans hl))
  subst l
  have e : i = j := by
    by_contra h
    obtain ⟨s,hs⟩ := Fin.exists_succAbove_eq h
    have c := hv s
    change child (j.succAbove s) o ∈ D.E (v s) at c
    rw [hs] at c
    exact D.dead _ _ c (he hi)
  subst j
  have e : u = v := funext fun s => D.dis _ _ _ (hu s) (hv s)
  rw [e]

lemma tilt_eq (D : Bush) (n : ℕ) (μ : PMF ℕ) (t x : ℝ) :
    (∑ a : Letter D n, prob μ a * Real.exp (t * (mass a + x^2))) =
      Real.exp ((1+x^2)*t) * ∑ k ∈ range n, (μ (k+1)).toReal * ((k:ℝ)+1) *
        (D.tilt μ t)^k := by
  rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range, mul_sum]
  apply sum_congr rfl
  intro k _
  rw [Fintype.sum_prod_type]
  change (∑ _ : Fin (k.val+1), ∑ a : Fin k.val → D.T,
    (μ (k.val+1)).toReal * (∏ i, (treeLaw μ).real (D.E (a i))) *
      Real.exp (t * (1+(∑ i, D.m (a i))+x^2))) = _
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  unfold Bush.tilt
  rw [Fintype.sum_pow, mul_sum, mul_sum, mul_sum]
  apply sum_congr rfl
  intro a _
  rw [prod_mul_distrib, show t * (1 + (∑ i, D.m (a i)) + x^2) =
    (1+x^2)*t + t*(∑ i, D.m (a i)) by ring, Real.exp_add, mul_sum, Real.exp_sum]
  ring

end Letter

noncomputable def advance (h m x : ℝ) : ℝ := x + h*(m+(max x 0)^2)

lemma advance_ge {h m x : ℝ} (hm : 1 ≤ m) (hh : 0 < h) : x+h ≤ advance h m x :=
  add_le_add le_rfl (le_mul_of_one_le_right hh.le (hm.trans (le_add_of_nonneg_right (sq_nonneg _))))

lemma advance_bound {h x : ℝ} {k : ℕ} (m : Fin k → ℝ)
    (hh : 0 < h) (hx : 0 ≤ 1-h*x) :
    (1-h^2/2) * (((k+1:ℕ):ℝ)+1) * (1-h*x) ≤
      1 + (1-h*x) * (max (1-h*advance h (1+∑ i, m i) x) 0 +
        ∑ i, (1+(m i-1/2)*h^2)) := by
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (le_max_left _ _) le_rfl) hx))
  rw [sum_add_distrib, ← sum_mul, sum_sub_distrib]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_one]
  unfold advance
  rcases le_total 0 x with z|z
  · rw [max_eq_left z]
    nlinarith only [mul_nonneg (pow_nonneg hh.le 3) (pow_nonneg z 3)]
  · rw [max_eq_right z]
    nlinarith only [mul_nonneg (sq_nonneg h) (sq_nonneg x)]

lemma letter_bound (D : Bush) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : Letter D n, ∀ (h x B : ℝ), 0 < h → h ≤ 1 → 0 ≤ 1-h*x →
    ∀ (E : Set Offspring) (o : Offspring), o ∈ Letter.event a E →
    (∀ z ∈ E, Cert z (1-h^2/2) (max (1-h*advance h (Letter.mass a) x) 0) B) →
    Cert o (1-h^2/2) (1-h*x) ((C+B)*(1-h*x)^2) := by
  choose b hb hc using D.cert
  let c (a : Letter D n) := (((a.1.val+1:ℕ):ℝ)+1) + ∑ i, b (a.2.2 i)
  have cp (a) : 0 ≤ c a :=
    add_nonneg (by positivity) (sum_nonneg fun _ _ => hb _)
  let C := 1 + ∑ a, c a
  have cs : 0 < C := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => cp _)
  refine ⟨C,cs,?_⟩
  intro a h x B hh h1 hx E o ho he
  obtain ⟨hk,hi,ht⟩ := Letter.mem.mp ho
  let r := max (1-h*advance h (Letter.mass a) x) 0
  let A := a.2.1.insertNth (α := fun _ => ℝ) r
    (fun i => 1+(D.m (a.2.2 i)-1/2)*h^2)
  let B' := a.2.1.insertNth (α := fun _ => ℝ) B (fun i => b (a.2.2 i))
  refine Cert.node hk A B' hx ?_ ?_ ?_
  · rw [a.2.1.forall_iff_succAbove]
    simp only [A, B', Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    exact ⟨he _ hi,fun i => hc _ h hh h1 _ (ht i)⟩
  · unfold A
    rw [Fin.sum_insertNth]
    exact advance_bound (fun i => D.m (a.2.2 i)) hh hx
  · unfold B'
    rw [Fin.sum_insertNth,mul_comm ((1-h*x)^2),← add_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have cl : c a ≤ C := le_trans (single_le_sum (f := c) (fun i _ => cp i) (mem_univ a))
      (le_add_of_nonneg_left zero_le_one)
    unfold c at cl
    linarith

def Live : Set Offspring := {o | survives o}

lemma path_event {μ : PMF ℕ} {D : Bush} {n : ℕ}
    {h C : ℝ} (hh : 0 < h) (hc : 0 < C)
    (join : ∀ a : Letter D n, ∀ (x B : ℝ), 0 ≤ 1-h*x →
      ∀ (E : Set Offspring) (o : Offspring), o ∈ Letter.event a E →
      (∀ z ∈ E, Cert z (1-h^2/2) (max (1-h*advance h (Letter.mass a) x) 0) B) →
      Cert o (1-h^2/2) (1-h*x) ((C+B)*(1-h*x)^2))
    (V : ℝ → ℝ) (pos : ∀ x, -h ≤ x → 0 ≤ V x)
    (step : ∀ x, -h ≤ x → h*x < 1 →
      1 ≤ ∑ a : Letter D n, Letter.prob μ a *
        Real.exp (V x - V (advance h (Letter.mass a) x)))
    (N : ℕ) (x : ℝ) (hx : -h ≤ x) (ht : 1 ≤ h*(x+N*h)) :
    ∃ E : Set Offspring, MeasurableSet E ∧ E ⊆ Live ∧
      Real.exp (-V x) * (treeLaw μ).real Live ≤ (treeLaw μ).real E ∧
      ∀ o ∈ E, Cert o (1-h^2/2) (max (1-h*x) 0)
        ((N:ℝ)*C*(max (1-h*x) 1)^2) := by
  have : IsProbabilityMeasure (treeLaw μ) := by unfold treeLaw; infer_instance
  induction N generalizing x with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at ht
    refine ⟨Live, live_meas, Set.Subset.rfl, mul_le_of_le_one_left measureReal_nonneg
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (pos x hx))),?_⟩
    intro o _
    rw [max_eq_right (sub_nonpos.mpr ht)]
    simpa using Cert.zero o (1-h^2/2)
  | succ N ih =>
    by_cases stop : 1 ≤ h*x
    · refine ⟨Live, live_meas, Set.Subset.rfl, mul_le_of_le_one_left measureReal_nonneg
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (pos x hx))),?_⟩
      intro o _
      rw [max_eq_right (sub_nonpos.mpr stop)]
      exact (Cert.zero o _).increase (by positivity)
    have ha (a : Letter D n) := advance_ge (x := x) (Letter.mass_ge a) hh
    have hy (a : Letter D n) : 0 ≤ advance h (Letter.mass a) x := by linarith [ha a]
    have ht' (a : Letter D n) : 1 ≤ h*(advance h (Letter.mass a) x + N*h) := by
      push_cast at ht
      apply ht.trans
      apply mul_le_mul_of_nonneg_left _ hh.le
      linarith [ha a]
    choose E me sub pr cert using
      fun a => ih _ ((neg_nonpos.mpr hh.le).trans (hy a)) (ht' a)
    let F (a : Letter D n) := Letter.event a (E a)
    have mf (a) : MeasurableSet (F a) := Letter.measurable a (me a)
    have dis : Pairwise (Function.onFun Disjoint F) :=
      fun _ _ ne => Set.disjoint_left.mpr fun _ ha hb => ne (Letter.unique (sub _) ha hb)
    refine ⟨⋃ a, F a, MeasurableSet.iUnion mf, ?_, ?_, ?_⟩
    · intro o ho
      obtain ⟨a,ha⟩ := Set.mem_iUnion.mp ho
      exact Letter.live (sub a) ha
    · rw [measureReal_iUnion_fintype dis mf]
      apply le_trans (le_mul_of_one_le_left (by positivity) (step x hx (lt_of_not_ge stop)))
      rw [sum_mul]
      apply sum_le_sum
      intro a _
      unfold F
      rw [Letter.prob_event _ _ (me a)]
      apply le_trans _ (mul_le_mul_of_nonneg_left (pr a) (Letter.prob_nonneg _ _))
      rw [← mul_assoc, mul_assoc (Letter.prob μ a), ← Real.exp_add,sub_eq_add_neg, add_right_comm (V x),add_neg_cancel,zero_add,mul_assoc]
    · intro o ho
      obtain ⟨a,ha⟩ := Set.mem_iUnion.mp ho
      have hx' := sub_nonneg.mpr (le_of_not_ge stop)
      rw [max_eq_left hx']
      have eq : max (1-h*advance h (Letter.mass a) x) 1 = 1 :=
        max_eq_right (sub_le_self _ (mul_nonneg hh.le (hy a)))
      apply (join a x (N*C) hx' (E a) o ha (fun z hz => by
        simpa only [eq, one_pow, mul_one] using cert a z hz)).increase
      rw [Nat.cast_succ, add_mul (N:ℝ) 1 C,one_mul,add_comm C]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx' (le_max_left _ _) 2) (by positivity)

noncomputable def f (μ : PMF ℕ) (z : ℝ) := ∑' k : ℕ, (μ k).toReal * z^k
noncomputable def g (μ : PMF ℕ) (z : ℝ) := ∑' k : ℕ, (μ k).toReal * k * z^(k-1)
def feasible (μ : PMF ℕ) (x : ℝ) : Set ℝ :=
  {t | 0 ≤ t ∧ ∃ z : ℝ, 0 ≤ z ∧ z < 1 ∧
    Real.exp t * f μ z ≤ z ∧ Real.exp ((1+x^2)*t) * g μ z ≤ 1}
noncomputable def theta (μ : PMF ℕ) (x : ℝ) : ℝ := sSup (feasible μ x)
noncomputable def action (μ : PMF ℕ) := ∫ x in Set.Ici (0:ℝ), theta μ x

noncomputable def dict : ℕ → Bush
  | 0 => Bush.empty
  | n+1 => (dict n).grow (n+1)

noncomputable def zeta (μ : PMF ℕ) (t : ℝ) (n : ℕ) := (dict n).tilt μ t
noncomputable def Q (μ : PMF ℕ) (n : ℕ) (t x : ℝ) :=
  ∑ a : Letter (dict n) n, Letter.prob μ a * Real.exp (t * (Letter.mass a + x^2))

lemma zeta_zero (μ : PMF ℕ) (t : ℝ) : zeta μ t 0 = 0 := by
  unfold zeta Bush.tilt
  have : IsEmpty (dict 0).T := inferInstanceAs (IsEmpty Empty)
  simp

lemma zeta_step (μ : PMF ℕ) (t : ℝ) (n : ℕ) :
    zeta μ t (n+1) = Real.exp t * ∑ k ∈ range (n+1), (μ k).toReal * (zeta μ t n)^k :=
  Bush.tilt_grow _ _ _ _

lemma zeta_nn (μ : PMF ℕ) (t : ℝ) (n : ℕ) : 0 ≤ zeta μ t n :=
  sum_nonneg fun _ _ => mul_nonneg measureReal_nonneg (Real.exp_pos _).le

lemma zeta_mono (μ : PMF ℕ) (t : ℝ) : Monotone (zeta μ t) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => rw [zeta_zero]; exact zeta_nn _ _ _
  | succ n ih =>
    rw [zeta_step μ t (n+1), zeta_step μ t n]
    rw [zeta_step μ t n] at ih
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos t).le
    refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zeta_nn _ _ _) ih i) ENNReal.toReal_nonneg) ?_
    rw [← zeta_step μ t n, sum_range_succ _ (n+1)]
    apply le_add_of_nonneg_right
    exact mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (zeta_nn _ _ _) _)

lemma Q_eq (μ : PMF ℕ) (n : ℕ) (t x : ℝ) :
    Q μ n t x = Real.exp ((1+x^2)*t) * ∑ k ∈ range n, (μ (k+1)).toReal * ((k:ℝ)+1) *
      (zeta μ t n)^k :=
  Letter.tilt_eq _ _ _ _ _

lemma Q_mono (μ : PMF ℕ) (t x : ℝ) : Monotone (fun n => Q μ n t x) := by
  intro i j hij
  simp only [Q_eq]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono hij)
    (fun k _ _ => mul_nonneg (by positivity) (pow_nonneg (zeta_nn _ _ _) _)))
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zeta_nn _ _ _) (zeta_mono μ t hij) k) (by positivity)

lemma Q_mono_t (μ : PMF ℕ) (n : ℕ) (x : ℝ) : Monotone (fun t => Q μ n t x) := by
  intro t s h
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h
      (add_nonneg (zero_le_one.trans (Letter.mass_ge a)) (sq_nonneg _))))
    (Letter.prob_nonneg μ a)

lemma Q_cont (μ : PMF ℕ) (n : ℕ) (t : ℝ) : Continuous (Q μ n t) := by
  unfold Q
  fun_prop

lemma pmf_summable (μ : PMF ℕ) : Summable (fun k => (μ k).toReal) :=
  ENNReal.summable_toReal (by rw [μ.tsum_coe]; norm_num)

lemma pmf_eq (μ : PMF ℕ) : ∑' k, (μ k).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq μ.apply_ne_top,μ.tsum_coe,ENNReal.toReal_one]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/arxiv-2603.00344.R1.H3.R1.H1.lean (via LTS Wiki)
lemma pmf_mean {μ : PMF ℕ} (hm : (∑' k : ℕ, (k : ℝ≥0∞) * μ k) < ⊤)
    (hs : 1 < (∑' k : ℕ, (k : ℝ≥0∞) * μ k)) :
    Summable (fun k : ℕ => (μ k).toReal * k) ∧ 1 < ∑' k : ℕ, (μ k).toReal * k := by
  constructor
  · simpa only [ENNReal.toReal_mul,ENNReal.toReal_natCast,mul_comm] using
      ENNReal.summable_toReal hm.ne
  · have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hm.ne).mpr hs
    rw [ENNReal.tsum_toReal_eq (fun k => ENNReal.mul_ne_top (by finiteness)
      (μ.apply_ne_top k))] at this
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_one,mul_comm] using this

lemma f_sum (μ : PMF ℕ) {z : ℝ} (hz : 0 ≤ z) (h1 : z ≤ 1) :
    HasSum (fun k => (μ k).toReal * z^k) (f μ z) :=
  (Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun k => mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hz h1))
    (pmf_summable μ)).hasSum

lemma g_sum {μ : PMF ℕ} (hm : Summable (fun k : ℕ => (μ k).toReal * k))
    {z : ℝ} (hz : 0 ≤ z) (h1 : z ≤ 1) :
    HasSum (fun k : ℕ => (μ (k+1)).toReal * ((k:ℝ)+1) * z^k) (g μ z) := by
  have a : Summable (fun k : ℕ => (μ k).toReal * k * z^(k-1)) :=
    .of_nonneg_of_le (fun k => by positivity) (fun k =>
      mul_le_of_le_one_right (by positivity) (pow_le_one₀ hz h1)) hm
  have e := (hasSum_nat_add_iff' 1).mpr a.hasSum
  simpa [g] using e

lemma Q_le_of_feasible {μ : PMF ℕ} (hm : Summable (fun k : ℕ => (μ k).toReal * k))
    {t x : ℝ} (ht : t ∈ feasible μ x) (n : ℕ) : Q μ n t x ≤ 1 := by
  obtain ⟨_,z,hz,h1,hf,hg⟩ := ht
  have h (j) : zeta μ t j ≤ z := by
    induction j with
    | zero => rwa [zeta_zero]
    | succ j ih =>
      rw [zeta_step]
      apply le_trans _ hf
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      refine le_trans (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zeta_nn _ _ _) ih k) ENNReal.toReal_nonneg) ?_
      exact (f_sum μ hz h1.le).summable.sum_le_tsum _ (fun _ _ => by positivity)
  rw [Q_eq]
  apply le_trans _ hg
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine le_trans (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zeta_nn _ _ _) (h n) k) (by positivity)) ?_
  exact ((g_sum hm hz h1.le).summable.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq
    (g_sum hm hz h1.le).tsum_eq

lemma feasible_of_Q_le {μ : PMF ℕ} (hm : Summable (fun k : ℕ => (μ k).toReal * k))
    (hs : 1 < ∑' k : ℕ, (μ k).toReal * k)
    {t x : ℝ} (ht : 0 < t) (hq : ∀ n, Q μ n t x ≤ 1) : t ∈ feasible μ x := by
  have gm : 1 < g μ 1 := by simpa [g] using hs
  obtain ⟨j,hj⟩ := ((g_sum hm zero_le_one le_rfl).tendsto_sum_nat.eventually_const_lt gm).exists
  have hle (i : ℕ) : zeta μ t i < 1 := by
    by_contra! hi
    let n := max j i
    have hi' : 1 ≤ zeta μ t n := hi.trans (zeta_mono μ t (le_max_right _ _))
    have a := hq n
    rw [Q_eq] at a
    apply hj.not_ge
    refine le_trans ?_ ((le_mul_of_one_le_left (sum_nonneg fun k _ =>
      mul_nonneg (by positivity) (pow_nonneg (zeta_nn _ _ _) _))
        (Real.one_le_exp_iff.mpr (by positivity))).trans a)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left j i))
      (fun k _ _ => mul_nonneg (by positivity) (pow_nonneg (zeta_nn _ _ _) _)))
    exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ zero_le_one hi' k) (by positivity)
  let z := ⨆ i, zeta μ t i
  have hlim : Tendsto (zeta μ t) atTop (𝓝 z) :=
    tendsto_atTop_ciSup (zeta_mono _ _) ⟨1,by rintro _ ⟨i,rfl⟩; exact (hle i).le⟩
  have hz : 0 ≤ z := ge_of_tendsto hlim (Eventually.of_forall (zeta_nn μ t))
  have hz1 : z ≤ 1 := le_of_tendsto hlim (Eventually.of_forall fun i => (hle i).le)
  have hf : Real.exp t * f μ z ≤ z := by
    apply le_of_tendsto ((f_sum μ hz hz1).tendsto_sum_nat.const_mul (Real.exp t))
    apply Eventually.of_forall
    intro k
    have c : Continuous (fun y : ℝ => Real.exp t * ∑ i ∈ range k, (μ i).toReal * y^i) := by
      fun_prop
    apply le_of_tendsto_of_tendsto (c.continuousAt.tendsto.comp hlim)
      (hlim.comp (tendsto_add_atTop_nat 1))
    filter_upwards [eventually_ge_atTop k] with n hn
    simp only [Function.comp_apply, zeta_step]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos t).le
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun i _ _ => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (zeta_nn _ _ _) _))
  have hzlt : z < 1 := by
    refine hz1.lt_of_ne ?_
    intro e
    have f1 : f μ 1 = 1 := by simpa [f] using pmf_eq μ
    rw [e,f1,mul_one] at hf
    exact (Real.one_lt_exp_iff.mpr ht).not_ge hf
  refine ⟨ht.le,z,hz,hzlt,hf,?_⟩
  apply le_of_tendsto ((g_sum hm hz hz1).tendsto_sum_nat.const_mul (Real.exp ((1+x^2)*t)))
  apply Eventually.of_forall
  intro k
  have c : Continuous (fun y : ℝ =>
      Real.exp ((1+x^2)*t) * ∑ i ∈ range k, (μ (i+1)).toReal * ((i:ℝ)+1) * y^i) := by
    fun_prop
  apply le_of_tendsto (c.continuousAt.tendsto.comp hlim)
  filter_upwards [eventually_ge_atTop k] with n hn
  apply le_trans _ (hq n)
  rw [Q_eq]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact sum_le_sum_of_subset_of_nonneg (range_mono hn)
    (fun i _ _ => mul_nonneg (by positivity) (pow_nonneg (zeta_nn _ _ _) _))

structure Law (μ : PMF ℕ) : Prop where
  summ : Summable (fun k : ℕ => (μ k).toReal * k)
  sup : 1 < ∑' k : ℕ, (μ k).toReal * k
  strict : ∃ z : ℝ, 0 ≤ z ∧ z < 1 ∧ f μ z < z ∧ g μ z < 1
  floorG : ∃ c : ℝ, 0 < c ∧ ∀ z : ℝ, 0 ≤ z → z < 1 → f μ z ≤ z → c ≤ g μ z

namespace Law

variable {μ : PMF ℕ}

lemma live (P : Law μ) : 0 < (treeLaw μ).real Live := by
  obtain ⟨z,hz,h1,hf,_⟩ := P.strict
  exact live_pos_of_tilt μ z hz h1 hf

lemma feas0 (P : Law μ) (x : ℝ) : 0 ∈ feasible μ x := by
  obtain ⟨z,hz,h1,hf,hg⟩ := P.strict
  exact ⟨le_rfl,z,hz,h1,by simpa using hf.le,by simpa using hg.le⟩

lemma feas_bdd (P : Law μ) (x : ℝ) : BddAbove (feasible μ x) := by
  obtain ⟨c,hc,hl⟩ := P.floorG
  refine ⟨Real.log (1/c),?_⟩
  rintro t ⟨ht,z,hz,h1,hf,hg⟩
  have gn := hl z hz h1 ((le_mul_of_one_le_left (show 0 ≤ f μ z from
    tsum_nonneg fun k => by positivity) (Real.one_le_exp_iff.mpr ht)).trans hf)
  rw [Real.le_log_iff_exp_le (by positivity),le_div_iff₀ hc]
  exact le_trans (mul_le_mul (Real.exp_le_exp.mpr
    (le_mul_of_one_le_left ht (le_add_of_nonneg_right (sq_nonneg x)))) gn hc.le
      (Real.exp_pos _).le) hg

lemma theta_nn (P : Law μ) (x : ℝ) : 0 ≤ theta μ x :=
  le_csSup (P.feas_bdd x) (P.feas0 x)

lemma above (P : Law μ) {x t : ℝ} (ht : theta μ x < t) : ∃ n, 1 < Q μ n t x := by
  by_contra! hn
  have h := feasible_of_Q_le P.summ P.sup ((P.theta_nn x).trans_lt ht) hn
  exact ht.not_ge (le_csSup (P.feas_bdd x) h)

lemma uniform (P : Law μ) :
    ∃ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n ≥ j, ∀ x : ℝ, 1 < Q μ n (C/(1+x^2)) x := by
  let t := theta μ 0 + 1
  obtain ⟨j,hj⟩ := P.above (show theta μ 0 < t by unfold t; linarith)
  let M := 1 + ∑ a : Letter (dict j) j, Letter.mass a
  have hm (a : Letter (dict j) j) := zero_le_one.trans (Letter.mass_ge a)
  have hp : 0 < M := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun a _ => hm a)
  have ht : 0 < t := add_pos_of_nonneg_of_pos (P.theta_nn _) one_pos
  refine ⟨j,t*M,mul_pos ht hp,?_⟩
  intro n hn x
  apply lt_of_lt_of_le hj
  apply le_trans _ (Q_mono μ _ x hn)
  apply sum_le_sum
  intro a _
  have le : Letter.mass a ≤ M :=
    (single_le_sum (f := Letter.mass) (fun i _ => hm i) (mem_univ a)).trans
      (le_add_of_nonneg_left zero_le_one)
  apply mul_le_mul_of_nonneg_left _ (Letter.prob_nonneg _ _)
  apply Real.exp_le_exp.mpr
  simp only [zero_pow (by decide : 2 ≠ 0),add_zero]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have mh := Letter.mass_ge a
  calc
    _ = t * (Letter.mass a * (1+x^2)) := by ring
    _ ≤ t * (M*(1+x^2)) := by gcongr
    _ ≤ _ := by rw [← mul_assoc]; gcongr

end Law

def exceed (μ : PMF ℕ) (n : ℕ) (x : ℝ) := {t : ℝ | 0 ≤ t ∧ 1 < Q μ n t x}
noncomputable def rho (μ : PMF ℕ) (n : ℕ) (x : ℝ) := sInf (exceed μ n x)

lemma exceed_bdd (μ : PMF ℕ) (n : ℕ) (x : ℝ) : BddBelow (exceed μ n x) :=
  ⟨0,fun _ ht => ht.1⟩

lemma rho_bounds {μ : PMF ℕ} (P : Law μ) {n : ℕ} {x c : ℝ} (hc : 0 ≤ c)
    (h : 1 < Q μ n c x) : theta μ x ≤ rho μ n x ∧ rho μ n x ≤ c ∧ 1 ≤ Q μ n (rho μ n x) x := by
  have a : c ∈ exceed μ n x := ⟨hc,h⟩
  have ne : (exceed μ n x).Nonempty := ⟨c,a⟩
  refine ⟨csSup_le ⟨0,P.feas0 _⟩ ?_, csInf_le (exceed_bdd _ _ _) a, ?_⟩
  · intro t ht
    apply le_csInf ne
    rintro s ⟨_,hs⟩
    exact le_of_not_gt fun hst => hs.not_ge ((Q_mono_t μ n x hst.le).trans
      (Q_le_of_feasible P.summ ht n))
  · have cl : IsClosed {t : ℝ | 1 ≤ Q μ n t x} :=
      isClosed_le continuous_const (by unfold Q; fun_prop)
    exact (closure_minimal (s := exceed μ n x) (fun t h => h.2.le) cl)
      (csInf_mem_closure ne (exceed_bdd _ _ _))

lemma rho_anti {μ : PMF ℕ} {n : ℕ} (hn : ∀ x, (exceed μ n x).Nonempty)
    {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) : rho μ n y ≤ rho μ n x := by
  apply le_csInf (hn x)
  rintro t ⟨ht,h⟩
  apply csInf_le (exceed_bdd _ _ _)
  refine ⟨ht,h.trans_le ?_⟩
  apply sum_le_sum
  intro a _
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (pow_le_pow_left₀ hx hy 2)) ht)) (Letter.prob_nonneg _ _)


noncomputable def q (n : ℕ) (z : ℝ) :=
  max (max (z/2-1) (z - (1+z^2)/((n:ℝ)+1))) 0

lemma q_pos (n : ℕ) (z : ℝ) : 0 ≤ q n z := le_max_right _ _

lemma q_le (n : ℕ) {z : ℝ} (hz : 0 ≤ z) : q n z ≤ z :=
  max_le (max_le (by linarith) (sub_le_self _ (by positivity))) hz

lemma q_lim {z : ℝ} (hz : 0 ≤ z) : Tendsto (fun n => q n z) atTop (𝓝 z) := by
  have h : Tendsto (fun n : ℕ => (1+z^2)/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun n : ℕ => z - (1+z^2)/((n:ℝ)+1)) atTop (𝓝 z) by
      simpa using (tendsto_const_nhds (x := z)).sub h)
    tendsto_const_nhds (fun _ => (le_max_right _ _).trans (le_max_left _ _)) (fun n => q_le n hz)

lemma Q_mono_x (μ : PMF ℕ) (n : ℕ) {t x y : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x)
    (hy : x ≤ y) : Q μ n t x ≤ Q μ n t y :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (pow_le_pow_left₀ hx hy 2)) ht))
      (Letter.prob_nonneg _ _)

lemma rho_integral {μ : PMF ℕ} (P : Law μ) {δ : ℝ} (hd : 0 < δ) :
    ∃ n : ℕ, ∃ w : ℝ → ℝ, IntegrableOn w (Set.Ici 0) ∧ (∀ z, 0 ≤ w z) ∧
      (∀ x : ℝ, 0 ≤ x → 1 ≤ Q μ n (rho μ n x) x ∧ ∀ z, q n z ≤ x → rho μ n x ≤ w z) ∧
      (∫ z in Set.Ici 0, w z) < action μ + δ := by
  obtain ⟨j,C,hC,hu⟩ := P.uniform
  have ne (n : ℕ) (hn : j ≤ n) (x) : (exceed μ n x).Nonempty :=
    ⟨C/(1+x^2),by positivity,hu n hn x⟩
  let w (n : ℕ) (z : ℝ) := rho μ n (q n z)
  have hw (n : ℕ) (hn : j ≤ n) (z : ℝ) :=
    rho_bounds P (by positivity) (hu n hn (q n z))
  have wn (n : ℕ) (hn : j ≤ n) (z : ℝ) : 0 ≤ w n z :=
    (P.theta_nn _).trans (hw n hn z).1
  have wm (n : ℕ) (hn : j ≤ n) : Measurable (w n) := by
    have am : Antitone (fun z : ℝ => rho μ n (max z 0)) :=
      fun _ _ h => rho_anti (ne n hn) (le_max_right _ _) (max_le_max_right 0 h)
    have a : Continuous (fun z : ℝ => max (z/2-1) (z - (1+z^2)/((n:ℝ)+1))) := by fun_prop
    exact am.measurable.comp a.measurable
  let b (z : ℝ) := 9*C * (1+z^2)⁻¹
  have bi : IntegrableOn b (Set.Ici 0) :=
    (integrable_inv_one_add_sq.const_mul (9*C)).integrableOn
  have bd (n : ℕ) (hn : j ≤ n) : ∀ᵐ z ∂volume.restrict (Set.Ici (0:ℝ)), ‖w n z‖ ≤ b z := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (wn n hn z)]
    refine (hw n hn z).2.1.trans ?_
    unfold b
    rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
    have a : z/2-1 ≤ q n z := (le_max_left _ _).trans (le_max_left _ _)
    have d := pow_le_pow_left₀ (show 0 ≤ z from hz) (show z ≤ 2*(q n z+1) by linarith) 2
    have u : 1+z^2 ≤ 9*(1+(q n z)^2) := by nlinarith [sq_nonneg (q n z-1)]
    nlinarith [mul_le_mul_of_nonneg_left u hC.le]
  have lim (z : ℝ) (hz : 0 ≤ z) : Tendsto (fun n => w n z) atTop (𝓝 (theta μ z)) := by
    apply tendsto_order.mpr
    constructor
    · intro t ht
      filter_upwards [eventually_ge_atTop j] with n hn
      apply ht.trans_le
      refine csSup_le ⟨0,P.feas0 _⟩ ?_
      intro u h
      apply le_csInf (ne n hn (q n z))
      rintro s ⟨hs,hQ⟩
      exact le_of_not_gt fun hsu => hQ.not_ge
        (((Q_mono_x μ n hs (q_pos _ _) (q_le n hz)).trans
          (Q_mono_t μ n z hsu.le)).trans (Q_le_of_feasible P.summ h n))
    · intro t ht
      obtain ⟨s,hs,st⟩ := exists_between ht
      obtain ⟨i,hi⟩ := P.above hs
      have lt := ((Q_cont μ i s).continuousAt.tendsto.comp (q_lim hz)).eventually_const_lt hi
      filter_upwards [lt,eventually_ge_atTop i] with n hn hin
      exact lt_of_le_of_lt (csInf_le (exceed_bdd μ n (q n z))
        ⟨(P.theta_nn _).trans hs.le,hn.trans_le (Q_mono μ s (q n z) hin)⟩) st
  have tend : Tendsto (fun n => ∫ z in Set.Ici (0:ℝ), w n z) atTop (𝓝 (action μ)) :=
    tendsto_integral_filter_of_dominated_convergence (F := w) (f := theta μ) b
      ((eventually_ge_atTop j).mono fun n hn => (wm n hn).aestronglyMeasurable)
      ((eventually_ge_atTop j).mono bd) bi
      ((ae_restrict_mem measurableSet_Ici).mono lim)
  obtain ⟨n,hn,hs⟩ := ((eventually_ge_atTop j).and
    (tend.eventually_lt_const (lt_add_of_pos_right (action μ) hd))).exists
  exact ⟨n,w n,bi.mono' (wm n hn).aestronglyMeasurable (bd n hn),
    wn n hn,fun x _ => ⟨(rho_bounds P (by positivity) (hu n hn x)).2.2,
      fun z hz => rho_anti (ne n hn) (q_pos n z) hz⟩,hs⟩

lemma q_bound {n : ℕ} {h x m z : ℝ}
    (hh : 0 < h) (hm : 1 ≤ m) (hx : -h ≤ x) (hu : h*x < 1)
    (hb : h*(1+m) ≤ 1/((n:ℝ)+1))
    (hz : z ∈ Set.Ico (x+h) (advance h m x+h)) : q n z ≤ max x 0 := by
  let d := 1/((n:ℝ)+1)
  have hd : d ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have h' : h ≤ d := (le_mul_of_one_le_right hh.le (by linarith : 1 ≤ 1+m)).trans hb
  let y := max x 0
  have hy : 0 ≤ y := le_max_right _ _
  have xy : x ≤ y := le_max_left _ _
  have hyz : y ≤ z := max_le (by linarith [hz.1]) (by linarith [hz.1])
  have hyh : h*y ≤ 1 := by
    unfold y
    rw [mul_max_of_nonneg _ _ hh.le]
    exact max_le hu.le (by simp)
  have zle : z ≤ x+h*(m+y^2)+h := hz.2.le
  refine max_le (max_le ?_ ?_) hy
  · change z/2-1 ≤ y
    nlinarith [mul_le_mul_of_nonneg_right hyh hy, hb.trans hd]
  · rw [div_eq_mul_one_div]
    change z-(1+z^2)*d ≤ y
    have aux := mul_le_mul (pow_le_pow_left₀ hy hyz 2) h' hh.le (sq_nonneg z)
    change h*(1+m) ≤ d at hb
    nlinarith

lemma path_cost {μ : PMF ℕ} (P : Law μ) {δ : ℝ} (hd : 0 < δ) :
    ∃ n : ℕ, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∃ V : ℝ → ℝ, V (-h) ≤ (action μ + δ)/h ∧ (∀ x, -h ≤ x → 0 ≤ V x) ∧
        ∀ x, -h ≤ x → h*x < 1 →
          1 ≤ ∑ a : Letter (dict n) n, Letter.prob μ a *
            Real.exp (V x - V (advance h (Letter.mass a) x)) := by
  obtain ⟨n,w,wi,wn,hq,ht⟩ := rho_integral P hd
  let M := ∑ a : Letter (dict n) n, Letter.mass a
  have hm (a : Letter (dict n) n) : 0 ≤ Letter.mass a := zero_le_one.trans (Letter.mass_ge a)
  have hp : 0 ≤ M := sum_nonneg fun a _ => hm a
  refine ⟨n,(1/((n:ℝ)+1))/(1+M),by positivity,?_⟩
  intro h hh h0
  let V (x : ℝ) := (∫ z in Set.Ici (x+h), w z)/h
  refine ⟨V,?_,fun x _ => div_nonneg (setIntegral_nonneg measurableSet_Ici
    (fun z _ => wn z)) hh.le,?_⟩
  · unfold V
    rw [neg_add_cancel]
    exact div_le_div_of_nonneg_right ht.le hh.le
  intro x hx hu
  obtain ⟨hl,hw⟩ := hq (max x 0) (le_max_right _ _)
  refine hl.trans (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ?_) (Letter.prob_nonneg _ _))
  have hma : Letter.mass a ≤ M := single_le_sum (f := Letter.mass)
    (fun i _ => hm i) (mem_univ a)
  have hb := (mul_le_mul_of_nonneg_left (add_le_add le_rfl hma) hh.le).trans
    ((le_div_iff₀ (by positivity)).mp h0)
  let Y := advance h (Letter.mass a) x
  have hxy : x+h ≤ Y+h := by
    have := advance_ge (x := x) (Letter.mass_ge a) hh
    unfold Y
    linarith
  have ix := wi.mono_set (Set.Ici_subset_Ici.mpr (show 0 ≤ x+h by linarith))
  have hlower := setIntegral_ge_of_const_le_real (μ := volume)
    (measurableSet_Ico (a := x+h) (b := Y+h)) (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
    (fun z hz => hw z (q_bound hh (Letter.mass_ge a) hx hu hb hz))
    (ix.mono_set Set.Ico_subset_Ici_self)
  rw [Real.volume_real_Ico_of_le hxy] at hlower
  unfold V
  rw [← sub_div,intervalIntegral.integral_Ici_sub_Ici ix hxy,le_div_iff₀ hh]
  apply le_trans _ hlower
  unfold Y advance
  exact le_of_eq (by ring)


lemma finite_trap {μ : PMF ℕ} (P : Law μ) {δ : ℝ} (hd : 0 < δ) :
    ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∃ E : Set Offspring, MeasurableSet E ∧ E ⊆ Live ∧
        Real.exp (-(action μ + δ)/h) ≤ (treeLaw μ).real E / (treeLaw μ).real Live ∧
        ∀ o ∈ E, Cert o (1-h^2/2) (1+h^2) (C/h^2) := by
  obtain ⟨n,h₀,hp,hc⟩ := path_cost P hd
  obtain ⟨C,hC,join⟩ := letter_bound (dict n) n
  refine ⟨12*C,min h₀ 1,by positivity,by positivity,?_⟩
  intro h hh hl
  have hh1 := (le_min_iff.mp hl).2
  obtain ⟨V,hv,hn,hs⟩ := hc h hh (le_min_iff.mp hl).1
  let N : ℕ := ⌈1/h^2⌉₊ + 1
  have h2 : 0 < h^2 := by positivity
  have hN : 1 ≤ h*(-h+N*h) := by
    have le := (div_le_iff₀ h2).mp (Nat.le_ceil (1/h^2))
    unfold N
    push_cast
    nlinarith
  obtain ⟨E,me,sub,pr,cert⟩ := path_event (μ := μ) hh hC
    (fun a x B => join a h x B hh hh1) V hn hs N (-h) le_rfl hN
  refine ⟨E,me,sub,?_,?_⟩
  · rw [le_div_iff₀ P.live,neg_div]
    exact le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (neg_le_neg hv)) measureReal_nonneg) pr
  intro o ho
  have ce := cert o ho
  rw [show 1-h*(-h)=1+h^2 by ring,max_eq_left (by positivity : 0 ≤ 1+h^2),
    max_eq_left (le_add_of_nonneg_right (sq_nonneg h))] at ce
  apply ce.increase
  have hsq : h^2 ≤ 1 := pow_le_one₀ hh.le hh1
  have hu : (N:ℝ) ≤ 3/h^2 := by
    unfold N
    push_cast
    have l := Nat.ceil_lt_add_one (show 0 ≤ 1/h^2 by positivity)
    apply le_trans (add_le_add l.le (le_refl 1))
    rw [le_div_iff₀ h2]
    have e : 1/h^2 * h^2 = 1 := div_mul_cancel₀ _ h2.ne'
    linarith
  have h4 : (1+h^2)^2 ≤ 4 := by nlinarith
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_right hu hC.le) h4 (by positivity)
    (by positivity))
  exact le_of_eq (by ring)

lemma trap_at_scale {μ : PMF ℕ} (P : Law μ) {u ε : ℝ} (hu : 0 < u)
    (hA : u^3 = action μ) (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t : ℝ in atTop,
    ∃ E : Set Offspring, MeasurableSet E ∧ E ⊆ {o | survives o} ∧
      Real.exp (-(u^2+ε)*t) ≤ (treeLaw μ).real E / (treeLaw μ).real {o | survives o} ∧
      ∀ o ∈ E, ∃ (S : Finset Vertex) (w : Vertex → ℝ),
        [] ∈ S ∧ w [] = 1 ∧ (∀ v ∈ S, present o v ∧ 0 ≤ w v) ∧
        (∀ v ∈ S, (1-u^2/(2*t^2)) * (neighbors o v).card * w v ≤
          ∑ j ∈ neighbors o v ∩ S, w j) ∧
        (∑ v ∈ S, (neighbors o v).card * (w v)^2) ≤ (K*t)^2 := by
  obtain ⟨C,h₀,hC,h0,tr⟩ := finite_trap P (mul_pos he hu)
  refine ⟨Real.sqrt C/u,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (u/h₀),eventually_ge_atTop u] with t ht ht'
  have tp := hu.trans_le ht'
  have hp : 0 < u/t := div_pos hu tp
  have hl : u/t ≤ h₀ := by
    rw [div_le_iff₀ tp,mul_comm]
    exact (div_le_iff₀ h0).mp ht
  obtain ⟨E,me,sub,pr,cert⟩ := tr (u/t) hp hl
  refine ⟨E,me,sub,?_,?_⟩
  · apply le_trans _ pr
    apply Real.exp_le_exp.mpr
    rw [← hA]
    exact le_of_eq (by field_simp)
  intro o ho
  have ha : (u/t)^2 ≤ 1 := pow_le_one₀ hp.le ((div_le_one tp).mpr ht')
  have hroot : 1 ≤ (1-(u/t)^2/2)*(1+(u/t)^2) := by
    nlinarith [mul_nonneg (sq_nonneg (u/t)) (sub_nonneg.mpr ha)]
  have hh := (cert o ho).test (le_add_of_nonneg_right (sq_nonneg _)) hroot
  rw [show 1-u^2/(2*t^2)=1-(u/t)^2/2 by ring,
    show (Real.sqrt C/u*t)^2=C/(u/t)^2 by
      rw [mul_pow,div_pow,Real.sq_sqrt hC.le]; field_simp]
  exact hh


theorem law_of_pmf (μ : PMF ℕ)
    (hm : (∑' k : ℕ, (k : ℝ≥0∞) * μ k) < ⊤)
    (hs : 1 < (∑' k : ℕ, (k : ℝ≥0∞) * μ k))
    (h01 : μ 0 ≠ 0 ∨ μ 1 ≠ 0) : Law μ := by
  obtain ⟨a,b⟩ := pmf_mean hm hs
  obtain ⟨c,d⟩ := strictTilt μ hm hs h01
  exact ⟨a,b,c,d⟩

lemma time_to_top :
    Tendsto (fun n : ℕ => (2*(n:ℝ))^((1:ℝ)/3)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (show (0:ℝ) < 2 by norm_num))

theorem lowerBound : OMA.R_arxiv_2603_00344_R1.H4 := by
  intro μ hm hs h01 f g A u hu hA ε he
  have P := law_of_pmf μ hm hs h01
  obtain ⟨K,hK,tr⟩ := trap_at_scale P hu hA he
  filter_upwards [time_to_top.eventually tr,scaleBound u (ε/2) K hu (half_pos he) hK]
    with n ht hn
  let t := (2*(n:ℝ))^((1:ℝ)/3)
  obtain ⟨E,me,sub,pr,cert⟩ := ht
  obtain ⟨hp,hL,hb,hl⟩ := hn
  change 0 < t at hp
  refine ⟨E,1-u^2/(2*t^2),(K*t)^2,me,sub,hL,by positivity,pr,?_,?_,cert⟩
  · apply le_trans (pow_le_pow_left₀ (by positivity) hb 2)
    rw [sq, ← Real.exp_add]
    apply le_of_eq
    congr 1
    ring
  · apply le_trans _ hl
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by linarith) hp.le

theorem assemble (loops : OMA.R_arxiv_2603_00344_R1_H3_R1.H3) :
    type_of% @OMA.S_arxiv_2603_00344.main := by
  have upper : OMA.R_arxiv_2603_00344_R1.H3 :=
    OMA.R_arxiv_2603_00344_R1_H3_R1.main strictTilt positiveAction loops
  have lower : OMA.R_arxiv_2603_00344_R1.H4 := lowerBound
  exact OMA.R_arxiv_2603_00344_R1.main gridBound energyBound upper lower

end GW

namespace GW

lemma action_pos {μ : PMF ℕ} (P : Law μ) : 0 < action μ :=
  positiveAction (f μ) (g μ) (fun z hz => tsum_nonneg fun k => by positivity)
    ⟨P.strict,P.floorG⟩

noncomputable def coefficient (μ : PMF ℕ) : ℝ :=
  3*(action μ ^ ((1:ℝ)/3))^2/2

theorem sharp_lower (μ : PMF ℕ)
    (hm : (∑' k : ℕ, (k : ℝ≥0∞) * μ k) < ⊤)
    (hs : 1 < (∑' k : ℕ, (k : ℝ≥0∞) * μ k))
    (h01 : μ 0 ≠ 0 ∨ μ 1 ≠ 0) :
    0 < coefficient μ ∧ ∀ b : ℝ, coefficient μ < b →
      ∀ᶠ n : ℕ in atTop,
        Real.exp (-b * (2*(n:ℝ))^((1:ℝ)/3)) < annealedReturn μ (2*n) ∧
        -Real.log (annealedReturn μ (2*n)) / (2*(n:ℝ))^((1:ℝ)/3) < b := by
  have hA := action_pos (law_of_pmf μ hm hs h01)
  let u := action μ ^ ((1:ℝ)/3)
  have hu : 0 < u := by unfold u; positivity
  have hc : u^3 = action μ := by
    unfold u
    rw [← Real.rpow_natCast,← Real.rpow_mul hA.le]
    norm_num
  change 0 < 3*u^2/2 ∧ ∀ b : ℝ, 3*u^2/2 < b → _
  refine ⟨by positivity,?_⟩
  intro b hb
  obtain ⟨ε,hε,he⟩ := exists_between (show 0 < (b-3*u^2/2)/3 by linarith)
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/arxiv-2603.00344.R1.lean#L72-L126 (via LTS Wiki)
  filter_upwards [lowerBound μ hm hs h01 u hu hc ε hε,
    time_to_top.eventually (eventually_gt_atTop 0)] with n hn ht
  let t := (2*(n:ℝ))^((1:ℝ)/3)
  change 0 < t at ht
  obtain ⟨E,L,B,me,sub,hL,hB,hp,hb',hx,hw⟩ := hn
  have d := energyBound μ n L B hL hB E me sub hw
  have h : Real.exp (-b*t) < annealedReturn μ (2*n) := by
    refine lt_of_lt_of_le ?_ (le_trans
      (mul_le_mul hp (div_le_div₀ (by positivity) hx hB hb') (by positivity)
        (hp.trans' (Real.exp_pos _).le)) d)
    rw [← Real.exp_sub,← Real.exp_add,Real.exp_lt_exp]
    change -b*t < -(u^2+ε)*t + (-(u^2/2+ε)*t - ε*t)
    nlinarith [mul_lt_mul_of_pos_right (show 3*u^2/2+3*ε < b by linarith) ht]
  refine ⟨h,?_⟩
  have r := Real.log_lt_log (Real.exp_pos _) h
  rw [Real.log_exp] at r
  rw [div_lt_iff₀ ht]
  linarith

end GW

open OMA.S_arxiv_2603_00344 Finset Filter MeasureTheory
open scoped ENNReal Topology Classical

namespace GW

def below (v : Vertex) (o : Offspring) : Offspring := fun u => o (u ++ v)

lemma below_child (o : Offspring) (i : ℕ) (v : Vertex) :
    below (i :: v) o = child i (below v o) := by
  ext u
  simp [below, child]

lemma below_root (o : Offspring) : below [] o = o := by ext; simp [below]

lemma below_meas (v : Vertex) : Measurable (below v) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

structure Screen where
  good : ℕ → Set Offspring
  meas : ∀ d, MeasurableSet (good d)
  stop : good 0 = ∅

def Screen.openAt (A : Screen) (D : ℕ) (o : Offspring) (v : Vertex) :=
  below v o ∈ A.good (D-v.length)

noncomputable def killed (A : Screen) (D : ℕ) (o : Offspring) : ℕ → Vertex → ℝ
  | 0,v => if v = [] ∧ A.openAt D o v then 1 else 0
  | t+1,v => if A.openAt D o v then
      (∑ w ∈ neighbors o v, killed A D o t w) / (neighbors o v).card else 0

lemma killed_nn (A : Screen) (D : ℕ) (o : Offspring) (t : ℕ) (v : Vertex) :
    0 ≤ killed A D o t v := by
  induction t generalizing v with
  | zero => rw [killed]; split <;> simp
  | succ t ih =>
    rw [killed]
    split
    · exact div_nonneg (sum_nonneg fun w _ => ih w) (by positivity)
    · exact le_rfl

lemma killed_le (A : Screen) (D : ℕ) (o : Offspring) (t : ℕ) (v : Vertex) :
    killed A D o t v ≤ returnFrom o t v := by
  induction t generalizing v with
  | zero => rw [killed, returnFrom]; split_ifs <;> simp_all
  | succ t ih =>
    rw [killed]
    split
    · rw [returnFrom]
      exact div_le_div_of_nonneg_right (sum_le_sum fun w _ => ih w) (by positivity)
    · exact (return_range _ _ _).1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/arxiv-2603.00344.R1.H2.lean (via LTS Wiki)
lemma killed_meas (A : Screen) (D t : ℕ) (v : Vertex) :
    Measurable (fun o => killed A D o t v) := by
  have m : MeasurableSet {o | A.openAt D o v} :=
    (A.meas _).preimage (below_meas v)
  induction t generalizing v with
  | zero =>
    simp only [killed]
    exact Measurable.ite ((MeasurableSet.const (v = [])).inter m) measurable_const measurable_const
  | succ t ih =>
    let S (k : ℕ) : Finset Vertex :=
      let ch := (range k).image (fun j => j :: v)
      match v with
      | [] => ch
      | _ :: p => insert p ch
    let g (p : Offspring × ℕ) :=
      (∑ j ∈ S p.2, killed A D p.1 t j) / ((S p.2).card:ℝ)
    have h : Measurable g := measurable_from_prod_countable_left fun k =>
      (Finset.measurable_sum (S k) fun j _ => ih j ((A.meas _).preimage (below_meas j))).div_const ((S k).card:ℝ)
    simp only [killed]
    have he (o : Offspring) : S (o v) = neighbors o v := by cases v <;> rfl
    apply Measurable.ite m _ measurable_const
    simpa only [Function.comp_def,g,id_eq,he] using
      h.comp (measurable_id.prodMk (measurable_pi_apply v))

def noCut : Screen where
  good := fun d => {_o : Offspring | 0 < d}
  meas := fun d => MeasurableSet.const _
  stop := by simp

lemma noCut_eq (D : ℕ) (o : Offspring) (t : ℕ) (v : Vertex) (h : v.length + t < D) :
    killed noCut D o t v = returnFrom o t v := by
  have ho : noCut.openAt D o v := show 0 < D-v.length by omega
  induction t generalizing v with
  | zero => simp [killed,returnFrom,ho]
  | succ t ih =>
    rw [killed,if_pos ho,returnFrom]
    congr 1
    apply sum_congr rfl
    intro w hw
    have le : w.length ≤ v.length+1 := by
      cases v with
      | nil =>
        simp [neighbors] at hw
        obtain ⟨_,_,rfl⟩ := hw
        simp
      | cons i v =>
        simp [neighbors] at hw
        rcases hw with rfl | ⟨_,_,rfl⟩ <;> simp
        omega
    exact ih w (by omega) (show 0 < D-w.length by omega)

structure Response (A : Screen) (L : ℝ) where
  y : ℕ → Offspring → ℝ
  pos : ∀ d o, 0 ≤ y d o
  bound : ∀ d o, y d o ≤ 2
  meas : ∀ d, Measurable (y d)
  node : ∀ d o, o ∈ A.good (d+1) →
    1 + y (d+1) o * (∑ i ∈ range (o []), y d (child i o)) ≤
      L * ((o [] : ℝ)+1) * y (d+1) o
  root : ∀ d o, survives o → o ∈ A.good (d+1) →
    (∑ i ∈ range (o []), y d (child i o)) ≤ L * (o [] : ℝ)

noncomputable def weight (D : ℕ) (o : Offspring) (Y : ℕ → Offspring → ℝ) (r : ℝ) :
    Vertex → ℝ
  | [] => r
  | i :: v => weight D o Y r v * Y (D-(i :: v).length) (below (i :: v) o)

lemma weight_mono {Y Z : ℕ → Offspring → ℝ} (D : ℕ) (o : Offspring)
    {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hz : ∀ d o, 0 ≤ Z d o)
    (hy : ∀ d o, Z d o ≤ Y d o) (v : Vertex) :
    0 ≤ weight D o Z r v ∧ weight D o Z r v ≤ weight D o Y s v := by
  induction v with
  | nil => exact ⟨hr,hrs⟩
  | cons i v ih =>
    rw [weight, weight]
    exact ⟨mul_nonneg ih.1 (hz _ _),mul_le_mul ih.2 (hy _ _) (hz _ _) (ih.1.trans ih.2)⟩

lemma weight_children (Y : ℕ → Offspring → ℝ) (D : ℕ) (o : Offspring)
    (r : ℝ) (v : Vertex) :
    (∑ i ∈ range (o v), weight D o Y r (i :: v)) =
      weight D o Y r v * ∑ i ∈ range (o v), Y (D-(v.length+1)) (child i (below v o)) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [weight, below_child, List.length_cons]

lemma nbrs_nil (o : Offspring) (W : Vertex → ℝ) :
    (∑ w ∈ neighbors o [], W w) = ∑ i ∈ range (o []), W [i] ∧
    (neighbors o []).card = o [] := by
  simp only [neighbors, sum_image (kids_inj _).injOn,card_image_of_injective _ (kids_inj _),
    card_range,and_self]

lemma nbrs_cons (o : Offspring) (W : Vertex → ℝ) (i : ℕ) (v : Vertex) :
    (∑ w ∈ neighbors o (i :: v), W w) =
      W v + ∑ j ∈ range (o (i :: v)), W (j :: i :: v) ∧
    (neighbors o (i :: v)).card = o (i :: v) + 1 := by
  simp only [neighbors, sum_insert (parent_out _ _ _),card_insert_of_notMem (parent_out _ _ _),
    sum_image (kids_inj _).injOn,card_image_of_injective _ (kids_inj _),card_range,and_self]

lemma alive_depth {A : Screen} {D : ℕ} {o : Offspring} {v : Vertex}
    (hv : A.openAt D o v) : D-v.length = D-(v.length+1)+1 := by
  have : D-v.length ≠ 0 := by
    intro h
    unfold Screen.openAt at hv
    rw [h,A.stop] at hv
    exact hv
  omega

lemma response_sup {A : Screen} {L : ℝ} (Y : Response A L)
    (D : ℕ) {o : Offspring} (ho : survives o) (v : Vertex) (hv : A.openAt D o v) :
    (∑ w ∈ neighbors o v, weight D o Y.y 1 w) ≤
      L * (neighbors o v).card * weight D o Y.y 1 v := by
  have he := alive_depth hv
  unfold Screen.openAt at hv
  rw [he] at hv
  cases v with
  | nil =>
    rw [(nbrs_nil o (weight D o Y.y 1)).1,(nbrs_nil o (weight D o Y.y 1)).2,weight_children,below_root,weight,
      one_mul,mul_one]
    rw [below_root] at hv
    exact Y.root _ _ ho hv
  | cons i v =>
    have hn := Y.node _ _ hv
    have hp := (weight_mono D o zero_le_one le_rfl Y.pos (fun _ _ => le_rfl) v).1
    rw [(nbrs_cons o (weight D o Y.y 1) i v).1,(nbrs_cons o (weight D o Y.y 1) i v).2,weight_children,
      weight, he,Nat.cast_add,Nat.cast_one]
    have eq : below (i::v) o [] = o (i::v) := rfl
    rw [eq] at hn
    nlinarith only [mul_le_mul_of_nonneg_left hn hp]

lemma positive_deg {o : Offspring} (ho : survives o) (v : Vertex) :
    0 < ((neighbors o v).card : ℝ) := by
  cases v with
  | nil =>
    obtain ⟨i,hi,_⟩ := (child_survival o).mp ho
    rw [(nbrs_nil o (fun _ => 0)).2]
    exact Nat.cast_pos.mpr (Nat.zero_lt_of_lt (mem_range.mp hi))
  | cons i v =>
    rw [(nbrs_cons o (fun _ => 0) i v).2]
    positivity

lemma killed_sup {A : Screen} {L : ℝ} (Y : Response A L)
    (D : ℕ) {o : Offspring} (ho : survives o) (hL : 0 < L) (t : ℕ) (v : Vertex) :
    killed A D o t v ≤ L^t * weight D o Y.y 1 v := by
  have hp (u : Vertex) := (weight_mono D o (zero_le_one : (0:ℝ) ≤ 1)
    le_rfl Y.pos (fun _ _ => le_rfl) u).1
  induction t generalizing v with
  | zero =>
    rw [killed,pow_zero,one_mul]
    split
    · rename_i hv
      rw [hv.1,weight]
    exact hp v
  | succ t ih =>
    rw [killed]
    split
    · rename_i hv
      rw [div_le_iff₀ (positive_deg ho v)]
      apply le_trans (sum_le_sum fun w _ => ih w)
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (response_sup Y D ho v hv)
        (pow_nonneg hL.le t)).trans_eq (by rw [pow_succ]; ring)
    · exact mul_nonneg (pow_nonneg hL.le _) (hp _)

namespace Response

variable {A : Screen} {L : ℝ} (Y : Response A L) (B : Screen)

noncomputable def cut : ℕ → Offspring → ℝ
  | 0, o => Y.y 0 o
  | d+1, o =>
    if o ∈ B.good (d+1) then
      max 0 (Y.y (d+1) o - Y.y (d+1) o ^ 2 *
        ∑ i ∈ range (o []), (Y.y d (child i o) - cut d (child i o)))
    else 0

noncomputable def err (d : ℕ) (o : Offspring) : ℝ := Y.y d o - Y.cut B d o
noncomputable def total (d : ℕ) (o : Offspring) : ℝ :=
  ∑ i ∈ range (o []), Y.err B d (child i o)

lemma cut_range (d : ℕ) (o : Offspring) : 0 ≤ Y.cut B d o ∧ Y.cut B d o ≤ Y.y d o := by
  induction d generalizing o with
  | zero => exact ⟨Y.pos _ _,le_rfl⟩
  | succ d ih =>
    rw [cut]
    split
    · exact ⟨le_max_left _ _, max_le (Y.pos _ _) (sub_le_self _ (mul_nonneg (sq_nonneg _)
        (sum_nonneg fun i _ => sub_nonneg.mpr (ih _).2)))⟩
    · exact ⟨le_rfl,Y.pos _ _⟩

lemma err_nonneg (d : ℕ) (o : Offspring) : 0 ≤ Y.err B d o :=
  sub_nonneg.mpr (Y.cut_range B d o).2

lemma total_nonneg (d : ℕ) (o : Offspring) : 0 ≤ Y.total B d o :=
  sum_nonneg fun _ _ => Y.err_nonneg B _ _

lemma err_le (d : ℕ) (o : Offspring) :
    Y.err B (d+1) o ≤ (if o ∈ B.good (d+1) then 0 else 2) + Y.y (d+1) o ^ 2 * Y.total B d o := by
  have hp := mul_nonneg (sq_nonneg (Y.y (d+1) o)) (Y.total_nonneg B d o)
  unfold err
  rw [cut]
  split
  · rw [zero_add]
    exact sub_le_comm.mpr (le_max_right _ _)
  · rw [sub_zero]
    exact (Y.bound _ _).trans (le_add_of_nonneg_right hp)

lemma cut_deficit (d : ℕ) (o : Offspring) (ha : o ∈ A.good (d+1)) :
    Y.y (d+1) o * (∑ i ∈ range (o []), Y.y d (child i o)) -
      Y.cut B (d+1) o * (∑ i ∈ range (o []), Y.cut B d (child i o)) ≤
      L * ((o [] : ℝ)+1) * (Y.y (d+1) o - Y.cut B (d+1) o) := by
  let y := Y.y (d+1) o
  let z := Y.cut B (d+1) o
  let s := ∑ i ∈ range (o []), Y.y d (child i o)
  let r := ∑ i ∈ range (o []), Y.cut B d (child i o)
  let l := L * ((o []:ℝ)+1)
  have hn : 1 + y*s ≤ l*y := Y.node d o ha
  have h0 : 0 ≤ y := Y.pos _ _
  have hr : r ≤ s := sum_le_sum fun _ _ => (Y.cut_range B _ _).2
  have hz : 0 ≤ z := (Y.cut_range B _ _).1
  have hzy : z ≤ y := (Y.cut_range B _ _).2
  change y*s - z*r ≤ l*(y-z)
  by_cases zero : z = 0
  · rw [zero,zero_mul,sub_zero,sub_zero]
    linarith
  have e : z = y - y^2*(s-r) := by
    unfold z at zero ⊢
    rw [cut] at zero ⊢
    split_ifs at zero ⊢
    · rw [max_eq_right (le_of_not_ge (fun h => zero (max_eq_left h)))]
      unfold y s r
      rw [sum_sub_distrib]
    · contradiction
  have hy : 0 < y := lt_of_le_of_ne h0 (fun eq => zero (le_antisymm (hzy.trans eq.ge) hz))
  apply le_of_mul_le_mul_left _ hy
  have a := mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr hzy)
  have b := mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr hzy)) (sub_nonneg.mpr hr)
  nlinarith only [a,b,e]

noncomputable def rootCut (gap : ℝ) (d : ℕ) (o : Offspring) : ℝ :=
  if o ∈ B.good (d+1) then max 0 (1-Y.total B d o/gap) else 0

lemma root_range {gap : ℝ} (hg : 0 < gap) (d : ℕ) (o : Offspring) :
    0 ≤ Y.rootCut B gap d o ∧ Y.rootCut B gap d o ≤ 1 := by
  unfold rootCut
  split
  · exact ⟨le_max_left _ _,max_le zero_le_one (sub_le_self _
      (div_nonneg (Y.total_nonneg B _ _) hg.le))⟩
  · exact ⟨le_rfl,zero_le_one⟩

lemma root_diff {gap : ℝ} (hg : 0 < gap) (d : ℕ) (o : Offspring) :
    1-Y.rootCut B gap d o ≤ (if o ∈ B.good (d+1) then 0 else 1) + Y.total B d o/gap := by
  unfold rootCut
  split
  · rw [zero_add]
    exact sub_le_comm.mpr (le_max_right _ _)
  · rw [sub_zero]
    exact le_add_of_nonneg_right (div_nonneg (Y.total_nonneg B _ _) hg.le)

lemma root_deficit {gap : ℝ} (hg : 0 < gap) (d : ℕ) {o : Offspring} (ho : survives o)
    (ha : o ∈ A.good (d+1)) :
    (∑ i ∈ range (o []), Y.y d (child i o)) -
      Y.rootCut B gap d o * (∑ i ∈ range (o []), Y.cut B d (child i o)) ≤
      (L+gap) * (o []:ℝ) * (1-Y.rootCut B gap d o) := by
  let r := Y.rootCut B gap d o
  have k1 : 1 ≤ (o []:ℝ) := by
    obtain ⟨i,hi,_⟩ := (child_survival o).mp ho
    exact Nat.one_le_cast.mpr (Nat.zero_lt_of_lt (mem_range.mp hi))
  have rr : 0 ≤ r ∧ r ≤ 1 := Y.root_range B hg d o
  have hh : r * Y.total B d o ≤ (1-r)*gap := by
    by_cases h : r = 0
    · simpa [h] using hg.le
    apply le_trans (mul_le_of_le_one_left (Y.total_nonneg B _ _) rr.2)
    rw [← div_le_iff₀ hg,le_sub_comm]
    unfold r rootCut at h ⊢
    split_ifs at h ⊢
    · exact max_eq_right (le_of_not_ge (fun he => h (max_eq_left he))) |>.le
    · contradiction
  have b := mul_le_mul_of_nonneg_right (Y.root d o ho ha) (sub_nonneg.mpr rr.2)
  have c := mul_le_mul_of_nonneg_left k1 (mul_nonneg hg.le (sub_nonneg.mpr rr.2))
  unfold total err at hh
  rw [sum_sub_distrib] at hh
  unfold r at *
  nlinarith only [hh,b,c]

lemma deficit_step {gap : ℝ} (hg : 0 < gap) (d : ℕ) {o : Offspring} (ho : survives o)
    (v : Vertex) (hv : A.openAt (d+1) o v) :
    let W := weight (d+1) o Y.y 1
    let Z := weight (d+1) o (Y.cut B) (Y.rootCut B gap d o)
    (∑ w ∈ neighbors o v, (W w-Z w)) ≤ (L+gap) * (neighbors o v).card * (W v-Z v) := by
  let r := Y.rootCut B gap d o
  let W := weight (d+1) o Y.y 1
  let Z := weight (d+1) o (Y.cut B) r
  have hr : 0 ≤ r ∧ r ≤ 1 := Y.root_range B hg d o
  have hz (u : Vertex) : 0 ≤ Z u ∧ Z u ≤ W u :=
    weight_mono _ _ hr.1 hr.2 (fun a b => (Y.cut_range B a b).1)
      (fun a b => (Y.cut_range B a b).2) u
  change (∑ w ∈ neighbors o v, (W w-Z w)) ≤ (L+gap) * (neighbors o v).card * (W v-Z v)
  rw [sum_sub_distrib]
  have he := alive_depth hv
  unfold Screen.openAt at hv
  cases v with
  | nil =>
    simp only [below_root,List.length_nil,Nat.sub_zero] at hv
    rw [(nbrs_nil o W).1,(nbrs_nil o Z).1,(nbrs_nil o W).2]
    unfold W Z
    rw [weight_children, weight_children, weight, weight, below_root,one_mul]
    simpa only [List.length_nil,Nat.zero_add,Nat.add_sub_cancel] using
      Y.root_deficit B hg d ho hv
  | cons i v =>
    let u := i :: v
    let m := d+1-(u.length+1)
    let z := below u o
    rw [he] at hv
    have a := mul_le_mul_of_nonneg_left (Y.node m z hv) (sub_nonneg.mpr (hz v).2)
    have b := mul_le_mul_of_nonneg_left (Y.cut_deficit B m z hv) (hz v).1
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hg.le) (Nat.cast_nonneg _))
      (sub_nonneg.mpr (hz u).2))
    rw [(nbrs_cons o W i v).1,(nbrs_cons o Z i v).1,(nbrs_cons o W i v).2,
      Nat.cast_add,Nat.cast_one]
    have ew : W (i::v) = W v * Y.y (m+1) z := by
      unfold W
      rw [weight,he]
    have ez : Z (i::v) = Z v * Y.cut B (m+1) z := by
      unfold Z
      rw [weight,he]
    have sw := weight_children Y.y (d+1) o 1 (i::v)
    have sz := weight_children (Y.cut B) (d+1) o r (i::v)
    change (∑ j ∈ range (o u), W (j :: u)) = W u * ∑ j ∈ range (o u), Y.y m (child j z) at sw
    change (∑ j ∈ range (o u), Z (j :: u)) = Z u * ∑ j ∈ range (o u), Y.cut B m (child j z) at sz
    change W v + (∑ j ∈ range (o u), W (j :: u)) -
      (Z v + ∑ j ∈ range (o u), Z (j :: u)) ≤ L * ((o u:ℝ)+1) * (W u-Z u)
    change W u = _ at ew
    change Z u = _ at ez
    rw [sw,sz,ew,ez]
    have e : z [] = o u := rfl
    rw [e] at a b
    nlinarith only [a,b]

lemma killed_compare {gap : ℝ} (hg : 0 < gap) (hL : 0 < L) (d : ℕ) {o : Offspring}
    (ho : survives o) (t : ℕ) :
    killed A (d+1) o t [] ≤ killed B (d+1) o t [] +
      (L+gap)^t * ((if o ∈ B.good (d+1) then 0 else 1) + Y.total B d o/gap) := by
  let r := Y.rootCut B gap d o
  let W := weight (d+1) o Y.y 1
  let Z := weight (d+1) o (Y.cut B) r
  have hr : 0 ≤ r ∧ r ≤ 1 := Y.root_range B hg d o
  have hz (u : Vertex) : 0 ≤ Z u ∧ Z u ≤ W u :=
    weight_mono _ _ hr.1 hr.2 (fun a b => (Y.cut_range B a b).1)
      (fun a b => (Y.cut_range B a b).2) u
  have hzero (v) (ha : A.openAt (d+1) o v) (hb : ¬ B.openAt (d+1) o v) : Z v = 0 := by
    have he := alive_depth ha
    unfold Screen.openAt at hb
    cases v with
    | nil =>
      simp only [below_root,List.length_nil,Nat.sub_zero] at hb
      simp [Z,r,weight,rootCut,hb]
    | cons i v =>
      rw [he] at hb
      unfold Z
      rw [weight,he,cut,if_neg hb,mul_zero]
  have hc (k : ℕ) (v : Vertex) :
      killed A (d+1) o k v - killed B (d+1) o k v ≤
        (L+gap)^k * (W v-Z v) := by
    have nn (u : Vertex) (j : ℕ) := mul_nonneg (pow_nonneg (add_pos hL hg).le j) (sub_nonneg.mpr (hz u).2)
    induction k generalizing v with
    | zero =>
      rw [killed,killed,pow_zero,one_mul]
      split_ifs with ha hb hb
      · rw [sub_self]
        exact sub_nonneg.mpr (hz v).2
      · rw [hzero _ ha.2 (fun h => hb ⟨ha.1,h⟩),ha.1,show W [] = 1 from rfl]
      · exact (sub_nonpos.mpr zero_le_one).trans (sub_nonneg.mpr (hz v).2)
      · simpa using sub_nonneg.mpr (hz v).2
    | succ k ih =>
      by_cases ha : A.openAt (d+1) o v
      · by_cases hb : B.openAt (d+1) o v
        · rw [killed,killed,if_pos ha,if_pos hb,← sub_div,← sum_sub_distrib,
            div_le_iff₀ (positive_deg ho v)]
          refine le_trans (sum_le_sum fun w _ => ih w) ?_
          rw [← mul_sum]
          exact (mul_le_mul_of_nonneg_left (Y.deficit_step B hg d ho v ha)
            (pow_nonneg (add_pos hL hg).le k)).trans_eq (by rw [pow_succ]; ring)
        · rw [hzero v ha hb,sub_zero]
          refine le_trans (sub_le_self _ (killed_nn _ _ _ _ _))
            ((killed_sup Y _ ho hL _ _).trans ?_)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL.le
            (le_add_of_nonneg_right hg.le) _) ((hz v).1.trans (hz v).2)
      · rw [killed,if_neg ha]
        exact (sub_nonpos.mpr (killed_nn _ _ _ _ _)).trans (nn _ _)
  rw [← sub_le_iff_le_add']
  exact (hc t []).trans (mul_le_mul_of_nonneg_left (Y.root_diff B hg d o) (by positivity))

end Response
end GW

namespace GW

noncomputable def lam (h : ℝ) := 1 - h^2/2

noncomputable def cap (h M : ℝ) (o : Offspring) :=
  if survives o then lam h else lam h + h*M

noncomputable def denom (h : ℝ) (y : Offspring → ℝ) (o : Offspring) :=
  lam h * ((o []:ℝ)+1) - ∑ i ∈ range (o []), y (child i o)

noncomputable def forward (h M : ℝ) : ℕ → Offspring → ℝ
  | 0,o => if survives o then 0 else 1
  | d+1,o => (max (cap h M o)⁻¹ (denom h (forward h M d) o))⁻¹

lemma root_sum_meas (y : Offspring → ℝ) (my : Measurable y) :
    Measurable (fun o : Offspring => ∑ i ∈ range (o []), y (child i o)) := by
  let g (p : Offspring × ℕ) := ∑ i ∈ range p.2, y (child i p.1)
  have h : Measurable g := measurable_from_prod_countable_left fun k =>
    Finset.measurable_sum (range k) fun i _ => my.comp (child_meas i)
  exact h.comp (measurable_id.prodMk (measurable_pi_apply []))

lemma cap_meas (h M : ℝ) : Measurable (cap h M) :=
  Measurable.ite live_meas measurable_const measurable_const

lemma denom_meas (h : ℝ) (y : Offspring → ℝ) (my : Measurable y) : Measurable (denom h y) :=
  (measurable_const.mul (((measurable_of_countable (fun k : ℕ => (k:ℝ))).comp (measurable_pi_apply [])).add measurable_const)).sub
    (root_sum_meas y my)

lemma forward_meas (h M : ℝ) (d : ℕ) : Measurable (forward h M d) := by
  induction d with
  | zero =>
    exact Measurable.ite live_meas measurable_const measurable_const
  | succ d ih =>
    exact ((cap_meas h M).inv.max (denom_meas h _ ih)).inv

def gate (h M : ℝ) : Screen where
  good := fun d =>
    match d with
    | 0 => ∅
    | n+1 => {o | h = 0 ∨ (cap h M o)⁻¹ < denom h (forward h M n) o}
  meas := by
    intro d
    cases d with
    | zero => exact MeasurableSet.empty
    | succ n =>
      exact (MeasurableSet.const _).union (measurableSet_lt (cap_meas h M).inv
        (denom_meas h _ (forward_meas _ _ _)))
  stop := rfl

lemma gate_zero (M : ℝ) : gate 0 M = noCut := by
  have e : (gate 0 M).good = noCut.good := by
    funext d
    cases d <;> simp [gate,noCut]
  generalize gate 0 M = a at *
  generalize noCut = b at *
  cases a
  cases b
  simp only at e
  cases e
  rfl

structure Size (h M : ℝ) : Prop where
  nn : 0 ≤ h
  small : h ≤ 1
  big : 1 ≤ M
  prod : h*M ≤ 1

namespace Size
variable {h M : ℝ}

lemma lam_pos (s : Size h M) : 0 < lam h := by
  have := pow_le_one₀ s.nn s.small (n := 2)
  unfold lam
  linarith

lemma cap_bounds (s : Size h M) (o : Offspring) :
    0 < cap h M o ∧ cap h M o ≤ 2 := by
  have hl := s.lam_pos
  have hp := mul_nonneg s.nn (zero_le_one.trans s.big)
  have hu : lam h ≤ 1 := sub_le_self _ (by positivity)
  unfold cap
  split <;> constructor <;> linarith [s.prod]

lemma forward_range (s : Size h M) (d : ℕ) (o : Offspring) :
    0 ≤ forward h M d o ∧ forward h M d o ≤ cap h M o := by
  cases d with
  | zero =>
    rw [forward,cap]
    split
    · exact ⟨le_rfl,s.lam_pos.le⟩
    · refine ⟨zero_le_one,?_⟩
      unfold lam
      nlinarith [s.nn,s.small,le_mul_of_one_le_right s.nn s.big]
  | succ d =>
    rw [forward]
    have p := (s.cap_bounds o).1
    have he : 0 < max (cap h M o)⁻¹ (denom h (forward h M d) o) :=
      lt_of_lt_of_le (inv_pos.mpr p) (le_max_left _ _)
    exact ⟨(inv_pos.mpr he).le,(inv_le_comm₀ he p).2 (le_max_left _ _)⟩

lemma forward_mono (s : Size h M) (o : Offspring) : Monotone (fun d => forward h M d o) := by
  apply monotone_nat_of_le_succ
  intro d
  induction d generalizing o with
  | zero =>
    change forward h M 0 o ≤ forward h M 1 o
    by_cases hs : survives o
    · rw [forward, if_pos hs]
      exact (s.forward_range _ _).1
    have hk : 1 ≤ cap h M o := by
      have := (s.forward_range 0 o).2
      simpa [forward,hs] using this
    have eq : ∀ i ∈ range (o []), forward h M 0 (child i o) = 1 := by
      intro i hi
      rw [forward, if_neg (fun hv => hs (survives_of_child _ _ (mem_range.mp hi) hv))]
    have de : denom h (forward h M 0) o ≤ 1 := by
      unfold denom
      rw [sum_congr rfl eq,sum_const,card_range,nsmul_eq_mul,mul_one]
      have hu : lam h ≤ 1 := sub_le_self _ (by positivity)
      nlinarith [Nat.cast_nonneg (α := ℝ) (o [])]
    have p := (s.cap_bounds o).1
    rw [forward,if_neg hs,forward]
    exact (one_le_inv₀ (lt_of_lt_of_le (inv_pos.mpr p) (le_max_left _ _))).mpr
      (max_le ((inv_le_one₀ p).mpr hk) de)
  | succ d ih =>
    change forward h M (d+1) o ≤ forward h M (d+1+1) o
    conv_lhs => rw [forward]
    conv_rhs => rw [forward]
    apply inv_anti₀
    · exact lt_of_lt_of_le (inv_pos.mpr (s.cap_bounds o).1) (le_max_left _ _)
    · apply max_le_max le_rfl
      unfold denom
      apply sub_le_sub_left
      exact sum_le_sum fun i _ => ih _

lemma good_eq (s : Size h M) {o : Offspring} {d : ℕ} (hg : o ∈ (gate h M).good (d+1)) :
    (cap h M o)⁻¹ ≤ denom h (forward h M d) o := by
  rcases (show h = 0 ∨ (cap h M o)⁻¹ < denom h (forward h M d) o from hg) with h0|h0
  · have c : ∀ z, cap h M z = 1 := by simp [cap,h0,lam]
    have hi : (∑ i ∈ range (o []), forward h M d (child i o)) ≤ (o []:ℝ) := by
      apply le_trans (sum_le_card_nsmul _ _ 1 fun i _ =>
        ((s.forward_range d (child i o)).2.trans_eq (c _)))
      simp
    unfold denom
    rw [c o, inv_one, show lam h = 1 by simp [h0,lam], one_mul]
    linarith
  · exact h0.le

noncomputable def response (s : Size h M) : Response (gate h M) (lam h) where
  y := forward h M
  pos := fun d o => (s.forward_range d o).1
  bound := fun d o => (s.forward_range d o).2.trans (s.cap_bounds o).2
  meas := forward_meas h M
  node := by
    intro d o hg
    have e := s.good_eq hg
    have he := lt_of_lt_of_le (inv_pos.mpr (s.cap_bounds o).1) e
    have hmul : denom h (forward h M d) o * forward h M (d+1) o = 1 := by
      rw [forward,max_eq_right e, mul_inv_cancel₀ he.ne']
    unfold denom at hmul
    nlinarith only [hmul]
  root := by
    intro d o hs hg
    have e := s.good_eq hg
    rw [cap,if_pos hs,denom] at e
    have hl : lam h ≤ 1 := sub_le_self _ (by positivity)
    have one := (one_le_inv₀ s.lam_pos).mpr hl
    linarith

end Size
end GW

namespace GW

instance tree_probability (μ : PMF ℕ) : IsProbabilityMeasure (treeLaw μ) := by
  unfold treeLaw
  infer_instance

def plant (i : ℕ) (o x : Offspring) : Offspring :=
  fun v => if v.getLast? = some i then x v.dropLast else o v

lemma plant_root (i : ℕ) (o x : Offspring) : plant i o x [] = o [] := rfl

lemma child_plant (i j : ℕ) (o x : Offspring) :
    child j (plant i o x) = if j = i then x else child j o := by
  ext v
  by_cases h : j = i <;> simp [child,plant,h]

def swapTree (i : ℕ) (p : Offspring × Offspring) : Offspring × Offspring :=
  (plant i p.1 p.2, child i p.1)

lemma swapTree_meas (i : ℕ) : Measurable (swapTree i) := by
  refine Measurable.prodMk (measurable_pi_lambda _ fun v => ?_) ((child_meas i).comp measurable_fst)
  by_cases h : v.getLast? = some i
  · simp only [plant,h,if_true]
    exact (measurable_pi_apply _).comp measurable_snd
  · simp only [plant,h,if_false]
    exact (measurable_pi_apply _).comp measurable_fst

def swapIndex (i : ℕ) : Bool × Vertex → Bool × Vertex
  | (true,v) => (false,v ++ [i])
  | (false,v) => if v.getLast? = some i then (true,v.dropLast) else (false,v)

lemma swapIndex_inv (i : ℕ) : Function.Involutive (swapIndex i) := by
  rintro ⟨b,v⟩
  cases b with
  | true => simp [swapIndex]
  | false =>
    by_cases h : v.getLast? = some i
    · rw [swapIndex,if_pos h,swapIndex,List.dropLast_append_getLast? i h]
    · simp [swapIndex,h]

lemma swapTree_map (μ : PMF ℕ) (i : ℕ) :
    ((treeLaw μ).prod (treeLaw μ)).map (swapTree i) = (treeLaw μ).prod (treeLaw μ) := by
  let P := Measure.infinitePi (fun _ : Bool × Vertex => μ.toMeasure)
  let H (o : Bool × Vertex → ℕ) : Offspring × Offspring :=
    (fun v => o (false,v),fun v => o (true,v))
  have mh : Measurable H := by unfold H; fun_prop
  have hp : P.map H = (treeLaw μ).prod (treeLaw μ) := by
    let ev (x : Bool → Offspring) := (x false,x true)
    have me : Measurable ev := (measurable_pi_apply false).prodMk (measurable_pi_apply true)
    change P.map (ev ∘ (MeasurableEquiv.curry Bool Vertex ℕ)) = _
    rw [← Measure.map_map me (MeasurableEquiv.measurable _)]
    unfold P
    rw [Measure.infinitePi_map_curry (fun (_ : Bool) (_ : Vertex) => μ.toMeasure)]
    exact Measure.infinitePi_map_eval_prod (P := fun _ : Bool => treeLaw μ)
      (show false ≠ true by decide)
  let S (x : Bool × Vertex → ℕ) := fun p => x (swapIndex i p)
  have ms : Measurable S := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have hS : P.map S = P :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Bool × Vertex => μ.toMeasure)
      (swapIndex_inv i).injective
  have eq : (swapTree i) ∘ H = H ∘ S := by
    funext x
    apply Prod.ext
    · ext v
      by_cases h : v.getLast? = some i <;> simp [H,S,swapTree,plant,swapIndex,h]
    · rfl
  rw [← hp,Measure.map_map (swapTree_meas i) mh,eq,← Measure.map_map mh ms,hS]

lemma integral_swap (μ : PMF ℕ) (i : ℕ) {F : Offspring × Offspring → ℝ}
    (mf : Measurable F) :
    (∫ p, F (swapTree i p) ∂(treeLaw μ).prod (treeLaw μ)) =
      ∫ p, F p ∂(treeLaw μ).prod (treeLaw μ) := by
  rw [← integral_map (swapTree_meas i).aemeasurable mf.aestronglyMeasurable,swapTree_map]

lemma root_eval (μ : PMF ℕ) :
    (treeLaw μ).map (fun o => o []) = μ.toMeasure :=
  Measure.infinitePi_map_eval (fun _ : Vertex => μ.toMeasure) []

lemma root_mass (μ : PMF ℕ) (k : ℕ) :
    (treeLaw μ).real {o | o [] = k} = (μ k).toReal := by
  have a := congrArg (fun p : Measure ℕ => p {k}) (root_eval μ)
  change (treeLaw μ).map (fun o => o []) {k} = _ at a
  rw [Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _),
    μ.toMeasure_apply_singleton _ (measurableSet_singleton _)] at a
  exact congrArg ENNReal.toReal a

lemma degree_finite (μ : PMF ℕ) (hm : (∑' k : ℕ, (k : ℝ≥0∞) * μ k) < ⊤) :
    Integrable (fun o : Offspring => (o []:ℝ)) (treeLaw μ) := by
  refine ⟨((measurable_of_countable (fun k : ℕ => (k:ℝ))).comp (measurable_pi_apply [])).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  rw [← lintegral_map (f := fun k : ℕ => (k : ℝ≥0∞))
    (measurable_of_countable _) (measurable_pi_apply []),root_eval,lintegral_countable']
  simpa only [μ.toMeasure_apply_singleton _ (measurableSet_singleton _)] using hm

abbrev PairTree := Offspring × Offspring

lemma root_k_meas (k : ℕ) : MeasurableSet {o : Offspring | o [] = k} :=
  measurableSet_eq_fun (measurable_pi_apply _) measurable_const

lemma root_pair_meas (k : ℕ) : MeasurableSet {p : PairTree | p.1 [] = k} :=
  (root_k_meas k).preimage measurable_fst

lemma sum_layers {α : Type} [MeasurableSpace α] {p : α → ℕ} (mp : Measurable p)
    {ν : Measure α} {F : α → ℝ} (hi : Integrable F ν) :
    HasSum (fun k : ℕ => ∫ x in {x | p x = k}, F x ∂ν) (∫ x, F x ∂ν) := by
  have h := hasSum_integral_iUnion (μ := ν) (s := fun k => {x | p x = k})
    (fun _ => measurableSet_eq_fun mp measurable_const)
    (fun i j ne => Set.disjoint_left.mpr fun _ ha hb => ne (Eq.trans (Eq.symm ha) hb)) hi.integrableOn
  simpa [show (⋃ k, {x | p x = k}) = Set.univ by ext; simp] using h

lemma swap_sum (μ : PMF ℕ) {F : ℕ → PairTree → ℝ}
    (mf : ∀ i, Measurable (F i))
    (bf : ∀ k, ∃ c : ℝ, ∀ i ∈ range k, ∀ p : PairTree, p.1 [] = k → ‖F i p‖ ≤ c)
    (hi : Integrable (fun p : PairTree => ∑ i ∈ range (p.1 []), F i p)
      ((treeLaw μ).prod (treeLaw μ)))
    (hj : Integrable (fun p : PairTree => ∑ i ∈ range (p.1 []), F i (swapTree i p))
      ((treeLaw μ).prod (treeLaw μ))) :
    (∫ p : PairTree, ∑ i ∈ range (p.1 []), F i p ∂(treeLaw μ).prod (treeLaw μ)) =
    ∫ p : PairTree, ∑ i ∈ range (p.1 []), F i (swapTree i p)
      ∂(treeLaw μ).prod (treeLaw μ) := by
  let ν := (treeLaw μ).prod (treeLaw μ)
  have m : Measurable (fun p : PairTree => p.1 []) :=
    (measurable_pi_apply []).comp measurable_fst
  apply (sum_layers m hi).unique
  convert! (sum_layers m hj) using 1
  funext k
  symm
  let E := {p : PairTree | p.1 [] = k}
  have me := root_pair_meas k
  obtain ⟨c,hc⟩ := bf k
  have c1 (i) (hi : i ∈ range k) : IntegrableOn (F i) E ν :=
    Integrable.of_bound (mf i).aestronglyMeasurable c
      ((ae_restrict_mem me).mono fun p hp => hc i hi p hp)
  have c2 (i) (hi : i ∈ range k) : IntegrableOn (fun p => F i (swapTree i p)) E ν :=
    Integrable.of_bound ((mf i).comp (swapTree_meas i)).aestronglyMeasurable c
      ((ae_restrict_mem me).mono fun p hp => hc i hi _ hp)
  have eq (i) : (∫ p in E, F i (swapTree i p) ∂ν) = ∫ p in E, F i p ∂ν := by
    rw [← integral_indicator me,← integral_indicator me]
    have sw := integral_swap μ i ((mf i).indicator me)
    apply Eq.trans _ sw
    apply integral_congr_ae
    filter_upwards with p
    change E.indicator _ p = E.indicator _ (swapTree i p)
    by_cases hp : p ∈ E
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (show swapTree i p ∈ E from hp)]
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (show swapTree i p ∉ E from hp)]
  calc
    _ = ∫ p in E, ∑ i ∈ range k, F i (swapTree i p) ∂ν := by
      apply setIntegral_congr_fun me
      intro p hp
      simp only [show p.1 [] = k from hp]
    _ = ∫ p in E, ∑ i ∈ range k, F i p ∂ν := by
      rw [integral_finsetSum _ c2,integral_finsetSum _ c1]
      exact sum_congr rfl fun i _ => eq i
    _ = _ := by
      apply setIntegral_congr_fun me
      intro p hp
      simp only [show p.1 [] = k from hp]

end GW

namespace GW
lemma swap_const (μ : PMF ℕ) (i : ℕ) (b : Offspring → ℝ) (mb : Measurable b)
    (c : Offspring → ℝ) (mc : Measurable c)
    (he : ∀ o x, b (plant i o x) = b o) :
    (∫ o, b o * c (child i o) ∂treeLaw μ) =
      (∫ o, b o ∂treeLaw μ) * ∫ o, c o ∂treeLaw μ := by
  have m : Measurable (fun p : PairTree => b p.1 * c p.2) :=
    (mb.comp measurable_fst).mul (mc.comp measurable_snd)
  rw [← integral_prod_mul, ← integral_swap μ i m]
  simp only [swapTree,he]
  simpa only [probReal_univ,one_smul] using
    (integral_fun_fst (μ := treeLaw μ) (ν := treeLaw μ) (fun o => b o * c (child i o))).symm

lemma root_prod (μ : PMF ℕ) (s : Finset ℕ) (k : ℕ) (c : Offspring → ℝ)
    (mc : Measurable c) :
    (∫ o in {o : Offspring | o [] = k}, ∏ i ∈ s, c (child i o) ∂treeLaw μ) =
      (μ k).toReal * (∫ o, c o ∂treeLaw μ)^s.card := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty,card_empty,pow_zero,mul_one,setIntegral_const,smul_eq_mul,root_mass]
  | @insert i s hi ih =>
    let E := {o : Offspring | o [] = k}
    let b (o : Offspring) := E.indicator (fun z => ∏ j ∈ s,c (child j z)) o
    have mb : Measurable b := (Finset.measurable_prod s
      (fun j _ => mc.comp (child_meas j))).indicator (root_k_meas k)
    have eq (o x) : b (plant i o x) = b o := by
      unfold b
      by_cases ho : o ∈ E
      · rw [Set.indicator_of_mem (show plant i o x ∈ E from ho),Set.indicator_of_mem ho]
        refine prod_congr rfl fun j hj => ?_
        rw [child_plant,if_neg (show j ≠ i by rintro rfl; contradiction)]
      · rw [Set.indicator_of_notMem (show plant i o x ∉ E from ho),Set.indicator_of_notMem ho]
    have he := swap_const μ i b mb c mc eq
    rw [card_insert_of_notMem hi,pow_succ,← mul_assoc,← ih,← integral_indicator (root_k_meas k),
      ← integral_indicator (root_k_meas k)]
    apply Eq.trans _ he
    apply integral_congr_ae
    filter_upwards with o
    simp only [b, E, Set.indicator, Set.mem_ofPred_eq, prod_insert hi]
    split_ifs <;> ring

lemma meas_kprod {c : Offspring → ℝ} (mc : Measurable c) :
    Measurable (fun o : Offspring => ∏ i ∈ range (o []), c (child i o)) := by
  let u (p : Offspring × ℕ) := ∏ i ∈ range p.2, c (child i p.1)
  have h : Measurable u := measurable_from_prod_countable_left fun k =>
    Finset.measurable_prod (range k) fun j _ => mc.comp (child_meas j)
  exact h.comp (measurable_id.prodMk (measurable_pi_apply []))

lemma tree_prod_bound (μ : PMF ℕ) (X c : Offspring → ℝ) (ix : Integrable X (treeLaw μ))
    (mc : Measurable c) (bc : ∃ C : ℝ, ∀ o, ‖c o‖ ≤ C)
    {z b r : ℝ} (hz : 0 ≤ z) (h1 : z ≤ 1) (hb : 0 ≤ b)
    (hn : 0 ≤ ∫ o, c o ∂treeLaw μ) (hc : (∫ o, c o ∂treeLaw μ) ≤ z)
    (h : ∀ o, X o ≤ r + b * ∏ i ∈ range (o []), c (child i o)) :
    (∫ o, X o ∂treeLaw μ) ≤ r + b * f μ z := by
  obtain ⟨C,hC⟩ := bc
  have ha : HasSum (fun k : ℕ => (μ k).toReal) 1 := (pmf_eq μ) ▸ (pmf_summable μ).hasSum
  have hx := (ha.mul_left r).add ((f_sum μ hz h1).mul_left b)
  rw [mul_one] at hx
  apply hasSum_le _ (sum_layers (measurable_pi_apply []) ix) hx
  intro k
  let E := {o : Offspring | o [] = k}
  let F (o : Offspring) := ∏ i ∈ range k, c (child i o)
  have iF : Integrable F (treeLaw μ) := Integrable.of_bound
    (Finset.measurable_prod (range k) (fun j _ => mc.comp (child_meas j))).aestronglyMeasurable
    (C^k) (ae_of_all _ fun o => by
      unfold F
      rw [norm_prod]
      simpa using prod_le_prod (s := range k) (f := fun i => ‖c (child i o)‖)
        (g := fun _ => C) (fun _ _ => norm_nonneg _) (fun _ _ => hC _))
  refine le_trans (setIntegral_mono_on ix.integrableOn
    ((integrable_const r).add (iF.const_mul b)).integrableOn (root_k_meas k)
    (fun o ho => show X o ≤ r + b * F o from by
      have u := h o
      rw [show o [] = k from ho] at u
      exact u)) ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) (iF.const_mul b).integrableOn,
    setIntegral_const,integral_const_mul,smul_eq_mul,root_mass]
  unfold F
  rw [root_prod _ _ _ _ mc,card_range,mul_comm _ r]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hn hc k) ENNReal.toReal_nonneg) hb)
end GW

namespace GW

noncomputable def mean (μ : PMF ℕ) := ∫ o, (o []:ℝ) ∂treeLaw μ

lemma children_integral (μ : PMF ℕ)
    (hm : (∑' k : ℕ, (k : ℝ≥0∞) * μ k) < ⊤)
    (y : Offspring → ℝ) (my : Measurable y) (hy : ∀ o, 0 ≤ y o ∧ y o ≤ 2) :
    Integrable (fun o : Offspring => ∑ i ∈ range (o []), y (child i o)) (treeLaw μ) ∧
    (∫ o, ∑ i ∈ range (o []), y (child i o) ∂treeLaw μ) = mean μ * ∫ o, y o ∂treeLaw μ := by
  have hdeg := degree_finite μ hm
  let H (o : Offspring) := ∑ i ∈ range (o []), y (child i o)
  have hi : Integrable H (treeLaw μ) := by
    apply (hdeg.mul_const 2).mono' (root_sum_meas _ my).aestronglyMeasurable
    filter_upwards with o
    rw [Real.norm_of_nonneg (sum_nonneg fun i _ => (hy _).1)]
    simpa only [card_range,nsmul_eq_mul] using
      sum_le_card_nsmul (range (o [])) (fun i => y (child i o)) 2 (fun _ _ => (hy _).2)
  refine ⟨hi,?_⟩
  let F := fun (i : ℕ) (p : PairTree) => y (child i p.1)
  have mf (i) : Measurable (F i) := my.comp ((child_meas i).comp measurable_fst)
  have bf (k : ℕ) : ∃ c : ℝ, ∀ i ∈ range k, ∀ p : PairTree, p.1 [] = k → ‖F i p‖ ≤ c := by
    refine ⟨2,fun i _ p _ => ?_⟩
    exact (Real.norm_of_nonneg (hy _).1).trans_le (hy _).2
  have mi : Integrable y (treeLaw μ) :=
    .of_bound my.aestronglyMeasurable 2 (ae_of_all _ fun o =>
      (Real.norm_of_nonneg (hy o).1).trans_le (hy o).2)
  have e : (fun p : PairTree => ∑ i ∈ range (p.1 []), F i (swapTree i p)) =
      fun p : PairTree => (p.1 []:ℝ) * y p.2 := by
    funext p
    simp [F,swapTree,child_plant]
  have hj := hdeg.mul_prod mi
  rw [← e] at hj
  have eq := swap_sum μ mf bf (hi.comp_fst (treeLaw μ)) hj
  change (∫ p, H p.1 ∂(treeLaw μ).prod (treeLaw μ)) = ∫ p, _ ∂_ at eq
  rw [integral_fun_fst,probReal_univ,one_smul,e] at eq
  exact eq.trans (integral_prod_mul (μ := treeLaw μ) (ν := treeLaw μ) (fun o : Offspring => (o []:ℝ)) y)

namespace Response

variable {A : Screen} {L : ℝ} (Y : Response A L) (B : Screen)

lemma cut_meas (d : ℕ) : Measurable (Y.cut B d) := by
  induction d with
  | zero => exact Y.meas 0
  | succ d ih =>
    have s := root_sum_meas _ ((Y.meas d).sub ih)
    exact Measurable.ite (B.meas _) (measurable_const.max
      ((Y.meas _).sub (((Y.meas _).pow_const 2).mul s))) measurable_const

lemma err_meas (d : ℕ) : Measurable (Y.err B d) := (Y.meas d).sub (Y.cut_meas B d)

lemma err_range (d : ℕ) (o : Offspring) : 0 ≤ Y.err B d o ∧ Y.err B d o ≤ 2 :=
  ⟨Y.err_nonneg B d o,(sub_le_self _ (Y.cut_range B _ _).1).trans (Y.bound _ _)⟩

lemma err_int (μ : PMF ℕ) (d : ℕ) : Integrable (Y.err B d) (treeLaw μ) :=
  .of_bound (Y.err_meas B d).aestronglyMeasurable 2 (ae_of_all _ fun o =>
    (Real.norm_of_nonneg (Y.err_nonneg B d o)).trans_le (Y.err_range B d o).2)

end Response
end GW

namespace GW

def bad (A : Screen) (d : ℕ) : Set Offspring := (A.good (d+1))ᶜ

lemma bad_meas (A : Screen) (d : ℕ) : MeasurableSet (bad A d) :=
  (A.meas _).compl

def Regular (μ : PMF ℕ) {A : Screen} {L : ℝ} (Y : Response A L) (c : ℝ) : Prop :=
  ∃ V : ℕ → Offspring → ℝ, (∀ d, Measurable (V d)) ∧
    (∀ d o, c ≤ V d o ∧ V d o ≤ 1) ∧
    ∀ d : ℕ, ∀ e : Offspring → ℝ, Measurable e → (∀ o, 0 ≤ e o ∧ e o ≤ 2) →
    (∫ o, V (d+1) o * (Y.y (d+1) o)^2 * ∑ i ∈ range (o []), e (child i o) ∂treeLaw μ) ≤
      ∫ o, V d o * e o ∂treeLaw μ

lemma expected_err {μ : PMF ℕ} (hm : (∑' k : ℕ, (k : ℝ≥0∞) * μ k) < ⊤)
    {A : Screen} {L : ℝ} {Y : Response A L} (B : Screen) {c p : ℝ}
    (hc : 0 < c) (hreg : Regular μ Y c)
    (hrare : ∀ d, (treeLaw μ).real (bad B d) ≤ p) (d : ℕ) :
    (∫ o, Y.err B d o ∂treeLaw μ) ≤ d * (2*p)/c := by
  obtain ⟨V,mv,hv,reg⟩ := hreg
  have v0 (n o) := hc.le.trans (hv n o).1
  have vi (n) : Integrable (fun o => V n o * Y.err B n o) (treeLaw μ) := by
    apply (Y.err_int B μ n).mono' ((mv n).mul (Y.err_meas B n)).aestronglyMeasurable
    filter_upwards with o
    simp only [Pi.mul_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (v0 _ _) (Y.err_nonneg _ _ _))]
    exact mul_le_of_le_one_left (Y.err_nonneg _ _ _) (hv _ _).2
  have h (n : ℕ) : (∫ o, V n o * Y.err B n o ∂treeLaw μ) ≤ n * (2*p) := by
    induction n with
    | zero => simp [Response.err,Response.cut]
    | succ n ih =>
      let J := (bad B n).indicator (fun _ => (2:ℝ))
      let T (o) := V (n+1) o * Y.y (n+1) o ^ 2 * Y.total B n o
      have it : Integrable T (treeLaw μ) := by
        have a := children_integral μ hm _ (Y.err_meas B n) (Y.err_range B n)
        have mt : Measurable (Y.total B n) := root_sum_meas _ (Y.err_meas B n)
        apply (a.1.const_mul 4).mono' (((mv _).mul
          ((Y.meas _).pow_const 2)).mul mt).aestronglyMeasurable
        filter_upwards with o
        simp only [Pi.mul_apply]
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (v0 _ _) (sq_nonneg _))
          (Y.total_nonneg _ _ _))]
        apply mul_le_mul_of_nonneg_right _ (Y.total_nonneg _ _ _)
        exact (mul_le_of_le_one_left (sq_nonneg _) (hv _ _).2).trans
          ((pow_le_pow_left₀ (Y.pos _ _) (Y.bound _ _) 2).trans (by norm_num))
      have ij : Integrable J (treeLaw μ) := (integrable_const _).indicator (bad_meas B n)
      have step (o : Offspring) : V (n+1) o * Y.err B (n+1) o ≤ J o + T o := by
        apply le_trans (mul_le_mul_of_nonneg_left (Y.err_le B n o) (v0 _ _))
        rw [mul_add,← mul_assoc]
        refine add_le_add ?_ le_rfl
        by_cases hb : o ∈ B.good (n+1)
        · simp [J,bad,hb]
        · simp only [J,Set.indicator,bad,Set.mem_compl_iff,hb,not_false_eq_true,if_true,if_false]
          linarith [(hv (n+1) o).2]
      apply le_trans (integral_mono (vi _) (ij.add it) step)
      rw [integral_add' ij it,Nat.cast_succ,add_mul,one_mul,add_comm ((n:ℝ)*(2*p))]
      apply add_le_add _ ((reg n _ (Y.err_meas B n) (Y.err_range B n)).trans ih)
      unfold J
      rw [integral_indicator (bad_meas B n),setIntegral_const,smul_eq_mul]
      linarith [hrare n]
  rw [le_div_iff₀ hc,mul_comm,← integral_const_mul]
  exact (integral_mono ((Y.err_int B μ d).const_mul _) (vi _)
    (fun o => mul_le_mul_of_nonneg_right (hv _ _).1 (Y.err_nonneg B d o))).trans (h d)

noncomputable def goodReturn (μ : PMF ℕ) (A : Screen) (t : ℕ) :=
  (∫ o in Live, killed A (t+1) o t [] ∂treeLaw μ)/(treeLaw μ).real Live

lemma goodReturn_all (μ : PMF ℕ) (t : ℕ) : goodReturn μ noCut t = annealedReturn μ t := by
  unfold goodReturn annealedReturn
  simp_rw [noCut_eq (t+1) _ t [] (by simp)]
  rfl

lemma killed_int (μ : PMF ℕ) (A : Screen) (d t : ℕ) :
    Integrable (fun o => killed A d o t []) (treeLaw μ) :=
  Integrable.of_bound (killed_meas _ _ _ _).aestronglyMeasurable 1
    (ae_of_all _ fun _o => (Real.norm_of_nonneg (killed_nn _ _ _ _ _)).trans_le
      ((killed_le _ _ _ _ _).trans (return_range _ _ _).2))

lemma goodReturn_le {μ : PMF ℕ} (P : Law μ) {A : Screen} {L : ℝ}
    (Y : Response A L) (hL : 0 < L) (t : ℕ) : goodReturn μ A t ≤ L^t := by
  rw [goodReturn, div_le_iff₀ P.live,mul_comm]
  have e : (treeLaw μ).real Live * L^t = ∫ _o in Live, L^t ∂treeLaw μ := by
    rw [setIntegral_const,smul_eq_mul]
  rw [e]
  refine setIntegral_mono_on (killed_int _ _ _ _).integrableOn (integrable_const _)
    live_meas fun o ho => ?_
  simpa only [weight,mul_one] using killed_sup Y (t+1) ho hL t []

lemma goodReturn_drop {μ : PMF ℕ} (P : Law μ)
    (hm : (∑' k : ℕ, (k : ℝ≥0∞) * μ k) < ⊤)
    {A : Screen} {L : ℝ} {Y : Response A L} (B : Screen) {c p gap : ℝ}
    (hL : 0 < L) (hg : 0 < gap) (hc : 0 < c) (hreg : Regular μ Y c)
    (hrare : ∀ d, (treeLaw μ).real (bad B d) ≤ p) (t : ℕ) :
    goodReturn μ A t ≤ goodReturn μ B t +
      (L+gap)^t * (p + mean μ * (t*(2*p)/c)/gap)/(treeLaw μ).real Live := by
  let J := (bad B t).indicator (fun _ => (1:ℝ))
  let X (o) := J o + Y.total B t o / gap
  have ij : Integrable J (treeLaw μ) := (integrable_const _).indicator (bad_meas B t)
  have it := children_integral μ hm _ (Y.err_meas B t) (Y.err_range B t)
  have ix : Integrable X (treeLaw μ) := ij.add (it.1.div_const gap)
  have ip : ∀ o, 0 ≤ X o := fun o => add_nonneg
    (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    (div_nonneg (Y.total_nonneg B t o) hg.le)
  have bound : (∫ o in Live, X o ∂treeLaw μ) ≤ p + mean μ * (t*(2*p)/c)/gap := by
    apply le_trans (setIntegral_le_integral ix (ae_of_all _ ip))
    unfold X Response.total
    rw [integral_add ij (it.1.div_const gap), integral_div]
    apply add_le_add
    · unfold J
      rw [integral_indicator (bad_meas B t),setIntegral_const,smul_eq_mul,mul_one]
      exact hrare t
    · rw [it.2]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (expected_err hm B hc hreg hrare t)
        (integral_nonneg (fun _ => Nat.cast_nonneg _))) hg.le
  unfold goodReturn
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ P.live.le
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left bound (by positivity)))
  rw [← integral_const_mul, ← integral_add (killed_int μ B (t+1) t).integrableOn
    (ix.const_mul _).integrableOn]
  apply setIntegral_mono_on (killed_int _ _ _ _).integrableOn
    ((killed_int _ _ _ _).add (ix.const_mul _)).integrableOn live_meas
  intro o ho
  simpa only [Pi.add_apply,X,J,Set.indicator,bad,Set.mem_compl_iff,ite_not] using
    Y.killed_compare B hg hL t ho t

end GW

namespace GW

def UpperInput (μ : PMF ℕ) : Prop :=
  ∀ R : ℝ, 0 < R → R < action μ →
  ∃ M c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧
    ∀ h : ℝ, 0 ≤ h → h ≤ h₀ →
      ∃ s : Size h M, Regular μ s.response c ∧
        (0 < h → ∀ d, (treeLaw μ).real (bad (gate h M) d) ≤ Real.exp (-R/h))

lemma scale_small {a h₀ : ℝ} (ha : 0 ≤ a) (hh : 0 < h₀) :
    ∀ᶠ n : ℕ in atTop, let t := (2*(n:ℝ))^((1:ℝ)/3)
    0 < t ∧ 0 ≤ a/t ∧ a/t ≤ h₀ ∧ t^3 = ((2*n:ℕ):ℝ) := by
  filter_upwards [time_to_top.eventually (eventually_gt_atTop 0),
    time_to_top.eventually (eventually_ge_atTop (a/h₀))] with n hp hl
  refine ⟨hp,div_nonneg ha hp.le,?_,?_⟩
  · rw [div_le_iff₀ hp,mul_comm]
    exact (div_le_iff₀ hh).mp hl
  · rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
    norm_num

lemma scale_power {t a : ℝ} {k : ℕ} (ht : 0 < t) (hc : t^3 = k)
    (hL : 0 < lam (a/t)) (u : ℝ) (hu : 0 ≤ u) :
    (lam (a/t)+u)^k ≤ Real.exp (u*t^3-(a^2/2)*t) := by
  have h : lam (a/t)+u ≤ Real.exp (u-(a/t)^2/2) := by
    unfold lam
    linarith [Real.add_one_le_exp (u-(a/t)^2/2)]
  apply (pow_le_pow_left₀ (by positivity) h k).trans
  rw [← Real.exp_nat_mul,← hc]
  exact le_of_eq (by congr 1; field_simp)

lemma absorb {δ q : ℝ} (hd : 0 < δ) (hq : 0 < q) (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, Real.exp 1 * (1 + C*t^6)/q ≤ Real.exp (δ*t) := by
  have tend : Tendsto (fun t : ℝ => δ*t) atTop atTop :=
    tendsto_id.const_mul_atTop hd
  have e := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 6).comp tend
  have a := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tend)
  have lim : Tendsto (fun t : ℝ => Real.exp 1 *
      (Real.exp (-(δ*t)) + (C/δ^6) * ((δ*t)^6 * Real.exp (-(δ*t)))) / q) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,add_zero,zero_div] using
      ((a.add (e.const_mul (C/δ^6))).const_mul (Real.exp 1)).div_const q
  filter_upwards [lim.eventually_lt_const zero_lt_one] with t h
  rw [← div_le_one (Real.exp_pos _),div_eq_mul_inv,← Real.exp_neg]
  exact le_trans (le_of_eq (by field_simp)) h.le

lemma grid_cost {μ : PMF ℕ} (P : Law μ) {R u b c : ℝ}
    (hr : u^3 < R) (hb : 0 < b) (hc : 0 < c) (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, let t := (2*(n:ℝ))^((1:ℝ)/3)
    0 < t → t^3 = ((2*n:ℕ):ℝ) → 0 < lam (a/t) →
      let p := Real.exp (-R/(b/t))
      (lam (a/t)+1/t^3)^(2*n) *
        (p + mean μ * (((2*n:ℕ):ℝ)*(2*p)/c)/(1/t^3))/(treeLaw μ).real Live ≤
        Real.exp (-(a^2/2 + u^3/b)*t) := by
  let δ := (R-u^3)/b
  have hd := div_pos (sub_pos.mpr hr) hb
  filter_upwards [time_to_top.eventually (absorb hd P.live (2*mean μ/c))] with n ha
  intro t ht ht3 hl p
  have pp : 0 < p := Real.exp_pos _
  let q := (treeLaw μ).real Live
  have hq : 0 < q := P.live
  have mn : 0 ≤ mean μ := integral_nonneg (fun _ => Nat.cast_nonneg _)
  have hpow := scale_power ht ht3 hl (1/t^3) (by positivity)
  rw [one_div_mul_cancel (by positivity : t^3 ≠ 0)] at hpow
  have hstep : Real.exp 1 * (1 + 2*mean μ/c*t^6)/q ≤ Real.exp (δ*t) := ha
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hpow (by positivity)) hq.le) ?_
  calc
    _ = Real.exp (-(a^2/2)*t-R/(b/t)) * (Real.exp 1 * (1 + 2*mean μ/c*t^6)/q) := by
      rw [← ht3,Real.exp_sub,Real.exp_sub]
      unfold p q
      rw [neg_div,Real.exp_neg, neg_mul, Real.exp_neg]
      field_simp
    _ ≤ _ := by
      apply le_trans (mul_le_mul_of_nonneg_left hstep (Real.exp_pos _).le)
      rw [← Real.exp_add]
      unfold δ
      exact le_of_eq (by congr 1; field_simp; ring)

theorem loop_reduction
    (input : ∀ μ : PMF ℕ,
      (∑' k : ℕ, (k : ℝ≥0∞) * μ k) < ⊤ →
      1 < (∑' k : ℕ, (k : ℝ≥0∞) * μ k) → Law μ → UpperInput μ) :
    OMA.R_arxiv_2603_00344_R1_H3_R1.H3 := by
  intro μ hm hs h01 f g A hA u hu hu3
  obtain ⟨R,hR,hA'⟩ := exists_between hu3
  have P := law_of_pmf μ hm hs h01
  obtain ⟨M,c,h₀,hc,hh,F⟩ := input μ hm hs P R (lt_trans (by positivity) hR) hA'
  let T (n : ℕ) := (2*(n:ℝ))^((1:ℝ)/3)
  refine ⟨fun a n => goodReturn μ (gate (a/T n) M) (2*n),?_,?_,?_⟩
  · intro n
    simp only [zero_div, gate_zero,goodReturn_all]
  · intro a ha
    filter_upwards [scale_small ha.le hh] with n hn
    obtain ⟨hp,hl,hb,ht⟩ := hn
    obtain ⟨s,_⟩ := F _ hl hb
    apply le_trans (goodReturn_le P s.response s.lam_pos (2*n))
    simpa only [add_zero,zero_mul,zero_sub,neg_mul] using
      scale_power hp ht s.lam_pos 0 le_rfl
  · intro a b ha hab
    have hb := ha.trans_lt hab
    filter_upwards [scale_small ha hh,scale_small hb.le hh,grid_cost P hR hb hc a] with n hn hn' hr
    obtain ⟨hp,hl,hu,ht⟩ := hn
    obtain ⟨_,hl',hu',_⟩ := hn'
    obtain ⟨s,reg,_⟩ := F _ hl hu
    obtain ⟨_,_,rare⟩ := F _ hl' hu'
    exact le_trans (goodReturn_drop P hm _ s.lam_pos
      (show 0 < 1/(T n)^3 from by change 0 < T n at hp; positivity)
      hc reg (rare (div_pos hb hp)) (2*n)) (add_le_add le_rfl (hr hp ht s.lam_pos))

end GW

namespace GW

theorem from_local_estimates
    (input : ∀ μ : PMF ℕ,
      (∑' k : ℕ, (k : ℝ≥0∞) * μ k) < ⊤ →
      1 < (∑' k : ℕ, (k : ℝ≥0∞) * μ k) → Law μ → UpperInput μ) :
    type_of% @OMA.S_arxiv_2603_00344.main := by
  have loops := loop_reduction input
  exact assemble loops

end GW

namespace GW

lemma int_variable_sum {α : Type} [MeasurableSpace α] {ν : Measure α}
    (k : α → ℕ) (mk : Measurable k) (hi : Integrable (fun o => (k o:ℝ)) ν)
    {F : ℕ → α → ℝ} (mf : ∀ i, Measurable (F i))
    {b : ℝ} (hb : ∀ i o, ‖F i o‖ ≤ b) :
    Integrable (fun o => ∑ i ∈ range (k o), F i o) ν := by
  let u (p : α × ℕ) := ∑ i ∈ range p.2, F i p.1
  have mu : Measurable u := measurable_from_prod_countable_left fun n =>
    Finset.measurable_sum (range n) (fun i _ => mf i)
  apply (hi.mul_const b).mono' (mu.comp (measurable_id.prodMk mk)).aestronglyMeasurable
  filter_upwards with o
  apply le_trans (norm_sum_le _ _)
  simpa only [id_eq,nsmul_eq_mul,card_range] using sum_le_card_nsmul (range (k o))
    (fun i => ‖F i o‖) b (fun i _ => hb i o)

noncomputable def dual (δ c r : ℝ) := r/(r+(1-r)*(c+δ))

lemma dual_range {δ c r : ℝ} (hd : 0 < δ) (hc : 0 ≤ c) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ dual δ c r ∧ dual δ c r ≤ 1 := by
  have h := mul_nonneg (sub_nonneg.mpr hr1) (add_nonneg hc hd.le)
  exact ⟨div_nonneg hr (add_nonneg hr h),div_le_one_of_le₀ (le_add_of_nonneg_right h)
    (add_nonneg hr h)⟩

lemma dual_anti {δ c r s : ℝ} (hd : 0 < δ) (hc : 0 ≤ c) (hr : 0 ≤ r) (hrs : r ≤ s)
    (hs1 : s ≤ 1) : dual δ c r ≤ dual δ c s := by
  have hp (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) : 0 < x+(1-x)*(c+δ) := by
    rcases hx'.eq_or_lt with e|h
    · simp [e]
    · exact add_pos_of_nonneg_of_pos hx
        (mul_pos (sub_pos.mpr h) (add_pos_of_nonneg_of_pos hc hd))
  unfold dual
  rw [div_le_div_iff₀ (hp r hr (hrs.trans hs1)) (hp s (hr.trans hrs) hs1)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hrs) (add_nonneg hc hd.le)]

lemma dual_ideal {v r δ : ℝ} (hv : 0 ≤ v) (hr : 0 ≤ r) (hr1 : r ≤ 1) (hd : 0 < δ) :
    dual δ (v/(1+v)) r * ((1+v)⁻¹)^2 ≤
      (1+δ) * r / ((1+v)*(v+r+δ)) := by
  have hp : 0 < r+(1-r)*(v/(1+v)+δ) := by
    rcases hr1.eq_or_lt with e|h
    · simp [e]
    · have : 0 < 1-r := sub_pos.mpr h
      positivity
  have h : 0 < 1+v := by positivity
  unfold dual
  rw [inv_pow,← div_eq_mul_inv,div_div,div_le_div_iff₀]
  · have e : (v+r+δ) ≤ (1+δ)*(v+r+(1-r)*δ*(1+v)) := by
      have a := mul_nonneg (sub_nonneg.mpr hr1) (mul_nonneg hd.le hv)
      have b := mul_nonneg (sub_nonneg.mpr hr1) (mul_nonneg (sq_nonneg δ) h.le)
      nlinarith only [a,b,mul_nonneg hd.le hv]
    apply le_trans (le_of_eq (by ring : r*((1+v)*(v+r+δ)) = r*(1+v)*(v+r+δ)))
    apply le_trans (mul_le_mul_of_nonneg_left e (mul_nonneg hr h.le))
    exact le_of_eq (by field_simp; ring)
  · positivity
  · positivity

noncomputable def strength (h M : ℝ) (d : ℕ) (o : Offspring) :=
  max (lam h - forward h M d o) 0

lemma strength_range {h M : ℝ} (s : Size h M) (d : ℕ) (o : Offspring) :
    0 ≤ strength h M d o ∧ strength h M d o ≤ 1 :=
  ⟨le_max_right _ _,max_le ((sub_le_self _ (s.forward_range _ _).1).trans
    (sub_le_self _ (by positivity))) zero_le_one⟩

lemma strength_meas (h M : ℝ) (d : ℕ) : Measurable (strength h M d) :=
  (measurable_const.sub (forward_meas h M d)).max measurable_const

noncomputable def fieldAt (h M δ : ℝ) (d : ℕ) (p : PairTree) :=
  dual δ (strength h M d p.1) (strength h M d p.2)

lemma fieldAt_meas (h M δ : ℝ) (d : ℕ) : Measurable (fieldAt h M δ d) := by
  have a : Measurable (fun p : PairTree => strength h M d p.1) := (strength_meas h M d).comp measurable_fst
  have b : Measurable (fun p : PairTree => strength h M d p.2) := (strength_meas h M d).comp measurable_snd
  exact b.div (b.add ((measurable_const.sub b).mul (a.add measurable_const)))

noncomputable def weightAt (μ : PMF ℕ) (h M δ : ℝ) (d : ℕ) (o : Offspring) :=
  ∫ x, fieldAt h M δ d (o,x) ∂treeLaw μ

noncomputable def transfer (h M δ : ℝ) (d : ℕ) (o x : Offspring) :=
  ∑ i ∈ range (o []), dual δ (strength h M (d+1) (plant i o x)) (strength h M d (child i o)) *
    (forward h M (d+1) (plant i o x))^2

lemma Size.transfer_int {μ : PMF ℕ} {h M δ : ℝ} (s : Size h M)
    (hm : (∑' k : ℕ, (k : ℝ≥0∞) * μ k) < ⊤)
    (hd : 0 < δ) (d : ℕ) (x : Offspring) :
    Integrable (fun o => transfer h M δ d o x) (treeLaw μ) := by
  unfold transfer
  apply int_variable_sum _ (measurable_pi_apply _) (degree_finite μ hm) (b := 4)
  · intro i
    have a := ((swapTree_meas i).comp (measurable_id.prodMk
      (measurable_const (a := x)))).fst
    exact (((strength_meas _ _ _).comp (child_meas i)).div
      (((strength_meas _ _ _).comp (child_meas i)).add
        ((measurable_const.sub ((strength_meas _ _ _).comp (child_meas i))).mul
          (((strength_meas _ _ _).comp a).add measurable_const)))).mul
      (((forward_meas _ _ _).comp a).pow_const 2)
  · intro i o
    have a := dual_range hd (strength_range s (d+1) (plant i o x)).1
      (strength_range s d (child i o)).1 (strength_range s d (child i o)).2
    have b := s.forward_range (d+1) (plant i o x)
    rw [Real.norm_of_nonneg (mul_nonneg a.1 (sq_nonneg _))]
    exact (mul_le_of_le_one_left (sq_nonneg _) a.2).trans
      ((pow_le_pow_left₀ b.1 (b.2.trans (s.cap_bounds _).2) 2).trans (by norm_num))

lemma regular_of_dual {μ : PMF ℕ} {h M δ c : ℝ} (s : Size h M)
    (hm : (∑' k : ℕ, (k : ℝ≥0∞) * μ k) < ⊤)
    (hd : 0 < δ)
    (lo : ∀ d o, c ≤ weightAt μ h M δ d o)
    (con : ∀ d x, (∫ o, transfer h M δ d o x ∂treeLaw μ) ≤ weightAt μ h M δ d x) :
    Regular μ s.response c := by
  let V := weightAt μ h M δ
  have vm (d) : Measurable (V d) :=
    (fieldAt_meas h M δ d).stronglyMeasurable.integral_prod_right'.measurable
  have rng (d : ℕ) (o x : Offspring) :
      0 ≤ fieldAt h M δ d (o,x) ∧ fieldAt h M δ d (o,x) ≤ 1 :=
    dual_range hd (strength_range s _ _).1 (strength_range s _ _).1 (strength_range s _ _).2
  have vn (d o) : 0 ≤ V d o := integral_nonneg fun x => (rng d o x).1
  have vu (d o) : V d o ≤ 1 := by
    have m := (fieldAt_meas h M δ d).comp (measurable_const (a := o) |>.prodMk measurable_id)
    have hi : Integrable (fun x => fieldAt h M δ d (o,x)) (treeLaw μ) :=
      Integrable.of_bound m.aestronglyMeasurable 1 (ae_of_all _ fun x =>
        (Real.norm_of_nonneg (rng d o x).1).trans_le (rng d o x).2)
    exact (integral_mono hi (integrable_const (1:ℝ)) (fun x => (rng d o x).2)).trans_eq
      (by simp)
  refine ⟨V,vm,fun d o => ⟨lo d o,vu d o⟩,?_⟩
  intro d e me he
  let P := treeLaw μ
  let F (i : ℕ) (p : PairTree) := fieldAt h M δ (d+1) p *
    forward h M (d+1) p.1 ^ 2 * e (child i p.1)
  have mf (i) : Measurable (F i) := ((fieldAt_meas _ _ _ _).mul
    (((forward_meas h M (d+1)).comp measurable_fst).pow_const 2)).mul
      ((me.comp (child_meas i)).comp measurable_fst)
  have bf (i p) : ‖F i p‖ ≤ 8 := by
    have y0 := (s.forward_range (d+1) p.1).1
    have y2 := (s.forward_range (d+1) p.1).2.trans (s.cap_bounds _).2
    have a := rng (d+1) p.1 p.2
    unfold F
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg a.1 (sq_nonneg _)) (he _).1)]
    exact (mul_le_mul (mul_le_mul a.2 (pow_le_pow_left₀ y0 y2 2)
      (sq_nonneg _) zero_le_one) (he _).2 (he _).1 (by norm_num)).trans (by norm_num)
  let k (p : PairTree) := p.1 []
  have mk : Measurable k := (measurable_pi_apply []).comp measurable_fst
  have ki := (degree_finite μ hm).comp_fst P
  have i1 := int_variable_sum k mk ki mf bf
  have i2 := int_variable_sum k mk ki (F := fun i p => F i (swapTree i p))
    (fun i => (mf i).comp (swapTree_meas i)) (fun i p => bf i (swapTree i p))
  have eq := swap_sum μ mf (fun _ => ⟨8,fun i _ p _ => bf i p⟩) i1 i2
  rw [integral_prod _ i1, integral_prod_symm _ i2] at eq
  have i3 : Integrable (fun o => V d o * e o) P :=
    Integrable.of_bound ((vm d).mul me).aestronglyMeasurable 2
      (ae_of_all _ fun o => (Real.norm_of_nonneg (mul_nonneg (vn d o) (he o).1)).trans_le
        ((mul_le_of_le_one_left (he o).1 (vu d o)).trans (he o).2))
  apply le_trans (le_of_eq ?_) (eq.trans_le (integral_mono i2.integral_prod_right i3 ?_))
  · apply integral_congr_ae
    filter_upwards with o
    simp only [F,k,← mul_sum,integral_mul_const]
    rfl
  · intro x
    have it := int_variable_sum (fun o : Offspring => o []) (measurable_pi_apply [])
      (degree_finite μ hm) (F := fun i o => F i (swapTree i (o,x)))
      (fun i => (mf i).comp ((swapTree_meas i).comp (measurable_id.prodMk measurable_const)))
      (fun i o => bf i _)
    apply le_trans _ (mul_le_mul_of_nonneg_right (con d x) (he x).1)
    rw [← integral_mul_const]
    have ib := s.transfer_int hm hd d x
    apply integral_mono it (ib.mul_const _)
    intro o
    simp only [transfer,sum_mul]
    apply sum_le_sum
    intro i _
    simp only [F,swapTree,fieldAt,child_plant,if_true]
    apply mul_le_mul_of_nonneg_right _ (he x).1
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact dual_anti hd (strength_range s _ _).1 (strength_range s _ _).1
      (max_le_max_right 0 (sub_le_sub_left (s.forward_mono _ (Nat.le_succ d)) _))
      (strength_range s _ _).2

end GW

namespace GW

lemma extinction_bound (μ : PMF ℕ) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hf : f μ z ≤ z) : (treeLaw μ).real Liveᶜ ≤ f μ z := by
  have h (d : ℕ) : (treeLaw μ).real (dead d) ≤ f μ z := by
    induction d with
    | zero => simpa [dead_zero] using (show 0 ≤ f μ z from tsum_nonneg fun k => by positivity)
    | succ d ih =>
      have htop (k : ℕ) : μ k * treeLaw μ (dead d)^k ≠ ⊤ :=
        ENNReal.mul_ne_top (μ.apply_ne_top k) (ENNReal.pow_ne_top (measure_ne_top _ _))
      have hs := ENNReal.summable_toReal (show (∑' k, μ k * treeLaw μ (dead d)^k) ≠ ⊤ by
        rw [← dead_prob]; exact measure_ne_top _ _)
      rw [Measure.real,dead_prob,ENNReal.tsum_toReal_eq htop]
      apply hasSum_le _ hs.hasSum (f_sum μ hz hz1)
      intro k
      rw [ENNReal.toReal_mul,ENNReal.toReal_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg (ih.trans hf) k)
        ENNReal.toReal_nonneg
  rw [Live,live_eq,compl_compl]
  apply le_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iUnion_atTop (μ := treeLaw μ) dead_mono))
  exact Eventually.of_forall h

lemma exp_half {s : ℝ} (hs : 0 < s) : Real.exp (-(s/2)) ≤ 8/s := by
  rw [Real.exp_neg,inv_eq_one_div,div_le_div_iff₀ (Real.exp_pos _) hs]
  linarith [Real.add_one_le_exp (s/2)]

lemma exp_shrink {s D : ℝ} (hs : 0 < s) (hd : 0 ≤ D) :
    Real.exp (-s*(D/(1+D))) ≤ 8/s + Real.exp (-s*D) := by
  have hp : 0 < 1+D := by positivity
  by_cases h : 1 ≤ D
  · apply le_trans _ (le_add_of_nonneg_right (Real.exp_pos _).le)
    apply le_trans _ (exp_half hs)
    apply Real.exp_le_exp.mpr
    have : 1/2 ≤ D/(1+D) := (le_div_iff₀ hp).mpr (by linarith)
    nlinarith
  let x := s*(D/(1+D))
  have hx : 0 ≤ x := by unfold x; positivity
  have hl : s*D/2 ≤ x := by
    have a : D/2 ≤ D/(1+D) := (le_div_iff₀ hp).mpr (by nlinarith)
    unfold x
    nlinarith
  have hg : x*(1+D) = s*D := by unfold x; field_simp
  have hq : s*(s*D-x) ≤ 8*Real.exp x := by
    have hd' : s*D-x = x*D := by linarith
    rw [hd']
    nlinarith only [mul_le_mul_of_nonneg_right hl hx,Real.quadratic_le_exp_of_nonneg hx,hx,
      sq_nonneg x]
  rw [neg_mul,neg_mul, Real.exp_neg]
  change (Real.exp x)⁻¹ ≤ 8/s + Real.exp (-(s*D))
  rw [← sub_le_iff_le_add, inv_eq_one_div]
  have hq' : (s*D-x)/Real.exp x ≤ 8/s :=
    (div_le_div_iff₀ (Real.exp_pos x) hs).mpr (by linarith)
  apply le_trans _ hq'
  rw [div_sub' (Real.exp_pos x).ne',div_le_div_iff_of_pos_right (Real.exp_pos x),
    ← Real.exp_add]
  linarith [Real.add_one_le_exp (x+ -(s*D))]

noncomputable def lap (h M s : ℝ) (d : ℕ) (o : Offspring) :=
  Real.exp (-s*(lam h - forward h M d o))

lemma lap_meas (h M s : ℝ) (d : ℕ) : Measurable (lap h M s d) :=
  (measurable_const.mul (measurable_const.sub (forward_meas h M d))).exp

namespace Size
variable {h M s : ℝ}

lemma lap_bound (a : Size h M) (hs : 0 < s) (d : ℕ) (o : Offspring) :
    ‖lap h M s d o‖ ≤ Real.exp (s*(2*h*M)) := by
  have hc : forward h M d o ≤ lam h + h*M := by
    apply (a.forward_range d o).2.trans
    unfold cap
    split
    · exact le_add_of_nonneg_right (mul_nonneg a.nn (zero_le_one.trans a.big))
    · exact le_rfl
  have he := mul_nonneg a.nn (zero_le_one.trans a.big)
  unfold lap
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
  nlinarith

lemma lap_int (a : Size h M) (hs : 0 < s) (μ : PMF ℕ) (d : ℕ) :
    Integrable (lap h M s d) (treeLaw μ) :=
  Integrable.of_bound (lap_meas h M s d).aestronglyMeasurable _
    (ae_of_all _ (a.lap_bound hs d))

lemma lap_step (a : Size h M) (hs : 0 < s) (d : ℕ) (o : Offspring) :
    lap h M s (d+1) o ≤ Real.exp (s*(2*h*M)) * (8/s) +
      Real.exp (s*(2*h*M)) * ∏ i ∈ range (o []), lap h M s d (child i o) := by
  let D := ∑ i ∈ range (o []), (lam h - forward h M d (child i o))
  have eq : (∏ i ∈ range (o []), lap h M s d (child i o)) = Real.exp (-s*D) := by
    unfold lap D
    rw [mul_sum,Real.exp_sum]
  rw [eq,← mul_add]
  by_cases hd : 0 ≤ D
  · apply le_trans _ (mul_le_mul_of_nonneg_left (exp_shrink hs hd) (Real.exp_pos _).le)
    rw [← Real.exp_add, lap, Real.exp_le_exp]
    let y := forward h M (d+1) o
    have hden : lam h + D = denom h (forward h M d) o := by
      unfold D denom
      rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
      ring
    have hy : (lam h+D)*y ≤ 1 := by
      rw [hden]
      unfold y
      rw [forward,← div_eq_mul_inv]
      exact (div_le_one (lt_of_lt_of_le (inv_pos.mpr (a.cap_bounds _).1)
        (le_max_left _ _))).mpr (le_max_right _ _)
    have hy2 : y ≤ 2 := (a.forward_range _ _).2.trans (a.cap_bounds o).2
    have he : h^2 ≤ h*M := by nlinarith [a.nn,a.small,le_mul_of_one_le_right a.nn a.big]
    have hy' : (1+D)*y ≤ 1+h^2 := by
      unfold lam at hy
      nlinarith only [hy,mul_le_mul_of_nonneg_left hy2 (sq_nonneg h)]
    have hx : D/(1+D) ≤ lam h - y + 2*h*M := by
      rw [div_le_iff₀ (by positivity : 0 < 1+D)]
      unfold lam
      nlinarith only [hy',he,mul_le_mul_of_nonneg_right he hd,
        mul_nonneg (sq_nonneg h) hd,sq_nonneg h]
    change -s*(lam h-y) ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left hx hs.le]
  · have he : 1 ≤ 8/s + Real.exp (-s*D) :=
      le_add_of_nonneg_of_le (by positivity) (Real.one_le_exp_iff.mpr (by nlinarith))
    apply le_trans _ (le_mul_of_one_le_right (Real.exp_pos _).le he)
    exact (Real.le_norm_self _).trans (a.lap_bound hs _ _)

end Size
end GW

namespace GW

namespace Size
variable {h M : ℝ}

lemma lap_mean (a : Size h M) (μ : PMF ℕ) {z s : ℝ}
    (hz : 0 ≤ z) (h1 : z ≤ 1) (hf : f μ z ≤ z) (hs : 0 < s)
    (hb : Real.exp (s*(2*h*M)) * (8/s + f μ z) ≤ z) (d : ℕ) :
    (∫ o, lap h M s d o ∂treeLaw μ) ≤ z := by
  induction d with
  | zero =>
    let J := Liveᶜ.indicator (fun _ => (1:ℝ))
    let b := Real.exp (s*(2*h*M))
    have mb : 0 ≤ b := (Real.exp_pos _).le
    have ij : Integrable J (treeLaw μ) := (integrable_const _).indicator live_meas.compl
    have h (o : Offspring) : lap h M s 0 o ≤ b * (8/s) + b * J o := by
      by_cases ho : survives o
      · simp only [J,Live,Set.indicator,Set.mem_compl_iff,Set.mem_ofPred_eq,ho,not_true_eq_false,
          if_false,mul_zero,add_zero,lap,forward,if_true,sub_zero]
        have hl : 1/2 ≤ lam h := by
          unfold lam
          linarith [pow_le_one₀ a.nn a.small (n := 2)]
        have hmul := mul_nonneg a.nn (zero_le_one.trans a.big)
        apply le_trans _ (mul_le_mul_of_nonneg_left (exp_half hs) mb)
        unfold b
        rw [← Real.exp_add, Real.exp_le_exp]
        nlinarith
      · have e : J o = 1 := Set.indicator_of_mem (show o ∈ Liveᶜ from ho) _
        rw [e,mul_one]
        exact ((Real.le_norm_self _).trans (a.lap_bound hs _ _)).trans
          (le_add_of_nonneg_left (by positivity))
    apply le_trans (integral_mono (a.lap_int hs μ 0)
      ((integrable_const _).add (ij.const_mul b)) h)
    rw [integral_add' (integrable_const _) (ij.const_mul b),integral_const,integral_const_mul,
      probReal_univ,one_smul,← mul_add]
    unfold J
    rw [integral_indicator (show MeasurableSet Liveᶜ from live_meas.compl),setIntegral_const,smul_eq_mul,mul_one]
    exact (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (extinction_bound μ hz h1 hf)) mb).trans hb
  | succ d ih =>
    apply le_trans (tree_prod_bound μ _ _ (a.lap_int hs μ (d+1)) (lap_meas h M s d)
      ⟨_, a.lap_bound hs d⟩ hz h1 (Real.exp_pos _).le
      (integral_nonneg (fun _ => (Real.exp_pos _).le)) ih (a.lap_step hs d))
    rw [← mul_add]
    exact hb

lemma strength_int (a : Size h M) (μ : PMF ℕ) (d : ℕ) :
    Integrable (strength h M d) (treeLaw μ) :=
  Integrable.of_bound (strength_meas _ _ _).aestronglyMeasurable 1
    (ae_of_all _ fun o => (Real.norm_of_nonneg (strength_range a d o).1).trans_le
      (strength_range a d o).2)

lemma mean_strength (a : Size h M) (μ : PMF ℕ) {z s : ℝ}
    (hz : 0 ≤ z) (h1 : z ≤ 1) (hf : f μ z ≤ z) (hs : 0 < s)
    (hb : Real.exp (s*(2*h*M)) * (8/s + f μ z) ≤ z) (d : ℕ) :
    (1-z)/s ≤ ∫ o, strength h M d o ∂treeLaw μ := by
  have h (o : Offspring) : 1 ≤ lap h M s d o + s * strength h M d o := by
    unfold lap
    have he : lam h - forward h M d o ≤ strength h M d o := le_max_left _ _
    linarith [Real.add_one_le_exp (-s*(lam h - forward h M d o)),
      mul_le_mul_of_nonneg_left he hs.le]
  have hi := integral_mono (integrable_const _) ((a.lap_int hs μ d).add
    ((a.strength_int μ d).const_mul s)) h
  rw [integral_const,probReal_univ,one_smul,integral_add' (a.lap_int hs μ d)
    ((a.strength_int μ d).const_mul s),integral_const_mul] at hi
  rw [div_le_iff₀ hs]
  linarith [a.lap_mean μ hz h1 hf hs hb d]

end Size

lemma Law.mean_strength {μ : PMF ℕ} (P : Law μ) (M : ℝ) :
    ∃ p : ℝ, 0 < p ∧ ∀ᶠ h : ℝ in 𝓝 0, Size h M →
      ∀ d, p ≤ ∫ o, strength h M d o ∂treeLaw μ := by
  obtain ⟨z,hz,hz1,hf,_⟩ := P.strict
  let s := 16/(z-f μ z)
  have hd := sub_pos.mpr hf
  have hs : 0 < s := by unfold s; positivity
  have he : 8/s + f μ z < z := by
    unfold s
    rw [div_div_eq_mul_div]
    linarith
  have lim : Tendsto (fun h : ℝ => Real.exp (s*(2*h*M))*(8/s + f μ z)) (𝓝 0)
      (𝓝 (8/s + f μ z)) := by
    have heq : 8/s+f μ z = Real.exp (s*(2*(0:ℝ)*M))*(8/s+f μ z) := by simp
    conv_rhs => rw [heq]
    exact (by fun_prop : Continuous (fun h : ℝ => Real.exp (s*(2*h*M))*(8/s+f μ z))).tendsto _
  refine ⟨(1-z)/s,div_pos (sub_pos.mpr hz1) hs,?_⟩
  filter_upwards [lim.eventually_lt_const he] with h hh
  intro a d
  exact a.mean_strength μ hz hz1.le hf.le hs hh.le d

end GW

namespace GW

lemma dual_denom {δ c r : ℝ} (hd : δ ≤ 1) (hc : 0 ≤ c) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    δ ≤ r+(1-r)*(c+δ) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hr1) hc]

lemma dual_first {δ c r x ε : ℝ} (hp : 0 < δ) (hd : δ ≤ 1)
    (hc : 0 ≤ c) (hx : 0 ≤ x) (hr : 0 ≤ r) (hr1 : r ≤ 1) (he : 0 ≤ ε) (he' : x ≤ c+ε) :
    dual δ c r ≤ dual δ x r + ε/δ := by
  let a := r+(1-r)*(c+δ)
  let b := r+(1-r)*(x+δ)
  have ha : δ ≤ a := dual_denom hd hc hr hr1
  have hb : δ ≤ b := dual_denom hd hx hr hr1
  have hb' : r ≤ b := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hr1) (by positivity))
  have hab : b-a ≤ ε := by
    unfold a b
    nlinarith only [mul_le_mul_of_nonneg_left he' (sub_nonneg.mpr hr1),mul_nonneg hr he]
  have pa := hp.trans_le ha
  have pb := hp.trans_le hb
  change r/a ≤ r/b + ε/δ
  rw [← sub_le_iff_le_add',div_sub_div _ _ pa.ne' pb.ne',div_le_div_iff₀ (by positivity) hp]
  have t := mul_le_mul (mul_le_mul_of_nonneg_left hab hr) ha hp.le (mul_nonneg hr he)
  nlinarith only [t,mul_le_mul_of_nonneg_right hb' (mul_nonneg he pa.le)]

lemma dual_second {δ c r x ε : ℝ} (hp : 0 < δ) (hd : δ ≤ 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (he : 0 ≤ ε) (he' : x ≤ r+ε) :
    dual δ c x ≤ dual δ c r + 2*ε/δ^2 := by
  let a := x+(1-x)*(c+δ)
  let b := r+(1-r)*(c+δ)
  have ha : δ ≤ a := dual_denom hd hc hx hx1
  have hb : δ ≤ b := dual_denom hd hc hr hr1
  have pa := hp.trans_le ha
  have pb := hp.trans_le hb
  have hab : x*b-a*r ≤ 2*ε := by
    unfold a b
    nlinarith only [mul_le_mul_of_nonneg_right he' (add_nonneg hc hp.le),
      mul_le_mul_of_nonneg_right (add_le_add hc1 hd) he]
  change x/a ≤ r/b + 2*ε/δ^2
  rw [← sub_le_iff_le_add',div_sub_div _ _ pa.ne' pb.ne',div_le_div_iff₀
    (by positivity) (by positivity)]
  exact mul_le_mul hab (by rw [sq]; exact mul_le_mul ha hb hp.le pa.le) (by positivity)
    (by positivity)

noncomputable def charge (h M : ℝ) (d : ℕ) (o : Offspring) :=
  ∑ i ∈ range (o []), strength h M d (child i o)

noncomputable def drift (h M : ℝ) (k : ℕ) := 3 * ((k:ℝ)+1) * (h*M)

namespace Size
variable {h M : ℝ}

lemma drift_nn (s : Size h M) (k : ℕ) : 0 ≤ drift h M k :=
  mul_nonneg (by positivity) (mul_nonneg s.nn (zero_le_one.trans s.big))

lemma charge_range (s : Size h M) (d : ℕ) (o : Offspring) :
    0 ≤ charge h M d o ∧ charge h M d o ≤ (o []:ℝ) := by
  unfold charge
  refine ⟨sum_nonneg fun _ _ => (strength_range s _ _).1,?_⟩
  apply (sum_le_card_nsmul _ _ 1 fun _ _ => (strength_range s _ _).2).trans
  simp

lemma forward_perturb (s : Size h M) (d : ℕ) (o : Offspring) :
    forward h M (d+1) o ≤ (1+charge h M d o)⁻¹ + drift h M (o []) ∧
    charge h M d o / (1+charge h M d o) ≤ strength h M (d+1) o + drift h M (o []) := by
  let U := charge h M d o
  let y := forward h M (d+1) o
  let k : ℝ := o []
  have hM := mul_nonneg s.nn (zero_le_one.trans s.big)
  have hu : 0 ≤ U := (s.charge_range _ _).1
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hy : 0 ≤ y := (s.forward_range _ _).1
  have hy' : y ≤ 2 := (s.forward_range _ _).2.trans (s.cap_bounds _).2
  have he : h^2 ≤ h*M := by nlinarith [s.nn,s.small,le_mul_of_one_le_right s.nn s.big]
  have eq : denom h (forward h M d) o * y ≤ 1 := by
    unfold y
    rw [forward,← div_eq_mul_inv]
    exact (div_le_one (lt_of_lt_of_le (inv_pos.mpr (s.cap_bounds _).1)
      (le_max_left _ _))).mpr (le_max_right _ _)
  have hupp : U ≤ ∑ i ∈ range (o []), (lam h + h*M - forward h M d (child i o)) := by
    apply sum_le_sum
    intro i _
    apply max_le
    · exact sub_le_sub_right (le_add_of_nonneg_right hM) _
    · apply sub_nonneg.mpr
      apply (s.forward_range _ _).2.trans
      unfold cap
      split
      · exact le_add_of_nonneg_right hM
      · exact le_rfl
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hupp
  have hd : 1+U ≤ denom h (forward h M d) o + (k+1)*(h*M) := by
    unfold k denom
    unfold lam at hupp ⊢
    linarith
  have ea := mul_nonneg (add_nonneg hk zero_le_one) hM
  have hx : y - 2*(k+1)*(h*M) ≤ (1+U)⁻¹ := by
    rw [← one_div,le_div_iff₀ (by positivity : 0 < 1+U)]
    nlinarith only [eq,mul_le_mul_of_nonneg_right hd hy,
      mul_le_mul_of_nonneg_left hy' ea,mul_nonneg ea hu]
  have hr : lam h - y ≤ strength h M (d+1) o := le_max_left _ _
  have ht : U / (1+U) = 1 - (1+U)⁻¹ := by field_simp; ring
  change y ≤ (1+U)⁻¹ + 3*(k+1)*(h*M) ∧ U/(1+U) ≤ _ + 3*(k+1)*(h*M)
  rw [ht]
  unfold lam at hr
  constructor <;> nlinarith only [hx,hr,ea,he,mul_nonneg hk hM,hM]

end Size
end GW

namespace GW

lemma ideal_gain {v r δ k : ℝ} (hv : 0 ≤ v) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hp : 0 < δ) (hd : δ ≤ 1) (hk : v+r ≤ k+1) :
    dual δ (v/(1+v)) r * ((1+v)⁻¹)^2 + r*v/(k+2)^2 ≤ (1+δ)*r/(v+r+δ) := by
  have h : 0 < 1+v := by positivity
  have h' : 0 < v+r+δ := by positivity
  have hk' : 0 < k+2 := by linarith
  have hs : (1+v)*(v+r+δ) ≤ (k+2)^2 := by
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) h'.le hk'.le
  apply le_trans (add_le_add (dual_ideal hv hr hr1 hp)
    (div_le_div₀ (by positivity) (show r*v ≤ (1+δ)*r*v from by
       nlinarith only [mul_nonneg hp.le (mul_nonneg hr hv)]) (by positivity) hs))
  rw [← add_div]
  exact le_of_eq (by field_simp)

lemma local_gain {δ r v k ε y u : ℝ} (hp : 0 < δ) (hd : δ ≤ 1)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hv : 0 ≤ v) (hk : v+r ≤ k+1)
    (hu : 0 ≤ u) (he : 0 ≤ ε) (hu' : v/(1+v) ≤ u+ε)
    (hy : 0 ≤ y) (hy2 : y ≤ 2) (hy' : y ≤ (1+v)⁻¹+ε) :
    dual δ u r * y^2 + r*v/(k+2)^2 ≤ (1+δ)*r/(v+r+δ) + (3*ε+ε/δ) := by
  have h0 : 0 ≤ (1+v)⁻¹ := by positivity
  have h1 : (1+v)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).mpr (by linarith)
  have h2 : y^2 ≤ ((1+v)⁻¹)^2 + 3*ε := by
    nlinarith only [mul_le_mul_of_nonneg_right (show y-(1+v)⁻¹ ≤ ε by linarith)
      (add_nonneg hy h0),mul_le_mul_of_nonneg_right (add_le_add hy2 h1) he]
  have a := dual_first hp hd hu (by positivity) hr hr1 he hu'
  have b := dual_range hp hu hr hr1
  have c := ideal_gain hv hr hr1 hp hd hk
  nlinarith only [c,mul_le_mul_of_nonneg_left h2 b.1,
    mul_le_mul_of_nonneg_right a (sq_nonneg (1+v)⁻¹),
    mul_le_mul_of_nonneg_right b.2 he,
    mul_le_mul_of_nonneg_left (pow_le_one₀ h0 h1 (n := 2)) (div_nonneg he hp.le)]

lemma plant_charge {h M : ℝ} {o : Offspring} {i : ℕ} (hi : i ∈ range (o []))
    (d : ℕ) (x : Offspring) :
    charge h M d (plant i o x) + strength h M d (child i o) =
      strength h M d x + charge h M d o := by
  unfold charge
  rw [plant_root,← add_sum_erase _ _ hi,← add_sum_erase (range (o []))
    (fun j => strength h M d (child j o)) hi, child_plant, if_pos rfl]
  have he : (∑ j ∈ (range (o [])).erase i, strength h M d (child j (plant i o x))) =
      ∑ j ∈ (range (o [])).erase i, strength h M d (child j o) := by
    apply sum_congr rfl
    intro j hj
    rw [child_plant,if_neg (mem_erase.mp hj).1]
  rw [he]
  ring

noncomputable def saving (h M : ℝ) (d k : ℕ) (o : Offspring) :=
  {z : Offspring | z [] = k}.indicator (fun z =>
    strength h M d (child 0 z) * strength h M d (child 1 z) / ((k:ℝ)+2)^2) o

namespace Size
variable {h M : ℝ}

lemma saving_le (s : Size h M) (d : ℕ) {k : ℕ} (hk : 2 ≤ k) (o x : Offspring) :
    saving h M d k o ≤ ∑ i ∈ range (o []), strength h M d (child i o) *
      charge h M d (plant i o x) / ((o []:ℝ)+2)^2 := by
  have nn (i : ℕ) (_ : i ∈ range (o [])) : 0 ≤ strength h M d (child i o) *
      charge h M d (plant i o x) / ((o []:ℝ)+2)^2 :=
    div_nonneg (mul_nonneg (strength_range s _ _).1 (s.charge_range _ _).1) (sq_nonneg _)
  unfold saving
  by_cases ho : o [] = k
  · rw [Set.indicator_of_mem (show o ∈ {z : Offspring | z [] = k} from ho)]
    apply le_trans _ (single_le_sum nn (show 0 ∈ range (o []) from mem_range.mpr (by omega)))
    rw [ho]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (strength_range s _ _).1
    unfold charge
    rw [plant_root]
    have g := single_le_sum (f := fun j => strength h M d (child j (plant 0 o x)))
      (fun _ _ => (strength_range s _ _).1) (show 1 ∈ range (o []) from mem_range.mpr (by omega))
    simpa only [child_plant,one_ne_zero,if_false] using g
  · rw [Set.indicator_of_notMem (show o ∉ {z : Offspring | z [] = k} from ho)]
    exact sum_nonneg nn

end Size
end GW

namespace GW

noncomputable def loss (h M δ : ℝ) (k : ℕ) :=
  let ε := drift h M k
  min (4*(k:ℝ)+1) ((k:ℝ)*(3*ε+ε/δ)+2*ε/δ^2)

lemma dual_frac {a c δ : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hp : 0 < δ) :
    dual δ c (a/(1+a)) = a/(c+a+δ) := by
  have h : 0 < 1+a := by positivity
  unfold dual
  rw [show a/(1+a) + (1-a/(1+a))*(c+δ) = (c+a+δ)/(1+a) by field_simp; ring]
  field_simp

namespace Size
variable {h M δ : ℝ}

lemma transfer_bound (s : Size h M) (hp : 0 < δ) (d : ℕ) (o x : Offspring) :
    transfer h M δ d o x ≤ 4*(o []:ℝ) := by
  unfold transfer
  apply le_trans (sum_le_card_nsmul _ _ 4 ?_)
  · simp [mul_comm]
  intro i _
  have a := dual_range hp (strength_range s (d+1) (plant i o x)).1
    (strength_range s d (child i o)).1 (strength_range s d (child i o)).2
  have b := s.forward_range (d+1) (plant i o x)
  exact (mul_le_of_le_one_left (sq_nonneg _) a.2).trans
    ((pow_le_pow_left₀ b.1 (b.2.trans (s.cap_bounds _).2) 2).trans (by norm_num))

lemma saving_bound (s : Size h M) (d k : ℕ) (o : Offspring) :
    0 ≤ saving h M d k o ∧ saving h M d k o ≤ 1 := by
  unfold saving Set.indicator
  split
  · have a := strength_range s d (child 0 o)
    have b := strength_range s d (child 1 o)
    have hk : 1 ≤ ((k:ℝ)+2)^2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact ⟨div_nonneg (mul_nonneg a.1 b.1) (by positivity),
      div_le_one_of_le₀ ((mul_le_one₀ a.2 b.1 b.2).trans hk) (by positivity)⟩
  · exact ⟨le_rfl,zero_le_one⟩

lemma transfer_total (s : Size h M) (hp : 0 < δ) (hd : δ ≤ 1) (d : ℕ)
    {k : ℕ} (hk : 2 ≤ k) (o x : Offspring) :
    transfer h M δ d o x + saving h M d k o ≤
      dual δ (strength h M d x) (strength h M (d+1) o) + δ + loss h M δ (o []) := by
  let c := strength h M d x
  let r := strength h M (d+1) o
  let U := charge h M d o
  let ε := drift h M (o [])
  let e := 3*ε + ε/δ
  let A := dual δ c r
  have au : 0 ≤ A := (dual_range hp (strength_range s _ _).1
    (strength_range s _ _).1 (strength_range s _ _).2).1
  have hu : 0 ≤ U := (s.charge_range d o).1
  have h1 : U ≤ (o []:ℝ) := (s.charge_range d o).2
  have hc : 0 ≤ c ∧ c ≤ 1 := strength_range s d x
  have he : 0 ≤ ε := s.drift_nn _
  have ht : transfer h M δ d o x + saving h M d k o ≤
      A + δ + loss h M δ (o []) := by
    unfold loss
    rw [add_min]
    apply le_min
    · linarith [s.transfer_bound hp d o x,(s.saving_bound d k o).2]
    have hl : transfer h M δ d o x + saving h M d k o ≤
        ∑ i ∈ range (o []), ((1+δ)*strength h M d (child i o)/(c+U+δ) + e) := by
      apply le_trans (add_le_add le_rfl (s.saving_le d hk o x))
      unfold transfer
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro i hi
      have eq := plant_charge (h := h) (M := M) hi d x
      have hr := strength_range s d (child i o)
      have hy := s.forward_range (d+1) (plant i o x)
      have hu' := s.forward_perturb d (plant i o x)
      rw [plant_root] at hu'
      have hq := local_gain hp hd hr.1 hr.2 (s.charge_range d (plant i o x)).1
        (eq.trans_le (by change c+U ≤ _; linarith [hc.2] : _ ≤ (o []:ℝ)+1))
        (strength_range s (d+1) (plant i o x)).1 he hu'.2 hy.1
          (hy.2.trans (s.cap_bounds _).2) hu'.1
      rw [eq] at hq
      exact hq
    rw [sum_add_distrib,← sum_div,← mul_sum,sum_const,card_range,nsmul_eq_mul] at hl
    have hs : (1+δ)*U/(c+U+δ) =
        (1+δ)*dual δ c (U/(1+U)) := by rw [dual_frac hu hc.1 hp,mul_div_assoc]
    change _ ≤ (1+δ)*U/(c+U+δ) + (o []:ℝ)*e at hl
    rw [hs] at hl
    have hx : 0 ≤ U/(1+U) := by positivity
    have hx1 : U/(1+U) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hy := dual_second hp hd hc.1 hc.2 hx hx1 (strength_range s (d+1) o).1
      (strength_range s (d+1) o).2 he (s.forward_perturb d o).2
    have hz := (dual_range hp hc.1 hx hx1).2
    change _ ≤ A+δ+((o []:ℝ)*e+2*ε/δ^2)
    change dual δ c (U/(1+U)) ≤ A+2*ε/δ^2 at hy
    nlinarith only [hl,hy,mul_le_mul_of_nonneg_left hz hp.le]
  exact ht

end Size
end GW

namespace GW

lemma Law.branching {μ : PMF ℕ} (P : Law μ) : ∃ k : ℕ, 2 ≤ k ∧ 0 < (μ k).toReal := by
  by_contra! h
  apply P.sup.not_ge
  rw [← pmf_eq μ]
  refine P.summ.tsum_le_tsum (fun k => ?_) (pmf_summable μ)
  by_cases hk : 2 ≤ k
  · rw [le_antisymm (h k hk) ENNReal.toReal_nonneg,zero_mul]
  · exact mul_le_of_le_one_right ENNReal.toReal_nonneg
      (by exact_mod_cast (show k ≤ 1 by omega))

lemma size_small {M : ℝ} (hm : 1 ≤ M) :
    ∀ᶠ h : ℝ in 𝓝[≥] 0, Size h M := by
  have u : 0 < M := by linarith
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0:ℝ) < 1/M by positivity))]
      with h hn hu
  have e : h*M ≤ 1 := (le_div_iff₀ u).mp hu.le
  exact ⟨hn,(le_mul_of_one_le_right hn hm).trans e,hm,e⟩

lemma loss_meas (h M δ : ℝ) :
    Measurable (fun o : Offspring => loss h M δ (o [])) :=
  (measurable_of_countable (loss h M δ)).comp (measurable_pi_apply [])

lemma Size.loss_dom {h M δ : ℝ} (s : Size h M) (hd : 0 < δ) (k : ℕ) :
    ‖loss h M δ k‖ ≤ 4*(k:ℝ)+1 := by
  have he := s.drift_nn k
  unfold loss
  dsimp only
  rw [Real.norm_of_nonneg (le_min (by positivity) (by positivity))]
  exact min_le_left _ _

lemma loss_vanish {μ : PMF ℕ} {M δ : ℝ} (hM : 1 ≤ M) (hd : 0 < δ)
    (hm : (∑' k : ℕ, (k : ℝ≥0∞) * μ k) < ⊤) :
    Tendsto (fun h => ∫ o, loss h M δ (o []) ∂treeLaw μ) (𝓝[≥] (0:ℝ)) (𝓝 0) := by
  have hi : Integrable (fun o : Offspring => 4*(o []:ℝ)+1) (treeLaw μ) :=
    ((degree_finite μ hm).const_mul 4).add (integrable_const _)
  have hc (k : ℕ) : Continuous (fun h => loss h M δ k) := by
    unfold loss drift
    fun_prop
  have h0 (k : ℕ) : loss 0 M δ k = 0 := by
    simp only [loss, drift, zero_mul, mul_zero, zero_div, add_zero]
    exact min_eq_right (by positivity)
  have ht : Tendsto (fun h => ∫ o, loss h M δ (o []) ∂treeLaw μ) (𝓝[≥] (0:ℝ))
      (𝓝 (∫ _o, (0:ℝ) ∂treeLaw μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun o : Offspring => 4*(o []:ℝ)+1)
      (Eventually.of_forall fun h => (loss_meas h M δ).aestronglyMeasurable) _ hi
    · exact ae_of_all _ fun o => by simpa only [h0] using
        ((hc (o [])).continuousWithinAt (s := Set.Ici 0) (x := 0)).tendsto
    · exact (size_small hM).mono fun _ a => ae_of_all _ fun o => a.loss_dom hd _
  simpa using ht

lemma Size.saving_mean {h M : ℝ} (s : Size h M) (μ : PMF ℕ) (d k : ℕ) :
    Integrable (saving h M d k) (treeLaw μ) ∧
    (∫ o, saving h M d k o ∂treeLaw μ) =
      (μ k).toReal * (∫ o, strength h M d o ∂treeLaw μ)^2 / ((k:ℝ)+2)^2 := by
  have ms : Measurable (saving h M d k) :=
    (((((strength_meas _ _ _).comp (child_meas 0)).mul
      ((strength_meas _ _ _).comp (child_meas 1)))).div_const _).indicator (root_k_meas k)
  refine ⟨Integrable.of_bound ms.aestronglyMeasurable 1 (ae_of_all _ fun o =>
    (Real.norm_of_nonneg (s.saving_bound d k o).1).trans_le (s.saving_bound d k o).2),?_⟩
  unfold saving
  rw [integral_indicator (root_k_meas k),integral_div]
  congr 1
  simpa using root_prod μ {0,1} k _ (strength_meas h M d)

lemma Size.field_int {h M δ : ℝ} (s : Size h M) (hd : 0 < δ)
    (μ : PMF ℕ) (d : ℕ) (x : Offspring) :
    Integrable (fun o => fieldAt h M δ d (x,o)) (treeLaw μ) := by
  have ms : Measurable (fun o => fieldAt h M δ d (x,o)) :=
    (fieldAt_meas h M δ d).comp (measurable_const.prodMk measurable_id)
  apply Integrable.of_bound ms.aestronglyMeasurable 1 (ae_of_all _ fun o => ?_)
  have he := dual_range hd (strength_range s d x).1 (strength_range s d o).1
    (strength_range s d o).2
  exact (Real.norm_of_nonneg he.1).trans_le he.2

lemma Size.field_lower {h M δ : ℝ} (s : Size h M) (hp : 0 < δ) (hd : δ ≤ 1)
    (μ : PMF ℕ) (d : ℕ) (x : Offspring) :
    (∫ o, strength h M d o ∂treeLaw μ)/2 ≤ weightAt μ h M δ d x := by
  rw [← integral_div]
  apply integral_mono ((s.strength_int μ d).div_const _) (s.field_int hp μ d x)
  intro o
  have a := strength_range s d x
  have b := strength_range s d o
  exact div_le_div₀ b.1 le_rfl (hp.trans_le (dual_denom hd a.1 b.1 b.2))
    (by nlinarith [mul_le_mul_of_nonneg_left (add_le_add a.2 hd) (sub_nonneg.mpr b.2)])

end GW

namespace GW

lemma Size.contract {h M δ : ℝ} (s : Size h M) (hp : 0 < δ) (hd : δ ≤ 1)
    {μ : PMF ℕ} (hm : (∑' k : ℕ, (k : ℝ≥0∞) * μ k) < ⊤)
    {k : ℕ} (hk : 2 ≤ k) (d : ℕ) (x : Offspring)
    (hs : δ + (∫ o, loss h M δ (o []) ∂treeLaw μ) ≤
      (μ k).toReal * (∫ o, strength h M d o ∂treeLaw μ)^2 / ((k:ℝ)+2)^2) :
    (∫ o, transfer h M δ d o x ∂treeLaw μ) ≤ weightAt μ h M δ d x := by
  have hi := s.transfer_int hm hp d x
  have hf := s.field_int hp μ d x
  have hL : Integrable (fun o : Offspring => loss h M δ (o [])) (treeLaw μ) :=
    (((degree_finite μ hm).const_mul 4).add (integrable_const 1)).mono'
      (loss_meas _ _ _).aestronglyMeasurable (ae_of_all _ fun o => s.loss_dom hp _)
  obtain ⟨hj,ej⟩ := s.saving_mean μ d k
  have hr (o : Offspring) : transfer h M δ d o x + saving h M d k o ≤
      fieldAt h M δ d (x,o) + δ + loss h M δ (o []) := by
    apply (s.transfer_total hp hd d hk o x).trans
    exact add_le_add (add_le_add
      (dual_anti hp (strength_range s _ _).1 (strength_range s _ _).1
        (max_le_max_right 0 (sub_le_sub_left (s.forward_mono o (Nat.le_succ d)) _))
        (strength_range s _ _).2) le_rfl) le_rfl
  have hq := integral_mono (hi.add hj) ((hf.add (integrable_const δ)).add hL) hr
  rw [integral_add' hi hj,integral_add' (hf.add (integrable_const δ)) hL,
    integral_add' hf (integrable_const δ),integral_const,probReal_univ,one_smul,ej] at hq
  unfold weightAt
  linarith only [hq,hs]

theorem Law.regular {μ : PMF ℕ} (P : Law μ)
    (hm : (∑' k : ℕ, (k : ℝ≥0∞) * μ k) < ⊤) {M : ℝ} (hM : 1 ≤ M) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ h : ℝ in 𝓝[≥] 0, ∃ a : Size h M, Regular μ a.response c := by
  obtain ⟨k,hk,hk'⟩ := P.branching
  obtain ⟨p,hp,sp⟩ := P.mean_strength M
  let J := (μ k).toReal * p^2 / ((k:ℝ)+2)^2
  have hJ : 0 < J := by unfold J; positivity
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min hJ zero_lt_one)
  have hd := (lt_min_iff.mp hδ').2.le
  have hl := (loss_vanish hM hδ hm).eventually_lt_const
    (sub_pos.mpr (lt_min_iff.mp hδ').1)
  refine ⟨p/2,half_pos hp,?_⟩
  filter_upwards [size_small hM,eventually_nhdsWithin_of_eventually_nhds sp,hl] with h a u e
  refine ⟨a,regular_of_dual a hm hδ (fun d x =>
    (div_le_div_of_nonneg_right (u a d) (by norm_num : (0:ℝ) ≤ 2)).trans
      (a.field_lower hδ hd μ d x)) ?_⟩
  intro d x
  apply a.contract hδ hd hm hk
  apply le_trans (show δ + (∫ o, loss h M δ (o []) ∂treeLaw μ) ≤ J by linarith)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hp.le (u a d) 2) hk'.le) (sq_nonneg _)

def Rare (μ : PMF ℕ) : Prop :=
  ∀ R : ℝ, 0 < R → R < action μ → ∃ M : ℝ, 1 ≤ M ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ d, (treeLaw μ).real (bad (gate h M) d) ≤ Real.exp (-R/h)

lemma upperInput_of_rare {μ : PMF ℕ} (P : Law μ)
    (hm : (∑' k : ℕ, (k : ℝ≥0∞) * μ k) < ⊤) (h : Rare μ) :
    UpperInput μ := by
  intro R hr hr'
  obtain ⟨M,hM,rare⟩ := h R hr hr'
  obtain ⟨c,hc,reg⟩ := P.regular hm hM
  obtain ⟨a,ha,ua⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp reg
  obtain ⟨b,hb,ub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp rare
  refine ⟨M,c,min a b,hc,lt_min ha hb,?_⟩
  intro x hn hx
  obtain ⟨s,r⟩ := ua (show x ∈ Set.Icc 0 a from ⟨hn,(le_min_iff.mp hx).1⟩)
  exact ⟨s,r,fun hp => ub ⟨hp,(le_min_iff.mp hx).2⟩⟩

theorem from_rare
    (input : ∀ μ : PMF ℕ,
      (∑' k : ℕ, (k : ℝ≥0∞) * μ k) < ⊤ →
      1 < (∑' k : ℕ, (k : ℝ≥0∞) * μ k) → Law μ → Rare μ) :
    type_of% @OMA.S_arxiv_2603_00344.main := by
  have upper : OMA.R_arxiv_2603_00344_R1_H3_R1.H3 :=
    loop_reduction (fun μ hm hs P => upperInput_of_rare P hm (input μ hm hs P))
  exact assemble upper

end GW

namespace GW

noncomputable def coordinate (h M : ℝ) (d : ℕ) (o : Offspring) :=
  (forward h M d o - lam h)/h

lemma coordinate_meas (h M : ℝ) (d : ℕ) : Measurable (coordinate h M d) :=
  ((forward_meas _ _ _).sub measurable_const).div_const _

namespace Size
variable {h M : ℝ}

lemma coord_eq (hh : 0 < h) (d : ℕ) (o : Offspring) :
    lam h + h*coordinate h M d o = forward h M d o := by
  unfold coordinate
  field_simp
  ring

lemma coord_live (s : Size h M) (hh : 0 < h) (d : ℕ) {o : Offspring} (ho : survives o) :
    coordinate h M d o ≤ 0 := by
  have a := (s.forward_range d o).2
  rw [cap,if_pos ho] at a
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr a) hh.le

lemma coord_dead (s : Size h M) (hh : 0 < h) (d : ℕ) {o : Offspring} (ho : ¬survives o) :
    0 ≤ coordinate h M d o ∧ coordinate h M d o ≤ M := by
  have a := (s.forward_range d o).2
  have b : 1 ≤ forward h M d o := by
    have u := s.forward_mono o (Nat.zero_le d)
    simpa only [forward,if_neg ho] using u
  rw [cap,if_neg ho] at a
  unfold coordinate
  constructor
  · exact div_nonneg (sub_nonneg.mpr ((sub_le_self _ (by positivity)).trans b)) hh.le
  · rw [div_le_iff₀ hh]; linarith

lemma mark_eq (d : ℕ) {o : Offspring} (ho : o ∈ bad (gate h M) d) :
    forward h M (d+1) o = cap h M o := by
  have u : ¬ (h = 0 ∨ (cap h M o)⁻¹ < denom h (forward h M d) o) := ho
  rw [forward,max_eq_left (le_of_not_gt (fun e => u (Or.inr e))),inv_inv]

lemma mark_coord (hh : 0 < h) (d : ℕ) {o : Offspring} (ho : o ∈ bad (gate h M) d) :
    coordinate h M (d+1) o = if survives o then 0 else M := by
  rw [coordinate,mark_eq d ho,cap]
  split
  · simp
  · field_simp
    ring

lemma coord_denom (hh : 0 < h) (d : ℕ) (o : Offspring) :
    denom h (forward h M d) o =
      lam h - h*∑ i ∈ range (o []), coordinate h M d (child i o) := by
  unfold denom
  simp_rw [← coord_eq (M := M) hh d]
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  ring

lemma coord_increment (s : Size h M) (hh : 0 < h) (d : ℕ) (o : Offspring) :
    (coordinate h M (d+1) o - ∑ i ∈ range (o []), coordinate h M d (child i o)) *
      forward h M (d+1) o ≤ h*(1+coordinate h M (d+1) o ^ 2) := by
  have eq : denom h (forward h M d) o * forward h M (d+1) o ≤ 1 := by
    rw [forward,← div_eq_mul_inv]
    exact (div_le_one (lt_of_lt_of_le (inv_pos.mpr (s.cap_bounds _).1)
      (le_max_left _ _))).mpr (le_max_right _ _)
  rw [coord_denom hh,← coord_eq hh (d+1) o] at eq
  rw [← coord_eq hh (d+1) o]
  apply le_of_mul_le_mul_left _ hh
  unfold lam at eq ⊢
  nlinarith only [eq,sq_nonneg (h^2)]

lemma coord_largest (s : Size h M) (hh : 0 < h) (d : ℕ) {o : Offspring} (ho : ¬survives o)
    {i : ℕ} (hi : i ∈ range (o [])) :
    coordinate h M d (child i o) ≤ coordinate h M (d+1) o := by
  have a (j : ℕ) (hj : j ∈ range (o [])) :=
    s.coord_dead hh d (fun hl => ho (survives_of_child o j (mem_range.mp hj) hl))
  by_cases hg : o ∈ (gate h M).good (d+1)
  · apply le_trans (single_le_sum (f := fun j => coordinate h M d (child j o))
      (fun j hj => (a j hj).1) hi)
    have b := s.good_eq hg
    have hp := lt_of_lt_of_le (inv_pos.mpr (s.cap_bounds o).1) b
    have eq : denom h (forward h M d) o * forward h M (d+1) o = 1 := by
      rw [forward,max_eq_right b,mul_inv_cancel₀ hp.ne']
    have hL : (lam h)^2 ≤ 1 := pow_le_one₀ s.lam_pos.le (sub_le_self _ (by positivity))
    have hy : 0 < forward h M (d+1) o := by rw [forward,max_eq_right b]; positivity
    rw [coord_denom hh,← coord_eq hh (d+1) o] at eq
    apply le_of_mul_le_mul_left _ (mul_pos hh hy)
    rw [← coord_eq hh (d+1) o]
    nlinarith only [eq,hL,sq_nonneg (h*coordinate h M (d+1) o)]
  · rw [mark_coord hh d (show o ∈ bad (gate h M) d from hg),if_neg ho]
    exact (a i hi).2

end Size
end GW

namespace GW

def ExponentialEnvelope (μ : PMF ℕ) (A : Screen) (h S C : ℝ) :=
  ∀ d, ∃ W : Offspring → ℝ, Integrable W (treeLaw μ) ∧
    (∀ o, 0 ≤ W o) ∧ (∀ o ∈ bad A d, Real.exp (S/h) ≤ W o) ∧
    (∫ o, W o ∂treeLaw μ) ≤ C

lemma mark_probability {μ : PMF ℕ} {A : Screen} {h S C : ℝ}
    (e : ExponentialEnvelope μ A h S C) (d : ℕ) :
    (treeLaw μ).real (bad A d) ≤ C / Real.exp (S/h) := by
  obtain ⟨W,hw,hn,hb,he⟩ := e d
  rw [le_div_iff₀ (Real.exp_pos _)]
  have ha := setIntegral_mono_on (integrable_const (Real.exp (S/h))) hw.integrableOn
    (bad_meas A d) hb
  rw [setIntegral_const,smul_eq_mul] at ha
  exact (ha.trans (setIntegral_le_integral hw (ae_of_all _ hn))).trans he

lemma rare_of_envelopes {μ : PMF ℕ}
    (e : ∀ R : ℝ, 0 < R → R < action μ →
      ∃ M S C : ℝ, 1 ≤ M ∧ R < S ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, ExponentialEnvelope μ (gate h M) h S C) :
    Rare μ := by
  intro R hr ha
  obtain ⟨M,S,C,hm,hs,he⟩ := e R hr ha
  refine ⟨M,hm,?_⟩
  have lim : Tendsto (fun h : ℝ => (C-1)*h) (𝓝[>] 0) (𝓝 0) := by
    simpa using! (tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_const.mul continuous_id : Continuous (fun h : ℝ => (C-1)*h)).tendsto 0)
      (s := Set.Ioi 0))
  filter_upwards [he, self_mem_nhdsWithin, lim.eventually_lt_const (sub_pos.mpr hs)]
    with h hu hh hl
  intro d
  apply (mark_probability hu d).trans
  rw [div_le_iff₀ (Real.exp_pos _),← Real.exp_add,← add_div,neg_add_eq_sub]
  apply le_trans _ (Real.add_one_le_exp _)
  exact sub_le_iff_le_add.mp ((le_div_iff₀ (show 0 < h from hh)).mpr hl.le)

end GW

namespace GW

structure Factor (μ : PMF ℕ) where
  y : Offspring → ℝ
  z : ℝ
  b : ℝ
  meas : Measurable y
  nn : ∀ o, 0 ≤ y o
  bd : ∃ C : ℝ, ∀ o, ‖y o‖ ≤ C
  avg : (∫ o, y o ∂treeLaw μ) ≤ z
  small : z ≤ 1
  pos : 0 ≤ b

namespace Factor
variable {μ : PMF ℕ}

noncomputable def cost (A : Factor μ) := A.b * g μ A.z

noncomputable def price (A : Factor μ) (k i : ℕ) (o : Offspring) :=
  A.b * ∏ j ∈ (range k).erase i, A.y (child j o)

noncomputable def layer (A : Factor μ) (k : ℕ) :=
  A.b * ((μ k).toReal * k * A.z^(k-1))

lemma znn (A : Factor μ) : 0 ≤ A.z :=
  le_trans (integral_nonneg A.nn) A.avg

lemma layer_sum (A : Factor μ) (P : Law μ) : HasSum A.layer A.cost := by
  have h : Summable (fun k : ℕ => (μ k).toReal * k * A.z^(k-1)) :=
    .of_nonneg_of_le (fun k => by have := A.znn; positivity) (fun k =>
      mul_le_of_le_one_right (by positivity) (pow_le_one₀ A.znn A.small)) P.summ
  exact h.hasSum.mul_left A.b

lemma price_int (A : Factor μ) (k i : ℕ) :
    Integrable (A.price k i) (treeLaw μ) := by
  obtain ⟨C,hC⟩ := A.bd
  let S := (range k).erase i
  apply Integrable.const_mul
  apply Integrable.of_bound
    (Finset.measurable_prod S (fun j _ => A.meas.comp (child_meas j))).aestronglyMeasurable
    (C^S.card)
  filter_upwards with o
  rw [norm_prod]
  simpa only [prod_const,Function.comp_apply] using prod_le_prod (s := S) (f := fun j => ‖A.y (child j o)‖)
    (g := fun _ => C) (fun _ _ => norm_nonneg _) (fun _ _ => hC _)

lemma layer_le (A : Factor μ) (k : ℕ) :
    (∑ i ∈ range k, ∫ o in {o : Offspring | o [] = k}, A.price k i o ∂treeLaw μ)
      ≤ A.layer k := by
  let K := A.b * ((μ k).toReal * A.z^(k-1))
  have h (i) (hi : i ∈ range k) :
      (∫ o in {o : Offspring | o [] = k}, A.price k i o ∂treeLaw μ) ≤ K := by
    unfold price K
    rw [integral_const_mul,root_prod _ _ _ _ A.meas,card_erase_of_mem hi,card_range]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (integral_nonneg A.nn) A.avg _) ENNReal.toReal_nonneg) A.pos
  apply le_trans (sum_le_card_nsmul _ _ K h)
  rw [card_range,nsmul_eq_mul]
  unfold layer K
  exact le_of_eq (by ring)

end Factor

lemma double_factor {μ : PMF ℕ} (P : Law μ)
    (hm : (∑' k : ℕ, (k : ℝ≥0∞) * μ k) < ⊤) {F : ℕ → Offspring → ℝ}
    (mf : ∀ i, Measurable (F i)) {C : ℝ} (bf : ∀ i o, ‖F i o‖ ≤ C)
    (A B : Factor μ)
    (h : ∀ o i, i ∈ range (o []) → F i o ≤ A.price (o []) i o + B.price (o []) i o) :
    (∫ o, ∑ i ∈ range (o []), F i o ∂treeLaw μ) ≤ A.cost + B.cost := by
  have hi := int_variable_sum _ (measurable_pi_apply []) (degree_finite μ hm) mf bf
  apply hasSum_le _ (sum_layers (measurable_pi_apply []) hi) ((A.layer_sum P).add (B.layer_sum P))
  intro k
  let E := {o : Offspring | o [] = k}
  have e : (∫ o in E, ∑ i ∈ range (o []), F i o ∂treeLaw μ) =
      ∫ o in E, ∑ i ∈ range k, F i o ∂treeLaw μ := by
    apply setIntegral_congr_fun (root_k_meas k)
    intro o ho
    simp only [show o [] = k from ho]
  have hf (i) (_ : i ∈ range k) : IntegrableOn (F i) E (treeLaw μ) :=
    Integrable.of_bound (mf i).aestronglyMeasurable C (ae_of_all _ (bf i))
  change (∫ o in E, ∑ i ∈ range (o []), F i o ∂treeLaw μ) ≤ A.layer k + B.layer k
  rw [e,integral_finsetSum _ hf]
  apply le_trans _ (add_le_add (A.layer_le k) (B.layer_le k))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [← integral_add (A.price_int k i).integrableOn (B.price_int k i).integrableOn]
  apply setIntegral_mono_on (hf i hi)
    ((A.price_int k i).add (B.price_int k i)).integrableOn (root_k_meas k)
  intro o ho
  have he : o [] = k := ho
  simpa only [he,Pi.add_apply] using h o i (by rwa [he])

end GW

namespace GW

def Budget (μ : PMF ℕ) (Y : Offspring → ℝ) (F : ℕ → Offspring → ℝ) (ρ : ℝ) : Prop :=
  ∀ x, ∃ A B : Factor μ, A.cost + B.cost ≤ ρ * Y x ∧
    ∀ o i, i ∈ range (o []) → F i (plant i o x) ≤ A.price (o []) i o + B.price (o []) i o

theorem budget_bound {μ : PMF ℕ} (P : Law μ)
    (hm : (∑' k : ℕ, (k : ℝ≥0∞) * μ k) < ⊤)
    {Y : Offspring → ℝ} {F : ℕ → Offspring → ℝ} {ρ : ℝ}
    (iy : Integrable Y (treeLaw μ))
    (mf : ∀ i, Measurable (F i)) {C : ℝ} (bf : ∀ i o, ‖F i o‖ ≤ C)
    (h : Budget μ Y F ρ) :
    (∫ o, ∑ i ∈ range (o []), F i o ∂treeLaw μ) ≤ ρ * ∫ o, Y o ∂treeLaw μ := by
  let Pm := treeLaw μ
  let k (p : PairTree) := p.1 []
  let G (i : ℕ) (p : PairTree) := F i p.1
  have mg (i) : Measurable (G i) := (mf i).comp measurable_fst
  have mk : Measurable k := (measurable_pi_apply []).comp measurable_fst
  have ki := (degree_finite μ hm).comp_fst Pm
  have i1 := int_variable_sum k mk ki mg (b := C) (fun i p => bf i _)
  have i2 := int_variable_sum k mk ki (F := fun i p => G i (swapTree i p)) (b := C)
    (fun i => (mg i).comp (swapTree_meas i)) (fun i p => bf i _)
  have eq := swap_sum μ mg (fun _ => ⟨C,fun i _ p _ => bf i _⟩) i1 i2
  let Z (o : Offspring) := ∑ i ∈ range (o []), F i o
  change (∫ p : PairTree, Z p.1 ∂Pm.prod Pm) = _ at eq
  rw [integral_fun_fst,probReal_univ,one_smul,integral_prod_symm _ i2] at eq
  change (∫ o, Z o ∂Pm) ≤ _
  rw [eq,← integral_const_mul]
  apply integral_mono i2.integral_prod_right (iy.const_mul ρ)
  intro x
  obtain ⟨A,B,hc,hb⟩ := h x
  have m (i) : Measurable (fun o => F i (plant i o x)) :=
    (mg i).comp ((swapTree_meas i).comp (measurable_id.prodMk measurable_const))
  exact (double_factor P hm m (C := C) (fun i o => bf i _) A B hb).trans hc

lemma one_step_mean {μ : PMF ℕ} (P : Law μ)
    (hm : (∑' k : ℕ, (k : ℝ≥0∞) * μ k) < ⊤)
    {X Y Z : Offspring → ℝ} {F : ℕ → Offspring → ℝ} {ρ : ℝ}
    (ix : Integrable X (treeLaw μ)) (iy : Integrable Y (treeLaw μ))
    (iz : Integrable Z (treeLaw μ))
    (mf : ∀ i, Measurable (F i)) {C : ℝ} (bf : ∀ i o, ‖F i o‖ ≤ C)
    (h : Budget μ Y F ρ)
    (pt : ∀ o, X o ≤ Z o + ∑ i ∈ range (o []), F i o) :
    (∫ o, X o ∂treeLaw μ) ≤ (∫ o, Z o ∂treeLaw μ) + ρ * ∫ o, Y o ∂treeLaw μ := by
  have hi := int_variable_sum _ (measurable_pi_apply []) (degree_finite μ hm) mf bf
  apply le_trans (integral_mono ix (iz.add hi) pt)
  rw [integral_add' iz hi]
  exact add_le_add le_rfl (budget_bound P hm iy mf bf h)

end GW

namespace GW

def shortTree (h M η : ℝ) (d : ℕ) : Set Offspring :=
  {o | ¬survives o ∧ coordinate h M d o ≤ η}

lemma shortTree_meas (h M η : ℝ) (d : ℕ) : MeasurableSet (shortTree h M η d) :=
  live_meas.compl.inter (measurableSet_le (coordinate_meas _ _ _) measurable_const)

noncomputable def shortWeight (h M η t : ℝ) (d : ℕ) (o : Offspring) :=
  (shortTree h M η d).indicator (fun x => Real.exp (t*coordinate h M d x/h)) o

lemma shortWeight_meas (h M η t : ℝ) (d : ℕ) : Measurable (shortWeight h M η t d) :=
  (((measurable_const.mul (coordinate_meas _ _ _)).div_const h).exp).indicator (shortTree_meas _ _ _ _)

lemma shortWeight_nn (h M η t : ℝ) (d : ℕ) (o : Offspring) : 0 ≤ shortWeight h M η t d o :=
  Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _

lemma shortWeight_bound {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) (M η : ℝ) (d : ℕ) (o : Offspring) :
    ‖shortWeight h M η t d o‖ ≤ Real.exp (t*η/h) := by
  rw [Real.norm_of_nonneg (shortWeight_nn _ _ _ _ _ _)]
  by_cases ho : o ∈ shortTree h M η d
  · rw [shortWeight,Set.indicator_of_mem ho]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ho.2 ht) hh.le)
  · rw [shortWeight,Set.indicator_of_notMem ho]
    exact (Real.exp_pos _).le

lemma shortWeight_int {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) (μ : PMF ℕ) (M η : ℝ) (d : ℕ) :
    Integrable (shortWeight h M η t d) (treeLaw μ) :=
  .of_bound (shortWeight_meas _ _ _ _ _).aestronglyMeasurable _
    (ae_of_all _ (shortWeight_bound hh ht M η d))

namespace Size

variable {h M η t : ℝ}

lemma dead_inc (s : Size h M) (hh : 0 < h) (d : ℕ) {o : Offspring} (ho : ¬survives o)
    {b : ℝ} (hb : coordinate h M (d+1) o ≤ b) :
    coordinate h M (d+1) o ≤
      (∑ i ∈ range (o []), coordinate h M d (child i o)) + h*(1+b^2) := by
  have g : 1 ≤ forward h M (d+1) o := by
    have a := s.forward_mono o (Nat.zero_le (d+1))
    simpa only [forward,if_neg ho] using a
  have f := pow_le_pow_left₀ (s.coord_dead hh (d+1) ho).1 hb 2
  have hq := s.coord_increment hh d o
  apply sub_le_iff_le_add'.mp
  by_cases hu : coordinate h M (d+1) o ≤ ∑ i ∈ range (o []), coordinate h M d (child i o)
  · exact le_trans (sub_nonpos.mpr hu) (by positivity)
  have ha := le_mul_of_one_le_right (sub_nonneg.mpr (le_of_not_ge hu)) g
  exact (ha.trans hq).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl f) hh.le)

lemma short_step (s : Size h M) (hh : 0 < h) (ht : 0 ≤ t) (d : ℕ)
    (o : Offspring) (ho : ¬survives o)
    (hs : ∀ i ∈ range (o []), coordinate h M d (child i o) ≤ η)
    {b : ℝ} (hb : coordinate h M (d+1) o ≤ b) :
    Real.exp (t*coordinate h M (d+1) o/h) ≤ Real.exp (t*(1+b^2)) *
      ∏ i ∈ range (o []), shortWeight h M η t d (child i o) := by
  have eq (i) (hi : i ∈ range (o [])) :
      shortWeight h M η t d (child i o) = Real.exp (t*coordinate h M d (child i o)/h) :=
    Set.indicator_of_mem (show child i o ∈ shortTree h M η d from
      ⟨fun a => ho (survives_of_child _ _ (mem_range.mp hi) a),hs i hi⟩) _
  rw [prod_congr rfl eq,← Real.exp_sum,← Real.exp_add,Real.exp_le_exp,← sum_div,← mul_sum]
  have hi := mul_le_mul_of_nonneg_left (s.dead_inc hh d ho hb) ht
  field_simp
  linarith

lemma short_mean (s : Size h M) (hh : 0 < h) (ht : 0 ≤ t) (μ : PMF ℕ)
    {z : ℝ} (hz : 0 ≤ z) (h1 : z ≤ 1)
    (hb : Real.exp (t*(1+η^2))*f μ z ≤ z) (d : ℕ) :
    (∫ o, shortWeight h M η t d o ∂treeLaw μ) ≤ z := by
  induction d with
  | zero =>
    let a := Real.exp (t*(1+η^2))
    have ha : 1 ≤ a := Real.one_le_exp_iff.mpr (by positivity)
    have h0 : 0 ≤ f μ z := tsum_nonneg (fun _ => by positivity)
    have he := extinction_bound μ hz h1 ((le_mul_of_one_le_left h0 ha).trans hb)
    let V := Liveᶜ.indicator (fun _ => a)
    have hV : Integrable V (treeLaw μ) := (integrable_const _).indicator live_meas.compl
    have hpt (o : Offspring) : shortWeight h M η t 0 o ≤ V o := by
      by_cases ho : o ∈ shortTree h M η 0
      · have u : coordinate h M 0 o = h/2 := by
          rw [coordinate,forward,if_neg ho.1,lam]
          field_simp
          ring
        unfold V
        rw [shortWeight,Set.indicator_of_mem ho,Set.indicator_of_mem
          (show o ∈ Liveᶜ from ho.1),u]
        apply Real.exp_le_exp.mpr
        rw [show t*(h/2)/h=t/2 by field_simp]
        nlinarith [mul_nonneg ht (sq_nonneg η)]
      · rw [shortWeight,Set.indicator_of_notMem ho]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one.trans ha) _
    apply le_trans (integral_mono (shortWeight_int hh ht μ M η 0) hV hpt)
    unfold V
    rw [integral_indicator (show MeasurableSet Liveᶜ from live_meas.compl),setIntegral_const,smul_eq_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_left he (zero_le_one.trans ha)).trans hb
  | succ d ih =>
    apply le_trans (tree_prod_bound μ _ _ (shortWeight_int hh ht μ M η (d+1))
      (shortWeight_meas h M η t d) ⟨_, shortWeight_bound hh ht M η d⟩ hz h1
      (Real.exp_pos (t*(1+η^2))).le (integral_nonneg (shortWeight_nn _ _ _ _ _)) ih
      (r := 0) ?_)
    · rwa [zero_add]
    intro o
    rw [zero_add]
    by_cases ho : o ∈ shortTree h M η (d+1)
    · rw [shortWeight,Set.indicator_of_mem ho]
      exact s.short_step hh ht d o ho.1 (fun _ hi => (s.coord_largest hh d ho.1 hi).trans ho.2) ho.2
    · rw [shortWeight,Set.indicator_of_notMem ho]
      exact mul_nonneg (Real.exp_pos _).le (prod_nonneg fun _ _ => shortWeight_nn _ _ _ _ _ _)

end Size
end GW

namespace GW

structure Tilt (μ : PMF ℕ) (η : ℝ) where
  t : ℝ
  z : ℝ
  tn : 0 ≤ t
  zn : 0 ≤ z
  zu : z ≤ 1
  valid : Real.exp (t*(1+η^2))*f μ z ≤ z

structure Shape (μ : PMF ℕ) where
  M : ℝ
  η : ℝ
  κ : ℝ
  σ : ℝ
  ρ : ℝ
  S : ℝ
  m : 1 ≤ M
  en : 0 < η
  kn : 0 < κ
  sn : 0 < σ
  rn : 0 ≤ ρ
  ru : ρ < 1
  seed : Tilt μ η
  T : ℝ → Tilt μ η
  b : ℝ → ℝ
  F : ℝ → ℝ
  meas : Measurable F
  bound : ∃ D, ∀ x, x ≤ M → F x ≤ D
  flat : ∀ x, x ≤ -M → F x = 0
  side : ∀ x, 0 < x → x ≤ M → F x ≤ seed.t * x
  edge : S ≤ F M
  center : S ≤ F 0
  sum : seed.z + σ ≤ 1
  sum' : ∀ x, (T x).z + σ ≤ 1
  cost : ∀ x, Real.exp (b x) * g μ ((T x).z + σ) + σ * g μ (seed.z + σ) ≤ ρ

namespace Shape

variable {μ : PMF ℕ} (A : Shape μ)

noncomputable def W (h : ℝ) (d : ℕ) (o : Offspring) :=
  Real.exp (A.F (coordinate h A.M d o)/h)

noncomputable def fee (t x : ℝ) :=
  if 0 < x ∧ x ≤ A.η then t*x else A.F x - A.κ

def chosen (h : ℝ) (d i : ℕ) : Set Offspring :=
  {o | (¬ survives o ∧ A.η ≤ coordinate h A.M d (child i o) ∧
    ∀ j ∈ range (o []), coordinate h A.M d (child j o) ≤ coordinate h A.M d (child i o)) ∨
    (survives o ∧ survives (child i o) ∧ -A.M < coordinate h A.M (d+1) o)}

def Step (h : ℝ) : Prop :=
  ∀ d o i, i ∈ range (o []) → o ∈ A.chosen h d i →
    let a := coordinate h A.M d (child i o)
    let y := coordinate h A.M (d+1) o
    (A.F y ≤ A.F a + h*A.b a +
      ∑ j ∈ (range (o [])).erase i, A.fee (A.T a).t (coordinate h A.M d (child j o))) ∨
    (A.F y ≤ A.F a - A.κ +
      ∑ j ∈ (range (o [])).erase i, A.fee A.seed.t (coordinate h A.M d (child j o)))

lemma chosen_meas (h : ℝ) (d i : ℕ) : MeasurableSet (A.chosen h d i) := by
  have v := (coordinate_meas h A.M d).comp (child_meas i)
  have ms : MeasurableSet {o : Offspring | ∀ j ∈ range (o []),
      coordinate h A.M d (child j o) ≤ coordinate h A.M d (child i o)} := by
    simp only [mem_range]
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    simp only [imp_iff_not_or]
    exact (measurableSet_lt measurable_const (measurable_pi_apply [])).compl.union
      (measurableSet_le ((coordinate_meas h A.M d).comp (child_meas j)) v)
  exact (live_meas.compl.inter ((measurableSet_le measurable_const v).inter ms)).union
    (live_meas.inter ((live_meas.preimage (child_meas i)).inter
      (measurableSet_lt measurable_const (coordinate_meas h A.M (d+1)))))

lemma W_meas (h : ℝ) (d : ℕ) : Measurable (A.W h d) :=
  ((A.meas.comp (coordinate_meas h A.M d)).div_const h).exp

lemma W_pos (h : ℝ) (d : ℕ) (o : Offspring) : 0 < A.W h d o := Real.exp_pos _

variable {h : ℝ}

lemma W_bound (s : Size h A.M) (hh : 0 < h) :
    ∃ C : ℝ, ∀ d o, ‖A.W h d o‖ ≤ C := by
  obtain ⟨D,b⟩ := A.bound
  refine ⟨Real.exp (D/h),fun d o => ?_⟩
  rw [Real.norm_of_nonneg (A.W_pos _ _ _).le,W,Real.exp_le_exp]
  apply div_le_div_of_nonneg_right (b _ ?_) hh.le
  by_cases ho : survives o
  · exact (s.coord_live hh _ ho).trans (zero_le_one.trans A.m)
  · exact (s.coord_dead hh _ ho).2

lemma W_int (s : Size h A.M) (hh : 0 < h) (d : ℕ) : Integrable (A.W h d) (treeLaw μ) := by
  obtain ⟨C,b⟩ := A.W_bound s hh
  exact .of_bound (A.W_meas h d).aestronglyMeasurable C (ae_of_all _ (b d))

lemma dead_pos (s : Size h A.M) (hh : 0 < h) (d : ℕ) {o : Offspring} (ho : ¬survives o) :
    0 < coordinate h A.M d o := by
  have e := s.forward_mono o (Nat.zero_le d)
  have u : 1 ≤ forward h A.M d o := by simpa only [forward,if_neg ho] using e
  apply div_pos _ hh
  unfold lam
  nlinarith

noncomputable def priceY (h : ℝ) (d : ℕ) (t : ℝ) (o : Offspring) :=
  shortWeight h A.M A.η t d o + Real.exp (-A.κ/h) * A.W h d o

lemma fee_le (s : Size h A.M) (hh : 0 < h) (d : ℕ) (t : ℝ) (o : Offspring) :
    Real.exp (A.fee t (coordinate h A.M d o)/h) ≤ A.priceY h d t o := by
  unfold fee priceY
  split
  · rename_i ho
    have hz : ¬survives o := fun hl => ho.1.not_ge (s.coord_live hh d hl)
    rw [shortWeight,Set.indicator_of_mem (show o ∈ shortTree h A.M A.η d from ⟨hz,ho.2⟩)]
    exact le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (A.W_pos _ _ _).le)
  · apply le_trans _ (le_add_of_nonneg_left (shortWeight_nn _ _ _ _ _ _))
    unfold W
    rw [← Real.exp_add,← add_div,neg_add_eq_sub]

end Shape
end GW

namespace GW.Shape
variable {μ : PMF ℕ} (A : Shape μ) {h C : ℝ} {d : ℕ}

noncomputable def factor (s : Size h A.M) (hh : 0 < h)
    (he : Real.exp (-A.κ/h)*C ≤ A.σ)
    (hy : (∫ o, A.W h d o ∂treeLaw μ) ≤ C)
    (T : Tilt μ A.η) (hz : T.z + A.σ ≤ 1) (b : ℝ) (hb : 0 ≤ b) : Factor μ where
  y := A.priceY h d T.t
  z := T.z + A.σ
  b := b
  meas := (shortWeight_meas _ _ _ _ _).add (measurable_const.mul (A.W_meas _ _))
  nn := fun o => add_nonneg (shortWeight_nn _ _ _ _ _ _)
    (mul_nonneg (Real.exp_pos _).le (A.W_pos _ _ _).le)
  bd := by
    obtain ⟨D,bD⟩ := A.W_bound s hh
    refine ⟨Real.exp (T.t*A.η/h) + Real.exp (-A.κ/h)*D,fun o => ?_⟩
    unfold priceY
    apply le_trans (norm_add_le _ _)
    rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact add_le_add (shortWeight_bound hh T.tn _ _ _ _)
      (mul_le_mul_of_nonneg_left (bD _ _) (Real.exp_pos _).le)
  avg := by
    unfold priceY
    rw [integral_add (shortWeight_int hh T.tn μ A.M A.η d)
      ((A.W_int s hh d).const_mul _),integral_const_mul]
    exact add_le_add (s.short_mean hh T.tn μ T.zn T.zu T.valid d)
      ((mul_le_mul_of_nonneg_left hy (Real.exp_pos _).le).trans he)
  small := hz
  pos := hb

noncomputable def contribution (h : ℝ) (d i : ℕ) (o : Offspring) :=
  (A.chosen h d i).indicator (A.W h (d+1)) o

lemma contribution_nn (h : ℝ) (d i : ℕ) (o : Offspring) : 0 ≤ A.contribution h d i o :=
  Set.indicator_nonneg (fun _ _ => (A.W_pos _ _ _).le) _

lemma price_le (s : Size h A.M) (hh : 0 < h) (i : ℕ) (o x : Offspring) (t b : ℝ)
    (ha : A.F (coordinate h A.M (d+1) (plant i o x)) ≤
      A.F (coordinate h A.M d x)+b+
        ∑ j ∈ (range (o [])).erase i, A.fee t (coordinate h A.M d (child j (plant i o x)))) :
    A.W h (d+1) (plant i o x) ≤ A.W h d x * Real.exp (b/h) *
      ∏ j ∈ (range (o [])).erase i, A.priceY h d t (child j o) := by
  apply (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ha hh.le)).trans
  rw [add_div,add_div,Real.exp_add,Real.exp_add,sum_div,Real.exp_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply prod_le_prod (fun _ _ => (Real.exp_pos _).le)
  intro j hj
  rw [child_plant,if_neg (mem_erase.mp hj).1]
  exact A.fee_le s hh d t _

lemma budget (s : Size h A.M) (hh : 0 < h)
    (he : Real.exp (-A.κ/h)*C ≤ A.σ) (he' : Real.exp (-A.κ/h) ≤ A.σ)
    (hy : (∫ o, A.W h d o ∂treeLaw μ) ≤ C) (st : A.Step h) :
    Budget μ (A.W h d) (A.contribution h d) A.ρ := by
  intro x
  let a := coordinate h A.M d x
  let w := A.W h d x
  have hw : 0 ≤ w := (A.W_pos _ _ _).le
  let B := A.factor s hh he hy (A.T a) (A.sum' a) (w*Real.exp (A.b a))
    (mul_nonneg hw (Real.exp_pos _).le)
  let D := A.factor s hh he hy A.seed A.sum (w*A.σ) (mul_nonneg hw A.sn.le)
  have pn (B : Factor μ) (o : Offspring) (i) : 0 ≤ B.price (o []) i o :=
    mul_nonneg B.pos (prod_nonneg fun _ _ => B.nn _)
  refine ⟨B,D,?_,?_⟩
  · change w*Real.exp (A.b a)*g μ ((A.T a).z+A.σ) + w*A.σ*g μ (A.seed.z+A.σ) ≤ A.ρ*w
    nlinarith only [mul_le_mul_of_nonneg_left (A.cost a) hw]
  intro o i hi
  unfold contribution
  by_cases ho : plant i o x ∈ A.chosen h d i
  · rw [Set.indicator_of_mem ho]
    have u := st d (plant i o x) i hi ho
    dsimp only at u
    rw [child_plant,if_pos rfl,plant_root] at u
    rcases u with u|u
    · apply le_trans _ (le_add_of_nonneg_right (pn D o i))
      have ub := A.price_le s hh i o x (A.T a).t (h*A.b a) u
      rw [mul_div_cancel_left₀ _ hh.ne'] at ub
      exact ub
    · apply le_trans _ (le_add_of_nonneg_left (pn B o i))
      rw [sub_eq_add_neg] at u
      apply (A.price_le s hh i o x A.seed.t (-A.κ) u).trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he' hw)
        (prod_nonneg fun _ _ => D.nn _)
  · rw [Set.indicator_of_notMem ho]
    exact add_nonneg (pn B o i) (pn D o i)

end GW.Shape

namespace GW.Shape
variable {μ : PMF ℕ} (A : Shape μ) {h : ℝ}

noncomputable def source (h : ℝ) (d : ℕ) (o : Offspring) :=
  if ∃ i ∈ range (o []), o ∈ A.chosen h d i then 0 else A.W h (d+1) o

lemma source_meas (h : ℝ) (d : ℕ) : Measurable (A.source h d) := by
  have m : MeasurableSet {o : Offspring | ∃ i ∈ range (o []), o ∈ A.chosen h d i} := by
    rw [Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro i
    simp only [mem_range]
    exact (measurableSet_lt measurable_const (measurable_pi_apply [])).inter (A.chosen_meas _ _ _)
  exact Measurable.ite m measurable_const (A.W_meas _ _)

lemma split_step (h : ℝ) (d : ℕ) (o : Offspring) :
    A.W h (d+1) o ≤ A.source h d o +
      ∑ i ∈ range (o []), A.contribution h d i o := by
  unfold source
  split
  · rename_i u
    obtain ⟨i,hi,hc⟩ := u
    rw [zero_add]
    apply le_trans _ (single_le_sum (f := fun j => A.contribution h d j o)
      (fun _ _ => A.contribution_nn _ _ _ _) hi)
    rw [contribution,Set.indicator_of_mem hc]
  · exact le_add_of_nonneg_right (sum_nonneg fun _ _ => A.contribution_nn _ _ _ _)

lemma source_bound (s : Size h A.M) (hh : 0 < h) (d : ℕ) (o : Offspring) :
    A.source h d o ≤ 1 + Real.exp (A.seed.t*(1+A.M^2)) *
      ∏ i ∈ range (o []), shortWeight h A.M A.η A.seed.t d (child i o) := by
  have nn := mul_nonneg (Real.exp_pos (A.seed.t*(1+A.M^2))).le
    (prod_nonneg (s := range (o [])) (f := fun i => shortWeight h A.M A.η A.seed.t d (child i o))
      (fun _ _ => shortWeight_nn _ _ _ _ _ _))
  unfold source
  split
  · exact add_nonneg zero_le_one nn
  rename_i hn
  by_cases ho : survives o
  · obtain ⟨i,hi,hc⟩ := (child_survival o).mp ho
    have hu : coordinate h A.M (d+1) o ≤ -A.M :=
      le_of_not_gt fun hg => hn ⟨i,hi,Or.inr ⟨ho,hc,hg⟩⟩
    rw [W,A.flat _ hu,zero_div,Real.exp_zero]
    exact le_add_of_nonneg_right nn
  have hu (i : ℕ) (hi : i ∈ range (o [])) :
      coordinate h A.M d (child i o) ≤ A.η := by
    obtain ⟨j,hj,hb⟩ := exists_max_image (range (o []))
      (fun j => coordinate h A.M d (child j o)) ⟨i,hi⟩
    apply (hb i hi).trans
    exact le_of_not_gt fun ht => hn ⟨j,hj,Or.inl ⟨ho,ht.le,hb⟩⟩
  have hm := (s.coord_dead hh (d+1) ho).2
  apply le_trans _ (le_add_of_nonneg_left zero_le_one)
  apply le_trans _ (s.short_step hh A.seed.tn d o ho hu hm)
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (A.side _ (A.dead_pos s hh _ ho) hm) hh.le)

noncomputable def fixed := 1 + Real.exp (A.seed.t*(1+A.M^2)) * f μ A.seed.z

lemma source_int (s : Size h A.M) (hh : 0 < h) (d : ℕ) :
    Integrable (A.source h d) (treeLaw μ) ∧ (∫ o, A.source h d o ∂treeLaw μ) ≤ A.fixed := by
  have hv : Integrable (A.source h d) (treeLaw μ) := by
    apply (A.W_int s hh (d+1)).mono' (A.source_meas h d).aestronglyMeasurable
    filter_upwards with o
    unfold source
    split
    · rw [norm_zero]; exact (A.W_pos _ _ _).le
    · rw [Real.norm_of_nonneg (A.W_pos _ _ _).le]
  exact ⟨hv,tree_prod_bound μ _ _ hv (shortWeight_meas _ _ _ _ d)
    ⟨_,shortWeight_bound hh A.seed.tn _ _ _⟩ A.seed.zn A.seed.zu (Real.exp_pos _).le
    (integral_nonneg (shortWeight_nn _ _ _ _ _)) (s.short_mean hh A.seed.tn μ
      A.seed.zn A.seed.zu A.seed.valid d) (A.source_bound s hh d)⟩

end GW.Shape

namespace GW
namespace Shape

variable {μ : PMF ℕ} (A : Shape μ) {h C : ℝ}

lemma init (s : Size h A.M) (hh : 0 < h) (hs : h*A.M ≤ lam h) (o : Offspring) :
    A.W h 0 o ≤ Real.exp (A.seed.t/2) := by
  unfold W
  apply Real.exp_le_exp.mpr
  by_cases ho : survives o
  · have hu : coordinate h A.M 0 o ≤ -A.M := by
      rw [coordinate,forward,if_pos ho,div_le_iff₀ hh]
      linarith
    rw [A.flat _ hu,zero_div]
    exact div_nonneg A.seed.tn (by norm_num)
  · have a := A.side _ (A.dead_pos s hh 0 ho) (s.coord_dead hh 0 ho).2
    have e : coordinate h A.M 0 o = h/2 := by
      rw [coordinate,forward,if_neg ho,lam]; field_simp; ring
    rw [e] at a ⊢
    rw [div_le_iff₀ hh]; linarith

lemma means (P : Law μ) (hm : (∑' k : ℕ, (k : ℝ≥0∞) * μ k) < ⊤)
    (s : Size h A.M) (hh : 0 < h) (hs : h*A.M ≤ lam h)
    (he : Real.exp (-A.κ/h)*C ≤ A.σ) (he' : Real.exp (-A.κ/h) ≤ A.σ)
    (hc : Real.exp (A.seed.t/2) ≤ C) (hf : A.fixed + A.ρ*C ≤ C)
    (st : A.Step h) (d : ℕ) :
    (∫ o, A.W h d o ∂treeLaw μ) ≤ C := by
  induction d with
  | zero =>
    have hi := integral_mono (A.W_int s hh 0) (integrable_const _) (A.init s hh hs)
    rw [integral_const, probReal_univ,one_smul] at hi
    exact hi.trans hc
  | succ d ih =>
    obtain ⟨D,b⟩ := A.W_bound s hh
    obtain ⟨hz,hz'⟩ := A.source_int s hh d
    have mf (i) : Measurable (A.contribution h d i) :=
      (A.W_meas h (d+1)).indicator (A.chosen_meas h d i)
    have bf (i o) : ‖A.contribution h d i o‖ ≤ D := by
      apply le_trans _ (b (d+1) o)
      exact norm_indicator_le_norm_self _ _
    exact (one_step_mean P hm (A.W_int s hh (d+1)) (A.W_int s hh d) hz mf bf
      (A.budget s hh he he' ih st) (A.split_step h d)).trans
        ((add_le_add hz' (mul_le_mul_of_nonneg_left ih A.rn)).trans hf)

lemma envelope (P : Law μ) (hm : (∑' k : ℕ, (k : ℝ≥0∞) * μ k) < ⊤)
    (st : ∀ᶠ h : ℝ in 𝓝[>] 0, A.Step h) :
    ∃ C : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0, ExponentialEnvelope μ (gate h A.M) h A.S C := by
  let C := max (Real.exp (A.seed.t/2)) (A.fixed/(1-A.ρ))
  have hc : Real.exp (A.seed.t/2) ≤ C := le_max_left _ _
  have hf := (div_le_iff₀ (sub_pos.mpr A.ru)).mp
    (show A.fixed/(1-A.ρ) ≤ C from le_max_right _ _)
  have lim : Tendsto (fun h : ℝ => Real.exp (-A.κ/h)) (𝓝[>] 0) (𝓝 0) := by
    simp only [div_eq_mul_inv,neg_mul]
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_inv_nhdsGT_zero.const_mul_atTop A.kn))
  have limC : Tendsto (fun h : ℝ => Real.exp (-A.κ/h)*C) (𝓝[>] 0) (𝓝 0) := by
    simpa using! lim.mul_const C
  have ls : ∀ᶠ h : ℝ in 𝓝[>] 0, h*A.M < lam h := by
    have c : Continuous (fun h => lam h - h*A.M) := by unfold lam; fun_prop
    have a := c.continuousWithinAt (x := 0) (s := Set.Ioi 0)
    simpa only [sub_pos] using a.eventually_const_lt (show 0 < lam 0 - 0*A.M by simp [lam])
  refine ⟨C,?_⟩
  filter_upwards [self_mem_nhdsWithin,lim.eventually_lt_const A.sn,
    limC.eventually_lt_const A.sn,ls,st,
    (size_small A.m).filter_mono (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)]
      with h hh he' he hs a s
  change 0 < h at hh
  intro d
  refine ⟨A.W h (d+1),A.W_int s hh _,fun o => (A.W_pos _ _ o).le,?_,
    A.means P hm s hh hs.le he.le he'.le hc (by linarith) a (d+1)⟩
  intro o ho
  rw [W,Size.mark_coord hh d ho]
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ hh.le
  split
  · exact A.center
  · exact A.edge

end Shape

def Profiles (μ : PMF ℕ) : Prop :=
  ∀ R : ℝ, 0 < R → R < action μ → ∃ A : Shape μ,
    R < A.S ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, A.Step h

lemma rare_of_profiles {μ : PMF ℕ} (P : Law μ)
    (hm : (∑' k : ℕ, (k : ℝ≥0∞) * μ k) < ⊤) (h : Profiles μ) : Rare μ := by
  apply rare_of_envelopes
  intro R hr ha
  obtain ⟨A,hA,h⟩ := h R hr ha
  obtain ⟨C,u⟩ := A.envelope P hm h
  exact ⟨A.M,A.S,C,A.m,hA,u⟩

theorem from_profiles (input : ∀ μ : PMF ℕ,
    (∑' k : ℕ, (k : ℝ≥0∞) * μ k) < ⊤ →
    1 < (∑' k : ℕ, (k : ℝ≥0∞) * μ k) → Law μ → Profiles μ) :
    type_of% @OMA.S_arxiv_2603_00344.main := by
  exact from_rare (fun μ hm hs P => rare_of_profiles P hm (input μ hm hs P))

end GW

namespace GW

namespace Law
variable {μ : PMF ℕ} (P : Law μ)
include P

lemma theta_anti {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) : theta μ y ≤ theta μ x := by
  apply csSup_le ⟨_,P.feas0 y⟩
  rintro t ⟨ht,z,hz,h1,hf,hg⟩
  apply le_csSup (P.feas_bdd _)
  refine ⟨ht,z,hz,h1,hf,?_⟩
  apply le_trans _ hg
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl (pow_le_pow_left₀ hx hy 2)) ht))
      (tsum_nonneg fun k => by positivity)

lemma theta_change {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    theta μ x ≤ theta μ y + theta μ 0 * (y^2-x^2) := by
  apply csSup_le ⟨_,P.feas0 x⟩
  intro t ha
  have ht0 := (le_csSup (P.feas_bdd _) ha).trans (P.theta_anti le_rfl hx)
  obtain ⟨ht,z,hz,h1,hf,hg⟩ := ha
  let s := t*(1+x^2)/(1+y^2)
  have hs : 0 ≤ s := by unfold s; positivity
  have e : s*(1+y^2) = t*(1+x^2) := div_mul_cancel₀ _ (by positivity)
  have he : s ≤ t := (div_le_iff₀ (by positivity)).mpr
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (pow_le_pow_left₀ hx hy 2)) ht)
  have he' : s ≤ theta μ y := by
    apply le_csSup (P.feas_bdd _)
    refine ⟨hs,z,hz,h1,?_,?_⟩
    · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he)
        (show 0 ≤ f μ z from tsum_nonneg fun _ => by positivity)).trans hf
    · rwa [mul_comm _ s,e,mul_comm t]
  have hle : t ≤ theta μ 0 := ht0
  nlinarith only [he',e,mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr (pow_le_pow_left₀ hx hy 2)),
    mul_le_mul_of_nonneg_right he (sq_nonneg y)]

lemma theta_positive (x : ℝ) : 0 < theta μ x := by
  obtain ⟨z,hz,h1,hf,hg⟩ := P.strict
  have hu : Continuous (fun t => Real.exp t * f μ z) := by fun_prop
  have hv : Continuous (fun t => Real.exp ((1+x^2)*t) * g μ z) := by fun_prop
  obtain ⟨t,ht,a,b⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    ((hu.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hf))).and
    (hv.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hg))))).exists
  exact ht.trans_le (le_csSup (P.feas_bdd x) ⟨ht.le,z,hz,h1,a.le,b.le⟩)

end Law

noncomputable def primitive (μ : PMF ℕ) (x : ℝ) :=
  action μ - ∫ u in Set.Ici x, theta μ u

lemma Law.primitive_bounds {μ : PMF ℕ} (P : Law μ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : x ≤ y) :
    theta μ y*(y-x) ≤ primitive μ y - primitive μ x ∧
    primitive μ y - primitive μ x ≤ theta μ x*(y-x) := by
  have hi : IntegrableOn (theta μ) (Set.Ici (0:ℝ)) :=
    Integrable.of_integral_ne_zero (action_pos P).ne'
  have ix := hi.mono_set (Set.Ici_subset_Ici.mpr hx)
  have iz : IntegrableOn (theta μ) (Set.Ico x y) := ix.mono_set Set.Ico_subset_Ici_self
  have a := setIntegral_mono_on (integrable_const (theta μ y)) iz measurableSet_Ico
    (fun z hz => P.theta_anti (hx.trans hz.1) hz.2.le)
  have b := setIntegral_mono_on iz (integrable_const (theta μ x)) measurableSet_Ico
    (fun z hz => P.theta_anti hx hz.1)
  rw [setIntegral_const,Real.volume_real_Ico_of_le hy,smul_eq_mul,mul_comm] at a b
  unfold primitive
  rw [sub_sub_sub_cancel_left,intervalIntegral.integral_Ici_sub_Ici ix hy]
  exact ⟨a,b⟩

structure Arc (μ : PMF ℕ) where
  law : Law μ
  M : ℝ
  d : ℝ
  big : 1 ≤ M
  pos : 0 < d
  room : (12+2*M)*d ≤ theta μ M

namespace Arc
variable {μ : PMF ℕ} (A : Arc μ)

noncomputable def p (x : ℝ) := theta μ x - (4+2*x)*A.d
noncomputable def P (x : ℝ) := primitive μ x - (4*x+x^2)*A.d
noncomputable def Q (x : ℝ) := A.P x - 2*A.d*x
noncomputable def H (_A : Arc μ) := theta μ 0 + 1
noncomputable def K (A : Arc μ) := 2*(1+A.M^2)

lemma Mn : 0 ≤ A.M := zero_le_one.trans A.big
lemma H1 : 1 ≤ A.H := le_add_of_nonneg_left (A.law.theta_nn _)
lemma Hn : 0 < A.H := zero_lt_one.trans_le A.H1
lemma Kp : 0 < A.K := by unfold K; positivity

lemma p_bound {x : ℝ} (hx : 0 ≤ x) (hm : x ≤ A.M) :
    8*A.d ≤ A.p x ∧ A.p x ≤ A.H := by
  unfold p H
  constructor
  · nlinarith [A.law.theta_anti hx hm,A.room,A.pos]
  · nlinarith [A.law.theta_anti le_rfl hx,A.pos]

lemma P0 : A.P 0 = 0 := by simp [P,primitive,action]
lemma Q0 : A.Q 0 = 0 := by simp [Q,A.P0]

lemma slope {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    A.p y * (y-x) + A.d*(y-x)^2 ≤ A.P y - A.P x ∧
    A.P y - A.P x ≤ A.p x * (y-x) := by
  obtain ⟨a,b⟩ := A.law.primitive_bounds hx hy
  unfold P p
  constructor <;> nlinarith only [a,b,mul_nonneg A.pos.le (sq_nonneg (y-x))]

lemma slopes {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (hm : y ≤ A.M) :
    8*A.d*(y-x) ≤ A.P y - A.P x ∧ A.P y - A.P x ≤ A.H*(y-x) := by
  obtain ⟨a,b⟩ := A.slope hx hy
  constructor
  · exact (mul_le_mul_of_nonneg_right (A.p_bound (hx.trans hy) hm).1 (sub_nonneg.mpr hy)).trans
      ((le_add_of_nonneg_right (mul_nonneg A.pos.le (sq_nonneg _))).trans a)
  · exact b.trans (mul_le_mul_of_nonneg_right (A.p_bound hx (hy.trans hm)).2 (sub_nonneg.mpr hy))

lemma tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    A.P y - A.P x ≤ A.p x * (y-x) := by
  rcases le_total x y with h|h
  · exact (A.slope hx h).2
  · linarith only [(A.slope hy h).1,mul_nonneg A.pos.le (sq_nonneg (x-y))]

lemma P_range {x : ℝ} (hx : 0 ≤ x) (hm : x ≤ A.M) :
    8*A.d*x ≤ A.P x ∧ A.P x ≤ A.H*x := by
  simpa only [sub_zero,A.P0] using A.slopes le_rfl hx hm

lemma P_meas : Measurable (fun x => A.P (min A.M (max 0 x))) := by
  apply Monotone.measurable
  intro x y h
  have h1 : 0 ≤ min A.M (max 0 x) := le_min A.Mn (le_max_left _ _)
  have h2 := min_le_left A.M (max 0 y)
  have h3 : min A.M (max 0 x) ≤ min A.M (max 0 y) := min_le_min le_rfl (max_le_max le_rfl h)
  exact sub_nonneg.mp ((mul_nonneg (by have := A.pos; positivity)
    (sub_nonneg.mpr h3)).trans (A.slopes h1 h3 h2).1)

end Arc

lemma arc_exists {μ : PMF ℕ} (P : Law μ) {R : ℝ} (hr : R < action μ) :
    ∃ A : Arc μ, R < A.Q A.M := by
  have lim : Tendsto (fun M => primitive μ M) atTop (𝓝 (action μ)) := by
    simpa only [sub_zero] using! (tendsto_integral_Ici_zero
      (f := theta μ) (μ := volume) (a := fun M : ℝ => M) tendsto_id).const_sub (action μ)
  obtain ⟨M,hm,hu⟩ := ((eventually_ge_atTop (1:ℝ)).and (lim.eventually_const_lt hr)).exists
  have ht := P.theta_positive M
  have hc : Continuous (fun d : ℝ => primitive μ M - (4*M+M^2)*d-2*d*M) := by fun_prop
  have hb : Continuous (fun d : ℝ => (12+2*M)*d) := by fun_prop
  obtain ⟨d,hd,hr,hl⟩ := ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
    ((hc.continuousWithinAt.eventually_const_lt (by simpa using hu :
      R < primitive μ M - (4*M+M^2)*0-2*0*M)).and
    (hb.continuousWithinAt.eventually_lt_const (by simpa using ht :
      (12+2*M)*0 < theta μ M)))).exists
  exact ⟨⟨P,M,d,hm,hd,hl.le⟩,hr⟩

end GW

namespace GW

lemma Law.margin {μ : PMF ℕ} (P : Law μ) {d : ℝ} (hd : 0 < d) (B : ℝ) :
    ∃ σ ρ : ℝ, 0 < σ ∧ 0 ≤ ρ ∧ ρ < 1 ∧
    ∀ z b : ℝ, 0 ≤ z → z ≤ 1 → 0 ≤ b → b ≤ B →
    Real.exp (b+d)*g μ z ≤ 1 →
    z+σ ≤ 1 ∧ g μ (z+σ) ≤ 2 ∧ Real.exp b * g μ (z+σ) + σ*2 ≤ ρ := by
  have cg : ContinuousOn (g μ) (Set.Icc 0 1) := by
    apply continuousOn_tsum (f := fun k x => (μ k).toReal * k * x^(k-1))
      (fun _ => by fun_prop) P.summ
    intro k x hx
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (pow_nonneg hx.1 _))]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hx.1 hx.2)
  have gm : 1 < g μ 1 := by simpa [g] using P.sup
  let E := Real.exp B
  have ep : 0 < E := Real.exp_pos _
  have hs : Real.exp (-d) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨ε,hε,hu⟩ := exists_between (lt_min (lt_min (sub_pos.mpr gm) zero_lt_one)
    (div_pos (sub_pos.mpr hs) (show 0 < E+3 by positivity)))
  obtain ⟨a,hl⟩ := lt_min_iff.mp hu
  obtain ⟨hg,h1⟩ := lt_min_iff.mp a
  have hd' := (lt_div_iff₀ (by positivity : 0 < E+3)).mp hl
  obtain ⟨δ,hδ,u⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous cg) ε hε
  let σ := min ε (δ/2)
  have sp : 0 < σ := by unfold σ; positivity
  have sb : σ < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have se : σ ≤ ε := min_le_left _ _
  refine ⟨σ,1-ε,sp,by linarith,by linarith,?_⟩
  intro z b hz hz' hb hb' he
  have gn : 0 ≤ g μ z := tsum_nonneg fun _ => by positivity
  have gz : g μ z ≤ 1 :=
    (le_mul_of_one_le_left gn (Real.one_le_exp_iff.mpr (by linarith : 0 ≤ b+d))).trans he
  have hu (x : ℝ) (hx : z ≤ x) (hx' : x ≤ 1) (hu' : x ≤ z+σ) :
      g μ x < g μ z + ε := by
    have h := u x (show x ∈ Set.Icc (0:ℝ) 1 from ⟨hz.trans hx,hx'⟩)
      z (show z ∈ Set.Icc (0:ℝ) 1 from ⟨hz,hz'⟩) (by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx)]; linarith)
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).2]
  have z1 : z+σ ≤ 1 := by
    by_contra! ht
    linarith [hu 1 hz' le_rfl ht.le]
  have gz' := hu (z+σ) (by linarith) z1 le_rfl
  refine ⟨z1,by linarith,?_⟩
  have hq : Real.exp b * g μ z ≤ Real.exp (-d) := by
    have ht := mul_le_mul_of_nonneg_left he (Real.exp_pos (-d)).le
    rwa [← mul_assoc,← Real.exp_add,show -d+(b+d)=b by ring,mul_one] at ht
  have ht : Real.exp b ≤ E := Real.exp_le_exp.mpr hb'
  linarith only [hq,hd',mul_le_mul_of_nonneg_left gz'.le (Real.exp_pos b).le,
    mul_le_mul_of_nonneg_right ht hε.le,se]

end GW

namespace GW
structure Model (μ : PMF ℕ) extends Arc μ where
  η : ℝ
  ep : 0 < η
  eu : η ≤ 1
  tiny : (2*M*toArc.H + 2*d + toArc.H)*η ≤ d/2

namespace Model
variable {μ : PMF ℕ} (A : Model μ)

noncomputable def e := A.d*A.η/2
noncomputable def κ := A.e*A.η
noncomputable def t (x : ℝ) := A.p x + A.e
noncomputable def b (x : ℝ) := A.t x*(1+x^2)+A.d
noncomputable def r (a : ℝ) := min A.M |a|
noncomputable def U (a : ℝ) := min A.M (max 0 (-a))
noncomputable def F (x : ℝ) :=
  if 0 < x then A.P (min A.M (max 0 x)) else A.Q A.M - A.Q (A.U x)
noncomputable def fee (t x : ℝ) :=
  if 0 < x ∧ x ≤ A.η then t*x else A.F x - A.κ

lemma en : 0 < A.e := by unfold e; have := A.pos; have := A.ep; positivity
lemma ed : A.e ≤ A.d := by unfold e; nlinarith [A.eu,A.pos]
lemma kp : 0 < A.κ := mul_pos A.en A.ep
lemma kd : A.κ ≤ A.d*A.η := mul_le_mul_of_nonneg_right A.ed A.ep.le
lemma rt (a : ℝ) : 0 ≤ A.r a ∧ A.r a ≤ A.M :=
  ⟨le_min A.Mn (abs_nonneg _),min_le_left _ _⟩
lemma ub (a : ℝ) : 0 ≤ A.U a ∧ A.U a ≤ A.M :=
  ⟨le_min A.Mn (le_max_left _ _),min_le_left _ _⟩
lemma r_pos {a : ℝ} (ha : 0 ≤ a) (hm : a ≤ A.M) : A.r a = a := by
  rw [r,abs_of_nonneg ha,min_eq_right hm]
lemma r_neg {a : ℝ} (ha : a ≤ 0) : A.r a = A.U a := by
  rw [r,U,abs_of_nonpos ha,max_eq_right (neg_nonneg.mpr ha)]
lemma U_neg {a : ℝ} (ha : a ≤ 0) : A.U a ≤ -a := by
  rw [U,max_eq_right (neg_nonneg.mpr ha)]; exact min_le_right _ _
lemma F_neg {a : ℝ} (ha : a ≤ 0) : A.F a = A.Q A.M - A.Q (A.U a) :=
  if_neg (not_lt.mpr ha)
lemma F_pos {x : ℝ} (hx : 0 < x) (hm : x ≤ A.M) : A.F x = A.P x := by
  rw [F,if_pos hx,max_eq_right hx.le,min_eq_right hm]
lemma F_meas : Measurable A.F := by
  have hv : Measurable (fun x => A.P (A.U x)) := A.P_meas.comp measurable_neg
  have hu : Measurable A.U := by unfold U; fun_prop
  exact Measurable.ite measurableSet_Ioi A.P_meas
    (measurable_const.sub (hv.sub (measurable_const.mul hu)))

lemma F_bound (x : ℝ) (hx : x ≤ A.M) : A.F x ≤ A.H*A.M := by
  have h0 := A.pos
  have h1 := A.Hn
  rcases lt_or_ge 0 x with a|a
  · rw [A.F_pos a hx]
    exact (A.P_range a.le hx).2.trans (mul_le_mul_of_nonneg_left hx h1.le)
  rw [A.F_neg a]
  unfold Arc.Q
  have h := A.ub x
  nlinarith only [(A.P_range h.1 h.2).1,(A.P_range A.Mn le_rfl).2,
    mul_nonneg h0.le h.1,mul_nonneg h0.le A.Mn]

lemma t_bounds {x : ℝ} (hx : 0 ≤ x) (hm : x ≤ A.M) :
    0 ≤ A.t x ∧ A.t x ≤ A.H ∧ A.t x+3*A.d ≤ theta μ x := by
  have hg := A.p_bound hx hm
  have e : A.t x + 3*A.d ≤ theta μ x := by
    unfold t Arc.p
    nlinarith [A.ed,A.pos]
  exact ⟨by unfold t; linarith [A.en,A.pos],
    by unfold Arc.H; linarith [A.law.theta_anti le_rfl hx,A.pos],e⟩

lemma b_bounds {x : ℝ} (hx : 0 ≤ x) (hm : x ≤ A.M) :
    0 ≤ A.b x ∧ A.b x ≤ A.H*(1+A.M^2)+A.d := by
  have g := A.t_bounds hx hm
  unfold b
  exact ⟨add_nonneg (mul_nonneg g.1 (by positivity)) A.pos.le,
    add_le_add (mul_le_mul g.2.1 (add_le_add le_rfl (pow_le_pow_left₀ hx hm 2))
      (by positivity) A.Hn.le) le_rfl⟩

lemma tilt_exists (a : ℝ) :
    ∃ T : Tilt μ A.η, T.t = A.t (A.r a) ∧ Real.exp (A.b (A.r a)+A.d)*g μ T.z ≤ 1 := by
  let x := A.r a
  obtain ⟨hx,hm⟩ := A.rt a
  obtain ⟨ht,hb,hθ⟩ := A.t_bounds hx hm
  obtain ⟨v,⟨_,z,hz,h1,hf,hg⟩,hv⟩ := exists_lt_of_lt_csSup (s := feasible μ x) ⟨_,A.law.feas0 x⟩
    (show A.t x + 2*A.d < sSup (feasible μ x) by
      change A.t x + 2*A.d < theta μ x
      change A.t x + 3*A.d ≤ theta μ x at hθ
      linarith [A.pos])
  have he : A.H*A.η ≤ A.d/2 := by
    nlinarith only [A.tiny,mul_nonneg (mul_nonneg A.Mn A.Hn.le) A.ep.le,
      mul_nonneg A.pos.le A.ep.le]
  have ha : A.t x * (1+A.η^2) ≤ v := by
    have h := mul_le_mul hb (show A.η^2 ≤ A.η by nlinarith [A.ep,A.eu]) (sq_nonneg _) A.Hn.le
    change A.t x * _ ≤ _ at h
    linarith [A.pos]
  have hvalid := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha)
    (show 0 ≤ f μ z from tsum_nonneg fun k => by positivity)).trans hf
  refine ⟨⟨A.t x,z,ht,hz,h1.le,hvalid⟩,rfl,?_⟩
  apply le_trans _ hg
  apply mul_le_mul_of_nonneg_right _ (show 0 ≤ g μ z by exact tsum_nonneg fun _ => by positivity)
  apply Real.exp_le_exp.mpr
  change A.t x*(1+x^2)+A.d+A.d ≤ (1+x^2)*v
  nlinarith only [mul_le_mul_of_nonneg_right hv.le (by positivity : 0 ≤ 1+x^2),
    mul_nonneg A.pos.le (sq_nonneg x)]

end Model
end GW

namespace GW.Model
variable {μ : PMF ℕ} (A : Model μ)

def Ready (h : ℝ) : Prop :=
  ∀ n o i, i ∈ range (o []) →
    ((¬ survives o ∧ A.η ≤ coordinate h A.M n (child i o) ∧
    ∀ j ∈ range (o []), coordinate h A.M n (child j o) ≤ coordinate h A.M n (child i o)) ∨
    (survives o ∧ survives (child i o) ∧ -A.M < coordinate h A.M (n+1) o)) →
    let a := coordinate h A.M n (child i o)
    let y := coordinate h A.M (n+1) o
    (A.F y ≤ A.F a + h*A.b (A.r a) +
      ∑ j ∈ (range (o [])).erase i, A.fee (A.t (A.r a)) (coordinate h A.M n (child j o))) ∨
    (A.F y ≤ A.F a - A.κ +
      ∑ j ∈ (range (o [])).erase i, A.fee (A.t 0) (coordinate h A.M n (child j o)))

lemma design (H : ∀ᶠ h : ℝ in 𝓝[>] 0, A.Ready h) :
    ∃ W : Shape μ, W.S = A.Q A.M ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, W.Step h := by
  choose T t v using A.tilt_exists
  obtain ⟨σ,ρ,sp,rn,ru,sl⟩ := A.law.margin A.pos (A.H*(1+A.M^2)+A.d)
  have u (a : ℝ) := sl _ _ (T a).zn (T a).zu
    (A.b_bounds (A.rt a).1 (A.rt a).2).1 (A.b_bounds (A.rt a).1 (A.rt a).2).2 (v a)
  have t0 : (T 0).t = A.t 0 := by rw [t,A.r_pos le_rfl A.Mn]
  have eos (x) (hx : 0 < x) (hm : x ≤ A.M) : A.F x ≤ (T 0).t * x := by
    rw [A.F_pos hx hm,t0]
    have h := (A.slope le_rfl hx.le).2
    rw [A.P0,sub_zero,sub_zero] at h
    unfold Model.t
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right A.en.le) hx.le)
  have flat (x) (hx : x ≤ -A.M) : A.F x = 0 := by
    rw [A.F_neg (hx.trans (neg_nonpos.mpr A.Mn)),U,
      min_eq_left (le_max_of_le_right (by linarith : A.M ≤ -x)),sub_self]
  have edge : A.Q A.M ≤ A.F A.M := by
    rw [A.F_pos (zero_lt_one.trans_le A.big) le_rfl,Arc.Q]
    exact sub_le_self _ (mul_nonneg (by have := A.pos; positivity) A.Mn)
  have center : A.Q A.M ≤ A.F 0 := by
    rw [A.F_neg le_rfl,U,neg_zero,max_self,min_eq_right A.Mn,A.Q0,sub_zero]
  let W : Shape μ :=
    ⟨A.M,A.η,A.κ,σ,ρ,A.Q A.M,A.big,A.ep,A.kp,sp,rn,ru,T 0,T,fun a => A.b (A.r a),
      A.F,A.F_meas,⟨_,A.F_bound⟩,flat,eos,edge,center,(u 0).1,
      (fun a => (u a).1),fun a => (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (u 0).2.1 sp.le)).trans (u a).2.2⟩
  refine ⟨W,rfl,?_⟩
  filter_upwards [H] with h hh
  intro n o i hi ho
  have he := hh n o i hi ho
  dsimp only [W, Shape.fee] at ho ⊢
  simp only [t,A.r_pos le_rfl A.Mn]
  exact he

end GW.Model

namespace GW.Model

variable {μ : PMF ℕ} (A : Model μ)

lemma fee_side {a x : ℝ} (hx : 0 < x) (ha : x ≤ a) (hm : a ≤ A.M) :
    A.t a * x ≤ A.fee (A.t a) x := by
  unfold fee
  split
  · exact le_rfl
  rename_i u
  have hy : A.η ≤ x := (not_le.mp (fun h => u ⟨hx,h⟩)).le
  rw [A.F_pos hx (ha.trans hm)]
  have he := (A.slope le_rfl hx.le).1
  rw [A.P0,sub_zero,sub_zero] at he
  have hp : A.p a ≤ A.p x := by
    unfold Arc.p
    nlinarith [A.law.theta_anti hx.le ha,A.pos]
  have ht : A.e ≤ A.d*x/2 := by
    unfold e
    nlinarith [A.pos]
  have hc : A.κ ≤ A.e*x := mul_le_mul_of_nonneg_left hy A.en.le
  unfold t
  nlinarith only [he,hc,mul_le_mul_of_nonneg_right ht hx.le,
    mul_le_mul_of_nonneg_right hp hx.le]

lemma advance_dead {h a y z : ℝ} (hh : 0 < h) (hs : h*(2*A.M*A.H) ≤ A.e)
    (ha : 0 ≤ a) (hay : a ≤ y) (hm : y ≤ A.M) (hy : y ≤ a+z+h*(1+y^2)) :
    A.P y ≤ A.P a + h*A.b a + A.t a*z := by
  obtain ⟨hn,hb,_⟩ := A.t_bounds ha (hay.trans hm)
  have h1 : A.t a*(y^2-a^2) ≤ (2*A.M*A.H)*(y-a) := by
    have hx : y^2-a^2 ≤ 2*A.M*(y-a) := by
      nlinarith only [mul_le_mul_of_nonneg_right
        (show y+a ≤ 2*A.M by linarith) (sub_nonneg.mpr hay)]
    nlinarith only [mul_le_mul hb hx (sub_nonneg.mpr (pow_le_pow_left₀ ha hay 2)) A.Hn.le]
  have h2 : h*A.t a*(y^2-a^2) ≤ A.e*(y-a) := by
    nlinarith only [mul_le_mul_of_nonneg_left h1 hh.le,
      mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hay)]
  have h3 : A.p a = A.t a - A.e := by unfold t; ring
  have h4 := (A.slope ha hay).2
  rw [h3] at h4
  unfold b
  nlinarith only [h2,h4,mul_le_mul_of_nonneg_left hy hn,mul_nonneg hh.le A.pos.le]

lemma dead_step {h : ℝ} (s : Size h A.M) (hh : 0 < h) (hs : h*(2*A.M*A.H) ≤ A.e)
    (n : ℕ) {o : Offspring} {i : ℕ} (hi : i ∈ range (o [])) (ho : ¬survives o)
    (hc : ∀ j ∈ range (o []), coordinate h A.M n (child j o) ≤ coordinate h A.M n (child i o)) :
    let a := coordinate h A.M n (child i o)
    let y := coordinate h A.M (n+1) o
    A.F y ≤ A.F a + h*A.b (A.r a) +
      ∑ j ∈ (range (o [])).erase i, A.fee (A.t (A.r a)) (coordinate h A.M n (child j o)) := by
  intro a y
  have p (m : ℕ) (z : Offspring) (hz : ¬survives z) : 0 < coordinate h A.M m z := by
    have u : 1 ≤ forward h A.M m z := by
      have e := s.forward_mono z (Nat.zero_le m)
      simpa only [forward,if_neg hz] using e
    apply div_pos _ hh
    unfold lam
    nlinarith
  have d (j) (hj : j ∈ range (o [])) : ¬survives (child j o) :=
    fun hl => ho (survives_of_child _ _ (mem_range.mp hj) hl)
  have ha : 0 < a := p n _ (d i hi)
  have hy : 0 < y := p _ _ ho
  have hm : y ≤ A.M := (s.coord_dead hh (n+1) ho).2
  have hay : a ≤ y := s.coord_largest hh n ho hi
  have hu := s.dead_inc hh n ho (le_refl y)
  rw [← add_sum_erase _ _ hi] at hu
  rw [A.F_pos ha (hay.trans hm),A.F_pos hy hm,A.r_pos ha.le (hay.trans hm)]
  apply le_trans (A.advance_dead hh hs ha.le hay hm hu)
  rw [mul_sum]
  refine add_le_add le_rfl (sum_le_sum fun j hj => ?_)
  have gj := (mem_erase.mp hj).2
  exact A.fee_side (p n _ (d j gj)) (hc j gj) (hay.trans hm)

end GW.Model

namespace GW.Model
variable {μ : PMF ℕ} (A : Model μ)

noncomputable def J (x : ℝ) := A.P x - 4*A.d*x

lemma J_step {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (hm : y ≤ A.M) :
    A.J x ≤ A.J y ∧ A.J y - A.J x ≤ A.H*(y-x) := by
  have h := A.slopes hx hy hm
  unfold J
  constructor <;> nlinarith [A.pos]

lemma J_nonneg {x : ℝ} (hx : 0 ≤ x) (hm : x ≤ A.M) : 0 ≤ A.J x := by
  have h := (A.J_step le_rfl hx hm).1
  simpa only [J,A.P0,mul_zero,sub_zero] using h

lemma J_pair {r x y : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hm : r ≤ A.M) (hxm : x ≤ A.M) (hym : y ≤ A.M) (h : r ≤ x+y) :
    A.J r ≤ A.J x + A.J y := by
  wlog hxy : x ≤ y generalizing x y
  · rw [add_comm]
    exact this hy hx hym hxm (by linarith) (le_of_not_ge hxy)
  rcases le_total r y with h1|h1
  · exact ((A.J_step hr h1 hym).1).trans (le_add_of_nonneg_left (A.J_nonneg hx hxm))
  have hp : A.p y ≤ A.p x := by
    unfold Arc.p
    nlinarith [A.law.theta_anti hx hxy,A.pos]
  have l := (A.slope le_rfl hx).1
  rw [A.P0,sub_zero,sub_zero] at l
  have g : 0 ≤ A.p y - 4*A.d := by linarith [(A.p_bound hy hym).1,A.pos]
  have b := mul_le_mul_of_nonneg_left (show r-y ≤ x by linarith) g
  unfold J
  nlinarith only [b,l,(A.slope hy h1).2,mul_le_mul_of_nonneg_right hp hx,
    mul_nonneg A.pos.le (sq_nonneg x)]

lemma J_many {r u E : ℝ} (hr : 0 ≤ r) (hm : r ≤ A.M)
    (hu : 0 ≤ u) (hum : u ≤ A.M) (he : 0 ≤ E) (S : Finset ℕ) (X : ℕ → ℝ)
    (hx : ∀ i ∈ S, 0 ≤ X i ∧ X i ≤ A.M)
    (h : r ≤ u+(∑ i ∈ S, X i)+E) :
    A.J r ≤ A.J u + (∑ i ∈ S, A.J (X i)) + A.H*E := by
  induction S using Finset.induction_on generalizing r with
  | empty =>
    rw [sum_empty,add_zero] at h ⊢
    rcases le_total r u with a|a
    · exact (A.J_step hr a hum).1.trans (le_add_of_nonneg_right (mul_nonneg A.Hn.le he))
    · linarith [(A.J_step hu a hm).2,
        mul_le_mul_of_nonneg_left (show r-u ≤ E by linarith) A.Hn.le]
  | @insert i S hi ih =>
    rw [sum_insert hi] at h ⊢
    have q := hx i (mem_insert_self _ _)
    let v := max (r-X i) 0
    have hn : 0 ≤ v := le_max_right _ _
    have hv : v ≤ A.M := max_le ((sub_le_self _ q.1).trans hm) A.Mn
    have ht := A.J_pair hr q.1 hn hm q.2 hv (by unfold v; linarith [le_max_left (r-X i) 0])
    have a (j) (hj : j ∈ S) := hx j (mem_insert_of_mem hj)
    have hs : v ≤ u+(∑ j ∈ S, X j)+E := by
      apply max_le
      · linarith
      · exact add_nonneg (add_nonneg hu (sum_nonneg fun j hj => (a j hj).1)) he
    linarith only [ht,ih hn hv a hs]

lemma long_move {r u V E : ℝ} (hr : 0 ≤ r) (hm : r ≤ A.M) (hu : 0 ≤ u) (hum : u ≤ A.M)
    (he : 0 ≤ E) (hs : (A.H+2*A.d)*E ≤ A.d*A.η/2) (S : Finset ℕ) (X : ℕ → ℝ)
    (hx : ∀ i ∈ S, 0 ≤ X i ∧ X i ≤ A.M)
    (h : r-u+V ≤ (∑ i ∈ S, X i)+E) (hv : 0 ≤ V)
    (hlarge : A.η ≤ (∑ i ∈ S, X i) ∨ r+A.η ≤ u) :
    A.Q r - A.Q u ≤ (∑ i ∈ S, (A.Q (X i)+A.d*X i)) - A.d*V - A.κ := by
  have ht := A.J_many hr hm hu hum he S X hx (by linarith)
  have hz : 0 ≤ ∑ i ∈ S, X i := sum_nonneg fun i hi => (hx i hi).1
  have hk : A.κ ≤ A.d*A.η/2 := by
    unfold κ e
    nlinarith only [mul_le_mul_of_nonneg_left A.eu (mul_nonneg A.pos.le A.ep.le)]
  unfold J at ht
  rw [sum_sub_distrib,← mul_sum] at ht
  unfold Arc.Q
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum]
  rcases hlarge with hl|hl
  · nlinarith only [ht,hs,hk,mul_le_mul_of_nonneg_left h A.pos.le,
      mul_le_mul_of_nonneg_left hl A.pos.le,mul_nonneg A.pos.le hv]
  · nlinarith only [ht,hs,hk,mul_le_mul_of_nonneg_left h A.pos.le,
      mul_le_mul_of_nonneg_left hl A.pos.le,mul_nonneg A.pos.le hz,
      mul_nonneg A.pos.le he]

end GW.Model

namespace GW.Model
variable {μ : PMF ℕ} (A : Model μ)

lemma tiny_left : 2*A.M*A.H*A.η + 2*A.d*A.η ≤ A.d/2 := by
  nlinarith only [A.tiny,mul_nonneg A.Hn.le A.ep.le]

lemma local_t {u r : ℝ} (hu : 0 ≤ u) (hum : u ≤ A.M) (hr : 0 ≤ r) (hm : r ≤ A.M)
    (ha : r ≤ u+2*A.η) : A.p u - 2*A.d ≤ A.t r := by
  unfold t
  rcases le_total r u with h|h
  · unfold Arc.p
    nlinarith [A.law.theta_anti hr h,A.en,A.pos]
  have hb : r^2-u^2 ≤ 4*A.M*A.η := by
    nlinarith only [mul_le_mul (show r+u ≤ 2*A.M by linarith) (show r-u ≤ 2*A.η by linarith)
      (sub_nonneg.mpr h) (by have := A.Mn; positivity)]
  have hc : theta μ 0 ≤ A.H := by unfold Arc.H; linarith
  have hi := mul_le_mul hc hb (sub_nonneg.mpr (pow_le_pow_left₀ hu h 2)) A.Hn.le
  unfold Arc.p
  nlinarith only [A.law.theta_change hu h,hi,A.tiny_left,A.en,A.pos,
    mul_le_mul_of_nonneg_left ha A.pos.le]

lemma local_b {u r : ℝ} (hu : 0 ≤ u) (hum : u ≤ A.M) (hr : 0 ≤ r) (hm : r ≤ A.M)
    (ha : r ≤ u+2*A.η) (hb : u ≤ r+A.η) :
    (A.p u-2*A.d)*(1+u^2) + A.d/2 ≤ A.b r := by
  have hs : u^2-r^2 ≤ 2*A.M*A.η := by
    nlinarith only [mul_le_mul (show u-r ≤ A.η by linarith) (show u+r ≤ 2*A.M by linarith)
      (add_nonneg hu hr) A.ep.le]
  have hg := A.t_bounds hr hm
  have hl := mul_le_mul_of_nonneg_left hs hg.1
  have ht := mul_le_mul_of_nonneg_right hg.2.1 (mul_nonneg
    (by have := A.Mn; positivity : 0 ≤ 2*A.M) A.ep.le)
  unfold b
  nlinarith only [mul_le_mul_of_nonneg_right (A.local_t hu hum hr hm ha)
    (by positivity : 0 ≤ 1+u^2),hl,ht,A.tiny_left,mul_nonneg A.pos.le A.ep.le]

lemma near_move {h u r Z V : ℝ} (hh : 0 < h) (hu : 0 ≤ u) (hum : u ≤ A.M)
    (hr : 0 ≤ r) (hm : r ≤ A.M) (hz : 0 ≤ Z) (hv : 0 ≤ V)
    (ha : r ≤ u+2*A.η) (hb : u ≤ r+A.η)
    (hsmall : h*A.K*(1+A.M)*A.H ≤ A.d/2)
    (he : r-u+V-Z ≤ h*(1+u^2)+h*(h*A.K*(1+A.M))) :
    A.Q r - A.Q u ≤ h*A.b r + (A.t r*Z - A.d*V) := by
  let q := A.p u - 2*A.d
  have hl : A.d ≤ q := by unfold q; linarith [(A.p_bound hu hum).1,A.pos]
  have hq : q ≤ A.H := by unfold q; linarith [(A.p_bound hu hum).2,A.pos]
  have hy : A.Q r - A.Q u ≤ q*(r-u) := by
    unfold Arc.Q q
    nlinarith only [A.tangent hu hr]
  have hx : q*(h*A.K*(1+A.M)) ≤ A.d/2 :=
    le_trans (mul_le_mul_of_nonneg_right hq
      (by have := A.Kp; have := A.Mn; positivity)) (by linarith)
  have ht : q ≤ A.t r := A.local_t hu hum hr hm ha
  have hf : q*(1+u^2)+A.d/2 ≤ A.b r := A.local_b hu hum hr hm ha hb
  nlinarith only [hy,mul_le_mul_of_nonneg_left he (A.pos.le.trans hl),
    mul_le_mul_of_nonneg_left hx hh.le,mul_le_mul_of_nonneg_left hf hh.le,
    mul_le_mul_of_nonneg_right ht hz,mul_le_mul_of_nonneg_right hl hv]

lemma drift_upper {h u z : ℝ} (hh : 0 < h) (hs : h ≤ 1) (hm : h*(1+A.M) ≤ 1/2)
    (hu : 0 ≤ u) (hub : u ≤ A.M) (hd : z*(lam h - h*u) ≤ h*(1+u^2)) :
    z ≤ h*A.K ∧ z ≤ h*(1+u^2)+h*(h*A.K*(1+A.M)) := by
  have ha : 1-(lam h - h*u) ≤ h*(1+A.M) := by
    unfold lam
    nlinarith
  have hb : 0 ≤ 1-(lam h - h*u) := by unfold lam; nlinarith
  have hz : z ≤ h*A.K := by
    rcases le_total z 0 with l|l
    · exact l.trans (mul_nonneg hh.le A.Kp.le)
    have e := mul_le_mul_of_nonneg_left (show 1/2 ≤ lam h - h*u by linarith) l
    unfold Arc.K
    nlinarith only [e,hd,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hub 2) hh.le]
  refine ⟨hz,?_⟩
  nlinarith only [hd,mul_le_mul hz ha hb (mul_nonneg hh.le A.Kp.le)]

end GW.Model

namespace GW.Model
variable {μ : PMF ℕ} (A : Model μ)

lemma fee_neg (t : ℝ) {x : ℝ} (hx : x ≤ 0) : -(A.d*A.U x) ≤ A.fee t x := by
  rw [fee,if_neg (fun h => hx.not_gt h.1),A.F_neg hx]
  have hu := A.ub x
  have hk : A.κ ≤ A.d*A.M := A.kd.trans
    (mul_le_mul_of_nonneg_left (A.eu.trans A.big) A.pos.le)
  unfold Arc.Q
  nlinarith only [(A.slopes hu.1 hu.2 le_rfl).1,hk,
    mul_le_mul_of_nonneg_left hu.2 A.pos.le]

lemma fee_short (t : ℝ) {x : ℝ} (hx : max x 0 ≤ A.η) :
    t * max x 0 - A.d*A.U x ≤ A.fee t x := by
  rcases lt_or_ge 0 x with a|a
  · rw [fee,if_pos ⟨a,(le_max_left _ _).trans hx⟩,max_eq_left a.le]
    exact sub_le_self _ (mul_nonneg A.pos.le (A.ub _).1)
  · rw [max_eq_right a,mul_zero,zero_sub]
    exact A.fee_neg t a

lemma fee_long {x : ℝ} (hx : x ≤ A.M) :
    A.Q (max x 0)+A.d*max x 0-A.d*A.U x ≤ A.fee (A.t 0) x := by
  rcases lt_or_ge 0 x with a|a
  · rw [max_eq_left a.le,fee]
    have u := mul_nonneg A.pos.le (A.ub x).1
    unfold Arc.Q
    split
    · have h := (A.slope le_rfl a.le).2
      rw [A.P0,sub_zero,sub_zero] at h
      unfold t
      nlinarith only [u,h,mul_nonneg A.en.le a.le,mul_nonneg A.pos.le a.le]
    · rename_i h
      have hu := (not_le.mp (fun e => h ⟨a,e⟩)).le
      rw [A.F_pos a hx]
      nlinarith only [u,A.kd,mul_le_mul_of_nonneg_left hu A.pos.le]
  · rw [max_eq_right a,A.Q0,mul_zero,add_zero,zero_sub]
    exact A.fee_neg _ a

lemma local_fees (S : Finset ℕ) (X : ℕ → ℝ) (t : ℝ)
    (h : (∑ j ∈ S, max (X j) 0) ≤ A.η) :
    t * (∑ j ∈ S, max (X j) 0) - A.d * (∑ j ∈ S, A.U (X j)) ≤
      ∑ j ∈ S, A.fee t (X j) := by
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro j hj
  exact A.fee_short _ ((single_le_sum (f := fun j => max (X j) 0)
    (fun _ _ => le_max_right _ _) hj).trans h)

lemma other_fees (S : Finset ℕ) (X : ℕ → ℝ) (hx : ∀ j ∈ S, X j ≤ A.M) :
    (∑ j ∈ S, (A.Q (max (X j) 0)+A.d*max (X j) 0)) - A.d * (∑ j ∈ S, A.U (X j)) ≤
      ∑ j ∈ S, A.fee (A.t 0) (X j) := by
  rw [mul_sum,← sum_sub_distrib]
  exact sum_le_sum fun j hj => A.fee_long (hx _ hj)

lemma compare_sum (S : Finset ℕ) (X : ℕ → ℝ) :
    (∑ j ∈ S, X j) ≤ (∑ j ∈ S, max (X j) 0) - ∑ j ∈ S, A.U (X j) := by
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro j _
  rcases le_total (X j) 0 with a|a
  · rw [max_eq_right a]
    linarith [A.U_neg a]
  · rw [max_eq_left a,U,max_eq_left (neg_nonpos.mpr a),min_eq_right A.Mn,sub_zero]

end GW.Model

namespace GW.Model
variable {μ : PMF ℕ} (A : Model μ)

structure Small (A : Model μ) (h : ℝ) : Prop where
  size : Size h A.M
  pos : 0 < h
  side : h*(2*A.M*A.H) ≤ A.e
  low : h*(1+A.M) ≤ 1/2
  step : h*A.K ≤ A.η
  near : h*A.K*(1+A.M)*A.H ≤ A.d/2
  far : (A.H+2*A.d)*(h*A.K) ≤ A.d*A.η/2

lemma live_step {h : ℝ} (s : A.Small h) (n : ℕ) {o : Offspring} {i : ℕ}
    (hi : i ∈ range (o [])) (ho : survives o) (hc : survives (child i o))
    (hy : -A.M < coordinate h A.M (n+1) o) :
    let a := coordinate h A.M n (child i o)
    let y := coordinate h A.M (n+1) o
    (A.F y ≤ A.F a + h*A.b (A.r a) +
      ∑ j ∈ (range (o [])).erase i, A.fee (A.t (A.r a)) (coordinate h A.M n (child j o))) ∨
    (A.F y ≤ A.F a - A.κ +
      ∑ j ∈ (range (o [])).erase i, A.fee (A.t 0) (coordinate h A.M n (child j o))) := by
  intro a y
  let S := (range (o [])).erase i
  let X (j : ℕ) := coordinate h A.M n (child j o)
  let u := -y
  let r := A.U a
  let Z := ∑ j ∈ S, max (X j) 0
  let V := ∑ j ∈ S, A.U (X j)
  have hn : y ≤ 0 := s.size.coord_live s.pos (n+1) ho
  have ha : a ≤ 0 := s.size.coord_live s.pos n hc
  have hu : 0 ≤ u := neg_nonneg.mpr hn
  have hum : u ≤ A.M := by change -A.M < y at hy; unfold u; linarith
  have hr : 0 ≤ r := (A.ub a).1
  have hm : r ≤ A.M := (A.ub a).2
  have hz : 0 ≤ Z := sum_nonneg fun _ _ => le_max_right _ _
  have hv : 0 ≤ V := sum_nonneg fun _ _ => (A.ub _).1
  have hd : (r-u+V-Z)*(lam h-h*u) ≤ h*(1+u^2) := by
    have e := s.size.coord_increment s.pos n o
    rw [← add_sum_erase _ _ hi] at e
    change (y-(a+∑ j ∈ S, X j))*forward h A.M (n+1) o ≤ h*(1+y^2) at e
    have hL : lam h-h*u = forward h A.M (n+1) o := by
      unfold u y
      rw [mul_neg,sub_neg_eq_add,Size.coord_eq s.pos]
    have h1 : r ≤ -a := A.U_neg ha
    have h2 : (∑ j ∈ S, X j) ≤ Z - V := A.compare_sum S X
    rw [hL,show u^2 = y^2 from neg_sq y]
    apply le_trans _ e
    apply mul_le_mul_of_nonneg_right _ (s.size.forward_range _ _).1
    unfold u
    linarith
  obtain ⟨h1,h2⟩ := A.drift_upper s.pos s.size.small s.low hu hum hd
  have hfy : A.F y = A.Q A.M - A.Q u := by
    rw [A.F_neg hn,U,max_eq_right hu,min_eq_right hum]
  rw [hfy,A.F_neg ha,A.r_neg ha]
  change A.Q A.M - A.Q u ≤ A.Q A.M - A.Q r + h*A.b r + (∑ j ∈ S, A.fee (A.t r) (X j)) ∨
    A.Q A.M - A.Q u ≤ A.Q A.M - A.Q r - A.κ + (∑ j ∈ S, A.fee (A.t 0) (X j))
  by_cases hbig : A.η ≤ Z ∨ r+A.η ≤ u
  · right
    have hx (j) (_ : j ∈ S) : X j ≤ A.M := by
      by_cases hl : survives (child j o)
      · exact (s.size.coord_live s.pos n hl).trans A.Mn
      · exact (s.size.coord_dead s.pos n hl).2
    have hu' := A.long_move hr hm hu hum (mul_nonneg s.pos.le A.Kp.le) s.far S
      (fun j => max (X j) 0) (fun j hj => ⟨le_max_right _ _,max_le (hx _ hj) A.Mn⟩)
      (V := V) (by change r-u+V ≤ Z+h*A.K; linarith) hv hbig
    have hf := A.other_fees S X hx
    unfold V at hu'
    linarith only [hf,hu']
  · left
    push Not at hbig
    have ha' : r ≤ u+2*A.η := by linarith [s.step,hbig.1]
    have he := A.near_move s.pos hu hum hr hm hz hv ha' hbig.2.le s.near h2
    have hf := A.local_fees S X (A.t r) hbig.1.le
    unfold Z V at he
    linarith only [he,hf]

lemma ready {h : ℝ} (s : A.Small h) : A.Ready h := by
  intro n o i hi ho
  rcases ho with ⟨ho,_,hc⟩|⟨ho,hc,hy⟩
  · exact Or.inl (A.dead_step s.size s.pos s.side n hi ho hc)
  · exact A.live_step s n hi ho hc hy

end GW.Model

namespace GW

lemma small_linear {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) (hf : Continuous f) (hz : f 0 = 0) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, f h ≤ a :=
  (hf.continuousWithinAt.eventually_lt_const (show f 0 < a by rwa [hz])).mono
    (fun _ h => h.le)

lemma Model.ready_eventually {μ : PMF ℕ} (A : Model μ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, A.Ready h := by
  have hd := A.pos
  have he := A.ep
  filter_upwards [self_mem_nhdsWithin,
    (size_small A.big).filter_mono (nhdsWithin_mono _ Set.Ioi_subset_Ici_self),
    small_linear A.en (fun h => h*(2*A.M*A.H)) (by fun_prop) (by simp),
    small_linear (by norm_num : (0:ℝ) < 1/2) (fun h => h*(1+A.M)) (by fun_prop) (by simp),
    small_linear A.ep (fun h => h*A.K) (by fun_prop) (by simp),
    small_linear (half_pos hd) (fun h => h*A.K*(1+A.M)*A.H) (by fun_prop) (by simp),
    small_linear (half_pos (mul_pos hd he)) (fun h => (A.H+2*A.d)*(h*A.K)) (by fun_prop)
      (by simp)] with h hh s a b c d e
  exact A.ready ⟨s,hh,a,b,c,d,e⟩

theorem profiles {μ : PMF ℕ} (P : Law μ) : Profiles μ := by
  intro R _ hr
  obtain ⟨A,hA⟩ := arc_exists P hr
  have hd := A.pos
  obtain ⟨η,hη,he,hu⟩ := ((show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin).and
    ((small_linear zero_lt_one (fun h => h) (by fun_prop) rfl).and
      (small_linear (half_pos hd) (fun h => (2*A.M*A.H+2*A.d+A.H)*h)
        (by fun_prop) (by simp)))).exists
  let B : Model μ := ⟨A,η,hη,he,hu⟩
  obtain ⟨W,hW,u⟩ := B.design B.ready_eventually
  exact ⟨W,hA.trans_eq hW.symm,u⟩

end GW

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_00344.main := by
  have profiles : ∀ μ : PMF ℕ,
      (∑' k : ℕ, (k : ℝ≥0∞) * μ k) < ⊤ →
      1 < (∑' k : ℕ, (k : ℝ≥0∞) * μ k) → GW.Law μ → GW.Profiles μ :=
    fun _ _ _ P => GW.profiles P
  exact GW.from_profiles profiles

