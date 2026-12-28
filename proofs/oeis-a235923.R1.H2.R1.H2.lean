import OMAReductions.R_oeis_a235923_R1_H2_R1
import Mathlib

/-!
# A uniform upper-bound sieve for squarefree levels

This adapts our Ramanujan sum construction from the Type II bound in
HardyLittlewood.first_hardy_littlewood_conjecture.R2.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H2.R2.H1.R1.H1.R1.H1
to the relative errors in this problem. Everything is proved here.

Take R equal to the integer part of the eighth root of X and weight
the d-th Ramanujan sum by μ(d)/d, for d ≤ R. The combined weight on a
prime greater than R is the sum G of μ(d)²/d. Discarding square
multiples bounds the harmonic sum H by 4G. For the second moment the
main term is diagonal by Möbius inversion and the totient identity,
and is bounded by ρ X G.

Only squarefree least common multiples up to R² occur with nonzero
coefficient. The key to the error term is to retain the factor
1/lcm(a,b) in the hypothesis, giving gcd(a,b) after expansion.
Majorizing this gcd by the sum of the common divisors and switching
sums bounds the total error by X H⁵ / log⁶ X. The remaining logarithm
absorbs the dependence on ρ at the threshold. Chebyshev's lower bound
finishes the comparison with π(X).
-/

noncomputable section
namespace UniformPrimeSieve
open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction.Moebius Nat.Prime

private def H (R : ℕ) := ∑ d ∈ Icc 1 R, (1:ℝ)/d
private def G (R : ℕ) := ∑ d ∈ Icc 1 R, (μ d:ℝ)^2 / d

private lemma pool_down {R d e : ℕ} (hd : d ∈ Icc 1 R) (he : e ∣ d) :
    e ∈ Icc 1 R := by
  obtain ⟨h,h'⟩ := mem_Icc.mp hd
  exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos he h,(Nat.le_of_dvd h he).trans h'⟩

private lemma frac (R : ℕ) {q : ℕ} (hq : 0 < q) :
    (∑ d ∈ Icc 1 R with q ∣ d, (1:ℝ)/d) ≤ (1/(q:ℝ)) * H R := by
  let P := Icc 1 R
  let D := P.filter fun d => q*d ∈ P
  have hd : D ⊆ P := filter_subset _ _
  rw [H,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hd (fun _ _ _ => by positivity))
  refine le_of_eq (Eq.symm ?_)
  apply sum_bij (fun d _ => q*d)
  · exact fun d hd => mem_filter.mpr ⟨(mem_filter.mp hd).2,dvd_mul_right q d⟩
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hq h
  · intro d hd
    obtain ⟨h,⟨b,rfl⟩⟩ := mem_filter.mp hd
    exact ⟨b,mem_filter.mpr ⟨pool_down h (dvd_mul_left _ _),h⟩,rfl⟩
  intro d _
  rw [Nat.cast_mul]
  simp [div_eq_mul_inv,mul_comm]

private lemma sqsum (R : ℕ) :
    ∑ p ∈ Ioc 1 R, 1/(p:ℝ)^2 ≤ 3/4 := by
  rcases le_total 2 R with h|h
  · suffices ∑ p ∈ Ioc 1 R, 1/(p:ℝ)^2 ≤ 3/4 - 1/(R:ℝ) from
      this.trans (sub_le_self _ (by positivity))
    induction R,h using Nat.le_induction with
    | base => norm_num
    | succ R h ih =>
      have hp : (0:ℝ) < R := by exact_mod_cast (show 0 < R by omega)
      rw [sum_Ioc_succ_top (by omega),Nat.cast_succ]
      have hb : 1/((R:ℝ)+1)^2 ≤ 1/(R:ℝ) - 1/(R+1:ℝ) := by
        field_simp
        linarith
      linarith
  interval_cases R <;> norm_num

private lemma density (R : ℕ) : H R ≤ 4 * G R := by
  let f (p d : ℕ) := if p*p ∣ d then (1:ℝ)/d else 0
  have hd (d : ℕ) (hd : d ∈ Icc 1 R) :
      (1:ℝ)/d - (μ d:ℝ)^2/d ≤ ∑ p ∈ Ioc 1 R, f p d := by
    have h (p : ℕ) : 0 ≤ f p d := by unfold f; split <;> positivity
    by_cases hs : Squarefree d
    · have he : (μ d:ℝ)^2 = 1 := by
        exact_mod_cast (show μ d ^ 2 = 1 by rw [moebius_sq,if_pos hs])
      rw [he,sub_self]
      exact sum_nonneg fun i _ => h i
    have h₀ := mem_Icc.mp hd
    rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨p,hp,hp'⟩ := hs
    have hr := (Nat.le_of_dvd h₀.1 ((dvd_mul_right p p).trans hp')).trans h₀.2
    refine le_trans ?_ (single_le_sum (fun i _ => h i) (mem_Ioc.mpr ⟨hp.one_lt,hr⟩))
    simp only [f,if_pos hp']
    exact sub_le_self _ (by positivity)
  have he : H R - G R ≤ 3/4 * H R := by
    rw [H,G,← sum_sub_distrib]
    refine (sum_le_sum hd).trans ?_
    rw [sum_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (sqsum R)
      (show 0 ≤ H R by unfold H; positivity))
    rw [sum_mul]
    apply sum_le_sum
    intro p hp
    have hpos : 0 < p := Nat.lt_trans zero_lt_one (mem_Ioc.mp hp).1
    simp only [f,← sum_filter,sq]
    simpa only [Nat.cast_mul,H] using frac R (Nat.mul_pos hpos hpos)
  linarith

private lemma mu_sum (n : ℕ) : ∑ r ∈ n.divisors, (μ r : ℝ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun g : ArithmeticFunction ℤ => g n) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply,one_apply] at h
  exact_mod_cast h

private lemma diag {d t : ℕ} (hd : 0 < d) (ht : 0 < t) :
    ∑ a ∈ d.divisors, (if t ∣ a then (μ (d/a):ℝ) else 0) =
      if t = d then 1 else 0 := by
  rw [← Nat.sum_divisorsAntidiagonal (fun a b => if t ∣ a then (μ b:ℝ) else 0),
    Nat.sum_divisorsAntidiagonal' (fun a b => if t ∣ a then (μ b:ℝ) else 0),← sum_filter]
  by_cases h : t ∣ d
  · have he : d.divisors.filter (fun b => t ∣ d/b) = (d/t).divisors := by
      ext b
      rw [mem_filter]
      constructor
      · rintro ⟨hb,ht'⟩
        rw [Nat.dvd_div_iff_mul_dvd (Nat.mem_divisors.mp hb).1,mul_comm] at ht'
        exact Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd h).mpr ht',
          (Nat.div_pos (Nat.le_of_dvd hd h) ht).ne'⟩
      intro hb
      have ht' := (Nat.dvd_div_iff_mul_dvd h).mp (Nat.mem_divisors.mp hb).1
      have hbd : b ∣ d := (dvd_mul_left b t).trans ht'
      exact ⟨Nat.mem_divisors.mpr ⟨hbd,hd.ne'⟩,(Nat.dvd_div_iff_mul_dvd hbd).mpr
        (by rw [mul_comm]; exact ht')⟩
    have hh : d/t = 1 ↔ t = d :=
      ⟨fun he => by simpa [he] using Nat.div_mul_cancel h,fun he => by subst t; exact Nat.div_self hd⟩
    simp only [he,mu_sum,hh]
  rw [if_neg (show t ≠ d by rintro rfl; exact h dvd_rfl)]
  apply sum_eq_zero
  intro b hb
  obtain ⟨hb,ht'⟩ := mem_filter.mp hb
  exact False.elim (h (ht'.trans (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hb).1)))

private lemma orthogonal_aux {d b : ℕ} (hd : 0 < d) (hb : 0 < b) :
    ∑ a ∈ d.divisors, (μ (d/a):ℝ) * (a.gcd b : ℝ) =
      if d ∣ b then (d.totient:ℝ) else 0 := by
  have eq (a : ℕ) : (a.gcd b:ℝ) =
      ∑ t ∈ b.divisors, if t ∣ a then (t.totient:ℝ) else 0 := by
    have he : b.divisors.filter (fun t => t ∣ a) = (a.gcd b).divisors := by
      ext t
      have hp := Nat.gcd_pos_of_pos_right a hb
      simp [Nat.mem_divisors,hb.ne',hp.ne',Nat.dvd_gcd_iff,and_comm]
    rw [← sum_filter,he]
    exact_mod_cast (Nat.sum_totient _).symm
  simp_rw [eq,mul_sum]
  rw [sum_comm]
  have ht (t : ℕ) (h : t ∈ b.divisors) :
      ∑ a ∈ d.divisors, (μ (d/a):ℝ) * (if t ∣ a then (t.totient:ℝ) else 0) =
        if t = d then (t.totient:ℝ) else 0 := by
    have hp := Nat.pos_of_mem_divisors h
    have hh := congrArg (· * (t.totient:ℝ)) (diag hd hp)
    simpa only [sum_mul,ite_mul,mul_ite,mul_zero,zero_mul,one_mul] using hh
  rw [sum_congr rfl ht]
  simp [Nat.mem_divisors,hb.ne']

private lemma orthogonal {d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    ∑ a ∈ d.divisors, ∑ b ∈ e.divisors, (μ (d/a):ℝ) * (μ (e/b):ℝ) * (a.gcd b : ℝ) =
        if d = e then (d.totient:ℝ) else 0 := by
  rw [sum_comm]
  have h (b : ℕ) (hb : b ∈ e.divisors) :
      ∑ a ∈ d.divisors, (μ (d/a):ℝ) * (μ (e/b):ℝ) * (a.gcd b : ℝ) =
        (if d ∣ b then (μ (e/b):ℝ) else 0) * (d.totient:ℝ) := by
    have hh := congrArg ((μ (e/b):ℝ) * ·) (orthogonal_aux hd (Nat.pos_of_mem_divisors hb))
    simpa only [mul_sum,mul_ite,ite_mul,mul_zero,zero_mul,mul_assoc,mul_left_comm,mul_comm] using hh
  rw [sum_congr rfl h,← sum_mul,diag he hd]
  simp

private def rsum (d x : ℕ) := ∑ a ∈ d.divisors, if a ∣ x then (μ (d/a):ℝ)*a else 0

private lemma rsum_rough {x R : ℕ} (hr : ∀ d : ℕ, 1 < d → d ≤ R → ¬d ∣ x)
    {d : ℕ} (hd : 0 < d) (hd' : d ≤ R) : rsum d x = (μ d:ℝ) := by
  rw [rsum,sum_eq_single_of_mem 1 (Nat.one_mem_divisors.mpr hd.ne')]
  · simp
  intro a ha hne
  have ha₀ := Nat.pos_of_mem_divisors ha
  exact if_neg (hr a (by omega) ((Nat.le_of_dvd hd (Nat.mem_divisors.mp ha).1).trans hd'))

private def amp (d a : ℕ) := (μ (d/a):ℝ)*a
private def count (A : Finset ℕ) (u : ℕ) : ℝ := (A.filter (fun x => u ∣ x)).card

private lemma inner_corr (A : Finset ℕ) (d e : ℕ) :
    ∑ n ∈ A, rsum d n * rsum e n =
      ∑ a ∈ d.divisors, ∑ b ∈ e.divisors, amp d a * amp e b * count A (a.lcm b) := by
  simp only [rsum,sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  conv_rhs => rw [count,mul_comm,← nsmul_eq_mul,← sum_const,sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases ha : a ∣ n <;> by_cases hb : b ∣ n <;>
    simp [Nat.lcm_dvd_iff,ha,hb,amp]

private def wt (d : ℕ) := (μ d:ℝ)/d
private def wave (R x : ℕ) := ∑ d ∈ Icc 1 R, wt d * rsum d x

private lemma expansion (A : Finset ℕ) (R : ℕ) :
    ∑ n ∈ A, wave R n^2 =
      ∑ d ∈ Icc 1 R, ∑ e ∈ Icc 1 R,
        (wt d * wt e) * ∑ n ∈ A, rsum d n * rsum e n := by
  simp only [wave,sq,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro n _
  ring

/- The total error uses five harmonic sums. Two come from the two
divisor sums in the weights, and three from the gcd correlation. -/
private def ind (k a : ℕ) : ℝ := if k ∣ a then 1 else 0
private def mult (d k : ℕ) := ∑ a ∈ d.divisors, ind k a
private def cost (d e : ℕ) := ∑ a ∈ d.divisors, ∑ b ∈ e.divisors, (a.gcd b : ℝ)

private lemma switch {s t u : Finset ℕ} {f g : ℕ → ℕ → ℝ} {w : ℕ → ℕ → ℝ}
    (h : ∀ d ∈ s, ∀ e ∈ t, w d e ≤ ∑ k ∈ u, k * f d k * g e k) :
    ∑ d ∈ s, ∑ e ∈ t, w d e ≤ ∑ k ∈ u, k * (∑ d ∈ s, f d k) * ∑ e ∈ t, g e k := by
  refine (sum_le_sum (fun d hd => sum_le_sum (fun e he => h d hd e he))).trans_eq ?_
  simp only [mul_sum,sum_mul]
  conv_lhs =>
    enter [2,d]
    rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private lemma cost_le {R d e : ℕ} (hd : d ∈ Icc 1 R) (he : e ∈ Icc 1 R) :
    cost d e ≤ ∑ k ∈ Icc 1 R, k * mult d k * mult e k := by
  apply switch (f:=fun a k => ind k a) (g:=fun b k => ind k b)
  intro a ha b hb
  have ha' := mem_Icc.mp (pool_down hd (Nat.mem_divisors.mp ha).1)
  have hb' := mem_Icc.mp (pool_down he (Nat.mem_divisors.mp hb).1)
  have hg : a.gcd b ∈ Icc 1 R := mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_right a hb'.1,
    (Nat.gcd_le_left b ha'.1).trans ha'.2⟩
  have h (k a : ℕ) : 0 ≤ ind k a := by unfold ind; split <;> norm_num
  refine le_trans ?_ (single_le_sum (fun k _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (h k a)) (h k b)) hg)
  simp [ind,Nat.gcd_dvd_left,Nat.gcd_dvd_right]

private lemma mult_le (R : ℕ) {k : ℕ} (hk : 0 < k) :
    ∑ d ∈ Icc 1 R, 1/(d:ℝ) * mult d k ≤ 1/(k:ℝ) * (H R)^2 := by
  let P := (Icc 1 R).filter fun a => k ∣ a
  have h (d : ℕ) (hd : d ∈ Icc 1 R) :
      1/(d:ℝ) * mult d k = ∑ a ∈ P, if a ∣ d then 1/(d:ℝ) else 0 := by
    have hd' : 0 < d := (mem_Icc.mp hd).1
    have he : d.divisors.filter (fun a => k ∣ a) = P.filter (fun a => a ∣ d) := by
      ext a
      simp only [mem_filter,P,Nat.mem_divisors]
      exact ⟨fun ⟨⟨ha,_⟩,h⟩ => ⟨⟨pool_down hd ha,h⟩,ha⟩,
        fun ⟨⟨_,h⟩,ha⟩ => ⟨⟨ha,hd'.ne'⟩,h⟩⟩
    simp only [mult,ind,← sum_filter,he,mul_sum,mul_one]
  rw [sum_congr rfl h,sum_comm]
  have hn : 0 ≤ H R := by unfold H; positivity
  refine le_trans (b:=∑ a ∈ P, 1/(a:ℝ) * H R) ?_ ?_
  · apply sum_le_sum
    intro a ha
    rw [← sum_filter]
    exact frac R (show 0 < a from (mem_Icc.mp (mem_filter.mp ha).1).1)
  rw [← sum_mul,sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (frac R hk) hn

private lemma total_cost (R : ℕ) :
    ∑ d ∈ Icc 1 R, ∑ e ∈ Icc 1 R, (1/(d:ℝ) * (1/e)) * cost d e ≤ (H R)^5 := by
  let f (d k : ℕ) := 1/(d:ℝ) * mult d k
  refine (switch (f:=f) (g:=f) (u:=Icc 1 R) ?_).trans ?_
  · intro d hd e he
    refine (mul_le_mul_of_nonneg_left (cost_le hd he) (by positivity : 0 ≤ 1/(d:ℝ) * (1/e))).trans_eq ?_
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    dsimp [f]
    ring
  have hh : (H R)^5 = ∑ k ∈ Icc 1 R, 1/(k:ℝ) * (H R)^4 := by
    rw [← sum_mul,show (∑ k ∈ Icc 1 R, 1/(k:ℝ)) = H R from rfl]
    ring
  rw [hh]
  apply sum_le_sum
  intro k hk
  have hk' : 0 < k := (mem_Icc.mp hk).1
  have h : 0 ≤ ∑ d ∈ Icc 1 R, f d k := by
    apply sum_nonneg
    intro d _
    refine mul_nonneg (by positivity : 0 ≤ 1/(d:ℝ)) (sum_nonneg ?_)
    intro a _
    unfold ind
    split <;> norm_num
  have hu : ∑ d ∈ Icc 1 R, f d k ≤ 1/(k:ℝ) * (H R)^2 := mult_le R hk'
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg k)) hu h (by positivity)).trans_eq ?_
  field_simp

private def accurate (A : Finset ℕ) (R : ℕ) (Y E : ℝ) :=
  ∀ q : ℕ, 0 < q → Squarefree q → q ≤ R^2 →
    |count A q - Y / q| ≤ E / q

private lemma squarefree_lcm {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (a.lcm b) := by
  rw [Nat.squarefree_iff_factorization_le_one (Nat.lcm_ne_zero ha.ne_zero hb.ne_zero),
    Nat.factorization_lcm ha.ne_zero hb.ne_zero]
  intro p
  exact sup_le ((Nat.squarefree_iff_factorization_le_one ha.ne_zero).mp ha p)
    ((Nat.squarefree_iff_factorization_le_one hb.ne_zero).mp hb p)

private lemma local_bound {A : Finset ℕ} {R d e a b : ℕ} {Y E : ℝ}
    (h : accurate A R Y E) (hd : d ∈ Icc 1 R) (he : e ∈ Icc 1 R)
    (sd : Squarefree d) (se : Squarefree e)
    (ha : a ∈ d.divisors) (hb : b ∈ e.divisors) :
    |amp d a * amp e b * count A (a.lcm b) -
      Y * ((μ (d/a):ℝ) * (μ (e/b):ℝ) * (a.gcd b:ℝ))| ≤ E * (a.gcd b:ℝ) := by
  have ha' := (Nat.mem_divisors.mp ha).1
  have hb' := (Nat.mem_divisors.mp hb).1
  have hp := Nat.lcm_pos (Nat.pos_of_mem_divisors ha) (Nat.pos_of_mem_divisors hb)
  have hc := h _ hp (squarefree_lcm (sd.squarefree_of_dvd ha') (se.squarefree_of_dvd hb'))
    ((Nat.lcm_le_mul (Nat.pos_of_mem_divisors ha) (Nat.pos_of_mem_divisors hb)).trans
      (by rw [sq]; exact Nat.mul_le_mul (mem_Icc.mp (pool_down hd ha')).2 (mem_Icc.mp (pool_down he hb')).2))
  have ht : (a.lcm b:ℝ)*(a.gcd b:ℝ) = (a:ℝ)*b := by exact_mod_cast Nat.lcm_mul_gcd a b
  have eq : Y * ((μ (d/a):ℝ) * (μ (e/b):ℝ) * (a.gcd b:ℝ)) =
      amp d a * amp e b * (Y / (a.lcm b:ℝ)) := by
    unfold amp
    field_simp
    linarith [congrArg (fun z => Y * (μ (d/a):ℝ) * (μ (e/b):ℝ)*z) ht]
  have h₁ (d a : ℕ) : |amp d a| ≤ a := by
    rw [amp,abs_mul,Nat.abs_cast]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _)
      (by exact_mod_cast (abs_moebius_le_one (n:=d/a)))
  rw [eq,← mul_sub,abs_mul,abs_mul]
  refine (mul_le_mul (mul_le_mul (h₁ d a) (h₁ e b) (abs_nonneg _) (Nat.cast_nonneg _))
    hc (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [← ht]
  field_simp

private lemma pair_bound {A : Finset ℕ} {R d e : ℕ} {Y E : ℝ}
    (hE : 0 ≤ E) (h : accurate A R Y E) (hd : d ∈ Icc 1 R) (he : e ∈ Icc 1 R) :
    wt d * wt e * (∑ n ∈ A, rsum d n * rsum e n) ≤
      Y * (wt d * wt e * (if d = e then (d.totient:ℝ) else 0)) +
        E * (1/(d:ℝ) * (1/e) * cost d e) := by
  have hn : 0 ≤ cost d e := by unfold cost; positivity
  by_cases sd : Squarefree d
  case neg => simp [wt,moebius_eq_zero_of_not_squarefree sd]; positivity
  by_cases se : Squarefree e
  case neg => simp [wt,moebius_eq_zero_of_not_squarefree se]; positivity
  have hd' : 0 < d := (mem_Icc.mp hd).1
  have he' : 0 < e := (mem_Icc.mp he).1
  have hm (d : ℕ) : |wt d| ≤ 1/(d:ℝ) := by
    rw [wt,abs_div,Nat.abs_cast]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (abs_moebius_le_one (n:=d))) (Nat.cast_nonneg d)
  rw [add_comm,← sub_le_iff_le_add,mul_left_comm Y,← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,mul_left_comm E]
  refine mul_le_mul (mul_le_mul (hm d) (hm e) (abs_nonneg _) (by positivity))
    ?_ (abs_nonneg _) (by positivity)
  rw [inner_corr,← orthogonal hd' he',cost]
  simp only [mul_sum,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ ha =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ hb => local_bound h hd he sd se ha hb))

private lemma energy {A : Finset ℕ} {R : ℕ} {Y E : ℝ}
    (hY : 0 ≤ Y) (hE : 0 ≤ E) (h : accurate A R Y E) :
    ∑ n ∈ A, wave R n ^ 2 ≤ Y * G R + E * (H R)^5 := by
  let P := Icc 1 R
  let g (d e : ℕ) := wt d * wt e * (if d = e then (d.totient:ℝ) else 0)
  have hmain : ∑ d ∈ P, ∑ e ∈ P, g d e ≤ G R := by
    apply sum_le_sum
    intro d hd
    have hp : 0 < d := (mem_Icc.mp hd).1
    simp only [g,mul_ite,mul_zero,sum_ite_eq,if_pos hd]
    rw [wt,div_mul_div_comm,← sq,div_mul_eq_mul_div]
    have hh : (d.totient:ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
    field_simp
    exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hmain hY)
    (mul_le_mul_of_nonneg_left (total_cost R) hE))
  rw [expansion]
  conv_rhs => simp only [P,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun _ hd => sum_le_sum fun _ he => pair_bound hE h hd he

private def level (X : ℕ) := X.sqrt.sqrt.sqrt

private lemma lower (X : ℕ) : level X ^ 8 ≤ X := by
  have h : level X * level X ≤ X.sqrt.sqrt := Nat.sqrt_le _
  have hh := (Nat.mul_le_mul h h).trans (Nat.sqrt_le _)
  have hhh := (Nat.mul_le_mul hh hh).trans (Nat.sqrt_le _)
  simpa only [show level X * level X * (level X * level X) *
    (level X * level X * (level X * level X)) = level X ^ 8 by ring] using hhh

private lemma upper (X : ℕ) : X < (level X + 1)^8 := by
  let L := level X + 1
  have h : X.sqrt.sqrt + 1 ≤ L * L := Nat.lt_succ_sqrt _
  have hh : X.sqrt + 1 ≤ (L * L) * (L * L) := (Nat.lt_succ_sqrt _).trans_le (Nat.mul_le_mul h h)
  have hhh := (Nat.lt_succ_sqrt X).trans_le (Nat.mul_le_mul hh hh)
  simpa only [show L * L * (L * L) * (L * L * (L * L)) = L ^ 8 by ring] using hhh

private lemma level_sq (X : ℕ) : level X ^ 2 ≤ X := by
  have h : level X * level X ≤ X.sqrt.sqrt := Nat.sqrt_le _
  rw [sq]
  exact h.trans ((Nat.sqrt_le_self _).trans (Nat.sqrt_le_self _))

private lemma lower_log {X : ℕ} (h : 0 < X) : Real.log X ≤ 32 * G (level X) := by
  have hl : Real.log X ≤ Real.log ((((level X + 1 : ℕ) : ℝ)) ^ 8) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (upper X).le)
  rw [Real.log_pow] at hl
  have hu : Real.log ((level X + 1 : ℕ) : ℝ) ≤ H (level X) := by
    simpa [H,harmonic_eq_sum_Icc,one_div] using log_add_one_le_harmonic (level X)
  norm_num at hl hu
  linarith [density (level X)]

private lemma upper_log {X : ℕ} (hl : 1 ≤ Real.log X) :
    H (level X) ≤ 2 * Real.log X := by
  have hu : H (level X) ≤ H X := by
    have hn := level_sq X
    have he : level X ≤ X := le_trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _) hn
    exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right he) (fun _ _ _ => by positivity)
  have hx : H X ≤ 1 + Real.log X := by
    simpa [H,harmonic_eq_sum_Icc,one_div] using harmonic_le_one_add_log X
  linarith

private lemma error_bound {X : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (h : 0 < X) (hl : 1 ≤ Real.log X) (ht : 32 / ρ ≤ Real.log X) :
    (X : ℝ) / (Real.log X)^6 * (H (level X))^5 ≤ ρ * X := by
  have hh : 0 < Real.log X := by linarith
  have hH : 0 ≤ H (level X) := by unfold H; positivity
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH (upper_log hl) 5)
    (by positivity : 0 ≤ (X : ℝ) / (Real.log X)^6)).trans ?_
  have he := (div_le_iff₀ hρ).mp ht
  field_simp
  linarith

private lemma wave_eq {R x : ℕ} (h : R < x.minFac) : wave R x = G R := by
  apply sum_congr rfl
  intro d hd
  have hh := mem_Icc.mp hd
  rw [wt,rsum_rough _ hh.1 hh.2]
  · ring
  exact fun a ha hb hc => h.not_ge ((Nat.minFac_le_of_dvd ha hc).trans hb)

private lemma large_primes {A : Finset ℕ} {X : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (h : 0 < X) (hl : 32 ≤ Real.log X) (ht : 32 / ρ ≤ Real.log X)
    (ha : accurate A (level X) (ρ * X) (X / (Real.log X)^6)) :
    ((A.filter (fun x => x.Prime ∧ level X < x)).card:ℝ) * Real.log X ≤ 64*(ρ * X) := by
  let B := A.filter (fun x => x.Prime ∧ level X < x)
  let g := G (level X)
  have h₂ : Real.log X ≤ 32*g := lower_log h
  have h₁ : 1 ≤ g := by linarith
  have hp : 0 < g := by linarith
  have hh : (B.card:ℝ) * g^2 ≤ ρ*X*g + (X / (Real.log X)^6) * (H (level X))^5 := by
    rw [← nsmul_eq_mul,← sum_const]
    have hs : B ⊆ A := filter_subset _ _
    refine le_trans ?_ (energy (by positivity) (by positivity) ha)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _))
    refine le_of_eq (sum_congr rfl fun n hn => ?_)
    obtain ⟨hn₁,hn₂⟩ := (mem_filter.mp hn).2
    rw [wave_eq (show level X < n.minFac by rw [hn₁.minFac_eq]; exact hn₂)]
  have hc : (B.card:ℝ) * g ≤ 2*(ρ*X) := by
    apply le_of_mul_le_mul_right _ hp
    linarith [error_bound hρ h (by linarith) ht,
      mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ ρ*X)]
  change (B.card:ℝ) * Real.log X ≤ _
  linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) B.card)]

private lemma all_primes {A : Finset ℕ} {X : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (h : 0 < X) (hl : 32 ≤ Real.log X) (ht : 32 / ρ ≤ Real.log X)
    (hr : (level X:ℝ) * Real.log X ≤ ρ*X)
    (ha : accurate A (level X) (ρ * X) (X / (Real.log X)^6)) :
    ((A.filter Nat.Prime).card:ℝ) * Real.log X ≤ 65*(ρ*X) := by
  let B := A.filter (fun x => x.Prime ∧ level X < x)
  have hs : A.filter Nat.Prime ⊆ Icc 1 (level X) ∪ B := by
    intro n hn
    obtain ⟨hn,hp⟩ := mem_filter.mp hn
    rcases le_or_gt n (level X) with hle|hlt
    · exact mem_union_left _ (mem_Icc.mpr ⟨hp.pos,hle⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hn,hp,hlt⟩)
  have hu : ((A.filter Nat.Prime).card:ℝ) ≤ level X + (B.card:ℝ) := by
    exact_mod_cast (show (A.filter Nat.Prime).card ≤ level X + B.card by
      simpa using (card_le_card hs).trans (card_union_le _ _))
  refine (mul_le_mul_of_nonneg_right hu (show 0 ≤ Real.log X by linarith)).trans ?_
  rw [add_mul]
  refine (add_le_add hr (large_primes hρ h hl ht ha)).trans_eq ?_
  ring

private lemma small_level {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ X : ℕ in atTop, (level X:ℝ) * Real.log X ≤ ρ * X := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).bound hρ
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with X hX
  simp only [Real.norm_eq_abs,← Real.sqrt_eq_rpow,abs_of_nonneg (Real.sqrt_nonneg _)] at hX
  have hr : (level X:ℝ) ≤ Real.sqrt X := by
    exact (Real.le_sqrt_of_sq_le (by exact_mod_cast level_sq X))
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hX)
    (Nat.cast_nonneg (level X))).trans ?_
  refine (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ ρ * Real.sqrt X)).trans_eq ?_
  rw [mul_left_comm,Real.mul_self_sqrt (Nat.cast_nonneg _)]

private lemma pi_lower :
    ∀ᶠ X : ℕ in atTop, (X:ℝ) * Real.log 2 ≤ 2 * (π X:ℝ) * Real.log X := by
  have ht : Tendsto (fun X : ℕ => (X:ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num))
      tendsto_natCast_atTop_atTop
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1 from zero_lt_one)).bound
    (show 0 < Real.log 2 / 4 by positivity)
  filter_upwards [ht.eventually h,eventually_gt_atTop 1] with X hX hx
  have hx' : (1:ℝ) < X := by exact_mod_cast hx
  simp only [Real.rpow_one,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (X:ℝ)+1)] at hX
  have hl := (div_le_iff₀ (Real.log_pos hx')).mp (Chebyshev.pi_ge X)
  linarith [mul_lt_mul_of_pos_right hx' hp,le_abs_self (Real.log ((X:ℝ)+1))]

private theorem result : OMA.R_oeis_a235923_R1_H2_R1.H2 := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨130 / Real.log 2,by positivity,?_⟩
  intro ρ hρ
  have ht : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [small_level hρ, pi_lower, ht.eventually (eventually_ge_atTop 32),
    ht.eventually (eventually_ge_atTop (32/ρ)), eventually_gt_atTop 0] with X hr hπ hl hL hX
  intro A _ ha
  have hc : accurate A (level X) (ρ * X) (X / (Real.log X)^6) := by
    intro q hq hs hq'
    have hu : q^4 ≤ X := by
      refine (Nat.pow_le_pow_left hq' 4).trans ?_
      rw [← pow_mul]
      exact lower X
    rw [div_right_comm]
    exact ha q hq hs hu
  have hh := all_primes hρ hX hl hL hr hc
  have hlog : 0 < Real.log X := by linarith
  apply le_of_mul_le_mul_right _ hlog
  refine hh.trans ?_
  apply le_of_mul_le_mul_right _ hp
  have hb := mul_le_mul_of_nonneg_left hπ (show 0 ≤ 65*ρ by positivity)
  field_simp
  linarith

end UniformPrimeSieve
end

theorem OMA.solution : OMA.R_oeis_a235923_R1_H2_R1.H2 := by
  exact UniformPrimeSieve.result
