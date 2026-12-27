import OMAReductions.R_OeisA115257_conjecture_R1
import Mathlib

-- Reduction OeisA115257.conjecture.R1.H1.R2 of step OeisA115257.conjecture.R1.H1
-- Credit: @dchaplinsky

namespace OMA.R_OeisA115257_conjecture_R1_H1_R2

open Polynomial OeisA115257 Finset
open scoped Classical

-- Source: https://oeis.org/A115257 (Zhi-Wei Sun)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c7d860b35eff752061681d5ef3b5d869ec42d107/reductions/OeisA115257.conjecture.R1.lean
-- Credit: @LDJAI for the reduction to small rational factors.
-- A finite positive moment formula gives simple roots, a narrow annulus
-- and a real-root obstruction. For each degree only finitely many indices
-- survive. Each remaining test concerns subsets of distinct roots with
-- even integral reciprocal sum and product.

open scoped ComplexConjugate

open scoped ComplexConjugate in
private lemma moment_node (z : ℂ) (hz : ‖z‖ = 1) :
    ((‖z+1‖^2 : ℝ) : ℂ) = (z+1)^2/z := by
  have hn : z ≠ 0 := by intro e; simp [e] at hz
  have prod : z * conj z = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
    norm_num
  rw [Complex.sq_norm, ← Complex.mul_conj, map_add, map_one, eq_div_iff hn,
    mul_assoc, add_mul (conj z) 1 z, one_mul, mul_comm (conj z) z, prod]
  ring

-- In the binomial expansion only the middle term survives averaging.
private lemma moment_sum {N : ℕ} (hN : 0 < N) (z : ℂ) (hz : IsPrimitiveRoot z N)
    (k : ℕ) (hk : k < N) :
    ∑ i ∈ range N, (‖z^i+1‖^2)^k = (N:ℝ) * (k.centralBinom:ℝ) := by
  have nz := hz.ne_zero hN.ne'
  have unfold_sum (i : ℕ) :
      (((‖z^i+1‖^2)^k : ℝ) : ℂ) =
        ∑ j ∈ range (2*k+1), ((2*k).choose j:ℂ) * (z^j/z^k)^i := by
    have unit : ‖z^i‖ = 1 := by rw [norm_pow,hz.norm'_eq_one hN.ne',one_pow]
    rw [Complex.ofReal_pow, moment_node _ unit, div_pow, ← pow_mul, add_pow, Finset.sum_div]
    apply sum_congr rfl
    intro j _
    rw [one_pow,mul_one,← pow_mul,← pow_mul,div_pow,← pow_mul,← pow_mul,
      Nat.mul_comm i j,Nat.mul_comm i k]
    ring
  have off (j : ℕ) (hj : j ∈ range (2*k+1)) (ne : j ≠ k) :
      ∑ i ∈ range N, (z^j/z^k)^i = 0 := by
    have cut := mem_range.mp hj
    have diff : z^j/z^k ≠ 1 := by
      intro eq
      have e := (div_eq_one_iff_eq (pow_ne_zero k nz)).mp eq
      rcases lt_or_ge j k with lt|le
      · exact ne (hz.pow_inj (lt.trans hk) hk e)
      · have d : z^(j-k) = z^0 := by
          rw [pow_sub₀ z nz le,e,mul_inv_cancel₀ (pow_ne_zero k nz),pow_zero]
        have := hz.pow_inj (by omega : j-k < N) hN d
        omega
    rw [geom_sum_eq diff,div_pow,← pow_mul,← pow_mul,Nat.mul_comm j N,Nat.mul_comm k N,
      pow_mul,pow_mul,hz.pow_eq_one,one_pow,one_pow,div_one,sub_self,zero_div]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_natCast]
  simp_rw [unfold_sum]
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [sum_eq_single_of_mem k (mem_range.mpr (by omega))]
  · simp [Nat.centralBinom,div_self (pow_ne_zero k nz),mul_comm]
  · intro j hj ne
    rw [off j hj ne,mul_zero]

theorem moments_bounded (n : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (t w u : I → ℝ),
      (∀ i, 0 ≤ t i ∧ 0 ≤ w i ∧ 0 ≤ u i ∧ t i ≤ 4) ∧
      (∀ k ≤ n, ∑ i, w i * t i ^ k = (k.centralBinom:ℝ)) ∧
      (∀ k ≤ n, ∑ i, u i * t i ^ k = (k.centralBinom:ℝ)/((k:ℝ)+1)) := by
  let N := n+2
  have hN : 0 < N := by omega
  have pos : 0 < (N:ℝ) := by exact_mod_cast hN
  let z := Complex.exp (2 * Real.pi * Complex.I / N)
  have hz : IsPrimitiveRoot z N := Complex.isPrimitiveRoot_exp N hN.ne'
  let t (i : Fin N) := ‖z^i.val+1‖^2
  let w (_ : Fin N) := 1/(N:ℝ)
  let u (i : Fin N) := w i * (4-t i)/2
  have central (k : ℕ) (hk : k < N) : ∑ i, w i * t i ^ k = (k.centralBinom:ℝ) := by
    have sum : ∑ i : Fin N, t i ^ k = (N:ℝ)*(k.centralBinom:ℝ) := by
      simpa only [t,← Fin.sum_univ_eq_sum_range] using moment_sum hN z hz k hk
    unfold w
    rw [← mul_sum,sum]
    field_simp
  refine ⟨Fin N,inferInstance,t,w,u,?_,fun k hk => central k (by omega),?_⟩
  · intro i
    have bound : ‖z^i.val+1‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_pow,hz.norm'_eq_one hN.ne',one_pow,norm_one]
      norm_num
    have le : t i ≤ 4 := by
      unfold t
      nlinarith [norm_nonneg (z^i.val+1)]
    have hw : 0 ≤ w i := by unfold w; positivity
    exact ⟨sq_nonneg _,hw,div_nonneg (mul_nonneg hw (sub_nonneg.mpr le)) (by norm_num),le⟩
  · intro k hk
    calc
      _ = 2 * (∑ i, w i * t i ^ k) - (∑ i, w i * t i ^ (k+1))/2 := by
        rw [mul_sum,Finset.sum_div,← sum_sub_distrib]
        apply sum_congr rfl
        intro i _
        unfold u
        rw [pow_succ]
        ring
      _ = _ := by
        rw [central k (by omega),central (k+1) (by omega),eq_div_iff (by positivity)]
        have rec' : ((k:ℝ)+1) * ((k+1).centralBinom:ℝ) =
            2 * (2*(k:ℝ)+1) * (k.centralBinom:ℝ) := by
          exact_mod_cast Nat.succ_mul_centralBinom_succ k
        linarith only [rec']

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

theorem supported (n : ℕ) (q : Bool) :
    ∃ (I : Type) (_ : Fintype I) (w t : I → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ t i) ∧ (∀ i, t i ≤ 16) ∧ (∑ i, w i = 1) ∧
      (∀ z : ℂ,
        ((if q then polyQ n else polyP n).map (algebraMap ℚ ℂ)).eval z =
          ∑ j ∈ range (n+1), (↑(∑ i, w i * t i^j) : ℂ) * z^j) ∧
      16^n ≤ 4*((n:ℝ)+1)^2 * (∑ i, w i * t i^(n+1)) := by
  obtain ⟨I,fi,t,w,u,pos,central,catalan⟩ := moments_bounded (n+1)
  let v : I → ℝ := if q then u else w
  let W (p : I × I) := w p.1 * v p.2
  let T (p : I × I) := t p.1 * t p.2
  have product (j : ℕ) (hj : j ≤ n+1) :
      ∑ p, W p * T p^j = (j.centralBinom:ℝ) *
        (if q then (j.centralBinom:ℝ)/((j:ℝ)+1) else (j.centralBinom:ℝ)) := by
    calc
      _ = (∑ i, w i * t i^j) * (∑ i, v i * t i^j) := by
        rw [Fintype.sum_prod_type, sum_mul]
        apply sum_congr rfl
        intro a _
        rw [mul_sum]
        apply sum_congr rfl
        intro b _
        dsimp only [W,T]
        rw [mul_pow]
        ring
      _ = _ := by
        rw [central j hj]
        cases q
        · exact congrArg _ (central j hj)
        · exact congrArg _ (catalan j hj)
  refine ⟨I × I,inferInstance,W,T,?_,?_,?_,?_,?_,?_⟩
  · intro p
    have hv : 0 ≤ v p.2 := by
      unfold v
      split
      · exact (pos _).2.2.1
      · exact (pos _).2.1
    exact mul_nonneg (pos _).2.1 hv
  · exact fun p => mul_nonneg (pos _).1 (pos _).1
  · intro p
    have bound := mul_le_mul (pos p.1).2.2.2 (pos p.2).2.2.2 (pos p.2).1 (by norm_num)
    exact bound.trans (by norm_num)
  · simpa [Nat.centralBinom] using product 0 (Nat.zero_le _)
  · intro z
    let c (j : ℕ) : ℚ := if q then (j.centralBinom:ℚ)^2/((j:ℚ)+1) else (j.centralBinom:ℚ)^2
    have p : (if q then polyQ n else polyP n) =
        ∑ j ∈ range (n+1), C (c j) * X^j := by cases q <;> rfl
    rw [p,eval_map_algebraMap,_root_.map_sum]
    apply sum_congr rfl
    intro j hj
    rw [_root_.map_mul,aeval_C,_root_.map_pow,aeval_X,
      product j (mem_range.mp hj).le]
    congr 1
    cases q <;> simp [c] <;> ring
  · rw [product (n+1) le_rfl]
    let m := (n+1).centralBinom
    have low : (m:ℝ)^2 / ((n:ℝ)+2) ≤ (m:ℝ) *
        (if q then (m:ℝ)/((↑(n+1:ℕ):ℝ)+1) else (m:ℝ)) := by
      split
      · rw [Nat.cast_succ,← mul_div_assoc,pow_two,add_assoc,one_add_one_eq_two]
      · rw [pow_two]
        exact div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    calc
      _ ≤ ((n:ℝ)+1) * (m:ℝ)^2 := by
        have h : 4*(16:ℝ)^n ≤ ((n:ℝ)+1) * (m:ℝ)^2 := moment_next n
        linarith only [h, show 0 < (16:ℝ)^n by positivity]
      _ ≤ 4*((n:ℝ)+1)^2 * ((m:ℝ)^2 / ((n:ℝ)+2)) := by
        rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_right_comm ((n:ℝ)+1)]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      _ ≤ _ := mul_le_mul_of_nonneg_left low (by positivity)

theorem family_moment (n : ℕ) (q : Bool) :
    ∃ (I : Type) (_ : Fintype I) (w t : I → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ t i) ∧ (∑ i, w i = 1) ∧ ∀ z : ℂ,
        ((if q then polyQ n else polyP n).map (algebraMap ℚ ℂ)).eval z =
          ∑ j ∈ range (n+1), (↑(∑ i, w i * t i^j) : ℂ) * z^j := by
  obtain ⟨I,fi,w,t,hw,ht,_,mass,e,_⟩ := supported n q
  exact ⟨I,fi,w,t,hw,ht,mass,e⟩

theorem no_repeat_iff (p : ℚ[X]) (h : ∀ z : ℂ,
    (p.map (algebraMap ℚ ℂ)).eval z = 0 →
    (derivative (p.map (algebraMap ℚ ℂ))).eval z ≠ 0) : Squarefree p := by
  apply Polynomial.Separable.squarefree
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ p (derivative p)).mpr
  intro z
  rw [← eval_map_algebraMap, ← eval_map_algebraMap, ← derivative_map]
  exact or_iff_not_imp_left.mpr fun ne => h z (not_not.mp ne)

private lemma rel_deriv {I : Type} [Fintype I] (w t : I → ℝ) (z : ℂ)
    (d : ∀ i, 1-(t i:ℂ)*z ≠ 0) : HasDerivAt (fun resArg : ℂ => (∑ i, (↑(w i) : ℂ) / (1-(t i:ℂ)*resArg))) ((∑ i, ((↑(w i) : ℂ) * (t i:ℂ)) / (1-(t i:ℂ)*z)^2)) z := by
  apply HasDerivAt.fun_sum
  intro i _
  have den := (hasDerivAt_const_mul (x := z) (t i:ℂ)).const_sub (1:ℂ)
  simpa only [zero_mul, mul_neg, sub_neg_eq_add, zero_add] using
    (hasDerivAt_const z (w i:ℂ)).fun_div den (d i)

private lemma rel_geom {I : Type} [Fintype I] (w t : I → ℝ) (y : ℂ) (N : ℕ)
    (d : ∀ i, 1-(t i:ℂ)*y ≠ 0) :
    (∑ j ∈ range N, (↑(∑ i, w i * t i^j) : ℂ)*y^j) =
      (∑ i, (↑(w i) : ℂ) / (1-(t i:ℂ)*y)) - y^N * (∑ i, (↑(w i * t i ^ N) : ℂ) / (1-(t i:ℂ)*y)) := by
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, sum_mul]
  rw [sum_comm, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro i _
  simp only [mul_assoc, ← mul_pow, ← mul_sum]
  rw [geom_sum_eq (sub_ne_zero.mp (d i)).symm,
    ← neg_div_neg_eq (((t i:ℂ)*y)^N - 1) ((t i:ℂ)*y - 1), neg_sub, neg_sub, mul_pow]
  ring

open scoped Topology in
theorem rel {I : Type} [Fintype I] (w t : I → ℝ) (z : ℂ) (k : ℕ)
    (d : ∀ i, 1-(t i:ℂ)*z ≠ 0) (p : ℂ[X])
    (h : ∀ y : ℂ, p.eval y = ∑ j ∈ range (k+2), (↑(∑ i, w i * t i^j) : ℂ)*y^j)
    (root : p.eval z = 0) (dr : (derivative p).eval z = 0) :
    (∑ i, (↑(w i) : ℂ) / (1-(t i:ℂ)*z)) = z^(k+2)*(∑ i, (↑(w i * t i ^ (k+2)) : ℂ) / (1-(t i:ℂ)*z)) ∧
    (∑ i, ((↑(w i) : ℂ) * (t i:ℂ)) / (1-(t i:ℂ)*z)^2) = ↑(k+2 : ℕ)*z^(k+1)*(∑ i, (↑(w i * t i ^ (k+2)) : ℂ) / (1-(t i:ℂ)*z)) +
      z^(k+2)*(∑ i, ((↑(w i * t i ^ (k+2)) : ℂ) * (t i:ℂ)) / (1-(t i:ℂ)*z)^2) := by
  constructor
  · rw [h, rel_geom w t z _ d] at root
    exact sub_eq_zero.mp root
  · have near : ∀ᶠ y in 𝓝 z, ∀ i, 1 - (t i:ℂ)*y ≠ 0 := by
      refine Filter.eventually_all.mpr fun i => ?_
      have hc : ContinuousAt (fun y : ℂ => 1 - (t i:ℂ)*y) z := by fun_prop
      exact hc.eventually_ne (d i)
    have hd := (rel_deriv w t z d).sub
      ((hasDerivAt_pow (k+2) z).mul (rel_deriv ((fun i => w i * t i ^ (k+2))) t z d))
    have hz := hd.congr_of_eventuallyEq (f₁ := fun y => p.eval y)
      (near.mono fun y hy => (h y).trans (rel_geom w t y _ hy))
    have eq := hz.unique (p.hasDerivAt z)
    rw [dr] at eq
    exact sub_eq_zero.mp eq

theorem neg_no_double {I : Type} [Fintype I] (w t : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 ≤ t i) (mass : ∑ i, w i = 1)
    (x : ℝ) (neg : x < 0) (k : ℕ)
    (h : (∑ i, (↑(w i) : ℂ) / (1-(t i:ℂ)*x)) = (x:ℂ)^(k+2)*(∑ i, (↑(w i * t i ^ (k+2)) : ℂ) / (1-(t i:ℂ)*x)))
    (e : (∑ i, ((↑(w i) : ℂ) * (t i:ℂ)) / (1-(t i:ℂ)*x)^2) = ↑(k+2 : ℕ)*(x:ℂ)^(k+1)*(∑ i, (↑(w i * t i ^ (k+2)) : ℂ) / (1-(t i:ℂ)*x)) +
      (x:ℂ)^(k+2)*(∑ i, ((↑(w i * t i ^ (k+2)) : ℂ) * (t i:ℂ)) / (1-(t i:ℂ)*x)^2)) : False := by
  let v := (fun i => w i * t i ^ (k+2))
  let B (u : I → ℝ) := ∑ i, u i / (1-t i*x)
  let DB (u : I → ℝ) := ∑ i, u i * t i / (1-t i*x)^2
  have realA (u : I → ℝ) : (∑ i, (↑(u i) : ℂ) / (1-(t i:ℂ)*x)) = (B u : ℂ) := by simp [B]
  have realD (u : I → ℝ) : (∑ i, ((↑(u i) : ℂ) * (t i:ℂ)) / (1-(t i:ℂ)*x)^2) = (DB u : ℂ) := by simp [DB]
  rw [realA, realA] at h
  rw [realD, realA, realD] at e
  have val : B w = x^(k+2) * B v := by exact_mod_cast h
  have der : DB w = ((k+2 : ℕ) : ℝ) * x^(k+1) * B v + x^(k+2) * DB v := by
    exact_mod_cast e
  have den (i : I) : 0 < 1-t i*x := by
    have := mul_nonpos_of_nonneg_of_nonpos (ht i) neg.le
    linarith
  have hv (i : I) : 0 ≤ v i := mul_nonneg (hw i) (pow_nonneg (ht i) _)
  have pos : 0 < B w := by
    obtain ⟨i, hi⟩ : ∃ i, 0 < w i := by
      by_contra! hn
      have := Finset.sum_nonpos (s := univ) (fun j _ => hn j)
      linarith
    exact Finset.sum_pos' (fun j _ => div_nonneg (hw j) (den j).le)
      ⟨i, mem_univ i, div_pos hi (den i)⟩
  have nonneg : 0 ≤ B v := Finset.sum_nonneg fun i _ => div_nonneg (hv i) (den i).le
  have sign : 0 ≤ x^(k+2) := by
    by_contra! hn
    exact pos.not_ge (val.le.trans (mul_nonpos_of_nonpos_of_nonneg hn.le nonneg))
  have lhs : x*DB w ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg neg.le
    exact Finset.sum_nonneg fun i _ => div_nonneg (mul_nonneg (hw i) (ht i)) (sq_nonneg _)
  have rhs : 0 ≤ B v + x * DB v := by
    unfold B DB
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro i _
    have d := den i
    rw [show v i / (1-t i*x) + x * (v i*t i / (1-t i*x)^2) =
      v i / (1-t i*x)^2 by field_simp; ring]
    exact div_nonneg (hv i) (sq_nonneg _)
  have eq : x*DB w = ((k:ℝ)+1)*B w + x^(k+2)*(B v+x*DB v) := by
    rw [der, val, pow_succ x (k+1)]
    push_cast
    ring
  rw [eq] at lhs
  exact (add_pos_of_pos_of_nonneg (mul_pos (by positivity) pos)
    (mul_nonneg sign rhs)).not_ge lhs

theorem A_ne {I : Type} [Fintype I] (w t : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1) (z : ℂ) (nz : z.im ≠ 0) :
    (∑ i, (↑(w i) : ℂ) / (1-(t i:ℂ)*z)) ≠ 0 := by
  have den (i : I) : 0 < Complex.normSq (1-(t i:ℂ)*z) := by
    apply Complex.normSq_pos.mpr
    intro he
    have hi := congrArg Complex.im he
    simp [nz] at hi
    simp [hi] at he
  have ex : ∃ i, 0 < w i := by
    by_contra! h
    have hz : ∑ i, w i = 0 := sum_eq_zero fun i _ => le_antisymm (h i) (hw i)
    linarith
  have pos : 0 < ∑ i, w i / Complex.normSq (1-(t i:ℂ)*z) := by
    obtain ⟨i, hi⟩ := ex
    exact sum_pos' (fun j _ => div_nonneg (hw j) (den j).le)
      ⟨i, mem_univ i, div_pos hi (den i)⟩
  have eq : (z * (∑ i, (↑(w i) : ℂ) / (1-(t i:ℂ)*z))).im = z.im * ∑ i, w i / Complex.normSq (1-(t i:ℂ)*z) := by
    rw [mul_sum, Complex.im_sum, mul_sum]
    refine sum_congr rfl ?_
    intro i _
    rw [← mul_div_assoc, Complex.div_im]
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  intro h
  rw [h, mul_zero, Complex.zero_im] at eq
  exact mul_ne_zero nz pos.ne' eq.symm

theorem no_pos {I : Type} [Fintype I] (w t : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 ≤ t i) (mass : ∑ i, w i = 1)
    (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    (∑ j ∈ range (k+2), (↑(∑ i, w i * t i^j) : ℂ) * (x:ℂ)^j) ≠ 0 := by
  have pos : 0 < ∑ j ∈ range (k+2), (∑ i, w i * t i^j) * x^j := by
    refine sum_pos' ?_ ⟨0, by simp, ?_⟩
    · intro j _
      exact mul_nonneg (sum_nonneg fun i _ => mul_nonneg (hw i) (pow_nonneg (ht i) j))
        (pow_nonneg hx j)
    · simp [mass]
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow] using
    Complex.ofReal_ne_zero.mpr pos.ne'

theorem pair_det {I : Type} [Fintype I] (r s u v : I → ℂ) :
    2*((∑ i, r i*u i)*(∑ j, s j*v j) - (∑ i, s i*u i)*(∑ j, r j*v j)) =
      ∑ i, ∑ j, (r i*s j-r j*s i)*(u i*v j-u j*v i) := by
  let f (i j : I) := r i*u i*(s j*v j) - s i*u i*(r j*v j)
  have e : (∑ i, ∑ j, f i j) =
      (∑ i, r i*u i)*(∑ j, s j*v j) - (∑ i, s i*u i)*(∑ j, r j*v j) := by
    simp only [f, sum_sub_distrib, ← mul_sum, ← sum_mul]
  have rev : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := sum_comm
  rw [← e,two_mul]
  conv_lhs => rhs; rw [← rev]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  dsimp [f]
  ring

theorem atoms (a b z : ℂ) (ha : 1-a*z ≠ 0) (_hb : 1-b*z ≠ 0) :
    a/(1-a*z)^2 * (1/(1-b*z)) - b/(1-b*z)^2 * (1/(1-a*z)) =
      (a-b)/((1-a*z)*(1-b*z))^2 := by
  field_simp
  ring

theorem reflected (a b : ℝ) (z : ℂ) (ha : 1-(a:ℂ)*z ≠ 0) (hb : 1-(b:ℂ)*z ≠ 0) :
    1/(1-(a:ℂ)*z) * conj (1/(1-(b:ℂ)*z)) - 1/(1-(b:ℂ)*z) * conj (1/(1-(a:ℂ)*z)) =
      ((a:ℂ)-b)*(z-conj z) / (↑(‖(1-(a:ℂ)*z)*(1-(b:ℂ)*z)‖^2) : ℂ) := by
  let x := 1-(a:ℂ)*z
  let y := 1-(b:ℂ)*z
  have hc : conj x ≠ 0 := (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr ha
  have hd : conj y ≠ 0 := (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hb
  have av : y * conj x - x * conj y = ((a:ℂ)-b)*(z-conj z) := by
    simp only [x,y,map_sub,map_one,map_mul,Complex.conj_ofReal]
    ring
  rw [Complex.sq_norm,← Complex.mul_conj,← av,map_div₀,map_div₀,map_one,map_mul]
  change 1/x * (1/conj y) - 1/y * (1/conj x) = (y*conj x - x*conj y) / (x*y*(conj x*conj y))
  have hx : x ≠ 0 := ha
  have hy : y ≠ 0 := hb
  field_simp

/-- A direct two-by-two determinant estimate for two weighted Cauchy sums.
    It is the needed derivative inequality without any complex-analytic
    mapping theorem. -/
theorem cauchy_bound {I : Type} [Fintype I] (w t : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 ≤ t i) (N : ℕ) (z : ℂ)
    (nz : ∀ i, 1-(t i:ℂ)*z ≠ 0) :
    ‖z-conj z‖ * ‖(∑ i, ((↑(w i) : ℂ) * (t i:ℂ)) / (1-(t i:ℂ)*z)^2) * (∑ i, (↑(w i * t i ^ N) : ℂ) / (1-(t i:ℂ)*z)) - (∑ i, ((↑(w i * t i ^ N) : ℂ) * (t i:ℂ)) / (1-(t i:ℂ)*z)^2) * (∑ i, (↑(w i) : ℂ) / (1-(t i:ℂ)*z))‖ ≤
      ‖(∑ i, (↑(w i) : ℂ) / (1-(t i:ℂ)*z)) * conj ((∑ i, (↑(w i * t i ^ N) : ℂ) / (1-(t i:ℂ)*z))) - (∑ i, (↑(w i * t i ^ N) : ℂ) / (1-(t i:ℂ)*z)) * conj ((∑ i, (↑(w i) : ℂ) / (1-(t i:ℂ)*z)))‖ := by
  let v := (fun i => w i * t i ^ N)
  let U (i : I) := 1/(1-(t i:ℂ)*z)
  let V (i : I) := (t i:ℂ)/(1-(t i:ℂ)*z)^2
  let D (i j : I) := (1-(t i:ℂ)*z)*(1-(t j:ℂ)*z)
  let c (i j : I) := (v i*w j - v j*w i)*(t i-t j)
  let b (i j : I) := c i j / ‖D i j‖^2
  have pos (i j : I) : 0 ≤ c i j := by
    have e : c i j = (w i*w j)*((t i^N-t j^N)*(t i-t j)) := by
      dsimp [c,v]
      ring
    rw [e]
    apply mul_nonneg (mul_nonneg (hw i) (hw j))
    rcases le_total (t i) (t j) with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (pow_le_pow_left₀ (ht i) h _)) (sub_nonpos.mpr h)
    · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (ht j) h _)) (sub_nonneg.mpr h)
  have f (r : I → ℝ) : ∑ i, (r i:ℂ)*U i = (∑ i, (↑(r i) : ℂ) / (1-(t i:ℂ)*z)) := by
    simp only [U,mul_one_div]
  have g (r : I → ℝ) : ∑ i, (r i:ℂ)*V i = (∑ i, ((↑(r i) : ℂ) * (t i:ℂ)) / (1-(t i:ℂ)*z)^2) := by
    simp only [V,← mul_div_assoc]
  have cf (r : I → ℝ) : ∑ i, (r i:ℂ)*conj (U i) = conj ((∑ i, (↑(r i) : ℂ) / (1-(t i:ℂ)*z))) := by
    rw [← f]
    simp only [map_sum,map_mul,Complex.conj_ofReal]
  have lhs : 2*((∑ i, ((↑(v i) : ℂ) * (t i:ℂ)) / (1-(t i:ℂ)*z)^2) * (∑ i, (↑(w i) : ℂ) / (1-(t i:ℂ)*z)) - (∑ i, ((↑(w i) : ℂ) * (t i:ℂ)) / (1-(t i:ℂ)*z)^2) * (∑ i, (↑(v i) : ℂ) / (1-(t i:ℂ)*z))) =
      ∑ i, ∑ j, (c i j:ℂ) / D i j ^ 2 := by
    rw [← g, ← g, ← f, ← f, pair_det]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    dsimp only [V,U,D,c]
    rw [atoms _ _ z (nz i) (nz j),← mul_div_assoc]
    push_cast
    rfl
  have rhs : 2*((∑ i, (↑(v i) : ℂ) / (1-(t i:ℂ)*z)) * conj ((∑ i, (↑(w i) : ℂ) / (1-(t i:ℂ)*z))) - (∑ i, (↑(w i) : ℂ) / (1-(t i:ℂ)*z)) * conj ((∑ i, (↑(v i) : ℂ) / (1-(t i:ℂ)*z)))) =
      (z-conj z) * (↑(∑ i, ∑ j, b i j) : ℂ) := by
    rw [← cf, ← cf, ← f, ← f, pair_det]
    simp only [Complex.ofReal_sum,mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    dsimp only [U,b,D,c]
    rw [reflected _ _ z (nz i) (nz j)]
    push_cast
    ring
  have lh : ‖2*((∑ i, ((↑(v i) : ℂ) * (t i:ℂ)) / (1-(t i:ℂ)*z)^2) * (∑ i, (↑(w i) : ℂ) / (1-(t i:ℂ)*z)) - (∑ i, ((↑(w i) : ℂ) * (t i:ℂ)) / (1-(t i:ℂ)*z)^2) * (∑ i, (↑(v i) : ℂ) / (1-(t i:ℂ)*z)))‖ ≤
      ∑ i, ∑ j, b i j := by
    rw [lhs]
    refine le_trans (norm_sum_le _ _) (sum_le_sum fun i _ => ?_)
    refine le_trans (norm_sum_le _ _) (sum_le_sum fun j _ => ?_)
    rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pos i j)]
  have total : 0 ≤ ∑ i, ∑ j, b i j := (norm_nonneg _).trans lh
  have rh := congrArg norm rhs
  rw [norm_mul,Complex.norm_ofNat,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg total] at rh
  rw [norm_mul,Complex.norm_ofNat] at lh
  have res := (mul_le_mul_of_nonneg_left lh (norm_nonneg (z-conj z))).trans_eq rh.symm
  rw [norm_sub_rev ((∑ i, ((↑(w i) : ℂ) * (t i:ℂ)) / (1-(t i:ℂ)*z)^2) * _),norm_sub_rev ((∑ i, (↑(w i) : ℂ) / (1-(t i:ℂ)*z)) * _)]
  rw [mul_left_comm] at res
  exact le_of_mul_le_mul_left res (by norm_num)

theorem conj_power (z : ℂ) (hz : z.im ≠ 0) (k : ℕ) :
    ‖z^(k+2) - conj z^(k+2)‖ <
      ↑(k+2 : ℕ) * ‖z‖^(k+1) * ‖z-conj z‖ := by
  have hn : z ≠ conj z := by
    intro e
    have := congrArg Complex.im e
    rw [Complex.conj_im] at this
    exact hz (by linarith)
  have hn' : 0 < ‖z-conj z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have zp : 0 < ‖z‖ := norm_pos_iff.mpr (by rintro rfl; exact hz rfl)
  induction k with
  | zero =>
    have strict : |z.re| < ‖z‖ := by
      have h := Complex.sq_norm z
      rw [Complex.normSq_apply] at h
      nlinarith [sq_abs z.re, sq_pos_of_ne_zero hz, abs_nonneg z.re]
    have small : ‖z+conj z‖ < 2 * ‖z‖ := by
      have e : z + conj z = ((2*z.re : ℝ):ℂ) := by
        apply Complex.ext <;> simp; ring
      rw [e,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact mul_lt_mul_of_pos_left strict (by norm_num)
    simpa [sq_sub_sq, norm_mul] using mul_lt_mul_of_pos_right small hn'
  | succ k ih =>
    rw [show (k+1)+2=k+2+1 by omega, show (k+1)+1=k+2 by omega]
    have split : z^(k+2+1) - conj z^(k+2+1) =
        z * (z^(k+2)-conj z^(k+2)) + conj z^(k+2)*(z-conj z) := by
      rw [pow_succ z, pow_succ (conj z)]
      ring
    rw [split]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_conj]
    calc
      _ < ‖z‖ * (↑(k+2 : ℕ) * ‖z‖^(k+1) * ‖z-conj z‖) + ‖z‖^(k+2)*‖z-conj z‖ :=
        add_lt_add_left (mul_lt_mul_of_pos_left ih zp) _
      _ = _ := by push_cast; ring

theorem no_double_nonreal (z a b da db : ℂ) (k : ℕ) (hz : z.im ≠ 0) (hb : b ≠ 0)
    (bound : ‖z - conj z‖ * ‖da*b-db*a‖ ≤ ‖a*conj b-b*conj a‖)
    (h : a = z^(k+2)*b)
    (e : da = ↑(k+2 : ℕ)*z^(k+1)*b + z^(k+2)*db) : False := by
  have u : da*b-db*a = ↑(k+2 : ℕ)*z^(k+1)*(b*b) := by rw [h,e]; ring
  have v : a*conj b-b*conj a = (z^(k+2)-conj z^(k+2))*(b*conj b) := by
    rw [h,map_mul,map_pow]
    ring
  rw [u,v,norm_mul,norm_mul,norm_mul,norm_pow,Complex.norm_natCast,norm_mul,norm_mul,
    Complex.norm_conj] at bound
  have flip := mul_lt_mul_of_pos_right (conj_power z hz k)
    (mul_pos (norm_pos_iff.mpr hb) (norm_pos_iff.mpr hb))
  apply flip.not_ge
  exact le_trans (le_of_eq (by ring : _ = ‖z-conj z‖ * (↑(k+2 : ℕ) * ‖z‖^(k+1) * (‖b‖ * ‖b‖)))) bound

/-- Every truncation of the generating function of a finitely supported
    positive measure on the nonnegative real line has only simple zeros. -/
theorem moment_simple {I : Type} [Fintype I] (w t : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 ≤ t i) (mass : ∑ i, w i = 1)
    (k : ℕ) (p : ℂ[X])
    (h : ∀ y : ℂ, p.eval y = ∑ j ∈ range (k+2), (↑(∑ i, w i * t i^j) : ℂ)*y^j)
    (z : ℂ) (root : p.eval z = 0) : (derivative p).eval z ≠ 0 := by
  intro dr
  by_cases real : z.im = 0
  · obtain ⟨x,rfl⟩ : ∃ x : ℝ, z = (x:ℂ) := ⟨z.re, by apply Complex.ext <;> simp [real]⟩
    rcases lt_or_ge x 0 with neg|pos
    · have den (i : I) : 1 - (t i:ℂ)*x ≠ 0 := by
        have eq : 0 < 1 - t i*x :=
          sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos (ht i) neg.le).trans_lt zero_lt_one)
        exact_mod_cast eq.ne'
      obtain ⟨v,e⟩ := rel w t _ k den p h root dr
      exact neg_no_double w t hw ht mass x neg k v e
    · exact no_pos w t hw ht mass x pos k ((h _).symm.trans root)
  · have den (i : I) : 1-(t i:ℂ)*z ≠ 0 := by
      intro he
      have hi := congrArg Complex.im he
      simp [real] at hi
      simp [hi] at he
    obtain ⟨v,e⟩ := rel w t _ k den p h root dr
    have nonzero : (∑ i, (↑(w i * t i ^ (k+2)) : ℂ) / (1-(t i:ℂ)*z)) ≠ 0 := by
      intro eq
      rw [eq,mul_zero] at v
      exact A_ne w t hw mass z real v
    exact no_double_nonreal z _ _ _ _ k real nonzero (cauchy_bound w t hw ht _ z den) v e

theorem sun_squarefree (n : ℕ) (hn : 1 ≤ n) : Squarefree (polyP n) ∧ Squarefree (polyQ n) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  have sq (q : Bool) : Squarefree (if q then polyQ (k+1) else polyP (k+1)) := by
    obtain ⟨I,fi,w,t,hw,ht,mass,h⟩ := family_moment (k+1) q
    exact no_repeat_iff _ (moment_simple w t hw ht mass k _ h)
  exact ⟨sq false,sq true⟩


private theorem sums_roots_data (g : ℚ[X]) (ng : g ≠ 0) (sg : Squarefree g) :
    ∃ S : Finset ℂ, S.val = (g.map (algebraMap ℚ ℂ)).roots ∧
      S.card = g.natDegree ∧ (∀ z ∈ S, (g.map (algebraMap ℚ ℂ)).eval z = 0) ∧
      ∃ q : ℚ, ∏ z ∈ S, z = (q:ℂ) := by
  let f := g.map (algebraMap ℚ ℂ)
  have nf : f ≠ 0 := Polynomial.map_ne_zero ng
  have sep : g.Separable := PerfectField.separable_iff_squarefree.mpr sg
  have sp := IsAlgClosed.splits f
  let S : Finset ℂ := ⟨f.roots, nodup_roots sep.map⟩
  refine ⟨S, rfl, ?_, ?_, g.coeff 0 / ((-1)^g.natDegree * g.leadingCoeff), ?_⟩
  · change f.roots.card = g.natDegree
    rw [← sp.natDegree_eq_card_roots, natDegree_map]
  · intro z hz
    exact (mem_roots nf).mp hz
  · change S.prod id = algebraMap ℚ ℂ (g.coeff 0 / ((-1)^g.natDegree * g.leadingCoeff))
    rw [← Finset.prod_val, map_div₀, map_mul, map_pow, map_neg, map_one,
      ← coeff_map, ← leadingCoeff_map]
    change f.roots.prod = f.coeff 0 / ((-1)^g.natDegree * f.leadingCoeff)
    have hl := leadingCoeff_ne_zero.mpr nf
    apply (eq_div_iff (by simp [hl])).mpr
    rw [sp.coeff_zero_eq_leadingCoeff_mul_prod_roots, natDegree_map, mul_comm]

theorem root_sums (g : ℚ[X]) (ng : g ≠ 0) (sg : Squarefree g) :
    ∃ S : Finset ℂ, S.card = g.natDegree ∧
      (∀ z ∈ S, (g.map (algebraMap ℚ ℂ)).eval z = 0) ∧
      (∃ r : ℚ, ∑ z ∈ S, z = (r:ℂ)) ∧ ∃ q : ℚ, ∏ z ∈ S, z = (q:ℂ) := by
  obtain ⟨S, hs, hc, hr, hp⟩ := sums_roots_data g ng sg
  refine ⟨S, hc, hr, ⟨g.nextCoeff / -g.leadingCoeff, ?_⟩, hp⟩
  let f := g.map (algebraMap ℚ ℂ)
  have nf : f ≠ 0 := Polynomial.map_ne_zero ng
  change S.sum id = algebraMap ℚ ℂ (g.nextCoeff / -g.leadingCoeff)
  rw [← Finset.sum_val, hs, map_div₀, map_neg, ← nextCoeff_map_eq, ← leadingCoeff_map]
  apply (eq_div_iff (neg_ne_zero.mpr (leadingCoeff_ne_zero.mpr nf))).mpr
  rw [(IsAlgClosed.splits f).nextCoeff_eq_neg_sum_roots_mul_leadingCoeff, mul_comm]

theorem inverse_sums (g : ℚ[X]) (ng : g ≠ 0) (sg : Squarefree g)
    (nonzero : ∀ z : ℂ, (g.map (algebraMap ℚ ℂ)).eval z = 0 → z ≠ 0) :
    ∃ S : Finset ℂ, S.card = g.natDegree ∧
      (∀ z ∈ S, (g.map (algebraMap ℚ ℂ)).eval z = 0) ∧
      (∃ r : ℚ, ∑ z ∈ S, z⁻¹ = (r:ℂ)) ∧ ∃ q : ℚ, ∏ z ∈ S, z⁻¹ = (q:ℂ) := by
  obtain ⟨S, hs, hc, hr, q, hp⟩ := sums_roots_data g ng sg
  refine ⟨S, hc, hr, ⟨-(g.derivative.coeff 0 / g.coeff 0), ?_⟩, q⁻¹, ?_⟩
  · let f := g.map (algebraMap ℚ ℂ)
    have h0 : f.eval 0 ≠ 0 := fun h => nonzero 0 h rfl
    change (∑ z ∈ S, z⁻¹) = algebraMap ℚ ℂ (-(g.derivative.coeff 0 / g.coeff 0))
    rw [map_neg, map_div₀, ← coeff_map, ← coeff_map, ← derivative_map,
      coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero,
      (IsAlgClosed.splits f).eval_derivative_div_eval_of_ne_zero h0]
    change (∑ z ∈ S, z⁻¹) = -(f.roots.map (fun z => 1 / (0-z))).sum
    rw [show f.roots = S.val from hs.symm, ← Finset.sum_eq_multiset_sum]
    simp
  · rw [prod_inv_distrib, hp, Rat.cast_inv]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c7d860b35eff752061681d5ef3b5d869ec42d107/reductions/OeisA115257.conjecture.R2.lean
-- Credit: @perturbedmuffin, R2 integral coefficients.
theorem inverse_integral (n : ℕ) (q : Bool) (z : ℂ)
    (h : ((if q then polyQ n else polyP n).map (algebraMap ℚ ℂ)).eval z = 0) :
    z ≠ 0 ∧ IsIntegral ℤ z⁻¹ := by
  let a (k : ℕ) : ℤ := ↑(k.centralBinom * (if q then catalan k else k.centralBinom))
  let p : ℤ[X] := ∑ k ∈ range (n+1), C (a k) * X^k
  have c0 : p.coeff 0 = 1 := by
    unfold p
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp [a]
  have lift : p.map (algebraMap ℤ ℚ) = if q then polyQ n else polyP n := by
    unfold p
    rw [Polynomial.map_sum]
    cases q
    · simp [a, polyP, pow_two]
    · simp only [polyQ, if_true]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]
      suffices (algebraMap ℤ ℚ) (a k) = (k.centralBinom : ℚ)^2 / (k+1 : ℚ) by rw [this]
      apply (eq_div_iff (by positivity : (k+1 : ℚ) ≠ 0)).mpr
      have cat : ((k:ℚ)+1) * (catalan k : ℚ) = k.centralBinom := by
        exact_mod_cast succ_mul_catalan_eq_centralBinom k
      simp [a]
      linear_combination (k.centralBinom:ℚ) * cat
  rw [← lift, Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℤ ℚ ℂ, eval_map] at h
  have nz : z ≠ 0 := by
    intro eq
    rw [eq, eval₂_at_zero, c0, map_one] at h
    exact one_ne_zero h
  have monic : p.reverse.Monic := by
    have low : p.natTrailingDegree = 0 :=
      natTrailingDegree_eq_zero.mpr (Or.inr (by rw [c0]; exact one_ne_zero))
    rw [Monic, reverse_leadingCoeff, trailingCoeff, low, c0]
  let : Invertible z := invertibleOfNonzero nz
  refine ⟨nz, p.reverse, monic, ?_⟩
  rw [← invOf_eq_inv z, eval₂_reverse_eq_zero_iff]
  exact h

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

private theorem integral_of_rat (x : ℂ) (hx : IsIntegral ℤ x) (q : ℚ) (hq : x = (q:ℂ)) :
    ∃ z : ℤ, x = (z:ℂ) := by
  have int : IsIntegral ℤ q := by
    apply (isIntegral_algebraMap_iff (R := ℤ) (algebraMap ℚ ℂ).injective).mp
    rw [hq] at hx
    simpa using hx
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral int
  refine ⟨z,?_⟩
  rw [hq,← hz]
  simp

/-- Each positive-degree rational factor selects a set of distinct roots.
    Both the trace and product of the selected reciprocals are integers. -/
theorem witness_set (n : ℕ) (hn : 1 ≤ n) (q : Bool) (g : ℚ[X]) (ng : g ≠ 0)
    (degree : 0 < g.natDegree) (div : g ∣ (if q then polyQ n else polyP n)) :
    ∃ (S : Finset ℂ) (r m : ℤ), S.card = g.natDegree ∧
      (∀ z ∈ S, ((if q then polyQ n else polyP n).map (algebraMap ℚ ℂ)).eval z = 0) ∧
      (∑ z ∈ S, z⁻¹) = (r:ℂ) ∧ (∏ z ∈ S, z⁻¹) = (m:ℂ) ∧
      r.natAbs < 16*S.card ∧ 0 < m.natAbs ∧ m.natAbs < 16^S.card := by
  let p := if q then polyQ n else polyP n
  have sq : Squarefree p := by
    obtain ⟨a,b⟩ := sun_squarefree n hn
    dsimp [p]
    split <;> assumption
  have lift (z : ℂ) (h : (g.map (algebraMap ℚ ℂ)).eval z = 0) :
      (p.map (algebraMap ℚ ℂ)).eval z = 0 := by
    obtain ⟨f,hf⟩ := div
    dsimp [p]
    rw [hf,Polynomial.map_mul,eval_mul,h,zero_mul]
  have sg := Squarefree.squarefree_of_dvd div sq
  obtain ⟨S,card,rt,⟨a,ha⟩,⟨b,hb⟩⟩ := inverse_sums g ng sg
    (fun z hz => (inverse_integral n q z (lift z hz)).1)
  have ne : S.Nonempty := card_pos.mp (by omega)
  have root (z : ℂ) (hz : z ∈ S) := lift z (rt z hz)
  have ints (z : ℂ) (hz : z ∈ S) := (inverse_integral n q z (root z hz)).2
  obtain ⟨r,trace⟩ := integral_of_rat _ (IsIntegral.sum (fun z : ℂ => z⁻¹) ints) a ha
  obtain ⟨m,det⟩ := integral_of_rat _ (IsIntegral.prod (fun z : ℂ => z⁻¹) ints) b hb
  have small (z : ℂ) (hz : z ∈ S) := inverse_small n q z (root z hz)
  have nz (z : ℂ) (hz : z ∈ S) : z⁻¹ ≠ 0 :=
    inv_ne_zero (inverse_integral n q z (root z hz)).1
  refine ⟨S,r,m,card,root,trace,det,?_,?_,?_⟩
  · have h : ‖(r:ℂ)‖ < 16 * (S.card:ℝ) := calc
      _ = ‖∑ z ∈ S, z⁻¹‖ := by rw [trace]
      _ ≤ ∑ z ∈ S, ‖z⁻¹‖ := norm_sum_le _ _
      _ < ∑ _z ∈ S, (16:ℝ) := sum_lt_sum_of_nonempty ne small
      _ = _ := by simp [mul_comm]
    rw [Complex.norm_intCast] at h
    apply (Nat.cast_lt (α := ℤ)).mp
    rw [Int.natCast_natAbs]
    exact_mod_cast h
  · have h := Finset.prod_ne_zero_iff.mpr nz
    rw [det] at h
    exact Int.natAbs_pos.mpr (by exact_mod_cast h)
  · have h : ‖(m:ℂ)‖ < 16 ^ S.card := calc
      _ = ‖∏ z ∈ S, z⁻¹‖ := by rw [det]
      _ = ∏ z ∈ S, ‖z⁻¹‖ := norm_prod _ _
      _ < ∏ _z ∈ S, (16:ℝ) := by
        obtain ⟨z,hz⟩ := ne
        exact Finset.prod_lt_prod (fun y hy => norm_pos_iff.mpr (nz y hy)) (fun y hy => (small y hy).le)
          ⟨z,hz,small z hz⟩
      _ = _ := prod_const _
    rw [Complex.norm_intCast] at h
    apply (Nat.cast_lt (α := ℤ)).mp
    rw [Int.natCast_natAbs]
    exact_mod_cast h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c7d860b35eff752061681d5ef3b5d869ec42d107/reductions/OeisA115257.conjecture.R2.lean
-- Credit: @perturbedmuffin, R2 integral coefficients.
private lemma inverse_power_half (n : ℕ) (q : Bool) (z : ℂ)
    (h : ((if q then polyQ n else polyP n).map (algebraMap ℚ ℂ)).eval z = 0) :
    IsIntegral ℤ ((z⁻¹)^n / 2) := by
  obtain ⟨nz, integral⟩ := inverse_integral n q z h
  let a (k : ℕ) := k.centralBinom * (if q then catalan k else k.centralBinom)
  have expand : (∑ k ∈ range (n+1), (a k : ℂ) * z^k) = 0 := by
    cases q
    · simpa [polyP, Polynomial.map_sum, eval_finsetSum, a, pow_two] using h
    · have lift (k : ℕ) : (a k : ℂ) = (k.centralBinom : ℂ)^2 / (k+1 : ℂ) := by
        have cat : ((k:ℂ)+1) * (catalan k : ℂ) = k.centralBinom := by
          exact_mod_cast succ_mul_catalan_eq_centralBinom k
        have den : (k:ℂ)+1 ≠ 0 := by exact_mod_cast (show k+1 ≠ 0 by omega)
        apply (eq_div_iff den).mpr
        simp [a]
        linear_combination (k.centralBinom:ℂ) * cat
      simp only [lift]
      simpa [polyQ, Polynomial.map_sum, eval_finsetSum] using h
  have constant : a 0 = 1 := by simp [a]
  rw [Finset.sum_range_succ', constant, Nat.cast_one, pow_zero, one_mul] at expand
  have sum := eq_neg_of_add_eq_zero_left expand
  have all : IsIntegral ℤ
      ((∑ k ∈ range n, (a (k+1):ℂ)*z^(k+1)) * ((z⁻¹)^n/2)) := by
    rw [Finset.sum_mul]
    apply IsIntegral.sum
    intro k hk
    have le : k+1 ≤ n := mem_range.mp hk
    obtain ⟨b, hb⟩ : 2 ∣ a (k+1) :=
      dvd_mul_of_dvd_left (Nat.two_dvd_centralBinom_succ k) _
    have cancel : z^(k+1) * (z⁻¹)^n = (z⁻¹)^(n-(k+1)) := by
      conv_lhs => rhs; rw [← Nat.add_sub_of_le le, pow_add]
      rw [← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ nz), one_mul]
    have eq : (a (k+1):ℂ) * z^(k+1) * ((z⁻¹)^n/2) =
        (b:ℂ) * (z⁻¹)^(n-(k+1)) := by
      rw [hb, ← cancel]
      push_cast
      ring
    rw [eq]
    exact (isIntegral_natCast b).mul (integral.pow _)
  rw [sum] at all
  simpa using all.neg

theorem inverse_product_even (n : ℕ) (q : Bool) (S : Finset ℂ) (hs : S.Nonempty)
    (root : ∀ z ∈ S, ((if q then polyQ n else polyP n).map (algebraMap ℚ ℂ)).eval z = 0)
    (m : ℤ) (hm : ∏ z ∈ S, z⁻¹ = (m:ℂ)) : 2 ∣ m := by
  obtain ⟨z, hz⟩ := hs
  have one := inverse_power_half n q z (root z hz)
  have rest : IsIntegral ℤ (∏ y ∈ S.erase z, y⁻¹) := by
    apply IsIntegral.prod
    exact fun y hy => (inverse_integral n q y (root y (mem_of_mem_erase hy))).2
  have total : IsIntegral ℤ ((m:ℂ)^n / 2) := by
    rw [← hm, ← Finset.mul_prod_erase S (fun y => y⁻¹) hz, mul_pow, mul_div_right_comm]
    exact one.mul (rest.pow n)
  obtain ⟨b, hb⟩ := total.exists_int_iff_exists_rat.mp
    ⟨(m:ℚ)^n / 2, by push_cast; rfl⟩
  apply Int.prime_two.dvd_of_dvd_pow (n := n)
  refine ⟨b, ?_⟩
  rw [div_eq_iff (by norm_num : (2:ℂ) ≠ 0), mul_comm] at hb
  exact_mod_cast hb

/-- If a rational factor exists, the finite sum and product of its
    distinct reciprocal roots satisfy simultaneous integer constraints. -/
theorem sun_factor (n : ℕ) (hn : 1 ≤ n) (q : Bool) (g : ℚ[X]) (ng : g ≠ 0)
    (degree : 0 < g.natDegree) (div : g ∣ (if q then polyQ n else polyP n)) :
    ∃ (S : Finset ℂ) (r m : ℤ), S.card = g.natDegree ∧
      (∀ z ∈ S, ((if q then polyQ n else polyP n).map (algebraMap ℚ ℂ)).eval z = 0) ∧
      (∑ z ∈ S, z⁻¹) = (r:ℂ) ∧ (∏ z ∈ S, z⁻¹) = (m:ℂ) ∧
      r.natAbs < 16*S.card ∧ 0 < m.natAbs ∧ m.natAbs + 2 ≤ 16^S.card ∧ 2 ∣ m := by
  obtain ⟨S,r,m,card,rt,s,p,sb,mp,mb⟩ := witness_set n hn q g ng degree div
  have even := inverse_product_even n q S (card_pos.mp (by omega)) rt m p
  have even' : 2 ∣ (16:ℕ)^S.card :=
    dvd_pow (by decide : 2 ∣ (16:ℕ)) (by omega)
  exact ⟨S,r,m,card,rt,s,p,sb,mp,by omega,even⟩

theorem angle_gap (n : ℕ) (hn : 1 ≤ n) (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (h0 : 0 < a 0) (z : ℂ) (nz : z ≠ 0)
    (root : ∑ j ∈ range (n+1), (a j:ℂ)*z^j = 0) :
    1 ≤ (n:ℝ) * ‖1-z/(‖z‖:ℂ)‖ := by
  let u := z/(‖z‖:ℂ)
  have no := norm_ne_zero_iff.mpr nz
  have hu : ‖u‖ = 1 := by simp [u, no]
  have decomp : z = (‖z‖:ℂ) * u :=
    (mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr no)).symm
  have step (j : ℕ) : ‖1 - u^j‖ ≤ (j:ℝ)*‖1-u‖ := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        ‖1 - u^(j+1)‖ = ‖(1 - u^j) + u^j*(1-u)‖ := by
          congr 1
          ring
        _ ≤ ‖1-u^j‖ + ‖u^j*(1-u)‖ := norm_add_le _ _
        _ ≤ (↑(j+1:ℕ):ℝ)*‖1-u‖ := by
          rw [norm_mul, norm_pow, hu, one_pow, one_mul, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          exact add_le_add_left ih _
  by_contra! h
  have pos : 0 < (∑ j ∈ range (n+1), (a j:ℂ)*z^j).re := by
    rw [Complex.re_sum]
    refine sum_pos' ?_ ⟨0, mem_range.mpr (by omega), by simpa using h0⟩
    intro j hj
    have le : (j:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
    have bound := (Complex.re_le_norm (1-u^j)).trans
      ((step j).trans (mul_le_mul_of_nonneg_right le (norm_nonneg _)))
    rw [Complex.sub_re, Complex.one_re] at bound
    have good : 0 < (u^j).re := by linarith
    rw [decomp, mul_pow, ← mul_assoc, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (mul_nonneg (ha j) (pow_nonneg (norm_nonneg _) j)) good.le
  rw [root, Complex.zero_re] at pos
  exact lt_irrefl _ pos

open scoped ComplexConjugate in
theorem sector_bounds (u : ℂ) (v : ℝ) (hu : ‖u‖ = 1) (hv : 0 ≤ v) (gap : 0 < ‖1-u‖) :
    1-(v:ℂ)*u ≠ 0 ∧ ‖1-u‖ * ‖(1-(v:ℂ)*u)⁻¹‖ ≤ 2 ∧
    ‖1-u‖^2 ≤ 2*(1+v)*((1-u)/(1-(v:ℂ)*u)).re := by
  let x := 1-u
  let y := 1-(v:ℂ)*u
  change 0 < ‖x‖ at gap
  have dot : 2*(x.re*y.re + x.im*y.im) = (1+v)*‖x‖^2 := by
    have h := Complex.normSq_eq_norm_sq u
    rw [hu, Complex.normSq_apply, one_pow] at h
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [x, y]
    linear_combination (v-1)*h
  have low : ‖x‖ ≤ 2*‖y‖ := by
    have cmp := Complex.re_le_norm (x * conj y)
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add,
      norm_mul, Complex.norm_conj] at cmp
    apply (mul_le_mul_iff_right₀ gap).mp
    nlinarith only [dot, cmp, mul_nonneg hv (sq_nonneg ‖x‖)]
  have pos : 0 < ‖y‖ := by linarith
  have upper : ‖y‖ ≤ 1+v := by
    apply (norm_sub_le (1:ℂ) ((v:ℂ)*u)).trans
    rw [norm_one, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv]
  change y ≠ 0 ∧ ‖x‖ * ‖y⁻¹‖ ≤ 2 ∧ ‖x‖^2 ≤ 2*(1+v)*(x/y).re
  refine ⟨norm_pos_iff.mp pos, ?_, ?_⟩
  · rw [norm_inv, ← div_eq_mul_inv]
    exact (div_le_iff₀ pos).mpr low
  · rw [Complex.div_re, ← add_div, Complex.normSq_eq_norm_sq, ← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      ‖x‖^2 * ‖y‖^2 ≤ ‖x‖^2 * (1+v)^2 := by gcongr
      _ = 2*(1+v)*(x.re*y.re + x.im*y.im) := by
        linear_combination -(1+v)*dot

theorem sum_sector {I : Type} [Fintype I] (w t : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 ≤ t i) (ht' : ∀ i, t i ≤ 16)
    (z : ℂ) (nz : z ≠ 0) (u : ℂ) (eu : u = z/(‖z‖:ℂ)) (gap : 0 < ‖1-u‖) :
    (∀ i, 1-(t i:ℂ)*z ≠ 0) ∧ ‖1-u‖ * ‖(∑ i, (↑(w i) : ℂ) / (1-(t i:ℂ)*z))‖ ≤ 2 * ∑ i, w i ∧
    ‖1-u‖^2 * (∑ i, w i) ≤ 2*(1+16*‖z‖)*(‖1-u‖ * ‖(∑ i, (↑(w i) : ℂ) / (1-(t i:ℂ)*z))‖) := by
  have pos := norm_pos_iff.mpr nz
  have unit : ‖u‖ = 1 := by
    rw [eu, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg pos.le, div_self pos.ne']
  have term (i : I) := by
    have est := sector_bounds u (t i * ‖z‖) unit (mul_nonneg (ht i) pos.le) gap
    have scale : ((t i * ‖z‖ : ℝ):ℂ) * u = (t i:ℂ)*z := by
      have pn : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
      rw [Complex.ofReal_mul, eu]
      field_simp
    rw [scale] at est
    exact est
  refine ⟨fun i => (term i).1, ?_, ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) gap.le) ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [div_eq_mul_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hw i), mul_left_comm, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (term i).2.1 (hw i)
  · rw [← norm_mul]
    refine le_trans ?_
      (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by positivity))
    simp only [Finset.mul_sum, Complex.re_sum]
    apply Finset.sum_le_sum
    intro i _
    let a := ((1-u)/(1-(t i:ℂ)*z)).re
    have low : ‖1-u‖^2 ≤ 2*(1+t i*‖z‖)*a := (term i).2.2
    have ha : 0 ≤ a := by
      by_contra! neg
      have bad := mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ 2*(1+t i*‖z‖) by have := ht i; positivity) neg.le
      exact (not_lt_of_ge (low.trans bad)) (pow_pos gap 2)
    have cmp : 2*(1+t i*‖z‖)*a ≤ 2*(1+16*‖z‖)*a := by
      have := ht' i
      gcongr
    have re : ((1-u) * ((w i:ℂ) / (1-(t i:ℂ)*z))).re = w i * a := by
      rw [← mul_div_assoc, mul_comm (1-u), mul_div_assoc]
      simp [Complex.mul_re, a]
    rw [re, mul_left_comm _ (w i), mul_comm (‖1-u‖^2)]
    exact mul_le_mul_of_nonneg_left (low.trans cmp) (hw i)

private lemma inner_arith (n : ℕ) (r c T : ℝ)
    (rp : 0 < r) (rr : r⁻¹ < 16) (cp : 0 < c) (tp : 0 ≤ T)
    (gap : 1 ≤ (n:ℝ)*c) (mom : 16^n ≤ 4*((n:ℝ)+1)^2 * T)
    (bound : r^(n+1)*(c^2*T) ≤ 4*(1+16*r)) :
    16^n ≤ 512*((n:ℝ)+1)^4 * r⁻¹^n := by
  have inv : 1 ≤ 16*r := (inv_le_iff_one_le_mul₀ rp).mp rr.le
  have mid : r^n * c^2 * T ≤ 128 := by
    apply le_of_mul_le_mul_left _ rp
    rw [pow_succ] at bound
    linarith only [bound,inv]
  have low : 1 ≤ ((n:ℝ)+1)^2*c^2 := by
    rw [← mul_pow]
    apply one_le_pow₀
    linarith
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < r^n)]
  calc
    _ ≤ 4*((n:ℝ)+1)^2 * T * r^n := mul_le_mul_of_nonneg_right mom (by positivity)
    _ ≤ 4*((n:ℝ)+1)^2 * T * r^n * (((n:ℝ)+1)^2*c^2) :=
      le_mul_of_one_le_right (by positivity) low
    _ = 4*((n:ℝ)+1)^4 * (r^n*c^2*T) := by ring
    _ ≤ 4*((n:ℝ)+1)^4 * 128 := mul_le_mul_of_nonneg_left mid (by positivity)
    _ = _ := by ring

/-- A lower bound on every reciprocal modulus, uniform in the family. -/
theorem inverse_large (n : ℕ) (hn : 1 ≤ n) (q : Bool) (z : ℂ)
    (h : ((if q then polyQ n else polyP n).map (algebraMap ℚ ℂ)).eval z = 0) :
    16^n ≤ 512*((n:ℝ)+1)^4 * ‖z⁻¹‖^n := by
  obtain ⟨I,fi,w,t,hw,ht,ht',mass,e,mom⟩ := supported n q
  have nz := (inverse_integral n q z h).1
  have small := inverse_small n q z h
  let a (j : ℕ) := ∑ i, w i * t i^j
  have pos (j : ℕ) : 0 ≤ a j :=
    sum_nonneg fun i _ => mul_nonneg (hw i) (pow_nonneg (ht i) _)
  have constant : 0 < a 0 := by simp [a,mass]
  let u := z/(‖z‖:ℂ)
  have gap : 1 ≤ (n:ℝ)*‖1-u‖ := angle_gap n hn a pos constant z nz ((e z).symm.trans h)
  have gp : 0 < ‖1-u‖ :=
    pos_of_mul_pos_right (zero_lt_one.trans_le gap) (by positivity)
  have den := sum_sector w t hw ht ht' z nz u rfl gp
  let v := (fun i => w i * t i ^ (n+1))
  have sec := sum_sector v t (fun i => mul_nonneg (hw i) (pow_nonneg (ht i) _))
    ht ht' z nz u rfl gp
  have eq := rel_geom w t z (n+1) den.1
  rw [← e,h,eq_comm,sub_eq_zero] at eq
  have same : ‖(∑ i, (↑(w i) : ℂ) / (1-(t i:ℂ)*z))‖ = ‖z‖^(n+1) * ‖(∑ i, (↑(v i) : ℂ) / (1-(t i:ℂ)*z))‖ := by
    rw [eq,norm_mul,norm_pow]
  rw [norm_inv] at small ⊢
  apply inner_arith n ‖z‖ ‖1-u‖ (∑ i, v i) (norm_pos_iff.mpr nz) small gp
    (pos (n+1)) gap mom
  have cap := den.2.1
  rw [mass, mul_one] at cap
  calc
    _ ≤ ‖z‖^(n+1) * (2*(1+16*‖z‖)*(‖1-u‖ * ‖(∑ i, (↑(v i) : ℂ) / (1-(t i:ℂ)*z))‖)) :=
      mul_le_mul_of_nonneg_left sec.2.2 (by positivity)
    _ = 2*(1+16*‖z‖) * (‖1-u‖ * ‖(∑ i, (↑(w i) : ℂ) / (1-(t i:ℂ)*z))‖) := by rw [same]; ring
    _ ≤ 2*(1+16*‖z‖)*2 := mul_le_mul_of_nonneg_left cap (by positivity)
    _ = _ := by ring

private lemma cutoff_initial (d : ℕ) (hd : 2 ≤ d) : 20*d^2+1 ≤ 2^(4*d) := by
  induction d,hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    rw [Nat.mul_succ 4 d,pow_add]
    calc
      _ ≤ (20*d^2+1)*2^4 := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_right _ ih

-- Bernoulli's inequality with the denominator cleared.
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

theorem exponential_cutoff (d k : ℕ) (hd : 2 ≤ d) (hk : 20*d^2 ≤ k) :
    (512*((k+1)*16^d)^4)^d < 4^k := by
  induction k,hk using Nat.le_induction with
  | base =>
    calc
      _ ≤ (512*(2^(4*d)*16^d)^4)^d := by
        gcongr
        exact cutoff_initial d hd
      _ = 2^((9+(4*d+4*d)*4)*d) := by
        rw [show (512:ℕ) = 2^9 by decide,show (16:ℕ) = 2^4 by decide,
          ← pow_mul,← pow_add,← pow_mul,← pow_add,← pow_mul]
      _ < 2^(2*(20*d^2)) := by
        apply Nat.pow_lt_pow_right (by decide)
        nlinarith
      _ = _ := by rw [pow_mul]; norm_num
  | succ k hk ih =>
    have room : 8*d ≤ k := by nlinarith
    have ratio : (k+2)^(4*d) ≤ 4*(k+1)^(4*d) := by
      apply le_of_mul_le_mul_right _ (show 0 < k+2-4*d by omega)
      calc
        _ ≤ (k+1)^(4*d) * (k+2) := cutoff_bernoulli (k+1) (4*d) (by omega)
        _ ≤ (k+1)^(4*d) * (4*(k+2-4*d)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    have factor (j : ℕ) : (512*(j*16^d)^4)^d = (512*(16^d)^4)^d * j^(4*d) := by
      rw [mul_pow j,← mul_assoc,mul_right_comm,mul_pow,← pow_mul j]
    rw [factor] at ih
    rw [factor,pow_succ 4 k]
    calc
      _ ≤ (512*(16^d)^4)^d * (4*(k+1)^(4*d)) := Nat.mul_le_mul_left _ ratio
      _ = (512*(16^d)^4)^d * (k+1)^(4*d) * 4 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right ih (by decide)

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

theorem annulus_product (n : ℕ) (hn : 1 ≤ n) (q : Bool) (S : Finset ℂ)
    (rt : ∀ z ∈ S, ((if q then polyQ n else polyP n).map (algebraMap ℚ ℂ)).eval z = 0)
    (m : ℤ) (prod : (∏ z ∈ S, z⁻¹) = (m:ℂ)) :
    (16^S.card)^n ≤ (512*(n+1)^4)^S.card * m.natAbs^n := by
  have prodle : (∏ _z ∈ S, (16:ℝ)^n) ≤ ∏ z ∈ S, 512*((n:ℝ)+1)^4 * ‖z⁻¹‖^n :=
    Finset.prod_le_prod (by intros; positivity) (fun z hz => inverse_large n hn q z (rt z hz))
  rw [prod_const,prod_mul_distrib,prod_const,Finset.prod_pow, ← norm_prod,prod,Complex.norm_intCast,
    ← pow_mul, Nat.mul_comm n S.card, pow_mul] at prodle
  apply (Nat.cast_le (α := ℤ)).mp
  rw [Nat.cast_mul,Nat.cast_pow m.natAbs,Int.natCast_natAbs]
  exact_mod_cast prodle

-- Compare the two bounds for the integer product. The quotient k
-- records how many full blocks of length 16^d fit into n.
theorem degree_barrier (n d m : ℕ) (hd : 2 ≤ d) (mp : 0 < m)
    (hm : m+2 ≤ 16^d) (ineq : (16^d)^n ≤ (512*(n+1)^4)^d*m^n) :
    n < 20*d^2*16^d := by
  by_contra! h
  let k := n/16^d
  have den : 0 < (16:ℕ)^d := by positivity
  have large : 20*d^2 ≤ k := (Nat.le_div_iff_mul_le den).mpr h
  have upper : n+1 ≤ (k+1)*16^d := (Nat.div_lt_iff_lt_mul den).mp (Nat.lt_succ_self k)
  have impossible : 4^k ≤ (512*(n+1)^4)^d :=
    Nat.le_of_mul_le_mul_right ((quarter d m n (by omega) hm).trans ineq) (by positivity)
  apply (exponential_cutoff d k hd large).not_ge
  exact impossible.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left upper _)) _)

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/310340
-- Credit: @Antamansid for the 64 d² 16^d cutoff. Here the factor need
-- not be integral or monic. Its degree must be at least two.
theorem factor_cutoff (n : ℕ) (hn : 1 ≤ n) (q : Bool) (g : ℚ[X]) (ng : g ≠ 0)
    (degree : 2 ≤ g.natDegree) (div : g ∣ (if q then polyQ n else polyP n)) :
    n < 20*g.natDegree^2*16^g.natDegree := by
  obtain ⟨S,_,m,card,rt,_,p,_,mp,mb,_⟩ := sun_factor n hn q g ng (by omega) div
  rw [← card]
  exact degree_barrier n _ m.natAbs (by omega) mp mb (annulus_product n hn q S rt m p)

open Filter in
private theorem real_odd_root (p : ℝ[X]) (h : Odd p.natDegree) :
    ∃ r : ℝ, p.eval r = 0 := by
  have hd : 0 < p.degree := natDegree_pos_iff_degree_pos.mp h.pos
  have hd' : 0 < (p.comp (-X)).degree := by simp [hd]
  have rev : (p.comp (-X)).leadingCoeff = -p.leadingCoeff := by
    rw [comp_neg_X_leadingCoeff_eq, h.neg_one_pow, neg_one_mul]
  rcases le_total 0 p.leadingCoeff with hp | hp
  · have top := p.tendsto_atTop_of_leadingCoeff_nonneg hd hp
    have bot := (p.comp (-X)).tendsto_atBot_of_leadingCoeff_nonpos hd' (by rwa [rev, neg_nonpos])
    obtain ⟨x, hx⟩ := (bot.eventually (eventually_le_atBot 0)).exists
    obtain ⟨y, hy⟩ := (top.eventually (eventually_ge_atTop 0)).exists
    exact intermediate_value_univ (-x) y p.continuous ⟨by simpa using hx, hy⟩
  · have bot := p.tendsto_atBot_of_leadingCoeff_nonpos hd hp
    have top := (p.comp (-X)).tendsto_atTop_of_leadingCoeff_nonneg hd' (by rwa [rev, neg_nonneg])
    obtain ⟨x, hx⟩ := (bot.eventually (eventually_le_atBot 0)).exists
    obtain ⟨y, hy⟩ := (top.eventually (eventually_ge_atTop 0)).exists
    exact intermediate_value_univ x (-y) p.continuous ⟨hx, by simpa using hy⟩

theorem odd_factor_root (g : ℚ[X]) (hg : Odd g.natDegree) :
    ∃ r : ℝ, (g.map (algebraMap ℚ ℂ)).eval (r:ℂ) = 0 := by
  obtain ⟨r, hr⟩ := real_odd_root (g.map (algebraMap ℚ ℝ)) (by rwa [natDegree_map])
  refine ⟨r, ?_⟩
  change (g.map (algebraMap ℚ ℂ)).eval (algebraMap ℝ ℂ r) = 0
  rw [IsScalarTower.algebraMap_eq ℚ ℝ ℂ, ← Polynomial.map_map, eval_map_apply, hr, map_zero]

theorem even_positive (n : ℕ) (hn : Even n) (q : Bool) (x : ℝ) :
    ((if q then polyQ n else polyP n).map (algebraMap ℚ ℂ)).eval (x:ℂ) ≠ 0 := by
  obtain ⟨I,fi,w,t,hw,_,_,total,formula,_⟩ := supported n q
  have some_pos : ∃ i, 0 < w i := by
    by_contra! h
    have le : ∑ i, w i ≤ 0 := sum_nonpos fun i _ => h i
    linarith
  obtain ⟨i,hi⟩ := some_pos
  rw [formula]
  simp_rw [← Complex.ofReal_pow,← Complex.ofReal_mul]
  rw [← Complex.ofReal_sum]
  apply Complex.ofReal_ne_zero.mpr
  apply ne_of_gt
  simp_rw [sum_mul,mul_assoc,← mul_pow]
  rw [sum_comm]
  simp_rw [← mul_sum]
  have geo (a : I) : 0 < ∑ j ∈ range (n+1), (t a*x)^j := hn.add_one.geom_sum_pos
  exact sum_pos' (fun a _ => mul_nonneg (hw a) (geo a).le)
    ⟨i,mem_univ _,mul_pos hi (geo i)⟩

/-- In each summand of the binomial expansion at least one exponent
is large enough to absorb the denominator. -/
private lemma half_power_add (x y : ℂ) (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y)
    (a b : ℕ) (ha : IsIntegral ℤ (x^a/2)) (hb : IsIntegral ℤ (y^b/2)) :
    IsIntegral ℤ ((x+y)^(a+b)/2) := by
  have grow (z : ℂ) (hz : IsIntegral ℤ z) (m n : ℕ)
      (hm : IsIntegral ℤ (z^m/2)) (le : m ≤ n) : IsIntegral ℤ (z^n/2) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [pow_add, mul_div_right_comm]
    exact hm.mul (hz.pow j)
  rw [add_pow, Finset.sum_div]
  apply IsIntegral.sum
  intro i _
  rw [mul_div_right_comm]
  apply IsIntegral.mul _ (isIntegral_natCast _)
  rcases le_or_gt a i with le | lt
  · rw [mul_div_right_comm]
    exact (grow x hx a i ha le).mul (hy.pow _)
  · rw [mul_div_assoc]
    exact (hx.pow i).mul (grow y hy b (a+b-i) hb (by omega))

theorem inverse_sum_even (n : ℕ) (q : Bool) (S : Finset ℂ)
    (root : ∀ z ∈ S, ((if q then polyQ n else polyP n).map (algebraMap ℚ ℂ)).eval z = 0)
    (m : ℤ) (hm : ∑ z ∈ S, z⁻¹ = (m:ℂ)) : 2 ∣ m := by
  let P (x : ℂ) := IsIntegral ℤ x ∧ ∃ a : ℕ, IsIntegral ℤ (x^a/2)
  have total : P (∑ z ∈ S, z⁻¹) := by
    refine Finset.sum_induction _ P ?_ ?_ ?_
    · rintro x y ⟨hx, a, ha⟩ ⟨hy, b, hb⟩
      exact ⟨hx.add hy, a+b, half_power_add x y hx hy a b ha hb⟩
    · exact ⟨isIntegral_zero, 1, by rw [pow_one, zero_div]; exact isIntegral_zero⟩
    · intro z hz
      exact ⟨(inverse_integral n q z (root z hz)).2, n, inverse_power_half n q z (root z hz)⟩
  rw [hm] at total
  obtain ⟨k, hk⟩ := total.2
  obtain ⟨b, hb⟩ := hk.exists_int_iff_exists_rat.mp
    ⟨(m:ℚ)^k / 2, by push_cast; rfl⟩
  apply Int.prime_two.dvd_of_dvd_pow (n := k)
  refine ⟨b, ?_⟩
  rw [div_eq_iff (by norm_num : (2:ℂ) ≠ 0), mul_comm] at hb
  exact_mod_cast hb

def H1 : Prop :=
  ∀ (n d : ℕ), 1 ≤ n → (¬ ∃ k : ℕ, n = 2^k) →
    2 ≤ d → d ≤ (polyP n).natDegree / 2 → Even d →
    n < 20*d^2*16^d →
    ∀ (S : Finset ℂ), S.card = d →
      (∀ z ∈ S, ((polyP n).map (algebraMap ℚ ℂ)).eval z = 0) →
      ∀ r m : ℤ, 2 ∣ r → 2 ∣ m →
        r.natAbs < 16*d → 0 < m.natAbs → m.natAbs+2 ≤ 16^d →
        (16^d)^n ≤ (512*(n+1)^4)^d*m.natAbs^n →
        (∑ z ∈ S, z⁻¹) = (r:ℂ) → (∏ z ∈ S, z⁻¹) ≠ (m:ℂ)

def H2 : Prop :=
  ∀ (n d : ℕ), 1 ≤ n → (¬ ∃ k : ℕ, n = 2^k) →
    2 ≤ d → d ≤ (polyP n).natDegree / 2 → Odd d → Odd n →
    n < 20*d^2*16^d →
    ∀ (S : Finset ℂ), S.card = d →
      (∀ z ∈ S, ((polyP n).map (algebraMap ℚ ℂ)).eval z = 0) →
      ∀ r m : ℤ, 2 ∣ r → 2 ∣ m →
        r.natAbs < 16*d → 0 < m.natAbs → m.natAbs+2 ≤ 16^d →
        (16^d)^n ≤ (512*(n+1)^4)^d*m.natAbs^n →
        (∑ z ∈ S, z⁻¹) = (r:ℂ) → (∏ z ∈ S, z⁻¹) ≠ (m:ℂ)

theorem main : H1 → H2 → OMA.R_OeisA115257_conjecture_R1.H1 := by
  intro small odd n hn hp g mon degree size dvd
  have div : g ∣ (if false then polyQ n else polyP n) := dvd
  obtain ⟨S,r,m,card,rt,s,p,sb,mp,mb,em⟩ :=
    sun_factor n hn false g mon.ne_zero (by omega) div
  have cutoff := factor_cutoff n hn false g mon.ne_zero degree div
  have bound := annulus_product n hn false S rt m p
  have er := inverse_sum_even n false S rt r s
  rw [card] at bound sb mb
  rcases Nat.even_or_odd g.natDegree with he|ho
  · exact small n g.natDegree hn hp degree size he cutoff S card rt r m er em sb mp mb bound s p
  have on : Odd n := by
    rcases Nat.even_or_odd n with e|o
    · obtain ⟨x,hx⟩ := odd_factor_root g ho
      apply False.elim
      apply even_positive n e false x
      obtain ⟨f,eq⟩ := div
      rw [eq,Polynomial.map_mul,eval_mul,hx,zero_mul]
    · exact o
  exact odd n g.natDegree hn hp degree size ho on cutoff S card rt r m er em sb mp mb bound s p

end OMA.R_OeisA115257_conjecture_R1_H1_R2
