import OMAReductions.R_OeisA115257_conjecture_R1_H1_R1
import Mathlib

-- Reduction OeisA115257.conjecture.R1.H1.R1.H3.R2 of step OeisA115257.conjecture.R1.H1.R1.H3
-- Credit: @dchaplinsky

namespace OMA.R_OeisA115257_conjecture_R1_H1_R1_H3_R2

open Polynomial OeisA115257 Finset OMA.R_OeisA115257_conjecture_R1
open scoped Classical

-- Source: https://oeis.org/A115257 (Zhi-Wei Sun)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/17075
-- Credit: @LDJAI for A115257Lift and the reduction to small rational factors.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/113305
-- Credit: @Alewawa for the odd-degree problem and binary restrictions.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/385702
-- Credit: @dchaplinsky for the simultaneous estimates and the integral coefficient box.
-- The Newton edge proof here uses elementary coefficient divisibility.
-- The classical finite-field and prime interval assertions are left explicit.
-- Source: https://pure.rug.nl/ws/portalfiles/portal/14410242/2002JNumberThAuer.pdf
-- H1 follows on paper from Auer and Top, Section 3, by reversing
-- the Deuring polynomial after substituting 16X.
-- Source: https://arxiv.org/abs/1802.00085
-- H2 follows on paper from Bennett, Martin, O'Bryant and Rechnitzer,
-- Theorem 1.2, plus a finite check below eight billion.
-- The finite check and the modular tests in H3 are left for separate proofs.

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

theorem degree_family (q : Bool) (n : ℕ) :
    (if q then polyQ n else polyP n).natDegree = n := by
  let a (j : ℕ) := ((j.centralBinom^2 / (if q then j+1 else 1) : ℕ) : ℤ)
  obtain ⟨_,pa,_,formula⟩ := family_data q a (fun _ => rfl)
  rw [formula]
  exact natDegree_truncRat (fun j => (a j:ℚ)) n (by exact_mod_cast (pa n).ne')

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

private lemma all_even (f : ℤ[X]) (h : f.map (Int.castRingHom (ZMod 2)) = X^f.natDegree)
    (i : ℕ) (hi : i < f.natDegree) : 2 ∣ f.coeff i := by
  have e := congrArg (fun p : (ZMod 2)[X] => p.coeff i) h
  simp only [coeff_map, coeff_X_pow, if_neg hi.ne,Int.coe_castRingHom] at e
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e

theorem bounded_candidate_P (n : ℕ) (g : ℚ[X]) (hd : 0 < g.natDegree) (div : g ∣ polyP n) :
    ∃ f : ℤ[X], f.Monic ∧ f.natDegree = g.natDegree ∧
      (∀ i < f.natDegree, 2 ∣ f.coeff i ∧
        (f.coeff i).natAbs < f.natDegree.choose i * 16^(f.natDegree-i)) ∧
      0 < f.coeff 0 ∧
      f ∣ ∑ i ∈ range (n+1), C (((n-i).centralBinom:ℤ)^2) * X^i := by
  let a (j : ℕ) := ((j.centralBinom:ℤ)^2)
  let p := ∑ i ∈ range (n+1), C (a (n-i)) * X^i
  obtain ⟨a0,pa,ev,formula⟩ := family_data false a (by simp [a])
  have mv : (polyP n).coeff 0 ≠ 0 := by
    have e : polyP n = _ := formula n
    rw [e,coeff_truncRat]
    simp [a0]
  have mp : p.coeff 0 ≠ 0 := by
    dsimp only [p]
    rw [coeff_revInt]
    simpa using (pa n).ne'
  have e : (polyP n).reverse = p.map (Int.castRingHom ℚ) := by
    have e : polyP n = _ := formula n
    rw [e]
    exact reverse_trunc_eq a n (pa n).ne'
  obtain ⟨f,hf,deg,df⟩ := reverse_factor p (monic_revInt a n a0) (polyP n) g e mv div
  have pos := pos_reversed a pa n f hf (by omega) df
  have even := all_even f (reversed_even a a0 ev n f hf df)
  refine ⟨f,hf,deg,?_,pos,df⟩
  let F := f.map (algebraMap ℤ ℂ)
  have root (z : ℂ) (h : F.eval z = 0) : ‖z‖ < 16 := by
    have hz := (rev_root p f _ mp e df z h).2
    simpa only [inv_inv] using inverse_small n false z⁻¹ hz
  have degF : F.natDegree = f.natDegree := hf.natDegree_map _
  intro i hi
  refine ⟨even i hi,?_⟩
  have b := coeff_box F (hf.map _) root i (degF.symm ▸ hi)
  have eq : ‖F.coeff i‖ = ((f.coeff i).natAbs:ℝ) := by
    dsimp only [F]
    rw [coeff_map]
    simp
  rw [eq,degF] at b
  exact_mod_cast b

lemma central_once (p k : ℕ) (hp : p.Prime) (hk : k < p) (h2 : p ≤ 2*k) :
    p ∣ k.centralBinom ∧ ¬ p^2 ∣ k.centralBinom := by
  refine ⟨hp.dvd_choose hk (by omega) h2, ?_⟩
  have large : 2*k < p^2 := by
    rw [sq]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hk (by decide : 0 < 2))
      (Nat.mul_le_mul_right p hp.two_le)
  have bound : k.centralBinom.factorization p ≤ 1 :=
    Nat.factorization_choose_le_one large
  intro h
  have two := (hp.pow_dvd_iff_le_factorization k.centralBinom_ne_zero).mp h
  omega

lemma central_lower (p k : ℕ) (hp : p.Prime) (hk : 2*k < p) :
    ¬ p ∣ k.centralBinom := by
  intro h
  exact hk.not_ge (Nat.le_two_mul_of_factorization_centralBinom_pos
    (hp.factorization_pos_of_dvd k.centralBinom_ne_zero h))

open A115257Lift

theorem sun_edge (n p h L : ℕ) (hp : p.Prime) (e : p = 2*h+1)
    (len : n = L+h) (big : n < p) (pos : 0 < L)
    (A : ℤ[X]) (formula : A = ∑ i ∈ range (n+1), C (((n-i).centralBinom:ℤ)^2) * X^i) :
    (¬ (p:ℤ)^3 ∣ A.coeff 0) ∧ (¬ (p:ℤ) ∣ A.coeff L) ∧
    ∀ i, i < L → (p:ℤ)^2 ∣ A.coeff i := by
  have coeff (i : ℕ) (hi : i ≤ n) : A.coeff i = ((n-i).centralBinom:ℤ)^2 := by
    rw [formula, coeff_revInt (fun j => (j.centralBinom:ℤ)^2), if_pos hi]
  refine ⟨?_,?_,?_⟩
  · rw [coeff 0 (Nat.zero_le _), Nat.sub_zero]
    have low := (central_once p n hp big (by omega)).2
    rw [hp.pow_dvd_iff_le_factorization n.centralBinom_ne_zero] at low
    intro div
    have d : p^3 ∣ n.centralBinom^2 := by exact_mod_cast div
    rw [hp.pow_dvd_iff_le_factorization (pow_ne_zero _ n.centralBinom_ne_zero),
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at d
    omega
  · rw [coeff L (by omega), show n-L=h by omega]
    intro div
    have d : p ∣ h.centralBinom^2 := by exact_mod_cast div
    exact central_lower p h hp (by omega) (hp.dvd_of_dvd_pow d)
  · intro i hi
    rw [coeff i (by omega)]
    exact pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr
      (central_once p (n-i) hp (by omega) (by omega)).1) 2

theorem sun_residue (n p h L : ℕ) (hp : p.Prime) (e : p = 2*h+1)
    (len : n = L+h) (big : n < p)
    (R : ℕ → (ZMod p)[X])
    (formula : ∀ m, R m = ∑ i ∈ range (m+1), C (((m-i).centralBinom:ZMod p)^2) * X^i) :
    R n = X^L * R h := by
  have extend (k : ℕ) (hk : k+h < p) : R (k+h) = X^k * R h := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hz : ((k+h+1).centralBinom:ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (central_once p _ hp (by omega) (by omega)).1
      rw [pow_succ', mul_assoc, ← ih (by omega), Nat.succ_add, formula,formula,
        sum_range_succ',mul_sum]
      simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,hz,zero_pow (by decide : 2 ≠ 0),
        C_0, zero_mul, add_zero]
      apply sum_congr rfl
      intro i _
      rw [pow_succ]
      ring
  rw [len]
  exact extend L (by omega)

private lemma order_term (d : ℤ) (f g : ℤ[X]) (s t : ℕ)
    (div : d ∣ (f*g).coeff (s+t))
    (others : ∀ i j : ℕ, i+j=s+t → i ≠ s → d ∣ f.coeff i * g.coeff j) :
    d ∣ f.coeff s * g.coeff t := by
  have hit : (s,t) ∈ antidiagonal (s+t) := mem_antidiagonal.mpr rfl
  rw [coeff_mul, ← Finset.sum_erase_add _ _ hit] at div
  have rest : d ∣ ∑ v ∈ (antidiagonal (s+t)).erase (s,t), f.coeff v.1 * g.coeff v.2 := by
    refine Finset.dvd_sum fun ⟨i,j⟩ h => ?_
    obtain ⟨ne, mem⟩ := mem_erase.mp h
    have eq : i+j=s+t := mem_antidiagonal.mp mem
    exact others i j eq (fun e => ne (Prod.ext e (show j=t by omega)))
  exact (dvd_add_right rest).mp div

theorem order_sum (p L : ℕ) (hp : p.Prime) (f g : ℤ[X])
    (hL : ¬ (p:ℤ) ∣ (f*g).coeff L) (hs : ∀ i, i < L → (p:ℤ) ∣ (f*g).coeff i) :
    ∃ s t : ℕ, s+t=L ∧ ¬ (p:ℤ) ∣ f.coeff s ∧ ¬ (p:ℤ) ∣ g.coeff t ∧
      (∀ i, i < s → (p:ℤ) ∣ f.coeff i) ∧ (∀ i, i < t → (p:ℤ) ∣ g.coeff i) := by
  have ef : ∃ i, ¬ (p:ℤ) ∣ f.coeff i := by
    by_contra! all
    apply hL
    rw [coeff_mul]
    exact Finset.dvd_sum fun v _ => dvd_mul_of_dvd_left (all v.1) _
  have eg : ∃ i, ¬ (p:ℤ) ∣ g.coeff i := by
    by_contra! all
    apply hL
    rw [coeff_mul]
    exact Finset.dvd_sum fun v _ => dvd_mul_of_dvd_right (all v.2) _
  let s := Nat.find ef
  let t := Nat.find eg
  have fs : ¬ (p:ℤ) ∣ f.coeff s := Nat.find_spec ef
  have gt : ¬ (p:ℤ) ∣ g.coeff t := Nat.find_spec eg
  have smallf (i : ℕ) (hi : i < s) : (p:ℤ) ∣ f.coeff i := not_not.mp (Nat.find_min ef hi)
  have smallg (i : ℕ) (hi : i < t) : (p:ℤ) ∣ g.coeff i := not_not.mp (Nat.find_min eg hi)
  refine ⟨s,t,?_,fs,gt,smallf,smallg⟩
  apply le_antisymm
  · by_contra! lt
    apply hL
    rw [coeff_mul]
    refine Finset.dvd_sum fun ⟨i,j⟩ mem => ?_
    have eq : i+j=L := mem_antidiagonal.mp mem
    by_cases h : i < s
    · exact dvd_mul_of_dvd_left (smallf i h) _
    · exact dvd_mul_of_dvd_right (smallg j (by omega)) _
  · by_contra! lt
    have bad : (p:ℤ) ∣ f.coeff s * g.coeff t := by
      apply order_term _ _ _ _ _ (hs _ lt)
      intro i j eq ne
      rcases lt_or_gt_of_ne ne with h|h
      · exact dvd_mul_of_dvd_left (smallf i h) _
      · exact dvd_mul_of_dvd_right (smallg j (by omega)) _
    exact gt (((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd bad).resolve_left fs)

theorem no_split (p L : ℕ) (hp : p.Prime) (hl : Odd L) (f g : ℤ[X])
    (hf : (p:ℤ) ∣ f.coeff 0) (hg : (p:ℤ) ∣ g.coeff 0)
    (h0 : ¬ (p:ℤ)^3 ∣ (f*g).coeff 0) (hL : ¬ (p:ℤ) ∣ (f*g).coeff L)
    (hs : ∀ i, i < L → (p:ℤ)^2 ∣ (f*g).coeff i) : False := by
  obtain ⟨s,t,eq,fs,gt,smallf,smallg⟩ := order_sum p L hp f g hL
    (fun i hi => (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (hs i hi))
  have sp : s ≠ 0 := fun h => fs (h.symm ▸ hf)
  have tp : t ≠ 0 := fun h => gt (h.symm ▸ hg)
  have prime := Nat.prime_iff_prime_int.mp hp
  obtain ⟨k,hk⟩ := hl
  apply h0
  rw [mul_coeff_zero]
  rcases lt_or_gt_of_ne (by omega : s ≠ t) with lt|lt
  · have term : (p:ℤ)^2 ∣ f.coeff s * g.coeff 0 := by
      apply order_term _ _ _ _ _ (hs _ (by omega))
      intro i j sum ne
      rw [pow_two]
      exact mul_dvd_mul (smallf i (by omega)) (smallg j (by omega))
    rw [pow_succ']
    exact mul_dvd_mul hf (prime.pow_dvd_of_dvd_mul_left 2 fs term)
  · have term : (p:ℤ)^2 ∣ f.coeff 0 * g.coeff t := by
      apply order_term _ _ _ _ _ (hs _ (by omega))
      intro i j sum ne
      rw [pow_two]
      exact mul_dvd_mul (smallf i (by omega)) (smallg j (by omega))
    rw [pow_succ]
    exact mul_dvd_mul (prime.pow_dvd_of_dvd_mul_right 2 gt term) hg

theorem even_finite_divisor (p : ℕ) [Fact p.Prime] (D F : (ZMod p)[X])
    (hD : D ∣ X^(p^2)-X) (hc : IsCoprime D (X^p-X)) (h : F ∣ D) :
    Even F.natDegree := by
  have card : Nat.card (ZMod p) = p := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => simp
  | unit u hu => simp [natDegree_eq_zero_of_isUnit hu]
  | mul a i ha hi ih =>
    have di : i ∣ D := (dvd_mul_right i a).trans h
    have d2 : i.natDegree ∣ 2 := by
      rw [hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, card]
      exact di.trans hD
    have d1 : ¬ i.natDegree ∣ 1 := by
      rw [hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, card, pow_one]
      exact fun he => hi.not_isUnit (hc.isUnit_of_dvd' di he)
    have deg : i.natDegree = 2 := by
      exact ((Nat.dvd_prime Nat.prime_two).mp d2).resolve_left (fun e => d1 (by rw [e]))
    rw [natDegree_mul hi.ne_zero ha, deg]
    have two : Even (2 : ℕ) := ⟨1, rfl⟩
    exact two.add (ih ((dvd_mul_left a i).trans h))

theorem absorb_edge (p L : ℕ) (hp : p.Prime) (hl : Odd L) (f g : ℤ[X])
    (hf : (p:ℤ) ∣ f.coeff 0) (h0 : ¬ (p:ℤ)^3 ∣ (f*g).coeff 0)
    (hL : ¬ (p:ℤ) ∣ (f*g).coeff L) (hs : ∀ i, i < L → (p:ℤ)^2 ∣ (f*g).coeff i) :
    L ≤ f.natDegree ∧ (¬ (p:ℤ) ∣ f.coeff L) ∧ ∀ i, i < L → (p:ℤ)^2 ∣ f.coeff i := by
  have hg : ¬ (p:ℤ) ∣ g.coeff 0 := fun h => no_split p L hp hl f g hf h h0 hL hs
  have cp := (Nat.prime_iff_prime_int.mp hp).irreducible.coprime_iff_not_dvd.mpr hg
  have first (j : ℕ) (hj : j < L) : (p:ℤ)^2 ∣ f.coeff j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      apply cp.pow_left.dvd_of_dvd_mul_right
      apply order_term _ _ _ _ _ (hs (j+0) (by omega))
      intro a b hab hne
      exact dvd_mul_of_dvd_left (ih a (by omega) (by omega)) _
  have top : ¬ (p:ℤ) ∣ f.coeff L := by
    intro bad
    apply hL
    rw [coeff_mul]
    refine Finset.dvd_sum fun ⟨i,j⟩ hij => dvd_mul_of_dvd_left ?_ _
    have eq : i+j=L := mem_antidiagonal.mp hij
    by_cases h : i = L
    · exact h.symm ▸ bad
    · exact (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (first i (by omega))
  exact ⟨le_natDegree_of_ne_zero (fun z => top (by rw [z]; exact dvd_zero _)),top,first⟩

theorem odd_prime_obstruction (p n : ℕ) [Fact p.Prime] (one : p%4 = 1)
    (odd : Odd n) (big : n < p) (short : p ≤ 2*n)
    (D : (ZMod p)[X]) (defD : D = ∑ i ∈ range (p/2+1),
      C (((p/2-i).centralBinom:ZMod p)^2) * X^i)
    (splitD : D ∣ X^(p^2)-X) (noneD : IsCoprime D (X^p-X))
    (f : ℤ[X]) (hf : f.Monic) (od : Odd f.natDegree)
    (df : f ∣ ∑ i ∈ range (n+1), C (((n-i).centralBinom:ℤ)^2) * X^i) :
    n-p/2 ≤ f.natDegree ∧ (¬ (p:ℤ) ∣ f.coeff (n-p/2)) ∧
    ∀ i, i < n-p/2 → (p:ℤ)^2 ∣ f.coeff i := by
  have hp := (Fact.out : p.Prime)
  have e : p = 2*(p/2)+1 := by omega
  have len : n = n-p/2 + p/2 := by omega
  have hl : Odd (n-p/2) := by
    rw [Nat.odd_iff] at odd ⊢
    omega
  obtain ⟨g,eq⟩ := df
  obtain ⟨h0,hL,hs⟩ := sun_edge n p _ _ hp e len big (by omega) (f*g) eq.symm
  refine absorb_edge p _ hp hl f g ?_ h0 hL hs
  by_contra hn
  let F := f.map (Int.castRingHom (ZMod p))
  have nx : ¬ X ∣ F := by
    unfold F
    rw [X_dvd_iff,coeff_map,Int.coe_castRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hn
  have cp : IsCoprime F X := (prime_X.irreducible.coprime_iff_not_dvd.mpr nx).symm
  let R (m : ℕ) := ∑ i ∈ range (m+1), C (((m-i).centralBinom:ZMod p)^2) * X^i
  have h : F ∣ R n := by
    refine ⟨g.map (Int.castRingHom (ZMod p)), ?_⟩
    dsimp only [F]
    rw [← Polynomial.map_mul,← eq]
    simp [R,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow]
  rw [sun_residue n p _ _ hp e len big R (fun _ => rfl)] at h
  have hv := even_finite_divisor p D F splitD noneD (by
    rw [defD]
    exact cp.pow_right.dvd_of_dvd_mul_left h)
  rw [show F.natDegree = f.natDegree from hf.natDegree_map _] at hv
  exact Nat.not_even_iff_odd.mpr od hv

theorem odd_band (n d : ℕ) (hn : 1024 ≤ n)
    (primeGap : ∃ p : ℕ, p.Prime ∧ p%4 = 1 ∧ n < p ∧ 1493*p ≤ 1549*n)
    (edges : ∀ p : ℕ, p.Prime → p%4 = 1 → n < p → p ≤ 2*n → n-p/2 ≤ d) :
    1437*n < 2986*d := by
  obtain ⟨p,hp,e,big,near⟩ := primeGap
  have := edges p hp e big (by omega)
  omega

/-- For p = 1 mod 4 the reciprocal Deuring polynomial, rescaled,
has distinct quadratic factors. The two tests involve just one prime. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p%4 = 1 →
    let D := ∑ i ∈ range (p/2+1), C (((p/2-i).centralBinom:ZMod p)^2) * X^i
    D ∣ X^(p^2)-X ∧ IsCoprime D (X^p-X)

/-- A short interval containing a prime in the prescribed progression. -/
def H2 : Prop :=
  ∀ n : ℕ, 1024 ≤ n →
    ∃ p : ℕ, p.Prime ∧ p%4 = 1 ∧ n < p ∧ 1493*p ≤ 1549*n

/-- Finite modular tests for the initial range. -/
def H3 : Prop :=
  ∀ n d : ℕ, Odd n → n < 1024 → Odd d → 3 ≤ d → d ≤ n / 2 →
    ∃ p : ℕ, p.Prime ∧ p ≤ 10000 ∧
      ∀ F : (ZMod p)[X], F.Monic → F.natDegree = d →
      ¬ F ∣ ∑ i ∈ range (n+1), C (((n-i).centralBinom:ZMod p)^2) * X^i

/-- The remaining band near half the degree. Each prime congruent
to one modulo four imposes an entire list of coefficient conditions. -/
def H4 : Prop :=
  ∀ n : ℕ, Odd n → 1024 ≤ n →
    ∀ f : ℤ[X], f.Monic → Odd f.natDegree →
    1437*n < 2986*f.natDegree → f.natDegree ≤ n / 2 →
    (∀ r : ℕ, 2 ^ r ≤ n → f.natDegree ≤ n - 2 ^ r ∨ 2 ^ r ≤ 2 * f.natDegree) →
    (∀ i < f.natDegree, 2 ∣ f.coeff i ∧
      (f.coeff i).natAbs < f.natDegree.choose i * 16^(f.natDegree-i)) →
    0 < f.coeff 0 → f.coeff 0 ∣ (n.centralBinom:ℤ)^2 →
    (∀ p : ℕ, p.Prime → p%4 = 1 → n < p → p ≤ 2*n →
      n-p/2 ≤ f.natDegree ∧ (¬ (p:ℤ) ∣ f.coeff (n-p/2)) ∧
      ∀ i, i < n-p/2 → (p:ℤ)^2 ∣ f.coeff i) →
    ∃ p : ℕ, p.Prime ∧ ¬ f.map (Int.castRingHom (ZMod p)) ∣
      ∑ i ∈ range (n+1), C (((n-i).centralBinom:ZMod p)^2) * X^i

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA115257_conjecture_R1_H1_R1.H3 := by
  intro field gap small large n odd _ _ g _ dg sg od powers div
  obtain ⟨f,hf,deg,box,pos,df⟩ := bounded_candidate_P n g (by omega) div
  have size : f.natDegree ≤ n / 2 := by
    rw [deg,← degree_family false n]
    exact sg
  rw [← deg] at od powers
  let A := ∑ i ∈ range (n+1), C (((n-i).centralBinom:ℤ)^2) * X^i
  have md (p : ℕ) : f.map (Int.castRingHom (ZMod p)) ∣
      ∑ i ∈ range (n+1), C (((n-i).centralBinom:ZMod p)^2) * X^i := by
    have e : (∑ i ∈ range (n+1), C (((n-i).centralBinom:ZMod p)^2) * X^i) =
        A.map (Int.castRingHom (ZMod p)) := by
      simp [A,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow]
    obtain ⟨w,ew⟩ := df
    change A = _ at ew
    exact ⟨w.map _,by rw [e,ew,Polynomial.map_mul]⟩
  rcases lt_or_ge n 1024 with low|high
  · obtain ⟨p,prime,_,no⟩ := small n f.natDegree odd low od (by omega) size
    let _ : Fact p.Prime := ⟨prime⟩
    exact no _ (hf.map _) (hf.natDegree_map _) (md p)
  have edges (p : ℕ) (prime : p.Prime) (one : p%4 = 1) (big : n < p) (short : p ≤ 2*n) :
      n-p/2 ≤ f.natDegree ∧ (¬ (p:ℤ) ∣ f.coeff (n-p/2)) ∧
      ∀ i, i < n-p/2 → (p:ℤ)^2 ∣ f.coeff i := by
    let _ : Fact p.Prime := ⟨prime⟩
    obtain ⟨splitD,noneD⟩ := field p prime one
    exact odd_prime_obstruction p n one odd big short _ rfl splitD noneD f hf od df
  have band := odd_band n f.natDegree high (gap n high)
    (fun p hp e h k => (edges p hp e h k).1)
  have atzero : f.coeff 0 ∣ (n.centralBinom:ℤ)^2 := by
    have at0 : f.coeff 0 ∣ A.coeff 0 := by
      obtain ⟨w,ew⟩ := df
      change A = _ at ew
      rw [ew,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero,eval_mul]
      exact dvd_mul_right _ _
    dsimp only [A] at at0
    rw [coeff_revInt (fun j => (j.centralBinom:ℤ)^2)] at at0
    simpa using at0
  obtain ⟨p,_,no⟩ := large n odd high f hf od band size powers box pos atzero edges
  exact no (md p)

end OMA.R_OeisA115257_conjecture_R1_H1_R1_H3_R2
