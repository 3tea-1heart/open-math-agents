import OMAReductions.R_OeisA115257_conjecture_R1_H2_R1_H1_R1
import Mathlib

-- Reduction OeisA115257.conjecture.R1.H2.R1.H1.R1.H2.R1 of step OeisA115257.conjecture.R1.H2.R1.H1.R1.H2
-- Credit: @dchaplinsky

namespace OMA.R_OeisA115257_conjecture_R1_H2_R1_H1_R1_H2_R1

open Polynomial OeisA115257 Finset OMA.R_OeisA115257_conjecture_R1
open scoped Classical

-- Source: https://oeis.org/A115257 (Zhi-Wei Sun)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/17075
-- Credit: @LDJAI for A115257Lift and the reduction to small rational factors.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/267462
-- Credit: @neurofoo for the cutoff on even degrees, also credit to @Progren and @BigBastid.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/385702
-- Credit: @dchaplinsky for the simultaneous estimates and the integral coefficient box.
-- Lucas congruences and Frobenius combine many indices in one test.
-- Only the integer factor bounds needed by these tests are used here.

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

theorem bounded_candidate (n : ℕ) (g : ℚ[X]) (hd : 0 < g.natDegree) (div : g ∣ polyQ n) :
    ∃ f : ℤ[X], f.Monic ∧ f.natDegree = g.natDegree ∧
      (∀ i < f.natDegree, 2 ∣ f.coeff i ∧
        (f.coeff i).natAbs < f.natDegree.choose i * 16^(f.natDegree-i)) ∧
      0 < f.coeff 0 ∧
      f ∣ ∑ i ∈ range (n+1), C (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ℤ) * X^i := by
  let a (j : ℕ) := ((j.centralBinom^2 / (j+1) : ℕ) : ℤ)
  let p := ∑ i ∈ range (n+1), C (a (n-i)) * X^i
  obtain ⟨a0,pa,ev,formula⟩ := family_data true a (fun _ => rfl)
  have mv : (polyQ n).coeff 0 ≠ 0 := by
    have e : polyQ n = _ := formula n
    rw [e,coeff_truncRat]
    simp [a0]
  have mp : p.coeff 0 ≠ 0 := by
    dsimp only [p]
    rw [coeff_revInt]
    simpa using (pa n).ne'
  have e : (polyQ n).reverse = p.map (Int.castRingHom ℚ) := by
    have e : polyQ n = _ := formula n
    rw [e]
    exact reverse_trunc_eq a n (pa n).ne'
  obtain ⟨f,hf,deg,df⟩ := reverse_factor p (monic_revInt a n a0) (polyQ n) g e mv div
  have pos := pos_reversed a pa n f hf (by omega) df
  have even := all_even f (reversed_even a a0 ev n f hf df)
  refine ⟨f,hf,deg,?_,pos,df⟩
  let F := f.map (algebraMap ℤ ℂ)
  have root (z : ℂ) (h : F.eval z = 0) : ‖z‖ < 16 := by
    have hz := (rev_root p f _ mp e df z h).2
    simpa only [inv_inv] using inverse_small n true z⁻¹ hz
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

private lemma digit_central (p : ℕ) [Fact p.Prime] (k j : ℕ) (hj : j < p) :
    ((p*k+j).centralBinom : ZMod p) =
      (Nat.choose (2*j%p) j : ZMod p) * (Nat.choose (2*j/p+2*k) k : ZMod p) := by
  have pos := (Fact.out : p.Prime).pos
  rw [Nat.centralBinom_eq_two_mul_choose, show 2*(p*k+j) = 2*j+p*(2*k) by ring,
    Nat.add_comm (p*k) j, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
  apply Choose.choose_modEq_choose_mod_mul_choose_div_nat.trans
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj,
    Nat.add_mul_div_left _ _ pos, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt hj, zero_add]

private lemma digit_carry (p : ℕ) [Fact p.Prime] (q : Bool) (a : Bool → ℕ → ℕ)
    (ha : ∀ q j, a q j = j.centralBinom^2 / (if q then j+1 else 1))
    (k j : ℕ) (hj : j < p) (big : p ≤ 2*j) : (a q (p*k+j) : ZMod p) = 0 := by
  have lo : 2*j%p < j := by
    rw [Nat.mod_eq_sub_mod big, Nat.mod_eq_of_lt (by omega : 2*j-p < p)]
    omega
  rw [ha, central_nat_div, Nat.cast_mul, digit_central p k j hj,
    Nat.choose_eq_zero_of_lt lo, Nat.cast_zero, zero_mul, zero_mul]

theorem digit_large (p : ℕ) [Fact p.Prime] (q : Bool) (a : Bool → ℕ → ℕ)
    (ha : ∀ q j, a q j = j.centralBinom^2 / (if q then j+1 else 1))
    (j : ℕ) (hj : j < p) (big : p ≤ 2*j) : (a q j : ZMod p) = 0 := by
  simpa using digit_carry p q a ha 0 j hj big

theorem sun_digit (p : ℕ) [Fact p.Prime] (q : Bool) (a : Bool → ℕ → ℕ)
    (ha : ∀ q j, a q j = j.centralBinom^2 / (if q then j+1 else 1))
    (k j : ℕ) (hj : j < p) :
    (a q (p*k+j) : ZMod p) = (a false k : ZMod p) * (a q j : ZMod p) := by
  rcases le_or_gt p (2*j) with big | small
  · rw [digit_carry p q a ha k j hj big, digit_large p q a ha j hj big, mul_zero]
  have h := digit_central p k j hj
  rw [Nat.mod_eq_of_lt small, Nat.div_eq_of_lt small, zero_add,
    ← Nat.centralBinom_eq_two_mul_choose, ← Nat.centralBinom_eq_two_mul_choose] at h
  have cat (i : ℕ) : ((i:ZMod p)+1) * (catalan i : ZMod p) = (i.centralBinom:ZMod p) := by
    rw [← Nat.cast_add_one, ← Nat.cast_mul, succ_mul_catalan_eq_centralBinom]
  cases q
  · simp only [ha, Bool.false_eq_true, if_false, Nat.div_one, Nat.cast_pow, h]
    ring
  · have jp : j+1 < p := by
      have := (Fact.out : p.Prime).two_le
      omega
    have ne : (j:ZMod p)+1 ≠ 0 := by
      rw [← Nat.cast_add_one, Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) jp
    have hc : (catalan (p*k+j):ZMod p) = (catalan j:ZMod p) * (k.centralBinom:ZMod p) := by
      have c := cat (p*k+j)
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, h] at c
      apply mul_left_cancel₀ ne
      rw [c, ← mul_assoc, cat]
    rw [ha, ha, ha, central_nat_div true (p*k+j), central_nat_div false k, central_nat_div true j]
    simp only [if_true, Bool.false_eq_true, if_false, Nat.cast_mul, h, hc]
    ring

theorem high_zero (p : ℕ) [Fact p.Prime] (a : Bool → ℕ → ℕ)
    (ha : ∀ q j, a q j = j.centralBinom^2 / (if q then j+1 else 1))
    (e k j : ℕ) (q : Bool) (hj : j < p^e) (big : p^e ≤ 2*j) :
    (a q (p^e*k+j) : ZMod p) = 0 := by
  have hp := (Fact.out : p.Prime).pos
  induction e generalizing j q with
  | zero =>
    rw [pow_zero] at hj big
    omega
  | succ e ih =>
    let i := j/p
    let r := j%p
    have dec : p*i+r = j := Nat.div_add_mod j p
    have hr : r < p := Nat.mod_lt j hp
    rw [pow_succ] at hj big
    have hi : i < p^e := (Nat.div_lt_iff_lt_mul hp).mpr hj
    have digit : p^(e+1)*k+j = p*(p^e*k+i)+r := by
      rw [pow_succ,← dec]
      ring
    rw [digit,sun_digit p q a ha _ r hr]
    rcases le_or_gt p (2*r) with carry|small
    · rw [digit_large p q a ha r hr carry,mul_zero]
    · have large : p^e ≤ 2*i := by
        by_contra! h
        rw [← dec] at big
        nlinarith only [big,small,Nat.mul_le_mul_left p (show 2*i+1 ≤ p^e by omega)]
      rw [ih i false hi large,zero_mul]

theorem high_extend (p : ℕ) [Fact p.Prime] (a : Bool → ℕ → ℕ)
    (ha : ∀ q j, a q j = j.centralBinom^2 / (if q then j+1 else 1))
    (R : Bool → ℕ → (ZMod p)[X])
    (hR : ∀ q n, R q n = ∑ i ∈ range (n+1), C (a q (n-i) : ZMod p) * X^i)
    (e k b : ℕ) (q : Bool) (hb : b < p^e) (big : p^e ≤ 2*b+1) :
    R q (p^e*(k+1)-1) = X^(p^e-1-b) * R q (p^e*k+b) := by
  -- In the upper half of the block each new constant coefficient vanishes.
  have step (m : ℕ) (lo : b ≤ m) (hi : m+1 < p^e) :
      R q (p^e*k+(m+1)) = X * R q (p^e*k+m) := by
    have hz : (a q (p^e*k+m+1) : ZMod p) = 0 := by
      rw [Nat.add_assoc]
      exact high_zero p a ha e k (m+1) q hi (by omega)
    rw [← Nat.add_assoc,hR,hR,sum_range_succ',mul_sum]
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,hz,C_0,zero_mul,add_zero]
    apply sum_congr rfl
    intro i _
    rw [pow_succ]
    ring
  have extend (m : ℕ) (lo : b ≤ m) (hi : m < p^e) :
      R q (p^e*k+m) = X^(m-b) * R q (p^e*k+b) := by
    induction m,lo using Nat.le_induction with
    | base => simp
    | succ m lo ih =>
      rw [step m lo hi,ih (by omega),show m+1-b = m-b+1 by omega,pow_succ',mul_assoc]
  rw [show p^e*(k+1)-1 = p^e*k+(p^e-1) by rw [Nat.mul_succ]; omega]
  exact extend (p^e-1) (by omega) (by omega)

private lemma rectangular_sum {M : Type*} [AddCommMonoid M] (p k : ℕ) (f : ℕ → M) :
    (∑ i ∈ range (p*k), f i) = ∑ j ∈ range k, ∑ r ∈ range p, f (p*j+r) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]

theorem full_step (p : ℕ) [Fact p.Prime] (a : Bool → ℕ → ℕ)
    (ha : ∀ q j, a q j = j.centralBinom^2 / (if q then j+1 else 1))
    (R : Bool → ℕ → (ZMod p)[X])
    (hR : ∀ q n, R q n = ∑ i ∈ range (n+1), C (a q (n-i) : ZMod p) * X^i)
    (q : Bool) (k : ℕ) :
    R q (p*(k+1)-1) = R q (p-1) * (R false k)^p := by
  have hp := (Fact.out : p.Prime).pos
  rw [hR,hR,hR,Nat.sub_add_cancel (by positivity : 0 < p*(k+1)),
    Nat.sub_add_cancel hp,rectangular_sum,sum_pow_char,mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [sum_mul]
  apply sum_congr rfl
  intro r hr
  have lt := mem_range.mp hr
  have le : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
  have idx : p*(k+1)-1-(p*j+r) = p*(k-j)+(p-1-r) := by
    rw [Nat.mul_succ,Nat.mul_sub]
    have := Nat.mul_le_mul_left p le
    omega
  rw [idx,sun_digit p q a ha (k-j) (p-1-r) (by omega),_root_.map_mul,mul_pow,
    ← _root_.map_pow,ZMod.pow_card,← pow_mul,pow_add,mul_comm p j]
  ring

theorem full_power (p : ℕ) [Fact p.Prime] (R : Bool → ℕ → (ZMod p)[X])
    (step : ∀ (q : Bool) (k : ℕ), R q (p*(k+1)-1) = R q (p-1) * (R false k)^p)
    (q : Bool) (e k : ℕ) :
    R q (p^(e+1)*(k+1)-1) = R q (p-1) * (R false (p-1))^((p^(e+1)-p)/(p-1)) *
      (R false k)^(p^(e+1)) := by
  have hp := (Fact.out : p.Prime).two_le
  have formula : (p^(e+1)-p)/(p-1) = p * ∑ i ∈ range e, p^i := by
    apply Nat.div_eq_of_eq_mul_left (by omega)
    rw [mul_assoc, geom_sum_mul_of_one_le (by omega : 1 ≤ p), Nat.mul_sub, mul_one, pow_succ']
  rw [formula]
  clear formula
  induction e generalizing q with
  | zero => simpa using step q k
  | succ e ih =>
    have pos : 1 ≤ p^(e+1)*(k+1) := Nat.succ_le_of_lt (by positivity)
    have next := step q (p^(e+1)*(k+1)-1)
    rw [Nat.sub_add_cancel pos, ← mul_assoc, ← pow_succ', ih false] at next
    have exp : p * (∑ i ∈ range (e+1), p^i) = p + (p * ∑ i ∈ range e, p^i)*p := by
      rw [geom_sum_succ]
      ring
    rw [next, mul_pow, mul_pow, ← pow_mul, ← pow_mul, exp, pow_add, pow_succ p (e+1)]
    ring

/-- A common test polynomial for a whole interval. The parameter b varies
between half a prime power and the end of its block. -/
theorem sun_block (p : ℕ) [Fact p.Prime] (a : Bool → ℕ → ℕ)
    (ha : ∀ q j, a q j = j.centralBinom^2 / (if q then j+1 else 1))
    (R : Bool → ℕ → (ZMod p)[X])
    (hR : ∀ q n, R q n = ∑ i ∈ range (n+1), C (a q (n-i) : ZMod p) * X^i)
    (q : Bool) (e k b : ℕ) (hb : b < p^(e+1)) (big : p^(e+1) ≤ 2*b+1) :
    X^(p^(e+1)-1-b) * R q (p^(e+1)*k+b) =
      R q (p-1) * (R false (p-1))^((p^(e+1)-p)/(p-1)) *
        (R false k)^(p^(e+1)) := by
  rw [← high_extend p a ha R hR (e+1) k b q hb big]
  exact full_power p R (full_step p a ha R hR) q e k

theorem interval_divisor (p : ℕ) [Fact p.Prime] (a : Bool → ℕ → ℕ)
    (ha : ∀ q j, a q j = j.centralBinom^2 / (if q then j+1 else 1))
    (R : Bool → ℕ → (ZMod p)[X])
    (hR : ∀ q n, R q n = ∑ i ∈ range (n+1), C (a q (n-i) : ZMod p) * X^i)
    (q : Bool) (n e k b : ℕ) (f : (ZMod p)[X]) (hd : f ∣ R q n)
    (eq : n = p^(e+1)*k+b) (hb : b < p^(e+1)) (big : p^(e+1) ≤ 2*b+1) :
    f ∣ R q (p-1) * (R false (p-1))^((p^(e+1)-p)/(p-1)) *
        (R false k)^(p^(e+1)) := by
  rw [← sun_block p a ha R hR q e k b hb big,← eq]
  exact dvd_mul_of_dvd_right hd _

/-- For each small index and degree one prime suffices. -/
def H1 : Prop :=
  ∀ n d : ℕ, n < 1024 → 4 ≤ d → d ≤ n / 2 →
    ∃ p : ℕ, p.Prime ∧ p ≤ 10000 ∧
      ∀ F : (ZMod p)[X], F.Monic → F.natDegree = d →
      ¬ F ∣ ∑ i ∈ range (n+1), C (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ZMod p) * X^i

/-- Each prime power gives a single test covering the entire upper half
of its block. Search for one failed divisibility per candidate. -/
def H2 : Prop :=
  ∀ n d : ℕ, 1024 ≤ n → 2 ≤ d → d ≤ 3 →
    n < 2 * (d * 16^(2*d)) * (20*d+18) →
    ∀ f : ℤ[X], f.Monic → f.natDegree = 2*d →
    (∀ i < f.natDegree, 2 ∣ f.coeff i ∧
      (f.coeff i).natAbs < f.natDegree.choose i * 16^(f.natDegree-i)) →
    0 < f.coeff 0 →
    ∃ p e k b : ℕ, p.Prime ∧ p ≤ 401 ∧ k ≤ 64 ∧
      n = p^(e+1)*k+b ∧ b < p^(e+1) ∧ p^(e+1) ≤ 2*b+1 ∧
      let R (q : Bool) (m : ℕ) := ∑ i ∈ range (m+1),
        C (((m-i).centralBinom^2 / (if q then m-i+1 else 1) : ℕ) : ZMod p) * X^i
      ¬ f.map (Int.castRingHom (ZMod p)) ∣ R true (p-1) *
        (R false (p-1))^((p^(e+1)-p)/(p-1)) * (R false k)^(p^(e+1))

/-- The higher even degrees retain two arithmetic tests on each candidate. -/
def H3 : Prop :=
  ∀ n : ℕ, 1024 ≤ n → (¬ ∃ j : ℕ, n = 2^j) →
    ∀ k : ℕ, 4 ≤ k → n < 2 * (k * 16^(2*k)) * (20*k+18) →
    ∀ f : ℤ[X], f.Monic → f.natDegree = 2*k → f.natDegree ≤ n / 2 →
    (∀ i < f.natDegree, 2 ∣ f.coeff i ∧
      (f.coeff i).natAbs < f.natDegree.choose i * 16^(f.natDegree-i)) →
    0 < f.coeff 0 →
    f.coeff 0 ∣ ((n.centralBinom^2 / (n+1) : ℕ) : ℤ) →
    f.eval 16 ∣ (2*(n:ℤ)+1)^2 * ((n.centralBinom^2 / (n+1) : ℕ) : ℤ) →
    ∃ p : ℕ, p.Prime ∧ ¬ f.map (Int.castRingHom (ZMod p)) ∣
      ∑ i ∈ range (n+1), C (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ZMod p) * X^i

theorem main : H1 → H2 → H3 → OMA.R_OeisA115257_conjecture_R1_H2_R1_H1_R1.H2 := by
  intro small mid large n _ hp k hk cut g _ dg sg div
  obtain ⟨f,hf,deg,box,pos,df⟩ := bounded_candidate n g (by omega) div
  have size : f.natDegree ≤ n / 2 := by
    rw [deg,← degree_family true n]
    exact sg
  have d : f.natDegree = 2*k := deg.trans dg
  let a (q : Bool) (j : ℕ) := j.centralBinom^2 / (if q then j+1 else 1)
  let R (p : ℕ) (q : Bool) (m : ℕ) := ∑ i ∈ range (m+1), C (a q (m-i) : ZMod p) * X^i
  let A := ∑ i ∈ range (n+1), C (a true (n-i) : ℤ) * X^i
  change f ∣ A at df
  have md (p : ℕ) : f.map (Int.castRingHom (ZMod p)) ∣ R p true n := by
    have e : R p true n = A.map (Int.castRingHom (ZMod p)) := by
      simp [R,A,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow]
    obtain ⟨w,ew⟩ := df
    exact ⟨w.map _,by rw [e,ew,Polynomial.map_mul]⟩
  rcases lt_or_ge n 1024 with low|high
  · obtain ⟨p,prime,_,no⟩ := small n f.natDegree low (by omega) size
    let _ : Fact p.Prime := ⟨prime⟩
    exact no _ (hf.map _) (hf.natDegree_map _) (md p)
  by_cases k3 : k ≤ 3
  · obtain ⟨p,e,j,b,prime,_,_,eq,hb,big,no⟩ := mid n k high hk k3 cut f hf d box pos
    let _ : Fact p.Prime := ⟨prime⟩
    exact no (interval_divisor p a (fun _ _ => rfl) (R p) (fun _ _ => rfl)
      true n e j b _ (md p) eq hb big)
  have atzero : f.coeff 0 ∣ (a true n : ℤ) := by
    have at0 : f.coeff 0 ∣ A.coeff 0 := by
      obtain ⟨w,ew⟩ := df
      rw [ew,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero,eval_mul]
      exact dvd_mul_right _ _
    dsimp only [A] at at0
    rw [coeff_revInt (fun i => (a true i:ℤ))] at at0
    simpa using at0
  have at16 : f.eval 16 ∣ (2*(n:ℤ)+1)^2 * (a true n : ℤ) := by
    rw [show (2*(n:ℤ)+1)^2 * (a true n : ℤ) = A.eval 16 from (endpoint_Q n).symm]
    obtain ⟨w,ew⟩ := df
    rw [ew,eval_mul]
    exact dvd_mul_right _ _
  obtain ⟨p,_,no⟩ := large n high hp k (by omega) cut f hf d size box pos atzero at16
  exact no (md p)

end OMA.R_OeisA115257_conjecture_R1_H2_R1_H1_R1_H2_R1
