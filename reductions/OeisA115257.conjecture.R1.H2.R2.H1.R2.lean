import OMAReductions.R_OeisA115257_conjecture_R1_H2_R2
import Mathlib

-- Reduction OeisA115257.conjecture.R1.H2.R2.H1.R2 of step OeisA115257.conjecture.R1.H2.R2.H1
-- Credit: @dchaplinsky

namespace OMA.R_OeisA115257_conjecture_R1_H2_R2_H1_R2

open Polynomial OeisA115257 Finset OMA.R_OeisA115257_conjecture_R1
open scoped Classical

-- Source: https://oeis.org/A115257 (Zhi-Wei Sun)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/17075
-- Credit: @LDJAI for A115257Lift, BinomialPowerTwo, A115257Power and A115257Valuation.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/113338
-- Credit: @Alewawa for the characteristic-two degree argument for the first family.
-- Source: https://lefttosolve.com/p/OeisA115257.conjecture.R1.H2.R1.H1
-- Credit: @theopavlove for earlier ideas on the offsets one and two.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/385702
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386429
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386889
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387641
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387672
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387813
-- Credit: @dchaplinsky for the lift, descent, and one-block and two-block arguments.
-- A monic divisor of degree at most s at N+s induces a monic factorization
-- at s modulo a power of two. At s=2^k+1 a linear cofactor would have its
-- constant term forced by the coefficient bound and the first three terms.
-- Testing seven terms at the forced value gives a contradiction.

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


theorem sharp_box (n : ℕ) (q : Bool) (p f : ℤ[X]) (hp : p.coeff 0 ≠ 0)
    (hv : (if q then polyQ n else polyP n).reverse = p.map (Int.castRingHom ℚ))
    (hf : f.Monic) (div : f ∣ p) :
    (∀ i < f.natDegree, (f.coeff i).natAbs < f.natDegree.choose i * 16^(f.natDegree-i)) := by
  let F := f.map (algebraMap ℤ ℂ)
  have root (z : ℂ) (h : F.eval z = 0) : ‖z‖ < 16 := by
    obtain ⟨_,hz⟩ := rev_root p f _ hp hv div z h
    simpa only [inv_inv] using inverse_small n q z⁻¹ hz
  have eq (i : ℕ) : ‖F.coeff i‖ = ((f.coeff i).natAbs:ℝ) := by
    dsimp only [F]
    rw [coeff_map]
    simp
  have deg : F.natDegree = f.natDegree := hf.natDegree_map _
  intro i hi
  have b := coeff_box F (hf.map _) root i (deg.symm ▸ hi)
  rw [eq,deg] at b
  exact_mod_cast b

private lemma all_even (f : ℤ[X]) (h : f.map (Int.castRingHom (ZMod 2)) = X^f.natDegree)
    (i : ℕ) (hi : i < f.natDegree) : 2 ∣ f.coeff i := by
  have e := congrArg (fun p : (ZMod 2)[X] => p.coeff i) h
  simp only [coeff_map, coeff_X_pow, if_neg hi.ne,Int.coe_castRingHom] at e
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e

/-- A rational factor produces a monic integer polynomial inside a finite
coefficient box. The positive constant term is particularly constrained. -/
theorem reciprocal_box (q : Bool) (n : ℕ) (g : ℚ[X]) 
    (div : g ∣ (if q then polyQ n else polyP n)) :
    ∃ f : ℤ[X], f.Monic ∧ f.natDegree = g.natDegree ∧
      (∀ i < f.natDegree, 2 ∣ f.coeff i ∧
        (f.coeff i).natAbs < f.natDegree.choose i * 16^(f.natDegree-i)) ∧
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
  have even := all_even f (reversed_even a a0 ev n f hf df)
  have size := sharp_box n q p f mp e hf df
  exact ⟨f,hf,deg,fun i hi => ⟨even i hi,size i hi⟩,df⟩

open BinomialPowerTwo

theorem general_shape (h t : ℕ) (ph : 0 < h) (f g W : ℤ[X]) (hf : f.Monic) (hg : g.Monic)
    (df : f.natDegree = h) (dg : g.natDegree = h+t)
    (eq : f*g = X^(2*h+t) + 4*W) :
    ∃ A C' : ℤ[X], f = X^h + 2*A ∧ A.natDegree < h ∧ C'.natDegree < h+t ∧
      W = X^h*C' - X^t*A^2 + 2*A*C' := by
  have two : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  have four : (4 : (ZMod 2)[X]) = 0 := by
    rw [show (4 : (ZMod 2)[X]) = 2*2 by norm_num, two, zero_mul]
  have red : (f*g).map (Int.castRingHom (ZMod 2)) = X^(2*h+t) := by
    rw [eq]
    simp [four]
  obtain ⟨rf, rg⟩ := red_eq_X_pow_of_mul hf hg red
  obtain ⟨A, hA⟩ := eq_pow_add_two rf
  obtain ⟨B, hB⟩ := eq_pow_add_two rg
  -- Subtracting the monic term removes the top coefficient.
  have small (p R : ℤ[X]) (hp : p.Monic) (hd : 0 < p.natDegree)
      (he : p = X^p.natDegree + C 2 * R) : R.natDegree < p.natDegree := by
    by_contra! hle
    have nz : R ≠ 0 := by
      intro hz
      rw [hz, natDegree_zero] at hle
      omega
    have hn : R.coeff R.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr nz
    have hc := congrArg (fun q : ℤ[X] => q.coeff R.natDegree) he
    simp only [coeff_add, coeff_X_pow, coeff_C_mul] at hc
    rcases hle.eq_or_lt with heq | hlt
    · rw [← heq, if_pos rfl, hp.coeff_natDegree] at hc
      rw [← heq] at hn
      omega
    · rw [coeff_eq_zero_of_natDegree_lt hlt, if_neg hlt.ne'] at hc
      omega
  have da := small f A hf (by omega) hA
  have db := small g B hg (by omega) hB
  rw [df] at hA da
  rw [dg] at hB db
  -- After cancelling one factor of 2 the cross term is even.
  have cross : X^h * (B + X^t*A) = 2 * (W - A*B) := by
    apply mul_left_cancel₀ (by norm_num : (2 : ℤ[X]) ≠ 0)
    rw [hA, hB, map_ofNat, two_mul h, pow_add X h t, pow_add X (h+h) t, pow_add X h h] at eq
    linear_combination eq
  have even : (B + X^t*A).map (Int.castRingHom (ZMod 2)) = 0 := by
    have hh := congrArg (fun p : ℤ[X] => p.map (Int.castRingHom (ZMod 2))) cross
    have hz : (X : (ZMod 2)[X])^h * (B + X^t*A).map (Int.castRingHom (ZMod 2)) = 0 := by
      simpa [two] using hh
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ X_ne_zero)
  obtain ⟨C', hc⟩ := (mod2_zero_iff _).1 even
  have dc : C'.natDegree < h+t := by
    by_cases hz : C' = 0
    · rw [hz,natDegree_zero]; omega
    have hdeg := natDegree_add_le B (X^t*A)
    rw [hc, natDegree_mul (by norm_num : C (2 : ℤ) ≠ 0) hz, natDegree_C] at hdeg
    have hm : (X^t*A).natDegree ≤ ((X : ℤ[X])^t).natDegree + A.natDegree := natDegree_mul_le
    rw [natDegree_X_pow] at hm
    omega
  refine ⟨A, C', by simpa only [C_ofNat] using hA, da, dc, ?_⟩
  rw [map_ofNat] at hc
  rw [hc] at cross
  apply mul_left_cancel₀ (by norm_num : (2 : ℤ[X]) ≠ 0)
  linear_combination 2 * A * hc - cross

private lemma sh112_cancel (n e t : ℕ) (nz : n ≠ 0) (v : n.factorization 2 ≤ e)
    (x : ℤ) (div : (2:ℤ)^(e+t) ∣ x*(n:ℤ)) : (2:ℤ)^t ∣ x := by
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast] at div
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow]
  by_cases z : x.natAbs = 0
  · rw [z]; exact dvd_zero _
  change 2^(e+t) ∣ x.natAbs*n at div
  change 2^t ∣ x.natAbs
  rw [Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero z nz),
    Nat.factorization_mul z nz,Finsupp.add_apply] at div
  exact (Nat.prime_two.pow_dvd_iff_le_factorization z).mpr (by omega)

private lemma sh112_rec_val (k : ℕ) :
    (k+1).factorization 2 + (k+1).centralBinom.factorization 2 =
      1 + k.centralBinom.factorization 2 := by
  have v := congrArg (fun x : ℕ => x.factorization 2) (Nat.succ_mul_centralBinom_succ k)
  simp only [Nat.factorization_mul (show k+1 ≠ 0 by omega) (Nat.centralBinom_ne_zero _),
    Nat.factorization_mul (show 2*(2*k+1) ≠ 0 by omega) (Nat.centralBinom_ne_zero _),
    Nat.factorization_mul (by decide : 2 ≠ 0) (show 2*k+1 ≠ 0 by omega),
    Finsupp.add_apply,Nat.prime_two.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 2*k+1 by omega),add_zero] at v
  exact v

-- Keep the full valuation of the smaller binomial coefficient in the
-- induction hypothesis. It pays for the denominator in the recurrence.
private lemma sh112_central (j a b k N : ℕ) (eN : N = 2^j) (bd : k ≤ 2^a)
    (gap : a+b+1 ≤ j) :
    (2:ℤ)^(b+2+k.centralBinom.factorization 2) ∣
      ((N+k).centralBinom:ℤ) - (N.centralBinom:ℤ)*(k.centralBinom:ℤ) := by
  have dv (n : ℕ) : (2:ℤ)^(n.centralBinom.factorization 2) ∣ (n.centralBinom:ℤ) := by
    exact_mod_cast (Nat.prime_two.pow_dvd_iff_le_factorization
      (Nat.centralBinom_ne_zero n)).mpr le_rfl
  have prod : (2:ℤ)^(j+1) ∣ (N:ℤ)*(N.centralBinom:ℤ) := by
    have d : (2:ℤ) ∣ (N.centralBinom:ℤ) := Int.natCast_dvd_natCast.mpr
      (Nat.two_dvd_centralBinom_of_one_le (by rw [eN];positivity))
    have p : (2:ℤ)^j = (N:ℤ) := by rw [eN];push_cast;rfl
    rw [pow_succ,p]
    exact mul_dvd_mul dvd_rfl d
  induction k with
  | zero => simp
  | succ k ih =>
    specialize ih (by omega)
    have recval := sh112_rec_val k
    have val : (k+1).factorization 2 ≤ a := by
      by_contra! h
      have d := (Nat.prime_two.pow_dvd_iff_le_factorization
        (show k+1 ≠ 0 by omega)).mpr (show a+1 ≤ (k+1).factorization 2 by omega)
      have := Nat.le_of_dvd (show 0 < k+1 by omega) d
      have := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self a)
      omega
    have sh : (N+(k+1)).factorization 2 ≤ (k+1).factorization 2 := by
      by_contra! h
      have d := (Nat.prime_two.pow_dvd_iff_le_factorization
        (show N+(k+1) ≠ 0 by omega)).mpr h
      have p : 2^((k+1).factorization 2+1) ∣ N := by
        rw [eN]; exact pow_dvd_pow _ (by omega)
      have := (Nat.prime_two.pow_dvd_iff_le_factorization
        (show k+1 ≠ 0 by omega)).mp ((Nat.dvd_add_right p).mp d)
      omega
    apply sh112_cancel (N+(k+1)) _ _ (by omega) sh
    have recZ (m : ℕ) : ((m:ℤ)+1)*((m+1).centralBinom:ℤ) =
        2*(2*(m:ℤ)+1)*(m.centralBinom:ℤ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ m
    have id : (((N+(k+1)).centralBinom:ℤ) - (N.centralBinom:ℤ)*((k+1).centralBinom:ℤ)) *
        ((N+(k+1):ℕ):ℤ) =
        2 * (((N+k).centralBinom:ℤ) - (N.centralBinom:ℤ)*(k.centralBinom:ℤ)) *
          (2*((N+k:ℕ):ℤ)+1) +
        (N:ℤ)*(N.centralBinom:ℤ)*(4*(k.centralBinom:ℤ)-((k+1).centralBinom:ℤ)) := by
      rw [← Nat.add_assoc N k 1,Nat.cast_add (N+k) 1,Nat.cast_one]
      have r := recZ (N+k)
      rw [Nat.cast_add] at r ⊢
      linear_combination r - (N.centralBinom:ℤ) * recZ k
    rw [id]
    apply dvd_add
    · rw [show (k+1).factorization 2+(b+2+(k+1).centralBinom.factorization 2) =
          b+2+k.centralBinom.factorization 2+1 by omega,pow_succ']
      exact dvd_mul_of_dvd_left (mul_dvd_mul dvd_rfl ih) _
    · rw [mul_sub]
      apply dvd_sub
      · have d := mul_dvd_mul prod (mul_dvd_mul (dvd_refl ((2:ℤ)^2)) (dv k))
        rw [←pow_add,←pow_add] at d
        exact dvd_trans (pow_dvd_pow _ (by omega)) d
      · have d := mul_dvd_mul prod (dv (k+1))
        rw [←pow_add] at d
        exact dvd_trans (pow_dvd_pow _ (by omega)) d

theorem central_shift_mod (j a b k N : ℕ) (eN : N = 2^j) (bd : k ≤ 2^a)
    (gap : a+b+1 ≤ j) :
    (2:ℤ)^(b+2) ∣ (((N+k).centralBinom:ℤ)^2) -
      (N.centralBinom:ℤ)^2 * (k.centralBinom:ℤ)^2 := by
  rw [← mul_pow,sq_sub_sq]
  exact dvd_mul_of_dvd_right ((pow_dvd_pow _
    (Nat.le_add_right (b+2) _)).trans (sh112_central j a b k N eN bd gap)) _

-- The integral quotient retains one full central binomial factor.
private lemma sh113_bin (k : ℕ) :
    (2:ℤ)^k.centralBinom.factorization 2 ∣ ((k.centralBinom^2/(k+1) : ℕ) : ℤ) := by
  have hd := Nat.succ_dvd_centralBinom k
  have d : 2^k.centralBinom.factorization 2 ∣ k.centralBinom :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).mpr le_rfl
  rw [pow_two,Nat.mul_div_assoc _ hd]
  exact_mod_cast dvd_mul_of_dvd_left d (k.centralBinom/(k+1))

theorem catalan_shift_mod (j a b k N : ℕ) (eN : N = 2^j) (bd : k ≤ 2^(a+1))
    (gap : a+b+2 ≤ j) :
    (2:ℤ)^(b+2) ∣ ((((N+k).centralBinom^2/(N+k+1) : ℕ) : ℤ)) -
      ((N.centralBinom^2/(N+1) : ℕ) : ℤ) * ((k.centralBinom^2/(k+1) : ℕ) : ℤ) := by
  let v := k.centralBinom.factorization 2
  let Q (n : ℕ) := ((n.centralBinom^2/(n+1) : ℕ) : ℤ)
  have q (n : ℕ) : ((n.centralBinom:ℤ)^2) = Q n*((n:ℤ)+1) := by
    dsimp only [Q]
    rw [← Nat.cast_one (R:=ℤ),← Nat.cast_add,← Nat.cast_mul,
      Nat.div_mul_cancel (A115257Power.div_dvd_sq n),Nat.cast_pow]
  have lt : (k+1).factorization 2 < j := by
    by_contra! h
    have d := (Nat.prime_two.pow_dvd_iff_le_factorization (show k+1 ≠ 0 by omega)).mpr h
    have hi := Nat.le_of_dvd (show 0 < k+1 by omega) d
    have ge := Nat.pow_le_pow_right (by decide : 0 < 2) (show a+2 ≤ j by omega)
    rw [pow_add] at ge
    have : 0 < 2^a := by positivity
    norm_num at ge
    omega
  have den : (N+k+1).factorization 2 ≤ v := by
    have small : (k+1).factorization 2 ≤ v :=
      (Nat.factorization_le_iff_dvd (show k+1 ≠ 0 by omega)
        (Nat.centralBinom_ne_zero _)).mpr (Nat.succ_dvd_centralBinom k) 2
    refine le_trans ?_ small
    rw [Nat.add_assoc]
    by_contra! h
    have d := (Nat.prime_two.pow_dvd_iff_le_factorization (show N+(k+1) ≠ 0 by omega)).mpr h
    have p : 2^((k+1).factorization 2+1) ∣ N := by
      rw [eN]; exact pow_dvd_pow _ lt
    have := (Nat.prime_two.pow_dvd_iff_le_factorization
      (show k+1 ≠ 0 by omega)).mp ((Nat.dvd_add_right p).mp d)
    omega
  have main : (2:ℤ)^(v+(b+2)) ∣ ((N+k).centralBinom:ℤ)^2 -
      (N.centralBinom:ℤ)^2 * (k.centralBinom:ℤ)^2 := by
    rw [add_comm v,← mul_pow,sq_sub_sq]
    exact dvd_mul_of_dvd_right (sh112_central j (a+1) b k N eN bd (by omega)) _
  have corr : (2:ℤ)^(v+(b+2)) ∣ (Q k*(N:ℤ))*(k*Q N) := by
    have dn : (2:ℤ)^(b+2) ∣ (N:ℤ) := by
      rw [eN,Nat.cast_pow,Nat.cast_ofNat]
      exact pow_dvd_pow _ (by omega)
    rw [pow_add]
    exact dvd_mul_of_dvd_left (mul_dvd_mul (sh113_bin k) dn) _
  apply sh112_cancel _ _ _ (by omega) den
  change (2:ℤ)^(v+(b+2)) ∣ (Q (N+k)-Q N*Q k)*((N+k+1:ℕ):ℤ)
  rw [q,q,q] at main
  have eq : (Q (N+k)-Q N*Q k)*((N+k+1:ℕ):ℤ) =
      (Q (N+k)*(((N+k:ℕ):ℤ)+1)-Q N*((N:ℤ)+1)*(Q k*((k:ℤ)+1))) +
      (Q k*(N:ℤ))*(k*Q N) := by
    push_cast
    ring
  rw [eq]
  exact dvd_add main corr

theorem q_block_bound (j a b d N : ℕ) (eN : N = 2^j) (pos : 0 < d) (bd : d ≤ 2^a)
    (_hb : 2 ≤ b) (hj : a+b+2 ≤ j) :
    ∀ k : ℕ, 1 ≤ k → k ≤ N →
      (2:ℤ)^(b+2) ∣ 2^((k-1)/d) * (((N-k).centralBinom^2/(N-k+1) : ℕ) : ℤ) := by
  have digit (x : ℕ) : (Nat.digits 2 x).sum = x%2 + (Nat.digits 2 (x/2)).sum := by
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    rw [Nat.digits_def' (by decide) hx,List.sum_cons]
  have complement (t x y : ℕ) (xy : x + y + 1 = 2^t) :
      (Nat.digits 2 x).sum + (Nat.digits 2 y).sum = t := by
    induction t generalizing x y with
    | zero =>
      rw [pow_zero] at xy
      simp [show x = 0 by omega,show y = 0 by omega]
    | succ t ih =>
      rw [pow_succ] at xy
      have step := ih (x/2) (y/2) (by omega)
      rw [digit x,digit y]
      omega
  intro k hk hk'
  let q := (k-1)/d
  have limit : k-1 < 2^(a+q) := by
    calc
      _ < d*(q+1) := by
        rw [Nat.mul_succ]
        have e : d*q+(k-1)%d = k-1 := Nat.div_add_mod (k-1) d
        have := Nat.mod_lt (k-1) (show 0 < d by omega)
        omega
      _ ≤ 2^a*2^q := Nat.mul_le_mul bd (Nat.lt_two_pow_self (n := q))
      _ = _ := (pow_add _ _ _).symm
  have short := complement (a+q) (k-1) (2^(a+q)-k) (by omega)
  have both := complement j (k-1) (N-k) (by omega)
  have budget : b+2 ≤ q + (N-k).centralBinom.factorization 2 := by
    rw [A115257Valuation.central_val]
    omega
  refine dvd_trans (pow_dvd_pow (2:ℤ) budget) ?_
  rw [pow_add]
  exact mul_dvd_mul (dvd_refl _) (sh113_bin (N-k))

-- In degree i+k, isolate the term with indices (i,k). All earlier
-- coefficients of f supply one more factor of two.
private lemma pull112_coeff (M : ℤ) (f g : ℤ[X]) (i k w : ℕ)
    (early : ∀ j < i, (2:ℤ) ∣ f.coeff j)
    (above : ∀ j, i < j → j ≤ i+k → f.coeff j = 0)
    (next : ∀ j, k < j → j ≤ i+k → M ∣ 2^(w+1) * g.coeff j) :
    M ∣ 2^w * ((f*g).coeff (i+k) - f.coeff i * g.coeff k) := by
  have mem : (i,k) ∈ Finset.HasAntidiagonal.antidiagonal (i+k) := Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  rw [coeff_mul,← Finset.sum_erase_add _ _ mem]
  simp only [add_sub_cancel_right]
  rw [Finset.mul_sum]
  apply Finset.dvd_sum
  rintro ⟨j,l⟩ h
  obtain ⟨hne,eq⟩ := Finset.mem_erase.mp h
  have jl : j+l = i+k := Finset.HasAntidiagonal.mem_antidiagonal.mp eq
  rcases lt_or_ge j i with lt|ge
  · obtain ⟨a,ha⟩ := early j lt
    rw [ha,show (2:ℤ)^w*(2*a*g.coeff l) = 2^(w+1)*g.coeff l*a by ring]
    exact dvd_mul_of_dvd_left (next l (by omega) (by omega)) _
  · have gt : i < j := by
      by_contra bad
      exact hne (Prod.ext (by dsimp;omega) (by dsimp;omega))
    rw [above j gt (by omega),zero_mul,mul_zero]
    exact dvd_zero _

theorem truncate_high (d e N : ℕ) (pd : 0 < d) (M : ℤ)
    (F f g : ℤ[X]) (hf : f.Monic) (df : f.natDegree = d)
    (early : ∀ i < d, (2:ℤ) ∣ f.coeff i) (dg : g.natDegree ≤ N+e) (prod : F = f*g)
    (tail : ∀ k : ℕ, 1 ≤ k → k ≤ N → M ∣ 2^((k-1)/d) * F.coeff (d+(e+k))) :
    ∀ i, e < i → i ≤ d+e → M ∣ g.coeff i := by
  subst F
  have top : f.coeff d = 1 := by rw [← df,hf.coeff_natDegree]
  have drop (k : ℕ) (hk : N < k) : M ∣ 2^((k-1)/d) * g.coeff (e+k) := by
    rw [coeff_eq_zero_of_natDegree_lt (by omega),mul_zero]
    exact dvd_zero _
  -- At stage r, divisibility is known at every positive index above N-r.
  have run (r k : ℕ) (h : N < r+k) (hk : 1 ≤ k) :
      M ∣ 2^((k-1)/d) * g.coeff (e+k) := by
    induction r generalizing k with
    | zero => exact drop k (by omega)
    | succ r ih =>
      by_cases endp : N < k
      · exact drop k endp
      have step := pull112_coeff M f g d (e+k) ((k-1)/d) early
        (fun j hj _ => coeff_eq_zero_of_natDegree_lt (by omega)) (by
          intro j gt le
          have size : (j-e-1)/d ≤ (k-1)/d+1 := by
            rw [← Nat.add_div_right _ pd]
            exact Nat.div_le_div_right (by omega)
          rw [show g.coeff j = g.coeff (e+(j-e)) by rw [Nat.add_sub_cancel' (by omega)]]
          exact dvd_trans (ih (j-e) (by omega) (by omega))
            (mul_dvd_mul (pow_dvd_pow _ (by omega)) dvd_rfl))
      rw [top,one_mul,mul_sub] at step
      exact (dvd_sub_right (tail k hk (by omega))).mp step
  intro i hi le
  have p := run N (i-e) (by omega) (by omega)
  rwa [Nat.div_eq_of_lt (by omega : i-e-1 < d),pow_zero,one_mul,Nat.add_sub_cancel' (by omega)] at p

private lemma scaled_factor_Q (b d e : ℕ) (u : ℤ) (odd : IsCoprime ((2:ℤ)^b) u)
    (f g : ℤ[X]) (hf : f.Monic) (df : f.natDegree = d)
    (early : ∀ i < d, (2:ℤ) ∣ f.coeff i)
    (high : ∀ i, e < i → i ≤ d+e → (2:ℤ)^(b+2) ∣ g.coeff i)
    (cong : ∀ i ≤ d+e, (2:ℤ)^(b+2) ∣
      (f*g).coeff i - 4*u*(((d+e-i).centralBinom^2/(d+e-i+1) : ℕ) : ℤ)) :
    ∃ G : ℤ[X], G.Monic ∧ G.natDegree = e ∧
      ∀ i ≤ d+e, (2:ℤ)^b ∣ (f*G).coeff i - (((d+e-i).centralBinom^2/(d+e-i+1) : ℕ) : ℤ) := by
  let M := (2:ℤ)^(b+2)
  have me : M = 4*2^b := by dsimp [M];rw [pow_add];ring
  have sm : 4 ∣ M := by rw [me];exact dvd_mul_right ..
  have top : f.coeff d = 1 := by rw [←df,hf.coeff_natDegree]
  have drop (q : ℤ) (i : ℕ) (_le : i ≤ e)
      (next : ∀ j, i < j → j ≤ d+i → q ∣ g.coeff j) :
      q ∣ (f*g).coeff (d+i)-g.coeff i := by
    have a := pull112_coeff q f g d i 0 early
      (fun j hj _ => coeff_eq_zero_of_natDegree_lt (by omega)) (fun j hj hi =>
        dvd_mul_of_dvd_right (next j hj hi) _)
    rwa [pow_zero,one_mul,top,one_mul] at a
  have lead : M ∣ g.coeff e - 4*u := by
    have a := cong _ le_rfl
    rw [Nat.sub_self,show (((0:ℕ).centralBinom^2/(0+1) : ℕ) : ℤ) = 1 by decide,mul_one] at a
    have c := dvd_sub a (drop M e le_rfl high)
    rwa [show (f*g).coeff (d+e)-4*u-((f*g).coeff (d+e)-g.coeff e) = g.coeff e-4*u by ring] at c
  have all4 (k i : ℕ) (hi : e ≤ k+i) (le : i ≤ d+e) : 4 ∣ g.coeff i := by
    induction k generalizing i with
    | zero =>
      by_cases z : i = e
      · subst i
        have h := dvd_trans sm lead
        omega
      exact dvd_trans sm (high i (by omega) le)
    | succ k ih =>
      by_cases z : e < i
      · exact dvd_trans sm (high i z le)
      have a := drop 4 i (by omega) (fun j hj hi' => ih j (by omega) (by omega))
      have c := dvd_trans sm (cong (d+i) (by omega))
      have x : (4:ℤ) ∣ 4*u*(((d+e-(d+i)).centralBinom^2/(d+e-(d+i)+1) : ℕ) : ℤ) :=
        dvd_mul_of_dvd_left (dvd_mul_right ..) _
      omega
  obtain ⟨x,y,inv⟩ := odd
  let a (j : ℕ) := if j = 0 then (1:ℤ) else y*(g.coeff (e-j)/4)
  let G := ∑ i ∈ range (e+1), C (a (e-i)) * X^i
  have a0 : a 0 = 1 := if_pos rfl
  refine ⟨G,A115257Lift.monic_revInt a e a0,A115257Lift.natDegree_revInt a e a0,?_⟩
  have coeff (i : ℕ) (hi : i ≤ d+e) : M ∣ g.coeff i - 4*u*G.coeff i := by
    have q : G.coeff i = if i ≤ e then a (e-i) else 0 := A115257Lift.coeff_revInt a e i
    rw [q]
    rcases lt_trichotomy i e with lt|eq|gt
    · rw [if_pos lt.le,show a (e-i) = y*(g.coeff i/4) by
        dsimp only [a];rw [if_neg (by omega), Nat.sub_sub_self lt.le]]
      have c := all4 e i (by omega) hi
      have h : g.coeff i = 4*(g.coeff i/4) := by omega
      refine ⟨x*(g.coeff i/4),?_⟩
      rw [me]
      linear_combination h - 4*(g.coeff i/4)*inv
    · subst i;rw [if_pos le_rfl,Nat.sub_self,a0,mul_one];exact lead
    · rw [if_neg (by omega),mul_zero,sub_zero]
      exact high i gt hi
  intro i hi
  have diff : M ∣ (f*g).coeff i - 4*u*(f*G).coeff i := by
    rw [coeff_mul,coeff_mul,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    rintro ⟨j,l⟩ h
    have eq : j+l=i := Finset.HasAntidiagonal.mem_antidiagonal.mp h
    rw [show f.coeff j*g.coeff l-4*u*(f.coeff j*G.coeff l) =
      f.coeff j*(g.coeff l-4*u*G.coeff l) by ring]
    exact dvd_mul_of_dvd_right (coeff l (by omega)) _
  have sub := dvd_sub (cong i hi) diff
  apply IsCoprime.dvd_of_dvd_mul_left (show IsCoprime ((2:ℤ)^b) u from ⟨x,y,inv⟩)
  obtain ⟨w,hw⟩ := sub
  refine ⟨w,?_⟩
  apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
  rw [show (2:ℤ)^(b+2) = 4*2^b from me] at hw
  linear_combination hw

theorem truncate_factor_Q (j a b N s d : ℕ) (eN : N = 2^j) (pd : 0 < d)
    (ds : d ≤ s) (bd : d ≤ 2^a) (bs : s ≤ 2^(a+1)) (hb : 2 ≤ b) (gap : a+b+2 ≤ j)
    (f : ℤ[X]) (hf : f.Monic) (df : f.natDegree = d)
    (early : ∀ i < d, (2:ℤ) ∣ f.coeff i)
    (div : f ∣ ∑ i ∈ range (N+s+1), C ((((N+s-i).centralBinom^2/(N+s-i+1) : ℕ) : ℤ)) * X^i) :
    ∃ G : ℤ[X], G.Monic ∧ G.natDegree = s-d ∧
      ∀ i ≤ s, (2:ℤ)^b ∣ (f*G).coeff i - (((s-i).centralBinom^2/(s-i+1) : ℕ) : ℤ) := by
  let F := ∑ i ∈ range (N+s+1), C ((((N+s-i).centralBinom^2/(N+s-i+1) : ℕ) : ℤ)) * X^i
  have cf (i : ℕ) (hi : i ≤ N+s) : F.coeff i = (((N+s-i).centralBinom^2/(N+s-i+1) : ℕ) : ℤ) := by
    exact (A115257Lift.coeff_revInt (fun j => ((j.centralBinom^2/(j+1) : ℕ) : ℤ)) _ _).trans (if_pos hi)
  have degree : F.natDegree = N+s :=
    A115257Lift.natDegree_revInt (fun j => ((j.centralBinom^2/(j+1) : ℕ) : ℤ)) _ (by decide)
  obtain ⟨g,fg⟩ := div
  change F = f*g at fg
  have dg : g.natDegree ≤ N+(s-d) := by
    have ng : g ≠ 0 := by
      intro e
      rw [fg,e,mul_zero,natDegree_zero] at degree
      omega
    rw [fg,natDegree_mul hf.ne_zero ng] at degree
    omega
  have tail (k : ℕ) (pk : 1 ≤ k) (kn : k ≤ N) :
      (2:ℤ)^(b+2) ∣ 2^((k-1)/d)*F.coeff (d+(s-d+k)) := by
    rw [cf _ (by omega),show N+s-(d+(s-d+k)) = N-k by omega]
    exact q_block_bound j a b d N eN pd (by omega) hb gap k pk kn
  have high := truncate_high d (s-d) N pd _ F f g hf df early dg fg tail
  have hv : (N.centralBinom^2/(N+1)).factorization 2 = 2 := by
    rw [eN];exact A115257Power.pow2_aN_val true j (by omega)
  have dvd (k : ℕ) : (2:ℤ)^k ∣ ((N.centralBinom^2/(N+1) : ℕ) : ℤ) ↔ k ≤ 2 := by
    have ne : N.centralBinom^2/(N+1) ≠ 0 := (A115257Power.aN_pos true N).ne'
    conv_rhs => rw [← hv,← Nat.prime_two.pow_dvd_iff_le_factorization ne]
    norm_cast
  have h4 := dvd 2
  have h8 := dvd 3
  norm_num at h4 h8
  obtain ⟨u,hu⟩ := h4
  have cop : IsCoprime (2:ℤ) u := ⟨-(u/2),1,by omega⟩
  have eq : d+(s-d) = s := by omega
  have c (i : ℕ) (hi : i ≤ d+(s-d)) :
      (2:ℤ)^(b+2) ∣ (f*g).coeff i - 4*u*(((d+(s-d)-i).centralBinom^2/(d+(s-d)-i+1) : ℕ) : ℤ) := by
    rw [← fg,cf i (by omega),eq, show N+s-i=N+(s-i) by omega,show 4*u=((N.centralBinom^2/(N+1) : ℕ) : ℤ) from hu.symm]
    exact catalan_shift_mod j a b (s-i) N eN (by omega) gap
  have h := scaled_factor_Q b d (s-d) u cop.pow_left f g hf df early high c
  rwa [eq] at h

private lemma pattern_shift (r k : ℕ) (hk : k < 2^r) :
    (Nat.digits 2 (2^r+k)).sum = (Nat.digits 2 k).sum + 1 := by
  have hd (x : ℕ) :
      (Nat.digits 2 x).sum = x % 2 + (Nat.digits 2 (x/2)).sum := by
    by_cases hz : x = 0
    · simp [hz]
    rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hz), List.sum_cons]
  induction r generalizing k with
  | zero =>
    have : k = 0 := by simp at hk; omega
    rw [this, add_zero, (A115257Valuation.digit_sum_eq_one_iff _).mpr ⟨0,rfl⟩]
    simp
  | succ r ih =>
    rw [pow_succ] at hk ⊢
    have h := ih (k/2) (by omega)
    rw [hd (2^r*2+k), hd k, show (2^r*2+k)/2 = 2^r+k/2 by omega, h]
    omega

private lemma pattern_residue (n : ℕ) (z : ℤ) (hn : 0 < n)
    (w : 4*z = (n.centralBinom:ℤ)^2) :
    z % 8 = if (Nat.digits 2 n).sum = 1 then 1 else
        if (Nat.digits 2 n).sum = 2 then 4 else 0 := by
  have dv (e : ℕ) : 2^e ∣ n.centralBinom ↔ e ≤ (Nat.digits 2 n).sum := by
    rw [Nat.prime_two.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _),
      A115257Valuation.central_val]
  have h₁ := dv 1
  have h₂ := dv 2
  have h₃ := dv 3
  norm_num at h₁ h₂ h₃
  have hn' := A115257Valuation.digit_sum_pos hn
  let b := (n.centralBinom:ℤ)/8
  split_ifs with h h'
  · have hb : (n.centralBinom:ℤ) = 8*b + 2 ∨ (n.centralBinom:ℤ) = 8*b + 6 := by
      dsimp [b]; omega
    rcases hb with ha | ha <;> rw [ha] at w
    · have : z = 8*(2*b^2 + b) + 1 := by linarith
      omega
    · have : z = 8*(2*b^2 + 3*b + 1) + 1 := by linarith
      omega
  · have hb : (n.centralBinom:ℤ) = 8*b + 4 := by dsimp [b]; omega
    rw [hb] at w
    have : z = 8*(2*b^2 + 2*b) + 4 := by linarith
    omega
  · have hb : (n.centralBinom:ℤ) = 8*b := by dsimp [b]; omega
    rw [hb] at w
    have : z = 16*b^2 := by linarith
    omega

private lemma pattern_shifted (r k : ℕ) (z : ℤ) (hk : k < 2^r) (hp : 0 < k)
    (w : 4*z = ((2^r+k).centralBinom:ℤ)^2) :
    z % 8 = if (∃ t : ℕ, k = 2^t) then 4 else 0 := by
  have h := pattern_residue (2^r+k) z (by omega) w
  rw [pattern_shift r k hk] at h
  have hd := A115257Valuation.digit_sum_pos hp
  rw [← A115257Valuation.digit_sum_eq_one_iff]
  split_ifs at h ⊢ <;> omega

private lemma pattern_high (m i : ℕ) (z : ℤ)
    (w : 4*z = if i < m then ((m-i).centralBinom:ℤ)^2 else 0) :
    z % 4 = if (∃ t : ℕ, m-i = 2^t) then 1 else 0 := by
  by_cases hi : i < m
  · rw [if_pos hi] at w
    have h := pattern_residue (m-i) z (by omega) w
    simp only [A115257Valuation.digit_sum_eq_one_iff] at h
    split_ifs at h ⊢ <;> omega
  · rw [if_neg hi] at w
    have hn : ¬ ∃ t : ℕ, m-i = 2^t := by
      rintro ⟨t, ht⟩
      have : 0 < 2^t := by positivity
      omega
    rw [if_neg hn]
    omega

private lemma pattern_support (r h : ℕ) (hh : 2 ≤ h) (eh : h = 2^r) (J : ℤ[X])
    (j : ∀ i : ℕ, J.coeff i =
      if (∃ t : ℕ, 1 ≤ t ∧ t < r ∧ i + 2^t = h) then 1 else 0) :
    J.coeff 0 = 0 ∧ ∀ k : ℕ,
      (if k+1 = h then (1:ℤ) else 0) + ((if k = 0 then 1 else 0) + J.coeff k) =
        if (∃ t : ℕ, h-k = 2^t) then 1 else 0 := by
  have not_end (k : ℕ) (hk : k = 0 ∨ k+1 = h) : J.coeff k = 0 := by
    rw [j, if_neg]
    rintro ⟨t, ht, htr, ht'⟩
    have ht₁ := Nat.pow_le_pow_right (by decide : 0 < 2) ht
    have ht₂ := Nat.pow_lt_pow_right (by decide : 1 < 2) htr
    norm_num at ht₁
    omega
  refine ⟨not_end 0 (Or.inl rfl), ?_⟩
  intro k
  by_cases h0 : k = 0
  · rw [not_end k (Or.inl h0), if_neg (show k+1 ≠ h by omega), if_pos h0,
      if_pos (show ∃ t : ℕ, h-k = 2^t from ⟨r, by omega⟩)]
    norm_num
  by_cases h1 : k+1 = h
  · rw [not_end k (Or.inr h1), if_pos h1, if_neg h0,
      if_pos (show ∃ t : ℕ, h-k = 2^t from ⟨0, by simp; omega⟩)]
    norm_num
  have equiv : (∃ t : ℕ, 1 ≤ t ∧ t < r ∧ k+2^t = h) ↔ (∃ t : ℕ, h-k = 2^t) := by
    constructor
    · rintro ⟨t, -, -, ht⟩
      exact ⟨t, by rw [← ht, Nat.add_sub_cancel_left]⟩
    · rintro ⟨t, ht⟩
      have hp : 0 < 2^t := by positivity
      refine ⟨t, ?_, ?_, by omega⟩
      · by_contra! h
        have : t = 0 := by omega
        simp [this] at ht
        omega
      · by_contra! h
        have := Nat.pow_le_pow_right (by decide : 0 < 2) h
        omega
  rw [if_neg h1, if_neg h0, zero_add, zero_add, j, equiv]

private lemma pattern_lift (W P : ℤ[X]) (h : ℕ)
    (hd : ∀ i : ℕ, (if i < h then (8:ℤ) else 4) ∣ (W-P).coeff i) :
    ∃ K R : ℤ[X], W = P + 8*K + 4*X^h*R := by
  have h4 : C (4:ℤ) ∣ W-P := by
    refine (C_dvd_iff_dvd_coeff _ _).mpr ?_
    intro i
    have := hd i
    split_ifs at this <;> omega
  obtain ⟨T, ht⟩ := h4
  let K := ∑ i ∈ range h, C (T.coeff i / 2) * X^i
  have hx : X^h ∣ T - 2*K := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    have hh := hd i
    rw [if_pos hi, ht, coeff_C_mul] at hh
    have hk : K.coeff i = T.coeff i / 2 := by
      simp [K, finsetSum_coeff, hi]
    rw [coeff_sub, coeff_ofNat_mul, hk]
    omega
  obtain ⟨R, hr⟩ := hx
  refine ⟨K, R, ?_⟩
  norm_num at ht
  linear_combination ht + 4*hr

theorem square_pattern (r h : ℕ) (hr : 3 ≤ r) (eh : h = 2^r) (J : ℤ[X])
    (j : ∀ i : ℕ, J.coeff i =
      if (∃ t : ℕ, 1 ≤ t ∧ t < r ∧ i + 2^t = h) then 1 else 0)
    (W : ℤ[X]) (w : ∀ i : ℕ, 4 * W.coeff i =
      if i < 2*h+1 then (((2*h+1-i).centralBinom:ℤ)^2) else 0) :
    ∃ K R : ℤ[X], W = X + X^(2*h) + X^(h+1) * (1+J) + 4*(1+X*J) + 8*K + 4*X^h*R := by
  have hh : 2 ≤ h := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hr
    norm_num at this
    omega
  obtain ⟨j0, supJ⟩ := pattern_support r h hh eh J j
  apply pattern_lift
  intro i
  simp only [coeff_sub, coeff_add, coeff_X, coeff_X_pow, coeff_X_pow_mul', coeff_ofNat_mul,
    coeff_one]
  by_cases hi : h+1 ≤ i
  · rw [if_neg (show ¬i < h by omega), if_neg (show 1 ≠ i by omega), zero_add, if_pos hi]
    have hs := supJ (i-(h+1))
    have hw := pattern_high (2*h+1) i (W.coeff i) (w i)
    rw [show 2*h+1-i = h-(i-(h+1)) by omega, ← hs] at hw
    simp only [show i-(h+1)+1 = h ↔ i = 2*h by omega] at hw
    omega
  rw [if_neg hi, if_neg (show i ≠ 2*h by omega)]
  have hw := w i
  rw [if_pos (show i < 2*h+1 by omega)] at hw
  rcases i with _|k
  · rw [show 2*h+1-0 = 2^(r+1)+1 by rw [pow_succ]; omega] at hw
    have hz := pattern_shifted (r+1) 1 _ (by rw [pow_succ]; omega) (by decide) hw
    rw [if_pos (show ∃ t : ℕ, 1 = 2^t from ⟨0,rfl⟩)] at hz
    rw [coeff_X_mul_zero]
    norm_num [show 0 < h by omega]
    omega
  rw [coeff_X_mul]
  by_cases hk : k = 0
  · subst k
    rw [show 2*h+1-1 = 2^(r+1) by rw [pow_succ]; omega] at hw
    have hz := pattern_residue (2^(r+1)) _ (by positivity) hw
    rw [(A115257Valuation.digit_sum_eq_one_iff (2^(r+1))).mpr ⟨r+1,rfl⟩, if_pos rfl] at hz
    rw [j0]
    norm_num [show 1 < h by omega] at hz ⊢
    omega
  rw [show 2*h+1-k.succ = 2^r+(h-k) by omega] at hw
  have hz := pattern_shifted r (h-k) _ (by omega) (by omega) hw
  have hs := supJ k
  rw [if_neg hk, zero_add] at hs
  rw [if_neg (show 1 ≠ k.succ from fun e => hk (Nat.succ.inj e.symm)), if_neg (Nat.succ_ne_zero k)]
  split_ifs at hs hz ⊢ <;> omega

open A115257Valuation A115257Power in
private lemma catalan_bulk (r h k : ℕ) (hr : 3 ≤ r) (eh : h = 2^r)
    (lo : 2 ≤ k) (hi : k < h) :
    16 ∣ (h+k).centralBinom^2 / (h+k+1) := by
  apply (Nat.prime_two.pow_dvd_iff_le_factorization (aN_pos true (h+k)).ne' (k:=4)).mpr
  rw [aN_val]
  simp only [↓reduceIte]
  by_cases hv : (h+k+1).factorization 2 ≤ r
  · have hd : 2^((h+k+1).factorization 2) ∣ h := by
      exact dvd_trans (pow_dvd_pow 2 hv) (dvd_of_eq eh.symm)
    have hd' : 2^((h+k+1).factorization 2) ∣ h+k+1 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : h+k+1 ≠ 0)).mpr le_rfl
    rw [add_assoc] at hd'
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : k+1 ≠ 0)).mp
      ((Nat.dvd_add_right hd).mp hd')
    have hs : (h+k).centralBinom.factorization 2 = k.centralBinom.factorization 2 + 1 := by
      rw [central_val, central_val, eh, pattern_shift r k (by omega)]
    have hk := (Nat.prime_two.pow_dvd_iff_le_factorization
      (aN_pos true k).ne' (k:=2)).mp (aN_four_dvd_Q k lo)
    rw [aN_val] at hk
    simp only [↓reduceIte] at hk
    omega
  · have hle := (Nat.factorization_le_iff_dvd (by omega : h+k+1 ≠ 0)
      (Nat.centralBinom_ne_zero (h+k))).mpr (Nat.succ_dvd_centralBinom (h+k)) 2
    omega

open A115257Valuation A115257Power in
private lemma catalan_start (r h : ℕ) (hr : 3 ≤ r) (eh : h = 2^r) (z : ℤ)
    (w : 4*z = (((2*h+1).centralBinom^2 / (2*h+1+1) : ℕ) : ℤ)) :
    (4:ℤ) ∣ z - 2 := by
  have he : 2 ∣ h := eh.symm ▸ even_pow2 r (by omega)
  have hh : 1 < 2*h := by
    have : 0 < h := by rw [eh]; positivity
    omega
  have vd : (2*h+1+1).factorization 2 = 1 := by
    have h₁ := Nat.prime_two.dvd_iff_one_le_factorization (by omega : 2*h+1+1 ≠ 0)
    have h₂ := Nat.prime_two.pow_dvd_iff_le_factorization (k:=2) (by omega : 2*h+1+1 ≠ 0)
    norm_num at h₁ h₂
    omega
  have vc : (2*h+1).centralBinom.factorization 2 = 2 := by
    have e : 2*h = 2^(r+1) := by rw [pow_succ]; omega
    rw [central_val, e, pattern_shift (r+1) 1 (by omega),
      (digit_sum_eq_one_iff 1).mpr ⟨0,rfl⟩]
  have h₃ := Nat.prime_two.pow_dvd_iff_le_factorization (k:=3) (aN_pos true (2*h+1)).ne'
  have h₄ := Nat.prime_two.pow_dvd_iff_le_factorization (k:=4) (aN_pos true (2*h+1)).ne'
  rw [aN_val] at h₃ h₄
  norm_num [vd, vc] at h₃ h₄
  omega

open A115257Valuation A115257Power in
private lemma catalan_second (r h : ℕ) (hr : 3 ≤ r) (eh : h = 2^r) (z : ℤ)
    (w : 4*z = (((2*h).centralBinom^2 / (2*h+1) : ℕ) : ℤ)) :
    (4:ℤ) ∣ z - 1 := by
  have he : 2 ∣ h := eh.symm ▸ even_pow2 r (by omega)
  have vc : (2*h).centralBinom.factorization 2 = 1 := by
    rw [show 2*h = 2^(r+1) by rw [pow_succ]; omega, central_val_pow]
  have h₁ := Nat.prime_two.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero (2*h))
  have h₂ := Nat.prime_two.pow_dvd_iff_le_factorization (k:=2) (Nat.centralBinom_ne_zero (2*h))
  norm_num [vc] at h₁ h₂
  let d := ((2*h).centralBinom:ℤ)/4
  have hd : ((2*h).centralBinom:ℤ) = 4*d + 2 := by dsimp [d]; omega
  have hw : (4*z)*((2*h+1:ℕ):ℤ) = ((2*h).centralBinom:ℤ)^2 := by
    rw [w, ← Nat.cast_mul, Nat.div_mul_cancel (div_dvd_sq _), Nat.cast_pow]
  obtain ⟨b, hb⟩ := he
  rw [hd] at hw
  push_cast at hw
  have hcast : (h:ℤ) = 2*b := by exact_mod_cast hb
  rw [hcast] at hw
  exact ⟨d^2+d-z*b, by linarith⟩

theorem catalan_tail (r h : ℕ) (hr : 3 ≤ r) (eh : h = 2^r) (W : ℤ[X])
    (w : ∀ i : ℕ, i < 2*h → 4*W.coeff i = (((2*h+1-i).centralBinom^2 / (2*h+1-i+1) : ℕ) : ℤ)) :
    (∀ i, i < h → (4:ℤ) ∣ W.coeff i - (X+2 : ℤ[X]).coeff i) ∧ W.coeff (2*h-2) = 25 := by
  have hh : 8 ≤ h := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hr
    norm_num at this
    omega
  constructor
  · intro i hi
    have hw := w i (by omega)
    rw [coeff_add, coeff_X, ← C_ofNat (R:=ℤ) 2, coeff_C]
    by_cases hz : i = 0
    · subst i
      simpa using catalan_start r h hr eh (W.coeff 0) hw
    by_cases ho : i = 1
    · subst i
      rw [Nat.add_sub_cancel] at hw
      simpa using catalan_second r h hr eh (W.coeff 1) hw
    rw [if_neg (Ne.symm ho), if_neg hz, add_zero, sub_zero]
    rw [show 2*h+1-i = h+(h+1-i) by omega] at hw
    have hd := catalan_bulk r h (h+1-i) hr eh (by omega) (by omega)
    omega
  · have hw := w (2*h-2) (by omega)
    rw [show 2*h+1-(2*h-2) = 3 by omega,
      show (3:ℕ).centralBinom^2 / (3+1) = 100 by decide] at hw
    omega

open A115257Valuation A115257Power in
private lemma qres_val (k : ℕ) :
    (k.centralBinom^2 / (k+1)).factorization 2 =
      2 * (Nat.digits 2 k).sum - (k+1).factorization 2 := by
  simpa only [↓reduceIte, central_val] using aN_val true k

open A115257Valuation A115257Power in
private lemma qres_odd (m : ℕ) :
    ((2*m+1).centralBinom^2 / (2*m+1+1)).factorization 2 =
      (m.centralBinom^2 / (m+1)).factorization 2 + 1 := by
  have den : (2*m+1+1).factorization 2 = 1 + (m+1).factorization 2 := by
    rw [show 2*m+1+1 = 2*(m+1) by omega, Nat.factorization_mul (by decide)
      (by omega : m+1 ≠ 0), Finsupp.add_apply, Nat.prime_two.factorization_self]
  have hle := (Nat.factorization_le_iff_dvd (by omega : m+1 ≠ 0)
    (Nat.centralBinom_ne_zero m)).mpr (Nat.succ_dvd_centralBinom m) 2
  rw [central_val] at hle
  rw [qres_val, qres_val, den, Nat.digits_def' (by decide) (by omega : 0 < 2*m+1),
      List.sum_cons, show (2*m+1)/2 = m by omega]
  omega

open A115257Valuation A115257Power in
private lemma qres_min (k : ℕ) (hk : 2 ≤ k) :
    (k.centralBinom^2 / (k+1)).factorization 2 = 2 ↔ (∃ i : ℕ, k = 2^i) ∨ k = 3 := by
  by_cases he : 2 ∣ k
  · rw [qres_val, Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ k+1),
      ← digit_sum_eq_one_iff]
    omega
  by_cases h3 : k = 3
  · subst k
    exact iff_of_true (by decide +kernel) (Or.inr rfl)
  have hc := cval_ge_two_of_odd k hk he
  rw [central_val] at hc
  have hm : 2 ≤ k/2 := by omega
  have hv := (Nat.prime_two.pow_dvd_iff_le_factorization
    (aN_pos true (k/2)).ne' (k:=2)).mp (aN_four_dvd_Q (k/2) hm)
  change 2 ≤ ((k/2).centralBinom^2 / (k/2+1)).factorization 2 at hv
  have hd := qres_odd (k/2)
  rw [show 2*(k/2)+1 = k by omega] at hd
  rw [← digit_sum_eq_one_iff]
  omega

open A115257Valuation A115257Power in
private lemma qres_power (k : ℕ) (hk : 4 ≤ k) (p : ∃ i : ℕ, k = 2^i) (z : ℤ)
    (w : 4*z = ((k.centralBinom^2 / (k+1) : ℕ) : ℤ)) : z % 4 = 1 := by
  have he : 4 ∣ k := by
    obtain ⟨i, hi⟩ := p
    have hl : 2 ≤ i := by
      by_contra! h
      interval_cases i <;> norm_num at hi <;> omega
    rw [hi]
    exact pow_dvd_pow 2 hl
  have vc : k.centralBinom.factorization 2 = 1 := by
    rw [central_val, digit_sum_eq_one_iff]
    exact p
  have h₁ := Nat.prime_two.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero k)
  have h₂ := Nat.prime_two.pow_dvd_iff_le_factorization (k:=2) (Nat.centralBinom_ne_zero k)
  norm_num [vc] at h₁ h₂
  let d := (k.centralBinom:ℤ)/4
  have hd : (k.centralBinom:ℤ) = 4*d + 2 := by dsimp [d]; omega
  have hw : (4*z)*((k+1:ℕ):ℤ) = (k.centralBinom:ℤ)^2 := by
    rw [w, ← Nat.cast_mul, Nat.div_mul_cancel (div_dvd_sq _), Nat.cast_pow]
  obtain ⟨b, hb⟩ := he
  rw [hd] at hw
  push_cast at hw
  have hcast : (k:ℤ) = 4*b := by exact_mod_cast hb
  rw [hcast] at hw
  have : z = 4*(d^2+d-z*b)+1 := by linarith
  omega

open A115257Valuation A115257Power in
theorem catalan_residue (k : ℕ) (hk : 4 ≤ k) (z : ℤ)
    (w : 4*z = ((k.centralBinom^2 / (k+1) : ℕ) : ℤ)) :
    z % 4 = if (∃ i : ℕ, k = 2^i) then 1 else
      if (∃ i : ℕ, k-1 = 2^i) ∨ k = 7 then 2 else 0 := by
  by_cases p : ∃ i : ℕ, k = 2^i
  · rw [if_pos p]
    exact qres_power k hk p z w
  rw [if_neg p]
  have pos : k.centralBinom^2 / (k+1) ≠ 0 := (aN_pos true k).ne'
  have h₃ := Nat.prime_two.pow_dvd_iff_le_factorization (k:=3) pos
  have h₄ := Nat.prime_two.pow_dvd_iff_le_factorization (k:=4) pos
  norm_num only [show (2:ℕ)^3 = 8 by decide, show (2:ℕ)^4 = 16 by decide] at h₃ h₄
  by_cases he : 2 ∣ k
  · have hh := cval_ge_two_of_odd (k-1) (by omega) (by omega)
    rw [central_val] at hh
    have hn : ¬ ((∃ i : ℕ, k-1 = 2^i) ∨ k = 7) := by
      rw [← digit_sum_eq_one_iff]
      omega
    rw [if_neg hn]
    rw [← digit_sum_eq_one_iff] at p
    have hp := digit_sum_pos (by omega : 0 < k)
    rw [qres_val, Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ k+1)] at h₄
    omega
  have hm : 2 ≤ k/2 := by omega
  have hv := (Nat.prime_two.pow_dvd_iff_le_factorization (k:=2)
    (aN_pos true (k/2)).ne').mp (aN_four_dvd_Q (k/2) hm)
  change 2 ≤ ((k/2).centralBinom^2 / (k/2+1)).factorization 2 at hv
  have hd := qres_odd (k/2)
  rw [show 2*(k/2)+1 = k by omega] at hd
  have hh := qres_min (k/2) hm
  rw [← digit_sum_eq_one_iff] at hh
  rw [← digit_sum_eq_one_iff, Nat.digits_def' (by decide) (by omega : 0 < k-1),
    List.sum_cons, show (k-1)/2 = k/2 by omega, show (k-1)%2 = 0 by omega, zero_add]
  split_ifs <;> omega

open BinomialPowerTwo

theorem q_shape (d t : ℕ) (pd : 0 < d) (f g W : ℤ[X]) (hf : f.Monic) (hg : g.Monic)
    (df : f.natDegree = d) (dg : g.natDegree = d+t+1)
    (eq : f*g = X^(2*d+t)*(X+2)+4*W) :
    ∃ A D : ℤ[X], f = X^d+2*A ∧ A.natDegree < d ∧ D.natDegree ≤ d+t ∧
      W = X^d * D - X^t*(X+2)*A^2 + 2*A*D := by
  have two : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  have four : (4 : (ZMod 2)[X]) = 0 := by
    rw [show (4 : (ZMod 2)[X]) = 2*2 by norm_num, two, zero_mul]
  have red : (f*g).map (Int.castRingHom (ZMod 2)) = X^(2*d+t+1) := by
    rw [eq, pow_succ]
    simp [four, two]
  obtain ⟨rf, rg⟩ := red_eq_X_pow_of_mul hf hg red
  obtain ⟨A, hA⟩ := eq_pow_add_two rf
  obtain ⟨U, hU⟩ := eq_pow_add_two rg
  -- Subtracting the monic term removes the top coefficient.
  have small (p R : ℤ[X]) (hp : p.Monic) (hd : 0 < p.natDegree)
      (he : p = X^p.natDegree + C 2 * R) : R.natDegree < p.natDegree := by
    by_contra! hle
    have nz : R ≠ 0 := by
      intro hz
      rw [hz, natDegree_zero] at hle
      omega
    have hn : R.coeff R.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr nz
    have hc := congrArg (fun q : ℤ[X] => q.coeff R.natDegree) he
    simp only [coeff_add, coeff_X_pow, coeff_C_mul] at hc
    rcases hle.eq_or_lt with heq | hlt
    · rw [← heq, if_pos rfl, hp.coeff_natDegree] at hc
      rw [← heq] at hn
      omega
    · rw [coeff_eq_zero_of_natDegree_lt hlt, if_neg hlt.ne'] at hc
      omega
  have da := small f A hf (by omega) hA
  have du := small g U hg (by omega) hU
  rw [df] at hA da
  rw [dg] at hU du
  let B : ℤ[X] := U - X^(d+t)
  have hB : g = X^(d+t)*(X+2) + 2*B := by
    rw [hU, map_ofNat, pow_succ]
    dsimp only [B]
    ring
  have db : B.natDegree ≤ d+t := by
    apply le_trans (natDegree_sub_le ..)
    rw [natDegree_X_pow]
    omega
  -- Cancel one factor of 2 to see that the cross term is even.
  have cross : X^d * (B + X^t*(X+2)*A) = 2 * (W - A*B) := by
    apply mul_left_cancel₀ (by norm_num : (2 : ℤ[X]) ≠ 0)
    rw [hA, hB, map_ofNat, two_mul d, pow_add X d t, pow_add X (d+d) t, pow_add X d d] at eq
    linear_combination eq
  have even : (B + X^t*(X+2)*A).map (Int.castRingHom (ZMod 2)) = 0 := by
    have hh := congrArg (fun p : ℤ[X] => p.map (Int.castRingHom (ZMod 2))) cross
    have hz : (X : (ZMod 2)[X])^d *
        (B + X^t*(X+2)*A).map (Int.castRingHom (ZMod 2)) = 0 := by
      simpa [two] using hh
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ X_ne_zero)
  obtain ⟨D, hc⟩ := (mod2_zero_iff _).1 even
  have dc : D.natDegree ≤ d+t := by
    by_cases hz : D = 0
    · simp [hz]
    have hdeg := natDegree_add_le B (X^t*(X+2)*A)
    rw [hc, natDegree_mul (by norm_num : C (2 : ℤ) ≠ 0) hz, natDegree_C] at hdeg
    have hx : (X+2 : ℤ[X]).natDegree ≤ 1 := by
      rw [← C_ofNat (R := ℤ) 2]
      apply le_trans (natDegree_add_le ..)
      rw [natDegree_X, natDegree_C]
      decide
    have hm := natDegree_mul_le (p := (X : ℤ[X])^t) (q := X+2)
    rw [natDegree_X_pow] at hm
    have hk := natDegree_mul_le (p := X^t*(X+2)) (q := A)
    omega
  refine ⟨A, D, by simpa only [C_ofNat] using hA, da, dc, ?_⟩
  rw [map_ofNat] at hc
  rw [hc] at cross
  apply mul_left_cancel₀ (by norm_num : (2 : ℤ[X]) ≠ 0)
  linear_combination 2 * A * hc - cross

open A115257Lift

theorem q_reciprocal (n : ℕ) (hn : 2 ≤ n) (F : ℤ[X]) (e :
    F = ∑ i ∈ range (n+1), C (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ℤ) * X^i) :
    ∃ W : ℤ[X], F = X^(n-1)*(X+2) + 4*W ∧
      ∀ i, i < n-1 → 4*W.coeff i = (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ℤ) := by
  let a (j : ℕ) := ((j.centralBinom^2 / (j+1) : ℕ) : ℤ)
  have c (i : ℕ) : (F-X^(n-1)*(X+2)).coeff i =
      if i < n-1 then a (n-i) else 0 := by
    change F = ∑ j ∈ range (n+1), C (a (n-j)) * X^j at e
    rw [e,coeff_sub,coeff_revInt a,mul_add,← pow_succ, Nat.sub_add_cancel (by omega),
      mul_comm _ (2:ℤ[X]),← C_ofNat (R := ℤ) 2, coeff_add,coeff_X_pow,coeff_C_mul_X_pow]
    by_cases hz : i = n
    · subst i
      simp [show n ≠ n-1 by omega,show a 0 = 1 by decide]
    by_cases ho : i = n-1
    · subst i
      simp [show n-1 ≤ n by omega,show n-1 ≠ n by omega,show n-(n-1)=1 by omega,
        show a 1 = 2 by decide]
    by_cases hi : i < n-1
    · simp [hi,show i ≤ n by omega,hz,ho]
    · simp [hi,show ¬ i ≤ n by omega,hz,ho]
  have dvd : C (4:ℤ) ∣ F-X^(n-1)*(X+2) := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [c]
    split
    · dsimp [a]
      exact_mod_cast A115257Power.aN_four_dvd_Q (n-i) (by omega)
    · exact dvd_zero _
  obtain ⟨W,hw⟩ := dvd
  refine ⟨W,by rw [← C_ofNat (R := ℤ) 4,← hw]; ring,?_⟩
  intro i hi
  have ci := c i
  rw [hw,coeff_C_mul,if_pos hi] at ci
  exact ci

theorem q_gap (d t i : ℕ) (lt : i < d) (lt' : i < t+1)
    (A D W : ℤ[X]) (w : W = X^d * D - X^t*(X+2)*A^2 + 2*A*D) :
    (2:ℤ) ∣ W.coeff i := by
  rw [w,show X^d * D - X^t*(X+2)*A^2 + 2*A*D =
    X^d * D - X^(t+1)*A^2 + 2*(A*D-X^t*A^2) by rw [pow_succ];ring,
    coeff_add,coeff_sub,coeff_X_pow_mul',coeff_X_pow_mul',if_neg lt.not_ge,
    if_neg lt'.not_ge,← C_ofNat (R:=ℤ) 2,coeff_C_mul,sub_zero,zero_add]
  exact dvd_mul_right _ _

theorem q_decompose (n d : ℕ) (pd : 0 < d) (size : 2*d < n)
    (f : ℤ[X]) (hf : f.Monic) (deg : f.natDegree = d)
    (div : f ∣ ∑ i ∈ range (n+1), C (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ℤ) * X^i) :
    ∃ A D W : ℤ[X], f = X^d+2*A ∧ A.natDegree < d ∧ D.natDegree ≤ n-d-1 ∧
      W = X^d * D - X^(n-1-2*d)*(X+2)*A^2 + 2*A*D ∧
      ∀ i, i < n-1 → 4*W.coeff i = (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ℤ) := by
  let a (j : ℕ) := ((j.centralBinom^2 / (j+1) : ℕ) : ℤ)
  let F := ∑ i ∈ range (n+1), C (a (n-i)) * X^i
  have fm : F.Monic := monic_revInt a _ (by decide)
  have degree : F.natDegree = n := natDegree_revInt a _ (by decide)
  obtain ⟨g,fg⟩ := div
  change F = f*g at fg
  have hg : g.Monic := by
    have e := fm.leadingCoeff
    rw [fg,leadingCoeff_mul,hf.leadingCoeff,one_mul] at e
    exact e
  have dg : g.natDegree = d+(n-1-2*d)+1 := by
    rw [fg,natDegree_mul hf.ne_zero hg.ne_zero] at degree
    omega
  obtain ⟨W,ew,w⟩ := q_reciprocal n (by omega) F rfl
  have prod : f*g = X^(2*d+(n-1-2*d))*(X+2)+4*W := by
    rw [Nat.add_sub_of_le (by omega : 2*d ≤ n-1),← fg,ew]
  obtain ⟨A,D,eA,da,dd,eq⟩ := q_shape d (n-1-2*d) pd f g W hf hg deg dg prod
  exact ⟨A,D,W,eA,da,by omega,eq,w⟩

open BinomialPowerTwo

private lemma cancel_two_X (k : ℕ) (u : ℤ[X]) (h : X^k ∣ 2*u) : X^k ∣ u := by
  rw [X_pow_dvd_iff] at h ⊢
  intro i hi
  have t := h i hi
  rw [← C_ofNat (R := ℤ) 2, coeff_C_mul] at t
  exact (mul_eq_zero.mp t).resolve_left (by decide)

private lemma take_half (a b : ℕ) (ab : 2*a ≤ b) (u : (ZMod 2)[X])
    (h : X^b ∣ X*u^2) : X^a ∣ u := by
  rw [X_pow_dvd_iff] at h ⊢
  intro i hi
  have t := h (2*i+1) (by omega)
  rwa [coeff_X_mul,square_coeff_even] at t

private lemma vanishing_square_Q (h : ℕ) (hh : 8 ≤ h) (he : Even h)
    (ρ : ℤ[X] →+* (ZMod 2)[X]) (x : ρ X = X)
    (ker : ∀ F, ρ F = 0 ↔ (2:ℤ[X]) ∣ F)
    (surj : Function.Surjective ρ)
    (P D M Y : ℤ[X])
    (eq : (X+2)*P^2 + X^h*M + 4*Y = 2*(1+P)*D) :
    X^h ∣ ρ D := by
  have ch : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  have four : (4 : (ZMod 2)[X]) = 0 := by
    rw [show (4 : (ZMod 2)[X]) = 2*2 by norm_num,ch,zero_mul]
  have low : X^h ∣ X*(ρ P)^2 := by
    have e := congrArg ρ eq
    simp only [_root_.map_add,_root_.map_mul,_root_.map_pow,map_ofNat,x,ch,four,
      zero_mul,add_zero] at e
    exact ⟨-ρ M, by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left e⟩
  have half := take_half (h/2) h (by omega) _ low
  obtain ⟨U',eU'⟩ := half
  obtain ⟨U,rfl⟩ := surj U'
  have lift : (2:ℤ[X]) ∣ P - X^(h/2)*U := by
    rw [← ker,map_sub,_root_.map_mul,_root_.map_pow,x,eU',sub_self]
  obtain ⟨V,eV⟩ := lift
  have pe : P = X^(h/2)*U + 2*V := by linear_combination eV
  have even : h = 2*(h/2) := by rw [even_iff_two_dvd] at he; omega
  have sq : P^2 = X^h * U^2 + 4 * (X^(h/2)*U*V+V^2) := by
    rw [pe,show (X:ℤ[X])^h = (X^(h/2))^2 by rw [←pow_mul];congr 1;omega]
    ring
  rw [sq] at eq
  have dd : X^h ∣ (1+P)*D - 2*(Y+(X+2)*(X^(h/2)*U*V+V^2)) := by
    apply cancel_two_X
    exact ⟨(X+2)*U^2+M, by linear_combination -eq⟩
  obtain ⟨Z,ez⟩ := dd
  have dv : X^h ∣ (1+ρ P)*ρ D := by
    have e := congrArg ρ ez
    simp only [_root_.map_sub,_root_.map_add,_root_.map_mul,_root_.map_pow,
      map_ofNat,_root_.map_one,x,ch,zero_mul,sub_zero] at e
    exact ⟨_,e⟩
  have xp : X ∣ ρ P := dvd_trans (dvd_pow_self _ (by omega : h/2 ≠ 0)) ⟨_,eU'⟩
  have cp : IsCoprime X (1+ρ P) :=
    prime_X.irreducible.coprime_iff_not_dvd.mpr fun bad =>
      prime_X.not_isUnit (isUnit_of_dvd_one ((dvd_add_left xp).mp bad))
  exact cp.pow_left.dvd_of_dvd_mul_left dv

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/17075
-- Credit: @LDJAI for A115257Lift, BinomialPowerTwo and the central binomial valuation.
-- Credit: @dchaplinsky for the exact-factor q_middle argument.
-- For congruences, the last coefficient only needs to be odd.
private lemma gap113_middle (h : ℕ) (hh : 8 ≤ h) (he : Even h)
    (A D W : ℤ[X]) (c : ¬ (2:ℤ) ∣ W.coeff (2*h-2))
    (low : ∀ i, i < h → (4:ℤ) ∣ W.coeff i - (X+2 : ℤ[X]).coeff i)
    (w : W = X^h * D - (X+2)*A^2 + 2*A*D) : False := by
  let ρ := Polynomial.mapRingHom (Int.castRingHom (ZMod 2))
  have x : ρ X = X := Polynomial.map_X _
  have ker (p : ℤ[X]) : ρ p = 0 ↔ (2:ℤ[X]) ∣ p := by
    rw [← C_ofNat (R := ℤ) 2]
    exact mod2_zero_iff p
  have surj : Function.Surjective ρ :=
    Polynomial.map_surjective (Int.castRingHom (ZMod 2)) (ZMod.ringHom_surjective _)
  let a (i : ℕ) := (W.coeff i - (X+2:ℤ[X]).coeff i) / 4
  let Y := ∑ i ∈ range h, C (a i)*X^i
  have dy : X^h ∣ W-(X+2)-4*Y := by
    rw [X_pow_dvd_iff]
    intro i hi
    have coeff : Y.coeff i = a i := by
      simp only [Y,finsetSum_coeff,coeff_C_mul_X_pow,Finset.sum_ite_eq,mem_range,if_pos hi]
    rw [coeff_sub,coeff_sub,← C_ofNat (R := ℤ) 4,coeff_C_mul,coeff]
    exact sub_eq_zero.mpr (Int.mul_ediv_cancel' (low i hi)).symm
  obtain ⟨R,er⟩ := dy
  have e : (X+2)*(A-1)^2 + X^h*(R-D) + 4*Y = 2*(1+(A-1))*(D-(X+2)) := by
    linear_combination w - er
  have div := vanishing_square_Q h hh he ρ x ker surj _ _ _ _ e
  have ch : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  have d := X_pow_dvd_iff.mp div (h-2) (by omega)
  simp only [_root_.map_sub,_root_.map_add,map_ofNat,x,ch,add_zero,coeff_sub,
    coeff_X,if_neg (by omega : 1 ≠ h-2),sub_zero] at d
  have red := congrArg ρ w
  simp only [_root_.map_sub,_root_.map_add,_root_.map_mul,_root_.map_pow,
    map_ofNat,x,ch,zero_mul,add_zero] at red
  have v : (ρ W).coeff (2*h-2) = 0 := by
    rw [red,coeff_sub,coeff_X_pow_mul',if_pos (by omega),
      show 2*h-2-h=h-2 by omega,d,show 2*h-2 = (2*h-3)+1 by omega,coeff_X_mul,
      square_coeff_odd _ _ (by omega),sub_zero]
  change (W.map (Int.castRingHom (ZMod 2))).coeff (2*h-2) = 0 at v
  rw [coeff_map] at v
  exact c ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp v)

private lemma gap113_sorted (r h : ℕ) (hr : 4 ≤ r) (eh : h = 2^r)
    (f g : ℤ[X]) (hf : f.Monic) (hg : g.Monic) (deg : f.natDegree + g.natDegree = 2*h+1)
    (lb : 1 < f.natDegree) (ub : f.natDegree ≤ g.natDegree)
    (cong : ∀ i ≤ 2*h+1, (64:ℤ) ∣ (f*g).coeff i -
        (((2*h+1-i).centralBinom^2/(2*h+1-i+1) : ℕ) : ℤ)) : False := by
  let a (j : ℕ) := ((j.centralBinom^2 / (j+1) : ℕ) : ℤ)
  let F := ∑ i ∈ range (2*h+1+1), Polynomial.C (a (2*h+1-i)) * X^i
  have div : Polynomial.C (64:ℤ) ∣ f*g-F := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [coeff_sub, A115257Lift.coeff_revInt a]
    by_cases hi : i ≤ 2*h+1
    · rw [if_pos hi]
      exact cong i hi
    · have dd : (f*g).natDegree = 2*h+1 := by rw [natDegree_mul hf.ne_zero hg.ne_zero,deg]
      rw [if_neg hi,coeff_eq_zero_of_natDegree_lt (by omega),sub_zero]
      exact dvd_zero _
  obtain ⟨P,hP⟩ := div
  obtain ⟨W,ew,w⟩ := q_reciprocal (2*h+1) (by omega) F rfl
  rw [Nat.add_sub_cancel] at ew w
  let t := 2*h-2*f.natDegree
  have e : f*g = X^(2*f.natDegree+t)*(X+2) + 4*(W+16*P) := by
    rw [show 2*f.natDegree+t = 2*h by dsimp [t];omega]
    rw [map_ofNat,ew] at hP
    linear_combination hP
  obtain ⟨A,D,_,_,_,shape⟩ := q_shape f.natDegree t (by omega) f g (W+16*P)
    hf hg rfl (by dsimp [t];omega) e
  have hh : 8 ≤ h := by
    rw [eh]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ r by omega)
  obtain ⟨low,last⟩ := catalan_tail r h (by omega) eh W w
  have lo (i : ℕ) (hi : i < h) :
      (4:ℤ) ∣ (W+16*P).coeff i - (X+2 : ℤ[X]).coeff i := by
    rw [coeff_add,coeff_ofNat_mul]
    have := low i hi
    omega
  rcases lt_or_eq_of_le (show f.natDegree ≤ h by omega) with lt|eq
  · have ev := q_gap _ t 1 lb (by dsimp [t];omega) _ _ _ shape
    have one := lo 1 (by omega)
    rw [show (X+2:ℤ[X]).coeff 1 = 1 by rw [coeff_add,coeff_X,if_pos rfl,
      ← C_ofNat (R := ℤ) 2, coeff_C,if_neg (by decide),add_zero]] at one
    omega
  · have he : Even h := even_iff_two_dvd.mpr (by rw [eh];exact dvd_pow_self 2 (by omega))
    have odd : ¬ (2:ℤ) ∣ (W+16*P).coeff (2*h-2) := by
      rw [coeff_add,coeff_ofNat_mul,last]
      omega
    rw [eq,show t = 0 by dsimp [t];omega,pow_zero,one_mul] at shape
    exact gap113_middle h hh he A D (W+16*P) odd lo shape

theorem second_gap_Q (r h : ℕ) (hr : 4 ≤ r) (eh : h = 2^r)
    (f g : ℤ[X]) (hf : f.Monic) (hg : g.Monic) (deg : f.natDegree + g.natDegree = 2*h+1)
    (cong : ∀ i ≤ 2*h+1, (64:ℤ) ∣ (f*g).coeff i -
        (((2*h+1-i).centralBinom^2/(2*h+1-i+1) : ℕ) : ℤ)) :
    f.natDegree ≤ 1 ∨ g.natDegree ≤ 1 := by
  by_contra! hh
  rcases le_total f.natDegree g.natDegree with l|l
  · exact gap113_sorted r h hr eh f g hf hg deg hh.1 l cong
  · rw [mul_comm f g] at cong
    rw [add_comm f.natDegree g.natDegree] at deg
    exact gap113_sorted r h hr eh g f hg hf deg hh.2 l cong

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/17075
-- Credit: @LDJAI for A115257Valuation.central_val.
private lemma one113_unit (x u : ℕ) (e : x.centralBinom.factorization 2 = u) :
    ∃ b : ℤ, Odd b ∧ (x.centralBinom:ℤ) = 2^u*b := by
  have dvd (t : ℕ) : (2:ℤ)^t ∣ (x.centralBinom:ℤ) ↔ t ≤ u := by
    rw [← e,← Nat.prime_two.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero x)]
    exact_mod_cast Iff.rfl
  obtain ⟨b,hb⟩ := (dvd u).mpr le_rfl
  have ne : ¬ 2 ∣ b := by
    intro h
    have d := (dvd (u+1)).mp (by rw [hb,pow_succ]; exact mul_dvd_mul dvd_rfl h)
    omega
  exact ⟨b,⟨b/2,by omega⟩,hb⟩

private lemma one113_complement (k D i : ℕ) (eD : D = 2^k)
    (lo : 2 ≤ i) (hi : i ≤ D+1) :
    (Nat.digits 2 (D+1-i)).sum + (Nat.digits 2 (i-2)).sum = k ∧
    2*(Nat.digits 2 (i-2)).sum ≤ i-1 ∧
    (6 ≤ i → 2*(Nat.digits 2 (i-2)).sum ≤ i-3) := by
  have digit (x : ℕ) : (Nat.digits 2 x).sum = x%2 + (Nat.digits 2 (x/2)).sum := by
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    rw [Nat.digits_def' (by decide) hx,List.sum_cons]
  have complement (t x y : ℕ) (xy : x + y + 1 = 2^t) :
      (Nat.digits 2 x).sum + (Nat.digits 2 y).sum = t := by
    induction t generalizing x y with
    | zero =>
      rw [pow_zero] at xy
      simp [show x = 0 by omega,show y = 0 by omega]
    | succ t ih =>
      rw [pow_succ] at xy
      have step := ih (x/2) (y/2) (by omega)
      rw [digit x,digit y]
      omega
  refine ⟨complement _ _ _ (by omega),?_⟩
  have tight (x : ℕ) (hx : 2 ≤ x) : (Nat.digits 2 x).sum < x := by
    rw [digit]
    have := Nat.digit_sum_le 2 (x/2)
    omega
  rw [digit (i-2)]
  have := Nat.digit_sum_le 2 ((i-2)/2)
  refine ⟨by omega,fun h => ?_⟩
  have := tight ((i-2)/2) (by omega)
  omega

private lemma one113_tail (k D i : ℕ) (eD : D = 2^k)
    (lo : 3 ≤ i) (hi : i ≤ D+1) (β : ℤ) (hb : 2 ∣ β) (w : ℕ)
    (budget : w ≤ 2*k+1 ∨ (7 ≤ i ∧ w ≤ 2*k+3)) :
    (2:ℤ)^w ∣ ((((D+1-i).centralBinom^2/(D+1-i+1) : ℕ) : ℤ) * (-β)^i) := by
  have bits (x : ℕ) :
      (x+1).factorization 2 + (Nat.digits 2 (x+1)).sum = (Nat.digits 2 x).sum + 1 := by
    have f := Nat.sub_one_mul_factorization_factorial (n := x) Nat.prime_two
    have g := Nat.sub_one_mul_factorization_factorial (n := x+1) Nat.prime_two
    rw [Nat.factorial_succ,Nat.factorization_mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _),
      Finsupp.add_apply] at g
    rw [show (2:ℕ)-1 = 1 by decide,one_mul] at f g
    rw [f] at g
    have h : (x+1).factorization 2 + (x - (Nat.digits 2 x).sum) +
        (Nat.digits 2 (x+1)).sum = x + 1 := by rw [g,Nat.sub_add_cancel (Nat.digit_sum_le 2 _)]
    rw [add_right_comm] at h
    exact Nat.add_right_cancel (h.trans (show x+1 = (Nat.digits 2 x).sum + 1 +
      (x - (Nat.digits 2 x).sum) by rw [add_right_comm,Nat.add_sub_of_le (Nat.digit_sum_le 2 _)]))
  let x := D+1-i
  let Q := x.centralBinom^2/(x+1)
  have val : Q.factorization 2 = 2 * (Nat.digits 2 x).sum - (x+1).factorization 2 := by
    simpa only [↓reduceIte,A115257Valuation.central_val] using A115257Power.aN_val true x
  have limit : w ≤ Q.factorization 2 + i := by
    have d := bits x
    have r := one113_complement k D i eD (by omega) hi
    have s := one113_complement k D (i-1) eD (by omega) (by omega)
    rw [show D+1-(i-1) = x+1 by dsimp [x];omega] at s
    change (Nat.digits 2 x).sum + _ = _ ∧ _ at r
    rcases budget with h|⟨h,h'⟩
    · omega
    · have a := r.2.2 (by omega)
      have b := s.2.2 (by omega)
      omega
  have dv : (2:ℕ)^(Q.factorization 2) ∣ Q :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (show Q ≠ 0 from
      (A115257Power.aN_pos true x).ne')).mpr le_rfl
  refine dvd_trans (pow_dvd_pow (2:ℤ) limit) ?_
  rw [pow_add]
  exact mul_dvd_mul (by exact_mod_cast dv : (2:ℤ)^(Q.factorization 2) ∣ (Q:ℤ))
    (pow_dvd_pow_of_dvd (dvd_neg.mpr hb) i)

private lemma one113_coeff (n : ℕ) :
    ((n:ℤ)+1)*((n.centralBinom^2/(n+1) : ℕ):ℤ) = (n.centralBinom:ℤ)^2 := by
  exact_mod_cast Nat.mul_div_cancel' (A115257Power.div_dvd_sq n)

private lemma one113_adj (n : ℕ) :
    ((n:ℤ)+1)*((n:ℤ)+2)*(((n+1).centralBinom^2/(n+1+1) : ℕ):ℤ) =
      4*(2*(n:ℤ)+1)^2*((n.centralBinom^2/(n+1) : ℕ):ℤ) := by
  have r : ((n:ℤ)+1)*((n+1).centralBinom:ℤ) =
      2*(2*(n:ℤ)+1)*(n.centralBinom:ℤ) := by exact_mod_cast Nat.succ_mul_centralBinom_succ n
  have e := one113_coeff (n+1)
  rw [Int.natCast_add,Int.natCast_one] at e
  apply mul_left_cancel₀ (by positivity : (n:ℤ)+1 ≠ 0)
  linear_combination ((n:ℤ)+1)^2*e + (congrArg (fun z : ℤ => z^2) r) -
    4*(2*(n:ℤ)+1)^2 * one113_coeff n

private lemma one113_sq (u : ℤ) (hu : Odd u) : (u:ZMod 4)^2 = 1 := by
  obtain ⟨a,rfl⟩ := hu
  push_cast
  ring_nf
  simp [show (4:ZMod 4) = 0 by decide]

-- The first three terms after clearing their odd denominators.
set_option maxHeartbeats 600000 in
private lemma one113_head (k D : ℕ) (hk : 5 ≤ k) (eD : D = 2^k)
    (β : ℤ) (hb : 2 ∣ β)
    (P : ℤ) (eP : P = (((D+1).centralBinom^2/(D+1+1) : ℕ):ℤ)
      - β*((D.centralBinom^2/(D+1) : ℕ):ℤ)
      + β^2*(((D-1).centralBinom^2/(D-1+1) : ℕ):ℤ)) :
    ∃ M Y Z : ℤ, 4 ∣ M-1 ∧ 4 ∣ Y-1 ∧ 4 ∣ Z-1 ∧
      M*P = 4*Y*(2+6*D-β)+2*(D:ℤ)^2*Z := by
  obtain ⟨v,rfl⟩ := hb
  have d8 : (8:ℤ) ∣ (D:ℤ) := by
    exact_mod_cast (show 8 ∣ D by rw [eD]; exact pow_dvd_pow 2 (show 3 ≤ k by omega))
  obtain ⟨z,hz⟩ := d8
  let L := 4*z
  have hL : (D:ℤ) = 2*L := by dsimp [L]; omega
  have hD : 0 < D := by rw [eD]; positivity
  obtain ⟨u,hu,eu⟩ := one113_unit D 1 (by rw [eD,A115257Valuation.central_val_pow])
  have mul := one113_coeff D
  rw [eu,pow_one] at mul
  have up := one113_adj D
  have dn := one113_adj (D-1)
  rw [Nat.sub_add_cancel hD,Int.natCast_sub hD,Int.natCast_one] at dn
  let M := (2*L+1)*(L+1)*(4*L-1)^2
  let Y := u^2*(M-L*(2*L+1)^2*(L+1)*(v+1+6*L))
  let Z := u^2*(21+108*L+312*L^2+144*L^3+144*L^4)
  have l0 : (L:ZMod 4) = 0 := by
    dsimp [L]
    push_cast
    rw [show (4:ZMod 4) = 0 by decide,zero_mul]
  have mm : (M:ZMod 4) = 1 := by
    dsimp [M]
    push_cast
    rw [l0]
    decide
  refine ⟨(2*L+1)*M,Y,Z,?_,?_,?_,?_⟩
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp
    push_cast
    rw [l0,mm]
    decide
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp
    dsimp [Y]
    push_cast
    simp [l0,mm,one113_sq u hu]
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp
    dsimp [Z]
    push_cast
    rw [l0,one113_sq u hu]
    decide
  · rw [eP,Nat.sub_add_cancel hD]
    rw [hL] at mul up dn ⊢
    unfold Y Z M
    apply mul_left_cancel₀ (by decide : (8:ℤ) ≠ 0)
    linear_combination 4*(2*L+1)*(4*L-1)^2 * up
      - 8*v^2*(2*L+1)^2*(L+1)*dn
      + 8*(2*(4*L+1)^2*(4*L-1)^2 - 2*v*(2*L+1)*(L+1)*(4*L-1)^2 +
        2*L*(2*L+1)^2*(L+1)*v^2)*mul

private lemma one113_coprime (g : ℤ) (ng : ¬2 ∣ g) (k D : ℕ) (eD : D = 2^k) :
    IsCoprime (8*(D:ℤ)^2) g := by
  have cop : IsCoprime (2:ℤ) g := ⟨-(g/2),1,by omega⟩
  have m : 8*(D:ℤ)^2 = (2:ℤ)^(2*k+3) := by
    rw [eD,pow_add,mul_comm 2 k,pow_mul]
    push_cast
    ring
  rw [m]
  exact cop.pow_left

-- Divide off the power of two in the denominator before reducing the
-- remaining odd unit modulo four.
private lemma one113_term (k D i a : ℕ) (eD : D = 2^k)
    (lo : 2 ≤ i) (hi : i ≤ D+1) (v : ℤ) (hv : (v:ZMod 4) = 1)
    (b g u r : ℤ) (nz : b ≠ 0) (og : ¬2 ∣ g)
    (denom : ((D+1-i:ℕ):ℤ)+1 = b*g)
    (power : a + 2*(Nat.digits 2 (i-2)).sum = i)
    (scale : (2:ℤ)^a = 2*b*u)
    (res : (u:ZMod 4)*(-1)^i = (g:ZMod 4)*r) :
    (8:ℤ)*D^2 ∣ (((D+1-i).centralBinom^2/(D+1-i+1) : ℕ):ℤ) * (-(2*v))^i -
      2*(D:ℤ)^2*r := by
  let x := D+1-i
  let t := x.centralBinom.factorization 2
  obtain ⟨c,hc,ec⟩ := one113_unit x t rfl
  have count : t + (Nat.digits 2 (i-2)).sum = k := by
    dsimp [t,x]
    rw [A115257Valuation.central_val]
    exact (one113_complement k D i eD lo hi).1
  have pw : (2:ℤ)^(t*2+i) = (D:ℤ)^2*(2*b*u) := by
    rw [show t*2+i = k*2+a by omega,pow_add,pow_mul,scale,eD]
    push_cast
    rfl
  have eq : g * (((x.centralBinom^2 / (x+1) : ℕ):ℤ)*(-(2*v))^i) =
      2*(D:ℤ)^2*(u*c^2*(-v)^i) := by
    apply mul_left_cancel₀ nz
    rw [← mul_assoc,← denom]
    change ((x:ℤ)+1) * _ = _
    rw [← mul_assoc,one113_coeff,ec,show -(2*v) = 2*(-v) by ring,mul_pow,mul_pow,
      ← pow_mul]
    linear_combination c^2*(-v)^i*pw
  have reduce : (4:ℤ) ∣ u*c^2*(-v)^i-g*r := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp
    push_cast
    rw [hv,one113_sq c hc,mul_one,res,sub_self]
  apply (one113_coprime g og k D eD).dvd_of_dvd_mul_left
  obtain ⟨z,hz⟩ := reduce
  refine ⟨z,?_⟩
  change g*(((x.centralBinom^2/(x+1) : ℕ):ℤ)*(-(2*v))^i - _) = _
  linear_combination eq + 2*(D:ℤ)^2*hz

private lemma one113_four (k D : ℕ) (hk : 5 ≤ k) (eD : D = 2^k)
    (β : ℤ) (hβ : 8 ∣ β-2)
    (F : ℕ → ℤ)
    (ef : ∀ i, F i = (((D+1-i).centralBinom^2/(D+1-i+1) : ℕ):ℤ) * (-β)^i) :
    (8:ℤ)*D^2 ∣ F 3 + F 4 + F 5 + F 6 - 2*(D:ℤ)^2 := by
  obtain ⟨v,ev⟩ : ∃ v : ℤ, β = 2*v := ⟨β/2,by omega⟩
  have hv : (v:ZMod 4) = 1 := by
    rw [← sub_eq_zero,← Int.cast_one (R:=ZMod 4),← Int.cast_sub]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr (by omega)
  have d16 : (16:ℤ) ∣ (D:ℤ) := by
    exact_mod_cast (show 16 ∣ D by rw [eD]; exact pow_dvd_pow 2 (show 4 ≤ k by omega))
  obtain ⟨z,hz⟩ := d16
  have big : 16 ≤ D := eD.symm ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ k by omega)
  have h4 : (4:ZMod 4) = 0 := by decide
  have h8 : (8:ZMod 4) = 0 := by decide
  have h16 : (16:ZMod 4) = 0 := by decide
  have h3 := one113_term k D 3 1 eD (by decide) (by omega) v hv 1 (16*z-1) 1 1
    (by decide) (by omega) (by omega) (by decide +kernel) (by decide)
    (by push_cast;rw [h16,zero_mul];decide)
  have h4' := one113_term k D 4 2 eD (by decide) (by omega) v hv 2 (8*z-1) 1 (-1)
    (by decide) (by omega) (by omega) (by decide +kernel) (by decide)
    (by push_cast;rw [h8,zero_mul];decide)
  have h5 := one113_term k D 5 1 eD (by decide) (by omega) v hv 1 (16*z-3) 1 (-1)
    (by decide) (by omega) (by omega) (by decide +kernel) (by decide)
    (by push_cast;rw [h16,zero_mul];decide)
  have h6 := one113_term k D 6 4 eD (by decide) (by omega) v hv 4 (4*z-1) 2 2
    (by decide) (by omega) (by omega) (by decide +kernel) (by decide)
    (by push_cast;rw [h4,zero_mul];decide)
  have all := dvd_add (dvd_add (dvd_add h3 h4') h5) h6
  rw [ev] at ef
  rw [← ef 3,← ef 4,← ef 5,← ef 6] at all
  obtain ⟨w,hw⟩ := all
  exact ⟨w,by linear_combination hw⟩

set_option maxHeartbeats 600000 in
theorem one_block_Q (k D : ℕ) (hk : 5 ≤ k) (eD : D = 2^k)
    (α β : ℤ) (ha : α.natAbs < 16*D) (hb : 2 ∣ β)
    (trace : (2:ℤ)^(2*k+3) ∣ α+β-2)
    (eval : (2:ℤ)^(2*k+3) ∣
      ∑ i ∈ range (D+1+1), ((((D+1-i).centralBinom^2/(D+1-i+1) : ℕ) : ℤ) * (-β)^i)) : False := by
  let F (i : ℕ) := (((D+1-i).centralBinom^2/(D+1-i+1) : ℕ) : ℤ) * (-β)^i
  let P := F 0+F 1+F 2
  have large : 32 ≤ D := eD.symm ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have e2 : (2:ℤ)^k = D := by rw [eD];norm_cast
  have size : (2:ℤ)^(2*k+1) = 2*(D:ℤ)^2 := by rw [pow_add,mul_comm 2 k,pow_mul,e2];ring
  have size' : (2:ℤ)^(2*k+3) = 8*(D:ℤ)^2 := by rw [pow_add,mul_comm 2 k,pow_mul,e2];ring
  change (2:ℤ)^(2*k+3) ∣ ∑ i ∈ range (D+1+1), F i at eval
  obtain ⟨M,Y,Z,hM,hY,hZ,identity⟩ := one113_head k D hk eD β hb P (by
    simp only [P,F,Nat.sub_zero,pow_zero,mul_one,Nat.add_sub_cancel,pow_one,
      show D+1-2 = D-1 by omega,neg_sq]
    ring)
  have low : (2:ℤ)^(2*k+1) ∣ P := by
    have d := dvd_trans (pow_dvd_pow (2:ℤ) (show 2*k+1 ≤ 2*k+3 by omega)) eval
    rw [show D+1+1 = 3+(D-1) by omega,sum_range_add,
      sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero,zero_add] at d
    refine (dvd_add_left (show (2:ℤ)^(2*k+1) ∣ ∑ i ∈ range (D-1), F (3+i) from ?_)).mp d
    apply Finset.dvd_sum
    intro i hi
    have := mem_range.mp hi
    exact one113_tail k D _ eD (by omega) (by omega) β hb _ (Or.inl le_rfl)
  have cop : IsCoprime (2:ℤ) Y := ⟨-(Y/2),1,by omega⟩
  have div : (8:ℤ) ∣ 2+6*D-β := by
    apply (show IsCoprime ((2:ℤ)^3) Y from cop.pow_left).dvd_of_dvd_mul_left
    apply (mul_dvd_mul_iff_left (by decide : (4:ℤ) ≠ 0)).mp
    rw [← mul_assoc]
    refine dvd_trans (pow_dvd_pow (2:ℤ) (show 5 ≤ 2*k+1 by omega)) ?_
    have d := dvd_mul_of_dvd_right low M
    rw [identity] at d
    exact (dvd_add_left (dvd_mul_of_dvd_left (dvd_of_eq size) Z)).mp d
  have hβ : (8:ℤ) ∣ β-2 := by
    have d : 8 ∣ (D:ℤ) := by rw [← e2];exact pow_dvd_pow 2 (show 3 ≤ k by omega)
    omega
  have remain : (8:ℤ)*D^2 ∣ ∑ i ∈ range (D-5), F (7+i) := by
    rw [← size']
    apply Finset.dvd_sum
    intro i hi
    have := mem_range.mp hi
    exact one113_tail k D _ eD (by omega) (by omega) β hb _ (Or.inr ⟨by omega,le_rfl⟩)
  have short : (8:ℤ)*D^2 ∣ ∑ i ∈ range 7, F i := by
    have h := dvd_trans (pow_dvd_pow (2:ℤ) (show 2*k+3 ≤ 2*k+3 by omega)) eval
    rw [size',show D+1+1 = 7+(D-5) by omega,sum_range_add] at h
    exact (dvd_add_left remain).mp h
  have four := one113_four k D hk eD β hβ F (fun _ => rfl)
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,
    sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero,zero_add] at short
  change (8:ℤ)*D^2 ∣ P+F 3+F 4+F 5+F 6 at short
  have modfour : (4:ℤ)*D^2 ∣ 4*Y*(2+6*(D:ℤ)-β) := by
    obtain ⟨a,ea⟩ := short
    obtain ⟨b,eb⟩ := four
    obtain ⟨c,ec⟩ : (2:ℤ) ∣ Z+M := by omega
    refine ⟨2*M*(a-b)-c,?_⟩
    linear_combination -identity + M*ea - M*eb - 2*(D:ℤ)^2*ec
  have cp' : IsCoprime ((D:ℤ)^2) Y := by rw [← e2];exact cop.pow_left.pow_left
  have modD : (D:ℤ)^2 ∣ 2+6*(D:ℤ)-β := by
    apply cp'.dvd_of_dvd_mul_left
    rw [mul_assoc (4:ℤ) Y] at modfour
    exact (mul_dvd_mul_iff_left (by decide : (4:ℤ) ≠ 0)).mp modfour
  have align : (D:ℤ)^2 ∣ α+6*D := by
    rw [show α+6*(D:ℤ) = (α+β-2) + (2+6*(D:ℤ)-β) by ring]
    exact dvd_add (dvd_trans (by rw [size'];exact dvd_mul_left ..) trace) modD
  have wide : 32*(D:ℤ) ≤ (D:ℤ)^2 := by
    rw [sq];gcongr;exact_mod_cast large
  have exactA : α+6*D = 0 := by
    rcases lt_trichotomy (α+6*D) 0 with lt|eq|gt
    · have := Int.le_of_dvd (by omega : 0 < -(α+6*D)) (dvd_neg.mpr align)
      omega
    · exact eq
    · have := Int.le_of_dvd gt align
      omega
  have high : (8:ℤ)*D^2 ∣ 2+6*(D:ℤ)-β := by
    rw [← size',show 2+6*(D:ℤ)-β = -(α+β-2) by linarith]
    exact dvd_neg.mpr (dvd_trans (pow_dvd_pow 2 (show 2*k+3 ≤ 2*k+3 by omega)) trace)
  have head : (8:ℤ)*D^2 ∣ P-2*(D:ℤ)^2 := by
    apply (one113_coprime M (by omega) k D eD).dvd_of_dvd_mul_left
    have diff : 4 ∣ Z-M := by omega
    obtain ⟨a,ea⟩ := high
    obtain ⟨b,eb⟩ := diff
    refine ⟨4*Y*a+b,?_⟩
    linear_combination identity + 4*Y*ea + 2*(D:ℤ)^2*eb
  have bad : (8:ℤ)*D^2 ∣ 4*(D:ℤ)^2 := by
    obtain ⟨q,hq⟩ := dvd_sub short (dvd_add head four)
    exact ⟨q,by linear_combination hq⟩
  have stop : (8:ℤ) ∣ 4 := (mul_dvd_mul_iff_right (by positivity : (D:ℤ)^2 ≠ 0)).mp bad
  exact (by decide : ¬ (8:ℤ) ∣ 4) stop

private lemma linear_block_Q (k D : ℕ) (hk : 5 ≤ k) (eD : D = 2^k)
    (f g : ℤ[X]) (df : f.natDegree = D) (hf : f.Monic) (dg : g.natDegree = 1) (hg : g.Monic)
    (ha : (f.coeff (D-1)).natAbs < 16*D) (he : 2 ∣ f.coeff (D-1))
    (cong : ∀ i ≤ D+1, (2:ℤ)^(2*k+3) ∣ (f*g).coeff i - (((D+1-i).centralBinom^2/(D+1-i+1) : ℕ) : ℤ)) :
    False := by
  let β := g.coeff 0
  have eg : g = X+Polynomial.C β := hg.eq_X_add_C dg
  have pos : 1 ≤ D := by change 0 < D; rw [eD]; positivity
  have top : f.coeff D = 1 := by rw [← df,hf.coeff_natDegree]
  have trace : (2:ℤ)^(2*k+3) ∣ f.coeff (D-1) + β - 2 := by
    have e := cong D (by omega)
    rw [eg,mul_add,mul_comm f X,← pow_one (X:ℤ[X]),coeff_add,coeff_X_pow_mul',if_pos pos,
      coeff_mul_C,top,one_mul,show D+1-D = 1 by omega,show (((1:ℕ).centralBinom^2/(1+1) : ℕ) : ℤ)=2 by decide] at e
    exact e
  have hb : 2 ∣ β := by
    have := dvd_trans (dvd_pow_self (2:ℤ) (by omega : 2*k+3 ≠ 0)) trace
    omega
  apply one_block_Q k D hk eD _ β ha hb trace
  have deg : (f*g).natDegree = D+1 := by rw [natDegree_mul hf.ne_zero hg.ne_zero,df,dg]
  have z : (f*g).eval (-β) = 0 := by
    rw [eg,eval_mul,eval_add,eval_X,eval_C,neg_add_cancel,mul_zero]
  rw [eval_eq_sum_range,deg] at z
  rw [← sub_zero (∑ i ∈ range (D+1+1), (((D+1-i).centralBinom^2/(D+1-i+1) : ℕ) : ℤ) * (-β)^i),
    ← z,← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i hi
  rw [← sub_mul]
  apply dvd_mul_of_dvd_left
  rw [← neg_sub,dvd_neg]
  exact cong i (Nat.le_of_lt_succ (mem_range.mp hi))

theorem three_bit_small_Q (j k d : ℕ) (hk : 5 ≤ k) (gap : 3*k+5 ≤ j)
    (f : ℤ[X]) (hf : f.Monic) (df : f.natDegree = d) (pd : 2 ≤ d) (ds : d < 2^k+1)
    (ev : ∀ i < d, (2:ℤ) ∣ f.coeff i)
    (ha : (f.coeff (d-1)).natAbs < 16*d) :
    ¬ f ∣ ∑ i ∈ range (2^j+(2^k+1)+1),
      Polynomial.C ((((2^j+(2^k+1)-i).centralBinom^2/(2^j+(2^k+1)-i+1) : ℕ) : ℤ))*X^i := by
  intro div
  obtain ⟨G,hG,dG,c⟩ := truncate_factor_Q j k (2*k+3) _ _ d rfl (by omega) (by omega)
    (by omega) (by rw [pow_succ];omega) (by omega) (by omega) f hf df ev div
  have pow : 2^k = 2*2^(k-1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ']
  have deg : f.natDegree + G.natDegree = 2*2^(k-1)+1 := by omega
  have c64 (i : ℕ) (hi : i ≤ 2^k+1) := dvd_trans
    (show (64:ℤ) ∣ 2^(2*k+3) from pow_dvd_pow (2:ℤ) (by omega : 6 ≤ 2*k+3)) (c i hi)
  rw [pow] at c64
  have l := second_gap_Q (k-1) _ (by omega) rfl f G hf hG deg c64
  have e : d = 2^k := by omega
  rw [← e] at c
  exact linear_block_Q k d hk e f G df hf (by omega) hG ha (ev _ (by omega)) c

-- Odd squares are one modulo eight. Keep the valuation in the exponent
-- so the same estimate works for every possible denominator.
private lemma sh109_square (x b : ℕ) (nx : x ≠ 0) (v : x.factorization 2 = b) :
    (2:ℤ)^(2*b+3) ∣ (x:ℤ)^2 - (2:ℤ)^(2*b) := by
  have div := (Nat.prime_two.pow_dvd_iff_le_factorization (k:=b) nx).mpr v.ge
  obtain ⟨a,ha⟩ := div
  have odd : ¬2 ∣ a := by
    intro he
    have d : 2^(b+1) ∣ x := by rw [ha,pow_succ]; exact mul_dvd_mul dvd_rfl he
    have := (Nat.prime_two.pow_dvd_iff_le_factorization nx).mp d
    omega
  have o : (8:ℤ) ∣ (a:ℤ)^2-1 := by
    let j := (a:ℤ)/2
    have e : (a:ℤ)=2*j+1 := by dsimp [j];omega
    have t : (2:ℤ) ∣ j*(j+1) := by
      rcases (show (2:ℤ) ∣ j ∨ 2 ∣ j+1 by omega) with z|z
      · exact dvd_mul_of_dvd_left z _
      · exact dvd_mul_of_dvd_right z _
    rw [e,show (2*j+1)^2-1 = 4*(j*(j+1)) by ring]
    exact mul_dvd_mul (dvd_refl (4:ℤ)) t
  rw [ha,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow,← pow_mul,
    mul_comm b 2,pow_add,← mul_sub_one]
  exact mul_dvd_mul dvd_rfl o

private lemma sh109_cancel (b k w : ℕ) (v : (k+1).factorization 2 ≤ b) (x : ℤ)
    (div : (2:ℤ)^(b+w) ∣ x*((k+1:ℕ):ℤ)) : (2:ℤ)^w ∣ x := by
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast] at div
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow]
  by_cases z : x.natAbs = 0
  · rw [z]; exact dvd_zero _
  change 2^(b+w) ∣ x.natAbs*(k+1) at div
  change 2^w ∣ x.natAbs
  rw [Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero z (Nat.succ_ne_zero k)),
      Nat.factorization_mul z (Nat.succ_ne_zero k),Finsupp.add_apply] at div
  change k.succ.factorization 2 ≤ b at v
  exact (Nat.prime_two.pow_dvd_iff_le_factorization z).mpr (by omega)

open A115257Power A115257Valuation in
private lemma sh109_shift (r k w : ℕ) (hk : k < 2^r) (hw : w ≤ r)
    (bound : w ≤ (Nat.digits 2 k).sum+5) :
    (2:ℤ)^w ∣ ((((2^r+k).centralBinom^2 / (2^r+k+1) : ℕ) : ℤ)) -
      4*(((k.centralBinom^2 / (k+1) : ℕ) : ℤ)) := by
  let b := (Nat.digits 2 k).sum
  let n := 2^r+k
  let A (j : ℕ) := ((j.centralBinom^2 / (j+1) : ℕ) : ℤ)
  have prod (j : ℕ) : A j * ((j+1:ℕ):ℤ) = (j.centralBinom:ℤ)^2 := by
    dsimp only [A]
    rw [← Nat.cast_mul,Nat.div_mul_cancel (div_dvd_sq j),Nat.cast_pow]
  have v : k.centralBinom.factorization 2 = b := central_val k
  have v' : n.centralBinom.factorization 2 = b+1 :=
    (central_val n).trans (pattern_shift r k hk)
  have vd := (Nat.factorization_le_iff_dvd (Nat.succ_ne_zero k) (Nat.centralBinom_ne_zero k)).mpr
    (Nat.succ_dvd_centralBinom k) 2
  rw [v] at vd
  have dv : (2:ℤ)^b ∣ A n := by
    have cm : n.centralBinom ∣ n.centralBinom^2 / (n+1) := by
      refine ⟨n.centralBinom / (n+1), ?_⟩
      rw [pow_two,Nat.mul_div_assoc _ (Nat.succ_dvd_centralBinom n)]
    have cb : 2^b ∣ n.centralBinom :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mpr (by omega)
    dsimp only [A]
    exact_mod_cast cb.trans cm
  have low : (2:ℤ)^(b+w) ∣ A n*2^r := by
    rw [pow_add]
    exact mul_dvd_mul dv (pow_dvd_pow _ hw)
  have diff : (2:ℤ)^(b+w) ∣ (n.centralBinom:ℤ)^2 - 4*(k.centralBinom:ℤ)^2 := by
    have a := sh109_square _ _ (Nat.centralBinom_ne_zero n) v'
    have d := sh109_square _ _ (Nat.centralBinom_ne_zero k) v
    rw [show 2*(b+1)+3=2+(2*b+3) by omega,show 2*(b+1)=2+2*b by omega,
      pow_add (2:ℤ) 2, pow_add (2:ℤ) 2,show (2:ℤ)^2=4 by decide] at a
    have e := dvd_sub a (mul_dvd_mul (dvd_refl (4:ℤ)) d)
    rw [show (n.centralBinom:ℤ)^2 - 4*2^(2*b) - 4*((k.centralBinom:ℤ)^2-2^(2*b)) =
        (n.centralBinom:ℤ)^2-4*(k.centralBinom:ℤ)^2 by ring] at e
    rw [show (4:ℤ)=2^2 by decide, ← pow_add] at e
    exact dvd_trans (pow_dvd_pow _ (by dsimp only [b];omega)) e
  apply sh109_cancel b k w vd
  change (2:ℤ)^(b+w) ∣ (A n-4*A k)*((k+1:ℕ):ℤ)
  rw [← prod, ← prod] at diff
  have id : (A n-4*A k)*((k+1:ℕ):ℤ) =
      (A n*((n+1:ℕ):ℤ)-4*(A k*((k+1:ℕ):ℤ)))-A n*2^r := by
    dsimp only [n]
    push_cast
    ring
  rw [id]
  exact dvd_sub diff low

theorem cat_shift (r k : ℕ) (hr : 6 ≤ r) (hk : k < 2^r) (kp : 0 < k) :
    (64:ℤ) ∣ ((((2^r+k).centralBinom^2 / (2^r+k+1) : ℕ) : ℤ)) -
      4*(((k.centralBinom^2 / (k+1) : ℕ) : ℤ)) := by
  exact sh109_shift r k 6 hk hr (by have := A115257Valuation.digit_sum_pos kp;omega)

theorem cat_zero (r : ℕ) (hr : 6 ≤ r) :
    (32:ℤ) ∣ ((((2^r:ℕ).centralBinom^2 / (2^r+1) : ℕ) : ℤ)) - 4 := by
  have h := sh109_shift r 0 5 (by positivity) (by omega) (by omega)
  simpa using h

theorem small_factor_Q (h s d : ℕ) (dh : d < h) (ds : d ≤ s)
    (W A D : ℤ[X]) (weak : ∀ i < s, 2 ∣ W.coeff i) (low : ∀ i : ℕ, i+1 < s → 4 ∣ W.coeff i)
    (odd : ¬ 2 ∣ W.coeff s)
    (eq : W = X^d*D-X^(2*h+s-1-2*d)*(X+2)*A^2+2*A*D) :
    ∀ i : ℕ, i+s+1 < 2*d → 2 ∣ A.coeff i := by
  have coeff (i : ℕ) (hi : i ≤ s) :
      W.coeff i = (if d ≤ i then D.coeff (i-d) else 0) + 2*(A*D).coeff i := by
    rw [eq, mul_assoc (X^(2*h+s-1-2*d)) (X+2) (A^2), mul_assoc 2 A D, coeff_add, coeff_sub, coeff_X_pow_mul', coeff_X_pow_mul',
      coeff_ofNat_mul, if_neg (by omega : ¬2*h+s-1-2*d ≤ i), sub_zero]
  let ρ := Int.castRingHom (ZMod 2)
  have parity (P : ℤ[X]) (i : ℕ) : (P.map ρ).coeff i = 0 ↔ 2 ∣ P.coeff i := by
    rw [coeff_map]
    simpa [ρ] using ZMod.intCast_zmod_eq_zero_iff_dvd (P.coeff i) 2
  have dv : X^(s-d) ∣ D.map ρ := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [parity]
    have h₁ := coeff (i+d) (by omega)
    rw [if_pos (by omega : d ≤ i+d), Nat.add_sub_cancel] at h₁
    have h₂ := weak (i+d) (by omega)
    omega
  obtain ⟨T,ht⟩ := dv
  have cop : IsCoprime X T := by
    apply (irreducible_X.coprime_iff_not_dvd).mpr
    rw [X_dvd_iff]
    intro hz
    have he : 2 ∣ D.coeff (s-d) := by
      rw [← parity, ht, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, hz]
    have hs := coeff s le_rfl
    rw [if_pos ds] at hs
    omega
  intro i hi
  have prod : X^(s-d+(i+1)) ∣ (A*D).map ρ := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    rw [parity]
    have h₁ := coeff j (by omega)
    rw [if_neg (by omega : ¬d ≤ j)] at h₁
    have h₂ := low j (by omega)
    omega
  rw [Polynomial.map_mul, ht, mul_left_comm (A.map ρ), pow_add] at prod
  have hd : X^(i+1) ∣ A.map ρ * T :=
    (mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp prod
  have ha : X^(i+1) ∣ A.map ρ := cop.pow_left.dvd_of_dvd_mul_right hd
  exact (parity A i).mp (X_pow_dvd_iff.mp ha i (by omega))

private lemma q_first_bits (r s : ℕ) (hr : 4 ≤ r) (hs : s < 2^(r+1)) (W : ℤ[X])
    (w : ∀ i, i < 2^(r+1)+s-1 → 4*W.coeff i =
      (((2^(r+1)+s-i).centralBinom^2 / (2^(r+1)+s-i+1) : ℕ) : ℤ)) :
    (∀ i < s, 2 ∣ W.coeff i) ∧ (∀ i : ℕ, i+1 < s → 4 ∣ W.coeff i) ∧ ¬ 2 ∣ W.coeff s := by
  have hh : 16 ≤ 2^r := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have h2 := pow_succ' (2:ℕ) r
  have low (i : ℕ) (hi : i+1 < s) : 4 ∣ W.coeff i := by
    have d := catalan_bulk (r+1) (2^(r+1)) (s-i) (by omega) rfl (by omega) (by omega)
    have wi := w i (by omega)
    rw [show 2^(r+1)+s-i=2^(r+1)+(s-i) by omega] at wi
    have dv : (16:ℤ) ∣ 4*W.coeff i := by rw [wi];exact_mod_cast d
    omega
  refine ⟨?_,low,?_⟩
  · intro i hi
    by_cases sm : i+1 < s
    · exact dvd_trans (by decide : (2:ℤ) ∣ 4) (low _ sm)
    have wi := w i (by omega)
    rw [show 2^(r+1)+s-i=2*2^r+1 by omega] at wi
    have := catalan_start r _ (by omega) rfl _ wi
    omega
  · have wi := w s (by omega)
    rw [Nat.add_sub_cancel,h2] at wi
    have := catalan_second r _ (by omega) rfl _ wi
    omega

theorem q_pivot (h s d : ℕ) (size : 2*d < 2*h+s) (hd : h ≤ d) (sd : s < d)
    (W A D : ℤ[X]) (weak : ∀ i < s, 2 ∣ W.coeff i) (odd : ¬ 2 ∣ W.coeff s)
    (eq : W = X^d*D-X^(2*h+s-1-2*d)*(X+2)*A^2+2*A*D) :
    (∀ i < d-h, 2 ∣ A.coeff i) ∧ ¬ 2 ∣ A.coeff (d-h) := by
  let ρ := Int.castRingHom (ZMod 2)
  have parity (P : ℤ[X]) (i : ℕ) : 2 ∣ P.coeff i ↔ (P.map ρ).coeff i = 0 := by
    rw [coeff_map]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).symm
  have bit (i : ℕ) (hi : i ≤ d-h) :
      2 ∣ W.coeff (2*i+1+(2*h+s-1-2*d)) ↔ 2 ∣ A.coeff i := by
    have ch : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
    rw [parity,parity,eq]
    simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,
      Polynomial.map_pow,Polynomial.map_X,Polynomial.map_ofNat,ch,zero_mul,add_zero]
    rw [coeff_sub,coeff_X_pow_mul',if_neg (by omega : ¬d ≤ 2*i+1+(2*h+s-1-2*d)),
      zero_sub,neg_eq_zero,mul_assoc,coeff_X_pow_mul,coeff_X_mul,BinomialPowerTwo.square_coeff_even]
  refine ⟨fun i hi => (bit i hi.le).mp (weak _ (by omega)),?_⟩
  have p := bit (d-h) le_rfl
  rw [show 2*(d-h)+1+(2*h+s-1-2*d)=s by omega] at p
  exact fun bad => odd (p.mpr bad)

theorem q_extra_degree (r s n d : ℕ) (hr : 4 ≤ r) (hs : s < 2^(r+1)) (en : n = 2^(r+1)+s)
    (f : ℤ[X]) (hf : f.Monic) (deg : f.natDegree = d) (pd : 0 < d) (size : 2*d < n)
    (div : f ∣ ∑ i ∈ range (n+1), C (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ℤ) * X^i) :
    (d < 2^r → d ≤ s → ∀ i : ℕ, i+s+1 < 2*d → 4 ∣ f.coeff i) ∧
    (2^r ≤ d → s < d → (∀ i < d-2^r, 4 ∣ f.coeff i) ∧ ¬ 4 ∣ f.coeff (d-2^r)) := by
  obtain ⟨A,D,W,eA,_,_,eq,w⟩ := q_decompose n d pd size f hf deg div
  rw [en] at w
  obtain ⟨weak,low,odd⟩ := q_first_bits r s hr hs W w
  rw [en,pow_succ'] at eq
  have four (i : ℕ) (hi : i < d) : 4 ∣ f.coeff i ↔ 2 ∣ A.coeff i := by
    rw [eA,coeff_add,coeff_X_pow,if_neg hi.ne,coeff_ofNat_mul]
    omega
  constructor
  · intro lt ds i hi
    have result := small_factor_Q _ _ _ lt ds W A D weak low odd eq i hi
    exact (four _ (by omega)).mpr result
  · intro le sd
    rw [en,pow_succ'] at size
    obtain ⟨lo,p⟩ := q_pivot _ _ _ size le sd W A D weak odd eq
    have hpos : 0 < 2^r := by positivity
    exact ⟨fun i hi => (four _ (by omega)).mpr (lo i hi),
      fun bad => p ((four _ (by omega)).mp bad)⟩

theorem q_tail_bound (j a d N : ℕ) (eN : N = 2^j) (pos : 4 ≤ d) (bd : d ≤ 2^a)
    (hj : 2*a+4 ≤ j) :
    ∀ k : ℕ, 2 ≤ k → k ≤ N →
      (2:ℤ)^(j+3) ∣ 2^(2*(k-2)/d) * (((N-k).centralBinom^2 / (N-k+1) : ℕ) : ℤ) := by
  have digit (x : ℕ) : (Nat.digits 2 x).sum = x%2 + (Nat.digits 2 (x/2)).sum := by
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    rw [Nat.digits_def' (by decide) hx,List.sum_cons]
  have complement (t x y : ℕ) (xy : x + y + 1 = 2^t) :
      (Nat.digits 2 x).sum + (Nat.digits 2 y).sum = t := by
    induction t generalizing x y with
    | zero =>
      rw [pow_zero] at xy
      simp [show x = 0 by omega,show y = 0 by omega]
    | succ t ih =>
      rw [pow_succ] at xy
      have step := ih (x/2) (y/2) (by omega)
      rw [digit x,digit y]
      omega
  intro k hk hk'
  let q := (k-1)/d
  have limit : k-1 < 2^(a+q) := by
    calc
      _ < d*(q+1) := by
        rw [Nat.mul_succ]
        have e : d*q+(k-1)%d = k-1 := Nat.div_add_mod (k-1) d
        have := Nat.mod_lt (k-1) (show 0 < d by omega)
        omega
      _ ≤ 2^a*2^q := Nat.mul_le_mul bd (Nat.lt_two_pow_self (n := q))
      _ = _ := (pow_add _ _ _).symm
  have short := complement (a+q) (k-1) (2^(a+q)-k) (by omega)
  have both := complement j (k-1) (N-k) (by omega)
  have weight : 2*q ≤ 2*(k-2)/d+1 := by
    by_contra! h
    have low := Nat.mul_le_mul_left d (show 2*(k-2)/d+2 ≤ 2*q by omega)
    rw [Nat.mul_add,mul_left_comm d 2 q] at low
    have le : d*q ≤ k-1 := Nat.mul_div_le (k-1) d
    have e := Nat.div_add_mod (2*(k-2)) d
    have rem := Nat.mod_lt (2*(k-2)) (show 0 < d by omega)
    omega
  -- Legendre's formula at successive indices counts the bits lost to the divisor.
  have bits (x : ℕ) :
      (x+1).factorization 2 + (Nat.digits 2 (x+1)).sum = (Nat.digits 2 x).sum + 1 := by
    have f := Nat.sub_one_mul_factorization_factorial (n := x) Nat.prime_two
    have g := Nat.sub_one_mul_factorization_factorial (n := x+1) Nat.prime_two
    rw [Nat.factorial_succ,Nat.factorization_mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _),
      Finsupp.add_apply] at g
    rw [show (2:ℕ)-1 = 1 by decide,one_mul] at f g
    rw [f] at g
    have h : (x+1).factorization 2 + (x - (Nat.digits 2 x).sum) +
        (Nat.digits 2 (x+1)).sum = x + 1 := by rw [g,Nat.sub_add_cancel (Nat.digit_sum_le 2 _)]
    rw [add_right_comm] at h
    exact Nat.add_right_cancel (h.trans (show x+1 = (Nat.digits 2 x).sum + 1 +
      (x - (Nat.digits 2 x).sum) by rw [add_right_comm,Nat.add_sub_of_le (Nat.digit_sum_le 2 _)]))
  let Q := (N-k).centralBinom^2 / (N-k+1)
  have val : Q.factorization 2 =
      2 * (Nat.digits 2 (N-k)).sum - (N-k+1).factorization 2 := by
    simpa only [↓reduceIte,A115257Valuation.central_val] using
      A115257Power.aN_val true (N-k)
  have budget : j+3 ≤ 2*(k-2)/d + Q.factorization 2 := by
    have short' := complement (a+q) (k-2) (2^(a+q)-(k-1)) (by omega)
    have both' := complement j (k-2) (N-k+1) (by omega)
    have extra := A115257Valuation.digit_sum_pos (show 0 < 2^(a+q)-(k-1) by omega)
    have denom := bits (N-k)
    omega
  have dv : (2:ℕ)^(Q.factorization 2) ∣ Q :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (show Q ≠ 0 from
      (A115257Power.aN_pos true (N-k)).ne')).mpr le_rfl
  refine dvd_trans (pow_dvd_pow (2:ℤ) budget) ?_
  rw [pow_add]
  exact mul_dvd_mul (dvd_refl _) (by exact_mod_cast dv : (2:ℤ)^(Q.factorization 2) ∣ (Q:ℤ))

-- In degree d+k the penultimate coefficient of f supplies one factor
-- of two. Earlier coefficients supply two factors of two.
private lemma pull110_step (d k : ℕ) (pd : 4 ≤ d) (hk : 2 ≤ k) (M : ℤ)
    (f g : ℤ[X]) (hf : f.Monic) (df : f.natDegree = d)
    (even : ∀ i < d, (2:ℤ) ∣ f.coeff i)
    (early : ∀ i : ℕ, i+1 < d → (4:ℤ) ∣ f.coeff i)
    (next : ∀ j, k < j → M ∣ 2^(2*(j-2)/d) * g.coeff j) :
    M ∣ 2^(2*(k-2)/d) * ((f*g).coeff (d+k) - g.coeff k) := by
  have top : f.coeff d = 1 := by rw [← df,hf.coeff_natDegree]
  have pos : 0 < d := by omega
  have mem : (d,k) ∈ Finset.HasAntidiagonal.antidiagonal (d+k) :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  rw [coeff_mul,← Finset.sum_erase_add _ _ mem]
  simp only [top,one_mul,add_sub_cancel_right]
  rw [Finset.mul_sum]
  apply Finset.dvd_sum
  rintro ⟨i,j⟩ h
  obtain ⟨hne,eq⟩ := Finset.mem_erase.mp h
  have ij : i+j = d+k := Finset.HasAntidiagonal.mem_antidiagonal.mp eq
  by_cases high : d < i
  · rw [coeff_eq_zero_of_natDegree_lt (show f.natDegree < i by omega),zero_mul,mul_zero]
    exact dvd_zero _
  have lt : i < d := by
    by_contra bad
    exact hne (Prod.ext (by dsimp;omega) (by dsimp;omega))
  have lift (a : ℕ) (size : 2*(j-2)/d ≤ 2*(k-2)/d + a) (ha : (2:ℤ)^a ∣ f.coeff i) :
      M ∣ 2^(2*(k-2)/d) * (f.coeff i * g.coeff j) := by
    obtain ⟨b,hb⟩ := ha
    rw [hb,show (2:ℤ)^(2*(k-2)/d)*(2^a*b*g.coeff j) =
      2^(2*(k-2)/d+a)*g.coeff j*b by rw [pow_add];ring]
    exact dvd_mul_of_dvd_left ((next j (by omega)).trans (mul_dvd_mul
      (pow_dvd_pow _ size) dvd_rfl)) _
  by_cases small : i+1 < d
  · refine lift 2 ?_ (early i small)
    rw [show 2*(k-2)/d+2 = 2*(k-2)/d+1+1 by omega,← Nat.add_div_right _ pos,
      ← Nat.add_div_right _ pos]
    exact Nat.div_le_div_right (by omega)
  · refine lift 1 ?_ (even i lt)
    rw [← Nat.add_div_right _ pos]
    exact Nat.div_le_div_right (by omega)

theorem q_pullback (d N : ℕ) (pd : 4 ≤ d) (M : ℤ) (F f g : ℤ[X]) (hf : f.Monic)
    (df : f.natDegree = d) (even : ∀ i < d, (2:ℤ) ∣ f.coeff i)
    (early : ∀ i : ℕ, i+1 < d → (4:ℤ) ∣ f.coeff i)
    (dg : g.natDegree ≤ N) (prod : F = f*g)
    (tail : ∀ k : ℕ, 2 ≤ k → k ≤ N → M ∣ 2^(2*(k-2)/d) * F.coeff (d+k)) :
    (M ∣ F.coeff (d+1)-g.coeff 1) ∧ (∀ i : ℕ, 1 ≤ i → i ≤ d →
      M ∣ F.coeff i - f.coeff i*g.coeff 0 - f.coeff (i-1)*g.coeff 1) := by
  subst F
  have drop (k : ℕ) (hk : N < k) : M ∣ 2^(2*(k-2)/d) * g.coeff k := by
    rw [coeff_eq_zero_of_natDegree_lt (dg.trans_lt hk),mul_zero]
    exact dvd_zero _
  have run (r k : ℕ) (h : N < r+k) (hk : 2 ≤ k) :
      M ∣ 2^(2*(k-2)/d) * g.coeff k := by
    induction r generalizing k with
    | zero => exact drop k (by omega)
    | succ r ih =>
      by_cases endp : N < k
      · exact drop k endp
      have step := pull110_step d k pd hk M f g hf df even early
        (fun j hj => ih j (by omega) (by omega))
      rw [mul_sub] at step
      exact (dvd_sub_right (tail k hk (by omega))).mp step
  have near (j : ℕ) (hj : 2 ≤ j) (le : j ≤ d+1) : M ∣ 2*g.coeff j := by
    have size : 2*(j-2)/d < 2 := (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr (by omega)
    have pow : (2:ℤ)^(2*(j-2)/d) ∣ 2^1 := pow_dvd_pow _ (by omega)
    rw [pow_one] at pow
    exact (run N j (by omega) hj).trans (mul_dvd_mul pow dvd_rfl)
  have low (i : ℕ) (hi : 1 ≤ i) (le : i ≤ d+1) :
      M ∣ (f*g).coeff i - f.coeff i*g.coeff 0 - f.coeff (i-1)*g.coeff 1 := by
    have mem : (i,0) ∈ Finset.HasAntidiagonal.antidiagonal i :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
    have mem' : (i-1,1) ∈ (Finset.HasAntidiagonal.antidiagonal i).erase (i,0) := by
      exact Finset.mem_erase.mpr ⟨by simp,Finset.HasAntidiagonal.mem_antidiagonal.mpr
        (by dsimp;omega)⟩
    rw [coeff_mul,← Finset.sum_erase_add _ _ mem,← Finset.sum_erase_add _ _ mem']
    simp only [add_sub_cancel_right]
    apply Finset.dvd_sum
    rintro ⟨a,b⟩ h
    obtain ⟨ne1,h'⟩ := Finset.mem_erase.mp h
    obtain ⟨ne0,eq⟩ := Finset.mem_erase.mp h'
    have ab : a+b = i := Finset.HasAntidiagonal.mem_antidiagonal.mp eq
    simp only [ne_eq,Prod.mk.injEq] at ne0 ne1
    have hb : 2 ≤ b := by omega
    obtain ⟨c,hc⟩ := even a (by omega)
    rw [hc,show (2:ℤ)*c*g.coeff b = 2*g.coeff b*c by ring]
    exact dvd_mul_of_dvd_left (near b hb (by omega)) _
  refine ⟨?_,fun i hi le => low i hi (by omega)⟩
  have v := low (d+1) (by omega) le_rfl
  have top : f.coeff d = 1 := by rw [← df,hf.coeff_natDegree]
  simpa only [coeff_eq_zero_of_natDegree_lt (show f.natDegree < d+1 by omega),
    Nat.add_sub_cancel,top,zero_mul,sub_zero,one_mul] using v

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/17075
-- Credit: @LDJAI for A115257Power.div_dvd_sq.
-- Clearing the odd part of the denominator pins down the trace modulo 2*N.
private lemma q110_trace (j d N : ℕ) (eN : N = 2^j) (hj : 6 ≤ j) (size : 16*d+2 < N)
    (α : ℤ) (bound : α.natAbs < 16*d)
    (cong : 8*(N:ℤ) ∣ (((N+1).centralBinom^2 / (N+1+1) : ℕ) : ℤ) -
      α*((N.centralBinom^2 / (N+1) : ℕ) : ℤ)) : False := by
  let A (k : ℕ) := ((k.centralBinom^2 / (k+1) : ℕ) : ℤ)
  change 8*(N:ℤ) ∣ A (N+1) - α*A N at cong
  have prod (k : ℕ) : A k * ((k:ℤ)+1) = (k.centralBinom:ℤ)^2 := by
    dsimp only [A]
    rw [← Nat.cast_one (R:=ℤ),← Nat.cast_add,← Nat.cast_mul,
      Nat.div_mul_cancel (A115257Power.div_dvd_sq k),Nat.cast_pow]
  have next : ((N:ℤ)+1)*((N:ℤ)+2)*A (N+1) = 4*(2*(N:ℤ)+1)^2*A N := by
    have rec' : ((N:ℤ)+1)*((N+1).centralBinom:ℤ) =
        2*(2*(N:ℤ)+1)*(N.centralBinom:ℤ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ N
    have h := prod (N+1)
    rw [Nat.cast_add,Nat.cast_one] at h
    apply mul_left_cancel₀ (by positivity : ((N:ℤ)+1) ≠ 0)
    linear_combination ((N:ℤ)+1)^2 * h + congrArg (fun z : ℤ => z^2) rec' -
      4*(2*(N:ℤ)+1)^2 * prod N
  have d4 : (4:ℤ) ∣ (N:ℤ) := by
    have d : 4 ∣ N := by rw [eN]; exact pow_dvd_pow 2 (show 2 ≤ j by omega)
    exact_mod_cast d
  obtain ⟨l,hl⟩ := d4
  let U := ((N:ℤ)+1)*(2*l+1)
  have twice : 2*U = ((N:ℤ)+1)*((N:ℤ)+2) := by dsimp [U];rw [hl];ring
  have core : U*A (N+1) = 2*(2*(N:ℤ)+1)^2*A N := by
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    rw [← mul_assoc,twice,next]
    ring
  have cq : (32:ℤ) ∣ A N - 4 := by rw [eN]; exact cat_zero j hj
  obtain ⟨z,hz⟩ := cq
  have norm : A N = 4*(1+8*z) := by omega
  have power : 2*(N:ℤ) = 2^(j+1) := by rw [eN,pow_succ'];push_cast;rfl
  have red : 2*(N:ℤ) ∣ 2*(2*(N:ℤ)+1)^2 - α*U := by
    have odd : IsCoprime (2:ℤ) (1+8*z) := ⟨-4*z,1,by ring⟩
    have cop : IsCoprime (2*(N:ℤ)) (1+8*z) := by rw [power];exact odd.pow_left
    apply cop.dvd_of_dvd_mul_left
    obtain ⟨q,hq⟩ := cong
    refine ⟨U*q,?_⟩
    apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
    rw [norm] at core hq
    linear_combination U*hq-core
  have correction : 2*(N:ℤ) ∣ U*((N:ℤ)+2)-2*(2*(N:ℤ)+1)^2 := by
    refine ⟨4*l^2-11*l-2,?_⟩
    dsimp only [U]
    rw [hl]
    ring
  have forced : 2*(N:ℤ) ∣ (N:ℤ)+2-α := by
    have odd : IsCoprime (2:ℤ) U := by
      refine ⟨-(4*l^2+3*l),1,?_⟩
      dsimp only [U]
      rw [hl]
      ring
    have cop : IsCoprime (2*(N:ℤ)) U := by rw [power]; exact odd.pow_left
    apply cop.dvd_of_dvd_mul_left
    rw [show U*((N:ℤ)+2-α) = (U*((N:ℤ)+2)-2*(2*(N:ℤ)+1)^2) +
      (2*(2*(N:ℤ)+1)^2-α*U) by ring]
    exact dvd_add correction red
  have := Int.le_of_dvd (by omega : 0 < (N:ℤ)+2-α) forced
  omega

-- Two adjacent coefficients determine the same residue modulo eight
-- after removing their common factor of four.
private lemma q110_adj_residue (a b g y x z : ℤ)
    (gy : (32:ℤ) ∣ g-4) (dy : (32:ℤ) ∣ y)
    (ha : (32:ℤ) ∣ a-4*b) (rel : (32:ℤ) ∣ a-x*g-z*y) : (8:ℤ) ∣ x-b := by
  have zy := dvd_mul_of_dvd_right dy z
  have xg := dvd_mul_of_dvd_right gy x
  rw [mul_sub] at xg
  omega

private lemma q110_cancel (j N : ℕ) (eN : N = 2^j) (hj : 6 ≤ j)
    (α β γ g y : ℤ)
    (p : 8*(N:ℤ) ∣ (((N-1).centralBinom^2/(N-1+1) : ℕ) : ℤ)-y)
    (q : 8*(N:ℤ) ∣ ((N.centralBinom^2/(N+1) : ℕ) : ℤ)-g-α*y)
    (r : 8*(N:ℤ) ∣ (((N+1).centralBinom^2/(N+1+1) : ℕ) : ℤ)-α*g-β*y)
    (t : 8*(N:ℤ) ∣ (((N+2).centralBinom^2/(N+2+1) : ℕ) : ℤ)-β*g-γ*y) :
    8*(N:ℤ) ∣ (((N+1).centralBinom^2/(N+1+1) : ℕ) : ℤ) -
      α*((N.centralBinom^2/(N+1) : ℕ) : ℤ) := by
  let A (k : ℕ) := ((k.centralBinom^2 / (k+1) : ℕ) : ℤ)
  change 8*(N:ℤ) ∣ A (N-1)-y at p
  change 8*(N:ℤ) ∣ A N-g-α*y at q
  change 8*(N:ℤ) ∣ A (N+1)-α*g-β*y at r
  change 8*(N:ℤ) ∣ A (N+2)-β*g-γ*y at t
  change 8*(N:ℤ) ∣ A (N+1)-α*A N
  have large : 64 ≤ N := by rw [eN]; exact Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have prev (k : ℕ) : ((k+1:ℕ):ℤ) ∣ A k := by
    have d := Nat.succ_dvd_centralBinom k
    have h : k+1 ∣ k.centralBinom^2 / (k+1) := by
      rw [pow_two,Nat.mul_div_assoc _ d]
      exact dvd_mul_of_dvd_left d _
    exact Int.natCast_dvd_natCast.mpr h
  have ny : (N:ℤ) ∣ y := by
    have d := prev (N-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ N)] at d
    exact (dvd_sub_right d).mp (dvd_trans (dvd_mul_left _ _) p)
  have dn : (32:ℤ) ∣ (N:ℤ) := by
    apply Int.natCast_dvd_natCast.mpr
    rw [eN]
    exact pow_dvd_pow 2 (show 5 ≤ j by omega)
  have dm : (32:ℤ) ∣ 8*(N:ℤ) := dvd_mul_of_dvd_right dn _
  have dy := dn.trans ny
  have zero : (32:ℤ) ∣ A N-4 := by rw [eN]; exact cat_zero j hj
  have one : (64:ℤ) ∣ A (N+1)-4*2 := by
    rw [eN]
    exact cat_shift j 1 hj (by omega) (by decide)
  have two : (64:ℤ) ∣ A (N+2)-4*12 := by
    rw [eN]
    exact cat_shift j 2 hj (by omega) (by decide)
  have dg : (32:ℤ) ∣ g-4 := by
    have := dm.trans q
    have := dvd_mul_of_dvd_right dy α
    omega
  have da := q110_adj_residue (A (N+1)) 2 g y α β dg dy (by omega) (dm.trans r)
  have db := q110_adj_residue (A (N+2)) 4 g y β γ dg dy (by omega) (dm.trans t)
  have gap : (8:ℤ) ∣ β-α^2 := by
    rw [show β-α^2 = (β-4)-(α-2)*(α+2) by ring]
    exact dvd_sub db (dvd_mul_of_dvd_left da _)
  rw [show A (N+1)-α*A N = (A (N+1)-α*g-β*y) - α*(A N-g-α*y) + (β-α^2)*y by ring]
  exact dvd_add (dvd_sub r (dvd_mul_of_dvd_right q _)) (mul_dvd_mul gap ny)

theorem q_exclude_full_offset (j a d N : ℕ) (eN : N = 2^j) (pos : 4 ≤ d)
    (bd : d ≤ 2^a) (hj : 2*a+4 ≤ j) (size : 16*d+2 < N)
    (f : ℤ[X]) (hf : f.Monic) (df : f.natDegree = d)
    (even : ∀ i < d, (2:ℤ) ∣ f.coeff i)
    (early : ∀ i : ℕ, i+1 < d → (4:ℤ) ∣ f.coeff i)
    (bound : (f.coeff (d-1)).natAbs < 16*d) :
    ¬ f ∣ ∑ i ∈ range (N+d+1), C ((((N+d-i).centralBinom^2/(N+d-i+1) : ℕ) : ℤ)) * X^i := by
  let F := ∑ i ∈ range (N+d+1), C ((((N+d-i).centralBinom^2/(N+d-i+1) : ℕ) : ℤ)) * X^i
  have cf (i : ℕ) (hi : i ≤ N+d) : F.coeff i = (((N+d-i).centralBinom^2/(N+d-i+1) : ℕ) : ℤ) := by
    exact (A115257Lift.coeff_revInt (fun j => ((j.centralBinom^2/(j+1) : ℕ) : ℤ)) _ _).trans (if_pos hi)
  have degree : F.natDegree = N+d :=
    A115257Lift.natDegree_revInt (fun j => ((j.centralBinom^2/(j+1) : ℕ) : ℤ)) _ (by decide)
  rintro ⟨g,fg⟩
  change F = f*g at fg
  have dg : g.natDegree ≤ N := by
    have ng : g ≠ 0 := by
      intro e
      rw [fg,e,mul_zero,natDegree_zero] at degree
      omega
    rw [fg,natDegree_mul hf.ne_zero ng] at degree
    omega
  have tail (k : ℕ) (pk : 2 ≤ k) (kn : k ≤ N) :
      (2:ℤ)^(j+3) ∣ 2^(2*(k-2)/d) * F.coeff (d+k) := by
    rw [cf _ (by omega),show N+d-(d+k)=N-k by omega]
    exact q_tail_bound j a d N eN pos bd hj k pk kn
  obtain ⟨p,h⟩ := q_pullback d N pos _ F f g hf df even early dg fg tail
  have q := h d (by omega) le_rfl
  have r := h (d-1) (by omega) (by omega)
  have t := h (d-2) (by omega) (by omega)
  have m : (2:ℤ)^(j+3) = 8*N := by rw [eN,pow_add];push_cast;ring
  rw [m,cf _ (by omega),show N+d-(d+1) = N-1 by omega] at p
  rw [m,cf _ (by omega),Nat.add_sub_cancel,← df,hf.coeff_natDegree,one_mul,df] at q
  rw [m,cf _ (by omega),show N+d-(d-1) = N+1 by omega, Nat.sub_sub] at r
  rw [m,cf _ (by omega),show N+d-(d-2) = N+2 by omega] at t
  have aa : 2 ≤ a := by
    by_contra! h
    interval_cases a <;> norm_num at bd <;> omega
  exact q110_trace j d N eN (by omega) size _ bound
    (q110_cancel j N eN (by omega) _ _ _ _ _ p q r t)
lemma box_trace (d : ℕ) (pd : 0 < d) (f : ℤ[X])
    (box : ∀ i < d, (f.coeff i).natAbs < d.choose i * 16^(d-i)) :
    (f.coeff (d-1)).natAbs < 16*d := by
  have h := box (d-1) (by omega)
  rw [Nat.choose_symm (by omega : 1 ≤ d),Nat.choose_one_right,show d-(d-1)=1 by omega,
    pow_one,mul_comm d] at h
  exact h

lemma trace_size_Q (j a d : ℕ) (pd : 4 ≤ d) (bd : d ≤ 2^a)
    (hj : 2*a+4 ≤ j) : 16*d+2 < 2^j := by
  have aa : 2 ≤ a := by
    by_contra! h
    interval_cases a <;> norm_num at bd <;> omega
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show a+5 ≤ j by omega)
  rw [pow_add] at h
  omega

theorem q_exact_degree113 (j s : ℕ) (ps : 4 ≤ s) (gap : 2*Nat.clog 2 s + 4 ≤ j)
    (f : ℤ[X]) (hf : f.Monic) (df : f.natDegree = s)
    (ev : ∀ i < s, (2:ℤ) ∣ f.coeff i) (ha : (f.coeff (s-1)).natAbs < 16*s) :
    ¬ f ∣ ∑ i ∈ range (2^j+s+1), Polynomial.C (((2^j+s-i).centralBinom^2 /
      (2^j+s-i+1) : ℕ) : ℤ)*X^i := by
  have bd := Nat.le_pow_clog (by decide : 1 < 2) s
  have size := trace_size_Q j _ s ps bd gap
  intro div
  refine q_exclude_full_offset j _ s _ rfl ps bd gap size f hf df ev ?_ ha div
  cases j with
  | zero => omega
  | succ r =>
    have hr : 4 ≤ r := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show r+1 ≤ 4 by omega)
      omega
    have low : s < 2^r := by rw [pow_succ] at size; omega
    have early := (q_extra_degree r s _ s hr (by omega) rfl f hf df (by omega)
      (by omega) div).1 low le_rfl
    exact fun i hi => early i (by omega)

private lemma cat109_basic (n : ℕ) (V : ℕ → ℤ) (v1 : (16:ℤ) ∣ V 1)
    (recV : ∀ j, 2 ≤ j → j ≤ n → (64:ℤ) ∣
      4*(V j + 2*V (j-1))-((j.centralBinom^2/(j+1) : ℕ) : ℤ))
    (j : ℕ) (hj : 0 < j) (jn : j ≤ n) :
    (4:ℤ) ∣ V j - ((if ∃ i : ℕ, j = 2^i then 1 else 0) +
      (if j = 1 then -1 else 0) + (if j = 2 then 2 else 0) +
      (if j = 3 then 3 else 0) + (if j = 4 then 2 else 0) +
      (if j = 7 then 2 else 0)) := by
  by_cases small : j ≤ 4
  · have step2 (h : 2 ≤ n) : V 2 % 4 = 3 := by
      have e : (64:ℤ) ∣ 4*(V 2+2*V 1)-12 := recV 2 le_rfl h
      omega
    have step3 (h : 3 ≤ n) : V 3 % 4 = 3 := by
      have e : (64:ℤ) ∣ 4*(V 3+2*V 2)-100 := recV 3 (by decide) h
      have := step2 (by omega)
      omega
    have step4 (h : 4 ≤ n) : V 4 % 4 = 3 := by
      have e : (64:ℤ) ∣ 4*(V 4+2*V 3)-980 := recV 4 (by decide) h
      have := step3 (by omega)
      omega
    rw [← A115257Valuation.digit_sum_eq_one_iff]
    interval_cases j
    · simp only [if_pos (show (Nat.digits 2 1).sum = 1 by decide +kernel)]
      split_ifs <;> omega
    · have := step2 jn
      simp only [if_pos (show (Nat.digits 2 2).sum = 1 by decide +kernel)]
      split_ifs <;> omega
    · have := step3 jn
      simp only [if_neg (show (Nat.digits 2 3).sum ≠ 1 by decide +kernel)]
      split_ifs <;> omega
    · have := step4 jn
      simp only [if_pos (show (Nat.digits 2 4).sum = 1 by decide +kernel)]
      split_ifs <;> omega
  have res (k : ℕ) (hk : 4 ≤ k) (kn : k ≤ n) :
      (V k + 2*V (k-1)) % 4 = if (∃ i : ℕ, k = 2^i) then 1 else
        if (∃ i : ℕ, k-1 = 2^i) ∨ k = 7 then 2 else 0 := by
    obtain ⟨z,hz⟩ := recV k (by omega) kn
    have h := catalan_residue k hk (V k + 2*V (k-1)-16*z) (by linarith)
    omega
  have cur := res j (by omega) jn
  have prev := res (j-1) (by omega) (by omega)
  have parity (k : ℕ) (hk : 2 ≤ k) (p : ∃ i : ℕ, k = 2^i) : 2 ∣ k := by
    obtain ⟨i,rfl⟩ := p
    exact dvd_pow_self 2 (by intro h; rw [h,pow_zero] at hk; omega)
  rw [if_neg (by omega : j ≠ 1), if_neg (by omega : j ≠ 2),
    if_neg (by omega : j ≠ 3), if_neg (by omega : j ≠ 4)]
  by_cases q : ∃ i : ℕ, j-1 = 2^i
  · have ev := parity (j-1) (by omega) q
    have no : ¬ ∃ i : ℕ, j = 2^i := by
      intro p
      have := parity j (by omega) p
      omega
    have ne : j ≠ 7 := by
      rintro rfl
      rw [← A115257Valuation.digit_sum_eq_one_iff] at q
      exact (by decide +kernel : (Nat.digits 2 (7-1)).sum ≠ 1) q
    rw [if_neg no, if_pos (Or.inl q)] at cur
    rw [if_pos q] at prev
    rw [if_neg no, if_neg ne]
    omega
  rw [if_neg q] at prev
  by_cases p : ∃ i : ℕ, j = 2^i
  · have ev := parity j (by omega) p
    rw [if_pos p] at cur
    rw [if_pos p, if_neg (by omega : j ≠ 7)]
    split_ifs at prev <;> omega
  rw [if_neg p] at cur ⊢
  simp only [q,false_or] at cur
  split_ifs at cur prev ⊢ <;> omega

open LaurentPolynomial

lemma ds105_square (P : ℤ[T;T⁻¹]) (i : ℤ) :
    (2:ℤ) ∣ (P^2).coeff i - (if 2 ∣ i then P.coeff (i/2) else 0) := by
  induction P using LaurentPolynomial.induction_on' with
  | add P Q hp hq =>
    rw [add_sq, mul_assoc (2 : ℤ[T;T⁻¹]), two_mul]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    split_ifs at * <;> omega
  | C_mul_T j x =>
    rw [← LaurentPolynomial.single_eq_C_mul_T, pow_two, AddMonoidAlgebra.single_mul_single,
        AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    have h : (2:ℤ) ∣ x*x-x := by
      rw [← mul_sub_one]
      rcases (show (2:ℤ) ∣ x ∨ 2 ∣ x-1 by omega) with hx | hx
      · exact dvd_mul_of_dvd_left hx _
      · exact dvd_mul_of_dvd_right hx _
    split_ifs <;> omega

lemma ds105_square_even (P : ℤ[T;T⁻¹]) (i : ℤ) :
    (2:ℤ) ∣ (P^2).coeff (2*i) - P.coeff i := by
  simpa only [if_pos (dvd_mul_right (2:ℤ) i), show (2*i)/2=i by omega]
    using ds105_square P (2*i)

lemma ds105_mul_dvd (P Q : ℤ[T;T⁻¹]) (i d : ℤ)
    (h : ∀ j : ℤ, P.coeff j ≠ 0 → d ∣ Q.coeff (i-j)) :
    d ∣ (P*Q).coeff i := by
  rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
  apply Finset.dvd_sum
  intro j hj
  rw [neg_add_eq_sub]
  exact dvd_mul_of_dvd_right (h j (Finsupp.mem_support_iff.mp hj)) _

lemma ds105_mul_zero (P Q : ℤ[T;T⁻¹]) (i : ℤ)
    (h : ∀ j : ℤ, P.coeff j ≠ 0 → Q.coeff (i-j) = 0) :
    (P*Q).coeff i = 0 := by
  exact zero_dvd_iff.mp (ds105_mul_dvd P Q i 0 (fun j hj => zero_dvd_iff.mpr (h j hj)))

private lemma ds105_step (a d : ℤ) (H R : ℤ[T;T⁻¹])
    (dh : ∀ i < a, H.coeff i = 0) (hh : H.coeff a = 1)
    (sH : ∀ i : ℤ, H.coeff i ≠ 0 → 2*d ∣ i)
    (eq : ∀ i < 2*a, ¬ 2*d ∣ i → (2:ℤ) ∣ (R^2+H*R).coeff i)
    (sR : ∀ i < a, ¬ (2:ℤ) ∣ R.coeff i → d ∣ i) :
    ∀ i < a, ¬ (2:ℤ) ∣ R.coeff i → 2*d ∣ i := by
  intro i hi ri
  by_contra bi
  let S := R.coeff.support.filter fun j => j < a ∧ ¬ (2:ℤ) ∣ R.coeff j ∧ ¬ 2*d ∣ j
  have smem (j : ℤ) (hj : j < a) (rj : ¬ (2:ℤ) ∣ R.coeff j) (bj : ¬ 2*d ∣ j) :
      j ∈ S := mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by omega),hj,rj,bj⟩
  have sn : S.Nonempty := ⟨i,smem i hi ri bi⟩
  let j := S.min' sn
  obtain ⟨_,hj,rj,bj⟩ := mem_filter.mp (S.min'_mem sn)
  have da : 2*d ∣ a := sH a (by omega)
  have bk : ¬ 2*d ∣ a+j := fun h => bj ((dvd_add_right da).mp h)
  have sq : (2:ℤ) ∣ (R^2).coeff (a+j) := by
    have e := ds105_square R (a+j)
    split_ifs at e with dv
    · have h : (2:ℤ) ∣ R.coeff ((a+j)/2) := by
        by_contra bad
        apply bk
        rw [show a+j=2*((a+j)/2) by omega]
        exact mul_dvd_mul dvd_rfl (sR _ (by omega) bad)
      omega
    · omega
  have pr : (2:ℤ) ∣ ((H-T a)*R).coeff (a+j) := by
    apply ds105_mul_dvd
    intro v hv
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, T_apply] at hv
    have va : v ≠ a := by rintro rfl; simp [hh] at hv
    rw [if_neg va.symm, sub_zero] at hv
    have big : a < v := lt_of_le_of_ne (le_of_not_gt fun h => hv (dh v h)) va.symm
    have nb : ¬ 2*d ∣ a+j-v := fun h => bk ((dvd_sub_left (sH v hv)).mp h)
    by_contra fail
    have m := S.min'_le _ (smem _ (by omega) fail nb)
    change j ≤ _ at m
    omega
  rw [sub_mul,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,LaurentPolynomial.T,
    AddMonoidAlgebra.coeff_single_mul_add,one_mul] at pr
  have all := eq _ (by omega) bk
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply] at all
  exact rj ((dvd_sub_right ((dvd_add_right sq).mp all)).mp pr)

theorem dyadic_descent (m c : ℤ) (t : ℕ) (hm : 1 ≤ m) (hc : c = 2^t)
    (cm : c ≤ 2*m) (dvd : c ∣ 2*m)
    (H B R : ℤ[T;T⁻¹]) (ε : ℤ)
    (dh : ∀ i < 12*m, H.coeff i = 0)
    (hh : H.coeff (12*m) = 1)
    (db : ∀ i < 10*m, B.coeff i = 0)
    (cb : B.coeff (12*m-c) = 1)
    (sH : ∀ i : ℤ, H.coeff i ≠ 0 → c ∣ i)
    (sB : ∀ i : ℤ, B.coeff i ≠ 0 → c ∣ i)
    (dr : ∀ i < 0, (2:ℤ) ∣ R.coeff i)
    (eq : ∀ i < 24*m, (2:ℤ) ∣
      (R^2+H*R+(1+H)*B+LaurentPolynomial.C ε*T (16*m)+T (24*m-c)).coeff i) : False := by
  have cp : 0 < c := by rw [hc]; positivity
  have d16 : c ∣ 16*m := by rw [show 16*m=8*(2*m) by ring]; exact dvd_mul_of_dvd_right dvd _
  have d24 : c ∣ 24*m-c := by
    rw [show 24*m=12*(2*m) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right dvd _) dvd_rfl
  have known (i : ℤ) (hi : i < 24*m) (nd : ¬ c ∣ i) :
      (2:ℤ) ∣ (R^2+H*R).coeff i := by
    have zB : B.coeff i = 0 := by by_contra h; exact nd (sB i h)
    have zHB : (H*B).coeff i = 0 := by
      apply ds105_mul_zero
      intro j hj
      by_contra bad
      exact nd ((dvd_sub_left (sH j hj)).mp (sB _ bad))
    have z16 : 16*m ≠ i := fun e => nd (e ▸ d16)
    have z24 : 24*m-c ≠ i := fun e => nd (e ▸ d24)
    have e := eq i hi
    rw [add_mul,one_mul,← LaurentPolynomial.single_eq_C_mul_T] at e
    simpa only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,zB,zHB,
      AddMonoidAlgebra.coeff_single,Finsupp.single_apply,T_apply,
      if_neg z16, if_neg z24, add_zero] using e
  have stage (k : ℕ) (hk : k ≤ t) :
      ∀ i < 12*m, ¬ (2:ℤ) ∣ R.coeff i → (2:ℤ)^k ∣ i := by
    induction k with
    | zero => simp
    | succ k ih =>
      have d : 2*2^k ∣ c := by rw [hc,← pow_succ']; exact pow_dvd_pow _ hk
      rw [pow_succ']
      refine ds105_step (12*m) _ H R dh hh (fun i hi => d.trans (sH i hi)) ?_
        (ih (by omega))
      intro i hi nd
      exact known i (by omega) (fun u => nd (d.trans u))
  have gap : ¬ 2*c ∣ 12*m-c := by
    have div : 2*c ∣ 12*m := by
      rw [show 12*m=2*(3*(2*m)) by ring]
      exact mul_dvd_mul dvd_rfl (dvd_mul_of_dvd_right dvd _)
    intro bad
    have h := (dvd_sub_right div).mp bad
    have := Int.le_of_dvd cp h
    omega
  have sq : (2:ℤ) ∣ (R^2).coeff (12*m-c) := by
    have e := ds105_square R (12*m-c)
    split_ifs at e with dv
    · have h : (2:ℤ) ∣ R.coeff ((12*m-c)/2) := by
        by_contra bad
        apply gap
        have h := stage t le_rfl _ (by omega) bad
        rw [← hc] at h
        rw [show 12*m-c=2*((12*m-c)/2) by omega]
        exact mul_dvd_mul dvd_rfl h
      omega
    · omega
  have pr : (2:ℤ) ∣ (H*R).coeff (12*m-c) := by
    apply ds105_mul_dvd
    intro j hj
    have := le_of_not_gt (fun h => hj (dh j h))
    exact dr _ (by omega)
  have zHB : (H*B).coeff (12*m-c) = 0 := by
    apply ds105_mul_zero
    intro j hj
    have := le_of_not_gt (fun h => hj (dh j h))
    exact db _ (by omega)
  have e := eq (12*m-c) (by omega)
  rw [add_mul,one_mul,← LaurentPolynomial.single_eq_C_mul_T] at e
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,cb,zHB,
    AddMonoidAlgebra.coeff_single,Finsupp.single_apply,T_apply,
    if_neg (by omega : 16*m ≠ 12*m-c), if_neg (by omega : 24*m-c ≠ 12*m-c), add_zero] at e
  omega

open LaurentPolynomial
namespace Offset
variable {P Q : ℤ[T;T⁻¹]} {a b n k : ℤ}

lemma sh (i j : ℤ) (p : ℤ[T;T⁻¹]) : (T j*p).coeff i = p.coeff (i-j) := by
  rw [T,AddMonoidAlgebra.coeff_single_mul_apply,one_mul,show -j+i = i-j by ring]
lemma c2 (P : ℤ[T;T⁻¹]) (i : ℤ) : (2*P).coeff i = 2*P.coeff i := by
  rw [two_mul,two_mul,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
lemma c4 (P : ℤ[T;T⁻¹]) (i : ℤ) : (4*P).coeff i = 4*P.coeff i := by
  rw [show (4:ℤ[T;T⁻¹]) = 2*2 by norm_num,mul_assoc,c2,c2]
  ring
lemma ct (i j : ℤ) : (T j:ℤ[T;T⁻¹]).coeff i = if j = i then 1 else 0 :=
  Finsupp.single_apply
lemma cc (i j : ℤ) : (LaurentPolynomial.C j:ℤ[T;T⁻¹]).coeff i = if 0 = i then j else 0 :=
  Finsupp.single_apply
lemma evLift (P : ℤ[T;T⁻¹]) (d : ∀ i, (2:ℤ) ∣ P.coeff i) :
    ∃ Q : ℤ[T;T⁻¹], P = 2*Q := by
  refine ⟨AddMonoidAlgebra.ofCoeff (P.coeff.mapRange (fun x => x/2) (by simp)), ?_⟩
  apply LaurentPolynomial.ext
  intro i
  rw [c2,AddMonoidAlgebra.coeff_ofCoeff,Finsupp.mapRange_apply]
  have := d i
  omega

lemma loM (h : ∀ i < a, P.coeff i = 0) (e : b ≤ a) : ∀ i < b, P.coeff i = 0 :=
  fun i hi => h i (hi.trans_le e)
lemma loT (a : ℤ) : ∀ i < a, (T a : ℤ[T;T⁻¹]).coeff i = 0 := by
  intro i hi
  rw [ct,if_neg hi.ne']
lemma loC (a : ℤ) : ∀ i < 0, (LaurentPolynomial.C a : ℤ[T;T⁻¹]).coeff i = 0 := by
  intro i hi
  rw [cc,if_neg hi.ne']
lemma loOne : ∀ i < 0, (1 : ℤ[T;T⁻¹]).coeff i = 0 := by
  rw [← T_zero]; exact loT 0
lemma loAdd (hp : ∀ i < a, P.coeff i = 0) (hq : ∀ i < a, Q.coeff i = 0) :
    ∀ i < a, (P+Q).coeff i = 0 := by
  intro i hi
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hp i hi,hq i hi,add_zero]
lemma loSub (hp : ∀ i < a, P.coeff i = 0) (hq : ∀ i < a, Q.coeff i = 0) :
    ∀ i < a, (P-Q).coeff i = 0 := by
  intro i hi
  rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,hp i hi,hq i hi,sub_zero]
lemma loMul (hp : ∀ i < a, P.coeff i = 0) (hq : ∀ i < b, Q.coeff i = 0) :
    ∀ i < a+b, (P*Q).coeff i = 0 := by
  intro i hi
  apply ds105_mul_zero
  intro j hj
  have j' : a ≤ j := le_of_not_gt (fun z => hj (hp _ z))
  exact hq _ (by omega)
lemma loSq (hp : ∀ i < a, P.coeff i = 0) : ∀ i < a+a, (P^2).coeff i = 0 := by
  rw [sq]; exact loMul hp hp
lemma lo2 (hp : ∀ i < a, P.coeff i = 0) : ∀ i < a, (2*P).coeff i = 0 := by
  intro i hi
  rw [c2,hp _ hi,mul_zero]
lemma moM (h : ∀ i < a, n ∣ P.coeff i) (e : b ≤ a) : ∀ i < b, n ∣ P.coeff i :=
  fun i hi => h i (hi.trans_le e)
lemma moAdd (hp : ∀ i < a, n ∣ P.coeff i) (hq : ∀ i < a, n ∣ Q.coeff i) :
    ∀ i < a, n ∣ (P+Q).coeff i := by
  intro i hi
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  exact dvd_add (hp _ hi) (hq _ hi)
lemma moSub (hp : ∀ i < a, n ∣ P.coeff i) (hq : ∀ i < a, n ∣ Q.coeff i) :
    ∀ i < a, n ∣ (P-Q).coeff i := by
  intro i hi
  rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply]
  exact dvd_sub (hp _ hi) (hq _ hi)
lemma moLo (hp : ∀ i < a, P.coeff i = 0) : ∀ i < a, n ∣ P.coeff i :=
  fun i hi => by rw [hp i hi]; exact dvd_zero _
lemma moMul (hp : ∀ i < a, n ∣ P.coeff i) (hq : ∀ i < b, Q.coeff i = 0) :
    ∀ i < a+b, n ∣ (P*Q).coeff i := by
  intro i hi
  rw [mul_comm]
  apply ds105_mul_dvd
  intro j hj
  have j' : b ≤ j := le_of_not_gt (fun z => hj (hq _ z))
  exact hp _ (by omega)
lemma mo2 (hp : ∀ i < a, (2:ℤ) ∣ P.coeff i) : ∀ i < a, (4:ℤ) ∣ (2*P).coeff i := by
  intro i hi
  rw [c2]; have := hp i hi; omega
lemma moSq (hp : ∀ i < a, (2:ℤ) ∣ P.coeff i) : ∀ i < a+a, (4:ℤ) ∣ (P^2).coeff i := by
  let Q : ℤ[T;T⁻¹] := AddMonoidAlgebra.ofCoeff (P.coeff.filter (fun i => a ≤ i))
  have hq : ∀ i < a, Q.coeff i = 0 := by
    intro i hi
    simp [Q,hi.not_ge]
  have sub : ∀ i, (2:ℤ) ∣ (P-Q).coeff i := by
    intro i
    by_cases h : i < a
    · simp [hq i h,hp i h]
    · simp [Q,le_of_not_gt h]
  obtain ⟨R,r⟩ := evLift _ sub
  have e : P^2 = Q^2+4*(R^2+Q*R) := by rw [show P = Q+2*R by linear_combination r];ring
  intro i hi
  rw [e,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,c4,loSq hq _ hi,zero_add]
  exact dvd_mul_right ..
end Offset

namespace Offset
lemma moBoth {a b n : ℤ} {P Q : ℤ[T;T⁻¹]}
    (hp : ∀ i < a, n ∣ P.coeff i) (hq : ∀ i < b, n ∣ Q.coeff i) :
    ∀ i < a+b, n ∣ (P*Q).coeff i := by
  intro i hi
  rw [AddMonoidAlgebra.coeff_mul_apply_left,Finsupp.sum]
  apply Finset.dvd_sum
  intro j _
  by_cases lt : j < a
  · exact dvd_mul_of_dvd_left (hp _ lt) _
  · exact dvd_mul_of_dvd_right (hq _ (by omega)) _

lemma firstOrder (m w : ℤ) (hm : 1 ≤ m) (hw : 0 ≤ w) (bw : w ≤ 4*m)
    (U D M Y : ℤ[T;T⁻¹]) (dd : ∀ i < -w, D.coeff i = 0)
    (dm : ∀ i < -w, M.coeff i = 0)
    (eq : U^2+T (16*m)*M+4*Y = 2*((1+U)*D)) :
    ∀ i < 16*m-w, (2:ℤ) ∣ D.coeff i := by
  let a := (16*m-w+1)/2
  have sq : ∀ i < 16*m-w, (2:ℤ) ∣ (U^2).coeff i := by
    intro i hi
    have e := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff i) eq
    simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,c4,c2,sh,dm _ (by omega : i-16*m < -w)] at e
    omega
  have low : ∀ i < a, (2:ℤ) ∣ U.coeff i := by
    intro i hi
    have ec := ds105_square_even U i
    have := sq (2*i) (by dsimp [a] at hi;omega)
    omega
  have v := moM (moSq low) (show 16*m-w ≤ a+a by dsimp [a];omega)
  have prod : ∀ i < 16*m-w, (2:ℤ) ∣ (D+U*D).coeff i := by
    intro i hi
    have e := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff i) eq
    simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,c4,c2,sh,
      dm _ (by omega : i-16*m < -w),add_mul,one_mul] at e
    have ve := v _ hi
    rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
    omega
  have step (k : ℤ) (lower : ∀ i < k, (2:ℤ) ∣ D.coeff i) :
      ∀ i < min (16*m-w) (a+k), (2:ℤ) ∣ D.coeff i := by
    intro i hi
    have p := prod i (by omega)
    rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply] at p
    have q := moBoth low lower i (by omega)
    omega
  exact moM (step _ (step _ (step _ (moLo dd)))) (by dsimp [a];omega)
end Offset

namespace Offset
lemma liftedShape (m u w : ℤ) (hm : 1 ≤ m) (hu : 0 ≤ u) (uw : u ≤ w) (sw : u+w ≤ 4*m)
    (G H Z B A D Y : ℤ[T;T⁻¹])
    (hs : H^2 = T (16*m)*(G+2*B))
    (dz : ∀ i < -(2*m), Z.coeff i = 0)
    (dg : ∀ i < 8*m, G.coeff i = 0) (dh : ∀ i < 12*m, H.coeff i = 0)
    (da : ∀ i < -u, A.coeff i = 0) (dd : ∀ i < -w, D.coeff i = 0)
    (eq : (A-1)^2 + T (16*m)*(G+T (16*m)*Z-D)+4*Y = 2*(A*D)) :
    ∃ b E V : ℤ[T;T⁻¹], (∀ i < -(2*m), b.coeff i = 0) ∧
      (∀ i < -w, (2:ℤ) ∣ (Z+b^2).coeff i) ∧
      (∀ i < -u, E.coeff i = 0) ∧ (∀ i < -w, V.coeff i = 0) ∧
      A = 1+(H+T (16*m)*b)+2*E ∧ D = T (16*m)*(Z+b^2)+2*V := by
  let x : ℤ[T;T⁻¹] := T (16*m)
  have dx : ∀ i < 16*m, x.coeff i = 0 := loT _
  have md := firstOrder m w hm (by omega) (by omega) (A-1) D (G+x*Z-D) Y dd
    (loSub (loAdd (loM dg (by omega)) (loM (loMul dx dz) (by omega))) dd)
    (by rw [show 1+(A-1) = A by ring];exact eq)
  have key : (A-1-H)^2 = x*(D-x*Z)+2*(A*D-2*Y+x*B-(A-1)*H) := by
    dsimp only [x]
    linear_combination eq + hs
  have du : ∀ i < 14*m, (2:ℤ) ∣ (A-1-H).coeff i := by
    intro i hi
    have e := ds105_square_even (A-1-H) i
    rw [key,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,c2] at e
    have lhs := moBoth (moLo (n := 2) dx) (moSub (moM md (show 12*m ≤ 16*m-w by omega)) (moLo (loM (loMul dx dz) (by omega)))) (2*i) (by omega)
    omega
  let Q : ℤ[T;T⁻¹] := AddMonoidAlgebra.ofCoeff ((A-1-H).coeff.filter (fun i => 14*m ≤ i))
  have dq : ∀ i < 14*m, Q.coeff i = 0 := by
    intro i hi
    simp [Q,hi.not_ge]
  let b := T (-(16*m))*Q
  have db : ∀ i < -(2*m), b.coeff i = 0 := loM (loMul (loT _) dq) (by omega)
  have bq : x*b = Q := by
    dsimp only [x,b]
    rw [←mul_assoc,←T_add,add_neg_cancel,T_zero,one_mul]
  have sub : ∀ i, (2:ℤ) ∣ (A-1-H-x*b).coeff i := by
    rw [bq]
    intro i
    by_cases h : i < 14*m
    · rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,dq i h,sub_zero]
      exact du i h
    · simp [Q,le_of_not_gt h]
  obtain ⟨E,e⟩ := evLift _ sub
  have ea : A = 1+(H+x*b)+2*E := by linear_combination e
  have de : ∀ i < -u, E.coeff i = 0 := by
    have d := loSub (loSub (loSub da (loM loOne (by omega))) (loM dh (by omega))) (loM (loMul dx db) (by omega))
    rw [e] at d
    intro i hi
    have := d i hi
    rw [c2] at this
    omega
  have lift : x*(D-x*(Z+b^2)) = 2*(2*(x*b*E+E^2)-(A*D-2*Y+x*B-(A-1)*H)) := by
    rw [show A-1-H = x*b+2*E by linear_combination e] at key
    linear_combination -key
  have ev : ∀ i, (2:ℤ) ∣ (D-x*(Z+b^2)).coeff i := by
    intro i
    have a := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff (i+16*m)) lift
    dsimp only [x] at a
    rw [sh,add_sub_cancel_right,c2] at a
    exact ⟨_,a⟩
  obtain ⟨V,v⟩ := evLift _ ev
  have dv : ∀ i < -w, V.coeff i = 0 := by
    have d := loSub dd (loM (loMul dx (loAdd (loM dz (by omega)) (loSq db))) (by omega))
    rw [v] at d
    intro i hi
    have := d i hi
    rw [c2] at this
    omega
  refine ⟨b,E,V,db,?_,de,dv,ea,by dsimp only [x] at v;linear_combination v⟩
  intro i hi
  have t := ev (i+16*m)
  dsimp only [x] at t
  rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,sh,add_sub_cancel_right] at t
  have := md (i+16*m) (by omega)
  omega
end Offset

namespace Offset
lemma twice_eq {A B : ℤ[T;T⁻¹]} (eq : 2*A = 2*B) : A = B := by
  apply LaurentPolynomial.ext
  intro i
  have e := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff i) eq
  rw [c2,c2] at e
  omega

set_option maxHeartbeats 1300000 in
lemma secondShape (m w : ℤ) (hm : 1 ≤ m) (bw : w ≤ 4*m)
    (G H Z B A Y b E U δ P V : ℤ[T;T⁻¹])
    (hs : H^2 = T (16*m)*(G+2*B))
    (dz : ∀ i < -(2*m), Z.coeff i = 0)
    (dg : ∀ i < 8*m, G.coeff i = 0) (dh : ∀ i < 12*m, H.coeff i = 0)
    (dB : ∀ i < 10*m, B.coeff i = 0) (db : ∀ i < -(2*m), b.coeff i = 0)
    (dv : ∀ i < -w, V.coeff i = 0)
    (eA : A = 1+U+2*E) (eU : U = H+T (16*m)*b)
    (eP : P = G+B+b*H) (eδ : δ = Z+b^2)
    (eq : (A-1)^2 + T (16*m)*(G+T (16*m)*Z-(T (16*m)*δ+2*V))+4*Y =
      2*(A*(T (16*m)*δ+2*V))) :
    ∃ L : ℤ[T;T⁻¹], (∀ i < -(4*m), L.coeff i = 0) ∧
      (T (16*m)+2*A)*L = Y+E^2+U*E-A*P+δ*A*(1+U)-T (16*m)*δ*E := by
  have e : T (16*m)*(V-P+δ*(1+U)) =
      2*(Y+E^2+U*E-A*V-T (16*m)*δ*E) := by
    apply twice_eq
    subst P A U δ
    linear_combination -eq + hs
  have ev : ∀ i, (2:ℤ) ∣ (V-P+δ*(1+U)).coeff i := by
    intro i
    have a := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff (i+16*m)) e
    rw [sh,add_sub_cancel_right,c2] at a
    exact ⟨_,a⟩
  obtain ⟨L,le⟩ := evLift _ ev
  have dl : ∀ i < -(4*m), (2*L).coeff i = 0 := by
    rw [←le,eP,eU,eδ]
    have dp := loAdd (loAdd dg (loM dB (by omega))) (loM (loMul db dh) (by omega))
    have du := loAdd dh (loM (loMul (loT (16*m)) db) (by omega))
    have dδ := loAdd (loM dz (by omega)) (loSq db)
    exact loAdd (loSub (loM dv (by omega)) (loM dp (by omega)))
      (loM (loMul dδ (loAdd loOne (loM du (by omega)))) (by omega))
  refine ⟨L,?_,?_⟩
  · intro i hi
    have h := dl i hi
    rw [c2] at h
    omega
  · have l : T (16*m)*L = Y+E^2+U*E-A*V-T (16*m)*δ*E := by
      apply twice_eq
      rw [le] at e
      linear_combination e
    linear_combination l - A*le
end Offset

open LaurentPolynomial

private lemma dy105_shift (a i : ℤ) (P : ℤ[T;T⁻¹]) :
    (T a * P).coeff i = P.coeff (i-a) := by
  conv_lhs => rw [show i = a + (i-a) by omega]
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single_mul_add, one_mul]

-- Translate the old collection and insert its next missing power of two.
private lemma dy105_extend (u n : ℕ) (un : u ≤ n) (a b : ℤ) (P : ℤ[T;T⁻¹])
    (hp : ∀ i : ℤ, P.coeff i =
      if (∃ j : ℕ, u ≤ j ∧ j < n ∧ i = a-2^j) then 1 else 0) :
    ∀ i : ℤ, (T (b-a)*P + T (b-2^n)).coeff i =
      if (∃ j : ℕ, u ≤ j ∧ j < n+1 ∧ i = b-2^j) then 1 else 0 := by
  intro i
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,dy105_shift,hp,T_apply]
  have iff' : (∃ j : ℕ, u ≤ j ∧ j < n+1 ∧ i = b-2^j) ↔
      (∃ j : ℕ, u ≤ j ∧ j < n ∧ i-(b-a) = a-2^j) ∨ b-2^n = i := by
    constructor
    · rintro ⟨j,hj,hk,e⟩
      rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | lt
      · exact Or.inr e.symm
      · exact Or.inl ⟨j,hj,lt,by omega⟩
    · rintro (⟨j,hj,hk,e⟩|e)
      · exact ⟨j,hj,by omega,by omega⟩
      · exact ⟨n,un,by omega,e.symm⟩
  rw [iff']
  by_cases eq : b-2^n = i
  · have no : ¬∃ j : ℕ, u ≤ j ∧ j < n ∧ i-(b-a) = a-2^j := by
      rintro ⟨j,_,hj,e⟩
      have := pow_lt_pow_right₀ (by decide : (1:ℤ) < 2) hj
      omega
    rw [if_neg no,if_pos eq,if_pos (Or.inr eq),zero_add]
  · simp [eq]

private lemma dy105_initial (n : ℕ) :
    ∃ Z : ℤ[T;T⁻¹], ∀ i : ℤ, Z.coeff i =
      if (∃ j : ℕ, 0 ≤ j ∧ j < n ∧ i = 0-2^j) then 1 else 0 := by
  induction n with
  | zero =>
    exact ⟨0,fun i => by simp⟩
  | succ n ih =>
    obtain ⟨Z,hz⟩ := ih
    exact ⟨_,dy105_extend 0 n (Nat.zero_le _) 0 0 Z hz⟩

private lemma dy105_pair (u : ℕ) (h : ℤ) :
    ∀ i : ℤ, ((T (h-2^u) + T (h-2^(u+1))) : ℤ[T;T⁻¹]).coeff i =
      if (∃ j : ℕ, u ≤ j ∧ j < u+2 ∧ i = h-2^j) then 1 else 0 := by
  have one (i : ℤ) : (T (h-2^u) : ℤ[T;T⁻¹]).coeff i =
      if (∃ j : ℕ, u ≤ j ∧ j < u+1 ∧ i = h-2^j) then 1 else 0 := by
    rw [T_apply]
    apply if_congr _ rfl rfl
    constructor
    · exact fun e => ⟨u,le_rfl,by omega,e.symm⟩
    · rintro ⟨j,hj,hk,e⟩
      rwa [show j = u by omega,eq_comm] at e
  simpa only [sub_self,T_zero,one_mul] using
    dy105_extend u (u+1) (by omega) h h _ one

private lemma dy105_bounds (t k : ℕ) (ht : t+1 ≤ k) (w c : ℤ)
    (hw : 2*w = 2^k) (ec : c = 2^t) (H : ℤ[T;T⁻¹])
    (hc : ∀ i : ℤ, H.coeff i =
      if (∃ j : ℕ, t ≤ j ∧ j < k+1 ∧ i = 8*w-2^j) then 1 else 0) :
    (∀ i < 6*w, H.coeff i = 0) ∧ H.coeff (6*w) = 1 ∧
    (∀ i ≥ 8*w, H.coeff i = 0) ∧ H.coeff (8*w-c) = 1 ∧
    (∀ i : ℤ, H.coeff i ≠ 0 → c ∣ i) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [hc,if_neg]
    rintro ⟨j,_,hj,e⟩
    have := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (Nat.le_of_lt_succ hj)
    omega
  · rw [hc,if_pos]
    exact ⟨k,by omega,by omega,by omega⟩
  · intro i hi
    rw [hc,if_neg]
    rintro ⟨j,_,_,e⟩
    have : 0 < (2:ℤ)^j := by positivity
    omega
  · rw [hc,if_pos]
    exact ⟨t,le_rfl,by omega,by rw [ec]⟩
  · intro i hi
    rw [hc] at hi
    split_ifs at hi with hi'
    · obtain ⟨j,hj,_,e⟩ := hi'
      rw [e,ec,show 8*w = 4*2^k by omega]
      exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) (pow_dvd_pow _ hj)
    · exact False.elim (hi rfl)

-- At each doubling, the new H has one extra monomial. Its off-diagonal
-- products with the translated old H give the second summand of the new B.
private lemma dy105_build (t k : ℕ) (ht : t+1 ≤ k) (c w : ℤ)
    (ec : c = 2^t) (hw : 2*w = 2^k) (pw : 0 < w) :
    ∃ G H B : ℤ[T;T⁻¹],
      (∀ i : ℤ, G.coeff i = if (∃ j : ℕ, t+1 ≤ j ∧ j < k+2 ∧ i = 8*w-2^j) then 1 else 0) ∧
      (∀ i : ℤ, H.coeff i = if (∃ j : ℕ, t ≤ j ∧ j < k+1 ∧ i = 8*w-2^j) then 1 else 0) ∧
      H^2 = T (8*w)*(G+2*B) ∧
      (∀ i < 5*w, B.coeff i = 0) ∧ B.coeff (6*w-c) = 1 ∧
      (∀ i : ℤ, B.coeff i ≠ 0 → c ∣ i) := by
  induction k, ht using Nat.le_induction generalizing w with
  | base =>
    rw [pow_succ] at hw
    have he : c = w := by omega
    have hg := dy105_pair (t+1) (8*w)
    have hh := dy105_pair t (8*w)
    have z1 : 8*w - 2^t = 7*w := by omega
    have z2 : 8*w - 2^(t+1) = 6*w := by rw [pow_succ]; omega
    have z3 : 8*w - 2^(t+1+1) = 4*w := by rw [pow_succ,pow_succ]; omega
    rw [z2,z3] at hg
    rw [z1,z2] at hh
    refine ⟨_,_,T (5*w),hg,hh,?_,?_,?_,?_⟩
    · have a : T (7*w) = (T w : ℤ[T;T⁻¹]) * T (6*w) := by rw [← T_add]; congr 1; omega
      have b : T (8*w) = (T w : ℤ[T;T⁻¹]) * T (7*w) := by rw [← T_add]; congr 1; omega
      have d : T (6*w) = (T w : ℤ[T;T⁻¹]) * T (5*w) := by rw [← T_add]; congr 1; omega
      have e : T (5*w) = (T w : ℤ[T;T⁻¹]) * T (4*w) := by rw [← T_add]; congr 1; omega
      rw [b,a,d,e]
      ring
    · intro i hi
      rw [T_apply,if_neg (by omega)]
    · rw [T_apply,if_pos (by omega)]
    · intro i hi
      rw [T_apply] at hi
      rw [show i = 5*w by split_ifs at hi <;> omega,he]
      exact dvd_mul_left _ _
  | succ k hk ih =>
    let v : ℤ := 2^(k-1)
    have hv : 2*v = 2^k := by
      rw [show v = 2^(k-1) by rfl,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ k)]
    have wv : w = 2*v := by rw [pow_succ] at hw; omega
    have pv : 0 < v := by dsimp [v]; positivity
    have pc : 0 < c := by rw [ec]; positivity
    have dv : c ∣ v := by rw [ec]; exact pow_dvd_pow _ (by omega : t ≤ k-1)
    obtain ⟨G,H,B,g,h,s,db,cb,sb⟩ := ih v hv pv
    obtain ⟨dh,_,_,ch,sh⟩ := dy105_bounds t k hk v c hv ec H h
    have g' := dy105_extend (t+1) (k+2) (by omega) (8*v) (8*w) G g
    have h' := dy105_extend t (k+1) (by omega) (8*v) (8*w) H h
    have a1 : 8*w-8*v = 8*v := by omega
    have a2 : 8*w-2^(k+2) = 8*v := by rw [pow_succ,pow_succ]; omega
    have a3 : 8*w-2^(k+1) = 12*v := by rw [pow_succ]; omega
    rw [a1,a2] at g'
    rw [a1,a3] at h'
    refine ⟨_,_,T (8*v)*B + T (4*v)*H,g',h',?_,?_,?_,?_⟩
    · have a : T (8*w) = (T (8*v) : ℤ[T;T⁻¹])^2 := by rw [pow_two,← T_add]; congr 1; omega
      have b : T (12*v) = (T (8*v) : ℤ[T;T⁻¹]) * T (4*v) := by rw [← T_add]; congr 1; omega
      have e : T (8*v) = (T (4*v) : ℤ[T;T⁻¹])^2 := by rw [pow_two,← T_add]; congr 1; omega
      rw [a,b]
      rw [e] at s ⊢
      linear_combination (T (4*v))^4 * s
    · intro i hi
      rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,dy105_shift,dy105_shift,
        db _ (by omega),dh _ (by omega),add_zero]
    · rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,dy105_shift,dy105_shift,
        db _ (by omega),show 6*w-c-4*v = 8*v-c by omega,ch,zero_add]
    · intro i hi
      rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,dy105_shift,dy105_shift] at hi
      by_cases hb : B.coeff (i-8*v) = 0
      · rw [hb,zero_add] at hi
        exact (dvd_sub_left (dvd_mul_of_dvd_right dv 4)).mp (sh _ hi)
      · exact (dvd_sub_left (dvd_mul_of_dvd_right dv 8)).mp (sb _ hb)

theorem dyadic_data (m c : ℤ) (r t : ℕ) (hm : 1 ≤ m) (hr : 4 ≤ r)
    (ht : t+3 ≤ r) (eh : 16*m = 2^r) (ec : c = 2^t) :
    ∃ Z G H B : ℤ[T;T⁻¹],
      (∀ i : ℤ, Z.coeff i = if (∃ j : ℕ, j ≤ t ∧ i = -(2^j:ℤ)) then 1 else 0) ∧
      (∀ i : ℤ, G.coeff i = if (∃ j : ℕ, t < j ∧ j < r ∧ i = 16*m-2^j) then 1 else 0) ∧
      (∀ i : ℤ, H.coeff i = if (∃ j : ℕ, t ≤ j ∧ j+1 < r ∧ i = 16*m-2^j) then 1 else 0) ∧
      H^2 = T (16*m)*(G+2*B) ∧
      (∀ i < -c, Z.coeff i = 0) ∧
      (∀ i < 8*m, G.coeff i = 0) ∧
      (∀ i < 12*m, (G-T (8*m)).coeff i = 0) ∧
      (∀ i < 12*m, H.coeff i = 0) ∧ H.coeff (12*m) = 1 ∧
      (∀ i ≥ 16*m, H.coeff i = 0) ∧
      (∀ i < 10*m, B.coeff i = 0) ∧ B.coeff (12*m-c) = 1 ∧
      (∀ i : ℤ, H.coeff i ≠ 0 → c ∣ i) ∧
      (∀ i : ℤ, B.coeff i ≠ 0 → c ∣ i) := by
  have hw : 2*(2*m) = 2^(r-2) := by
    have e : (2:ℤ)^r = 2^(r-2)*4 := by
      rw [show (4:ℤ) = 2^2 by decide, ← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ r)]
    omega
  have hw' : 8*m = 2^(r-1) := by
    rw [show r-1 = r-2+1 by omega,pow_succ]
    omega
  obtain ⟨Z,z⟩ := dy105_initial (t+1)
  have zc (i : ℤ) : Z.coeff i =
      if (∃ j : ℕ, j ≤ t ∧ i = -(2^j:ℤ)) then 1 else 0 := by
    simpa only [Nat.zero_le,true_and,Nat.lt_succ_iff,zero_sub] using z i
  obtain ⟨G,H,B,g,h,s,db,cb,sb⟩ :=
    dy105_build t (r-2) (by omega) c (2*m) ec hw (by linarith only [hm])
  obtain ⟨dh,ch,nh,_,sh⟩ := dy105_bounds t (r-2) (by omega) (2*m) c hw ec H h
  rw [show 8*(2*m)=16*m by omega] at g h s nh
  rw [show r-2+2=r by omega] at g
  rw [show 6*(2*m)=12*m by omega] at dh ch cb
  rw [show 5*(2*m)=10*m by omega] at db
  refine ⟨Z,G,H,B,zc,?_,?_,s,?_,?_,?_,dh,ch,nh,db,cb,sh,sb⟩
  · intro i
    simpa only [show ∀ j : ℕ, t+1 ≤ j ↔ t < j from fun _ => by omega] using g i
  · intro i
    simpa only [show ∀ j : ℕ, j < r-2+1 ↔ j+1 < r from fun _ => by omega] using h i
  · intro i hi
    rw [zc,if_neg]
    rintro ⟨j,hj,e⟩
    have := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hj
    omega
  · intro i hi
    rw [g,if_neg]
    rintro ⟨j,_,hj,e⟩
    have := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (show j ≤ r-1 by omega)
    omega
  · intro i hi
    rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,g,T_apply]
    by_cases eq : 8*m = i
    · rw [if_pos eq,if_pos,sub_self]
      exact ⟨r-1,by omega,by omega,by omega⟩
    · rw [if_neg eq,if_neg,sub_zero]
      rintro ⟨j,_,hj,e⟩
      have lo : j ≤ r-2 := by
        by_contra! hlt
        rw [show j = r-1 by omega] at e
        omega
      have := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) lo
      omega

namespace Offset
set_option maxHeartbeats 1000000 in
lemma modLow (m u w : ℤ) (hm : 1 ≤ m) (hu : 0 ≤ u) (uw : u ≤ w) (sw : u+w ≤ 4*m)
    (G H Z B A Y b E U δ P L : ℤ[T;T⁻¹]) (ε : ℤ[T;T⁻¹])
    (dz : ∀ i < -(2*m), Z.coeff i = 0)
    (dg : ∀ i < 8*m, G.coeff i = 0) (dh : ∀ i < 12*m, H.coeff i = 0)
    (dB : ∀ i < 10*m, B.coeff i = 0) (db : ∀ i < -(2*m), b.coeff i = 0)
    (dd : ∀ i < -w, (2:ℤ) ∣ δ.coeff i)
    (de : ∀ i < -u, E.coeff i = 0) (dl : ∀ i < -(4*m), L.coeff i = 0)
    (eA : A = 1+U+2*E) (eU : U = H+T (16*m)*b)
    (eP : P = G+B+b*H) (eδ : δ = Z+b^2)
    (y4 : ∀ i < 8*m, (4:ℤ) ∣ (Y-Z-2*ε).coeff i)
    (y2 : ∀ i < 10*m, (2:ℤ) ∣ (Y-(Z+G)).coeff i)
    (eq : (T (16*m)+2*A)*L = Y+E^2+U*E-A*P+δ*A*(1+U)-T (16*m)*δ*E) :
    (∀ i < 5*m, (2:ℤ) ∣ (E-b).coeff i) ∧
    (∀ i < 8*m, (2:ℤ) ∣
      (L-(ε+δ*(1+b)+(b+δ)*(E-b)+b*G)).coeff i) := by
  have dU : ∀ i < 12*m, U.coeff i = 0 := by
    rw [eU]
    exact loAdd dh (loM (loMul (loT (16*m)) db) (by omega))
  have ds : ∀ i < 10*m, (P-G).coeff i = 0 := by
    rw [eP,show G+B+b*H-G = B+b*H by ring]
    exact loAdd dB (loM (loMul db dh) (by omega))
  have dP : ∀ i < 8*m, P.coeff i = 0 := by
    rw [← sub_add_cancel P G]
    exact loAdd (loM ds (by omega)) dg
  have dδ : ∀ i < -(4*m), δ.coeff i = 0 := by
    rw [eδ]
    exact loAdd (loM dz (by linarith only [hu,uw,sw])) (loM (loSq db) (by omega))
  -- These five terms vanish over the integers in both comparisons.
  let J := T (16*m)*L - U*E + U*P - δ*U^2 + T (16*m)*δ*E
  have dJ : ∀ i < 10*m, J.coeff i = 0 := by
    exact loAdd (loSub (loAdd (loSub
      (loM (loMul (loT (16*m)) dl) (by omega))
      (loM (loMul dU de) (by omega)))
      (loM (loMul dU dP) (by omega)))
      (loM (loMul dδ (loSq dU)) (by omega)))
      (loM (loMul (loMul (loT (16*m)) dδ) de) (by omega))
  have sq : ∀ i < 10*m, (2:ℤ) ∣ ((E-b)^2).coeff i := by
    have idn : (E-b)^2 = J-(Y-(Z+G))+(P-G) +
        2*(A*L+E*P-δ*U-δ*E-δ*E*U-b*E-Z) := by
      dsimp only [J]
      rw [eA,eδ] at eq ⊢
      linear_combination -eq
    rw [idn]
    apply moAdd (moAdd (moSub (moLo dJ) y2) (moLo ds))
    intro i _
    rw [c2]
    exact dvd_mul_right ..
  have dt : ∀ i < 5*m, (2:ℤ) ∣ (E-b).coeff i := by
    intro i hi
    have := ds105_square_even (E-b) i
    have := sq (2*i) (by omega)
    omega
  refine ⟨dt,?_⟩
  -- In the mixed term the bound on δ modulo two suffices, since
  -- its coefficient in the equation is doubled.
  have dc : ∀ i < 8*m, (2:ℤ) ∣
      (δ*U-E*(P-G)-U*L+δ*E*U-(E-b)*G).coeff i := by
    exact moSub (moAdd (moLo (loSub (loSub
      (loM (loMul dδ dU) (by omega))
      (loM (loMul de ds) (by omega)))
      (loM (loMul dU dl) (by omega))))
      (moM (moMul (moMul dd de) dU) (by omega)))
      (moM (moMul dt dg) (by omega))
  let N := L-(ε+δ*(1+b)+(b+δ)*(E-b)+b*G)
  have dn : ∀ i < 8*m, (4:ℤ) ∣ (2*N).coeff i := by
    have idn : 2*N = (Y-Z-2*ε)+(E-b)^2-J-P +
        2*(δ*U-E*(P-G)-U*L+δ*E*U-(E-b)*G) - 4*(E*L+b*G) := by
      dsimp only [N,J]
      rw [eA] at eq
      rw [eδ] at eq ⊢
      linear_combination eq
    rw [idn]
    apply moSub (moAdd (moSub (moSub (moAdd y4 (moM (moSq dt) (by omega)))
      (moLo (loM dJ (by omega)))) (moLo dP)) (mo2 dc))
    intro i _
    rw [c4]
    exact dvd_mul_right ..
  intro i hi
  change (2:ℤ) ∣ N.coeff i
  have v := dn i hi
  rw [c2] at v
  omega
end Offset

namespace Offset
set_option maxHeartbeats 2200000 in
lemma modHigh (m c : ℤ) (hm : 1 ≤ m) (_cm : c ≤ 2*m)
    (G H Z B A Y b E U δ P L : ℤ[T;T⁻¹]) (ε : ℤ[T;T⁻¹])
    (hs : H^2 = T (16*m)*(G+2*B))
    (dz : ∀ i < -(2*m), Z.coeff i = 0)
    (_dg : ∀ i < 8*m, G.coeff i = 0) (dh : ∀ i < 12*m, H.coeff i = 0)
    (dg' : ∀ i < 12*m, (G-T (8*m)).coeff i = 0)
    (dB : ∀ i < 10*m, B.coeff i = 0) (db : ∀ i < -(2*m), b.coeff i = 0)
    (eA : A = 1+U+2*E) (eU : U = H+T (16*m)*b)
    (eP : P = G+B+b*H) (eδ : δ = Z+b^2)
    (y2 : ∀ i < 24*m, (2:ℤ) ∣ (Y-(Z+G+T (16*m)*Z+T (8*m)*H+
        T (24*m)*(Z-T (-c)))).coeff i)
    (eq : (T (16*m)+2*A)*L = Y+E^2+U*E-A*P+δ*A*(1+U)-T (16*m)*δ*E)
    (ll : ∀ i < 8*m, (2:ℤ) ∣
      (L-(ε+δ*(1+b)+(b+δ)*(E-b)+b*G)).coeff i) :
    let R := E-b+b*H
    ∀ i < 24*m, (2:ℤ) ∣
      (R^2+H*R+(1+H)*B+ε*T (16*m)+T (24*m-c)).coeff i := by
  let p : ℤ[T;T⁻¹] := T (16*m)
  let q : ℤ[T;T⁻¹] := T (8*m)
  let t : ℤ[T;T⁻¹] := T (-c)
  let e : ℤ[T;T⁻¹] := ε
  let dY := Y-(Z+G+p*Z+q*H+p*q*(Z-t))
  let dL := L-(e+δ*(1+b)+(b+δ)*(E-b)+b*G)
  -- These four products already vanish below degree 24m over the integers.
  let tail := p*b*B+p*b^2*H-δ*p^2*b^2+(H-p*Z)*(G-q)
  -- The rest of the cancellation is modulo two. V gives the exact quotient.
  let V := A*L+(1+H)*B + p*(e+q*t)-Z*(1+p*q) + p*δ*(E-b)
      + (2*b*p+E)*(G+B) - H*δ*(1+b*p) - E*δ*(1+U)
      + E*b*(2*H-1) - H*b^2 - p*B*Z
  have pq : T (24*m) = p*q := by
    dsimp only [p,q]
    rw [← T_add]
    congr 1
    omega
  have y : ∀ i < 24*m, (2:ℤ) ∣ dY.coeff i := by
    rw [pq] at y2
    exact y2
  have l : ∀ i < 24*m, (2:ℤ) ∣ (dL*p).coeff i :=
    moM (moMul ll (loT (16*m))) (by omega)
  have dδ : ∀ i < -(4*m), δ.coeff i = 0 := by
    rw [eδ]
    exact loAdd (loM dz (by omega)) (loM (loSq db) (by omega))
  have dp := loT (16*m)
  have high : ∀ i < 24*m, tail.coeff i = 0 := by
    have low : ∀ i < 12*m, (H-p*Z).coeff i = 0 :=
      loSub dh (loM (loMul dp dz) (by omega))
    exact loAdd (loSub (loAdd (loM (loMul (loMul dp db) dB) (by omega))
      (loM (loMul (loMul dp (loSq db)) dh) (by omega)))
      (loM (loMul (loMul dδ (loSq dp)) (loSq db)) (by omega)))
      (loM (loMul low dg') (by omega))
  intro R
  have id : R^2+H*R+(1+H)*B+ε*T (16*m)+T (24*m-c) =
      dL*p-dY+tail+2*V := by
    rw [T_sub,pq]
    dsimp only [R,dL,dY,tail,V,p,q,e,t]
    subst A P δ U
    linear_combination -eq + (2*b-Z)*hs
  rw [id]
  refine moAdd (moAdd (moSub l y) (moLo high)) ?_
  intro i _
  rw [c2]
  exact dvd_mul_right ..
end Offset

theorem dyadic_boundary (m c s : ℤ) (t : ℕ) (hm : 1 ≤ m) (hc : c = 2^t)
    (cs : 4 ≤ c) (sc : c ≤ s) (cm : c ≤ 2*m) (dvd : c ∣ 2*m)
    (H B R : ℤ[T;T⁻¹]) (ε : ℤ)
    (dh : ∀ i < 12*m, H.coeff i = 0)
    (hh : H.coeff (12*m) = 1)
    (db : ∀ i < 10*m, B.coeff i = 0)
    (cb : B.coeff (12*m-c) = 1)
    (sH : ∀ i : ℤ, H.coeff i ≠ 0 → c ∣ i)
    (sB : ∀ i : ℤ, B.coeff i ≠ 0 → c ∣ i)
    (dr : ∀ i < 5*m, (2:ℤ) ∣ R.coeff i)
    (eq : ∀ i < 24*m, (2:ℤ) ∣
      (R^2+H*R+(1+H)*B+(LaurentPolynomial.C ε + (if c = s then T (-s-1) else 0) + (if s < 7 then T (-7) else 0))*T (16*m)+T (24*m-c)).coeff i) : False := by
  have ce : 2 ∣ c := by
    have ht : t ≠ 0 := by
      intro e
      rw [e,pow_zero] at hc
      omega
    rw [hc]
    exact dvd_pow_self 2 ht
  apply dyadic_descent m c t hm hc cm dvd H B R ε dh hh db cb sH sB (Offset.moM dr (by omega))
  intro i hi
  by_cases odd : i < 16*m ∧ ¬ 2 ∣ i
  · have zB : B.coeff i = 0 := by by_contra h; exact odd.2 (ce.trans (sB i h))
    have zHB := Offset.loMul dh db i (by omega)
    have eR := ds105_square R i
    rw [if_neg odd.2,sub_zero] at eR
    have eHR : (2:ℤ) ∣ (H*R).coeff i := by
      rw [mul_comm]
      exact Offset.moMul dr dh i (by omega)
    rw [add_mul,one_mul,← LaurentPolynomial.single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,zB,zHB,
      AddMonoidAlgebra.coeff_single,Finsupp.single_apply,T_apply,
      if_neg (by omega : 16*m ≠ i),if_neg (by omega : 24*m-c ≠ i),add_zero]
    exact dvd_add eR eHR
  have em :
      ((LaurentPolynomial.C ε + (if c = s then T (-s-1) else 0) +
        (if s < 7 then T (-7) else 0))*T (16*m)).coeff i =
      (LaurentPolynomial.C ε*T (16*m)).coeff i := by
    rw [mul_comm,Offset.sh,mul_comm (LaurentPolynomial.C ε),Offset.sh]
    simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
    have first : ((if c = s then T (-s-1) else 0 : ℤ[T;T⁻¹])).coeff (i-16*m) = 0 := by
      rcases lt_or_eq_of_le sc with lt | eq
      · simp [lt.ne]
      · rw [if_pos eq,Offset.ct,if_neg (by omega)]
    have second : ((if s < 7 then T (-7) else 0 : ℤ[T;T⁻¹])).coeff (i-16*m) = 0 := by
      split_ifs
      · rw [Offset.ct,if_neg (by omega)]
      · simp
    rw [first,second,add_zero,add_zero]
  have e := eq i hi
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,em] at e ⊢
  exact e

open LaurentPolynomial

private lemma bi105_tm (a : ℤ) (P : ℤ[T;T⁻¹]) (i : ℤ) :
    (T a * P).coeff i = P.coeff (i-a) := by
  conv_lhs => rw [show i = a+(i-a) by omega]
  rw [T, AddMonoidAlgebra.coeff_single_mul_add, one_mul]

private lemma bi105_one (i : ℤ) :
    (1 : ℤ[T;T⁻¹]).coeff i = if 0 = i then 1 else 0 := by
  rw [← LaurentPolynomial.T_zero, T_apply]

private lemma bi105_four (P : ℤ[T;T⁻¹]) (i : ℤ) : (4*P).coeff i = 4*P.coeff i := by
  rw [show 4*P=P+P+P+P by ring]
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  ring

private lemma bi105_lift (P : ℤ[T;T⁻¹]) (d : ∀ i, (4:ℤ) ∣ P.coeff i) :
    ∃ Y : ℤ[T;T⁻¹], P = 4*Y := by
  let Y : ℤ[T;T⁻¹] := AddMonoidAlgebra.ofCoeff (P.coeff.mapRange (fun z => z/4) (by decide))
  refine ⟨Y,LaurentPolynomial.ext fun i => ?_⟩
  rw [bi105_four]
  change P.coeff i = 4*(P.coeff i/4)
  have := d i
  omega

-- A positive offset after a leading bit adds exactly one to the binary digit sum.
private lemma bi105_merge (x a b : ℤ) (l r : ℕ) (le : l ≤ r)
    (ha : a = if (∃ j : ℕ, l ≤ j ∧ j < r ∧ x = 2^j) then 1 else 0)
    (hb : b = if (∃ j : ℕ, j < l ∧ x = 2^j) then 1 else 0) :
    a + b = if (x < 2^r ∧ ∃ j : ℕ, x = 2^j) then 1 else 0 := by
  rw [ha,hb]
  by_cases ex : ∃ j : ℕ, x = 2^j
  · obtain ⟨j,rfl⟩ := ex
    have inj (k : ℕ) : (2:ℤ)^j = 2^k ↔ j = k :=
      (pow_right_strictMono₀ (by decide : (1:ℤ) < 2)).injective.eq_iff
    have left : (∃ k : ℕ, l ≤ k ∧ k < r ∧ (2:ℤ)^j = 2^k) ↔ l ≤ j ∧ j < r := by
      constructor
      · rintro ⟨k,hk,hk',e⟩
        rw [(inj k).mp e]; exact ⟨hk,hk'⟩
      · exact fun h => ⟨j,h.1,h.2,rfl⟩
    have right : (∃ k : ℕ, k < l ∧ (2:ℤ)^j = 2^k) ↔ j < l := by
      constructor
      · rintro ⟨k,hk,e⟩
        exact ((inj k).mp e).symm ▸ hk
      · exact fun h => ⟨j,h,rfl⟩
    have both : (∃ k : ℕ, (2:ℤ)^j = 2^k) := ⟨j,rfl⟩
    simp only [left,right,both,and_true,pow_lt_pow_iff_right₀ (by decide : (1:ℤ) < 2)]
    split_ifs <;> omega
  · rw [if_neg (fun ⟨j,_,_,e⟩ => ex ⟨j,e⟩), if_neg (fun ⟨j,_,e⟩ => ex ⟨j,e⟩),
      if_neg (fun h => ex h.2), add_zero]

private lemma bi105_front (m : ℤ) (r t : ℕ) (ht : t+3 ≤ r) (eh : 16*m = 2^r)
    (Z G : ℤ[T;T⁻¹])
    (zc : ∀ i : ℤ, Z.coeff i = if (∃ j : ℕ, j ≤ t ∧ i = -(2^j:ℤ)) then 1 else 0)
    (gc : ∀ i : ℤ, G.coeff i = if (∃ j : ℕ, t < j ∧ j < r ∧ i = 16*m-2^j) then 1 else 0)
    (i : ℤ) :
    G.coeff i + Z.coeff (i-16*m) =
      if (0 < i ∧ ∃ j : ℕ, 16*m-i = 2^j) then 1 else 0 := by
  simp only [show 0 < i ↔ 16*m-i < 2^r by omega]
  refine bi105_merge _ _ _ (t+1) r (by omega) ?_ ?_
  · rw [gc]
    refine if_congr (exists_congr fun j => ?_) rfl rfl
    omega
  · rw [zc]
    refine if_congr (exists_congr fun j => ?_) rfl rfl
    omega

private lemma bi105_back (m c : ℤ) (r t : ℕ) (ht : t+3 ≤ r)
    (eh : 8*m = 2^(r-1)) (ec : c = 2^t)
    (Z H : ℤ[T;T⁻¹])
    (zc : ∀ i : ℤ, Z.coeff i = if (∃ j : ℕ, j ≤ t ∧ i = -(2^j:ℤ)) then 1 else 0)
    (hc : ∀ i : ℤ, H.coeff i = if (∃ j : ℕ, t ≤ j ∧ j+1 < r ∧ i = 16*m-2^j) then 1 else 0)
    (i : ℤ) :
    H.coeff (i-8*m) + (Z-T (-c)).coeff (i-24*m) =
      if (16*m < i ∧ ∃ j : ℕ, 24*m-i = 2^j) then 1 else 0 := by
  simp only [show 16*m < i ↔ 24*m-i < 2^(r-1) by omega]
  refine bi105_merge _ _ _ t (r-1) (by omega) ?_ ?_
  · rw [hc]
    refine if_congr (exists_congr fun j => ?_) rfl rfl
    omega
  · rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,zc,T_apply]
    by_cases cut : -c = i-24*m
    · have off : ¬∃ j : ℕ, j < t ∧ 24*m-i = 2^j := by
        rintro ⟨j,hj,h⟩
        have := pow_lt_pow_right₀ (by decide : (1:ℤ) < 2) hj
        omega
      rw [if_pos (show ∃ j : ℕ, j ≤ t ∧ i-24*m = -(2^j:ℤ) from ⟨t,le_rfl,by omega⟩),
        if_pos cut, if_neg off, sub_self]
    · rw [if_neg cut, sub_zero]
      refine if_congr (exists_congr fun j => ?_) rfl rfl
      by_cases hj : j = t
      · subst j; omega
      · omega

private lemma bi105_z (c s : ℤ) (t : ℕ) (ec : c = 2^t) (sc : c ≤ s) (cs : s < 2*c)
    (Z : ℤ[T;T⁻¹])
    (zc : ∀ i : ℤ, Z.coeff i = if (∃ j : ℕ, j ≤ t ∧ i = -(2^j:ℤ)) then 1 else 0)
    (i : ℤ) :
    Z.coeff i = if (-s ≤ i ∧ ∃ j : ℕ, -i = 2^j) then 1 else 0 := by
  rw [zc]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨j,hj,e⟩
    have := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hj
    exact ⟨by omega,j,by omega⟩
  · rintro ⟨e,j,hj⟩
    refine ⟨j,?_,by omega⟩
    by_contra! h
    have lo := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (show t+1 ≤ j by omega)
    rw [pow_succ] at lo
    omega

private lemma bi105_gap (m : ℤ) (r : ℕ) (eh : 16*m = 2^r) (eh' : 8*m = 2^(r-1))
    (x : ℤ) (lo : 8*m < x) (hi : x < 16*m) : ¬∃ j : ℕ, x = 2^j := by
  rintro ⟨j,rfl⟩
  have lj := (pow_lt_pow_iff_right₀ (by decide : (1:ℤ) < 2)).mp (eh'.symm.trans_lt lo)
  have uj := (pow_lt_pow_iff_right₀ (by decide : (1:ℤ) < 2)).mp (hi.trans_eq eh)
  omega

private lemma bi105_nonpos (x : ℤ) (hx : x ≤ 0) : ¬∃ j : ℕ, x = 2^j := by
  rintro ⟨j,rfl⟩
  exact (not_lt.mpr hx) (by positivity)

-- The intervals are separated by the dyadic points 2h, h and h/2
-- in the variable 2h-i. Only the two exact leading powers are special.

namespace Cat
variable (n : ℕ) (s : ℤ)
    (V : ℕ → ℤ) (vz : (16:ℤ) ∣ V 1)
    (vr : ∀ j, 2 ≤ j → j ≤ n →
      (64:ℤ) ∣ 4*(V j + 2*V (j-1))-((j.centralBinom^2/(j+1) : ℕ) : ℤ))
    (v : ℤ → ℤ)
    (vc : ∀ j : ℤ, v j = (if ∃ i : ℕ, j = 2^i then 1 else 0) +
      (if j = 1 then -1 else 0) + (if j = 2 then 2 else 0) +
      (if j = 3 then 3 else 0) + (if j = 4 then 2 else 0) + (if j = 7 then 2 else 0))
    (vb : ∀ j : ℕ, 0 < j → j ≤ n → (4:ℤ) ∣ V j - v j)

include vc in
lemma tail (x : ℤ) (hx : 7 < x ∨ x ≤ 0) :
    v x = if (∃ i : ℕ, x = 2^i) then 1 else 0 := by
  rw [vc]
  simp only [if_neg (show x ≠ 1 by omega),if_neg (show x ≠ 2 by omega),
    if_neg (show x ≠ 3 by omega),if_neg (show x ≠ 4 by omega),if_neg (show x ≠ 7 by omega),
    add_zero]

include vc in
lemma nonpos (x : ℤ) (hx : x ≤ 0) : v x = 0 := by
  rw [tail v vc x (.inr hx),if_neg (bi105_nonpos x hx)]

include vc in
lemma gap (r : ℕ) (x : ℤ) (hx : 7 < x) (l : 2^r < x) (h : x < 2^(r+1)) :
    v x = 0 := by
  rw [tail v vc x (.inl hx)]
  refine if_neg ?_
  rintro ⟨j,e⟩
  rcases le_or_gt j r with p|p
  · have := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) p
    omega
  · have := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (show r+1 ≤ j by omega)
    omega

include vc vb vr in
lemma at_power (r : ℕ) (hr : 6 ≤ r) (le : 2^r ≤ n) : (8:ℤ) ∣ V (2^r) - 1 := by
  have large := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have a := vb (2^r-1) (by omega) (by omega)
  have e : (2:ℤ)^(r-1)*2 = ↑((2:ℕ)^r) := by
    rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ r)]
    push_cast; rfl
  have t := gap v vc (r-1) (↑((2:ℕ)^r-1)) (by omega) (by omega)
    (by rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]; exact_mod_cast (show (2:ℕ)^r-1 < 2^r by omega))
  rw [t] at a
  have c := cat_zero r hr
  have p := vr (2^r) (by omega) le
  omega

include vc vb vr vz in
lemma shifted (r k : ℕ) (hr : 6 ≤ r) (hk : k < 2^r) (kp : 0 < k) (le : 2^r+k ≤ n) :
    (16:ℤ) ∣ V (2^r+k) - 4*v k := by
  have large := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have a : (16:ℤ) ∣ V (2^r+k) - 4*V k := by
    induction k with
    | zero => omega
    | succ k ih =>
      have c := cat_shift r (k+1) hr hk kp
      have p := vr (2^r+(k+1)) (by omega) le
      rw [show 2^r+(k+1)-1=2^r+k by omega] at p
      by_cases z : k = 0
      · subst k
        have b := at_power n V vr v vc vb r hr (by omega)
        rw [show (0+1:ℕ).centralBinom^2/(0+1+1) = 2 by decide] at c
        simp only [Nat.zero_add,Nat.add_zero] at p c ⊢
        omega
      have q := vr (k+1) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at q
      have b := ih (by omega) (by omega) (by omega)
      omega
  have b := vb k kp (by omega)
  omega

lemma convert_basic (n : ℕ) (V : ℕ → ℤ)
    (b : ∀ j : ℕ, 0 < j → j ≤ n →
      (4:ℤ) ∣ V j - ((if ∃ i : ℕ, j = 2^i then 1 else 0) +
      (if j = 1 then -1 else 0) + (if j = 2 then 2 else 0) +
      (if j = 3 then 3 else 0) + (if j = 4 then 2 else 0) + (if j = 7 then 2 else 0)))
    (v : ℤ → ℤ)
    (vc : ∀ j : ℤ, v j = (if ∃ i : ℕ, j = 2^i then 1 else 0) +
      (if j = 1 then -1 else 0) + (if j = 2 then 2 else 0) +
      (if j = 3 then 3 else 0) + (if j = 4 then 2 else 0) + (if j = 7 then 2 else 0))
    (j : ℕ) (hj : 0 < j) (jn : j ≤ n) : (4:ℤ) ∣ V j - v j := by
  rw [vc]
  norm_cast
  push_cast
  exact b j hj jn

lemma int_info (m s : ℤ) (hm : 8 ≤ m) (hs : 4 ≤ s) (W : ℤ[T;T⁻¹])
    (wc : ∀ i : ℤ, (64:ℤ) ∣ 4*(W.coeff i + 2*W.coeff (i+1)) -
        (if -s ≤ i ∧ i < 32*m-1 then
           (((32*m-i).toNat.centralBinom^2 / ((32*m-i).toNat+1) : ℕ) : ℤ) else 0))
    (wh : ∀ i ≥ 32*m, W.coeff i = 0)
    (v : ℤ → ℤ)
    (vc : ∀ j : ℤ, v j = (if ∃ i : ℕ, j = 2^i then 1 else 0) +
      (if j = 1 then -1 else 0) + (if j = 2 then 2 else 0) +
      (if j = 3 then 3 else 0) + (if j = 4 then 2 else 0) + (if j = 7 then 2 else 0)) :
    (∀ i : ℤ, -s ≤ i → (4:ℤ) ∣ W.coeff i - v (32*m-i)) ∧
    (∀ (i : ℤ) (r : ℕ), 6 ≤ r → -s ≤ i → 32*m-i = 2^r → (8:ℤ) ∣ W.coeff i - 1) ∧
    (∀ (i : ℤ) (r : ℕ), 6 ≤ r → -s ≤ i → 2^r < 32*m-i → 32*m-i < 2^(r+1) →
      (16:ℤ) ∣ W.coeff i - 4*v (32*m-i-2^r)) := by
  let V (j : ℕ) := W.coeff (32*m-j)
  let n := (32*m+s).toNat
  have vz : (16:ℤ) ∣ V 1 := by
    have d := wc (32*m-1)
    rw [if_neg (fun h => (lt_irrefl _) h.2),wh (32*m-1+1) (by omega)] at d
    dsimp [V];omega
  have vr (j : ℕ) (hj : 2 ≤ j) (jn : j ≤ n) :
      (64:ℤ) ∣ 4*(V j + 2*V (j-1))-((j.centralBinom^2/(j+1) : ℕ) : ℤ) := by
    dsimp [n] at jn
    have d := wc (32*m-j)
    rw [if_pos (by omega),show (32*m-(32*m-j)).toNat = j by omega,
      show 32*m-j+1=32*m-↑(j-1:ℕ) by omega] at d
    exact d
  have b := convert_basic n V (cat109_basic n V vz vr) v vc
  refine ⟨?_,?_,?_⟩
  · intro i hi
    by_cases q : i < 32*m
    · have a := b (32*m-i).toNat (by omega) (by dsimp [n];omega)
      dsimp [V] at a
      rw [show 32*m-↑(32*m-i).toNat = i by omega,show (↑(32*m-i).toNat:ℤ) = 32*m-i by omega] at a
      exact a
    rw [wh i (by omega),nonpos v vc _ (by omega)]
    simp
  · intro i r hr hi e
    have p : 32*m-i = ↑((2:ℕ)^r) := by push_cast;exact e
    have a := at_power n V vr v vc b r hr (by dsimp [n];omega)
    dsimp [V] at a
    rwa [show 32*m-2^r = i by omega] at a
  · intro i r hr hi l h
    let k := (32*m-i-2^r).toNat
    have ek : (k:ℤ) = 32*m-i-2^r := by dsimp [k];omega
    have e : (2:ℤ)^r = ↑((2:ℕ)^r) := by push_cast; rfl
    rw [pow_succ] at h
    have a := shifted n V vz vr v vc b r k hr (by omega) (by omega) (by dsimp [n];omega)
    dsimp [V] at a
    rwa [show 32*m-(2^r+↑k) = i by omega,ek] at a

-- Moving down one index multiplies the residue by -2. Starting at a
-- multiple of four leaves at most one nonzero residue below -s.
include vc in
lemma beyond (c s : ℤ) (t : ℕ) (hs : 4 ≤ s) (ec : c = 2^t) (sc : c ≤ s) (cs : s < 2*c)
    (W : ℤ[T;T⁻¹]) (w0 : (16:ℤ) ∣ W.coeff (-s) - 4*v s)
    (w : ∀ i < -s, (16:ℤ) ∣ W.coeff i + 2*W.coeff (i+1))
    (i : ℤ) (hi : i < -s) :
    (16:ℤ) ∣ W.coeff i - 8*(if c = s ∧ i = -s-1 then 1 else 0) := by
  have wi := w i hi
  by_cases e : i = -s-1
  · have bit : (∃ j : ℕ, s = 2^j) ↔ c = s := by
      constructor
      · rintro ⟨j,hj⟩
        rcases le_or_gt j t with l|l
        · have := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) l
          omega
        · have p := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (show t+1 ≤ j by omega)
          rw [pow_succ] at p
          omega
      · exact fun h => ⟨t,h.symm.trans ec⟩
    rw [show i+1 = -s by omega] at wi
    rw [vc,if_neg (show s ≠ 1 by omega),if_neg (show s ≠ 2 by omega),
      if_neg (show s ≠ 3 by omega),if_congr bit rfl rfl] at w0
    split_ifs at w0 ⊢ <;> omega
  have d4 (j : ℤ) (hj : j ≤ -s) : (4:ℤ) ∣ W.coeff j := by
    rcases hj.eq_or_lt with he|hl
    · rw [he]; omega
    have p := w j hl
    by_cases h : j+1 = -s
    · rw [h] at p; omega
    have q := w (j+1) (by omega)
    omega
  rw [if_neg (by omega)]
  have p := w (i+1) (by omega)
  have q := d4 (i+1+1) (by omega)
  omega

include vc in
theorem amended (m c s : ℤ) (r t : ℕ) (hm : 8 ≤ m) (hs : 4 ≤ s) (su : c ≤ 2*m) (hr : 4 ≤ r)
    (ht : t+3 ≤ r) (eh : 16*m = 2^r) (ec : c = 2^t)
    (sc : c ≤ s) (cs : s < 2*c)
    (Z G H : ℤ[T;T⁻¹])
    (zc : ∀ i : ℤ, Z.coeff i = if (∃ j : ℕ, j ≤ t ∧ i = -(2^j:ℤ)) then 1 else 0)
    (gc : ∀ i : ℤ, G.coeff i = if (∃ j : ℕ, t < j ∧ j < r ∧ i = 16*m-2^j) then 1 else 0)
    (hc : ∀ i : ℤ, H.coeff i = if (∃ j : ℕ, t ≤ j ∧ j+1 < r ∧ i = 16*m-2^j) then 1 else 0)
    : ∃ Z' : ℤ[T;T⁻¹],
      (∀ i < -(2*m), Z'.coeff i = 0) ∧
      (∀ i : ℤ, Z'.coeff i = if -s ≤ i then v (-i) else if i = -7 then 2 else 0) ∧
      (∀ i : ℤ, (1 + T (16*m)*(1+G)+T (32*m)*Z').coeff i =
        (if 0 = i then 1 else 0) + (if 0 = i-16*m then 1 else 0)
          + (if 16*m < i then v (32*m-i) else 0)) ∧
      (∀ i : ℤ, (Z'+G+T (16*m)*Z'+T (8*m)*H+T (24*m)*(Z'-T (-c))).coeff i =
        Z'.coeff i + (if 0 < i then v (16*m-i) else 0)
          + (if 16*m < i then v (24*m-i) else 0)) := by
  have eh' : 8*m = 2^(r-1) := by
    have e : (2:ℤ)^(r-1)*2 = 2^r := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ r)]
    omega
  let Z' := Z + LaurentPolynomial.C (-1:ℤ)*T (-1) +
    LaurentPolynomial.C (2:ℤ)*T (-2) + LaurentPolynomial.C (3:ℤ)*T (-3) +
    LaurentPolynomial.C (2:ℤ)*T (-4) + LaurentPolynomial.C (2:ℤ)*T (-7)
  have changeZ (i : ℤ) : Z'.coeff i = Z.coeff i +
      (if -i = 1 then -1 else 0) + (if -i = 2 then 2 else 0) +
      (if -i = 3 then 3 else 0) + (if -i = 4 then 2 else 0) + (if -i = 7 then 2 else 0) := by
    simp only [Z',← LaurentPolynomial.single_eq_C_mul_T,AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,
      show -1 = i ↔ -i = 1 by omega, show -2 = i ↔ -i = 2 by omega,
      show -3 = i ↔ -i = 3 by omega, show -4 = i ↔ -i = 4 by omega, show -7 = i ↔ -i = 7 by omega]
  have z' (i : ℤ) : Z'.coeff i = if -s ≤ i then v (-i) else if i = -7 then 2 else 0 := by
    rw [changeZ,bi105_z c s t ec sc cs Z zc]
    by_cases h : -s ≤ i
    · simp only [h,true_and,if_true,vc]
    · simp only [h,false_and,if_false,if_neg (by omega : -i ≠ 1),
        if_neg (by omega : -i ≠ 2),if_neg (by omega : -i ≠ 3),if_neg (by omega : -i ≠ 4),
        show -i = 7 ↔ i = -7 by omega,zero_add]
  have delta (x a : ℤ) (ha : 7 < a) :
      Z'.coeff (-x) - Z.coeff (-x) + (if x < a ∧ ∃ j : ℕ, x = 2^j then 1 else 0) =
      if x < a then v x else 0 := by
    rw [changeZ, neg_neg]
    by_cases h : x < a
    · simp only [h,true_and,if_true,vc]
      ring
    · simp only [h,false_and,if_false,if_neg (by omega : x ≠ 1),
        if_neg (by omega : x ≠ 2),if_neg (by omega : x ≠ 3),if_neg (by omega : x ≠ 4),
        if_neg (by omega : x ≠ 7),add_zero,sub_self]
  have front (i : ℤ) : G.coeff i + Z'.coeff (i-16*m) =
      if 0 < i then v (16*m-i) else 0 := by
    have d := delta (16*m-i) (16*m) (by omega)
    simp only [show -(16*m-i) = i-16*m by omega,show 16*m-i < 16*m ↔ 0 < i by omega] at d
    rw [← bi105_front m r t ht eh Z G zc gc i] at d
    omega
  have back (i : ℤ) : H.coeff (i-8*m) + (Z'-T (-c)).coeff (i-24*m) =
      if 16*m < i then v (24*m-i) else 0 := by
    have d := delta (24*m-i) (8*m) (by omega)
    simp only [show -(24*m-i) = i-24*m by omega,show 24*m-i < 8*m ↔ 16*m < i by omega] at d
    rw [← bi105_back m c r t ht eh' ec Z H zc hc i] at d
    simp only [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply] at d ⊢
    omega
  refine ⟨Z',?_,z',?_,?_⟩
  · intro i hi
    have h : ¬ ∃ j : ℕ, j ≤ t ∧ i = -(2^j:ℤ) := by
      rintro ⟨j,hj,e⟩
      have := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hj
      omega
    rw [changeZ, zc, if_neg h]
    split_ifs <;> omega
  · intro i
    have fr := front (i-16*m)
    simp only [show i-16*m-16*m = i-32*m by omega, show 0 < i-16*m ↔ 16*m < i by omega,
      show 16*m-(i-16*m) = 32*m-i by omega] at fr
    simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,bi105_tm,bi105_one]
    rw [← fr]
    ring
  · intro i
    simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,bi105_tm]
    rw [← front i, ← back i]
    ring

include vc in
lemma bounds (m c s : ℤ) (r t : ℕ) (hm : 8 ≤ m) (hr : 7 ≤ r)
    (hs : 4 ≤ s) (su : s+5 ≤ 4*m) (eh : 16*m = 2^r) (ec : c = 2^t)
    (sc : c ≤ s) (cs : s < 2*c)
    (W : ℤ[T;T⁻¹])
    (wc : ∀ i : ℤ, (64:ℤ) ∣ 4*(W.coeff i + 2*W.coeff (i+1)) -
        (if -s ≤ i ∧ i < 32*m-1 then
           (((32*m-i).toNat.centralBinom^2 / ((32*m-i).toNat+1) : ℕ) : ℤ) else 0))
    (wh : ∀ i ≥ 32*m, W.coeff i = 0)
    (i z p l a : ℤ)
    (zc : z = if -s ≤ i then v (-i) else if i = -7 then 2 else 0)
    (pc : p = (if 0 = i then 1 else 0) + (if 0 = i-16*m then 1 else 0)
      + (if 16*m < i then v (32*m-i) else 0))
    (lc : l = z + (if 0 < i then v (16*m-i) else 0)
      + (if 16*m < i then v (24*m-i) else 0))
    (ac : a = z + 2*(if c = s ∧ i = -s-1 then 1 else 0)
                + 2*(if s < 7 ∧ i = -7 then 1 else 0)) :
    4 ∣ W.coeff i-p ∧ (i < 8*m → i ≠ 0 → 16 ∣ W.coeff i-p-4*a) ∧
      (i < 24*m → 8 ∣ W.coeff i-p-4*l) := by
  obtain ⟨basic,pow,off⟩ := int_info m s hm hs W wc wh v vc
  have eh' : 8*m = 2^(r-1) := by
    have e : (2:ℤ)^(r-1)*2 = 2^r := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ r)]
    omega
  have eh2 : (2:ℤ)^(r+1) = 32*m := by rw [pow_succ];omega
  have up (j : ℤ) (jl : -s ≤ j) (ju : j < 0) : (16:ℤ) ∣ W.coeff j - 4*v (-j) := by
    have a1 := off j (r+1) (by omega) jl (by omega) (by rw [pow_succ];omega)
    rwa [show 32*m-j-2^(r+1) = -j by omega] at a1
  by_cases neg : i < 0
  · have zp : p = 0 := by split_ifs at pc <;> omega
    have zl : l = z := by split_ifs at lc <;> omega
    by_cases start : -s ≤ i
    · have b := up i start neg
      rw [if_pos start] at zc
      split_ifs at ac <;> omega
    have b := up (-s) le_rfl (by omega)
    rw [neg_neg] at b
    have d := beyond v vc c s t hs ec sc cs W b (by
      intro j hj
      have q := wc j
      rw [if_neg (fun h => (by omega : ¬ -s ≤ j) h.1)] at q
      omega) i (by omega)
    rw [if_neg start] at zc
    split_ifs at zc ac d <;> omega
  have zz : z = 0 := by rw [zc,if_pos (by omega),nonpos v vc _ (by omega)]
  have za : a = 0 := by split_ifs at ac <;> omega
  by_cases zero : i = 0
  · have b := pow i (r+1) (by omega) (by omega) (by omega)
    split_ifs at pc lc <;> omega
  rcases lt_trichotomy i (16*m) with low | eq | high
  · have b := off i r (by omega) (by omega) (by omega) (by omega)
    rw [show 32*m-i-2^r = 16*m-i by omega] at b
    simp only [if_neg (show 0 ≠ i by omega),if_neg (show 0 ≠ i-16*m by omega),
      if_neg (show ¬16*m < i by omega),if_pos (show 0 < i by omega)] at pc lc
    by_cases sh : i < 8*m
    · have d := gap v vc (r-1) (16*m-i) (by omega) (by omega)
        (by rw [Nat.sub_add_cancel (by omega : 1 ≤ r)];omega)
      omega
    omega
  · have b := pow i r (by omega) (by omega) (by omega)
    have d := nonpos v vc (16*m-i) (by omega)
    split_ifs at pc lc <;> omega
  · have b := basic i (by omega)
    have d := nonpos v vc (16*m-i) (by omega)
    simp only [if_neg (show 0 ≠ i by omega),if_neg (show 0 ≠ i-16*m by omega),
      if_pos high,if_pos (show 0 < i by omega)] at pc lc
    by_cases short : i < 24*m
    · have q := off i (r-1) (by omega) (by omega) (by omega)
        (by rw [Nat.sub_add_cancel (by omega : 1 ≤ r)];omega)
      rw [show 32*m-i-2^(r-1) = 24*m-i by omega] at q
      have d' := gap v vc (r-1) (32*m-i) (by omega) (by omega)
        (by rw [Nat.sub_add_cancel (by omega : 1 ≤ r)];omega)
      omega
    omega

private lemma bi105_finish (m : ℤ) (hm : 1 ≤ m) (W P L Z : ℤ[T;T⁻¹])
    (zero : L.coeff 0 = Z.coeff 0)
    (bounds : ∀ i, 4 ∣ W.coeff i - P.coeff i ∧
      (i < 8*m → i ≠ 0 → 16 ∣ W.coeff i - P.coeff i - 4*Z.coeff i) ∧
      (i < 24*m → 8 ∣ W.coeff i - P.coeff i - 4*L.coeff i)) :
    ∃ (Y : ℤ[T;T⁻¹]) (ε : ℤ), W = P+4*Y ∧
      (∀ i < 8*m, (4:ℤ) ∣ (Y-Z-2*LaurentPolynomial.C ε).coeff i) ∧
      (∀ i < 24*m, (2:ℤ) ∣ (Y-L).coeff i) := by
  obtain ⟨Y,hy⟩ := bi105_lift (W-P) (by
    intro i
    rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply]
    exact (bounds i).1)
  have eq (i : ℤ) : W.coeff i - P.coeff i = 4*Y.coeff i := by
    have e := congrArg (fun Q : ℤ[T;T⁻¹] => Q.coeff i) hy
    rwa [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,bi105_four] at e
  have two (i : ℤ) (hi : i < 24*m) : 2 ∣ Y.coeff i - L.coeff i := by
    have d := (bounds i).2.2 hi
    rw [eq] at d
    omega
  refine ⟨Y,(Y.coeff 0-Z.coeff 0)/2,by rw [← hy]; ring, ?_, ?_⟩
  · intro i hi
    simp only [two_mul,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,
      AddMonoidAlgebra.coeff_add,Finsupp.add_apply,LaurentPolynomial.C_apply]
    by_cases hz : i = 0
    · subst i
      have d := two 0 (by omega)
      rw [zero] at d
      rw [if_pos rfl]
      omega
    · rw [if_neg hz]
      have d := (bounds i).2.1 hi hz
      rw [eq] at d
      omega
  · intro i hi
    rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply]
    exact two i hi


theorem binary_y (m c s : ℤ) (r t : ℕ) (hm : 8 ≤ m) (hr : 7 ≤ r) (hs : 4 ≤ s) (su : s+5 ≤ 4*m) (cm : c ≤ 2*m)
    (ht : t+3 ≤ r) (eh : 16*m = 2^r) (ec : c = 2^t)
    (sc : c ≤ s) (cs : s < 2*c)
    (Z G H W : ℤ[T;T⁻¹])
    (zc : ∀ i : ℤ, Z.coeff i = if (∃ j : ℕ, j ≤ t ∧ i = -(2^j:ℤ)) then 1 else 0)
    (gc : ∀ i : ℤ, G.coeff i = if (∃ j : ℕ, t < j ∧ j < r ∧ i = 16*m-2^j) then 1 else 0)
    (hc : ∀ i : ℤ, H.coeff i = if (∃ j : ℕ, t ≤ j ∧ j+1 < r ∧ i = 16*m-2^j) then 1 else 0)
    (wc : ∀ i : ℤ, (64:ℤ) ∣ 4*(W.coeff i + 2*W.coeff (i+1)) -
        (if -s ≤ i ∧ i < 32*m-1 then
           (((32*m-i).toNat.centralBinom^2 / ((32*m-i).toNat+1) : ℕ) : ℤ) else 0))
    (wh : ∀ i ≥ 32*m, W.coeff i = 0)
    :
    ∃ (Z Y : ℤ[T;T⁻¹]) (ε : ℤ),
      (∀ i < -(2*m), Z.coeff i = 0) ∧
      W = 1 + T (16*m)*(1+G)+T (32*m)*Z + 4*Y ∧
      (∀ i < 8*m, (4:ℤ) ∣ (Y-Z-2*(LaurentPolynomial.C ε + (if c = s then T (-s-1) else 0) + (if s < 7 then T (-7) else 0))).coeff i) ∧
      (∀ i < 24*m, (2:ℤ) ∣ (Y-(Z+G+T (16*m)*Z+T (8*m)*H+
        T (24*m)*(Z-T (-c)))).coeff i) := by
  let v (j : ℤ) := (if ∃ i : ℕ, j = 2^i then (1:ℤ) else 0) +
      (if j = 1 then -1 else 0) + (if j = 2 then 2 else 0) +
      (if j = 3 then 3 else 0) + (if j = 4 then 2 else 0) + (if j = 7 then 2 else 0)
  obtain ⟨Z',dz,z',pc,lc⟩ := amended v (fun _ => rfl) m c s r t hm hs cm (by omega)
    ht eh ec sc cs Z G H zc gc hc
  let P := 1 + T (16*m)*(1+G)+T (32*m)*Z'
  let L := Z'+G+T (16*m)*Z'+T (8*m)*H+T (24*m)*(Z'-T (-c))
  let I : ℤ[T;T⁻¹] := if c = s then T (-s-1) else 0
  let J : ℤ[T;T⁻¹] := if s < 7 then T (-7) else 0
  let A := Z' + 2*I + 2*J
  have ac (i : ℤ) : A.coeff i = Z'.coeff i + 2*(if c = s ∧ i = -s-1 then 1 else 0)
                + 2*(if s < 7 ∧ i = -7 then 1 else 0) := by
    have d (p : Prop) [Decidable p] (e : ℤ) :
        (if p then T e else (0 : ℤ[T;T⁻¹])).coeff i = if p ∧ i = e then 1 else 0 := by
      by_cases a : p
      · rw [if_pos a, T_apply];simp [a,eq_comm]
      simp [a]
    simp only [A,I,J,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,Offset.c2,d]
  have zero : L.coeff 0 = A.coeff 0 := by
    dsimp only [L]
    rw [ac,lc]
    rw [if_neg (show ¬(c = s ∧ 0 = -s-1) by omega),if_neg (show ¬(s < 7 ∧ (0:ℤ) = -7) by omega),
      if_neg (show ¬(0:ℤ) < 0 by omega),if_neg (show ¬16*m < 0 by omega)]
    ring
  obtain ⟨Y,ε,form,y4,y2⟩ := bi105_finish m (by omega) W P L A zero
    (fun i => bounds v (fun _ => rfl) m c s r t hm hr hs su eh ec sc cs W wc wh
      i _ _ _ _ (z' i) (pc i) (lc i) (ac i))
  refine ⟨Z',Y,ε,dz,form,?_,y2⟩
  change ∀ i < 8*m, (4:ℤ) ∣ (Y-Z'-2*(LaurentPolynomial.C ε+I+J)).coeff i
  rw [show Y-Z'-2*(LaurentPolynomial.C ε+I+J) = Y-A-2*LaurentPolynomial.C ε by dsimp [A];ring]
  exact y4

end Cat

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/17075
-- Credit: @LDJAI for A115257Lift and the central binomial valuation.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386068
-- Credit: @dchaplinsky for the lift and the binary coefficient pattern.

open A115257Lift in

private lemma br109_raw (n : ℕ) (hn : 2 ≤ n) (F : ℤ[X]) (e :
    F = ∑ i ∈ range (n+1), Polynomial.C (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ℤ) * X^i) :
    ∃ W : ℤ[X], F = X^(n-1)*(X+2) + 4*W ∧
      ∀ i, 4*W.coeff i = if i < n-1 then (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ℤ) else 0 := by
  let a (j : ℕ) := ((j.centralBinom^2 / (j+1) : ℕ) : ℤ)
  have c (i : ℕ) : (F-X^(n-1)*(X+2)).coeff i =
      if i < n-1 then a (n-i) else 0 := by
    change F = ∑ j ∈ range (n+1), Polynomial.C (a (n-j)) * X^j at e
    rw [e,coeff_sub,coeff_revInt a,mul_add,← pow_succ, Nat.sub_add_cancel (by omega),
      mul_comm _ (2:ℤ[X]),← C_ofNat (R := ℤ) 2, coeff_add,coeff_X_pow,coeff_C_mul_X_pow]
    by_cases hz : i = n
    · subst i
      simp [show n ≠ n-1 by omega,show a 0 = 1 by decide]
    by_cases ho : i = n-1
    · subst i
      simp [show n-1 ≤ n by omega,show n-1 ≠ n by omega,show n-(n-1)=1 by omega,
        show a 1 = 2 by decide]
    by_cases hi : i < n-1
    · simp [hi,show i ≤ n by omega,hz,ho]
    · simp [hi,show ¬ i ≤ n by omega,hz,ho]
  have dvd : Polynomial.C (4:ℤ) ∣ F-X^(n-1)*(X+2) := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [c]
    split
    · dsimp [a]
      exact_mod_cast A115257Power.aN_four_dvd_Q (n-i) (by omega)
    · exact dvd_zero _
  obtain ⟨W,hw⟩ := dvd
  refine ⟨W,by rw [← C_ofNat (R := ℤ) 4,← hw]; ring,?_⟩
  intro i
  have ci := c i
  rw [hw,coeff_C_mul] at ci
  exact ci

open LaurentPolynomial

private lemma br109_shift (P : ℤ[X]) (k i : ℤ) :
    (T k * P.toLaurent).coeff i = if k ≤ i then P.coeff (i-k).toNat else 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    rw [_root_.map_add,mul_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hp,hq,
      Polynomial.coeff_add]
    split <;> simp
  | monomial n a =>
    rw [Polynomial.toLaurent_C_mul_T,T_mul,mul_T_assoc,← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single,Finsupp.single_apply,Polynomial.coeff_monomial]
    split_ifs <;> first | rfl | omega

private lemma br109_equation (h s u : ℕ) (hu : 2*u ≤ s) (a d : ℤ[X]) :
    T (-(s:ℤ)) * (X^(h+u)*d - X^(s-2*u)*a^2 + 2*a*d).toLaurent =
      T (h:ℤ)*(T ((u:ℤ)-s)*d.toLaurent) - (T (-(u:ℤ))*a.toLaurent)^2 +
      2*(T (-(u:ℤ))*a.toLaurent)*(T ((u:ℤ)-s)*d.toLaurent) := by
  have e₁ : (T (-(s:ℤ)) * T (↑(h+u:ℕ)) : ℤ[T;T⁻¹]) = T (h:ℤ)*T ((u:ℤ)-s) := by
    rw [← T_add,← T_add]
    congr 1
    omega
  have e₂ : (T (-(s:ℤ)) * T (↑(s-2*u:ℕ)) : ℤ[T;T⁻¹]) = T (-(u:ℤ))^2 := by
    rw [← T_add,T_pow]
    congr 1
    omega
  have e₃ : (T (-(s:ℤ)) : ℤ[T;T⁻¹]) = T (-(u:ℤ))*T ((u:ℤ)-s) := by
    rw [← T_add]
    congr 1
    omega
  simp only [_root_.map_add,_root_.map_sub,_root_.map_mul,Polynomial.toLaurent_X_pow,map_ofNat]
  rw [_root_.map_pow]
  linear_combination d.toLaurent * e₁ - a.toLaurent^2 * e₂ + 2*a.toLaurent*d.toLaurent * e₃

-- Shift by s+5 to account for the five extra powers in the multiplier.
-- Multiplying once more by X+2 removes the multiplier modulo 64.
private lemma br109_residue (h s : ℕ) (W V F : ℤ[X])
    (idn : 4*(X*W+2*W) = 4*(X^6*V)-64*F)
    (w : ∀ i, 4*V.coeff i = if i < 2*h+s-1 then
       (((2*h+s-i).centralBinom^2 / (2*h+s-i+1) : ℕ) : ℤ) else 0) :
    ∀ i : ℤ, (64:ℤ) ∣ 4*((T (-((s+5:ℕ):ℤ))*W.toLaurent).coeff i +
      2*(T (-((s+5:ℕ):ℤ))*W.toLaurent).coeff (i+1)) -
        (if -(s:ℤ) ≤ i ∧ i < 2*(h:ℤ)-1 then
           (((2*(h:ℤ)-i).toNat.centralBinom^2 / ((2*(h:ℤ)-i).toNat+1) : ℕ) : ℤ) else 0) := by
  have low (i : ℤ) (hi : i < -(s:ℤ)-5) : (T (-((s+5:ℕ):ℤ))*W.toLaurent).coeff i = 0 := by
    rw [br109_shift,if_neg (by omega)]
  intro i
  by_cases lt : i < -(s:ℤ)-6
  · rw [low _ (by omega),low _ (by omega),if_neg (by omega)]
    simp
  let j := (i+1- -((s+5:ℕ):ℤ)).toNat
  have hi1 : (T (-((s+5:ℕ):ℤ))*W.toLaurent).coeff (i+1) = W.coeff j := by
    rw [br109_shift,if_pos (by omega)]
  have hi0 : (T (-((s+5:ℕ):ℤ))*W.toLaurent).coeff i = (X*W).coeff j := by
    rw [br109_shift,← pow_one (X:ℤ[X]),coeff_X_pow_mul']
    dsimp only [j]
    split_ifs
    · congr 1
      omega
    · omega
    · omega
    · rfl
  have hv : 4*(X^6*V).coeff j = if -(s:ℤ) ≤ i ∧ i < 2*(h:ℤ)-1 then
           (((2*(h:ℤ)-i).toNat.centralBinom^2 / ((2*(h:ℤ)-i).toNat+1) : ℕ) : ℤ) else 0 := by
    have jv : (j:ℤ) = i+s+6 := by dsimp [j]; omega
    rw [coeff_X_pow_mul']
    by_cases hj : 6 ≤ j
    · rw [if_pos hj,w]
      split_ifs
      · rw [show 2*h+s-(j-6) = (2*(h:ℤ)-i).toNat by omega]
      · omega
      · omega
      · rfl
    · rw [if_neg hj,if_neg (by omega),mul_zero]
  have co := congrArg (fun P : ℤ[X] => P.coeff j) idn
  rw [coeff_ofNat_mul,coeff_add,coeff_ofNat_mul,coeff_sub,coeff_ofNat_mul,coeff_ofNat_mul] at co
  rw [hi0,hi1,co,hv]
  exact ⟨-F.coeff j,by ring⟩

private lemma br109_upper (h s : ℕ) (G W : ℤ[X]) (gm : G.Monic)
    (gd : G.natDegree = 2*h+s+5) (ew : G = X^(2*h+s+5) + 4*W) :
    ∀ i ≥ 2*(h:ℤ), (T (-((s+5:ℕ):ℤ))*W.toLaurent).coeff i = 0 := by
  intro i hi
  rw [br109_shift,if_pos (by omega)]
  let j := (i- -((s+5:ℕ):ℤ)).toNat
  change W.coeff j = 0
  have hj : 2*h+s+5 ≤ j := by dsimp [j]; omega
  have co := congrArg (fun P : ℤ[X] => P.coeff j) ew
  rw [coeff_add,coeff_X_pow,coeff_ofNat_mul] at co
  rcases hj.eq_or_lt with he|hl
  · rw [← he,if_pos rfl,← gd,gm.coeff_natDegree] at co
    rw [← he,← gd]
    omega
  · rw [if_neg (by omega),coeff_eq_zero_of_natDegree_lt (by omega)] at co
    omega

set_option maxHeartbeats 1000000 in
theorem offset_bridge_Q (r h s u : ℕ) (eh : h = 2^r) (hu : 2*u ≤ s)
    (f : ℤ[X]) (hf : f.Monic) (df : f.natDegree = h+u)
    (div : f ∣ ∑ i ∈ range (2*h+s+1),
      Polynomial.C (((2*h+s-i).centralBinom^2 / (2*h+s-i+1) : ℕ) : ℤ) * X^i) :
    ∃ W A D : ℤ[T;T⁻¹],
      (∀ i : ℤ, (64:ℤ) ∣ 4*(W.coeff i + 2*W.coeff (i+1)) -
        (if -(s:ℤ) ≤ i ∧ i < 2*(h:ℤ)-1 then
           (((2*(h:ℤ)-i).toNat.centralBinom^2 / ((2*(h:ℤ)-i).toNat+1) : ℕ) : ℤ) else 0)) ∧
      (∀ i ≥ 2*(h:ℤ), W.coeff i = 0) ∧
      (∀ i < -(u:ℤ), A.coeff i = 0) ∧
      (∀ i < (u:ℤ)-s-5, D.coeff i = 0) ∧
      W = T (h:ℤ)*(1+D)-A^2+2*A*(1+D) := by
  have ph : 0 < h := by rw [eh]; positivity
  let a (j : ℕ) := ((j.centralBinom^2 / (j+1) : ℕ) : ℤ)
  let F := ∑ i ∈ range (2*h+s+1), Polynomial.C (a (2*h+s-i)) * X^i
  have fm : F.Monic := A115257Lift.monic_revInt a _ (by decide)
  have fd : F.natDegree = 2*h+s := A115257Lift.natDegree_revInt a _ (by decide)
  obtain ⟨V,ef,w⟩ := br109_raw (2*h+s) (by omega) F rfl
  let b (j : ℕ) : ℤ := (-2)^j
  let U := ∑ i ∈ range (5+1), Polynomial.C (b (5-i)) * X^i
  have um : U.Monic := A115257Lift.monic_revInt b 5 (by decide)
  have ud : U.natDegree = 5 := A115257Lift.natDegree_revInt b 5 (by decide)
  have eu : (X+2)*U = X^6-64 := by
    norm_num [U,b,Finset.sum_range_succ]
    ring
  let W := V*U - 16*X^(2*h+s-1)
  have ew : F*U = X^(2*h+s+5) + 4*W := by
    rw [ef,show 2*h+s+5 = 2*h+s-1+6 by omega,pow_add]
    dsimp only [W]
    linear_combination X^(2*h+s-1)*eu
  have idn : 4*(X*W+2*W) = 4*(X^6*V)-64*F := by
    rw [ef]
    dsimp only [W]
    linear_combination 4*V*eu
  have gm := fm.mul um
  have gd : (F*U).natDegree = 2*h+s+5 := by
    rw [natDegree_mul fm.ne_zero um.ne_zero,fd,ud]
  have div' : f ∣ F*U := dvd_mul_of_dvd_left div _
  obtain ⟨g,fg⟩ := div'
  have hg : g.Monic := by
    have e := gm.leadingCoeff
    rw [fg,leadingCoeff_mul,hf.leadingCoeff,one_mul] at e
    exact e
  have dg : g.natDegree = h+u+(s+5-2*u) := by
    rw [fg,natDegree_mul hf.ne_zero hg.ne_zero] at gd
    omega
  have e : f*g = X^(2*(h+u)+(s+5-2*u)) + 4*W := by
    rw [← fg,show 2*(h+u)+(s+5-2*u) = 2*h+s+5 by omega,ew]
  obtain ⟨A,C',_,_,_,shape⟩ := general_shape (h+u) (s+5-2*u) (by omega) f g W hf hg df dg e
  refine ⟨T (-((s+5:ℕ):ℤ))*W.toLaurent,T (-(u:ℤ))*A.toLaurent,
    T ((u:ℤ)-((s+5:ℕ):ℤ))*C'.toLaurent-1,br109_residue h s W V F idn w,
    br109_upper h s (F*U) W gm gd ew,?_,?_,?_⟩
  · intro i hi
    rw [br109_shift,if_neg (by omega)]
  · intro i hi
    rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,br109_shift,if_neg (by omega),
      ← T_zero,T_apply,if_neg (by omega),sub_zero]
  · rw [add_sub_cancel,shape]
    exact br109_equation h (s+5) u (by omega) A C'

namespace Offset
set_option maxHeartbeats 1300000 in
theorem aligned (m c s u : ℤ) (r t : ℕ) (hm : 8 ≤ m) (hr : 7 ≤ r) (hs1 : 4 ≤ s) (su : s+5 ≤ 4*m) (cc1 : 4 ≤ c)
    (ht : t+3 ≤ r) (eh : 16*m = 2^r) (ec : c = 2^t)
    (sc : c ≤ s) (cs : s < 2*c) (cm : c ≤ 2*m) (dvd : c ∣ 2*m)
    (hu : 0 ≤ u) (us : 2*u ≤ s)
    (W A D : ℤ[T;T⁻¹])
    (wc : ∀ i : ℤ, (64:ℤ) ∣ 4*(W.coeff i + 2*W.coeff (i+1)) -
        (if -s ≤ i ∧ i < 32*m-1 then
           (((32*m-i).toNat.centralBinom^2 / ((32*m-i).toNat+1) : ℕ) : ℤ) else 0))
    (wh : ∀ i ≥ 32*m, W.coeff i = 0)
    (da : ∀ i < -u, A.coeff i = 0)
    (dd : ∀ i < u-s-5, D.coeff i = 0)
    (we : W = T (16*m)*(1+D)-A^2+2*A*(1+D)) : False := by
  obtain ⟨Z₀,G,H,B,zc,gc,hc,hs,_,dg,dg',dh,hh,_,dB,cb,sH,sB⟩ :=
    dyadic_data m c r t (by omega) (by omega) ht eh ec
  obtain ⟨Z,Y,ε,dz',form,y4,y2⟩ :=
    Cat.binary_y m c s r t hm hr hs1 su cm ht eh ec sc cs Z₀ G H W zc gc hc wc wh
  have pm : 1 ≤ m := by omega
  let M := (LaurentPolynomial.C ε + (if c = s then T (-s-1) else 0) + (if s < 7 then T (-7) else 0))
  have eq : (A-1)^2 + T (16*m)*(G+T (16*m)*Z-D)+4*Y = 2*(A*D) := by
    rw [show 32*m=16*m+16*m by ring,T_add] at form
    linear_combination we-form
  let w := s+5-u
  have uw : u ≤ w := by dsimp [w];omega
  have sw : u+w ≤ 4*m := by dsimp [w];omega
  obtain ⟨b,E,V,db,dδ,de,dv,eA,eD⟩ := liftedShape m u w pm hu uw sw G H Z B A D Y
    hs dz' dg dh da (by rw [show -w = u-s-5 by dsimp [w];ring];exact dd) eq
  let U := H+T (16*m)*b
  let δ := Z+b^2
  let P := G+B+b*H
  rw [eD] at eq
  obtain ⟨L,dl,el⟩ := secondShape m w pm (by omega) G H Z B A Y b E U δ P V
    hs dz' dg dh dB db dv eA rfl rfl rfl eq
  have y2' : ∀ i < 10*m, (2:ℤ) ∣ (Y-(Z+G)).coeff i := by
    have d1 := loMul (loT (16*m)) dz'
    have d2 := loMul (loT (8*m)) dh
    have d3 := loMul (loT (24*m)) (loSub dz' (loM (loT (-c)) (by omega)))
    have d4 := loAdd (loAdd (loM d1 (show 10*m ≤ _ by omega))
      (loM d2 (by omega))) (loM d3 (by omega))
    have z := moAdd (moM y2 (show 10*m ≤ 24*m by omega)) (moLo d4)
    convert z using 2
    ring
  obtain ⟨dr,ll⟩ := modLow m u w pm hu uw sw G H Z B A Y b E U δ P L M dz'
    dg dh dB db dδ de dl eA rfl rfl rfl y4 y2' el
  have high := modHigh m c pm cm G H Z B A Y b E U δ P L M hs dz' dg dh dg' dB
    db eA rfl rfl rfl y2 el ll
  exact dyadic_boundary m c s t pm ec cc1 sc cm dvd H B (E-b+b*H) ε dh hh dB cb sH sB
    (moAdd (moM dr (by omega)) (moLo (loM (loMul db dh) (by omega)))) high
end Offset

theorem offset_exclusion_Q (r h s : ℕ) (hr : 7 ≤ r) (eh : h = 2^r) (sp : 4 ≤ s) (sh : 4*(s+5) ≤ h)
    (f : ℤ[X]) (hf : f.Monic) (lb : h ≤ f.natDegree) (ub : 2*f.natDegree ≤ 2*h+s) :
    ¬ f ∣ ∑ i ∈ range (2*h+s+1), Polynomial.C (((2*h+s-i).centralBinom^2 / (2*h+s-i+1) : ℕ) : ℤ) * X^i := by
  intro div
  let u := f.natDegree-h
  have hu : 2*u ≤ s := by dsimp [u];omega
  obtain ⟨W,A,D,wc,wh,da,dd,we⟩ := offset_bridge_Q r h s u eh hu f hf (by dsimp [u];omega) div
  let t := Nat.log 2 s
  let c := 2^t
  let m := h/16
  have sc : c ≤ s := Nat.pow_log_le_self _ (by omega)
  have cs : s < 2*c := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) s
    rw [pow_succ'] at h
    exact h
  have ht : t+3 ≤ r := by
    by_contra! htr
    have p := Nat.pow_le_pow_right (by decide : 0 < 2) (show r ≤ t+2 by omega)
    rw [pow_add,←eh] at p
    dsimp [c] at sc
    omega
  have dm : 16 ∣ h := by rw [eh]; exact pow_dvd_pow 2 (show 4 ≤ r by omega)
  have em : h = 16*m := by dsimp [m];omega
  have big := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have pm : 8 ≤ m := by omega
  have cc : 4 ≤ c := by
    refine Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ t from ?_)
    by_contra! p
    dsimp [c] at cs
    interval_cases t <;> norm_num at cs <;> omega
  have pm' : 2*m = 2^(r-3) := by
    have d : h = 2^(r-3)*2^3 := by rw [←pow_add,Nat.sub_add_cancel (by omega : 3 ≤ r),eh]
    omega
  have dvd : c ∣ 2*m := by rw [pm']; exact pow_dvd_pow 2 (show t ≤ r-3 by omega)
  have cm := Nat.le_of_dvd (show 0 < 2*m by omega) dvd
  have hi : (h:ℤ) = 16*(m:ℤ) := by exact_mod_cast em
  rw [hi,show 2*(16*(m:ℤ)) = 32*m by ring] at wc wh
  rw [hi] at we
  exact Offset.aligned m c s u r t (by omega) hr (by omega) (by omega) (by omega) ht
    (by rw [←hi,eh];simp) (by simp [c]) (by omega) (by omega) (by omega)
    (by exact_mod_cast dvd) (by omega) (by omega) W A D wc wh da dd we

/-- Near half the degree. Only small offsets and offsets near the edge
of the range can still occur once r is at least seven. -/
def H1 : Prop :=
  ∀ r s d : ℕ, 1 ≤ r → 1 ≤ s → s ≤ 2^r → 2^r ≤ d → 2*d ≤ 2^(r+1)+s →
    (r < 7 ∨ s < 4 ∨ 2^r < 4*(s+5)) →
    ∀ f : ℤ[X], f.Monic → f.natDegree = d →
    (∀ i < d, 2 ∣ f.coeff i ∧ (f.coeff i).natAbs < d.choose i * 16^(d-i)) →
    (4 ≤ r → s < d → 2*d < 2^(r+1)+s →
      (∀ i < d-2^r, 4 ∣ f.coeff i) ∧ ¬ 4 ∣ f.coeff (d-2^r)) →
    ¬ f ∣ ∑ i ∈ range (2^(r+1)+s+1), Polynomial.C
      (((2^(r+1)+s-i).centralBinom^2/(2^(r+1)+s-i+1) : ℕ) : ℤ)*X^i

/-- Smaller degrees. The factor must persist in the offset polynomial
to a precision controlled by the separation of the two leading bits. -/
def H2 : Prop :=
  ∀ r s d : ℕ, 1 ≤ r → 1 ≤ s → s ≤ 2^r → 2 ≤ d → d < 2^r → d ≤ s →
    (d = s → s < 4 ∨ r+1 < 2*Nat.clog 2 s + 4) →
    (∀ k : ℕ, 5 ≤ k → s = 2^k+1 → r+1 < 3*k+5) →
    ∀ f : ℤ[X], f.Monic → f.natDegree = d →
    (∀ i < d, 2 ∣ f.coeff i ∧ (f.coeff i).natAbs < d.choose i * 16^(d-i)) →
    (4 ≤ r → ∀ i : ℕ, i+s+1 < 2*d → 4 ∣ f.coeff i) →
    (∀ a b : ℕ, d ≤ 2^a → s ≤ 2^(a+1) → 2 ≤ b → a+b+2 ≤ r+1 →
      ∃ G : ℤ[X], G.Monic ∧ G.natDegree = s-d ∧
        ∀ i ≤ s, (2:ℤ)^b ∣ (f*G).coeff i - (((s-i).centralBinom^2/(s-i+1) : ℕ) : ℤ)) →
    ¬ f ∣ ∑ i ∈ range (2^(r+1)+s+1), Polynomial.C
      (((2^(r+1)+s-i).centralBinom^2/(2^(r+1)+s-i+1) : ℕ) : ℤ)*X^i

theorem main : H1 → H2 → OMA.R_OeisA115257_conjecture_R1_H2_R2.H1 := by
  intro large small r n hr ln un g _ pd sz rg div
  obtain ⟨f,hf,deg,b,dv⟩ := reciprocal_box true n g div
  simp only [↓reduceIte] at dv
  let s := n - 2^(r+1)
  have ep : 2^(r+1) = 2*2^r := pow_succ' _ _
  have ps : 1 ≤ s := by dsimp [s];omega
  have en : n = 2^(r+1)+s := by dsimp [s];omega
  have sh : s ≤ 2^r := by omega
  have hs : s < 2^(r+1) := by omega
  have info (h : 4 ≤ r) (le : 2*f.natDegree < n) :=
    q_extra_degree r s n _ h hs en f hf rfl (by omega) le dv
  rw [en] at dv
  rcases le_or_gt (2^r) f.natDegree with big|low
  · have rem : r < 7 ∨ s < 4 ∨ 2^r < 4*(s+5) := by
      by_contra! h
      rw [ep] at dv
      exact offset_exclusion_Q r _ s h.1 rfl h.2.1 h.2.2 f hf big (by omega) dv
    exact large r s _ hr ps sh big (by omega) rem f hf rfl b
      (fun h lt le => (info h (by omega)).2 big lt) dv
  have ds : f.natDegree ≤ s := by omega
  have ev (i : ℕ) (hi : i < f.natDegree) := (b i hi).1
  have tr := box_trace _ (by omega : 0 < f.natDegree) f (fun i hi => (b i hi).2)
  have same (e : f.natDegree = s) : s < 4 ∨ r+1 < 2*Nat.clog 2 s + 4 := by
    by_contra! h
    rw [e] at ev tr
    exact q_exact_degree113 (r+1) s h.1 h.2 f hf e ev tr dv
  have rule (k : ℕ) (hk : 5 ≤ k) (sk : s = 2^k+1) : r+1 < 3*k+5 := by
    by_contra! j
    have bd : s ≤ 2^(k+1) := by
      rw [sk,pow_succ]
      have : 0 < (2:ℕ)^k := by positivity
      omega
    have cl : Nat.clog 2 s ≤ k+1 := Nat.clog_le_of_le_pow bd
    have big := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    have less : f.natDegree < s := ds.lt_of_ne (fun e => by have := same e;omega)
    rw [sk] at dv
    exact three_bit_small_Q (r+1) k _ hk j f hf rfl (by omega) (by omega) ev tr dv
  exact small r s _ hr ps sh (by omega) low ds same rule f hf rfl b
    (fun h => (info h (by omega)).1 low ds)
    (fun a z bd bs hz j => truncate_factor_Q (r+1) a z _ s _ rfl (by omega) ds bd bs hz j f hf rfl ev dv) dv

end OMA.R_OeisA115257_conjecture_R1_H2_R2_H1_R2
