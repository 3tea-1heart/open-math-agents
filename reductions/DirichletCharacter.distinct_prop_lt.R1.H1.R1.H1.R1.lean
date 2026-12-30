import OMAReductions.R_DirichletCharacter_distinct_prop_lt_R1_H1_R1
import Mathlib

-- Reduction DirichletCharacter.distinct_prop_lt.R1.H1.R1.H1.R1 of step DirichletCharacter.distinct_prop_lt.R1.H1.R1.H1
-- Credit: @dchaplinsky

/-!
Separate the two moments of the explicit formula from endpoint counting.
For the matrix method see arXiv:2608.13637, §§2–6, ainta/zeta-simple-zeros
(paper/riemann.tex) and Knausgård arXiv:2610.08965, Lemma 2.1.
Here the finite estimate follows by coupling eigenbases, with independent
caps on the two sides. The simple columns are controlled by an integral of
two squares. All three analytic estimates below are hypotheses.
-/
namespace OMA.R_DirichletCharacter_distinct_prop_lt_R1_H1_R1_H1_R1

open ZetaZeros Filter Finset Matrix
open scoped Classical ComplexOrder

open Matrix in
theorem overlap197 {I : Type*} [Fintype I] [DecidableEq I]
    (P Q : Matrix I I ℂ) (hP : P.IsHermitian) (hQ : Q.IsHermitian) :
    let x := hP.eigenvalues
    let y := hQ.eigenvalues
    ∃ w : I → I → ℝ, (∀ i j, 0 ≤ w i j) ∧ (∀ i, ∑ j, w i j = 1) ∧
      (∀ j, ∑ i, w i j = 1) ∧
      (P * Q).trace.re = ∑ i, ∑ j, w i j * (x i * y j) := by
  intro x y
  let U : Matrix I I ℂ := hP.eigenvectorUnitary
  let V : Matrix I I ℂ := hQ.eigenvectorUnitary
  let W := Uᴴ * V
  have row : W * Wᴴ = 1 :=
    Unitary.coe_mul_star_self (star hP.eigenvectorUnitary * hQ.eigenvectorUnitary)
  have col : Wᴴ * W = 1 :=
    Unitary.coe_star_mul_self (star hP.eigenvectorUnitary * hQ.eigenvectorUnitary)
  refine ⟨fun i j => Complex.normSq (W i j),fun _ _ => Complex.normSq_nonneg _,?_,?_,?_⟩
  · intro i
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_one]
    calc
      _ = (W * Wᴴ) i i := by
        rw [Matrix.mul_apply]
        exact sum_congr rfl fun j _ => (Complex.mul_conj (W i j)).symm
      _ = 1 := by rw [row,Matrix.one_apply_eq]
  · intro j
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_one]
    calc
      _ = (Wᴴ * W) j j := by
        rw [Matrix.mul_apply]
        exact sum_congr rfl fun i _ => Complex.normSq_eq_conj_mul_self
      _ = 1 := by rw [col,Matrix.one_apply_eq]
  · let X := diagonal (fun i => (x i : ℂ))
    let Y := diagonal (fun j => (y j : ℂ))
    have p : P = U * X * Uᴴ := hP.spectral_theorem
    have q : Q = V * Y * Vᴴ := hQ.spectral_theorem
    have cyclic : (P * Q).trace = ((X * W) * (Y * Wᴴ)).trace := by
      calc
        _ = (U * (X * W * (Y * Vᴴ))).trace := by
          rw [p,q]
          simp only [W,Matrix.mul_assoc]
        _ = (X * W * (Y * Vᴴ) * U).trace := trace_mul_comm _ _
        _ = _ := by
          simp only [W,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [cyclic]
    simp only [Matrix.trace,Matrix.diag_apply,Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply,Complex.re_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold X Y
    rw [diagonal_mul,diagonal_mul,conjTranspose_apply,Complex.star_def,
        mul_mul_mul_comm,Complex.mul_conj,← Complex.ofReal_mul,← Complex.ofReal_mul,
        Complex.ofReal_re,mul_comm]

open Matrix in
theorem gram197 {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (F : Matrix I J ℂ) (f : ℝ → ℝ) (hf : f 0 = 0) :
    (∑ i, f ((Matrix.isHermitian_mul_conjTranspose_self F).eigenvalues i)) =
      ∑ j, f ((Matrix.isHermitian_conjTranspose_mul_self F).eigenvalues j) := by
  have h := congrArg Polynomial.roots (Matrix.charpoly_mul_comm' F Fᴴ)
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
        (F * Fᴴ).charpoly_monic.ne_zero),
      Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
        (Fᴴ * F).charpoly_monic.ne_zero),
      Polynomial.roots_X_pow, Polynomial.roots_X_pow,
      (isHermitian_mul_conjTranspose_self F).roots_charpoly_eq_eigenvalues,
      (isHermitian_conjTranspose_mul_self F).roots_charpoly_eq_eigenvalues] at h
  have hz (n : ℕ) : ((n • ({0} : Multiset ℂ)).map (fun z => f (Complex.re z))).sum = 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul]; simp [ih, hf]
  have hs := congrArg (fun s : Multiset ℂ => (s.map (fun z => f (Complex.re z))).sum) h
  simpa [hz, Function.comp_def] using hs

open scoped ComplexOrder in
open Matrix in
theorem inertia197 {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (Q : Matrix I I ℂ) (hQ : Q.IsHermitian) (W : Matrix I J ℂ)
    (hle : (W * Wᴴ - Q).PosSemidef) :
    (Finset.univ.filter fun i => 0 < hQ.eigenvalues i).card ≤ Fintype.card J := by
  let s := Finset.univ.filter fun i => 0 < hQ.eigenvalues i
  let e : s → I := Subtype.val
  let U : Matrix I I ℂ := hQ.eigenvectorUnitary
  have diag : Uᴴ * Q * U = diagonal (fun i => (hQ.eigenvalues i : ℂ)) := by
    simpa [U, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hQ.conjStarAlgAut_star_eigenvectorUnitary
  have pos : ((Uᴴ * Q * U).submatrix e e).PosDef := by
    rw [diag, Matrix.submatrix_diagonal _ _ (show Function.Injective e from Subtype.val_injective)]
    exact PosDef.diagonal fun i => Complex.zero_lt_real.mpr (Finset.mem_filter.mp i.property).2
  have rest := (hle.conjTranspose_mul_mul_same U).submatrix e
  rw [mul_sub, sub_mul, Matrix.submatrix_sub, Pi.sub_apply, Pi.sub_apply] at rest
  have pd := pos.add_posSemidef rest
  rw [add_comm, sub_add_cancel] at pd
  calc
    s.card = Fintype.card s := (Fintype.card_coe s).symm
    _ = ((Uᴴ * (W * Wᴴ) * U).submatrix e e).rank :=
      (Matrix.rank_of_isUnit _ pd.isUnit).symm
    _ ≤ (Uᴴ * (W * Wᴴ) * U).rank := Matrix.rank_submatrix_le _ _ _
    _ ≤ (Uᴴ * (W * Wᴴ)).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (W * Wᴴ).rank := Matrix.rank_mul_le_right _ _
    _ ≤ W.rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card J := Matrix.rank_le_card_width _

open Matrix Unitary

-- Unshifted version of @ordinarybob's shifted_trace in the parent (PR 179617).
theorem square197 {I : Type*} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℂ) (hP : P.IsHermitian) :
    (P * P).trace.re = ∑ i, (hP.eigenvalues i) ^ 2 := by
  let rot := conjStarAlgAut ℂ _ hP.eigenvectorUnitary
  have eq : P = rot (diagonal fun i => (hP.eigenvalues i : ℂ)) := hP.spectral_theorem
  conv_lhs => rw [eq, ← map_mul]
  dsimp only [rot]
  rw [conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self, one_mul,
    diagonal_mul_diagonal, trace_diagonal]
  simp [pow_two]

theorem linear197 {I : Type*} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℂ) (hP : P.IsHermitian) :
    P.trace.re = ∑ i, hP.eigenvalues i := by
  rw [hP.trace_eq_sum_eigenvalues]
  simp

/-- Average a scalar bound against the squared overlaps of two eigenbases. -/
theorem couple197 {I : Type*} [Fintype I] [DecidableEq I]
    (P Q : Matrix I I ℂ) (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (f g : ℝ → ℝ)
    (h : ∀ i j, f (hP.eigenvalues i) + g (hQ.eigenvalues j) ≤
      (hP.eigenvalues i + hQ.eigenvalues j) ^ 2) :
    (∑ i, f (hP.eigenvalues i)) + (∑ j, g (hQ.eigenvalues j)) ≤
      ((P + Q) * (P + Q)).trace.re := by
  let x := hP.eigenvalues
  let y := hQ.eigenvalues
  obtain ⟨w, hw, hr, hc, hpq⟩ := overlap197 P Q hP hQ
  have row (u : I → ℝ) : ∑ i, ∑ j, w i j * u i = ∑ i, u i := by
    simp_rw [← Finset.sum_mul, hr, one_mul]
  have col (u : I → ℝ) : ∑ i, ∑ j, w i j * u j = ∑ j, u j := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hc, one_mul]
  have bound : ∑ i, ∑ j, (w i j * f (x i) + w i j * g (y j)) ≤
      ∑ i, ∑ j, (w i j * (x i)^2 + w i j * (y j)^2 + 2 * (w i j * (x i * y j))) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have e : w i j * (f (x i) + g (y j)) ≤ w i j * (x i + y j)^2 :=
      mul_le_mul_of_nonneg_left (h i j) (hw i j)
    linarith only [e]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at bound
  rw [row (fun i => f (x i)), col (fun j => g (y j)), row (fun i => (x i)^2),
      col (fun j => (y j)^2)] at bound
  rw [add_mul, mul_add, mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_mul_comm Q P]
  simp only [Complex.add_re, square197 P hP, square197 Q hQ, hpq]
  dsimp only [x,y] at bound
  linarith only [bound]

/-- A positive perturbation eigenvalue can erase at most a of the capped
squared shortfall. A negative one can erase at most b of the capped excess.
No definiteness assumption on the initial matrix is required. -/
theorem deficit197 {I : Type*} [Fintype I] [DecidableEq I]
    (P Q : Matrix I I ℂ) (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (c a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * c * (P + Q).trace.re - a * ((Finset.univ.filter fun j => 0 < hQ.eigenvalues j).card : ℝ) -
        b * ((Finset.univ.filter fun j => hQ.eigenvalues j < 0).card : ℝ) +
      (∑ i, (min a ((max (c - hP.eigenvalues i) 0)^2) +
        min b ((max (hP.eigenvalues i - c) 0)^2) - c^2)) ≤
        ((P + Q) * (P + Q)).trace.re := by
  have s (x y : ℝ) : 2*c*x + (min a ((max (c-x) 0)^2) + min b ((max (x-c) 0)^2) - c^2) +
      (2*c*y - a * (if 0 < y then 1 else 0) - b * (if y < 0 then 1 else 0)) ≤ (x+y)^2 := by
    rcases le_total x c with hx|hx
    · rw [max_eq_left (sub_nonneg.mpr hx), max_eq_right (sub_nonpos.mpr hx),
        zero_pow (by decide : 2 ≠ 0), min_eq_right hb]
      rcases lt_trichotomy y 0 with hy|rfl|hy
      · rw [if_neg (not_lt.mpr hy.le), if_pos hy]
        linarith only [hb, min_le_right a ((c-x)^2), sq_nonneg y,
          mul_nonneg (sub_nonneg.mpr hx) (neg_nonneg.mpr hy.le)]
      · simp only [lt_self_iff_false, if_false]
        linarith only [min_le_right a ((c-x)^2)]
      · rw [if_pos hy, if_neg (not_lt.mpr hy.le)]
        linarith only [min_le_left a ((c-x)^2), sq_nonneg (x+y-c)]
    · rw [max_eq_left (sub_nonneg.mpr hx), max_eq_right (sub_nonpos.mpr hx),
        zero_pow (by decide : 2 ≠ 0), min_eq_right ha]
      rcases lt_trichotomy y 0 with hy|rfl|hy
      · rw [if_neg (not_lt.mpr hy.le), if_pos hy]
        linarith only [min_le_left b ((x-c)^2), sq_nonneg (x+y-c)]
      · simp only [lt_self_iff_false, if_false]
        linarith only [min_le_right b ((x-c)^2)]
      · rw [if_pos hy, if_neg (not_lt.mpr hy.le)]
        linarith only [ha, min_le_right b ((x-c)^2), sq_nonneg y,
          mul_nonneg (sub_nonneg.mpr hx) hy.le]
  have bd := couple197 P Q hP hQ
    (fun x => 2*c*x + (min a ((max (c-x) 0)^2) + min b ((max (x-c) 0)^2) - c^2))
    (fun y => 2*c*y - a * (if 0 < y then 1 else 0) - b * (if y < 0 then 1 else 0))
    (fun _ _ => s _ _)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole] at bd
  rw [Matrix.trace_add, Complex.add_re, linear197 P hP, linear197 Q hQ,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith only [bd]

open scoped ComplexOrder

/-- For the original clipping rule, take caps four and zero at level two.
Only one column of W is charged per possible positive perturbation direction. -/
theorem frame197 {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (F : Matrix I K ℂ) (Q : Matrix I I ℂ) (W : Matrix I J ℂ)
    (hQ : Q.IsHermitian) (hle : (W * Wᴴ - Q).PosSemidef)
    (hF : (Fᴴ * F).trace.re ≤ Fintype.card K) :
    let eig := (Matrix.isHermitian_conjTranspose_mul_self F).eigenvalues
    let A := F * Fᴴ + Q
    4 * A.trace.re - 4 * Fintype.card J - 3 * Fintype.card K +
      (∑ z, if eig z ≤ 2 then (eig z - 1)^2 else 2 * eig z - 3) ≤ (A * A).trace.re := by
  intro eig A
  let f (x : ℝ) := min 4 ((max (2 - x) 0)^2) + min 0 ((max (x - 2) 0)^2) - 2^2
  have cap (x : ℝ) (hx : 0 ≤ x) :
      f x = (if x ≤ 2 then (x-1)^2 else 2*x-3) - 2*x - 1 := by
    unfold f
    rw [min_eq_left (sq_nonneg _)]
    split_ifs with h
    · rw [max_eq_left (sub_nonneg.mpr h), min_eq_right (by nlinarith)]
      ring
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
      norm_num
  have h := deficit197 (F * Fᴴ) Q (isHermitian_mul_conjTranspose_self F) hQ 2 4 0
    (by norm_num) le_rfl
  have g : (∑ i, f ((Matrix.isHermitian_mul_conjTranspose_self F).eigenvalues i)) =
      (∑ z, if eig z ≤ 2 then (eig z - 1)^2 else 2 * eig z - 3) -
        2 * (Fᴴ * F).trace.re - Fintype.card K := by
    rw [gram197 F f (by norm_num [f]), linear197 _ (isHermitian_conjTranspose_mul_self F)]
    have e (z : K) := cap (eig z) ((posSemidef_conjTranspose_mul_self F).eigenvalues_nonneg z)
    change (∑ z, f (eig z)) = _
    simp_rw [e, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [eig]
  rw [g] at h
  have dim : ((Finset.univ.filter fun i => 0 < hQ.eigenvalues i).card : ℝ) ≤
      Fintype.card J := by exact_mod_cast inertia197 Q hQ W hle
  dsimp only [A]
  linarith only [h, dim, hF]

theorem orthoCos197 (L t : ℝ) (hL : 0 < L) (i j : ℕ) :
    (∫ u in -(L/2)..L/2,
      Real.cos (((t - 2*Real.pi*i/L) - (t - 2*Real.pi*j/L))*u)) =
      if i = j then L else 0 := by
  by_cases eq : i = j
  · subst j
    simp
  let c := (t - 2*Real.pi*i/L) - (t - 2*Real.pi*j/L)
  have ep : c*(L/2) = (((j:ℤ) - (i:ℤ) : ℤ):ℝ)*Real.pi := by
    unfold c
    push_cast
    field_simp
    ring
  have nc : c ≠ 0 := by
    intro z
    rw [z,zero_mul] at ep
    have neq : (((j:ℤ)-(i:ℤ):ℤ):ℝ) ≠ 0 := by
      push_cast
      exact sub_ne_zero.mpr (by exact_mod_cast Ne.symm eq)
    exact mul_ne_zero neq Real.pi_ne_zero ep.symm
  rw [if_neg eq,intervalIntegral.integral_comp_mul_left Real.cos nc,integral_cos,
    mul_neg,ep,Real.sin_neg,Real.sin_int_mul_pi]
  simp

-- The two squares account for both components of the Fourier modes.
theorem squareCos197 {ι : Type*} [Fintype ι] (L g u : ℝ) (a w : ι → ℝ) :
    2*L*(∑ i, a i * (g * Real.cos (w i*u))) ≤
      L^2*g^2 + ∑ i, ∑ j, (a i*a j)*Real.cos ((w i - w j)*u) := by
  let X := ∑ i, a i * Real.cos (w i*u)
  let Y := ∑ i, a i * Real.sin (w i*u)
  have mixed : (∑ i, a i * (g * Real.cos (w i*u))) = g*X := by
    unfold X
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have pure : (∑ i, ∑ j, (a i*a j)*Real.cos ((w i - w j)*u)) = X^2 + Y^2 := by
    unfold X Y
    simp only [sq,sum_mul,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [sub_mul,Real.cos_sub]
    ring
  rw [mixed,pure]
  linarith only [sq_nonneg (L*g-X),sq_nonneg Y]

theorem bessel197 (L t : ℝ) (N : ℕ) (g : ℝ → ℝ) (hL : 0 < L) (hg : Continuous g)
    (hs : ∀ u, L / 2 ≤ |u| → g u = 0) :
    ∑ i : Fin N, ((∫ u : ℝ, g u * Real.cos ((t - 2 * Real.pi * (i.val : ℝ) / L) * u)) /
      Real.sqrt (L * ∫ u : ℝ, g u ^ 2)) ^ 2 ≤ 1 := by
  let w (i : Fin N) := t - 2*Real.pi*(i.val:ℝ)/L
  let a (i : Fin N) := ∫ u : ℝ, g u * Real.cos (w i*u)
  let M := ∫ u : ℝ, g u ^ 2
  let C (i : Fin N) (u : ℝ) := a i * (g u * Real.cos (w i*u))
  let D (i j : Fin N) (u : ℝ) := (a i*a j)*Real.cos ((w i - w j)*u)
  have loc (u : ℝ) (h : g u ≠ 0) : u ∈ Set.Ioc (-(L/2)) (L/2) := by
    have b := abs_lt.mp (lt_of_not_ge fun le => h (hs u le))
    exact ⟨b.1,b.2.le⟩
  have energy : (∫ u in -(L/2)..L/2, g u ^ 2) = M := by
    refine intervalIntegral.integral_eq_integral_of_support_subset ?_
    intro u hu
    exact loc u (fun z => hu (by simp [z]))
  have mixed (i : Fin N) : (∫ u in -(L/2)..L/2, C i u) = a i ^ 2 := by
    unfold C
    rw [intervalIntegral.integral_const_mul,sq]
    congr 1
    refine intervalIntegral.integral_eq_integral_of_support_subset ?_
    intro u hu
    exact loc u (fun z => hu (by simp [z]))
  have cC (i : Fin N) : Continuous (C i) := by unfold C; fun_prop
  have cD (i j : Fin N) : Continuous (D i j) := by unfold D; fun_prop
  have cS (i : Fin N) : Continuous (fun u => ∑ j, D i j u) :=
    continuous_finsetSum _ (fun j _ => cD i j)
  have pure (i : Fin N) : (∫ u in -(L/2)..L/2, ∑ j, D i j u) = L*a i^2 := by
    rw [intervalIntegral.integral_finsetSum (f := D i) (fun j _ => (cD i j).intervalIntegrable _ _)]
    simp only [D,intervalIntegral.integral_const_mul,w,orthoCos197 L t hL,Fin.val_inj]
    rw [sum_eq_single i]
    · simp
      ring
    · intro j _ ne
      simp [Ne.symm ne]
    · simp
  have cA : Continuous (fun u => ∑ i, C i u) := continuous_finsetSum _ (fun i _ => cC i)
  have cB : Continuous (fun u => ∑ i, ∑ j, D i j u) := continuous_finsetSum _ (fun i _ => cS i)
  have cE : Continuous (fun u => L^2 * g u^2) := by fun_prop
  have le : (∫ u in -(L/2)..L/2, 2*L*(∑ i, C i u)) ≤
      ∫ u in -(L/2)..L/2, L^2*g u^2 + ∑ i, ∑ j, D i j u := by
    refine intervalIntegral.integral_mono_on (by linarith)
      ((continuous_const.mul cA).intervalIntegrable _ _)
      ((cE.add cB).intervalIntegrable _ _) (fun u _ => ?_)
    exact squareCos197 L (g u) u a w
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (f := C) (fun i _ => (cC i).intervalIntegrable _ _),
    intervalIntegral.integral_add (cE.intervalIntegrable _ _) (cB.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,energy,
    intervalIntegral.integral_finsetSum (f := fun i u => ∑ j, D i j u)
      (fun i _ => (cS i).intervalIntegrable _ _)] at le
  simp only [mixed,pure,← mul_sum] at le
  have raw : (∑ i, a i ^ 2) ≤ L*M := by
    apply le_of_mul_le_mul_left _ hL
    linarith only [le]
  change ∑ i, (a i / Real.sqrt (L*M))^2 ≤ 1
  have nn : 0 ≤ L*M := (sum_nonneg fun _ _ => sq_nonneg _).trans raw
  by_cases h : L*M = 0
  · simp [h]
  simp only [div_pow,Real.sq_sqrt nn,← sum_div]
  exact (div_le_one (lt_of_le_of_ne nn (Ne.symm h))).mpr raw

theorem column197 {K : Type*} [Fintype K] [DecidableEq K] (L T : ℝ) (N : ℕ)
    (g : ℝ → ℝ) (y : K → ℝ) (hL : 0 < L) (hg : Continuous g)
    (hs : ∀ u, L / 2 ≤ |u| → g u = 0) :
    let F : Matrix (Fin N) K ℂ := fun i z =>
      (((∫ u : ℝ, g u * Real.cos ((y z - (T + 2 * Real.pi * (i.val : ℝ) / L)) * u)) /
        Real.sqrt (L * ∫ u : ℝ, g u ^ 2) : ℝ) : ℂ)
    (Fᴴ * F).trace.re ≤ Fintype.card K := by
  intro F
  rw [Matrix.trace, Complex.re_sum]
  calc
    _ ≤ ∑ _ : K, (1 : ℝ) := by
      refine Finset.sum_le_sum fun z _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      simp only [Matrix.conjTranspose_apply]
      simpa only [F, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, Complex.ofReal_re, ← sub_sub, pow_two] using
        bessel197 L (y z - T) N g hL hg hs
    _ = _ := by simp

/-- Off the line count only the smaller side among the simple sites, since
a reflected pair contributes a single possible positive direction. For a
multiple site allow one direction regardless of the side. -/
theorem cost197 (roots fringe : Finset ℂ) (m : ℂ → ℕ) :
    let simple := roots.filter fun z => z.re = 1 / 2 ∧ m z = 1
    let west := roots.filter fun z => 2 ≤ m z ∨ m z = 1 ∧ z.re < 1 / 2
    let east := roots.filter fun z => 2 ≤ m z ∨ m z = 1 ∧ 1 / 2 < z.re
    let rest := (if west.card ≤ east.card then west else east) ∪ fringe
    (∑ z ∈ roots, max (2 * (m z : ℝ)) (4 * m z - 4)) + 2 * simple.card + 4 * rest.card ≤
       4 * (∑ z ∈ roots, (m z : ℝ)) + 4 * fringe.card := by
  intro simple west east rest
  have one (z : ℂ) : max (2 * (m z : ℝ)) (4 * m z - 4) +
      2 * (if z.re = 1/2 ∧ m z = 1 then 1 else 0) +
      2 * (if 2 ≤ m z ∨ m z = 1 ∧ z.re < 1/2 then 1 else 0) +
      2 * (if 2 ≤ m z ∨ m z = 1 ∧ 1/2 < z.re then 1 else 0) ≤ 4 * m z := by
    rcases (m z).eq_zero_or_pos with e|e
    · norm_num [e]
    rcases eq_or_lt_of_le (Nat.one_le_of_lt e) with h|h
    · rcases lt_trichotomy z.re (1/2) with hz|hz|hz
      · norm_num [← h, hz, hz.ne, not_lt.mpr hz.le]
      · norm_num [← h, hz]
      · norm_num [← h, hz, hz.ne', not_lt.mpr hz.le]
    · have h2 : (2 : ℝ) ≤ m z := by exact_mod_cast (show 2 ≤ m z from h)
      have e2 : 2 ≤ m z := h
      rw [max_eq_right (by linarith)]
      simp only [e2, true_or, h.ne', and_false, if_false, if_true]
      linarith
  have s := Finset.sum_le_sum (s := roots) (fun z _ => one z)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole] at s
  change _ + 2 * (simple.card : ℝ) + 2 * (west.card : ℝ) + 2 * (east.card : ℝ) ≤ _ at s
  have e : 2 * (rest.card : ℝ) ≤ west.card + east.card + 2 * (fringe.card : ℝ) := by
    suffices 2 * rest.card ≤ west.card + east.card + 2 * fringe.card by exact_mod_cast this
    unfold rest
    split_ifs
    · have := Finset.card_union_le west fringe
      omega
    · have := Finset.card_union_le east fringe
      omega
  linarith only [s,e]

/-- Count the extra sites within square-root distance of the two ends. -/
def H1 : Prop :=
  ∀ (modulus : ℕ) [NeZero modulus] (χ : DirichletCharacter ℂ modulus), χ.IsPrimitive →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ T : ℝ in atTop, ∃ fringe : Finset ℂ,
      (fringe : Set ℂ) = nontrivialZeros (DirichletCharacter.LFunction χ)
        (T - Real.sqrt T) (2 * T + Real.sqrt T) \ nontrivialZeros (DirichletCharacter.LFunction χ) T (2 * T) ∧
      (fringe.card : ℝ) ≤ δ * N (DirichletCharacter.LFunction χ) T (2 * T)

/-- First moment of the truncated explicit formula. For a reflected pair of simple
off-line zeros use one representative with weight two. For every other site
outside the simple frame use the real and imaginary parts separately. -/
def H2 : Prop :=
  ∀ (modulus : ℕ) [NeZero modulus] (χ : DirichletCharacter ℂ modulus), χ.IsPrimitive →
    ∀ δ : ℝ, 0 < δ → ∀ band : ℝ, 0 < band → band < 1 →
    ∀ᶠ T : ℝ in atTop, ∀ roots fringe : Finset ℂ,
      (roots : Set ℂ) = nontrivialZeros (DirichletCharacter.LFunction χ) T (2 * T) →
      (fringe : Set ℂ) = nontrivialZeros (DirichletCharacter.LFunction χ)
        (T - Real.sqrt T) (2 * T + Real.sqrt T) \ nontrivialZeros (DirichletCharacter.LFunction χ) T (2 * T) →
      let m := analyticOrderNatAt (DirichletCharacter.LFunction χ)
      let simple := roots.filter fun z => z.re = 1 / 2 ∧ m z = 1
      let west := roots.filter fun z => 2 ≤ m z ∨ m z = 1 ∧ z.re < 1 / 2
      let east := roots.filter fun z => 2 ≤ m z ∨ m z = 1 ∧ 1 / 2 < z.re
      let rest := (if west.card ≤ east.card then west else east) ∪ fringe
      let scale := Real.log (T / (2 * Real.pi))
      let width := band * scale
      let grid := ⌊T * width / (2 * Real.pi)⌋₊
      let g := fun u : ℝ => Real.sqrt (Real.cos (Real.sqrt 2 * u / scale)) *
        Real.smoothTransition (width / 2 - |u|)
      let norm := Real.sqrt (width * ∫ u : ℝ, g u ^ 2)
      let freq := fun (i : Fin grid) (z : ℂ) => z.im - (T + 2 * Real.pi * i.val / width)
      let wt := fun z : ℂ => Real.sqrt (if z ∈ roots ∧ m z = 1 then 2 else (m z : ℝ))
      let F : Matrix (Fin grid) ↥simple ℂ := fun i z =>
        (((∫ u : ℝ, g u * Real.cos (freq i z.val * u)) / norm : ℝ) : ℂ)
      let W : Matrix (Fin grid) ↥rest ℂ := fun i z =>
        ((wt z.val * (∫ u : ℝ, g u * Real.cos (freq i z.val * u) *
          Real.cosh ((z.val.re - 1 / 2) * u)) / norm : ℝ) : ℂ)
      let V : Matrix (Fin grid) ↥rest ℂ := fun i z =>
        ((wt z.val * (∫ u : ℝ, g u * Real.sin (freq i z.val * u) *
          Real.sinh ((z.val.re - 1 / 2) * u)) / norm : ℝ) : ℂ)
      let A := F * Fᴴ + (W * Wᴴ - V * Vᴴ)
      (1 - δ) * N (DirichletCharacter.LFunction χ) T (2 * T) ≤ A.trace.re

/-- Second moment with the bandwidth chosen before the height. -/
def H3 : Prop :=
  ∀ (modulus : ℕ) [NeZero modulus] (χ : DirichletCharacter ℂ modulus), χ.IsPrimitive →
    ∀ δ : ℝ, 0 < δ → ∀ lower : ℝ, 0 < lower → lower < 1 → ∃ band : ℝ, lower < band ∧ band < 1 ∧
    ∀ᶠ T : ℝ in atTop, ∀ roots fringe : Finset ℂ,
      (roots : Set ℂ) = nontrivialZeros (DirichletCharacter.LFunction χ) T (2 * T) →
      (fringe : Set ℂ) = nontrivialZeros (DirichletCharacter.LFunction χ)
        (T - Real.sqrt T) (2 * T + Real.sqrt T) \ nontrivialZeros (DirichletCharacter.LFunction χ) T (2 * T) →
      let m := analyticOrderNatAt (DirichletCharacter.LFunction χ)
      let simple := roots.filter fun z => z.re = 1 / 2 ∧ m z = 1
      let west := roots.filter fun z => 2 ≤ m z ∨ m z = 1 ∧ z.re < 1 / 2
      let east := roots.filter fun z => 2 ≤ m z ∨ m z = 1 ∧ 1 / 2 < z.re
      let rest := (if west.card ≤ east.card then west else east) ∪ fringe
      let scale := Real.log (T / (2 * Real.pi))
      let width := band * scale
      let grid := ⌊T * width / (2 * Real.pi)⌋₊
      let g := fun u : ℝ => Real.sqrt (Real.cos (Real.sqrt 2 * u / scale)) *
        Real.smoothTransition (width / 2 - |u|)
      let norm := Real.sqrt (width * ∫ u : ℝ, g u ^ 2)
      let freq := fun (i : Fin grid) (z : ℂ) => z.im - (T + 2 * Real.pi * i.val / width)
      let wt := fun z : ℂ => Real.sqrt (if z ∈ roots ∧ m z = 1 then 2 else (m z : ℝ))
      let F : Matrix (Fin grid) ↥simple ℂ := fun i z =>
        (((∫ u : ℝ, g u * Real.cos (freq i z.val * u)) / norm : ℝ) : ℂ)
      let W : Matrix (Fin grid) ↥rest ℂ := fun i z =>
        ((wt z.val * (∫ u : ℝ, g u * Real.cos (freq i z.val * u) *
          Real.cosh ((z.val.re - 1 / 2) * u)) / norm : ℝ) : ℂ)
      let V : Matrix (Fin grid) ↥rest ℂ := fun i z =>
        ((wt z.val * (∫ u : ℝ, g u * Real.sin (freq i z.val * u) *
          Real.sinh ((z.val.re - 1 / 2) * u)) / norm : ℝ) : ℂ)
      let A := F * Fᴴ + (W * Wᴴ - V * Vᴴ)
      (A * A).trace.re ≤ (montgomeryTaylorConst⁻¹ + δ) * N (DirichletCharacter.LFunction χ) T (2 * T)

theorem absorb197 {w r s n h k d e x a h' : ℝ} (hd : d = e / 9)
    (fr : h ≤ d*n) (cost : w + 2*s + 4*r ≤ 4*n + 4*h)
    (first : (1-d)*n ≤ a) (second : x ≤ (k+d)*n)
    (low : 4*a - 4*r - 3*s + h' ≤ x) : w - s + h' ≤ (k+e)*n := by
  subst d
  linarith

theorem main : H1 → H2 → H3 → OMA.R_DirichletCharacter_distinct_prop_lt_R1_H1_R1.H1 := by
  intro boundary first second modulus _ χ hχ ε hε lower hl hl'
  let δ := ε / 9
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨band, bl, bu, two⟩ := second modulus χ hχ δ hd lower hl hl'
  have bp := hl.trans bl
  refine ⟨band, bl, bu, ?_⟩
  filter_upwards [boundary modulus χ hχ δ hd, first modulus χ hχ δ hd band bp bu,
    two, eventually_gt_atTop (2 * Real.pi)] with T edge one high hT
  intro roots hr
  obtain ⟨fringe, hf, small⟩ := edge
  let m := analyticOrderNatAt (DirichletCharacter.LFunction χ)
  let simple := roots.filter fun z => z.re = 1 / 2 ∧ m z = 1
  let west := roots.filter fun z => 2 ≤ m z ∨ m z = 1 ∧ z.re < 1 / 2
  let east := roots.filter fun z => 2 ≤ m z ∨ m z = 1 ∧ 1 / 2 < z.re
  let rest := (if west.card ≤ east.card then west else east) ∪ fringe
  let scale := Real.log (T / (2 * Real.pi))
  let width := band * scale
  let grid := ⌊T * width / (2 * Real.pi)⌋₊
  let g := fun u : ℝ => Real.sqrt (Real.cos (Real.sqrt 2 * u / scale)) *
    Real.smoothTransition (width / 2 - |u|)
  let norm := Real.sqrt (width * ∫ u : ℝ, g u ^ 2)
  let freq := fun (i : Fin grid) (z : ℂ) => z.im - (T + 2 * Real.pi * i.val / width)
  let wt := fun z : ℂ => Real.sqrt (if z ∈ roots ∧ m z = 1 then 2 else (m z : ℝ))
  let F : Matrix (Fin grid) ↥simple ℂ := fun i z =>
    (((∫ u : ℝ, g u * Real.cos (freq i z.val * u)) / norm : ℝ) : ℂ)
  let W : Matrix (Fin grid) ↥rest ℂ := fun i z =>
    ((wt z.val * (∫ u : ℝ, g u * Real.cos (freq i z.val * u) *
      Real.cosh ((z.val.re - 1 / 2) * u)) / norm : ℝ) : ℂ)
  let V : Matrix (Fin grid) ↥rest ℂ := fun i z =>
    ((wt z.val * (∫ u : ℝ, g u * Real.sin (freq i z.val * u) *
      Real.sinh ((z.val.re - 1 / 2) * u)) / norm : ℝ) : ℂ)
  let A := F * Fᴴ + (W * Wᴴ - V * Vᴴ)
  let mass : ℝ := N (DirichletCharacter.LFunction χ) T (2 * T)
  have bd1 : (1 - δ) * mass ≤ A.trace.re := one roots fringe hr hf
  have bd2 : (A * A).trace.re ≤ (montgomeryTaylorConst⁻¹ + δ) * mass := high roots fringe hr hf
  have width_pos : 0 < width := mul_pos bp (Real.log_pos ((one_lt_div (by positivity)).mpr hT))
  have hg : Continuous g := by
    refine Continuous.mul ?_ (Real.smoothTransition.continuous.comp ?_)
    · fun_prop
    · fun_prop
  have hs (u : ℝ) (hu : width / 2 ≤ |u|) : g u = 0 := by
    unfold g
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hu), mul_zero]
  have hF : (Fᴴ * F).trace.re ≤ Fintype.card ↥simple :=
    column197 width T grid g (fun z : ↥simple => z.val.im) width_pos hg hs
  have hQ : (W * Wᴴ - V * Vᴴ).IsHermitian :=
    (isHermitian_mul_conjTranspose_self W).sub (isHermitian_mul_conjTranspose_self V)
  have lowerBound := frame197 F _ W hQ (by
    rw [sub_sub_cancel]
    exact posSemidef_self_mul_conjTranspose V) hF
  rw [Fintype.card_coe, Fintype.card_coe] at lowerBound
  have hmass : (∑ z ∈ roots, (m z : ℝ)) = mass := by
    dsimp only [mass, N, Complex.zeroCountOn, m]
    rw [← hr, finsum_mem_coe_finset, Nat.cast_sum]
  have counts := cost197 roots fringe m
  dsimp only at counts
  rw [hmass] at counts
  exact absorb197 (show δ = ε / 9 from rfl) small counts bd1 bd2 lowerBound

end OMA.R_DirichletCharacter_distinct_prop_lt_R1_H1_R1_H1_R1
