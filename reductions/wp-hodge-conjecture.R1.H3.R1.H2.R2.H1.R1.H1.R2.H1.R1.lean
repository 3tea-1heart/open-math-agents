import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-
Construct the paired embeddings, product estimate, common height and jet budget.

The open geometric input asks for samples which respond to integral parameters
with linear growth at every embedding and finitely many local quadratic models
over an integer grid. Its label bound must be fixed before the tests are chosen.
It does not provide a number field, a height scale, a truncation order or any
Taylor coefficients. The second input is finite polynomial approximation for
a quadratic equation, uniform in the auxiliary dimension.

First round in a small biquadratic direction. For H = 2^n this gives images
bounded by H^16 on one side of sqrt(2) and H^(-2) on the other. Lifting through
the monic polynomial with roots 0,...,31 changes the first bound to 31+sqrt(H)
and preserves the decay up to a fixed factor by separation of the grid. Thus
ordinary linear growth suffices. The field norm of a nonzero algebraic integer
gives the product estimate. The unit 1+sqrt(2) balances the two embedding lists.
-/

namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2_H1_R1
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, d ≤ 2*k → k+2 ≤ d →
  ∃ J : ℕ, 0 < J ∧
    ∀ F : Finset (AmbientForm (HSpace n) (2*k)), (∀ ω ∈ F,
        (∀ z ∈ X, ‖ω z‖ ≤ 1) ∧ (∀ r : ℕ, ContDiff ℝ r ω) ∧
        (∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n+1) → ℂ)),
          HolLiftInto X U g → ∀ u ∈ U,
            let F := fun t => projPt (g t)
            let L := fderiv ℝ F u
            ∀ v : Fin (2*k+1) → HChartSpace d,
              extDeriv ω (F u) (fun i => L (v i)) = 0) ∧
        ∃ c : Chain (2*k) (HSpace n), ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c ∧
          (∀ α, OffDiagonalTest X d k α → period α c = 0) ∧ period ω c ≠ 0) →
    ∃ (N : ℕ) (x : Fin N → HSpace n),
      (∀ i, x i ∈ X) ∧ (∀ ω ∈ F, ∃ i, ω (x i) ≠ 0) ∧
      ∀ ε : ℝ, 0 < ε →
      let O := ↥(integralClosure ℤ ℂ)
      ∃ (v : Fin N → Fin k → ℂ) (M : ℝ), 1 ≤ M ∧
        ∀ u : Fin N → Fin k → O, (∀ i q, ‖(u i q : ℂ) - v i q‖ < M⁻¹) →
        ∃ (z : Fin N → Fin (n+1) → O) (c : Fin N → Fin (n+1) → ℂ),
          (∀ i j l, ‖c i j * (z i l : ℂ) - x i (l,j)‖ ≤ ε) ∧
          ∀ σ : O →+* ℂ,
          let w := fun i q => σ (u i q)
          (∀ i l, ‖σ (z i l)‖ ≤ M * (1+‖w i‖)) ∧
          ∃ m : ℕ, let V := Fin m → ℂ
          ∃ (a : Fin N → Fin J) (d : Fin J → Fin (n+1) → ℂ)
            (L : Fin J → (Fin k → ℂ) →L[ℂ] V)
            (B : Fin J → V →L[ℂ] V →L[ℂ] V)
            (p : Fin (n+1) → Fin m),
            (∀ b, ‖d b‖ ≤ M ∧ ‖L b‖ ≤ M ∧ ‖B b‖ ≤ M) ∧
            ∀ i, ∀ g : Fin k → Fin 32,
              let t := fun q => w i q - ((g q).val:ℂ)
              ‖t‖ ≤ M⁻¹ → ∃ y : V,
                ‖y‖ ≤ M * ‖t‖ ∧ y = L (a i) t + B (a i) y y ∧
                ∀ l, σ (z i l) = d (a i) l + y (p l)

def H2 : Prop :=
  ∀ k T : ℕ, 0 < T → ∀ M : ℝ, 1 ≤ M →
  ∃ C : ℝ, M ≤ C ∧
    ∀ m : ℕ, let V := Fin m → ℂ
    ∀ (L : (Fin k → ℂ) →L[ℂ] V) (B : V →L[ℂ] V →L[ℂ] V) (d : ℂ) (j : Fin m),
      ‖L‖ ≤ M → ‖B‖ ≤ M → ‖d‖ ≤ M →
      ∃ P : (Fin k → Fin T) → ℂ, (∀ b, ‖P b‖ ≤ C) ∧
        ∀ (w : Fin k → ℂ) (y : V), ‖w‖ ≤ 1 → ‖y‖ ≤ M * ‖w‖ →
          y = L w + B y y →
          ‖d + y j - ∑ b, P b * ∏ q, w q ^ (b q).val‖ ≤ C * ‖w‖^T

namespace SmallConjugates

lemma root_window {x a b : ℝ} {n : ℕ} (lo : 0 ≤ a) (hi : 0 ≤ b)
    (ha : a^2 < n) (hb : (n:ℝ) < b^2) (hx : x = Real.sqrt n) :
    a ≤ x ∧ x ≤ b := by
  subst x
  have u := Real.sq_sqrt (show 0 ≤ (n : ℝ) from Nat.cast_nonneg _)
  have v := Real.sqrt_nonneg (n:ℝ)
  constructor <;> nlinarith

lemma sizes :
    let x := Real.sqrt 2
    let y := Real.sqrt 3
    let z := Real.sqrt 6
    let θ := 2827 + 1999*x - 1632*y - 1154*z
    1/2 ≤ θ ∧ θ ≤ 3/4 ∧
    |2827 + 1999*x + 1632*y + 1154*z| ≤ 16384 ∧
    |2827 - 1999*x - 1632*y + 1154*z| ≤ 1/16 ∧
    |2827 - 1999*x + 1632*y - 1154*z| ≤ 1/16 := by
  dsimp only
  have hx := root_window (n:=2) (a:=1.41421356) (b:=1.41421357)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl
  have hy := root_window (n:=3) (a:=1.73205080) (b:=1.73205081)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl
  have hz := root_window (n:=6) (a:=2.44948974) (b:=2.44948975)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl
  norm_num at hx hy hz
  simp only [abs_le]
  constructor
  · linarith
  · repeat' constructor
    all_goals linarith

lemma integral_root (n : ℕ) :
    (Real.sqrt n : ℂ) ∈ integralClosure ℤ ℂ := by
  change IsIntegral ℤ _
  apply IsIntegral.of_pow (n:=2) (by decide)
  rw [← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
  exact isIntegral_natCast n

lemma radical_choice (r : integralClosure ℤ ℂ) (x : ℝ) (a : ℕ)
    (hr : (r:ℂ) = (x:ℂ)) (hx : x^2 = a)
    (σ : integralClosure ℤ ℂ →+* ℂ) :
    σ r = (x:ℂ) ∨ σ r = -(x:ℂ) := by
  have squ : r^2 = (a:integralClosure ℤ ℂ) := by
    apply Subtype.ext
    change ((r:ℂ)^2) = _
    rw [hr, ← Complex.ofReal_pow,hx]
    simp
  apply eq_or_eq_neg_of_sq_eq_sq
  rw [← map_pow,squ,map_natCast,← Complex.ofReal_pow,hx,Complex.ofReal_natCast]

lemma real_twist (x y : ℝ) :
    ‖(2827 : ℂ) + 1999*(x:ℂ) - 1632*(y:ℂ) - 1154*((x:ℂ)*(y:ℂ))‖ =
      |2827 + 1999*x - 1632*y - 1154*(x*y)| := by
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  push_cast
  rfl

lemma separated :
    let O := ↥(integralClosure ℤ ℂ)
    ∃ r b : O, (r:ℂ) = (Real.sqrt 2 : ℂ) ∧
      1/2 ≤ ‖(b:ℂ)‖ ∧ ‖(b:ℂ)‖ ≤ 3/4 ∧
      ∀ σ : O →+* ℂ,
        (σ r = (Real.sqrt 2 : ℂ) → ‖σ b‖ ≤ 16384) ∧
        (σ r = -(Real.sqrt 2 : ℂ) → ‖σ b‖ ≤ 1/16) := by
  intro O
  let r : O := ⟨(Real.sqrt 2 : ℂ),by simpa using integral_root 2⟩
  let s : O := ⟨(Real.sqrt 3 : ℂ),by simpa using integral_root 3⟩
  let b : O := 2827 + 1999*r - 1632*s - 1154*(r*s)
  have zz : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  obtain ⟨lo,hi,big,neg,neg'⟩ := sizes
  have same : ‖(b:ℂ)‖ = 2827 + 1999 * Real.sqrt 2 - 1632 * Real.sqrt 3 -
      1154 * Real.sqrt 6 := by
    let f : O →+* ℂ := (integralClosure ℤ ℂ).val.toRingHom
    change ‖f b‖ = _
    unfold b
    simp only [map_sub,map_mul,map_add,map_ofNat]
    rw [show f r = (Real.sqrt 2 : ℂ) from rfl,show f s = (Real.sqrt 3 : ℂ) from rfl]
    rw [real_twist,zz,abs_of_nonneg (by linarith)]
  refine ⟨r,b,rfl,by rw [same]; exact lo,by rw [same]; exact hi,?_⟩
  intro σ
  have ss := radical_choice s (Real.sqrt 3) 3 rfl
    (by norm_num) σ
  simp only [b,map_sub,map_mul,map_add,map_ofNat]
  constructor
  · intro e
    rcases ss with h|h
    · rw [e,h,real_twist,zz,abs_of_nonneg (by linarith)]
      linarith
    · rw [e,h,← Complex.ofReal_neg,real_twist]
      simpa only [mul_neg, sub_neg_eq_add, zz] using big
  · intro e
    rcases ss with h|h
    · rw [e,h,← Complex.ofReal_neg,real_twist,neg_mul,zz]
      simpa only [mul_neg, sub_neg_eq_add, ← sub_eq_add_neg] using neg
    · rw [e,h,← Complex.ofReal_neg,← Complex.ofReal_neg,real_twist,neg_mul_neg,zz]
      simpa only [mul_neg, sub_neg_eq_add, ← sub_eq_add_neg] using neg'


lemma approx_gauss (x : ℂ) :
    let O := ↥(integralClosure ℤ ℂ)
    ∃ z : O, ‖(z:ℂ)-x‖ ≤ 2 ∧ ∀ σ : O →+* ℂ, ‖σ z‖ ≤ 2*‖x‖+2 := by
  intro O
  let a : ℤ := ⌊x.re⌋
  let b : ℤ := ⌊x.im⌋
  have ha : |(a:ℝ)-x.re| ≤ 1 := abs_le.mpr (by
    dsimp only [a]
    constructor <;> linarith [Int.floor_le x.re,Int.lt_floor_add_one x.re])
  have hb : |(b:ℝ)-x.im| ≤ 1 := abs_le.mpr (by
    dsimp only [b]
    constructor <;> linarith [Int.floor_le x.im,Int.lt_floor_add_one x.im])
  have u : IsIntegral ℤ Complex.I := by
    apply IsIntegral.of_pow (n:=2) (by decide)
    rw [Complex.I_sq]
    simpa using (isIntegral_intCast (R:=ℤ) (B:=ℂ) (-1))
  let t : O := ⟨Complex.I,u⟩
  let z : O := (a:O)+(b:O)*t
  refine ⟨z,?_,?_⟩
  · let f : O →+* ℂ := (integralClosure ℤ ℂ).val.toRingHom
    change ‖f z - x‖ ≤ 2
    unfold z
    rw [map_add,map_mul,map_intCast,map_intCast,show f t = Complex.I from rfl]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re,Complex.add_re,Complex.intCast_re,Complex.mul_re,
      Complex.I_re,Complex.I_im,Complex.intCast_im,Complex.sub_im,Complex.add_im,
      Complex.mul_im,mul_zero,mul_one,sub_zero,add_zero,zero_add]
    linarith
  · intro σ
    have it : t^2 = -1 := by
      apply Subtype.ext
      exact Complex.I_sq
    have unit : ‖σ t‖ = 1 := by
      have sq : ‖σ t‖^2=1 := by rw [← norm_pow,← map_pow,it,map_neg,map_one,norm_neg,norm_one]
      nlinarith [norm_nonneg (σ t)]
    unfold z
    rw [map_add,map_mul,map_intCast,map_intCast]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,unit,mul_one,Complex.norm_intCast,Complex.norm_intCast]
    have au := abs_sub_abs_le_abs_sub (a:ℝ) x.re
    have bu := abs_sub_abs_le_abs_sub (b:ℝ) x.im
    linarith [Complex.abs_re_le_norm x,Complex.abs_im_le_norm x]

lemma large_scale (M L : ℝ) (p : 0 < M) :
    ∃ n : ℕ, M < (2 : ℝ)^n ∧ L < (2:ℝ)^n ∧
      2 * (3/4:ℝ)^n < M⁻¹ := by
  have high := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  have small := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 3/4 by norm_num) (by norm_num)
  have low := small.eventually (gt_mem_nhds (show (0:ℝ) < M⁻¹/2 by positivity))
  obtain ⟨n,hM,hL,h⟩ := ((high.eventually (eventually_gt_atTop M)).and
    ((high.eventually (eventually_gt_atTop L)).and low)).exists
  exact ⟨n,hM,hL,by linarith⟩

lemma scaled (n : ℕ) (b : ℂ) (lo : 1/2 ≤ ‖b‖) (hi : ‖b‖ ≤ 3/4)
    (v : ℂ) (large : 2 * ‖v‖ + 2 ≤ (2:ℝ)^n) :
    let O := ↥(integralClosure ℤ ℂ)
    ∃ y : O, ‖b^n * (y:ℂ)-v‖ ≤ 2*(3/4:ℝ)^n ∧
      ∀ σ : O →+* ℂ, ‖σ y‖ ≤ ((2:ℝ)^n)^2 := by
  intro O
  have pb : 0 < ‖b‖ := by linarith
  have pn := pow_pos pb n
  have bn : b^n ≠ 0 := norm_pos_iff.mp (by rw [norm_pow];exact pn)
  have one : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have norm : 1 ≤ ‖b‖^n * 2^n := by
    rw [← mul_pow]
    exact one_le_pow₀ (by linarith)
  obtain ⟨y,hy,all⟩ := approx_gauss (v / b^n)
  refine ⟨y,?_,?_⟩
  · have eq : b^n * (y:ℂ) - v = b^n * ((y:ℂ) - v / b^n) := by
      rw [mul_sub,mul_div_cancel₀ _ bn]
    rw [eq,norm_mul,norm_pow,mul_comm]
    exact mul_le_mul hy (pow_le_pow_left₀ pb.le hi n) pn.le (by norm_num)
  · intro σ
    refine (all σ).trans ?_
    rw [norm_div,norm_pow]
    have h : ‖v‖ / ‖b‖^n ≤ ‖v‖ * (2:ℝ)^n := by
      rw [div_le_iff₀ pn,mul_assoc,mul_comm ((2:ℝ)^n)]
      exact le_mul_of_one_le_right (norm_nonneg _) norm
    have t := mul_le_mul_of_nonneg_right large (show (0:ℝ) ≤ 2^n by positivity)
    nlinarith only [t,h,one]

lemma large_image (a y : ℝ) (pa : 0 ≤ a) (py : 0 ≤ y)
    (n : ℕ) (ha : a ≤ 16384) (hy : y ≤ ((2:ℝ)^n)^2) :
    a ^ n * y ≤ ((2:ℝ)^n)^16 := by
  refine (mul_le_mul (pow_le_pow_left₀ pa ha n) hy py (by positivity)).trans ?_
  rw [show (16384:ℝ) = 2^14 by norm_num, ← pow_mul, mul_comm 14 n, pow_mul, ← pow_add]

lemma small_image (a y : ℝ) (pa : 0 ≤ a) (py : 0 ≤ y)
    (n : ℕ) (ha : a ≤ 1/16) (hy : y ≤ ((2:ℝ)^n)^2) :
    a ^ n * y ≤ (((2:ℝ)^n)⁻¹)^2 := by
  refine (mul_le_mul (pow_le_pow_left₀ pa ha n) hy py (by positivity)).trans ?_
  rw [show (1/16:ℝ) = (2^4)⁻¹ by norm_num, inv_pow, ← pow_mul, mul_comm 4 n, pow_mul]
  have p : (2:ℝ)^n ≠ 0 := by positivity
  apply le_of_eq
  generalize (2:ℝ)^n = b at *
  field_simp

lemma specialize :
  let O := ↥(integralClosure ℤ ℂ)
  ∀ (N k : ℕ) (v : Fin N → Fin k → ℂ) (M : ℝ), 1 ≤ M →
  ∃ (u : Fin N → Fin k → O) (r : O) (H : ℝ),
    (r : ℂ) = (Real.sqrt 2 : ℂ) ∧ M < H ∧
    (∀ i q, ‖(u i q : ℂ) - v i q‖ < M⁻¹) ∧
    ∀ σ : O →+* ℂ,
    (σ r = (Real.sqrt 2 : ℂ) → ∀ i, ‖fun q => σ (u i q)‖ ≤ H^16) ∧
    (σ r = -(Real.sqrt 2 : ℂ) → ∀ i, ‖fun q => σ (u i q)‖ ≤ (H⁻¹)^2) := by
  intro O N k v M hM
  obtain ⟨r,b,hr,lo,hi,sep⟩ := separated
  obtain ⟨n,high,hu,sm⟩ := large_scale M (2*‖v‖+2) (by linarith)
  have bounded (i : Fin N) (q : Fin k) : 2 * ‖v i q‖ + 2 ≤ (2:ℝ)^n := by
    have h := (norm_le_pi_norm (v i) q).trans (norm_le_pi_norm v i)
    linarith
  choose y close controlled using
    (fun i q => scaled n (b:ℂ) lo hi (v i q) (bounded i q))
  refine ⟨fun i q => b^n * y i q, r, 2^n, hr,high,?_,?_⟩
  · intro i q
    let f : O →+* ℂ := (integralClosure ℤ ℂ).val.toRingHom
    change ‖f (b^n * y i q) - v i q‖ < M⁻¹
    rw [map_mul,map_pow]
    exact lt_of_le_of_lt (close i q) sm
  intro σ
  constructor
  · intro e i
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ((2:ℝ)^n)^16)).mpr
    intro q
    dsimp only
    rw [map_mul,map_pow,norm_mul,norm_pow]
    exact large_image _ _ (norm_nonneg _) (norm_nonneg _) n ((sep σ).1 e) (controlled i q σ)
  · intro e i
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (((2:ℝ)^n)⁻¹)^2)).mpr
    intro q
    dsimp only
    rw [map_mul,map_pow,norm_mul,norm_pow]
    exact small_image _ _ (norm_nonneg _) (norm_nonneg _) n ((sep σ).2 e) (controlled i q σ)

end SmallConjugates
namespace GridLift
open Polynomial

lemma avoid (v : ℂ) (δ : ℝ) (hδ : 0 ≤ δ) (s : Multiset ℂ)
    (gap : ∀ z ∈ s, δ ≤ ‖v - z‖) :
    δ ^ s.card ≤ ‖(s.map fun z => v-z).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
    rw [Multiset.card_cons,pow_succ',Multiset.map_cons,Multiset.prod_cons,norm_mul]
    exact mul_le_mul (gap x (by simp)) (ih (fun z hz => gap z (by simp [hz])))
      (pow_nonneg hδ _) (norm_nonneg _)

lemma grid_lift (r : ℕ) (pr : 0 < r) (v : ℂ) (δ : ℝ) (hδ : 0 < δ) (u : integralClosure ℤ ℂ)
    (small : ‖(u:ℂ) - ∏ j : Fin r, (v-(j.val:ℂ))‖ < δ^r) :
    ∃ t : integralClosure ℤ ℂ, ‖(t:ℂ)-v‖ < δ ∧
      (∏ j : Fin r, (t - j.val)) = u := by
  let O := ↥(integralClosure ℤ ℂ)
  let f : O[X] := ∏ j : Fin r, (X - C (j.val:O))
  have hf : f.Monic := monic_prod_X_sub_C (fun j : Fin r => (j.val:O)) _
  have deg : f.natDegree = r := by
    calc
      _ = ∑ j : Fin r, (X - C (j.val:O)).natDegree :=
        natDegree_prod_of_monic Finset.univ (fun j : Fin r => (X - C (j.val:O))) (fun i _ => monic_X_sub_C _)
      _ = ∑ _j : Fin r, 1 := Finset.sum_congr rfl (fun i _ => natDegree_X_sub_C _)
      _ = r := by simp
  let h := f - C u
  have mono : h.Monic := hf.sub_of_left (degree_lt_degree (show (C u).natDegree < f.natDegree by rw [natDegree_C,deg];exact pr))
  let g : ℂ[X] := h.map (algebraMap O ℂ)
  have mg : g.Monic := mono.map _
  have dg : g.natDegree = r := (mono.natDegree_map _).trans (natDegree_sub_C.trans deg)
  have ev (x : ℂ) : g.eval x = (∏ j : Fin r, (x-(j.val:ℂ))) - (u:ℂ) := by
    let ψ := algebraMap O ℂ
    change ((f-C u).map ψ).eval x = _ - ψ u
    rw [Polynomial.map_sub,Polynomial.map_C,eval_sub,eval_C]
    apply congrArg (fun a => a - ψ u)
    change ((∏ j : Fin r, (X - C (j.val:O))).map ψ).eval x = _
    rw [Polynomial.map_prod,eval_prod]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,eval_sub,eval_X,eval_C,map_natCast]
  have small' : ‖g.eval v‖ < δ^r := by rw [ev,norm_sub_rev];exact small
  have ex : ∃ z ∈ g.roots, ‖v-z‖ < δ := by
    by_contra! no
    have t := avoid v δ hδ.le g.roots no
    rw [← (IsAlgClosed.splits g).natDegree_eq_card_roots,dg,
      ← (IsAlgClosed.splits g).eval_eq_prod_roots_of_monic mg v] at t
    exact small'.not_ge t
  obtain ⟨z,hz,close⟩ := ex
  have zero : g.eval z = 0 := (mem_roots mg.ne_zero).mp hz
  have int : IsIntegral O z := by
    refine ⟨h,mono,?_⟩
    rw [eval₂_eq_eval_map]
    exact zero
  let t : O := ⟨z,isIntegral_trans z int⟩
  refine ⟨t,by rw [norm_sub_rev];exact close,?_⟩
  let φ : O →+* ℂ := (integralClosure ℤ ℂ).val.toRingHom
  apply (show Function.Injective φ from fun _ _ e => Subtype.ext e)
  simp only [map_prod,map_sub,map_natCast]
  rw [ev] at zero
  exact sub_eq_zero.mp zero


lemma grid_gap {j i : Fin 32} (h : j ≠ i) : 1 ≤ ‖(i.val:ℂ) - j.val‖ := by
  have n : (i.val:ℤ) - j.val ≠ 0 := by
    intro eq
    exact h (Fin.ext (by exact_mod_cast (sub_eq_zero.mp eq).symm))
  rw [show (i.val:ℂ) - j.val = (((i.val:ℤ)-j.val:ℤ):ℂ) by push_cast; rfl,
    Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs n

lemma near_grid {z : ℂ} {H : ℝ} (hh : (2:ℝ)^32 ≤ H)
    (h : (∏ i : Fin 32, ‖z - (i.val:ℂ)‖) ≤ (H⁻¹)^2) :
    ∃ i : Fin 32, ‖z - (i.val:ℂ)‖ ≤ 2^31 * (H⁻¹)^2 := by
  have hp : 0 < H := by linarith
  have sm : (H⁻¹)^2 < (1/2:ℝ)^32 := by
    have k := inv_anti₀ (show (0:ℝ) < 2^32 by positivity) hh
    refine lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) k _) ?_
    norm_num
  obtain ⟨i,lo⟩ : ∃ i : Fin 32, ‖z - (i.val:ℂ)‖ < 1/2 := by
    by_contra! bad
    have t := Finset.prod_le_prod (s:=Finset.univ) (fun _ _ => by norm_num : ∀ i ∈ (Finset.univ : Finset (Fin 32)), (0:ℝ) ≤ 1/2) (fun i _ => bad i)
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at t
    exact sm.not_ge (t.trans h)
  have lower (j : Fin 32) (hj : j ∈ Finset.univ.erase i) :
      1/2 ≤ ‖z - (j.val:ℂ)‖ := by
    have u := grid_gap (Finset.mem_erase.mp hj).1
    have v := norm_add_le ((i.val:ℂ) - z) (z - (j.val:ℂ))
    rw [sub_add_sub_cancel,norm_sub_rev (i.val:ℂ) z] at v
    linarith
  have t : (1/2:ℝ)^31 ≤ ∏ j ∈ Finset.univ.erase i, ‖z - (j.val:ℂ)‖ := by
    have v := Finset.prod_le_prod (fun _ _ => by norm_num : ∀ j ∈ Finset.univ.erase i,
      (0:ℝ) ≤ 1/2) lower
    simpa [Finset.card_erase_of_mem (Finset.mem_univ i)] using v
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at h
  have r := (mul_le_mul_of_nonneg_left t (norm_nonneg (z - (i.val:ℂ)))).trans h
  exact ⟨i,by linarith only [r]⟩

lemma far_grid {z : ℂ} {H : ℝ} (hh : 0 < H)
    (h : (∏ i : Fin 32, ‖z - (i.val:ℂ)‖) ≤ H^16) :
    ‖z‖ ≤ 31 + Real.sqrt H := by
  by_contra! e
  have lower (i : Fin 32) : ‖z‖ - 31 ≤ ‖z - (i.val:ℂ)‖ := by
    have u : (i.val:ℝ) ≤ 31 := by exact_mod_cast (by omega : i.val ≤ 31)
    have v := norm_sub_norm_le z (i.val:ℂ)
    rw [Complex.norm_natCast] at v
    linarith
  have ph : 0 ≤ Real.sqrt H := Real.sqrt_nonneg _
  have b := Finset.prod_le_prod (fun _ _ => by linarith : ∀ i ∈ (Finset.univ : Finset (Fin 32)), 0 ≤ ‖z‖ - 31) (fun i _ => lower i)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at b
  have gt := pow_lt_pow_left₀ (show Real.sqrt H < ‖z‖-31 by linarith) ph (by decide : 32 ≠ 0)
  rw [show (32:ℕ)=2*16 from rfl,pow_mul,Real.sq_sqrt hh.le] at gt
  exact gt.not_ge (b.trans h)

lemma scales {M H : ℝ} (hm : 1 ≤ M) (hh : (2^32 * M)^2 ≤ H) :
    2^32 ≤ H ∧ M * (1 + (31 + Real.sqrt H)) ≤ H ∧
      M * (2^31 * (H⁻¹)^2) ≤ H⁻¹ := by
  have hs : 2^32 * M ≤ Real.sqrt H := by
    rw [← Real.sqrt_sq (show 0 ≤ 2^32 * M by linarith)]
    exact Real.sqrt_le_sqrt hh
  have hq : 32 ≤ Real.sqrt H := by linarith
  have sp : 0 ≤ Real.sqrt H := by positivity
  have hm' : 2^32 * M ≤ H := by nlinarith
  have ph : 0 < H := by linarith
  refine ⟨by linarith,?_,?_⟩
  · calc
      _ ≤ M * (2 * Real.sqrt H) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = (2*M)*Real.sqrt H := by ring
      _ ≤ Real.sqrt H * Real.sqrt H := mul_le_mul_of_nonneg_right (by linarith) sp
      _ = H := Real.mul_self_sqrt ph.le
  · calc
      _ = (2^31*M) * (H⁻¹)^2 := by ring
      _ ≤ H * (H⁻¹)^2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = H⁻¹ := by rw [pow_two,← mul_assoc,mul_inv_cancel₀ ph.ne',one_mul]

lemma grid_specialize (N k : ℕ) (v : Fin N → Fin k → ℂ) (M G : ℝ) (hm : 1 ≤ M) :
    let O := ↥(integralClosure ℤ ℂ)
    ∃ (u : Fin N → Fin k → O) (r : O) (H : ℝ),
      (r : ℂ) = (Real.sqrt 2 : ℂ) ∧ G < H ∧
      (∀ i q, ‖(u i q : ℂ) - v i q‖ < M⁻¹) ∧
      ∀ σ : O →+* ℂ,
        (σ r = (Real.sqrt 2 : ℂ) → ∀ i, M * (1+‖fun q => σ (u i q)‖) ≤ H) ∧
        (σ r = -(Real.sqrt 2 : ℂ) → ∀ i, ∃ g : Fin k → Fin 32,
          M * ‖fun q => σ (u i q) - ((g q).val:ℂ)‖ ≤ H⁻¹) := by
  intro O
  let R := max G (max (M^32) ((2^32*M)^2))
  have r1 : M^32 ≤ R := le_max_of_le_right (le_max_left _ _)
  have r2 : (2^32*M)^2 ≤ R := le_max_of_le_right (le_max_right _ _)
  have one : 1 ≤ M^32 := one_le_pow₀ hm
  let V := fun i q => ∏ j : Fin 32, (v i q-(j.val:ℂ))
  obtain ⟨w,r,H,hr,ph,fit,size⟩ :=
    SmallConjugates.specialize N k V R (one.trans r1)
  have pm : 0 < M := by linarith
  have near : R⁻¹ ≤ (M⁻¹)^32 := by
    rw [inv_pow]
    exact inv_anti₀ (by positivity) r1
  choose u close eq using (fun i q =>
    grid_lift 32 (by decide) (v i q) M⁻¹ (by positivity) (w i q)
      ((fit i q).trans_le near))
  refine ⟨u,r,H,hr,lt_of_le_of_lt (le_max_left _ _) ph,close,?_⟩
  intro σ
  obtain ⟨hu,up,down⟩ := scales hm (r2.trans ph.le)
  have hh : 0 < H := by linarith
  have norm_eq (i : Fin N) (q : Fin k) :
      (∏ j : Fin 32, ‖σ (u i q)-(j.val:ℂ)‖) = ‖σ (w i q)‖ := by
    rw [← eq i q]
    simp only [map_prod,map_sub,map_natCast,norm_prod]
  constructor
  · intro pos i
    refine le_trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl ?_) pm.le) up
    apply (pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ) ≤ 31 + Real.sqrt H)).mpr
    intro q
    apply far_grid hh
    rw [norm_eq]
    exact (norm_le_pi_norm (fun q => σ (w i q)) q).trans ((size σ).1 pos i)
  · intro neg i
    have low (q : Fin k) : ∏ j : Fin 32, ‖σ (u i q)-(j.val:ℂ)‖ ≤ (H⁻¹)^2 := by
      rw [norm_eq]
      exact (norm_le_pi_norm (fun q => σ (w i q)) q).trans ((size σ).2 neg i)
    choose g good using (fun q => near_grid hu (low q))
    refine ⟨g,le_trans (mul_le_mul_of_nonneg_left ?_ pm.le) down⟩
    exact (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (2:ℝ)^31 * (H⁻¹)^2)).mpr good

end GridLift

namespace SeedArithmetic

lemma map_extend {A : Type} [CommRing A] [IsDomain A]
    (j : A →+* integralClosure ℤ ℂ) (hj : Function.Injective j)
    (φ : A →+* ℂ) (hφ : Function.Injective φ) :
    ∃ σ : integralClosure ℤ ℂ →+* ℂ, ∀ a, σ (j a) = φ a := by
  let : Algebra A (integralClosure ℤ ℂ) := j.toAlgebra
  let : Algebra A ℂ := φ.toAlgebra
  let : Module.IsTorsionFree A (integralClosure ℤ ℂ) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hj
  let : Module.IsTorsionFree A ℂ :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hφ
  let : Algebra.IsIntegral A (integralClosure ℤ ℂ) :=
    Algebra.IsIntegral.tower_top ℤ
  let f := IsAlgClosed.lift (M:=ℂ) (R:=A) (S:=integralClosure ℤ ℂ)
  exact ⟨f.toRingHom, fun a => f.commutes a⟩

lemma product_bound {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (x : K) (hx : IsIntegral ℤ x) (nx : x ≠ 0) :
    1 ≤ ∏ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ := by
  have scale := Algebra.norm_eq_prod_embeddings ℚ ℂ x
  have iv : IsIntegral ℤ ((algebraMap ℚ ℂ) (Algebra.norm ℚ x)) := by
    rw [scale]
    exact IsIntegral.prod _ (fun τ _ => hx.map τ)
  have hq : IsIntegral ℤ (Algebra.norm ℚ x) :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ ℂ)
      (algebraMap ℚ ℂ).injective).mp iv
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  have nz : m ≠ 0 := by
    intro h
    rw [h, map_zero] at hm
    exact (Algebra.norm_ne_zero_iff.mpr nx) hm.symm
  rw [← norm_prod, ← scale, ← hm]
  simp only [algebraMap_int_eq, eq_intCast, map_intCast, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs nz

lemma balanced {I : Type} [Fintype I] (p : I → Prop) [DecidablePred p]
    (w : I → ℝ) (eq : ∏ i, w i = 1)
    (pos : ∀ i, p i → w i = Real.sqrt 2 + 1)
    (neg : ∀ i, ¬p i → w i = Real.sqrt 2 - 1) :
    Fintype.card {i // p i} = Fintype.card {i // ¬p i} := by
  have u : (Real.sqrt 2 - 1) * (Real.sqrt 2 + 1) = 1 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have one : 1 < Real.sqrt 2 + 1 := by
    have : 0 < Real.sqrt 2 := by positivity
    linarith
  have onea : (∏ i : {i // p i}, w i.val) =
      (Real.sqrt 2 + 1) ^ Fintype.card {i // p i} := by
    rw [← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_congr rfl (fun i _ => pos _ i.property)
  have oneb : (∏ i : {i // ¬p i}, w i.val) =
      (Real.sqrt 2 - 1) ^ Fintype.card {i // ¬p i} := by
    rw [← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_congr rfl (fun i _ => neg _ i.property)
  rw [← Fintype.prod_subtype_mul_prod_subtype p w,onea,oneb] at eq
  have t := congrArg (fun a : ℝ => a * (Real.sqrt 2 + 1) ^
    Fintype.card {i // ¬p i}) eq
  rw [mul_assoc, ← mul_pow, u, one_pow, mul_one, one_mul] at t
  exact (pow_right_strictMono₀ one).injective t

lemma field_pair {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (x : K) (sq : x^2 = 2) :
    ∃ (s : ℕ) (σ τ : Fin s → K →ₐ[ℚ] ℂ), 0 < s ∧
      (∀ i, σ i x = (Real.sqrt 2 : ℂ)) ∧ (∀ i, τ i x = -(Real.sqrt 2 : ℂ)) ∧
      ∀ a : K, IsIntegral ℤ a → a ≠ 0 → 1 ≤ ∏ i, ‖σ i a‖ * ‖τ i a‖ := by
  classical
  have int : IsIntegral ℤ x := by
    apply IsIntegral.of_pow (n:=2) (by decide)
    rw [sq]
    simpa using (isIntegral_natCast (R:=ℤ) (B:=K) 2)
  have ii : IsIntegral ℤ (1:K) := by simpa using (isIntegral_natCast (R:=ℤ) (B:=K) 1)
  have unit : (x+1)*(x-1) = 1 := by linear_combination sq
  let w := fun σ : K →ₐ[ℚ] ℂ => ‖σ (x+1)‖
  let p := fun σ : K →ₐ[ℚ] ℂ => σ x = (Real.sqrt 2 : ℂ)
  have eq : ∏ σ, w σ = 1 := by
    have ne : (x+1)*(x-1) ≠ 0 := by rw [unit];exact one_ne_zero
    have h := product_bound (x+1) (int.add ii) (left_ne_zero_of_mul ne)
    have k := product_bound (x-1) (int.sub ii) (right_ne_zero_of_mul ne)
    refine le_antisymm ?_ h
    refine (le_mul_of_one_le_right (zero_le_one.trans h) k).trans ?_
    simp only [← Finset.prod_mul_distrib, ← norm_mul, ← map_mul,unit,map_one,norm_one,
      Finset.prod_const_one,le_refl]
  have s2 : (Real.sqrt 2 : ℂ)^2=2 := by
    exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have neg (σ : K →ₐ[ℚ] ℂ) (no : ¬p σ) : σ x = -(Real.sqrt 2 : ℂ) :=
    (eq_or_eq_neg_of_sq_eq_sq _ _ (by rw [← map_pow,sq,map_ofNat,s2])).resolve_left no
  have cards : Fintype.card {i // p i} = Fintype.card {i // ¬p i} := by
    refine balanced p w eq ?_ ?_
    · intro i yes
      change i x = (Real.sqrt 2 : ℂ) at yes
      dsimp only [w]
      rw [map_add,map_one,yes,← Complex.ofReal_one,← Complex.ofReal_add,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    · intro i no
      dsimp only [w]
      have hi : 1 < Real.sqrt 2 := by
        nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg 2]
      rw [map_add,map_one,neg i no,← Complex.ofReal_neg,← Complex.ofReal_one,
        ← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)]
      ring
  let s := Fintype.card {i // p i}
  let e : Fin s ≃ {i // p i} := (Fintype.equivFin _).symm
  let f : Fin s ≃ {i // ¬p i} := (Fintype.equivFinOfCardEq cards.symm).symm
  have ps : 0 < s := by
    by_contra! z
    have v := Fintype.card_subtype_compl p
    let : Nonempty (K →ₐ[ℚ] ℂ) := ⟨IsAlgClosed.lift⟩
    have u := Fintype.card_pos (α:=K →ₐ[ℚ] ℂ)
    dsimp only [s] at z
    omega
  refine ⟨s,fun i => (e i).val,fun i => (f i).val,ps,
    fun i => (e i).property, fun i => neg _ (f i).property,?_⟩
  intro a integral ha
  have h := product_bound a integral ha
  rw [← Fintype.prod_subtype_mul_prod_subtype p (fun i => ‖i a‖)] at h
  rw [Finset.prod_mul_distrib]
  rw [Fintype.prod_equiv e _ (fun i => ‖i.val a‖) (by intros; rfl),
    Fintype.prod_equiv f _ (fun i => ‖i.val a‖) (by intros; rfl)]
  exact h


lemma arithmetic_pair :
  let O := ↥(integralClosure ℤ ℂ)
  ∀ (N m : ℕ) (z : Fin N → Fin m → O) (r : O), (r : ℂ) = (Real.sqrt 2 : ℂ) →
  ∃ (A : Subring ℂ) (j : A →+* O) (y : Fin N → Fin m → A)
     (s : ℕ) (σ τ : Fin s → O →+* ℂ),
    0 < s ∧ (∀ a, (j a : ℂ) = (a : ℂ)) ∧ (∀ i l, j (y i l) = z i l) ∧
    (∀ i, σ i r = (Real.sqrt 2 : ℂ)) ∧ (∀ i, τ i r = -(Real.sqrt 2 : ℂ)) ∧
    ∀ a : A, a ≠ 0 → 1 ≤ ∏ i, ‖σ i (j a)‖ * ‖τ i (j a)‖ := by
  classical
  intro O N m z r hr
  let S := insert (r:ℂ) (Set.range (fun i : Fin N × Fin m => (z i.1 i.2 : ℂ)))
  have hS : S.Finite := (Set.finite_range _).insert _
  let K := IntermediateField.adjoin ℚ S
  let : Finite S := hS
  have inc : S ⊆ (K:Set ℂ) := IntermediateField.subset_adjoin ℚ S
  let : FiniteDimensional ℚ K := by
    refine IntermediateField.finiteDimensional_adjoin ?_
    rintro _ (rfl|⟨i,rfl⟩)
    · exact (show IsIntegral ℤ (r:ℂ) from r.property).tower_top
    · exact (show IsIntegral ℤ (z i.1 i.2:ℂ) from (z i.1 i.2).property).tower_top
  let A : Subring ℂ := (integralClosure ℤ ℂ).toSubring ⊓ K.toSubalgebra.toSubring
  let j : A →+* O := Subring.inclusion (show A ≤ (integralClosure ℤ ℂ).toSubring from inf_le_left)
  let b : A →+* K := Subring.inclusion (show A ≤ K.toSubalgebra.toSubring from inf_le_right)
  have hj : Function.Injective j := fun a a' e => Subtype.ext (congrArg (fun i : O => (i:ℂ)) e)
  have hb : Function.Injective b := fun a a' e => Subtype.ext (congrArg (fun i : K => (i:ℂ)) e)
  let y := fun i l => (⟨(z i l:ℂ),(z i l).property,inc (Or.inr ⟨(i,l),rfl⟩)⟩ : A)
  let a : A := ⟨(r:ℂ),r.property,inc (Or.inl rfl)⟩
  have eq : b a ^ 2 = 2 := by
    apply K.val.injective
    rw [map_pow,map_ofNat]
    change (r:ℂ)^2 = 2
    rw [hr]
    exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  obtain ⟨s,σ,τ,ps,hσ,hτ,prod⟩ := field_pair (b a) eq
  have extend (f : K →ₐ[ℚ] ℂ) : ∃ g : O →+* ℂ, ∀ d : A, g (j d) = f (b d) :=
    map_extend j hj (f.toRingHom.comp b) (f.injective.comp hb)
  choose f hf using extend
  refine ⟨A,j,y,s,fun i => f (σ i),fun i => f (τ i),ps,
    fun _ => rfl,fun _ _ => rfl,?_,?_,?_⟩
  · exact fun i => (hf (σ i) a).trans (hσ i)
  · exact fun i => (hf (τ i) a).trans (hτ i)
  intro w nw
  have iw : IsIntegral ℤ (b w) :=
    (isIntegral_algHom_iff (K.val.restrictScalars ℤ) K.val.injective).mp w.property.1
  have bn : b w ≠ 0 := fun zero => nw (hb (zero.trans (map_zero b).symm))
  simp_rw [hf]
  exact prod _ iw bn

end SeedArithmetic
lemma degree_budget (k J : ℕ) :
    let D := 2 * J * (10*(k+2))^k + 1
    2 * (J * (10*((k+1)*D+1))^k) ≤ (D+1)^(k+1) := by
  intro D
  have a : 10*((k+1)*D+1) ≤ 10*(k+2)*(D+1) := by nlinarith
  have b : 2 * J * (10*(k+2))^k ≤ D+1 := by unfold D; omega
  calc
    _ ≤ 2 * (J * (10*(k+2)*(D+1))^k) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a k))
    _ = 2 * J * (10*(k+2))^k * (D+1)^k := by rw [mul_pow]; ring
    _ ≤ (D+1) * (D+1)^k := Nat.mul_le_mul_right _ b
    _ = _ := (pow_succ' _ k).symm

lemma local_cost {M H w : ℝ} (m : 1 ≤ M) (h : M ≤ H)
    (x : 0 ≤ w) (u : M * w ≤ H⁻¹) :
    w ≤ H⁻¹ ∧ w ≤ M⁻¹ ∧ ∀ T : ℕ, 0 < T → M * w^T ≤ (H⁻¹)^T := by
  have a : w ≤ H⁻¹ := (le_mul_of_one_le_left x m).trans u
  have z : 0 ≤ M := by linarith
  refine ⟨a,a.trans (inv_anti₀ (by linarith) h),?_⟩
  intro T pt
  have b : M ≤ M^T := by simpa using pow_le_pow_right₀ m (show 1 ≤ T from pt)
  exact (mul_le_mul_of_nonneg_right b (pow_nonneg x _)).trans
    (by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) u T)

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2.H1 := by
  intro geometry analytic n d X proj k kd dk
  obtain ⟨J,_,sampling⟩ := geometry n d X proj k kd dk
  let D := 2 * J * (10*(k+2))^k + 1
  refine ⟨D, Nat.succ_pos _, ?_⟩
  intro L m T F tests
  obtain ⟨N,x,onX,detect,approx⟩ := sampling F tests
  refine ⟨N,x,onX,detect,?_⟩
  intro ε pe
  have pt : 0 < T := by dsimp only [T]; positivity
  obtain ⟨v,R₀,hR,models⟩ := approx ε pe
  obtain ⟨M,rM,expansion⟩ := analytic k T pt R₀ hR
  have hM : 1 ≤ M := hR.trans rM
  let R := max (2*M) (max (2^L * (L.factorial : ℝ)^2) (((T^k : ℝ)+1)^m))
  have mR : 2*M ≤ R := le_max_left _ _
  have MR : M ≤ R := by linarith
  obtain ⟨u,r,H,hr,hH,fit,size⟩ := GridLift.grid_specialize N k v M R hM
  have mh : M ≤ H := MR.trans hH.le
  obtain ⟨z,c,exactness,germs⟩ :=
    models u (fun i q => (fit i q).trans_le (inv_anti₀ (by linarith) rM))
  obtain ⟨A,j,y,s,σ,τ,ps,hj,jy,sg,tg,product⟩ := SeedArithmetic.arithmetic_pair N (n+1) z r hr
  refine ⟨A,y,c,s,fun a => (σ a).comp j,fun a => (τ a).comp j,H,ps,
    lt_of_le_of_lt (le_max_of_le_right (le_max_left _ _)) hH,
    lt_of_le_of_lt (le_max_of_le_right (le_max_right _ _)) hH,?_,product,?_⟩
  · intro i a l
    have ey : (y i l : ℂ) = (z i l : ℂ) := by rw [← hj,jy]
    rw [ey]
    exact exactness i a l
  intro a
  constructor
  · intro i l
    rw [RingHom.comp_apply,jy]
    exact ((germs (σ a)).1 i l).trans
      ((mul_le_mul_of_nonneg_right rM (by positivity)).trans ((size (σ a)).1 (sg a) i))
  · choose g small using ((size (τ a)).2 (tg a))
    let t := fun i q => τ a (u i q) - ((g i q).val : ℂ)
    obtain ⟨m',group,d',L',B',p,bds,close⟩ := (germs (τ a)).2
    have bounds (i : Fin N) := local_cost hM mh (norm_nonneg (t i)) (small i)
    choose P pP good using (fun b l =>
      expansion m' (L' b) (B' b) (d' b l) (p l)
        (bds b).2.1 (bds b).2.2 ((norm_le_pi_norm (d' b) l).trans (bds b).1))
    refine ⟨J,group,t,fun b u l => P b l u,degree_budget k J,?_,
      fun b u l => (pP b l u).trans mh,?_⟩
    · exact fun i q => (norm_le_pi_norm (t i) q).trans (bounds i).1
    · intro i l
      have small' := (bounds i).2.1.trans (inv_anti₀ (by linarith) rM)
      obtain ⟨v',normy,eq,ev⟩ := close i (g i) small'
      have low := small'.trans (inv_le_one_of_one_le₀ hR)
      rw [RingHom.comp_apply,jy,ev l]
      exact (good (group i) l (t i) v' low normy eq).trans ((bounds i).2.2 T pt)

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2_H1_R1
