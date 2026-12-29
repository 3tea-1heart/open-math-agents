import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
import Mathlib

namespace DerivativeRadius

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bd0e247d53f7dc9f5b3c7e3d87b170bc55760773/reductions/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H4.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.lean
-- Credit: bigdegenenergy
-- Source PR: https://github.com/lefttosolve2/open-math-agents/pull/293340
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
open Polynomial MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section

def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 13 → F.coeff (13-1) = 0 →
    ∀ w u : ℂ, ‖u‖ = 1 →
    limUnder atTop (fun R : ℝ => 2*(13:ℝ)*R - (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) '' Set.Icc (-(R^13)) (R^13)))).toReal) ≤ 827/1000 →
    ∀ k : ℕ, 2 ≤ k → k ≤ 8 →
      let sample : Array ℚ := #[0, 0, 51867037741667/10000000000000, 197371478102009/100000000000000, 97929993639681/100000000000000, 11040613606417/20000000000000, 4172277416171/12500000000000, 10478634696773/50000000000000, 2669106557379/20000000000000]
      let gain : Array ℚ := #[0, 0, 138832971/125000000, 523596541/500000000, 1026171387/1000000000, 50832027/50000000, 505757547/500000000, 1008442061/1000000000, 1006454531/1000000000]
      let G := C (F.natDegree.descFactorial k : ℂ)⁻¹ * derivative^[k] F
      ∀ (ξ : Fin G.natDegree → ℂ), (List.ofFn ξ : Multiset ℂ) = G.roots →
      ∀ R : ℝ, 0 ≤ R → (∀ i, ‖ξ i‖ ≤ R) →
      (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
        ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖)) ≤
      ENNReal.ofReal (((827/1000:ℝ)+(sample[k]?.getD 0:ℚ)*R)/(gain[k]?.getD 0:ℚ))

def H2 : Prop :=
  ∀ (m : ℕ) (ξ : Fin m → ℂ), 2 ≤ m → (∑ j, ξ j)=0 → ∀ i,
    ENNReal.ofReal ((913/500:ℝ)*‖ξ i‖) ≤
      (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
        ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖))

set_option maxHeartbeats 0 in
theorem main : H1 → H2 → _root_.OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro he hs F hF hd hc w u hu hl k hk hkn
  let sample : Array ℚ := #[0, 0, 51867037741667/10000000000000, 197371478102009/100000000000000, 97929993639681/100000000000000, 11040613606417/20000000000000, 4172277416171/12500000000000, 10478634696773/50000000000000, 2669106557379/20000000000000]
  let gain : Array ℚ := #[0, 0, 138832971/125000000, 523596541/500000000, 1026171387/1000000000, 50832027/50000000, 505757547/500000000, 1008442061/1000000000, 1006454531/1000000000]
  let G := C (F.natDegree.descFactorial k : ℂ)⁻¹ * derivative^[k] F
  have hk' : k < F.natDegree := by omega
  have hdf : (F.natDegree.descFactorial k : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk'.le).ne'
  have htop : (derivative^[k] F).coeff (F.natDegree-k) = (F.natDegree.descFactorial k : ℂ) := by
    rw [coeff_iterate_derivative, Nat.sub_add_cancel hk'.le, hF.coeff_natDegree,
      nsmul_eq_mul, mul_one]
  have hd' : G.natDegree = F.natDegree-k := by
    dsimp only [G]
    rw [natDegree_C_mul (inv_ne_zero hdf)]
    apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_iterate_derivative F k)
    rwa [htop]
  have hG : G.Monic := by
    change G.leadingCoeff = 1
    rw [←coeff_natDegree,hd']
    simp only [G,coeff_C_mul,htop,inv_mul_cancel₀ hdf]
  have hcen : G.coeff (G.natDegree-1)=0 := by
    rw [hd']
    simp only [G,coeff_C_mul,coeff_iterate_derivative]
    rw [show F.natDegree-k-1+k = 13-1 by omega,hc,smul_zero,mul_zero]
  let L := G.roots.toList
  have hL : L.length=G.natDegree := by
    simp only [L,Multiset.length_toList,←(IsAlgClosed.splits G).natDegree_eq_card_roots]
  let ξ : Fin G.natDegree → ℂ := fun i => L.get (Fin.cast hL.symm i)
  have hξ : (List.ofFn ξ : Multiset ℂ)=G.roots := by
    have h : List.ofFn ξ = L := by
      apply List.ext_getElem
      · simp [hL]
      · intro i hi hj
        simp [ξ,List.get_eq_getElem]
    rw [h]
    exact Multiset.coe_toList _
  have hcenter : ∑ j, ξ j=0 := by
    have hh : G.roots.sum=0 := by
      rw [←nextCoeff_of_natDegree_pos (by omega)] at hcen
      rw [(IsAlgClosed.splits G).nextCoeff_eq_neg_sum_roots_of_monic hG] at hcen
      exact neg_eq_zero.mp hcen
    rw [←hξ] at hh
    simpa only [Multiset.sum_coe,List.sum_ofFn] using hh
  have hn : (Finset.univ : Finset (Fin G.natDegree)).Nonempty := ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖ξ j‖) hn
  have hM (j) := hi j (Finset.mem_univ _)
  let R := ‖ξ i‖
  have hR : 0 ≤ R := norm_nonneg _
  have hsam : 0 ≤ ((sample[k]?.getD 0:ℚ):ℝ) := by
    interval_cases k <;> norm_num [sample]
  have hgain : 0 < ((gain[k]?.getD 0:ℚ):ℝ) := by
    interval_cases k <;> norm_num [gain]
  let A := ((827/1000:ℝ)+(sample[k]?.getD 0:ℚ)*R)/((913/500:ℝ)*(gain[k]?.getD 0:ℚ))
  have hA : 0 < A := by dsimp only [A]; positivity
  have hbudget : (913/500:ℝ)*(gain[k]?.getD 0:ℚ)*A = (827/1000:ℝ)+(sample[k]?.getD 0:ℚ)*R := by
    dsimp only [A]
    field_simp
  have hU := he F hF hd hc w u hu hl k hk hkn ξ hξ R hR hM
  have hU' : (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
      ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖)) ≤ ENNReal.ofReal ((913/500:ℝ)*A) := by
    convert hU using 2
    dsimp only [A,R,sample,gain]
    field_simp
  have hlow := (hs G.natDegree ξ (by omega) hcenter i).trans hU'
  have hlow' := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (913/500:ℝ)*A)).mp hlow
  have hrA : R ≤ A := by change ‖ξ i‖ ≤ A; linarith
  exact ⟨ξ,hξ,i,A,hA,hrA,hM,hU',hbudget.le⟩
end
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bd0e247d53f7dc9f5b3c7e3d87b170bc55760773/reductions/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H4.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1.lean
-- Credit: bigdegenenergy
-- Source PR: https://github.com/lefttosolve2/open-math-agents/pull/324528
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
open Polynomial MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section

def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 13 → F.coeff (13-1) = 0 →
    ∀ w u : ℂ, ‖u‖ = 1 →
    limUnder atTop (fun R : ℝ => 2*(13:ℝ)*R - (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) '' Set.Icc (-(R^13)) (R^13)))).toReal) ≤ 827/1000 →
    ∀ k : ℕ, 2 ≤ k → k ≤ 8 →
    let G := C (F.natDegree.descFactorial k : ℂ)⁻¹ * derivative^[k] F
    (2:ℝ≥0∞)⁻¹ * (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      ((13-k:ℕ):ℝ≥0∞) -
        (({x : ℝ | (Complex.exp (-(((u.arg-(k:ℝ)*θ:ℝ):ℂ)*Complex.I)) *
          G.eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im = 0}.encard : ℝ≥0∞))) ≤ ENNReal.ofReal (827/1000:ℝ)

def H2 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 13 → F.coeff (13-1) = 0 →
    ∀ k : ℕ, 2 ≤ k → k ≤ 8 →
      let sample : Array ℚ := #[0, 0, 51867037741667/10000000000000, 197371478102009/100000000000000, 97929993639681/100000000000000, 11040613606417/20000000000000, 4172277416171/12500000000000, 10478634696773/50000000000000, 2669106557379/20000000000000]
      let gain : Array ℚ := #[0, 0, 138832971/125000000, 523596541/500000000, 1026171387/1000000000, 50832027/50000000, 505757547/500000000, 1008442061/1000000000, 1006454531/1000000000]
      let G := C (F.natDegree.descFactorial k : ℂ)⁻¹ * derivative^[k] F
      ∀ ψ : ℝ, (2:ℝ≥0∞)⁻¹ * (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      ((13-k:ℕ):ℝ≥0∞) -
        (({x : ℝ | (Complex.exp (-(((ψ-(k:ℝ)*θ:ℝ):ℂ)*Complex.I)) *
          G.eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im = 0}.encard : ℝ≥0∞))) ≤ ENNReal.ofReal (827/1000:ℝ) →
      ∀ (ξ : Fin G.natDegree → ℂ), (List.ofFn ξ : Multiset ℂ) = G.roots →
      ∀ R : ℝ, 0 ≤ R → (∀ i, ‖ξ i‖ ≤ R) →
      (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
        ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖)) ≤
      ENNReal.ofReal (((827/1000:ℝ)+(sample[k]?.getD 0:ℚ)*R)/(gain[k]?.getD 0:ℚ))

theorem main : H1 → H2 → DerivativeRadius.OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro hcomp hcont F hF hd hc w u hu hl k hk hkn
  dsimp only
  intro ξ hξ R hR hM
  exact hcont F hF hd hc k hk hkn u.arg (hcomp F hF hd hc w u hu hl k hk hkn) ξ hξ R hR hM
end
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bd0e247d53f7dc9f5b3c7e3d87b170bc55760773/reductions/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H4.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean
-- Credit: bigdegenenergy
-- Source PR: https://github.com/lefttosolve2/open-math-agents/pull/333965
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
open Polynomial MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section

def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 13 → F.coeff (13-1) = 0 →
    ∀ w u : ℂ, ‖u‖ = 1 →
    limUnder atTop (fun R : ℝ => 2*(13:ℝ)*R - (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) '' Set.Icc (-(R^13)) (R^13)))).toReal) ≤ 827/1000 →
    (2:ℝ≥0∞)⁻¹ * (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      (13:ℝ≥0∞) -
        (({z : ℂ | F.eval z ∈ Set.range (fun t : ℝ => w+u*(t:ℂ)) ∧
          (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞))) ≤ ENNReal.ofReal (827/1000:ℝ)

def H2 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 13 → F.coeff (13-1) = 0 →
    ∀ w u : ℂ, ‖u‖=1 →
    ∀ k : ℕ, 2 ≤ k → k ≤ 8 →
    let G := C (F.natDegree.descFactorial k : ℂ)⁻¹ * derivative^[k] F
    (2:ℝ≥0∞)⁻¹ * (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      ((13-k:ℕ):ℝ≥0∞) -
        (({x : ℝ | (Complex.exp (-(((u.arg-(k:ℝ)*θ:ℝ):ℂ)*Complex.I)) *
          G.eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im = 0}.encard : ℝ≥0∞))) ≤ (2:ℝ≥0∞)⁻¹ * (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      (13:ℝ≥0∞) -
        (({z : ℂ | F.eval z ∈ Set.range (fun t : ℝ => w+u*(t:ℂ)) ∧
          (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞)))

theorem main : H1 → H2 → DerivativeRadius.OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro hcrofton hrolle F hF hd hc w u hu hl k hk hkn
  exact (hrolle F hF hd hc w u hu k hk hkn).trans (hcrofton F hF hd hc w u hu hl)
end
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bd0e247d53f7dc9f5b3c7e3d87b170bc55760773/proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H4.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.lean
-- Credit: bigdegenenergy
-- Source PR: https://github.com/lefttosolve2/open-math-agents/pull/388627
namespace CroftonDeficit

-- ===== EHP.Definitions =====
/-!
# The geometric statement of the EHP conjecture
Length is one-dimensional Hausdorff measure in the ordinary Euclidean
metric on `ℂ`. It is kept in `ℝ≥0∞`, so infinite length is never silently
converted to zero. The finiteness obligation is recorded explicitly.
-/
section
noncomputable section
open Polynomial
open scoped MeasureTheory ENNReal
namespace EHP
/-- The polynomial lemniscate, as a set without traversal multiplicities. -/
def lemniscate (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ = 1}
/-- Geometric length, including the possibility of infinity. -/
def length (p : ℂ[X]) : ℝ≥0∞ := μH[1] (lemniscate p)
/-- The model of degree `n` appearing in the manuscript. -/
def model (n : ℕ) : ℂ[X] := X ^ n - 1
/-- The proposed equality family, with its unit constant written explicitly. -/
def extremalPolynomial (n : ℕ) (z₀ v : ℂ) : ℂ[X] := (X - C z₀) ^ n - C v
/-- Exact algebraic description of the equality family. -/
def IsExtremalForm (n : ℕ) (p : ℂ[X]) : Prop :=
  ∃ z₀ v : ℂ, ‖v‖ = 1 ∧ p = extremalPolynomial n z₀ v
/-- Finite length must be proved separately; it is not an implicit convention. -/
def LengthFiniteness : Prop :=
  ∀ p : ℂ[X], 1 ≤ p.natDegree → length p  <  ⊤
/-- This definition records the open main inequality; it is not a proof. -/
def MainInequality : Prop :=
  ∀ (n : ℕ) (p : ℂ[X]), 1 ≤ n → p.Monic → p.natDegree = n →
    length p ≤ length (model n)
/-- This definition records the open equality classification. -/
def EqualityClassification : Prop :=
  ∀ (n : ℕ) (p : ℂ[X]), 1 ≤ n → p.Monic → p.natDegree = n →
    (length p = length (model n) ↔ IsExtremalForm n p)
@[simp] theorem mem_lemniscate (p : ℂ[X]) (z : ℂ) :
    z ∈ lemniscate p ↔ ‖p.eval z‖ = 1 := Iff.rfl
@[simp] theorem model_eval (n : ℕ) (z : ℂ) :
    (model n).eval z = z ^ n - 1 := by simp [model]
@[simp] theorem extremalPolynomial_eval (n : ℕ) (z₀ v z : ℂ) :
    (extremalPolynomial n z₀ v).eval z = (z - z₀) ^ n - v := by
  simp [extremalPolynomial]
/-- The unit-modulus formulation is exactly the exponential formulation
in the paper; it does not enlarge the proposed equality family. -/
theorem isExtremalForm_iff_exp (n : ℕ) (p : ℂ[X]) :
    IsExtremalForm n p ↔
      ∃ (z₀ : ℂ) (θ : ℝ), p = (X - C z₀) ^ n - C (Complex.exp (θ * Complex.I)) := by
  constructor
  · rintro ⟨z₀, v, hv, hp⟩
    obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff v).mp hv
    exact ⟨z₀, θ, by simpa [extremalPolynomial, hθ] using hp⟩
  · rintro ⟨z₀, θ, hp⟩
    exact ⟨z₀, Complex.exp (θ * Complex.I), Complex.norm_exp_ofReal_mul_I θ, hp⟩
end EHP
end
end
-- ===== EHP.RealSlices =====
section
noncomputable section
open Polynomial
open MeasureTheory
namespace EHP
/-- Taking imaginary parts coefficient by coefficient is real linear,
not a ring homomorphism. -/
def imaginaryPart (p : ℂ[X]) : ℝ[X] :=
  Polynomial.ofFinsupp ⟨p.toFinsupp.coeff.mapRange Complex.im (by simp)⟩
@[simp] theorem imaginaryPart_coeff (p : ℂ[X]) (j : ℕ) :
    (imaginaryPart p).coeff j = (p.coeff j).im := rfl
theorem imaginaryPart_natDegree_le (p : ℂ[X]) :
    (imaginaryPart p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp [coeff_eq_zero_of_natDegree_lt hj]
theorem imaginaryPart_eval (p : ℂ[X]) (x : ℝ) :
    (imaginaryPart p).eval x = (p.eval (x : ℂ)).im := by
  rw [eval_eq_sum_range' ((imaginaryPart_natDegree_le p).trans_lt (Nat.lt_succ_self _)),
    eval_eq_sum_range]
  simp only [imaginaryPart_coeff, Complex.im_sum, ← Complex.ofReal_pow,
    Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]
/-- Restriction to the source line `u * (ℝ + i h)`. Taking its
imaginary part detects the inverse image of the target real axis. -/
def realSlice (p : ℂ[X]) (u : ℂ) (h : ℝ) : ℝ[X] :=
  imaginaryPart (p.comp (C u * X + C (u * (h : ℂ) * Complex.I)))
theorem realSlice_eval (p : ℂ[X]) (u : ℂ) (h x : ℝ) :
    (realSlice p u h).eval x = (p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))).im := by
  rw [realSlice, imaginaryPart_eval, eval_comp]
  congr 2
  simp only [eval_add, eval_mul, eval_C, eval_X]
  ring
theorem realSlice_natDegree_le (p : ℂ[X]) (u : ℂ) (h : ℝ) :
    (realSlice p u h).natDegree ≤ p.natDegree := by
  refine (imaginaryPart_natDegree_le _).trans (natDegree_comp_le.trans ?_)
  have hl : (C u * X + C (u * (h : ℂ) * Complex.I)).natDegree ≤ 1 :=
    natDegree_linear_le
  simpa using Nat.mul_le_mul_left p.natDegree hl
theorem realSlice_top_coeff (p : ℂ[X]) (hp : p.Monic) {u : ℂ}
    (hu : u ≠ 0) (h : ℝ) :
    (realSlice p u h).coeff p.natDegree = (u ^ p.natDegree).im := by
  rw [realSlice, imaginaryPart_coeff]
  have hl := natDegree_linear (b := u * (h : ℂ) * Complex.I) hu
  have hc := p.coeff_comp_degree_mul_degree (q := C u * X + C (u * (h : ℂ) * Complex.I))
    (by rw [hl]; decide)
  rw [hl, mul_one, hp.leadingCoeff, leadingCoeff_linear hu, one_mul] at hc
  exact congrArg Complex.im hc
theorem realSlice_ne_zero (p : ℂ[X]) (hp : p.Monic) {u : ℂ}
    (hu : u ≠ 0) (h : ℝ) (hd : (u ^ p.natDegree).im ≠ 0) :
    realSlice p u h ≠ 0 := by
  intro hz
  have := realSlice_top_coeff p hp hu h
  simp [hz] at this
  exact hd this.symm
/-- Distinct intersection parameters, with tangencies counted only once. -/
def sliceIntersectionParameters (p : ℂ[X]) (u : ℂ) (h : ℝ) : Set ℝ :=
  {x | (p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}
theorem sliceIntersectionParameters_eq_roots (p : ℂ[X]) (u : ℂ) (h : ℝ)
    (hs : realSlice p u h ≠ 0) :
    sliceIntersectionParameters p u h = ((realSlice p u h).roots.toFinset : Set ℝ) := by
  ext x
  simp [sliceIntersectionParameters, Multiset.mem_toFinset, Polynomial.mem_roots hs,
    Polynomial.IsRoot, realSlice_eval]
theorem sliceIntersection_count_le (p : ℂ[X]) (u : ℂ) (h : ℝ) :
    (realSlice p u h).roots.toFinset.card ≤ p.natDegree := by
  exact (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (realSlice_natDegree_le p u h))
/-- This statement counts the actual zero set, and therefore explicitly
excludes the identically zero slice. -/
theorem sliceIntersectionParameters_finite_and_ncard (p : ℂ[X]) (u : ℂ) (h : ℝ)
    (hs : realSlice p u h ≠ 0) :
    (sliceIntersectionParameters p u h).Finite ∧
      (sliceIntersectionParameters p u h).ncard ≤ p.natDegree := by
  rw [sliceIntersectionParameters_eq_roots p u h hs]
  exact ⟨Finset.finite_toSet _, by
    rw [Set.ncard_coe_finset]
    exact sliceIntersection_count_le p u h⟩
theorem realSlice_ncard_le_of_direction (p : ℂ[X]) (hp : p.Monic) {u : ℂ}
    (hu : u ≠ 0) (hd : (u ^ p.natDegree).im ≠ 0) (h : ℝ) :
    (sliceIntersectionParameters p u h).Finite ∧
      (sliceIntersectionParameters p u h).ncard ≤ p.natDegree :=
  sliceIntersectionParameters_finite_and_ncard p u h (realSlice_ne_zero p hp hu h hd)
theorem countable_zero_slice_directions (n : ℕ) (hn : 0  <  n) :
    {θ : ℝ | Real.sin ((n : ℝ) * θ) = 0}.Countable := by
  have hnz : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  apply (Set.countable_range (fun k : ℤ => (k : ℝ) * Real.pi / (n : ℝ))).mono
  intro θ hθ
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hθ
  exact ⟨k, (div_eq_iff hnz).mpr (by simpa [mul_comm] using hk)⟩
/-- The exceptional directions are countable. Outside them every offset has
a nonzero slice and at most `natDegree p` distinct intersection parameters. -/
theorem ae_realSlice_intersection_bound (p : ℂ[X]) (hp : p.Monic)
    (hn : 0  <  p.natDegree) :
    ∀ᵐ θ : ℝ ∂(volume : Measure ℝ), ∀ h : ℝ,
      (sliceIntersectionParameters p (Complex.exp ((θ : ℂ) * Complex.I)) h).Finite ∧
      (sliceIntersectionParameters p (Complex.exp ((θ : ℂ) * Complex.I)) h).ncard ≤ 
        p.natDegree := by
  have hae : ∀ᵐ θ : ℝ ∂(volume : Measure ℝ), Real.sin ((p.natDegree : ℝ) * θ) ≠ 0 := by
    rw [ae_iff]
    simpa using (countable_zero_slice_directions p.natDegree hn).measure_zero volume
  filter_upwards [hae] with θ hθ
  have he : (Complex.exp ((θ : ℂ) * Complex.I) ^ p.natDegree).im =
      Real.sin ((p.natDegree : ℝ) * θ) := by
    rw [← Complex.exp_nat_mul]
    simpa [Complex.ofReal_mul, mul_assoc] using
      Complex.exp_ofReal_mul_I_im ((p.natDegree : ℝ) * θ)
  exact fun h => realSlice_ncard_le_of_direction p hp (Complex.exp_ne_zero _)
    (by rwa [he]) h
end EHP
end
end
-- ===== EHP.CriticalValues =====
section
noncomputable section
open Polynomial
namespace EHP
def IsCriticalPoint (p : ℂ[X]) (ζ : ℂ) : Prop := p.derivative.eval ζ = 0
def criticalValues (p : ℂ[X]) : Set ℂ := p.eval '' {ζ | IsCriticalPoint p ζ}
/-- Multiplicities are not discarded in the proof: the derivative roots,
together with one copy of every distinct root, recover the entire root multiset. -/
theorem roots_derivative_add_dedup (p : ℂ[X]) (hp : p ≠ 0) (hn : 0  <  p.natDegree)
    (hcrit : ∀ ζ : ℂ, p.derivative.IsRoot ζ → p.IsRoot ζ) :
    p.derivative.roots + p.roots.dedup = p.roots := by
  classical
  have hp' : p.derivative ≠ 0 := derivative_ne_zero.mpr hn.ne'
  apply Multiset.ext.mpr
  intro ζ
  by_cases hζ : ζ ∈ p.roots
  · have hr : p.IsRoot ζ := (mem_roots hp).mp hζ
    rw [Multiset.count_add, count_roots, Multiset.count_dedup,
      if_pos hζ, count_roots, derivative_rootMultiplicity_of_root hr]
    have hm : 0  <  p.rootMultiplicity ζ := by
      rw [← count_roots]
      exact Multiset.count_pos.mpr hζ
    omega
  · have hζ' : ζ ∉ p.derivative.roots := by
      intro h
      exact hζ ((mem_roots hp).mpr (hcrit ζ ((mem_roots hp').mp h)))
    simp [hζ, hζ']
/-- If every critical point of a nonconstant monic polynomial is a zero,
then that polynomial is a power of a monic linear polynomial. -/
theorem eq_pow_of_critical_points_are_roots (p : ℂ[X]) (hp : p.Monic)
    (hn : 0  <  p.natDegree)
    (hcrit : ∀ ζ : ℂ, p.derivative.IsRoot ζ → p.IsRoot ζ) :
    ∃ z₀ : ℂ, p = (X - C z₀) ^ p.natDegree := by
  classical
  have hsum := roots_derivative_add_dedup p hp.ne_zero hn hcrit
  have hcard := congrArg Multiset.card hsum
  rw [Multiset.card_add,
    ← (IsAlgClosed.splits p.derivative).natDegree_eq_card_roots,
    ← (IsAlgClosed.splits p).natDegree_eq_card_roots,
    natDegree_derivative] at hcard
  have hone : p.roots.dedup.card = 1 := by omega
  obtain ⟨z₀, hz₀⟩ := Multiset.card_eq_one.mp hone
  have hroots : p.roots = Multiset.replicate p.roots.card z₀ := by
    apply Multiset.eq_replicate_card.mpr
    intro z hz
    have hd : z ∈ p.roots.dedup := Multiset.mem_dedup.mpr hz
    rw [hz₀] at hd
    exact Multiset.mem_singleton.mp hd
  refine ⟨z₀, ?_⟩
  calc
    p = (p.roots.map fun z => X - C z).prod :=
      (IsAlgClosed.splits p).eq_prod_roots_of_monic hp
    _ = (X - C z₀) ^ p.roots.card := by rw [hroots]; simp
    _ = (X - C z₀) ^ p.natDegree := by
      rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots]
/-- Algebraic classification of polynomials with one finite critical value.
For degree one the hypothesis is vacuous, and the conclusion still holds. -/
theorem single_critical_value (p : ℂ[X]) (hp : p.Monic) (hn : 0  <  p.natDegree)
    (v : ℂ) (hv : ∀ ζ : ℂ, IsCriticalPoint p ζ → p.eval ζ = v) :
    ∃ z₀ : ℂ, p = (X - C z₀) ^ p.natDegree + C v := by
  have hq : (p - C v).Monic := by
    exact hp.sub_of_left ((degree_C_le).trans_lt (natDegree_pos_iff_degree_pos.mp hn))
  have hnq : 0  <  (p - C v).natDegree := by simpa using hn
  have hc : ∀ ζ : ℂ, (p - C v).derivative.IsRoot ζ → (p - C v).IsRoot ζ := by
    intro ζ hζ
    have hpc : IsCriticalPoint p ζ := by simpa [IsCriticalPoint, IsRoot.def] using hζ
    simp [IsRoot.def, hv ζ hpc]
  obtain ⟨z₀, hz₀⟩ := eq_pow_of_critical_points_are_roots (p - C v) hq hnq hc
  refine ⟨z₀, ?_⟩
  simpa using (sub_eq_iff_eq_add.mp hz₀)
end EHP
end
end
-- ===== EHP.RegularFibers =====
section
noncomputable section
open Polynomial
namespace EHP
theorem criticalValues_finite (p : ℂ[X]) (hn : 0  <  p.natDegree) :
    (criticalValues p).Finite := by
  apply Set.Finite.image
  simpa [IsCriticalPoint, IsRoot] using
    finite_setOfPred_isRoot (derivative_ne_zero.mpr hn.ne' : p.derivative ≠ 0)
theorem fiber_polynomial_ne_zero (p : ℂ[X]) (hn : 0  <  p.natDegree) (w : ℂ) :
    p - C w ≠ 0 := by
  apply ne_zero_of_natDegree_gt (n := 0)
  simpa only [natDegree_sub_C] using hn
theorem regular_fiber_nodup (p : ℂ[X]) (hn : 0  <  p.natDegree) (w : ℂ)
    (hw : w ∉ criticalValues p) : (p - C w).roots.Nodup := by
  classical
  apply Multiset.nodup_iff_count_le_one.mpr
  intro z
  rw [count_roots]
  by_contra h
  have hmult : 1  <  (p - C w).rootMultiplicity z := by omega
  obtain ⟨hz, hdz⟩ := (one_lt_rootMultiplicity_iff_isRoot (fiber_polynomial_ne_zero p hn w)).mp hmult
  apply hw
  refine ⟨z, ?_, ?_⟩
  · simpa [IsCriticalPoint, IsRoot] using hdz
  · simpa [IsRoot, sub_eq_zero] using hz
theorem fiber_finite (p : ℂ[X]) (hn : 0  <  p.natDegree) (w : ℂ) :
    Set.Finite {z : ℂ | p.eval z = w} := by
  simpa [IsRoot, sub_eq_zero] using finite_setOfPred_isRoot (fiber_polynomial_ne_zero p hn w)
/-- A regular value has exactly n distinct preimages. -/
theorem regular_fiber_ncard (p : ℂ[X]) (hn : 0  <  p.natDegree) (w : ℂ)
    (hw : w ∉ criticalValues p) : {z : ℂ | p.eval z = w}.ncard = p.natDegree := by
  classical
  have hset : {z : ℂ | p.eval z = w} = ↑(p - C w).roots.toFinset := by
    ext z
    simp [mem_roots (fiber_polynomial_ne_zero p hn w), IsRoot, sub_eq_zero]
  rw [hset, Set.ncard_coe_finset,
    Multiset.toFinset_card_of_nodup (regular_fiber_nodup p hn w hw),
    ← (IsAlgClosed.splits (p - C w)).natDegree_eq_card_roots, natDegree_sub_C]
end EHP
end
end
-- ===== EHP.Symmetries =====
section
noncomputable section
open Polynomial
open scoped MeasureTheory
namespace EHP
theorem lemniscate_comp_affine (p : ℂ[X]) (u a : ℂ) :
    lemniscate (p.comp (C u * X + C a)) =
      (fun z : ℂ => u * z + a) ⁻¹' lemniscate p := by
  ext z
  simp [lemniscate, Polynomial.eval_comp]
/-- Rotations and translations of the source preserve geometric length. -/
theorem length_comp_affine (p : ℂ[X]) {u : ℂ} (hu : ‖u‖ = 1) (a : ℂ) :
    length (p.comp (C u * X + C a)) = length p := by
  have hu₀ : u ≠ 0 := by
    intro h
    simp [h] at hu
  have hi : Isometry (fun z : ℂ => u * z + a) := by
    apply isometry_iff_dist_eq.mpr
    intro z w
    simp only [dist_eq_norm]
    calc
      ‖u * z + a - (u * w + a)‖ = ‖u * (z - w)‖ := by congr 1; ring
      _ = ‖z - w‖ := by rw [norm_mul, hu, one_mul]
  have hs : Function.Surjective (fun z : ℂ => u * z + a) := by
    intro w
    refine ⟨(w - a) / u, ?_⟩
    field_simp
    ring
  unfold length
  rw [lemniscate_comp_affine, hi.hausdorffMeasure_preimage (Or.inr hs)]
  simp [hs.range_eq]
theorem length_comp_translate (p : ℂ[X]) (a : ℂ) :
    length (p.comp (X + C a)) = length p := by
  simpa using length_comp_affine p (u := 1) (by simp) a
theorem lemniscate_mul_unit (p : ℂ[X]) {v : ℂ} (hv : ‖v‖ = 1) :
    lemniscate (C v * p) = lemniscate p := by
  ext z
  simp [lemniscate, hv]
/-- A rotation of the target does not change the lemniscate as a set. -/
theorem length_mul_unit (p : ℂ[X]) {v : ℂ} (hv : ‖v‖ = 1) :
    length (C v * p) = length p := by
  unfold length
  rw [lemniscate_mul_unit p hv]
/-- Every monic linear polynomial has the model length. -/
theorem length_eq_model_of_natDegree_one (p : ℂ[X]) (hp : p.Monic)
    (hn : p.natDegree = 1) : length p = length (model 1) := by
  have hpoly : (model 1).comp (X + C (p.coeff 0 + 1)) = p := by
    rw [hp.eq_X_add_C hn]
    simp [model]
    ring
  rw [← hpoly]
  exact length_comp_translate (model 1) (p.coeff 0 + 1)
/-- The equality classification has no exceptional linear case. -/
theorem isExtremalForm_of_natDegree_one (p : ℂ[X]) (hp : p.Monic)
    (hn : p.natDegree = 1) : IsExtremalForm 1 p := by
  refine ⟨-(p.coeff 0 + 1), 1, by simp, ?_⟩
  rw [hp.eq_X_add_C hn]
  simp [extremalPolynomial]
  ring
/-- Each member of the proposed equality family has exactly the model length.
This is the sufficiency direction, and uses no maximality assertion. -/
theorem length_extremalPolynomial (n : ℕ) (hn : 0  <  n) (z₀ v : ℂ)
    (hv : ‖v‖ = 1) :
    length (extremalPolynomial n z₀ v) = length (model n) := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq v hn
  have hun : ‖u‖ ^ n = 1 := by
    rw [← norm_pow, hu, hv]
  have hu₁ : ‖u‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg u) hn.ne').mp hun
  have hpoly : (extremalPolynomial n z₀ v).comp (C u * X + C z₀) =
      C v * model n := by
    simp only [extremalPolynomial, sub_comp, pow_comp, X_comp, C_comp,
      add_sub_cancel_right, mul_pow, ← map_pow, hu, model]
    ring
  calc
    length (extremalPolynomial n z₀ v) =
        length ((extremalPolynomial n z₀ v).comp (C u * X + C z₀)) :=
      (length_comp_affine _ hu₁ _).symm
    _ = length (C v * model n) := by rw [hpoly]
    _ = length (model n) := length_mul_unit _ hv
theorem length_eq_model_of_isExtremalForm {n : ℕ} (hn : 0  <  n) {p : ℂ[X]}
    (hp : IsExtremalForm n p) : length p = length (model n) := by
  rcases hp with ⟨z₀, v, hv, rfl⟩
  exact length_extremalPolynomial n hn z₀ v hv
theorem degree_one_comparison (p : ℂ[X]) (hp : p.Monic) (hn : p.natDegree = 1) :
    length p ≤ length (model 1) ∧
      (length p = length (model 1) ↔ IsExtremalForm 1 p) := by
  have h := length_eq_model_of_natDegree_one p hp hn
  exact ⟨h.le, ⟨fun _ => isExtremalForm_of_natDegree_one p hp hn, fun _ => h⟩⟩
end EHP
end
end
-- ===== EHP.BasicGeometry =====
section
noncomputable section
open Polynomial MeasureTheory
open scoped ENNReal
namespace EHP
def sublevel (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖  <  1}
theorem frontier_sublevel_eq_lemniscate (p : ℂ[X]) (hn : 0  <  p.natDegree) :
    frontier (sublevel p) = lemniscate p := by
  have he : sublevel p = p.eval ⁻¹' Metric.ball (0 : ℂ) 1 := by
    ext z
    simp [sublevel]
  have hopen := (p.isOpenQuotientMap_eval hn.ne').isOpenMap
  rw [he, ← hopen.preimage_frontier_eq_frontier_preimage p.continuous
    (Metric.ball 0 1), frontier_ball (0 : ℂ) one_ne_zero]
  ext z
  simp [lemniscate]
theorem lemniscate_eq_preimage_sphere (p : ℂ[X]) :
    lemniscate p = p.eval ⁻¹' Metric.sphere (0 : ℂ) 1 := by
  ext z
  simp [lemniscate]
theorem isClosed_lemniscate (p : ℂ[X]) : IsClosed (lemniscate p) := by
  rw [lemniscate_eq_preimage_sphere]
  exact Metric.isClosed_sphere.preimage p.continuous
theorem isCompact_lemniscate (p : ℂ[X]) (hn : 0  <  p.natDegree) :
    IsCompact (lemniscate p) := by
  rw [lemniscate_eq_preimage_sphere]
  exact (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn)).isCompact_preimage
    (isCompact_sphere 0 1)
/-- A direct Hausdorff measure upper bound on the unit circle. This proof
uses the Lipschitz circle parameterization, and does not assume an arclength identity. -/
theorem hausdorffMeasure_unitCircle_le :
    μH[1] (Metric.sphere (0 : ℂ) 1) ≤ ENNReal.ofReal (2 * Real.pi) := by
  have h := (lipschitzWith_circleMap (0 : ℂ) 1).hausdorffMeasure_image_le
    (d := 1) (by positivity) (Set.Ioc (-Real.pi) Real.pi)
  have hf : circleMap (0 : ℂ) 1 = fun θ : ℝ => Complex.exp (θ * Complex.I) := by
    funext θ
    simp [circleMap]
  rw [hf, Complex.image_exp_Ioc_eq_sphere] at h
  simpa [hausdorffMeasure_real, Real.volume_Ioc, sub_neg_eq_add, two_mul] using h
theorem length_X_lt_top : length (X : ℂ[X])  <  ⊤ := by
  have hset : lemniscate (X : ℂ[X]) = Metric.sphere 0 1 := by
    ext z
    simp [lemniscate]
  unfold length
  rw [hset]
  exact lt_of_le_of_lt hausdorffMeasure_unitCircle_le ENNReal.ofReal_lt_top
theorem length_model_one_lt_top : length (model 1)  <  ⊤ := by
  have h : length (model 1) = length (X : ℂ[X]) := by
    simpa [model, sub_eq_add_neg] using length_comp_translate (X : ℂ[X]) (-1)
  rw [h]
  exact length_X_lt_top
theorem length_lt_top_of_natDegree_one (p : ℂ[X]) (hp : p.Monic)
    (hn : p.natDegree = 1) : length p  <  ⊤ := by
  rw [length_eq_model_of_natDegree_one p hp hn]
  exact length_model_one_lt_top
end EHP
end
end
-- ===== EHP.RegularLength =====
section
noncomputable section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology
namespace EHP
/-- A local inverse with nonzero derivative carries a finite-length target
set to a finite-length source set near the base point. -/
theorem finiteAtFilter_preimage_of_nonzero_derivative
    (f : ℂ → ℂ) (a d : ℂ) (hf : HasStrictDerivAt f d a) (hd : d ≠ 0)
    (S : Set ℂ) (hS : μH[1] S  <  ⊤) :
    (μH[1] : Measure ℂ).FiniteAtFilter (𝓝[f ⁻¹' S] a) := by
  let g := hf.localInverse f d a hd
  have hg : HasStrictDerivAt g d⁻¹ (f a) := hf.to_localInverse hd
  obtain ⟨K, V, hV, hLip⟩ := hg.hasStrictFDerivAt.exists_lipschitzOnWith
  refine ⟨g '' (V ∩ S), ?_, ?_⟩
  · rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [hf.eventually_left_inverse hd, hf.hasDerivAt.continuousAt.preimage_mem_nhds hV]
      with z hz hzV
    intro hzS
    exact ⟨f z, ⟨hzV, hzS⟩, hz⟩
  · have hmeasure := (hLip.mono (show V ∩ S ⊆ V from Set.inter_subset_left)).hausdorffMeasure_image_le
      (d := 1) (by norm_num)
    apply hmeasure.trans_lt
    rw [ENNReal.rpow_one]
    exact ENNReal.mul_lt_top (by simp) ((measure_mono Set.inter_subset_right).trans_lt hS)
/-- The Hausdorff length is finite when the unit circle contains no critical
value. The singular critical-level case is a separate proof obligation. -/
theorem length_lt_top_of_regular_level (p : ℂ[X]) (hn : 0  <  p.natDegree)
    (hregular : ∀ z ∈ lemniscate p, p.derivative.eval z ≠ 0) :
    length p  <  ⊤ := by
  apply (isCompact_lemniscate p hn).measure_lt_top_of_nhdsWithin
  intro z hz
  have h := finiteAtFilter_preimage_of_nonzero_derivative p.eval z (p.derivative.eval z)
    (p.hasStrictDerivAt z) (hregular z hz) (Metric.sphere 0 1)
    (hausdorffMeasure_unitCircle_le.trans_lt ENNReal.ofReal_lt_top)
  rwa [← lemniscate_eq_preimage_sphere] at h
end EHP
end
end
-- ===== EHP.RegularCovering =====
section
noncomputable section
open Polynomial Topology Filter
open scoped Topology
namespace EHP
/-- A polynomial is a local homeomorphism above every regular value. -/
theorem polynomial_isLocalHomeomorphOn_regular (p : ℂ[X]) :
    IsLocalHomeomorphOn p.eval (p.eval ⁻¹' (criticalValues p)ᶜ) := by
  intro z hz
  have hd : p.derivative.eval z ≠ 0 := by
    intro hzero
    exact hz ⟨z, hzero, rfl⟩
  let hf := (p.hasStrictDerivAt z).hasStrictFDerivAt_equiv hd
  exact ⟨hf.toOpenPartialHomeomorph p.eval, hf.mem_toOpenPartialHomeomorph_source, rfl⟩
/-- The full inverse image, with every sheet included, is a finite covering
away from the critical values. -/
theorem polynomial_isCoveringMapOn_regular (p : ℂ[X]) (hn : 0  <  p.natDegree) :
    IsCoveringMapOn p.eval (criticalValues p)ᶜ := by
  have hclosed := (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn)).isClosedMap
  apply hclosed.isCoveringMapOn_of_isLocalHomeomorphOn
  · intro w hw
    change Set.Finite {z : ℂ | p.eval z = w}
    exact fiber_finite p hn w
  · exact polynomial_isLocalHomeomorphOn_regular p
/-- The derivative of any inverse chart is the reciprocal of the
polynomial derivative at its preimage. -/
theorem inverse_chart_hasStrictDerivAt (p : ℂ[X]) (e : OpenPartialHomeomorph ℂ ℂ)
    (he : (e : ℂ → ℂ) = p.eval) (w : ℂ) (hw : w ∈ e.target)
    (hregular : w ∉ criticalValues p) :
    HasStrictDerivAt e.symm (p.derivative.eval (e.symm w))⁻¹ w := by
  have hd : p.derivative.eval (e.symm w) ≠ 0 := by
    intro hzero
    apply hregular
    refine ⟨e.symm w, hzero, ?_⟩
    calc
      p.eval (e.symm w) = e (e.symm w) := congrFun he.symm _
      _ = w := e.right_inv hw
  apply e.hasStrictDerivAt_symm hw hd
  simpa only [he] using p.hasStrictDerivAt (e.symm w)
end EHP
end
end
-- ===== EHP.LocalPower =====
section
noncomputable section
open Polynomial
namespace EHP
/-- A polynomial has the local normal form of a power map at every point.
The coordinate has nonzero derivative, even at a multiple critical point.
The power identity is global; the chosen coordinate is differentiable locally. -/
theorem exists_local_power_coordinate (p : ℂ[X]) (hn : 0  <  p.natDegree) (ζ : ℂ) :
    ∃ (m : ℕ) (φ : ℂ → ℂ) (b : ℂ),
      0  <  m ∧ b ≠ 0 ∧ φ ζ = 0 ∧ HasStrictDerivAt φ b ζ ∧
      ∀ z, p.eval z = φ z ^ m + p.eval ζ := by
  classical
  let q : ℂ[X] := p - C (p.eval ζ)
  have hq : q ≠ 0 := by
    intro hq
    have hp : p = C (p.eval ζ) := sub_eq_zero.mp hq
    have hdeg := congrArg Polynomial.natDegree hp
    rw [natDegree_C] at hdeg
    omega
  let m : ℕ := q.rootMultiplicity ζ
  have hm : 0  <  m := (rootMultiplicity_pos hq).mpr (by simp [IsRoot, q])
  obtain ⟨g, hg, hgn⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq ζ
  have hgv : g.eval ζ ≠ 0 := by
    intro hz
    exact hgn (dvd_iff_isRoot.mpr hz)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (g.eval ζ) hm
  have hbne : b ≠ 0 := by
    intro h
    simp [h, hm.ne'] at hb
    exact hgv hb.symm
  let φ : ℂ → ℂ := fun z => (z - ζ) * b * ((g.eval z / g.eval ζ) ^ ((m : ℂ)⁻¹))
  have hroot := ((g.hasStrictDerivAt ζ).div_const (g.eval ζ)).cpow_const
    (c := (m : ℂ)⁻¹) (by simp [hgv, Complex.slitPlane])
  have hlinear : HasStrictDerivAt (fun z : ℂ => z - ζ) 1 ζ := by
    simpa using! (hasStrictDerivAt_id ζ).sub (hasStrictDerivAt_const ζ ζ)
  have hd : HasStrictDerivAt φ b ζ := by
    convert (hlinear.mul_const b).mul hroot using 1 <;> first | rfl | simp [hgv]
  refine ⟨m, φ, b, hm, hbne, by simp [φ], hd, ?_⟩
  intro z
  have he := congrArg (fun r : ℂ[X] => r.eval z) hg
  simp only [q, eval_sub, eval_C, eval_mul, eval_pow, eval_X] at he
  have hp : φ z ^ m = (z - ζ) ^ m * g.eval z := by
    dsimp [φ]
    rw [mul_pow, mul_pow, Complex.cpow_nat_inv_pow _ hm.ne', hb]
    field_simp [hgv]
  rw [hp]
  exact sub_eq_iff_eq_add.mp he
end EHP
end
end
-- ===== EHP.PowerCurves =====
section
noncomputable section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology
namespace EHP
/-- Local differentiability gives a finite-length image of a compact,
finite-length set. No arc-integral identity is used here. -/
theorem hausdorffMeasure_image_lt_top_of_strictDerivAt
    (f : ℂ → ℂ) (S : Set ℂ) (hcompact : IsCompact S)
    (hfinite : μH[1] S  <  ⊤)
    (hf : ∀ z ∈ S, ∃ d, HasStrictDerivAt f d z) :
    μH[1] (f '' S)  <  ⊤ := by
  have hlocal : LocallyLipschitzOn S f := by
    intro z hz
    obtain ⟨d, hd⟩ := hf z hz
    obtain ⟨K, V, hV, hLip⟩ := hd.hasStrictFDerivAt.exists_lipschitzOnWith
    exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, hLip⟩
  obtain ⟨K, hK⟩ := hlocal.exists_lipschitzOnWith_of_compact hcompact
  apply (hK.hausdorffMeasure_image_le (d := 1) (by norm_num)).trans_lt
  rw [ENNReal.rpow_one]
  exact ENNReal.mul_lt_top (by simp) hfinite
theorem complex_sqrt_of_nonneg (s : ℝ) (hs : 0 ≤ s) :
    (s : ℂ) ^ (2⁻¹ : ℂ) = (Real.sqrt s : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hs]
  norm_num
/-- The two radial directions solving the unit-circle equation after taking
the modulus. Only the values on the real interval [0,1] are used. -/
def radialBase (m : ℕ) (σ z : ℂ) : ℂ :=
  -(z ^ m) / 2 + σ * (1 - z ^ (2 * m) / 4) ^ (2⁻¹ : ℂ)
def radialArm (m : ℕ) (σ z : ℂ) : ℂ :=
  z * radialBase m σ z ^ ((m : ℂ)⁻¹)
theorem radialBase_real (m : ℕ) (σ : ℂ) (r : ℝ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    radialBase m σ r = -(r : ℂ) ^ m / 2 +
      σ * (Real.sqrt (1 - r ^ (2 * m) / 4) : ℂ) := by
  have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hs : 0 ≤ 1 - r ^ (2 * m) / 4 := by linarith
  unfold radialBase
  rw [show (1 - (r : ℂ) ^ (2 * m) / 4) =
    ((1 - r ^ (2 * m) / 4 : ℝ) : ℂ) by push_cast; rfl,
    complex_sqrt_of_nonneg _ hs]
theorem radialBase_mem_slitPlane (m : ℕ) (σ : ℂ)
    (hσ : σ = Complex.I ∨ σ = -Complex.I) (r : ℝ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    radialBase m σ r ∈ Complex.slitPlane := by
  have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hs : 0  <  Real.sqrt (1 - r ^ (2 * m) / 4) :=
    Real.sqrt_pos.mpr (by linarith)
  rw [radialBase_real m σ r hr, Complex.mem_slitPlane_iff]
  right
  rcases hσ with rfl | rfl <;> simpa [← Complex.ofReal_pow] using hs.ne'
theorem radialArm_hasStrictDerivAt (m : ℕ) (σ : ℂ)
    (hσ : σ = Complex.I ∨ σ = -Complex.I) (r : ℝ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ d, HasStrictDerivAt (radialArm m σ) d (r : ℂ) := by
  have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hinner : (1 - (r : ℂ) ^ (2 * m) / 4) ∈ Complex.slitPlane := by
    left
    simp only [Complex.sub_re, Complex.one_re, Complex.div_ofNat_re,
      ← Complex.ofReal_pow, Complex.ofReal_re]
    linarith
  have hpow := (hasStrictDerivAt_id (r : ℂ)).pow (2 * m)
  have hroot := (hpow.div_const (4 : ℂ)).const_sub (1 : ℂ)
  have hroot' := hroot.cpow_const (c := (2⁻¹ : ℂ)) hinner
  have hb := (((hasStrictDerivAt_id (r : ℂ)).pow m).neg.div_const (2 : ℂ)).add
    (hroot'.const_mul σ)
  have hb' : ∃ d, HasStrictDerivAt (radialBase m σ) d (r : ℂ) := by
    exact ⟨_, hb⟩
  obtain ⟨d, hd⟩ := hb'
  have ha := hd.cpow_const (c := ((m : ℂ)⁻¹)) (radialBase_mem_slitPlane m σ hσ r hr)
  exact ⟨_, (hasStrictDerivAt_id (r : ℂ)).mul ha⟩
theorem radialArm_image_finite (m : ℕ) (σ : ℂ)
    (hσ : σ = Complex.I ∨ σ = -Complex.I) :
    μH[1] ((radialArm m σ) '' (Complex.ofReal '' Set.Icc (0 : ℝ) 1))  <  ⊤ := by
  apply hausdorffMeasure_image_lt_top_of_strictDerivAt
  · exact isCompact_Icc.image Complex.continuous_ofReal
  · rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, Real.volume_Icc]
  · rintro z ⟨r, hr, rfl⟩
    exact radialArm_hasStrictDerivAt m σ hσ r hr
/-- Every point of the power-model curve in the unit disk belongs to one
of the radial arms, up to multiplication by an m-th root of unity. -/
theorem exists_radialArm_representation (m : ℕ) (hm : 0  <  m) (z : ℂ)
    (hz : ‖z ^ m + 1‖ = 1) (hzbound : ‖z‖ ≤ 1) :
    ∃ σ u : ℂ, (σ = Complex.I ∨ σ = -Complex.I) ∧ u ^ m = 1 ∧
      z = u * radialArm m σ (‖z‖ : ℂ) := by
  let r : ℝ := ‖z‖
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := ⟨norm_nonneg _, hzbound⟩
  have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hsq : (Real.sqrt (1 - r ^ (2 * m) / 4)) ^ 2 =
      1 - r ^ (2 * m) / 4 := Real.sq_sqrt (by linarith)
  have hnorm := Complex.normSq_eq_norm_sq (z ^ m)
  have hcircle := Complex.normSq_eq_norm_sq (z ^ m + 1)
  rw [hz] at hcircle
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im] at hcircle hnorm
  rw [norm_pow] at hnorm
  change (z ^ m).re * (z ^ m).re + (z ^ m).im * (z ^ m).im = (r ^ m) ^ 2 at hnorm
  have hre : (z ^ m).re = -(r ^ m) ^ 2 / 2 := by nlinarith
  have hpow : r ^ (2 * m) = (r ^ m) ^ 2 := by rw [Nat.mul_comm, pow_mul]
  have him : (z ^ m).im ^ 2 =
      (r ^ m * Real.sqrt (1 - r ^ (2 * m) / 4)) ^ 2 := by
    rw [mul_pow, hsq, hpow]
    rw [hre] at hnorm
    nlinarith
  obtain ⟨σ, hσ, hbase⟩ : ∃ σ : ℂ, (σ = Complex.I ∨ σ = -Complex.I) ∧
      z ^ m = (r : ℂ) ^ m * radialBase m σ r := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp him with him | him
    · refine ⟨Complex.I, Or.inl rfl, ?_⟩
      rw [radialBase_real m Complex.I r hr]
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow, hre, him]
      ring
    · refine ⟨-Complex.I, Or.inr rfl, ?_⟩
      rw [radialBase_real m (-Complex.I) r hr]
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow, hre, him]
      ring
  have ha : (radialArm m σ r) ^ m = z ^ m := by
    rw [radialArm, mul_pow, Complex.cpow_nat_inv_pow _ hm.ne']
    exact hbase.symm
  by_cases hz0 : z = 0
  · refine ⟨σ, 1, hσ, by simp, ?_⟩
    simp [hz0, radialArm]
  · have hane : radialArm m σ r ≠ 0 := by
      intro h
      rw [h, zero_pow hm.ne'] at ha
      exact pow_ne_zero _ hz0 ha.symm
    refine ⟨σ, z / radialArm m σ r, hσ, ?_, ?_⟩
    · rw [div_pow, ha, div_self (pow_ne_zero _ hz0)]
    · exact (div_mul_cancel₀ z hane).symm
theorem hausdorffMeasure_mul_image_lt_top (u : ℂ) (S : Set ℂ)
    (hS : μH[1] S  <  ⊤) : μH[1] ((fun z : ℂ => u * z) '' S)  <  ⊤ := by
  have hLip : LipschitzWith ‖u‖₊ (fun z : ℂ => u * z) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp [dist_eq_norm, ← mul_sub]
  apply (hLip.hausdorffMeasure_image_le (d := 1) (by norm_num) S).trans_lt
  rw [ENNReal.rpow_one]
  exact ENNReal.mul_lt_top (by simp) hS
theorem power_curve_in_unitDisk_finite (m : ℕ) (hm : 0  <  m) :
    μH[1] {z : ℂ | ‖z‖ ≤ 1 ∧ ‖z ^ m + 1‖ = 1}  <  ⊤ := by
  let A : Set ℂ := (radialArm m Complex.I '' (Complex.ofReal '' Set.Icc (0 : ℝ) 1)) ∪
    (radialArm m (-Complex.I) '' (Complex.ofReal '' Set.Icc (0 : ℝ) 1))
  have hA : μH[1] A  <  ⊤ := measure_union_lt_top
    (radialArm_image_finite m Complex.I (Or.inl rfl))
    (radialArm_image_finite m (-Complex.I) (Or.inr rfl))
  have hroots : Set.Finite {u : ℂ | u ^ m = 1} := by
    have hpoly : (X ^ m - 1 : ℂ[X]) ≠ 0 := by
      apply ne_zero_of_natDegree_gt (n := 0)
      simpa only [← C_1, natDegree_X_pow_sub_C] using hm
    simpa [IsRoot, sub_eq_zero] using finite_setOfPred_isRoot hpoly
  have hU : μH[1] (⋃ u ∈ {u : ℂ | u ^ m = 1}, (fun z => u * z) '' A)  <  ⊤ :=
    measure_biUnion_lt_top hroots (fun u _ => hausdorffMeasure_mul_image_lt_top u A hA)
  apply lt_of_le_of_lt (measure_mono ?_) hU
  rintro z ⟨hzbound, hz⟩
  obtain ⟨σ, u, hσ, hu, heq⟩ := exists_radialArm_representation m hm z hz hzbound
  refine Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu, ?_⟩⟩
  refine ⟨radialArm m σ (‖z‖ : ℂ), ?_, heq.symm⟩
  have hmem : (‖z‖ : ℂ) ∈ Complex.ofReal '' Set.Icc (0 : ℝ) 1 :=
    ⟨‖z‖, ⟨norm_nonneg _, hzbound⟩, rfl⟩
  rcases hσ with rfl | rfl
  · exact Or.inl ⟨_, hmem, rfl⟩
  · exact Or.inr ⟨_, hmem, rfl⟩
theorem length_power_add_one_lt_top (m : ℕ) (hm : 0  <  m) :
    length (X ^ m + 1 : ℂ[X])  <  ⊤ := by
  have hn : 0  <  (X ^ m + 1 : ℂ[X]).natDegree := by
    have hXC : (X ^ m + 1 : ℂ[X]) = X ^ m + C 1 := by simp
    rw [hXC, natDegree_X_pow_add_C]; exact hm
  apply (isCompact_lemniscate (X ^ m + 1) hn).measure_lt_top_of_nhdsWithin
  intro z hz
  by_cases hz0 : z = 0
  · subst z
    refine ⟨{z : ℂ | ‖z‖ ≤ 1 ∧ ‖z ^ m + 1‖ = 1}, ?_,
      power_curve_in_unitDisk_finite m hm⟩
    rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ)  <  1)] with z hzball
    intro hzcurve
    exact ⟨le_of_lt (by simpa using hzball), by simpa [lemniscate] using hzcurve⟩
  · have hderiv : (X ^ m + 1 : ℂ[X]).derivative.eval z ≠ 0 := by
      simpa [derivative_pow] using mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne' : (m : ℂ) ≠ 0)
        (pow_ne_zero (m - 1) hz0)
    have h := finiteAtFilter_preimage_of_nonzero_derivative
      (X ^ m + 1 : ℂ[X]).eval z ((X ^ m + 1 : ℂ[X]).derivative.eval z)
      ((X ^ m + 1 : ℂ[X]).hasStrictDerivAt z) hderiv (Metric.sphere 0 1)
      (hausdorffMeasure_unitCircle_le.trans_lt ENNReal.ofReal_lt_top)
    rwa [← lemniscate_eq_preimage_sphere] at h
theorem length_model_lt_top (m : ℕ) (hm : 0  <  m) : length (model m)  <  ⊤ := by
  have h := length_extremalPolynomial m hm 0 (-1) (by norm_num)
  have heq : length (X ^ m + 1 : ℂ[X]) = length (model m) := by
    simpa [extremalPolynomial] using h
  rw [← heq]
  exact length_power_add_one_lt_top m hm
theorem length_power_add_unit_lt_top (m : ℕ) (hm : 0  <  m) (v : ℂ) (hv : ‖v‖ = 1) :
    length (X ^ m + C v : ℂ[X])  <  ⊤ := by
  have h := length_extremalPolynomial m hm 0 (-v) (by simpa using hv)
  have heq : length (X ^ m + C v : ℂ[X]) = length (model m) := by
    simpa [extremalPolynomial] using h
  rw [heq]
  exact length_model_lt_top m hm
end EHP
end
end
-- ===== EHP.LengthFiniteness =====
section
noncomputable section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology
namespace EHP
/-- Every nonconstant polynomial lemniscate has finite geometric length,
including levels through multiple critical points. -/
theorem length_lt_top (p : ℂ[X]) (hn : 0  <  p.natDegree) : length p  <  ⊤ := by
  apply (isCompact_lemniscate p hn).measure_lt_top_of_nhdsWithin
  intro ζ hζ
  obtain ⟨m, φ, b, hm, hb, hφ0, hφ, hnormal⟩ := exists_local_power_coordinate p hn ζ
  have hv : ‖p.eval ζ‖ = 1 := hζ
  have hfinite := length_power_add_unit_lt_top m hm (p.eval ζ) hv
  have heq : φ ⁻¹' lemniscate (X ^ m + C (p.eval ζ)) = lemniscate p := by
    ext z
    simp only [Set.mem_preimage, lemniscate, Set.mem_ofPred_eq, eval_add, eval_pow,
      eval_X, eval_C]
    rw [hnormal z]
  have h := finiteAtFilter_preimage_of_nonzero_derivative φ ζ b hφ hb
    (lemniscate (X ^ m + C (p.eval ζ))) hfinite
  rwa [heq] at h
/-- The exact general finiteness target, separate from the extremal inequality. -/
theorem lengthFiniteness : LengthFiniteness := by
  intro p hn
  exact length_lt_top p hn
end EHP
end
end
-- ===== EHP.HausdorffDistortion =====
section
noncomputable section
open Polynomial MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace EHP
/-- A complex derivative controls the distortion of Hausdorff length on
every sufficiently small subset, rather than just on a chosen curve. -/
theorem exists_local_hausdorff_upper_bound (f : ℂ → ℂ) (x d : ℂ)
    (hf : HasStrictDerivAt f d x) (K : ℝ≥0) (hK : ‖d‖₊  <  K) :
    ∃ U ∈ 𝓝 x, ∀ S ⊆ U, μH[1] (f '' S) ≤ (K : ℝ≥0∞) * μH[1] S := by
  obtain ⟨U, hU, hLip⟩ := hf.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnnorm_lt K
    (by simpa using hK)
  refine ⟨U, hU, fun S hS => ?_⟩
  simpa using (hLip.mono hS).hausdorffMeasure_image_le (d := 1) (by norm_num)
/-- The reverse bound follows from the local inverse. The constants may be
chosen arbitrarily close to the reciprocal derivative norm. -/
theorem exists_local_hausdorff_lower_bound (f : ℂ → ℂ) (x d : ℂ)
    (hf : HasStrictDerivAt f d x) (hd : d ≠ 0)
    (K : ℝ≥0) (hK : ‖d⁻¹‖₊  <  K) :
    ∃ U ∈ 𝓝 x, ∀ S ⊆ U, μH[1] S ≤ (K : ℝ≥0∞) * μH[1] (f '' S) := by
  let g := hf.localInverse f d x hd
  have hg : HasStrictDerivAt g d⁻¹ (f x) := hf.to_localInverse hd
  obtain ⟨V, hV, hLip⟩ := hg.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnnorm_lt K
    (by simpa using hK)
  let U := {z | g (f z) = z} ∩ f ⁻¹' V
  have hU : U ∈ 𝓝 x := inter_mem (hf.eventually_left_inverse hd)
    (hf.hasDerivAt.continuousAt.preimage_mem_nhds hV)
  refine ⟨U, hU, fun S hS => ?_⟩
  have himage : f '' S ⊆ V := by
    rintro w ⟨z, hz, rfl⟩
    exact (hS hz).2
  have hinverse : g '' (f '' S) = S := by
    ext z
    constructor
    · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩
      have hyinv : g (f y) = y := (hS hy).1
      rw [hyinv]
      exact hy
    · intro hz
      exact ⟨f z, ⟨z, hz, rfl⟩, (hS hz).1⟩
  have h := (hLip.mono himage).hausdorffMeasure_image_le (d := 1) (by norm_num)
  simpa [hinverse] using h
end EHP
end
end
-- ===== EHP.ImageLengthMeasure =====
section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace EHP
/-- Pull geometric image length back to the original compact set. -/
def imageLengthMeasure (f : ℂ → ℂ) (S : Set ℂ) : Measure ℂ :=
  Measure.map (fun z : S => (z : ℂ))
    ((μH[1] : Measure ℂ).comap (fun z : S => f z))
theorem imageLengthMeasure_apply (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hf : ContinuousOn f S) (hinj : Set.InjOn f S)
    (A : Set ℂ) (hA : MeasurableSet A) :
    imageLengthMeasure f S A = μH[1] (f '' (A ∩ S)) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hemb : MeasurableEmbedding (fun z : S => f z) :=
    (hf.domRestrict.isClosedEmbedding (Set.injOn_iff_injective.mp hinj)).measurableEmbedding
  unfold imageLengthMeasure
  rw [Measure.map_apply measurable_subtype_coe hA, hemb.comap_apply]
  congr 1
  ext z
  constructor
  · rintro ⟨⟨w, hwS⟩, hwA, rfl⟩
    exact ⟨w, ⟨hwA, hwS⟩, rfl⟩
  · rintro ⟨w, ⟨hwA, hwS⟩, rfl⟩
    exact ⟨⟨w, hwS⟩, hwA, rfl⟩
theorem imageLengthMeasure_le (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hinj : Set.InjOn f S)
    (K : ℝ≥0) (hLip : LipschitzOnWith K f S) :
    imageLengthMeasure f S ≤ (K : ℝ≥0∞) • (μH[1] : Measure ℂ).restrict S := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [imageLengthMeasure_apply f S hS hLip.continuousOn hinj A hA,
    Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul]
  simpa using (hLip.mono (show A ∩ S ⊆ S from Set.inter_subset_right)).hausdorffMeasure_image_le
    (d := 1) (by norm_num)
theorem imageLengthMeasure_absolutelyContinuous (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hinj : Set.InjOn f S)
    (hf : ∀ z ∈ S, ∃ d, HasStrictDerivAt f d z) :
    imageLengthMeasure f S ≪ (μH[1] : Measure ℂ).restrict S := by
  have hlocal : LocallyLipschitzOn S f := by
    intro z hz
    obtain ⟨d, hd⟩ := hf z hz
    obtain ⟨K, V, hV, hLip⟩ := hd.hasStrictFDerivAt.exists_lipschitzOnWith
    exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, hLip⟩
  obtain ⟨K, hK⟩ := hlocal.exists_lipschitzOnWith_of_compact hS
  exact Measure.absolutelyContinuous_of_le_smul (imageLengthMeasure_le f S hS hinj K hK)
end EHP
end
end
-- ===== EHP.ConformalLength =====
section
noncomputable section
open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology
namespace EHP
theorem ennreal_le_coe_of_upper_bounds (a : ℝ≥0∞) (b : ℝ≥0)
    (h : ∀ K : ℝ≥0, b  <  K → a ≤ K) : a ≤ b := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro c hc
  induction c using ENNReal.recTopCoe with
  | top => exact le_top
  | coe K => exact h K (ENNReal.coe_lt_coe.mp hc)
/-- Any limit of local image/source length ratios equals the modulus of
the conformal derivative. This is a pointwise statement on the support
of the source length measure. -/
theorem image_length_ratio_limit (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hfinite : μH[1] S  <  ⊤)
    (hf : ContinuousOn f S) (hinj : Set.InjOn f S)
    (x d : ℂ) (hderiv : HasStrictDerivAt f d x) (hd : d ≠ 0)
    (hx : x ∈ ((μH[1] : Measure ℂ).restrict S).support)
    (L : ℝ≥0∞)
    (hlim : Tendsto (fun r : ℝ => imageLengthMeasure f S (closedBall x r) /
      ((μH[1] : Measure ℂ).restrict S) (closedBall x r)) (𝓝[>] 0) (𝓝 L)) :
    L = (‖d‖₊ : ℝ≥0∞) := by
  let μ := (μH[1] : Measure ℂ).restrict S
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfinite.ne
  have hpos (r : ℝ) (hr : 0  <  r) : μ (closedBall x r) ≠ 0 := by
    exact ((Measure.mem_support_iff_forall x).mp hx _ (closedBall_mem_nhds x hr)).ne'
  have hupper : L ≤ (‖d‖₊ : ℝ≥0∞) := by
    apply ennreal_le_coe_of_upper_bounds
    intro K hK
    obtain ⟨U, hU, hbound⟩ := exists_local_hausdorff_upper_bound f x d hderiv K hK
    apply le_of_tendsto hlim
    filter_upwards [(eventually_closedBall_subset hU).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with r hrU hrpos
    rw [ENNReal.div_le_iff (hpos r hrpos) (measure_ne_top μ _)]
    rw [imageLengthMeasure_apply f S hS hf hinj _ isClosed_closedBall.measurableSet,
      Measure.restrict_apply isClosed_closedBall.measurableSet]
    exact hbound _ (Set.inter_subset_left.trans hrU)
  have hlower : L⁻¹ ≤ (‖d⁻¹‖₊ : ℝ≥0∞) := by
    apply ennreal_le_coe_of_upper_bounds
    intro K hK
    have hK0 : K ≠ 0 := (lt_of_le_of_lt zero_le hK).ne'
    obtain ⟨U, hU, hbound⟩ := exists_local_hausdorff_lower_bound f x d hderiv hd K hK
    have hlow : (K : ℝ≥0∞)⁻¹ ≤ L := by
      apply ge_of_tendsto hlim
      filter_upwards [(eventually_closedBall_subset hU).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with r hrU hrpos
      apply (ENNReal.le_div_iff_mul_le (Or.inl (hpos r hrpos))
        (Or.inl (measure_ne_top μ _))).mpr
      apply (ENNReal.inv_mul_le_iff (by exact_mod_cast hK0) (by simp)).mpr
      rw [imageLengthMeasure_apply f S hS hf hinj _ isClosed_closedBall.measurableSet,
        Measure.restrict_apply isClosed_closedBall.measurableSet]
      exact hbound _ (Set.inter_subset_left.trans hrU)
    simpa using ENNReal.inv_le_inv.mpr hlow
  have hnorm : (‖d⁻¹‖₊ : ℝ≥0∞) = (‖d‖₊ : ℝ≥0∞)⁻¹ := by
    rw [nnnorm_inv, ENNReal.coe_inv (by simpa using hd)]
  rw [hnorm] at hlower
  exact le_antisymm hupper (ENNReal.inv_le_inv.mp hlower)
/-- The image length, pulled back to the source, has density equal to
the modulus of the conformal derivative. -/
theorem imageLengthMeasure_eq_withDensity
    (f df : ℂ → ℂ) (S : Set ℂ) (hS : IsCompact S) (hfinite : μH[1] S  <  ⊤)
    (hinj : Set.InjOn f S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) :
    imageLengthMeasure f S =
      ((μH[1] : Measure ℂ).restrict S).withDensity (fun z => (‖df z‖₊ : ℝ≥0∞)) := by
  let μ := (μH[1] : Measure ℂ).restrict S
  let ν := imageLengthMeasure f S
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfinite.ne
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  have hfiniteImage : μH[1] (f '' S)  <  ⊤ :=
    hausdorffMeasure_image_lt_top_of_strictDerivAt f S hS hfinite
      (fun z hz => ⟨df z, hderiv z hz⟩)
  let : IsFiniteMeasure ν := ⟨by
    change imageLengthMeasure f S Set.univ  <  ⊤
    rw [imageLengthMeasure_apply f S hS hf hinj _ MeasurableSet.univ, Set.univ_inter]
    exact hfiniteImage⟩
  have hrn : ν.rnDeriv μ =ᵐ[μ] fun z => (‖df z‖₊ : ℝ≥0∞) := by
    filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν μ, μ.support_mem_ae,
      ae_restrict_mem hS.measurableSet] with z hzlim hzsupport hzS
    exact image_length_ratio_limit f S hS hfinite hf hinj z (df z)
      (hderiv z hzS) (hdf z hzS) hzsupport _ hzlim
  have habs : ν ≪ μ := imageLengthMeasure_absolutelyContinuous f S hS hinj
    (fun z hz => ⟨df z, hderiv z hz⟩)
  have hmeasure : μ.withDensity (fun z => (‖df z‖₊ : ℝ≥0∞)) = ν :=
    (withDensity_congr_ae hrn.symm).trans (Measure.withDensity_rnDeriv_eq ν μ habs)
  exact hmeasure.symm
/-- The exact change in geometric length under an injective conformal map
on a compact finite-length set. It includes singular source curves. -/
theorem hausdorffMeasure_image_eq_lintegral_deriv
    (f df : ℂ → ℂ) (S : Set ℂ) (hS : IsCompact S) (hfinite : μH[1] S  <  ⊤)
    (hinj : Set.InjOn f S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) :
    μH[1] (f '' S) = ∫⁻ z in S, (‖df z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ) := by
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  have hmass := congrArg (fun ρ : Measure ℂ => ρ Set.univ)
    (imageLengthMeasure_eq_withDensity f df S hS hfinite hinj hderiv hdf).symm
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hmass
  rw [imageLengthMeasure_apply f S hS hf hinj _ MeasurableSet.univ, Set.univ_inter] at hmass
  exact hmass.symm
/-- The same identity on arbitrary Borel pieces of the compact source set.
This permits disjoint partitions of a target curve into inverse charts. -/
theorem hausdorffMeasure_image_inter_eq_lintegral_deriv
    (f df : ℂ → ℂ) (S : Set ℂ) (hS : IsCompact S) (hfinite : μH[1] S  <  ⊤)
    (hinj : Set.InjOn f S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) (A : Set ℂ) (hA : MeasurableSet A) :
    μH[1] (f '' (A ∩ S)) =
      ∫⁻ z in A ∩ S, (‖df z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ) := by
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  have hmass := congrArg (fun ρ : Measure ℂ => ρ A)
    (imageLengthMeasure_eq_withDensity f df S hS hfinite hinj hderiv hdf)
  rw [imageLengthMeasure_apply f S hS hf hinj A hA, withDensity_apply _ hA,
    Measure.restrict_restrict hA] at hmass
  exact hmass
theorem lemniscate_image_length (p : ℂ[X]) (hn : 0  <  p.natDegree)
    (f df : ℂ → ℂ) (hinj : Set.InjOn f (lemniscate p))
    (hderiv : ∀ z ∈ lemniscate p, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ lemniscate p, df z ≠ 0) :
    μH[1] (f '' lemniscate p) =
      ∫⁻ z in lemniscate p, (‖df z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ) :=
  hausdorffMeasure_image_eq_lintegral_deriv f df (lemniscate p)
    (isCompact_lemniscate p hn) (length_lt_top p hn) hinj hderiv hdf
end EHP
end
end
-- ===== EHP.InverseLength =====
section
noncomputable section
open Polynomial MeasureTheory Topology Filter
open scoped ENNReal NNReal Topology
namespace EHP
/-- The sum over distinct preimages in the inverse-image length formula.
At a critical preimage the reciprocal modulus is interpreted in ENNReal. -/
def inverseSpeed (p : ℂ[X]) (w : ℂ) : ℝ≥0∞ :=
  ∑' z : p.eval ⁻¹' {w}, (‖p.derivative.eval z.1‖₊ : ℝ≥0∞)⁻¹
section Branches
variable {I : Type*} [TopologicalSpace I] (p : ℂ[X]) (e : Bundle.Trivialization I p.eval)
def inverseBranch (i : I) (w : ℂ) : ℂ := e.toOpenPartialHomeomorph.symm (w, i)
theorem eval_inverseBranch (i : I) (w : ℂ) (hw : w ∈ e.baseSet) :
    p.eval (inverseBranch p e i w) = w := e.proj_symm_apply' hw
theorem inverseBranch_injOn (i : I) : Set.InjOn (inverseBranch p e i) e.baseSet := by
  intro w hw v hv heq
  simpa only [eval_inverseBranch p e i w hw, eval_inverseBranch p e i v hv]
    using congrArg p.eval heq
theorem inverseBranch_hasStrictDerivAt (i : I) (w : ℂ) (hw : w ∈ e.baseSet)
    (hregular : w ∉ criticalValues p) :
    HasStrictDerivAt (inverseBranch p e i)
      (p.derivative.eval (inverseBranch p e i w))⁻¹ w := by
  apply (p.hasStrictDerivAt (inverseBranch p e i w)).of_local_left_inverse
    (e.continuousAt_symm_prodMk_left hw)
  · intro hzero
    exact hregular ⟨inverseBranch p e i w, hzero, eval_inverseBranch p e i w hw⟩
  · filter_upwards [e.open_baseSet.mem_nhds hw] with v hv
    exact eval_inverseBranch p e i v hv
theorem inverseBranch_derivative_ne_zero (i : I) (w : ℂ) (hw : w ∈ e.baseSet)
    (hregular : w ∉ criticalValues p) :
    (p.derivative.eval (inverseBranch p e i w))⁻¹ ≠ 0 := by
  apply inv_ne_zero
  intro hzero
  exact hregular ⟨inverseBranch p e i w, hzero, eval_inverseBranch p e i w hw⟩
theorem preimage_eq_iUnion_inverseBranch (S : Set ℂ) (hS : S ⊆ e.baseSet) :
    p.eval ⁻¹' S = ⋃ i : I, inverseBranch p e i '' S := by
  ext z
  constructor
  · intro hz
    refine Set.mem_iUnion.mpr ⟨(e z).2, p.eval z, hz, ?_⟩
    exact e.symm_apply_mk_proj (e.mem_source.mpr (hS hz))
  · intro hz
    obtain ⟨i, w, hw, rfl⟩ := Set.mem_iUnion.mp hz
    simpa only [Set.mem_preimage, eval_inverseBranch p e i w (hS hw)] using hw
theorem inverseBranch_images_pairwiseDisjoint (S : Set ℂ) (hS : S ⊆ e.baseSet) :
    Pairwise (fun i j : I => Disjoint (inverseBranch p e i '' S) (inverseBranch p e j '' S)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro z ⟨w, hw, rfl⟩ ⟨v, hv, heq⟩
  have h := congrArg e heq
  change e (e.toOpenPartialHomeomorph.symm (v, j)) =
    e (e.toOpenPartialHomeomorph.symm (w, i)) at h
  rw [e.apply_symm_apply' (hS hv), e.apply_symm_apply' (hS hw)] at h
  exact hij (congrArg Prod.snd h).symm
theorem inverseSpeed_eq_tsum_branches (w : ℂ) (hw : w ∈ e.baseSet) :
    inverseSpeed p w =
      ∑' i : I, (‖p.derivative.eval (inverseBranch p e i w)‖₊ : ℝ≥0∞)⁻¹ := by
  exact ((e.preimageSingletonHomeomorph hw).toEquiv.symm.tsum_eq
    (fun z : p.eval ⁻¹' {w} => (‖p.derivative.eval z.1‖₊ : ℝ≥0∞)⁻¹)).symm
end Branches
/-- Borel pieces of a compact set remain Borel under an injective
continuous parameterization. -/
theorem measurableSet_image_inter_compact (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hf : ContinuousOn f S) (hinj : Set.InjOn f S)
    (A : Set ℂ) (hA : MeasurableSet A) : MeasurableSet (f '' (A ∩ S)) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hemb : MeasurableEmbedding (fun z : S => f z) :=
    (hf.domRestrict.isClosedEmbedding (Set.injOn_iff_injective.mp hinj)).measurableEmbedding
  have himage : (fun z : S => f z) '' (Subtype.val ⁻¹' A) = f '' (A ∩ S) := by
    ext z
    constructor
    · rintro ⟨⟨w, hwS⟩, hwA, rfl⟩
      exact ⟨w, ⟨hwA, hwS⟩, rfl⟩
    · rintro ⟨w, ⟨hwA, hwS⟩, rfl⟩
      exact ⟨⟨w, hwS⟩, hwA, rfl⟩
  rw [← himage]
  exact hemb.measurableSet_image' (measurable_subtype_coe hA)
/-- A local inverse-image formula on Borel pieces, so that different
covering neighborhoods may subsequently be joined without overlap. -/
theorem inverse_length_inter_in_trivialization {I : Type*} [TopologicalSpace I] [Countable I]
    (p : ℂ[X]) (e : Bundle.Trivialization I p.eval) (S : Set ℂ)
    (hS : IsCompact S) (hfinite : μH[1] S  <  ⊤) (hbase : S ⊆ e.baseSet)
    (hregular : S ⊆ (criticalValues p)ᶜ) (A : Set ℂ) (hA : MeasurableSet A) :
    μH[1] (p.eval ⁻¹' (A ∩ S)) =
      ∫⁻ w in A ∩ S, inverseSpeed p w ∂(μH[1] : Measure ℂ) := by
  have hcont (i : I) : ContinuousOn (inverseBranch p e i) S :=
    e.continuousOn_symm_prodMk_left.mono hbase
  have hbranch (i : I) : μH[1] (inverseBranch p e i '' (A ∩ S)) =
      ∫⁻ w in A ∩ S, (‖p.derivative.eval (inverseBranch p e i w)‖₊ : ℝ≥0∞)⁻¹
        ∂(μH[1] : Measure ℂ) := by
    rw [hausdorffMeasure_image_inter_eq_lintegral_deriv _
      (fun w => (p.derivative.eval (inverseBranch p e i w))⁻¹) S hS hfinite
      ((inverseBranch_injOn p e i).mono hbase)
      (fun w hw => inverseBranch_hasStrictDerivAt p e i w (hbase hw) (hregular hw))
      (fun w hw => inverseBranch_derivative_ne_zero p e i w (hbase hw) (hregular hw)) A hA]
    apply setLIntegral_congr_fun (hA.inter hS.measurableSet)
    intro w hw
    have hd : p.derivative.eval (inverseBranch p e i w) ≠ 0 := by
      intro hzero
      exact hregular hw.2 ⟨inverseBranch p e i w, hzero, eval_inverseBranch p e i w (hbase hw.2)⟩
    dsimp only
    rw [nnnorm_inv, ENNReal.coe_inv (by simpa using hd)]
  rw [preimage_eq_iUnion_inverseBranch p e (A ∩ S) (Set.inter_subset_right.trans hbase),
    measure_iUnion (inverseBranch_images_pairwiseDisjoint p e (A ∩ S)
      (Set.inter_subset_right.trans hbase))
      (fun i => measurableSet_image_inter_compact _ S hS (hcont i)
        ((inverseBranch_injOn p e i).mono hbase) A hA)]
  simp_rw [hbranch]
  rw [← lintegral_tsum]
  · apply setLIntegral_congr_fun (hA.inter hS.measurableSet)
    intro w hw
    exact (inverseSpeed_eq_tsum_branches p e w (hbase hw.2)).symm
  · intro i
    have hc : ContinuousOn (fun w => p.derivative.eval (inverseBranch p e i w)) (A ∩ S) :=
      p.derivative.continuous.comp_continuousOn ((hcont i).mono Set.inter_subset_right)
    exact hc.enorm.inv.aemeasurable (hA.inter hS.measurableSet)
/-- In a single covering neighborhood all sheets contribute to the
geometric inverse-image length. -/
theorem inverse_length_in_trivialization {I : Type*} [TopologicalSpace I] [Countable I]
    (p : ℂ[X]) (e : Bundle.Trivialization I p.eval) (S : Set ℂ)
    (hS : IsCompact S) (hfinite : μH[1] S  <  ⊤) (hbase : S ⊆ e.baseSet)
    (hregular : S ⊆ (criticalValues p)ᶜ) :
    μH[1] (p.eval ⁻¹' S) = ∫⁻ w in S, inverseSpeed p w ∂(μH[1] : Measure ℂ) := by
  have hcont (i : I) : ContinuousOn (inverseBranch p e i) S :=
    e.continuousOn_symm_prodMk_left.mono hbase
  have hbranch (i : I) : μH[1] (inverseBranch p e i '' S) =
      ∫⁻ w in S, (‖p.derivative.eval (inverseBranch p e i w)‖₊ : ℝ≥0∞)⁻¹
        ∂(μH[1] : Measure ℂ) := by
    rw [hausdorffMeasure_image_eq_lintegral_deriv _
      (fun w => (p.derivative.eval (inverseBranch p e i w))⁻¹) S hS hfinite
      ((inverseBranch_injOn p e i).mono hbase)
      (fun w hw => inverseBranch_hasStrictDerivAt p e i w (hbase hw) (hregular hw))
      (fun w hw => inverseBranch_derivative_ne_zero p e i w (hbase hw) (hregular hw))]
    apply setLIntegral_congr_fun hS.measurableSet
    intro w hw
    have hd : p.derivative.eval (inverseBranch p e i w) ≠ 0 := by
      intro hzero
      exact hregular hw ⟨inverseBranch p e i w, hzero, eval_inverseBranch p e i w (hbase hw)⟩
    dsimp only
    rw [nnnorm_inv, ENNReal.coe_inv (by simpa using hd)]
  rw [preimage_eq_iUnion_inverseBranch p e S hbase,
    measure_iUnion (inverseBranch_images_pairwiseDisjoint p e S hbase)
      (fun i => (hS.image_of_continuousOn (hcont i)).measurableSet)]
  simp_rw [hbranch]
  rw [← lintegral_tsum]
  · apply setLIntegral_congr_fun hS.measurableSet
    intro w hw
    exact (inverseSpeed_eq_tsum_branches p e w (hbase hw)).symm
  · intro i
    have hc : ContinuousOn (fun w => p.derivative.eval (inverseBranch p e i w)) S :=
      p.derivative.continuous.comp_continuousOn (hcont i)
    exact hc.enorm.inv.aemeasurable hS.measurableSet
end EHP
end
end
-- ===== EHP.InverseLengthGlobal =====
section
noncomputable section
open Polynomial MeasureTheory Topology Filter Metric
open scoped ENNReal NNReal Topology
namespace EHP
/-- Length of the inverse image, viewed as a measure on the target. -/
def inverseImageLengthMeasure (p : ℂ[X]) (K : Set ℂ) : Measure ℂ :=
  Measure.map p.eval ((μH[1] : Measure ℂ).restrict (p.eval ⁻¹' K))
theorem inverseImageLengthMeasure_apply (p : ℂ[X]) (K A : Set ℂ)
    (hA : MeasurableSet A) :
    inverseImageLengthMeasure p K A = μH[1] (p.eval ⁻¹' (A ∩ K)) := by
  rw [inverseImageLengthMeasure, Measure.map_apply p.continuous.measurable hA,
    Measure.restrict_apply (p.continuous.measurable hA), Set.preimage_inter]
/-- Local equality of restrictions determines a measure on a Lindelof set. -/
theorem measure_restrict_eq_of_locally_eq (μ ν : Measure ℂ) (S : Set ℂ)
    (h : ∀ x ∈ S, ∃ U ∈ 𝓝 x, U ⊆ S ∧ μ.restrict U = ν.restrict U) :
    μ.restrict S = ν.restrict S := by
  choose U hU hsub heq using h
  obtain ⟨T, hTcount, hcover⟩ :=
    (HereditarilyLindelofSpace.isLindelof S).elim_nhds_subcover' U hU
  have hUnion : (⋃ x ∈ T, U x.1 x.2) = S := by
    apply Set.Subset.antisymm _ hcover
    exact Set.iUnion₂_subset fun x _ => hsub x.1 x.2
  rw [← hUnion]
  exact (Measure.restrict_biUnion_congr hTcount).mpr (fun x hx => heq x.1 x.2)
theorem critical_fibers_finite (p : ℂ[X]) (hn : 0  <  p.natDegree) :
    (p.eval ⁻¹' criticalValues p).Finite := by
  apply (criticalValues_finite p hn).preimage'
  intro w hw
  change Set.Finite {z : ℂ | p.eval z = w}
  exact fiber_finite p hn w
theorem inverseSpeed_continuousAt (p : ℂ[X]) (hn : 0  <  p.natDegree) (w : ℂ)
    (hw : w ∉ criticalValues p) : ContinuousAt (inverseSpeed p) w := by
  classical
  have hI : (p.eval ⁻¹' {w}).Finite := by
    change Set.Finite {z : ℂ | p.eval z = w}
    exact fiber_finite p hn w
  let : Fintype (p.eval ⁻¹' {w}) := hI.fintype
  let : Nonempty (p.eval ⁻¹' {w}) := by
    obtain ⟨z, hz⟩ := IsAlgClosed.eval_surjective hn.ne' w
    exact ⟨⟨z, hz⟩⟩
  let hc := polynomial_isCoveringMapOn_regular p hn w hw
  let e := hc.toTrivialization
  have he : w ∈ e.baseSet := hc.mem_toTrivialization_baseSet
  have hcont (i : p.eval ⁻¹' {w}) : ContinuousAt
      (fun v => (‖p.derivative.eval (inverseBranch p e i v)‖₊ : ℝ≥0∞)⁻¹) w :=
    (p.derivative.continuous.continuousAt.comp (e.continuousAt_symm_prodMk_left he)).enorm.inv
  have hsum : ContinuousAt
      (fun v => ∑ i : p.eval ⁻¹' {w},
        (‖p.derivative.eval (inverseBranch p e i v)‖₊ : ℝ≥0∞)⁻¹) w :=
    tendsto_finsetSum _ (fun i _ => hcont i)
  apply hsum.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds he] with v hv
  simpa only [tsum_fintype] using inverseSpeed_eq_tsum_branches p e v hv
theorem inverseSpeed_measurable (p : ℂ[X]) (hn : 0  <  p.natDegree) :
    Measurable (inverseSpeed p) := by
  have hc : ContinuousOn (inverseSpeed p) (criticalValues p)ᶜ :=
    fun w hw => (inverseSpeed_continuousAt p hn w hw).continuousWithinAt
  apply hc.measurable_of_countable_compl
  simpa only [compl_compl] using (criticalValues_finite p hn).countable
/-- Equality of the inverse-image length measure and the inverse-speed
density on the whole set of regular values. -/
theorem inverseImageLengthMeasure_regular (p : ℂ[X]) (hn : 0  <  p.natDegree)
    (K : Set ℂ) (hK : IsCompact K) (hfinite : μH[1] K  <  ⊤) :
    (inverseImageLengthMeasure p K).restrict (criticalValues p)ᶜ =
      (((μH[1] : Measure ℂ).restrict K).withDensity (inverseSpeed p)).restrict
        (criticalValues p)ᶜ := by
  apply measure_restrict_eq_of_locally_eq
  intro w hw
  have hI : (p.eval ⁻¹' {w}).Finite := by
    change Set.Finite {z : ℂ | p.eval z = w}
    exact fiber_finite p hn w
  let : Fintype (p.eval ⁻¹' {w}) := hI.fintype
  let : Nonempty (p.eval ⁻¹' {w}) := by
    obtain ⟨z, hz⟩ := IsAlgClosed.eval_surjective hn.ne' w
    exact ⟨⟨z, hz⟩⟩
  let hc := polynomial_isCoveringMapOn_regular p hn w hw
  let e := hc.toTrivialization
  have he : w ∈ e.baseSet := hc.mem_toTrivialization_baseSet
  have hnhds : e.baseSet ∩ (criticalValues p)ᶜ ∈ 𝓝 w :=
    Filter.inter_mem (e.open_baseSet.mem_nhds he)
      ((criticalValues_finite p hn).isClosed.isOpen_compl.mem_nhds hw)
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp hnhds
  refine ⟨closedBall w r, closedBall_mem_nhds w hr,
    fun z hz => (hball hz).2, ?_⟩
  ext A hA
  rw [Measure.restrict_apply hA,
    inverseImageLengthMeasure_apply p K (A ∩ closedBall w r)
      (hA.inter isClosed_closedBall.measurableSet),
    Measure.restrict_apply hA,
    withDensity_apply _ (hA.inter isClosed_closedBall.measurableSet),
    Measure.restrict_restrict (hA.inter isClosed_closedBall.measurableSet), Set.inter_assoc]
  exact inverse_length_inter_in_trivialization p e (closedBall w r ∩ K)
    ((isCompact_closedBall w r).inter hK)
    ((measure_mono Set.inter_subset_right).trans_lt hfinite)
    (fun z hz => (hball hz.1).1) (fun z hz => (hball hz.1).2) A hA
/-- The inverse-image arclength formula holds at critical levels as well.
The finitely many critical values and all their finite fibers have zero
one-dimensional Hausdorff measure. -/
theorem inverseImageLengthMeasure_eq_withDensity (p : ℂ[X]) (hn : 0  <  p.natDegree)
    (K : Set ℂ) (hK : IsCompact K) (hfinite : μH[1] K  <  ⊤) :
    inverseImageLengthMeasure p K =
      ((μH[1] : Measure ℂ).restrict K).withDensity (inverseSpeed p) := by
  let : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  let ν := inverseImageLengthMeasure p K
  let ρ := ((μH[1] : Measure ℂ).restrict K).withDensity (inverseSpeed p)
  have hCV := (criticalValues_finite p hn).measurableSet
  have hnullν : ν (criticalValues p) = 0 := by
    rw [inverseImageLengthMeasure_apply p K _ hCV]
    exact measure_mono_null (Set.preimage_mono Set.inter_subset_left)
      ((critical_fibers_finite p hn).measure_zero _)
  have hnullρ : ρ (criticalValues p) = 0 := by
    rw [withDensity_apply _ hCV, Measure.restrict_restrict hCV]
    have hnull : μH[1] (criticalValues p ∩ K) = 0 :=
      measure_mono_null Set.inter_subset_left ((criticalValues_finite p hn).measure_zero _)
    rw [Measure.restrict_zero_set hnull, lintegral_zero_measure]
  calc
    ν = ν.restrict (criticalValues p)ᶜ + ν.restrict (criticalValues p) :=
      (Measure.restrict_compl_add_restrict hCV).symm
    _ = ρ.restrict (criticalValues p)ᶜ + ρ.restrict (criticalValues p) := by
      rw [Measure.restrict_zero_set hnullν, Measure.restrict_zero_set hnullρ]
      exact congrArg (fun μ : Measure ℂ => μ + 0)
        (inverseImageLengthMeasure_regular p hn K hK hfinite)
    _ = ρ := Measure.restrict_compl_add_restrict hCV
theorem inverse_length_compact (p : ℂ[X]) (hn : 0  <  p.natDegree)
    (K : Set ℂ) (hK : IsCompact K) (hfinite : μH[1] K  <  ⊤) :
    μH[1] (p.eval ⁻¹' K) = ∫⁻ w in K, inverseSpeed p w ∂(μH[1] : Measure ℂ) := by
  have h := congrArg (fun μ : Measure ℂ => μ Set.univ)
    (inverseImageLengthMeasure_eq_withDensity p hn K hK hfinite)
  simpa only [inverseImageLengthMeasure_apply p K Set.univ MeasurableSet.univ,
    Set.univ_inter, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using h
theorem inverse_length_compact_inter (p : ℂ[X]) (hn : 0  <  p.natDegree)
    (K : Set ℂ) (hK : IsCompact K) (hfinite : μH[1] K  <  ⊤)
    (A : Set ℂ) (hA : MeasurableSet A) :
    μH[1] (p.eval ⁻¹' (A ∩ K)) =
      ∫⁻ w in A ∩ K, inverseSpeed p w ∂(μH[1] : Measure ℂ) := by
  have h := congrArg (fun μ : Measure ℂ => μ A)
    (inverseImageLengthMeasure_eq_withDensity p hn K hK hfinite)
  simpa only [inverseImageLengthMeasure_apply p K A hA,
    withDensity_apply _ hA, Measure.restrict_restrict hA] using h
/-- The manuscript's inverse-branch integral for the lemniscate itself,
including all critical-level cases. -/
theorem length_eq_inverseSpeed_circle (p : ℂ[X]) (hn : 0  <  p.natDegree) :
    length p = ∫⁻ w in sphere (0 : ℂ) 1, inverseSpeed p w ∂(μH[1] : Measure ℂ) := by
  unfold length
  rw [lemniscate_eq_preimage_sphere]
  exact inverse_length_compact p hn _ (isCompact_sphere 0 1)
    (hausdorffMeasure_unitCircle_le.trans_lt ENNReal.ofReal_lt_top)
end EHP
end
end
-- ===== EHP.RealMultiplicity =====
section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
/-- A nonzero strict derivative gives an actual injective neighborhood. -/
theorem exists_injective_open_of_strictDeriv (f : ℝ → ℝ) (x d : ℝ)
    (hf : HasStrictDerivAt f d x) (hd : d ≠ 0) :
    ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ Set.InjOn f U := by
  obtain ⟨U, hsub, hopen, hx⟩ := mem_nhds_iff.mp (hf.eventually_left_inverse hd)
  refine ⟨U, hopen, hx, ?_⟩
  intro a ha b hb heq
  calc
    a = hf.localInverse f d x hd (f a) := (hsub ha).symm
    _ = hf.localInverse f d x hd (f b) := congrArg _ heq
    _ = b := hsub hb
/-- Local injectivity on a measurable real set can be organized into a
countable disjoint measurable partition. -/
theorem exists_injective_measurable_partition (f : ℝ → ℝ) (S : Set ℝ)
    (hS : MeasurableSet S)
    (hloc : ∀ x ∈ S, ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ Set.InjOn f U) :
    ∃ T : ℕ → Set ℝ, (∀ i, MeasurableSet (T i)) ∧
      Pairwise (fun i j => Disjoint (T i) (T j)) ∧
      (⋃ i, T i) = S ∧ ∀ i, Set.InjOn f (T i) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => ∅, by simp, by simp [Pairwise], by simp, by simp⟩
  let : Nonempty S := hne.to_subtype
  choose U hopen hmem hinj using (fun x : S => hloc x.1 x.2)
  have hcover : S ⊆ ⋃ x : S, U x := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩
  obtain ⟨v, hv⟩ := (HereditarilyLindelofSpace.isLindelof S).indexed_countable_subcover
    U hopen hcover
  let V : ℕ → Set ℝ := fun i => U (v i)
  refine ⟨fun i => S ∩ disjointed V i, ?_, ?_, ?_, ?_⟩
  · intro i
    exact hS.inter (MeasurableSet.disjointed (fun j => (hopen (v j)).measurableSet) i)
  · exact pairwise_disjoint_mono (disjoint_disjointed V) (fun _ => Set.inter_subset_right)
  · rw [← Set.inter_iUnion, iUnion_disjointed, Set.inter_eq_self_of_subset_left hv]
  · intro i
    exact (hinj (v i)).mono (Set.inter_subset_right.trans (disjointed_subset V i))
/-- Geometric fiber cardinality, with infinity allowed and no multiplicities
assigned to tangencies. -/
def realFiberCount (f : ℝ → ℝ) (S : Set ℝ) (y : ℝ) : ℝ≥0∞ :=
  ({x : ℝ | x ∈ S ∧ f x = y}.encard : ℝ≥0∞)
/-- On a disjoint injective partition, each fiber is counted by the
indicators of the images of the pieces. -/
theorem realFiberCount_eq_tsum (f : ℝ → ℝ) (S : Set ℝ) (T : ℕ → Set ℝ)
    (hdis : Pairwise (fun i j => Disjoint (T i) (T j)))
    (hcover : (⋃ i, T i) = S) (hinj : ∀ i, Set.InjOn f (T i)) (y : ℝ) :
    realFiberCount f S y = ∑' i, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y := by
  classical
  let I : Set ℕ := {i | y ∈ f '' T i}
  let F : Set ℝ := {x | x ∈ S ∧ f x = y}
  have hex : ∀ i : I, ∃ x : ℝ, x ∈ T i.1 ∧ f x = y := fun i => i.2
  choose g hmem hvalue using hex
  let e : I → F := fun i => ⟨g i, ⟨hcover ▸ Set.mem_iUnion.mpr ⟨i.1, hmem i⟩, hvalue i⟩⟩
  have hei : Function.Injective e := by
    intro i j hij
    apply Subtype.ext
    by_contra hne
    have heq : g i = g j := congrArg Subtype.val hij
    exact Set.disjoint_left.mp (hdis hne) (hmem i) (heq ▸ hmem j)
  have hes : Function.Surjective e := by
    intro x
    have hx : x.1 ∈ ⋃ i, T i := hcover.symm ▸ x.2.1
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    let k : I := ⟨i, ⟨x.1, hi, x.2.2⟩⟩
    refine ⟨k, Subtype.ext ?_⟩
    exact hinj i (hmem k) hi ((hvalue k).trans x.2.2.symm)
  calc
    realFiberCount f S y = (F.encard : ℝ≥0∞) := rfl
    _ = (I.encard : ℝ≥0∞) := by rw [Set.encard_congr (Equiv.ofBijective e ⟨hei, hes⟩)]
    _ = ∑' _ : I, (1 : ℝ≥0∞) := (ENNReal.tsum_set_one I).symm
    _ = ∑' i : ℕ, I.indicator (fun _ => (1 : ℝ≥0∞)) i :=
      tsum_subtype I (fun _ : ℕ => (1 : ℝ≥0∞))
    _ = ∑' i, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y := by
      apply tsum_congr
      intro i
      simp only [Set.indicator, I, Set.mem_ofPred_eq]
/-- The one-dimensional area formula on a measurable set of regular
points. Its left side counts distinct inverse images. -/
theorem real_area_formula_regular (f d : ℝ → ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (hf : ∀ x ∈ S, HasStrictDerivAt f (d x) x) (hd : ∀ x ∈ S, d x ≠ 0) :
    (∫⁻ y : ℝ, realFiberCount f S y) = ∫⁻ x in S, ENNReal.ofReal |d x| := by
  classical
  obtain ⟨T, hTm, hdis, hcover, hinj⟩ := exists_injective_measurable_partition f S hS
    (fun x hx => exists_injective_open_of_strictDeriv f x (d x) (hf x hx) (hd x hx))
  have hsub (i : ℕ) : T i ⊆ S := by
    rw [← hcover]
    exact Set.subset_iUnion T i
  have hcont (i : ℕ) : ContinuousOn f (T i) :=
    fun x hx => (hf x (hsub i hx)).hasDerivAt.continuousAt.continuousWithinAt
  have himage (i : ℕ) : MeasurableSet (f '' T i) :=
    (hTm i).image_of_continuousOn_injOn (hcont i) (hinj i)
  have hpiece (i : ℕ) : volume (f '' T i) = ∫⁻ x in T i, ENNReal.ofReal |d x| := by
    simpa only [lintegral_one, Measure.restrict_apply_univ, mul_one] using
      (lintegral_image_eq_lintegral_abs_deriv_mul (hTm i)
        (fun x hx => (hf x (hsub i hx)).hasDerivAt.hasDerivWithinAt) (hinj i)
        (fun _ => (1 : ℝ≥0∞)))
  calc
    (∫⁻ y : ℝ, realFiberCount f S y) =
        ∫⁻ y : ℝ, ∑' i, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y := by
      apply lintegral_congr
      exact realFiberCount_eq_tsum f S T hdis hcover hinj
    _ = ∑' i, ∫⁻ y : ℝ, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y :=
      lintegral_tsum (fun i => (measurable_const.indicator (himage i)).aemeasurable)
    _ = ∑' i, volume (f '' T i) := by
      apply tsum_congr
      intro i
      simp [lintegral_indicator (himage i)]
    _ = ∑' i, ∫⁻ x in T i, ENNReal.ofReal |d x| := by simp only [hpiece]
    _ = ∫⁻ x in S, ENNReal.ofReal |d x| := by
      rw [← hcover, lintegral_iUnion hTm hdis]
theorem realFiberCount_measurable_regular (f d : ℝ → ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (hf : ∀ x ∈ S, HasStrictDerivAt f (d x) x) (hd : ∀ x ∈ S, d x ≠ 0) :
    Measurable (realFiberCount f S) := by
  classical
  obtain ⟨T, hTm, hdis, hcover, hinj⟩ := exists_injective_measurable_partition f S hS
    (fun x hx => exists_injective_open_of_strictDeriv f x (d x) (hf x hx) (hd x hx))
  have himage (i : ℕ) : MeasurableSet (f '' T i) := by
    apply (hTm i).image_of_continuousOn_injOn _ (hinj i)
    intro x hx
    have hxS : x ∈ S := hcover ▸ Set.mem_iUnion.mpr ⟨i, hx⟩
    exact (hf x hxS).hasDerivAt.continuousAt.continuousWithinAt
  have heq : realFiberCount f S =
      fun y => ∑' i, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y :=
    funext (realFiberCount_eq_tsum f S T hdis hcover hinj)
  rw [heq]
  exact Measurable.tsum (fun i => measurable_const.indicator (himage i))
/-- The real one-dimensional Sard statement needed for tangent slices. -/
theorem image_derivative_zero_null (f : ℝ → ℝ) (S : Set ℝ)
    (hf : ∀ x ∈ S, HasDerivAt f 0 x) : volume (f '' S) = 0 := by
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (fun x hx => (hf x hx).hasFDerivAt.hasFDerivWithinAt)
  intro x hx
  simp only [ContinuousLinearMap.det_toSpanSingleton]
/-- The real area formula also includes critical points. Their images
have measure zero; no assumption of finite or simple critical points is used. -/
theorem real_area_formula (f d : ℝ → ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (hdm : Measurable d) (hf : ∀ x ∈ S, HasStrictDerivAt f (d x) x) :
    (∫⁻ y : ℝ, realFiberCount f S y) = ∫⁻ x in S, ENNReal.ofReal |d x| := by
  classical
  let C : Set ℝ := {x | x ∈ S ∧ d x = 0}
  let G : Set ℝ := S \ C
  have hCm : MeasurableSet C := hS.inter (hdm (measurableSet_singleton 0))
  have hGm : MeasurableSet G := hS.diff hCm
  have hCnull : volume (f '' C) = 0 := by
    apply image_derivative_zero_null f C
    intro x hx
    simpa only [hx.2] using (hf x hx.1).hasDerivAt
  have hcount : (fun y => realFiberCount f S y) =ᵐ[volume]
      (fun y => realFiberCount f G y) := by
    filter_upwards [compl_mem_ae_iff.mpr hCnull] with y hy
    apply congrArg (fun A : Set ℝ => (A.encard : ℝ≥0∞))
    ext x
    constructor
    · rintro ⟨hx, heq⟩
      refine ⟨⟨hx, ?_⟩, heq⟩
      intro hxC
      exact hy ⟨x, hxC, heq⟩
    · rintro ⟨hx, heq⟩
      exact ⟨hx.1, heq⟩
  have hzero : (∫⁻ x in C, ENNReal.ofReal |d x|) = 0 := by
    apply setLIntegral_eq_zero hCm
    intro x hx
    simp [hx.2]
  rw [lintegral_congr_ae hcount, real_area_formula_regular f d G hGm
    (fun x hx => hf x hx.1) (fun x hx hdx => hx.2 ⟨hx.1, hdx⟩)]
  have hsplit : G ∪ C = S := by
    exact Set.sdiff_union_of_subset (fun x hx => hx.1)
  rw [← hsplit, lintegral_union hCm Set.disjoint_sdiff_left, hzero, add_zero]
theorem realFiberCount_aemeasurable (f d : ℝ → ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (hdm : Measurable d) (hf : ∀ x ∈ S, HasStrictDerivAt f (d x) x) :
    AEMeasurable (realFiberCount f S) volume := by
  classical
  let C : Set ℝ := {x | x ∈ S ∧ d x = 0}
  let G : Set ℝ := S \ C
  have hCm : MeasurableSet C := hS.inter (hdm (measurableSet_singleton 0))
  have hnull : volume (f '' C) = 0 := image_derivative_zero_null f C
    (fun x hx => by simpa only [hx.2] using (hf x hx.1).hasDerivAt)
  have hm := realFiberCount_measurable_regular f d G (hS.diff hCm)
    (fun x hx => hf x hx.1) (fun x hx hdx => hx.2 ⟨hx.1, hdx⟩)
  apply hm.aemeasurable.congr
  filter_upwards [compl_mem_ae_iff.mpr hnull] with y hy
  apply congrArg (fun A : Set ℝ => (A.encard : ℝ≥0∞))
  ext x
  constructor
  · rintro ⟨hx, hxy⟩
    exact ⟨hx.1, hxy⟩
  · rintro ⟨hx, hxy⟩
    exact ⟨⟨hx, fun hxC => hy ⟨x, hxC, hxy⟩⟩, hxy⟩
end EHP
end
end
-- ===== EHP.CircleLength =====
section
noncomputable section
open MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology
namespace EHP
/-- Geometric Hausdorff length of a circular arc, with no repeated endpoint. -/
theorem hausdorffMeasure_circleArc (a b : ℝ) (hwidth : b - a  <  2 * Real.pi) :
    μH[1] ((fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc a b) =
      ENNReal.ofReal (b - a) := by
  let S : Set ℂ := Complex.ofReal '' Set.Icc a b
  let f : ℂ → ℂ := fun z => Complex.exp (z * Complex.I)
  let df : ℂ → ℂ := fun z => Complex.exp (z * Complex.I) * Complex.I
  have hS : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have hmeasureS : μH[1] S = ENNReal.ofReal (b - a) := by
    rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, Real.volume_Icc]
  have hderiv : ∀ z, HasStrictDerivAt f (df z) z := by
    intro z
    simpa [f, df, mul_comm] using! ((hasStrictDerivAt_id z).mul_const Complex.I).cexp
  have hnorm : ∀ z ∈ S, (‖df z‖₊ : ℝ≥0∞) = 1 := by
    rintro z ⟨t, ht, rfl⟩
    simp [df, nnnorm_mul, Complex.nnnorm_exp_ofReal_mul_I]
  have hinj : Set.InjOn f S := by
    rintro z ⟨s, hs, rfl⟩ w ⟨t, ht, rfl⟩ heq
    have hdist : |s - t|  <  2 * Real.pi := by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have heq' : circleMap (0 : ℂ) 1 s = circleMap 0 1 t := by
      simpa [circleMap, f] using heq
    exact congrArg Complex.ofReal (eq_of_circleMap_eq one_ne_zero hdist heq')
  have h := hausdorffMeasure_image_eq_lintegral_deriv f df S hS
    (hmeasureS.trans_lt ENNReal.ofReal_lt_top) hinj (fun z _ => hderiv z)
    (fun z hz => by simp [df])
  rw [setLIntegral_congr_fun hS.measurableSet hnorm] at h
  simp only [lintegral_const, Measure.restrict_apply_univ, one_mul] at h
  rw [hmeasureS] at h
  have himage : f '' S = (fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc a b := by
    dsimp only [S]
    rw [Set.image_image]
  rwa [himage] at h
/-- This checks the geometric normalization of the length measure exactly. -/
theorem hausdorffMeasure_unitCircle :
    μH[1] (Metric.sphere (0 : ℂ) 1) = ENNReal.ofReal (2 * Real.pi) := by
  apply le_antisymm hausdorffMeasure_unitCircle_le
  have ht : Tendsto (fun r : ℝ => ENNReal.ofReal (2 * r)) (𝓝[<] Real.pi)
      (𝓝 (ENNReal.ofReal (2 * Real.pi))) :=
    ((ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)).tendsto _).mono_left
      nhdsWithin_le_nhds
  apply le_of_tendsto ht
  have hpositive : ∀ᶠ r : ℝ in 𝓝[<] Real.pi, 0  <  r :=
    (show ∀ᶠ r : ℝ in 𝓝 Real.pi, 0  <  r from Ioi_mem_nhds Real.pi_pos).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hpositive] with r hr hpos
  change r  <  Real.pi at hr
  have h := hausdorffMeasure_circleArc (-r) r (by linarith)
  rw [sub_neg_eq_add, ← two_mul] at h
  rw [← h]
  apply measure_mono
  rintro z ⟨t, ht, rfl⟩
  simp [Complex.norm_exp_ofReal_mul_I]
end EHP
end
end
-- ===== EHP.WeightedConformalLength =====
section
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
namespace EHP
/-- Pushing the pulled-back image length forward recovers exactly the
geometric length measure on the image. -/
theorem map_imageLengthMeasure (f : ℂ → ℂ) (S : Set ℂ) (hS : IsCompact S)
    (hf : ContinuousOn f S) (hinj : Set.InjOn f S) (hfm : Measurable f) :
    Measure.map f (imageLengthMeasure f S) = (μH[1] : Measure ℂ).restrict (f '' S) := by
  ext A hA
  rw [Measure.map_apply hfm hA,
    imageLengthMeasure_apply f S hS hf hinj (f ⁻¹' A) (hfm hA),
    Measure.restrict_apply hA]
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨hxA, hxS⟩, rfl⟩
    exact ⟨hxA, x, hxS, rfl⟩
  · rintro ⟨hyA, x, hxS, rfl⟩
    exact ⟨x, ⟨hyA, hxS⟩, rfl⟩
/-- Weighted arclength substitution for an injective conformal map on a
compact set. No regularity of the set itself is imposed. -/
theorem weighted_hausdorff_image (f df : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hfinite : μH[1] S  <  ⊤) (hinj : Set.InjOn f S)
    (hfm : Measurable f) (hdfc : ContinuousOn df S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ w in f '' S, g w ∂(μH[1] : Measure ℂ) =
      ∫⁻ z in S, (‖df z‖₊ : ℝ≥0∞) * g (f z) ∂(μH[1] : Measure ℂ) := by
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  rw [← map_imageLengthMeasure f S hS hf hinj hfm, lintegral_map hg hfm,
    imageLengthMeasure_eq_withDensity f df S hS hfinite hinj hderiv hdf]
  have hdmeas : AEMeasurable (fun z => (‖df z‖₊ : ℝ≥0∞))
      ((μH[1] : Measure ℂ).restrict S) := hdfc.enorm.aemeasurable hS.measurableSet
  exact lintegral_withDensity_eq_lintegral_mul₀ hdmeas ((hg.comp hfm).aemeasurable)
end EHP
end
end
-- ===== EHP.CircleIntegral =====
section
noncomputable section
open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology
namespace EHP
/-- Lebesgue measure of a real parameter interval is its geometric length
after the canonical embedding into the complex plane. -/
theorem map_ofReal_restrict (S : Set ℝ) :
    Measure.map Complex.ofReal (volume.restrict S) =
      (μH[1] : Measure ℂ).restrict (Complex.ofReal '' S) := by
  ext A hA
  rw [Measure.map_apply Complex.continuous_ofReal.measurable hA,
    Measure.restrict_apply (Complex.continuous_ofReal.measurable hA),
    Measure.restrict_apply hA, ← hausdorffMeasure_real]
  rw [← Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
  congr 1
  ext z
  constructor
  · rintro ⟨r, ⟨hrA, hrS⟩, rfl⟩
    exact ⟨hrA, r, hrS, rfl⟩
  · rintro ⟨hzA, r, hrS, rfl⟩
    exact ⟨r, ⟨hzA, hrS⟩, rfl⟩
/-- Arclength substitution on a circular arc shorter than one full turn. -/
theorem lintegral_circleArc (a b : ℝ) (hwidth : b - a  <  2 * Real.pi)
    (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ w in ((fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc a b),
      g w ∂(μH[1] : Measure ℂ) =
        ∫⁻ t in Set.Icc a b, g (Complex.exp (t * Complex.I)) := by
  let S : Set ℂ := Complex.ofReal '' Set.Icc a b
  let f : ℂ → ℂ := fun z => Complex.exp (z * Complex.I)
  let df : ℂ → ℂ := fun z => Complex.exp (z * Complex.I) * Complex.I
  have hS : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have hfinite : μH[1] S  <  ⊤ := by
    rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, Real.volume_Icc]
  have hderiv : ∀ z, HasStrictDerivAt f (df z) z := by
    intro z
    simpa [f, df, mul_comm] using! ((hasStrictDerivAt_id z).mul_const Complex.I).cexp
  have hnorm : ∀ z ∈ S, (‖df z‖₊ : ℝ≥0∞) = 1 := by
    rintro z ⟨t, ht, rfl⟩
    simp [df, nnnorm_mul, Complex.nnnorm_exp_ofReal_mul_I]
  have hinj : Set.InjOn f S := by
    rintro z ⟨s, hs, rfl⟩ w ⟨t, ht, rfl⟩ heq
    have hdist : |s - t|  <  2 * Real.pi := by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have heq' : circleMap (0 : ℂ) 1 s = circleMap 0 1 t := by
      simpa [circleMap, f] using heq
    exact congrArg Complex.ofReal (eq_of_circleMap_eq one_ne_zero hdist heq')
  have hfm : Measurable f := by fun_prop
  have hdfc : ContinuousOn df S := by fun_prop
  have h := weighted_hausdorff_image f df S hS hfinite hinj hfm hdfc
    (fun z _ => hderiv z) (fun z _ => by simp [df]) g hg
  have hsimp : ∫⁻ z in S, (‖df z‖₊ : ℝ≥0∞) * g (f z) ∂(μH[1] : Measure ℂ) =
      ∫⁻ z in S, g (f z) ∂(μH[1] : Measure ℂ) := by
    apply setLIntegral_congr_fun hS.measurableSet
    intro z hz
    simp [hnorm z hz]
  rw [hsimp, ← map_ofReal_restrict (Set.Icc a b)] at h
  have hmap : (∫⁻ z : ℂ, g (f z) ∂Measure.map Complex.ofReal
      (volume.restrict (Set.Icc a b))) =
      ∫⁻ t in Set.Icc a b, g (f (t : ℂ)) :=
    lintegral_map (show Measurable (fun z => g (f z)) from hg.comp hfm)
      Complex.continuous_ofReal.measurable
  rw [hmap] at h
  have himage : f '' S = (fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc a b := by
    dsimp only [S]
    rw [Set.image_image]
  rwa [himage] at h
/-- The common endpoints of the two semicircles are negligible for length. -/
theorem semicircles_inter_subset :
    ((fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc (-Real.pi) 0) ∩
      ((fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc 0 Real.pi) ⊆
        ({1, -1} : Set ℂ) := by
  rintro z ⟨⟨s, hs, rfl⟩, t, ht, heq⟩
  by_cases hdist : |s - t|  <  2 * Real.pi
  · have hst : s = t := eq_of_circleMap_eq (c := (0 : ℂ)) (by norm_num : (1 : ℝ) ≠ 0) hdist
      (by simpa [circleMap] using heq.symm)
    have hs0 : s = 0 := by linarith [hs.2, ht.1]
    simp [hs0]
  · have hsπ : s = -Real.pi := by
      rw [abs_of_nonpos (by linarith [hs.2, ht.1])] at hdist
      linarith [hs.1, ht.2]
    simp [hsπ, Complex.exp_neg, Complex.exp_pi_mul_I]
/-- Integration against geometric arclength on the entire unit circle.
The double occurrence of the endpoints in the real interval has measure zero. -/
theorem lintegral_unitCircle (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ w in sphere (0 : ℂ) 1, g w ∂(μH[1] : Measure ℂ) =
      ∫⁻ t in Set.Icc (-Real.pi) Real.pi, g (Complex.exp (t * Complex.I)) := by
  let : NullSingletonClass (μH[1] : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  let c : ℝ → ℂ := fun t => Complex.exp (t * Complex.I)
  have hc : Continuous c := by fun_prop
  have hfull : c '' Set.Icc (-Real.pi) Real.pi = sphere 0 1 := by
    apply Set.Subset.antisymm
    · rintro z ⟨t, ht, rfl⟩
      simp [c]
    · rw [← Complex.image_exp_Ioc_eq_sphere]
      exact Set.image_mono Set.Ioc_subset_Icc_self
  have hsplit : c '' Set.Icc (-Real.pi) Real.pi =
      c '' Set.Icc (-Real.pi) 0 ∪ c '' Set.Icc 0 Real.pi := by
    rw [← Set.image_union, Set.Icc_union_Icc_eq_Icc (by linarith [Real.pi_pos])
      Real.pi_pos.le]
  have hdis : AEDisjoint (μH[1] : Measure ℂ)
      (c '' Set.Icc (-Real.pi) 0) (c '' Set.Icc 0 Real.pi) :=
    measure_mono_null semicircles_inter_subset (Set.toFinite ({1, -1} : Set ℂ) |>.measure_zero _)
  rw [← hfull, hsplit, Measure.restrict_union₀ hdis
    (isCompact_Icc.image hc).measurableSet.nullMeasurableSet, lintegral_add_measure]
  rw [lintegral_circleArc _ _ (by linarith [Real.pi_pos]) g hg,
    lintegral_circleArc _ _ (by linarith [Real.pi_pos]) g hg]
  have hdisR : AEDisjoint (volume : Measure ℝ)
      (Set.Icc (-Real.pi) 0) (Set.Icc 0 Real.pi) := by
    apply measure_mono_null (t := {0})
    · intro x hx
      exact Set.mem_singleton_iff.mpr (le_antisymm hx.1.2 hx.2.1)
    · exact measure_singleton 0
  rw [← lintegral_add_measure, ← Measure.restrict_union₀ hdisR
    measurableSet_Icc.nullMeasurableSet,
    Set.Icc_union_Icc_eq_Icc (by linarith [Real.pi_pos]) Real.pi_pos.le]
/-- Angular integral representation, with distinct inverse points in each fiber. -/
theorem length_eq_inverseSpeed_angle (p : ℂ[X]) (hn : 0  <  p.natDegree) :
    length p = ∫⁻ t in Set.Icc (-Real.pi) Real.pi,
      inverseSpeed p (Complex.exp (t * Complex.I)) := by
  rw [length_eq_inverseSpeed_circle p hn]
  exact lintegral_unitCircle _ (inverseSpeed_measurable p hn)
end EHP
end
end
-- ===== EHP.ProjectionAverage =====
section
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem integral_abs_sin_pi : (∫ θ in (0 : ℝ)..Real.pi, |Real.sin θ|) = 2 := by
  have heq : (∫ θ in (0 : ℝ)..Real.pi, |Real.sin θ|) =
      ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    exact abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hθ)
  rw [heq, integral_sin]
  norm_num
theorem integral_abs_sin_sub (a : ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi, |Real.sin (a - θ)|) = 2 := by
  have hper : Function.Periodic (fun θ : ℝ => |Real.sin θ|) Real.pi := by
    intro θ
    simp [Real.sin_add_pi]
  rw [intervalIntegral.integral_comp_sub_left (fun θ : ℝ => |Real.sin θ|) a]
  have h := hper.intervalIntegral_add_eq (a - Real.pi) 0
  simpa only [sub_add_cancel, sub_zero, zero_add, integral_abs_sin_pi] using h
/-- Averaging the absolute normal component of a vector over unoriented
line directions gives twice its Euclidean norm. -/
theorem integral_absolute_normal_projection (v : ℂ) :
    (∫ θ in (0 : ℝ)..Real.pi,
      |(Complex.exp (-(θ : ℂ) * Complex.I) * v).im|) = 2 * ‖v‖ := by
  have heq (θ : ℝ) : |(Complex.exp (-(θ : ℂ) * Complex.I) * v).im| =
      ‖v‖ * |Real.sin (v.arg - θ)| := by
    have hc : Complex.exp (-(θ : ℂ) * Complex.I) * v =
        (‖v‖ : ℂ) * Complex.exp (((v.arg - θ : ℝ) : ℂ) * Complex.I) := by
      calc
        Complex.exp (-(θ : ℂ) * Complex.I) * v =
            Complex.exp (-(θ : ℂ) * Complex.I) *
              ((‖v‖ : ℂ) * Complex.exp ((v.arg : ℂ) * Complex.I)) :=
          congrArg _ (Complex.norm_mul_exp_arg_mul_I v).symm
        _ = (‖v‖ : ℂ) * (Complex.exp (-(θ : ℂ) * Complex.I) *
              Complex.exp ((v.arg : ℂ) * Complex.I)) := by ring
        _ = _ := by
          rw [← Complex.exp_add]
          congr 2
          push_cast
          ring
    rw [hc]
    simp [Complex.mul_im, Complex.exp_im, abs_mul, abs_of_nonneg (norm_nonneg v)]
  simp_rw [heq]
  rw [intervalIntegral.integral_const_mul, integral_abs_sin_sub]
  ring
/-- The same normalization in nonnegative-integral form, for use with
Tonelli's theorem. -/
theorem lintegral_absolute_normal_projection (v : ℂ) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi,
      ENNReal.ofReal |(Complex.exp (-(θ : ℂ) * Complex.I) * v).im|) =
        2 * (‖v‖₊ : ℝ≥0∞) := by
  have hc : Continuous (fun θ : ℝ => |(Complex.exp (-(θ : ℂ) * Complex.I) * v).im|) := by
    fun_prop
  have hi : IntegrableOn (fun θ : ℝ => |(Complex.exp (-(θ : ℂ) * Complex.I) * v).im|)
      (Set.Icc (0 : ℝ) Real.pi) volume := hc.continuousOn.integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun _ => abs_nonneg _)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_absolute_normal_projection, ENNReal.ofReal_mul (by norm_num)]
  simp [enorm_eq_nnnorm]
end EHP
end
end
-- ===== EHP.Normalization =====
section
noncomputable section
open Polynomial
namespace EHP
def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree - 1) = 0
theorem isCentered_iff_sum_roots (p : ℂ[X]) (hp : p.Monic) (hn : 0  <  p.natDegree) :
    IsCentered p ↔ p.roots.sum = 0 := by
  rw [IsCentered, ← nextCoeff_of_natDegree_pos hn,
    (IsAlgClosed.splits p).nextCoeff_eq_neg_sum_roots_of_monic hp, neg_eq_zero]
theorem monic_comp_translate (p : ℂ[X]) (hp : p.Monic) (a : ℂ) :
    (p.comp (X + C a)).Monic := by
  change (p.comp (X + C a)).leadingCoeff = 1
  rw [← taylor_apply, leadingCoeff_taylor]
  exact hp
theorem natDegree_comp_translate (p : ℂ[X]) (a : ℂ) :
    (p.comp (X + C a)).natDegree = p.natDegree := by
  rw [← taylor_apply, natDegree_taylor]
theorem nextCoeff_comp_translate (p : ℂ[X]) (hp : p.Monic) (a : ℂ) :
    (p.comp (X + C a)).nextCoeff = p.nextCoeff + p.natDegree * a := by
  have hr : (p.comp (X + C a)).roots = p.roots.map (fun z => z - a) := by
    simpa using roots_comp_C_mul_X_add_C p 1 a isUnit_one
  rw [(IsAlgClosed.splits _).nextCoeff_eq_neg_sum_roots_of_monic
    (monic_comp_translate p hp a), hr,
    (IsAlgClosed.splits p).nextCoeff_eq_neg_sum_roots_of_monic hp]
  simp only [Multiset.sum_map_sub, Multiset.map_id', Multiset.map_const',
    Multiset.sum_replicate, nsmul_eq_mul]
  rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots]
  ring
/-- The translation used to center a monic polynomial. -/
def centeringShift (p : ℂ[X]) : ℂ := -p.nextCoeff / p.natDegree
def centeredPolynomial (p : ℂ[X]) : ℂ[X] := p.comp (X + C (centeringShift p))
/-- Centering is a translation, preserves the degree and monicity, and
preserves the geometric length exactly. -/
theorem centeredPolynomial_spec (p : ℂ[X]) (hp : p.Monic) (hn : 0  <  p.natDegree) :
    (centeredPolynomial p).Monic ∧
      (centeredPolynomial p).natDegree = p.natDegree ∧
      IsCentered (centeredPolynomial p) ∧
      length (centeredPolynomial p) = length p := by
  have hn₀ : (p.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨monic_comp_translate p hp _, natDegree_comp_translate p _, ?_,
    length_comp_translate p _⟩
  unfold IsCentered
  rw [← nextCoeff_of_natDegree_pos (by simpa [centeredPolynomial,
    natDegree_comp_translate] using hn)]
  rw [centeredPolynomial, nextCoeff_comp_translate p hp, centeringShift]
  field_simp
  ring
end EHP
end
end
-- ===== EHP.ExteriorCoordinate =====
section
noncomputable section
open Polynomial Filter
open scoped Topology
namespace EHP
/-- The reciprocal coordinate at infinity. Near zero its denominator is
the root of the reversed monic polynomial that is close to one. -/
def reciprocalCoordinate (p : ℂ[X]) (t : ℂ) : ℂ :=
  t / (p.reverse.eval t) ^ ((p.natDegree : ℂ)⁻¹)
theorem reverse_eval_zero (p : ℂ[X]) (hp : p.Monic) : p.reverse.eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse, hp.leadingCoeff]
theorem reciprocalCoordinate_zero (p : ℂ[X]) : reciprocalCoordinate p 0 = 0 := by
  simp [reciprocalCoordinate]
theorem reciprocalCoordinate_hasStrictDerivAt (p : ℂ[X]) (hp : p.Monic) :
    HasStrictDerivAt (reciprocalCoordinate p) 1 0 := by
  have hroot := (p.reverse.hasStrictDerivAt 0).cpow_const
    (c := (p.natDegree : ℂ)⁻¹) (by simp [reverse_eval_zero p hp, Complex.slitPlane])
  simpa [reciprocalCoordinate, reverse_eval_zero p hp] using!
    (hasStrictDerivAt_id (0 : ℂ)).div hroot (by simp [reverse_eval_zero p hp])
theorem reciprocalCoordinate_analyticAt (p : ℂ[X]) (hp : p.Monic) :
    AnalyticAt ℂ (reciprocalCoordinate p) 0 := by
  have hpoly : AnalyticAt ℂ p.reverse.eval 0 :=
    AnalyticOnNhd.eval_polynomial p.reverse 0 (Set.mem_univ _)
  exact analyticAt_id.div
    (hpoly.cpow analyticAt_const (by simp [reverse_eval_zero p hp, Complex.slitPlane]))
    (by simp [reverse_eval_zero p hp])
theorem reverse_eval_inverse (p : ℂ[X]) (t : ℂ) (ht : t ≠ 0) :
    p.reverse.eval t * t⁻¹ ^ p.natDegree = p.eval t⁻¹ := by
  let : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero ht)
  simpa using p.eval₂_reverse_mul_pow (RingHom.id ℂ) t⁻¹
/-- The local coordinate converts the polynomial at infinity into a power.
This is an exact identity, not just a leading-term asymptotic. -/
theorem reciprocalCoordinate_power (p : ℂ[X]) (hn : 0  <  p.natDegree)
    (t : ℂ) (ht : t ≠ 0) :
    p.eval t⁻¹ = (reciprocalCoordinate p t)⁻¹ ^ p.natDegree := by
  rw [reciprocalCoordinate, inv_div, div_pow,
    Complex.cpow_nat_inv_pow _ hn.ne', ← reverse_eval_inverse p t ht]
  rw [div_eq_mul_inv, inv_pow]
/-- A normalized analytic inverse in the reciprocal variable. It is
constructed by the inverse function theorem, without assuming an exterior
uniformization or a polynomial inverse branch. -/
theorem exists_inverse_reciprocalCoordinate (p : ℂ[X]) (hp : p.Monic) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧ HasStrictDerivAt g 1 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℂ), reciprocalCoordinate p (g t) = t) ∧
      (∀ᶠ t in 𝓝 (0 : ℂ), g (reciprocalCoordinate p t) = t) := by
  have ha := reciprocalCoordinate_analyticAt p hp
  have hd := reciprocalCoordinate_hasStrictDerivAt p hp
  have hdval : deriv (reciprocalCoordinate p) 0 = 1 := hd.hasDerivAt.deriv
  have hdn : deriv (reciprocalCoordinate p) 0 ≠ 0 := by rw [hdval]; exact one_ne_zero
  let g := ha.hasStrictDerivAt.localInverse _ _ _ hdn
  have hg0 : g (reciprocalCoordinate p 0) = 0 :=
    HasStrictFDerivAt.localInverse_apply_image ..
  have hga : AnalyticAt ℂ g 0 := by
    simpa [reciprocalCoordinate_zero] using ha.analyticAt_localInverse hdn
  have hgd : HasStrictDerivAt g 1 0 := by
    simpa [hdval, reciprocalCoordinate_zero] using ha.hasStrictDerivAt.to_localInverse hdn
  refine ⟨g, hga, ?_, hgd, ?_, ?_⟩
  · simpa [reciprocalCoordinate_zero] using hg0
  · simpa [reciprocalCoordinate_zero] using ha.hasStrictDerivAt.eventually_right_inverse hdn
  · exact ha.hasStrictDerivAt.eventually_left_inverse hdn
/-- The analytic multiplier of the normalized inverse near infinity.
The coefficient of its linear term is retained explicitly. -/
theorem exists_inverse_multiplier (p : ℂ[X]) (hp : p.Monic)
    (hn : 0  <  p.natDegree) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B 0 ∧ B 0 = 1 ∧
      HasStrictDerivAt B (-(p.nextCoeff / p.natDegree)) 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℂ), t ≠ 0 →
        p.eval (t⁻¹ * B t) = t⁻¹ ^ p.natDegree) := by
  obtain ⟨g, hga, hg0, hgd, hright, hleft⟩ := exists_inverse_reciprocalCoordinate p hp
  let r : ℂ → ℂ := fun t => (p.reverse.eval (g t)) ^ ((p.natDegree : ℂ)⁻¹)
  let B : ℂ → ℂ := fun t => (r t)⁻¹
  have hr0 : r 0 = 1 := by simp [r, hg0, reverse_eval_zero p hp]
  have hqa : AnalyticAt ℂ (fun t => p.reverse.eval (g t)) 0 :=
    (AnalyticOnNhd.eval_polynomial p.reverse (g 0) (Set.mem_univ _)).comp hga
  have hra : AnalyticAt ℂ r 0 := hqa.cpow analyticAt_const
    (by simp [hg0, reverse_eval_zero p hp, Complex.slitPlane])
  have hba : AnalyticAt ℂ B 0 := hra.inv (by rw [hr0]; exact one_ne_zero)
  have hqderiv : p.reverse.derivative.eval 0 = p.nextCoeff := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]
    simp [coeff_one_reverse]
  have hrderiv : HasStrictDerivAt r (p.nextCoeff / p.natDegree) 0 := by
    have h := ((p.reverse.hasStrictDerivAt (g 0)).comp 0 hgd).cpow_const
      (c := (p.natDegree : ℂ)⁻¹)
      (by simp [hg0, reverse_eval_zero p hp, Complex.slitPlane])
    simpa [r, hg0, reverse_eval_zero p hp, hqderiv, div_eq_mul_inv, mul_comm] using! h
  have hbderiv : HasStrictDerivAt B (-(p.nextCoeff / p.natDegree)) 0 := by
    simpa [B, hr0, Pi.div_apply, one_div] using!
      (hasStrictDerivAt_const (0 : ℂ) (1 : ℂ)).fun_div hrderiv
        (by rw [hr0]; exact one_ne_zero)
  refine ⟨B, hba, by simp [B, hr0], hbderiv, ?_⟩
  have hrnonzero : ∀ᶠ t in 𝓝 (0 : ℂ), r t ≠ 0 :=
    hra.continuousAt.eventually_ne (by rw [hr0]; exact one_ne_zero)
  filter_upwards [hright, hrnonzero] with t ht hr ht0
  have hg : g t ≠ 0 := by
    intro hgz
    rw [hgz, reciprocalCoordinate_zero] at ht
    exact ht0 ht.symm
  have hgt : g t / r t = t := ht
  have hgt' : t⁻¹ * B t = (g t)⁻¹ := by
    dsimp [B]
    calc
      t⁻¹ * (r t)⁻¹ = (g t / r t)⁻¹ * (r t)⁻¹ := congrArg (fun z : ℂ => z⁻¹ * (r t)⁻¹) hgt.symm
      _ = (g t)⁻¹ := by rw [inv_div]; field_simp
  rw [hgt', reciprocalCoordinate_power p hn (g t) hg, ht]
/-- Centering removes the constant term of the exterior inverse. This
analytic remainder identity implies f(w)=w+O(1/w) near infinity. -/
theorem exists_centered_inverse_remainder (p : ℂ[X]) (hp : p.Monic)
    (hn : 0  <  p.natDegree) (hcenter : IsCentered p) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℂ), t ≠ 0 →
        p.eval (t⁻¹ + t * A t) = t⁻¹ ^ p.natDegree) := by
  obtain ⟨B, hBa, hB0, hBd, hpower⟩ := exists_inverse_multiplier p hp hn
  have hnext : p.nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos hn]
    exact hcenter
  have hBderiv : deriv B 0 = 0 := by
    rw [hBd.hasDerivAt.deriv, hnext]
    simp
  obtain ⟨A, hAa, hA⟩ := hBa.exists_eventuallyEq_sum_add_pow_mul 2
  refine ⟨A, hAa, ?_⟩
  filter_upwards [hpower, hA] with t ht hBt ht0
  have hexp : B t = 1 + t ^ 2 * A t := by
    simpa [Finset.sum_range_succ, iteratedDeriv_one, hB0, hBderiv] using hBt
  have harg : t⁻¹ * B t = t⁻¹ + t * A t := by
    rw [hexp]
    field_simp
  rw [← harg]
  exact ht ht0
end EHP
end
end
-- ===== EHP.ExteriorGerm =====
section
noncomputable section
open Polynomial Filter Metric Asymptotics
open scoped Topology
namespace EHP
def inverseFromRemainder (A : ℂ → ℂ) (w : ℂ) : ℂ :=
  w + w⁻¹ * A w⁻¹
theorem inverseFromRemainder_analyticAt (A : ℂ → ℂ) (w : ℂ) (hw : w ≠ 0)
    (hA : AnalyticAt ℂ A w⁻¹) : AnalyticAt ℂ (inverseFromRemainder A) w := by
  have hi : AnalyticAt ℂ (fun w : ℂ => w⁻¹) w := analyticAt_id.inv hw
  exact analyticAt_id.add (hi.mul (hA.comp hi))
theorem inverseFromRemainder_hasStrictDerivAt (A : ℂ → ℂ) (w : ℂ) (hw : w ≠ 0)
    (hA : AnalyticAt ℂ A w⁻¹) :
    HasStrictDerivAt (inverseFromRemainder A)
      (1 + (w⁻¹)^2 * (-(A w⁻¹ + w⁻¹ * deriv A w⁻¹))) w := by
  have hi := hasStrictDerivAt_inv hw
  convert! (hasStrictDerivAt_id w).add (hi.mul (hA.hasStrictDerivAt.comp w hi)) using 1
  simp only [inv_pow, Function.comp_apply]
  ring
theorem inverseFromRemainder_injective_at_infinity (A : ℂ → ℂ)
    (hA : AnalyticAt ℂ A 0) :
    ∃ R : ℝ, 0  <  R ∧ Set.InjOn (inverseFromRemainder A) {w | R ≤ ‖w‖} := by
  let G : ℂ → ℂ := fun t => t / (1 + t ^ 2 * A t)
  have hG : HasStrictDerivAt G 1 0 := by
    simpa [G] using! (hasStrictDerivAt_id (0 : ℂ)).fun_div
      ((hasStrictDerivAt_const (0 : ℂ) (1 : ℂ)).add
        (((hasStrictDerivAt_id (0 : ℂ)).pow 2).mul hA.hasStrictDerivAt)) (by simp)
  let H := hG.localInverse G 1 0 one_ne_zero
  have hleft : ∀ᶠ t in 𝓝 (0 : ℂ), H (G t) = t := hG.eventually_left_inverse one_ne_zero
  have hi : Tendsto (fun w : ℂ => w⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
  obtain ⟨R, _, hR⟩ := hasBasis_cobounded_norm.mem_iff.mp (hi.eventually hleft)
  refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro w hw v hv heq
  change max R 1 ≤ ‖w‖ at hw
  change max R 1 ≤ ‖v‖ at hv
  have hw0 : w ≠ 0 := by
    intro h
    simp only [h, norm_zero] at hw
    linarith [le_max_right R 1]
  have hv0 : v ≠ 0 := by
    intro h
    simp only [h, norm_zero] at hv
    linarith [le_max_right R 1]
  have hfactor (z : ℂ) (hz : z ≠ 0) :
      inverseFromRemainder A z = z * (1 + (z⁻¹)^2 * A z⁻¹) := by
    dsimp only [inverseFromRemainder]
    field_simp
  have hGinv (z : ℂ) (hz : z ≠ 0) :
      G z⁻¹ = (inverseFromRemainder A z)⁻¹ := by
    rw [hfactor z hz, mul_inv_rev]
    simp only [G, div_eq_mul_inv, mul_comm]
  apply inv_injective
  calc
    w⁻¹ = H (G w⁻¹) := (hR ((le_max_left R 1).trans hw)).symm
    _ = H (G v⁻¹) := by rw [hGinv w hw0, hGinv v hv0, heq]
    _ = v⁻¹ := hR ((le_max_left R 1).trans hv)
/-- Both asymptotic estimates are uniform in direction; the filter is the
complement of bounded subsets of the complex plane. -/
theorem inverseFromRemainder_asymptotics (A : ℂ → ℂ) (hA : AnalyticAt ℂ A 0) :
    (fun w => inverseFromRemainder A w - w) =O[Bornology.cobounded ℂ] (fun w : ℂ => w⁻¹) ∧
    (fun w => deriv (inverseFromRemainder A) w - 1) =O[Bornology.cobounded ℂ]
      (fun w : ℂ => (w⁻¹)^2) := by
  have hi : Tendsto (fun w : ℂ => w⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
  have hAa := hA.continuousAt.tendsto.comp hi
  have hAd := hA.deriv.continuousAt.tendsto.comp hi
  constructor
  · have h := (isBigO_refl (fun w : ℂ => w⁻¹) (Bornology.cobounded ℂ)).mul (hAa.isBigO_one ℂ)
    simpa [inverseFromRemainder] using h
  · have hc : Tendsto (fun w : ℂ => -(A w⁻¹ + w⁻¹ * deriv A w⁻¹))
        (Bornology.cobounded ℂ) (𝓝 (-A 0)) := by
      simpa using (hAa.add (hi.mul hAd)).neg
    have h := (isBigO_refl (fun w : ℂ => (w⁻¹)^2) (Bornology.cobounded ℂ)).mul
      (hc.isBigO_one ℂ)
    have heq : (fun w => deriv (inverseFromRemainder A) w - 1) =ᶠ[Bornology.cobounded ℂ]
        (fun w => (w⁻¹)^2 * (-(A w⁻¹ + w⁻¹ * deriv A w⁻¹))) := by
      have hne : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, w ≠ 0 :=
        eventually_ne_of_tendsto_norm_atTop tendsto_norm_cobounded_atTop 0
      filter_upwards [hi.eventually hA.eventually_analyticAt, hne] with w hw hzero
      rw [(inverseFromRemainder_hasStrictDerivAt A w hzero hw).hasDerivAt.deriv]
      ring
    exact (h.congr' heq.symm (Filter.Eventually.of_forall fun w => mul_one _))
/-- An actual centered inverse near infinity, with the derivative error
needed to integrate the unbounded ends of an inverse line. -/
theorem exists_centered_exterior_inverse (p : ℂ[X]) (hp : p.Monic)
    (hn : 0  <  p.natDegree) (hcenter : IsCentered p) :
    ∃ f : ℂ → ℂ,
      (∃ R : ℝ, 0  <  R ∧ Set.InjOn f {w | R ≤ ‖w‖}) ∧
      (∀ᶠ w in Bornology.cobounded ℂ, p.eval (f w) = w ^ p.natDegree) ∧
      (∀ᶠ w in Bornology.cobounded ℂ, AnalyticAt ℂ f w) ∧
      (fun w => f w - w) =O[Bornology.cobounded ℂ] (fun w : ℂ => w⁻¹) ∧
      (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2) := by
  obtain ⟨A, hA, hpower⟩ := exists_centered_inverse_remainder p hp hn hcenter
  have hi : Tendsto (fun w : ℂ => w⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
  have hne : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, w ≠ 0 :=
    eventually_ne_of_tendsto_norm_atTop tendsto_norm_cobounded_atTop 0
  refine ⟨inverseFromRemainder A, inverseFromRemainder_injective_at_infinity A hA,
    ?_, ?_, (inverseFromRemainder_asymptotics A hA).1,
    (inverseFromRemainder_asymptotics A hA).2⟩
  · filter_upwards [hi.eventually hpower, hne] with w hw hw0
    simpa [inverseFromRemainder] using hw (inv_ne_zero hw0)
  · filter_upwards [hi.eventually hA.eventually_analyticAt, hne] with w hw hw0
    exact inverseFromRemainder_analyticAt A w hw0 hw
end EHP
end
end
-- ===== EHP.PowerLine =====
section
noncomputable section
open Polynomial MeasureTheory Metric
open scoped ENNReal NNReal
namespace EHP
theorem im_eq_zero_iff_sq_eq_norm_sq (z : ℂ) :
    z.im = 0 ↔ z ^ 2 = (‖z‖ : ℂ) ^ 2 := by
  have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    nlinarith [Complex.sq_norm_sub_sq_re z]
  constructor
  · intro hz
    apply Complex.ext
    · simp only [pow_two, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, hz]
      nlinarith
    · simp [pow_two, hz]
  · intro hz
    have hr := congrArg Complex.re hz
    simp only [pow_two, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero] at hr
    nlinarith [sq_nonneg z.im]
def radialSegment (u : ℂ) (R : ℝ) : Set ℂ :=
  (fun r : ℝ => u * (r : ℂ)) '' Set.Icc 0 R
theorem radialSegment_length (u : ℂ) (hu : ‖u‖ = 1) (R : ℝ) :
    μH[1] (radialSegment u R) = ENNReal.ofReal R := by
  have hi : Isometry (fun r : ℝ => u * (r : ℂ)) := by
    apply isometry_iff_dist_eq.mpr
    intro r s
    simp only [dist_eq_norm, ← mul_sub, ← Complex.ofReal_sub, norm_mul, hu, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
  rw [radialSegment, hi.hausdorffMeasure_image (Or.inl (by norm_num))]
  simp [hausdorffMeasure_real, Real.volume_Icc]
theorem radialSegments_inter_subset_zero (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : u ≠ v) (R : ℝ) : radialSegment u R ∩ radialSegment v R ⊆ {0} := by
  rintro z ⟨⟨r, hr, rfl⟩, s, hs, heq⟩
  have hrs : s = r := by
    have h := congrArg norm heq
    simpa [norm_mul, hu, hv, abs_of_nonneg hr.1, abs_of_nonneg hs.1] using h
  subst s
  by_cases hr0 : r = 0
  · simp [hr0]
  · exfalso
    exact huv ((mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hr0) heq).symm)
/-- The target truncation for a power map equals a union of its 2n radial
segments. This uses the target segment, not a different source cutoff. -/
theorem power_line_truncation_eq (n : ℕ) (hn : 0  <  n) (R : ℝ) (hR : 0 ≤ R) :
    (fun z : ℂ => z ^ n) ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ n)) (R ^ n)) =
      ⋃ u ∈ nthRootsFinset (2 * n) (1 : ℂ), radialSegment u R := by
  have hn2 : 0  <  2 * n := by omega
  ext z
  constructor
  · rintro ⟨t, ht, hzt⟩
    change (t : ℂ) = z ^ n at hzt
    by_cases hz0 : z = 0
    · subst z
      refine Set.mem_iUnion.mpr ⟨1, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
      · simp [mem_nthRootsFinset hn2]
      · exact ⟨0, ⟨le_rfl, hR⟩, by simp⟩
    · have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
      have him : (z ^ n).im = 0 := by rw [← hzt]; simp
      have hsq := (im_eq_zero_iff_sq_eq_norm_sq (z ^ n)).mp him
      have hu : (z / (‖z‖ : ℂ)) ^ (2 * n) = 1 := by
        rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hnz))]
        simpa only [norm_pow, Complex.ofReal_pow, pow_mul, Nat.mul_comm] using hsq
      have hbound : ‖z‖ ≤ R := by
        apply le_of_pow_le_pow_left₀ hn.ne' hR
        have hnorm : ‖z‖ ^ n = |t| := by
          simpa only [norm_pow, Complex.norm_real, Real.norm_eq_abs] using congrArg norm hzt.symm
        rw [hnorm]
        exact abs_le.mpr ht
      refine Set.mem_iUnion.mpr ⟨z / (‖z‖ : ℂ),
        Set.mem_iUnion.mpr ⟨(mem_nthRootsFinset hn2 1).mpr hu,
          ‖z‖, ⟨norm_nonneg _, hbound⟩, ?_⟩⟩
      exact div_mul_cancel₀ z (Complex.ofReal_ne_zero.mpr hnz)
  · intro hz
    obtain ⟨u, hu, r, hr, rfl⟩ := Set.mem_iUnion.mp hz |>.imp fun u h => Set.mem_iUnion.mp h
    have hupow : u ^ (2 * n) = 1 := (mem_nthRootsFinset hn2 1).mp hu
    have hunorm : ‖u‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hupow hn2.ne'
    have hreal : (u ^ n).im = 0 := by
      apply (im_eq_zero_iff_sq_eq_norm_sq _).mpr
      simpa [norm_pow, hunorm, ← pow_mul, Nat.mul_comm] using hupow
    have him : ((u * (r : ℂ)) ^ n).im = 0 := by
      simp [mul_pow, Complex.mul_im, ← Complex.ofReal_pow, hreal]
    refine ⟨((u * (r : ℂ)) ^ n).re, ?_, Complex.ext (by simp) (by simpa using him.symm)⟩
    apply abs_le.mp
    calc
      |((u * (r : ℂ)) ^ n).re| ≤ ‖(u * (r : ℂ)) ^ n‖ := Complex.abs_re_le_norm _
      _ = r ^ n := by simp [norm_pow, hunorm, abs_of_nonneg hr.1]
      _ ≤ R ^ n := pow_le_pow_left₀ hr.1 hr.2 n
/-- Exact normalization of the truncated power-map inverse line. -/
theorem power_line_truncation_length (n : ℕ) (hn : 0  <  n) (R : ℝ) (hR : 0 ≤ R) :
    μH[1] ((fun z : ℂ => z ^ n) ⁻¹'
      (Complex.ofReal '' Set.Icc (-(R ^ n)) (R ^ n))) =
        ENNReal.ofReal ((2 : ℝ) * n * R) := by
  classical
  let : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  have hn2 : 0  <  2 * n := by omega
  have hunit (u : ℂ) (hu : u ∈ nthRootsFinset (2 * n) (1 : ℂ)) : ‖u‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
  rw [power_line_truncation_eq n hn R hR]
  rw [measure_biUnion_finset₀]
  · calc
      ∑ u ∈ nthRootsFinset (2 * n) (1 : ℂ), μH[1] (radialSegment u R)
          = ∑ _u ∈ nthRootsFinset (2 * n) (1 : ℂ), ENNReal.ofReal R := by
              apply Finset.sum_congr rfl
              intro u hu
              exact radialSegment_length u (hunit u hu) R
      _ = (2 * n) • ENNReal.ofReal R := by
        rw [Finset.sum_const, (Complex.isPrimitiveRoot_exp (2 * n) hn2.ne').card_nthRootsFinset]
      _ = ENNReal.ofReal ((2 : ℝ) * n * R) := by
        rw [nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
        simp
  · intro u hu v hv huv
    exact measure_mono_null (radialSegments_inter_subset_zero u v (hunit u hu) (hunit v hv) huv R)
      (measure_singleton 0)
  · intro u hu
    apply MeasurableSet.nullMeasurableSet
    exact (isCompact_Icc.image (continuous_const.mul Complex.continuous_ofReal)).measurableSet
end EHP
end
end
-- ===== EHP.ExteriorSheets =====
section
noncomputable section
open Polynomial Filter Metric
open scoped Topology
namespace EHP
/-- A normalized inverse near infinity accounts for every point in each
large fiber. There is no omitted-sheet assumption. -/
theorem exterior_inverse_fiber (p : ℂ[X]) (hn : 0  <  p.natDegree)
    (f : ℂ → ℂ) (R : ℝ) (hR : 0  <  R)
    (hinj : Set.InjOn f {w | R ≤ ‖w‖})
    (hpower : ∀ w, R ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree)
    (w : ℂ) (hw : R ≤ ‖w‖) :
    {z : ℂ | p.eval z = w ^ p.natDegree} =
      (fun u => f (u * w)) '' (nthRootsFinset p.natDegree (1 : ℂ) : Set ℂ) := by
  classical
  let U := nthRootsFinset p.natDegree (1 : ℂ)
  let S := U.image (fun u => f (u * w))
  have hw0 : w ≠ 0 := norm_pos_iff.mp (hR.trans_le hw)
  have hunit (u : ℂ) (hu : u ∈ U) : ‖u‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn 1).mp hu) hn.ne'
  have hbound (u : ℂ) (hu : u ∈ U) : R ≤ ‖u * w‖ := by
    simpa [norm_mul, hunit u hu] using hw
  have hcard : S.card = p.natDegree := by
    rw [Finset.card_image_of_injOn]
    · exact (Complex.isPrimitiveRoot_exp p.natDegree hn.ne').card_nthRootsFinset
    · intro u hu v hv heq
      exact mul_right_cancel₀ hw0 (hinj (hbound u hu) (hbound v hv) heq)
  have hroots : (p - C (w ^ p.natDegree)).roots = S.val := by
    apply roots_eq_of_natDegree_le_card_of_ne_zero
    · intro z hz
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
      rw [eval_sub, eval_C, hpower _ (hbound u hu), mul_pow,
        (mem_nthRootsFinset hn 1).mp hu, one_mul, sub_self]
    · rw [natDegree_sub_C, hcard]
    · exact fiber_polynomial_ne_zero p hn _
  ext z
  have hmem : (p.eval z = w ^ p.natDegree) ↔ z ∈ (p - C (w ^ p.natDegree)).roots := by
    rw [mem_roots (fiber_polynomial_ne_zero p hn _)]
    simp only [IsRoot, eval_sub, eval_C, sub_eq_zero]
  change (p.eval z = w ^ p.natDegree) ↔ _
  rw [hmem, hroots]
  simp [S, U]
/-- The full inverse image of a sufficiently distant target point is
covered by the normalized inverse, in all directions simultaneously. -/
theorem exterior_inverse_image (p : ℂ[X]) (hn : 0  <  p.natDegree)
    (f : ℂ → ℂ) (R : ℝ) (hR : 0  <  R)
    (hinj : Set.InjOn f {w | R ≤ ‖w‖})
    (hpower : ∀ w, R ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    {z : ℂ | R ^ p.natDegree ≤ ‖p.eval z‖} = f '' {w | R ≤ ‖w‖} := by
  ext z
  constructor
  · intro hz
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (p.eval z) hn
    have hnorm : ‖w‖ ^ p.natDegree = ‖p.eval z‖ := by
      simpa only [norm_pow] using congrArg norm hw
    have hwr : R ≤ ‖w‖ := le_of_pow_le_pow_left₀ hn.ne' (norm_nonneg _) (by rwa [hnorm])
    have hzfiber : z ∈ {z : ℂ | p.eval z = w ^ p.natDegree} := hw.symm
    rw [exterior_inverse_fiber p hn f R hR hinj hpower w hwr] at hzfiber
    obtain ⟨u, hu, hzu⟩ := hzfiber
    refine ⟨u * w, ?_, hzu⟩
    have hunorm := Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn 1).mp hu) hn.ne'
    simpa [norm_mul, hunorm] using hwr
  · rintro ⟨w, hw, rfl⟩
    change R ^ p.natDegree ≤ ‖p.eval (f w)‖
    rw [hpower w hw, norm_pow]
    exact pow_le_pow_left₀ hR.le hw p.natDegree
/-- All normalization and covering properties are available beyond one
common radius, together with the analytic inverse and its error bounds. -/
theorem exists_centered_exterior_cover (p : ℂ[X]) (hp : p.Monic)
    (hn : 0  <  p.natDegree) (hcenter : IsCentered p) :
    ∃ (f : ℂ → ℂ) (R : ℝ), 0  <  R ∧
      Set.InjOn f {w | R ≤ ‖w‖} ∧
      (∀ w, R ≤ ‖w‖ → AnalyticAt ℂ f w ∧ p.eval (f w) = w ^ p.natDegree) ∧
      {z : ℂ | R ^ p.natDegree ≤ ‖p.eval z‖} = f '' {w | R ≤ ‖w‖} ∧
      (fun w => f w - w) =O[Bornology.cobounded ℂ] (fun w : ℂ => w⁻¹) ∧
      (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2) := by
  obtain ⟨f, ⟨R₀, hR₀, hinj⟩, hpower, hanalytic, hO, hO'⟩ :=
    exists_centered_exterior_inverse p hp hn hcenter
  obtain ⟨R₁, _, hR₁⟩ := hasBasis_cobounded_norm.mem_iff.mp (hanalytic.and hpower)
  let R := max R₀ R₁
  have hR : 0  <  R := hR₀.trans_le (le_max_left _ _)
  have hinjR : Set.InjOn f {w | R ≤ ‖w‖} := by
    apply hinj.mono
    intro w hw
    exact (le_max_left R₀ R₁).trans hw
  have hall : ∀ w, R ≤ ‖w‖ → AnalyticAt ℂ f w ∧ p.eval (f w) = w ^ p.natDegree :=
    fun w hw => hR₁ ((le_max_right _ _).trans hw)
  exact ⟨f, R, hR, hinjR, hall,
    exterior_inverse_image p hn f R hR hinjR (fun w hw => (hall w hw).2), hO, hO'⟩
end EHP
end
end
-- ===== EHP.RayLength =====
section
noncomputable section
open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal
namespace EHP
theorem map_real_isometry_restrict (e : ℝ → ℂ) (he : Isometry e) (S : Set ℝ) :
    Measure.map e (volume.restrict S) = (μH[1] : Measure ℂ).restrict (e '' S) := by
  ext A hA
  rw [Measure.map_apply he.continuous.measurable hA,
    Measure.restrict_apply (he.continuous.measurable hA),
    Measure.restrict_apply hA, ← hausdorffMeasure_real,
    ← he.hausdorffMeasure_image (Or.inl (by norm_num))]
  congr 1
  ext z
  constructor
  · rintro ⟨r, ⟨hrA, hrS⟩, rfl⟩
    exact ⟨hrA, r, hrS, rfl⟩
  · rintro ⟨hzA, r, hrS, rfl⟩
    exact ⟨r, ⟨hzA, hrS⟩, rfl⟩
theorem isometry_unit_ray (u : ℂ) (hu : ‖u‖ = 1) :
    Isometry (fun r : ℝ => u * (r : ℂ)) := by
  apply isometry_iff_dist_eq.mpr
  intro r s
  simp only [dist_eq_norm, ← mul_sub, ← Complex.ofReal_sub, norm_mul, hu, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
/-- Exact length of a conformal image of a finite radial segment. -/
theorem length_image_ray_segment (f : ℂ → ℂ) (u : ℂ) (hu : ‖u‖ = 1)
    (a b : ℝ)
    (hinj : Set.InjOn f ((fun r : ℝ => u * (r : ℂ)) '' Set.Icc a b))
    (ha : ∀ z ∈ ((fun r : ℝ => u * (r : ℂ)) '' Set.Icc a b), AnalyticAt ℂ f z)
    (hd : ∀ z ∈ ((fun r : ℝ => u * (r : ℂ)) '' Set.Icc a b), deriv f z ≠ 0) :
    μH[1] ((fun r : ℝ => f (u * (r : ℂ))) '' Set.Icc a b) =
      ∫⁻ r in Set.Icc a b, (‖deriv f (u * (r : ℂ))‖₊ : ℝ≥0∞) := by
  let e : ℝ → ℂ := fun r => u * (r : ℂ)
  have he : Isometry e := isometry_unit_ray u hu
  have hS : IsCompact (e '' Set.Icc a b) := isCompact_Icc.image he.continuous
  have hfinite : μH[1] (e '' Set.Icc a b)  <  ⊤ := by
    rw [he.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, Real.volume_Icc]
  have h := hausdorffMeasure_image_eq_lintegral_deriv f (deriv f) _ hS hfinite hinj
    (fun z hz => (ha z hz).hasStrictDerivAt) hd
  have hmap : (∫⁻ z : ℂ, (‖deriv f z‖₊ : ℝ≥0∞)
      ∂Measure.map e (volume.restrict (Set.Icc a b))) =
        ∫⁻ r in Set.Icc a b, (‖deriv f (e r)‖₊ : ℝ≥0∞) :=
    lintegral_map (measurable_deriv f).enorm he.continuous.measurable
  rw [← map_real_isometry_restrict e he, hmap, Set.image_image] at h
  exact h
end EHP
end
end
-- ===== EHP.CroftonArc =====
section
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
def normalProjection (θ : ℝ) (z : ℂ) : ℝ :=
  (Complex.exp (-(θ : ℂ) * Complex.I) * z).im
def curveIntersectionCount (S : Set ℂ) (θ h : ℝ) : ℝ≥0∞ :=
  ({z : ℂ | z ∈ S ∧ normalProjection θ z = h}.encard : ℝ≥0∞)
theorem projection_count_image (g : ℝ → ℂ) (S : Set ℝ) (hg : Set.InjOn g S) (θ h : ℝ) :
    curveIntersectionCount (g '' S) θ h = realFiberCount (normalProjection θ ∘ g) S h := by
  have heq : {z : ℂ | z ∈ g '' S ∧ normalProjection θ z = h} =
      g '' {x : ℝ | x ∈ S ∧ normalProjection θ (g x) = h} := by
    ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hz⟩
      exact ⟨x, ⟨hx, hz⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hz⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hz⟩
  unfold curveIntersectionCount realFiberCount
  rw [heq, (hg.mono (fun x hx => hx.1)).encard_image]
  rfl
theorem hasStrictDerivAt_im_comp_ofReal {f : ℂ → ℂ} {d : ℂ} {x : ℝ}
    (hf : HasStrictDerivAt f d (x : ℂ)) :
    HasStrictDerivAt (fun t : ℝ => (f t).im) d.im x := by
  have A : HasStrictFDerivAt ((↑) : ℝ → ℂ) Complex.ofRealCLM x :=
    Complex.ofRealCLM.hasStrictFDerivAt
  have B : HasStrictFDerivAt f
      ((ContinuousLinearMap.smulRight 1 d : ℂ →L[ℂ] ℂ).restrictScalars ℝ)
      (Complex.ofRealCLM x) := hf.hasStrictFDerivAt.restrictScalars ℝ
  have C : HasStrictFDerivAt Complex.im Complex.imCLM (f (Complex.ofRealCLM x)) :=
    Complex.imCLM.hasStrictFDerivAt
  simpa using (C.comp x (B.comp x A)).hasStrictDerivAt
/-- The integrated number of intersections of one analytic arc with
parallel lines equals the integral of its absolute projection speed. -/
theorem projection_count_integral (f : ℂ → ℂ) (a b θ : ℝ)
    (hinj : Set.InjOn f (Complex.ofReal '' Set.Icc a b))
    (ha : ∀ z ∈ Complex.ofReal '' Set.Icc a b, AnalyticAt ℂ f z) :
    (∫⁻ h : ℝ, curveIntersectionCount ((fun t : ℝ => f t) '' Set.Icc a b) θ h) =
      ∫⁻ t in Set.Icc a b, ENNReal.ofReal |normalProjection θ (deriv f t)| := by
  have hgi : Set.InjOn (fun t : ℝ => f t) (Set.Icc a b) := by
    intro r hr s hs heq
    exact Complex.ofReal_injective (hinj ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩ heq)
  have hm : Measurable (fun t : ℝ => normalProjection θ (deriv f t)) := by
    unfold normalProjection
    exact Complex.continuous_im.measurable.comp
      (measurable_const.mul ((measurable_deriv f).comp Complex.continuous_ofReal.measurable))
  simp_rw [projection_count_image (fun t : ℝ => f t) (Set.Icc a b) hgi]
  apply real_area_formula _ _ _ measurableSet_Icc hm
  intro t ht
  exact hasStrictDerivAt_im_comp_ofReal
    ((ha t ⟨t, ht, rfl⟩).hasStrictDerivAt.const_mul (Complex.exp (-(θ : ℂ) * Complex.I)))
/-- Cauchy--Crofton for an injective analytic arc, with unoriented lines.
Tangencies are included via the real area formula. -/
theorem crofton_analytic_arc (f : ℂ → ℂ) (a b : ℝ)
    (hinj : Set.InjOn f (Complex.ofReal '' Set.Icc a b))
    (ha : ∀ z ∈ Complex.ofReal '' Set.Icc a b, AnalyticAt ℂ f z)
    (hd : ∀ z ∈ Complex.ofReal '' Set.Icc a b, deriv f z ≠ 0) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount ((fun t : ℝ => f t) '' Set.Icc a b) θ h) =
        2 * μH[1] ((fun t : ℝ => f t) '' Set.Icc a b) := by
  have hm : Measurable (fun x : ℝ × ℝ =>
      ENNReal.ofReal |normalProjection x.1 (deriv f (x.2 : ℂ))|) := by
    have hmderiv : Measurable (fun x : ℝ × ℝ => deriv f (x.2 : ℂ)) :=
      (measurable_deriv f).comp (Complex.continuous_ofReal.measurable.comp measurable_snd)
    unfold normalProjection
    fun_prop
  have hlength : μH[1] ((fun t : ℝ => f t) '' Set.Icc a b) =
      ∫⁻ t in Set.Icc a b, (‖deriv f t‖₊ : ℝ≥0∞) := by
    simpa only [one_mul] using length_image_ray_segment f 1 (by simp) a b
      (by simpa only [one_mul] using hinj)
      (by simpa only [one_mul] using ha)
      (by simpa only [one_mul] using hd)
  simp_rw [projection_count_integral f a b _ hinj ha]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [normalProjection, lintegral_absolute_normal_projection]
  rw [lintegral_const_mul' _ _ (by norm_num), hlength]
end EHP
end
end
-- ===== EHP.CroftonPieces =====
section
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem projection_count_integral_on (f : ℂ → ℂ) (S : Set ℝ) (hS : MeasurableSet S)
    (hinj : Set.InjOn f (Complex.ofReal '' S))
    (ha : ∀ z ∈ Complex.ofReal '' S, AnalyticAt ℂ f z) (θ : ℝ) :
    (∫⁻ h : ℝ, curveIntersectionCount ((fun t : ℝ => f t) '' S) θ h) =
      ∫⁻ t in S, ENNReal.ofReal |normalProjection θ (deriv f t)| := by
  have hgi : Set.InjOn (fun t : ℝ => f t) S := by
    intro r hr s hs heq
    exact Complex.ofReal_injective (hinj ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩ heq)
  have hm : Measurable (fun t : ℝ => normalProjection θ (deriv f t)) := by
    unfold normalProjection
    exact Complex.continuous_im.measurable.comp
      (measurable_const.mul ((measurable_deriv f).comp Complex.continuous_ofReal.measurable))
  simp_rw [projection_count_image (fun t : ℝ => f t) S hgi]
  apply real_area_formula _ _ S hS hm
  intro t ht
  exact hasStrictDerivAt_im_comp_ofReal
    ((ha t ⟨t, ht, rfl⟩).hasStrictDerivAt.const_mul (Complex.exp (-(θ : ℂ) * Complex.I)))
theorem projection_count_aemeasurable (f : ℂ → ℂ) (S : Set ℝ) (hS : MeasurableSet S)
    (hinj : Set.InjOn f (Complex.ofReal '' S))
    (ha : ∀ z ∈ Complex.ofReal '' S, AnalyticAt ℂ f z) (θ : ℝ) :
    AEMeasurable (curveIntersectionCount ((fun t : ℝ => f t) '' S) θ) volume := by
  have hgi : Set.InjOn (fun t : ℝ => f t) S := by
    intro r hr s hs heq
    exact Complex.ofReal_injective (hinj ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩ heq)
  have hm : Measurable (fun t : ℝ => normalProjection θ (deriv f t)) := by
    unfold normalProjection
    exact Complex.continuous_im.measurable.comp
      (measurable_const.mul ((measurable_deriv f).comp Complex.continuous_ofReal.measurable))
  have heq : curveIntersectionCount ((fun t : ℝ => f t) '' S) θ =
      realFiberCount (normalProjection θ ∘ (fun t : ℝ => f t)) S :=
    funext (projection_count_image (fun t : ℝ => f t) S hgi θ)
  rw [heq]
  apply realFiberCount_aemeasurable _ _ S hS hm
  intro t ht
  exact hasStrictDerivAt_im_comp_ofReal
    ((ha t ⟨t, ht, rfl⟩).hasStrictDerivAt.const_mul (Complex.exp (-(θ : ℂ) * Complex.I)))
theorem projection_integral_measurable (f : ℂ → ℂ) (S : Set ℝ) (hS : MeasurableSet S)
    (hinj : Set.InjOn f (Complex.ofReal '' S))
    (ha : ∀ z ∈ Complex.ofReal '' S, AnalyticAt ℂ f z) :
    Measurable (fun θ : ℝ => ∫⁻ h : ℝ,
      curveIntersectionCount ((fun t : ℝ => f t) '' S) θ h) := by
  simp_rw [projection_count_integral_on f S hS hinj ha]
  apply Measurable.lintegral_prod_right
  have hmderiv : Measurable (fun x : ℝ × ℝ => deriv f (x.2 : ℂ)) :=
    (measurable_deriv f).comp (Complex.continuous_ofReal.measurable.comp measurable_snd)
  unfold normalProjection Function.uncurry
  fun_prop
theorem length_image_real_subset (f : ℂ → ℂ) (a b : ℝ) (S : Set ℝ)
    (hS : MeasurableSet S) (hsub : S ⊆ Set.Icc a b)
    (hinj : Set.InjOn f (Complex.ofReal '' Set.Icc a b))
    (ha : ∀ z ∈ Complex.ofReal '' Set.Icc a b, AnalyticAt ℂ f z)
    (hd : ∀ z ∈ Complex.ofReal '' Set.Icc a b, deriv f z ≠ 0) :
    μH[1] ((fun t : ℝ => f t) '' S) = ∫⁻ t in S, (‖deriv f t‖₊ : ℝ≥0∞) := by
  let K : Set ℂ := Complex.ofReal '' Set.Icc a b
  let A : Set ℂ := Complex.ofReal '' S
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hfinite : μH[1] K  <  ⊤ := by
    rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, Real.volume_Icc]
  have hA : MeasurableSet A := hS.image_of_continuousOn_injOn
    Complex.continuous_ofReal.continuousOn Complex.ofReal_injective.injOn
  have hAK : A ⊆ K := Set.image_mono hsub
  have h := hausdorffMeasure_image_inter_eq_lintegral_deriv f (deriv f) K hK hfinite hinj
    (fun z hz => (ha z hz).hasStrictDerivAt) hd A hA
  rw [Set.inter_eq_self_of_subset_left hAK] at h
  have hmap : (∫⁻ z : ℂ, (‖deriv f z‖₊ : ℝ≥0∞)
      ∂Measure.map Complex.ofReal (volume.restrict S)) =
        ∫⁻ t in S, (‖deriv f t‖₊ : ℝ≥0∞) :=
    lintegral_map (measurable_deriv f).enorm Complex.continuous_ofReal.measurable
  rw [← map_ofReal_restrict S, hmap, Set.image_image] at h
  exact h
/-- Crofton is valid on arbitrary Borel portions of an analytic arc;
this version can be summed over disjoint chart partitions. -/
theorem crofton_analytic_arc_subset (f : ℂ → ℂ) (a b : ℝ) (S : Set ℝ)
    (hS : MeasurableSet S) (hsub : S ⊆ Set.Icc a b)
    (hinj : Set.InjOn f (Complex.ofReal '' Set.Icc a b))
    (ha : ∀ z ∈ Complex.ofReal '' Set.Icc a b, AnalyticAt ℂ f z)
    (hd : ∀ z ∈ Complex.ofReal '' Set.Icc a b, deriv f z ≠ 0) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount ((fun t : ℝ => f t) '' S) θ h) =
        2 * μH[1] ((fun t : ℝ => f t) '' S) := by
  have hiS := hinj.mono (Set.image_mono hsub)
  have haS : ∀ z ∈ Complex.ofReal '' S, AnalyticAt ℂ f z :=
    fun z hz => ha z (Set.image_mono hsub hz)
  have hm : Measurable (fun x : ℝ × ℝ =>
      ENNReal.ofReal |normalProjection x.1 (deriv f (x.2 : ℂ))|) := by
    have hmderiv : Measurable (fun x : ℝ × ℝ => deriv f (x.2 : ℂ)) :=
      (measurable_deriv f).comp (Complex.continuous_ofReal.measurable.comp measurable_snd)
    unfold normalProjection
    fun_prop
  simp_rw [projection_count_integral_on f S hS hiS haS]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [normalProjection, lintegral_absolute_normal_projection]
  rw [lintegral_const_mul' _ _ (by norm_num), length_image_real_subset f a b S hS hsub hinj ha hd]
end EHP
end
end
-- ===== EHP.CroftonUnion =====
section
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem curveIntersectionCount_iUnion (S : ℕ → Set ℂ)
    (hdis : Pairwise (fun i j => Disjoint (S i) (S j))) (θ h : ℝ) :
    curveIntersectionCount (⋃ i, S i) θ h = ∑' i, curveIntersectionCount (S i) θ h := by
  let T : ℕ → Set ℂ := fun i => {z | z ∈ S i ∧ normalProjection θ z = h}
  have heq : {z : ℂ | z ∈ ⋃ i, S i ∧ normalProjection θ z = h} = ⋃ i, T i := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, T]
    aesop
  have hpair : Set.univ.PairwiseDisjoint T := by
    intro i hi j hj hij
    exact (hdis hij).mono (fun z hz => hz.1) (fun z hz => hz.1)
  unfold curveIntersectionCount
  rw [heq, ← ENNReal.tsum_set_one,
    ENNReal.tsum_biUnion (f := fun _ : ℂ => (1 : ℝ≥0∞)) hpair]
  simp only [ENNReal.tsum_set_one, T]
/-- Disjoint Borel chart pieces can be summed without counting an arc
more than once. Measurability is required in both integrations. -/
theorem crofton_disjoint_union (S : ℕ → Set ℂ)
    (hS : ∀ i, MeasurableSet (S i))
    (hdis : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hcount : ∀ i θ, AEMeasurable (curveIntersectionCount (S i) θ) volume)
    (houter : ∀ i, Measurable (fun θ : ℝ => ∫⁻ h : ℝ, curveIntersectionCount (S i) θ h))
    (hcrofton : ∀ i, (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount (S i) θ h) = 2 * μH[1] (S i)) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount (⋃ i, S i) θ h) = 2 * μH[1] (⋃ i, S i) := by
  simp_rw [curveIntersectionCount_iUnion S hdis]
  have hinner (θ : ℝ) : (∫⁻ h : ℝ, ∑' i, curveIntersectionCount (S i) θ h) =
      ∑' i, ∫⁻ h : ℝ, curveIntersectionCount (S i) θ h :=
    lintegral_tsum (fun i => hcount i θ)
  simp_rw [hinner]
  rw [lintegral_tsum (fun i => (houter i).aemeasurable)]
  simp_rw [hcrofton]
  rw [ENNReal.tsum_mul_left, measure_iUnion hdis hS]
/-- A countable exceptional set does not change the integrated slice count. -/
theorem projection_integral_union_countable (S D : Set ℂ) (hD : D.Countable) (θ : ℝ) :
    (∫⁻ h : ℝ, curveIntersectionCount (S ∪ D) θ h) =
      ∫⁻ h : ℝ, curveIntersectionCount S θ h := by
  apply lintegral_congr_ae
  have hnull : volume (normalProjection θ '' D) = 0 :=
    (hD.image _).measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hnull] with h hh
  unfold curveIntersectionCount
  congr 2
  ext z
  constructor
  · rintro ⟨hz | hz, heq⟩
    · exact ⟨hz, heq⟩
    · exact (hh ⟨z, hz, heq⟩).elim
  · rintro ⟨hz, heq⟩
    exact ⟨Or.inl hz, heq⟩
theorem crofton_union_countable (S D : Set ℂ) (hD : D.Countable)
    (h : (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount S θ h) = 2 * μH[1] S) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount (S ∪ D) θ h) = 2 * μH[1] (S ∪ D) := by
  let : NullSingletonClass (μH[1] : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  simp_rw [projection_integral_union_countable S D hD]
  have hnull := hD.measure_zero (μH[1] : Measure ℂ)
  have heq : μH[1] (S ∪ D) = μH[1] S :=
    le_antisymm ((measure_union_le S D).trans_eq (by rw [hnull, add_zero]))
      (measure_mono Set.subset_union_left)
  rw [h, heq]
end EHP
end
end
-- ===== EHP.AnalyticArcCover =====
section
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
/-- A compact injective arc given by a holomorphic coordinate. -/
structure AnalyticArc where
  map : ℂ → ℂ
  left : ℝ
  right : ℝ
  injective : Set.InjOn map (Complex.ofReal '' Set.Icc left right)
  analytic : ∀ z ∈ Complex.ofReal '' Set.Icc left right, AnalyticAt ℂ map z
  derivative_ne_zero : ∀ z ∈ Complex.ofReal '' Set.Icc left right, deriv map z ≠ 0
def AnalyticArc.param (A : AnalyticArc) (t : ℝ) : ℂ := A.map t
def AnalyticArc.trace (A : AnalyticArc) : Set ℂ := A.param '' Set.Icc A.left A.right
theorem AnalyticArc.continuousOn_param (A : AnalyticArc) :
    ContinuousOn A.param (Set.Icc A.left A.right) := by
  intro t ht
  have h : ContinuousAt (fun r : ℝ => A.map (r : ℂ)) t :=
    (A.analytic t ⟨t, ht, rfl⟩).continuousAt.comp
      (f := fun r : ℝ => (r : ℂ)) (x := t) Complex.continuous_ofReal.continuousAt
  exact h.continuousWithinAt
theorem AnalyticArc.isCompact_trace (A : AnalyticArc) : IsCompact A.trace :=
  isCompact_Icc.image_of_continuousOn A.continuousOn_param
/-- Every Borel subset of an arc is the image of a Borel set of parameters. -/
theorem AnalyticArc.borel_subset_representation (A : AnalyticArc) (S : Set ℂ)
    (hS : MeasurableSet S) (hsub : S ⊆ A.trace) :
    ∃ T : Set ℝ, MeasurableSet T ∧ T ⊆ Set.Icc A.left A.right ∧ A.param '' T = S := by
  classical
  let I := Set.Icc A.left A.right
  let g : ℝ → ℂ := I.piecewise A.param (fun _ => 0)
  have hgm : Measurable g := A.continuousOn_param.measurable_piecewise
    continuous_const.continuousOn measurableSet_Icc
  let T := I ∩ g ⁻¹' S
  have hTm : MeasurableSet T := measurableSet_Icc.inter (hgm hS)
  refine ⟨T, hTm, Set.inter_subset_left, ?_⟩
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hh := ht.2
    simpa [g, Set.mem_preimage, ht.1] using hh
  · intro hz
    obtain ⟨t, ht, rfl⟩ := hsub hz
    refine ⟨t, ⟨ht, ?_⟩, rfl⟩
    simpa [g, Set.mem_preimage, I, ht] using hz
theorem AnalyticArc.crofton_subset (A : AnalyticArc) (S : Set ℂ)
    (hS : MeasurableSet S) (hsub : S ⊆ A.trace) :
    (∀ θ, AEMeasurable (curveIntersectionCount S θ) volume) ∧
      Measurable (fun θ : ℝ => ∫⁻ h : ℝ, curveIntersectionCount S θ h) ∧
      (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
        curveIntersectionCount S θ h) = 2 * μH[1] S := by
  obtain ⟨T, hTm, hTI, hT⟩ := A.borel_subset_representation S hS hsub
  have hinjT := A.injective.mono (Set.image_mono hTI)
  have hanT : ∀ z ∈ Complex.ofReal '' T, AnalyticAt ℂ A.map z :=
    fun z hz => A.analytic z (Set.image_mono hTI hz)
  rw [← hT]
  exact ⟨projection_count_aemeasurable A.map T hTm hinjT hanT,
    projection_integral_measurable A.map T hTm hinjT hanT,
    crofton_analytic_arc_subset A.map A.left A.right T hTm hTI
      A.injective A.analytic A.derivative_ne_zero⟩
/-- Countably many analytic charts suffice; intersections of chart images
are removed before their contributions are added. -/
theorem crofton_of_countable_analytic_cover (S : Set ℂ) (hS : MeasurableSet S)
    (A : ℕ → AnalyticArc) (hcover : S ⊆ ⋃ i, (A i).trace) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount S θ h) = 2 * μH[1] S := by
  let T : ℕ → Set ℂ := fun i => S ∩ disjointed (fun j => (A j).trace) i
  have hTm (i : ℕ) : MeasurableSet (T i) :=
    hS.inter (MeasurableSet.disjointed (fun j => (A j).isCompact_trace.measurableSet) i)
  have hdis : Pairwise (fun i j => Disjoint (T i) (T j)) :=
    pairwise_disjoint_mono (disjoint_disjointed (fun j => (A j).trace))
      (fun _ => Set.inter_subset_right)
  have heq : (⋃ i, T i) = S := by
    rw [← Set.inter_iUnion, iUnion_disjointed, Set.inter_eq_self_of_subset_left hcover]
  have hsub (i : ℕ) : T i ⊆ (A i).trace :=
    Set.inter_subset_right.trans (disjointed_subset _ i)
  have hdata (i : ℕ) := (A i).crofton_subset (T i) (hTm i) (hsub i)
  have h := crofton_disjoint_union T hTm hdis (fun i => (hdata i).1)
    (fun i => (hdata i).2.1) (fun i => (hdata i).2.2)
  simpa only [heq] using h
end EHP
end
end
-- ===== EHP.PolynomialLineCharts =====
section
noncomputable section
open Polynomial MeasureTheory Filter Metric Topology
open scoped Topology ENNReal NNReal
namespace EHP
theorem inverse_chart_analytic (p : ℂ[X]) (hn : 0  <  p.natDegree)
    (e : OpenPartialHomeomorph ℂ ℂ) (he : (e : ℂ → ℂ) = p.eval)
    (w : ℂ) (hw : w ∈ e.target) (hcv : w ∉ criticalValues p) :
    AnalyticAt ℂ e.symm w := by
  let V := e.target ∩ (criticalValues p)ᶜ
  have hV : IsOpen V := e.open_target.inter (criticalValues_finite p hn).isClosed.isOpen_compl
  apply DifferentiableOn.analyticAt (s := V) _ (hV.mem_nhds ⟨hw, hcv⟩)
  intro v hv
  exact (inverse_chart_hasStrictDerivAt p e he v hv.1 hv.2).hasDerivAt.differentiableAt.differentiableWithinAt
/-- Near every point lying over a regular real value, the inverse real
line is contained in a compact injective analytic arc. -/
theorem exists_regular_inverse_line_arc (p : ℂ[X]) (hn : 0  <  p.natDegree)
    (z : ℂ) (hz : (p.eval z).im = 0) (hcv : p.eval z ∉ criticalValues p) :
    ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U ∧ z ∈ U ∧
      {w : ℂ | w ∈ U ∧ (p.eval w).im = 0} ⊆ A.trace := by
  have hd : p.derivative.eval z ≠ 0 := fun hzero => hcv ⟨z, hzero, rfl⟩
  let hf := (p.hasStrictDerivAt z).hasStrictFDerivAt_equiv hd
  let e := hf.toOpenPartialHomeomorph p.eval
  have he : (e : ℂ → ℂ) = p.eval := rfl
  have hzsource : z ∈ e.source := hf.mem_toOpenPartialHomeomorph_source
  have hztarget : p.eval z ∈ e.target := hf.image_mem_toOpenPartialHomeomorph_target
  have hnhds : e.target ∩ (criticalValues p)ᶜ ∈ 𝓝 (p.eval z) :=
    Filter.inter_mem (e.open_target.mem_nhds hztarget)
      ((criticalValues_finite p hn).isClosed.isOpen_compl.mem_nhds hcv)
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp hnhds
  have hzreal : (((p.eval z).re : ℝ) : ℂ) = p.eval z :=
    Complex.ext (by simp) (by simpa using hz.symm)
  let a := (p.eval z).re - r
  let b := (p.eval z).re + r
  have hinterval : Complex.ofReal '' Set.Icc a b ⊆ e.target ∩ (criticalValues p)ᶜ := by
    rintro w ⟨t, ht, rfl⟩
    apply hball
    change dist (t : ℂ) (p.eval z) ≤ r
    rw [← hzreal]
    simp only [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> linarith [ht.1, ht.2]
  let A : AnalyticArc := {
    map := e.symm
    left := a
    right := b
    injective := e.symm.injOn.mono (fun w hw => (hinterval hw).1)
    analytic := fun w hw => inverse_chart_analytic p hn e he w (hinterval hw).1 (hinterval hw).2
    derivative_ne_zero := by
      intro w hw
      rw [(inverse_chart_hasStrictDerivAt p e he w (hinterval hw).1 (hinterval hw).2).hasDerivAt.deriv]
      apply inv_ne_zero
      intro hzero
      apply (hinterval hw).2
      refine ⟨e.symm w, hzero, ?_⟩
      exact (congrFun he.symm _).trans (e.right_inv (hinterval hw).1)
  }
  let U := e.source ∩ p.eval ⁻¹' ball (p.eval z) r
  have hU : IsOpen U := e.open_source.inter (isOpen_ball.preimage p.continuous)
  refine ⟨A, U, hU, ⟨hzsource, by simpa using hr⟩, ?_⟩
  intro w hw
  have hwreal : (((p.eval w).re : ℝ) : ℂ) = p.eval w :=
    Complex.ext (by simp) (by simpa using hw.2.symm)
  have hdist : dist (p.eval w) (p.eval z) = |(p.eval w).re - (p.eval z).re| := by
    calc
      dist (p.eval w) (p.eval z) =
          dist (((p.eval w).re : ℝ) : ℂ) (((p.eval z).re : ℝ) : ℂ) :=
        congrArg₂ dist hwreal.symm hzreal.symm
      _ = _ := by simp [dist_eq_norm, ← Complex.ofReal_sub]
  have hwr : |(p.eval w).re - (p.eval z).re|  <  r := by
    simpa only [Set.mem_preimage, Metric.mem_ball, hdist] using hw.1.2
  refine ⟨(p.eval w).re, ⟨?_, ?_⟩, ?_⟩
  · linarith [(abs_lt.mp hwr).1]
  · linarith [(abs_lt.mp hwr).2]
  · change e.symm (((p.eval w).re : ℝ) : ℂ) = w
    rw [hwreal]
    simpa only [he] using e.left_inv hw.1.1
end EHP
end
end
-- ===== EHP.EndIntegrals =====
section
noncomputable section
open MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal
namespace EHP
theorem tendsto_unit_ray_cobounded (u : ℂ) (hu : ‖u‖ = 1) :
    Tendsto (fun r : ℝ => u * (r : ℂ)) atTop (Bornology.cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  simpa [norm_mul, hu, Real.norm_eq_abs] using
    (show Tendsto (fun r : ℝ => ‖r‖) atTop atTop from tendsto_norm_atTop_atTop)
/-- The error in the speed on each ray inherits the quadratic decay of
the complex derivative. -/
theorem ray_speed_error_isBigO (f : ℂ → ℂ)
    (hO : (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2))
    (u : ℂ) (hu : ‖u‖ = 1) :
    (fun r : ℝ => ‖deriv f (u * (r : ℂ))‖ - 1) =O[atTop]
      (fun r : ℝ => (r⁻¹)^2) := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp (hO.comp_tendsto (tendsto_unit_ray_cobounded u hu))
  apply isBigO_iff.mpr
  refine ⟨C, ?_⟩
  filter_upwards [hC] with r hr
  calc
    ‖‖deriv f (u * (r : ℂ))‖ - 1‖ ≤ ‖deriv f (u * (r : ℂ)) - 1‖ := by
      simpa only [Real.norm_eq_abs, norm_one] using abs_norm_sub_norm_le (deriv f (u * (r : ℂ))) 1
    _ ≤ C * ‖((u * (r : ℂ))⁻¹)^2‖ := hr
    _ = C * ‖(r⁻¹)^2‖ := by simp [norm_pow, norm_inv, hu]
/-- The correction to the straight-ray speed is integrable at infinity. -/
theorem ray_speed_error_integrableAtFilter (f : ℂ → ℂ)
    (hO : (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2))
    (u : ℂ) (hu : ‖u‖ = 1) :
    IntegrableAtFilter (fun r : ℝ => ‖deriv f (u * (r : ℂ))‖ - 1) atTop := by
  have hmeas : Measurable (fun r : ℝ => ‖deriv f (u * (r : ℂ))‖ - 1) :=
    (((measurable_deriv f).comp
      (continuous_const.mul Complex.continuous_ofReal).measurable).norm).sub measurable_const
  have hcomparison : IntegrableAtFilter (fun r : ℝ => (r⁻¹)^2) atTop := by
    have h : IntegrableAtFilter (fun r : ℝ => r ^ (-2 : ℝ)) atTop :=
      integrableAtFilter_rpow_atTop_iff.mpr (by norm_num)
    simpa only [Real.rpow_neg_ofNat, zpow_neg, zpow_ofNat, inv_pow] using h
  exact (ray_speed_error_isBigO f hO u hu).integrableAtFilter
    hmeas.stronglyMeasurable.stronglyMeasurableAtFilter hcomparison
/-- At every sufficiently distant starting point the integral of the
speed correction has a finite real limit. -/
theorem ray_speed_correction_limit (f : ℂ → ℂ)
    (hO : (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2))
    (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ R : ℝ, 0  <  R ∧ ∀ a : ℝ, R ≤ a →
      IntegrableOn (fun r : ℝ => ‖deriv f (u * (r : ℂ))‖ - 1) (Set.Ici a) ∧
      Tendsto (fun b : ℝ => ∫ r in a..b, (‖deriv f (u * (r : ℂ))‖ - 1))
        atTop (𝓝 (∫ r in Set.Ioi a, (‖deriv f (u * (r : ℂ))‖ - 1))) := by
  obtain ⟨R, hR⟩ := integrableAtFilter_atTop_iff.mp (ray_speed_error_integrableAtFilter f hO u hu)
  refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro a ha
  have hint : IntegrableOn (fun r : ℝ => ‖deriv f (u * (r : ℂ))‖ - 1) (Set.Ici a) :=
    hR.mono_set (Set.Ici_subset_Ici.mpr ((le_max_left R 1).trans ha))
  exact ⟨hint, intervalIntegral_tendsto_integral_Ioi a
    (hint.mono_set Set.Ioi_subset_Ici_self) tendsto_id⟩
end EHP
end
end
-- ===== EHP.LineLength =====
section
noncomputable section
open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology
namespace EHP
/-- Inverse images of compact subsets of a real line have finite length,
even when the line passes through a multiple critical value. -/
theorem inverse_real_compact_length_lt_top (p : ℂ[X]) (hn : 0  <  p.natDegree)
    (K : Set ℂ) (hK : IsCompact K) (hreal : ∀ w ∈ K, w.im = 0) :
    μH[1] (p.eval ⁻¹' K)  <  ⊤ := by
  apply ((p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn)).isCompact_preimage hK).measure_lt_top_of_nhdsWithin
  intro ζ hζ
  obtain ⟨m, φ, b, hm, hb, hφ0, hφ, hnormal⟩ := exists_local_power_coordinate p hn ζ
  let S := (fun z : ℂ => z ^ m) ⁻¹' (Complex.ofReal '' Set.Icc (-1) 1)
  have hfinite : μH[1] S  <  ⊤ := by
    have h := power_line_truncation_length m hm 1 (by norm_num)
    simp only [one_pow] at h
    exact h.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨U, hU, hUfinite⟩ := finiteAtFilter_preimage_of_nonzero_derivative
    φ ζ b hφ hb S hfinite
  refine ⟨U, ?_, hUfinite⟩
  rw [mem_nhdsWithin_iff_eventually] at hU ⊢
  have hbound : ∀ᶠ z in 𝓝 ζ, ‖φ z‖  <  1 :=
    hφ.hasDerivAt.continuousAt.norm.eventually (gt_mem_nhds (by simp [hφ0]))
  filter_upwards [hU, hbound] with z hz hzbound
  intro hzK
  apply hz
  have him : (φ z ^ m).im = 0 := by
    have h := congrArg Complex.im (hnormal z)
    simp only [Complex.add_im, hreal _ hzK, hreal _ hζ] at h
    linarith
  refine ⟨(φ z ^ m).re, ?_, ?_⟩
  · apply abs_le.mp
    calc
      |(φ z ^ m).re| ≤ ‖φ z ^ m‖ := Complex.abs_re_le_norm _
      _ = ‖φ z‖ ^ m := norm_pow _ _
      _ ≤ 1 := pow_le_one₀ (norm_nonneg _) hzbound.le
  · exact Complex.ext (by simp) (by simpa using him.symm)
theorem inverse_line_segment_length_lt_top (p : ℂ[X]) (hn : 0  <  p.natDegree)
    (a b : ℝ) : μH[1] (p.eval ⁻¹' (Complex.ofReal '' Set.Icc a b))  <  ⊤ := by
  apply inverse_real_compact_length_lt_top p hn _
    (isCompact_Icc.image Complex.continuous_ofReal)
  rintro w ⟨t, ht, rfl⟩
  simp
/-- The inverse-image length with precisely the target segment used to
define the deficit, expressed in a real parameter. -/
theorem inverse_line_segment_length (p : ℂ[X]) (hn : 0  <  p.natDegree)
    (a b : ℝ) :
    μH[1] (p.eval ⁻¹' (Complex.ofReal '' Set.Icc a b)) =
      ∫⁻ t in Set.Icc a b, inverseSpeed p (t : ℂ) := by
  have hfinite : μH[1] (Complex.ofReal '' Set.Icc a b)  <  ⊤ := by
    rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, Real.volume_Icc]
  rw [inverse_length_compact p hn _ (isCompact_Icc.image Complex.continuous_ofReal) hfinite,
    ← map_ofReal_restrict]
  exact lintegral_map (inverseSpeed_measurable p hn) Complex.continuous_ofReal.measurable
end EHP
end
end
-- ===== EHP.LineEnds =====
section
noncomputable section
open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal
namespace EHP
theorem mem_real_symmetric_segment (z : ℂ) (T : ℝ) :
    z ∈ Complex.ofReal '' Set.Icc (-T) T ↔ z.im = 0 ∧ ‖z‖ ≤ T := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨by simp, by simpa using (abs_le.mpr hr)⟩
  · rintro ⟨him, hnorm⟩
    have hz : (z.re : ℂ) = z := Complex.ext (by simp) (by simpa using him.symm)
    refine ⟨z.re, ?_, hz⟩
    apply abs_le.mp
    have hnormeq : |z.re| = ‖z‖ := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using congrArg norm hz
    exact hnormeq.le.trans hnorm
theorem power_line_shell (n : ℕ) (hn : 0  <  n) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    ((fun z : ℂ => z ^ n) ⁻¹' (Complex.ofReal '' Set.Icc (-(b ^ n)) (b ^ n))) ∩
      {w | a ≤ ‖w‖} =
        ⋃ u ∈ nthRootsFinset (2 * n) (1 : ℂ),
          (fun r : ℝ => u * (r : ℂ)) '' Set.Icc a b := by
  have hn2 : 0  <  2 * n := by omega
  have hunit (u : ℂ) (hu : u ∈ nthRootsFinset (2 * n) (1 : ℂ)) : ‖u‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
  rw [power_line_truncation_eq n hn b (ha.trans hab)]
  ext z
  constructor
  · rintro ⟨hz, hza⟩
    obtain ⟨u, hzu⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hu, hsegment⟩ := Set.mem_iUnion.mp hzu
    obtain ⟨r, hr, rfl⟩ := hsegment
    refine Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu, r, ⟨?_, hr.2⟩, rfl⟩⟩
    simpa [norm_mul, hunit u hu, abs_of_nonneg hr.1] using hza
  · intro hz
    obtain ⟨u, hzu⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hu, hsegment⟩ := Set.mem_iUnion.mp hzu
    obtain ⟨r, hr, rfl⟩ := hsegment
    refine ⟨Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu, r, ⟨ha.trans hr.1, hr.2⟩, rfl⟩⟩, ?_⟩
    simpa [norm_mul, hunit u hu, abs_of_nonneg (ha.trans hr.1)] using hr.1
def inverseLineTruncation (p : ℂ[X]) (R : ℝ) : Set ℂ :=
  p.eval ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ p.natDegree)) (R ^ p.natDegree))
theorem mem_inverseLineTruncation (p : ℂ[X]) (R : ℝ) (z : ℂ) :
    z ∈ inverseLineTruncation p R ↔ (p.eval z).im = 0 ∧ ‖p.eval z‖ ≤ R ^ p.natDegree :=
  mem_real_symmetric_segment (p.eval z) _
/-- A larger truncation is the bounded core together with the conformal
images of the 2n straight radial segments. -/
theorem inverse_line_core_and_ends (p : ℂ[X]) (hn : 0  <  p.natDegree)
    (f : ℂ → ℂ) (a b : ℝ) (ha : 0  <  a) (hab : a ≤ b)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖})
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    inverseLineTruncation p b = inverseLineTruncation p a ∪
      ⋃ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        (fun r : ℝ => f (u * (r : ℂ))) '' Set.Icc a b := by
  have hshell := power_line_shell p.natDegree hn a b ha.le hab
  have himage : f '' (((fun z : ℂ => z ^ p.natDegree) ⁻¹'
      (Complex.ofReal '' Set.Icc (-(b ^ p.natDegree)) (b ^ p.natDegree))) ∩
      {w | a ≤ ‖w‖}) =
      ⋃ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        (fun r : ℝ => f (u * (r : ℂ))) '' Set.Icc a b := by
    rw [hshell]
    simp only [Set.image_iUnion, Set.image_image]
  rw [← himage]
  ext z
  constructor
  · intro hz
    by_cases hza : z ∈ inverseLineTruncation p a
    · exact Or.inl hza
    · right
      have hzb := (mem_inverseLineTruncation p b z).mp hz
      have hlarge : a ^ p.natDegree ≤ ‖p.eval z‖ := by
        have : ¬ ‖p.eval z‖ ≤ a ^ p.natDegree := fun h =>
          hza ((mem_inverseLineTruncation p a z).mpr ⟨hzb.1, h⟩)
        exact (lt_of_not_ge this).le
      have hzimage : z ∈ f '' {w | a ≤ ‖w‖} := by
        rw [← exterior_inverse_image p hn f a ha hinj hpower]
        exact hlarge
      obtain ⟨w, hw, rfl⟩ := hzimage
      refine ⟨w, ⟨?_, hw⟩, rfl⟩
      change w ^ p.natDegree ∈ Complex.ofReal '' Set.Icc _ _
      rw [← hpower w hw]
      exact hz
  · rintro (hz | ⟨w, ⟨hwline, hwa⟩, rfl⟩)
    · rw [mem_inverseLineTruncation] at hz ⊢
      exact ⟨hz.1, hz.2.trans (pow_le_pow_left₀ ha.le hab p.natDegree)⟩
    · change p.eval (f w) ∈ Complex.ofReal '' Set.Icc _ _
      rw [hpower w hwa]
      exact hwline
end EHP
end
end
-- ===== EHP.EndLengths =====
section
noncomputable section
open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal
namespace EHP
theorem image_ray_segments_disjoint (f : ℂ → ℂ) (a b : ℝ) (ha : 0  <  a)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖}) (u v : ℂ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v) :
    Disjoint ((fun r : ℝ => f (u * (r : ℂ))) '' Set.Icc a b)
      ((fun r : ℝ => f (v * (r : ℂ))) '' Set.Icc a b) := by
  rw [Set.disjoint_left]
  rintro z ⟨r, hr, hzr⟩ ⟨s, hs, hzs⟩
  have hrr : 0  <  r := ha.trans_le hr.1
  have hss : 0  <  s := ha.trans_le hs.1
  have heq : u * (r : ℂ) = v * (s : ℂ) := hinj
    (by simpa [norm_mul, hu, abs_of_pos hrr] using hr.1)
    (by simpa [norm_mul, hv, abs_of_pos hss] using hs.1) (hzr.trans hzs.symm)
  have hrs : r = s := by
    simpa [norm_mul, hu, hv, abs_of_pos hrr, abs_of_pos hss] using congrArg norm heq
  subst s
  exact huv (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hrr.ne') heq)
theorem core_inter_end_subset_endpoint (p : ℂ[X]) (hn : 0  <  p.natDegree)
    (f : ℂ → ℂ) (a b : ℝ) (ha : 0  <  a)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree)
    (u : ℂ) (hu : ‖u‖ = 1) :
    inverseLineTruncation p a ∩ ((fun r : ℝ => f (u * (r : ℂ))) '' Set.Icc a b) ⊆
      {f (u * (a : ℂ))} := by
  rintro z ⟨hz, r, hr, rfl⟩
  have hrr : 0  <  r := ha.trans_le hr.1
  have hbound : a ≤ ‖u * (r : ℂ)‖ := by
    simpa [norm_mul, hu, abs_of_pos hrr] using hr.1
  have hnorm := ((mem_inverseLineTruncation p a _).mp hz).2
  rw [hpower _ hbound] at hnorm
  have hpow : r ^ p.natDegree ≤ a ^ p.natDegree := by
    simpa [norm_pow, norm_mul, hu, abs_of_pos hrr] using hnorm
  have hra : r = a := le_antisymm (le_of_pow_le_pow_left₀ hn.ne' ha.le hpow) hr.1
  simp [hra]
/-- Additivity across all ends, with the core/end boundary counted only
once. The equality is for geometric Hausdorff measure. -/
theorem inverse_line_length_decomposition (p : ℂ[X]) (hn : 0  <  p.natDegree)
    (f : ℂ → ℂ) (a b : ℝ) (ha : 0  <  a) (hab : a ≤ b)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖})
    (hanalytic : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hderiv : ∀ w, a ≤ ‖w‖ → deriv f w ≠ 0)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    μH[1] (inverseLineTruncation p b) = μH[1] (inverseLineTruncation p a) +
      ∑ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        ∫⁻ r in Set.Icc a b, (‖deriv f (u * (r : ℂ))‖₊ : ℝ≥0∞) := by
  classical
  let : NullSingletonClass (μH[1] : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  let E : ℂ → Set ℂ := fun u => (fun r : ℝ => f (u * (r : ℂ))) '' Set.Icc a b
  have hn2 : 0  <  2 * p.natDegree := by omega
  have hunit (u : ℂ) (hu : u ∈ U) : ‖u‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
  have hbound (u : ℂ) (hu : u ∈ U) (r : ℝ) (hr : r ∈ Set.Icc a b) : a ≤ ‖u * (r : ℂ)‖ := by
    simpa [norm_mul, hunit u hu, abs_of_pos (ha.trans_le hr.1)] using hr.1
  have hcompact (u : ℂ) (hu : u ∈ U) : IsCompact (E u) := by
    apply isCompact_Icc.image_of_continuousOn
    intro r hr
    have hc : ContinuousAt (fun t : ℝ => u * (t : ℂ)) r := by fun_prop
    have hcf : ContinuousAt (fun t : ℝ => f (u * (t : ℂ))) r :=
      (hanalytic _ (hbound u hu r hr)).continuousAt.comp
        (f := fun t : ℝ => u * (t : ℂ)) (x := r) hc
    exact hcf.continuousWithinAt
  have hmeas : MeasurableSet (⋃ u ∈ U, E u) :=
    MeasurableSet.biUnion U.countable_toSet (fun u hu => (hcompact u hu).measurableSet)
  have hdis : AEDisjoint (μH[1] : Measure ℂ) (inverseLineTruncation p a) (⋃ u ∈ U, E u) := by
    apply measure_mono_null (t := (fun u => f (u * (a : ℂ))) '' (U : Set ℂ))
    · rintro z ⟨hz, hze⟩
      obtain ⟨u, hzu⟩ := Set.mem_iUnion.mp hze
      obtain ⟨hu, hzeu⟩ := Set.mem_iUnion.mp hzu
      have he := core_inter_end_subset_endpoint p hn f a b ha hpower u (hunit u hu) ⟨hz, hzeu⟩
      exact ⟨u, hu, (Set.mem_singleton_iff.mp he).symm⟩
    · exact (U.finite_toSet.image _).measure_zero _
  have hpair : Set.PairwiseDisjoint (U : Set ℂ) E := by
    intro u hu v hv huv
    exact image_ray_segments_disjoint f a b ha hinj u v (hunit u hu) (hunit v hv) huv
  rw [inverse_line_core_and_ends p hn f a b ha hab hinj hpower,
    measure_union₀ hmeas.nullMeasurableSet hdis,
    measure_biUnion_finset hpair (fun u hu => (hcompact u hu).measurableSet)]
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  apply length_image_ray_segment f u (hunit u hu) a b
  · apply hinj.mono
    rintro z ⟨r, hr, rfl⟩
    exact hbound u hu r hr
  · rintro z ⟨r, hr, rfl⟩
    exact hanalytic _ (hbound u hu r hr)
  · rintro z ⟨r, hr, rfl⟩
    exact hderiv _ (hbound u hu r hr)
/-- The real-valued version is obtained only after proving finiteness of
the full inverse length; no infinite ENNReal value is silently discarded. -/
theorem inverse_line_real_length_decomposition (p : ℂ[X]) (hn : 0  <  p.natDegree)
    (f : ℂ → ℂ) (a b : ℝ) (ha : 0  <  a) (hab : a ≤ b)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖})
    (hanalytic : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hderiv : ∀ w, a ≤ ‖w‖ → deriv f w ≠ 0)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    (μH[1] (inverseLineTruncation p b)).toReal = (μH[1] (inverseLineTruncation p a)).toReal +
      ∑ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        ∫ r in a..b, ‖deriv f (u * (r : ℂ))‖ := by
  have heq := inverse_line_length_decomposition p hn f a b ha hab hinj hanalytic hderiv hpower
  have hfinite := inverse_line_segment_length_lt_top p hn (-(b ^ p.natDegree)) (b ^ p.natDegree)
  change μH[1] (inverseLineTruncation p b)  <  ⊤ at hfinite
  rw [heq] at hfinite
  obtain ⟨hcore, hsum⟩ := ENNReal.add_lt_top.mp hfinite
  rw [heq, ENNReal.toReal_add hcore.ne hsum.ne,
    ENNReal.toReal_sum (fun u hu => (ENNReal.sum_lt_top.mp hsum u hu).ne)]
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  have hmeas : AEStronglyMeasurable (fun r : ℝ => deriv f (u * (r : ℂ)))
      (volume.restrict (Set.Icc a b)) :=
    ((measurable_deriv f).comp (continuous_const.mul Complex.continuous_ofReal).measurable).aestronglyMeasurable
  have hi := integral_norm_eq_lintegral_enorm hmeas
  have hi' : (∫ r in Set.Icc a b, ‖deriv f (u * (r : ℂ))‖) =
      (∫⁻ r in Set.Icc a b, (‖deriv f (u * (r : ℂ))‖₊ : ℝ≥0∞)).toReal := by
    simpa only [enorm_eq_nnnorm] using hi
  rw [← hi', integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
end EHP
end
end
-- ===== EHP.DeficitLimit =====
section
noncomputable section
open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal
namespace EHP
/-- After removing the straight-ray contributions, only the integrals
of the speed errors remain. -/
theorem inverse_line_renormalized_identity (p : ℂ[X]) (hn : 0  <  p.natDegree)
    (f : ℂ → ℂ) (a b : ℝ) (ha : 0  <  a) (hab : a ≤ b)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖})
    (hanalytic : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hderiv : ∀ w, a ≤ ‖w‖ → deriv f w ≠ 0)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    2 * p.natDegree * b - (μH[1] (inverseLineTruncation p b)).toReal =
      2 * p.natDegree * a - (μH[1] (inverseLineTruncation p a)).toReal -
        ∑ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
          ∫ r in a..b, (‖deriv f (u * (r : ℂ))‖ - 1) := by
  classical
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  have hn2 : 0  <  2 * p.natDegree := by omega
  have hcard : U.card = 2 * p.natDegree :=
    (Complex.isPrimitiveRoot_exp (2 * p.natDegree) hn2.ne').card_nthRootsFinset
  have hint (u : ℂ) (hu : u ∈ U) :
      IntervalIntegrable (fun r : ℝ => ‖deriv f (u * (r : ℂ))‖) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro r hr
    have hunorm : ‖u‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
    have hbound : a ≤ ‖u * (r : ℂ)‖ := by
      simpa [norm_mul, hunorm, abs_of_pos (ha.trans_le hr.1)] using hr.1
    have hc : ContinuousAt (fun t : ℝ => u * (t : ℂ)) r := by fun_prop
    have hd : ContinuousAt (fun t : ℝ => deriv f (u * (t : ℂ))) r :=
      (hanalytic _ hbound).deriv.continuousAt.comp
        (f := fun t : ℝ => u * (t : ℂ)) (x := r) hc
    exact hd.norm.continuousWithinAt
  have heach (u : ℂ) (hu : u ∈ U) :
      (∫ r in a..b, (‖deriv f (u * (r : ℂ))‖ - 1)) =
        (∫ r in a..b, ‖deriv f (u * (r : ℂ))‖) - (b - a) := by
    rw [intervalIntegral.integral_sub (hint u hu) intervalIntegrable_const]
    simp
  have hsum : (∑ u ∈ U, ∫ r in a..b, (‖deriv f (u * (r : ℂ))‖ - 1)) =
      (∑ u ∈ U, ∫ r in a..b, ‖deriv f (u * (r : ℂ))‖) -
        (2 * p.natDegree : ℝ) * (b - a) := by
    rw [Finset.sum_congr rfl heach, Finset.sum_sub_distrib]
    simp [hcard, nsmul_eq_mul]
    ring
  rw [inverse_line_real_length_decomposition p hn f a b ha hab hinj hanalytic hderiv hpower]
  change _ = _ - ∑ u ∈ U, _
  rw [hsum]
  ring
/-- The manuscript's truncation deficit has a finite real limit. This
statement asserts existence, not its sign or a quantitative lower bound. -/
theorem exists_centered_line_deficit_limit (p : ℂ[X]) (hp : p.Monic)
    (hn : 0  <  p.natDegree) (hcenter : IsCentered p) :
    ∃ D : ℝ, Tendsto
      (fun R : ℝ => 2 * p.natDegree * R - (μH[1] (inverseLineTruncation p R)).toReal)
      atTop (𝓝 D) := by
  classical
  obtain ⟨f, R₀, hR₀, hinj, hall, hcover, hO, hO'⟩ :=
    exists_centered_exterior_cover p hp hn hcenter
  have hi : Tendsto (fun w : ℂ => w⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
    tendsto_inv₀_cobounded
  have hd0 : Tendsto (fun w : ℂ => deriv f w - 1) (Bornology.cobounded ℂ) (𝓝 0) :=
    hO'.trans_tendsto (by simpa using hi.pow 2)
  have hd1 : Tendsto (deriv f) (Bornology.cobounded ℂ) (𝓝 1) := by
    simpa using hd0.add (tendsto_const_nhds (x := (1 : ℂ)))
  obtain ⟨R₁, _, hR₁⟩ := hasBasis_cobounded_norm.mem_iff.mp (hd1.eventually_ne one_ne_zero)
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  have hn2 : 0  <  2 * p.natDegree := by omega
  have hevent : ∀ᶠ a : ℝ in atTop, ∀ u ∈ U,
      IntegrableOn (fun r : ℝ => ‖deriv f (u * (r : ℂ))‖ - 1) (Set.Ici a) ∧
      Tendsto (fun b : ℝ => ∫ r in a..b, (‖deriv f (u * (r : ℂ))‖ - 1))
        atTop (𝓝 (∫ r in Set.Ioi a, (‖deriv f (u * (r : ℂ))‖ - 1))) := by
    apply (eventually_all_finset U).mpr
    intro u hu
    have hunit : ‖u‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
    obtain ⟨R, hR, hlimit⟩ := ray_speed_correction_limit f hO' u hunit
    filter_upwards [eventually_ge_atTop R] with a ha
    exact hlimit a ha
  obtain ⟨a, ha⟩ := (hevent.and (eventually_ge_atTop (max R₀ R₁))).exists
  have hRa : R₀ ≤ a := (le_max_left _ _).trans ha.2
  have hR'a : R₁ ≤ a := (le_max_right _ _).trans ha.2
  have hap : 0  <  a := hR₀.trans_le hRa
  have hinja : Set.InjOn f {w | a ≤ ‖w‖} := by
    apply hinj.mono
    intro w hw
    exact hRa.trans hw
  have hana : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w := fun w hw => (hall w (hRa.trans hw)).1
  have hdera : ∀ w, a ≤ ‖w‖ → deriv f w ≠ 0 := fun w hw => hR₁ (hR'a.trans hw)
  have hpowa : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree :=
    fun w hw => (hall w (hRa.trans hw)).2
  let D : ℝ := 2 * p.natDegree * a - (μH[1] (inverseLineTruncation p a)).toReal -
    ∑ u ∈ U, ∫ r in Set.Ioi a, (‖deriv f (u * (r : ℂ))‖ - 1)
  have hlimit : Tendsto (fun b : ℝ =>
      2 * p.natDegree * a - (μH[1] (inverseLineTruncation p a)).toReal -
        ∑ u ∈ U, ∫ r in a..b, (‖deriv f (u * (r : ℂ))‖ - 1)) atTop (𝓝 D) :=
    tendsto_const_nhds.sub (tendsto_finsetSum U (fun u hu => (ha.1 u hu).2))
  refine ⟨D, hlimit.congr' ?_⟩
  filter_upwards [eventually_ge_atTop a] with b hab
  exact (inverse_line_renormalized_identity p hn f a b hap hab hinja hana hdera hpowa).symm
/-- Translation of the source preserves the length of every truncation,
not just the length of a lemniscate. -/
theorem inverse_line_length_comp_translate (p : ℂ[X]) (c : ℂ) (R : ℝ) :
    μH[1] (inverseLineTruncation (p.comp (X + C c)) R) =
      μH[1] (inverseLineTruncation p R) := by
  have heq : inverseLineTruncation (p.comp (X + C c)) R =
      (fun z : ℂ => z + c) ⁻¹' inverseLineTruncation p R := by
    ext z
    simp [inverseLineTruncation, natDegree_comp_translate, eval_comp]
  have hi : Isometry (fun z : ℂ => z + c) := isometry_add_right c
  have hs : Function.Surjective (fun z : ℂ => z + c) := add_right_surjective c
  rw [heq, hi.hausdorffMeasure_preimage (Or.inr hs)]
  simp [hs.range_eq]
/-- Existence of the finite deficit requires no centering hypothesis. -/
theorem exists_line_deficit_limit (p : ℂ[X]) (hp : p.Monic) (hn : 0  <  p.natDegree) :
    ∃ D : ℝ, Tendsto
      (fun R : ℝ => 2 * p.natDegree * R - (μH[1] (inverseLineTruncation p R)).toReal)
      atTop (𝓝 D) := by
  obtain ⟨hm, hdeg, hc, _⟩ := centeredPolynomial_spec p hp hn
  obtain ⟨D, hD⟩ := exists_centered_line_deficit_limit (centeredPolynomial p) hm
    (by simpa [hdeg] using hn) hc
  refine ⟨D, ?_⟩
  simpa only [centeredPolynomial, natDegree_comp_translate, inverse_line_length_comp_translate] using hD
end EHP
end
end
-- ===== EHP.PolynomialCrofton =====
section
noncomputable section
open Polynomial MeasureTheory Filter Metric Topology
open scoped Topology ENNReal NNReal
namespace EHP
/-- Cauchy--Crofton for every Borel portion of a polynomial inverse real
line. The proof constructs countably many analytic charts and includes
all points above critical values as a finite exceptional set. -/
theorem crofton_polynomial_real_subset (p : ℂ[X]) (hn : 0  <  p.natDegree)
    (S : Set ℂ) (hS : MeasurableSet S) (hreal : ∀ z ∈ S, (p.eval z).im = 0) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount S θ h) = 2 * μH[1] S := by
  classical
  let C := p.eval ⁻¹' criticalValues p
  let G := S \ C
  have hC : C.Finite := critical_fibers_finite p hn
  have hG : MeasurableSet G := hS.diff hC.measurableSet
  have hgood : (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount G θ h) = 2 * μH[1] G := by
    rcases G.eq_empty_or_nonempty with he | hne
    · simp [he, curveIntersectionCount]
    let : Nonempty G := hne.to_subtype
    have hloc (z : G) : ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U ∧ z.1 ∈ U ∧
        {w : ℂ | w ∈ U ∧ (p.eval w).im = 0} ⊆ A.trace :=
      exists_regular_inverse_line_arc p hn z.1 (hreal z.1 z.2.1) z.2.2
    choose A U hU hzU hsub using hloc
    have hcover : G ⊆ ⋃ z : G, U z := by
      intro z hz
      exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩
    obtain ⟨v, hv⟩ := (HereditarilyLindelofSpace.isLindelof G).indexed_countable_subcover
      U hU hcover
    apply crofton_of_countable_analytic_cover G hG (fun i => A (v i))
    intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hv hz)
    exact Set.mem_iUnion.mpr ⟨i, hsub (v i) ⟨hi, hreal z hz.1⟩⟩
  have hD : (S ∩ C).Countable := (hC.inter_of_right S).countable
  have heq : G ∪ (S ∩ C) = S := by
    ext z
    simp only [G, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have h := crofton_union_countable G (S ∩ C) hD hgood
  simpa only [heq] using h
/-- The exact Crofton normalization for the target truncations used in
the line deficit. -/
theorem crofton_inverse_line_truncation (p : ℂ[X]) (hn : 0  <  p.natDegree) (R : ℝ) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount (inverseLineTruncation p R) θ h) =
        2 * μH[1] (inverseLineTruncation p R) := by
  apply crofton_polynomial_real_subset p hn
  · exact p.continuous.measurable
      ((isCompact_Icc.image Complex.continuous_ofReal).measurableSet)
  · intro z hz
    exact ((mem_inverseLineTruncation p R z).mp hz).1
end EHP
end
end
-- ===== EHP.ProjectionBounds =====
section
noncomputable section
open Polynomial MeasureTheory Filter Metric Topology
open scoped Topology ENNReal NNReal
namespace EHP
theorem abs_normalProjection_le (θ : ℝ) (z : ℂ) : |normalProjection θ z| ≤ ‖z‖ := by
  have hunit : ‖Complex.exp (-(θ : ℂ) * Complex.I)‖ = 1 := by
    simpa only [Complex.ofReal_neg] using Complex.norm_exp_ofReal_mul_I (-θ)
  exact (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, hunit, one_mul])
theorem AnalyticArc.projection_bound_subset (A : AnalyticArc) (S : Set ℂ)
    (hS : MeasurableSet S) (hsub : S ⊆ A.trace) (θ : ℝ) :
    (∫⁻ h : ℝ, curveIntersectionCount S θ h) ≤ μH[1] S := by
  obtain ⟨T, hTm, hTI, hT⟩ := A.borel_subset_representation S hS hsub
  have hinjT := A.injective.mono (Set.image_mono hTI)
  have hanT : ∀ z ∈ Complex.ofReal '' T, AnalyticAt ℂ A.map z :=
    fun z hz => A.analytic z (Set.image_mono hTI hz)
  rw [← hT]
  change (∫⁻ h : ℝ, curveIntersectionCount ((fun t : ℝ => A.map t) '' T) θ h) ≤ 
    μH[1] ((fun t : ℝ => A.map t) '' T)
  rw [projection_count_integral_on A.map T hTm hinjT hanT,
    length_image_real_subset A.map A.left A.right T hTm hTI
      A.injective A.analytic A.derivative_ne_zero]
  apply lintegral_mono
  intro t
  exact (ENNReal.ofReal_le_ofReal (abs_normalProjection_le θ (deriv A.map t))).trans_eq
    (by simp [enorm_eq_nnnorm])
theorem projection_properties_of_countable_analytic_cover
    (S : Set ℂ) (hS : MeasurableSet S) (A : ℕ → AnalyticArc)
    (hcover : S ⊆ ⋃ i, (A i).trace) :
    Measurable (fun θ : ℝ => ∫⁻ h : ℝ, curveIntersectionCount S θ h) ∧
      ∀ θ, (∫⁻ h : ℝ, curveIntersectionCount S θ h) ≤ μH[1] S := by
  classical
  let T : ℕ → Set ℂ := fun i => S ∩ disjointed (fun j => (A j).trace) i
  have hTm (i : ℕ) : MeasurableSet (T i) :=
    hS.inter (MeasurableSet.disjointed (fun j => (A j).isCompact_trace.measurableSet) i)
  have hdis : Pairwise (fun i j => Disjoint (T i) (T j)) :=
    pairwise_disjoint_mono (disjoint_disjointed (fun j => (A j).trace))
      (fun _ => Set.inter_subset_right)
  have heq : (⋃ i, T i) = S := by
    rw [← Set.inter_iUnion, iUnion_disjointed, Set.inter_eq_self_of_subset_left hcover]
  have hsub (i : ℕ) : T i ⊆ (A i).trace :=
    Set.inter_subset_right.trans (disjointed_subset _ i)
  have hdata (i : ℕ) := (A i).crofton_subset (T i) (hTm i) (hsub i)
  have hsum (θ : ℝ) : (∫⁻ h : ℝ, curveIntersectionCount S θ h) =
      ∑' i, ∫⁻ h : ℝ, curveIntersectionCount (T i) θ h := by
    rw [← heq]
    simp_rw [curveIntersectionCount_iUnion T hdis]
    exact lintegral_tsum (fun i => (hdata i).1 θ)
  constructor
  · simp_rw [hsum]
    exact Measurable.tsum (fun i => (hdata i).2.1)
  · intro θ
    rw [hsum, ← heq, measure_iUnion hdis hTm]
    apply ENNReal.tsum_le_tsum
    intro i
    exact (A i).projection_bound_subset (T i) (hTm i) (hsub i) θ
theorem polynomial_projection_properties (p : ℂ[X]) (hn : 0  <  p.natDegree)
    (S : Set ℂ) (hS : MeasurableSet S) (hreal : ∀ z ∈ S, (p.eval z).im = 0) :
    Measurable (fun θ : ℝ => ∫⁻ h : ℝ, curveIntersectionCount S θ h) ∧
      ∀ θ, (∫⁻ h : ℝ, curveIntersectionCount S θ h) ≤ μH[1] S := by
  classical
  let C := p.eval ⁻¹' criticalValues p
  let G := S \ C
  have hC : C.Finite := critical_fibers_finite p hn
  have hG : MeasurableSet G := hS.diff hC.measurableSet
  have hgood : Measurable (fun θ : ℝ => ∫⁻ h : ℝ, curveIntersectionCount G θ h) ∧
      ∀ θ, (∫⁻ h : ℝ, curveIntersectionCount G θ h) ≤ μH[1] G := by
    rcases G.eq_empty_or_nonempty with he | hne
    · simp only [he, curveIntersectionCount, Set.mem_empty_iff_false, false_and,
        Set.ofPred_false, Set.encard_empty, ENat.toENNReal_zero, lintegral_zero, measure_empty]
      exact ⟨measurable_const, fun _ => le_rfl⟩
    let : Nonempty G := hne.to_subtype
    have hloc (z : G) : ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U ∧ z.1 ∈ U ∧
        {w : ℂ | w ∈ U ∧ (p.eval w).im = 0} ⊆ A.trace :=
      exists_regular_inverse_line_arc p hn z.1 (hreal z.1 z.2.1) z.2.2
    choose A U hU hzU hsub using hloc
    have hcover : G ⊆ ⋃ z : G, U z := by
      intro z hz
      exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩
    obtain ⟨v, hv⟩ := (HereditarilyLindelofSpace.isLindelof G).indexed_countable_subcover
      U hU hcover
    apply projection_properties_of_countable_analytic_cover G hG (fun i => A (v i))
    intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hv hz)
    exact Set.mem_iUnion.mpr ⟨i, hsub (v i) ⟨hi, hreal z hz.1⟩⟩
  have hD : (S ∩ C).Countable := (hC.inter_of_right S).countable
  have heq : G ∪ (S ∩ C) = S := by
    ext z
    simp only [G, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have hproj (θ : ℝ) : (∫⁻ h : ℝ, curveIntersectionCount S θ h) =
      ∫⁻ h : ℝ, curveIntersectionCount G θ h := by
    rw [← heq, projection_integral_union_countable G (S ∩ C) hD]
  constructor
  · simpa only [funext hproj] using hgood.1
  · intro θ
    rw [hproj]
    exact (hgood.2 θ).trans (measure_mono Set.sdiff_subset)
end EHP
end
end
-- ===== EHP.IntersectionBounds =====
section
noncomputable section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem normalProjection_rotated_line (θ h x : ℝ) :
    normalProjection θ
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) = h := by
  unfold normalProjection
  rw [← mul_assoc, ← Complex.exp_add]
  simp
theorem exists_rotated_line_parameter (θ h : ℝ) (z : ℂ)
    (hz : normalProjection θ z = h) :
    ∃ x : ℝ, Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I) = z := by
  let w := Complex.exp (-(θ : ℂ) * Complex.I) * z
  have him : w.im = h := hz
  refine ⟨w.re, ?_⟩
  rw [← him, Complex.re_add_im]
  dsimp [w]
  rw [← mul_assoc, ← Complex.exp_add]
  simp
/-- The geometric intersection set is exactly the injective image of
the real zeros of the corresponding real slice. -/
theorem polynomial_intersection_count_eq (p : ℂ[X]) (θ h : ℝ) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h =
      ((sliceIntersectionParameters p (Complex.exp ((θ : ℂ) * Complex.I)) h).encard :
        ℝ≥0∞) := by
  let g : ℝ → ℂ := fun x => Complex.exp ((θ : ℂ) * Complex.I) *
    ((x : ℂ) + (h : ℂ) * Complex.I)
  have hinj : Function.Injective g := by
    intro x y hxy
    exact Complex.ofReal_injective (add_right_cancel
      (mul_left_cancel₀ (Complex.exp_ne_zero _) hxy))
  have heq : {z : ℂ | (p.eval z).im = 0 ∧ normalProjection θ z = h} =
      g '' sliceIntersectionParameters p (Complex.exp ((θ : ℂ) * Complex.I)) h := by
    ext z
    constructor
    · rintro ⟨hpz, hproj⟩
      obtain ⟨x, hx⟩ := exists_rotated_line_parameter θ h z hproj
      exact ⟨x, by simpa only [sliceIntersectionParameters, Set.mem_ofPred_eq, hx] using hpz, hx⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, normalProjection_rotated_line θ h x⟩
  unfold curveIntersectionCount
  change (({z : ℂ | (p.eval z).im = 0 ∧ normalProjection θ z = h}).encard : ℝ≥0∞) = _
  rw [heq, hinj.encard_image]
theorem ae_polynomial_intersection_bound (p : ℂ[X]) (hp : p.Monic)
    (hn : 0  <  p.natDegree) :
    ∀ᵐ θ : ℝ, ∀ h : ℝ,
      curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h ≤ p.natDegree := by
  filter_upwards [ae_realSlice_intersection_bound p hp hn] with θ hθ
  intro h
  obtain ⟨hfinite, hcard⟩ := hθ h
  rw [polynomial_intersection_count_eq, ← hfinite.cast_ncard_eq]
  exact_mod_cast hcard
theorem curveIntersectionCount_mono {S T : Set ℂ} (hST : S ⊆ T) (θ h : ℝ) :
    curveIntersectionCount S θ h ≤ curveIntersectionCount T θ h := by
  apply ENat.toENNReal_mono
  exact Set.encard_mono (fun z hz => ⟨hST hz.1, hz.2⟩)
theorem ae_polynomial_subset_intersection_bound (p : ℂ[X]) (hp : p.Monic)
    (hn : 0  <  p.natDegree) (S : Set ℂ)
    (hS : S ⊆ {z : ℂ | (p.eval z).im = 0}) :
    ∀ᵐ θ : ℝ, ∀ h : ℝ, curveIntersectionCount S θ h ≤ p.natDegree := by
  filter_upwards [ae_polynomial_intersection_bound p hp hn] with θ hθ
  exact fun h => (curveIntersectionCount_mono hS θ h).trans (hθ h)
end EHP
end
end
-- ===== EHP.ProjectionMeasurability =====
section
noncomputable section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem projection_count_ae_union_countable (S D : Set ℂ) (hD : D.Countable) (θ : ℝ) :
    curveIntersectionCount (S ∪ D) θ =ᵐ[volume] curveIntersectionCount S θ := by
  have hnull : volume (normalProjection θ '' D) = 0 :=
    (hD.image _).measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hnull] with h hh
  unfold curveIntersectionCount
  congr 2
  ext z
  constructor
  · rintro ⟨hz | hz, heq⟩
    · exact ⟨hz, heq⟩
    · exact (hh ⟨z, hz, heq⟩).elim
  · rintro ⟨hz, heq⟩
    exact ⟨Or.inl hz, heq⟩
theorem projection_count_measurable_of_analytic_cover
    (S : Set ℂ) (hS : MeasurableSet S) (A : ℕ → AnalyticArc)
    (hcover : S ⊆ ⋃ i, (A i).trace) (θ : ℝ) :
    AEMeasurable (curveIntersectionCount S θ) volume := by
  let T : ℕ → Set ℂ := fun i => S ∩ disjointed (fun j => (A j).trace) i
  have hTm (i : ℕ) : MeasurableSet (T i) :=
    hS.inter (MeasurableSet.disjointed (fun j => (A j).isCompact_trace.measurableSet) i)
  have hdis : Pairwise (fun i j => Disjoint (T i) (T j)) :=
    pairwise_disjoint_mono (disjoint_disjointed (fun j => (A j).trace))
      (fun _ => Set.inter_subset_right)
  have heq : (⋃ i, T i) = S := by
    rw [← Set.inter_iUnion, iUnion_disjointed, Set.inter_eq_self_of_subset_left hcover]
  have hsub (i : ℕ) : T i ⊆ (A i).trace :=
    Set.inter_subset_right.trans (disjointed_subset _ i)
  have heqf : curveIntersectionCount S θ =
      (fun h => ∑' i, curveIntersectionCount (T i) θ h) := by
    funext h
    rw [← heq, curveIntersectionCount_iUnion T hdis]
  rw [heqf]
  exact AEMeasurable.tsum (fun i => ((A i).crofton_subset (T i) (hTm i) (hsub i)).1 θ)
theorem polynomial_projection_count_aemeasurable (p : ℂ[X]) (hn : 0  <  p.natDegree)
    (S : Set ℂ) (hS : MeasurableSet S) (hreal : ∀ z ∈ S, (p.eval z).im = 0) (θ : ℝ) :
    AEMeasurable (curveIntersectionCount S θ) volume := by
  classical
  let C := p.eval ⁻¹' criticalValues p
  let G := S \ C
  have hC : C.Finite := critical_fibers_finite p hn
  have hG : MeasurableSet G := hS.diff hC.measurableSet
  have hgood : AEMeasurable (curveIntersectionCount G θ) volume := by
    rcases G.eq_empty_or_nonempty with he | hne
    · have hc : curveIntersectionCount G θ = (fun _ : ℝ => (0 : ℝ≥0∞)) := by
        funext h
        simp [he, curveIntersectionCount]
      rw [hc]
      exact aemeasurable_const
    let : Nonempty G := hne.to_subtype
    have hloc (z : G) : ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U ∧ z.1 ∈ U ∧
        {w : ℂ | w ∈ U ∧ (p.eval w).im = 0} ⊆ A.trace :=
      exists_regular_inverse_line_arc p hn z.1 (hreal z.1 z.2.1) z.2.2
    choose A U hU hzU hsub using hloc
    have hcover : G ⊆ ⋃ z : G, U z := by
      intro z hz
      exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩
    obtain ⟨v, hv⟩ := (HereditarilyLindelofSpace.isLindelof G).indexed_countable_subcover
      U hU hcover
    apply projection_count_measurable_of_analytic_cover G hG (fun i => A (v i)) ?_ θ
    intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hv hz)
    exact Set.mem_iUnion.mpr ⟨i, hsub (v i) ⟨hi, hreal z hz.1⟩⟩
  have hD : (S ∩ C).Countable := (hC.inter_of_right S).countable
  have heq : G ∪ (S ∩ C) = S := by
    ext z
    simp only [G, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have hae := projection_count_ae_union_countable G (S ∩ C) hD θ
  rw [heq] at hae
  exact hgood.congr hae.symm
theorem curveIntersectionCount_union {S T : Set ℂ} (hdis : Disjoint S T) (θ h : ℝ) :
    curveIntersectionCount (S ∪ T) θ h =
      curveIntersectionCount S θ h + curveIntersectionCount T θ h := by
  have heq : {z : ℂ | z ∈ S ∪ T ∧ normalProjection θ z = h} =
      {z : ℂ | z ∈ S ∧ normalProjection θ z = h} ∪
      {z : ℂ | z ∈ T ∧ normalProjection θ z = h} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    tauto
  have hd : Disjoint {z : ℂ | z ∈ S ∧ normalProjection θ z = h}
      {z : ℂ | z ∈ T ∧ normalProjection θ z = h} :=
    hdis.mono (fun z hz => hz.1) (fun z hz => hz.1)
  unfold curveIntersectionCount
  rw [heq, Set.encard_union_eq hd, ENat.toENNReal_add]
/-- Intersections confined to a countable set do not obstruct additivity
of the integrated projection counts. -/
theorem projection_integral_union (S T : Set ℂ) (hinter : (S ∩ T).Countable)
    (θ : ℝ) (hS : AEMeasurable (curveIntersectionCount S θ) volume)
    (_hT : AEMeasurable (curveIntersectionCount T θ) volume) :
    (∫⁻ h : ℝ, curveIntersectionCount (S ∪ T) θ h) =
      (∫⁻ h : ℝ, curveIntersectionCount S θ h) +
        ∫⁻ h : ℝ, curveIntersectionCount T θ h := by
  have hnull : volume (normalProjection θ '' (S ∩ T)) = 0 :=
    (hinter.image _).measure_zero volume
  have hae : curveIntersectionCount (S ∪ T) θ =ᵐ[volume]
      fun h => curveIntersectionCount S θ h + curveIntersectionCount T θ h := by
    filter_upwards [compl_mem_ae_iff.mpr hnull] with h hh
    have heq : {z : ℂ | z ∈ S ∪ T ∧ normalProjection θ z = h} =
        {z : ℂ | z ∈ S ∧ normalProjection θ z = h} ∪
        {z : ℂ | z ∈ T ∧ normalProjection θ z = h} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      tauto
    have hd : Disjoint {z : ℂ | z ∈ S ∧ normalProjection θ z = h}
        {z : ℂ | z ∈ T ∧ normalProjection θ z = h} := by
      rw [Set.disjoint_left]
      intro z hz ht
      exact hh ⟨z, ⟨hz.1, ht.1⟩, hz.2⟩
    unfold curveIntersectionCount
    rw [heq, Set.encard_union_eq hd, ENat.toENNReal_add]
  rw [lintegral_congr_ae hae, lintegral_add_left' hS]
theorem curveIntersectionCount_biUnion_finset {ι : Type*} (I : Finset ι)
    (S : ι → Set ℂ) (hdis : Set.PairwiseDisjoint (I : Set ι) S) (θ h : ℝ) :
    curveIntersectionCount (⋃ i ∈ I, S i) θ h =
      ∑ i ∈ I, curveIntersectionCount (S i) θ h := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [curveIntersectionCount]
  | @insert i I hi ih =>
    have hd : Disjoint (S i) (⋃ j ∈ I, S j) := by
      rw [Set.disjoint_iUnion_right]
      intro j
      rw [Set.disjoint_iUnion_right]
      intro hj
      exact hdis (by simp) (by simp [hj]) (by intro he; exact hi (he ▸ hj))
    have hI : Set.PairwiseDisjoint (I : Set ι) S := by
      intro j hj k hk hjk
      exact hdis (Finset.mem_insert_of_mem hj) (Finset.mem_insert_of_mem hk) hjk
    simpa only [Finset.set_biUnion_insert, Finset.sum_insert hi,
      curveIntersectionCount_union hd] using congrArg
        (fun t => curveIntersectionCount (S i) θ h + t) (ih hI)
theorem projection_integral_biUnion_finset {ι : Type*} (I : Finset ι)
    (S : ι → Set ℂ) (hdis : Set.PairwiseDisjoint (I : Set ι) S)
    (θ : ℝ) (hm : ∀ i ∈ I, AEMeasurable (curveIntersectionCount (S i) θ) volume) :
    (∫⁻ h : ℝ, curveIntersectionCount (⋃ i ∈ I, S i) θ h) =
      ∑ i ∈ I, ∫⁻ h : ℝ, curveIntersectionCount (S i) θ h := by
  simp_rw [curveIntersectionCount_biUnion_finset I S hdis]
  exact lintegral_finsetSum' I hm
end EHP
end
end
-- ===== EHP.ProjectedEnds =====
section
noncomputable section
open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal
namespace EHP
theorem normalProjection_sub (θ : ℝ) (z w : ℂ) :
    normalProjection θ (z - w) = normalProjection θ z - normalProjection θ w := by
  simp [normalProjection, mul_sub, Complex.sub_im]
/-- The projection error is controlled by the same derivative error in
every direction, including directions parallel to an asymptotic ray. -/
theorem projected_speed_error_bound (θ : ℝ) (u v : ℂ) (hu : ‖u‖ = 1) :
    abs (|normalProjection θ (u * v)| - |normalProjection θ u|) ≤ ‖v - 1‖ := by
  calc
    _ ≤ |normalProjection θ (u * v) - normalProjection θ u| :=
      abs_abs_sub_abs_le_abs_sub _ _
    _ = |normalProjection θ (u * v - u)| := by rw [normalProjection_sub]
    _ ≤ ‖u * v - u‖ := abs_normalProjection_le θ _
    _ = ‖v - 1‖ := by rw [← mul_sub_one, norm_mul, hu, one_mul]
theorem projection_count_ray_segment (f : ℂ → ℂ) (u : ℂ) (hu : u ≠ 0)
    (a b θ : ℝ)
    (hinj : Set.InjOn f ((fun r : ℝ => u * (r : ℂ)) '' Set.Icc a b))
    (han : ∀ z ∈ (fun r : ℝ => u * (r : ℂ)) '' Set.Icc a b, AnalyticAt ℂ f z) :
    (∫⁻ h : ℝ,
      curveIntersectionCount ((fun r : ℝ => f (u * (r : ℂ))) '' Set.Icc a b) θ h) =
      ∫⁻ r in Set.Icc a b, ENNReal.ofReal |normalProjection θ (u * deriv f (u * (r : ℂ)))| := by
  let g : ℂ → ℂ := fun z => f (u * z)
  have hgi : Set.InjOn g (Complex.ofReal '' Set.Icc a b) := by
    rintro z ⟨r, hr, rfl⟩ w ⟨s, hs, rfl⟩ heq
    exact mul_left_cancel₀ hu (hinj ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩ heq)
  have hga : ∀ z ∈ Complex.ofReal '' Set.Icc a b, AnalyticAt ℂ g z := by
    rintro z ⟨r, hr, rfl⟩
    exact (han _ ⟨r, hr, rfl⟩).comp (analyticAt_const.mul analyticAt_id)
  have hgd (r : ℝ) (hr : r ∈ Set.Icc a b) :
      deriv g (r : ℂ) = u * deriv f (u * (r : ℂ)) := by
    have h := (han _ ⟨r, hr, rfl⟩).hasStrictDerivAt.comp (r : ℂ)
      ((hasStrictDerivAt_id (r : ℂ)).const_mul u)
    simpa only [g, Function.comp_def, mul_one, mul_comm] using h.hasDerivAt.deriv
  have heq := projection_count_integral g a b θ hgi hga
  change (∫⁻ h : ℝ, curveIntersectionCount ((fun t : ℝ => g t) '' Set.Icc a b) θ h) = _
  rw [heq]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro r hr
  dsimp only
  rw [hgd r hr]
theorem ray_derivative_error_integrableAtFilter (f : ℂ → ℂ)
    (hO : (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2))
    (u : ℂ) (hu : ‖u‖ = 1) :
    IntegrableAtFilter (fun r : ℝ => ‖deriv f (u * (r : ℂ)) - 1‖) atTop := by
  have hm : Measurable (fun r : ℝ => ‖deriv f (u * (r : ℂ)) - 1‖) :=
    (((measurable_deriv f).comp
      (continuous_const.mul Complex.continuous_ofReal).measurable).sub measurable_const).norm
  have hc : IntegrableAtFilter (fun r : ℝ => (r⁻¹)^2) atTop := by
    have h : IntegrableAtFilter (fun r : ℝ => r ^ (-2 : ℝ)) atTop :=
      integrableAtFilter_rpow_atTop_iff.mpr (by norm_num)
    simpa only [Real.rpow_neg_ofNat, zpow_neg, zpow_ofNat, inv_pow] using h
  have ho : (fun r : ℝ => ‖deriv f (u * (r : ℂ)) - 1‖) =O[atTop]
      (fun r : ℝ => (r⁻¹)^2) := by
    obtain ⟨C, hC⟩ := isBigO_iff.mp (hO.comp_tendsto (tendsto_unit_ray_cobounded u hu))
    apply isBigO_iff.mpr
    refine ⟨C, ?_⟩
    filter_upwards [hC] with r hr
    simpa [norm_pow, norm_inv, hu] using hr
  exact ho.integrableAtFilter hm.stronglyMeasurable.stronglyMeasurableAtFilter hc
/-- One starting radius works for all projection directions. -/
theorem projected_ray_error_integrable (f : ℂ → ℂ)
    (hO : (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2))
    (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ R : ℝ, 0  <  R ∧ ∀ a : ℝ, R ≤ a →
      IntegrableOn (fun r : ℝ => ‖deriv f (u * (r : ℂ)) - 1‖) (Set.Ici a) ∧
      ∀ θ : ℝ, IntegrableOn
        (fun r : ℝ => |normalProjection θ (u * deriv f (u * (r : ℂ)))| -
          |normalProjection θ u|) (Set.Ici a) := by
  obtain ⟨R, hR⟩ := integrableAtFilter_atTop_iff.mp
    (ray_derivative_error_integrableAtFilter f hO u hu)
  refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro a ha
  have hint := hR.mono_set (Set.Ici_subset_Ici.mpr ((le_max_left R 1).trans ha))
  refine ⟨hint, fun θ => ?_⟩
  have hm : Measurable (fun r : ℝ => |normalProjection θ (u * deriv f (u * (r : ℂ)))| -
      |normalProjection θ u|) := by
    unfold normalProjection
    apply Measurable.sub _ measurable_const
    apply continuous_abs.measurable.comp
    apply Complex.continuous_im.measurable.comp
    exact measurable_const.mul (measurable_const.mul
      ((measurable_deriv f).comp (continuous_const.mul Complex.continuous_ofReal).measurable))
  apply hint.mono' hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun r => by
    simpa only [Real.norm_eq_abs] using projected_speed_error_bound θ u
      (deriv f (u * (r : ℂ))) hu)
end EHP
end
end
-- ===== EHP.ProjectionDecomposition =====
section
noncomputable section
open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal
namespace EHP
/-- The projection version of the core/end decomposition. Each end
contributes its absolute projected velocity, and shared endpoints have
zero measure in the offset variable. -/
theorem inverse_line_projection_decomposition (p : ℂ[X]) (hn : 0  <  p.natDegree)
    (f : ℂ → ℂ) (a b θ : ℝ) (ha : 0  <  a) (hab : a ≤ b)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖})
    (hanalytic : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    (∫⁻ h : ℝ, curveIntersectionCount (inverseLineTruncation p b) θ h) =
      (∫⁻ h : ℝ, curveIntersectionCount (inverseLineTruncation p a) θ h) +
      ∑ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        ∫⁻ r in Set.Icc a b,
          ENNReal.ofReal |normalProjection θ (u * deriv f (u * (r : ℂ)))| := by
  classical
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  let E : ℂ → Set ℂ := fun u => (fun r : ℝ => f (u * (r : ℂ))) '' Set.Icc a b
  have hn2 : 0  <  2 * p.natDegree := by omega
  have hunit (u : ℂ) (hu : u ∈ U) : ‖u‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
  have hbound (u : ℂ) (hu : u ∈ U) (r : ℝ) (hr : r ∈ Set.Icc a b) : a ≤ ‖u * (r : ℂ)‖ := by
    simpa [norm_mul, hunit u hu, abs_of_pos (ha.trans_le hr.1)] using hr.1
  have hcompact (u : ℂ) (hu : u ∈ U) : IsCompact (E u) := by
    apply isCompact_Icc.image_of_continuousOn
    intro r hr
    have hc : ContinuousAt (fun t : ℝ => u * (t : ℂ)) r := by fun_prop
    exact ((hanalytic _ (hbound u hu r hr)).continuousAt.comp
      (f := fun t : ℝ => u * (t : ℂ)) (x := r) hc).continuousWithinAt
  have heq : inverseLineTruncation p b = inverseLineTruncation p a ∪ ⋃ u ∈ U, E u :=
    inverse_line_core_and_ends p hn f a b ha hab hinj hpower
  have hreal (u : ℂ) (hu : u ∈ U) : ∀ z ∈ E u, (p.eval z).im = 0 := by
    intro z hz
    have hzΓ : z ∈ inverseLineTruncation p b := by
      rw [heq]
      exact Or.inr (Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu, hz⟩⟩)
    exact ((mem_inverseLineTruncation p b z).mp hzΓ).1
  have hcount (u : ℂ) (hu : u ∈ U) : AEMeasurable (curveIntersectionCount (E u) θ) volume :=
    polynomial_projection_count_aemeasurable p hn (E u) (hcompact u hu).measurableSet
      (hreal u hu) θ
  have hmeas : MeasurableSet (⋃ u ∈ U, E u) :=
    MeasurableSet.biUnion U.countable_toSet (fun u hu => (hcompact u hu).measurableSet)
  have hcountAll : AEMeasurable (curveIntersectionCount (⋃ u ∈ U, E u) θ) volume := by
    apply polynomial_projection_count_aemeasurable p hn _ hmeas ?_ θ
    intro z hz
    obtain ⟨u, hzu⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hu, hzE⟩ := Set.mem_iUnion.mp hzu
    exact hreal u hu z hzE
  have hcore : AEMeasurable (curveIntersectionCount (inverseLineTruncation p a) θ) volume := by
    apply polynomial_projection_count_aemeasurable p hn
    · exact p.continuous.measurable
        ((isCompact_Icc.image Complex.continuous_ofReal).measurableSet)
    · intro z hz
      exact ((mem_inverseLineTruncation p a z).mp hz).1
  have hinter : (inverseLineTruncation p a ∩ ⋃ u ∈ U, E u).Countable := by
    apply ((U.finite_toSet.image (fun u => f (u * (a : ℂ)))).countable).mono
    rintro z ⟨hz, hze⟩
    obtain ⟨u, hzu⟩ := Set.mem_iUnion.mp hze
    obtain ⟨hu, hzeu⟩ := Set.mem_iUnion.mp hzu
    have he := core_inter_end_subset_endpoint p hn f a b ha hpower u (hunit u hu) ⟨hz, hzeu⟩
    exact ⟨u, hu, (Set.mem_singleton_iff.mp he).symm⟩
  have hpair : Set.PairwiseDisjoint (U : Set ℂ) E := by
    intro u hu v hv huv
    exact image_ray_segments_disjoint f a b ha hinj u v (hunit u hu) (hunit v hv) huv
  rw [heq, projection_integral_union _ _ hinter θ hcore hcountAll,
    projection_integral_biUnion_finset U E hpair θ hcount]
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  apply projection_count_ray_segment f u (by
    intro hz
    simpa [hz] using hunit u hu) a b θ
  · apply hinj.mono
    rintro z ⟨r, hr, rfl⟩
    exact hbound u hu r hr
  · rintro z ⟨r, hr, rfl⟩
    exact hanalytic _ (hbound u hu r hr)
end EHP
end
end
-- ===== EHP.ProjectedTail =====
section
noncomputable section
open MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal
namespace EHP
theorem continuous_normalProjection (θ : ℝ) : Continuous (normalProjection θ) := by
  unfold normalProjection
  fun_prop
theorem normalProjection_mul_real (θ : ℝ) (u : ℂ) (r : ℝ) :
    normalProjection θ (u * (r : ℂ)) = r * normalProjection θ u := by
  simp [normalProjection, Complex.mul_im, mul_comm]
  ring
theorem exterior_derivative_tendsto_one (f : ℂ → ℂ)
    (hO : (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2)) :
    Tendsto (deriv f) (Bornology.cobounded ℂ) (𝓝 1) := by
  have hi : Tendsto (fun w : ℂ => w⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
    tendsto_inv₀_cobounded
  have hd : Tendsto (fun w : ℂ => deriv f w - 1) (Bornology.cobounded ℂ) (𝓝 0) :=
    hO.trans_tendsto (by simpa using hi.pow 2)
  simpa using hd.add (tendsto_const_nhds (x := (1 : ℂ)))
theorem projected_ray_position_error_tendsto_zero (f : ℂ → ℂ)
    (hO : (fun w : ℂ => f w - w) =O[Bornology.cobounded ℂ] (fun w : ℂ => w⁻¹))
    (u : ℂ) (hu : ‖u‖ = 1) (θ : ℝ) :
    Tendsto (fun r : ℝ => normalProjection θ (f (u * (r : ℂ))) -
      r * normalProjection θ u) atTop (𝓝 0) := by
  have hz : Tendsto (fun w : ℂ => f w - w) (Bornology.cobounded ℂ) (𝓝 0) :=
    hO.trans_tendsto tendsto_inv₀_cobounded
  have h := (continuous_normalProjection θ).continuousAt.tendsto.comp
    (hz.comp (tendsto_unit_ray_cobounded u hu))
  change Tendsto (fun r : ℝ => normalProjection θ (f (u * (r : ℂ)) - u * (r : ℂ)))
    atTop (𝓝 (normalProjection θ 0)) at h
  have hzero : normalProjection θ 0 = 0 := by simp [normalProjection]
  simpa only [normalProjection_sub, normalProjection_mul_real, hzero] using h
theorem hasStrictDerivAt_projected_ray (f : ℂ → ℂ) (u : ℂ) (θ r : ℝ)
    (hf : AnalyticAt ℂ f (u * (r : ℂ))) :
    HasStrictDerivAt (fun t : ℝ => normalProjection θ (f (u * (t : ℂ))))
      (normalProjection θ (u * deriv f (u * (r : ℂ)))) r := by
  have h := (hf.hasStrictDerivAt.comp (r : ℂ)
    ((hasStrictDerivAt_id (r : ℂ)).const_mul u)).const_mul
      (Complex.exp (-(θ : ℂ) * Complex.I))
  have hh := hasStrictDerivAt_im_comp_ofReal h
  simpa only [Function.comp_def, normalProjection, mul_one, mul_comm (deriv f _) u] using hh
/-- In any direction not parallel to the asymptotic ray, its oriented
projection is strictly increasing sufficiently far out. -/
theorem projected_ray_eventually_strictMono (f : ℂ → ℂ) (R₀ : ℝ)
    (han : ∀ w : ℂ, R₀ ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hO : (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2))
    (u : ℂ) (hu : ‖u‖ = 1) (θ ε : ℝ) (hε : 0  <  ε * normalProjection θ u) :
    ∃ R : ℝ, 0  <  R ∧ R₀ ≤ R ∧
      StrictMonoOn (fun r : ℝ => ε * normalProjection θ (f (u * (r : ℂ)))) (Set.Ici R) ∧
      ContinuousOn (fun r : ℝ => ε * normalProjection θ (f (u * (r : ℂ)))) (Set.Ici R) := by
  have hd := (exterior_derivative_tendsto_one f hO).comp (tendsto_unit_ray_cobounded u hu)
  have hc : Continuous (fun v : ℂ => ε * normalProjection θ (u * v)) := by
    exact continuous_const.mul ((continuous_normalProjection θ).comp (continuous_const.mul continuous_id))
  have hpos : ∀ᶠ r : ℝ in atTop,
      0  <  ε * normalProjection θ (u * deriv f (u * (r : ℂ))) := by
    have ht := hc.continuousAt.tendsto.comp hd
    apply ht.eventually
    simpa using lt_mem_nhds hε
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp hpos
  let R := max 1 (max R₀ R₁)
  have hR : 0  <  R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR₀ : R₀ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR₁' : R₁ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hder (r : ℝ) (hr : r ∈ Set.Ici R) :
      HasStrictDerivAt (fun t : ℝ => ε * normalProjection θ (f (u * (t : ℂ))))
        (ε * normalProjection θ (u * deriv f (u * (r : ℂ)))) r := by
    apply (hasStrictDerivAt_projected_ray f u θ r ?_).const_mul ε
    apply han
    simpa [norm_mul, hu, abs_of_pos (hR.trans_le hr)] using hR₀.trans hr
  have hcont : ContinuousOn (fun r : ℝ => ε * normalProjection θ (f (u * (r : ℂ))))
      (Set.Ici R) := fun r hr => (hder r hr).hasDerivAt.continuousAt.continuousWithinAt
  refine ⟨R, hR, hR₀, ?_, hcont⟩
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici R) hcont
  · intro r hr
    exact (hder r (interior_subset hr)).hasDerivAt.hasDerivWithinAt
  · intro r hr
    exact hR₁ r (hR₁'.trans (interior_subset hr))
theorem projected_ray_tendsto_atTop (f : ℂ → ℂ)
    (hO : (fun w : ℂ => f w - w) =O[Bornology.cobounded ℂ] (fun w : ℂ => w⁻¹))
    (u : ℂ) (hu : ‖u‖ = 1) (θ ε : ℝ) (hε : 0  <  ε * normalProjection θ u) :
    Tendsto (fun r : ℝ => ε * normalProjection θ (f (u * (r : ℂ)))) atTop atTop := by
  have herr := (projected_ray_position_error_tendsto_zero f hO u hu θ).const_mul ε
  have hlin : Tendsto (fun r : ℝ => (ε * normalProjection θ u) * r) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hε).mpr tendsto_id
  have h := hlin.atTop_add herr
  convert h using 1
  funext r
  ring
end EHP
end
end
-- ===== EHP.ProjectionReal =====
section
noncomputable section
open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal
namespace EHP
def projectionLength (S : Set ℂ) (θ : ℝ) : ℝ :=
  (∫⁻ h : ℝ, curveIntersectionCount S θ h).toReal
theorem projectionLength_nonneg (S : Set ℂ) (θ : ℝ) : 0 ≤ projectionLength S θ :=
  ENNReal.toReal_nonneg
theorem polynomial_projectionLength_bound (p : ℂ[X]) (hn : 0  <  p.natDegree)
    (S : Set ℂ) (hS : MeasurableSet S) (hreal : ∀ z ∈ S, (p.eval z).im = 0)
    (hfinite : μH[1] S  <  ⊤) (θ : ℝ) :
    projectionLength S θ ≤ (μH[1] S).toReal :=
  ENNReal.toReal_mono hfinite.ne ((polynomial_projection_properties p hn S hS hreal).2 θ)
theorem polynomial_projectionLength_integrable (p : ℂ[X]) (hn : 0  <  p.natDegree)
    (S : Set ℂ) (hS : MeasurableSet S) (hreal : ∀ z ∈ S, (p.eval z).im = 0)
    (hfinite : μH[1] S  <  ⊤) :
    IntegrableOn (projectionLength S) (Set.Icc (0 : ℝ) Real.pi) := by
  apply integrable_toReal_of_lintegral_ne_top
    (polynomial_projection_properties p hn S hS hreal).1.aemeasurable
  rw [crofton_polynomial_real_subset p hn S hS hreal]
  exact ENNReal.mul_ne_top (by norm_num) hfinite.ne
theorem integral_polynomial_projectionLength (p : ℂ[X]) (hn : 0  <  p.natDegree)
    (S : Set ℂ) (hS : MeasurableSet S) (hreal : ∀ z ∈ S, (p.eval z).im = 0)
    (hfinite : μH[1] S  <  ⊤) :
    (∫ θ in Set.Icc (0 : ℝ) Real.pi, projectionLength S θ) = 2 * (μH[1] S).toReal := by
  have hdata := polynomial_projection_properties p hn S hS hreal
  unfold projectionLength
  rw [integral_toReal hdata.1.aemeasurable
    (Filter.Eventually.of_forall (fun θ => (hdata.2 θ).trans_lt hfinite)),
    crofton_polynomial_real_subset p hn S hS hreal, ENNReal.toReal_mul]
  norm_num
theorem inverse_line_real_projection_decomposition (p : ℂ[X]) (hn : 0  <  p.natDegree)
    (f : ℂ → ℂ) (a b θ : ℝ) (ha : 0  <  a) (hab : a ≤ b)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖})
    (hanalytic : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    projectionLength (inverseLineTruncation p b) θ =
      projectionLength (inverseLineTruncation p a) θ +
      ∑ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        ∫ r in a..b, |normalProjection θ (u * deriv f (u * (r : ℂ)))| := by
  have heq := inverse_line_projection_decomposition p hn f a b θ ha hab hinj hanalytic hpower
  have hmeas : MeasurableSet (inverseLineTruncation p b) := p.continuous.measurable
    ((isCompact_Icc.image Complex.continuous_ofReal).measurableSet)
  have hreal : ∀ z ∈ inverseLineTruncation p b, (p.eval z).im = 0 :=
    fun z hz => ((mem_inverseLineTruncation p b z).mp hz).1
  have hfinite : (∫⁻ h : ℝ, curveIntersectionCount (inverseLineTruncation p b) θ h)  <  ⊤ :=
    ((polynomial_projection_properties p hn _ hmeas hreal).2 θ).trans_lt
      (inverse_line_segment_length_lt_top p hn (-(b ^ p.natDegree)) (b ^ p.natDegree))
  rw [heq] at hfinite
  obtain ⟨hcore, hsum⟩ := ENNReal.add_lt_top.mp hfinite
  unfold projectionLength
  rw [heq, ENNReal.toReal_add hcore.ne hsum.ne,
    ENNReal.toReal_sum (fun u hu => (ENNReal.sum_lt_top.mp hsum u hu).ne)]
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  have hm : Measurable (fun r : ℝ => |normalProjection θ (u * deriv f (u * (r : ℂ)))|) :=
    continuous_abs.measurable.comp ((continuous_normalProjection θ).measurable.comp
      (measurable_const.mul ((measurable_deriv f).comp
        (continuous_const.mul Complex.continuous_ofReal).measurable)))
  have hi := integral_eq_lintegral_of_nonneg_ae
    (μ := volume.restrict (Set.Icc a b))
    (Filter.Eventually.of_forall (fun r : ℝ => abs_nonneg
      (normalProjection θ (u * deriv f (u * (r : ℂ)))))) hm.aestronglyMeasurable
  rw [← hi, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
end EHP
end
end
-- ===== EHP.ProjectionDeficitLimit =====
section
noncomputable section
open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal
namespace EHP
def modelProjectionSlope (n : ℕ) (θ : ℝ) : ℝ :=
  ∑ u ∈ nthRootsFinset (2 * n) (1 : ℂ), |normalProjection θ u|
theorem modelProjectionSlope_nonneg (n : ℕ) (θ : ℝ) : 0 ≤ modelProjectionSlope n θ :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)
theorem modelProjectionSlope_le (n : ℕ) (hn : 0  <  n) (θ : ℝ) :
    modelProjectionSlope n θ ≤ 2 * n := by
  have hn2 : 0  <  2 * n := by omega
  have hcard : (nthRootsFinset (2 * n) (1 : ℂ)).card = 2 * n :=
    (Complex.isPrimitiveRoot_exp (2 * n) hn2.ne').card_nthRootsFinset
  calc
    _ ≤ ∑ u ∈ nthRootsFinset (2 * n) (1 : ℂ), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro u hu
      exact (abs_normalProjection_le θ u).trans_eq
        (Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne')
    _ = 2 * n := by simp [hcard]
theorem inverse_line_projection_renormalized_identity (p : ℂ[X]) (hn : 0  <  p.natDegree)
    (f : ℂ → ℂ) (a b θ : ℝ) (ha : 0  <  a) (hab : a ≤ b)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖})
    (hanalytic : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    modelProjectionSlope p.natDegree θ * b - projectionLength (inverseLineTruncation p b) θ =
      modelProjectionSlope p.natDegree θ * a - projectionLength (inverseLineTruncation p a) θ -
        ∑ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
          ∫ r in a..b, (|normalProjection θ (u * deriv f (u * (r : ℂ)))| -
            |normalProjection θ u|) := by
  classical
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  have hn2 : 0  <  2 * p.natDegree := by omega
  have hint (u : ℂ) (hu : u ∈ U) :
      IntervalIntegrable (fun r : ℝ => |normalProjection θ (u * deriv f (u * (r : ℂ)))|)
        volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro r hr
    have hunit : ‖u‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
    have hbound : a ≤ ‖u * (r : ℂ)‖ := by
      simpa [norm_mul, hunit, abs_of_pos (ha.trans_le hr.1)] using hr.1
    have hc : ContinuousAt (fun t : ℝ => u * (t : ℂ)) r := by fun_prop
    have hd : ContinuousAt (fun t : ℝ => deriv f (u * (t : ℂ))) r :=
      (hanalytic _ hbound).deriv.continuousAt.comp
        (f := fun t : ℝ => u * (t : ℂ)) (x := r) hc
    exact (continuous_abs.continuousAt.comp
      ((continuous_normalProjection θ).continuousAt.comp (hd.const_mul u))).continuousWithinAt
  have heach (u : ℂ) (hu : u ∈ U) :
      (∫ r in a..b, (|normalProjection θ (u * deriv f (u * (r : ℂ)))| -
        |normalProjection θ u|)) =
      (∫ r in a..b, |normalProjection θ (u * deriv f (u * (r : ℂ)))|) -
        (b - a) * |normalProjection θ u| := by
    rw [intervalIntegral.integral_sub (hint u hu) intervalIntegrable_const]
    simp
  have hsum :
      (∑ u ∈ U, ∫ r in a..b, (|normalProjection θ (u * deriv f (u * (r : ℂ)))| -
        |normalProjection θ u|)) =
      (∑ u ∈ U, ∫ r in a..b, |normalProjection θ (u * deriv f (u * (r : ℂ)))|) -
        (b - a) * modelProjectionSlope p.natDegree θ := by
    rw [Finset.sum_congr rfl heach, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  rw [inverse_line_real_projection_decomposition p hn f a b θ ha hab hinj hanalytic hpower]
  change _ = _ - ∑ u ∈ U, _
  rw [hsum]
  ring
/-- Every direction has a finite renormalized projection limit. The
radius for the integral representation is independent of the direction. -/
theorem exists_centered_projection_deficit_limits (p : ℂ[X]) (hp : p.Monic)
    (hn : 0  <  p.natDegree) (hcenter : IsCentered p) :
    ∃ D : ℝ → ℝ, ∀ θ : ℝ, Tendsto
      (fun R : ℝ => modelProjectionSlope p.natDegree θ * R -
        projectionLength (inverseLineTruncation p R) θ) atTop (𝓝 (D θ)) := by
  classical
  obtain ⟨f, R₀, hR₀, hinj, hall, hcover, hO, hO'⟩ :=
    exists_centered_exterior_cover p hp hn hcenter
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  have hn2 : 0  <  2 * p.natDegree := by omega
  have hevent : ∀ᶠ a : ℝ in atTop, ∀ u ∈ U, ∀ θ : ℝ,
      IntegrableOn (fun r : ℝ => |normalProjection θ (u * deriv f (u * (r : ℂ)))| -
        |normalProjection θ u|) (Set.Ici a) := by
    apply (eventually_all_finset U).mpr
    intro u hu
    have hunit : ‖u‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
    obtain ⟨R, hR, hlim⟩ := projected_ray_error_integrable f hO' u hunit
    filter_upwards [eventually_ge_atTop R] with a ha
    exact (hlim a ha).2
  obtain ⟨a, ha⟩ := (hevent.and (eventually_ge_atTop R₀)).exists
  have hap : 0  <  a := hR₀.trans_le ha.2
  have hinja : Set.InjOn f {w | a ≤ ‖w‖} :=
    hinj.mono (fun w hw => ha.2.trans hw)
  have hana : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w := fun w hw => (hall w (ha.2.trans hw)).1
  have hpowa : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree :=
    fun w hw => (hall w (ha.2.trans hw)).2
  let D : ℝ → ℝ := fun θ => modelProjectionSlope p.natDegree θ * a -
    projectionLength (inverseLineTruncation p a) θ -
    ∑ u ∈ U, ∫ r in Set.Ioi a, (|normalProjection θ (u * deriv f (u * (r : ℂ)))| -
      |normalProjection θ u|)
  refine ⟨D, fun θ => ?_⟩
  have ht : Tendsto (fun b : ℝ => modelProjectionSlope p.natDegree θ * a -
      projectionLength (inverseLineTruncation p a) θ -
      ∑ u ∈ U, ∫ r in a..b, (|normalProjection θ (u * deriv f (u * (r : ℂ)))| -
        |normalProjection θ u|)) atTop (𝓝 (D θ)) := by
    apply tendsto_const_nhds.sub
    apply tendsto_finsetSum U
    intro u hu
    exact intervalIntegral_tendsto_integral_Ioi a
      ((ha.1 u hu θ).mono_set Set.Ioi_subset_Ici_self) tendsto_id
  apply ht.congr'
  filter_upwards [eventually_ge_atTop a] with b hab
  exact (inverse_line_projection_renormalized_identity p hn f a b θ hap hab hinja hana hpowa).symm
end EHP
end
end
-- ===== EHP.InfiniteEnds =====
section
noncomputable section
open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal
namespace EHP
theorem inverse_real_eq_core_and_infinite_ends (p : ℂ[X]) (hn : 0  <  p.natDegree)
    (f : ℂ → ℂ) (a : ℝ) (ha : 0  <  a)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖})
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    {z : ℂ | (p.eval z).im = 0} = inverseLineTruncation p a ∪
      ⋃ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        (fun r : ℝ => f (u * (r : ℂ))) '' Set.Ici a := by
  ext z
  constructor
  · intro hz
    let b := max a (1 + ‖p.eval z‖)
    have hab : a ≤ b := le_max_left _ _
    have hb : 1 ≤ b := (by linarith [norm_nonneg (p.eval z)] : 1 ≤ 1 + ‖p.eval z‖).trans
      (le_max_right _ _)
    have hzb : z ∈ inverseLineTruncation p b := by
      rw [mem_inverseLineTruncation]
      refine ⟨hz, ?_⟩
      exact (le_trans (by linarith : ‖p.eval z‖ ≤ 1 + ‖p.eval z‖)
        (le_max_right _ _)).trans (le_self_pow₀ hb hn.ne')
    rw [inverse_line_core_and_ends p hn f a b ha hab hinj hpower] at hzb
    rcases hzb with hcore | hends
    · exact Or.inl hcore
    · right
      obtain ⟨u, hzu⟩ := Set.mem_iUnion.mp hends
      obtain ⟨hu, r, hr, rfl⟩ := Set.mem_iUnion.mp hzu
      exact Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu, r, hr.1, rfl⟩⟩
  · rintro (hcore | hends)
    · exact ((mem_inverseLineTruncation p a z).mp hcore).1
    · obtain ⟨u, hzu⟩ := Set.mem_iUnion.mp hends
      obtain ⟨hu, r, hr, rfl⟩ := Set.mem_iUnion.mp hzu
      have hzr : f (u * (r : ℂ)) ∈ inverseLineTruncation p r := by
        rw [inverse_line_core_and_ends p hn f a r ha hr hinj hpower]
        exact Or.inr (Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr
          ⟨hu, r, ⟨hr, le_rfl⟩, rfl⟩⟩)
      exact ((mem_inverseLineTruncation p r _).mp hzr).1
theorem inverse_real_eq_core_and_open_ends (p : ℂ[X]) (hn : 0  <  p.natDegree)
    (f : ℂ → ℂ) (a : ℝ) (ha : 0  <  a)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖})
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    {z : ℂ | (p.eval z).im = 0} = inverseLineTruncation p a ∪
      ⋃ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        (fun r : ℝ => f (u * (r : ℂ))) '' Set.Ioi a := by
  rw [inverse_real_eq_core_and_infinite_ends p hn f a ha hinj hpower]
  apply Set.Subset.antisymm
  · rintro z (hcore | hends)
    · exact Or.inl hcore
    · obtain ⟨u, hzu⟩ := Set.mem_iUnion.mp hends
      obtain ⟨hu, r, hr, rfl⟩ := Set.mem_iUnion.mp hzu
      rcases lt_or_eq_of_le (Set.mem_Ici.mp hr) with hlt | heq
      · exact Or.inr (Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu, r, hlt, rfl⟩⟩)
      · subst r
        left
        rw [inverse_line_core_and_ends p hn f a a ha le_rfl hinj hpower]
        exact Or.inr (Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr
          ⟨hu, a, ⟨le_rfl, le_rfl⟩, rfl⟩⟩)
  · rintro z (hcore | hends)
    · exact Or.inl hcore
    · obtain ⟨u, hzu⟩ := Set.mem_iUnion.mp hends
      obtain ⟨hu, r, hr, rfl⟩ := Set.mem_iUnion.mp hzu
      exact Or.inr (Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr
        ⟨hu, r, Set.mem_Ici.mpr (Set.mem_Ioi.mp hr).le, rfl⟩⟩)
end EHP
end
end
-- ===== EHP.RootDirections =====
section
noncomputable section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem normalProjection_neg (θ : ℝ) (z : ℂ) :
    normalProjection θ (-z) = -normalProjection θ z := by
  simp [normalProjection]
theorem normalProjection_eq_norm_mul_sin (θ : ℝ) (v : ℂ) :
    normalProjection θ v = ‖v‖ * Real.sin (v.arg - θ) := by
  have hc : Complex.exp (-(θ : ℂ) * Complex.I) * v =
      (‖v‖ : ℂ) * Complex.exp (((v.arg - θ : ℝ) : ℂ) * Complex.I) := by
    calc
      _ = Complex.exp (-(θ : ℂ) * Complex.I) *
          ((‖v‖ : ℂ) * Complex.exp ((v.arg : ℂ) * Complex.I)) :=
        congrArg _ (Complex.norm_mul_exp_arg_mul_I v).symm
      _ = (‖v‖ : ℂ) * (Complex.exp (-(θ : ℂ) * Complex.I) *
          Complex.exp ((v.arg : ℂ) * Complex.I)) := by ring
      _ = _ := by
        rw [← Complex.exp_add]
        congr 2
        push_cast
        ring
  unfold normalProjection
  rw [hc]
  simp [Complex.mul_im, Complex.exp_im]
theorem countable_zero_projection_directions (u : ℂ) (hu : u ≠ 0) :
    {θ : ℝ | normalProjection θ u = 0}.Countable := by
  apply (Set.countable_range (fun k : ℤ => u.arg - (k : ℝ) * Real.pi)).mono
  intro θ hθ
  change normalProjection θ u = 0 at hθ
  rw [normalProjection_eq_norm_mul_sin] at hθ
  have hs : Real.sin (u.arg - θ) = 0 := (mul_eq_zero.mp hθ).resolve_left (norm_ne_zero_iff.mpr hu)
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
  exact ⟨k, by linarith⟩
theorem ae_root_directions_nondegenerate (n : ℕ) (hn : 0  <  n) :
    ∀ᵐ θ : ℝ, ∀ u ∈ nthRootsFinset (2 * n) (1 : ℂ), normalProjection θ u ≠ 0 := by
  apply (eventually_all_finset _).mpr
  intro u hu
  have hn2 : 0  <  2 * n := by omega
  have hunit : ‖u‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
  have hunz : u ≠ 0 := by intro hz; simp [hz] at hunit
  rw [ae_iff]
  simpa using (countable_zero_projection_directions u hunz).measure_zero volume
theorem neg_mem_even_roots {n : ℕ} (hn : 0  <  n) {u : ℂ}
    (hu : u ∈ nthRootsFinset (2 * n) (1 : ℂ)) :
    -u ∈ nthRootsFinset (2 * n) (1 : ℂ) := by
  have hn2 : 0  <  2 * n := by omega
  rw [mem_nthRootsFinset hn2 1] at hu ⊢
  simpa [pow_mul] using hu
/-- Exactly half of the asymptotic rays point to each side of any
nonparallel projection direction. -/
theorem positive_root_directions_card (n : ℕ) (hn : 0  <  n) (θ : ℝ)
    (hθ : ∀ u ∈ nthRootsFinset (2 * n) (1 : ℂ), normalProjection θ u ≠ 0) :
    ((nthRootsFinset (2 * n) (1 : ℂ)).filter (fun u => 0  <  normalProjection θ u)).card = n := by
  classical
  let U := nthRootsFinset (2 * n) (1 : ℂ)
  have hcard : U.card = 2 * n :=
    (Complex.isPrimitiveRoot_exp (2 * n) (by omega)).card_nthRootsFinset
  have hbij : (U.filter (fun u => 0  <  normalProjection θ u)).card =
      (U.filter (fun u => ¬0  <  normalProjection θ u)).card := by
    apply Finset.card_bij (fun u _ => -u)
    · intro u hu
      obtain ⟨hu, hpos⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨neg_mem_even_roots hn hu, by
        rw [normalProjection_neg]
        linarith⟩
    · intro u hu v hv heq
      exact neg_injective heq
    · intro v hv
      obtain ⟨hv, hneg⟩ := Finset.mem_filter.mp hv
      refine ⟨-v, Finset.mem_filter.mpr ⟨neg_mem_even_roots hn hv, ?_⟩, neg_neg v⟩
      rw [normalProjection_neg]
      have hne := hθ v hv
      have hle := le_of_not_gt hneg
      rcases lt_or_eq_of_le hle with hlt | heq
      · linarith
      · exact (hne heq).elim
  have hsplit := Finset.card_filter_add_card_filter_not (s := U)
    (fun u => 0  <  normalProjection θ u)
  rw [← hbij, hcard] at hsplit
  change (U.filter (fun u => 0  <  normalProjection θ u)).card = n
  omega
theorem integral_modelProjectionSlope (n : ℕ) (hn : 0  <  n) :
    (∫ θ in Set.Icc (0 : ℝ) Real.pi, modelProjectionSlope n θ) = 4 * n := by
  have hn2 : 0  <  2 * n := by omega
  have hcard : (nthRootsFinset (2 * n) (1 : ℂ)).card = 2 * n :=
    (Complex.isPrimitiveRoot_exp (2 * n) hn2.ne').card_nthRootsFinset
  have hi (u : ℂ) : IntegrableOn (fun θ : ℝ => |normalProjection θ u|)
      (Set.Icc (0 : ℝ) Real.pi) := by
    have hc : Continuous (fun θ : ℝ => |normalProjection θ u|) := by
      unfold normalProjection
      fun_prop
    exact hc.continuousOn.integrableOn_Icc
  unfold modelProjectionSlope
  rw [integral_finsetSum _ (fun u _ => hi u)]
  have heach (u : ℂ) (hu : u ∈ nthRootsFinset (2 * n) (1 : ℂ)) :
      (∫ θ in Set.Icc (0 : ℝ) Real.pi, |normalProjection θ u|) = 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le]
    have h := integral_absolute_normal_projection u
    have hunorm := Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
    simpa only [normalProjection, hunorm, mul_one] using h
  rw [Finset.sum_congr rfl heach]
  simp [hcard]
  ring
end EHP
end
end
-- ===== EHP.TailIntersections =====
section
noncomputable section
open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal
namespace EHP
theorem projected_ray_eventually_halfline (f : ℂ → ℂ) (R₀ : ℝ)
    (han : ∀ w : ℂ, R₀ ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hO : (fun w : ℂ => f w - w) =O[Bornology.cobounded ℂ] (fun w : ℂ => w⁻¹))
    (hO' : (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2))
    (u : ℂ) (hu : ‖u‖ = 1) (θ ε : ℝ) (hε : 0  <  ε * normalProjection θ u) :
    ∃ R : ℝ, 0  <  R ∧ R₀ ≤ R ∧ ∀ a : ℝ, R ≤ a →
      StrictMonoOn (fun r : ℝ => ε * normalProjection θ (f (u * (r : ℂ)))) (Set.Ici a) ∧
      (fun r : ℝ => ε * normalProjection θ (f (u * (r : ℂ)))) '' Set.Ioi a =
        Set.Ioi (ε * normalProjection θ (f (u * (a : ℂ)))) := by
  obtain ⟨R, hR, hR₀, hmono, hcont⟩ :=
    projected_ray_eventually_strictMono f R₀ han hO' u hu θ ε hε
  refine ⟨R, hR, hR₀, fun a ha => ?_⟩
  have hsub : Set.Ici a ⊆ Set.Ici R := Set.Ici_subset_Ici.mpr ha
  have hma := hmono.mono hsub
  exact ⟨hma, (hcont.mono hsub).image_Ioi_of_strictMonoOn hma
    (projected_ray_tendsto_atTop f hO u hu θ ε hε)⟩
/-- An open monotone end meets a projected line once precisely when its
offset lies beyond the projected endpoint. -/
theorem monotone_end_intersection_count (g : ℝ → ℂ) (a θ ε : ℝ) (hε : ε ≠ 0)
    (hmono : StrictMonoOn (fun r => ε * normalProjection θ (g r)) (Set.Ici a))
    (himage : (fun r => ε * normalProjection θ (g r)) '' Set.Ioi a =
      Set.Ioi (ε * normalProjection θ (g a))) (h : ℝ) :
    curveIntersectionCount (g '' Set.Ioi a) θ h =
      if ε * normalProjection θ (g a)  <  ε * h then 1 else 0 := by
  classical
  by_cases hh : ε * normalProjection θ (g a)  <  ε * h
  · rw [if_pos hh]
    obtain ⟨r, hr, her⟩ : ∃ r ∈ Set.Ioi a, ε * normalProjection θ (g r) = ε * h := by
      have hi : ε * h ∈ Set.Ioi (ε * normalProjection θ (g a)) := hh
      rw [← himage] at hi
      exact hi
    have hpr : normalProjection θ (g r) = h := mul_left_cancel₀ hε her
    have heq : {z : ℂ | z ∈ g '' Set.Ioi a ∧ normalProjection θ z = h} = {g r} := by
      ext z
      constructor
      · rintro ⟨⟨s, hs, rfl⟩, hps⟩
        have hrs : s = r := hmono.injOn (Set.mem_Ici.mpr (Set.mem_Ioi.mp hs).le)
          (Set.mem_Ici.mpr (Set.mem_Ioi.mp hr).le) (by rw [hps, hpr])
        simp [hrs]
      · intro hz
        obtain rfl := Set.mem_singleton_iff.mp hz
        exact ⟨⟨r, hr, rfl⟩, hpr⟩
    unfold curveIntersectionCount
    rw [heq]
    simp
  · rw [if_neg hh]
    have heq : {z : ℂ | z ∈ g '' Set.Ioi a ∧ normalProjection θ z = h} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro z ⟨⟨r, hr, rfl⟩, hpr⟩
      apply hh
      have hi := hmono (show a ∈ Set.Ici a from Set.mem_Ici.mpr le_rfl)
        (Set.mem_Ici.mpr (Set.mem_Ioi.mp hr).le) hr
      simpa [hpr] using hi
    unfold curveIntersectionCount
    rw [heq]
    simp
theorem core_disjoint_open_end (p : ℂ[X]) (hn : 0  <  p.natDegree)
    (f : ℂ → ℂ) (a : ℝ) (ha : 0  <  a)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree)
    (u : ℂ) (hu : ‖u‖ = 1) :
    Disjoint (inverseLineTruncation p a)
      ((fun r : ℝ => f (u * (r : ℂ))) '' Set.Ioi a) := by
  rw [Set.disjoint_left]
  rintro z hz ⟨r, hr, rfl⟩
  have hbound : a ≤ ‖u * (r : ℂ)‖ := by
    simpa [norm_mul, hu, abs_of_pos (ha.trans hr)] using hr.le
  have hnorm := ((mem_inverseLineTruncation p a _).mp hz).2
  rw [hpower _ hbound] at hnorm
  have hpow : r ^ p.natDegree ≤ a ^ p.natDegree := by
    simpa [norm_pow, norm_mul, hu, abs_of_pos (ha.trans hr)] using hnorm
  exact (not_le_of_gt hr) (le_of_pow_le_pow_left₀ hn.ne' ha.le hpow)
theorem image_open_rays_disjoint (f : ℂ → ℂ) (a : ℝ) (ha : 0  <  a)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖}) (u v : ℂ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v) :
    Disjoint ((fun r : ℝ => f (u * (r : ℂ))) '' Set.Ioi a)
      ((fun r : ℝ => f (v * (r : ℂ))) '' Set.Ioi a) := by
  rw [Set.disjoint_left]
  rintro z ⟨r, hr, hzr⟩ ⟨s, hs, hzs⟩
  have hd := image_ray_segments_disjoint f a (max r s) ha hinj u v hu hv huv
  exact Set.disjoint_left.mp hd
    ⟨r, ⟨hr.le, le_max_left _ _⟩, hzr⟩ ⟨s, ⟨hs.le, le_max_right _ _⟩, hzs⟩
theorem inverse_real_intersection_decomposition (p : ℂ[X]) (hn : 0  <  p.natDegree)
    (f : ℂ → ℂ) (a θ : ℝ) (ha : 0  <  a)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖})
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree)
    (ε : ℂ → ℝ)
    (hε : ∀ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ), ε u ≠ 0)
    (hmono : ∀ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
      StrictMonoOn (fun r : ℝ => ε u * normalProjection θ (f (u * (r : ℂ)))) (Set.Ici a))
    (himage : ∀ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
      (fun r : ℝ => ε u * normalProjection θ (f (u * (r : ℂ)))) '' Set.Ioi a =
        Set.Ioi (ε u * normalProjection θ (f (u * (a : ℂ))))) (h : ℝ) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h =
      curveIntersectionCount (inverseLineTruncation p a) θ h +
      ∑ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        if ε u * normalProjection θ (f (u * (a : ℂ)))  <  ε u * h then 1 else 0 := by
  classical
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  let E : ℂ → Set ℂ := fun u => (fun r : ℝ => f (u * (r : ℂ))) '' Set.Ioi a
  have hn2 : 0  <  2 * p.natDegree := by omega
  have hunit (u : ℂ) (hu : u ∈ U) : ‖u‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
  have hcore : Disjoint (inverseLineTruncation p a) (⋃ u ∈ U, E u) := by
    rw [Set.disjoint_iUnion_right]
    intro u
    rw [Set.disjoint_iUnion_right]
    intro hu
    exact core_disjoint_open_end p hn f a ha hpower u (hunit u hu)
  have hpair : Set.PairwiseDisjoint (U : Set ℂ) E := by
    intro u hu v hv huv
    exact image_open_rays_disjoint f a ha hinj u v (hunit u hu) (hunit v hv) huv
  rw [inverse_real_eq_core_and_open_ends p hn f a ha hinj hpower,
    curveIntersectionCount_union hcore,
    curveIntersectionCount_biUnion_finset U E hpair]
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  exact monotone_end_intersection_count (fun r => f (u * (r : ℂ))) a θ (ε u)
    (hε u hu) (hmono u hu) (himage u hu) h
end EHP
end
end
-- ===== EHP.HalflineIntegrals =====
section
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
def halflineCount (ε c h : ℝ) : ℝ≥0∞ := if ε * c  <  ε * h then 1 else 0
theorem halflineCount_measurable (ε c : ℝ) : Measurable (halflineCount ε c) := by
  exact measurable_const.ite
    (measurableSet_lt measurable_const (measurable_const.mul measurable_id)) measurable_const
theorem lintegral_halflineCount (ε c H : ℝ) (hε : ε = 1 ∨ ε = -1) (hc : |c| ≤ H) :
    (∫⁻ h in Set.Icc (-H) H, halflineCount ε c h) = ENNReal.ofReal (H - ε * c) := by
  have hc' := abs_le.mp hc
  rcases hε with rfl | rfl
  · have hf : halflineCount 1 c = (Set.Ioi c).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext h
      simp [halflineCount, Set.indicator]
    have hset : Set.Ioi c ∩ Set.Icc (-H) H = Set.Ioc c H := by
      ext h
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
      constructor
      · exact fun hh => ⟨hh.1, hh.2.2⟩
      · exact fun hh => ⟨hh.1, hc'.1.trans hh.1.le, hh.2⟩
    rw [hf, lintegral_indicator measurableSet_Ioi, setLIntegral_one,
      Measure.restrict_apply measurableSet_Ioi, hset, Real.volume_Ioc]
    simp
  · have hf : halflineCount (-1) c = (Set.Iio c).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext h
      simp [halflineCount, Set.indicator]
    have hset : Set.Iio c ∩ Set.Icc (-H) H = Set.Ico (-H) c := by
      ext h
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
      constructor
      · exact fun hh => ⟨hh.2.1, hh.1⟩
      · exact fun hh => ⟨hh.2, hh.1, hh.2.le.trans hc'.2⟩
    rw [hf, lintegral_indicator measurableSet_Iio, setLIntegral_one,
      Measure.restrict_apply measurableSet_Iio, hset, Real.volume_Ico]
    congr 1
    ring
theorem projection_count_support_bound (S : Set ℂ) (θ H : ℝ)
    (hS : ∀ z ∈ S, |normalProjection θ z| ≤ H) :
    Function.support (curveIntersectionCount S θ) ⊆ Set.Icc (-H) H := by
  intro h hh
  by_contra hn
  have heq : {z : ℂ | z ∈ S ∧ normalProjection θ z = h} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro z ⟨hz, he⟩
    exact hn (abs_le.mp (he ▸ hS z hz))
  apply hh
  simp [curveIntersectionCount, heq]
/-- A global intersection bound controls the core by the signed
positions of its outward monotone ends. -/
theorem projectionLength_le_signed_endpoints {ι : Type*} (I : Finset ι) (n : ℕ)
    (hcard : I.card = 2 * n) (S : Set ℂ) (hS : IsCompact S) (θ : ℝ)
    (hm : AEMeasurable (curveIntersectionCount S θ) volume)
    (ε c : ι → ℝ) (hε : ∀ i ∈ I, ε i = 1 ∨ ε i = -1)
    (hcount : ∀ h : ℝ, curveIntersectionCount S θ h +
      ∑ i ∈ I, halflineCount (ε i) (c i) h ≤ n) :
    projectionLength S θ ≤ ∑ i ∈ I, ε i * c i := by
  classical
  obtain ⟨B, hB, hBS⟩ := hS.isBounded.exists_pos_norm_le
  let H := B + ∑ i ∈ I, |c i|
  have hsum : 0 ≤ ∑ i ∈ I, |c i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hH : 0 ≤ H := (hB.le.trans (by dsimp [H]; linarith))
  have hcs (i : ι) (hi : i ∈ I) : |c i| ≤ H := by
    have hh := Finset.single_le_sum (fun j _ => abs_nonneg (c j)) hi
    dsimp [H]
    linarith
  have hproj : ∀ z ∈ S, |normalProjection θ z| ≤ H := by
    intro z hz
    exact (abs_normalProjection_le θ z).trans ((hBS z hz).trans (by dsimp [H]; linarith))
  have hle : (∫⁻ h in Set.Icc (-H) H, curveIntersectionCount S θ h +
      ∑ i ∈ I, halflineCount (ε i) (c i) h) ≤ 
      ∫⁻ _ in Set.Icc (-H) H, (n : ℝ≥0∞) :=
    lintegral_mono hcount
  rw [lintegral_add_left' hm.restrict,
    lintegral_finsetSum I (fun i _ => halflineCount_measurable (ε i) (c i)),
    setLIntegral_eq_of_support_subset (projection_count_support_bound S θ H hproj),
    setLIntegral_const, Real.volume_Icc] at hle
  have heach (i : ι) (hi : i ∈ I) := lintegral_halflineCount (ε i) (c i) H (hε i hi) (hcs i hi)
  rw [Finset.sum_congr rfl heach] at hle
  have hright : (n : ℝ≥0∞) * ENNReal.ofReal (H - -H)  <  ⊤ :=
    ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) ENNReal.ofReal_lt_top
  have hleft := hle.trans_lt hright
  have hr := ENNReal.toReal_mono hright.ne hle
  rw [ENNReal.toReal_add (ENNReal.add_lt_top.mp hleft).1.ne
    (ENNReal.add_lt_top.mp hleft).2.ne,
    ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by linarith)] at hr
  have hnonneg (i : ι) (hi : i ∈ I) : 0 ≤ H - ε i * c i := by
    rcases hε i hi with he | he <;> rw [he] <;> have hc := abs_le.mp (hcs i hi) <;> linarith
  have hsreal : (∑ i ∈ I, (ENNReal.ofReal (H - ε i * c i)).toReal) =
      ∑ i ∈ I, (H - ε i * c i) :=
    Finset.sum_congr rfl (fun i hi => ENNReal.toReal_ofReal (hnonneg i hi))
  rw [hsreal] at hr
  rw [Finset.sum_sub_distrib] at hr
  have hcst : (∑ _i ∈ I, H) = (2 * n : ℝ) * H := by simp [hcard]
  rw [hcst] at hr
  change (∫⁻ h : ℝ, curveIntersectionCount S θ h).toReal ≤ _
  nlinarith
end EHP
end
end
-- ===== EHP.MissingIntersections =====
section
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem missing_intersections_on_window {ι : Type*} (I : Finset ι) (n : ℕ)
    (hcard : I.card = 2 * n) (S : Set ℂ) (θ H : ℝ) (hH : 0 ≤ H)
    (hm : AEMeasurable (curveIntersectionCount S θ) volume)
    (hproj : ∀ z ∈ S, |normalProjection θ z| ≤ H)
    (ε c : ι → ℝ) (hε : ∀ i ∈ I, ε i = 1 ∨ ε i = -1)
    (hc : ∀ i ∈ I, |c i| ≤ H)
    (hcount : ∀ h : ℝ, curveIntersectionCount S θ h +
      ∑ i ∈ I, halflineCount (ε i) (c i) h ≤ n) :
    (∫⁻ h in Set.Icc (-H) H, (n : ℝ≥0∞) -
      (curveIntersectionCount S θ h + ∑ i ∈ I, halflineCount (ε i) (c i) h)) =
      ENNReal.ofReal ((∑ i ∈ I, ε i * c i) - projectionLength S θ) := by
  classical
  let N : ℝ → ℝ≥0∞ := fun h => curveIntersectionCount S θ h +
    ∑ i ∈ I, halflineCount (ε i) (c i) h
  let μ := volume.restrict (Set.Icc (-H) H)
  have hNm : AEMeasurable N μ := hm.restrict.add
    ((Finset.measurable_sum I (fun i _ => halflineCount_measurable (ε i) (c i))).aemeasurable)
  have htop : (∫⁻ _ : ℝ, (n : ℝ≥0∞) ∂μ)  <  ⊤ := by
    change (∫⁻ _ : ℝ in Set.Icc (-H) H, (n : ℝ≥0∞))  <  ⊤
    rw [setLIntegral_const, Real.volume_Icc]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) ENNReal.ofReal_lt_top
  have hle : (∫⁻ h, N h ∂μ) ≤ ∫⁻ _ : ℝ, (n : ℝ≥0∞) ∂μ := lintegral_mono hcount
  have hNfinite := hle.trans_lt htop
  have heq : (∫⁻ h, N h ∂μ) =
      (∫⁻ h : ℝ, curveIntersectionCount S θ h) +
        ∑ i ∈ I, ENNReal.ofReal (H - ε i * c i) := by
    dsimp only [N, μ]
    rw [lintegral_add_left' hm.restrict,
      lintegral_finsetSum I (fun i _ => halflineCount_measurable (ε i) (c i)),
      setLIntegral_eq_of_support_subset (projection_count_support_bound S θ H hproj)]
    congr 1
    exact Finset.sum_congr rfl (fun i hi => lintegral_halflineCount (ε i) (c i) H (hε i hi) (hc i hi))
  have hcoretop : (∫⁻ h : ℝ, curveIntersectionCount S θ h)  <  ⊤ := by
    rw [heq] at hNfinite
    exact (ENNReal.add_lt_top.mp hNfinite).1
  have hsumtop : (∑ i ∈ I, ENNReal.ofReal (H - ε i * c i))  <  ⊤ :=
    ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)
  have hnonneg (i : ι) (hi : i ∈ I) : 0 ≤ H - ε i * c i := by
    rcases hε i hi with he | he <;> rw [he] <;> have hh := abs_le.mp (hc i hi) <;> linarith
  have hrealN : (∫⁻ h, N h ∂μ).toReal = projectionLength S θ +
      (2 * n : ℝ) * H - ∑ i ∈ I, ε i * c i := by
    rw [heq, ENNReal.toReal_add hcoretop.ne hsumtop.ne,
      ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
    have hsreal : (∑ i ∈ I, (ENNReal.ofReal (H - ε i * c i)).toReal) =
        ∑ i ∈ I, (H - ε i * c i) :=
      Finset.sum_congr rfl (fun i hi => ENNReal.toReal_ofReal (hnonneg i hi))
    rw [hsreal, Finset.sum_sub_distrib]
    have hcst : (∑ _i ∈ I, H) = (2 * n : ℝ) * H := by simp [hcard]
    rw [hcst]
    unfold projectionLength
    ring
  have hconst : (∫⁻ _ : ℝ, (n : ℝ≥0∞) ∂μ).toReal = (2 * n : ℝ) * H := by
    change (∫⁻ _ : ℝ in Set.Icc (-H) H, (n : ℝ≥0∞)).toReal = _
    rw [setLIntegral_const, Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  change (∫⁻ h, (n : ℝ≥0∞) - N h ∂μ) = _
  have hfinite : (∫⁻ h, (n : ℝ≥0∞) - N h ∂μ)  <  ⊤ :=
    (lintegral_mono (fun _ => tsub_le_self)).trans_lt htop
  rw [← ENNReal.ofReal_toReal hfinite.ne]
  congr 1
  rw [lintegral_sub' hNm hNfinite.ne (Filter.Eventually.of_forall hcount),
    ENNReal.toReal_sub_of_le hle htop.ne, hrealN, hconst]
  unfold projectionLength
  ring
/-- Exhausting the offset axis removes the artificial window. The
missing-intersection integral is finite and equals the endpoint deficit. -/
theorem missing_intersections_integral {ι : Type*} (I : Finset ι) (n : ℕ)
    (hcard : I.card = 2 * n) (S : Set ℂ) (hS : IsCompact S) (θ : ℝ)
    (hm : AEMeasurable (curveIntersectionCount S θ) volume)
    (ε c : ι → ℝ) (hε : ∀ i ∈ I, ε i = 1 ∨ ε i = -1)
    (hcount : ∀ h : ℝ, curveIntersectionCount S θ h +
      ∑ i ∈ I, halflineCount (ε i) (c i) h ≤ n) :
    (∫⁻ h : ℝ, (n : ℝ≥0∞) -
      (curveIntersectionCount S θ h + ∑ i ∈ I, halflineCount (ε i) (c i) h)) =
      ENNReal.ofReal ((∑ i ∈ I, ε i * c i) - projectionLength S θ) := by
  classical
  obtain ⟨B, hB, hBS⟩ := hS.isBounded.exists_pos_norm_le
  let K := B + ∑ i ∈ I, |c i|
  have hsum : 0 ≤ ∑ i ∈ I, |c i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hKB : B ≤ K := by dsimp [K]; linarith
  have hK : 0  <  K := hB.trans_le hKB
  have hcK (i : ι) (hi : i ∈ I) : |c i| ≤ K := by
    have hh := Finset.single_le_sum (fun j _ => abs_nonneg (c j)) hi
    dsimp [K]
    linarith
  have hN : AEMeasurable (fun h : ℝ => (n : ℝ≥0∞) -
      (curveIntersectionCount S θ h + ∑ i ∈ I, halflineCount (ε i) (c i) h)) volume :=
    aemeasurable_const.sub (hm.add
      (Finset.measurable_sum I (fun i _ => halflineCount_measurable (ε i) (c i))).aemeasurable)
  apply (aecover_Icc (μ := volume) tendsto_neg_atTop_atBot tendsto_id).lintegral_eq_of_tendsto _ hN
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop K] with H hH
  exact (missing_intersections_on_window I n hcard S θ H (hK.le.trans hH) hm
    (fun z hz => (abs_normalProjection_le θ z).trans ((hBS z hz).trans (hKB.trans hH)))
    ε c hε (fun i hi => (hcK i hi).trans hH) hcount).symm
end EHP
end
end
-- ===== EHP.ProjectionDomination =====
section
noncomputable section
open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal
namespace EHP
theorem modelProjectionSlope_integrable (n : ℕ) :
    IntegrableOn (modelProjectionSlope n) (Set.Icc (0 : ℝ) Real.pi) := by
  apply integrable_finsetSum
  intro u hu
  have hc : Continuous (fun θ : ℝ => |normalProjection θ u|) := by
    unfold normalProjection
    fun_prop
  exact hc.continuousOn.integrableOn_Icc
theorem integral_renormalized_projection (p : ℂ[X]) (hn : 0  <  p.natDegree) (R : ℝ) :
    (∫ θ in Set.Icc (0 : ℝ) Real.pi,
      (modelProjectionSlope p.natDegree θ * R - projectionLength (inverseLineTruncation p R) θ)) =
      2 * (2 * p.natDegree * R - (μH[1] (inverseLineTruncation p R)).toReal) := by
  have hm : MeasurableSet (inverseLineTruncation p R) := p.continuous.measurable
    ((isCompact_Icc.image Complex.continuous_ofReal).measurableSet)
  have hr : ∀ z ∈ inverseLineTruncation p R, (p.eval z).im = 0 :=
    fun z hz => ((mem_inverseLineTruncation p R z).mp hz).1
  have hf : μH[1] (inverseLineTruncation p R)  <  ⊤ :=
    inverse_line_segment_length_lt_top p hn _ _
  rw [integral_sub ((modelProjectionSlope_integrable p.natDegree).mul_const R)
    (polynomial_projectionLength_integrable p hn _ hm hr hf),
    integral_mul_const, integral_modelProjectionSlope p.natDegree hn,
    integral_polynomial_projectionLength p hn _ hm hr hf]
  ring
theorem interval_integral_bound_by_tail {e g : ℝ → ℝ} (a b : ℝ) (hab : a ≤ b)
    (he : IntegrableOn e (Set.Ici a)) (hg : IntegrableOn g (Set.Ici a))
    (hbound : ∀ r ∈ Set.Ici a, |e r| ≤ g r) :
    |∫ r in a..b, e r| ≤ ∫ r in Set.Ici a, g r := by
  have hsub : Set.Ioc a b ⊆ Set.Ici a := fun r hr => hr.1.le
  rw [intervalIntegral.integral_of_le hab]
  calc
    _ ≤ ∫ r in Set.Ioc a b, ‖e r‖ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ := volume.restrict (Set.Ioc a b)) e
    _ ≤ ∫ r in Set.Ioc a b, g r :=
      integral_mono_ae (he.mono_set hsub).norm (hg.mono_set hsub)
        (ae_restrict_of_forall_mem measurableSet_Ioc (fun r hr => by
          simpa only [Real.norm_eq_abs] using hbound r (hsub hr)))
    _ ≤ ∫ r in Set.Ici a, g r :=
      setIntegral_mono_set hg
        (ae_restrict_of_forall_mem measurableSet_Ici (fun r hr =>
          (abs_nonneg _).trans (hbound r hr))) (Filter.Eventually.of_forall hsub)
theorem renormalized_projection_uniform_bound (p : ℂ[X]) (hn : 0  <  p.natDegree)
    (f : ℂ → ℂ) (a b θ : ℝ) (ha : 0  <  a) (hab : a ≤ b)
    (hinj : Set.InjOn f {w | a ≤ ‖w‖})
    (han : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree)
    (hg : ∀ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
      IntegrableOn (fun r : ℝ => ‖deriv f (u * (r : ℂ)) - 1‖) (Set.Ici a))
    (he : ∀ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
      IntegrableOn (fun r : ℝ => |normalProjection θ (u * deriv f (u * (r : ℂ)))| -
        |normalProjection θ u|) (Set.Ici a)) :
    |modelProjectionSlope p.natDegree θ * b - projectionLength (inverseLineTruncation p b) θ| ≤ 
      2 * p.natDegree * a + (μH[1] (inverseLineTruncation p a)).toReal +
      ∑ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        ∫ r in Set.Ici a, ‖deriv f (u * (r : ℂ)) - 1‖ := by
  classical
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  have hn2 : 0  <  2 * p.natDegree := by omega
  have hterm (u : ℂ) (hu : u ∈ U) :
      |∫ r in a..b, (|normalProjection θ (u * deriv f (u * (r : ℂ)))| -
        |normalProjection θ u|)| ≤ ∫ r in Set.Ici a, ‖deriv f (u * (r : ℂ)) - 1‖ := by
    apply interval_integral_bound_by_tail a b hab (he u hu) (hg u hu)
    intro r hr
    apply projected_speed_error_bound
    exact Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
  have hm : MeasurableSet (inverseLineTruncation p a) := p.continuous.measurable
    ((isCompact_Icc.image Complex.continuous_ofReal).measurableSet)
  have hr : ∀ z ∈ inverseLineTruncation p a, (p.eval z).im = 0 :=
    fun z hz => ((mem_inverseLineTruncation p a z).mp hz).1
  have hcore := polynomial_projectionLength_bound p hn _ hm hr
    (inverse_line_segment_length_lt_top p hn _ _) θ
  have hlead : |modelProjectionSlope p.natDegree θ * a| ≤ 2 * p.natDegree * a := by
    rw [abs_of_nonneg (mul_nonneg (modelProjectionSlope_nonneg _ _) ha.le)]
    exact mul_le_mul_of_nonneg_right (modelProjectionSlope_le _ hn θ) ha.le
  rw [inverse_line_projection_renormalized_identity p hn f a b θ ha hab hinj han hpower]
  calc
    _ ≤ |modelProjectionSlope p.natDegree θ * a| +
        |projectionLength (inverseLineTruncation p a) θ| +
        |∑ u ∈ U, ∫ r in a..b, (|normalProjection θ (u * deriv f (u * (r : ℂ)))| -
          |normalProjection θ u|)| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ 2 * p.natDegree * a + (μH[1] (inverseLineTruncation p a)).toReal +
        ∑ u ∈ U, ∫ r in Set.Ici a, ‖deriv f (u * (r : ℂ)) - 1‖ := by
      apply add_le_add
      · rw [abs_of_nonneg (projectionLength_nonneg _ _)]
        exact add_le_add hlead hcore
      · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
end EHP
end
end
-- ===== EHP.AngularDeficitLimit =====
section
noncomputable section
open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal
namespace EHP
theorem renormalized_projection_integrable (p : ℂ[X]) (hn : 0  <  p.natDegree) (R : ℝ) :
    IntegrableOn (fun θ : ℝ => modelProjectionSlope p.natDegree θ * R -
      projectionLength (inverseLineTruncation p R) θ) (Set.Icc (0 : ℝ) Real.pi) := by
  apply ((modelProjectionSlope_integrable p.natDegree).mul_const R).sub
  apply polynomial_projectionLength_integrable p hn
  · exact p.continuous.measurable
      ((isCompact_Icc.image Complex.continuous_ofReal).measurableSet)
  · intro z hz
    exact ((mem_inverseLineTruncation p R z).mp hz).1
  · exact inverse_line_segment_length_lt_top p hn _ _
theorem exists_centered_projection_uniform_bound (p : ℂ[X]) (hp : p.Monic)
    (hn : 0  <  p.natDegree) (hcenter : IsCentered p) :
    ∃ C : ℝ, ∀ᶠ R : ℝ in atTop, ∀ θ : ℝ,
      |modelProjectionSlope p.natDegree θ * R - projectionLength (inverseLineTruncation p R) θ| ≤ C := by
  classical
  obtain ⟨f, R₀, hR₀, hinj, hall, hcover, hO, hO'⟩ :=
    exists_centered_exterior_cover p hp hn hcenter
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  have hn2 : 0  <  2 * p.natDegree := by omega
  have hevent : ∀ᶠ a : ℝ in atTop, ∀ u ∈ U,
      IntegrableOn (fun r : ℝ => ‖deriv f (u * (r : ℂ)) - 1‖) (Set.Ici a) ∧
      ∀ θ : ℝ, IntegrableOn
        (fun r : ℝ => |normalProjection θ (u * deriv f (u * (r : ℂ)))| -
          |normalProjection θ u|) (Set.Ici a) := by
    apply (eventually_all_finset U).mpr
    intro u hu
    have hunit : ‖u‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
    obtain ⟨R, hR, hlim⟩ := projected_ray_error_integrable f hO' u hunit
    filter_upwards [eventually_ge_atTop R] with a ha
    exact hlim a ha
  obtain ⟨a, ha⟩ := (hevent.and (eventually_ge_atTop R₀)).exists
  have hap : 0  <  a := hR₀.trans_le ha.2
  have hinja : Set.InjOn f {w | a ≤ ‖w‖} :=
    hinj.mono (fun w hw => ha.2.trans hw)
  have hana : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w := fun w hw => (hall w (ha.2.trans hw)).1
  have hpowa : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree :=
    fun w hw => (hall w (ha.2.trans hw)).2
  refine ⟨2 * p.natDegree * a + (μH[1] (inverseLineTruncation p a)).toReal +
    ∑ u ∈ U, ∫ r in Set.Ici a, ‖deriv f (u * (r : ℂ)) - 1‖, ?_⟩
  filter_upwards [eventually_ge_atTop a] with b hab
  intro θ
  exact renormalized_projection_uniform_bound p hn f a b θ hap hab hinja hana hpowa
    (fun u hu => (ha.1 u hu).1) (fun u hu => (ha.1 u hu).2 θ)
/-- Angular dominated convergence is proved with a genuine uniform
majorant. In particular the limit is integrable, rather than only a
pointwise or formal subtraction of two infinite integrals. -/
theorem centered_deficit_is_angular_limit (p : ℂ[X]) (hp : p.Monic)
    (hn : 0  <  p.natDegree) (hcenter : IsCentered p) :
    ∃ D : ℝ → ℝ, IntegrableOn D (Set.Icc (0 : ℝ) Real.pi) ∧
      (∀ θ : ℝ, Tendsto
        (fun R : ℝ => modelProjectionSlope p.natDegree θ * R -
          projectionLength (inverseLineTruncation p R) θ) atTop (𝓝 (D θ))) ∧
      Tendsto (fun R : ℝ => 2 * p.natDegree * R -
        (μH[1] (inverseLineTruncation p R)).toReal) atTop
        (𝓝 ((∫ θ in Set.Icc (0 : ℝ) Real.pi, D θ) / 2)) := by
  obtain ⟨D, hD⟩ := exists_centered_projection_deficit_limits p hp hn hcenter
  obtain ⟨C, hC⟩ := exists_centered_projection_uniform_bound p hp hn hcenter
  let μ := volume.restrict (Set.Icc (0 : ℝ) Real.pi)
  let G : ℝ → ℝ → ℝ := fun R θ => modelProjectionSlope p.natDegree θ * R -
    projectionLength (inverseLineTruncation p R) θ
  have hG (R : ℝ) : AEStronglyMeasurable (G R) μ :=
    (renormalized_projection_integrable p hn R).aestronglyMeasurable
  have hDae : ∀ᵐ θ ∂μ, Tendsto (fun R : ℝ => G R θ) atTop (𝓝 (D θ)) :=
    Filter.Eventually.of_forall hD
  have hDm : AEStronglyMeasurable D μ := aestronglyMeasurable_of_tendsto_ae atTop hG hDae
  have hbound : ∀ᶠ R : ℝ in atTop, ∀ᵐ θ ∂μ, ‖G R θ‖ ≤ C := by
    filter_upwards [hC] with R hR
    exact Filter.Eventually.of_forall (fun θ => by simpa only [Real.norm_eq_abs] using hR θ)
  have hCD (θ : ℝ) : ‖D θ‖ ≤ C := by
    apply le_of_tendsto (hD θ).norm
    filter_upwards [hC] with R hR
    simpa only [Real.norm_eq_abs] using hR θ
  have hconst : Integrable (fun _ : ℝ => C) μ := integrable_const C
  have hDi : Integrable D μ := hconst.mono' hDm (Filter.Eventually.of_forall hCD)
  have hlim : Tendsto (fun R : ℝ => ∫ θ, G R θ ∂μ) atTop (𝓝 (∫ θ, D θ ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Filter.Eventually.of_forall hG) hbound hconst hDae
  refine ⟨D, hDi, hD, ?_⟩
  have hl := hlim.div_const 2
  apply hl.congr'
  apply Filter.Eventually.of_forall
  intro R
  change (∫ θ in Set.Icc (0 : ℝ) Real.pi,
    (modelProjectionSlope p.natDegree θ * R - projectionLength (inverseLineTruncation p R) θ)) / 2 = _
  rw [integral_renormalized_projection p hn R]
  ring
end EHP
end
end
-- ===== EHP.DeficitNonnegative =====
section
noncomputable section
open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal
namespace EHP
theorem centered_projection_deficit_spec_ae (p : ℂ[X]) (hp : p.Monic)
    (hn : 0  <  p.natDegree) (hcenter : IsCentered p) (D : ℝ → ℝ)
    (hD : ∀ θ : ℝ, Tendsto (fun R : ℝ => modelProjectionSlope p.natDegree θ * R -
      projectionLength (inverseLineTruncation p R) θ) atTop (𝓝 (D θ))) :
    ∀ᵐ θ : ℝ, 0 ≤ D θ ∧ ENNReal.ofReal (D θ) =
      ∫⁻ h : ℝ, (p.natDegree : ℝ≥0∞) -
        curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h := by
  classical
  obtain ⟨f, R₀, hR₀, hinj, hall, hcover, hO, hO'⟩ :=
    exists_centered_exterior_cover p hp hn hcenter
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  have hn2 : 0  <  2 * p.natDegree := by omega
  have hunit (u : ℂ) (hu : u ∈ U) : ‖u‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
  have hcard : U.card = 2 * p.natDegree :=
    (Complex.isPrimitiveRoot_exp (2 * p.natDegree) hn2.ne').card_nthRootsFinset
  filter_upwards [ae_polynomial_intersection_bound p hp hn,
    ae_root_directions_nondegenerate p.natDegree hn] with θ hcount hθ
  let ε : ℂ → ℝ := fun u => if 0  <  normalProjection θ u then 1 else -1
  have heps (u : ℂ) : ε u = 1 ∨ ε u = -1 := by
    dsimp [ε]
    split_ifs <;> simp
  have hsign (u : ℂ) : ε u * normalProjection θ u = |normalProjection θ u| := by
    dsimp [ε]
    split_ifs with hpos
    · simp [abs_of_pos hpos]
    · simp [abs_of_nonpos (le_of_not_gt hpos)]
  have hepspos (u : ℂ) (hu : u ∈ U) : 0  <  ε u * normalProjection θ u := by
    rw [hsign]
    exact abs_pos.mpr (hθ u hu)
  have hepsne (u : ℂ) (hu : u ∈ U) : ε u ≠ 0 := by
    intro hz
    have hh := hepspos u hu
    simp [hz] at hh
  have hevent : ∀ᶠ a : ℝ in atTop, ∀ u ∈ U,
      StrictMonoOn (fun r : ℝ => ε u * normalProjection θ (f (u * (r : ℂ)))) (Set.Ici a) ∧
      (fun r : ℝ => ε u * normalProjection θ (f (u * (r : ℂ)))) '' Set.Ioi a =
        Set.Ioi (ε u * normalProjection θ (f (u * (a : ℂ)))) := by
    apply (eventually_all_finset U).mpr
    intro u hu
    obtain ⟨R, hR, hRbase, hh⟩ := projected_ray_eventually_halfline f R₀
      (fun w hw => (hall w hw).1) hO hO' u (hunit u hu) θ (ε u) (hepspos u hu)
    filter_upwards [eventually_ge_atTop R] with a ha
    exact hh a ha
  have hbound : ∀ᶠ b : ℝ in atTop,
      (projectionLength (inverseLineTruncation p b) θ ≤ 
        ∑ u ∈ U, ε u * normalProjection θ (f (u * (b : ℂ)))) ∧
      (∫⁻ h : ℝ, (p.natDegree : ℝ≥0∞) -
        curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h) =
      ENNReal.ofReal ((∑ u ∈ U, ε u * normalProjection θ (f (u * (b : ℂ)))) -
        projectionLength (inverseLineTruncation p b) θ) := by
    filter_upwards [hevent, eventually_ge_atTop R₀] with b hb hbR
    have hbp : 0  <  b := hR₀.trans_le hbR
    have hinjb : Set.InjOn f {w | b ≤ ‖w‖} := hinj.mono (fun w hw => hbR.trans hw)
    have hpowerb : ∀ w, b ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree :=
      fun w hw => (hall w (hbR.trans hw)).2
    have hcompact : IsCompact (inverseLineTruncation p b) :=
      (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn)).isCompact_preimage
        (isCompact_Icc.image Complex.continuous_ofReal)
    have hmeas := polynomial_projection_count_aemeasurable p hn _ hcompact.measurableSet
      (fun z hz => ((mem_inverseLineTruncation p b z).mp hz).1) θ
    have heq (h : ℝ) : curveIntersectionCount (inverseLineTruncation p b) θ h +
        ∑ u ∈ U, halflineCount (ε u) (normalProjection θ (f (u * (b : ℂ)))) h =
        curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h :=
      (inverse_real_intersection_decomposition p hn f b θ hbp hinjb hpowerb ε
        hepsne (fun u hu => (hb u hu).1) (fun u hu => (hb u hu).2) h).symm
    have hcount' (h : ℝ) : curveIntersectionCount (inverseLineTruncation p b) θ h +
        ∑ u ∈ U, halflineCount (ε u) (normalProjection θ (f (u * (b : ℂ)))) h ≤ p.natDegree := by
      rw [heq]
      exact hcount h
    refine ⟨projectionLength_le_signed_endpoints U p.natDegree hcard _ hcompact θ hmeas
      ε (fun u => normalProjection θ (f (u * (b : ℂ)))) (fun u _ => heps u) hcount', ?_⟩
    have hh := missing_intersections_integral U p.natDegree hcard _ hcompact θ hmeas
      ε (fun u => normalProjection θ (f (u * (b : ℂ)))) (fun u _ => heps u) hcount'
    simpa only [heq] using hh
  have herror : Tendsto (fun b : ℝ => modelProjectionSlope p.natDegree θ * b -
      ∑ u ∈ U, ε u * normalProjection θ (f (u * (b : ℂ)))) atTop (𝓝 0) := by
    have hterm (u : ℂ) (hu : u ∈ U) : Tendsto
        (fun b : ℝ => ε u * (b * normalProjection θ u - normalProjection θ (f (u * (b : ℂ)))))
        atTop (𝓝 0) := by
      have ht := (projected_ray_position_error_tendsto_zero f hO u (hunit u hu) θ).neg.const_mul (ε u)
      simpa only [neg_sub, neg_zero, mul_zero] using ht
    have ht := tendsto_finsetSum U hterm
    simp only [Finset.sum_const_zero] at ht
    apply ht.congr'
    apply Filter.Eventually.of_forall
    intro b
    dsimp only [modelProjectionSlope]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    rw [← hsign u]
    ring
  have hnonneg : 0 ≤ D θ := by
    apply le_of_tendsto_of_tendsto herror (hD θ)
    filter_upwards [hbound] with b hb
    exact sub_le_sub_left hb.1 _
  refine ⟨hnonneg, ?_⟩
  have hrealend : Tendsto (fun b : ℝ =>
      (∑ u ∈ U, ε u * normalProjection θ (f (u * (b : ℂ)))) -
        projectionLength (inverseLineTruncation p b) θ) atTop (𝓝 (D θ)) := by
    have ht := (hD θ).sub herror
    rw [sub_zero] at ht
    apply ht.congr'
    exact Filter.Eventually.of_forall (fun _ => by ring)
  have hof := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hrealend
  have hconst : Tendsto (fun b : ℝ => ENNReal.ofReal
      ((∑ u ∈ U, ε u * normalProjection θ (f (u * (b : ℂ)))) -
        projectionLength (inverseLineTruncation p b) θ)) atTop
      (𝓝 (∫⁻ h : ℝ, (p.natDegree : ℝ≥0∞) -
        curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hbound] with b hb
    exact hb.2
  exact tendsto_nhds_unique hof hconst
theorem centered_projection_deficit_nonneg_ae (p : ℂ[X]) (hp : p.Monic)
    (hn : 0  <  p.natDegree) (hcenter : IsCentered p) (D : ℝ → ℝ)
    (hD : ∀ θ : ℝ, Tendsto (fun R : ℝ => modelProjectionSlope p.natDegree θ * R -
      projectionLength (inverseLineTruncation p R) θ) atTop (𝓝 (D θ))) :
    ∀ᵐ θ : ℝ, 0 ≤ D θ :=
  (centered_projection_deficit_spec_ae p hp hn hcenter D hD).mono (fun _ h => h.1)
/-- Nonnegativity of the actual target-truncated line deficit for every
centered monic polynomial, with no assumption that its coefficients or
critical values are real. -/
theorem exists_centered_nonnegative_line_deficit (p : ℂ[X]) (hp : p.Monic)
    (hn : 0  <  p.natDegree) (hcenter : IsCentered p) :
    ∃ d : ℝ, 0 ≤ d ∧ Tendsto
      (fun R : ℝ => 2 * p.natDegree * R - (μH[1] (inverseLineTruncation p R)).toReal)
      atTop (𝓝 d) := by
  obtain ⟨D, hDi, hD, hlim⟩ := centered_deficit_is_angular_limit p hp hn hcenter
  refine ⟨(∫ θ in Set.Icc (0 : ℝ) Real.pi, D θ) / 2, ?_, hlim⟩
  apply div_nonneg _ (by norm_num)
  apply integral_nonneg_of_ae
  exact ae_restrict_of_ae (centered_projection_deficit_nonneg_ae p hp hn hcenter D hD)
theorem exists_nonnegative_line_deficit (p : ℂ[X]) (hp : p.Monic) (hn : 0  <  p.natDegree) :
    ∃ d : ℝ, 0 ≤ d ∧ Tendsto
      (fun R : ℝ => 2 * p.natDegree * R - (μH[1] (inverseLineTruncation p R)).toReal)
      atTop (𝓝 d) := by
  obtain ⟨hm, hdeg, hc, _⟩ := centeredPolynomial_spec p hp hn
  obtain ⟨d, hd, hlim⟩ := exists_centered_nonnegative_line_deficit (centeredPolynomial p) hm
    (by simpa [hdeg] using hn) hc
  refine ⟨d, hd, ?_⟩
  simpa only [centeredPolynomial, natDegree_comp_translate, inverse_line_length_comp_translate] using hlim
end EHP
end
end
-- ===== EHP.AffineDeficit =====
section
noncomputable section
open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal
namespace EHP
def affineLineTruncation (p : ℂ[X]) (w₀ u : ℂ) (R : ℝ) : Set ℂ :=
  p.eval ⁻¹' ((fun t : ℝ => w₀ + u * (t : ℂ)) ''
    Set.Icc (-(R ^ p.natDegree)) (R ^ p.natDegree))
/-- The simultaneous source/target rotation used to normalize a line
preserves both monicity and the geometric length of each truncation. -/
theorem normalize_affine_line (p : ℂ[X]) (hp : p.Monic) (hn : 0  <  p.natDegree)
    (w₀ u : ℂ) (hu : ‖u‖ = 1) :
    ∃ q : ℂ[X], q.Monic ∧ q.natDegree = p.natDegree ∧
      ∀ R : ℝ, μH[1] (inverseLineTruncation q R) = μH[1] (affineLineTruncation p w₀ u R) := by
  have hu0 : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; norm_num)
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq u hn
  have hvnorm : ‖v‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg v) hn.ne').mp (by rw [← norm_pow, hv, hu])
  have hv0 : v ≠ 0 := norm_pos_iff.mp (by rw [hvnorm]; norm_num)
  let q : ℂ[X] := C u⁻¹ * ((p - C w₀).comp (C v * X))
  have hdeg : q.natDegree = p.natDegree := by
    simp [q, natDegree_C_mul (inv_ne_zero hu0), natDegree_comp,
      natDegree_C_mul_X v hv0, natDegree_sub_C]
  have hmon : q.Monic := by
    have hl : (p - C w₀).leadingCoeff = p.leadingCoeff :=
      leadingCoeff_sub_of_degree_lt (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hn))
    apply monic_C_mul_of_mul_leadingCoeff_eq_one
    rw [leadingCoeff_comp (by rw [natDegree_C_mul_X v hv0]; decide),
      hl, hp.leadingCoeff, leadingCoeff_C_mul_X,
      natDegree_sub_C, one_mul, hv, inv_mul_cancel₀ hu0]
  refine ⟨q, hmon, hdeg, ?_⟩
  intro R
  have heq : inverseLineTruncation q R =
      (fun z : ℂ => v * z) ⁻¹' affineLineTruncation p w₀ u R := by
    ext z
    change q.eval z ∈ Complex.ofReal '' Set.Icc (-(R ^ q.natDegree)) (R ^ q.natDegree) ↔ _
    rw [hdeg]
    change (∃ t ∈ Set.Icc (-(R ^ p.natDegree)) (R ^ p.natDegree), (t : ℂ) = q.eval z) ↔
      ∃ t ∈ Set.Icc (-(R ^ p.natDegree)) (R ^ p.natDegree), w₀ + u * (t : ℂ) = p.eval (v * z)
    have hqeval : q.eval z = u⁻¹ * (p.eval (v * z) - w₀) := by simp [q, eval_comp]
    constructor
    · rintro ⟨t, ht, he⟩
      refine ⟨t, ht, ?_⟩
      rw [he, hqeval, ← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
      ring
    · rintro ⟨t, ht, he⟩
      refine ⟨t, ht, ?_⟩
      rw [hqeval, ← he]
      simp [inv_mul_cancel₀ hu0, ← mul_assoc]
  have hi : Isometry (fun z : ℂ => v * z) := by
    apply isometry_iff_dist_eq.mpr
    intro z w
    simp only [dist_eq_norm, ← mul_sub, norm_mul, hvnorm, one_mul]
  have hs : Function.Surjective (fun z : ℂ => v * z) := mul_left_surjective₀ hv0
  rw [heq, hi.hausdorffMeasure_preimage (Or.inr hs)]
  simp [hs.range_eq]
/-- The finite target-truncation limit exists for every affine line,
with no reality or centering assumption on the monic polynomial. -/
theorem exists_affine_line_deficit_limit (p : ℂ[X]) (hp : p.Monic) (hn : 0  <  p.natDegree)
    (w₀ u : ℂ) (hu : ‖u‖ = 1) :
    ∃ D : ℝ, Tendsto
      (fun R : ℝ => 2 * p.natDegree * R -
        (μH[1] (affineLineTruncation p w₀ u R)).toReal) atTop (𝓝 D) := by
  obtain ⟨q, hq, hdeg, heq⟩ := normalize_affine_line p hp hn w₀ u hu
  obtain ⟨D, hD⟩ := exists_line_deficit_limit q hq (by simpa [hdeg] using hn)
  exact ⟨D, by simpa only [hdeg, heq] using hD⟩
end EHP
end
end
-- ===== EHP.AffineNonnegative =====
section
noncomputable section
open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal
namespace EHP
theorem exists_nonnegative_affine_line_deficit (p : ℂ[X]) (hp : p.Monic)
    (hn : 0  <  p.natDegree) (w₀ u : ℂ) (hu : ‖u‖ = 1) :
    ∃ d : ℝ, 0 ≤ d ∧ Tendsto
      (fun R : ℝ => 2 * p.natDegree * R -
        (μH[1] (affineLineTruncation p w₀ u R)).toReal) atTop (𝓝 d) := by
  obtain ⟨q, hq, hdeg, heq⟩ := normalize_affine_line p hp hn w₀ u hu
  obtain ⟨d, hd, hlim⟩ := exists_nonnegative_line_deficit q hq (by simpa [hdeg] using hn)
  exact ⟨d, hd, by simpa only [hdeg, heq] using hlim⟩
end EHP
end
end
-- ===== EHP.DeficitCrofton =====
section
noncomputable section
open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal
namespace EHP
/-- The finite real limit of the actual target-truncated length deficit.
Existence is proved below for every monic polynomial of positive degree. -/
def lineDeficit (p : ℂ[X]) : ℝ :=
  limUnder atTop (fun R : ℝ => 2 * p.natDegree * R -
    (μH[1] (inverseLineTruncation p R)).toReal)
theorem tendsto_lineDeficit (p : ℂ[X]) (hp : p.Monic) (hn : 0  <  p.natDegree) :
    Tendsto (fun R : ℝ => 2 * p.natDegree * R -
      (μH[1] (inverseLineTruncation p R)).toReal) atTop (𝓝 (lineDeficit p)) :=
  tendsto_nhds_limUnder (exists_line_deficit_limit p hp hn)
theorem lineDeficit_nonneg (p : ℂ[X]) (hp : p.Monic) (hn : 0  <  p.natDegree) :
    0 ≤ lineDeficit p := by
  obtain ⟨d, hd, hlim⟩ := exists_nonnegative_line_deficit p hp hn
  rwa [tendsto_nhds_unique (tendsto_lineDeficit p hp hn) hlim]
/-- Crofton's deficit formula with the target cutoff used in the manuscript.
The finite limit, angular dominated convergence and missing-intersection
identity are all proved; this is not an assumption about renormalized lengths. -/
theorem centered_lineDeficit_crofton (p : ℂ[X]) (hp : p.Monic)
    (hn : 0  <  p.natDegree) (hcenter : IsCentered p) :
    ENNReal.ofReal (2 * lineDeficit p) =
      ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
        (p.natDegree : ℝ≥0∞) -
          curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h := by
  obtain ⟨D, hDi, hD, hlim⟩ := centered_deficit_is_angular_limit p hp hn hcenter
  have hspec := centered_projection_deficit_spec_ae p hp hn hcenter D hD
  have hnonneg : ∀ᵐ θ ∂(volume.restrict (Set.Icc (0 : ℝ) Real.pi)), 0 ≤ D θ :=
    ae_restrict_of_ae (hspec.mono (fun _ h => h.1))
  have hid : lineDeficit p = (∫ θ in Set.Icc (0 : ℝ) Real.pi, D θ) / 2 :=
    tendsto_nhds_unique (tendsto_lineDeficit p hp hn) hlim
  rw [hid, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [ofReal_integral_eq_lintegral_ofReal hDi hnonneg]
  apply lintegral_congr_ae
  exact ae_restrict_of_ae (hspec.mono (fun _ h => h.2))
theorem lineDeficit_comp_translate (p : ℂ[X]) (c : ℂ) :
    lineDeficit (p.comp (X + C c)) = lineDeficit p := by
  simp only [lineDeficit, natDegree_comp_translate, inverse_line_length_comp_translate]
end EHP
end
end
-- ===== EHP.ProjectiveArgument =====
section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
/-- An argument modulo pi, in the chart excluding the imaginary axis. -/
def projectiveArgument (z : ℂ) : ℝ := Real.arctan (z.im / z.re)
theorem projectiveArgument_mem (z : ℂ) :
    projectiveArgument z ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  Real.arctan_mem_Ioo _
theorem projectiveArgument_fiber (z : ℂ) (hz : z ≠ 0) (φ : ℝ)
    (hφ : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (z.re ≠ 0 ∧ projectiveArgument z = φ) ↔
      (Complex.exp (-(φ : ℂ) * Complex.I) * z).im = 0 := by
  have hc : Real.cos φ ≠ 0 := (Real.cos_pos_of_mem_Ioo hφ).ne'
  have he : (Complex.exp (-(φ : ℂ) * Complex.I) * z).im =
      Real.cos φ * z.im - Real.sin φ * z.re := by
    simp [Complex.mul_im, Complex.exp_re, Complex.exp_im]
    ring
  rw [he]
  constructor
  · rintro ⟨hr, ha⟩
    have ht : z.im / z.re = Real.tan φ := by
      rw [← ha, projectiveArgument, Real.tan_arctan]
    rw [Real.tan_eq_sin_div_cos] at ht
    exact sub_eq_zero.mpr (by
      have := (div_eq_div_iff hr hc).mp ht
      nlinarith)
  · intro heq
    have hr : z.re ≠ 0 := by
      intro hr
      have hi : z.im = 0 := by
        have : Real.cos φ * z.im = 0 := by simpa [hr] using heq
        exact (mul_eq_zero.mp this).resolve_left hc
      exact hz (Complex.ext hr hi)
    refine ⟨hr, Real.arctan_eq_of_tan_eq ?_ hφ⟩
    rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hc hr]
    nlinarith
theorem projectiveArgument_hasStrictDerivAt {f : ℝ → ℂ} {d : ℂ} {x : ℝ}
    (hf : HasStrictDerivAt f d x) (hx : (f x).re ≠ 0) :
    HasStrictDerivAt (fun t => projectiveArgument (f t)) (d / f x).im x := by
  have hr : HasStrictDerivAt (fun t => (f t).re) d.re x := by
    simpa using! (Complex.reCLM.hasStrictFDerivAt.comp_hasStrictDerivAt x hf)
  have hi : HasStrictDerivAt (fun t => (f t).im) d.im x := by
    simpa using! (Complex.imCLM.hasStrictFDerivAt.comp_hasStrictDerivAt x hf)
  have h := (Real.hasStrictDerivAt_arctan ((f x).im / (f x).re)).comp x (hi.div hr hx)
  convert h using 1 <;> try rfl
  rw [Complex.div_im, Complex.normSq_apply]
  have hsq : (f x).re * (f x).re + (f x).im * (f x).im ≠ 0 := by
    nlinarith [sq_pos_of_ne_zero hx, sq_nonneg (f x).im]
  field_simp
/-- Distinct parameters where a complex curve meets a target line through zero. -/
def targetAngleCount (f : ℝ → ℂ) (φ : ℝ) : ℝ≥0∞ :=
  ({x : ℝ | (Complex.exp (-(φ : ℂ) * Complex.I) * f x).im = 0}.encard : ℝ≥0∞)
theorem targetAngleCount_eq_projective_fiber (f : ℝ → ℂ)
    (hnz : ∀ x, f x ≠ 0) (φ : ℝ)
    (hφ : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    targetAngleCount f φ =
      realFiberCount (fun x => projectiveArgument (f x)) {x | (f x).re ≠ 0} φ := by
  apply congrArg (fun S : Set ℝ => (S.encard : ℝ≥0∞))
  ext x
  exact (projectiveArgument_fiber (f x) (hnz x) φ hφ).symm
/-- The angular multiplicity formula in one chart. Its right-hand side
is the absolute logarithmic derivative, with no choice of a continuous
global argument and no restriction on its stationary points. -/
theorem targetAngleCount_integral_chart (f d : ℝ → ℂ)
    (hf : ∀ x, HasStrictDerivAt f (d x) x) (hd : Measurable d)
    (hnz : ∀ x, f x ≠ 0) :
    (∫⁻ φ in Ioo (-(Real.pi / 2)) (Real.pi / 2), targetAngleCount f φ) =
      ∫⁻ x in {x | (f x).re ≠ 0}, ENNReal.ofReal |(d x / f x).im| := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr
    (fun x => (hf x).hasDerivAt.continuousAt)
  have hS : MeasurableSet {x | (f x).re ≠ 0} :=
    (isClosed_eq (Complex.continuous_re.comp hfc) continuous_const).measurableSet.compl
  have hdm : Measurable (fun x => (d x / f x).im) :=
    Complex.continuous_im.measurable.comp (hd.div hfc.measurable)
  have hder (x : ℝ) (hx : x ∈ {x | (f x).re ≠ 0}) :
      HasStrictDerivAt (fun t => projectiveArgument (f t)) (d x / f x).im x :=
    projectiveArgument_hasStrictDerivAt (hf x) hx
  have hsupp : Function.support
      (realFiberCount (fun x => projectiveArgument (f x)) {x | (f x).re ≠ 0}) ⊆
        Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    intro φ hφ
    by_contra hout
    apply hφ
    have he : {x : ℝ | (f x).re ≠ 0 ∧ projectiveArgument (f x) = φ} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hout (hx.2 ▸ projectiveArgument_mem (f x))
    simp only [realFiberCount, Set.mem_ofPred_eq, he, Set.encard_empty, ENat.toENNReal_zero]
  calc
    _ = ∫⁻ φ in Ioo (-(Real.pi / 2)) (Real.pi / 2),
        realFiberCount (fun x => projectiveArgument (f x)) {x | (f x).re ≠ 0} φ := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      exact targetAngleCount_eq_projective_fiber f hnz
    _ = ∫⁻ φ, realFiberCount (fun x => projectiveArgument (f x))
        {x | (f x).re ≠ 0} φ := setLIntegral_eq_of_support_subset hsupp
    _ = _ := real_area_formula _ _ _ hS hdm hder
theorem targetAngleCount_integral (f d : ℝ → ℂ)
    (hf : ∀ x, HasStrictDerivAt f (d x) x) (hd : Measurable d)
    (hnz : ∀ x, f x ≠ 0) (hcut : volume {x | (f x).re = 0} = 0) :
    (∫⁻ φ in Ioo (-(Real.pi / 2)) (Real.pi / 2), targetAngleCount f φ) =
      ∫⁻ x : ℝ, ENNReal.ofReal |(d x / f x).im| := by
  have hae : ∀ᵐ x : ℝ, x ∈ {x | (f x).re ≠ 0} := by
    rw [ae_iff]
    simpa using hcut
  rw [targetAngleCount_integral_chart f d hf hd hnz,
    Measure.restrict_eq_self_of_ae_mem hae]
theorem targetAngleCount_aemeasurable_chart (f d : ℝ → ℂ)
    (hf : ∀ x, HasStrictDerivAt f (d x) x) (hd : Measurable d)
    (hnz : ∀ x, f x ≠ 0) :
    AEMeasurable (targetAngleCount f)
      (volume.restrict (Ioo (-(Real.pi / 2)) (Real.pi / 2))) := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr
    (fun x => (hf x).hasDerivAt.continuousAt)
  have hS : MeasurableSet {x | (f x).re ≠ 0} :=
    (isClosed_eq (Complex.continuous_re.comp hfc) continuous_const).measurableSet.compl
  have hm := realFiberCount_aemeasurable
    (fun x => projectiveArgument (f x)) (fun x => (d x / f x).im)
    {x | (f x).re ≠ 0} hS (Complex.continuous_im.measurable.comp (hd.div hfc.measurable))
    (fun x hx => projectiveArgument_hasStrictDerivAt (hf x) hx)
  apply hm.restrict.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with φ hφ
  exact (targetAngleCount_eq_projective_fiber f hnz φ hφ).symm
end EHP
end
end
-- ===== EHP.SliceRolle =====
section
noncomputable section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
/-- Iterated Rolle's theorem counts distinct real roots, so it remains
valid in the presence of tangencies and repeated critical points. -/
theorem real_root_count_le_iterated_derivative (S : ℝ[X]) (k : ℕ) :
    S.roots.toFinset.card ≤ (derivative^[k] S).roots.toFinset.card + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := (derivative^[k] S).card_roots_toFinset_le_derivative
    rw [Function.iterate_succ_apply']
    omega
/-- Two distinct real zeros of a cubic force a nonnegative discriminant.
The statement also allows a vanishing cubic coefficient. -/
theorem cubic_discr_nonneg_of_two_roots (P : Cubic ℝ) (x y : ℝ) (hxy : x ≠ y)
    (hx : P.toPoly.eval x = 0) (hy : P.toPoly.eval y = 0) : 0 ≤ P.discr := by
  have hx' : P.a * x ^ 3 + P.b * x ^ 2 + P.c * x + P.d = 0 := by
    simpa only [Cubic.toPoly, eval_add, eval_mul, eval_pow, eval_C, eval_X] using hx
  have hy' : P.a * y ^ 3 + P.b * y ^ 2 + P.c * y + P.d = 0 := by
    simpa only [Cubic.toPoly, eval_add, eval_mul, eval_pow, eval_C, eval_X] using hy
  have hmul : (x - y) * (P.a * (x ^ 2 + x * y + y ^ 2) + P.b * (x + y) + P.c) = 0 := by
    nlinarith [hx', hy']
  have hc : P.c = -P.a * (x ^ 2 + x * y + y ^ 2) - P.b * (x + y) := by
    have hh := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hxy)
    linarith
  have hd : P.d = P.a * x * y * (x + y) + P.b * x * y := by
    rw [hc] at hx'
    nlinarith [hx']
  have hdis : P.discr = ((x - y) * (P.a * (2 * x + y) + P.b) *
      (P.a * (x + 2 * y) + P.b)) ^ 2 := by
    dsimp only [Cubic.discr]
    rw [hc, hd]
    ring
  rw [hdis]
  exact sq_nonneg _
theorem cubic_real_root_count_le_one_of_discr_neg (P : Cubic ℝ) (hd : P.discr  <  0) :
    P.toPoly.roots.toFinset.card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x hx y hy
  by_contra hxy
  have hh := cubic_discr_nonneg_of_two_roots P x y hxy
    (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx))
    (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hy))
  linarith
theorem real_root_count_le_of_cubic_derivative (S : ℝ[X]) (k : ℕ) (P : Cubic ℝ)
    (hderiv : derivative^[k] S = P.toPoly) (hd : P.discr  <  0) :
    S.roots.toFinset.card ≤ k + 1 := by
  have hR := real_root_count_le_iterated_derivative S k
  rw [hderiv] at hR
  have hC := cubic_real_root_count_le_one_of_discr_neg P hd
  omega
theorem polynomial_intersection_count_eq_root_card (p : ℂ[X]) (θ h : ℝ)
    (hs : realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h ≠ 0) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h =
      ((realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h).roots.toFinset.card : ℝ≥0∞) := by
  rw [polynomial_intersection_count_eq, sliceIntersectionParameters_eq_roots _ _ _ hs]
  simp
/-- The cubic test forces two missing geometric intersections when
the number of differentiations is `natDegree p - 3`. -/
theorem intersection_count_le_of_cubic_derivative (p : ℂ[X]) (θ h : ℝ) (k : ℕ)
    (P : Cubic ℝ) (hs : realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h ≠ 0)
    (hderiv : derivative^[k] (realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h) = P.toPoly)
    (hd : P.discr  <  0) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h ≤ (k + 1 : ℕ) := by
  rw [polynomial_intersection_count_eq_root_card p θ h hs]
  exact_mod_cast real_root_count_le_of_cubic_derivative _ k P hderiv hd
end EHP
end
end
-- ===== EHP.SliceCubic =====
section
noncomputable section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem imaginaryPart_derivative (p : ℂ[X]) :
    (imaginaryPart p).derivative = imaginaryPart p.derivative := by
  ext j
  simp [coeff_derivative, Complex.mul_im]
theorem imaginaryPart_iterated_derivative (p : ℂ[X]) (k : ℕ) :
    derivative^[k] (imaginaryPart p) = imaginaryPart (derivative^[k] p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, imaginaryPart_derivative]
theorem iterated_derivative_comp_linear (p : ℂ[X]) (u v : ℂ) (k : ℕ) :
    derivative^[k] (p.comp (C u * X + C v)) =
      C (u ^ k) * (derivative^[k] p).comp (C u * X + C v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, derivative_comp,
      derivative_add, derivative_mul, derivative_C, zero_mul, derivative_X, mul_one,
      zero_add, add_zero, pow_succ, C_mul]
    ring
theorem realSlice_iterated_derivative (p : ℂ[X]) (u : ℂ) (h : ℝ) (k : ℕ) :
    derivative^[k] (realSlice p u h) =
      imaginaryPart (C (u ^ k) * (derivative^[k] p).comp
        (C u * X + C (u * (h : ℂ) * Complex.I))) := by
  rw [realSlice, imaginaryPart_iterated_derivative, iterated_derivative_comp_linear]
/-- The actual cubic left by differentiating a real slice `n-3` times.
No numerical surrogate for its coefficients is used. -/
def sliceCubic (p : ℂ[X]) (u : ℂ) (h : ℝ) : Cubic ℝ :=
  let S := derivative^[p.natDegree - 3] (realSlice p u h)
  ⟨S.coeff 3, S.coeff 2, S.coeff 1, S.coeff 0⟩
theorem sliceCubic_toPoly (p : ℂ[X]) (u : ℂ) (h : ℝ) (hn : 3 ≤ p.natDegree) :
    (sliceCubic p u h).toPoly = derivative^[p.natDegree - 3] (realSlice p u h) := by
  have hdeg : (derivative^[p.natDegree - 3] (realSlice p u h)).natDegree ≤ 3 := by
    have hi := natDegree_iterate_derivative (realSlice p u h) (p.natDegree - 3)
    have hs := realSlice_natDegree_le p u h
    omega
  ext j
  by_cases hj : j ≤ 3
  · interval_cases j <;> simp [sliceCubic]
  · rw [Cubic.coeff_eq_zero (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
theorem sliceCubic_discr_neg_intersection_bound (p : ℂ[X]) (θ h : ℝ)
    (hn : 3 ≤ p.natDegree)
    (hs : realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h ≠ 0)
    (hd : (sliceCubic p (Complex.exp ((θ : ℂ) * Complex.I)) h).discr  <  0) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h ≤ (p.natDegree - 2 : ℕ) := by
  have hh := intersection_count_le_of_cubic_derivative p θ h (p.natDegree - 3)
    (sliceCubic p (Complex.exp ((θ : ℂ) * Complex.I)) h) hs
    (sliceCubic_toPoly p _ h hn).symm hd
  have heq : p.natDegree - 3 + 1 = p.natDegree - 2 := by omega
  simpa only [heq] using hh
/-- The manuscript's expanded discriminant identity is an exact real
polynomial identity, including degenerate coefficient configurations. -/
theorem cubic_slice_discriminant_identity (X₀ Y j₀ j₁ c h : ℝ)
    (hunit : X₀ ^ 2 + Y ^ 2 = 1) :
    (Cubic.mk Y (3 * h * X₀) (j₁ - 3 * h ^ 2 * Y)
      (c + h * j₀ - h ^ 3 * X₀)).discr =
    -27 * ((h * (Y * j₀ - X₀ * j₁) + Y * c) ^ 2 +
      (4 / 27 : ℝ) * Y * j₁ ^ 3 + h ^ 2 *
        (4 * h * X₀ * c - (4 / 3 : ℝ) * j₁ ^ 2 +
          4 * h ^ 2 * (X₀ * j₀ + Y * j₁ - h ^ 2))) := by
  dsimp only [Cubic.discr]
  linear_combination 108 * h ^ 6 * (X₀ ^ 2 + Y ^ 2 + 1) * hunit -
    108 * h ^ 4 * (X₀ * j₀ + Y * j₁) * hunit -
    108 * h ^ 3 * X₀ * c * hunit + 36 * h ^ 2 * j₁ ^ 2 * hunit
end EHP
end
end
-- ===== EHP.DeficitLowerBounds =====
section
noncomputable section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem ae_realSlice_ne_zero (p : ℂ[X]) (hp : p.Monic) (hn : 0  <  p.natDegree) :
    ∀ᵐ θ : ℝ, ∀ h : ℝ, realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h ≠ 0 := by
  have hae : ∀ᵐ θ : ℝ, Real.sin ((p.natDegree : ℝ) * θ) ≠ 0 := by
    rw [ae_iff]
    simpa using (countable_zero_slice_directions p.natDegree hn).measure_zero volume
  filter_upwards [hae] with θ hθ
  intro h
  apply realSlice_ne_zero p hp (Complex.exp_ne_zero _) h
  have he : (Complex.exp ((θ : ℂ) * Complex.I) ^ p.natDegree).im =
      Real.sin ((p.natDegree : ℝ) * θ) := by
    rw [← Complex.exp_nat_mul]
    simpa [Complex.ofReal_mul, mul_assoc] using
      Complex.exp_ofReal_mul_I_im ((p.natDegree : ℝ) * θ)
  rwa [he]
/-- Any measurable-region certificate for missing intersections gives a
lower bound for the actual limiting length deficit. The inequality is
stated for nonnegative functions so disjoint certified cells can be added. -/
theorem lineDeficit_ge_intersection_bound (p : ℂ[X]) (hp : p.Monic)
    (hn : 0  <  p.natDegree) (hcenter : IsCentered p) (B : ℝ → ℝ → ℝ≥0∞)
    (hB : ∀ᵐ θ : ℝ, ∀ h : ℝ, 2 * B θ h ≤ (p.natDegree : ℝ≥0∞) -
      curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, B θ h) ≤ ENNReal.ofReal (lineDeficit p) := by
  have htwo : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hh : (2 : ℝ≥0∞) * (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, B θ h) ≤ 
      ENNReal.ofReal (2 * lineDeficit p) := by
    rw [centered_lineDeficit_crofton p hp hn hcenter]
    rw [← lintegral_const_mul' _ _ htwo]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae hB] with θ hθ
    rw [← lintegral_const_mul' _ _ htwo]
    exact lintegral_mono (hθ)
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at hh
  norm_num only [ENNReal.ofReal_ofNat] at hh
  have hcancel := mul_le_mul_of_nonneg_left hh (show (0 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ from zero_le)
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) htwo,
    one_mul] using hcancel
theorem two_le_missing_of_count_bound (n : ℕ) (hn : 2 ≤ n) (N : ℝ≥0∞)
    (hN : N ≤ (n - 2 : ℕ)) : (2 : ℝ≥0∞) ≤ (n : ℝ≥0∞) - N := by
  apply ENNReal.le_sub_of_add_le_left (ne_of_lt (hN.trans_lt (ENNReal.natCast_lt_top _)))
  calc
    N + 2 ≤ ((n - 2 : ℕ) : ℝ≥0∞) + 2 := add_le_add hN le_rfl
    _ = (n : ℝ≥0∞) := by exact_mod_cast Nat.sub_add_cancel hn
/-- The area of the negative-discriminant slices is a rigorous lower
bound, including all parameter collisions allowed by the polynomial. -/
theorem lineDeficit_ge_cubic_discriminant_area (p : ℂ[X]) (hp : p.Monic)
    (hn : 3 ≤ p.natDegree) (hcenter : IsCentered p) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      if (sliceCubic p (Complex.exp ((θ : ℂ) * Complex.I)) h).discr  <  0
        then (1 : ℝ≥0∞) else 0) ≤ ENNReal.ofReal (lineDeficit p) := by
  classical
  apply lineDeficit_ge_intersection_bound p hp (by omega) hcenter
  filter_upwards [ae_realSlice_ne_zero p hp (by omega)] with θ hθ
  intro h
  split_ifs with hd
  · simp only [mul_one]
    exact two_le_missing_of_count_bound p.natDegree (by omega) _
      (sliceCubic_discr_neg_intersection_bound p θ h hn (hθ h) hd)
  · simp
end EHP
end
end
-- ===== EHP.GeneralSlices =====
section
noncomputable section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem realSlice_top_coeff_general (p : ℂ[X]) {u : ℂ} (hu : u ≠ 0) (h : ℝ) :
    (realSlice p u h).coeff p.natDegree = (p.leadingCoeff * u ^ p.natDegree).im := by
  rw [realSlice, imaginaryPart_coeff]
  have hl := natDegree_linear (b := u * (h : ℂ) * Complex.I) hu
  have hc := p.coeff_comp_degree_mul_degree (q := C u * X + C (u * (h : ℂ) * Complex.I))
    (by rw [hl]; decide)
  rw [hl, mul_one, leadingCoeff_linear hu] at hc
  exact congrArg Complex.im hc
theorem countable_sine_zero_directions (n : ℕ) (hn : 0  <  n) (α : ℝ) :
    {θ : ℝ | Real.sin ((n : ℝ) * θ + α) = 0}.Countable := by
  have hnz : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  apply (Set.countable_range (fun k : ℤ => ((k : ℝ) * Real.pi - α) / (n : ℝ))).mono
  intro θ hθ
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hθ
  refine ⟨k, (div_eq_iff hnz).mpr ?_⟩
  linarith
theorem ae_realSlice_ne_zero_general (p : ℂ[X]) (hn : 0  <  p.natDegree) :
    ∀ᵐ θ : ℝ, ∀ h : ℝ, realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h ≠ 0 := by
  have hp : p ≠ 0 := ne_zero_of_natDegree_gt hn
  have hlead : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hae : ∀ᵐ θ : ℝ, Real.sin ((p.natDegree : ℝ) * θ + p.leadingCoeff.arg) ≠ 0 := by
    rw [ae_iff]
    simpa using (countable_sine_zero_directions p.natDegree hn p.leadingCoeff.arg).measure_zero volume
  filter_upwards [hae] with θ hθ
  have he : (p.leadingCoeff * Complex.exp ((θ : ℂ) * Complex.I) ^ p.natDegree).im =
      ‖p.leadingCoeff‖ * Real.sin ((p.natDegree : ℝ) * θ + p.leadingCoeff.arg) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I p.leadingCoeff]
    rw [mul_assoc, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have hexp : (p.leadingCoeff.arg : ℂ) * Complex.I +
        (p.natDegree : ℂ) * ((θ : ℂ) * Complex.I) =
        (((p.natDegree : ℝ) * θ + p.leadingCoeff.arg : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp]
    rw [Complex.mul_im]
    simp only [Complex.ofReal_im, zero_mul, Complex.ofReal_re, add_zero,
      Complex.exp_ofReal_mul_I_im]
  intro h hz
  have H := realSlice_top_coeff_general p (Complex.exp_ne_zero ((θ : ℂ) * Complex.I)) h
  rw [he, hz, coeff_zero] at H
  exact (mul_ne_zero (norm_ne_zero_iff.mpr hlead) hθ) H.symm
theorem ae_polynomial_intersection_bound_general (p : ℂ[X]) (hn : 0  <  p.natDegree) :
    ∀ᵐ θ : ℝ, ∀ h : ℝ,
      curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h ≤ p.natDegree := by
  filter_upwards [ae_realSlice_ne_zero_general p hn] with θ hθ
  intro h
  rw [polynomial_intersection_count_eq_root_card p θ h (hθ h)]
  exact_mod_cast sliceIntersection_count_le p (Complex.exp ((θ : ℂ) * Complex.I)) h
end EHP
end
end
-- ===== EHP.PolynomialAngleVariation =====
section
noncomputable section
open Polynomial MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
theorem polynomial_real_parameter_hasStrictDerivAt (P : ℂ[X]) (x : ℝ) :
    HasStrictDerivAt (fun t : ℝ => P.eval (t : ℂ)) (P.derivative.eval (x : ℂ)) x := by
  have h := ((P.hasStrictDerivAt (x : ℂ)).hasStrictFDerivAt.restrictScalars ℝ).comp
    x Complex.ofRealCLM.hasStrictFDerivAt
  simpa using! h.hasStrictDerivAt
/-- The only chart cut consists of zeros of a nonzero real polynomial. -/
theorem polynomial_real_part_zero_null (P : ℂ[X])
    (hP : imaginaryPart (C Complex.I * P) ≠ 0) :
    volume {x : ℝ | (P.eval (x : ℂ)).re = 0} = 0 := by
  have he : {x : ℝ | (P.eval (x : ℂ)).re = 0} =
      {x : ℝ | (imaginaryPart (C Complex.I * P)).IsRoot x} := by
    ext x
    simp [Polynomial.IsRoot, imaginaryPart_eval, Complex.mul_im]
  rw [he]
  exact (Polynomial.finite_setOfPred_isRoot hP).measure_zero volume
theorem polynomial_real_angle_integral (P : ℂ[X])
    (hnz : ∀ x : ℝ, P.eval (x : ℂ) ≠ 0)
    (hP : imaginaryPart (C Complex.I * P) ≠ 0) :
    (∫⁻ φ in Ioo (-(Real.pi / 2)) (Real.pi / 2),
      targetAngleCount (fun x : ℝ => P.eval (x : ℂ)) φ) =
        ∫⁻ x : ℝ, ENNReal.ofReal |(P.derivative.eval (x : ℂ) / P.eval (x : ℂ)).im| :=
  targetAngleCount_integral _ _ (polynomial_real_parameter_hasStrictDerivAt P)
    (P.derivative.continuous.comp Complex.continuous_ofReal).measurable hnz
    (polynomial_real_part_zero_null P hP)
/-- The polynomial obtained by restricting a complex polynomial to a source line. -/
def sourceLinePolynomial (P : ℂ[X]) (u : ℂ) (h : ℝ) : ℂ[X] :=
  P.comp (C u * X + C (u * (h : ℂ) * Complex.I))
theorem sourceLinePolynomial_eval (P : ℂ[X]) (u : ℂ) (h x : ℝ) :
    (sourceLinePolynomial P u h).eval (x : ℂ) =
      P.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I)) := by
  simp only [sourceLinePolynomial, eval_comp, eval_add, eval_mul, eval_C, eval_X]
  congr 1
  ring
theorem sourceLinePolynomial_derivative_eval (P : ℂ[X]) (u : ℂ) (h x : ℝ) :
    (sourceLinePolynomial P u h).derivative.eval (x : ℂ) =
      u * P.derivative.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I)) := by
  simp only [sourceLinePolynomial, derivative_comp, derivative_add,
    derivative_C_mul_X, derivative_C, add_zero, eval_mul, eval_C, eval_comp,
    eval_add, eval_mul, eval_C, eval_X]
  congr 1
  congr 1
  ring
theorem sourceLinePolynomial_chart_ne_zero (P : ℂ[X]) (u : ℂ) (h : ℝ)
    (hu : u ≠ 0) (hreal : (P.leadingCoeff * u ^ P.natDegree).re ≠ 0) :
    imaginaryPart (C Complex.I * sourceLinePolynomial P u h) ≠ 0 := by
  have he : (sourceLinePolynomial P u h).coeff P.natDegree =
      P.leadingCoeff * u ^ P.natDegree := by
    have hl := natDegree_linear (b := u * (h : ℂ) * Complex.I) hu
    have hh := P.coeff_comp_degree_mul_degree
      (q := C u * X + C (u * (h : ℂ) * Complex.I)) (by rw [hl]; decide)
    simpa only [sourceLinePolynomial, hl, mul_one, leadingCoeff_linear hu] using hh
  intro hz
  have hh := congrArg (fun q : ℝ[X] => q.coeff P.natDegree) hz
  simp only [imaginaryPart_coeff, coeff_C_mul, he, coeff_zero, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add] at hh
  exact hreal hh
theorem polynomial_sourceLine_angle_integral (P : ℂ[X]) (u : ℂ) (h : ℝ)
    (hu : u ≠ 0) (hreal : (P.leadingCoeff * u ^ P.natDegree).re ≠ 0)
    (hnz : ∀ x : ℝ, P.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I)) ≠ 0) :
    (∫⁻ φ in Ioo (-(Real.pi / 2)) (Real.pi / 2),
      targetAngleCount (fun x : ℝ => P.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))) φ) =
        ∫⁻ x : ℝ, ENNReal.ofReal
          |(u * P.derivative.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I)) /
            P.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))).im| := by
  have hh := polynomial_real_angle_integral (sourceLinePolynomial P u h)
    (by simpa only [sourceLinePolynomial_eval] using hnz)
    (sourceLinePolynomial_chart_ne_zero P u h hu hreal)
  simpa only [sourceLinePolynomial_eval, sourceLinePolynomial_derivative_eval] using hh
theorem ae_source_lines_miss_roots (P : ℂ[X]) (hP : P ≠ 0) (θ : ℝ) :
    ∀ᵐ h : ℝ, ∀ x : ℝ,
      P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ≠ 0 := by
  let Z : Set ℂ := {z | P.IsRoot z}
  have hZ : Z.Finite := Polynomial.finite_setOfPred_isRoot hP
  have hae : ∀ᵐ h : ℝ, h ∉ normalProjection θ '' Z := by
    rw [ae_iff]
    convert (hZ.image (normalProjection θ)).measure_zero volume using 1
    congr 1
    ext a
    simp
  filter_upwards [hae] with h hh
  intro x hx
  exact hh ⟨_, hx, normalProjection_rotated_line θ h x⟩
/-- The argument-variation identity holds for almost every source line,
without symmetry or simplicity assumptions on the polynomial. -/
theorem ae_polynomial_sourceLine_angle_integral (P : ℂ[X])
    (hn : 0  <  P.natDegree) :
    ∀ᵐ θ : ℝ, ∀ᵐ h : ℝ,
      (∫⁻ φ in Ioo (-(Real.pi / 2)) (Real.pi / 2),
        targetAngleCount (fun x : ℝ => P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))) φ) =
      ∫⁻ x : ℝ, ENNReal.ofReal
        |(Complex.exp ((θ : ℂ) * Complex.I) *
          P.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I) *
            ((x : ℂ) + (h : ℂ) * Complex.I)) /
          P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
            ((x : ℂ) + (h : ℂ) * Complex.I))).im| := by
  have hdeg : (C Complex.I * P).natDegree = P.natDegree :=
    natDegree_C_mul Complex.I_ne_zero
  filter_upwards [ae_realSlice_ne_zero_general (C Complex.I * P) (by simpa [hdeg] using hn)]
    with θ hθ
  filter_upwards [ae_source_lines_miss_roots P (ne_zero_of_natDegree_gt hn) θ] with h hh
  have hchart : imaginaryPart (C Complex.I *
      sourceLinePolynomial P (Complex.exp ((θ : ℂ) * Complex.I)) h) ≠ 0 := by
    have he : imaginaryPart (C Complex.I *
        sourceLinePolynomial P (Complex.exp ((θ : ℂ) * Complex.I)) h) =
        realSlice (C Complex.I * P) (Complex.exp ((θ : ℂ) * Complex.I)) h := by
      simp only [realSlice, sourceLinePolynomial, mul_comp, C_comp]
    rw [he]
    exact hθ h
  simpa only [sourceLinePolynomial_eval, sourceLinePolynomial_derivative_eval] using
    polynomial_real_angle_integral
      (sourceLinePolynomial P (Complex.exp ((θ : ℂ) * Complex.I)) h)
      (by simpa only [sourceLinePolynomial_eval] using hh) hchart
end EHP
end
end
-- ===== EHP.ZeroCountMeasurability =====
section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
theorem le_encard_iff_exists_fin_injective_port {α : Type*} (s : Set α) (n : ℕ) :
    (n : ℕ∞) ≤ s.encard ↔ ∃ f : Fin n → α, (∀ i, f i ∈ s) ∧ Function.Injective f := by
  constructor
  · intro h
    obtain ⟨t, hts, hte⟩ := Set.exists_subset_encard_eq h
    let := (Set.finite_of_encard_eq_coe hte).fintype
    let e := Fintype.equivFinOfCardEq <| ENat.natCast_inj.mp <| (Set.coe_fintypeCard t).trans hte
    exact ⟨Subtype.val ∘ e.symm, fun i ↦ hts (e.symm i).2,
      (Equiv.injective_comp e.symm Subtype.val).mpr Subtype.val_injective⟩
  · rintro ⟨f, hf, hfi⟩
    simpa only [ENat.card_eq_coe_fintype_card, Fintype.card_fin,
      ENat.card_coe_set_eq] using ENat.card_le_card_of_injective
        (f := fun i : Fin n ↦ (⟨f i, hf i⟩ : s)) (fun _ _ hi ↦ hfi (Subtype.ext_iff.mp hi))
/-- A locally closed subset of a sigma-compact perfectly normal space
has Borel image under a continuous map to a Hausdorff space. -/
theorem measurable_image_closed_inter_open
    {X Y : Type*} [TopologicalSpace X] [PerfectlyNormalSpace X]
    [SigmaCompactSpace X] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (f : X → Y) (hf : Continuous f) (C U : Set X)
    (hC : IsClosed C) (hU : IsOpen U) : MeasurableSet (f '' (C ∩ U)) := by
  obtain ⟨V, hV, he⟩ := hU.isClosed_compl.isGδ.eq_iInter_nat
  have hu : U = ⋃ n, (V n)ᶜ := by
    rw [← compl_iInter, ← he, compl_compl]
  have hcover : C ∩ U = ⋃ n : ℕ, ⋃ m : ℕ,
      C ∩ (V n)ᶜ ∩ compactCovering X m := by
    rw [hu]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_compl_iff]
    constructor
    · rintro ⟨hx, n, hn⟩
      obtain ⟨m, hm⟩ := exists_mem_compactCovering x
      exact ⟨n, m, ⟨hx, hn⟩, hm⟩
    · rintro ⟨n, m, ⟨hx, hn⟩, _⟩
      exact ⟨hx, n, hn⟩
  rw [hcover, image_iUnion]
  apply MeasurableSet.iUnion
  intro n
  rw [image_iUnion]
  apply MeasurableSet.iUnion
  intro m
  exact (((isCompact_compactCovering X m).inter_left
    (hC.inter (hV n).isClosed_compl)).image hf).measurableSet
/-- Geometric zero counts of a continuous real family are measurable
jointly in all parameters. Collisions and identically zero fibers are included. -/
theorem measurable_zero_encard
    {A : Type*} [MetricSpace A] [SecondCountableTopology A]
    [LocallyCompactSpace A] [MeasurableSpace A] [BorelSpace A]
    (F : A → ℝ → ℝ) (hF : Continuous (Function.uncurry F)) :
    Measurable (fun a => ({x : ℝ | F a x = 0}.encard : ℕ∞)) := by
  have hge (k : ℕ) : MeasurableSet {a : A | (k : ℕ∞) ≤ {x : ℝ | F a x = 0}.encard} := by
    let C : Set (A × (Fin k → ℝ)) := {v | ∀ i, F v.1 (v.2 i) = 0}
    let U : Set (A × (Fin k → ℝ)) := {v | Function.Injective v.2}
    have hC : IsClosed C := by
      have he : C = ⋂ i : Fin k, {v : A × (Fin k → ℝ) | F v.1 (v.2 i) = 0} := by
        ext v
        simp [C]
      rw [he]
      apply isClosed_iInter
      intro i
      apply isClosed_eq _ continuous_const
      exact hF.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
    have hU : IsOpen U := by
      have he : U = ⋂ i : Fin k, ⋂ j : Fin k,
          {v : A × (Fin k → ℝ) | v.2 i = v.2 j → i = j} := by
        ext v
        simp [U, Function.Injective]
      rw [he]
      apply isOpen_iInter_of_finite
      intro i
      apply isOpen_iInter_of_finite
      intro j
      by_cases hij : i = j
      · simp [hij]
      · have he : {v : A × (Fin k → ℝ) | v.2 i = v.2 j → i = j} =
            {v : A × (Fin k → ℝ) | v.2 i = v.2 j}ᶜ := by
          ext v
          simp [hij]
        rw [he]
        exact (isClosed_eq
          (show Continuous (fun v : A × (Fin k → ℝ) => v.2 i) by fun_prop)
          (show Continuous (fun v : A × (Fin k → ℝ) => v.2 j) by fun_prop)).isOpen_compl
    have he : {a : A | (k : ℕ∞) ≤ {x : ℝ | F a x = 0}.encard} =
        Prod.fst '' (C ∩ U) := by
      ext a
      simp only [Set.mem_ofPred_eq, le_encard_iff_exists_fin_injective_port,
        Set.mem_image, Set.mem_inter_iff, C, U]
      constructor
      · rintro ⟨v, hv, hi⟩
        exact ⟨(a, v), ⟨hv, hi⟩, rfl⟩
      · rintro ⟨⟨a', v⟩, ⟨hv, hi⟩, ha⟩
        cases ha
        exact ⟨v, hv, hi⟩
    rw [he]
    exact measurable_image_closed_inter_open Prod.fst continuous_fst C U hC hU
  apply ENat.measurable_iff.mpr
  intro k
  have he : (fun a => {x : ℝ | F a x = 0}.encard) ⁻¹' {(k : ℕ∞)} =
      {a | (k : ℕ∞) ≤ {x : ℝ | F a x = 0}.encard} \
      {a | ((k + 1 : ℕ) : ℕ∞) ≤ {x : ℝ | F a x = 0}.encard} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
    cases h : {x : ℝ | F a x = 0}.encard with
    | top => simp
    | coe m => simp only [ENat.natCast_inj, Nat.cast_le]; omega
  rw [he]
  exact (hge k).diff (hge (k + 1))
theorem measurable_zero_count
    {A : Type*} [MetricSpace A] [SecondCountableTopology A]
    [LocallyCompactSpace A] [MeasurableSpace A] [BorelSpace A]
    (F : A → ℝ → ℝ) (hF : Continuous (Function.uncurry F)) :
    Measurable (fun a => ({x : ℝ | F a x = 0}.encard : ℝ≥0∞)) :=
  Measurable.of_discrete.comp (measurable_zero_encard F hF)
end EHP
end
end
-- ===== EHP.DeficitTranslation =====
section
noncomputable section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem normalProjection_add (θ : ℝ) (z w : ℂ) :
    normalProjection θ (z + w) = normalProjection θ z + normalProjection θ w := by
  simp [normalProjection, mul_add]
theorem curveIntersectionCount_preimage_translate (S : Set ℂ) (c : ℂ) (θ h : ℝ) :
    curveIntersectionCount ((fun z : ℂ => z + c) ⁻¹' S) θ h =
      curveIntersectionCount S θ (h + normalProjection θ c) := by
  have heq : {z : ℂ | z ∈ S ∧ normalProjection θ z = h + normalProjection θ c} =
      (fun z : ℂ => z + c) ''
        {z : ℂ | z + c ∈ S ∧ normalProjection θ z = h} := by
    ext z
    constructor
    · rintro ⟨hz, hh⟩
      refine ⟨z - c, ⟨by simpa using hz, ?_⟩, by simp⟩
      rw [normalProjection_sub, hh]
      ring
    · rintro ⟨w, ⟨hw, hh⟩, rfl⟩
      exact ⟨hw, by rw [normalProjection_add, hh]⟩
  unfold curveIntersectionCount
  change (({z : ℂ | z + c ∈ S ∧ normalProjection θ z = h}).encard : ℝ≥0∞) = _
  rw [heq, (add_left_injective c).encard_image]
theorem missing_intersections_comp_translate (p : ℂ[X]) (c : ℂ) (θ : ℝ) :
    (∫⁻ h : ℝ, ((p.comp (X + C c)).natDegree : ℝ≥0∞) -
      curveIntersectionCount {z : ℂ | ((p.comp (X + C c)).eval z).im = 0} θ h) =
    ∫⁻ h : ℝ, (p.natDegree : ℝ≥0∞) -
      curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h := by
  have hset : {z : ℂ | ((p.comp (X + C c)).eval z).im = 0} =
      (fun z : ℂ => z + c) ⁻¹' {z : ℂ | (p.eval z).im = 0} := by
    ext z
    simp
  simp only [natDegree_comp_translate, hset, curveIntersectionCount_preimage_translate]
  exact lintegral_add_right_eq_self (μ := volume)
    (fun h : ℝ => (p.natDegree : ℝ≥0∞) -
      curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h) (normalProjection θ c)
theorem lineDeficit_crofton (p : ℂ[X]) (hp : p.Monic) (hn : 0  <  p.natDegree) :
    ENNReal.ofReal (2 * lineDeficit p) =
      ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
        (p.natDegree : ℝ≥0∞) -
          curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h := by
  obtain ⟨hm, hdeg, hc, _⟩ := centeredPolynomial_spec p hp hn
  have hh := centered_lineDeficit_crofton (centeredPolynomial p) hm (by simpa [hdeg] using hn) hc
  simpa only [centeredPolynomial, lineDeficit_comp_translate, missing_intersections_comp_translate] using hh
end EHP
end
end
-- ===== EHP.AngularInvariance =====
section
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem periodic_setLIntegral (f : ℝ → ℝ≥0∞) (T : ℝ) (hT : 0  <  T)
    (hf : Function.Periodic f T) (a b : ℝ) :
    (∫⁻ x in Set.Icc a (a + T), f x) = ∫⁻ x in Set.Icc b (b + T), f x := by
  have : VAddInvariantMeasure (AddSubgroup.zmultiples T) ℝ volume :=
    ⟨fun c s _ => measure_preimage_add _ _ _⟩
  have H := IsAddFundamentalDomain.setLIntegral_eq
    (isAddFundamentalDomain_Ioc hT a) (isAddFundamentalDomain_Ioc hT b)
    f hf.map_vadd_zmultiples
  simpa only [Measure.restrict_congr_set Ioc_ae_eq_Icc] using H
theorem periodic_lintegral_comp_add (f : ℝ → ℝ≥0∞) (T : ℝ) (hT : 0  <  T)
    (hf : Function.Periodic f T) (a : ℝ) :
    (∫⁻ x in Set.Icc (0 : ℝ) T, f (x + a)) = ∫⁻ x in Set.Icc (0 : ℝ) T, f x := by
  have hm (x : ℝ) : x + a ∈ Set.Icc a (a + T) ↔ x ∈ Set.Icc (0 : ℝ) T := by
    simp only [Set.mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  calc
    (∫⁻ x in Set.Icc (0 : ℝ) T, f (x + a)) =
        ∫⁻ x : ℝ, (Set.Icc a (a + T)).indicator f (x + a) := by
      rw [← lintegral_indicator measurableSet_Icc]
      apply lintegral_congr
      intro x
      simp only [Set.indicator_apply, hm]
    _ = ∫⁻ x : ℝ, (Set.Icc a (a + T)).indicator f x :=
      lintegral_add_right_eq_self (μ := volume) _ a
    _ = ∫⁻ x in Set.Icc a (a + T), f x := lintegral_indicator measurableSet_Icc _
    _ = ∫⁻ x in Set.Icc (0 : ℝ) T, f x := by
      simpa only [zero_add] using periodic_setLIntegral f T hT hf a 0
theorem normalProjection_add_pi (θ : ℝ) (z : ℂ) :
    normalProjection (θ + Real.pi) z = -normalProjection θ z := by
  unfold normalProjection
  have he : -((θ + Real.pi : ℝ) : ℂ) * Complex.I =
      -(θ : ℂ) * Complex.I + -((Real.pi : ℂ) * Complex.I) := by push_cast; ring
  rw [he, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
  simp
theorem curveIntersectionCount_add_pi (S : Set ℂ) (θ h : ℝ) :
    curveIntersectionCount S (θ + Real.pi) h = curveIntersectionCount S θ (-h) := by
  unfold curveIntersectionCount
  congr 2
  ext z
  simp only [Set.mem_ofPred_eq, normalProjection_add_pi, neg_eq_iff_eq_neg]
theorem missing_intersections_periodic (S : Set ℂ) (n : ℕ) :
    Function.Periodic (fun θ : ℝ => ∫⁻ h : ℝ,
      (n : ℝ≥0∞) - curveIntersectionCount S θ h) Real.pi := by
  intro θ
  simp only [curveIntersectionCount_add_pi]
  exact lintegral_neg_eq_self (μ := volume)
    (fun h : ℝ => (n : ℝ≥0∞) - curveIntersectionCount S θ h)
theorem normalProjection_rotation (θ α : ℝ) (z : ℂ) :
    normalProjection (θ + α) (Complex.exp ((α : ℂ) * Complex.I) * z) =
      normalProjection θ z := by
  unfold normalProjection
  rw [← mul_assoc, ← Complex.exp_add]
  have he : -((θ + α : ℝ) : ℂ) * Complex.I + (α : ℂ) * Complex.I =
      -(θ : ℂ) * Complex.I := by push_cast; ring
  rw [he]
theorem curveIntersectionCount_preimage_rotation (S : Set ℂ) (α θ h : ℝ) :
    curveIntersectionCount ((fun z : ℂ => Complex.exp ((α : ℂ) * Complex.I) * z) ⁻¹' S) θ h =
      curveIntersectionCount S (θ + α) h := by
  let v := Complex.exp ((α : ℂ) * Complex.I)
  have hv : v ≠ 0 := Complex.exp_ne_zero _
  have heq : {z : ℂ | z ∈ S ∧ normalProjection (θ + α) z = h} =
      (fun z : ℂ => v * z) '' {z : ℂ | v * z ∈ S ∧ normalProjection θ z = h} := by
    ext z
    constructor
    · rintro ⟨hz, hh⟩
      refine ⟨v⁻¹ * z, ⟨by simpa [← mul_assoc, hv] using hz, ?_⟩,
        by simp [hv]⟩
      have he : normalProjection (θ + α) (v * (v⁻¹ * z)) =
          normalProjection θ (v⁻¹ * z) := normalProjection_rotation θ α (v⁻¹ * z)
      simpa only [← mul_assoc, mul_inv_cancel₀ hv, one_mul, hh] using he.symm
    · rintro ⟨w, ⟨hw, hh⟩, rfl⟩
      exact ⟨hw, by rw [normalProjection_rotation, hh]⟩
  unfold curveIntersectionCount
  change (({z : ℂ | v * z ∈ S ∧ normalProjection θ z = h}).encard : ℝ≥0∞) = _
  rw [heq, (mul_right_injective₀ hv).encard_image]
/-- The average number of missing intersections is invariant under source
rotation. No integrability hypothesis is needed for this nonnegative identity. -/
theorem missing_intersections_rotation (S : Set ℂ) (n : ℕ) (α : ℝ) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, (n : ℝ≥0∞) -
      curveIntersectionCount ((fun z : ℂ => Complex.exp ((α : ℂ) * Complex.I) * z) ⁻¹' S) θ h) =
    ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      (n : ℝ≥0∞) - curveIntersectionCount S θ h := by
  simp only [curveIntersectionCount_preimage_rotation]
  exact periodic_lintegral_comp_add _ Real.pi Real.pi_pos (missing_intersections_periodic S n) α
end EHP
end
end
-- ===== EHP.AffineCrofton =====
section
noncomputable section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
def affineRealInverse (p : ℂ[X]) (w₀ u : ℂ) : Set ℂ :=
  p.eval ⁻¹' (Set.range (fun t : ℝ => w₀ + u * (t : ℂ)))
def affineLineDeficit (p : ℂ[X]) (w₀ u : ℂ) : ℝ :=
  limUnder atTop (fun R : ℝ => 2 * p.natDegree * R -
    (μH[1] (affineLineTruncation p w₀ u R)).toReal)
theorem tendsto_affineLineDeficit (p : ℂ[X]) (hp : p.Monic) (hn : 0  <  p.natDegree)
    (w₀ u : ℂ) (hu : ‖u‖ = 1) :
    Tendsto (fun R : ℝ => 2 * p.natDegree * R -
      (μH[1] (affineLineTruncation p w₀ u R)).toReal) atTop
        (𝓝 (affineLineDeficit p w₀ u)) :=
  tendsto_nhds_limUnder (exists_affine_line_deficit_limit p hp hn w₀ u hu)
theorem affineLineDeficit_nonneg (p : ℂ[X]) (hp : p.Monic) (hn : 0  <  p.natDegree)
    (w₀ u : ℂ) (hu : ‖u‖ = 1) : 0 ≤ affineLineDeficit p w₀ u := by
  obtain ⟨D, hD, hlim⟩ := exists_nonnegative_affine_line_deficit p hp hn w₀ u hu
  rwa [tendsto_nhds_unique (tendsto_affineLineDeficit p hp hn w₀ u hu) hlim]
theorem affine_real_membership (w w₀ u : ℂ) (hu : u ≠ 0) :
    w ∈ Set.range (fun t : ℝ => w₀ + u * (t : ℂ)) ↔ (u⁻¹ * (w - w₀)).im = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    simp [hu]
  · intro h
    let a := u⁻¹ * (w - w₀)
    have ha : (a.re : ℂ) = a := by
      apply Complex.ext
      · rfl
      · simp [a, h]
    refine ⟨a.re, ?_⟩
    change w₀ + u * (a.re : ℂ) = w
    rw [ha]
    dsimp [a]
    rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul]
    ring
theorem affine_line_normalization_data (p : ℂ[X]) (hp : p.Monic) (hn : 0  <  p.natDegree)
    (w₀ u : ℂ) (hu : ‖u‖ = 1) :
    ∃ (q : ℂ[X]) (α : ℝ), q.Monic ∧ q.natDegree = p.natDegree ∧
      {z : ℂ | (q.eval z).im = 0} =
        (fun z : ℂ => Complex.exp ((α : ℂ) * Complex.I) * z) ⁻¹' affineRealInverse p w₀ u ∧
      lineDeficit q = affineLineDeficit p w₀ u := by
  have hu0 : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; norm_num)
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq u hn
  have hvnorm : ‖v‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg v) hn.ne').mp (by rw [← norm_pow, hv, hu])
  have hv0 : v ≠ 0 := norm_pos_iff.mp (by rw [hvnorm]; norm_num)
  have hvexp : Complex.exp ((v.arg : ℂ) * Complex.I) = v := by
    simpa only [hvnorm, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I v
  let q : ℂ[X] := C u⁻¹ * ((p - C w₀).comp (C v * X))
  have hdeg : q.natDegree = p.natDegree := by
    simp [q, natDegree_C_mul (inv_ne_zero hu0), natDegree_comp,
      natDegree_C_mul_X v hv0, natDegree_sub_C]
  have hmon : q.Monic := by
    have hl : (p - C w₀).leadingCoeff = p.leadingCoeff :=
      leadingCoeff_sub_of_degree_lt (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hn))
    apply monic_C_mul_of_mul_leadingCoeff_eq_one
    rw [leadingCoeff_comp (by rw [natDegree_C_mul_X v hv0]; decide),
      hl, hp.leadingCoeff, leadingCoeff_C_mul_X,
      natDegree_sub_C, one_mul, hv, inv_mul_cancel₀ hu0]
  have hqeval (z : ℂ) : q.eval z = u⁻¹ * (p.eval (v * z) - w₀) := by simp [q, eval_comp]
  refine ⟨q, v.arg, hmon, hdeg, ?_, ?_⟩
  · ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, affineRealInverse, hvexp,
      affine_real_membership _ _ _ hu0, hqeval]
  · have heq (R : ℝ) : inverseLineTruncation q R =
        (fun z : ℂ => v * z) ⁻¹' affineLineTruncation p w₀ u R := by
      ext z
      change q.eval z ∈ Complex.ofReal '' Set.Icc (-(R ^ q.natDegree)) (R ^ q.natDegree) ↔ _
      rw [hdeg]
      change (∃ t ∈ Set.Icc (-(R ^ p.natDegree)) (R ^ p.natDegree), (t : ℂ) = q.eval z) ↔
        ∃ t ∈ Set.Icc (-(R ^ p.natDegree)) (R ^ p.natDegree), w₀ + u * (t : ℂ) = p.eval (v * z)
      constructor
      · rintro ⟨t, ht, he⟩
        refine ⟨t, ht, ?_⟩
        rw [he, hqeval, ← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
        ring
      · rintro ⟨t, ht, he⟩
        refine ⟨t, ht, ?_⟩
        rw [hqeval, ← he]
        simp [inv_mul_cancel₀ hu0, ← mul_assoc]
    have hi : Isometry (fun z : ℂ => v * z) := by
      apply isometry_iff_dist_eq.mpr
      intro z w
      simp only [dist_eq_norm, ← mul_sub, norm_mul, hvnorm, one_mul]
    have hs : Function.Surjective (fun z : ℂ => v * z) := mul_left_surjective₀ hv0
    have hlen (R : ℝ) : μH[1] (inverseLineTruncation q R) =
        μH[1] (affineLineTruncation p w₀ u R) := by
      rw [heq, hi.hausdorffMeasure_preimage (Or.inr hs)]
      simp [hs.range_eq]
    simp only [lineDeficit, affineLineDeficit, hdeg, hlen]
/-- Crofton's deficit identity for every affine target line, using the
actual target-truncated Hausdorff length and unoriented source lines. -/
theorem affineLineDeficit_crofton (p : ℂ[X]) (hp : p.Monic) (hn : 0  <  p.natDegree)
    (w₀ u : ℂ) (hu : ‖u‖ = 1) :
    ENNReal.ofReal (2 * affineLineDeficit p w₀ u) =
      ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
        (p.natDegree : ℝ≥0∞) - curveIntersectionCount (affineRealInverse p w₀ u) θ h := by
  obtain ⟨q, α, hq, hdeg, hset, hD⟩ := affine_line_normalization_data p hp hn w₀ u hu
  have H := lineDeficit_crofton q hq (by simpa [hdeg] using hn)
  simpa only [hD, hdeg, hset, missing_intersections_rotation] using H
end EHP
end
end

open EHP Polynomial Filter MeasureTheory Set
open scoped ENNReal
theorem solution : DerivativeRadius.OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro F hF hd hc w u hu hl
  have he := affineLineDeficit_crofton F hF (by omega) w u hu
  have hh : affineLineDeficit F w u ≤ 827/1000 := by
    simpa [affineLineDeficit,affineLineTruncation,hd] using hl
  have h : (2:ℝ≥0∞)⁻¹ * (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
        (F.natDegree:ℝ≥0∞)-curveIntersectionCount (affineRealInverse F w u) θ h) ≤ ENNReal.ofReal (827/1000:ℝ) := by
    rw [←he,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,←mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞)≠0) (by norm_num),one_mul]
    exact ENNReal.ofReal_le_ofReal hh
  simpa [affineRealInverse,curveIntersectionCount,normalProjection,hd] using h

end CroftonDeficit

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bd0e247d53f7dc9f5b3c7e3d87b170bc55760773/proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H4.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean
-- Credit: bigdegenenergy
-- Source PR: https://github.com/lefttosolve2/open-math-agents/pull/388630
namespace RolleComparison

-- ===== EHP.RealSlices =====


section

noncomputable section

open Polynomial
open MeasureTheory

namespace EHP

/-- Taking imaginary parts coefficient by coefficient is real linear,
not a ring homomorphism. -/
def imaginaryPart (p : ℂ[X]) : ℝ[X] :=
  Polynomial.ofFinsupp ⟨p.toFinsupp.coeff.mapRange Complex.im (by simp)⟩

@[simp] theorem imaginaryPart_coeff (p : ℂ[X]) (j : ℕ) :
    (imaginaryPart p).coeff j = (p.coeff j).im := rfl

theorem imaginaryPart_natDegree_le (p : ℂ[X]) :
    (imaginaryPart p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp [coeff_eq_zero_of_natDegree_lt hj]

theorem imaginaryPart_eval (p : ℂ[X]) (x : ℝ) :
    (imaginaryPart p).eval x = (p.eval (x : ℂ)).im := by
  rw [eval_eq_sum_range' ((imaginaryPart_natDegree_le p).trans_lt (Nat.lt_succ_self _)),
    eval_eq_sum_range]
  simp only [imaginaryPart_coeff, Complex.im_sum, ← Complex.ofReal_pow,
    Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]

/-- Restriction to the source line `u * (ℝ + i h)`. Taking its
imaginary part detects the inverse image of the target real axis. -/
def realSlice (p : ℂ[X]) (u : ℂ) (h : ℝ) : ℝ[X] :=
  imaginaryPart (p.comp (C u * X + C (u * (h : ℂ) * Complex.I)))

theorem realSlice_eval (p : ℂ[X]) (u : ℂ) (h x : ℝ) :
    (realSlice p u h).eval x = (p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))).im := by
  rw [realSlice, imaginaryPart_eval, eval_comp]
  congr 2
  simp only [eval_add, eval_mul, eval_C, eval_X]
  ring

theorem realSlice_natDegree_le (p : ℂ[X]) (u : ℂ) (h : ℝ) :
    (realSlice p u h).natDegree ≤ p.natDegree := by
  refine (imaginaryPart_natDegree_le _).trans (natDegree_comp_le.trans ?_)
  have hl : (C u * X + C (u * (h : ℂ) * Complex.I)).natDegree ≤ 1 :=
    natDegree_linear_le
  simpa using Nat.mul_le_mul_left p.natDegree hl

theorem realSlice_top_coeff (p : ℂ[X]) (hp : p.Monic) {u : ℂ}
    (hu : u ≠ 0) (h : ℝ) :
    (realSlice p u h).coeff p.natDegree = (u ^ p.natDegree).im := by
  rw [realSlice, imaginaryPart_coeff]
  have hl := natDegree_linear (b := u * (h : ℂ) * Complex.I) hu
  have hc := p.coeff_comp_degree_mul_degree (q := C u * X + C (u * (h : ℂ) * Complex.I))
    (by rw [hl]; decide)
  rw [hl, mul_one, hp.leadingCoeff, leadingCoeff_linear hu, one_mul] at hc
  exact congrArg Complex.im hc

theorem realSlice_ne_zero (p : ℂ[X]) (hp : p.Monic) {u : ℂ}
    (hu : u ≠ 0) (h : ℝ) (hd : (u ^ p.natDegree).im ≠ 0) :
    realSlice p u h ≠ 0 := by
  intro hz
  have := realSlice_top_coeff p hp hu h
  simp [hz] at this
  exact hd this.symm

/-- Distinct intersection parameters, with tangencies counted only once. -/
def sliceIntersectionParameters (p : ℂ[X]) (u : ℂ) (h : ℝ) : Set ℝ :=
  {x | (p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}

theorem sliceIntersectionParameters_eq_roots (p : ℂ[X]) (u : ℂ) (h : ℝ)
    (hs : realSlice p u h ≠ 0) :
    sliceIntersectionParameters p u h = ((realSlice p u h).roots.toFinset : Set ℝ) := by
  ext x
  simp [sliceIntersectionParameters, Multiset.mem_toFinset, Polynomial.mem_roots hs,
    Polynomial.IsRoot, realSlice_eval]

theorem sliceIntersection_count_le (p : ℂ[X]) (u : ℂ) (h : ℝ) :
    (realSlice p u h).roots.toFinset.card ≤ p.natDegree := by
  exact (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (realSlice_natDegree_le p u h))

/-- This statement counts the actual zero set, and therefore explicitly
excludes the identically zero slice. -/
theorem sliceIntersectionParameters_finite_and_ncard (p : ℂ[X]) (u : ℂ) (h : ℝ)
    (hs : realSlice p u h ≠ 0) :
    (sliceIntersectionParameters p u h).Finite ∧
      (sliceIntersectionParameters p u h).ncard ≤ p.natDegree := by
  rw [sliceIntersectionParameters_eq_roots p u h hs]
  exact ⟨Finset.finite_toSet _, by
    rw [Set.ncard_coe_finset]
    exact sliceIntersection_count_le p u h⟩

theorem realSlice_ncard_le_of_direction (p : ℂ[X]) (hp : p.Monic) {u : ℂ}
    (hu : u ≠ 0) (hd : (u ^ p.natDegree).im ≠ 0) (h : ℝ) :
    (sliceIntersectionParameters p u h).Finite ∧
      (sliceIntersectionParameters p u h).ncard ≤ p.natDegree :=
  sliceIntersectionParameters_finite_and_ncard p u h (realSlice_ne_zero p hp hu h hd)

theorem countable_zero_slice_directions (n : ℕ) (hn : 0  <  n) :
    {θ : ℝ | Real.sin ((n : ℝ) * θ) = 0}.Countable := by
  have hnz : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  apply (Set.countable_range (fun k : ℤ => (k : ℝ) * Real.pi / (n : ℝ))).mono
  intro θ hθ
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hθ
  exact ⟨k, (div_eq_iff hnz).mpr (by simpa [mul_comm] using hk)⟩

/-- The exceptional directions are countable. Outside them every offset has
a nonzero slice and at most `natDegree p` distinct intersection parameters. -/
theorem ae_realSlice_intersection_bound (p : ℂ[X]) (hp : p.Monic)
    (hn : 0  <  p.natDegree) :
    ∀ᵐ θ : ℝ ∂(volume : Measure ℝ), ∀ h : ℝ,
      (sliceIntersectionParameters p (Complex.exp ((θ : ℂ) * Complex.I)) h).Finite ∧
      (sliceIntersectionParameters p (Complex.exp ((θ : ℂ) * Complex.I)) h).ncard ≤ 
        p.natDegree := by
  have hae : ∀ᵐ θ : ℝ ∂(volume : Measure ℝ), Real.sin ((p.natDegree : ℝ) * θ) ≠ 0 := by
    rw [ae_iff]
    simpa using (countable_zero_slice_directions p.natDegree hn).measure_zero volume
  filter_upwards [hae] with θ hθ
  have he : (Complex.exp ((θ : ℂ) * Complex.I) ^ p.natDegree).im =
      Real.sin ((p.natDegree : ℝ) * θ) := by
    rw [← Complex.exp_nat_mul]
    simpa [Complex.ofReal_mul, mul_assoc] using
      Complex.exp_ofReal_mul_I_im ((p.natDegree : ℝ) * θ)
  exact fun h => realSlice_ncard_le_of_direction p hp (Complex.exp_ne_zero _)
    (by rwa [he]) h

end EHP
end
end


namespace EHP
noncomputable section
open Polynomial MeasureTheory Filter Set Complex Finset
open scoped Topology ENNReal NNReal
def normalProjection (θ : ℝ) (z : ℂ) : ℝ := (Complex.exp (-(θ:ℂ)*Complex.I)*z).im
def curveIntersectionCount (S : Set ℂ) (θ h : ℝ) : ℝ≥0∞ :=
  ({z : ℂ | z ∈ S ∧ normalProjection θ z = h}.encard : ℝ≥0∞)
def affineRealInverse (p : ℂ[X]) (w₀ u : ℂ) : Set ℂ :=
  p.eval ⁻¹' (Set.range (fun t : ℝ => w₀ + u*(t:ℂ)))
theorem normalProjection_rotated_line (θ h x : ℝ) :
    normalProjection θ
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) = h := by
  unfold normalProjection
  rw [← mul_assoc, ← Complex.exp_add]
  simp

theorem exists_rotated_line_parameter (θ h : ℝ) (z : ℂ)
    (hz : normalProjection θ z = h) :
    ∃ x : ℝ, Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I) = z := by
  let w := Complex.exp (-(θ : ℂ) * Complex.I) * z
  have him : w.im = h := hz
  refine ⟨w.re, ?_⟩
  rw [← him, Complex.re_add_im]
  dsimp [w]
  rw [← mul_assoc, ← Complex.exp_add]
  simp

/-- The geometric intersection set is exactly the injective image of
the real zeros of the corresponding real slice. -/
theorem polynomial_intersection_count_eq (p : ℂ[X]) (θ h : ℝ) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h =
      ((sliceIntersectionParameters p (Complex.exp ((θ : ℂ) * Complex.I)) h).encard :
        ℝ≥0∞) := by
  let g : ℝ → ℂ := fun x => Complex.exp ((θ : ℂ) * Complex.I) *
    ((x : ℂ) + (h : ℂ) * Complex.I)
  have hinj : Function.Injective g := by
    intro x y hxy
    exact Complex.ofReal_injective (add_right_cancel
      (mul_left_cancel₀ (Complex.exp_ne_zero _) hxy))
  have heq : {z : ℂ | (p.eval z).im = 0 ∧ normalProjection θ z = h} =
      g '' sliceIntersectionParameters p (Complex.exp ((θ : ℂ) * Complex.I)) h := by
    ext z
    constructor
    · rintro ⟨hpz, hproj⟩
      obtain ⟨x, hx⟩ := exists_rotated_line_parameter θ h z hproj
      exact ⟨x, by simpa only [sliceIntersectionParameters, Set.mem_ofPred_eq, hx] using hpz, hx⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, normalProjection_rotated_line θ h x⟩
  unfold curveIntersectionCount
  change (({z : ℂ | (p.eval z).im = 0 ∧ normalProjection θ z = h}).encard : ℝ≥0∞) = _
  rw [heq, hinj.encard_image]

theorem affine_real_membership (w w₀ u : ℂ) (hu : u ≠ 0) :
    w ∈ Set.range (fun t : ℝ => w₀ + u * (t : ℂ)) ↔ (u⁻¹ * (w - w₀)).im = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    simp [hu]
  · intro h
    let a := u⁻¹ * (w - w₀)
    have ha : (a.re : ℂ) = a := by
      apply Complex.ext
      · rfl
      · simp [a, h]
    refine ⟨a.re, ?_⟩
    change w₀ + u * (a.re : ℂ) = w
    rw [ha]
    dsimp [a]
    rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul]
    ring

def affineLinePolynomial (p : ℂ[X]) (w₀ u : ℂ) : ℂ[X] := C u⁻¹ * (p - C w₀)

theorem affineLinePolynomial_natDegree (p : ℂ[X]) (w₀ u : ℂ) (hu : u ≠ 0) :
    (affineLinePolynomial p w₀ u).natDegree = p.natDegree := by
  simp [affineLinePolynomial, natDegree_C_mul (inv_ne_zero hu), natDegree_sub_C]

theorem affineLinePolynomial_real_inverse (p : ℂ[X]) (w₀ u : ℂ) (hu : u ≠ 0) :
    {z : ℂ | ((affineLinePolynomial p w₀ u).eval z).im = 0} = affineRealInverse p w₀ u := by
  ext z
  simp only [affineLinePolynomial, eval_mul, eval_C, eval_sub, Set.mem_ofPred_eq,
    affineRealInverse, Set.mem_preimage, affine_real_membership _ _ _ hu]

def targetAngleCount (f : ℝ → ℂ) (φ : ℝ) : ℝ≥0∞ :=
  ({x : ℝ | (Complex.exp (-(φ : ℂ) * Complex.I) * f x).im = 0}.encard : ℝ≥0∞)

def polynomialAngularCount (P : ℂ[X]) (φ θ h : ℝ) : ℝ≥0∞ :=
  targetAngleCount (fun x : ℝ => P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
    ((x : ℂ) + (h : ℂ) * Complex.I))) φ

theorem polynomialAngularCount_eq_intersections (P : ℂ[X]) (φ θ h : ℝ) :
    polynomialAngularCount P φ θ h =
      curveIntersectionCount (affineRealInverse P 0
        (Complex.exp ((φ : ℂ) * Complex.I))) θ h := by
  have he : affineRealInverse P 0 (Complex.exp ((φ : ℂ) * Complex.I)) =
      {z : ℂ | ((C (Complex.exp (-(φ : ℂ) * Complex.I)) * P).eval z).im = 0} := by
    ext z
    simp only [affineRealInverse, Set.mem_preimage, Set.mem_ofPred_eq,
      affine_real_membership _ _ _ (Complex.exp_ne_zero _), sub_zero,
      eval_mul, eval_C]
    rw [← Complex.exp_neg]
    congr 3
    ring
  rw [he, polynomial_intersection_count_eq]
  unfold polynomialAngularCount targetAngleCount sliceIntersectionParameters
  simp only [eval_mul, eval_C]


end
end EHP
-- ===== EHP.SliceRolle =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

/-- Iterated Rolle's theorem counts distinct real roots, so it remains
valid in the presence of tangencies and repeated critical points. -/
theorem real_root_count_le_iterated_derivative (S : ℝ[X]) (k : ℕ) :
    S.roots.toFinset.card ≤ (derivative^[k] S).roots.toFinset.card + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := (derivative^[k] S).card_roots_toFinset_le_derivative
    rw [Function.iterate_succ_apply']
    omega

/-- Two distinct real zeros of a cubic force a nonnegative discriminant.
The statement also allows a vanishing cubic coefficient. -/
theorem cubic_discr_nonneg_of_two_roots (P : Cubic ℝ) (x y : ℝ) (hxy : x ≠ y)
    (hx : P.toPoly.eval x = 0) (hy : P.toPoly.eval y = 0) : 0 ≤ P.discr := by
  have hx' : P.a * x ^ 3 + P.b * x ^ 2 + P.c * x + P.d = 0 := by
    simpa only [Cubic.toPoly, eval_add, eval_mul, eval_pow, eval_C, eval_X] using hx
  have hy' : P.a * y ^ 3 + P.b * y ^ 2 + P.c * y + P.d = 0 := by
    simpa only [Cubic.toPoly, eval_add, eval_mul, eval_pow, eval_C, eval_X] using hy
  have hmul : (x - y) * (P.a * (x ^ 2 + x * y + y ^ 2) + P.b * (x + y) + P.c) = 0 := by
    nlinarith [hx', hy']
  have hc : P.c = -P.a * (x ^ 2 + x * y + y ^ 2) - P.b * (x + y) := by
    have hh := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hxy)
    linarith
  have hd : P.d = P.a * x * y * (x + y) + P.b * x * y := by
    rw [hc] at hx'
    nlinarith [hx']
  have hdis : P.discr = ((x - y) * (P.a * (2 * x + y) + P.b) *
      (P.a * (x + 2 * y) + P.b)) ^ 2 := by
    dsimp only [Cubic.discr]
    rw [hc, hd]
    ring
  rw [hdis]
  exact sq_nonneg _

theorem cubic_real_root_count_le_one_of_discr_neg (P : Cubic ℝ) (hd : P.discr  <  0) :
    P.toPoly.roots.toFinset.card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x hx y hy
  by_contra hxy
  have hh := cubic_discr_nonneg_of_two_roots P x y hxy
    (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx))
    (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hy))
  linarith

theorem real_root_count_le_of_cubic_derivative (S : ℝ[X]) (k : ℕ) (P : Cubic ℝ)
    (hderiv : derivative^[k] S = P.toPoly) (hd : P.discr  <  0) :
    S.roots.toFinset.card ≤ k + 1 := by
  have hR := real_root_count_le_iterated_derivative S k
  rw [hderiv] at hR
  have hC := cubic_real_root_count_le_one_of_discr_neg P hd
  omega

theorem polynomial_intersection_count_eq_root_card (p : ℂ[X]) (θ h : ℝ)
    (hs : realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h ≠ 0) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h =
      ((realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h).roots.toFinset.card : ℝ≥0∞) := by
  rw [polynomial_intersection_count_eq, sliceIntersectionParameters_eq_roots _ _ _ hs]
  simp

/-- The cubic test forces two missing geometric intersections when
the number of differentiations is `natDegree p - 3`. -/
theorem intersection_count_le_of_cubic_derivative (p : ℂ[X]) (θ h : ℝ) (k : ℕ)
    (P : Cubic ℝ) (hs : realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h ≠ 0)
    (hderiv : derivative^[k] (realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h) = P.toPoly)
    (hd : P.discr  <  0) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h ≤ (k + 1 : ℕ) := by
  rw [polynomial_intersection_count_eq_root_card p θ h hs]
  exact_mod_cast real_root_count_le_of_cubic_derivative _ k P hderiv hd

end EHP
end
end

-- ===== EHP.SliceCubic =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

theorem imaginaryPart_derivative (p : ℂ[X]) :
    (imaginaryPart p).derivative = imaginaryPart p.derivative := by
  ext j
  simp [coeff_derivative, Complex.mul_im]

theorem imaginaryPart_iterated_derivative (p : ℂ[X]) (k : ℕ) :
    derivative^[k] (imaginaryPart p) = imaginaryPart (derivative^[k] p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, imaginaryPart_derivative]

theorem iterated_derivative_comp_linear (p : ℂ[X]) (u v : ℂ) (k : ℕ) :
    derivative^[k] (p.comp (C u * X + C v)) =
      C (u ^ k) * (derivative^[k] p).comp (C u * X + C v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, derivative_comp,
      derivative_add, derivative_mul, derivative_C, zero_mul, derivative_X, mul_one,
      zero_add, add_zero, pow_succ, C_mul]
    ring

theorem realSlice_iterated_derivative (p : ℂ[X]) (u : ℂ) (h : ℝ) (k : ℕ) :
    derivative^[k] (realSlice p u h) =
      imaginaryPart (C (u ^ k) * (derivative^[k] p).comp
        (C u * X + C (u * (h : ℂ) * Complex.I))) := by
  rw [realSlice, imaginaryPart_iterated_derivative, iterated_derivative_comp_linear]

/-- The actual cubic left by differentiating a real slice `n-3` times.
No numerical surrogate for its coefficients is used. -/
def sliceCubic (p : ℂ[X]) (u : ℂ) (h : ℝ) : Cubic ℝ :=
  let S := derivative^[p.natDegree - 3] (realSlice p u h)
  ⟨S.coeff 3, S.coeff 2, S.coeff 1, S.coeff 0⟩

theorem sliceCubic_toPoly (p : ℂ[X]) (u : ℂ) (h : ℝ) (hn : 3 ≤ p.natDegree) :
    (sliceCubic p u h).toPoly = derivative^[p.natDegree - 3] (realSlice p u h) := by
  have hdeg : (derivative^[p.natDegree - 3] (realSlice p u h)).natDegree ≤ 3 := by
    have hi := natDegree_iterate_derivative (realSlice p u h) (p.natDegree - 3)
    have hs := realSlice_natDegree_le p u h
    omega
  ext j
  by_cases hj : j ≤ 3
  · interval_cases j <;> simp [sliceCubic]
  · rw [Cubic.coeff_eq_zero (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

theorem sliceCubic_discr_neg_intersection_bound (p : ℂ[X]) (θ h : ℝ)
    (hn : 3 ≤ p.natDegree)
    (hs : realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h ≠ 0)
    (hd : (sliceCubic p (Complex.exp ((θ : ℂ) * Complex.I)) h).discr  <  0) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h ≤ (p.natDegree - 2 : ℕ) := by
  have hh := intersection_count_le_of_cubic_derivative p θ h (p.natDegree - 3)
    (sliceCubic p (Complex.exp ((θ : ℂ) * Complex.I)) h) hs
    (sliceCubic_toPoly p _ h hn).symm hd
  have heq : p.natDegree - 3 + 1 = p.natDegree - 2 := by omega
  simpa only [heq] using hh

/-- The manuscript's expanded discriminant identity is an exact real
polynomial identity, including degenerate coefficient configurations. -/
theorem cubic_slice_discriminant_identity (X₀ Y j₀ j₁ c h : ℝ)
    (hunit : X₀ ^ 2 + Y ^ 2 = 1) :
    (Cubic.mk Y (3 * h * X₀) (j₁ - 3 * h ^ 2 * Y)
      (c + h * j₀ - h ^ 3 * X₀)).discr =
    -27 * ((h * (Y * j₀ - X₀ * j₁) + Y * c) ^ 2 +
      (4 / 27 : ℝ) * Y * j₁ ^ 3 + h ^ 2 *
        (4 * h * X₀ * c - (4 / 3 : ℝ) * j₁ ^ 2 +
          4 * h ^ 2 * (X₀ * j₀ + Y * j₁ - h ^ 2))) := by
  dsimp only [Cubic.discr]
  linear_combination 108 * h ^ 6 * (X₀ ^ 2 + Y ^ 2 + 1) * hunit -
    108 * h ^ 4 * (X₀ * j₀ + Y * j₁) * hunit -
    108 * h ^ 3 * X₀ * c * hunit + 36 * h ^ 2 * j₁ ^ 2 * hunit

end EHP
end
end

-- ===== EHP.GeneralSlices =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

theorem realSlice_top_coeff_general (p : ℂ[X]) {u : ℂ} (hu : u ≠ 0) (h : ℝ) :
    (realSlice p u h).coeff p.natDegree = (p.leadingCoeff * u ^ p.natDegree).im := by
  rw [realSlice, imaginaryPart_coeff]
  have hl := natDegree_linear (b := u * (h : ℂ) * Complex.I) hu
  have hc := p.coeff_comp_degree_mul_degree (q := C u * X + C (u * (h : ℂ) * Complex.I))
    (by rw [hl]; decide)
  rw [hl, mul_one, leadingCoeff_linear hu] at hc
  exact congrArg Complex.im hc

theorem countable_sine_zero_directions (n : ℕ) (hn : 0  <  n) (α : ℝ) :
    {θ : ℝ | Real.sin ((n : ℝ) * θ + α) = 0}.Countable := by
  have hnz : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  apply (Set.countable_range (fun k : ℤ => ((k : ℝ) * Real.pi - α) / (n : ℝ))).mono
  intro θ hθ
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hθ
  refine ⟨k, (div_eq_iff hnz).mpr ?_⟩
  linarith

theorem ae_realSlice_ne_zero_general (p : ℂ[X]) (hn : 0  <  p.natDegree) :
    ∀ᵐ θ : ℝ, ∀ h : ℝ, realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h ≠ 0 := by
  have hp : p ≠ 0 := ne_zero_of_natDegree_gt hn
  have hlead : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hae : ∀ᵐ θ : ℝ, Real.sin ((p.natDegree : ℝ) * θ + p.leadingCoeff.arg) ≠ 0 := by
    rw [ae_iff]
    simpa using (countable_sine_zero_directions p.natDegree hn p.leadingCoeff.arg).measure_zero volume
  filter_upwards [hae] with θ hθ
  have he : (p.leadingCoeff * Complex.exp ((θ : ℂ) * Complex.I) ^ p.natDegree).im =
      ‖p.leadingCoeff‖ * Real.sin ((p.natDegree : ℝ) * θ + p.leadingCoeff.arg) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I p.leadingCoeff]
    rw [mul_assoc, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have hexp : (p.leadingCoeff.arg : ℂ) * Complex.I +
        (p.natDegree : ℂ) * ((θ : ℂ) * Complex.I) =
        (((p.natDegree : ℝ) * θ + p.leadingCoeff.arg : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp]
    rw [Complex.mul_im]
    simp only [Complex.ofReal_im, zero_mul, Complex.ofReal_re, add_zero,
      Complex.exp_ofReal_mul_I_im]
  intro h hz
  have H := realSlice_top_coeff_general p (Complex.exp_ne_zero ((θ : ℂ) * Complex.I)) h
  rw [he, hz, coeff_zero] at H
  exact (mul_ne_zero (norm_ne_zero_iff.mpr hlead) hθ) H.symm

theorem ae_polynomial_intersection_bound_general (p : ℂ[X]) (hn : 0  <  p.natDegree) :
    ∀ᵐ θ : ℝ, ∀ h : ℝ,
      curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h ≤ p.natDegree := by
  filter_upwards [ae_realSlice_ne_zero_general p hn] with θ hθ
  intro h
  rw [polynomial_intersection_count_eq_root_card p θ h (hθ h)]
  exact_mod_cast sliceIntersection_count_le p (Complex.exp ((θ : ℂ) * Complex.I)) h

end EHP
end
end


namespace EHP
noncomputable section
open Polynomial MeasureTheory Filter Set Complex Finset
open scoped Topology ENNReal NNReal
theorem imaginaryPart_C_ofReal_mul (L : ℝ) (p : ℂ[X]) :
    imaginaryPart (C (L : ℂ) * p) = C L * imaginaryPart p := by
  ext j
  simp [coeff_C_mul, Complex.mul_im]

def sampledLineDeficit (G : ℂ[X]) (k : ℕ) (ψ : ℝ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ * ∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
    (G.natDegree : ℝ≥0∞)-polynomialAngularCount G (ψ-(k : ℝ)*θ) θ h

theorem angular_count_eq_slice_root_count (G : ℂ[X]) (φ θ h : ℝ)
    (hs : realSlice (affineLinePolynomial G 0 (Complex.exp ((φ : ℂ)*Complex.I)))
      (Complex.exp ((θ : ℂ)*Complex.I)) h ≠ 0) :
    polynomialAngularCount G φ θ h =
      ((realSlice (affineLinePolynomial G 0 (Complex.exp ((φ : ℂ)*Complex.I)))
        (Complex.exp ((θ : ℂ)*Complex.I)) h).roots.toFinset.card : ℝ≥0∞) := by
  rw [polynomialAngularCount_eq_intersections,
    ← affineLinePolynomial_real_inverse G 0 _ (Complex.exp_ne_zero _),
    polynomial_intersection_count_eq_root_card _ θ h hs]

theorem angular_count_eq_top_of_zero_slice (G : ℂ[X]) (φ θ h : ℝ)
    (hs : realSlice (affineLinePolynomial G 0 (Complex.exp ((φ : ℂ)*Complex.I)))
      (Complex.exp ((θ : ℂ)*Complex.I)) h = 0) :
    polynomialAngularCount G φ θ h = ⊤ := by
  rw [polynomialAngularCount_eq_intersections,
    ← affineLinePolynomial_real_inverse G 0 _ (Complex.exp_ne_zero _),
    polynomial_intersection_count_eq]
  have he : sliceIntersectionParameters
      (affineLinePolynomial G 0 (Complex.exp ((φ : ℂ)*Complex.I)))
      (Complex.exp ((θ : ℂ)*Complex.I)) h = univ := by
    ext x
    simp only [sliceIntersectionParameters, mem_setOf_eq, mem_univ, iff_true]
    rw [← realSlice_eval, hs, eval_zero]
  rw [he]
  simp

theorem realSlice_sampled_derivative (F G : ℂ[X]) (k : ℕ) (hk : 0  <  k)
    (L : ℝ) (hder : derivative^[k] F = C (L : ℂ)*G) (w₀ : ℂ) (ψ θ h : ℝ) :
    derivative^[k] (realSlice (affineLinePolynomial F w₀
      (Complex.exp ((ψ : ℂ)*Complex.I))) (Complex.exp ((θ : ℂ)*Complex.I)) h) =
      C L * realSlice (affineLinePolynomial G 0
        (Complex.exp (((ψ-(k : ℝ)*θ : ℝ) : ℂ)*Complex.I)))
          (Complex.exp ((θ : ℂ)*Complex.I)) h := by
  have he : Complex.exp ((θ : ℂ)*Complex.I)^k *
      (Complex.exp ((ψ : ℂ)*Complex.I))⁻¹ =
        (Complex.exp (((ψ-(k : ℝ)*θ : ℝ) : ℂ)*Complex.I))⁻¹ := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [realSlice_iterated_derivative]
  simp only [affineLinePolynomial, iterate_derivative_C_mul, iterate_derivative_sub,
    iterate_derivative_C hk, sub_zero, hder, mul_comp, C_comp]
  rw [show C (Complex.exp ((θ : ℂ)*Complex.I)^k) *
      (C (Complex.exp ((ψ : ℂ)*Complex.I))⁻¹ *
        (C (L : ℂ)*G.comp (C (Complex.exp ((θ : ℂ)*Complex.I))*X+
          C (Complex.exp ((θ : ℂ)*Complex.I)*(h : ℂ)*Complex.I)))) =
      C (L : ℂ)*(C ((Complex.exp (((ψ-(k : ℝ)*θ : ℝ) : ℂ)*Complex.I))⁻¹)*
        G.comp (C (Complex.exp ((θ : ℂ)*Complex.I))*X+
          C (Complex.exp ((θ : ℂ)*Complex.I)*(h : ℂ)*Complex.I))) by
      calc
        _ = C (L : ℂ)*((C (Complex.exp ((θ : ℂ)*Complex.I)^k)*
            C ((Complex.exp ((ψ : ℂ)*Complex.I))⁻¹))*
            G.comp (C (Complex.exp ((θ : ℂ)*Complex.I))*X+
              C (Complex.exp ((θ : ℂ)*Complex.I)*(h : ℂ)*Complex.I))) := by ring
        _ = _ := by rw [← C_mul, he]]
  rw [imaginaryPart_C_ofReal_mul]
  simp only [realSlice, mul_comp, C_comp, C_0, sub_zero]

theorem sampled_missing_intersections_le (F G : ℂ[X])
    (hF : F.Monic) (hn : 0  <  F.natDegree) (k : ℕ) (hk : 0  <  k)
    (L : ℝ) (hL : L ≠ 0) (hder : derivative^[k] F = C (L : ℂ)*G)
    (hdeg : G.natDegree+k = F.natDegree) (w₀ : ℂ) (ψ : ℝ) :
    ∀ᵐ θ : ℝ, ∀ h : ℝ,
      (G.natDegree : ℝ≥0∞)-polynomialAngularCount G (ψ-(k : ℝ)*θ) θ h ≤ 
        (F.natDegree : ℝ≥0∞)-curveIntersectionCount
          (affineRealInverse F w₀ (Complex.exp ((ψ : ℂ)*Complex.I))) θ h := by
  let A := affineLinePolynomial F w₀ (Complex.exp ((ψ : ℂ)*Complex.I))
  have hAdeg : A.natDegree = F.natDegree :=
    affineLinePolynomial_natDegree F _ _ (Complex.exp_ne_zero _)
  filter_upwards [ae_realSlice_ne_zero_general A (by simpa [hAdeg] using hn)] with θ hθ
  intro h
  let B := affineLinePolynomial G 0 (Complex.exp (((ψ-(k : ℝ)*θ : ℝ) : ℂ)*Complex.I))
  let u := Complex.exp ((θ : ℂ)*Complex.I)
  by_cases hB : realSlice B u h = 0
  · rw [angular_count_eq_top_of_zero_slice G _ θ h hB]
    simp
  · rw [angular_count_eq_slice_root_count G _ θ h hB,
      ← affineLinePolynomial_real_inverse F w₀ _ (Complex.exp_ne_zero _),
      polynomial_intersection_count_eq_root_card A θ h (hθ h)]
    have hS := sliceIntersection_count_le A u h
    rw [hAdeg] at hS
    have hT := sliceIntersection_count_le B u h
    have hBdeg : B.natDegree = G.natDegree := affineLinePolynomial_natDegree G _ _ (Complex.exp_ne_zero _)
    rw [hBdeg] at hT
    have hr := real_root_count_le_iterated_derivative (realSlice A u h) k
    rw [realSlice_sampled_derivative F G k hk L hder w₀ ψ θ h,
      roots_C_mul _ hL] at hr
    change (realSlice A u h).roots.toFinset.card ≤ 
      (realSlice B u h).roots.toFinset.card+k at hr
    change (G.natDegree : ℝ≥0∞)-((realSlice B u h).roots.toFinset.card : ℝ≥0∞) ≤ 
      (F.natDegree : ℝ≥0∞)-((realSlice A u h).roots.toFinset.card : ℝ≥0∞)
    rw [← ENNReal.natCast_sub, ← ENNReal.natCast_sub]
    exact_mod_cast (by omega : G.natDegree-(realSlice B u h).roots.toFinset.card ≤ 
      F.natDegree-(realSlice A u h).roots.toFinset.card)


end
end EHP

namespace EHP
noncomputable section
open Polynomial MeasureTheory Filter Set Complex Finset
open scoped Topology ENNReal NNReal
def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree-1)=0
def monicIteratedDerivative (F : ℂ[X]) (k : ℕ) : ℂ[X] :=
  C (F.natDegree.descFactorial k : ℂ)⁻¹ * derivative^[k] F

theorem iterated_derivative_top_coeff (F : ℂ[X]) (hF : F.Monic)
    (k : ℕ) (hk : k ≤ F.natDegree) :
    (derivative^[k] F).coeff (F.natDegree-k) = (F.natDegree.descFactorial k : ℂ) := by
  rw [coeff_iterate_derivative, Nat.sub_add_cancel hk, hF.coeff_natDegree,
    nsmul_eq_mul, mul_one]

theorem monicIteratedDerivative_natDegree (F : ℂ[X]) (hF : F.Monic)
    (k : ℕ) (hk : k ≤ F.natDegree) :
    (monicIteratedDerivative F k).natDegree = F.natDegree-k := by
  have hc : (F.natDegree.descFactorial k : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
  rw [monicIteratedDerivative, natDegree_C_mul (inv_ne_zero hc)]
  apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_iterate_derivative F k)
  rw [iterated_derivative_top_coeff F hF k hk]
  exact hc

theorem monicIteratedDerivative_monic (F : ℂ[X]) (hF : F.Monic)
    (k : ℕ) (hk : k ≤ F.natDegree) : (monicIteratedDerivative F k).Monic := by
  have hc : (F.natDegree.descFactorial k : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
  change (monicIteratedDerivative F k).leadingCoeff = 1
  rw [← coeff_natDegree, monicIteratedDerivative_natDegree F hF k hk,
    monicIteratedDerivative, coeff_C_mul, iterated_derivative_top_coeff F hF k hk,
    inv_mul_cancel₀ hc]

theorem monicIteratedDerivative_centered (F : ℂ[X]) (hF : F.Monic)
    (hcenter : IsCentered F) (k : ℕ) (hk : k  <  F.natDegree) :
    IsCentered (monicIteratedDerivative F k) := by
  change (monicIteratedDerivative F k).coeff ((monicIteratedDerivative F k).natDegree-1) = 0
  rw [monicIteratedDerivative_natDegree F hF k hk.le,
    monicIteratedDerivative, coeff_C_mul, coeff_iterate_derivative,
    show F.natDegree-k-1+k = F.natDegree-1 by omega]
  change F.coeff (F.natDegree-1) = 0 at hcenter
  rw [hcenter, smul_zero, mul_zero]

theorem monicIteratedDerivative_identity (F : ℂ[X]) (k : ℕ) (hk : k ≤ F.natDegree) :
    derivative^[k] F = C (F.natDegree.descFactorial k : ℂ)*monicIteratedDerivative F k := by
  have hc : (F.natDegree.descFactorial k : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
  rw [monicIteratedDerivative, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]

end
end EHP

open EHP Polynomial Filter MeasureTheory Set
open scoped ENNReal
theorem solution : DerivativeRadius.OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro F hF hd hc w u hu k hk hkn
  let G := monicIteratedDerivative F k
  have hkn' : k ≤ F.natDegree := by omega
  have hL : (F.natDegree.descFactorial k:ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hkn').ne'
  have hder : derivative^[k] F = C ((F.natDegree.descFactorial k:ℝ):ℂ)*G := by
    simpa only [Complex.ofReal_natCast,G] using monicIteratedDerivative_identity F k hkn'
  have hdG : G.natDegree = F.natDegree-k := monicIteratedDerivative_natDegree F hF k hkn'
  have hphase : Complex.exp ((u.arg:ℂ)*Complex.I) = u := by
    simpa only [hu,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I u
  have hh := sampled_missing_intersections_le F G hF (by omega) k (by omega)
    (F.natDegree.descFactorial k:ℝ) hL hder (by omega) w u.arg
  rw [hphase] at hh
  have hI : (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      (G.natDegree:ℝ≥0∞)-polynomialAngularCount G (u.arg-(k:ℝ)*θ) θ h) ≤ 
      ∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      (F.natDegree:ℝ≥0∞)-curveIntersectionCount (affineRealInverse F w u) θ h := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae hh] with θ hθ
    exact lintegral_mono hθ
  have h := mul_le_mul_of_nonneg_left hI (show 0 ≤ (2:ℝ≥0∞)⁻¹ from zero_le)
  rw [hdG,hd] at h
  simpa only [G,monicIteratedDerivative,polynomialAngularCount,targetAngleCount,affineRealInverse,
    curveIntersectionCount,normalProjection,neg_mul,Set.mem_preimage,Nat.cast_ofNat] using h

end RolleComparison

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bd0e247d53f7dc9f5b3c7e3d87b170bc55760773/reductions/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H4.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2.R1.lean
-- Credit: bigdegenenergy
-- Source PR: https://github.com/lefttosolve2/open-math-agents/pull/333958
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
open Polynomial MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section

def H1 : Prop :=
  let E := fun (m : ℕ) (ξ : Fin m → ℂ) => (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
    ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖));
  let D := fun (m : ℕ) (G : ℂ[X]) (k : ℕ) (ψ : ℝ) => (2:ℝ≥0∞)⁻¹ * (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      (m:ℝ≥0∞) -
        (({x : ℝ | (Complex.exp (-(((ψ-(k:ℝ)*θ:ℝ):ℂ)*Complex.I)) *
          G.eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im = 0}.encard : ℝ≥0∞)));
    ∀ (m k : ℕ) (a b : ℝ), 0 < a → 0 ≤ b →
      (∀ q : ℂ[X], q.Monic → q.natDegree=m → q.coeff (m-1)=0 →
        ∀ η : Fin m → ℂ, (List.ofFn η : Multiset ℂ)=q.roots → (∀ i, ‖η i‖ ≤ 1) →
        ∀ ψ : ℝ, ENNReal.ofReal a * E m η ≤ D m q k ψ + ENNReal.ofReal b) →
      ∀ G : ℂ[X], G.Monic → G.natDegree=m → G.coeff (m-1)=0 →
      ∀ ξ : Fin G.natDegree → ℂ, (List.ofFn ξ : Multiset ℂ)=G.roots →
      ∀ R : ℝ, 0 ≤ R → (∀ i, ‖ξ i‖ ≤ R) → ∀ ψ : ℝ,
        ENNReal.ofReal a * E G.natDegree ξ ≤ D m G k ψ + ENNReal.ofReal (R*b)

def H2 : Prop :=
  let E := fun (m : ℕ) (ξ : Fin m → ℂ) => (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
    ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖));
  let D := fun (m : ℕ) (G : ℂ[X]) (k : ℕ) (ψ : ℝ) => (2:ℝ≥0∞)⁻¹ * (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      (m:ℝ≥0∞) -
        (({x : ℝ | (Complex.exp (-(((ψ-(k:ℝ)*θ:ℝ):ℂ)*Complex.I)) *
          G.eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im = 0}.encard : ℝ≥0∞)));
    ∀ k : ℕ, 2 ≤ k → k ≤ 8 →
      let sample : Array ℚ := #[0, 0, 51867037741667/10000000000000, 197371478102009/100000000000000, 97929993639681/100000000000000, 11040613606417/20000000000000, 4172277416171/12500000000000, 10478634696773/50000000000000, 2669106557379/20000000000000];
      let gain : Array ℚ := #[0, 0, 138832971/125000000, 523596541/500000000, 1026171387/1000000000, 50832027/50000000, 505757547/500000000, 1008442061/1000000000, 1006454531/1000000000]
    ∀ q : ℂ[X], q.Monic → q.natDegree=13-k → q.coeff (13-k-1)=0 →
      ∀ η : Fin (13-k) → ℂ, (List.ofFn η : Multiset ℂ)=q.roots →
        (∀ i, ‖η i‖ ≤ 1) → ∀ ψ : ℝ,
        ENNReal.ofReal ((gain[k]?.getD 0:ℚ):ℝ) * E (13-k) η ≤ 
          D (13-k) q k ψ + ENNReal.ofReal ((sample[k]?.getD 0:ℚ):ℝ)

theorem main : H1 → H2 → DerivativeRadius.OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro hs hU F hF hd hc k hk hkn
  let sample : Array ℚ := #[0, 0, 51867037741667/10000000000000, 197371478102009/100000000000000, 97929993639681/100000000000000, 11040613606417/20000000000000, 4172277416171/12500000000000, 10478634696773/50000000000000, 2669106557379/20000000000000]
  let gain : Array ℚ := #[0, 0, 138832971/125000000, 523596541/500000000, 1026171387/1000000000, 50832027/50000000, 505757547/500000000, 1008442061/1000000000, 1006454531/1000000000]
  let G := C (F.natDegree.descFactorial k : ℂ)⁻¹ * derivative^[k] F
  have hk' : k  <  F.natDegree := by omega
  have hdf : (F.natDegree.descFactorial k : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk'.le).ne'
  have htop : (derivative^[k] F).coeff (F.natDegree-k) = (F.natDegree.descFactorial k : ℂ) := by
    rw [coeff_iterate_derivative, Nat.sub_add_cancel hk'.le, hF.coeff_natDegree,nsmul_eq_mul,mul_one]
  have hd' : G.natDegree = 13-k := by
    dsimp only [G]
    rw [natDegree_C_mul (inv_ne_zero hdf), ← hd]
    apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_iterate_derivative F k)
    rwa [htop]
  have hG : G.Monic := by
    change G.leadingCoeff = 1
    rw [←coeff_natDegree,hd',←hd]
    simp only [G,coeff_C_mul,htop,inv_mul_cancel₀ hdf]
  have hcen : G.coeff (13-k-1)=0 := by
    simp only [G,coeff_C_mul,coeff_iterate_derivative]
    rw [show 13-k-1+k = 13-1 by omega,hc,smul_zero,mul_zero]
  have hsam : 0 ≤ ((sample[k]?.getD 0:ℚ):ℝ) := by interval_cases k <;> norm_num [sample]
  have hgain : 0  <  ((gain[k]?.getD 0:ℚ):ℝ) := by interval_cases k <;> norm_num [gain]
  have H := hs (13-k) k ((gain[k]?.getD 0:ℚ):ℝ) ((sample[k]?.getD 0:ℚ):ℝ)
    hgain hsam (hU k hk hkn) G hG hd' hcen
  dsimp only
  intro ψ hD ξ hξ R hR hM
  have he := H ξ hξ R hR hM ψ
  dsimp only at he
  have h := he.trans (add_le_add hD le_rfl)
  rw [← ENNReal.ofReal_add (by positivity : 0 ≤ (827/1000:ℝ)) (mul_nonneg hR hsam)] at h
  have hz : ENNReal.ofReal ((gain[k]?.getD 0:ℚ):ℝ) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hgain)
  apply (ENNReal.mul_le_mul_iff_right hz ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul hgain.le]
  have hr : ((gain[k]?.getD 0:ℚ):ℝ) * (((827/1000:ℝ)+((sample[k]?.getD 0:ℚ):ℝ)*R)/((gain[k]?.getD 0:ℚ):ℝ))
      = (827/1000:ℝ)+R*((sample[k]?.getD 0:ℚ):ℝ) := by field_simp <;> ring
  rw [hr]
  exact h
end
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bd0e247d53f7dc9f5b3c7e3d87b170bc55760773/proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H4.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.lean
-- Credit: bigdegenenergy
-- Source PR: https://github.com/lefttosolve2/open-math-agents/pull/388597
namespace DiskScaling

-- ===== EHP.RealSlices =====


section

noncomputable section

open Polynomial
open MeasureTheory

namespace EHP

/-- Taking imaginary parts coefficient by coefficient is real linear,
not a ring homomorphism. -/
def imaginaryPart (p : ℂ[X]) : ℝ[X] :=
  Polynomial.ofFinsupp ⟨p.toFinsupp.coeff.mapRange Complex.im (by simp)⟩

@[simp] theorem imaginaryPart_coeff (p : ℂ[X]) (j : ℕ) :
    (imaginaryPart p).coeff j = (p.coeff j).im := rfl

theorem imaginaryPart_natDegree_le (p : ℂ[X]) :
    (imaginaryPart p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp [coeff_eq_zero_of_natDegree_lt hj]

theorem imaginaryPart_eval (p : ℂ[X]) (x : ℝ) :
    (imaginaryPart p).eval x = (p.eval (x : ℂ)).im := by
  rw [eval_eq_sum_range' ((imaginaryPart_natDegree_le p).trans_lt (Nat.lt_succ_self _)),
    eval_eq_sum_range]
  simp only [imaginaryPart_coeff, Complex.im_sum, ← Complex.ofReal_pow,
    Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]

/-- Restriction to the source line `u * (ℝ + i h)`. Taking its
imaginary part detects the inverse image of the target real axis. -/
def realSlice (p : ℂ[X]) (u : ℂ) (h : ℝ) : ℝ[X] :=
  imaginaryPart (p.comp (C u * X + C (u * (h : ℂ) * Complex.I)))

theorem realSlice_eval (p : ℂ[X]) (u : ℂ) (h x : ℝ) :
    (realSlice p u h).eval x = (p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))).im := by
  rw [realSlice, imaginaryPart_eval, eval_comp]
  congr 2
  simp only [eval_add, eval_mul, eval_C, eval_X]
  ring

theorem realSlice_natDegree_le (p : ℂ[X]) (u : ℂ) (h : ℝ) :
    (realSlice p u h).natDegree ≤ p.natDegree := by
  refine (imaginaryPart_natDegree_le _).trans (natDegree_comp_le.trans ?_)
  have hl : (C u * X + C (u * (h : ℂ) * Complex.I)).natDegree ≤ 1 :=
    natDegree_linear_le
  simpa using Nat.mul_le_mul_left p.natDegree hl

theorem realSlice_top_coeff (p : ℂ[X]) (hp : p.Monic) {u : ℂ}
    (hu : u ≠ 0) (h : ℝ) :
    (realSlice p u h).coeff p.natDegree = (u ^ p.natDegree).im := by
  rw [realSlice, imaginaryPart_coeff]
  have hl := natDegree_linear (b := u * (h : ℂ) * Complex.I) hu
  have hc := p.coeff_comp_degree_mul_degree (q := C u * X + C (u * (h : ℂ) * Complex.I))
    (by rw [hl]; decide)
  rw [hl, mul_one, hp.leadingCoeff, leadingCoeff_linear hu, one_mul] at hc
  exact congrArg Complex.im hc

theorem realSlice_ne_zero (p : ℂ[X]) (hp : p.Monic) {u : ℂ}
    (hu : u ≠ 0) (h : ℝ) (hd : (u ^ p.natDegree).im ≠ 0) :
    realSlice p u h ≠ 0 := by
  intro hz
  have := realSlice_top_coeff p hp hu h
  simp [hz] at this
  exact hd this.symm

/-- Distinct intersection parameters, with tangencies counted only once. -/
def sliceIntersectionParameters (p : ℂ[X]) (u : ℂ) (h : ℝ) : Set ℝ :=
  {x | (p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}

theorem sliceIntersectionParameters_eq_roots (p : ℂ[X]) (u : ℂ) (h : ℝ)
    (hs : realSlice p u h ≠ 0) :
    sliceIntersectionParameters p u h = ((realSlice p u h).roots.toFinset : Set ℝ) := by
  ext x
  simp [sliceIntersectionParameters, Multiset.mem_toFinset, Polynomial.mem_roots hs,
    Polynomial.IsRoot, realSlice_eval]

theorem sliceIntersection_count_le (p : ℂ[X]) (u : ℂ) (h : ℝ) :
    (realSlice p u h).roots.toFinset.card ≤ p.natDegree := by
  exact (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (realSlice_natDegree_le p u h))

/-- This statement counts the actual zero set, and therefore explicitly
excludes the identically zero slice. -/
theorem sliceIntersectionParameters_finite_and_ncard (p : ℂ[X]) (u : ℂ) (h : ℝ)
    (hs : realSlice p u h ≠ 0) :
    (sliceIntersectionParameters p u h).Finite ∧
      (sliceIntersectionParameters p u h).ncard ≤ p.natDegree := by
  rw [sliceIntersectionParameters_eq_roots p u h hs]
  exact ⟨Finset.finite_toSet _, by
    rw [Set.ncard_coe_finset]
    exact sliceIntersection_count_le p u h⟩

theorem realSlice_ncard_le_of_direction (p : ℂ[X]) (hp : p.Monic) {u : ℂ}
    (hu : u ≠ 0) (hd : (u ^ p.natDegree).im ≠ 0) (h : ℝ) :
    (sliceIntersectionParameters p u h).Finite ∧
      (sliceIntersectionParameters p u h).ncard ≤ p.natDegree :=
  sliceIntersectionParameters_finite_and_ncard p u h (realSlice_ne_zero p hp hu h hd)

theorem countable_zero_slice_directions (n : ℕ) (hn : 0   <   n) :
    {θ : ℝ | Real.sin ((n : ℝ) * θ) = 0}.Countable := by
  have hnz : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  apply (Set.countable_range (fun k : ℤ => (k : ℝ) * Real.pi / (n : ℝ))).mono
  intro θ hθ
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hθ
  exact ⟨k, (div_eq_iff hnz).mpr (by simpa [mul_comm] using hk)⟩

/-- The exceptional directions are countable. Outside them every offset has
a nonzero slice and at most `natDegree p` distinct intersection parameters. -/
theorem ae_realSlice_intersection_bound (p : ℂ[X]) (hp : p.Monic)
    (hn : 0   <   p.natDegree) :
    ∀ᵐ θ : ℝ ∂(volume : Measure ℝ), ∀ h : ℝ,
      (sliceIntersectionParameters p (Complex.exp ((θ : ℂ) * Complex.I)) h).Finite ∧
      (sliceIntersectionParameters p (Complex.exp ((θ : ℂ) * Complex.I)) h).ncard ≤ 
        p.natDegree := by
  have hae : ∀ᵐ θ : ℝ ∂(volume : Measure ℝ), Real.sin ((p.natDegree : ℝ) * θ) ≠ 0 := by
    rw [ae_iff]
    simpa using (countable_zero_slice_directions p.natDegree hn).measure_zero volume
  filter_upwards [hae] with θ hθ
  have he : (Complex.exp ((θ : ℂ) * Complex.I) ^ p.natDegree).im =
      Real.sin ((p.natDegree : ℝ) * θ) := by
    rw [← Complex.exp_nat_mul]
    simpa [Complex.ofReal_mul, mul_assoc] using
      Complex.exp_ofReal_mul_I_im ((p.natDegree : ℝ) * θ)
  exact fun h => realSlice_ncard_le_of_direction p hp (Complex.exp_ne_zero _)
    (by rwa [he]) h

end EHP
end
end


namespace EHP
noncomputable section
open Polynomial MeasureTheory Filter Set Complex Finset
open scoped Topology ENNReal NNReal
def normalProjection (θ : ℝ) (z : ℂ) : ℝ := (Complex.exp (-(θ:ℂ)*Complex.I)*z).im
def curveIntersectionCount (S : Set ℂ) (θ h : ℝ) : ℝ≥0∞ :=
  ({z : ℂ | z ∈ S ∧ normalProjection θ z = h}.encard : ℝ≥0∞)
def affineRealInverse (p : ℂ[X]) (w₀ u : ℂ) : Set ℂ :=
  p.eval ⁻¹' (Set.range (fun t : ℝ => w₀ + u*(t:ℂ)))
theorem normalProjection_rotated_line (θ h x : ℝ) :
    normalProjection θ
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) = h := by
  unfold normalProjection
  rw [← mul_assoc, ← Complex.exp_add]
  simp

theorem exists_rotated_line_parameter (θ h : ℝ) (z : ℂ)
    (hz : normalProjection θ z = h) :
    ∃ x : ℝ, Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I) = z := by
  let w := Complex.exp (-(θ : ℂ) * Complex.I) * z
  have him : w.im = h := hz
  refine ⟨w.re, ?_⟩
  rw [← him, Complex.re_add_im]
  dsimp [w]
  rw [← mul_assoc, ← Complex.exp_add]
  simp

/-- The geometric intersection set is exactly the injective image of
the real zeros of the corresponding real slice. -/
theorem polynomial_intersection_count_eq (p : ℂ[X]) (θ h : ℝ) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h =
      ((sliceIntersectionParameters p (Complex.exp ((θ : ℂ) * Complex.I)) h).encard :
        ℝ≥0∞) := by
  let g : ℝ → ℂ := fun x => Complex.exp ((θ : ℂ) * Complex.I) *
    ((x : ℂ) + (h : ℂ) * Complex.I)
  have hinj : Function.Injective g := by
    intro x y hxy
    exact Complex.ofReal_injective (add_right_cancel
      (mul_left_cancel₀ (Complex.exp_ne_zero _) hxy))
  have heq : {z : ℂ | (p.eval z).im = 0 ∧ normalProjection θ z = h} =
      g '' sliceIntersectionParameters p (Complex.exp ((θ : ℂ) * Complex.I)) h := by
    ext z
    constructor
    · rintro ⟨hpz, hproj⟩
      obtain ⟨x, hx⟩ := exists_rotated_line_parameter θ h z hproj
      exact ⟨x, by simpa only [sliceIntersectionParameters, Set.mem_ofPred_eq, hx] using hpz, hx⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, normalProjection_rotated_line θ h x⟩
  unfold curveIntersectionCount
  change (({z : ℂ | (p.eval z).im = 0 ∧ normalProjection θ z = h}).encard : ℝ≥0∞) = _
  rw [heq, hinj.encard_image]

theorem affine_real_membership (w w₀ u : ℂ) (hu : u ≠ 0) :
    w ∈ Set.range (fun t : ℝ => w₀ + u * (t : ℂ)) ↔ (u⁻¹ * (w - w₀)).im = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    simp [hu]
  · intro h
    let a := u⁻¹ * (w - w₀)
    have ha : (a.re : ℂ) = a := by
      apply Complex.ext
      · rfl
      · simp [a, h]
    refine ⟨a.re, ?_⟩
    change w₀ + u * (a.re : ℂ) = w
    rw [ha]
    dsimp [a]
    rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul]
    ring

def affineLinePolynomial (p : ℂ[X]) (w₀ u : ℂ) : ℂ[X] := C u⁻¹ * (p - C w₀)

theorem affineLinePolynomial_natDegree (p : ℂ[X]) (w₀ u : ℂ) (hu : u ≠ 0) :
    (affineLinePolynomial p w₀ u).natDegree = p.natDegree := by
  simp [affineLinePolynomial, natDegree_C_mul (inv_ne_zero hu), natDegree_sub_C]

theorem affineLinePolynomial_real_inverse (p : ℂ[X]) (w₀ u : ℂ) (hu : u ≠ 0) :
    {z : ℂ | ((affineLinePolynomial p w₀ u).eval z).im = 0} = affineRealInverse p w₀ u := by
  ext z
  simp only [affineLinePolynomial, eval_mul, eval_C, eval_sub, Set.mem_ofPred_eq,
    affineRealInverse, Set.mem_preimage, affine_real_membership _ _ _ hu]

def targetAngleCount (f : ℝ → ℂ) (φ : ℝ) : ℝ≥0∞ :=
  ({x : ℝ | (Complex.exp (-(φ : ℂ) * Complex.I) * f x).im = 0}.encard : ℝ≥0∞)

def polynomialAngularCount (P : ℂ[X]) (φ θ h : ℝ) : ℝ≥0∞ :=
  targetAngleCount (fun x : ℝ => P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
    ((x : ℂ) + (h : ℂ) * Complex.I))) φ

theorem polynomialAngularCount_eq_intersections (P : ℂ[X]) (φ θ h : ℝ) :
    polynomialAngularCount P φ θ h =
      curveIntersectionCount (affineRealInverse P 0
        (Complex.exp ((φ : ℂ) * Complex.I))) θ h := by
  have he : affineRealInverse P 0 (Complex.exp ((φ : ℂ) * Complex.I)) =
      {z : ℂ | ((C (Complex.exp (-(φ : ℂ) * Complex.I)) * P).eval z).im = 0} := by
    ext z
    simp only [affineRealInverse, Set.mem_preimage, Set.mem_ofPred_eq,
      affine_real_membership _ _ _ (Complex.exp_ne_zero _), sub_zero,
      eval_mul, eval_C]
    rw [← Complex.exp_neg]
    congr 3
    ring
  rw [he, polynomial_intersection_count_eq]
  unfold polynomialAngularCount targetAngleCount sliceIntersectionParameters
  simp only [eval_mul, eval_C]


end
end EHP
-- ===== EHP.SliceRolle =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

/-- Iterated Rolle's theorem counts distinct real roots, so it remains
valid in the presence of tangencies and repeated critical points. -/
theorem real_root_count_le_iterated_derivative (S : ℝ[X]) (k : ℕ) :
    S.roots.toFinset.card ≤ (derivative^[k] S).roots.toFinset.card + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := (derivative^[k] S).card_roots_toFinset_le_derivative
    rw [Function.iterate_succ_apply']
    omega

/-- Two distinct real zeros of a cubic force a nonnegative discriminant.
The statement also allows a vanishing cubic coefficient. -/
theorem cubic_discr_nonneg_of_two_roots (P : Cubic ℝ) (x y : ℝ) (hxy : x ≠ y)
    (hx : P.toPoly.eval x = 0) (hy : P.toPoly.eval y = 0) : 0 ≤ P.discr := by
  have hx' : P.a * x ^ 3 + P.b * x ^ 2 + P.c * x + P.d = 0 := by
    simpa only [Cubic.toPoly, eval_add, eval_mul, eval_pow, eval_C, eval_X] using hx
  have hy' : P.a * y ^ 3 + P.b * y ^ 2 + P.c * y + P.d = 0 := by
    simpa only [Cubic.toPoly, eval_add, eval_mul, eval_pow, eval_C, eval_X] using hy
  have hmul : (x - y) * (P.a * (x ^ 2 + x * y + y ^ 2) + P.b * (x + y) + P.c) = 0 := by
    nlinarith [hx', hy']
  have hc : P.c = -P.a * (x ^ 2 + x * y + y ^ 2) - P.b * (x + y) := by
    have hh := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hxy)
    linarith
  have hd : P.d = P.a * x * y * (x + y) + P.b * x * y := by
    rw [hc] at hx'
    nlinarith [hx']
  have hdis : P.discr = ((x - y) * (P.a * (2 * x + y) + P.b) *
      (P.a * (x + 2 * y) + P.b)) ^ 2 := by
    dsimp only [Cubic.discr]
    rw [hc, hd]
    ring
  rw [hdis]
  exact sq_nonneg _

theorem cubic_real_root_count_le_one_of_discr_neg (P : Cubic ℝ) (hd : P.discr   <   0) :
    P.toPoly.roots.toFinset.card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x hx y hy
  by_contra hxy
  have hh := cubic_discr_nonneg_of_two_roots P x y hxy
    (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx))
    (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hy))
  linarith

theorem real_root_count_le_of_cubic_derivative (S : ℝ[X]) (k : ℕ) (P : Cubic ℝ)
    (hderiv : derivative^[k] S = P.toPoly) (hd : P.discr   <   0) :
    S.roots.toFinset.card ≤ k + 1 := by
  have hR := real_root_count_le_iterated_derivative S k
  rw [hderiv] at hR
  have hC := cubic_real_root_count_le_one_of_discr_neg P hd
  omega

theorem polynomial_intersection_count_eq_root_card (p : ℂ[X]) (θ h : ℝ)
    (hs : realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h ≠ 0) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h =
      ((realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h).roots.toFinset.card : ℝ≥0∞) := by
  rw [polynomial_intersection_count_eq, sliceIntersectionParameters_eq_roots _ _ _ hs]
  simp

/-- The cubic test forces two missing geometric intersections when
the number of differentiations is `natDegree p - 3`. -/
theorem intersection_count_le_of_cubic_derivative (p : ℂ[X]) (θ h : ℝ) (k : ℕ)
    (P : Cubic ℝ) (hs : realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h ≠ 0)
    (hderiv : derivative^[k] (realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h) = P.toPoly)
    (hd : P.discr   <   0) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h ≤ (k + 1 : ℕ) := by
  rw [polynomial_intersection_count_eq_root_card p θ h hs]
  exact_mod_cast real_root_count_le_of_cubic_derivative _ k P hderiv hd

end EHP
end
end

-- ===== EHP.SliceCubic =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

theorem imaginaryPart_derivative (p : ℂ[X]) :
    (imaginaryPart p).derivative = imaginaryPart p.derivative := by
  ext j
  simp [coeff_derivative, Complex.mul_im]

theorem imaginaryPart_iterated_derivative (p : ℂ[X]) (k : ℕ) :
    derivative^[k] (imaginaryPart p) = imaginaryPart (derivative^[k] p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, imaginaryPart_derivative]

theorem iterated_derivative_comp_linear (p : ℂ[X]) (u v : ℂ) (k : ℕ) :
    derivative^[k] (p.comp (C u * X + C v)) =
      C (u ^ k) * (derivative^[k] p).comp (C u * X + C v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, derivative_comp,
      derivative_add, derivative_mul, derivative_C, zero_mul, derivative_X, mul_one,
      zero_add, add_zero, pow_succ, C_mul]
    ring

theorem realSlice_iterated_derivative (p : ℂ[X]) (u : ℂ) (h : ℝ) (k : ℕ) :
    derivative^[k] (realSlice p u h) =
      imaginaryPart (C (u ^ k) * (derivative^[k] p).comp
        (C u * X + C (u * (h : ℂ) * Complex.I))) := by
  rw [realSlice, imaginaryPart_iterated_derivative, iterated_derivative_comp_linear]

/-- The actual cubic left by differentiating a real slice `n-3` times.
No numerical surrogate for its coefficients is used. -/
def sliceCubic (p : ℂ[X]) (u : ℂ) (h : ℝ) : Cubic ℝ :=
  let S := derivative^[p.natDegree - 3] (realSlice p u h)
  ⟨S.coeff 3, S.coeff 2, S.coeff 1, S.coeff 0⟩

theorem sliceCubic_toPoly (p : ℂ[X]) (u : ℂ) (h : ℝ) (hn : 3 ≤ p.natDegree) :
    (sliceCubic p u h).toPoly = derivative^[p.natDegree - 3] (realSlice p u h) := by
  have hdeg : (derivative^[p.natDegree - 3] (realSlice p u h)).natDegree ≤ 3 := by
    have hi := natDegree_iterate_derivative (realSlice p u h) (p.natDegree - 3)
    have hs := realSlice_natDegree_le p u h
    omega
  ext j
  by_cases hj : j ≤ 3
  · interval_cases j <;> simp [sliceCubic]
  · rw [Cubic.coeff_eq_zero (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

theorem sliceCubic_discr_neg_intersection_bound (p : ℂ[X]) (θ h : ℝ)
    (hn : 3 ≤ p.natDegree)
    (hs : realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h ≠ 0)
    (hd : (sliceCubic p (Complex.exp ((θ : ℂ) * Complex.I)) h).discr   <   0) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h ≤ (p.natDegree - 2 : ℕ) := by
  have hh := intersection_count_le_of_cubic_derivative p θ h (p.natDegree - 3)
    (sliceCubic p (Complex.exp ((θ : ℂ) * Complex.I)) h) hs
    (sliceCubic_toPoly p _ h hn).symm hd
  have heq : p.natDegree - 3 + 1 = p.natDegree - 2 := by omega
  simpa only [heq] using hh

/-- The manuscript's expanded discriminant identity is an exact real
polynomial identity, including degenerate coefficient configurations. -/
theorem cubic_slice_discriminant_identity (X₀ Y j₀ j₁ c h : ℝ)
    (hunit : X₀ ^ 2 + Y ^ 2 = 1) :
    (Cubic.mk Y (3 * h * X₀) (j₁ - 3 * h ^ 2 * Y)
      (c + h * j₀ - h ^ 3 * X₀)).discr =
    -27 * ((h * (Y * j₀ - X₀ * j₁) + Y * c) ^ 2 +
      (4 / 27 : ℝ) * Y * j₁ ^ 3 + h ^ 2 *
        (4 * h * X₀ * c - (4 / 3 : ℝ) * j₁ ^ 2 +
          4 * h ^ 2 * (X₀ * j₀ + Y * j₁ - h ^ 2))) := by
  dsimp only [Cubic.discr]
  linear_combination 108 * h ^ 6 * (X₀ ^ 2 + Y ^ 2 + 1) * hunit -
    108 * h ^ 4 * (X₀ * j₀ + Y * j₁) * hunit -
    108 * h ^ 3 * X₀ * c * hunit + 36 * h ^ 2 * j₁ ^ 2 * hunit

end EHP
end
end

-- ===== EHP.GeneralSlices =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

theorem realSlice_top_coeff_general (p : ℂ[X]) {u : ℂ} (hu : u ≠ 0) (h : ℝ) :
    (realSlice p u h).coeff p.natDegree = (p.leadingCoeff * u ^ p.natDegree).im := by
  rw [realSlice, imaginaryPart_coeff]
  have hl := natDegree_linear (b := u * (h : ℂ) * Complex.I) hu
  have hc := p.coeff_comp_degree_mul_degree (q := C u * X + C (u * (h : ℂ) * Complex.I))
    (by rw [hl]; decide)
  rw [hl, mul_one, leadingCoeff_linear hu] at hc
  exact congrArg Complex.im hc

theorem countable_sine_zero_directions (n : ℕ) (hn : 0   <   n) (α : ℝ) :
    {θ : ℝ | Real.sin ((n : ℝ) * θ + α) = 0}.Countable := by
  have hnz : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  apply (Set.countable_range (fun k : ℤ => ((k : ℝ) * Real.pi - α) / (n : ℝ))).mono
  intro θ hθ
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hθ
  refine ⟨k, (div_eq_iff hnz).mpr ?_⟩
  linarith

theorem ae_realSlice_ne_zero_general (p : ℂ[X]) (hn : 0   <   p.natDegree) :
    ∀ᵐ θ : ℝ, ∀ h : ℝ, realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h ≠ 0 := by
  have hp : p ≠ 0 := ne_zero_of_natDegree_gt hn
  have hlead : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hae : ∀ᵐ θ : ℝ, Real.sin ((p.natDegree : ℝ) * θ + p.leadingCoeff.arg) ≠ 0 := by
    rw [ae_iff]
    simpa using (countable_sine_zero_directions p.natDegree hn p.leadingCoeff.arg).measure_zero volume
  filter_upwards [hae] with θ hθ
  have he : (p.leadingCoeff * Complex.exp ((θ : ℂ) * Complex.I) ^ p.natDegree).im =
      ‖p.leadingCoeff‖ * Real.sin ((p.natDegree : ℝ) * θ + p.leadingCoeff.arg) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I p.leadingCoeff]
    rw [mul_assoc, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have hexp : (p.leadingCoeff.arg : ℂ) * Complex.I +
        (p.natDegree : ℂ) * ((θ : ℂ) * Complex.I) =
        (((p.natDegree : ℝ) * θ + p.leadingCoeff.arg : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp]
    rw [Complex.mul_im]
    simp only [Complex.ofReal_im, zero_mul, Complex.ofReal_re, add_zero,
      Complex.exp_ofReal_mul_I_im]
  intro h hz
  have H := realSlice_top_coeff_general p (Complex.exp_ne_zero ((θ : ℂ) * Complex.I)) h
  rw [he, hz, coeff_zero] at H
  exact (mul_ne_zero (norm_ne_zero_iff.mpr hlead) hθ) H.symm

theorem ae_polynomial_intersection_bound_general (p : ℂ[X]) (hn : 0   <   p.natDegree) :
    ∀ᵐ θ : ℝ, ∀ h : ℝ,
      curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h ≤ p.natDegree := by
  filter_upwards [ae_realSlice_ne_zero_general p hn] with θ hθ
  intro h
  rw [polynomial_intersection_count_eq_root_card p θ h (hθ h)]
  exact_mod_cast sliceIntersection_count_le p (Complex.exp ((θ : ℂ) * Complex.I)) h

end EHP
end
end


namespace EHP
noncomputable section
open Polynomial MeasureTheory Filter Set Complex Finset
open scoped Topology ENNReal NNReal
theorem imaginaryPart_C_ofReal_mul (L : ℝ) (p : ℂ[X]) :
    imaginaryPart (C (L : ℂ) * p) = C L * imaginaryPart p := by
  ext j
  simp [coeff_C_mul, Complex.mul_im]

def sampledLineDeficit (G : ℂ[X]) (k : ℕ) (ψ : ℝ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ * ∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
    (G.natDegree : ℝ≥0∞)-polynomialAngularCount G (ψ-(k : ℝ)*θ) θ h

theorem angular_count_eq_slice_root_count (G : ℂ[X]) (φ θ h : ℝ)
    (hs : realSlice (affineLinePolynomial G 0 (Complex.exp ((φ : ℂ)*Complex.I)))
      (Complex.exp ((θ : ℂ)*Complex.I)) h ≠ 0) :
    polynomialAngularCount G φ θ h =
      ((realSlice (affineLinePolynomial G 0 (Complex.exp ((φ : ℂ)*Complex.I)))
        (Complex.exp ((θ : ℂ)*Complex.I)) h).roots.toFinset.card : ℝ≥0∞) := by
  rw [polynomialAngularCount_eq_intersections,
    ← affineLinePolynomial_real_inverse G 0 _ (Complex.exp_ne_zero _),
    polynomial_intersection_count_eq_root_card _ θ h hs]

theorem angular_count_eq_top_of_zero_slice (G : ℂ[X]) (φ θ h : ℝ)
    (hs : realSlice (affineLinePolynomial G 0 (Complex.exp ((φ : ℂ)*Complex.I)))
      (Complex.exp ((θ : ℂ)*Complex.I)) h = 0) :
    polynomialAngularCount G φ θ h = ⊤ := by
  rw [polynomialAngularCount_eq_intersections,
    ← affineLinePolynomial_real_inverse G 0 _ (Complex.exp_ne_zero _),
    polynomial_intersection_count_eq]
  have he : sliceIntersectionParameters
      (affineLinePolynomial G 0 (Complex.exp ((φ : ℂ)*Complex.I)))
      (Complex.exp ((θ : ℂ)*Complex.I)) h = univ := by
    ext x
    simp only [sliceIntersectionParameters, mem_setOf_eq, mem_univ, iff_true]
    rw [← realSlice_eval, hs, eval_zero]
  rw [he]
  simp

theorem realSlice_sampled_derivative (F G : ℂ[X]) (k : ℕ) (hk : 0   <   k)
    (L : ℝ) (hder : derivative^[k] F = C (L : ℂ)*G) (w₀ : ℂ) (ψ θ h : ℝ) :
    derivative^[k] (realSlice (affineLinePolynomial F w₀
      (Complex.exp ((ψ : ℂ)*Complex.I))) (Complex.exp ((θ : ℂ)*Complex.I)) h) =
      C L * realSlice (affineLinePolynomial G 0
        (Complex.exp (((ψ-(k : ℝ)*θ : ℝ) : ℂ)*Complex.I)))
          (Complex.exp ((θ : ℂ)*Complex.I)) h := by
  have he : Complex.exp ((θ : ℂ)*Complex.I)^k *
      (Complex.exp ((ψ : ℂ)*Complex.I))⁻¹ =
        (Complex.exp (((ψ-(k : ℝ)*θ : ℝ) : ℂ)*Complex.I))⁻¹ := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [realSlice_iterated_derivative]
  simp only [affineLinePolynomial, iterate_derivative_C_mul, iterate_derivative_sub,
    iterate_derivative_C hk, sub_zero, hder, mul_comp, C_comp]
  rw [show C (Complex.exp ((θ : ℂ)*Complex.I)^k) *
      (C (Complex.exp ((ψ : ℂ)*Complex.I))⁻¹ *
        (C (L : ℂ)*G.comp (C (Complex.exp ((θ : ℂ)*Complex.I))*X+
          C (Complex.exp ((θ : ℂ)*Complex.I)*(h : ℂ)*Complex.I)))) =
      C (L : ℂ)*(C ((Complex.exp (((ψ-(k : ℝ)*θ : ℝ) : ℂ)*Complex.I))⁻¹)*
        G.comp (C (Complex.exp ((θ : ℂ)*Complex.I))*X+
          C (Complex.exp ((θ : ℂ)*Complex.I)*(h : ℂ)*Complex.I))) by
      calc
        _ = C (L : ℂ)*((C (Complex.exp ((θ : ℂ)*Complex.I)^k)*
            C ((Complex.exp ((ψ : ℂ)*Complex.I))⁻¹))*
            G.comp (C (Complex.exp ((θ : ℂ)*Complex.I))*X+
              C (Complex.exp ((θ : ℂ)*Complex.I)*(h : ℂ)*Complex.I))) := by ring
        _ = _ := by rw [← C_mul, he]]
  rw [imaginaryPart_C_ofReal_mul]
  simp only [realSlice, mul_comp, C_comp, C_0, sub_zero]

theorem sampled_missing_intersections_le (F G : ℂ[X])
    (hF : F.Monic) (hn : 0   <   F.natDegree) (k : ℕ) (hk : 0   <   k)
    (L : ℝ) (hL : L ≠ 0) (hder : derivative^[k] F = C (L : ℂ)*G)
    (hdeg : G.natDegree+k = F.natDegree) (w₀ : ℂ) (ψ : ℝ) :
    ∀ᵐ θ : ℝ, ∀ h : ℝ,
      (G.natDegree : ℝ≥0∞)-polynomialAngularCount G (ψ-(k : ℝ)*θ) θ h ≤ 
        (F.natDegree : ℝ≥0∞)-curveIntersectionCount
          (affineRealInverse F w₀ (Complex.exp ((ψ : ℂ)*Complex.I))) θ h := by
  let A := affineLinePolynomial F w₀ (Complex.exp ((ψ : ℂ)*Complex.I))
  have hAdeg : A.natDegree = F.natDegree :=
    affineLinePolynomial_natDegree F _ _ (Complex.exp_ne_zero _)
  filter_upwards [ae_realSlice_ne_zero_general A (by simpa [hAdeg] using hn)] with θ hθ
  intro h
  let B := affineLinePolynomial G 0 (Complex.exp (((ψ-(k : ℝ)*θ : ℝ) : ℂ)*Complex.I))
  let u := Complex.exp ((θ : ℂ)*Complex.I)
  by_cases hB : realSlice B u h = 0
  · rw [angular_count_eq_top_of_zero_slice G _ θ h hB]
    simp
  · rw [angular_count_eq_slice_root_count G _ θ h hB,
      ← affineLinePolynomial_real_inverse F w₀ _ (Complex.exp_ne_zero _),
      polynomial_intersection_count_eq_root_card A θ h (hθ h)]
    have hS := sliceIntersection_count_le A u h
    rw [hAdeg] at hS
    have hT := sliceIntersection_count_le B u h
    have hBdeg : B.natDegree = G.natDegree := affineLinePolynomial_natDegree G _ _ (Complex.exp_ne_zero _)
    rw [hBdeg] at hT
    have hr := real_root_count_le_iterated_derivative (realSlice A u h) k
    rw [realSlice_sampled_derivative F G k hk L hder w₀ ψ θ h,
      roots_C_mul _ hL] at hr
    change (realSlice A u h).roots.toFinset.card ≤ 
      (realSlice B u h).roots.toFinset.card+k at hr
    change (G.natDegree : ℝ≥0∞)-((realSlice B u h).roots.toFinset.card : ℝ≥0∞) ≤ 
      (F.natDegree : ℝ≥0∞)-((realSlice A u h).roots.toFinset.card : ℝ≥0∞)
    rw [← ENNReal.natCast_sub, ← ENNReal.natCast_sub]
    exact_mod_cast (by omega : G.natDegree-(realSlice B u h).roots.toFinset.card ≤ 
      F.natDegree-(realSlice A u h).roots.toFinset.card)


end
end EHP

namespace EHP
noncomputable section
open Polynomial MeasureTheory Filter Set Complex Finset
open scoped Topology ENNReal NNReal
def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree-1)=0
def monicIteratedDerivative (F : ℂ[X]) (k : ℕ) : ℂ[X] :=
  C (F.natDegree.descFactorial k : ℂ)⁻¹ * derivative^[k] F

theorem iterated_derivative_top_coeff (F : ℂ[X]) (hF : F.Monic)
    (k : ℕ) (hk : k ≤ F.natDegree) :
    (derivative^[k] F).coeff (F.natDegree-k) = (F.natDegree.descFactorial k : ℂ) := by
  rw [coeff_iterate_derivative, Nat.sub_add_cancel hk, hF.coeff_natDegree,
    nsmul_eq_mul, mul_one]

theorem monicIteratedDerivative_natDegree (F : ℂ[X]) (hF : F.Monic)
    (k : ℕ) (hk : k ≤ F.natDegree) :
    (monicIteratedDerivative F k).natDegree = F.natDegree-k := by
  have hc : (F.natDegree.descFactorial k : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
  rw [monicIteratedDerivative, natDegree_C_mul (inv_ne_zero hc)]
  apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_iterate_derivative F k)
  rw [iterated_derivative_top_coeff F hF k hk]
  exact hc

theorem monicIteratedDerivative_monic (F : ℂ[X]) (hF : F.Monic)
    (k : ℕ) (hk : k ≤ F.natDegree) : (monicIteratedDerivative F k).Monic := by
  have hc : (F.natDegree.descFactorial k : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
  change (monicIteratedDerivative F k).leadingCoeff = 1
  rw [← coeff_natDegree, monicIteratedDerivative_natDegree F hF k hk,
    monicIteratedDerivative, coeff_C_mul, iterated_derivative_top_coeff F hF k hk,
    inv_mul_cancel₀ hc]

theorem monicIteratedDerivative_centered (F : ℂ[X]) (hF : F.Monic)
    (hcenter : IsCentered F) (k : ℕ) (hk : k   <   F.natDegree) :
    IsCentered (monicIteratedDerivative F k) := by
  change (monicIteratedDerivative F k).coeff ((monicIteratedDerivative F k).natDegree-1) = 0
  rw [monicIteratedDerivative_natDegree F hF k hk.le,
    monicIteratedDerivative, coeff_C_mul, coeff_iterate_derivative,
    show F.natDegree-k-1+k = F.natDegree-1 by omega]
  change F.coeff (F.natDegree-1) = 0 at hcenter
  rw [hcenter, smul_zero, mul_zero]

theorem monicIteratedDerivative_identity (F : ℂ[X]) (k : ℕ) (hk : k ≤ F.natDegree) :
    derivative^[k] F = C (F.natDegree.descFactorial k : ℂ)*monicIteratedDerivative F k := by
  have hc : (F.natDegree.descFactorial k : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
  rw [monicIteratedDerivative, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]

end
end EHP


namespace EHP
noncomputable section
open Polynomial Complex MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
def weightedRootDefect {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ) (z : ℂ) : ℝ :=
  (∑ j, w j * ‖1 / (z - ξ j)‖) -
    ‖∑ j, w j • (1 / (z - ξ j))‖

def weightedRootEnergy {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal Real.pi)⁻¹ *
    ∫⁻ z : ℂ, ENNReal.ofReal (weightedRootDefect ξ w z)

theorem weightedRootDefect_mul {m : ℕ} (ξ : Fin m → ℂ)
    (w : Fin m → ℝ) (a z : ℂ) :
    weightedRootDefect (fun j => a * ξ j) w (a * z) =
      ‖a‖⁻¹ * weightedRootDefect ξ w z := by
  have he (j : Fin m) : 1 / (a * z - a * ξ j) =
      a⁻¹ * (1 / (z - ξ j)) := by
    rw [← mul_sub]
    simp [div_eq_mul_inv, mul_comm]
  have hs : (∑ j, w j • (a⁻¹ * (1 / (z - ξ j)))) =
      a⁻¹ * ∑ j, w j • (1 / (z - ξ j)) := by
    simp only [← mul_smul_comm, Finset.mul_sum]
  unfold weightedRootDefect
  simp_rw [he]
  rw [hs, norm_mul]
  simp only [norm_mul, norm_inv]
  rw [mul_sub, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem lintegral_complex_positive_scale (f : ℂ → ℝ≥0∞) (r : ℝ) (hr : 0  <  r) :
    (∫⁻ z : ℂ, f ((r : ℂ) * z)) =
      ENNReal.ofReal ((r ^ 2)⁻¹) * ∫⁻ z : ℂ, f z := by
  let e : ℂ ≃ₜ ℂ := Homeomorph.smul (isUnit_iff_ne_zero.mpr hr.ne').unit
  have H := e.toMeasurableEquiv.measurableEmbedding.lintegral_map
      (μ := (volume : Measure ℂ)) f
  change (∫⁻ z, f z ∂Measure.map (fun z : ℂ => r • z) volume) =
    ∫⁻ z : ℂ, f (r • z) at H
  rw [Measure.map_addHaar_smul volume hr.ne', lintegral_smul_measure] at H
  simpa only [Complex.finrank_real_complex, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hr)),
    smul_eq_mul, Complex.real_smul] using H.symm

theorem weightedRootEnergy_positive_scale {m : ℕ} (ξ : Fin m → ℂ)
    (w : Fin m → ℝ) (r : ℝ) (hr : 0  <  r) :
    weightedRootEnergy (fun j => (r : ℂ) * ξ j) w =
      ENNReal.ofReal r * weightedRootEnergy ξ w := by
  let f : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal
    (weightedRootDefect (fun j => (r : ℂ) * ξ j) w z)
  have hs : (∫⁻ z : ℂ, f ((r : ℂ) * z)) =
      ENNReal.ofReal r⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal (weightedRootDefect ξ w z) := by
    simp only [f, weightedRootDefect_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
    simp_rw [ENNReal.ofReal_mul (inv_nonneg.mpr hr.le)]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  rw [lintegral_complex_positive_scale f r hr] at hs
  have hc : ENNReal.ofReal (r^2) * ENNReal.ofReal ((r^2)⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul (sq_nonneg r), mul_inv_cancel₀ (pow_ne_zero 2 hr.ne')]
    norm_num
  have hc' : ENNReal.ofReal (r^2) * ENNReal.ofReal r⁻¹ = ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_mul (sq_nonneg r)]
    congr 1
    field_simp
  have hres := congrArg (fun t : ℝ≥0∞ => ENNReal.ofReal (r^2) * t) hs
  simp only [← mul_assoc, hc, hc', one_mul] at hres
  unfold weightedRootEnergy
  change (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, f z) = _
  rw [hres]
  ring

theorem weightedRootEnergy_constant (m : ℕ) (a : ℂ) :
    weightedRootEnergy (fun _ : Fin m => a) (fun _ => 1)=0 := by
  have he (z : ℂ) : weightedRootDefect (fun _ : Fin m => a) (fun _ => 1) z=0 := by
    simp [weightedRootDefect,nsmul_eq_mul,norm_mul]
  simp only [weightedRootEnergy,he,ENNReal.ofReal_zero,lintegral_zero,mul_zero]


end
end EHP

namespace EHP
noncomputable section
open Polynomial Complex MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
theorem normalProjection_real_mul (θ r : ℝ) (z : ℂ) :
    normalProjection θ ((r : ℂ) * z) = r * normalProjection θ z := by
  unfold normalProjection
  rw [show Complex.exp (-(θ : ℂ) * Complex.I) * ((r : ℂ) * z) =
    (r : ℂ) * (Complex.exp (-(θ : ℂ) * Complex.I) * z) from by ring]
  simp

theorem curveIntersectionCount_preimage_real_mul (S : Set ℂ) (r : ℝ) (hr : r ≠ 0) (θ h : ℝ) :
    curveIntersectionCount ((fun z : ℂ => (r : ℂ) * z) ⁻¹' S) θ h =
      curveIntersectionCount S θ (r * h) := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have heq : {z : ℂ | z ∈ S ∧ normalProjection θ z = r * h} =
      (fun z : ℂ => (r : ℂ) * z) ''
        {z : ℂ | (r : ℂ) * z ∈ S ∧ normalProjection θ z = h} := by
    ext z
    constructor
    · rintro ⟨hz, hh⟩
      refine ⟨(r⁻¹ : ℝ) * z, ⟨by simpa [Complex.ofReal_inv, ← mul_assoc, hrc] using hz, ?_⟩, ?_⟩
      · rw [normalProjection_real_mul, hh, ← mul_assoc, inv_mul_cancel₀ hr, one_mul]
      · simp [Complex.ofReal_inv, hrc]
    · rintro ⟨w, ⟨hw, hh⟩, rfl⟩
      exact ⟨hw, by rw [normalProjection_real_mul, hh]⟩
  unfold curveIntersectionCount
  change (({z : ℂ | (r : ℂ) * z ∈ S ∧ normalProjection θ z = h}).encard : ℝ≥0∞) = _
  rw [heq, (mul_right_injective₀ hrc).encard_image]

theorem lintegral_comp_positive_mul (f : ℝ → ℝ≥0∞) (r : ℝ) (hr : 0  <  r) :
    (∫⁻ x : ℝ, f (r * x)) = ENNReal.ofReal r⁻¹ * ∫⁻ x : ℝ, f x := by
  have H := (Homeomorph.mulLeft₀ r hr.ne').toMeasurableEquiv.measurableEmbedding.lintegral_map
    (μ := (volume : Measure ℝ)) f
  change (∫⁻ x, f x ∂Measure.map (fun x : ℝ => r * x) volume) =
    ∫⁻ x : ℝ, f (r * x) at H
  rw [Real.map_volume_mul_left hr.ne', lintegral_smul_measure,
    abs_of_pos (inv_pos.mpr hr)] at H
  exact H.symm

theorem centered_scaleRoots (p : ℂ[X]) (hp : IsCentered p) (t : ℂ) :
    IsCentered (p.scaleRoots t) := by
  change p.coeff (p.natDegree-1) = 0 at hp
  simp only [IsCentered, natDegree_scaleRoots, coeff_scaleRoots, hp, zero_mul]

theorem scaleRoots_eval_inverse_mul (p : ℂ[X]) (r z : ℂ) (hr : r≠0) :
    (p.scaleRoots r).eval z=r^p.natDegree*p.eval (r⁻¹*z) := by
  have h := scaleRoots_eval_mul p (r⁻¹*z) r
  simpa only [← mul_assoc,mul_inv_cancel₀ hr,one_mul] using h

theorem affineRealInverse_scaleRoots_positive (p : ℂ[X]) (r : ℝ) (hr : 0 < r)
    (u : ℂ) (hu : u≠0) :
    affineRealInverse (p.scaleRoots (r:ℂ)) 0 u=
      (fun z : ℂ => (r⁻¹:ℝ)*z) ⁻¹' affineRealInverse p 0 u := by
  have hrC : (r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hr.ne'
  ext z
  simp only [affineRealInverse,mem_preimage,affine_real_membership _ _ _ hu,sub_zero]
  rw [scaleRoots_eval_inverse_mul p _ z hrC]
  have he : u⁻¹*((r:ℂ)^p.natDegree*p.eval ((r:ℂ)⁻¹*z))=
      ((r^p.natDegree:ℝ):ℂ)*(u⁻¹*p.eval ((r⁻¹:ℝ)*z)) := by
    push_cast
    ring
  rw [he]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    mul_eq_zero,pow_ne_zero _ hr.ne',false_or]

theorem polynomialAngularCount_scaleRoots_positive (p : ℂ[X]) (r : ℝ) (hr : 0 < r)
    (φ θ h : ℝ) :
    polynomialAngularCount (p.scaleRoots (r:ℂ)) φ θ h=
      polynomialAngularCount p φ θ (r⁻¹*h) := by
  rw [polynomialAngularCount_eq_intersections,
    affineRealInverse_scaleRoots_positive p r hr _ (Complex.exp_ne_zero _),
    curveIntersectionCount_preimage_real_mul _ r⁻¹ (inv_ne_zero hr.ne'),
    polynomialAngularCount_eq_intersections]

theorem sampledLineDeficit_scaleRoots_positive (p : ℂ[X]) (r : ℝ) (hr : 0 < r)
    (k : ℕ) (ψ : ℝ) :
    sampledLineDeficit (p.scaleRoots (r:ℂ)) k ψ=ENNReal.ofReal r*sampledLineDeficit p k ψ := by
  unfold sampledLineDeficit
  simp only [natDegree_scaleRoots,polynomialAngularCount_scaleRoots_positive p r hr]
  have he (θ : ℝ) : (∫⁻ h : ℝ, (p.natDegree:ℝ≥0∞)-
      polynomialAngularCount p (ψ-(k:ℝ)*θ) θ (r⁻¹*h))=
      ENNReal.ofReal r*(∫⁻ h : ℝ, (p.natDegree:ℝ≥0∞)-
        polynomialAngularCount p (ψ-(k:ℝ)*θ) θ h) := by
    simpa only [inv_inv] using lintegral_comp_positive_mul
      (fun h : ℝ => (p.natDegree:ℝ≥0∞)-polynomialAngularCount p (ψ-(k:ℝ)*θ) θ h)
      r⁻¹ (inv_pos.mpr hr)
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  ring

theorem root_enumeration_scaleRoots (p : ℂ[X]) {m : ℕ} (ξ : Fin m → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (r : ℂ) (hr : r≠0) :
    (List.ofFn (fun j => r*ξ j) : Multiset ℂ)=(p.scaleRoots r).roots := by
  rw [roots_scaleRoots p (isUnit_iff_ne_zero.mpr hr),← hξ]
  simp only [Multiset.map_coe,List.map_ofFn,Function.comp_def]

end
end EHP

namespace EHP
noncomputable section
open Polynomial Complex MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
private theorem energy_eq {m : ℕ} (ξ : Fin m → ℂ) :
    weightedRootEnergy ξ (fun _ => 1) = (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
    ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖)) := by
  simp only [weightedRootEnergy,weightedRootDefect,one_mul,one_smul]

end
end EHP

open EHP Polynomial Filter MeasureTheory Set
open scoped ENNReal
theorem solution : DerivativeRadius.OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  unfold DerivativeRadius.OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1
  try dsimp only
  intro m k a b ha hb hunit p hp hd hc ξ hξ R hR hM ψ
  subst m
  rw [← energy_eq]
  suffices h : ENNReal.ofReal a * weightedRootEnergy ξ (fun _ => 1) ≤ sampledLineDeficit p k ψ + ENNReal.ofReal (R*b) by
    simpa only [sampledLineDeficit,polynomialAngularCount,targetAngleCount,neg_mul] using h
  rcases hR.eq_or_lt with hR | hR
  · have hzero : ξ=fun _ => 0 := by
      funext j
      exact norm_eq_zero.mp (le_antisymm (by simpa only [←hR] using hM j) (norm_nonneg _))
    simp [hzero,weightedRootEnergy_constant]
  · let q := p.scaleRoots ((R⁻¹:ℝ):ℂ)
    let η := fun j : Fin p.natDegree => ((R⁻¹:ℝ):ℂ)*ξ j
    have hq : q.Monic := (monic_scaleRoots_iff _).mpr hp
    have hd : q.natDegree=p.natDegree := natDegree_scaleRoots _ _
    have hc' : IsCentered p := hc
    have hqc : q.coeff (p.natDegree-1)=0 := by
      have h := centered_scaleRoots p hc' ((R⁻¹:ℝ):ℂ)
      simpa [IsCentered,hd,q] using h
    have hη : (List.ofFn η : Multiset ℂ)=q.roots :=
      root_enumeration_scaleRoots p ξ hξ _ (Complex.ofReal_ne_zero.mpr (inv_ne_zero hR.ne'))
    have hηunit : ∀ j, ‖η j‖ ≤ 1 := by
      intro j
      dsimp only [η]
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (inv_pos.mpr hR).le]
      exact (mul_le_mul_of_nonneg_left (hM j) (inv_pos.mpr hR).le).trans_eq (inv_mul_cancel₀ hR.ne')
    have hh := hunit q hq hd hqc η hη hηunit ψ
    have hh' : ENNReal.ofReal a * weightedRootEnergy η (fun _ => 1) ≤ 
        sampledLineDeficit q k ψ + ENNReal.ofReal b := by
      rw [energy_eq]
      simpa only [sampledLineDeficit,polynomialAngularCount,targetAngleCount,hd,neg_mul] using hh
    dsimp only [q,η] at hh'
    rw [weightedRootEnergy_positive_scale ξ (fun _ => 1) R⁻¹ (inv_pos.mpr hR),
      sampledLineDeficit_scaleRoots_positive p R⁻¹ (inv_pos.mpr hR)] at hh'
    have he : ENNReal.ofReal R*ENNReal.ofReal R⁻¹=1 := by
      rw [← ENNReal.ofReal_mul hR.le,mul_inv_cancel₀ hR.ne',ENNReal.ofReal_one]
    calc
      _ = (ENNReal.ofReal R*ENNReal.ofReal R⁻¹)*(ENNReal.ofReal a*weightedRootEnergy ξ (fun _ => 1)) := by rw [he,one_mul]
      _ = ENNReal.ofReal R*(ENNReal.ofReal a*(ENNReal.ofReal R⁻¹*weightedRootEnergy ξ (fun _ => 1))) := by ring
      _ ≤ ENNReal.ofReal R*(ENNReal.ofReal R⁻¹*sampledLineDeficit p k ψ+ENNReal.ofReal b) := by gcongr
      _ = _ := by rw [mul_add,←mul_assoc,he,one_mul,←ENNReal.ofReal_mul hR.le]

end DiskScaling

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bd0e247d53f7dc9f5b3c7e3d87b170bc55760773/reductions/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H4.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.lean
-- Credit: bigdegenenergy
-- Source PR: https://github.com/lefttosolve2/open-math-agents/pull/388598
/-! Split the unit-root sampled contour bound at the disk-limit and bias estimates. -/
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
open Polynomial MeasureTheory Filter Set Finset Metric
open scoped ENNReal NNReal Topology BigOperators
noncomputable section

def H1 : Prop :=
  let E := fun (m : ℕ) (ξ : Fin m → ℂ) => (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
    ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖))
  let D := fun (m : ℕ) (G : ℂ[X]) (k : ℕ) (ψ : ℝ) => (2:ℝ≥0∞)⁻¹ * (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      (m:ℝ≥0∞) -
        (({x : ℝ | (Complex.exp (-(((ψ-(k:ℝ)*θ:ℝ):ℂ)*Complex.I)) *
          G.eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im = 0}.encard : ℝ≥0∞)))
  let S := fun (k : ℕ) (v : ℝ) => (∑ j ∈ Finset.range k, |Real.sin ((v+(j:ℝ)*Real.pi)/(k:ℝ))|)/(k:ℝ)
  let B := fun (q : ℂ[X]) (k : ℕ) (ψ T : ℝ) => (1/2:ℝ) * (∫ z in Metric.closedBall (0:ℂ) T, ‖q.derivative.eval z/q.eval z‖ * (S k (ψ-(q.eval z).arg+(k:ℝ)*(q.derivative.eval z/q.eval z).arg)-2/Real.pi))
  ∀ (m k : ℕ), 2 ≤ m → 0 < k → ∀ q : ℂ[X], q.Monic → q.natDegree=m → q.coeff (m-1)=0 →
      ∀ ξ : Fin m → ℂ, (List.ofFn ξ : Multiset ℂ)=q.roots → (∀ i, ‖ξ i‖ ≤ 1) → ∀ ψ : ℝ,
        ∀ K : ℝ, (∀ T : ℝ, 2 ≤ T → B q k ψ T ≤ K) →
        E m ξ ≤ ENNReal.ofReal ((D m q k ψ).toReal + K) ∧ 0 ≤ (D m q k ψ).toReal + K

def H2 : Prop :=
  let E := fun (m : ℕ) (ξ : Fin m → ℂ) => (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
    ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖))
  let S := fun (k : ℕ) (v : ℝ) => (∑ j ∈ Finset.range k, |Real.sin ((v+(j:ℝ)*Real.pi)/(k:ℝ))|)/(k:ℝ)
  let B := fun (q : ℂ[X]) (k : ℕ) (ψ T : ℝ) => (1/2:ℝ) * (∫ z in Metric.closedBall (0:ℂ) T, ‖q.derivative.eval z/q.eval z‖ * (S k (ψ-(q.eval z).arg+(k:ℝ)*(q.derivative.eval z/q.eval z).arg)-2/Real.pi))
  ∀ k : ℕ, 2 ≤ k → k ≤ 8 →
      let sample : Array ℚ := #[0, 0, 51867037741667/10000000000000, 197371478102009/100000000000000, 97929993639681/100000000000000, 11040613606417/20000000000000, 4172277416171/12500000000000, 10478634696773/50000000000000, 2669106557379/20000000000000]
      let gain : Array ℚ := #[0, 0, 138832971/125000000, 523596541/500000000, 1026171387/1000000000, 50832027/50000000, 505757547/500000000, 1008442061/1000000000, 1006454531/1000000000]
      ∀ q : ℂ[X], q.Monic → q.natDegree=13-k → q.coeff (13-k-1)=0 →
      ∀ ξ : Fin (13-k) → ℂ, (List.ofFn ξ : Multiset ℂ)=q.roots →
        (∀ i, ‖ξ i‖ ≤ 1) → ∀ ψ : ℝ, ∀ T : ℝ, 2 ≤ T →
        B q k ψ T ≤ ((sample[k]?.getD 0:ℚ):ℝ) - (((gain[k]?.getD 0:ℚ):ℝ)-1)*(E (13-k) ξ).toReal

theorem main : H1 → H2 → DerivativeRadius.OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro hb he
  dsimp only [DerivativeRadius.OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2]
  intro k hk hkn q hq hd hc ξ hξ hunit ψ
  let sample : Array ℚ := #[0, 0, 51867037741667/10000000000000, 197371478102009/100000000000000, 97929993639681/100000000000000, 11040613606417/20000000000000, 4172277416171/12500000000000, 10478634696773/50000000000000, 2669106557379/20000000000000]
  let gain : Array ℚ := #[0, 0, 138832971/125000000, 523596541/500000000, 1026171387/1000000000, 50832027/50000000, 505757547/500000000, 1008442061/1000000000, 1006454531/1000000000]
  let E := fun (m : ℕ) (ξ : Fin m → ℂ) => (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
    ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖))
  let D := fun (m : ℕ) (G : ℂ[X]) (k : ℕ) (ψ : ℝ) => (2:ℝ≥0∞)⁻¹ * (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      (m:ℝ≥0∞) -
        (({x : ℝ | (Complex.exp (-(((ψ-(k:ℝ)*θ:ℝ):ℂ)*Complex.I)) *
          G.eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im = 0}.encard : ℝ≥0∞)))
  let A := ((gain[k]?.getD 0 : ℚ):ℝ)
  let B := ((sample[k]?.getD 0 : ℚ):ℝ)
  have hA : 0 ≤ A := by dsimp only [A, gain]; interval_cases k <;> norm_num
  have hB : 0 ≤ B := by dsimp only [B, sample]; interval_cases k <;> norm_num
  let U := E (13-k) ξ
  let V := D (13-k) q k ψ
  let K := B - (A-1)*U.toReal
  obtain ⟨hU,hnon⟩ := hb (13-k) k (by omega) (by omega) q hq hd hc ξ hξ hunit ψ K
    (he k hk hkn q hq hd hc ξ hξ hunit ψ)
  change U ≤ ENNReal.ofReal (V.toReal+K) at hU
  change 0 ≤ V.toReal+K at hnon
  have hfin : U ≠ ⊤ := ne_of_lt (hU.trans_lt ENNReal.ofReal_lt_top)
  have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top hU
  rw [ENNReal.toReal_ofReal hnon] at hu
  have hr : A * U.toReal ≤ V.toReal+B := by dsimp only [K] at hu; linarith
  change ENNReal.ofReal A * U ≤ V + ENNReal.ofReal B
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul hA]
  calc _ ≤ ENNReal.ofReal (V.toReal+B) := ENNReal.ofReal_le_ofReal hr
       _ = ENNReal.ofReal V.toReal + ENNReal.ofReal B := ENNReal.ofReal_add ENNReal.toReal_nonneg hB
       _ ≤ _ := add_le_add_left ENNReal.ofReal_toReal_le _
end
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bd0e247d53f7dc9f5b3c7e3d87b170bc55760773/proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H4.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.lean
-- Credit: tsik2011-dev
-- Source PR: https://github.com/lefttosolve2/open-math-agents/pull/389999
namespace RotatingLevelCurves

-- Agent: codex
-- Model: gpt-6.2-astra
-- Composed from the merged reduction and its child proofs.
/-! Split the unit-root sampled contour bound at the disk-limit and bias estimates. -/
-- Golf: new short proof. Area formula with multiplicity for the rotating level curves, branch counting outside a disc, and monotonicity between sublevel sets and discs.

open Real renaming pi→za,sin→zd,sin_eq_zero_iff→zl,pi_pos→zw,sin_add_pi→zD,dist_eq→zH,volume_Ioc→zI,volume_Icc→zY,norm_eq_abs→z2
open ENNReal renaming ofReal→zb,ofReal_add→zg,ofReal_mul→zo,ofReal_le_ofReal→zq,ofReal_toReal→zA,ofReal_sum_of_nonneg→zC,ofReal_le_ofReal_iff→zL,tsum_le_tsum→zM,tsum_eq_zero→zW,ofReal_natCast→z4,add_ne_top→z5,sum_le_tsum→z7,eq_top_of_forall_nnreal_le→z8,coe_le_coe→z9,tsum_mul_left→ya,rpow_one→yb,ofReal_eq_zero→yj,coe_one→yx,natCast_ne_top→yK,add_le_add_iff_right→yL,add_le_add_iff_left→yM,toReal_mul→yN,toReal_inv→yO,toReal_ofNat→yP,toReal_nonneg→yU,inv_mul_le_iff→yV,continuous_ofReal→yW
open Complex renaming exp→zc,exp_add→zi,norm_exp_ofReal_mul_I→zj,slitPlane→zk,exp_ofReal_mul_I_im→zn,isOpen_slitPlane→zt,ofReal_add→zu,im_ofReal_mul→zv,measurableEquivRealProd→zx,ofReal_pow→zE,exp_ne_zero→zG,imCLM→zO,ofRealCLM→zP,log_im→zQ,volume_preserving_equiv_real_prod→zR,norm_mul_exp_arg_mul_I→zU,re_add_im→zX,norm_of_nonneg→z1,basisOneI→ye,coe_basisOneI→yf,coe_basisOneI_repr→yg,log→yh,exp_ofReal_mul_I_re→yi,sq_norm→yk,normSq_apply→yl,measurable_arg→ym,re→yn,ext_iff→yo,measurableEquivRealProd_symm_apply→yp,mem_slitPlane_iff_arg→yq,continuous_im→yr,im→ys,im_sum→yt,im_mul_ofReal→yv,one_cpow→yy,differentiableOn_dslope→yz,cpow_nat_inv_pow→yA,abs_im_le_norm→yB,ofReal_neg→yC,sub_im→yD,exp_nat_mul→yE,exp_eq_exp_iff_exists_int→yF,ofReal_inj→yG,ofReal_ne_zero→yH,ofReal_sub→yI,norm_real→yJ,lintegral_comp_polarCoord_symm→yQ,polarCoord→yR,norm_polarCoord_symm→yS
open Metric renaming closedBall→ze,ball→zm,isClosed_closedBall→zp,mem_closedBall→zJ,mem_ball→zN
open Finset renaming range→zf,sum_congr→zh,sum_le_sum→zs,sum_add_distrib→zK,sum_range_succ→zS,sum_range_succ'→zT,mul_sum→zV,sum_le_card_nsmul→z3
open Function renaming comp→zy,onFun→yc,invFunOn→yw,comp_apply→yT
open TopologicalSpace renaming denseSeq→zB,denseRange_denseSeq→z6
open ENat renaming toENNReal_le→zF,toENNReal_add→zZ
open MeasureTheory Set Filter
namespace A
open Polynomial
noncomputable section
section
variable {X Y:Type*} [MetricSpace X] [SecondCountableTopology X] [Nonempty X] [MeasurableSpace X] [BorelSpace X] [MetricSpace Y] [Nonempty Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] {A C:Set X} {f:X→Y}
def N (A:Set X) (f:X→Y) (h:Y):ENNReal:=({z|z∈A∧f z=h}.encard:ENat)
lemma s1 (h:IsSigmaCompact A) (c:IsClosed C):IsSigmaCompact (A∩C):=by
  obtain ⟨K,k,rfl⟩:=h
  exact ⟨fun n=>K n∩C,fun n=>(k n).inter_right c,(iUnion_inter _ _).symm⟩
lemma s2 (h:IsSigmaCompact A) (c:IsOpen C):IsSigmaCompact (A∩C):=by
  obtain ⟨F,f,-,e,-⟩:=c.exists_iUnion_isClosed
  rw [←e,inter_iUnion]
  exact isSigmaCompact_iUnion _ fun n=>s1 h (f n)
lemma s3 {V:ℕ→Set X} (h:IsSigmaCompact A) (v:∀i,IsOpen (V i)) (i):IsSigmaCompact (A∩disjointed V i):=by
  rw [disjointed_eq_inter_compl,←inter_assoc]
  exact s1 (s2 h (v i)) (isClosed_biInter fun j _=>(v j).isClosed_compl)
def D (X) [MetricSpace X] [SecondCountableTopology X] [Nonempty X] (m:ℕ):ℕ→Set X:=disjointed fun i=>zm (zB X i) (1/(m+1))
lemma sm (h:IsSigmaCompact A):MeasurableSet A:=by
  obtain ⟨K,k,rfl⟩:=h
  exact .iUnion fun n=>(k n).measurableSet
lemma N1 (h:IsSigmaCompact A) (c:Continuous f) (x):N A f x=Measure.count (A∩f⁻¹'{x}):=(Measure.count_apply ((sm h).inter ((isClosed_singleton.preimage c).measurableSet))).symm
lemma N2 {V:ℕ→Set X} (h:IsSigmaCompact A) (v:∀i,IsOpen (V i)) (w:A⊆⋃i,V i) (c:Continuous f) (x):N A f x=∑' i,N (A∩disjointed V i) f x:=by
  simp only [N1 h c,N1 (s3 h v _) c]
  rw [←measure_iUnion]
  · congr 1
    rw [←iUnion_inter,←inter_iUnion,iUnion_disjointed,inter_eq_self_of_subset_left w]
  · exact fun i j e=>(disjoint_disjointed V e).mono (fun _ h=>h.1.2) fun _ h=>h.1.2
  · exact fun i=>(sm (s3 h v i)).inter ((isClosed_singleton.preimage c).measurableSet)
lemma Db (m i):IsOpen (zm (zB X i) (1/((m:ℝ)+1))):=Metric.isOpen_ball
lemma Dc (m:ℕ):⋃i,zm (zB X i) (1/((m:ℝ)+1))=univ:=by
  refine eq_univ_of_forall fun z=>mem_iUnion.2 ?_
  obtain ⟨i,h⟩:=(z6 X).exists_dist_lt z (Nat.one_div_pos_of_nat (n:=m))
  exact ⟨i,h⟩
lemma s5 (h:IsSigmaCompact A) (m i):IsSigmaCompact (A∩D X m i):=s3 h (Db m) i
lemma H2 {V:ℕ→Set X} (h:IsSigmaCompact A) (v:∀i,IsOpen (V i)) (w:A⊆⋃i,V i):μH[1] A=∑' i,μH[1] (A∩disjointed V i):=by
  rw [←measure_iUnion (fun i j e=>(disjoint_disjointed V e).mono (fun _ h=>h.2) fun _ h=>h.2) fun i=>sm (s3 h v i),←inter_iUnion,iUnion_disjointed,inter_eq_self_of_subset_left w]
def c (A:Set X) (f:X→Y) (m:ℕ) (h:Y):ENNReal:=∑' i,(f '' (A∩D X m i)).indicator 1 h
lemma o1 {z} (b:z∈A):1≤N A f (f z):=by
  have:=one_le_encard_iff_nonempty.2 (⟨z,b,rfl⟩:{x|x∈A∧f x=f z}.Nonempty)
  rw [N]
  exact_mod_cast this
lemma cN (a:IsSigmaCompact A) (k:Continuous f) (m h):c A f m h≤N A f h:=by
  rw [c,N2 a (Db m) ((subset_univ _).trans_eq (Dc m).symm) k]
  refine zM fun i=>indicator_apply_le ?_
  rintro ⟨z,b,rfl⟩
  exact o1 b
lemma Nc (A:Set X) (f:X→Y) (h):N A f h≤liminf (fun m=>c A f m h) atTop:=by
  have k (n:ℕ) (e:(n:ENat)≤{z|z∈A∧f z=h}.encard):(n:ENNReal)≤liminf (fun m=>c A f m h) atTop:=by
    obtain ⟨t,s,q⟩:=exists_subset_encard_eq e
    lift t to Finset X using finite_of_encard_eq_coe q
    rw [encard_coe_eq_coe_finsetCard,Nat.cast_inj] at q
    subst q
    have:∀ᶠm:ℕ in atTop,∀x∈t,∀y∈t,x≠y→2/((m:ℝ)+1)<dist x y:=by
      simp only [Finset.eventually_all]
      intro x _ y _
      by_cases o:x=y
      · simp [o]
      · have:=(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul 2
        rw [mul_zero] at this
        filter_upwards [this.eventually_lt_const (dist_pos.2 o)] with n p _
        rwa [mul_one_div] at p
    refine le_liminf_of_le (by isBoundedDefault) (this.mono fun m g=>?_)
    have j (x:X):∃i,x∈D X m i:=mem_iUnion.1 (by rw [D,iUnion_disjointed,Dc];trivial)
    choose j J using j
    have I:InjOn j t:=fun x a y b e=>by
      by_contra o
      have u:=disjointed_subset _ _ (J x)
      have v:=disjointed_subset _ _ (J y)
      rw [←e] at v
      have:=(g x a y b o).trans_le ((dist_triangle_right _ _ _).trans (add_le_add (zN.1 u).le (zN.1 v).le))
      ring_nf at this
      exact this.false
    rw [←Finset.card_image_of_injOn I,Finset.card_eq_sum_ones,Nat.cast_sum]
    refine (zs fun i a=>?_).trans (z7 _)
    obtain ⟨x,b,rfl⟩:=Finset.mem_image.1 a
    rw [indicator_of_mem (show h∈f '' (A∩D X m (j x)) from ⟨x,⟨(s b).1,J x⟩,(s b).2⟩)]
    simp
  rw [N]
  generalize {z|z∈A∧f z=h}.encard=e at *
  induction e with
  | top=>
    refine (z8 fun r=>?_).ge
    exact (z9.2 (Nat.le_ceil r)).trans (by simpa using k ⌈r⌉₊ le_top)
  | coe n=>exact k n le_rfl
lemma cm (a:IsSigmaCompact A) (k:Continuous f) (m):Measurable (c A f m):=.tsum fun i=>measurable_one.indicator (sm ((s5 a m i).image k))
lemma Ml (a:IsSigmaCompact A) (k:Continuous f):Measurable (N A f):=by
  convert Measurable.liminf (cm a k) using 2 with x
  refine (Nc A f _).antisymm ?_
  exact (liminf_le_liminf (.of_forall fun m=>cN a k m _)).trans_eq (liminf_const _)
lemma ei {f:X→ℝ} (a:IsSigmaCompact A) (k:Continuous f) {K:NNReal} (l:LipschitzOnWith K f A):∫⁻x,N A f x≤K*μH[1] A:=by
  refine (lintegral_mono (Nc A f)).trans ((lintegral_liminf_le (cm a k)).trans ?_)
  refine (liminf_le_liminf (.of_forall fun m=>?_)).trans_eq (liminf_const _)
  simp only [c]
  have s i:=sm ((s5 a m i).image k)
  rw [lintegral_tsum fun i=>(measurable_one.indicator (s i)).aemeasurable,H2 a (Db m) ((subset_univ _).trans_eq (Dc m).symm),←ya]
  refine zM fun i=>?_
  refine (lintegral_indicator_one (s i)).trans_le ?_
  rw [←hausdorffMeasure_real]
  have:=(l.mono (inter_subset_left:A∩D X m i⊆A)).hausdorffMeasure_image_le (d:=1) zero_le_one
  rwa [yb] at this
end
def p (θ:ℝ) (z:ℂ):ℝ:=(zc (-(θ:ℂ)*Complex.I)*z).im
lemma pc:Continuous fun x:ℝ× ℂ=>p x.1 x.2:=by unfold p;fun_prop
lemma pd (θ):Continuous (p θ):=pc.comp (by fun_prop:Continuous fun z:ℂ=>(θ,z))
lemma eu {X ι:Type*} [Countable ι] {A:ι→Set X} (h:Pairwise (yc Disjoint A)):((⋃i,A i).encard:ENNReal)=∑' i,((A i).encard:ENNReal):=by
  let:MeasurableSpace X:=⊤
  have k:∀B:Set X,(B.encard:ENNReal)=Measure.count B:=fun B=>(Measure.count_apply MeasurableSpace.measurableSet_top).symm
  simp only [k]
  exact measure_iUnion h fun _=>MeasurableSpace.measurableSet_top
lemma am {s:Set ℂ} (hs:MeasurableSet s) {f:ℂ→ℂ} {D:ℂ→ℝ} (m:Measurable D) (h:∀z∈s,∃A:ℂ→L[ℝ] ℂ,A.det=D z∧HasFDerivAt f A z):AEMeasurable (N s f)∧∫⁻y,N s f y=∫⁻z in s,zb |D z|:=by
  classical
  choose! f' o h using h
  let u:=s∩{z|D z≠0}
  have us:u⊆s:=inter_subset_left
  have hu:MeasurableSet u:=hs.inter (m (measurableSet_singleton 0).compl)
  have h1:∀z∈u,HasFDerivWithinAt f (f' z) u z:=fun z k=>(h z k.1).hasFDerivWithinAt
  let r:(ℂ→L[ℝ] ℂ)→NNReal:=fun A=>if h:A.det≠0 then ‖((A.toContinuousLinearEquivOfDetNeZero h).symm:ℂ→L[ℝ] ℂ)‖₊⁻¹/2 else 1
  have r0:∀A,r A≠0:=fun A=>by
    by_cases h:A.det≠0
    · have:=(A.toContinuousLinearEquivOfDetNeZero h).nnnorm_symm_pos
      simp only [r,dif_pos h];exact (half_pos (inv_pos.2 this)).ne'
    · simp only [r,dif_neg h];exact one_ne_zero
  obtain ⟨t,A,td,tm,tu,ta,tb⟩:=exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f u f' h1 r r0
  have i:∀n,InjOn f (u∩t n):=fun n=>by
    rcases u.eq_empty_or_nonempty with e|e
    · simp [e]
    obtain ⟨y,yu,e⟩:=tb e n
    have d:(A n).det≠0:=by rw [e,o _ yu.1];exact yu.2
    have a:=ta n
    simp only [r,dif_pos d] at a
    exact ApproximatesLinearOn.injOn (f':=(A n).toContinuousLinearEquivOfDetNeZero d) a (.inr (half_lt_self (inv_pos.2 (ContinuousLinearEquiv.nnnorm_symm_pos _))))
  have im:∀n,MeasurableSet (f '' (u∩t n)):=fun n=>measurable_image_of_fderivWithin (hu.inter (tm n)) (fun z k=>(h1 z k.1).mono inter_subset_left) (i n)
  have e:∀y,N u f y=∑' n,(f '' (u∩t n)).indicator 1 y:=fun y=>by
    have k:∀n,(u∩t n∩f⁻¹'{y}).Subsingleton:=fun n a a' b b'=>i n a'.1 b'.1 (a'.2.trans b'.2.symm)
    have U:{z|z∈u∧f z=y}=⋃n,u∩t n∩f⁻¹'{y}:=by
      rw [←iUnion_inter,←inter_iUnion,inter_eq_self_of_subset_left tu];rfl
    rw [N,U,eu fun a b c=>(td c).mono (fun _ x=>x.1.2) fun _ x=>x.1.2]
    refine tsum_congr fun n=>?_
    rcases (k n).eq_empty_or_singleton with e|⟨x,e⟩
    · rw [e,indicator_of_notMem,encard_empty];simp
      rintro ⟨z,a,b⟩
      exact e.le ⟨a,b⟩
    · have:x∈u∩t n∩f⁻¹'{y}:=e.ge rfl
      rw [e,encard_singleton,indicator_of_mem (show y∈f '' (u∩t n) from ⟨x,this.1,this.2⟩)];simp
  have z:volume (f '' (s∩{z|D z=0}))=0:=addHaar_image_eq_zero_of_det_fderivWithin_eq_zero _ (fun z k=>(h z k.1).hasFDerivWithinAt) fun z k=>(o z k.1).trans k.2
  have E:N s f=ᵐ[volume] N u f:=(measure_eq_zero_iff_ae_notMem.1 z).mono fun y k=>by
        rw [N,N]
        congr 3 with x
        exact ⟨fun a=>⟨⟨a.1,fun e=>k ⟨x,⟨a.1,e⟩,a.2⟩⟩,a.2⟩,fun a=>⟨a.1.1,a.2⟩⟩
  refine ⟨(by rw [funext e];exact .tsum fun n=>measurable_one.indicator (im n):Measurable (N u f)).aemeasurable.congr E.symm,?_⟩
  rw [lintegral_congr_ae E]
  calc _=∑' n,∫⁻z in u∩t n,zb |(f' z).det|:=by
        simp only [e]
        rw [lintegral_tsum fun n=>(measurable_one.indicator (im n)).aemeasurable]
        refine tsum_congr fun n=>?_
        rw [lintegral_indicator_one (im n),lintegral_abs_det_fderiv_eq_addHaar_image _ (hu.inter (tm n)) (fun z k=>(h1 z k.1).mono inter_subset_left) (i n)]
    _=∫⁻z in u,zb |D z|:=by
      rw [←lintegral_iUnion (fun n=>hu.inter (tm n)) fun a b c=>(td c).mono inter_subset_right inter_subset_right,←inter_iUnion,inter_eq_self_of_subset_left tu]
      exact setLIntegral_congr_fun hu fun z k=>by rw [o z k.1]
    _=_:=by
      rw [←lintegral_indicator hu,←lintegral_indicator hs]
      congr 1 with z
      by_cases a:z∈s <;> by_cases b:D z=0 <;> simp [u,indicator,a,b]
lemma dt (A:ℂ→L[ℝ] ℂ):A.det=(A 1).re*(A Complex.I).im-(A Complex.I).re*(A 1).im:=by
  rw [ContinuousLinearMap.det,←LinearMap.det_toMatrix ye,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,yf,yg]
lemma fj {q:ℂ[X]} {z:ℂ} (h:q.eval z∈zk) (k c:ℝ):∃A:ℂ→L[ℝ] ℂ,A.det=-((q.derivative.eval z/q.eval z)*zc (((c-(q.eval z).arg)/k:ℝ)*Complex.I)).im/k∧HasFDerivAt (fun z:ℂ=>(((c-(q.eval z).arg)/k:ℝ):ℂ)+(p ((c-(q.eval z).arg)/k) z:ℝ)*Complex.I) A z:=by
  have a:=((q.hasDerivAt z).clog h).hasFDerivAt.restrictScalars ℝ
  have b:=((zO.hasFDerivAt.comp z a).const_sub c).mul_const k⁻¹
  have e:=(zP.hasFDerivAt.comp z b)
  have g:=(((e.neg.mul_const Complex.I).cexp).mul (hasFDerivAt_id z))
  have g:=(zP.hasFDerivAt.comp z (zO.hasFDerivAt.comp z g)).mul_const Complex.I
  refine ⟨_,?_,(e.add g).congr_of_eventuallyEq (.of_forall fun w=>?_)⟩
  · rw [dt]
    simp
    obtain ⟨x,Y⟩:∃x,x=(c-(q.eval z).arg)/k:=⟨_,rfl⟩
    have h1:zc (-((c-(yh (q.eval z)).im)*(k:ℂ)⁻¹*Complex.I))=zc ((-x:ℝ)*Complex.I):=by rw [Y,zQ];push_cast;ring_nf
    have h2:zc ((c-(q.eval z).arg)/k*Complex.I)=zc (x*Complex.I):=by rw [Y];push_cast;rfl
    rw [h1,h2]
    simp only [yi,zn,Real.cos_neg,Real.sin_neg]
    ring
  · simp [p,zQ,div_eq_mul_inv]
lemma cn {q:ℂ[X]} (n0:q.natDegree≠0):∀ᵐz:ℂ,q.eval z∈zk:=by
  have m:MeasurableSet {z|q.eval z∉zk}:=(zt.preimage q.continuous).measurableSet.compl
  have Z:volume (zk)ᶜ=0:=by
    have:=(zR.symm).measure_preimage (zt.measurableSet.compl.nullMeasurableSet)
    rw [←this]
    exact measure_mono_null (t:=polarCoord.sourceᶜ) (fun x h k=>h (by simpa [polarCoord,zk] using k)) (ae_eq_univ.1 polarCoord_source_ae_eq_univ)
  have:=(am m (f:=fun z=>q.eval z) (D:=fun z=>‖q.derivative.eval z‖^2) (q.derivative.continuous.norm.pow 2).measurable fun z _=>⟨_,?_,(q.hasDerivAt z).hasFDerivAt.restrictScalars ℝ⟩).2
  · rw [lintegral_congr_ae (g:=0) ((measure_eq_zero_iff_ae_notMem.1 Z).mono fun y k=>?_),lintegral_zero_fun,eq_comm,setLIntegral_eq_zero_iff m (by fun_prop)] at this
    · have f:=(measure_eq_zero_iff_ae_notMem.1 ((q.derivative.rootSet_finite ℂ).measure_zero volume))
      filter_upwards [this,f] with z a b
      by_contra h
      have:=a h
      simp only [yj,abs_nonpos_iff,sq_eq_zero_iff,norm_eq_zero] at this
      exact b ((mem_rootSet.2 ⟨fun e=>n0 (derivative_eq_zero.1 e),by simpa using this⟩))
    · rw [N,show {z|z∈{z|q.eval z∉zk}∧q.eval z=y}=∅ from eq_empty_of_forall_notMem fun x h=>k (h.2▸h.1)]
      simp
  · rw [dt,yk,yl];simp
lemma wi {f:ℤ→ENNReal} {k:ℕ} (h:∀j,f (j+k)=f j) (J:ℤ):∑j∈Finset.Ico J (J+k),f j=∑i∈zf k,f i:=by
  have a:∀J:ℤ,∑j∈Finset.Ico J (J+k),f j=∑i∈zf k,f (J+i):=fun J=>by
    rw [Int.Ico_eq_finset_map,Finset.sum_map]
    simp
  have b:∀J:ℤ,∑i∈zf k,f (J+1+i)=∑i∈zf k,f (J+i):=fun J=>by
    cases k with
    | zero=>rfl
    | succ k=>
      rw [zS,zT,Nat.cast_zero,add_zero,←h J]
      push_cast
      simp only [add_assoc,add_comm (1:ℤ)]
  rw [a]
  induction J using Int.induction_on with
  | zero=>simp
  | succ i h=>rw [b,h]
  | pred i h=>rw [←h,←b (-i-1),sub_add_cancel]
lemma hi (x:ℝ) (w:ℂ):(zc (x*Complex.I)*w).im=‖w‖*zd (x+w.arg):=by
  nth_rw 1 [←zU w]
  rw [mul_left_comm,←zi,←add_mul,←zu,zv,zn]
def F (q:ℂ[X]) (k:ℕ) (ψ:ℝ) (z:ℂ):ℝ:=‖q.derivative.eval z/q.eval z‖*((∑j∈zf k,|zd ((ψ-(q.eval z).arg+k*(q.derivative.eval z/q.eval z).arg+j*za)/k)|)/k)
lemma af {q:ℂ[X]} (n0:q.natDegree≠0) {A:Set ℂ} (a:MeasurableSet A) {k:ℕ} (k0:0<k) (ψ:ℝ):AEMeasurable (fun θ=>∫⁻h,N (A∩{z|(zc ((k*θ-ψ:ℝ)*Complex.I)*q.eval z).im=0}) (p θ) h) (volume.restrict (Icc 0 za))∧∫⁻θ in Icc 0 za,∫⁻h,N (A∩{z|(zc ((k*θ-ψ:ℝ)*Complex.I)*q.eval z).im=0}) (p θ) h=∫⁻z in A,zb (F q k ψ z):=by
  have fs z:zb (F q k ψ z)=∑i∈zf k,zb (‖q.derivative.eval z/q.eval z‖*|zd ((ψ-(q.eval z).arg+k*(q.derivative.eval z/q.eval z).arg+i*za)/k)|/k):=by
    rw [←zC fun i _=>by positivity,F,←Finset.sum_div,←zV,mul_div_assoc]
  simp only [fs,←restrict_Ico_eq_restrict_Icc]
  have p0:=zw
  have K:(0:ℝ)<k:=by exact_mod_cast k0
  let t:ℤ→ℂ→ℝ:=fun j z=>(ψ+j*za-(q.eval z).arg)/k
  let Φ:ℤ→ℂ→ℂ:=fun j z=>(t j z:ℂ)+(p (t j z) z:ℝ)*Complex.I
  let V:=A∩{z|q.eval z∈zk}
  have mV:MeasurableSet V:=a.inter (zt.preimage q.continuous).measurableSet
  have mt:∀j,Measurable (t j):=fun j=>((measurable_const.sub (ym.comp q.continuous.measurable)).div_const _)
  let B:ℤ→Set ℂ:=fun j=>V∩{z|t j z∈Ico 0 za}
  have mB:∀j,MeasurableSet (B j):=fun j=>mV.inter (mt j measurableSet_Ico)
  let D:ℤ→ℂ→ℝ:=fun j z=>-((q.derivative.eval z/q.eval z)*zc (t j z*Complex.I)).im/k
  have M:∀j,_:=fun j=>am (mB j) (f:=Φ j) (D:=D j) (by
    have:=mt j
    have:=q.continuous.measurable
    have:=q.derivative.continuous.measurable
    fun_prop) fun z h=>fj h.1.2 k _
  have MF:AEMeasurable fun w=>∑' j,N (B j) (Φ j) w:=.tsum fun j=>(M j).1
  have e1:∫⁻w,∑' j,N (B j) (Φ j) w=∫⁻z in A,∑i∈zf k,zb (‖q.derivative.eval z/q.eval z‖*|zd ((ψ-(q.eval z).arg+k*(q.derivative.eval z/q.eval z).arg+i*za)/k)|/k):=by
    rw [lintegral_tsum fun j=>(M j).1]
    simp only [(M _).2,←lintegral_indicator (mB _)]
    rw [←lintegral_tsum fun j=>(Measurable.indicator (by
      have:=mt j
      have:=q.continuous.measurable
      have:=q.derivative.continuous.measurable
      fun_prop) (mB j)).aemeasurable,←lintegral_indicator a]
    refine lintegral_congr_ae ((cn n0).mono fun z o=>?_)
    dsimp only
    by_cases h:z∈A
    swap
    · rw [indicator_of_notMem h]
      exact zW.2 fun j=>indicator_of_notMem (fun x=>h x.1.1) _
    rw [indicator_of_mem h]
    set J:=⌈((q.eval z).arg-ψ)/za⌉
    have b:∀j,z∈B j↔j∈Finset.Ico J (J+k):=fun j=>by
      rw [Finset.mem_Ico,Int.ceil_le,←sub_lt_iff_lt_add,Int.lt_ceil,div_le_iff₀ p0,lt_div_iff₀ p0]
      push_cast
      constructor
      · rintro ⟨-,x,y⟩
        rw [le_div_iff₀ K] at x
        rw [div_lt_iff₀ K] at y
        constructor <;> linarith
      · rintro ⟨x,y⟩
        refine ⟨⟨h,o⟩,?_,?_⟩
        · rw [le_div_iff₀ K];linarith
        · rw [div_lt_iff₀ K];linarith
    have w:=wi (k:=k) (f:=fun i=>zb (‖q.derivative.eval z/q.eval z‖*|zd ((ψ-(q.eval z).arg+k*(q.derivative.eval z/q.eval z).arg+i*za)/k)|/k)) (J:=J) fun j=>by
      push_cast
      rw [show ∀x:ℝ,(x+(j+k)*za)/k=(x+j*za)/k+za from fun x=>by field_simp;ring,zD,abs_neg]
    simp only [Int.cast_natCast] at w
    rw [tsum_eq_sum (s:=Finset.Ico J (J+k)) fun j x=>indicator_of_notMem (fun y=>x ((b j).1 y)) _,←w]
    refine zh rfl fun j x=>?_
    rw [indicator_of_mem ((b j).2 x)]
    simp only [D]
    rw [mul_comm (_/_),hi,neg_div,abs_neg,abs_div,abs_mul,abs_norm,abs_of_pos K]
    congr 5
    simp only [t]
    field_simp;ring
  rw [←e1]
  have vp:=zR.symm
  have mf:AEMeasurable (fun x:ℝ×ℝ=>∑' j,N (B j) (Φ j) (zx.symm x)) (volume.prod volume):=MF.comp_quasiMeasurePreserving vp.quasiMeasurePreserving
  rw [←vp.lintegral_comp_emb zx.symm.measurableEmbedding,Measure.volume_eq_prod,lintegral_prod _ mf,←lintegral_indicator measurableSet_Ico,←aemeasurable_indicator_iff measurableSet_Ico]
  have ae:∀ᵐθ:ℝ,zd (k*θ-ψ)≠0:=((countable_range fun m:ℤ=>(m*za+ψ)/k).ae_notMem volume).mono fun θ h o=>h (by
    obtain ⟨m,h⟩:=zl.1 o
    exact ⟨m,by simp only [h];field_simp;ring⟩)
  suffices E:_=ᵐ[volume] _ from ⟨mf.lintegral_prod_right'.congr E.symm,lintegral_congr_ae E⟩
  refine ae.mono fun θ o=>?_
  by_cases h:θ∈Ico 0 za
  swap
  · rw [indicator_of_notMem h,eq_comm]
    refine (lintegral_congr fun x=>zW.2 fun j=>?_).trans lintegral_zero
    rw [N,show {z|z∈B j∧Φ j z=zx.symm (θ,x)}=∅ from eq_empty_of_forall_notMem fun z o=>h (by
      have:=congrArg yn o.2
      simp [Φ] at this
      exact this▸o.1.2)]
    simp
  rw [indicator_of_mem h]
  refine lintegral_congr_ae ((((q.rootSet_finite ℂ).image (p θ)).countable.ae_notMem volume).mono fun h l=>?_)
  dsimp only
  have T:∀j z,Φ j z=zx.symm (θ,h)↔t j z=θ∧p θ z=h:=fun j z=>by
    rw [yo]
    simp only [Φ,yp]
    simp
    exact fun x=>by rw [x]
  have S:∀j z,t j z=θ↔k*θ-ψ+(q.eval z).arg=j*za:=fun j z=>by
    rw [div_eq_iff K.ne']
    constructor <;> intro <;> linarith
  simp only [N,T]
  rw [←eu fun i j ij=>disjoint_left.2 fun z x y=>ij (by
    have:=((S _ _).1 x.2.1).symm.trans ((S _ _).1 y.2.1)
    exact_mod_cast mul_right_cancel₀ p0.ne' this)]
  congr 2
  ext z
  simp only [mem_iUnion,mem_inter_iff,mem_ofPred_eq,hi,mul_eq_zero,norm_eq_zero,zl]
  constructor
  · rintro ⟨⟨x,y⟩,e⟩
    have z0:q.eval z≠0:=fun o=>l ⟨z,(mem_rootSet.2 ⟨fun e=>n0 (by simp [e]),by simpa using o⟩),e⟩
    obtain ⟨m,y⟩:=y.resolve_left z0
    have y':=(S m z).2 y.symm
    refine ⟨m,⟨⟨x,yq.2 ⟨fun l=>o ?_,z0⟩⟩,by change t m z∈Ico 0 za;rwa [y']⟩,y',e⟩
    refine zl.2 ⟨m-1,?_⟩
    push_cast
    rw [l] at y
    linarith
  · rintro ⟨m,⟨x,-⟩,y,e⟩
    exact ⟨⟨x.1,.inr ⟨m,((S _ _).1 y).symm⟩⟩,e⟩
def S (G:ℂ[X]) (r:ℝ):Set ℂ:={z|(G.eval z).im=0∧‖G.eval z‖≤r}
abbrev W (G:ℂ[X]):Set ℂ:={z|(G.eval z).im=0}
lemma Sc (G r):IsClosed (S G r):=(isClosed_eq (yr.comp G.continuous) continuous_const).inter (isClosed_le G.continuous.norm continuous_const)
lemma cv {A:Set ℂ} (a:IsClosed A):IsSigmaCompact A:=isSigmaCompact_univ.of_isClosed_subset a (subset_univ _)
def J (P:ℂ[X]):ℝ[X]:=.ofFinsupp ⟨P.toFinsupp.coeff.mapRange ys (by simp)⟩
lemma jc (P n):(J P).coeff n=(P.coeff n).im:=rfl
lemma jd (P):(J P).natDegree≤P.natDegree:=natDegree_le_iff_coeff_eq_zero.2 fun n h=>by simp [jc,coeff_eq_zero_of_natDegree_lt h]
lemma je (P) (x:ℝ):(J P).eval x=(P.eval (x:ℂ)).im:=by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (jd P)),eval_eq_sum_range,yt]
  refine zh rfl fun i _=>?_
  rw [jc,←zE,yv]
lemma nk {G:ℂ[X]} {θ h:ℝ} {T:ℝ[X]} (e:T=J (taylor (h*Complex.I) (G.comp (C (zc (θ*Complex.I))*X)))) (T0:T≠0):N (W G) (p θ) h≤T.roots.card:=by
  have k:{z:ℂ|z∈(W G)∧p θ z=h}⊆(fun x:ℝ=>zc (θ*Complex.I)*(x+h*Complex.I)) '' T.roots.toFinset:=by
    rintro z ⟨a,b⟩
    have E:zc (θ*Complex.I)*((zc (-(θ:ℂ)*Complex.I)*z).re+h*Complex.I)=z:=by
      rw [←b,p,zX,←mul_assoc,←zi]
      simp
    refine ⟨_,?_,E⟩
    rw [Finset.mem_coe,Multiset.mem_toFinset,mem_roots T0,IsRoot,e,je,taylor_eval,eval_comp,eval_mul,eval_C,eval_X,E,a]
  have:=((encard_le_encard k).trans (encard_image_le _ _)).trans_eq (encard_coe_eq_coe_finsetCard _)
  rw [N]
  exact_mod_cast zF.2 (this.trans (Nat.cast_le.2 T.roots.toFinset_card_le))
lemma nb {G:ℂ[X]} {θ:ℝ} (H:(G.leadingCoeff*zc (θ*Complex.I)^G.natDegree).im≠0) (h:ℝ):N (W G) (p θ) h≤G.natDegree:=by
  set F:=G.comp (C (zc (θ*Complex.I))*X)
  set T:=J (taylor (h*Complex.I) F)
  have q:(C (zc (θ*Complex.I))*X).natDegree=1:=natDegree_C_mul_X _ (zG _)
  have d:F.natDegree=G.natDegree:=by rw [natDegree_comp,q,mul_one]
  have T0:T≠0:=fun o=>H (by
    have:=congrArg (coeff · G.natDegree) o
    simp only [T,jc,coeff_zero] at this
    rwa [←d,←natDegree_taylor F (h*Complex.I),coeff_natDegree,leadingCoeff_taylor,leadingCoeff_comp (by simp [q]),leadingCoeff_C_mul_X] at this)
  exact (nk rfl T0).trans (Nat.cast_le.2 (T.card_roots'.trans ((jd _).trans_eq ((natDegree_taylor _ _).trans d))))
def Q (σ R:ℝ):Set ℝ:={h|σ*(σ*R)<σ*h}
lemma r0 {c R:ℝ} {σ:ℝ} {d:ℝ→ℝ} (c0:0 < c) (R0:0 < R) (s0:0 < σ) (d1:∀s>R,|d s|≤c/s) (d2:∀s>R,∀t>R,|d s-d t|≤c*|1/s-1/t|):∃E:ℝ→ENNReal,Measurable E∧∫⁻h,E h≤zb (5*c/R)∧∀h,N (Ioi R) (fun s=>σ*s+d s) h≤(Q σ R).indicator 1 h+E h∧(Q σ R).indicator 1 h≤N (Ioi R) (fun s=>σ*s+d s) h+E h:=by
  obtain ⟨M,M1,M2,M3⟩:∃M,R≤M∧σ*(M-R)≤c/M∧c≤σ*M^2:=by
    rcases le_total c (σ*R^2) with h|h
    · exact ⟨R,le_rfl,by simp;positivity,h⟩
    · have q:=Real.sq_sqrt (div_pos c0 s0).le
      have l:R≤√(c/σ):=Real.le_sqrt_of_sq_le ((le_div_iff₀' s0).2 h)
      have e:c=σ*√(c/σ)^2:=by rw [q];field_simp
      refine ⟨_,l,?_,e.le⟩
      rw [le_div_iff₀ (R0.trans_le l)]
      nlinarith [mul_pos s0 R0,R0.trans_le l,mul_pos (mul_pos s0 R0) (R0.trans_le l)]
  have M0:=R0.trans_le M1
  set τ:ℝ→ℝ:=fun s=>σ*s-c/s
  set g:ℝ→ℝ:=fun s=>σ*s+d s
  have dv {s t:ℝ} (a:0 < s) (h:s≤t):|1/s-1/t|=1/s-1/t:=abs_of_nonneg (sub_nonneg.2 (one_div_le_one_div_of_le a h))
  have w {s t:ℝ} (a:R<s) (h:s≤t):|g s-g t|≤|τ s-τ t|:=by
    have:=abs_le.1 (d2 s a t (a.trans_le h))
    rw [dv (R0.trans a) h] at this
    have i:=mul_le_mul_of_nonneg_left h s0.le
    have j:τ s-τ t=σ*s-σ*t-c*(1/s-1/t):=by simp only [τ];ring
    have k:0≤c*(1/s-1/t):=mul_nonneg c0.le (sub_nonneg.2 (one_div_le_one_div_of_le (R0.trans a) h))
    rw [j,abs_of_nonpos (a:=_-c*_) (by linarith),abs_le]
    constructor<;>simp only [g]<;>linarith [this.1,this.2]
  have τm:StrictMonoOn τ (Ioi R):=fun s a t b h=>by
    have:=one_div_lt_one_div_of_lt (R0.trans a) h
    have:=mul_lt_mul_of_pos_left this c0
    simp only [mul_one_div] at this
    simp only [τ]
    linarith [mul_lt_mul_of_pos_left h s0]
  have gm:StrictMonoOn g (Ioi M):=fun s a t b h=>by
    have s1:=M0.trans a
    have t1:=M0.trans b
    have:=(abs_le.1 (d2 s (M1.trans_lt a) t (M1.trans_lt b))).2
    rw [dv s1 h.le,show c*(1/s-1/t)=c/(s*t)*(t-s) by field_simp] at this
    have k:c/(s*t)<σ:=by
      rw [div_lt_iff₀ (by positivity)]
      refine M3.trans_lt (mul_lt_mul_of_pos_left ?_ s0)
      rw [sq]
      exact mul_lt_mul'' a b M0.le M0.le
    have:=mul_lt_mul_of_pos_right k (sub_pos.2 h)
    simp only [g]
    linarith
  obtain ⟨L,l,le⟩:=LipschitzOnWith.extend_real (f:=g∘yw τ (Ioi R)) (s:=τ '' Ioi R) (K:=1) (by
    refine .of_dist_le_mul ?_
    rintro _ ⟨s,a,rfl⟩ _ ⟨t,b,rfl⟩
    simp only [zy,τm.injOn.leftInvOn_invFunOn a,τm.injOn.leftInvOn_invFunOn b,zH,NNReal.coe_one,one_mul]
    rcases le_total s t with h|h
    · exact w a h
    · rw [abs_sub_comm,abs_sub_comm (τ s)]
      exact w b h)
  have I:IsSigmaCompact (Icc (τ R) (τ M)):=isCompact_Icc.isSigmaCompact
  have m1:Measurable ((ze (σ*M) (c/M)).indicator (1:ℝ→ENNReal)):=measurable_one.indicator zp.measurableSet
  have m2:Measurable ((Ioc (σ*R) (σ*M)).indicator (1:ℝ→ENNReal)):=measurable_one.indicator measurableSet_Ioc
  have m3:=Ml I l.continuous
  refine ⟨fun h=>(ze (σ*M) (c/M)).indicator 1 h+(Ioc (σ*R) (σ*M)).indicator 1 h+N (Icc (τ R) (τ M)) L h,(m1.add m2).add m3,?_,fun h=>?_⟩
  · rw [lintegral_add_right _ m3,lintegral_add_right _ m2,lintegral_indicator_one zp.measurableSet,lintegral_indicator_one measurableSet_Ioc,Real.volume_closedBall,zI]
    have:=ei I l.continuous l.lipschitzOnWith
    rw [hausdorffMeasure_real,zY,yx,one_mul] at this
    refine (add_le_add_right this _).trans ?_
    have r:c/M≤c/R:=div_le_div_of_nonneg_left c0.le R0 M1
    have:=div_pos c0 M0
    have k:=mul_le_mul_of_nonneg_left M1 s0.le
    rw [←zg (by positivity) (by linarith),←zg (by linarith) (sub_nonneg.2 (by simp only [τ];linarith))]
    refine zq ?_
    simp only [τ]
    rw [mul_div_assoc]
    linarith
  have qi:h∈Q σ R↔σ*R<h:=mul_lt_mul_iff_right₀ s0
  have b {s} (a:M<s):|d s|≤c/M:=(d1 s (M1.trans_lt a)).trans (div_le_div_of_nonneg_left c0.le M0 a.le)
  constructor
  · have:N (Ioi R) g h≤N (Ioi M) g h+N (Icc (τ R) (τ M)) L h:=by
      have u:{s|s∈Ioi R∧g s=h}⊆{s|s∈Ioi M∧g s=h}∪{s|s∈Ioc R M∧g s=h}:=fun s a=>(lt_or_ge M s).imp (⟨·,a.2⟩) (⟨⟨a.1,·⟩,a.2⟩)
      have v:{s|s∈Ioc R M∧g s=h}.encard≤{s|s∈Icc (τ R) (τ M)∧L s=h}.encard:=by
        refine encard_le_encard_of_injOn (f:=τ) (fun s a=>⟨⟨?_,?_⟩,?_⟩) (τm.injOn.mono fun s a=>a.1.1)
        · have:=div_le_div_of_nonneg_left c0.le R0 a.1.1.le
          have:=mul_le_mul_of_nonneg_left a.1.1.le s0.le
          simp only [τ]
          linarith
        · have:=div_le_div_of_nonneg_left c0.le (R0.trans a.1.1) a.1.2
          have:=mul_le_mul_of_nonneg_left a.1.2 s0.le
          simp only [τ]
          linarith
        · rw [←le ⟨s,a.1.1,rfl⟩,zy,τm.injOn.leftInvOn_invFunOn a.1.1,a.2]
      have:=zF.2 ((encard_le_encard u).trans ((encard_union_le _ _).trans (add_le_add_right v _)))
      rwa [zZ] at this
    refine this.trans ?_
    rw [←add_assoc,←add_assoc]
    refine add_le_add_left ?_ _
    rcases {s|s∈Ioi M∧g s=h}.eq_empty_or_nonempty with e|⟨s,a,k⟩
    · rw [N,e]
      simp
    have o:N (Ioi M) g h≤1:=by
      have:{s|s∈Ioi M∧g s=h}.encard≤1:=encard_le_one_iff.2 fun s t a b=>gm.injOn a.1 b.1 (a.2.trans b.2.symm)
      rw [N]
      exact_mod_cast zF.2 this
    refine o.trans ?_
    by_cases q:σ*R<h
    · rw [indicator_of_mem (qi.2 q),Pi.one_apply,add_assoc]
      exact le_self_add
    · have:=mul_le_mul_of_nonneg_left M1 s0.le
      have:=mul_lt_mul_of_pos_left (show M<s from a) s0
      have:=abs_le.1 (b a)
      simp only [g] at k
      rw [indicator_of_mem (s:=ze (σ*M) (c/M)) (by
        rw [zJ,zH,abs_le]
        constructor<;>linarith),Pi.one_apply,add_right_comm]
      exact le_add_self
  · by_cases q:h∈Q σ R
    swap
    · simp [q]
    rw [indicator_of_mem q,Pi.one_apply]
    replace q:=qi.1 q
    beta_reduce
    rcases le_or_gt h (σ*M) with a|a
    · rw [indicator_of_mem (s:=Ioc (σ*R) (σ*M)) ⟨q,a⟩,Pi.one_apply]
      exact (le_add_self.trans le_self_add).trans le_add_self
    rcases le_or_gt h (σ*M+c/M) with a'|a'
    · rw [indicator_of_mem (s:=ze (σ*M) (c/M)) (by
        rw [zJ,zH,abs_le]
        constructor<;>linarith [div_pos c0 M0]),Pi.one_apply]
      exact ((le_self_add).trans le_self_add).trans le_add_self
    have x1:M<(h-c/M)/σ:=by rw [lt_div_iff₀' s0];linarith
    have x2:(h-c/M)/σ≤(h+c/M)/σ:=by gcongr;linarith [div_pos c0 M0]
    have co:ContinuousOn g (Icc ((h-c/M)/σ) ((h+c/M)/σ)):=by
      have:ContinuousOn (L∘τ) (Icc ((h-c/M)/σ) ((h+c/M)/σ)):=l.continuous.comp_continuousOn (by
        refine .sub (by fun_prop) (.div continuousOn_const continuousOn_id fun x a=>?_)
        exact ((M0.trans x1).trans_le a.1).ne')
      refine this.congr fun s a=>?_
      have:=(M1.trans_lt x1).trans_le a.1
      rw [zy,←le ⟨s,this,rfl⟩,zy,τm.injOn.leftInvOn_invFunOn this]
    have b1:=abs_le.1 (b x1)
    have b2:=abs_le.1 (b (x1.trans_le x2))
    obtain ⟨s,a,rfl⟩:=intermediate_value_Icc x2 co (show h∈_ from by
      simp only [g,mul_div_cancel₀ _ s0.ne']
      constructor<;>linarith)
    exact (o1 (f:=g) ((M1.trans_lt x1).trans_le a.1:s∈Ioi R)).trans le_self_add
lemma r1 {c R:ℝ} {σ:ℝ} {d:ℝ→ℝ} (c0:0 < c) (R0:0 < R) (s0:σ≠0) (d1:∀s>R,|d s|≤c/s) (d2:∀s>R,∀t>R,|d s-d t|≤c*|1/s-1/t|):∃E:ℝ→ENNReal,Measurable E∧∫⁻h,E h≤zb (5*c/R)∧∀h,N (Ioi R) (fun s=>σ*s+d s) h≤(Q σ R).indicator 1 h+E h∧(Q σ R).indicator 1 h≤N (Ioi R) (fun s=>σ*s+d s) h+E h:=by
  rcases s0.lt_or_gt with s0|s0
  · obtain ⟨E,m,i,k⟩:=r0 (d:=fun s=>-d s) c0 R0 (neg_pos.2 s0) (by simpa using d1) fun s a t b=>by
      rw [neg_sub_neg,abs_sub_comm]
      exact d2 s a t b
    refine ⟨fun h=>E (-h),m.comp measurable_neg,(lintegral_neg_eq_self E).trans_le i,fun h=>?_⟩
    have:=k (-h)
    rwa [show N (Ioi R) (fun s=>-σ*s+-d s) (-h)=N (Ioi R) (fun s=>σ*s+d s) h by
      simp only [N,neg_mul,←neg_add,neg_inj],show (Q (-σ) R).indicator (1:ℝ→ENNReal) (-h)=(Q σ R).indicator 1 h by
      simp [Q,indicator]
      congr] at this
  · exact r0 c0 R0 s0 d1 d2
lemma wx {G:ℂ[X]} (n0:G.natDegree≠0) (c1:G.coeff (G.natDegree-1)=0):∃e:ℂ→ℂ,∃K:NNReal,∃ρ>0,e 0=0∧LipschitzOnWith K e (zm 0 ρ)∧∀z≠0,G.eval z=G.leadingCoeff*(z+e z⁻¹)^G.natDegree:=by
  have b0:G.leadingCoeff≠0:=leadingCoeff_ne_zero.2 fun h=>n0 (by simp [h])
  set u:ℂ→ℂ:=fun z=>(G.reverse.eval z/G.leadingCoeff)^((G.natDegree:ℂ)⁻¹)
  have q0:G.reverse.eval 0/G.leadingCoeff=1:=by rw [←coeff_zero_eq_eval_zero,coeff_zero_reverse,div_self b0]
  have u0:u 0=1:=by simp only [u];rw [q0,yy]
  have ud:∀ᶠz in nhds 0,DifferentiableAt ℂ u z:=by
    have:ContinuousAt (fun z=>G.reverse.eval z/G.leadingCoeff) 0:=by fun_prop
    filter_upwards [this.eventually_mem (zt.mem_nhds (by rw [q0];simp))] with z h
    exact .cpow_const (by fun_prop) h
  have e0:dslope u 0 0=0:=by
    have:HasDerivAt (fun z=>G.reverse.eval z/G.leadingCoeff) 0 0:=by
      have:=(G.reverse.hasDerivAt 0).div_const G.leadingCoeff
      rwa [←coeff_zero_eq_eval_zero,coeff_derivative,zero_add,coeff_one_reverse,nextCoeff_of_natDegree_pos (by omega),c1,zero_mul,zero_div] at this
    have:=this.cpow_const (c:=(G.natDegree:ℂ)⁻¹) (.inl (by rw [q0];simp))
    rw [dslope_same,this.deriv,mul_zero]
  have:AnalyticAt ℂ (dslope u 0) 0:=((yz ud).2 fun z h=>DifferentiableAt.differentiableWithinAt h).analyticAt ud
  obtain ⟨K,t,h,l⟩:=(this.contDiffAt (n:=1)).exists_lipschitzOnWith
  obtain ⟨ρ,r,i⟩:=Metric.mem_nhds_iff.1 h
  refine ⟨_,K,ρ,r,e0,l.mono i,fun z hz=>?_⟩
  have:z+dslope u 0 z⁻¹=z*u z⁻¹:=by
    rw [dslope_of_ne _ (inv_ne_zero hz),slope_def_field,u0]
    field_simp
    ring
  rw [this,mul_pow,yA _ n0]
  have:=invertibleOfNonzero hz
  have:=eval₂_reverse_mul_pow (RingHom.id ℂ) z G
  rw [invOf_eq_inv] at this
  rw [eval,←this,eval]
  field_simp
lemma wy {e:ℂ→ℂ} {K:NNReal} {ρ:ℝ} (r:0<ρ) (e0:e 0=0) (l:LipschitzOnWith K e (zm 0 ρ)):∃r>0,(∀z:ℂ,r≤‖z‖→‖e z⁻¹‖≤K/‖z‖∧‖z‖≤2*‖z+e z⁻¹‖∧‖z+e z⁻¹‖≤2*‖z‖)∧(∀z w:ℂ,r≤‖z‖→ r≤‖w‖→‖e z⁻¹-e w⁻¹‖≤K/(‖z‖*‖w‖)*‖z-w‖∧‖z-w‖≤2*‖(z+e z⁻¹)-(w+e w⁻¹)‖)∧∀w:ℂ,2*r≤‖w‖→∃z,r≤‖z‖∧z+e z⁻¹=w:=by
  obtain ⟨r,r1,r2,r3⟩:∃r:ℝ,1≤r∧1/ρ<r∧2*K≤r:=⟨max 1 (max (1/ρ+1) (2*K)),by simp,by simp,by simp⟩
  have r0:=one_pos.trans_le r1
  have m {z:ℂ} (h:r≤‖z‖):z⁻¹∈zm 0 ρ:=by
    rw [mem_ball_zero_iff,norm_inv]
    exact inv_lt_of_inv_lt₀ ‹_› (by rw [←one_div];linarith)
  have a {z:ℂ} (h:r≤‖z‖):‖e z⁻¹‖≤K/‖z‖∧K/‖z‖≤1/2:=by
    have:=l.dist_le_mul _ (m h) 0 (by simpa)
    rw [e0,dist_zero_right,dist_zero_right,norm_inv] at this
    refine ⟨this,(div_le_iff₀ (r0.trans_le h)).2 (by linarith)⟩
  have b {z w:ℂ} (h:r≤‖z‖) (i:r≤‖w‖):‖e z⁻¹-e w⁻¹‖≤K/(‖z‖*‖w‖)*‖z-w‖∧K/(‖z‖*‖w‖)≤1/2:=by
    have h0:=r0.trans_le h
    have i0:=r0.trans_le i
    have:=l.dist_le_mul _ (m h) _ (m i)
    rw [dist_eq_norm,dist_eq_norm,inv_sub_inv (norm_pos_iff.1 h0) (norm_pos_iff.1 i0),norm_div,norm_mul,norm_sub_rev w] at this
    refine ⟨this.trans_eq (by ring),(div_le_iff₀ (by positivity)).2 ?_⟩
    nlinarith
  refine ⟨r,r0,fun z h=>?_,fun z w h i=>?_,fun w h=>?_⟩
  · have:=a h
    have:=norm_add_le z (e z⁻¹)
    have:=norm_sub_le (z+e z⁻¹) (e z⁻¹)
    rw [add_sub_cancel_right] at this
    refine ⟨(a h).1,?_,?_⟩<;>linarith
  · have q:=b h i
    refine ⟨q.1,?_⟩
    have:=norm_sub_le (z+e z⁻¹-(w+e w⁻¹)) (e z⁻¹-e w⁻¹)
    rw [show z+e z⁻¹-(w+e w⁻¹)-(e z⁻¹-e w⁻¹)=z-w by ring] at this
    nlinarith [norm_nonneg (z-w)]
  · have o {z} (h:z∈ze w 1):r≤‖z‖:=by
      have:=norm_sub_norm_le w z
      rw [←dist_eq_norm,dist_comm] at this
      linarith [zJ.1 h]
    have:ApproximatesLinearOn (fun z=>z+e z⁻¹) (ContinuousLinearMap.id ℂ ℂ) (ze w 1) (1/2):=fun z a y c=>by
      have q:=b (o a) (o c)
      simp only [ContinuousLinearMap.id_apply]
      rw [show z+e z⁻¹-(y+e y⁻¹)-(z-y)=e z⁻¹-e y⁻¹ by ring]
      refine q.1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      simpa using q.2
    have:=this.surjOn_closedBall_of_nonlinearRightInverse (ContinuousLinearEquiv.refl ℂ ℂ).toNonlinearRightInverse zero_le_one le_rfl
    obtain ⟨z,c,k⟩:=this (show w∈_ by
      have:=a (o (Metric.mem_closedBall_self zero_le_one))
      simp [ContinuousLinearEquiv.toNonlinearRightInverse]
      norm_num
      linarith)
    exact ⟨z,o c,k⟩
def ph (β:ℝ) (n k:ℕ):ℝ:=(za*k-β)/n
lemma pe (θ s a:ℝ):p θ (s*zc (a*Complex.I))=s*zd (a-θ):=by
  rw [p,mul_left_comm,←zi,show -(θ:ℂ)*Complex.I+a*Complex.I=(a-θ:ℝ)*Complex.I by push_cast;ring,zv,zn]
lemma pn (θ) (z):|p θ z|≤‖z‖:=(yB _).trans_eq (by rw [norm_mul,←yC,zj,one_mul])
lemma ps (θ z w):p θ (z-w)=p θ z-p θ w:=by simp only [p,mul_sub,yD]
lemma ex (a:ℝ) (n:ℕ):zc (a*Complex.I)^n=zc ((n*a:ℝ)*Complex.I):=by
  rw [←yE]
  push_cast
  ring_nf
def P (σ R:ℝ):Set ℝ:={h|0<σ*h∧σ*h≤σ*(σ*R)}
lemma vP {σ:ℝ} (s:σ≠0) (R:ℝ):MeasurableSet (P σ R)∧volume (P σ R)=zb (|σ| *R):=by
  rcases s.lt_or_gt with s|s
  · rw [show P σ R=Ico (σ*R) 0 by
      ext h
      rw [P,mem_ofPred_eq,mul_le_mul_left_of_neg s]
      exact ⟨fun a=>⟨a.2,(neg_iff_neg_of_mul_pos a.1).1 s⟩,fun a=>⟨mul_pos_of_neg_of_neg s a.2,a.1⟩⟩,Real.volume_Ico,abs_of_neg s,zero_sub,neg_mul]
    exact ⟨measurableSet_Ico,rfl⟩
  · rw [show P σ R=Ioc 0 (σ*R) by
      ext h
      rw [P,mem_ofPred_eq,mul_le_mul_iff_right₀ s,mul_pos_iff_of_pos_left s,mem_Ioc],zI,abs_of_pos s,sub_zero]
    exact ⟨measurableSet_Ioc,rfl⟩
lemma nQ {σ:ℕ→ℝ} {h R:ℝ} {n:ℕ} (h0:h≠0) (s:∀k,σ k≠0) (t:∀k,σ (n+k)=-σ k) (R0:0 < R):∑k∈zf (n+n),(Q (σ k) R).indicator (1:ℝ→ENNReal) h+∑k∈zf (n+n),(P (σ k) R).indicator (1:ℝ→ENNReal) h=n:=by
  have e k:(Q (σ k) R).indicator (1:ℝ→ENNReal) h+(P (σ k) R).indicator (1:ℝ→ENNReal) h={h|0<σ k*h}.indicator 1 h:=by
    have:0<σ k*(σ k*R):=by
      rw [←mul_assoc]
      exact mul_pos (mul_self_pos.2 (s k)) R0
    refine (congrFun (indicator_union_of_disjoint (disjoint_left.2 fun x a b=>b.2.not_gt a) _) h).symm.trans ?_
    congr 1
    ext x
    exact ⟨fun a=>a.elim this.trans And.left,fun a=>(lt_or_ge (σ k*(σ k*R)) (σ k*x)).imp_right (⟨a,·⟩)⟩
  rw [←zK,zh rfl fun k _=>e k,Finset.sum_range_add,←zK,zh rfl (g:=fun _=>1) fun k _=>?_]
  · simp
  simp only [indicator,mem_ofPred_eq,t,neg_mul,Left.neg_pos_iff,Pi.one_apply]
  rcases (mul_ne_zero (s k) h0).lt_or_gt with o|o<;>simp [o,o.le]
lemma ei' (a b:ℝ):zc (a*Complex.I)=zc (b*Complex.I)↔∃m:ℤ,a=b+m*(2*za):=by
  rw [yF]
  refine exists_congr fun m=>?_
  rw [show (b:ℂ)*Complex.I+m*(2*za*Complex.I)=((b+m*(2*za):ℝ):ℂ)*Complex.I by push_cast;ring,mul_left_inj' Complex.I_ne_zero,yG]
lemma nT {G:ℂ[X]} {β:ℝ} (n0:G.natDegree≠0) (b:G.leadingCoeff=zc (β*Complex.I)) {e:ℂ→ℂ} {r:ℝ} (r0:0 < r) (g:∀z≠0,G.eval z=G.leadingCoeff*(z+e z⁻¹)^G.natDegree) (i:∀z w:ℂ,r≤‖z‖→ r≤‖w‖→‖z-w‖≤2*‖(z+e z⁻¹)-(w+e w⁻¹)‖) {R:ℝ} (R0:0 < R) (l:∀z,‖z‖<r→‖G.eval z‖≤R^G.natDegree) {Z:ℂ→ℂ} (zr:∀w:ℂ,R<‖w‖→ r≤‖Z w‖∧Z w+e (Z w)⁻¹=w) (θ h:ℝ):N (W G) (p θ) h=N (S G (R^G.natDegree)) (p θ) h+∑k∈zf (G.natDegree+G.natDegree),N (Ioi R) (fun s=>p θ (Z (s*zc (ph β G.natDegree k*Complex.I)))) h:=by
  set n:=G.natDegree
  have nr:(n:ℝ)≠0:=Nat.cast_ne_zero.2 n0
  have en (k:ℕ):n*ph β n k=za*k-β:=by rw [ph];field_simp
  have nn {s:ℝ} (a:R<s) (k:ℕ):‖(s:ℂ)*zc (ph β n k*Complex.I)‖=s:=by rw [norm_mul,zj,mul_one,z1 (R0.trans a).le]
  have gw {z} (h:r≤‖z‖):=g z (norm_pos_iff.1 (r0.trans_le h))
  have u:{z|z∈(W G)∧p θ z=h}={z|z∈S G (R^n)∧p θ z=h}∪⋃k:Fin (n+n),(fun s:ℝ=>Z (s*zc (ph β n k*Complex.I))) '' {s|s∈Ioi R∧p θ (Z (s*zc (ph β n k*Complex.I)))=h}:=by
    ext z
    simp only [mem_union,mem_iUnion,mem_image,mem_ofPred_eq,S]
    constructor
    · rintro ⟨a,q⟩
      refine (le_or_gt ‖G.eval z‖ (R^n)).imp (fun c=>⟨⟨a,c⟩,q⟩) fun c=>?_
      have zz:r≤‖z‖:=not_lt.1 fun d=>c.not_ge (l z d)
      rw [gw zz] at a c
      set w:=z+e z⁻¹
      rw [b,norm_mul,zj,one_mul,norm_pow] at c
      have c:=lt_of_pow_lt_pow_left₀ n (norm_nonneg w) c
      have w0:=R0.trans c
      have o:=zU w
      rw [b,←o,mul_pow,ex,mul_left_comm,←zi,←add_mul,←zu,←zE,zv,zn,mul_eq_zero,or_iff_right (pow_pos w0 n).ne',zl] at a
      obtain ⟨m,hm⟩:=a
      have M0:(0:ℤ)<(n+n:ℕ):=by omega
      have m1:=Int.emod_nonneg m M0.ne'
      have m2:=Int.emod_lt_of_pos m M0
      have m3:=Int.emod_add_mul_ediv m (n+n:ℕ)
      lift m%(n+n:ℕ) to ℕ using m1 with k
      have:zc (ph β n k*Complex.I)=zc (w.arg*Complex.I):=(ei' _ _).2 ⟨-(m/(n+n:ℕ)),by
        rw [ph]
        generalize m/(n+n:ℕ)=j at *
        rw [←m3] at hm
        push_cast at hm ⊢
        field_simp
        linarith⟩
      have t:=zr w c
      have:Z (‖w‖*zc (ph β n k*Complex.I))=z:=by
        rw [this,o]
        have:=i _ _ t.1 zz
        rw [t.2,sub_self,norm_zero,mul_zero] at this
        exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
      exact ⟨⟨k,by omega⟩,_,⟨c,by rwa [this]⟩,this⟩
    · rintro (a|⟨k,s,⟨a,q⟩,rfl⟩)
      · exact ⟨a.1.1,a.2⟩
      · refine ⟨?_,q⟩
        have t:=zr _ (a.trans_eq (nn a k).symm)
        rw [gw t.1,t.2,mul_pow,ex,en,b,mul_left_comm,←zi,←add_mul,←zu,add_sub_cancel,←zE,zv,zn,mul_comm za,Real.sin_nat_mul_pi,mul_zero]
  have J {s t:ℝ} (a:R<s) (c:R<t) (j k:Fin (n+n)) (o:Z (s*zc (ph β n j*Complex.I))=Z (t*zc (ph β n k*Complex.I))):s=t∧j=k:=by
    have o:=congrArg (fun z=>z+e z⁻¹) o
    simp only [(zr _ (a.trans_eq (nn a j).symm)).2,(zr _ (c.trans_eq (nn c k).symm)).2] at o
    have q:=congrArg norm o
    rw [nn a,nn c] at q
    subst q
    obtain ⟨m,v⟩:=(ei' _ _).1 (mul_left_cancel₀ (yH.2 (R0.trans a).ne') o)
    have:(j:ℝ)=k+m*(n+n):=mul_left_cancel₀ Real.pi_ne_zero (by
      rw [ph,ph] at v
      field_simp at v
      linarith)
    norm_cast at this
    refine ⟨rfl,Fin.ext ?_⟩
    have:=congrArg (·%((n+n:ℕ):ℤ)) this
    simp only [Int.add_mul_emod_self_right] at this
    rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at this
    exact_mod_cast this
  rw [N,u,encard_union_eq,encard_iUnion_of_finite,finsum_eq_sum_of_fintype,zZ,N,Finset.sum_range]
  · congr 1
    refine (map_sum ENat.toENNRealRingHom _ _).trans (zh rfl fun k _=>congrArg _ (InjOn.encard_image fun s a t c o=>(J a.1 c.1 k k o).1))
  · intro j k o
    refine disjoint_left.2 ?_
    rintro _ ⟨s,a,rfl⟩ ⟨t,c,q⟩
    exact o (J c.1 a.1 _ _ q).2.symm
  · refine disjoint_left.2 fun z a o=>?_
    obtain ⟨k,s,⟨c,-⟩,rfl⟩:=mem_iUnion.1 o
    have t:=zr _ (c.trans_eq (nn c k).symm)
    have:=a.1.2
    rw [gw t.1,t.2,norm_mul,b,zj,one_mul,norm_pow,nn c] at this
    exact this.not_gt (pow_lt_pow_left₀ c R0.le n0)
lemma im {G:ℂ[X]} {β:ℝ} (b:G.leadingCoeff=zc (β*Complex.I)) (θ:ℝ):(G.leadingCoeff*zc (θ*Complex.I)^G.natDegree).im=zd (β+G.natDegree*θ):=by
  rw [b,ex,←zi,←add_mul,←zu,zn]
lemma se {β θ:ℝ} {n:ℕ} (n0:n≠0) (H:zd (β+n*θ)≠0) (k):zd (ph β n k-θ)≠0:=fun h=>H (by
  obtain ⟨m,h⟩:=zl.1 h
  refine zl.2 ⟨k-n*m,?_⟩
  rw [ph] at h
  field_simp at h
  push_cast
  linarith)
lemma th {q:ℂ[X]} (n0:q.natDegree≠0) (b:q.Monic) (c1:q.coeff (q.natDegree-1)=0):∃R0>0,∃c>0,∀R≥R0,∀β θ:ℝ,∀G:ℂ[X],G=C (zc (β*Complex.I))*q→zd (β+q.natDegree*θ)≠0→
  (∫⁻h,(q.natDegree-N (W G) (p θ) h))+(∫⁻h,N (S G (R^q.natDegree)) (p θ) h)≤∑k∈zf (q.natDegree+q.natDegree),zb (|zd (ph β q.natDegree k-θ)| *R)+zb (c/R)∧∑k∈zf (q.natDegree+q.natDegree),zb (|zd (ph β q.natDegree k-θ)| *R)≤(∫⁻h,(q.natDegree-N (W G) (p θ) h))+(∫⁻h,N (S G (R^q.natDegree)) (p θ) h)+zb (c/R):=by
  obtain ⟨e,K,ρ,ρ0,e0,l,g⟩:=wx n0 c1
  obtain ⟨r,r0,w1,w2,w3⟩:=wy ρ0 e0 l
  obtain ⟨B,hB⟩:=(isCompact_closedBall (0:ℂ) r).exists_bound_of_continuousOn q.continuous.continuousOn
  refine ⟨max 1 (max (2*r) B),by simp,(q.natDegree+q.natDegree)*(5*(8*K+1)),by positivity,fun R hR β θ G hG H=>?_⟩
  obtain ⟨R1,R2,R3⟩:1≤R∧2*r≤R∧B≤R:=by simpa using hR
  have R0:=one_pos.trans_le R1
  have E:zc (β*Complex.I)≠0:=zG _
  have d:G.natDegree=q.natDegree:=by rw [hG,natDegree_C_mul E]
  have b:G.leadingCoeff=zc (β*Complex.I):=by rw [hG,leadingCoeff_mul,leadingCoeff_C,b,mul_one]
  have g:∀z≠0,G.eval z=G.leadingCoeff*(z+e z⁻¹)^G.natDegree:=fun z h=>by rw [b,d,hG,eval_mul,eval_C,g z h,Monic.leadingCoeff ‹_›,one_mul]
  have hB:∀z∈ze 0 r,‖G.eval z‖≤B:=fun z h=>by
    rw [hG,eval_mul,eval_C,norm_mul,zj,one_mul]
    exact hB z h
  rw [←d] at n0 H ⊢
  have:∀w:ℂ,∃z,R<‖w‖→ r≤‖z‖∧z+e z⁻¹=w:=fun w=>by
    by_cases o:R<‖w‖
    · obtain ⟨z,h⟩:=w3 w (R2.trans o.le)
      exact ⟨z,fun _=>h⟩
    · exact ⟨0,fun h=>(o h).elim⟩
  choose Z zr using this
  have T:=nT n0 b r0 g (fun z w a c=>(w2 z w a c).2) R0 (fun z h=>(hB z (by simpa using h.le)).trans (R3.trans (le_self_pow₀ R1 n0))) zr θ
  set n:=G.natDegree
  set Y:ℕ→ℝ→ℂ:=fun k s=>s*zc (ph β n k*Complex.I)
  have nn {s:ℝ} (a:s>R) (k:ℕ):R<‖Y k s‖∧‖Y k s‖=s:=by
    have:‖Y k s‖=s:=by rw [norm_mul,zj,mul_one,z1 (R0.trans a).le]
    exact ⟨by rwa [this],this⟩
  have σ0:=se n0 H
  have dd {k s} (a:s>R):p θ (Z (Y k s))-zd (ph β n k-θ)*s=-p θ (e (Z (Y k s))⁻¹)∧r≤‖Z (Y k s)‖∧s≤2*‖Z (Y k s)‖:=by
    obtain ⟨o,q⟩:=zr _ (nn a k).1
    have:=(w1 _ o).2.2
    rw [q,(nn a k).2] at this
    refine ⟨?_,o,this⟩
    rw [mul_comm,←pe,←neg_sub,←ps,neg_inj]
    congr 1
    linear_combination -q
  have r k:=r1 (c:=8*K+1) (d:=fun s=>p θ (Z (Y k s))-zd (ph β n k-θ)*s) (by positivity) R0 (σ0 k) (fun s a=>by
    obtain ⟨u,v,w⟩:=dd (k:=k) a
    have s0:=R0.trans a
    rw [u,abs_neg]
    refine (pn _ _).trans ((w1 _ v).1.trans ?_)
    rw [div_le_div_iff₀ (r0.trans_le v) s0]
    nlinarith [K.2,r0.trans_le v]) fun s a t a'=>by
      obtain ⟨u,v,w⟩:=dd (k:=k) a
      obtain ⟨u',v',w'⟩:=dd (k:=k) a'
      have s0:=R0.trans a
      have t0:=R0.trans a'
      rw [u,u',neg_sub_neg,abs_sub_comm,←ps]
      have o:=w2 _ _ v v'
      have q:=o.2
      rw [(zr _ (nn a k).1).2,(zr _ (nn a' k).1).2,←sub_mul,norm_mul,zj,mul_one,←yI,yJ,z2] at q
      refine (pn _ _).trans (o.1.trans ?_)
      rw [show 1/s-1/t=(t-s)/(s*t) by field_simp,abs_div,abs_of_pos (mul_pos s0 t0),abs_sub_comm t]
      have i:s*t≤4*(‖Z (Y k s)‖*‖Z (Y k t)‖):=(mul_le_mul w w' t0.le (by positivity)).trans_eq (by ring)
      have:K/(‖Z (Y k s)‖*‖Z (Y k t)‖)≤4*K/(s*t):=by
        rw [div_le_div_iff₀ (mul_pos (r0.trans_le v) (r0.trans_le v')) (mul_pos s0 t0)]
        nlinarith [K.2]
      refine (mul_le_mul this q (norm_nonneg _) (by positivity)).trans ?_
      rw [div_mul_eq_mul_div,mul_div_assoc',div_le_div_iff_of_pos_right (mul_pos s0 t0)]
      nlinarith [K.2,abs_nonneg (s-t)]
  simp only [add_sub_cancel] at r
  choose E Em Ei Eh using r
  have σm k:Measurable ((P (zd (ph β n k-θ)) R).indicator (1:ℝ→ENNReal)):=measurable_one.indicator (vP (σ0 k) R).1
  have ie:∫⁻h,∑k∈zf (n+n),E k h≤zb ((n+n)*(5*(8*K+1))/R):=by
    rw [lintegral_finsetSum _ fun k _=>Em k]
    refine (z3 _ _ _ fun k _=>Ei k).trans_eq ?_
    rw [Finset.card_range,nsmul_eq_mul,←z4,←zo (by positivity)]
    push_cast
    ring_nf
  have ip:∫⁻h,∑k∈zf (n+n),(P (zd (ph β n k-θ)) R).indicator 1 h=∑k∈zf (n+n),zb (|zd (ph β n k-θ)| *R):=by
    rw [lintegral_finsetSum _ fun k _=>σm k]
    exact zh rfl fun k _=>(lintegral_indicator_one (vP (σ0 k) R).1).trans (vP (σ0 k) R).2
  have Mν:=Ml (cv (Sc G (R^n))) (pd θ)
  have Me:Measurable fun h=>∑k∈zf (n+n),E k h:=Finset.measurable_fun_sum _ fun k _=>Em k
  have M h (h0:h≠0):(n-N (W G) (p θ) h)+N (S G (R^n)) (p θ) h≤∑k∈zf (n+n),(P (zd (ph β n k-θ)) R).indicator 1 h+∑k∈zf (n+n),E k h∧∑k∈zf (n+n),(P (zd (ph β n k-θ)) R).indicator 1 h≤(n-N (W G) (p θ) h)+N (S G (R^n)) (p θ) h+∑k∈zf (n+n),E k h:=by
    have q:=nQ h0 σ0 (fun k=>by
      rw [←zD,ph,ph]
      push_cast
      congr 1
      field_simp
      ring) R0
    have x:=tsub_add_cancel_of_le (nb (by rwa [im b]) h:N (W G) (p θ) h≤n)
    have t1:=zs fun k (_:k∈zf (n+n))=>(Eh k h).1
    have t2:=zs fun k (_:k∈zf (n+n))=>(Eh k h).2
    rw [zK] at t1 t2
    have fn:=yK n
    nth_rw 2 [T h] at x
    generalize (n:ENNReal)-_=X at *
    constructor
    · refine (yL (ne_top_of_le_ne_top fn (x.symm ▸ (le_add_self.trans le_add_self)))).1 ((add_assoc _ _ _).trans_le (x.trans_le (q.symm.trans_le ?_)))
      refine (add_le_add_left t2 _).trans_eq (by ring)
    · refine (yM (ne_top_of_le_ne_top fn (q.symm ▸ le_self_add))).1 (q.trans_le (x.symm.trans_le ?_))
      refine (add_le_add_right (add_le_add_right t1 _) _).trans_eq (by ring)
  have ae:∀ᵐh:ℝ,h≠0:=by simp [ae_iff]
  rw [←ip,←lintegral_add_right _ Mν]
  constructor
  · refine le_trans ?_ (add_le_add_right ie _)
    rw [←lintegral_add_right _ Me]
    exact lintegral_mono_ae (ae.mono fun h a=>(M h a).1)
  · refine le_trans ?_ (add_le_add_right ie _)
    rw [←lintegral_add_right _ Me]
    exact lintegral_mono_ae (ae.mono fun h a=>(M h a).2)
lemma nx (G:ℂ[X]) (θ h:ℝ):N (W G) (p θ) h=({x:ℝ|(G.eval (zc (θ*Complex.I)*(x+h*Complex.I))).im=0}.encard:ENat):=by
  have i:Function.Injective fun x:ℝ=>zc (θ*Complex.I)*(x+h*Complex.I):=fun x y e=>by
    simpa using mul_left_cancel₀ (zG _) e
  rw [N,←i.encard_image]
  congr 2
  ext z
  constructor
  · rintro ⟨a,b⟩
    have E:zc (θ*Complex.I)*((zc (-(θ:ℂ)*Complex.I)*z).re+h*Complex.I)=z:=by
      rw [←b,p,zX,←mul_assoc,←zi]
      simp
    exact ⟨_,by rwa [mem_ofPred_eq,E],E⟩
  · rintro ⟨x,a,rfl⟩
    refine ⟨a,?_⟩
    rw [p,←mul_assoc,←zi]
    simp
lemma sa {q:ℂ[X]} (n0:q.natDegree≠0) (b:q.Monic) (c1:q.coeff (q.natDegree-1)=0):∃R0>0,∃c>0,∀T≥R0,ze 0 T⊆{z|‖q.eval z‖≤(T+c/T)^q.natDegree}∧{z|‖q.eval z‖≤(T-c/T)^q.natDegree}⊆ze 0 T∧T/2≤T-c/T:=by
  obtain ⟨e,K,ρ,ρ0,e0,l,g⟩:=wx n0 c1
  obtain ⟨r,r0,w1,-,-⟩:=wy ρ0 e0 l
  obtain ⟨B,hB⟩:=(isCompact_closedBall (0:ℂ) r).exists_bound_of_continuousOn q.continuous.continuousOn
  have K0:=K.2
  refine ⟨max (2*(2*K+1)) (max 1 (max r B)),by simp,2*K+1,by positivity,fun T hT=>?_⟩
  obtain ⟨T1,T2,T3,T4⟩:2*(2*K+1)≤T∧1≤T∧r≤T∧B≤T:=by simpa using hT
  have T0:=one_pos.trans_le T2
  have c0:0<(2*K+1)/T:=by positivity
  have k {z:ℂ} (h:r≤‖z‖):‖q.eval z‖=‖z+e z⁻¹‖^q.natDegree∧‖z+e z⁻¹‖≤‖z‖+K/‖z‖∧‖z‖≤‖z+e z⁻¹‖+K/‖z‖:=by
    have:=(w1 z h).1
    have:=norm_add_le z (e z⁻¹)
    have:=norm_sub_le (z+e z⁻¹) (e z⁻¹)
    rw [add_sub_cancel_right] at this
    refine ⟨?_,by linarith,by linarith⟩
    rw [g z (norm_pos_iff.1 (r0.trans_le h)),b.leadingCoeff,one_mul,norm_pow]
  have h2:T/2≤T-(2*K+1)/T:=by
    have:(2*K+1)/T≤T/2:=by
      rw [div_le_div_iff₀ T0 two_pos]
      nlinarith
    linarith
  refine ⟨fun z h=>?_,fun z h=>?_,h2⟩
  · rw [mem_closedBall_zero_iff] at h
    rcases le_or_gt r ‖z‖ with a|a
    · obtain ⟨u,v,-⟩:=k a
      rw [mem_ofPred_eq,u]
      refine pow_le_pow_left₀ (norm_nonneg _) (not_lt.1 fun o=>?_) _
      have z0:=r0.trans_le a
      have:=(w1 z a).2.2
      have:K/‖z‖≤(2*K+1)/T:=by
        rw [div_le_div_iff₀ z0 T0]
        nlinarith
      linarith
    · have:=hB z (by simpa using a.le)
      exact this.trans (T4.trans ((le_self_pow₀ T2 n0).trans (pow_le_pow_left₀ T0.le (by linarith) _)))
  · rw [mem_closedBall_zero_iff]
    refine not_lt.1 fun a=>?_
    obtain ⟨u,-,v⟩:=k (T3.trans a.le)
    rw [mem_ofPred_eq,u] at h
    have h:=le_of_pow_le_pow_left₀ n0 (by linarith) h
    have:K/‖z‖≤(2*K+1)/T:=by gcongr;linarith
    linarith
def Y (q:ℂ[X]) (k:ℕ) (ψ:ℝ):ENNReal:=∫⁻θ in Icc 0 za,∫⁻h,(q.natDegree-N {z|((C (zc ((k*θ-ψ:ℝ)*Complex.I))*q).eval z).im=0} (p θ) h)
lemma hs {n:ℕ} (n0:n≠0) (k:ℕ) (ψ:ℝ) {R:ℝ} (R0:0≤R):∫⁻θ in Icc 0 za,∑i∈zf (n+n),zb (|zd (ph (k*θ-ψ) n i-θ)| *R)=zb (4*n*R):=by
  have p0:=zw
  have N0:(n:ℝ)≠0:=by exact_mod_cast n0
  let H:ℝ→ℝ:=fun x=>∑i∈zf (n+n),|zd (x/n+i*(za/n))|
  have hc:Continuous H:=by fun_prop
  have hp:Function.Periodic H za:=fun x=>by
    have:=(zS (fun i:ℕ=>|zd (x/n+i*(za/n))|) (n+n)).symm.trans (zT _ _)
    rw [show x/n+(n+n:ℕ)*(za/n)=x/n+2*za by push_cast;field_simp;ring,Real.sin_add_two_pi,Nat.cast_zero,zero_mul,add_zero] at this
    refine Eq.trans (zh rfl fun i _=>?_) (add_right_cancel this).symm
    push_cast
    congr 2
    ring
  have h1:∫x in 0..Real.pi,H x=4*n:=by
    have a (i:ℕ):∫x in 0..Real.pi,|zd (x/n+i*(za/n))|=n*∫x in i*(za/n)..(i+1:ℕ)*(za/n),|zd x|:=by
      rw [intervalIntegral.integral_comp_div_add (fun x=>|zd x|) N0,smul_eq_mul]
      push_cast
      congr 2<;>ring
    have b:∫x in 0..Real.pi,|zd x|=2:=by
      rw [intervalIntegral.integral_congr (g:=zd) fun x h=>abs_of_nonneg (Real.sin_nonneg_of_mem_Icc (by rwa [uIcc_of_le p0.le] at h)),integral_sin]
      norm_num
    have c:Function.Periodic (fun x=>|zd x|) za:=fun x=>by simp [zD]
    have i (a b:ℝ):IntervalIntegrable (fun x=>|zd x|) volume a b:=(by fun_prop:Continuous fun x=>|zd x|).intervalIntegrable _ _
    simp only [H]
    rw [intervalIntegral.integral_finsetSum fun i _=>(by fun_prop:Continuous _).intervalIntegrable _ _,zh rfl fun i _=>a i,←zV,intervalIntegral.sum_integral_adjacent_intervals (a:=fun i:ℕ=>i*(za/n)) fun _ _=>i _ _]
    have:=c.intervalIntegral_add_zsmul_eq 2 0 i
    rw [zero_add (za),b] at this
    rw [Nat.cast_zero,zero_mul,show (n+n:ℕ)*(za/n)=0+(2:ℤ)•za by push_cast;field_simp;simp;ring,this]
    simp
    ring
  have K0:(k+n:ℝ)≠0:=by positivity
  have h2:∫θ in 0..Real.pi,H (ψ-(k+n)*θ)=4*n:=by
    rw [intervalIntegral.integral_comp_sub_mul H K0,mul_zero,sub_zero]
    have:=hp.intervalIntegral_add_zsmul_eq (k+n:ℕ) (ψ-(k+n)*za) fun a b=>hc.intervalIntegrable a b
    rw [hp.intervalIntegral_add_eq _ 0,zero_add,h1,show ψ-(k+n)*za+((k+n:ℕ):ℤ)•za=ψ by simp] at this
    rw [this]
    simp
    field_simp
  rw [←h2,intervalIntegral.integral_of_le p0.le,←integral_Icc_eq_integral_Ioc,←integral_mul_const,ofReal_integral_eq_lintegral_ofReal]
  · refine lintegral_congr fun θ=>?_
    rw [Finset.sum_mul,zC fun i _=>by positivity]
    refine zh rfl fun i _=>?_
    congr 4
    rw [ph]
    field_simp
    ring
  · exact (by fun_prop:Continuous _).integrableOn_Icc
  · exact .of_forall fun θ=>mul_nonneg (Finset.sum_nonneg fun i _=>abs_nonneg _) R0
lemma ke {q:ℂ[X]} (n0:q.natDegree≠0) (b:q.Monic) (c1:q.coeff (q.natDegree-1)=0) {k:ℕ} (k0:0<k) (ψ:ℝ):∃R0>0,∃c>0,∀T≥R0,Y q k ψ+∫⁻z in ze 0 T,zb (F q k ψ z)≤zb (4*q.natDegree*T)+zb (c/T)∧zb (4*q.natDegree*T)≤Y q k ψ+(∫⁻z in ze 0 T,zb (F q k ψ z))+zb (c/T):=by
  obtain ⟨R0,r0,c,c0,h⟩:=th n0 b c1
  obtain ⟨R1,r1,d,d0,g⟩:=sa n0 b c1
  set n:=q.natDegree
  have ae:∀ᵐθ∂volume.restrict (Icc 0 za),zd (k*θ-ψ+n*θ)≠0:=by
    have:(k+n:ℝ)≠0:=by positivity
    refine ae_restrict_of_ae ((countable_range fun m:ℤ=>(m*za+ψ)/(k+n)).ae_notMem volume |>.mono fun θ h o=>h ?_)
    obtain ⟨m,h⟩:=zl.1 o
    exact ⟨m,by simp only [h];field_simp;ring⟩
  have Q {R:ℝ} (hR:R≥R0):Y q k ψ+∫⁻z in {z|‖q.eval z‖≤R^n},zb (F q k ψ z)≤zb (4*n*R)+zb (c*za/R)∧zb (4*n*R)≤Y q k ψ+(∫⁻z in {z|‖q.eval z‖≤R^n},zb (F q k ψ z))+zb (c*za/R):=by
    have p0:=r0.trans_le hR
    obtain ⟨m,s⟩:=af n0 (isClosed_le q.continuous.norm continuous_const:IsClosed {z|‖q.eval z‖≤R^n}).measurableSet k0 ψ
    have e θ:{z|‖q.eval z‖≤R^n}∩{z|(zc ((k*θ-ψ:ℝ)*Complex.I)*q.eval z).im=0}=S (C (zc ((k*θ-ψ:ℝ)*Complex.I))*q) (R^n):=by
      ext z
      simp only [S,mem_inter_iff,mem_ofPred_eq,eval_mul,eval_C,norm_mul,zj,one_mul,and_comm]
    simp only [e] at m s
    have K:∫⁻_ in Icc 0 za,zb (c/R)=zb (c*za/R):=by
      rw [setLIntegral_const,zY,sub_zero,←zo (by positivity)]
      ring_nf
    have j:∫⁻θ in Icc 0 za,∑i∈zf (n+n),zb (|zd (ph (k*θ-ψ) n i-θ)| *R)=zb (4*n*R):=hs n0 k ψ p0.le
    rw [Y,←s,←j,←K,←lintegral_add_right' _ m,←lintegral_add_right _ measurable_const,←lintegral_add_right _ measurable_const]
    exact ⟨lintegral_mono_ae (ae.mono fun θ o=>(h R hR _ θ _ rfl o).1),lintegral_mono_ae (ae.mono fun θ o=>(h R hR _ θ _ rfl o).2)⟩
  refine ⟨max R1 (2*R0),by simp [r1],4*n*d+2*(c*za),by positivity,fun T hT=>?_⟩
  obtain ⟨T1,T2⟩:R1≤T∧2*R0≤T:=by simpa using hT
  have T0:=r1.trans_le T1
  obtain ⟨g1,g2,g3⟩:=g T T1
  have d1:=div_pos d0 T0
  have p0:=zw
  have w {R:ℝ} (h:T/2≤R):c*za/R≤2*(c*za)/T:=by
    rw [div_le_div_iff₀ (by linarith) T0]
    nlinarith [mul_pos c0 p0]
  constructor
  · refine (add_le_add_right (lintegral_mono_set g1) _).trans ((Q (R:=T+d/T) (by linarith)).1.trans ?_)
    rw [←zg (by positivity) (by positivity),←zg (by positivity) (by positivity)]
    refine zq ?_
    have:=w (R:=T+d/T) (by linarith)
    rw [add_div,mul_div_assoc _ d]
    linarith
  · have:=(Q (R:=T-d/T) (by linarith)).2
    calc _≤zb (4*n*(T-d/T))+zb (4*n*(d/T)):=by
          rw [←zg (mul_nonneg (by positivity) (by linarith)) (by positivity)]
          exact zq (by linarith)
      _≤_:=add_le_add_left this _
      _≤Y q k ψ+(∫⁻z in ze 0 T,zb (F q k ψ z))+zb (2*(c*za)/T)+zb (4*n*(d/T)):=add_le_add_left (add_le_add (add_le_add_right (lintegral_mono_set g2) _) (zq (w g3))) _
      _=_:=by
          rw [add_assoc,←zg (by positivity) (by positivity)]
          ring_nf
theorem kt {q:ℂ[X]} (n0:q.natDegree≠0) (b:q.Monic) (c1:q.coeff (q.natDegree-1)=0) {k:ℕ} (k0:0<k) (ψ:ℝ):Tendsto (fun T:ℝ=>2*(q.natDegree:ℝ)*T-1/2*∫z in ze 0 T,F q k ψ z) atTop (nhds (2⁻¹*Y q k ψ).toReal):=by
  obtain ⟨R0,r0,c,c0,h⟩:=ke n0 b c1 k0 ψ
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero_norm' (a:=fun R=>c/R) ?_ (tendsto_const_nhds.div_atTop tendsto_id))
  filter_upwards [eventually_ge_atTop R0] with T hT
  have T0:=r0.trans_le hT
  have k:=h T hT
  obtain ⟨u,v⟩:=z5.1 (ne_top_of_le_ne_top (by finiteness) k.1)
  have F0 z:0≤F q ‹_› ψ z:=by rw [F];positivity
  have M:Measurable (F q ‹_› ψ):=by
    have:=q.continuous.measurable
    have:=q.derivative.continuous.measurable
    unfold F
    fun_prop
  rw [yN,integral_eq_lintegral_of_nonneg_ae (.of_forall F0) M.aestronglyMeasurable]
  rw [←zA u,←zA v,←zg (by positivity) (by positivity),←zg (by positivity) (by positivity),←zg (by positivity) (by positivity),zL (by positivity),zL (by positivity)] at k
  have:=div_pos c0 T0
  rw [norm_norm,z2,abs_le]
  simp only [yO,yP]
  constructor<;>linarith
lemma yd (q:ℂ[X]) (k:ℕ) (ψ:ℝ):Y q k ψ=∫⁻θ in Icc 0 za,∫⁻h:ℝ,(q.natDegree-({x:ℝ|(zc (-(((ψ-k*θ:ℝ):ℂ)*Complex.I))*q.eval (zc ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im=0}.encard:ENNReal)):=by
  have e θ:((k*θ-ψ:ℝ):ℂ)*Complex.I=-(((ψ-k*θ:ℝ):ℂ)*Complex.I):=by push_cast;ring
  simp only [Y,nx]
  simp only [eval_mul,eval_C,e]
lemma i0 {T:ℝ} (T0:0<T):∫⁻z in ze (0:ℂ) T,zb ‖z‖⁻¹=zb (2*za*T):=by
  rw [←lintegral_indicator zp.measurableSet,←yQ]
  have e:∀p∈polarCoord.target,zb p.1•(ze (0:ℂ) T).indicator (fun z=>zb ‖z‖⁻¹) (yR.symm p)=(Iic T ×ˢ univ).indicator 1 p:=fun p h=>by
    have p1:0<p.1:=h.1
    by_cases a:p.1≤T
    · rw [indicator_of_mem (by simpa [abs_of_pos p1] using a),indicator_of_mem (show p∈Iic T ×ˢ univ from ⟨a,trivial⟩),yS,abs_of_pos p1,smul_eq_mul,←zo p1.le,mul_inv_cancel₀ p1.ne']
      simp
    · rw [indicator_of_notMem (by simpa [abs_of_pos p1] using a),indicator_of_notMem fun k=>a k.1,smul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet e,lintegral_indicator_one (measurableSet_Iic.prod .univ),Measure.restrict_apply (measurableSet_Iic.prod .univ),polarCoord_target,prod_inter_prod,univ_inter,Iic_inter_Ioi,Measure.volume_eq_prod,Measure.prod_prod,zI,Real.volume_Ioo,←zo (by linarith)]
  ring_nf
lemma iv (ξ:ℂ) {T:ℝ} (T0:0<T):∫⁻z in ze 0 T,zb ‖z-ξ‖⁻¹≤zb (2*za*T):=by
  set A:=ze (0:ℂ) T
  set B:=ze ξ T
  have a:MeasurableSet A:=zp.measurableSet
  have b:MeasurableSet B:=zp.measurableSet
  have v:volume (A\B)=volume (B\A):=measure_sdiff_symm a.nullMeasurableSet b.nullMeasurableSet (by simp [A,B]) (measure_inter_lt_top_of_left_ne_top (isCompact_closedBall _ _).measure_lt_top.ne).ne
  calc _=(∫⁻z in A∩B,zb ‖z-ξ‖⁻¹)+∫⁻z in A\B,zb ‖z-ξ‖⁻¹:=(lintegral_inter_add_sdiff _ A b).symm
    _≤(∫⁻z in B∩A,zb ‖z-ξ‖⁻¹)+∫⁻z in B\A,zb ‖z-ξ‖⁻¹:=by
      rw [inter_comm]
      gcongr 1
      refine (setLIntegral_mono' (g:=fun _=>zb T⁻¹) (a.diff b) fun z h=>?_).trans ?_
      · have:T<‖z-ξ‖:=by simpa [B,dist_eq_norm] using h.2
        gcongr
      · rw [setLIntegral_const,v,←setLIntegral_const]
        refine lintegral_mono_ae ((ae_restrict_iff' (b.diff a)).2 (((countable_singleton ξ).ae_notMem _).mono fun z k h=>?_))
        have:‖z-ξ‖≤T:=by simpa [B,dist_eq_norm] using h.1
        have:=norm_pos_iff.2 (sub_ne_zero.2 k)
        gcongr
    _=∫⁻z in B,zb ‖z-ξ‖⁻¹:=lintegral_inter_add_sdiff _ B a
    _=_:=by
      rw [←i0 T0,←lintegral_indicator b,←lintegral_indicator a,←lintegral_add_right_eq_self _ ξ]
      congr 1 with z
      simp [indicator,A,B]
lemma ld {q:ℂ[X]} {m:ℕ} {ξ:Fin m→ℂ} (h:(List.ofFn ξ:Multiset ℂ)=q.roots) {z:ℂ} (hz:q.eval z≠0):q.derivative.eval z/q.eval z=∑j,1/(z-ξ j):=by
  rw [(IsAlgClosed.splits q).eval_derivative_div_eval_of_ne_zero hz,←h]
  simp only [Multiset.map_coe,List.map_ofFn,Multiset.sum_coe,List.sum_ofFn,yT]
theorem im' {q:ℂ[X]} (n0:q.natDegree≠0) {m:ℕ} (d:q.natDegree=m) {ξ:Fin m→ℂ} (h:(List.ofFn ξ:Multiset ℂ)=q.roots) {k:ℕ} {ψ D K:ℝ} (t:Tendsto (fun T:ℝ=>2*(q.natDegree:ℝ)*T-1/2*∫z in ze 0 T,F q k ψ z) atTop (nhds D)) (H:∀T:ℝ,2≤T→1/2*∫z in ze 0 T,(F q k ψ z-‖q.derivative.eval z/q.eval z‖*(2/za))≤K):(zb za)⁻¹*∫⁻z:ℂ,zb ((∑j,‖1/(z-ξ j)‖)-‖∑j,1/(z-ξ j)‖)≤zb (D+K)∧0≤D+K:=by
  have p0:=zw
  have A {T:ℝ} (hT:2≤T):∫⁻z in ze 0 T,zb ((∑j,‖1/(z-ξ j)‖)-‖∑j,1/(z-ξ j)‖)≤zb (za*(2*(q.natDegree:ℝ)*T-1/2*(∫z in ze 0 T,F q k ψ z)+K))∧0≤2*(q.natDegree:ℝ)*T-1/2*(∫z in ze 0 T,F q k ψ z)+K:=by
    have T0:0<T:=by linarith
    have e:(∫⁻z in ze 0 T,zb ((∑j,‖1/(z-ξ j)‖)-‖∑j,1/(z-ξ j)‖))+(∫⁻z in ze 0 T,zb ‖q.derivative.eval z/q.eval z‖)≤zb (2*za*m*T):=by
      rw [←lintegral_add_left (by fun_prop)]
      calc _=∫⁻z in ze 0 T,∑j,zb ‖z-ξ j‖⁻¹:=by
            refine lintegral_congr_ae (ae_restrict_of_ae ((q.rootSet_finite ℂ).countable.ae_notMem _ |>.mono fun z k=>?_))
            have:q.eval z≠0:=fun o=>k (mem_rootSet.2 ⟨fun e=>n0 (by simp [e]),by simpa using o⟩)
            dsimp only
            rw [ld h this,←zg (sub_nonneg.2 (norm_sum_le _ _)) (norm_nonneg _),sub_add_cancel,zC fun _ _=>norm_nonneg _]
            simp
        _≤∑j:Fin m,zb (2*za*T):=by
            rw [lintegral_finsetSum _ fun j _=>by fun_prop]
            exact zs fun j _=>iv _ T0
        _=_:=by
            rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←z4,←zo (by simp)]
            ring_nf
    obtain ⟨u,v⟩:=z5.1 (ne_top_of_le_ne_top (by finiteness) e)
    have M:=q.continuous.measurable
    have M':=q.derivative.continuous.measurable
    have I:IntegrableOn (fun z=>‖q.derivative.eval z/q.eval z‖) (ze 0 T):=(lintegral_ofReal_ne_top_iff_integrable (M'.div M).norm.aestronglyMeasurable (.of_forall fun _=>norm_nonneg _)).1 v
    have J:IntegrableOn (F q k ψ) (ze 0 T):=I.mono' (by unfold F;fun_prop:Measurable (F q k ψ)).aestronglyMeasurable (.of_forall fun z=>by
      rw [F,Real.norm_of_nonneg (by positivity)]
      refine mul_le_of_le_one_right (norm_nonneg _) (div_le_one_of_le₀ ?_ (by simp))
      exact (z3 _ _ 1 fun _ _=>Real.abs_sin_le_one _).trans (by simp))
    have b:=H T hT
    rw [integral_sub J (I.mul_const _),integral_mul_const] at b
    rw [←ofReal_integral_eq_lintegral_ofReal I (.of_forall fun _=>norm_nonneg _),←zA u,←zg (by positivity) (integral_nonneg fun _=>norm_nonneg _),zL (by positivity)] at e
    rw [←zA u]
    set X:=∫z in ze 0 T,F q k ψ z
    set W:=∫z in ze 0 T,‖q.derivative.eval z/q.eval z‖
    have k:(∫⁻z in ze 0 T,zb ((∑j,‖1/(z-ξ j)‖)-‖∑j,1/(z-ξ j)‖)).toReal≤za*(2*(q.natDegree:ℝ)*T-1/2*X+K):=by
      have:za*(1/2*(X-W*(2/za)))=za*X/2-W:=by field_simp
      have:=mul_le_mul_of_nonneg_left b p0.le
      rw [d]
      linarith
    exact ⟨zq k,nonneg_of_mul_nonneg_right (yU.trans k) p0⟩
  have t:=t.add_const K
  refine ⟨?_,ge_of_tendsto t ((eventually_ge_atTop 2).mono fun T h=>(A h).2)⟩
  rw [yV (by simpa) (by simp),←zo p0.le]
  exact le_of_tendsto_of_tendsto ((aecover_closedBall (x:=0) tendsto_id).lintegral_tendsto_of_countably_generated (by fun_prop)) ((yW.tendsto _).comp (t.const_mul za)) ((eventually_ge_atTop 2).mono fun T h=>(A h).1)
end
end A
open A Polynomial
theorem solution:DerivativeRadius.OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1:=fun m k hm hk q hq d hc ξ h _ ψ K H=>by
  subst d
  have t:=kt (by omega) hq hc hk ψ
  rw [yd] at t
  exact im' (by omega) rfl h t fun T hT=>by simpa only [F,mul_sub] using H T hT

end RotatingLevelCurves

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bd0e247d53f7dc9f5b3c7e3d87b170bc55760773/proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H4.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.lean
-- Credit: bigdegenenergy
-- Source PR: https://github.com/lefttosolve2/open-math-agents/pull/389250
namespace SamplingBias

noncomputable section
-- ===== EHP.Certificates.DerivativeDescentData =====
section
open Finset
namespace EHP.Certificates
def samplingPiLower : ℚ := 31415926/10000000
def samplingPiUpper : ℚ := 31415927/10000000
def samplingAngleUpper (k : ℕ) : ℚ := samplingPiUpper/(2*(k:ℚ))
def samplingSinLower (k : ℕ) : ℚ :=
  samplingPiLower/(2*(k:ℚ))-(samplingAngleUpper k)^3/6
def samplingCosLower (k : ℕ) : ℚ := 1-(samplingAngleUpper k)^2/2
namespace DerivativeDescentStep
end DerivativeDescentStep
end EHP.Certificates
end
-- ===== EHP.InverseDistanceDisk =====
section
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal
namespace EHP
theorem inverse_norm_integrable_ball (R : ℝ) :
    IntegrableOn (fun z : ℂ => ‖z‖⁻¹) (ball 0 R) := by
  rw [integrableOn_fun_norm_addHaar volume]
  simp only [Complex.finrank_real_complex,Nat.reduceSub,pow_one,smul_eq_mul]
  apply IntegrableOn.congr_fun (f := fun _ : ℝ => (1 : ℝ))
    (integrable_const 1) _ measurableSet_Ioo
  intro r hr
  exact (mul_inv_cancel₀ hr.1.ne').symm
theorem integral_inverse_norm_ball (R : ℝ) (hR : 0 ≤ R) :
    (∫ z in ball (0 : ℂ) R, ‖z‖⁻¹) = 2*Real.pi*R := by
  let f : ℝ → ℝ := (Iio R).indicator (fun r => r⁻¹)
  have he : (fun z : ℂ => f ‖z‖) = (ball (0 : ℂ) R).indicator (fun z => ‖z‖⁻¹) := by
    funext z
    simp [f,Set.indicator,mem_ball_zero_iff]
  have hi := integral_fun_norm_addHaar (E := ℂ) volume f
  rw [he,integral_indicator measurableSet_ball] at hi
  simp only [Complex.finrank_real_complex,Nat.reduceSub,pow_one,smul_eq_mul] at hi
  have hf : (∫ r in Ioi (0 : ℝ), r*f r) = R := by
    have heq : (fun r : ℝ => r*f r) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        (Iio R).indicator (fun _ => (1 : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      by_cases hrr : r   <   R
      · simp only [f,Set.indicator_of_mem (show r ∈ Iio R from hrr),mul_inv_cancel₀ (Set.mem_Ioi.mp hr).ne']
      · simp only [f,Set.indicator_of_notMem (show r ∉ Iio R from hrr),mul_zero]
    rw [integral_congr_ae heq,integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio]
    rw [show Iio R ∩ Ioi (0 : ℝ)=Ioo 0 R by ext r; simp; tauto]
    simp [hR]
  rw [hf] at hi
  simpa [Measure.real,Complex.volume_ball,NNReal.coe_real_pi,ENNReal.toReal_ofReal Real.pi_pos.le,
    nsmul_eq_mul,mul_assoc] using hi
theorem lintegral_inverse_norm_ball (R : ℝ) (hR : 0 ≤ R) :
    (∫⁻ z in ball (0 : ℂ) R, ENNReal.ofReal ‖z‖⁻¹) = ENNReal.ofReal (2*Real.pi*R) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (inverse_norm_integrable_ball R)
    (Eventually.of_forall (fun z => inv_nonneg.mpr (norm_nonneg z))),
    integral_inverse_norm_ball R hR]
theorem inverse_distance_superlevel (a : ℂ) (t : ℝ) (ht : 0   <   t) :
    {z : ℂ | t   <   ‖z-a‖⁻¹} = ball a t⁻¹ \ {a} := by
  ext z
  by_cases hz : z=a
  · simp [hz,ht.le]
  have hn : 0   <   ‖z-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  simp only [Set.mem_setOf_eq,Set.mem_sdiff,Set.mem_singleton_iff,mem_ball,dist_eq_norm,
    hz,not_false_eq_true,and_true]
  rw [inv_eq_one_div,lt_div_iff₀ hn,inv_eq_one_div,lt_div_iff₀ ht]
  constructor <;> intro h <;> nlinarith
theorem inverse_distance_superlevel_measure (a : ℂ) (t : ℝ) (ht : 0   <   t)
    (S : Set ℂ) :
    (volume.restrict S) {z : ℂ | t   <   ‖z-a‖⁻¹} = volume (ball a t⁻¹ ∩ S) := by
  rw [inverse_distance_superlevel a t ht,
    Measure.restrict_apply (measurableSet_ball.diff (measurableSet_singleton a))]
  rw [show (ball a t⁻¹ \ {a}) ∩ S=(ball a t⁻¹ ∩ S) \ {a} by ext z; simp; tauto]
  exact measure_sdiff_null' (measure_mono_null Set.inter_subset_right (measure_singleton a))
theorem inverse_distance_rearrangement (a : ℂ) (R : ℝ) (hR : 0   <   R)
    (S : Set ℂ) (hS : MeasurableSet S) (hvol : volume S ≤ volume (ball (0 : ℂ) R)) :
    (∫⁻ z in S, ENNReal.ofReal ‖z-a‖⁻¹) ≤ ENNReal.ofReal (2*Real.pi*R) := by
  rw [← lintegral_inverse_norm_ball R hR.le]
  have hm (a : ℂ) : Measurable (fun z : ℂ => ‖z-a‖⁻¹) := by fun_prop
  rw [lintegral_eq_lintegral_meas_lt (volume.restrict S)
    (Eventually.of_forall (fun z => inv_nonneg.mpr (norm_nonneg (z-a)))) (hm a).aemeasurable,
    lintegral_eq_lintegral_meas_lt (volume.restrict (ball (0 : ℂ) R))
    (Eventually.of_forall (fun z => inv_nonneg.mpr (norm_nonneg z)))
    (show Measurable (fun z : ℂ => ‖z‖⁻¹) by fun_prop).aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [inverse_distance_superlevel_measure a t ht]
  have he := inverse_distance_superlevel_measure 0 t ht (ball (0 : ℂ) R)
  simp only [sub_zero] at he
  rw [he]
  by_cases htr : t⁻¹ ≤ R
  · rw [Set.inter_eq_left.mpr (ball_subset_ball htr)]
    calc
      _ ≤ volume (ball a t⁻¹) := measure_mono Set.inter_subset_left
      _ = volume (ball (0 : ℂ) t⁻¹) := by simp
  · have hrt : R ≤ t⁻¹ := (lt_of_not_ge htr).le
    rw [Set.inter_eq_right.mpr (ball_subset_ball hrt)]
    exact (measure_mono Set.inter_subset_right).trans hvol
end EHP
end
-- ===== EHP.RootEnumeration =====
section
open Polynomial MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
theorem exists_root_enumeration (P : ℂ[X]) :
    ∃ ξ : Fin P.natDegree → ℂ, (List.ofFn ξ : Multiset ℂ) = P.roots := by
  let L := P.roots.toList
  have hl : L.length = P.natDegree := by
    simp only [L, Multiset.length_toList, ← (IsAlgClosed.splits P).natDegree_eq_card_roots]
  let ξ : Fin P.natDegree → ℂ := fun i => L.get (Fin.cast hl.symm i)
  refine ⟨ξ, ?_⟩
  have he : List.ofFn ξ = L := by
    apply List.ext_getElem
    · simp [hl]
    · intro i hi hj
      simp [ξ, List.get_eq_getElem]
  rw [he]
  exact Multiset.coe_toList _
theorem root_enumeration_logarithmic_derivative (P : ℂ[X]) {m : ℕ}
    (ξ : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ) = P.roots)
    (z : ℂ) (hz : P.eval z ≠ 0) :
    P.derivative.eval z / P.eval z = ∑ j, 1 / (z - ξ j) := by
  rw [(IsAlgClosed.splits P).eval_derivative_div_eval_of_ne_zero hz, ← hξ]
  simp only [Multiset.map_coe, List.map_ofFn, Multiset.sum_coe, List.sum_ofFn,
    Function.comp_apply]
theorem root_enumeration_directional_logarithmic_derivative (P : ℂ[X]) {m : ℕ}
    (ξ : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ) = P.roots)
    (u z : ℂ) (hz : P.eval z ≠ 0) :
    u * P.derivative.eval z / P.eval z = ∑ j, u / (z - ξ j) := by
  rw [mul_div_assoc, root_enumeration_logarithmic_derivative P ξ hξ z hz,
    Finset.mul_sum]
  simp only [mul_one_div]
end EHP
end
-- ===== EHP.LogDerivativeDisk =====
section
open Polynomial MeasureTheory Filter Set Metric Finset
open scoped Topology ENNReal NNReal
namespace EHP
theorem lintegral_logDerivative_disk_le (p : ℂ[X]) (hp : p≠0)
    (b : ℂ) (R : ℝ) (hR : 0   <   R) :
    (∫⁻ z in closedBall b R, ENNReal.ofReal ‖p.derivative.eval z/p.eval z‖) ≤ 
      ENNReal.ofReal (2*Real.pi*(p.natDegree : ℝ)*R) := by
  classical
  obtain ⟨ξ,hξ⟩ := exists_root_enumeration p
  have hz : ∀ᵐ z : ℂ, p.eval z≠0 :=
    compl_mem_ae_iff.mpr ((Polynomial.finite_setOfPred_isRoot hp).measure_zero volume)
  calc
    _ ≤ ∫⁻ z in closedBall b R, ∑ j : Fin p.natDegree, ENNReal.ofReal ‖z-ξ j‖⁻¹ := by
      apply lintegral_mono_ae
      filter_upwards [hz.filter_mono (ae_mono Measure.restrict_le_self)] with z hz
      rw [root_enumeration_logarithmic_derivative p ξ hξ z hz,
        ← ENNReal.ofReal_sum_of_nonneg (fun j _ => inv_nonneg.mpr (norm_nonneg (z-ξ j)))]
      apply ENNReal.ofReal_le_ofReal
      simpa only [norm_div,norm_one,one_div,norm_inv] using norm_sum_le (Finset.univ : Finset (Fin p.natDegree))
        (fun j => 1/(z-ξ j))
    _ = ∑ j : Fin p.natDegree, ∫⁻ z in closedBall b R, ENNReal.ofReal ‖z-ξ j‖⁻¹ := by
      rw [lintegral_finsetSum _ (fun j _ => by fun_prop)]
    _ ≤ ∑ _j : Fin p.natDegree, ENNReal.ofReal (2*Real.pi*R) := by
      apply Finset.sum_le_sum
      intro j hj
      apply inverse_distance_rearrangement (ξ j) R hR _ measurableSet_closedBall
      simp
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ p.natDegree)]
      congr 1
      ring
theorem integrable_logDerivative_norm_disk (p : ℂ[X]) (hp : p≠0)
    (b : ℂ) (R : ℝ) (hR : 0   <   R) :
    IntegrableOn (fun z : ℂ => ‖p.derivative.eval z/p.eval z‖) (closedBall b R) := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    (show AEStronglyMeasurable (fun z : ℂ => ‖p.derivative.eval z/p.eval z‖)
      (volume.restrict (closedBall b R)) from (by fun_prop : Measurable
        (fun z : ℂ => ‖p.derivative.eval z/p.eval z‖)).aestronglyMeasurable)
    (Eventually.of_forall (fun z => norm_nonneg _))).mp
  exact ne_of_lt ((lintegral_logDerivative_disk_le p hp b R hR).trans_lt ENNReal.ofReal_lt_top)
end EHP
end
-- ===== EHP.RootProjectionAverage =====
section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ComplexConjugate
namespace EHP
def rootTriangleDefect {m : ℕ} (ξ : Fin m → ℂ) (z : ℂ) : ℝ :=
  (∑ j, ‖1 / (z - ξ j)‖) - ‖∑ j, 1 / (z - ξ j)‖
theorem rootTriangleDefect_nonneg {m : ℕ} (ξ : Fin m → ℂ) (z : ℂ) :
    0 ≤ rootTriangleDefect ξ z := by
  exact sub_nonneg.mpr (norm_sum_le _ _)
theorem measurable_rootTriangleDefect {m : ℕ} (ξ : Fin m → ℂ) :
    Measurable (rootTriangleDefect ξ) := by
  unfold rootTriangleDefect
  fun_prop
end EHP
end
-- ===== EHP.WeightedRootEnergy =====
section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
def weightedRootDefect {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ) (z : ℂ) : ℝ :=
  (∑ j, w j * ‖1 / (z - ξ j)‖) -
    ‖∑ j, w j • (1 / (z - ξ j))‖
theorem weightedRootDefect_one {m : ℕ} (ξ : Fin m → ℂ) (z : ℂ) :
    weightedRootDefect ξ (fun _ => 1) z = rootTriangleDefect ξ z := by
  simp [weightedRootDefect, rootTriangleDefect]
/-- The nonnegative root energy is kept in ENNReal until its finiteness
has been proved, so no divergent integral is converted to a real number. -/
def weightedRootEnergy {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal Real.pi)⁻¹ *
    ∫⁻ z : ℂ, ENNReal.ofReal (weightedRootDefect ξ w z)
end EHP
end
-- ===== EHP.RootEnergyDisk =====
section
open Polynomial Complex MeasureTheory Filter Set Metric Finset
open scoped Topology ENNReal
namespace EHP
theorem integrable_inverse_distance_closedBall (a b : ℂ) (R : ℝ) (hR : 0  <  R) :
    IntegrableOn (fun z : ℂ => ‖z-a‖⁻¹) (closedBall b R) := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    (show AEStronglyMeasurable (fun z : ℂ => ‖z-a‖⁻¹)
      (volume.restrict (closedBall b R)) from (by fun_prop :
        Measurable (fun z : ℂ => ‖z-a‖⁻¹)).aestronglyMeasurable)
    (Eventually.of_forall (fun z => inv_nonneg.mpr (norm_nonneg (z-a))))).mp
  exact ne_of_lt ((inverse_distance_rearrangement a R hR _ measurableSet_closedBall
    (by simp)).trans_lt ENNReal.ofReal_lt_top)
theorem integral_inverse_distance_closedBall_le (a b : ℂ) (R : ℝ) (hR : 0  <  R) :
    (∫ z in closedBall b R, ‖z-a‖⁻¹) ≤ 2*Real.pi*R := by
  have h := inverse_distance_rearrangement a R hR (closedBall b R)
    measurableSet_closedBall (by simp)
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_inverse_distance_closedBall a b R hR)
    (Eventually.of_forall (fun z => inv_nonneg.mpr (norm_nonneg (z-a))))] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
theorem rootTriangleDefect_integrable_disk {m : ℕ} (ξ : Fin m → ℂ)
    (b : ℂ) (R : ℝ) (hR : 0  <  R) :
    IntegrableOn (rootTriangleDefect ξ) (closedBall b R) := by
  have hsum : IntegrableOn (fun z : ℂ => ∑ j, ‖z-ξ j‖⁻¹) (closedBall b R) :=
    integrable_finset_sum _ (fun j _ => integrable_inverse_distance_closedBall (ξ j) b R hR)
  apply hsum.mono' (measurable_rootTriangleDefect ξ).aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  rw [Real.norm_eq_abs,abs_of_nonneg (rootTriangleDefect_nonneg ξ z)]
  dsimp only [rootTriangleDefect]
  simp only [norm_div,norm_one,one_div,norm_inv]
  simpa only [one_div] using sub_le_self (∑ j, ‖z-ξ j‖⁻¹)
    (norm_nonneg (∑ j, (1:ℂ)/(z-ξ j)))
theorem root_energy_disk_bound (p : ℂ[X]) (hp : p≠0)
    (ξ : Fin p.natDegree → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots)
    (T : ℝ) (hT : 0  <  T) :
    (∫ z in closedBall (0:ℂ) T, rootTriangleDefect ξ z)/Real.pi ≤ 
      2*(p.natDegree:ℝ)*T-
        (∫ z in closedBall (0:ℂ) T, ‖p.derivative.eval z/p.eval z‖)/Real.pi := by
  classical
  have hsum : IntegrableOn (fun z : ℂ => ∑ j, ‖z-ξ j‖⁻¹) (closedBall 0 T) :=
    integrable_finset_sum _ (fun j _ => integrable_inverse_distance_closedBall (ξ j) 0 T hT)
  have hV := integrable_logDerivative_norm_disk p hp 0 T hT
  have hae : ∀ᵐ z : ℂ, p.eval z≠0 :=
    compl_mem_ae_iff.mpr ((Polynomial.finite_setOfPred_isRoot hp).measure_zero volume)
  have he : (∫ z in closedBall (0:ℂ) T, rootTriangleDefect ξ z)=
      (∫ z in closedBall (0:ℂ) T, ∑ j, ‖z-ξ j‖⁻¹)-
        (∫ z in closedBall (0:ℂ) T, ‖p.derivative.eval z/p.eval z‖) := by
    rw [← integral_sub hsum hV]
    apply integral_congr_ae
    filter_upwards [hae.filter_mono (ae_mono Measure.restrict_le_self)] with z hz
    rw [root_enumeration_logarithmic_derivative p ξ hξ z hz]
    simp only [rootTriangleDefect,norm_div,norm_one,one_div,norm_inv]
  have hs : (∫ z in closedBall (0:ℂ) T, ∑ j, ‖z-ξ j‖⁻¹) ≤ 
      2*Real.pi*(p.natDegree:ℝ)*T := by
    rw [integral_finset_sum _ (fun j _ => integrable_inverse_distance_closedBall (ξ j) 0 T hT)]
    have hh := Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => integral_inverse_distance_closedBall_le (ξ j) 0 T hT)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_comm,mul_left_comm,mul_assoc] using hh
  rw [he,sub_div]
  have hh := (div_le_div_of_nonneg_right hs Real.pi_pos.le)
  have heq : (2*Real.pi*(p.natDegree:ℝ)*T)/Real.pi=2*(p.natDegree:ℝ)*T := by
    field_simp
  rw [heq] at hh
  exact sub_le_sub_right hh _
end EHP
end
-- ===== EHP.SampledSine =====
section
open Real Finset Set
namespace EHP
def sampledSine (k : ℕ) (v : ℝ) : ℝ :=
  (∑ j ∈ Finset.range k, |Real.sin ((v+(j : ℝ)*Real.pi)/(k : ℝ))|)/(k : ℝ)
theorem continuous_sampledSine (k : ℕ) : Continuous (sampledSine k) := by
  unfold sampledSine
  fun_prop
theorem sampledSine_nonneg (k : ℕ) (v : ℝ) : 0 ≤ sampledSine k v := by
  unfold sampledSine
  positivity
theorem sampledSine_periodic (k : ℕ) (hk : 0   <   k) :
    Function.Periodic (sampledSine k) Real.pi := by
  intro v
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  let f (j : ℕ) : ℝ := |Real.sin ((v+(j : ℝ)*Real.pi)/(k : ℝ))|
  have hshift (j : ℕ) :
      |Real.sin ((v+Real.pi+(j : ℝ)*Real.pi)/(k : ℝ))| = f (j+1) := by
    dsimp [f]
    push_cast
    congr 2
    ring
  have hf : f k = f 0 := by
    dsimp [f]
    rw [show (v+(k : ℝ)*Real.pi)/(k : ℝ) = v/(k : ℝ)+Real.pi by field_simp,
      Real.sin_add_pi, abs_neg]
    simp
  have hs₁ := Finset.sum_range_succ f k
  have hs₂ := Finset.sum_range_succ' f k
  rw [hf] at hs₁
  unfold sampledSine
  simp_rw [hshift]
  change (∑ j ∈ Finset.range k, f (j+1))/(k : ℝ) =
    (∑ j ∈ Finset.range k, f j)/(k : ℝ)
  congr 1
  linarith
theorem sampledSine_formula (k : ℕ) (hk : 0   <   k) (v : ℝ)
    (hv : v ∈ Icc (0 : ℝ) Real.pi) :
    sampledSine k v = Real.cos ((v-Real.pi/2)/(k : ℝ)) /
      ((k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ)))) := by
  have hkR : (0 : ℝ)   <   k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hsin : 0   <   Real.sin (Real.pi/(2*(k : ℝ))) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · apply (div_lt_iff₀ (by positivity : 0   <   2*(k : ℝ))).mpr
      nlinarith [Real.pi_pos]
  have habs (j : ℕ) (hj : j ∈ Finset.range k) :
      |Real.sin ((v+(j : ℝ)*Real.pi)/(k : ℝ))| =
        Real.sin ((v+(j : ℝ)*Real.pi)/(k : ℝ)) := by
    apply abs_of_nonneg
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · apply div_nonneg _ hkR.le
      have hv0 := hv.1
      positivity
    · apply (div_le_iff₀ hkR).mpr
      have hjR : (j : ℝ)+1 ≤ k := by exact_mod_cast (Finset.mem_range.mp hj)
      nlinarith [hv.2, Real.pi_pos]
  have hs := Real.sin_mul_sum_sin k (Real.pi/(k : ℝ)) (v/(k : ℝ))
  have harg (j : ℕ) : Real.pi/(k : ℝ)*(j : ℝ)+v/(k : ℝ) =
      (v+(j : ℝ)*Real.pi)/(k : ℝ) := by ring
  have harg₁ : (k : ℝ)*(Real.pi/(k : ℝ))/2 = Real.pi/2 := by field_simp
  have harg₂ : ((k : ℝ)-1)*(Real.pi/(k : ℝ))/2+v/(k : ℝ) =
      Real.pi/2+(v-Real.pi/2)/(k : ℝ) := by field_simp; ring
  simp_rw [harg] at hs
  rw [harg₁, harg₂, Real.sin_pi_div_two, one_mul] at hs
  simp only [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two,
    one_mul, zero_mul, add_zero] at hs
  rw [show (Real.pi/(k : ℝ))/2 = Real.pi/(2*(k : ℝ)) by ring] at hs
  unfold sampledSine
  rw [Finset.sum_congr rfl habs]
  apply (eq_div_iff (mul_ne_zero hkR.ne' hsin.ne')).mpr
  rw [← mul_assoc, div_mul_cancel₀ _ hkR.ne']
  simpa only [mul_comm] using hs
theorem sampledSine_denominator_pos (k : ℕ) (hk : 0   <   k) :
    0   <   (k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ))) := by
  have hkR : (0 : ℝ)   <   k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  apply mul_pos hkR
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · apply (div_lt_iff₀ (by positivity : 0   <   2*(k : ℝ))).mpr
    nlinarith [Real.pi_pos]
theorem sampledSine_bounds (k : ℕ) (hk : 0   <   k) (v : ℝ) :
    Real.cos (Real.pi/(2*(k : ℝ)))/((k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ)))) ≤ 
      sampledSine k v ∧
    sampledSine k v ≤ 1/((k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ)))) := by
  obtain ⟨u,hu,he⟩ := (sampledSine_periodic k hk).exists_mem_Ico₀ Real.pi_pos v
  rw [he, sampledSine_formula k hk u ⟨hu.1,hu.2.le⟩]
  have hkR : (0 : ℝ)   <   k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ha : |(u-Real.pi/2)/(k : ℝ)| ≤ Real.pi/(2*(k : ℝ)) := by
    rw [abs_div, abs_of_pos hkR, show Real.pi/(2*(k : ℝ)) = (Real.pi/2)/(k : ℝ) by ring]
    apply (div_le_div_iff_of_pos_right hkR).mpr
    rw [abs_le]
    constructor <;> linarith [hu.1,hu.2]
  have hδ : Real.pi/(2*(k : ℝ)) ≤ Real.pi := by
    apply (div_le_iff₀ (by positivity : 0   <   2*(k : ℝ))).mpr
    nlinarith [Real.pi_pos]
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg ((u-Real.pi/2)/(k : ℝ))) hδ ha
  rw [Real.cos_abs] at hc
  exact ⟨div_le_div_of_nonneg_right hc (sampledSine_denominator_pos k hk).le,
    div_le_div_of_nonneg_right (Real.cos_le_one _) (sampledSine_denominator_pos k hk).le⟩
end EHP
end
-- ===== EHP.SampledFourier =====
section
open Real Set MeasureTheory
open scoped Real BigOperators
namespace EHP
theorem sampled_fourier_denominator_ne (k : ℕ) (hk : 0   <   k) (q : ℤ) :
    (1 : ℝ)-4*(k : ℝ)^2*(q : ℝ)^2 ≠ 0 := by
  by_cases hq : q = 0
  · simp [hq]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hq1 : (1 : ℝ) ≤ (q : ℝ)^2 := by
    have hq' : q ≤ -1 ∨ 1 ≤ q := by omega
    rcases hq' with hq' | hq'
    · have : (q : ℝ) ≤ -1 := by exact_mod_cast hq'
      nlinarith
    · have : (1 : ℝ) ≤ q := by exact_mod_cast hq'
      nlinarith
  have hk2 : (1 : ℝ) ≤ (k : ℝ)^2 := by nlinarith
  have hprod : (1 : ℝ) ≤ (k : ℝ)^2*(q : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk2) (sq_nonneg (q : ℝ))]
  nlinarith
def sampledSineCircle (k : ℕ) (hk : 0   <   k) : C(AddCircle Real.pi, ℂ) where
  toFun := ((sampledSine_periodic k hk).comp Complex.ofReal).lift
  continuous_toFun := continuous_coinduced_dom.mpr
    (Complex.continuous_ofReal.comp (continuous_sampledSine k))
@[simp] theorem sampledSineCircle_coe (k : ℕ) (hk : 0   <   k) (v : ℝ) :
    sampledSineCircle k hk (v : AddCircle Real.pi) = (sampledSine k v : ℂ) := by
  rfl
theorem sampled_fourier_integral (k : ℕ) (hk : 0   <   k) (q : ℤ) :
    (∫ v in (0 : ℝ)..Real.pi,
      Complex.exp (-2*Complex.I*(q : ℂ)*(v : ℂ))*(sampledSine k v : ℂ)) =
      2/(1-4*(k : ℂ)^2*(q : ℂ)^2) := by
  have hkR : (0 : ℝ)   <   k := by exact_mod_cast hk
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hdenC : (1 : ℂ)-4*(k : ℂ)^2*(q : ℂ)^2 ≠ 0 := by
    exact_mod_cast sampled_fourier_denominator_ne k hk q
  have hsR : Real.sin (Real.pi/(2*(k : ℝ))) ≠ 0 := by
    intro hz
    have hpos := sampledSine_denominator_pos k hk
    rw [hz,mul_zero] at hpos
    exact lt_irrefl _ hpos
  have hsC : Complex.sin ((Real.pi : ℂ)/(2*(k : ℂ))) ≠ 0 := by
    have hcast : (Real.sin (Real.pi/(2*(k : ℝ))) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hsR
    simpa only [Complex.ofReal_sin, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_natCast] using hcast
  let D : ℂ := (k : ℂ)*Complex.sin ((Real.pi : ℂ)/(2*(k : ℂ)))
  have hD : D ≠ 0 := mul_ne_zero hkC hsC
  let A (z : ℂ) := (z-(Real.pi : ℂ)/2)/(k : ℂ)
  let H (z : ℂ) := ((k : ℂ)*Complex.sin (A z)-
      2*Complex.I*(k : ℂ)^2*(q : ℂ)*Complex.cos (A z))*
    Complex.exp (-2*Complex.I*(q : ℂ)*z)/(D*(1-4*(k : ℂ)^2*(q : ℂ)^2))
  let g (v : ℝ) := Complex.exp (-2*Complex.I*(q : ℂ)*(v : ℂ))*Complex.cos (A v)/D
  have hd (z : ℂ) : HasDerivAt H
      (Complex.exp (-2*Complex.I*(q : ℂ)*z)*Complex.cos (A z)/D) z := by
    have hA : HasDerivAt A (1/(k : ℂ)) z :=
      ((hasDerivAt_id z).sub_const ((Real.pi : ℂ)/2)).div_const (k : ℂ)
    have hs := (Complex.hasDerivAt_sin (A z)).comp z hA
    have hc := (Complex.hasDerivAt_cos (A z)).comp z hA
    have he := (Complex.hasDerivAt_exp (-2*Complex.I*(q : ℂ)*z)).comp z
      ((hasDerivAt_id z).const_mul (-2*Complex.I*(q : ℂ)))
    have h := (((hs.const_mul (k : ℂ)).sub
      (hc.const_mul (2*Complex.I*(k : ℂ)^2*(q : ℂ)))).mul he).div_const
      (D*(1-4*(k : ℂ)^2*(q : ℂ)^2))
    convert h using 1
    all_goals try with_reducible_and_instances rfl
    all_goals try rfl
    dsimp only [Function.comp_apply, Pi.sub_apply]
    apply (div_eq_div_iff hD (mul_ne_zero hD hdenC)).mpr
    field_simp [hkC]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hi : IntervalIntegrable g volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    dsimp [g,A]
    fun_prop
  have hreplace : (∫ v in (0 : ℝ)..Real.pi,
      Complex.exp (-2*Complex.I*(q : ℂ)*(v : ℂ))*(sampledSine k v : ℂ)) =
      ∫ v in (0 : ℝ)..Real.pi, g v := by
    apply intervalIntegral.integral_congr
    intro v hv
    dsimp only
    rw [sampledSine_formula k hk v (by simpa only [uIcc_of_le Real.pi_pos.le] using hv)]
    dsimp [g,A,D]
    push_cast
    ring
  rw [hreplace, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ => (hd (v : ℂ)).comp_ofReal) hi]
  have he : Complex.exp (-2*Complex.I*(q : ℂ)*(Real.pi : ℂ)) = 1 := by
    convert Complex.exp_int_mul_two_pi_mul_I (-q) using 1
    push_cast
    congr 1
    ring
  dsimp [H,A]
  rw [he]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  rw [show ((Real.pi : ℂ)-(Real.pi : ℂ)/2)/(k : ℂ) =
      (Real.pi : ℂ)/(2*(k : ℂ)) by ring,
    show ((0 : ℂ)-(Real.pi : ℂ)/2)/(k : ℂ) =
      -((Real.pi : ℂ)/(2*(k : ℂ))) by ring,
    Complex.sin_neg, Complex.cos_neg]
  dsimp [D]
  rw [← sub_div]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero hkC hsC) hdenC) hdenC).mpr
  ring
end EHP
end
-- ===== EHP.Certificates.TrigTaylor =====
section
open scoped BigOperators
namespace EHP
/-- Integer derivatives at zero, in the order `(sin, cos)`. -/
def trigZeroCoeff : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n + 1 => ((trigZeroCoeff n).2, -(trigZeroCoeff n).1)
theorem trigZeroCoeff_spec (n : ℕ) :
    iteratedDeriv n Real.sin 0 = ((trigZeroCoeff n).1 : ℝ) ∧
    iteratedDeriv n Real.cos 0 = ((trigZeroCoeff n).2 : ℝ) := by
  induction n with
  | zero => simp [trigZeroCoeff]
  | succ n ih =>
    simp only [Real.iteratedDeriv_add_one_sin, Real.iteratedDeriv_add_one_cos,
      Pi.neg_apply, trigZeroCoeff, Int.cast_neg]
    exact ⟨ih.2, congrArg Neg.neg ih.1⟩
def sinTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((trigZeroCoeff k).1 : ℝ) * x ^ k / (k.factorial : ℝ)
/-- A Taylor bound with the factorial of the first omitted degree. -/
theorem taylor_at_zero_bound (f : ℝ → ℝ) (n : ℕ) (x : ℝ)
    (hf : ContDiff ℝ ⊤ f) (hb : ∀ y, |iteratedDeriv (n + 1) f y| ≤ 1) :
    |f x - ∑ k ∈ Finset.range (n + 1),
      iteratedDeriv k f 0 * x ^ k / (k.factorial : ℝ)| ≤ 
        |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  by_cases hx : x = 0
  · subst x
    have hz : (∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f 0 * (0 : ℝ) ^ k / (k.factorial : ℝ)) = f 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k hk hk0
        simp [zero_pow hk0]
      · simp
    rw [hz]
    simp
  have hneq : (0 : ℝ) ≠ x := Ne.symm hx
  have hT := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hneq
    ((hf.of_le (by simp)).contDiffOn)
  obtain ⟨y, _, hy⟩ := hT
  have hpoly : taylorWithinEval f n (Set.uIcc 0 x) 0 x =
      ∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f 0 * x ^ k / (k.factorial : ℝ) := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k hk
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hneq)
      ((hf.of_le (by simp)).contDiffAt) (Set.left_mem_uIcc)]
    simp only [sub_zero, smul_eq_mul]
    ring
  rw [hpoly, sub_zero] at hy
  rw [hy, abs_div, abs_mul, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (n + 1).factorial : (0 : ℝ) ≤ _)]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) (hb y))
    (Nat.cast_nonneg _)
theorem sinTaylor_error (n : ℕ) (x : ℝ) :
    |Real.sin x - sinTaylor n x| ≤ |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  simpa only [sinTaylor, (trigZeroCoeff_spec _).1] using
    taylor_at_zero_bound Real.sin n x Real.contDiff_sin
      (Real.abs_iteratedDeriv_sin_le_one (n + 1))
end EHP
end
-- ===== EHP.SampledFourierSeries =====
section
open Real Set MeasureTheory Filter
open scoped Real BigOperators
namespace EHP
local instance : Fact (0  <  Real.pi) := ⟨Real.pi_pos⟩
theorem sampledSineCircle_fourierCoeff (k : ℕ) (hk : 0   <   k) (q : ℤ) :
    fourierCoeff (sampledSineCircle k hk) q =
      ((2/(Real.pi*(1-4*(k : ℝ)^2*(q : ℝ)^2)) : ℝ) : ℂ) := by
  rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add]
  have hfourier (v : ℝ) : @fourier Real.pi (-q) (v : AddCircle Real.pi) =
      Complex.exp (-2*Complex.I*(q : ℂ)*(v : ℂ)) := by
    rw [fourier_coe_apply]
    congr 1
    push_cast
    field_simp
  simp_rw [hfourier, sampledSineCircle_coe, smul_eq_mul]
  rw [sampled_fourier_integral k hk q]
  push_cast
  rw [Complex.real_smul]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring
theorem sampled_fourier_coefficient_norm_bound (k : ℕ) (hk : 0   <   k)
    (q : ℤ) (hq : q ≠ 0) :
    ‖fourierCoeff (sampledSineCircle k hk) q‖ ≤ 
      (2/Real.pi)*(1/(q : ℝ)^2) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hq1 : (1 : ℝ) ≤ (q : ℝ)^2 := by
    have hq' : q ≤ -1 ∨ 1 ≤ q := by omega
    rcases hq' with hq' | hq'
    · have : (q : ℝ) ≤ -1 := by exact_mod_cast hq'
      nlinarith
    · have : (1 : ℝ) ≤ q := by exact_mod_cast hq'
      nlinarith
  have hk2 : (1 : ℝ) ≤ (k : ℝ)^2 := by nlinarith
  have hprod : (q : ℝ)^2 ≤ (k : ℝ)^2*(q : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk2) (sq_nonneg (q : ℝ))]
  have hneg : (1 : ℝ)-4*(k : ℝ)^2*(q : ℝ)^2   <   0 := by nlinarith
  rw [sampledSineCircle_fourierCoeff, Complex.norm_real, Real.norm_eq_abs,
    abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_neg hneg]
  rw [abs_of_pos (by norm_num : (0 : ℝ)   <   2)]
  rw [show -((1 : ℝ)-4*(k : ℝ)^2*(q : ℝ)^2)=4*(k : ℝ)^2*(q : ℝ)^2-1 by ring]
  calc
    _ = (2/Real.pi)*(1/(4*(k : ℝ)^2*(q : ℝ)^2-1)) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
theorem summable_sampled_fourier_coefficients (k : ℕ) (hk : 0   <   k) :
    Summable (fourierCoeff (sampledSineCircle k hk)) := by
  have hs := (Real.summable_one_div_int_pow.mpr (by norm_num : 1   <   (2 : ℕ))).mul_left
    (2/Real.pi)
  apply hs.of_norm_bounded_eventually
  filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ)] with q hq
  exact sampled_fourier_coefficient_norm_bound k hk q hq
theorem sampledSine_complex_fourier_series (k : ℕ) (hk : 0   <   k) (v : ℝ) :
    HasSum (fun q : ℤ =>
      (((2/(Real.pi*(1-4*(k : ℝ)^2*(q : ℝ)^2)) : ℝ) : ℂ)*
        Complex.exp (2*Complex.I*(q : ℂ)*(v : ℂ))))
      (sampledSine k v : ℂ) := by
  have h := has_pointwise_sum_fourier_series_of_summable
    (summable_sampled_fourier_coefficients k hk) (v : AddCircle Real.pi)
  rw [sampledSineCircle_coe] at h
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  all_goals try rfl
  funext q
  rw [sampledSineCircle_fourierCoeff, smul_eq_mul, fourier_coe_apply]
  congr 2
  field_simp
theorem sampledSine_real_fourier_series (k : ℕ) (hk : 0   <   k) (v : ℝ) :
    HasSum (fun q : ℤ =>
      (2/(Real.pi*(1-4*(k : ℝ)^2*(q : ℝ)^2)))*Real.cos (2*(q : ℝ)*v))
      (sampledSine k v) := by
  have h := Complex.hasSum_re (sampledSine_complex_fourier_series k hk v)
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  all_goals try rfl
  funext q
  rw [Complex.re_ofReal_mul, Complex.exp_re]
  norm_num [Complex.mul_re, Complex.mul_im]
theorem sampledSine_cosine_series (k : ℕ) (hk : 0   <   k) (v : ℝ) :
    HasSum (fun q : ℕ =>
      (4/(Real.pi*(4*(k : ℝ)^2*((q : ℝ)+1)^2-1)))*
        Real.cos (2*((q : ℝ)+1)*v))
      (2/Real.pi-sampledSine k v) := by
  have h := (sampledSine_real_fourier_series k hk v).nat_add_neg
  have hs := (hasSum_nat_add_iff' 1).mpr h
  have hn := hs.neg
  convert hn using 1
  all_goals try with_reducible_and_instances rfl
  all_goals try rfl
  · funext q
    push_cast
    rw [show 2*(-((q : ℝ)+1))*v = -(2*((q : ℝ)+1)*v) by ring, Real.cos_neg]
    simp only [neg_sq]
    rw [show (1 : ℝ)-4*(k : ℝ)^2*((q : ℝ)+1)^2 =
      -(4*(k : ℝ)^2*((q : ℝ)+1)^2-1) by ring, mul_neg, div_neg]
    ring
  · norm_num
theorem sampledSine_cosine_coefficient_sum (k : ℕ) (hk : 0   <   k) :
    HasSum (fun q : ℕ => 4/(Real.pi*(4*(k : ℝ)^2*((q : ℝ)+1)^2-1)))
      (2/Real.pi-Real.cos (Real.pi/(2*(k : ℝ)))/
        ((k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ))))) := by
  have h := sampledSine_cosine_series k hk 0
  rw [sampledSine_formula k hk 0 ⟨le_rfl,Real.pi_pos.le⟩] at h
  rw [show ((0 : ℝ)-Real.pi/2)/(k : ℝ)=-(Real.pi/(2*(k : ℝ))) by ring,
    Real.cos_neg] at h
  simpa only [mul_zero,Real.cos_zero,mul_one] using h
end EHP
end
-- ===== EHP.SampledInterior =====
section
open Polynomial Complex MeasureTheory Filter Set Metric Finset
open scoped Topology ENNReal NNReal
namespace EHP
theorem sampledSine_upper_error_nonneg (k : ℕ) (hk : 0   <   k) :
    0 ≤ 1/((k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ))))-2/Real.pi := by
  have hd := sampledSine_denominator_pos k hk
  have hkR : (0 : ℝ)   <   k := by exact_mod_cast hk
  have hsin := Real.sin_le (by positivity : 0 ≤ Real.pi/(2*(k : ℝ)))
  have he : (k : ℝ)*(Real.pi/(2*(k : ℝ)))=Real.pi/2 := by field_simp
  have hD : (k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ))) ≤ Real.pi/2 := by
    calc
      _ ≤ (k : ℝ)*(Real.pi/(2*(k : ℝ))) := mul_le_mul_of_nonneg_left hsin hkR.le
      _ = _ := he
  apply sub_nonneg.mpr
  apply (div_le_div_iff₀ Real.pi_pos hd).mpr
  linarith
theorem sampled_interior_integrable (p : ℂ[X]) (hp : p≠0) (k : ℕ) (hk : 0   <   k)
    (ψ R : ℝ) (hR : 0   <   R) :
    IntegrableOn (fun z : ℂ => ‖p.derivative.eval z/p.eval z‖*
      (sampledSine k (ψ-(p.eval z).arg+(k : ℝ)*(p.derivative.eval z/p.eval z).arg)-
        2/Real.pi)) (closedBall 0 R) := by
  have hm : Measurable (fun z : ℂ => sampledSine k
      (ψ-(p.eval z).arg+(k : ℝ)*(p.derivative.eval z/p.eval z).arg)) :=
    (continuous_sampledSine k).measurable.comp (by fun_prop)
  let C := 1/((k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ))))+2/Real.pi
  apply ((integrable_logDerivative_norm_disk p hp 0 R hR).mul_const C).mono'
    ((show Measurable (fun z : ℂ => ‖p.derivative.eval z/p.eval z‖) by fun_prop).mul
      (hm.sub measurable_const)).aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  simp only [Pi.mul_apply,Pi.sub_apply]
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (norm_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ |sampledSine k (ψ-(p.eval z).arg+(k : ℝ)*(p.derivative.eval z/p.eval z).arg)|+
        |2/Real.pi| := abs_sub _ _
    _ ≤ C := by
      rw [abs_of_nonneg (sampledSine_nonneg _ _),abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2/Real.pi)]
      dsimp only [C]
      linarith [(sampledSine_bounds k hk (ψ-(p.eval z).arg+
        (k : ℝ)*(p.derivative.eval z/p.eval z).arg)).2]
end EHP
end
-- ===== EHP.RootResolvent =====
section
open Polynomial Complex MeasureTheory Filter Set Finset
open scoped Topology ENNReal NNReal
namespace EHP
def rootProduct {m : ℕ} (ξ : Fin m → ℂ) (t : ℂ) : ℂ :=
  ∏ j, (1-ξ j*t)
def rootResolvent {m : ℕ} (ξ : Fin m → ℂ) (t : ℂ) : ℂ :=
  (∑ j, (1-ξ j*t)⁻¹)/(m : ℂ)
theorem inverse_disk_nonzero (v : ℂ) (r : ℝ) (hr1 : r   <   1) (hv : ‖v‖ ≤ r) :
    1-v≠0 := by
  intro h
  have he : v=1 := (sub_eq_zero.mp h).symm
  rw [he,norm_one] at hv
  linarith
theorem inverse_disk_realpart_bound (v : ℂ) (r : ℝ)
    (hr : 0 ≤ r) (hr1 : r   <   1) (hv : ‖v‖ ≤ r) :
    1/(1+r) ≤ ((1-v)⁻¹).re := by
  have hne := inverse_disk_nonzero v r hr1 hv
  have hd : 0   <   Complex.normSq (1-v) := Complex.normSq_pos.mpr hne
  have hs : Complex.normSq v ≤ r^2 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg v]
  have hre : -r ≤ v.re := by
    have hh := (abs_le.mp ((Complex.abs_re_le_norm v).trans hv)).1
    exact hh
  have hprod : 0 ≤ (1-r)*(v.re+r) := mul_nonneg (by linarith) (by linarith)
  have he : Complex.normSq (1-v)=1-2*v.re+Complex.normSq v := by
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
    ring
  rw [Complex.inv_re]
  change 1/(1+r) ≤ (1-v).re/Complex.normSq (1-v)
  apply (div_le_div_iff₀ (by positivity : 0   <   1+r) hd).mpr
  rw [he,Complex.sub_re,Complex.one_re]
  nlinarith
theorem inverse_disk_norm_bound (v : ℂ) (r : ℝ)
    (hr1 : r   <   1) (hv : ‖v‖ ≤ r) :
    ‖(1-v)⁻¹‖ ≤ 1/(1-r) := by
  have hnorm : 1-r ≤ ‖1-v‖ := by
    have hh := norm_sub_norm_le (1 : ℂ) v
    rw [norm_one] at hh
    linarith
  rw [norm_inv,one_div]
  exact inv_anti₀ (by linarith : 0   <   1-r) hnorm
theorem rootProduct_bounds {m : ℕ} (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1)
    (t : ℂ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r   <   1) (ht : ‖t‖ ≤ r) :
    (1-r)^m ≤ ‖rootProduct ξ t‖ ∧ ‖rootProduct ξ t‖ ≤ (1+r)^m := by
  have hv (j : Fin m) : ‖ξ j*t‖ ≤ r := by
    rw [norm_mul]
    nlinarith [hξ j,norm_nonneg (ξ j),norm_nonneg t]
  have hlow (j : Fin m) : 1-r ≤ ‖1-ξ j*t‖ := by
    have hh := norm_sub_norm_le (1 : ℂ) (ξ j*t)
    rw [norm_one] at hh
    linarith [hv j]
  have hupp (j : Fin m) : ‖1-ξ j*t‖ ≤ 1+r := by
    have hh := norm_sub_le (1 : ℂ) (ξ j*t)
    rw [norm_one] at hh
    linarith [hv j]
  unfold rootProduct
  rw [norm_prod]
  constructor
  · have he := Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Fin m => 1-r)
      (g := fun j => ‖1-ξ j*t‖) (fun _ _ => by linarith : ∀ j ∈ Finset.univ, 0 ≤ (fun _ : Fin m => 1-r) j)
      (fun j _ => hlow j)
    simpa using he
  · have he := Finset.prod_le_prod (s := Finset.univ) (f := fun j : Fin m => ‖1-ξ j*t‖)
      (g := fun _ => 1+r) (fun j _ => norm_nonneg _) (fun j _ => hupp j)
    simpa using he
theorem rootResolvent_realpart_bound {m : ℕ} (hm : 0   <   m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1)
    (t : ℂ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r   <   1) (ht : ‖t‖ ≤ r) :
    1/(1+r) ≤ (rootResolvent ξ t).re := by
  have hmR : (0 : ℝ)   <   m := by exact_mod_cast hm
  have hv (j : Fin m) : ‖ξ j*t‖ ≤ r := by
    rw [norm_mul]
    nlinarith [hξ j,norm_nonneg (ξ j),norm_nonneg t]
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => inverse_disk_realpart_bound (ξ j*t) r hr hr1 (hv j))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have he : (rootResolvent ξ t).re = (∑ j, ((1-ξ j*t)⁻¹).re)/(m : ℝ) := by
    simp only [rootResolvent,Complex.div_natCast_re,Complex.re_sum]
  rw [he]
  apply (le_div_iff₀ hmR).mpr
  nlinarith
theorem rootResolvent_norm_bounds {m : ℕ} (hm : 0   <   m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1)
    (t : ℂ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r   <   1) (ht : ‖t‖ ≤ r) :
    1/(1+r) ≤ ‖rootResolvent ξ t‖ ∧ ‖rootResolvent ξ t‖ ≤ 1/(1-r) := by
  constructor
  · exact (rootResolvent_realpart_bound hm ξ hξ t r hr hr1 ht).trans (Complex.re_le_norm _)
  · have hmR : (0 : ℝ)   <   m := by exact_mod_cast hm
    have hv (j : Fin m) : ‖ξ j*t‖ ≤ r := by
      rw [norm_mul]
      nlinarith [hξ j,norm_nonneg (ξ j),norm_nonneg t]
    have hs := Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => inverse_disk_norm_bound (ξ j*t) r hr1 (hv j))
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
    rw [rootResolvent,norm_div,Complex.norm_natCast]
    apply (div_le_iff₀ hmR).mpr
    exact (norm_sum_le _ _).trans (by nlinarith [hs])
end EHP
end
-- ===== EHP.Deformation.SquareRoot =====
section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
theorem analytic_polynomial_lift_of_regular (P : ℂ[X]) (f g : ℂ → ℂ)
    (U : Set ℂ) (hU : IsOpen U) (hf : ContinuousOn f U)
    (hg : AnalyticOnNhd ℂ g U) (hcomp : ∀ z ∈ U, P.eval (f z) = g z)
    (hregular : ∀ z ∈ U, P.derivative.eval (f z) ≠ 0) : AnalyticOnNhd ℂ f U := by
  apply DifferentiableOn.analyticOnNhd _ hU
  intro z hz
  have hp := P.hasStrictDerivAt (f z)
  let inv := hp.localInverse P.eval (P.derivative.eval (f z)) (f z) (hregular z hz)
  have hinv : DifferentiableAt ℂ inv (g z) := by
    rw [← hcomp z hz]
    exact (hp.to_localInverse (hregular z hz)).hasDerivAt.differentiableAt
  have he : f =ᶠ[𝓝 z] fun w => inv (g w) := by
    have H := (hf.continuousAt (hU.mem_nhds hz)).tendsto.eventually
      (hp.eventually_left_inverse (hregular z hz))
    filter_upwards [H, hU.mem_nhds hz] with w hw hwU
    rw [hcomp w hwU] at hw
    exact hw.symm
  exact ((hinv.comp z (hg z hz).differentiableAt).congr_of_eventuallyEq he).differentiableWithinAt
/-- A nonvanishing holomorphic function on a disk with value one at
the center has a holomorphic square root normalized to one there. -/
theorem exists_normalized_analytic_square_root (J : ℂ → ℂ) (R : ℝ) (hR : 0   <   R)
    (hJ : AnalyticOnNhd ℂ J (ball (0 : ℂ) R))
    (hne : ∀ β ∈ ball (0 : ℂ) R, J β ≠ 0) (hJ0 : J 0 = 1) :
    ∃ H : ℂ → ℂ, H 0 = 1 ∧ AnalyticOnNhd ℂ H (ball (0 : ℂ) R) ∧
      ∀ β ∈ ball (0 : ℂ) R, H β ^ 2 = J β ∧ H β ≠ 0 ∧ ‖H β‖ ^ 2 = ‖J β‖ := by
  have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  have hsc : IsSimplyConnected (ball (0 : ℂ) R) := by
    have : ContractibleSpace (ball (0 : ℂ) R) := contractibleSpace_ball hR
    change SimplyConnectedSpace (ball (0 : ℂ) R)
    exact inferInstance
  obtain ⟨g, hgc, hgp⟩ := Complex.exists_continuousOn_pow_eq hsc isOpen_ball hJ.continuousOn
    (by rintro ⟨β, hβ, he⟩; exact hne β hβ he) (by norm_num : (2 : ℕ) ≠ 0)
  have hg0p : g 0 ^ 2 = 1 := by rw [hgp, hJ0]
  have hgn (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) : g β ≠ 0 := by
    intro he
    have H := hgp β
    simp only [he, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at H
    exact hne β hβ H.symm
  have hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) R) := by
    apply analytic_polynomial_lift_of_regular (X ^ 2) g J _ isOpen_ball hgc hJ
    · intro β _
      simpa only [eval_pow, eval_X] using hgp β
    · intro β hβ
      simpa using mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (hgn β hβ)
  refine ⟨fun β => g β / g 0, div_self (hgn 0 h0), hga.div_const (c := g 0), ?_⟩
  intro β hβ
  have hp : (g β / g 0) ^ 2 = J β := by rw [div_pow, hgp, hg0p, div_one]
  refine ⟨hp, div_ne_zero (hgn β hβ) (hgn 0 h0), ?_⟩
  rw [← norm_pow, hp]
end EHP
end
-- ===== EHP.RootResolventAnalytic =====
section
open Polynomial Complex MeasureTheory Filter Set Metric Finset
open scoped Topology ENNReal NNReal
namespace EHP
theorem rootProduct_analytic {m : ℕ} (ξ : Fin m → ℂ) (t : ℂ) :
    AnalyticAt ℂ (rootProduct ξ) t := by
  exact Finset.analyticAt_fun_prod _ (fun j _ => analyticAt_const.sub
    (analyticAt_const.mul analyticAt_id))
theorem rootProduct_ne_zero {m : ℕ} (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1)
    (t : ℂ) (ht : ‖t‖   <   1) : rootProduct ξ t≠0 := by
  have h := (rootProduct_bounds ξ hξ t ‖t‖ (norm_nonneg t) ht le_rfl).1
  exact norm_ne_zero_iff.mp (ne_of_gt ((pow_pos (by linarith : 0   <   1-‖t‖) m).trans_le h))
theorem rootResolvent_analytic {m : ℕ} (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) :
    AnalyticOnNhd ℂ (rootResolvent ξ) (ball (0 : ℂ) 1) := by
  intro t ht
  apply AnalyticAt.div_const
  apply Finset.analyticAt_fun_sum
  intro j hj
  apply (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).inv
  apply inverse_disk_nonzero (ξ j*t) ‖t‖ (mem_ball_zero_iff.mp ht)
  rw [norm_mul]
  nlinarith [hξ j,norm_nonneg t,norm_nonneg (ξ j)]
theorem rootResolvent_ne_zero {m : ℕ} (hm : 0   <   m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (t : ℂ) (ht : ‖t‖   <   1) :
    rootResolvent ξ t≠0 := by
  have h := rootResolvent_realpart_bound hm ξ hξ t ‖t‖ (norm_nonneg t) ht le_rfl
  have hp : 0   <   (rootResolvent ξ t).re := (by positivity : 0   <   1/(1+‖t‖)).trans_le h
  intro he
  rw [he,Complex.zero_re] at hp
  exact lt_irrefl _ hp
theorem rootResolvent_zero {m : ℕ} (hm : 0   <   m) (ξ : Fin m → ℂ) :
    rootResolvent ξ 0=1 := by
  have hmC : (m : ℂ)≠0 := by exact_mod_cast hm.ne'
  simp [rootResolvent,hmC]
theorem rootResolvent_square_root {m : ℕ} (hm : 0   <   m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) :
    ∃ H : ℂ → ℂ, H 0=1 ∧ AnalyticOnNhd ℂ H (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1, H t^2=rootResolvent ξ t ∧ H t≠0 ∧
        ‖H t‖^2=‖rootResolvent ξ t‖ := by
  exact exists_normalized_analytic_square_root (rootResolvent ξ) 1 zero_lt_one
    (rootResolvent_analytic ξ hξ)
    (fun t ht => rootResolvent_ne_zero hm ξ hξ t (mem_ball_zero_iff.mp ht))
    (rootResolvent_zero hm ξ)
theorem rootProduct_polynomial_identity (p : ℂ[X]) (hp : p.Monic)
    (ξ : Fin p.natDegree → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots)
    (z : ℂ) (hz : z≠0) : p.eval z=z^p.natDegree*rootProduct ξ z⁻¹ := by
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots_of_monic hp,← hξ]
  simp only [Multiset.map_coe,List.map_ofFn,Multiset.prod_coe,List.prod_ofFn,Function.comp_apply]
  have he (j : Fin p.natDegree) : z-ξ j=z*(1-ξ j*z⁻¹) := by field_simp
  simp_rw [he]
  rw [Finset.prod_mul_distrib]
  simp [rootProduct]
theorem rootResolvent_logDerivative (p : ℂ[X]) (hp : p.Monic)
    (hn : 0   <   p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (z : ℂ) (hz : 1   <   ‖z‖) :
    p.derivative.eval z/p.eval z = (p.natDegree : ℂ)*rootResolvent ξ z⁻¹/z := by
  have hz0 : z≠0 := norm_ne_zero_iff.mp (by linarith : ‖z‖≠0)
  have ht : ‖z⁻¹‖   <   1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz
  have hpz : p.eval z≠0 := by
    rw [rootProduct_polynomial_identity p hp ξ hξ z hz0]
    exact mul_ne_zero (pow_ne_zero _ hz0) (rootProduct_ne_zero ξ hunit _ ht)
  have hm : (p.natDegree : ℂ)≠0 := by exact_mod_cast hn.ne'
  rw [root_enumeration_logarithmic_derivative p ξ hξ z hpz,rootResolvent,
    mul_div_cancel₀ _ hm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have hne : z-ξ j≠0 := by
    intro he
    have heq := sub_eq_zero.mp he
    rw [heq] at hz
    linarith [hunit j]
  have hden : 1-ξ j*z⁻¹≠0 := inverse_disk_nonzero _ ‖z⁻¹‖ ht (by
    rw [norm_mul]; nlinarith [hunit j,norm_nonneg (ξ j),norm_nonneg z⁻¹])
  field_simp
end EHP
end
-- ===== EHP.AnnulusAverage =====
section
open Complex MeasureTheory Filter Set Metric Real
open scoped Topology ComplexConjugate
namespace EHP
theorem circleAverage_eq_on_annulus (f : ℂ → ℂ) (r R : ℝ)
    (hr : 0   <   r) (hrR : r ≤ R)
    (hf : ∀ z ∈ closedBall (0 : ℂ) R \ ball 0 r, AnalyticAt ℂ f z) :
    circleAverage f 0 R = circleAverage f 0 r := by
  rw [circleAverage_eq_circleIntegral (hr.trans_le hrR).ne',
    circleAverage_eq_circleIntegral hr.ne']
  congr 1
  apply Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
    hr hrR (s := ∅) Set.countable_empty
  · exact fun z hz => (hf z hz).continuousAt.continuousWithinAt
  · intro z hz
    exact (hf z ⟨ball_subset_closedBall hz.1.1,
      fun h => hz.1.2 (ball_subset_closedBall h)⟩).differentiableAt
theorem norm_circleAverage_le_on_sphere (f : ℂ → ℂ) (R B : ℝ) (hR : 0   <   R)
    (hf : ContinuousOn f (sphere 0 R)) (hB : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ B) :
    ‖circleAverage f 0 R‖ ≤ B := by
  have hh : ‖circleAverage f 0 R‖ ≤ circleAverage (fun z => ‖f z‖) 0 R := by
    rw [circleAverage_def, circleAverage_def, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le), smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le) (inv_nonneg.mpr Real.two_pi_pos.le)
  apply hh.trans
  apply circleAverage_mono_on_of_le_circle
  · exact ContinuousOn.circleIntegrable hR.le hf.norm
  · simpa only [abs_of_pos hR] using hB
theorem circleAverage_annulus_bound (f : ℂ → ℂ) (R B : ℝ) (hR : 1 ≤ R)
    (hf : ∀ z ∈ closedBall (0 : ℂ) R \ ball 0 1, AnalyticAt ℂ f z)
    (hB : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ B) :
    ‖circleAverage f 0 1‖ ≤ B := by
  rw [← circleAverage_eq_on_annulus f 1 R zero_lt_one hR hf]
  apply norm_circleAverage_le_on_sphere f R B (lt_of_lt_of_le zero_lt_one hR) _ hB
  intro z hz
  have hn : ‖z‖=R := mem_sphere_zero_iff_norm.mp hz
  apply (hf z ?_).continuousAt.continuousWithinAt
  constructor
  · exact mem_closedBall_zero_iff.mpr hn.le
  · simpa only [mem_ball_zero_iff,hn,not_lt] using hR
theorem analytic_conjugate_reflection (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) :
    AnalyticOnNhd ℂ (fun z => conj (f (conj z))) (ball (0 : ℂ) 1) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  intro z hz
  have hc : conj z ∈ ball (0 : ℂ) 1 := by simpa only [mem_ball_zero_iff,norm_conj] using hz
  have hd := (hf (conj z) hc).differentiableAt.conj_conj
  simpa only [conj_conj,Function.comp_apply] using! hd.differentiableWithinAt
end EHP
end
-- ===== EHP.RootExteriorModes =====
section
open Complex Real MeasureTheory Filter Set Metric Finset
open scoped Topology ComplexConjugate
namespace EHP
def exteriorModePlus {m : ℕ} (ξ : Fin m → ℂ) (H : ℂ → ℂ) (k q : ℕ) (t : ℂ) : ℂ :=
  H t * (rootResolvent ξ t ^ k / rootProduct ξ t)^q
def exteriorModeMinus {m : ℕ} (ξ : Fin m → ℂ) (H : ℂ → ℂ) (k q : ℕ) (t : ℂ) : ℂ :=
  H t * (rootProduct ξ t / rootResolvent ξ t ^ k)^q
theorem exterior_modes_analytic {m : ℕ} (hm : 0   <   m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (H : ℂ → ℂ)
    (hH : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1)) (k q : ℕ) :
    AnalyticOnNhd ℂ (exteriorModePlus ξ H k q) (ball (0 : ℂ) 1) ∧
    AnalyticOnNhd ℂ (exteriorModeMinus ξ H k q) (ball (0 : ℂ) 1) := by
  constructor <;> intro t ht
  · exact (hH t ht).mul (((rootResolvent_analytic ξ hξ t ht).pow k).div
      (rootProduct_analytic ξ t) (rootProduct_ne_zero ξ hξ t (mem_ball_zero_iff.mp ht)) |>.pow q)
  · exact (hH t ht).mul (((rootProduct_analytic ξ t).div
      ((rootResolvent_analytic ξ hξ t ht).pow k)
      (pow_ne_zero k (rootResolvent_ne_zero hm ξ hξ t (mem_ball_zero_iff.mp ht)))).pow q)
end EHP
end
-- ===== EHP.ComplexPhasePowers =====
section
open Complex Real
open scoped ComplexConjugate
namespace EHP
theorem exp_twice_arg (z : ℂ) (hz : z≠0) :
    Complex.exp (2*(z.arg : ℂ)*Complex.I)=z/conj z := by
  have hn : (‖z‖ : ℂ)≠0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have he : Complex.exp ((z.arg : ℂ)*Complex.I)=z/(‖z‖ : ℂ) := by
    apply (eq_div_iff hn).mpr
    simpa only [mul_comm] using Complex.norm_mul_exp_arg_mul_I z
  have hc : Complex.exp (-((z.arg : ℂ)*Complex.I))=conj z/(‖z‖ : ℂ) := by
    have hh := congrArg (conj : ℂ → ℂ) he
    simpa only [map_div₀,Complex.conj_ofReal,← Complex.exp_conj,map_mul,Complex.conj_I,
      mul_neg,neg_mul] using hh
  rw [show 2*(z.arg : ℂ)*Complex.I=(z.arg : ℂ)*Complex.I-
    (-((z.arg : ℂ)*Complex.I)) by ring,Complex.exp_sub,he,hc]
  field_simp
theorem exp_phase_difference (V G : ℂ) (hV : V≠0) (hG : G≠0) (k q : ℕ) :
    Complex.exp (2*(q : ℂ)*(((k : ℝ)*V.arg-G.arg : ℝ) : ℂ)*Complex.I)=
      ((V/conj V)^k/(G/conj G))^q := by
  rw [show 2*(q : ℂ)*(((k : ℝ)*V.arg-G.arg : ℝ) : ℂ)*Complex.I=
    (q : ℂ)*((k : ℂ)*(2*(V.arg : ℂ)*Complex.I)-2*(G.arg : ℂ)*Complex.I) by
      push_cast; ring]
  rw [Complex.exp_nat_mul,Complex.exp_sub,Complex.exp_nat_mul,
    exp_twice_arg V hV,exp_twice_arg G hG]
theorem sqrt_mode_product (A B H : ℂ) (hH : ‖H‖^2=‖A‖) (k q : ℕ) :
    (H*(A^k/B)^q)*conj (H*(B/A^k)^q)=
      (‖A‖ : ℂ)*((A/conj A)^k/(B/conj B))^q := by
  simp only [map_mul,map_pow,map_div₀]
  have hn : H*conj H=(‖A‖ : ℂ) := by
    rw [Complex.mul_conj',← Complex.ofReal_pow,hH]
  calc
    _ = (H*conj H)*((A^k/B)*(conj B/conj A^k))^q := by
      rw [mul_pow]; ring
    _ = _ := by
      rw [hn]
      congr 2
      rw [div_pow,div_div]
      simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
      ring
end EHP
end
-- ===== EHP.FiniteRootDiskGrowth =====
section
open Complex Polynomial Finset
namespace EHP
/-- The mixed term in the mean square vanishes at the barycenter. -/
theorem centered_sum_squared_distances {m : ℕ} (ξ : Fin m → ℂ) (hc : ∑ i, ξ i=0) (z : ℂ) :
    (∑ i, ‖z-ξ i‖^2)=(m:ℝ)*‖z‖^2+∑ i, ‖ξ i‖^2 := by
  simp only [norm_sub_sq_real,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum,
    ←inner_sum,hc,inner_zero_right,mul_zero,sub_zero]
end EHP
end
-- ===== EHP.CenteredContourFactors =====
section
open Finset Complex Real MeasureTheory Set Metric
namespace EHP
/-- The product on the outer contour is controlled by its quadratic mean.
The linear term in the mean vanishes because the roots are centered. -/
theorem rootProduct_le_mean_square {m : ℕ} (hm : 0 < m) (ξ : Fin m → ℂ)
    (hc : ∑ i, ξ i=0) (t : ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hs : (∑ i, ‖ξ i*t‖^2) ≤ (m:ℝ)*(B^2-1)) :
    ‖rootProduct ξ t‖ ≤ B^m := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hcent : (∑ i, ξ i*t)=0 := by rw [←sum_mul,hc,zero_mul]
  have hsum := centered_sum_squared_distances (fun i => ξ i*t) hcent 1
  simp only [norm_one,one_pow,mul_one] at hsum
  have hmean : (∑ i, ‖1-ξ i*t‖^2)/(m:ℝ) ≤ B^2 := by
    apply (div_le_iff₀ hmR).mpr
    linarith only [hsum,hs]
  let a := fun i => ‖1-ξ i*t‖^2
  have h := Real.geom_mean_le_arith_mean univ (fun _ : Fin m => (1:ℝ)) a
    (fun _ _ => zero_le_one) (by simpa using hmR) (fun i _ => sq_nonneg _)
  simp only [Real.rpow_one,one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  have hprod := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.prod_nonneg (fun _ _ => sq_nonneg _)) _)
    (h.trans hmean) m
  rw [Real.rpow_inv_natCast_pow (Finset.prod_nonneg (fun _ _ => sq_nonneg _)) hm.ne'] at hprod
  apply (sq_le_sq₀ (norm_nonneg _) (pow_nonneg hB m)).mp
  simpa only [rootProduct,norm_prod,Finset.prod_pow,a,←pow_mul,mul_comm m 2] using hprod
theorem centered_rootProduct_unit {m : ℕ} (hm : 0 < m) (ξ : Fin m → ℂ)
    (hξ : ∀ j, ‖ξ j‖ ≤ 1) (hc : ∑ i, ξ i=0) (t : ℂ) (ht : ‖t‖ ≤ 1) :
    ‖rootProduct ξ t‖ ≤ (17/12:ℝ)^m := by
  apply rootProduct_le_mean_square hm ξ hc t _ (by norm_num)
  have hh : (∑ i, ‖ξ i*t‖^2) ≤ ∑ _ : Fin m, (1:ℝ) := by
    apply sum_le_sum
    intro i _
    have h := mul_le_mul (hξ i) ht (norm_nonneg _) zero_le_one
    simpa only [norm_mul,one_mul,one_pow] using
      pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h 2
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
  linarith only [hh,Nat.cast_nonneg (α:=ℝ) m]
private theorem sqrt_resolvent_power (A X Y : ℝ) (hA : 1/2 ≤ A)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hx : X^2 ≤ 2) (hy : Y^2=A) (N : ℕ) (hN : 0  <  N) :
    X*Y*(A⁻¹)^N ≤ 2^N := by
  have hpos : 0  <  A := by linarith
  have hpair : X*Y ≤ 2*A := by
    apply (sq_le_sq₀ (mul_nonneg hX hY) (by positivity)).mp
    rw [mul_pow,hy]
    nlinarith only [mul_le_mul_of_nonneg_right hx hpos.le,
      mul_le_mul_of_nonneg_right hA hpos.le]
  have hi : A⁻¹ ≤ 2 := by rw [inv_eq_one_div]; apply (div_le_iff₀ hpos).mpr; linarith
  have hxy : X*Y*A⁻¹ ≤ 2 := by
    have hh : X*Y*A⁻¹ ≤ 2*A*A⁻¹ := mul_le_mul_of_nonneg_right hpair (inv_nonneg.mpr hpos.le)
    rwa [mul_assoc 2 A A⁻¹, mul_inv_cancel₀ hpos.ne', mul_one] at hh
  cases N with
  | zero => omega
  | succ j =>
    rw [pow_succ',pow_succ',←mul_assoc]
    exact mul_le_mul hxy (pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) hi j) (by positivity) (by norm_num)
/-- Absorb both square roots into one inverse resolvent factor before
estimating the remaining factors of the outer mode. -/
theorem outer_mode_bound_of_resolvent {m : ℕ} (hm : 0  <  m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (H : ℂ → ℂ)
    (hH : ∀ t ∈ ball (0:ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖)
    (k q : ℕ) (hk : 0  <  k) (hq : 0  <  q) (t u : ℂ)
    (h₁ : ‖H t‖^2 ≤ 2) (hu : ‖u‖  <  1) (B : ℝ) (hB : ‖rootProduct ξ u‖ ≤ B) :
    ‖H t‖*‖exteriorModeMinus ξ H k q u‖ ≤ ((2:ℝ)^k*B)^q := by
  have h₂ := (rootResolvent_norm_bounds hm ξ hξ u ‖u‖ (norm_nonneg _) hu le_rfl).1
  have ha : 1/2 ≤ ‖rootResolvent ξ u‖ := le_trans
    (one_div_le_one_div_of_le (by positivity) (by linarith : 1+‖u‖ ≤ 2)) h₂
  have hh := sqrt_resolvent_power _ _ _ ha (norm_nonneg _) (norm_nonneg _) h₁
    (hH u (mem_ball_zero_iff.mpr hu)) (k*q) (Nat.mul_pos hk hq)
  calc
    _ = (‖H t‖*‖H u‖*(‖rootResolvent ξ u‖⁻¹)^(k*q))*‖rootProduct ξ u‖^q := by
      simp only [exteriorModeMinus,norm_mul,norm_pow,norm_div,norm_inv,div_eq_mul_inv,mul_pow,inv_pow,pow_mul]
      ring
    _ ≤ 2^(k*q)*B^q := mul_le_mul hh (pow_le_pow_left₀ (norm_nonneg _) hB _) (by positivity) (by positivity)
    _ = _ := by rw [mul_pow,pow_mul]
end EHP
end
-- ===== EHP.CenteredDiskFactors =====
section
open Finset Complex Real Set
namespace EHP
private theorem shifted_disk_ratio (z : ℂ) (a : ℝ) (ha : 0 ≤ a) (ha' : a  <  1) (hz : ‖z‖ ≤ a) :
    ‖z-(a^2:ℝ)‖ ≤ a*‖1-z‖ := by
  have hzsq := pow_le_pow_left₀ (norm_nonneg z) hz 2
  have h := mul_nonneg (show 0 ≤ 1-a^2 by nlinarith [mul_nonneg (sub_nonneg.mpr ha'.le) (by linarith : 0 ≤ 1+a)])
    (sub_nonneg.mpr hzsq)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ha (norm_nonneg _))).mp
  rw [mul_pow]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im] at h ⊢
  linarith only [h]
private theorem corrected_inverse_bound (z : ℂ) (a : ℝ) (ha : 0 ≤ a) (ha' : a  <  1)
    (hz : ‖z‖ ≤ a) : ‖(1-z)⁻¹-z/((1-a^2:ℝ):ℂ)‖ ≤ 1/(1-a^2) := by
  have hD : 0  <  1-a^2 := by nlinarith only [mul_pos (sub_pos.mpr ha') (by linarith : 0  <  1+a)]
  have hDc : ((1-a^2:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr hD.ne'
  have h₁ := inverse_disk_nonzero z a ha' hz
  have hnorm := norm_pos_iff.mpr h₁
  have hid : (1-z)⁻¹-z/((1-a^2:ℝ):ℂ)=1+z*(z-(a^2:ℝ))/((1-z)*((1-a^2:ℝ):ℂ)) := by
    field_simp [h₁,hDc]
    push_cast
    ring
  rw [hid]
  apply (norm_add_le _ _).trans
  rw [norm_one,norm_div,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hD.le]
  have hb := mul_le_mul hz (shifted_disk_ratio z a ha ha' hz) (norm_nonneg _) ha
  have hrem : ‖z‖*‖z-(a^2:ℝ)‖/(‖1-z‖*(1-a^2)) ≤ a^2/(1-a^2) := by
    rw [← div_div]
    gcongr
    apply (div_le_iff₀ hnorm).mpr
    linarith only [hb]
  calc
    _ ≤ 1+a^2/(1-a^2) := by linarith only [hrem]
    _ = _ := by field_simp; ring
/-- Subtract a linear term from the resolvent before taking the mean.
Its average vanishes for centered roots. -/
theorem centered_disk_resolvent {m : ℕ} (hm : 0  <  m) (ξ : Fin m → ℂ)
    (hc : ∑ i,ξ i=0) (t : ℂ) (a : ℝ) (ha : 0 ≤ a) (ha' : a  <  1)
    (hξ : ∀ i, ‖ξ i*t‖ ≤ a) : ‖rootResolvent ξ t‖ ≤ 1/(1-a^2) := by
  have hsum : (∑ i, ξ i*t/((1-a^2:ℝ):ℂ))=0 := by rw [←Finset.sum_div,←sum_mul,hc,zero_mul,zero_div]
  have hle := norm_sum_le (Finset.univ : Finset (Fin m))
    (fun i => (1-ξ i*t)⁻¹-ξ i*t/((1-a^2:ℝ):ℂ))
  rw [sum_sub_distrib,hsum,sub_zero] at hle
  have hb := hle.trans (sum_le_sum (fun i _ => corrected_inverse_bound (ξ i*t) a ha ha' (hξ i)))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hb
  rw [rootResolvent,norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ (by exact_mod_cast hm : (0:ℝ)  <  m)).mpr
  linarith only [hb]
private theorem log_chord_lower (a x : ℝ) (ha : 0 < a) (ha' : a < 1) (hx : |x| ≤ a) :
    (a+x)*Real.log (1-a)+(a-x)*Real.log (1+a) ≤ 2*a*Real.log (1-x) := by
  let l := (a+x)/(2*a)
  let r := (a-x)/(2*a)
  have h₁ : 0 ≤ l := div_nonneg (by linarith only [(abs_le.mp hx).1]) (by positivity)
  have h₂ : 0 ≤ r := div_nonneg (by linarith only [(abs_le.mp hx).2]) (by positivity)
  have hsum : l+r=1 := by dsimp [l,r]; field_simp; ring
  have harg : l*(1-a)+r*(1+a)=1-x := by dsimp [l,r]; field_simp; ring
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (show 1-a∈Ioi (0:ℝ) by exact sub_pos.mpr ha')
    (show (0:ℝ) < 1+a by positivity) h₁ h₂ hsum
  simp only [smul_eq_mul,harg] at h
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*a by positivity)
  dsimp only [l,r] at hh
  field_simp [ha.ne'] at hh
  linarith only [hh]
/-- A centered tuple cancels the slope of the chord of the logarithm.
The parameter b can be a rational lower bound for the square root. -/
theorem centered_disk_product {m : ℕ} (ξ : Fin m → ℂ) (hc : ∑ i,ξ i=0) (t : ℂ)
    (a b : ℝ) (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hs : b^2 ≤ 1-a^2)
    (hξ : ∀ i, ‖ξ i*t‖ ≤ a) : b^m ≤ ‖rootProduct ξ t‖ := by
  let x := fun i => (ξ i*t).re
  have hx (i : Fin m) : |x i| ≤ a := (Complex.abs_re_le_norm _).trans (hξ i)
  have hx₁ (i : Fin m) : 0 < 1-x i := by linarith only [(abs_le.mp (hx i)).2,ha']
  have hsum : ∑ i, x i=0 := by
    dsimp only [x]
    rw [←Complex.re_sum,←sum_mul,hc,zero_mul,Complex.zero_re]
  have hs₁ := Finset.sum_le_sum (s:=univ) (fun i _ => log_chord_lower a (x i) ha ha' (hx i))
  simp only [sum_add_distrib,←sum_mul,←mul_sum,sum_sub_distrib,hsum,
    add_zero,sub_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs₁
  have hl : 2*Real.log b ≤ Real.log (1-a)+Real.log (1+a) := by
    rw [←Real.log_mul (by linarith : 1-a≠0) (by positivity : 1+a≠0)]
    have hh := Real.log_le_log (sq_pos_of_pos hb) (show b^2 ≤ (1-a)*(1+a) by linarith only [hs])
    simpa only [Real.log_pow,Nat.cast_ofNat] using hh
  have hlogs : (m:ℝ)*Real.log b ≤ ∑ i,Real.log (1-x i) := by
    apply (mul_le_mul_iff_of_pos_left (show 0 < 2*a by positivity)).mp
    linarith only [hs₁,mul_le_mul_of_nonneg_left hl (mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) ha.le)]
  have hp := Real.exp_le_exp.mpr hlogs
  rw [←Real.log_pow,Real.exp_log (pow_pos hb _),←Real.log_prod (fun i _ => (hx₁ i).ne'),
    Real.exp_log (prod_pos (fun i _ => hx₁ i))] at hp
  rw [rootProduct,norm_prod]
  exact hp.trans (prod_le_prod (fun i _ => (hx₁ i).le) (fun i _ =>
    by simpa only [x,Complex.sub_re,Complex.one_re] using Complex.re_le_norm (1-ξ i*t)))
end EHP
end
-- ===== EHP.ExteriorModeKernel =====
section
open Complex Real MeasureTheory Filter Set Metric
open scoped Topology ComplexConjugate
namespace EHP
def exteriorModeKernel {m : ℕ} (ξ : Fin m → ℂ) (H : ℂ → ℂ)
    (k q : ℕ) (r : ℝ) (w : ℂ) : ℂ :=
  (w^(2*(m+k)*q))⁻¹ * exteriorModePlus ξ H k q ((r*w)⁻¹) *
    conj (exteriorModeMinus ξ H k q (conj (w/r)))
theorem exteriorModeKernel_analytic {m : ℕ} (hm : 0   <   m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (H : ℂ → ℂ)
    (hH : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1)) (k q : ℕ)
    (r : ℝ) (hr : 0   <   r) (w : ℂ) (hw : 1/r   <   ‖w‖ ∧ ‖w‖   <   r) :
    AnalyticAt ℂ (exteriorModeKernel ξ H k q r) w := by
  have hw0 : w≠0 := norm_ne_zero_iff.mp (ne_of_gt ((by positivity : 0   <   1/r).trans hw.1))
  have hrC : (r : ℂ)≠0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have ht₁ : (↑r*w)⁻¹ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff,norm_inv,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    apply inv_lt_one_of_one_lt₀
    have := (div_lt_iff₀ hr).mp hw.1
    nlinarith
  have ht₂ : w/↑r ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff,norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le]
    exact (div_lt_one hr).mpr hw.2
  obtain ⟨hplus,hminus⟩ := exterior_modes_analytic hm ξ hξ H hH k q
  have hreflection := analytic_conjugate_reflection (exteriorModeMinus ξ H k q) hminus
  have ha : AnalyticAt ℂ (fun z : ℂ => (↑r*z)⁻¹) w :=
    (analyticAt_const.mul analyticAt_id).inv (mul_ne_zero hrC hw0)
  have hb : AnalyticAt ℂ (fun z : ℂ => z/↑r) w := analyticAt_id.div_const
  have hpcomp := (hplus _ ht₁).comp (f := fun z : ℂ => (↑r*z)⁻¹) ha
  have hmcomp := (hreflection _ ht₂).comp (f := fun z : ℂ => z/↑r) hb
  exact (((analyticAt_id.pow (2*(m+k)*q)).inv (pow_ne_zero _ hw0)).mul
    hpcomp).mul hmcomp
end EHP
end
-- ===== EHP.ExteriorModeIdentity =====
section
open Polynomial Complex Real MeasureTheory Set Metric
open scoped ComplexConjugate
namespace EHP
theorem unit_circle_inverse_argument (r : ℝ) (w : ℂ) (hw : ‖w‖=1) :
    conj (w/(r:ℂ))=((r:ℂ)*w)⁻¹ := by
  rw [map_div₀,Complex.conj_ofReal,← Complex.inv_eq_conj hw]
  simp only [div_eq_mul_inv,mul_inv_rev]
theorem root_phase_algebra (m k q : ℕ) (hm : 0   <   m) (r : ℝ) (hr : 0   <   r)
    (w A B : ℂ) (hw : ‖w‖=1) (hA : A≠0) (hB : B≠0) :
    ((((m:ℂ)*A/((r:ℂ)*w))/conj ((m:ℂ)*A/((r:ℂ)*w)))^k /
      ((((r:ℂ)*w)^m*B)/conj (((r:ℂ)*w)^m*B)))^q =
      (w^(2*(m+k)*q))⁻¹*((A/conj A)^k/(B/conj B))^q := by
  have hrC : (r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hmC : (m:ℂ)≠0 := by exact_mod_cast hm.ne'
  have hw0 : w≠0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  have hAc : conj A≠0 := (_root_.map_ne_zero (starRingEnd ℂ)).mpr hA
  have hBc : conj B≠0 := (_root_.map_ne_zero (starRingEnd ℂ)).mpr hB
  have hv : ((m:ℂ)*A/((r:ℂ)*w))/conj ((m:ℂ)*A/((r:ℂ)*w)) =
      (A/conj A)/w^2 := by
    simp only [map_div₀,map_mul,Complex.conj_natCast,Complex.conj_ofReal,← Complex.inv_eq_conj hw]
    field_simp
  have hg : (((r:ℂ)*w)^m*B)/conj (((r:ℂ)*w)^m*B)=w^(2*m)*(B/conj B) := by
    simp only [map_mul,map_pow,Complex.conj_ofReal,← Complex.inv_eq_conj hw]
    simp only [mul_pow,inv_pow,pow_mul]
    field_simp
    ring
  rw [hv,hg]
  have hwq : (w^(2*(m+k)*q))⁻¹=((w^(2*(m+k)))⁻¹)^q := by
    rw [pow_mul,inv_pow]
  rw [hwq,← mul_pow]
  congr 1
  simp only [div_pow,pow_mul,pow_add]
  field_simp
def polynomialExteriorMode (p : ℂ[X]) (k q : ℕ) (z : ℂ) : ℂ :=
  (‖p.derivative.eval z/p.eval z‖ : ℂ)*
    Complex.exp (2*(q : ℂ)*(((k : ℝ)*(p.derivative.eval z/p.eval z).arg-
      (p.eval z).arg : ℝ) : ℂ)*Complex.I)
theorem polynomialExteriorMode_kernel (p : ℂ[X]) (hp : p.Monic)
    (hn : 0   <   p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (H : ℂ → ℂ) (hH : ∀ t ∈ ball (0 : ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖)
    (k q : ℕ) (r : ℝ) (hr : 1   <   r) (w : ℂ) (hw : ‖w‖=1) :
    polynomialExteriorMode p k q ((r:ℂ)*w)=
      ((p.natDegree:ℂ)/(r:ℂ))*exteriorModeKernel ξ H k q r w := by
  have hr0 : 0   <   r := by linarith
  have hw0 : w≠0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  have hz0 : (r:ℂ)*w≠0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') hw0
  have hzn : ‖(r:ℂ)*w‖=r := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr0.le,hw,mul_one]
  have hzn1 : 1   <   ‖(r:ℂ)*w‖ := by rwa [hzn]
  have ht : ((r:ℂ)*w)⁻¹ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff,norm_inv,hzn]
    exact inv_lt_one_of_one_lt₀ hr
  have hA := rootResolvent_ne_zero hn ξ hunit _ (mem_ball_zero_iff.mp ht)
  have hB := rootProduct_ne_zero ξ hunit _ (mem_ball_zero_iff.mp ht)
  have hP := rootProduct_polynomial_identity p hp ξ hξ ((r:ℂ)*w) hz0
  have hV := rootResolvent_logDerivative p hp hn ξ hξ hunit ((r:ℂ)*w) hzn1
  have hmC : (p.natDegree:ℂ)≠0 := by exact_mod_cast hn.ne'
  have hPn : p.eval ((r:ℂ)*w)≠0 := by rw [hP]; exact mul_ne_zero (pow_ne_zero _ hz0) hB
  have hVn : p.derivative.eval ((r:ℂ)*w)/p.eval ((r:ℂ)*w)≠0 := by
    rw [hV]; exact div_ne_zero (mul_ne_zero hmC hA) hz0
  have hnorm : ‖p.derivative.eval ((r:ℂ)*w)/p.eval ((r:ℂ)*w)‖=
      (p.natDegree:ℝ)/r*‖rootResolvent ξ ((r:ℂ)*w)⁻¹‖ := by
    rw [hV,norm_div,norm_mul,Complex.norm_natCast,hzn]
    ring
  unfold polynomialExteriorMode
  rw [exp_phase_difference _ _ hVn hPn k q,hnorm,hV,hP,
    root_phase_algebra p.natDegree k q hn r hr0 w _ _ hw hA hB]
  unfold exteriorModeKernel exteriorModePlus exteriorModeMinus
  rw [unit_circle_inverse_argument r w hw]
  have hs := sqrt_mode_product (rootResolvent ξ ((r:ℂ)*w)⁻¹)
    (rootProduct ξ ((r:ℂ)*w)⁻¹) (H ((r:ℂ)*w)⁻¹) (hH _ ht) k q
  push_cast
  calc
    _ = ((p.natDegree:ℂ)/(r:ℂ))*(w^(2*(p.natDegree+k)*q))⁻¹*
        ((‖rootResolvent ξ ((r:ℂ)*w)⁻¹‖ : ℂ)*
        ((rootResolvent ξ ((r:ℂ)*w)⁻¹/conj (rootResolvent ξ ((r:ℂ)*w)⁻¹))^k /
          (rootProduct ξ ((r:ℂ)*w)⁻¹/conj (rootProduct ξ ((r:ℂ)*w)⁻¹)))^q) := by ring
    _ = _ := by rw [← hs]; ring
end EHP
end
-- ===== EHP.ExteriorModeDecay =====
section
open Polynomial Complex Real MeasureTheory Set Metric
open scoped ComplexConjugate
namespace EHP
theorem polynomialExteriorMode_average_kernel (p : ℂ[X]) (hp : p.Monic)
    (hn : 0   <   p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (H : ℂ → ℂ) (hH : ∀ t ∈ ball (0 : ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖)
    (k q : ℕ) (r : ℝ) (hr : 1   <   r) :
    circleAverage (polynomialExteriorMode p k q) 0 r=
      ((p.natDegree:ℂ)/(r:ℂ))*circleAverage (exteriorModeKernel ξ H k q r) 0 1 := by
  calc
    _ = circleAverage (fun w : ℂ => ((p.natDegree:ℂ)/(r:ℂ))*
        exteriorModeKernel ξ H k q r w) 0 1 := by
      rw [circleAverage_eq_circleAverage_zero_one]
      apply circleAverage_congr_sphere
      intro w hw
      have hwn : ‖w‖=1 := by simpa only [abs_one,mem_sphere_zero_iff_norm] using hw
      simpa only [add_zero] using polynomialExteriorMode_kernel p hp hn ξ hξ hunit H hH k q r hr w hwn
    _ = _ := by simpa only [smul_eq_mul] using
        (circleAverage_fun_smul (a := (p.natDegree:ℂ)/(r:ℂ))
          (f := exteriorModeKernel ξ H k q r) (c := 0) (R := 1))
end EHP
end
-- ===== EHP.CenteredDiskContour =====
section
open Polynomial Complex Real MeasureTheory Set Metric
open scoped ComplexConjugate
namespace EHP
def diskContourRate (m k : ℕ) (c T A b : ℝ) : ℝ :=
  (2*A)^k*(17/12:ℝ)^m/((c*T)^(2*(m+k))*b^m)
theorem diskContourRate_nonneg (m k : ℕ) (c T A b : ℝ) (hc : 0 ≤ c) (hT : 0 ≤ T)
    (hA : 0 ≤ A) (hb : 0 ≤ b) : 0 ≤ diskContourRate m k c T A b := by
  unfold diskContourRate
  positivity
private theorem disk_kernel_bound {m : ℕ} (hm : 0 < m) (ξ : Fin m → ℂ)
    (hξ : ∀ j, ‖ξ j‖ ≤ 1) (hcent : ∑ j,ξ j=0) (H : ℂ → ℂ)
    (hH : ∀ t ∈ ball (0:ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖)
    (k q : ℕ) (hk : 0 < k) (hq : 0 < q) (c T r a A b : ℝ)
    (hc : 0 < c) (hc₁ : c < 1) (hT : 0 < T) (hr : T ≤ r)
    (ha : 0 < a) (ha₁ : a < 1) (hcut : 1/(c*T^2) ≤ a)
    (hA : 1/(1-a^2) ≤ A) (hA₂ : A ≤ 2) (hb : 0 < b) (hb₂ : b^2 ≤ 1-a^2)
    (w : ℂ) (hw : ‖w‖=c*r) :
    ‖exteriorModeKernel ξ H k q r w‖ ≤ 
      (diskContourRate m k c T A b*(T/r)^(2*(m+k)))^q := by
  have hr₀ := hT.trans_le hr
  have hD : 0 < 1-a^2 := by nlinarith only [mul_pos (sub_pos.mpr ha₁) (by linarith : 0 < 1+a)]
  have hA₀ : 0 < A := (one_div_pos.mpr hD).trans_le hA
  let t : ℂ := ((r:ℂ)*w)⁻¹
  let u : ℂ := conj (w/(r:ℂ))
  have ht : ‖t‖ ≤ a := by
    calc
      _ = 1/(c*r^2) := by
        simp only [t,norm_inv,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr₀.le,hw]
        ring
      _ ≤ 1/(c*T^2) := one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT.le hr _) hc.le)
      _ ≤ a := hcut
  have hu : ‖u‖=c := by
    simp only [u,norm_conj,norm_div,Complex.norm_real,Real.norm_of_nonneg hr₀.le,hw]
    field_simp
  have hξt (j : Fin m) : ‖ξ j*t‖ ≤ a := by
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul (hξ j) ht (norm_nonneg _) zero_le_one
  have hres := (centered_disk_resolvent hm ξ hcent t a ha.le ha₁ hξt).trans hA
  have hprod := centered_disk_product ξ hcent t a b ha ha₁ hb hb₂ hξt
  have hratio : ‖rootResolvent ξ t^k/rootProduct ξ t‖ ≤ A^k/b^m := by
    rw [norm_div,norm_pow]
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hres _) (pow_pos hb _) hprod
  have hminus := outer_mode_bound_of_resolvent hm ξ hξ H hH k q hk hq t u
    (by rw [hH t (mem_ball_zero_iff.mpr (ht.trans_lt ha₁))]; exact hres.trans hA₂)
    (hu.trans_lt hc₁) _ (centered_rootProduct_unit hm ξ hξ hcent u (hu.le.trans hc₁.le))
  let v := (A^k/b^m)^q
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hboth : ‖exteriorModePlus ξ H k q t‖*‖exteriorModeMinus ξ H k q u‖ ≤ 
      v*((2:ℝ)^k*(17/12:ℝ)^m)^q := by
    calc
      _ = ‖rootResolvent ξ t^k/rootProduct ξ t‖^q*(‖H t‖*‖exteriorModeMinus ξ H k q u‖) := by
        simp only [exteriorModePlus,norm_mul,norm_pow]; ring
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hratio _) hminus
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hv
  calc
    _ = ((c*r)^(2*(m+k)*q))⁻¹*(‖exteriorModePlus ξ H k q t‖*‖exteriorModeMinus ξ H k q u‖) := by
      simp only [exteriorModeKernel,norm_mul,norm_inv,norm_pow,norm_conj,hw,t,u,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hboth (by positivity)
    _ = _ := by
      dsimp only [v,diskContourRate]
      have hscale : ((c*r)^(2*(m+k)))⁻¹ = ((c*T)^(2*(m+k)))⁻¹*(T/r)^(2*(m+k)) := by
        simp only [←inv_pow, ←mul_pow]
        congr 1
        field_simp
        <;> ring
      rw [pow_mul,←inv_pow,hscale]
      simp only [div_eq_mul_inv,mul_inv_rev,mul_pow,inv_pow]
      ring
/-- Decay of each positive Fourier mode obtained by estimating both
factors on concentric disks using the vanishing first root moment. -/
theorem disk_polynomialExteriorMode_decay (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (hcent : ∑ i,ξ i=0) (k q : ℕ) (hk : 0 < k) (hq : 0 < q)
    (c T r a A b : ℝ) (hc : 0 < c) (hc₁ : c < 1) (hT : 1 < T) (hcr : 1 ≤ c*T) (hr : T ≤ r)
    (ha : 0 < a) (ha₁ : a < 1) (hcut : 1/(c*T^2) ≤ a)
    (hA : 1/(1-a^2) ≤ A) (hA₂ : A ≤ 2) (hb : 0 < b) (hb₂ : b^2 ≤ 1-a^2)
    (hrate : diskContourRate p.natDegree k c T A b ≤ 1) :
    ‖circleAverage (polynomialExteriorMode p k q) 0 r‖ ≤ 
      (p.natDegree:ℝ)/r*(diskContourRate p.natDegree k c T A b*(T/r)^(2*(p.natDegree+k))) := by
  have hT₀ : 0 < T := by linarith
  have hr₀ := hT₀.trans_le hr
  have hr₁ := hT.trans_le hr
  have hcr' := hcr.trans (mul_le_mul_of_nonneg_left hr hc.le)
  obtain ⟨H,_,hHa,hH⟩ := rootResolvent_square_root hn ξ hunit
  have hs := fun t ht => (hH t ht).2.2
  rw [polynomialExteriorMode_average_kernel p hp hn ξ hξ hunit H hs k q r hr₁,
    norm_mul,norm_div,Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg hr₀.le]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let ρ := diskContourRate p.natDegree k c T A b*(T/r)^(2*(p.natDegree+k))
  apply le_trans (b:=ρ^q)
  · apply circleAverage_annulus_bound _ (c*r) _ hcr'
    · intro w hw
      have hlo : 1 ≤ ‖w‖ := by simpa only [mem_ball_zero_iff,not_lt] using hw.2
      exact exteriorModeKernel_analytic hn ξ hunit H hHa k q r hr₀ w
        ⟨((div_lt_one hr₀).mpr hr₁).trans_le hlo,
          (mem_closedBall_zero_iff.mp hw.1).trans_lt (by nlinarith only [mul_pos (sub_pos.mpr hc₁) hr₀])⟩
    · exact fun w hw => disk_kernel_bound hn ξ hunit hcent H hs k q hk hq c T r a A b hc hc₁
        hT₀ hr ha ha₁ hcut hA hA₂ hb hb₂ w (mem_sphere_zero_iff_norm.mp hw)
  · have haD : 0 < 1-a^2 := by nlinarith only [mul_pos (sub_pos.mpr ha₁) (by linarith : 0 < 1+a)]
    have hρ := diskContourRate_nonneg p.natDegree k c T A b hc.le hT₀.le
      ((one_div_pos.mpr haD).le.trans hA) hb.le
    exact pow_le_of_le_one (mul_nonneg hρ (by positivity))
      (mul_le_one₀ hrate (by positivity) (pow_le_one₀ (div_nonneg hT₀.le hr₀.le) ((div_le_one hr₀).mpr hr))) hq.ne'
end EHP
end
-- ===== EHP.LinearTailSeries =====
section
open Complex Filter Set
open scoped Topology BigOperators
namespace EHP
def linearTailWeight (q x : ℝ) (k : ℕ) : ℝ := q ^ (k+1) / (2 * (k+1 : ℕ) - x)
end EHP
end
-- ===== EHP.RadialLinearKernel =====
section
open Complex Metric Set MeasureTheory Filter
open scoped Topology BigOperators
namespace EHP
def radialLinearKernel (c x : ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  r^(x-1) * (c/r)^(2*(k+1))
theorem radialLinearKernel_eq (c x : ℝ) (k : ℕ) (r : ℝ) (hr : 0   <   r) :
    radialLinearKernel c x k r = c^(2*(k+1)) * r^(x-1-(2*(k+1) : ℕ)) := by
  unfold radialLinearKernel
  rw [div_pow, ← Real.rpow_natCast r, div_eq_mul_inv, ← Real.rpow_neg hr.le]
  calc
    _ = c^(2*(k+1)) * (r^(x-1) * r^(-((2*(k+1) : ℕ) : ℝ))) := by ring
    _ = _ := by rw [← Real.rpow_add hr]; congr 2
theorem radialLinearKernel_integral (c x R : ℝ) (k : ℕ) (hR : 0   <   R) (hx : x   <   2) :
    IntegrableOn (radialLinearKernel c x k) (Ioi R) ∧
      (∫ r in Ioi R, radialLinearKernel c x k r) =
        R^x * linearTailWeight ((c/R)^2) x k := by
  have hk : (1 : ℝ) ≤ (k+1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have hp : x-1-((2*(k+1) : ℕ) : ℝ)   <   -1 := by push_cast; linarith
  have he : radialLinearKernel c x k =ᵐ[volume.restrict (Ioi R)]
      (fun r => c^(2*(k+1)) * r^(x-1-((2*(k+1) : ℕ) : ℝ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact radialLinearKernel_eq c x k r (hR.trans hr)
  have hi := (integrableOn_Ioi_rpow_of_lt hp hR).const_mul (c^(2*(k+1)))
  refine ⟨hi.congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_const_mul, integral_Ioi_rpow_of_lt hp hR]
  rw [show x-1-((2*(k+1) : ℕ) : ℝ)+1 = x-((2*(k+1) : ℕ) : ℝ) by ring]
  rw [Real.rpow_sub hR, Real.rpow_natCast]
  unfold linearTailWeight
  rw [← pow_mul, div_pow]
  have hd : (x - ((2*(k+1) : ℕ) : ℝ)) = -(2*(k+1 : ℕ)-x) := by push_cast; ring
  rw [hd, div_neg, neg_div, neg_neg]
  ring
end EHP
end
-- ===== EHP.ExteriorSeriesTail =====
section
open Real MeasureTheory Set Filter
namespace EHP
theorem sampled_cosine_coefficient_nonneg (k q : ℕ) (hk : 0   <   k) :
    0 ≤ 4/(Real.pi*(4*(k:ℝ)^2*((q:ℝ)+1)^2-1)) := by
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hq0 : 0 ≤ (q:ℝ) := by positivity
  have hk2 : 1 ≤ (k:ℝ)^2 := by nlinarith
  have hq2 : 1 ≤ ((q:ℝ)+1)^2 := by nlinarith
  have hd : 0   <   4*(k:ℝ)^2*((q:ℝ)+1)^2-1 := by nlinarith
  positivity
end EHP
end
-- ===== EHP.WeightedSampledFourier =====
section
open Real MeasureTheory Set Filter
namespace EHP
theorem weighted_sampled_fourier_integral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (k : ℕ) (hk : 0   <   k) (w θ : α → ℝ)
    (hw : Integrable w μ) (hθ : Measurable θ) :
    HasSum (fun q : ℕ => ∫ z, w z*(4/(Real.pi*(4*(k:ℝ)^2*((q:ℝ)+1)^2-1)))*
      Real.cos (2*((q:ℝ)+1)*θ z) ∂μ)
      (∫ z, w z*(2/Real.pi-sampledSine k (θ z)) ∂μ) := by
  let a := fun q : ℕ => 4/(Real.pi*(4*(k:ℝ)^2*((q:ℝ)+1)^2-1))
  have ha : ∀ q, 0 ≤ a q := fun q => sampled_cosine_coefficient_nonneg k q hk
  have has := sampledSine_cosine_coefficient_sum k hk
  apply hasSum_integral_of_dominated_convergence (fun q z => |w z| * a q)
  · intro q
    exact (hw.aestronglyMeasurable.mul_const (a q)).mul
      ((Real.continuous_cos.measurable.comp (hθ.const_mul (2*((q:ℝ)+1)))).aestronglyMeasurable)
  · intro q
    exact Eventually.of_forall (fun z => by
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (ha q)]
      exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (ha q)) (Real.abs_cos_le_one _))
  · exact Eventually.of_forall (fun z => has.summable.mul_left |w z|)
  · simpa only [tsum_mul_left,a,has.tsum_eq] using hw.abs.mul_const
      (2/Real.pi-Real.cos (Real.pi/(2*(k:ℝ)))/((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ)))))
  · exact Eventually.of_forall (fun z => by
      simpa only [mul_assoc] using (sampledSine_cosine_series k hk (θ z)).mul_left (w z))
theorem weighted_sampled_fourier_circle (k : ℕ) (hk : 0   <   k) (w θ : ℂ → ℝ)
    (c : ℂ) (r : ℝ) (hw : CircleIntegrable w c r) (hθ : Measurable θ) :
    HasSum (fun q : ℕ => circleAverage (fun z =>
      w z*(4/(Real.pi*(4*(k:ℝ)^2*((q:ℝ)+1)^2-1)))*
        Real.cos (2*((q:ℝ)+1)*θ z)) c r)
      (circleAverage (fun z => w z*(2/Real.pi-sampledSine k (θ z))) c r) := by
  have hi : Integrable (fun t : ℝ => w (circleMap c r t))
      (volume.restrict (Ioc 0 (2*Real.pi))) := hw.1
  have ht : Measurable (fun t : ℝ => θ (circleMap c r t)) :=
    hθ.comp (continuous_circleMap c r).measurable
  have h := (weighted_sampled_fourier_integral (volume.restrict (Ioc 0 (2*Real.pi)))
    k hk (fun t => w (circleMap c r t)) (fun t => θ (circleMap c r t)) hi ht).mul_left
      ((2*Real.pi)⁻¹)
  simpa only [circleAverage,smul_eq_mul,intervalIntegral.integral_of_le Real.two_pi_pos.le] using h
end EHP
end
-- ===== EHP.ExteriorModeContinuity =====
section
open Polynomial Complex Real MeasureTheory Set Metric
open scoped Topology ComplexConjugate
namespace EHP
theorem polynomialExteriorMode_continuous (p : ℂ[X]) (k q : ℕ) :
    ContinuousOn (polynomialExteriorMode p k q)
      {z : ℂ | p.eval z≠0 ∧ p.derivative.eval z≠0} := by
  let S := {z : ℂ | p.eval z≠0 ∧ p.derivative.eval z≠0}
  let V := fun z : ℂ => p.derivative.eval z/p.eval z
  let f := fun z : ℂ => (‖V z‖ : ℂ)*((V z/conj (V z))^k/(p.eval z/conj (p.eval z)))^q
  have hf : ContinuousOn f S := by
    intro z hz
    have hv0 : V z≠0 := div_ne_zero hz.2 hz.1
    have hvc0 : conj (V z)≠0 := (_root_.map_ne_zero (starRingEnd ℂ)).mpr hv0
    have hpc0 : conj (p.eval z)≠0 := (_root_.map_ne_zero (starRingEnd ℂ)).mpr hz.1
    have hv : ContinuousAt V z := p.derivative.continuous.continuousAt.div p.continuous.continuousAt hz.1
    have hvc : ContinuousAt (fun z => conj (V z)) z := Complex.continuous_conj.continuousAt.comp hv
    have hpc : ContinuousAt (fun z => conj (p.eval z)) z := Complex.continuous_conj.continuousAt.comp p.continuous.continuousAt
    exact ((Complex.continuous_ofReal.continuousAt.comp hv.norm).mul (((hv.div hvc hvc0).pow k).div
      (p.continuous.continuousAt.div hpc hpc0) (div_ne_zero hz.1 hpc0) |>.pow q)).continuousWithinAt
  apply hf.congr
  intro z hz
  unfold polynomialExteriorMode
  rw [exp_phase_difference _ _ (div_ne_zero hz.2 hz.1) hz.1 k q]
theorem polynomial_exterior_nonzero (p : ℂ[X]) (hp : p.Monic)
    (hn : 0   <   p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (z : ℂ) (hz : 1   <   ‖z‖) : p.eval z≠0 ∧ p.derivative.eval z≠0 := by
  have hz0 : z≠0 := norm_ne_zero_iff.mp (by linarith : ‖z‖≠0)
  have ht : ‖z⁻¹‖   <   1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz
  have hB := rootProduct_ne_zero ξ hunit z⁻¹ ht
  have hA := rootResolvent_ne_zero hn ξ hunit z⁻¹ ht
  have hm : (p.natDegree:ℂ)≠0 := by exact_mod_cast hn.ne'
  have hP : p.eval z≠0 := by
    rw [rootProduct_polynomial_identity p hp ξ hξ z hz0]
    exact mul_ne_zero (pow_ne_zero _ hz0) hB
  refine ⟨hP,?_⟩
  have hV : p.derivative.eval z/p.eval z≠0 := by
    rw [rootResolvent_logDerivative p hp hn ξ hξ hunit z hz]
    exact div_ne_zero (mul_ne_zero hm hA) hz0
  intro he
  exact hV (by rw [he,zero_div])
end EHP
end
-- ===== EHP.SampledCircleFourier =====
section
open Polynomial Complex Real MeasureTheory Set Metric Filter
open scoped Topology ComplexConjugate
namespace EHP
theorem shifted_exponential_real (a ψ t : ℝ) (q : ℕ) :
    (Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)*
      ((a:ℂ)*Complex.exp (2*(q:ℂ)*(t:ℂ)*Complex.I))).re =
        a*Real.cos (2*(q:ℝ)*(ψ+t)) := by
  rw [show Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)*
    ((a:ℂ)*Complex.exp (2*(q:ℂ)*(t:ℂ)*Complex.I))=
    (a:ℂ)*(Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)*
      Complex.exp (2*(q:ℂ)*(t:ℂ)*Complex.I)) by ring,
    ← Complex.exp_add,Complex.re_ofReal_mul,Complex.exp_re]
  norm_num [Complex.mul_re,Complex.mul_im]
  congr 2
  ring
  all_goals simp
theorem polynomialExteriorMode_shifted_real (p : ℂ[X]) (k q : ℕ) (ψ : ℝ) (z : ℂ) :
    (Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)*polynomialExteriorMode p k q z).re =
      ‖p.derivative.eval z/p.eval z‖ * Real.cos (2*(q:ℝ)*
        (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)) := by
  rw [polynomialExteriorMode,shifted_exponential_real]
  congr 2
  ring
theorem polynomialExteriorMode_cosine_average (p : ℂ[X]) (k q : ℕ) (ψ r : ℝ)
    (hi : CircleIntegrable (polynomialExteriorMode p k q) 0 r) :
    circleAverage (fun z => ‖p.derivative.eval z/p.eval z‖ * Real.cos (2*(q:ℝ)*
      (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg))) 0 r =
    (Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)*
      circleAverage (polynomialExteriorMode p k q) 0 r).re := by
  simp_rw [← polynomialExteriorMode_shifted_real p k q ψ]
  have hc : CircleIntegrable (fun z => Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)*
      polynomialExteriorMode p k q z) 0 r := by
    simpa only [Pi.smul_apply,smul_eq_mul] using!
      (hi.const_smul (a := Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)))
  have he := Complex.reCLM.circleAverage_comp_comm hc
  have hs := circleAverage_fun_smul (a := Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I))
    (f := polynomialExteriorMode p k q) (c := 0) (R := r)
  simp only [Function.comp_def,Complex.reCLM_apply] at he
  rw [he]
  simpa only [smul_eq_mul] using congrArg Complex.re hs
theorem polynomial_sampled_circle_fourier (p : ℂ[X]) (hp : p.Monic)
    (hn : 0   <   p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (k : ℕ) (hk : 0   <   k) (ψ r : ℝ) (hr : 1   <   r) :
    HasSum (fun q : ℕ => (4/(Real.pi*(4*(k:ℝ)^2*((q:ℝ)+1)^2-1)))*
      (Complex.exp (2*(q+1:ℕ)*(ψ:ℂ)*Complex.I)*
        circleAverage (polynomialExteriorMode p k (q+1)) 0 r).re)
      (circleAverage (fun z => ‖p.derivative.eval z/p.eval z‖ *
        (2/Real.pi-sampledSine k (ψ-(p.eval z).arg+
          (k:ℝ)*(p.derivative.eval z/p.eval z).arg))) 0 r) := by
  have hnone (z : ℂ) (hz : z ∈ sphere 0 r) : p.eval z≠0 ∧ p.derivative.eval z≠0 :=
    polynomial_exterior_nonzero p hp hn ξ hξ hunit z
      (by rw [mem_sphere_zero_iff_norm.mp hz]; exact hr)
  have hv : ContinuousOn (fun z => ‖p.derivative.eval z/p.eval z‖) (sphere 0 r) := by
    intro z hz
    exact ((p.derivative.continuous.continuousAt.div p.continuous.continuousAt
      (hnone z hz).1).norm).continuousWithinAt
  have hw : CircleIntegrable (fun z => ‖p.derivative.eval z/p.eval z‖) 0 r :=
    ContinuousOn.circleIntegrable (by linarith) hv
  have hθ : Measurable (fun z : ℂ => ψ-(p.eval z).arg+
      (k:ℝ)*(p.derivative.eval z/p.eval z).arg) := by fun_prop
  have h := weighted_sampled_fourier_circle k hk _ _ 0 r hw hθ
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  all_goals try rfl
  funext q
  have hi : CircleIntegrable (polynomialExteriorMode p k (q+1)) 0 r :=
    ContinuousOn.circleIntegrable (by linarith) ((polynomialExteriorMode_continuous p k (q+1)).mono hnone)
  rw [← polynomialExteriorMode_cosine_average p k (q+1) ψ r hi]
  have hs := circleAverage_fun_smul
    (a := 4/(Real.pi*(4*(k:ℝ)^2*((q:ℝ)+1)^2-1)))
    (f := fun z => ‖p.derivative.eval z/p.eval z‖ * Real.cos (2*(q+1:ℕ)*
      (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg))) (c := 0) (R := r)
  simp only [smul_eq_mul] at hs
  rw [← hs]
  congr 1
  funext z
  push_cast
  ring
end EHP
end
-- ===== EHP.SampledExteriorAverage =====
section
open Polynomial Complex Real MeasureTheory Set Metric Filter
namespace EHP
theorem abs_re_phase_mul_le (q : ℕ) (ψ : ℝ) (z : ℂ) :
    |(Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)*z).re| ≤ ‖z‖ := by
  have he : ‖Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)‖ = 1 := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re,Complex.mul_im]
  simpa only [norm_mul,he,one_mul] using
    Complex.abs_re_le_norm (Complex.exp (2*(q:ℂ)*(ψ:ℂ)*Complex.I)*z)
theorem measurable_sampled_circle_average (p : ℂ[X]) (k : ℕ) (ψ : ℝ) :
    Measurable (fun r : ℝ => circleAverage (fun z =>
      ‖p.derivative.eval z/p.eval z‖ *
      (2/Real.pi-sampledSine k (ψ-(p.eval z).arg+
        (k:ℝ)*(p.derivative.eval z/p.eval z).arg))) 0 r) := by
  have hsample : Measurable (sampledSine k) := (continuous_sampledSine k).measurable
  have hθ : Measurable (fun z : ℂ => ψ-(p.eval z).arg+
      (k:ℝ)*(p.derivative.eval z/p.eval z).arg) := by fun_prop
  have hf : Measurable (fun z : ℂ => ‖p.derivative.eval z/p.eval z‖ *
      (2/Real.pi-sampledSine k (ψ-(p.eval z).arg+
        (k:ℝ)*(p.derivative.eval z/p.eval z).arg))) := by
    exact (p.derivative.continuous.measurable.div p.continuous.measurable).norm.mul
      (measurable_const.sub (hsample.comp hθ))
  simp only [circleAverage,intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have hmap : Measurable (fun x : ℝ × ℝ => circleMap (0:ℂ) x.1 x.2) := by
    unfold circleMap
    fun_prop
  have hunc : StronglyMeasurable (Function.uncurry (fun r θ : ℝ =>
      ‖p.derivative.eval (circleMap 0 r θ)/p.eval (circleMap 0 r θ)‖ *
      (2/Real.pi-sampledSine k (ψ-(p.eval (circleMap 0 r θ)).arg+
        (k:ℝ)*(p.derivative.eval (circleMap 0 r θ)/p.eval (circleMap 0 r θ)).arg)))) :=
    (hf.comp hmap).stronglyMeasurable
  exact (hunc.integral_prod_right (ν := volume.restrict (Ioc 0 (2*Real.pi)))).measurable.const_smul
    ((2*Real.pi)⁻¹ : ℝ)
end EHP
end
-- ===== EHP.SampledExteriorRadial =====
section
open Polynomial Complex Real MeasureTheory Set Metric Filter
namespace EHP
theorem sampledSine_lower_error_nonneg (k : ℕ) (hk : 0   <   k) :
    0 ≤ 2/Real.pi-Real.cos (Real.pi/(2*(k:ℝ)))/
      ((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ)))) := by
  rw [← (sampledSine_cosine_coefficient_sum k hk).tsum_eq]
  exact tsum_nonneg (fun q => sampled_cosine_coefficient_nonneg k q hk)
end EHP
end
-- ===== EHP.PlaneCircleAverage =====
section
open Complex Real MeasureTheory Set Filter
namespace EHP
theorem polar_symm_circleMap (r θ : ℝ) :
    Complex.polarCoord.symm (r,θ)=circleMap 0 r θ := by
  apply Complex.ext <;> simp [Complex.polarCoord_symm_apply,circleMap_zero_re,circleMap_zero_im,
    ← Complex.ofReal_cos,← Complex.ofReal_sin]
theorem integrable_polar_transform (f : ℂ → ℝ) (hm : Measurable f) (hi : Integrable f) :
    IntegrableOn (fun x : ℝ × ℝ => x.1*f (Complex.polarCoord.symm x))
      (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) := by
  have hpolar : Measurable (fun x : ℝ × ℝ => Complex.polarCoord.symm x) := by
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  refine ⟨(measurable_fst.mul (hm.comp hpolar)).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have he := Complex.lintegral_comp_polarCoord_symm (fun z => ENNReal.ofReal ‖f z‖)
  have hnorm :
      (∫⁻ x : ℝ × ℝ in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal ‖x.1*f (Complex.polarCoord.symm x)‖)=
      ∫⁻ z : ℂ, ENNReal.ofReal ‖f z‖ := by
    rw [← he,polarCoord_target]
    apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro x hx
    change ENNReal.ofReal |x.1*f (Complex.polarCoord.symm x)| =
      ENNReal.ofReal x.1 * ENNReal.ofReal |f (Complex.polarCoord.symm x)|
    rw [abs_mul,abs_of_pos hx.1,ENNReal.ofReal_mul hx.1.le]
  rw [hnorm]
  exact (hasFiniteIntegral_iff_norm f).mp hi.hasFiniteIntegral
theorem integral_polar_angle_eq_circleAverage (f : ℂ → ℝ) (r : ℝ) :
    (∫ θ in Ioo (-Real.pi) Real.pi, f (Complex.polarCoord.symm (r,θ))) =
      2*Real.pi*circleAverage f 0 r := by
  simp_rw [polar_symm_circleMap]
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  have he := ((periodic_circleMap 0 r).comp f).intervalIntegral_add_eq (-Real.pi) 0
  have hπ : -Real.pi+2*Real.pi=Real.pi := by ring
  simp only [hπ,zero_add,Function.comp_def] at he
  rw [he,circleAverage,smul_eq_mul]
  field_simp
theorem integral_complex_circleAverage (f : ℂ → ℝ) (hm : Measurable f) (hi : Integrable f) :
    (∫ z : ℂ, f z) = ∫ r in Ioi (0:ℝ), 2*Real.pi*r*circleAverage f 0 r := by
  have ht := integrable_polar_transform f hm hi
  rw [← Complex.integral_comp_polarCoord_symm f,polarCoord_target]
  simp only [smul_eq_mul]
  have ht' : IntegrableOn (fun x : ℝ × ℝ => x.1*f (Complex.polarCoord.symm x))
      (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    simpa only [← Measure.volume_eq_prod] using ht
  have hprod := setIntegral_prod _ ht'
  simp only [← Measure.volume_eq_prod] at hprod
  rw [hprod]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change (∫ θ in Ioo (-Real.pi) Real.pi, r*f (Complex.polarCoord.symm (r,θ))) = _
  rw [integral_const_mul,integral_polar_angle_eq_circleAverage]
  ring
end EHP
end
-- ===== EHP.AnnularCircleAverage =====
section
open Complex Real MeasureTheory Set Filter Metric
namespace EHP
theorem circleAverage_norm_indicator (f : ℂ → ℝ) (S : Set ℝ) (r : ℝ) (hr : 0 ≤ r) :
    circleAverage ((fun z : ℂ => ‖z‖) ⁻¹' S |>.indicator f) 0 r =
      S.indicator (fun t => circleAverage f 0 t) r := by
  classical
  by_cases hrs : r ∈ S
  · rw [Set.indicator_of_mem hrs]
    apply circleAverage_congr_sphere
    intro z hz
    have hn : ‖z‖=r := by simpa only [mem_sphere,dist_zero_right,abs_of_nonneg hr] using hz
    exact Set.indicator_of_mem (show z ∈ (fun z : ℂ => ‖z‖) ⁻¹' S by simpa [hn]) f
  · rw [Set.indicator_of_notMem hrs]
    calc
      _ = circleAverage (fun _ : ℂ => (0:ℝ)) 0 r := by
        apply circleAverage_congr_sphere
        intro z hz
        have hn : ‖z‖=r := by simpa only [mem_sphere,dist_zero_right,abs_of_nonneg hr] using hz
        exact Set.indicator_of_notMem (show z ∉ (fun z : ℂ => ‖z‖) ⁻¹' S by simpa [hn]) f
      _ = 0 := circleAverage_const 0 0 r
theorem integral_annulus_circleAverage (f : ℂ → ℝ) (hm : Measurable f)
    (a b : ℝ) (ha : 0 ≤ a)
    (hi : IntegrableOn f ((fun z : ℂ => ‖z‖) ⁻¹' Ioo a b)) :
    (∫ z in (fun z : ℂ => ‖z‖) ⁻¹' Ioo a b, f z)=
      ∫ r in Ioo a b, 2*Real.pi*r*circleAverage f 0 r := by
  classical
  let S := (fun z : ℂ => ‖z‖) ⁻¹' Ioo a b
  have hS : MeasurableSet S := measurableSet_Ioo.preimage (by fun_prop)
  have hind := integral_complex_circleAverage (S.indicator f)
    (hm.indicator hS) (hi.integrable_indicator hS)
  rw [integral_indicator hS] at hind
  rw [hind]
  have he : (∫ r in Ioi (0:ℝ), 2*Real.pi*r*circleAverage (S.indicator f) 0 r)=
      ∫ r in Ioi (0:ℝ), (Ioo a b).indicator
        (fun r => 2*Real.pi*r*circleAverage f 0 r) r := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    rw [show circleAverage (S.indicator f) 0 r=
      (Ioo a b).indicator (fun t => circleAverage f 0 t) r from
        circleAverage_norm_indicator f (Ioo a b) r hr.le]
    by_cases hab : r ∈ Ioo a b <;> simp [Set.indicator,hab]
  rw [he,integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo]
  have hsub : Ioo a b ⊆ Ioi (0:ℝ) := by intro r hr; exact ha.trans_lt hr.1
  rw [Set.inter_eq_left.mpr hsub]
end EHP
end
-- ===== EHP.SampledDiskError =====
section
open Polynomial Complex Real MeasureTheory Set Metric Filter
namespace EHP
theorem integral_closedBall_split_radius (f : ℂ → ℝ) (a T : ℝ) (haT : a ≤ T)
    (hi : IntegrableOn f (closedBall 0 T)) :
    (∫ z in closedBall (0:ℂ) T, f z) = (∫ z in closedBall (0:ℂ) a, f z)+
      ∫ z in (fun z : ℂ => ‖z‖) ⁻¹' Ioo a T, f z := by
  let S := (fun z : ℂ => ‖z‖) ⁻¹' Ioo a T
  have hS : MeasurableSet S := measurableSet_Ioo.preimage (by fun_prop)
  have hsub : S ⊆ closedBall 0 T := by
    intro z hz
    exact mem_closedBall_zero_iff.mpr hz.2.le
  have hdis : Disjoint (closedBall (0:ℂ) a) S := by
    apply Set.disjoint_left.mpr
    intro z hz hzs
    exact (not_lt_of_ge (mem_closedBall_zero_iff.mp hz)) hzs.1
  have he : (fun z : ℂ => z ∈ closedBall (0:ℂ) T) =ᵐ[volume] (fun z : ℂ => z ∈ closedBall (0:ℂ) a ∪ S) := by
    filter_upwards [compl_mem_ae_iff.mpr (Measure.addHaar_sphere volume (0:ℂ) T)] with z hz
    have hn : ‖z‖≠T := by
      intro h
      exact hz (mem_sphere_zero_iff_norm.mpr h)
    apply propext
    change z ∈ closedBall (0:ℂ) T ↔ z ∈ (closedBall (0:ℂ) a : Set ℂ) ∪ S
    simp only [mem_closedBall_zero_iff,mem_union,S,mem_preimage,mem_Ioo]
    constructor
    · intro h
      by_cases hza : ‖z‖ ≤ a
      · exact Or.inl hza
      · exact Or.inr ⟨lt_of_not_ge hza,lt_of_le_of_ne h hn⟩
    · rintro (h | h)
      · exact h.trans haT
      · exact h.2.le
  calc
    _ = ∫ z in (closedBall (0:ℂ) a ∪ S : Set ℂ), f z := setIntegral_congr_set he
    _ = _ := setIntegral_union hdis hS
      (hi.mono_set (closedBall_subset_closedBall haT)) (hi.mono_set hsub)
end EHP
end
-- ===== EHP.ExteriorRootEnergyDisk =====
section
open Polynomial Complex Real MeasureTheory Set Metric Filter
open scoped ENNReal Topology
namespace EHP
private theorem circleAverage_single_pole (a : ℂ) (r : ℝ) (ha : ‖a‖  <  r) :
    circleAverage (fun z : ℂ => z/(z-a)) 0 r=1 := by
  have hr := (norm_nonneg a).trans_lt ha
  rw [circleAverage_eq_circleIntegral hr.ne']
  have hk : (∮ z in C(0,r), (z-0)⁻¹ • (z/(z-a))) =
      ∮ z in C(0,r), (z-a)⁻¹ := by
    apply circleIntegral.integral_congr hr.le
    intro z hz
    have hzn := mem_sphere_zero_iff_norm.mp hz
    have hz₀ : z≠0 := norm_ne_zero_iff.mp (hzn.trans_ne hr.ne')
    simp [sub_zero,smul_eq_mul,div_eq_mul_inv,hz₀]
  rw [hk,circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_zero_iff.mpr ha)]
  rw [smul_eq_mul]
  exact inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
/-- Outside all the zeros the radial component of the logarithmic
derivative has circle mean equal to the degree divided by the radius. -/
theorem root_radial_projection_mean (p : ℂ[X]) (hp : p.Monic) (hn : 0  <  p.natDegree)
    (ξ : Fin p.natDegree → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots)
    (hunit : ∀ j, ‖ξ j‖ ≤ 1) (r : ℝ) (hr : 1  <  r) :
    circleAverage (fun z : ℂ => (z*(p.derivative.eval z/p.eval z)).re/‖z‖) 0 r =
      (p.natDegree:ℝ)/r := by
  have hr₀ : 0  <  r := by linarith
  let f (z : ℂ) := z*(p.derivative.eval z/p.eval z)
  have hnz (z : ℂ) (hz : z∈sphere 0 r) : p.eval z≠0 :=
    (polynomial_exterior_nonzero p hp hn ξ hξ hunit z
      (by rwa [mem_sphere_zero_iff_norm.mp hz])).1
  have hcont : ContinuousOn f (sphere 0 r) :=
    continuousOn_id.mul (p.derivative.continuous.continuousOn.div p.continuous.continuousOn hnz)
  have hmean : circleAverage f 0 r=(p.natDegree:ℂ) := by
    calc
      _ = circleAverage (fun z : ℂ => ∑ j, z/(z-ξ j)) 0 r := by
        apply circleAverage_congr_sphere
        intro z hz
        rw [abs_of_pos hr₀] at hz
        simpa only [f,mul_div_assoc] using root_enumeration_directional_logarithmic_derivative
          p ξ hξ z z (hnz z hz)
      _ = ∑ j, circleAverage (fun z : ℂ => z/(z-ξ j)) 0 r := by
        apply circleAverage_fun_sum
        intro j _
        apply ContinuousOn.circleIntegrable hr₀.le
        apply continuousOn_id.div (continuousOn_id.sub continuousOn_const)
        intro z hz
        change z - ξ j ≠ 0
        apply sub_ne_zero.mpr
        intro he
        have hnorm := mem_sphere_zero_iff_norm.mp hz
        rw [he] at hnorm
        exact ((hunit j).trans_lt hr).ne hnorm
      _ = _ := by simp only [circleAverage_single_pole _ r ((hunit _).trans_lt hr),
          Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have hreal := Complex.reCLM.circleAverage_comp_comm (hcont.circleIntegrable hr₀.le)
  simp only [Function.comp_def,Complex.reCLM_apply,hmean,Complex.natCast_re] at hreal
  calc
    _ = circleAverage (fun z : ℂ => r⁻¹ • (f z).re) 0 r := by
      apply circleAverage_congr_sphere
      intro z hz
      rw [abs_of_pos hr₀] at hz
      change (f z).re / ‖z‖ = r⁻¹ • (f z).re
      rw [mem_sphere_zero_iff_norm.mp hz,div_eq_inv_mul,smul_eq_mul]
    _ = _ := by rw [circleAverage_fun_smul,hreal,smul_eq_mul,div_eq_inv_mul]
private theorem radial_projection_norm_bound (z v : ℂ) : |(z*v).re/‖z‖| ≤ ‖v‖ := by
  by_cases hz : z=0
  · simp [hz]
  · rw [abs_div,abs_of_nonneg (norm_nonneg z)]
    apply (div_le_iff₀ (norm_pos_iff.mpr hz)).mpr
    simpa only [norm_mul,mul_comm] using Complex.abs_re_le_norm (z*v)
/-- The integral of the norm over a root-free annulus is at least the
integral for a power of the same degree. -/
theorem logDerivative_annulus_lower (p : ℂ[X]) (hp : p.Monic) (hn : 0  <  p.natDegree)
    (ξ : Fin p.natDegree → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots)
    (hunit : ∀ j, ‖ξ j‖ ≤ 1) (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) :
    2*Real.pi*(p.natDegree:ℝ)*(b-a) ≤ 
      ∫ z in (fun z : ℂ => ‖z‖) ⁻¹' Ioo a b, ‖p.derivative.eval z/p.eval z‖ := by
  let V (z : ℂ) := p.derivative.eval z/p.eval z
  let f (z : ℂ) := (z*V z).re/‖z‖
  let S := (fun z : ℂ => ‖z‖) ⁻¹' Ioo a b
  have him : Measurable f := by dsimp [f,V]; fun_prop
  have hi : IntegrableOn (fun z => ‖V z‖) S :=
    (integrable_logDerivative_norm_disk p hp.ne_zero 0 b (by linarith)).mono_set
      (fun _ hz => mem_closedBall_zero_iff.mpr hz.2.le)
  have hfi : IntegrableOn f S := hi.mono' him.aestronglyMeasurable
    (Eventually.of_forall (fun z => radial_projection_norm_bound z (V z)))
  have hproj := integral_annulus_circleAverage f him a b (by linarith) hfi
  have he : (∫ r in Ioo a b, 2*Real.pi*r*circleAverage f 0 r) =
      ∫ _r in Ioo a b, 2*Real.pi*(p.natDegree:ℝ) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    dsimp only [f,V]
    rw [root_radial_projection_mean p hp hn ξ hξ hunit r (ha.trans_lt hr.1)]
    field_simp [(by linarith [hr.1] : r≠0)]
  rw [he,setIntegral_const,Real.volume_real_Ioo_of_le hab,smul_eq_mul,mul_comm (b-a)] at hproj
  exact hproj.ge.trans (integral_mono_ae hfi hi
    (Eventually.of_forall (fun z => (le_abs_self _).trans (radial_projection_norm_bound z (V z)))))
end EHP
end
-- ===== EHP.RootEnergyExhaustion =====
section
open Polynomial Complex MeasureTheory Set Metric Filter
open scoped Topology ENNReal
namespace EHP
/-- An upper bound for the normalized integrals of the nonnegative root
defect on all centered disks is also an upper bound for the full energy. -/
theorem weightedRootEnergy_le_of_disk_bounds {m : ℕ} (ξ : Fin m → ℂ) (B : ℝ)
    (hR : ∀ R : ℝ, 0  <  R →
      (∫ z in closedBall (0:ℂ) R, rootTriangleDefect ξ z)/Real.pi ≤ B) :
    weightedRootEnergy ξ (fun _ => 1) ≤ ENNReal.ofReal B := by
  have hglobal : (∫⁻ z : ℂ, ENNReal.ofReal (rootTriangleDefect ξ z)) ≤ 
      ENNReal.ofReal (Real.pi*B) := by
    let S : ℕ → Set ℂ := fun j => closedBall 0 ((j:ℝ)+1)
    have hcover : (⋃ j, S j)=univ := by
      apply eq_univ_of_forall
      intro z
      obtain ⟨j,hj⟩ := exists_nat_gt ‖z‖
      exact mem_iUnion.mpr ⟨j,mem_closedBall_zero_iff.mpr (by linarith)⟩
    have hmono : Monotone S := by
      intro i j hij
      apply closedBall_subset_closedBall
      exact_mod_cast (Nat.add_le_add_right hij 1)
    rw [← setLIntegral_univ,← hcover,setLIntegral_iUnion_of_directed _ hmono.directed_le]
    apply iSup_le
    intro j
    have hj : 0  <  (j:ℝ)+1 := by positivity
    rw [← ofReal_integral_eq_lintegral_ofReal (rootTriangleDefect_integrable_disk ξ 0 _ hj)
      (Eventually.of_forall (fun z => rootTriangleDefect_nonneg ξ z))]
    apply ENNReal.ofReal_le_ofReal
    have hh := (div_le_iff₀ Real.pi_pos).mp (hR _ hj)
    simpa only [mul_comm] using hh
  calc
    weightedRootEnergy ξ (fun _ => 1) =
        (ENNReal.ofReal Real.pi)⁻¹*(∫⁻ z : ℂ, ENNReal.ofReal (rootTriangleDefect ξ z)) := by
      simp only [weightedRootEnergy,weightedRootDefect_one]
    _ ≤ (ENNReal.ofReal Real.pi)⁻¹*ENNReal.ofReal (Real.pi*B) := by gcongr
    _ = ENNReal.ofReal B := by
      rw [ENNReal.ofReal_mul Real.pi_pos.le,← mul_assoc,
        ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr Real.pi_pos)) ENNReal.ofReal_ne_top,one_mul]
/-- The energy of all the roots reduces the available integral of the
logarithmic derivative on any disk containing the closed unit disk. -/
theorem integral_logDerivative_norm_disk_with_root_energy (p : ℂ[X]) (hp : p.Monic)
    (hn : 0  <  p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (a : ℝ) (ha : 1 ≤ a) :
    (∫ z in closedBall (0:ℂ) a, ‖p.derivative.eval z/p.eval z‖) +
      Real.pi*(weightedRootEnergy ξ (fun _ => 1)).toReal ≤ 2*Real.pi*(p.natDegree:ℝ)*a := by
  let V (z : ℂ) := ‖p.derivative.eval z/p.eval z‖
  let J := 2*(p.natDegree:ℝ)*a-(∫ z in closedBall (0:ℂ) a, V z)/Real.pi
  have hpi := Real.pi_pos
  have hR (R : ℝ) (hR : 0  <  R) :
      (∫ z in closedBall (0:ℂ) R, rootTriangleDefect ξ z)/Real.pi ≤ J := by
    let T := max a R
    have haT : a ≤ T := le_max_left _ _
    have hRT : R ≤ T := le_max_right _ _
    have hT := hR.trans_le hRT
    have hmono := setIntegral_mono_set (rootTriangleDefect_integrable_disk ξ 0 T hT)
      (Eventually.of_forall (fun z => rootTriangleDefect_nonneg ξ z))
      (Eventually.of_forall (closedBall_subset_closedBall hRT))
    apply (div_le_div_of_nonneg_right hmono hpi.le).trans
    have hdisk := root_energy_disk_bound p hp.ne_zero ξ hξ T hT
    apply hdisk.trans
    change 2*(p.natDegree:ℝ)*T-(∫ z in closedBall (0:ℂ) T, V z)/Real.pi ≤ 
      2*(p.natDegree:ℝ)*a-(∫ z in closedBall (0:ℂ) a, V z)/Real.pi
    have hsplit := integral_closedBall_split_radius V a T haT
      (integrable_logDerivative_norm_disk p hp.ne_zero 0 T hT)
    have hann := logDerivative_annulus_lower p hp hn ξ hξ hunit a T ha haT
    change 2*Real.pi*(p.natDegree:ℝ)*(T-a) ≤ 
      ∫ z in (fun z : ℂ => ‖z‖) ⁻¹' Ioo a T, V z at hann
    apply (mul_le_mul_iff_of_pos_right hpi).mp
    simp only [sub_mul,div_mul_cancel₀ _ hpi.ne']
    linarith only [hsplit,hann]
  have hnon : 0 ≤ ∫ z in closedBall (0:ℂ) 1, rootTriangleDefect ξ z :=
    integral_nonneg (fun z => rootTriangleDefect_nonneg ξ z)
  have hJ : 0 ≤ J := (div_nonneg hnon hpi.le).trans (hR 1 zero_lt_one)
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top (weightedRootEnergy_le_of_disk_bounds ξ J hR)
  rw [ENNReal.toReal_ofReal hJ] at he
  dsimp only [J] at he
  have hh := mul_le_mul_of_nonneg_right he hpi.le
  rw [sub_mul,div_mul_cancel₀ _ hpi.ne'] at hh
  change (∫ z in closedBall (0:ℂ) a, V z) + _ ≤ _
  linarith only [hh]
end EHP
end
-- ===== EHP.ExteriorSamplingIntegral =====
section
open Polynomial Complex Real MeasureTheory Set Metric Filter
namespace EHP
/-- Signed error between the circle mean and the sampled sine in the
logarithmic derivative integral. -/
def sampledBias (p : ℂ[X]) (k : ℕ) (ψ : ℝ) (z : ℂ) : ℝ :=
  ‖p.derivative.eval z/p.eval z‖*(2/Real.pi-sampledSine k
    (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg))
def sampledLowerError (k : ℕ) : ℝ :=
  2/Real.pi-Real.cos (Real.pi/(2*(k:ℝ)))/((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ))))
theorem sampledBias_average_of_modes (p : ℂ[X]) (hp : p.Monic) (hn : 0  <  p.natDegree)
    (ξ : Fin p.natDegree → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots)
    (hunit : ∀ j, ‖ξ j‖ ≤ 1) (k : ℕ) (hk : 0  <  k) (ψ r C : ℝ) (hr : 1  <  r)
    (hmodes : ∀ q : ℕ, ‖circleAverage (polynomialExteriorMode p k (q+1)) 0 r‖ ≤ C) :
    |circleAverage (sampledBias p k ψ) 0 r| ≤ sampledLowerError k*C := by
  have hs := polynomial_sampled_circle_fourier p hp hn ξ hξ hunit k hk ψ r hr
  have hc := (sampledSine_cosine_coefficient_sum k hk).mul_right C
  have hb := hs.norm_le_of_bounded hc (fun q => by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sampled_cosine_coefficient_nonneg k q hk)]
    exact mul_le_mul_of_nonneg_left ((abs_re_phase_mul_le (q+1) ψ _).trans (hmodes q))
      (sampled_cosine_coefficient_nonneg k q hk))
  unfold sampledBias sampledLowerError
  simpa only [Real.norm_eq_abs] using hb
theorem exterior_power_integral_at (T : ℝ) (hT : 0  <  T) (n : ℕ) (hn : 0  <  n) :
    IntegrableOn (fun r : ℝ => (T/r)^(2*n)) (Ioi T) ∧
      (∫ r : ℝ in Ioi T, (T/r)^(2*n))=T/(2*(n:ℝ)-1) := by
  have he : radialLinearKernel T 1 (n-1)=(fun r : ℝ => (T/r)^(2*n)) := by
    ext r
    simp only [radialLinearKernel,sub_self,Real.rpow_zero,one_mul,show n-1+1=n by omega]
  have h := radialLinearKernel_integral T 1 T (n-1) hT (by norm_num)
  rw [he] at h
  refine ⟨h.1,?_⟩
  rw [h.2]
  simp [linearTailWeight,show n-1+1=n by omega,div_self hT.ne',div_eq_mul_inv]
/-- Integrating the common majorant for every nonconstant Fourier mode
gives a signed-area error uniform in the outer radius. -/
theorem sampledBias_annulus_of_modes (p : ℂ[X]) (hp : p.Monic) (hn : 0  <  p.natDegree)
    (ξ : Fin p.natDegree → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots)
    (hunit : ∀ j, ‖ξ j‖ ≤ 1) (k : ℕ) (hk : 0  <  k) (ψ T C S : ℝ)
    (hT : 1  <  T) (hC : 0 ≤ C) (hS : T ≤ S)
    (hmodes : ∀ r : ℝ, T ≤ r → ∀ q : ℕ,
      ‖circleAverage (polynomialExteriorMode p k (q+1)) 0 r‖ ≤ 
      (p.natDegree:ℝ)/r*(C*(T/r)^(2*(p.natDegree+k)))) :
    |(1/2:ℝ)*(∫ z in (fun z : ℂ => ‖z‖) ⁻¹' Ioo T S, sampledBias p k ψ z)| ≤ 
      Real.pi*(p.natDegree:ℝ)*sampledLowerError k*C*T/(2*((p.natDegree+k:ℕ):ℝ)-1) := by
  let f := sampledBias p k ψ
  let E := fun r : ℝ => circleAverage f 0 r
  let D := Real.pi*(p.natDegree:ℝ)*sampledLowerError k*C
  let N := p.natDegree+k
  have hβ : 0 ≤ sampledLowerError k := sampledSine_lower_error_nonneg k hk
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hT₀ : 0  <  T := by linarith
  have hS₀ := hT₀.trans_le hS
  have hpow := exterior_power_integral_at T hT₀ N (by dsimp [N]; omega)
  have hiM : IntegrableOn (fun r : ℝ => D*(T/r)^(2*N)) (Ioi T) := hpow.1.const_mul D
  have hnM : 0 ≤ᵐ[volume.restrict (Ioi T)] (fun r : ℝ => D*(T/r)^(2*N)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr₀ := hT₀.trans (show T  <  r from hr)
    positivity
  have hm : Measurable f := by
    dsimp only [f,sampledBias]
    apply Measurable.mul (by fun_prop)
    exact measurable_const.sub ((continuous_sampledSine k).measurable.comp (by fun_prop))
  have hi : IntegrableOn f ((fun z : ℂ => ‖z‖) ⁻¹' Ioo T S) := by
    have h := ((sampled_interior_integrable p hp.ne_zero k hk ψ S hS₀).neg).mono_set
      (show (fun z : ℂ => ‖z‖) ⁻¹' Ioo T S ⊆ closedBall 0 S from
        fun z hz => mem_closedBall_zero_iff.mpr hz.2.le)
    convert h using 1
    funext z
    simp only [f,sampledBias,Pi.neg_apply]; ring
  have hpolar : (1/2:ℝ)*(∫ z in (fun z : ℂ => ‖z‖) ⁻¹' Ioo T S, f z)=
      ∫ r in Ioo T S, Real.pi*r*E r := by
    rw [integral_annulus_circleAverage f hm T S hT₀.le hi,←integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun r => by dsimp [E]; ring)
  have hsub : Ioo T S ⊆ Ioi T := fun _ h => h.1
  have hmeas : AEStronglyMeasurable (fun r : ℝ => Real.pi*r*E r) (volume.restrict (Ioo T S)) := by
    exact ((measurable_const.mul measurable_id).mul (measurable_sampled_circle_average p k ψ)).aestronglyMeasurable
  have hbound : ∀ᵐ r : ℝ ∂volume.restrict (Ioo T S), ‖Real.pi*r*E r‖ ≤ D*(T/r)^(2*N) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hTr : T  <  r := hr.1
    have hr₀ := hT₀.trans hTr
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (mul_pos Real.pi_pos hr₀)]
    have hh := sampledBias_average_of_modes p hp hn ξ hξ hunit k hk ψ r _
      (hT.trans hTr) (hmodes r hTr.le)
    apply (mul_le_mul_of_nonneg_left hh (mul_pos Real.pi_pos hr₀).le).trans_eq
    dsimp only [D,N]
    field_simp
  have hmaj := hiM.mono_set hsub
  have hlocal := hmaj.mono' hmeas hbound
  rw [show sampledBias p k ψ=f by rfl,hpolar]
  calc
    _ ≤ ∫ r in Ioo T S, ‖Real.pi*r*E r‖ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun r : ℝ => Real.pi*r*E r) (μ:=volume.restrict (Ioo T S))
    _ ≤ ∫ r in Ioo T S, D*(T/r)^(2*N) := integral_mono_ae hlocal.norm hmaj hbound
    _ ≤ ∫ r in Ioi T, D*(T/r)^(2*N) :=
      setIntegral_mono_set hiM hnM (Eventually.of_forall (fun _ h => hsub h))
    _ = _ := by rw [integral_const_mul,hpow.2]; dsimp only [D,N]; ring
end EHP
end
-- ===== EHP.Certificates.ConditionalDescentData =====
section
open Finset
namespace EHP.Certificates
def samplingFactorLower (k : ℕ) : ℚ :=
  1/(1-(samplingPiLower/(2*(k:ℚ)))^2/6+(samplingAngleUpper k)^4/120)
def rationalContourSamplingUpper (n k : ℕ) (T ρ : ℚ) : ℚ :=
  samplingPiUpper*((n-k:ℕ):ℚ)*T*
    (1/((k:ℚ)*samplingSinLower k)-2/samplingPiUpper+
      (2/samplingPiLower-samplingCosLower k/((k:ℚ)*samplingAngleUpper k))*
        ρ/(2*(n:ℚ)-1))
def descentDiskRate (n k : ℕ) : ℚ :=
  (2*(5/4:ℚ))^k*(17/12:ℚ)^(n-k)/
    (((999/1000:ℚ)*(3/2))^(2*n)*(179/200:ℚ)^(n-k))
def diskSamplingUpper (n k : ℕ) : ℚ :=
  rationalContourSamplingUpper n k (3/2) (descentDiskRate n k)
namespace DescentRadiusBand
end DescentRadiusBand
end EHP.Certificates
end
-- ===== EHP.SampledEnergyGain =====
section
open Polynomial Complex MeasureTheory Set Metric Filter
open scoped ENNReal Topology
namespace EHP
/-- The maximum of the sampled sine divided by its circle mean. -/
def sampledEnergyFactor (k : ℕ) : ℝ :=
  Real.pi / (2*((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ)))))
theorem sampledEnergyFactor_eq (k : ℕ) :
    sampledEnergyFactor k =
      1+Real.pi/2*(1/((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ))))-2/Real.pi) := by
  let s := (k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ)))
  change Real.pi/(2*s) = 1 + Real.pi/2*(1/s-2/Real.pi)
  rw [mul_sub,show Real.pi/2*(2/Real.pi)=1 by field_simp]
  ring
def sampledUpperError (k : ℕ) : ℝ :=
  1/((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ))))-2/Real.pi
theorem sampled_inner_disk_energy (p : ℂ[X]) (hp : p.Monic) (hn : 0  <  p.natDegree)
    (ξ : Fin p.natDegree → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots)
    (hunit : ∀ j, ‖ξ j‖ ≤ 1) (k : ℕ) (hk : 0  <  k) (ψ a₀ : ℝ) (ha₀ : 1 ≤ a₀) :
    (1/2:ℝ)*(∫ z in closedBall (0:ℂ) a₀, ‖p.derivative.eval z/p.eval z‖ *
      (sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)-2/Real.pi)) ≤ 
      Real.pi*(p.natDegree:ℝ)*a₀*sampledUpperError k -
        Real.pi/2*sampledUpperError k*(weightedRootEnergy ξ (fun _ => 1)).toReal := by
  let U := (weightedRootEnergy ξ (fun _ => 1)).toReal
  let α := sampledUpperError k
  let V (z : ℂ) := p.derivative.eval z/p.eval z
  have hα : 0 ≤ α := sampledSine_upper_error_nonneg k hk
  have hi := sampled_interior_integrable p hp.ne_zero k hk ψ a₀ (by linarith)
  have hV := integrable_logDerivative_norm_disk p hp.ne_zero 0 a₀ (by linarith)
  have hm : (∫ z in closedBall (0:ℂ) a₀, ‖V z‖ *
      (sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(V z).arg)-2/Real.pi)) ≤ 
      ∫ z in closedBall (0:ℂ) a₀, ‖V z‖*α := by
    apply integral_mono_ae hi (hV.mul_const α)
    exact Eventually.of_forall (fun z => mul_le_mul_of_nonneg_left
      (sub_le_sub_right (sampledSine_bounds k hk _).2 _) (norm_nonneg _))
  rw [integral_mul_const] at hm
  have hcorr := integral_logDerivative_norm_disk_with_root_energy p hp hn ξ hξ hunit a₀ ha₀
  change (∫ z in closedBall (0:ℂ) a₀, ‖V z‖) + Real.pi*U ≤ _ at hcorr
  change (1/2:ℝ)*_ ≤ Real.pi*(p.natDegree:ℝ)*a₀*α-Real.pi/2*α*U
  linarith only [hm,mul_le_mul_of_nonneg_right hcorr hα]
end EHP
end
-- ===== EHP.CenteredContourEnergy =====
section
open Polynomial Complex MeasureTheory Set Metric Filter
open scoped ENNReal
namespace EHP
def sampledContourError (m k : ℕ) (T ρ : ℝ) : ℝ :=
  Real.pi*(m:ℝ)*T*(sampledUpperError k+sampledLowerError k*ρ/(2*((m+k:ℕ):ℝ)-1))
end EHP
end
-- ===== EHP.DescentSamplingBound =====
section
namespace EHP
open Certificates
theorem sampled_trig_error_enclosures (k : ℕ) (hk : 2 ≤ k)
    (hsin : 0 < samplingSinLower k) (hcos : 0 ≤ samplingCosLower k) :
    let K := (k:ℝ)
    let x := Real.pi/(2*K)
    (1/(K*Real.sin x)-2/Real.pi ≤ 1/(K*(samplingSinLower k:ℝ))-2/(samplingPiUpper:ℝ)) ∧
    (2/Real.pi-Real.cos x/(K*Real.sin x) ≤ 
      2/(samplingPiLower:ℝ)-(samplingCosLower k:ℝ)/(K*(samplingAngleUpper k:ℝ))) := by
  let K := (k:ℝ)
  let x := Real.pi/(2*K)
  let y := (samplingAngleUpper k:ℝ)
  let lo := (samplingPiLower:ℝ)
  let hi := (samplingPiUpper:ℝ)
  have hpiL : lo ≤ Real.pi := by norm_num [lo,samplingPiLower]; linarith only [Real.pi_gt_d20]
  have hpiU : Real.pi ≤ hi := by norm_num [hi,samplingPiUpper]; linarith only [Real.pi_lt_d20]
  have hhi : 0 < hi := Real.pi_pos.trans_le hpiU
  have hlo : 0 < lo := by norm_num [lo,samplingPiLower]
  have hK : 0 < K := by dsimp [K]; exact_mod_cast (by omega : 0 < k)
  have hden : 0 < 2*K := by positivity
  have hy : y=hi/(2*K) := by simp [y,hi,K,samplingAngleUpper]
  have hx : 0 < x := by dsimp [x]; positivity
  have hxy : x ≤ y := by rw [hy]; exact div_le_div_of_nonneg_right hpiU hden.le
  have hlx : lo/(2*K) ≤ x := div_le_div_of_nonneg_right hpiL hden.le
  have hbot : (samplingSinLower k:ℝ) ≤ Real.sin x := by
    have h := Real.sin_ge_sub_cube hx.le
    have hrepr : (samplingSinLower k:ℝ)=lo/(2*K)-y^3/6 := by simp [lo,K,y,samplingSinLower]
    rw [hrepr]
    linarith only [h,hlx,pow_le_pow_left₀ hx.le hxy 3]
  have htop : Real.sin x ≤ y := (Real.sin_le hx.le).trans hxy
  have hc : (samplingCosLower k:ℝ) ≤ Real.cos x := by
    have hrepr : (samplingCosLower k:ℝ)=1-y^2/2 := by simp [y,samplingCosLower]
    rw [hrepr]
    linarith only [Real.one_sub_sq_div_two_le_cos (x:=x),pow_le_pow_left₀ hx.le hxy 2]
  have hA := mul_pos hK ((Rat.cast_pos (K:=ℝ)).mpr hsin)
  have hlow := mul_le_mul_of_nonneg_left hbot hK.le
  have hhigh := mul_le_mul_of_nonneg_left htop hK.le
  have hAs := hA.trans_le hlow
  have hα : 1/(K*Real.sin x)-2/Real.pi ≤ 1/(K*(samplingSinLower k:ℝ))-2/hi :=
    sub_le_sub (one_div_le_one_div_of_le hA hlow)
      (div_le_div_of_nonneg_left (by norm_num) Real.pi_pos hpiU)
  have hβ : 2/Real.pi-Real.cos x/(K*Real.sin x) ≤ 2/lo-(samplingCosLower k:ℝ)/(K*y) := by
    apply sub_le_sub (div_le_div_of_nonneg_left (by norm_num) hlo hpiL)
    exact (div_le_div_of_nonneg_left (Rat.cast_nonneg.mpr hcos) hAs hhigh).trans
      (div_le_div_of_nonneg_right hc hAs.le)
  exact ⟨hα,hβ⟩
end EHP
end
-- ===== EHP.ConditionalSamplingBound =====
section
namespace EHP
open Certificates
theorem samplingFactorLower_le (k : ℕ) (hk : 2 ≤ k) :
    (samplingFactorLower k:ℝ) ≤ sampledEnergyFactor k := by
  let K := (k:ℝ)
  let x := Real.pi/(2*K)
  let lo := (samplingPiLower:ℝ)/(2*K)
  let hi := (samplingAngleUpper k:ℝ)
  let A := 1-lo^2/6+hi^4/120
  have hK : (2:ℝ) ≤ K := by dsimp [K]; exact_mod_cast hk
  have hden : 0  <  2*K := by linarith
  have hx : 0  <  x := div_pos Real.pi_pos hden
  have hsin : 0  <  Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx
    (div_lt_self Real.pi_pos (by linarith : 1  <  2*K))
  have hlx : lo ≤ x := div_le_div_of_nonneg_right
    (by norm_num [samplingPiLower]; linarith only [Real.pi_gt_d20]) hden.le
  have hlo : 0 ≤ lo := div_nonneg (by norm_num [samplingPiLower]) hden.le
  have hhi : hi=(samplingPiUpper:ℝ)/(2*K) := by simp [hi,K,samplingAngleUpper]
  have hxh : x ≤ hi := by
    rw [hhi]
    exact div_le_div_of_nonneg_right (by norm_num [samplingPiUpper]; linarith only [Real.pi_lt_d20]) hden.le
  have ht := (abs_le.mp (sinTaylor_error 4 x)).2
  have htay : sinTaylor 4 x=x-x^3/6 := by
    norm_num [sinTaylor,Finset.sum_range_succ,trigZeroCoeff,Nat.factorial]
    <;> ring
  rw [htay,abs_of_pos hx] at ht
  norm_num [Nat.factorial] at ht
  have hv : Real.sin x ≤ x*(1-x^2/6+x^4/120) := by linarith only [ht]
  have hquad : 1-x^2/6+x^4/120 ≤ A := by
    dsimp only [A]
    linarith only [pow_le_pow_left₀ hlo hlx 2,pow_le_pow_left₀ hx.le hxh 4]
  have hupper := hv.trans (mul_le_mul_of_nonneg_left hquad hx.le)
  have hA : 0  <  A := pos_of_mul_pos_right (hsin.trans_le hupper) hx.le
  have hrepr : sampledEnergyFactor k=x/Real.sin x := by
    unfold sampledEnergyFactor
    change Real.pi/(2*(K*Real.sin x))=(Real.pi/(2*K))/Real.sin x
    ring
  rw [hrepr]
  have hr : (samplingFactorLower k:ℝ)=1/A := by
    simp [samplingFactorLower,A,hi,lo,K]
  rw [hr]
  exact (div_le_div_iff₀ hA hsin).mpr (by simpa only [one_mul] using hupper)
end EHP
end
-- ===== EHP.CertifiedContourSampling =====
section
open Polynomial
namespace EHP
open Certificates
theorem rational_contour_sampling_bound (n k : ℕ) (hk : 2 ≤ k) (hkn : k < n)
    (hsin : 0 < samplingSinLower k) (hcos : 0 ≤ samplingCosLower k) (T ρ : ℚ)
    (hT : 0 ≤ T) (hρ : 0 ≤ ρ) :
    sampledContourError (n-k) k T ρ ≤ (rationalContourSamplingUpper n k T ρ:ℝ) := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hden : 0 ≤ 2*(n:ℝ)-1 := by linarith
  have hrate : 0 ≤ (ρ:ℝ) := by exact_mod_cast hρ
  have hTr : 0 ≤ (T:ℝ) := by exact_mod_cast hT
  obtain ⟨ha,hb⟩ := sampled_trig_error_enclosures k hk hsin hcos
  have hsum := add_le_add ha (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb hrate) hden)
  have hsum₀ := add_nonneg (sampledSine_upper_error_nonneg k (by omega)) (div_nonneg
    (mul_nonneg (sampledSine_lower_error_nonneg k (by omega)) hrate) hden)
  have hpi : Real.pi ≤ (samplingPiUpper:ℝ) := by norm_num [samplingPiUpper]; linarith only [Real.pi_lt_d20]
  unfold sampledContourError rationalContourSamplingUpper
  rw [Nat.sub_add_cancel hkn.le]
  push_cast
  have hpU : 0 ≤ (samplingPiUpper:ℝ) := Real.pi_pos.le.trans hpi
  apply mul_le_mul _ hsum hsum₀ (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpi (Nat.cast_nonneg _)) hTr
end EHP
end
namespace EHP
noncomputable section
open Polynomial Complex MeasureTheory Set Metric Filter Finset
open scoped ENNReal Topology
open Certificates
def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree-1) = 0
theorem isCentered_iff_sum_roots (p : ℂ[X]) (hp : p.Monic) (hn : 0  <  p.natDegree) :
    IsCentered p ↔ p.roots.sum = 0 := by
  rw [IsCentered, ← nextCoeff_of_natDegree_pos hn,
    (IsAlgClosed.splits p).nextCoeff_eq_neg_sum_roots_of_monic hp, neg_eq_zero]

theorem sampled_bias_exterior_modes {m : ℕ} (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ m) (hd : p.natDegree = m) (hc : IsCentered p) (ξ : Fin m → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ) = p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (k : ℕ) (hk : 0  <  k) (ψ T ρ : ℝ) (hT : 1  <  T) (hT₂ : T ≤ 2) (hρ : 0 ≤ ρ)
    (hmodes : (∑ j, ξ j)=0 → ∀ r, T ≤ r → ∀ q : ℕ,
      ‖Real.circleAverage (polynomialExteriorMode p k (q+1)) 0 r‖ ≤ 
      (m:ℝ)/r*(ρ*(T/r)^(2*(m+k)))) (S : ℝ) (hS : 2 ≤ S) :
    (1/2:ℝ)*(∫ z in closedBall (0:ℂ) S, ‖p.derivative.eval z/p.eval z‖*
        (sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)-2/Real.pi)) ≤ 
      sampledContourError m k T ρ -
      (Real.pi/2*sampledUpperError k)*(weightedRootEnergy ξ (fun _ => 1)).toReal := by
  subst m
  let U := (weightedRootEnergy ξ (fun _ => 1)).toReal
  let Z := Real.pi/2*sampledUpperError k*U
  let K := sampledContourError p.natDegree k T ρ
  let f := fun z : ℂ => ‖p.derivative.eval z/p.eval z‖*(sampledSine k
    (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)-2/Real.pi)
  have hcent : ∑ j, ξ j=0 := by
    have h := (isCentered_iff_sum_roots p hp (by omega)).mp hc
    rw [←hξ] at h
    simpa only [Multiset.sum_coe,List.sum_ofFn] using h
  have hneg : sampledBias p k ψ = -f := by
    funext z
    simp only [sampledBias,f,Pi.neg_apply]
    ring
  have hinner := sampled_inner_disk_energy p hp (by omega) ξ hξ hunit k hk ψ T hT.le
  change (1/2:ℝ)*(∫ z in closedBall (0:ℂ) T, f z) ≤ 
    Real.pi*(p.natDegree:ℝ)*T*sampledUpperError k-Z at hinner
  have hTS := hT₂.trans hS
  have hext := sampledBias_annulus_of_modes p hp (by omega) ξ hξ hunit k hk ψ T
    ρ S hT hρ hTS (hmodes hcent)
  rw [hneg] at hext
  change |(1/2:ℝ)*(∫ z in (fun z : ℂ => ‖z‖) ⁻¹' Ioo T S, -f z)| ≤ _ at hext
  rw [integral_neg,mul_neg,abs_neg] at hext
  change (1/2:ℝ)*(∫ z in closedBall (0:ℂ) S, f z) ≤ K-Z
  rw [integral_closedBall_split_radius f T S hTS
    (sampled_interior_integrable p hp.ne_zero k hk ψ S (by linarith)),mul_add]
  apply (add_le_add hinner ((le_abs_self _).trans hext)).trans_eq
  dsimp only [K,sampledContourError]
  ring

end
end EHP
namespace EHP
noncomputable section
open Polynomial Complex MeasureTheory Set Metric Filter Finset
open scoped ENNReal Topology
open Certificates
theorem sampled_bias_disk {m : ℕ} (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ m) (hd : p.natDegree=m) (hc : IsCentered p) (ξ : Fin m → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖≤1)
    (k : ℕ) (hk : 2 ≤ k) (ψ : ℝ) (sample gain : ℚ)
    (hsin : 0 < samplingSinLower k) (hcos : 0 ≤ samplingCosLower k)
    (hrate : descentDiskRate (m+k) k ≤ 1) (hsample : diskSamplingUpper (m+k) k ≤ sample)
    (hgain : gain ≤ samplingFactorLower k) (S : ℝ) (hS : 2 ≤ S) :
    (1/2:ℝ)*(∫ z in closedBall (0:ℂ) S, ‖p.derivative.eval z/p.eval z‖*
        (sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)-2/Real.pi)) ≤
      (sample:ℝ)-((gain:ℝ)-1)*(weightedRootEnergy ξ (fun _ => 1)).toReal := by
  subst m
  let ρ := descentDiskRate (p.natDegree+k) k
  have hrepr : (ρ:ℝ)=diskContourRate p.natDegree k (999/1000) (3/2) (5/4) (179/200) := by
    unfold ρ descentDiskRate diskContourRate
    push_cast
    rw [Nat.add_sub_cancel]
  have hρr : 0≤(ρ:ℝ) := by
    rw [hrepr]
    apply diskContourRate_nonneg <;> norm_num
  have he := sampled_bias_exterior_modes p hp hn rfl hc ξ hξ hunit k (by omega) ψ
    (3/2) (ρ:ℝ) (by norm_num) (by norm_num) hρr (fun hcent x hx q => by
      rw [hrepr]
      exact disk_polynomialExteriorMode_decay p hp (by omega) ξ hξ hunit hcent k (q+1)
        (by omega) (by omega) (999/1000) (3/2) x (89/200) (5/4) (179/200)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by rw [←hrepr]; exact_mod_cast hrate)) S hS
  have herr := rational_contour_sampling_bound (p.natDegree+k) k hk (by omega) hsin hcos (3/2) ρ
      (by norm_num) (by exact_mod_cast hρr)
  rw [Nat.add_sub_cancel] at herr
  have hupp : sampledContourError p.natDegree k (3/2) (ρ:ℝ) ≤ (sample:ℝ) := by
    exact (by simpa only [diskSamplingUpper, ρ, Rat.cast_div, Rat.cast_ofNat] using herr :
      sampledContourError p.natDegree k (3/2) (ρ:ℝ) ≤ (diskSamplingUpper (p.natDegree+k) k:ℝ)).trans
        ((Rat.cast_le (K:=ℝ)).mpr hsample)
  have hg := ((Rat.cast_le (K:=ℝ)).mpr hgain).trans (samplingFactorLower_le k hk)
  rw [sampledEnergyFactor_eq] at hg
  have hgg : (gain:ℝ)-1 ≤ Real.pi/2*sampledUpperError k := by
    change (gain:ℝ) ≤ 1+Real.pi/2*sampledUpperError k at hg
    linarith only [hg]
  exact he.trans (sub_le_sub hupp (mul_le_mul_of_nonneg_right hgg ENNReal.toReal_nonneg))
end
end EHP


namespace EHP
noncomputable section
open Polynomial Complex Real MeasureTheory Filter Set Metric Finset
open scoped Topology ComplexConjugate
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem rootResolvent_ratio_bounds {m : ℕ} (hm : 0  <  m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (k : ℕ)
    (t : ℂ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r  <  1) (ht : ‖t‖ ≤ r) :
    ‖rootResolvent ξ t ^ k / rootProduct ξ t‖ ≤ (1-r)⁻¹ ^ (m+k) ∧
    ‖rootProduct ξ t / rootResolvent ξ t ^ k‖ ≤ (1+r) ^ (m+k) := by
  have hA := rootResolvent_norm_bounds hm ξ hξ t r hr hr1 ht
  have hB := rootProduct_bounds ξ hξ t r hr hr1 ht
  have hminus : 0  <  1-r := by linarith
  have hplus : 0  <  1+r := by positivity
  have hAp : 0  <  ‖rootResolvent ξ t‖ := (by positivity : 0  <  1/(1+r)).trans_le hA.1
  have hBp : 0  <  ‖rootProduct ξ t‖ := (pow_pos hminus m).trans_le hB.1
  simp only [norm_div,norm_pow]
  constructor
  · calc
      ‖rootResolvent ξ t‖^k / ‖rootProduct ξ t‖
 ≤ (1/(1-r))^k / (1-r)^m := by
        exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hA.2 k)
          (pow_pos hminus m) hB.1
      _ = (1-r)⁻¹^(m+k) := by rw [one_div,pow_add,div_eq_mul_inv,inv_pow]; ring
  · calc
      ‖rootProduct ξ t‖ / ‖rootResolvent ξ t‖^k
 ≤ (1+r)^m / (1/(1+r))^k := by
        exact div_le_div₀ (by positivity) hB.2 (pow_pos (by positivity) k)
          (pow_le_pow_left₀ (by positivity) hA.1 k)
      _ = (1+r)^(m+k) := by rw [one_div,inv_pow,div_inv_eq_mul,pow_add]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem exterior_modes_norm_bounds {m : ℕ} (hm : 0  <  m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (H : ℂ → ℂ) (k q : ℕ)
    (t : ℂ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r  <  1) (ht : ‖t‖ ≤ r) :
    ‖exteriorModePlus ξ H k q t‖ ≤ ‖H t‖ * ((1-r)⁻¹ ^ (m+k))^q ∧
    ‖exteriorModeMinus ξ H k q t‖ ≤ ‖H t‖ * ((1+r) ^ (m+k))^q := by
  have hb := rootResolvent_ratio_bounds hm ξ hξ k t r hr hr1 ht
  simp only [exteriorModePlus,exteriorModeMinus,norm_mul,norm_pow]
  exact ⟨mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb.1 q) (norm_nonneg _),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb.2 q) (norm_nonneg _)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem exteriorModeKernel_annulus {m : ℕ} (hm : 0  <  m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (H : ℂ → ℂ)
    (hH : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1)) (k q : ℕ)
    (r : ℝ) (hr : 2 ≤ r) :
    ∀ w ∈ closedBall (0 : ℂ) ((9/10:ℝ)*r) \ ball 0 1,
      AnalyticAt ℂ (exteriorModeKernel ξ H k q r) w := by
  intro w hw
  have hlo : 1 ≤ ‖w‖ := by simpa only [mem_ball_zero_iff,not_lt] using hw.2
  have hup : ‖w‖ ≤ (9/10:ℝ)*r := mem_closedBall_zero_iff.mp hw.1
  apply exteriorModeKernel_analytic hm ξ hξ H hH k q r (by linarith) w
  constructor
  · have : 1/r  <  1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  · linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem rootResolvent_sqrt_pair_bound {m : ℕ} (hm : 0  <  m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (H : ℂ → ℂ)
    (hH : ∀ t ∈ ball (0 : ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖)
    (t u : ℂ) (ht : ‖t‖ ≤ 5/18) (hu : ‖u‖ ≤ 9/10) :
    ‖H t‖*‖H u‖ ≤ 4 := by
  have ht1 : t ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
  have hu1 : u ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
  have h₁ := (rootResolvent_norm_bounds hm ξ hξ t (5/18) (by norm_num) (by norm_num) ht).2
  have h₂ := (rootResolvent_norm_bounds hm ξ hξ u (9/10) (by norm_num) (by norm_num) hu).2
  rw [← hH t ht1] at h₁
  rw [← hH u hu1] at h₂
  norm_num at h₁ h₂
  have hs : (‖H t‖*‖H u‖)^2 ≤ (18/13:ℝ)*10 := by
    rw [mul_pow]
    exact mul_le_mul h₁ h₂ (sq_nonneg _) (by norm_num)
  nlinarith [mul_nonneg (norm_nonneg (H t)) (norm_nonneg (H u))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem exteriorModeKernel_sphere_bound {m : ℕ} (hm : 0  <  m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (H : ℂ → ℂ)
    (hH : ∀ t ∈ ball (0 : ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖)
    (k q : ℕ) (r : ℝ) (hr : 2 ≤ r) (w : ℂ)
    (hw : ‖w‖=(9/10:ℝ)*r) :
    ‖exteriorModeKernel ξ H k q r w‖ ≤ 
      4*((1+(9/10:ℝ))/((9/10:ℝ)^2*r^2-(9/10:ℝ)))^((m+k)*q) := by
  have hr0 : 0  <  r := by linarith
  have hr2 : 4 ≤ r^2 := by nlinarith
  have hden : 0  <  (9/10:ℝ)*r^2 := by positivity
  let a : ℝ := 1/((9/10:ℝ)*r^2)
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have ha5 : a ≤ 5/18 := by
    dsimp [a]
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have ha1 : a  <  1 := by linarith
  have ht : ‖((r:ℂ)*w)⁻¹‖=a := by
    simp only [norm_inv,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr0.le,hw,a]
    ring
  have hu : ‖conj (w/(r:ℂ))‖=(9/10:ℝ) := by
    rw [norm_conj,norm_div,Complex.norm_real,Real.norm_of_nonneg hr0.le,hw]
    field_simp
  have hplus := (exterior_modes_norm_bounds hm ξ hξ H k q ((r*w)⁻¹) a
    ha0 ha1 ht.le).1
  have hminus := (exterior_modes_norm_bounds hm ξ hξ H k q (conj (w/r)) (9/10)
    (by norm_num) (by norm_num) hu.le).2
  have hpair := rootResolvent_sqrt_pair_bound hm ξ hξ H hH ((r*w)⁻¹) (conj (w/r))
    (ht.le.trans ha5) hu.le
  have hfactors :
      ‖exteriorModePlus ξ H k q ((r*w)⁻¹)‖ *
        ‖exteriorModeMinus ξ H k q (conj (w/r))‖ ≤ 
      4 * (((1-a)⁻¹)^((m+k)*q) * (1+(9/10:ℝ))^((m+k)*q)) := by
    calc
      _ ≤ (‖H ((r*w)⁻¹)‖*((1-a)⁻¹^(m+k))^q) *
          (‖H (conj (w/r))‖*((1+(9/10:ℝ))^(m+k))^q) :=
        mul_le_mul hplus hminus (norm_nonneg _) (by positivity)
      _ = (‖H ((r*w)⁻¹)‖*‖H (conj (w/r))‖) *
          (((1-a)⁻¹)^((m+k)*q)*(1+(9/10:ℝ))^((m+k)*q)) := by
        simp only [pow_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hpair (by positivity)
  have halgebra :
      (((9/10:ℝ)*r)^(2*(m+k)*q))⁻¹ *
        (((1-a)⁻¹)^((m+k)*q)*(1+(9/10:ℝ))^((m+k)*q)) =
      ((1+(9/10:ℝ))/((9/10:ℝ)^2*r^2-(9/10:ℝ)))^((m+k)*q) := by
    rw [Nat.mul_assoc 2 (m+k) q,pow_mul,← inv_pow,← mul_pow,← mul_pow]
    congr 1
    dsimp [a]
    field_simp
  unfold exteriorModeKernel
  rw [norm_mul,norm_mul,norm_inv,norm_pow,norm_conj,hw,mul_assoc]
  calc
    _ ≤ (((9/10:ℝ)*r)^(2*(m+k)*q))⁻¹ *
        (4*(((1-a)⁻¹)^((m+k)*q)*(1+(9/10:ℝ))^((m+k)*q))) :=
      mul_le_mul_of_nonneg_left hfactors (by positivity)
    _ = _ := by rw [← mul_assoc,mul_comm _ 4,mul_assoc,halgebra]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem exteriorModeKernel_average_bound {m : ℕ} (hm : 0  <  m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (H : ℂ → ℂ)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖)
    (k q : ℕ) (r : ℝ) (hr : 2 ≤ r) :
    ‖circleAverage (exteriorModeKernel ξ H k q r) 0 1‖ ≤ 
      4*((1+(9/10:ℝ))/((9/10:ℝ)^2*r^2-(9/10:ℝ)))^((m+k)*q) := by
  apply circleAverage_annulus_bound _ ((9/10:ℝ)*r) _ (by linarith)
    (exteriorModeKernel_annulus hm ξ hξ H hHa k q r hr)
  intro w hw
  exact exteriorModeKernel_sphere_bound hm ξ hξ H hH k q r hr w
    (mem_sphere_zero_iff_norm.mp hw)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem exterior_mode_scalar_decay (r : ℝ) (hr : 2 ≤ r) :
    (1+(9/10:ℝ))/((9/10:ℝ)^2*r^2-(9/10:ℝ)) ≤ (95/117:ℝ)*(2/r)^2 := by
  have hr0 : 0  <  r := by linarith
  have hr2 : 4 ≤ r^2 := by nlinarith
  have hd : 0  <  (9/10:ℝ)^2*r^2-(9/10:ℝ) := by nlinarith
  apply (div_le_iff₀ hd).mpr
  rw [div_pow]
  field_simp
  nlinarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem exteriorModeKernel_average_decay {m : ℕ} (hm : 0  <  m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (H : ℂ → ℂ)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖)
    (k q : ℕ) (r : ℝ) (hr : 2 ≤ r) :
    ‖circleAverage (exteriorModeKernel ξ H k q r) 0 1‖ ≤ 
      4*((95/117:ℝ)*(2/r)^2)^((m+k)*q) := by
  apply (exteriorModeKernel_average_bound hm ξ hξ H hHa hH k q r hr).trans
  have hr2 : 4 ≤ r^2 := by nlinarith
  have hd : 0  <  (9/10:ℝ)^2*r^2-(9/10:ℝ) := by nlinarith
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact pow_le_pow_left₀ (by positivity)
    (exterior_mode_scalar_decay r hr) _

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem polynomialExteriorMode_decay (p : ℂ[X]) (hp : p.Monic)
    (hn : 0  <  p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (k q : ℕ) (r : ℝ) (hr : 2 ≤ r) :
    ‖circleAverage (polynomialExteriorMode p k q) 0 r‖ ≤ 
      4*(p.natDegree:ℝ)/r*((95/117:ℝ)*(2/r)^2)^((p.natDegree+k)*q) := by
  obtain ⟨H,hH0,hHa,hH⟩ := rootResolvent_square_root hn ξ hunit
  have hHnorm : ∀ t ∈ ball (0 : ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖ :=
    fun t ht => (hH t ht).2.2
  rw [polynomialExteriorMode_average_kernel p hp hn ξ hξ hunit H hHnorm k q r (by linarith),
    norm_mul,norm_div,Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg (by linarith : 0 ≤ r)]
  calc
    _ ≤ ((p.natDegree:ℝ)/r)*(4*((95/117:ℝ)*(2/r)^2)^((p.natDegree+k)*q)) :=
      mul_le_mul_of_nonneg_left (exteriorModeKernel_average_decay hn ξ hunit H hHa hHnorm k q r hr)
        (by positivity)
    _ = _ := by ring


end
end EHP

namespace EHP.Certificates
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def samplingUpper (n k : ℕ) : ℚ :=
  2*samplingPiUpper*((n-k:ℕ):ℚ)*
    (1/((k:ℚ)*samplingSinLower k)-2/samplingPiUpper+
    4*(2/samplingPiLower-samplingCosLower k/((k:ℚ)*samplingAngleUpper k))/
      (2*(n:ℚ)-1)*(95/117:ℚ)^n)


end EHP.Certificates

namespace EHP
noncomputable section
open Polynomial Complex MeasureTheory Set Metric Filter Finset
open scoped ENNReal Topology
open Certificates

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem sampled_bias_default {m : ℕ} (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ m) (hd : p.natDegree=m) (hc : IsCentered p) (ξ : Fin m → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (k : ℕ) (hk : 2 ≤ k) (ψ : ℝ) (sample gain : ℚ)
    (hsin : 0  <  samplingSinLower k) (hcos : 0 ≤ samplingCosLower k)
    (hsample : samplingUpper (m+k) k ≤ sample)
    (hgain : gain ≤ samplingFactorLower k) (S : ℝ) (hS : 2 ≤ S) :
    (1/2:ℝ)*(∫ z in closedBall (0:ℂ) S, ‖p.derivative.eval z/p.eval z‖*
        (sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)-2/Real.pi)) ≤ 
      (sample:ℝ)-((gain:ℝ)-1)*(weightedRootEnergy ξ (fun _ => 1)).toReal := by
  subst m
  let ρ : ℚ := 4*(95/117)^(p.natDegree+k)
  have hρ : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hρr : 0 ≤ (ρ:ℝ) := by exact_mod_cast hρ
  have he := sampled_bias_exterior_modes p hp hn rfl hc ξ hξ hunit k (by omega) ψ
    2 (ρ:ℝ) (by norm_num) (by norm_num) hρr (fun _ r hr q => by
      have h := polynomialExteriorMode_decay p hp (by omega) ξ hξ hunit k (q+1) r hr
      let x : ℝ := (95/117)*(2/r)^2
      have hx : 0 ≤ x := by dsimp only [x]; positivity
      have hx1 : x ≤ 1 := by
        dsimp only [x]
        exact mul_le_one₀ (by norm_num) (by positivity)
          (pow_le_one₀ (by positivity) ((div_le_one (by linarith : 0 < r)).mpr hr))
      have hpw : x^((p.natDegree+k)*(q+1)) ≤ x^(p.natDegree+k) := by
        rw [pow_mul]
        exact pow_le_of_le_one (pow_nonneg hx _) (pow_le_one₀ hx hx1) (by omega)
      calc
        _ ≤ 4*(p.natDegree:ℝ)/r*x^(p.natDegree+k) :=
          h.trans (mul_le_mul_of_nonneg_left hpw (by positivity))
        _ = _ := by
          dsimp only [x,ρ]
          push_cast
          rw [mul_pow,←pow_mul]
          ring) S hS
  have herr := rational_contour_sampling_bound (p.natDegree+k) k hk (by omega) hsin hcos 2 ρ
      (by norm_num) hρ
  rw [Nat.add_sub_cancel] at herr
  have hupp : sampledContourError p.natDegree k 2 (ρ:ℝ) ≤ (sample:ℝ) := by
    have hrepr : rationalContourSamplingUpper (p.natDegree+k) k 2 ρ = samplingUpper (p.natDegree+k) k := by
      unfold rationalContourSamplingUpper samplingUpper ρ
      ring
    rw [hrepr, Rat.cast_ofNat] at herr
    exact herr.trans ((Rat.cast_le (K:=ℝ)).mpr hsample)
  have hg := ((Rat.cast_le (K:=ℝ)).mpr hgain).trans (samplingFactorLower_le k hk)
  rw [sampledEnergyFactor_eq] at hg
  have hgg : (gain:ℝ)-1 ≤ Real.pi/2*sampledUpperError k := by
    change (gain:ℝ) ≤ 1+Real.pi/2*sampledUpperError k at hg
    linarith only [hg]
  exact he.trans (sub_le_sub hupp (mul_le_mul_of_nonneg_right hgg ENNReal.toReal_nonneg))
end
end EHP

open EHP EHP.Certificates Polynomial MeasureTheory Filter Set Metric Finset
open scoped ENNReal Topology
set_option maxHeartbeats 0 in
theorem solution : DerivativeRadius.OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  dsimp only [DerivativeRadius.OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2]
  intro k hk hkn q hq hd hc ξ hξ hunit ψ T hT
  let sample : Array ℚ := #[0, 0, 51867037741667/10000000000000, 197371478102009/100000000000000, 97929993639681/100000000000000, 11040613606417/20000000000000, 4172277416171/12500000000000, 10478634696773/50000000000000, 2669106557379/20000000000000]
  let gain : Array ℚ := #[0, 0, 138832971/125000000, 523596541/500000000, 1026171387/1000000000, 50832027/50000000, 505757547/500000000, 1008442061/1000000000, 1006454531/1000000000]
  have hsin : 0 < samplingSinLower k := by interval_cases k <;> decide +kernel
  have hcos : 0 ≤ samplingCosLower k := by interval_cases k <;> decide +kernel
  have hsample : samplingUpper (13-k+k) k ≤ sample[k]?.getD 0 := by interval_cases k <;> decide +kernel
  have hg : gain[k]?.getD 0 ≤ samplingFactorLower k := by interval_cases k <;> decide +kernel
  have h := sampled_bias_default q hq (by omega : 2≤13-k) hd
    (by simpa only [IsCentered, hd] using hc) ξ hξ hunit k hk ψ
    (sample[k]?.getD 0) (gain[k]?.getD 0) hsin hcos hsample hg T hT
  simpa only [sampledSine, weightedRootEnergy, weightedRootDefect_one, rootTriangleDefect, sample, gain] using h
end

end SamplingBias

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bd0e247d53f7dc9f5b3c7e3d87b170bc55760773/proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H4.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2.lean
-- Credit: bigdegenenergy
-- Source PR: https://github.com/lefttosolve2/open-math-agents/pull/304162
namespace CenteredRootLowerBound

namespace Erdos114H2Proof

open MeasureTheory Filter Set Complex
open scoped Topology ENNReal

section AffineInvariance

private lemma det_complex_smul (c : ℂ) :
    ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ).det = ‖c‖ ^ 2 := by
  change LinearMap.det (((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ) :
    ℂ →ₗ[ℝ] ℂ) = ‖c‖ ^ 2
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  have h0 : (((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
      (Complex.basisOneI 0) = c := by
    simp [Complex.coe_basisOneI]
  have h1 : (((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
      (Complex.basisOneI 1) = c * Complex.I := by
    simp [Complex.coe_basisOneI]
  simp only [LinearMap.toMatrix_apply, h0, h1, Complex.coe_basisOneI_repr,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private noncomputable def f2 (t : ℝ) (a b z : ℂ) : ℝ :=
  ‖1 / (z - a)‖ + t * ‖1 / (z - b)‖ - ‖1 / (z - a) + (t : ℂ) * (1 / (z - b))‖

private lemma f2_nonneg {t : ℝ} (ht : 0 ≤ t) (a b z : ℂ) : 0 ≤ f2 t a b z := by
  unfold f2
  have htri := norm_add_le (1 / (z - a)) ((t : ℂ) * (1 / (z - b)))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht] at htri
  linarith

private lemma measurable_f2 (t : ℝ) (a b : ℂ) : Measurable (fun z : ℂ => f2 t a b z) := by
  unfold f2
  fun_prop

private noncomputable def E2 (t : ℝ) (a b : ℂ) : ℝ≥0∞ :=
  (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal (f2 t a b z)

private lemma E2_self {t : ℝ} (ht : 0 ≤ t) (a : ℂ) : E2 t a a = 0 := by
  unfold E2
  have hf : ∀ z : ℂ, f2 t a a z = 0 := by
    intro z
    unfold f2
    have h1 : (1 : ℂ) / (z - a) + (t : ℂ) * (1 / (z - a)) = ((1 + t : ℝ) : ℂ) * (1 / (z - a)) := by
      push_cast; ring
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    ring
  simp [hf]

private lemma hasFDerivAt_of_hasDerivAt_complex {f : ℂ → ℂ} {c z : ℂ}
    (hf : HasDerivAt f c z) :
    HasFDerivAt f ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) z := by
  have h1 : HasFDerivAt f (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c) z := hf.hasFDerivAt
  have heq : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c) =
      c • ContinuousLinearMap.id ℂ ℂ := by
    ext
    simp [mul_comm]
  rw [heq] at h1
  exact h1.restrictScalars ℝ

private lemma E2_scale {t : ℝ} (ht : 0 ≤ t) (a b : ℂ) :
    E2 t a b = ENNReal.ofReal ‖b - a‖ * E2 t 0 1 := by
  by_cases hab : b = a
  · subst hab
    simp [E2_self ht]
  · set c : ℂ := b - a
    have hc : c ≠ 0 := sub_ne_zero.mpr hab
    have hc_norm : 0 < ‖c‖ := norm_pos_iff.mpr hc
    let T : ℂ → ℂ := fun w => a + c * w
    have hT_img : T '' Set.univ = Set.univ := by
      ext z
      simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
      refine ⟨c⁻¹ * (z - a), ?_⟩
      dsimp [T]
      rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul, add_sub_cancel]
    have hT_inj : Set.InjOn T Set.univ := by
      intro x _ y _ hxy
      dsimp [T] at hxy
      exact mul_left_cancel₀ hc (add_left_cancel hxy)
    have hT_deriv : ∀ w ∈ (Set.univ : Set ℂ),
        HasFDerivWithinAt T ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) Set.univ w := by
      intro w _
      have hd : HasDerivAt T c w := by
        simpa [T, mul_one] using ((hasDerivAt_id w).const_mul c).const_add a
      exact (hasFDerivAt_of_hasDerivAt_complex hd).hasFDerivWithinAt
    have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
      (μ := (volume : Measure ℂ)) MeasurableSet.univ hT_deriv hT_inj
      (fun z => ENNReal.ofReal (f2 t a b z))
    rw [hT_img, Measure.restrict_univ] at hcov
    have hpt : ∀ w : ℂ,
        ENNReal.ofReal |((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ).det| *
          ENNReal.ofReal (f2 t a b (T w)) =
        ENNReal.ofReal ‖c‖ * ENNReal.ofReal (f2 t 0 1 w) := by
      intro w
      rw [det_complex_smul, abs_of_nonneg (sq_nonneg ‖c‖),
        ← ENNReal.ofReal_mul (sq_nonneg ‖c‖), ← ENNReal.ofReal_mul hc_norm.le]
      congr 1
      have h1 : T w - a = c * w := by dsimp [T]; ring
      have h2 : T w - b = c * (w - 1) := by dsimp [T, c]; ring
      have hdiv1 : (1 : ℂ) / (T w - a) = c⁻¹ * (1 / (w - 0)) := by
        rw [h1, sub_zero, one_div, mul_inv, one_div, mul_comm]
      have hdiv2 : (1 : ℂ) / (T w - b) = c⁻¹ * (1 / (w - 1)) := by
        rw [h2, one_div, mul_inv, one_div, mul_comm]
      unfold f2
      rw [hdiv1, hdiv2]
      have hcomb : c⁻¹ * (1 / (w - 0)) + (t : ℂ) * (c⁻¹ * (1 / (w - 1))) =
          c⁻¹ * (1 / (w - 0) + (t : ℂ) * (1 / (w - 1))) := by ring
      rw [hcomb, norm_mul, norm_mul, norm_mul, norm_inv]
      have hnorm0 : ‖c‖ ≠ 0 := hc_norm.ne'
      field_simp
    unfold E2
    rw [hcov]
    simp_rw [hpt]
    rw [MeasureTheory.lintegral_const_mul _ ((measurable_f2 t 0 1).ennreal_ofReal)]
    ring

end AffineInvariance

section EllipticPullback

private noncomputable def Phi (w : ℂ) : ℂ := (1 + Complex.cosh w) / 2

private def strip : Set ℂ := {w : ℂ | 0 < w.re ∧ 0 < w.im ∧ w.im < 2 * Real.pi}

private lemma measurableSet_strip : MeasurableSet strip := by
  have h1 : MeasurableSet {w : ℂ | (0 : ℝ) < w.re} :=
    isOpen_lt continuous_const Complex.continuous_re |>.measurableSet
  have h2 : MeasurableSet {w : ℂ | (0 : ℝ) < w.im} :=
    isOpen_lt continuous_const Complex.continuous_im |>.measurableSet
  have h3 : MeasurableSet {w : ℂ | w.im < 2 * Real.pi} :=
    isOpen_lt Complex.continuous_im continuous_const |>.measurableSet
  exact h1.inter (h2.inter h3)

private lemma injOn_Phi_strip : Set.InjOn Phi strip := by
  intro w₁ hw₁ w₂ hw₂ heq
  have hcosh : Complex.cosh w₁ = Complex.cosh w₂ := by
    unfold Phi at heq
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    have := congrArg (fun z : ℂ => 2 * z - 1) heq
    simpa [mul_div_cancel₀ _ h2] using this
  have hexp_eq : Complex.exp w₁ + Complex.exp (-w₁) = Complex.exp w₂ + Complex.exp (-w₂) := by
    unfold Complex.cosh at hcosh
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    have := congrArg (fun z : ℂ => 2 * z) hcosh
    simpa [mul_div_cancel₀ _ h2] using this
  have hfac : (Complex.exp w₁ - Complex.exp w₂) *
      (1 - Complex.exp (-(w₁ + w₂))) = 0 := by
    have ha : Complex.exp (-(w₁ + w₂)) = Complex.exp (-w₁) * Complex.exp (-w₂) := by
      rw [neg_add, Complex.exp_add]
    rw [ha]
    have h1 : Complex.exp w₁ * Complex.exp (-w₁) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have h2 : Complex.exp w₂ * Complex.exp (-w₂) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    linear_combination hexp_eq - Complex.exp (-w₂) * h1 + Complex.exp (-w₁) * h2
  have hne : 1 - Complex.exp (-(w₁ + w₂)) ≠ 0 := by
    intro h0
    have he1 : Complex.exp (-(w₁ + w₂)) = 1 := (sub_eq_zero.mp h0).symm
    have hnorm := congrArg norm he1
    rw [Complex.norm_exp, norm_one] at hnorm
    have hneg : (-(w₁ + w₂)).re < 0 := by
      simp only [Complex.neg_re, Complex.add_re]
      linarith [hw₁.1, hw₂.1]
    have hlt : Real.exp (-(w₁ + w₂)).re < 1 := Real.exp_lt_one_iff.mpr hneg
    linarith
  have he : Complex.exp w₁ = Complex.exp w₂ :=
    sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hne)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have him : w₁.im = w₂.im + (n : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa [Complex.add_im, Complex.mul_im, Complex.I_im, Complex.I_re] using this
  have hpi : 0 < 2 * Real.pi := by positivity
  have hn_lt : (n : ℝ) < 1 := by nlinarith [hw₁.2.1, hw₁.2.2, hw₂.2.1, hw₂.2.2]
  have hn_gt : (-1 : ℝ) < (n : ℝ) := by nlinarith [hw₁.2.1, hw₁.2.2, hw₂.2.1, hw₂.2.2]
  have hn0 : n = 0 := by
    have h1 : n < 1 := by exact_mod_cast hn_lt
    have h2 : -1 < n := by exact_mod_cast hn_gt
    omega
  simpa [hn0] using hn

private lemma cosh_re_im (u v : ℝ) :
    (Complex.cosh ((u : ℂ) + (v : ℂ) * Complex.I)).re = Real.cosh u * Real.cos v ∧
    (Complex.cosh ((u : ℂ) + (v : ℂ) * Complex.I)).im = Real.sinh u * Real.sin v := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  constructor <;>
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.cosh_ofReal_re, Complex.cosh_ofReal_im, Complex.sinh_ofReal_re,
      Complex.sinh_ofReal_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im]

private lemma sinh_re_im (u v : ℝ) :
    (Complex.sinh ((u : ℂ) + (v : ℂ) * Complex.I)).re = Real.sinh u * Real.cos v ∧
    (Complex.sinh ((u : ℂ) + (v : ℂ) * Complex.I)).im = Real.cosh u * Real.sin v := by
  rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  constructor <;>
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.cosh_ofReal_re, Complex.cosh_ofReal_im, Complex.sinh_ofReal_re,
      Complex.sinh_ofReal_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im]

private lemma elliptic_identities {u v : ℝ} (hu : 0 < u) :
    let w : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
    ‖Phi w‖ = (Real.cosh u + Real.cos v) / 2 ∧
    ‖Phi w - 1‖ = (Real.cosh u - Real.cos v) / 2 ∧
    ‖Complex.sinh w / 2‖ ^ 2 = ‖Phi w‖ * ‖Phi w - 1‖ ∧
    Phi w ≠ 0 ∧ Phi w - 1 ≠ 0 := by
  intro w
  obtain ⟨hcre, hcim⟩ := cosh_re_im u v
  obtain ⟨hsre, hsim⟩ := sinh_re_im u v
  have hcs : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
  have hsc : Real.sin v ^ 2 + Real.cos v ^ 2 = 1 := Real.sin_sq_add_cos_sq v
  have hcosh_gt : 1 < Real.cosh u := by
    have h1 := Real.one_le_cosh u
    have hsh : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
    nlinarith [hcs, hsh]
  have hcos_bounds : -1 ≤ Real.cos v ∧ Real.cos v ≤ 1 := abs_le.mp (Real.abs_cos_le_one v)
  have hpos1 : 0 < (Real.cosh u + Real.cos v) / 2 := by linarith
  have hpos2 : 0 < (Real.cosh u - Real.cos v) / 2 := by linarith
  have hPre : (Phi w).re = (1 + Real.cosh u * Real.cos v) / 2 := by
    dsimp only [w, Phi]
    simp only [Complex.div_ofNat_re, Complex.add_re, Complex.one_re, hcre]
  have hPim : (Phi w).im = (Real.sinh u * Real.sin v) / 2 := by
    dsimp only [w, Phi]
    simp only [Complex.div_ofNat_im, Complex.add_im, Complex.one_im, zero_add, hcim]
  have hn1_sq : ‖Phi w‖ ^ 2 = ((Real.cosh u + Real.cos v) / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hPre, hPim]
    linear_combination (-Real.sin v ^ 2 / 4) * hcs + ((Real.cosh u ^ 2 - 1) / 4) * hsc
  have hn2_sq : ‖Phi w - 1‖ ^ 2 = ((Real.cosh u - Real.cos v) / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hPre, hPim]
    linear_combination (-Real.sin v ^ 2 / 4) * hcs + ((Real.cosh u ^ 2 - 1) / 4) * hsc
  have hn1 : ‖Phi w‖ = (Real.cosh u + Real.cos v) / 2 := by
    nlinarith [norm_nonneg (Phi w), hpos1, hn1_sq]
  have hn2 : ‖Phi w - 1‖ = (Real.cosh u - Real.cos v) / 2 := by
    nlinarith [norm_nonneg (Phi w - 1), hpos2, hn2_sq]
  have hdet : ‖Complex.sinh w / 2‖ ^ 2 = ‖Phi w‖ * ‖Phi w - 1‖ := by
    rw [hn1, hn2, Complex.sq_norm, Complex.normSq_apply]
    dsimp only [w]
    simp only [Complex.div_ofNat_re, Complex.div_ofNat_im, hsre, hsim]
    linear_combination (-Real.cos v ^ 2 / 4) * hcs + (Real.cosh u ^ 2 / 4) * hsc
  have hne1 : Phi w ≠ 0 := norm_pos_iff.mp (by rw [hn1]; exact hpos1)
  have hne2 : Phi w - 1 ≠ 0 := norm_pos_iff.mp (by rw [hn2]; exact hpos2)
  exact ⟨hn1, hn2, hdet, hne1, hne2⟩

private lemma elliptic_sq_diff (t u v : ℝ) :
    let w : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
    (((1 + t) * Real.cosh u + (t - 1) * Real.cos v) / 2) ^ 2 -
      ‖(Phi w - 1) + (t : ℂ) * Phi w‖ ^ 2 = t * Real.sin v ^ 2 := by
  intro w
  obtain ⟨hcre, hcim⟩ := cosh_re_im u v
  have hcs : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
  have hsc : Real.sin v ^ 2 + Real.cos v ^ 2 = 1 := Real.sin_sq_add_cos_sq v
  have hre : ((Phi w - 1) + (t : ℂ) * Phi w).re =
      ((1 + t) * Real.cosh u * Real.cos v + (t - 1)) / 2 := by
    dsimp only [w, Phi]
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im, hcre]
    ring
  have him : ((Phi w - 1) + (t : ℂ) * Phi w).im = ((1 + t) * Real.sinh u * Real.sin v) / 2 := by
    dsimp only [w, Phi]
    simp only [Complex.add_im, Complex.sub_im, Complex.one_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im, hcim]
    ring
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  have haux : ((1 + t) * Real.cosh u * Real.cos v + (t - 1)) ^ 2 +
      ((1 + t) * Real.sinh u * Real.sin v) ^ 2 =
      ((1 + t) * Real.cosh u + (t - 1) * Real.cos v) ^ 2 - 4 * t * Real.sin v ^ 2 := by
    linear_combination -((1 + t) ^ 2 * Real.sin v ^ 2) * hcs +
      ((1 + t) ^ 2 * Real.cosh u ^ 2 - (t - 1) ^ 2) * hsc
  linarith

private noncomputable def gEll (t u v : ℝ) : ℝ :=
  ((1 + t) * Real.cosh u + (t - 1) * Real.cos v) / 2 -
    ‖(Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1) + (t : ℂ) * Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖

private lemma E2_ge_elliptic {t : ℝ} (_ht : 0 ≤ t) :
    (ENNReal.ofReal Real.pi)⁻¹ *
      ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (gEll t u v) ≤ E2 t 0 1 := by
  have hderiv : ∀ w ∈ strip,
      HasFDerivWithinAt Phi
        (((Complex.sinh w / 2) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) strip w := by
    intro w _
    have hd : HasDerivAt Phi (Complex.sinh w / 2) w := by
      unfold Phi
      simpa using ((Complex.hasDerivAt_cosh w).const_add (1 : ℂ)).div_const (2 : ℂ)
    exact (hasFDerivAt_of_hasDerivAt_complex hd).hasFDerivWithinAt
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := (volume : Measure ℂ)) measurableSet_strip hderiv injOn_Phi_strip
    (fun z => ENNReal.ofReal (f2 t 0 1 z))
  have hle : ∫⁻ w in strip,
      ENNReal.ofReal |(((Complex.sinh w / 2) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ :
        ℂ →L[ℝ] ℂ).det| * ENNReal.ofReal (f2 t 0 1 (Phi w)) ≤
      ∫⁻ z : ℂ, ENNReal.ofReal (f2 t 0 1 z) := by
    rw [← hcov]
    exact MeasureTheory.setLIntegral_le_lintegral _ _
  have hval : ∀ w ∈ strip,
      ENNReal.ofReal |(((Complex.sinh w / 2) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ :
        ℂ →L[ℝ] ℂ).det| * ENNReal.ofReal (f2 t 0 1 (Phi w)) =
      ENNReal.ofReal (gEll t w.re w.im) := by
    intro w hw
    have hw_eq : (w.re : ℂ) + (w.im : ℂ) * Complex.I = w := Complex.re_add_im w
    obtain ⟨hn1, hn2, hdet, hne1, hne2⟩ := elliptic_identities (u := w.re) (v := w.im) hw.1
    rw [hw_eq] at hn1 hn2 hdet hne1 hne2
    rw [det_complex_smul, abs_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    rw [hdet]
    unfold f2 gEll
    rw [hw_eq, sub_zero]
    have hcomb : (1 : ℂ) / Phi w + (t : ℂ) * (1 / (Phi w - 1)) =
        ((Phi w - 1) + (t : ℂ) * Phi w) / (Phi w * (Phi w - 1)) := by
      field_simp [hne1, hne2]
    rw [hcomb]
    simp only [norm_div, norm_mul, norm_one]
    have hn1_pos : ‖Phi w‖ ≠ 0 := norm_ne_zero_iff.mpr hne1
    have hn2_pos : ‖Phi w - 1‖ ≠ 0 := norm_ne_zero_iff.mpr hne2
    have hring : ‖Phi w‖ * ‖Phi w - 1‖ *
        (1 / ‖Phi w‖ + t * (1 / ‖Phi w - 1‖) -
          ‖Phi w - 1 + (t : ℂ) * Phi w‖ / (‖Phi w‖ * ‖Phi w - 1‖)) =
        ‖Phi w - 1‖ + t * ‖Phi w‖ - ‖Phi w - 1 + (t : ℂ) * Phi w‖ := by
      field_simp [hn1_pos, hn2_pos]
    rw [hring, hn1, hn2]
    ring
  have hstrip_eq : ∫⁻ w in strip, ENNReal.ofReal (gEll t w.re w.im) =
      ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (gEll t u v) := by
    have mp := Complex.volume_preserving_equiv_real_prod
    have hmeq : ∀ w : ℂ, Complex.measurableEquivRealProd w = (w.re, w.im) := fun _ => rfl
    have hpre : Complex.measurableEquivRealProd ⁻¹'
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)) = strip := by
      ext w
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioo, hmeq]
      rfl
    have h1 : ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (gEll t p.1 p.2) =
        ∫⁻ w in strip, ENNReal.ofReal (gEll t w.re w.im) := by
      rw [← hpre]
      exact (mp.setLIntegral_comp_preimage_emb Complex.measurableEquivRealProd.measurableEmbedding
        (fun p : ℝ × ℝ => ENNReal.ofReal (gEll t p.1 p.2))
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi))).symm
    rw [← h1]
    have hmeas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (gEll t p.1 p.2)) := by
      unfold gEll Phi
      fun_prop
    exact MeasureTheory.setLIntegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal (gEll t p.1 p.2))
      hmeas.aemeasurable
  unfold E2
  gcongr
  calc ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal (gEll t u v)
      = ∫⁻ w in strip, ENNReal.ofReal (gEll t w.re w.im) := hstrip_eq.symm
    _ = ∫⁻ w in strip,
          ENNReal.ofReal |(((Complex.sinh w / 2) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ :
            ℂ →L[ℝ] ℂ).det| * ENNReal.ofReal (f2 t 0 1 (Phi w)) :=
        MeasureTheory.setLIntegral_congr_fun measurableSet_strip (fun w hw => (hval w hw).symm)
    _ ≤ ∫⁻ z : ℂ, ENNReal.ofReal (f2 t 0 1 z) := hle

end EllipticPullback

section PartTwoLowerBound

private def cQ : ℕ → ℚ
  | 0 => 1 / 2
  | k + 1 => cQ k * (2 * k + 1) / (2 * k + 4)

private def wQ : ℕ → ℚ
  | 0 => 1 / 2
  | k + 1 => wQ k * (2 * k + 3) / (2 * k + 4)

private def vQ : ℕ → ℚ
  | 0 => 1
  | k + 1 => vQ k * (2 * k + 1) / (2 * k + 2)

private lemma cQ_nonneg (k : ℕ) : 0 ≤ cQ k := by
  induction k with
  | zero => norm_num [cQ]
  | succ k ih =>
    unfold cQ
    exact div_nonneg (mul_nonneg ih (by positivity)) (by positivity)

private lemma wQ_nonneg (k : ℕ) : 0 ≤ wQ k := by
  induction k with
  | zero => norm_num [wQ]
  | succ k ih =>
    unfold wQ
    exact div_nonneg (mul_nonneg ih (by positivity)) (by positivity)

private lemma vQ_nonneg (k : ℕ) : 0 ≤ vQ k := by
  induction k with
  | zero => norm_num [vQ]
  | succ k ih =>
    unfold vQ
    exact div_nonneg (mul_nonneg ih (by positivity)) (by positivity)

private lemma cQ_eq_catalan (k : ℕ) : cQ k = (catalan k : ℚ) / (2 * 4 ^ k) := by
  induction k with
  | zero => simp [cQ]
  | succ k ih =>
    rw [cQ, ih]
    have hcb : ((k + 1 : ℕ) : ℚ) * ((k + 1).centralBinom : ℚ) =
        2 * (2 * (k : ℚ) + 1) * (k.centralBinom : ℚ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    have hc1 : ((k + 1 : ℕ) : ℚ) * (catalan k : ℚ) = (k.centralBinom : ℚ) := by
      exact_mod_cast succ_mul_catalan_eq_centralBinom k
    have hc2 : ((k + 2 : ℕ) : ℚ) * (catalan (k + 1) : ℚ) = ((k + 1).centralBinom : ℚ) := by
      exact_mod_cast succ_mul_catalan_eq_centralBinom (k + 1)
    have hrec : ((k : ℚ) + 2) * (catalan (k + 1) : ℚ) = (4 * (k : ℚ) + 2) * (catalan k : ℚ) := by
      have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
      apply mul_left_cancel₀ hk1
      push_cast at hcb hc1 hc2
      linear_combination (k + 1 : ℚ) * hc2 + hcb - 2 * (2 * k + 1) * hc1
    have hd1 : (2 * (k : ℚ) + 4) ≠ 0 := by positivity
    have hd2 : (4 : ℚ) ^ k ≠ 0 := by positivity
    rw [pow_succ]
    field_simp [hd1, hd2]
    linear_combination -2 * hrec

private lemma cQ_conv (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), cQ i * cQ (n - i) = 2 * cQ (n + 1) := by
  have h1 : ∀ i ∈ Finset.range (n + 1),
      cQ i * cQ (n - i) = ((catalan i * catalan (n - i) : ℕ) : ℚ) / (4 * 4 ^ n) := by
    intro i hi
    have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [cQ_eq_catalan, cQ_eq_catalan, Nat.cast_mul, div_mul_div_comm]
    congr 1
    calc (2 * (4 : ℚ) ^ i) * (2 * 4 ^ (n - i))
        = 4 * (4 ^ i * 4 ^ (n - i)) := by ring
      _ = 4 * 4 ^ (i + (n - i)) := by rw [← pow_add]
      _ = 4 * 4 ^ n := by rw [Nat.add_sub_of_le hle]
  have hcat : (∑ i ∈ Finset.range (n + 1), catalan i * catalan (n - i)) = catalan (n + 1) := by
    rw [catalan_succ, Finset.sum_range]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_div, ← Nat.cast_sum, hcat,
    cQ_eq_catalan, pow_succ]
  have hd : (4 : ℚ) ^ n ≠ 0 := by positivity
  field_simp [hd]

private lemma catalan_poly_le_one_sub_sqrt (N : ℕ) (hN : 1 ≤ N) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∑ k ∈ Finset.range N, (cQ k : ℝ) * x ^ (k + 1) ≤ 1 - Real.sqrt (1 - x) := by
  let P : ℝ → ℝ := fun y => ∑ k ∈ Finset.range N, (cQ k : ℝ) * y ^ (k + 1)
  have hsq_ge : ∀ y : ℝ, 0 ≤ y → 1 - y ≤ (1 - P y) ^ 2 := by
    intro y hy
    have hsq : (P y) ^ 2 =
        ∑ p ∈ Finset.range N ×ˢ Finset.range N,
          ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2) := by
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
      apply Finset.sum_congr rfl
      intro p _
      rw [pow_add, pow_add]
      ring
    let lo := (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 + 1 < N)
    let hi := (Finset.range N ×ˢ Finset.range N).filter (fun p => ¬ (p.1 + p.2 + 1 < N))
    have hsplit : (P y) ^ 2 =
        (∑ p ∈ lo, ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) +
        (∑ p ∈ hi, ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) := by
      rw [hsq, Finset.sum_filter_add_sum_filter_not]
    have hhi_nn : 0 ≤ ∑ p ∈ hi, ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2) := by
      apply Finset.sum_nonneg
      intro p _
      have h1 : (0 : ℝ) ≤ (cQ p.1 : ℝ) := by exact_mod_cast cQ_nonneg p.1
      have h2 : (0 : ℝ) ≤ (cQ p.2 : ℝ) := by exact_mod_cast cQ_nonneg p.2
      positivity
    have hlo_eq : (∑ p ∈ lo, ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) =
        2 * P y - y := by
      have hfiber : (∑ p ∈ lo, ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) =
          ∑ n ∈ Finset.range (N - 1),
            ∑ p ∈ lo.filter (fun p => p.1 + p.2 = n),
              ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2)]
        intro p hp
        simp only [lo, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
        omega
      rw [hfiber]
      have hterm : ∀ n ∈ Finset.range (N - 1),
          (∑ p ∈ lo.filter (fun p => p.1 + p.2 = n),
            ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) =
          2 * (cQ (n + 1) : ℝ) * y ^ (n + 2) := by
        intro n hn
        have hnlt : n < N - 1 := Finset.mem_range.mp hn
        have hbij : (∑ p ∈ lo.filter (fun p => p.1 + p.2 = n),
            ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) =
            ∑ i ∈ Finset.range (n + 1), ((cQ i * cQ (n - i) : ℚ) : ℝ) * y ^ (n + 2) := by
          symm
          refine Finset.sum_bij (fun i _ => (i, n - i)) ?_ ?_ ?_ ?_
          · intro i hi
            have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            simp only [lo, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
          · intro i₁ _ i₂ _ h
            exact congrArg Prod.fst h
          · intro p hp
            simp only [lo, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
            refine ⟨p.1, Finset.mem_range.mpr (by omega), ?_⟩
            ext
            · rfl
            · dsimp only; omega
          · intro i hi
            have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [Nat.add_sub_of_le hi', Rat.cast_mul]
        rw [hbij, ← Finset.sum_mul, ← Rat.cast_sum, cQ_conv n]
        push_cast; ring
      rw [Finset.sum_congr rfl hterm]
      have hP_split : P y = (cQ 0 : ℝ) * y ^ 1 +
          ∑ n ∈ Finset.range (N - 1), (cQ (n + 1) : ℝ) * y ^ (n + 2) := by
        dsimp [P]
        conv_lhs => rw [show N = (N - 1) + 1 by omega]
        rw [Finset.sum_range_succ']
        rw [add_comm]
      have hc0 : (cQ 0 : ℝ) = 1 / 2 := by norm_num [cQ]
      rw [hP_split, hc0, mul_add, Finset.mul_sum]
      simp_rw [← mul_assoc]
      ring
    nlinarith [hsplit, hhi_nn, hlo_eq]
  have hP_le1 : ∀ y : ℝ, 0 ≤ y → y < 1 → P y ≤ 1 := by
    intro y hy0 hy1
    by_contra! hgt
    have hcont : ContinuousOn (fun s => 1 - P s) (Set.Icc 0 y) := by
      dsimp [P]
      fun_prop
    have hmem : (0 : ℝ) ∈ Set.Icc (1 - P y) (1 - P 0) := by
      have hP0 : P 0 = 0 := by
        dsimp [P]
        apply Finset.sum_eq_zero
        intro k _
        simp [zero_pow (Nat.succ_ne_zero k)]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hy0 hcont hmem
    dsimp only at hz0
    have hbad := hsq_ge z hz.1
    rw [hz0] at hbad
    linarith [hz.2]
  have hPx_le1 : P x ≤ 1 := by
    rcases eq_or_lt_of_le hx1 with rfl | hlt
    · have hcont : Continuous P := by dsimp [P]; fun_prop
      have htend : Filter.Tendsto (fun n : ℕ => P (1 - 1 / ((n : ℝ) + 2)))
          Filter.atTop (𝓝 (P 1)) := by
        have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2))
            Filter.atTop (𝓝 1) := by
          have ha : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
          simpa using tendsto_const_nhds.sub ha
        exact hcont.continuousAt.tendsto.comp h1
      exact le_of_tendsto htend (Filter.Eventually.of_forall fun n => by
        apply hP_le1
        · have : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by
            rw [div_le_one this]; linarith
          linarith
        · have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          linarith)
    · exact hP_le1 x hx0 hlt
  have hrt : Real.sqrt (1 - x) ≤ 1 - P x := by
    rw [Real.sqrt_le_left (by linarith)]
    exact hsq_ge x hx0
  linarith

private lemma integral_sin_even (k : ℕ) :
    ∫ v in (0 : ℝ)..(2 * Real.pi), Real.sin v ^ (2 * (k + 1)) = 2 * Real.pi * (wQ k : ℝ) := by
  induction k with
  | zero =>
    have h := integral_sin_pow (a := (0 : ℝ)) (b := 2 * Real.pi) 0
    simp only [Nat.cast_zero, zero_add, pow_zero, intervalIntegral.integral_const, smul_eq_mul,
      mul_one, Real.sin_zero, Real.sin_two_pi, pow_one, zero_mul, sub_self, zero_div] at h
    norm_num [wQ]
    linarith
  | succ k ih =>
    have h := integral_sin_pow (a := (0 : ℝ)) (b := 2 * Real.pi) (2 * (k + 1))
    rw [show 2 * (k + 1) + 2 = 2 * (k + 1 + 1) by omega] at h
    rw [h, ih]
    simp only [Real.sin_zero, Real.sin_two_pi, zero_pow (Nat.succ_ne_zero _), zero_mul, sub_self,
      zero_div, zero_add, wQ, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat,
      Rat.cast_natCast]
    push_cast
    ring

private lemma integral_cos_even (k : ℕ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * k) = (Real.pi / 2) * (vQ k : ℝ) := by
  induction k with
  | zero =>
    simp [vQ]
  | succ k ih =>
    have h := integral_cos_pow (a := (0 : ℝ)) (b := Real.pi / 2) (2 * k)
    rw [show 2 * k + 2 = 2 * (k + 1) by omega] at h
    rw [h, ih]
    simp only [Real.cos_pi_div_two, Real.sin_zero, zero_pow (Nat.succ_ne_zero _), zero_mul,
      mul_zero, sub_self, zero_div, zero_add, vQ, Rat.cast_div, Rat.cast_mul, Rat.cast_add,
      Rat.cast_ofNat, Rat.cast_natCast]
    push_cast
    ring

private lemma lintegral_inv_cosh_odd_ge (k : ℕ) :
    ENNReal.ofReal ((Real.pi / 2) * (vQ k : ℝ)) ≤
      ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (((Real.cosh u) ^ (2 * k + 1))⁻¹) := by
  let f : ℝ → ℝ := fun θ => Real.arsinh (Real.tan θ)
  have hsub : f '' Set.Ioo (0 : ℝ) (Real.pi / 2) ⊆ Set.Ioi (0 : ℝ) := by
    rintro u ⟨θ, hθ, rfl⟩
    dsimp [f]
    have htan : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
    have hsh : Real.sinh 0 < Real.sinh (Real.arsinh (Real.tan θ)) := by
      rw [Real.sinh_zero, Real.sinh_arsinh]; exact htan
    exact Real.sinh_strictMono.lt_iff_lt.mp hsh
  have hinj : Set.InjOn f (Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
    intro a ha b hb hab
    have htan : Real.tan a = Real.tan b := by
      have := congrArg Real.sinh hab
      simpa [f, Real.sinh_arsinh] using this
    exact Real.strictMonoOn_tan.injOn
      ⟨by linarith [Real.pi_pos, ha.1], ha.2⟩
      ⟨by linarith [Real.pi_pos, hb.1], hb.2⟩ htan
  have hcos_pos : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), 0 < Real.cos θ := fun θ hθ =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hrt_cos : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      Real.sqrt (1 + Real.tan θ ^ 2) = (Real.cos θ)⁻¹ := by
    intro θ hθ
    have hc := hcos_pos θ hθ
    rw [Real.tan_eq_sin_div_cos]
    have h1 : 1 + (Real.sin θ / Real.cos θ) ^ 2 = ((Real.cos θ)⁻¹) ^ 2 := by
      field_simp [hc.ne']
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [h1, Real.sqrt_sq (by positivity)]
  have hderiv : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt f (Real.cos θ)⁻¹ (Set.Ioo (0 : ℝ) (Real.pi / 2)) θ := by
    intro θ hθ
    have hc := hcos_pos θ hθ
    have h1 : HasDerivAt Real.tan (Real.cos θ ^ 2)⁻¹ θ := by
      simpa [one_div] using Real.hasDerivAt_tan hc.ne'
    have h2 : HasDerivAt Real.arsinh (Real.sqrt (1 + Real.tan θ ^ 2))⁻¹ (Real.tan θ) :=
      Real.hasDerivAt_arsinh (Real.tan θ)
    have h3 := h2.comp θ h1
    rw [hrt_cos θ hθ, inv_inv] at h3
    have hsimp : Real.cos θ * (Real.cos θ ^ 2)⁻¹ = (Real.cos θ)⁻¹ := by
      field_simp [hc.ne']
    rw [hsimp] at h3
    exact h3.hasDerivWithinAt
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    measurableSet_Ioo hderiv hinj
    (fun u => ENNReal.ofReal (((Real.cosh u) ^ (2 * k + 1))⁻¹))
  have hpt : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      ENNReal.ofReal |(Real.cos θ)⁻¹| * ENNReal.ofReal (((Real.cosh (f θ)) ^ (2 * k + 1))⁻¹) =
        ENNReal.ofReal (Real.cos θ ^ (2 * k)) := by
    intro θ hθ
    have hc := hcos_pos θ hθ
    rw [abs_of_pos (inv_pos.mpr hc), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [f]
    rw [Real.cosh_arsinh, hrt_cos θ hθ, inv_pow, inv_inv, pow_succ]
    field_simp [hc.ne']
  have hint_oo : IntegrableOn (fun θ => Real.cos θ ^ (2 * k)) (Set.Ioo 0 (Real.pi / 2)) volume :=
    ((by fun_prop : Continuous _).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hnn_oo : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) (Real.pi / 2))]
      fun θ => Real.cos θ ^ (2 * k) :=
    Filter.Eventually.of_forall (fun θ => by
      dsimp only; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k)
  calc ENNReal.ofReal ((Real.pi / 2) * (vQ k : ℝ))
      = ENNReal.ofReal (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * k)) := by
        rw [integral_cos_even k]
    _ = ENNReal.ofReal (∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), Real.cos θ ^ (2 * k)) := by
        rw [intervalIntegral.integral_of_le (by positivity), MeasureTheory.integral_Ioc_eq_integral_Ioo]
    _ = ∫⁻ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), ENNReal.ofReal (Real.cos θ ^ (2 * k)) :=
        MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_oo hnn_oo
    _ = ∫⁻ θ in Set.Ioo (0 : ℝ) (Real.pi / 2),
          ENNReal.ofReal |(Real.cos θ)⁻¹| * ENNReal.ofReal (((Real.cosh (f θ)) ^ (2 * k + 1))⁻¹) :=
        MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo (fun θ hθ => (hpt θ hθ).symm)
    _ = ∫⁻ u in f '' Set.Ioo (0 : ℝ) (Real.pi / 2),
          ENNReal.ofReal (((Real.cosh u) ^ (2 * k + 1))⁻¹) := hcov.symm
    _ ≤ ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (((Real.cosh u) ^ (2 * k + 1))⁻¹) :=
        MeasureTheory.lintegral_mono_set hsub

def aNat : ℕ → ℕ
  | 0 => 250000000
  | k + 1 => (aNat k * (2 * k + 1) * (2 * k + 3) * (2 * k + 1)) /
      ((2 * k + 4) * (2 * k + 4) * (2 * k + 2))

def sumNat : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, a, acc =>
    let k := 38 - (n + 1)
    sumNat n ((a * (2 * k + 1) * (2 * k + 3) * (2 * k + 1)) /
      ((2 * k + 4) * (2 * k + 4) * (2 * k + 2))) (acc + a)

private lemma aNat_le_term (k : ℕ) :
    (aNat k : ℚ) / 1000000000 ≤ cQ k * wQ k * vQ k := by
  induction k with
  | zero => norm_num [aNat, cQ, wQ, vQ]
  | succ k ih =>
    have hdiv : ((aNat (k + 1) : ℕ) : ℚ) *
        (((2 * k + 4) * (2 * k + 4) * (2 * k + 2) : ℕ) : ℚ) ≤
        ((aNat k * (2 * k + 1) * (2 * k + 3) * (2 * k + 1) : ℕ) : ℚ) := by
      exact_mod_cast Nat.div_mul_le_self (aNat k * (2 * k + 1) * (2 * k + 3) * (2 * k + 1))
        ((2 * k + 4) * (2 * k + 4) * (2 * k + 2))
    have hden_pos : (0 : ℚ) < ((2 * k + 4) * (2 * k + 4) * (2 * k + 2) : ℕ) := by positivity
    have hstep : (aNat (k + 1) : ℚ) / 1000000000 ≤
        ((aNat k : ℚ) / 1000000000) *
          (((2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
            ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2))) := by
      push_cast at hdiv hden_pos
      have h1 : (aNat (k + 1) : ℚ) ≤
          ((aNat k : ℚ) * (2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
            ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2)) :=
        (le_div_iff₀ hden_pos).mpr hdiv
      have h2 := div_le_div_of_nonneg_right h1 (by norm_num : (0 : ℚ) ≤ 1000000000)
      linarith [show ((aNat k : ℚ) * (2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
            ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2)) / 1000000000 =
          ((aNat k : ℚ) / 1000000000) *
            (((2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
              ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2))) by ring]
    have hfac_nn : (0 : ℚ) ≤
        ((2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
          ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2)) := by positivity
    have hmul := mul_le_mul_of_nonneg_right ih hfac_nn
    have hrhs : cQ (k + 1) * wQ (k + 1) * vQ (k + 1) =
        (cQ k * wQ k * vQ k) *
          (((2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
            ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2))) := by
      rw [cQ, wQ, vQ]
      have hd1 : (2 * (k : ℚ) + 4) ≠ 0 := by positivity
      have hd2 : (2 * (k : ℚ) + 2) ≠ 0 := by positivity
      field_simp [hd1, hd2]
    linarith

private lemma sumNat_eq (n : ℕ) (hn : n ≤ 38) (acc : ℕ) :
    sumNat n (aNat (38 - n)) acc = acc + ∑ j ∈ Finset.range n, aNat (38 - n + j) := by
  induction n generalizing acc with
  | zero => simp [sumNat]
  | succ n ih =>
    have hn' : n ≤ 38 := by omega
    have hk : 38 - (n + 1) + 1 = 38 - n := by omega
    unfold sumNat
    dsimp only
    have ha : (aNat (38 - (n + 1)) * (2 * (38 - (n + 1)) + 1) * (2 * (38 - (n + 1)) + 3) *
        (2 * (38 - (n + 1)) + 1)) /
        ((2 * (38 - (n + 1)) + 4) * (2 * (38 - (n + 1)) + 4) * (2 * (38 - (n + 1)) + 2)) =
        aNat (38 - n) := by
      rw [← hk, aNat]
    rw [ha, ih hn', Finset.sum_range_succ']
    have hidx : ∀ j : ℕ, 38 - n + j = 38 - (n + 1) + (j + 1) := fun j => by omega
    simp_rw [hidx, Nat.add_zero]
    omega

private lemma nat_sum38_ge : 91300000000000 ≤ 314159 * sumNat 38 250000000 0 := by decide

private lemma rational_sum38_ge :
    (913 / 1000 : ℚ) ≤ (314159 / 100000 : ℚ) * ∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k := by
  have heq : ∑ k ∈ Finset.range 38, aNat k = sumNat 38 250000000 0 := by
    have h := sumNat_eq 38 le_rfl 0
    simpa [aNat] using h.symm
  have hle : ((∑ k ∈ Finset.range 38, aNat k : ℕ) : ℚ) / 1000000000 ≤
      ∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k := by
    rw [Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum (fun k _ => aNat_le_term k)
  have hnat : (91300000000000 : ℚ) ≤ 314159 * ((∑ k ∈ Finset.range 38, aNat k : ℕ) : ℚ) := by
    rw [heq]
    exact_mod_cast nat_sum38_ge
  linarith

private lemma elliptic_one_ge : ENNReal.ofReal (913 / 1000 : ℝ) ≤
    (ENNReal.ofReal Real.pi)⁻¹ *
      ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (gEll 1 u v) := by
  have hg1 : ∀ u v : ℝ, 0 < u →
      ∑ k ∈ Finset.range 38,
        (cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) * ((Real.cosh u) ^ (2 * k + 1))⁻¹ ≤
        gEll 1 u v := by
    intro u v hu
    have hcosh_pos : 0 < Real.cosh u := Real.cosh_pos u
    have hcosh_ge1 : 1 ≤ Real.cosh u := Real.one_le_cosh u
    have hR_sq : ‖Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1 +
        Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2 =
        Real.cosh u ^ 2 - Real.sin v ^ 2 := by
      have hd := elliptic_sq_diff 1 u v
      norm_num at hd
      linarith
    have hR : ‖Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1 +
        Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖ =
        Real.sqrt (Real.cosh u ^ 2 - Real.sin v ^ 2) := by
      rw [← hR_sq, Real.sqrt_sq (norm_nonneg _)]
    have hg_eq : gEll 1 u v = Real.cosh u * (1 - Real.sqrt (1 - Real.sin v ^ 2 / Real.cosh u ^ 2)) := by
      unfold gEll
      norm_num
      rw [hR]
      have hfactor : Real.cosh u ^ 2 - Real.sin v ^ 2 =
          Real.cosh u ^ 2 * (1 - Real.sin v ^ 2 / Real.cosh u ^ 2) := by
        field_simp [hcosh_pos.ne']
      rw [hfactor, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcosh_pos.le]
      ring
    rw [hg_eq]
    have hx0 : 0 ≤ Real.sin v ^ 2 / Real.cosh u ^ 2 := by positivity
    have hx1 : Real.sin v ^ 2 / Real.cosh u ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hs : Real.sin v ^ 2 ≤ 1 := Real.sin_sq_le_one v
      nlinarith [hcosh_ge1, hs]
    have hpoly := catalan_poly_le_one_sub_sqrt 38 (by omega)
      (Real.sin v ^ 2 / Real.cosh u ^ 2) hx0 hx1
    have hmul := mul_le_mul_of_nonneg_left hpoly hcosh_pos.le
    rw [Finset.mul_sum] at hmul
    refine le_trans ?_ hmul
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro k _
    rw [div_pow, ← pow_mul, ← pow_mul]
    have hpow : Real.cosh u * (Real.cosh u ^ (2 * (k + 1)))⁻¹ =
        (Real.cosh u ^ (2 * k + 1))⁻¹ := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ, mul_inv]
      field_simp [hcosh_pos.ne']
    have hring : (cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) * (Real.cosh u ^ (2 * k + 1))⁻¹ =
        Real.cosh u * ((cQ k : ℝ) * (Real.sin v ^ (2 * (k + 1)) / Real.cosh u ^ (2 * (k + 1)))) := by
      rw [div_eq_mul_inv]
      linear_combination (cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) * hpow.symm
    exact hring
  have hterm_int : ∀ k : ℕ,
      ENNReal.ofReal (Real.pi ^ 2 * (cQ k * wQ k * vQ k : ℚ)) ≤
        ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal ((cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) * ((Real.cosh u) ^ (2 * k + 1))⁻¹) := by
    intro k
    have hc_nn : (0 : ℝ) ≤ (cQ k : ℝ) := by exact_mod_cast cQ_nonneg k
    have hpt : ∀ u v : ℝ,
        ENNReal.ofReal ((cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) * ((Real.cosh u) ^ (2 * k + 1))⁻¹) =
        ENNReal.ofReal (cQ k : ℝ) * ENNReal.ofReal (((Real.cosh u) ^ (2 * k + 1))⁻¹) *
          ENNReal.ofReal (Real.sin v ^ (2 * (k + 1))) := by
      intro u v
      have hs_nn : 0 ≤ Real.sin v ^ (2 * (k + 1)) := by
        rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
      have hc_pos : 0 ≤ ((Real.cosh u) ^ (2 * k + 1))⁻¹ := by positivity
      rw [← ENNReal.ofReal_mul hc_nn, ← ENNReal.ofReal_mul (mul_nonneg hc_nn hc_pos)]
      congr 1; ring
    simp_rw [hpt]
    have hsin_eq : ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (Real.sin v ^ (2 * (k + 1))) =
        ENNReal.ofReal (2 * Real.pi * (wQ k : ℝ)) := by
      have hint : IntegrableOn (fun v => Real.sin v ^ (2 * (k + 1)))
          (Set.Ioo 0 (2 * Real.pi)) volume :=
        ((by fun_prop : Continuous _).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))]
          fun v => Real.sin v ^ (2 * (k + 1)) :=
        Filter.Eventually.of_forall fun v => by dsimp only; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by positivity), integral_sin_even k]
    have hpull : ∀ u : ℝ,
        ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal (cQ k : ℝ) * ENNReal.ofReal (((Real.cosh u) ^ (2 * k + 1))⁻¹) *
            ENNReal.ofReal (Real.sin v ^ (2 * (k + 1))) =
        (ENNReal.ofReal (cQ k : ℝ) * ENNReal.ofReal (2 * Real.pi * (wQ k : ℝ))) *
          ENNReal.ofReal (((Real.cosh u) ^ (2 * k + 1))⁻¹) := by
      intro u
      rw [MeasureTheory.lintegral_const_mul _ (by fun_prop), hsin_eq]
      ring
    simp_rw [hpull]
    rw [MeasureTheory.lintegral_const_mul _ (by fun_prop)]
    have hw_nn : (0 : ℝ) ≤ (wQ k : ℝ) := by exact_mod_cast wQ_nonneg k
    have hv_nn : (0 : ℝ) ≤ (vQ k : ℝ) := by exact_mod_cast vQ_nonneg k
    have hprod_eq : ENNReal.ofReal (Real.pi ^ 2 * (cQ k * wQ k * vQ k : ℚ)) =
        (ENNReal.ofReal (cQ k : ℝ) * ENNReal.ofReal (2 * Real.pi * (wQ k : ℝ))) *
          ENNReal.ofReal ((Real.pi / 2) * (vQ k : ℝ)) := by
      rw [← ENNReal.ofReal_mul hc_nn,
        ← ENNReal.ofReal_mul (mul_nonneg hc_nn (by positivity))]
      congr 1
      push_cast
      ring
    rw [hprod_eq]
    gcongr
    exact lintegral_inv_cosh_odd_ge k
  have hsum_le : ENNReal.ofReal (Real.pi ^ 2 * (∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ)) ≤
      ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (gEll 1 u v) := by
    have hcast : ENNReal.ofReal (Real.pi ^ 2 * (∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ)) =
        ∑ k ∈ Finset.range 38, ENNReal.ofReal (Real.pi ^ 2 * (cQ k * wQ k * vQ k : ℚ)) := by
      rw [Rat.cast_sum, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
      intro k _
      have hqnn : 0 ≤ cQ k * wQ k * vQ k :=
        mul_nonneg (mul_nonneg (cQ_nonneg k) (wQ_nonneg k)) (vQ_nonneg k)
      have hR : (0 : ℝ) ≤ (cQ k * wQ k * vQ k : ℚ) := by exact_mod_cast hqnn
      positivity
    rw [hcast]
    calc ∑ k ∈ Finset.range 38, ENNReal.ofReal (Real.pi ^ 2 * (cQ k * wQ k * vQ k : ℚ))
        ≤ ∑ k ∈ Finset.range 38,
            ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
              ENNReal.ofReal ((cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) *
                ((Real.cosh u) ^ (2 * k + 1))⁻¹) :=
          Finset.sum_le_sum (fun k _ => hterm_int k)
      _ = ∫⁻ u in Set.Ioi (0 : ℝ), ∑ k ∈ Finset.range 38,
            ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
              ENNReal.ofReal ((cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) *
                ((Real.cosh u) ^ (2 * k + 1))⁻¹) := by
          rw [MeasureTheory.lintegral_finsetSum]
          intro k _
          have hm : Measurable (fun p : ℝ × ℝ =>
              ENNReal.ofReal ((cQ k : ℝ) * Real.sin p.2 ^ (2 * (k + 1)) *
                ((Real.cosh p.1) ^ (2 * k + 1))⁻¹)) := by fun_prop
          exact hm.lintegral_prod_right'
      _ = ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ∑ k ∈ Finset.range 38,
              ENNReal.ofReal ((cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) *
                ((Real.cosh u) ^ (2 * k + 1))⁻¹) := by
          refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
          rw [MeasureTheory.lintegral_finsetSum]
          intro k _; fun_prop
      _ = ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal (∑ k ∈ Finset.range 38,
              (cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) * ((Real.cosh u) ^ (2 * k + 1))⁻¹) := by
          refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
          refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo (fun v _ => ?_)
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro k _
          have h1 : (0 : ℝ) ≤ (cQ k : ℝ) := by exact_mod_cast cQ_nonneg k
          have h2 : 0 ≤ Real.sin v ^ (2 * (k + 1)) := by
            rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
          have h3 : 0 ≤ ((Real.cosh u) ^ (2 * k + 1))⁻¹ := by positivity
          positivity
      _ ≤ ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal (gEll 1 u v) := by
          refine MeasureTheory.setLIntegral_mono' measurableSet_Ioi (fun u hu => ?_)
          exact MeasureTheory.setLIntegral_mono' measurableSet_Ioo
            (fun v _ => ENNReal.ofReal_le_ofReal (hg1 u v hu))
  have hpi_bound : (913 / 1000 : ℝ) ≤ Real.pi * (∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ) := by
    have hq : (913 / 1000 : ℝ) ≤ (314159 / 100000 : ℝ) *
        ((∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ) : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr rational_sum38_ge
      simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using h
    have hpi : (314159 / 100000 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d6]
    have hsum_nn : (0 : ℝ) ≤ ((∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ) : ℝ) := by
      have : 0 ≤ (314159 / 100000 : ℝ) * ((∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ) : ℝ) := by
        linarith
      nlinarith
    exact hq.trans (mul_le_mul_of_nonneg_right hpi hsum_nn)
  have hdiv_pi : ENNReal.ofReal (Real.pi * (∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ)) =
      (ENNReal.ofReal Real.pi)⁻¹ *
        ENNReal.ofReal (Real.pi ^ 2 * (∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ)) := by
    rw [← ENNReal.ofReal_inv_of_pos Real.pi_pos, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [Real.pi_pos.ne']
  calc ENNReal.ofReal (913 / 1000 : ℝ)
      ≤ ENNReal.ofReal (Real.pi * (∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ)) :=
        ENNReal.ofReal_le_ofReal hpi_bound
    _ = (ENNReal.ofReal Real.pi)⁻¹ *
          ENNReal.ofReal (Real.pi ^ 2 * (∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ)) :=
        hdiv_pi
    _ ≤ (ENNReal.ofReal Real.pi)⁻¹ *
          ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal (gEll 1 u v) := by gcongr

end PartTwoLowerBound

end Erdos114H2Proof


namespace Erdos114H3A

open MeasureTheory Set
open scoped ENNReal

lemma poisson_integral {r : ℝ} (hr : |r| < 1) :
    ∫ v in (0 : ℝ)..Real.pi, (1 - r ^ 2) / (1 + 2 * r * Real.cos v + r ^ 2) = Real.pi := by
  have hden1 : ∀ v : ℝ, 0 < 1 + r * Real.cos v := by
    intro v
    have h1 : |r * Real.cos v| ≤ |r| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg r) (Real.abs_cos_le_one v)
    have h2 : -|r| ≤ r * Real.cos v := (abs_le.mp h1).1
    linarith
  have hden2 : ∀ v : ℝ, 0 < 1 + 2 * r * Real.cos v + r ^ 2 := by
    intro v
    have h1 : 1 + 2 * r * Real.cos v + r ^ 2 = (1 + r * Real.cos v) ^ 2 + (r * Real.sin v) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq v]
    rw [h1]
    have hp := hden1 v
    positivity
  let F : ℝ → ℝ := fun v => v - 2 * Real.arctan (r * Real.sin v / (1 + r * Real.cos v))
  have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt F ((1 - r ^ 2) / (1 + 2 * r * Real.cos v + r ^ 2)) v := by
    intro v _
    have hd1 : 1 + r * Real.cos v ≠ 0 := (hden1 v).ne'
    have hd2 : 1 + 2 * r * Real.cos v + r ^ 2 ≠ 0 := (hden2 v).ne'
    have hnum : HasDerivAt (fun x => r * Real.sin x) (r * Real.cos v) v :=
      (Real.hasDerivAt_sin v).const_mul r
    have hden : HasDerivAt (fun x => 1 + r * Real.cos x) (-(r * Real.sin v)) v := by
      simpa [mul_neg] using ((Real.hasDerivAt_cos v).const_mul r).const_add 1
    have hq := hnum.div hden hd1
    have hq_val : (r * Real.cos v * (1 + r * Real.cos v) - r * Real.sin v * -(r * Real.sin v)) /
        (1 + r * Real.cos v) ^ 2 = (r * Real.cos v + r ^ 2) / (1 + r * Real.cos v) ^ 2 := by
      congr 1
      nlinarith [Real.sin_sq_add_cos_sq v]
    rw [hq_val] at hq
    have hatan := (Real.hasDerivAt_arctan (r * Real.sin v / (1 + r * Real.cos v))).comp v hq
    have hF := (hasDerivAt_id v).sub (hatan.const_mul 2)
    have hsimp : 1 - 2 * (1 / (1 + (r * Real.sin v / (1 + r * Real.cos v)) ^ 2) *
        ((r * Real.cos v + r ^ 2) / (1 + r * Real.cos v) ^ 2)) =
        (1 - r ^ 2) / (1 + 2 * r * Real.cos v + r ^ 2) := by
      have hsq : 1 + (r * Real.sin v / (1 + r * Real.cos v)) ^ 2 =
          (1 + 2 * r * Real.cos v + r ^ 2) / (1 + r * Real.cos v) ^ 2 := by
        field_simp [hd1]
        nlinarith [Real.sin_sq_add_cos_sq v]
      rw [hsq]
      field_simp [hd1, hd2]
      ring
    exact hF.congr_deriv hsimp
  have hint : IntervalIntegrable (fun v => (1 - r ^ 2) / (1 + 2 * r * Real.cos v + r ^ 2))
      volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    exact continuous_const.div (by fun_prop) (fun v => (hden2 v).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F]

lemma sin_sq_div_poisson {r : ℝ} (hr : |r| < 1) :
    ∫ v in (0 : ℝ)..Real.pi, Real.sin v ^ 2 / (1 + 2 * r * Real.cos v + r ^ 2) = Real.pi / 2 := by
  by_cases hr0 : r = 0
  · subst hr0
    simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, div_one]
    have h := integral_sin_pow (a := (0 : ℝ)) (b := Real.pi) 0
    simp only [Nat.cast_zero, zero_add, pow_zero, intervalIntegral.integral_const, smul_eq_mul,
      mul_one, Real.sin_zero, Real.sin_pi, pow_one, zero_mul, sub_self, zero_div] at h
    linarith
  · have hden2 : ∀ v : ℝ, 0 < 1 + 2 * r * Real.cos v + r ^ 2 := by
      intro v
      have h1 : |r * Real.cos v| ≤ |r| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg r) (Real.abs_cos_le_one v)
      have h2 : -|r| ≤ r * Real.cos v := (abs_le.mp h1).1
      have hpos : 0 < 1 + r * Real.cos v := by linarith
      have hsq : 1 + 2 * r * Real.cos v + r ^ 2 = (1 + r * Real.cos v) ^ 2 + (r * Real.sin v) ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq v]
      rw [hsq]; positivity
    have hrew : ∀ v : ℝ,
        Real.sin v ^ 2 / (1 + 2 * r * Real.cos v + r ^ 2) =
        (1 / (4 * r ^ 2)) *
          ((1 + r ^ 2 - 2 * r * Real.cos v) -
            (1 - r ^ 2) * ((1 - r ^ 2) / (1 + 2 * r * Real.cos v + r ^ 2))) := by
      intro v
      have hd := (hden2 v).ne'
      have h4r : 4 * r ^ 2 ≠ 0 := by positivity
      field_simp [hd, h4r]
      nlinarith [Real.sin_sq_add_cos_sq v]
    simp_rw [hrew]
    rw [intervalIntegral.integral_const_mul]
    have hi1 : IntervalIntegrable (fun v => 1 + r ^ 2 - 2 * r * Real.cos v) volume 0 Real.pi :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun v => (1 - r ^ 2) * ((1 - r ^ 2) / (1 + 2 * r * Real.cos v + r ^ 2))) volume 0 Real.pi := by
      apply Continuous.intervalIntegrable
      exact continuous_const.mul (continuous_const.div (by fun_prop) (fun v => (hden2 v).ne'))
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul, poisson_integral hr]
    have hcos : ∫ v in (0 : ℝ)..Real.pi, (1 + r ^ 2 - 2 * r * Real.cos v) =
        (1 + r ^ 2) * Real.pi := by
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        integral_cos]
      simp [sub_zero, mul_comm]
    rw [hcos]
    field_simp [hr0]
    ring
lemma det_complex_smul (c : ℂ) :
    ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ).det = ‖c‖ ^ 2 := by
  change LinearMap.det (((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ) :
    ℂ →ₗ[ℝ] ℂ) = ‖c‖ ^ 2
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  have h0 : (((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
      (Complex.basisOneI 0) = c := by
    simp [Complex.coe_basisOneI]
  have h1 : (((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
      (Complex.basisOneI 1) = c * Complex.I := by
    simp [Complex.coe_basisOneI]
  simp only [LinearMap.toMatrix_apply, h0, h1, Complex.coe_basisOneI_repr,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring
lemma hasFDerivAt_of_hasDerivAt_complex {f : ℂ → ℂ} {c z : ℂ}
    (hf : HasDerivAt f c z) :
    HasFDerivAt f ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) z := by
  have h1 : HasFDerivAt f (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c) z := hf.hasFDerivAt
  have heq : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c) =
      c • ContinuousLinearMap.id ℂ ℂ := by
    ext
    simp [mul_comm]
  rw [heq] at h1
  exact h1.restrictScalars ℝ


private lemma integral_sin_sq_div_add_cos_pi {A B : ℝ} (hAB : |B| < A) :
    ∫ v in (0 : ℝ)..Real.pi, Real.sin v ^ 2 / (A + B * Real.cos v) =
      Real.pi / (A + Real.sqrt (A ^ 2 - B ^ 2)) := by
  have hA0 : 0 < A := lt_of_le_of_lt (abs_nonneg B) hAB
  have hA2B2 : 0 < A ^ 2 - B ^ 2 := by
    have : B ^ 2 < A ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hA0])
    linarith
  let D : ℝ := A + Real.sqrt (A ^ 2 - B ^ 2)
  have hD0 : 0 < D := by dsimp [D]; positivity
  let r : ℝ := B / D
  have hr_abs : |r| < 1 := by
    dsimp [r, D]
    rw [abs_div, abs_of_pos hD0, div_lt_one hD0]
    linarith [Real.sqrt_pos.mpr hA2B2]
  have hrel : ∀ v : ℝ,
      A + B * Real.cos v = (D / 2) * (1 + 2 * r * Real.cos v + r ^ 2) := by
    intro v
    have hsq : Real.sqrt (A ^ 2 - B ^ 2) ^ 2 = A ^ 2 - B ^ 2 := Real.sq_sqrt hA2B2.le
    dsimp [r]
    have hDne : D ≠ 0 := hD0.ne'
    field_simp [hDne]
    dsimp [D]
    nlinarith [hsq]
  have hrew : ∀ v : ℝ, Real.sin v ^ 2 / (A + B * Real.cos v) =
      (2 / D) * (Real.sin v ^ 2 / (1 + 2 * r * Real.cos v + r ^ 2)) := by
    intro v
    rw [hrel v]
    have hDne : D ≠ 0 := hD0.ne'
    field_simp [hDne]
  simp_rw [hrew]
  rw [intervalIntegral.integral_const_mul, sin_sq_div_poisson hr_abs]
  dsimp [D]
  field_simp [hD0.ne']

lemma image_cos_Ioo : Real.cos '' Ioo 0 Real.pi = Ioo (-1) 1 := by
  ext y
  constructor
  · rintro ⟨θ, ⟨h0, hπ⟩, rfl⟩
    constructor
    · have := Real.cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl hπ
      rwa [Real.cos_pi] at this
    · have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hπ.le h0
      rwa [Real.cos_zero] at this
  · rintro ⟨h1, h2⟩
    exact ⟨Real.arccos y, ⟨Real.arccos_pos.mpr h2, Real.arccos_lt_pi.mpr h1⟩,
      Real.cos_arccos h1.le h2.le⟩

lemma lintegral_cos_subst (g : ℝ → ℝ≥0∞) :
    ∫⁻ y in Ioo (-1) 1, g y =
      ∫⁻ θ in Ioo 0 Real.pi, ENNReal.ofReal (Real.sin θ) * g (Real.cos θ) := by
  rw [← image_cos_Ioo]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (f' := fun θ => -Real.sin θ)
    (fun θ _ => (Real.hasDerivAt_cos θ).hasDerivWithinAt)
    (Real.injOn_cos.mono Ioo_subset_Icc_self)]
  refine setLIntegral_congr_fun measurableSet_Ioo (fun θ hθ => ?_)
  rw [abs_neg, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)]

lemma lintegral_scale_subst {lam : ℝ} (hl : 0 < lam) (A B : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ y in Ioo (lam * A) (lam * B), g y =
      ENNReal.ofReal lam * ∫⁻ Y in Ioo A B, g (lam * Y) := by
  rw [← Set.image_mul_left_Ioo hl]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (f' := fun _ => lam)
    (fun Y _ => by simpa using ((hasDerivAt_id Y).const_mul lam).hasDerivWithinAt)
    ((mul_right_injective₀ hl.ne').injOn)]
  rw [abs_of_pos hl, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

lemma lintegral_reflect_subst (c A B : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ y in Ioo (c - B) (c - A), g y = ∫⁻ Y in Ioo A B, g (c - Y) := by
  rw [← Set.image_const_sub_Ioo]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (f' := fun _ => -1)
    (fun Y _ => by simpa using ((hasDerivAt_id Y).const_sub c).hasDerivWithinAt)
    ((sub_right_injective).injOn)]
  simp

noncomputable def Lam (d q : ℝ) : ℝ := 1 / (d + Real.sqrt (d ^ 2 - q))

lemma semicircle_stieltjes {d h : ℝ} (hdh : |h| < d) :
    ∫⁻ y in Ioo (-1) 1, ENNReal.ofReal (Real.sqrt (1 - y ^ 2) / (d - h * y)) =
      ENNReal.ofReal (Real.pi * Lam d (h ^ 2)) := by
  have hd0 : 0 < d := lt_of_le_of_lt (abs_nonneg h) hdh
  have hden : ∀ v : ℝ, 0 < d + (-h) * Real.cos v := by
    intro v
    have h1 : |(-h) * Real.cos v| ≤ |h| := by
      rw [abs_mul, abs_neg]
      exact mul_le_of_le_one_right (abs_nonneg h) (Real.abs_cos_le_one v)
    have h2 : -|h| ≤ (-h) * Real.cos v := (abs_le.mp h1).1
    linarith
  rw [lintegral_cos_subst]
  have hpt : ∀ θ ∈ Ioo 0 Real.pi,
      ENNReal.ofReal (Real.sin θ) *
          ENNReal.ofReal (Real.sqrt (1 - Real.cos θ ^ 2) / (d - h * Real.cos θ)) =
        ENNReal.ofReal (Real.sin θ ^ 2 / (d + (-h) * Real.cos θ)) := by
    intro θ hθ
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    rw [← ENNReal.ofReal_mul hs.le]
    congr 1
    have hsq : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
      rw [← Real.sin_sq, Real.sqrt_sq hs.le]
    rw [hsq]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hpt]
  have hcont : Continuous (fun v => Real.sin v ^ 2 / (d + (-h) * Real.cos v)) :=
    (by fun_prop : Continuous _).div (by fun_prop) (fun v => (hden v).ne')
  have hint : IntegrableOn (fun v => Real.sin v ^ 2 / (d + (-h) * Real.cos v))
      (Ioo 0 Real.pi) volume :=
    (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)]
      fun v => Real.sin v ^ 2 / (d + (-h) * Real.cos v) :=
    Filter.Eventually.of_forall fun v => div_nonneg (sq_nonneg _) (hden v).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_sin_sq_div_add_cos_pi (by rwa [abs_neg])]
  unfold Lam
  congr 1
  rw [neg_sq]
  ring


lemma cs_bound {a b x : ℝ} (hab : a ^ 2 + b ^ 2 ≤ 1) (hx : x ^ 2 ≤ 1) :
    |a| * |x| + |b| * Real.sqrt (1 - x ^ 2) ≤ 1 := by
  have hs : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ Real.sqrt (1 - x ^ 2) := Real.sqrt_nonneg _
  have ha2 : |a| ^ 2 = a ^ 2 := sq_abs a
  have hb2 : |b| ^ 2 = b ^ 2 := sq_abs b
  have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
  have h1 : (|a| * |x| + |b| * Real.sqrt (1 - x ^ 2)) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (|a| * Real.sqrt (1 - x ^ 2) - |b| * |x|)]
  have h0 : 0 ≤ |a| * |x| + |b| * Real.sqrt (1 - x ^ 2) := by positivity
  nlinarith

noncomputable def LHSv (C a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ v in Ioo 0 (2 * Real.pi),
    ENNReal.ofReal (Real.sin v ^ 2 * Lam (C + a * Real.cos v) (b ^ 2 * Real.sin v ^ 2))

noncomputable def LHSx (C a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ioo (-1) 1,
    ENNReal.ofReal (Real.sqrt (1 - x ^ 2) * Lam (C + a * x) (b ^ 2 * (1 - x ^ 2)))

lemma LHSv_eq (C a b : ℝ) : LHSv C a b = 2 * LHSx C a b := by
  unfold LHSv LHSx
  set g : ℝ → ℝ≥0∞ := fun v =>
    ENNReal.ofReal (Real.sin v ^ 2 * Lam (C + a * Real.cos v) (b ^ 2 * Real.sin v ^ 2)) with hg
  have hpi := Real.pi_pos
  have hsplit : ∫⁻ v in Ioo 0 (2 * Real.pi), g v =
      (∫⁻ v in Ioo 0 Real.pi, g v) + ∫⁻ v in Ioo Real.pi (2 * Real.pi), g v := by
    calc ∫⁻ v in Ioo 0 (2 * Real.pi), g v
        = ∫⁻ v in Ioo 0 Real.pi ∪ Ico Real.pi (2 * Real.pi), g v := by
          rw [Set.Ioo_union_Ico_eq_Ioo hpi (by linarith : Real.pi ≤ 2 * Real.pi)]
      _ = (∫⁻ v in Ioo 0 Real.pi, g v) + ∫⁻ v in Ico Real.pi (2 * Real.pi), g v :=
          lintegral_union measurableSet_Ico
            (Set.disjoint_left.mpr (fun x h1 h2 => lt_irrefl _ (h1.2.trans_le h2.1)))
      _ = (∫⁻ v in Ioo 0 Real.pi, g v) + ∫⁻ v in Ioo Real.pi (2 * Real.pi), g v := by
          congr 1
          exact (setLIntegral_congr Ioo_ae_eq_Ico).symm
  have hrefl : ∫⁻ v in Ioo Real.pi (2 * Real.pi), g v = ∫⁻ v in Ioo 0 Real.pi, g v := by
    have h := lintegral_reflect_subst (2 * Real.pi) 0 Real.pi g
    rw [show 2 * Real.pi - Real.pi = Real.pi by ring, sub_zero] at h
    rw [h]
    refine setLIntegral_congr_fun measurableSet_Ioo (fun v _ => ?_)
    simp only [hg, Real.sin_two_pi_sub, Real.cos_two_pi_sub, neg_sq]
  have hhalf : ∫⁻ v in Ioo 0 Real.pi, g v = ∫⁻ x in Ioo (-1) 1,
      ENNReal.ofReal (Real.sqrt (1 - x ^ 2) * Lam (C + a * x) (b ^ 2 * (1 - x ^ 2))) := by
    rw [lintegral_cos_subst]
    refine setLIntegral_congr_fun measurableSet_Ioo (fun θ hθ => ?_)
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hsq : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
      rw [← Real.sin_sq, Real.sqrt_sq hs.le]
    simp only [hg]
    rw [← ENNReal.ofReal_mul hs.le, hsq, ← Real.sin_sq]
    congr 1
    ring
  rw [hsplit, hrefl, hhalf]
  ring

noncomputable def Qxy (C a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ioo (-1) 1, ∫⁻ y in Ioo (-1) 1,
    ENNReal.ofReal (Real.sqrt (1 - x ^ 2) *
      (Real.sqrt (1 - y ^ 2) / (C + a * x - b * Real.sqrt (1 - x ^ 2) * y)))

lemma denom_pos {C a b x : ℝ} (hC : 1 < C) (hab : a ^ 2 + b ^ 2 ≤ 1) (hx : x ^ 2 ≤ 1) :
    |b * Real.sqrt (1 - x ^ 2)| < C + a * x := by
  have hcs := cs_bound hab hx
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have : -(|a| * |x|) ≤ a * x := by rw [← abs_mul]; exact neg_abs_le _
  linarith

lemma LHSx_eq {C a b : ℝ} (hC : 1 < C) (hab : a ^ 2 + b ^ 2 ≤ 1) :
    ENNReal.ofReal Real.pi * LHSx C a b = Qxy C a b := by
  unfold LHSx Qxy
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo (fun x hx => ?_)
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  have hs0 : 0 ≤ Real.sqrt (1 - x ^ 2) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by linarith)
  have hst := semicircle_stieltjes (denom_pos hC hab hx2)
  have hpt : ∀ y : ℝ, ENNReal.ofReal (Real.sqrt (1 - x ^ 2) *
      (Real.sqrt (1 - y ^ 2) / (C + a * x - b * Real.sqrt (1 - x ^ 2) * y))) =
      ENNReal.ofReal (Real.sqrt (1 - x ^ 2)) *
        ENNReal.ofReal (Real.sqrt (1 - y ^ 2) /
          ((C + a * x) - (b * Real.sqrt (1 - x ^ 2)) * y)) := by
    intro y
    rw [← ENNReal.ofReal_mul hs0]
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hst,
    ← ENNReal.ofReal_mul Real.pi_pos.le, ← ENNReal.ofReal_mul hs0]
  congr 1
  rw [mul_pow, hs2]
  ring


lemma mem_Ioo_sqrt_iff {u Y : ℝ} (hu : 0 ≤ u) :
    Y ∈ Ioo (-Real.sqrt u) (Real.sqrt u) ↔ Y ^ 2 < u := by
  constructor
  · rintro ⟨h1, h2⟩
    have := sq_lt_sq' h1 h2
    rwa [Real.sq_sqrt hu] at this
  · intro h
    have h' : Y ^ 2 < Real.sqrt u ^ 2 := by rwa [Real.sq_sqrt hu]
    exact abs_lt_of_sq_lt_sq' h' (Real.sqrt_nonneg u)

lemma ofReal_sqrt_eq_lintegral {y : ℝ} (_hy : y ^ 2 ≤ 1) :
    ENNReal.ofReal (Real.sqrt (1 - y ^ 2)) =
      ∫⁻ s in Ioo 0 1, (if s ^ 2 + y ^ 2 < 1 then (1 : ℝ≥0∞) else 0) := by
  have hr1 : Real.sqrt (1 - y ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; nlinarith
  have hpt : ∀ s ∈ Ioo (0 : ℝ) 1, (if s ^ 2 + y ^ 2 < 1 then (1 : ℝ≥0∞) else 0) =
      (Ioo 0 (Real.sqrt (1 - y ^ 2))).indicator 1 s := by
    intro s hs
    rw [Set.indicator_apply]
    have hiff : s ^ 2 + y ^ 2 < 1 ↔ s ∈ Ioo 0 (Real.sqrt (1 - y ^ 2)) := by
      constructor
      · intro h
        exact ⟨hs.1, (Real.lt_sqrt hs.1.le).mpr (by linarith)⟩
      · intro h
        have := (Real.lt_sqrt hs.1.le).mp h.2
        linarith
    by_cases h : s ^ 2 + y ^ 2 < 1
    · rw [if_pos h, if_pos (hiff.mp h)]; rfl
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
  rw [setLIntegral_congr_fun measurableSet_Ioo hpt, lintegral_indicator_one measurableSet_Ioo,
    Measure.restrict_apply measurableSet_Ioo]
  rw [Set.inter_eq_left.mpr (Ioo_subset_Ioo le_rfl hr1), Real.volume_Ioo, sub_zero]

noncomputable def Kf (C α β x Y : ℝ) : ℝ≥0∞ :=
  if x ^ 2 + Y ^ 2 < 1 then ENNReal.ofReal (1 / (C + α * x - β * Y)) else 0

lemma inner_y_eq {C a b x : ℝ} (hx : x ^ 2 < 1) :
    ∫⁻ y in Ioo (-1) 1, ENNReal.ofReal (Real.sqrt (1 - x ^ 2) *
      (Real.sqrt (1 - y ^ 2) / (C + a * x - b * Real.sqrt (1 - x ^ 2) * y))) =
    ∫⁻ s in Ioo 0 1, ENNReal.ofReal (Real.sqrt (1 - s ^ 2)) *
      ∫⁻ Y, Kf C a (b * Real.sqrt (1 - s ^ 2)) x Y := by
  have hρ0 : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr (by linarith)
  set ρ := Real.sqrt (1 - x ^ 2) with hρ
  set f : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (ρ / (C + a * x - b * ρ * y)) with hf
  have step1 : ∀ y ∈ Ioo (-1 : ℝ) 1,
      ENNReal.ofReal (ρ * (Real.sqrt (1 - y ^ 2) / (C + a * x - b * ρ * y))) =
      ∫⁻ s in Ioo 0 1, (if s ^ 2 + y ^ 2 < 1 then f y else 0) := by
    intro y hy
    have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
    have hmul : ∀ s : ℝ, (if s ^ 2 + y ^ 2 < 1 then f y else 0) =
        (if s ^ 2 + y ^ 2 < 1 then (1 : ℝ≥0∞) else 0) * f y := by
      intro s; split_ifs <;> simp
    simp_rw [hmul]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← ofReal_sqrt_eq_lintegral hy2,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    congr 1
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioo step1]
  rw [lintegral_lintegral_swap]
  swap
  · apply Measurable.aemeasurable
    exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop)
      measurable_const
  refine setLIntegral_congr_fun measurableSet_Ioo (fun s hs => ?_)
  have hs2 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hr0 : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hs.1, hs.2])
  set r := Real.sqrt (1 - s ^ 2) with hr
  have hr1 : r ≤ 1 := by rw [hr, Real.sqrt_le_one]; nlinarith [sq_nonneg s]
  have hA : ∫⁻ y in Ioo (-1) 1, (if s ^ 2 + y ^ 2 < 1 then f y else 0) =
      ∫⁻ y in Ioo (-r) r, f y := by
    have hpt : ∀ y ∈ Ioo (-1 : ℝ) 1, (if s ^ 2 + y ^ 2 < 1 then f y else 0) =
        (Ioo (-r) r).indicator f y := by
      intro y _
      rw [Set.indicator_apply]
      have hiff : s ^ 2 + y ^ 2 < 1 ↔ y ∈ Ioo (-r) r := by
        rw [hr, mem_Ioo_sqrt_iff hs2]; constructor <;> intro h <;> linarith
      by_cases h : s ^ 2 + y ^ 2 < 1
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
    rw [setLIntegral_congr_fun measurableSet_Ioo hpt, setLIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_left.mpr (Ioo_subset_Ioo (by linarith) hr1)]
  have hB : ∫⁻ y in Ioo (-r) r, f y =
      ENNReal.ofReal r * ∫⁻ Y in Ioo (-ρ) ρ, ENNReal.ofReal (1 / (C + a * x - (b * r) * Y)) := by
    have hl : 0 < r / ρ := div_pos hr0 hρ0
    have hI : Ioo (-r) r = Ioo ((r / ρ) * (-ρ)) ((r / ρ) * ρ) := by
      congr 1 <;> field_simp
    rw [hI, lintegral_scale_subst hl, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo (fun Y _ => ?_)
    rw [hf]
    simp only
    rw [← ENNReal.ofReal_mul hl.le, ← ENNReal.ofReal_mul hr0.le]
    congr 1
    have h1 : b * ρ * (r / ρ * Y) = b * r * Y := by field_simp
    rw [h1]
    field_simp
  have hC : ∫⁻ Y in Ioo (-ρ) ρ, ENNReal.ofReal (1 / (C + a * x - (b * r) * Y)) =
      ∫⁻ Y, Kf C a (b * r) x Y := by
    rw [← lintegral_indicator measurableSet_Ioo]
    congr 1
    ext Y
    unfold Kf
    rw [Set.indicator_apply]
    have hx2 : 0 ≤ 1 - x ^ 2 := by linarith
    have hiff : x ^ 2 + Y ^ 2 < 1 ↔ Y ∈ Ioo (-ρ) ρ := by
      rw [hρ, mem_Ioo_sqrt_iff hx2]; constructor <;> intro h <;> linarith
    by_cases h : x ^ 2 + Y ^ 2 < 1
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
  rw [hA, hB, hC]

noncomputable def Dk (C α β : ℝ) : ℝ≥0∞ := ∫⁻ x, ∫⁻ Y, Kf C α β x Y

lemma Qxy_eq {C a b : ℝ} :
    Qxy C a b = ∫⁻ s in Ioo 0 1,
      ENNReal.ofReal (Real.sqrt (1 - s ^ 2)) * Dk C a (b * Real.sqrt (1 - s ^ 2)) := by
  unfold Qxy
  rw [setLIntegral_congr_fun measurableSet_Ioo
    (fun x hx => inner_y_eq (C := C) (a := a) (b := b) (by nlinarith [hx.1, hx.2]))]
  have hzero : ∀ x : ℝ, x ∉ Ioo (-1 : ℝ) 1 → ∀ s Y : ℝ,
      Kf C a (b * Real.sqrt (1 - s ^ 2)) x Y = 0 := by
    intro x hx s Y
    unfold Kf
    have hx1 : 1 ≤ x ^ 2 := by
      by_contra hcon
      push_neg at hcon
      exact hx ⟨by nlinarith, by nlinarith⟩
    rw [if_neg (by nlinarith [sq_nonneg Y])]
  rw [setLIntegral_eq_of_support_subset]
  swap
  · intro x hx
    by_contra hcon
    apply hx
    simp only
    have : ∀ s, ENNReal.ofReal (Real.sqrt (1 - s ^ 2)) *
        ∫⁻ Y, Kf C a (b * Real.sqrt (1 - s ^ 2)) x Y = 0 := by
      intro s
      simp [hzero x hcon s]
    simp [this]
  rw [lintegral_lintegral_swap]
  swap
  · apply Measurable.aemeasurable
    apply Measurable.mul (by fun_prop)
    have hK : Measurable (fun q : (ℝ × ℝ) × ℝ =>
        Kf C a (b * Real.sqrt (1 - q.1.2 ^ 2)) q.1.1 q.2) := by
      unfold Kf
      exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop)
        measurable_const
    exact hK.lintegral_prod_right'
  refine setLIntegral_congr_fun measurableSet_Ioo (fun s _ => ?_)
  unfold Dk
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]


noncomputable def Dball (C : ℝ) (ω : ℂ) : ℝ≥0∞ :=
  ∫⁻ p : ℂ, if ‖p‖ < 1 then ENNReal.ofReal (1 / (C + (ω * p).re)) else 0

lemma Dk_eq (C α β : ℝ) : Dk C α β = Dball C ⟨α, β⟩ := by
  have hmeas : Measurable (fun q : ℝ × ℝ => Kf C α β q.1 q.2) := by
    unfold Kf
    exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop)
      measurable_const
  have h1 : Dk C α β = ∫⁻ q : ℝ × ℝ, Kf C α β q.1 q.2 := by
    unfold Dk
    rw [Measure.volume_eq_prod, lintegral_prod _ hmeas.aemeasurable]
  have h2 : ∫⁻ q : ℝ × ℝ, Kf C α β q.1 q.2 = ∫⁻ p : ℂ, Kf C α β p.re p.im :=
    (Complex.volume_preserving_equiv_real_prod.lintegral_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding (fun q => Kf C α β q.1 q.2)).symm
  rw [h1, h2]
  unfold Dball Kf
  congr 1
  ext p
  have hn : ‖p‖ < 1 ↔ p.re ^ 2 + p.im ^ 2 < 1 := by
    have h := Complex.sq_norm p
    rw [Complex.normSq_apply] at h
    constructor
    · intro hp
      have : ‖p‖ ^ 2 < 1 := by
        have h0 := norm_nonneg p
        nlinarith
      nlinarith
    · intro hp
      have h0 := norm_nonneg p
      by_contra hcon
      push_neg at hcon
      nlinarith
  have hre : ((⟨α, β⟩ : ℂ) * p).re = α * p.re - β * p.im := by
    simp [Complex.mul_re]
  by_cases h : p.re ^ 2 + p.im ^ 2 < 1
  · rw [if_pos h, if_pos (hn.mpr h), hre]
    congr 2
    ring
  · rw [if_neg h, if_neg (fun h' => h (hn.mp h'))]

lemma lintegral_rot (c : ℂ) (hc : ‖c‖ = 1) (g : ℂ → ℝ≥0∞) :
    ∫⁻ p, g (c * p) = ∫⁻ p, g p := by
  have hc0 : c ≠ 0 := by
    intro h; rw [h, norm_zero] at hc; exact zero_ne_one hc
  have hT_img : (fun w => c * w) '' Set.univ = Set.univ := by
    ext z
    simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    exact ⟨c⁻¹ * z, by rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]⟩
  have hT_inj : Set.InjOn (fun w => c * w) Set.univ :=
    fun x _ y _ h => mul_left_cancel₀ hc0 h
  have hT_deriv : ∀ w ∈ (Set.univ : Set ℂ), HasFDerivWithinAt (fun w => c * w)
      ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) Set.univ w := by
    intro w _
    have hd : HasDerivAt (fun w => c * w) c w := by
      simpa using (hasDerivAt_id w).const_mul c
    exact (hasFDerivAt_of_hasDerivAt_complex hd).hasFDerivWithinAt
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := (volume : Measure ℂ))
    MeasurableSet.univ hT_deriv hT_inj g
  rw [hT_img, Measure.restrict_univ] at hcov
  rw [hcov, det_complex_smul, hc]
  simp

lemma Dball_rot (C : ℝ) (ω c : ℂ) (hc : ‖c‖ = 1) : Dball C (ω * c) = Dball C ω := by
  unfold Dball
  have h := lintegral_rot c hc (fun p : ℂ =>
    if ‖p‖ < 1 then ENNReal.ofReal (1 / (C + (ω * p).re)) else 0)
  rw [← h]
  refine lintegral_congr (fun p => ?_)
  simp only [norm_mul, hc, one_mul, mul_assoc]

lemma Dball_norm (C : ℝ) (ω : ℂ) : Dball C ω = Dball C (‖ω‖ : ℂ) := by
  by_cases hω : ω = 0
  · subst hω; simp
  · have hn : 0 < ‖ω‖ := norm_pos_iff.mpr hω
    have hc : ‖(starRingEnd ℂ ω) / (‖ω‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hn.le,
        div_self hn.ne']
    have hmul : ω * ((starRingEnd ℂ ω) / (‖ω‖ : ℂ)) = (‖ω‖ : ℂ) := by
      rw [mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have : (‖ω‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
      push_cast
      ring
    rw [← Dball_rot C ω _ hc, hmul]

lemma Dball_neg (C : ℝ) (ω : ℂ) : Dball C (-ω) = Dball C ω := by
  have h := Dball_rot C ω (-1) (by simp)
  rwa [mul_neg_one] at h

lemma Dball_meas (C : ℝ) (ω : ℂ) : Measurable (fun p : ℂ =>
    if ‖p‖ < 1 then ENNReal.ofReal (1 / (C + (ω * p).re)) else 0) :=
  Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop) measurable_const

lemma Dball_sym {C ρ : ℝ} (hC : 1 < C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    Dball C (ρ : ℂ) + Dball C (ρ : ℂ) = ∫⁻ p : ℂ,
      if ‖p‖ < 1 then ENNReal.ofReal (2 * C / (C ^ 2 - ρ ^ 2 * p.re ^ 2)) else 0 := by
  nth_rewrite 2 [← Dball_neg]
  unfold Dball
  rw [← lintegral_add_left (Dball_meas C _)]
  congr 1
  ext p
  by_cases h : ‖p‖ < 1
  · rw [if_pos h, if_pos h, if_pos h]
    have hre : |p.re| < 1 := lt_of_le_of_lt (Complex.abs_re_le_norm p) h
    have hb : |ρ * p.re| < 1 := by
      rw [abs_mul, abs_of_nonneg hρ0]
      nlinarith [abs_nonneg p.re]
    have h1 : 0 < C + ρ * p.re := by linarith [neg_abs_le (ρ * p.re)]
    have h2 : 0 < C - ρ * p.re := by linarith [le_abs_self (ρ * p.re)]
    have e1 : ((ρ : ℂ) * p).re = ρ * p.re := by simp
    have e2 : (-(ρ : ℂ) * p).re = -(ρ * p.re) := by simp
    rw [e1, e2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    have hpos : 0 < C ^ 2 - ρ ^ 2 * p.re ^ 2 := by
      have : C ^ 2 - ρ ^ 2 * p.re ^ 2 = (C + ρ * p.re) * (C - ρ * p.re) := by ring
      rw [this]; exact mul_pos h1 h2
    have h2' : 0 < C + -(ρ * p.re) := by linarith
    rw [div_add_div _ _ h1.ne' h2'.ne', div_eq_div_iff (mul_pos h1 h2').ne' hpos.ne']
    ring
  · rw [if_neg h, if_neg h, if_neg h, add_zero]

lemma Dball_mono_real {C ρ ρ' : ℝ} (hC : 1 < C) (hρ0 : 0 ≤ ρ) (h : ρ ≤ ρ') (h1 : ρ' ≤ 1) :
    Dball C (ρ : ℂ) ≤ Dball C (ρ' : ℂ) := by
  have key : Dball C (ρ : ℂ) + Dball C (ρ : ℂ) ≤ Dball C (ρ' : ℂ) + Dball C (ρ' : ℂ) := by
    rw [Dball_sym hC hρ0 (h.trans h1), Dball_sym hC (hρ0.trans h) h1]
    apply lintegral_mono
    intro p
    dsimp only
    by_cases hp : ‖p‖ < 1
    · rw [if_pos hp, if_pos hp]
      apply ENNReal.ofReal_le_ofReal
      have hre : |p.re| < 1 := lt_of_le_of_lt (Complex.abs_re_le_norm p) hp
      have hx2 : p.re ^ 2 < 1 := by
        have := sq_abs p.re; nlinarith [abs_nonneg p.re]
      have hρ2 : ρ ^ 2 ≤ ρ' ^ 2 := pow_le_pow_left₀ hρ0 h 2
      have hρ'2 : ρ' ^ 2 ≤ 1 := by nlinarith
      have hpos : 0 < C ^ 2 - ρ' ^ 2 * p.re ^ 2 := by
        nlinarith [sq_nonneg p.re, mul_le_mul hρ'2 hx2.le (sq_nonneg _) zero_le_one]
      apply div_le_div_of_nonneg_left (by linarith) hpos
      nlinarith [mul_le_mul_of_nonneg_right hρ2 (sq_nonneg p.re)]
    · rw [if_neg hp, if_neg hp]
  have h2 : (2 : ℝ≥0∞) * Dball C (ρ : ℂ) ≤ 2 * Dball C (ρ' : ℂ) := by
    rw [two_mul, two_mul]; exact key
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp h2

lemma Dball_mono {C : ℝ} (hC : 1 < C) {ω ω' : ℂ} (h : ‖ω‖ ≤ ‖ω'‖) (h1 : ‖ω'‖ ≤ 1) :
    Dball C ω ≤ Dball C ω' := by
  rw [Dball_norm C ω, Dball_norm C ω']
  exact Dball_mono_real hC (norm_nonneg _) h h1

lemma LHSv_formula {C a b : ℝ} (hC : 1 < C) (hab : a ^ 2 + b ^ 2 ≤ 1) :
    ENNReal.ofReal Real.pi * LHSv C a b = 2 * ∫⁻ s in Ioo 0 1,
      ENNReal.ofReal (Real.sqrt (1 - s ^ 2)) * Dball C ⟨a, b * Real.sqrt (1 - s ^ 2)⟩ := by
  rw [LHSv_eq, mul_left_comm, LHSx_eq hC hab, Qxy_eq]
  simp_rw [Dk_eq]

lemma normsq_mk (x y : ℝ) : ‖(⟨x, y⟩ : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_mk]; ring

theorem main_comparison {C a b : ℝ} (hC : 1 < C) (hab : a ^ 2 + b ^ 2 = 1) :
    LHSv C 0 1 ≤ LHSv C a b := by
  have h1 := LHSv_formula hC (a := 0) (b := 1) (by norm_num)
  have h2 := LHSv_formula hC hab.le
  have hle : ENNReal.ofReal Real.pi * LHSv C 0 1 ≤ ENNReal.ofReal Real.pi * LHSv C a b := by
    rw [h1, h2]
    refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioo (fun s hs => ?_))
    refine mul_le_mul' le_rfl ?_
    apply Dball_mono hC
    · have hs2 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      have hsq := Real.sq_sqrt hs2
      have hb2 : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg a]
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), normsq_mk, normsq_mk]
      rw [mul_pow, hsq]
      nlinarith [sq_nonneg a, sq_nonneg s, mul_le_mul_of_nonneg_right hb2 (sq_nonneg s)]
    · have hs2 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      have hsq := Real.sq_sqrt hs2
      rw [← sq_le_one_iff₀ (norm_nonneg _), normsq_mk, mul_pow, hsq]
      nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg s, mul_nonneg (sq_nonneg b) (sq_nonneg s)]
  exact (ENNReal.mul_le_mul_iff_right (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top).mp hle

end Erdos114H3A

namespace Erdos114H2Proof

open MeasureTheory Set
open scoped ENNReal

def PairBound : Prop :=
  ∀ (α β : ℝ), 0 ≤ α → 0 ≤ β → ∀ p q : ℂ,
    ENNReal.ofReal (Real.pi * (913 / 500) * (α * β / (α + β)) * ‖p - q‖) ≤
      ∫⁻ z : ℂ, ENNReal.ofReal (α * ‖(z - p)⁻¹‖ + β * ‖(z - q)⁻¹‖ -
        ‖(α : ℂ) * (z - p)⁻¹ + (β : ℂ) * (z - q)⁻¹‖)

private lemma gEll_eq {t u v η σ : ℝ} (ht : 0 < t) (hη : η * (1 + t) = t - 1) (_hσ0 : 0 ≤ σ)
    (hσ : σ ^ 2 * (1 + t) ^ 2 = 4 * t) :
    gEll t u v = 2 * t / (1 + t) *
      (Real.sin v ^ 2 * Erdos114H3A.Lam (Real.cosh u + η * Real.cos v)
        (σ ^ 2 * Real.sin v ^ 2)) := by
  have hsq : (((1 + t) * Real.cosh u + (t - 1) * Real.cos v) / 2) ^ 2 -
      ‖(Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1) +
        (t : ℂ) * Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2 = t * Real.sin v ^ 2 :=
    elliptic_sq_diff t u v
  have hX0 : 0 ≤ ‖(Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1) +
        (t : ℂ) * Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖ := norm_nonneg _
  have hdef : gEll t u v = ((1 + t) * Real.cosh u + (t - 1) * Real.cos v) / 2 -
      ‖(Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1) +
        (t : ℂ) * Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖ := rfl
  rw [hdef]
  set X := ‖(Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1) +
        (t : ℂ) * Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖ with hX
  set d := Real.cosh u + η * Real.cos v with hd
  have hL : ((1 + t) * Real.cosh u + (t - 1) * Real.cos v) / 2 = (1 + t) / 2 * d := by
    rw [hd, ← hη]; ring
  rw [hL] at hsq ⊢
  have ht' : t = ((1 + t) / 2) ^ 2 * σ ^ 2 := by nlinarith [hσ]
  have hQ : X ^ 2 = ((1 + t) / 2) ^ 2 * (d ^ 2 - σ ^ 2 * Real.sin v ^ 2) := by
    linear_combination (-1 : ℝ) * hsq - Real.sin v ^ 2 * ht'
  have h1t : 0 < (1 + t) / 2 := by linarith
  have hQ0 : 0 ≤ d ^ 2 - σ ^ 2 * Real.sin v ^ 2 := by
    by_contra hneg
    push_neg at hneg
    have : ((1 + t) / 2) ^ 2 * (d ^ 2 - σ ^ 2 * Real.sin v ^ 2) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hneg
    nlinarith [sq_nonneg X]
  have hXe : X = (1 + t) / 2 * Real.sqrt (d ^ 2 - σ ^ 2 * Real.sin v ^ 2) := by
    rw [← Real.sqrt_sq hX0, hQ, Real.sqrt_mul (by positivity), Real.sqrt_sq h1t.le]
  have hη1 : η < 1 := by nlinarith
  have hη2 : -1 < η := by nlinarith
  have hd0 : 0 < d := by
    have hc1 := Real.cos_le_one v
    have hc2 := Real.neg_one_le_cos v
    have hch := Real.one_le_cosh u
    rw [hd]
    nlinarith [mul_nonneg (sub_nonneg.2 hc1) (sub_nonneg.2 hη1.le),
      mul_nonneg (neg_le_iff_add_nonneg.1 hc2) (neg_lt_iff_pos_add.1 hη2).le]
  rw [hXe]
  unfold Erdos114H3A.Lam
  set q := Real.sqrt (d ^ 2 - σ ^ 2 * Real.sin v ^ 2) with hqdef
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = d ^ 2 - σ ^ 2 * Real.sin v ^ 2 := Real.sq_sqrt hQ0
  have hD : 0 < d + q := by linarith
  have hrhs : 2 * t / (1 + t) * (Real.sin v ^ 2 * (1 / (d + q))) =
      (2 * t * Real.sin v ^ 2) / ((1 + t) * (d + q)) := by
    field_simp
  rw [hrhs, eq_div_iff (mul_pos (by linarith) hD).ne']
  linear_combination (-(1 + t) ^ 2 / 2) * hq2 + (Real.sin v ^ 2 / 2) * hσ

private lemma inner_gEll_eq {t u η σ : ℝ} (ht : 0 < t) (hη : η * (1 + t) = t - 1)
    (hσ0 : 0 ≤ σ) (hσ : σ ^ 2 * (1 + t) ^ 2 = 4 * t) :
    ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (gEll t u v) =
      ENNReal.ofReal (2 * t / (1 + t)) * Erdos114H3A.LHSv (Real.cosh u) η σ := by
  unfold Erdos114H3A.LHSv
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr (fun v => ?_)
  rw [gEll_eq ht hη hσ0 hσ, ENNReal.ofReal_mul (by positivity)]

private lemma inner_compare {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    ENNReal.ofReal (2 * t / (1 + t)) *
        ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (gEll 1 u v) ≤
      ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (gEll t u v) := by
  have hcosh : 1 < Real.cosh u := by
    have h1 := Real.one_le_cosh u
    have hsh : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
    nlinarith [Real.cosh_sq_sub_sinh_sq u, hsh]
  have h1 := inner_gEll_eq (t := 1) (u := u) (η := 0) (σ := 1) one_pos (by norm_num)
    zero_le_one (by norm_num)
  have hst : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have hst2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have h1t : 0 < 1 + t := by linarith
  have h2 := inner_gEll_eq (t := t) (u := u) (η := (t - 1) / (1 + t))
    (σ := 2 * Real.sqrt t / (1 + t)) ht (by field_simp) (by positivity)
    (by rw [div_pow, mul_pow, hst2]; field_simp; ring)
  rw [h1, h2]
  norm_num
  refine mul_le_mul' le_rfl (Erdos114H3A.main_comparison hcosh ?_)
  rw [div_pow, div_pow, mul_pow, hst2]
  field_simp
  ring

private lemma E2_sharp {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (913 / 500 * (t / (1 + t))) ≤ E2 t 0 1 := by
  refine le_trans ?_ (E2_ge_elliptic ht.le)
  have h1t : 0 < 1 + t := by linarith
  calc ENNReal.ofReal (913 / 500 * (t / (1 + t)))
      = ENNReal.ofReal (2 * t / (1 + t)) * ENNReal.ofReal (913 / 1000) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
        ring
    _ ≤ ENNReal.ofReal (2 * t / (1 + t)) * ((ENNReal.ofReal Real.pi)⁻¹ *
          ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal (gEll 1 u v)) := mul_le_mul' le_rfl elliptic_one_ge
    _ = (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ u in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (2 * t / (1 + t)) *
            ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (gEll 1 u v) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        ring
    _ ≤ (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ u in Set.Ioi (0 : ℝ),
          ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (gEll t u v) := by
        refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioi (fun u hu => ?_))
        exact inner_compare ht hu

theorem pair_bound : PairBound := by
  intro α β hα hβ p q
  rcases hα.eq_or_lt with h0 | hαpos
  · subst h0; simp
  rcases hβ.eq_or_lt with h0 | hβpos
  · subst h0; simp
  set t := β / α with htdef
  have ht : 0 < t := div_pos hβpos hαpos
  have hpt : ∀ z : ℂ, ENNReal.ofReal (α * ‖(z - p)⁻¹‖ + β * ‖(z - q)⁻¹‖ -
      ‖(α : ℂ) * (z - p)⁻¹ + (β : ℂ) * (z - q)⁻¹‖) =
      ENNReal.ofReal α * ENNReal.ofReal (f2 t p q z) := by
    intro z
    rw [← ENNReal.ofReal_mul hαpos.le]
    congr 1
    unfold f2
    have hc : (α : ℂ) * (z - p)⁻¹ + (β : ℂ) * (z - q)⁻¹ =
        (α : ℂ) * (1 / (z - p) + (t : ℂ) * (1 / (z - q))) := by
      have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hαpos.ne'
      have hab : (α : ℂ) * ((β : ℂ) / (α : ℂ)) = β := by field_simp
      rw [htdef]
      push_cast
      linear_combination (-(1 / (z - q))) * hab
    rw [hc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hαpos.le, one_div, one_div]
    rw [htdef]
    field_simp
  rw [lintegral_congr hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hE : ∫⁻ z, ENNReal.ofReal (f2 t p q z) = ENNReal.ofReal Real.pi * E2 t p q := by
    unfold E2
    rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top,
      one_mul]
  rw [hE, E2_scale ht.le]
  calc ENNReal.ofReal (Real.pi * (913 / 500) * (α * β / (α + β)) * ‖p - q‖)
      = ENNReal.ofReal α * (ENNReal.ofReal Real.pi * (ENNReal.ofReal ‖q - p‖ *
          ENNReal.ofReal (913 / 500 * (t / (1 + t))))) := by
        rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul Real.pi_pos.le,
          ← ENNReal.ofReal_mul hαpos.le]
        congr 1
        rw [norm_sub_rev q p, htdef]
        field_simp
    _ ≤ ENNReal.ofReal α * (ENNReal.ofReal Real.pi * (ENNReal.ofReal ‖q - p‖ * E2 t 0 1)) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl (E2_sharp ht)))

end Erdos114H2Proof



namespace Erdos114H3B
open MeasureTheory
open scoped ENNReal

def PairBound : Prop :=
  ∀ (α β : ℝ), 0 ≤ α → 0 ≤ β → ∀ p q : ℂ,
    ENNReal.ofReal (Real.pi * (913 / 500) * (α * β / (α + β)) * ‖p - q‖) ≤
      ∫⁻ z : ℂ, ENNReal.ofReal (α * ‖(z - p)⁻¹‖ + β * ‖(z - q)⁻¹‖ -
        ‖(α : ℂ) * (z - p)⁻¹ + (β : ℂ) * (z - q)⁻¹‖)

def CentralAbs : Prop :=
  ∀ (m : ℕ) (ξ : Fin m → ℂ), ∑ i, ξ i = 0 →
    ENNReal.ofReal (Real.pi * (913 / 1000) * (433 / 500) * ∑ i, ‖ξ i‖) ≤
      ∫⁻ z : ℂ, ENNReal.ofReal ((∑ j, ‖(z - ξ j)⁻¹‖) - ‖∑ j, (z - ξ j)⁻¹‖)

noncomputable section

/-! Real algebra for the three point base case. -/

lemma tangent (x t P : ℝ) (hx : 0 ≤ x) (ht : 0 ≤ t) (hP : 0 ≤ P) (h : t ≤ x ^ 2 * P) :
    (3 * (433 / 500) / 2) * t - ((433 / 500) ^ 3 / 2) * P ≤ t * x := by
  rcases le_total x (3 * (433 / 500) / 2) with hc | hc
  · have h1 : x ^ 2 * P * (x - 3 * (433 / 500) / 2) ≤ t * (x - 3 * (433 / 500) / 2) :=
      mul_le_mul_of_nonpos_right h (by linarith)
    have h2 : 0 ≤ P * ((x - 433 / 500) ^ 2 * (x + (433 / 500) / 2)) :=
      mul_nonneg hP (mul_nonneg (sq_nonneg _) (by linarith))
    nlinarith [h1, h2]
  · nlinarith [mul_le_mul_of_nonneg_left hc ht]

lemma tri_le (ri aj ak p q R : ℝ) (_hri : 0 ≤ ri) (haj : 0 ≤ aj) (hak : 0 ≤ ak)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hR' : R ≤ p * q)
    (hc : ri ^ 2 = (aj * p) ^ 2 + (ak * q) ^ 2 + 2 * aj * ak * R) :
    ri ≤ aj * p + ak * q := by
  have hX : 0 ≤ aj * p + ak * q := add_nonneg (mul_nonneg haj hp) (mul_nonneg hak hq)
  have h : ri ^ 2 ≤ (aj * p + ak * q) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hR' (mul_nonneg haj hak)]
  nlinarith [h, _hri, hX]

def pt (T p q D : ℝ) : ℝ := 2 * (T / (2 * p) * (T / (2 * q)) / (T / (2 * p) + T / (2 * q))) * D

lemma pt_nonneg (T p q D : ℝ) (hT : 0 ≤ T) (hp : 0 ≤ p) (hq : 0 ≤ q) (hD : 0 ≤ D) :
    0 ≤ pt T p q D := by
  unfold pt
  have h1 : 0 ≤ T / (2 * p) := div_nonneg hT (by linarith)
  have h2 : 0 ≤ T / (2 * q) := div_nonneg hT (by linarith)
  exact mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (mul_nonneg h1 h2) (add_nonneg h1 h2))) hD

lemma pair_real (S ri aj ak p q D R : ℝ) (hS : 0 < S) (hri : 0 ≤ ri) (haj : 0 ≤ aj)
    (hak : 0 ≤ ak) (hp : 0 ≤ p) (hq : 0 ≤ q) (hD : 0 ≤ D)
    (hDsq : D ^ 2 = p ^ 2 + q ^ 2 - 2 * R) (hR : -(p * q) ≤ R) (hR' : R ≤ p * q)
    (hc : ri ^ 2 = (aj * p) ^ 2 + (ak * q) ^ 2 + 2 * aj * ak * R)
    (hSdef : S = ri + aj * p + ak * q) :
    (3 * (433 / 500) / 2) * (aj * p + ak * q - ri)
      - ((433 / 500) ^ 3 / 2) * (4 * (aj * p) * (ak * q)) / S
      ≤ pt (aj * p + ak * q - ri) p q D := by
  have hT0 : 0 ≤ aj * p + ak * q - ri := by
    have := tri_le ri aj ak p q R hri haj hak hp hq hR' hc
    linarith
  have hQ : 0 ≤ ((433 / 500 : ℝ) ^ 3 / 2) * (4 * (aj * p) * (ak * q)) / S :=
    div_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg haj hp)) (mul_nonneg hak hq))) hS.le
  rcases hT0.eq_or_lt with h0 | hpos
  · have hz : pt (aj * p + ak * q - ri) p q D = 0 := by rw [← h0]; simp [pt]
    rw [hz, ← h0]
    linarith
  · have hlow : (aj * p - ak * q) ^ 2 ≤ ri ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hR (mul_nonneg haj hak)]
    have h1 : ak * q - aj * p ≤ ri := by nlinarith [hlow, hri]
    have h2 : aj * p - ak * q ≤ ri := by nlinarith [hlow, hri]
    have hrj : 0 < aj * p := by linarith
    have hrk : 0 < ak * q := by linarith
    have hp0 : 0 < p := by
      rcases hp.eq_or_lt with h | h
      · rw [← h] at hrj; simp at hrj
      · exact h
    have hq0 : 0 < q := by
      rcases hq.eq_or_lt with h | h
      · rw [← h] at hrk; simp at hrk
      · exact h
    have hpq : 0 < p + q := by linarith
    have hTne : aj * p + ak * q - ri ≠ 0 := hpos.ne'
    have hpne : p ≠ 0 := hp0.ne'
    have hqne : q ≠ 0 := hq0.ne'
    have hpqne : p + q ≠ 0 := hpq.ne'
    have hx : pt (aj * p + ak * q - ri) p q D = (aj * p + ak * q - ri) * (D / (p + q)) := by
      unfold pt
      field_simp
      ring
    rw [hx]
    subst hSdef
    have e : D ^ 2 * (4 * (aj * p) * (ak * q))
        - (aj * p + ak * q - ri) * (ri + aj * p + ak * q) * (p + q) ^ 2
        = 2 * aj * ak * (p - q) ^ 2 * (p * q + R) := by
      linear_combination (4 * aj * ak * p * q) * hDsq + (p + q) ^ 2 * hc
    have e2 : 0 ≤ 2 * aj * ak * (p - q) ^ 2 * (p * q + R) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) haj) hak) (sq_nonneg _))
        (by linarith)
    have hxn : 0 ≤ D / (p + q) := div_nonneg hD hpq.le
    have hyp : (aj * p + ak * q - ri) * (ri + aj * p + ak * q)
        ≤ (D / (p + q)) ^ 2 * (4 * (aj * p) * (ak * q)) := by
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have ht := tangent (D / (p + q)) ((aj * p + ak * q - ri) * (ri + aj * p + ak * q))
      (4 * (aj * p) * (ak * q)) hxn (mul_nonneg hT0 hS.le)
      (by positivity) hyp
    have hdiv : (3 * (433 / 500) / 2 * (aj * p + ak * q - ri)
        - (aj * p + ak * q - ri) * (D / (p + q))) * (ri + aj * p + ak * q)
        ≤ (433 / 500) ^ 3 / 2 * (4 * (aj * p) * (ak * q)) := by
      linarith
    have := (le_div_iff₀ hS).mpr hdiv
    linarith

lemma three_real (a1 a2 a3 p1 p2 p3 D12 D13 D23 R12 R13 R23 : ℝ)
    (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3)
    (hd12 : 0 ≤ D12) (hd13 : 0 ≤ D13) (hd23 : 0 ≤ D23)
    (hD12 : D12 ^ 2 = p1 ^ 2 + p2 ^ 2 - 2 * R12)
    (hD13 : D13 ^ 2 = p1 ^ 2 + p3 ^ 2 - 2 * R13)
    (hD23 : D23 ^ 2 = p2 ^ 2 + p3 ^ 2 - 2 * R23)
    (hR12 : -(p1 * p2) ≤ R12) (hR12' : R12 ≤ p1 * p2)
    (hR13 : -(p1 * p3) ≤ R13) (hR13' : R13 ≤ p1 * p3)
    (hR23 : -(p2 * p3) ≤ R23) (hR23' : R23 ≤ p2 * p3)
    (hc3 : (a3 * p3) ^ 2 = (a1 * p1) ^ 2 + (a2 * p2) ^ 2 + 2 * a1 * a2 * R12)
    (hc2 : (a2 * p2) ^ 2 = (a1 * p1) ^ 2 + (a3 * p3) ^ 2 + 2 * a1 * a3 * R13)
    (hc1 : (a1 * p1) ^ 2 = (a2 * p2) ^ 2 + (a3 * p3) ^ 2 + 2 * a2 * a3 * R23) :
    (433 / 500) * (a1 * p1 + a2 * p2 + a3 * p3) ≤
      pt (a1 * p1 + a2 * p2 - a3 * p3) p1 p2 D12
      + pt (a1 * p1 + a3 * p3 - a2 * p2) p1 p3 D13
      + pt (a2 * p2 + a3 * p3 - a1 * p1) p2 p3 D23 := by
  have r1 : 0 ≤ a1 * p1 := mul_nonneg h1 hp1
  have r2 : 0 ≤ a2 * p2 := mul_nonneg h2 hp2
  have r3 : 0 ≤ a3 * p3 := mul_nonneg h3 hp3
  have t3 := tri_le (a3 * p3) a1 a2 p1 p2 R12 r3 h1 h2 hp1 hp2 hR12' hc3
  have t2 := tri_le (a2 * p2) a1 a3 p1 p3 R13 r2 h1 h3 hp1 hp3 hR13' hc2
  have t1 := tri_le (a1 * p1) a2 a3 p2 p3 R23 r1 h2 h3 hp2 hp3 hR23' hc1
  have n3 := pt_nonneg (a1 * p1 + a2 * p2 - a3 * p3) p1 p2 D12 (by linarith) hp1 hp2 hd12
  have n2 := pt_nonneg (a1 * p1 + a3 * p3 - a2 * p2) p1 p3 D13 (by linarith) hp1 hp3 hd13
  have n1 := pt_nonneg (a2 * p2 + a3 * p3 - a1 * p1) p2 p3 D23 (by linarith) hp2 hp3 hd23
  rcases (add_nonneg (add_nonneg r1 r2) r3).eq_or_lt with hS | hS
  · rw [← hS]; linarith
  · have P3 := pair_real (a1 * p1 + a2 * p2 + a3 * p3) (a3 * p3) a1 a2 p1 p2 D12 R12 hS r3
      h1 h2 hp1 hp2 hd12 hD12 hR12 hR12' hc3 (by ring)
    have P2 := pair_real (a1 * p1 + a2 * p2 + a3 * p3) (a2 * p2) a1 a3 p1 p3 D13 R13 hS r2
      h1 h3 hp1 hp3 hd13 hD13 hR13 hR13' hc2 (by ring)
    have P1 := pair_real (a1 * p1 + a2 * p2 + a3 * p3) (a1 * p1) a2 a3 p2 p3 D23 R23 hS r1
      h2 h3 hp2 hp3 hd23 hD23 hR23 hR23' hc1 (by ring)
    have hσ : ((433 / 500 : ℝ) ^ 3 / 2) * (4 * (a1 * p1) * (a2 * p2)) / (a1 * p1 + a2 * p2 + a3 * p3)
        + ((433 / 500 : ℝ) ^ 3 / 2) * (4 * (a1 * p1) * (a3 * p3)) / (a1 * p1 + a2 * p2 + a3 * p3)
        + ((433 / 500 : ℝ) ^ 3 / 2) * (4 * (a2 * p2) * (a3 * p3)) / (a1 * p1 + a2 * p2 + a3 * p3)
        ≤ (433 / 500) / 2 * (a1 * p1 + a2 * p2 + a3 * p3) := by
      rw [← add_div, ← add_div, div_le_iff₀ hS]
      nlinarith [sq_nonneg (a1 * p1 - a2 * p2), sq_nonneg (a1 * p1 - a3 * p3),
        sq_nonneg (a2 * p2 - a3 * p3), mul_nonneg r1 r2, mul_nonneg r1 r3, mul_nonneg r2 r3]
    linarith

/-! Complex facts. -/

lemma cos_rule (u v w : ℂ) (h : u + v + w = 0) :
    Complex.normSq w = Complex.normSq u + Complex.normSq v + 2 * (u * (starRingEnd ℂ) v).re := by
  have hw : w = -(u + v) := by linear_combination h
  rw [hw, Complex.normSq_neg, Complex.normSq_add]

lemma scaled_re (a b : ℝ) (z1 z2 : ℂ) :
    ((a : ℂ) * z1 * (starRingEnd ℂ) ((b : ℂ) * z2)).re = a * b * (z1 * (starRingEnd ℂ) z2).re := by
  rw [map_mul, Complex.conj_ofReal]
  rw [show (a : ℂ) * z1 * ((b : ℂ) * (starRingEnd ℂ) z2)
      = ((a * b : ℝ) : ℂ) * (z1 * (starRingEnd ℂ) z2) by push_cast; ring, Complex.re_ofReal_mul]

lemma cos_real (a1 a2 a3 : ℝ) (z1 z2 z3 : ℂ)
    (h : (a1 : ℂ) * z1 + (a2 : ℂ) * z2 + (a3 : ℂ) * z3 = 0) :
    (a3 * ‖z3‖) ^ 2 = (a1 * ‖z1‖) ^ 2 + (a2 * ‖z2‖) ^ 2
      + 2 * a1 * a2 * (z1 * (starRingEnd ℂ) z2).re := by
  have := cos_rule _ _ _ h
  rw [scaled_re, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul,
    Complex.normSq_ofReal, Complex.normSq_ofReal, Complex.normSq_ofReal,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at this
  linear_combination this

lemma re_bound (z1 z2 : ℂ) :
    -(‖z1‖ * ‖z2‖) ≤ (z1 * (starRingEnd ℂ) z2).re ∧ (z1 * (starRingEnd ℂ) z2).re ≤ ‖z1‖ * ‖z2‖ := by
  have h := Complex.abs_re_le_norm (z1 * (starRingEnd ℂ) z2)
  rw [norm_mul, Complex.norm_conj] at h
  exact abs_le.mp h

lemma dist_sq (z1 z2 : ℂ) :
    ‖z1 - z2‖ ^ 2 = ‖z1‖ ^ 2 + ‖z2‖ ^ 2 - 2 * (z1 * (starRingEnd ℂ) z2).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  exact Complex.normSq_sub z1 z2

/-! Weighted energy. -/

def linR {m : ℕ} (w f : Fin m → ℝ) : ℝ := ∑ j, w j * f j

def linC {m : ℕ} (w : Fin m → ℝ) (g : Fin m → ℂ) : ℂ := ∑ j, (w j : ℂ) * g j

def Fw {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ) (z : ℂ) : ℝ :=
  linR w (fun j => ‖(z - ξ j)⁻¹‖) - ‖linC w (fun j => (z - ξ j)⁻¹)‖

def Ww {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ) : ℝ≥0∞ :=
  ∫⁻ z : ℂ, ENNReal.ofReal (Fw ξ w z)

def Kc : ℝ := Real.pi * (913 / 1000) * (433 / 500)

def Claim {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ) : Prop :=
  ENNReal.ofReal (Kc * linR w (fun j => ‖ξ j‖)) ≤ Ww ξ w

def supp {m : ℕ} (w : Fin m → ℝ) : Finset (Fin m) := Finset.univ.filter (fun j => w j ≠ 0)

variable {m : ℕ}

lemma mem_supp {w : Fin m → ℝ} {j : Fin m} : j ∈ supp w ↔ w j ≠ 0 := by
  simp [supp]

lemma linR_comb (a b f : Fin m → ℝ) (l μ : ℝ) :
    linR (fun j => l * a j + μ * b j) f = l * linR a f + μ * linR b f := by
  simp only [linR, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma linC_comb (a b : Fin m → ℝ) (g : Fin m → ℂ) (l μ : ℝ) :
    linC (fun j => l * a j + μ * b j) g = (l : ℂ) * linC a g + (μ : ℂ) * linC b g := by
  simp only [linC, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by push_cast; ring

lemma linR_add (a b f : Fin m → ℝ) : linR (a + b) f = linR a f + linR b f := by
  simp only [linR, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma linC_add (a b : Fin m → ℝ) (g : Fin m → ℂ) : linC (a + b) g = linC a g + linC b g := by
  simp only [linC, Pi.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]

lemma linR_single (j : Fin m) (α : ℝ) (f : Fin m → ℝ) : linR (Pi.single j α) f = α * f j := by
  unfold linR
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ j) h

lemma linC_single (j : Fin m) (α : ℝ) (g : Fin m → ℂ) : linC (Pi.single j α) g = α * g j := by
  unfold linC
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ j) h

lemma linC_eq {w w' c : Fin m → ℝ} {ε : ℝ} (h : ∀ j, w' j = w j + ε * c j) (g : Fin m → ℂ) :
    linC w' g = linC w g + (ε : ℂ) * linC c g := by
  simp only [linC, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [h j]; push_cast; ring

lemma linR_nonneg {w f : Fin m → ℝ} (hw : ∀ j, 0 ≤ w j) (hf : ∀ j, 0 ≤ f j) : 0 ≤ linR w f :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (hf j)

lemma norm_linC_le {w : Fin m → ℝ} (hw : ∀ j, 0 ≤ w j) (g : Fin m → ℂ) :
    ‖linC w g‖ ≤ linR w (fun j => ‖g j‖) := by
  unfold linC linR
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw j)]

lemma Fw_nonneg (ξ : Fin m → ℂ) {w : Fin m → ℝ} (hw : ∀ j, 0 ≤ w j) (z : ℂ) :
    0 ≤ Fw ξ w z :=
  sub_nonneg.2 (norm_linC_le hw _)

lemma Fw_concave (ξ : Fin m → ℂ) {l μ : ℝ} (hl : 0 ≤ l) (hμ : 0 ≤ μ) (a b : Fin m → ℝ) (z : ℂ) :
    l * Fw ξ a z + μ * Fw ξ b z ≤ Fw ξ (fun j => l * a j + μ * b j) z := by
  unfold Fw
  rw [linR_comb, linC_comb]
  have h1 : ‖(l : ℂ) * linC a (fun j => (z - ξ j)⁻¹) + (μ : ℂ) * linC b (fun j => (z - ξ j)⁻¹)‖
      ≤ l * ‖linC a (fun j => (z - ξ j)⁻¹)‖ + μ * ‖linC b (fun j => (z - ξ j)⁻¹)‖ := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hl,
      Real.norm_of_nonneg hμ]
  linarith

lemma Ww_concave (ξ : Fin m → ℂ) {l μ : ℝ} (hl : 0 ≤ l) (hμ : 0 ≤ μ) {a b w : Fin m → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (hw : ∀ j, w j = l * a j + μ * b j) :
    ENNReal.ofReal l * Ww ξ a + ENNReal.ofReal μ * Ww ξ b ≤ Ww ξ w := by
  have hw' : w = fun j => l * a j + μ * b j := funext hw
  subst hw'
  unfold Ww
  calc ENNReal.ofReal l * (∫⁻ z, ENNReal.ofReal (Fw ξ a z))
        + ENNReal.ofReal μ * (∫⁻ z, ENNReal.ofReal (Fw ξ b z))
      ≤ (∫⁻ z, ENNReal.ofReal l * ENNReal.ofReal (Fw ξ a z))
        + ∫⁻ z, ENNReal.ofReal μ * ENNReal.ofReal (Fw ξ b z) :=
        add_le_add (lintegral_const_mul_le _ _) (lintegral_const_mul_le _ _)
    _ ≤ ∫⁻ z, (ENNReal.ofReal l * ENNReal.ofReal (Fw ξ a z)
        + ENNReal.ofReal μ * ENNReal.ofReal (Fw ξ b z)) := le_lintegral_add _ _
    _ ≤ _ := by
      refine lintegral_mono fun z => ?_
      rw [← ENNReal.ofReal_mul hl, ← ENNReal.ofReal_mul hμ,
        ← ENNReal.ofReal_add (mul_nonneg hl (Fw_nonneg ξ ha z)) (mul_nonneg hμ (Fw_nonneg ξ hb z))]
      exact ENNReal.ofReal_le_ofReal (Fw_concave ξ hl hμ a b z)

lemma Ww_superadd (ξ : Fin m → ℂ) {a b : Fin m → ℝ} (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) :
    Ww ξ a + Ww ξ b ≤ Ww ξ (a + b) := by
  have h := Ww_concave ξ zero_le_one zero_le_one ha hb (w := a + b)
    (fun j => by simp)
  simpa using h

lemma nn_add {a b : Fin m → ℝ} (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) : ∀ j, 0 ≤ (a + b) j :=
  fun j => by simp only [Pi.add_apply]; exact add_nonneg (ha j) (hb j)

lemma single_nn (i : Fin m) {α : ℝ} (h : 0 ≤ α) : ∀ j, 0 ≤ (Pi.single i α : Fin m → ℝ) j := by
  intro j
  by_cases hj : j = i
  · subst hj; simp [h]
  · simp [hj]

lemma Ww_pair (ξ : Fin m → ℂ) (j k : Fin m) (α β : ℝ) :
    Ww ξ (Pi.single j α + Pi.single k β) = ∫⁻ z : ℂ, ENNReal.ofReal (α * ‖(z - ξ j)⁻¹‖
      + β * ‖(z - ξ k)⁻¹‖ - ‖(α : ℂ) * (z - ξ j)⁻¹ + (β : ℂ) * (z - ξ k)⁻¹‖) := by
  unfold Ww Fw
  simp only [linR_add, linC_add, linR_single, linC_single]

lemma pairle (hp : PairBound) (ξ : Fin m → ℂ) (j k : Fin m) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ENNReal.ofReal (Real.pi * (913 / 500) * (α * β / (α + β)) * ‖ξ j - ξ k‖)
      ≤ Ww ξ (Pi.single j α + Pi.single k β) :=
  (hp α β hα hβ (ξ j) (ξ k)).trans (Ww_pair ξ j k α β).ge

lemma X_nonneg (D : ℝ) (hD : 0 ≤ D) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    0 ≤ Real.pi * (913 / 500) * (α * β / (α + β)) * D :=
  mul_nonneg (mul_nonneg (by positivity) (div_nonneg (mul_nonneg hα hβ) (add_nonneg hα hβ))) hD

lemma three_measure (hp : PairBound) (ξ : Fin m → ℂ) (i1 i2 i3 : Fin m) (a1 a2 a3 : ℝ)
    (α12 β12 α13 β13 α23 β23 : ℝ) (h12 : 0 ≤ α12) (k12 : 0 ≤ β12) (h13 : 0 ≤ α13)
    (k13 : 0 ≤ β13) (h23 : 0 ≤ α23) (k23 : 0 ≤ β23)
    (hm1 : α12 + α13 ≤ a1) (hm2 : β12 + α23 ≤ a2) (hm3 : β13 + β23 ≤ a3) :
    ENNReal.ofReal (Real.pi * (913 / 500) * (α12 * β12 / (α12 + β12)) * ‖ξ i1 - ξ i2‖
      + Real.pi * (913 / 500) * (α13 * β13 / (α13 + β13)) * ‖ξ i1 - ξ i3‖
      + Real.pi * (913 / 500) * (α23 * β23 / (α23 + β23)) * ‖ξ i2 - ξ i3‖)
      ≤ Ww ξ (Pi.single i1 a1 + Pi.single i2 a2 + Pi.single i3 a3) := by
  have hw : (Pi.single i1 a1 + Pi.single i2 a2 + Pi.single i3 a3 : Fin m → ℝ) =
      (((Pi.single i1 α12 + Pi.single i2 β12) + (Pi.single i1 α13 + Pi.single i3 β13))
        + (Pi.single i2 α23 + Pi.single i3 β23))
      + (Pi.single i1 (a1 - (α12 + α13)) + Pi.single i2 (a2 - (β12 + α23))
        + Pi.single i3 (a3 - (β13 + β23))) := by
    simp only [Pi.single_sub, Pi.single_add]
    abel
  rw [hw, ENNReal.ofReal_add (add_nonneg (X_nonneg _ (norm_nonneg _) h12 k12)
      (X_nonneg _ (norm_nonneg _) h13 k13)) (X_nonneg _ (norm_nonneg _) h23 k23),
    ENNReal.ofReal_add (X_nonneg _ (norm_nonneg _) h12 k12) (X_nonneg _ (norm_nonneg _) h13 k13)]
  have n12 := nn_add (single_nn (m := m) i1 h12) (single_nn i2 k12)
  have n13 := nn_add (single_nn (m := m) i1 h13) (single_nn i3 k13)
  have n23 := nn_add (single_nn (m := m) i2 h23) (single_nn i3 k23)
  have nd := nn_add (nn_add (single_nn (m := m) i1 (show 0 ≤ a1 - (α12 + α13) by linarith))
    (single_nn i2 (show 0 ≤ a2 - (β12 + α23) by linarith)))
    (single_nn i3 (show 0 ≤ a3 - (β13 + β23) by linarith))
  refine le_trans ?_ (Ww_superadd ξ (nn_add (nn_add n12 n13) n23) nd)
  refine le_trans ?_ le_self_add
  refine le_trans ?_ (Ww_superadd ξ (nn_add n12 n13) n23)
  refine le_trans ?_ (add_le_add (Ww_superadd ξ n12 n13) le_rfl)
  exact add_le_add (add_le_add (pairle hp ξ i1 i2 h12 k12) (pairle hp ξ i1 i3 h13 k13))
    (pairle hp ξ i2 i3 h23 k23)

lemma mass_le (a p T T' : ℝ) (ha : 0 ≤ a) (hp : 0 ≤ p) (h : T + T' = 2 * a * p) :
    T / (2 * p) + T' / (2 * p) ≤ a := by
  rcases hp.eq_or_lt with h0 | h0
  · rw [← h0]; simp [ha]
  · rw [← add_div, div_le_iff₀ (by positivity)]
    linarith

lemma three_claim (hp : PairBound) (ξ : Fin m → ℂ) (i1 i2 i3 : Fin m) (a1 a2 a3 : ℝ)
    (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3)
    (hm : (a1 : ℂ) * ξ i1 + (a2 : ℂ) * ξ i2 + (a3 : ℂ) * ξ i3 = 0) :
    ENNReal.ofReal (Kc * (a1 * ‖ξ i1‖ + a2 * ‖ξ i2‖ + a3 * ‖ξ i3‖))
      ≤ Ww ξ (Pi.single i1 a1 + Pi.single i2 a2 + Pi.single i3 a3) := by
  have hc3 := cos_real a1 a2 a3 (ξ i1) (ξ i2) (ξ i3) hm
  have hc2 := cos_real a1 a3 a2 (ξ i1) (ξ i3) (ξ i2) (by linear_combination hm)
  have hc1 := cos_real a2 a3 a1 (ξ i2) (ξ i3) (ξ i1) (by linear_combination hm)
  obtain ⟨hR12, hR12'⟩ := re_bound (ξ i1) (ξ i2)
  obtain ⟨hR13, hR13'⟩ := re_bound (ξ i1) (ξ i3)
  obtain ⟨hR23, hR23'⟩ := re_bound (ξ i2) (ξ i3)
  have hp1 := norm_nonneg (ξ i1)
  have hp2 := norm_nonneg (ξ i2)
  have hp3 := norm_nonneg (ξ i3)
  have r1 : 0 ≤ a1 * ‖ξ i1‖ := mul_nonneg h1 hp1
  have r2 : 0 ≤ a2 * ‖ξ i2‖ := mul_nonneg h2 hp2
  have r3 : 0 ≤ a3 * ‖ξ i3‖ := mul_nonneg h3 hp3
  have t3 := tri_le _ _ _ _ _ _ r3 h1 h2 hp1 hp2 hR12' hc3
  have t2 := tri_le _ _ _ _ _ _ r2 h1 h3 hp1 hp3 hR13' hc2
  have t1 := tri_le _ _ _ _ _ _ r1 h2 h3 hp2 hp3 hR23' hc1
  have hreal := three_real a1 a2 a3 ‖ξ i1‖ ‖ξ i2‖ ‖ξ i3‖ ‖ξ i1 - ξ i2‖ ‖ξ i1 - ξ i3‖
    ‖ξ i2 - ξ i3‖ _ _ _ h1 h2 h3 hp1 hp2 hp3 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (dist_sq _ _) (dist_sq _ _) (dist_sq _ _) hR12 hR12' hR13 hR13' hR23 hR23' hc3 hc2 hc1
  have T3 : 0 ≤ a1 * ‖ξ i1‖ + a2 * ‖ξ i2‖ - a3 * ‖ξ i3‖ := by linarith
  have T2 : 0 ≤ a1 * ‖ξ i1‖ + a3 * ‖ξ i3‖ - a2 * ‖ξ i2‖ := by linarith
  have T1 : 0 ≤ a2 * ‖ξ i2‖ + a3 * ‖ξ i3‖ - a1 * ‖ξ i1‖ := by linarith
  have key := three_measure hp ξ i1 i2 i3 a1 a2 a3
    ((a1 * ‖ξ i1‖ + a2 * ‖ξ i2‖ - a3 * ‖ξ i3‖) / (2 * ‖ξ i1‖))
    ((a1 * ‖ξ i1‖ + a2 * ‖ξ i2‖ - a3 * ‖ξ i3‖) / (2 * ‖ξ i2‖))
    ((a1 * ‖ξ i1‖ + a3 * ‖ξ i3‖ - a2 * ‖ξ i2‖) / (2 * ‖ξ i1‖))
    ((a1 * ‖ξ i1‖ + a3 * ‖ξ i3‖ - a2 * ‖ξ i2‖) / (2 * ‖ξ i3‖))
    ((a2 * ‖ξ i2‖ + a3 * ‖ξ i3‖ - a1 * ‖ξ i1‖) / (2 * ‖ξ i2‖))
    ((a2 * ‖ξ i2‖ + a3 * ‖ξ i3‖ - a1 * ‖ξ i1‖) / (2 * ‖ξ i3‖))
    (div_nonneg T3 (by linarith)) (div_nonneg T3 (by linarith))
    (div_nonneg T2 (by linarith)) (div_nonneg T2 (by linarith))
    (div_nonneg T1 (by linarith)) (div_nonneg T1 (by linarith))
    (mass_le _ _ _ _ h1 hp1 (by ring)) (mass_le _ _ _ _ h2 hp2 (by ring))
    (mass_le _ _ _ _ h3 hp3 (by ring))
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) key
  unfold pt at hreal
  have hpi : 0 ≤ Real.pi * (913 / 1000) := by positivity
  have := mul_le_mul_of_nonneg_left hreal hpi
  unfold Kc
  linarith

/-! Base case: support of size at most three. -/

lemma claim_of_rep (hp : PairBound) (ξ : Fin m → ℂ) (w : Fin m → ℝ) (x y z : Fin m)
    (b1 b2 b3 : ℝ) (h1 : 0 ≤ b1) (h2 : 0 ≤ b2) (h3 : 0 ≤ b3)
    (hrep : w = Pi.single x b1 + Pi.single y b2 + Pi.single z b3) (hm : linC w ξ = 0) :
    Claim ξ w := by
  subst hrep
  rw [linC_add, linC_add, linC_single, linC_single, linC_single] at hm
  unfold Claim
  simp only [linR_add, linR_single]
  exact three_claim hp ξ x y z b1 b2 b3 h1 h2 h3 hm

lemma base (hp : PairBound) (ξ : Fin m → ℂ) (w : Fin m → ℝ) (h3 : (supp w).card ≤ 3)
    (hw : ∀ j, 0 ≤ w j) (hm : linC w ξ = 0) : Claim ξ w := by
  rcases (by omega : (supp w).card = 0 ∨ (supp w).card = 1 ∨ (supp w).card = 2 ∨
      (supp w).card = 3) with h | h | h | h
  · have h0 := Finset.card_eq_zero.mp h
    have hz : ∀ j, w j = 0 := by
      intro j
      by_contra hj
      have := mem_supp.mpr hj
      rw [h0] at this
      simp at this
    have : linR w (fun j => ‖ξ j‖) = 0 := by simp [linR, hz]
    unfold Claim
    rw [this, mul_zero, ENNReal.ofReal_zero]
    exact bot_le
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h
    have hs : ∀ j, w j ≠ 0 → j = x := fun j hj => by
      have := mem_supp.mpr hj
      rw [hx] at this
      simpa using this
    refine claim_of_rep hp ξ w x x x (w x) 0 0 (hw x) le_rfl le_rfl ?_ hm
    funext j
    simp only [Pi.add_apply, Pi.single_apply]
    by_cases hj : j = x
    · subst hj; simp
    · simp only [hj, if_false, add_zero]
      by_contra hne
      exact hj (hs j hne)
  · obtain ⟨x, y, hxy, hs0⟩ := Finset.card_eq_two.mp h
    have hs : ∀ j, w j ≠ 0 → j = x ∨ j = y := fun j hj => by
      have := mem_supp.mpr hj
      rw [hs0] at this
      simpa using this
    refine claim_of_rep hp ξ w x y y (w x) (w y) 0 (hw x) (hw y) le_rfl ?_ hm
    funext j
    simp only [Pi.add_apply, Pi.single_apply]
    by_cases hjx : j = x
    · subst hjx; simp [hxy]
    · by_cases hjy : j = y
      · subst hjy; simp [hjx]
      · simp only [hjx, hjy, if_false, add_zero]
        by_contra hne
        rcases hs j hne with h' | h'
        · exact hjx h'
        · exact hjy h'
  · obtain ⟨x, y, z, hxy, hxz, hyz, hs0⟩ := Finset.card_eq_three.mp h
    have hs : ∀ j, w j ≠ 0 → j = x ∨ j = y ∨ j = z := fun j hj => by
      have := mem_supp.mpr hj
      rw [hs0] at this
      simpa using this
    refine claim_of_rep hp ξ w x y z (w x) (w y) (w z) (hw x) (hw y) (hw z) ?_ hm
    funext j
    simp only [Pi.add_apply, Pi.single_apply]
    by_cases hjx : j = x
    · subst hjx; simp [hxy, hxz]
    · by_cases hjy : j = y
      · subst hjy; simp [hjx, hyz]
      · by_cases hjz : j = z
        · subst hjz; simp [hjx, hjy]
        · simp only [hjx, hjy, hjz, if_false, add_zero]
          by_contra hne
          rcases hs j hne with h' | h' | h'
          · exact hjx h'
          · exact hjy h'
          · exact hjz h'

/-! Reduction step. -/

lemma step (w c : Fin m → ℝ) (hw : ∀ j, 0 ≤ w j) (hsupp : ∀ j, w j = 0 → c j = 0)
    (hneg : ∃ j, c j < 0) :
    ∃ ε > 0, ∃ w' : Fin m → ℝ, (∀ j, w' j = w j + ε * c j) ∧ (∀ j, 0 ≤ w' j) ∧
      (supp w').card < (supp w).card := by
  have hN : (Finset.univ.filter (fun j => c j < 0)).Nonempty := by
    obtain ⟨j, hj⟩ := hneg
    exact ⟨j, by simp [hj]⟩
  obtain ⟨j0, hj0N, hmin⟩ := Finset.exists_min_image _ (fun j => w j / (-c j)) hN
  have hc0 : c j0 < 0 := by simpa using hj0N
  have hw0 : 0 < w j0 := lt_of_le_of_ne (hw j0) (fun h => by
    have := hsupp j0 h.symm
    linarith)
  have hεpos : 0 < w j0 / (-c j0) := div_pos hw0 (by linarith)
  refine ⟨w j0 / (-c j0), hεpos, fun j => w j + w j0 / (-c j0) * c j, fun j => rfl, ?_, ?_⟩
  · intro j
    by_cases hcj : c j < 0
    · have h1 := hmin j (by simp [hcj])
      have h' : w j0 / (-c j0) * (-c j) ≤ w j := (le_div_iff₀ (by linarith)).mp h1
      show 0 ≤ w j + w j0 / (-c j0) * c j
      linarith
    · push Not at hcj
      have := mul_nonneg hεpos.le hcj
      show 0 ≤ w j + w j0 / (-c j0) * c j
      linarith [hw j]
  · apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨j0, mem_supp.mpr hw0.ne', ?_⟩
      rw [mem_supp, not_not]
      have : w j0 / (-c j0) * c j0 = -w j0 := by
        rw [div_mul_eq_mul_div, div_eq_iff (neg_ne_zero.mpr hc0.ne)]
        ring
      show w j0 + w j0 / (-c j0) * c j0 = 0
      linarith
    · intro j hj
      rw [mem_supp] at hj ⊢
      intro h
      apply hj
      show w j + w j0 / (-c j0) * c j = 0
      rw [h, hsupp j h]
      ring

lemma reduce (ξ : Fin m → ℂ) (w c : Fin m → ℝ) (hw : ∀ j, 0 ≤ w j) (hm : linC w ξ = 0)
    (hsupp : ∀ j, w j = 0 → c j = 0) (hcm : linC c ξ = 0) (hneg : ∃ j, c j < 0)
    (hpos : ∃ j, 0 < c j)
    (ih : ∀ w' : Fin m → ℝ, (supp w').card < (supp w).card → (∀ j, 0 ≤ w' j) →
      linC w' ξ = 0 → Claim ξ w') : Claim ξ w := by
  obtain ⟨e1, he1, w1, hw1, hn1, hc1⟩ := step w c hw hsupp hneg
  obtain ⟨e2, he2, w2, hw2, hn2, hc2⟩ := step w (fun j => -c j) hw
    (fun j h => by simp [hsupp j h]) (by obtain ⟨j, hj⟩ := hpos; exact ⟨j, by linarith⟩)
  have hm1 : linC w1 ξ = 0 := by rw [linC_eq hw1, hm, hcm]; simp
  have hcm' : linC (fun j => -c j) ξ = 0 := by
    have : linC (fun j => -c j) ξ = -linC c ξ := by
      simp only [linC, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib]
    rw [this, hcm, neg_zero]
  have hm2 : linC w2 ξ = 0 := by rw [linC_eq hw2, hm, hcm']; simp
  have H1 := ih w1 hc1 hn1 hm1
  have H2 := ih w2 hc2 hn2 hm2
  have hsum : 0 < e1 + e2 := by linarith
  have hl : 0 ≤ e2 / (e1 + e2) := div_nonneg he2.le hsum.le
  have hμ : 0 ≤ e1 / (e1 + e2) := div_nonneg he1.le hsum.le
  have hcomb : ∀ j, w j = e2 / (e1 + e2) * w1 j + e1 / (e1 + e2) * w2 j := by
    intro j
    rw [hw1 j, hw2 j]
    field_simp
    ring
  have hM : linR w (fun j => ‖ξ j‖)
      = e2 / (e1 + e2) * linR w1 (fun j => ‖ξ j‖) + e1 / (e1 + e2) * linR w2 (fun j => ‖ξ j‖) := by
    rw [← linR_comb]
    congr 1
    exact funext hcomb
  have hM1 : 0 ≤ Kc * linR w1 (fun j => ‖ξ j‖) :=
    mul_nonneg (by unfold Kc; positivity) (linR_nonneg hn1 (fun j => norm_nonneg _))
  have hM2 : 0 ≤ Kc * linR w2 (fun j => ‖ξ j‖) :=
    mul_nonneg (by unfold Kc; positivity) (linR_nonneg hn2 (fun j => norm_nonneg _))
  unfold Claim at H1 H2 ⊢
  calc ENNReal.ofReal (Kc * linR w (fun j => ‖ξ j‖))
      = ENNReal.ofReal (e2 / (e1 + e2) * (Kc * linR w1 (fun j => ‖ξ j‖))
          + e1 / (e1 + e2) * (Kc * linR w2 (fun j => ‖ξ j‖))) := by
        rw [hM]; ring_nf
    _ = ENNReal.ofReal (e2 / (e1 + e2)) * ENNReal.ofReal (Kc * linR w1 (fun j => ‖ξ j‖))
          + ENNReal.ofReal (e1 / (e1 + e2)) * ENNReal.ofReal (Kc * linR w2 (fun j => ‖ξ j‖)) := by
        rw [ENNReal.ofReal_add (mul_nonneg hl hM1) (mul_nonneg hμ hM2),
          ENNReal.ofReal_mul hl, ENNReal.ofReal_mul hμ]
    _ ≤ ENNReal.ofReal (e2 / (e1 + e2)) * Ww ξ w1 + ENNReal.ofReal (e1 / (e1 + e2)) * Ww ξ w2 :=
        by gcongr
    _ ≤ Ww ξ w := Ww_concave ξ hl hμ hn1 hn2 hcomb

/-! Existence of a signed relation on a support of size at least four. -/

lemma exists_rel (ξ : Fin m → ℂ) (w : Fin m → ℝ) (h4 : 4 ≤ (supp w).card) :
    ∃ c : Fin m → ℝ, (∀ j, w j = 0 → c j = 0) ∧ linC c ξ = 0 ∧ ∑ j, c j = 0 ∧
      ∃ j, c j ≠ 0 := by
  classical
  by_cases hinj : Set.InjOn ξ (supp w)
  · have ht : ((supp w).image ξ).card = (supp w).card := Finset.card_image_of_injOn hinj
    have hfr : Module.finrank ℝ ℂ + 1 < ((supp w).image ξ).card := by
      rw [Complex.finrank_real_complex, ht]; omega
    obtain ⟨f, hf1, hf2, x, hx, hfx⟩ :=
      Module.exists_nontrivial_relation_sum_zero_of_finrank_succ_lt_card hfr
    refine ⟨fun j => if j ∈ supp w then f (ξ j) else 0, ?_, ?_, ?_, ?_⟩
    · intro j hj
      have : j ∉ supp w := fun h => (mem_supp.mp h) hj
      simp [this]
    · calc linC (fun j => if j ∈ supp w then f (ξ j) else 0) ξ
          = ∑ j ∈ supp w, (f (ξ j) : ℂ) * ξ j := by
            unfold linC
            rw [← Finset.sum_subset (Finset.subset_univ (supp w))]
            · exact Finset.sum_congr rfl (fun j hj => by simp [hj])
            · intro j _ hj
              simp [hj]
        _ = ∑ e ∈ (supp w).image ξ, (f e : ℂ) * e :=
            (Finset.sum_image (f := fun e => (f e : ℂ) * e) hinj).symm
        _ = ∑ e ∈ (supp w).image ξ, f e • e :=
            Finset.sum_congr rfl (fun e _ => Complex.real_smul.symm)
        _ = 0 := hf1
    · calc ∑ j, (if j ∈ supp w then f (ξ j) else 0)
          = ∑ j ∈ supp w, f (ξ j) := by
            rw [← Finset.sum_subset (Finset.subset_univ (supp w))]
            · exact Finset.sum_congr rfl (fun j hj => by simp [hj])
            · intro j _ hj
              simp [hj]
        _ = ∑ e ∈ (supp w).image ξ, f e := (Finset.sum_image hinj).symm
        _ = 0 := hf2
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨j, by simp [hj, hfx]⟩
  · unfold Set.InjOn at hinj
    push Not at hinj
    obtain ⟨a, ha, b, hb, hab, hne⟩ := hinj
    have ha' : w a ≠ 0 := mem_supp.mp ha
    have hb' : w b ≠ 0 := mem_supp.mp hb
    refine ⟨Pi.single a 1 + Pi.single b (-1), ?_, ?_, ?_, ?_⟩
    · intro j hj
      have hja : j ≠ a := fun h => ha' (h ▸ hj)
      have hjb : j ≠ b := fun h => hb' (h ▸ hj)
      simp [hja, hjb]
    · rw [linC_add, linC_single, linC_single, hab]
      push_cast
      ring
    · simp [Finset.sum_add_distrib]
    · exact ⟨a, by simp [hne]⟩

lemma signs (c : Fin m → ℝ) (hs : ∑ j, c j = 0) (hne : ∃ j, c j ≠ 0) :
    (∃ j, c j < 0) ∧ ∃ j, 0 < c j := by
  obtain ⟨j, hj⟩ := hne
  constructor
  · by_contra h
    push Not at h
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h i)).mp hs
    exact hj (this j (Finset.mem_univ j))
  · by_contra h
    push Not at h
    have := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => h i)).mp hs
    exact hj (this j (Finset.mem_univ j))

theorem claim_main (hp : PairBound) (ξ : Fin m → ℂ) :
    ∀ n : ℕ, ∀ w : Fin m → ℝ, (supp w).card ≤ n → (∀ j, 0 ≤ w j) → linC w ξ = 0 →
      Claim ξ w := by
  intro n
  induction n with
  | zero => intro w hc hw hm; exact base hp ξ w (by omega) hw hm
  | succ n ih =>
    intro w hc hw hm
    by_cases h3 : (supp w).card ≤ 3
    · exact base hp ξ w h3 hw hm
    · obtain ⟨c, hcs, hcm, hcsum, hcne⟩ := exists_rel ξ w (by omega)
      obtain ⟨hneg, hpos⟩ := signs c hcsum hcne
      exact reduce ξ w c hw hm hcs hcm hneg hpos
        (fun w' hlt hw' hm' => ih w' (by omega) hw' hm')

end

theorem central_abs (hp : PairBound) : CentralAbs := by
  intro m ξ hsum
  have h := claim_main hp ξ m (fun _ => 1)
    ((Finset.card_le_univ _).trans (by simp)) (fun _ => zero_le_one)
    (by simp [linC, hsum])
  simpa [Claim, Kc, linR, linC, Ww, Fw] using h

end Erdos114H3B



namespace Erdos114Radius
open Complex Polynomial Finset Metric MeasureTheory Real
open scoped ENNReal
noncomputable section
private def weightedRootDefect {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ) (z : ℂ) : ℝ :=
  (∑ i, w i * ‖(z - ξ i)⁻¹‖) - ‖∑ i, (w i : ℂ) * (z - ξ i)⁻¹‖

private def weightedRootEnergy {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / Real.pi) * ∫⁻ z : ℂ, ENNReal.ofReal (weightedRootDefect ξ w z)

private def indexWeights {m k : ℕ} (f : Fin k → Fin m) (w : Fin k → ℝ) (j : Fin m) : ℝ :=
  ∑ i, if j = f i then w i else 0

private theorem indexWeights_smul_sum {m k : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : Fin k → Fin m) (w : Fin k → ℝ) (v : Fin m → V) :
    (∑ j, indexWeights f w j • v j) = ∑ i, w i • v (f i) := by
  simp_rw [indexWeights, Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  simp

private theorem weightedRootEnergy_indexWeights {m k : ℕ} (ξ : Fin m → ℂ) (f : Fin k → Fin m)
    (w : Fin k → ℝ) : weightedRootEnergy ξ (indexWeights f w) = weightedRootEnergy (ξ ∘ f) w := by
  unfold weightedRootEnergy
  congr 1
  apply lintegral_congr
  intro z
  apply congrArg ENNReal.ofReal
  have hn := indexWeights_smul_sum f w (fun j => ‖(z - ξ j)⁻¹‖)
  have hc := indexWeights_smul_sum f w (fun j => (z - ξ j)⁻¹)
  simp only [smul_eq_mul, Complex.real_smul] at hn hc
  simp only [weightedRootDefect, hn, hc, Function.comp_apply]

private theorem weightedRootDefect_nonneg {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (z : ℂ) : 0 ≤ weightedRootDefect ξ w z := by
  unfold weightedRootDefect
  have h := norm_sum_le univ (fun i => (w i : ℂ) * (z - ξ i)⁻¹)
  have he : (∑ i, ‖(w i : ℂ) * (z - ξ i)⁻¹‖) = ∑ i, w i * ‖(z - ξ i)⁻¹‖ := by
    apply sum_congr rfl
    intro i _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i)]
  linarith

private theorem weightedRootEnergy_add {m : ℕ} (ξ : Fin m → ℂ) (w₁ w₂ : Fin m → ℝ)
    (hw₁ : ∀ i, 0 ≤ w₁ i) (hw₂ : ∀ i, 0 ≤ w₂ i) :
    weightedRootEnergy ξ w₁ + weightedRootEnergy ξ w₂ ≤
      weightedRootEnergy ξ (fun i => w₁ i + w₂ i) := by
  unfold weightedRootEnergy
  rw [← mul_add, ← lintegral_add_left']
  · gcongr with z
    rw [← ENNReal.ofReal_add (weightedRootDefect_nonneg ξ w₁ hw₁ z)
      (weightedRootDefect_nonneg ξ w₂ hw₂ z)]
    apply ENNReal.ofReal_le_ofReal
    unfold weightedRootDefect
    have htri := norm_add_le (∑ i, (w₁ i : ℂ) * (z - ξ i)⁻¹) (∑ i, (w₂ i : ℂ) * (z - ξ i)⁻¹)
    have h1 : (∑ i, (w₁ i + w₂ i) * ‖(z - ξ i)⁻¹‖) =
        (∑ i, w₁ i * ‖(z - ξ i)⁻¹‖) + (∑ i, w₂ i * ‖(z - ξ i)⁻¹‖) := by
      simp_rw [add_mul, sum_add_distrib]
    have h2 : (∑ i, ((w₁ i + w₂ i : ℝ) : ℂ) * (z - ξ i)⁻¹) =
        (∑ i, (w₁ i : ℂ) * (z - ξ i)⁻¹) + (∑ i, (w₂ i : ℂ) * (z - ξ i)⁻¹) := by
      simp_rw [Complex.ofReal_add, add_mul, sum_add_distrib]
    rw [h1, h2]
    linarith
  · apply Measurable.aemeasurable
    apply ENNReal.measurable_ofReal.comp
    unfold weightedRootDefect
    fun_prop

private theorem weightedRootEnergy_finset_sum {ι : Type*} {m : ℕ} (ξ : Fin m → ℂ)
    (s : Finset ι) (w : ι → Fin m → ℝ) (hw : ∀ j ∈ s, ∀ i, 0 ≤ w j i) :
    (∑ j ∈ s, weightedRootEnergy ξ (w j)) ≤ weightedRootEnergy ξ (fun i => ∑ j ∈ s, w j i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [weightedRootEnergy, weightedRootDefect]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    simp_rw [Finset.sum_insert hj]
    exact (add_le_add (le_refl (weightedRootEnergy ξ (w j)))
      (ih (fun k hk => hw k (Finset.mem_insert_of_mem hk)))).trans (weightedRootEnergy_add ξ _ _
        (hw j (Finset.mem_insert_self _ _))
        (fun i => Finset.sum_nonneg (fun k hk => hw k (Finset.mem_insert_of_mem hk) i)))

private theorem weightedRootEnergy_smul {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ)
    (c : ℝ) (hc : 0 ≤ c) :
    weightedRootEnergy ξ (fun i => c * w i) = ENNReal.ofReal c * weightedRootEnergy ξ w := by
  unfold weightedRootEnergy
  have he : ∀ z : ℂ, ENNReal.ofReal (weightedRootDefect ξ (fun i => c * w i) z) =
      ENNReal.ofReal c * ENNReal.ofReal (weightedRootDefect ξ w z) := by
    intro z
    rw [← ENNReal.ofReal_mul hc]
    congr 1
    unfold weightedRootDefect
    have h1 : (∑ i, c * w i * ‖(z - ξ i)⁻¹‖) = c * ∑ i, w i * ‖(z - ξ i)⁻¹‖ := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    have h2 : (∑ i, ((c * w i : ℝ) : ℂ) * (z - ξ i)⁻¹) = (c : ℂ) * ∑ i, (w i : ℂ) * (z - ξ i)⁻¹ := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by push_cast; ring
    rw [h1, h2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
    ring
  rw [lintegral_congr he, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  ring


private theorem weightedRootEnergy_translate {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ) (a : ℂ) :
    weightedRootEnergy (fun i => ξ i + a) w = weightedRootEnergy ξ w := by
  unfold weightedRootEnergy
  congr 1
  have hmp : MeasurePreserving (fun z : ℂ => z + a) volume volume :=
    MeasureTheory.measurePreserving_add_right volume a
  rw [← hmp.lintegral_comp_emb (Homeomorph.addRight a).measurableEmbedding]
  apply lintegral_congr
  intro z
  congr 1
  unfold weightedRootDefect
  have hsub (i : Fin m) : z + a - (ξ i + a) = z - ξ i := by ring
  simp only [hsub]

private theorem weightedRootEnergy_ones {m : ℕ} (ξ : Fin m → ℂ) :
    weightedRootEnergy ξ (fun _ => 1) =
      ENNReal.ofReal (1 / Real.pi) *
        ∫⁻ z : ℂ, ENNReal.ofReal ((∑ j, ‖(z - ξ j)⁻¹‖) - ‖∑ j, (z - ξ j)⁻¹‖) := by
  unfold weightedRootEnergy weightedRootDefect
  simp

private abbrev PairBoundProp : Prop :=
  ∀ (α β : ℝ), 0 ≤ α → 0 ≤ β → ∀ p q : ℂ,
    ENNReal.ofReal (Real.pi * (913 / 500) * (α * β / (α + β)) * ‖p - q‖) ≤
      ∫⁻ z : ℂ, ENNReal.ofReal (α * ‖(z - p)⁻¹‖ + β * ‖(z - q)⁻¹‖ -
        ‖(α : ℂ) * (z - p)⁻¹ + (β : ℂ) * (z - q)⁻¹‖)

private abbrev CentralAbsProp : Prop :=
  ∀ (m : ℕ) (ξ : Fin m → ℂ), ∑ i, ξ i = 0 →
    ENNReal.ofReal (Real.pi * (913 / 1000) * (433 / 500) * ∑ i, ‖ξ i‖) ≤
      ∫⁻ z : ℂ, ENNReal.ofReal ((∑ j, ‖(z - ξ j)⁻¹‖) - ‖∑ j, (z - ξ j)⁻¹‖)

private abbrev OrderedExcessProp : Prop :=
  ∀ m : ℕ, 5 ≤ m → ∀ ξ : Fin m → ℂ, ∑ i, ξ i = 0 →
    ∀ A : ℝ, 0 < A →
      ENNReal.ofReal (1 / Real.pi) *
        ∫⁻ z : ℂ, ENNReal.ofReal ((∑ j, ‖(z - ξ j)⁻¹‖) - ‖∑ j, (z - ξ j)⁻¹‖) ≤
        ENNReal.ofReal (913 / 500 * A) →
      (∑ i, max (‖ξ i‖ - (1000 / 433 * A + A) / ((m : ℝ) - 1)) 0) ≤
        A - (1000 / 433 * A + A) / ((m : ℝ) - 1)

private theorem pair_weightedRootEnergy (hpair : PairBoundProp) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (p q : ℂ) :
    ENNReal.ofReal ((913 / 500) * (a * b / (a + b)) * ‖p - q‖) ≤
      weightedRootEnergy ![p, q] ![a, b] := by
  have hp := hpair a b ha hb p q
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmul := mul_le_mul' (le_refl (ENNReal.ofReal (1 / Real.pi))) hp
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / Real.pi)] at hmul
  have hsimp : (1 / Real.pi) * (Real.pi * (913 / 500) * (a * b / (a + b)) * ‖p - q‖) =
      (913 / 500) * (a * b / (a + b)) * ‖p - q‖ := by
    field_simp [hpi.ne']
  rw [hsimp] at hmul
  refine hmul.trans_eq ?_
  unfold weightedRootEnergy
  congr 1
  apply lintegral_congr
  intro z
  unfold weightedRootDefect
  simp [Fin.sum_univ_two]

private theorem centered_root_sharp_radius (hpair : PairBoundProp) {m : ℕ} (hm : 2 ≤ m)
    (ξ : Fin m → ℂ) (hc : ∑ j, ξ j = 0) (i : Fin m) :
    ENNReal.ofReal ((913 / 500) * ‖ξ i‖) ≤ weightedRootEnergy ξ (fun _ => 1) := by
  classical
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hm_pos : (0 : ℝ) < m := by positivity
  let a : ℝ := 1 / ((m : ℝ) - 1)
  have ha : 0 < a := div_pos one_pos hm1_pos
  let f (j : Fin m) : Fin 2 → Fin m := ![i, j]
  let w : Fin 2 → ℝ := ![a, 1]
  let v (j : Fin m) : Fin m → ℝ := indexWeights (f j) w
  have hv (j : Fin m) (k : Fin m) : 0 ≤ v j k := by
    apply sum_nonneg
    intro r _
    split_ifs <;> fin_cases r <;> simp [w, ha.le]
  let s : Finset (Fin m) := univ.erase i
  have hscard : s.card = m - 1 := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  have hsum_v (k : Fin m) : (∑ j ∈ s, v j k) = 1 := by
    by_cases hki : k = i
    · subst k
      have hterm (j : Fin m) (hj : j ∈ s) : v j i = a := by
        have hji : i ≠ j := (mem_erase.mp hj).1.symm
        simp [v, f, w, indexWeights, Fin.sum_univ_two, hji]
      rw [sum_congr rfl hterm, sum_const, hscard, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ m),
        Nat.cast_one]
      dsimp [a]
      field_simp [hm1_pos.ne']
    · have hks : k ∈ s := mem_erase.mpr ⟨hki, mem_univ k⟩
      rw [sum_eq_single k]
      · simp [v, f, w, indexWeights, Fin.sum_univ_two, hki]
      · intro j hj hjk
        simp [v, f, w, indexWeights, Fin.sum_univ_two, hki, hjk.symm]
      · intro hnk; exact absurd hks hnk
  have hwhole : (∑ j ∈ s, weightedRootEnergy ξ (v j)) ≤ weightedRootEnergy ξ (fun _ => 1) := by
    have h := weightedRootEnergy_finset_sum ξ s v (fun j _ k => hv j k)
    simpa only [show (fun k => ∑ j ∈ s, v j k) = (fun _ => 1) from funext hsum_v] using h
  have hcoef : a * 1 / (a + 1) = 1 / (m : ℝ) := by
    dsimp [a]
    field_simp [hm1_pos.ne', hm_pos.ne'] <;> ring
  have hpair_j (j : Fin m) :
      ENNReal.ofReal ((913 / 500) * (1 / (m : ℝ)) * ‖ξ i - ξ j‖) ≤ weightedRootEnergy ξ (v j) := by
    have hp := pair_weightedRootEnergy hpair a 1 ha.le zero_le_one (ξ i) (ξ j)
    rw [hcoef] at hp
    have hf : ξ ∘ f j = ![ξ i, ξ j] := by funext r; fin_cases r <;> rfl
    simpa only [v, weightedRootEnergy_indexWeights, hf, w] using hp
  have hsum_dist : (m : ℝ) * ‖ξ i‖ ≤ ∑ j ∈ s, ‖ξ i - ξ j‖ := by
    have hid : (∑ j ∈ s, (ξ i - ξ j)) = (m : ℂ) * ξ i := by
      have h1 : (∑ j ∈ s, ξ j) = -ξ i := by
        have := add_sum_erase univ ξ (mem_univ i)
        rw [hc] at this
        exact eq_neg_of_add_eq_zero_right this
      rw [sum_sub_distrib, sum_const, hscard, nsmul_eq_mul, h1, Nat.cast_sub (by omega : 1 ≤ m),
        Nat.cast_one]
      ring
    have htri := norm_sum_le s (fun j => ξ i - ξ j)
    rw [hid, norm_mul, Complex.norm_natCast] at htri
    exact htri
  have hlow : ENNReal.ofReal ((913 / 500) * ‖ξ i‖) ≤
      ∑ j ∈ s, ENNReal.ofReal ((913 / 500) * (1 / (m : ℝ)) * ‖ξ i - ξ j‖) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity), ← mul_sum]
    apply ENNReal.ofReal_le_ofReal
    have hmul := mul_le_mul_of_nonneg_left hsum_dist (by positivity : 0 ≤ (913 / 500 : ℝ) * (1 / (m : ℝ)))
    have hsimp : (913 / 500 : ℝ) * (1 / (m : ℝ)) * ((m : ℝ) * ‖ξ i‖) = (913 / 500 : ℝ) * ‖ξ i‖ := by
      field_simp [hm_pos.ne']
    linarith
  exact hlow.trans ((sum_le_sum fun j _ => hpair_j j).trans hwhole)

private theorem peeled_pair_budget (hpair : PairBoundProp) {m : ℕ} (hm : 0 < m)
    (ξ : Fin (m + 1) → ℂ) (i : Fin (m + 1)) (b : ℝ) (hb : 0 ≤ b) (hb₁ : b ≤ 1) :
    ENNReal.ofReal ((913 / 500) * (b / (1 + (m : ℝ) * b)) * ∑ j : Fin m, ‖ξ i - ξ (i.succAbove j)‖) +
      ENNReal.ofReal (1 - b) * weightedRootEnergy (fun j => ξ (i.succAbove j)) (fun _ => 1) ≤
      weightedRootEnergy ξ (fun _ => 1) := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let a : ℝ := 1 / (m : ℝ)
  have ha : 0 < a := by positivity
  let f (j : Fin m) : Fin 2 → Fin (m + 1) := ![i, i.succAbove j]
  let w : Fin 2 → ℝ := ![a, b]
  let v (j : Fin m) : Fin (m + 1) → ℝ := indexWeights (f j) w
  let rest : Fin (m + 1) → ℝ := indexWeights i.succAbove (fun _ => 1 - b)
  have hv (j : Fin m) (k : Fin (m + 1)) : 0 ≤ v j k := by
    apply sum_nonneg
    intro r _
    split_ifs <;> fin_cases r <;> simp [w, ha.le, hb]
  have hrest (k : Fin (m + 1)) : 0 ≤ rest k := by
    apply sum_nonneg
    intro r _
    split_ifs <;> linarith
  have hsum (k : Fin (m + 1)) : (∑ j, v j k) + rest k = 1 := by
    induction k using Fin.succAboveCases i with
    | x =>
      simpa [v, f, w, rest, indexWeights, Fin.sum_univ_two, Fin.ne_succAbove, a, hm'.ne']
    | p j =>
      simp [v, f, w, rest, indexWeights, Fin.sum_univ_two, Fin.succAbove_ne, Fin.succAbove_right_inj]
  have hcomb : (fun k => (∑ j, v j k) + rest k) = fun _ => 1 := funext hsum
  have hwhole := weightedRootEnergy_add ξ (fun k => ∑ j, v j k) rest
    (fun k => sum_nonneg (fun j _ => hv j k)) hrest
  rw [hcomb] at hwhole
  have hpieces := weightedRootEnergy_finset_sum ξ univ v (fun j _ k => hv j k)
  have hres : weightedRootEnergy ξ rest =
      ENNReal.ofReal (1 - b) * weightedRootEnergy (fun j => ξ (i.succAbove j)) (fun _ => 1) := by
    rw [show rest = indexWeights i.succAbove (fun _ => (1 - b) * 1) by simp [rest],
      weightedRootEnergy_indexWeights, weightedRootEnergy_smul _ _ _ (sub_nonneg.mpr hb₁)]
    rfl
  let c := (913 / 500 : ℝ) * (b / (1 + (m : ℝ) * b))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hpair_j (j : Fin m) :
      ENNReal.ofReal (c * ‖ξ i - ξ (i.succAbove j)‖) ≤ weightedRootEnergy ξ (v j) := by
    have hp := pair_weightedRootEnergy hpair a b ha.le hb (ξ i) (ξ (i.succAbove j))
    have hcoef : a * b / (a + b) = b / (1 + (m : ℝ) * b) := by
      dsimp only [a]
      field_simp [hm'.ne', (add_pos_of_pos_of_nonneg ha hb).ne',
        (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) (mul_nonneg hm'.le hb)).ne'] <;> ring
    rw [hcoef] at hp
    have hf : ξ ∘ f j = ![ξ i, ξ (i.succAbove j)] := by funext k; fin_cases k <;> rfl
    simpa only [v, weightedRootEnergy_indexWeights, hf, w, c] using hp
  rw [← hres]
  apply le_trans _ ((add_le_add hpieces (le_refl (weightedRootEnergy ξ rest))).trans hwhole)
  apply add_le_add _ (le_refl (weightedRootEnergy ξ rest))
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg hc (norm_nonneg _))]
  exact sum_le_sum (fun j _ => hpair_j j)

private theorem centered_peeled_root_energy (hpair : PairBoundProp) {m : ℕ} (hm : 0 < m)
    (ξ : Fin (m + 1) → ℂ) (hc : ∑ j, ξ j = 0) (i : Fin (m + 1)) (A l b s : ℝ)
    (hA : 0 < A) (hx : l * A ≤ ‖ξ i‖) (hb : 0 ≤ b) (hb₁ : b < 1) (hs : 0 ≤ s)
    (hnum : 1 ≤ ((m : ℝ) + 1) * (b / (1 + (m : ℝ) * b)) * l + (1 - b) * s)
    (hU : weightedRootEnergy ξ (fun _ => 1) ≤ ENNReal.ofReal ((913 / 500) * A)) :
    weightedRootEnergy (fun j => ξ (i.succAbove j) + ξ i / (m : ℂ)) (fun _ => 1) ≤
      ENNReal.ofReal ((913 / 500) * (s * A)) := by
  let y (j : Fin m) := ξ (i.succAbove j)
  let U := weightedRootEnergy y (fun _ => 1)
  let k := b / (1 + (m : ℝ) * b)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hC : (0 : ℝ) < 913 / 500 := by norm_num
  have hbpos := sub_pos.mpr hb₁
  have hp := (peeled_pair_budget hpair hm ξ i b hb hb₁.le).trans hU
  change ENNReal.ofReal ((913 / 500) * k * (∑ j, ‖ξ i - y j‖)) +
    ENNReal.ofReal (1 - b) * U ≤ _ at hp
  have hfin : U ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hbpos)), add_top] at hp
    exact ENNReal.ofReal_ne_top (top_unique hp)
  have hp' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hp
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hbpos.le, ENNReal.toReal_ofReal (mul_nonneg hC.le hA.le),
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hC.le hk) (sum_nonneg (fun j _ => norm_nonneg _)))] at hp'
  have hsum : (∑ j, y j) = -ξ i := by
    rw [Fin.sum_univ_succAbove ξ i] at hc
    exact eq_neg_of_add_eq_zero_right hc
  have hid : (∑ j, (ξ i - y j)) = ((m : ℂ) + 1) * ξ i := by
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hsum]
    ring
  have hdist := norm_sum_le univ (fun j => ξ i - y j)
  rw [hid, norm_mul, show (m : ℂ) + 1 = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) + 1)] at hdist
  have hdist' := (mul_le_mul_of_nonneg_left hx (show 0 ≤ (m : ℝ) + 1 by positivity)).trans hdist
  have hlow := mul_le_mul_of_nonneg_left hdist' (mul_nonneg hC.le hk)
  have hnumeric := mul_le_mul_of_nonneg_right hnum (mul_nonneg hC.le hA.le)
  have hU' : U.toReal ≤ (913 / 500) * (s * A) := by
    apply (mul_le_mul_iff_right₀ hbpos).mp
    dsimp only [k] at hlow hp' hnumeric ⊢
    nlinarith only [hp', hlow, hnumeric]
  rw [weightedRootEnergy_translate]
  change U ≤ _
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal hU'

private theorem peeled_total_radius (hcent : CentralAbsProp) {m : ℕ} (ξ : Fin m → ℂ) (A : ℝ) (hA : 0 < A)
    (hc : ∑ i, ξ i = 0)
    (hU : weightedRootEnergy ξ (fun _ => 1) ≤ ENNReal.ofReal ((913 / 500) * A)) :
    (∑ i, ‖ξ i‖) ≤ (1000 / 433) * A := by
  have h1 := hcent m ξ hc
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2 := mul_le_mul' (le_refl (ENNReal.ofReal (1 / Real.pi))) h1
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / Real.pi)] at h2
  rw [weightedRootEnergy_ones] at hU
  have h3 := h2.trans hU
  have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (913 / 500 : ℝ) * A)).mp h3
  have hsimp : (1 / Real.pi) * (Real.pi * (913 / 1000) * (433 / 500) * ∑ i, ‖ξ i‖) =
      (913 / 500) * (433 / 1000) * ∑ i, ‖ξ i‖ := by
    field_simp [hpi.ne'] <;> ring
  rw [hsimp] at h4
  linarith


private theorem normEnergy {m : ℕ} (ξ : Fin m → ℂ) :
    weightedRootEnergy ξ (fun _ => 1) =
      (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal
        ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖) := by
  rw [weightedRootEnergy_ones, one_div, ENNReal.ofReal_inv_of_pos Real.pi_pos]
  simp only [one_div]
end
end Erdos114Radius

open Erdos114Radius MeasureTheory Finset
open scoped ENNReal
theorem solution : DerivativeRadius.OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro m ξ hm hc i
  rw [← normEnergy]
  exact centered_root_sharp_radius Erdos114H2Proof.pair_bound hm ξ hc i

end CenteredRootLowerBound

-- 上側はCroftonの公式とRolleの比較、単位円板での積分評価を組み合わせる。
-- 下側は重心が0の根に対する積分評価を使い、半径と積分を同時に抑える。
theorem radiusAndIntegralBound : _root_.OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  exact DerivativeRadius.OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.main
    (DerivativeRadius.OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.main
      (DerivativeRadius.OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.main CroftonDeficit.solution RolleComparison.solution)
      (DerivativeRadius.OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.main DiskScaling.solution
        (DerivativeRadius.OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.main RotatingLevelCurves.solution SamplingBias.solution)))
    CenteredRootLowerBound.solution
end DerivativeRadius

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 :=
  DerivativeRadius.radiusAndIntegralBound
