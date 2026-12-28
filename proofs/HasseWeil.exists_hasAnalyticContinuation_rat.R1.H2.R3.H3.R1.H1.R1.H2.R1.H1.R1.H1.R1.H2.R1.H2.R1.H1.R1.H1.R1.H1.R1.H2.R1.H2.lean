import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @drdedge
namespace RealVertical

open MeasureTheory UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup Function.Periodic
open Ideal (absNorm span)
open scoped Classical ModularForm MatrixGroups NumberField

def Input2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
  ∀ (e f : K →+* ℝ), e ≠ f →
  ∀ (N : ℕ) (ψ : Ideal (𝓞 K) →* ℂ),
    (1 < N ∧ 3 ∣ N ∧
      (∀ I, ψ I = 0 ↔ ¬ (absNorm I).Coprime N) ∧
      (∃ m : ℕ, 0 < m ∧ ∀ I, ψ I = 0 ∨ ψ I ^ m = 1) ∧
      (∀ x : 𝓞 K, x ≠ 0 → (N : 𝓞 K) ∣ x - 1 →
        ψ (span {x}) = if e (x : K) < 0 then -1 else 1) ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ N →
        let D := span {(p : 𝓞 K)}
        let d := if p % 3 = 1 then (1 : ℂ) else -1
        (D.IsPrime ∧ ψ D = -d) ∨
        (ψ D = d ∧ ∃ A B : Ideal (𝓞 K), A ≠ B ∧ absNorm A = p ∧ absNorm B = p ∧ A*B = D))) →
    let k := fun a b s : ℝ => (a + b/s^2) * Real.exp (-Real.pi * ((a*s)^2 + (b/s)^2))
    let T := fun (J : Ideal (𝓞 K)) (s : ℝ) (z : ℍ) => ∑' x : J,
      let p := e (x.1 : K)
      let r := f (x.1 : K)
      let t := Real.sqrt (z.im / absNorm J)
      let P := fun b : ℝ => qParam 1 (z.re * p * b / absNorm J) * k (t*p) (t*b) s
      ψ (span {x.1}) * (if p < 0 then -1 else 1) * (P r + P (-r))
    ∃ M : ℕ, 0 < M ∧ 3 ∣ M ∧
      ∀ γ ∈ Gamma0 M, ∀ z : ℍ, z.re = -(γ 1 1 : ℝ) / (γ 1 0 : ℝ) →
      ∀ J : Ideal (𝓞 K), J ≠ ⊥ → (absNorm J).Coprime N → ∀ s : ℝ, 0 < s →
        T J s (γ • z) = (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) * denom γ z * T J s z

end RealVertical
namespace RealTransform

open MeasureTheory UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup Function.Periodic
open Ideal (absNorm span)
open scoped Classical ModularForm MatrixGroups NumberField

def Input1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
  ∀ (e f : K →+* ℝ), e ≠ f →
  ∀ (N : ℕ) (ψ : Ideal (𝓞 K) →* ℂ),
    (1 < N ∧ 3 ∣ N ∧
      (∀ I, ψ I = 0 ↔ ¬ (absNorm I).Coprime N) ∧
      (∃ m : ℕ, 0 < m ∧ ∀ I, ψ I = 0 ∨ ψ I ^ m = 1) ∧
      (∀ x : 𝓞 K, x ≠ 0 → (N : 𝓞 K) ∣ x - 1 →
        ψ (span {x}) = if e (x : K) < 0 then -1 else 1) ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ N →
        let D := span {(p : 𝓞 K)}
        let d := if p % 3 = 1 then (1 : ℂ) else -1
        (D.IsPrime ∧ ψ D = -d) ∨
        (ψ D = d ∧ ∃ A B : Ideal (𝓞 K), A ≠ B ∧ absNorm A = p ∧ absNorm B = p ∧ A*B = D))) →
  ∃ M : ℕ, 0 < M ∧ 3 ∣ M ∧ ∀ J : Ideal (𝓞 K), J ≠ ⊥ → (absNorm J).Coprime N →
  ∃ h : (ℤ × ℤ) ≃+ J,
  let p := fun i => e ((h i).1 : K)
  let r := fun i => f ((h i).1 : K)
  let B := fun i j => r i * p j - p i * r j
  let D := |B (1,0) (0,1)|
  let A := fun (a : ℝ) i => ψ (span {(h i).1}) * (if p i < 0 then -1 else 1) *
    qParam 1 (a * p i * r i / absNorm J)
  0 < D ∧ (∀ i, ∃ n : ℤ, p i * r i / absNorm J = n) ∧
  ∀ γ ∈ Gamma0 M, γ 1 0 ≠ 0 →
  let c := (γ 1 0).natAbs
  let d := γ 1 1
  let L := D / absNorm J
  ∃ m : ℤ × ℤ → ℤ × ℤ, Function.Injective m ∧
  (∀ i, p (m i) = L * p i ∧ r (m i) = -(L * r i)) ∧
  ∀ b : ℝ, b ^ 2 = 1 →
  let W := A (b * ((γ 0 0 : ℝ) / γ 1 0))
  let G := fun j => ∑ i ∈ Finset.range c ×ˢ Finset.range c,
    W (i.1, i.2) * qParam 1 (B (i.1, i.2) j / (D * c))
  (∀ i j, W (i + c • j) = W i) ∧
  (∀ i, G (m i) = -(b : ℂ) * γ 1 0 * L * (if (d : ZMod 3) = 1 then 1 else -1) *
    A (b * (-(d : ℝ) / γ 1 0)) i) ∧
  ∀ j, j ∉ Set.range m → G j = 0

def Input2 : Prop :=
  ∀ p r : ℤ × ℤ → ℝ, (∀ i j, p (i + j) = p i + p j ∧ r (i + j) = r i + r j) →
  let B := fun i j => r i * p j - p i * r j
  let D := |B (1,0) (0,1)|
  0 < D → ∀ (c : ℕ), 0 < c → ∀ W : ℝ → ℤ × ℤ → ℂ,
  (∀ b : ℝ, b ^ 2 = 1 → ∀ i j, W b (i + c • j) = W b i) →
  ∀ u s : ℝ, 0 < u → 0 < s →
  let k := fun x y : ℝ => (x + y/s^2) * Real.exp (-Real.pi * ((x*s)^2 + (y/s)^2))
  let F := fun b a d : ℝ => ∫ x : ℝ × ℝ,
    qParam 1 ((-(x.1 * d + x.2 * a) : ℝ)) * k x.1 (b * x.2)
  let G := fun b j => ∑ i ∈ Finset.range c ×ˢ Finset.range c,
    W b (i.1, i.2) * qParam 1 ((B (i.1, i.2) j / (D * c) : ℝ) : ℂ)
  let v := D * c * u
  let P := fun b j => G b j * F b (p j / v) (-(r j / v))
  (∑' i, (W 1 i * k (u * p i) (u * r i) + W (-1) i * k (u * p i) (-(u * r i)))) =
    ((1 / ((c * u)^2 * D) : ℝ) : ℂ) * ∑' j, (P 1 j + P (-1) j)

def Input3 : Prop :=
  ∀ s : ℝ, 0 < s →
  let k := fun x y : ℝ => (x + y/s^2) * Real.exp (-Real.pi * ((x*s)^2 + (y/s)^2))
  ∀ b a d : ℝ, b ^ 2 = 1 →
    (∫ x : ℝ × ℝ, qParam 1 ((-(x.1 * d + x.2 * a) : ℝ)) * k x.1 (b * x.2)) =
      -Complex.I * b * k a (b * d)

def Input4 : Prop :=
  ∀ (γ : SL(2, ℤ)) (z : ℍ), z.re = -(γ 1 1 : ℝ) / (γ 1 0 : ℝ) →
  (γ 1 0 = 0 → (γ • z).im = z.im ∧ (∃ n : ℤ, (γ • z).re = z.re + n) ∧
    (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) * denom γ z = 1) ∧
  (γ 1 0 ≠ 0 → (γ • z).re = (γ 0 0 : ℝ) / γ 1 0 ∧
    ∀ n D : ℝ, 0 < n → 0 < D →
    let c : ℝ := (γ 1 0).natAbs
    let u := Real.sqrt ((γ • z).im / n)
    (D / n) / (D * c * u) = Real.sqrt (z.im / n) ∧
    ((1 / ((c * u)^2 * D) : ℝ) : ℂ) * γ 1 0 * (D / n : ℝ) * Complex.I = denom γ z)

private lemma translate_phase (p r : ℝ) (n : ℕ) (a : ℝ) (m : ℤ)
    (hn : ∃ k : ℤ, p * r / n = k) :
    qParam 1 (((a + m) * p * r / n : ℝ) : ℂ) = qParam 1 ((a * p * r / n : ℝ) : ℂ) := by
  obtain ⟨k,hk⟩ := hn
  have h : (a + m) * p * r / n = a * p * r / n + ((m * k : ℤ) : ℝ) := by
    rw [Int.cast_mul, ← hk]
    ring
  rw [h]
  simp only [qParam, Complex.ofReal_one, div_one, Complex.ofReal_add, Complex.ofReal_intCast]
  rw [mul_add, mul_comm _ ((m * k : ℤ) : ℂ)]
  exact Complex.exp_periodic.int_mul (m*k) _

private lemma separate (a p r t : ℝ) (n : ℕ) (χ : ℂ) (k : ℝ → ℝ → ℝ) :
    χ * (qParam 1 (a*p*r/n) * k (t*p) (t*r) +
      qParam 1 (a*p*(-r)/n) * k (t*p) (t*(-r))) =
    χ * qParam 1 ((1*a)*p*r/n) * k (t*p) (t*r) +
      χ * qParam 1 (((-1)*a)*p*r/n) * k (t*p) (-(t*r)) := by
  simp only [one_mul, neg_one_mul, mul_neg, neg_mul, neg_div, Complex.ofReal_neg,
    mul_add, mul_assoc]

private lemma signs (C b c L eps A k : ℂ) (hb : b ^ 2 = 1) :
    C * ((-b * c * L * eps * A) * (-Complex.I * b * k)) =
      eps * (C * c * L * Complex.I) * (A * k) := by
  calc
    _ = b ^ 2 * (eps * (C * c * L * Complex.I) * (A * k)) := by ring
    _ = _ := by rw [hb, one_mul]

set_option maxHeartbeats 2450000 in
theorem combine : Input1 → Input2 → Input3 → Input4 → RealVertical.Input2 := by
  intro finite poisson fourier geometry K _ _ hK e f hef N ψ h k T
  obtain ⟨M,hM,hM3,hJ⟩ := finite K hK e f hef N ψ h
  refine ⟨M,hM,hM3,?_⟩
  intro γ hγ z hline J hne hcop s hs
  obtain ⟨u,hD,hq,hg⟩ := hJ J hne hcop
  let p := fun i => e ((u i).1 : K)
  let r := fun i => f ((u i).1 : K)
  let B := fun i j => r i * p j - p i * r j
  let D := |B (1,0) (0,1)|
  let χ := fun i => ψ (span {(u i).1}) * (if p i < 0 then -1 else 1)
  let A := fun (a : ℝ) i => χ i * qParam 1 (a * p i * r i / absNorm J)
  let t := fun w : ℍ => Real.sqrt (w.im / absNorm J)
  let κ := fun a b => k a b s
  let H := fun (w : ℍ) i =>
    A (1 * w.re) i * κ (t w * p i) (t w * r i) +
      A ((-1) * w.re) i * κ (t w * p i) (-(t w * r i))
  have rep (w : ℍ) : T J s w = ∑' i, H w i := by
    unfold T
    rw [← u.toEquiv.tsum_eq]
    apply tsum_congr
    intro i
    simpa only [H,A,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_one] using!
      separate w.re (p i) (r i) (t w) (absNorm J) (χ i) κ
  rw [rep,rep]
  obtain ⟨tr,frac⟩ := geometry γ z hline
  by_cases hzero : γ 1 0 = 0
  · obtain ⟨hi,⟨n,hr⟩,hc⟩ := tr hzero
    rw [hc,one_mul]
    apply tsum_congr
    intro i
    have ht : t (γ • z) = t z := by unfold t; rw [hi]
    have hp (a : ℝ) (m : ℤ) : A (a + m) i = A a i := by
      unfold A
      simpa only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_mul] using
        congrArg (χ i * ·) (translate_phase (p i) (r i) _ a m (hq i))
    have hn : (-1 : ℝ) * (z.re + n) = -1 * z.re + ((-n : ℤ) : ℝ) := by
      push_cast
      ring
    unfold H
    rw [ht,hr,one_mul,one_mul,hn,hp _ n,hp _ (-n)]
  have hn : 0 < (absNorm J : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h => hne (Ideal.absNorm_eq_zero_iff.mp h))
  have hadd (i j : ℤ × ℤ) : p (i + j) = p i + p j ∧ r (i + j) = r i + r j := by
    unfold p r
    rw [map_add]
    exact ⟨map_add e ((u i).1 : K) ((u j).1 : K), map_add f ((u i).1 : K) ((u j).1 : K)⟩
  let c := (γ 1 0).natAbs
  let eps := if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1
  let L := D / absNorm J
  let a := t (γ • z)
  let v := D * c * a
  let C := ((1 / ((c * a)^2 * D) : ℝ) : ℂ)
  have hc : 0 < c := Int.natAbs_pos.mpr hzero
  have ha : 0 < a := Real.sqrt_pos.mpr (div_pos (γ • z).im_pos hn)
  let W := fun (b : ℝ) => A (b * (γ • z).re)
  let G := fun b j => ∑ i ∈ Finset.range c ×ˢ Finset.range c,
    W b (i.1, i.2) * qParam 1 ((B (i.1, i.2) j / (D * c) : ℝ) : ℂ)
  let F := fun b x y : ℝ => ∫ w : ℝ × ℝ,
    qParam 1 ((-(w.1 * y + w.2 * x) : ℝ) : ℂ) * κ w.1 (b * w.2)
  let P := fun b j => G b j * F b (p j / v) (-(r j / v))
  let R := fun j => P 1 j + P (-1) j
  obtain ⟨hre,hgeom⟩ := frac hzero
  have hv : L / v = t z := (hgeom _ _ hn hD).1
  have hden : C * γ 1 0 * L * Complex.I = denom γ z := (hgeom _ _ hn hD).2
  obtain ⟨m,hm,hcoord,hgauss⟩ := hg γ hγ hzero
  have hG (b : ℝ) (hb : b ^ 2 = 1) :
      (∀ i j, W b (i + c • j) = W b i) ∧
      (∀ i, G b (m i) = -(b : ℂ) * γ 1 0 * L * eps * A (b * z.re) i) ∧
      ∀ j, j ∉ Set.range m → G b j = 0 := by
    dsimp only [G,W]
    rw [hre,hline]
    simpa only [A, L, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast] using! hgauss b hb
  have hsup : Function.support R ⊆ Set.range m := by
    intro j hj
    by_contra hj'
    apply hj
    dsimp only [R,P]
    rw [(hG 1 (by norm_num)).2.2 j hj', (hG (-1) (by norm_num)).2.2 j hj',
      zero_mul, zero_mul, add_zero]
  have hP (b : ℝ) (hb : b ^ 2 = 1) (i : ℤ × ℤ) :
      C * P b (m i) = eps * denom γ z * (A (b * z.re) i * κ (t z * p i) (b * (t z * r i))) := by
    have hx : p (m i) / v = t z * p i := by
      have hpi : p (m i) = L * p i := (hcoord i).1
      rw [hpi, ← hv]
      ring
    have hy : -(r (m i) / v) = t z * r i := by
      have hri : r (m i) = -(L * r i) := (hcoord i).2
      rw [hri, ← hv]
      ring
    have hf : F b (t z * p i) (t z * r i) =
        -Complex.I * b * κ (t z * p i) (b * (t z * r i)) :=
      fourier s hs b _ _ hb
    unfold P
    rw [(hG b hb).2.1, hx,hy,hf,← hden]
    exact signs C b (γ 1 0) L eps _ _ (by exact_mod_cast hb)
  calc
    _ = C * ∑' j, R j := poisson p r hadd hD c hc W (fun b hb => (hG b hb).1) a s ha hs
    _ = C * ∑' i, R (m i) := congrArg (C * ·) (hm.tsum_eq hsup).symm
    _ = _ := by
      rw [← tsum_mul_left, ← tsum_mul_left]
      apply tsum_congr
      intro i
      dsimp only [R,H]
      rw [mul_add, hP 1 (by norm_num), hP (-1) (by norm_num)]
      simp only [eps, mul_add, one_mul, neg_one_mul]

open MeasureTheory Function.Periodic Filter Asymptotics
open scoped FourierTransform

noncomputable section

namespace SplitMoment

private noncomputable def g (t x : ℝ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * (x : ℂ)^2 + (-2 * (Real.pi : ℂ) * Complex.I * t) * x)

private noncomputable def m (t x : ℝ) : ℂ := (x : ℂ) * g t x

private noncomputable def G (t : ℝ) : ℂ := Real.exp (-Real.pi * t^2)

private lemma zero_moment (t : ℝ) : (∫ x : ℝ, g t x) = G t := by
  have hπ : 0 < (Real.pi : ℂ).re := Real.pi_pos
  have hn : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h := fourierIntegral_gaussian hπ (-2 * (Real.pi : ℂ) * (t : ℂ))
  calc
    _ = ∫ x : ℝ, Complex.exp (Complex.I * (-2 * (Real.pi : ℂ) * (t : ℂ)) * x) *
        Complex.exp (-(Real.pi : ℂ) * (x : ℂ)^2) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [g, ← Complex.exp_add]
      congr 1
      ring
    _ = _ := by
      rw [h, div_self hn, Complex.one_cpow, one_mul, G, Complex.ofReal_exp]
      congr 1
      push_cast
      field_simp <;> ring

private lemma integrable_g (t : ℝ) : Integrable (g t) := by
  have hπ : 0 < (Real.pi : ℂ).re := Real.pi_pos
  simpa only [g, add_zero] using!
    integrable_cexp_quadratic hπ (-2 * (Real.pi : ℂ) * Complex.I * t) 0

private lemma integrable_m (t : ℝ) : Integrable (m t) := by
  have hπ : 0 < (Real.pi : ℂ).re := Real.pi_pos
  have hc : Continuous (m t) := by unfold m g; fun_prop
  refine (integrable_mul_cexp_neg_mul_sq hπ).norm.mono' hc.aestronglyMeasurable ?_
  filter_upwards with x
  have hunit : ‖Complex.exp ((-2 * (Real.pi : ℂ) * Complex.I * t) * x)‖ = 1 := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re, Complex.mul_im]
  simp only [m, g, Complex.exp_add, norm_mul, hunit, mul_one, le_refl]

private lemma first_moment (t : ℝ) :
    (∫ x : ℝ, m t x) = -Complex.I * t * G t := by
  let a : ℂ := -2 * (Real.pi : ℂ)
  let b : ℂ := a * Complex.I * t
  have ha : a ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hd (z : ℂ) :
      HasDerivAt (fun x : ℂ => Complex.exp (-(Real.pi : ℂ) * x^2 + b*x))
        (a * (z * Complex.exp (-(Real.pi : ℂ) * z^2 + b*z)) +
          b * Complex.exp (-(Real.pi : ℂ) * z^2 + b*z)) z := by
    convert! (((hasDerivAt_pow 2 z).const_mul (-(Real.pi : ℂ))).add
      ((hasDerivAt_id' z).const_mul b)).cexp using 1
    dsimp only [a]
    norm_num <;> ring
  have hd' (x : ℝ) : HasDerivAt (g t) (a * m t x + b * g t x) x :=
    (hd x).comp_ofReal
  have hi := (integrable_m t).const_mul a
  have hj := (integrable_g t).const_mul b
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hd' (hi.add hj) (integrable_g t)
  rw [integral_add hi hj, integral_const_mul, integral_const_mul, zero_moment] at h
  apply mul_left_cancel₀ ha
  rw [eq_neg_of_add_eq_zero_left h]
  dsimp only [b]
  ring

private lemma integral_pair (t u s b : ℝ) (hs : 0 < s) :
    (∫ z : ℝ × ℝ, (s : ℂ)⁻¹ *
      (m t (s * z.1) * g u (s⁻¹ * z.2) + (b : ℂ) * (g t (s * z.1) * m u (s⁻¹ * z.2))) ∂volume.prod volume) =
    (s : ℂ)⁻¹ * ((-Complex.I * t * G t) * G u +
      (b : ℂ) * (G t * (-Complex.I * u * G u))) := by
  have h1 := ((integrable_m t).comp_mul_left' hs.ne').mul_prod
    ((integrable_g u).comp_mul_left' (inv_ne_zero hs.ne'))
  have h2 := (((integrable_g t).comp_mul_left' hs.ne').mul_prod
    ((integrable_m u).comp_mul_left' (inv_ne_zero hs.ne'))).const_mul (b : ℂ)
  rw [integral_const_mul, integral_add h1 h2, integral_const_mul,
    integral_prod_mul (fun x : ℝ => m t (s*x)) (fun y : ℝ => g u (s⁻¹*y)),
    integral_prod_mul (fun x : ℝ => g t (s*x)) (fun y : ℝ => m u (s⁻¹*y))]
  simp only [Measure.integral_comp_mul_left, inv_inv, abs_of_pos hs, abs_of_pos (inv_pos.mpr hs),
    Complex.real_smul, Complex.ofReal_inv, first_moment, zero_moment]
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  field_simp <;> ring

private lemma exponential_pair (s a d b x y : ℝ) (hs : 0 < s) (hb : b^2 = 1) :
    qParam 1 ((-(x * d + y * a) : ℝ) : ℂ) *
      (Real.exp (-Real.pi * ((x*s)^2 + (b*y/s)^2)) : ℂ) =
    g (d/s) (s*x) * g (a*s) (s⁻¹*y) := by
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have he : (b*y/s)^2 = (s⁻¹*y)^2 := by
    rw [div_pow, mul_pow b, hb, one_mul, mul_pow, inv_pow, div_eq_mul_inv, mul_comm]
  rw [he]
  simp only [qParam, g, Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_one, div_one]
  congr 1
  push_cast
  field_simp <;> ring

private lemma split (s a d b x y : ℝ) (hs : 0 < s) (hb : b^2 = 1) :
    qParam 1 ((-(x * d + y * a) : ℝ) : ℂ) *
      (((x + b*y/s^2) * Real.exp (-Real.pi * ((x*s)^2 + (b*y/s)^2)) : ℝ) : ℂ) =
    (s : ℂ)⁻¹ * (m (d/s) (s*x) * g (a*s) (s⁻¹*y) +
      (b : ℂ) * (g (d/s) (s*x) * m (a*s) (s⁻¹*y))) := by
  rw [Complex.ofReal_mul (x + b*y/s^2), mul_left_comm, exponential_pair s a d b x y hs hb]
  have h : x + b*y/s^2 = s⁻¹ * (s*x + b*(s⁻¹*y)) := by
    field_simp <;> ring
  rw [h]
  simp only [m, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_add]
  ring

private lemma final_factor (s a d b : ℝ) (hs : 0 < s) (hb : b^2 = 1) :
    (s : ℂ)⁻¹ * ((-Complex.I * (d/s : ℝ) * G (d/s)) * G (a*s) +
      (b : ℂ) * (G (d/s) * (-Complex.I * (a*s : ℝ) * G (a*s)))) =
    -Complex.I * b * (((a + b*d/s^2) *
      Real.exp (-Real.pi * ((a*s)^2 + (b*d/s)^2)) : ℝ) : ℂ) := by
  have h : b * (a + b*d/s^2) = s⁻¹ * (d/s + b*(a*s)) := by
    rw [mul_add, ← mul_div_assoc, ← mul_assoc b b d, ← pow_two, hb]
    field_simp <;> ring
  have hG : (Real.exp (-Real.pi * ((a*s)^2 + (b*d/s)^2)) : ℂ) =
      G (d/s) * G (a*s) := by
    rw [G, G, ← Complex.ofReal_mul, ← Real.exp_add, div_pow (b*d), mul_pow b, hb, one_mul, div_pow d s]
    apply congrArg Complex.ofReal
    apply congrArg Real.exp
    ring
  rw [Complex.ofReal_mul (a + b*d/s^2), hG, mul_assoc (-Complex.I) (b : ℂ),
    ← mul_assoc (b : ℂ) ((a + b*d/s^2 : ℝ) : ℂ), ← Complex.ofReal_mul b (a + b*d/s^2), h]
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_add]
  ring

end SplitMoment

namespace SplitPoisson

private def E (x : ℝ) : ℂ := qParam 1 x

private lemma unitE (x : ℝ) : ‖E x‖ = 1 := by
  simp [E, norm_qParam]

private lemma addE (x y : ℝ) : E (x + y) = E x * E y := by
  simp only [E, qParam, Complex.ofReal_one, div_one, Complex.ofReal_add, mul_add,
    Complex.exp_add]

private lemma transform_one (f : ℝ → ℂ) (k : ℤ) :
    𝓕 f k = ∫ x : ℝ, E (-(x*k)) * f x := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul]
  congr 1
  simp only [E, qParam, Complex.ofReal_one, div_one]
  congr 1
  push_cast
  ring

private lemma poisson_one {f : ℝ → ℂ} (hf : Continuous f)
    (hd : f =O[cocompact ℝ] fun x : ℝ => |x| ^ (-(2 : ℝ)))
    (hs : Summable fun k : ℤ => 𝓕 f k) (x : ℝ) :
    (∑' k : ℤ, f (x+k)) = ∑' k : ℤ, 𝓕 f k * E (x*k) := by
  rw [Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hf one_lt_two hd hs x]
  apply tsum_congr
  intro k
  have h : (fourier k (x : UnitAddCircle) : ℂ) = E (x*k) := by
    rw [fourier_coe_apply]
    simp only [E, qParam, Complex.ofReal_one, div_one]
    congr 1
    push_cast
    ring
  rw [h]

private def w (a x : ℝ) := Real.exp (-a*x^2)

private lemma w_pos (a x : ℝ) : 0 < w a x := Real.exp_pos _

private lemma w_le {a : ℝ} (ha : 0 < a) (x : ℝ) : w a x ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sq_nonneg _))

private lemma w_decay {a : ℝ} (ha : 0 < a) :
    w a =O[cocompact ℝ] fun x : ℝ => |x| ^ (-(2 : ℝ)) := by
  unfold w
  simpa only [norm_cexp_neg_mul_sq, Complex.ofReal_re] using
    (isLittleO_exp_neg_mul_sq_cocompact (show 0 < (a : ℂ).re from ha) (-2)).isBigO.norm_left

private lemma decay_of_bound {a C : ℝ} {f : ℝ → ℂ} (ha : 0 < a)
    (hf : ∀ x, ‖f x‖ ≤ C * w a x) :
    f =O[cocompact ℝ] fun x : ℝ => |x| ^ (-(2 : ℝ)) := by
  refine (isBigO_of_le' (c := C) _ ?_).trans (w_decay ha)
  intro x
  rw [Real.norm_of_nonneg (w_pos a x).le]
  exact hf x

private lemma w_sum {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Summable fun k : ℤ => w a (x+k) := by
  have hs : Summable fun k : ℤ => w (a/2) k :=
    summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      ((w_decay (half_pos ha)).comp_tendsto Int.tendsto_coe_cofinite)
  apply (hs.mul_left (Real.exp (a*x^2))).of_norm_bounded
  intro k
  rw [Real.norm_of_nonneg (w_pos a _).le, w, w, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_nonneg ha.le (sq_nonneg (2*x + (k : ℝ)))]

private def Decay (f : ℝ × ℝ → ℂ) : Prop :=
  ∃ a M : ℝ, 0 < a ∧ 0 < M ∧ ∀ x y, ‖f (x,y)‖ ≤ (M * w a x) * w a y

private lemma sample_sum {f : ℝ × ℝ → ℂ} (hd : Decay f) (x y : ℝ) :
    Summable fun k : ℤ × ℤ => f (x+k.1,y+k.2) := by
  obtain ⟨a,M,ha,hM,h⟩ := hd
  have hs := ((w_sum ha x).mul_left M).mul_of_nonneg (w_sum ha y)
    (fun _ => (mul_pos hM (w_pos _ _)).le) (fun _ => (w_pos _ _).le)
  exact hs.of_norm_bounded fun k => h _ _

private lemma phased_sum {ι : Type} {f : ι → ℂ} (hf : Summable f) (p : ι → ℝ) :
    Summable fun i => f i * E (p i) :=
  hf.norm.of_norm_bounded fun i => by rw [norm_mul, unitE, mul_one]

private def transform (f : ℝ × ℝ → ℂ) (k : ℤ × ℤ) : ℂ :=
  ∫ z : ℝ × ℝ, E (-(z.1*k.1 + z.2*k.2)) * f z ∂volume.prod volume

private def row (f : ℝ × ℝ → ℂ) (k : ℤ) (y : ℝ) : ℂ :=
  ∫ x : ℝ, E (-(x*k)) * f (x,y)

private lemma row_transform {f : ℝ × ℝ → ℂ} (hf : Continuous f) (hd : Decay f)
    (k j : ℤ) : 𝓕 (row f k) j = transform f (k,j) := by
  obtain ⟨a,M,ha,_,h⟩ := hd
  have hi : Integrable (w a) := integrable_exp_neg_mul_sq ha
  have hprod : Integrable (fun z : ℝ × ℝ => E (-(z.1*k + z.2*j)) * f z)
      (volume.prod volume) := by
    refine ((hi.const_mul M).mul_prod hi).mono' ?_ ?_
    · apply Continuous.aestronglyMeasurable
      unfold E qParam
      fun_prop
    · filter_upwards with z
      rw [norm_mul, unitE, one_mul]
      exact h z.1 z.2
  rw [transform_one, transform, integral_prod_symm _ hprod]
  apply integral_congr_ae
  filter_upwards with y
  rw [row, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [← mul_assoc, ← addE]
  congr 2
  ring

private lemma row_poisson {f : ℝ × ℝ → ℂ} (hf : Continuous f) (hd : Decay f)
    (hf' : Summable (transform f)) (k : ℤ) (y : ℝ) :
    (∑' n : ℤ, row f k (y+n)) =
      ∑' n : ℤ, transform f (k,n) * E (y*n) := by
  have hs : Summable fun j : ℤ => 𝓕 (row f k) j := by
    simp_rw [row_transform hf hd]
    exact hf'.prod_factor k
  have ht := row_transform hf hd k
  obtain ⟨a,M,ha,hM,h⟩ := hd
  have hi : Integrable (w a) := integrable_exp_neg_mul_sq ha
  have hc : Continuous (row f k) := by
    unfold row
    refine continuous_of_dominated (F := fun v x : ℝ => E (-(x*k)) * f (x,v))
      ?_ ?_ (hi.const_mul M) ?_
    · intro v
      apply Continuous.aestronglyMeasurable
      unfold E qParam
      fun_prop
    · intro v
      filter_upwards with x
      rw [norm_mul, unitE, one_mul]
      exact (h x v).trans (mul_le_of_le_one_right (mul_pos hM (w_pos _ _)).le (w_le ha v))
    · filter_upwards with x
      fun_prop
  have hb (v : ℝ) : ‖row f k v‖ ≤ (∫ x, M * w a x) * w a v := by
    rw [row, ← integral_mul_const]
    apply norm_integral_le_of_norm_le ((hi.const_mul M).mul_const _)
    filter_upwards with x
    rw [norm_mul, unitE, one_mul]
    exact h x v
  rw [poisson_one hc (decay_of_bound ha hb) hs y]
  exact tsum_congr fun n => congrArg (· * E (y*n)) (ht n)

private def period (f : ℝ × ℝ → ℂ) (y x : ℝ) : ℂ :=
  ∑' n : ℤ, f (x,y+n)

private lemma period_transform {f : ℝ × ℝ → ℂ} (hf : Continuous f) (hd : Decay f)
    (y : ℝ) (k : ℤ) :
    𝓕 (period f y) k = ∑' n : ℤ, row f k (y+n) := by
  obtain ⟨a,M,ha,_,h⟩ := hd
  have hi : Integrable (w a) := integrable_exp_neg_mul_sq ha
  let g := fun (n : ℤ) (x : ℝ) => E (-(x*k)) * f (x,y+n)
  have hb (n : ℤ) (x : ℝ) : ‖g n x‖ ≤ M * w a x * w a (y+n) := by
    unfold g
    rw [norm_mul, unitE, one_mul]
    exact h _ _
  have hg (n : ℤ) : Integrable (g n) := by
    refine ((hi.const_mul M).mul_const (w a (y+n))).mono' ?_ (Eventually.of_forall (hb n))
    apply Continuous.aestronglyMeasurable
    unfold g E qParam
    fun_prop
  have hs : Summable fun n : ℤ => ∫ x, ‖g n x‖ := by
    apply ((w_sum ha y).mul_left (∫ x, M * w a x)).of_norm_bounded
    intro n
    rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg (g n x)),
      ← integral_mul_const]
    exact integral_mono (hg n).norm ((hi.const_mul M).mul_const _) (hb n)
  rw [transform_one]
  calc
    _ = ∫ x, ∑' n, g n x := by simp only [period, g, tsum_mul_left]
    _ = _ := (integral_tsum_of_summable_integral_norm hg hs).symm

private lemma poisson_two {f : ℝ × ℝ → ℂ} (hf : Continuous f) (hd : Decay f)
    (hf' : Summable (transform f)) (x y : ℝ) :
    (∑' k : ℤ × ℤ, f (x+k.1,y+k.2)) =
      ∑' k : ℤ × ℤ, transform f k * E (x*k.1 + y*k.2) := by
  have hs := sample_sum hd x y
  have hw (k : ℤ) : 𝓕 (period f y) k =
      ∑' n : ℤ, transform f (k,n) * E (y*n) :=
    (period_transform hf hd y k).trans (row_poisson hf hd hf' k y)
  have hF : Summable fun k : ℤ => 𝓕 (period f y) k := by
    simp_rw [hw]
    exact (phased_sum hf' fun k => y*k.2).prod
  obtain ⟨a,M,ha,hM,h⟩ := hd
  have hc : Continuous (period f y) := by
    unfold period
    refine continuous_tsum (f := fun (n : ℤ) (x : ℝ) => f (x,y+n)) ?_
      ((w_sum ha y).mul_left M) ?_
    · intro n
      fun_prop
    · intro n u
      apply (h u (y+n)).trans
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hM.le (w_le ha u))
        (w_pos _ _).le
  have hb (u : ℝ) : ‖period f y u‖ ≤ (M * ∑' n : ℤ, w a (y+n)) * w a u := by
    rw [mul_right_comm M, ← tsum_mul_left]
    exact tsum_of_norm_bounded ((w_sum ha y).mul_left (M*w a u)).hasSum fun n => h u _
  rw [hs.tsum_prod, (phased_sum hf' fun k => x*k.1+y*k.2).tsum_prod]
  change (∑' n : ℤ, period f y (x+n)) = _
  rw [poisson_one hc (decay_of_bound ha hb) hF x]
  apply tsum_congr
  intro k
  rw [hw, ← tsum_mul_right]
  apply tsum_congr
  intro n
  rw [addE, mul_assoc, mul_comm (E (y*n))]

private def K (s x y : ℝ) : ℂ :=
  ((x + y/s^2) * Real.exp (-Real.pi * ((x*s)^2 + (y/s)^2)) : ℝ)

private def FK (s b a d : ℝ) : ℂ :=
  ∫ z : ℝ × ℝ, E (-(z.1*d + z.2*a)) * K s z.1 (b*z.2)

set_option maxHeartbeats 580000 in
private lemma eval_K {s b : ℝ} (hs : 0 < s) (hb : b^2 = 1) (a d : ℝ) :
    FK s b a d = -Complex.I * b * K s a (b*d) := by
  let k := fun x y : ℝ => (x+y/s^2) * Real.exp (-Real.pi * ((x*s)^2 + (y/s)^2))
  change (∫ x : ℝ × ℝ, qParam 1 ((-(x.1*d+x.2*a) : ℝ)) * k x.1 (b*x.2)) =
    -Complex.I * b * k a (b*d)
  have h : (fun x : ℝ × ℝ => qParam 1 ((-(x.1 * d + x.2 * a) : ℝ)) * k x.1 (b * x.2)) =
      (fun x : ℝ × ℝ => (s : ℂ)⁻¹ *
        (SplitMoment.m (d/s) (s*x.1) * SplitMoment.g (a*s) (s⁻¹*x.2) +
          (b : ℂ) * (SplitMoment.g (d/s) (s*x.1) * SplitMoment.m (a*s) (s⁻¹*x.2)))) :=
    funext fun x => SplitMoment.split s a d b x.1 x.2 hs hb
  rw [h]
  exact (SplitMoment.integral_pair (d/s) (a*s) s b hs).trans (SplitMoment.final_factor s a d b hs hb)

private lemma bound_K (s x y : ℝ) (hs : 0 < s) :
    ‖K s x y‖ ≤ s⁻¹ * Real.exp (-(Real.pi-1) * ((x*s)^2 + (y/s)^2)) := by
  let X := x*s
  let Y := y/s
  let Q := X^2 + Y^2
  have h : |X+Y| ≤ Real.exp Q := by
    refine le_trans ?_ (Real.add_one_le_exp Q)
    apply abs_le.mpr
    constructor <;> unfold Q <;>
      nlinarith only [sq_nonneg (X+Y-1), sq_nonneg (X+Y+1), sq_nonneg (X-Y)]
  have hxy : x+y/s^2 = s⁻¹*(X+Y) := by
    unfold X Y
    field_simp <;> ring
  rw [K, Complex.norm_real, Real.norm_eq_abs, hxy, abs_mul, abs_mul,
    abs_of_pos (inv_pos.mpr hs), abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ s⁻¹ * Real.exp Q * Real.exp (-Real.pi*Q) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (inv_pos.mpr hs).le)
        (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      change s⁻¹ * Real.exp (Q + -Real.pi*Q) = s⁻¹ * Real.exp (-(Real.pi-1)*Q)
      congr 2
      ring

private lemma coercive (a b c d : ℝ) (hd : a*d-b*c ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, δ * (x^2 + y^2) ≤ (a*x+b*y)^2 + (c*x+d*y)^2 := by
  let S := 1 + a^2 + b^2 + c^2 + d^2
  have hS : 0 < S := by unfold S; positivity
  refine ⟨(a*d-b*c)^2 / S, div_pos (sq_pos_of_ne_zero hd) hS, fun x y => ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hS]
  let X := a*x+b*y
  let Y := c*x+d*y
  calc
    _ ≤ (a*d-b*c)^2 * (x^2+y^2) +
        ((a*X+c*Y)^2 + (b*X+d*Y)^2 + X^2 + Y^2) :=
      le_add_of_nonneg_right (by positivity)
    _ = _ := by unfold S X Y; ring

private def realPt (i : ℤ × ℤ) : ℝ × ℝ := (i.1, i.2)

private structure Grid where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

namespace Grid

private def p (g : Grid) (z : ℝ × ℝ) := g.a*z.1 + g.b*z.2
private def r (g : Grid) (z : ℝ × ℝ) := g.c*z.1 + g.d*z.2
private def Δ (g : Grid) := g.c*g.b - g.a*g.d
private def D (g : Grid) := |g.Δ|

private def sample (g : Grid) (s t b : ℝ) (z : ℝ × ℝ) :=
  K s (t*g.p z) (b*(t*g.r z))

private lemma sample_decay (g : Grid) (hD : 0 < g.D)
    {s t b : ℝ} (hs : 0 < s) (ht : 0 < t) (hb : b ≠ 0) :
    Decay (g.sample s t b) := by
  have det : (s*t*g.a)*(b*t*g.d/s) - (s*t*g.b)*(b*t*g.c/s) ≠ 0 := by
    have eq : (s*t*g.a)*(b*t*g.d/s) - (s*t*g.b)*(b*t*g.c/s) = -(t^2*b*g.Δ) := by
      unfold Δ
      field_simp <;> ring
    rw [eq]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ht.ne') hb)
      (abs_pos.mp hD))
  obtain ⟨δ,hδ,h⟩ := coercive _ _ _ _ det
  have hπ : 0 < Real.pi-1 := by linarith [Real.pi_gt_three]
  refine ⟨(Real.pi-1)*δ, s⁻¹, mul_pos hπ hδ, inv_pos.mpr hs, fun x y =>
    (bound_K s (t*g.p (x,y)) (b*(t*g.r (x,y))) hs).trans ?_⟩
  unfold w
  rw [mul_assoc s⁻¹, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hs).le
  apply Real.exp_le_exp.mpr
  have hx : t*g.p (x,y)*s = s*t*g.a*x + s*t*g.b*y := by simp only [p]; ring
  have hy : b*(t*g.r (x,y))/s = b*t*g.c/s*x + b*t*g.d/s*y := by simp only [r]; ring
  rw [hx, hy]
  calc
    _ ≤ -(Real.pi-1) * (δ*(x^2+y^2)) :=
      mul_le_mul_of_nonpos_left (h x y) (neg_nonpos.mpr hπ.le)
    _ = _ := by ring

private def lin (g : Grid) (t : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    !![t*g.a, t*g.b; t*g.c, t*g.d]

private lemma lin_apply (g : Grid) (t : ℝ) (z : ℝ × ℝ) :
    g.lin t z = (t*g.p z,t*g.r z) := by
  rw [lin, Matrix.toLin_finTwoProd_apply]
  simp only [p, r, mul_add, mul_assoc]

private lemma lin_det (g : Grid) (t : ℝ) :
    LinearMap.det (g.lin t) = -(t^2*g.Δ) := by
  rw [lin, LinearMap.det_toLin, Matrix.det_fin_two_of, Δ]
  ring

private lemma jacobian (g : Grid) (hD : 0 < g.D) {t : ℝ} (ht : 0 < t)
    {F : ℝ × ℝ → ℂ} (hF : Continuous F) :
    (∫ z : ℝ × ℝ, F (g.lin t z)) = ((1/(t^2*g.D) : ℝ) : ℂ) * (∫ z, F z) := by
  have hf : LinearMap.det (g.lin t) ≠ 0 := by
    rw [lin_det]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 ht.ne') (abs_pos.mp hD))
  rw [← integral_map (g.lin t).continuous_of_finiteDimensional.measurable.aemeasurable
    hF.aestronglyMeasurable, Measure.map_linearMap_addHaar_eq_smul_addHaar volume hf,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), Complex.real_smul,
    lin_det, abs_inv, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg _), one_div, D]

private def rotation : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun z := (z.2, -z.1)
  invFun z := (-z.2, z.1)
  left_inv z := by simp
  right_inv z := by simp

private def orient (g : Grid) := if 0 < g.Δ then rotation else rotation.symm

private lemma pairing (g : Grid) (hD : 0 < g.D) (z : ℝ × ℝ) (j : ℤ × ℤ) :
    z.1*(g.orient j).1 + z.2*(g.orient j).2 =
    (g.r z*g.p (realPt j) - g.p z*g.r (realPt j))/g.D := by
  apply (eq_div_iff hD.ne').mpr
  rcases lt_or_gt_of_ne (abs_pos.mp hD) with hn | hp
  · rw [orient, if_neg hn.not_gt, D, abs_of_neg hn]
    change (z.1*((-j.2 : ℤ) : ℝ) + z.2*j.1) * -g.Δ = _
    simp only [Int.cast_neg, Δ, p, r, realPt]
    ring
  · rw [orient, if_pos hp, D, abs_of_pos hp]
    change (z.1*j.2 + z.2*((-j.1 : ℤ) : ℝ)) * g.Δ = _
    simp only [Int.cast_neg, Δ, p, r, realPt]
    ring

private def spec (g : Grid) (s t b : ℝ) (j : ℤ × ℤ) :=
  FK s b (g.p (realPt j)/(g.D*t)) (-(g.r (realPt j)/(g.D*t)))

private lemma transform_sample (g : Grid) (hD : 0 < g.D)
    (s t b : ℝ) (ht : 0 < t) (j : ℤ × ℤ) :
    transform (g.sample s t b) (g.orient j) =
      ((1/(t^2*g.D) : ℝ) : ℂ) * g.spec s t b j := by
  let x := g.p (realPt j)/(g.D*t)
  let y := -(g.r (realPt j)/(g.D*t))
  let F := fun z : ℝ × ℝ => E (-(z.1*y+z.2*x)) * K s z.1 (b*z.2)
  have hc : Continuous F := by unfold F E qParam K; fun_prop
  refine Eq.trans ?_ (g.jacobian hD ht hc)
  unfold transform
  apply integral_congr_ae
  filter_upwards with z
  have hp : z.1*(g.orient j).1 + z.2*(g.orient j).2 = t*g.p z*y + t*g.r z*x := by
    rw [g.pairing hD]
    unfold x y
    field_simp <;> ring
  rw [hp, lin_apply] <;> rfl

private lemma sample_sum_zero (g : Grid) (hD : 0 < g.D)
    {s t b : ℝ} (hs : 0 < s) (ht : 0 < t) (hb : b ≠ 0) :
    Summable fun j => g.sample s t b (realPt j) := by
  simpa only [zero_add, realPt] using sample_sum (g.sample_decay hD hs ht hb) 0 0

private lemma spec_sum (g : Grid) (hD : 0 < g.D)
    {s t b : ℝ} (hs : 0 < s) (ht : 0 < t) (hb : b^2 = 1) :
    Summable (g.spec s t b) := by
  have hbn : b ≠ 0 := by rintro rfl; norm_num at hb
  have h := g.sample_sum_zero hD hs (inv_pos.mpr (mul_pos hD ht)) (neg_ne_zero.mpr hbn)
  apply (h.mul_left (-Complex.I * b)).congr
  intro j
  rw [spec, eval_K hs hb]
  simp only [sample, div_eq_mul_inv, mul_comm (g.D*t)⁻¹, neg_mul, mul_neg]

private def phase (g : Grid) (c : ℕ) (i j : ℤ × ℤ) :=
  (g.r (realPt i)*g.p (realPt j) - g.p (realPt i)*g.r (realPt j))/(g.D*c)

private lemma shifted (g : Grid) (hD : 0 < g.D)
    {s t b : ℝ} (hs : 0 < s) (ht : 0 < t) (hb : b^2 = 1) (c : ℕ) (i : ℤ × ℤ) :
    (∑' n : ℤ × ℤ, g.sample s t b (i.1/(c : ℝ)+n.1, i.2/(c : ℝ)+n.2)) =
      ((1/(t^2*g.D) : ℝ) : ℂ) * ∑' j, g.spec s t b j * E (g.phase c i j) := by
  have hf : Continuous (g.sample s t b) := by unfold sample p r K; fun_prop
  have hd := g.sample_decay hD hs ht (show b ≠ 0 by rintro rfl; norm_num at hb)
  have hfft : Summable (transform (g.sample s t b)) := by
    apply g.orient.summable_iff.mp
    apply ((g.spec_sum hD hs ht hb).mul_left ((1/(t^2*g.D) : ℝ) : ℂ)).congr
    exact fun j => (g.transform_sample hD s t b ht j).symm
  rw [poisson_two hf hd hfft, ← g.orient.tsum_eq, ← tsum_mul_left]
  apply tsum_congr
  intro j
  rw [g.transform_sample hD s t b ht, mul_assoc]
  have hp : (i.1/(c : ℝ))*(g.orient j).1 + (i.2/(c : ℝ))*(g.orient j).2 =
      g.phase c i j := by
    rw [g.pairing hD (i.1/(c : ℝ), i.2/(c : ℝ)) j]
    simp only [phase, p, r, realPt, div_eq_mul_inv, mul_inv]
    ring
  rw [hp]

private lemma shift_linear (a b : ℝ) (c : ℕ) (hc : 0 < c) (u : ℝ) (i n : ℤ × ℤ) :
    u*(a* (realPt (i+c • n)).1 + b* (realPt (i+c • n)).2) =
    (c*u) * (a*(i.1/(c : ℝ)+n.1) + b*(i.2/(c : ℝ)+n.2)) := by
  have hc' : (c : ℝ) ≠ 0 := by positivity
  have hp : c • n = ((c : ℤ)*n.1,(c : ℤ)*n.2) := by
    exact Prod.ext (nsmul_eq_mul c n.1) (nsmul_eq_mul c n.2)
  rw [hp]
  simp only [realPt, Prod.fst_add, Prod.snd_add, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  field_simp <;> ring

private lemma coset (g : Grid) (hD : 0 < g.D)
    {s u b : ℝ} (hs : 0 < s) (hu : 0 < u) (hb : b^2 = 1) {c : ℕ} (hc : 0 < c)
    (i : ℤ × ℤ) :
    (∑' n : ℤ × ℤ, g.sample s u b (realPt (i+c • n))) =
      ((1/((c*u)^2*g.D) : ℝ) : ℂ) * ∑' j, g.spec s (c*u) b j * E (g.phase c i j) := by
  refine Eq.trans ?_ (g.shifted hD hs (show 0 < (c:ℝ)*u by positivity) hb c i)
  apply tsum_congr
  intro n
  simp only [sample, p, r]
  rw [shift_linear _ _ c hc, shift_linear _ _ c hc]

end Grid

private def block (c : ℕ) := Finset.range c ×ˢ Finset.range c

private def point (i : ℕ × ℕ) : ℤ × ℤ := (i.1,i.2)

private lemma residue_unique {c i j : ℕ} (hi : i < c) (hj : j < c) {x y : ℤ}
    (h : (i : ℤ) + c*x = (j : ℤ) + c*y) : i = j ∧ x = y := by
  have hp : (0 : ℤ) < c := by omega
  have hmod := congrArg (· % (c : ℤ)) h
  simp only [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega : 0 ≤ (i : ℤ))
    (by omega : (i : ℤ) < c), Int.emod_eq_of_lt (by omega : 0 ≤ (j : ℤ))
      (by omega : (j : ℤ) < c)] at hmod
  obtain rfl : i = j := by omega
  exact ⟨rfl, mul_left_cancel₀ hp.ne' (add_left_cancel h)⟩

private lemma residue_exists {c : ℕ} (hc : 0 < c) (x : ℤ) :
    ∃ i : ℕ, i < c ∧ ∃ n : ℤ, (i : ℤ) + c*n = x := by
  have hp : (0 : ℤ) < c := by omega
  have hlo := Int.emod_nonneg x hp.ne'
  have hhi := Int.emod_lt_of_pos x hp
  refine ⟨(x % c).toNat, by omega, x / c, ?_⟩
  rw [Int.toNat_of_nonneg hlo, Int.emod_add_mul_ediv]

private def cosets (c : ℕ) (hc : 0 < c) :
    (↥(block c) × (ℤ × ℤ)) ≃ (ℤ × ℤ) :=
  Equiv.ofBijective (fun z => point z.1.val + c • z.2) (by
    constructor
    · rintro ⟨⟨i,hi⟩,x⟩ ⟨⟨j,hj⟩,y⟩ h
      simp only [block, Finset.mem_product, Finset.mem_range] at hi hj
      have hx := congrArg Prod.fst h
      have hy := congrArg Prod.snd h
      simp only [point, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        nsmul_eq_mul] at hx hy
      obtain ⟨e₁,e₂⟩ := residue_unique hi.1 hj.1 hx
      obtain ⟨e₃,e₄⟩ := residue_unique hi.2 hj.2 hy
      exact Prod.ext (Subtype.ext (Prod.ext e₁ e₃)) (Prod.ext e₂ e₄)
    · intro z
      obtain ⟨i,hi,x,hx⟩ := residue_exists hc z.1
      obtain ⟨j,hj,y,hy⟩ := residue_exists hc z.2
      refine ⟨(⟨(i,j),by simp [block,hi,hj]⟩,(x,y)), ?_⟩
      ext <;> simp [point, nsmul_eq_mul, hx, hy])

private lemma weighted_sum {c : ℕ} (hc : 0 < c) (W : ℤ × ℤ → ℂ)
    (hw : ∀ i j, W (i + c • j) = W i) {f : ℤ × ℤ → ℂ} (hf : Summable f) :
    Summable (fun i => W i * f i) ∧
    (∑' i, W i * f i) = ∑ i ∈ block c, W (point i) * ∑' n, f (point i+c • n) := by
  let e := cosets c hc
  let F := fun z : ↥(block c) × (ℤ × ℤ) => W (e z) * f (e z)
  have hrow (i : ↥(block c)) : Summable fun n => F (i,n) := by
    have hinj : Function.Injective (fun n => e (i,n)) :=
      fun _ _ h => congrArg Prod.snd (e.injective h)
    apply ((hf.comp_injective hinj).mul_left (W (point i))).congr
    intro n
    change W (point i) * f (point i + c • n) = W (point i + c • n) * f (point i + c • n)
    rw [hw]
  have hF : Summable F := by
    apply Summable.of_norm
    apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    exact ⟨fun i => (hrow i).norm, Summable.of_finite⟩
  refine ⟨e.summable_iff.mp hF,?_⟩
  rw [← e.tsum_eq]
  change (∑' z, F z) = _
  rw [hF.tsum_prod, tsum_fintype, ← Finset.sum_coe_sort (block c)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  change W (point i + c • n) * f (point i + c • n) = W (point i) * f (point i + c • n)
  rw [hw]

private def finiteTransform (c : ℕ) (W : ℤ × ℤ → ℂ)
    (P : ℤ × ℤ → ℤ × ℤ → ℝ) (j : ℤ × ℤ) :=
  ∑ i ∈ block c, W (point i) * E (P (point i) j)

private lemma assemble {c : ℕ} (hc : 0 < c) (W : ℤ × ℤ → ℂ)
    (hw : ∀ i j, W (i + c • j) = W i)
    {f F : ℤ × ℤ → ℂ} (hf : Summable f) (hF : Summable F)
    (P : ℤ × ℤ → ℤ × ℤ → ℝ) (C : ℂ)
    (h : ∀ i, (∑' n, f (i+c • n)) = C * ∑' j, F j * E (P i j)) :
    Summable (fun i => W i * f i) ∧
    Summable (fun j => finiteTransform c W P j * F j) ∧
    (∑' i, W i * f i) = C * ∑' j, finiteTransform c W P j * F j := by
  obtain ⟨hs, he⟩ := weighted_sum hc W hw hf
  let T := fun (i : ℕ × ℕ) (j : ℤ × ℤ) => W (point i) * (F j * E (P (point i) j))
  have hT (i : ℕ × ℕ) (_ : i ∈ block c) : Summable (T i) :=
    (phased_sum hF (P (point i))).mul_left _
  have hsum (j : ℤ × ℤ) : finiteTransform c W P j * F j = ∑ i ∈ block c, T i j := by
    rw [finiteTransform, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    unfold T
    ring
  simp_rw [hsum]
  refine ⟨hs, summable_sum hT, ?_⟩
  rw [he, Summable.tsum_finsetSum hT, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [h]
  unfold T
  rw [tsum_mul_left, mul_left_comm]

private lemma coords (p : ℤ × ℤ → ℝ) (hp : ∀ i j, p (i+j) = p i + p j) (i : ℤ × ℤ) :
    p i = p (1,0) * (realPt i).1 + p (0,1) * (realPt i).2 := by
  have h0 : p 0 = 0 := by
    have h := hp 0 0
    rw [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  let f : (ℤ × ℤ) →+ ℝ := {toFun := p, map_zero' := h0, map_add' := hp}
  have hi : i = i.1 • ((1,0) : ℤ × ℤ) + i.2 • ((0,1) : ℤ × ℤ) := by
    ext <;> simp [zsmul_eq_mul]
  calc
    p i = f (i.1 • ((1,0) : ℤ × ℤ) + i.2 • ((0,1) : ℤ × ℤ)) := congrArg f hi
    _ = _ := by
      rw [map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
      change (i.1 : ℝ)*p (1,0) + (i.2 : ℝ)*p (0,1) =
        p (1,0)*(i.1 : ℝ) + p (0,1)*(i.2 : ℝ)
      ring

private lemma weighted (p r : ℤ × ℤ → ℝ)
    (hp : ∀ i j, p (i+j) = p i + p j ∧ r (i+j) = r i + r j)
    (hD : 0 < |r (1,0)*p (0,1) - p (1,0)*r (0,1)|)
    (W : ℤ × ℤ → ℂ) {c : ℕ} (hc : 0 < c)
    (hw : ∀ i j, W (i + c • j) = W i)
    {s u b : ℝ} (hs : 0 < s) (hu : 0 < u) (hb : b^2 = 1) :
    let D := |r (1,0)*p (0,1) - p (1,0)*r (0,1)|
    let A := fun i => W i * K s (u*p i) (b*(u*r i))
    let P := fun i j => (r i*p j - p i*r j)/(D*c)
    let B := fun j => finiteTransform c W P j * FK s b (p j/(D*c*u)) (-(r j/(D*c*u)))
    Summable A ∧ Summable B ∧ (∑' i, A i) = ((1/((c*u)^2*D) : ℝ) : ℂ) * ∑' j, B j := by
  intro D A P B
  let g : Grid := ⟨p (1,0),p (0,1),r (1,0),r (0,1)⟩
  have hg : 0 < g.D := hD
  have h₁ : ∀ i, p i = g.p (realPt i) := coords p fun i j => (hp i j).1
  have h₂ : ∀ i, r i = g.r (realPt i) := coords r fun i j => (hp i j).2
  have hf := g.sample_sum_zero hg hs hu (show b ≠ 0 by rintro rfl; norm_num at hb)
  have hF := g.spec_sum hg hs (show 0 < (c : ℝ)*u by positivity) hb
  have eqP : P = g.phase c := by
    funext i j
    unfold P
    rw [h₁, h₂, h₁, h₂] <;> rfl
  have eqA : A = fun i => W i * g.sample s u b (realPt i) := by
    funext i
    unfold A
    rw [h₁, h₂] <;> rfl
  have eqB : B = fun j => finiteTransform c W (g.phase c) j * g.spec s (c*u) b j := by
    funext j
    unfold B
    rw [eqP, h₁, h₂, mul_assoc D (c : ℝ) u] <;> rfl
  rw [eqA, eqB]
  exact assemble hc W hw hf hF (g.phase c) _ (g.coset hg hs hu hb hc)

end SplitPoisson

open SplitPoisson

private theorem poisson_two_axes : Input2 := by
  intro p r hp B D hD c hc W hw u s hu hs k F G v P
  obtain ⟨hl,hl',el⟩ := weighted p r hp hD (W 1) hc (hw 1 (by norm_num))
    hs hu (show (1 : ℝ)^2 = 1 by norm_num)
  obtain ⟨hr,hr',er⟩ := weighted p r hp hD (W (-1)) hc (hw (-1) (by norm_num))
    hs hu (show (-1 : ℝ)^2 = 1 by norm_num)
  simp only [one_mul] at hl el
  simp only [neg_one_mul] at hr er
  refine (hl.tsum_add hr).trans ?_
  rw [el, er, ← mul_add]
  exact congrArg (fun z => ((1/((c*u)^2*D) : ℝ) : ℂ) * z) (hl'.tsum_add hr').symm

end
open UpperHalfPlane Matrix.SpecialLinearGroup
open scoped MatrixGroups

private lemma vertical_scale (n D c u y : ℝ) (hn : 0 < n) (hD : 0 < D)
    (hc : 0 < c) (hu : 0 < u) (hy : 0 < y) (he : (c*u)^2 = 1/(y*n)) :
    (D/n)/(D*c*u) = Real.sqrt (y/n) ∧ 1 / ((c*u)^2 * D) * (D/n) = y := by
  constructor
  · have hp : 0 ≤ (D/n)/(D*c*u) := by positivity
    calc
      _ = Real.sqrt (((D/n)/(D*c*u))^2) := (Real.sqrt_sq hp).symm
      _ = _ := by
        apply congrArg Real.sqrt
        rw [div_pow, div_pow, mul_assoc D c u, mul_pow D, he]
        field_simp <;> ring
  · rw [he]
    field_simp <;> ring

set_option maxHeartbeats 650000 in
private theorem vertical_line : Input4 := by
  intro γ z hline
  have hre : (γ • z).re = (((γ 0 0 : ℂ) * z + γ 0 1) / denom γ z).re :=
    UpperHalfPlane.re_smul γ z
  constructor
  · intro h0
    have hg : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 :=
      (Matrix.det_fin_two γ.val).symm.trans γ.property
    rw [h0, mul_zero, sub_zero] at hg
    rw [ModularGroup.im_smul_eq_div_normSq, hre, ModularGroup.denom_apply, h0]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hg with ⟨ha,hd⟩ | ⟨ha,hd⟩
    · refine ⟨?_,⟨γ 0 1,?_⟩,?_⟩ <;> simp [ha,hd]
    · have h3 : (-1 : ZMod 3) ≠ 1 := by decide
      refine ⟨?_,⟨-γ 0 1,?_⟩,?_⟩ <;> simp [ha,hd,h3] <;> ring <;> simp [Complex.sub_re]
  intro h0
  have hz := z.im_pos
  have hc : (γ 1 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h0
  have hC : (γ 1 0 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr h0
  have hd : denom γ z = (γ 1 0 : ℂ) * z.im * Complex.I := by
    have he : (z : ℂ) = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im _).symm
    rw [ModularGroup.denom_apply, he, hline]
    push_cast
    field_simp <;> ring
  have hnorm : Complex.normSq (denom γ z) = (γ 1 0 : ℝ)^2 * z.im^2 := by
    rw [hd, Complex.normSq_mul, Complex.normSq_I, mul_one, Complex.normSq_mul,
      Complex.normSq_intCast, Complex.normSq_ofReal, pow_two, pow_two]
  constructor
  · have hr : (denom γ z).re = 0 := by rw [hd]; simp [Complex.mul_re, Complex.mul_im]
    have hi : (denom γ z).im = (γ 1 0 : ℝ) * z.im := by
      rw [hd]
      simp [Complex.mul_re, Complex.mul_im]
    have hnum : ((γ 0 0 : ℂ) * z + γ 0 1).im = (γ 0 0 : ℝ) * z.im := by
      simp [Complex.mul_im]
    rw [hre, Complex.div_re, hr, hi, hnum, hnorm, mul_zero, zero_div, zero_add]
    field_simp <;> ring
  intro n D hn hD c u
  have hc' : 0 < c := by
    change 0 < ((γ 1 0).natAbs : ℝ)
    exact_mod_cast Int.natAbs_pos.mpr h0
  have hu : 0 < u := Real.sqrt_pos.mpr (div_pos (γ • z).im_pos hn)
  have hc2 : c^2 = (γ 1 0 : ℝ)^2 := by
    unfold c
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have he : (c*u)^2 = 1/(z.im*n) := by
    have hu2 : u^2 = (γ • z).im/n := Real.sq_sqrt (div_pos (γ • z).im_pos hn).le
    rw [mul_pow, hc2, hu2, ModularGroup.im_smul_eq_div_normSq, hnorm]
    field_simp <;> ring
  obtain ⟨h1,h2⟩ := vertical_scale n D c u z.im hn hD hc' hu hz he
  refine ⟨h1,?_⟩
  have hscale := congrArg Complex.ofReal h2
  rw [Complex.ofReal_mul] at hscale
  rw [mul_right_comm _ (γ 1 0 : ℂ) ((D/n : ℝ) : ℂ), hscale, hd]
  ring

private theorem moment : Input3 := by
  intro s hs k b a d hb
  exact SplitPoisson.eval_K hs hb a d

theorem bridge (h : Input1) : RealVertical.Input2 :=
  combine h poisson_two_axes moment vertical_line

end RealTransform

section



namespace SignedLattice
open NumberField Ideal
noncomputable section
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def sign (t : ℝ) : ℂ := if t < 0 then -1 else 1

lemma signs {s t : ℝ} (h : s*t ≠ 0) : sign s * sign (s*t) = sign t := by
  obtain ⟨hs,ht⟩ := mul_ne_zero_iff.mp h
  rcases lt_or_gt_of_ne hs with hs | hs <;> rcases lt_or_gt_of_ne ht with ht | ht
  · simp [sign, hs, ht, not_lt.mpr (mul_pos_of_neg_of_neg hs ht).le]
  · simp [sign, hs, not_lt.mpr ht.le, mul_neg_of_neg_of_pos hs ht]
  · simp [sign, not_lt.mpr hs.le, ht, mul_neg_of_pos_of_neg hs ht]
  · simp [sign, not_lt.mpr hs.le, not_lt.mpr ht.le, not_lt.mpr (mul_pos hs ht).le]

def weight (e : K →+* ℝ) (ψ : Ideal (𝓞 K) →* ℂ) (a : 𝓞 K) : ℂ :=
  ψ (span {a}) * sign (e a)

theorem periodic (hK : Module.finrank ℚ K = 2) (hN : 1 < N) (e : K →+* ℝ)
    (ψ : Ideal (𝓞 K) →* ℂ)
    (hz : ∀ J, ψ J = 0 ↔ ¬ (absNorm J).Coprime N)
    (hr : ∀ a : 𝓞 K, a ≠ 0 → (N : 𝓞 K) ∣ a - 1 → ψ (span {a}) = sign (e a))
    (x y : 𝓞 K) (hd : (N : 𝓞 K) ∣ x - y) :
    weight e ψ x = weight e ψ y := by
  have ray (a z : 𝓞 K) (ha : (N : 𝓞 K) ∣ a*z - 1) :
      weight e ψ a * ψ (span {z}) = sign (e z) := by
    have hn : a*z ≠ 0 := by
      intro he
      rw [he, zero_sub, dvd_neg] at ha
      have ht : span {(N : 𝓞 K)} = ⊤ :=
        (Ideal.eq_top_iff_one _).mpr (Ideal.mem_span_singleton.mpr ha)
      have h := Ideal.absNorm_eq_one_iff.mpr ht
      rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, hK, pow_two] at h
      nlinarith
    have hn' : e (a : K) * e (z : K) ≠ 0 := by
      rw [← map_mul]
      exact (map_ne_zero e).mpr (fun he => hn (RingOfIntegers.ext he))
    unfold weight
    rw [mul_right_comm, ← map_mul, Ideal.span_singleton_mul_span_singleton, hr _ hn ha]
    change sign (e ((a : K) * (z : K))) * sign (e a) = sign (e z)
    rw [map_mul, mul_comm]
    exact signs hn'
  have aux (a b : 𝓞 K) (hab : (N : 𝓞 K) ∣ a - b) (ha : weight e ψ a ≠ 0) :
      weight e ψ a = weight e ψ b := by
    have hc : (absNorm (span {a})).Coprime N := by
      by_contra hn
      exact ha (by rw [weight, (hz _).mpr hn, zero_mul])
    have hc' : IsCoprime ((absNorm (span {a}) : ℕ) : 𝓞 K) (N : 𝓞 K) := hc.cast
    obtain ⟨u,v,hu⟩ := hc'
    obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem (span {a}))
    rw [hw] at hu
    let z := u*w
    have h1 : (N : 𝓞 K) ∣ a*z - 1 := by
      refine ⟨-v, ?_⟩
      dsimp [z]
      linear_combination hu
    have h2 : (N : 𝓞 K) ∣ b*z - 1 := by
      rw [show b*z - 1 = a*z - 1 - (a-b)*z by ring]
      exact dvd_sub h1 (dvd_mul_of_dvd_left hab z)
    have ea := ray a z h1
    have hn : ψ (span {z}) ≠ 0 := by
      intro h
      rw [h, mul_zero] at ea
      unfold sign at ea
      split at ea <;> norm_num at ea
    exact mul_right_cancel₀ hn (ea.trans (ray b z h2).symm)
  by_cases hx : weight e ψ x = 0
  · by_cases hy : weight e ψ y = 0
    · exact hx.trans hy.symm
    exact (aux y x (by rw [← neg_sub, dvd_neg]; exact hd) hy).symm
  exact aux x y hd hx

end
end SignedLattice

namespace SignedLattice
open NumberField Ideal
noncomputable section
variable {K : Type} [Field K] [NumberField K] {N : ℕ}
variable (J : Ideal (𝓞 K)) (h : (ℤ × ℤ) ≃+ J)

def axis (e : K →+* ℝ) : (ℤ × ℤ) →+ ℝ where
  toFun i := e ((h i).1 : K)
  map_zero' := by rw [map_zero]; exact map_zero e
  map_add' i j := by rw [map_add]; exact map_add e _ _

private theorem coord (p : (ℤ × ℤ) →+ ℝ) (i : ℤ × ℤ) :
    p i = (i.1 : ℝ) * p (1,0) + (i.2 : ℝ) * p (0,1) := by
  have hi : i = i.1 • ((1,0) : ℤ × ℤ) + i.2 • ((0,1) : ℤ × ℤ) := by
    ext <;> simp [zsmul_eq_mul]
  exact (congrArg p hi).trans (by rw [map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul])

theorem determinant (e f : K →+* ℝ) (hne : e ≠ f) :
    let p := axis J h e
    let r := axis J h f
    0 < |r (1,0) * p (0,1) - p (1,0) * r (0,1)| := by
  intro p r
  apply abs_pos.mpr
  intro hd
  have hp (i : ℤ × ℤ) : r (1,0) * p i = p (1,0) * r i := by
    rw [coord p i, coord r i]
    linear_combination (i.2 : ℝ) * hd
  let b := h (1,0)
  have hb : (b.1 : K) ≠ 0 := by
    intro he
    have h0 : h (1,0) = h 0 := by
      rw [map_zero]
      exact Subtype.ext (RingOfIntegers.ext he)
    have hh := h.injective h0
    norm_num at hh
  apply hne
  apply IsFractionRing.ringHom_ext (A := 𝓞 K)
  intro x
  obtain ⟨i,hi⟩ := h.surjective ⟨x * b.1, J.mul_mem_left x b.property⟩
  have hh := hp i
  change f (b.1 : K) * e ((h i).1 : K) = e (b.1 : K) * f ((h i).1 : K) at hh
  rw [hi] at hh
  change f (b.1 : K) * e ((x : K) * (b.1 : K)) =
    e (b.1 : K) * f ((x : K) * (b.1 : K)) at hh
  rw [map_mul, map_mul] at hh
  change e (x : K) = f (x : K)
  apply mul_left_cancel₀ (mul_ne_zero ((map_ne_zero f).mpr hb) ((map_ne_zero e).mpr hb))
  linear_combination hh

theorem lattice_period (hK : Module.finrank ℚ K = 2) (hN : 1 < N) (e : K →+* ℝ)
    (ψ : Ideal (𝓞 K) →* ℂ)
    (hz : ∀ I, ψ I = 0 ↔ ¬ (absNorm I).Coprime N)
    (hr : ∀ a : 𝓞 K, a ≠ 0 → (N : 𝓞 K) ∣ a - 1 → ψ (span {a}) = sign (e a))
    (i j : ℤ × ℤ) : weight e ψ (h (i + N • j)).1 = weight e ψ (h i).1 := by
  apply periodic hK hN e ψ hz hr
  rw [map_add, map_nsmul]
  change (N : 𝓞 K) ∣ ((h i).1 + N • (h j).1) - (h i).1
  rw [add_sub_cancel_left, nsmul_eq_mul]
  exact dvd_mul_right _ _

end
end SignedLattice

namespace SignedLattice
open NumberField Ideal
noncomputable section
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def latticeBasis (hK : Module.finrank ℚ K = 2) (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥) :
    (ℤ × ℤ) ≃+ J := by
  have hr : Module.finrank ℤ (ℤ × ℤ) = Module.finrank ℤ (J.restrictScalars ℤ) := by
    rw [Ideal.finrank_eq_finrank (Module.Free.chooseBasis ℤ (𝓞 K)) J hJ, RingOfIntegers.rank,
      hK, Module.finrank_prod]
    simp
  exact (LinearEquiv.ofFinrankEq (R := ℤ) (ℤ × ℤ) (J.restrictScalars ℤ) hr).toAddEquiv

end
end SignedLattice

namespace SignedLattice
open Function.Periodic Ideal NumberField
noncomputable section
variable {K : Type} [Field K] [NumberField K]

open scoped Classical
set_option maxHeartbeats 800000 in
private theorem norm_identity (hK : Module.finrank ℚ K = 2) (e f : K →+* ℝ) (hef : e ≠ f) :
    ∀ x : 𝓞 K, ((Algebra.norm ℤ x : ℤ) : ℝ) = e (x : K) * f (x : K) := by
  let p := Complex.ofRealHom.comp e
  let q := Complex.ofRealHom.comp f
  have hpq : p ≠ q := by
    intro h
    apply hef
    apply RingHom.ext
    intro x
    exact Complex.ofReal_injective (DFunLike.congr_fun h x)
  have hc : Fintype.card (K →+* ℂ) = 2 := (Embeddings.card K ℂ).trans hK
  intro x
  have he : (Finset.univ : Finset (K →+* ℂ)) = {p,q} := by
    symm
    exact Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hpq, hc])
  have hn : ((Algebra.norm ℤ x : ℤ) : ℝ) = e (x : K) * f (x : K) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_intCast, Complex.ofReal_mul]
    calc
      _ = algebraMap ℚ ℂ (Algebra.norm ℚ (x : K)) := by
        rw [← Algebra.coe_norm_int, map_intCast]
      _ = ∏ φ : K →ₐ[ℚ] ℂ, φ (x : K) := Algebra.norm_eq_prod_embeddings ℚ ℂ (x : K)
      _ = ∏ φ : K →+* ℂ, φ (x : K) :=
        (Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ)
          (fun φ => φ (x : K)) (fun φ => φ (x : K)) (fun _ => rfl)).symm
      _ = _ := by
        rw [he, Finset.prod_insert (by simpa using hpq), Finset.prod_singleton] <;> rfl
  exact hn

theorem shell_integrality (hK : Module.finrank ℚ K = 2) (J : Ideal (𝓞 K))
    (hJ : J ≠ ⊥) (e f : K →+* ℝ) (hef : e ≠ f) (x : J) :
    ∃ n : ℤ, e (x.1 : K) * f (x.1 : K) / absNorm J = n := by
  have hn := norm_identity hK e f hef x.1
  obtain ⟨n, he⟩ := Ideal.absNorm_dvd_norm_of_mem x.property
  have hp : 0 < (absNorm J : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hJ))
  refine ⟨n, ?_⟩
  rw [← hn, he, Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ hp.ne']

structure Form where
  p : (ℤ × ℤ) →+ ℝ
  r : (ℤ × ℤ) →+ ℝ
  M : ℝ
  pos : 0 < M
  integral : ∀ i, ∃ n : ℤ, p i * r i / M = n
  inj : Function.Injective p
  det : 0 < |r (1,0)*p (0,1) - p (1,0)*r (0,1)|

def arithmeticForm (hK : Module.finrank ℚ K = 2) (J : Ideal (𝓞 K))
    (hJ : J ≠ ⊥) (h : (ℤ × ℤ) ≃+ J) (e f : K →+* ℝ) (hef : e ≠ f) : Form where
  p := axis J h e
  r := axis J h f
  M := absNorm J
  pos := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hJ))
  integral i := shell_integrality hK J hJ e f hef (h i)
  inj := by
    intro i j hij
    exact h.injective (Subtype.ext (RingOfIntegers.ext (e.injective hij)))
  det := determinant J h e f hef

namespace Form
variable (L : Form)

def D : ℝ := L.r (1,0)*L.p (0,1) - L.p (1,0)*L.r (0,1)

theorem cross (i j : ℤ × ℤ) :
    ∃ n : ℤ, (L.p i * L.r j + L.p j * L.r i) / L.M = n := by
  obtain ⟨n,h⟩ := L.integral (i+j)
  obtain ⟨a,ha⟩ := L.integral i
  obtain ⟨b,hb⟩ := L.integral j
  rw [map_add,map_add] at h
  refine ⟨n-a-b, ?_⟩
  rw [Int.cast_sub, Int.cast_sub, ← h, ← ha, ← hb]
  ring

theorem multiplier :
    ∃ m : ℤ × ℤ → ℤ × ℤ, Function.Injective m ∧
      ∀ i, L.p (m i) = |L.D| / L.M * L.p i ∧ L.r (m i) = -(|L.D| / L.M * L.r i) := by
  choose A ha using fun i => L.cross i (0,1)
  choose B hb using fun i => L.cross i (1,0)
  let m := fun i => (-A i, B i)
  have hm (i) : L.p (m i) = L.D / L.M * L.p i ∧ L.r (m i) = -(L.D / L.M * L.r i) := by
    rw [coord L.p (m i), coord L.r (m i)]
    simp only [m, Int.cast_neg, ← ha i, ← hb i, D]
    constructor <;> ring
  have hinj : Function.Injective m := by
    intro i j he
    apply L.inj
    apply mul_left_cancel₀ (div_ne_zero (abs_pos.mp L.det) L.pos.ne')
    change L.D / L.M * L.p i = L.D / L.M * L.p j
    rw [← (hm i).1, ← (hm j).1, he]
  by_cases hd : 0 ≤ L.D
  · rw [abs_of_nonneg hd]
    exact ⟨m,hinj,hm⟩
  rw [abs_of_neg (lt_of_not_ge hd)]
  refine ⟨fun i => -(m i), fun i j hij => hinj (neg_injective hij), ?_⟩
  intro i
  rw [map_neg, map_neg, (hm i).1, (hm i).2]
  constructor <;> ring

theorem norm_shift (i j : ℤ × ℤ) (c : ℕ) :
    ∃ n : ℤ, L.p (i+c • j)*L.r (i+c • j) / L.M =
      L.p i * L.r i / L.M + (c : ℝ) * n := by
  obtain ⟨n, hn⟩ := L.cross i j
  obtain ⟨b, hb⟩ := L.integral j
  refine ⟨n + c * b, ?_⟩
  rw [map_add, map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul,
    Int.cast_add, Int.cast_mul, Int.cast_natCast, ← hn, ← hb]
  ring

theorem phase_shift (i j : ℤ × ℤ) (c : ℕ) (a : ℝ) (b : ℤ)
    (hab : a*c = (b : ℝ)) :
    qParam 1 ((a * L.p (i+c • j)*L.r (i+c • j) / L.M : ℝ) : ℂ) =
    qParam 1 ((a * L.p i*L.r i / L.M : ℝ) : ℂ) := by
  obtain ⟨n, hn⟩ := L.norm_shift i j c
  have ht : a * L.p (i+c • j)*L.r (i+c • j) / L.M =
      a * L.p i * L.r i / L.M + ((b*n : ℤ) : ℝ) := by
    rw [Int.cast_mul, ← hab]
    linear_combination a * hn
  rw [ht, qParam, qParam, Complex.ofReal_one, div_one, div_one, Complex.ofReal_add,
    Complex.ofReal_intCast, mul_add, Complex.exp_add, mul_comm _ ((↑(b*n : ℤ)) : ℂ),
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

end Form

theorem weighted_period {N : ℕ} (hK : Module.finrank ℚ K = 2) (hN : 1 < N)
    (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥) (h : (ℤ × ℤ) ≃+ J)
    (e f : K →+* ℝ) (hef : e ≠ f) (ψ : Ideal (𝓞 K) →* ℂ)
    (hz : ∀ I, ψ I = 0 ↔ ¬ (absNorm I).Coprime N)
    (hr : ∀ a : 𝓞 K, a ≠ 0 → (N : 𝓞 K) ∣ a - 1 → ψ (span {a}) = sign (e a))
    (c : ℕ) (hc : N ∣ c) (a : ℝ) (b : ℤ) (hab : a*c = (b : ℝ)) :
    let L := arithmeticForm hK J hJ h e f hef
    let W := fun i => weight e ψ (h i).1 *
      qParam 1 ((a * L.p i * L.r i / L.M : ℝ) : ℂ)
    ∀ i j, W (i+c • j) = W i := by
  intro L W i j
  unfold W
  rw [L.phase_shift i j c a b hab]
  obtain ⟨m,rfl⟩ := hc
  rw [mul_smul, lattice_period J h hK hN e ψ hz hr]

theorem rational_phase (u v : ℤ) (hv : v ≠ 0) (b : ℝ) (hb : b^2 = 1) :
    ∃ m : ℤ, b * ((u : ℝ) / v) * v.natAbs = (m : ℝ) := by
  have h' : b = 1 ∨ b = -1 := by
    have hh : (b-1)*(b+1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hh with h|h
    · left; linarith
    · right; linarith
  rw [Nat.cast_natAbs, Int.cast_abs]
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  rcases lt_or_gt_of_ne hv' with h|h
  · rw [abs_of_neg h]
    rcases h' with rfl|rfl
    · exact ⟨-u, by push_cast; field_simp⟩
    · exact ⟨u, by field_simp⟩
  · rw [abs_of_pos h]
    rcases h' with rfl|rfl
    · exact ⟨u, by field_simp⟩
    · exact ⟨-u, by push_cast; field_simp⟩

end
end SignedLattice





namespace BinarySupport

open Finset

private theorem npair (n : ℕ) (x : ℤ × ℤ) :
    n • x = ((n : ℤ)*x.1, (n : ℤ)*x.2) := by
  apply Prod.ext
  · exact nsmul_eq_mul n x.1
  · exact nsmul_eq_mul n x.2

private theorem zpair (n : ℤ) (x : ℤ × ℤ) :
    n • x = (n*x.1, n*x.2) := by
  apply Prod.ext
  · change n • x.1 = n*x.1; simp [zsmul_eq_mul]
  · change n • x.2 = n*x.2; simp [zsmul_eq_mul]

private theorem shift (C : ℕ) (f : ℤ → ℂ) (hf : ∀ t : ℤ, f (t+C) = f t)
    (z : ℤ) : (∑ i ∈ range C, f (i+z)) = ∑ i ∈ range C, f i := by
  let S (a : ℤ) := ∑ i ∈ range C, f (i+a)
  have step (a : ℤ) : S (a+1) = S a := by
    have h := (Finset.sum_range_succ' (fun i : ℕ => f (i+a)) C).symm.trans
      (Finset.sum_range_succ (fun i : ℕ => f (i+a)) C)
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add,
      show (C : ℤ) + a = a + C by omega, hf] at h
    have h' := add_right_cancel h
    refine Eq.trans ?_ h'
    exact Finset.sum_congr rfl fun i _ => congrArg f (by omega)
  change S z = _
  induction z using Int.induction_on with
  | zero => simp [S]
  | succ n ih => exact (step n).trans ih
  | pred n ih =>
    have h := step (-(n : ℤ) - 1)
    rw [sub_add_cancel] at h
    exact h.symm.trans ih

theorem shift_square (C : ℕ) (f : ℤ × ℤ → ℂ)
    (hf : ∀ i j, f (i + C • j) = f i) (a : ℤ × ℤ) :
    (∑ i ∈ range C ×ˢ range C, f (((i.1 : ℤ),(i.2 : ℤ)) + a)) =
      ∑ i ∈ range C ×ˢ range C, f (i.1,i.2) := by
  rw [Finset.sum_product, Finset.sum_product]
  calc
    _ = ∑ i ∈ range C, ∑ j ∈ range C, f (i+a.1,j) := by
      apply Finset.sum_congr rfl
      intro i _
      refine shift C (fun t => f (i+a.1,t)) ?_ a.2
      intro t
      have h : ((i : ℤ)+a.1,t) + C • ((0,1) : ℤ × ℤ) = (i+a.1,t+C) := by ext <;> simp
      rw [← h, hf]
    _ = _ := by
      refine shift C (fun t => ∑ j ∈ range C, f (t,j)) ?_ a.1
      intro t
      apply Finset.sum_congr rfl
      intro j _
      have h : (t,(j : ℤ)) + C • ((1,0) : ℤ × ℤ) = (t+C,(j : ℤ)) := by ext <;> simp
      rw [← h, hf]

def Q (a b c : ℤ) (x : ℤ × ℤ) : ℤ := a*x.1^2 + b*x.1*x.2 + c*x.2^2
def M (a b c : ℤ) (x : ℤ × ℤ) : ℤ × ℤ :=
  (-b*x.1 - 2*c*x.2, 2*a*x.1 + b*x.2)
def B (x y : ℤ × ℤ) : ℤ := x.1*y.2 - x.2*y.1

/- Only the dual different contributes. No assumption on the primitivity
of the residue weight or on the parity of the modulus is needed. -/
set_option maxHeartbeats 1000000 in
theorem support (a b c k : ℤ) (C : ℕ) (l : ℤ) (hl : l ≠ 0)
    (hc : (C : ℤ) = l * (b^2-4*a*c))
    (χ : ℤ × ℤ → ℂ) (hχ : ∀ i j, χ (i + l • j) = χ i)
    (e : ℤ → ℂ) (he : ∀ x y, e (x+y) = e x * e y)
    (hker : ∀ x, e x = 1 ↔ (C : ℤ) ∣ x)
    (j : ℤ × ℤ)
    (hp : ∀ i t, χ (i+C • t) * e (k*Q a b c (i+C • t) + B (i+C • t) j) =
      χ i * e (k*Q a b c i + B i j))
    (hj : j ∉ Set.range (M a b c)) :
    (∑ i ∈ range C ×ˢ range C,
      χ (i.1,i.2) * e (k*Q a b c (i.1,i.2) + B (i.1,i.2) j)) = 0 := by
  let F (i : ℤ × ℤ) := χ i * e (k*Q a b c i + B i j)
  let S := ∑ i ∈ range C ×ˢ range C, F (i.1,i.2)
  change S = 0
  by_contra hs
  have dvd (t : ℤ × ℤ) : b^2-4*a*c ∣ B t (M a b c j) := by
    let y := l • M a b c t
    have hphase (i) : F (i+y) = F i * e (-l * B t (M a b c j)) := by
      have h : k*Q a b c (i+y) + B (i+y) j =
          k*Q a b c i + B i j + (-l * B t (M a b c j)) +
            (C : ℤ)*(k*(B i t - l*Q a b c t)) := by
        rw [hc]
        simp only [y, Q, B, M, Prod.fst_add, Prod.snd_add, npair, zpair]
        ring
      unfold F
      rw [h, he, (hker _).mpr (dvd_mul_right _ _), mul_one, he, mul_assoc]
      rw [show χ (i+y) = χ i from hχ i _]
    have eq : S * e (-l * B t (M a b c j)) = S := by
      unfold S
      rw [Finset.sum_mul]
      simp_rw [← hphase]
      exact shift_square C F hp y
    have h := (hker _).mp (mul_left_cancel₀ hs (eq.trans (mul_one S).symm))
    rw [hc, neg_mul, dvd_neg] at h
    exact (mul_dvd_mul_iff_left hl).mp h
  obtain ⟨x,hx⟩ := (show b^2-4*a*c ∣ (M a b c j).1 by simpa [B] using dvd (0,-1))
  obtain ⟨y,hy⟩ := (show b^2-4*a*c ∣ (M a b c j).2 by simpa [B] using dvd (1,0))
  have hD : b^2-4*a*c ≠ 0 := by
    intro h
    have h0 : C = 0 := by exact_mod_cast (show (C : ℤ) = 0 by rw [hc,h,mul_zero])
    exact hs (by simp [S, h0])
  apply hj
  refine ⟨(x,y), ?_⟩
  simp only [M] at hx hy
  ext <;> simp only [M] <;> apply mul_left_cancel₀ hD
  · linear_combination b * hx + 2*c * hy
  · linear_combination -2*a * hx - b * hy

end BinarySupport

namespace BinarySupport

open Finset

theorem average_zero (N : ℕ) (χ : ℤ × ℤ → ℂ)
    (hχ : ∀ i t, χ (i+N • t) = χ i)
    (x : ℤ × ℤ) (hx : ∃ t, x = N • t) : χ x = χ 0 := by
  obtain ⟨t, rfl⟩ := hx
  simpa using hχ 0 t

theorem linear_sum (N : ℕ) (e : ℤ → ℂ)
    (he : ∀ x y, e (x+y) = e x * e y)
    (hker : ∀ x, e x = 1 ↔ (N : ℤ) ∣ x)
    (i : ℤ × ℤ) (hi : ¬∃ t, i = N • t) :
    (∑ z ∈ range N ×ˢ range N, e (B i (z.1,z.2))) = 0 := by
  let F t := e (B i t)
  let S := ∑ z ∈ range N ×ˢ range N, F (z.1,z.2)
  have hp (z t : ℤ × ℤ) : F (z + N • t) = F z := by
    have h : B i (z + N • t) = B i z + N * B i t := by
      simp only [B, Prod.fst_add, Prod.snd_add, npair, zpair]
      ring
    unfold F
    rw [h, he, (hker _).mpr (dvd_mul_right _ _), mul_one]
  change S = 0
  by_contra hn
  have hd (t : ℤ × ℤ) : (N : ℤ) ∣ B i t := by
    apply (hker _).mp
    apply mul_left_cancel₀ hn
    rw [mul_one]
    refine Eq.trans ?_ (shift_square N F hp t)
    unfold S
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold F
    rw [← he]
    congr 1
    simp only [B, Prod.fst_add, Prod.snd_add]
    ring
  obtain ⟨x,hx⟩ := (show (N : ℤ) ∣ i.1 by simpa [B] using hd (0,1))
  obtain ⟨y,hy⟩ := (show (N : ℤ) ∣ i.2 by simpa [B] using hd (-1,0))
  apply hi
  exact ⟨(x,y), Prod.ext (by simpa [npair] using hx)
    (by simpa [npair] using hy)⟩

/-- The shift c/N times the inverse polar form annuls the sum away from
the kernel of reduction. Only the original (unshifted) summand is periodic. -/
theorem freeze (N C : ℕ) (hn : 0 < N) (χ f : ℤ × ℤ → ℂ)
    (hχ : ∀ i t, χ (i+N • t) = χ i)
    (e : ℤ → ℂ) (he : ∀ x y, e (x+y) = e x * e y)
    (hker : ∀ x, e x = 1 ↔ (N : ℤ) ∣ x)
    (hp : ∀ i t, χ (i+C • t) = χ i ∧ f (i+C • t) = f i)
    (shift : ∀ z, ∃ t : ℤ × ℤ, ∀ i, f (i+N • t) = f i * e (B i z)) :
    (∑ i ∈ range C ×ˢ range C, χ (i.1,i.2) * f (i.1,i.2)) =
    χ 0 * ∑ i ∈ range C ×ˢ range C, f (i.1,i.2) := by
  let F i := (χ i - χ 0) * f i
  let S := ∑ i ∈ range C ×ˢ range C, F (i.1,i.2)
  have hp' (i t) : F (i+C • t) = F i := by
    unfold F
    rw [(hp i t).1, (hp i t).2]
  have hav (z : ℤ × ℤ) :
      (∑ i ∈ range C ×ˢ range C, F (i.1,i.2) * e (B (i.1,i.2) z)) = S := by
    obtain ⟨t,ht⟩ := shift z
    refine Eq.trans ?_ (shift_square C F hp' (N • t))
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold F
    rw [hχ, ht, mul_assoc]
  have hz : (∑ _z ∈ range N ×ˢ range N, S) = 0 := by
    calc
      _ = ∑ z ∈ range N ×ˢ range N, ∑ i ∈ range C ×ˢ range C,
          F (i.1,i.2) * e (B (i.1,i.2) (z.1,z.2)) :=
        Finset.sum_congr rfl fun z _ => (hav (z.1,z.2)).symm
      _ = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [← Finset.mul_sum]
        by_cases hi : ∃ t : ℤ × ℤ, ((i.1 : ℤ),(i.2 : ℤ)) = N • t
        · simp [F, average_zero N χ hχ _ hi]
        rw [linear_sum N e he hker _ hi, mul_zero]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_range] at hz
  have hz0 : ((N*N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (mul_pos hn hn).ne'
  have hs := (mul_eq_zero.mp hz).resolve_left hz0
  unfold S F at hs
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
  exact sub_eq_zero.mp hs

end BinarySupport

namespace BinarySupport

open Finset

private theorem period_Q (a b c k : ℤ) (C : ℕ) (e : ℤ → ℂ)
    (he : ∀ x y, e (x+y) = e x * e y)
    (heC : ∀ x, e x = 1 ↔ (C : ℤ) ∣ x)
    (i v : ℤ × ℤ) :
    e (k*Q a b c (i+C • v)) = e (k*Q a b c i) := by
  have h : k*Q a b c (i+C • v) = k*Q a b c i + C *
      (k * (B i (M a b c v) + C * Q a b c v)) := by
    simp only [Q, M, B, Prod.fst_add, Prod.snd_add, npair, zpair]
    ring
  rw [h, he, (heC _).mpr (dvd_mul_right _ _), mul_one]

set_option maxHeartbeats 900000 in
theorem freeze_quadratic (N C : ℕ) (hn : 0 < N) (a b c k l : ℤ)
    (hN : (C : ℤ) = (l*N*(b^2-4*a*c))*N)
    (hpos : 0 < C) (hk : IsCoprime (N : ℤ) k)
    (χ : ℤ × ℤ → ℂ) (hχ : ∀ i t, χ (i+N • t) = χ i)
    (e : ℤ → ℂ) (he : ∀ x y, e (x+y) = e x * e y)
    (heC : ∀ x, e x = 1 ↔ (C : ℤ) ∣ x) :
    (∑ i ∈ range C ×ˢ range C, χ (i.1,i.2) * e (k*Q a b c (i.1,i.2))) =
      χ 0 * ∑ i ∈ range C ×ˢ range C, e (k*Q a b c (i.1,i.2)) := by
  let L : ℤ := l*N*(b^2-4*a*c)
  have hL : L ≠ 0 := by
    intro h
    have h' : (C : ℤ) = L*N := hN
    rw [h, zero_mul] at h'
    omega
  let E (z : ℤ) := e (L*(k*z))
  have hE (x y : ℤ) : E (x+y) = E x * E y := by
    unfold E
    rw [mul_add, mul_add, he]
  have hker (z : ℤ) : E z = 1 ↔ (N : ℤ) ∣ z := by
    unfold E
    rw [heC, show (C : ℤ) = L*N from hN, mul_dvd_mul_iff_left hL]
    exact ⟨hk.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩
  apply freeze N C hn χ (fun i => e (k*Q a b c i)) hχ E hE hker
  · intro i t
    refine ⟨?_, period_Q a b c k C e he heC i t⟩
    have hh : C • t = N • (L • t) := by
      ext <;> simp only [npair, zpair, 
        show (C : ℤ) = L*N from hN] <;> ring
    rw [hh, hχ]
  intro z
  refine ⟨l • M a b c z, fun i => ?_⟩
  have ht : k*Q a b c (i + N • l • M a b c z) =
      k*Q a b c i + L*(k*B i z) + C*(-k*l*Q a b c z) := by
    rw [hN]
    simp only [L, Q, B, M, Prod.fst_add, Prod.snd_add, npair, zpair]
    ring
  dsimp only [E]
  rw [ht, he, (heC _).mpr (dvd_mul_right _ _), mul_one, he]

theorem complete_phase (a b c k d r : ℤ) (C : ℕ)
    (hr : k*d = 1 + C*r) (i x : ℤ × ℤ) :
    k*Q a b c (i-d • x) + B (i-d • x) (M a b c x) =
      k*Q a b c i + -d*Q a b c x + C*(r*(d*Q a b c x - B i (M a b c x))) := by
  simp only [Q, B, M, Prod.fst_sub, Prod.snd_sub, npair, zpair]
  linear_combination (d*(a*x.1^2+b*x.1*x.2+c*x.2^2) -
    (i.1*(2*a*x.1+b*x.2) - i.2*(-b*x.1-2*c*x.2))) * hr

end BinarySupport

namespace BinarySupport

open Finset

set_option maxHeartbeats 900000 in
theorem weighted (N C : ℕ) (hn : 0 < N) (a b c k d l r : ℤ)
    (hN : (C : ℤ) = (l*N*(b^2-4*a*c))*N)
    (hpos : 0 < C) (hk : IsCoprime (N : ℤ) k)
    (hr : k*d = 1 + C*r)
    (χ : ℤ × ℤ → ℂ) (hχ : ∀ i t, χ (i+N • t) = χ i)
    (e : ℤ → ℂ) (he : ∀ x y, e (x+y) = e x * e y)
    (heC : ∀ x, e x = 1 ↔ (C : ℤ) ∣ x) (x : ℤ × ℤ) :
    (∑ i ∈ range C ×ˢ range C, χ (i.1,i.2) *
      e (k*Q a b c (i.1,i.2) + B (i.1,i.2) (M a b c x))) =
      χ (-(d • x)) * e (-d*Q a b c x) *
        ∑ i ∈ range C ×ˢ range C, e (k*Q a b c (i.1,i.2)) := by
  let F (i : ℤ × ℤ) := χ i * e (k*Q a b c i + B i (M a b c x))
  have hp (i v : ℤ × ℤ) : F (i+C • v) = F i := by
    have hh : C • v = N • ((l*N*(b^2-4*a*c)) • v) := by
      ext <;> simp only [npair, zpair, hN] <;> ring
    have hx : χ (i+C • v) = χ i := by rw [hh, hχ]
    have hb : B (i+C • v) (M a b c x) = B i (M a b c x) + C * B v (M a b c x) := by
      simp only [B, Prod.fst_add, Prod.snd_add, npair, zpair]
      ring
    unfold F
    rw [hx, he, period_Q a b c k C e he heC, hb, he _ ((C : ℤ)*_),
      (heC _).mpr (dvd_mul_right _ _), mul_one, he]
  let w (i : ℤ × ℤ) := χ (i-d • x)
  have hw (i t) : w (i+N • t) = w i := by
    unfold w
    rw [show i+N • t-d • x = i-d • x+N • t by abel, hχ]
  refine (shift_square C F hp (-(d • x))).symm.trans ?_
  calc
    _ = e (-d*Q a b c x) * ∑ i ∈ range C ×ˢ range C,
        w (i.1,i.2) * e (k*Q a b c (i.1,i.2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold F w
      rw [← sub_eq_add_neg, complete_phase a b c k d r C hr, he,
        (heC _).mpr (dvd_mul_right _ _), mul_one, he]
      ring
    _ = _ := by
      rw [freeze_quadratic N C hn a b c k l hN hpos hk w hw e he heC]
      simp only [w, zero_sub]
      ring

end BinarySupport

namespace BinarySupport
open Finset

theorem full (N C : ℕ) (hn : 0 < N) (a b c k d l r : ℤ)
    (hN : (C : ℤ) = (l*N*(b^2-4*a*c))*N)
    (hpos : 0 < C) (hk : IsCoprime (N : ℤ) k)
    (hr : k*d = 1 + C*r)
    (χ : ℤ × ℤ → ℂ) (hχ : ∀ i t, χ (i+N • t) = χ i)
    (e : ℤ → ℂ) (he : ∀ x y, e (x+y) = e x * e y)
    (heC : ∀ x, e x = 1 ↔ (C : ℤ) ∣ x) :
    let G := fun j => ∑ i ∈ range C ×ˢ range C, χ (i.1,i.2) *
      e (k*Q a b c (i.1,i.2) + B (i.1,i.2) j)
    (∀ i t, χ (i+C • t) * e (k*Q a b c (i+C • t)) = χ i * e (k*Q a b c i)) ∧
    (∀ x, G (M a b c x) = χ (-(d • x)) * e (-d*Q a b c x) *
      ∑ i ∈ range C ×ˢ range C, e (k*Q a b c (i.1,i.2))) ∧
    (∀ j, j ∉ Set.range (M a b c) → G j = 0) := by
  intro G
  have hper (i t : ℤ × ℤ) : χ (i+C • t) = χ i := by
    have h : C • t = N • ((l*N*(b^2-4*a*c)) • t) := by
      ext <;> simp only [npair, zpair, hN] <;> ring
    rw [h, hχ]
  refine ⟨fun i t => by rw [hper, period_Q a b c k C e he heC],
    weighted N C hn a b c k d l r hN hpos hk hr χ hχ e he heC, ?_⟩
  intro j hj
  let m : ℤ := l*N*N
  have hm : (C : ℤ) = m * (b^2-4*a*c) := by unfold m; rw [hN]; ring
  have hm' : m ≠ 0 := by
    intro h
    rw [h,zero_mul] at hm
    omega
  refine support a b c k C m hm' hm χ ?_ e he heC j ?_ hj
  · intro i t
    have h : m • t = N • ((l*N) • t) := by
      ext <;> simp only [m, npair, zpair] <;> ring
    rw [h, hχ]
  intro i t
  have h : B (i+C • t) j = B i j + C * B t j := by
    simp only [B, Prod.fst_add, Prod.snd_add, npair, zpair]
    ring
  rw [hper, he, period_Q a b c k C e he heC, h, he _ ((C : ℤ)*_),
    (heC _).mpr (dvd_mul_right _ _), mul_one, he]

end BinarySupport
namespace RealScalar

open NumberField Ideal
open scoped Classical
noncomputable section

def δ (n : ℤ) : ℂ := if (n : ZMod 3) = 1 then 1 else -1

private theorem mod_three (x : ZMod 3) (h : x ≠ 0) : x = 1 ∨ x = -1 := by
  revert x
  decide

private theorem delta_mul (m n : ℤ) (hm : (m : ZMod 3) ≠ 0) (hn : (n : ZMod 3) ≠ 0) :
    δ (m*n) = δ m * δ n := by
  have h : (-1 : ZMod 3) ≠ 1 := by decide
  unfold δ
  rw [Int.cast_mul]
  rcases mod_three _ hm with h₁|h₁ <;> rcases mod_three _ hn with h₂|h₂ <;>
    simp [h₁, h₂, h]

private theorem delta_sq (m : ℤ) : δ m * δ m = 1 := by
  unfold δ
  split <;> norm_num

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def PrimeData (N : ℕ) (ψ : Ideal (𝓞 K) →* ℂ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ p ∣ N →
    let D := span {(p : 𝓞 K)}
    let d := if p % 3 = 1 then (1 : ℂ) else -1
    (D.IsPrime ∧ ψ D = -d) ∨
    (ψ D = d ∧ ∃ A B : Ideal (𝓞 K), A ≠ B ∧ absNorm A = p ∧ absNorm B = p ∧ A*B = D)

def SplitData (K : Type) [Field K] [NumberField K] (N : ℕ) (χ : ℕ →* ℂ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ p ∣ N →
    χ p = if (span {(p : 𝓞 K)}).IsPrime then -1 else 1

theorem natural (hN : 1 < N) (h3 : 3 ∣ N) (ψ : Ideal (𝓞 K) →* ℂ)
    (hψ : PrimeData N ψ) (χ : ℕ →* ℂ) (hχ : SplitData K N χ)
    (n : ℕ) (hn : n.Coprime N) :
    ψ (span {(n : 𝓞 K)}) = δ n * χ n := by
  have nz (u : ℕ) (hu : u.Coprime N) : ((u : ℤ) : ZMod 3) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3) h h3 hu
  induction n using Nat.recOnMul with
  | zero =>
    rw [Nat.coprime_zero_left] at hn
    omega
  | one => simp [δ, show ψ ⊤ = 1 by rw [← Ideal.one_eq_top, map_one]]
  | prime p hp =>
    have hpn := hp.coprime_iff_not_dvd.mp hn
    have he : δ p = (if p % 3 = 1 then (1 : ℂ) else -1) := by
      have hh : (p : ZMod 3) = 1 ↔ p % 3 = 1 := by
        simpa using ZMod.natCast_eq_natCast_iff' p 1 3
      simp only [δ, Int.cast_natCast, hh]
    rw [he, hχ p hp hpn]
    rcases hψ p hp hpn with ⟨h, hv⟩ | ⟨hv,A,B,hab,ha,hb,heq⟩
    · rw [if_pos h, hv, mul_neg_one]
    have hd : ¬ (span {(p : 𝓞 K)}).IsPrime := by
      intro hi
      have hm := hi.isMaximal (by
        rw [Ne, Ideal.span_singleton_eq_bot]
        exact Nat.cast_ne_zero.mpr hp.ne_zero)
      have ha' : A ≠ ⊤ := fun h => hp.ne_one (ha.symm.trans (Ideal.absNorm_eq_one_iff.mpr h))
      have hb' : B ≠ ⊤ := fun h => hp.ne_one (hb.symm.trans (Ideal.absNorm_eq_one_iff.mpr h))
      rw [← heq] at hm
      exact hab ((hm.eq_of_le ha' Ideal.mul_le_left).symm.trans
        (hm.eq_of_le hb' Ideal.mul_le_right))
    rw [if_neg hd, hv, mul_one]
  | mul a b ia ib =>
    obtain ⟨ha,hb⟩ := Nat.coprime_mul_iff_left.mp hn
    rw [Nat.cast_mul, ← Ideal.span_singleton_mul_span_singleton, map_mul,
      ia ha, ib hb, map_mul, Nat.cast_mul, delta_mul _ _ (nz a ha) (nz b hb)]
    ring

theorem scalar (hN : 1 < N) (h3 : 3 ∣ N) (ψ : Ideal (𝓞 K) →* ℂ)
    (hψ : PrimeData N ψ) (χ : ℕ →* ℂ) (hχ : SplitData K N χ)
    (W : ℤ → ℂ) (hm : ∀ a b, W (a*b) = W a * W b)
    (hv : ∀ a : ℕ, W a = ψ (span {(a : 𝓞 K)}))
    (ho : W (-1) = -1)
    (hp : ∀ a b, (N : ℤ) ∣ a-b → W a = W b)
    (k d : ℤ) (hd : (N : ℤ) ∣ k*d-1)
    (C : ℕ) (L G : ℂ) (hG : G = (C : ℂ)*L*χ k.natAbs) :
    W (-d) * G = -δ d * C * L := by
  obtain ⟨r,hr⟩ := hd
  have hkd : k*d = 1 + N*r := by linear_combination hr
  have hcop : IsCoprime k (N : ℤ) :=
    ⟨d,-r,by linear_combination hr⟩
  have hc : k.natAbs.Coprime N := by
    simpa using Int.isCoprime_iff_nat_coprime.mp hcop
  have hcast : (N : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h3
  have hkd' := congrArg (Int.cast : ℤ → ZMod 3) hkd
  simp only [Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_natCast,
    hcast, zero_mul, add_zero] at hkd'
  have hk : (k : ZMod 3) ≠ 0 := left_ne_zero_of_mul_eq_one hkd'
  have hdd : (d : ZMod 3) ≠ 0 := right_ne_zero_of_mul_eq_one hkd'
  have he : δ d * δ k = 1 := by
    rw [mul_comm, ← delta_mul k d hk hdd]
    simp [δ, hkd']
  have hw : W k = δ k * χ k.natAbs := by
    have h := (hv k.natAbs).trans (natural hN h3 ψ hψ χ hχ _ hc)
    rw [Int.natCast_natAbs] at h
    rcases le_total 0 k with hpos|hneg
    · rwa [abs_of_nonneg hpos] at h
    rw [abs_of_nonpos hneg, ← neg_one_mul k, hm, ho, delta_mul _ _ (by decide) hk] at h
    have hm1 : δ (-1) = -1 := if_neg (by decide)
    rw [hm1, neg_one_mul, neg_one_mul, neg_mul, neg_inj] at h
    exact h
  have hinv : W (-d) * W k = -1 := by
    rw [← hm, ← ho]
    exact hp _ _ ⟨-r, by linear_combination -hr⟩
  have hprod : W (-d) * χ k.natAbs = -δ d := by
    rw [hw] at hinv
    calc
      _ = (δ d * δ k) * (W (-d) * χ k.natAbs) := by rw [he, one_mul]
      _ = δ d * (W (-d) * (δ k * χ k.natAbs)) := by ring
      _ = _ := by rw [hinv, mul_neg_one]
  rw [hG]
  linear_combination (C : ℂ) * L * hprod

end
end RealScalar
namespace SignedLattice
open BinarySupport NumberField Ideal
noncomputable section

theorem oriented {K : Type} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥)
    (e f : K →+* ℝ) (hef : e ≠ f) :
    ∃ h : (ℤ × ℤ) ≃+ J, 0 < (arithmeticForm hK J hJ h e f hef).D := by
  let h := latticeBasis hK J hJ
  let L := arithmeticForm hK J hJ h e f hef
  have hd : 0 < |L.D| := L.det
  rcases lt_or_gt_of_ne (abs_pos.mp hd) with hl | hl
  · let h' : (ℤ × ℤ) ≃+ J := AddEquiv.prodComm.trans h
    refine ⟨h', ?_⟩
    change 0 < L.r (0,1) * L.p (1,0) - L.p (0,1) * L.r (1,0)
    unfold Form.D at hl
    linarith
  · exact ⟨h,hl⟩

namespace Form

structure Coeff (L : Form) where
  a : ℤ
  b : ℤ
  c : ℤ
  ha : L.p (1,0) * L.r (1,0) / L.M = a
  hb : (L.p (1,0) * L.r (0,1) + L.p (0,1) * L.r (1,0)) / L.M = b
  hc : L.p (0,1) * L.r (0,1) / L.M = c

theorem coeff_exists (L : Form) : Nonempty (Coeff L) := by
  obtain ⟨a,ha⟩ := L.integral (1,0)
  obtain ⟨b,hb⟩ := L.cross (1,0) (0,1)
  obtain ⟨c,hc⟩ := L.integral (0,1)
  exact ⟨⟨a,b,c,ha,hb,hc⟩⟩

namespace Coeff
variable {L : Form} (q : Coeff L)

theorem norm_form (i : ℤ × ℤ) :
    L.p i * L.r i / L.M = (Q q.a q.b q.c i : ℝ) := by
  rw [coord L.p i, coord L.r i]
  unfold Q
  push_cast
  rw [← q.ha, ← q.hb, ← q.hc]
  ring

theorem discr : ((q.b^2-4*q.a*q.c : ℤ) : ℝ) = (L.D / L.M)^2 := by
  push_cast
  rw [← q.ha, ← q.hb, ← q.hc]
  unfold D
  ring

theorem multiplier (i : ℤ × ℤ) :
    L.p (BinarySupport.M q.a q.b q.c i) = L.D / L.M * L.p i ∧
    L.r (BinarySupport.M q.a q.b q.c i) = -(L.D / L.M * L.r i) := by
  rw [coord L.p (BinarySupport.M _ _ _ i), coord L.r (BinarySupport.M _ _ _ i),
    coord L.p i, coord L.r i]
  unfold BinarySupport.M D
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_add, Int.cast_ofNat,
    ← q.ha, ← q.hb, ← q.hc]
  constructor <;> ring

theorem injection : Function.Injective (BinarySupport.M q.a q.b q.c) := by
  intro x y h
  apply L.inj
  apply mul_left_cancel₀ (div_ne_zero (show L.D ≠ 0 from abs_pos.mp L.det) L.pos.ne')
  rw [← (q.multiplier x).1, ← (q.multiplier y).1, h]

end Coeff

theorem alternating (L : Form) (i j : ℤ × ℤ) :
    L.r i * L.p j - L.p i * L.r j = L.D * (B i j : ℝ) := by
  rw [coord L.p i, coord L.r i, coord L.p j, coord L.r j]
  unfold D B
  push_cast
  ring

end Form
end
end SignedLattice

namespace SignedLattice
open Function.Periodic NumberField Ideal BinarySupport
noncomputable section

def root (C : ℕ) (n : ℤ) : ℂ := qParam 1 ((n : ℂ) / C)

theorem root_add (C : ℕ) (m n : ℤ) : root C (m+n) = root C m * root C n := by
  simp only [root, qParam, Complex.ofReal_one, div_one, Int.cast_add, add_div,
    mul_add, Complex.exp_add]

theorem root_ker {C : ℕ} (hc : 0 < C) (n : ℤ) :
    root C n = 1 ↔ (C : ℤ) ∣ n := by
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have h0 : (C : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hh : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hp) Complex.I_ne_zero
  rw [root, qParam, Complex.ofReal_one, div_one, Complex.exp_eq_one_iff,
    mul_comm (2 * (Real.pi : ℂ) * Complex.I)]
  constructor
  · rintro ⟨k,hk⟩
    have h := (div_eq_iff h0).mp (mul_right_cancel₀ hh hk)
    rw [mul_comm] at h
    refine ⟨k, ?_⟩
    exact_mod_cast h
  · rintro ⟨k,rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    rw [mul_div_cancel_left₀ _ h0]

namespace Form
variable {L : Form} (q : Coeff L)

def phaseWeight (L : Form) (χ : ℤ × ℤ → ℂ) (u : ℝ) (i : ℤ × ℤ) : ℂ :=
  χ i * qParam 1 ((u * L.p i * L.r i / L.M : ℝ) : ℂ)

def gauss (L : Form) (χ : ℤ × ℤ → ℂ) (u : ℝ) (C : ℕ) (j : ℤ × ℤ) : ℂ :=
  ∑ i ∈ Finset.range C ×ˢ Finset.range C,
    phaseWeight L χ u (i.1,i.2) * qParam 1
      (((L.r (i.1,i.2) * L.p j - L.p (i.1,i.2) * L.r j) / (|L.D| * C) : ℝ) : ℂ)

theorem phase_eq {C : ℕ} (hC : 0 < C) (χ : ℤ × ℤ → ℂ) (u : ℝ) (k : ℤ)
    (hu : u * C = (k : ℝ)) (i : ℤ × ℤ) :
    phaseWeight L χ u i = χ i * root C (k * Q q.a q.b q.c i) := by
  have hp : (C : ℝ) ≠ 0 := by exact_mod_cast hC.ne'
  have hh : u * L.p i * L.r i / L.M = ((k * Q q.a q.b q.c i : ℤ) : ℝ) / C := by
    rw [Int.cast_mul, ← q.norm_form, ← hu]
    field_simp
  unfold phaseWeight root
  rw [hh, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_intCast]

theorem polar_eq (L : Form) (hd : 0 < L.D) (C : ℕ) (i j : ℤ × ℤ) :
    qParam 1 (((L.r i*L.p j - L.p i*L.r j) / (|L.D| * C) : ℝ) : ℂ) =
      root C (B i j) := by
  unfold root
  rw [L.alternating, abs_of_pos hd, mul_div_mul_left _ _ hd.ne',
    Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_intCast]

theorem transfer (hd : 0 < L.D) (N C : ℕ) (hn : 0 < N) (k d l r : ℤ)
    (hN : (C : ℤ) = (l*N*(q.b^2-4*q.a*q.c))*N)
    (hpos : 0 < C) (hk : IsCoprime (N : ℤ) k) (hr : k*d = 1 + C*r)
    (χ : ℤ × ℤ → ℂ) (hχ : ∀ i t, χ (i+N • t) = χ i)
    (u v : ℝ) (hu : u*C = (k : ℝ)) (hv : v*C = -(d : ℝ))
    (w : ℂ) (hw : ∀ x, χ (-(d • x)) = w * χ x) :
    (∀ i t, phaseWeight L χ u (i+C • t) = phaseWeight L χ u i) ∧
    (∀ x, gauss L χ u C (BinarySupport.M q.a q.b q.c x) =
      (w * ∑ i ∈ Finset.range C ×ˢ Finset.range C, root C (k * Q q.a q.b q.c (i.1,i.2))) *
        phaseWeight L χ v x) ∧
    ∀ j, j ∉ Set.range (BinarySupport.M q.a q.b q.c) → gauss L χ u C j = 0 := by
  obtain ⟨hper,hval,hoff⟩ := BinarySupport.full N C hn q.a q.b q.c k d l r hN hpos hk hr
    χ hχ (root C) (root_add C) (root_ker hpos)
  have hg (j : ℤ × ℤ) : gauss L χ u C j =
      ∑ i ∈ Finset.range C ×ˢ Finset.range C, χ (i.1,i.2) *
        root C (k * Q q.a q.b q.c (i.1,i.2) + B (i.1,i.2) j) := by
    unfold gauss
    apply Finset.sum_congr rfl
    intro i _
    rw [phase_eq q hpos χ u k hu, polar_eq L hd, root_add, mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · intro i t
    simp only [phase_eq q hpos χ u k hu]
    exact hper i t
  · intro x
    have hv' : v * C = ((-d : ℤ) : ℝ) := by rw [Int.cast_neg, hv]
    have hx := hval x
    dsimp only at hx
    rw [hg, hx, hw, phase_eq q hpos χ v (-d) hv']
    ring
  · intro j hj
    rw [hg]
    exact hoff j hj

end Form
end
end SignedLattice

namespace SignedLattice
open Function.Periodic NumberField Ideal BinarySupport RealScalar
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem weight_mul (hN : 1 < N) (e : K →+* ℝ) (ψ : Ideal (𝓞 K) →* ℂ)
    (hz : ∀ I, ψ I = 0 ↔ ¬ (absNorm I).Coprime N) (x y : 𝓞 K) :
    weight e ψ (x*y) = weight e ψ x * weight e ψ y := by
  have h0 : weight e ψ 0 = 0 := by
    have hs : ψ (span {(0 : 𝓞 K)}) = 0 := (hz _).mpr (by simpa using hN.ne')
    rw [weight, hs, zero_mul]
  by_cases hx : x = 0
  · simp [hx,h0]
  by_cases hy : y = 0
  · simp [hy,h0]
  have hs := signs (mul_ne_zero ((map_ne_zero e).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hx))
    ((map_ne_zero e).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hy)))
  have he : sign (e ((x*y : 𝓞 K) : K)) = sign (e x) * sign (e y) := by
    change sign (e ((x : K) * (y : K))) = _
    rw [map_mul, ← hs, ← mul_assoc]
    have hh : sign (e x) * sign (e x) = 1 := by unfold sign; split <;> norm_num
    rw [hh, one_mul]
  unfold weight
  rw [he, ← Ideal.span_singleton_mul_span_singleton, map_mul]
  ring

theorem weight_scalar (hK : Module.finrank ℚ K = 2) (hN : 1 < N) (h3 : 3 ∣ N)
    (e : K →+* ℝ) (ψ : Ideal (𝓞 K) →* ℂ)
    (hz : ∀ I, ψ I = 0 ↔ ¬ (absNorm I).Coprime N)
    (hr : ∀ a : 𝓞 K, a ≠ 0 → (N : 𝓞 K) ∣ a - 1 → ψ (span {a}) = sign (e a))
    (hp : PrimeData N ψ) (χ : ℕ →* ℂ) (hχ : SplitData K N χ)
    (k d : ℤ) (hd : (N : ℤ) ∣ k*d-1) (C : ℕ) (L G : ℂ)
    (hG : G = (C : ℂ) * L * χ k.natAbs) :
    weight e ψ ((-d : ℤ) : 𝓞 K) * G = -δ d * C * L := by
  refine RealScalar.scalar hN h3 ψ hp χ hχ (fun n => weight e ψ (n : 𝓞 K))
    ?_ ?_ ?_ ?_ k d hd C L G hG
  · intro a b
    rw [Int.cast_mul, weight_mul hN e ψ hz]
  · intro a
    rw [Int.cast_natCast, weight]
    have h : e ((a : 𝓞 K) : K) = (a : ℝ) := by
      change e (algebraMap (𝓞 K) K (a : 𝓞 K)) = _
      rw [map_natCast, map_natCast]
    rw [h, sign, if_neg (not_lt.mpr (Nat.cast_nonneg _)), mul_one]
  · simp [weight, sign]; rw [← Ideal.one_eq_top,map_one]
  · intro a b hab
    apply periodic hK hN e ψ hz hr
    obtain ⟨l,hl⟩ := hab
    refine ⟨(l : 𝓞 K), ?_⟩
    simpa using congrArg (fun z : ℤ => (z : 𝓞 K)) hl

theorem direction (b : ℝ) (hb : b^2 = 1) (c : ℤ) (hc : c ≠ 0) :
    ∃ w : ℤ, (w = 1 ∨ w = -1) ∧ b * c.natAbs = (w : ℝ)*c := by
  have h : b = 1 ∨ b = -1 := by
    rcases mul_eq_zero.mp (show (b-1)*(b+1) = 0 by nlinarith) with h | h
    · left; linarith
    · right; linarith
  rw [Nat.cast_natAbs, Int.cast_abs]
  have h' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  rcases lt_or_gt_of_ne h' with ht | ht
  · rw [abs_of_neg ht]
    rcases h with rfl | rfl
    · exact ⟨-1, Or.inr rfl, by simp⟩
    · exact ⟨1, Or.inl rfl, by simp⟩
  · rw [abs_of_pos ht]
    rcases h with rfl | rfl
    · exact ⟨1, Or.inl rfl, by simp⟩
    · exact ⟨-1, Or.inr rfl, by simp⟩

theorem match_delta (b : ℝ) (hsq : b^2 = 1) (c d w : ℤ) (hd : (d : ZMod 3) ≠ 0)
    (hw : w = 1 ∨ w = -1) (h : b * c.natAbs = (w : ℝ)*c) (L : ℝ) :
    -δ (w*d) * c.natAbs * (L : ℂ) =
      -(b : ℂ) * c * (L : ℂ) * δ d := by
  have hw2 : (w : ℝ)^2 = 1 := by rcases hw with rfl|rfl <;> norm_num
  have hC : (w : ℝ) * c.natAbs = b*c := by
    linear_combination (b*w)*h - (w*c.natAbs)*hsq + (b*c)*hw2
  have hδ : δ (w*d) = (w : ℂ) * δ d := by
    rcases hw with rfl|rfl
    · simp
    · have hm : (d : ZMod 3) = 1 ∨ (d : ZMod 3) = -1 := by
        revert hd
        generalize (d : ZMod 3) = x
        decide +revert
      rcases hm with hm|hm <;>
        simp [δ, hm, show (-1 : ZMod 3) ≠ 1 by decide]
  have ht : (w : ℂ) * c.natAbs = (b : ℂ)*c := by simpa only [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_natCast] using congrArg Complex.ofReal hC
  rw [hδ]
  linear_combination -(δ d * (L : ℂ)) * ht
end
end SignedLattice

namespace SignedLattice
open MeasureTheory UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup Function.Periodic
open Ideal (absNorm span)
open scoped Classical ModularForm MatrixGroups NumberField

def Target : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
  ∀ (e f : K →+* ℝ), e ≠ f →
  ∀ (N : ℕ) (ψ : Ideal (𝓞 K) →* ℂ),
    (1 < N ∧ 3 ∣ N ∧
      (∀ I, ψ I = 0 ↔ ¬ (absNorm I).Coprime N) ∧
      (∃ m : ℕ, 0 < m ∧ ∀ I, ψ I = 0 ∨ ψ I ^ m = 1) ∧
      (∀ x : 𝓞 K, x ≠ 0 → (N : 𝓞 K) ∣ x - 1 →
        ψ (span {x}) = if e (x : K) < 0 then -1 else 1) ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ N →
        let D := span {(p : 𝓞 K)}
        let d := if p % 3 = 1 then (1 : ℂ) else -1
        (D.IsPrime ∧ ψ D = -d) ∨
        (ψ D = d ∧ ∃ A B : Ideal (𝓞 K), A ≠ B ∧ absNorm A = p ∧ absNorm B = p ∧ A*B = D))) →
  ∃ M : ℕ, 0 < M ∧ 3 ∣ M ∧ ∀ J : Ideal (𝓞 K), J ≠ ⊥ → (absNorm J).Coprime N →
  ∃ h : (ℤ × ℤ) ≃+ J,
  let p := fun i => e ((h i).1 : K)
  let r := fun i => f ((h i).1 : K)
  let B := fun i j => r i * p j - p i * r j
  let D := |B (1,0) (0,1)|
  let A := fun (a : ℝ) i => ψ (span {(h i).1}) * (if p i < 0 then -1 else 1) *
    qParam 1 (a * p i * r i / absNorm J)
  0 < D ∧ (∀ i, ∃ n : ℤ, p i * r i / absNorm J = n) ∧
  ∀ γ ∈ Gamma0 M, γ 1 0 ≠ 0 →
  let c := (γ 1 0).natAbs
  let d := γ 1 1
  let L := D / absNorm J
  ∃ m : ℤ × ℤ → ℤ × ℤ, Function.Injective m ∧
  (∀ i, p (m i) = L * p i ∧ r (m i) = -(L * r i)) ∧
  ∀ b : ℝ, b ^ 2 = 1 →
  let W := A (b * ((γ 0 0 : ℝ) / γ 1 0))
  let G := fun j => ∑ i ∈ Finset.range c ×ˢ Finset.range c,
    W (i.1, i.2) * qParam 1 (B (i.1, i.2) j / (D * c))
  (∀ i j, W (i + c • j) = W i) ∧
  (∀ i, G (m i) = -(b : ℂ) * γ 1 0 * L * (if (d : ZMod 3) = 1 then 1 else -1) *
    A (b * (-(d : ℝ) / γ 1 0)) i) ∧
  ∀ j, j ∉ Set.range m → G j = 0


end SignedLattice

namespace SignedLattice
open NumberField Ideal BinarySupport RealScalar CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped Classical MatrixGroups
noncomputable section
variable {K : Type} [Field K] [NumberField K]

def bareSum {L : Form} (q : Form.Coeff L) (C : ℕ) (k : ℤ) : ℂ :=
  ∑ i ∈ Finset.range C ×ˢ Finset.range C, root C (k * Q q.a q.b q.c (i.1,i.2))

def Bare : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (e f : K →+* ℝ) (hef : e ≠ f) (N : ℕ), 1 < N →
    ∃ (M : ℕ) (theta : ℕ →* ℂ), 0 < M ∧ N ∣ M ∧ SplitData K N theta ∧
    ∀ J : Ideal (𝓞 K), ∀ hJ : J ≠ ⊥, (absNorm J).Coprime N →
      ∀ h : (ℤ × ℤ) ≃+ J, let L := arithmeticForm hK J hJ h e f hef
      0 < L.D → ∀ q : Form.Coeff L, ∀ C : ℕ, 0 < C → M ∣ C →
      (∃ l : ℤ, (C : ℤ) = (l*N*(q.b^2-4*q.a*q.c))*N) ∧
      ∀ k : ℤ, IsCoprime (C : ℤ) k →
        bareSum q C k = (C : ℂ) * ((L.D / L.M : ℝ) : ℂ) * theta k.natAbs

theorem arithmetic (X Y Z D : ℤ) (hdet : X*D - Y*Z = 1)
    (hz : Z ≠ 0) (b : ℝ) (w : ℤ) (hw : w=1 ∨ w= -1)
    (hb : b * Z.natAbs = (w : ℝ)*Z) :
    (∃ r : ℤ, (w*X)*(w*D) = 1 + Z.natAbs*r) ∧
    b * ((X : ℝ) / Z) * Z.natAbs = ((w*X : ℤ) : ℝ) ∧
    b * (-(D : ℝ) / Z) * Z.natAbs = -((w*D : ℤ) : ℝ) := by
  have h : (Z.natAbs : ℤ) ∣ Z := Int.natAbs_dvd_natAbs.mp (by simp)
  obtain ⟨m,hm⟩ := h
  have hz' : (Z : ℝ) ≠ 0 := by exact_mod_cast hz
  refine ⟨⟨Y*m, ?_⟩, ?_, ?_⟩
  · rw [hm] at hdet
    rcases hw with rfl|rfl <;> linear_combination hdet
  · rw [Int.cast_mul, mul_right_comm b, hb]
    field_simp
  · rw [Int.cast_mul, mul_right_comm b, hb]
    field_simp
    <;> ring

set_option maxHeartbeats 1400000 in
theorem from_bare (bare : Bare) : Target := by
  intro K _ _ hK e f hef N ψ hyp
  obtain ⟨hN,h3,hz,_,hr,hp⟩ := hyp
  obtain ⟨M,theta,hM,hNM,ht,hgrid⟩ := bare K hK e f hef N hN
  refine ⟨M,hM,h3.trans hNM,?_⟩
  intro J hJ hcJ
  obtain ⟨h,hd⟩ := oriented hK J hJ e f hef
  let L := arithmeticForm hK J hJ h e f hef
  obtain ⟨q⟩ := Form.coeff_exists L
  let χ := fun i => weight e ψ (h i).1
  have hχ : ∀ i t, χ (i+N • t) = χ i := lattice_period J h hK hN e ψ hz hr
  refine ⟨h, ?_⟩
  intro p r B D A
  refine ⟨L.det,L.integral,?_⟩
  intro γ hγ hne C d S
  have hC : 0 < C := Int.natAbs_pos.mpr hne
  have hd' : 0 < L.D := hd
  have hS : S = L.D / L.M := by
    change |L.D| / L.M = _
    rw [abs_of_pos hd']
  have hm : M ∣ C := by
    have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) M).mp hγ
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdiv
  obtain ⟨⟨l,hl⟩,hbare⟩ := hgrid J hJ hcJ h hd' q C hC hm
  have hdet : γ 0 0 * d - γ 0 1 * γ 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using γ.det_coe
  have hn : (N : ℤ) ∣ (C : ℤ) := by exact_mod_cast hNM.trans hm
  refine ⟨BinarySupport.M q.a q.b q.c, q.injection, ?_, ?_⟩
  · intro i
    rw [hS]
    exact q.multiplier i
  intro b hb W G
  obtain ⟨w,hw,hw'⟩ := direction b hb _ hne
  obtain ⟨⟨s,hs⟩,hu,hv⟩ := arithmetic _ _ _ _ hdet hne b w hw hw'
  let k := w * γ 0 0
  let d' := w*d
  have he : k*d' = 1 + C*s := hs
  have hcop : IsCoprime (C : ℤ) k := ⟨-s,d',by linear_combination he⟩
  have hcop' : IsCoprime (N : ℤ) k := by
    obtain ⟨m,hm⟩ := hn
    rw [hm] at he
    exact ⟨-(m*s),d',by linear_combination he⟩
  have hdiv : (N : ℤ) ∣ k*d'-1 := by
    rw [he, add_sub_cancel_left]
    exact hn.trans (dvd_mul_right _ _)
  have hn3 : (3 : ℤ) ∣ k*d'-1 := dvd_trans (by exact_mod_cast h3 : (3 : ℤ) ∣ (N : ℤ)) hdiv
  have hd3 : (d : ZMod 3) ≠ 0 := by
    intro hx
    have heq := (ZMod.intCast_zmod_eq_zero_iff_dvd (k*d'-1) 3).mpr (by simpa using hn3)
    simp [d',hx] at heq
  let ω := weight e ψ ((-d' : ℤ) : 𝓞 K)
  have hω : ∀ i, χ (-(d' • i)) = ω * χ i := by
    intro i
    unfold χ ω
    rw [← weight_mul hN e ψ hz, ← neg_smul, map_zsmul]
    change weight e ψ ((-d') • (h i).1) = _
    rw [zsmul_eq_mul]
  have hval : ω * bareSum q C k = -(b : ℂ) * γ 1 0 * (S : ℂ) * δ d := by
    rw [hS]
    exact (weight_scalar hK hN h3 e ψ hz hr hp theta ht k d' hdiv C _
      (bareSum q C k) (hbare k hcop)).trans (match_delta b hb _ d w hd3 hw hw' _)
  obtain ⟨hper,hval',hoff⟩ := Form.transfer q hd' N C (zero_lt_one.trans hN)
    k d' l s hl hC hcop' he χ hχ (b * ((γ 0 0 : ℝ) / γ 1 0))
    (b * (-(d : ℝ) / γ 1 0)) hu hv ω hω
  have hlast (i) := (hval' i).trans (congrArg
    (fun z : ℂ => z * Form.phaseWeight L χ (b * (-(d : ℝ) / γ 1 0)) i) hval)
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simpa only [W,A,Form.phaseWeight,L,arithmeticForm,Complex.ofReal_mul,
      Complex.ofReal_div,Complex.ofReal_natCast] using! hper i j
  · intro i
    simpa only [G,W,A,Form.gauss,Form.phaseWeight,L,arithmeticForm,Complex.ofReal_mul,
      Complex.ofReal_div,Complex.ofReal_natCast] using! hlast i
  · intro j hj
    simpa only [G,W,A,Form.gauss,Form.phaseWeight,L,arithmeticForm,Complex.ofReal_mul,
      Complex.ofReal_div,Complex.ofReal_natCast] using! hoff j hj

end
end SignedLattice

namespace SignedLattice
open Ideal NumberField Module
noncomputable section
variable {K : Type} [Field K] [NumberField K]

def ambient (hK : Module.finrank ℚ K = 2) : (ℤ × ℤ) ≃+ 𝓞 K :=
  (LinearEquiv.ofFinrankEq (R := ℤ) (ℤ × ℤ) (𝓞 K) (by
    rw [RingOfIntegers.rank, hK, Module.finrank_prod]
    simp)).toAddEquiv

def point (g : (ℤ × ℤ) ≃+ 𝓞 K) (e : K →+* ℝ) : (ℤ × ℤ) →+ ℝ where
  toFun i := e (g i)
  map_zero' := by rw [map_zero]; exact map_zero e
  map_add' i j := by rw [map_add]; exact map_add e _ _

def volume (g : (ℤ × ℤ) ≃+ 𝓞 K) (e f : K →+* ℝ) : ℝ :=
  point g f (1,0)*point g e (0,1) - point g e (1,0)*point g f (0,1)

theorem coordinates_index (g : (ℤ × ℤ) ≃+ 𝓞 K) (J : Ideal (𝓞 K))
    (h : (ℤ × ℤ) ≃+ J) :
    let u := g.symm (h (1,0)).1
    let v := g.symm (h (0,1)).1
    absNorm J = (u.1*v.2 - v.1*u.2).natAbs := by
  let b := Basis.finTwoProd ℤ
  let bh : Basis (Fin 2) ℤ J.toAddSubgroup := b.map h.toIntLinearEquiv
  rw [absNorm_eq_index, AddSubgroup.index_eq_natAbs_det (b.map g.toIntLinearEquiv) _ bh,
    Basis.det_apply, Matrix.det_fin_two]
  simp only [Basis.toMatrix_apply, bh, b, Basis.map_apply, Basis.finTwoProd_zero,
    Basis.finTwoProd_one]
  rfl

theorem discr_volume (hK : Module.finrank ℚ K = 2) (J : Ideal (𝓞 K))
    (hJ : J ≠ ⊥) (h : (ℤ × ℤ) ≃+ J) (e f : K →+* ℝ) (hef : e ≠ f)
    (q : Form.Coeff (arithmeticForm hK J hJ h e f hef)) (g : (ℤ × ℤ) ≃+ 𝓞 K) :
    ((q.b^2-4*q.a*q.c : ℤ) : ℝ) = (volume g e f)^2 := by
  let L := arithmeticForm hK J hJ h e f hef
  let u := g.symm (h (1,0)).1
  let v := g.symm (h (0,1)).1
  let d := u.1*v.2 - v.1*u.2
  have lift (a : K →+* ℝ) (i : ℤ × ℤ) :
      axis J h a i = point g a (g.symm (h i).1) := by
    change a ((h i).1 : K) = a ((g (g.symm (h i).1)) : K)
    rw [g.apply_symm_apply]
  have hd : L.D = volume g e f * (d : ℝ) := by
    change axis J h f (1,0)*axis J h e (0,1) - axis J h e (1,0)*axis J h f (0,1) = _
    simp only [lift]
    change point g f u*point g e v - point g e u*point g f v = _
    rw [coord _ u, coord _ v, coord _ u, coord _ v]
    unfold d volume
    push_cast
    ring
  have hm : L.M = |(d : ℝ)| := by
    change (absNorm J : ℝ) = _
    have hh : absNorm J = d.natAbs := coordinates_index g J h
    rw [hh, ← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  have hp := L.pos.ne'
  rw [q.discr]
  change (L.D / L.M)^2 = _
  rw [div_pow, hd, mul_pow, ← sq_abs (d : ℝ), ← hm, mul_div_cancel_right₀ _ (pow_ne_zero _ hp)]
end
end SignedLattice

namespace RealScalar

open NumberField Ideal
open scoped Classical
noncomputable section

def primeValue (K : Type) [Field K] [NumberField K] (p : ℕ) : ℂ :=
  if (span {(p : 𝓞 K)}).IsPrime then -1 else 1

def splitting (K : Type) [Field K] [NumberField K] : ℕ →* ℂ where
  toFun n := if n = 0 then 0 else (n.primeFactorsList.map (primeValue K)).prod
  map_one' := by simp
  map_mul' := by
    intro a b
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    have h := ((Nat.perm_primeFactorsList_mul ha hb).map (primeValue K)).prod_eq
    simpa only [if_neg ha, if_neg hb, if_neg (mul_ne_zero ha hb),
      List.map_append, List.prod_append] using h

variable {K : Type} [Field K] [NumberField K]

theorem splitting_prime (K : Type) [Field K] [NumberField K] (p : ℕ) (hp : p.Prime) :
    splitting K p = if (span {(p : 𝓞 K)}).IsPrime then -1 else 1 := by
  simp [splitting, hp.ne_zero, Nat.primeFactorsList_prime hp, primeValue]

theorem compare_jacobi (K : Type) [Field K] [NumberField K]
    (C : ℕ) (D : ℤ)
    (hp : ∀ p : ℕ, p.Prime → ¬p ∣ C → splitting K p = (jacobiSym D p : ℂ))
    (n : ℕ) (hn : n ≠ 0) (hc : n.Coprime C) :
    splitting K n = (jacobiSym D n : ℂ) := by
  induction n using Nat.recOnMul with
  | zero => exact (hn rfl).elim
  | one => simp [jacobiSym.one_right]
  | prime p h => exact hp p h (h.coprime_iff_not_dvd.mp hc)
  | mul a b ia ib =>
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
    obtain ⟨h₁,h₂⟩ := Nat.coprime_mul_iff_left.mp hc
    rw [map_mul, ia ha h₁, ib hb h₂, jacobiSym.mul_right' D ha hb, Int.cast_mul]

/-- No quadratic reciprocity is required for this equivalence. The reverse
direction uses a maximal ideal over p dividing the principal ideal. -/
theorem prime_iff_norm (hK : Module.finrank ℚ K = 2) (p : ℕ) (hp : p.Prime) :
    (span {(p : 𝓞 K)}).IsPrime ↔
      ∀ x : 𝓞 K, p ∣ absNorm (span {x}) → (p : 𝓞 K) ∣ x := by
  have hnorm : absNorm (span {(p : 𝓞 K)}) = p*p := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, hK, pow_two]
  constructor
  · intro hi x hx
    have hm := hi.isMaximal (by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact Nat.cast_ne_zero.mpr hp.ne_zero)
    obtain ⟨P,hP,he,hd⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp _ hx
    have hpP : (p : 𝓞 K) ∈ P := by
      have h : (p : ℤ) ∈ P.under ℤ := by rw [he]; exact Ideal.mem_span_singleton_self _
      change algebraMap ℤ (𝓞 K) (p : ℤ) ∈ P at h
      rwa [map_natCast] at h
    have h := hm.eq_of_le hP.ne_top ((Ideal.span_singleton_le_iff_mem P).mpr hpP)
    apply Ideal.mem_span_singleton.mp
    rw [h]
    exact (Ideal.span_singleton_le_iff_mem P).mp (Ideal.dvd_iff_le.mp hd)
  intro hx
  apply Ideal.isPrime_iff.mpr
  constructor
  · intro he
    have ht := Ideal.absNorm_eq_one_iff.mpr he
    rw [hnorm] at ht
    nlinarith [hp.one_lt]
  intro x y hxy
  have h := Ideal.absNorm_dvd_absNorm_of_le
    ((Ideal.span_singleton_le_iff_mem _).mpr hxy)
  rw [hnorm, ← Ideal.span_singleton_mul_span_singleton, map_mul] at h
  exact (hp.dvd_mul.mp (dvd_trans (dvd_mul_right p p) h)).imp
    (fun h => Ideal.mem_span_singleton.mpr (hx x h))
    (fun h => Ideal.mem_span_singleton.mpr (hx y h))

theorem coordinate_divisibility (h : (ℤ × ℤ) ≃+ (𝓞 K)) (p : ℕ) (i : ℤ × ℤ) :
    (p : 𝓞 K) ∣ h i ↔ (p : ℤ) ∣ i.1 ∧ (p : ℤ) ∣ i.2 := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨t,rfl⟩ := h.surjective x
    have hi : i = p • t := h.injective (by rw [map_nsmul, nsmul_eq_mul, hx])
    rw [hi]
    exact ⟨⟨t.1, by simp [nsmul_eq_mul]⟩, ⟨t.2, by simp [nsmul_eq_mul]⟩⟩
  rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
  have hi : i = p • (x,y) := Prod.ext (by simpa [nsmul_eq_mul] using hx)
    (by simpa [nsmul_eq_mul] using hy)
  exact ⟨h (x,y), by rw [hi, map_nsmul, nsmul_eq_mul]⟩

end
end RealScalar
namespace RealScalar
open NumberField Ideal
open scoped Classical
variable {K : Type} [Field K] [NumberField K]

theorem anisotropic {F : Type} [Field F] (h2 : (2:F) ≠ 0) (a b c : F) :
    (∀ x y : F, a*x^2 + b*x*y + c*y^2 = 0 → x = 0 ∧ y = 0) ↔
      ¬ IsSquare (b^2 - 4*a*c) := by
  constructor
  · rintro h ⟨u,hu⟩
    have ha : a ≠ 0 := fun ha => one_ne_zero (h 1 0 (by simp [ha])).1
    have hq : a*(u-b)^2 + b*(u-b)*(2*a) + c*(2*a)^2 = 0 := by
      linear_combination -a * hu
    exact mul_ne_zero h2 ha (h _ _ hq).2
  intro h x y hx
  have ha : a ≠ 0 := by
    intro hz
    apply h
    exact ⟨b, by rw [hz]; ring⟩
  by_cases hy : y = 0
  · subst y
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hx
    exact ⟨Classical.byContradiction (fun hn => mul_ne_zero ha (pow_ne_zero 2 hn) hx), rfl⟩
  exfalso
  apply h
  refine ⟨(2*a*x+b*y)/y, ?_⟩
  field_simp
  linear_combination -4*a * hx

private theorem cast_zero (p : ℕ) (z : ℤ) :
    (z : ZMod p) = 0 ↔ (p : ℤ) ∣ z := by
  simpa only [Int.cast_zero, zero_sub, dvd_neg] using ZMod.intCast_eq_intCast_iff_dvd_sub z 0 p

theorem split_criterion (hK : Module.finrank ℚ K = 2)
    (h : (ℤ × ℤ) ≃+ (𝓞 K)) (a b c : ℤ)
    (hq : ∀ i, Algebra.norm ℤ (h i) = a*i.1^2 + b*i.1*i.2 + c*i.2^2)
    (p : ℕ) [hp : Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0) :
    (span {(p : 𝓞 K)}).IsPrime ↔ ¬ IsSquare (((b^2-4*a*c : ℤ) : ZMod p)) := by
  rw [prime_iff_norm hK p hp.out]
  push_cast
  rw [← anisotropic h2]
  have hc (i : ℤ × ℤ) : p ∣ absNorm (span {h i}) ↔
      (a : ZMod p)*(i.1 : ZMod p)^2 + b*i.1*i.2 + c*(i.2 : ZMod p)^2 = 0 := by
    rw [Ideal.absNorm_span_singleton, hq]
    have hd := cast_zero p (a*i.1^2 + b*i.1*i.2 + c*i.2^2)
    push_cast at hd
    rw [hd]
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  constructor
  · intro ht x y hxy
    let i := ((x.val : ℤ),(y.val : ℤ))
    have he := (coordinate_divisibility h p i).mp (ht (h i)
      ((hc i).mpr (by simpa [i] using hxy)))
    simpa [i] using And.intro ((cast_zero p _).mpr he.1) ((cast_zero p _).mpr he.2)
  intro ht x hx
  obtain ⟨i,rfl⟩ := h.surjective x
  have he := ht _ _ ((hc i).mp hx)
  exact (coordinate_divisibility h p i).mpr
    ⟨(cast_zero p _).mp he.1,(cast_zero p _).mp he.2⟩

theorem split_symbol (hK : Module.finrank ℚ K = 2)
    (h : (ℤ × ℤ) ≃+ (𝓞 K)) (a b c : ℤ)
    (hq : ∀ i, Algebra.norm ℤ (h i) = a*i.1^2 + b*i.1*i.2 + c*i.2^2)
    (p : ℕ) [hp : Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0)
    (hd : ((b^2-4*a*c : ℤ) : ZMod p) ≠ 0) :
    splitting K p = (jacobiSym (b^2-4*a*c) p : ℂ) := by
  rw [splitting_prime K p hp.out, ← jacobiSym.legendreSym.to_jacobiSym]
  split
  · rename_i hi
    rw [(legendreSym.eq_neg_one_iff p).mpr ((split_criterion hK h a b c hq p h2).mp hi)]
    norm_num
  · rename_i hi
    have hs := not_not.mp (mt (split_criterion hK h a b c hq p h2).mpr hi)
    rw [(legendreSym.eq_one_iff p hd).mpr hs]
    norm_num

end RealScalar
namespace SignedLattice
open Ideal NumberField BinarySupport RealScalar
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]

theorem ambient_coeff (hK : Module.finrank ℚ K = 2)
    (e f : K →+* ℝ) (hef : e ≠ f) :
    ∃ (g : (ℤ × ℤ) ≃+ 𝓞 K) (a b c : ℤ),
      (∀ i, Algebra.norm ℤ (g i) = Q a b c i) ∧
      0 < b^2-4*a*c ∧ ((b^2-4*a*c : ℤ) : ℝ) = (volume (ambient hK) e f)^2 := by
  let J : Ideal (𝓞 K) := ⊤
  have hj : J ≠ ⊥ := top_ne_bot
  obtain ⟨h,ho⟩ := oriented hK J hj e f hef
  let L := arithmeticForm hK J hj h e f hef
  obtain ⟨q⟩ := Form.coeff_exists L
  let g : (ℤ × ℤ) ≃+ 𝓞 K := h.trans Submodule.topEquiv.toAddEquiv
  refine ⟨g,q.a,q.b,q.c,?_,?_,discr_volume hK J hj h e f hef q (ambient hK)⟩
  · intro i
    apply Int.cast_injective (α := ℝ)
    rw [norm_identity hK e f hef, ← q.norm_form i]
    have hM : L.M = 1 := by change (absNorm J : ℝ) = 1; simp [J]
    rw [hM, div_one]
    rfl
  · have hp : (0 : ℝ) < ((q.b^2-4*q.a*q.c : ℤ) : ℝ) := by
      rw [q.discr]
      exact pow_pos (div_pos ho L.pos) _
    exact Int.cast_pos.mp hp

theorem symbol_good (hK : Module.finrank ℚ K = 2)
    (g : (ℤ × ℤ) ≃+ 𝓞 K) (a b c : ℤ)
    (hq : ∀ i, Algebra.norm ℤ (g i) = Q a b c i)
    (C : ℕ) (h2 : 2 ∣ C) (hd : (b^2-4*a*c).natAbs ∣ C)
    (k : ℤ) (hk : IsCoprime (C : ℤ) k) :
    splitting K k.natAbs = (jacobiSym (b^2-4*a*c) k.natAbs : ℂ) := by
  have hc : k.natAbs.Coprime C := by
    simpa using Int.isCoprime_iff_nat_coprime.mp hk.symm
  have hn : k.natAbs ≠ 0 := by
    intro hz
    rw [hz, Nat.coprime_zero_left] at hc
    omega
  refine compare_jacobi K C _ ?_ _ hn hc
  intro p hp hn'
  letI : Fact p.Prime := ⟨hp⟩
  apply split_symbol hK g a b c hq p
  · intro he
    have he' : ((2 : ℕ) : ZMod p) = 0 := by simpa using he
    exact hn' (dvd_trans ((ZMod.natCast_eq_zero_iff _ _).mp he') h2)
  · intro he
    have hpD := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he
    exact hn' (dvd_trans (by simpa using Int.natAbs_dvd_natAbs.mpr hpD) hd)

def Gauss : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (e f : K →+* ℝ) (hef : e ≠ f)
    (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥) (h : (ℤ × ℤ) ≃+ J),
    let L := arithmeticForm hK J hJ h e f hef
    0 < L.D → ∀ (q : Form.Coeff L) (C : ℕ), 0 < C → 2 ∣ C →
      (q.b^2-4*q.a*q.c).natAbs ∣ C → ∀ k : ℤ, IsCoprime (C : ℤ) k →
        bareSum q C k = (C : ℂ) * ((L.D / L.M : ℝ) : ℂ) *
          (jacobiSym (q.b^2-4*q.a*q.c) k.natAbs : ℂ)

theorem from_gauss (hg : Gauss) : Target := by
  apply from_bare
  intro K _ _ hK e f hef N hN
  obtain ⟨g,a,b,c,hq,hpos,hvol⟩ := ambient_coeff hK e f hef
  let D := b^2-4*a*c
  have hp : 0 < D.natAbs := Int.natAbs_pos.mpr hpos.ne'
  refine ⟨N*(N*(2*D.natAbs)),splitting K,by positivity,dvd_mul_right _ _,
    fun p h _ => splitting_prime K p h,?_⟩
  intro J hj _ h L ho q C hC hdiv
  have he : q.b^2-4*q.a*q.c = D := by
    apply Int.cast_injective (α := ℝ)
    exact (discr_volume hK J hj h e f hef q (ambient hK)).trans hvol.symm
  have hd : 2*D.natAbs ∣ C := dvd_trans
    (dvd_trans (dvd_mul_left _ _) (dvd_mul_left _ _)) hdiv
  have h2 := dvd_trans (dvd_mul_right 2 D.natAbs) hd
  have hD := dvd_trans (dvd_mul_left D.natAbs 2) hd
  constructor
  · obtain ⟨t,ht⟩ := hdiv
    refine ⟨2*t,?_⟩
    rw [ht, he]
    push_cast
    rw [abs_of_pos (show 0 < D from hpos)]
    ring
  · intro k hk
    rw [hg K hK e f hef J hj h ho q C hC h2 (by rw [he]; exact hD) k hk,
      symbol_good hK g a b c hq C h2 hD k hk, he]
end
end SignedLattice

namespace BinarySupport
open Finset Module
noncomputable section
open scoped Classical
abbrev Pair := ℤ × ℤ

def mm (a b c : ℤ) : Pair →+ Pair where
  toFun := M a b c
  map_zero' := by simp [M]
  map_add' x y := by ext <;> simp [M] <;> ring

theorem square_mm (a b c : ℤ) (x : Pair) :
    mm a b c (mm a b c x) = (b^2-4*a*c) • x := by
  change M a b c (M a b c x) = _
  ext <;> simp [M, zsmul_eq_mul] <;> ring

theorem cancel_pair {n : ℤ} (hn : n ≠ 0) {x y : Pair}
    (h : n • x = n • y) : x = y := by
  exact Prod.ext (mul_left_cancel₀ hn (by simpa [zsmul_eq_mul] using congrArg Prod.fst h))
    (mul_left_cancel₀ hn (by simpa [zsmul_eq_mul] using congrArg Prod.snd h))

theorem inj_mm (a b c : ℤ) (hd : b^2-4*a*c ≠ 0) : Function.Injective (mm a b c) := by
  intro x y he
  apply cancel_pair hd
  rw [← square_mm, ← square_mm, he]

theorem index_mm (a b c : ℤ) (hd : b^2-4*a*c ≠ 0) :
    (mm a b c).range.index = (b^2-4*a*c).natAbs := by
  let m := mm a b c
  let e : Pair ≃+ m.range := AddEquiv.ofBijective m.rangeRestrict
    ⟨fun _ _ h => inj_mm a b c hd (congrArg Subtype.val h), by
      rintro ⟨y,x,hx⟩
      exact ⟨x,Subtype.ext hx⟩⟩
  let base := Basis.finTwoProd ℤ
  rw [AddSubgroup.index_eq_natAbs_det base _ (base.map e.toIntLinearEquiv),
    Basis.det_apply, Matrix.det_fin_two]
  simp only [Basis.toMatrix_apply, base, Basis.map_apply, Basis.finTwoProd_zero,
    Basis.finTwoProd_one]
  change ((M a b c (1,0)).1*(M a b c (0,1)).2 -
    (M a b c (0,1)).1*(M a b c (1,0)).2).natAbs = _
  rw [show (M a b c (1,0)).1*(M a b c (0,1)).2 -
      (M a b c (0,1)).1*(M a b c (1,0)).2 = -(b^2-4*a*c) by simp [M]; ring,
    Int.natAbs_neg]

def liftPair (i : ℕ × ℕ) : Pair := (i.1,i.2)
def radical (a b c : ℤ) (C : ℕ) : Finset (ℕ × ℕ) :=
  (range C ×ˢ range C).filter fun i => ∃ t : Pair, mm a b c (liftPair i) = (C : ℤ) • t

theorem reduce_pair (C : ℕ) (hc : 0 < C) (x : Pair) :
    ∃ i ∈ range C ×ˢ range C, ∃ t : Pair, x = liftPair i + (C : ℤ) • t := by
  have hc' : 0 < (C : ℤ) := by exact_mod_cast hc
  have h (a : ℤ) : (a % C).toNat < C ∧ ((a % C).toNat : ℤ) + C*(a/C) = a := by
    have h1 := Int.emod_nonneg a hc'.ne'
    have h2 := Int.emod_lt_of_pos a hc'
    exact ⟨by omega,by rw [Int.toNat_of_nonneg h1, Int.emod_add_mul_ediv]⟩
  refine ⟨((x.1%C).toNat,(x.2%C).toNat),?_,(x.1/C,x.2/C),?_⟩
  · exact mem_product.mpr ⟨mem_range.mpr (h x.1).1,mem_range.mpr (h x.2).1⟩
  · ext <;> simp only [liftPair, Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      zsmul_eq_mul] <;> exact (h _).2.symm

theorem unique_pair (C : ℕ) (i j : ℕ × ℕ) (hi : i ∈ range C ×ˢ range C)
    (hj : j ∈ range C ×ˢ range C) (t : Pair)
    (he : liftPair i - liftPair j = (C : ℤ) • t) : i = j := by
  have eq (x y : ℕ) (hx : x < C) (hy : y < C) (z : ℤ) (hz : (x : ℤ)-y = C*z) :
      x = y := by
    have ht : ((x : ℤ)-y) % C = 0 := Int.dvd_iff_emod_eq_zero.mp ⟨z,hz⟩
    have h' := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr ht
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h'
    omega
  simp only [mem_product,mem_range] at hi hj
  exact Prod.ext (eq _ _ hi.1 hj.1 t.1 (by simpa [liftPair,zsmul_eq_mul] using congrArg Prod.fst he))
    (eq _ _ hi.2 hj.2 t.2 (by simpa [liftPair,zsmul_eq_mul] using congrArg Prod.snd he))




theorem radical_card (a b c l : ℤ) (C : ℕ) (hc : 0 < C)
    (hC : (C : ℤ) = l*(b^2-4*a*c)) :
    (radical a b c C).card = (b^2-4*a*c).natAbs := by
  have h0 : (C : ℤ) ≠ 0 := by exact_mod_cast hc.ne'
  have hd := (mul_ne_zero_iff.mp (hC ▸ h0 : l*(b^2-4*a*c) ≠ 0)).2
  let m := mm a b c
  let R := radical a b c C
  have hh (i : R) : ∃ t : Pair, m (liftPair i) = (C : ℤ) • t :=
    (mem_filter.mp i.property).2
  choose T hT using hh
  let f : R → Pair ⧸ m.range := fun i => QuotientAddGroup.mk (T i)
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      have ht : T i - T j ∈ m.range := QuotientAddGroup.eq_iff_sub_mem.mp hij
      obtain ⟨u,hu⟩ := ht
      apply Subtype.ext
      apply unique_pair C i j (mem_filter.mp i.property).1 (mem_filter.mp j.property).1 u
      apply inj_mm a b c hd
      change m _ = m _
      rw [map_sub, hT, hT, ← smul_sub, ← hu, map_zsmul]
    · intro z
      obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective z
      obtain ⟨i,hi,t,ht⟩ := reduce_pair C hc (l • m y)
      have hm : m (liftPair i) = (C : ℤ) • (y - m t) := by
        rw [eq_sub_of_add_eq ht.symm, map_sub, map_zsmul, map_zsmul]
        have hy : m (m y) = (b^2-4*a*c) • y := square_mm _ _ _ _
        rw [hy, smul_smul, ← hC, smul_sub]
      let x : R := ⟨i,mem_filter.mpr ⟨hi,_,hm⟩⟩
      have hx : T x = y - m t := cancel_pair h0 ((hT x).symm.trans hm)
      refine ⟨x, QuotientAddGroup.eq_iff_sub_mem.mpr ?_⟩
      change T x - y ∈ m.range
      rw [hx,sub_right_comm,sub_self,zero_sub]
      exact ⟨-t,map_neg m t⟩
  have hc' := Nat.card_congr (Equiv.ofBijective f hf)
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, ← AddSubgroup.index_eq_card] at hc'
  exact hc'.trans (index_mm a b c hd)

theorem vanish_radical (a b c l : ℤ) (C : ℕ) (hc : 0 < C)
    (hC : (C : ℤ) = l*(b^2-4*a*c)) (x t : Pair) (ht : mm a b c x = (C : ℤ) • t) :
    (C : ℤ) ∣ Q a b c x := by
  have h0 : (C : ℤ) ≠ 0 := by exact_mod_cast hc.ne'
  have hd := (mul_ne_zero_iff.mp (hC ▸ h0 : l*(b^2-4*a*c) ≠ 0)).2
  have hx : x = l • mm a b c t := by
    apply inj_mm a b c hd
    rw [ht,map_zsmul,square_mm,smul_smul,← hC]
  refine ⟨-l*Q a b c t,?_⟩
  rw [hx,hC]
  change Q a b c (l • M a b c t) = _
  simp only [Q,M,Prod.smul_fst,Prod.smul_snd]
  simp only [zsmul_eq_mul,Int.cast_id]
  ring




open scoped ComplexConjugate

theorem correlation (a b c l k : ℤ) (C : ℕ) (hc : 0 < C)
    (hC : (C : ℤ) = l*(b^2-4*a*c))
    (e : ℤ → ℂ) (he : ∀ x y, e (x+y) = e x * e y)
    (heC : ∀ x, e x = 1 ↔ (C : ℤ) ∣ x)
    (heN : ∀ x, conj (e x) = e (-x))
    (hk : IsCoprime (C : ℤ) k) (x : Pair) :
    ∑ j ∈ range C ×ˢ range C, e (k * Q a b c (x + liftPair j)) *
      conj (e (k * Q a b c (liftPair j))) =
    if ∃ t : Pair, mm a b c x = (C : ℤ) • t then (C : ℂ)^2 else 0 := by
  have corr (y : Pair) :
      e (k * Q a b c (x+y)) * conj (e (k * Q a b c y)) =
        e (k * Q a b c x) * e (B (mm a b c x) y * (-k)) := by
    rw [heN, ← he, ← he]
    congr 1
    change _ = k * Q a b c x + B (M a b c x) y * (-k)
    simp only [Q,B,M,Prod.fst_add,Prod.snd_add]
    ring
  simp_rw [corr]
  rw [← Finset.mul_sum]
  split
  · rename_i h
    obtain ⟨t,ht⟩ := h
    have hq := vanish_radical a b c l C hc hC x t ht
    rw [(heC _).mpr (dvd_mul_of_dvd_right hq k), one_mul]
    have aux (j : ℕ × ℕ) : e (B (mm a b c x) (liftPair j) * (-k)) = 1 := by
      apply (heC _).mpr
      rw [ht]
      refine ⟨B t (liftPair j) * (-k),?_⟩
      simp only [B,Prod.smul_fst,Prod.smul_snd]
      simp only [zsmul_eq_mul,Int.cast_id]
      ring
    simp only [aux, sum_const, card_product, card_range, nsmul_eq_mul, mul_one,
      Nat.cast_mul, sq]
  · rename_i h
    let E : ℤ → ℂ := fun n => e (n * (-k))
    have hadd (u v : ℤ) : E (u+v) = E u * E v := by simp only [E,add_mul,he]
    have hker (u : ℤ) : E u = 1 ↔ (C : ℤ) ∣ u := by
      rw [show E u = e (u * (-k)) from rfl, heC, mul_neg, dvd_neg]
      exact ⟨fun ht => hk.dvd_of_dvd_mul_right ht, fun ht => dvd_mul_of_dvd_left ht _⟩
    have hn : ¬∃ t : Pair, mm a b c x = C • t := by
      simpa using h
    have hz := linear_sum C E hadd hker (mm a b c x) hn
    exact (congrArg (fun z => e (k * Q a b c x) * z) hz).trans (mul_zero _)

theorem strength (a b c l k : ℤ) (C : ℕ) (hc : 0 < C)
    (hC : (C : ℤ) = l*(b^2-4*a*c))
    (e : ℤ → ℂ) (he : ∀ x y, e (x+y) = e x * e y)
    (heC : ∀ x, e x = 1 ↔ (C : ℤ) ∣ x)
    (heN : ∀ x, conj (e x) = e (-x))
    (hk : IsCoprime (C : ℤ) k) :
    let G := ∑ i ∈ range C ×ˢ range C, e (k * Q a b c (liftPair i))
    G * conj G = ((b^2-4*a*c).natAbs : ℂ) * (C : ℂ)^2 := by
  let F := fun i : Pair => e (k*Q a b c i)
  let S := range C ×ˢ range C
  let G := ∑ i ∈ S, F (liftPair i)
  have hs (j : ℕ × ℕ) : G = ∑ i ∈ S, F (liftPair i + liftPair j) :=
    (shift_square C F (period_Q a b c k C e he heC) (liftPair j)).symm
  change G * conj (∑ i ∈ S, F (liftPair i)) = _
  rw [map_sum, Finset.mul_sum]
  calc
    _ = ∑ j ∈ S, ∑ i ∈ S, F (liftPair i + liftPair j) * conj (F (liftPair j)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hs j,Finset.sum_mul]
    _ = ∑ i ∈ S, if ∃ t : Pair, mm a b c (liftPair i) = (C : ℤ) • t
        then (C : ℂ)^2 else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => correlation a b c l k C hc hC e he heC heN hk _
    _ = _ := by
      rw [← Finset.sum_filter]
      change (∑ _i ∈ radical a b c C, (C : ℂ)^2) = _
      rw [sum_const,radical_card a b c l C hc hC,nsmul_eq_mul]
end
end BinarySupport




namespace SignedLattice
open BinarySupport Function.Periodic
open scoped ComplexConjugate

theorem root_conj (C : ℕ) (x : ℤ) : conj (root C x) = root C (-x) := by
  simp only [root,qParam, ← Complex.exp_conj, map_div₀, map_mul, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I, map_intCast, map_natCast, Int.cast_neg]
  congr 1
  ring

theorem abs_gauss (a b c l k : ℤ) (C : ℕ) (hc : 0 < C)
    (hC : (C : ℤ) = l*(b^2-4*a*c)) (hk : IsCoprime (C : ℤ) k) :
    ‖∑ i ∈ Finset.range C ×ˢ Finset.range C, root C (k * Q a b c (i.1,i.2))‖ =
      (C : ℝ) * Real.sqrt (b^2-4*a*c).natAbs := by
  have h := strength a b c l k C hc hC (root C) (root_add C) (root_ker hc)
    (root_conj C) hk
  dsimp only [liftPair] at h
  rw [Complex.mul_conj] at h
  have hr : Complex.normSq (∑ i ∈ Finset.range C ×ˢ Finset.range C,
      root C (k * Q a b c (i.1,i.2))) = ((b^2-4*a*c).natAbs : ℝ) * (C : ℝ)^2 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast] using h
  rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, hr, mul_comm _ ((C : ℝ)^2),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg C)]
end SignedLattice



namespace RadicalAction
open Polynomial
noncomputable section

theorem transfer {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : IsPrimitiveRoot z n)
    {A : Type*} [Field A] (x : A) (hx : IsRoot (cyclotomic n A) x)
    (P : ℤ[X]) (hp : aeval z P = 0) : aeval x P = 0 := by
  have hd := minpoly.isIntegrallyClosed_dvd (hz.isIntegral hn) hp
  rw [← cyclotomic_eq_minpoly hz hn] at hd
  obtain ⟨R,rfl⟩ := hd
  have hx' : aeval x (cyclotomic n ℤ) = 0 := by
    rwa [aeval_def,eval₂_eq_eval_map,map_cyclotomic,← IsRoot.def]
  rw [map_mul,hx',zero_mul]

theorem transfer_sq {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : IsPrimitiveRoot z n)
    {A : Type*} [Field A] (x : A) (hx : IsRoot (cyclotomic n A) x)
    (P : ℤ[X]) (d : ℤ) (hs : aeval z P ^ 2 = (d : ℂ)) :
    aeval x P ^ 2 = (d : A) := by
  have h := transfer hn hz x hx (P^2-(d : ℤ[X])) (by rw [map_sub,map_pow,map_intCast,hs,sub_self])
  rwa [map_sub,map_pow,map_intCast,sub_eq_zero] at h

theorem euler {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {A : Type*} [Field A] [Algebra (ZMod p) A] (d : ℤ)
    (a : A) (ha : a^2 = (d : A)) :
    a^p = (legendreSym p d : A) * a := by
  have h := congrArg (algebraMap (ZMod p) A) (legendreSym.eq_pow p d)
  rw [map_intCast,map_pow,map_intCast,← ha,← pow_mul] at h
  have hp' := (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out : p.Prime)).mpr hp
  rw [h,← pow_succ, show 2*(p/2)+1=p by omega]

theorem prime_action {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : IsPrimitiveRoot z n)
    (P : ℤ[X]) (d : ℤ) (hs : aeval z P ^ 2 = (d : ℂ))
    (p : ℕ) [hp : Fact p.Prime] (h2 : p ≠ 2) (hcp : p.Coprime n)
    (hd : (d : ZMod p) ≠ 0) :
    aeval (z^p) P = (legendreSym p d : ℂ) * aeval z P := by
  have hs' := transfer_sq hn hz (z^p) ((hz.pow_of_coprime p hcp).isRoot_cyclotomic hn) P d hs
  have hleg : (legendreSym p d : ℂ)^2 = 1 := by
    exact_mod_cast legendreSym.sq_one p hd
  have eq : aeval (z^p) P ^ 2 = ((legendreSym p d : ℂ) * aeval z P)^2 := by
    rw [mul_pow,hleg,one_mul,hs,hs']
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h
  · exact h
  let F := AlgebraicClosure (ZMod p)
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (cyclotomic n F) (degree_cyclotomic_pos n F hn).ne'
  have hv := transfer_sq hn hz x hx P d hs
  have hv' : aeval x P ≠ 0 := by
    intro he
    have hd' := (map_ne_zero_iff (algebraMap (ZMod p) F) (algebraMap (ZMod p) F).injective).mpr hd
    erw [map_intCast,← hv,he] at hd'
    exact hd' (by norm_num)
  have hzero := transfer hn hz x hx (P.comp (X^p) + (legendreSym p d : ℤ[X])*P) (by
    rw [map_add,map_mul,map_intCast,aeval_comp,map_pow,aeval_X,h,neg_add_cancel])
  rw [map_add,map_mul,map_intCast,aeval_comp,map_pow,aeval_X] at hzero
  have hf : aeval (x^p) P = (aeval x P)^p :=
    aeval_algHom_apply (frobenius F p).toIntAlgHom x P
  erw [hf,← euler h2 d (aeval x P) hv,← two_mul] at hzero
  have ht : (2 : F) ≠ 0 := by
    have ht' : (2 : ZMod p) ≠ 0 := by
      intro ht
      have hh := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using ht)
      exact h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hh)
    simpa only [map_ofNat] using (map_ne_zero_iff (algebraMap (ZMod p) F) (algebraMap (ZMod p) F).injective).mpr ht'
  exact (mul_ne_zero ht (pow_ne_zero p hv') hzero).elim




theorem action {n : ℕ} (hn : 0 < n) (h2 : 2 ∣ n) (P : ℤ[X]) (D : ℤ) (hD : D.natAbs ∣ n)
    (k : ℕ) (hk : k ≠ 0) (hc : k.Coprime n)
    {z : ℂ} (hz : IsPrimitiveRoot z n) (hs : aeval z P ^ 2 = (n : ℂ)^2 * D) :
    aeval (z^k) P = (jacobiSym D k : ℂ) * aeval z P := by
  induction k using Nat.recOnMul generalizing z with
  | zero => contradiction
  | one => simp [jacobiSym.one_right]
  | prime p hp =>
    letI : Fact p.Prime := ⟨hp⟩
    have hnp := hp.coprime_iff_not_dvd.mp hc
    have hpn : ((n : ℤ) : ZMod p) ≠ 0 := by
      rw [Int.cast_natCast,Ne,ZMod.natCast_eq_zero_iff]
      exact hnp
    have hpd : (D : ZMod p) ≠ 0 := by
      intro h
      have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
      exact hnp (dvd_trans (by simpa using Int.natAbs_dvd_natAbs.mpr hh) hD)
    have hpf : p ≠ 2 := fun h => hnp (h.symm ▸ h2)
    have h := prime_action hn hz P ((n : ℤ)^2*D) (by push_cast; exact hs)
      p hpf hc (by rw [Int.cast_mul,Int.cast_pow]; exact mul_ne_zero (pow_ne_zero 2 hpn) hpd)
    rw [legendreSym.mul,legendreSym.sq_one' p hpn,one_mul,jacobiSym.legendreSym.to_jacobiSym] at h
    exact h
  | mul a b ia ib =>
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hk
    obtain ⟨hca,hcb⟩ := Nat.coprime_mul_iff_left.mp hc
    have hza := hz.pow_of_coprime a hca
    have hs' := transfer_sq hn hz (z^a) (hza.isRoot_cyclotomic hn)
      P ((n : ℤ)^2*D) (by push_cast; exact hs)
    push_cast at hs'
    rw [pow_mul,ib hb hcb hza hs',ia ha hca hz hs,jacobiSym.mul_right' D ha hb,Int.cast_mul]
    ring

end
end RadicalAction





namespace SignedLattice
open Polynomial Function.Periodic
open scoped ComplexConjugate
noncomputable section

theorem root_nat (n m : ℕ) : root n 1 ^ m = root n m := by
  simp only [root,qParam, Int.cast_one, Int.cast_natCast, ← Complex.exp_nat_mul]
  congr 1
  ring

theorem root_primitive (n : ℕ) (hn : 0 < n) : IsPrimitiveRoot (root n 1) n := by
  constructor
  · rw [root_nat,root_ker hn]

  · intro m hm
    rw [root_nat,root_ker hn] at hm
    exact_mod_cast hm

theorem root_emod (n : ℕ) (hn : 0 < n) (k : ℕ) (x : ℤ) :
    (root n 1 ^ k) ^ (x%n).toNat = root n (k*x) := by
  rw [← pow_mul,root_nat,Nat.cast_mul, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  have he : (k : ℤ)*x = k*(x%n) + n*(k*(x/n)) := by
    linear_combination -(k : ℤ) * Int.emod_add_mul_ediv x n
  rw [he,root_add,(root_ker hn _).mpr (dvd_mul_right _ _),mul_one]

theorem roots_action {ι : Type*} (s : Finset ι) (m : ι → ℤ)
    (n : ℕ) (hn : 0 < n) (h2 : 2 ∣ n) (D : ℤ) (hD : D.natAbs ∣ n)
    (r : ℝ) (hr : r^2 = (n : ℝ)^2*D) (hs : ∑ i ∈ s, root n (m i) = (r : ℂ))
    (k : ℤ) (hk : IsCoprime (n : ℤ) k) :
    ∑ i ∈ s, root n (k*m i) = (r : ℂ) * (jacobiSym D k.natAbs : ℂ) := by
  let P : ℤ[X] := ∑ i ∈ s, X^((m i)%n).toNat
  have hpe (j : ℕ) :
      aeval (root n 1 ^ j) P = ∑ i ∈ s, root n (j*m i) := by
    simp only [P,map_sum,map_pow,aeval_X,root_emod n hn]
  have hpr : aeval (root n 1) P = (r : ℂ) := by simpa [hs] using hpe 1
  have hc : k.natAbs.Coprime n := by simpa using Int.isCoprime_iff_nat_coprime.mp hk.symm
  have hk' : k.natAbs ≠ 0 := by
    intro he
    rw [he,Nat.coprime_zero_left] at hc
    omega
  have hv := RadicalAction.action hn h2 P D hD _ hk' hc (root_primitive n hn)
    (by rw [hpr]; exact_mod_cast hr)
  rw [hpe,hpr,mul_comm _ (r : ℂ)] at hv
  rcases le_or_gt 0 k with h|h
  · rwa [Int.natCast_natAbs,abs_of_nonneg h] at hv
  · have h' := congrArg (fun z : ℂ => conj z) hv
    simpa only [map_sum,root_conj,Int.natCast_natAbs,abs_of_neg h,neg_mul,neg_neg,
      map_mul,Complex.conj_ofReal,map_intCast] using h'

end
end SignedLattice



namespace SignedLattice
open BinarySupport Ideal NumberField
noncomputable section

theorem gauss_from_sign (a b c : ℤ) (C : ℕ) (hc : 0 < C)
    (h2 : 2 ∣ C) (hd : (b^2-4*a*c).natAbs ∣ C)
    (r : ℝ) (hp : 0 < r) (hr : ((b^2-4*a*c : ℤ) : ℝ) = r^2)
    (hsgn : let G := ∑ i ∈ Finset.range C ×ˢ Finset.range C, root C (Q a b c (i.1,i.2))
            G = (‖G‖ : ℂ))
    (k : ℤ) (hk : IsCoprime (C : ℤ) k) :
    ∑ i ∈ Finset.range C ×ˢ Finset.range C, root C (k*Q a b c (i.1,i.2)) =
      (C : ℂ)*(r : ℂ)*(jacobiSym (b^2-4*a*c) k.natAbs : ℂ) := by
  have hd' : (b^2-4*a*c) ∣ (C : ℤ) := Int.natAbs_dvd_natAbs.mp (by simpa using hd)
  obtain ⟨l,hl⟩ := hd'
  rw [mul_comm (b^2-4*a*c)] at hl
  have h := abs_gauss a b c l 1 C hc hl isCoprime_one_right
  have hs : (((b^2-4*a*c).natAbs : ℕ) : ℝ) = r^2 := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,hr,abs_of_nonneg (sq_nonneg _)]
  simp only [one_mul,hs,Real.sqrt_sq hp.le] at h
  have hsg : ∑ i ∈ Finset.range C ×ˢ Finset.range C, root C (Q a b c (i.1,i.2)) =
      ((C*r : ℝ) : ℂ) := Eq.trans hsgn (congrArg Complex.ofReal h)
  have hsq : ((C : ℝ)*r)^2 = (C : ℝ)^2*((b^2-4*a*c : ℤ) : ℝ) := by rw [mul_pow,hr]
  simpa only [Complex.ofReal_mul,Complex.ofReal_natCast] using
    roots_action (Finset.range C ×ˢ Finset.range C) (fun i => Q a b c (i.1,i.2))
      C hc h2 _ hd (C*r) hsq hsg k hk

end
end SignedLattice


namespace PairedPoisson

open MeasureTheory
open scoped ComplexConjugate
noncomputable section

def scalar (z : ℂ) := ((Real.pi : ℂ) / ((Real.pi : ℂ) * z)) ^ (1 / 2 : ℂ)

def axis (z : ℂ) (t x : ℝ) :=
  Complex.exp (Complex.I * (-2 * (Real.pi : ℂ) * t) * x) *
    Complex.exp (-((Real.pi : ℂ)*z) * (x : ℂ)^2)

theorem scalar_pos (z : ℂ) (hz : 0 < z.re) : 0 < Complex.normSq (scalar z) := by
  have h : z ≠ 0 := by intro h; simp [h] at hz
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  apply Complex.normSq_pos.mpr
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero hp (mul_ne_zero hp h)))

theorem transform (z : ℂ) (hz : 0 < z.re) (t : ℝ) :
    (∫ x : ℝ, axis z t x) = scalar z *
      Complex.exp (-(Real.pi : ℂ) * z⁻¹ * (t : ℂ)^2) := by
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h : z ≠ 0 := by intro h; simp [h] at hz
  have hb : 0 < ((Real.pi : ℂ)*z).re := by
    simpa using mul_pos Real.pi_pos hz
  unfold axis scalar
  rw [fourierIntegral_gaussian hb]
  congr 2
  field_simp
  ring

/-- Conjugating the second axis removes the square-root ambiguity.
The remaining scalar is a strictly positive real number. -/
theorem pair (z : ℂ) (hz : 0 < z.re) (t u : ℝ) :
    (∫ x : ℝ × ℝ, axis z t x.1 * conj (axis z (-u) x.2) ∂volume.prod volume) =
      (Complex.normSq (scalar z) : ℂ) *
        Complex.exp (-(Real.pi : ℂ) *
          (z⁻¹ * (t : ℂ)^2 + conj (z⁻¹) * (u : ℂ)^2)) := by
  rw [integral_prod_mul (axis z t) (fun y => conj (axis z (-u) y)), integral_conj, transform z hz, transform z hz,
    map_mul, ← Complex.exp_conj, mul_mul_mul_comm, Complex.mul_conj, ← Complex.exp_add]
  congr 2
  simp only [map_mul, map_neg, map_pow, Complex.conj_ofReal, Complex.ofReal_neg, neg_sq]
  ring

theorem reciprocal (C t : ℝ) (hc : 0 < C) (ht : 0 < t) :
    let α := ((t : ℂ) - Complex.I) / (C * (1 + (t : ℂ)^2))
    let β := α + Complex.I / C
    α⁻¹ = (C : ℂ)*(t + Complex.I) ∧
    β⁻¹ = (C : ℂ)*(1/t - Complex.I) := by
  intro α β
  have hC : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hu : 1 + (t : ℂ)^2 ≠ 0 := by
    exact_mod_cast (show (1 : ℝ) + t^2 ≠ 0 by positivity)
  constructor
  · apply inv_eq_of_mul_eq_one_right
    unfold α
    field_simp
    linear_combination -Complex.I_sq
  · apply inv_eq_of_mul_eq_one_right
    unfold β α
    field_simp
    ring_nf
    simp [Complex.I_sq]

end
end PairedPoisson

namespace RealGaussSign

open Filter
open scoped Topology

/-- The coset transform at t=1/(n+1) has coefficient r(y)^(n+1).
The coefficient at zero survives and all other frequencies disappear. -/
theorem collapse {Y : Type} [Zero Y] (r : Y → ℝ)
    (hr : Summable r) (h0 : r 0 = 1) (hp : ∀ y, 0 ≤ r y)
    (hs : ∀ y, y ≠ 0 → r y < 1)
    (v : Y → ℂ) (hv : ∀ y, ‖v y‖ ≤ 1) (hv0 : v 0 = 1) :
    Tendsto (fun n : ℕ => ∑' y : Y, v y * (r y : ℂ) ^ (n+1)) atTop (𝓝 1) := by
  classical
  let f (n : ℕ) (y : Y) := v y * (r y : ℂ) ^ (n+1)
  let g (y : Y) : ℂ := if y = 0 then 1 else 0
  have hg : (∑' y, g y) = 1 := by simp [g]
  have ht (y : Y) : Tendsto (fun n => f n y) atTop (𝓝 (g y)) := by
    by_cases hy : y = 0
    · subst y
      simp [f,g,h0,hv0]
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (hp y) (hs y hy)
    have hc := (Complex.continuous_ofReal.tendsto 0).comp h
    simpa [f, g, hy, pow_succ, Function.comp_def] using
      ((hc.mul_const (r y : ℂ)).const_mul (v y))
  have hb : ∀ᶠ n in atTop, ∀ y, ‖f n y‖ ≤ r y := by
    filter_upwards with n y
    have hy : r y ≤ 1 := by
      by_cases h : y = 0
      · simp [h,h0]
      exact (hs y h).le
    unfold f
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hp y), pow_succ]
    have hpos : 0 ≤ r y := hp y
    exact (mul_le_of_le_one_left (by positivity) (hv y)).trans
      (mul_le_of_le_one_left (hp y) (pow_le_one₀ (hp y) hy))
  have h := tendsto_tsum_of_dominated_convergence (f := f) (g := g) hr ht hb
  rw [hg] at h
  exact h

/-- The whole-lattice Poisson side is a nonnegative real multiple of a
real Gaussian series. The mod-C cosets have the transform used above.
Thus their limiting finite Gauss sum equals its absolute value. -/
theorem sign {I Y : Type} [Zero Y] (S : Finset I) (w : I → ℂ)
    (r : Y → ℝ) (hr : Summable r) (h0 : r 0 = 1) (hp : ∀ y, 0 ≤ r y)
    (hs : ∀ y, y ≠ 0 → r y < 1)
    (v : I → Y → ℂ) (hv : ∀ i y, ‖v i y‖ ≤ 1) (hv0 : ∀ i, v i 0 = 1)
    (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hP : ∀ n : ℕ, (∑ i ∈ S, w i * ∑' y : Y, v i y * (r y : ℂ) ^ (n+1)) = (a n : ℂ)) :
    (∑ i ∈ S, w i) = (‖∑ i ∈ S, w i‖ : ℂ) := by
  have ht : Tendsto (fun n => (a n : ℂ)) atTop (𝓝 (∑ i ∈ S, w i)) := by
    simp_rw [← hP]
    refine tendsto_finsetSum _ fun i _ => ?_
    simpa only [mul_one] using (collapse r hr h0 hp hs (v i) (hv i) (hv0 i)).const_mul (w i)
  have hn := (Complex.continuous_ofReal.tendsto _).comp ht.norm
  have hfunc : (fun n => (‖(a n : ℂ)‖ : ℂ)) = fun n => (a n : ℂ) := by
    funext n
    rw [Complex.norm_real, Real.norm_of_nonneg (ha n)]
  exact tendsto_nhds_unique ht (by simpa only [Function.comp_def, hfunc] using hn)

end RealGaussSign

open MeasureTheory Function.Periodic Filter Asymptotics
open scoped FourierTransform

noncomputable section

namespace SplitPoisson

private def E (x : ℝ) : ℂ := qParam 1 x

private lemma unitE (x : ℝ) : ‖E x‖ = 1 := by
  simp [E, norm_qParam]

private lemma addE (x y : ℝ) : E (x + y) = E x * E y := by
  simp only [E, qParam, Complex.ofReal_one, div_one, Complex.ofReal_add, mul_add,
    Complex.exp_add]

private lemma transform_one (f : ℝ → ℂ) (k : ℤ) :
    𝓕 f k = ∫ x : ℝ, E (-(x*k)) * f x := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul]
  congr 1
  simp only [E, qParam, Complex.ofReal_one, div_one]
  congr 1
  push_cast
  ring

private lemma poisson_one {f : ℝ → ℂ} (hf : Continuous f)
    (hd : f =O[cocompact ℝ] fun x : ℝ => |x| ^ (-(2 : ℝ)))
    (hs : Summable fun k : ℤ => 𝓕 f k) (x : ℝ) :
    (∑' k : ℤ, f (x+k)) = ∑' k : ℤ, 𝓕 f k * E (x*k) := by
  rw [Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hf one_lt_two hd hs x]
  apply tsum_congr
  intro k
  have h : (fourier k (x : UnitAddCircle) : ℂ) = E (x*k) := by
    rw [fourier_coe_apply]
    simp only [E, qParam, Complex.ofReal_one, div_one]
    congr 1
    push_cast
    ring
  rw [h]

private def w (a x : ℝ) := Real.exp (-a*x^2)

private lemma w_pos (a x : ℝ) : 0 < w a x := Real.exp_pos _

private lemma w_le {a : ℝ} (ha : 0 < a) (x : ℝ) : w a x ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sq_nonneg _))

private lemma w_decay {a : ℝ} (ha : 0 < a) :
    w a =O[cocompact ℝ] fun x : ℝ => |x| ^ (-(2 : ℝ)) := by
  simpa only [w, norm_cexp_neg_mul_sq, Complex.ofReal_re] using!
    (isLittleO_exp_neg_mul_sq_cocompact (show 0 < (a : ℂ).re from ha) (-2)).isBigO.norm_left

private lemma decay_of_bound {a C : ℝ} {f : ℝ → ℂ} (ha : 0 < a)
    (hf : ∀ x, ‖f x‖ ≤ C * w a x) :
    f =O[cocompact ℝ] fun x : ℝ => |x| ^ (-(2 : ℝ)) := by
  refine (isBigO_of_le' (c := C) _ ?_).trans (w_decay ha)
  intro x
  rw [Real.norm_of_nonneg (w_pos a x).le]
  exact hf x

private lemma w_sum {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Summable fun k : ℤ => w a (x+k) := by
  have hs : Summable fun k : ℤ => w (a/2) k :=
    summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      ((w_decay (half_pos ha)).comp_tendsto Int.tendsto_coe_cofinite)
  apply (hs.mul_left (Real.exp (a*x^2))).of_norm_bounded
  intro k
  rw [Real.norm_of_nonneg (w_pos a _).le, w, w, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_nonneg ha.le (sq_nonneg (2*x + (k : ℝ)))]

private def Decay (f : ℝ × ℝ → ℂ) : Prop :=
  ∃ a M : ℝ, 0 < a ∧ 0 < M ∧ ∀ x y, ‖f (x,y)‖ ≤ (M * w a x) * w a y

private lemma sample_sum {f : ℝ × ℝ → ℂ} (hd : Decay f) (x y : ℝ) :
    Summable fun k : ℤ × ℤ => f (x+k.1,y+k.2) := by
  obtain ⟨a,M,ha,hM,h⟩ := hd
  have hs := ((w_sum ha x).mul_left M).mul_of_nonneg (w_sum ha y)
    (fun _ => (mul_pos hM (w_pos _ _)).le) (fun _ => (w_pos _ _).le)
  exact hs.of_norm_bounded fun k => h _ _

private lemma phased_sum {ι : Type} {f : ι → ℂ} (hf : Summable f) (p : ι → ℝ) :
    Summable fun i => f i * E (p i) :=
  hf.norm.of_norm_bounded fun i => by rw [norm_mul, unitE, mul_one]

private def transform (f : ℝ × ℝ → ℂ) (k : ℤ × ℤ) : ℂ :=
  ∫ z : ℝ × ℝ, E (-(z.1*k.1 + z.2*k.2)) * f z ∂volume.prod volume

private def row (f : ℝ × ℝ → ℂ) (k : ℤ) (y : ℝ) : ℂ :=
  ∫ x : ℝ, E (-(x*k)) * f (x,y)

private lemma row_transform {f : ℝ × ℝ → ℂ} (hf : Continuous f) (hd : Decay f)
    (k j : ℤ) : 𝓕 (row f k) j = transform f (k,j) := by
  obtain ⟨a,M,ha,_,h⟩ := hd
  have hi : Integrable (w a) := integrable_exp_neg_mul_sq ha
  have hprod : Integrable (fun z : ℝ × ℝ => E (-(z.1*k + z.2*j)) * f z)
      (volume.prod volume) := by
    refine ((hi.const_mul M).mul_prod hi).mono' ?_ ?_
    · apply Continuous.aestronglyMeasurable
      unfold E qParam
      fun_prop
    · filter_upwards with z
      rw [norm_mul, unitE, one_mul]
      exact h z.1 z.2
  rw [transform_one, transform, integral_prod_symm _ hprod]
  apply integral_congr_ae
  filter_upwards with y
  rw [row, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [← mul_assoc, ← addE]
  congr 2
  ring

private lemma row_poisson {f : ℝ × ℝ → ℂ} (hf : Continuous f) (hd : Decay f)
    (hf' : Summable (transform f)) (k : ℤ) (y : ℝ) :
    (∑' n : ℤ, row f k (y+n)) =
      ∑' n : ℤ, transform f (k,n) * E (y*n) := by
  have hs : Summable fun j : ℤ => 𝓕 (row f k) j := by
    simp_rw [row_transform hf hd]
    exact hf'.prod_factor k
  have ht := row_transform hf hd k
  obtain ⟨a,M,ha,hM,h⟩ := hd
  have hi : Integrable (w a) := integrable_exp_neg_mul_sq ha
  have hc : Continuous (row f k) := by
    unfold row
    refine continuous_of_dominated (F := fun v x : ℝ => E (-(x*k)) * f (x,v))
      ?_ ?_ (hi.const_mul M) ?_
    · intro v
      apply Continuous.aestronglyMeasurable
      unfold E qParam
      fun_prop
    · intro v
      filter_upwards with x
      rw [norm_mul, unitE, one_mul]
      exact (h x v).trans (mul_le_of_le_one_right (mul_pos hM (w_pos _ _)).le (w_le ha v))
    · filter_upwards with x
      fun_prop
  have hb (v : ℝ) : ‖row f k v‖ ≤ (∫ x, M * w a x) * w a v := by
    rw [row, ← integral_mul_const]
    apply norm_integral_le_of_norm_le ((hi.const_mul M).mul_const _)
    filter_upwards with x
    rw [norm_mul, unitE, one_mul]
    exact h x v
  rw [poisson_one hc (decay_of_bound ha hb) hs y]
  exact tsum_congr fun n => congrArg (· * E (y*n)) (ht n)

private def period (f : ℝ × ℝ → ℂ) (y x : ℝ) : ℂ :=
  ∑' n : ℤ, f (x,y+n)

private lemma period_transform {f : ℝ × ℝ → ℂ} (hf : Continuous f) (hd : Decay f)
    (y : ℝ) (k : ℤ) :
    𝓕 (period f y) k = ∑' n : ℤ, row f k (y+n) := by
  obtain ⟨a,M,ha,_,h⟩ := hd
  have hi : Integrable (w a) := integrable_exp_neg_mul_sq ha
  let g := fun (n : ℤ) (x : ℝ) => E (-(x*k)) * f (x,y+n)
  have hb (n : ℤ) (x : ℝ) : ‖g n x‖ ≤ M * w a x * w a (y+n) := by
    simp only [g, norm_mul, unitE, one_mul]
    exact h _ _
  have hg (n : ℤ) : Integrable (g n) := by
    refine ((hi.const_mul M).mul_const (w a (y+n))).mono' ?_ (Eventually.of_forall (hb n))
    apply Continuous.aestronglyMeasurable
    unfold g E qParam
    fun_prop
  have hs : Summable fun n : ℤ => ∫ x, ‖g n x‖ := by
    apply ((w_sum ha y).mul_left (∫ x, M * w a x)).of_norm_bounded
    intro n
    rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg (g n x)),
      ← integral_mul_const]
    exact integral_mono (hg n).norm ((hi.const_mul M).mul_const _) (hb n)
  rw [transform_one]
  calc
    _ = ∫ x, ∑' n, g n x := by simp only [period, g, tsum_mul_left]
    _ = _ := (integral_tsum_of_summable_integral_norm hg hs).symm

private lemma poisson_two {f : ℝ × ℝ → ℂ} (hf : Continuous f) (hd : Decay f)
    (hf' : Summable (transform f)) (x y : ℝ) :
    (∑' k : ℤ × ℤ, f (x+k.1,y+k.2)) =
      ∑' k : ℤ × ℤ, transform f k * E (x*k.1 + y*k.2) := by
  have hs := sample_sum hd x y
  have hw (k : ℤ) : 𝓕 (period f y) k =
      ∑' n : ℤ, transform f (k,n) * E (y*n) :=
    (period_transform hf hd y k).trans (row_poisson hf hd hf' k y)
  have hF : Summable fun k : ℤ => 𝓕 (period f y) k := by
    simp_rw [hw]
    exact (phased_sum hf' fun k => y*k.2).prod
  obtain ⟨a,M,ha,hM,h⟩ := hd
  have hc : Continuous (period f y) := by
    unfold period
    refine continuous_tsum (f := fun (n : ℤ) (x : ℝ) => f (x,y+n)) ?_
      ((w_sum ha y).mul_left M) ?_
    · intro n
      fun_prop
    · intro n u
      apply (h u (y+n)).trans
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hM.le (w_le ha u))
        (w_pos _ _).le
  have hb (u : ℝ) : ‖period f y u‖ ≤ (M * ∑' n : ℤ, w a (y+n)) * w a u := by
    rw [mul_right_comm M, ← tsum_mul_left]
    exact tsum_of_norm_bounded ((w_sum ha y).mul_left (M*w a u)).hasSum fun n => h u _
  rw [hs.tsum_prod, (phased_sum hf' fun k => x*k.1+y*k.2).tsum_prod]
  change (∑' n : ℤ, period f y (x+n)) = _
  rw [poisson_one hc (decay_of_bound ha hb) hF x]
  apply tsum_congr
  intro k
  rw [hw, ← tsum_mul_right]
  apply tsum_congr
  intro n
  rw [addE, mul_assoc, mul_comm (E (y*n))]


private lemma coercive (a b c d : ℝ) (hd : a*d-b*c ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, δ * (x^2 + y^2) ≤ (a*x+b*y)^2 + (c*x+d*y)^2 := by
  let S := 1 + a^2 + b^2 + c^2 + d^2
  have hS : 0 < S := by unfold S; positivity
  refine ⟨(a*d-b*c)^2 / S, div_pos (sq_pos_of_ne_zero hd) hS, fun x y => ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hS]
  let X := a*x+b*y
  let Y := c*x+d*y
  calc
    _ ≤ (a*d-b*c)^2 * (x^2+y^2) +
        ((a*X+c*Y)^2 + (b*X+d*Y)^2 + X^2 + Y^2) :=
      le_add_of_nonneg_right (by positivity)
    _ = _ := by unfold S X Y; ring

private def realPt (i : ℤ × ℤ) : ℝ × ℝ := (i.1, i.2)

private structure Grid where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

namespace Grid

private def p (g : Grid) (z : ℝ × ℝ) := g.a*z.1 + g.b*z.2
private def r (g : Grid) (z : ℝ × ℝ) := g.c*z.1 + g.d*z.2
private def Δ (g : Grid) := g.c*g.b - g.a*g.d
private def D (g : Grid) := |g.Δ|

private def lin (g : Grid) (t : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    !![t*g.a, t*g.b; t*g.c, t*g.d]

private lemma lin_apply (g : Grid) (t : ℝ) (z : ℝ × ℝ) :
    g.lin t z = (t*g.p z,t*g.r z) := by
  rw [lin, Matrix.toLin_finTwoProd_apply]
  simp only [p, r, mul_add, mul_assoc]

private lemma lin_det (g : Grid) (t : ℝ) :
    LinearMap.det (g.lin t) = -(t^2*g.Δ) := by
  rw [lin, LinearMap.det_toLin, Matrix.det_fin_two_of, Δ]
  ring

private lemma jacobian (g : Grid) (hD : 0 < g.D) {t : ℝ} (ht : 0 < t)
    {F : ℝ × ℝ → ℂ} (hF : Continuous F) :
    (∫ z : ℝ × ℝ, F (g.lin t z)) = ((1/(t^2*g.D) : ℝ) : ℂ) * (∫ z, F z) := by
  have hf : LinearMap.det (g.lin t) ≠ 0 := by
    rw [lin_det]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 ht.ne') (abs_pos.mp hD))
  rw [← integral_map (g.lin t).continuous_of_finiteDimensional.measurable.aemeasurable
    hF.aestronglyMeasurable, Measure.map_linearMap_addHaar_eq_smul_addHaar volume hf,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), Complex.real_smul,
    lin_det, abs_inv, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg _), one_div, D]

private def rotation : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun z := (z.2, -z.1)
  invFun z := (-z.2, z.1)
  left_inv z := by simp
  right_inv z := by simp

private def orient (g : Grid) := if 0 < g.Δ then rotation else rotation.symm

private lemma pairing (g : Grid) (hD : 0 < g.D) (z : ℝ × ℝ) (j : ℤ × ℤ) :
    z.1*(g.orient j).1 + z.2*(g.orient j).2 =
    (g.r z*g.p (realPt j) - g.p z*g.r (realPt j))/g.D := by
  apply (eq_div_iff hD.ne').mpr
  rcases lt_or_gt_of_ne (abs_pos.mp hD) with hn | hp
  · rw [orient, if_neg hn.not_gt, D, abs_of_neg hn]
    change (z.1*((-j.2 : ℤ) : ℝ) + z.2*j.1) * -g.Δ = _
    simp only [Int.cast_neg, Δ, p, r, realPt]
    ring
  · rw [orient, if_pos hp, D, abs_of_pos hp]
    change (z.1*j.2 + z.2*((-j.1 : ℤ) : ℝ)) * g.Δ = _
    simp only [Int.cast_neg, Δ, p, r, realPt]
    ring


private def phase (g : Grid) (c : ℕ) (i j : ℤ × ℤ) :=
  (g.r (realPt i)*g.p (realPt j) - g.p (realPt i)*g.r (realPt j))/(g.D*c)


private lemma shift_linear (a b : ℝ) (c : ℕ) (hc : 0 < c) (u : ℝ) (i n : ℤ × ℤ) :
    u*(a* (realPt (i+c • n)).1 + b* (realPt (i+c • n)).2) =
    (c*u) * (a*(i.1/(c : ℝ)+n.1) + b*(i.2/(c : ℝ)+n.2)) := by
  have hc' : (c : ℝ) ≠ 0 := by positivity
  simp only [realPt, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  simp only [
    nsmul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  field_simp <;> ring


open PairedPoisson
open scoped ComplexConjugate

def wave (g : Grid) (z : ℂ) (t : ℝ) (x : ℝ × ℝ) :=
  Complex.exp (-(Real.pi : ℂ) * (z * ((t*g.p x : ℝ) : ℂ)^2 +
    conj z * ((t*g.r x : ℝ) : ℂ)^2))

theorem wave_norm (g : Grid) (z : ℂ) (t : ℝ) (x : ℝ × ℝ) :
    ‖g.wave z t x‖ = Real.exp (-Real.pi * z.re * t^2 * (g.p x ^ 2 + g.r x ^ 2)) := by
  rw [wave,Complex.norm_exp,← Complex.ofReal_pow,← Complex.ofReal_pow]
  congr 1
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,
    Complex.neg_im,Complex.add_re,Complex.conj_re,neg_zero,mul_zero,zero_mul,sub_zero]
  ring

theorem wave_decay (g : Grid) (hd : 0 < g.D) {z : ℂ} (hz : 0 < z.re)
    {t : ℝ} (ht : 0 < t) : Decay (g.wave z t) := by
  have hdet : g.a*g.d - g.b*g.c ≠ 0 := by
    rw [show g.a*g.d - g.b*g.c = -g.Δ by unfold Δ; ring]
    exact neg_ne_zero.mpr (abs_pos.mp hd)
  obtain ⟨δ,hδ,h⟩ := coercive _ _ _ _ hdet
  refine ⟨Real.pi*z.re*t^2*δ,1,by positivity,one_pos,fun x y => ?_⟩
  rw [wave_norm,one_mul,w,w,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ -Real.pi * z.re * t^2 * (δ * (x^2+y^2)) :=
      mul_le_mul_of_nonpos_left (h x y) (by
        rw [neg_mul,neg_mul]
        exact neg_nonpos.mpr (by positivity))
    _ = _ := by ring

theorem wave_sum (g : Grid) (hd : 0 < g.D) {z : ℂ} (hz : 0 < z.re)
    {t : ℝ} (ht : 0 < t) : Summable (fun j => g.wave z t (realPt j)) := by
  simpa only [zero_add, realPt] using sample_sum (g.wave_decay hd hz ht) 0 0

def fac (g : Grid) (z : ℂ) (t : ℝ) : ℝ :=
  1/(t^2*g.D) * Complex.normSq (PairedPoisson.scalar z)

theorem fac_pos (g : Grid) (hd : 0 < g.D) {z : ℂ} (hz : 0 < z.re)
    {t : ℝ} (ht : 0 < t) : 0 < g.fac z t :=
  mul_pos (one_div_pos.mpr (mul_pos (sq_pos_of_pos ht) hd)) (PairedPoisson.scalar_pos z hz)

theorem axis_product (z : ℂ) (u v x y : ℝ) :
    E (-(x*u+y*v)) * Complex.exp (-(Real.pi : ℂ) *
      (z * (x : ℂ)^2 + conj z * (y : ℂ)^2)) =
    axis z u x * conj (axis z (-v) y) := by
  simp only [E,qParam,axis, map_add,map_mul, ← Complex.exp_conj,map_pow,map_neg,
    Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_one,div_one,map_ofNat,← Complex.exp_add]
  congr 1
  ring

theorem wave_transform (g : Grid) (hd : 0 < g.D) {z : ℂ} (hz : 0 < z.re)
    {t : ℝ} (ht : 0 < t) (j : ℤ × ℤ) :
    transform (g.wave z t) (g.orient j) =
      (g.fac z t : ℂ) * g.wave (conj z⁻¹) (g.D*t)⁻¹ (realPt j) := by
  let v := g.p (realPt j)/(g.D*t)
  let u := -(g.r (realPt j)/(g.D*t))
  let F := fun w : ℝ × ℝ => axis z u w.1 * conj (axis z (-v) w.2)
  have hf : Continuous F := by unfold F axis; fun_prop
  calc
    _ = ∫ w : ℝ × ℝ, F (g.lin t w) := by
      unfold transform
      apply integral_congr_ae
      filter_upwards with w
      have hp : w.1*(g.orient j).1 + w.2*(g.orient j).2 = t*g.p w*u + t*g.r w*v := by
        rw [g.pairing hd]
        unfold u v
        field_simp <;> ring
      rw [hp,lin_apply]
      exact axis_product z u v _ _
    _ = _ := by
      rw [g.jacobian hd ht hf]
      unfold F
      erw [PairedPoisson.pair z hz]
      have he : Complex.exp (-(Real.pi : ℂ) *
          (z⁻¹ * (u : ℂ)^2 + conj (z⁻¹) * (v : ℂ)^2)) =
          g.wave (conj z⁻¹) (g.D*t)⁻¹ (realPt j) := by
        unfold wave u v
        rw [starRingEnd_self_apply]
        simp only [div_eq_mul_inv, Complex.ofReal_neg, Complex.ofReal_mul,
          Complex.ofReal_inv, neg_sq]
        congr 1
        ring
      rw [he,fac]
      simp only [Complex.ofReal_mul, mul_assoc]

theorem dual_pos {z : ℂ} (hz : 0 < z.re) : 0 < (conj z⁻¹).re := by
  have h : z ≠ 0 := by intro h; simp [h] at hz
  rw [Complex.conj_re,Complex.inv_re]
  exact div_pos hz (Complex.normSq_pos.mpr h)

theorem wave_shifted (g : Grid) (hd : 0 < g.D) {z : ℂ} (hz : 0 < z.re)
    {t : ℝ} (ht : 0 < t) (c : ℕ) (i : ℤ × ℤ) :
    (∑' n : ℤ × ℤ, g.wave z t (i.1/(c : ℝ)+n.1, i.2/(c : ℝ)+n.2)) =
      (g.fac z t : ℂ) * ∑' j, g.wave (conj z⁻¹) (g.D*t)⁻¹ (realPt j) * E (g.phase c i j) := by
  have hf : Continuous (g.wave z t) := by unfold wave p r; fun_prop
  have hfft : Summable (transform (g.wave z t)) := by
    apply g.orient.summable_iff.mp
    apply ((g.wave_sum hd (dual_pos hz) (inv_pos.mpr (mul_pos hd ht))).mul_left
      (g.fac z t : ℂ)).congr
    exact fun j => (g.wave_transform hd hz ht j).symm
  rw [poisson_two hf (g.wave_decay hd hz ht) hfft, ← g.orient.tsum_eq, ← tsum_mul_left]
  apply tsum_congr
  intro j
  rw [g.wave_transform hd hz ht, mul_assoc]
  have hp : (i.1/(c : ℝ))*(g.orient j).1 + (i.2/(c : ℝ))*(g.orient j).2 =
      g.phase c i j := by
    rw [g.pairing hd (i.1/(c : ℝ), i.2/(c : ℝ)) j]
    simp only [phase, p, r, realPt, div_eq_mul_inv, mul_inv]
    ring
  rw [hp]

theorem wave_residue (g : Grid) (hd : 0 < g.D) {z : ℂ} (hz : 0 < z.re)
    {c : ℕ} (hc : 0 < c) (i : ℤ × ℤ) :
    (∑' n : ℤ × ℤ, g.wave z 1 (realPt (i+c • n))) =
      (g.fac z c : ℂ) * ∑' j, g.wave (conj z⁻¹) (g.D*c)⁻¹ (realPt j) * E (g.phase c i j) := by
  refine Eq.trans ?_ (g.wave_shifted hd hz (Nat.cast_pos.mpr hc) c i)
  apply tsum_congr
  intro n
  simp only [wave,p,r]
  rw [shift_linear _ _ c hc,shift_linear _ _ c hc,mul_one]

theorem wave_origin (g : Grid) (hd : 0 < g.D) {z : ℂ} (hz : 0 < z.re) :
    (∑' n : ℤ × ℤ, g.wave z 1 (realPt n)) =
      (g.fac z 1 : ℂ) * ∑' j, g.wave (conj z⁻¹) (g.D*1)⁻¹ (realPt j) := by
  simpa [realPt,phase,p,r,E,qParam] using g.wave_residue hd hz (c:=1) one_pos 0

end Grid

private def block (c : ℕ) := Finset.range c ×ˢ Finset.range c

private def point (i : ℕ × ℕ) : ℤ × ℤ := (i.1,i.2)

private lemma residue_unique {c i j : ℕ} (hi : i < c) (hj : j < c) {x y : ℤ}
    (h : (i : ℤ) + c*x = (j : ℤ) + c*y) : i = j ∧ x = y := by
  have hp : (0 : ℤ) < c := by omega
  have hmod := congrArg (· % (c : ℤ)) h
  simp only [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega : 0 ≤ (i : ℤ))
    (by omega : (i : ℤ) < c), Int.emod_eq_of_lt (by omega : 0 ≤ (j : ℤ))
      (by omega : (j : ℤ) < c)] at hmod
  obtain rfl : i = j := by omega
  exact ⟨rfl, mul_left_cancel₀ hp.ne' (add_left_cancel h)⟩

private lemma residue_exists {c : ℕ} (hc : 0 < c) (x : ℤ) :
    ∃ i : ℕ, i < c ∧ ∃ n : ℤ, (i : ℤ) + c*n = x := by
  have hp : (0 : ℤ) < c := by omega
  have hlo := Int.emod_nonneg x hp.ne'
  have hhi := Int.emod_lt_of_pos x hp
  refine ⟨(x % c).toNat, by omega, x / c, ?_⟩
  rw [Int.toNat_of_nonneg hlo, Int.emod_add_mul_ediv]

private def cosets (c : ℕ) (hc : 0 < c) :
    (↥(block c) × (ℤ × ℤ)) ≃ (ℤ × ℤ) :=
  Equiv.ofBijective (fun z => point z.1.val + c • z.2) (by
    constructor
    · rintro ⟨⟨i,hi⟩,x⟩ ⟨⟨j,hj⟩,y⟩ h
      simp only [block, Finset.mem_product, Finset.mem_range] at hi hj
      have hx := congrArg Prod.fst h
      have hy := congrArg Prod.snd h
      simp only [point, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        nsmul_eq_mul] at hx hy
      obtain ⟨e₁,e₂⟩ := residue_unique hi.1 hj.1 hx
      obtain ⟨e₃,e₄⟩ := residue_unique hi.2 hj.2 hy
      exact Prod.ext (Subtype.ext (Prod.ext e₁ e₃)) (Prod.ext e₂ e₄)
    · intro z
      obtain ⟨i,hi,x,hx⟩ := residue_exists hc z.1
      obtain ⟨j,hj,y,hy⟩ := residue_exists hc z.2
      refine ⟨(⟨(i,j),by simp [block,hi,hj]⟩,(x,y)), ?_⟩
      ext <;> simp [point, nsmul_eq_mul, hx, hy])

private lemma weighted_sum {c : ℕ} (hc : 0 < c) (W : ℤ × ℤ → ℂ)
    (hw : ∀ i j, W (i + c • j) = W i) {f : ℤ × ℤ → ℂ} (hf : Summable f) :
    Summable (fun i => W i * f i) ∧
    (∑' i, W i * f i) = ∑ i ∈ block c, W (point i) * ∑' n, f (point i+c • n) := by
  let e := cosets c hc
  let F := fun z : ↥(block c) × (ℤ × ℤ) => W (e z) * f (e z)
  have hrow (i : ↥(block c)) : Summable fun n => F (i,n) := by
    have hinj : Function.Injective (fun n => e (i,n)) :=
      fun _ _ h => congrArg Prod.snd (e.injective h)
    apply ((hf.comp_injective hinj).mul_left (W (point i))).congr
    intro n
    change W (point i) * f (point i + c • n) = W (point i + c • n) * f (point i + c • n)
    rw [hw]
  have hF : Summable F := by
    apply Summable.of_norm
    apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    exact ⟨fun i => (hrow i).norm, Summable.of_finite⟩
  refine ⟨e.summable_iff.mp hF,?_⟩
  rw [← e.tsum_eq]
  change (∑' z, F z) = _
  rw [hF.tsum_prod, tsum_fintype, ← Finset.sum_coe_sort (block c)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  change W (point i + c • n) * f (point i + c • n) = W (point i) * f (point i + c • n)
  rw [hw]


end SplitPoisson
end

namespace SplitPoisson.Grid
open SignedLattice BinarySupport
open scoped ComplexConjugate
noncomputable section

private def orthogonal (L : Form) : Grid :=
  let s := Real.sqrt (2 * L.M)
  ⟨(L.p (1,0) + L.r (1,0)) / s, (L.p (0,1) + L.r (0,1)) / s,
   (L.p (1,0) - L.r (1,0)) / s, (L.p (0,1) - L.r (0,1)) / s⟩

variable {L : Form}

private theorem orthogonal_disc (q : L.Coeff) :
    (orthogonal L).D ^ 2 = ((q.b^2-4*q.a*q.c : ℤ) : ℝ) := by
  have hm := L.pos
  have h : (orthogonal L).Δ = -(L.D / L.M) := by
    simp only [Δ, orthogonal, Form.D, div_mul_div_comm, ← sq,
      Real.sq_sqrt (show 0 ≤ 2 * L.M by positivity)]
    field_simp
    ring
  rw [D, sq_abs, h, neg_sq, q.discr]

private theorem orthogonal_Q (q : L.Coeff) (i : ℤ × ℤ) :
    (orthogonal L).p (realPt i)^2 - (orthogonal L).r (realPt i)^2 =
      2 * (Q q.a q.b q.c i : ℝ) := by
  rw [← q.norm_form, SignedLattice.coord L.p i, SignedLattice.coord L.r i]
  have hm := L.pos
  simp only [orthogonal, p, r, realPt, div_mul_eq_mul_div, ← add_div, div_pow,
    Real.sq_sqrt (show 0 ≤ 2 * L.M by positivity)]
  field_simp
  ring

private theorem wave_split (g : Grid) (u v t : ℝ) (j : ℤ × ℤ) (Q : ℤ)
    (h : g.p (realPt j)^2 - g.r (realPt j)^2 = 2 * (Q : ℝ)) :
    g.wave ((u : ℂ) + (v : ℂ) * Complex.I) t (realPt j) =
      E (-v*t^2*Q) *
        ↑(Real.exp (-Real.pi*u*t^2*(g.p (realPt j)^2 + g.r (realPt j)^2))) := by
  have hc := congrArg Complex.ofReal h
  push_cast at hc
  simp only [wave, E, Function.Periodic.qParam, Complex.ofReal_one, div_one,
    Complex.ofReal_exp, ← Complex.exp_add, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  congr 1
  push_cast
  linear_combination -(Real.pi : ℂ) * (v : ℂ) * Complex.I * (t : ℂ)^2 * hc

private theorem wave_whole (g : Grid) (u : ℝ) (C : ℕ) (m : ℤ)
    (hd : 0 < g.D) (hm : (C : ℝ) = g.D^2 * m) (j : ℤ × ℤ) (Q : ℤ)
    (h : g.p (realPt j)^2 - g.r (realPt j)^2 = 2 * (Q : ℝ)) :
    g.wave (conj ((C : ℂ) * (u + Complex.I))) (g.D * 1)⁻¹ (realPt j) =
      ↑(Real.exp (-Real.pi*(C*u)*(g.D * 1)⁻¹^2*
        (g.p (realPt j)^2 + g.r (realPt j)^2))) := by
  have hz : conj ((C : ℂ) * (u + Complex.I)) =
      ((C*u : ℝ) : ℂ) + Complex.ofReal (-(C : ℝ)) * Complex.I := by
    simp
    <;> ring
  rw [hz, wave_split g _ _ _ j Q h]
  have he : -(-(C : ℝ)) * (g.D * 1)⁻¹^2 * Q = ((m * Q : ℤ) : ℝ) := by
    rw [hm, Int.cast_mul]
    field_simp
  rw [he]
  have he' : E (((m*Q : ℤ)) : ℝ) = 1 := by
    simpa [E, root] using (root_ker (C := 1) (by decide) (m*Q)).mpr (by simp)
  rw [he', one_mul]

private def radial (g : Grid) (C : ℕ) (j : ℤ × ℤ) :=
  Real.exp (-Real.pi*C*(g.D * C)⁻¹^2*(g.p (realPt j)^2 + g.r (realPt j)^2))

private theorem wave_coset (g : Grid) (n C : ℕ) (j : ℤ × ℤ) (Q : ℤ)
    (h : g.p (realPt j)^2 - g.r (realPt j)^2 = 2 * (Q : ℝ)) :
    g.wave (conj ((C : ℂ) * (((n+1 : ℕ) : ℂ) - Complex.I))) (g.D * C)⁻¹ (realPt j) =
      E (-(C : ℝ)*(g.D * C)⁻¹^2*Q) * (g.radial C j : ℂ) ^ (n+1) := by
  have hz : conj ((C : ℂ) * (((n+1 : ℕ) : ℂ) - Complex.I)) =
      ((C * ((n+1 : ℕ) : ℝ) : ℝ) : ℂ) + ((C : ℝ) : ℂ) * Complex.I := by
    simp
    <;> ring
  rw [hz, wave_split g _ _ _ j Q h, radial, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
  congr 3
  ring

end
end SplitPoisson.Grid

namespace SplitPoisson.Grid
open SignedLattice BinarySupport Function.Periodic
open scoped ComplexConjugate
noncomputable section
variable {L : Form}

private theorem root_period (q : L.Coeff) (C : ℕ) (hc : 0 < C) (i j : ℤ × ℤ) :
    root C (Q q.a q.b q.c (i+C • j)) = root C (Q q.a q.b q.c i) := by
  obtain ⟨n, hn⟩ := L.norm_shift i j C
  rw [q.norm_form, q.norm_form] at hn
  have hi : Q q.a q.b q.c (i+C • j) = Q q.a q.b q.c i + C*n := by exact_mod_cast hn
  rw [hi, root_add, (root_ker hc _).mpr (dvd_mul_right _ _), mul_one]

private theorem wave_shift (q : L.Coeff) (C : ℕ) (hc : 0 < C) (z : ℂ) (j : ℤ × ℤ) :
    (orthogonal L).wave z 1 (realPt j) =
      root C (Q q.a q.b q.c j) *
      (orthogonal L).wave (z + Complex.I / C) 1 (realPt j) := by
  have h := congrArg Complex.ofReal (orthogonal_Q q j)
  push_cast at h
  have hC : (C : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  simp only [wave, root, qParam, Complex.ofReal_one, div_one, one_mul,
    ← Complex.exp_add, map_add, map_div₀, Complex.conj_I, map_natCast]
  congr 1
  push_cast
  field_simp
  <;> ring_nf
  <;> linear_combination Complex.I * h

private theorem radial_zero (g : Grid) (C : ℕ) : g.radial C 0 = 1 := by
  simp [radial, p, r, realPt]

private theorem radial_strict (g : Grid) (hd : 0 < g.D) (C : ℕ) (hc : 0 < C)
    (j : ℤ × ℤ) (hj : j ≠ 0) : g.radial C j < 1 := by
  have hdet : g.c*g.b - g.a*g.d ≠ 0 := abs_pos.mp hd
  have h : 0 < g.p (realPt j)^2 + g.r (realPt j)^2 := by
    by_contra! h
    have hp : g.p (realPt j) = 0 := by nlinarith [sq_nonneg (g.r (realPt j))]
    have hr : g.r (realPt j) = 0 := by nlinarith [sq_nonneg (g.p (realPt j))]
    simp only [p,r,realPt] at hp hr
    have h1 : (j.1 : ℝ) = 0 := by
      apply mul_left_cancel₀ hdet
      linear_combination g.b * hr - g.d * hp
    have h2 : (j.2 : ℝ) = 0 := by
      apply mul_left_cancel₀ hdet
      linear_combination g.c * hp - g.a * hr
    apply hj
    ext
    · exact_mod_cast h1
    · exact_mod_cast h2
  rw [radial, Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos)
      (Nat.cast_pos.mpr hc)) (by positivity)) h

end
end SplitPoisson.Grid

namespace SplitPoisson.Grid
open SignedLattice BinarySupport
open scoped ComplexConjugate
noncomputable section
variable {L : Form}

private def modulation (g : Grid) (C : ℕ) (F : ℤ × ℤ → ℤ)
    (i : ℕ × ℕ) (j : ℤ × ℤ) : ℂ :=
  E (-(C : ℝ)*(g.D * C)⁻¹^2*F j) * E (g.phase C (point i) j)

private theorem radial_sum (g : Grid) (hd : 0 < g.D) (C : ℕ) (hc : 0 < C) :
    Summable (g.radial C) := by
  have hC : 0 < (C : ℂ).re := by simpa using (Nat.cast_pos.mpr hc : 0 < (C : ℝ))
  apply (g.wave_sum hd hC (inv_pos.mpr (mul_pos hd (Nat.cast_pos.mpr hc)))).norm.congr
  intro j
  simp only [wave_norm,radial,Complex.natCast_re]

private theorem whole_nonneg (q : L.Coeff) (C : ℕ) (m : ℤ)
    (hd : 0 < (orthogonal L).D) (hm : (C : ℝ) = (orthogonal L).D^2 * m)
    (z : ℂ) (hz : 0 < z.re) (u : ℝ) (he : z⁻¹ = (C : ℂ)*(u+Complex.I)) :
    ∃ a : ℝ, 0 ≤ a ∧ (∑' i, (orthogonal L).wave z 1 (realPt i)) = (a : ℂ) := by
  let g := orthogonal L
  let R (j : ℤ × ℤ) := Real.exp (-Real.pi*(C*u)*(g.D * 1)⁻¹^2*
        (g.p (realPt j)^2 + g.r (realPt j)^2))
  refine ⟨g.fac z 1 * ∑' j, R j,mul_nonneg (g.fac_pos hd hz one_pos).le
    (tsum_nonneg (fun j => (Real.exp_pos _).le)),?_⟩
  rw [wave_origin _ hd hz,he,Complex.ofReal_mul,Complex.ofReal_tsum]
  apply congrArg (_ * ·)
  exact tsum_congr fun j => wave_whole g u C m hd hm j _ (orthogonal_Q q j)

private theorem beta_coset (q : L.Coeff) (C : ℕ) (hc : 0 < C)
    (hd : 0 < (orthogonal L).D) (z : ℂ) (hz : 0 < z.re) (n : ℕ)
    (he : z⁻¹ = (C : ℂ)*(((n+1 : ℕ) : ℂ)-Complex.I)) (i : ℕ × ℕ) :
    let g := orthogonal L
    (∑' x : ℤ × ℤ, g.wave z 1 (realPt (point i + C • x))) =
      (g.fac z C : ℂ) * ∑' j, g.modulation C (Q q.a q.b q.c) i j *
        (g.radial C j : ℂ) ^ (n+1) := by
  intro g
  rw [wave_residue g hd hz hc, he]
  apply congrArg (_ * ·)
  apply tsum_congr
  intro j
  rw [wave_coset g n C j _ (orthogonal_Q q j),modulation]
  ring

private theorem reciprocal_data (C : ℕ) (hc : 0 < C) (n : ℕ) :
    ∃ z : ℂ, ∃ u : ℝ, 0 < z.re ∧ 0 < (z+Complex.I/C).re ∧
      z⁻¹ = (C : ℂ)*(u+Complex.I) ∧
      (z+Complex.I/C)⁻¹ = (C : ℂ)*(((n+1 : ℕ) : ℂ)-Complex.I) := by
  let t : ℝ := ((n+1 : ℕ) : ℝ)⁻¹
  have ht : 0 < t := by unfold t; positivity
  let z := ((t : ℂ) - Complex.I) / ((C : ℂ) * (1 + (t : ℂ)^2))
  obtain ⟨ha,hb⟩ := PairedPoisson.reciprocal C t (Nat.cast_pos.mpr hc) ht
  have ha' : z⁻¹ = (C : ℂ)*(t+Complex.I) := by simpa only [Complex.ofReal_natCast] using ha
  have hb' : (z+Complex.I/C)⁻¹ = (C : ℂ)*(((n+1 : ℕ) : ℂ)-Complex.I) := by
    simpa only [z,t,Complex.ofReal_natCast,Complex.ofReal_inv,one_div,inv_inv] using hb
  refine ⟨z,t,?_,?_,ha',hb'⟩
  · have hz : 0 < (z⁻¹).re := by rw [ha']; simp <;> positivity
    simpa only [Complex.conj_re,inv_inv] using dual_pos hz
  · have hz : 0 < ((z+Complex.I/C)⁻¹).re := by rw [hb']; simp <;> positivity
    simpa only [Complex.conj_re,inv_inv] using dual_pos hz

private theorem positive_sequence (q : L.Coeff) (C : ℕ) (hc : 0 < C) (m : ℤ)
    (hd : 0 < (orthogonal L).D) (hm : (C : ℝ) = (orthogonal L).D^2 * m)
    (n : ℕ) :
    let g := orthogonal L
    let F := Q q.a q.b q.c
    ∃ a : ℝ, 0 ≤ a ∧
      (∑ i ∈ block C, root C (F (point i)) * ∑' j,
        g.modulation C F i j * (g.radial C j : ℂ)^(n+1)) = (a : ℂ) := by
  intro g F
  obtain ⟨z,u,hz,hb,he,he'⟩ := reciprocal_data C hc n
  let β := z + Complex.I/C
  obtain ⟨a,ha,hval⟩ := whole_nonneg q C m hd hm z hz u he
  have hfac : 0 < g.fac β C := g.fac_pos hd hb (Nat.cast_pos.mpr hc)
  refine ⟨a/g.fac β C,div_nonneg ha hfac.le,?_⟩
  rw [Complex.ofReal_div]
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr hfac.ne')).mpr
  have hs := (weighted_sum hc (fun i => root C (F i)) (root_period q C hc)
    (g.wave_sum hd hb one_pos)).2
  have hs' : (∑' i, g.wave z 1 (realPt i)) =
      ∑' i, root C (F i) * g.wave β 1 (realPt i) := tsum_congr (wave_shift q C hc z)
  rw [← hval,hs',hs,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [beta_coset q C hc hd β hb n he' i]
  ring

private theorem gauss_sign (q : L.Coeff) (C : ℕ) (hc : 0 < C)
    (hD : 0 < L.D) (hd : (q.b^2-4*q.a*q.c).natAbs ∣ C) :
    let G := ∑ i ∈ Finset.range C ×ˢ Finset.range C, root C (Q q.a q.b q.c (i.1,i.2))
    G = (‖G‖ : ℂ) := by
  let g := orthogonal L
  let F := Q q.a q.b q.c
  have hpos : 0 < g.D := by
    have hs : 0 < g.D^2 := by
      rw [orthogonal_disc q,q.discr]
      exact pow_pos (div_pos hD L.pos) _
    nlinarith [show 0 ≤ g.D from abs_nonneg _]
  have hm : (q.b^2-4*q.a*q.c) ∣ (C : ℤ) := Int.natAbs_dvd_natAbs.mp (by simpa using hd)
  obtain ⟨m,hm⟩ := hm
  have hdiv : (C : ℝ) = g.D^2*m := by
    rw [orthogonal_disc q]
    exact_mod_cast hm
  choose a ha h using fun n => positive_sequence q C hc m hpos hdiv n
  refine RealGaussSign.sign (block C) (fun i => root C (F (point i))) (g.radial C)
    (g.radial_sum hpos C hc) (g.radial_zero C) (fun _ => (Real.exp_pos _).le)
    (g.radial_strict hpos C hc) (g.modulation C F) ?_ ?_ a ha h
  · intro i j
    rw [modulation,norm_mul,unitE,unitE,mul_one]

  · intro i
    simp [modulation,F,Q,phase,realPt,p,r,E,Function.Periodic.qParam]

theorem final_real : SignedLattice.Target := by
  apply from_gauss
  intro K _ _ hK e f hef J hj g L ho q C hc h2 hd k hk
  exact gauss_from_sign _ _ _ _ hc h2 hd _ (div_pos ho L.pos) q.discr
    (gauss_sign q C hc ho hd) k hk

end
end SplitPoisson.Grid

end

theorem real_case : RealVertical.Input2 :=
  RealTransform.bridge SplitPoisson.Grid.final_real

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  exact real_case
