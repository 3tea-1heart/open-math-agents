import OMAReductions.R_mo_49937_R3_H2_R1_H1_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.PGroup
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.RingTheory.Frobenius
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Proof of mo-49937.R3.H2.R1.H1.R1.H2
-- Odd primes, inertia, arithmetic Frobenius and iterated halving.
-- Research by qtyan0721 with OpenAI Codex (GPT-6).
-- Weierstrass and torsion lemmas are shared with our adjoining level-eight proof.
-- Original formulation by @chenyangsu.

section
noncomputable section
open scoped Classical
open WeierstrassCurve WeierstrassCurve.Affine
namespace MO49937.Adapter
abbrev Ω := AlgebraicClosure ℚ
abbrev Γ := Ω ≃ₐ[ℚ] Ω
abbrev W (E : WeierstrassCurve ℚ) := E.toAffine.baseChange Ω
abbrev Pt (E : WeierstrassCurve ℚ) := (W E).Point
abbrev act (E : WeierstrassCurve ℚ) (g : Γ) : Pt E →+ Pt E :=
  Point.map (W' := E.toAffine) g.toAlgHom
section Affine
variable {K : Type} [Field K] {V : WeierstrassCurve.Affine K}
def X : V.Point → K
  | .zero => 0
  | .some x _ _ => x
def Y : V.Point → K
  | .zero => 0
  | .some _ y _ => y
theorem abscissa (P : V.Point) : X (-P) = X P := by cases P <;> rfl
theorem ordinate {P : V.Point} (h : P ≠ 0) : Y (-P) = -Y P - V.a₁*X P - V.a₃ := by
  cases P with
  | zero => exact (h rfl).elim
  | some => rfl
theorem separate {P Q : V.Point} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (e : X P = X Q) : P=Q ∨ P= -Q := by
  cases P with
  | zero => exact (hP rfl).elim
  | some x y h =>
    cases Q with
    | zero => exact (hQ rfl).elim
    | some z w k => exact (Point.X_eq_iff (h₁:=h) (h₂:=k)).mp e
theorem equation {P : V.Point} (hP : P ≠ 0) :
    Y P^2 + V.a₁*X P*Y P + V.a₃*Y P = X P^3 + V.a₂*X P^2 + V.a₄*X P + V.a₆ := by
  cases P with
  | zero => exact (hP rfl).elim
  | some x y h => exact (equation_iff x y).mp h.1

end Affine

theorem mapX (E : WeierstrassCurve ℚ) (g : Γ) (P : Pt E) :
    g (X P) = X (act E g P) := by
  cases P with
  | zero => exact map_zero g
  | some => rfl

end MO49937.Adapter

end
end

section
noncomputable section
open scoped Classical
namespace MO49937.Adapter
open WeierstrassCurve WeierstrassCurve.Affine
section Doubling
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] (V : WeierstrassCurve.Affine K)

def doubleEq (z x : K) : K :=
  x^4 - 4*z*x^3 - (V.b₄ + z*V.b₂)*x^2 - (2*V.b₆ + 2*z*V.b₄)*x - (V.b₈ + z*V.b₆)

theorem root_doubleEq (z : K) : ∃ x, doubleEq V z x = 0 := by
  let p : Polynomial K := Polynomial.X^4 - Polynomial.C (4*z)*Polynomial.X^3 -
    Polynomial.C (V.b₄ + z*V.b₂)*Polynomial.X^2 -
    Polynomial.C (2*V.b₆ + 2*z*V.b₄)*Polynomial.X^1 - Polynomial.C (V.b₈ + z*V.b₆)
  have hd : p.degree ≠ 0 := by
    intro e
    have h := congrArg (fun f : Polynomial K => f.coeff 4) (Polynomial.eq_C_of_degree_eq_zero e)
    simp only [p,Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_C] at h
    norm_num at h
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root p hd
  exact ⟨x,by simpa [Polynomial.IsRoot,p,doubleEq] using hx⟩

theorem above [V.IsElliptic] (x : K) : ∃ y, V.Nonsingular x y := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq ((V.a₁*x + V.a₃)^2 +
      4*(x^3 + V.a₂*x^2 + V.a₄*x + V.a₆)) (n := 2) (by decide)
  refine ⟨(r - (V.a₁*x + V.a₃))/2,?_⟩
  rw [← equation_iff_nonsingular, equation_iff]
  linear_combination hr/4

omit [CharZero K] [IsAlgClosed K] in
theorem cross_double {x y : K} (h : V.Nonsingular x y) (z : K) :
    let v := 3*x^2 + 2*V.a₂*x + V.a₄ - V.a₁*y
    let d := y - V.negY x y
    v^2 + V.a₁*v*d - (V.a₂+2*x+z)*d^2 = doubleEq V z x := by
  have hc := (equation_iff x y).mp h.1
  dsimp only [doubleEq,negY,b₂,b₄,b₆,b₈]
  linear_combination -(V.a₁^2+4*V.a₂+8*x+4*z)*hc

omit [CharZero K] [IsAlgClosed K] in
theorem double_of_root {x y z : K} (h : V.Nonsingular x y) (hx : doubleEq V z x=0) :
    ∃ P : V.Point, (2:ℤ) • P ≠ 0 ∧ X ((2:ℤ) • P) = z := by
  have hc := (cross_double V h z).trans hx
  have hy : y ≠ V.negY x y := by
    intro e
    rw [sub_eq_zero.mpr e,mul_zero,add_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_zero] at hc
    have hh := (nonsingular_iff x y).mp h
    exact (hh.2.resolve_right (not_not.mpr e)) (sub_eq_zero.mp (sq_eq_zero_iff.mp hc)).symm
  refine ⟨Point.some x y h,?_⟩
  rw [two_zsmul, Point.add_of_Y_ne hy]
  refine ⟨Point.some_ne_zero _,?_⟩
  change V.addX x x (V.slope x x y y) = z
  rw [slope_of_Y_ne rfl hy]
  unfold addX
  have hd := sub_ne_zero.mpr hy
  field_simp
  linear_combination hc

theorem halve [V.IsElliptic] (R : V.Point) : ∃ P : V.Point, (2:ℤ) • P=R := by
  by_cases hR : R=0
  · exact ⟨0,by rw [hR,smul_zero]⟩
  obtain ⟨x,hx⟩ := root_doubleEq V (X R)
  obtain ⟨y,h⟩ := above V x
  obtain ⟨P,hP,hz⟩ := double_of_root V h hx
  rcases separate hP hR hz with e|e
  · exact ⟨P,e⟩
  · exact ⟨-P,by rw [smul_neg,e,neg_neg]⟩

end Doubling
end MO49937.Adapter

end
end

section
noncomputable section
open scoped Classical
namespace MO49937.Adapter
open WeierstrassCurve WeierstrassCurve.Affine

section Two
variable {K : Type} [Field K] [CharZero K] {V : WeierstrassCurve.Affine K}

/-- Four distinct roots are impossible. We do not need a choice of a splitting. -/
theorem only_three (a b c x y z t : K)
    (hx : 4*x^3 + a*x^2 + b*x + c=0) (hy : 4*y^3 + a*y^2 + b*y + c=0)
    (hz : 4*z^3 + a*z^2 + b*z + c=0) (ht : 4*t^3 + a*t^2 + b*t + c=0)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : t=x ∨ t=y ∨ t=z := by
  have cut (u v : K) (hu : 4*u^3+a*u^2+b*u+c=0)
      (hv : 4*v^3+a*v^2+b*v+c=0) (ne : u ≠ v) :
      4*(u^2+u*v+v^2)+a*(u+v)+b=0 := by
    apply (mul_eq_zero.mp (show (u-v)*(4*(u^2+u*v+v^2)+a*(u+v)+b)=0 by
      linear_combination hu - hv)).resolve_left (sub_ne_zero.mpr ne)
  have line (u : K) (hu : 4*u^3+a*u^2+b*u+c=0) (xu : x ≠ u) (yu : y ≠ u) :
      4*(x+y+u)+a=0 := by
    have p := cut x y hx hy xy
    have q := cut x u hx hu xu
    exact (mul_eq_zero.mp (show (y-u)*(4*(x+y+u)+a)=0 by
      linear_combination p - q)).resolve_left (sub_ne_zero.mpr yu)
  by_cases tx : t=x
  · exact .inl tx
  by_cases ty : t=y
  · exact .inr (.inl ty)
  right;right
  have p := line z hz xz yz
  have q := line t ht (Ne.symm tx) (Ne.symm ty)
  linear_combination (q-p)/4

omit [CharZero K] in
theorem neg_of_two {P : V.Point} (h : (2:ℤ) • P=0) : -P=P := by
  rw [two_zsmul] at h
  exact (eq_neg_of_add_eq_zero_left h).symm

omit [CharZero K] in
theorem two_root {P : V.Point} (hp : P ≠ 0) (h : (2:ℤ) • P=0) :
    4*X P^3 + V.b₂*X P^2 + (2*V.b₄)*X P + V.b₆ = 0 := by
  have he := equation hp
  have hy := ordinate hp
  rw [neg_of_two h] at hy
  unfold b₂ b₄ b₆
  linear_combination (2*Y P+V.a₁*X P+V.a₃)*hy - 4*he

omit [CharZero K] in
theorem two_sep {P Q : V.Point} (hp : P ≠ 0) (hq : Q ≠ 0)
    (h : (2:ℤ) • Q=0) (e : X P = X Q) : P=Q := by
  rcases separate hp hq e with e|e
  · exact e
  · exact e.trans (neg_of_two h)

theorem two_span {U V' : V.Point} (hu : (2:ℤ) • U=0) (hv : (2:ℤ) • V'=0)
    (nu : U ≠ 0) (nv : V' ≠ 0) (ne : U ≠ V')
    {T : V.Point} (ht : (2:ℤ) • T=0) : T=0 ∨ T=U ∨ T=V' ∨ T=U+V' := by
  by_cases nt : T=0
  · exact .inl nt
  have hs : (2:ℤ) • (U+V')=0 := by rw [smul_add,hu,hv,add_zero]
  have ns : U+V' ≠ 0 := fun e => ne ((eq_neg_of_add_eq_zero_left e).trans (neg_of_two hv))
  have e1 : U ≠ U+V' := by simpa using nv
  have e2 : V' ≠ U+V' := by simpa using nu
  have hc := only_three V.b₂ (2*V.b₄) V.b₆ (X U) (X V') (X (U+V')) (X T)
    (two_root nu hu) (two_root nv hv) (two_root ns hs) (two_root nt ht)
    (fun e => ne (two_sep nu nv hv e)) (fun e => e1 (two_sep nu ns hs e))
    (fun e => e2 (two_sep nv ns hs e))
  right
  exact hc.imp (two_sep nt nu hu) (Or.imp (two_sep nt nv hv) (two_sep nt ns hs))
end Two
end MO49937.Adapter

end
end
section
noncomputable section
open scoped Classical
namespace MO49937.Adapter
open WeierstrassCurve WeierstrassCurve.Affine
variable {E : WeierstrassCurve ℚ}

instance elliptic (E : WeierstrassCurve ℚ) [E.IsElliptic] : WeierstrassCurve.IsElliptic (W E) := by
  change (E.map (algebraMap ℚ Ω)).IsElliptic
  exact (E.map (algebraMap ℚ Ω)).isElliptic_iff.mpr (by rw [map_Δ]; exact E.isUnit_Δ.map _)

theorem compose (g h : Γ) (P : Pt E) : act E (g*h) P=act E g (act E h P) := by
  exact (Point.map_map (W':=E.toAffine) h.toAlgHom g.toAlgHom P).symm

end MO49937.Adapter

end
end

section
noncomputable section
open scoped Classical
namespace MO49937.Adapter
open WeierstrassCurve WeierstrassCurve.Affine

section Roots
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] (V : WeierstrassCurve.Affine K)

def Roots (a b c : K) : Prop :=
  V.b₂ = -4*(a+b+c) ∧ V.b₄ = 2*(a*b+b*c+c*a) ∧ V.b₆ = -4*a*b*c

theorem roots : ∃ a b c : K, Roots V a b c := by
  let f : Polynomial K := Polynomial.C 4*Polynomial.X^3 +
    Polynomial.C V.b₂*Polynomial.X^2 + Polynomial.C (2*V.b₄)*Polynomial.X^1 +
    Polynomial.C V.b₆
  have hd : f.degree ≠ 0 := by
    intro e
    have h := congrArg (fun p : Polynomial K => p.coeff 3) (Polynomial.eq_C_of_degree_eq_zero e)
    simp only [f,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_C] at h
    norm_num at h
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root f hd
  have hx : 4*a^3 + V.b₂*a^2 + 2*V.b₄*a + V.b₆=0 := by
    simpa [Polynomial.IsRoot,f] using ha
  let S := -V.b₂/4-a
  let D := V.b₄/2-a*S
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (S^2-4*D) (n := 2) (by decide)
  refine ⟨a,(S+r)/2,(S-r)/2,?_,?_,?_⟩
  · unfold S; ring
  · unfold D S at hr
    unfold S
    linear_combination hr/2
  · unfold D S at hr
    unfold S
    linear_combination hx - a*hr

omit [CharZero K] [IsAlgClosed K] in
theorem root_identity {a b c : K} (h : Roots V a b c) :
    4*a^3 + V.b₂*a^2 + 2*V.b₄*a + V.b₆=0 := by
  rw [h.1,h.2.1,h.2.2];ring

omit [IsAlgClosed K] in
theorem factor_double {a b c : K} (h : Roots V a b c) (x : K) :
    doubleEq V a x = ((x-a)^2-(a-b)*(a-c))^2 := by
  have hb : V.b₈ = (V.b₂*V.b₆-V.b₄^2)/4 := by linear_combination V.b_relation/4
  unfold doubleEq
  rw [hb,h.1,h.2.1,h.2.2]
  ring

omit [CharZero K] [IsAlgClosed K] in
theorem root_to_two {P : V.Point} (hp : P ≠ 0)
    (hr : 4*X P^3+V.b₂*X P^2+2*V.b₄*X P+V.b₆=0) :
    (2:ℤ) • P=0 := by
  have he := equation hp
  have hy : 2*Y P+V.a₁*X P+V.a₃=0 := by
    apply sq_eq_zero_iff.mp
    unfold b₂ b₄ b₆ at hr
    linear_combination hr+4*he
  rw [two_zsmul,add_eq_zero_iff_eq_neg]
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    change 2*y+V.a₁*x+V.a₃=0 at hy
    have e : y=V.negY x y := by unfold negY; linear_combination hy
    rw [Point.neg_some]
    rw [Point.some.injEq]
    exact ⟨rfl,e⟩

omit [CharZero K] [IsAlgClosed K] in
theorem marked_double {x y z : K} (h : V.Nonsingular x y) (hx : doubleEq V z x=0) :
    ∃ P : V.Point, X P=x ∧ (2:ℤ) • P ≠ 0 ∧ X ((2:ℤ) • P) = z := by
  have hc := (cross_double V h z).trans hx
  have hy : y ≠ V.negY x y := by
    intro e
    rw [sub_eq_zero.mpr e,mul_zero,add_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_zero] at hc
    have hh := (nonsingular_iff x y).mp h
    exact (hh.2.resolve_right (not_not.mpr e)) (sub_eq_zero.mp (sq_eq_zero_iff.mp hc)).symm
  refine ⟨Point.some x y h,rfl,?_⟩
  rw [two_zsmul, Point.add_of_Y_ne hy]
  refine ⟨Point.some_ne_zero _,?_⟩
  change V.addX x x (V.slope x x y y) = z
  rw [slope_of_Y_ne rfl hy]
  unfold addX
  have hd := sub_ne_zero.mpr hy
  field_simp
  linear_combination hc

theorem point_above_two [V.IsElliptic] {a b c : K} (h : Roots V a b c) :
    ∃ P : V.Point, (2:ℤ) • P ≠ 0 ∧ (2:ℤ) • ((2:ℤ) • P)=0 ∧
      X ((2:ℤ) • P)=a ∧ (X P-a)^2=(a-b)*(a-c) ∧ X P-a ≠ 0 := by
  obtain ⟨x,hx⟩ := root_doubleEq V a
  obtain ⟨y,hy⟩ := above V x
  obtain ⟨P,hP,h2,hz⟩ := marked_double V hy hx
  have ht := root_to_two V h2 (by rw [hz];exact root_identity V h)
  have hs : (X P-a)^2=(a-b)*(a-c) := by
    rw [factor_double V h] at hx
    rw [hP]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
  refine ⟨P,h2,ht,hz,hs,?_⟩
  intro e
  have hn : P ≠ 0 := by intro e';rw [e',zsmul_zero] at h2;exact h2 rfl
  have he : P=(2:ℤ) • P := two_sep hn h2 ht ((sub_eq_zero.mp e).trans hz.symm)
  exact h2 ((congrArg (fun t : V.Point => (2:ℤ) • t) he).trans ht)
end Roots
end MO49937.Adapter

end
end
section
noncomputable section
open scoped Classical
namespace MO49937.Adapter
open WeierstrassCurve WeierstrassCurve.Affine

def CubicZero (E : WeierstrassCurve ℚ) (x : Ω) : Prop :=
  4*x^3 + (W E).b₂*x^2 + (2*(W E).b₄)*x + (W E).b₆ = 0

def TwoField (E : WeierstrassCurve ℚ) : IntermediateField ℚ Ω :=
  IntermediateField.adjoin ℚ {x | CubicZero E x}
end MO49937.Adapter

end
end

noncomputable section
open scoped Classical
open WeierstrassCurve WeierstrassCurve.Affine
namespace MO49937.Adapter

variable {E : WeierstrassCurve ℚ} {a b c i : Ω}

theorem rotate (r : Roots (W E) a b c) : Roots (W E) b c a := by
  unfold Roots
  rw [r.1,r.2.1,r.2.2]
  constructor
  · ring
  constructor <;> ring

theorem root_ne [E.IsElliptic] (r : Roots (W E) a b c) : a ≠ b := by
  obtain ⟨P,_,_,_,h,n⟩ := point_above_two (W E) r
  intro hab
  exact n (sq_eq_zero_iff.mp (by rw [h,hab,sub_self,zero_mul]))

theorem cubic_image (g : Γ) {x : Ω} (e : CubicZero E x) : CubicZero E (g x) := by
  have fa (q : ℚ) : g (algebraMap ℚ Ω q)=algebraMap ℚ Ω q := g.commutes q
  have f1 : g (W E).a₁=(W E).a₁ := fa E.a₁
  have f2 : g (W E).a₂=(W E).a₂ := fa E.a₂
  have f3 : g (W E).a₃=(W E).a₃ := fa E.a₃
  have f4 : g (W E).a₄=(W E).a₄ := fa E.a₄
  have f6 : g (W E).a₆=(W E).a₆ := fa E.a₆
  simpa only [CubicZero,b₂,b₄,b₆,map_add,map_pow,map_mul,map_ofNat,
    map_zero,f1,f2,f3,f4,f6] using congrArg g e

theorem which_root (r : Roots (W E) a b c) (x : Ω) (e : CubicZero E x) :
    x=a ∨ x=b ∨ x=c := by
  unfold CubicZero at e
  rw [r.1,r.2.1,r.2.2] at e
  have he : (x-a)*(x-b)*(x-c)=0 := by linear_combination e/4
  simp only [mul_eq_zero,sub_eq_zero] at he
  exact or_assoc.mp he

theorem where_first (r : Roots (W E) a b c) (g : Γ) :
    g a=a ∨ g a=b ∨ g a=c :=
  which_root r _ (cubic_image g (root_identity (W E) r))

theorem second_pair [E.IsElliptic] (r : Roots (W E) a b c) (g : Γ) (ga : g a=a) :
    (g b=b ∧ g c=c) ∨ (g b=c ∧ g c=b) := by
  have gb := where_first (rotate r) g
  have gc := where_first (rotate (rotate r)) g
  have ab := g.injective.ne (root_ne r)
  have bc := g.injective.ne (root_ne (rotate r))
  have ca := g.injective.ne (root_ne (rotate (rotate r)))
  grind

end MO49937.Adapter
end

noncomputable section
open scoped Classical
open WeierstrassCurve WeierstrassCurve.Affine
namespace MO49937.Adapter

section
variable {K : Type} [Field K] [CharZero K] (V : WeierstrassCurve.Affine K)

omit [CharZero K] in
theorem difference_double (a z x : K) :
    doubleEq V a x - doubleEq V z x =
    (z-a)*(4*x^3+V.b₂*x^2+2*V.b₄*x+V.b₆) := by
  unfold doubleEq
  ring

/-- Cross-multiplied Legendre doubling, without assuming a square root of
    the scaling coefficient. The non-normalized equation is useful locally. -/
theorem root_shift {a b c z x : K} (h : Roots V a b c)
    (hz : doubleEq V z x=0) :
    ((x-a)^2-(a-b)*(a-c))^2 =
      4*(z-a)*(x-a)*(x-b)*(x-c) := by
  have hf := difference_double V a z x
  rw [hz,sub_zero,factor_double V h,h.1,h.2.1,h.2.2] at hf
  rw [hf]
  ring

theorem legendre_double {a b c z x : K} (h : Roots V a b c)
    (hz : doubleEq V z x=0) (hc : c-a ≠ 0) :
    let u := (x-a)/(c-a)
    let l := (b-a)/(c-a)
    let t := (z-a)/(c-a)
    (u^2-l)^2 = 4*t*u*(u-1)*(u-l) := by
  dsimp only
  have hq := root_shift V h hz
  field_simp
  linear_combination hq

end
end MO49937.Adapter
end

/- The local dyadic denominator obstruction. No analytic input.
   The integer valuation may have arbitrary ramification index.
   qtyan0721 with OpenAI Codex (GPT-6). -/
namespace MO49937.Halving
variable {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]

def Half (l u x : K) : Prop :=
  (x^2-l)^2 = 4*u*x*(x-1)*(x-l)

/-- The second preimage can be found with no use of a point addition law. -/
theorem reciprocal {x y l u : K} (hl : l ≠ 0) (hy : x*y=l)
    (h : Half l u x) : Half l u y := by
  unfold Half at *
  subst l
  have eq : x^2*((y^2-x*y)^2 - 4*u*y*(y-1)*(y-x*y)) =
      y^2*((x^2-x*y)^2 - 4*u*x*(x-1)*(x-x*y)) := by grind
  rw [h] at eq
  grind

structure Val (K : Type) [Lean.Grind.Field K] where
  v : K → Int
  one : v 1 = 0
  four : v 4 = 0
  mul : ∀ x y : K, x ≠ 0 → y ≠ 0 → v (x*y) = v x + v y
  diff : ∀ x y : K, x ≠ 0 → y ≠ 0 → x ≠ y → min (v x) (v y) ≤ v (x-y)
  sharp : ∀ x y : K, x ≠ 0 → y ≠ 0 → v x ≠ v y → v (x-y) = min (v x) (v y)

theorem slope (d k w a b c : Int)
    (hk : 0 < k) (hd : k < d) (hw : 2*w ≤ d)
    (he : 2*a=k+w+b+c)
    (ha : min (2*w) d ≤ a) (hb : min w 0 ≤ b)
    (ea : 2*w ≠ d → a=min (2*w) d)
    (eb : w ≠ 0 → b=min w 0) (ec : w ≠ d → c=min w d) :
    2*w=k := by
  have e := ec (by omega)
  by_cases hz : w=0
  · have e' := ea (by omega); omega
  have e' := eb hz
  by_cases h : 2*w=d
  · omega
  have := ea h
  omega

theorem good {l u x : K} (hl : l ≠ 0) (hl1 : l ≠ 1) (hu : u ≠ 0) (h : Half l u x) :
    x ≠ 0 ∧ x ≠ 1 ∧ x ≠ l ∧ x^2 ≠ l := by
  unfold Half at h
  have hn : x ≠ 0 := by intro he; rw [he] at h; grind
  have h1 : x ≠ 1 := by intro he; rw [he] at h; grind
  have he : x ≠ l := by intro he; rw [he] at h; grind
  exact ⟨hn,h1,he,by grind⟩

variable (V : Val K)

omit [Lean.Grind.IsCharP K 0] in
theorem square_val {x : K} (nx : x ≠ 0) : V.v (x^2) = 2*V.v x := by
  have e : x^2=x*x := by grind
  rw [e,V.mul x x nx nx]
  omega

theorem step {l u x : K} (hl : l ≠ 0) (hl1 : l ≠ 1) (hu : u ≠ 0)
    (hk : 0 < V.v u) (hd : V.v u < V.v l) (h : Half l u x)
    (hw : 2*V.v x ≤ V.v l) : 2*V.v x=V.v u := by
  obtain ⟨nx,x1,xl,x2⟩ := good hl hl1 hu h
  have n2 : x^2 ≠ 0 := by grind
  have n1 : (1:K) ≠ 0 := by grind
  have ha := V.diff (x^2) l n2 hl x2
  have hb := V.diff x 1 nx n1 x1
  have ea := V.sharp (x^2) l n2 hl
  have eb := V.sharp x 1 nx n1
  have ec := V.sharp x l nx hl
  rw [square_val V nx] at ha ea
  rw [V.one] at hb eb
  apply slope _ _ _ (V.v (x^2-l)) (V.v (x-1)) (V.v (x-l)) hk hd hw _ ha hb ea eb ec
  unfold Half at h
  have e := congrArg V.v h
  rw [square_val V (by grind),V.mul _ _ (by grind) (by grind),V.mul _ _ (by grind) (by grind),
    V.mul _ _ (by grind) nx,V.mul _ _ (by grind) hu,V.four] at e
  omega

/-- It suffices to supply one geometric half at each step, together
    with stability under changing the inverse image. -/
theorem choose_half {l u : K} (hl : l ≠ 0) (hl1 : l ≠ 1) (hu : u ≠ 0)
    (hk : 0 < V.v u) (hd : V.v u < V.v l) (exists_half : ∃ x, Half l u x) :
    ∃ x, Half l u x ∧ x ≠ 0 ∧ 2*V.v x=V.v u := by
  obtain ⟨x,hx⟩ := exists_half
  have nx := (good hl hl1 hu hx).1
  by_cases h : 2*V.v x ≤ V.v l
  · exact ⟨x,hx,nx,step V hl hl1 hu hk hd hx h⟩
  let y := l/x
  have eq : x*y=l := by unfold y; grind
  have hy := reciprocal hl eq hx
  have ny := (good hl hl1 hu hy).1
  have hv := V.mul x y nx ny
  rw [eq] at hv
  exact ⟨y,hy,ny,step V hl hl1 hu hk hd hy (by omega)⟩

/-- D n recognises normalized abscissas on the n-th torsion level.
    The local valuation drops by one factor of two at every step. -/
theorem tower (l : K) (hl : l ≠ 0) (hl1 : l ≠ 1) (hd : 0 < V.v l)
    (D : Nat → K → Prop) (base : ∃ x, x^2=l ∧ D 2 x)
    (exists_half : ∀ n u, D (n+2) u → u ≠ 0 → ∃ x, Half l u x)
    (lift : ∀ n u x, D (n+2) u → u ≠ 0 → Half l u x → D (n+3) x) (n : Nat) :
    ∃ x, D (n+2) x ∧ x ≠ 0 ∧ 0 < V.v x ∧ V.v x < V.v l ∧
      (2:Int)^(n+1)*V.v x=V.v l := by
  induction n with
  | zero =>
    obtain ⟨x,hx,dx⟩ := base
    have nx : x ≠ 0 := by grind
    have e := square_val V nx
    rw [hx] at e
    exact ⟨x,dx,nx,by omega,by omega,by simpa using e.symm⟩
  | succ n h =>
    obtain ⟨u,du,nu,pu,lt,eq⟩ := h
    obtain ⟨x,hx,nx,vx⟩ := choose_half V hl hl1 nu pu lt (exists_half n u du nu)
    refine ⟨x,lift n u x du nu hx,nx,by omega,by omega,?_⟩
    rw [Int.pow_succ,Int.mul_assoc,vx,eq]

end MO49937.Halving

namespace MO49937.Halving
variable {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]

theorem denominator {e d z : Int} {n m k : Nat} (ne : e ≠ 0)
    (nu : e*(k:Int)=2*d) (scale : (2:Int)^(n+1)*z=d)
    (trace : e ∣ (m:Int)*z) : (2:Nat)^(n+2) ∣ m*k := by
  apply Int.ofNat_dvd.mp
  obtain ⟨t,ht⟩ := trace
  refine ⟨t,?_⟩
  change (m:Int)*k = (2:Int)^(n+2)*t
  apply Int.eq_of_mul_eq_mul_left ne
  rw [Int.pow_succ]
  calc
    e*((m:Int)*k) = (m:Int)*(e*k) := by grind
    _ = (m:Int)*(2*((2:Int)^(n+1)*z)) := by rw [nu,scale]
    _ = 2*(2:Int)^(n+1)*((m:Int)*z) := by grind
    _ = e*(2^(n+1)*2*t) := by rw [ht]; grind

variable (V : Val K)

/-- A multiplier m, prime denominator exponent k and an arbitrary
    ramification index e. One finite level suffices for a contradiction.
    The local trace hypothesis is required only at that level. -/
theorem obstruction (l : K) (hl : l ≠ 0) (hl1 : l ≠ 1) (hd : 0 < V.v l)
    (D : Nat → K → Prop) (base : ∃ x, x^2=l ∧ D 2 x)
    (exists_half : ∀ n u, D (n+2) u → u ≠ 0 → ∃ x, Half l u x)
    (lift : ∀ n u x, D (n+2) u → u ≠ 0 → Half l u x → D (n+3) x)
    {m k n : Nat} (hm : 0 < m) (hk : 0 < k) (height : (m*k).log2 < n+2)
    {e : Int} (ne : e ≠ 0) (nu : e*(k:Int)=2*V.v l)
    (trace : ∀ x, D (n+2) x → x ≠ 0 → e ∣ (m:Int)*V.v x) : False := by
  obtain ⟨x,dx,nx,_,_,sx⟩ := tower V l hl hl1 hd D base exists_half lift n
  have dv := denominator ne nu sx (trace x dx nx)
  have pos := Nat.mul_pos hm hk
  exact (Nat.not_le_of_gt height) ((Nat.le_log2 (Nat.ne_of_gt pos)).mpr (Nat.le_of_dvd pos dv))

theorem pole (l j : K) (hl : l ≠ 0) (hl1 : l ≠ 1) (nj : j ≠ 0)
    (d : 0 ≤ V.v l) (unit : V.v (1-l) = 0) (neg : V.v j < 0)
    (eq : j*(l^2*(1-l)^2)=256*(1-l+l^2)^3) :
    0 < V.v l ∧ -V.v j = 2*V.v l := by
  let a := 1-l
  let b := -(l^2)
  let c := a-b
  have na : a ≠ 0 := by unfold a; grind
  have nb : b ≠ 0 := by unfold b; grind
  have nc : c ≠ 0 := by unfold c a b; grind
  have neq : a ≠ b := by unfold c at nc; grind
  have va : V.v a=0 := unit
  have vb : V.v b = 2*V.v l := by
    have h : b^2=(l^2)^2 := by unfold b; grind
    have e := congrArg V.v h
    rw [square_val V nb,square_val V (by grind),square_val V hl] at e
    omega
  have vc : 0 ≤ V.v c := by
    have h := V.diff a b na nb neq
    rw [va,vb] at h
    unfold c
    omega
  have const : V.v 256 = 0 := by
    have e : (256:K)=(4^2)^2 := by grind
    rw [e,square_val V (by grind),square_val V (by grind),V.four]
    rfl
  have prime : j*(l^2*a^2)=256*(c^2*c) := by unfold c b a; grind
  have val := congrArg V.v prime
  rw [V.mul j _ nj (by grind),V.mul (l^2) _ (by grind) (by grind),square_val V hl,
    square_val V na,va,V.mul 256 _ (by grind) (by grind),const,
    V.mul (c^2) c (by grind) nc,square_val V nc] at val
  have pos : 0 < V.v l := by omega
  have z := V.sharp a b na nb (by omega)
  change V.v c = _ at z
  omega

end MO49937.Halving

/- Inertia averaging in place of a global approximation argument.
   qtyan0721, with OpenAI Codex (GPT-6). -/
namespace MO49937.Halving
open Lean.Grind
local instance instNatCastK {K : Type} [Lean.Grind.Semiring K] : NatCast K := Lean.Grind.Semiring.natCast
variable {K G : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]

def High (V : Val K) (b : Int) (x : K) : Prop := x = 0 ∨ b < V.v x

variable (V : Val K)

omit [Lean.Grind.IsCharP K 0] in
theorem val_neg {x : K} (nx : x ≠ 0) : V.v (-x)=V.v x := by
  have n : -x ≠ 0 := by grind
  have e : (-x)*(-x)=x*x := by grind
  have f := congrArg V.v e
  rw [V.mul _ _ n n,V.mul _ _ nx nx] at f
  omega

omit [Lean.Grind.IsCharP K 0] in
theorem high_add {b : Int} {x y : K} (hx : High V b x) (hy : High V b y) :
    High V b (x+y) := by
  by_cases nx : x=0
  · rwa [nx,Semiring.add_comm,Semiring.add_zero]
  by_cases ny : y=0
  · rwa [ny,Semiring.add_zero]
  by_cases ne : x= -y
  · exact .inl (by grind)
  have h := V.diff x (-y) nx (by grind) ne
  rw [val_neg V ny,show x- -y=x+y by grind] at h
  have := Or.resolve_left hx nx
  have := Or.resolve_left hy ny
  right
  omega

omit [Lean.Grind.IsCharP K 0] in
theorem equal_value {x y : K} (ny : y ≠ 0) (h : High V (V.v y) (x-y)) :
    x ≠ 0 ∧ V.v x=V.v y := by
  by_cases n : x-y=0
  · have e : x=y := by grind
    rw [e]
    exact ⟨ny,rfl⟩
  have lt := Or.resolve_left h n
  have nx : x ≠ 0 := by
    intro e
    rw [e,show (0:K)-y= -y by grind,val_neg V ny] at lt
    omega
  by_cases e : V.v x=V.v y
  · exact ⟨nx,e⟩
  have := V.sharp x y nx ny e
  omega

def total (f : G → K) : List G → K
  | [] => 0
  | a::l => f a + total f l

omit [Lean.Grind.IsCharP K 0] in
theorem total_perm (f : G → K) {l r : List G} (hp : List.Perm l r) :
    total f l = total f r := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => rw [total,total,ih]
  | swap a b l => rw [total,total,total,total]; grind
  | trans _ _ ih jh => exact ih.trans jh

omit [Lean.Grind.IsCharP K 0] in
theorem high_total (l : List G) (f : G → K) (y : K)
    (approx : ∀ g, g ∈ l → High V (V.v y) (f g-y)) :
    High V (V.v y) (total f l - (l.length:K)*y) := by
  induction l with
  | nil =>
    have cast_nil : ((0:Nat):K) = 0 := Lean.Grind.Semiring.natCast_zero (α:=K)
    rw [total,List.length_nil,cast_nil]
    exact .inl (by grind)
  | cons g l ih =>
    have h := high_add V (approx g (by simp)) (ih (fun a ha => approx a (by simp [ha])))
    have cast_succ : ((l.length + 1:Nat):K) = (l.length:K)+1 := Lean.Grind.Semiring.natCast_succ (α:=K) l.length
    rw [total,List.length_cons,cast_succ]
    rw [show f g + total f l - ((l.length:K)+1)*y =
      f g-y+(total f l-(l.length:K)*y) from by grind]
    exact h

/-- The averaging set may be the inertia subgroup. Only the Frobenius
    element must centralize it. The trace of a field element is not assumed. -/
structure LocalData (V : Val K) (G : Type) (e : Int) (m : Nat) where
  elements : List G
  mul : G → G → G
  perm : ∀ g, g ∈ elements → (elements.map (mul g)).Perm elements
  act : G → K → K
  zero : ∀ g, act g 0=0
  add : ∀ g x y, act g (x+y)=act g x + act g y
  prod : ∀ g x y, act g (x*y)=act g x * act g y
  power : ∀ g x, act g (x^(m+1))=(act g x)^(m+1)
  compose : ∀ g h x, act g (act h x)=act (mul g h) x
  preserves : ∀ g, g ∈ elements → ∀ x, x ≠ 0 → act g x ≠ 0 ∧ V.v (act g x)=V.v x
  tame : (elements.length:K) ≠ 0 ∧ V.v (elements.length:K) = 0
  inertia_field : ∀ a, a ≠ 0 → (∀ g, g ∈ elements → act g a=a) → e ∣ V.v a
  F : K → K
  Fprod : ∀ x y, F (x*y)=F x*F y
  Fval : ∀ x, x ≠ 0 → F x ≠ 0 ∧ V.v (F x)=V.v x
  residue : ∀ u, u ≠ 0 → V.v u=0 → High V 0 (u^(m+1)-F u)
  central : ∀ g, g ∈ elements → ∀ x, F (act g x)=act g (F x)

variable {V} {e : Int} {m : Nat} (A : LocalData V G e m)

omit [Lean.Grind.IsCharP K 0] in
theorem fixed_total (y : K) (g : G) (hg : g ∈ A.elements) :
    A.act g (total (fun h => A.act h y) A.elements)=total (fun h => A.act h y) A.elements := by
  have e (l : List G) : A.act g (total (fun h => A.act h y) l)=
      total (fun h => A.act h y) (l.map (A.mul g)) := by
    induction l with
    | nil => exact A.zero g
    | cons a l ih =>
      rw [total,A.add,A.compose,ih,List.map_cons,total]
  exact (e _).trans (total_perm _ (A.perm g hg))

omit [Lean.Grind.IsCharP K 0] in
theorem invariant_value (y : K) (ny : y ≠ 0)
    (approx : ∀ g, g ∈ A.elements → High V (V.v y) (A.act g y-y)) : e ∣ V.v y := by
  let t := total (fun h => A.act h y) A.elements
  let b := (A.elements.length:K)*y
  have nb : b ≠ 0 := by have := A.tame.1; unfold b; grind
  have vb : V.v b=V.v y := by unfold b; rw [V.mul _ _ A.tame.1 ny,A.tame.2]; omega
  have h : High V (V.v b) (t-b) := by
    rw [vb]
    exact high_total V A.elements (fun g => A.act g y) y approx
  obtain ⟨nt,et⟩ := equal_value V nb h
  rw [← vb,← et]
  exact A.inertia_field t nt (fixed_total A y)

omit [Lean.Grind.IsCharP K 0] in
theorem unit_ratio (g : G) (hg : g ∈ A.elements) {x : K} (nx : x ≠ 0) :
    ∃ u : K, u ≠ 0 ∧ V.v u=0 ∧ u*x=A.act g x := by
  obtain ⟨ng,vg⟩ := A.preserves g hg x nx
  let u := A.act g x / x
  have e : u*x=A.act g x := by unfold u; grind
  have nu : u ≠ 0 := by grind
  have z := V.mul u x nu nx
  rw [e,vg] at z
  exact ⟨u,nu,by omega,e⟩

omit [Lean.Grind.IsCharP K 0] in
theorem close_conjugates {x y : K} (nx : x ≠ 0) (ny : y ≠ 0) (hy : y * A.F x=x^(m+1))
    (g : G) (hg : g ∈ A.elements) : High V (V.v y) (A.act g y-y) := by
  obtain ⟨u,nu,vu,eq⟩ := unit_ratio A g hg nx
  have nf := (A.Fval x nx).1
  obtain ⟨nfu,vfu⟩ := A.Fval u nu
  have h : A.act g y * (A.F u * A.F x) = (u^(m+1)*y) * A.F x := by
    rw [← A.Fprod,eq,A.central g hg,← A.prod,hy,A.power,← eq,CommSemiring.mul_pow,
      Semiring.mul_assoc,hy]
  have z : (A.act g y-y)*A.F u=(u^(m+1)-A.F u)*y := by grind
  have r := A.residue u nu vu
  by_cases n : A.act g y-y=0
  · exact .inl n
  have nz : u^(m+1)-A.F u ≠ 0 := by grind
  have lt := Or.resolve_left r nz
  have w := congrArg V.v z
  rw [V.mul _ _ n nfu,V.mul _ _ nz ny,vfu,vu] at w
  exact .inr (by omega)

omit [Lean.Grind.IsCharP K 0] in
theorem val_power (x : K) (nx : x ≠ 0) (k : Nat) :
    x^k ≠ 0 ∧ V.v (x^k)=(k:Int)*V.v x := by
  induction k with
  | zero =>
    rw [Semiring.pow_zero,V.one]
    constructor
    · grind
    · simp
  | succ n ih =>
    rw [Semiring.pow_succ]
    refine ⟨by have := ih.1; grind,?_⟩
    rw [V.mul _ _ ih.1 nx,ih.2,Int.natCast_succ,Int.add_mul]
    simp

omit [Lean.Grind.IsCharP K 0] in
include A in
theorem trace_divides (x : K) (nx : x ≠ 0) : e ∣ (m:Int)*V.v x := by
  obtain ⟨nf,vf⟩ := A.Fval x nx
  obtain ⟨np,vp⟩ := val_power (V:=V) x nx (m+1)
  let y := x^(m+1)/A.F x
  have hy : y * A.F x=x^(m+1) := by unfold y; grind
  have ny : y ≠ 0 := by grind
  have h := invariant_value A y ny (close_conjugates A nx ny hy)
  have vy := V.mul _ _ ny nf
  rw [hy,vp,Int.natCast_succ,Int.add_mul,Int.one_mul,vf] at vy
  rw [show (m:Int)*V.v x=V.v y by omega]
  exact h

end MO49937.Halving

namespace MO49937.Halving
variable {K G : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]

/-- A finite obstruction tied to the denominator exponent of the normalized j-value.
    There is no trace hypothesis: the divisibility is proved by averaging over
    the given group in the local field data. The local data and geometric
    realization through the selected height are inputs. -/
theorem finite_obstruction {V : Val K} {e : Int} {m k n : Nat}
    (A : LocalData V G e m) (ne : e ≠ 0) (hm : 0 < m) (hk : 0 < k)
    (height : (m*k).log2 < n+2)
    (l j : K) (hl : l ≠ 0) (hl1 : l ≠ 1) (nj : j ≠ 0)
    (d : 0 ≤ V.v l) (unit : V.v (1-l) = 0) (neg : V.v j < 0)
    (den : -V.v j = e*(k:Int))
    (eq : j*(l^2*(1-l)^2)=256*(1-l+l^2)^3)
    (D : Nat → K → Prop) (base : ∃ x, x^2=l ∧ D 2 x)
    (half : ∀ r u, r < n → D (r+2) u → u ≠ 0 → ∃ x, Half l u x)
    (lift : ∀ r u x, r < n → D (r+2) u → u ≠ 0 → Half l u x → D (r+3) x) :
    False := by
  obtain ⟨hd,dv⟩ := pole V l j hl hl1 nj d unit neg eq
  have build (r : Nat) (hr : r ≤ n) :
      ∃ x, D (r+2) x ∧ x ≠ 0 ∧ 0 < V.v x ∧ V.v x < V.v l ∧
        (2:Int)^(r+1)*V.v x=V.v l := by
    induction r with
    | zero =>
      obtain ⟨x,hx,dx⟩ := base
      have nx : x ≠ 0 := by grind
      have z := square_val V nx
      rw [hx] at z
      exact ⟨x,dx,nx,by omega,by omega,by simpa using z.symm⟩
    | succ r h =>
      obtain ⟨u,du,nu,pu,lt,su⟩ := h (by omega)
      obtain ⟨x,hx,nx,vx⟩ := choose_half V hl hl1 nu pu lt (half r u hr du nu)
      refine ⟨x,lift r u x hr du nu hx,nx,by omega,by omega,?_⟩
      rw [Int.pow_succ,Int.mul_assoc,vx,su]
  obtain ⟨x,_,nx,_,_,sx⟩ := build n (Nat.le_refl _)
  have div := denominator ne (den.symm.trans dv) sx (trace_divides A x nx)
  have pos := Nat.mul_pos hm hk
  exact (Nat.not_le_of_gt height) ((Nat.le_log2 (Nat.ne_of_gt pos)).mpr (Nat.le_of_dvd pos div))

end MO49937.Halving

/- Geometric realization of the local denominator test on an actual
   Weierstrass curve. qtyan0721 with OpenAI Codex (GPT-6). -/
noncomputable section
open scoped Classical
namespace MO49937.Adapter
open WeierstrassCurve WeierstrassCurve.Affine MO49937.Halving

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {K : IntermediateField ℚ Ω}

def AtLevel (E : WeierstrassCurve ℚ) (r : ℕ) (x : Ω) : Prop :=
  ∃ P : Pt E, P ≠ 0 ∧ (2^r : ℕ) • P = 0 ∧ X P = x

def Covers (E : WeierstrassCurve ℚ) (K : IntermediateField ℚ Ω) (N : ℕ) : Prop :=
  ∀ x, AtLevel E N x → x ∈ K

omit [E.IsElliptic] in
theorem Covers.below {r N : ℕ} (h : Covers E K N) (hr : r ≤ N) {x : Ω}
    (hx : AtLevel E r x) : x ∈ K := by
  obtain ⟨P,np,hp,e⟩ := hx
  obtain ⟨d,hd⟩ := pow_dvd_pow (2:ℕ) hr
  exact h x ⟨P,np,by rw [hd,mul_comm,mul_smul,hp,nsmul_zero],e⟩

theorem root_level {a b c : Ω} (h : Roots (W E) a b c) : AtLevel E 1 a := by
  obtain ⟨P,hn,ht,hx,_⟩ := point_above_two (W E) h
  exact ⟨(2:ℤ) • P,hn,by simpa only [pow_one,two_nsmul,two_zsmul] using ht,hx⟩

theorem next_level {u x : Ω} {r : ℕ} (hu : AtLevel E r u)
    (h : doubleEq (W E) u x = 0) : AtLevel E (r+1) x := by
  obtain ⟨P,np,hp,px⟩ := hu
  obtain ⟨y,hy⟩ := above (W E) x
  obtain ⟨Q,qx,nq,q⟩ := marked_double (W E) hy h
  have nz : Q ≠ 0 := by intro e; apply nq; rw [e,smul_zero]
  refine ⟨Q,nz,?_,qx⟩
  rw [pow_succ,mul_smul,show (2:ℕ) • Q = (2:ℤ) • Q by simp only [two_nsmul,two_zsmul]]
  rcases separate nq np (q.trans px.symm) with e | e
  · rw [e,hp]
  · rw [e,← natCast_zsmul,zsmul_neg,natCast_zsmul,hp,neg_zero]

omit [E.IsElliptic] in
theorem shift_iff {a b c z x : Ω} (h : Roots (W E) a b c) (hc : c-a ≠ 0) :
    doubleEq (W E) z x = 0 ↔
      Half ((b-a)/(c-a)) ((z-a)/(c-a)) ((x-a)/(c-a)) := by
  refine ⟨fun eq => legendre_double (W E) h eq hc, ?_⟩
  intro e
  unfold Half at e
  field_simp at e
  have hd := difference_double (W E) a z x
  rw [factor_double (W E) h,h.1,h.2.1,h.2.2] at hd
  linear_combination e - hd

variable {a b c : K}

def LevelX (E : WeierstrassCurve ℚ) (a c : K) (r : ℕ) (x : K) : Prop :=
  ∃ z, AtLevel E r z ∧ (x : Ω) = (z - a) / ((c : Ω) - a)

omit [E.IsElliptic] in
theorem norm_level {N r : ℕ} (h : Covers E K N) (hr : r ≤ N) {z : Ω}
    (hz : AtLevel E r z) (a c : K) :
    ∃ x : K, LevelX E a c r x ∧ (x : Ω) = (z - a) / ((c : Ω) - a) := by
  let x : K := (⟨z,h.below hr hz⟩ - a) / (c-a)
  exact ⟨x,⟨z,hz,rfl⟩,rfl⟩

theorem ground_level {N : ℕ} (h : Covers E K N) (hr : 2 ≤ N)
    (rootsE : Roots (W E) a b c) :
    ∃ x : K, x^2=(b-a)/(c-a) ∧ LevelX E a c 2 x := by
  have ca : (c:Ω) - a ≠ 0 := sub_ne_zero.mpr (root_ne (rotate (rotate rootsE)))
  obtain ⟨z,hz⟩ := root_doubleEq (W E) a
  have level := next_level (root_level rootsE) hz
  obtain ⟨x,dx,ex⟩ := norm_level h hr level a c
  refine ⟨x,?_,dx⟩
  rw [factor_double (W E) rootsE] at hz
  have sq := sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
  apply Subtype.ext
  change (x:Ω)^2 = ((b:Ω)-a)/((c:Ω)-a)
  rw [ex]
  field_simp
  linear_combination sq

theorem exists_level_half {N r : ℕ} (h : Covers E K N) (hr : r+1 ≤ N)
    (rootsE : Roots (W E) a b c) {u : K} (hu : LevelX E a c r u) :
    ∃ x : K, Half ((b-a)/(c-a)) u x := by
  have ca : (c:Ω) - a ≠ 0 := sub_ne_zero.mpr (root_ne (rotate (rotate rootsE)))
  obtain ⟨z,hz,ez⟩ := hu
  obtain ⟨w,hw⟩ := root_doubleEq (W E) z
  obtain ⟨x,_,ex⟩ := norm_level h hr (next_level hz hw) a c
  refine ⟨x,?_⟩
  unfold Half
  apply Subtype.ext
  change Half (((b:Ω)-a)/((c:Ω)-a)) (u:Ω) (x:Ω)
  rw [ex,ez]
  exact (shift_iff rootsE ca).mp hw

theorem lift_level_half {r : ℕ} (rootsE : Roots (W E) a b c)
    {u x : K} (hu : LevelX E a c r u) (hx : Half ((b-a)/(c-a)) u x) :
    LevelX E a c (r+1) x := by
  have ca : (c:Ω) - a ≠ 0 := sub_ne_zero.mpr (root_ne (rotate (rotate rootsE)))
  obtain ⟨z,hz,ez⟩ := hu
  let w := (x:Ω)*((c:Ω)-a)+a
  have ex : (x:Ω) = (w-a)/((c:Ω)-a) := by
    rw [eq_div_iff ca]
    unfold w; ring
  refine ⟨w,next_level hz ((shift_iff rootsE ca).mpr ?_),ex⟩
  rw [← ez,← ex]
  unfold Half at hx
  exact congrArg (fun t : K => (t:Ω)) hx

theorem j_roots {a b c : Ω} (h : Roots (W E) a b c) :
    (E.j : Ω)*((b-a)^2*(c-b)^2*(c-a)^2) =
      256*((c-a)^2-(b-a)*(c-a)+(b-a)^2)^3 := by
  have base : (E.j:Ω)=(W E).j := by
    change algebraMap ℚ Ω E.j = (E.map (algebraMap ℚ Ω)).j
    rw [map_j]
  have inv : (E.j:Ω)*(W E).Δ=(W E).c₄^3 := by
    rw [base,j,mul_right_comm,← coe_Δ',Units.inv_mul,one_mul]
  have p : (W E).c₄ = 16*((c-a)^2-(b-a)*(c-a)+(b-a)^2) := by
    rw [c₄,h.1,h.2.1]
    ring
  have d : (W E).Δ = 16*((b-a)^2*(c-b)^2*(c-a)^2) := by
    have hb : (W E).b₈ = ((W E).b₂*(W E).b₆-(W E).b₄^2)/4 := by
      linear_combination (W E).b_relation/4
    rw [Δ,hb,h.1,h.2.1,h.2.2]
    ring
  rw [p,d] at inv
  linear_combination inv/16

theorem j_normalized (h : Roots (W E) a b c) :
    let l := (b-a)/(c-a)
    (E.j:K)*(l^2*(1-l)^2)=256*(1-l+l^2)^3 := by
  have ca : (c:Ω) - a ≠ 0 := sub_ne_zero.mpr (root_ne (rotate (rotate h)))
  dsimp only
  apply Subtype.ext
  let t := ((b:Ω)-a)/((c:Ω)-a)
  change (E.j : Ω)*(t^2*(1-t)^2)=256*(1-t+t^2)^3
  unfold t
  field_simp
  linear_combination j_roots h

theorem best_roots {N : ℕ} (h : Covers E K N) (hN : 1 ≤ N) (V : Val K) :
    ∃ a b c : K, Roots (W E) a b c ∧ V.v (c-a) ≤ V.v (b-a) ∧
        V.v (c-b) = V.v (c-a) := by
  obtain ⟨a₀,b₀,c₀,hr⟩ := roots (W E)
  let a : K := ⟨a₀,h.below hN (root_level hr)⟩
  let b : K := ⟨b₀,h.below hN (root_level (rotate hr))⟩
  let c : K := ⟨c₀,h.below hN (root_level (rotate (rotate hr)))⟩
  have hr' : Roots (W E) a b c := hr
  have ab : a ≠ b := fun e => root_ne hr' (congrArg (fun t : K => (t:Ω)) e)
  have bc : b ≠ c := fun e => root_ne (rotate hr') (congrArg (fun t : K => (t:Ω)) e)
  have ca : c ≠ a := fun e => root_ne (rotate (rotate hr')) (congrArg (fun t : K => (t:Ω)) e)
  have vba : V.v (b-a)=V.v (a-b) := by rw [← neg_sub a b,val_neg V (sub_ne_zero.mpr ab)]
  have vcb : V.v (c-b)=V.v (b-c) := by rw [← neg_sub b c,val_neg V (sub_ne_zero.mpr bc)]
  have vac : V.v (a-c)=V.v (c-a) := by rw [← neg_sub c a,val_neg V (sub_ne_zero.mpr ca)]
  have tri (x y z : K) (xz : x ≠ z) (yz : y ≠ z) (xy : x ≠ y) :
      min (V.v (x-z)) (V.v (y-z)) ≤ V.v (x-y) := by
    simpa only [sub_sub_sub_cancel_right] using
      V.diff (x-z) (y-z) (sub_ne_zero.mpr xz) (sub_ne_zero.mpr yz)
        (fun e => xy (by simpa using congrArg (fun t => t + z) e))
  have d1 := tri a b c ca.symm bc ab
  have d2 := tri b c a ab.symm ca bc
  have d3 := tri c a b bc.symm ab ca
  by_cases h1 : V.v (c-a) ≤ V.v (b-a) ∧ V.v (c-b) = V.v (c-a)
  · exact ⟨a,b,c,hr',h1⟩
  by_cases h2 : V.v (a-b) ≤ V.v (c-b) ∧ V.v (a-c) = V.v (a-b)
  · exact ⟨b,c,a,rotate hr',h2⟩
  exact ⟨c,a,b,rotate (rotate hr'),by omega,by omega⟩

theorem integral_ratio (V : Val K) (hr : Roots (W E) a b c)
    (d : V.v (c-a) ≤ V.v (b-a)) (u : V.v (c-b) = V.v (c-a)) :
    let l := (b-a)/(c-a)
    l ≠ 0 ∧ l ≠ 1 ∧ 0 ≤ V.v l ∧ V.v (1-l) = 0 := by
  have ab : a ≠ b := fun e => root_ne hr (congrArg (fun t : K => (t:Ω)) e)
  have bc : b ≠ c := fun e => root_ne (rotate hr) (congrArg (fun t : K => (t:Ω)) e)
  have ca : c ≠ a := fun e => root_ne (rotate (rotate hr)) (congrArg (fun t : K => (t:Ω)) e)
  have n := sub_ne_zero.mpr ca
  let l := (b-a)/(c-a)
  have e : l * (c-a) = b-a := div_mul_cancel₀ _ n
  have f : (1-l)*(c-a) = c-b := by rw [sub_mul,one_mul,e]; ring
  have l0 : l ≠ 0 := div_ne_zero (sub_ne_zero.mpr ab.symm) n
  have l1 : 1-l ≠ 0 := fun he => bc (sub_eq_zero.mp (by rw [← f,he,zero_mul])).symm
  have el := V.mul l (c-a) l0 n
  have fl := V.mul (1-l) (c-a) l1 n
  rw [e] at el
  rw [f] at fl
  exact ⟨l0,(sub_ne_zero.mp l1).symm,by change 0 ≤ V.v l; omega,
    by change V.v (1-l)=0; omega⟩

/-- A purely local hypothesis on the field of x-coordinates now suffices.
    No half-point existence, Legendre equation or pole-normalization
    assumptions remain. Covers is needed at just one finite level. -/
theorem local_divisibility {G : Type} {V : Val K} {e : ℤ} {m k n : ℕ}
    (h : Covers E K (n+2)) (A : LocalData V G e m) (ne : e ≠ 0)
    (nj : (E.j:K) ≠ 0) (neg : V.v (E.j:K) < 0)
    (den : -V.v (E.j:K) = e*(k:ℤ)) :
    2^(n+2) ∣ m*k := by
  obtain ⟨a,b,c,hr,d,u⟩ := best_roots h (by omega) V
  obtain ⟨hl,hl1,d',unit⟩ := integral_ratio V hr d u
  let l := (b-a)/(c-a)
  obtain ⟨hd,dv⟩ := pole V l (E.j:K) hl hl1 nj d' unit neg (j_normalized hr)
  have build (r : ℕ) (hrn : r ≤ n) :
      ∃ x : K, LevelX E a c (r+2) x ∧ x ≠ 0 ∧ 0 < V.v x ∧ V.v x < V.v l ∧
        (2:ℤ)^(r+1)*V.v x=V.v l := by
    induction r with
    | zero =>
      obtain ⟨x,hx,dx⟩ := ground_level h (by omega) hr
      change x^2=l at hx
      have nx : x ≠ 0 := by intro e; apply hl; change l = 0; rw [← hx,e]; ring
      have z := square_val V nx
      rw [hx] at z
      exact ⟨x,dx,nx,by omega,by omega,by simpa using z.symm⟩
    | succ r ih =>
      obtain ⟨u,du,nu,pu,lt,su⟩ := ih (by omega)
      obtain ⟨x,hx,nx,vx⟩ := choose_half V hl hl1 nu pu lt
        (exists_level_half (r:=r+2) h (by omega) hr du)
      refine ⟨x,lift_level_half hr du hx,nx,by omega,by omega,?_⟩
      rw [Int.pow_succ,Int.mul_assoc,vx,su]
  obtain ⟨x,_,nx,_,_,sx⟩ := build n (Nat.le_refl _)
  exact denominator ne (den.symm.trans dv) sx (trace_divides A x nx)

theorem local_bound {G : Type} {V : Val K} {e : ℤ} {m k n : ℕ}
    (h : Covers E K (n+2)) (A : LocalData V G e m) (ne : e ≠ 0)
    (hm : 0 < m) (hk : 0 < k)
    (nj : (E.j:K) ≠ 0) (neg : V.v (E.j:K) < 0)
    (den : -V.v (E.j:K) = e*(k:ℤ)) :
    n+2 ≤ (m*k).log2 := by
  have div := local_divisibility h A ne nj neg den
  have pos := Nat.mul_pos hm hk
  exact (Nat.le_log2 (Nat.ne_of_gt pos)).mpr (Nat.le_of_dvd pos div)

end MO49937.Adapter
end

/- Finite abscissa fields of the 2-power tower.
   qtyan0721 with OpenAI Codex (GPT-6). -/
noncomputable section
open scoped Classical
namespace MO49937.Adapter
open WeierstrassCurve WeierstrassCurve.Affine

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {i : Ω}

theorem finite_two (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    Set.Finite {P : Pt E | (2:ℤ) • P = 0} := by
  obtain ⟨a,b,c,r⟩ := roots (W E)
  obtain ⟨U,nu,hu,hx⟩ := root_level r
  obtain ⟨V,nv,hv,hy⟩ := root_level (rotate r)
  have nuv : U ≠ V := by
    intro e
    exact root_ne r (hx.symm.trans ((congrArg X e).trans hy))
  rw [pow_one,← natCast_zsmul] at hu hv
  have h : Set.Finite ({0,U,V,U+V} : Set (Pt E)) := by simp
  refine h.subset ?_
  intro P hp
  simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using
    two_span (U:=U) (V':=V) (T:=P) hu hv nu nv nuv hp

theorem finite_tower (E : WeierstrassCurve ℚ) [E.IsElliptic] (N : ℕ) :
    Set.Finite {P : Pt E | (2^N:ℕ) • P = 0} := by
  induction N with
  | zero => simp
  | succ n ih =>
    choose lift hl using halve (W E)
    have fin := (ih.prod (finite_two E)).image (fun p => lift p.1 + p.2)
    refine fin.subset ?_
    intro P hp
    change (2^(n+1):ℕ) • P=0 at hp
    rw [pow_succ,mul_smul,← natCast_zsmul P (2:ℕ)] at hp
    let Q := (2:ℤ) • P
    refine ⟨(Q,P-lift Q),⟨hp,?_⟩,?_⟩
    · change (2:ℤ) • (P-lift Q)=0
      rw [smul_sub,hl]
      exact sub_self _
    · change lift Q + (P-lift Q)=P
      abel

def coordField (E : WeierstrassCurve ℚ) (i : Ω) (N : ℕ) : IntermediateField ℚ Ω :=
  IntermediateField.adjoin ℚ (insert i {x | AtLevel E N x})

theorem field_finite (E : WeierstrassCurve ℚ) [E.IsElliptic] (i : Ω) (N : ℕ) :
    FiniteDimensional ℚ (coordField E i N) := by
  have s : Set.Finite {x | AtLevel E N x} := by
    refine ((finite_tower E N).image X).subset ?_
    rintro x ⟨P,_,hp,hx⟩
    exact ⟨P,hp,hx⟩
  let : IsAlgClosure ℚ Ω := by convert! AlgebraicClosure.instIsAlgClosure ℚ using 1
  let : Finite (insert i {x | AtLevel E N x} : Set Ω) := (s.insert i).to_subtype
  exact IntermediateField.finiteDimensional_adjoin (K:=ℚ)
    (S:=insert i {x | AtLevel E N x}) fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral

theorem field_covers (E : WeierstrassCurve ℚ) (i : Ω) (N : ℕ) :
    Covers E (coordField E i N) N := by
  intro x hx
  exact IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ hx)

theorem field_i (E : WeierstrassCurve ℚ) (i : Ω) (N : ℕ) : i ∈ coordField E i N :=
  IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)

omit [E.IsElliptic] in
theorem field_stable (hi : i^2= -1) (N : ℕ) (g : Γ)
    (x : Ω) (hx : x ∈ coordField E i N) : g x ∈ coordField E i N := by
  let K := coordField E i N
  unfold coordField at hx
  refine IntermediateField.adjoin_induction ℚ (p:=fun z _ => g z ∈ K) ?_ ?_ ?_ ?_ ?_ hx
  · intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | ⟨P,np,hp,rfl⟩
    · have sq : (g z)^2=z^2 := by rw [← map_pow,hi,map_neg,map_one]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e|e
      · rw [e]; exact field_i _ _ _
      · rw [e]; exact K.neg_mem (field_i _ _ _)
    · rw [mapX]
      apply field_covers
      refine ⟨act E g P,?_,?_,rfl⟩
      · intro e
        exact np (Point.map_injective (W':=E.toAffine) g.toAlgHom
          (e.trans (map_zero (act E g)).symm))
      · rw [← map_nsmul,hp,map_zero]
  · intro q
    rw [g.commutes]
    exact K.algebraMap_mem q
  · intro z y _ _ e f; rw [map_add]; exact K.add_mem e f
  · intro z _ e; rw [map_inv₀]; exact K.inv_mem e
  · intro z y _ _ e f; rw [map_mul]; exact K.mul_mem e f

theorem field_galois (E : WeierstrassCurve ℚ) (hi : i^2= -1) (N : ℕ) :
    IsGalois ℚ (coordField E i N) := by
  let : IsGalois ℚ Ω := by
    have : IsAlgClosure ℚ Ω := by convert! AlgebraicClosure.instIsAlgClosure ℚ using 1
    exact IsAlgClosure.isGalois _ _
  apply (InfiniteGalois.normal_iff_isGalois _).mp
  refine ⟨?_⟩
  intro g hg t
  rw [IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
  intro x hx
  change t (g (t⁻¹ x)) = x
  rw [hg _ (field_stable hi N t⁻¹ x hx)]
  exact t.apply_symm_apply x

def CommLevel (E : WeierstrassCurve ℚ) (i : Ω) (N : ℕ) : Prop :=
  ∀ g h : Γ, g i=i → h i=i → ∀ P : Pt E, (2^N:ℕ) • P=0 →
    act E (g*h) P = act E (h*g) P

omit [E.IsElliptic] in
theorem field_commute {N : ℕ} (co : CommLevel E i N) (g h : Γ) (gi : g i=i) (hi : h i=i)
    (x : Ω) (hx : x ∈ coordField E i N) : (g*h) x = (h*g) x := by
  unfold coordField at hx
  refine IntermediateField.adjoin_induction ℚ (p:=fun z _ => (g*h) z=(h*g) z)
    ?_ ?_ ?_ ?_ ?_ hx
  · intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | ⟨P,_,hp,rfl⟩
    · change g (h z) = h (g z)
      rw [hi,gi,hi]
    · rw [mapX,mapX,co g h gi hi P hp]
  · intro q; rw [AlgEquiv.commutes,AlgEquiv.commutes]
  · intro z y _ _ e f; rw [map_add,e,f,map_add]
  · intro z _ e; rw [map_inv₀,e,map_inv₀]
  · intro z y _ _ e f; rw [map_mul,e,f,map_mul]

theorem square_fixes_two (rat : ∃ q : ℚ, CubicZero E (algebraMap ℚ Ω q))
    (g : Γ) (P : Pt E) (hp : (2:ℕ) • P=0) : act E (g^2) P=P := by
  by_cases z : P=0
  · rw [z,map_zero]
  have hn : act E (g^2) P ≠ 0 := fun e => z
    (Point.map_injective (W':=E.toAffine) (g^2).toAlgHom
      (e.trans (map_zero (act E (g^2))).symm))
  rw [← natCast_zsmul] at hp
  apply two_sep hn z hp
  rw [← mapX,pow_two]
  change g (g (X P))=X P
  obtain ⟨q,hq⟩ := rat
  obtain ⟨u,v,w,r⟩ := roots (W E)
  obtain ⟨a,b,c,f,ga⟩ : ∃ a b c, Roots (W E) a b c ∧ g a=a := by
    have e := g.commutes q
    rcases which_root r _ hq with t|t|t
    · exact ⟨u,v,w,r,by rw [t] at e; exact e⟩
    · exact ⟨v,w,u,rotate r,by rw [t] at e; exact e⟩
    · exact ⟨w,u,v,rotate (rotate r),by rw [t] at e; exact e⟩
  have h := which_root f _ (two_root z hp)
  rcases second_pair f g ga with ⟨gb,gc⟩|⟨gb,gc⟩ <;>
    rcases h with h|h|h <;> simp only [h,ga,gb,gc]

theorem exponent_on_points (rat : ∃ q : ℚ, CubicZero E (algebraMap ℚ Ω q)) (g : Γ)
    (n : ℕ) (P : Pt E) (hp : (2^(n+1):ℕ) • P=0) : act E (g^(2^(n+1):ℕ)) P = P := by
  induction n generalizing P with
  | zero => exact square_fixes_two rat g P hp
  | succ n ih =>
    let s := g^(2^(n+1):ℕ)
    let T := act E s P - P
    have small : (2:ℕ) • T = 0 := by
      unfold T
      rw [← natCast_zsmul,zsmul_sub,← map_zsmul,natCast_zsmul]
      apply sub_eq_zero.mpr
      apply ih
      rw [← mul_smul,← pow_succ]
      exact hp
    have fixed : act E s T=T := ih T (by rw [pow_succ,mul_smul,small,nsmul_zero])
    rw [show (2^(n+1+1):ℕ)=2^(n+1)*2 by rw [pow_succ],pow_mul,pow_two,compose]
    change act E s (act E s P)=P
    have e : act E s P=T+P := (sub_add_cancel _ _).symm
    rw [e,map_add,fixed,e,← add_assoc,← two_nsmul,small,zero_add]

theorem exponent_on_field (rat : ∃ q : ℚ, CubicZero E (algebraMap ℚ Ω q))
    (hi : i^2= -1) (g : Γ) (n : ℕ) (x : Ω) (hx : x ∈ coordField E i (n+1)) :
    (g^(2^(n+1):ℕ)) x=x := by
  have gi : (g^2) i=i := by
    have sq : (g i)^2=i^2 := by rw [← map_pow,hi,map_neg,map_one]
    rw [pow_two]
    change g (g i)=i
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e|e
    · rw [e,e]
    · rw [e,map_neg,e,neg_neg]
  have gk (k : ℕ) : ((g^2)^k) i=i := by
    induction k with
    | zero => rw [pow_zero]; rfl
    | succ k ih =>
      rw [pow_succ]
      change ((g^2)^k) ((g^2) i) = i
      rw [gi,ih]
  unfold coordField at hx
  refine IntermediateField.adjoin_induction ℚ (p:=fun z _ => (g^(2^(n+1):ℕ)) z=z)
    ?_ ?_ ?_ ?_ ?_ hx
  · intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | ⟨P,_,hp,rfl⟩
    · rw [pow_succ',pow_mul]; exact gk _
    · rw [mapX,exponent_on_points rat g n P hp]
  · exact (g^(2^(n+1):ℕ)).commutes
  · intro z y _ _ e f; rw [map_add,e,f]
  · intro z _ e; rw [map_inv₀,e]
  · intro z y _ _ e f; rw [map_mul,e,f]

/-- Field-theoretic properties used at an odd prime. -/
def TwoExtension (K : IntermediateField ℚ Ω) (i : K) : Prop :=
  (∃ N : ℕ, ∀ g : K ≃ₐ[ℚ] K, g^(2^N:ℕ)=1) ∧
  ∀ g h : K ≃ₐ[ℚ] K, g i=i → h i=i → g*h=h*g

theorem extension_data (rat : ∃ q : ℚ, CubicZero E (algebraMap ℚ Ω q))
    (hi : i^2= -1) (n : ℕ) (co : CommLevel E i (n+1)) :
    TwoExtension (coordField E i (n+1)) ⟨i,field_i _ _ _⟩ := by
  let K := coordField E i (n+1)
  let u : K := ⟨i,field_i _ _ _⟩
  let : IsGalois ℚ Ω := by
    have : IsAlgClosure ℚ Ω := by convert! AlgebraicClosure.instIsAlgClosure ℚ using 1
    exact IsAlgClosure.isGalois _ _
  let : IsGalois ℚ K := field_galois E hi _
  let R : Γ →* (K ≃ₐ[ℚ] K) := AlgEquiv.restrictNormalHom K
  have onto : Function.Surjective R := AlgEquiv.restrictNormalHom_surjective Ω
  have actR (g : Γ) (x : K) : (R g x : Ω)=g (x:Ω) :=
    AlgEquiv.restrictNormal_commutes g K x
  change TwoExtension K u
  constructor
  · refine ⟨n+1,fun g => ?_⟩
    obtain ⟨s,rfl⟩ := onto g
    rw [← map_pow]
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    exact (actR _ x).trans (exponent_on_field rat hi s n x x.2)
  · intro g h gi hi'
    obtain ⟨s,rfl⟩ := onto g
    obtain ⟨t,rfl⟩ := onto h
    have si : s i=i := (actR s u).symm.trans (congrArg (fun z : K => (z:Ω)) gi)
    have ti : t i=i := (actR t u).symm.trans (congrArg (fun z : K => (z:Ω)) hi')
    rw [← map_mul,← map_mul]
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    exact (actR _ x).trans ((field_commute co s t si ti x x.2).trans (actR _ x).symm)

open MO49937.Halving OMA.R_mo_49937_R3_H2_R1_H1_R1

/-- A local field input with no elliptic curves. m and k are fixed
    before choosing the number field. The ramification index may vary. -/
def OddPlaceData : Prop :=
  ∀ z : ℚ, (¬ ∃ (a : ℕ) (b : ℤ), (2:ℚ)^a*z=(b:ℚ)) →
    ∃ m k : ℕ, 0 < m ∧ 0 < k ∧
      ∀ (K : IntermediateField ℚ Ω) [FiniteDimensional ℚ K] [IsGalois ℚ K]
        (u : K), u^2= -1 → TwoExtension K u →
      ∃ (V : Val K) (G : Type) (e : ℤ), Nonempty (LocalData V G e m) ∧
        e ≠ 0 ∧ (z:K) ≠ 0 ∧ V.v (z:K) < 0 ∧ -V.v (z:K)=e*(k:ℤ)

/-- The new H2 follows solely from the displayed local field input. -/
theorem denominator_from_places (place : OddPlaceData) : H2 := by
  intro E _ i hi rat co
  by_contra bad
  obtain ⟨m,k,hm,hk,data⟩ := place E.j bad
  let n := (m*k).log2
  let K := coordField E i (n+2)
  let : FiniteDimensional ℚ K := field_finite E i (n+2)
  let : IsGalois ℚ K := field_galois E hi (n+2)
  let u : K := ⟨i,field_i E i (n+2)⟩
  have hu : u^2= -1 := by apply Subtype.ext; exact hi
  have c : CommLevel E i (n+2) := fun g h a b => co g h a b (n+2)
  have extK : TwoExtension K u := extension_data (E:=E) rat hi (n+1) c
  obtain ⟨V,G,e,⟨A⟩,ne,nj,neg,den⟩ := data K u hu extK
  have bound := local_bound (field_covers E i (n+2)) A ne hm hk nj neg den
  change n+2 ≤ n at bound
  omega

end MO49937.Adapter
end

/- Frobenius over the rational base. The numerical residue exponent p and
   denominator exponent k are independent of the varying Galois extension.
   qtyan0721 with OpenAI Codex (GPT-6). -/
noncomputable section
open scoped Classical
namespace MO49937.Adapter
open MO49937.Halving
variable {K : IntermediateField ℚ Ω} {V : Val K} {u : K} {e : ℤ} {p : ℕ}

structure Place (V : Val K) (e : ℤ) (p : ℕ) where
  I : Subgroup (K ≃ₐ[ℚ] K)
  F : K ≃ₐ[ℚ] K
  preserves : ∀ g ∈ I, ∀ x : K, x ≠ 0 → V.v (g x)=V.v x
  inertia : ∀ g ∈ I, ∀ x : K, x ≠ 0 → V.v x=0 → High V 0 (g x-x)
  fixed : ∀ x : K, x ≠ 0 → (∀ g ∈ I, g x=x) → e ∣ V.v x
  Fval : ∀ x : K, x ≠ 0 → V.v (F x)=V.v x
  frobenius : ∀ x : K, x ≠ 0 → V.v x=0 → High V 0 (x^p-F x)

variable (B : Place V e p)

theorem vtwo (V : Val K) : V.v 2 = 0 := by
  have h := square_val V (x:=2) (by norm_num)
  rw [show (2:K)^2=4 by norm_num,V.four] at h
  omega

theorem root_unit (V : Val K) (hu : u^2= -1) : u ≠ 0 ∧ V.v u=0 := by
  have nu : u ≠ 0 := by intro eq; rw [eq] at hu; norm_num at hu
  have z := square_val V nu
  rw [hu,val_neg V one_ne_zero,V.one] at z
  exact ⟨nu,by omega⟩

theorem inertia_fixes (hu : u^2= -1) (g : K ≃ₐ[ℚ] K) (hg : g ∈ B.I) : g u=u := by
  have sq : (g u)^2=u^2 := by rw [← map_pow,hu,map_neg,map_one]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with r|r
  · exact r
  obtain ⟨nu,vu⟩ := root_unit V hu
  have h := B.inertia g hg u nu vu
  have nt : (2:K) ≠ 0 := by norm_num
  have n : (2:K)*u ≠ 0 := mul_ne_zero nt nu
  unfold High at h
  rw [r,show -u-u= -(2*u) by ring,val_neg V n,V.mul _ _ nt nu,vtwo,vu] at h
  exact (h.elim (neg_ne_zero.mpr n) (by omega)).elim

include B in
theorem F_squared (hu : u^2= -1) : (B.F^2) u=u := by
  have sq : (B.F u)^2=u^2 := by rw [← map_pow,hu,map_neg,map_one]
  rw [pow_two]
  change B.F (B.F u)=u
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with r|r
  · rw [r,r]
  · rw [r,map_neg,r,neg_neg]

theorem double_residue (x : K) (nx : x ≠ 0) (vx : V.v x=0) :
    High V 0 (x^(p^2) - (B.F^2) x) := by
  obtain ⟨np,vp⟩ := val_power (V:=V) x nx p
  rw [vx,mul_zero] at vp
  have h := B.frobenius (x^p) np vp
  have k : High V 0 (B.F (x^p-B.F x)) := by
    by_cases d : x^p-B.F x=0
    · exact .inl (by rw [d,map_zero])
    exact .inr ((B.Fval _ d).symm ▸ (B.frobenius x nx vx).resolve_left d)
  rw [map_sub] at k
  have a := high_add V h k
  rw [show (x^p)^p-B.F (x^p)+(B.F (x^p)-B.F (B.F x))=(x^p)^p-B.F (B.F x) by ring] at a
  rw [pow_two,pow_mul,pow_two]
  exact a

theorem list_translate {H : Type} [Group H] [Fintype H] (g : H) :
    ((Finset.univ : Finset H).toList.map (g*·)).Perm Finset.univ.toList := by
  have d := (Finset.univ : Finset H).nodup_toList
  apply (List.perm_ext_iff_of_nodup (d.map (Equiv.mulLeft g).injective) d).mpr
  intro x
  constructor
  · exact fun _ => Finset.mem_toList.mpr (Finset.mem_univ _)
  · exact fun _ => List.mem_map.mpr ⟨g⁻¹*x,Finset.mem_toList.mpr (Finset.mem_univ _),
      mul_inv_cancel_left g x⟩

theorem order_unit [FiniteDimensional ℚ K] (extK : TwoExtension K u)
    (I : Subgroup (K ≃ₐ[ℚ] K)) (V : Val K) :
    (Nat.card I : K) ≠ 0 ∧ V.v (Nat.card I : K) = 0 := by
  obtain ⟨N,exp⟩ := extK.1
  have pg : IsPGroup 2 (K ≃ₐ[ℚ] K) := fun g => ⟨N,exp g⟩
  obtain ⟨r,hr⟩ := IsPGroup.iff_card.mp (pg.to_subgroup I)
  rw [hr,Nat.cast_pow,Nat.cast_ofNat]
  have h := val_power (V:=V) (2:K) (by norm_num) r
  rw [vtwo,mul_zero] at h
  exact h

theorem data_over_Q [FiniteDimensional ℚ K] (hu : u^2= -1)
    (extK : TwoExtension K u) (hp : 1 < p) :
    Nonempty (LocalData V B.I e (p^2-1)) := by
  let : Fintype B.I := Fintype.ofFinite B.I
  have sq : 1 < p^2 := by rw [pow_two]; exact Nat.lt_of_lt_of_le hp (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨{
    elements := Finset.univ.toList
    mul := (· * ·)
    perm := fun g _ => list_translate g
    act := fun g x => g.val x
    zero := fun g => map_zero g.val
    add := fun g x y => map_add g.val x y
    prod := fun g x y => map_mul g.val x y
    power := fun g x => map_pow g.val x _
    compose := fun _ _ _ => rfl
    preserves := fun g _ x n => ⟨fun h => n (g.val.injective (h.trans (map_zero g.val).symm)),
      B.preserves _ g.property x n⟩
    tame := ?_
    inertia_field := ?_
    F := fun x => (B.F^2) x
    Fprod := fun x y => map_mul (B.F^2) x y
    Fval := ?_
    residue := ?_
    central := ?_
    }⟩
  · rw [Finset.length_toList,Finset.card_univ,← Nat.card_eq_fintype_card]
    exact order_unit extK _ V
  · intro x nx fixed
    exact B.fixed x nx (fun g hg => fixed ⟨g,hg⟩ (by simp))
  · intro x nx
    refine ⟨fun h => nx ((B.F^2).injective (h.trans (map_zero _).symm)),?_⟩
    rw [pow_two]
    change V.v (B.F (B.F x)) = V.v x
    rw [B.Fval _ (fun h => nx (B.F.injective (h.trans (map_zero _).symm))),B.Fval x nx]
  · intro x nx vx
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p^2)]
    exact double_residue B x nx vx
  · intro g _ x
    have eq := extK.2 (B.F^2) g.val (F_squared B hu) (inertia_fixes B hu _ g.property)
    exact congrArg (fun s : K ≃ₐ[ℚ] K => s x) eq

/-- The remaining input quantifies over arbitrary finite Galois extensions
    of the rational field, even ones not containing i. -/
def RationalPlaces : Prop :=
  ∀ z : ℚ, (¬ ∃ (a : ℕ) (b : ℤ), (2:ℚ)^a*z=(b:ℚ)) →
    ∃ p k : ℕ, 1 < p ∧ 0 < k ∧
      ∀ (L : IntermediateField ℚ Ω) [FiniteDimensional ℚ L] [IsGalois ℚ L],
      ∃ (W : Val L) (d : ℤ), Nonempty (Place W d p) ∧ d ≠ 0 ∧
        (z:L) ≠ 0 ∧ W.v (z:L) < 0 ∧ -W.v (z:L)=d*(k:ℤ)

theorem odd_places (places : RationalPlaces) : OddPlaceData := by
  intro z bad
  obtain ⟨p,k,hp,hk,build⟩ := places z bad
  have hs : 1 < p^2 := by
    rw [pow_two]; exact Nat.lt_of_lt_of_le hp (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨p^2-1,k,by omega,hk,?_⟩
  intro L _ _ i hi extL
  obtain ⟨W,d,⟨B⟩,nd,nz,n,eq⟩ := build L
  exact ⟨W,B.I,d,data_over_Q B hi extL hp,nd,nz,n,eq⟩

open OMA.R_mo_49937_R3_H2_R1_H1_R1

theorem denominator_from_Q (places : RationalPlaces) : H2 :=
  denominator_from_places (odd_places places)

end MO49937.Adapter
end

noncomputable section
open scoped Classical NumberField
open IsDedekindDomain NumberField
open MO49937.Halving
namespace MO49937.Primes

/- Integer valuations and a uniform odd place of the rational field.
   qtyan0721 with OpenAI Codex (GPT-6). -/
open WithZero
section Logarithm
variable {K : Type} [Field K] (u : Valuation K ℤᵐ⁰)

theorem log_unit {x : K} (nx : x ≠ 0) :
    -log (u x) = 0 ↔ u x = 1 := by
  rw [neg_eq_zero]
  constructor
  · intro h
    rw [← exp_log (u.ne_zero_iff.mpr nx), h, exp_zero]
  · intro h
    rw [h, log_one]

theorem log_high (x : K) (h : u x < 1) :
    x = 0 ∨ 0 < -log (u x) := by
  by_cases n : x = 0
  · exact Or.inl n
  apply Or.inr
  have a := (log_lt_log (u.ne_zero_iff.mpr n) one_ne_zero).mpr h
  rw [log_one] at a
  exact neg_pos.mpr a

def toVal (four : u 4 = 1) : Val K where
  v x := -log (u x)
  one := by rw [map_one, log_one, neg_zero]
  four := by rw [four, log_one, neg_zero]
  mul x y nx ny := by
    rw [map_mul, log_mul (u.ne_zero_iff.mpr nx) (u.ne_zero_iff.mpr ny), neg_add]
  diff x y nx ny neq := by
    have ns := u.ne_zero_iff.mpr (sub_ne_zero.mpr neq)
    rcases le_total (u x) (u y) with h|h
    · have a := (log_le_log ns (u.ne_zero_iff.mpr ny)).mpr (u.map_sub_le h le_rfl)
      exact le_trans (min_le_right _ _) (neg_le_neg a)
    · have a := (log_le_log ns (u.ne_zero_iff.mpr nx)).mpr (u.map_sub_le le_rfl h)
      exact le_trans (min_le_left _ _) (neg_le_neg a)
  sharp x y nx ny neq := by
    have ne : u x ≠ u y := fun h => neq (by rw [h])
    rcases ne.lt_or_gt with h|h
    · have a := (log_lt_log (u.ne_zero_iff.mpr nx) (u.ne_zero_iff.mpr ny)).mpr h
      rw [u.map_sub_eq_of_lt_right h, min_eq_right (neg_le_neg a.le)]
    · have a := (log_lt_log (u.ne_zero_iff.mpr ny) (u.ne_zero_iff.mpr nx)).mpr h
      rw [u.map_sub_eq_of_lt_left h, min_eq_left (neg_le_neg a.le)]

/-- A map preserving valuation units and fixing any one element of nonzero
    valuation preserves all values, even when that element is ramified. -/
theorem log_preserved [Algebra ℚ K] (g : K ≃ₐ[ℚ] K) (units : ∀ y : K, u y = 1 → u (g y) = 1)
    (z : K) (gz : g z = z) (hz : 1 < u z) (x : K) (nx : x ≠ 0) :
    log (u (g x)) = log (u x) := by
  have nz : u z ≠ 0 := (lt_trans zero_lt_one hz).ne'
  have e : 0 < log (u z) := by
    simpa using (log_lt_log one_ne_zero nz).mpr hz
  let a := log (u x)
  let b := log (u z)
  have hx := u.ne_zero_iff.mpr nx
  have p (y : K) (ny : u y ≠ 0) :
      log (u (y^b / z^a)) = b * log (u y) - a * b := by
    rw [map_div₀, map_zpow₀, map_zpow₀, log_div (zpow_ne_zero _ ny) (zpow_ne_zero _ nz),
      log_zpow, log_zpow, zsmul_eq_mul, zsmul_eq_mul, Int.cast_id, Int.cast_id]
  have hu : u (x^b / z^a) = 1 := by
    apply (log_unit u (div_ne_zero (zpow_ne_zero _ nx)
      (zpow_ne_zero _ (u.ne_zero_iff.mp nz)))).mp
    rw [p x hx, show a = log (u x) from rfl, mul_comm, sub_self, neg_zero]
  have gu := units _ hu
  rw [map_div₀, map_zpow₀, map_zpow₀, gz] at gu
  have h := p (g x) (u.ne_zero_iff.mpr ((map_ne_zero_iff g g.injective).mpr nx))
  rw [gu, log_one, eq_comm, sub_eq_zero, mul_comm a] at h
  exact mul_left_cancel₀ e.ne' h
end Logarithm

/-- A denominator which is not a power of two has an odd prime factor. -/
theorem prime_factor (n : ℕ) (hn : 0 < n) (bad : ¬ ∃ a : ℕ, n = 2^a) :
    ∃ p : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ p ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 from fun e => bad ⟨0, by simp [e]⟩)
    by_cases two : p = 2
    · subst p
      obtain ⟨m,rfl⟩ := hpn
      have bm : ¬ ∃ a : ℕ, m = 2^a := by
        rintro ⟨a,rfl⟩
        exact bad ⟨a+1, by rw [pow_succ', mul_comm]⟩
      obtain ⟨q,hq,neq,hd⟩ := ih m (by omega) (by omega) bm
      exact ⟨q,hq,neq,dvd_mul_of_dvd_right hd 2⟩
    exact ⟨p,hp,two,hpn⟩

theorem choose_base (z : ℚ) (bad : ¬ ∃ (a : ℕ) (b : ℤ), (2:ℚ)^a*z=(b:ℚ)) :
    ∃ (p : ℕ) (v : HeightOneSpectrum ℤ), 1 < p ∧ Nat.card (ℤ ⧸ v.asIdeal) = p ∧
      v.valuation ℚ 4 = 1 ∧ 1 < v.valuation ℚ z := by
  have hn : ¬ ∃ a : ℕ, z.den = 2^a := by
    rintro ⟨a,ha⟩
    apply bad
    refine ⟨a,z.num,?_⟩
    simpa [ha, mul_comm] using Rat.mul_den_eq_num z
  obtain ⟨p,hp,neq,d⟩ := prime_factor z.den z.den_pos hn
  have pr := Nat.prime_iff_prime_int.mp hp
  let v : HeightOneSpectrum ℤ :=
    ⟨Ideal.span {(p:ℤ)}, (Ideal.span_singleton_prime pr.ne_zero).mpr pr,
      by simpa using pr.ne_zero⟩
  have m (n : ℤ) : n ∈ v.asIdeal ↔ (p:ℤ) ∣ n := Ideal.mem_span_singleton
  have dv := Int.natCast_dvd_natCast.mpr d
  have dn : ¬ (p:ℤ) ∣ z.num := fun e =>
    pr.not_isUnit (z.isCoprime_num_den.isUnit_of_dvd' e dv)
  have nfour : ¬ (p:ℤ) ∣ 4 := by
    norm_cast
    intro h
    have h2 := hp.dvd_of_dvd_pow (show p ∣ 2^2 from h)
    exact neq ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
  have r (n : ℤ) (h : ¬ (p:ℤ) ∣ n) : v.valuation ℚ (n:ℚ) = 1 := by
    simpa using (v.valuation_eq_one_iff_notMem (K:=ℚ) (r:=n)).mpr ((m n).not.mpr h)
  refine ⟨p,v,hp.one_lt,?_,by simpa using r 4 nfour,?_⟩
  · rw [Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv]
    have : NeZero p := ⟨hp.ne_zero⟩
    rw [Nat.card_eq_fintype_card, ZMod.card]
  · have hd : v.valuation ℚ (z.den:ℚ) < 1 := by
      simpa using (v.valuation_lt_one_iff_mem (K:=ℚ) (z.den:ℤ)).mpr ((m _).mpr dv)
    have eq := congrArg (v.valuation ℚ) (Rat.mul_den_eq_num z)
    rw [map_mul,r _ dn] at eq
    by_contra! h
    exact (ne_of_lt ((mul_le_of_le_one_left' h).trans_lt hd)) eq

theorem over_prime (L : Type) [Field L] [NumberField L] (v : HeightOneSpectrum ℤ) :
    ∃ w : HeightOneSpectrum (𝓞 L), w.asIdeal.LiesOver v.asIdeal := by
  obtain ⟨P,hP,h⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S:=𝓞 L) v.asIdeal
  exact ⟨⟨P,hP.isPrime,Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩,h⟩

end MO49937.Primes

end

/- Passing to the inertia fixed field and extending residue congruences.
   qtyan0721 with OpenAI Codex (GPT-6). -/
noncomputable section
open scoped Classical NumberField
open IsDedekindDomain NumberField WithZero
namespace MO49937.Primes

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    (w : HeightOneSpectrum (𝓞 L))

/-- The absolute ramification index expressed in the form used by valuations. -/
theorem ramification_abs (v : HeightOneSpectrum ℤ) [w.asIdeal.LiesOver v.asIdeal] :
    v.asIdeal.ramificationIdx' w.asIdeal = Nat.card (w.asIdeal.inertia Gal(L/ℚ)) := by
  rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ v.ne_bot,
    Ideal.card_inertia_eq_ramificationIdxIn v.asIdeal,
    Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal w.asIdeal Gal(L/ℚ)]

/-- Over the inertia fixed field the inertia group is the entire group.
    In particular every fixed element has order divisible by the absolute
    ramification index. No hypothesis of tame ramification is required. -/
theorem ramification_fixed (x : L) (fix : ∀ g ∈ w.asIdeal.inertia Gal(L/ℚ), g x = x) :
    (Nat.card (w.asIdeal.inertia Gal(L/ℚ)) : ℤ) ∣ -log (w.valuation L x) := by
  let I := w.asIdeal.inertia Gal(L/ℚ)
  let E : IntermediateField ℚ L := FixedPoints.intermediateField I
  have : IsGaloisGroup I E L := IsGaloisGroup.subgroup Gal(L/ℚ) ℚ L I
  have : IsGaloisGroup I (𝓞 E) (𝓞 L) := IsGaloisGroup.of_isFractionRing I (𝓞 E) (𝓞 L) E L
  let v := w.under (𝓞 E)
  have : w.asIdeal.LiesOver v.asIdeal := (Ideal.liesOver_iff _ _).mpr rfl
  have all : w.asIdeal.inertia I = ⊤ := by
    apply top_unique
    intro g _
    exact fun a => g.property a
  have eq : v.asIdeal.ramificationIdx' w.asIdeal = Nat.card I := by
    have h := Ideal.card_inertia_eq_ramificationIdxIn (G:=I) v.asIdeal w.asIdeal
    rw [all,Subgroup.card_top,Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal w.asIdeal I] at h
    rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ v.ne_bot]
    exact h.symm
  have hx : x ∈ E := by
    show ∀ g : I, g • x = x
    exact fun g => fix g g.property
  let y : E := ⟨x,hx⟩
  change (Nat.card I : ℤ) ∣ -log (w.valuation L (algebraMap E L y))
  rw [← HeightOneSpectrum.valuation_liesOver L v w, eq, log_pow, nsmul_eq_mul, dvd_neg]
  exact dvd_mul_right _ _

omit [IsGalois ℚ L] in
/-- A power action on the residue ring of global integers extends to the units
    of the local valuation ring. The two denominators stay outside the prime. -/
theorem residue_on_units (g : Gal(L/ℚ)) (n : ℕ)
    (red : ∀ a : 𝓞 L, g • a - a^n ∈ w.asIdeal)
    (x : L) (hx : w.valuation L x = 1) :
    w.valuation L (g x) = 1 ∧ w.valuation L (g x - x^n) < 1 := by
  let f := algebraMap (𝓞 L) L
  let q := Ideal.Quotient.mk w.asIdeal
  have cong (a : 𝓞 L) : q (g • a) = q (a^n) := Ideal.Quotient.eq.mpr (red a)
  have stable (a : 𝓞 L) (ha : a ∉ w.asIdeal) : g • a ∉ w.asIdeal := by
    have non : q a ≠ 0 := fun h => ha (Ideal.Quotient.eq_zero_iff_mem.mp h)
    intro e
    have d : q (g • a) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr e
    rw [cong, map_pow] at d
    exact pow_ne_zero n non d
  obtain ⟨a, ⟨b,hb⟩,hab⟩ := w.exists_primeCompl_mul_eq_of_integer x hx.le
  change x * f b = f a at hab
  have ub : w.valuation L (f b) = 1 := w.valuation_eq_one_iff_notMem.mpr hb
  have ua : w.valuation L (f a) = 1 := by rw [← hab, map_mul, hx, ub, one_mul]
  have nma := (w.valuation_eq_one_iff_notMem (K:=L)).mp ua
  have gb : w.valuation L (g (f b)) = 1 :=
    (w.valuation_eq_one_iff_notMem (K:=L)).mpr (stable b hb)
  have ga : w.valuation L (g (f a)) = 1 :=
    (w.valuation_eq_one_iff_notMem (K:=L)).mpr (stable a nma)
  have gab : g x * g (f b) = g (f a) := by rw [← map_mul,hab]
  constructor
  · rwa [← gab, map_mul,gb,mul_one] at ga
  have small : (g • a) * b^n - a^n * (g • b) ∈ w.asIdeal := by
    apply Ideal.Quotient.eq.mp
    change q _ = q _
    rw [map_mul, map_mul, cong, cong]
  have s : w.valuation L (f ((g • a) * b^n - a^n * (g • b))) < 1 :=
    (w.valuation_lt_one_iff_mem _).mpr small
  rw [map_sub, map_mul, map_mul, map_pow, map_pow] at s
  change w.valuation L (g (f a) * f b ^ n - f a ^ n * g (f b)) < 1 at s
  have d : g (f a) * f b ^ n - f a ^ n * g (f b) =
      (g x - x^n) * g (f b) * f b^n := by rw [← gab, ← hab, mul_pow]; ring
  rwa [d, map_mul, map_mul, gb, map_pow, ub, one_pow, mul_one, mul_one] at s

theorem frobenius_mod (v : HeightOneSpectrum ℤ) [w.asIdeal.LiesOver v.asIdeal]
    {p : ℕ} (card : Nat.card (ℤ ⧸ v.asIdeal) = p) :
    ∃ g : Gal(L/ℚ), ∀ a : 𝓞 L, g • a - a^p ∈ w.asIdeal := by
  refine ⟨arithFrobAt ℤ Gal(L/ℚ) w.asIdeal, ?_⟩
  rw [← card, (Ideal.liesOver_iff _ _).mp (inferInstance : w.asIdeal.LiesOver v.asIdeal)]
  exact IsArithFrobAt.arithFrobAt ℤ Gal(L/ℚ) w.asIdeal

end MO49937.Primes

end

/- Unconditional odd places, and their application to the actual elliptic curve.
   qtyan0721 with OpenAI Codex (GPT-6). -/
noncomputable section
open scoped Classical NumberField
open IsDedekindDomain WithZero MO49937.Primes MO49937.Halving
namespace MO49937.Adapter

theorem places_over_rat : RationalPlaces := by
  intro z bad
  obtain ⟨p,v,hp,card,four,big⟩ := choose_base z bad
  have kv : 0 < log (v.valuation ℚ z) := by
    simpa using (log_lt_log one_ne_zero (zero_lt_one.trans big).ne').mpr big
  refine ⟨p,(log (v.valuation ℚ z)).toNat,hp,by omega,?_⟩
  intro L _ _
  let : NumberField L := NumberField.of_module_finite ℚ L
  obtain ⟨w,hw⟩ := over_prime L v
  let u := w.valuation L
  let I := w.asIdeal.inertia Gal(L/ℚ)
  let d := Nat.card I
  have hd : 0 < d := Nat.card_pos
  have res (q : ℚ) : v.valuation ℚ q ^ d = u (q:L) := by
    have h := HeightOneSpectrum.valuation_liesOver L v w q
    rw [ramification_abs w v] at h
    simpa [u,I,d] using h
  have unit4 : u 4 = 1 := by simpa [four] using (res 4).symm
  have large : 1 < u (z:L) := by
    rw [← res]
    exact one_lt_pow₀ big hd.ne'
  have nz := u.ne_zero_iff.mp (zero_lt_one.trans large).ne'
  have lv : log (u (z:L)) = (d:ℤ) * log (v.valuation ℚ z) := by
    rw [← res, log_pow,nsmul_eq_mul]
  refine ⟨toVal u unit4,(d:ℤ),?_,by omega,nz,?_,?_⟩
  · obtain ⟨F,hF⟩ := frobenius_mod w v card
    have act (g : Gal(L/ℚ)) (hg : g ∈ I) (x : L) (hx : u x = 1) :
        u (g x) = 1 ∧ u (g x - x) < 1 := by
      have h : ∀ a : 𝓞 L, g • a - a^1 ∈ w.asIdeal := fun a => by
        rw [pow_one]
        exact hg a
      simpa only [pow_one] using residue_on_units w g 1 h x hx
    have fp (x : L) (hx : u x = 1) : u (F x) = 1 ∧ u (F x - x^p) < 1 :=
      residue_on_units w F p hF x hx
    have keep (g : Gal(L/ℚ)) (h : ∀ x : L, u x = 1 → u (g x) = 1)
        (x : L) (nx : x ≠ 0) : -log (u (g x)) = -log (u x) :=
      congrArg Neg.neg (log_preserved u g h (z:L) (map_ratCast g z) large x nx)
    refine ⟨{
      I := I
      F := F
      preserves := fun g hg => keep g (fun x h => (act g hg x h).1)
      inertia := fun g hg x nx h =>
        log_high u _ (act g hg x ((log_unit u nx).mp h)).2
      fixed := fun x _ hx => ramification_fixed w x hx
      Fval := keep F (fun x h => (fp x h).1)
      frobenius := ?_
    }⟩
    intro x nx h
    apply log_high u
    rw [u.map_sub_swap]
    exact (fp x ((log_unit u nx).mp h)).2
  · change -log (u (z:L)) < 0
    rw [lv]
    exact neg_neg_of_pos (mul_pos (by omega) kv)
  · change - -log (u (z:L)) = _
    rw [neg_neg,lv,Int.toNat_of_nonneg kv.le]

open OMA.R_mo_49937_R3_H2_R1_H1_R1

theorem child_denominator : H2 := denominator_from_Q places_over_rat

end MO49937.Adapter
end

theorem OMA.solution : OMA.R_mo_49937_R3_H2_R1_H1_R1.H2 := MO49937.Adapter.child_denominator
