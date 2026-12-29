import OMAStatements.S_mo_491655
import Mathlib

/-!
# Sun 猜想在 x = 2 时的两个同余式
来源 https://mathoverflow.net/questions/491655
改编自 https://github.com/lefttosolve2/open-math-agents 的
proofs/mo-491655.R1.H1.lean 与 proofs/mo-491655.R1.H2.lean
版本 b300591a7730a5efa1592d1e4922079c455a9232，原归约与证明署名 @masmt555、@antanairesis。
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
SPDX-License-Identifier: Apache-2.0

本文件合并两份证明并共用 Franel 恒等式与三项式系数引理。
通过 Vandermonde 恒等式把原始双重和直接写为对角系数的平方和，
省去归约中对三变量 Laurent 多项式做常数项提取的过程。
-/

noncomputable section
namespace Pilot
open LaurentPolynomial AddMonoidAlgebra Finset
abbrev L := LaurentPolynomial
variable {R S : Type} [CommRing R] [CommRing S]

def atX (n : ℤ) : L R →+ R where
  toFun f := f.coeff n
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma constX (n : ℤ) (a : R) : atX n (C a) = if n = 0 then a else 0 :=
  C_apply _ _

@[simp] lemma shiftX (n j : ℤ) (f : L R) : atX n (T j * f) = atX (n-j) f := by
  change (T j * f).coeff n = _
  rw [T, coeff_single_mul_apply, one_mul, show -j+n=n-j by omega]
  rfl

@[simp] lemma scalarX (n : ℤ) (a : R) (f : L R) : atX n (C a * f) = a * atX n f := by
  change (C a * f).coeff n = _
  rw [← single_eq_C, coeff_single_mul_apply, neg_zero, zero_add]
  rfl

@[simp] lemma oneX (n : ℤ) : atX n (1 : L R) = if n = 0 then 1 else 0 := by
  simpa only [map_one] using constX n (1 : R)

@[simp] lemma natX (n : ℤ) (a : ℕ) (f : L R) : atX n ((a : L R) * f) = (a : R) * atX n f := by
  simpa only [map_natCast] using scalarX n (a : R) f

abbrev red (g : R →+* S) : L R →+* L S := mapRingHom ℤ g
@[simp] lemma redX (g : R →+* S) (n : ℤ) (f : L R) :
    atX n (red g f) = g (atX n f) := coeff_mapRingHom g f n
@[simp] lemma redC (g : R →+* S) (x : R) : red g (C x) = C (g x) :=
  mapRingHom_single g 0 x
@[simp] lemma redT (g : R →+* S) (n : ℤ) : red g (T n) = T n := by
  unfold red T
  rw [mapRingHom_single, map_one]

lemma extX {f g : L R} (h : ∀ n, atX n f = atX n g) : f = g :=
  LaurentPolynomial.ext h

def selectX (p : ℕ) (hp : 0 < p) (f : L R) : L R :=
  ofCoeff (Finsupp.onFinset (f.coeff.support.image (fun i ↦ i / p))
    (fun j ↦ atX (p*j) f) (by
      intro j hj
      exact mem_image.mpr ⟨p*j, Finsupp.mem_support_iff.mpr hj,
        Int.mul_ediv_cancel_left _ (by omega)⟩))

@[simp] lemma select_at (p : ℕ) (hp : 0 < p) (f : L R) (j : ℤ) :
    atX j (selectX p hp f) = atX (p*j) f := by
  rfl

lemma squareKernel (g : R →+* S) (nil : ∀ a b, g a = 0 → g b = 0 → a*b = 0)
    {f h : L R} (hf : red g f = 0) (hh : red g h = 0) : f*h = 0 := by
  apply LaurentPolynomial.ext
  intro i
  rw [coeff_mul]
  simp only [Finsupp.sum, coeff_zero, Finsupp.zero_apply]
  refine sum_eq_zero fun a _ ↦ sum_eq_zero fun b _ ↦ ?_
  have z : f.coeff a * h.coeff b = 0 := nil _ _ (by
    rw [← coeff_mapRingHom, show mapRingHom ℤ g f = 0 from hf]; rfl) (by
    rw [← coeff_mapRingHom, show mapRingHom ℤ g h = 0 from hh]; rfl)
  simp [z]

def theta (f : L R) : L R :=
  ofCoeff (Finsupp.onFinset f.coeff.support (fun i ↦ i * atX i f : ℤ → R)
    (fun _ hi ↦ Finsupp.mem_support_iff.mpr fun h ↦ hi (mul_eq_zero_of_right _ h)))

@[simp] lemma theta_at (f : L R) (i : ℤ) : atX i (theta f) = i * atX i f := by
  rfl

@[simp] lemma theta_add (f h : L R) : theta (f+h) = theta f + theta h := by
  apply extX; intro i; simp [mul_add]

@[simp] lemma theta_sub (f h : L R) : theta (f-h) = theta f - theta h := by
  apply extX; intro i; simp [mul_sub]

@[simp] lemma theta_C (a : R) (h : L R) : theta (C a*h) = C a*theta h := by
  apply extX; intro i; simp; ring

@[simp] lemma theta_nat (a : ℕ) (h : L R) : theta ((a : L R)*h) = (a : L R)*theta h := by
  simpa only [map_natCast] using theta_C (a : R) h

@[simp] lemma theta_one : theta (1 : L R) = 0 := by
  apply extX; intro i; simp; rintro rfl; simp

lemma theta_T (j : ℤ) (h : L R) :
    theta (T j*h) = T j*((j : L R)*h+theta h) := by
  apply extX; intro i
  have e : (j : L R) = C (j : R) := (map_intCast _ _).symm
  rw [e, theta_at, shiftX, shiftX, map_add, scalarX, theta_at, Int.cast_sub]; ring

lemma leibniz (f h : L R) : theta (f*h) = theta f*h+f*theta h := by
  induction f using LaurentPolynomial.induction_on' with
  | add _ _ a b => rw [add_mul, theta_add, a, b, theta_add]; ring
  | C_mul_T j a =>
    have t : theta (T j : L R) = T j*(j : L R) := by simpa using theta_T j (1 : L R)
    rw [mul_assoc, theta_C, theta_T, theta_C, t]; ring

end Pilot
end

noncomputable section
namespace Pilot
open LaurentPolynomial
variable {O R : Type} [CommRing O] [CommRing R] {p : ℕ}

/-- Coefficient form of the marked integral pair. The two reduction witnesses
are arbitrary Laurent polynomials. The support restrictions are on the pair. -/
structure Marked (p : ℕ) (O : Type) [CommRing O] where
  P : L O
  Q : L O
  I : L O
  G : L O
  top : P = T p * (1 + (p : L O)*I)
  bot : Q = 1 + (p : L O)*G
  mark : ∀ i : ℤ, i ≤ 0 → atX i P = 0
  degP : ∀ i : ℤ, p < i → atX i P = 0
  degQ : ∀ i : ℤ, i < 0 ∨ p ≤ i → atX i Q = 0

lemma narrow [IsDomain O] [CharZero O] (a : Marked p O) (hp : 0 < p)
    (i : ℤ) (hi : i ≤ -(p : ℤ) ∨ p ≤ i) : atX i (a.I-a.G) = 0 := by
  have hn : i ≠ 0 := by omega
  have u : atX (i+p) a.P = 0 := by
    rcases hi with h|h
    · apply a.mark; omega
    · apply a.degP; omega
  have v := a.degQ i (by omega)
  rw [a.top, shiftX, add_sub_cancel_right] at u
  rw [a.bot] at v
  have nz : (p : O) ≠ 0 := by exact_mod_cast hp.ne'
  simp [hn, nz] at u v
  simp [u,v]

def corr (p : ℕ) (I G : L R) := (I-G)*(1-(p : L R)*G)
def logY (p : ℕ) (A : L R) := 1+theta A*(1-(p : L R)*A)
def forward (p : ℕ) (A : L R) := T p*(1+(p : L R)*A)
def backward (p : ℕ) (A : L R) := T (-(p : ℤ))*(1-(p : L R)*A)

lemma nilL (z : (p : R)^2 = 0) : (p : L R)^2 = 0 := by
  simpa using congrArg (C : R →+* L R) z

lemma supportA [IsDomain O] [CharZero O] (a : Marked p O) (hp : 0 < p)
    (g : O →+* R) (z : (p : R)^2 = 0) (j : ℤ) (hj : j ≠ 0) :
    (p : R)*atX (p*j) (corr p (red g a.I) (red g a.G)) = 0 := by
  have w : (p : ℤ)*j ≤ -(p : ℤ) ∨ p ≤ (p : ℤ)*j := by
    rcases lt_or_gt_of_ne hj with h|h
    · left; nlinarith [mul_nonneg (Int.natCast_nonneg p) (show 0 ≤ -j-1 by omega)]
    · right; nlinarith [mul_nonneg (Int.natCast_nonneg p) (show 0 ≤ j-1 by omega)]
  rw [← natX, corr, show ∀ x y : L R, (p : L R)*(x*(1-(p : L R)*y)) = (p : L R)*x by
    intro x y; linear_combination -x*y * nilL z, ← map_sub, natX, redX, narrow a hp _ w,
    map_zero, mul_zero]

def Sparse (p : ℕ) (A : L R) := ∀ j : ℤ, j ≠ 0 → (p : R)*atX (p*j) A = 0

lemma selectedTheta {A : L R} (s : Sparse p A) (j : ℤ) :
    atX (p*j) (theta A) = 0 := by
  by_cases e : j = 0
  · simp [e]
  rw [theta_at, Int.cast_mul, Int.cast_natCast, mul_comm (p : R), mul_assoc, s j e, mul_zero]

lemma selectedSq (A : L R) (z : (p : R)^2 = 0) (j : ℤ) :
    atX (p*j) ((p : L R)*theta (A*A)) = 0 := by
  rw [natX, theta_at, Int.cast_mul, Int.cast_natCast]
  linear_combination (j : R)*atX (p*j) (A*A) * z

lemma projY {A : L R} (s : Sparse p A) (z : (p : R)^2 = 0) (u : IsUnit (2 : R))
    (j : ℤ) : atX (p*j) (logY p A) = if (p : ℤ)*j = 0 then 1 else 0 := by
  have h := selectedSq A z j
  rw [leibniz, mul_comm A, mul_add, map_add, natX] at h
  have e : (p : R)*atX (p*j) (theta A*A) = 0 := by
    apply u.mul_left_cancel
    rw [mul_zero, two_mul]; exact h
  rw [logY, mul_sub, mul_one, mul_left_comm (theta A), map_add, oneX, map_sub,
    selectedTheta s, natX, e, sub_zero, add_zero]

lemma selectedA {A : L R} (s : Sparse p A) (hp : 0 < p) (j : ℤ) :
    atX (p*j) (1+(p : L R)*A) = if j = 0 then 1+(p : R)*atX 0 A else 0 := by
  by_cases e : j = 0
  · simp [e]
  simp [e, hp.ne', s j e]

lemma projR {A : L R} (s : Sparse p A) (hp : 0 < p) (z : (p : R)^2 = 0)
    (j : ℤ) : atX (p*j) (logY p A * forward p A) =
      if j = 1 then 1+(p : R)*atX 0 A else 0 := by
  have h : logY p A * (1+(p : L R)*A) = (1+(p : L R)*A)+theta A := by
    unfold logY; linear_combination -(theta A)*A^2 * nilL z
  rw [forward, mul_left_comm, h, shiftX]
  rw [show (p : ℤ)*j-p = p*(j-1) by ring, map_add, selectedTheta s, add_zero,
    selectedA s hp]
  simp only [sub_eq_zero]

lemma projInv {A : L R} (s : Sparse p A) (hp : 0 < p) (z : (p : R)^2 = 0)
    (j : ℤ) : atX (p*j) (logY p A * backward p A) =
      if j = -1 then 1-(p : R)*atX 0 A else 0 := by
  have h : logY p A * (1-(p : L R)*A) =
      (1-(p : L R)*A)+theta A-(p : L R)*theta (A*A) := by
    unfold logY; rw [leibniz]; linear_combination (theta A)*A^2 * nilL z
  rw [backward, mul_left_comm, h, shiftX, show (p : ℤ)*j- -↑p = p*(j+1) by ring,
    map_sub, selectedSq A z, map_add, selectedTheta s, map_sub, oneX, natX]
  by_cases e : j = -1
  · simp [e]
  have ne : j+1 ≠ 0 := by omega
  simp [e, ne, hp.ne', s _ ne]

end Pilot
end

noncomputable section
namespace Pilot
open LaurentPolynomial
variable {O R : Type} [CommRing O] [CommRing R] {p : ℕ}

def den (p : ℕ) (O : Type) [CommRing O] : Submonoid (L O) where
  carrier := {x | ∃ a : L O, x = 1+(p : L O)*a}
  one_mem' := ⟨0, by ring⟩
  mul_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a+b+(p : L O)*a*b, by ring⟩

abbrev Ambient (p : ℕ) (O : Type) [CommRing O] := Localization (den p O)

lemma reducibleDen (g : O →+* R) {n : ℕ} (z : (p : R)^n = 0) (x : den p O) :
    IsUnit (red g x.val) := by
  obtain ⟨a,h⟩ := x.property
  rw [h, map_add, map_one, map_mul, map_natCast, add_comm]
  apply IsNilpotent.isUnit_add_one
  refine ⟨n, ?_⟩
  have w : (p : L R)^n = 0 := by simpa using congrArg (C : R →+* L R) z
  rw [mul_pow, w, zero_mul]

def reduceLoc (g : O →+* R) {n : ℕ} (z : (p : R)^n = 0) : Ambient p O →+* L R :=
  IsLocalization.lift (reducibleDen g z)

lemma reduceBase (g : O →+* R) {n : ℕ} (z : (p : R)^n = 0) (a : L O) :
    reduceLoc g z (algebraMap (L O) (Ambient p O) a) = red g a :=
  IsLocalization.lift_eq _ _

lemma third (I G : L R) (z : (p : R)^3 = 0) :
    forward p (corr p I G)*(1+(p : L R)*G) = T p*(1+(p : L R)*I) := by
  have w : (p : L R)^3 = 0 := by simpa using congrArg (C : R →+* L R) z
  unfold forward corr
  linear_combination -T (p : ℤ)*(I-G)*G^2 * w

def cubicH (b : R) : L R := 1 + T 1 + C b*T (-1)
def imageH (p : ℕ) (c : R) (A : L R) := 1+forward p A+C c*backward p A

def Exact (a : Marked p O) (b c d : O) : Prop :=
  cubicH b * (theta a.P*a.Q-a.P*theta a.Q)^2 =
    (p : L O)^2*C d*(a.P*a.Q)*(a.P^2+a.P*a.Q+C c*a.Q^2)

def dp (p : ℕ) (I : L R) := T p*(1+(p : L R)*I+theta I)
lemma integralDerivatives (a : Marked p O) :
    theta a.P = (p : L O)*dp p a.I ∧ theta a.Q = (p : L O)*theta a.G := by
  rw [a.top, a.bot, theta_T, theta_add, theta_add, theta_one, theta_nat, theta_nat,
    Int.cast_natCast, dp]
  constructor <;> ring

lemma divided [IsDomain O] [CharZero O] (hp : 0 < p) {a : Marked p O}
    {b c d : O} (e : Exact a b c d) :
    cubicH b * (dp p a.I*a.Q-a.P*theta a.G)^2 =
      C d*(a.P*a.Q)*(a.P^2+a.P*a.Q+C c*a.Q^2) := by
  unfold Exact at e
  rw [(integralDerivatives a).1, (integralDerivatives a).2] at e
  apply mul_left_cancel₀ (pow_ne_zero 2 (show (p : L O) ≠ 0 by
    intro h
    have hc := congrArg (atX 0) h
    rw [← map_natCast (C : O →+* L O), constX, if_pos rfl, map_zero] at hc
    exact hp.ne' (by exact_mod_cast hc)))
  linear_combination e

lemma reduction (I G : L R) (z : (p : R)^2 = 0) :
    let A := corr p I G
    let B := T p*(1+(p : L R)*I)
    let D := 1+(p : L R)*G
    forward p A*D = B ∧ backward p A*B = D ∧
      logY p A*(B*D) = dp p I*D-B*theta G := by
  intro A B D
  have h := third I G (show (p : R)^3 = 0 by rw [pow_succ,z,zero_mul])
  change forward p A*D = B at h
  have inv : backward p A*forward p A = 1 := by
    have t : T (-(p : ℤ))*T p = (1 : L R) := by rw [← T_add, neg_add_cancel, T_zero]
    unfold backward forward
    linear_combination t - T (-(p : ℤ))*T p*A^2 * nilL z
  refine ⟨h, by rw [← h, ← mul_assoc, inv, one_mul], ?_⟩
  have ad : A*D = I-G := by
    unfold A D corr; linear_combination -(I-G)*G^2 * nilL z
  have da := congrArg theta ad
  rw [leibniz, theta_sub] at da
  have td : theta D = (p : L R)*theta G := by simp [D]
  rw [td] at da
  have prod : logY p A*forward p A = T p*(1+(p : L R)*A+theta A) := by
    unfold logY forward; linear_combination -T p*theta A*A^2 * nilL z
  rw [← h, mul_assoc (forward p A), ← mul_assoc, prod, h]
  unfold dp B
  have ee : D = 1+(p : L R)*G := rfl
  linear_combination T p*D * da + T p*(p : L R)*(D-theta G)*ad +
    T p*(D-theta G)*ee

lemma differential [IsDomain O] [CharZero O] (hp : 0 < p) {a : Marked p O}
    {b c d : O} (e : Exact a b c d) (g : O →+* R) (z : (p : R)^2 = 0) :
    let A := corr p (red g a.I) (red g a.G)
    cubicH (g b)*logY p A^2 = C (g d)*imageH p (g c) A := by
  intro A
  have w := congrArg (red g) (divided hp e)
  have rt (f : L O) : red g (theta f) = theta (red g f) := by
    apply extX; intro i; simp
  simp only [cubicH, dp, map_add, map_mul, map_sub, map_pow, map_one, map_natCast,
    redT, redC, rt] at w
  obtain ⟨f,r,y⟩ := reduction (red g a.I) (red g a.G) z
  have bp : red g a.P = T p*(1+(p : L R)*red g a.I) := by rw [a.top]; simp
  have bq : red g a.Q = 1+(p : L R)*red g a.G := by rw [a.bot]; simp
  rw [← bp, ← bq] at f r y
  have up : IsUnit (red g a.P) := by
    rw [a.top, map_mul, redT]
    exact (isUnit_T _).mul (reducibleDen g z ⟨_,a.I,rfl⟩)
  have uq : IsUnit (red g a.Q) := reducibleDen g z ⟨_,a.G,a.bot⟩
  change cubicH (g b)*(dp p (red g a.I)*red g a.Q-red g a.P*theta (red g a.G))^2 = _ at w
  rw [← y] at w
  apply ((up.mul uq).pow 2).mul_right_cancel
  unfold imageH A
  linear_combination w - C (g d)*(red g a.P)^2*red g a.Q*f -
    C (g d)*C (g c)*red g a.P*(red g a.Q)^2*r

end Pilot
end

noncomputable section
namespace Pilot
open LaurentPolynomial Finset
variable {R : Type} [CommRing R]

def crossV (a b : R) : L R := C a*T 1+C b*T (-1)

lemma crossTerm (a b : R) (n j : ℕ) :
    (C a*T 1)^j*(C b*T (-1))^(n-j)*(n.choose j : L R) =
      C ((n.choose j : R)*a^j*b^(n-j))*T ((j : ℤ)-(↑(n-j : ℕ))) := by
  rw [mul_pow, mul_pow, T_pow,T_pow, mul_one, mul_neg_one, T_sub]
  simp only [map_mul,map_pow,map_natCast]; ring

lemma moment (a b : R) (n : ℕ) :
    atX 0 (crossV a b^n) =
      if 2*(n/2) = n then (Nat.centralBinom (n/2) : R)*(a*b)^(n/2) else 0 := by
  unfold crossV
  rw [add_pow, map_sum]
  simp_rw [crossTerm, scalarX]
  rw [sum_eq_single_of_mem (n/2) (mem_range.mpr (by omega))]
  · by_cases e : 2*(n/2) = n
    · have h : n-n/2 = n/2 := by omega
      rw [h,sub_self, show atX 0 (T 0 : L R) = 1 by simp [T_zero], mul_one,
        if_pos e, Nat.centralBinom_eq_two_mul_choose, e, mul_pow, mul_assoc]
    · rw [if_neg e, show ∀ j : ℤ, atX 0 (T j : L R) = if j = 0 then 1 else 0 from
          fun j ↦ T_apply _ _, if_neg (by omega),mul_zero]
  · intro i hi ne
    simp only [mem_range] at hi
    rw [show ∀ j : ℤ, atX 0 (T j : L R) = if j = 0 then 1 else 0 from
          fun j ↦ T_apply _ _, if_neg (by omega),mul_zero]

lemma triCT (b : R) (n p : ℕ) (h : n < 2*p) :
    atX 0 ((crossV 1 b+1)^n) =
      ∑ j ∈ range p, (n.choose (2*j) : R)*(Nat.centralBinom j : R)*b^j := by
  rw [add_pow, map_sum]
  simp only [one_pow,mul_one]
  symm
  refine sum_bij_ne_zero (fun j _ _ ↦ 2*j) ?_ ?_ ?_ ?_
  · intro j _ hj
    by_contra e; simp only [mem_range] at e
    simp [Nat.choose_eq_zero_of_lt (show n < 2*j by omega)] at hj
  · intro i _ _ j _ _ e; omega
  · intro i hi hi'
    rw [mul_comm, natX, moment] at hi'
    split at hi'
    · exact ⟨i/2,mem_range.mpr (by simp only [mem_range] at hi; omega),
        by simpa [show 2*(i/2) = i by omega,mul_assoc] using hi',by omega⟩
    · simp at hi'
  · intro j _ _
    rw [mul_comm (crossV 1 b ^ (2*j)),natX,moment]
    simp [mul_assoc]

end Pilot
end

noncomputable section
namespace Pilot
open Finset Nat
variable {R : Type} [CommRing R] {p m : ℕ}

lemma primeUnit (z : (p : R)^2 = 0) {n : ℕ} (h : n.Coprime p) : IsUnit (n : R) := by
  obtain ⟨a,b,e⟩ := Nat.isCoprime_iff_coprime.mpr (h.pow_right 2)
  have w := congrArg (Int.castRingHom R) e
  simp only [map_add,map_mul,map_one,map_natCast,map_pow,Nat.cast_pow,z,mul_zero,add_zero] at w
  exact isUnit_iff_exists_inv.mpr ⟨_, (mul_comm _ _).trans w⟩

lemma halfFall (v : R) (hv : 2*v = 1) (n : ℕ) :
    (descPochhammer R n).eval (-v) =
      (centralBinom n : R)*(factorial n : R)*(-v^2)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_eval,ih,factorial_succ,pow_succ]
    have e := congrArg (fun i : ℕ ↦ (i : R)) (succ_mul_centralBinom_succ n)
    push_cast at e
    push_cast
    have h : -v-(n : R) = 2*(2*(n : R)+1)*(-v^2) := by
      linear_combination ((2*(n : R)+1)*v+n)*hv
    rw [h]
    linear_combination -(factorial n : R)*(-v^2)^n*(-v^2)*e

lemma factorialPair (j : ℕ) :
    (factorial (2*j) : R) = (centralBinom j : R)*(factorial j : R)^2 := by
  have e := Nat.add_choose_mul_factorial_mul_factorial j j
  rw [← two_mul, ← centralBinom_eq_two_mul_choose, mul_assoc, ← sq] at e
  rw [← e]; push_cast; rfl

lemma interpolate (pm : p = 2*m+1) (z : (p : R)^2 = 0) (v : R) (hv : 2*v = 1)
    (f : Polynomial R) :
    3*f.eval (m : R) - f.eval ((p+m : ℕ) : R) = 2*f.eval (-v) := by
  have w : (p : R) = 2*m+1 := by rw [pm]; push_cast; rfl
  have a : (m : R) = -v+p*v := by rw [w]; linear_combination -(m : R)*hv
  have b : ((p+m : ℕ) : R) = -v+3*(p*v) := by
    push_cast; rw [w]; linear_combination -(3*(m : R)+1)*hv
  have nz : ((p : R)*v)^2 = 0 := by rw [mul_pow,z,zero_mul]
  rw [b, a, Polynomial.eval_add_of_sq_eq_zero _ _ _ nz,
    Polynomial.eval_add_of_sq_eq_zero _ _ _ (by rw [mul_pow,nz,mul_zero])]
  ring

def gaussJ (p : ℕ) (b v : R) :=
  ∑ j ∈ range p, (centralBinom j : R)*(centralBinom (2*j) : R)*(b*v^4)^j

lemma topCT (hp : p.Prime) (pm : p = 2*m+1) (z : (p : R)^2 = 0)
    (b v : R) (hv : 2*v = 1) :
    3*atX 0 (cubicH b^m)-atX 0 (cubicH b^(p+m)) = 2*gaussJ p b v := by
  have w : cubicH b = crossV 1 b+1 := by unfold cubicH crossV; rw [map_one]; ring
  rw [w,triCT b m p (by omega),triCT b (p+m) p (by omega),gaussJ,
    mul_sum,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have u := primeUnit z (hp.coprime_factorial_of_lt (mem_range.mp hj)).symm
  have e := interpolate pm z v hv (descPochhammer R (2*j))
  rw [descPochhammer_eval_eq_descFactorial,descPochhammer_eval_eq_descFactorial,
    descFactorial_eq_factorial_mul_choose,descFactorial_eq_factorial_mul_choose,
    halfFall v hv, Nat.cast_mul,Nat.cast_mul,factorialPair, pow_mul,
    show (-v^2)^2 = v^4 by ring] at e
  apply (u.pow 2).mul_left_cancel
  rw [mul_pow b]
  linear_combination b^j * e

end Pilot
end

noncomputable section
namespace Pilot
open LaurentPolynomial
variable {k R : Type} [Field k] [CommRing R] {p m : ℕ}

lemma proportional {b d : k} (hd : d ≠ 0) (u : (2 : k) ≠ 0)
    {Y : L k} (ct : atX 0 Y = 1)
    (e : cubicH b*Y^2 = C d*cubicH b^(2*m+1)) :
    let c := atX 0 (cubicH b^m)
    C c*Y = cubicH b^m ∧ c^2*d = 1 := by
  obtain ⟨f,hf⟩ : ∃ f : (L k →+* k), f (cubicH b) ≠ 0 ∧ ∀ a, f (C a) = a := by
    by_cases hb : 1+1+b ≠ 0
    · refine ⟨eval₂ (RingHom.id k) 1, ?_, fun a ↦ eval₂_C _ _ _⟩
      simpa [cubicH, eval₂_T, eval₂_C] using hb
    · refine ⟨eval₂ (RingHom.id k) (-1), ?_, fun a ↦ eval₂_C _ _ _⟩
      have bn : b ≠ 0 := by
        intro h; apply u; push Not at hb; linear_combination hb - h
      simp [cubicH, eval₂_T, bn]
  have hne : cubicH b ≠ 0 := fun z ↦ hf.1 (by rw [z,map_zero])
  have w : Y^2 = C d*(cubicH b^m)^2 := by
    apply mul_left_cancel₀ hne
    rw [e,pow_succ, mul_comm 2, pow_mul]; ring
  have v := congrArg f w
  simp only [map_pow, map_mul, hf.2] at v
  have yn : f Y ≠ 0 := by
    intro h; rw [h,zero_pow (by decide)] at v
    exact (mul_ne_zero hd (pow_ne_zero _ hf.1)) (by simpa [← pow_mul] using v.symm)
  let r := f (cubicH b)^m/f Y
  have dr : r^2*d = 1 := by
    unfold r; field_simp; linear_combination -v
  have eq : (C r*Y)^2 = (cubicH b^m)^2 := by
    rw [mul_pow, w, ← mul_assoc, ← map_pow, ← map_mul, dr, map_one, one_mul]
  obtain ⟨t,ht,td⟩ : ∃ t : k, C t*Y = cubicH b^m ∧ t^2*d = 1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h
    · exact ⟨r,h,dr⟩
    · exact ⟨-r, by rw [map_neg, neg_mul, h, neg_neg], by rwa [neg_sq]⟩
  have c := congrArg (atX 0) ht
  rw [scalarX, ct, mul_one] at c
  exact ⟨c ▸ ht, c ▸ td⟩

def frozen (p : ℕ) (c : R) : L R := 1+T p+C c*T (-(p : ℤ))

lemma modImage (g : R →+* k) (z : (p : k) = 0) (c : R) (A : L R) :
    red g (imageH p c A) = red g (frozen p c) := by
  have w : (p : L k) = 0 := by simpa using congrArg (C : k →+* L k) z
  simp [imageH,forward,backward,frozen,w]

lemma modPower [Fact p.Prime] [CharP k p] (g : R →+* k) (b c : R)
    (bc : g c = g b^p) : red g (frozen p c) = red g (cubicH b)^p := by
  have : CharP (L k) p := ⟨fun n ↦ by
    rw [← CharP.cast_eq_zero_iff k p n, ← map_natCast (C : k →+* L k)]
    exact ⟨fun h ↦ by simpa only [constX, ite_true, map_zero] using congrArg (atX 0) h, fun h ↦ by rw [h,map_zero]⟩⟩
  simp [frozen,cubicH,add_pow_char _ _ p,mul_pow,T_pow,bc]

lemma newton (g : R →+* k) (nil : ∀ a b, g a = 0 → g b = 0 → a*b = 0)
    (u : IsUnit (2 : R)) (x d : R) (e : (g x)^2*g d = 1) :
    ∃ t : R, g t = g x ∧ t^2*d = 1 := by
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp u
  let a := x^2*d-1
  have z : g a = 0 := by simp [a,e]
  refine ⟨x*(1-v*a), by simp [z], ?_⟩
  have h : x^2*d = 1+a := by unfold a; ring
  rw [mul_pow, mul_right_comm, h]
  linear_combination -a * hv + (v^2*(1+a)-2*v)*nil a a z z

lemma liftK [Fact p.Prime] [CharP k p] (g : R →+* k)
    (nil : ∀ a b, g a = 0 → g b = 0 → a*b = 0) (u : IsUnit (2 : R))
    (pm : p = 2*m+1) {b c d : R} (bc : g c = g b^p) (hd : IsUnit d)
    {A Y : L R} (ct : atX 0 Y = 1) (e : cubicH b*Y^2 = C d*imageH p c A) :
    ∃ t : R, t^2*d = 1 ∧ red g (C t*Y) = red g (cubicH b^m) := by
  have w := congrArg (red g) e
  rw [map_mul, map_pow, map_mul, redC, modImage g (CharP.cast_eq_zero k p),
    modPower g b c bc] at w
  have h : red g (cubicH b) = cubicH (g b) := by simp [cubicH]
  rw [h] at w
  have u' : IsUnit (2 : k) := by simpa only [map_ofNat] using u.map g
  have cy : atX 0 (red g Y) = 1 := by rw [redX, ct,map_one]
  have v := proportional (m := m) (b := g b) (hd.map g).ne_zero u'.ne_zero cy
    (by rw [← pm]; exact w)
  have cc : g (atX 0 (cubicH b^m)) = atX 0 (cubicH (g b)^m) := by
    rw [← redX, map_pow, h]
  obtain ⟨t,ht,td⟩ := newton g nil u (atX 0 (cubicH b^m)) d (by rw [cc]; exact v.2)
  exact ⟨t,td,by rw [map_mul,redC,ht,cc,map_pow (red g),h]; exact v.1⟩

end Pilot
end

noncomputable section
namespace Pilot
open LaurentPolynomial
variable {R k O : Type} [CommRing R] [Field k] [CommRing O] {p m : ℕ}

lemma outerH (b : R) (i : ℤ) (e : i < -(m : ℤ) ∨ m < i) :
    atX i (cubicH b^m) = 0 := by
  induction m generalizing i with
  | zero => rw [pow_zero,oneX,if_neg (by omega)]
  | succ n ih =>
    unfold cubicH at ih
    rw [pow_succ',cubicH,add_mul,add_mul,one_mul,mul_assoc,map_add,map_add,shiftX,
      scalarX,shiftX,ih i (by omega),ih (i-1) (by omega),ih (i- -1) (by omega)]
    ring

lemma frozenCT (f : L R) (c : R) (a : atX (-(p : ℤ)) f = 0) (b : atX p f = 0) :
    atX 0 (f*frozen p c) = atX 0 f := by
  rw [mul_comm,frozen,add_mul,add_mul,one_mul,mul_assoc,map_add,map_add,shiftX,scalarX,
    shiftX,zero_sub,zero_sub,neg_neg,a,b]; ring

lemma mixed {A : L R} (s : Sparse p A) (hp : 0 < p) (z : (p : R)^2 = 0)
    (u : IsUnit (2 : R)) (c : R) :
    atX 0 (logY p A) = 1 ∧ atX 0 (logY p A*imageH p c A) = 1 ∧
    atX 0 (logY p A*frozen p c) = 1 := by
  have t : atX 0 (logY p A) = 1 := by simpa using projY s z u 0
  refine ⟨t,?_,?_⟩
  · have r : atX 0 (logY p A*forward p A) = 0 := by simpa using projR s hp z 0
    have l : atX 0 (logY p A*backward p A) = 0 := by simpa using projInv s hp z 0
    rw [imageH,mul_add,mul_add,mul_one,mul_left_comm (logY p A) (C c),map_add,map_add,
      scalarX,r,l,t]; ring
  · rw [frozenCT _ _ (by simpa [hp.ne'] using projY s z u (-1))
        (by simpa [hp.ne'] using projY s z u 1),t]

lemma squareError (g : R →+* k) (nil : ∀ a b, g a = 0 → g b = 0 → a*b = 0)
    {h H x y : L R} (eq : h*x^2 = H) (r : red g x = red g y) :
    2*x*H = y*(3*H-h*y^2) := by
  have a : red g (x-y) = 0 := by rw [map_sub,r,sub_self]
  rw [← eq]
  linear_combination h*(2*x+y)*squareKernel g nil a a

lemma ctLinear (t : R) (Y H y w : L R)
    (e : 2*(C t*Y)*H = y*(3*H-w)) :
    2*t*atX 0 (Y*H) = 3*atX 0 (y*H)-atX 0 (y*w) := by
  have l : C (2*t)*(Y*H) = C (3 : R)*(y*H)-y*w := by
    rw [map_mul,map_ofNat,map_ofNat]; linear_combination e
  have v := congrArg (atX 0) l
  rwa [scalarX,map_sub,scalarX] at v

theorem cm [IsDomain O] [CharZero O] [Fact p.Prime] [CharP k p]
    (pm : p = 2*m+1) (a : Marked p O) (b c d : O) (e : Exact a b c d)
    (q : O →+* R) (g : R →+* k) (z : (p : R)^2 = 0)
    (nil : ∀ i j, g i = 0 → g j = 0 → i*j = 0)
    (bc : g (q c) = g (q b)^p) (hd : IsUnit (q d)) (v : R) (hv : 2*v = 1) :
    gaussJ p (q b) v ^ 2 * q d = 1 := by
  have hp := Fact.out (p := p.Prime)
  have u : IsUnit (2 : R) := isUnit_iff_exists_inv.mpr ⟨v,hv⟩
  let A := corr p (red q a.I) (red q a.G)
  let Y := logY p A
  let H := imageH p (q c) A
  let h := cubicH (q b)
  have s : Sparse p A := supportA a hp.pos q z
  obtain ⟨ct,mx,fr⟩ := mixed s hp.pos z u (q c)
  have w : h*Y^2 = C (q d)*H := differential hp.pos e q z
  obtain ⟨t,td,r⟩ := liftK g nil u pm bc hd ct w
  have j : h*(C t*Y)^2 = H := by
    rw [mul_pow,mul_left_comm,w,← mul_assoc,← map_pow,← map_mul,td,map_one,one_mul]
  have sqe := squareError g nil j r
  have hpw : h*(h^m)^2 = h^p := by rw [← pow_mul,mul_comm m,← pow_succ',← pm]
  rw [hpw] at sqe
  have l := ctLinear t Y H (h^m) (h^p) sqe
  have k0 : red g (H-frozen p (q c)) = 0 := by
    rw [map_sub,modImage g (CharP.cast_eq_zero k p),sub_self]
  have mix : atX 0 (h^m*H) = atX 0 (h^m) := by
    have d0 : red g (C t*Y-h^m) = 0 := by rw [map_sub,r,sub_self]
    have l0 := squareKernel g nil d0 k0
    rw [sub_mul,mul_sub,mul_sub,mul_assoc,mul_assoc (C t)] at l0
    have v0 := congrArg (atX 0) l0
    rw [map_sub,map_sub,map_sub,scalarX,scalarX,mx,fr,frozenCT _ _
      (outerH _ _ (by omega)) (outerH _ _ (by omega)),map_zero] at v0
    linear_combination -v0
  have high : h^m*h^p = h^(p+m) := by rw [← pow_add,add_comm]
  rw [mx,mix,high,mul_one] at l
  have jf : t = gaussJ p (q b) v :=
    u.mul_left_cancel (l.trans (topCT hp pm z (q b) v hv))
  rwa [← jf]

end Pilot
end

noncomputable section
namespace Pilot
open LaurentPolynomial IsLocalization
variable {O R : Type} [CommRing O] [CommRing R] {p : ℕ}

def qDen (a : Marked p O) : den p O := ⟨a.Q,a.G,a.bot⟩
def pDen (a : Marked p O) : den p O := ⟨1+(p : L O)*a.I,a.I,rfl⟩
def rat (a : Marked p O) := mk' (Ambient p O) a.P (qDen a)
def localA (a : Marked p O) := mk' (Ambient p O) (a.I-a.G) (qDen a)
def localY (a : Marked p O) := mk' (Ambient p O)
  (T (-(p : ℤ))*(dp p a.I*a.Q-a.P*theta a.G)) (pDen a*qDen a)

lemma ratio (a : Marked p O) : rat a =
    algebraMap (L O) (Ambient p O) (T p)*(1+(p : Ambient p O)*localA a) := by
  let ι := algebraMap (L O) (Ambient p O)
  have d : rat a*ι a.Q = ι a.P := mk'_spec _ _ _
  have e : localA a*ι a.Q = ι (a.I-a.G) := mk'_spec _ _ _
  apply (map_units (Ambient p O) (qDen a)).mul_right_cancel
  change rat a*ι a.Q = ι (T p)*(1+(p : Ambient p O)*localA a)*ι a.Q
  rw [d,mul_assoc,add_mul,mul_assoc (p : Ambient p O),e,a.top,a.bot]
  simp only [map_mul,map_add,map_one,map_sub,map_natCast]; ring

lemma readRat (a : Marked p O) (g : O →+* R) (z : (p : R)^3 = 0) :
    reduceLoc g z (rat a) = forward p (corr p (red g a.I) (red g a.G)) := by
  rw [reduceLoc,rat,lift_mk'_spec]
  change red g a.P = red g a.Q*_
  rw [a.top,a.bot,map_mul,redT,map_add,map_one,map_mul,map_natCast,
    map_add,map_one,map_mul,map_natCast,mul_comm (1+(p : L R)*red g a.G)]
  exact (third _ _ z).symm

lemma readA (a : Marked p O) (g : O →+* R) (z : (p : R)^2 = 0) :
    reduceLoc g z (localA a) = corr p (red g a.I) (red g a.G) := by
  rw [reduceLoc,localA,lift_mk'_spec]
  change red g (a.I-a.G) = red g a.Q*_
  rw [a.bot,map_add,map_one,map_mul,map_natCast,map_sub,corr]
  linear_combination (red g a.I-red g a.G)*(red g a.G)^2*nilL z

lemma readY (a : Marked p O) (g : O →+* R) (z : (p : R)^2 = 0) :
    reduceLoc g z (localY a) = logY p (corr p (red g a.I) (red g a.G)) := by
  rw [reduceLoc,localY,lift_mk'_spec]
  change _ = red g ((1+(p : L O)*a.I)*a.Q)*_
  have rt (f : L O) : red g (theta f) = theta (red g f) := by
    apply extX; intro i; simp
  have d : red g (dp p a.I) = dp p (red g a.I) := by simp [dp,rt]
  rw [a.top,a.bot]
  simp only [map_mul,map_add,map_natCast,map_one,redT,map_sub,d,rt]
  have e := (reduction (red g a.I) (red g a.G) z).2.2
  rw [← e]
  have t : (T (-(p : ℤ)) : L R)*T p = 1 := by rw [← T_add,neg_add_cancel,T_zero]
  linear_combination (1+(p : L R)*red g a.I)*(1+(p : L R)*red g a.G)*
    logY p (corr p (red g a.I) (red g a.G))*t

lemma allMixed {m : ℕ} (hp : 0 < p) (pm : p = 2*m+1) (z : (p : R)^2 = 0)
    (u : IsUnit (2 : R)) (b c : R) {A : L R} (s : Sparse p A) (j : ℤ) :
    atX (p*j) (logY p A*imageH p c A) =
      (if j = 0 then 1 else 0)+(if j = 1 then 1+(p : R)*atX 0 A else 0)+
      c*(if j = -1 then 1-(p : R)*atX 0 A else 0) ∧
    atX (p*j) (cubicH b^m) = if j = 0 then atX 0 (cubicH b^m) else 0 := by
  constructor
  · rw [imageH,mul_add,mul_add,mul_one,mul_left_comm (logY p A) (C c),map_add,map_add,
      scalarX,projR s hp z,projInv s hp z,projY s z u]; simp [hp.ne']
  · split
    · subst j; simp
    · apply outerH
      rcases lt_or_gt_of_ne ‹j ≠ 0› with h|h
      · left; have : (p : ℤ)*j ≤ p*(-1 : ℤ) := by gcongr; omega
        omega
      · right; have : (p : ℤ)*1 ≤ p*j := by gcongr; omega
        omega

end Pilot
end

noncomputable section
namespace Pilot
open Nat LaurentPolynomial
variable {R : Type} [CommRing R] {p : ℕ}

def Accurate (p B l : ℕ) := B ≤ l ∧ ∃ k : ℕ, p^2*B.factorial ∣ 2^k*(2*l+1)

lemma largeTop (pm : Odd p) (B : ℕ) : ∃ l, Accurate p B l := by
  obtain ⟨k,r,hr,e⟩ := Nat.exists_eq_two_pow_mul_odd (factorial_ne_zero B)
  obtain ⟨l,h⟩ := ((show Odd (p^2) from pm.pow).mul hr).mul (show Odd (2*B+1) from ⟨B,rfl⟩)
  refine ⟨l,?_,k,2*B+1,?_⟩
  · have w := Nat.le_mul_of_pos_left (2*B+1) (show 0 < p^2*r from
      Nat.mul_pos (pow_pos (show 0 < p by obtain ⟨_,rfl⟩ := pm; omega) _) (show 0 < r by obtain ⟨_,rfl⟩ := hr; omega))
    omega
  · rw [← h,e]; ring

lemma Accurate.grow {B l m : ℕ} (a : Accurate p B l) (pm : p = 2*m+1) :
    Accurate p B (m+p*l) := by
  obtain ⟨w,k,t,e⟩ := a
  refine ⟨by nlinarith, k, t*p, ?_⟩
  rw [← mul_assoc (p^2*B.factorial), ← e, pm]; ring

lemma factorialPrecision {B l : ℕ} (a : Accurate p B l) (i : ℕ) (hi : i ≤ B)
    (z : (p : R)^2 = 0) (u : IsUnit (2 : R)) :
    (-4 : R)^i*(l.choose i : R) = (centralBinom i : R) := by
  obtain ⟨w,k,t,e⟩ := a

  have h : (2 : ZMod (p^2*B.factorial))^k*(2*l+1) = 0 := by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using (ZMod.natCast_eq_zero_iff _ _).mpr (show p^2*B.factorial ∣ 2^k*(2*l+1)
      from ⟨t,e⟩)
  have eq : ∀ j ≤ B, (2 : ZMod (p^2*B.factorial))^k*(j.factorial : ZMod (p^2*B.factorial))*
      ((-4 : ZMod (p^2*B.factorial))^j*(l.choose j : ZMod (p^2*B.factorial))-(centralBinom j : ZMod (p^2*B.factorial))) = 0 := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have d := congrArg (fun n : ℕ ↦ (n : ZMod (p^2*B.factorial))) (Nat.succ_mul_centralBinom_succ j)
      have f : (j+1)*l.choose (j+1) = (l-j)*l.choose j := by
        have r := Nat.add_one_mul_choose_eq (l-1) j
        have s := Nat.choose_mul_succ_eq (l-1) j
        rw [Nat.sub_add_cancel (by omega)] at r s
        rw [mul_comm, ← r,mul_comm,s,mul_comm]
      have c := congrArg (fun n : ℕ ↦ (n : ZMod (p^2*B.factorial))) f
      push_cast [Nat.cast_sub (show j ≤ l by omega)] at c d
      rw [factorial_succ,pow_succ (-4 : ZMod (p^2*B.factorial)) j]; push_cast
      linear_combination 2*(2*(j : ZMod (p^2*B.factorial))+1)*ih (by omega) +
        2^k*(j.factorial : ZMod (p^2*B.factorial))*((-4)^j*(-4)*c - d) -
        2*(j.factorial : ZMod (p^2*B.factorial))*(-4)^j*(l.choose j : ZMod (p^2*B.factorial))*h
  let y := (2 : ℤ)^k*( (-4 : ℤ)^i*l.choose i-centralBinom i)
  have div : ((p^2*B.factorial : ℕ) : ℤ) ∣ (i.factorial : ℤ)*y := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    unfold y; simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_sub,Int.cast_neg, Int.cast_ofNat]; rw [← mul_assoc,mul_comm (i.factorial : ZMod (p^2*B.factorial))]; exact eq i hi
  have d : (i.factorial : ℤ)*(p : ℤ)^2 ∣ (i.factorial : ℤ)*y := by
    apply dvd_trans _ div
    push_cast; rw [mul_comm]
    exact mul_dvd_mul_left _ (by exact_mod_cast factorial_dvd_factorial hi)
  obtain ⟨x,hx⟩ := (mul_dvd_mul_iff_left (show (i.factorial : ℤ) ≠ 0 by positivity)).mp d
  have r := congrArg (fun n : ℤ ↦ (n : R)) hx
  unfold y at r; push_cast at r
  rw [z,zero_mul] at r
  exact sub_eq_zero.mp ((u.pow k).mul_left_cancel (by rwa [mul_zero]))

def jet (n : ℕ) := (2*n+1)*centralBinom n

lemma lowerPrecision {B l : ℕ} (a : Accurate p B l) (i : ℕ) (hi : i ≤ B)
    (hb : 0 < B) (hl : 0 < l) (z : (p : R)^2 = 0) (u : IsUnit (2 : R)) :
    (-4 : R)^i*((l-1).choose i : R) = (jet i : R) := by
  have v := factorialPrecision a 1 (by omega : 1 ≤ B) z u
  have c := factorialPrecision a i hi z u
  have e := congrArg (fun n : ℕ ↦ (n : R)) (Nat.choose_mul_succ_eq (l-1) i)
  rw [Nat.sub_add_cancel hl] at e
  push_cast [Nat.cast_sub (show i ≤ l from hi.trans a.1)] at e
  norm_num [Nat.centralBinom] at v
  have w : 2*(l : R) = -1 := by
    apply u.mul_left_cancel; linear_combination -v
  unfold jet; push_cast
  linear_combination (-4)^i*((l-1).choose i : R)*w - 2*(-4)^i*e +
    (2*(i : R)+1)*c - (-4)^i*(l.choose i : R)*w

def qShift (j : ℕ) (f : L R) := T (3*(j : ℤ))*f
lemma undoShift (p j : ℕ) (i : ℤ) (f : L R) :
    atX ((p : ℤ)*i+3*j) (qShift j f) = atX (p*i) f := by
  rw [qShift,shiftX,add_sub_cancel_right]

end Pilot
end

noncomputable section
namespace Pilot
open Finset Nat

def calcJet : ℕ → ℤ → ℕ → ℤ
  | 0, a, b => if 2*(b/2) = b ∧ 0 ≤ a+↑(b/2) then
      (centralBinom (b/2) : ℤ)*jet (a+↑(b/2)).toNat else 0
  | n+1, a, b => calcJet n (a+2) b - 2*calcJet n (a+1) b + 2*calcJet n a (b+1)

def rowWeight : ℕ → ℤ
  | 0 => -20620120888081
  | 1 => -44385021743491
  | 2 => -20440744344020
  | 3 => 11836880221166
  | 4 => 4025895652064
  | 5 => -120191092736
  | 6 => -107410774016
  | 7 => -9187443840
  | _ => -232939520

def entry (d : Bool) (a : ℤ) (b i : ℕ) : ℤ :=
  if d && i == 0 then 0 else
    let n := if d then i-1 else i
    (-4 : ℤ)^(i-n)*(jet n : ℤ)*calcJet n a b

def weighted (d : Bool) (a : ℤ) (b : ℕ) : ℤ :=
  ∑ i ∈ range 9, rowWeight i*(-4)^(8-i)*entry d a b i

def denom : ℤ := 29729700*(-4)^8

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem nine :
    weighted false (-1) 0 = 0 ∧ weighted false 0 0 = 0 ∧ weighted false 1 0 = 0 ∧
    weighted true (-1) 0 = 0 ∧ weighted true 0 0 = denom*7 ∧
    weighted true 1 0 = denom*4 ∧ weighted true 2 0 = 0 ∧
    weighted true (-1) 1 = 0 ∧ weighted true 0 1 = denom*24 := by
  decide +kernel

end Pilot
end

noncomputable section
namespace Pilot
open LaurentPolynomial Finset Nat
abbrev Plane (R : Type) [CommRing R] := L (L R)
variable {R : Type} [CommRing R]

def sc : R →+* Plane R := C.comp C
def ct : Plane R →+ R := (atX 0).comp (atX 0)
lemma ctC (a : R) (x : Plane R) : ct (sc a*x) = a*ct x := by
  change atX 0 (atX 0 (C (C a)*x)) = _
  rw [scalarX,scalarX]; rfl

lemma ctNat (a : ℕ) (x : Plane R) : ct ((a : Plane R)*x) = (a : R)*ct x := by
  simpa only [map_natCast] using ctC (a : R) x

def wz : L R := (1+T 1)*(1+T (-1))
def vz : Plane R := crossV (1+T 1) (1+T (-1))
def vi : Plane R := crossV 1 (T 1)
def orig : Plane R := C wz^2-2*C wz+2*vz
def quad : Plane R := C (T 1)^2-2*C (T 1)+2*vi
def unitInf : Plane R := C (1-4*T (-1))
def polyP : Plane R := unitInf*quad
def mon (a : ℤ) (b : ℕ) : Plane R := C (T a)*vi^b
def zm (a b : ℕ) : Plane R := C wz^a*vz^b

lemma wpower (a : ℕ) :
    (wz : L R)^a = T (-(a : ℤ))*(T 1+1)^(2*a) := by
  have h : (wz : L R) = T (-1)*(T 1+1)^2 := by
    have t : (T (-1) : L R)*T 1 = 1 := by rw [← T_add]; norm_num [T_zero]
    unfold wz; linear_combination -(1+T 1)*t
  rw [h,mul_pow,T_pow,mul_neg_one,pow_mul]

lemma binAt (n : ℕ) (i : ℤ) : atX i ((T 1+1 : L R)^n) =
    if 0 ≤ i then (n.choose i.toNat : R) else 0 := by
  rw [add_pow,map_sum]
  have h (j : ℕ) : atX i ((T 1 : L R)^j*1^(n-j)*(n.choose j : L R)) =
      if (j : ℤ) = i then (n.choose j : R) else 0 := by
    rw [mul_comm,natX,one_pow,mul_one,T_pow,mul_one]
    change _ * (T _ : L R).coeff _ = _
    rw [T_apply]; split <;> simp
  simp_rw [h]
  by_cases e : 0 ≤ i
  · rw [if_pos e]
    simp_rw [show ∀ j : ℕ, (j : ℤ) = i ↔ j = i.toNat by intro; omega]
    rw [sum_ite_eq']; split
    · rfl
    · rename_i hn; simp only [mem_range] at hn
      simp [Nat.choose_eq_zero_of_lt (show n < i.toNat by omega)]
  · rw [if_neg e]; exact sum_eq_zero fun j _ ↦ if_neg (by omega)

lemma wCT (a : ℕ) : atX 0 ((wz : L R)^a) = centralBinom a := by
  rw [wpower,shiftX,binAt]; simp [centralBinom_eq_two_mul_choose]

lemma minusCT (l : ℕ) (a : ℤ) :
    atX 0 ((1-4*T (-1) : L R)^l*T a) =
      if 0 ≤ a then (-4 : R)^a.toNat*(l.choose a.toNat : R) else 0 := by
  rw [show (1-4*T (-1) : L R) = C (-4 : R)*T (-1)+1 by rw [map_neg,map_ofNat]; ring,
    add_pow,sum_mul,map_sum]
  have h (j : ℕ) : atX 0 ((C (-4 : R)*T (-1))^j*1^(l-j)*(l.choose j : L R)*T a) =
      if (j : ℤ) = a then (-4 : R)^j*(l.choose j : R) else 0 := by
    rw [one_pow,mul_one,mul_pow,T_pow,mul_neg_one,← map_pow,
      mul_right_comm _ (l.choose j : L R),mul_comm _ (l.choose j : L R),natX,
      mul_assoc,scalarX,← T_add]
    change _ * (_ * (T _ : L R).coeff _) = _
    rw [T_apply]; split_ifs <;> first | omega | ring
  simp_rw [h]
  by_cases e : 0 ≤ a
  · rw [if_pos e]
    simp_rw [show ∀ j : ℕ, (j : ℤ) = a ↔ j = a.toNat by intro; omega]
    rw [sum_ite_eq']; split
    · rfl
    · rename_i hn; simp only [mem_range] at hn
      simp [Nat.choose_eq_zero_of_lt (show l < a.toNat by omega)]
  · rw [if_neg e]; exact sum_eq_zero fun j _ ↦ if_neg (by omega)

lemma momentZ (a b : ℕ) : ct (zm a b : Plane R) =
    if 2*(b/2) = b then (centralBinom (b/2) : R)*centralBinom (a+b/2) else 0 := by
  change atX 0 (atX 0 (C wz^a*vz^b)) = _
  rw [← map_pow,scalarX,vz,moment]
  split
  · rw [mul_left_comm,natX]
    rw [show (1+T 1 : L R)*(1+T (-1)) = wz from rfl,← pow_add,wCT]
  · simp

lemma momentI (a : ℤ) (b l : ℕ) :
    ct (unitInf^l*(mon a b : Plane R)) =
    if 2*(b/2) = b then (centralBinom (b/2) : R)*
      atX 0 ((1-4*T (-1) : L R)^l*T (a+↑(b/2))) else 0 := by
  change atX 0 (atX 0 (C _^l*(C (T a)*vi^b))) = _
  rw [← map_pow,← mul_assoc,← map_mul,scalarX,vi,moment]
  split
  · rw [mul_left_comm,natX,one_mul,T_pow,mul_one,mul_assoc,← T_add]
  · simp

lemma stepI (a : ℤ) (b : ℕ) :
    (mon a b : Plane R)*quad = mon (a+2) b-2*mon (a+1) b+2*mon a (b+1) := by
  unfold quad mon
  rw [T_add,T_add, map_mul,map_mul,show (T 2 : L R) = T 1*T 1 by rw [← T_add]; norm_num,
    map_mul,pow_succ]; ring

lemma stepZ (a b : ℕ) :
    (zm a b : Plane R)*orig = zm (a+2) b-2*zm (a+1) b+2*zm a (b+1) := by
  unfold orig zm; ring

lemma ctStep (f g h : Plane R) : ct (f-2*g+2*h) = ct f-2*ct g+2*ct h := by
  rw [map_add,map_sub,two_mul,two_mul,map_add,map_add,two_mul,two_mul]

variable {p l B : ℕ}

lemma transferMoment (acc : Accurate p B l) (z : (p : R)^2 = 0) (u : IsUnit (2 : R))
    (n a b : ℕ) (h : a+b+2*n ≤ B) :
    ct ((zm a b : Plane R)*orig^n) = ct (unitInf^l*(mon a b*quad^n) : Plane R) := by
  induction n generalizing a b with
  | zero =>
    rw [pow_zero,pow_zero,mul_one,mul_one,momentZ,momentI,minusCT]
    simp only [← Int.natCast_add,Int.natCast_nonneg,if_true,Int.toNat_natCast,
      factorialPrecision acc (a+b/2) (by omega) z u]
  | succ n ih =>
    rw [_root_.pow_succ' orig n,_root_.pow_succ' quad n,← mul_assoc (zm a b),← mul_assoc (mon _ _),stepZ,stepI,
      add_mul,sub_mul,add_mul,sub_mul,mul_add,mul_sub]
    simp only [mul_assoc, mul_left_comm (unitInf^l : Plane R) 2, ctStep]
    rw [ih _ _ (by omega),ih _ _ (by omega),ih _ _ (by omega)]
    push_cast; rfl

lemma readJet (acc : Accurate p B l) (z : (p : R)^2 = 0) (u : IsUnit (2 : R))
    (hb : 0 < B) (n : ℕ) (a : ℤ) (b : ℕ) (h : a+b+2*(n : ℤ) ≤ B) :
    ct (unitInf^(l-1)*(mon a b*quad^n) : Plane R) = (calcJet n a b : R) := by
  induction n generalizing a b with
  | zero =>
    rw [pow_zero,mul_one,momentI,minusCT,calcJet]
    split_ifs <;> try omega
    all_goals try rw [lowerPrecision acc (a+↑(b/2)).toNat (by omega) hb (hb.trans_le acc.1) z u]
    all_goals simp
  | succ n ih =>
    rw [_root_.pow_succ' quad n,← mul_assoc (mon _ _),stepI,add_mul,sub_mul,mul_add,mul_sub]
    simp only [mul_assoc,mul_left_comm (unitInf^(l-1) : Plane R) 2,ctStep]
    rw [ih _ _ (by omega),ih _ _ (by omega),ih _ _ (by omega),calcJet]; push_cast; rfl

end Pilot
end

noncomputable section
namespace Pilot
open LaurentPolynomial AddMonoidAlgebra Finset
variable {R S : Type} [CommRing R] [CommRing S] {p m : ℕ}

def dil (p : ℕ) (φ : R →+* S) : L R →+* L S :=
  (mapDomainRingHom S (show ℤ →+ ℤ from
    ⟨⟨fun i ↦ (p : ℤ)*i, mul_zero _⟩, mul_add (p : ℤ)⟩)).comp (red φ)

@[simp] lemma dilT (p : ℕ) (φ : R →+* S) (i : ℤ) : dil p φ (T i) = T (p*i) := by
  rw [dil,RingHom.comp_apply,redT,T,T]
  exact mapDomain_single

@[simp] lemma dilC (p : ℕ) (φ : R →+* S) (a : R) : dil p φ (C a) = C (φ a) := by
  rw [dil,RingHom.comp_apply,redC,← single_eq_C]
  change mapDomain _ (single _ _) = _
  rw [mapDomain_single,map_zero]

def cut (hp : 0 < p) (F : Plane R) : Plane R :=
  ofCoeff (Finsupp.onFinset (F.coeff.support.image (fun i ↦ i / p))
    (fun j ↦ selectX p hp (atX (p*j) F)) (by
      intro j hj
      refine mem_image.mpr ⟨p*j, Finsupp.mem_support_iff.mpr ?_,
        Int.mul_ediv_cancel_left _ (by omega)⟩
      intro e; apply hj
      change atX _ F = 0 at e
      rw [e]; apply extX; intro i; rw [select_at,map_zero,map_zero]))

lemma cutX (hp : 0 < p) (f : Plane R) (j : ℤ) :
    atX j (cut hp f) = selectX p hp (atX (p*j) f) := rfl
lemma cutAt (hp : 0 < p) (f : Plane R) (i j : ℤ) :
    atX i (atX j (cut hp f)) = atX (p*i) (atX (p*j) f) := rfl

lemma extPlane {f g : Plane R} (h : ∀ i j, atX i (atX j f) = atX i (atX j g)) :
    f = g := extX fun j ↦ extX fun i ↦ h i j

lemma cutAdd (hp : 0 < p) (x y : Plane R) : cut hp (x+y) = cut hp x+cut hp y := by
  apply extPlane; intro i j; simp only [cutAt,map_add]
lemma cutSc (hp : 0 < p) (r : R) (x : Plane R) :
    cut hp (sc r*x) = sc r*cut hp x := by
  apply extPlane; intro i j
  simp only [cutAt,sc,RingHom.comp_apply,scalarX]
lemma cutZero (hp : 0 < p) : cut hp (0 : Plane R) = 0 := by
  apply extPlane; intro i j; simp only [cutAt,map_zero]

abbrev rise (p : ℕ) : Plane R →+* Plane R := dil p (dil p (RingHom.id R))

lemma pairing (hp : 0 < p) (x y : Plane R) :
    ct (x*rise p y) = ct (cut hp x*y) := by
  induction y using LaurentPolynomial.induction_on' with
  | add _ _ a b => rw [map_add,mul_add,mul_add,map_add,map_add,a,b]
  | C_mul_T j a =>
    unfold rise
    rw [map_mul (dil _ _),dilC,dilT,mul_comm x,mul_comm (cut hp x),mul_assoc,mul_assoc]
    simp only [ct,AddMonoidHom.comp_apply,scalarX,shiftX,zero_sub,cutX, mul_neg]
    induction a using LaurentPolynomial.induction_on' with
    | add _ _ a b => rw [map_add,add_mul,add_mul,map_add,map_add,a,b]
    | C_mul_T i a =>
      rw [map_mul (dil _ _),dilC,dilT,mul_assoc,mul_assoc,scalarX,scalarX,shiftX,shiftX,select_at]
      simp

lemma coeffFamily (U D : R) (n : ℕ) (i : ℤ) :
    atX i ((C U*(T 1*C D+1))^n) =
      if 0 ≤ i then (n.choose i.toNat : R)*U^n*D^i.toNat else 0 := by
  rw [mul_pow,← map_pow,scalarX,add_pow,map_sum]
  have h (j : ℕ) : atX i ((T 1*C D)^j*1^(n-j)*(n.choose j : L R)) =
      if (j : ℤ) = i then (n.choose j : R)*D^j else 0 := by
    rw [mul_comm,natX,one_pow,mul_one,mul_pow,T_pow,mul_one,← map_pow,shiftX,constX]
    split_ifs <;> first | omega | ring
  simp_rw [h]
  by_cases e : 0 ≤ i
  · rw [if_pos e]
    simp_rw [show ∀ j : ℕ, (j : ℤ) = i ↔ j = i.toNat by intro; omega]
    rw [sum_ite_eq']; split
    · ring
    · rename_i hn; simp only [mem_range] at hn
      simp [Nat.choose_eq_zero_of_lt (show n < i.toNat by omega)]
  · rw [if_neg e,sum_eq_zero (fun j _ ↦ if_neg (by omega)),mul_zero]

lemma charLaurent [CharP R p] : CharP (L R) p :=
  ⟨fun n ↦ by
    rw [← CharP.cast_eq_zero_iff R p n, ← map_natCast (C : R →+* L R)]
    exact ⟨fun h ↦ by simpa only [constX,ite_true,map_zero] using congrArg (atX 0) h,
      fun h ↦ by rw [h,map_zero]⟩⟩

lemma frobDil [Fact p.Prime] [CharP S p] (g : R →+* S) (φ : R →+* R)
    (h : ∀ x, g (φ x) = g x ^ p) (f : L R) :
    red g (dil p φ f) = red g f ^ p := by
  have : CharP (L S) p := charLaurent
  induction f using LaurentPolynomial.induction_on' with
  | add _ _ a b => rw [map_add,map_add,map_add,add_pow_char,a,b]
  | C_mul_T i a =>
    rw [map_mul,dilT,dilC,map_mul,redC,redT,map_mul,redC,redT,mul_pow,T_pow,h,map_pow]

lemma firstOrder (x y : R) (s : (x-y)^2 = 0) (l : ℕ) (h : 0 < l)
    (v : 2*(l : R)+1 = 0) : 2*x^l = (3*y-x)*y^(l-1) := by
  have e := Polynomial.eval_add_of_sq_eq_zero (Polynomial.X^l : Polynomial R) y (x-y) s
  rw [add_sub_cancel,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.derivative_X_pow,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X] at e
  have w : y^l = y*y^(l-1) := by rw [← pow_succ', Nat.sub_add_cancel h]
  linear_combination 2*e + (x-y)*y^(l-1)*v + 2*w

end Pilot
end

noncomputable section
namespace Pilot
open LaurentPolynomial
variable {R S : Type} [CommRing R] [CommRing S] {p m l : ℕ}
abbrev Series (R : Type) [CommRing R] := L (Plane R)
def family (U D : Plane R) : Series R := C U*(T 1*C D+1)
def line (x y : Plane R) : Series R := C x+T 1*C y

lemma regroup (hp : 0 < p) (m : ℕ) (F G H : Series R)
    (e : ∀ j : ℤ, cut hp (atX (m+p*j) F) = atX j H) (i : ℤ) :
    ct (atX (m+p*i) (F*dil p (rise p) G)) = ct (atX i (H*G)) := by
  induction G using LaurentPolynomial.induction_on' with
  | add _ _ a b => simp only [map_add,mul_add,a,b]
  | C_mul_T j a =>
    rw [map_mul (dil _ _),dilC,dilT,mul_comm F,mul_comm H,mul_assoc,mul_assoc,scalarX,
      scalarX,shiftX,shiftX,mul_comm (rise p a),pairing hp,
      show (m : ℤ)+p*i-p*j = m+p*(i-j) by ring,e,mul_comm]

def block0 (hp : 0 < p) (m : ℕ) (U D : Plane R) :=
  ((p+m).choose m : Plane R)*cut hp (U^(p+m)*D^m)
def block1 (hp : 0 < p) (m : ℕ) (U D : Plane R) := cut hp ((U*D)^(p+m))
def base (hp : 0 < p) (m : ℕ) (U D : Plane R) := cut hp ((U*D)^m)
def low (hp : 0 < p) (m : ℕ) (U D : Plane R) :=
  3*base hp m U D*U - block0 hp m U D
def high (hp : 0 < p) (m : ℕ) (U D : Plane R) :=
  3*base hp m U D*(U*D) - block1 hp m U D

lemma lineAt (x y : Plane R) (j : ℤ) :
    atX j (line x y) = (if j = 0 then x else 0)+(if j = 1 then y else 0) := by
  rw [line,map_add,shiftX,constX,constX]; simp [sub_eq_zero]

lemma far (pm : p = 2*m+1) (U D : Plane R) (n : ℕ) (hn : n ≤ p+m)
    (j : ℤ) (e : j ≠ 0) (f : j ≠ 1 ∨ n ≤ m) :
    atX (m+p*j) (family U D^n) = 0 := by
  rw [family,coeffFamily]
  split
  · have v : n < ((m : ℤ)+p*j).toNat := by
      have h : 0 < j := by
        by_contra! hj
        nlinarith [mul_nonneg (show (0 : ℤ) ≤ p by omega) (show 0 ≤ -j-1 by omega)]
      rcases f with f|f
      · have : (p : ℤ)*2 ≤ p*j := by gcongr; omega
        omega
      · have : (p : ℤ)*1 ≤ p*j := by gcongr; omega
        omega
    rw [Nat.choose_eq_zero_of_lt v,Nat.cast_zero,zero_mul,zero_mul]
  · rfl

lemma getBase (hp : 0 < p) (pm : p = 2*m+1) (U D : Plane R) (j : ℤ) :
    cut hp (atX (m+p*j) (family U D^m)) = atX j (C (base hp m U D)) := by
  by_cases e : j = 0
  · subst j; rw [family,coeffFamily]; simp [base,mul_pow]
  rw [far pm _ _ _ (by omega) j e (.inr le_rfl),cutZero,constX,if_neg e]

lemma getBlocks (hp : 0 < p) (pm : p = 2*m+1) (U D : Plane R) (j : ℤ) :
    cut hp (atX (m+p*j) (family U D^(p+m))) =
      atX j (line (block0 hp m U D) (block1 hp m U D)) := by
  rw [lineAt]
  by_cases e : j = 0
  · subst j
    have r := cutSc hp ((p+m).choose m : R) (U^(p+m)*D^m)
    simp only [map_natCast] at r
    rw [family,coeffFamily]; simp [block0,mul_assoc,r]
  by_cases f : j = 1
  · subst j
    rw [family,coeffFamily,mul_one, add_comm (m : ℤ), ← Int.natCast_add]
    rw [if_pos (Int.natCast_nonneg _),Int.toNat_natCast,Nat.choose_self,Nat.cast_one,one_mul]
    simp [block1,mul_pow]
  rw [far pm _ _ _ le_rfl j e (.inl f),cutZero,if_neg e,if_neg f,add_zero]

def NilKer (g : R →+* S) := ∀ a b, g a = 0 → g b = 0 → a*b = 0

lemma nilRed {g : R →+* S} (h : NilKer g) : NilKer (red g) :=
  fun _ _ a b ↦ squareKernel g h a b

lemma map_ofNat_mul {M N : Type} [CommRing M] [CommRing N] (f : M →+ N)
    (n : ℕ) [n.AtLeastTwo] (x : M) : f (ofNat(n)*x) = ofNat(n)*f x := by
  change f ((n : M)*x) = (n : N)*f x
  simpa only [nsmul_eq_mul] using (map_nsmul f n x)

theorem finiteC1 [Fact p.Prime] [CharP S p] (hp : 0 < p) (pm : p = 2*m+1)
    (g : R →+* S) (nil : NilKer g) (fr : ∀ r, g r = g r^p)
    (hl : 0 < l) (v : 2*(l : R)+1 = 0) (U D : Plane R) (i : ℤ) :
    2*ct (atX (m+p*i) (family U D^(m+p*l))) =
      ct (atX i (line (low hp m U D) (high hp m U D)*family U D^(l-1))) := by
  let A := family U D
  let K := dil p (rise p) A
  let φ := red (red (red g))
  have : CharP (L S) p := charLaurent
  have : CharP (Plane S) p := charLaurent
  have e : φ (A^p-K) = 0 := by
    rw [map_sub,map_pow,sub_eq_zero]
    exact (frobDil (red (red g)) (rise p)
      (frobDil (red g) (dil p (RingHom.id R)) (frobDil g (RingHom.id R) fr)) A).symm
  have sq : (A^p-K)^2 = 0 := by
    rw [pow_two]; exact nilRed (nilRed (nilRed nil)) _ _ e e
  have v' : 2*(l : Series R)+1 = 0 := by
    simpa only [map_add,map_mul,map_ofNat,map_natCast,map_one,map_zero] using
      congrArg ((C : Plane R →+* Series R).comp sc) v
  have eq : 2*A^(m+p*l) = 3*(A^m*K^l)-A^(p+m)*K^(l-1) := by
    rw [pow_add,pow_mul,pow_add]
    rw [show K^l = K*K^(l-1) by rw [← pow_succ',Nat.sub_add_cancel hl]]
    linear_combination A^m*firstOrder (A^p) K sq l hl v'
  have b := regroup hp m (A^m) (A^l) _ (getBase hp pm U D) i
  have c := regroup hp m (A^(p+m)) (A^(l-1)) _ (getBlocks hp pm U D) i
  rw [map_pow (dil _ _)] at b c
  have form : line (low hp m U D) (high hp m U D)*A^(l-1) =
      3*(C (base hp m U D)*A^l)-line (block0 hp m U D) (block1 hp m U D)*A^(l-1) := by
    have h : A^l = A*A^(l-1) := by rw [← pow_succ',Nat.sub_add_cancel hl]
    rw [h]; unfold low high line A family
    simp only [map_sub,map_mul,map_ofNat]; ring
  change 2*ct (atX _ (A^(m+p*l))) = ct (atX i (line _ _*A^(l-1)))
  rw [form,← map_ofNat_mul ct 2,← map_ofNat_mul _ 2,eq]
  simp only [map_sub,map_ofNat_mul _ 3]
  rw [b,c]

end Pilot
end

noncomputable section
namespace Pilot
open LaurentPolynomial Finset
variable {R : Type} [CommRing R] {p l B : ℕ}

inductive Col (inf : Bool) (r : ℕ) : Plane R → Prop
  | plus {x y} : Col inf r x → Col inf r y → Col inf r (x+y)
  | scale (c : R) {x} : Col inf r x → Col inf r (sc c*x)
  | one : Col inf r 1
  | w (h : 1 ≤ r) : Col inf r (if inf then mon 1 0 else zm 1 0)
  | sq (h : 2 ≤ r) : Col inf r (if inf then mon 2 0 else zm 2 0)
  | v (h : 2 ≤ r) : Col inf r (if inf then mon 0 1 else zm 0 1)
  | inv (h : 1 ≤ r) (e : inf = true) : Col inf r (mon (-1) 0)
  | iv (h : 2 ≤ r) (e : inf = true) : Col inf r (mon (-1) 1)

def value (inf : Bool) (x : Plane R) : R :=
  7*ct x+(if inf then 4 else -38)*atX 1 (atX 0 x)+
    (if inf then 0 else 94)*atX 2 (atX 0 x)+24*atX 0 (atX 1 x)

def pairRow (U D : Plane R) (l : ℕ) (d : Bool) (i : ℕ) (x : Plane R) : R :=
  let n := if d then i-1 else i
  if d && i == 0 then 0 else
    ((-4 : R)^i*((l-1).choose n : R))*ct (U^(l-1)*(x*D^n))

def dot (U D : Plane R) (l : ℕ) (d : Bool) (x : Plane R) : R :=
  ∑ i ∈ range 9, (rowWeight i : R)*(-4)^(8-i)*pairRow U D l d i x

lemma dotAdd (U D : Plane R) (l : ℕ) (d : Bool) (x y : Plane R) :
    dot U D l d (x+y) = dot U D l d x+dot U D l d y := by
  unfold dot; rw [← sum_add_distrib]; apply sum_congr rfl; intro i _
  simp only [pairRow,add_mul,mul_add,map_add]; split <;> ring

lemma dotSc (U D : Plane R) (l : ℕ) (d : Bool) (c : R) (x : Plane R) :
    dot U D l d (sc c*x) = c*dot U D l d x := by
  unfold dot; rw [mul_sum]; apply sum_congr rfl; intro i _
  simp only [pairRow,mul_assoc,mul_left_comm (U^(l-1)) (sc c),ctC]; split <;> ring

lemma dotI (acc : Accurate p B l) (z : (p : R)^2 = 0) (u : IsUnit (2 : R))
    (hb : 20 ≤ B) (d : Bool) (a : ℤ) (b : ℕ) (ab : a+b ≤ 2) :
    dot unitInf quad l d (mon a b : Plane R) = (weighted d a b : R) := by
  unfold dot weighted
  rw [Int.cast_sum]
  apply sum_congr rfl; intro i hi
  simp only [mem_range] at hi
  let n := if d then i-1 else i
  have hn : n ≤ i := by unfold n; split <;> omega
  by_cases test : (d && i == 0) = true
  · simp [pairRow,entry,test]
  · simp only [pairRow,entry,if_neg test]
    have e : (-4 : R)^i*((l-1).choose n : R) = (-4 : R)^(i-n)*jet n := by
      rw [← lowerPrecision acc n (by omega) (by omega) (by have := acc.1; omega) z u,
        ← mul_assoc,← pow_add,Nat.sub_add_cancel hn]
    rw [e, readJet acc z u (by omega) n a b (by omega)]
    push_cast; ring

lemma dotZ (acc : Accurate p B l) (z : (p : R)^2 = 0) (u : IsUnit (2 : R))
    (hb : 20 ≤ B) (d : Bool) (a b : ℕ) (ab : a+b ≤ 2) :
    dot 1 orig l d (zm a b : Plane R) =
      dot unitInf quad l d (mon a b : Plane R) - 4*dot unitInf quad l d (mon (a-1) b) := by
  have eq : unitInf*(mon a b : Plane R) = mon a b + sc (-4 : R)*mon (a-1) b := by
    unfold mon unitInf sc
    rw [show (a : ℤ)-1 = -1+a by omega,T_add,map_mul,RingHom.comp_apply,map_neg,
      map_ofNat,map_sub,map_one,map_mul,map_ofNat,map_neg,map_ofNat]; ring
  rw [show ∀ x y : R, x-4*y=x+(-4)*y by intros; ring,← dotSc,← dotAdd,← eq]
  unfold dot; apply sum_congr rfl; intro i hi
  simp only [mem_range] at hi
  let n := if d then i-1 else i
  have hn : n ≤ i := by unfold n; split <;> omega
  simp only [pairRow,one_pow,one_mul,mul_assoc,← mul_assoc (unitInf^(l-1)) unitInf,
    ← pow_succ,Nat.sub_add_cancel (show 1 ≤ l by have := acc.1; omega)]
  rw [transferMoment acc z u n a b (by omega)]

lemma valueAdd (inf : Bool) (x y : Plane R) :
    value inf (x+y) = value inf x+value inf y := by unfold value; simp only [map_add]; ring
lemma valueSc (inf : Bool) (c : R) (x : Plane R) :
    value inf (sc c*x) = c*value inf x := by
  unfold value; rw [ctC]; simp only [sc,RingHom.comp_apply,scalarX]; ring

lemma coeffT (i j : ℤ) : atX i (T j : L R) = if j = i then 1 else 0 := T_apply _ _

lemma valI :
    value true (mon (-1) 0 : Plane R) = 0 ∧ value true (mon 0 0 : Plane R) = 7 ∧
    value true (mon 1 0 : Plane R) = 4 ∧ value true (mon 2 0 : Plane R) = 0 ∧
    value true (mon (-1) 1 : Plane R) = 0 ∧ value true (mon 0 1 : Plane R) = 24 := by
  norm_num [value,ct,mon,vi,crossV,scalarX,coeffT,constX,oneX,T_zero, -T_mul]

lemma valZ :
    value false (zm 0 0 : Plane R) = 7 ∧ value false (zm 1 0 : Plane R) = -24 ∧
    value false (zm 2 0 : Plane R) = -16 ∧ value false (zm 0 1 : Plane R) = 24 := by
  have h (a : ℕ) : value false (zm a 0 : Plane R) =
      7*(Nat.centralBinom a : R)-38*↑((2*a).choose (a+1))+94*↑((2*a).choose (a+2)) := by
    have e (i : ℕ) : atX i ((wz : L R)^a) = ↑((2*a).choose (a+i)) := by
      rw [wpower,shiftX,binAt,show (i : ℤ)- -↑a = ↑(a+i) by omega,
        if_pos (by omega),Int.toNat_natCast]
    have f : (zm a 0 : Plane R) = C (wz^a) := by rw [zm,pow_zero,mul_one,map_pow]
    rw [f,value,ct,AddMonoidHom.comp_apply,constX,if_pos rfl,constX,if_neg (show (1 : ℤ) ≠ 0 by decide),
      map_zero,wCT,show (1 : ℤ) = ↑(1 : ℕ) by rfl,e,show (2 : ℤ) = ↑(2 : ℕ) by rfl,e]
    norm_num; ring
  rw [h,h,h]
  have j (i : ℤ) : atX i (vz : Plane R) =
      (1+T 1)*(if (1 : ℤ) = i then 1 else 0)+(1+T (-1))*(if (-1 : ℤ) = i then 1 else 0) := by
    rw [vz,crossV,map_add,scalarX,scalarX,coeffT,coeffT]
  rw [zm,pow_zero,one_mul,pow_one,value,ct,AddMonoidHom.comp_apply,j,j]
  norm_num [Nat.centralBinom,Nat.choose,coeffT,oneX]

end Pilot
end

noncomputable section
namespace Pilot
open LaurentPolynomial Finset
variable {R : Type} [CommRing R] {p l B : ℕ}

def Uof (inf : Bool) : Plane R := if inf then unitInf else 1
def Dof (inf : Bool) : Plane R := if inf then quad else orig

set_option maxHeartbeats 1200000 in
theorem nineRows (acc : Accurate p B l) (z : (p : R)^2 = 0) (u : IsUnit (2 : R))
    (hb : 20 ≤ B) (d inf : Bool) (x : Plane R) (hx : Col inf (if d then 2 else 1) x) :
    dot (Uof inf) (Dof inf) l d x = if d then (denom : R)*value inf x else 0 := by
  obtain ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8⟩ := nine
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := valI (R := R)
  obtain ⟨f0,f1,f2,f3⟩ := valZ (R := R)
  have zi := dotI acc z u hb
  have zz := dotZ acc z u hb
  induction hx with
  | plus _ _ a b => rw [dotAdd,a,b,valueAdd]; split <;> ring
  | scale c _ h => rw [dotSc,h,valueSc]; split <;> ring
  | one =>
    cases inf
    · rw [show (1 : Plane R) = zm 0 0 by simp [zm]]
      cases d <;> norm_num [Uof,Dof,zz,zi,f0,c0,c1,c3,c4]
    · rw [show (1 : Plane R) = mon 0 0 by simp [mon,T_zero]]
      cases d <;> norm_num [Uof,Dof,zi,v1,c1,c4]
  | w | sq | v | inv | iv =>
    cases inf <;> cases d <;> simp_all only [Bool.false_eq_true,ite_false,ite_true,
      Nat.not_succ_le_self,Uof,Dof]
    all_goals
      norm_num [zz,zi,c0,c1,c2,c3,c4,c5,c6,c7,c8,v0,v1,v2,v3,v4,v5,f0,f1,f2,f3]
      <;> ring

def row (U D : Plane R) (l : ℕ) (i : ℕ) (x y : Plane R) :=
  (-4 : R)^i * ct (atX i (line x y * family U D^(l-1)))

lemma rowSplit (U D : Plane R) (l i : ℕ) (x y : Plane R) :
    row U D l i x y = pairRow U D l false i x + pairRow U D l true i y := by
  have aux (x : Plane R) (n : ℕ) :
      ct (x*((((l-1).choose n : Plane R)*U^(l-1))*D^n)) =
        ((l-1).choose n : R)*ct (U^(l-1)*(x*D^n)) := by
    rw [← ctNat]; congr 1; ring
  rw [row,line,add_mul,mul_assoc (T 1),map_add,scalarX,shiftX,scalarX,map_add,
    family,coeffFamily,coeffFamily,if_pos (Int.natCast_nonneg _),Int.toNat_natCast,aux]
  cases i with
  | zero => simp [pairRow]
  | succ i =>
    rw [if_pos (by omega),show ((↑(i+1) : ℤ)-1).toNat = i by omega,aux]
    simp [pairRow]; ring

lemma evaluateRows (acc : Accurate p B l) (z : (p : R)^2 = 0) (u : IsUnit (2 : R))
    (hb : 20 ≤ B) (inf : Bool) (x y : Plane R) (hx : Col inf 1 x) (hy : Col inf 2 y) :
    (∑ i ∈ range 9, (rowWeight i : R)*(-4)^(8-i)*row (Uof inf) (Dof inf) l i x y) =
      denom * value inf y := by
  simp_rw [rowSplit,mul_add,sum_add_distrib]
  change dot _ _ _ false _ + dot _ _ _ true _ = _
  rw [nineRows acc z u hb false inf x hx,nineRows acc z u hb true inf y hy]
  simp

end Pilot
end

noncomputable section
namespace Pilot
open LaurentPolynomial
variable {R : Type} [CommRing R] {p m r : ℕ} {o : Bool} {x y : Plane R}

lemma Col.zero : Col o r (0 : Plane R) := by simpa using
  (Col.scale (inf := o) (r := r) (0 : R) Col.one)
lemma Col.sub (u : Col o r x) (v : Col o r y) : Col o r (x-y) := by
  have w := v.scale (-1)
  have h : sc (-1 : R)*y = -y := by rw [map_neg,map_one]; ring
  rw [h] at w
  rw [sub_eq_add_neg]; exact u.plus w
lemma Col.num (n : ℕ) [n.AtLeastTwo] (u : Col o r x) : Col o r (ofNat(n)*x) := by
  simpa only [map_ofNat] using u.scale (ofNat(n) : R)

lemma cutSub (hp : 0 < p) (x y : Plane R) : cut hp (x-y) = cut hp x-cut hp y := by
  apply extPlane; intro i j; simp only [cutAt,map_sub]
lemma cutNum (hp : 0 < p) (n : ℕ) [n.AtLeastTwo] (x : Plane R) :
    cut hp (ofNat(n)*x) = ofNat(n)*cut hp x := by
  simpa only [map_ofNat] using cutSc hp (ofNat(n) : R) x

def alpha (o : Bool) : L R := if o then 1 else 1+T 1
def beta (o : Bool) : L R := if o then T 1 else 1+T (-1)
def coord (o : Bool) : L R := alpha o*beta o
def offset (o : Bool) (a s : ℕ) : L R := coord o^a*T (-(s : ℤ))
def wave (j : ℕ) (A B : L R) : Plane R := C (A^j)*T j+C (B^j)*T (-(j : ℤ))
def band (o : Bool) (a s j : ℕ) : Plane R := C (offset o a s)*wave j (alpha o) (beta o)

lemma nextWave (j : ℕ) (A B : L R) :
    wave (j+1) A B * crossV A B = wave (j+2) A B+C (A*B)*wave j A B := by
  unfold wave crossV
  simp only [add_mul,mul_add,mul_mul_mul_comm (C _) (T _) (C _) (T _),← T_add,← map_mul]
  push_cast
  rw [show -(↑j+1 : ℤ)+1 = -↑j by ring,show (j : ℤ)+1+ -1 = j by ring,
    show -(↑j+1 : ℤ)+ -1 = -(↑j+2) by ring,show (j : ℤ)+1+1=j+2 by ring]
  simp only [map_mul,map_pow]; ring

lemma bandStep (o : Bool) (a s j : ℕ) :
    (band o a s j : Plane R)*Dof o =
      band o (a+2) s j-2*band o (a+1) s j+
        2*(if j = 0 then 2*band o a s 1 else band o a s (j+1)+band o (a+1) s (j-1)) := by
  have e : (Dof o : Plane R) = C (coord o)^2-2*C (coord o)+2*crossV (alpha o) (beta o) := by
    cases o <;> simp [Dof,orig,quad,vz,vi,coord,alpha,beta,wz]
  rw [e]
  unfold band offset
  cases j with
  | zero =>
    have f : wave 1 (alpha o) (beta o) = (crossV (alpha o) (beta o) : Plane R) := by
      simp [wave,crossV]
    rw [if_pos rfl,f]
    simp only [wave,pow_zero,Int.natCast_zero,neg_zero,T_zero,map_one,map_mul,map_pow]
    ring
  | succ j =>
    rw [if_neg (by omega),Nat.add_sub_cancel]
    have t := nextWave j (alpha o : L R) (beta o)
    change _ = _ + C (coord o)*_ at t
    simp only [map_mul,map_pow]
    linear_combination 2*C (coord o)^a*C (T (-(s : ℤ)))*t

def Ready (p r : ℕ) (o : Bool) (a s j : ℕ) :=
  j < 2*p ∧ a+2*j < (r+1)*p ∧ s < 2*p ∧ (o = false → s = 0) ∧ (r = 0 → s < p)

lemma fromBands (hp : 0 < p) (o : Bool) (r : ℕ)
    (bands : ∀ a s j, Ready p r o a s j → Col o r (cut hp (band o a s j : Plane R)))
    (u : IsUnit (2 : R)) (n t : ℕ) (nt : n < 2*p) (ht : 2*t < (r+1)*p)
    (tj : t < 2*p) (rr : r = 0 → n < p) :
    Col o r (cut hp ((Uof o : Plane R)^n*Dof o^t)) := by
  have core (a s j k : ℕ) (ha : a+2*j+2*k < (r+1)*p) (hj : j+k < 2*p)
      (hs : s ≤ n) (hz : o = false → s = 0) :
      Col o r (cut hp ((band o a s j : Plane R)*Dof o^k)) := by
    induction k generalizing a j with
    | zero =>
      rw [pow_zero,mul_one]; apply bands
      exact ⟨by omega,by omega,by omega,hz,by intro; specialize rr ‹_›; omega⟩
    | succ k ih =>
      rw [pow_succ',← mul_assoc,bandStep,add_mul,sub_mul,mul_assoc (2 : Plane R),
        mul_assoc (2 : Plane R),cutAdd,cutSub,
        cutNum hp 2,cutNum hp 2]
      apply Col.plus
      · exact Col.sub (ih _ _ (by omega) (by omega)) (Col.num 2 (ih _ _ (by omega) (by omega)))
      apply Col.num 2
      split
      · rw [mul_assoc,cutNum hp 2]; exact Col.num 2 (ih _ _ (by omega) (by omega))
      · rw [add_mul,cutAdd]; exact Col.plus (ih _ _ (by omega) (by omega))
          (ih _ _ (by omega) (by omega))
  have s0 (s : ℕ) (hs : s ≤ n) (hz : o = false → s = 0) :
      Col o r (cut hp (C (T (-(s : ℤ)))*Dof o^t : Plane R)) := by
    obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp u
    have e := (core 0 s 0 t (by omega) (by omega) hs hz).scale v
    rw [← cutSc] at e
    have eq : sc v * (band o 0 s 0*Dof o^t) = C (T (-(s : ℤ)))*Dof o^t := by
      have a : 2*sc v = 1 := by simpa only [map_mul,map_ofNat,map_one] using congrArg sc hv
      simp only [band,offset,wave,pow_zero,one_mul,Int.natCast_zero,neg_zero,T_zero,map_one]
      linear_combination C (T (-(s : ℤ)))*Dof o^t * a
    rwa [eq] at e
  cases o with
  | false => simpa [Uof,T_zero] using s0 0 (by omega) (by simp)
  | true =>
    have aux (k s : ℕ) (h : s+k ≤ n) : Col true r
        (cut hp (C (T (-(s : ℤ)))*(unitInf^k*quad^t) : Plane R)) := by
      induction k generalizing s with
      | zero => simpa [Dof] using s0 s (by omega) (by simp)
      | succ k ih =>
        have e : C (T (-(s : ℤ)))*(unitInf^(k+1)*quad^t) =
            C (T (-(s : ℤ)))*(unitInf^k*quad^t) -
            4*(C (T (-((s+1 : ℕ) : ℤ)))*(unitInf^k*quad^t) : Plane R) := by
          rw [Int.natCast_add,Int.natCast_one,neg_add,T_add,map_mul,pow_succ]
          unfold unitInf; rw [map_sub,map_mul,map_ofNat,map_one]; ring
        rw [e,cutSub,cutNum hp 4]
        exact Col.sub (ih _ (by omega)) (Col.num 4 (ih _ (by omega)))
    simpa [T_zero,Uof,Dof] using aux n 0 (by omega)

end Pilot
end

noncomputable section
namespace Pilot
open LaurentPolynomial
variable {R : Type} [CommRing R] {p r a s j : ℕ}

lemma monoCut (hp : 0 < p) (x : L R) (k : ℤ) :
    cut hp (C x*T (p*k)) = C (selectX p hp x)*T k := by
  apply extX; intro i
  rw [cutX,scalarX,scalarX,coeffT,coeffT]
  by_cases e : k = i
  · subst k; simp
  · rw [if_neg e,if_neg (fun h ↦ e (mul_left_cancel₀ (by omega) h)),mul_zero,mul_zero]
    apply extX; intro n; rw [select_at,map_zero,map_zero]

lemma noWave (hp : 0 < p) (x : L R) (k : ℤ) (e : ∀ i : ℤ, k ≠ p*i) :
    cut hp (C x*T k) = 0 := by
  apply extPlane; intro i j
  rw [cutAt,scalarX,coeffT,if_neg (e j),mul_zero,map_zero,map_zero,map_zero]

lemma offGrid (hp : 0 < p) (o : Bool) (a s : ℕ) (hj : j < 2*p) (h0 : j ≠ 0) (h1 : j ≠ p) :
    cut hp (band o a s j : Plane R) = 0 := by
  have w (i : ℤ) : (j : ℤ) ≠ p*i := by
    rcases le_or_gt i 0 with h|h
    · have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg p) h; omega
    by_cases hi : i = 1
    · rw [hi,mul_one]; omega
    have : (p : ℤ)*2 ≤ p*i := by gcongr; omega
    omega
  rw [band,wave,mul_add,← mul_assoc,← mul_assoc,← map_mul,← map_mul,cutAdd,
    noWave hp _ _ w,noWave hp _ _ (fun i h ↦ w (-i) (by rw [mul_neg,← h,neg_neg])),zero_add]

lemma bandZero (hp : 0 < p) (o : Bool) (a s : ℕ) :
    cut hp (band o a s 0 : Plane R) = 2*C (selectX p hp (offset o a s)) := by
  have h := monoCut hp (offset o a s : L R) 0
  simp only [mul_zero,T_zero,mul_one] at h
  simp only [band,wave,pow_zero,Int.natCast_zero,neg_zero,T_zero,map_one,mul_one,
    mul_add,cutAdd,h,two_mul]

lemma bandP (hp : 0 < p) (o : Bool) (a s : ℕ) :
    cut hp (band o a s p : Plane R) =
      crossV (selectX p hp (offset o a s*alpha o^p))
        (selectX p hp (offset o a s*beta o^p)) := by
  rw [band,wave,mul_add,← mul_assoc,← mul_assoc,← map_mul,← map_mul,cutAdd,
    show -(p : ℤ) = p*(-1 : ℤ) by ring,monoCut]
  simpa only [mul_one,crossV] using congrArg
    (fun x : Plane R ↦ x + C (selectX p hp (offset o a s*beta o^p))*T (-1))
      (monoCut hp (offset o a s*alpha o^p : L R) 1)

lemma latticeT (hp : 0 < p) (a : ℤ) :
    selectX p hp (T a : L R) =
      if (p : ℤ) ∣ a then T (a/p) else 0 := by
  apply extX; intro i
  rw [select_at,coeffT]
  by_cases h : (p : ℤ) ∣ a
  · rw [if_pos h]
    obtain ⟨b,rfl⟩ := h
    rw [Int.mul_ediv_cancel_left _ (by omega),coeffT]
    simp [mul_right_inj' (show (p : ℤ) ≠ 0 by omega)]
  · rw [if_neg h,if_neg (fun w ↦ h ⟨i,w⟩),map_zero]

lemma boundsI (hp : 0 < p) (hr : r ≤ 2) (h : Ready p r true a s j)
    (i : ℤ) (e : (a : ℤ)-s = p*i) :
    (-1 ≤ i ∧ i ≤ r ∧ (r = 0 → i = 0)) ∧ (j = p → r = 2 ∧ i ≤ 0) := by
  obtain ⟨_,h1,h2,_,h3⟩ := h
  have d : -1 ≤ i := by
    by_contra! hi; have : (p : ℤ)*i ≤ p*(-2 : ℤ) := by gcongr; omega
    omega
  have t : i ≤ r := by
    by_contra! hi; have : ((r : ℤ)+1)*p ≤ i*p := by gcongr; omega
    have w : (a : ℤ)+2*j < (r+1 : ℤ)*p := by exact_mod_cast h1
    nlinarith
  refine ⟨⟨d,t,fun w ↦ ?_⟩,fun w ↦ ?_⟩
  · specialize h3 w; subst r
    by_contra ne
    have : i = -1 := by omega
    rw [this,mul_neg_one] at e; omega
  · subst j
    interval_cases r <;> simp at h1 ⊢
    all_goals first | omega | (by_contra! hi; have : (p : ℤ)*1 ≤ p*i := by gcongr; omega
                               omega)

lemma infBand (hp : 0 < p) (hr : r ≤ 2) (a s j : ℕ) (h : Ready p r true a s j) :
    Col true r (cut hp (band true a s j : Plane R)) := by
  have f : (offset true a s : L R) = T ((a : ℤ)-s) := by
    simp only [offset,coord,alpha,beta,ite_true,one_mul,T_pow,mul_one,T_sub]
  by_cases j0 : j = 0
  · subst j
    rw [bandZero,f,latticeT]
    apply Col.num 2
    split
    · rename_i w; obtain ⟨i,e⟩ := w
      obtain ⟨⟨d,t,v⟩,_⟩ := boundsI hp hr h i e
      rw [e,Int.mul_ediv_cancel_left _ (by omega)]
      have b : i ≤ 2 := by omega
      interval_cases i
      · simpa [mon] using (Col.inv (R := R) (r := r) (by omega) rfl)
      · simpa [T_zero] using (Col.one (R := R) (inf := true) (r := r))
      · simpa [mon] using (Col.w (R := R) (inf := true) (r := r) (by omega))
      · simpa [mon] using (Col.sq (R := R) (inf := true) (r := r) (by omega))
    · rw [map_zero]; exact Col.zero
  by_cases jp : j = p
  · subst j
    rw [bandP,f]
    simp only [alpha,beta,ite_true,one_pow,mul_one,T_pow,← T_add,latticeT]
    by_cases w : (p : ℤ) ∣ (a : ℤ)-s
    · obtain ⟨i,e⟩ := w
      obtain ⟨⟨d,_,_⟩,w⟩ := boundsI hp hr h i e
      obtain ⟨rt,t⟩ := w rfl
      rw [e,show (p : ℤ)*i+p = p*(i+1) by ring,
        if_pos (dvd_mul_right _ _),if_pos (dvd_mul_right _ _),
        Int.mul_ediv_cancel_left _ (by omega),Int.mul_ediv_cancel_left _ (by omega)]
      have l : crossV (T i) (T (i+1)) = (mon i 1 : Plane R) := by
        rw [mon,vi,crossV,crossV,T_add,map_mul,map_one,pow_one]; ring
      rw [l]; interval_cases i
      · exact Col.iv (by omega) rfl
      · exact Col.v (by omega)
    · rw [if_neg w,if_neg (fun e ↦ w ((dvd_add_left (dvd_refl _)).mp e))]
      simpa [crossV] using (Col.zero (R := R) (o := true) (r := r))
  rw [offGrid hp _ _ _ h.1 j0 jp]; exact Col.zero

end Pilot
end

noncomputable section
namespace Pilot
open LaurentPolynomial
variable {R : Type} [CommRing R] {p r a : ℕ}

def symZ (i : ℤ) : L R := T i + T (-i)

lemma symOne (h : 1 ≤ r) : Col false r (C (symZ 1) : Plane R) := by
  have t : (T 1 : L R)*T (-1) = 1 := by rw [← T_add]; norm_num [T_zero]
  have e : (C (symZ 1) : Plane R) = zm 1 0 - 2*1 := by
    simp only [symZ,zm,pow_one,pow_zero,mul_one,wz,map_add,map_mul,map_one]
    have f := congrArg (C : L R →+* Plane R) t
    rw [map_mul,map_one] at f; linear_combination -f
  rw [e]; exact Col.sub (Col.w h) (Col.num 2 Col.one)

lemma symTwo (h : 2 ≤ r) : Col false r (C (symZ 2) : Plane R) := by
  have t : (T 1 : L R)*T (-1) = 1 := by rw [← T_add]; norm_num [T_zero]
  have q : (wz : L R) = 2+T 1+T (-1) := by unfold wz; linear_combination t
  have e : (C (symZ 2) : Plane R) = zm 2 0 - 4*C (symZ 1) - 6*1 := by
    rw [symZ,symZ,zm,pow_zero,mul_one, q,
      show (T 2 : L R) = T 1*T 1 by rw [← T_add]; norm_num,
      show (T (-2) : L R) = T (-1)*T (-1) by rw [← T_add]; norm_num]
    simp only [map_add,map_ofNat,map_mul]
    have f := congrArg (C : L R →+* Plane R) t
    rw [map_mul,map_one] at f; linear_combination -2*f
  rw [e]; exact Col.sub (Col.sub (Col.sq h) (Col.num 4 (symOne (by omega)))) (Col.num 6 Col.one)

lemma symSpan (hr : r ≤ 2) (f : L R)
    (sym : ∀ i, atX (-i) f = atX i f) (bd : ∀ i : ℤ, r < i → atX i f = 0) :
    Col false r (C f) := by
  have e : f = C (atX 0 f)+C (atX 1 f)*symZ 1+C (atX 2 f)*symZ 2 := by
    apply extX; intro i
    simp only [map_add,scalarX,symZ,coeffT,constX]
    by_cases hi : -2 ≤ i ∧ i ≤ 2
    · obtain ⟨_,_⟩ := hi
      interval_cases i <;> norm_num [sym]
    · have t : atX i f = 0 := by
        rcases lt_or_ge i 0 with h|h
        · rw [← sym i,bd _ (by omega)]
        · apply bd; omega
      rw [t]; split_ifs <;> first | omega | ring
  have b : Col false r (C (C (atX 0 f))) := by
    simpa only [mul_one,sc,RingHom.comp_apply] using (Col.scale (inf := false) (r := r) (atX 0 f) Col.one)
  rw [e,map_add,map_add,map_mul,map_mul]
  apply Col.plus
  · apply Col.plus b
    by_cases w : 1 ≤ r
    · exact Col.scale _ (symOne w)
    rw [bd 1 (by omega),map_zero,map_zero,zero_mul]; exact Col.zero
  by_cases w : 2 ≤ r
  · exact Col.scale _ (symTwo w)
  rw [bd 2 (by omega),map_zero,map_zero,zero_mul]; exact Col.zero

lemma winv (a : ℕ) : invert (wz^a : L R) = wz^a := by
  unfold wz; simp [mul_comm]

lemma origZero (hp : 0 < p) (hr : r ≤ 2) (ha : a < (r+1)*p) :
    Col false r (cut hp (band false a 0 0 : Plane R)) := by
  have f : (offset false a 0 : L R) = wz^a := by simp [offset,coord,alpha,beta,wz,T_zero]
  rw [bandZero,f]; apply Col.num 2; apply symSpan hr
  · intro i; rw [select_at,select_at,mul_neg]
    change (wz^a : L R).coeff _ = (wz^a).coeff _
    rw [← invert_apply,winv]
  · intro i hi
    have v : (a : ℤ) < p*i := by
      have t : (r+1 : ℤ)*p ≤ i*p := by gcongr; omega
      have u : (a : ℤ) < (r+1 : ℤ)*p := by exact_mod_cast ha
      nlinarith
    rw [select_at,wpower,shiftX,binAt,if_pos (by omega),
      Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]

lemma origPos (hp : 0 < p) (ha : a < p) :
    let t := ((2*a+p).choose a : R)
    selectX p hp ((wz : L R)^a*(1+T 1)^p) = C t*(1+T 1) := by
  intro t
  rw [wpower,mul_assoc,add_comm (1 : L R),← pow_add]
  apply extX; intro i
  rw [select_at,shiftX,binAt,scalarX,map_add,oneX,coeffT]
  by_cases e : i = 0
  · subst i; simp [t]
  by_cases b : i = 1
  · subst i; rw [mul_one,show (p : ℤ)- -↑a = ↑(p+a) by omega,if_pos (by omega),
      Int.toNat_natCast,show p+a = 2*a+p-a by omega,Nat.choose_symm (by omega)]
    simp [t]
  rw [if_neg e,if_neg (Ne.symm b),add_zero,mul_zero]
  rcases le_or_gt i 0 with h|h
  · have : (p : ℤ)*i ≤ p*(-1 : ℤ) := by gcongr; omega
    rw [if_neg (by omega)]
  · have : (p : ℤ)*2 ≤ p*i := by gcongr; omega
    rw [if_pos (by omega),Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]

lemma origBand (hp : 0 < p) (hr : r ≤ 2) (a s j : ℕ) (h : Ready p r false a s j) :
    Col false r (cut hp (band false a s j : Plane R)) := by
  obtain ⟨hj,h,_,w,_⟩ := h
  specialize w rfl; subst s
  by_cases z : j = 0
  · subst j; apply origZero hp hr; omega
  by_cases e : j = p
  · subst j
    have d : r = 2 := by interval_cases r <;> simp at h ⊢; omega
    subst r
    have ha : a < p := by omega
    have t := origPos (R := R) hp ha
    have q := congrArg (invert (R := R)) t
    have eq (f : L R) : invert (selectX p hp f) = selectX p hp (invert f) := by
      apply LaurentPolynomial.ext; intro i
      rw [invert_apply]; change atX (↑p * -i) f = atX (↑p*i) (invert f)
      rw [mul_neg]; exact (invert_apply _ _).symm
    rw [eq,map_mul,winv,map_pow,map_add,map_one,invert_T,map_mul,invert_C,
      map_add,map_one,invert_T] at q
    have f : (offset false a 0 : L R) = wz^a := by simp [offset,coord,alpha,beta,wz,T_zero]
    rw [bandP,f]; simp only [alpha,beta,Bool.false_eq_true,ite_false]
    rw [t,q]
    have l (x : R) : crossV (C x*(1+T 1)) (C x*(1+T (-1))) = sc x*zm 0 1 := by
      simp only [crossV,zm,vz,pow_zero,one_mul,pow_one,map_mul,sc,RingHom.comp_apply]; ring
    rw [l]; exact Col.scale _ (Col.v le_rfl)
  rw [offGrid hp _ _ _ hj z e]; exact Col.zero

end Pilot
end

noncomputable section
namespace Pilot
open LaurentPolynomial
variable {R : Type} [CommRing R] {p m : ℕ}

lemma closure (hp : 0 < p) (u : IsUnit (2 : R)) (o : Bool) (r : ℕ) (hr : r ≤ 2)
    (n t : ℕ) (nt : n < 2*p) (ht : 2*t < (r+1)*p) (tj : t < 2*p) (rr : r = 0 → n < p) :
    Col o r (cut hp ((Uof o : Plane R)^n*Dof o^t)) := by
  apply fromBands hp o r _ u n t nt ht tj rr
  cases o
  · exact origBand hp hr
  · exact infBand hp hr

lemma onlyCT (o : Bool) (x : Plane R) (e : Col o 0 x) : x = sc (ct x) := by
  induction e with
  | plus _ _ a b => rw [map_add,map_add,← a,← b]
  | scale c _ h => rw [ctC,map_mul,← h]
  | one =>
    have t : ct (1 : Plane R) = 1 := by simp [ct]
    rw [t,map_one]
  | w | sq | v | inv | iv => omega

lemma baseCT (hp : 0 < p) (pm : p = 2*m+1) (u : IsUnit (2 : R)) (o : Bool) :
    base hp m (Uof o : Plane R) (Dof o) = sc (ct ((Uof o*Dof o)^m : Plane R)) := by
  have h := closure hp u o 0 (by decide) m m (by omega) (by omega) (by omega) (by omega)
  rw [← mul_pow] at h
  have e (x : Plane R) : ct (cut hp x) = ct x := by
    simpa only [ct,AddMonoidHom.comp_apply,mul_zero] using (cutAt hp x 0 0)
  exact (onlyCT o _ h).trans (congrArg sc (e _))

lemma colU (o : Bool) : Col o 1 (Uof o : Plane R) := by
  cases o with
  | false => exact Col.one
  | true =>
    have e : (Uof true : Plane R) = 1-4*mon (-1) 0 := by
      simp only [Uof,ite_true,unitInf,mon,pow_zero,mul_one,map_sub,map_one,map_mul,map_ofNat]
    rw [e]; exact Col.sub Col.one (Col.num 4 (Col.inv le_rfl rfl))

lemma colP (o : Bool) : Col o 2 (Uof o*Dof o : Plane R) := by
  cases o with
  | false =>
    have e : (Uof false*Dof false : Plane R) = zm 2 0-2*zm 1 0+2*zm 0 1 := by
      simp [Uof,Dof,zm,orig]
    rw [e]
    exact Col.plus (Col.sub (Col.sq le_rfl) (Col.num 2 (Col.w (by decide))))
      (Col.num 2 (Col.v le_rfl))
  | true =>
    have e : (Uof true*Dof true : Plane R) =
        mon 2 0-6*mon 1 0+8*1+2*mon 0 1-8*mon (-1) 1 := by
      change unitInf*quad = _
      have t : (C (T (-1))*C (T 1) : Plane R) = 1 := by
        rw [← map_mul,← T_add]; norm_num [T_zero]
      unfold unitInf quad mon
      rw [map_sub,map_mul,map_one,map_ofNat,
        show (T 2 : L R) = T 1*T 1 by rw [← T_add]; norm_num,map_mul,T_zero,map_one]
      linear_combination (8-4*C (T 1))*t
    rw [e]
    exact Col.sub (Col.plus (Col.plus (Col.sub (Col.sq le_rfl)
      (Col.num 6 (Col.w (by decide)))) (Col.num 8 Col.one))
      (Col.num 2 (Col.v le_rfl))) (Col.num 8 (Col.iv le_rfl rfl))

lemma fullSpan (hp : 0 < p) (pm : p = 2*m+1) (u : IsUnit (2 : R)) (o : Bool) :
    Col o 1 (low hp m (Uof o : Plane R) (Dof o)) ∧
    Col o 2 (high hp m (Uof o : Plane R) (Dof o)) := by
  have x := closure hp u o 1 (by decide) (p+m) m (by omega) (by omega) (by omega) (by omega)
  have y := closure hp u o 2 (by decide) (p+m) (p+m) (by omega) (by omega)
    (by omega) (by omega)
  rw [← mul_pow] at y
  unfold low high block0 block1
  rw [baseCT hp pm u]
  have num (x : R) : 3*sc x = sc (3*x) := by rw [map_mul,map_ofNat]
  rw [num]
  exact ⟨Col.sub (Col.scale _ (colU o)) (by simpa using x.scale ((p+m).choose m : R)),
    Col.sub (Col.scale _ (colP o)) y⟩

def correction (hp : 0 < p) (m : ℕ) (v : R) (f : Plane R) :=
  sc v*(3*sc (ct (f^m))*f-cut hp (f^(p+m)))

lemma specialization (hp : 0 < p) (pm : p = 2*m+1) (u : IsUnit (2 : R)) (o : Bool) (v : R) :
    correction hp m v (Uof o*Dof o) = sc v*high hp m (Uof o) (Dof o) := by
  rw [correction,high,block1,baseCT hp pm u]

end Pilot
end

noncomputable section
namespace Pilot
open LaurentPolynomial Finset
variable {R S : Type} [CommRing R] [CommRing S] {p m l B : ℕ}

lemma halfIndex (a : Accurate p B l) (hb : 0 < B) (z : (p : R)^2 = 0)
    (u : IsUnit (2 : R)) : 2*(l : R)+1 = 0 := by
  have v := factorialPrecision a 1 hb z u
  norm_num [Nat.centralBinom] at v
  apply u.mul_left_cancel; linear_combination -v

lemma pairFinite (a : Accurate p B l) (z : (p : R)^2 = 0) (u : IsUnit (2 : R))
    (j : ℕ) (hj : 2*j ≤ B) :
    ct (atX j ((family 1 orig : Series R)^l)) =
    ct (atX j ((family unitInf quad : Series R)^l)) := by
  have e := transferMoment a z u j 0 0 (by omega)
  simp only [zm,mon,pow_zero,Int.natCast_zero,T_zero,map_one,one_mul] at e
  rw [family,family,coeffFamily,coeffFamily,if_pos (by omega),if_pos (by omega),
    Int.toNat_natCast,one_pow,mul_one,mul_assoc,ctNat,ctNat,e]

theorem weightedTransfer [Fact p.Prime] [CharP S p] (hp : 0 < p) (pm : p = 2*m+1)
    (g : R →+* S) (nil : NilKer g) (fr : ∀ r, g r = g r^p)
    (z : (p : R)^2 = 0) (u : IsUnit (2 : R)) (ud : IsUnit (denom : R)) :
    value true (high hp m unitInf quad : Plane R) =
      value false (high hp m 1 orig : Plane R) := by
  let B := 20*p
  have hb : 20 ≤ B := by unfold B; omega
  obtain ⟨l,a⟩ := largeTop (show Odd p from ⟨m,pm⟩) B
  have hl : 0 < l := by have := a.1; omega
  have v := halfIndex a (by omega) z u
  have w (o : Bool) := evaluateRows a z u hb o _ _
    (fullSpan hp pm u o).1 (fullSpan hp pm u o).2
  apply ud.mul_left_cancel
  change (denom : R)*value true (high hp m (Uof true) (Dof true)) =
    (denom : R)*value false (high hp m (Uof false) (Dof false))
  rw [← w true,← w false]
  apply sum_congr rfl
  intro i hi
  simp only [mem_range] at hi
  have h : 2*(m+p*i) ≤ B := by
    unfold B; have : p*i ≤ p*8 := by gcongr; omega
    omega
  have q := pairFinite (a.grow pm) z u (m+p*i) h
  rw [Int.natCast_add,Int.natCast_mul] at q
  unfold row
  rw [← finiteC1 hp pm g nil fr hl v,← finiteC1 hp pm g nil fr hl v]
  change _ * (_ * (2*ct (atX _ (family unitInf quad^_)))) =
    _ * (_ * (2*ct (atX _ (family 1 orig^_))))
  rw [q]

lemma nilMod [Fact p.Prime] (g : ZMod (p^2) →+* ZMod p) : NilKer g := by
  intro x y hx hy
  have h (t : ZMod (p^2)) (ht : g t = 0) : p ∣ t.val := by
    rw [← ZMod.natCast_eq_zero_iff,← map_natCast g,ZMod.natCast_zmod_val,ht]
  have e : p^2 ∣ x.val*y.val := by
    exact dvd_trans (dvd_of_eq (pow_two p)) (Nat.mul_dvd_mul (h x hx) (h y hy))
  simpa using (ZMod.natCast_eq_zero_iff _ _).mpr e

lemma unitWeight [Fact p.Prime] (h : 17 ≤ p) : IsUnit (denom : ZMod (p^2)) := by
  have e : denom = ((29729700*4^8 : ℕ) : ℤ) := by norm_num [denom]
  rw [e,Int.cast_natCast,ZMod.isUnit_iff_coprime]
  have cp := (Fact.out (p := p.Prime)).coprime_factorial_of_lt (show 16 < p by omega)
  exact (cp.symm.pow_left 4).of_dvd_left
    (show 29729700*4^8 ∣ (Nat.factorial 16)^4 by decide) |>.pow_right 2

theorem infinity [Fact p.Prime] (h : 17 ≤ p) (pm : p = 2*m+1)
    (v s : ZMod (p^2)) (hv : 2*v = 1)
    (original : value false (correction (by omega : 0 < p) m v orig) = 80*s) :
    value true (correction (by omega : 0 < p) m v polyP) = 80*s := by
  have hp : 0 < p := by omega
  let g := ZMod.castHom (show p ∣ p^2 by exact dvd_pow_self p (by decide)) (ZMod p)
  have z : (p : ZMod (p^2))^2 = 0 := by rw [← Nat.cast_pow,ZMod.natCast_self]
  have u := isUnit_iff_exists_inv.mpr (show ∃ x, 2*x = (1 : ZMod (p^2)) from ⟨v,hv⟩)
  have e := weightedTransfer hp pm g (nilMod g) (fun r ↦ (ZMod.pow_card (g r)).symm)
    z u (unitWeight h)
  have left := specialization hp pm u false v
  have right := specialization hp pm u true v
  simp only [Uof,Dof,Bool.false_eq_true,ite_false,ite_true,one_mul] at left right
  rw [polyP,right,valueSc,e,← valueSc,← left,original]

end Pilot
end

noncomputable section
namespace Pilot
open LaurentPolynomial
variable {R S : Type} [CommRing R] [CommRing S] {p m : ℕ}

set_option maxHeartbeats 800000 in
lemma cutPull (hp : 0 < p) (x y : Plane R) :
    cut hp (x*rise p y) = cut hp x*y := by
  have h (t : Plane R) : ct (cut hp (x*rise p y)*t) = ct (cut hp x*y*t) := by
    calc
      _ = ct (x*rise p y*rise p t) := (pairing hp _ t).symm
      _ = ct (x*rise p (y*t)) := by rw [map_mul (rise p),mul_assoc]
      _ = _ := by rw [pairing hp x (y*t),mul_assoc]
  apply extPlane; intro i j
  have w (F : Plane R) : ct (F*(C (T (-i))*T (-j))) = atX i (atX j F) := by
    rw [mul_comm,mul_assoc,ct,AddMonoidHom.comp_apply,scalarX,shiftX,shiftX,zero_sub,
      zero_sub,neg_neg,neg_neg]
  exact (w (cut hp (x*rise p y))).symm.trans ((h (C (T (-i))*T (-j))).trans (w (cut hp x*y)))

lemma cutRed (hp : 0 < p) (g : R →+* S) (x : Plane R) :
    red (red g) (cut hp x) = cut hp (red (red g) x) := by
  apply extPlane; intro i j; simp only [cutAt,redX]

lemma cutResidual [Fact p.Prime] [CharP S p] (hp : 0 < p) (g : R →+* S)
    (fr : ∀ r, g r = g r^p) (m : ℕ) (x : Plane R) (baseEq : cut hp (x^m) = sc (ct (x^m))) :
    red (red g) (sc (ct (x^m))*x-cut hp (x^(p+m))) = 0 := by
  have : CharP (L S) p := charLaurent
  have e := frobDil (red g) (dil p (RingHom.id R)) (frobDil g (RingHom.id R) fr) x
  have f : red (red g) (x^(p+m)) = red (red g) (x^m*rise p x) := by
    rw [pow_add,mul_comm,map_mul,map_mul, map_pow _ x p]; rw [← e]
  rw [map_sub,cutRed,f,← cutRed,cutPull,baseEq,sub_self]

lemma scaleAlgebra (t x y : R) (e : (t-1)^2 = 0) (h : (t-1)*(x-y) = 0) :
    3*t*x-t^3*y = 3*x-y := by
  linear_combination 3*h-(t+2)*y*e

theorem squareScale [Fact p.Prime] (hp : 0 < p) (pm : p = 2*m+1)
    (u : IsUnit (2 : ZMod (p^2))) (o : Bool) (v a : ZMod (p^2)) (ha : IsUnit a) :
    let x := (Uof o*Dof o : Plane (ZMod (p^2)))
    correction hp m v (sc (a^2)*x) = sc (a^2)*correction hp m v x := by
  intro x
  let g := ZMod.castHom (show p ∣ p^2 from dvd_pow_self p (by decide)) (ZMod p)
  let t := sc ((a^2)^m)
  let φ := red (red g)
  have w : g ((a^2)^m) = 1 := by
    rw [map_pow,map_pow,← pow_mul,show 2*m = p-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one (ha.map g).ne_zero
  have e : φ (t-1) = 0 := by
    simp only [φ,t,sc,RingHom.comp_apply,map_sub,map_one,redC,w,sub_self]
  have n := nilRed (nilRed (nilMod g))
  have d := cutResidual hp g (fun r ↦ (ZMod.pow_card (g r)).symm) m x (baseCT hp pm u o)
  have l := scaleAlgebra t (sc (ct (x^m))*x) (cut hp (x^(p+m)))
    (by rw [pow_two (t-1)]; exact n _ _ e e) (n _ _ e d)
  have h : (a^2)^(p+m) = a^2*((a^2)^m)^3 := by
    rw [← pow_mul (a^2) m 3,← pow_succ' (a^2) (m*3),show m*3+1 = p+m by omega]
  unfold correction
  rw [mul_pow (sc (a^2)) x m,mul_pow (sc (a^2)) x (p+m),← map_pow sc,← map_pow sc,
    ctC,map_mul sc,cutSc,h,map_mul sc,map_pow sc _ 3]
  unfold t at l; linear_combination sc v*sc (a^2)*l

end Pilot
end

noncomputable section
namespace Pilot
open LaurentPolynomial
variable {R : Type} [CommRing R] {p : ℕ}

/-- The sign tracks z=q versus w=1/q. All inputs are finite Laurent polynomials. -/
def orient (inf : Bool) (f : L R) := if inf then invert f else f
def shifted (inf : Bool) (F : Series R) (j : ℕ) (v : ℤ) :=
  qShift j (orient inf (atX v (atX j F)))

lemma shiftedCut (hp : 0 < p) (inf : Bool) (F : Series R) (j : ℕ) (i v : ℤ) :
    atX ((if inf then -(p : ℤ)*i else p*i)+3*j) (shifted inf F j (p*v)) =
      atX i (atX v (cut hp (atX j F))) := by
  rw [shifted,qShift,shiftX,add_sub_cancel_right,cutAt]
  cases inf
  · rfl
  · simp only [orient,ite_true,neg_mul]
    exact (invert_apply _ _).trans (by rw [neg_neg]; rfl)

lemma shiftedCT (inf : Bool) (F : Series R) (M j : ℕ) (h : j ≤ M) :
    3*j < 3*M+1 ∧ atX (3*(j : ℤ)) (shifted inf F j 0) = ct (atX j F) := by
  refine ⟨by omega,?_⟩
  rw [shifted,qShift,shiftX,sub_self]
  cases inf
  · rfl
  · simp only [orient,ite_true]
    exact (invert_apply _ _).trans (by rw [neg_zero]; rfl)

lemma shiftProduct (a b : ℕ) (x y : L R) :
    qShift a x*qShift b y = qShift (a+b) (x*y) := by
  rw [qShift,qShift,qShift,Int.natCast_add,mul_add,T_add]; ring

lemma shiftStar (p j : ℕ) (x : L R) :
    dil p (RingHom.id R) (qShift j x) = qShift (p*j) (dil p (RingHom.id R) x) := by
  rw [qShift,qShift,map_mul (dil _ _),dilT,Int.natCast_mul,mul_left_comm (p : ℤ) 3]

end Pilot
end

noncomputable section
namespace RP
open Polynomial
variable {k : Type} [Field k]

abbrev RF (k : Type) [Field k] := RatFunc k
abbrev emb : k[X] →+* RF k := algebraMap k[X] (RF k)
abbrev K : k →+* RF k := RatFunc.C
abbrev Z : RF k := RatFunc.X

theorem derivative_zero_of_dvd {P : k[X]} (h : P ∣ P.derivative) :
    P.derivative = 0 := by
  by_contra hn
  have hdeg : P.natDegree ≠ 0 := fun hz ↦ hn (derivative_of_natDegree_zero hz)
  exact (not_le_of_gt (natDegree_derivative_lt hdeg)) (natDegree_le_of_dvd h hn)

/-- For a coprime pair the cleared quotient-rule equation forces both derivatives to vanish. -/
theorem derivatives_zero_of_cross {P D : k[X]} (hc : IsCoprime P D)
    (h : P.derivative * D - P * D.derivative = 0) :
    P.derivative = 0 ∧ D.derivative = 0 := by
  have he := sub_eq_zero.mp h
  have hp : P ∣ D * P.derivative := by
    rw [mul_comm, he]
    exact dvd_mul_right _ _
  have hd : D ∣ P * D.derivative := by
    rw [← he]
    exact dvd_mul_left _ _
  exact ⟨derivative_zero_of_dvd (hc.dvd_of_dvd_mul_left hp),
    derivative_zero_of_dvd (hc.symm.dvd_of_dvd_mul_left hd)⟩

/-- The rational derivative given by the quotient rule on Mathlib's canonical reduced fraction. -/
noncomputable def dr (z : RatFunc k) : RatFunc k :=
  emb (z.num.derivative * z.denom - z.num * z.denom.derivative) / (emb z.denom)^2

/-- The quotient rule gives the same derivative on every polynomial representative. -/
theorem dr_div (P D : k[X]) (hD : D ≠ 0) :
    dr (emb P / emb D) = emb (P.derivative * D - P * D.derivative) / (emb D)^2 := by
  let z := emb P / emb D
  have he : z.num * D = P * z.denom := (RatFunc.num_mul_eq_mul_denom_iff hD).mpr rfl
  have hdvd : z.denom ∣ z.num * D := by rw [he]; exact dvd_mul_left _ _
  obtain ⟨s, hs⟩ := (RatFunc.isCoprime_num_denom z).symm.dvd_of_dvd_mul_left hdvd
  have hP : P = z.num * s := by
    apply mul_right_cancel₀ (RatFunc.denom_ne_zero z)
    calc
      P * z.denom = z.num * D := he.symm
      _ = z.num * s * z.denom := by rw [hs]; ring
  have hsn : s ≠ 0 := fun hz ↦ hD (by rw [hs, hz, mul_zero])
  have hnum : (z.num * s).derivative * (z.denom * s) -
      (z.num * s) * (z.denom * s).derivative =
        (z.num.derivative * z.denom - z.num * z.denom.derivative) * s^2 := by
    simp only [derivative_mul]
    ring
  change dr z = _
  rw [hP, hs, hnum, map_mul, map_pow, map_mul, mul_pow,
    mul_div_mul_right _ _ (pow_ne_zero _ (RatFunc.algebraMap_ne_zero hsn))]
  rfl

/-- Vanishing of the rational derivative is equivalent to the cleared polynomial equation. -/
theorem dr_eq_zero_iff (z : RatFunc k) :
    dr z = 0 ↔ z.num.derivative * z.denom - z.num * z.denom.derivative = 0 := by
  have hn : (emb z.denom)^2 ≠ 0 := pow_ne_zero _ (RatFunc.algebraMap_ne_zero z.denom_ne_zero)
  rw [dr, div_eq_zero_iff, or_iff_left hn, ← map_zero emb,
    (RatFunc.algebraMap_injective k).eq_iff]

theorem derivative_add (x y : (RF k)) : dr (x + y) = dr x + dr y := by
  induction x using RatFunc.induction_on with
  | _ P D hD =>
    induction y using RatFunc.induction_on with
    | _ L E hE =>
      have hD' := RatFunc.algebraMap_ne_zero hD
      have hE' := RatFunc.algebraMap_ne_zero hE
      have he : emb P / emb D + emb L / emb E = emb (P * E + D * L) / emb (D * E) := by
        simpa only [map_add, map_mul] using div_add_div (emb P) (emb L) hD' hE'
      rw [he, dr_div _ _ (mul_ne_zero hD hE), dr_div _ _ hD,
        dr_div _ _ hE]
      simp only [Polynomial.derivative_mul, map_add, map_sub, map_mul]
      field_simp [hD', hE']
      ring

theorem derivative_mul (x y : (RF k)) :
    dr (x * y) = dr x * y + x * dr y := by
  induction x using RatFunc.induction_on with
  | _ P D hD =>
    induction y using RatFunc.induction_on with
    | _ L E hE =>
      have hD' := RatFunc.algebraMap_ne_zero hD
      have hE' := RatFunc.algebraMap_ne_zero hE
      have he : (emb P / emb D) * (emb L / emb E) = emb (P * L) / emb (D * E) := by
        simp only [map_mul, div_mul_div_comm]
      rw [he, dr_div _ _ (mul_ne_zero hD hE), dr_div _ _ hD,
        dr_div _ _ hE]
      simp only [Polynomial.derivative_mul, map_add, map_sub, map_mul]
      field_simp [hD', hE']
      ring

theorem derivative_polynomial (P : k[X]) : dr (emb P) = emb P.derivative := by
  simpa using dr_div P 1 one_ne_zero

@[simp]
theorem derivative_const (a : k) : dr (K a) = 0 := by
  simpa using derivative_polynomial (C a)

@[simp]
theorem derivative_X : dr (Z : RF k) = 1 := by
  simpa using derivative_polynomial (X : k[X])

@[simp]
theorem derivative_zero : dr (0 : (RF k)) = 0 := by
  simpa only [map_zero] using derivative_const (0 : k)

@[simp]
theorem derivative_one : dr (1 : (RF k)) = 0 := by
  simpa only [map_one] using derivative_const (1 : k)

theorem derivative_inv {x : (RF k)} (hx : x ≠ 0) :
    dr x⁻¹ = -dr x / x^2 := by
  have he := derivative_mul x⁻¹ x
  rw [inv_mul_cancel₀ hx, derivative_one] at he
  field_simp [hx] at he ⊢
  linear_combination -he

theorem derivative_div (x : (RF k)) {y : (RF k)} (hy : y ≠ 0) :
    dr (x / y) = (dr x * y - x * dr y) / y^2 := by
  rw [div_eq_mul_inv, derivative_mul, derivative_inv hy]
  field_simp [hy]
  ring


end RP
end

noncomputable section
namespace RP
open Polynomial
variable {k : Type} [Field k] {K : Type} [Field K]

/-- The coefficients of a quadratic form in descending order. -/
structure Triple (R : Type) where
  quadratic : R
  linear : R
  constant : R

/-- The coefficient triple has at least one nonzero entry. -/
def Triple.Nonzero {R : Type} [Zero R] (t : Triple R) : Prop :=
  ¬ (t.quadratic = 0 ∧ t.linear = 0 ∧ t.constant = 0)

/-- All simultaneous divisors of the entries are units. -/
def Triple.Primitive {R : Type} [CommMonoid R] (t : Triple R) : Prop :=
  ∀ q, q ∣ t.quadratic → q ∣ t.linear → q ∣ t.constant → IsUnit q

/-- Coefficients of the product of the forms with entries `(D,-P)` and `(V,-U)`. -/
def factors {R : Type} [CommRing R] (P D U V : R) : Triple R :=
  ⟨D * V, -(P * V + U * D), P * U⟩

/-- Max-degree height of a polynomial pair. -/
def height {k : Type} [Semiring k] (P D : k[X]) : ℕ :=
  max P.natDegree D.natDegree

/-- Maximum degree of the three coefficient polynomials. -/
def Triple.maxDegree {k : Type} [Semiring k] (t : Triple k[X]) : ℕ :=
  max t.quadratic.natDegree (max t.linear.natDegree t.constant.natDegree)

/-- The product of the linear forms has a nonzero coefficient. -/
theorem factors_nonzero {P D U V : K} (hPD : P ≠ 0 ∨ D ≠ 0)
    (hUV : U ≠ 0 ∨ V ≠ 0) : (factors P D U V).Nonzero := by
  rintro ⟨h0, h1, h2⟩
  change D * V = 0 at h0
  rcases mul_eq_zero.mp h0 with hD | hV
  · have hP := hPD.resolve_right (not_not_intro hD)
    have hV : V = 0 := by simpa [factors, hD, hP] using h1
    have hU := hUV.resolve_right (not_not_intro hV)
    simp [factors, hP, hU] at h2
  · have hU := hUV.resolve_right (not_not_intro hV)
    have hD : D = 0 := by simpa [factors, hV, hU] using h1
    have hP := hPD.resolve_right (not_not_intro hD)
    simp [factors, hP, hU] at h2

theorem primitive_of_field_images {t : Triple k[X]}
    (h : ∀ {K : Type} [Field K] (φ : k[X] →+* K),
      (Triple.mk (φ t.quadratic) (φ t.linear) (φ t.constant)).Nonzero) :
    t.Primitive := by
  intro q h0 h1 h2
  by_contra hq
  obtain ⟨p, -, hp, hpq⟩ := q.exists_monic_irreducible_factor hq
  let I : Ideal k[X] := Ideal.span {p}
  have : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp
  let : Field (k[X] ⧸ I) := Ideal.Quotient.field I
  exact h (Ideal.Quotient.mk I)
    ⟨(Ideal.Quotient.eq_zero_iff_dvd p _).2 (hpq.trans h0),
      (Ideal.Quotient.eq_zero_iff_dvd p _).2 (hpq.trans h1),
      (Ideal.Quotient.eq_zero_iff_dvd p _).2 (hpq.trans h2)⟩

/-- The product of the two coprime linear forms gives a primitive triple. -/
theorem factors_primitive {P D U V : k[X]} (hPD : IsCoprime P D) (hUV : IsCoprime U V) :
    (factors P D U V).Primitive := by
  apply primitive_of_field_images
  intro K _ φ
  simpa only [factors, Triple.Nonzero, map_mul, map_add, map_neg] using
    factors_nonzero ((hPD.map φ).ne_zero_or_ne_zero) ((hUV.map φ).ne_zero_or_ne_zero)

/-- A bound and the coefficient at that bound, which can be zero. -/
def Top (p : k[X]) (n : ℕ) (c : k) : Prop :=
  p.natDegree ≤ n ∧ p.coeff n = c

theorem Top.mul {p q : k[X]} {m n : ℕ} {c d : k} (hp : Top p m c)
    (hq : Top q n d) : Top (p * q) (m + n) (c * d) :=
  ⟨natDegree_mul_le_of_le hp.1 hq.1,
    (coeff_mul_add_eq_of_natDegree_le hp.1 hq.1).trans (congrArg₂ (· * ·) hp.2 hq.2)⟩

theorem Top.add {p q : k[X]} {n : ℕ} {c d : k} (hp : Top p n c)
    (hq : Top q n d) : Top (p + q) n (c + d) :=
  ⟨natDegree_add_le_of_degree_le hp.1 hq.1,
    (coeff_add p q n).trans (congrArg₂ (· + ·) hp.2 hq.2)⟩

theorem Top.neg {p : k[X]} {n : ℕ} {c : k} (hp : Top p n c) :
    Top (-p) n (-c) :=
  ⟨natDegree_neg_le_of_le hp.1, (coeff_neg p n).trans (congrArg Neg.neg hp.2)⟩

theorem Top.sub {p q : k[X]} {n : ℕ} {c d : k} (hp : Top p n c)
    (hq : Top q n d) : Top (p - q) n (c - d) := by
  simpa only [sub_eq_add_neg] using hp.add hq.neg

theorem Top.sq {p : k[X]} {n : ℕ} {c : k} (hp : Top p n c) :
    Top (p^2) (n + n) (c^2) := by
  simpa only [pow_two] using hp.mul hp

theorem Top.C (c : k) : Top (Polynomial.C c) 0 c := by
  simp [Top]

theorem Top.ofPairLeft (P D : k[X]) : Top P (height P D) (P.coeff (height P D)) :=
  ⟨le_max_left .., rfl⟩

theorem Top.ofPairRight (P D : k[X]) : Top D (height P D) (D.coeff (height P D)) :=
  ⟨le_max_right .., rfl⟩

theorem lead_pair_nonzero {P D : k[X]} (h : P ≠ 0 ∨ D ≠ 0) :
    P.coeff (height P D) ≠ 0 ∨ D.coeff (height P D) ≠ 0 := by
  by_cases hP : P = 0
  · right
    simpa [height, hP] using leadingCoeff_ne_zero.mpr (h.resolve_left (not_not_intro hP))
  by_cases hD : D = 0
  · left
    simpa [height, hD] using leadingCoeff_ne_zero.mpr hP
  rcases le_total P.natDegree D.natDegree with hle | hle
  · right
    simpa [height, max_eq_right hle] using leadingCoeff_ne_zero.mpr hD
  · left
    simpa [height, max_eq_left hle] using leadingCoeff_ne_zero.mpr hP

theorem maxDegree_eq_of_top {t : Triple k[X]} {s : Triple k} {n : ℕ}
    (h0 : Top t.quadratic n s.quadratic) (h1 : Top t.linear n s.linear)
    (h2 : Top t.constant n s.constant) (hn : s.Nonzero) : t.maxDegree = n := by
  have hle : t.maxDegree ≤ n := max_le h0.1 (max_le h1.1 h2.1)
  apply le_antisymm hle
  by_contra! hlt
  have hz (p : k[X]) (hp : p.natDegree ≤ t.maxDegree) : p.coeff n = 0 :=
    coeff_eq_zero_of_natDegree_lt (hp.trans_lt hlt)
  exact hn ⟨h0.2.symm.trans (hz _ (le_max_left ..)),
    h1.2.symm.trans (hz _ ((le_max_left ..).trans (le_max_right ..))),
    h2.2.symm.trans (hz _ ((le_max_right ..).trans (le_max_right ..)))⟩

/-- The factor triple has exact degree the sum of the input heights. -/
theorem factors_maxDegree {P D U V : k[X]} (hPD : P ≠ 0 ∨ D ≠ 0) (hUV : U ≠ 0 ∨ V ≠ 0) :
    (factors P D U V).maxDegree = height P D + height U V := by
  have hP := Top.ofPairLeft P D
  have hD := Top.ofPairRight P D
  have hU := Top.ofPairLeft U V
  have hV := Top.ofPairRight U V
  have hUD := hU.mul hD
  rw [add_comm (height U V) (height P D)] at hUD
  refine maxDegree_eq_of_top (hn := factors_nonzero (lead_pair_nonzero hPD)
    (lead_pair_nonzero hUV)) ?_ ?_ ?_
  · exact hD.mul hV
  · exact ((hP.mul hV).add hUD).neg
  · exact hP.mul hU

theorem natDegree_unit_mul {f : k[X]} (hf : IsUnit f) (p : k[X]) :
    (f * p).natDegree = p.natDegree := by
  by_cases hp : p = 0
  · simp [hp]
  rw [natDegree_mul hf.ne_zero hp, natDegree_eq_zero_of_isUnit hf, zero_add]

/-- Cleared coprime scalar proportionality preserves the degree of primitive triples. -/
theorem maxDegree_eq_of_proportional {s t : Triple k[X]} {f g : k[X]}
    (hs : s.Primitive) (ht : t.Primitive) (hfg : IsCoprime f g)
    (hq : f * s.quadratic = g * t.quadratic)
    (hl : f * s.linear = g * t.linear)
    (hc : f * s.constant = g * t.constant) : s.maxDegree = t.maxDegree := by
  have hg_dvd {x y : k[X]} (h : f * x = g * y) : g ∣ x :=
    hfg.symm.dvd_of_dvd_mul_left ⟨y, h⟩
  have hf_dvd {x y : k[X]} (h : f * x = g * y) : f ∣ y :=
    hfg.dvd_of_dvd_mul_left ⟨x, h.symm⟩
  have hg := hs g (hg_dvd hq) (hg_dvd hl) (hg_dvd hc)
  have hf := ht f (hf_dvd hq) (hf_dvd hl) (hf_dvd hc)
  have degree_eq {x y : k[X]} (h : f * x = g * y) : x.natDegree = y.natDegree := by
    simpa only [natDegree_unit_mul hf, natDegree_unit_mul hg] using congrArg natDegree h
  simp only [Triple.maxDegree, degree_eq hq, degree_eq hl, degree_eq hc]


end RP
end

noncomputable section
namespace RP
open Polynomial
open scoped Classical
variable {k E : Type} [Field k] [Field E]

def deg (f : RF k) := height f.num f.denom
def NC (f : RF k) := ¬∃ a, f = K a
def project (x y : E) : Option E := if y = 0 then none else some (x/y)
def axis (φ : k →+* E) (t : Option E) (n : ℕ) (P : k[X]) : E :=
  match t with
  | none => φ (P.coeff n)
  | some a => P.eval₂ φ a
def atP (φ : k →+* E) (t : Option E) (f : RF k) :=
  project (axis φ t (deg f) f.num) (axis φ t (deg f) f.denom)
def Pole (f : RF k) := f.denom.natDegree < f.num.natDegree

lemma projScale {x y a : E} (h : a ≠ 0) : project (a*x) (a*y) = project x y := by
  simp [project,h,mul_div_mul_left]


lemma projInf {x y : E} : project x y = none ↔ y = 0 := by simp [project]

lemma projFin {x y a : E} : project x y = some a ↔ y ≠ 0 ∧ x = a*y := by
  by_cases h : y = 0
  · simp [project,h]
  simp [project,h,div_eq_iff h]

lemma axisNZ (φ : k →+* E) (t : Option E) (f : RF k) :
    axis φ t (deg f) f.num ≠ 0 ∨ axis φ t (deg f) f.denom ≠ 0 := by
  cases t with
  | none =>
    simpa [axis,deg,map_eq_zero_iff _ φ.injective] using
      lead_pair_nonzero (P := f.num) (Or.inr f.denom_ne_zero)
  | some x => exact ((f.isCoprime_num_denom).map (eval₂RingHom φ x)).ne_zero_or_ne_zero

lemma poleIff (φ : k →+* E) (f : RF k) : atP φ none f = none ↔ Pole f := by
  simp only [atP,axis,project,deg,height,Pole]
  by_cases h : f.denom.natDegree < f.num.natDegree
  · simp [max_eq_left h.le,coeff_eq_zero_of_natDegree_lt h,h]
  · simp [max_eq_right (le_of_not_gt h),f.denom_ne_zero,h]

lemma poleNC {f : RF k} (h : Pole f) : NC f := by
  rintro ⟨a,rfl⟩; simp [Pole,K] at h

lemma degZero {f : RF k} (h : deg f = 0) : ∃ c, f = K c := by
  have a : f.num.natDegree = 0 := Nat.eq_zero_of_le_zero (h ▸ (le_max_left ..) :
    f.num.natDegree ≤ 0)
  have b : f.denom.natDegree = 0 := by unfold deg height at h; omega
  refine ⟨f.num.coeff 0/f.denom.coeff 0,?_⟩
  calc
    f = emb f.num/emb f.denom := f.num_div_denom.symm
    _ = _ := by rw [eq_C_of_natDegree_eq_zero a,eq_C_of_natDegree_eq_zero b,
      map_div₀,show ∀ x : k, emb (C x) = K x from RatFunc.algebraMap_C,RatFunc.algebraMap_C]; simp [K]

lemma notConst {f : RF k} (h : 0 < deg f) : NC f := by
  rintro ⟨a,rfl⟩; simp [deg,height,K] at h

lemma coordEq (f : RF k) : emb f.num = f*emb f.denom :=
  (div_eq_iff (RatFunc.algebraMap_ne_zero f.denom_ne_zero)).mp f.num_div_denom

lemma coordNZ (f : RF k) : emb f.denom ≠ 0 := RatFunc.algebraMap_ne_zero f.denom_ne_zero

def substR {g : RF k} (hg : NC g) : RF k →+* RF k :=
  IsFractionRing.lift (g := (aeval g : k[X] →ₐ[k] RF k).toRingHom)
    (transcendental_iff_injective.mp (g.transcendental_of_ne_C hg))

lemma subPoly {g : RF k} (h : NC g) (p : k[X]) :
    substR h (emb p) = aeval g p := IsFractionRing.lift_algebraMap _ _

@[simp] lemma subX {g : RF k} (h : NC g) : substR h Z = g := by
  simpa [emb,Z] using subPoly h X

@[simp] lemma subK {g : RF k} (h : NC g) (a : k) : substR h (K a) = K a := by
  simpa [emb,K] using subPoly h (C a)

lemma subNC {g f : RF k} (h : NC g) (a : NC f) : NC (substR h f) := by
  rintro ⟨c,e⟩; exact a ⟨c,(substR h).injective (e.trans (subK h c).symm)⟩

lemma drSub (x y : RF k) : dr (x-y) = dr x-dr y := by
  have t := derivative_add (x-y) y
  rw [sub_add_cancel] at t; exact eq_sub_of_add_eq t.symm

lemma drPow (x : RF k) (n : ℕ) :
    dr (x^(n+1)) = (n+1 : RF k)*x^n*dr x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ x (n+1),derivative_mul,ih,pow_succ]; push_cast; ring

lemma chain {g : RF k} (h : NC g) (f : RF k) :
    dr (substR h f) = substR h (dr f)*dr g := by
  have aux (p : k[X]) : dr (substR h (emb p)) = substR h (dr (emb p))*dr g := by
    induction p using Polynomial.induction_on with
    | C a => rw [show emb (C a) = K a from RatFunc.algebraMap_C _,subK,derivative_const,
        map_zero,zero_mul]
    | add p q a b => rw [map_add emb,map_add,derivative_add,a,b,derivative_add,map_add,add_mul]
    | monomial n a ih =>
      rw [pow_succ,← mul_assoc,map_mul emb,show emb X = Z from RatFunc.algebraMap_X,
        map_mul,subX,derivative_mul,ih,derivative_mul,derivative_X,map_add]
      simp only [map_mul,subX,map_one]; ring
  induction f using RatFunc.induction_on with
  | _ P D hD =>
    have hd : emb D ≠ 0 := RatFunc.algebraMap_ne_zero hD
    have hd' : substR h (emb D) ≠ 0 := (map_ne_zero_iff _ (substR h).injective).mpr hd
    rw [map_div₀,derivative_div _ hd',aux,aux,derivative_div _ hd,map_div₀,map_sub,
      map_mul,map_mul,map_pow]; ring

lemma constant [CharZero k] {f : RF k} (h : dr f = 0) : ∃ c, f = K c := by
  obtain ⟨a,b⟩ := derivatives_zero_of_cross f.isCoprime_num_denom ((dr_eq_zero_iff f).mp h)
  apply degZero; unfold deg height
  rw [eq_C_of_derivative_eq_zero a,eq_C_of_derivative_eq_zero b]; simp

end RP
end

noncomputable section
namespace RP
open Polynomial Finset
variable {k E : Type} [Field k] [Field E] {n m : ℕ}

lemma Top.strict {P : k[X]} (h : P.natDegree < n) : Top P n 0 :=
  ⟨h.le,coeff_eq_zero_of_natDegree_lt h⟩
lemma Top.exactDeg {P : k[X]} {a : k} (h : Top P n a) (ha : a ≠ 0) :
    P.natDegree = n := le_antisymm h.1 (le_of_not_gt fun v ↦
      ha (h.2.symm.trans (coeff_eq_zero_of_natDegree_lt v)))

lemma Top.power {P : k[X]} {a : k} (h : Top P n a) (j : ℕ) :
    Top (P^j) (n*j) (a^j) := by
  induction j with
  | zero => simp [Top]
  | succ j ih => rw [pow_succ,Nat.mul_succ,pow_succ]; exact ih.mul h

lemma unitScalar (P : k[X]) (h : IsUnit P) :
    ∃ a : k, a ≠ 0 ∧ P = C a := by
  have e := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit h)
  exact ⟨_,fun z ↦ h.ne_zero (e.trans (by rw [z,map_zero])),e⟩

lemma axisScale (φ : k →+* E) (t : Option E) (a : k) (P : k[X]) :
    axis φ t n (C a*P) = φ a * axis φ t n P := by
  cases t <;> simp [axis,coeff_C_mul,eval₂_mul]

structure Presents (f : RF k) (P Q : k[X]) (n : ℕ) : Prop where
  fraction : emb P = f*emb Q
  topP : P.natDegree ≤ n
  topQ : Q.natDegree ≤ n
  full : P.coeff n ≠ 0 ∨ Q.coeff n ≠ 0
  prim : ∀ {E : Type} [Field E] (φ : k[X] →+* E), φ P ≠ 0 ∨ φ Q ≠ 0

variable {P Q : k[X]} {f : RF k}

lemma Presents.scale (h : Presents f P Q n) :
    ∃ a : k, a ≠ 0 ∧ P = C a*f.num ∧ Q = C a*f.denom := by
  have e : f.num*Q = P*f.denom := by
    apply RatFunc.algebraMap_injective k
    change emb _ = emb _
    rw [map_mul,map_mul,coordEq,h.fraction]; ring
  obtain ⟨s,w⟩ := f.isCoprime_num_denom.symm.dvd_of_dvd_mul_left
    (show f.denom ∣ f.num*Q from ⟨P,e.trans (mul_comm _ _)⟩)
  have y : P = s*f.num := by
    apply mul_right_cancel₀ f.denom_ne_zero; rw [← e,w]; ring
  have b : (Triple.mk P Q (0 : k[X])).Primitive := by
    apply primitive_of_field_images
    intro E _ φ
    exact fun z ↦ (h.prim φ).elim (fun a ↦ a z.1) (fun a ↦ a z.2.1)
  obtain ⟨a,ha,hs⟩ := unitScalar s (b s ⟨_,y⟩ ⟨_,w.trans (mul_comm _ _)⟩ (dvd_zero _))
  exact ⟨a,ha,by rw [y,hs],by rw [w,hs,mul_comm]⟩

lemma Presents.degree (h : Presents f P Q n) : deg f = n := by
  obtain ⟨a,ha,u,v⟩ := h.scale
  have e : height P Q = n := by
    refine le_antisymm (max_le h.topP h.topQ) ?_
    rcases h.full with w|w
    · exact le_max_of_le_left (le_of_not_gt (fun z ↦ w (coeff_eq_zero_of_natDegree_lt z)))
    · exact le_max_of_le_right (le_of_not_gt (fun z ↦ w (coeff_eq_zero_of_natDegree_lt z)))
  simpa only [deg,height,u,v,natDegree_C_mul ha] using e

lemma Presents.read (h : Presents f P Q n) (φ : k →+* E) (t : Option E) :
    atP φ t f = project (axis φ t n P) (axis φ t n Q) := by
  obtain ⟨a,ha,u,v⟩ := h.scale
  rw [atP,← h.degree,u,v,axisScale,axisScale,projScale (map_ne_zero_iff φ φ.injective |>.mpr ha)]

lemma canonical (f : RF k) : Presents f f.num f.denom (deg f) :=
  ⟨coordEq f,le_max_left ..,le_max_right ..,lead_pair_nonzero (Or.inr f.denom_ne_zero),
    fun φ ↦ (f.isCoprime_num_denom.map φ).ne_zero_or_ne_zero⟩

def form {A : Type} [CommRing A] (φ : k →+* A) (P : k[X]) (n : ℕ) (x y : A) :=
  ∑ i ∈ range (n+1), φ (P.coeff i)*x^i*y^(n-i)

lemma formMap {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (φ : k →+* A)
    (P : k[X]) (n : ℕ) (x y : A) :
    ψ (form φ P n x y) = form (ψ.comp φ) P n (ψ x) (ψ y) := by
  simp only [form,map_sum,map_mul,map_pow,RingHom.comp_apply]

lemma formFinite (φ : k →+* E) (e : P.natDegree ≤ n) (x y : E) (hy : y ≠ 0) :
    form φ P n x y = y^n*P.eval₂ φ (x/y) := by
  rw [eval₂_eq_sum_range,form,mul_sum]
  have w : ∑ i ∈ range (P.natDegree+1), y^n*(φ (P.coeff i)*(x/y)^i) =
      ∑ i ∈ range (n+1), y^n*(φ (P.coeff i)*(x/y)^i) := by
    apply sum_subset (range_mono (by omega))
    intro i hi h; simp only [mem_range] at h; rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp
  rw [w]; apply sum_congr rfl; intro i hi
  have h : i ≤ n := by simp only [mem_range] at hi; omega
  rw [div_pow,show y^n = y^(n-i)*y^i by rw [← pow_add,Nat.sub_add_cancel h]]
  field_simp

lemma formInf (φ : k →+* E) (P : k[X]) (x : E) :
    form φ P n x 0 = x^n*φ (P.coeff n) := by
  unfold form; rw [sum_eq_single_of_mem n (by simp)]
  · simp [mul_comm]
  intro i hi ne; simp only [mem_range] at hi
  rw [zero_pow (by omega),mul_zero]

open scoped Classical
lemma formAxis (φ : k →+* E) (e : P.natDegree ≤ n) (x y : E) :
    form φ P n x y = (if y = 0 then x else y)^n*axis φ (project x y) n P := by
  classical
  by_cases h : y = 0
  · subst y; simp [formInf,project,axis]
  simp [project,h,axis,formFinite φ e x y h]

lemma formTop {A B : k[X]} {x y : k} (h : Top A m x) (e : Top B m y)
    (P : k[X]) (n : ℕ) :
    Top (form C P n A B) (m*n) (form (RingHom.id k) P n x y) := by
  have aux (i : ℕ) (hi : i ∈ range (n+1)) :
      Top (C (P.coeff i)*A^i*B^(n-i)) (m*n) (P.coeff i*x^i*y^(n-i)) := by
    simp only [mem_range] at hi
    convert ((Top.C (P.coeff i)).mul (h.power i)).mul (e.power (n-i)) using 1
    rw [zero_add,← Nat.mul_add,Nat.add_sub_of_le (by omega)]
  unfold form
  generalize hs : range (n+1) = s
  have sub : s ⊆ range (n+1) := hs ▸ Subset.rfl
  clear hs
  induction s using Finset.induction_on with
  | empty => simp [Top]
  | @insert i s h' ih =>
    rw [sum_insert h',sum_insert h']
    exact (aux i (sub (mem_insert_self _ _))).add (ih ((subset_insert _ _).trans sub))

end RP
end

noncomputable section
namespace RP
open Polynomial
open scoped Classical
variable {k E : Type} [Field k] [Field E] {f g : RF k}

lemma formBoth (φ : k →+* E) (x y : E) (h : x ≠ 0 ∨ y ≠ 0) (f : RF k) :
    let u := form φ f.num (deg f) x y
    let v := form φ f.denom (deg f) x y
    (u ≠ 0 ∨ v ≠ 0) ∧ project u v = atP φ (project x y) f := by
  have t : (if y = 0 then x else y) ≠ 0 := by split <;> tauto
  dsimp only
  rw [formAxis φ (canonical f).topP,formAxis φ (canonical f).topQ,
    projScale (pow_ne_zero _ t),atP]
  exact ⟨(axisNZ φ _ f).imp (mul_ne_zero (pow_ne_zero _ t))
    (mul_ne_zero (pow_ne_zero _ t)),rfl⟩

def plug (g : RF k) (n : ℕ) (P : k[X]) := form C P n g.num g.denom
lemma plugFrac (h : NC g) {n : ℕ} {P : k[X]} (hp : P.natDegree ≤ n) :
    emb (plug g n P) = emb g.denom ^ n * substR h (emb P) := by
  rw [plug,formMap,formFinite _ hp _ _ (coordNZ g),subPoly,aeval_def]
  have e : (emb : k[X] →+* RF k).comp C = algebraMap k (RF k) := by
    ext a; exact RatFunc.algebraMap_C _
  rw [e,show emb g.num/emb g.denom = g from g.num_div_denom]

lemma plugAxis (φ : k →+* E) (t : Option E) (g : RF k) (n : ℕ) (P : k[X]) :
    axis φ t (deg g*n) (plug g n P) =
    form φ P n (axis φ t (deg g) g.num) (axis φ t (deg g) g.denom) := by
  cases t with
  | some a =>
    have e : (eval₂RingHom φ a).comp C = φ := by ext; simp
    exact (formMap (eval₂RingHom φ a) C P n g.num g.denom).trans (by rw [e]; rfl)
  | none =>
    have u := formTop (Top.ofPairLeft g.num g.denom) (Top.ofPairRight g.num g.denom) P n
    exact (congrArg φ u.2).trans ((formMap φ (RingHom.id k) P n _ _).trans (by simp [axis,deg]))

lemma composed (h : NC g) (f : RF k) :
    Presents (substR h f) (plug g (deg f) f.num) (plug g (deg f) f.denom) (deg g*deg f) := by
  have l := formTop (Top.ofPairLeft g.num g.denom) (Top.ofPairRight g.num g.denom)
  refine ⟨?_,(l f.num (deg f)).1,(l f.denom (deg f)).1,?_,?_⟩
  · rw [plugFrac h (canonical f).topP,plugFrac h (canonical f).topQ,coordEq,
      map_mul (substR h)]; ring
  · unfold plug; rw [show deg g = height g.num g.denom from rfl]
    rw [(l f.num (deg f)).2,(l f.denom (deg f)).2]
    exact (formBoth (RingHom.id k) _ _ (canonical g).full f).1
  · intro L _ ψ
    rw [plug,plug,formMap,formMap]
    exact (formBoth (ψ.comp C) _ _ ((canonical g).prim ψ) f).1

theorem degComp (h : NC g) (f : RF k) : deg (substR h f) = deg g*deg f :=
  (composed h f).degree

theorem atComp (h : NC g) (f : RF k) (φ : k →+* E) (t : Option E) :
    atP φ t (substR h f) = atP φ (atP φ t g) f := by
  rw [(composed h f).read,plugAxis,plugAxis]
  exact (formBoth φ _ _ (axisNZ φ t g) f).2

lemma idForm : Presents (Z : RF k) X 1 1 := by
  refine ⟨by simp [emb,Z],by simp,by simp,Or.inl (by simp),fun ψ ↦ Or.inr (by simp)⟩

lemma idDegree : deg (Z : RF k) = 1 := idForm.degree

lemma idRead (φ : k →+* E) (t : Option E) : atP φ t Z = t := by
  rw [idForm.read]; cases t <;> simp [project,axis,coeff_one]

lemma idPole : Pole (Z : RF k) :=
  (poleIff (RingHom.id k) _).mp (idRead _ none)

def cubic {R : Type} [CommRing R] (b x : R) := x*(x^2+x+b)
def good {R : Type} [CommRing R] (b : R) := b ≠ 0 ∧ 4*b ≠ 1
def Diff (b c μ : k) (f : RF k) :=
  cubic (K b) Z * dr f^2 = K μ * cubic (K c) f
structure Map (b c μ : k) (f : RF k) : Prop where
  nz : μ ≠ 0
  pole : Pole f
  eqn : Diff b c μ f

variable {b c d μ ν : k}
lemma Diff.comp (a : Diff b c μ g) (h : NC g) (e : Diff c d ν f) :
    Diff b d (μ*ν) (substR h f) := by
  have q := congrArg (substR h) e
  unfold Diff cubic at *
  simp only [map_mul,map_pow,map_add,subK,subX] at q
  rw [chain,map_mul K]
  linear_combination (substR h (dr f))^2*a + K μ*q

lemma Map.comp (a : Map b c μ g) (e : Map c d ν f) :
    Map b d (μ*ν) (substR (poleNC a.pole) f) := by
  refine ⟨mul_ne_zero a.nz e.nz,?_,a.eqn.comp _ e.eqn⟩
  rw [← poleIff (RingHom.id k),atComp,(poleIff _ _).mpr a.pole,(poleIff _ _).mpr e.pole]

lemma identity (b : k) : Map b b 1 Z :=
  ⟨one_ne_zero,idPole,by simp [Diff]⟩

end RP
end

noncomputable section
namespace RP
open Polynomial
variable {k E : Type} [Field k] [Field E]
variable {R : Type} [CommRing R]

def raw (b P D U V : R) : Triple R :=
  ⟨(P*V-U*D)^2,-2*((P*V+U*D)*(P*U+b*D*V)+2*(P*U)*(D*V)),(P*U-b*D*V)^2⟩

def Sc (s t : Triple R) (z : R) :=
  s.quadratic = z*t.quadratic ∧ s.linear = z*t.linear ∧ s.constant = z*t.constant

lemma goodMap {b : k} (h : good b) (φ : k →+* E) : good (φ b) := by
  have e := φ.injective.ne h.2
  rw [map_mul,map_ofNat,map_one] at e
  exact ⟨(map_ne_zero_iff _ φ.injective).mpr h.1,e⟩

lemma rawNZ {b P D U V : k} (hb : good b) (h2 : (2 : k) ≠ 0)
    (a : P ≠ 0 ∨ D ≠ 0) (c : U ≠ 0 ∨ V ≠ 0) : (raw b P D U V).Nonzero := by
  rintro ⟨e,t,f⟩
  simp only [raw,sq_eq_zero_iff,sub_eq_zero] at e f
  have d : D ≠ 0 := by
    intro z; have p := a.resolve_right (not_not.mpr z)
    have v : V = 0 := by simpa [z,p] using e
    exact (mul_ne_zero p (c.resolve_right (not_not.mpr v))) (by simpa [z] using f)
  have v : V ≠ 0 := by
    intro z; have u := c.resolve_right (not_not.mpr z)
    exact (mul_ne_zero u d) (by simpa [z] using e.symm)
  have a0 := hb.1
  have pd : P*U ≠ 0 := by rw [f]; exact mul_ne_zero (mul_ne_zero a0 d) v
  change -2*((P*V+U*D)*(P*U+b*D*V)+2*(P*U)*(D*V)) = 0 at t
  have w : 2*(P*V)+D*V = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero h2 pd)
    rw [mul_zero]
    rw [← f,← e] at t
    linear_combination (mul_eq_zero.mp t).resolve_left (neg_ne_zero.mpr h2)
  apply hb.2
  apply mul_right_cancel₀ (pow_ne_zero 2 (mul_ne_zero d v))
  linear_combination (2*P*V-D*V)*w - 4*D*V*f - 4*P*V*e

lemma rawPrim {b : k} {P D U V : k[X]} (hb : good b) (h2 : (2 : k) ≠ 0)
    (a : IsCoprime P D) (c : IsCoprime U V) :
    (raw (C b) P D U V).Primitive := by
  apply primitive_of_field_images
  intro L _ φ
  have e : (2 : L) ≠ 0 := by
    simpa only [map_ofNat,map_zero] using (φ.comp C).injective.ne h2
  simpa only [raw,Triple.Nonzero,map_pow,map_neg,map_ofNat,map_add,map_sub,map_mul,
    RingHom.comp_apply] using rawNZ (goodMap hb (φ.comp C)) e
      (a.map φ).ne_zero_or_ne_zero (c.map φ).ne_zero_or_ne_zero

lemma rawTop {b : k} {P D U V : k[X]} {m n : ℕ} {p d u v : k}
    (a : Top P m p) (q : Top D m d) (c : Top U n u) (r : Top V n v) :
    let t := raw (C b) P D U V
    let s := raw b p d u v
    let N := m+n+(m+n)
    Top t.quadratic N s.quadratic ∧ Top t.linear N s.linear ∧ Top t.constant N s.constant := by
  have h : Top (U*D) (m+n) (u*d) := by simpa only [add_comm n m] using c.mul q
  have l : Top (C b*D*V) (m+n) (b*d*v) := by
    simpa only [zero_add] using ((Top.C b).mul q).mul r
  have two : Top (2 : k[X]) 0 (2 : k) := by simpa only [map_ofNat] using Top.C (2 : k)
  have m1 := ((a.mul r).add h).mul ((a.mul c).add l)
  have m2 : Top (2*(P*U)*(D*V)) (m+n+(m+n)) (2*(p*u)*(d*v)) := by
    simpa only [zero_add] using (two.mul (a.mul c)).mul (q.mul r)
  exact ⟨((a.mul r).sub h).sq,by simpa only [raw,zero_add] using two.neg.mul (m1.add m2),
    ((a.mul c).sub l).sq⟩

lemma proportional {s t : Triple k[X]} (a : s.Primitive) (b : t.Primitive) (z : RF k)
    (h : Sc ⟨emb s.quadratic,emb s.linear,emb s.constant⟩
      ⟨emb t.quadratic,emb t.linear,emb t.constant⟩ z) :
    s.maxDegree = t.maxDegree ∧ ∃ c : k, c ≠ 0 ∧ Sc s t (C c) := by
  have aux (x y : k[X]) (e : emb x = z*emb y) : z.denom*x = z.num*y := by
    apply RatFunc.algebraMap_injective k
    change emb _ = emb _
    rw [map_mul,map_mul,coordEq,e]; ring
  obtain ⟨q,l,r⟩ := h
  have q' := aux _ _ q
  have l' := aux _ _ l
  have r' := aux _ _ r
  have cp := z.isCoprime_num_denom.symm
  refine ⟨maxDegree_eq_of_proportional a b cp q' l' r',?_⟩
  have u {x y : k[X]} (e : z.denom*x = z.num*y) : z.num ∣ x :=
    cp.symm.dvd_of_dvd_mul_left ⟨_,e⟩
  have v {x y : k[X]} (e : z.denom*x = z.num*y) : z.denom ∣ y :=
    cp.dvd_of_dvd_mul_left ⟨_,e.symm⟩
  obtain ⟨i,hi,ei⟩ := unitScalar _ (a _ (u q') (u l') (u r'))
  obtain ⟨j,hj,ej⟩ := unitScalar _ (b _ (v q') (v l') (v r'))
  have w {x y : k[X]} (e : z.denom*x = z.num*y) : x = C (i/j)*y := by
    apply mul_left_cancel₀ (C_ne_zero.mpr hj)
    rw [← mul_assoc,← map_mul,mul_div_cancel₀ _ hj,← ei,← ej,e]
  exact ⟨i/j,div_ne_zero hi hj,w q',w l',w r'⟩

end RP
end

noncomputable section
namespace RP
open Polynomial
variable {k E : Type} [Field k] [Field E] {b : k} {u v x y : RF k}

structure Conic (b : k) (u v x y : RF k) : Prop where
  sum : (u-v)^2*(x+y) = 2*((u+v)*(u*v+K b)+2*u*v)
  prod : (u-v)^2*(x*y) = (u*v-K b)^2

lemma conicScale (q : Conic b u v x y) :
    let s := raw (C b) u.num u.denom v.num v.denom
    let t := factors x.num x.denom y.num y.denom
    ∃ z : RF k, Sc ⟨emb s.quadratic,emb s.linear,emb s.constant⟩
      ⟨emb t.quadratic,emb t.linear,emb t.constant⟩ z := by
  let w := (emb u.denom*emb v.denom)^2
  refine ⟨w*(u-v)^2/(emb x.denom*emb y.denom),?_⟩
  have e := coordNZ x
  have f := coordNZ y
  simp only [Sc,raw,factors,map_mul,map_pow,map_neg,map_add,map_sub,map_ofNat,coordEq,
    show emb (C b) = K b from RatFunc.algebraMap_C b]
  unfold w
  refine ⟨?_,?_,?_⟩
  · field_simp
  · rw [show x*emb x.denom*emb y.denom+y*emb y.denom*emb x.denom =
        (x+y)*(emb x.denom*emb y.denom) by ring]
    field_simp; linear_combination (emb u.denom*emb v.denom)^2*q.sum
  · rw [show x*emb x.denom*(y*emb y.denom) = (x*y)*(emb x.denom*emb y.denom) by ring]
    field_simp; linear_combination -(emb u.denom*emb v.denom)^2*q.prod

def lawAt (φ : k →+* E) (t : Option E) (b : k) (u v x y : RF k) :=
  let p (f : RF k) := axis φ t (deg f) f.num
  let d (f : RF k) := axis φ t (deg f) f.denom
  ∃ a : E, a ≠ 0 ∧ Sc (raw (φ b) (p u) (d u) (p v) (d v))
    (factors (p x) (d x) (p y) (d y)) a

theorem law [CharZero k] (hb : good b) (q : Conic b u v x y) :
    deg x+deg y = 2*(deg u+deg v) ∧
      ∀ {E : Type} [Field E] (φ : k →+* E) (t : Option E), lawAt φ t b u v x y := by
  have h2 : (2 : k) ≠ 0 := by norm_num
  obtain ⟨z,e⟩ := conicScale q
  obtain ⟨d,c,hc,r⟩ := proportional
    (rawPrim hb h2 u.isCoprime_num_denom v.isCoprime_num_denom)
    (factors_primitive x.isCoprime_num_denom y.isCoprime_num_denom) z e
  have l (f : RF k) : Top f.num (deg f) (f.num.coeff (deg f)) := Top.ofPairLeft f.num f.denom
  have m (f : RF k) : Top f.denom (deg f) (f.denom.coeff (deg f)) := Top.ofPairRight f.num f.denom
  obtain ⟨i,j,k0⟩ := rawTop (b := b) (l u) (m u) (l v) (m v)
  have rdeg := maxDegree_eq_of_top i j k0 (rawNZ hb h2 (canonical u).full (canonical v).full)
  rw [rdeg,factors_maxDegree x.isCoprime_num_denom.ne_zero_or_ne_zero
    y.isCoprime_num_denom.ne_zero_or_ne_zero] at d
  have dd : deg x+deg y = deg u+deg v+(deg u+deg v) := d.symm
  refine ⟨by rw [two_mul]; exact dd,?_⟩
  intro L _ φ t
  obtain ⟨q0,q1,q2⟩ := r
  refine ⟨φ c,(map_ne_zero_iff _ φ.injective).mpr hc,?_⟩
  cases t with
  | some a =>
    let ψ := eval₂RingHom φ a
    have qr := And.intro (congrArg ψ q0) (And.intro (congrArg ψ q1) (congrArg ψ q2))
    simp only [raw,factors,map_mul,map_pow,map_add,map_sub,map_neg,map_ofNat,
      show ∀ s, ψ (C s) = φ s from fun _ => eval₂_C ..] at qr
    exact qr
  | none =>
    have ax := (l x).mul (m y)
    have ay := (l y).mul (m x)
    rw [add_comm (deg y) (deg x)] at ay
    have at0 := (m x).mul (m y)
    have at1 := (ax.add ay).neg
    have at2 := (l x).mul (l y)
    have eq (P Q : k[X]) (a d : k) (s : Top P (deg u+deg v+(deg u+deg v)) a)
        (t : Top Q (deg x+deg y) d) (w : P = C c*Q) : φ a = φ c*φ d := by
      rw [← s.2,w,coeff_C_mul,← dd,t.2,map_mul]
    have qr := And.intro (eq _ _ _ _ i at0 q0)
      (And.intro (eq _ _ _ _ j at1 q1) (eq _ _ _ _ k0 at2 q2))
    simpa only [raw,factors,Sc,axis,deg,map_mul,map_pow,map_sub,map_add,map_ofNat,map_neg]
      using qr

lemma poleChord [CharZero k] (hb : good b) (q : Conic b u v x y) (a : Pole u) (d : Pole v) :
    Pole x ∧ Pole y := by
  let φ := RingHom.id k
  obtain ⟨z,hz,h⟩ := (law hb q).2 φ none
  have e := projInf.mp ((poleIff φ u).mpr a)
  have f := projInf.mp ((poleIff φ v).mpr d)
  simp only [Sc,raw,factors,e,f,mul_zero,zero_mul,sub_zero,zero_pow (by decide : 2 ≠ 0),
    zero_add] at h
  have r := axisNZ φ none x
  have s := axisNZ φ none y
  rw [← poleIff φ,← poleIff φ,atP,atP,projInf,projInf]
  have w := (mul_eq_zero.mp h.1.symm).resolve_left hz
  have t := neg_eq_zero.mp ((mul_eq_zero.mp h.2.1.symm).resolve_left hz)
  rcases mul_eq_zero.mp w with l|l
  · rw [l,mul_zero,add_zero] at t
    exact ⟨l,(mul_eq_zero.mp t).resolve_left (r.resolve_right (not_not.mpr l))⟩
  · rw [l,mul_zero,zero_add] at t
    exact ⟨(mul_eq_zero.mp t).resolve_left (s.resolve_right (not_not.mpr l)),l⟩

end RP
end

noncomputable section
namespace RP
open Polynomial
open scoped Classical
variable {k E : Type} [Field k] [Field E]

variable {b c μ ν : k} {u v x y : RF k}

lemma Conic.flip (h : Conic b u v x y) : Conic b v u x y := by
  constructor
  · linear_combination h.sum
  · linear_combination h.prod

lemma Conic.swap (h : Conic b u v x y) : Conic b u v y x := by
  constructor
  · linear_combination h.sum
  · linear_combination h.prod

lemma discr (c r s : k) :
    ((r+s)*(r*s+c)+2*r*s)^2 - (r*s-c)^2*(r-s)^2 = 4*cubic c r*cubic c s := by
  unfold cubic; ring

lemma conicRoot {P D U V L M N W a : k}
    (h : Sc (raw b P D U V) (factors L M N W) a) :
    (P*V-U*D)^2*L^2-2*((P*V+U*D)*(P*U+b*D*V)+2*(P*U)*(D*V))*L*M+
      (P*U-b*D*V)^2*M^2 = 0 := by
  simp only [Sc,raw,factors] at h
  linear_combination L^2*h.1 + L*M*h.2.1 + M^2*h.2.2

lemma force {L M r : k} (h : L ≠ 0 ∨ M ≠ 0) (e : (L-r*M)^2 = 0) :
    project L M = some r := by
  have t := sub_eq_zero.mp (sq_eq_zero_iff.mp e)
  exact projFin.mpr ⟨by rintro z; simp [t,z] at h,t⟩

variable [CharZero k] (hb : good b) (h : Conic b u v x y) (φ : k →+* E) (t : Option E)
include hb h
lemma onePole {r : E} (p : atP φ t u = none) (q : atP φ t v = some r) :
    atP φ t x = some r := by
  obtain ⟨_,_,a⟩ := (law hb h).2 φ t
  have w := conicRoot a
  dsimp only at w
  have d := projInf.mp p
  obtain ⟨hv,e⟩ := projFin.mp q
  have hu := (axisNZ φ t u).resolve_right (not_not.mpr d)
  rw [d,e] at w
  apply force (axisNZ φ t x)
  apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero hu hv))
  linear_combination w

lemma roots {r s : E} (p : atP φ t u = some r) (q : atP φ t v = some s)
    (i : cubic (φ b) r = 0) (j : cubic (φ b) s = 0) :
    if r = s then atP φ t x = none else atP φ t x = some (-1-r-s) := by
  obtain ⟨_,_,a⟩ := (law hb h).2 φ t
  have w := conicRoot a
  dsimp only at w
  obtain ⟨hu,e⟩ := projFin.mp p
  obtain ⟨hv,f⟩ := projFin.mp q
  rw [e,f] at w
  let L := axis φ t (deg x) x.num
  let M := axis φ t (deg x) x.denom
  have z : (r-s)^2*L^2-2*((r+s)*(r*s+φ b)+2*r*s)*L*M+(r*s-φ b)^2*M^2 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero hu hv))
    unfold L M; linear_combination w
  have l : (r+s)*(r*s+φ b)+2*r*s = (-1-r-s)*(r-s)^2 := by
    unfold cubic at i j; linear_combination i+j
  rw [l] at z
  split
  next eq =>
    subst s
    have g : (2 : E) ≠ 0 := by
      simpa only [map_ofNat] using (map_ne_zero_iff _ φ.injective).mpr (show (2:k) ≠ 0 by norm_num)
    have n := rawNZ (goodMap hb φ) g (P:=r) (U:=r) (D:=1) (V:=1)
      (.inr one_ne_zero) (.inr one_ne_zero)
    have a0 : r*r-φ b ≠ 0 := by
      intro a0; apply n
      simp only [raw,mul_one,a0,sub_self]; unfold cubic at i
      refine ⟨by ring,?_,by ring⟩; linear_combination -4*i
    exact projInf.mpr (show M = 0 by simpa [a0] using z)
  next ne =>
    have d := discr (φ b) r s
    rw [i,l,mul_zero,zero_mul] at d
    apply force (axisNZ φ t x)
    change (L-(-1-r-s)*M)^2 = 0
    apply mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr ne))
    apply mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr ne))
    linear_combination (r-s)^2*z + M^2*d
end RP
end

noncomputable section
namespace RP
open Polynomial
variable {k E : Type} [Field k] [Field E]

def chord (H u v A B : k) := H*((B-A)/(v-u))^2-1-u-v
def tangent (c t : k) := 3*t^2+2*t+c

variable {H c u v A B l w : k}
lemma lineFacts (ha : H*A^2 = cubic c u) (hb : H*B^2 = cubic c v) (n : u ≠ v)
    (s : l*(v-u) = B-A) (r : w = H*l^2-1-u-v) :
    tangent c u-2*H*A*l = (u-v)*(u-w) ∧
    tangent c v-2*H*B*l = (v-u)*(v-w) ∧
    H*(-A-l*(w-u))^2 = cubic c w := by
  have t : H*l*(B+A) = v^2+v*u+u^2+v+u+c := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr n.symm)
    unfold cubic at ha hb
    linear_combination H*(B+A)*s + hb - ha
  have i : tangent c u-2*H*A*l = (u-v)*(u-w) := by
    unfold tangent; linear_combination -t-H*l*s+(u-v)*r
  refine ⟨i,?_,?_⟩
  · unfold tangent; linear_combination -t+H*l*s+(v-u)*r
  · unfold cubic at ha ⊢; unfold tangent at i
    linear_combination ha - (w-u)*i - (w-u)^2*r

lemma chordEq (ha : H*A^2 = cubic c u) (hb : H*B^2 = cubic c v) (n : u ≠ v) :
    (u-v)^2*chord H u v A B = (u+v)*(u*v+c)+2*u*v-2*H*A*B := by
  unfold chord
  rw [← neg_sub v u,neg_sq,div_pow,mul_sub,mul_sub,mul_sub,← mul_assoc,
    mul_comm _ H,mul_assoc,mul_div_cancel₀ _ (pow_ne_zero 2 (sub_ne_zero.mpr n.symm))]
  unfold cubic at ha hb; linear_combination ha+hb

lemma quad {H u v A B : RF k} (ha : H*A^2 = cubic (K c) u)
    (hb : H*B^2 = cubic (K c) v) (n : u ≠ v) :
    Conic c u v (chord H u v A B) (chord H u v A (-B)) := by
  have p := chordEq ha hb n
  have q := chordEq ha (show H*(-B)^2 = cubic (K c) v by rwa [neg_sq]) n
  constructor
  · linear_combination p+q
  · apply mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr n))
    rw [show (u-v)^2*((u-v)^2*(chord H u v A B*chord H u v A (-B))) =
      ((u-v)^2*chord H u v A B)*((u-v)^2*chord H u v A (-B)) by ring,p,q]
    have d := discr (K c) u v
    rw [← ha,← hb] at d
    linear_combination d
end RP
end

noncomputable section
namespace RP
open Polynomial
variable {k E : Type} [Field k] [Field E]

variable {H u v A B L N : RF k} {c : k}
lemma velocity (a : H*A^2 = cubic (K c) u) (da : dr u = L*A) (na : A ≠ 0) :
    dr H*A+2*H*dr A = tangent (K c) u * L := by
  have s := congrArg dr a
  unfold cubic at s
  simp only [sq,derivative_mul,derivative_add,derivative_const,da] at s
  apply mul_left_cancel₀ na; unfold tangent; linear_combination s

lemma chordDr (a : H*A^2 = cubic (K c) u) (da : dr u = L*A) (na : A ≠ 0)
    (b : H*B^2 = cubic (K c) v) (db : dr v = N*B) (nb : B ≠ 0) (n : u ≠ v) :
    let w := chord H u v A B
    let e := -A-((B-A)/(v-u))*(w-u)
    dr w = (L+N)*e ∧ H*e^2 = cubic (K c) w := by
  let l := (B-A)/(v-u)
  let w := chord H u v A B
  have s : l*(v-u) = B-A := div_mul_cancel₀ _ (sub_ne_zero.mpr n.symm)
  have r : w = H*l^2-1-u-v := rfl
  obtain ⟨i,j,k0⟩ := lineFacts a b n s r
  have ds := congrArg dr s
  rw [derivative_mul,drSub,db,da,drSub] at ds
  have dl : dr H*l+2*H*dr l = (u-w)*L+(v-w)*N := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr n.symm)
    linear_combination 2*H*ds + dr H*s + velocity b db nb - velocity a da na + N*j - L*i
  refine ⟨?_,k0⟩
  change dr w = (L+N)*(-A-l*(w-u))
  conv => lhs; rw [r,drSub,drSub,drSub,derivative_one,derivative_mul,sq,derivative_mul,da,db]
  linear_combination l*dl + N*s

variable [CharZero k] {b μ : k}
omit [CharZero k] in
lemma kNZ {x : k} (h : x ≠ 0) : K x ≠ 0 := (map_ne_zero_iff _ K.injective).mpr h
lemma nonzeroDr (h : Pole u) : dr u ≠ 0 := fun e => poleNC h (constant e)

theorem unique (hc : good c) (a : Map b c μ u) (d : Map b c μ v) : u = v := by
  by_contra n
  let G := cubic (K b) Z/K μ
  have i : G*dr u^2 = cubic (K c) u := by
    unfold G; rw [div_mul_eq_mul_div,a.eqn,mul_div_cancel_left₀ _ (kNZ a.nz)]
  have j : G*(-dr v)^2 = cubic (K c) v := by
    unfold G; rw [neg_sq,div_mul_eq_mul_div,d.eqn,mul_div_cancel_left₀ _ (kNZ a.nz)]
  have h := (poleChord hc (quad i j n) a.pole d.pole).1
  have t := (chordDr i (L:=1) (one_mul _).symm (nonzeroDr a.pole) j
    (N:= -1) (by ring) (neg_ne_zero.mpr (nonzeroDr d.pole)) n).1
  exact nonzeroDr h (by simpa only [add_neg_cancel,zero_mul] using t)
end RP
end

noncomputable section
namespace RP
open Polynomial
variable {k E : Type} [Field k] [Field E]

variable {u v : RF k} {b c a₁ a₂ : k}
lemma mapLift (a : Map b c (a₁^2) u) :
    cubic (K b) Z*(dr u/K a₁)^2 = cubic (K c) u := by
  rw [div_pow,← mul_div_assoc,a.eqn,map_pow,mul_div_cancel_left₀ _
    (pow_ne_zero 2 (kNZ (mt sq_eq_zero_iff.mpr a.nz)))]

def plus (b a₁ a₂ : k) (u v : RF k) :=
  chord (cubic (K b) Z) u v (dr u/K a₁) (dr v/K a₂)

lemma znz : (Z : RF k) ≠ 0 := RatFunc.X_ne_zero
variable [CharZero k]
lemma quadraticNZ (b : k) : (Z : RF k)^2+Z+K b ≠ 0 := by
  intro h
  have e := congrArg dr h
  simp only [sq,derivative_mul,derivative_add,derivative_const,derivative_X,derivative_zero] at e
  have t := congrArg dr e
  norm_num [derivative_add,derivative_zero,derivative_one,derivative_X] at t

lemma cubeNZ (b : k) : cubic (K b) Z ≠ 0 := mul_ne_zero znz (quadraticNZ b)

lemma addPair (hc : good c) (a : Map b c (a₁^2) u) (d : Map b c (a₂^2) v)
    (ne : a₁^2 ≠ a₂^2) :
    Map b c ((a₁+a₂)^2) (plus b a₁ a₂ u v) ∧
    Map b c ((a₁-a₂)^2) (plus b a₁ (-a₂) u v) ∧
    Conic c u v (plus b a₁ a₂ u v) (plus b a₁ (-a₂) u v) := by
  have i := mapLift a
  have j := mapLift d
  have n : u ≠ v := by
    rintro rfl
    have t := a.eqn.symm.trans d.eqn
    exact ne (K.injective (mul_right_cancel₀ (show cubic (K c) u ≠ 0 by
      rw [← i]; exact mul_ne_zero (cubeNZ _) (pow_ne_zero 2 (div_ne_zero
        (nonzeroDr a.pole) (kNZ (mt sq_eq_zero_iff.mpr a.nz))))) t))
  have q : Conic c u v (plus b a₁ a₂ u v) (plus b a₁ (-a₂) u v) := by
    unfold plus; rw [map_neg,div_neg]; exact quad i j n
  have p := poleChord hc q a.pole d.pole
  have aux (t : k) (h : Map b c (t^2) v) (r : Pole (plus b a₁ t u v)) :
      Map b c ((a₁+t)^2) (plus b a₁ t u v) := by
    have e : K a₁ ≠ 0 := kNZ (mt sq_eq_zero_iff.mpr a.nz)
    have f : K t ≠ 0 := kNZ (mt sq_eq_zero_iff.mpr h.nz)
    obtain ⟨dx,ex⟩ := chordDr i (L:=K a₁) (mul_div_cancel₀ _ e).symm
      (div_ne_zero (nonzeroDr a.pole) e) (mapLift h) (N:=K t) (mul_div_cancel₀ _ f).symm
      (div_ne_zero (nonzeroDr h.pole) f) n
    refine ⟨pow_ne_zero _ ?_,r,?_⟩
    · intro z; apply nonzeroDr r
      rw [← map_add,z,map_zero,zero_mul] at dx; exact dx
    · unfold Diff plus
      rw [dx,map_pow,map_add,← ex]; ring
  refine ⟨aux _ d p.1,?_,q⟩
  rw [sub_eq_add_neg]; exact aux _ (by rw [neg_sq]; exact d) p.2
end RP
end

noncomputable section
namespace RP
open Polynomial
variable {k E : Type} [Field k] [Field E]

variable {b c μ : k} {f : RF k}
lemma topX : Top (X : k[X]) 1 1 := by simp [Top]
lemma monicQuad (a b : k) : Top (X^2+C a*X+C b) 2 1 := by
  have l : Top (X^2 : k[X]) 2 1 := by simpa using (topX (k:=k)).sq
  simpa using (l.add (Top.strict (show (C a*X).natDegree < 2 by
    have t := ((Top.C a).mul topX).1; omega))).add
    (Top.strict (show (C b).natDegree < 2 by simp))
lemma simpleQuad (b : k) : Top (X^2+X+C b) 2 1 := by simpa using monicQuad 1 b

lemma fromPole {P Q : k[X]} {n : ℕ} (a : Presents f P Q n) (e : Q.natDegree < n) :
    Pole f := by
  rw [← poleIff (RingHom.id k),a.read,projInf]; simp [axis,coeff_eq_zero_of_natDegree_lt e]

def dbl (b : k) : RF k := (Z^2-K b)^2/(4*cubic (K b) Z)
variable [CharZero k]
lemma doubleForm (h : good b) :
    Presents (dbl b) ((X^2-C b)^2) (4*cubic (C b) X) 4 := by
  have p : Top (X^2-C b) 2 1 := by simpa [sub_eq_add_neg] using monicQuad 0 (-b)
  have d : Top (4*cubic (C b) X) 3 4 := by
    simpa [cubic,map_ofNat] using (Top.C (4:k)).mul (topX.mul (simpleQuad b))
  refine ⟨?_,p.sq.1,d.1.trans (by decide),Or.inl (by rw [p.sq.2]; simp),?_⟩
  · simp only [map_pow,map_sub,map_mul,map_add,map_ofNat,cubic,emb,RatFunc.algebraMap_C,
      RatFunc.algebraMap_X]
    exact (div_mul_cancel₀ _ (mul_ne_zero (by norm_num : (4:RF k) ≠ 0) (cubeNZ b))).symm
  · intro E _ ψ
    let φ := ψ.comp C
    have e : (4:E) ≠ 0 := by simpa only [map_ofNat] using
      (map_ne_zero_iff _ φ.injective).mpr (show (4:k) ≠ 0 by norm_num)
    have g := goodMap h φ
    simp only [cubic,map_mul,map_pow,map_sub,map_ofNat,map_add,ne_eq,sq_eq_zero_iff]
    apply or_iff_not_imp_left.mpr
    intro z
    have zz : ψ X^2-φ b = 0 := not_not.mp z
    refine mul_ne_zero e (mul_ne_zero (fun t => g.1 (by simpa [t] using zz.symm)) ?_)
    intro q
    change ψ X^2+ψ X+φ b = 0 at q
    apply g.2
    apply mul_left_cancel₀ g.1
    linear_combination zz+(2*φ b-ψ X)*(q-zz)

lemma doubleMap (h : good b) : Map b b 4 (dbl b) := by
  refine ⟨by norm_num,fromPole (doubleForm h) ?_,?_⟩
  · have d := ((Top.C (4:k)).mul (topX.mul (simpleQuad b))).1
    simpa [cubic,map_ofNat,Nat.lt_succ_iff] using d
  · have e := mul_ne_zero (by norm_num : (4:RF k) ≠ 0) (cubeNZ b)
    unfold Diff dbl
    rw [derivative_div _ e,map_ofNat]
    have t : dr (4:RF k) = 0 := by simpa only [map_ofNat] using derivative_const (4:k)
    have d2 (x : RF k) : dr (x^2) = 2*x*dr x := by rw [sq,derivative_mul]; ring
    simp only [cubic,d2,derivative_mul,drSub,derivative_const,derivative_X,derivative_add,t]
    have hq := quadraticNZ b
    have hx : (Z:RF k) ≠ 0 := znz
    have hf : Z*(Z+1)+K b ≠ 0 := by convert hq using 1; ring
    field_simp [hq,hx,hf]
    ring

lemma doubleRoot (h : good b) (φ : k →+* E) {r : E} (a : cubic (φ b) r = 0) :
    atP φ (some r) (dbl b) = none := by
  rw [(doubleForm h).read,projInf]; simp [axis,cubic,eval₂_mul,eval₂_pow] at a ⊢
  exact Or.inr a

lemma commute (hb : good b) (hc : good c) (a : Map b c μ f) :
    substR (poleNC a.pole) (dbl c) = substR (poleNC (doubleMap hb).pole) f := by
  apply unique hc (a.comp (doubleMap hc))
  rw [mul_comm]; exact (doubleMap hb).comp a
end RP
end

noncomputable section
namespace RP
open Polynomial
variable {k E : Type} [Field k] [Field E]

variable {b c μ : k} {f : RF k}
abbrev invMap (b : k) : RF k := K b/Z

lemma invForm (h : good b) : Presents (invMap b) (C b) X 1 := by
  refine ⟨?_,by simp,by simp,Or.inr (by simp),?_⟩
  · simpa only [invMap,K,Z,emb,RatFunc.algebraMap_C,RatFunc.algebraMap_X] using
      (div_mul_cancel₀ (K b) znz).symm
  · intro E _ ψ; exact Or.inl ((map_ne_zero_iff _ (ψ.comp C).injective).mpr h.1)

lemma invNC (h : good b) : NC (invMap b) := notConst (by rw [(invForm h).degree]; decide)
lemma invDiff (b : k) : Diff b b 1 (invMap b) := by
  unfold Diff invMap cubic; rw [derivative_div _ znz,derivative_const,derivative_X,map_one]
  field_simp [znz]; ring

lemma involution (h : good b) : substR (invNC h) (invMap b) = Z := by
  simp only [invMap,map_div₀,subK,subX]; field_simp [kNZ h.1,znz]

lemma invInf (h : good b) (φ : k →+* E) : atP φ none (invMap b) = some 0 := by
  rw [(invForm h).read]; simp [axis,project]
lemma invZero (h : good b) (φ : k →+* E) : atP φ (some 0) (invMap b) = none := by
  rw [(invForm h).read,projInf]; simp [axis]
lemma ncNZ (h : NC f) : f ≠ 0 := fun e => h ⟨0,by rw [map_zero,e]⟩

variable [CharZero k]
lemma invariant (hb : good b) (hc : good c) (a : Map b c μ f)
    (z : atP (RingHom.id k) (some 0) f = none) : substR (invNC hb) f = f := by
  apply unique hc _ a
  refine ⟨a.nz,?_,by simpa using (invDiff b).comp (invNC hb) a.eqn⟩
  rw [← poleIff (RingHom.id k),atComp,invInf hb]; exact z

lemma translation (hb : good b) (hc : good c) (a : Map b c μ f)
    (z : atP (RingHom.id k) (some 0) f = some 0) :
    f * substR (invNC hb) f = K c := by
  have n := subNC (invNC hb) (poleNC a.pole)
  have d := ((invDiff b).comp (invNC hb) a.eqn).comp n (invDiff c)
  rw [one_mul,mul_one] at d
  have q : Pole (substR n (invMap c)) := by
    rw [← poleIff (RingHom.id k),atComp,atComp,invInf hb,z,invZero hc]
  have r : substR n (invMap c) = f := unique hc (show Map b c μ (substR n (invMap c)) from ⟨a.nz,q,d⟩) a
  change substR n (K c/Z) = f at r
  rw [map_div₀,subK,subX] at r
  exact ((div_eq_iff (ncNZ n)).mp r).symm
end RP
end

noncomputable section
namespace RP
open Polynomial
variable {k E : Type} [Field k] [Field E]

structure Multiple (b : k) (n : ℕ) (f : RF k) : Prop where
  map : Map b b ((n:k)^2) f
  degree : deg f = n^2
  branch : ∀ {E : Type} [Field E] (φ : k →+* E) (r : E), cubic (φ b) r = 0 →
    atP φ (some r) f = if n%2 = 1 then some r else none

variable [CharZero k] {b : k}
theorem multiples (hb : good b) (m : ℕ) (pm : 0 < m) : ∃ f, Multiple b m f := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => omega
    | 1 =>
      exact ⟨Z,by simpa using identity b,by simpa using (idDegree (k:=k)),
        fun φ r _ => by simp [idRead]⟩
    | 2 =>
      exact ⟨dbl b,by norm_num; exact doubleMap hb,(doubleForm hb).degree,
        fun φ _ h => by simpa using doubleRoot hb φ h⟩
    | n+3 =>
      obtain ⟨u,hu⟩ := ih (n+2) (by omega) (by omega)
      obtain ⟨v,hv⟩ := ih (n+1) (by omega) (by omega)
      have ne : ((↑(n+2 : ℕ)):k)^2 ≠ 1^2 := by
        exact_mod_cast (show (n+2)^2 ≠ (1:ℕ)^2 by nlinarith)
      obtain ⟨a,d,q⟩ := addPair hb hu.map
        (show Map b b ((1:k)^2) Z by simpa using identity b) ne
      rw [show ((↑(n+2 : ℕ)):k)-1 = ↑(n+1 : ℕ) by push_cast; ring] at d
      have same := unique hb d hv.map
      refine ⟨plus b (↑(n+2 : ℕ)) 1 u Z,⟨?_,?_,?_⟩⟩
      · rw [show ((↑(n+3 : ℕ)):k) = ↑(n+2 : ℕ)+1 by push_cast; ring]; exact a
      · have e := (law hb q).1
        rw [same,hv.degree,hu.degree,idDegree] at e; nlinarith
      · intro E _ φ r hr
        have t := hu.branch φ r hr
        by_cases hn : (n+2)%2 = 1
        · rw [if_pos hn] at t
          rw [if_neg (by omega : (n+3)%2 ≠ 1)]
          simpa using roots hb q φ (some r) t (idRead φ _) hr hr
        · rw [if_neg hn] at t
          rw [if_pos (by omega : (n+3)%2 = 1)]
          exact onePole hb q φ (some r) t (idRead φ _)

lemma signed (hb : good b) (x : ℤ) (hx : x ≠ 0) :
    ∃ f, Multiple b x.natAbs f ∧ Map b b ((x:k)^2) f := by
  obtain ⟨f,h⟩ := multiples hb _ (Int.natAbs_pos.mpr hx)
  have e : (x.natAbs:k)^2 = (x:k)^2 := by
    simpa only [Int.cast_natCast,Int.cast_pow,Nat.cast_pow] using congrArg (fun t : ℤ => (t:k)) (Int.natAbs_sq x)
  exact ⟨f,h,e ▸ h.map⟩
end RP
end

noncomputable section
namespace RP
open Polynomial
variable {k E : Type} [Field k] [Field E]

lemma scaledTop (P : k[X]) :
    Top (X*P.derivative) P.natDegree (P.leadingCoeff*P.natDegree) := by
  cases e : P.natDegree with
  | zero => rw [eq_C_of_natDegree_eq_zero e]; simp [Top]
  | succ n =>
    refine ⟨?_,?_⟩
    · have t : (X*P.derivative).natDegree ≤ (X:k[X]).natDegree+P.derivative.natDegree := natDegree_mul_le
      rw [natDegree_X] at t; have l := natDegree_derivative_le P; omega
    · rw [coeff_X_mul,coeff_derivative,leadingCoeff,e,Nat.cast_succ]

def cross (P D : k[X]) := X*P.derivative*D-P*(X*D.derivative)
variable {b c μ : k} {f : RF k}
lemma cleared (a : Diff b c μ f) :
    (X^2+X+C b)*cross f.num f.denom^2 =
      C μ*X*f.num*f.denom*(f.num^2+f.num*f.denom+C c*f.denom^2) := by
  apply RatFunc.algebraMap_injective k
  have e := coordNZ f
  have t : dr f = emb (f.num.derivative*f.denom-f.num*f.denom.derivative)/(emb f.denom)^2 :=
    (congrArg dr f.num_div_denom.symm).trans (dr_div _ _ f.denom_ne_zero)
  unfold Diff cubic at a
  rw [t,div_pow,← mul_div_assoc,div_eq_iff (by positivity)] at a
  simp only [cross,map_mul,map_sub,map_add,map_pow,
    show ∀ x : k, emb (C x) = K x from RatFunc.algebraMap_C,
    show emb (X : k[X]) = Z from RatFunc.algebraMap_X,coordEq] at a ⊢
  linear_combination Z*a

theorem leading [CharZero k] (a : Map b c μ f) :
    f.num.natDegree = f.denom.natDegree+1 ∧
    f.denom.leadingCoeff = μ*f.num.leadingCoeff := by
  let P := f.num
  let D := f.denom
  let n := P.natDegree
  let m := D.natDegree
  let p := P.leadingCoeff
  let d := D.leadingCoeff
  have g : m < n := a.pole
  have l : Top P n p := ⟨le_rfl,rfl⟩
  have r : Top D m d := ⟨le_rfl,rfl⟩
  have pd : p ≠ 0 := leadingCoeff_ne_zero.mpr (fun h => by
    have e : n = 0 := by simp [n,h]
    omega)
  have dd : d ≠ 0 := leadingCoeff_ne_zero.mpr f.denom_ne_zero
  have t : Top (cross P D) (n+m) (((n:k)-m)*p*d) := by
    convert ((scaledTop P).mul r).sub (l.mul (scaledTop D)) using 1
    all_goals simp only [cross,p,d,n,m] <;> ring
  have w : Top (P^2+P*D+C c*D^2) (n+n) (p^2) := by
    have i := (l.mul r).1
    have j := ((Top.C c).mul r.sq).1
    simpa only [add_zero] using (l.sq.add (Top.strict
      (show (P*D).natDegree < n+n by omega))).add (Top.strict
        (show (C c*D^2).natDegree < n+n by omega))
  have i := (simpleQuad b).mul t.sq
  have j := ((((Top.C μ).mul topX).mul l).mul r).mul w
  have e : (X^2+X+C b)*cross P D^2 = C μ*X*P*D*(P^2+P*D+C c*D^2) := cleared a.eqn
  have ne : (n:k)-m ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne g.ne')
  have di := i.exactDeg (by exact mul_ne_zero one_ne_zero (pow_ne_zero _
    (mul_ne_zero (mul_ne_zero ne pd) dd)))
  have dj := j.exactDeg (by simp [a.nz,pd,dd])
  have degEq := di.symm.trans ((congrArg natDegree e).trans dj)
  have h : n = m+1 := by omega
  refine ⟨h,?_⟩
  have u := i.2
  have v := j.2
  rw [← degEq,← e] at v
  have y := u.symm.trans v
  rw [h,Nat.cast_add,Nat.cast_one] at y
  change d = μ*p
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 pd) dd)
  linear_combination y
end RP
end

noncomputable section
namespace RP
open Polynomial
variable {k E : Type} [Field k] [Field E]

variable [CharZero k] {s : k}
def par (s : k) := (2-s)/16
def U (s x : k) := x^2+(5-s)/4*x-s*par s
def V (s x : k) := x^2+(1-s)/4*x-s*par s/5
def W (s x : k) := U s x*V s x+2*x*((2*x+(5-s)/4)*V s x-(2*x+(1-s)/4)*U s x)

lemma parGood (h : s^2 = 5) : good (par s) := by
  unfold good par
  constructor <;> intro e
  · have : s = 2 := by linear_combination -16*e
    rw [this] at h; norm_num at h
  · have : s = -2 := by linear_combination -4*e
    rw [this] at h; norm_num at h

lemma fixedNZ (h : s^2 = 5) (x : k) (z : V s x = 0) : x ≠ 0 ∧ U s x ≠ 0 := by
  constructor
  · rintro rfl
    have n : s ≠ 0 := by intro e; rw [e] at h; norm_num at h
    simp [V,n,(parGood h).1] at z
  · intro t
    have e : x = 4*s*par s/5 := by unfold U at t; unfold V at z; linear_combination t-z
    rw [e] at z
    have a : V s (4*s*par s/5) = (s-1)/80 := by
      unfold V par; ring_nf
      simp only [show s^4 = 25 by linear_combination (s^2+5)*h,
        show s^3 = 5*s by linear_combination s*h,h]
      ring
    rw [a] at z
    have : s = 1 := by linear_combination 80*z
    rw [this] at h; norm_num at h

lemma exchangeCalc (h : s^2 = 5) {x : k} (r : x^2+x+par s = 0) :
    x*U s x^2 = 5*(x+1)*V s x^2 := by
  have e : x^2 = -x-par s := by linear_combination r
  have f : x^3 = x+par s-x*par s := by linear_combination (x-1)*r
  unfold U V; rw [e]; ring_nf
  simp only [f,e]; unfold par; ring_nf
  simp only [show s^4 = 25 by linear_combination (s^2+5)*h,
    show s^3 = 5*s by linear_combination s*h,h]
  ring

set_option maxHeartbeats 2000000 in
lemma fixedCalc (h : s^2 = 5) (x : k) :
    (x^2+x+par s)*W s x^2 = x^2*U s x^4-5*x*U s x^2*V s x^2+25*par s*V s x^4 := by
  unfold W U V par
  ring_nf
  have s3 : s^3 = 5*s := by linear_combination s*h
  have s4 : s^4 = 25 := by linear_combination (s^2+5)*h
  have s5 : s^5 = 25*s := by linear_combination s*s4
  have s6 : s^6 = 125 := by linear_combination s^2*s4+25*h
  have s7 : s^7 = 125*s := by linear_combination s*s6
  have s8 : s^8 = 625 := by linear_combination s^2*s6+125*h
  have s9 : s^9 = 625*s := by linear_combination s*s8
  simp only [s9,s8,s7,s6,s5,s4,s3,h]
  ring
end RP
end

noncomputable section
namespace RP
open Polynomial
variable {k E : Type} [Field k] [Field E]

def up (s : k) := X^2+C ((5-s)/4)*X+C (-(s*par s))
def vp (s : k) := X^2+C ((1-s)/4)*X+C (-(s*par s/5))
def fixed (s : k) : RF k := -Z*U (K s) Z^2/(5*V (K s) Z^2)

lemma mapU (s : k) (ψ : k[X] →+* E) :
    ψ (up s) = U (ψ (C s)) (ψ X) := by
  let φ := ψ.comp C
  unfold up; rw [map_add,map_add,map_pow,map_mul]
  change ψ X^2+φ ((5-s)/4)*ψ X+φ (-(s*par s)) = U (φ s) (ψ X)
  simp only [U,par,map_neg,map_div₀,map_mul,map_add,map_ofNat,sub_eq_add_neg]

lemma mapV (s : k) (ψ : k[X] →+* E) :
    ψ (vp s) = V (ψ (C s)) (ψ X) := by
  let φ := ψ.comp C
  unfold vp; rw [map_add,map_add,map_pow,map_mul]
  change ψ X^2+φ ((1-s)/4)*ψ X+φ (-(s*par s/5)) = V (φ s) (ψ X)
  simp only [V,par,map_neg,map_div₀,map_mul,map_add,map_one,map_ofNat,sub_eq_add_neg]

lemma extZero [CharZero k] (φ : k →+* E) : CharZero E := by
  constructor; intro m n h; apply Nat.cast_injective (R:=k); apply φ.injective
  simpa only [map_natCast] using h

lemma mapSq {s : k} (h : s^2 = 5) (φ : k →+* E) : φ s^2 = 5 := by
  rw [← map_pow,h,map_ofNat]

lemma mapPar (s : k) (φ : k →+* E) : φ (par s) = par (φ s) := by
  simp only [par,map_div₀,map_sub,map_ofNat]

lemma vTop (s : k) : Top (vp s) 2 1 := monicQuad _ _
lemma vnz (s : k) : V (K s) Z ≠ 0 := by
  have e : vp s ≠ 0 := by
    intro z; have := (vTop s).2; simp [z] at this
  have t : emb (vp s) ≠ 0 := RatFunc.algebraMap_ne_zero e
  rw [mapV] at t; exact t

variable [CharZero k] {s : k}
lemma fixedForm (h : s^2 = 5) :
    Presents (fixed s) (-X*up s^2) (5*vp s^2) 5 := by
  have p : Top (up s) 2 1 := monicQuad _ _
  have q : Top (5*vp s^2) 4 5 := by simpa [map_ofNat] using (Top.C (5:k)).mul (vTop s).sq
  have t := (topX (k:=k)).neg.mul p.sq
  refine ⟨?_,t.1,q.1.trans (by decide),Or.inl (by rw [t.2]; norm_num),?_⟩
  · rw [map_mul,map_neg,map_pow,mapU,map_mul,map_ofNat,map_pow,mapV]
    exact (div_mul_cancel₀ _ (mul_ne_zero (by norm_num : (5:RF k) ≠ 0)
      (pow_ne_zero 2 (vnz s)))).symm
  · intro E _ ψ
    let _ := extZero (ψ.comp C)
    rw [map_mul,map_neg,map_pow,mapU,map_mul,map_ofNat,map_pow,mapV]
    by_cases z : V (ψ (C s)) (ψ X) = 0
    · obtain ⟨a,b⟩ := fixedNZ (mapSq h (ψ.comp C)) _ z
      exact Or.inl (mul_ne_zero (neg_ne_zero.mpr a) (pow_ne_zero 2 b))
    exact Or.inr (mul_ne_zero (by norm_num) (pow_ne_zero 2 z))

lemma fixedRead (h : s^2 = 5) (φ : k →+* E) (x : E) :
    atP φ (some x) (fixed s) = project (-x*U (φ s) x^2) (5*V (φ s) x^2) := by
  rw [(fixedForm h).read]
  change project ((eval₂RingHom φ x) _) ((eval₂RingHom φ x) _) = _
  rw [map_mul,map_neg,map_pow,mapU,map_mul,map_ofNat,map_pow,mapV]
  simp

lemma fixedZero (h : s^2 = 5) (φ : k →+* E) :
    atP φ (some 0) (fixed s) = some 0 := by
  let _ := extZero φ
  have e : V (φ s) 0 ≠ 0 := fun z => (fixedNZ (mapSq h φ) 0 z).1 rfl
  rw [fixedRead h,projFin]; simp [e]

lemma exchange (h : s^2 = 5) (φ : k →+* E) {x : E} (r : x^2+x+φ (par s) = 0) :
    atP φ (some x) (fixed s) = some (-1-x) := by
  let _ := extZero φ
  rw [mapPar] at r
  have t := exchangeCalc (mapSq h φ) r
  have e : V (φ s) x ≠ 0 := by
    intro z
    obtain ⟨a,b⟩ := fixedNZ (mapSq h φ) x z
    simp [z,a,b] at t
  rw [fixedRead h,projFin]
  exact ⟨mul_ne_zero (by norm_num) (pow_ne_zero 2 e),by linear_combination -t⟩
end RP
end

noncomputable section
namespace RP
open Polynomial
variable {k E : Type} [Field k] [Field E]

lemma drNeg (x : RF k) : dr (-x) = -dr x := by
  simpa only [zero_sub,derivative_zero] using drSub 0 x
lemma drSq (x : RF k) : dr (x^2) = 2*x*dr x := by rw [sq,derivative_mul]; ring
lemma drQuad (x : RF k) (a d : k) :
    dr (x^2+K a*x-K d) = (2*x+K a)*dr x := by
  rw [drSub,derivative_add,drSq,derivative_mul,derivative_const,derivative_const]; ring

variable [CharZero k] {s : k}
lemma fixedDr (s : k) :
    dr (fixed s) = -U (K s) Z*W (K s) Z/(5*V (K s) Z^3) := by
  have a : dr (U (K s) Z) = 2*Z+(5-K s)/4 := by
    simpa only [U,map_mul,map_div₀,map_sub,map_ofNat,mapPar,derivative_X,mul_one] using
      drQuad Z ((5-s)/4) (s*par s)
  have d : dr (V (K s) Z) = 2*Z+(1-K s)/4 := by
    simpa only [V,map_mul,map_div₀,map_sub,map_one,map_ofNat,mapPar,derivative_X,mul_one] using
      drQuad Z ((1-s)/4) (s*par s/5)
  have e : dr (5 : RF k) = 0 := by simpa only [map_ofNat] using derivative_const (5:k)
  unfold fixed W
  rw [derivative_div _ (mul_ne_zero (by norm_num : (5:RF k) ≠ 0) (pow_ne_zero 2 (vnz s))),
    derivative_mul,derivative_mul,drNeg,derivative_X,drSq,drSq,a,d,e]
  field_simp [vnz]; ring

lemma fixedDiffAux {x b u v w : k} (n : v ≠ 0)
    (h : (x^2+x+b)*w^2 = x^2*u^4-5*x*u^2*v^2+25*b*v^4) :
    cubic b x*(-u*w/(5*v^3))^2 = -5*cubic b (-x*u^2/(5*v^2)) := by
  unfold cubic
  field_simp
  linear_combination x*u^2*h

theorem fixedMap (h : s^2 = 5) : Map (par s) (par s) (-5) (fixed s) := by
  refine ⟨by norm_num,fromPole (fixedForm h) ?_,?_⟩
  · simpa [map_ofNat,Nat.lt_succ_iff] using ((Top.C (5:k)).mul (vTop s).sq).1
  · unfold Diff
    rw [fixedDr,map_neg,map_ofNat,mapPar]
    exact fixedDiffAux (vnz s) (fixedCalc (mapSq h K) Z)
end RP
end

noncomputable section
namespace RP
open Polynomial
variable {k E : Type} [Field k] [Field E]

def half (b : k) : RF k := -(Z^2+Z+K b)/(2*Z)
variable [CharZero k] {b : k}
lemma halfForm (h : good b) : Presents (half b) (-(X^2+X+C b)) (2*X) 2 := by
  have t := (simpleQuad b).neg
  refine ⟨?_,t.1,?_,Or.inl (by rw [t.2]; simp),?_⟩
  · simp only [emb,map_neg,map_add,map_pow,map_mul,map_ofNat,RatFunc.algebraMap_X,
      RatFunc.algebraMap_C]
    exact (div_mul_cancel₀ _ (mul_ne_zero (by norm_num : (2:RF k) ≠ 0) znz)).symm
  · have a : (2*X:k[X]).natDegree ≤ 1 := by
      simp
    omega
  · intro E _ ψ
    let _ := extZero (ψ.comp C)
    have e := (goodMap h (ψ.comp C)).1
    by_cases z : ψ X = 0
    · left; simpa [z] using (show ψ (C b) ≠ 0 from e)
    right; rw [map_mul,map_ofNat]; exact mul_ne_zero (by norm_num) z

lemma halfEq (b : k) : half b = -(Z+1+invMap b)/2 := by
  unfold half invMap; field_simp [znz]

lemma halfMap (h : good b) : Map b (1/4-b) (-2) (half b) := by
  refine ⟨by norm_num,fromPole (halfForm h) ?_,?_⟩
  · simp
  · have e : dr (2:RF k) = 0 := by simpa only [map_ofNat] using derivative_const (2:k)
    unfold Diff half cubic
    rw [derivative_div _ (mul_ne_zero (by norm_num : (2:RF k) ≠ 0) znz),drNeg,
      derivative_add,derivative_add,drSq,derivative_mul,derivative_const,e,derivative_X,
      map_sub,map_div₀,map_one,map_ofNat,map_neg,map_ofNat]
    field_simp [znz]; ring

lemma halfRoot (h : good b) (φ : k →+* E) {r : E} (a : r^2+r+φ b = 0) :
    atP φ (some r) (half b) = some 0 := by
  let _ := extZero φ
  have e : r ≠ 0 := by
    intro z; apply (goodMap h φ).1; simpa [z] using a
  rw [(halfForm h).read,projFin]
  simp [axis,eval₂_pow,e]; linear_combination -a

lemma halfFixed (h : good b) : substR (invNC h) (half b) = half b := by
  rw [halfEq,map_div₀,map_neg,map_add,map_add,subX,map_one,involution h,map_ofNat]; ring

omit [CharZero k] in
lemma invNotId (h : good b) : invMap b ≠ Z := by
  intro e
  have t := invInf h (RingHom.id k)
  rw [e,idRead] at t; contradiction

lemma twoRoots (b : k) (φ : k →+* E) [IsAlgClosed E] :
    ∃ r : E, r^2+r+φ b = 0 := by
  let _ := extZero φ
  obtain ⟨t,e⟩ := IsAlgClosed.exists_pow_nat_eq (1-4*φ b) (by decide : 0 < 2)
  exact ⟨(t-1)/2,by linear_combination e/4⟩
end RP
end

noncomputable section
namespace RP
open Polynomial
variable {k E : Type} [Field k] [Field E]

variable [CharZero k] {b μ : k} {f : RF k}
abbrev pull (h : good b) := substR (poleNC (halfMap h).pole)

lemma reduced (h : good b) (P : k[X]) :
    ∃ a d, emb P = pull h a+Z*pull h d ∧
      substR (invNC h) (emb P) = pull h a+invMap b*pull h d := by
  induction P using Polynomial.induction_on with
  | C x =>
    refine ⟨K x,0,?_⟩
    rw [show emb (C x) = K x from RatFunc.algebraMap_C _]; simp [pull]
  | add P Q i j =>
    obtain ⟨a,d,l,r⟩ := i
    obtain ⟨c,e,m,t⟩ := j
    refine ⟨a+c,d+e,?_⟩
    rw [map_add,map_add,map_add,map_add,l,m]
    rw [← l,← m,r,t,l,m]; constructor <;> ring
  | monomial n x i =>
    obtain ⟨a,d,l,r⟩ := i
    refine ⟨-K b*d,a-(2*Z+1)*d,?_⟩
    rw [pow_succ,← mul_assoc,map_mul emb,map_mul (substR (invNC h)),r,l,
      show emb (X : k[X]) = Z from RatFunc.algebraMap_X,subX]
    simp only [pull,map_mul,map_neg,map_add,map_sub,map_ofNat,map_one,subK,subX]
    simp only [halfEq,invMap]
    constructor <;> field_simp [znz] <;> ring

theorem descend (h : good b) (z : substR (invNC h) f = f) : ∃ R, pull h R = f := by
  obtain ⟨a,d,l,r⟩ := reduced h f.num
  obtain ⟨c,e,m,t⟩ := reduced h f.denom
  have p := coordEq f
  have q := congrArg (substR (invNC h)) p
  rw [r,map_mul,t,z] at q
  rw [l,m] at p
  have dd : pull h d = f*pull h e := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (invNotId h)); linear_combination q-p
  by_cases ne : pull h e = 0
  · have nc := coordNZ f
    rw [m,ne,mul_zero,add_zero] at nc
    rw [dd,ne] at p; simp only [mul_zero,add_zero] at p
    exact ⟨a/c,by rw [map_div₀,div_eq_iff nc]; exact p⟩
  exact ⟨d/e,by rw [map_div₀,div_eq_iff ne]; exact dd⟩

lemma unpull (h : good b) {R : RF k} (a : Map b b μ (pull h R)) :
    Map (1/4-b) b (μ/(-2)) R := by
  refine ⟨div_ne_zero a.nz (by norm_num),?_,?_⟩
  · have e := (poleIff (RingHom.id k) _).mpr a.pole
    rw [pull,atComp,(poleIff _ _).mpr (halfMap h).pole,poleIff] at e; exact e
  · have e := a.eqn
    have d := (halfMap h).eqn
    unfold Diff pull cubic at *
    rw [chain,mul_pow] at e
    apply (pull h).injective
    simp only [pull,map_mul,map_div₀,map_pow,map_add,subK,subX]
    rw [show K (-2:k) = -2 by rw [map_neg,map_ofNat]] at d
    simp only [map_neg,map_ofNat]
    linear_combination ((substR (poleNC (halfMap h).pole) (dr R))^2*d-e)/2
end RP
end

noncomputable section
namespace RP
open Polynomial
variable {k E : Type} [Field k] [Field E]

variable (σ : k →+* E)
def twist : RF k →+* RF E :=
  IsFractionRing.lift (g := emb.comp (mapRingHom σ))
    ((RatFunc.algebraMap_injective E).comp (Polynomial.map_injective σ σ.injective))
lemma twistPoly (P : k[X]) : twist σ (emb P) = emb (P.map σ) :=
  IsFractionRing.lift_algebraMap _ _
lemma twistK (a : k) : twist σ (K a) = K (σ a) := by
  simpa [emb,K] using twistPoly σ (C a)
lemma twistZ : twist σ Z = Z := by simpa [emb,Z] using twistPoly σ X
lemma twistDr (f : RF k) : dr (twist σ f) = twist σ (dr f) := by
  induction f using RatFunc.induction_on with
  | _ P D h =>
    have n : emb (D.map σ) ≠ 0 := RatFunc.algebraMap_ne_zero
      ((Polynomial.map_ne_zero_iff σ.injective).mpr h)
    rw [map_div₀,twistPoly,twistPoly,derivative_div _ n,
      derivative_div _ (RatFunc.algebraMap_ne_zero h)]
    simp only [derivative_polynomial,derivative_map,map_mul,map_sub,map_div₀,map_pow,twistPoly]

lemma twistForm (f : RF k) : Presents (twist σ f) (f.num.map σ) (f.denom.map σ) (deg f) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [← twistPoly,← twistPoly,coordEq,map_mul]
  · exact natDegree_map_le.trans (canonical f).topP
  · exact natDegree_map_le.trans (canonical f).topQ
  · simp only [coeff_map,ne_eq,map_eq_zero_iff _ σ.injective]
    exact (canonical f).full
  · intro L _ ψ; exact (canonical f).prim (ψ.comp (mapRingHom σ))

lemma twistMap {b c μ : k} {f : RF k} (a : Map b c μ f) :
    Map (σ b) (σ c) (σ μ) (twist σ f) := by
  refine ⟨(map_ne_zero_iff _ σ.injective).mpr a.nz,fromPole (twistForm σ f)
    (natDegree_map_le.trans_lt (a.pole.trans_le (canonical f).topP)),?_⟩
  have t := congrArg (twist σ) a.eqn
  unfold Diff cubic at *
  simpa only [map_mul,map_add,map_pow,twistK,twistZ,twistDr] using t

theorem conjugate [CharZero E] {s δ : k} (hs : s^2 = 5) (x y : ℤ)
    {s' δ' : E} (i : σ s = s' ) (j : σ δ = -δ') {f : RF k} {g : RF E}
    (a : Map (par s) (par s) (((x:k)+y*δ)^2) f)
    (d : Map (par s') (par s') (((x:E)-y*δ')^2) g) : twist σ f = g := by
  have t := twistMap σ a
  rw [mapPar,i,map_pow,map_add,map_mul,map_intCast,map_intCast,j,mul_neg,← sub_eq_add_neg] at t
  apply unique _ t d
  rw [← i]; exact parGood (mapSq hs σ)
end RP
end

noncomputable section
namespace RP
open Polynomial
variable {k E : Type} [Field k] [Field E]

variable [CharZero k] {b A B : k} {F G : RF k}
theorem normDegree (hb : good b) (m : ℕ) (hm : 0 < m)
    (f : Map b b (A^2) F) (g : Map b b (B^2) G)
    (n : A*B = (m:k)) (sum : deg F+deg G = 2*m) : deg F = m ∧ deg G = m := by
  obtain ⟨R,h⟩ := multiples hb m hm
  have t := f.comp g
  rw [← mul_pow,n] at t
  have d := congrArg deg (unique hb t h.map)
  rw [degComp,h.degree] at d
  have e : deg F = deg G := by nlinarith [congrArg (fun x : ℕ => x^2) sum]
  omega

lemma natRep {m : ℕ} {x y : ℤ} (h : (m:ℤ) = x^2+5*y^2) :
    m = x.natAbs^2+5*y.natAbs^2 := by
  apply Nat.cast_injective (R:=ℤ)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Int.natAbs_sq,Int.natAbs_sq,h]; norm_num

variable {s δ : k} {m : ℕ} {x y : ℤ}
structure Pair (s δ : k) (m : ℕ) (x y : ℤ) (F G : RF k) : Prop where
  left : Map (par s) (par s) (((x:k)+y*δ)^2) F
  right : Map (par s) (par s) (((x:k)-y*δ)^2) G
  degrees : deg F = m ∧ deg G = m
  witness : ∃ u v, Multiple (par s) x.natAbs u ∧ Multiple (par s) y.natAbs v ∧
    ∃ h : NC (fixed s), Conic (par s) u (substR h v) F G

theorem pair (hs : s^2 = 5) (hd : δ^2 = -5) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : (m:ℤ) = x^2+5*y^2) : ∃ F G, Pair s δ m x y F G := by
  have hb := parGood hs
  obtain ⟨u,hu,au⟩ := signed hb x hx
  obtain ⟨v,hv,av⟩ := signed hb y hy
  have d := (fixedMap hs).comp av
  rw [show (-5:k)*y^2 = ((y:k)*δ)^2 by rw [mul_pow,hd,mul_comm]] at d
  have ne : (x:k)^2 ≠ ((y:k)*δ)^2 := by
    rw [mul_pow,hd]
    have t : x^2 ≠ -5*y^2 := by have : 0 < x^2 := sq_pos_of_ne_zero hx; nlinarith
    rw [mul_comm ((y:k)^2)]; exact_mod_cast t
  obtain ⟨f,g,q⟩ := addPair hb au d ne
  have e := (law hb q).1
  rw [hu.degree,degComp,hv.degree,(fixedForm hs).degree,← natRep h] at e
  have n : ((x:k)+y*δ)*(x-y*δ) = (m:k) := by
    have w : (m:k) = (x:k)^2+5*(y:k)^2 := by
      simpa only [Int.cast_natCast,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
        using congrArg (fun z : ℤ => (z:k)) h
    linear_combination -w-(y:k)^2*hd
  have hm : 0 < m := by rw [natRep h]; have := Int.natAbs_pos.mpr hx; positivity
  exact ⟨_,_,f,g,normDegree hb m hm f g n e,u,v,hu,hv,_,q⟩
end RP
end

noncomputable section
namespace RP
open Polynomial
variable {k E : Type} [Field k] [Field E]

lemma squareMod (n : ℕ) : n^2%4 = n%2 := by
  have h : n^2%4 = (n%4)^2%4 := (Nat.pow_mod _ _ _)
  rw [h]
  have l : n%4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases e : n%4 <;> norm_num <;> omega

variable {p : ℕ} {x y : ℤ}
lemma coordinates (hp : p.Prime) (odd : p%2 = 1) (hp5 : p ≠ 5) {r : ℕ} (hr : r = 1 ∨ r = 2)
    (h : ((r*p:ℕ):ℤ) = x^2+5*y^2) : x ≠ 0 ∧ y ≠ 0 := by
  have w := natRep h
  have l := hp.two_le
  have n : p ∣ x.natAbs^2+5*y.natAbs^2 := w ▸ dvd_mul_left p r
  have f : ¬ p ∣ 5 := fun e => hp5 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp e)
  have small : r*p < p^2 := by
    have : 3 ≤ p := by omega
    rcases hr with rfl|rfl <;> nlinarith
  constructor
  · intro z
    simp only [z,Int.natAbs_zero,zero_pow (by decide : 2 ≠ 0),zero_add] at n w
    have e := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp n).resolve_left f)
    have g : 0 < y.natAbs := Nat.pos_of_ne_zero (by intro a; rw [a] at w; rcases hr with rfl|rfl <;> norm_num at w <;> omega)
    have := Nat.le_of_dvd g e
    nlinarith
  · intro z
    simp only [z,Int.natAbs_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at n w
    have g : 0 < x.natAbs := Nat.pos_of_ne_zero (by intro a; rw [a] at w; rcases hr with rfl|rfl <;> norm_num at w <;> omega)
    have := Nat.le_of_dvd g (hp.dvd_of_dvd_pow n)
    nlinarith

lemma parityOne (odd : p%2 = 1) (h : (p:ℤ) = x^2+5*y^2) :
    x.natAbs%2 ≠ y.natAbs%2 := by
  have := natRep h; have := squareMod x.natAbs; have := squareMod y.natAbs; omega

lemma parityTwo (odd : p%2 = 1) (h : ((2*p:ℕ):ℤ) = x^2+5*y^2) :
    x.natAbs%2 = 1 ∧ y.natAbs%2 = 1 := by
  have := natRep h; have := squareMod x.natAbs; have := squareMod y.natAbs; omega
end RP
end

noncomputable section
namespace RP
open Polynomial
variable {k E : Type} [Field k] [Field E]

variable [CharZero k] {s δ : k} {p : ℕ} {x y : ℤ} {F G : RF k}

lemma Pair.first (h : Pair s δ p x y F G) (hs : s^2 = 5) (a : x.natAbs%2 ≠ y.natAbs%2)
    (φ : k →+* E) : atP φ (some 0) F = some 0 := by
  obtain ⟨u,v,l,r,n,q⟩ := h.witness
  have z : cubic (φ (par s)) 0 = 0 := by simp [cubic]
  have i := l.branch φ _ z
  have j : atP φ (some 0) (substR n v) = if y.natAbs%2 = 1 then some 0 else none := by
    rw [atComp,fixedZero hs]; exact r.branch φ _ z
  by_cases e : x.natAbs%2 = 1
  · rw [if_pos e] at i; rw [if_neg (by omega)] at j
    exact onePole (parGood hs) q.flip φ _ j i
  rw [if_neg e] at i; rw [if_pos (by omega)] at j
  exact onePole (parGood hs) q φ _ i j

lemma Pair.second (h : Pair s δ (2*p) x y F G) (hs : s^2 = 5)
    (a : x.natAbs%2 = 1 ∧ y.natAbs%2 = 1) (φ : k →+* E) :
    atP φ (some 0) F = none ∧
    ∀ r, r^2+r+φ (par s) = 0 → atP φ (some r) F = some 0 := by
  obtain ⟨u,v,l,d,n,q⟩ := h.witness
  have i (r) (e : cubic (φ (par s)) r = 0) : atP φ (some r) u = some r := by
    rw [l.branch φ r e,if_pos a.1]
  have j (r t) (e : atP φ (some r) (fixed s) = some t) (g : cubic (φ (par s)) t = 0) :
      atP φ (some r) (substR n v) = some t := by
    rw [atComp,e,d.branch φ t g,if_pos a.2]
  have z : cubic (φ (par s)) 0 = 0 := by simp [cubic]
  constructor
  · simpa using roots (parGood hs) q φ _ (i _ z) (j _ _ (fixedZero hs φ) z) z z
  intro r e
  have g : cubic (φ (par s)) r = 0 := by rw [cubic,e,mul_zero]
  have f : cubic (φ (par s)) (-1-r) = 0 := by
    unfold cubic; linear_combination (-1-r)*e
  have ne : r ≠ -1-r := by
    intro w
    apply (goodMap (parGood hs) φ).2
    linear_combination 4*e-(2*r+1)*w
  simpa [ne] using roots (parGood hs) q φ _ (i _ g) (j _ _ (exchange hs φ e) f) g f

omit [CharZero k] in
lemma zeroReflect (φ : k →+* E) (f : RF k) (z : atP φ (some 0) f = some 0) :
    atP (RingHom.id k) (some 0) f = some 0 := by
  simpa [atP,projFin,axis,eval₂_at_zero,map_eq_zero_iff _ φ.injective] using z

theorem Pair.quotient (h : Pair s δ (2*p) x y F G) (hs : s^2 = 5)
    (a : x.natAbs%2 = 1 ∧ y.natAbs%2 = 1) :
    ∃ R, pull (parGood hs) R = F ∧ Map (1/4-par s) (par s) ((((x:k)+y*δ)^2)/(-2)) R ∧
      deg R = p ∧ atP (RingHom.id k) (some 0) R = some 0 := by
  have hb := parGood hs
  obtain ⟨R,t⟩ := descend hb (invariant hb hb h.left (h.second hs a (RingHom.id k)).1)
  refine ⟨R,t,unpull hb (t.symm ▸ h.left),?_,?_⟩
  · have d := h.degrees.1
    rw [← t,pull,degComp,(halfForm hb).degree] at d; omega
  · let φ := algebraMap k (AlgebraicClosure k)
    obtain ⟨r,e⟩ := twoRoots (par s) φ
    have v := (h.second hs a φ).2 r e
    rw [← t,pull,atComp,halfRoot hb φ e] at v
    exact zeroReflect φ _ v
end RP
end

noncomputable section
namespace RP
open Polynomial
variable {k E : Type} [Field k] [Field E]

structure Ready (b c μ : k) (p : ℕ) (R : RF k) : Prop where
  source : good b
  target : good c
  solution : Map b c μ R
  degree : deg R = p
  marked : atP (RingHom.id k) (some 0) R = some 0
  translated : R * substR (invNC source) R = K c

variable [CharZero k] {s δ b c μ : k} {p : ℕ} {x y : ℤ}
lemma ready {R : RF k} (hb : good b) (hc : good c) (a : Map b c μ R)
    (d : deg R = p) (z : atP (RingHom.id k) (some 0) R = some 0) : Ready b c μ p R :=
  ⟨hb,hc,a,d,z,translation hb hc a z⟩

lemma Ready.data {R : RF k} (a : Ready b c μ p R) :
    R.num.natDegree = p ∧ R.denom.natDegree+1 = p ∧
    R.num.coeff 0 = 0 ∧ R.denom.coeff 0 ≠ 0 ∧
    R.denom.leadingCoeff = μ*R.num.leadingCoeff ∧
    substR (poleNC (doubleMap a.source).pole) R = substR (poleNC a.solution.pole) (dbl c) := by
  have d := a.degree
  rw [deg,height,max_eq_left a.solution.pole.le] at d
  have z := a.marked
  simp [atP,projFin,axis,eval₂_at_zero,coeff_zero_eq_eval_zero] at z
  obtain ⟨i,j⟩ := leading a.solution
  rw [coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero]
  exact ⟨d,i.symm.trans d,z.2,z.1,j,(commute a.source a.target a.solution).symm⟩

theorem splitOne (hs : s^2 = 5) (hd : δ^2 = -5) (hp : p.Prime)
    (cl : p%20 = 1 ∨ p%20 = 9) (h : (p:ℤ) = x^2+5*y^2) :
    ∃ R, Ready (par s) (par s) (((x:k)+y*δ)^2) p R := by
  have o : p%2 = 1 := by omega
  obtain ⟨i,j⟩ := coordinates hp o (by omega) (r:=1) (.inl rfl)
    (x:=x) (y:=y) (by simpa using h)
  obtain ⟨F,G,a⟩ := pair hs hd i j h
  exact ⟨F,ready (parGood hs) (parGood hs) a.left a.degrees.1
    (a.first hs (parityOne o h) _)⟩

theorem splitTwo (hs : s^2 = 5) (hd : δ^2 = -5) (hp : p.Prime)
    (cl : p%20 = 3 ∨ p%20 = 7) (h : 2*(p:ℤ) = x^2+5*y^2) :
    ∃ R, Ready (par s) (1/4-par s) ((((x:k)+y*δ)^2)/(-2)) p R := by
  have o : p%2 = 1 := by omega
  have w : ((2*p:ℕ):ℤ) = x^2+5*y^2 := by push_cast; exact h
  obtain ⟨i,j⟩ := coordinates hp o (by omega) (.inr rfl) w
  have t : (-s)^2 = 5 := by rwa [neg_sq]
  obtain ⟨F,G,a⟩ := pair t hd i j w
  obtain ⟨R,_,u,d,z⟩ := a.quotient t (parityTwo o w)
  rw [show 1/4-par s = par (-s) by unfold par; ring]
  rw [show 1/4-par (-s) = par s by unfold par; ring] at u
  exact ⟨R,ready (parGood hs) (parGood t) u d z⟩

theorem complexParameters :
    ∃ s δ : ℂ, s^2 = 5 ∧ δ^2 = -5 ∧ starRingEnd ℂ s = s ∧ starRingEnd ℂ δ = -δ := by
  have t : (↑(Real.sqrt 5):ℂ)^2 = 5 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨↑(Real.sqrt 5),↑(Real.sqrt 5)*Complex.I,t,?_,?_,?_⟩
  · rw [mul_pow,t,Complex.I_sq]; ring
  · simp
  · simp
end RP
end

noncomputable section
namespace LR
open Polynomial RP
variable {O k : Type} [CommRing O] [Field k] {p : ℕ}

structure Place (p : ℕ) (O k : Type) [CommRing O] [Field k] where
  ρ : O →+* k
  unit : ∀ a, ρ a ≠ 0 → IsUnit a
  ker : ∀ a, ρ a = 0 ↔ (p:O) ∣ a
  val : ∀ a : O, a ≠ 0 → ∃ n : ℕ, ∃ u : Oˣ, a = (p:O)^n*u
  lift : ∀ (a : O) (t : k), t^2 = ρ a → 2*t ≠ 0 → ∃ z, z^2 = a ∧ ρ z = t

variable [Fact p.Prime] [CharP k p]
lemma witZero : CharZero (WittVector p k) := by
  apply (CharZero.charZero_iff_forall_prime_ne_zero _).mpr
  intro q h e
  have d : p ∣ q := (CharP.cast_eq_zero_iff k p q).mp (by
    simpa only [map_natCast,map_zero] using congrArg WittVector.constantCoeff e)
  have w := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) h).mp d
  subst q
  exact (WittVector.irreducible (k:=k) p).ne_zero e

variable [PerfectRing k p]
def witt (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p] :
    Place p (WittVector p k) k where
  ρ := WittVector.constantCoeff
  unit := WittVector.isUnit_of_coeff_zero_ne_zero
  ker a := by rw [← RingHom.mem_ker,WittVector.ker_constantCoeff,Ideal.mem_span_singleton]
  val := WittVector.exists_eq_pow_p_mul'
  lift a t e n := by
    let I := Ideal.span {(p : WittVector p k)}
    let r : WittVector p k →+* k := WittVector.constantCoeff
    have mem (z) : z ∈ I ↔ r z = 0 := WittVector.mem_span_p_iff_coeff_zero_eq_zero z
    obtain ⟨x,hx⟩ := WittVector.constantCoeff_surjective p t
    change r x = t at hx
    have l : eval x (X^2-C a) ∈ I := by
      rw [mem]; simp only [eval_sub,eval_pow,eval_X,eval_C,map_sub,map_pow,hx,sub_eq_zero]
      exact e
    have u : IsUnit (eval x (derivative (X^2-C a))) := by
      apply WittVector.isUnit_of_coeff_zero_ne_zero
      change r _ ≠ 0
      simpa [derivative_X_pow,hx,one_add_one_eq_two,map_ofNat] using n
    obtain ⟨z,d,v⟩ := HenselianRing.is_henselian (I:=I) _
      (monic_X_pow_sub_C a (by decide : 2 ≠ 0)) x l (u.map _)
    rw [mem,map_sub,hx,sub_eq_zero] at v
    exact ⟨z,by simpa [Polynomial.IsRoot,sub_eq_zero] using d,v⟩

end LR
end

noncomputable section
namespace LR
open Polynomial RP
variable {O k : Type} [CommRing O] [Field k] {p : ℕ}

abbrev cut (p : ℕ) (O : Type) [CommRing O] := Ideal.span {((p:O)^2)}
abbrev Ring2 (p : ℕ) (O : Type) [CommRing O] := O ⧸ cut p O
abbrev q (p : ℕ) : O →+* Ring2 p O := Ideal.Quotient.mk _

lemma qzero (a : O) : q p a = 0 ↔ (p:O)^2 ∣ a :=
  (Ideal.Quotient.eq_zero_iff_mem).trans Ideal.mem_span_singleton
lemma squareZero : (p : Ring2 p O)^2 = 0 := by
  simpa only [map_pow,map_natCast] using (qzero (p:=p) ((p:O)^2)).mpr dvd_rfl

variable (L : Place p O k)
def residue : Ring2 p O →+* k := Ideal.Quotient.lift _ L.ρ (by
  intro a h
  exact (L.ker a).mpr (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0))
    (Ideal.mem_span_singleton.mp h)))

lemma nil (i j : Ring2 p O) (a : residue L i = 0) (b : residue L j = 0) : i*j = 0 := by
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective i
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective j
  change q p u*q p v = 0
  rw [← map_mul,qzero,sq]
  exact mul_dvd_mul ((L.ker u).mp a) ((L.ker v).mp b)

include L in
theorem intFaithful [CharP k p] [CharZero O] [IsDomain O] [Fact p.Prime] (n : ℤ) :
    (n : Ring2 p O) = 0 ↔ (p:ℤ)^2 ∣ n := by
  rw [← map_intCast (q (O:=O) p),qzero]
  constructor
  · intro e
    have aux (m : ℤ) (a : (p:O) ∣ (m:O)) : (p:ℤ) ∣ m := by
      rw [← CharP.intCast_eq_zero_iff k p,← map_intCast L.ρ,L.ker]; exact a
    obtain ⟨m,rfl⟩ := aux n (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) e)
    rw [sq,Int.cast_mul,Int.cast_natCast] at e
    rw [sq]
    have z : (p:O) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    exact mul_dvd_mul_left _ (aux m ((mul_dvd_mul_iff_left z).mp e))
  · rintro ⟨m,rfl⟩; push_cast; exact dvd_mul_right _ _
end LR
end

noncomputable section
namespace LR
open Polynomial RP
variable {O k : Type} [CommRing O] [Field k] {p : ℕ}

variable [CharP k p] [Fact p.Prime] {x y : ℤ} {r : ℕ}
omit [Fact p.Prime] in
lemma small (k : Type) [Field k] [CharP k p] {n : ℕ} (a : 0 < n) (b : n < p) :
    (n:k) ≠ 0 := fun e ↦ b.not_ge (Nat.le_of_dvd a ((CharP.cast_eq_zero_iff k p n).mp e))

omit [Fact p.Prime] in
lemma residuePair (k : Type) [Field k] [CharP k p] (hp : 5 < p)
    (r0 : 0 < r) (r1 : r ≤ 2) (h : (r:ℤ)*p = x^2+5*y^2) :
    (x:k) ≠ 0 ∧ (y:k) ≠ 0 ∧ (-(x:k)/y)^2 = -5 := by
  have f : (5:k) ≠ 0 := by simpa using small k (by decide : 0 < 5) hp
  have e : (x:k)^2+5*(y:k)^2 = 0 := by
    have t := congrArg (fun z : ℤ ↦ (z:k)) h
    push_cast at t
    rw [CharP.cast_eq_zero k p,mul_zero] at t; exact t.symm
  have nz (a : (x:k) = 0) (b : (y:k) = 0) : False := by
    obtain ⟨u,eu⟩ := (CharP.intCast_eq_zero_iff k p x).mp a
    obtain ⟨v,ev⟩ := (CharP.intCast_eq_zero_iff k p y).mp b
    have d : (p:ℤ) ∣ (r:ℤ) := by
      refine ⟨u^2+5*v^2,?_⟩
      apply mul_right_cancel₀ (show (p:ℤ) ≠ 0 by omega)
      rw [h,eu,ev]; ring
    exact (small k r0 (by omega : r < p))
      (by simpa only [Int.cast_natCast] using (CharP.intCast_eq_zero_iff k p r).mpr d)
  have a : (x:k) ≠ 0 := fun t ↦ nz t (by simpa [t,f] using e)
  have b : (y:k) ≠ 0 := fun t ↦ nz (by simpa [t] using e) t
  refine ⟨a,b,?_⟩
  rw [div_pow,neg_sq,div_eq_iff (pow_ne_zero _ b)]
  linear_combination e

lemma deltaFrob (x y : ℤ) (p : ℕ) [Fact p.Prime] [CharP k p] :
    (-(x:k)/y)^p = -(x:k)/y := by
  change frobenius k p _ = _
  rw [map_div₀,map_neg,map_intCast,map_intCast]

lemma sFrob (hp : 5 < p) {s δ : k} (hs : s^2 = 5) (hd : δ^2 = -5)
    (fd : δ^p = δ) : s^p = if p%4 = 1 then s else -s := by
  have f : (5:k) ≠ 0 := by simpa using small k (by decide : 0 < 5) hp
  have n : δ ≠ 0 := by intro t; simp [t,f] at hd
  have o := (Fact.out : p.Prime).eq_two_or_odd
  have j : p = 2*(p/2)+1 := by omega
  have aux (t : k) : t^p = (t^2)^(p/2)*t := by rw [← pow_mul,← pow_succ,← j]
  rw [aux,hd,neg_pow] at fd
  have w := mul_right_cancel₀ n (fd.trans (one_mul δ).symm)
  rw [aux,hs]
  split
  next h =>
    rw [Even.neg_one_pow (show Even (p/2) from ⟨p/4,by omega⟩),one_mul] at w
    rw [w,one_mul]
  next h =>
    rw [Odd.neg_one_pow (show Odd (p/2) from ⟨p/4,by omega⟩),neg_one_mul] at w
    rw [neg_eq_iff_eq_neg.mp w,neg_one_mul]
end LR
end

noncomputable section
namespace LR
open Polynomial RP
variable {O k : Type} [CommRing O] [Field k] {p : ℕ}

variable [CharP k p] [Fact p.Prime] (L : Place p O k)
def param {A : Type} [CommRing A] (s v : A) := (2-s)*v^4

omit [CharP k p] [Fact p.Prime] in
lemma paramSpec {s v : O} (e : 2*v = 1) : 16*param s v = 2-s := by
  have a : (2*v)^4 = 1 := by rw [e,one_pow]
  unfold param; linear_combination (2-s)*a

omit [CharP k p] [Fact p.Prime] in
lemma goodParam {s v : k} (h : s^2 = 5) (e : 2*v = 1) : good (param s v) := by
  have a := paramSpec (s:=s) e
  constructor
  · intro z
    have t : s = 2 := by linear_combination a-16*z
    rw [t] at h
    exact one_ne_zero (by linear_combination -h : (1:k) = 0)
  · intro z
    have t : s = -2 := by linear_combination a-4*z
    rw [t] at h
    exact one_ne_zero (by linear_combination -h : (1:k) = 0)

omit [Fact p.Prime] in
lemma twoNZ (k : Type) [Field k] [CharP k p] (hp : 5 < p) : (2:k) ≠ 0 := by
  simpa using small k (by decide : 0 < 2) (by omega : 2 < p)

omit [Fact p.Prime] in
lemma roots5 (hp : 5 < p) (t : k) (h : t^2 = 5) : ∃ s : O, s^2 = 5 ∧ L.ρ s = t := by
  have f : (5:k) ≠ 0 := by simpa using small k (by decide : 0 < 5) hp
  exact L.lift 5 t (by rwa [map_ofNat]) (mul_ne_zero (twoNZ k hp)
    (by intro z; apply f; simpa [z] using h.symm))

omit [Fact p.Prime] in
include L in
lemma halfExists (hp : 5 < p) : ∃ v : O, 2*v = 1 := by
  exact isUnit_iff_exists_inv.mp (L.unit 2 (by rw [map_ofNat]; exact twoNZ k hp))

omit [Fact p.Prime] in
lemma chosen {r : ℕ} {x y : ℤ} (hp : 5 < p) (a : 0 < r) (b : r ≤ 2)
    (h : (r:ℤ)*p = x^2+5*y^2) :
    ∃ δ : O, δ^2 = -5 ∧ L.ρ δ = -(x:k)/y ∧ IsUnit ((x:O)-y*δ) ∧
      ((x:O)+y*δ)*(x-y*δ) = r*p := by
  obtain ⟨i,j,e⟩ := residuePair k hp a b h
  obtain ⟨δ,d,t⟩ := L.lift (-5) (-(x:k)/y) (by rwa [map_neg,map_ofNat])
    (mul_ne_zero (twoNZ k hp) (div_ne_zero (neg_ne_zero.mpr i) j))
  refine ⟨δ,d,t,L.unit _ ?_,?_⟩
  · rw [map_sub,map_mul,map_intCast,map_intCast,t,mul_div_cancel₀ _ j,sub_neg_eq_add,← two_mul]
    exact mul_ne_zero (twoNZ k hp) i
  · have w := congrArg (fun z : ℤ ↦ (z:O)) h
    push_cast at w
    linear_combination -w-(y:O)^2*d

lemma params {s v δ : O} (hp : 5 < p) (hs : s^2 = 5) (hv : 2*v = 1)
    (hd : δ^2 = -5) (fd : L.ρ δ^p = L.ρ δ) :
    let b := L.ρ (param s v)
    let c := L.ρ (param (if p%4 = 1 then s else -s) v)
    good b ∧ good c ∧ c = b^p := by
  have e : L.ρ s^2 = 5 := by rw [← map_pow,hs,map_ofNat]
  have t := sFrob hp e (δ:=L.ρ δ) (by rw [← map_pow,hd,map_neg,map_ofNat]) fd
  have l : 2*L.ρ v = 1 := by rw [← map_ofNat L.ρ 2,← map_mul,hv,map_one]
  have w : L.ρ v^p = L.ρ v := by
    apply mul_left_cancel₀ (twoNZ k hp)
    have q := congrArg (frobenius k p) l
    rw [map_mul,map_ofNat,map_one] at q
    exact q.trans l.symm
  simp only [param,map_mul,map_sub,map_ofNat,map_pow,apply_ite L.ρ,map_neg,← t]
  refine ⟨goodParam e l,goodParam ?_ l,?_⟩
  · rw [t]; split <;> simpa using e
  · change _ = frobenius k p _
    rw [map_mul,map_sub,map_ofNat,map_pow,show frobenius k p (L.ρ v) = L.ρ v from w]
    rfl
end LR
end

noncomputable section
namespace LR
open Polynomial RP
variable {O k : Type} [CommRing O] [Field k] {p : ℕ}

def Class (p r : ℕ) := (r = 1 ∧ (p%20 = 1 ∨ p%20 = 9)) ∨
  (r = 2 ∧ (p%20 = 3 ∨ p%20 = 7))
def eta (r : ℕ) (A : Type) [CommRing A] : A := if r = 1 then 1 else -2
variable {r : ℕ} {x y : ℤ}
lemma bounds (cl : Class p r) : 0 < r ∧ r ≤ 2 := by unfold Class at cl; omega

lemma multiplier (L : Place p O k) [CharP k p] [IsDomain O] (hp : 5 < p)
    (cl : Class p r) {a b : O} (u : IsUnit b) (e : a*b = r*p) :
    ∃ d : O, IsUnit d ∧ eta r O*d*b^2 = (r:O)^2 ∧ eta r O*((p:O)^2*d) = a^2 := by
  have v : IsUnit (eta r O) := by
    unfold eta; split
    · exact isUnit_one
    exact (L.unit 2 (by rw [map_ofNat]; exact twoNZ k hp)).neg
  have w : IsUnit (r:O) := L.unit _ (by
    rw [map_natCast]; exact small k (bounds cl).1 ((bounds cl).2.trans_lt (by omega)))
  obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp (v.mul (u.pow 2))
  have t : IsUnit z := isUnit_iff_exists_inv.mpr ⟨_,(mul_comm ..).trans hz⟩
  have i : eta r O*((r:O)^2*z)*b^2 = (r:O)^2 := by linear_combination (r:O)^2*hz
  refine ⟨_,(w.pow 2).mul t,i,?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 2 u.ne_zero)
  linear_combination (p:O)^2*i-(a*b+r*p)*e

lemma overField {s v δ μ : k} [CharZero k] (hp : p.Prime) (cl : Class p r)
    (h : (r:ℤ)*p = x^2+5*y^2) (hs : s^2 = 5) (hv : 2*v = 1) (hd : δ^2 = -5)
    (m : eta r k*μ = ((x:k)+y*δ)^2) :
    ∃ f, Ready (param s v) (param (if p%4 = 1 then s else -s) v) μ p f := by
  have l (t : k) : param t v = par t := by
    rw [par,eq_div_iff (by norm_num),mul_comm]; exact paramSpec hv
  rw [l,l]
  rcases cl with ⟨rfl,c⟩|⟨rfl,c⟩
  · rw [if_pos (by omega)]
    simp only [eta,if_true,one_mul] at m
    rw [m]; exact splitOne hs hd hp c (by simpa using h)
  · rw [if_neg (by omega),show par (-s) = 1/4-par s by unfold par; ring]
    norm_num [eta] at m
    have n : μ = ((x:k)+y*δ)^2/(-2) := by
      rw [eq_div_iff (by norm_num)]; linear_combination m
    rw [n]; exact splitTwo hs hd hp c (by simpa using h)

structure Input (L : Place p O k) (b c d v : O) : Prop where
  src : good (L.ρ b)
  tgt : good (L.ρ c)
  compat : L.ρ c = L.ρ b^p
  ud : IsUnit d
  half : 2*v = 1

variable [IsDomain O] [CharZero O] [Fact p.Prime] [CharP k p]
abbrev inc (O : Type) [CommRing O] [IsDomain O] := algebraMap O (FractionRing O)
theorem construct (L : Place p O k) (hp : 5 < p) (cl : Class p r)
    (h : (r:ℤ)*p = x^2+5*y^2) {s v : O} (hs : s^2 = 5) (hv : 2*v = 1) :
    let b := param s v
    let c := param (if p%4 = 1 then s else -s) v
    ∃ d δ : O, Input L b c d v ∧ δ^2 = -5 ∧
      eta r O*d*((x:O)-y*δ)^2 = (r:O)^2 ∧ eta r O*((p:O)^2*d) = ((x:O)+y*δ)^2 ∧
      ∃ f, Ready (inc O b) (inc O c) (inc O ((p:O)^2*d)) p f := by
  obtain ⟨δ,hd,z,u,n⟩ := chosen L hp (bounds cl).1 (bounds cl).2 h
  obtain ⟨d,t,i,j⟩ := multiplier L hp cl u n
  obtain ⟨a,b,e⟩ := params L hp hs hv hd (by rw [z]; exact deltaFrob x y p)
  refine ⟨d,δ,⟨a,b,e,t,hv⟩,hd,i,j,?_⟩
  have l (s : O) : inc O (param s v) = param (inc O s) (inc O v) := by
    simp only [param,map_mul,map_sub,map_ofNat,map_pow]
  rw [l,l,apply_ite (inc O),map_neg]
  apply overField (δ:=inc O δ) Fact.out cl h
  · rw [← map_pow,hs,map_ofNat]
  · simpa only [map_mul,map_ofNat,map_one] using congrArg (inc O) hv
  · rw [← map_pow,hd,map_neg,map_ofNat]
  · simpa only [eta,apply_ite (inc O),map_one,map_neg,map_ofNat,map_mul,map_pow,map_add,
      map_intCast,map_natCast] using congrArg (inc O) j
end LR
end

noncomputable section
namespace LR
open Polynomial RP

variable (p : ℕ) [Fact p.Prime]
def rad : AlgebraicClosure (ZMod p) :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq 5 (by decide : 0 < 2))
abbrev resField := IntermediateField.adjoin (ZMod p) ({rad p} : Set (AlgebraicClosure (ZMod p)))
abbrev Res := ↥(resField p)

instance resFinite : Finite (Res p) := by
  let _ : FiniteDimensional (ZMod p) (Res p) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R:=ZMod p) (rad p))
  exact Module.finite_of_finite (ZMod p)

lemma resRoot : ∃ t : Res p, t^2 = 5 := by
  refine ⟨⟨rad p,IntermediateField.mem_adjoin_simple_self _ _⟩,?_⟩
  apply (resField p).subtype.injective
  rw [map_pow,map_ofNat]
  exact Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq
    (5 : AlgebraicClosure (ZMod p)) (by decide : 0 < 2))

abbrev Integers := WittVector p (Res p)
abbrev atPrime : Place p (Integers p) (Res p) := witt p (Res p)
instance wittChar : CharZero (Integers p) := witZero

theorem concrete (hp : 5 < p) : ∃ s v : Integers p, s^2 = 5 ∧ 2*v = 1 := by
  obtain ⟨t,e⟩ := resRoot p
  obtain ⟨s,h,_⟩ := roots5 (atPrime p) hp t e
  obtain ⟨v,u⟩ := halfExists (atPrime p) hp
  exact ⟨s,v,h,u⟩
end LR
end

noncomputable section
namespace LR
open Polynomial RP
variable {O k : Type} [CommRing O] [Field k] {p : ℕ}

lemma gone (L : Place p O k) (P : O[X]) :
    P.map L.ρ = 0 ↔ C (p:O) ∣ P := by
  rw [C_dvd_iff_dvd_coeff]
  simp only [← L.ker,Polynomial.ext_iff,coeff_map,coeff_zero]

variable [IsDomain O]
open scoped nonZeroDivisors
lemma clearOne (P : (FractionRing O)[X]) :
    ∃ (a : O) (U : O[X]), a ≠ 0 ∧ U.map (inc O) = C (inc O a)*P := by
  obtain ⟨a,n,h⟩ := IsLocalization.integerNormalization_spec O⁰ P
  refine ⟨a,_,nonZeroDivisors.ne_zero n,h.trans ?_⟩
  rw [← smul_eq_C_mul]
  exact (IsScalarTower.algebraMap_smul (FractionRing O) a P).symm

lemma clearBoth (P Q : (FractionRing O)[X]) :
    ∃ (a : FractionRing O) (U V : O[X]), a ≠ 0 ∧
      U.map (inc O) = C a*P ∧ V.map (inc O) = C a*Q := by
  obtain ⟨a,u,i,l⟩ := clearOne P
  obtain ⟨b,v,j,r⟩ := clearOne Q
  refine ⟨inc O (a*b),C b*u,C a*v,
    (map_ne_zero_iff _ (IsFractionRing.injective O _)).mpr (mul_ne_zero i j),?_,?_⟩
  · rw [Polynomial.map_mul,Polynomial.map_C,l,map_mul,map_mul]; ring
  · rw [Polynomial.map_mul,Polynomial.map_C,r,map_mul,map_mul]; ring

variable [CharZero O] [Fact p.Prime] (L : Place p O k)
lemma primitive (P Q : O[X]) (h : Q ≠ 0) :
    ∃ (u : O) (A B : O[X]), u ≠ 0 ∧ P = C u*A ∧ Q = C u*B ∧
      (A.map L.ρ ≠ 0 ∨ B.map L.ρ ≠ 0) := by
  have n : (p:O) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨m,d,w⟩ := L.val _ (leadingCoeff_ne_zero.mpr h)
  change Q.coeff Q.natDegree = _ at w
  clear h
  generalize Q.natDegree = j at w
  induction m generalizing P Q with
  | zero =>
    refine ⟨1,P,Q,one_ne_zero,by simp,by simp,Or.inr ?_⟩
    intro z
    have e := congrArg (fun f : k[X] ↦ f.coeff j) z
    simp only [coeff_map,w,pow_zero,one_mul,coeff_zero] at e
    exact (d.isUnit.map L.ρ).ne_zero e
  | succ m ih =>
    by_cases t : P.map L.ρ ≠ 0 ∨ Q.map L.ρ ≠ 0
    · exact ⟨1,P,Q,one_ne_zero,by simp,by simp,t⟩
    push Not at t
    obtain ⟨A,a⟩ := (gone L P).mp t.1
    obtain ⟨B,b⟩ := (gone L Q).mp t.2
    rw [b,coeff_C_mul,pow_succ',mul_assoc] at w
    obtain ⟨u,D,E,g,l,r,e⟩ := ih A B (mul_left_cancel₀ n w)
    exact ⟨p*u,D,E,mul_ne_zero n g,by rw [a,l,map_mul,mul_assoc],
      by rw [b,r,map_mul,mul_assoc],e⟩
end LR
end

noncomputable section
namespace LR
open Polynomial RP

variable {O F k : Type} [CommRing O] [Field F] [Field k] {i : O →+* F} {r : O →+* k}
def ev (i : O →+* F) : O[X] →+* RF F := emb.comp (mapRingHom i)
lemma evX (i : O →+* F) : ev i X = Z := by simp [ev,emb,Z]
lemma evC (i : O →+* F) (a : O) : ev i (C a) = K (i a) := by simp [ev,emb,K]
lemma evNZ (i : O →+* F) (P : O[X]) : ev i P ≠ 0 ↔ P.map i ≠ 0 :=
  map_ne_zero_iff _ (RatFunc.algebraMap_injective F)
lemma evInj (h : Function.Injective i) : Function.Injective (ev i) :=
  (RatFunc.algebraMap_injective F).comp (Polynomial.map_injective i h)

def Sp (i : O →+* F) (r : O →+* k) (f : RF F) (g : RF k) :=
  ∃ A B : O[X], ev r B ≠ 0 ∧ ev i A = f*ev i B ∧ ev r A = g*ev r B

variable {a b : RF F} {x y : RF k}
lemma specialize (i : O →+* F) (r : O →+* k) (P : O[X]) : Sp i r (ev i P) (ev r P) :=
  ⟨P,1,by simp,by simp,by simp⟩
lemma spC (i : O →+* F) (r : O →+* k) (z : O) : Sp i r (K (i z)) (K (r z)) := by
  simpa only [evC] using specialize i r (C z)
lemma spZ (i : O →+* F) (r : O →+* k) : Sp i r Z Z := by
  simpa only [evX] using specialize i r X
lemma spNat (i : O →+* F) (r : O →+* k) (n : ℕ) : Sp i r n n := by
  simpa only [map_natCast] using specialize i r n

lemma Sp.add (u : Sp i r a x) (v : Sp i r b y) : Sp i r (a+b) (x+y) := by
  obtain ⟨A,B,n,l,h⟩ := u
  obtain ⟨D,E,m,j,t⟩ := v
  refine ⟨A*E+D*B,B*E,by rw [map_mul]; exact mul_ne_zero n m,?_,?_⟩ <;>
    simp only [map_mul,map_add,l,h,j,t] <;> ring
lemma Sp.mul (u : Sp i r a x) (v : Sp i r b y) : Sp i r (a*b) (x*y) := by
  obtain ⟨A,B,n,l,h⟩ := u
  obtain ⟨D,E,m,j,t⟩ := v
  refine ⟨A*D,B*E,by rw [map_mul]; exact mul_ne_zero n m,?_,?_⟩ <;>
    simp only [map_mul,l,h,j,t] <;> ring
lemma Sp.sub (u : Sp i r a x) (v : Sp i r b y) : Sp i r (a-b) (x-y) := by
  obtain ⟨D,E,m,j,t⟩ := v
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact u.add ⟨-D,E,m,by rw [map_neg,j,neg_mul],by rw [map_neg,t,neg_mul]⟩
lemma Sp.sq (u : Sp i r a x) : Sp i r (a^2) (x^2) := by simpa only [pow_two] using u.mul u

lemma Sp.eq (u : Sp i r a x) (v : Sp i r b y) (inj : Function.Injective i) (e : a = b) :
    x = y := by
  obtain ⟨A,B,n,l,h⟩ := u.sub v
  rw [e,sub_self,zero_mul] at l
  have z := (map_eq_zero_iff _ (evInj inj)).mp l
  rw [z,map_zero] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right n)

lemma Sp.div (u : Sp i r a x) (v : Sp i r b y) (inj : Function.Injective i) (n : y ≠ 0) :
    Sp i r (a/b) (x/y) := by
  have z : b ≠ 0 := fun t ↦ n (v.eq (by simpa using spNat i r 0) inj t)
  obtain ⟨D,E,m,j,t⟩ := v
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact u.mul ⟨E,D,by rw [t]; exact mul_ne_zero n m,
    by rw [j,inv_mul_cancel_left₀ z],by rw [t,inv_mul_cancel_left₀ n]⟩

lemma Sp.eval (u : Sp i r a x) (ha : NC a) (hx : NC x) (P : O[X]) :
    Sp i r (substR ha (ev i P)) (substR hx (ev r P)) := by
  induction P using Polynomial.induction_on with
  | C c => rw [evC,evC,subK,subK]; exact spC i r c
  | add P Q p q => simp only [map_add]; exact p.add q
  | monomial n c ih =>
    rw [pow_succ,← mul_assoc,map_mul (ev i),map_mul (ev r),evX,evX,map_mul (substR ha),map_mul (substR hx),subX,subX]
    exact ih.mul u
end LR
end

noncomputable section
namespace LR
open Polynomial RP

variable {O F k : Type} [CommRing O] [Field F] [Field k] {i : O →+* F} {r : O →+* k}
variable {a b : RF F} {x y : RF k}

lemma Sp.comp (s : Sp i r a x) (t : Sp i r b y) (inj : Function.Injective i)
    (ha : NC a) (hx : NC x) : Sp i r (substR ha b) (substR hx y) := by
  obtain ⟨P,Q,n,l,h⟩ := t
  have m : ev i Q ≠ 0 := (map_ne_zero_iff _ (evInj inj)).mpr
    (fun z ↦ n (by rw [z,map_zero]))
  have u := (s.eval ha hx P).div (s.eval ha hx Q) inj
    ((map_ne_zero_iff _ (substR hx).injective).mpr n)
  rw [← map_div₀ (substR ha),← map_div₀ (substR hx),l,h,mul_div_cancel_right₀ _ m,mul_div_cancel_right₀ _ n] at u
  exact u

lemma spInv (r : O →+* k) (inj : Function.Injective i) (c : O) :
    Sp i r (invMap (i c)) (invMap (r c)) :=
  (spC i r c).div (spZ i r) inj znz

lemma bothNZ (inj : Function.Injective i) {P Q : O[X]} {b c : O}
    (hb : good (i b)) (h : good (r b)) (hc : good (r c))
    (t : ev i P = a*ev i Q) (e : a*substR (invNC hb) a = K (i c))
    (u : ev r P ≠ 0 ∨ ev r Q ≠ 0) : ev r P ≠ 0 ∧ ev r Q ≠ 0 := by
  have s := spInv r inj b
  have g := (specialize i r P).mul (s.eval (invNC hb) (invNC h) P)
  have j := ((spC i r c).mul (specialize i r Q)).mul (s.eval (invNC hb) (invNC h) Q)
  have w := g.eq j inj (by rw [t,map_mul,← e]; ring)
  have z (T : O[X]) : ev r T * substR (invNC h) (ev r T) ≠ 0 ↔ ev r T ≠ 0 := by
    simp only [mul_ne_zero_iff,map_ne_zero_iff _ (substR (invNC h)).injective,and_self]
  rw [mul_assoc] at w
  have eq : ev r P ≠ 0 ↔ ev r Q ≠ 0 := by
    rw [← z P,w,mul_ne_zero_iff,z, and_iff_right (kNZ hc.1)]
  exact ⟨u.elim id eq.mpr,u.elim eq.mp id⟩

lemma cube (b : k) : cubic (K b) Z ≠ 0 := by
  have l : X^2+X+C b ≠ 0 := fun t ↦ by have e := (simpleQuad b).2; simp [t] at e
  have z : emb (X^2+X+C b) ≠ 0 := RatFunc.algebraMap_ne_zero l
  simp only [map_add,map_pow,emb,RatFunc.algebraMap_C,RatFunc.algebraMap_X] at z
  exact mul_ne_zero znz z

lemma dblNC (b : k) (h : (4:k) ≠ 0) : NC (dbl b) := by
  have hn : (4:RF k) ≠ 0 := by simpa only [map_ofNat] using kNZ h
  rintro ⟨c,e⟩
  have t : (X^2-C b)^2 = C c*(4*cubic (C b) X) := by
    apply RatFunc.algebraMap_injective k
    simp only [map_mul,map_sub,map_pow,cubic,map_add,map_ofNat,RatFunc.algebraMap_X,
      RatFunc.algebraMap_C]
    exact (div_eq_iff (mul_ne_zero hn (cube b))).mp e
  have f : Top (X^2-C b) 2 1 := by simpa [sub_eq_add_neg] using monicQuad 0 (-b)
  have g : (C c*(4*cubic (C b) X)).natDegree ≤ 3 := by
    simpa [cubic,map_ofNat] using ((Top.C c).mul
      ((Top.C (4:k)).mul (topX.mul (simpleQuad b)))).1
  rw [← t,f.sq.exactDeg (by simp)] at g; omega

lemma spDouble (inj : Function.Injective i) (s : Sp i r a x) (c : O)
    (h : (4:k) ≠ 0) (n : cubic (K (r c)) x ≠ 0) :
    Sp i r ((a^2-K (i c))^2/(4*cubic (K (i c)) a))
      ((x^2-K (r c))^2/(4*cubic (K (r c)) x)) := by
  have t : Sp i r 4 4 := by simpa using spNat i r 4
  have f : (4:RF k) ≠ 0 := by simpa only [map_ofNat] using kNZ h
  exact (s.sq.sub (spC i r c)).sq.div
    (t.mul (s.mul ((s.sq.add s).add (spC i r c)))) inj (mul_ne_zero f n)
end LR
end

noncomputable section
namespace LR
open Polynomial RP

variable {O F k : Type} [CommRing O] [Field F] [Field k] [CharZero F]
  {i : O →+* F} {r : O →+* k} {a : RF F} {x : RF k} {b c : O} {μ : F} {p : ℕ}
lemma constCube {z c : k} (hc : good c) (t : z^2 = c) :
    cubic (K c) (K z) ≠ 0 := by
  have n : z ≠ 0 := by intro e; apply hc.1; rw [← t,e]; simp
  have m : 2*z+1 ≠ 0 := by
    intro e; apply hc.2; rw [← t]; linear_combination (2*z-1)*e
  have f : cubic c z ≠ 0 := by
    rw [cubic,← t,show z^2+z+z^2 = z*(2*z+1) by ring]
    exact mul_ne_zero n (mul_ne_zero n m)
  simpa only [cubic,map_mul,map_add,map_pow] using kNZ f

lemma nonconst (inj : Function.Injective i) (hb : good (r b)) (hc : good (r c))
    (h4 : (4:k) ≠ 0) (h : Ready (i b) (i c) μ p a) (s : Sp i r a x) :
    NC x ∧ substR (dblNC (r b) h4) x = (x^2-K (r c))^2/(4*cubic (K (r c)) x) := by
  have d : Sp i r (dbl (i b)) (dbl (r b)) := spDouble inj (spZ i r) b h4 (cube _)
  have w := d.comp s inj (poleNC (doubleMap h.source).pole) (dblNC (r b) h4)
  have l := h.data.2.2.2.2.2
  change _ = substR (poleNC h.solution.pole) ((Z^2-K (i c))^2/(4*cubic (K (i c)) Z)) at l
  rw [map_div₀,map_pow,map_sub,map_pow,subX,subK,map_mul,map_ofNat] at l
  have t : substR (poleNC h.solution.pole) (cubic (K (i c)) Z) = cubic (K (i c)) a := by
    simp only [cubic,map_mul,map_pow,map_add,subK,subX]
  rw [t] at l
  have aux (n : cubic (K (r c)) x ≠ 0) := w.eq (spDouble inj s c h4 n) inj l
  have nx : NC x := by
    rintro ⟨z,rfl⟩
    have y := (spInv r inj b).comp s inj (invNC h.source) (invNC hb)
    have v := (s.mul y).eq (spC i r c) inj h.translated
    rw [subK,← sq,← map_pow] at v
    have e := aux (constCube hc (K.injective v))
    rw [subK,← map_pow,v,sub_self] at e
    have n : z ≠ 0 := by intro g; apply hc.1; simpa [g] using (show z^2 = r c from K.injective v).symm
    exact n (by simpa using e)
  refine ⟨nx,aux ?_⟩
  have f := (map_ne_zero_iff _ (substR nx).injective).mpr (cube (r c))
  simpa only [cubic,map_mul,map_add,map_pow,subK,subX] using f
end LR
end

noncomputable section
namespace LR
open Polynomial RP
variable {O k : Type} [CommRing O] [Field k] {p : ℕ}

def Wr (P Q : O[X]) := X*P.derivative*Q-P*(X*Q.derivative)
def EQ (b c m : O) (P Q : O[X]) :=
  (X^2+X+C b)*Wr P Q^2 = C m*X*P*Q*(P^2+P*Q+C c*Q^2)

variable {b c m : O} {P Q : O[X]}
lemma eqMap {A : Type} [CommRing A] (r : O →+* A) :
    EQ (r b) (r c) (r m) (P.map r) (Q.map r) ↔
    Polynomial.map r ((X^2+X+C b)*Wr P Q^2) =
      Polynomial.map r (C m*X*P*Q*(P^2+P*Q+C c*Q^2)) := by
  simp only [EQ,Wr,derivative_map,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,
    Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]

lemma EQ.scale (h : EQ b c m P Q) (a : O) : EQ b c m (C a*P) (C a*Q) := by
  unfold EQ Wr at *
  rw [Polynomial.derivative_mul,Polynomial.derivative_mul,derivative_C]
  linear_combination C a^4*h

lemma vanishing [CharP k p] (r : O →+* k) (h : EQ b c ((p:O)^2*m) P Q) :
    (P.map r).derivative*Q.map r-P.map r*(Q.map r).derivative = 0 := by
  have e := (eqMap r).mpr (congrArg (Polynomial.map r) h)
  unfold EQ at e
  rw [map_mul r,map_pow r,map_natCast,CharP.cast_eq_zero k p,zero_pow (by decide : 2 ≠ 0),
    zero_mul,map_zero,zero_mul,zero_mul,zero_mul,zero_mul] at e
  have n : X^2+X+C (r b) ≠ 0 := by
    intro z; have w := (simpleQuad (r b)).2; simp [z] at w
  have w := sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left n)
  apply mul_left_cancel₀ (X_ne_zero (R:=k))
  unfold Wr at w; linear_combination w

variable [IsDomain O] {f : RF (FractionRing O)} {a : FractionRing O}
structure Scaled (f : RF (FractionRing O)) (P Q : O[X]) (a : FractionRing O) : Prop where
  nz : a ≠ 0
  num : P.map (inc O) = C a*f.num
  den : Q.map (inc O) = C a*f.denom

lemma Scaled.data (s : Scaled f P Q a)
    (h : Ready (inc O b) (inc O c) (inc O m) p f) [CharZero O] :
    EQ b c m P Q ∧ P.natDegree = p ∧ Q.natDegree < p ∧ P.coeff 0 = 0 ∧
      ev (inc O) P = f*ev (inc O) Q := by
  have inj := IsFractionRing.injective O (FractionRing O)
  obtain ⟨l,r,z,_⟩ := h.data
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply Polynomial.map_injective _ inj
    rw [← eqMap,s.num,s.den]
    exact EQ.scale (show EQ _ _ _ f.num f.denom from cleared h.solution.eqn) a
  · rw [← natDegree_map_eq_of_injective inj,s.num,natDegree_C_mul s.nz,l]
  · rw [← natDegree_map_eq_of_injective inj,s.den,natDegree_C_mul s.nz]; omega
  · apply inj
    rw [← coeff_map,s.num,coeff_C_mul,z,mul_zero,map_zero]
  · change emb (P.map (inc O)) = f*emb (Q.map (inc O))
    rw [s.num,s.den,map_mul,map_mul,coordEq]; ring

variable [CharZero O] [Fact p.Prime] (L : Place p O k)
theorem scaled (L : Place p O k) (f : RF (FractionRing O)) :
    ∃ (a : FractionRing O) (P Q : O[X]), Scaled f P Q a ∧ (ev L.ρ P ≠ 0 ∨ ev L.ρ Q ≠ 0) := by
  obtain ⟨a,U,V,n,l,r⟩ := clearBoth (O:=O) f.num f.denom
  have z : V ≠ 0 := by
    intro e
    rw [e,Polynomial.map_zero] at r
    exact mul_ne_zero (C_ne_zero.mpr n) f.denom_ne_zero r.symm
  obtain ⟨u,P,Q,g,i,j,e⟩ := primitive L U V z
  have m := (map_ne_zero_iff _ (IsFractionRing.injective O (FractionRing O))).mpr g
  refine ⟨a/(inc O u),P,Q,⟨div_ne_zero n m,?_,?_⟩,by rw [evNZ,evNZ]; exact e⟩
  · rw [i,Polynomial.map_mul,Polynomial.map_C] at l
    apply mul_left_cancel₀ (C_ne_zero.mpr m)
    rw [l,← mul_assoc,← map_mul,mul_div_cancel₀ _ m]
  · rw [j,Polynomial.map_mul,Polynomial.map_C] at r
    apply mul_left_cancel₀ (C_ne_zero.mpr m)
    rw [r,← mul_assoc,← map_mul,mul_div_cancel₀ _ m]
end LR
end

noncomputable section
namespace LR
open Polynomial RP

variable {k : Type} [Field k] {p : ℕ} [CharP k p] {A B : k[X]}
lemma gap (h : A.derivative = 0) (n : ℕ) (a : 0 < n) (b : n < p) : A.coeff n = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    have e := congrArg (fun P : k[X] ↦ P.coeff n) h
    simp only [coeff_derivative,coeff_zero] at e
    exact (mul_eq_zero.mp e).resolve_right (by simpa using small k a b)

lemma flat (h : A.derivative = 0) (d : A.natDegree < p) : A = C (A.coeff 0) := by
  ext n
  by_cases z : n = 0
  · simp [z]
  rw [coeff_C,if_neg z]
  by_cases b : n < p
  · exact gap h n (by omega) b
  exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma noLoss (a : A ≠ 0) (b : B ≠ 0) (d : A.natDegree ≤ p) (l : B.natDegree < p)
    (n : NC (emb A/emb B)) (t : A.derivative*B-A*B.derivative = 0) :
    A.natDegree = p ∧ A.derivative = 0 ∧ B.derivative = 0 := by
  let f := emb A/emb B
  have u : f.num ∣ A := (RatFunc.num_dvd a).mpr ⟨B,b,rfl⟩
  have v : f.denom ∣ B := (RatFunc.denom_dvd b).mpr ⟨A,rfl⟩
  have z : dr f = 0 := by unfold f; rw [dr_div A B b,t,map_zero,zero_div]
  obtain ⟨i,j⟩ := derivatives_zero_of_cross f.isCoprime_num_denom ((dr_eq_zero_iff f).mp z)
  have g : f.num.natDegree = p := by
    apply le_antisymm ((natDegree_le_of_dvd u a).trans d)
    by_contra! w
    have m := flat i w
    have r := flat j ((natDegree_le_of_dvd v b).trans_lt l)
    apply n
    refine ⟨f.num.coeff 0/f.denom.coeff 0,?_⟩
    change f = _
    calc
      f = emb f.num / emb f.denom := f.num_div_denom.symm
      _ = _ := by rw [m,r,map_div₀]; simp [emb,K]
  obtain ⟨P,e⟩ := u
  have nu := left_ne_zero_of_mul (show f.num*P ≠ 0 by rwa [← e])
  have np := right_ne_zero_of_mul (show f.num*P ≠ 0 by rwa [← e])
  have w := congrArg natDegree e
  rw [natDegree_mul nu np,g] at w
  have c := eq_C_of_natDegree_eq_zero (show P.natDegree = 0 by omega)
  have da : A.derivative = 0 := by
    rw [e,c,Polynomial.derivative_mul,i,derivative_C]; ring
  rw [da,zero_mul,zero_sub,neg_eq_zero] at t
  exact ⟨by omega,da,(mul_eq_zero.mp t).resolve_left a⟩

lemma monomialPair (a : A ≠ 0) (b : B ≠ 0) (d : A.natDegree ≤ p) (l : B.natDegree < p)
    (n : NC (emb A/emb B)) (t : A.derivative*B-A*B.derivative = 0) (z : A.coeff 0 = 0) :
    ∃ u v : k, u ≠ 0 ∧ v ≠ 0 ∧ A = C u*X^p ∧ B = C v := by
  obtain ⟨g,i,j⟩ := noLoss a b d l n t
  have q := flat j l
  refine ⟨A.coeff p,B.coeff 0,by rw [← g]; exact leadingCoeff_ne_zero.mpr a,
    by intro e; rw [q,e,map_zero] at b; contradiction,?_,q⟩
  ext m
  by_cases h : m = p
  · simp [h]
  rw [coeff_C_mul,coeff_X_pow]; simp only [h,if_false,mul_zero]
  by_cases e : m = 0
  · exact e ▸ z
  by_cases l : m < p
  · exact gap i m (by omega) l
  exact coeff_eq_zero_of_natDegree_lt (by omega)
end LR
end

noncomputable section
namespace LR
open Polynomial RP

variable {k : Type} [Field k] {p : ℕ} {a b c : k}

lemma compareLinear (n : c ≠ 0)
    (e : C a^2*(X^2-C c)^2*((C a*X)^2+C a*X+C c) =
      ((C a*X)^2-C c)^2*(X^2+X+C c)) : a = 1 := by
  have q := congrArg (eval (0:k)) e
  simp [eval_mul,eval_pow] at q
  have w : a^2 = 1 := by
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 n) n)
    linear_combination c*(q.resolve_right n)
  have t := congrArg (fun P : k[X] ↦ eval 0 P.derivative) e
  simp [Polynomial.derivative_mul,derivative_pow,eval_mul,eval_pow] at t
  rw [w] at t
  apply mul_left_cancel₀ (pow_ne_zero 2 n); linear_combination t

lemma rigidity {Y : RF k} (h : NC Y) (g : NC (K a*Y)) 
    (v : c ≠ 0) (h4 : (4:k) ≠ 0)
    (e : K a*((Y^2-K c)^2/(4*cubic (K c) Y)) =
      ((K a*Y)^2-K c)^2/(4*cubic (K c) (K a*Y))) : a = 1 := by
  have n : (4:RF k) ≠ 0 := by simpa only [map_ofNat] using kNZ h4
  have m {f : RF k} (w : NC f) : 4*cubic (K c) f ≠ 0 := by
    apply mul_ne_zero n
    simpa only [cubic,map_mul,map_add,map_pow,subK,subX] using
      (map_ne_zero_iff _ (substR w).injective).mpr (cube c)
  rw [← mul_div_assoc,div_eq_div_iff (m h) (m g)] at e
  apply compareLinear v
  apply RatFunc.algebraMap_injective k
  apply (substR h).injective
  simp only [map_mul,map_add,map_sub,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X,
    show ∀ x : k, substR h (RatFunc.C x) = K x from subK h,
    show substR h RatFunc.X = Y from subX h]
  apply mul_left_cancel₀ (mul_ne_zero n (ncNZ h))
  unfold cubic at e; linear_combination e

lemma scalar [Fact p.Prime] [CharP k p] (h4 : (4:k) ≠ 0) (v : c ≠ 0) (h : c = b^p)
    (g : NC (K a*Z^p))
    (e : substR (dblNC b h4) (K a*Z^p) =
      ((K a*Z^p)^2-K c)^2/(4*cubic (K c) (K a*Z^p))) : a = 1 := by
  have n : NC ((Z:RF k)^p) := by
    rintro ⟨t,d⟩; exact g ⟨a*t,by rw [d,map_mul]⟩
  have f : dbl b^p = (((Z:RF k)^p)^2-K c)^2/(4*cubic (K c) (Z^p)) := by
    change frobenius (RF k) p (dbl b) = _
    have r : frobenius (RF k) p (K b) = K c := by rw [h,map_pow]; rfl
    simp only [dbl,cubic,map_div₀,map_pow,map_add,map_sub,map_ofNat,map_mul,r]
    rfl
  rw [map_mul,subK,map_pow,subX,f] at e
  exact rigidity n g v h4 e
end LR
end

noncomputable section
namespace LR
open Polynomial RP
variable {O k : Type} [CommRing O] [Field k] {p : ℕ}
variable [IsDomain O] [CharZero O] [Fact p.Prime] [CharP k p] (L : Place p O k)

structure Reduced (L : Place p O k) (b c d : O) (P Q : O[X]) : Prop where
  eqn : EQ b c ((p:O)^2*d) P Q
  top : P.natDegree = p
  bot : Q.natDegree < p
  mark : P.coeff 0 = 0
  rp : P.map L.ρ = X^p
  rq : Q.map L.ρ = 1

variable {L} {b c d v : O} {P Q : O[X]} {f : RF (FractionRing O)}
omit [Fact p.Prime] [CharP k p] in
lemma normalizeUnit (e : EQ b c ((p:O)^2*d) P Q) (t : P.natDegree = p) (l : Q.natDegree < p)
    (z : P.coeff 0 = 0) {u : k} (n : u ≠ 0) (a : P.map L.ρ = C u*X^p) (w : Q.map L.ρ = C u) :
    ∃ A B, Reduced L b c d A B := by
  have r : L.ρ (Q.coeff 0) = u := by rw [← coeff_map,w,coeff_C_zero]
  obtain ⟨j,g⟩ := isUnit_iff_exists_inv.mp (L.unit _ (show L.ρ (Q.coeff 0) ≠ 0 by rw [r]; exact n))
  have m : j ≠ 0 := by intro i; simp [i] at g
  have y : L.ρ j*u = 1 := by rw [← r,← map_mul,mul_comm,g,map_one]
  refine ⟨C j*P,C j*Q,e.scale j,by rw [natDegree_C_mul m,t],
    by rwa [natDegree_C_mul m],by rw [coeff_C_mul,z,mul_zero],?_,?_⟩
  · rw [Polynomial.map_mul,Polynomial.map_C,a,← mul_assoc,← map_mul,y,map_one,one_mul]
  · rw [Polynomial.map_mul,Polynomial.map_C,w,← map_mul,y,map_one]

theorem goodReduction (hp : 5 < p) (h : Input L b c d v)
    (a : Ready (inc O b) (inc O c) (inc O ((p:O)^2*d)) p f) :
    ∃ P Q, Reduced L b c d P Q := by
  obtain ⟨t,P,Q,s,u⟩ := scaled L f
  obtain ⟨e,i,j,z,l⟩ := s.data a
  have inj : Function.Injective (inc O) := IsFractionRing.injective O _
  obtain ⟨m,n⟩ := bothNZ inj a.source h.src h.tgt l a.translated u
  have w : Sp (inc O) L.ρ f (ev L.ρ P / ev L.ρ Q) :=
    ⟨P,Q,n,l,(div_mul_cancel₀ _ n).symm⟩
  have h4 : (4:k) ≠ 0 := by simpa using small k (by decide : 0 < 4) (by omega : 4 < p)
  obtain ⟨r,y⟩ := nonconst inj h.src h.tgt h4 a w
  obtain ⟨A,B,_,bn,g,o⟩ := monomialPair ((evNZ _ _).mp m) ((evNZ _ _).mp n)
    (natDegree_map_le.trans i.le) (natDegree_map_le.trans_lt j) r (vanishing L.ρ e)
    (by rw [coeff_map,z,map_zero])
  have eq : ev L.ρ P / ev L.ρ Q = K (A/B)*Z^p := by
    change emb (P.map L.ρ) / emb (Q.map L.ρ) = _
    rw [g,o,map_mul,map_pow,map_div₀]
    simp only [emb,RatFunc.algebraMap_X,RatFunc.algebraMap_C,K,Z]; ring
  rw [eq] at r y
  have q := scalar h4 h.tgt.1 h.compat r y
  rw [div_eq_one_iff_eq bn] at q
  apply normalizeUnit e i j z bn _ o
  rwa [← q]
end LR
end

noncomputable section
namespace LR
open Polynomial RP
variable {O k : Type} [CommRing O] [Field k] {p : ℕ}

open Pilot LaurentPolynomial
lemma readPoly (P : O[X]) (i : ℤ) :
    atX i (toLaurent P) = if i < 0 then 0 else P.coeff i.toNat := by
  induction P using Polynomial.induction_on' with
  | add P Q u v =>
    rw [map_add,map_add,u,v,coeff_add]; split <;> simp
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,toLaurent_C_mul_X_pow,scalarX,
      ← mul_one (T (n:ℤ) : Pilot.L O),shiftX,oneX, C_mul_X_pow_eq_monomial,coeff_monomial]
    split_ifs <;> simp_all <;> omega

lemma thetaPoly (P : O[X]) : toLaurent (X*P.derivative) = theta (toLaurent P) := by
  apply extX; intro i
  rw [theta_at,readPoly,readPoly]
  split
  · rw [mul_zero]
  next h =>
    have t : i = (i.toNat:ℤ) := by omega
    conv => rhs; lhs; rw [t]
    cases i.toNat with
    | zero => simp
    | succ j => rw [coeff_X_mul,coeff_derivative]; push_cast; ring

lemma supportP {P : O[X]} {i : ℤ} (h : i < 0 ∨ (P.natDegree:ℤ) < i) :
    atX i (toLaurent P) = 0 := by
  rw [readPoly]; split
  · rfl
  exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma correction (D : Place p O k) {P Q : O[X]} (h : P.map D.ρ = Q.map D.ρ) :
    ∃ J, toLaurent P = toLaurent Q + (p:Pilot.L O)*J := by
  obtain ⟨U,e⟩ := (gone D (P-Q)).mp (by rw [Polynomial.map_sub,h,sub_self])
  refine ⟨toLaurent U,?_⟩
  rw [show P = Q + Polynomial.C (p:O)*U by rw [← e]; ring,
    map_add,map_mul,toLaurent_C,map_natCast]

variable {D : Place p O k} {P Q : O[X]} {b c d : O}
lemma marked (h : Reduced D b c d P Q) :
    ∃ a : Marked p O, a.P = toLaurent P ∧ a.Q = toLaurent Q := by
  obtain ⟨U,i⟩ := correction D (P:=P) (Q:=X^p) (by rw [h.rp,Polynomial.map_pow,Polynomial.map_X])
  obtain ⟨V,j⟩ := correction D (P:=Q) (Q:=1) (by rw [h.rq,Polynomial.map_one])
  rw [toLaurent_X_pow] at i
  rw [map_one] at j
  refine ⟨⟨toLaurent P,toLaurent Q,T (-(p:ℤ))*U,V,?_,j,?_,?_,?_⟩,rfl,rfl⟩
  · rw [i,mul_add,mul_one,mul_left_comm _ (p:Pilot.L O),← mul_assoc (T _),← T_add,
      add_neg_cancel,T_zero,one_mul]
  · intro r e; rw [readPoly]; split
    · rfl
    rw [show r.toNat = 0 by omega,h.mark]
  · intro r e; apply supportP; rw [h.top]; omega
  · intro r e; apply supportP; have := h.bot; omega
end LR
end

noncomputable section
namespace LR
open Polynomial RP
variable {O k : Type} [CommRing O] [Field k] {p : ℕ}

open Pilot LaurentPolynomial
variable {D : Place p O k} {P Q : O[X]} {b c d v : O}
lemma exactPair (h : Reduced D b c d P Q) : ∃ a : Marked p O, Exact a b c d := by
  obtain ⟨a,i,j⟩ := marked h
  have w := congrArg (toLaurent : O[X] →+* Pilot.L O) h.eqn
  unfold Wr at w
  rw [map_mul,map_add,map_add,map_pow,toLaurent_X,toLaurent_C,map_pow,map_sub,
    map_mul,thetaPoly,map_mul,thetaPoly] at w
  simp only [map_mul,map_pow,map_add,toLaurent_X,toLaurent_C,map_natCast] at w
  have e : (T 1 : Pilot.L O)*cubicH b =
      T 1^2+T 1+LaurentPolynomial.C b := by
    have l : (T 1 : Pilot.L O)*T (-1) = 1 := by rw [← T_add]; norm_num
    unfold cubicH; linear_combination LaurentPolynomial.C b*l
  refine ⟨a,?_⟩
  unfold Exact; rw [i,j]

  have u : IsUnit (T 1 : Pilot.L O) :=
    isUnit_iff_exists_inv.mpr ⟨T (-1),by rw [← T_add]; norm_num⟩
  apply u.mul_left_cancel

  rw [← mul_assoc,e]
  linear_combination w

variable [IsDomain O] [CharZero O] [Fact p.Prime] [CharP k p]
theorem invoke {f : RF (FractionRing O)} (hp : 5 < p) (h : Input D b c d v)
    (a : Ready (inc O b) (inc O c) (inc O ((p:O)^2*d)) p f) :
    gaussJ p (q p b) (q p v)^2 * q p d = 1 := by
  obtain ⟨_,_,t⟩ := goodReduction hp h a
  obtain ⟨A,e⟩ := exactPair t
  have o := (Fact.out : p.Prime).eq_two_or_odd
  have pm : p = 2*(p/2)+1 := by omega
  exact cm pm A b c d e (q p) (residue D) squareZero (nil D) h.compat
    (h.ud.map _) _ (by simpa only [map_mul,map_ofNat,map_one] using congrArg (q p) h.half)
end LR
end

noncomputable section
namespace LR
open Polynomial RP
variable {O k : Type} [CommRing O] [Field k] {p : ℕ}
variable [IsDomain O] [CharZero O] [Fact p.Prime] [CharP k p] (L : Place p O k)

variable {r : ℕ} {x y : ℤ}
def gauss (p : ℕ) (s v : O) := Pilot.gaussJ p (q p (param s v)) (q p v)
def Eval (p r : ℕ) (x y : ℤ) (s v : O) :=
  ∃ d δ : O, IsUnit d ∧ δ^2 = -5 ∧
    eta r O*d*((x:O)-y*δ)^2 = (r:O)^2 ∧ eta r O*((p:O)^2*d) = ((x:O)+y*δ)^2 ∧
    gauss p s v^2*q p d = 1

include L in
theorem localGauss (hp : 5 < p) (cl : Class p r) (h : (r:ℤ)*p = x^2+5*y^2)
    {s v : O} (hs : s^2 = 5) (hv : 2*v = 1) : Eval p r x y s v := by
  obtain ⟨d,δ,A,g,t,w,f,a⟩ := construct L hp cl h hs hv
  exact ⟨d,δ,A.ud,g,t,w,invoke hp A a⟩

theorem splitGauss (p : ℕ) [Fact p.Prime] (hp : 5 < p) :
    ∃ s v : Integers p, s^2 = 5 ∧ 2*v = 1 ∧
      ∀ (r : ℕ) (x y : ℤ), Class p r → (r:ℤ)*p = x^2+5*y^2 → Eval p r x y s v := by
  obtain ⟨s,v,a,b⟩ := concrete p hp
  exact ⟨s,v,a,b,fun _ _ _ cl h ↦ localGauss (atPrime p) hp cl h a b⟩
end LR
end

noncomputable section
namespace LR
open Polynomial
variable {O k : Type} [CommRing O] [IsDomain O] [Field k] {p : ℕ}
  [CharZero O] [Fact p.Prime] {L : Place p O k} {P Q : O[X]} {m n : ℕ}

def Minimum (p : ℕ) (P : O[X]) (m : ℕ) :=
  C ((p:O)^m) ∣ P ∧ ¬ C ((p:O)^(m+1)) ∣ P

lemma minimumIff (L : Place p O k) :
    Minimum p P m ↔ ∃ A : O[X], P = C ((p:O)^m)*A ∧ A.map L.ρ ≠ 0 := by
  have z : C ((p:O)^m) ≠ 0 := C_ne_zero.mpr
    (pow_ne_zero m (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
  unfold Minimum
  rw [pow_succ,map_mul]
  constructor
  · rintro ⟨⟨A,e⟩,h⟩
    exact ⟨A,e,fun t ↦ h (e ▸ mul_dvd_mul_left _ ((gone L A).mp t))⟩
  · rintro ⟨A,rfl,n⟩
    exact ⟨dvd_mul_right _ _,fun t ↦ n ((gone L A).mpr ((mul_dvd_mul_iff_left z).mp t))⟩

theorem gaussMinimum (L : Place p O k) (h : P ≠ 0) : ∃ m, Minimum p P m := by
  obtain ⟨u,A,B,n,i,j,t⟩ := primitive L 0 P h
  have e : A = 0 := (mul_eq_zero.mp i.symm).resolve_left (C_ne_zero.mpr n)
  have nz := t.resolve_left (by simp [e])
  obtain ⟨m,w,l⟩ := L.val u n
  refine ⟨m,(minimumIff L).mpr ⟨C (w:O)*B,?_,?_⟩⟩
  · rw [j,l,map_mul,mul_assoc]
  · rw [Polynomial.map_mul,Polynomial.map_C]
    exact mul_ne_zero (C_ne_zero.mpr (w.isUnit.map L.ρ).ne_zero) nz

theorem gaussProduct (L : Place p O k) (a : Minimum p P m) (b : Minimum p Q n) :
    Minimum p (P*Q) (m+n) := by
  obtain ⟨A,l,i⟩ := (minimumIff L).mp a
  obtain ⟨B,r,j⟩ := (minimumIff L).mp b
  apply (minimumIff L).mpr
  exact ⟨A*B,by rw [l,r,pow_add,map_mul]; ring,by rw [Polynomial.map_mul]; exact mul_ne_zero i j⟩
end LR
end

noncomputable section
namespace LR
open Polynomial RP
variable {O k : Type} [CommRing O] [Field k] {p : ℕ}

variable {s v : O} {r : ℕ} {x y : ℤ}

lemma normEnd (h : (r:ℤ)*p = x^2+5*y^2) (a : Eval p r x y s v) :
    gauss p s v^2*(r:Ring2 p O)^2 =
      q p (eta r O)*(4*(x:Ring2 p O)^2-2*r*p) := by
  obtain ⟨d,δ,_,hd,t,w,j⟩ := a
  have e := congrArg (fun z : ℤ ↦ (z:O)) h
  push_cast at e
  have i : ((x:O)-y*δ)^2 = 4*x^2-2*r*p-eta r O*((p:O)^2*d) := by
    linear_combination 2*e+2*(y:O)^2*hd+w
  rw [i] at t
  have l := congrArg (q p) t
  simp only [map_mul,map_natCast,map_intCast,map_pow,map_sub,map_ofNat,squareZero,
    zero_mul,mul_zero,sub_zero] at l
  rw [← l]
  linear_combination q p (eta r O)*(4*(x:Ring2 p O)^2-2*r*p)*j

lemma firstEnd (h : (p:ℤ) = x^2+5*y^2) (a : Eval p 1 x y s v) :
    gauss p s v^2 = 4*(x:Ring2 p O)^2-2*p := by
  simpa [eta] using normEnd (by simpa using h) a

lemma secondEnd (h : 2*(p:ℤ) = x^2+5*y^2) (a : Eval p 2 x y s v) (hv : 2*v = 1) :
    gauss p s v^2 = -2*(x:Ring2 p O)^2+2*p := by
  have t := normEnd (by simpa using h) a
  norm_num [eta,map_ofNat] at t
  have u : IsUnit (2:Ring2 p O) := isUnit_iff_exists_inv.mpr
    ⟨q p v,by simpa only [map_mul,map_ofNat,map_one] using congrArg (q p) hv⟩
  apply (u.pow 2).mul_right_cancel
  linear_combination t

theorem splitSquares (p : ℕ) [Fact p.Prime] (hp : 5 < p) :
    ∃ s v : Integers p, s^2 = 5 ∧ 2*v = 1 ∧
    (∀ x y : ℤ, (p%20 = 1 ∨ p%20 = 9) → (p:ℤ) = x^2+5*y^2 →
      gauss p s v^2 = 4*(x:Ring2 p (Integers p))^2-2*p) ∧
    (∀ x y : ℤ, (p%20 = 3 ∨ p%20 = 7) → 2*(p:ℤ) = x^2+5*y^2 →
      gauss p s v^2 = -2*(x:Ring2 p (Integers p))^2+2*p) := by
  obtain ⟨s,v,hs,hv,a⟩ := splitGauss p hp
  exact ⟨s,v,hs,hv,fun x y c h ↦ firstEnd h (a 1 x y (.inl ⟨rfl,c⟩) (by simpa using h)),
    fun x y c h ↦ secondEnd h (a 2 x y (.inr ⟨rfl,c⟩) (by simpa using h)) hv⟩

theorem integerDescent (p : ℕ) [Fact p.Prime] (n : ℤ) :
    (n : Ring2 p (Integers p)) = 0 ↔ (p:ℤ)^2 ∣ n := intFaithful (atPrime p) n
end LR
end

section
/-!
# Transport (P14), §7: the exact finite Legendre square

`C_n(M) = [X^n](aX+b)^n(cX+d)^n`.
* `Cn_expand`: `C_n(M) = Σ_i C(n,i)² (ad)^i (bc)^{n-i}`;
* `rearr`: `Σ_i C(n,i)² (D+u)^i u^{n-i} = Σ_j C(n,j) C(n+j,j) u^j D^{n-j}`;
* `Cn_comp`: `[z^n] C_n(M diag(z,1) M) = C_n(M)²`;
* `LSQ`: `(Σ_j C(n,j)C(n+j,j) x^j)² = Σ_j C(n,j)C(n+j,j)C(2j,j) (x(1+x))^j`.
-/

open Polynomial Finset

namespace MO491655.Tr

section LSQ
variable {R : Type*} [CommRing R]

lemma coeff_lin_pow (a b : R) (n i : ℕ) :
    ((C a * X + C b) ^ n).coeff i = (n.choose i : R) * a ^ i * b ^ (n - i) := by
  rw [add_pow, finsetSum_coeff]
  simp_rw [mul_pow, ← C_pow, mul_comm (C (a ^ _)) (X ^ _), mul_assoc, ← mul_assoc (C (a ^ _)),
    ← C_mul, mul_comm (X ^ _), ← C_eq_natCast, ← C_mul, coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  split_ifs with h
  · ring
  · simp at h; rw [Nat.choose_eq_zero_of_lt h]; simp

/-- `C_n(M)`. -/
noncomputable def Cn (n : ℕ) (a b c d : R) : R := ((C a * X + C b) ^ n * (C c * X + C d) ^ n).coeff n

lemma Cn_expand (n : ℕ) (a b c d : R) :
    Cn n a b c d = ∑ i ∈ range (n + 1), (n.choose i : R) ^ 2 * (a * d) ^ i * (b * c) ^ (n - i) := by
  rw [Cn, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
  rw [coeff_lin_pow, coeff_lin_pow, Nat.choose_symm (by omega), show n - (n - i) = i by omega]
  ring

/-- `Σ_i C(n,i)² C(i,s) = C(n,s) C(2n-s, n)`. -/
lemma vand2 (n s : ℕ) (hs : s ≤ n) :
    ∑ i ∈ range (n + 1), n.choose i ^ 2 * i.choose s = n.choose s * (2 * n - s).choose n := by
  have hv := Nat.add_choose_eq n (n - s) n
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hv
  rw [show 2 * n - s = n + (n - s) by omega, hv, mul_sum]
  apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
  rcases le_or_gt s i with h | h
  · have := Nat.choose_mul (n := n) (k := i) (s := s) h
    rw [sq, mul_assoc, this, Nat.choose_symm_of_eq_add (show n - s = (i - s) + (n - i) by omega)]; ring
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (show n - s < n - i by omega)]; ring

/-- The Legendre rearrangement. -/
lemma rearr (n : ℕ) (D u : R) :
    ∑ i ∈ range (n + 1), (n.choose i : R) ^ 2 * (D + u) ^ i * u ^ (n - i)
      = ∑ j ∈ range (n + 1), (n.choose j : R) * ((n + j).choose j : R) * u ^ j * D ^ (n - j) := by
  have e1 : ∀ i ∈ range (n + 1), (n.choose i : R) ^ 2 * (D + u) ^ i * u ^ (n - i)
      = ∑ s ∈ range (n + 1), ((n.choose i ^ 2 * i.choose s : ℕ) : R) * D ^ s * u ^ (n - s) := by
    intro i hi; simp only [mem_range] at hi
    rw [add_pow, mul_sum, sum_mul]
    symm
    rw [← sum_range_add_sum_Ico _ (show i + 1 ≤ n + 1 by omega),
      sum_eq_zero (s := Ico (i + 1) (n + 1)) (fun s hs => by
      simp only [mem_Ico] at hs; rw [Nat.choose_eq_zero_of_lt (show i < s by omega)]; simp), add_zero]
    symm
    apply sum_congr rfl; intro s hs; simp only [mem_range] at hs
    rw [show n - s = (i - s) + (n - i) by omega, pow_add]; push_cast; ring
  rw [sum_congr rfl e1, sum_comm, ← sum_range_reflect]
  apply sum_congr rfl; intro j hj; simp only [mem_range] at hj
  rw [← sum_mul, ← sum_mul, ← Nat.cast_sum, vand2 n (n + 1 - 1 - j) (by omega),
    show n + 1 - 1 - j = n - j by omega, show n - (n - j) = j by omega, Nat.choose_symm (by omega),
    show 2 * n - (n - j) = n + j by omega, Nat.choose_symm_add]
  push_cast; ring

/-- (Claim 1) `C_n(M) = Σ_j C(n,j) C(n+j,j) (bc)^j (det M)^{n-j}`. -/
lemma Cn_det (n : ℕ) (a b c d : R) :
    Cn n a b c d = ∑ j ∈ range (n + 1), (n.choose j : R) * ((n + j).choose j : R) * (b * c) ^ j
      * (a * d - b * c) ^ (n - j) := by
  rw [Cn_expand, ← rearr]
  apply sum_congr rfl; intro i _; rw [sub_add_cancel]

lemma homogenize_pow (q : R[X]) (d : ℕ) (hq : q.natDegree ≤ d) (a : ℕ) :
    homogenize (q ^ a) (d * a) = (homogenize q d) ^ a := by
  induction a with
  | zero => simp [homogenize_one]
  | succ a ih =>
    rw [pow_succ, show d * (a + 1) = d * a + d by ring,
      homogenize_mul _ _ (natDegree_pow_le.trans (by rw [mul_comm d a]; exact Nat.mul_le_mul_left a hq)) hq,
      ih, pow_succ]

lemma hom_eval {A : Type*} [CommRing A] (φ : R →+* A) (K : R[X]) (D : ℕ) (Z Y : A) :
    MvPolynomial.eval₂Hom φ ![Z, Y] (homogenize K D)
      = ∑ k ∈ range (D + 1), φ (K.coeff k) * Z ^ k * Y ^ (D - k) := by
  rw [homogenize, map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl; intro k _
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
  simp [Finsupp.prod_fintype, Fin.prod_univ_two, mul_assoc]

lemma hom_lin (a b : R) : homogenize (C a * X + C b) 1 = .C a * .X 0 + .C b * .X 1 := by
  rw [homogenize_add, homogenize_C_mul, homogenize_X one_ne_zero, homogenize_C]; simp

lemma hom_expand {A : Type*} [CommRing A] (φ : R →+* A) (a b c d : R) (n : ℕ) (Z Y : A) :
    ((φ a * Z + φ b * Y) * (φ c * Z + φ d * Y)) ^ n
      = ∑ k ∈ range (2 * n + 1), φ ((((C a * X + C b) * (C c * X + C d)) ^ n).coeff k) * Z ^ k * Y ^ (2 * n - k) := by
  have h1 : (C a * X + C b : R[X]).natDegree ≤ 1 := by compute_degree
  have h2 : (C c * X + C d : R[X]).natDegree ≤ 1 := by compute_degree
  have hq : ((C a * X + C b) * (C c * X + C d) : R[X]).natDegree ≤ 2 :=
    natDegree_mul_le.trans (by omega)
  have hH := homogenize_pow ((C a * X + C b) * (C c * X + C d)) 2 hq n
  have hQ : homogenize ((C a * X + C b) * (C c * X + C d)) 2
      = (.C a * .X 0 + .C b * .X 1) * (.C c * .X 0 + .C d * .X 1) := by
    have e := homogenize_mul (C a * X + C b) (C c * X + C d) h1 h2
    rw [show (1 : ℕ) + 1 = 2 from rfl] at e
    rw [e, hom_lin, hom_lin]
  rw [← hom_eval φ, hH, hQ]
  simp

lemma coeff_term (r : R) (k N n : ℕ) (V1 V2 : R[X]) :
    (((C : R[X] →+* R[X][X]).comp C) r * (C (X : R[X]) * V1.map C) ^ k * (V2.map C) ^ N).coeff n
      = C (r * (V1 ^ k * V2 ^ N).coeff n) * X ^ k := by
  rw [show ((C : R[X] →+* R[X][X]).comp C) r * (C (X : R[X]) * V1.map C) ^ k * (V2.map C) ^ N
      = C (C r * X ^ k) * (V1 ^ k * V2 ^ N).map C by
    simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.map_mul, Polynomial.map_pow, map_mul,
      map_pow]; ring]
  rw [coeff_C_mul, coeff_map, C_mul]; ring

/-- (Claim 2) composition through `diag(z,1)`. -/
lemma Cn_comp (n : ℕ) (a b c d : R) :
    (Cn n (C (a * a) * X + C (b * c)) (C (a * b) * X + C (b * d)) (C (c * a) * X + C (d * c))
      (C (c * b) * X + C (d * d))).coeff n = (Cn n a b c d) ^ 2 := by
  set V1 : R[X] := C a * X + C b
  set V2 : R[X] := C c * X + C d
  set φ : R →+* R[X][X] := (C : R[X] →+* R[X][X]).comp (C : R →+* R[X])
  have hw1 : (C (C (a * a) * X + C (b * c)) * X + C (C (a * b) * X + C (b * d)) : R[X][X])
      = φ a * (C (X : R[X]) * V1.map C) + φ b * V2.map C := by
    simp only [φ, V1, V2, Polynomial.map_add, Polynomial.map_mul, map_C, Polynomial.map_X, RingHom.coe_comp,
      Function.comp_apply, map_add, map_mul]; ring
  have hw2 : (C (C (c * a) * X + C (d * c)) * X + C (C (c * b) * X + C (d * d)) : R[X][X])
      = φ c * (C (X : R[X]) * V1.map C) + φ d * V2.map C := by
    simp only [φ, V1, V2, Polynomial.map_add, Polynomial.map_mul, map_C, Polynomial.map_X, RingHom.coe_comp,
      Function.comp_apply, map_add, map_mul]; ring
  rw [Cn, hw1, hw2, ← mul_pow, hom_expand, finsetSum_coeff, finsetSum_coeff]
  rw [sum_congr rfl fun k _ => by rw [coeff_term]]
  simp_rw [coeff_C_mul_X_pow]
  rw [sum_ite_eq, if_pos (by simp; omega), show 2 * n - n = n by omega, ← mul_pow, Cn, sq, mul_pow]

/-- `P_n(x) = Σ_j C(n,j) C(n+j,j) x^j`. -/
noncomputable def Pn (n : ℕ) (x : R) : R := ∑ j ∈ range (n + 1), (n.choose j : R) * ((n + j).choose j : R) * x ^ j

lemma Cn_P (n : ℕ) (x : R) : Cn n 1 x 1 (1 + x) = Pn n x := by
  rw [Cn_det, Pn]; apply sum_congr rfl; intro j _
  rw [show (1 : R) * (1 + x) - x * 1 = 1 by ring, one_pow, mul_one, mul_one]

/-- **(LSQ)** the exact Legendre square. -/
theorem LSQ (n : ℕ) (x : R) :
    Pn n x ^ 2 = ∑ j ∈ range (n + 1), (n.choose j : R) * ((n + j).choose j : R) * (Nat.centralBinom j : R)
      * (x * (1 + x)) ^ j := by
  rw [← Cn_P, ← Cn_comp, Cn_det, finsetSum_coeff]
  apply sum_congr rfl; intro j hj; simp only [mem_range] at hj
  have e1 : (C (1 * x) * X + C (x * (1 + x))) * (C (1 * 1) * X + C ((1 + x) * 1))
      = C x * (X + C (1 + x)) ^ 2 := by simp only [map_mul, map_add, map_one]; ring
  have e2 : (C (1 * 1) * X + C (x * 1)) * (C (1 * x) * X + C ((1 + x) * (1 + x)))
      - (C (1 * x) * X + C (x * (1 + x))) * (C (1 * 1) * X + C ((1 + x) * 1)) = (X : R[X]) := by
    simp only [map_mul, map_add, map_one]; ring
  rw [e2, e1, mul_pow, ← pow_mul, ← C_pow, ← Nat.cast_mul, ← C_eq_natCast,
    show C ((n.choose j * (n + j).choose j : ℕ) : R) * (C (x ^ j) * (X + C (1 + x)) ^ (2 * j)) * X ^ (n - j)
      = C (((n.choose j * (n + j).choose j : ℕ) : R) * x ^ j) * ((X + C (1 + x)) ^ (2 * j) * X ^ (n - j)) by
        rw [C_mul]; ring,
    coeff_C_mul, coeff_mul_X_pow', if_pos (by omega), show n - (n - j) = j by omega, coeff_X_add_C_pow,
    show 2 * j - j = j by omega, Nat.centralBinom_eq_two_mul_choose]
  push_cast; rw [mul_pow]; ring

end LSQ

end MO491655.Tr

/-!
# Franel-type binomial identities over `ℕ` (Vandermonde only)

* `choose_swap`: `C(n,x) C(n-x,y) = C(n,y) C(n-y,x)`.
* `saal`: `Σ_j C(a,j) C(b,j) C(a+b+j,j) = C(a+b,a)²` (special Saalschütz), by two Vandermondes.
* `franel_macmahon`: `Σ_l C(k,l)³ = Σ_j C(k,j) C(k-j,j) C(k+j,j) 2^(k-2j)`.
-/

open Finset

namespace MO491655

lemma choose_swap (n x y : ℕ) : n.choose x * (n-x).choose y = n.choose y * (n-y).choose x := by
  by_cases h : x + y ≤ n
  · have h1 := Nat.choose_mul (n := n) (k := x+y) (s := x) (by omega)
    have h2 := Nat.choose_mul (n := n) (k := x+y) (s := y) (by omega)
    rw [← Nat.choose_symm_add] at h2
    rw [show x + y - x = y by omega] at h1; rw [show x + y - y = x by omega] at h2
    rw [← h1, ← h2]
  · have hl : n.choose x * (n-x).choose y = 0 := by
      rcases le_or_gt x n with hx | hx
      · rw [Nat.choose_eq_zero_of_lt (n := n-x) (by omega), mul_zero]
      · rw [Nat.choose_eq_zero_of_lt hx, zero_mul]
    have hr : n.choose y * (n-y).choose x = 0 := by
      rcases le_or_gt y n with hy | hy
      · rw [Nat.choose_eq_zero_of_lt (n := n-y) (by omega), mul_zero]
      · rw [Nat.choose_eq_zero_of_lt hy, zero_mul]
    rw [hl, hr]

/-- Vandermonde in range form: `C(m+n,k) = Σ_{i≤k} C(m,i) C(n,k-i)`. -/
lemma vand (m n k : ℕ) : (m+n).choose k = ∑ i ∈ range (k+1), m.choose i * n.choose (k-i) := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- `C(n+j,j) = Σ_i C(n,i) C(j,i)`. -/
lemma choose_add_self (n j : ℕ) : (n+j).choose j = ∑ i ∈ range (j+1), n.choose i * j.choose i := by
  rw [vand]; apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
  rw [Nat.choose_symm (by omega)]

/-- `Σ_i C(a,i) C(b,i) = C(a+b,a)`. -/
lemma vand_sq (a b : ℕ) : ∑ i ∈ range (a+1), a.choose i * b.choose i = (a+b).choose a := by
  rw [vand, ← sum_range_reflect]; apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
  rw [show a + 1 - 1 - i = a - i by omega, Nat.choose_symm (by omega : i ≤ a)]

/-- Inner Vandermonde: `Σ_j C(a,j) C(j,i) C(b,j) = C(a,i) C(a+b-i,a)` for `i ≤ a`. -/
lemma saal_inner (a b i : ℕ) (hi : i ≤ a) :
    ∑ j ∈ range (a+1), a.choose j * j.choose i * b.choose j = a.choose i * (a+b-i).choose a := by
  rw [← sum_range_add_sum_Ico _ (by omega : i ≤ a+1)]
  rw [sum_eq_zero (fun j hj => by
    simp only [mem_range] at hj; rw [Nat.choose_eq_zero_of_lt hj]; ring), zero_add,
    sum_Ico_eq_sum_range]
  have h1 : ∀ k ∈ range (a+1-i), a.choose (i+k) * (i+k).choose i * b.choose (i+k)
      = a.choose i * ((a-i).choose k * b.choose (i+k)) := by
    intro k hk
    rw [Nat.choose_mul (by omega), show i + k - i = k by omega]; ring
  rw [sum_congr rfl h1, ← mul_sum]
  congr 1
  rw [show a + b - i = (a-i) + b by omega, vand]
  rw [← sum_subset (range_subset_range.2 (by omega : a - i + 1 ≤ a + 1)) (fun x hx hx' => by
    simp only [mem_range, not_lt] at hx hx'
    rw [Nat.choose_eq_zero_of_lt (by omega : a - i < x)]; ring)]
  rw [show a + 1 - i = a - i + 1 by omega, ← sum_range_reflect]
  apply sum_congr rfl; intro k hk; simp only [mem_range] at hk
  rw [show a - i + 1 - 1 - k = a - i - k by omega, Nat.choose_symm (by omega : k ≤ a - i),
    show i + (a - i - k) = a - k by omega]

/-- **Special Saalschütz**: `Σ_j C(a,j) C(b,j) C(a+b+j,j) = C(a+b,a)²`. -/
theorem saal (a b : ℕ) :
    ∑ j ∈ range (a+1), a.choose j * b.choose j * (a+b+j).choose j = (a+b).choose a ^ 2 := by
  calc ∑ j ∈ range (a+1), a.choose j * b.choose j * (a+b+j).choose j
      = ∑ j ∈ range (a+1), ∑ i ∈ range (a+1), (a+b).choose i * (a.choose j * j.choose i * b.choose j) := by
        apply sum_congr rfl; intro j hj; simp only [mem_range] at hj
        rw [choose_add_self, mul_sum]
        rw [← sum_subset (range_subset_range.2 (by omega : j + 1 ≤ a + 1)) (fun i hi hi' => by
          simp only [mem_range, not_lt] at hi hi'
          rw [Nat.choose_eq_zero_of_lt (by omega : j < i)]; ring)]
        apply sum_congr rfl; intros; ring
    _ = ∑ i ∈ range (a+1), (a+b).choose i * (a.choose i * (a+b-i).choose a) := by
        rw [sum_comm]; apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
        rw [← mul_sum, saal_inner a b i (by omega)]
    _ = ∑ i ∈ range (a+1), (a+b).choose a * (a.choose i * b.choose i) := by
        apply sum_congr rfl; intro i hi
        have := choose_swap (a+b) i a
        rw [show a + b - a = b by omega] at this
        calc (a+b).choose i * (a.choose i * (a+b-i).choose a)
            = a.choose i * ((a+b).choose i * (a+b-i).choose a) := by ring
          _ = a.choose i * ((a+b).choose a * b.choose i) := by rw [this]
          _ = _ := by ring
    _ = (a+b).choose a ^ 2 := by rw [← mul_sum, vand_sq]; ring

/-- `Σ_l C(k,l) C(l,j) C(k-l,j) = C(k,2j) C(2j,j) 2^(k-2j)`. -/
lemma franel_inner (k j : ℕ) :
    ∑ l ∈ range (k+1), k.choose l * l.choose j * (k-l).choose j
      = k.choose (2*j) * (2*j).choose j * 2^(k-2*j) := by
  by_cases hj : 2*j ≤ k
  · rw [Nat.choose_mul (by omega), show 2*j - j = j by omega]
    rw [← sum_range_add_sum_Ico _ (by omega : j ≤ k+1)]
    rw [sum_eq_zero (fun l hl => by
      simp only [mem_range] at hl; rw [Nat.choose_eq_zero_of_lt hl]; ring), zero_add, sum_Ico_eq_sum_range]
    have h1 : ∀ x ∈ range (k+1-j), k.choose (j+x) * (j+x).choose j * (k-(j+x)).choose j
        = k.choose j * (k-j).choose j * (k-2*j).choose x := by
      intro x hx
      rw [Nat.choose_mul (by omega), show j + x - j = x by omega, mul_assoc,
        show k - (j+x) = (k-j) - x by omega, choose_swap (k-j) x j, show k - j - j = k - 2*j by omega]
      ring
    rw [sum_congr rfl h1, ← mul_sum, ← Nat.sum_range_choose]
    congr 1
    rw [sum_subset (range_subset_range.2 (by omega : k - 2*j + 1 ≤ k + 1 - j)) (fun x hx hx' => by
      simp only [mem_range, not_lt] at hx hx'
      exact Nat.choose_eq_zero_of_lt (by omega))]
  · rw [Nat.choose_eq_zero_of_lt (by omega : k < 2*j), zero_mul, zero_mul]
    apply sum_eq_zero; intro l hl; simp only [mem_range] at hl
    rcases le_or_gt j l with h | h
    · rw [Nat.choose_eq_zero_of_lt (by omega : k - l < j)]; ring
    · rw [Nat.choose_eq_zero_of_lt h]; ring

/-- **Franel/MacMahon**: `Σ_l C(k,l)³ = Σ_j C(k,2j) C(2j,j) C(k+j,j) 2^(k-2j)`. -/
theorem franel (k : ℕ) :
    ∑ l ∈ range (k+1), k.choose l ^ 3
      = ∑ j ∈ range (k+1), k.choose (2*j) * (2*j).choose j * (k+j).choose j * 2^(k-2*j) := by
  calc ∑ l ∈ range (k+1), k.choose l ^ 3
      = ∑ l ∈ range (k+1), ∑ j ∈ range (k+1), k.choose l * l.choose j * (k-l).choose j * (k+j).choose j := by
        apply sum_congr rfl; intro l hl; simp only [mem_range] at hl
        have := saal l (k-l)
        rw [show l + (k-l) = k by omega] at this
        rw [show k.choose l ^ 3 = k.choose l * k.choose l ^ 2 by ring, ← this, mul_sum]
        rw [sum_subset (range_subset_range.2 (by omega : l + 1 ≤ k + 1)) (fun j hj hj' => by
          simp only [mem_range, not_lt] at hj hj'
          rw [Nat.choose_eq_zero_of_lt (by omega : l < j)]; ring)]
        apply sum_congr rfl; intros; ring
    _ = _ := by
        rw [sum_comm]; apply sum_congr rfl; intro j hj
        rw [← sum_mul, franel_inner]; ring

lemma strehl_inner (n j : ℕ) (hj : j ≤ n) :
    ∑ k ∈ range (n+1), n.choose k ^ 2 * (k.choose j * k.choose (n-j)) = n.choose j ^ 3 := by
  rw [← sum_range_add_sum_Ico _ (by omega : j ≤ n+1)]
  rw [sum_eq_zero (fun k hk => by
    simp only [mem_range] at hk; rw [Nat.choose_eq_zero_of_lt hk]; ring), zero_add, sum_Ico_eq_sum_range]
  have h1 : ∀ t ∈ range (n+1-j), n.choose (j+t) ^ 2 * ((j+t).choose j * (j+t).choose (n-j))
      = n.choose j ^ 2 * ((n-j).choose t * j.choose (n-j-t)) := by
    intro t ht; simp only [mem_range] at ht
    have a1 : n.choose (j+t) * (j+t).choose j = n.choose j * (n-j).choose t := by
      rw [Nat.choose_mul (n := n) (k := j+t) (s := j) (by omega), show j + t - j = t by omega]
    have a2 : n.choose (j+t) * (j+t).choose (n-j) = n.choose j * j.choose (n-j-t) := by
      by_cases h : n - j ≤ j + t
      · rw [Nat.choose_mul (n := n) (k := j+t) (s := n-j) h, Nat.choose_symm hj, show n - (n-j) = j by omega,
          ← Nat.choose_symm (by omega : j + t - (n-j) ≤ j), show j - (j + t - (n-j)) = n - j - t by omega]
      · rw [Nat.choose_eq_zero_of_lt (by omega : j + t < n - j), Nat.choose_eq_zero_of_lt (by omega : j < n-j-t)]; ring
    calc n.choose (j+t) ^ 2 * ((j+t).choose j * (j+t).choose (n-j))
        = (n.choose (j+t) * (j+t).choose j) * (n.choose (j+t) * (j+t).choose (n-j)) := by ring
      _ = _ := by rw [a1, a2]; ring
  rw [sum_congr rfl h1, ← mul_sum, show n + 1 - j = (n-j) + 1 by omega]
  have := vand (n-j) j (n-j)
  rw [show n - j + j = n by omega, Nat.choose_symm hj] at this
  rw [← this]; ring

/-- **Strehl**: `Σ_k C(n,k)² C(2k,n) = Σ_l C(n,l)³`. -/
theorem strehl (n : ℕ) :
    ∑ k ∈ range (n+1), n.choose k ^ 2 * (2*k).choose n = ∑ l ∈ range (n+1), n.choose l ^ 3 := by
  calc ∑ k ∈ range (n+1), n.choose k ^ 2 * (2*k).choose n
      = ∑ k ∈ range (n+1), ∑ j ∈ range (n+1), n.choose k ^ 2 * (k.choose j * k.choose (n-j)) := by
        apply sum_congr rfl; intro k hk; rw [two_mul, vand, mul_sum]
    _ = _ := by
        rw [sum_comm]; apply sum_congr rfl; intro j hj; simp only [mem_range] at hj
        exact strehl_inner n j (by omega)

end MO491655
end

section
section

open Polynomial Finset

namespace MO491655

variable {R : Type*} [CommRing R]

lemma sum_range_even (n : ℕ) (g : ℕ → R) (hg : ∀ l ≤ n, ¬ Even l → g l = 0) :
    ∑ l ∈ range (n+1), g l = ∑ j ∈ range (n/2+1), g (2*j) := by
  symm
  rw [← Finset.sum_image (s := range (n/2+1)) (g := fun j => 2*j) (f := g)
    (by intro x _ y _ h; simpa using h)]
  apply Finset.sum_subset
  · intro l hl; simp only [mem_image, mem_range] at hl ⊢; obtain ⟨j, hj, rfl⟩ := hl; omega
  · intro l hl hl'; simp only [mem_range] at hl; apply hg l (by omega); rintro ⟨j, rfl⟩; apply hl'
    simp only [mem_image, mem_range]; exact ⟨j, by omega, by ring⟩

lemma coeff_even_part (a c : R) (l : ℕ) :
    ((C a * X^2 + C c)^l).coeff l = if Even l then (l.choose (l/2) : R) * (a*c)^(l/2) else 0 := by
  rw [add_pow, finsetSum_coeff]
  have : ∀ i ∈ range (l+1), ((C a * X^2)^i * (C c)^(l-i) * (l.choose i : R[X])).coeff l
      = if l = 2*i then (l.choose i : R) * a^i * c^(l-i) else 0 := by
    intro i _
    rw [show (C a * X^2)^i * (C c)^(l-i) * (l.choose i : R[X])
        = C ((l.choose i : R) * a^i * c^(l-i)) * X^(2*i) by simp only [map_mul, map_pow, map_natCast]; ring,
      coeff_C_mul_X_pow]
  rw [sum_congr rfl this]
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    rw [sum_eq_single j]
    · simp only [if_pos (show j + j = 2*j by ring), show (j+j)/2 = j by omega,
        show j + j - j = j by omega, mul_pow]; ring
    · intro i _ hi; rw [if_neg]; omega
    · intro hj; simp only [mem_range] at hj; omega
  · apply sum_eq_zero; intro i _; rw [if_neg]; rintro rfl; exact h ⟨i, by ring⟩

/-- Coefficient of `X^n` in `(aX²+bX+c)^n`: the registered `seq` shape. -/
theorem coeff_trinomial (a b c : R) (n : ℕ) :
    ((C a * X^2 + C b * X + C c)^n).coeff n =
      ∑ j ∈ range (n/2+1), (n.choose (2*j) * Nat.centralBinom j : R) * (a*c)^j * b^(n-2*j) := by
  rw [show C a * X^2 + C b * X + C c = C b * X + (C a * X^2 + C c) by ring, add_pow,
    finsetSum_coeff]
  have : ∀ k ∈ range (n+1), ((C b * X)^k * (C a * X^2 + C c)^(n-k) * (n.choose k : R[X])).coeff n
      = (n.choose k : R) * b^k * ((C a * X^2 + C c)^(n-k)).coeff (n-k) := by
    intro k hk
    rw [show (C b * X)^k * (C a * X^2 + C c)^(n-k) * (n.choose k : R[X])
        = X^k * (C ((n.choose k : R) * b^k) * (C a * X^2 + C c)^(n-k)) by
          simp only [map_mul, map_pow, map_natCast]; ring,
      coeff_X_pow_mul', if_pos (by simp at hk; omega), coeff_C_mul]
  rw [sum_congr rfl this, ← sum_range_reflect]
  simp only [coeff_even_part]
  simp only [Nat.add_sub_cancel]
  rw [sum_range_even n]
  · apply sum_congr rfl; intro j hj; simp only [mem_range] at hj
    have h1 : n - (n - 2*j) = 2*j := by omega
    rw [h1, if_pos ⟨j, by ring⟩, show 2*j/2 = j by omega, Nat.choose_symm (by omega : 2*j ≤ n),
      Nat.centralBinom_eq_two_mul_choose]; ring
  · intro l hln hl
    rw [show n - (n - l) = l by omega, if_neg hl, mul_zero]

end MO491655
end
section

open LaurentPolynomial

namespace MO491655

variable {R : Type*} [CommRing R]

lemma toLaurent_coeff_nat (q : Polynomial R) (n : ℕ) : (Polynomial.toLaurent q).coeff (n:ℤ) = q.coeff n := by
  rw [LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_apply (Nat.castEmbedding (R := ℤ)).injective _ n

lemma coeff_T_mul (k : ℤ) (f : LaurentPolynomial R) (n : ℤ) : (T k * f).coeff n = f.coeff (n - k) := by
  rw [T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul]; congr 1; ring

lemma coeff_C_mul' (c : R) (f : LaurentPolynomial R) (n : ℤ) : (C c * f).coeff n = c * f.coeff n := by
  rw [← single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply]; simp

end MO491655
end
section
open Finset
namespace MO491655.Digit
def Fn (n i j : ℕ) : ℕ := n.choose i ^ 2 * n.choose j ^ 2 * (i + j).choose i * 2 ^ (i + j)
def aN (n : ℕ) : ℕ := ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), Fn n i j
end MO491655.Digit
open Finset Polynomial

namespace MO491655.RegS
open MO491655.Digit

/-! ### Pure combinatorics -/

/-- `φ(n,i) = [X^n] (1+X)^n (X+2)^i · 2^{n-i}`, in closed form. -/
def φ (n i : ℕ) : ℕ := ∑ b ∈ range (i + 1), n.choose b * i.choose b * 2 ^ (n - b)

/-- `γ_c = Σ_a C(n,a)² C(a,c) 2^a`. -/
def γ (n c : ℕ) : ℕ := ∑ a ∈ range (n + 1), n.choose a ^ 2 * a.choose c * 2 ^ a

lemma choose_φ (n i : ℕ) (hi : i ≤ n) : n.choose i * φ n i = γ n (n - i) := by
  have e1 : γ n (n - i) = ∑ b ∈ range (n + 1), n.choose b ^ 2 * (n - b).choose (n - i) * 2 ^ (n - b) := by
    rw [γ, ← sum_range_reflect]; apply sum_congr rfl; intro b hb; simp only [mem_range] at hb
    rw [show n + 1 - 1 - b = n - b by omega, Nat.choose_symm (by omega)]
  have e2 : ∑ b ∈ range (i + 1), n.choose b ^ 2 * (n - b).choose (n - i) * 2 ^ (n - b)
      = ∑ b ∈ range (n + 1), n.choose b ^ 2 * (n - b).choose (n - i) * 2 ^ (n - b) := by
    apply sum_subset
    · intro x hx; simp only [mem_range] at hx ⊢; omega
    · intro b hb1 hb; simp only [mem_range, not_lt] at hb hb1
      rw [Nat.choose_eq_zero_of_lt (by omega : n - b < n - i)]; ring
  rw [e1, ← e2, φ, mul_sum]; apply sum_congr rfl; intro b hb; simp only [mem_range] at hb
  have h1 := Nat.choose_mul (n := n) (k := i) (s := b) (by omega)
  have h2 : (n - b).choose (n - i) = (n - b).choose (i - b) := by
    rw [← Nat.choose_symm (by omega : n - i ≤ n - b)]; congr 1; omega
  rw [h2, show n.choose i * (n.choose b * i.choose b * 2 ^ (n - b))
    = (n.choose i * i.choose b) * n.choose b * 2 ^ (n - b) by ring, h1]; ring

lemma vandermonde_sq (a b M : ℕ) (hM : a < M) :
    ∑ c ∈ range M, a.choose c * b.choose c = (a + b).choose a := by
  rw [Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a.choose i * b.choose j)]
  have e : ∑ c ∈ range (a + 1), a.choose c * b.choose c = ∑ c ∈ range M, a.choose c * b.choose c := by
    apply sum_subset
    · intro x hx; simp only [mem_range] at hx ⊢; omega
    · intro c _ hc; simp only [mem_range, not_lt] at hc; rw [Nat.choose_eq_zero_of_lt (by omega)]; ring
  rw [← e, ← sum_range_reflect]; apply sum_congr rfl; intro c hc; simp only [mem_range] at hc
  rw [show a + 1 - 1 - c = a - c by omega, Nat.choose_symm (by omega)]

lemma sum_γ_sq (n : ℕ) : ∑ c ∈ range (n + 1), γ n c ^ 2 = aN n := by
  simp only [γ, sq, sum_mul_sum, aN, Fn]
  rw [sum_comm]; apply sum_congr rfl; intro a ha
  rw [sum_comm]; apply sum_congr rfl; intro b hb
  simp only [mem_range] at ha hb
  rw [← vandermonde_sq a b (n + 1) ha]; simp only [mul_sum, sum_mul]
  apply sum_congr rfl; intro c _; rw [pow_add]; ring

theorem sum_φ_sq (n : ℕ) : ∑ i ∈ range (n + 1), n.choose i ^ 2 * φ n i ^ 2 = aN n := by
  rw [← sum_γ_sq, ← sum_range_reflect (fun c => γ n c ^ 2)]; apply sum_congr rfl; intro i hi
  simp only [mem_range] at hi
  rw [show n + 1 - 1 - i = n - i by omega, ← choose_φ n i (by omega)]; ring

section Laurent
open LaurentPolynomial
variable {R : Type*} [CommRing R]

/-- `CT_z (u + b z + c/z)^k` is the registered trinomial moment. -/
lemma ctZ (u b c : R) (k : ℕ) :
    ((LaurentPolynomial.C u + LaurentPolynomial.C b * T 1 + LaurentPolynomial.C c * T (-1) : LaurentPolynomial R) ^ k).coeff 0 =
      ∑ j ∈ range (k / 2 + 1), (k.choose (2 * j) : R) * (Nat.centralBinom j : R) * (b * c) ^ j
        * u ^ (k - 2 * j) := by
  have e : (LaurentPolynomial.C u + LaurentPolynomial.C b * T 1 + LaurentPolynomial.C c * T (-1) : LaurentPolynomial R)
      = T (-1) * Polynomial.toLaurent (Polynomial.C b * Polynomial.X ^ 2 + Polynomial.C u * Polynomial.X
        + Polynomial.C c) := by
    simp only [map_add, Polynomial.toLaurent_C_mul_X_pow, Polynomial.toLaurent_C,
      show (Polynomial.C u * Polynomial.X : Polynomial R) = Polynomial.C u * Polynomial.X ^ 1 by ring]
    rw [mul_add, mul_add, mul_left_comm, mul_left_comm (T (-1)) (LaurentPolynomial.C u), mul_comm (T (-1)) (LaurentPolynomial.C c),
      ← T_add, ← T_add]; norm_num; ring
  rw [e, mul_pow, T_pow, ← map_pow, MO491655.coeff_T_mul, show (0:ℤ) - (k:ℤ) * -1 = (k:ℕ) by ring,
    MO491655.toLaurent_coeff_nat, coeff_trinomial]

end Laurent

/-! ### The bridge -/

lemma f_coeff {F : Type*} [CommRing F] (n i : ℕ) (hi : i ≤ n) :
    (((1 + Polynomial.X) ^ n * (Polynomial.X + 2) ^ i * 2 ^ (n - i) : Polynomial F)).coeff n
      = (φ n i : F) := by
  rw [show ((1 + Polynomial.X) ^ n * (Polynomial.X + 2) ^ i * 2 ^ (n - i) : Polynomial F)
      = Polynomial.C (2 ^ (n - i)) * ((Polynomial.X + Polynomial.C 2) ^ i * (Polynomial.X + 1) ^ n) by
      simp only [map_pow, map_ofNat]; ring, Polynomial.coeff_C_mul, Polynomial.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Polynomial.coeff_X_add_C_pow, Polynomial.coeff_X_add_one_pow, φ]
  push_cast
  rw [mul_sum]
  have e : ∑ b ∈ range (i + 1), (n.choose b : F) * (i.choose b) * 2 ^ (n - b)
      = ∑ b ∈ range (n + 1), (n.choose b : F) * (i.choose b) * 2 ^ (n - b) := by
    apply sum_subset
    · intro x hx; simp only [mem_range] at hx ⊢; omega
    · intro b _ hb; simp only [mem_range, not_lt] at hb
      rw [Nat.choose_eq_zero_of_lt (by omega : i < b)]; simp
  rw [e]; apply sum_congr rfl; intro b hb; simp only [mem_range] at hb
  rw [Nat.choose_symm_of_eq_add (by omega : n = b + (n - b))]
  by_cases hbi : b ≤ i
  · rw [show n - b = (i - b) + (n - i) by omega, pow_add]; ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : i < b)]; simp

end MO491655.RegS

end
end

section
section
/-!
# Block cancellation, layer 1: binomial digits modulo `p²` (PROOF §5.1, any high digit)

`(1+X)^p = 1 + X^p + p·F`, so modulo `p²`
`(1+X)^{qp+r} = (1+X^p)^q (1+X)^r + q p F (1+X^p)^{q-1} (1+X)^r`,
and for `b, r < p`:
`C(qp+r, ap+b) ≡ C(q,a)C(r,b) + p q [C(q-1,a) g_b + C(q-1,a-1) g_{p+b}]`, `g = F(1+X)^r`.
No harmonic numbers and no division by non-units.
-/
open Polynomial Finset

namespace MO491655.Block

/-- `F = ((1+X)^p - 1 - X^p)/p` over `ℤ`. -/
noncomputable def Fp (p : ℕ) : ℤ[X] :=
  ∑ k ∈ range p, C (if k = 0 then 0 else ((p.choose k / p : ℕ) : ℤ)) * X^k

lemma Fp_spec {p : ℕ} (hp : p.Prime) : (1 + X : ℤ[X])^p = 1 + X^p + C (p:ℤ) * Fp p := by
  rw [add_comm (1 : ℤ[X]) X, add_pow, sum_range_succ, Fp, mul_sum]
  simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one]
  rw [show (1 : ℤ[X]) + X^p + ∑ k ∈ range p, C (p:ℤ) * (C (if k = 0 then 0 else ((p.choose k / p : ℕ) : ℤ)) * X^k)
      = ∑ k ∈ range p, (if k = 0 then 1 else C (p:ℤ) * (C (((p.choose k / p : ℕ) : ℤ)) * X^k)) + X^p by
    rw [sum_ite, filter_eq', if_pos (by simp [hp.pos]), sum_singleton]
    rw [← sum_filter_add_sum_filter_not (range p) (fun k => k = 0)
      (fun k => C (p:ℤ) * (C (if k = 0 then 0 else ((p.choose k / p : ℕ) : ℤ)) * X^k))]
    rw [filter_eq', if_pos (by simp [hp.pos]), sum_singleton]
    simp only [if_true, map_zero, zero_mul, mul_zero, zero_add]
    rw [show filter (fun k => ¬k = 0) (range p) = filter (fun k => k ≠ 0) (range p) from rfl]
    have : ∀ k ∈ filter (fun k => k ≠ 0) (range p),
        C (p:ℤ) * (C (if k = 0 then 0 else ((p.choose k / p : ℕ) : ℤ)) * X^k)
          = C (p:ℤ) * (C (((p.choose k / p : ℕ) : ℤ)) * X^k) := by
      intro k hk; simp only [mem_filter] at hk; rw [if_neg hk.2]
    rw [sum_congr rfl this]; ring]
  congr 1
  apply sum_congr rfl; intro k hk; simp only [mem_range] at hk
  split_ifs with h0
  · subst h0; simp
  · have hd : p ∣ p.choose k := hp.dvd_choose_self h0 hk
    rw [← mul_assoc, ← map_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hd, map_natCast]; ring

/-- `(u+v)^q = u^q + q u^{q-1} v` when `v² = 0`. -/
lemma pow_add_sq_zero {S : Type*} [CommRing S] (u v : S) (hv : v^2 = 0) (q : ℕ) :
    (u + v)^q = u^q + q * u^(q-1) * v := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ, ih]
    rcases q with _ | q
    · simp
    · simp only [Nat.add_sub_cancel, Nat.cast_succ]
      linear_combination ((q:S) + 1) * u^q * hv

/-- Coefficients of `expand p f * g` for `deg g < 2p`. -/
lemma coeff_expand_mul {S : Type*} [CommRing S] {p : ℕ} (hp : 0 < p) (f g : S[X])
    (hg : g.natDegree < 2*p) (a b : ℕ) (hb : b < p) :
    (expand S p f * g).coeff (a*p+b)
      = f.coeff a * g.coeff b + (if 1 ≤ a then f.coeff (a-1) * g.coeff (p+b) else 0) := by
  induction f using Polynomial.induction_on' with
  | add f1 f2 h1 h2 =>
    rw [map_add, add_mul, coeff_add, h1, h2, coeff_add, coeff_add]; split_ifs <;> ring
  | monomial n c =>
    rw [expand_monomial, ← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
      coeff_monomial, coeff_monomial]
    have hz : ∀ k, 2*p ≤ k → g.coeff k = 0 := fun k hk => coeff_eq_zero_of_natDegree_lt (by omega)
    by_cases h1 : n = a
    · subst h1
      rw [if_pos (by omega), show n*p+b - n*p = b by omega, if_pos rfl]
      split_ifs <;> first | omega | ring
    by_cases h2 : n + 1 = a
    · subst h2
      rw [if_pos (by nlinarith), show (n+1)*p+b - n*p = p+b by rw [Nat.add_mul]; omega,
        if_neg (by omega), if_pos (by omega), show n + 1 - 1 = n by omega, if_pos rfl]; ring
    by_cases h3 : n + 2 ≤ a
    · have : (n+2)*p ≤ a*p := Nat.mul_le_mul_right p h3
      rw [Nat.add_mul] at this
      rw [if_pos (by omega), hz _ (by omega), if_neg (by omega)]
      split_ifs with h4 h5 <;> first | omega | ring
    · have : (a+1)*p ≤ n*p := Nat.mul_le_mul_right p (by omega)
      rw [Nat.add_mul] at this
      rw [if_neg (by omega), if_neg (by omega)]
      split_ifs with h4 h5 <;> first | omega | ring

lemma nd1 {S : Type*} [CommRing S] (r : ℕ) : ((1 + X : S[X])^r).natDegree ≤ r := by
  refine natDegree_pow_le.trans ?_
  have : (1 + X : S[X]).natDegree ≤ 1 := by compute_degree
  calc r * (1 + X : S[X]).natDegree ≤ r * 1 := Nat.mul_le_mul_left _ this
    _ = r := mul_one r

lemma natDegree_Fp (p : ℕ) : (Fp p).natDegree ≤ p - 1 := by
  rw [Fp]; apply natDegree_sum_le_of_forall_le; intro k hk; simp only [mem_range] at hk
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

/-- The low correction polynomial `g_r = F (1+X)^r`. -/
noncomputable def gr (p r : ℕ) : ℤ[X] := Fp p * (1 + X)^r

/-- **Binomial digits modulo `p²`.** -/
theorem choose_digit {p : ℕ} (hp : p.Prime) (q r a b : ℕ) (hr : r < p) (hb : b < p) :
    (((q*p+r).choose (a*p+b) : ℕ) : ZMod (p^2))
      = ((q.choose a * r.choose b : ℕ) : ZMod (p^2)) + (p : ZMod (p^2)) * q *
        (((q-1).choose a : ZMod (p^2)) * ((gr p r).coeff b : ℤ)
          + (if 1 ≤ a then ((q-1).choose (a-1) : ZMod (p^2)) * ((gr p r).coeff (p+b) : ℤ) else 0)) := by
  have hp0 := hp.pos
  set φ := Int.castRingHom (ZMod (p^2))
  have hF := congrArg (Polynomial.map φ) (Fp_spec hp)
  simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.map_C] at hF
  set F := (Fp p).map φ
  rw [show C (φ (p:ℤ)) = C (p : ZMod (p^2)) by simp [φ]] at hF
  set v : (ZMod (p^2))[X] := C (p : ZMod (p^2)) * F
  have hv : v^2 = 0 := by
    have : (p : ZMod (p^2))^2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [show v^2 = C ((p : ZMod (p^2))^2) * F^2 by simp only [v, map_pow]; ring, this, map_zero,
      zero_mul]
  have hpow : (1 + X : (ZMod (p^2))[X])^(q*p+r)
      = expand _ p ((1+X)^q) * (1+X)^r
        + C (q * p : ZMod (p^2)) * (expand _ p ((1+X)^(q-1)) * (F * (1+X)^r)) := by
    rw [pow_add, mul_comm q p, pow_mul, hF, pow_add_sq_zero _ v hv]
    simp only [map_pow, map_add, map_one, expand_X, v, map_mul, map_natCast]; ring
  have hd1 : ((1 + X : (ZMod (p^2))[X])^r).natDegree < 2*p := lt_of_le_of_lt (nd1 r) (by omega)
  have hd2 : (F * (1 + X : (ZMod (p^2))[X])^r).natDegree < 2*p := by
    refine lt_of_le_of_lt (natDegree_mul_le.trans (add_le_add ((natDegree_map_le).trans
      (natDegree_Fp p)) (nd1 r))) (by omega)
  have e := congrArg (fun P => P.coeff (a*p+b)) hpow
  simp only [coeff_one_add_X_pow, coeff_add, coeff_C_mul] at e
  rw [e, coeff_expand_mul hp0 _ _ hd1 a b hb, coeff_expand_mul hp0 _ _ hd2 a b hb]
  have hg : ∀ k, (F * (1+X)^r).coeff k = (((gr p r).coeff k : ℤ) : ZMod (p^2)) := by
    intro k
    have : (gr p r).map φ = F * (1+X)^r := by
      simp [gr, F, Polynomial.map_mul, Polynomial.map_pow]
    rw [← this, coeff_map]; rfl
  simp only [coeff_one_add_X_pow, hg, Nat.choose_eq_zero_of_lt (by omega : r < p + b),
    Nat.cast_zero, mul_zero, ite_self, add_zero]
  push_cast; ring

end MO491655.Block
end
section
/-!
# Block cancellation, layer 2: termwise digit expansion of `a_{qp+r}` (PROOF §5.1)

In `R = ZMod p²` with `P = p` (`P² = 0`), for `a, c ≤ q`, `b, d < p`, `n = qp+r`:
`W_n(ap+b, cp+d) = W_q(a,c) · (base + P·corr)`, carries included.
-/
open Finset MO491655.Digit

namespace MO491655.Block

variable {p : ℕ}

/-- Low correction coefficients as elements of `ZMod p²`. -/
noncomputable def gb (p r k : ℕ) : ZMod (p^2) := (((gr p r).coeff k : ℤ) : ZMod (p^2))

lemma P_sq (p : ℕ) : (p : ZMod (p^2))^2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]

lemma sq_P {R : Type*} [CommRing R] {P : R} (hP : P^2 = 0) (x y : R) :
    (x + P*y)^2 = x^2 + P*(2*x*y) := by linear_combination y^2 * hP

lemma mul_P {R : Type*} [CommRing R] {P : R} (hP : P^2 = 0) (u v w z : R) :
    (u + P*v) * (w + P*z) = u*w + P*(u*z + v*w) := by linear_combination v*z * hP

/-- Normalised binomial digits: `C(qp+r, ap+b) = C(q,a)(C(r,b) + p((q-a) g_b + a g_{p+b}))`. -/
lemma cn (hp : p.Prime) (q r a b : ℕ) (hr : r < p) (hb : b < p) (ha : a ≤ q) :
    (((q*p+r).choose (a*p+b) : ℕ) : ZMod (p^2)) = (q.choose a : ZMod (p^2)) *
      ((r.choose b : ZMod (p^2)) + (p : ZMod (p^2)) * (((q-a : ℕ) : ZMod (p^2)) * gb p r b
        + (a : ZMod (p^2)) * gb p r (p+b))) := by
  rw [choose_digit hp q r a b hr hb]
  rcases q with _ | q
  · obtain rfl : a = 0 := by omega
    simp
  · have h1 := Nat.choose_mul_succ_eq q a
    simp only [gb]
    rcases a with _ | a
    · simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero,
        zero_mul, add_zero, one_mul, Nat.add_sub_cancel]
      push_cast; ring
    · have h2 := Nat.add_one_mul_choose_eq q a
      have e1 : ((q+1 : ℕ) : ZMod (p^2)) * (q.choose (a+1) : ZMod (p^2))
          = ((q+1).choose (a+1) : ZMod (p^2)) * ((q+1-(a+1) : ℕ) : ZMod (p^2)) := by
        rw [← Nat.cast_mul, ← Nat.cast_mul, mul_comm, h1]
      have e2 : ((q+1 : ℕ) : ZMod (p^2)) * (q.choose a : ZMod (p^2))
          = ((q+1).choose (a+1) : ZMod (p^2)) * ((a+1 : ℕ) : ZMod (p^2)) := by
        rw [← Nat.cast_mul, ← Nat.cast_mul, h2]
      rw [if_pos (by omega), show q + 1 - 1 = q by omega, show a + 1 - 1 = a by omega]
      push_cast at e1 e2 ⊢
      linear_combination (p : ZMod (p^2)) * (((gr p r).coeff b : ℤ) : ZMod (p^2)) * e1
        + (p : ZMod (p^2)) * (((gr p r).coeff (p+b) : ℤ) : ZMod (p^2)) * e2

lemma gr_high (r b : ℕ) (hb : b < p) (hr : r ≤ b) : (gr p r).coeff (p+b) = 0 := by
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  refine lt_of_le_of_lt (Polynomial.natDegree_mul_le.trans
    (add_le_add (natDegree_Fp p) (nd1 r))) (by omega)

/-- `C(i+j,i)` in digits, with the carry case. -/
lemma cmid (hp : p.Prime) (a b c d : ℕ) (hb : b < p) (hd : d < p) :
    (((a*p+b + (c*p+d)).choose (a*p+b) : ℕ) : ZMod (p^2)) = ((a+c).choose a : ZMod (p^2)) *
      ((if b+d < p then ((b+d).choose b : ZMod (p^2)) else 0) + (p : ZMod (p^2)) *
        (if b+d < p then (c : ZMod (p^2)) * gb p (b+d) b + (a : ZMod (p^2)) * gb p (b+d) (p+b)
          else ((a+c+1 : ℕ) : ZMod (p^2)) * gb p (b+d-p) b)) := by
  split_ifs with h
  · rw [show a*p+b + (c*p+d) = (a+c)*p + (b+d) by ring, cn hp _ _ _ _ h hb (by omega),
      show a + c - a = c by omega]
  · rw [show a*p+b + (c*p+d) = (a+c+1)*p + (b+d-p) by simp only [Nat.add_mul, one_mul]; omega,
      cn hp _ _ _ _ (by omega) hb (by omega), Nat.choose_eq_zero_of_lt (by omega : b+d-p < b),
      show a + c + 1 - a = c + 1 by omega, gb, gb, gr_high _ _ hb (by omega)]
    have e : ((a+c+1).choose a : ZMod (p^2)) * ((c+1 : ℕ) : ZMod (p^2))
        = ((a+c).choose a : ZMod (p^2)) * ((a+c+1 : ℕ) : ZMod (p^2)) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul]; congr 1
      have := Nat.choose_mul_succ_eq (a+c) a
      rw [show a + c + 1 - a = c + 1 by omega] at this
      rw [this]
    push_cast at e ⊢
    linear_combination (p : ZMod (p^2)) * (((gr p (b+d-p)).coeff b : ℤ) : ZMod (p^2)) * e

/-- Fermat quotient of 2. -/
noncomputable def q2 (p : ℕ) : ℤ := (2^(p-1) - 1) / p

lemma two_pow_p (hp : p.Prime) (hp2 : p ≠ 2) :
    (2 : ZMod (p^2))^p = 2 * (1 + (p : ZMod (p^2)) * (q2 p : ZMod (p^2))) := by
  have := Fact.mk hp
  have hd : (p : ℤ) ∣ 2^(p-1) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    rw [ZMod.pow_card_sub_one_eq_one, sub_self]
    intro h0
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
  have e : (2 : ℤ)^(p-1) = 1 + p * q2 p := by
    rw [q2, Int.mul_ediv_cancel' hd]; ring
  have e' := congrArg (Int.cast (R := ZMod (p^2))) e
  push_cast at e'
  have : (2 : ZMod (p^2))^p = 2^(p-1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hp.one_le]
  rw [this, e']; ring

lemma one_add_P_pow {R : Type*} [CommRing R] {P : R} (hP : P^2 = 0) (h : R) (n : ℕ) :
    (1 + P*h)^n = 1 + n*P*h := by
  rw [pow_add_sq_zero (1:R) (P*h) (by rw [mul_pow, hP, zero_mul]) n]; simp; ring

/-- Low binomial with carry. -/
lemma clow (hp : p.Prime) (b d : ℕ) (hb : b < p) (hd : d < p) :
    (((b+d).choose b : ℕ) : ZMod (p^2)) =
      if b+d < p then ((b+d).choose b : ZMod (p^2)) else (p : ZMod (p^2)) * gb p (b+d-p) b := by
  have := cmid hp 0 b 0 d hb hd
  simp only [zero_mul, zero_add, Nat.choose_self, Nat.cast_one, one_mul, Nat.cast_zero] at this
  rw [this]; split_ifs <;> simp

/-- Generic dual-number bookkeeping for one summand. -/
lemma key {R : Type*} [CommRing R] {P : R} (hP : P^2 = 0)
    {A0 C0 K t s n h xb xd eb ed m0 m1 Z Y : R} (z : R)
    (hZ : Z = xb^2*xd^2*m0*t + P*z)
    (hY : P*Y + P*z = P*(t*(2*xb*eb*xd^2*m0 + 2*xd*ed*xb^2*m0 + xb^2*xd^2*m1
      + xb^2*xd^2*m0*(n*h)))) :
    (A0*(xb+P*eb))^2 * (C0*(xd+P*ed))^2 * (K*(m0+P*m1)) * (t*s*(1+n*P*h))
      = A0^2*C0^2*K*s*(Z + P*Y) := by
  have e : (A0*(xb+P*eb))^2 * (C0*(xd+P*ed))^2 * (K*(m0+P*m1)) * (t*s*(1+n*P*h))
      = A0^2*C0^2*K*s*t*((xb+P*eb)^2*(xd+P*ed)^2*(m0+P*m1)*(1+P*(n*h))) := by ring
  rw [e, sq_P hP, sq_P hP, mul_P hP, mul_P hP, mul_P hP, hZ]
  linear_combination (-(A0^2*C0^2*K*s)) * hY

/-- Correction coefficients (all in `ZMod p²`); `X = C(b+d,b)` is kept as an outer factor. -/
noncomputable def Lt1 (p r b d : ℕ) : ZMod (p^2) :=
  2 * 2^(b+d) * (r.choose b) * (r.choose d) * ((r.choose d) * gb p r b + (r.choose b) * gb p r d)

noncomputable def Ma1 (p r b d : ℕ) : ZMod (p^2) :=
  2 * 2^(b+d) * (r.choose b) * (r.choose d)^2 * (gb p r (p+b) - gb p r b)
    + (r.choose b : ZMod (p^2))^2 * (r.choose d)^2 * 2^(b+d) * (q2 p : ZMod (p^2))

noncomputable def Mc1 (p r b d : ℕ) : ZMod (p^2) :=
  2 * 2^(b+d) * (r.choose d) * (r.choose b)^2 * (gb p r (p+d) - gb p r d)
    + (r.choose b : ZMod (p^2))^2 * (r.choose d)^2 * 2^(b+d) * (q2 p : ZMod (p^2))

noncomputable def mid (p b d : ℕ) (k : ℕ) : ZMod (p^2) :=
  if b+d < p then gb p (b+d) k else gb p (b+d-p) b

noncomputable def Lt (p r b d : ℕ) : ZMod (p^2) := ((b+d).choose b : ZMod (p^2)) * Lt1 p r b d

noncomputable def Ma (p r b d : ℕ) : ZMod (p^2) := ((b+d).choose b : ZMod (p^2)) * Ma1 p r b d
  + (r.choose b : ZMod (p^2))^2 * (r.choose d)^2 * 2^(b+d) * mid p b d (p+b)

noncomputable def Mc (p r b d : ℕ) : ZMod (p^2) := ((b+d).choose b : ZMod (p^2)) * Mc1 p r b d
  + (r.choose b : ZMod (p^2))^2 * (r.choose d)^2 * 2^(b+d) * mid p b d b

/-- Termwise digit expansion. -/
theorem term_digit (hp : p.Prime) (hp2 : p ≠ 2) (q r a b c d : ℕ) (hr : r < p) (hb : b < p)
    (hd : d < p) (ha : a ≤ q) (hc : c ≤ q) :
    ((Fn (q*p+r) (a*p+b) (c*p+d) : ℕ) : ZMod (p^2)) = (Fn q a c : ZMod (p^2)) *
      ((Fn r b d : ZMod (p^2)) + (p : ZMod (p^2)) *
        (q * Lt p r b d + a * Ma p r b d + c * Mc p r b d)) := by
  have hP := P_sq p
  have e2 : (2 : ZMod (p^2))^(a*p+b + (c*p+d))
      = 2^(b+d) * 2^(a+c) * (1 + ((a:ZMod (p^2))+c)*(p : ZMod (p^2))*q2 p) := by
    rw [show a*p+b + (c*p+d) = (b+d) + p*(a+c) by ring, pow_add, pow_mul, two_pow_p hp hp2, mul_pow,
      one_add_P_pow hP]; push_cast; ring
  simp only [Fn, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Lt, Ma, Mc, mid]
  rw [e2, cn hp q r a b hr hb ha, cn hp q r c d hr hd hc, cmid hp a b c d hb hd, clow hp b d hb hd]
  by_cases h : b + d < p
  · simp only [h, ↓reduceIte]
    refine key hP 0 (by ring) ?_
    simp only [Lt1, Ma1, Mc1]
    push_cast [Nat.cast_sub ha, Nat.cast_sub hc]
    ring
  · simp only [h, ↓reduceIte]
    refine key hP ((r.choose b : ZMod (p^2))^2 * (r.choose d)^2 * gb p (b+d-p) b * 2^(b+d))
      (by ring) ?_
    push_cast
    linear_combination (gb p (b+d-p) b * (q * Lt1 p r b d + a * Ma1 p r b d + c * Mc1 p r b d)) * hP

/-! ## Assembly over a block -/

lemma sum_ext_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n N : ℕ) (hN : n + 1 ≤ N)
    (hf : ∀ i, n < i → f i = 0) : ∑ i ∈ range (n+1), f i = ∑ i ∈ range N, f i := by
  refine sum_subset (by intro x hx; simp at hx ⊢; omega) ?_
  intro x hx hx'; simp at hx hx'; exact hf x (by omega)

lemma sum_block {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m p : ℕ) :
    ∑ i ∈ range (m*p), f i = ∑ a ∈ range m, ∑ b ∈ range p, f (a*p+b) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

lemma Fn_zero (n i j : ℕ) (h : n < i ∨ n < j) : Fn n i j = 0 := by
  rcases h with h | h <;> simp [Fn, Nat.choose_eq_zero_of_lt h]

lemma aN_ext (n N : ℕ) (hN : n + 1 ≤ N) :
    (aN n : ZMod (p^2)) = ∑ i ∈ range N, ∑ j ∈ range N, (Fn n i j : ZMod (p^2)) := by
  rw [aN]; push_cast
  rw [sum_ext_range _ n N hN (fun i hi => sum_eq_zero fun j _ => by rw [Fn_zero n i j (Or.inl hi)]; simp)]
  refine sum_congr rfl fun i _ => sum_ext_range _ n N hN fun j hj => ?_
  rw [Fn_zero n i j (Or.inr hj)]; simp

lemma Fn_symm (q a c : ℕ) : Fn q a c = Fn q c a := by
  simp only [Fn]; rw [add_comm c a, Nat.choose_symm_add]; ring

noncomputable def Lr (p r : ℕ) : ZMod (p^2) := ∑ b ∈ range p, ∑ d ∈ range p, Lt p r b d
noncomputable def Mr (p r : ℕ) : ZMod (p^2) :=
  ∑ b ∈ range p, ∑ d ∈ range p, (Ma p r b d + Mc p r b d)
def Bq (q : ℕ) : ℕ := ∑ a ∈ range (q+1), ∑ c ∈ range (q+1), a * Fn q a c

/-- **PROOF §5.1.** `A_{qp+r} ≡ A_q A_r + p (q A_q L_r + B_q M_r) (mod p²)`
(here `B_q` is half the PROOF's `B_q`, and `M_r` twice its `M_r^*`). -/
theorem a_digit (hp : p.Prime) (hp2 : p ≠ 2) (q r : ℕ) (hr : r < p) :
    (aN (q*p+r) : ZMod (p^2)) = (aN q : ZMod (p^2)) * aN r +
      (p : ZMod (p^2)) * (q * aN q * Lr p r + Bq q * Mr p r) := by
  set P : ZMod (p^2) := (p : ZMod (p^2))
  rw [aN_ext (q*p+r) ((q+1)*p) (by rw [Nat.succ_mul]; omega), aN_ext r p hr, aN_ext q (q+1) le_rfl]
  simp only [sum_block _ (q+1) p]
  have hT : ∀ a ∈ range (q+1), ∀ b ∈ range p, ∀ c ∈ range (q+1), ∀ d ∈ range p,
      ((Fn (q*p+r) (a*p+b) (c*p+d) : ℕ) : ZMod (p^2)) = (Fn q a c : ZMod (p^2)) *
        ((Fn r b d : ZMod (p^2)) + P * (q * Lt p r b d + a * Ma p r b d + c * Mc p r b d)) := by
    intro a ha b hb c hc d hd; simp only [mem_range] at ha hb hc hd
    exact term_digit hp hp2 q r a b c d hr hb hd (by omega) (by omega)
  rw [sum_congr rfl fun a ha => sum_congr rfl fun b hb => sum_congr rfl fun c hc =>
    sum_congr rfl fun d hd => hT a ha b hb c hc d hd]
  rw [sum_congr rfl fun a _ => sum_comm]
  simp only [← mul_sum]
  have hin : ∀ a c : ℕ, ∑ b ∈ range p, ∑ d ∈ range p,
      ((Fn r b d : ZMod (p^2)) + P * (q * Lt p r b d + a * Ma p r b d + c * Mc p r b d))
      = (∑ b ∈ range p, ∑ d ∈ range p, (Fn r b d : ZMod (p^2))) + P * q * Lr p r
        + P * (a * ∑ b ∈ range p, ∑ d ∈ range p, Ma p r b d)
        + P * (c * ∑ b ∈ range p, ∑ d ∈ range p, Mc p r b d) := by
    intro a c
    simp only [Lr, mul_add, sum_add_distrib, mul_sum, mul_assoc]; ring
  simp only [hin]
  set Ar := ∑ b ∈ range p, ∑ d ∈ range p, (Fn r b d : ZMod (p^2))
  set SA := ∑ b ∈ range p, ∑ d ∈ range p, Ma p r b d
  set SC := ∑ b ∈ range p, ∑ d ∈ range p, Mc p r b d
  have hM : Mr p r = SA + SC := by simp only [Mr, sum_add_distrib, SA, SC]
  have hB0 : ((Bq q : ℕ) : ZMod (p^2)) = ∑ a ∈ range (q+1), ∑ c ∈ range (q+1),
      (a : ZMod (p^2)) * (Fn q a c : ZMod (p^2)) := by simp [Bq]
  have hB1 : ((Bq q : ℕ) : ZMod (p^2)) = ∑ a ∈ range (q+1),
      (a : ZMod (p^2)) * ∑ c ∈ range (q+1), (Fn q a c : ZMod (p^2)) := by simp [hB0, mul_sum]
  have hB2 : ((Bq q : ℕ) : ZMod (p^2)) = ∑ a ∈ range (q+1), ∑ c ∈ range (q+1),
      (c : ZMod (p^2)) * (Fn q a c : ZMod (p^2)) := by
    rw [hB0, sum_comm]; refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
    rw [Fn_symm]
  have hexp : ∀ a c : ℕ, (Fn q a c : ZMod (p^2)) * (Ar + P*q*Lr p r + P*(a*SA) + P*(c*SC))
      = Ar * (Fn q a c : ZMod (p^2)) + (P*q*Lr p r) * (Fn q a c : ZMod (p^2))
        + (P*SA) * ((a : ZMod (p^2)) * (Fn q a c : ZMod (p^2)))
        + (P*SC) * ((c : ZMod (p^2)) * (Fn q a c : ZMod (p^2))) := by intro a c; ring
  simp only [hexp, sum_add_distrib, ← mul_sum]
  rw [hM, ← hB1, ← hB2]
  ring

end MO491655.Block
end
section
/-!
# Block cancellation, layer 3: `∑_r L_r ≡ 0 (mod p)` and the block reduction (PROOF §5.2)

`L_r = A'(r)` for `A(T) = ∑_{b,d<p} C(b+d,b) 2^{b+d} binom(T,b)² binom(T,d)²` (Taylor with `p² = 0`
identifies `p·∂_T binom(T,b)|_r` with `p·g_r(b)`); then `∑_{x∈𝔽_p} A'(x) = 0` because `deg A ≤ 2p-2`.
-/
open Finset Polynomial MO491655.Digit

namespace MO491655.Block

variable {p : ℕ}

/-! ## Power sums of a derivative over `𝔽_p` -/

lemma sum_deriv_eval (hp : p.Prime) [NeZero p] (f : (ZMod p)[X]) (hf : f.natDegree ≤ 2*p-2) :
    ∑ x : ZMod p, f.derivative.eval x = 0 := by
  have := Fact.mk hp
  have h2 := hp.two_le
  have hd : f.derivative.natDegree < 2*p-2 :=
    lt_of_le_of_lt (natDegree_derivative_le f) (by omega)
  simp_rw [eval_eq_sum_range' hd]
  rw [sum_comm]
  refine sum_eq_zero fun k hk => ?_
  rw [mem_range] at hk
  rw [← mul_sum]
  have hc : Fintype.card (ZMod p) = p := ZMod.card p
  rcases lt_trichotomy k (p-1) with h | h | h
  · rw [FiniteField.sum_pow_lt_card_sub_one (ZMod p) k (by rw [hc]; exact h), mul_zero]
  · subst h
    rw [coeff_derivative]
    have : ((p - 1 : ℕ) : ZMod p) + 1 = 0 := by
      rw [Nat.cast_sub hp.one_le]; simp
    rw [this, mul_zero, zero_mul]
  · have e : ∀ x : ZMod p, x^k = x^(k-p+1) := by
      intro x
      rw [show k = (k-p) + p by omega, pow_add, ZMod.pow_card, ← pow_succ]
      congr 1; omega
    rw [sum_congr rfl fun x _ => e x,
      FiniteField.sum_pow_lt_card_sub_one (ZMod p) (k-p+1) (by rw [hc]; omega), mul_zero]

/-! ## `p · y = 0` in `ZMod p²` as soon as `y ≡ 0 (mod p)` -/

lemma P_mul_eq_zero (hp : p.Prime) (y : ZMod (p^2))
    (h : ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) y = 0) : (p : ZMod (p^2)) * y = 0 := by
  have : NeZero (p^2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val y] at h ⊢
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  rw [hk]; push_cast
  rw [← mul_assoc, ← sq, P_sq, zero_mul]

/-! ## Binomial polynomials over `ZMod p²` -/

/-- `binom(T,b)` as a polynomial over `ZMod p²` (`b < p`, so `b!` is a unit). -/
noncomputable def Qb (p b : ℕ) : (ZMod (p^2))[X] :=
  C ((b.factorial : ZMod (p^2))⁻¹) * descPochhammer (ZMod (p^2)) b

lemma Qb_eval (hp : p.Prime) (b : ℕ) (hb : b < p) (n : ℕ) :
    (Qb p b).eval (n : ZMod (p^2)) = n.choose b := by
  have hcop : Nat.Coprime b.factorial (p^2) := by
    refine Nat.Coprime.pow_right 2 (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 ?_))
    rw [hp.dvd_factorial]; omega
  rw [Qb, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_assoc, mul_comm _ (b.factorial : ZMod (p^2)),
    ZMod.coe_mul_inv_eq_one _ hcop, one_mul]

lemma Qb_deriv (hp : p.Prime) (b r : ℕ) (hb : b < p) (hr : r < p) :
    (p : ZMod (p^2)) * (Qb p b).derivative.eval (r : ZMod (p^2)) = (p : ZMod (p^2)) * gb p r b := by
  have ht := eval_add_of_sq_eq_zero (Qb p b) (r : ZMod (p^2)) (p : ZMod (p^2)) (P_sq p)
  have hc := cn hp 1 r 0 b hr hb (by omega)
  simp only [one_mul, zero_mul, zero_add, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero,
    Nat.cast_zero, add_zero] at hc
  rw [← Nat.cast_add, Qb_eval hp b hb, Qb_eval hp b hb, add_comm r p, hc] at ht
  linear_combination -ht

lemma natDegree_Qb (b : ℕ) : (Qb p b).natDegree ≤ b := by
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [← descPochhammer_map (Int.castRingHom (ZMod (p^2)))]
  exact natDegree_map_le.trans (descPochhammer_natDegree ℤ b).le

/-- `A(T)` over `ZMod p²`. -/
noncomputable def Apoly (p : ℕ) : (ZMod (p^2))[X] :=
  ∑ b ∈ range p, ∑ d ∈ range p,
    C ((((b+d).choose b * 2^(b+d) : ℕ)) : ZMod (p^2)) * Qb p b ^ 2 * Qb p d ^ 2

lemma P_Lr (hp : p.Prime) (r : ℕ) (hr : r < p) :
    (p : ZMod (p^2)) * Lr p r = (p : ZMod (p^2)) * (Apoly p).derivative.eval (r : ZMod (p^2)) := by
  simp only [Lr, Apoly, derivative_sum, eval_finsetSum, mul_sum]
  refine sum_congr rfl fun b hb => sum_congr rfl fun d hd => ?_
  rw [mem_range] at hb hd
  have h1 := Qb_deriv hp b r hb hr
  have h2 := Qb_deriv hp d r hd hr
  simp only [derivative_mul, derivative_C, derivative_pow, zero_mul, zero_add, eval_add, eval_mul,
    eval_C, eval_pow, Qb_eval hp b hb, Qb_eval hp d hd, Lt, Lt1]
  push_cast
  linear_combination (-2 * ((b+d).choose b : ZMod (p^2)) * 2^(b+d) * (r.choose b : ZMod (p^2)) *
      (r.choose d : ZMod (p^2))^2) * h1
    + (-2 * ((b+d).choose b : ZMod (p^2)) * 2^(b+d) * (r.choose b : ZMod (p^2))^2 *
      (r.choose d : ZMod (p^2))) * h2

lemma natDegree_Apoly_map (hp : p.Prime) :
    ((Apoly p).map (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p))).natDegree ≤ 2*p-2 := by
  simp only [Apoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_C]
  refine natDegree_sum_le_of_forall_le _ _ fun b hb => natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [mem_range] at hb hd
  by_cases h : b + d < p
  · refine (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_C _).le
      (natDegree_pow_le_of_le 2 ((natDegree_map_le).trans (natDegree_Qb b))))
      (natDegree_pow_le_of_le 2 ((natDegree_map_le).trans (natDegree_Qb d)))).trans ?_
    omega
  · have hz : (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p))
        ((((b+d).choose b * 2^(b+d) : ℕ)) : ZMod (p^2)) = 0 := by
      rw [map_natCast, ZMod.natCast_eq_zero_iff]
      exact dvd_mul_of_dvd_left (Nat.Prime.dvd_choose_add hp hb hd (by omega)) _
    rw [hz, C_0, zero_mul, zero_mul, natDegree_zero]; omega

/-- **PROOF §5.2.** `p · ∑_{r<p} L_r = 0` in `ZMod p²`. -/
theorem sum_Lr (hp : p.Prime) : (p : ZMod (p^2)) * ∑ r ∈ range p, Lr p r = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [mul_sum, sum_congr rfl fun r hr => P_Lr hp r (mem_range.1 hr), ← mul_sum]
  apply P_mul_eq_zero hp
  set π := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
  rw [map_sum]
  have e : ∀ r ∈ range p, π ((Apoly p).derivative.eval (r : ZMod (p^2)))
      = ((Apoly p).map π).derivative.eval (r : ZMod p) := by
    intro r _; rw [derivative_map, eval_natCast_map]
  rw [sum_congr rfl e]
  have himg : (univ : Finset (ZMod p)) = (range p).image (fun r : ℕ => (r : ZMod p)) := by
    ext x; simp only [mem_univ, mem_image, mem_range, true_iff]
    exact ⟨x.val, ZMod.val_lt x, ZMod.natCast_zmod_val x⟩
  have hinj : Set.InjOn (fun r : ℕ => (r : ZMod p)) (range p) := by
    intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio] at ha hb
    simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using (ZMod.natCast_eq_natCast_iff' a b p).1 hab
  rw [← sum_image (f := fun x : ZMod p => ((Apoly p).map π).derivative.eval x) hinj, ← himg]
  exact sum_deriv_eval hp _ (natDegree_Apoly_map hp)

end MO491655.Block
end
end

section
noncomputable section
namespace SC
open Polynomial Finset Pilot MO491655.Tr
variable {R : Type} [CommRing R] {p m : ℕ} {v : R}

def bin (R : Type) [CommRing R] (j : ℕ) : R[X] :=
  C (Ring.inverse (j.factorial : R)) * descPochhammer R j

lemma intBin (hp : p.Prime) (z : (p:R)^2 = 0) {j : ℕ} (hj : j < p) (n : ℤ) :
    (bin R j).eval (n:R) = ((Ring.choose n j : ℤ) : R) := by
  have u := primeUnit z (hp.coprime_factorial_of_lt hj).symm
  rw [bin,eval_mul,eval_C,← descPochhammer_map (Int.castRingHom R),
    eval_intCast_map,eval_eq_smeval,Int.cast_id,Ring.descPochhammer_eq_factorial_smul_choose,
    nsmul_eq_mul,map_mul,map_natCast,← mul_assoc,Ring.inverse_mul_cancel _ u,one_mul]
  rfl

lemma natBin (hp : p.Prime) (z : (p:R)^2 = 0) {j : ℕ} (hj : j < p) (n : ℕ) :
    (bin R j).eval (n:R) = (n.choose j : R) := by
  simpa [Ring.choose_natCast] using intBin hp z hj (n:ℤ)

lemma halfBin (hp : p.Prime) (z : (p:R)^2 = 0) (hv : 2*v = 1) {j : ℕ} (hj : j < p) :
    (bin R j).eval (-v) = (Nat.centralBinom j : R)*(-v^2)^j := by
  have u := primeUnit z (hp.coprime_factorial_of_lt hj).symm
  rw [bin,eval_mul,eval_C,halfFall v hv]
  linear_combination (Nat.centralBinom j : R)*(-v^2)^j * Ring.inverse_mul_cancel _ u

lemma negBin (m j : ℕ) :
    Ring.choose (-1-(m:ℤ)) j = (-1:ℤ)^j * (m+j).choose j := by
  rw [show -1-(m:ℤ) = -(m+1) by ring,Ring.choose_neg,
    show (m:ℤ)+1+j-1 = ↑(m+j : ℕ) by push_cast; ring, Ring.choose_natCast,
    Units.smul_def,Int.coe_negOnePow_natCast,smul_eq_mul]

lemma dup (hv : 2*v = 1) (j : ℕ) :
    (descPochhammer R j).eval (-v^2)*(descPochhammer R j).eval (-1- -v^2) =
      (descPochhammer R (2*j)).eval (-v)*(v^2)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2*(j+1) = 2*j+1+1 by omega,descPochhammer_succ_eval,descPochhammer_succ_eval,
      descPochhammer_succ_eval,descPochhammer_succ_eval,pow_succ (v^2) j]
    have e : (-v^2-j)*(-1- -v^2-j) = (-v-↑(2*j+1 : ℕ))*(-v-↑(2*j : ℕ))*v^2 := by
      push_cast
      have a : -v^2-j = (-v-2*j)*v := by linear_combination (j:R)*hv
      have b : -1- -v^2-j = (-v-(2*j+1))*v := by linear_combination (v+1+j)*hv
      rw [a,b]; ring
    linear_combination (-v^2-j)*(-1- -v^2-j)*ih +
      (descPochhammer R (2*j)).eval (-v)*(v^2)^j*e

def g (R : Type) [CommRing R] (j : ℕ) : R[X] :=
  bin R j * (bin R j).comp (-1-X)

lemma quarter (hp : p.Prime) (z : (p:R)^2 = 0) (hv : 2*v = 1) {j : ℕ} (hj : j < p) :
    (g R j).eval (-v^2) = (Nat.centralBinom j:R)*Nat.centralBinom (2*j)*(v^6)^j := by
  have u := primeUnit z (hp.coprime_factorial_of_lt hj).symm
  rw [g,eval_mul,eval_comp,eval_sub,eval_neg,eval_one,eval_X,bin,eval_mul,eval_mul,
    eval_C,eval_C,mul_mul_mul_comm,dup hv,halfFall v hv,factorialPair,pow_mul,
    show (-v^2)^2 = v^4 by ring,show v^6 = v^4*v^2 by ring,mul_pow]
  have e := congrArg (fun x : R ↦ x^2) (Ring.inverse_mul_cancel _ u)
  linear_combination (Nat.centralBinom j:R)*Nat.centralBinom (2*j)*(v^4)^j*(v^2)^j*e
end SC
end
end

section
noncomputable section
namespace SC
open Polynomial Finset Pilot MO491655.Tr
variable {R : Type} [CommRing R] {p m : ℕ} {v : R}

lemma vandInt (a r s L : ℕ) (b : ℤ) (h : r = 0 ∨ s = 0) (hr : r ≤ a) (hl : a-r < L) :
    ∑ i ∈ range L, Ring.choose (a:ℤ) (i+r)*Ring.choose b (i+s) =
      Ring.choose (a+b) (a-r+s) := by
  rw [Ring.add_choose_eq _ (Commute.all _ _),Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Ring.choose_natCast]
  have cut (n : ℕ) (h : a-r < n) (f : ℕ → ℤ) (hf : ∀ i, a-r < i → f i = 0) :
      ∑ i ∈ range n, f i = ∑ i ∈ range (a-r+1), f i := by
    rw [← sum_range_add_sum_Ico _ (show a-r+1 ≤ n by omega),
      sum_eq_zero (s := Ico (a-r+1) n) (fun i hi ↦ hf i (mem_Ico.mp hi).1),add_zero]
  rw [cut L hl _ (by
    intro i hi; rw [Nat.choose_eq_zero_of_lt (by omega : a < i+r)]; simp)]
  have c : (∑ i ∈ range (a-r+s+1), (a.choose i : ℤ)*Ring.choose b (a-r+s-i)) =
      ∑ i ∈ range (a-r+1), (a.choose i : ℤ)*Ring.choose b (a-r+s-i) := by
    rcases h with h|h
    · apply cut _ (by omega)
      intro i hi
      rw [Nat.choose_eq_zero_of_lt (by omega : a < i)]; simp
    · simp [h]
  rw [c,← sum_range_reflect]
  refine sum_congr rfl fun i hi ↦ ?_
  simp only [mem_range] at hi
  rw [Nat.choose_symm_of_eq_add (show a = (a-r+1-1-i+r)+i by omega),
      show a-r+1-1-i+s = a-r+s-i by omega]

def diag (m j : ℕ) (x y : ℤ) :=
  ∑ i ∈ range (2*(m-j)+1), Ring.choose (x-j) (i+j) * Ring.choose (y-j) i

variable {j : ℕ}
lemma diagA (hj : j ≤ m) :
    diag m j m (-1-m) = (-1:ℤ)^m * Ring.choose (m:ℤ) (2*j) := by
  unfold diag
  rw [← Nat.cast_sub hj,Ring.choose_natCast]
  by_cases h : 2*j ≤ m
  · have e := vandInt (m-j) j 0 (2*(m-j)+1) (-1-m-j) (.inr rfl) (by omega) (by omega)
    rw [show ((m-j:ℕ):ℤ)+(-1-m-j) = -1-↑(2*j:ℕ) by omega,negBin,
      show 2*j+(m-j-j+0) = m by omega,Nat.choose_symm_of_eq_add
        (show m = (m-j-j+0)+(2*j) by omega)] at e
    have a : (-1:ℤ)^m = (-1:ℤ)^(m-j-j+0) := by
      conv => lhs; rw [show m = m-j-j+0+2*j by omega,pow_add,pow_mul]
      norm_num
    rw [a]; exact e
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < 2*j),Nat.cast_zero,mul_zero]
    refine sum_eq_zero fun i _ ↦ ?_
    rw [Ring.choose_natCast,Nat.choose_eq_zero_of_lt
      (by omega : m-j < i+j)]; simp

lemma diagB (hj : j ≤ m) :
    diag m j (-1-m) m = (-1:ℤ)^m * Ring.choose (-1-(m:ℤ)) (2*j) := by
  unfold diag
  rw [← Nat.cast_sub hj,negBin,pow_mul]
  have e := vandInt (m-j) 0 j (2*(m-j)+1) (-1-m-j) (.inl rfl) (by omega) (by omega)
  rw [show ((m-j:ℕ):ℤ)+(-1-m-j) = -1-↑(2*j:ℕ) by omega,negBin,
    show m-j-0+j = m by omega,add_comm (2*j) m,Nat.choose_symm_add] at e
  norm_num
  simpa only [add_zero,mul_comm] using e

def rowP (R : Type) [CommRing R] (m j : ℕ) : R[X] :=
  (∑ i ∈ range (2*(m-j)+1), bin R (i+j+j) * (bin R (i+j)).comp (-1-X) *
    C (((i+j+j).choose j:R) * ((i+j).choose j:R))) -
    C ((-1:R)^m) * g R j * bin R (2*j)

lemma rowInt (hp : p.Prime) (z : (p:R)^2 = 0) (pm : p = 2*m+1) (hj : j ≤ m)
    (x y : ℤ) (hy : -1-x = y) (h : diag m j x y = (-1:ℤ)^m * Ring.choose x (2*j)) :
    (rowP R m j).eval (x:R) = 0 := by
  have ey : -1-(x:R) = (y:R) := by rw [← hy]; push_cast; rfl
  simp only [rowP,g,eval_sub,eval_finsetSum,eval_mul,eval_C,eval_comp,eval_neg,eval_one,eval_X,ey]
  rw [intBin hp z (by omega : j < p),intBin hp z (by omega : j < p),
    intBin hp z (by omega : 2*j < p)]
  apply sub_eq_zero.mpr
  have a := congrArg (Int.castRingHom R) h
  simp only [diag,map_sum,map_mul,map_pow,map_neg,map_one,Int.coe_castRingHom] at a
  rw [show (-1:R)^m * (((Ring.choose x j:ℤ):R)*((Ring.choose y j:ℤ):R)) *
      ((Ring.choose x (2*j):ℤ):R) = (((Ring.choose x j:ℤ):R)*((Ring.choose y j:ℤ):R)) *
      ((-1:R)^m * ((Ring.choose x (2*j):ℤ):R)) by ring,← a,mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  simp only [mem_range] at hi
  rw [intBin hp z (by omega : i+j+j < p),intBin hp z (by omega : i+j < p)]
  have l := Ring.choose_smul_choose x (show j ≤ i+j+j by omega)
  have r := Ring.choose_smul_choose y (show j ≤ i+j by omega)
  rw [nsmul_eq_mul,Nat.add_sub_cancel] at l r
  have k := congrArg (Int.castRingHom R) (congrArg₂ (· * ·) l r)
  simp only [map_mul,map_natCast,Int.coe_castRingHom] at k
  linear_combination k
end SC
end
end

section
noncomputable section
namespace SC
open Polynomial Finset Pilot MO491655.Tr
variable {R : Type} [CommRing R] {p m : ℕ} {v : R}

def leg (p : ℕ) (t : R) : R[X] :=
  (∑ j ∈ range p, g R j * C (t^j))^2 -
    ∑ j ∈ range p, g R j * C ((Nat.centralBinom j:R)*(t*(1-t))^j)

lemma mirror (p : ℕ) (t x : R) : (leg p t).eval (-1-x) = (leg p t).eval x := by
  have e (j : ℕ) : (g R j).eval (-1-x) = (g R j).eval x := by
    simp only [g,eval_mul,eval_comp,eval_sub,eval_neg,eval_one,eval_X,sub_sub_cancel]
    ring
  simp only [leg,eval_sub,eval_pow,eval_finsetSum,eval_mul,eval_C,e]

lemma vanish (hp : p.Prime) (z : (p:R)^2 = 0) (t : R) (d : ℕ) (hd : d < p) :
    (leg p t).eval (d:R) = 0 := by
  have a (u : ℕ → R) :
      (∑ j ∈ range p, (g R j).eval (d:R)*u j) =
        ∑ j ∈ range (d+1), (d.choose j:R)*((d+j).choose j:R)*(-1)^j*u j := by
    rw [← sum_range_add_sum_Ico _ (show d+1 ≤ p by omega),
      sum_eq_zero (s := Ico (d+1) p) (fun j hj ↦ by
        simp only [mem_Ico] at hj
        rw [g,eval_mul,natBin hp z hj.2,Nat.choose_eq_zero_of_lt (by omega : d < j)]
        simp),add_zero]
    refine sum_congr rfl fun j hj ↦ ?_
    have h : j < p := by simp at hj; omega
    have b := intBin hp z h (-1-(d:ℤ))
    rw [negBin] at b
    push_cast at b
    rw [g,eval_mul,natBin hp z h,eval_comp,eval_sub,eval_neg,eval_one,eval_X,b]
    ring
  simp only [leg,eval_sub,eval_pow,eval_finsetSum,eval_mul,eval_C]
  rw [a (fun j ↦ t^j),a (fun j ↦ (Nat.centralBinom j:R)*(t*(1-t))^j)]
  have l := LSQ d (-t)
  simp only [Pn,show -t = -1*t by ring,mul_pow] at l
  simp only [show -1*t = -t by ring] at l
  apply sub_eq_zero.mpr
  convert l using 1
  · congr 1; apply sum_congr rfl; intros; ring
  · apply sum_congr rfl; intros; rw [mul_pow t]; ring

lemma near (hp : p.Prime) (z : (p:R)^2 = 0) (hv : 2*v = 1)
    (t : R) {d : ℕ} (hd : d < p) (h : (4:R)*d = p+4*(-v^2) ∨
      (4:R)*d = p+4*(-1- -v^2)) : (leg p t).eval (-v^2) = 0 := by
  have u : IsUnit (2:R) := isUnit_iff_exists_inv.mpr ⟨v,hv⟩
  have w : IsUnit (4:R) := by convert u.pow 2 using 1; norm_num
  suffices a : ∀ x : R, 4*d = p+4*x → (leg p t).eval x = 0 by
    rcases h with h|h
    · exact a _ h
    · rw [← mirror]; exact a _ h
  intro x hx
  set δ := (p:R)*v^2
  have e : (4:R)*δ = p := by unfold δ; linear_combination (p:R)*(2*v+1)*hv
  have n : δ^2 = 0 := by unfold δ; rw [mul_pow,z,zero_mul]
  have i := vanish hp z t d hd
  have j := vanish hp z t (p-1-d) (by omega)
  rw [← mirror] at j
  rw [show (d:R) = x+δ by apply w.mul_left_cancel; linear_combination hx-e,
    eval_add_of_sq_eq_zero _ _ _ n] at i
  have l : -1-((p-1-d:ℕ):R) = x+(-3*δ) := by
    push_cast [Nat.cast_sub (show d ≤ p-1 by omega),Nat.cast_sub (show 1 ≤ p by omega)]
    apply w.mul_left_cancel
    linear_combination hx+3*e
  rw [l,eval_add_of_sq_eq_zero _ _ _ (by rw [mul_pow,n,mul_zero])] at j
  apply w.mul_left_cancel
  linear_combination 3*i+j

def W (p : ℕ) (v : R) :=
  ∑ j ∈ range p, (Nat.centralBinom j:R)^2*Nat.centralBinom (2*j)*(-v^10)^j

theorem square (hp : p.Prime) (z : (p:R)^2 = 0) (hv : 2*v = 1)
    (pm : p = 2*m+1) (s : R) (hs : s^2 = 5) :
    W p v = gaussJ p ((2-s)*v^4) v ^ 2 := by
  set t := (2-s)*v^2
  have ht : t*(1-t) = -v^4 := by
    unfold t
    linear_combination -v^4*hs + (s-2)*v^2*(2*v+1)*hv
  have a : (leg p t).eval (-v^2) = 0 := by
    apply near hp z hv t (d := p/4) (by omega)
    rcases (show p = 4*(p/4)+1 ∨ p = 4*(p/4)+3 by omega) with h|h
    · left
      have e := congrArg (fun k : ℕ ↦ (k:R)) h
      push_cast at e
      linear_combination -e+(2*v+1)*hv
    · right
      have e := congrArg (fun k : ℕ ↦ (k:R)) h
      push_cast at e
      linear_combination -e-(2*v+1)*hv
  simp only [leg,eval_sub,eval_pow,eval_finsetSum,eval_mul,eval_C,ht] at a
  rw [W,gaussJ]
  convert (sub_eq_zero.mp a).symm using 1
  · refine sum_congr rfl fun j hj ↦ ?_
    rw [quarter hp z hv (mem_range.mp hj)]; ring
  · congr 1; refine sum_congr rfl fun j hj ↦ ?_
    rw [quarter hp z hv (mem_range.mp hj)]; unfold t; simp only [mul_pow]; ring
end SC
end
end

section
noncomputable section
namespace SC
open Polynomial Finset Pilot MO491655.Tr
variable {R : Type} [CommRing R] {p m : ℕ} {v : R}

lemma middle (hp : p.Prime) (z : (p:R)^2 = 0) (hv : 2*v = 1)
    (pm : p = 2*m+1) {j : ℕ} (hj : j ≤ m) : (rowP R m j).eval (-v) = 0 := by
  have l := rowInt hp z pm hj m (-1-m) rfl (diagA hj)
  have r := rowInt hp z pm hj (-1-m) m (by ring) (diagB hj)
  push_cast at l r
  have w : (p:R) = 2*m+1 := by rw [pm]; push_cast; rfl
  have n : ((p:R)*v)^2 = 0 := by rw [mul_pow,z,zero_mul]
  rw [show (m:R) = -v+p*v by rw [w]; linear_combination -(m:R)*hv,
    eval_add_of_sq_eq_zero _ _ _ n] at l
  rw [show -1-(m:R) = -v+ -(p*v) by rw [w]; linear_combination ((m:R)+1)*hv,
    eval_add_of_sq_eq_zero _ _ _ (by rw [neg_sq,n])] at r
  apply (isUnit_iff_exists_inv.mpr ⟨v,hv⟩ : IsUnit (2:R)).mul_left_cancel
  linear_combination l+r

def fr (n : ℕ) := ∑ i ∈ range (n+1), n.choose i ^ 3
def F (p : ℕ) (v : R) := ∑ n ∈ range p, (Nat.centralBinom n:R) * fr n * (v^4)^n
def term (v : R) (n k : ℕ) :=
  (Nat.centralBinom n:R) * Nat.centralBinom k * (n.choose k:R) * (k.choose (n-k):R) * (v^4)^n

lemma grid (m : ℕ) (v : R) :
    F (2*m+1) v = ∑ j ∈ range (m+1), ∑ i ∈ range (2*(m-j)+1), term v (i+j+j) (i+j) := by
  have h : F (2*m+1) v = ∑ n ∈ range (2*m+1), ∑ k ∈ range (n+1), term v n k := by
    unfold F fr
    refine sum_congr rfl fun n _ ↦ ?_
    rw [← MO491655.strehl,Nat.cast_sum,mul_sum,sum_mul]
    refine sum_congr rfl fun k hk ↦ ?_
    simp only [mem_range] at hk
    have e := Nat.choose_mul (n := 2*k) (show k ≤ n by omega)
    rw [show 2*k-k = k by omega,← Nat.centralBinom_eq_two_mul_choose] at e
    rw [sq,mul_assoc (n.choose k),mul_comm (n.choose k) ((2*k).choose n),e,term]
    push_cast; ring
  rw [h,sum_sigma',sum_sigma']
  symm
  refine sum_bij_ne_zero (fun a _ _ ↦ ⟨a.2+a.1+a.1,a.2+a.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨j,i⟩ hi _
    simp only [mem_sigma,mem_range] at hi ⊢; omega
  · rintro ⟨j,i⟩ _ _ ⟨b,a⟩ _ _ h'
    simp at h'; congr 1 <;> omega
  · rintro ⟨n,k⟩ hk ht
    simp only [mem_sigma,mem_range] at hk
    have a : n-k ≤ k := by
      by_contra! e; simp [term,Nat.choose_eq_zero_of_lt e] at ht
    refine ⟨⟨n-k,k-(n-k)⟩,by simp only [mem_sigma,mem_range]; omega,?_,?_⟩
    · simpa only [show k-(n-k)+(n-k) = k by omega,show k+(n-k) = n by omega] using ht
    · dsimp; congr 1 <;> omega
  · intros; rfl

lemma tail (hp : p.Prime) (z : (p:R)^2 = 0) {j : ℕ} (h : j < p) (e : p ≤ 2*j) :
    (Nat.centralBinom j:R)^2 = 0 := by
  have u := primeUnit z (hp.coprime_factorial_of_lt h).symm
  obtain ⟨k,hk⟩ := Nat.dvd_factorial hp.pos e
  apply ((u.pow 2).pow 2).mul_right_cancel
  rw [zero_mul,← mul_pow,← factorialPair,hk,Nat.cast_mul,mul_pow,z,zero_mul]

theorem signedW (hp : p.Prime) (z : (p:R)^2 = 0) (hv : 2*v = 1) (pm : p = 2*m+1) :
    F p v = (-1:R)^m * W p v := by
  rw [show F p v = _ from pm ▸ grid m v,W,← sum_range_add_sum_Ico _ (show m+1 ≤ p by omega),
    sum_eq_zero (s := Ico (m+1) p) (fun j hj ↦ by
      simp only [mem_Ico] at hj
      rw [tail hp z hj.2 (by omega)]; ring),add_zero,mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have b : j ≤ m := by simp at hj; omega
  have a := middle hp z hv pm b
  simp only [rowP,g,eval_sub,eval_finsetSum,eval_mul,eval_C,eval_comp,eval_neg,eval_one,eval_X,
    show -1- -v = -v by linear_combination hv] at a
  have t := congrArg (fun x : R ↦ x*(-v^2)^j) (sub_eq_zero.mp a)
  simp only [sum_mul] at t
  refine Eq.trans ?_ (t.trans ?_)
  · refine sum_congr rfl fun i hi ↦ ?_
    simp only [mem_range] at hi
    rw [halfBin hp z hv (by omega : i+j+j < p),halfBin hp z hv (by omega : i+j < p),term,
      show i+j+j-(i+j) = j by omega, Nat.choose_symm_of_eq_add (show i+j+j = (i+j)+j by omega)]
    rw [show v^4 = (-v^2)^2 by ring, ← pow_mul]; ring
  · rw [halfBin hp z hv (by omega : j < p),halfBin hp z hv (by omega : 2*j < p)]
    rw [show -v^10 = (-v^2)^5 by ring, ← pow_mul]; ring

theorem signed (hp : p.Prime) (z : (p:R)^2 = 0) (hv : 2*v = 1)
    (pm : p = 2*m+1) (s : R) (hs : s^2 = 5) :
    F p v = (-1:R)^m * gaussJ p ((2-s)*v^4) v ^ 2 := by
  rw [signedW hp z hv pm,square hp z hv pm s hs]
end SC
end
end

section
noncomputable section
namespace SC
open Polynomial Finset Pilot MO491655.Tr
variable {R : Type} [CommRing R] {p m : ℕ} {v : R}

open MO491655.Block
abbrev Z (p : ℕ) := ZMod (p^2)
def bf (n : ℕ) := Nat.centralBinom n * fr n
def ed (p r : ℕ) := mid p r r r + mid p r r (p+r)

lemma cbd (hp : p.Prime) (q r : ℕ) (hr : r < p) :
    (Nat.centralBinom (q*p+r):Z p) = (Nat.centralBinom q:Z p) *
      ((Nat.centralBinom r:Z p) + p * (q * ed p r)) := by
  simp only [Nat.centralBinom_eq_two_mul_choose,two_mul,ed,mid]
  rw [cmid hp q r q r hr hr]
  split_ifs with h
  · ring
  · rw [(clow hp r r hr hr).trans (if_neg h)]
    push_cast; ring

def fd (p r : ℕ) := ∑ b ∈ range p, 3*(r.choose b:Z p)^2*(gb p r b+gb p r (p+b))

lemma symmSum (q : ℕ) :
    ∑ a ∈ range (q+1), (q.choose a:R)^3 * a =
    ∑ a ∈ range (q+1), (q.choose a:R)^3 * (↑(q-a:ℕ):R) := by
  rw [← sum_range_reflect]
  refine sum_congr rfl fun a ha ↦ ?_
  simp only [mem_range] at ha
  rw [show q+1-1-a = q-a by omega,Nat.choose_symm (by omega)]

lemma frd (hp : p.Prime) (q r : ℕ) (hr : r < p) {u : Z p} (hu : 2*u=1) :
    (fr (q*p+r):Z p) = (fr q:Z p)*((fr r:Z p) + p * (q * (u*fd p r))) := by
  have w : (∑ a ∈ range (q+1), (q.choose a:Z p)^3 * a) = (fr q:Z p)*q*u := by
    apply (isUnit_iff_exists_inv.mpr ⟨u,hu⟩ : IsUnit (2:Z p)).mul_left_cancel
    rw [two_mul]
    nth_rw 2 [symmSum]
    rw [show 2*((fr q:Z p)*q*u) = (fr q:Z p)*q by linear_combination (fr q:Z p)*q*hu,
      ← sum_add_distrib,fr,Nat.cast_sum,sum_mul]
    refine sum_congr rfl fun a ha ↦ ?_
    push_cast [Nat.cast_sub (show a ≤ q from Nat.le_of_lt_succ (mem_range.mp ha))]; ring
  have ex (n N : ℕ) (h : n+1 ≤ N) :
      (fr n:Z p) = ∑ a ∈ range N, (n.choose a:Z p)^3 := by
    simp only [fr,Nat.cast_sum,Nat.cast_pow]
    exact sum_ext_range _ _ _ h fun i hi ↦ by simp [Nat.choose_eq_zero_of_lt hi]
  rw [ex _ ((q+1)*p) (by rw [Nat.succ_mul]; omega),sum_block, sum_comm,ex r p hr,fd,
    mul_sum,mul_sum,mul_sum,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun b hb ↦ ?_
  have e (a : ℕ) (ha : a ∈ range (q+1)) :
      (((q*p+r).choose (a*p+b):Z p))^3 =
        (q.choose a:Z p)^3 * (r.choose b:Z p)^3 +
        ((q.choose a:Z p)^3 * (↑(q-a:ℕ):Z p))*(p*3*(r.choose b:Z p)^2*gb p r b) +
        ((q.choose a:Z p)^3 * a)*(p*3*(r.choose b:Z p)^2*gb p r (p+b)) := by
    rw [cn hp _ _ _ _ hr (mem_range.mp hb) (Nat.le_of_lt_succ (mem_range.mp ha)),mul_pow,
      pow_succ (_ + _) 2,sq_P (P_sq p),mul_P (P_sq p)]
    ring
  rw [sum_congr rfl e,sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,← sum_mul,
    ← symmSum,w,← ex q _ le_rfl]
  ring

theorem bfDigit (hp : p.Prime) {u : Z p} (hu : 2*u=1) (r : ℕ) (hr : r < p) :
    ∃ k : Z p, ∀ q : ℕ, (bf (q*p+r):Z p) = bf q * ((bf r:Z p)+p*(q*k)) := by
  refine ⟨(Nat.centralBinom r:Z p)*(u*fd p r)+ed p r*fr r,fun q ↦ ?_⟩
  simp only [bf,Nat.cast_mul,cbd hp q r hr,frd hp q r hr hu]
  rw [mul_mul_mul_comm,mul_P (P_sq p)]
  ring
end SC
end
end

section
noncomputable section
namespace SC
open LaurentPolynomial Finset Pilot MO491655.Block
variable {R : Type} [CommRing R] {p m l r B : ℕ} {v : R}

def ev (R : Type) [CommRing R] : L R →+* R := eval₂ (RingHom.id R) 1
@[simp] lemma evT (i : ℤ) : ev R (T i) = 1 := by simp [ev,eval₂_T]
@[simp] lemma evC (a : R) : ev R (C a) = a := by simp [ev,eval₂_C]

def Bound (f : L R) (n : ℕ) := ∀ j : ℤ, j < 0 ∨ n ≤ j → atX j f = 0

lemma evSum (f : L R) (n : ℕ) (h : Bound f n) :
    ∑ i ∈ range n, atX i f = ev R f := by
  have e : f = ∑ i ∈ range n, T i * C (atX i f) := by
    apply extX; intro j
    rw [map_sum]
    simp only [shiftX,constX,sub_eq_zero]
    by_cases a : 0 ≤ j
    · simp_rw [show ∀ i : ℕ, j = i ↔ j.toNat = i by intro; omega]
      rw [sum_ite_eq]
      split
      · rw [Int.toNat_of_nonneg a]
      · rename_i u; simp only [mem_range] at u; apply h; omega
    · rw [h j (by omega)]
      symm; exact sum_eq_zero fun i _ ↦ if_neg (by omega)
  exact (show _ = ev R (∑ i ∈ range n, T i * C (atX i f)) by simp).trans
    (congrArg _ e.symm)

def pkt (hp : 0 < p) (r : ℕ) (f : Series R) :=
  ∑ d ∈ range 3, T d * C (cut hp (atX (r+p*(d:ℤ)) f))

lemma pktGet (hp : 0 < p) (hr : r < p) (f : Series R) (h : Bound f (3*p)) (j : ℤ) :
    cut hp (atX (r+p*j) f) = atX j (pkt hp r f) := by
  simp only [pkt,map_sum,shiftX,constX,sub_eq_zero]
  by_cases b : 0 ≤ j ∧ j ≤ 2
  · obtain ⟨_,_⟩ := b
    interval_cases j <;> norm_num [sum_range_succ]
  have a : (r:ℤ)+p*j < 0 ∨ ((3*p:ℕ):ℤ) ≤ r+p*j := by
    push_cast
    rcases lt_or_ge j 0 with hj|hj
    · left; nlinarith [mul_le_mul_of_nonneg_left (show j ≤ -1 by omega) (Int.natCast_nonneg p)]
    · right; nlinarith [mul_le_mul_of_nonneg_left (show 3 ≤ j by omega) (Int.natCast_nonneg p)]
  rw [h _ a,cutZero]
  symm; exact sum_eq_zero fun i hi ↦ if_neg (by simp at hi; omega)

lemma cutSum (hp : 0 < p) {ι : Type} (s : Finset ι) (f : ι → Plane R) :
    cut hp (∑ i ∈ s, f i) = ∑ i ∈ s, cut hp (f i) := by
  apply extPlane; intro i j; simp only [cutAt,map_sum]

lemma pktEv (hp : 0 < p) (f : Series R) (h : Bound f (3*p)) :
    ∑ r ∈ range p, ev _ (pkt hp r f) = cut hp (ev _ f) := by
  simp only [pkt,map_sum,map_mul,evT,evC,one_mul]
  rw [sum_comm,← evSum f _ h,sum_block]
  simp only [cutSum,Nat.cast_add,Nat.cast_mul,mul_comm (p:ℤ),add_comm _ (_:ℤ)]

lemma pktBase (hp : 0 < p) (_hr : r < p) (f : Series R) (h : Bound f p)
    (e : cut hp (atX r f) = sc (ct (atX r f))) : pkt hp r f = C (sc (ct (atX r f))) := by
  unfold pkt
  rw [sum_eq_single_of_mem 0 (by decide)]
  · simp [T_zero,e]
  · intro d hd a
    rw [h _ (.inr (by nlinarith [mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ d by omega) (Int.natCast_nonneg p)])),cutZero,map_zero,mul_zero]

def per (A : Series R) (l i : ℕ) := ct (atX i (A^l))
def pair (A : Series R) (l i : ℕ) (E : Series R) := ct (atX i (E*A^(l-1)))

theorem stepC1 [Fact p.Prime] (hp : 0 < p) (pm : p = 2*m+1) (A : Series (Z p))
    (hl : 0 < l) (w : 2*(l : Z p)+1 = 0) (hr : r < p)
    (hm : Bound (A^m) p) (hn : Bound (A^(p+m)) (3*p))
    (base : cut hp (atX r (A^m)) = sc (per A m r)) (i : ℕ) :
    2*per A (m+p*l) (i*p+r) = 3*per A m r*per A l i-pair A l i (pkt hp r (A^(p+m))) := by
  let g := ZMod.castHom (show p ∣ p^2 from dvd_pow_self p (by decide)) (ZMod p)
  let K := dil p (rise p) A
  let φ := red (red (red g))
  have : CharP (L (ZMod p)) p := charLaurent
  have : CharP (Plane (ZMod p)) p := charLaurent
  have e : φ (A^p-K) = 0 := by
    rw [map_sub,map_pow,sub_eq_zero]
    exact (frobDil (red (red g)) (rise p)
      (frobDil (red g) (dil p (RingHom.id _)) (frobDil g (RingHom.id _) (fun x ↦
        (ZMod.pow_card (g x)).symm))) A).symm
  have sq : (A^p-K)^2 = 0 := by
    rw [pow_two (A^p-K)]; exact nilRed (nilRed (nilRed (nilMod g))) _ _ e e
  have v' : 2*(l : Series (Z p))+1 = 0 := by
    simpa only [map_add,map_mul,map_ofNat,map_natCast,map_one,map_zero] using
      congrArg ((C : Plane (Z p) →+* Series (Z p)).comp sc) w
  have eq : 2*A^(m+p*l) = 3*(A^m*K^l)-A^(p+m)*K^(l-1) := by
    rw [pow_add,pow_mul,pow_add]
    rw [show K^l = K*K^(l-1) by rw [← pow_succ',Nat.sub_add_cancel hl]]
    linear_combination A^m*firstOrder (A^p) K sq l hl v'
  have b := regroup hp r (A^m) (A^l) _ (pktGet hp hr _ (fun j h ↦ hm j (by omega))) i
  have c := regroup hp r (A^(p+m)) (A^(l-1)) _ (pktGet hp hr _ hn) i
  rw [map_pow (dil _ _)] at b c
  rw [pktBase hp hr _ hm base,scalarX,ctC] at b
  unfold per pair
  rw [show ((i*p+r:ℕ):ℤ) = r+p*(i:ℤ) by push_cast; ring,← map_ofNat_mul ct 2,
    ← map_ofNat_mul _ 2,eq]
  simp only [map_sub,map_ofNat_mul _ 3]
  rw [b,c]; ring
end SC
end
end

section
noncomputable section
namespace SC
open LaurentPolynomial Finset Pilot MO491655.Block
variable {R : Type} [CommRing R] {p m l r B : ℕ} {v : R}

def test (o : Bool) (A : Series R) (l : ℕ) (w : ℕ → R) (c : R) (d : ℕ) (x : Plane R) :=
  (∑ i ∈ range 8, w i * ct (x * atX ((i:ℤ)-d) (A^(l-1)))) = c * value o x

structure Linear (P : Plane R → Prop) : Prop where
  zero : P 0
  add : ∀ {x y}, P x → P y → P (x+y)
  mul : ∀ (a : R) {x}, P x → P (sc a*x)

variable {P : Plane R → Prop}

lemma Linear.sub (h : Linear P) {x y : Plane R} (a : P x) (b : P y) : P (x-y) := by
  have e : sc (-1:R)*y = -y := by rw [map_neg,map_one]; ring
  rw [sub_eq_add_neg,← e]; exact h.add a (h.mul (-1) b)

lemma Linear.num (h : Linear P) (n : ℕ) [n.AtLeastTwo] {x : Plane R} (a : P x) :
    P (ofNat(n)*x) := by simpa only [map_ofNat] using h.mul (ofNat(n)) a

lemma Linear.sum (h : Linear P) {ι : Type} (s : Finset ι) (f : ι → Plane R)
    (a : ∀ i ∈ s, P (f i)) : P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact h.zero
  | insert i s hi ih =>
    rw [sum_insert hi]; exact h.add (a i (mem_insert_self _ _))
      (ih fun j hj ↦ a j (mem_insert_of_mem hj))

lemma Linear.cut (h : Linear P) (hp : 0 < p) : Linear (fun x ↦ P (Pilot.cut hp x)) :=
  ⟨by rw [cutZero]; exact h.zero,fun a b ↦ by rw [cutAdd]; exact h.add a b,
    fun c _ a ↦ by rw [cutSc]; exact h.mul c a⟩

lemma testLin (o : Bool) (A : Series R) (l : ℕ) (w : ℕ → R) (c : R) (d : ℕ) :
    Linear (test o A l w c d) := by
  refine ⟨by simp [test,value],?_,?_⟩
  · intro x y a b
    simp only [test,add_mul,map_add,mul_add,sum_add_distrib,valueAdd] at *
    rw [a,b]
  · intro a x b
    unfold test at *
    rw [valueSc,mul_left_comm c,← b,mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc (sc a),ctC]; ring

def central (x : Plane R) := x = sc (ct x)
lemma linCentral : Linear (@central R _) := by
  refine ⟨by simp [central],?_,?_⟩
  · intro x y a b
    unfold central at *
    rw [map_add,map_add,← a,← b]
  · intro a x b
    unfold central at *
    rw [ctC,map_mul,← b]

lemma valueSum (o : Bool) {ι : Type} (s : Finset ι) (f : ι → Plane R) :
    value o (∑ i ∈ s, f i) = ∑ i ∈ s, value o (f i) := by
  simp only [value,ct,AddMonoidHom.comp_apply,map_sum,mul_sum,sum_add_distrib]

lemma pktTest (o : Bool) (hp : 0 < p) (A : Series R) (l : ℕ) (w : ℕ → R) (c : R)
    (f : Series R) (r : ℕ)
    (a : ∀ d < 3, test o A l w c d (cut hp (atX (r+p*(d:ℤ)) f))) :
    ∑ i ∈ range 8, w i*pair A l i (pkt hp r f) = c*value o (ev _ (pkt hp r f)) := by
  simp only [pair,pkt,sum_mul,map_sum,mul_assoc,shiftX,scalarX,mul_sum,map_mul,evT,evC,one_mul,valueSum]
  rw [sum_comm]
  exact sum_congr rfl fun d hd ↦ a d (mem_range.mp hd)

lemma combine [Fact p.Prime] (o : Bool) (hp : 0 < p) (pm : p = 2*m+1)
    (A : Series (Z p)) (hl : 0 < l) (w : ℕ → Z p) (c s v : Z p)
    (u : IsUnit c) (hv : 2*v=1) (e : 2*(l:Z p)+1=0)
    (hm : Bound (A^m) p) (hn : Bound (A^(p+m)) (3*p))
    (base : ∀ r < p, central (cut hp (atX r (A^m))))
    (a : ∀ r < p, ∀ d < 3, test o A l w c d (cut hp (atX (r+p*(d:ℤ)) (A^(p+m)))))
    (low : ∑ i ∈ range 8, w i*per A l i = c*value o (ev _ A))
    (high : ∑ i ∈ range 8, w i*(∑ r ∈ range p, per A (m+p*l) (i*p+r)) =
      s*(c*value o (ev _ A))) :
    value o (correction hp m v (ev _ A)) = s*value o (ev _ A) := by
  have b (r : ℕ) (hr : r < p) : cut hp (atX r (A^m)) = sc (per A m r) := by
    have t := base r hr
    unfold central at t
    have g (x : Plane (Z p)) : ct (cut hp x) = ct x := by
      simpa only [ct,AddMonoidHom.comp_apply,mul_zero] using (cutAt hp x 0 0)
    rwa [g] at t
  have h (r : ℕ) (hr : r < p) :
      2*(∑ i ∈ range 8, w i*per A (m+p*l) (i*p+r)) =
        3*per A m r*(c*value o (ev _ A))-c*value o (ev _ (pkt hp r (A^(p+m)))) := by
    rw [← low,← pktTest _ _ _ _ _ _ _ _ (a r hr),mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i hi ↦ ?_
    linear_combination w i * stepC1 hp pm A hl e hr hm hn (b r hr) i
  have j := sum_congr (s₁ := range p) rfl (fun r hr ↦ h r (mem_range.mp hr))
  rw [← mul_sum,sum_comm] at j
  simp only [← mul_sum] at j
  rw [high,sum_sub_distrib,← sum_mul,← mul_sum,← mul_sum,← valueSum,pktEv hp _ hn,
    map_pow] at j
  have t : ∑ r ∈ range p, per A m r = ct (ev _ A ^ m) := by
    rw [← map_pow,← evSum _ _ hm,map_sum]; rfl
  rw [t] at j
  have vs (x y : Plane (Z p)) : value o (x-y) = value o x-value o y := by
    unfold value; simp only [map_sub]; ring
  rw [correction,valueSc,vs,mul_assoc (3 : Plane (Z p))]
  have vn (x : Plane (Z p)) : value o (3*x) = 3*value o x := by
    simpa only [map_ofNat] using valueSc o (3:Z p) x
  rw [vn,valueSc]
  apply u.mul_left_cancel
  linear_combination -v*j + s*c*value o (ev _ A)*hv
end SC
end
end

section
noncomputable section
namespace SC
open LaurentPolynomial Finset Pilot MO491655.Block
variable {R : Type} [CommRing R] {p m l r B : ℕ} {v : R}

lemma negPrec (a : Accurate p B l) (z : (p:R)^2 = 0) (u : IsUnit (2:R))
    (h i : ℕ) (hh : h ≤ 2*l) (hi : i ≤ B) :
    ((2*l-h).choose i:R) = (-1:R)^i * ((h+i).choose i:R) := by
  obtain ⟨_,k,t,e⟩ := a
  let N := p^2*B.factorial
  let x : ℤ := ↑(2*l-h:ℕ)
  let y : ℤ := -1-h
  have d : (N:ℤ) ∣ 2^k*(x-y) := by
    refine ⟨(t:ℤ),?_⟩
    have b := congrArg (fun n : ℕ ↦ (n:ℤ)) e
    unfold N x y; push_cast [Nat.cast_sub hh] at b ⊢
    linear_combination b
  have f := (Polynomial.sub_dvd_eval_sub x y (descPochhammer ℤ i))
  have g := dvd_trans d (mul_dvd_mul_left ((2:ℤ)^k) f)
  rw [Polynomial.eval_eq_smeval,Polynomial.eval_eq_smeval,
    Ring.descPochhammer_eq_factorial_smul_choose,Ring.descPochhammer_eq_factorial_smul_choose,
    nsmul_eq_mul,nsmul_eq_mul,← mul_sub,mul_left_comm] at g
  have b : (i.factorial:ℤ)*(p:ℤ)^2 ∣ (N:ℤ) := by
    unfold N; push_cast; rw [mul_comm]
    exact mul_dvd_mul_left _ (by exact_mod_cast Nat.factorial_dvd_factorial hi)
  obtain ⟨c,hc⟩ := (mul_dvd_mul_iff_left (show (i.factorial:ℤ) ≠ 0 by positivity)).mp (dvd_trans b g)
  unfold x y at hc
  rw [Ring.choose_natCast,negBin] at hc
  have r := congrArg (Int.castRingHom R) hc
  simp only [map_mul,map_ofNat,map_natCast,map_pow,map_sub,map_neg,map_one,z,zero_mul] at r
  exact sub_eq_zero.mp ((u.pow k).mul_left_cancel (by rwa [mul_zero]))

def lin (a b : R) := T 1*C b+C a

lemma linGet (a b : R) (n : ℕ) (i : ℤ) :
    atX i (lin a b^n) =
      if 0 ≤ i then (n.choose i.toNat:R)*b^i.toNat*a^(n-i.toNat) else 0 := by
  rw [lin,add_pow,map_sum]
  have h (j : ℕ) : atX i ((T 1*C b)^j*C a^(n-j)*(n.choose j:L R)) =
      if (j : ℤ) = i then (n.choose j:R)*b^j*a^(n-j) else 0 := by
    rw [mul_comm,natX,mul_pow,T_pow,mul_one,← map_pow,← map_pow,mul_assoc,← map_mul,shiftX,constX]
    split_ifs <;> first | omega | ring
  simp_rw [h]
  by_cases e : 0 ≤ i
  · rw [if_pos e]
    simp_rw [show ∀ j : ℕ, (j : ℤ) = i ↔ j = i.toNat by intro; omega]
    rw [sum_ite_eq']; split
    · rfl
    · rename_i hn; simp only [mem_range] at hn
      simp [Nat.choose_eq_zero_of_lt (show n < i.toNat by omega)]
  · rw [if_neg e]; exact sum_eq_zero fun j _ ↦ if_neg (by omega)

lemma linBd (a b : R) {n M : ℕ} (h : n < M) : Bound (lin a b^n) M := by
  intro j hj
  rw [linGet]; split
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < j.toNat)]; simp
  · rfl

lemma linNat (a b : R) (n i : ℕ) :
    atX i (lin a b^n) = (n.choose i:R)*b^i*a^(n-i) := by simp [linGet]

def U (v : R) : L R := lin 1 (-v^2)
def H (R : Type) [CommRing R] : Plane R := 1+mon (-1) 1
def zeroA (v : R) : Series R :=
  lin (C (U v)^2) (sc (-v)*H R*C (U v))

lemma zeroAt (v : R) (n i : ℕ) (hi : i ≤ n) :
    atX i (zeroA v^n) =
      sc ((n.choose i:R)*(-v)^i) * (C (U v^(2*n-i))*H R^i) := by
  rw [zeroA,linNat,mul_pow,mul_pow,← pow_mul,show 2*n-i = i+2*(n-i) by omega]
  simp only [pow_add,map_mul,map_pow,map_natCast]; ring

lemma zeroCT (v : R) (a : ℤ) (b t : ℕ) :
    ct (C (U v^t)*mon a b) =
      if 2*(b/2) = b then (Nat.centralBinom (b/2):R)*
        atX (-(a+↑(b/2))) (U v^t) else 0 := by
  change atX 0 (atX 0 (C _ * mon a b)) = _
  rw [scalarX,mon,scalarX,vi,moment,one_mul]
  split
  · rw [T_pow,mul_one,mul_left_comm _ (_:L R) (T _)]
    simp only [← T_add]
    rw [mul_left_comm,natX,mul_comm (U v^t),shiftX,zero_sub]
  · simp

lemma expandedH (n : ℕ) :
    H R^n = ∑ b ∈ range (n+1), (n.choose b:Plane R)*mon (-(b:ℤ)) b := by
  rw [H,add_comm,add_pow]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [mon,mul_pow,← map_pow,T_pow,mul_neg_one,one_pow,mul_one,mon,mul_comm,pow_one]
end SC
end
end

section
noncomputable section
namespace SC
open LaurentPolynomial Finset Pilot MO491655.Block
variable {R : Type} [CommRing R] {p m l r B : ℕ} {v : R}

lemma unit2 (hv : 2*v = 1) : IsUnit (2:R) := isUnit_iff_exists_inv.mpr ⟨v,hv⟩

lemma uAt (a : Accurate p B l) (z : (p:R)^2 = 0) (hv : 2*v = 1)
    (h i : ℕ) (hh : h ≤ 2*l) (hi : i ≤ B) :
    atX i (U v^(2*l-h)) = ((h+i).choose i:R)*v^(2*i) := by
  rw [U,linNat,negPrec a z (unit2 hv) _ _ hh hi,one_pow,mul_one,
    mul_right_comm,← mul_pow,neg_mul_neg,one_mul,pow_mul,mul_comm]

lemma scHalf (a : Accurate p B l) (z : (p:R)^2 = 0) (hv : 2*v = 1)
    (n : ℕ) (hn : n ≤ B) : (l.choose n:R)*(-v)^n = (Nat.centralBinom n:R)*v^(3*n) := by
  rw [← factorialPrecision a n hn z (unit2 hv),pow_mul,mul_right_comm,← mul_pow]
  rw [show (-4:R)*v^3 = -v by linear_combination -v*(2*v+1)*hv,mul_comm]

lemma mulMon (x y : ℤ) (b c : ℕ) : (mon x b:Plane R)*mon y c = mon (x+y) (b+c) := by
  unfold mon; rw [T_add,map_mul,pow_add]; ring

lemma cth (v : R) (t n : ℕ) (x : ℤ) (b : ℕ) :
    ct (mon x b * (C (U v^t)*H R^n)) =
      ∑ i ∈ range (n+1), (n.choose i:R)*ct (C (U v^t)*mon (x+ -↑i) (b+i)) := by
  rw [expandedH,mul_sum,mul_sum,map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← ctNat,← mulMon]; congr 1; ring

lemma zeroGen (a : Accurate p B l) (z : (p:R)^2 = 0) (hv : 2*v = 1)
    (n : ℕ) (hn : n ≤ B) : per (zeroA v) l n = (bf n:R)*(v^4)^n := by
  rw [per,zeroAt _ _ _ (hn.trans a.1),ctC,scHalf a z hv n hn,
    bf,fr,MO491655.franel,Nat.cast_mul,mul_right_comm (Nat.centralBinom n:R),
    mul_assoc, mul_assoc]
  have e : (mon 0 0:Plane R) = 1 := by simp [mon,T_zero]
  rw [← one_mul (C (U v^(2*l-n))*H R^n),← e,cth,MO491655.sum_range_even]
  · rw [Nat.cast_sum,sum_ext_range _ (n/2) (n+1) (by omega) (by
      intro j hj; rw [Nat.choose_eq_zero_of_lt (by omega : n < 2*j)]; simp)]
    simp only [sum_mul,mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases b : 2*j ≤ n
    · rw [zeroCT,zero_add (2*j),show 2*j/2 = j by omega,if_pos rfl,
        show -(0+ -↑(2*j:ℕ)+(j:ℤ)) = j by omega,uAt a z hv _ _ (by have := a.1; omega) (by omega)]
      push_cast
      rw [← Nat.centralBinom_eq_two_mul_choose,← pow_mul,show 4*n = (n-2*j)+(3*n+2*j) by omega,pow_add]
      have k : (2:R)^(n-2*j)*v^(n-2*j) = 1 := by rw [← mul_pow,hv,one_pow]
      linear_combination -(Nat.centralBinom n:R)*n.choose (2*j)*Nat.centralBinom j*((n+j).choose j:R)*v^(3*n+2*j)*k
    · simp [Nat.choose_eq_zero_of_lt (by omega : n < 2*j)]
  · intro i hi h
    rw [zeroCT,zero_add i,if_neg (fun e ↦ h ⟨i/2,by omega⟩),mul_zero]
end SC
end
end

section
noncomputable section
namespace SC
open LaurentPolynomial Finset Pilot MO491655.Block
variable {R : Type} [CommRing R] {p m l r B : ℕ} {v : R}

def zw : ℕ → ℤ
  | 0 => 489797
  | 1 => 4905824
  | 2 => -3942400
  | 3 => -154857472
  | 4 => -187432960
  | 5 => 1199570944
  | 6 => -872415232
  | _ => 0

def zd : ℤ := 2^48*27720
def wt (v : R) (i : ℕ) := (zw i:R)*2^48*v^i

def zcell (i n : ℕ) (x : ℤ) (b j : ℕ) : ℤ :=
  let k := b+j
  let t := -(x+ -↑j+↑(k/2))
  if 2*(k/2) = k ∧ 0 ≤ t then
    zw i * 2^(48-(i+3*n+2*t.toNat)) * jet n * n.choose j *
      Nat.centralBinom (k/2) * (2+n+t.toNat).choose t.toNat else 0

def zentry (d : ℕ) (x : ℤ) (b i : ℕ) : ℤ :=
  if d ≤ i then ∑ j ∈ range (i-d+1), zcell i (i-d) x b j else 0
def zread (d : ℕ) (x : ℤ) (b : ℕ) : ℤ := ∑ i ∈ range 8, zentry d x b i

lemma scale48 (hv : 2*v = 1) {n : ℕ} (hn : n ≤ 48) :
    (2:R)^48*v^n = 2^(48-n) := by
  conv => lhs; rw [show 48 = 48-n+n by omega,pow_add,mul_assoc,← mul_pow,hv,one_pow,mul_one]

lemma zCellRead (a : Accurate p B l) (z : (p:R)^2 = 0) (hv : 2*v = 1) (hb : 20 ≤ B)
    (i n : ℕ) (x : ℤ) (b j : ℕ) (hx : -1 ≤ x) (hj : j ≤ n) (hn : n ≤ i) (hi : i < 8) :
    wt v i * ((jet n:R)*v^(3*n)) * (n.choose j *
      ct (C (U v^(2*l-(2+n)))*mon (x+ -↑j) (b+j))) = (zcell i n x b j:R) := by
  have al := a.1
  rw [zeroCT,zcell]
  by_cases h : 2*((b+j)/2)=b+j
  · rw [if_pos h]
    let t : ℤ := -(x+ -↑j+↑((b+j)/2))
    by_cases q : 0 ≤ t
    · rw [if_pos ⟨h,q⟩]
      have ht : t.toNat ≤ 8 := by unfold t; omega
      have e := uAt a z hv (2+n) t.toNat (by omega) (by omega)
      rw [Int.toNat_of_nonneg q] at e
      rw [e,wt]
      simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast]
      have w := scale48 hv (show i+3*n+2*t.toNat ≤ 48 by omega)
      generalize htdef : -(x+ -↑j+↑((b+j)/2)) = t' at *
      have et : t = t' := htdef
      rw [← et]
      linear_combination (zw i:R)*jet n*n.choose j*Nat.centralBinom ((b+j)/2)*
        ((2+n+t.toNat).choose t.toNat:R)*w
    · rw [if_neg (fun e ↦ q e.2),U,linGet,if_neg q]; simp
  · simp [h]

lemma zRow (a : Accurate p B l) (z : (p:R)^2 = 0) (hv : 2*v = 1) (hb : 20 ≤ B)
    (d : ℕ) (x : ℤ) (b : ℕ) (hx : -1 ≤ x) (i : ℕ) (hi : i < 8) :
    wt v i * ct (mon x b * atX ((i:ℤ)-d) (zeroA v^(l-1))) = (zentry d x b i:R) := by
  have al := a.1
  rw [zentry]
  split
  · rename_i h
    have j : ((l-1).choose (i-d):R)*(-v)^(i-d) = (jet (i-d):R)*v^(3*(i-d)) := by
      rw [← lowerPrecision a (i-d) (by omega) (by omega) (by omega) z (unit2 hv),
        pow_mul,mul_right_comm,← mul_pow,show (-4:R)*v^3 = -v by linear_combination -v*(2*v+1)*hv,
        mul_comm]
    rw [← Nat.cast_sub h,zeroAt _ _ _ (by omega),j,mul_left_comm,ctC,
        show 2*(l-1)-(i-d) = 2*l-(2+(i-d)) by omega,cth,← mul_assoc,mul_sum,Int.cast_sum]
    exact sum_congr rfl fun k hk ↦ zCellRead a z hv hb i (i-d) x b k hx
      (Nat.le_of_lt_succ (mem_range.mp hk)) (by omega) hi
  · rw [zeroA,linGet,if_neg (by omega)]; simp

lemma zTest (a : Accurate p B l) (z : (p:R)^2 = 0) (hv : 2*v = 1) (hb : 20 ≤ B)
    {d : ℕ} {x : ℤ} {b : ℕ} (hx : -1 ≤ x) (y : ℤ)
    (e : zread d x b = zd*y) (h : value true (mon x b : Plane R) = y) :
    test true (zeroA v) l (wt v) zd d (mon x b) := by
  unfold test; rw [h,← Int.cast_mul,← e,zread,Int.cast_sum]
  exact sum_congr rfl fun i hi ↦ zRow a z hv hb d x b hx i (mem_range.mp hi)

set_option maxRecDepth 8000 in
lemma zNumbers :
    zread 0 0 0 = zd*7 ∧ zread 0 1 0 = zd*4 ∧ zread 0 2 0 = zd*0 ∧
    zread 1 0 0 = zd*7 ∧ zread 1 1 0 = zd*4 ∧ zread 1 2 0 = zd*0 ∧
    zread 1 (-1) 1 = zd*0 ∧ zread 1 0 1 = zd*24 := by decide +kernel
end SC
end
end

section
noncomputable section
namespace SC
open LaurentPolynomial Finset Pilot MO491655.Block
variable {R : Type} [CommRing R] {p m l r B : ℕ} {v : R}

variable {P : Plane R → Prop}
def waveV (o : Bool) : Plane R := crossV (alpha o) (beta o)

lemma bump (o : Bool) (a s j : ℕ) :
    (band o a s j:Plane R)*waveV o =
    if j = 0 then 2*band o a s 1 else band o a s (j+1)+band o (a+1) s (j-1) := by
  unfold band offset waveV
  cases j with
  | zero =>
    simp only [if_true,wave,crossV,pow_zero,pow_one,Int.natCast_zero,Int.natCast_one,
      neg_zero,T_zero,map_one]
    ring
  | succ j =>
    rw [if_neg (by omega),Nat.add_sub_cancel,mul_assoc,nextWave]
    unfold coord; simp only [map_mul,map_pow]; ring

lemma waveSpan (u : IsUnit (2:R)) (h : Linear P) (o : Bool) (a s b : ℕ)
    (e : ∀ g j, 2*g+j = b → P (band o (a+g) s j)) :
    P (C (offset o a s)*waveV o^b) := by
  have q (i g j : ℕ) (w : 2*g+j+i = b) : P (band o (a+g) s j*waveV o^i) := by
    induction i generalizing g j with
    | zero => rw [pow_zero,mul_one]; exact e _ _ (by omega)
    | succ i ih =>
      rw [pow_succ',← mul_assoc,bump]
      split
      · rw [mul_assoc]; exact h.num 2 (ih _ _ (by omega))
      · rw [add_mul,add_assoc a]; exact h.add (ih _ _ (by omega)) (ih _ _ (by omega))
  obtain ⟨x,hx⟩ := isUnit_iff_exists_inv.mp u
  have eq : sc x*band o (a+0) s 0 = (C (offset o a s):Plane R) := by
    have y : 2*sc x = 1 := by simpa only [map_mul,map_ofNat,map_one] using congrArg sc hx
    simp only [band,wave,pow_zero,Int.natCast_zero,neg_zero,T_zero,map_one,add_zero]
    linear_combination C (offset o a s)*y
  rw [← eq,mul_assoc]; exact h.mul x (q _ _ _ (by omega))

structure ZSpan (d : ℕ) (P : Plane R → Prop) : Prop extends Linear P where
  one : P 1
  w : d ≠ 2 → P (mon 1 0)
  sq : d ≠ 2 → P (mon 2 0)
  iv : d = 1 → P (mon (-1) 1)
  v : d = 1 → P (mon 0 1)

lemma zBand {d n i t b g j : ℕ} (hp : 0 < p) (h : ZSpan d P)
    (hn : 2*n < 3*p) (hi : i ≤ n) (ht : t ≤ 2*n-i) (hb : b ≤ i)
    (hg : 2*g+j = b) (hd : (d=2 ∧ 2*n < p) ∨ (d=0 ∧ i < p) ∨ (d=1 ∧ p ≤ i)) :
    P (cut hp (band true (t+g) b j)) := by
  have f : (offset true (t+g) b : L R) = T ((↑(t+g:ℕ):ℤ)-b) := by
    simp only [offset,coord,alpha,beta,ite_true,one_mul,T_pow,mul_one,T_sub]
  by_cases j0 : j = 0
  · subst j
    rw [bandZero,f,latticeT]
    apply h.toLinear.num 2
    split
    · rename_i w; obtain ⟨k,e⟩ := w
      rw [e,Int.mul_ediv_cancel_left _ (by omega)]
      have l : 0 ≤ k := by
        by_contra! kn
        have := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (Int.natCast_nonneg p)
        omega
      have m : k ≤ 2 := by
        by_contra! kn
        have := mul_le_mul_of_nonneg_left (show 3 ≤ k by omega) (Int.natCast_nonneg p)
        omega
      have c : d = 2 → k = 0 := by
        intro w; by_contra kn
        have := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (Int.natCast_nonneg p)
        omega
      interval_cases k
      · simpa [T_zero] using h.one
      · simpa [mon] using h.w (by omega)
      · simpa [mon] using h.sq (by omega)
    · rw [map_zero]; exact h.zero
  by_cases jp : j = p
  · subst j
    rw [bandP,f]
    simp only [alpha,beta,ite_true,one_pow,mul_one,T_pow,← T_add,latticeT]
    by_cases w : (p : ℤ) ∣ (↑(t+g:ℕ):ℤ)-b
    · obtain ⟨k,e⟩ := w
      have l : -1 ≤ k := by
        by_contra! kn
        have := mul_le_mul_of_nonneg_left (show k ≤ -2 by omega) (Int.natCast_nonneg p)
        omega
      have m : k ≤ 0 := by
        by_contra! kn
        have := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (Int.natCast_nonneg p)
        omega
      rw [e,show (p : ℤ)*k+p = p*(k+1) by ring,
        if_pos (dvd_mul_right _ _),if_pos (dvd_mul_right _ _),
        Int.mul_ediv_cancel_left _ (by omega),Int.mul_ediv_cancel_left _ (by omega)]
      have e' : crossV (T k) (T (k+1)) = (mon k 1 : Plane R) := by
        rw [mon,vi,crossV,crossV,T_add,map_mul,map_one,pow_one]; ring
      rw [e']; interval_cases k
      · exact h.iv (by omega)
      · exact h.v (by omega)
    · rw [if_neg w,if_neg (fun e ↦ w ((dvd_add_left (dvd_refl _)).mp e))]
      simp [crossV]; exact h.zero
  rw [offGrid hp _ _ _ (by omega) j0 jp]; exact h.zero
end SC
end
end

section
noncomputable section
namespace SC
open LaurentPolynomial Finset Pilot MO491655.Block
variable {R : Type} [CommRing R] {p m l r B : ℕ} {v : R}

lemma zSpan {P : Plane R → Prop} {n i d : ℕ} (hp : 0 < p) (h : ZSpan d P)
    (hv : 2*v = 1) (hn : 2*n < 3*p)
    (hd : (d=2 ∧ 2*n < p) ∨ (d=0 ∧ i < p) ∨ (d=1 ∧ p ≤ i)) :
    P (cut hp (atX i (zeroA v^n))) := by
  by_cases hi : i ≤ n
  · have f := h.toLinear.cut hp
    rw [zeroAt _ _ _ hi,expandedH,mul_sum]
    apply f.mul
    apply f.sum
    intro b hb
    simp only [mem_range] at hb
    rw [mul_left_comm,← map_natCast sc]
    apply f.mul
    have g (k t : ℕ) (ht : t+k ≤ 2*n-i) :
        P (cut hp (C (U v^k)*(C (offset true t b)*waveV true^b))) := by
      induction k generalizing t with
      | zero =>
        rw [pow_zero,map_one,one_mul]
        apply waveSpan (unit2 hv) f
        exact fun x j w ↦ zBand hp h hn hi (by omega) (by omega) w hd
      | succ k ih =>
        have e : (offset true (t+1) b:L R) = T 1*offset true t b := by
          simp only [offset,coord,alpha,beta,ite_true,one_mul,pow_succ]; ring
        have q : C (U v^(k+1))*(C (offset true t b)*waveV true^b) =
            sc (-v^2)*(C (U v^k)*(C (offset true (t+1) b)*waveV true^b))+
            C (U v^k)*(C (offset true t b)*waveV true^b) := by
          rw [e,pow_succ]; simp only [map_mul,U,lin,map_add,map_one,sc,RingHom.comp_apply]; ring
        rw [q]; exact f.add (f.mul _ (ih _ (by omega))) (ih _ (by omega))
    simpa [offset,mon,waveV,alpha,beta,vi] using g (2*n-i) 0 (by omega)
  · rw [zeroA,linNat,Nat.choose_eq_zero_of_lt (by omega : n < i),Nat.cast_zero,
      zero_mul,zero_mul,cutZero]; exact h.zero

lemma zBasis (a : Accurate p B l) (z : (p:R)^2 = 0) (hv : 2*v = 1) (hb : 20 ≤ B)
    (d : ℕ) (hd : d ≤ 1) : ZSpan d (test true (zeroA v) l (wt v) zd d) := by
  obtain ⟨a0,a1,a2,b0,b1,b2,b3,b4⟩ := zNumbers
  obtain ⟨_,y0,y1,y2,y3,y4⟩ := valI (R := R)
  have t := @zTest R _ p l B v a z hv hb
  refine ⟨testLin ..,?_,?_,?_,?_,?_⟩
  · rw [show (1:Plane R) = mon 0 0 by simp [mon,T_zero]]
    interval_cases d
    · exact t (by decide) _ a0 (by simpa using y0)
    · exact t (by decide) _ b0 (by simpa using y0)
  · intro; interval_cases d
    · exact t (by decide) _ a1 (by simpa using y1)
    · exact t (by decide) _ b1 (by simpa using y1)
  · intro; interval_cases d
    · exact t (by decide) _ a2 (by simpa using y2)
    · exact t (by decide) _ b2 (by simpa using y2)
  · rintro rfl; exact t (by decide) _ b3 (by simpa using y3)
  · rintro rfl; exact t (by decide) _ b4 (by simpa using y4)

lemma zApply (a : Accurate p B l) (z : (p:R)^2 = 0) (hv : 2*v = 1) (hb : 20 ≤ B)
    (hp : 0 < p) (pm : p = 2*m+1) (hr : r < p) (d : ℕ) (hd : d < 3) :
    test true (zeroA v) l (wt v) zd d (cut hp (atX (r+p*(d:ℤ)) (zeroA v^(p+m)))) := by
  rw [← Nat.cast_mul,← Nat.cast_add]
  by_cases h : d = 2
  · subst d
    rw [zeroA,linNat,Nat.choose_eq_zero_of_lt (by omega : p+m < r+p*2),Nat.cast_zero,zero_mul,
      zero_mul,cutZero]
    exact (testLin ..).zero
  apply zSpan hp (zBasis a z hv hb d (by omega)) hv (by omega)
  interval_cases d <;> simp <;> omega

lemma zBase (hp : 0 < p) (pm : p = 2*m+1) (hv : 2*v = 1) (r : ℕ) :
    central (cut hp (atX r (zeroA v^m))) := by
  apply zSpan hp (d := 2) _ hv (by omega) (.inl ⟨rfl,by omega⟩)
  exact ⟨linCentral,by simp [central,ct],by simp,by simp,by simp,by simp⟩
end SC
end
end

section
noncomputable section
namespace SC
open LaurentPolynomial Finset Pilot MO491655.Block
variable {R : Type} [CommRing R] {p m l r B : ℕ} {v : R}

def zarr (i : ℕ) : ℤ := zw i*2^(48-5*i)*bf i
lemma zEq : (∑ i ∈ range 8, zarr i) = zd*5 ∧ (∑ i ∈ range 8, zarr i*i) = 0 := by
  decide +kernel

def gf (v : R) (i : ℕ) := (bf i:R)*(v^4)^i
lemma wgf (hv : 2*v = 1) (i : ℕ) (hi : i < 8) :
    wt v i*gf v i = (zarr i:R) := by
  unfold wt gf zarr; push_cast
  linear_combination (zw i:R)*bf i*scale48 hv (show 5*i ≤ 48 by omega)

lemma zlow (hv : 2*v = 1) : ∑ i ∈ range 8, wt v i*gf v i = (zd:R)*5 := by
  rw [sum_congr rfl (fun i hi ↦ wgf hv i (mem_range.mp hi)),← Int.cast_sum,zEq.1]
  push_cast; rfl

lemma ztheta (hv : 2*v = 1) : ∑ i ∈ range 8, wt v i*gf v i*i = 0 := by
  rw [sum_congr rfl (fun i hi ↦ by rw [wgf hv i (mem_range.mp hi),← Int.cast_natCast,← Int.cast_mul]),
    ← Int.cast_sum,zEq.2,Int.cast_zero]

lemma zDigit (hp : p.Prime) (h : p ≠ 2) {v : Z p} (hv : 2*v=1) (hr : r < p) :
    ∃ k : Z p, ∀ i : ℕ, gf v (i*p+r) = gf v i*(gf v r+i*k) := by
  have e : v^p = v*(1+p*(-(q2 p:Z p))) := by
    apply ((unit2 hv).pow p).mul_left_cancel
    rw [← mul_pow,hv,one_pow,two_pow_p hp h]
    have q : (1+(p:Z p)*q2 p)*(1+p*(-(q2 p:Z p))) = 1 := by
      rw [mul_P (P_sq p)]; ring
    linear_combination -(1+(p:Z p)*q2 p)*(1+p*(-(q2 p:Z p)))*hv-q
  have a : (v^4)^p = v^4*(1+p*(-4*(q2 p:Z p))) := by
    rw [← pow_mul,mul_comm 4 p,pow_mul,e,mul_pow,one_add_P_pow (P_sq p)]; push_cast; ring
  obtain ⟨k,hk⟩ := bfDigit hp hv r hr
  refine ⟨p*(k-4*q2 p*bf r)*(v^4)^r,fun i ↦ ?_⟩
  have b : (v^4)^(i*p) = (v^4)^i*(1+p*(i*(-4*(q2 p:Z p)))) := by
    rw [mul_comm i p,pow_mul,a,mul_pow,one_add_P_pow (P_sq p)]; ring
  unfold gf
  rw [hk,pow_add,b]
  have f := mul_P (P_sq p) (bf r) (i*k) 1 (i*(-4*(q2 p:Z p)))
  linear_combination (bf i:Z p)*(v^4)^i*(v^4)^r*f

lemma zhigh (hp : p.Prime) (h : p ≠ 2) {v : Z p} (hv : 2*v=1) :
    ∑ i ∈ range 8, wt v i*(∑ r ∈ range p, gf v (i*p+r)) = F p v*((zd:Z p)*5) := by
  simp only [mul_sum]
  rw [sum_comm,F,sum_mul]
  refine sum_congr rfl fun r hr ↦ ?_
  obtain ⟨k,e⟩ := zDigit hp h hv (mem_range.mp hr)
  have a : (Nat.centralBinom r:Z p)*fr r*(v^4)^r = gf v r := by simp [gf,bf]
  rw [a,← zlow hv]
  calc
    _ = ∑ i ∈ range 8, (gf v r*(wt v i*gf v i)+(wt v i*gf v i*i)*k) :=
      sum_congr rfl fun i _ ↦ by rw [e]; ring
    _ = _ := by rw [sum_add_distrib,← mul_sum,← sum_mul,ztheta hv,zero_mul,add_zero]

lemma valueSub (o : Bool) (x y : Plane R) : value o (x-y) = value o x-value o y := by
  unfold value; simp only [map_sub]; ring
lemma valueNum (o : Bool) (n : ℕ) [n.AtLeastTwo] (x : Plane R) :
    value o (ofNat(n)*x) = ofNat(n)*value o x := by
  simpa only [map_ofNat] using valueSc o (ofNat(n):R) x

lemma valP : value true (polyP : Plane R) = 80 := by
  have t : (C (T (-1)):Plane R)*C (T 1) = 1 := by rw [← map_mul,← T_add]; norm_num [T_zero]
  have e : (polyP:Plane R) = mon 2 0-6*mon 1 0+8*mon 0 0+2*mon 0 1-8*mon (-1) 1 := by
    simp only [polyP,unitInf,quad,mon,pow_zero,pow_one,mul_one,T_zero,map_one,one_mul,
      map_sub,map_mul,map_ofNat,show (T 2:L R) = T 1*T 1 by rw [← T_add]; norm_num]
    linear_combination (8-4*C (T 1))*t
  obtain ⟨_,a,b,c,d,g⟩ := valI (R := R)
  rw [e]; simp only [valueSub,valueAdd,valueNum,a,b,c,d,g]; ring

lemma zEval (hv : 2*v=1) : ev _ (zeroA v) = sc ((v^2)^2)*polyP := by
  have t : (C (T (-1)):Plane R)*C (T 1) = 1 := by rw [← map_mul,← T_add]; norm_num [T_zero]
  have e : 2*sc v = 1 := by simpa only [map_mul,map_ofNat,map_one] using congrArg sc hv
  have b : C (U v) = 1-sc v^2*C (T 1) := by
    simp only [U,lin,map_add,map_mul,map_neg,map_pow,map_one,sc,RingHom.comp_apply]; ring
  simp only [zeroA,lin,map_add,map_mul,evT,evC,one_mul,b,H,mon,pow_one,map_neg,map_pow,
    polyP,unitInf,quad,map_sub,map_one,map_ofNat]
  ring_nf
  grind
end SC
end
end

section
noncomputable section
namespace SC
open LaurentPolynomial Finset Pilot MO491655.Block
variable {R : Type} [CommRing R] {p m l r B : ℕ} {v : R}

lemma unitZ [hp : Fact p.Prime] (h : 17 ≤ p) : IsUnit (zd:Z p) := by
  rw [show zd = ((2^48*27720:ℕ):ℤ) by norm_num [zd],Int.cast_natCast]
  exact primeUnit (P_sq p) (((hp.out.coprime_factorial_of_lt (show 16 < p by omega)).symm.pow_left 5).of_dvd_left
    (show 2^48*27720 ∣ (Nat.factorial 16)^5 by decide))

lemma valZero (hv : 2*v=1) : value true (ev _ (zeroA v)) = 5 := by
  rw [zEval hv,valueSc,valP]
  linear_combination 5*(2*v+1)*(4*v^2+1)*hv

theorem zeroEnd [hp : Fact p.Prime] (h : 17 ≤ p) (pm : p = 2*m+1) {v : Z p} (hv : 2*v=1) :
    value true (correction (by omega : 0 < p) m v polyP) = 80*F p v := by
  obtain ⟨l,a⟩ := largeTop (show Odd p from ⟨m,pm⟩) (20*p)
  have hl := a.1
  have b : 20 ≤ 20*p := by omega
  have w := halfIndex a (by omega) (P_sq p) (unit2 hv)
  have y := zeroGen a (P_sq p) hv
  have z := zeroGen (a.grow pm) (P_sq p) hv
  have e : value true (correction hp.out.pos m v (ev _ (zeroA v))) =
      F p v*value true (ev _ (zeroA v)) := by
    apply combine true hp.out.pos pm (zeroA v) (by omega : 0 < l) (wt v) zd _ _ (unitZ h) hv w
      (linBd _ _ (by omega)) (linBd _ _ (by omega)) (fun r _ ↦ zBase _ pm hv r)
      (fun _ hr ↦ zApply a (P_sq p) hv b _ pm hr)
    · rw [valZero hv,← zlow hv]
      refine sum_congr rfl fun i hi ↦ ?_
      rw [y i (by simp at hi; omega)]; rfl
    · rw [valZero hv,← zhigh hp.out (by omega) hv]
      refine sum_congr rfl fun i hi ↦ congrArg _ (sum_congr rfl fun r hr ↦ ?_)
      simp only [mem_range] at hi hr
      exact z _ (by nlinarith)
  have u : IsUnit v := isUnit_iff_exists_inv.mpr ⟨2,by rwa [mul_comm]⟩
  have q : correction hp.out.pos m v (sc ((v^2)^2)*polyP) =
      sc ((v^2)^2)*correction hp.out.pos m v polyP := squareScale _ pm (unit2 hv) true v _ (u.pow 2)
  rw [zEval hv,q,valueSc,valueSc,valP] at e
  apply ((u.pow 2).pow 2).mul_left_cancel
  linear_combination e

theorem transfer [hp : Fact p.Prime] (h : 17 ≤ p) (pm : p = 2*m+1) {v : Z p} (hv : 2*v=1)
    {s : Z p} (e : value false (correction (by omega : 0 < p) m v orig) = 80*s) :
    s = F p v := by
  have u : IsUnit (80:Z p) := by
    simpa using primeUnit (P_sq p) ((hp.out.coprime_factorial_of_lt (show 16 < p by omega)).symm.of_dvd_left
      (show 80 ∣ Nat.factorial 16 by decide))
  exact u.mul_left_cancel ((Pilot.infinity h pm v s hv e).symm.trans (zeroEnd h pm hv))
end SC
end
end

section
noncomputable section
namespace SC
open LaurentPolynomial Finset Pilot MO491655.Block
variable {R : Type} [CommRing R] {p m l r B : ℕ} {v : R}

open MO491655.Tr
def midSum (n : ℕ) (D E : R) :=
  ∑ j ∈ range (n+1), (n.choose j:R)*((n+j).choose j:R)*E^j*D^(n-j)
def rowA (n : ℕ) (r : R) := ∑ j ∈ range (n+1), (n.choose j:R)^2*r^j
lemma rowCn (n : ℕ) (r : R) : Cn n 1 r 1 1 = rowA n r := by
  rw [Cn_expand,← sum_range_reflect]
  refine sum_congr rfl fun i hi ↦ ?_
  simp only [mem_range] at hi
  rw [show n+1-1-i = n-i by omega,Nat.choose_symm (by omega),show n-(n-i) = i by omega]
  simp

lemma midStep (n : ℕ) (r q u t : R) (h : t*u=1) :
    t^n*Cn n (u+r) (u*q+r) (u+1) (u*q+1) =
    midSum n ((1-r)*(1-q)) (r+q+u*q+t*r) := by
  have d : t*((u+r)*(u*q+1)-(u*q+r)*(u+1)) = (1-r)*(1-q) := by
    linear_combination (1-r)*(1-q)*h
  have e : t*((u*q+r)*(u+1)) = r+q+u*q+t*r := by
    linear_combination (q+u*q+r)*h
  rw [Cn_det,mul_sum,midSum,← d,← e]
  refine sum_congr rfl fun j hj ↦ ?_
  simp only [mem_range] at hj
  rw [mul_pow t,mul_pow t]
  conv => lhs; lhs; rw [show n = j+(n-j) by omega,pow_add]
  ring

open Polynomial hiding C in
lemma splitMid (n : ℕ) (r q : R) :
    atX 0 (midSum n ((1-C r)*(1-C q)) (C r+C q+ -T (-1)*C q+ -T 1*C r)) =
      rowA n r*rowA n q := by
  let u : L R := -T (-1)
  let t : L R := -T 1
  have h : t*u=1 := by simp only [t,u,neg_mul_neg,← T_add]; norm_num [T_zero]
  rw [← midStep _ _ _ u t h]
  let φ := (Polynomial.C : L R →+* Polynomial (L R)).comp (LaurentPolynomial.C : R →+* L R)
  let z := Polynomial.C u*(Polynomial.C (1:R)*X+Polynomial.C q).map LaurentPolynomial.C
  let y := (Polynomial.C (1:R)*X+Polynomial.C 1).map LaurentPolynomial.C
  have Q (a : R) :
      Polynomial.C (u+LaurentPolynomial.C a)*X+Polynomial.C (u*LaurentPolynomial.C q+LaurentPolynomial.C a) =
        φ 1*z+φ a*y := by
    simp only [z,y,φ,RingHom.comp_apply,map_add,map_mul,map_one,Polynomial.map_add,
      Polynomial.map_mul,map_C,map_X,Polynomial.map_one]; ring
  have Q1 := Q 1
  rw [map_one] at Q1
  rw [Cn,Q,Q1,← mul_pow,hom_expand,finsetSum_coeff,mul_sum,map_sum]
  have get (k : ℕ) (a : R) :
      atX 0 (t^n*(φ a*z^k*y^(2*n-k)).coeff n) =
        if k = n then a*rowA n q else 0 := by
    let g := (Polynomial.C (1:R)*X+Polynomial.C q)^k*
      (Polynomial.C (1:R)*X+Polynomial.C 1)^(2*n-k)
    have b : φ a*z^k*y^(2*n-k) =
        Polynomial.C (u^k)*Polynomial.C (LaurentPolynomial.C a)*g.map LaurentPolynomial.C := by
      simp only [φ,z,y,g,RingHom.comp_apply,mul_pow,map_pow,Polynomial.map_mul,Polynomial.map_pow]; ring
    rw [b,← Polynomial.C_mul,coeff_C_mul,coeff_map]
    split
    · subst k
      rw [show t^n*(u^n*LaurentPolynomial.C a*LaurentPolynomial.C (g.coeff n)) =
        (t*u)^n*LaurentPolynomial.C (a*g.coeff n) by rw [mul_pow,map_mul]; ring,h,one_pow,one_mul,
        constX,if_pos rfl]
      unfold g; rw [show 2*n-n=n by omega,← Cn, rowCn]
    · rename_i ne
      have d : t^n*(u^k*LaurentPolynomial.C a*LaurentPolynomial.C (g.coeff n)) =
          T ((n:ℤ)-k)*LaurentPolynomial.C ((-1)^n*(-1)^k*a*g.coeff n) := by
        unfold t u
        rw [neg_pow,neg_pow (T (-1):L R),T_pow,T_pow,mul_one,mul_neg_one,T_sub]
        simp only [map_mul,map_pow,map_neg,map_one]; ring
      rw [d,shiftX,constX,if_neg (by omega)]
  simp_rw [get]
  rw [sum_ite_eq',if_pos (by simp; omega),mul_pow,← Cn,rowCn]
end SC
end
end

section
noncomputable section
namespace SC
open LaurentPolynomial Finset Pilot MO491655.Block
variable {R : Type} [CommRing R] {p m l r B : ℕ} {v : R}

open MO491655.Digit
def det (R : Type) [CommRing R] : Plane R := 1+2*C wz
def off (R : Type) [CommRing R] : Plane R := 2*C wz-2*vz
def pencil (R : Type) [CommRing R] : Series R :=
  T 1*C (-4*off R) + lin 1 (-det R)^2

lemma pencilEv : ev _ (pencil R) = sc ((2:R)^2)*orig := by
  simp only [pencil,lin,map_add,map_mul,map_pow,evT,evC,map_ofNat,det,off,orig]; ring

lemma outer (n : ℕ) :
    atX 0 (rowA n (2*(1+T 1):L R)*rowA n (2*(1+T (-1)))) = (aN n:R) := by
  simp only [rowA,sum_mul_sum,map_sum,aN,Fn,Nat.cast_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  have t : (1+T (-1):L R) = T (-1)*(T 1+1) := by
    rw [mul_add,← T_add]; norm_num [T_zero]
  rw [t]
  have e :
      (n.choose i:L R)^2*(2*(1+T 1))^i*((n.choose j:L R)^2*(2*(T (-1)*(T 1+1)))^j) =
      C ((n.choose i:R)^2*(n.choose j:R)^2*2^(i+j))*(T (-(j:ℤ))*(T 1+1)^(i+j)) := by
    simp only [map_pow,map_mul,map_natCast,map_ofNat,pow_add,mul_pow,T_pow,mul_neg_one]
    ring
  rw [e,scalarX,shiftX,zero_sub,neg_neg,binAt,if_pos (by omega),Int.toNat_natCast,
    Nat.choose_symm_of_eq_add (show i+j = j+i by omega)]
  push_cast; ring

lemma midCT (n : ℕ) : ct (midSum n (det R) (off R)) = (aN n:R) := by
  let a : L R := 2*(1+T 1)
  let b : L R := 2*(1+T (-1))
  have e : (1+T 1:L R)+(1+T (-1)) = wz := by
    have t : (T 1:L R)*T (-1)=1 := by rw [← T_add]; norm_num [T_zero]
    unfold wz; linear_combination -t
  have h : a+b = 2*wz := by unfold a b; rw [← mul_add,e]
  have g : a*b = 4*wz := by unfold a b wz; ring
  have d : det R = (1-C a)*(1-C b) := by
    rw [det,show (1-C a)*(1-C b) = (1-C (a+b)+C (a*b):Plane R) by simp only [map_add,map_mul]; ring,h,g]
    simp only [map_mul,map_ofNat]; ring
  have f : off R = C a+C b+ -T (-1)*C b+ -T 1*C a := by
    rw [← map_add,h]; simp only [off,vz,crossV,a,b,map_mul,map_ofNat]; ring
  rw [d,f,ct,AddMonoidHom.comp_apply,splitMid,outer]

lemma pencilAt (n : ℕ) (i : ℤ) :
    atX i (pencil R^n) =
    ∑ j ∈ range (n+1), (n.choose j:Plane R)*(-4)^j*
      (off R^j * atX (i-j) (lin 1 (-det R)^(2*(n-j)))) := by
  unfold pencil
  rw [add_pow (T 1*C (-4*off R)) (lin 1 (-det R)^2) n,map_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm,natX,mul_pow,T_pow,mul_one,← map_pow,← pow_mul,mul_assoc,shiftX,scalarX,mul_pow]; ring

lemma pencilBd {n M : ℕ} (h : 2*n < M) : Bound (pencil R^n) M := by
  intro i hi; rw [pencilAt]
  refine sum_eq_zero fun j hj ↦ ?_
  simp only [mem_range] at hj
  rw [linBd _ _ (show 2*(n-j) < 2*(n-j)+1 by omega) _ (by omega)]; ring

lemma pencilLow {n i : ℕ} (h : i ≤ n) :
    atX i (pencil R^n) =
    ∑ j ∈ range (i+1), sc ((n.choose j:R)*(-4)^j*((2*(n-j)).choose (i-j):R)*
      (-1)^(i-j))*(off R^j*det R^(i-j)) := by
  rw [pencilAt,← sum_range_add_sum_Ico _ (show i+1 ≤ n+1 by omega),
    sum_eq_zero (s := Ico (i+1) (n+1)) (fun j hj ↦ by
      simp only [mem_Ico] at hj; rw [linGet,if_neg (by omega)]; ring),add_zero]
  refine sum_congr rfl fun j hj ↦ ?_
  simp only [mem_range] at hj
  rw [← Nat.cast_sub (by omega : j ≤ i),linNat,one_pow,neg_pow (det R)]
  simp only [map_mul,map_pow,map_natCast,map_neg,map_one,map_ofNat]; ring

set_option maxHeartbeats 600000 in
lemma origGen (a : Accurate p B l) (z : (p:R)^2 = 0) (hv : 2*v = 1)
    (n : ℕ) (hn : n ≤ B) : per (pencil R) l n = (aN n:R) := by
  rw [per,pencilLow (hn.trans a.1),← midCT (R := R) n,midSum]
  apply congrArg ct
  refine sum_congr rfl fun j hj ↦ ?_
  have b := a.1
  simp only [mem_range] at hj
  rw [mul_comm (l.choose j:R),factorialPrecision a j (by omega) z (unit2 hv),
    show 2*(l-j) = 2*l-2*j by omega,negPrec a z (unit2 hv) _ _ (by omega) (by omega),
    show 2*j+(n-j) = n+j by omega]
  have g := Nat.choose_mul (n := n+j) (k := 2*j) (s := j) (by omega)
  rw [show n+j-j=n by omega,show 2*j-j=j by omega,← Nat.centralBinom_eq_two_mul_choose,
    Nat.choose_symm_of_eq_add (show n+j = 2*j+(n-j) by omega)] at g
  simp only [map_mul,map_pow,map_neg,map_one,map_natCast]
  have u := congrArg (fun k : ℕ ↦ (k:Plane R)) g
  push_cast at u
  have s : (-1:Plane R)^(n-j)*(-1)^(n-j)=1 := by rw [← mul_pow,show (-1:Plane R)*(-1)=1 by ring,one_pow]
  linear_combination off R^j*det R^(n-j)*(u + (Nat.centralBinom j:Plane R)*((n+j).choose (n-j):Plane R)*s)
end SC
end
end

section
noncomputable section
namespace SC
open LaurentPolynomial Finset Pilot MO491655.Block
variable {R : Type} [CommRing R] {p m l r B : ℕ} {v : R}

def md : ℕ → ℕ → ℕ → ℤ
  | 0, a, b => if 2*(b/2)=b then (Nat.centralBinom (b/2):ℤ)*Nat.centralBinom (a+b/2) else 0
  | n+1, a, b => md n a b + 2*md n (a+1) b
def me (n : ℕ) : ℕ → ℕ → ℕ → ℤ
  | 0, a, b => md n a b
  | j+1, a, b => 2*me n j (a+1) b-2*me n j a (b+1)
def ow : ℕ → ℤ
  | 0 => 726063688493921
  | 1 => -51176573536418
  | 2 => -7477598933436
  | 3 => 4343867128345
  | 4 => -726320229475
  | 5 => 36986982468
  | 6 => -677340354
  | _ => 4020197
def entryO (d a b i : ℕ) : ℤ :=
  if d ≤ i then
    let n := i-d
    ∑ j ∈ range (n+1), (jet j:ℤ)*((2+2*j+(n-j)).choose (n-j):ℤ)*me (n-j) j a b
  else 0
def dotO (d a b : ℕ) := ∑ i ∈ range 8, ow i*entryO d a b i
def wtO (R : Type) [CommRing R] (i : ℕ) := (ow i:R)

lemma mdRead (n a b : ℕ) : ct (zm a b * det R^n) = (md n a b:R) := by
  induction n generalizing a with
  | zero => simp only [md,pow_zero,mul_one,momentZ]; split <;> simp
  | succ n ih =>
    have e : zm a b*det R = zm a b + 2*zm (a+1) b := by unfold zm det; ring
    rw [pow_succ',← mul_assoc,e,add_mul,mul_assoc (2:Plane R),map_add,map_ofNat_mul ct 2,ih,ih,md]
    push_cast; ring

lemma meRead (n j a b : ℕ) : ct (zm a b * (off R^j*det R^n)) = (me n j a b:R) := by
  induction j generalizing a b with
  | zero => rw [me,pow_zero,one_mul,mdRead]
  | succ j ih =>
    have e : zm a b*off R = 2*zm (a+1) b - 2*zm a (b+1) := by unfold zm off; ring
    rw [pow_succ',mul_assoc (off R),← mul_assoc,e,sub_mul,mul_assoc (2:Plane R),mul_assoc (2:Plane R),
      map_sub,map_ofNat_mul ct 2,map_ofNat_mul ct 2,ih,ih,me]
    push_cast; ring

lemma origRead (a : Accurate p B l) (z : (p:R)^2 = 0) (u : IsUnit (2:R)) (hb : 20 ≤ B)
    (d x b i : ℕ) (hi : i < 8) :
    ct (zm x b * atX ((i:ℤ)-d) (pencil R^(l-1))) = (entryO d x b i:R) := by
  have al := a.1
  rw [entryO]
  split
  · rename_i h
    rw [← Nat.cast_sub h,pencilLow (by omega),mul_sum,map_sum,Int.cast_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    simp only [mem_range] at hj
    rw [mul_left_comm,ctC,meRead,mul_comm (((l-1).choose j):R),lowerPrecision a j (by omega)
      (by omega) (by omega) z u,show 2*(l-1-j) = 2*l-(2+2*j) by omega,
      negPrec a z u _ _ (by omega) (by omega)]
    have e : (-1:R)^(i-d-j)*(-1)^(i-d-j) = 1 := by rw [← mul_pow,neg_mul_neg,one_mul,one_pow]
    push_cast
    linear_combination (jet j:R)*((2+2*j+(i-d-j)).choose (i-d-j):R)*(me (i-d-j) j x b:R)*e
  · rw [pencilBd (show 2*(l-1)<2*l+1 by omega) _ (by omega),mul_zero,map_zero,Int.cast_zero]

lemma oTest (a : Accurate p B l) (z : (p:R)^2 = 0) (u : IsUnit (2:R)) (hb : 20 ≤ B)
    {d x b : ℕ} (y : ℤ) (e : dotO d x b = 240*y) (h : value false (zm x b:Plane R) = y) :
    test false (pencil R) l (wtO R) 240 d (zm x b) := by
  have q := congrArg (Int.castRingHom R) e
  simp only [dotO,map_sum,map_mul,map_ofNat,Int.coe_castRingHom] at q
  unfold test; rw [h,← q]
  exact sum_congr rfl fun i hi ↦ congrArg _ (origRead a z u hb d x b i (mem_range.mp hi))

open MO491655.Digit
set_option maxRecDepth 10000 in
theorem oNumbers :
    dotO 0 0 0 = 240*7 ∧ dotO 1 0 0 = 240*7 ∧ dotO 1 1 0 = 240*(-24) ∧
    dotO 1 0 1 = 240*24 ∧ dotO 2 0 0 = 240*7 ∧ dotO 2 1 0 = 240*(-24) ∧
    dotO 2 2 0 = 240*(-16) ∧
    (∑ i ∈ range 8, ow i*aN i) = 240*320 ∧ (∑ i ∈ range 8, ow i*Bq i) = 0 := by
  decide +kernel
end SC
end
end

section
noncomputable section
namespace SC
open LaurentPolynomial Finset Pilot MO491655.Block
variable {R : Type} [CommRing R] {p m l r B : ℕ} {v : R}

variable {P : Plane R → Prop} {d i n : ℕ}
structure OSpan (d : ℕ) (P : Plane R → Prop) : Prop extends Linear P where
  one : P 1
  w : 1 ≤ d → P (zm 1 0)
  sq : 2 ≤ d → P (zm 2 0)
  v : d = 1 → P (zm 0 1)

def project (x : Plane R) := C (atX 0 x)
lemma projV : project (zm 0 1:Plane R) = 0 := by
  rw [project,zm,pow_zero,one_mul,vz,moment,if_neg (by decide),map_zero]

lemma projZ (n : ℕ) : project (zm n 0:Plane R) = zm n 0 := by
  simp only [project,zm,pow_zero,mul_one,← map_pow,constX,ite_true]

lemma part (b : Bool) (h : OSpan d P) {x : Plane R} {r : ℕ}
    (e : Col false r x) (t : if b then d=1 else r=d) :
    P (if b then x-project x else project x) := by
  induction e with
  | plus a b' u w =>
    have g (x y : Plane R) : project (x+y) = project x + project y := by simp [project]
    rw [g]; cases b <;> simp only [Bool.false_eq_true,ite_true,ite_false] at *
    · exact h.add u w
    · rw [add_sub_add_comm]; exact h.add u w
  | scale c a u =>
    have g (x : Plane R) : project (sc c*x) = sc c*project x := by
      simp only [project,sc,RingHom.comp_apply,scalarX,map_mul]
    rw [g]; cases b <;> simp only [Bool.false_eq_true,ite_true,ite_false] at *
    · exact h.mul c u
    · rw [← mul_sub]; exact h.mul c u
  | one =>
    simp only [show project (1:Plane R) = 1 by simp [project],sub_self]
    split; exact h.zero; exact h.one
  | w a =>
    simp only [Bool.false_eq_true,ite_false,projZ,sub_self]
    split; exact h.zero; exact h.w (by split at t <;> omega)
  | sq a =>
    simp only [Bool.false_eq_true,ite_false,projZ,sub_self]
    split
    · exact h.zero
    · rename_i u; rw [if_neg u] at t; exact h.sq (by omega)
  | v a =>
    simp only [Bool.false_eq_true,ite_false,projV,sub_zero]
    split
    · rename_i u; rw [if_pos u] at t; exact h.v t
    · exact h.zero
  | inv _ f | iv _ f => contradiction

lemma oBand (hp : 0 < p) (h : OSpan d P) (hd : d ≤ 2) (hn : 2*n < 3*p)
    (hl : d*p ≤ i) (hi : i < (d+1)*p) {b j a : ℕ}
    (ha : a+j ≤ i) (hb : j ≤ b) (hc : i+b ≤ 2*n) (ht : b ≤ i) :
    P (cut hp (band false a 0 j)) := by
  by_cases j0 : j = 0
  · subst j
    have u := part false h (origZero hp hd (show a < (d+1)*p by omega)) rfl
    simp only [Bool.false_eq_true,ite_false,bandZero,project,map_ofNat_mul _ 2,constX,
      map_mul,map_ofNat] at u
    rw [bandZero]; exact u
  have l : j < 2*p := by omega
  by_cases jp : j = p
  · subst j
    have q : d = 1 := by interval_cases d <;> norm_num at hi hl ⊢ <;> omega
    have u := part true h (origBand hp le_rfl a 0 p
      ⟨l,by simp; omega,by omega,fun _ ↦ rfl,by omega⟩) q
    simp only [ite_true,bandP,project,crossV,map_add,scalarX,coeffT] at u
    rw [bandP]; simpa [crossV] using u
  rw [offGrid hp _ _ _ l j0 jp]; exact h.zero

lemma oSpan (hp : 0 < p) (h : OSpan d P) (u : IsUnit (2:R))
    (hd : d ≤ 2) (hn : 2*n < 3*p) (hl : d*p ≤ i) (hi : i < (d+1)*p) :
    P (cut hp (atX i (pencil R^n))) := by
  have f := h.toLinear.cut hp
  rw [pencilAt]
  apply f.sum
  intro j hj
  simp only [mem_range] at hj
  rw [linGet]
  split
  case isFalse => simp only [mul_zero,cutZero]; exact h.zero
  case isTrue w =>
    rw [show ((i:ℤ)-j).toNat = i-j by omega]
    by_cases q : 2*(n-j) < i-j
    · rw [Nat.choose_eq_zero_of_lt q,Nat.cast_zero,zero_mul,zero_mul,mul_zero,mul_zero,cutZero]; exact h.zero
    rw [one_pow,mul_one,neg_pow (det R)]
    have eq : (n.choose j:Plane R)*(-4)^j*(off R^j*(((2*(n-j)).choose (i-j):Plane R)*
        ((-1)^(i-j)*det R^(i-j)))) =
        sc ((n.choose j:R)*(-4)^j*((2*(n-j)).choose (i-j):R)*(-1)^(i-j))*
        (zm 0 0*(off R^j*det R^(i-j))) := by
      simp only [map_mul,map_pow,map_ofNat,map_neg,map_one,map_natCast,zm,pow_zero]; ring
    rw [eq]; apply f.mul
    have y (a b k : ℕ) (ha : a+b+k ≤ i) (hb : b+k ≤ j) : P (cut hp (zm a b*off R^k)) := by
      induction k generalizing a b with
      | zero =>
        rw [pow_zero,mul_one]
        have r : (zm a b:Plane R) = C (offset false a 0)*waveV false^b := by
          simp [zm,offset,waveV,coord,alpha,beta,vz,wz,T_zero]
        rw [r]; apply waveSpan u f
        intro g t e
        exact oBand hp h hd hn hl hi (b := b) (by omega) (by omega) (by omega) (by omega)
      | succ k ih =>
        have e : zm a b*off R = 2*zm (a+1) b-2*zm a (b+1) := by unfold zm off; ring
        rw [pow_succ',← mul_assoc,e,sub_mul,mul_assoc (2:Plane R),mul_assoc (2:Plane R)]
        exact f.sub (f.num 2 (ih _ _ (by omega) (by omega))) (f.num 2 (ih _ _ (by omega) (by omega)))
    have g (a k : ℕ) (ha : a+k+j ≤ i) : P (cut hp (zm a 0*(off R^j*det R^k))) := by
      induction k generalizing a with
      | zero => rw [pow_zero,mul_one]; exact y _ _ _ (by omega) (by omega)
      | succ k ih =>
        have e : zm a 0*(off R^j*det R^(k+1)) = zm a 0*(off R^j*det R^k)+
            2*(zm (a+1) 0*(off R^j*det R^k)) := by unfold zm det; ring
        rw [e]; exact f.add (ih _ (by omega)) (f.num 2 (ih _ (by omega)))
    exact g 0 _ (by omega)
end SC
end
end

section
noncomputable section
namespace SC
open Polynomial Finset Pilot MO491655.Tr
variable {R : Type} [CommRing R] {p m : ℕ} {v : R}

open LR MO491655.Digit
def S (p : ℕ) := ∑ n ∈ range p, (aN n : ℤ)

variable [hp : Fact p.Prime]

def toWitt (p : ℕ) [Fact p.Prime] : ZMod (p^2) →+* Ring2 p (Integers p) :=
  ZMod.castHom (ringChar.dvd (by rw [Nat.cast_pow]; exact squareZero)) _

theorem concrete (pm : p = 2*m+1) {w : ZMod (p^2)} (hw : 2*w = 1)
    (s v : Integers p) (hs : s^2 = 5) (hv : 2*v = 1) :
    toWitt p (F p w) = (-1:Ring2 p (Integers p))^m * gauss p s v^2 := by
  have a : 2*q p v = 1 := by simpa [map_ofNat] using congrArg (q p) hv
  have b : q p s^2 = 5 := by simpa [map_ofNat] using congrArg (q p) hs
  have e : toWitt p w = q p v := by
    apply (isUnit_iff_exists_inv.mpr ⟨_,a⟩ : IsUnit (2:Ring2 p (Integers p))).mul_left_cancel
    rw [a,← map_ofNat (toWitt p) 2,← map_mul,hw,map_one]
  rw [gauss,param,map_mul,map_sub,map_ofNat,map_pow,← signed hp.out squareZero a pm _ b]
  simp only [F,map_sum,map_mul,map_natCast,map_pow,e]

def Split (p : ℕ) (n : ℤ) : Prop :=
  (∀ x y : ℤ, (p%20=1 ∨ p%20=9) → (p:ℤ)=x^2+5*y^2 → n ≡ 4*x^2-2*p [ZMOD (p:ℤ)^2]) ∧
  (∀ x y : ℤ, (p%20=3 ∨ p%20=7) → 2*(p:ℤ)=x^2+5*y^2 → n ≡ 2*x^2-2*p [ZMOD (p:ℤ)^2])

lemma descend {n t : ℤ} (h : (n : Ring2 p (Integers p)) = (t : Ring2 p (Integers p))) :
    n ≡ t [ZMOD (p:ℤ)^2] := by
  rw [Int.modEq_iff_dvd,← integerDescent,Int.cast_sub,h,sub_self]

end SC
end
end

section
noncomputable section
namespace SC
open Polynomial Finset Pilot MO491655.Tr
variable {R : Type} [CommRing R] {p m : ℕ} {v : R}

def Inert (p : ℕ) : Prop := p%20=11 ∨ p%20=13 ∨ p%20=17 ∨ p%20=19
def Goal (p : ℕ) := Split p (S p) ∧ (Inert p → S p ≡ 0 [ZMOD (p:ℤ)^2])

open MO491655.Digit
lemma small (hp : p.Prime) (ho : Odd p) (hlt : p < 17) : Goal p := by
  have e : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
    have := hp.two_le
    have a : p ≠ 9 := by rintro rfl; revert hp; decide
    have b : p ≠ 15 := by rintro rfl; revert hp; decide
    obtain ⟨k,hk⟩ := ho
    omega
  have o : ¬ (p%20 = 1 ∨ p%20 = 9) := by omega
  refine ⟨⟨fun x y c _ ↦ (o c).elim,?_⟩,?_⟩
  · intro x y c n
    have y1 : y^2 = 1 := by
      have a : y^2 ≤ 2 := by nlinarith [sq_nonneg x,show p ≤ 7 by omega]
      have b : y = -1 ∨ y = 0 ∨ y = 1 := by
        have : -2 < y ∧ y < 2 := by constructor <;> nlinarith
        omega
      rcases b with b|b|b
      · rw [b]; norm_num
      · rw [b] at n
        rcases (show p=3 ∨ p=7 by omega) with rfl|rfl <;> norm_num at n
        · have : -3 < x ∧ x < 3 := by constructor <;> nlinarith
          obtain ⟨l,u⟩ := this
          interval_cases x <;> norm_num at n
        · have : -4 < x ∧ x < 4 := by constructor <;> nlinarith
          obtain ⟨l,u⟩ := this
          interval_cases x <;> norm_num at n
      · rw [b]; norm_num
    rw [y1] at n
    rcases (show p=3 ∨ p=7 by omega) with rfl|rfl <;> norm_num at n
    · rw [show x^2 = 1 by omega]
      decide +kernel
    · rw [show x^2 = 9 by omega]
      decide +kernel
  · intro c
    unfold Inert at c
    rcases (show p=11 ∨ p=13 by omega) with rfl|rfl
    · have : (∑ n ∈ range 11, aN n) % 121 = 0 := by decide +kernel
      rw [Int.ModEq,S,← Nat.cast_sum]; norm_num only [Nat.cast_ofNat,Int.reducePow]; omega
    · have : (∑ n ∈ range 13, aN n) % 169 = 0 := by decide +kernel
      rw [Int.ModEq,S,← Nat.cast_sum]; norm_num only [Nat.cast_ofNat,Int.reducePow]; omega

end SC
end
end

section
noncomputable section
namespace SC
open LaurentPolynomial Finset Pilot MO491655.Block
variable {R : Type} [CommRing R] {p m l r B : ℕ} {v : R}

open MO491655.Digit
lemma basisO (a : Accurate p B l) (z : (p:R)^2 = 0) (u : IsUnit (2:R)) (hb : 20 ≤ B)
    (d : ℕ) (hd : d ≤ 2) : OSpan d (test false (pencil R) l (wtO R) 240 d) := by
  obtain ⟨a0,b0,b1,b2,c0,c1,c2,_⟩ := oNumbers
  obtain ⟨y0,y1,y2,y3⟩ := valZ (R := R)
  have t := @oTest R _ p l B a z u hb
  refine ⟨testLin ..,?_,?_,?_,?_⟩
  · rw [show (1:Plane R) = zm 0 0 by simp [zm]]
    interval_cases d
    · exact t _ a0 (by norm_num; exact y0)
    · exact t _ b0 (by norm_num; exact y0)
    · exact t _ c0 (by norm_num; exact y0)
  · intro; interval_cases d
    · exact t _ b1 (by norm_num; exact y1)
    · exact t _ c1 (by norm_num; exact y1)
  · intro; interval_cases d; exact t _ c2 (by norm_num; exact y2)
  · rintro rfl; exact t _ b2 (by norm_num; exact y3)

lemma valO : value false (ev _ (pencil R)) = 320 := by
  have e : (orig:Plane R) = zm 2 0-2*zm 1 0+2*zm 0 1 := by simp [orig,zm]
  obtain ⟨_,a,b,c⟩ := valZ (R := R)
  rw [pencilEv,valueSc,e,valueAdd,valueSub,valueNum,valueNum,a,b,c]; ring

lemma oLow : ∑ i ∈ range 8, wtO R i*(aN i:R) = 240*320 := by
  have e := congrArg (Int.castRingHom R) oNumbers.2.2.2.2.2.2.2.1
  simpa only [wtO,map_sum,map_mul,map_natCast,map_ofNat,Int.coe_castRingHom] using e

lemma oMom : ∑ i ∈ range 8, wtO R i*(Bq i:R) = 0 := by
  have e := congrArg (Int.castRingHom R) oNumbers.2.2.2.2.2.2.2.2
  simpa only [wtO,map_sum,map_mul,map_natCast,map_zero,Int.coe_castRingHom] using e

lemma oHigh (hp : p.Prime) (h : p ≠ 2) :
    ∑ i ∈ range 8, wtO (Z p) i*(∑ r ∈ range p, (aN (i*p+r):Z p)) = (S p:Z p)*(240*320) := by
  have e (i : ℕ) : ∑ r ∈ range p, (aN (i*p+r):Z p) =
      (S p:Z p)*aN i+(Bq i:Z p)*(p*∑ r ∈ range p, Mr p r) := by
    have g := sum_Lr hp
    calc
      _ = ∑ r ∈ range p, ((aN r:Z p)*aN i+(Bq i:Z p)*(p*Mr p r)+(i*aN i)*(p*Lr p r)) :=
        sum_congr rfl fun r hr ↦ by rw [a_digit hp h i r (mem_range.mp hr)]; ring
      _ = _ := by simp only [sum_add_distrib,← sum_mul,← mul_sum,g,mul_zero,add_zero,S,
                    Int.cast_sum,Int.cast_natCast]
  calc
    _ = ∑ i ∈ range 8, ((S p:Z p)*(wtO (Z p) i*aN i)+
        (wtO (Z p) i*Bq i)*(p*∑ r ∈ range p, Mr p r)) :=
      sum_congr rfl fun i _ ↦ by rw [e i]; ring
    _ = _ := by rw [sum_add_distrib,← mul_sum,← sum_mul,oLow,oMom,zero_mul,add_zero]

theorem original [hp : Fact p.Prime] (h : 17 ≤ p) (pm : p = 2*m+1) {v : Z p} (hv : 2*v=1) :
    value false (correction hp.out.pos m v orig) = 80*(S p:Z p) := by
  obtain ⟨l,a⟩ := largeTop (show Odd p from ⟨m,pm⟩) (20*p)
  have hl := a.1
  have b : 20 ≤ 20*p := by omega
  have u := unit2 hv
  have w := halfIndex a (by omega) (P_sq p) u
  have y := origGen a (P_sq p) hv
  have z := origGen (a.grow pm) (P_sq p) hv
  have t : IsUnit (240:Z p) := by
    simpa using primeUnit (P_sq p) ((hp.out.coprime_factorial_of_lt (show 16 < p by omega)).symm.of_dvd_left
      (show 240 ∣ Nat.factorial 16 by decide))
  have e : value false (correction hp.out.pos m v (ev _ (pencil (Z p)))) =
      (S p:Z p)*value false (ev _ (pencil (Z p))) := by
    apply combine false hp.out.pos pm (pencil (Z p)) (by omega : 0 < l) (wtO _) 240 _ _ t hv w
      (pencilBd (by omega)) (pencilBd (by omega))
    · intro r hr
      apply oSpan hp.out.pos (d:=0) _ u (by omega) (by omega) (by simp) (by simpa)
      exact ⟨linCentral,by simp [central,ct],by simp,by simp,by simp⟩
    · intro r hr d hd
      rw [← Nat.cast_mul,← Nat.cast_add]
      apply oSpan hp.out.pos (basisO a (P_sq p) u b d (by omega)) u (by omega) (by omega)
      · rw [mul_comm]; omega
      · rw [Nat.succ_mul,mul_comm d]; omega
    · rw [valO,← oLow]
      refine sum_congr rfl fun i hi ↦ ?_
      rw [y i (by simp at hi; omega)]
    · rw [valO,← oHigh hp.out (by omega)]
      refine sum_congr rfl fun i hi ↦ congrArg _ (sum_congr rfl fun r hr ↦ ?_)
      simp only [mem_range] at hi hr
      exact z _ (by nlinarith)
  have q : correction hp.out.pos m v (sc ((2:Z p)^2)*orig) =
      sc ((2:Z p)^2)*correction hp.out.pos m v orig := by
    simpa [Uof,Dof] using squareScale hp.out.pos pm u false v 2 u
  rw [valO,pencilEv,q,valueSc] at e
  apply (u.pow 2).mul_left_cancel
  linear_combination e

theorem comparison [hp : Fact p.Prime] (h : 17 ≤ p) (pm : p = 2*m+1) {v : Z p} (hv : 2*v=1) :
    (S p:Z p) = F p v := transfer h pm hv (original h pm hv)
end SC
end
end

section
noncomputable section
namespace SC
open LR
variable {p m : ℕ} [hp : Fact p.Prime]
lemma halfExists (pm : p = 2*m+1) : ∃ v : Z p, 2*v = 1 := by
  have h : Nat.Coprime 2 p := (Nat.coprime_two_left.mpr ⟨m,pm⟩)
  exact isUnit_iff_exists_inv.mp (by simpa using Pilot.primeUnit (MO491655.Block.P_sq p) h :
    IsUnit (2:Z p))

theorem bridge (h : 17 ≤ p) (pm : p = 2*m+1) (s v : Integers p)
    (hs : s^2 = 5) (hv : 2*v = 1) :
    (S p:Ring2 p (Integers p)) = (-1:Ring2 p (Integers p))^m * gauss p s v^2 := by
  obtain ⟨w,hw⟩ := halfExists pm
  rw [← map_intCast (toWitt p),comparison h pm hw,concrete pm hw s v hs hv]

theorem bigSplit (h : 17 ≤ p) (pm : p = 2*m+1) : Split p (S p) := by
  obtain ⟨s,v,hs,hv,a,b⟩ := splitSquares p (by omega)
  have e := bridge h pm s v hs hv
  constructor
  · intro x y c n
    apply descend
    rw [e,a x y c n,(show Even m from ⟨m/2,by omega⟩).neg_one_pow,one_mul]
    push_cast; rfl
  · intro x y c n
    apply descend
    rw [e,b x y c n,(show Odd m from ⟨m/2,by omega⟩).neg_one_pow]
    push_cast; ring
end SC
end
end

section
noncomputable section
namespace SC
open PowerSeries
variable {k : Type} [Field k] {p m : ℕ}

variable [hp : Fact p.Prime] [CharP k p]

lemma derivMon (Y : k⟦X⟧) (hy : constantCoeff Y = 0) (n : ℕ) :
    coeff (p-1) (Y^n*derivative k Y) =
      if n = p-1 then constantCoeff (derivative k Y)^p else 0 := by
  have pp := hp.out.pos
  obtain ⟨L,rfl⟩ := X_dvd_iff.mpr hy
  by_cases h : p-1 ≤ n
  · rw [mul_pow,mul_assoc,coeff_X_pow_mul']
    split
    · rename_i le
      have e : n = p-1 := by omega
      rw [if_pos e,show p-1-n=0 by omega,coeff_zero_eq_constantCoeff,map_mul,map_pow,
        Derivation.leibniz,derivative_X]
      simp only [smul_eq_mul,map_add,map_mul,constantCoeff_X,zero_mul,
        zero_add,mul_one]
      rw [← pow_succ,show n+1=p by omega]
    · rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  have d := coeff_derivative ((X*L)^(n+1)) (p-1)
  have w : ((p-1:ℕ):k)+1 = 0 := by
    rw [← Nat.cast_succ,show (p-1).succ=p by omega,CharP.cast_eq_zero k p]
  rw [w,mul_zero,derivative_pow,Nat.add_sub_cancel,mul_assoc,← map_natCast C,
    coeff_C_mul] at d
  exact (mul_eq_zero.mp d).resolve_left (by
    rw [CharP.cast_eq_zero_iff k p]; exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega))

lemma pullRead (Y : k⟦X⟧) (hy : constantCoeff Y = 0) (F : Polynomial k) :
    coeff (p-1) (F.eval₂ C Y*derivative k Y) =
      F.coeff (p-1)*constantCoeff (derivative k Y)^p := by
  induction F using Polynomial.induction_on' with
  | add f g a b =>
    rw [Polynomial.eval₂_add,add_mul,map_add,a,b,Polynomial.coeff_add,add_mul]
  | monomial n c =>
    rw [Polynomial.eval₂_monomial,mul_assoc,coeff_C_mul,derivMon Y hy,
      Polynomial.coeff_monomial]; split <;> ring

lemma readPth (F D : k⟦X⟧) :
    coeff (p-1) (F*D^p) = coeff (p-1) F * constantCoeff D^p := by
  have d : X ∣ D-C (constantCoeff D) := X_dvd_iff.mpr (by simp)
  have a := pow_dvd_pow_of_dvd d p
  let : CharP k⟦X⟧ p := ⟨fun n ↦ by
    rw [← CharP.cast_eq_zero_iff k p n,← map_natCast (C : k →+* k⟦X⟧)]
    exact ⟨fun h ↦ by simpa using congrArg constantCoeff h, fun h ↦ by rw [h,map_zero]⟩⟩
  rw [sub_pow_char,← map_pow] at a
  have v := X_pow_dvd_iff.mp (dvd_mul_of_dvd_right a F) (p-1) (Nat.sub_lt hp.out.pos (by decide))
  rw [mul_sub,map_sub,coeff_mul_C] at v
  exact sub_eq_zero.mp v

def polyC (b : k) : Polynomial k :=
  Polynomial.X*(Polynomial.X^2+Polynomial.X+Polynomial.C b)

lemma cubicRead (pm : p = 2*m+1) (b : k) (Y : k⟦X⟧) (hy : constantCoeff Y = 0) :
    coeff (p-1) ((RP.cubic (C b) Y)^m*derivative k Y) =
      Pilot.atX 0 (Pilot.cubicH b^m)*constantCoeff (derivative k Y)^p := by
  have e := pullRead (p:=p) Y hy (polyC b^m)
  rw [Polynomial.eval₂_pow,polyC,Polynomial.eval₂_mul,Polynomial.eval₂_add,
    Polynomial.eval₂_add,Polynomial.eval₂_pow,Polynomial.eval₂_X,Polynomial.eval₂_C] at e
  rw [RP.cubic,e]
  congr 1
  rw [mul_pow,show p-1=m+m by omega,Polynomial.coeff_X_pow_mul]
  have q := MO491655.coeff_trinomial (1:k) 1 b m
  have t := MO491655.RegS.ctZ (1:k) 1 b m
  simp only [map_one,one_mul,one_pow,mul_one] at q t
  exact q.trans t.symm

theorem inertDifferential (pm : p = 2*m+1) (b : k) (Y : k⟦X⟧) (hy : constantCoeff Y = 0)
    (hn : constantCoeff (derivative k Y) ≠ 0)
    (h : RP.cubic (C b) X*(derivative k Y)^2 = -5*RP.cubic (C b) Y)
    (h5 : (-5:k)^m = -1) (h2 : (2:k) ≠ 0) : Pilot.atX 0 (Pilot.cubicH b^m) = 0 := by
  have t := congrArg (fun x : k⟦X⟧ ↦ x^m*derivative k Y) h
  change (_*_)^m*_ = (_*_)^m*_ at t
  rw [mul_pow,mul_pow (-5:k⟦X⟧),mul_assoc,← pow_mul,← pow_succ,← pm,
    show (-5:k⟦X⟧)^m = -1 by
      simpa only [map_pow,map_neg,map_ofNat,map_one] using congrArg C h5,neg_one_mul,neg_mul] at t
  have e := congrArg (coeff (p-1)) t
  rw [readPth,map_neg,cubicRead pm _ _ hy] at e
  have v := cubicRead pm b X (by simp)
  rw [derivative_X,mul_one,map_one,one_pow,mul_one] at v
  rw [v] at e
  apply mul_right_cancel₀ (pow_ne_zero p hn)
  apply mul_left_cancel₀ h2
  linear_combination e
end SC
end
end

section
noncomputable section
namespace SC
open PowerSeries
variable {k : Type} [Field k] {p m : ℕ}

def u5 (s x : k⟦X⟧) := 16*x^2+4*(5-s)*x-s*(2-s)
def v5 (s x : k⟦X⟧) := 80*x^2+20*(1-s)*x-s*(2-s)
def w5 (s x : k⟦X⟧) :=
  u5 s x*v5 s x+2*x*((32*x+4*(5-s))*v5 s x-(160*x+20*(1-s))*u5 s x)

set_option maxHeartbeats 2000000 in
lemma check5 (s x : k⟦X⟧) (h : s^2 = 5) :
    (16*x^2+16*x+(2-s))*w5 s x^2 =
      400*x^2*u5 s x^4-80*x*u5 s x^2*v5 s x^2+(2-s)*v5 s x^4 := by
  unfold w5 u5 v5
  ring_nf
  have s3 : s^3 = 5*s := by linear_combination s*h
  have s4 : s^4 = 25 := by linear_combination (s^2+5)*h
  have s5 : s^5 = 25*s := by linear_combination s*s4
  have s6 : s^6 = 125 := by linear_combination s^2*s4+25*h
  have s7 : s^7 = 125*s := by linear_combination s*s6
  have s8 : s^8 = 625 := by linear_combination (s^4+25)*s4
  have s9 : s^9 = 625*s := by linear_combination s*s8
  simp only [s9,s8,s7,s6,s5,s4,s3,h]
  ring

lemma d5 (a b c : k) :
    derivative k (C a*X^2+C b*X-C c) = 2*C a*X+C b := by
  rw [map_sub,map_add,Derivation.leibniz,Derivation.leibniz,derivative_C,derivative_C,derivative_C,
    derivative_pow,derivative_X]
  simp only [smul_eq_mul]; norm_num; ring

lemma d5alg (x u v i a b : k⟦X⟧) (h : v*i=1) :
    v^3*((-5)*(u^2*i^2+x*(2*u*a*i^2+u^2*(2*i*(-i^2*b))))) =
      -5*u*(u*v+2*x*(a*v-b*u)) := by
  have e : v^3*i^2 = v := by rw [show v^3 = v*v^2 by ring,mul_assoc,← mul_pow,h]; ring
  have f : v^3*i^3 = 1 := by rw [← mul_pow,h,one_pow]
  linear_combination (-5*u^2-10*x*u*a)*e+10*x*u^2*b*f

def m5 (s : k) := C (-5:k)*(X*(u5 (C s) X^2*(v5 (C s) X)⁻¹^2))

lemma d5form (s : k) (h : constantCoeff (v5 (C s) X) ≠ 0) :
    v5 (C s) X^3 * derivative k (m5 s) = -5*u5 (C s) X*w5 (C s) X := by
  have du : derivative k (u5 (C s) X) = 32*X+4*(5-C s) := by
    have a := d5 (16:k) (4*(5-s)) (s*(2-s))
    simp only [map_ofNat,map_mul,map_sub] at a
    rw [u5,map_sub,a]; ring
  have dv : derivative k (v5 (C s) X) = 160*X+20*(1-C s) := by
    have a := d5 (80:k) (20*(1-s)) (s*(2-s))
    simp only [map_ofNat,map_mul,map_sub,map_one] at a
    rw [v5,map_sub,a]; ring
  unfold m5
  simp only [Derivation.leibniz,derivative_pow,derivative_inv',derivative_C,du,dv,
    derivative_X,smul_eq_mul,Nat.cast_ofNat,show (2:ℕ)-1=1 from rfl,pow_one,mul_zero,add_zero,mul_one]
  rw [map_neg,map_ofNat,w5]
  convert d5alg X (u5 (C s) X) _ _ (32*X+4*(5-C s)) (160*X+20*(1-C s)) (PowerSeries.mul_inv_cancel _ h)
    using 1
  ring
end SC
end
end

section
noncomputable section
namespace SC
open PowerSeries
variable {k : Type} [Field k] {p m : ℕ}

lemma diffAlg {x b u v w y d : k⟦X⟧} (hv : v ≠ 0)
    (h : (x^2+x+b)*w^2 = 25*x^2*u^4-5*x*u^2*v^2+b*v^4)
    (e : v^2*y = -5*x*u^2) (f : v^3*d = -5*u*w) :
    RP.cubic b x*d^2 = -5*RP.cubic b y := by
  apply mul_left_cancel₀ (pow_ne_zero 6 hv)
  calc
    _ = RP.cubic b x*(v^3*d)^2 := by ring
    _ = -5*(v^2*y)*((v^2*y)^2+(v^2*y)*v^2+b*v^4) := by
      rw [e,f,RP.cubic]; linear_combination 25*x*u^2*h
    _ = _ := by unfold RP.cubic; ring

lemma inertLocal [Fact p.Prime] [CharP k p] (pm : p = 2*m+1)
    (h5 : (-5:k)^m = -1) (h2 : (2:k) ≠ 0) (h : (5:k) ≠ 0)
    (s b : k) (hs : s^2 = 5) (hb : 16*b=2-s) :
    Pilot.atX 0 (Pilot.cubicH b^m) = 0 := by
  have ns : s ≠ 0 := fun e ↦ h (by rw [← hs,e]; ring)
  have t : 2-s ≠ 0 := by
    intro e
    have : (1:k) = 0 := by linear_combination -hs-(2+s)*e
    exact one_ne_zero this
  have c : constantCoeff (v5 (C s) X) = -(s*(2-s)) := by
    simp [v5,map_ofNat]
  have a : constantCoeff (u5 (C s) X) = constantCoeff (v5 (C s) X) := by
    simp [u5,v5,map_ofNat]
  have nz : constantCoeff (v5 (C s) X) ≠ 0 := by rw [c]; exact neg_ne_zero.mpr (mul_ne_zero ns t)
  have g := d5form s nz
  apply inertDifferential pm _ (m5 s) (by simp [m5]) _ _ h5 h2
  · intro e
    have r := congrArg constantCoeff g
    simp only [w5,map_add,map_mul,map_pow,map_neg,map_ofNat,e,constantCoeff_X,zero_mul,mul_zero,
      a,add_zero] at r
    exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h) nz) (mul_ne_zero nz nz)) r.symm
  · apply diffAlg (show v5 (C s) X ≠ 0 by intro e; apply nz; rw [e,map_zero]) _ _ g
    · have q := check5 (C s) X (by simpa only [map_pow,map_ofNat] using congrArg C hs)
      have y : 16*C b = 2-C s := by simpa only [map_mul,map_ofNat,map_sub] using congrArg C hb
      have k2 : (2:k⟦X⟧) ≠ 0 := by
        intro e; exact h2 (by simpa only [map_ofNat,map_zero] using congrArg constantCoeff e)
      apply mul_left_cancel₀ (show (16:k⟦X⟧) ≠ 0 by
        rw [show (16:k⟦X⟧)=2^4 by ring]; exact pow_ne_zero _ k2)
      linear_combination q+(w5 (C s) X^2-v5 (C s) X^4)*y
    · rw [m5,map_neg,map_ofNat]
      have j := congrArg (fun x : k⟦X⟧ ↦ x^2) (PowerSeries.mul_inv_cancel _ nz)
      linear_combination -5*X*u5 (C s) X^2*j
end SC
end
end

section
noncomputable section
namespace SC
open Pilot LR LaurentPolynomial
open scoped NumberTheorySymbols
theorem neg5_pow_inert (p m : ℕ) [Fact p.Prime] (hm : 2*m+1=p)
    (h : p%20=11 ∨ p%20=13 ∨ p%20=17 ∨ p%20=19) : ((-5:ℤ):ZMod p)^m = -1 := by
  have hp : Odd p := ⟨m, by omega⟩
  have hp2 : p / 2 = m := by omega
  have key : legendreSym p (-5) = -1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym]
    have e : (-5:ℤ) = (-1)*((5:ℕ):ℤ) := by norm_num
    rw [e, jacobiSym.mul_left, jacobiSym.at_neg_one hp,
      jacobiSym.quadratic_reciprocity_one_mod_four (by norm_num) hp, jacobiSym.mod_left (p:ℤ) 5]
    rcases h with h|h|h|h
    · rw [ZMod.χ₄_nat_three_mod_four (by omega)]
      have : (p:ℤ) % ((5:ℕ):ℤ) = 1 := by omega
      rw [this]; norm_num
    · rw [ZMod.χ₄_nat_one_mod_four (by omega)]
      have : (p:ℤ) % ((5:ℕ):ℤ) = 3 := by omega
      rw [this]; norm_num
    · rw [ZMod.χ₄_nat_one_mod_four (by omega)]
      have : (p:ℤ) % ((5:ℕ):ℤ) = 2 := by omega
      rw [this]; norm_num
    · rw [ZMod.χ₄_nat_three_mod_four (by omega)]
      have : (p:ℤ) % ((5:ℕ):ℤ) = 4 := by omega
      rw [this]; norm_num
  have := legendreSym.eq_pow p (-5)
  rw [key, hp2] at this
  simpa using this.symm

variable {p m : ℕ} [hp : Fact p.Prime]
lemma gaussRed {k : Type} [Field k] [CharP k p] (pm : p = 2*m+1) (b v : k)
    (hv : 2*v=1) (h : atX 0 (cubicH b^m) = 0) : gaussJ p b v = 0 := by
  have e := topCT hp.out pm (show (p:k)^2 = 0 by rw [CharP.cast_eq_zero k p]; ring) b v hv
  have q : cubicH b^p = frozen p (b^p) := by
    have : CharP (L k) p := charLaurent
    simp only [cubicH,frozen,add_pow_char _ _ p,one_pow,mul_pow,T_pow,mul_one,mul_neg_one,map_pow]
  rw [h,pow_add,q,frozen,add_mul,add_mul,one_mul,map_add,map_add,h,shiftX,
    mul_assoc,scalarX,shiftX,outerH b _ (.inl (by omega)),outerH b _ (.inr (by omega))] at e
  apply (unit2 hv).mul_left_cancel
  linear_combination -e

lemma inertSquare (h : 17 ≤ p) (pm : p = 2*m+1) (cl : Inert p)
    (s v : Integers p) (hs : s^2 = 5) (hv : 2*v=1) : gauss p s v^2 = 0 := by
  let ρ := residue (atPrime p)
  let f := ρ.comp (q p)
  have hn : (-5:Res p)^m = -1 := by
    have t := congrArg (algebraMap (ZMod p) (Res p)) (neg5_pow_inert p m pm.symm cl)
    simpa only [map_pow,map_neg,map_one,map_ofNat,map_intCast,Int.cast_neg,Int.cast_ofNat] using t
  have n (a : ℕ) (b : 0 < a) (c : a < p) : (a:Res p) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff _ p]; exact Nat.not_dvd_of_pos_of_lt b c
  have n2 : (2:Res p) ≠ 0 := by simpa using n 2 (by decide) (by omega)
  have n5 : (5:Res p) ≠ 0 := by simpa using n 5 (by decide) (by omega)
  have t := inertLocal pm hn n2 n5 (f s) (f (param s v))
    (by simpa only [map_pow,map_ofNat] using congrArg f hs)
    (by simpa only [map_mul,map_ofNat,map_sub] using congrArg f (paramSpec (s:=s) hv))
  have z : ρ (gauss p s v) = 0 := by
    have w := gaussRed pm _ (f v) (by simpa only [map_mul,map_ofNat,map_one] using congrArg f hv) t
    simpa only [gauss,gaussJ,map_sum,map_mul,map_pow,map_natCast,f,RingHom.comp_apply] using w
  rw [sq]; exact LR.nil (atPrime p) _ _ z z

theorem big (h : 17 ≤ p) (pm : p = 2*m+1) : Goal p := by
  refine ⟨bigSplit h pm,fun cl ↦ ?_⟩
  obtain ⟨s,v,hs,hv⟩ := LR.concrete p (by omega)
  apply descend
  rw [bridge h pm s v hs hv,inertSquare h pm cl s v hs hv,mul_zero,Int.cast_zero]
end SC
end
end

section
open Polynomial Finset

namespace MO491655

variable {R : Type*} [CommRing R]

/-! ## Characteristic p -/

section CharP
variable {p : ℕ} [Fact p.Prime]

-- The next four lemmas are the public helpers of the kernel-checked reduction `mo-491655.R1_1.lean`.
theorem cast_ne {k : ℕ} (hk : k<p) (h0 : k≠0) : (k:ZMod p)≠0 := by
  rw [ne_eq,ZMod.natCast_eq_zero_iff]
  exact fun hd => (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd).not_gt hk

theorem choose_top (k : ℕ) (hk : k < p) : ((p-1).choose k : ZMod p) = (-1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : k < p := by omega
    have hz := cast_ne hk (Nat.succ_ne_zero k)
    have h := congrArg (fun t:ℕ => (t:ZMod p)) (Nat.choose_succ_right_eq (p-1) k)
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      Nat.cast_sub (show k≤p-1 by omega),Nat.cast_sub (show 1 ≤ p by omega),ZMod.natCast_self,
      zero_sub,ih h1] at h
    apply mul_right_cancel₀ hz
    simp only [Nat.cast_succ]
    calc
      _ = (-1:ZMod p)^k * (-1-(k:ZMod p)) := h
      _ = _ := by simp only [pow_succ]; ring

theorem half_mod (m : ℕ) (hm : 2*m+1=p) : 2*(m:ZMod p) = -1 := by
  have h := congrArg (fun t:ℕ => (t:ZMod p)) hm
  push_cast at h
  rw [ZMod.natCast_self] at h
  linear_combination h

theorem central_half (m : ℕ) (hm : 2*m+1=p) (k : ℕ) (hk : k ≤ m) :
    (Nat.centralBinom k : ZMod p) = (-4)^k*(m.choose k:ZMod p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hz := cast_ne (p:=p) (k:=k+1) (by omega) (by omega)
    have hc := congrArg (fun t:ℕ => (t:ZMod p)) (Nat.succ_mul_centralBinom_succ k)
    have hb := congrArg (fun t:ℕ => (t:ZMod p)) (Nat.choose_succ_right_eq m k)
    have hh := half_mod m hm
    push_cast [Nat.cast_sub (by omega : k ≤ m)] at hc hb
    rw [ih (by omega)] at hc
    apply mul_left_cancel₀ hz
    simp only [Nat.cast_succ,pow_succ]
    calc
      _ = 2*(2*(k:ZMod p)+1)*((-4)^k*(m.choose k:ZMod p)) := hc
      _ = _ := by
        linear_combination 2*((-4:ZMod p)^k)*(m.choose k:ZMod p)*hh + 4*((-4:ZMod p)^k)*hb

/-- Transport a natural-number congruence mod p into any characteristic-p ring. -/
lemma cast_of_zmod [CharP R p] {u v : ℕ} {w : ℤ} (h : (u : ZMod p) = w * (v : ZMod p)) :
    (u : R) = w * (v : R) := by
  have := congrArg (ZMod.castHom (dvd_refl p) R) h
  simpa using this

/-- **Central quadratic identity** (P02.1): `[u^(p-1)](au²+bu+c)^(p-1) = (b²-4ac)^((p-1)/2)`
in every commutative ring of characteristic `p`. -/
theorem central_quadratic [CharP R p] (m : ℕ) (hm : 2*m+1 = p) (a b c : R) :
    ((C a * X^2 + C b * X + C c)^(2*m)).coeff (2*m) = (b^2 - 4*a*c)^m := by
  rw [coeff_trinomial, show 2*m/2 = m by omega,
    show b^2 - 4*a*c = (-4*(a*c)) + b^2 by ring, add_pow]
  apply sum_congr rfl; intro j hj; simp only [mem_range] at hj
  have key : (((2*m).choose (2*j) * Nat.centralBinom j : ℕ) : ZMod p)
      = ((-4)^j : ℤ) * (m.choose j : ZMod p) := by
    push_cast
    rw [show 2*m = p-1 by omega, choose_top (2*j) (by omega), central_half m hm j (by omega)]
    simp [pow_mul]
  have := cast_of_zmod (R := R) key
  push_cast at this
  rw [this, show 2*m - 2*j = 2*(m-j) by omega, pow_mul]; ring

end CharP

/-! ## The quadratic pencil (P02.Pencil) -/

/-- `C_m(A,B) = [u^m](u²+Au+B)^m`. -/
def Cm (m : ℕ) (A B : R) : R :=
  ∑ j ∈ range (m/2+1), (m.choose (2*j) * Nat.centralBinom j : R) * A^(m-2*j) * B^j

lemma Cm_eq_coeff (m : ℕ) (A B : R) :
    Cm m A B = ((C 1 * X^2 + C A * X + C B)^m).coeff m := by
  rw [coeff_trinomial, Cm]; apply sum_congr rfl; intros; ring

lemma Cm_neg (m : ℕ) (A B : R) : Cm m (-A) B = (-1)^m * Cm m A B := by
  rw [Cm, Cm, mul_sum]; apply sum_congr rfl; intro j hj; simp only [mem_range] at hj
  rw [neg_pow A, show (-1:R)^m = (-1)^(m-2*j) * ((-1)^2)^j by
    rw [← pow_mul, ← pow_add, show m - 2*j + 2*j = m by omega]]
  simp; ring

open Polynomial.Bivariate in
lemma coeff_swap (P : R[X][Y]) (i j : ℕ) :
    ((Bivariate.swap P).coeff i).coeff j = (P.coeff j).coeff i := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp [hP, hQ]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add f g hf hg => simp only [(monomial n).map_add, map_add, coeff_add, hf, hg]
    | monomial k r =>
      rw [Bivariate.swap_monomial_monomial]; simp only [coeff_monomial]
      by_cases h1 : k = i <;> by_cases h2 : n = j <;> simp [h1, h2, coeff_monomial]

open Polynomial.Bivariate in
/-- **Pencil lemma** (P02.Pencil). For quadratics f, g over a ring of characteristic p = 2m+1,
`[u^(p-1)](fg)^m = C_m(4L, Δf·Δg)` with `4L = 4ah+4cd-2be`. No splitting or GL₂ covariance. -/
theorem pencil {p : ℕ} [Fact p.Prime] [CharP R p] (m : ℕ) (hm : 2*m+1 = p) (a b c d e h : R) :
    (((C a * X^2 + C b * X + C c) * (C d * X^2 + C e * X + C h))^m).coeff (2*m)
      = Cm m (4*a*h + 4*c*d - 2*b*e) ((b^2-4*a*c)*(e^2-4*d*h)) := by
  set f : R[X] := C a * X^2 + C b * X + C c with hf
  set g : R[X] := C d * X^2 + C e * X + C h with hg
  set F : R[X][Y] := C (C a + X * C d) * Y^2 + C (C b + X * C e) * Y + C (C c + X * C h) with hF
  -- inner extraction: F is the quadratic f + T g in Y over R[T]
  have hA := central_quadratic (R := R[X]) m hm (C a + X * C d) (C b + X * C e) (C c + X * C h)
  have hD : (C b + X * C e)^2 - 4*(C a + X * C d)*(C c + X * C h)
      = C (e^2-4*d*h) * X^2 + C (-(4*a*h + 4*c*d - 2*b*e)) * X + C (b^2-4*a*c) := by
    simp only [map_sub, map_mul, map_pow, map_neg, map_add, map_ofNat]; ring
  rw [hD] at hA
  -- outer extraction after swapping the two variables
  have hS : Bivariate.swap F = Y * C g + C f := by
    simp only [hF, map_add, map_mul, map_pow, Bivariate.swap_C_C, Bivariate.swap_X,
      Bivariate.swap_Y]
    rw [hf, hg]; simp only [map_add, map_mul, map_pow]; ring_nf
  have hT : ((Bivariate.swap F)^(2*m)).coeff m = ((2*m).choose m : R[X]) * (f*g)^m := by
    rw [hS, add_pow, finsetSum_coeff]
    have : ∀ k ∈ range (2*m+1), ((Y * C g)^k * (C f)^(2*m-k) * ((2*m).choose k : R[X][Y])).coeff m
        = if m = k then ((2*m).choose k : R[X]) * g^k * f^(2*m-k) else 0 := by
      intro k _
      rw [show (Y * C g)^k * (C f)^(2*m-k) * ((2*m).choose k : R[X][Y])
          = C (((2*m).choose k : R[X]) * g^k * f^(2*m-k)) * Y^k by
            simp only [map_mul, map_pow, map_natCast]; ring, coeff_C_mul_X_pow]
    rw [sum_congr rfl this, sum_ite_eq, if_pos (by simp; omega), show 2*m-m = m by omega]; ring_nf
  have hE := coeff_swap (F^(2*m)) m (2*m)
  rw [map_pow, hT, hA] at hE
  rw [show ((2*m).choose m : R[X]) = C ((2*m).choose m : R) by simp, coeff_C_mul] at hE
  have hc : (((2*m).choose m : ℕ) : R) = ((-1)^m : ℤ) * ((1:ℕ) : R) :=
    cast_of_zmod (p := p) (by rw [show 2*m = p-1 by omega, choose_top m (by omega)]; simp)
  push_cast at hc
  rw [hc, coeff_trinomial] at hE
  have hN : Cm m (-(4*a*h + 4*c*d - 2*b*e)) ((b^2-4*a*c)*(e^2-4*d*h))
      = ∑ j ∈ range (m/2+1), (m.choose (2*j) * Nat.centralBinom j : R) *
          ((e^2-4*d*h)*(b^2-4*a*c))^j * (-(4*a*h + 4*c*d - 2*b*e))^(m-2*j) := by
    rw [Cm]; apply sum_congr rfl; intros; ring
  rw [← hN, Cm_neg] at hE
  have h1 : ((-1:R)^m)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  linear_combination (-1:R)^m * hE - (((f*g)^m).coeff (2*m) - Cm m (4*a*h + 4*c*d - 2*b*e)
    ((b^2-4*a*c)*(e^2-4*d*h))) * h1

/-- Weighted homogeneity `C_m(λA, λ²B) = λ^m C_m(A,B)` (used for the 16- and -16c-rescalings). -/
lemma Cm_smul (m : ℕ) (l A B : R) : Cm m (l*A) (l^2*B) = l^m * Cm m A B := by
  rw [Cm, Cm, mul_sum]; apply sum_congr rfl; intro j hj; simp only [mem_range] at hj
  rw [show l^m = l^(m-2*j) * (l^2)^j by rw [← pow_mul, ← pow_add]; congr 1; omega]; ring

end MO491655

end

section
open Polynomial Finset

namespace MO491655

variable {S : Type*} [CommRing S]

lemma coeff_pow_add_CX (P : S[X]) (e : S) (n : ℕ) :
    ((P + C e * X)^n).coeff n = ∑ k ∈ range (n+1), (n.choose k : S) * e^(n-k) * (P^k).coeff k := by
  rw [add_pow, finsetSum_coeff]; apply sum_congr rfl; intro k hk; simp only [mem_range] at hk
  rw [show P^k * (C e * X)^(n-k) * (n.choose k : S[X]) = C ((n.choose k : S) * e^(n-k)) * P^k * X^(n-k) by
    simp only [map_mul, map_pow, map_natCast]; ring, coeff_mul_X_pow', if_pos (by omega), coeff_C_mul,
    show n - (n-k) = k by omega]

end MO491655

end
section
open Polynomial Finset

namespace MO491655

variable {F : Type*} [CommRing F]

noncomputable def α0 : F[X] := (1+X)*(X+2)
noncomputable def β0 : F[X] := 2*(1+X)

/-- The diagonal numbers `N_k` (these are `a_k(2)` in another form). -/
noncomputable def Nk (F : Type*) [CommRing F] (k : ℕ) : F :=
  ∑ j ∈ range (k+1), ((k.choose j)^2 : F) * (((α0 : F[X])^(k-j) * β0^j).coeff k)^2

end MO491655

end

-- Pairing
section

/-!
# Pairing: the diagonal numbers through the pencil

`Σ_k (τz)^{2m-k} A_k(z) B_k(z) = [u^{2m}](f g)^m = C_m(4L, δ)` over `F[τ][z]`, where
`A_k = [x^k](x²+(3+2z)x+2+2z)^k`, `B_k = [y^k](zy²+(3z+2)y+2+2z)^k`, and `[z^k](A_k B_k) = N_k`.
-/

open Polynomial Finset

namespace MO491655

variable {B : Type*} [CommRing B]

lemma coeff_sum_monomials (a : ℕ → B) (n j : ℕ) :
    (∑ i ∈ range (n+1), C (a i) * X^i).coeff j = if j < n+1 then a j else 0 := by
  rw [finsetSum_coeff]; simp only [coeff_C_mul_X_pow]
  rw [sum_ite_eq]; simp [mem_range]

lemma coeff_mul_sums (a b : ℕ → B) (k : ℕ) :
    ((∑ i ∈ range (k+1), C (a i) * X^i) * (∑ l ∈ range (k+1), C (b l) * X^l)).coeff k
      = ∑ i ∈ range (k+1), a i * b (k-i) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
  rw [coeff_sum_monomials, coeff_sum_monomials, if_pos hi, if_pos (by omega)]

lemma coeff_mul_sums_rev (a b : ℕ → B) (n : ℕ) :
    ((∑ k ∈ range (n+1), C (a k) * X^(n-k)) * (∑ l ∈ range (n+1), C (b l) * X^l)).coeff n
      = ∑ k ∈ range (n+1), a k * b k := by
  have e : ∑ k ∈ range (n+1), C (a k) * X^(n-k) = ∑ i ∈ range (n+1), C (a (n-i)) * X^i := by
    rw [← sum_range_reflect]; apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
    rw [show n + 1 - 1 - i = n - i by omega, show n - (n - i) = i by omega]
  rw [e, coeff_mul_sums, ← sum_range_reflect]
  apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
  rw [show n + 1 - 1 - i = n - i by omega, show n - (n - i) = i by omega]

lemma coeff_add_smul_pow (P Q : B[X]) (t : B) (k n : ℕ) :
    ((P + C t * Q)^k).coeff n = ∑ i ∈ range (k+1), (k.choose i : B) * t^i * (P^(k-i) * Q^i).coeff n := by
  rw [add_comm, add_pow, finsetSum_coeff]; apply sum_congr rfl; intro i _
  rw [show (C t * Q)^i * P^(k-i) * (k.choose i : B[X]) = C ((k.choose i : B) * t^i) * (P^(k-i) * Q^i) by
    simp only [map_mul, map_pow, map_natCast]; ring, coeff_C_mul]

variable {p : ℕ} [Fact p.Prime] [CharP B p]

lemma quad_expand (m : ℕ) (hm : 2*m+1 = p) (r s u : B) :
    ((r - u)^2 - 4*s)^m = ∑ k ∈ range (2*m+1),
      ((2*m).choose k : B) * (-u)^(2*m-k) * ((X^2 + C r * X + C s)^k).coeff k := by
  have h := central_quadratic (R := B) m hm 1 (r - u) s
  rw [show C 1 * X^2 + C (r - u) * X + C s = (X^2 + C r * X + C s) + C (-u) * X by
    simp only [map_one, map_sub, map_neg]; ring, coeff_pow_add_CX, mul_one] at h
  exact h.symm

lemma quad_expand2 (m : ℕ) (hm : 2*m+1 = p) (q r s u c : B) :
    ((u*r - c)^2 - 4*(u*q)*(u*s))^m = ∑ k ∈ range (2*m+1),
      ((2*m).choose k : B) * (-c)^(2*m-k) * u^k * ((C q * X^2 + C r * X + C s)^k).coeff k := by
  have h := central_quadratic (R := B) m hm (u*q) (u*r - c) (u*s)
  rw [show C (u*q) * X^2 + C (u*r - c) * X + C (u*s) = C u * (C q * X^2 + C r * X + C s) + C (-c) * X by
    simp only [map_mul, map_sub, map_neg]; ring, coeff_pow_add_CX] at h
  rw [← h]; apply sum_congr rfl; intro k _
  rw [mul_pow, ← C_pow, coeff_C_mul]; ring

section Concrete
variable {F : Type*} [CommRing F]

/-- Coordinates on `E₁ = F[τ][z]`: `z = X`, `τ = C X`. -/
noncomputable abbrev zz : F[X][X] := X
noncomputable abbrev tt : F[X][X] := C X

noncomputable def Axk (F : Type*) [CommRing F] (k : ℕ) : F[X][X] :=
  ((X^2 + C (3 + 2*zz) * X + C (2 + 2*zz) : (F[X][X])[X])^k).coeff k
noncomputable def Ayk (F : Type*) [CommRing F] (k : ℕ) : F[X][X] :=
  ((C zz * X^2 + C (3*zz + 2) * X + C (2 + 2*zz) : (F[X][X])[X])^k).coeff k

lemma coeff_map_C_pow (P : B[X]) (k : ℕ) : ((P.map (C : B →+* B[X]))^k).coeff k = C ((P^k).coeff k) := by
  rw [← Polynomial.map_pow, coeff_map]

omit [Fact p.Prime] in
lemma nf_f (r s : F[X][X]) :
    (C 1 * X^2 + C (-2*r) * X + C (r^2-4*s) : (F[X][X])[X]) = (C r - X)^2 - 4 * C s := by
  simp only [map_mul, map_sub, map_neg, map_pow, map_one, map_ofNat]; ring

omit [Fact p.Prime] in
lemma nf_g (s r' c q : F[X][X]) :
    (C (r'^2-4*q*s) * X^2 + C (-2*r'*c) * X + C (c^2) : (F[X][X])[X])
      = (X * C r' - C c)^2 - 4*(X * C q)*(X * C s) := by
  simp only [map_mul, map_sub, map_neg, map_pow, map_ofNat]; ring

variable [CharP F p]

/-- **Pairing identity**: `Σ_k (τz)^{2m-k} A_k B_k = C_m(4L, δ)` (pencil applied to the two
central-quadratic generating functions). -/
theorem pairing (m : ℕ) (hm : 2*m+1 = p) :
    let r : F[X][X] := 3 + 2*zz
    let s : F[X][X] := 2 + 2*zz
    let r' : F[X][X] := 3*zz + 2
    let c : F[X][X] := tt * zz
    ∑ k ∈ range (2*m+1), c^(2*m-k) * Axk F k * Ayk F k
      = Cm m (4*1*c^2 + 4*(r^2-4*s)*(r'^2-4*zz*s) - 2*(-2*r)*(-2*r'*c))
          (((-2*r)^2 - 4*1*(r^2-4*s)) * ((-2*r'*c)^2 - 4*(r'^2-4*zz*s)*c^2)) := by
  intro r s r' c
  have hP := pencil (R := F[X][X]) (p := p) m hm 1 (-2*r) (r^2-4*s) (r'^2-4*zz*s) (-2*r'*c) (c^2)
  rw [← hP]
  have hf := quad_expand (B := (F[X][X])[X]) m hm (C r) (C s) X
  have hg := quad_expand2 (B := (F[X][X])[X]) m hm (C zz) (C r') (C s) X (C c)
  rw [show ((C 1 * X^2 + C (-2*r) * X + C (r^2-4*s)) * (C (r'^2-4*zz*s) * X^2 + C (-2*r'*c) * X + C (c^2)))^m
      = ((C r - X)^2 - 4 * C s)^m * ((X * C r' - C c)^2 - 4*(X * C zz)*(X * C s))^m by
        rw [nf_f, nf_g]; exact mul_pow (M := (F[X][X])[X]) _ _ _,
    hf, hg]
  have e1 : ∀ k, ((X^2 + C (C r) * X + C (C s) : ((F[X][X])[X])[X])^k).coeff k = C (Axk F k) := by
    intro k
    rw [show (X^2 + C (C r) * X + C (C s) : ((F[X][X])[X])[X])
        = (X^2 + C r * X + C s : (F[X][X])[X]).map C by simp, coeff_map_C_pow]; rfl
  have e2 : ∀ k, ((C (C zz) * X^2 + C (C r') * X + C (C s) : ((F[X][X])[X])[X])^k).coeff k = C (Ayk F k) := by
    intro k
    rw [show (C (C zz) * X^2 + C (C r') * X + C (C s) : ((F[X][X])[X])[X])
        = (C zz * X^2 + C r' * X + C s : (F[X][X])[X]).map C by simp, coeff_map_C_pow]; rfl
  simp only [e1, e2]
  rw [show ∑ k ∈ range (2*m+1), ((2*m).choose k : (F[X][X])[X]) * (-X)^(2*m-k) * C (Axk F k)
      = ∑ k ∈ range (2*m+1), C (((2*m).choose k : F[X][X]) * (-1)^(2*m-k) * Axk F k) * X^(2*m-k) by
        apply sum_congr rfl; intros; simp only [map_mul, map_pow, map_neg, map_one,
          map_natCast]; ring,
    show ∑ k ∈ range (2*m+1), ((2*m).choose k : (F[X][X])[X]) * (-C c)^(2*m-k) * X^k * C (Ayk F k)
      = ∑ k ∈ range (2*m+1), C (((2*m).choose k : F[X][X]) * (-c)^(2*m-k) * Ayk F k) * X^k by
        apply sum_congr rfl; intros; simp only [map_mul, map_pow, map_neg, map_natCast]; ring,
    coeff_mul_sums_rev]
  apply sum_congr rfl; intro k hk; simp only [mem_range] at hk
  have hb : ((2*m).choose k : F[X][X]) = (-1)^k := by
    have := cast_of_zmod (R := F[X][X]) (p := p) (u := (2*m).choose k) (v := 1) (w := (-1)^k)
      (by rw [show 2*m = p-1 by omega, choose_top k (by omega)]; simp)
    simpa using this
  rw [hb, neg_pow c]
  have sq1 : ∀ j : ℕ, ((-1 : F[X][X])^j)^2 = 1 := fun j => by
    rw [← pow_mul]; exact Even.neg_one_pow (α := F[X][X]) (n := j*2) ⟨j, by ring⟩
  have : ((-1 : F[X][X])^k)^2 * ((-1)^(2*m-k))^2 = 1 := by rw [sq1, sq1, one_mul]
  linear_combination (-(c^(2*m-k) * Axk F k * Ayk F k)) * this

end Concrete

end MO491655

end

-- Diagonal
section

/-! # `[z^k](A_k B_k) = N_k` and the threshold polynomial `G(τ) = [z^{2m}] C_m(4L, δ)` -/

open Polynomial Finset

namespace MO491655

variable {F : Type*} [CommRing F]

noncomputable abbrev ρ : F →+* F[X][X] := (C : F[X] →+* F[X][X]).comp (C : F →+* F[X])

noncomputable def Xki (F : Type*) [CommRing F] (k i : ℕ) : F := (((α0 : F[X])^(k-i) * β0^i)).coeff k

lemma Axk_eq (k : ℕ) : Axk F k = ∑ i ∈ range (k+1), C (C ((k.choose i : F) * Xki F k i)) * X^i := by
  rw [Axk, show (X^2 + C (3 + 2*zz) * X + C (2 + 2*zz) : (F[X][X])[X])
      = (α0 : F[X]).map ρ + C zz * (β0 : F[X]).map ρ by
        simp [α0, β0, map_ofNat]; ring, coeff_add_smul_pow]
  apply sum_congr rfl; intro i _
  rw [← Polynomial.map_pow, ← Polynomial.map_pow, ← Polynomial.map_mul, coeff_map, Xki]
  simp only [ρ, RingHom.coe_comp, Function.comp_apply, map_mul, map_natCast]; ring

lemma Ayk_eq (k : ℕ) : Ayk F k = ∑ l ∈ range (k+1), C (C ((k.choose l : F) * Xki F k (k-l))) * X^l := by
  rw [Ayk, show (C zz * X^2 + C (3*zz + 2) * X + C (2 + 2*zz) : (F[X][X])[X])
      = (β0 : F[X]).map ρ + C zz * (α0 : F[X]).map ρ by
        simp [α0, β0, map_ofNat]; ring, coeff_add_smul_pow]
  apply sum_congr rfl; intro l hl; simp only [mem_range] at hl
  rw [← Polynomial.map_pow, ← Polynomial.map_pow, ← Polynomial.map_mul, coeff_map, Xki,
    show k - (k - l) = l by omega, mul_comm ((β0 : F[X])^(k-l))]
  simp only [ρ, RingHom.coe_comp, Function.comp_apply, map_mul, map_natCast]; ring

lemma diag_AB (k : ℕ) : (Axk F k * Ayk F k).coeff k = C (Nk F k) := by
  rw [Axk_eq, Ayk_eq, coeff_mul_sums, Nk, map_sum]
  apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
  rw [show k - (k - i) = i by omega, Nat.choose_symm (by omega : i ≤ k)]
  simp only [Xki, map_mul, map_pow, map_natCast]; ring

/-- The threshold polynomial `G(τ) = Σ_{k≤2m} N_k τ^{2m-k}`. -/
noncomputable def Gt (F : Type*) [CommRing F] (m : ℕ) : F[X] :=
  ∑ k ∈ range (2*m+1), C (Nk F k) * X^(2*m-k)

variable {p : ℕ} [Fact p.Prime] [CharP F p]

theorem Gt_eq_pencil (m : ℕ) (hm : 2*m+1 = p) :
    let r : F[X][X] := 3 + 2*zz
    let s : F[X][X] := 2 + 2*zz
    let r' : F[X][X] := 3*zz + 2
    let c : F[X][X] := tt * zz
    Gt F m = (Cm m (4*1*c^2 + 4*(r^2-4*s)*(r'^2-4*zz*s) - 2*(-2*r)*(-2*r'*c))
          (((-2*r)^2 - 4*1*(r^2-4*s)) * ((-2*r'*c)^2 - 4*(r'^2-4*zz*s)*c^2))).coeff (2*m) := by
  intro r s r' c
  rw [← pairing (F := F) m hm, finsetSum_coeff, Gt]
  apply sum_congr rfl; intro k hk; simp only [mem_range] at hk
  rw [show c^(2*m-k) * Axk F k * Ayk F k = C (X^(2*m-k)) * (Axk F k * Ayk F k * X^(2*m-k)) by
      simp only [c, tt, zz, map_pow]; ring,
    coeff_C_mul, coeff_mul_X_pow', if_pos (by omega), show 2*m - (2*m-k) = k by omega, diag_AB]
  ring

end MO491655

end

-- WExtract
section

/-!
# Outer extraction: `[z^{2m}] C_m(4L, δ) = [w^m] (w-4)^m K(w)`

With `w = z + 2 + z⁻¹`: `4L = z²·4L̃(w)`, `δ = z⁴·δ̃(w)`, so by homogeneity
`C_m(4L,δ) = z^{2m} K(w)`, `K = C_m(4L̃, δ̃)`; then `CT_z w^k = C(2k,k) = [w^m](w-4)^m w^k` for `k ≤ 2m`.
-/

open Polynomial Finset

namespace MO491655

variable {R : Type*} [CommRing R]

lemma Cm_map {S : Type*} [CommRing S] (f : R →+* S) (m : ℕ) (A B : R) :
    f (Cm m A B) = Cm m (f A) (f B) := by
  simp [Cm, map_sum, map_mul, map_pow, map_natCast]

lemma Cm_natDegree_le (m : ℕ) (A B : R[X]) (hA : A.natDegree ≤ 2) (hB : B.natDegree ≤ 1) :
    (Cm m A B).natDegree ≤ 2*m := by
  apply natDegree_sum_le_of_forall_le; intro j hj; simp only [mem_range] at hj
  have h1 : ((m.choose (2*j) * Nat.centralBinom j : ℕ) : R[X]).natDegree ≤ 0 := by
    rw [natDegree_natCast]
  have := natDegree_mul_le_of_le (natDegree_mul_le_of_le h1 (natDegree_pow_le_of_le (m-2*j) hA))
    (natDegree_pow_le_of_le j hB)
  push_cast at this
  calc _ ≤ 0 + 2*(m-2*j) + 1*j := by simpa [mul_comm] using this
    _ ≤ 2*m := by omega

/-- `w = z + 2 + z⁻¹` in Laurent polynomials. -/
noncomputable abbrev wL : LaurentPolynomial R := LaurentPolynomial.T 1 + 2 + LaurentPolynomial.T (-1)

lemma wL_pow (k : ℕ) : (wL : LaurentPolynomial R)^k
    = LaurentPolynomial.T (-(k:ℤ)) * toLaurent ((1 + X : R[X])^(2*k)) := by
  have hw : (wL : LaurentPolynomial R) = LaurentPolynomial.T (-1) * toLaurent ((1 + X : R[X])^2) := by
    have hu : (LaurentPolynomial.T 1 : LaurentPolynomial R) * LaurentPolynomial.T (-1) = 1 := by
      rw [← LaurentPolynomial.T_add]; norm_num
    simp only [map_pow, map_add, map_one, Polynomial.toLaurent_X]
    linear_combination (-(LaurentPolynomial.T 1 : LaurentPolynomial R) - 2) * hu
  rw [hw, mul_pow, LaurentPolynomial.T_pow, ← map_pow, ← pow_mul, mul_comm 2 k]; congr 2; ring

lemma ct_wL_pow (k : ℕ) : ((wL : LaurentPolynomial R)^k).coeff 0 = (Nat.centralBinom k : R) := by
  rw [wL_pow, coeff_T_mul, zero_sub, neg_neg, toLaurent_coeff_nat, coeff_one_add_X_pow,
    Nat.centralBinom_eq_two_mul_choose]

variable {p : ℕ} [Fact p.Prime] [CharP R p]

lemma centralBinom_vanish (m : ℕ) (hm : 2*m+1 = p) (k : ℕ) (hk1 : m < k) (hk2 : k < p) :
    (Nat.centralBinom k : ZMod p) = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hc := congrArg (fun t:ℕ => (t:ZMod p)) (Nat.succ_mul_centralBinom_succ k)
    have hz := cast_ne (p:=p) (k:=k+1) hk2 (by omega)
    push_cast at hc
    apply (mul_eq_zero.mp _).resolve_left hz
    push_cast; rw [hc]
    rcases Nat.lt_or_ge m k with h | h
    · rw [ih h (by omega)]; ring
    · have : k = m := by omega
      subst this
      have : (2*(k:ZMod p)+1) = 0 := by
        have := congrArg (fun t:ℕ => (t:ZMod p)) hm; push_cast at this; rw [this]; exact ZMod.natCast_self p
      rw [this]; ring

/-- `CT_z K(w) = [w^m](w-4)^m K(w)` for `deg K ≤ 2m`. -/
theorem ct_w (m : ℕ) (hm : 2*m+1 = p) (K : R[X]) (hK : K.natDegree ≤ 2*m) :
    (Polynomial.eval₂ LaurentPolynomial.C wL K).coeff 0 = ((X - C 4)^m * K).coeff m := by
  rw [eval₂_eq_sum_range' _ (show K.natDegree < 2*m+1 by omega)]
  rw [AddMonoidAlgebra.coeff_sum]
  simp only [Finsupp.finsetSum_apply]
  simp only [coeff_C_mul', ct_wL_pow]
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [show 2*m+1 = (m+1) + m by omega, sum_range_add]
  rw [show ∑ x ∈ range m, K.coeff (m+1+x) * (Nat.centralBinom (m+1+x) : R) = 0 by
    apply sum_eq_zero; intro x hx; simp only [mem_range] at hx
    have := cast_of_zmod (R := R) (p := p) (u := Nat.centralBinom (m+1+x)) (v := 0) (w := 0)
      (by rw [centralBinom_vanish m hm _ (by omega) (by omega)]; simp)
    simp at this; rw [this, mul_zero], add_zero]
  rw [← sum_range_reflect]
  apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
  simp only [Nat.succ_eq_add_one]
  rw [show m + 1 - 1 - i = m - i by omega, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  have := cast_of_zmod (R := R) (p := p) (u := Nat.centralBinom (m-i)) (v := m.choose (m-i))
    (w := (-4)^(m-i)) (by rw [central_half m hm _ (by omega)]; push_cast; ring)
  rw [this, Nat.choose_symm (by omega)]; push_cast; ring

section Compose
variable {F : Type*} [CommRing F] [CharP F p]

/-- `K_τ(w) = C_m(4(4w²+4(1-3τ)w+(τ-1)²), 1024τ²w)` over `F[τ]`. -/
noncomputable def Kt (F : Type*) [CommRing F] (m : ℕ) : (F[X])[X] :=
  Cm m (4*(4*X^2 + 4*(1 - 3*C X)*X + (C X - 1)^2)) (1024*(C X)^2*X)

theorem Gt_eq_K (m : ℕ) (hm : 2*m+1 = p) : Gt F m = ((X - C 4)^m * Kt F m).coeff m := by
  rw [Gt_eq_pencil (F := F) m hm]
  set ψ : (F[X])[X] →+* LaurentPolynomial F[X] := eval₂RingHom LaurentPolynomial.C wL
  set Z : LaurentPolynomial F[X] := LaurentPolynomial.T 1
  have hu : Z * LaurentPolynomial.T (-1) = 1 := by simp only [Z, ← LaurentPolynomial.T_add]; norm_num
  have hw : Z * wL = (1 + Z)^2 := by simp only [wL]; linear_combination hu
  have hψX : ψ X = wL := by simp [ψ]
  have hψC : ∀ a, ψ (C a) = LaurentPolynomial.C a := fun a => by simp [ψ]
  have hz : toLaurent (zz : F[X][X]) = Z := Polynomial.toLaurent_X
  have ht : toLaurent (tt : F[X][X]) = LaurentPolynomial.C X := Polynomial.toLaurent_C _
  set τ : LaurentPolynomial F[X] := LaurentPolynomial.C X
  have hA : toLaurent ((4*1*(tt*zz)^2 + 4*((3+2*zz)^2-4*(2+2*zz))*((3*zz+2)^2-4*zz*(2+2*zz))
      - 2*(-2*(3+2*zz))*(-2*(3*zz+2)*(tt*zz))) : F[X][X])
      = Z^2 * ψ (4*(4*X^2 + 4*(1 - 3*C X)*X + (C X - 1)^2)) := by
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg, hz, ht, hψX, hψC]
    linear_combination (-(16*(Z*wL + (1+Z)^2) + 16*(1 - 3*τ)*Z)) * hw
  have hδ : toLaurent ((((-2*(3+2*zz))^2 - 4*1*((3+2*zz)^2-4*(2+2*zz)))
      * ((-2*(3*zz+2)*(tt*zz))^2 - 4*((3*zz+2)^2-4*zz*(2+2*zz))*(tt*zz)^2)) : F[X][X])
      = (Z^2)^2 * ψ (1024*(C X)^2*X) := by
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg, hz, ht, hψX, hψC]
    linear_combination (-1024*τ^2*Z^3) * hw
  rw [← toLaurent_coeff_nat, Cm_map, hA, hδ, Cm_smul, ← Cm_map, ← pow_mul, LaurentPolynomial.T_pow,
    coeff_T_mul]
  rw [show ((2*m : ℕ) : ℤ) - ((2*m : ℕ) : ℤ) * 1 = 0 by ring]
  exact ct_w m hm (Kt F m) (Cm_natDegree_le m _ _ (by compute_degree!) (by compute_degree!))

end Compose

end MO491655

end

-- Directions
section

/-!
# Directional reduction of the H2 core (dual numbers instead of multivariable calculus)

`R(a,b,c) = [w^m](w-4)^m C_m(w²+aw+c, bw)` is natural in the coefficient ring. Evaluating it over
square-zero extensions with one or two infinitesimals gives, with `H = R(-2,4,0)`,
`D_S = ∂ along (a,a²)`, `D_F = ∂ along (h-4,h²)` at the base point:
`Σ_{k<p} (8k+5) N_k = -(3H - 20 D_S - 4 D_F)`.
-/

open Polynomial Finset TrivSqZeroExt

namespace MO491655

noncomputable def Rf {A : Type*} [CommRing A] (m : ℕ) (a b c : A) : A :=
  ((X - C 4)^m * Cm m (X^2 + C a * X + C c) (C b * X)).coeff m

lemma Rf_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (m : ℕ) (a b c : A) :
    f (Rf m a b c) = Rf m (f a) (f b) (f c) := by
  have h4 : f 4 = 4 := map_ofNat f 4
  rw [Rf, Rf, ← coeff_map, Polynomial.map_mul, ← coe_mapRingHom, Cm_map]
  simp [h4]

section Dual
variable {F : Type*} [Field F]

abbrev D1 (F : Type*) [Field F] := TrivSqZeroExt F F
abbrev D2 (F : Type*) [Field F] := TrivSqZeroExt F (F × F)

/-- Base value and the two directional derivatives. -/
noncomputable def Hv (F : Type*) [Field F] (m : ℕ) : F := Rf m (-2) 4 0
noncomputable def DS (F : Type*) [Field F] (m : ℕ) : F :=
  (Rf (A := D1 F) m (inl (-2) + inr 1) (inl 4 + inr (-4)) 0).snd
noncomputable def DF (F : Type*) [Field F] (m : ℕ) : F :=
  (Rf (A := D1 F) m (inl (-2) + inr 1) (inl 4 + inr 4) 0).snd

lemma threshold_dir (m : ℕ) (h2 : (2:F) ≠ 0) :
    (Rf (A := D1 F) m (inl (-2) + inr (-3)) (inl 4 + inr 8) 0).snd = -(5/2) * DS F m - (1/2) * DF F m := by
  let L : (F × F) →ₗ[F] F := -(5/2 : F) • LinearMap.fst F F F - (1/2 : F) • LinearMap.snd F F F
  let σ := (TrivSqZeroExt.map L).toRingHom
  let π1 := (TrivSqZeroExt.map (LinearMap.fst F F F)).toRingHom
  let π2 := (TrivSqZeroExt.map (LinearMap.snd F F F)).toRingHom
  set y := Rf (A := D2 F) m (inl (-2) + inr (1,1)) (inl 4 + inr (-4,4)) 0
  have hσ : σ y = Rf (A := D1 F) m (inl (-2) + inr (-3)) (inl 4 + inr 8) 0 := by
    have hh : (2:F) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
    rw [Rf_map]; congr 1
    · ext
      · simp [σ]
      · simp [σ, L, div_eq_mul_inv]; linear_combination (-3:F) * hh
    · ext
      · simp [σ]
      · simp [σ, L, div_eq_mul_inv]; linear_combination (8:F) * hh
    · simp
  have h1 : π1 y = Rf (A := D1 F) m (inl (-2) + inr 1) (inl 4 + inr (-4)) 0 := by
    rw [Rf_map]; simp [π1]
  have h2' : π2 y = Rf (A := D1 F) m (inl (-2) + inr 1) (inl 4 + inr 4) 0 := by
    rw [Rf_map]; simp [π2]
  rw [← hσ, DS, DF, ← h1, ← h2']
  simp [σ, π1, π2, L]

end Dual

section Taylor
variable {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]

omit [Fact p.Prime] [CharP F p] in
@[simp] lemma fst_ofNat' (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : TrivSqZeroExt F F).fst = OfNat.ofNat n := rfl
omit [Fact p.Prime] [CharP F p] in
@[simp] lemma snd_ofNat' (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : TrivSqZeroExt F F).snd = 0 := rfl

omit [Fact p.Prime] [CharP F p] in
lemma eps_pow (n : ℕ) : (inl 1 + inr 1 : D1 F)^n = inl 1 + inr (n:F) := by
  induction n with
  | zero => ext <;> simp
  | succ n ih => rw [pow_succ, ih]; ext <;> simp; ring

/-- `G(τ) = 16^m R(1-3τ, 4τ², (τ-1)²/4)`. -/
lemma Gt_eq_Rf (m : ℕ) (hm : 2*m+1 = p) (h4 : (4:F) ≠ 0) :
    Gt F m = C ((16:F)^m) * Rf m (1 - 3*X) (4*X^2) (C 4⁻¹ * (X-1)^2) := by
  have hi : (4:F) * 4⁻¹ = 1 := mul_inv_cancel₀ h4
  rw [Gt_eq_K (F := F) m hm, Kt, Rf, ← coeff_C_mul]
  have hA : (4*(4*X^2 + 4*(1 - 3*C X)*X + (C X - 1)^2) : F[X][X])
      = 16 * (X^2 + C (1 - 3*X) * X + C (C 4⁻¹ * (X-1)^2)) := by
    have : (C (C (4:F)⁻¹) : F[X][X]) * 4 = 1 := by
      rw [show (4 : F[X][X]) = C (C 4) by rw [map_ofNat C, map_ofNat C], ← C_mul, ← C_mul, mul_comm, hi]; simp
    simp only [map_mul, map_sub, map_one, map_pow, map_ofNat]
    linear_combination (-4 * (C X - 1)^2) * this
  have hB : (1024*(C X)^2*X : F[X][X]) = 16^2 * (C (4*X^2) * X) := by
    simp only [map_mul, map_pow, map_ofNat]; ring
  have hC : (C (C ((16:F)^m)) : F[X][X]) = 16^m := by
    rw [map_pow, map_pow, map_ofNat C, map_ofNat C]
  rw [hA, hB, Cm_smul, hC, ← mul_assoc, mul_comm _ ((16:F[X][X])^m), mul_assoc]

/-- Core reduction: the two directional identities imply the H2 core. -/
theorem core_of_dirs (m : ℕ) (hm : 2*m+1 = p) (h2 : (2:F) ≠ 0) (h5 : (5:F) ≠ 0)
    (hF : 5 * DF F m = - Hv F m) (hS : 100 * DS F m = 19 * Hv F m) :
    ∑ k ∈ range (2*m+1), (8*(k:F)+5) * Nk F k = 0 := by
  have h4 : (4:F) ≠ 0 := by
    have : (4:F) = 2*2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  let φ : F[X] →+* D1 F := eval₂RingHom (inlHom F F) (inl 1 + inr 1)
  have hG := congrArg φ (Gt_eq_Rf (F := F) m hm h4)
  rw [map_mul, Rf_map] at hG
  have ha : φ (1 - 3*X) = inl (-2) + inr (-3) := by ext <;> simp [φ] <;> norm_num
  have hb : φ (4*X^2) = inl 4 + inr 8 := by
    simp only [φ, map_mul, map_pow, coe_eval₂RingHom, eval₂_X, eval₂_ofNat]
    ext <;> simp <;> norm_num
  have hX1 : φ (X - 1) = inr 1 := by ext <;> simp [φ]
  have hc : φ (C 4⁻¹ * (X-1)^2) = 0 := by
    rw [map_mul, map_pow, hX1, pow_two, inr_mul_inr]; simp
  rw [ha, hb, hc] at hG
  set y := Rf (A := D1 F) m (inl (-2) + inr (-3)) (inl 4 + inr 8) 0 with hy
  have hy1 : y.fst = Hv F m := by
    have := Rf_map (A := D1 F) (fstHom F F F).toRingHom m (inl (-2) + inr (-3)) (inl 4 + inr 8) 0
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, fstHom_apply] at this
    rw [this, Hv]; simp
  have hy2 : y.snd = -(5/2) * DS F m - (1/2) * DF F m := threshold_dir m h2
  have hφC : ∀ a : F, φ (C a) = inl a := fun a => by simp [φ]
  have hφX : φ X = inl 1 + inr 1 := by simp [φ]
  have hfst := congrArg TrivSqZeroExt.fst hG
  have hsnd := congrArg TrivSqZeroExt.snd hG
  simp only [Gt, map_sum, map_mul, map_pow, hφC, hφX, eps_pow, fst_sum, snd_sum, fst_mul, snd_mul,
    fst_inl, snd_inl, fst_add, snd_add, fst_inr, snd_inr, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, zero_add, add_zero, mul_one,
    hy1, hy2] at hfst hsnd
  have hcast : (2*(m:F)+1) = 0 := by
    have := CharP.cast_eq_zero F p; rw [← hm] at this; push_cast at this; exact this
  have hsum : ∑ k ∈ range (2*m+1), (8*(k:F)+5) * Nk F k
      = -3 * ∑ i ∈ range (2*m+1), Nk F i - 8 * ∑ i ∈ range (2*m+1), Nk F i * ((2*m-i : ℕ) : F) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl; intro k hk; simp only [mem_range] at hk
    rw [Nat.cast_sub (by omega)]; push_cast
    linear_combination (8 * Nk F k) * hcast
  have hh : (2:F) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
  apply mul_left_cancel₀ h5
  simp only [fst_pow, snd_pow, fst_inl, snd_inl, smul_zero, zero_mul, add_zero] at hfst hsnd
  rw [hsum, hsnd, hfst]
  linear_combination (16:F)^m * hS + 4 * (16:F)^m * hF
    + (100 * (16:F)^m * DS F m + 20 * (16:F)^m * DF F m) * hh

end Taylor


end MO491655

end

-- Legendre
section

/-!
# Finite Legendre/Clausen square in characteristic `p = 2m+1`

`A(x) = Σ C(m,2j) C(2j,j) (x/4)^j` (so `Cm m 1 B = A(4B)`) and `W(z) = Σ C(m,j)² C(m,2j) z^j` satisfy
`A(x)² = W(4x(1-x))` in `K[X]`. Proof: coefficient recurrences ⇒ θ-ODEs; `A²` satisfies the symmetric
square `L₃`; `L₃(W∘z) = (1-2x)·(L_W W)∘z` (fixed identity); uniqueness at `x = 0` (indicial `8n³`).
-/

open Polynomial Finset

namespace MO491655

variable {K : Type*} [Field K]

noncomputable def th (P : K[X]) : K[X] := X * derivative P

lemma coeff_th (P : K[X]) (n : ℕ) : (th P).coeff n = n * P.coeff n := by
  rcases n with _ | n
  · simp [th]
  · rw [th, coeff_X_mul, coeff_derivative]; push_cast; ring

lemma coeff_sum_mono (c : ℕ → K) (N n : ℕ) (hc : ∀ j, N ≤ j → c j = 0) :
    (∑ j ∈ range N, C (c j) * X^j).coeff n = c n := by
  rw [finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]
  rw [sum_ite_eq]; split_ifs with h
  · rfl
  · simp only [mem_range, not_lt] at h; exact (hc n h).symm

lemma th2_eq (P : K[X]) : th (th P) = X * derivative P + X^2 * derivative (derivative P) := by
  simp only [th, derivative_mul, derivative_X]; ring
lemma th3_eq (P : K[X]) : th (th (th P)) = X * derivative P + 3 * X^2 * derivative (derivative P)
    + X^3 * derivative (derivative (derivative P)) := by
  rw [th, th2_eq]; simp only [derivative_mul, derivative_add, derivative_X, derivative_X_pow]
  simp only [map_natCast, Nat.cast_ofNat, map_ofNat]; ring

/-- Symmetric square of the Legendre operator (cleared, divided by 32). -/
noncomputable def L3op (Y : K[X]) : K[X] :=
  8 * X^2 * (1 - X)^2 * derivative (derivative (derivative Y))
  + 24 * X * (1 - X) * (1 - 2*X) * derivative (derivative Y)
  + (8 * (1 - 2*X)^2 - 22 * X * (1 - X)) * derivative Y - 3 * (1 - 2*X) * Y

lemma L3op_sub (P Q : K[X]) : L3op (P - Q) = L3op P - L3op Q := by
  simp only [L3op, derivative_sub]; ring

/-- `L₃ = x⁻¹(8θ³ + x(-16θ³-24θ²-14θ-3) + x²(8θ³+24θ²+22θ+6))`. -/
lemma X_mul_L3op (E : K[X]) : X * L3op E = 8 * th (th (th E))
    + X * (-16 * th (th (th E)) - 24 * th (th E) - 14 * th E - 3 * E)
    + X^2 * (8 * th (th (th E)) + 24 * th (th E) + 22 * th E + 6 * E) := by
  rw [th3_eq, th2_eq, L3op, th]; ring


/-- Legendre operator in D-form. -/
noncomputable def E2op (A : K[X]) : K[X] :=
  16 * X * (1 - X) * derivative (derivative A) + 16 * (1 - 2*X) * derivative A - 3 * A
/-- Third-order operator annihilating `W`, in D-form. -/
noncomputable def EWop (W : K[X]) : K[X] :=
  32 * X^2 * (1 - X) * derivative (derivative (derivative W))
  + (96 * X - 144 * X^2) * derivative (derivative W) + (32 - 102 * X) * derivative W - 3 * W

/-- Symmetric square. -/
lemma L3op_sq (A : K[X]) : L3op (A^2) = (3 * X * (1 - X) * derivative A + (1 - 2*X) * A) * E2op A
    + X * (1 - X) * A * derivative (E2op A) := by
  rw [sq]
  simp only [L3op, E2op, derivative_mul, derivative_pow, derivative_sub, derivative_add, derivative_X,
    derivative_one, map_ofNat, derivative_ofNat]
  ring

/-- Pull-back along `z = 4x - 4x²`. -/
lemma L3op_comp (W : K[X]) : L3op (W.comp (4 * X - 4 * X^2)) =
    (1 - 2*X) * (EWop W).comp (4 * X - 4 * X^2) := by
  set z : K[X] := 4 * X - 4 * X^2 with hzdef
  have d1 : derivative z = 4 - 8 * X := by
    rw [hzdef, derivative_sub, derivative_mul, derivative_mul, derivative_X_sq]
    simp only [derivative_ofNat, derivative_X]; rw [show (C 2 : K[X]) = 2 from map_ofNat C 2]; ring
  have d2 : derivative (4 - 8 * X : K[X]) = -8 := by
    rw [derivative_sub, derivative_mul]; simp
  have d3 : derivative (-8 : K[X]) = 0 := by rw [derivative_neg]; simp
  have hc : ∀ Q : K[X], derivative (Q.comp z) = (4 - 8 * X) * (derivative Q).comp z := by
    intro Q; rw [derivative_comp, d1]
  have y1 := hc W
  have y2 : derivative (derivative (W.comp z)) = -8 * (derivative W).comp z
      + (4 - 8 * X)^2 * (derivative (derivative W)).comp z := by
    rw [y1, derivative_mul, d2, hc]; ring
  have y3 : derivative (derivative (derivative (W.comp z))) = -24 * (4 - 8 * X) * (derivative (derivative W)).comp z
      + (4 - 8 * X)^3 * (derivative (derivative (derivative W))).comp z := by
    rw [y2, derivative_add, derivative_mul, derivative_mul, derivative_pow, d2, hc, hc]
    simp only [derivative_neg, derivative_ofNat, neg_zero, zero_mul, zero_add, Nat.cast_ofNat, map_ofNat]; ring
  rw [L3op, y3, y2, y1, EWop]
  simp only [mul_comp, add_comp, sub_comp, pow_comp, ofNat_comp, one_comp]
  rw [show (X : K[X]).comp z = z from X_comp, hzdef]; ring

lemma X_mul_cancel {P Q : K[X]} (h : X * P = X * Q) : P = Q := mul_left_cancel₀ X_ne_zero h

lemma L3_unique {p : ℕ} [Fact p.Prime] [CharP K p] (h2 : (2:K) ≠ 0) (E : K[X])
    (hdeg : E.natDegree < p) (h0 : E.coeff 0 = 0) (hL : L3op E = 0) : E = 0 := by
  have key := X_mul_L3op E
  rw [hL, mul_zero] at key
  have hall : ∀ n, E.coeff n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases lt_or_ge n p with hnp | hnp
      · rcases n with _ | n
        · exact h0
        · have hc := congrArg (fun q => q.coeff (n+1)) key
          simp only [coeff_zero, coeff_add, coeff_X_mul, show (8 : K[X]) = C 8 from rfl,
            show (16 : K[X]) = C 16 from rfl, show (24 : K[X]) = C 24 from rfl,
            show (14 : K[X]) = C 14 from rfl, show (3 : K[X]) = C 3 from rfl,
            show (22 : K[X]) = C 22 from rfl, show (6 : K[X]) = C 6 from rfl, coeff_C_mul, coeff_sub,
            coeff_th, ← C_neg, ih n (by omega)] at hc
          rcases n with _ | k
          · simp [coeff_X_pow_mul'] at hc
            have : (8:K) ≠ 0 := by rw [show (8:K) = 2*2*2 by norm_num]; exact mul_ne_zero (mul_ne_zero h2 h2) h2
            exact hc.resolve_left this
          · rw [show k + 1 + 1 = k + 2 by ring, coeff_X_pow_mul', if_pos (by omega),
              show k + 2 - 2 = k by omega] at hc
            simp only [coeff_add, coeff_C_mul, coeff_th, ih k (by omega)] at hc
            have hn : ((k+2 : ℕ) : K) ≠ 0 := by
              rw [Ne, CharP.cast_eq_zero_iff K p]; intro hd
              exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
            have h8 : (8:K) ≠ 0 := by rw [show (8:K) = 2*2*2 by norm_num]; exact mul_ne_zero (mul_ne_zero h2 h2) h2
            have : (8 * ((k+2:ℕ):K)^3) * E.coeff (k+2) = 0 := by push_cast at hc ⊢; linear_combination -hc
            exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero h8 (pow_ne_zero _ hn))
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
  ext n; simp [hall n]

section CharP
variable {p m : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- `a_j = C(m,2j) C(2j,j) 4^{-j}`. -/
noncomputable def aS (K : Type*) [Field K] (m j : ℕ) : K := (m.choose (2*j) * Nat.centralBinom j : K) * (4:K)⁻¹^j
/-- `w_j = C(m,j)² C(m,2j)`. -/
noncomputable def wS (K : Type*) [Field K] (m j : ℕ) : K := (m.choose j : K)^2 * m.choose (2*j)

lemma two_cast_sub (hm : 2*m+1 = p) {k : ℕ} (hk : k ≤ m) : 2 * ((m - k : ℕ) : K) = -(2*k+1) := by
  have : ((2*m+1 : ℕ) : K) = 0 := by rw [hm]; exact CharP.cast_eq_zero K p
  push_cast [Nat.cast_sub hk] at this ⊢; linear_combination this

lemma aS_rec (hm : 2*m+1 = p) (h2 : (2:K) ≠ 0) (n : ℕ) :
    16 * ((n:K)+1)^2 * aS K m (n+1) = (4*n+1) * (4*n+3) * aS K m n := by
  have h4 : (4:K) * 4⁻¹ = 1 := mul_inv_cancel₀ (by rw [show (4:K) = 2*2 by norm_num]; exact mul_ne_zero h2 h2)
  have hc := congrArg (fun t : ℕ => (t:K)) (Nat.succ_mul_centralBinom_succ n)
  push_cast at hc
  have e1 := Nat.choose_succ_right_eq m (2*n)
  have e2 := Nat.choose_succ_right_eq m (2*n+1)
  have hcast : ((2*m+1 : ℕ) : K) = 0 := by rw [hm]; exact CharP.cast_eq_zero K p
  push_cast at hcast
  unfold aS
  rcases le_or_gt (2*n+1) m with h | h
  · have c1 := congrArg (fun t : ℕ => (t:K)) e1
    have c2 := congrArg (fun t : ℕ => (t:K)) e2
    push_cast [Nat.cast_sub (by omega : 2*n ≤ m), Nat.cast_sub h] at c1 c2
    rw [show 2*(n+1) = 2*n+1+1 by ring, pow_succ]
    set i := (4:K)⁻¹
    set cb0 := (Nat.centralBinom n : K)
    set C0 := (m.choose (2*n) : K); set C1 := (m.choose (2*n+1) : K); set C2 := (m.choose (2*n+1+1) : K)
    linear_combination (16 * i * i^n * ((n:K)+1) * C2) * hc + (16 * i * i^n * (2*(n:K)+1) * cb0) * c2
      + (16 * i * i^n * cb0 * ((m:K) - (2*n+1))) * c1
      + (4 * i^n * cb0 * C0 * ((m:K) - (2*n+1)) * ((m:K) - 2*n)) * h4
      + (i^n * cb0 * C0 * (2*(m:K) + 1 - 8*n - 4)) * hcast
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < 2*(n+1))]
    rcases lt_or_eq_of_le (show m ≤ 2*n by omega) with h' | h'
    · rw [Nat.choose_eq_zero_of_lt h']; simp
    · subst h'
      push_cast at hcast
      have : (4*(n:K)+1) = 0 := by linear_combination hcast
      rw [this]; simp

lemma wS_rec (hm : 2*m+1 = p) (n : ℕ) :
    32 * ((n:K)+1)^3 * wS K m (n+1) = (2*n+1) * (4*n+1) * (4*n+3) * wS K m n := by
  have hcast : ((2*m+1 : ℕ) : K) = 0 := by rw [hm]; exact CharP.cast_eq_zero K p
  push_cast at hcast
  have e0 := Nat.choose_succ_right_eq m n
  have e1 := Nat.choose_succ_right_eq m (2*n)
  have e2 := Nat.choose_succ_right_eq m (2*n+1)
  unfold wS
  rcases le_or_gt (2*n+1) m with h | h
  · have d1 := congrArg (fun t : ℕ => (t:K)) e0
    have c1 := congrArg (fun t : ℕ => (t:K)) e1
    have c2 := congrArg (fun t : ℕ => (t:K)) e2
    push_cast [Nat.cast_sub (by omega : n ≤ m), Nat.cast_sub (by omega : 2*n ≤ m), Nat.cast_sub h] at d1 c1 c2
    have ha : (2*(n:K)+1) ≠ 0 := by
      have : ((2*n+1 : ℕ) : K) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff K p]; intro hd; exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
      push_cast at this; exact this
    apply mul_left_cancel₀ ha
    rw [show 2*(n+1) = 2*n+1+1 by ring]
    set Cn := (m.choose n : K); set Cn1 := (m.choose (n+1) : K)
    set C0 := (m.choose (2*n) : K); set C1 := (m.choose (2*n+1) : K); set C2 := (m.choose (2*n+1+1) : K)
    set M := 2*(m:K)+1; set a := 2*(n:K)+1; set b := 4*(n:K)+1; set c := 4*(n:K)+3
    linear_combination
      (16 * (((n:K)+1) * Cn1 + Cn * ((m:K) - n)) * ((2*(n:K)+2) * (2*n+1) * C2)) * d1
      + (16 * Cn^2 * ((m:K) - n)^2 * (2*(n:K)+1)) * c2
      + (16 * Cn^2 * ((m:K) - n)^2 * ((m:K) - (2*n+1))) * c1
      + (Cn^2 * C0 * (M^3 - (b+c+2*a)*M^2 + (b*c + 2*a*(b+c) + a^2)*M - 2*a*b*c - a^2*(b+c))) * hcast
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < 2*(n+1))]
    rcases lt_or_eq_of_le (show m ≤ 2*n by omega) with h' | h'
    · rw [Nat.choose_eq_zero_of_lt h']; simp
    · subst h'
      push_cast at hcast
      have : (4*(n:K)+1) = 0 := by linear_combination hcast
      rw [this]; simp

noncomputable def Apol (K : Type*) [Field K] (m : ℕ) : K[X] := ∑ j ∈ range (m+1), C (aS K m j) * X^j
noncomputable def Wpol (K : Type*) [Field K] (m : ℕ) : K[X] := ∑ j ∈ range (m+1), C (wS K m j) * X^j

omit hp [CharP K p] in
lemma Apol_coeff (n : ℕ) : (Apol K m).coeff n = aS K m n := by
  unfold Apol; rw [coeff_sum_mono]
  intro j hj; unfold aS; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
omit hp [CharP K p] in
lemma Wpol_coeff (n : ℕ) : (Wpol K m).coeff n = wS K m n := by
  unfold Wpol; rw [coeff_sum_mono]
  intro j hj; unfold wS; rw [Nat.choose_eq_zero_of_lt (by omega : m < j)]; simp

lemma A_theta (hm : 2*m+1 = p) (h2 : (2:K) ≠ 0) :
    16 * th (th (Apol K m)) = X * (16 * th (th (Apol K m)) + 16 * th (Apol K m) + 3 * Apol K m) := by
  ext n
  rcases n with _ | n
  · simp [coeff_th]
  · rw [coeff_X_mul]
    simp only [show (16 : K[X]) = C 16 from rfl, show (3 : K[X]) = C 3 from rfl, coeff_add, coeff_C_mul,
      coeff_th, Apol_coeff]
    push_cast
    linear_combination aS_rec hm h2 n

lemma W_theta (hm : 2*m+1 = p) :
    32 * th (th (th (Wpol K m))) = X * (32 * th (th (th (Wpol K m))) + 48 * th (th (Wpol K m))
      + 22 * th (Wpol K m) + 3 * Wpol K m) := by
  ext n
  rcases n with _ | n
  · simp [coeff_th]
  · rw [coeff_X_mul]
    simp only [show (32 : K[X]) = C 32 from rfl, show (48 : K[X]) = C 48 from rfl,
      show (22 : K[X]) = C 22 from rfl, show (3 : K[X]) = C 3 from rfl, coeff_add, coeff_C_mul,
      coeff_th, Wpol_coeff]
    push_cast
    linear_combination wS_rec (K := K) hm n


lemma A_ode (hm : 2*m+1 = p) (h2 : (2:K) ≠ 0) : E2op (Apol K m) = 0 := by
  have h := A_theta (K := K) hm h2
  rw [th2_eq, th] at h
  apply X_mul_cancel; rw [mul_zero]; unfold E2op; linear_combination h

lemma W_ode (hm : 2*m+1 = p) : EWop (Wpol K m) = 0 := by
  have h := W_theta (K := K) hm
  rw [th3_eq, th2_eq, th] at h
  apply X_mul_cancel; rw [mul_zero]; unfold EWop; linear_combination h

omit hp [CharP K p] in
lemma Apol_natDegree : (Apol K m).natDegree ≤ m := by
  unfold Apol; apply natDegree_sum_le_of_forall_le; intro j hj
  exact (natDegree_C_mul_X_pow_le _ _).trans (by simp at hj; omega)
omit hp [CharP K p] in
lemma Wpol_natDegree : (Wpol K m).natDegree ≤ m := by
  unfold Wpol; apply natDegree_sum_le_of_forall_le; intro j hj
  exact (natDegree_C_mul_X_pow_le _ _).trans (by simp at hj; omega)

/-- Finite Clausen/Legendre square: `A(x)² = W(4x(1-x))` in characteristic `p = 2m+1`. -/
theorem legendre_sq (hm : 2*m+1 = p) (h2 : (2:K) ≠ 0) :
    Apol K m ^ 2 = (Wpol K m).comp (4 * X - 4 * X^2) := by
  rw [← sub_eq_zero]
  apply L3_unique (p := p) h2
  · have hz : (4 * X - 4 * X^2 : K[X]).natDegree ≤ 2 := by compute_degree
    have h1 : (Apol K m ^ 2).natDegree ≤ 2*m :=
      natDegree_pow_le.trans (by have := Apol_natDegree (K := K) (m := m); nlinarith)
    have h3 : ((Wpol K m).comp (4 * X - 4 * X^2)).natDegree ≤ 2*m :=
      natDegree_comp_le.trans (by have := Wpol_natDegree (K := K) (m := m); nlinarith)
    exact (natDegree_sub_le _ _).trans_lt (by omega)
  · rw [coeff_sub, coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, eval_pow, eval_comp]
    simp only [eval_sub, eval_mul, eval_X, eval_pow]; norm_num
    rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, Apol_coeff, Wpol_coeff]
    simp [aS, wS]
  · rw [L3op_sub, L3op_sq, L3op_comp, A_ode hm h2, W_ode hm]; simp

end CharP

end MO491655

end

-- Fibre
section

/-!
# The fibre identity `5 D_F = -H`

`G(h) := R(h-4, h², 0)` expanded exactly (`G_expand`), then reduced in characteristic `p = 2m+1`
via MacMahon/Strehl and a Vandermonde regrouping to `W(-1/4)`; the CM relation closes it.
-/

open Polynomial Finset

namespace MO491655

section Expand
variable {A : Type*} [CommRing A]

lemma G_term (m j : ℕ) (hj : 2*j ≤ m) (h : A) :
    ((X - C 4)^m * ((X^2 + C (h-4) * X)^(m-2*j) * (C (h^2) * X)^j)).coeff m
      = ∑ i ∈ range (m-2*j+1), ((m-2*j).choose i * (2*m-2*j-i).choose j : A) * (-4)^(2*m-3*j-i)
          * h^(2*j+i) := by
  have e1 : (X^2 + C (h-4) * X : A[X]) = X * (C h + (X + C (-4))) := by
    simp only [map_sub, map_neg, map_ofNat]; ring
  have e2 : (X - C 4 : A[X]) = X + C (-4) := by simp [sub_eq_add_neg]
  have : ∀ P : A[X], (X + C (-4))^m * ((X * P)^(m-2*j) * (C (h^2) * X)^j)
      = C ((h^2)^j) * X^(m-j) * ((X + C (-4))^m * P^(m-2*j)) := by
    intro P; rw [show m - j = (m-2*j) + j by omega, pow_add]; simp only [map_pow]; ring
  rw [e1, e2, this, add_pow (C h) (X + C (-4)), mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega),
    show m - (m-j) = j by omega, mul_sum, finsetSum_coeff, mul_sum]
  apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
  rw [show (X + C (-4) : A[X])^m * ((C h)^i * (X + C (-4))^(m-2*j-i) * ((m-2*j).choose i : A[X]))
      = C (h^i * ((m-2*j).choose i : A)) * (X + C (-4))^(2*m-2*j-i) by
    rw [show 2*m-2*j-i = m + (m-2*j-i) by omega, pow_add, map_mul, map_natCast, C_pow]; ring]
  rw [coeff_C_mul, coeff_X_add_C_pow, show 2*m-2*j-i-j = 2*m-3*j-i by omega]
  push_cast; ring

/-- **T1**: exact expansion of `G(h) = R(h-4, h², 0)` in any commutative ring. -/
theorem G_expand (m : ℕ) (h : A) :
    Rf m (h-4) (h^2) 0 = ∑ j ∈ range (m/2+1), ∑ i ∈ range (m-2*j+1),
      (m.choose (2*j) * Nat.centralBinom j * (m-2*j).choose i * (2*m-2*j-i).choose j : A)
        * (-4)^(2*m-3*j-i) * h^(2*j+i) := by
  rw [Rf, Cm, map_zero, add_zero, mul_sum, finsetSum_coeff]
  apply sum_congr rfl; intro j hj; simp only [mem_range] at hj
  rw [show ((X - C 4)^m * ((m.choose (2*j) : A[X]) * (Nat.centralBinom j : A[X])
      * (X^2 + C (h-4) * X)^(m-2*j) * (C (h^2) * X)^j))
      = C ((m.choose (2*j) : A) * Nat.centralBinom j) * ((X - C 4)^m * ((X^2 + C (h-4) * X)^(m-2*j)
        * (C (h^2) * X)^j)) by simp only [map_mul, map_natCast]; ring]
  rw [coeff_C_mul, G_term m j (by omega), mul_sum]
  apply sum_congr rfl; intros; ring

end Expand

section Sums
variable {M : Type*} [AddCommMonoid M]

lemma sum_extend (F : ℕ → M) {N N' : ℕ} (hN : N ≤ N') (h1 : ∀ n, N ≤ n → F n = 0) :
    ∑ n ∈ range N, F n = ∑ n ∈ range N', F n :=
  sum_subset (range_subset_range.2 hN) (fun n _ hn => h1 n (by simpa using hn))

lemma sum_shift (F : ℕ → M) (k N N' : ℕ) (h0 : ∀ n < k, F n = 0) (h1 : ∀ n, N ≤ n → F n = 0)
    (hN : N ≤ k + N') : ∑ n ∈ range N, F n = ∑ t ∈ range N', F (k+t) := by
  rw [sum_extend F hN h1, sum_range_add, sum_eq_zero (fun n hn => h0 n (by simpa using hn)), zero_add]

end Sums

/-- `Σ_t C(a,t) C(a,j+t) = C(2a, a-j)` for `j ≤ a`. -/
lemma vand_shift (a j : ℕ) (hj : j ≤ a) :
    ∑ t ∈ range (a+1), a.choose t * a.choose (j+t) = (2*a).choose (a-j) := by
  rw [two_mul, vand, sum_extend (N := a - j + 1) (N' := a + 1) _ (by omega) (fun i hi => by
    rw [Nat.choose_eq_zero_of_lt (by omega : a < j + i)]; ring) |>.symm]
  apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
  rw [← Nat.choose_symm (by omega : j + i ≤ a), show a - (j+i) = a - j - i by omega]

/-- Vandermonde collapse over `ℕ`. -/
lemma collapse_nat (m j : ℕ) (hj : 2*j ≤ m) :
    ∑ k ∈ range (m+1), m.choose k ^ 2 * (m-k).choose j * k.choose j
      = m.choose j ^ 2 * (2*(m-j)).choose (m-j-j) := by
  rw [sum_shift _ j (m+1) (m-j+1) (fun n hn => by rw [Nat.choose_eq_zero_of_lt hn]; ring)
    (fun n hn => by rw [Nat.choose_eq_zero_of_lt (by omega : m < n)]; ring) (by omega)]
  have h1 : ∀ t ∈ range (m-j+1), m.choose (j+t) ^ 2 * (m-(j+t)).choose j * (j+t).choose j
      = m.choose j ^ 2 * ((m-j).choose t * (m-j).choose (j+t)) := by
    intro t ht
    have a1 : m.choose (j+t) * (j+t).choose j = m.choose j * (m-j).choose t := by
      rw [Nat.choose_mul (n := m) (k := j+t) (s := j) (by omega), show j + t - j = t by omega]
    have a2 := choose_swap m (j+t) j
    calc m.choose (j+t) ^ 2 * (m-(j+t)).choose j * (j+t).choose j
        = (m.choose (j+t) * (j+t).choose j) * (m.choose (j+t) * (m-(j+t)).choose j) := by ring
      _ = _ := by rw [a1, a2]; ring
  rw [sum_congr rfl h1, ← mul_sum, vand_shift _ _ (by omega)]

lemma collapse_zero (m j : ℕ) (hj : m < 2*j) :
    ∑ k ∈ range (m+1), m.choose k ^ 2 * (m-k).choose j * k.choose j = 0 := by
  apply sum_eq_zero; intro k hk
  rcases lt_or_ge k j with h | h
  · rw [Nat.choose_eq_zero_of_lt h]; ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : m - k < j)]; ring

/-- `k ↔ m-k` symmetry: `2 Σ k a_k = m Σ a_k`. -/
lemma collapse_weight (m j : ℕ) :
    2 * ∑ k ∈ range (m+1), k * (m.choose k ^ 2 * (m-k).choose j * k.choose j)
      = m * ∑ k ∈ range (m+1), m.choose k ^ 2 * (m-k).choose j * k.choose j := by
  have hr := sum_range_reflect (fun k => k * (m.choose k ^ 2 * (m-k).choose j * k.choose j)) (m+1)
  have h1 : ∀ k ∈ range (m+1), (m + 1 - 1 - k) * (m.choose (m+1-1-k) ^ 2 * (m-(m+1-1-k)).choose j
      * (m+1-1-k).choose j) = (m - k) * (m.choose k ^ 2 * (m-k).choose j * k.choose j) := by
    intro k hk; simp only [mem_range] at hk
    rw [show m + 1 - 1 - k = m - k by omega, show m - (m-k) = k by omega, Nat.choose_symm (by omega)]; ring
  rw [sum_congr rfl h1] at hr
  rw [two_mul]; nth_rewrite 1 [← hr]; rw [← sum_add_distrib, mul_sum]
  apply sum_congr rfl; intro k hk; simp only [mem_range] at hk
  rw [← add_mul, show m - k + k = m by omega]

lemma regroup_nat (m k j : ℕ) :
    m.choose (k+j) * (k+j).choose k ^ 2 * (2*k).choose (k+j)
      = m.choose k * (m-k).choose j * Nat.centralBinom k * k.choose j := by
  have a1 : m.choose (k+j) * (k+j).choose k = m.choose k * (m-k).choose j := by
    rw [Nat.choose_mul (n := m) (k := k+j) (s := k) (by omega), show k + j - k = j by omega]
  have a2 : (2*k).choose (k+j) * (k+j).choose k = Nat.centralBinom k * k.choose j := by
    rw [Nat.choose_mul (n := 2*k) (k := k+j) (s := k) (by omega), show k + j - k = j by omega,
      show 2*k - k = k by omega, Nat.centralBinom_eq_two_mul_choose]
  calc m.choose (k+j) * (k+j).choose k ^ 2 * (2*k).choose (k+j)
      = (m.choose (k+j) * (k+j).choose k) * ((2*k).choose (k+j) * (k+j).choose k) := by ring
    _ = _ := by rw [a1, a2]; ring

section CharP
variable {K : Type*} [Field K] {p m : ℕ} [Fact p.Prime] [CharP K p]

omit [Fact p.Prime] in
lemma cast_ne_K {k : ℕ} (hk : k < p) (h0 : k ≠ 0) : (k : K) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff K p]; intro hd; exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)

/-- Reflected binomial: `C(p-1-a, j) ≡ (-1)^j C(a+j, j)`. -/
lemma choose_refl (hm : 2*m+1 = p) (a j : ℕ) (h : a + j ≤ 2*m) :
    ((2*m - a).choose j : K) = (-1)^j * ((a+j).choose j : K) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hcast : ((2*m+1 : ℕ) : K) = 0 := by rw [hm]; exact CharP.cast_eq_zero K p
    have e1 := congrArg (fun t : ℕ => (t:K)) (Nat.choose_succ_right_eq (2*m-a) j)
    have e2 := congrArg (fun t : ℕ => (t:K)) (Nat.add_one_mul_choose_eq (a+j) j)
    push_cast [Nat.cast_sub (by omega : a ≤ 2*m), Nat.cast_sub (by omega : j ≤ 2*m - a)] at e1 e2 hcast
    have hj : ((j+1 : ℕ) : K) ≠ 0 := cast_ne_K (by omega) (by omega)
    push_cast at hj
    apply mul_left_cancel₀ hj
    rw [ih (by omega)] at e1
    rw [show a + (j+1) = a + j + 1 by ring]
    linear_combination e1 - (-1:K)^j * e2 + (-1:K)^j * ((a+j).choose j : K) * hcast

/-- `C(m,k) ≡ C(2k,k) (-1/4)^k`. -/
lemma choose_half (hm : 2*m+1 = p) (k : ℕ) (hk : k ≤ m) :
    (Nat.centralBinom k : K) * (-4 : K)⁻¹^k = m.choose k := by
  have h := cast_of_zmod (R := K) (u := Nat.centralBinom k) (v := m.choose k) (w := (-4)^k)
    (by push_cast; exact central_half m hm k hk)
  have h4 : (-4 : K) ≠ 0 := by
    have : ((2:ℕ) : K) ≠ 0 := cast_ne_K (p := p) (by have := (Fact.out : p.Prime).two_le; omega) (by norm_num)
    rw [show (-4:K) = -(2*2) by norm_num]; push_cast at this; exact neg_ne_zero.2 (mul_ne_zero this this)
  rw [h]; push_cast; rw [mul_comm, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ h4, one_pow, one_mul]

/-- Collapse in characteristic `p`: `Σ_k C(m,k)² C(m-k,j) C(k,j) ≡ (-1)^m w_j`. -/
lemma collapse (hm : 2*m+1 = p) (j : ℕ) :
    ∑ k ∈ range (m+1), (m.choose k ^ 2 * (m-k).choose j * k.choose j : K)
      = (-1)^m * (m.choose j ^ 2 * m.choose (2*j)) := by
  have hc : ∀ N : ℕ, (∑ k ∈ range (m+1), (m.choose k ^ 2 * (m-k).choose j * k.choose j : K))
      = ((∑ k ∈ range (m+1), m.choose k ^ 2 * (m-k).choose j * k.choose j : ℕ) : K) := by
    intro _; push_cast; rfl
  rw [hc 0]
  rcases le_or_gt (2*j) m with h | h
  · rw [collapse_nat m j h]; push_cast
    have := choose_refl (K := K) hm (2*j) (m-2*j) (by omega)
    rw [show 2*m - 2*j = 2*(m-j) by omega, show 2*j + (m-2*j) = m by omega,
      Nat.choose_symm (by omega : 2*j ≤ m)] at this
    rw [show m - j - j = m - 2*j by omega, this]
    have : (-1:K)^m = (-1)^(m-2*j) := by
      rw [show m = (m-2*j) + 2*j by omega, pow_add, pow_mul]; simp
    rw [this]; ring
  · rw [collapse_zero m j h, Nat.choose_eq_zero_of_lt h]; simp

/-- Franel side to `W`, weight `αn+β`: `4 Σ_n C(m,n) (-1/4)^n (αn+β) f_n = (-1)^m Σ_j (4αj+4β-α) w_j (-1/4)^j`. -/
theorem franel_to_W_gen (hm : 2*m+1 = p) (α β : K) :
    4 * ∑ n ∈ range (m+1), (m.choose n : K) * (-4:K)⁻¹^n * (α*n+β)
        * ∑ l ∈ range (n+1), (n.choose l : K)^3
      = (-1)^m * ∑ j ∈ range (m+1), (4*α*j+4*β-α) * ((m.choose j : K)^2 * m.choose (2*j)) * (-4:K)⁻¹^j := by
  set x := (-4:K)⁻¹
  have hcast : ((2*m+1 : ℕ) : K) = 0 := by rw [hm]; exact CharP.cast_eq_zero K p
  push_cast at hcast
  -- Strehl
  have hS : ∀ n, ∑ l ∈ range (n+1), (n.choose l : K)^3
      = ∑ k ∈ range (n+1), (n.choose k : K)^2 * ((2*k).choose n : K) := by
    intro n; have := congrArg (fun t : ℕ => (t:K)) (strehl n); push_cast at this; exact this.symm
  simp_rw [hS, mul_sum]
  -- extend k to range (m+1), swap, shift n = k + j
  have e1 : ∀ n ∈ range (m+1), ∑ k ∈ range (n+1), 4 * ((m.choose n : K) * x^n * (α*n+β)
      * ((n.choose k : K)^2 * ((2*k).choose n : K)))
      = ∑ k ∈ range (m+1), 4 * ((m.choose n : K) * x^n * (α*n+β) * ((n.choose k : K)^2 * ((2*k).choose n : K))) := by
    intro n hn; simp only [mem_range] at hn
    exact sum_extend _ (by omega) (fun k hk => by rw [Nat.choose_eq_zero_of_lt (by omega : n < k)]; simp)
  rw [sum_congr rfl e1, sum_comm]
  have e2 : ∀ k ∈ range (m+1), ∑ n ∈ range (m+1), 4 * ((m.choose n : K) * x^n * (α*n+β)
      * ((n.choose k : K)^2 * ((2*k).choose n : K)))
      = ∑ j ∈ range (m+1), x^j * (4 * ((α*k+α*j+β) * (m.choose k ^ 2 * (m-k).choose j * k.choose j : K))) := by
    intro k hk; simp only [mem_range] at hk
    rw [sum_shift _ k (m+1) (m+1) (fun n hn => by rw [Nat.choose_eq_zero_of_lt hn]; simp)
      (fun n hn => by rw [Nat.choose_eq_zero_of_lt (by omega : m < n)]; simp) (by omega)]
    apply sum_congr rfl; intro j hj
    have r := congrArg (fun t : ℕ => (t:K)) (regroup_nat m k j); push_cast at r
    have hh := choose_half (K := K) hm k (by omega)
    rw [pow_add]; push_cast
    linear_combination (4 * x^k * x^j * (α*(k:K)+α*j+β)) * r
      + (4 * x^j * (α*(k:K)+α*j+β) * ((m-k).choose j : K) * (k.choose j : K) * (m.choose k : K)) * hh
  rw [sum_congr rfl e2, sum_comm]
  apply sum_congr rfl; intro j hj
  rw [← mul_sum]
  have w := congrArg (fun t : ℕ => (t:K)) (collapse_weight m j); push_cast at w
  have c := collapse (K := K) hm j
  set a : ℕ → K := fun k => (m.choose k ^ 2 * (m-k).choose j * k.choose j : K) with ha
  have hsplit : ∑ k ∈ range (m+1), 4 * ((α*(k:K)+α*j+β) * a k)
      = 2*α * (2 * ∑ k ∈ range (m+1), (k:K) * a k) + (4*α*j+4*β) * ∑ k ∈ range (m+1), a k := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intros; ring
  rw [hsplit, w, c]
  linear_combination (α * x^j * (-1:K)^m * ((m.choose j : K)^2 * m.choose (2*j))) * hcast

theorem franel_to_W (hm : 2*m+1 = p) :
    4 * ∑ n ∈ range (m+1), (m.choose n : K) * (-4:K)⁻¹^n * (5*n+2)
        * ∑ l ∈ range (n+1), (n.choose l : K)^3
      = (-1)^m * ∑ j ∈ range (m+1), (20*j+3) * ((m.choose j : K)^2 * m.choose (2*j)) * (-4:K)⁻¹^j := by
  rw [franel_to_W_gen hm 5 2]; congr 2; ext j; ring

open TrivSqZeroExt in
/-- `2(5 D_F + H)` as the weighted `T1` double sum at `h = 2`. -/
theorem fibre_dsum (m : ℕ) :
    2 * (5 * DF K m + Hv K m) = ∑ j ∈ range (m/2+1), ∑ i ∈ range (m-2*j+1),
      (m.choose (2*j) * Nat.centralBinom j * (m-2*j).choose i * (2*m-2*j-i).choose j : K)
        * (-4)^(2*m-3*j-i) * (2^(2*j+i) * (5*((2*j+i : ℕ) : K)+2)) := by
  have hH : Hv K m = Rf m ((2:K)-4) (2^2) 0 := by rw [Hv]; norm_num
  have hD : DF K m = (Rf m ((inl 2 + inr 1 : D1 K) - 4) ((inl 2 + inr 1)^2) 0).snd := by
    rw [DF]; congr 3
    · ext <;> simp; norm_num
    · ext <;> simp [pow_two] <;> norm_num
  rw [hH, hD, G_expand, G_expand, snd_sum, mul_add, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro j hj
  rw [snd_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro i hi
  set n := 2*j+i
  simp only [snd_mul, fst_mul, snd_pow, fst_pow, fst_natCast, snd_natCast, fst_add, snd_add, fst_inl,
    snd_inl, fst_inr, snd_inr, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    fst_neg, snd_neg, fst_ofNat', snd_ofNat', neg_zero, zero_add, add_zero, mul_zero, zero_mul, mul_one,
    nsmul_eq_mul]
  rcases n with _ | n
  · simp; ring
  · simp only [Nat.add_one_sub_one, Nat.pred_eq_sub_one, pow_succ]; push_cast; ring

lemma neg4_ne (hm : 2*m+1 = p) : (-4 : K) ≠ 0 := by
  have : ((2:ℕ) : K) ≠ 0 := cast_ne_K (p := p) (by have := (Fact.out : p.Prime).two_le; omega) (by norm_num)
  rw [show (-4:K) = -(2*2) by norm_num]; push_cast at this; exact neg_ne_zero.2 (mul_ne_zero this this)

/-- From the `T1` double sum to the Franel sum (mod-p reflection of `C(2m-n,j)`). -/
theorem dsum_to_franel_gen (hm : 2*m+1 = p) (α β : K) :
    ∑ j ∈ range (m/2+1), ∑ i ∈ range (m-2*j+1),
      (m.choose (2*j) * Nat.centralBinom j * (m-2*j).choose i * (2*m-2*j-i).choose j : K)
        * (-4)^(2*m-3*j-i) * (2^(2*j+i) * (α*((2*j+i : ℕ) : K)+β))
      = 16^m * ∑ n ∈ range (m+1), (m.choose n : K) * (-4:K)⁻¹^n * (α*n+β)
          * ∑ l ∈ range (n+1), (n.choose l : K)^3 := by
  set x := (-4:K)⁻¹
  have h4 := neg4_ne (K := K) hm
  have hx : ∀ j : ℕ, x^j * (-1)^j * 4^j = 1 := by
    intro j; rw [← mul_pow, ← mul_pow, show x * (-1) * 4 = (-4)⁻¹ * (-4) by ring, inv_mul_cancel₀ h4, one_pow]
  set g : ℕ → ℕ → K := fun n j => (m.choose n : K) * x^n * (α*n+β)
    * ((n.choose (2*j) * Nat.centralBinom j * (n+j).choose j : K) * 2^(n-2*j)) with hg
  -- termwise
  have step1 : ∀ j ∈ range (m/2+1), ∑ i ∈ range (m-2*j+1),
      (m.choose (2*j) * Nat.centralBinom j * (m-2*j).choose i * (2*m-2*j-i).choose j : K)
        * (-4)^(2*m-3*j-i) * (2^(2*j+i) * (α*((2*j+i : ℕ) : K)+β))
      = 16^m * ∑ n ∈ range (m+1), g n j := by
    intro j hj; simp only [mem_range] at hj
    rw [sum_shift (fun n => g n j) (2*j) (m+1) (m-2*j+1)
      (fun n hn => by simp only [hg]; rw [Nat.choose_eq_zero_of_lt hn]; simp)
      (fun n hn => by simp only [hg]; rw [Nat.choose_eq_zero_of_lt (by omega : m < n)]; simp) (by omega),
      mul_sum]
    apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
    simp only [hg]
    have c1 := congrArg (fun t : ℕ => (t:K))
      (Nat.choose_mul (n := m) (k := 2*j+i) (s := 2*j) (by omega))
    rw [show 2*j+i-2*j = i by omega] at c1; push_cast at c1
    have c2 := choose_refl (K := K) hm (2*j+i) j (by omega)
    rw [show 2*m-(2*j+i) = 2*m-2*j-i by omega] at c2
    have c3 : (-4:K)^(2*m-3*j-i) = 16^m * x^(2*j+i) * x^j := by
      rw [show 2*m-3*j-i = 2*m-(2*j+i+j) by omega, pow_sub₀ _ h4 (by omega), pow_mul]
      simp only [x, inv_pow, pow_add, mul_inv]; norm_num; ring
    have c4 : (2:K)^(2*j+i) = 2^(2*j+i-2*j) * 4^j := by
      rw [show 2*j+i-2*j = i by omega, pow_add, pow_mul]; norm_num; ring
    rw [c2, c3, c4]; push_cast
    linear_combination (16^m * x^(2*j+i) * 2^(2*j+i-2*j) * (α*(2*(j:K)+i)+β) * (Nat.centralBinom j : K)
      * ((2*j+i+j).choose j : K)) * ((m.choose (2*j) : K) * ((m-2*j).choose i : K) * hx j - c1)
  rw [sum_congr rfl step1, ← mul_sum]
  congr 1
  rw [sum_extend (fun j => ∑ n ∈ range (m+1), g n j) (N' := m+1) (by omega) (fun j hj => by
    apply sum_eq_zero; intro n hn; simp only [mem_range] at hn; simp only [hg]
    rw [Nat.choose_eq_zero_of_lt (by omega : n < 2*j)]; simp), sum_comm]
  apply sum_congr rfl; intro n hn; simp only [mem_range] at hn
  have hf := congrArg (fun t : ℕ => (t:K)) (franel n); push_cast at hf
  rw [hf, mul_sum]; symm
  rw [sum_extend _ (N' := m+1) (by omega) (fun j hj => by
    rw [Nat.choose_eq_zero_of_lt (by omega : n < 2*j)]; simp)]
  apply sum_congr rfl; intro j hj; simp only [hg, Nat.centralBinom_eq_two_mul_choose]

theorem dsum_to_franel (hm : 2*m+1 = p) :
    ∑ j ∈ range (m/2+1), ∑ i ∈ range (m-2*j+1),
      (m.choose (2*j) * Nat.centralBinom j * (m-2*j).choose i * (2*m-2*j-i).choose j : K)
        * (-4)^(2*m-3*j-i) * (2^(2*j+i) * (5*((2*j+i : ℕ) : K)+2))
      = 16^m * ∑ n ∈ range (m+1), (m.choose n : K) * (-4:K)⁻¹^n * (5*n+2)
          * ∑ l ∈ range (n+1), (n.choose l : K)^3 := dsum_to_franel_gen hm 5 2

/-- **`H` as a Legendre value**: `H = 16^m (-1)^m W(-1/4)` in characteristic `p = 2m+1`. -/
theorem H_eq_W (hm : 2*m+1 = p) :
    Hv K m = 16^m * ((-1)^m * ∑ j ∈ range (m+1), ((m.choose j : K)^2 * m.choose (2*j)) * (-4:K)⁻¹^j) := by
  have h4 : (4:K) ≠ 0 := by
    have := neg4_ne (K := K) hm; intro h; apply this; rw [h, neg_zero]
  have hF := franel_to_W_gen (K := K) hm 0 1
  have hD := dsum_to_franel_gen (K := K) hm 0 1
  have hH : Hv K m = Rf m ((2:K)-4) (2^2) 0 := by rw [Hv]; norm_num
  rw [hH, G_expand]
  simp only [zero_mul, zero_add, mul_one, sub_zero] at hF hD
  rw [hD]
  simp only [mul_assoc] at hF ⊢
  apply mul_left_cancel₀ h4
  rw [mul_left_comm, hF]
  simp only [mul_sum]; apply sum_congr rfl; intros; ring

end CharP

end MO491655

end

-- Lagrange
section

/-!
# Lagrange residue identity and the CM substitution lemma in the coordinate `t = 1/X`

For `τ = t·σ` with `σ(0)` a unit and `ψ = σ⁻¹`, `[tⁿ] Φ(τ)·τ'·ψ^(n+1) = [uⁿ]Φ` (for `n` below the
characteristic). With the map equation `F(t)τ'² = λ σ F(τ)` and Frobenius `(σ/τ')^p = 1 + O(t^p)` this gives
`[t^(m+e)] F^m ψ^e = λ^m [t^(m+e)] F^m` (`e` arbitrary with `m+e < p`): the doc's Laurent-residue
substitution lemma, with no Laurent series.
-/

open PowerSeries

namespace MO491655

variable {K : Type*} [Field K]


lemma D_X_mul (σ : K⟦X⟧) : (PowerSeries.derivative K) (X * σ) = σ + X * (PowerSeries.derivative K) σ := by
  rw [Derivation.leibniz]; simp; ring

lemma D_inv (σ ψ : K⟦X⟧) (h : σ * ψ = 1) : (PowerSeries.derivative K) ψ = -(ψ^2 * (PowerSeries.derivative K) σ) := by
  have h1 := congrArg (PowerSeries.derivative K) h
  rw [Derivation.leibniz, Derivation.map_one_eq_zero] at h1
  simp only [smul_eq_mul] at h1
  linear_combination ψ * h1 - (PowerSeries.derivative K) ψ * h

lemma lagrange_mono (σ ψ : K⟦X⟧) (h : σ * ψ = 1) (n j : ℕ)
    (hn : ∀ k : ℕ, 1 ≤ k → k ≤ n → (k:K) ≠ 0) :
    coeff n ((X*σ)^j * (PowerSeries.derivative K) (X*σ) * ψ^(n+1)) = if j = n then 1 else 0 := by
  rw [D_X_mul]
  have hsplit : (X*σ)^j * (σ + X * (PowerSeries.derivative K) σ) * ψ^(n+1) = X^j * (σ^j * (σ + X * (PowerSeries.derivative K) σ) * ψ^(n+1)) := by ring
  rw [hsplit, coeff_X_pow_mul']
  split_ifs with h1 h2 h2
  · subst h2
    have : σ^j * (σ + X * (PowerSeries.derivative K) σ) * ψ^(j+1) = (σ*ψ)^(j+1) + X * ((PowerSeries.derivative K) σ * ψ * (σ*ψ)^j) := by ring
    rw [Nat.sub_self, this, h]; simp
  · obtain ⟨k, rfl⟩ : ∃ k, n = j + k := ⟨n - j, by omega⟩
    have hk : 1 ≤ k := by omega
    rw [show j + k - j = k by omega]
    have hY : σ^j * (σ + X * (PowerSeries.derivative K) σ) * ψ^(j+k+1)
        = (σ*ψ)^(j+1) * ψ^k + X * ((PowerSeries.derivative K) σ * ψ^(k+1)) * (σ*ψ)^j := by ring
    rw [hY, h, one_pow, one_pow, one_mul, mul_one, map_add]
    have hDk : (PowerSeries.derivative K) (ψ^k) = -((k:K⟦X⟧) * ((PowerSeries.derivative K) σ * ψ^(k+1))) := by
      rw [Derivation.leibniz_pow, D_inv σ ψ h]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k-1, by omega⟩
      simp only [nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel]; push_cast; ring
    have hc : (k:K) * coeff k (X * ((PowerSeries.derivative K) σ * ψ^(k+1))) = - ((k:K) * coeff k (ψ^k)) := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k-1, by omega⟩
      rw [coeff_succ_X_mul]
      have := congrArg (coeff k') hDk
      rw [coeff_derivative, map_neg, ← map_natCast (C (R := K)), coeff_C_mul] at this
      push_cast at this ⊢
      linear_combination this
    have hk0 : (k:K) ≠ 0 := hn k hk (by omega)
    apply mul_left_cancel₀ hk0
    rw [mul_add, hc]; simp
  · omega
  · rfl

lemma lagrange_poly (σ ψ : K⟦X⟧) (h : σ * ψ = 1) (n : ℕ)
    (hn : ∀ k : ℕ, 1 ≤ k → k ≤ n → (k:K) ≠ 0) (Φ : Polynomial K) :
    coeff n (Polynomial.aeval (X*σ) Φ * (PowerSeries.derivative K) (X*σ) * ψ^(n+1)) = Φ.coeff n := by
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul, Finset.sum_mul, map_sum]
  simp_rw [smul_mul_assoc, LinearMap.map_smul, lagrange_mono σ ψ h n _ hn, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h1
  · rfl
  · simp only [Finset.mem_range, not_lt] at h1
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

lemma coeff_mul_one_add_X_pow (A B : K⟦X⟧) {n p : ℕ} (hn : n < p) :
    coeff n (A * (1 + X^p * B)) = coeff n A := by
  rw [mul_add, mul_one, map_add, show A * (X^p * B) = X^p * (A * B) by ring, coeff_X_pow_mul']
  simp [show ¬ p ≤ n by omega]

/-- **Substitution lemma** (t-coordinate form). -/
theorem cm_subst {p m : ℕ} [hp : Fact p.Prime] [CharP K p] (hm : 2*m+1 = p)
    (σ ψ : K⟦X⟧) (h : σ * ψ = 1) (F : Polynomial K) (l : K)
    (hmap : (F : K⟦X⟧) * (PowerSeries.derivative K) (X*σ)^2 = C l * σ * Polynomial.aeval (X*σ) F)
    (e : ℕ) (he : m + e < p) :
    coeff (m+e) ((F : K⟦X⟧)^m * ψ^e) = l^m * (F^m).coeff (m+e) := by
  set τ' := (PowerSeries.derivative K) (X*σ) with hτ'
  have hσ0 : constantCoeff σ * constantCoeff ψ = 1 := by rw [← map_mul, h, map_one]
  have hτ0 : constantCoeff τ' = constantCoeff σ := by
    rw [hτ', D_X_mul]; simp
  have hτne : constantCoeff τ' ≠ 0 := by
    rw [hτ0]; intro h0; rw [h0, zero_mul] at hσ0; exact zero_ne_one hσ0
  set ω := τ'⁻¹ with hω
  have hτω : τ' * ω = 1 := PowerSeries.mul_inv_cancel τ' hτne
  -- `σω = 1 + Xχ`
  have hc1 : constantCoeff (σ * ω - 1) = 0 := by
    have h2 : constantCoeff τ' * constantCoeff ω = 1 := by rw [← map_mul, hτω, map_one]
    rw [map_sub, map_mul, map_one, ← hτ0, h2, sub_self]
  obtain ⟨χ, hχ⟩ := (PowerSeries.X_dvd_iff).2 hc1
  have : CharP K⟦X⟧ p := charP_of_injective_algebraMap (PowerSeries.C_injective) p
  have hE : (σ * ω)^p = 1 + X^p * χ^p := by
    rw [show σ * ω = 1 + X * χ by linear_combination hχ, add_pow_char, one_pow, mul_pow]
  -- the map equation to the m-th power
  have hmap' : (F : K⟦X⟧)^m * τ'^(2*m) = C (l^m) * σ^m * (Polynomial.aeval (X*σ) F)^m := by
    rw [pow_mul, ← mul_pow, hmap, map_pow]; ring
  have key : (F : K⟦X⟧)^m * ψ^e
      = C (l^m) * (Polynomial.aeval (X*σ) (F^m) * τ' * ψ^(m+e+1)) * (σ * ω)^p := by
    rw [← hm]
    calc (F : K⟦X⟧)^m * ψ^e = (F : K⟦X⟧)^m * (τ' * ω)^(2*m+1) * (σ*ψ)^(m+1) * ψ^e := by
          rw [hτω, h]; ring
      _ = ((F : K⟦X⟧)^m * τ'^(2*m)) * τ' * ω^(2*m+1) * (σ*ψ)^(m+1) * ψ^e := by ring
      _ = _ := by rw [hmap']; simp only [map_pow]; ring
  have hn : ∀ k : ℕ, 1 ≤ k → k ≤ m + e → (k:K) ≠ 0 := by
    intro k hk1 hk2 h0
    rw [CharP.cast_eq_zero_iff K p] at h0
    exact absurd (Nat.le_of_dvd (by omega) h0) (by omega)
  rw [key, hE, coeff_mul_one_add_X_pow _ _ he, coeff_C_mul, lagrange_poly σ ψ h _ hn]

end MO491655

end

-- CMcert
section

/-!
# CM certificates for `f = X³ - (150+45s)X + (900+280s)`, `s² = 5`

The doc's cubic `X³ + aX + b` rescaled by `X ↦ X/(2s)` so that all certificates lie in `ℤ[s]`.
Polynomials here are in `t = 1/X` (`Ft = t³ f(1/t)`), except `fv` (in `X`, with parameter `v = 2u`).
Certificates generated by `unified/scripts/cm_t.py` (exact arithmetic, multipliers for `s² = 5`).
-/

open Polynomial

namespace MO491655

variable {K : Type*} [Field K] (s : K)

/-- Reversed cubic `t³ f(1/t)`. -/
noncomputable def Ft : K[X] := 1 - C (150 + 45*s) * X^2 + C (900 + 280*s) * X^3
noncomputable def kt : K[X] := 1 - C (15 + 5*s) * X + C (65 + 42*s) * X^2
noncomputable def nt : K[X] := 1 - C (30 + 10*s) * X + C (1200 + 450*s) * X^2
  - C (20250 + 10550*s) * X^3 + C (176125 + 89700*s) * X^4 - C (540000 + 279000*s) * X^5
noncomputable def dkt : K[X] := - C (15 + 5*s) + 2 * C (65 + 42*s) * X
noncomputable def dnt : K[X] := - C (30 + 10*s) + 2 * C (1200 + 450*s) * X
  - 3 * C (20250 + 10550*s) * X^2 + 4 * C (176125 + 89700*s) * X^3 - 5 * C (540000 + 279000*s) * X^4
noncomputable def dFt : K[X] := - 2 * C (150 + 45*s) * X + 3 * C (900 + 280*s) * X^2

lemma dkt_eq : derivative (kt s) = dkt s := by
  simp only [kt, dkt, derivative_add, derivative_sub, derivative_one, derivative_C_mul_X,
    derivative_C_mul_X_pow]; simp only [map_add, map_mul, map_ofNat, map_natCast, Nat.cast_ofNat]; ring
lemma dnt_eq : derivative (nt s) = dnt s := by
  simp only [nt, dnt, derivative_add, derivative_sub, derivative_one, derivative_C_mul_X,
    derivative_C_mul_X_pow]; simp only [map_add, map_mul, map_ofNat, map_natCast, Nat.cast_ofNat]; ring
lemma dFt_eq : derivative (Ft s) = dFt s := by
  simp only [Ft, dFt, derivative_add, derivative_sub, derivative_one,
    derivative_C_mul_X_pow]; simp only [map_add, map_mul, map_ofNat, map_natCast, Nat.cast_ofNat]; ring

variable {s}

lemma hS (hs : s^2 = 5) : (C s : K[X])^2 = 5 := by rw [← map_pow, hs]; exact map_ofNat C 5

/-- Map equation `f r'² = -5 f(r)`, `r = -n/(5k²)`, in the coordinate `t`, denominators cleared. -/
lemma map_cert (hs : s^2 = 5) :
    Ft s * (kt s^2 * nt s + X * (2 * kt s * dkt s * nt s - kt s^2 * dnt s))^2
      = kt s^2 * (nt s^3 - 25 * C (150 + 45*s) * X^2 * kt s^4 * nt s
          - 125 * C (900 + 280*s) * X^3 * kt s^6) := by
  simp only [Ft, kt, nt, dkt, dnt, map_add, map_mul, map_ofNat]
  set S : K[X] := C s
  linear_combination (338892819874560000*X^19*S^7 + 3562244376062400000*X^19*S^6 + 13304634801192000000*X^19*S^5 + 6359914129590000000*X^19*S^4 - 91951407566550000000*X^19*S^3 - 270129969969187500000*X^19*S^2 - 305570063747812500000*X^19*S - 126854267916796875000*X^19 - 322755066547200000*X^18*S^7 - 3717672190999200000*X^18*S^6 - 15523094186019000000*X^18*S^5 - 12004538260050000000*X^18*S^4 + 102070629596587500000*X^18*S^3 + 335861948091656250000*X^18*S^2 + 406990632138632812500*X^18*S + 179051799483984375000*X^18 + 134481277728000000*X^17*S^7 + 1725398994039840000*X^17*S^6 + 8131529518320600000*X^17*S^5 + 8866296901656000000*X^17*S^4 - 50752875307162500000*X^17*S^3 - 190506798647681250000*X^17*S^2 - 248788299728695312500*X^17*S - 116435943964687500000*X^17 - 32019351840000000*X^16*S^7 - 467452436761800000*X^16*S^6 - 2518147324439730000*X^16*S^5 - 3628610885636100000*X^16*S^4 + 14882433135743250000*X^16*S^3 + 65288647420183437500*X^16*S^2 + 92528312350770703125*X^16*S + 46255875477550781250*X^16 + 4764784500000000*X^15*S^7 + 81422864885880000*X^15*S^6 + 509913660045420000*X^15*S^5 + 937621868527275000*X^15*S^4 - 2858785550309500000*X^15*S^3 - 15101230431400781250*X^15*S^2 - 23396317523264843750*X^15*S - 12543808471570312500*X^15 - 453789000000000*X^14*S^7 - 9434956365450000*X^14*S^6 - 70289340686500500*X^14*S^5 - 161518805262805000*X^14*S^4 + 381918282748968750*X^14*S^3 + 2499178401583406250*X^14*S^2 + 4258734599967656250*X^14*S + 2456980064989453125*X^14 + 27011250000000*X^13*S^7 + 722872188750000*X^13*S^6 + 6617619468765500*X^13*S^5 + 18698444393779500*X^13*S^4 - 38127944309542500*X^13*S^3 - 307825343621193750*X^13*S^2 - 577465784709937500*X^13*S - 358886399927343750*X^13 - 918750000000*X^12*S^7 - 34703017187500*X^12*S^6 - 410163985318875*X^12*S^5 - 1385786046286250*X^12*S^4 + 3309205438151250*X^12*S^3 + 29366574049853125*X^12*S^2 + 59870302096218750*X^12*S + 39898426419296875*X^12 + 13671875000*X^11*S^7 + 888152343750*X^11*S^6 + 14822883671250*X^11*S^5 + 52691796366000*X^11*S^4 - 302056081501000*X^11*S^3 - 2298753302471250*X^11*S^2 - 4899242941525000*X^11*S - 3443620188281250*X^11 - 5105468750*X^10*S^6 - 172689900000*X^10*S^5 + 602322777100*X^10*S^4 + 27811866755400*X^10*S^3 + 159006423820250*X^10*S^2 + 333830399992500*X^10*S + 239391107309375*X^10 - 175781250*X^9*S^6 - 7059093750*X^9*S^5 - 175339714500*X^9*S^4 - 2066450994600*X^9*S^3 - 10070676224250*X^9*S^2 - 20410505718750*X^9*S - 14490998850000*X^9 + 217265625*X^8*S^5 + 8127326250*X^8*S^4 + 105294360450*X^8*S^3 + 548868068550*X^8*S^2 + 1163271979500*X^8*S + 847062851250*X^8 - 142537500*X^7*S^4 - 3248496500*X^7*S^3 - 22670189190*X^7*S^2 - 57977282350*X^7*S - 48496581000*X^7 + 250000*X^6*S^4 + 48806250*X^6*S^3 + 611597950*X^6*S^2 + 2216240850*X^6*S + 2406061375*X^6 - 150000*X^5*S^3 - 8618250*X^5*S^2 - 56022940*X^5*S - 88982550*X^5 + 33125*X^4*S^2 + 759375*X^4*S + 2141025*X^4 - 3250*X^3*S - 27810*X^3 + 125*X^2) * hS hs

/-- `r + X - c = f g' + f'g/2` (scaled by 5), `c = 6+2s`, `g = (8X-20s-60)/(5k)`, in `t`, cleared. -/
lemma g_cert (hs : s^2 = 5) :
    -2 * nt s + 10 * kt s^2 * (1 - C (6 + 2*s) * X)
      = Ft s * (8 - C (20*s + 60) * X) * kt s - X * dFt s * (8 - C (20*s + 60) * X) * kt s
        - 2 * X * Ft s * (- C (20*s + 60) * kt s - (8 - C (20*s + 60) * X) * dkt s) := by
  simp only [Ft, kt, nt, dkt, dFt, map_add, map_mul, map_ofNat]
  set S : K[X] := C s
  linear_combination (-17080*X^5*S - 185100*X^5 + 3900*X^4*S + 62000*X^4 - 500*X^3*S - 6960*X^3 + 350*X^2) * hS hs

/-- `-∂_v f = 2f(A + H') - H f'` (scaled by 60), with `f = fv s` in the variable `X`. -/
lemma v_cert (hs : s^2 = 5) :
    -60 * (-45 * X + 180 * C s)
      = 2 * (X^3 - C (150 + 45*s) * X + C (900 + 280*s))
          * ((-10 - 15 * C s + 2 * C s * X) + ((-20 - 30 * C s) - 8 * C s * X))
        - (400 * C s + 600 + (-20 - 30 * C s) * X - 4 * C s * X^2) * (3 * X^2 - C (150 + 45*s)) := by
  simp only [map_add, map_mul, map_ofNat]
  set S : K[X] := C s
  linear_combination (-360*X^2 + 660*X + 7200) * hS hs

end MO491655

end

-- CMseries
section

/-!
# CM relations for `K = [X^(p-1)] f^m`, `B = [X^(p-2)] f^m` (t-coordinate)

`σ = -5 k̃²/ñ` (so `τ = tσ = 1/r`), `ψ = σ⁻¹`. The substitution lemma gives `K = (-5)^m K` and
`[t^(m+1)] F^m ψ = (-5)^m B`; the `g`-certificate gives `[t^(m+1)] F^m ψ + B = (6+2s) K`.
-/

open PowerSeries

namespace MO491655

variable {K : Type*} [Field K] {s : K}


lemma cc_nt : constantCoeff (nt s : K⟦X⟧) = 1 := by
  rw [Polynomial.constantCoeff_coe]; simp [nt]
lemma cc_kt : constantCoeff (kt s : K⟦X⟧) = 1 := by
  rw [Polynomial.constantCoeff_coe]; simp [kt]

/-- `ν = ñ⁻¹`, `κ = k̃⁻¹`. -/
noncomputable def νs (s : K) : K⟦X⟧ := (nt s : K⟦X⟧)⁻¹
noncomputable def κs (s : K) : K⟦X⟧ := (kt s : K⟦X⟧)⁻¹
noncomputable def σs (s : K) : K⟦X⟧ := C (-5) * (kt s : K⟦X⟧)^2 * νs s
noncomputable def ψs (s : K) : K⟦X⟧ := -C (5⁻¹) * (nt s : K⟦X⟧) * κs s^2

lemma hν (s : K) : (nt s : K⟦X⟧) * νs s = 1 := PowerSeries.mul_inv_cancel _ (by rw [cc_nt]; exact one_ne_zero)
lemma hκ (s : K) : (kt s : K⟦X⟧) * κs s = 1 := PowerSeries.mul_inv_cancel _ (by rw [cc_kt]; exact one_ne_zero)

lemma hσψ (h5 : (5:K) ≠ 0) : σs s * ψs s = 1 := by
  have h5' : (5 : K⟦X⟧) * C (5⁻¹) = 1 := by
    rw [show (5 : K⟦X⟧) = C 5 from (map_ofNat C 5).symm, ← map_mul, mul_inv_cancel₀ h5, map_one]
  simp only [σs, ψs, map_neg, show (C (5:K) : K⟦X⟧) = 5 from map_ofNat C 5]
  linear_combination (5 * C (5⁻¹) * (nt s * νs s) * (kt s * κs s + 1)) * hκ s
    + 5 * C (5⁻¹) * hν s + h5'

lemma hmap (hs : s^2 = 5) :
    (Ft s : K⟦X⟧) * (PowerSeries.derivative K) (X * σs s)^2 = C (-5) * σs s * Polynomial.aeval (X * σs s) (Ft s) := by
  have hP := congrArg (Polynomial.coeToPowerSeries.ringHom : Polynomial K →+* K⟦X⟧) (map_cert hs)
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_C, Polynomial.coe_X] at hP
  have hDν : (PowerSeries.derivative K) (νs s) = -(νs s^2 * (PowerSeries.derivative K) (nt s)) := D_inv _ _ (hν s)
  have hA : Polynomial.aeval (X * σs s) (Ft s)
      = 1 - (150 + 45 * C s) * (X * σs s)^2 + (900 + 280 * C s) * (X * σs s)^3 := by
    simp only [Ft, map_add, map_sub, map_mul, map_pow, map_one, Polynomial.aeval_X, Polynomial.aeval_C,
      PowerSeries.algebraMap_eq, map_ofNat]
  have hD5 : (PowerSeries.derivative K) (5 : K⟦X⟧) = 0 := by rw [← map_ofNat C 5]; exact derivative_C
  rw [hA, D_X_mul]
  simp only [σs, hD5, Derivation.leibniz, Derivation.leibniz_pow, hDν, derivative_coe, dkt_eq, dnt_eq,
    derivative_C, smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, map_neg, Nat.cast_ofNat,
    show (C (5:K) : K⟦X⟧) = 5 from map_ofNat C 5, show 2 - 1 = 1 from rfl, pow_one]
  set k := (kt s : K⟦X⟧); set n := (nt s : K⟦X⟧); set dk := (dkt s : K⟦X⟧)
  set dn := (dnt s : K⟦X⟧); set ν := νs s; set F := (Ft s : K⟦X⟧); set S := (C s : K⟦X⟧)
  have hn : n * ν = 1 := hν s
  linear_combination
    (F * ((-5 * k^2 * ν + X * (-5 * k^2 * -(ν^2 * dn) + ν * (-5 * (2 * (k * dk)))))
      - 5 * ν^2 * (k^2 * n + X * (2 * k * dk * n - k^2 * dn))) * 5 * ν * (k^2 + 2 * X * k * dk)
     + 25 * k^2 * (ν * (n^2 * ν^2 + n * ν + 1) - 25 * (150 + 45 * S) * X^2 * k^4 * ν^3)) * hn
    + 25 * ν^4 * hP

omit [Field K] in
lemma D_ofNat' {K : Type*} [Field K] (n : ℕ) [n.AtLeastTwo] :
    PowerSeries.derivative K (no_index (OfNat.ofNat n : K⟦X⟧)) = 0 := by
  rw [← map_ofNat C n]; exact derivative_C

section CharP
variable {p m : ℕ} [Fact p.Prime] [CharP K p]

/-- Substitution lemma applied: `K = (-5)^m K`, `[t^(m+1)] F^m ψ = (-5)^m B`. -/
theorem cm_subst_KB (hm : 2*m+1 = p) (hs : s^2 = 5) (h5 : (5:K) ≠ 0) :
    (Ft s ^ m).coeff m = (-5)^m * (Ft s ^ m).coeff m ∧
    coeff (m+1) ((Ft s : K⟦X⟧)^m * ψs s) = (-5)^m * (Ft s ^ m).coeff (m+1) := by
  have h1 := cm_subst hm (σs s) (ψs s) (hσψ h5) (Ft s) (-5) (hmap hs) 0 (show m + 0 < p by omega)
  have h2 := cm_subst hm (σs s) (ψs s) (hσψ h5) (Ft s) (-5) (hmap hs) 1 (show m + 1 < p by have := (Fact.out : p.Prime).two_le; omega)
  rw [pow_zero, mul_one, ← Polynomial.coe_pow, Polynomial.coeff_coe] at h1
  rw [pow_one] at h2
  exact ⟨by simpa using h1, h2⟩

/-- The `g`-certificate as a power-series identity. -/
lemma g_series (hm : 2*m+1 = p) (hs : s^2 = 5) (h5 : (5:K) ≠ 0) :
    2 * (Ft s : K⟦X⟧)^m * (5 * ψs s + 5 - 5 * C (6 + 2*s) * X)
      = C (6 * (m:K) + 4) * ((Ft s : K⟦X⟧)^(m+1) * (8 - C (20*s+60) * X) * κs s)
        - 2 * X * (PowerSeries.derivative K) ((Ft s : K⟦X⟧)^(m+1) * (8 - C (20*s+60) * X) * κs s) := by
  have hG := congrArg (Polynomial.coeToPowerSeries.ringHom : Polynomial K →+* K⟦X⟧) (g_cert hs)
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X] at hG
  have hDκ : (PowerSeries.derivative K) (κs s) = -(κs s^2 * (PowerSeries.derivative K) (kt s)) := D_inv _ _ (hκ s)
  have h5' : (5 : K⟦X⟧) * C (5⁻¹) = 1 := by
    rw [show (5 : K⟦X⟧) = C 5 from (map_ofNat C 5).symm, ← map_mul, mul_inv_cancel₀ h5, map_one]
  have hcast : (2 * (C (m:K)) + 1 : K⟦X⟧) = 0 := by
    have : ((2*m+1 : ℕ) : K) = 0 := by rw [hm]; exact CharP.cast_eq_zero K p
    push_cast at this
    rw [show (2 * C (m:K) + 1 : K⟦X⟧) = C (2 * (m:K) + 1) by simp [map_ofNat], this, map_zero]
  have hDX : (PowerSeries.derivative K) (X : K⟦X⟧) = 1 := by simp
  simp only [Derivation.leibniz, Derivation.leibniz_pow, hDκ, derivative_coe, dkt_eq, dFt_eq,
    derivative_C, smul_eq_mul, nsmul_eq_mul, map_sub, hDX, D_ofNat', mul_zero, zero_add,
    add_zero, show m + 1 - 1 = m by omega, ψs, map_add, map_mul, map_natCast, map_ofNat]
  set k := (kt s : K⟦X⟧); set dk := (dkt s : K⟦X⟧); set n := (nt s : K⟦X⟧); set κ := κs s
  set F := (Ft s : K⟦X⟧); set dF := (dFt s : K⟦X⟧); set S := (C s : K⟦X⟧); set M := (C (m:K) : K⟦X⟧)
  have hk : k * κ = 1 := hκ s
  have hMc : ((m : K⟦X⟧)) = M := by simp [M]
  simp only [Nat.cast_add, Nat.cast_one, hMc]
  set L := (8 - (20 * S + 60) * X : K⟦X⟧)
  linear_combination (F^m * κ^2) * hG
    + (-10 * F^m * (1 - (6 + 2*S) * X) * (κ * k + 1) + F^m * κ * (F*L - X*dF*L + 2*X*F*(20*S+60))) * hk
    - 2 * F^m * n * κ^2 * h5'
    - F^m * (3 * F * L * κ - X * dF * L * κ) * hcast

/-- **CM relations.** With `K₀ = [t^m] F^m = [X^(p-1)] f^m`, `B₀ = [t^(m+1)] F^m = [X^(p-2)] f^m`:
`K₀ = (-5)^m K₀` and `(-5)^m B₀ + B₀ = (6+2s) K₀`. -/
theorem cm_relations (hm : 2*m+1 = p) (hs : s^2 = 5) (h2 : (2:K) ≠ 0) (h5 : (5:K) ≠ 0) :
    (Ft s ^ m).coeff m = (-5)^m * (Ft s ^ m).coeff m ∧
    (-5)^m * (Ft s ^ m).coeff (m+1) + (Ft s ^ m).coeff (m+1) = (6 + 2*s) * (Ft s ^ m).coeff m := by
  obtain ⟨h1, h2'⟩ := cm_subst_KB hm hs h5
  refine ⟨h1, ?_⟩
  have hg := congrArg (coeff (m+1)) (g_series hm hs h5)
  set F := (Ft s : K⟦X⟧); set Ψ := F^(m+1) * (8 - C (20*s+60) * X) * κs s
  have hL : 2 * F^m * (5 * ψs s + 5 - 5 * C (6 + 2*s) * X)
      = C 10 * (F^m * ψs s) + C 10 * F^m - C (10 * (6 + 2*s)) * (X * F^m) := by
    simp only [map_mul, map_ofNat]; ring
  have hR : C (6 * (m:K) + 4) * Ψ - 2 * X * (PowerSeries.derivative K) Ψ = C (6 * (m:K) + 4) * Ψ - C 2 * (X * (PowerSeries.derivative K) Ψ) := by
    simp only [map_ofNat]; ring
  rw [hL, hR] at hg
  simp only [map_add, map_sub, add_mul, coeff_C_mul, coeff_succ_X_mul, coeff_derivative] at hg
  rw [h2'] at hg
  have hcast : (2 * (m:K) + 1) = 0 := by
    have : ((2*m+1 : ℕ) : K) = 0 := by rw [hm]; exact CharP.cast_eq_zero K p
    push_cast at this; exact this
  rw [← Polynomial.coe_pow, Polynomial.coeff_coe, Polynomial.coeff_coe] at hg
  push_cast at hg
  have h10 : (10 : K) ≠ 0 := by
    rw [show (10:K) = 2 * 5 by norm_num]; exact mul_ne_zero h2 h5
  apply mul_left_cancel₀ h10
  linear_combination hg + 2 * coeff (m+1) Ψ * hcast

end CharP

end MO491655

end

-- CMfinal
section

/-!
# CM conclusion in terms of `Cm`

`K̂(v) = [X^(p-1)] fv^m` with `fv = X³ - 15(3v+10)X + 20s(9v+14)` equals `Cm m (12s) (45(2-v))` by the
shift `X ↦ X + 4s` (coefficient `p-1` is shift-invariant in degree `≤ 2p-2`). At `v = s` the CM relations
and the `v`-certificate give `20 q q' = -3 s q²` for `q(v) = Cm m 1 ((2-v)/16)` at `v = s`.
-/

open Polynomial Finset

namespace MO491655

section Shift
variable {A : Type*} [CommRing A] {p : ℕ} [hp : Fact p.Prime] [CharP A p]

/-- `[X^(p-1)]` is invariant under `X ↦ X + c` in degree `≤ 2p-2`. -/
lemma coeff_comp_shift (P : A[X]) (hP : P.natDegree ≤ 2*p - 2) (c : A) :
    (P.comp (X + C c)).coeff (p-1) = P.coeff (p-1) := by
  have hp2 := hp.out.two_le
  rw [comp_eq_sum_left, Polynomial.sum_over_range' _ (by simp) (2*p-1) (by omega), finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_add_C_pow]
  rw [Finset.sum_eq_single (p-1)]
  · simp
  · intro i hi hne
    simp only [mem_range] at hi
    rcases lt_or_gt_of_ne hne with h | h
    · rw [Nat.choose_eq_zero_of_lt h]; simp
    · have hdvd : p ∣ i.choose (p-1) := by
        have := hp.out.dvd_choose_add (a := p-1) (b := i-(p-1)) (by omega) (by omega) (by omega)
        rwa [show p - 1 + (i - (p-1)) = i by omega] at this
      rw [(CharP.cast_eq_zero_iff A p _).2 hdvd]; simp
  · intro h; simp only [mem_range, not_lt] at h; omega

end Shift

section Family
variable {A : Type*} [CommRing A]

/-- The CM family in the coordinate `v = 2u` (rescaled by `X ↦ X/(2s)`). -/
noncomputable def fv (s v : A) : A[X] := X^3 - C (15*(3*v+10)) * X + C (20*s*(9*v+14))

lemma fv_shift {s : A} (hs : s^2 = 5) (v : A) :
    (fv s v).comp (X + C (4*s)) = X * (C 1 * X^2 + C (12*s) * X + C (45*(2-v))) := by
  have hS : (C s : A[X])^2 = 5 := by rw [← map_pow, hs]; exact map_ofNat C 5
  simp only [fv, sub_comp, add_comp, mul_comp, pow_comp, X_comp, C_comp]
  simp only [map_mul, map_add, map_sub, map_ofNat, map_one]
  linear_combination (48 * X + 64 * C s) * hS

lemma fv_natDegree (s v : A) : (fv s v).natDegree ≤ 3 := by
  unfold fv; compute_degree!

variable {p m : ℕ} [Fact p.Prime] [CharP A p]

theorem Khat_eq (hm : 2*m+1 = p) {s : A} (hs : s^2 = 5) (v : A) :
    ((fv s v)^m).coeff (2*m) = Cm m (12*s) (45*(2-v)) := by
  have hdeg : ((fv s v)^m).natDegree ≤ 2*p - 2 :=
    (natDegree_pow_le).trans (by
      have := Nat.mul_le_mul_left m (fv_natDegree s v); omega)
  rw [show 2*m = p - 1 by omega, ← coeff_comp_shift _ hdeg (4*s), pow_comp, fv_shift hs, mul_pow,
    show p - 1 = m + m by omega, coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel, Cm_eq_coeff]

end Family

section Field
variable {K : Type*} [Field K] {s : K}

noncomputable def fhat (s : K) : K[X] := X^3 - C (150 + 45*s) * X + C (900 + 280*s)

lemma fv_self (hs : s^2 = 5) : fv s s = fhat s := by
  unfold fv fhat
  rw [show 15*(3*s+10) = 150 + 45*s by ring, show 20*s*(9*s+14) = 900 + 280*s by linear_combination 180*hs]

lemma fhat_natDegree (s : K) : (fhat s).natDegree ≤ 3 := by unfold fhat; compute_degree!

lemma Ft_reflect (s : K) : Ft s = reflect 3 (fhat s) := by
  have h : fhat s = X^3 + C (-(150 + 45*s)) * X^1 + C (900 + 280*s) := by
    unfold fhat; rw [map_neg, pow_one]; ring
  rw [h, reflect_add, reflect_add, reflect_monomial, reflect_C_mul, reflect_monomial, reflect_C,
    revAt_le (by norm_num), revAt_le (by norm_num), Ft, map_neg]
  norm_num; ring

lemma reflect_pow3 (f : K[X]) (hf : f.natDegree ≤ 3) (k : ℕ) :
    reflect (3*k) (f^k) = (reflect 3 f)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, show 3*(k+1) = 3*k + 3 by ring,
      reflect_mul _ _ ((natDegree_pow_le).trans (by have := Nat.mul_le_mul_left k hf; omega)) hf, ih,
      pow_succ]

lemma Ft_pow_coeff (s : K) (m j : ℕ) (hj : j ≤ 3*m) :
    (Ft s ^ m).coeff j = (fhat s ^ m).coeff (3*m - j) := by
  rw [Ft_reflect, ← reflect_pow3 _ (fhat_natDegree s), coeff_reflect, revAt_le hj]

lemma fhat_derivative (s : K) : derivative (fhat s) = 3 * X^2 - C (150 + 45*s) := by
  unfold fhat
  simp only [derivative_add, derivative_sub, derivative_X_pow, derivative_C_mul_X, derivative_C]
  simp only [map_natCast, Nat.cast_ofNat, map_ofNat]; ring

variable {p m : ℕ} [Fact p.Prime] [CharP K p]

/-- `v`-derivative certificate: `60 K̂' = (-10-15s) K̂ + 2s B̂`. -/
theorem dK_cert (hm : 2*m+1 = p) (hs : s^2 = 5) (hm1 : 1 ≤ m) :
    60 * (C (m:K) * fhat s ^ (m-1) * (-45 * X + 180 * C s)).coeff (2*m)
      = (-10 - 15*s) * (fhat s ^ m).coeff (2*m) + 2*s * (fhat s ^ m).coeff (2*m-1) := by
  have hv := v_cert hs
  set f := fhat s
  set H : K[X] := 400 * C s + 600 + (-20 - 30 * C s) * X - 4 * C s * X^2
  have hcast : (2 * (m:K) + 1) = 0 := by
    have : ((2*m+1 : ℕ) : K) = 0 := by rw [hm]; exact CharP.cast_eq_zero K p
    push_cast at this; exact this
  have hcastC : (2 * C (m:K) + 1 : K[X]) = 0 := by
    rw [show (2 * C (m:K) + 1 : K[X]) = C (2 * (m:K) + 1) by simp [map_ofNat], hcast, map_zero]
  have hdH : derivative H = (-20 - 30 * C s) - 8 * C s * X := by
    simp only [H, derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_X,
      derivative_X_pow, derivative_ofNat, derivative_neg, neg_zero]
    simp only [map_natCast, Nat.cast_ofNat, map_ofNat]; ring
  have hf : (X^3 - C (150 + 45*s) * X + C (900 + 280*s) : K[X]) = f := rfl
  rw [hf, ← fhat_derivative, ← hdH] at hv
  have hfm : f^m = f^(m-1) * f := by rw [← pow_succ, Nat.sub_add_cancel hm1]
  have key : C 60 * (C (m:K) * f^(m-1) * (-45 * X + 180 * C s))
      = C (-10 - 15*s) * f^m + C (2*s) * (f^m * X) + derivative (f^m * H)
        - (2 * C (m:K) + 1) * (f^m * ((-10 - 15 * C s + 2 * C s * X) + derivative H)) := by
    rw [derivative_mul, derivative_pow, hfm]
    simp only [map_sub, map_mul, map_neg, map_ofNat]
    linear_combination (-(C (m:K)) * f^(m-1)) * hv
  rw [hcastC, zero_mul, sub_zero] at key
  have hk := congrArg (fun q => q.coeff (2*m)) key
  simp only [coeff_add, coeff_C_mul, coeff_derivative] at hk
  rw [show (2*m : ℕ) = (2*m-1) + 1 by omega, coeff_mul_X, ← show (2*m : ℕ) = (2*m-1) + 1 by omega] at hk
  have hz : ((2*m : ℕ) : K) + 1 = 0 := by push_cast; exact hcast
  rw [hz, mul_zero, add_zero] at hk
  rw [← hk]

end Field

lemma pow_add_sqzero {R : Type*} [CommRing R] (a b e : R) (he : e * e = 0) (n : ℕ) :
    (a + e * b)^(n+1) = a^(n+1) + (n+1) * e * b * a^n := by
  induction n with
  | zero => ring
  | succ n ih =>
    rw [pow_succ, ih]; push_cast
    linear_combination (n+1) * b^2 * a^n * he

section Dual
open TrivSqZeroExt
variable {K : Type*} [Field K] {s : K}


lemma fv_dual (hs : s^2 = 5) :
    fv (inl s : TrivSqZeroExt K K) (inl s + inr 1)
      = (fhat s).map (inlHom K K : K →+* TrivSqZeroExt K K) + C (inr 1) * ((-45 * X + 180 * C s : K[X]).map (inlHom K K : K →+* TrivSqZeroExt K K)) := by
  have hS : (C (inl s : TrivSqZeroExt K K))^2 = 5 := by
    rw [← map_pow, show (inl s : TrivSqZeroExt K K)^2 = 5 by rw [inl_pow, hs]; rfl]
    exact map_ofNat C 5
  have hι : ∀ a : K, (inlHom K K : K →+* TrivSqZeroExt K K) a = inl a := fun _ => rfl
  unfold fv fhat
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X,
    map_C, Polynomial.map_ofNat, Polynomial.map_neg, hι, map_add, map_mul, map_sub, map_ofNat]
  linear_combination 180 * hS

variable {p m : ℕ} [Fact p.Prime] [CharP K p]

/-- The dual-number value of `K̂` at `v = s + ε` has `snd` = the explicit `v`-derivative. -/
lemma dK_dual (hs : s^2 = 5) (hm1 : 1 ≤ m) :
    (((fv (inl s : TrivSqZeroExt K K) (inl s + inr 1))^m).coeff (2*m)).snd
      = (C (m:K) * fhat s ^ (m-1) * (-45 * X + 180 * C s)).coeff (2*m) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m-1, by omega⟩
  have he : (C (inr 1 : TrivSqZeroExt K K)) * C (inr 1) = 0 := by rw [← map_mul, inr_mul_inr]; simp
  rw [fv_dual hs, pow_add_sqzero _ _ _ he, Nat.add_sub_cancel, ← Polynomial.map_pow, ← Polynomial.map_pow,
    show ∀ (A B : (TrivSqZeroExt K K)[X]), ((n:(TrivSqZeroExt K K)[X]) + 1) * C (inr 1) * A * B
      = C (inr 1) * (C ((n+1 : ℕ) : TrivSqZeroExt K K) * (A * B)) by intros; simp; ring,
    ← Polynomial.map_mul, show (C ((n+1 : ℕ) : TrivSqZeroExt K K)) = (C ((n+1:ℕ):K)).map (inlHom K K : K →+* TrivSqZeroExt K K) by simp,
    ← Polynomial.map_mul, coeff_add, coeff_C_mul, coeff_map, coeff_map]
  simp; ring

end Dual

section Final
open TrivSqZeroExt
variable {K : Type*} [Field K] {s : K} {p m : ℕ} [Fact p.Prime] [CharP K p]

instance charP_tsze : CharP (TrivSqZeroExt K K) p :=
  charP_of_injective_algebraMap (R := K) (A := TrivSqZeroExt K K) (inl_injective) p

/-- `Cm m (12s) (45(2-v)) = (12s)^m Cm m 1 ((2-v)/16)` over any ring with `s² = 5`, `16 c = 1`. -/
lemma Cm_rescale {A : Type*} [CommRing A] {s c : A} (hs : s^2 = 5) (hc : 16 * c = 1) (v : A) :
    Cm m (12*s) (45*(2-v)) = (12*s)^m * Cm m 1 (c * (2-v)) := by
  rw [← Cm_smul, mul_one]; congr 1
  linear_combination (-(45:A)*(2-v)) * hc - 144 * c * (2-v) * hs

/-- **CM conclusion.** `q = Cm m 1 ((2-s)/16)`, `q'` its derivative in `v` at `v = s` (dual numbers):
`20 q q' = -3 s q²`, at every prime `p = 2m+1 > 5` with `s² = 5`. -/
theorem cm_final (hm : 2*m+1 = p) (hs : s^2 = 5) (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) (h5 : (5:K) ≠ 0) :
    20 * Cm m (1:K) (16⁻¹ * (2 - s))
        * (Cm m (1 : TrivSqZeroExt K K) (inl 16⁻¹ * (2 - (inl s + inr 1)))).snd
      = -3 * s * Cm m (1:K) (16⁻¹ * (2 - s))^2 := by
  have hm1 : 1 ≤ m := by have := (Fact.out : p.Prime).two_le; omega
  have h16 : (16:K) * 16⁻¹ = 1 := mul_inv_cancel₀ (by
    rw [show (16:K) = 2^4 by norm_num]; exact pow_ne_zero _ h2)
  set q := Cm m (1:K) (16⁻¹ * (2 - s))
  set dq := (Cm m (1 : TrivSqZeroExt K K) (inl 16⁻¹ * (2 - (inl s + inr 1)))).snd
  set Kh := (fhat s ^ m).coeff (2*m)
  set Bh := (fhat s ^ m).coeff (2*m-1)
  set dK := (C (m:K) * fhat s ^ (m-1) * (-45 * X + 180 * C s)).coeff (2*m)
  -- K̂ = (12s)^m q
  have hK : Kh = (12*s)^m * q := by
    rw [← Cm_rescale hs h16 s, ← Khat_eq hm hs s, fv_self hs]
  -- K̂' = (12s)^m q'
  have hdK : dK = (12*s)^m * dq := by
    have hs' : (inl s : TrivSqZeroExt K K)^2 = 5 := by rw [inl_pow, hs]; rfl
    have hc : (16 : TrivSqZeroExt K K) * inl 16⁻¹ = 1 := by
      rw [show (16 : TrivSqZeroExt K K) = inl 16 from rfl, ← inl_mul, h16]; rfl
    have := Khat_eq (A := TrivSqZeroExt K K) hm hs' (inl s + inr 1)
    rw [Cm_rescale hs' hc, show (12 * inl s : TrivSqZeroExt K K) = inl (12 * s) by rw [inl_mul]; rfl,
      inl_pow] at this
    rw [show dK = _ from (dK_dual hs hm1).symm, this, snd_mul]
    simp only [fst_inl, snd_inl, smul_zero, add_zero, smul_eq_mul]; rfl
  -- CM relations
  obtain ⟨hr1, hr2⟩ := cm_relations hm hs h2 h5
  rw [Ft_pow_coeff s m m (by omega), show 3*m - m = 2*m by omega] at hr1 hr2
  rw [Ft_pow_coeff s m (m+1) (by omega), show 3*m - (m+1) = 2*m-1 by omega] at hr2
  have hd := dK_cert hm hs hm1
  have key : 20 * Kh * dK = -3 * s * Kh^2 := by
    by_cases h1 : (-5:K)^m = 1
    · rw [h1] at hr2
      have h60 : 3 * (20 * dK + 3 * s * Kh) = 0 := by
        linear_combination hd + s * hr2 + 2 * Kh * hs
      have := (mul_eq_zero.1 h60).resolve_left h3
      linear_combination Kh * this
    · have hK0 : Kh = 0 := by
        have : (1 - (-5:K)^m) * Kh = 0 := by linear_combination hr1
        exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm h1))
      rw [hK0]; ring
  rw [hK, hdK] at key
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs; exact h5 hs.symm
  have h12 : (12:K) * s ≠ 0 := mul_ne_zero (by
    rw [show (12:K) = 2*2*3 by norm_num]; exact mul_ne_zero (mul_ne_zero h2 h2) h3) hs0
  have hpow : ((12:K)*s)^m * ((12:K)*s)^m ≠ 0 := mul_ne_zero (pow_ne_zero _ h12) (pow_ne_zero _ h12)
  apply mul_left_cancel₀ hpow
  linear_combination key

end Final

end MO491655

end

-- FibreCM
section

/-!
# Closing the fibre identity: CM relation ⇒ `Σ (20j+3) w_j (-1/4)^j = 0` ⇒ `5 D_F = -H`
-/

open Polynomial Finset TrivSqZeroExt

namespace MO491655

section Dual
variable {K : Type*} [Field K]

/-- Values and first derivative through dual numbers. -/
lemma aeval_dual (P : K[X]) (x e : K) :
    (aeval (inl x + inr e : TrivSqZeroExt K K) P).snd = e * (derivative P).eval x := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, snd_add, hP, hQ, derivative_add, eval_add]; ring
  | monomial n a =>
    simp only [aeval_monomial, derivative_monomial, eval_monomial, snd_mul, snd_pow, fst_pow,
      algebraMap_eq_inl, fst_inl, snd_inl, fst_add, snd_add, fst_inr, snd_inr, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, zero_add, add_zero, mul_zero, nsmul_eq_mul]
    rcases n with _ | n
    · simp
    · simp; ring

variable {R : Type*} [CommRing R] [Algebra K R]

/-- `Cm m 1 B = A(4B)`. -/
lemma Cm_eq_Apol (m : ℕ) (h4 : (4:K) ≠ 0) (B : R) : Cm m (1:R) B = aeval (4*B) (Apol K m) := by
  rw [Cm, Apol, map_sum]
  rw [sum_extend _ (N' := m+1) (by omega) (fun j hj => by
    rw [Nat.choose_eq_zero_of_lt (by omega : m < 2*j)]; simp)]
  apply sum_congr rfl; intro j hj
  rw [map_mul, aeval_C, map_pow, aeval_X, aS, one_pow, mul_one, mul_pow]
  have : algebraMap K R (4⁻¹) * 4 = 1 := by
    rw [show (4:R) = algebraMap K R 4 from (map_ofNat _ 4).symm, ← map_mul, inv_mul_cancel₀ h4, map_one]
  have hj' : (algebraMap K R 4⁻¹)^j * 4^j = 1 := by rw [← mul_pow, this, one_pow]
  simp only [map_mul, map_pow, map_natCast]
  linear_combination (-((m.choose (2*j) : R) * (Nat.centralBinom j : R) * B^j)) * hj'

end Dual

section CharP
variable {K : Type*} [Field K] {s : K} {p m : ℕ} [Fact p.Prime] [CharP K p]

lemma W_weighted (z : K) :
    ∑ j ∈ range (m+1), (20*(j:K)+3) * ((m.choose j : K)^2 * m.choose (2*j)) * z^j
      = 20 * z * (derivative (Wpol K m)).eval z + 3 * (Wpol K m).eval z := by
  rw [Wpol, derivative_sum, eval_finsetSum, eval_finsetSum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro j hj
  rw [derivative_C_mul_X_pow, eval_C_mul, eval_C_mul, eval_X_pow, eval_X_pow, wS]
  rcases j with _ | j
  · simp
  · simp only [Nat.add_one_sub_one, pow_succ]; push_cast; ring

/-- **CM ⇒ W**: `Σ_j (20j+3) w_j (-1/4)^j = 0` for `p = 2m+1 > 5`, `s² = 5`. -/
theorem W_cm (hm : 2*m+1 = p) (hs : s^2 = 5) (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) (h5 : (5:K) ≠ 0) :
    ∑ j ∈ range (m+1), (20*(j:K)+3) * ((m.choose j : K)^2 * m.choose (2*j)) * (-4:K)⁻¹^j = 0 := by
  have h4 : (4:K) ≠ 0 := by rw [show (4:K) = 2*2 by norm_num]; exact mul_ne_zero h2 h2
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs; exact h5 hs.symm
  have h16 : (16:K) ≠ 0 := by rw [show (16:K) = 4*4 by norm_num]; exact mul_ne_zero h4 h4
  set x0 : K := (2 - s) / 4
  have hcm := cm_final (K := K) (s := s) hm hs h2 h3 h5
  have hq : Cm m (1:K) (16⁻¹ * (2 - s)) = (Apol K m).eval x0 := by
    rw [Cm_eq_Apol m h4, coe_aeval_eq_eval]; congr 1; simp only [x0]; field_simp; ring
  have hdq : (Cm m (1 : TrivSqZeroExt K K) (inl 16⁻¹ * (2 - (inl s + inr 1)))).snd
      = -4⁻¹ * (derivative (Apol K m)).eval x0 := by
    rw [Cm_eq_Apol m h4, show (4 * (inl 16⁻¹ * (2 - (inl s + inr 1))) : TrivSqZeroExt K K)
        = inl x0 + inr (-4⁻¹) by
      ext
      · simp [x0]; field_simp; ring
      · simp; field_simp; norm_num]
    rw [aeval_dual]
  rw [hq, hdq] at hcm
  have hL := legendre_sq (K := K) hm h2
  have e2 := congrArg (eval x0) hL
  have e1 := congrArg (fun P => eval x0 (derivative P)) hL
  simp only [derivative_comp, derivative_pow, eval_mul, eval_pow, eval_comp] at e1 e2
  simp only [derivative_sub, derivative_mul, derivative_X, derivative_X_pow, derivative_ofNat, eval_sub,
    eval_mul, eval_add, eval_X, eval_pow, eval_ofNat, eval_C, eval_natCast, zero_mul, zero_add] at e1 e2
  have hz : 4 * x0 - 4 * x0^2 = (-4:K)⁻¹ := by
    simp only [x0]; field_simp; linear_combination (-1:K) * hs
  rw [hz] at e1 e2
  have hx0 : 4 * eval x0 (1:K[X]) - 4 * (((2:ℕ):K) * x0 ^ (2-1)) = 2 * s := by
    have hi : (4:K) * 4⁻¹ = 1 := mul_inv_cancel₀ h4
    simp only [x0, eval_one, Nat.cast_ofNat, show (2:ℕ) - 1 = 1 from rfl, pow_one, div_eq_mul_inv]
    linear_combination (2*s - 4) * hi
  rw [hx0] at e1
  simp only [show (2:ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat] at e1
  rw [W_weighted]
  apply mul_left_cancel₀ hs0
  rw [← neg_inv] at e1 e2 ⊢
  linear_combination (10 * 4⁻¹ : K) * e1 + hcm - 3 * s * e2

end CharP

end MO491655

namespace MO491655

section Assembly
variable {p m : ℕ} [hp : Fact p.Prime]

/-- `8(5 D_F + H) = 16^m (-1)^m Σ_j (20j+3) w_j (-1/4)^j` in any field of characteristic `p`. -/
lemma fibre_eq_W {K : Type*} [Field K] [CharP K p] (hm : 2*m+1 = p) :
    8 * (5 * DF K m + Hv K m) = 16^m * ((-1)^m
      * ∑ j ∈ range (m+1), (20*(j:K)+3) * ((m.choose j : K)^2 * m.choose (2*j)) * (-4:K)⁻¹^j) := by
  rw [← franel_to_W (K := K) hm, show (8:K) * (5 * DF K m + Hv K m) = 4 * (2 * (5 * DF K m + Hv K m)) by ring,
    fibre_dsum, dsum_to_franel (K := K) hm]; ring

/-- **Fibre identity** `5 D_F = -H` over `ZMod p`, every odd prime `p ≠ 5`. -/
theorem fibre_identity (hm : 2*m+1 = p) (hp5 : p ≠ 5) : 5 * DF (ZMod p) m = - Hv (ZMod p) m := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    have := cast_ne (p := p) (k := 2) (by have := hp.out.two_le; omega) (by norm_num); simpa using this
  have h8 : (8 : ZMod p) ≠ 0 := by
    rw [show (8 : ZMod p) = 2*2*2 by norm_num]; exact mul_ne_zero (mul_ne_zero h2 h2) h2
  rw [← sub_eq_zero, sub_neg_eq_add]
  apply (mul_eq_zero.1 _).resolve_left h8
  rw [fibre_eq_W hm]
  by_cases hp3 : p = 3
  · subst hp3
    have : m = 1 := by omega
    subst this; simp [sum_range_succ]; exact Or.inr rfl
  have h3 : (3 : ZMod p) ≠ 0 := by
    have := cast_ne (p := p) (k := 3) (by have := hp.out.two_le; omega) (by norm_num); simpa using this
  have h5 : (5 : ZMod p) ≠ 0 := by
    have := cast_ne (p := p) (k := 5) (by have := hp.out.two_le; omega) (by norm_num); simpa using this
  let K := AlgebraicClosure (ZMod p)
  let f := algebraMap (ZMod p) K
  have hf : Function.Injective f := f.injective
  haveI : CharP K p := charP_of_injective_algebraMap hf p
  have hK : ∀ n : ℕ, (n : ZMod p) ≠ 0 → (n : K) ≠ 0 := fun n hn => by
    rw [← map_natCast f]; exact (map_ne_zero_iff f hf).2 hn
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (5:K) (by norm_num : 0 < 2)
  have hW := W_cm (K := K) (s := s) hm hs (by simpa using hK 2 (by simpa using h2))
    (by simpa using hK 3 (by simpa using h3)) (by simpa using hK 5 (by simpa using h5))
  have hmap : f (∑ j ∈ range (m+1), (20*(j:ZMod p)+3) * ((m.choose j : ZMod p)^2 * m.choose (2*j))
      * (-4:ZMod p)⁻¹^j) = 0 := by
    rw [← hW]; simp [f, map_sum, map_inv₀, map_ofNat]
  rw [(map_eq_zero_iff f hf).1 hmap]; ring

end Assembly

end MO491655

end

-- Section
section

/-!
# The section identity `100 D_S = 19 H`

`R(a, a², 0) = Σ_n c_n a^(m-n)`, `V(x) = Σ c_n x^n`; telescoping gives the third-order operator
`L V = 0`; the symmetric-square invariant `I` is constant, `I(0) = 0` via the Legendre square, and at
`x = -1/2` it forces `25 V' = 6 V` once `H ≠ 0`.
-/

open Polynomial Finset

namespace MO491655

/-- `T(n,r) = C(m,2n+2r) C(2n+2r,n+r) C(m-2n-2r,n) C(m,r)`. -/
def Ts (m n r : ℕ) : ℕ :=
  m.choose (2*n+2*r) * Nat.centralBinom (n+r) * (m-2*n-2*r).choose n * m.choose r

section Expand
variable {A : Type*} [CommRing A]

lemma S_term (m j : ℕ) (hj : 2*j ≤ m) (a : A) :
    ((X - C 4)^m * ((X^2 + C a * X + C 0)^(m-2*j) * (C (a^2) * X)^j)).coeff m
      = ∑ t ∈ range (j+1), ((m-2*j).choose t * m.choose (j-t) : A) * (-4)^(m-(j-t)) * a^(m-t) := by
  have e1 : (X^2 + C a * X + C 0 : A[X]) = X * (X + C a) := by simp; ring
  have e2 : (X - C 4 : A[X]) = X + C (-4) := by simp [sub_eq_add_neg]
  have : (X + C (-4))^m * ((X * (X + C a))^(m-2*j) * (C (a^2) * X)^j)
      = C ((a^2)^j) * X^(m-j) * ((X + C a)^(m-2*j) * (X + C (-4))^m) := by
    rw [show m - j = (m-2*j) + j by omega, pow_add, mul_pow (X : A[X])]; simp only [map_pow]; ring
  rw [e1, e2, this, mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega),
    show m - (m-j) = j by omega, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  apply sum_congr rfl; intro t ht; simp only [mem_range] at ht
  rw [coeff_X_add_C_pow, coeff_X_add_C_pow]
  by_cases htn : t ≤ m - 2*j
  · rw [show m - t = 2*j + (m-2*j-t) by omega, pow_add, ← pow_mul]; push_cast; ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : m - 2*j < t)]; simp

/-- Exact expansion of `R(a, a², 0)`. -/
theorem S_expand (m : ℕ) (a : A) :
    Rf m a (a^2) 0 = ∑ n ∈ range (m+1), ∑ r ∈ range (m+1), (Ts m n r : A) * (-4)^(m-r) * a^(m-n) := by
  rw [Rf, Cm, mul_sum, finsetSum_coeff]
  have h1 : ∀ j ∈ range (m/2+1), ((X - C 4)^m * ((m.choose (2*j) : A[X]) * (Nat.centralBinom j : A[X])
      * (X^2 + C a * X + C 0)^(m-2*j) * (C (a^2) * X)^j)).coeff m
      = ∑ t ∈ range (j+1), (m.choose (2*j) * Nat.centralBinom j : A)
          * (((m-2*j).choose t * m.choose (j-t) : A) * (-4)^(m-(j-t)) * a^(m-t)) := by
    intro j hj; simp only [mem_range] at hj
    rw [show ((X - C 4)^m * ((m.choose (2*j) : A[X]) * (Nat.centralBinom j : A[X])
        * (X^2 + C a * X + C 0)^(m-2*j) * (C (a^2) * X)^j))
        = C ((m.choose (2*j) : A) * Nat.centralBinom j) * ((X - C 4)^m * ((X^2 + C a * X + C 0)^(m-2*j)
          * (C (a^2) * X)^j)) by simp only [map_mul, map_natCast]; ring]
    rw [coeff_C_mul, S_term m j (by omega), mul_sum]
  rw [sum_congr rfl h1, range_eq_Ico]
  simp_rw [range_eq_Ico]
  rw [← sum_Ico_Ico_comm, ← range_eq_Ico, ← range_eq_Ico]
  have h2 : ∀ t ∈ range (m/2+1), ∑ j ∈ Ico t (m/2+1), (m.choose (2*j) * Nat.centralBinom j : A)
      * (((m-2*j).choose t * m.choose (j-t) : A) * (-4)^(m-(j-t)) * a^(m-t))
      = ∑ r ∈ Ico 0 (m+1), (Ts m t r : A) * (-4)^(m-r) * a^(m-t) := by
    intro t ht; simp only [mem_range] at ht
    rw [sum_Ico_eq_sum_range, ← range_eq_Ico, sum_extend _ (N' := m+1) (by omega) (fun r hr => by
      rw [Nat.choose_eq_zero_of_lt (by omega : m < 2*(t+r))]; simp)]
    apply sum_congr rfl; intro r hr
    rw [Ts, show 2*(t+r) = 2*t+2*r by ring, show m - (2*t+2*r) = m-2*t-2*r by omega,
      show t + r - t = r by omega]; push_cast; ring
  rw [sum_congr rfl h2, sum_extend _ (N' := m+1) (by omega) (fun t ht => by
    apply sum_eq_zero; intro r hr; rw [Ts, Nat.choose_eq_zero_of_lt (by omega : m < 2*t+2*r)]; simp)]
  apply sum_congr rfl; intro t ht; rw [← range_eq_Ico]

end Expand

section Ratios
open Nat

lemma Ts_zero {m n r : ℕ} (h : m < 3*n+2*r) : Ts m n r = 0 := by
  unfold Ts
  rcases lt_or_ge m (2*n+2*r) with h1 | h1
  · rw [Nat.choose_eq_zero_of_lt h1]; ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : m - 2*n - 2*r < n)]; ring

/-- Factorial form: `T(n,r) (n+r)!² n! (m-3n-2r)! r! (m-r)! = m!²`. -/
lemma Ts_fact (m n r : ℕ) (h : 3*n+2*r ≤ m) :
    Ts m n r * ((n+r)! ^ 2 * n ! * (m-3*n-2*r)! * r ! * (m-r)!) = m ! ^ 2 := by
  have a1 := Nat.choose_mul_factorial_mul_factorial (by omega : 2*n+2*r ≤ m)
  have a2 := Nat.choose_mul_factorial_mul_factorial (by omega : n+r ≤ 2*(n+r))
  have a3 := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ m-2*n-2*r)
  have a4 := Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ m)
  rw [show 2*(n+r) - (n+r) = n+r by omega] at a2
  rw [show m - 2*n - 2*r - n = m - 3*n - 2*r by omega] at a3
  calc Ts m n r * ((n+r)! ^ 2 * n ! * (m-3*n-2*r)! * r ! * (m-r)!)
      = (m.choose (2*n+2*r) * ((2*(n+r)).choose (n+r) * (n+r)! * (n+r)!)
          * ((m-2*n-2*r).choose n * n ! * (m-3*n-2*r)!)) * (m.choose r * r ! * (m-r)!) := by
        unfold Ts Nat.centralBinom; ring
    _ = m ! ^ 2 := by
        rw [a2, a3, a4, show 2*(n+r) = 2*n+2*r by ring, show m - 2*n - 2*r = m - (2*n+2*r) by omega,
          a1]; ring

lemma fact_pos' (n : ℕ) : 0 < n ! := Nat.factorial_pos n

/-- Ratio `T(k+2,r)/T(k,r)`. -/
lemma Ts_ratio1 (m k r : ℕ) :
    Ts m (k+2) r * ((k+2)*(k+1)*(r+k+1)^2*(r+k+2)^2) = Ts m k r * (m-3*k-2*r).descFactorial 6 := by
  by_cases h : 3*(k+2)+2*r ≤ m
  · have e1 := Ts_fact m (k+2) r h
    have e2 := Ts_fact m k r (by omega)
    have hd := Nat.factorial_mul_descFactorial (by omega : 6 ≤ m-3*k-2*r)
    rw [show m - 3*k - 2*r - 6 = m - 3*(k+2) - 2*r by omega] at hd
    have f1 : (k+2+r)! = (r+k+2)*(r+k+1)*(k+r)! := by
      rw [show k+2+r = (k+r+1)+1 by ring, Nat.factorial_succ, Nat.factorial_succ]; ring_nf
    have f2 : (k+2)! = (k+2)*(k+1)*k ! := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; ring
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (pow_pos (fact_pos' (k+r)) 2) (fact_pos' k)) (fact_pos' (m-3*(k+2)-2*r))) (fact_pos' r))
      (fact_pos' (m-r)))
    calc Ts m (k+2) r * ((k+2)*(k+1)*(r+k+1)^2*(r+k+2)^2)
          * ((k+r)! ^ 2 * k ! * (m-3*(k+2)-2*r)! * r ! * (m-r)!)
        = Ts m (k+2) r * ((k+2+r)! ^ 2 * (k+2)! * (m-3*(k+2)-2*r)! * r ! * (m-r)!) := by
          rw [f1, f2]; ring
      _ = m ! ^ 2 := e1
      _ = Ts m k r * ((k+r)! ^ 2 * k ! * (m-3*k-2*r)! * r ! * (m-r)!) := e2.symm
      _ = _ := by rw [← hd]; ring
  · rw [Ts_zero (by omega : m < 3*(k+2)+2*r), zero_mul]
    rcases lt_or_ge m (3*k+2*r) with h' | h'
    · rw [Ts_zero h', zero_mul]
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega), mul_zero]

/-- Ratio `T(k+1,r)/T(k,r)`. -/
lemma Ts_ratio2 (m k r : ℕ) :
    Ts m (k+1) r * ((k+1)*(r+k+1)^2) = Ts m k r * (m-3*k-2*r).descFactorial 3 := by
  by_cases h : 3*(k+1)+2*r ≤ m
  · have e1 := Ts_fact m (k+1) r h
    have e2 := Ts_fact m k r (by omega)
    have hd := Nat.factorial_mul_descFactorial (by omega : 3 ≤ m-3*k-2*r)
    rw [show m - 3*k - 2*r - 3 = m - 3*(k+1) - 2*r by omega] at hd
    have f1 : (k+1+r)! = (r+k+1)*(k+r)! := by
      rw [show k+1+r = (k+r)+1 by ring, Nat.factorial_succ]; ring_nf
    have f2 : (k+1)! = (k+1)*k ! := Nat.factorial_succ k
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (pow_pos (fact_pos' (k+r)) 2) (fact_pos' k)) (fact_pos' (m-3*(k+1)-2*r))) (fact_pos' r))
      (fact_pos' (m-r)))
    calc Ts m (k+1) r * ((k+1)*(r+k+1)^2)
          * ((k+r)! ^ 2 * k ! * (m-3*(k+1)-2*r)! * r ! * (m-r)!)
        = Ts m (k+1) r * ((k+1+r)! ^ 2 * (k+1)! * (m-3*(k+1)-2*r)! * r ! * (m-r)!) := by
          rw [f1, f2]; ring
      _ = m ! ^ 2 := e1
      _ = Ts m k r * ((k+r)! ^ 2 * k ! * (m-3*k-2*r)! * r ! * (m-r)!) := e2.symm
      _ = _ := by rw [← hd]; ring
  · rw [Ts_zero (by omega : m < 3*(k+1)+2*r), zero_mul]
    rcases lt_or_ge m (3*k+2*r) with h' | h'
    · rw [Ts_zero h', zero_mul]
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega), mul_zero]

/-- Ratio `T(k,r+1)/T(k,r)` (without the sign/power of `-4`). -/
lemma Ts_ratio3 (m k r : ℕ) :
    Ts m k (r+1) * ((r+1)*(r+k+1)^2) = Ts m k r * ((m-3*k-2*r).descFactorial 2 * (m-r)) := by
  by_cases h : 3*k+2*(r+1) ≤ m
  · have e1 := Ts_fact m k (r+1) h
    have e2 := Ts_fact m k r (by omega)
    have hd := Nat.factorial_mul_descFactorial (by omega : 2 ≤ m-3*k-2*r)
    rw [show m - 3*k - 2*r - 2 = m - 3*k - 2*(r+1) by omega] at hd
    have f1 : (k+(r+1))! = (r+k+1)*(k+r)! := by
      rw [show k+(r+1) = (k+r)+1 by ring, Nat.factorial_succ]; ring_nf
    have f2 : (r+1)! = (r+1)*r ! := Nat.factorial_succ r
    have f3 : (m-r)! = (m-r)*(m-(r+1))! := by
      rw [show m - r = (m-(r+1))+1 by omega, Nat.factorial_succ]
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (pow_pos (fact_pos' (k+r)) 2) (fact_pos' k)) (fact_pos' (m-3*k-2*(r+1)))) (fact_pos' r))
      (fact_pos' (m-(r+1))))
    calc Ts m k (r+1) * ((r+1)*(r+k+1)^2)
          * ((k+r)! ^ 2 * k ! * (m-3*k-2*(r+1))! * r ! * (m-(r+1))!)
        = Ts m k (r+1) * ((k+(r+1))! ^ 2 * k ! * (m-3*k-2*(r+1))! * (r+1)! * (m-(r+1))!) := by
          rw [f1, f2]; ring
      _ = m ! ^ 2 := e1
      _ = Ts m k r * ((k+r)! ^ 2 * k ! * (m-3*k-2*r)! * r ! * (m-r)!) := e2.symm
      _ = _ := by rw [← hd, f3]; ring
  · rw [Ts_zero (by omega : m < 3*k+2*(r+1)), zero_mul]
    rcases lt_or_ge m (3*k+2*r) with h' | h'
    · rw [Ts_zero h', zero_mul]
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega), zero_mul, mul_zero]

end Ratios

section Tel
variable {K : Type*} [Field K]

/-- Telescoper polynomial. -/
def Ptel (k r : K) : K := 256*r^4+(1056*k+560)*r^3+(1504*k^2+1712*k+432)*r^2
  +(720*k^3+1512*k^2+996*k+202)*r+216*k^3+500*k^2+334*k+65

/-- One telescoping step (the fixed rational certificate), with `m = -1/2`. -/
lemma tel_step (h2 : (2:K) ≠ 0) (k r m T0 T1 T2 T3 : K) (hcast : 2*m+1 = 0)
    (hk2 : k+2 ≠ 0) (hk1 : k+1 ≠ 0) (hr1 : r+k+1 ≠ 0) (hr2 : r+k+2 ≠ 0) (hr : r+1 ≠ 0)
    (e1 : T2 * ((k+2)*(k+1)*(r+k+1)^2*(r+k+2)^2) = T0 * ((m-3*k-2*r)*(m-3*k-2*r-1)*(m-3*k-2*r-2)
      *(m-3*k-2*r-3)*(m-3*k-2*r-4)*(m-3*k-2*r-5)))
    (e2 : T1 * ((k+1)*(r+k+1)^2) = T0 * ((m-3*k-2*r)*(m-3*k-2*r-1)*(m-3*k-2*r-2)))
    (e3 : T3 * (-4*(r+1)*(r+k+1)^2) = T0 * ((m-3*k-2*r)*(m-3*k-2*r-1)*(m-r))) :
    2*(k+2)*(k+1)*(2*k+3) * T2 + (3*(k+1)+116*(k+1)^3) * T1 + 3*(2*k+1)*(6*k+1)*(6*k+5) * T0
      = (r+1) * Ptel k (r+1) / (r+k+2)^2 * T3 - r * Ptel k r / (r+k+1)^2 * T0 := by
  have hm : m = -2⁻¹ := by field_simp; linear_combination hcast
  have h4 : (4:K) ≠ 0 := by
    rw [show (4:K) = 2*2 by ring]; exact mul_ne_zero h2 h2
  rw [eq_div_of_mul_eq (by simp [*]) e1, eq_div_of_mul_eq (by simp [*]) e2,
    eq_div_of_mul_eq (by simp [*]) e3, hm, Ptel, Ptel]
  field_simp
  ring

end Tel

section Rec
variable {K : Type*} [Field K] {p m : ℕ} [Fact p.Prime] [CharP K p]

omit [Fact p.Prime] [CharP K p] in
lemma cast_desc (a j : ℕ) : ((a.descFactorial j : ℕ) : K) = ∏ i ∈ range j, ((a:K) - i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ, prod_range_succ, Nat.cast_mul, ih, mul_comm]
    by_cases h : j ≤ a
    · rw [Nat.cast_sub h]
    · have : a.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.2 (by omega)
      rw [this, Nat.cast_zero] at ih; rw [← ih]; ring

variable (K) in
noncomputable def TK (m n r : ℕ) : K := (Ts m n r : K) * (-4)^(m-r)
variable (K) in
noncomputable def cS (m n : ℕ) : K := ∑ r ∈ range (m+1), TK K m n r

/-- **Three-term recurrence** for the section coefficients (telescoping over `r`). -/
theorem rec_sec (hm : 2*m+1 = p) (h2 : (2:K) ≠ 0) (k : ℕ) :
    2*((k:K)+2)*(k+1)*(2*k+3) * cS K m (k+2) + (3*((k:K)+1)+116*((k:K)+1)^3) * cS K m (k+1)
      + 3*(2*(k:K)+1)*(6*k+1)*(6*k+5) * cS K m k = 0 := by
  have hcast : 2*(m:K)+1 = 0 := by
    have := CharP.cast_eq_zero K p; rw [← hm] at this; push_cast at this; exact this
  set F : ℕ → K := fun r => (r:K) * Ptel (k:K) r / ((r:K)+k+1)^2 * TK K m k r with hF
  have step : ∀ r ∈ range (m+1), 2*((k:K)+2)*(k+1)*(2*k+3) * TK K m (k+2) r
      + (3*((k:K)+1)+116*((k:K)+1)^3) * TK K m (k+1) r + 3*(2*(k:K)+1)*(6*k+1)*(6*k+5) * TK K m k r
      = F (r+1) - F r := by
    intro r hr; simp only [mem_range] at hr
    by_cases hk : 3*k+2*r ≤ m
    · have hne : ∀ j : ℕ, j < p → j ≠ 0 → (j:K) ≠ 0 := fun j hj h0 => cast_ne_K hj h0
      have hrm : r < m ∨ m = 0 := by omega
      have m0 : m ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
      have hpow : ((-4:K))^(m-r) = (-4)^(m-(r+1)) * (-4) := by
        rw [← pow_succ, show m - (r+1) + 1 = m - r by omega]
      have r1 := congrArg (fun t : ℕ => (t:K) * (-4)^(m-r)) (Ts_ratio1 m k r)
      have r2 := congrArg (fun t : ℕ => (t:K) * (-4)^(m-r)) (Ts_ratio2 m k r)
      have r3 := congrArg (fun t : ℕ => (t:K) * (-4)^(m-r)) (Ts_ratio3 m k r)
      have hl : ((m - 3*k - 2*r : ℕ) : K) = m - 3*k - 2*r := by
        rw [show m - 3*k - 2*r = m - (3*k+2*r) by omega, Nat.cast_sub hk]; push_cast; ring
      have hmr : ((m - r : ℕ) : K) = m - r := Nat.cast_sub (by omega)
      simp only [Nat.cast_mul, cast_desc, prod_range_succ, prod_range_zero, Nat.cast_pow,
        Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, hl, hmr, Nat.cast_zero, sub_zero, one_mul] at r1 r2 r3
      have := tel_step h2 (k:K) (r:K) (m:K) (TK K m k r) (TK K m (k+1) r) (TK K m (k+2) r) (TK K m k (r+1))
        hcast (by have := hne (k+2) (by omega) (by omega); push_cast at this; exact this)
        (by have := hne (k+1) (by omega) (by omega); push_cast at this; exact this)
        (by have := hne (r+k+1) (by omega) (by omega); push_cast at this; exact this)
        (by have := hne (r+k+2) (by omega) (by omega); push_cast at this; exact this)
        (by have := hne (r+1) (by omega) (by omega); push_cast at this; exact this)
        (by simp only [TK]; linear_combination r1) (by simp only [TK]; linear_combination r2)
        (by simp only [TK]; rw [hpow] at r3 ⊢; linear_combination r3)
      rw [this, hF]; push_cast; ring
    · simp only [hF, TK]
      rw [Ts_zero (by omega : m < 3*(k+2)+2*r), Ts_zero (by omega : m < 3*(k+1)+2*r),
        Ts_zero (by omega : m < 3*k+2*r), Ts_zero (by omega : m < 3*k+2*(r+1))]; simp
  have hsum := sum_congr rfl step
  rw [sum_range_sub F] at hsum
  simp only [cS, mul_sum, ← sum_add_distrib]
  rw [hsum]
  simp only [hF, TK, Nat.cast_zero, zero_mul, zero_div, sub_zero]
  rw [Ts, Nat.choose_eq_zero_of_lt (by omega : m < m+1)]; simp

end Rec

section ODE
variable {K : Type*} [Field K]

noncomputable def Dsec : K[X] := X + 29*X^2 + 54*X^3
/-- Twice the monic symmetric-square operator, cleared. -/
noncomputable def M2op (V : K[X]) : K[X] :=
  4 * Dsec * derivative (derivative (derivative V)) + 6 * derivative Dsec * derivative (derivative V)
  + (119 + 678*X) * derivative V + 15 * V
/-- Four times the invariant `I = D(2VV''-V'²) + D'VV' + (3/4)(10x+1)V²`. -/
noncomputable def I4 (V : K[X]) : K[X] :=
  4 * Dsec * (2 * V * derivative (derivative V) - (derivative V)^2) + 4 * derivative Dsec * V * derivative V
  + 3 * (10*X + 1) * V^2

lemma Dsec_deriv : derivative (Dsec : K[X]) = 1 + 58*X + 162*X^2 := by
  unfold Dsec; simp only [derivative_add, derivative_mul, derivative_X, derivative_X_pow, derivative_ofNat]
  simp only [map_natCast, Nat.cast_ofNat, map_ofNat]; ring

lemma I4_deriv (V : K[X]) : derivative (I4 V) = 2 * V * M2op V := by
  have d2 : derivative (derivative (Dsec : K[X])) = 58 + 324*X := by
    rw [Dsec_deriv]; simp only [derivative_add, derivative_mul, derivative_X, derivative_X_pow,
      derivative_ofNat, derivative_one]; simp only [map_natCast, Nat.cast_ofNat, map_ofNat]; ring
  unfold I4 M2op
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_pow, derivative_X,
    derivative_ofNat, derivative_one, d2, map_natCast, Nat.cast_ofNat, map_ofNat]
  rw [Dsec_deriv]; ring

lemma M2_theta (V : K[X]) : X^2 * M2op V = 4 * th (th (th V)) - 6 * th (th V) + 2 * th V
    + X * (3 * th V + 116 * th (th (th V)))
    + 3 * X^2 * (72 * th (th (th V)) + 108 * th (th V) + 46 * th V + 5 * V) := by
  rw [th3_eq, th2_eq, M2op, th, Dsec_deriv, Dsec]; ring

end ODE

section SecODE
variable {K : Type*} [Field K] {p m : ℕ} [Fact p.Prime] [CharP K p]

lemma cS_zero {n : ℕ} (h : m < 3*n) : cS K m n = 0 := by
  unfold cS TK; apply sum_eq_zero; intro r hr; rw [Ts_zero (by omega)]; simp

variable (K) in
noncomputable def Vsec (m : ℕ) : K[X] := ∑ n ∈ range (m+1), C (cS K m n) * X^n

omit [Fact p.Prime] [CharP K p] in
lemma Vsec_coeff (n : ℕ) : (Vsec K m).coeff n = cS K m n := by
  unfold Vsec; rw [coeff_sum_mono]; intro j hj; exact cS_zero (by omega)

omit [Fact p.Prime] [CharP K p] in
lemma Vsec_natDegree : (Vsec K m).natDegree ≤ m/3 := by
  rw [natDegree_le_iff_coeff_eq_zero]; intro n hn
  rw [Vsec_coeff]; exact cS_zero (by omega)

/-- `V` satisfies the third-order (symmetric-square) equation. -/
theorem sec_ode (hm : 2*m+1 = p) (h2 : (2:K) ≠ 0) : M2op (Vsec K m) = 0 := by
  have key : X^2 * M2op (Vsec K m) = 0 := by
    rw [M2_theta]; ext n
    simp only [show (4 : K[X]) = C 4 from rfl, show (6 : K[X]) = C 6 from rfl,
      show (2 : K[X]) = C 2 from rfl, show (3 : K[X]) = C 3 from rfl, show (116 : K[X]) = C 116 from rfl,
      show (72 : K[X]) = C 72 from rfl, show (108 : K[X]) = C 108 from rfl,
      show (46 : K[X]) = C 46 from rfl, show (5 : K[X]) = C 5 from rfl, mul_assoc,
      coeff_add, coeff_sub, coeff_C_mul, coeff_th, Vsec_coeff, coeff_zero]
    rcases n with _ | _ | k
    · simp
    · simp [coeff_X_pow_mul', coeff_th, Vsec_coeff]; ring
    · rw [coeff_X_mul, coeff_X_pow_mul', if_pos (by omega), show k + 2 - 2 = k by omega]
      simp only [coeff_add, coeff_C_mul, coeff_th, Vsec_coeff]
      have := rec_sec (K := K) hm h2 k
      push_cast; linear_combination this
  exact (mul_eq_zero.1 key).resolve_left (pow_ne_zero 2 X_ne_zero)

omit [Fact p.Prime] in
lemma eval_of_deriv_zero (P : K[X]) (hd : P.natDegree < p) (h : derivative P = 0) (x : K) :
    P.eval x = P.coeff 0 := by
  have : P = C (P.coeff 0) := by
    ext n; rcases n with _ | n
    · simp
    · rw [coeff_C, if_neg (by omega)]
      have hc := congrArg (fun q => q.coeff n) h
      simp only [coeff_derivative, coeff_zero] at hc
      rcases lt_or_ge (n+1) p with hn | hn
      · have : ((n:K) + 1) ≠ 0 := by
          have := cast_ne_K (K := K) hn (by omega); push_cast at this; exact this
        exact (mul_eq_zero.1 hc).resolve_right this
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw [this, eval_C, coeff_C_zero]

omit [Fact p.Prime] [CharP K p] in
lemma I4_natDegree (V : K[X]) (d : ℕ) (hV : V.natDegree ≤ d) : (I4 V).natDegree ≤ 2*d+3 := by
  have h1 : (derivative V).natDegree ≤ d := (natDegree_derivative_le V).trans (by omega)
  have h2 : (derivative (derivative V)).natDegree ≤ d := (natDegree_derivative_le _).trans (by omega)
  have hD : (Dsec : K[X]).natDegree ≤ 3 := by unfold Dsec; compute_degree
  have hD' : (derivative (Dsec : K[X])).natDegree ≤ 3 := (natDegree_derivative_le _).trans (by omega)
  have hn : ∀ c : ℕ, ((c : K[X])).natDegree ≤ 0 := fun c => by simp
  have h4 : ((4:K[X])).natDegree ≤ 0 := by simpa using hn 4
  have h3 : ((3:K[X])).natDegree ≤ 0 := by simpa using hn 3
  have h2c : ((2:K[X])).natDegree ≤ 0 := by simpa using hn 2
  have hl : ((10*X + 1 : K[X])).natDegree ≤ 1 := by compute_degree
  unfold I4
  apply natDegree_add_le_of_degree_le
  apply natDegree_add_le_of_degree_le
  · refine (natDegree_mul_le_of_le (natDegree_mul_le_of_le h4 hD) (natDegree_sub_le_of_le
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le h2c hV) h2) (natDegree_pow_le_of_le 2 h1))).trans ?_
    rw [Nat.max_def]; split_ifs <;> omega
  · exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_mul_le_of_le h4 hD') hV) h1).trans
      (by omega)
  · exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le h3 hl) (natDegree_pow_le_of_le 2 hV)).trans
      (by omega)

/-- The invariant is constant: `I(x) = I(0)`. -/
theorem I4_const (hm : 2*m+1 = p) (hp7 : 7 ≤ p) (h2 : (2:K) ≠ 0) (x : K) :
    (I4 (Vsec K m)).eval x = (I4 (Vsec K m)).coeff 0 := by
  apply eval_of_deriv_zero
  · exact (I4_natDegree _ _ Vsec_natDegree).trans_lt (by omega)
  · rw [I4_deriv, sec_ode hm h2, mul_zero]

end SecODE

section I0
variable {K : Type*} [Field K] {p m : ℕ} [Fact p.Prime] [CharP K p]

lemma cb_eq (hm : 2*m+1 = p) (r : ℕ) (hr : r ≤ m) :
    (Nat.centralBinom r : K) = (-4)^r * m.choose r := by
  have h := choose_half (K := K) hm r hr
  have h4 := neg4_ne (K := K) hm
  rw [← h, mul_comm, mul_assoc, ← mul_pow, inv_mul_cancel₀ h4, one_pow, mul_one]

lemma c0_eq (hm : 2*m+1 = p) :
    cS K m 0 = (-4)^m * ∑ j ∈ range (m+1), ((m.choose j : K)^2 * m.choose (2*j)) := by
  unfold cS TK; rw [mul_sum]; apply sum_congr rfl; intro r hr; simp only [mem_range] at hr
  simp only [Ts, mul_zero, zero_add, Nat.choose_zero_right, Nat.cast_mul, Nat.cast_one, mul_one,
    Nat.sub_zero]
  rw [cb_eq hm r (by omega)]
  rw [show (-4:K)^m = (-4)^r * (-4)^(m-r) by rw [← pow_add, show r + (m-r) = m by omega]]; ring

lemma c1_eq (hm : 2*m+1 = p) :
    cS K m 1 = (-4)^(m+1) * ∑ r ∈ range (m+1),
      (m.choose (2*r+2) * m.choose (r+1) * m.choose r : K) * ((m:K) - 2*r - 2) := by
  unfold cS TK; rw [mul_sum]; apply sum_congr rfl; intro r hr; simp only [mem_range] at hr
  simp only [Ts, mul_one, Nat.choose_one_right]
  rcases le_or_gt (2*r+2) m with h | h
  · rw [show 2 + 2*r = 2*r+2 by ring, show 1 + r = r+1 by ring, show m - 2 - 2*r = (m-2) - 2*r by omega]
    push_cast [Nat.cast_sub (by omega : 2*r ≤ m - 2), Nat.cast_sub (by omega : 2 ≤ m)]
    rw [cb_eq hm (r+1) (by omega)]
    rw [show (-4:K)^(m+1) = (-4)^(r+1) * (-4)^(m-r) by rw [← pow_add, show r + 1 + (m-r) = m+1 by omega]]
    ring
  · rw [show 2 + 2*r = 2*r+2 by ring, Nat.choose_eq_zero_of_lt h]; simp

/-- Telescoping evaluation `16 S₁ = 80 W'(1) + 18 W(1)`. -/
lemma S1_tel (hm : 2*m+1 = p) :
    16 * ∑ r ∈ range (m+1), (m.choose (2*r+2) * m.choose (r+1) * m.choose r : K) * ((m:K) - 2*r - 2)
      = 80 * ∑ j ∈ range (m+1), (j:K) * ((m.choose j : K)^2 * m.choose (2*j))
        + 18 * ∑ j ∈ range (m+1), ((m.choose j : K)^2 * m.choose (2*j)) := by
  have hcast : 2*(m:K)+1 = 0 := by
    have := CharP.cast_eq_zero K p; rw [← hm] at this; push_cast at this; exact this
  set w : ℕ → K := fun j => (m.choose j : K)^2 * m.choose (2*j) with hw
  set H : ℕ → K := fun i => (96*(i:K)^2 + 96*i + 18) * w i with hH
  have step : ∀ r ∈ range (m+1), 16 * ((m.choose (2*r+2) * m.choose (r+1) * m.choose r : K)
      * ((m:K) - 2*r - 2)) = (80*((r:K)+1)+18) * w (r+1) + (H r - H (r+1)) := by
    intro r hr; simp only [mem_range] at hr
    rcases lt_or_eq_of_le (show r ≤ m by omega) with h | h
    · have hA := congrArg (fun t : ℕ => (t:K)) (Nat.choose_succ_right_eq m r)
      push_cast [Nat.cast_sub h.le] at hA
      have hB := wS_rec (K := K) hm r
      simp only [wS, show 2*(r+1) = 2*r+2 by ring] at hB
      have hr1 : (2*(r:K)+1) ≠ 0 := by
        have := cast_ne_K (K := K) (p := p) (k := 2*r+1) (by omega) (by omega); push_cast at this; exact this
      apply mul_left_cancel₀ hr1
      simp only [hH, hw, show 2*(r+1) = 2*r+2 by ring]; push_cast
      linear_combination 6 * hB
        + 32 * ((m.choose (2*r+2) : K) * (m.choose (r+1) : K) * ((m:K) - 2*r - 2)) * hA
        + (16 * ((m.choose (2*r+2) * m.choose (r+1) * m.choose r : K) * ((m:K) - 2*r - 2))
          - 16 * ((r:K)+1) * ((m.choose (r+1) : K)^2 * m.choose (2*r+2))) * hcast
    · subst h
      have m0 : r ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
      simp only [hH, hw, Nat.choose_eq_zero_of_lt (by omega : r < 2*r+2),
        Nat.choose_eq_zero_of_lt (by omega : r < r+1), Nat.choose_eq_zero_of_lt (by omega : r < 2*r),
        Nat.choose_eq_zero_of_lt (by omega : r < 2*(r+1))]; simp
  rw [mul_sum, sum_congr rfl step, sum_add_distrib, sum_range_sub']
  set f : ℕ → K := fun j => (80*(j:K)+18) * w j with hf
  have e1 := sum_range_succ' f (m+1)
  have e2 := sum_range_succ f (m+1)
  have hw0 : w (m+1) = 0 := by simp only [hw]; rw [Nat.choose_eq_zero_of_lt (by omega : m < m+1)]; simp
  have hH0 : H (m+1) = 0 := by simp only [hH]; rw [hw0, mul_zero]
  have hf1 : ∑ x ∈ range (m+1), (80*((x:K)+1)+18) * w (x+1) = ∑ x ∈ range (m+1), f (x+1) := by
    apply sum_congr rfl; intros; simp only [hf]; push_cast; ring
  rw [hf1, hH0]
  have : ∑ x ∈ range (m+1), f (x+1) = ∑ j ∈ range (m+1), f j + f (m+1) - f 0 := by
    rw [← e2, e1]; ring
  rw [this, show f (m+1) = 0 by simp only [hf]; rw [hw0, mul_zero]]
  simp only [hf, hH, hw, Nat.cast_zero, Nat.choose_zero_right, mul_zero, Nat.cast_one, one_pow, mul_one]
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  have : ∀ j ∈ range (m+1), (80*(j:K)+18) * ((m.choose j : K)^2 * m.choose (2*j))
      = 80 * ((j:K) * ((m.choose j : K)^2 * m.choose (2*j))) + 18 * ((m.choose j : K)^2 * m.choose (2*j)) := by
    intros; ring
  rw [sum_congr rfl this]; ring

omit [Fact p.Prime] [CharP K p] in
lemma Wd_eval (z : K) : z * (derivative (Wpol K m)).eval z
    = ∑ j ∈ range (m+1), (j:K) * ((m.choose j : K)^2 * m.choose (2*j)) * z^j := by
  rw [Wpol, derivative_sum, eval_finsetSum, mul_sum]
  apply sum_congr rfl; intro j hj
  rw [derivative_C_mul_X_pow, eval_C_mul, eval_X_pow, wS]
  rcases j with _ | j
  · simp
  · simp only [Nat.add_one_sub_one, pow_succ]; push_cast; ring

omit [Fact p.Prime] [CharP K p] in
lemma W_eval (z : K) : (Wpol K m).eval z = ∑ j ∈ range (m+1), ((m.choose j : K)^2 * m.choose (2*j)) * z^j := by
  rw [Wpol, eval_finsetSum]; apply sum_congr rfl; intros; rw [eval_C_mul, eval_X_pow, wS]

omit [Fact p.Prime] [CharP K p] in
lemma W_half_alg (a a1 a2 W1 W1' h : K) (e0 : a^2 = W1) (e1 : 2*a*a1 = 0)
    (e2 : 2*a1^2 + 2*a*a2 = -8*W1')
    (ode : 16*h*(1-h)*a2 + 16*(1-2*h)*a1 - 3*a = 0) (hh : 2*h = 1) :
    W1 * (16*W1' + 3*W1) = 0 := by
  have o : 4*a2 - 3*a = 0 := by linear_combination ode + (4*(2*h-1)*a2 + 16*a1)*hh
  linear_combination 2*W1*e2 - W1*a*o + (4*a1^2 - 3*W1)*e0 - 2*a*a1*e1

/-- Legendre square at `x = 1/2`: `W(1) (16 W'(1) + 3 W(1)) = 0`. -/
lemma W_half (hm : 2*m+1 = p) (h2 : (2:K) ≠ 0) :
    (∑ j ∈ range (m+1), ((m.choose j : K)^2 * m.choose (2*j)))
      * (16 * ∑ j ∈ range (m+1), (j:K) * ((m.choose j : K)^2 * m.choose (2*j))
        + 3 * ∑ j ∈ range (m+1), ((m.choose j : K)^2 * m.choose (2*j))) = 0 := by
  set A := Apol K m; set W := Wpol K m
  set z : K[X] := 4*X - 4*X^2
  have hL := legendre_sq (K := K) hm h2
  have hz1 : derivative z = 4 - 8*X := by
    simp only [z, derivative_sub, derivative_mul, derivative_X, derivative_X_pow, derivative_ofNat]
    simp only [map_natCast, Nat.cast_ofNat, map_ofNat]; ring
  have hz2 : derivative (4 - 8*X : K[X]) = -8 := by
    simp only [derivative_sub, derivative_mul, derivative_X, derivative_ofNat]; ring
  have P1 : derivative (A^2) = 2 * A * derivative A := by rw [sq, derivative_mul]; ring
  have P2 : derivative (2 * A * derivative A) = 2 * (derivative A)^2 + 2 * A * derivative (derivative A) := by
    simp only [derivative_mul, derivative_ofNat]; ring
  have Q1 : derivative (W.comp z) = (4 - 8*X) * (derivative W).comp z := by rw [derivative_comp, hz1]
  have Q2 : derivative ((4 - 8*X) * (derivative W).comp z)
      = -8 * (derivative W).comp z + (4 - 8*X) * ((4 - 8*X) * (derivative (derivative W)).comp z) := by
    rw [derivative_mul, hz2, derivative_comp, hz1]
  have d1 := congrArg derivative hL
  rw [P1, Q1] at d1
  have d2 := congrArg derivative d1
  rw [P2, Q2] at d2
  set h : K := 2⁻¹
  have hh : 2 * h = 1 := mul_inv_cancel₀ h2
  have hzh : z.eval h = 1 := by
    simp only [z, h, eval_sub, eval_mul, eval_X, eval_pow, eval_ofNat]; field_simp; ring
  have h48 : (4 - 8*X : K[X]).eval h = 0 := by
    simp only [h, eval_sub, eval_mul, eval_X, eval_ofNat]; field_simp; ring
  have e0 := congrArg (eval h) hL
  have e1 := congrArg (eval h) d1
  have e2 := congrArg (eval h) d2
  simp only [eval_pow, eval_comp, eval_mul, eval_add, eval_neg, eval_ofNat, hzh, h48, zero_mul, add_zero,
    mul_zero] at e0 e1 e2
  have ode := congrArg (eval h) (A_ode (K := K) hm h2)
  simp only [E2op, eval_sub, eval_add, eval_mul, eval_X, eval_ofNat, eval_one, eval_zero] at ode
  rw [show (∑ j ∈ range (m+1), ((m.choose j : K)^2 * m.choose (2*j))) = W.eval 1 by rw [W_eval]; simp,
    show (∑ j ∈ range (m+1), (j:K) * ((m.choose j : K)^2 * m.choose (2*j)))
    = (derivative W).eval 1 by rw [← one_mul ((derivative W).eval 1), Wd_eval]; simp]
  have hz' : eval h (4*X - 4*X^2 : K[X]) = 1 := hzh
  simp only [hz'] at e0 e2
  exact W_half_alg _ _ _ _ _ _ e0 e1 e2 ode hh

lemma I0_zero (hm : 2*m+1 = p) (h2 : (2:K) ≠ 0) : (I4 (Vsec K m)).coeff 0 = 0 := by
  have hv0 : (Vsec K m).eval 0 = cS K m 0 := by rw [← coeff_zero_eq_eval_zero, Vsec_coeff]
  have hv1 : (derivative (Vsec K m)).eval 0 = cS K m 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative, Vsec_coeff]; simp
  rw [coeff_zero_eq_eval_zero, I4, Dsec_deriv]
  simp only [Dsec, eval_add, eval_mul, eval_sub, eval_pow, eval_ofNat, eval_X, eval_one, hv0, hv1]
  rw [c0_eq hm, c1_eq hm]
  have hS := S1_tel (K := K) hm
  have hW := W_half (K := K) hm h2
  set W := ∑ j ∈ range (m+1), ((m.choose j : K)^2 * m.choose (2*j))
  set D := ∑ j ∈ range (m+1), (j:K) * ((m.choose j : K)^2 * m.choose (2*j))
  set S := ∑ r ∈ range (m+1), (m.choose (2*r+2) * m.choose (r+1) * m.choose r : K) * ((m:K) - 2*r - 2)
  linear_combination (-((-4:K)^m)^2 * W) * hS - 5 * ((-4:K)^m)^2 * hW

end I0

section Link
open TrivSqZeroExt
variable {K : Type*} [Field K] {p m : ℕ} [Fact p.Prime] [CharP K p]

variable (K) in
/-- Reversed section polynomial: `R(a,a²,0) = U(a)`. -/
noncomputable def Usec (m : ℕ) : K[X] := ∑ n ∈ range (m+1), C (cS K m n) * X^(m-n)

omit [Fact p.Prime] [CharP K p] in
lemma Rf_Usec {R : Type*} [CommRing R] [Algebra K R] (a : R) : Rf m a (a^2) 0 = aeval a (Usec K m) := by
  rw [S_expand, Usec, map_sum]; apply sum_congr rfl; intro n hn
  rw [map_mul, aeval_C, map_pow, aeval_X, cS, map_sum, sum_mul]; apply sum_congr rfl; intros
  simp only [TK, map_mul, map_pow, map_neg, map_natCast, map_ofNat]

omit [Fact p.Prime] [CharP K p] in
lemma Usec_eval (u x : K) (hux : u * x = 1) : (Usec K m).eval u = u^m * (Vsec K m).eval x := by
  rw [Usec, Vsec, eval_finsetSum, eval_finsetSum, mul_sum]; apply sum_congr rfl; intro n hn
  simp only [mem_range] at hn
  obtain ⟨k, rfl⟩ : ∃ k, m = n + k := ⟨m - n, by omega⟩
  rw [eval_C_mul, eval_C_mul, eval_X_pow, eval_X_pow, show n + k - n = k by omega]
  have hp : u^n * x^n = 1 := by rw [← mul_pow, hux, one_pow]
  linear_combination (-(cS K (n+k) n * u^k)) * hp

omit [Fact p.Prime] [CharP K p] in
lemma Usec_deriv (u x : K) (hux : u * x = 1) : u * (derivative (Usec K m)).eval u
    = m * (Usec K m).eval u - u^m * (x * (derivative (Vsec K m)).eval x) := by
  rw [Usec, Vsec, derivative_sum, derivative_sum, eval_finsetSum, eval_finsetSum, eval_finsetSum]
  simp only [mul_sum]; rw [← sum_sub_distrib]
  apply sum_congr rfl; intro n hn
  simp only [mem_range] at hn
  obtain ⟨k, rfl⟩ : ∃ k, m = n + k := ⟨m - n, by omega⟩
  simp only [derivative_C_mul_X_pow, eval_C_mul, eval_X_pow, show n + k - n = k by omega]
  have hp : u^n * x^n = 1 := by rw [← mul_pow, hux, one_pow]
  set c := cS K (n+k) n
  rcases n with _ | n <;> rcases k with _ | k
  · simp
  · simp only [Nat.add_one_sub_one]; push_cast; ring
  · simp only [Nat.add_one_sub_one]; push_cast
    linear_combination (c * ((n:K)+1)) * hp
  · simp only [Nat.add_one_sub_one]; push_cast
    linear_combination (c * ((n:K)+1) * u^(k+1)) * hp

omit [Fact p.Prime] [CharP K p] in
lemma I4_half (V : K[X]) (x : K) (hx : 2*x + 1 = 0) :
    (I4 V).eval x = 2 * V.eval x * (25 * (derivative V).eval x - 6 * V.eval x) := by
  rw [I4, Dsec_deriv]
  simp only [Dsec, eval_add, eval_mul, eval_sub, eval_pow, eval_ofNat, eval_X, eval_one]
  set v := V.eval x; set v1 := (derivative V).eval x; set v2 := (derivative (derivative V)).eval x
  linear_combination (4*x*(27*x+1)*(2*v*v2 - v1^2) + 2*(162*x-23)*v*v1 + 15*v^2) * hx

/-- Section values through `U`: `H = U(-2)`, `D_S = U'(-2)`. -/
lemma Hv_Usec : Hv K m = (Usec K m).eval (-2) := by
  rw [Hv, show (4:K) = (-2)^2 by norm_num, Rf_Usec (K := K), coe_aeval_eq_eval]

omit [Fact p.Prime] [CharP K p] in
lemma DS_Usec : DS K m = (derivative (Usec K m)).eval (-2) := by
  rw [DS, show (inl 4 + inr (-4) : D1 K) = (inl (-2) + inr 1)^2 by ext <;> simp <;> norm_num, Rf_Usec (K := K),
    aeval_dual, one_mul]

/-- **Section identity** in any field of characteristic `p ≥ 7`, given `H ≠ 0`. -/
theorem section_identity (hm : 2*m+1 = p) (hp7 : 7 ≤ p) (h2 : (2:K) ≠ 0) (hH : Hv K m ≠ 0) :
    100 * DS K m = 19 * Hv K m := by
  set x : K := -2⁻¹
  have hux : (-2:K) * x = 1 := by simp only [x]; field_simp
  have hx : 2*x + 1 = 0 := by simp only [x]; field_simp; ring
  have hmK : 2*(m:K) + 1 = 0 := by
    have := CharP.cast_eq_zero K p; rw [← hm] at this; push_cast at this; exact this
  have hI := I4_const (K := K) hm hp7 h2 x
  rw [I0_zero hm h2, I4_half _ x hx] at hI
  have hU := Usec_eval (K := K) (m := m) _ _ hux
  have hD := Usec_deriv (K := K) (m := m) _ _ hux
  rw [← Hv_Usec] at hU hD
  rw [← DS_Usec] at hD
  have hV : (Vsec K m).eval x ≠ 0 := by rintro h; rw [h, mul_zero] at hU; exact hH hU
  have key : 25 * (derivative (Vsec K m)).eval x - 6 * (Vsec K m).eval x = 0 := by
    rcases mul_eq_zero.1 hI with h | h
    · exact absurd h (mul_ne_zero h2 hV)
    · exact h
  -- `-2 DS = m H - (-2)^m x V'`, `H = (-2)^m V`, `x = -1/2`, `2m+1 = 0`
  have hi : (2:K) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
  set P := (-2:K)^m
  set v := (Vsec K m).eval x; set v1 := (derivative (Vsec K m)).eval x
  simp only [x] at hD
  linear_combination (-50:K) * hD - 25 * Hv K m * hmK - 25 * P * v1 * hi + 6 * hU - P * key

end Link

end MO491655

end

-- Neg5
section
open scoped NumberTheorySymbols

theorem neg5_pow (p m : ℕ) [Fact p.Prime] (hm : 2*m+1=p)
    (h : p%20=1 ∨ p%20=3 ∨ p%20=7 ∨ p%20=9) : ((-5:ℤ):ZMod p)^m = 1 := by
  have hp : Odd p := ⟨m, by omega⟩
  have hp2 : p / 2 = m := by omega
  have key : legendreSym p (-5) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym]
    have e : (-5:ℤ) = (-1)*((5:ℕ):ℤ) := by norm_num
    rw [e, jacobiSym.mul_left, jacobiSym.at_neg_one hp,
      jacobiSym.quadratic_reciprocity_one_mod_four (by norm_num) hp, jacobiSym.mod_left (p:ℤ) 5]
    rcases h with h|h|h|h
    · rw [ZMod.χ₄_nat_one_mod_four (by omega)]
      have : (p:ℤ) % ((5:ℕ):ℤ) = 1 := by omega
      rw [this]; norm_num
    · rw [ZMod.χ₄_nat_three_mod_four (by omega)]
      have : (p:ℤ) % ((5:ℕ):ℤ) = 3 := by omega
      rw [this]; norm_num
    · rw [ZMod.χ₄_nat_three_mod_four (by omega)]
      have : (p:ℤ) % ((5:ℕ):ℤ) = 2 := by omega
      rw [this]; norm_num
    · rw [ZMod.χ₄_nat_one_mod_four (by omega)]
      have : (p:ℤ) % ((5:ℕ):ℤ) = 4 := by omega
      rw [this]; norm_num
  have := legendreSym.eq_pow p (-5)
  rw [key, hp2] at this
  simpa using this.symm

end

-- HNonzero
section

/-!
# `H ≠ 0` when `(-5)^m = 1`, the section identity over `ZMod p`, and H2

`H = 16^m (-1)^m W(-1/4) = 16^m (-1)^m A(x₀)²` with `x₀ = (2-s)/4`. In the classes, the CM relations give
`20 q' + 3 s q = 0`, so `A(x₀) = 0` forces `A'(x₀) = 0`; the Legendre ODE at the ordinary point `x₀`
then kills every derivative, and Taylor (degree `< p`) gives `A = 0`, against `A(0) = 1`.
-/

open Polynomial Finset TrivSqZeroExt

namespace MO491655

section Uniq
variable {K : Type*} [Field K]

/-- The Legendre ODE differentiated `k` times. -/
lemma ode_iter (A : K[X]) (h : E2op A = 0) (k : ℕ) :
    16 * (X - X^2) * derivative (derivative (derivative^[k] A))
      + 16 * ((k:K[X]) + 1) * (1 - 2*X) * derivative (derivative^[k] A)
      - (16 * (k:K[X])^2 + 16 * (k:K[X]) + 3) * derivative^[k] A = 0 := by
  induction k with
  | zero => simp only [E2op] at h; simp only [Function.iterate_zero, id, Nat.cast_zero]; linear_combination h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set a := derivative^[k] A
    have d := congrArg derivative ih
    simp only [derivative_mul, derivative_add, derivative_sub, derivative_X, derivative_X_pow,
      derivative_natCast, derivative_ofNat, derivative_one, derivative_zero, derivative_pow,
      Nat.cast_ofNat, map_ofNat, map_natCast, pow_one, Nat.add_one_sub_one, mul_zero, zero_mul] at d
    push_cast
    linear_combination d

lemma iter_eval_zero (A : K[X]) (h : E2op A = 0) (h2 : (2:K) ≠ 0) (x : K) (hx : x - x^2 ≠ 0)
    (h0 : A.eval x = 0) (h1 : (derivative A).eval x = 0) (k : ℕ) :
    (derivative^[k] A).eval x = 0 ∧ (derivative^[k+1] A).eval x = 0 := by
  induction k with
  | zero => exact ⟨h0, by simpa using h1⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have e := congrArg (eval x) (ode_iter A h k)
    rw [← Function.iterate_succ_apply' derivative, ← Function.iterate_succ_apply' derivative] at e
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one, eval_natCast,
      ih.1, ih.2, mul_zero, sub_zero, add_zero, eval_zero] at e
    have h16 : (16:K) * (x - x^2) ≠ 0 :=
      mul_ne_zero (by rw [show (16:K) = 2^4 by norm_num]; exact pow_ne_zero _ h2) hx
    exact (mul_eq_zero.1 e).resolve_left h16

lemma eq_zero_of_iter {p : ℕ} [hp : Fact p.Prime] [CharP K p] (A : K[X]) (hd : A.natDegree < p) (x : K)
    (hz : ∀ k, (derivative^[k] A).eval x = 0) : A = 0 := by
  rw [← taylor_eq_zero x]; ext k; rw [taylor_coeff, coeff_zero]
  rcases lt_or_ge k p with hk | hk
  · have e := congrFun (factorial_smul_hasseDeriv (R := K) (k := k)) A
    simp only [LinearMap.coe_smul, Pi.smul_apply] at e
    have := congrArg (eval x) e
    rw [hz, eval_smul, nsmul_eq_mul] at this
    have hf : (k.factorial : K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K p]; intro hdv
      exact absurd ((Nat.Prime.dvd_factorial hp.out).1 hdv) (by omega)
    exact (mul_eq_zero.1 this).resolve_left hf
  · rw [← taylor_coeff]; exact coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; omega)

end Uniq

section Strong
variable {K : Type*} [Field K] {s : K} {p m : ℕ} [Fact p.Prime] [CharP K p]

/-- **Strong CM relation** in the classes: `20 q' + 3 s q = 0` when `(-5)^m = 1`. -/
theorem cm_strong (hm : 2*m+1 = p) (hs : s^2 = 5) (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) (h5 : (5:K) ≠ 0)
    (h1 : (-5:K)^m = 1) :
    20 * (Cm m (1 : TrivSqZeroExt K K) (inl 16⁻¹ * (2 - (inl s + inr 1)))).snd
      + 3 * s * Cm m (1:K) (16⁻¹ * (2 - s)) = 0 := by
  have hm1 : 1 ≤ m := by have := (Fact.out : p.Prime).two_le; omega
  have h16 : (16:K) * 16⁻¹ = 1 := mul_inv_cancel₀ (by
    rw [show (16:K) = 2^4 by norm_num]; exact pow_ne_zero _ h2)
  set q := Cm m (1:K) (16⁻¹ * (2 - s))
  set dq := (Cm m (1 : TrivSqZeroExt K K) (inl 16⁻¹ * (2 - (inl s + inr 1)))).snd
  set Kh := (fhat s ^ m).coeff (2*m)
  set Bh := (fhat s ^ m).coeff (2*m-1)
  set dK := (C (m:K) * fhat s ^ (m-1) * (-45 * X + 180 * C s)).coeff (2*m)
  have hK : Kh = (12*s)^m * q := by
    rw [← Cm_rescale hs h16 s, ← Khat_eq hm hs s, fv_self hs]
  have hdK : dK = (12*s)^m * dq := by
    have hs' : (inl s : TrivSqZeroExt K K)^2 = 5 := by rw [inl_pow, hs]; rfl
    have hc : (16 : TrivSqZeroExt K K) * inl 16⁻¹ = 1 := by
      rw [show (16 : TrivSqZeroExt K K) = inl 16 from rfl, ← inl_mul, h16]; rfl
    have := Khat_eq (A := TrivSqZeroExt K K) hm hs' (inl s + inr 1)
    rw [Cm_rescale hs' hc, show (12 * inl s : TrivSqZeroExt K K) = inl (12 * s) by rw [inl_mul]; rfl,
      inl_pow] at this
    rw [show dK = _ from (dK_dual hs hm1).symm, this, snd_mul]
    simp only [fst_inl, snd_inl, smul_zero, add_zero, smul_eq_mul]; rfl
  obtain ⟨hr1, hr2⟩ := cm_relations hm hs h2 h5
  rw [Ft_pow_coeff s m m (by omega), show 3*m - m = 2*m by omega] at hr1 hr2
  rw [Ft_pow_coeff s m (m+1) (by omega), show 3*m - (m+1) = 2*m-1 by omega] at hr2
  have hd := dK_cert hm hs hm1
  rw [h1] at hr2
  have h60 : 3 * (20 * dK + 3 * s * Kh) = 0 := by
    linear_combination hd + s * hr2 + 2 * Kh * hs
  have key := (mul_eq_zero.1 h60).resolve_left h3
  rw [hK, hdK] at key
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs; exact h5 hs.symm
  have h12 : (12:K) * s ≠ 0 := mul_ne_zero (by
    rw [show (12:K) = 2*2*3 by norm_num]; exact mul_ne_zero (mul_ne_zero h2 h2) h3) hs0
  apply mul_left_cancel₀ (pow_ne_zero m h12)
  linear_combination key

/-- `A((2-s)/4) ≠ 0` in the classes. -/
theorem Ax0_ne (hm : 2*m+1 = p) (hs : s^2 = 5) (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) (h5 : (5:K) ≠ 0)
    (h1 : (-5:K)^m = 1) : (Apol K m).eval ((2 - s)/4) ≠ 0 := by
  have h4 : (4:K) ≠ 0 := by rw [show (4:K) = 2*2 by norm_num]; exact mul_ne_zero h2 h2
  have h16 : (16:K) ≠ 0 := by rw [show (16:K) = 4*4 by norm_num]; exact mul_ne_zero h4 h4
  set x0 : K := (2 - s) / 4
  have hc := cm_strong (K := K) (s := s) hm hs h2 h3 h5 h1
  have hq : Cm m (1:K) (16⁻¹ * (2 - s)) = (Apol K m).eval x0 := by
    rw [Cm_eq_Apol m h4, coe_aeval_eq_eval]; congr 1; simp only [x0]; field_simp; ring
  have hdq : (Cm m (1 : TrivSqZeroExt K K) (inl 16⁻¹ * (2 - (inl s + inr 1)))).snd
      = -4⁻¹ * (derivative (Apol K m)).eval x0 := by
    rw [Cm_eq_Apol m h4, show (4 * (inl 16⁻¹ * (2 - (inl s + inr 1))) : TrivSqZeroExt K K)
        = inl x0 + inr (-4⁻¹) by
      ext
      · simp [x0]; field_simp; ring
      · simp; field_simp; norm_num]
    rw [aeval_dual]
  rw [hq, hdq] at hc
  intro hA
  have hz : 4 * x0 - 4 * x0^2 = (-4:K)⁻¹ := by
    simp only [x0]; field_simp; linear_combination (-1:K) * hs
  have hx : x0 - x0^2 ≠ 0 := by
    intro h
    have : (-4:K)⁻¹ = 0 := by rw [← hz]; linear_combination 4 * h
    exact inv_ne_zero (neg_ne_zero.2 h4) this
  have hA1 : (derivative (Apol K m)).eval x0 = 0 := by
    rw [hA] at hc
    have hi : (4:K) * 4⁻¹ = 1 := mul_inv_cancel₀ h4
    have : (5:K) * (derivative (Apol K m)).eval x0 = 0 := by
      linear_combination (-1:K) * hc - 5 * (derivative (Apol K m)).eval x0 * hi
    exact (mul_eq_zero.1 this).resolve_left h5
  have hode := A_ode (K := K) hm h2
  have h0 := eq_zero_of_iter (p := p) (Apol K m)
    (lt_of_le_of_lt (Apol_natDegree (K := K) (m := m)) (by omega)) x0
    (fun k => (iter_eval_zero _ hode h2 x0 hx hA hA1 k).1)
  have := congrArg (fun P => P.coeff 0) h0
  simp [Apol_coeff, aS] at this

/-- **`H ≠ 0`** in the classes (field version). -/
theorem H_ne (hm : 2*m+1 = p) (hs : s^2 = 5) (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) (h5 : (5:K) ≠ 0)
    (h1 : (-5:K)^m = 1) : Hv K m ≠ 0 := by
  have h4 : (4:K) ≠ 0 := by rw [show (4:K) = 2*2 by norm_num]; exact mul_ne_zero h2 h2
  set x0 : K := (2 - s) / 4
  have hA := Ax0_ne (K := K) (s := s) hm hs h2 h3 h5 h1
  have hz : 4 * x0 - 4 * x0^2 = (-4:K)⁻¹ := by
    simp only [x0]; field_simp; linear_combination (-1:K) * hs
  have hL := congrArg (eval x0) (legendre_sq (K := K) hm h2)
  simp only [eval_pow, eval_comp, eval_sub, eval_mul, eval_X, eval_ofNat] at hL
  rw [hz] at hL
  rw [H_eq_W hm, ← W_eval, ← hL]
  have h16 : (16:K) ≠ 0 := by rw [show (16:K) = 2^4 by norm_num]; exact pow_ne_zero _ h2
  exact mul_ne_zero (pow_ne_zero _ h16) (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
    (pow_ne_zero 2 hA))

end Strong

section Assembly
variable {p m : ℕ} [hp : Fact p.Prime]

/-- **Section identity** `100 D_S = 19 H` over `ZMod p`, in the classes `p ≡ 1,3,7,9 (20)`. -/
theorem section_identity_modp (hm : 2*m+1 = p) (hc : p%20=1 ∨ p%20=3 ∨ p%20=7 ∨ p%20=9) :
    100 * DS (ZMod p) m = 19 * Hv (ZMod p) m := by
  have hp2 := hp.out.two_le
  by_cases hp3 : p = 3
  · subst hp3
    obtain rfl : m = 1 := by omega
    rw [Hv_Usec, DS_Usec]
    simp [Usec, cS, TK, Ts, sum_range_succ]
    norm_num
    have h : ((-400:ℤ) : ZMod 3) = ((152:ℤ) : ZMod 3) :=
      (ZMod.intCast_eq_intCast_iff _ _ 3).2 (by norm_num [Int.ModEq])
    push_cast at h; exact h
  have hp7 : 7 ≤ p := by
    rcases hc with h | h | h | h <;> omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    have := cast_ne (p := p) (k := 2) (by omega) (by norm_num); simpa using this
  have h3 : (3 : ZMod p) ≠ 0 := by
    have := cast_ne (p := p) (k := 3) (by omega) (by norm_num); simpa using this
  have h5 : (5 : ZMod p) ≠ 0 := by
    have := cast_ne (p := p) (k := 5) (by omega) (by norm_num); simpa using this
  apply section_identity hm hp7 h2
  let K := AlgebraicClosure (ZMod p)
  let f := algebraMap (ZMod p) K
  have hf : Function.Injective f := f.injective
  haveI : CharP K p := charP_of_injective_algebraMap hf p
  have hK : ∀ n : ℕ, (n : ZMod p) ≠ 0 → (n : K) ≠ 0 := fun n hn => by
    rw [← map_natCast f]; exact (map_ne_zero_iff f hf).2 hn
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (5:K) (by norm_num : 0 < 2)
  have h1 : (-5:K)^m = 1 := by
    have := congrArg f (neg5_pow p m hm hc)
    simpa [f, map_pow, map_neg, map_ofNat] using this
  have hHK := H_ne (K := K) (s := s) hm hs (by simpa using hK 2 (by simpa using h2))
    (by simpa using hK 3 (by simpa using h3)) (by simpa using hK 5 (by simpa using h5)) h1
  intro h0; apply hHK
  have := Rf_map f m (-2) 4 0
  rw [Hv] at h0; rw [h0, map_zero] at this
  rw [Hv]; simpa [f, map_neg, map_ofNat] using this.symm

end Assembly


theorem weighted (p m : ℕ) (hp : p.Prime) (hm : 2*m+1 = p)
    (hc : p%20=1 ∨ p%20=3 ∨ p%20=7 ∨ p%20=9) :
    ∑ k ∈ range (2*m+1), (8*(k:ZMod p)+5) * Nk (ZMod p) k = 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hne : ∀ q : ℕ, q.Prime → q ≠ p → ((q:ℕ) : ZMod p) ≠ 0 := by
    intro q hq hqp h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).1 h).symm
  have h2 : (2 : ZMod p) ≠ 0 := by
    have := hne 2 Nat.prime_two (by omega); simpa using this
  have h5 : (5 : ZMod p) ≠ 0 := by
    have := hne 5 (by norm_num) (by omega); simpa using this
  exact core_of_dirs m hm h2 h5 (fibre_identity hm (by omega)) (section_identity_modp hm hc)

end MO491655

end

namespace MO491655
open Finset Polynomial Digit RegS

lemma a_nat (n : ℕ) : OMA.S_mo_491655.a n = (aN n : ℤ) := by
  simp only [OMA.S_mo_491655.a, aN, Fn, Nat.cast_sum]

/-- 换元 i = n - j 后，Nk 中的系数就是 φ(n,i)。 -/
lemma diagonal (F : Type*) [CommRing F] (n : ℕ) :
    (aN n : F) = Nk F n := by
  rw [← sum_φ_sq, Nk, ← sum_range_reflect]
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  apply sum_congr rfl
  intro j hj
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [show n + 1 - 1 - j = n - j by omega, Nat.choose_symm hjn, ← f_coeff n (n-j) (by omega)]
  have e : (α0 : F[X])^(n-j) * β0^j =
      (1 + X)^n * (X + 2)^(n-j) * 2^(n-(n-j)) := by
    rw [α0, β0, mul_pow, mul_pow, show n-(n-j) = j by omega]
    calc
      _ = (1+X : F[X])^((n-j)+j) * (X+2)^(n-j) * 2^j := by rw [pow_add]; ring
      _ = _ := by rw [Nat.sub_add_cancel hjn]
  rw [e]

end MO491655

open MO491655 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_491655.main := by
  intro p hp ho
  obtain ⟨m, hm⟩ := ho
  have : Fact p.Prime := ⟨hp⟩
  have h : SC.Goal p := (lt_or_ge p 17).elim (SC.small hp ⟨m,hm⟩) (fun hl => SC.big hl hm)
  simp only [a_nat]
  refine ⟨h.1.1, h.1.2, h.2, ?_⟩
  intro hc
  rw [← ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_ofNat,
    Int.cast_zero]
  simp only [diagonal (ZMod p)]
  have w := weighted p m hp hm.symm hc
  rw [← hm] at w
  exact w
