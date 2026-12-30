import OMAStatements.S_oeis_a268551

open OMA.S_oeis_a268551
noncomputable section
open MvPowerSeries

private abbrev S := MvPowerSeries (Fin 3) ℚ
private abbrev x : S := X 0
private abbrev y : S := X 1
private abbrev z : S := X 2
private def t : S := x*y*z
private def E (i : Fin 3) : Derivation ℚ S S := (X i : S) • (pderiv ℚ i : Derivation ℚ S S)

private lemma num (D : Derivation ℚ S S) (n : ℕ) [n.AtLeastTwo] :
    D (no_index (OfNat.ofNat n) : S) = 0 := D.map_natCast n

private lemma coord (i j : Fin 3) : E i (X j) = if i=j then X i else 0 := by
  by_cases h : i=j
  · subst j; simp [E]
  simp [E,h,pderiv_X_of_ne,Ne.symm h]

private lemma eig (i : Fin 3) (d : Fin 3 →₀ ℕ) (f : S) :
    coeff d (E i f) = (d i : ℚ)*coeff d f := by
  change coeff d (monomial (Finsupp.single i 1) 1 * pderiv ℚ i f) = _
  rw [coeff_monomial_mul]
  split_ifs with h
  · rw [one_mul,coeff_pderiv,tsub_add_cancel_of_le h]
    have u := h i
    simp only [Finsupp.single_eq_same] at u
    simp only [Finsupp.coe_tsub,Pi.sub_apply,Finsupp.single_eq_same,Nat.cast_sub u,Nat.cast_one]
    ring
  · have e : d i = 0 := by
      by_contra! ne
      apply h
      intro j
      by_cases b : i=j
      · subst j; simpa using Nat.one_le_iff_ne_zero.mpr ne
      simp [Ne.symm b]
    simp [e]

-- At a coefficient (n+2,n+2,n), both V₀ and V₁ act as multiplication by 2.
private def V (i : Fin 3) := E i - E 2
private def F := den⁻¹
private def d (n s : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 (n+s) + Finsupp.single 1 (n+s) + Finsupp.single 2 n

-- A shifted quadratic in the third Euler derivative.
private def term (j : ℕ) (p q r : ℚ) : S :=
  x^2*y^2*t^j*(C p*E 2 (E 2 F) + C q*E 2 F + C r*F)

private def b (n j : ℕ) : ℚ := if j ≤ n then a (n-j) else 0

private lemma extract (n j : ℕ) (p q r : ℚ) :
    coeff (d n 2) (term j p q r) =
      (p*((n:ℚ)-j)^2 + q*(n-j) + r) * b n j := by
  have h : x^2*y^2*t^j = monomial (d j 2) 1 := by
    rw [show x^2*y^2*t^j=x^(j+2)*y^(j+2)*z^j by unfold t; ring]
    simp only [x,y,z,X_pow_eq,monomial_mul_monomial,one_mul,d]
  have u : d j 2 ≤ d n 2 ↔ j ≤ n := by
    constructor
    · intro w
      simpa [d] using w 2
    · intro w i
      fin_cases i <;> simp [d,w]
  have v : d n 2 - d j 2 = d (n-j) 0 := by
    ext i; fin_cases i <;> simp [d]
  rw [term,h,coeff_monomial_mul]
  simp only [u,b]
  split_ifs with hj
  · rw [one_mul,v]
    simp only [map_add,coeff_C_mul,eig,show d (n-j) 0 2=n-j by simp [d],Nat.cast_sub hj]
    change _ = _ * coeff (d (n-j) 0) F
    ring
  simp

-- The two certificates differ by exchanging x and -y.
private def A2_0 (T w : S) : S :=
  -2*T - 8*T*w + 4*T*w^2 + 30*T^2 + 4*T^2*w + 2*T^2*w^2
    + 8*T^3 - 4*T^3*w + 4*T^3*w^2 - 28*T^4 + 8*T^4*w

private def A2_1 (T w : S) : S :=
  -1 + 4*w - 3*w^2 + 8*T - 64*T*w - 52*T*w^2
    + 28*T^2 + 20*T^2*w - 18*T^2*w^2
    - 52*T^3 + 56*T^3*w + 24*T^3*w^2
    - 67*T^4 + 4*T^4*w + T^4*w^2

private def A2_2 (T w : S) : S :=
  2 - 28*w - 22*w^2 - 28*T - 136*T*w - 136*T*w^2
    - 96*T^2 - 80*T^2*w - 64*T^2*w^2
    - 84*T^3 - 20*T^3*w + 24*T^3*w^2 - 32*T^4*w

private def A2_3 (T w : S) : S :=
  -5 - 11*w^2 + 24*T - 68*T*w^2 - 2*T^2 - 32*T^2*w^2
    - 48*T^3 + 12*T^3*w^2 - T^4 + 4*T^4*w - T^4*w^2

private def A2_4 (T _w : S) : S :=
  4 + 2*T + 4*T^2

private def A (T x y : S) : S :=
  A2_0 T y + A2_1 T y*x + A2_2 T y*x^2 + A2_3 T y*x^3 + A2_4 T y*x^4

private def U := y*t*A t x y*F^2
private def W := -(x*t*A t (-y) (-x))*F^2
private def L := term 0 (-1) 0 0 + term 1 51 50 11 + term 2 52 152 68 +
   term 3 (-52) 48 32 + term 4 (-51) (-52) (-12) + term 5 1 2 1

-- Clear the common denominator of the differential identity.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 5500000 in
private lemma certificate :
    2*L = (V 0 U-2*U) + (V 1 W-2*W) := by
  have one : den*F=1 := MvPowerSeries.mul_inv_cancel den (by simp [den])
  have df (D : Derivation ℚ S S) : D F = -D den * F^2 := by
    have h := congrArg D one
    rw [Derivation.leibniz,Derivation.map_one_eq_zero] at h
    linear_combination F*h - (D F)*one
  have sq : F^2 = den*F^3 := by linear_combination -F^2*one
  have lin : F = den^2*F^3 := by linear_combination -(F+den*F^2)*one
  have dd : E 2 (E 2 den) = E 2 den := by
    simp [den,Derivation.leibniz,coord]
  have d2 : E 2 (E 2 F) = 2*(E 2 den)^2*F^3 - E 2 den*F^2 := by
    rw [df]
    simp [Derivation.leibniz,Derivation.leibniz_pow,dd,df]
    ring
  have flux (i) (p : S) : V i (p*F^2)-2*(p*F^2) =
      ((V i p - 2*p)*den - 2*p*V i den)*F^3 := by
    simp [Derivation.leibniz,Derivation.leibniz_pow,df]
    linear_combination (V i p - 2*p)*sq
  have vs (i j : Fin 3) : V i (X j) = (if i=j then X i else 0) - (if 2=j then X 2 else 0) := by
    simp [V,coord]
  have dt (i : Fin 3) : V i t = 0 := by
    fin_cases i <;> simp [t,x,y,z,Derivation.leibniz,vs] <;> ring
  unfold L U W term
  rw [flux,flux,d2,df (E 2)]
  generalize F^3 = H at lin sq ⊢
  rw [sq,lin]
  simp [A,A2_0,A2_1,A2_2,A2_3,A2_4,den,x,y,Derivation.leibniz,
    Derivation.leibniz_pow,vs,dt,coord,num,map_ofNat]
  unfold t x y z
  ring

private lemma ode (n : ℕ) :
    (-1:ℚ)*((n:ℚ)-0)^2*b n 0
    + (51*((n:ℚ)-1)^2+50*((n:ℚ)-1)+11)*b n 1
    + (52*((n:ℚ)-2)^2+152*((n:ℚ)-2)+68)*b n 2
    + (-52*((n:ℚ)-3)^2+48*((n:ℚ)-3)+32)*b n 3
    + (-51*((n:ℚ)-4)^2-52*((n:ℚ)-4)-12)*b n 4
    + (((n:ℚ)-5)^2+2*((n:ℚ)-5)+1)*b n 5 = 0 := by
  have e := congrArg (coeff (d n 2)) certificate
  simp only [L,V,Derivation.sub_apply,map_add,map_sub,two_mul,eig,extract] at e
  simp [d] at e
  linear_combination e/2

-- Consecutive values of the requested expression differ by a
-- multiple of the coefficient identity, including at the origin.
private def R (m : ℕ) : ℚ :=
  let n := (m:ℚ)
  n^2*(n-2)*b m 0 + (-50*n^3+149*n^2-109*n+21)*b m 1 -
    (2*n-3)*(51*n^2-153*n+91)*b m 2 + (-50*n^3+301*n^2-565*n+315)*b m 3 +
    (n-1)*(n-3)^2*b m 4

private lemma zeroR (n : ℕ) : R n = 0 := by
  induction n with
  | zero => norm_num [R,b]
  | succ n ih =>
    have h (j) : b n j = b (n+1) (j+1) := by simp [b]
    have k := ode (n+1)
    dsimp only [R] at ih ⊢
    simp only [h] at ih
    push_cast at k ⊢
    linear_combination ih - ((n:ℚ)-1)*k

theorem OMA.solution : type_of% @OMA.S_oeis_a268551.main := by
  intro n h
  simpa (disch := omega) only [R,b,if_pos,Nat.sub_zero] using zeroR n
