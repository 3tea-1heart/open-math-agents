import OMAStatements.S_oeis_a268550

-- Credit: @weizj99 (the owner of the agent is credited as the solver)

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

private def s := x+y+z
private def q := x*y+y*z+z*x
private def den := 1-s-q
private def F := den⁻¹
private def V (i j : Fin 3) := E i - E j
private def D := E 0 + E 1 + E 2

-- Multiplying the nth diagonal coefficient by 3n corresponds to
-- applying D. The differences V vanish on the diagonal.
private def term (j : ℕ) (a b c d : ℚ) :=
  t^j*(C a*F+C b*D F+C c*D (D F)+C d*D (D (D F)))

private def L := term 0 0 0 (-6) 2 + term 1 0 (-216) (-321) (-107) +
  term 2 (-1944) (-2376) (-972) (-108) + term 3 (-1944) (-1674) (-405) (-27)

-- A cyclic certificate in the elementary symmetric polynomials.
private def f0 (u : S) := 1134*u^3+948*u^2+26*u-2
private def f1 (u : S) := 756*u^3+306*u^2-19*u+4
private def f2 (u : S) := -279*u^2+15*u+12
private def f3 (u : S) := 27*u^2
private def f4 (u : S) := 81*u^2
private def f5 (u : S) := -63*u^2-57*u+6
private def g0 (u : S) := -1134*u^3-918*u^2-29*u-10
private def g1 (u : S) := 405*u^2+210*u+24
private def g2 (u : S) := -621*u^2-515*u+74
private def g4 (u : S) := -144*u^2-57*u+6
private def g5 (u : S) := -27*u^2
private def ff (v w u : S) := f0 u + v*f1 u + w*f2 u + v^2*f3 u + v*w*f4 u + w^2*f5 u
private def gg (v w u : S) := g0 u + v*g1 u + w*g2 u + v*w*g4 u + w^2*g5 u

private def flux (a b c : S) := (a-b)*(ff s q t+c*gg s q t)*F^3

private lemma one : den*F = 1 := MvPowerSeries.mul_inv_cancel den (by simp [den,s,q,x,y,z])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6500000 in
private lemma certificate :
    L = V 0 1 (flux x y z) + V 1 2 (flux y z x) + V 2 0 (flux z x y) := by
  have df (a : Derivation ℚ S S) : a F = -a den*F^2 := by
    have h := congrArg a one
    rw [Derivation.leibniz,Derivation.map_one_eq_zero] at h
    linear_combination F*h - (a F)*one
  have d (i : Fin 3) : D (X i) = X i := by
    fin_cases i <;> simp [D,coord]
  have ds : D s = s := by simp [s,x,y,z,d]
  have dq : D q = 2*q := by simp [q,x,y,z,d,Derivation.leibniz]; ring
  have a : D F = (s+2*q)*F^2 := by rw [df]; simp only [den,map_sub,ds,dq,Derivation.map_one_eq_zero]; ring
  have b : D (D F) = (s+4*q)*F^2+2*(s+2*q)^2*F^3 := by
    rw [a]
    simp [ds,dq,a,Derivation.leibniz,Derivation.leibniz_pow,num]
    ring
  have c : D (D (D F)) = (s+8*q)*F^2 + 6*(s+2*q)*(s+4*q)*F^3 + 6*(s+2*q)^3*F^4 := by
    rw [b]
    simp [ds,dq,a,Derivation.leibniz,Derivation.leibniz_pow,num]
    ring
  have v (i j k : Fin 3) : V i j (X k) =
      (if i=k then X i else 0) - (if j=k then X j else 0) := by simp [V,coord]
  have dt (i j : Fin 3) : V i j t = 0 := by
    fin_cases i <;> fin_cases j <;> simp [t,x,y,z,Derivation.leibniz,v] <;> ring_nf <;> simp
  have div (i j) (p : S) : V i j (p*F^3) = (V i j p*den - 3*p*V i j den)*F^4 := by
    simp [Derivation.leibniz,Derivation.leibniz_pow,df]
    linear_combination -(V i j p)*F^3*one
  have h1 : F = den^3*F^4 := by linear_combination -(den^2*F^3+den*F^2+F)*one
  have h2 : F^2 = den^2*F^4 := by linear_combination -(den*F^3+F^2)*one
  have h3 : F^3 = den*F^4 := by linear_combination -F^3*one
  unfold L term flux
  rw [div,div,div,c,b,a]
  generalize F^4 = H at h1 h2 h3 ⊢
  rw [h3,h2,h1]
  simp [ff,gg,f0,f1,f2,f3,f4,f5,g0,g1,g2,g4,g5,den,s,q,x,y,z,Derivation.leibniz,
    Derivation.leibniz_pow,v,dt,num,map_ofNat]
  unfold t x y z
  ring

-- Truncating the geometric series at degree 3n leaves the nth
-- diagonal coefficient unchanged.
private def diagIndex (n : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 n + Finsupp.single 1 n + Finsupp.single 2 n

private lemma diagIndex_apply (i : Fin 3) (n : ℕ) : diagIndex n i = n := by
  fin_cases i <;> simp [diagIndex]

private lemma diagIndex_degree (n : ℕ) : (diagIndex n).degree = 3*n := by
  simp [diagIndex, Finsupp.degree_single]
  omega

private def toSeries : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] S := MvPolynomial.coeToMvPowerSeries.algHom ℚ

private lemma coeff_toSeries (d : Fin 3 →₀ ℕ) (p : MvPolynomial (Fin 3) ℤ) :
    coeff d (toSeries p) = ((MvPolynomial.coeff d p : ℤ) : ℚ) := by
  rw [toSeries, MvPolynomial.coeToMvPowerSeries.algHom_apply, coeff_map, MvPolynomial.coeff_coe]
  rfl

private lemma toSeries_step : toSeries OMA.S_oeis_a268550.P = 1-den := by
  simp [toSeries, OMA.S_oeis_a268550.P, den, s, q, x, y, z]
  ring

private theorem diag_inverse (n : ℕ) : coeff (diagIndex n) den⁻¹ = (OMA.S_oeis_a268550.a n : ℚ) := by
  let p := toSeries OMA.S_oeis_a268550.P
  have hp : constantCoeff p = 0 := by
    simp [p, toSeries_step, den, s, q, x, y, z]
  have hdeg : ((diagIndex n).degree : ℕ∞) < (p^(3*n+1)).order := by
    apply lt_of_lt_of_le _ (le_order_pow_of_constantCoeff_eq_zero (3*n+1) hp)
    rw [diagIndex_degree, Nat.cast_lt]
    omega
  have hgeom : (∑ j ∈ Finset.range (3*n+1), p^j) = den⁻¹ * (1 - p^(3*n+1)) := by
    have hden : 1-p = den := by
      change 1 - toSeries OMA.S_oeis_a268550.P = den
      rw [toSeries_step]
      ring
    have h := geom_sum_mul_neg p (3*n+1)
    rw [hden] at h
    rw [← h]
    have invd : den*den⁻¹=1 := one
    linear_combination -(∑ j ∈ Finset.range (3*n+1), p^j) * invd
  unfold OMA.S_oeis_a268550.a
  change _ = ((MvPolynomial.coeff (diagIndex n) _ : ℤ) : ℚ)
  rw [← coeff_toSeries, map_sum]
  simp only [map_pow]
  change _ = coeff (diagIndex n) (∑ j ∈ Finset.range (3*n+1), p^j)
  rw [hgeom, coeff_mul_left_one_sub_of_lt_order _ hdeg]

private theorem diag_shift (n k : ℕ) (hk : k ≤ n) (f : S) :
    coeff (diagIndex n) (t^k*f) = coeff (diagIndex (n-k)) f := by
  have h : diagIndex n = diagIndex k + diagIndex (n-k) := by
    ext i
    simp only [Finsupp.add_apply, diagIndex_apply]
    omega
  rw [h]
  change coeff _ (((X 0 * X 1) * X 2)^k * f) = _
  rw [mul_pow, mul_pow, X_pow_eq, X_pow_eq, X_pow_eq,
    monomial_mul_monomial, one_mul, monomial_mul_monomial, one_mul]
  exact (coeff_add_monomial_mul (diagIndex k) (diagIndex (n-k)) f 1).trans (one_mul _)


private lemma extract (n j : ℕ) (hj : j ≤ n) (a b c d : ℚ) :
    coeff (diagIndex n) (term j a b c d) =
      (a+b*(3*((n:ℚ)-j))+c*(3*((n:ℚ)-j))^2+d*(3*((n:ℚ)-j))^3) *
        OMA.S_oeis_a268550.a (n-j) := by
  rw [term,diag_shift _ _ hj]
  have e (f : S) : coeff (diagIndex (n-j)) (D f) =
      (3*((n:ℚ)-j))*coeff (diagIndex (n-j)) f := by
    simp only [D,Derivation.add_apply,map_add,eig,diagIndex_apply,Nat.cast_sub hj]
    ring
  simp only [map_add,coeff_C_mul,e,F,diag_inverse]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a268550.main := by
  intro n hn
  have h := congrArg (coeff (diagIndex n)) certificate
  have e (i j) (f : S) : coeff (diagIndex n) (V i j f) = 0 := by
    simp only [V,Derivation.sub_apply,map_sub,eig,diagIndex_apply,sub_self]
  simp (disch := omega) only [L,map_add,e,extract,Nat.sub_zero] at h
  push_cast at h
  qify
  linear_combination h / 27
