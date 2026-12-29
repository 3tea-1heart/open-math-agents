import OMAStatements.S_oeis_a274377

open OMA.S_oeis_a274377 PowerSeries

noncomputable section
private abbrev S := ℚ⟦X⟧
private abbrev D := derivative ℚ
private def L (y : S) := logOnePlus.subst y
private def E (y : S) := (1+y)*L y
private def F (y : S) := (PowerSeries.exp ℚ).subst (E y)

private lemma logZero {y : S} (h : constantCoeff y = 0) :
    constantCoeff (L y) = 0 :=
  constantCoeff_subst_eq_zero h _ (by rw [← coeff_zero_eq_constantCoeff_apply];simp [logOnePlus])

private lemma dL {y : S} (h : constantCoeff y = 0) : (1+y)*D (L y) = D y := by
  have p : (1+X)*D logOnePlus = 1 := by
    rw [add_mul,one_mul]
    ext n
    cases n with
    | zero => rw [map_add,coeff_zero_X_mul,coeff_derivative];norm_num [logOnePlus]
    | succ n =>
      simp [D,coeff_succ_X_mul,coeff_derivative,logOnePlus,coeff_one,pow_succ]
      field_simp
      ring
  have g := HasSubst.of_constantCoeff_zero' h
  have q := congrArg (subst y) p
  have o : subst y (1:S) = 1 := by rw [← coe_substAlgHom g,map_one]
  rw [subst_mul g,subst_add g,o,subst_X g] at q
  rw [L,D,derivative_subst g,← mul_assoc,q,one_mul]

private lemma ez {y : S} (h : constantCoeff y = 0) : constantCoeff (E y) = 0 := by
  simp [E,logZero h]

private lemma dF {y : S} (h : constantCoeff y = 0) :
    D (F y) = F y*((1+L y)*D y) := by
  rw [F,D,derivative_subst (HasSubst.of_constantCoeff_zero' (ez h)),derivative_exp]
  congr 1
  rw [E,D.leibniz]
  simp only [smul_eq_mul,map_add,D.map_one_eq_zero,zero_add,dL h]
  ring

private lemma scale (U V : S) (h : constantCoeff U = 0) :
    rescale (-1 : ℚ) (V.subst U) = V.subst (rescale (-1 : ℚ) U) := by
  rw [rescale_eq_subst,subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' h)
    (HasSubst.smul_X' _) V,rescale_eq_subst]

-- Logarithmic differentiation avoids constructing a compositional inverse.
private lemma dnum : D 2 = 0 := by
  simp [← one_add_one_eq_two]

private lemma ode (A : S) (ha : IsEGF A) :
    (2+L (A-1)+L (-(A-1)))*D (A-1) = 2 := by
  let y := A-1
  have h : constantCoeff y = 0 := by simp [y,ha.1]
  have e : rescale (-1 : ℚ) y = -y := by
    ext n
    rw [coeff_rescale,map_neg]
    obtain ⟨k,rfl|rfl⟩ : ∃ k, n=2*k ∨ n=2*k+1 := ⟨n/2,by omega⟩
    · by_cases z : k=0
      · simp [z,coeff_zero_eq_constantCoeff_apply,h]
      simp [y,ha.2.1 k (by omega),coeff_one,z]
    simp [pow_add,pow_mul]
  have t : F y = (PowerSeries.exp ℚ).subst (2*X) * F (-y) := by
    have p : F y = selfPow A := by simp [F,E,L,y,selfPow]
    have q := ha.2.2
    rw [← p,rescale_eq_subst,smul_eq_C_mul,map_ofNat] at q
    unfold F at *
    rw [scale _ _ (ez h),E,map_mul,map_add,map_one,L,scale _ _ h,e] at q
    exact q
  have ne : F y ≠ 0 := by
    rw [F,← coe_substAlgHom (HasSubst.of_constantCoeff_zero' (ez h))]
    exact ((isUnit_exp ℚ).map _).ne_zero
  have dt := congrArg D t
  rw [dF h,D.leibniz,dF (by simp [h]),derivative_subst
    (HasSubst.of_constantCoeff_zero' (by simp)),derivative_exp,map_neg] at dt
  simp only [smul_eq_mul,D.leibniz,dnum,derivative_X,mul_zero,add_zero,mul_one] at dt
  apply mul_left_cancel₀ ne
  change F y * ((2+L y+L (-y))*D y) = _
  rw [t] at dt ⊢
  linear_combination dt

private lemma system (y : S) (h : constantCoeff y = 0)
    (p : (2+L y+L (-y))*D y = 2) :
    constantCoeff (D y) = 1 ∧ D (D y) = y*(D y)^3*(1-y^2)⁻¹ := by
  have m : constantCoeff (-y) = 0 := by simp [h]
  have ct : constantCoeff (2:S) = 2 := by rw [← one_add_one_eq_two,map_add,map_one,one_add_one_eq_two]
  constructor
  · have t := congrArg (constantCoeff (R:=ℚ)) p
    simp [ct,logZero h,logZero m] at t
    linarith
  have q := congrArg D p
  simp only [D.leibniz,smul_eq_mul,map_add,dnum] at q
  have g := dL m
  rw [map_neg] at g
  have r : (1-y^2)*D (D y) = y*(D y)^3 := by
    apply mul_left_cancel₀ (show (2:S) ≠ 0 by intro a; have := congrArg (constantCoeff (R:=ℚ)) a; rw [ct,map_zero] at this; exact (by norm_num : (2:ℚ) ≠ 0) this)
    linear_combination
      D y*(1-y^2)*q - (1-y^2)*D (D y)*p -
      (D y)^2*(1-y)*dL h - (D y)^2*(1+y)*g
  rw [← r,mul_comm (1-y^2),mul_assoc,PowerSeries.mul_inv_cancel _ (by simp [h]),mul_one]

-- Index 1 denotes integral exponential coefficients, and 10 denotes
-- coefficients divisible by 10. These four generators suffice for the latter.
private inductive T (y b c : S) : ℕ → S → Prop
  | Y : T y b c 1 y
  | B : T y b c 1 b
  | R : T y b c 1 c
  | num (n : ℕ) : T y b c 1 (n:S)
  | add {k x z} : T y b c k x → T y b c k z → T y b c k (x+z)
  | sub {k x z} : T y b c k x → T y b c k z → T y b c k (x-z)
  | mul {k x z} : T y b c 1 x → T y b c k z → T y b c k (x*z)
  | pow {x} : T y b c 1 x → (n : ℕ) → T y b c 1 (x^n)
  | ten : T y b c 10 10
  | sq : T y b c 10 (5*y^2)
  | fifth : T y b c 10 (2*y^5)
  | diff : T y b c 10 (2*(b^5-1))

variable {y b c x : S} {k : ℕ}

private lemma T.start (hy : constantCoeff y = 0) (hb : constantCoeff b = 1)
    (hc : constantCoeff c = 1) (p : T y b c k x) :
    ∃ z : ℤ, constantCoeff x = k*(z : ℚ) := by
  induction p with
  | add _ _ a b =>
    obtain ⟨u,hu⟩ := a
    obtain ⟨v,hv⟩ := b
    exact ⟨u+v,by rw [map_add,hu,hv,Int.cast_add,mul_add]⟩
  | sub _ _ a b =>
    obtain ⟨u,hu⟩ := a
    obtain ⟨v,hv⟩ := b
    exact ⟨u-v,by rw [map_sub,hu,hv,Int.cast_sub,mul_sub]⟩
  | mul _ _ a b =>
    obtain ⟨u,hu⟩ := a
    obtain ⟨v,hv⟩ := b
    exact ⟨u*v,by rw [map_mul,hu,hv,Int.cast_mul,Nat.cast_one];ring⟩
  | pow _ n a =>
    obtain ⟨u,hu⟩ := a
    exact ⟨u^n,by simp [hu]⟩
  | num n => exact ⟨n,by simp⟩
  | ten => exact ⟨1,by rw [show (10:S) = ((10:ℕ):S) by rfl,map_natCast];norm_num⟩
  | B | R => exact ⟨1,by simp [*]⟩
  | _ => exact ⟨0,by simp [*]⟩

private lemma T.step (a : D y = b) (d : D b = y*b^3*c)
    (e : D c = 2*y*b*c^2) (p : T y b c k x) : T y b c k (D x) := by
  induction p with
  | Y => rw [a]; exact .B
  | B => rw [d]; exact .mul (.mul .Y (.pow .B 3)) .R
  | R => rw [e]; exact .mul (.mul (.mul (.num 2) .Y) .B) (.pow .R 2)
  | num n => rw [D.map_natCast,← Nat.cast_zero]; exact .num 0
  | add _ _ u v => rw [map_add]; exact .add u v
  | sub _ _ u v => rw [map_sub]; exact .sub u v
  | @mul i x z f g u v =>
    rw [D.leibniz,smul_eq_mul,smul_eq_mul,mul_comm z (D x)]
    exact .add (.mul f v) (.mul u g)
  | pow f n u =>
    rw [D.leibniz_pow,nsmul_eq_mul,smul_eq_mul]
    exact .mul (.num n) (.mul (.pow f _) u)
  | ten =>
    rw [show D 10 = 0 from D.map_natCast 10,← sub_self (10:S)]
    exact .sub .ten .ten
  | sq =>
    rw [show D (5*y^2) = y*b*10 by
      rw [D.leibniz,D.leibniz_pow,a,show D 5 = 0 from D.map_natCast 5];simp [smul_eq_mul];ring]
    exact .mul (.mul .Y .B) .ten
  | fifth =>
    rw [show D (2*y^5) = y^4*b*10 by
      rw [D.leibniz,D.leibniz_pow,a,dnum];simp [smul_eq_mul];ring]
    exact .mul (.mul (.pow .Y _) .B) .ten
  | diff =>
    rw [show D (2*(b^5-1)) = b^4*(y*b^3*c)*10 by
      rw [D.leibniz,map_sub,D.leibniz_pow,d,dnum];simp [smul_eq_mul];ring]
    exact .mul (.mul (.pow .B _) (.mul (.mul .Y (.pow .B _)) .R)) .ten

-- A fifth derivative identity gives a step of four at *every* order.
set_option maxHeartbeats 2400000 in
private lemma fifthStep (a : D y = b) (d : D b = y*b^3*c)
    (e : D c = 2*y*b*c^2) (u : (1-y^2)*c = 1) :
    T y b c 10 (D (D (D (D b))) - 6*b) := by
  let v := y^2*c
  have db : D (D b) = b^4*c + 2*b^4*c^2*y^2 + 3*b^5*c^2*y^2 := by
    rw [d]
    simp only [D.leibniz,D.leibniz_pow,a,d,e,nsmul_eq_mul,smul_eq_mul]
    norm_num
    ring
  have d3 : D (D (D b)) = 15*b^7*c^3*y^3+20*b^6*c^3*y^3+10*b^6*c^2*y+
      8*b^5*c^3*y^3+6*b^5*c^2*y := by
    rw [db]
    simp only [D.leibniz,D.leibniz_pow,map_add,a,d,e,nsmul_eq_mul,smul_eq_mul,
      dnum,show D 3 = 0 from D.map_natCast 3]
    norm_num
    ring
  have eq : D (D (D (D b))) - 6*b =
      (b^7*c^2*(1+13*v+(16+21*b)*v^2)+b^6*c^4*(6*y^2-3*y^4))*10 +
      (21*b^8*c^3*(1+b*v))*(5*y^2) +
      (b^6*c^4*(12*y-3*y^3))*(2*y^5) + (3*b)*(2*(b^5-1)) := by
    rw [d3]
    simp only [D.leibniz,D.leibniz_pow,map_add,a,d,e,nsmul_eq_mul,smul_eq_mul,v,
      show D 15 = 0 from D.map_natCast 15,show D 20 = 0 from D.map_natCast 20,
      show D 10 = 0 from D.map_natCast 10,show D 8 = 0 from D.map_natCast 8,
      show D 6 = 0 from D.map_natCast 6]
    norm_num
    linear_combination b^6*(6*((1-y^2)^3*c^3+(1-y^2)^2*c^2+(1-y^2)*c+1)
      - 6*c^2*((1-y^2)*c+1) - 48*y^2*c^3)*u
  rw [eq]
  have hv : T y b c 1 v := .mul (.pow .Y _) .R
  have ho : T y b c 1 1 := by rw [← Nat.cast_one (R:=S)];exact .num 1
  repeat first | exact T.ten | exact T.sq | exact T.fifth | exact T.diff | exact hv | exact ho
               | exact T.Y | exact T.B | exact T.R | apply T.add | apply T.sub | apply T.mul
               | apply T.pow | apply T.num

private lemma shifts (a : D y = b) (d : D b = y*b^3*c)
    (e : D c = 2*y*b*c^2) (u : (1-y^2)*c = 1) (hy : constantCoeff y = 0)
    (hb : constantCoeff b = 1) (hc : constantCoeff c = 1) (n : ℕ) :
    ∃ z : ℤ, constantCoeff (D^[2*n] b) = z ∧ z % 5 = 1 ∧ (1 < n → z % 10 = 6) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => exact ⟨1,by simpa using hb,by decide,by omega⟩
    | 1 =>
      refine ⟨1,?_,by decide,by omega⟩
      change constantCoeff (D (D b)) = _
      rw [d,mul_assoc,D.leibniz,a]
      simp [smul_eq_mul,hy,hb,hc]
    | n+2 =>
      obtain ⟨z,hz,hr,_⟩ := ih n (by omega)
      have H (k : ℕ) : T y b c 10 (D^[k+4] b - 6*D^[k] b) := by
        induction k with
        | zero => exact fifthStep a d e u
        | succ k ih =>
          have r := T.step a d e ih
          rw [map_sub,D.leibniz,show D 6 = 0 from D.map_natCast 6] at r
          simpa only [smul_eq_mul,mul_zero,add_zero,Function.iterate_succ_apply'] using r
      obtain ⟨w,hw⟩ := T.start hy hb hc (H (2*n))
      rw [map_sub,map_mul,hz,show constantCoeff (6:S) = 6 from map_natCast (constantCoeff (R:=ℚ)) 6] at hw
      refine ⟨6*z+10*w,?_,by omega,by omega⟩
      rw [show 2*(n+2)=2*n+4 by omega]
      push_cast at hw ⊢
      linear_combination hw

theorem OMA.solution : type_of% @OMA.S_oeis_a274377.main := by
  intro A ha n hn
  let y := A-1
  let b := D y
  let c := (1-y^2)⁻¹
  have hy : constantCoeff y = 0 := by simp [y,ha.1]
  have hc : constantCoeff c = 1 := by simp [c,constantCoeff_inv,hy]
  have u : (1-y^2)*c = 1 := PowerSeries.mul_inv_cancel _ (by simp [hy])
  have e : D c = 2*y*b*c^2 := by
    dsimp only [b,c,D]
    rw [derivative_inv',map_sub,D.leibniz_pow]
    simp [smul_eq_mul]
    ring
  obtain ⟨hb,d⟩ := system y hy (ode A ha)
  obtain ⟨z,hz,_,r⟩ := shifts rfl d e u hy hb hc n
  refine ⟨z,?_,r hn⟩
  rw [← constantCoeff_iterate_derivative,Function.iterate_succ_apply]
  have : D A = b := by simp [b,y]
  rw [this]
  exact hz

end
