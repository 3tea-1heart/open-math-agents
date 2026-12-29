import OMAStatements.S_oeis_a392976

open OMA.S_oeis_a392976 PowerSeries
noncomputable section

private def Q : ℤ⟦X⟧ := (1-X^2)^2-X
private def V := Q.invOfUnit 1
private lemma unitQ : Q*V=1 := mul_invOfUnit _ _ (by simp [Q])
private lemma shape : P=X*Q := rfl
private lemma dp : d⁄dX ℤ P = Q+X*d⁄dX ℤ Q := by
  rw [shape,Derivation.leibniz,derivative_X,smul_eq_mul,smul_eq_mul]
  ring

private lemma theta (n : ℕ) (Y : ℤ⟦X⟧) :
    coeff n (X*d⁄dX ℤ Y) = n*coeff n Y := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul,coeff_derivative];push_cast;ring

-- Integration by parts in the coefficient of X^n.
private lemma parts (n : ℕ) (T : ℤ⟦X⟧) :
    coeff n ((P*d⁄dX ℤ T + (Q-((n:ℤ⟦X⟧)+1)*d⁄dX ℤ P)*T)*V^(n+2)) = 0 := by
  have h := congrArg (derivative ℤ) unitQ
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.map_one_eq_zero] at h
  have d : d⁄dX ℤ V = -V^2*d⁄dX ℤ Q := by
    linear_combination V*h - d⁄dX ℤ V*unitQ
  suffices e : (P*d⁄dX ℤ T + (Q-((n:ℤ⟦X⟧)+1)*d⁄dX ℤ P)*T)*V^(n+2) =
      X*d⁄dX ℤ (T*V^(n+1)) - C (n:ℤ)*(T*V^(n+1)) by
    rw [e,map_sub,theta,coeff_C_mul,sub_self]
  rw [dp,shape,Derivation.leibniz,Derivation.leibniz_pow,d]
  simp only [smul_eq_mul,Nat.add_sub_cancel,map_natCast,pow_succ]
  linear_combination V^(n+1)*(X*d⁄dX ℤ T-n*T)*unitQ

private lemma diagonal (n : ℕ) :
    coeff (n+1) (d⁄dX ℤ P * V^(n+2)) = 0 := by
  have h := parts (n+1) Q
  have e : (P*d⁄dX ℤ Q + (Q-(((n+1:ℕ):ℤ⟦X⟧)+1)*d⁄dX ℤ P)*Q)*V^(n+1+2) =
      -C ((n+1:ℕ):ℤ) * (d⁄dX ℤ P*V^(n+2)) := by
    rw [dp,shape,map_natCast,pow_succ V (n+2)]
    linear_combination -((n+1:ℕ):ℤ⟦X⟧)*(Q+X*d⁄dX ℤ Q)*V^(n+2)*unitQ
  rw [e,neg_mul,map_neg,neg_eq_zero,coeff_C_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

private lemma hs : HasSubst P := HasSubst.of_constantCoeff_zero' (by simp [P])
private lemma changeVar (n : ℕ) (Y : ℤ⟦X⟧) :
    coeff n (substAlgHom hs Y * (d⁄dX ℤ P * V^(n+1))) = coeff n Y := by
  have c (z : ℤ) : substAlgHom hs (C z) = C z := (substAlgHom hs).commutes z
  induction n generalizing Y
  all_goals
    obtain ⟨Z,e⟩ := X_dvd_iff.mpr (show constantCoeff (Y-C (constantCoeff Y))=0 by simp)
    rw [sub_eq_iff_eq_add.mp e,map_add,map_mul (substAlgHom hs),substAlgHom_X,c,add_mul,map_add,map_add,coeff_C_mul]
  · simp [shape,V,Q,constantCoeff_invOfUnit]
  rename_i n ih
  rw [diagonal,mul_zero,add_zero,coeff_succ_X_mul,coeff_C,if_neg (by omega),add_zero,
    show P*substAlgHom hs Z*(d⁄dX ℤ P*V^(n+1+1)) =
      X*(substAlgHom hs Z*(d⁄dX ℤ P*V^(n+1))) by
        rw (occs:=.pos [1]) [shape]
        rw [pow_succ V (n+1)]
        linear_combination X*substAlgHom hs Z*d⁄dX ℤ P*V^(n+1)*unitQ,
    coeff_succ_X_mul,ih]

private lemma extractCoeff (n j : ℕ) (h : j ≤ n) :
    coeff n (P^j*(d⁄dX ℤ P*V^(n+2))) = a (n-j) := by
  have r : substAlgHom hs R = X := by
    rw [coe_substAlgHom]
    exact subst_substInvOfIsUnit_left P (by simp [P]) _
  have e := changeVar (n+1) (X^j*R)
  rw [map_mul (substAlgHom hs),map_pow (substAlgHom hs),substAlgHom_X,r,
    mul_comm _ X,mul_assoc,coeff_succ_X_mul,coeff_X_pow_mul',if_pos (by omega),
    show n+1-j=n-j+1 by omega] at e
  exact e


-- T is chosen so that applying the operator in parts gives P' times
-- the six polynomials of the recurrence evaluated at P.
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : type_of% @OMA.S_oeis_a392976.main := by
  intro n hn
  let z : ℤ := n
  let T : ℤ⟦X⟧ :=
    C (-283*(z-2)*(z-1)*(z+1)*(83022305213*z-178385058984))*X^0 +
    C ((z-2)*(73180721424774*z^3-294157117991399*z^2+342836007359359*z+50482971692472))*X^1 +
    C (333565257103488*z^4-1547309964859818*z^3+1832854205846114*z^2-54123935322976*z-220300397796396)*X^2 +
    C (z*(z*(z*(4243177937337356-575518684017352*z)-12993507985190552)+19216862091119992)-11081115645057108)*X^3 +
    C (z*(z*(z*(11553152694856080-2451442694735321*z)-12323722545874917)-7055413009838846)+10164580501899840)*X^4 +
    C (719277385777912*z^4-14625908268151424*z^3+81882489321554860*z^2-177180092962331264*z+132292640600494200)*X^5 +
    C (7527986709070492*z^4-37690831907756902*z^3+49746883987873648*z^2-1233906269890566*z-13995236421132648)*X^6 +
    C (1081508256254456*z^4+46675875306712616*z^3-365448107400939962*z^2+886572070173207358*z-705123780942754740)*X^7 +
    C (z*(z*(z*(94725727351915668-13156578298469383*z)-289180867670927969)+485600502392830824)-371375109952554876)*X^8 +
    C (-1060402892608240*z^4-134718142391575235*z^3+1006391035164357905*z^2-2447818173645010056*z+1978297536316482732)*X^9 +
    C (20792015150036652*z^4-253489426251073680*z^3+1205121934047415944*z^2-2588046228259714488*z+2087650921826713716)*X^10 +
    C (z*(z*(z*(217081160190221894-2991936695106700*z)-1491612485422243020)+3582096167155302510)-2910162104150614296)*X^11 +
    C (z*(z*(z*(532562346786050134-35701052842822410*z)-2782498184140884664)+6206885760741502360)-5058825938937915312)*X^12 +
    C (275745173261430*z^4-119955018205345093*z^3+873904101478379977*z^2-2132881674503675200*z+1734307058774470740)*X^13 +
    C (47522550463906250*z^4-710396581366559810*z^3+3722108032030426836*z^2-8333889297241608296*z+6824017202141982696)*X^14 +
    C (12857445939451220*z^4-130964820483246222*z^3+554386913444816922*z^2-1146544716138375406*z+948330845780776920)*X^15 +
    C (z*(z*(z*(580292212936989340-40174715090000000*z)-3001632117516069004)+6704856912587139236)-5507715373063588020)*X^16 +
    C (z*(z*(z*(272339572471790905-20790029758750000*z)-1346338887308466143)+2963311243478429312)-2441388644724627360)*X^17 +
    C (20*(1016079080812500*z^4-14236595678145155*z^3+72733367335824068*z^2-162011817123080897*z+133415869932953076))*X^18 +
    C (2*(22509687685*z-60308240636)*(343750*z^3-3692705*z^2+13212678*z-15746115))*X^19 +
    C (z*(z*(z*(78180690875780500-5705622532734375*z)-395631419541431625)+879292196474346620)-725478744760376880)*X^20 +
    C (-10*(5*z-18)*(22509687685*z-60308240636)*(5625*z^2-40304*z+72007))*X^21 +
    C (10*(5*z-19)*(5*z-17)*(125*z-447)*(22509687685*z-60308240636))*X^22 +
    C (20*(5*z-18)*(5*z-17)*(125*z-473)*(22509687685*z-60308240636))*X^23 +
    C (-50*(5*z-19)*(5*z-18)*(5*z-17)*(22509687685*z-60308240636))*X^25
  have e : P*d⁄dX ℤ T + (Q-((n:ℤ⟦X⟧)+1)*d⁄dX ℤ P)*T =
      (C (283*z*(z-2)*(z-1)*(z+1)*(83022305213*z-178385058984))*P^0 +
       C (-6*z*(z-2)*(z-1)*(12196786904129*z^2-45110300936020*z+52641391340361))*P^1 +
       C ((6-6*z)*(z-2)*(67790996421377*z^3-248299346995054*z^2+202497447227007*z+3061418504418))*P^2 +
       C ((4-2*z)*(192167357944360*z^4-559010679688491*z^3-2120668219560541*z^2+9123363136130610*z-8342981628089220))*P^3 +
       C (78200611484375*z^5-2829824426102500*z^4+24949288577136625*z^3-93338391900041900*z^2+160425630781509240*z-104626628147875680)*P^4 +
       C ((5*z-21)*(5*z-19)*(5*z-18)*(50*z-170)*(22509687685*z-60308240636))*P^5) * d⁄dX ℤ P := by
    simp only [T,shape,Q,Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,
      derivative_X,derivative_C,Derivation.map_one_eq_zero,map_sub (derivative ℤ),
      map_add (derivative ℤ),Nat.reduceSub,mul_zero,add_zero]
    simp only [z,map_sub,map_add,map_mul,
      map_pow,map_neg,map_ofNat,map_natCast,
      map_one]
    ring
  have h := parts n T
  rw [e] at h
  simp (disch := omega) only [add_mul,mul_assoc,map_add,coeff_C_mul,extractCoeff,Nat.sub_zero] at h
  dsimp only [z] at h
  linear_combination h

end
