import OMAReductions.R_wp_zauner_s_conjecture_R2
/-!
-- Source: https://github.com/marozols/SIC-existence (commit 91e3a43, Apache-2.0)
-- Credit: Maris Ozols; @laurilehtinen (Lean 4.33.1 port, chunk 2/12)
-/
section -- SICs.Cocycle.Modular.Shifts
noncomputable section
open ModularGroup MatrixGroups
open scoped MatrixGroups
namespace SIC
private lemma div_eq_div_of_mul_eq_mul {P Q G H K L:ℂ} (hG:G ≠ 0) (hL:L ≠ 0)
    (h1:P*G=Q*L) (h2:G*H=K*L):P / H=Q / K:=by
  rcases eq_or_ne H 0 with hH | hH
  · have hK:K=0:=by
      have hKL:K*L=0:=by rw [<- h2,hH,mul_zero]
      exact (mul_eq_zero.mp hKL).resolve_right hL
    rw [hH,hK,div_zero,div_zero]
  · have hK:K ≠ 0:=fun hK => hH (by
      have hGH:G*H=0:=by rw [h2,hK,zero_mul]
      exact (mul_eq_zero.mp hGH).resolve_left hG)
    rw [div_eq_div_iff hH hK]
    refine mul_right_cancel₀ (mul_ne_zero hG hL) ?_
    linear_combination (K*L)*h1 - (Q*L)*h2
theorem sfModularCocycleReal_add_intVec (r:Fin 2 -> ℚ) (s:Fin 2 -> ℤ) (M:SL(2,ℤ))
    (hM:M ∈ gammaSubgroup r) (h0:0 <= M 1 0) {τ:ℝ}
    (hτ:Irrational τ) (hr:¬ IsIntegralIndex r)
    (hdom:((τ:ℝ):ℂ) ∈ sfDomain (M:Matrix (Fin (2)) (Fin (2)) (ℤ)))
    (hfix:flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ=τ) :
    sfModularCocycleReal (r+fun i => (s i:ℚ)) M (add_intVec_mem_gammaSubgroup hM s) h0 τ =
      sfModularCocycleReal r M hM h0 τ:=by
  have hjac:0 < fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ :=
    (mem_sfDomain_ofReal_iff M τ).mp hdom
  have hJ0:fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0:=hjac.ne'
  have hlat:SigmaSLatticeFree τ (fracSymplecticFormRat r τ) :=
    sigmaSLatticeFree_fracSymplecticFormRat hτ hr
  obtain ⟨a,ha⟩:∃ a:ℤ,a=s 1:=⟨_,rfl⟩
  obtain ⟨b,hb⟩:∃ b:ℤ,b=-(s 0):=⟨_,rfl⟩
  have hn':nQPInt (r+fun i => (s i:ℚ)) (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) =
      nQPInt r (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) +
        (-(M 1 0)*s 0+(1 - M 1 1)*s 1):=nQPInt_add_intVec hM s
  have hcancel:(a*M 1 1 - b*M 1 0) +
      (nQPInt r (M:Matrix (Fin (2)) (Fin (2)) (ℤ))+(-(M 1 0)*s 0+(1 - M 1 1)*s 1)) =
      nQPInt r (M:Matrix (Fin (2)) (Fin (2)) (ℤ))+a:=by
    rw [ha,hb];ring
  have hz':fracSymplecticFormRat (r+fun i => (s i:ℚ)) τ =
      fracSymplecticFormRat r τ+(a:ℝ)*τ+(b:ℝ):=by
    simp only [fracSymplecticFormRat,Pi.add_apply]
    rw [ha,hb]
    push_cast
    ring
  have hlatx:SigmaSLatticeFree τ
      (fracSymplecticFormRat r τ /
        fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ):=by
    have h:=hlat.div_fltDenominator (N:=(M:Matrix (Fin (2)) (Fin (2)) (ℤ))) hJ0
    rwa [hfix] at h
  have hlatx':SigmaSLatticeFree τ
      ((fracSymplecticFormRat r τ+(a:ℝ)*τ+(b:ℝ)) /
        fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ):=by
    have h:=(hlat.add a b).div_fltDenominator (N:=(M:Matrix (Fin (2)) (Fin (2)) (ℤ))) hJ0
    rwa [hfix] at h
  have hfacx:∀ j:ℤ,(1:ℂ) - Complex.exp (2*(Real.pi:ℂ)*Complex.I *
      (((fracSymplecticFormRat r τ:ℝ):ℂ) /
        ((fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ) +
          (j:ℂ)*(τ:ℂ))) ≠ 0:=by
    intro j
    have h:=hlatx.one_sub_exp_ne_zero j
    rwa [show ((fracSymplecticFormRat r τ /
        fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ) =
      ((fracSymplecticFormRat r τ:ℝ):ℂ) /
        ((fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ) from by
      push_cast;ring] at h
  have hfacx':∀ j:ℤ,(1:ℂ) - Complex.exp (2*(Real.pi:ℂ)*Complex.I *
      (((fracSymplecticFormRat r τ+(a:ℝ)*τ+(b:ℝ):ℝ):ℂ) /
        ((fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ) +
          (j:ℂ)*(τ:ℂ))) ≠ 0:=by
    intro j
    have h:=hlatx'.one_sub_exp_ne_zero j
    rwa [show (((fracSymplecticFormRat r τ+(a:ℝ)*τ+(b:ℝ)) /
        fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ) =
      ((fracSymplecticFormRat r τ+(a:ℝ)*τ+(b:ℝ):ℝ):ℂ) /
        ((fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ) from by
      push_cast;ring] at h
  have hshift:=wordSigmaS_lattice_shift hτ (fracSymplecticFormRat r τ) a b hlat M h0 hjac
  rw [hfix] at hshift
  obtain ⟨c,hc⟩:=exists_fracSymplecticFormRat_div_fltDenominator hM hJ0 hfix
  have hcC:((fracSymplecticFormRat r τ:ℝ):ℂ) /
        ((fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ) +
        ((nQPInt r (M:Matrix (Fin (2)) (Fin (2)) (ℤ)):ℤ):ℂ)*(τ:ℂ) =
      ((fracSymplecticFormRat r τ:ℝ):ℂ)+(c:ℂ):=by
    have h:=congrArg (fun x:ℝ => (x:ℂ)) hc
    push_cast at h ⊢
    linear_combination h
  have hargC:((fracSymplecticFormRat r τ+(a:ℝ)*τ+(b:ℝ):ℝ):ℂ) /
        ((fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ) =
      ((fracSymplecticFormRat r τ:ℝ):ℂ) /
          ((fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ) +
        ((a*M 1 1 - b*M 1 0:ℤ):ℂ)*(τ:ℂ) +
        ((-(a*M 0 1)+b*M 0 0:ℤ):ℂ):=by
    have h:=div_fltDenominator_add_lattice M τ
      (fracSymplecticFormRat r τ) a b hJ0
    rw [hfix] at h
    have h':=congrArg (fun x:ℝ => (x:ℂ)) h
    push_cast at h' ⊢
    linear_combination h'
  have hdenrel :
      qPochhammerFin (a*M 1 1 - b*M 1 0)
          (((fracSymplecticFormRat r τ:ℝ):ℂ) /
            ((fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ)) (τ:ℂ) *
        qPochhammerFin (nQPInt r (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) +
            (-(M 1 0)*s 0+(1 - M 1 1)*s 1))
          (((fracSymplecticFormRat r τ+(a:ℝ)*τ+(b:ℝ):ℝ):ℂ) /
            ((fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ)) (τ:ℂ) =
      qPochhammerFin (nQPInt r (M:Matrix (Fin (2)) (Fin (2)) (ℤ)))
          (((fracSymplecticFormRat r τ:ℝ):ℂ) /
            ((fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ)) (τ:ℂ) *
        qPochhammerFin a ((fracSymplecticFormRat r τ:ℝ):ℂ) (τ:ℂ):=by
    rw [hargC,qPochhammerFin_add_intCast,<- qPochhammerFin_add _ _ _ _ hfacx,hcancel,
      qPochhammerFin_add _ _ _ _ hfacx,hcC,qPochhammerFin_add_intCast]
  have hr':¬ IsIntegralIndex (r+fun i => (s i:ℚ)):=by
    intro h
    apply hr
    simpa only [add_sub_cancel_right] using
      isIntegralIndex_sub h (show IsIntegralIndex (fun i => (s i:ℚ)) from fun i => ⟨s i,rfl⟩)
  rw [sfModularCocycleReal_eq_of_not_isIntegralIndex hr',
    sfModularCocycleReal_eq_of_not_isIntegralIndex hr]
  rw [hz',hn',hfix]
  exact div_eq_div_of_mul_eq_mul
    (qPochhammerFin_ne_zero_of_forall_factor_ne_zero _ _ _ hfacx)
    (qPochhammerFin_ne_zero_of_forall_factor_ne_zero _ _ _ hlat.one_sub_exp_ne_zero)
    hshift hdenrel
theorem sfModularCocycleReal_congr_of_sub_intVec (r r':Fin 2 -> ℚ) (M:SL(2,ℤ))
    (hM:M ∈ gammaSubgroup r)
    (hM':M ∈ gammaSubgroup r') (h0:0 <= M 1 0) {τ:ℝ}
    (hτ:Irrational τ) (hr:¬ IsIntegralIndex r)
    (hdom:((τ:ℝ):ℂ) ∈ sfDomain (M:Matrix (Fin (2)) (Fin (2)) (ℤ)))
    (hfix:flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ=τ)
    (hdiff:∀ i,∃ m:ℤ,r' i - r i=(m:ℚ)) :
    sfModularCocycleReal r' M hM' h0 τ=sfModularCocycleReal r M hM h0 τ:=by
  choose s hs using hdiff
  have hs':r'=r+fun i => (s i:ℚ):=by
    funext i
    have h:=hs i
    simp only [Pi.add_apply]
    linarith
  subst hs'
  exact sfModularCocycleReal_add_intVec r s M hM h0 hτ hr hdom hfix
theorem sfModularCocycleRealTotal_congr_of_sub_intVec
    (r r':Fin 2 -> ℚ) (M:SL(2,ℤ))
    (hM:M ∈ gammaSubgroup r)
    (hM':M ∈ gammaSubgroup r') {τ:ℝ}
    (hτ:Irrational τ) (hr:¬ IsIntegralIndex r)
    (hdom:((τ:ℝ):ℂ) ∈ sfDomain (M:Matrix (Fin (2)) (Fin (2)) (ℤ)))
    (hdomInv:((τ:ℝ):ℂ) ∈
      sfDomain ((M⁻¹:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ)))
    (hfix:flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ=τ)
    (hlower:M 1 0 ≠ 0)
    (hdiff:∀ i,∃ m:ℤ,r' i - r i=(m:ℚ)) :
    sfModularCocycleRealTotal r' M hM' τ =
      sfModularCocycleRealTotal r M hM τ:=by
  rcases lt_or_gt_of_ne hlower with hneg | hpos
  · have hposInv:0 <= (M⁻¹:SL(2,ℤ)) 1 0:=by
      rw [SL2Z.lowerLeft_inv]
      omega
    have hfixInv :
        flt ((M⁻¹:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ)) τ=τ :=
      flt_inv_of_flt_eq_self
        ((mem_sfDomain_ofReal_iff M τ).mp hdom).ne' hfix
    have hword:=sfModularCocycleReal_congr_of_sub_intVec r r' M⁻¹
      (inv_mem_gammaSubgroup hM) (inv_mem_gammaSubgroup hM') hposInv hτ hr
      hdomInv hfixInv hdiff
    rw [sfModularCocycleRealTotal,dif_neg (by omega),
      sfModularCocycleRealTotal,dif_neg (by omega),hfix]
    exact congrArg Inv.inv hword
  · rw [sfModularCocycleRealTotal_of_nonneg hM' hpos.le,
      sfModularCocycleRealTotal_of_nonneg hM hpos.le]
    exact sfModularCocycleReal_congr_of_sub_intVec r r' M hM hM' hpos.le hτ hr
      hdom hfix hdiff
end SIC
end
end
section -- SICs.Admissible.FormParity
open scoped MatrixGroups
namespace SIC
private lemma sq_emod_eight_of_odd {b:ℤ} (h:b % 2=1):b ^ 2 % 8=1:=by
  have hdiv:=Int.eight_dvd_sq_sub_one_of_odd (Int.odd_iff.mpr h)
  omega
private lemma odd_of_disc_of_even {a b c D:ℤ} (hD:D % 2=0)
    (hdisc:b ^ 2 - 4*a*c=(D - 3)*(D+1)) :
    a % 2=1 /\ b % 2=1 /\ c % 2=1:=by
  obtain ⟨n,hn⟩:∃ n,D=2*n:=⟨D / 2,by omega⟩
  subst hn
  obtain ⟨s,hs⟩:=Int.even_mul_succ_self (n - 1)
  set X:=b ^ 2 with hX
  set Y:=a*c with hY
  have hlin:X - 4*Y=8*s - 3:=by
    rw [hX,hY];linear_combination hdisc+(4:ℤ)*hs
  have hbodd:b % 2=1:=by
    rcases Int.emod_two_eq_zero_or_one b with h2 | h2
    · have h4:X % 4=0:=by rw [hX,int_sq_emod_four,h2]
      omega
    · exact h2
  have hac:Y % 2=1:=by
    have h8:X % 8=1:=by rw [hX];exact sq_emod_eight_of_odd hbodd
    omega
  have hodd:Odd (a*c):=Int.odd_iff.mpr (by rw [<- hY];exact hac)
  rw [Int.odd_mul] at hodd
  exact ⟨Int.odd_iff.mp hodd.1,hbodd,Int.odd_iff.mp hodd.2⟩
private lemma exists_half_middle_of_disc_eq_four_mul {a b c z:ℤ}
    (hdisc:b ^ 2 - 4*a*c=4*z) :
    ∃ β:ℤ,b=2*β /\ β ^ 2 - a*c=z:=by
  have hbeven:b % 2=0:=by
    rcases Int.emod_two_eq_zero_or_one b with h2 | h2
    · exact h2
    · exfalso
      set X:=b ^ 2 with hX
      set Y:=a*c with hY
      have hlin:X - 4*Y=4*z:=by
        rw [hX,hY]
        linear_combination hdisc
      have h4:X % 4=1:=by rw [hX,int_sq_emod_four,h2]
      omega
  obtain ⟨β,hβ⟩:∃ β:ℤ,b=2*β:=⟨b / 2,by omega⟩
  refine ⟨β,hβ,?_⟩
  rw [hβ] at hdisc
  nlinarith
private lemma parity_of_disc_of_emod_four_eq_one {a b c D:ℤ} (hD:D % 4=1)
    (hdisc:b ^ 2 - 4*a*c=(D - 3)*(D+1)) :
    (b % 4=0 /\ a*c % 2=1) \/ (b % 4=2 /\ a*c % 2=0):=by
  obtain ⟨n,hn⟩:∃ n,D=4*n+1:=⟨D / 4,by omega⟩
  subst hn
  have hdisc':b ^ 2 - 4*a*c=4*(4*(n*n) - 1):=by
    linear_combination hdisc
  obtain ⟨β,hβ,hred⟩:=exists_half_middle_of_disc_eq_four_mul hdisc'
  rw [hβ]
  set W:=β ^ 2 with hW
  set Y:=a*c with hY
  set N:=n*n with hN
  have hlin:W - Y=4*N - 1:=by
    rw [hW,hY,hN]
    exact hred
  have hβsq:W % 4=β % 2:=by rw [hW,int_sq_emod_four]
  rcases Int.emod_two_eq_zero_or_one β with h2 | h2
  · exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inr ⟨by omega,by omega⟩
private lemma parity_of_disc_of_emod_four_eq_three {a b c D:ℤ} (hD:D % 4=3)
    (hdisc:b ^ 2 - 4*a*c=(D - 3)*(D+1)) :
    (b % 4=0 /\ a*c % 2=0) \/ (b % 4=2 /\ a*c % 2=1):=by
  obtain ⟨n,hn⟩:∃ n,D=4*n+3:=⟨D / 4,by omega⟩
  subst hn
  have hdisc':b ^ 2 - 4*a*c=4*(4*(n*n)+4*n):=by
    linear_combination hdisc
  obtain ⟨β,hβ,hred⟩:=exists_half_middle_of_disc_eq_four_mul hdisc'
  rw [hβ]
  set W:=β ^ 2 with hW
  set Y:=a*c with hY
  set N:=n*n with hN
  have hlin:W - Y=4*N+4*n:=by
    rw [hW,hY,hN]
    exact hred
  have hβsq:W % 4=β % 2:=by rw [hW,int_sq_emod_four]
  rcases Int.emod_two_eq_zero_or_one β with h2 | h2
  · exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inr ⟨by omega,by omega⟩
namespace AdmissibleTuple
theorem scaledForm_disc (t:AdmissibleTuple) :
    ((t.towerConductorRatio:ℤ)*t.Q.b) ^ 2 -
        4*((t.towerConductorRatio:ℤ)*t.Q.a)*((t.towerConductorRatio:ℤ)*t.Q.c) =
      ((t.triple.towerDimension:ℤ) - 3)*((t.triple.towerDimension:ℤ)+1):=by
  have h:=t.towerConductorRatio_sq_mul_disc
  simp only [BinaryQF.disc,discrim] at h
  linear_combination h
theorem odd_scaledForm_of_even_towerDimension (t:AdmissibleTuple)
    (h:(t.triple.towerDimension:ℤ) % 2=0) :
    (t.towerConductorRatio:ℤ)*t.Q.a % 2=1 /\
      (t.towerConductorRatio:ℤ)*t.Q.b % 2=1 /\
      (t.towerConductorRatio:ℤ)*t.Q.c % 2=1 :=
  odd_of_disc_of_even h t.scaledForm_disc
theorem scaledForm_of_towerDimension_emod_four_eq_one (t:AdmissibleTuple)
    (h:(t.triple.towerDimension:ℤ) % 4=1) :
    ((t.towerConductorRatio:ℤ)*t.Q.b % 4=0 /\
        (t.towerConductorRatio:ℤ)*t.Q.a*((t.towerConductorRatio:ℤ)*t.Q.c) % 2=1) \/
      ((t.towerConductorRatio:ℤ)*t.Q.b % 4=2 /\
        (t.towerConductorRatio:ℤ)*t.Q.a*((t.towerConductorRatio:ℤ)*t.Q.c) % 2=0) :=
  parity_of_disc_of_emod_four_eq_one h t.scaledForm_disc
theorem scaledForm_of_towerDimension_emod_four_eq_three (t:AdmissibleTuple)
    (h:(t.triple.towerDimension:ℤ) % 4=3) :
    ((t.towerConductorRatio:ℤ)*t.Q.b % 4=0 /\
        (t.towerConductorRatio:ℤ)*t.Q.a*((t.towerConductorRatio:ℤ)*t.Q.c) % 2=0) \/
      ((t.towerConductorRatio:ℤ)*t.Q.b % 4=2 /\
        (t.towerConductorRatio:ℤ)*t.Q.a*((t.towerConductorRatio:ℤ)*t.Q.c) % 2=1) :=
  parity_of_disc_of_emod_four_eq_three h t.scaledForm_disc
theorem odd_gridScaledForm_of_even_d (t:AdmissibleTuple) (h:Even t.d) :
    Odd ((t.conductorRatio:ℤ)*t.Q.a) /\ Odd ((t.conductorRatio:ℤ)*t.Q.b) /\
      Odd ((t.conductorRatio:ℤ)*t.Q.c):=by
  have hJeven:=t.even_towerDimension_of_even_d h
  have hJ:((t.triple.towerDimension:ℕ):ℤ) % 2=0:=by
    exact_mod_cast Nat.even_iff.mp hJeven
  have hrank:Odd ((t.triple.rank:ℕ):ℤ):=by
    rw [<- t.r_eq_rank]
    exact_mod_cast t.pair.odd_r_of_even_d h
  obtain ⟨ha,hb,hc⟩:=t.odd_scaledForm_of_even_towerDimension hJ
  have hsplit:((t.conductorRatio:ℕ):ℤ) =
      ((t.triple.rank:ℕ):ℤ)*((t.towerConductorRatio:ℕ):ℤ):=by
    exact_mod_cast congrArg (fun n:ℕ => (n:ℤ)) t.conductorRatio_eq_rank_mul
  refine ⟨?_,?_,?_⟩ <;> rw [hsplit,mul_assoc]
  · exact hrank.mul (Int.odd_iff.mpr ha)
  · exact hrank.mul (Int.odd_iff.mpr hb)
  · exact hrank.mul (Int.odd_iff.mpr hc)
private lemma scaledForm_b_add_towerDimension_odd (t:AdmissibleTuple) :
    ((t.towerConductorRatio:ℤ)*t.Q.b+(t.triple.towerDimension:ℤ)) % 2=1:=by
  have hcases:(t.triple.towerDimension:ℤ) % 4=0 \/ (t.triple.towerDimension:ℤ) % 4=1 \/
      (t.triple.towerDimension:ℤ) % 4=2 \/ (t.triple.towerDimension:ℤ) % 4=3:=by omega
  rcases hcases with h | h | h | h
  · have:=(t.odd_scaledForm_of_even_towerDimension (by omega)).2.1
    omega
  · rcases t.scaledForm_of_towerDimension_emod_four_eq_one h with ⟨h1,_⟩ | ⟨h1,_⟩ <;> omega
  · have:=(t.odd_scaledForm_of_even_towerDimension (by omega)).2.1
    omega
  · rcases t.scaledForm_of_towerDimension_emod_four_eq_three h with ⟨h1,_⟩ | ⟨h1,_⟩ <;> omega
theorem IsAssociatedStabilizerPair.two_dvd_scaledForm_eval_iff {t:AdmissibleTuple}
    {A_t Lz:SL(2,ℤ)} (h:t.IsAssociatedStabilizerPair A_t Lz) (p:Fin 2 -> ℤ) :
    (2:ℤ) ∣ (t.towerConductorRatio:ℤ)*t.Q.eval (p 0) (p 1) <->
      ∀ i,(2*(t.d:ℤ)) ∣
        (Matrix.mulVec (A_t:Matrix (Fin (2)) (Fin (2)) (ℤ)) p i - p i):=by
  have hdpos:(0:ℤ) < (t.d:ℤ):=by
    exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) t.three_lt_d
  have hmat:=h.twice_A_sub_one_eq
  have e00:=congrFun (congrFun hmat 0) 0
  have e01:=congrFun (congrFun hmat 0) 1
  have e10:=congrFun (congrFun hmat 1) 0
  have e11:=congrFun (congrFun hmat 1) 1
  simp only [Matrix.smul_apply,Matrix.sub_apply,Matrix.add_apply,
    smul_eq_mul] at e00 e01 e10 e11
  simp only [Fin.isValue,Matrix.one_apply_eq,mul_one,BinaryQF.twiceSQ,Int.reduceNeg,neg_mul,
    Matrix.of_apply,Matrix.cons_val',Matrix.cons_val_zero,Matrix.cons_val_fin_one,mul_neg,
    ne_eq,zero_ne_one,not_false_eq_true,Matrix.one_apply_ne,sub_zero,mul_zero,
    Matrix.cons_val_one,zero_add,one_ne_zero] at e00 e01 e10 e11
  obtain ⟨R,hR⟩:∃ R,t.triple.tower.rankGridInt t.triple.j (t.triple.m:ℕ)=R:=⟨_,rfl⟩
  obtain ⟨R1,hR1⟩:∃ R1,
      t.triple.tower.rankGridInt t.triple.j ((t.triple.m:ℕ)+1)=R1:=⟨_,rfl⟩
  obtain ⟨Ab,hAb⟩:∃ X,(t.towerConductorRatio:ℤ)*t.Q.a=X:=⟨_,rfl⟩
  obtain ⟨Bb,hBb⟩:∃ X,(t.towerConductorRatio:ℤ)*t.Q.b=X:=⟨_,rfl⟩
  obtain ⟨Cb,hCb⟩:∃ X,(t.towerConductorRatio:ℤ)*t.Q.c=X:=⟨_,rfl⟩
  rw [hR,hR1] at e00 e01 e10 e11
  have f00:2*((A_t:Matrix (Fin (2)) (Fin (2)) (ℤ)) 0 0 - 1) =
      (t.d:ℤ) ^ 2*((t.triple.towerDimension:ℤ) - 3) - (t.d:ℤ)*(R1 - R)*Bb:=by
    rw [<- hBb];linear_combination e00
  have f01:2*((A_t:Matrix (Fin (2)) (Fin (2)) (ℤ)) 0 1) =
      -2*(t.d:ℤ)*(R1 - R)*Cb:=by rw [<- hCb];linear_combination e01
  have f10:2*((A_t:Matrix (Fin (2)) (Fin (2)) (ℤ)) 1 0) =
      2*(t.d:ℤ)*(R1 - R)*Ab:=by rw [<- hAb];linear_combination e10
  have f11:2*((A_t:Matrix (Fin (2)) (Fin (2)) (ℤ)) 1 1 - 1) =
      (t.d:ℤ) ^ 2*((t.triple.towerDimension:ℤ) - 3)+(t.d:ℤ)*(R1 - R)*Bb:=by
    rw [<- hBb];linear_combination e11
  have hd:(t.d:ℤ)=R1+R:=by
    rw [<- hR,<- hR1,t.d_eq_dimension]
    exact t.triple.tower.dimensionGrid_coe_int t.triple.j t.triple.m
  have hoddb:(Bb+(t.triple.towerDimension:ℤ)) % 2=1:=by
    rw [<- hBb];exact t.scaledForm_b_add_towerDimension_odd
  obtain ⟨w,hw⟩:∃ w,(t.triple.towerDimension:ℤ) - 3 - Bb=2*w :=
    ⟨((t.triple.towerDimension:ℤ) - 3 - Bb) / 2,by omega⟩
  obtain ⟨u,hu⟩:∃ u,u=(t.d:ℤ)*w+R*Bb:=⟨_,rfl⟩
  have hu2:(t.d:ℤ)*((t.triple.towerDimension:ℤ) - 3) - (R1 - R)*Bb=2*u:=by
    rw [hu,hd];linear_combination (R1+R)*hw
  have hq0:Matrix.mulVec (A_t:Matrix (Fin (2)) (Fin (2)) (ℤ)) p 0 - p 0 =
      (t.d:ℤ)*(u*p 0 - (R1 - R)*Cb*p 1):=by
    refine mul_left_cancel₀ (a:=(2:ℤ)) (by norm_num) ?_
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    linear_combination (p 0)*f00+(p 1)*f01+(p 0*(t.d:ℤ))*hu2
  have hq1:Matrix.mulVec (A_t:Matrix (Fin (2)) (Fin (2)) (ℤ)) p 1 - p 1 =
      (t.d:ℤ)*((R1 - R)*Ab*p 0+(u+(R1 - R)*Bb)*p 1):=by
    refine mul_left_cancel₀ (a:=(2:ℤ)) (by norm_num) ?_
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    linear_combination (p 0)*f10+(p 1)*f11+(p 1*(t.d:ℤ))*hu2
  have hev:(t.towerConductorRatio:ℤ)*t.Q.eval (p 0) (p 1) =
      Ab*p 0 ^ 2+Bb*(p 0*p 1)+Cb*p 1 ^ 2:=by
    rw [<- hAb,<- hBb,<- hCb,BinaryQF.eval];ring
  rw [Fin.forall_fin_two,hq0,hq1,hev,
    show (2:ℤ)*(t.d:ℤ)=(t.d:ℤ)*2 by ring,
    mul_dvd_mul_iff_left (ne_of_gt hdpos),mul_dvd_mul_iff_left (ne_of_gt hdpos)]
  simp only [<- even_iff_two_dvd,<- ZMod.intCast_eq_zero_iff_even]
  push_cast
  have hEz:((R1:ℤ):ZMod 2) - ((R:ℤ):ZMod 2)=(((t.d:ℕ):ℤ):ZMod 2):=by
    have hpar:(R1 - R) % 2=((t.d:ℕ):ℤ) % 2:=by omega
    have h2:=(ZMod.intCast_eq_intCast_iff' _ _ 2).mpr hpar
    push_cast at h2
    exact h2
  rw [hEz]
  have hdcast:((t.d:ℕ):ℤ) =
      ((t.triple.tower.dimensionGrid t.triple.j t.triple.m:ℕ):ℤ):=by
    exact_mod_cast congrArg (fun n:ℕ => (n:ℤ)) t.d_eq_dimension
  have hdimcast:((t.triple.towerDimension:ℕ):ℤ) =
      t.triple.tower.dimensionInt (t.triple.j:ℕ) :=
    t.triple.tower.canonicalDimension_coe_int t.triple.j
  rcases Int.emod_two_eq_zero_or_one ((t.triple.towerDimension:ℕ):ℤ) with hJ | hJ
  ·
    obtain ⟨ha,hb,hc⟩:=t.odd_scaledForm_of_even_towerDimension hJ
    rw [hAb] at ha
    rw [hBb] at hb
    rw [hCb] at hc
    rw [(Int.odd_iff.mpr ha).intCast_zmod_two,(Int.odd_iff.mpr hb).intCast_zmod_two,
      (Int.odd_iff.mpr hc).intCast_zmod_two]
    rcases Int.emod_two_eq_zero_or_one ((t.d:ℕ):ℤ) with hD | hD
    ·
      have hdEven:Even t.d:=by
        rw [Nat.even_iff]
        exact_mod_cast hD
      have hRodd:R % 2=1:=by
        have hr:Odd ((t.triple.rank:ℕ):ℤ):=by
          rw [<- t.r_eq_rank]
          exact_mod_cast t.pair.odd_r_of_even_d hdEven
        have hcast:((t.triple.rank:ℕ):ℤ) =
            t.triple.tower.rankGridInt t.triple.j (t.triple.m:ℕ) :=
          t.triple.tower.rankGrid_coe_int t.triple.j t.triple.m
        rwa [Int.odd_iff,hcast,hR] at hr
      have hm1:((t.d:ℕ):ℤ)*w % 2=0:=by rw [Int.mul_emod,hD];simp
      have hm2:R*Bb % 2=1:=by rw [Int.mul_emod,hRodd,hb];norm_num
      have huodd:u % 2=1:=by rw [hu,Int.add_emod,hm1,hm2];norm_num
      rw [(Int.even_iff.mpr hD).intCast_zmod_two,(Int.odd_iff.mpr huodd).intCast_zmod_two]
      generalize ((p 0:ℤ):ZMod 2)=x
      generalize ((p 1:ℤ):ZMod 2)=y
      revert x y
      decide
    ·
      rw [(Int.odd_iff.mpr hD).intCast_zmod_two]
      generalize ((u:ℤ):ZMod 2)=U
      generalize ((p 0:ℤ):ZMod 2)=x
      generalize ((p 1:ℤ):ZMod 2)=y
      revert U x y
      decide
  ·
    have hj1:(2:ℤ) ∣ t.triple.tower.dimensionInt (t.triple.j:ℕ) - 1:=by omega
    have hDodd:((t.d:ℕ):ℤ) % 2=1:=by
      have hg :=
        t.triple.tower.dimensionGrid_emod_two_of_two_dvd_sub_one t.triple.j t.triple.m hj1
      rw [<- hdcast] at hg
      exact hg
    obtain ⟨P,hP⟩:∃ P,Ab*Cb=P:=⟨_,rfl⟩
    have hb4:Bb % 4=0 /\ P % 2=1 \/ Bb % 4=2 /\ P % 2=0 \/
        Bb % 4=0 /\ P % 2=0 \/ Bb % 4=2 /\ P % 2=1:=by
      have h4:((t.triple.towerDimension:ℕ):ℤ) % 4=1 \/
          ((t.triple.towerDimension:ℕ):ℤ) % 4=3:=by omega
      rcases h4 with h4 | h4
      · rcases t.scaledForm_of_towerDimension_emod_four_eq_one h4 with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
          rw [hBb] at h1 <;> rw [hAb,hCb,hP] at h2
        · exact Or.inl ⟨h1,h2⟩
        · exact Or.inr (Or.inl ⟨h1,h2⟩)
      · rcases t.scaledForm_of_towerDimension_emod_four_eq_three h4 with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
          rw [hBb] at h1 <;> rw [hAb,hCb,hP] at h2
        · exact Or.inr (Or.inr (Or.inl ⟨h1,h2⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h1,h2⟩))
    have hBeven:Bb % 2=0:=by omega
    have hwP:w % 2=P % 2:=by
      have h4:((t.triple.towerDimension:ℕ):ℤ) % 4=1 \/
          ((t.triple.towerDimension:ℕ):ℤ) % 4=3:=by omega
      rcases h4 with h4 | h4
      · rcases t.scaledForm_of_towerDimension_emod_four_eq_one h4 with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
          rw [hBb] at h1 <;> rw [hAb,hCb,hP] at h2 <;> omega
      · rcases t.scaledForm_of_towerDimension_emod_four_eq_three h4 with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
          rw [hBb] at h1 <;> rw [hAb,hCb,hP] at h2 <;> omega
    have hm1:((t.d:ℕ):ℤ)*w % 2=w % 2:=by rw [Int.mul_emod,hDodd];omega
    have hm2:R*Bb % 2=0:=by rw [Int.mul_emod,hBeven];simp
    have huP:u % 2=(Ab*Cb) % 2:=by rw [hu,Int.add_emod,hm1,hm2,hP];omega
    have hUz:=(ZMod.intCast_eq_intCast_iff' _ _ 2).mpr huP
    push_cast at hUz
    rw [(Int.odd_iff.mpr hDodd).intCast_zmod_two,(Int.even_iff.mpr hBeven).intCast_zmod_two,hUz]
    generalize ((Ab:ℤ):ZMod 2)=A
    generalize ((Cb:ℤ):ZMod 2)=C
    generalize ((p 0:ℤ):ZMod 2)=x
    generalize ((p 1:ℤ):ZMod 2)=y
    revert A C x y
    decide
end AdmissibleTuple
end SIC
end
section -- SICs.SL2Z.Rademacher
noncomputable section
open scoped MatrixGroups
namespace SIC
public noncomputable def dedekindSawtooth (x:ℚ):ℚ:=if x.den=1 then 0 else x - ⌊x⌋ - 1/2
@[simp]
lemma dedekindSawtooth_of_den_eq_one {x:ℚ} (h:x.den=1):dedekindSawtooth x=0:=by
  unfold dedekindSawtooth
  simp [h]
lemma den_eq_one_iff_fract_eq_zero (x:ℚ):x.den=1 <-> Int.fract x=0:=by
  rw [Int.fract_eq_zero_iff]
  constructor
  · intro h
    exact ⟨x.num,(Rat.den_eq_one_iff x).mp h⟩
  · rintro ⟨z,hz⟩
    rw [<- hz]
    simp
lemma dedekindSawtooth_of_fract_ne_zero {x:ℚ} (h:Int.fract x ≠ 0) :
    dedekindSawtooth x=Int.fract x - 1 / 2:=by
  have hden:x.den ≠ 1:=fun hc => h ((den_eq_one_iff_fract_eq_zero x).mp hc)
  unfold dedekindSawtooth
  rw [if_neg hden,Int.fract]
lemma dedekindSawtooth_neg (x:ℚ):dedekindSawtooth (-x)=-dedekindSawtooth x:=by
  rcases eq_or_ne (Int.fract x) 0 with h | h
  · have hx:x.den=1:=(den_eq_one_iff_fract_eq_zero x).mpr h
    have hnx:(-x).den=1 :=
      (den_eq_one_iff_fract_eq_zero (-x)).mpr (Int.fract_neg_eq_zero.mpr h)
    simp [dedekindSawtooth_of_den_eq_one hx,dedekindSawtooth_of_den_eq_one hnx]
  · have hnx:Int.fract (-x) ≠ 0:=Int.fract_neg_eq_zero.not.mpr h
    rw [dedekindSawtooth_of_fract_ne_zero h,dedekindSawtooth_of_fract_ne_zero hnx,
      Int.fract_neg h]
    ring
lemma dedekindSawtooth_add_intCast (x:ℚ) (k:ℤ) :
    dedekindSawtooth (x+(k:ℚ))=dedekindSawtooth x:=by
  rcases eq_or_ne (Int.fract x) 0 with h | h
  · have hx':Int.fract (x+(k:ℚ))=0:=by rw [Int.fract_add_intCast];exact h
    have hx:x.den=1:=(den_eq_one_iff_fract_eq_zero x).mpr h
    have hx'':(x+(k:ℚ)).den=1:=(den_eq_one_iff_fract_eq_zero _).mpr hx'
    simp [dedekindSawtooth_of_den_eq_one hx,dedekindSawtooth_of_den_eq_one hx'']
  · have hx':Int.fract (x+(k:ℚ)) ≠ 0:=by rw [Int.fract_add_intCast];exact h
    rw [dedekindSawtooth_of_fract_ne_zero h,dedekindSawtooth_of_fract_ne_zero hx',
      Int.fract_add_intCast]
public noncomputable def dedekindSum (a b:ℤ):ℚ :=
  ∑ n ∈ Finset.range (b.natAbs - 1),
    let nn:=(n+1:ℤ)
    dedekindSawtooth (nn / b)*dedekindSawtooth (nn*a / b)
@[simp]
lemma dedekindSum_of_snd_eq_zero (a:ℤ):dedekindSum a 0=0:=by
  simp [dedekindSum]
lemma dedekindSum_neg_left (a b:ℤ) :
    dedekindSum (-a) b=-dedekindSum a b:=by
  unfold dedekindSum
  rw [<- Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro n _
  dsimp only
  push_cast
  have key:((n:ℚ)+1)*(-(a:ℚ)) / (b:ℚ)=-(((n:ℚ)+1)*(a:ℚ) / (b:ℚ)):=by
    ring
  rw [key,dedekindSawtooth_neg]
  ring
lemma dedekindSum_neg_right (a b:ℤ) :
    dedekindSum a (-b)=dedekindSum a b:=by
  unfold dedekindSum
  simp only [Int.natAbs_neg]
  apply Finset.sum_congr rfl
  intro n _
  rw [show ((n+1:ℤ):ℚ) / ((-b:ℤ):ℚ) =
      -(((n+1:ℤ):ℚ) / (b:ℚ)) by push_cast;ring,
    show ((n+1:ℤ):ℚ)*(a:ℚ) / ((-b:ℤ):ℚ) =
      -(((n+1:ℤ):ℚ)*(a:ℚ) / (b:ℚ)) by push_cast;ring,
    dedekindSawtooth_neg,dedekindSawtooth_neg]
  ring
lemma dedekindSum_add_mul_right (a b k:ℤ) :
    dedekindSum (a+k*b) b=dedekindSum a b:=by
  rcases eq_or_ne b 0 with rfl | hb
  · simp only [dedekindSum_of_snd_eq_zero]
  unfold dedekindSum
  apply Finset.sum_congr rfl
  intro n _
  dsimp only
  push_cast
  have key:((n:ℚ)+1)*((a:ℚ)+(k:ℚ)*(b:ℚ)) / (b:ℚ) =
      ((n:ℚ)+1)*(a:ℚ) / (b:ℚ)+((((n:ℤ)+1)*k:ℤ):ℚ):=by
    push_cast
    field_simp
  rw [key,dedekindSawtooth_add_intCast]
lemma dedekindSawtooth_natCast_div_of_bounds {a b j:ℕ} (hb:0 < b)
    (hlo:j*b <= a) (hhi:a < (j+1)*b) (hne:a ≠ j*b) :
    dedekindSawtooth ((a:ℚ) / (b:ℚ))=(a:ℚ) / (b:ℚ) - (j:ℚ) - 1 / 2:=by
  have hdiv:a / b=j:=Nat.div_eq_of_lt_le hlo hhi
  have hfloor:⌊(a:ℚ) / (b:ℚ)⌋=(j:ℤ):=by
    rw [Rat.floor_natCast_div_natCast]
    exact_mod_cast hdiv
  have hfract:Int.fract ((a:ℚ) / (b:ℚ)) ≠ 0:=by
    rw [Int.fract,hfloor]
    have hb':(b:ℚ) ≠ 0:=by positivity
    intro hcontra
    rw [sub_eq_zero,div_eq_iff hb'] at hcontra
    exact hne (by exact_mod_cast hcontra)
  rw [dedekindSawtooth_of_fract_ne_zero hfract,Int.fract,hfloor]
  push_cast
  ring
lemma dedekindSum_eq_sum_Ico (a:ℤ) (γ:ℕ) :
    dedekindSum a (γ:ℤ) =
      ∑ r ∈ Finset.Ico 1 γ,
        dedekindSawtooth ((r:ℚ) / (γ:ℚ))*dedekindSawtooth ((r:ℚ)*(a:ℚ) / (γ:ℚ)):=by
  rw [Finset.sum_Ico_eq_sum_range]
  unfold dedekindSum
  simp only [Int.natAbs_natCast]
  apply Finset.sum_congr rfl
  intro k _
  congr 2 <;> push_cast <;> ring
private lemma dedekindSawtooth_div_eq_of_modEq {x y k:ℤ} (hk:k ≠ 0)
    (hxy:x ≡ y [ZMOD k]) :
    dedekindSawtooth ((x:ℚ) / (k:ℚ)) =
      dedekindSawtooth ((y:ℚ) / (k:ℚ)):=by
  rw [Int.modEq_iff_dvd] at hxy
  obtain ⟨q,hq⟩:=hxy
  have hrat:(y:ℚ) / (k:ℚ)=(x:ℚ) / (k:ℚ)+(q:ℚ):=by
    have hkQ:(k:ℚ) ≠ 0:=by exact_mod_cast hk
    have hqQ:(y:ℚ) - (x:ℚ)=(k:ℚ)*(q:ℚ):=by exact_mod_cast hq
    field_simp [hkQ]
    linear_combination hqQ
  rw [hrat,dedekindSawtooth_add_intCast]
private lemma dedekindSawtooth_val_mul {k:ℕ} [NeZero k] (a:ℤ) (x:ZMod k) :
    dedekindSawtooth ((((a:ZMod k)*x).val:ℕ) / (k:ℚ)) =
      dedekindSawtooth ((a:ℚ)*(x.val:ℚ) / (k:ℚ)):=by
  have hmod:(((a:ZMod k)*x).val:ℤ) ≡ a*(x.val:ℤ) [ZMOD (k:ℤ)]:=by
    apply (ZMod.intCast_eq_intCast_iff _ _ k).mp
    push_cast
    simp only [ZMod.natCast_zmod_val]
  have h:=dedekindSawtooth_div_eq_of_modEq
    (x:=(((a:ZMod k)*x).val:ℤ)) (y:=a*(x.val:ℤ)) (k:=(k:ℤ))
    (by exact_mod_cast (NeZero.ne k)) hmod
  simpa only [Int.cast_natCast,Int.cast_mul] using h
lemma dedekindSum_eq_sum_range (a:ℤ) (k:ℕ) (hk:0 < k) :
    dedekindSum a (k:ℤ) =
      ∑ r ∈ Finset.range k,dedekindSawtooth ((r:ℚ) / (k:ℚ)) *
        dedekindSawtooth ((r:ℚ)*(a:ℚ) / (k:ℚ)):=by
  rw [dedekindSum_eq_sum_Ico,Finset.range_eq_Ico,Finset.sum_eq_sum_Ico_succ_bot hk]
  simp [dedekindSawtooth]
private lemma val_finEquiv {k:ℕ} [NeZero k] (i:Fin k) :
    (ZMod.finEquiv k i).val=i.val:=by
  cases k with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k => rfl
private lemma dedekindSum_eq_sum_zmod (a:ℤ) (k:ℕ) [NeZero k] (hk:0 < k) :
    dedekindSum a (k:ℤ) =
      ∑ x:ZMod k,
        dedekindSawtooth ((x.val:ℚ) / (k:ℚ)) *
          dedekindSawtooth ((((a:ZMod k)*x).val:ℕ) / (k:ℚ)):=by
  rw [dedekindSum_eq_sum_range a k hk,<- Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_equiv (ZMod.finEquiv k).toEquiv
  intro i
  have hval:((ZMod.finEquiv k).toEquiv i).val=i.val:=val_finEquiv i
  rw [hval,dedekindSawtooth_val_mul]
  congr 2
  rw [hval]
  ring
private lemma dedekindSum_eq_of_mul_modEq_one_of_pos {a b c:ℤ} (hc:0 < c)
    (hab:a*b ≡ 1 [ZMOD c]) :
    dedekindSum a c=dedekindSum b c:=by
  let k:=c.toNat
  have hk:0 < k:=by simpa [k] using hc
  have hkc:(k:ℤ)=c:=by simp [k,hc.le]
  let _:NeZero k:=⟨hk.ne'⟩
  have habZ:(a:ZMod k)*(b:ZMod k)=1:=by
    rw [<- Int.cast_mul,<- Int.cast_one,ZMod.intCast_eq_intCast_iff]
    simpa only [hkc] using hab
  let u:(ZMod k)ˣ:=Units.mkOfMulEqOne (a:ZMod k) (b:ZMod k) habZ
  rw [<- hkc,dedekindSum_eq_sum_zmod a k hk,dedekindSum_eq_sum_zmod b k hk]
  calc
    (∑ x:ZMod k,
        dedekindSawtooth ((x.val:ℚ) / (k:ℚ)) *
          dedekindSawtooth ((((a:ZMod k)*x).val:ℕ) / (k:ℚ))) =
        ∑ x:ZMod k,
          dedekindSawtooth ((((a:ZMod k)*x).val:ℕ) / (k:ℚ)) *
            dedekindSawtooth ((x.val:ℚ) / (k:ℚ)):=by
      apply Finset.sum_congr rfl
      intro x _
      ring
    _=∑ x:ZMod k,
        dedekindSawtooth ((x.val:ℚ) / (k:ℚ)) *
          dedekindSawtooth ((((b:ZMod k)*x).val:ℕ) / (k:ℚ)):=by
      apply Fintype.sum_equiv u.mulLeft
      intro x
      simp only [u,Units.mulLeft_apply,Units.val_mkOfMulEqOne]
      rw [show (b:ZMod k)*((a:ZMod k)*x)=x by
        rw [<- mul_assoc,mul_comm (b:ZMod k) a,habZ,one_mul]]
lemma dedekindSum_eq_of_mul_modEq_one {a b c:ℤ} (hc:c ≠ 0)
    (hab:a*b ≡ 1 [ZMOD c]) :
    dedekindSum a c=dedekindSum b c:=by
  rcases lt_or_gt_of_ne hc with hcneg | hcpos
  · have hab':a*b ≡ 1 [ZMOD -c]:=by
      rw [Int.modEq_iff_dvd] at hab ⊢
      exact neg_dvd.mpr hab
    calc
      dedekindSum a c=dedekindSum a (-c):=(dedekindSum_neg_right a c).symm
      _=dedekindSum b (-c):=dedekindSum_eq_of_mul_modEq_one_of_pos (by omega) hab'
      _=dedekindSum b c:=dedekindSum_neg_right b c
  · exact dedekindSum_eq_of_mul_modEq_one_of_pos hcpos hab
public noncomputable def rademacherInvariant (M:SL(2,ℤ)):ℚ :=
  let α:=M 0 0
  let β:=M 0 1
  let γ:=M 1 0
  let δ:=M 1 1
  let tr:=α+δ
  if γ ≠ 0 then
    tr / γ - 3*Int.sign (γ*tr) - 12*Int.sign γ*dedekindSum α γ
  else
    β / δ
lemma rademacherInvariant_of_lowerLeft_ne_zero (M:SL(2,ℤ)) (hγ:M 1 0 ≠ 0) :
    rademacherInvariant M =
      ((M 0 0+M 1 1:ℤ):ℚ) / ((M 1 0:ℤ):ℚ) -
        3*(Int.sign (M 1 0*(M 0 0+M 1 1)):ℚ) -
        12*(Int.sign (M 1 0):ℚ)*dedekindSum (M 0 0) (M 1 0):=by
  unfold rademacherInvariant
  rw [if_pos hγ]
theorem rademacherInvariant_inv (M:SL(2,ℤ)) :
    rademacherInvariant M⁻¹=-rademacherInvariant M:=by
  have hdet:M 0 0*M 1 1 - M 0 1*M 1 0=1:=by
    have h:=M.2
    rw [Matrix.det_fin_two] at h
    exact h
  rcases eq_or_ne (M 1 0) 0 with hc | hc
  · have hdiag:M 0 0=M 1 1:=by
      rw [hc,mul_zero,sub_zero] at hdet
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with h | h <;> omega
    unfold rademacherInvariant
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    simp [hc,hdiag]
    ring
  · have hinv:M⁻¹ 1 0 ≠ 0:=by
      rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
      simp only [Matrix.cons_val_one,Matrix.cons_val_zero]
      exact neg_ne_zero.mpr hc
    have hmod:M 0 0*M 1 1 ≡ 1 [ZMOD M 1 0]:=by
      rw [Int.modEq_iff_dvd]
      refine ⟨-M 0 1,?_⟩
      linear_combination -hdet
    have hded:dedekindSum (M 1 1) (-M 1 0)=dedekindSum (M 0 0) (M 1 0):=by
      rw [dedekindSum_neg_right]
      exact (dedekindSum_eq_of_mul_modEq_one hc hmod).symm
    rw [rademacherInvariant_of_lowerLeft_ne_zero M⁻¹ hinv,
      rademacherInvariant_of_lowerLeft_ne_zero M hc,
      Matrix.SpecialLinearGroup.SL2_inv_expl]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
    rw [hded,show -M 1 0*(M 1 1+M 0 0) =
      -(M 1 0*(M 0 0+M 1 1)) by ring,Int.sign_neg]
    rw [Int.sign_neg]
    push_cast
    ring
end SIC
end
end
section -- SICs.Ghost.Phase
noncomputable section
open Complex Real
open scoped MatrixGroups
namespace SIC
public def sfSignExp (d:ℕ) (p:IntPhaseSpace):ℤ :=
  (d:ℤ)+(1+(d:ℤ))*(1+p 0)*(1+p 1)
lemma sfSignExp_neg (d:ℕ) (p:IntPhaseSpace) :
    sfSignExp d (-p)=sfSignExp d p - 2*(1+(d:ℤ))*(p 0+p 1):=by
  simp only [sfSignExp,Pi.neg_apply]
  ring
lemma neg_one_zpow_sfSignExp_neg (d:ℕ) (p:IntPhaseSpace) :
    (-1:ℂ) ^ sfSignExp d (-p)=(-1:ℂ) ^ sfSignExp d p:=by
  have heven:Even (-(2*(1+(d:ℤ))*(p 0+p 1))) :=
    ⟨-((1+(d:ℤ))*(p 0+p 1)),by ring⟩
  rw [sfSignExp_neg,sub_eq_add_neg,zpow_add₀ (by norm_num:(-1:ℂ) ≠ 0),
    heven.neg_one_zpow,mul_one]
namespace AdmissibleTuple
public noncomputable def sfPhase (t:AdmissibleTuple) (A:SL(2,ℤ)) (p:IntPhaseSpace):ℂ :=
  (-1:ℂ) ^ sfSignExp t.d p *
    Complex.exp (-π*I / 12*(rademacherInvariant A:ℂ)) *
    (displacementPhase t.d) ^ (-((t.conductorRatio:ℤ)*t.Q.eval (p 0) (p 1)))
lemma sfPhase_neg (t:AdmissibleTuple) (A:SL(2,ℤ)) (p:IntPhaseSpace) :
    t.sfPhase A (-p)=t.sfPhase A p:=by
  simp only [sfPhase,Pi.neg_apply,neg_one_zpow_sfSignExp_neg,BinaryQF.eval_neg]
lemma sfPhase_ne_zero (t:AdmissibleTuple) (A:SL(2,ℤ)) (p:IntPhaseSpace) :
    t.sfPhase A p ≠ 0 :=
  mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (Complex.exp_ne_zero _))
    (zpow_ne_zero _ (displacementPhase_ne_zero t.d))
lemma sfPhase_zero (t:AdmissibleTuple) (A:SL(2,ℤ)) :
    t.sfPhase A 0=-Complex.exp (-π*I / 12*(rademacherInvariant A:ℂ)):=by
  have hsign:sfSignExp t.d 0=2*(t.d:ℤ)+1:=by
    simp only [sfSignExp,Pi.zero_apply]
    ring
  have hodd:(-1:ℂ) ^ (2*(t.d:ℤ)+1)=-1 :=
    (Odd.neg_one_zpow ⟨t.d,rfl⟩)
  simp only [sfPhase,hsign,hodd,Pi.zero_apply,BinaryQF.eval,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,mul_zero,add_zero,neg_zero,zpow_zero,mul_one,neg_mul,
    one_mul]
private lemma transport_parity (D A B C p0 p1 q0 q1:ℤ) (hb:Even D -> Odd B) :
    Even ((D+1) *
      (D*(q0*(1+p1)+q1*(1+p0)+D*(q0*q1))
        - (A*(q0*(2*p0+D*q0))+B*(q0*p1+q1*p0+D*(q0*q1)) +
            C*(q1*(2*p1+D*q1)))
        - (q1*p0 - q0*p1))):=by
  rcases Int.even_or_odd D with hD | hD
  · obtain ⟨o,rfl⟩:=hb hD
    obtain ⟨e,rfl⟩:=hD
    exact Even.mul_left ⟨e*(q0*(1+p1)+q1*(1+p0)+(e+e)*(q0*q1))
      - A*(q0*(p0+e*q0)) - o*(q0*p1+q1*p0) - e*(2*o+1)*(q0*q1)
      - C*(q1*(p1+e*q1)) - q1*p0,by ring⟩ _
  · exact hD.add_one.mul_right _
private lemma transport_sign_collapse (d:ℕ) [NeZero d] (X Y Z:ℤ)
    (h:Even (((d:ℤ)+1)*((d:ℤ)*Y - X - Z))) :
    (-1:ℂ) ^ (((d:ℤ)+1)*((d:ℤ)*Y))*displacementPhase d ^ (-((d:ℤ)*X)) =
      displacementPhase d ^ ((d:ℤ)*Z):=by
  have hne:(-1:ℂ) ≠ 0:=by norm_num
  rw [show (-((d:ℤ)*X))=(d:ℤ)*(-X) by ring,
    displacementPhase_zpow_d_mul,displacementPhase_zpow_d_mul,<- zpow_add₀ hne,
    show ((d:ℤ)+1)*((d:ℤ)*Y)+((d+1:ℕ):ℤ)*(-X) =
        ((d+1:ℕ):ℤ)*Z+((d:ℤ)+1)*((d:ℤ)*Y - X - Z) by push_cast;ring,
    zpow_add₀ hne,h.neg_one_zpow,mul_one]
private lemma exists_transport_exponents (t:AdmissibleTuple) {p p':IntPhaseSpace}
    (hmod:intPhaseSpaceMod t.d p'=intPhaseSpaceMod t.d p) :
    ∃ X Y Z:ℤ,
      sfSignExp t.d p'=sfSignExp t.d p+((t.d:ℤ)+1)*((t.d:ℤ)*Y) /\
      (t.conductorRatio:ℤ)*t.Q.eval (p' 0) (p' 1) =
        (t.conductorRatio:ℤ)*t.Q.eval (p 0) (p 1)+(t.d:ℤ)*X /\
      intSymplecticForm p' p=(t.d:ℤ)*Z /\
      Even (((t.d:ℤ)+1)*((t.d:ℤ)*Y - X - Z)):=by
  have hshift:∀ i,∃ m:ℤ,p' i=p i+(t.d:ℤ)*m:=fun i => by
    obtain ⟨m,hm⟩:=((ZMod.intCast_eq_intCast_iff _ _ _).mp (congrFun hmod i)).dvd
    exact ⟨-m,by linarith⟩
  obtain ⟨q0,hq0⟩:=hshift 0
  obtain ⟨q1,hq1⟩:=hshift 1
  refine ⟨_,_,_,?_,?_,?_,
    transport_parity (t.d:ℤ) ((t.conductorRatio:ℤ)*t.Q.a) ((t.conductorRatio:ℤ)*t.Q.b)
      ((t.conductorRatio:ℤ)*t.Q.c) (p 0) (p 1) q0 q1
      (fun h => (t.odd_gridScaledForm_of_even_d (by exact_mod_cast h)).2.1)⟩
  · simp only [sfSignExp,hq0,hq1];ring
  · simp only [BinaryQF.eval,hq0,hq1];ring
  · simp only [intSymplecticForm,hq0,hq1];ring
lemma sfPhase_transport (t:AdmissibleTuple) (A:SL(2,ℤ)) (p p':IntPhaseSpace)
    (hmod:intPhaseSpaceMod t.d p'=intPhaseSpaceMod t.d p) :
    t.sfPhase A p'=displacementPhase t.d ^ intSymplecticForm p' p*t.sfPhase A p:=by
  obtain ⟨X,Y,Z,hE,hF,hS,hpar⟩:=t.exists_transport_exponents hmod
  rw [sfPhase,sfPhase,hE,hS,hF,zpow_add₀ (by norm_num:(-1:ℂ) ≠ 0),neg_add,
    zpow_add₀ (displacementPhase_ne_zero t.d),<- transport_sign_collapse t.d X Y Z hpar]
  ring
end AdmissibleTuple
namespace RankOneAdmissibleTuple
public noncomputable def sfPhase (t:RankOneAdmissibleTuple)
    (A:SL(2,ℤ)) (p:IntPhaseSpace):ℂ :=
  t.toAdmissibleTuple.sfPhase A p
lemma sfPhase_of_conductorRatio_eq_one (t:RankOneAdmissibleTuple)
    (h:t.conductorRatio=1) (A:SL(2,ℤ)) (p:IntPhaseSpace) :
    sfPhase t A p =
      (-1:ℂ) ^ sfSignExp t.d p *
        Complex.exp (-π*I / 12*(rademacherInvariant A:ℂ)) *
        (displacementPhase t.d) ^ (-t.Q.eval (p 0) (p 1)):=by
  simp only [sfPhase,AdmissibleTuple.sfPhase,toAdmissibleTuple_conductorRatio,h,
    Nat.cast_one,one_mul,toAdmissibleTuple_d,toAdmissibleTuple_Q]
lemma sfPhase_toAdmissibleTuple (t:RankOneAdmissibleTuple) (A:SL(2,ℤ)) (p:IntPhaseSpace) :
    t.toAdmissibleTuple.sfPhase A p=sfPhase t A p:=rfl
end RankOneAdmissibleTuple
end SIC
end
end
section -- SICs.Admissible.ShiftArithmetic
namespace SIC
namespace AdmissibleTuple
public def IsShiftCoprime (t:AdmissibleTuple) (lam:ℤ):Prop :=
  IsCoprime (2*lam+(t.triple.towerDimension:ℤ) - 1) (t.d:ℤ)
end AdmissibleTuple
namespace RankOneAdmissibleTuple
public def IsShiftCoprime (t:RankOneAdmissibleTuple) (lam:ℤ):Prop :=
  t.toAdmissibleTuple.IsShiftCoprime lam
end RankOneAdmissibleTuple
end SIC
end
section -- SICs.Ghost.Shifts
noncomputable section
open scoped MatrixGroups
namespace SIC
public def shiftZaunerAction (lam:ℤ) (Lz:Matrix (Fin (2)) (Fin (2)) (ℤ)) (q:IntPhaseSpace) :
    IntPhaseSpace :=
  Matrix.mulVec (lam • (1:Matrix (Fin (2)) (Fin (2)) (ℤ))+Lz) q
public def shiftRationalPoint (d:ℕ) (q:IntPhaseSpace):Fin 2 -> ℚ :=
  fun i => (q i:ℚ) / (d:ℚ)
lemma shiftRationalPoint_eq_cons (d:ℕ) (q:IntPhaseSpace) :
    shiftRationalPoint d q=![(q 0:ℚ) / d,(q 1:ℚ) / d]:=by
  funext i
  fin_cases i <;> rfl
@[simp]
lemma shiftRationalPoint_zero (d:ℕ):shiftRationalPoint d 0=0:=by
  funext i
  simp [shiftRationalPoint]
lemma shiftRationalPoint_neg (d:ℕ) (q:IntPhaseSpace) :
    shiftRationalPoint d (-q)=-shiftRationalPoint d q:=by
  funext i
  simp only [shiftRationalPoint,Pi.neg_apply,Int.cast_neg,neg_div]
lemma shiftRationalPoint_sub (d:ℕ) (q p:IntPhaseSpace) :
    shiftRationalPoint d q - shiftRationalPoint d p=shiftRationalPoint d (q - p):=by
  funext i
  simp only [Pi.sub_apply,shiftRationalPoint]
  push_cast
  ring
lemma exists_intCast_shiftRationalPoint_sub_of_mod_eq (d:ℕ) (hd:0 < d)
    {p p':IntPhaseSpace} (h:intPhaseSpaceMod d p'=intPhaseSpaceMod d p) :
    ∀ i,∃ m:ℤ,
      (shiftRationalPoint d p' - shiftRationalPoint d p) i=(m:ℚ):=by
  obtain ⟨a,ha⟩:=exists_eq_add_smul_of_intPhaseSpaceMod_eq d h
  intro i
  refine ⟨a i,?_⟩
  rw [ha]
  simp only [Pi.sub_apply,shiftRationalPoint,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have hdQ:(d:ℚ) ≠ 0:=by positivity
  push_cast
  field_simp
  ring
theorem not_isIntegralIndex_shiftRationalPoint (d:ℕ) (hd:0 < d)
    {p:IntPhaseSpace} (hp:intPhaseSpaceMod d p ≠ 0) :
    ¬ IsIntegralIndex (shiftRationalPoint d p):=by
  rw [shiftRationalPoint_eq_cons]
  apply not_isIntegralIndex_div d hd
  intro hdvd
  exact hp ((intPhaseSpaceMod_eq_zero_iff_dvd d p).mpr hdvd)
theorem isIntegralIndex_shiftRationalPoint_of_mod_eq_zero (d:ℕ) [NeZero d]
    (p:IntPhaseSpace) (hp:intPhaseSpaceMod d p=0) :
    IsIntegralIndex (shiftRationalPoint d p):=by
  obtain ⟨h0,h1⟩:=(intPhaseSpaceMod_eq_zero_iff_dvd d p).mp hp
  have hdQ:(((d:ℤ):ℚ)) ≠ 0:=by exact_mod_cast (NeZero.ne d)
  exact isIntegralIndex_of_coords ⟨p 0 / (d:ℤ),by
    simpa only [shiftRationalPoint_eq_cons,Matrix.cons_val_zero,Int.cast_natCast] using
      (Int.cast_div h0 hdQ).symm⟩ ⟨p 1 / (d:ℤ),by
    simpa [shiftRationalPoint_eq_cons] using (Int.cast_div h1 hdQ).symm⟩
lemma exists_intCast_mul_shiftRationalPoint (d:ℕ) (q:IntPhaseSpace) (i:Fin 2) :
    ∃ n:ℤ,(d:ℚ)*shiftRationalPoint d q i=(n:ℚ):=by
  rcases eq_or_ne ((d:ℚ)) 0 with h | h
  · exact ⟨0,by simp [shiftRationalPoint,h]⟩
  · refine ⟨q i,?_⟩
    simp only [shiftRationalPoint]
    field_simp
lemma exists_intCast_mul_shiftRationalPoint_sub (d:ℕ) (q p:IntPhaseSpace) (i:Fin 2) :
    ∃ n:ℤ,(d:ℚ)*(shiftRationalPoint d q - shiftRationalPoint d p) i=(n:ℚ):=by
  rcases eq_or_ne ((d:ℚ)) 0 with h | h
  · exact ⟨0,by simp [shiftRationalPoint,h]⟩
  · refine ⟨q i - p i,?_⟩
    simp only [Pi.sub_apply,shiftRationalPoint]
    field_simp
    push_cast
    ring
lemma shiftZaunerAction_add (lam c:ℤ) (Lz:Matrix (Fin (2)) (Fin (2)) (ℤ))
    (q:IntPhaseSpace) :
    shiftZaunerAction (lam+c) Lz q=shiftZaunerAction lam Lz q+c • q:=by
  unfold shiftZaunerAction
  rw [add_smul,add_right_comm,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
lemma intSymplecticForm_add_smul (p x q:IntPhaseSpace) (c:ℤ) :
    intSymplecticForm p (x+c • q)=intSymplecticForm p x+c*intSymplecticForm p q:=by
  simp only [intSymplecticForm,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring
lemma intSymplecticForm_add_smul_left (p a q:IntPhaseSpace) (c:ℤ) :
    intSymplecticForm (p+c • a) q=intSymplecticForm p q+c*intSymplecticForm a q:=by
  simp only [intSymplecticForm,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring
namespace AdmissibleTuple
lemma IsAssociatedStabilizerPair.A_mem_gammaSubgroup {t:AdmissibleTuple} {A_t Lz:SL(2,ℤ)}
    (hp:t.IsAssociatedStabilizerPair A_t Lz) {r:Fin 2 -> ℚ}
    (hr:∀ i,∃ n:ℤ,(t.d:ℚ)*r i=(n:ℚ)) :
    A_t ∈ gammaSubgroup r :=
  mem_gammaSubgroup_of_mem_Gamma
    (BinaryQF.mem_stabilityGroupLevel_iff.mp hp.A_mem_stabilityGroupLevel).2 hr
lemma IsAssociatedStabilizerPair.sfModularCocycleReal'_A {t:AdmissibleTuple}
    {A_t Lz:SL(2,ℤ)} (hp:t.IsAssociatedStabilizerPair A_t Lz) (q:IntPhaseSpace) (τ:ℝ) :
    sfModularCocycleReal' (shiftRationalPoint t.d q) A_t τ =
      sfModularCocycleRealTotal (shiftRationalPoint t.d q) A_t
        (hp.A_mem_gammaSubgroup (exists_intCast_mul_shiftRationalPoint t.d q)) τ :=
  sfModularCocycleReal'_of_mem _ _
lemma IsAssociatedStabilizerPair.sfModularCocycleReal'_A_inv {t:AdmissibleTuple}
    {A_t Lz:SL(2,ℤ)} (hp:t.IsAssociatedStabilizerPair A_t Lz) (q p:IntPhaseSpace) (τ:ℝ) :
    sfModularCocycleReal' (shiftRationalPoint t.d q - shiftRationalPoint t.d p) A_t⁻¹ τ =
      sfModularCocycleRealTotal (shiftRationalPoint t.d q - shiftRationalPoint t.d p) A_t⁻¹
        (inv_mem_gammaSubgroup
          (hp.A_mem_gammaSubgroup (exists_intCast_mul_shiftRationalPoint_sub t.d q p))) τ :=
  sfModularCocycleReal'_of_mem _ _
public noncomputable def shiftConvolutionSum (t:AdmissibleTuple)
    (A_t Lz:SL(2,ℤ)) (lam:ℤ)
    (I:PhaseSpaceTransversal t.d) (p:IntPhaseSpace):ℂ :=
  ∑ c:PhaseSpaceMod t.d,
    (standardRoot t.d) ^
        ((t.r:ℤ)*intSymplecticForm p
          (shiftZaunerAction lam (Lz:Matrix (Fin (2)) (Fin (2)) (ℤ)) (I.repr c))) *
      sfModularCocycleReal' (shiftRationalPoint t.d (I.repr c)) A_t t.Q.rootPlus *
      sfModularCocycleReal'
        (shiftRationalPoint t.d (I.repr c) - shiftRationalPoint t.d p) A_t⁻¹ t.Q.rootPlus
public def IsShift (t:AdmissibleTuple) (A_t Lz:SL(2,ℤ))
    (lam:ℤ):Prop :=
  t.IsShiftCoprime lam /\
    ∀ (p:IntPhaseSpace) (I:PhaseSpaceTransversal t.d),
      I.repr 0=0 -> I.repr (intPhaseSpaceMod t.d p)=p ->
      t.shiftConvolutionSum A_t Lz lam I p =
        if intPhaseSpaceMod t.d p=0 then (t.d:ℂ) ^ 2 else 0
theorem IsShift.isShiftCoprime {t:AdmissibleTuple} {A Lz:SL(2,ℤ)} {lam:ℤ}
    (h:t.IsShift A Lz lam):t.IsShiftCoprime lam:=h.1
theorem IsShift.convolution_eq {t:AdmissibleTuple} {A Lz:SL(2,ℤ)} {lam:ℤ}
    (h:t.IsShift A Lz lam) (p:IntPhaseSpace) (I:PhaseSpaceTransversal t.d)
    (hI0:I.repr 0=0) (hIp:I.repr (intPhaseSpaceMod t.d p)=p) :
    t.shiftConvolutionSum A Lz lam I p =
      if intPhaseSpaceMod t.d p=0 then (t.d:ℂ) ^ 2 else 0:=h.2 p I hI0 hIp
theorem IsShift.intro {t:AdmissibleTuple} {A Lz:SL(2,ℤ)} {lam:ℤ}
    (hc:t.IsShiftCoprime lam)
    (he:∀ (p:IntPhaseSpace) (I:PhaseSpaceTransversal t.d),
      I.repr 0=0 -> I.repr (intPhaseSpaceMod t.d p)=p ->
        t.shiftConvolutionSum A Lz lam I p =
          if intPhaseSpaceMod t.d p=0 then (t.d:ℂ) ^ 2 else 0) :
    t.IsShift A Lz lam:=⟨hc,he⟩
end AdmissibleTuple
end SIC
end
end
section -- SICs.Ghost.CandidateOverlaps
noncomputable section
open scoped MatrixGroups
namespace SIC
namespace AdmissibleTuple
theorem IsAssociatedStabilizerPair.sfModularCocycleRealTotal_shiftRationalPoint_congr
    {t:AdmissibleTuple} {A_t Lz:SL(2,ℤ)}
    (h:t.IsAssociatedStabilizerPair A_t Lz) (p p':IntPhaseSpace)
    (hmod:intPhaseSpaceMod t.d p'=intPhaseSpaceMod t.d p)
    (hp:intPhaseSpaceMod t.d p ≠ 0) :
    sfModularCocycleRealTotal (shiftRationalPoint t.d p') A_t
        (h.A_mem_gammaSubgroup (exists_intCast_mul_shiftRationalPoint t.d p')) t.Q.rootPlus =
      sfModularCocycleRealTotal (shiftRationalPoint t.d p) A_t
        (h.A_mem_gammaSubgroup (exists_intCast_mul_shiftRationalPoint t.d p)) t.Q.rootPlus:=by
  have hd:0 < t.d:=by
    rw [t.d_eq_dimension]
    exact t.triple.dimension_pos
  exact sfModularCocycleRealTotal_congr_of_sub_intVec
    (shiftRationalPoint t.d p) (shiftRationalPoint t.d p') A_t
    (h.A_mem_gammaSubgroup (exists_intCast_mul_shiftRationalPoint t.d p))
    (h.A_mem_gammaSubgroup (exists_intCast_mul_shiftRationalPoint t.d p'))
    t.form_admissible.rootPlus_irrational
    (not_isIntegralIndex_shiftRationalPoint t.d hd hp)
    h.ofReal_rootPlus_mem_sfDomain h.ofReal_rootPlus_mem_sfDomain_inv
    h.flt_A_rootPlus h.lowerLeft_A_ne_zero
    (exists_intCast_shiftRationalPoint_sub_of_mod_eq t.d hd hmod)
public noncomputable def candidateNormGhostOverlap (t:AdmissibleTuple) (A:SL(2,ℤ))
    (p:IntPhaseSpace):ℂ :=
  t.sfPhase A p*sfModularCocycleReal' (shiftRationalPoint t.d p) A t.Q.rootPlus
lemma candidateNormGhostOverlap_eq_sfPhase_mul {t:AdmissibleTuple}
    {A_t Lz:SL(2,ℤ)} (hp:t.IsAssociatedStabilizerPair A_t Lz) (p:IntPhaseSpace) :
    t.candidateNormGhostOverlap A_t p =
      t.sfPhase A_t p *
        sfModularCocycleRealTotal (shiftRationalPoint t.d p) A_t
          (hp.A_mem_gammaSubgroup (exists_intCast_mul_shiftRationalPoint t.d p)) t.Q.rootPlus:=by
  rw [candidateNormGhostOverlap,hp.sfModularCocycleReal'_A]
theorem IsAssociatedStabilizerPair.candidateNormGhostOverlap_quasiperiodic
    {t:AdmissibleTuple} {A_t Lz:SL(2,ℤ)}
    (h:t.IsAssociatedStabilizerPair A_t Lz) :
    IsGhostOverlapQuasiperiodic t.d (t.candidateNormGhostOverlap A_t):=by
  intro p p' hmod hp
  rw [candidateNormGhostOverlap_eq_sfPhase_mul h p',
    candidateNormGhostOverlap_eq_sfPhase_mul h p,
    t.sfPhase_transport A_t p p' hmod,
    h.sfModularCocycleRealTotal_shiftRationalPoint_congr p p' hmod hp]
  ring
theorem IsAssociatedStabilizerPair.candidateNormGhostOverlap_dbar_periodic
    {t:AdmissibleTuple} {A_t Lz:SL(2,ℤ)}
    (h:t.IsAssociatedStabilizerPair A_t Lz) {p p':IntPhaseSpace}
    (hmod:intPhaseSpaceMod (dbar t.d) p'=intPhaseSpaceMod (dbar t.d) p)
    (hp:intPhaseSpaceMod t.d p ≠ 0) :
    t.candidateNormGhostOverlap A_t p'=t.candidateNormGhostOverlap A_t p :=
  h.candidateNormGhostOverlap_quasiperiodic.eq_of_dbar_eq hmod hp
end AdmissibleTuple
end SIC
end
end
section -- SICs.Principal.Admissible
noncomputable section
namespace SIC
namespace RealQuadraticUnitData
lemma RankOneLevel.principal_isConductor
    {d:ℕ} {K:Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    {T:RealQuadraticUnitData K} (L:T.RankOneLevel d) :
    (principalOneSICForm d).IsConductor (NumberField.discr K) (L.f:ℕ):=by
  apply isConductor_principalOneSICForm_of_tower d T.discr_fundamental T.discr_pos L.f.property
  change ((d:ℤ)+1)*((d:ℤ) - 3) =
    (((L.f:ℕ):ℤ) ^ 2*NumberField.discr K)
  exact L.radicand_eq
end RealQuadraticUnitData
lemma principalOneSICForm_isConductor_rankOneField (d:RankOneDimension) :
    (principalOneSICForm d).IsConductor (NumberField.discr (RankOneField d))
      (rankOneFieldLevel d).f :=
  (rankOneFieldLevel d).principal_isConductor
public noncomputable def principalRankOneAdmissibleTuple (d:RankOneDimension) :
    RankOneAdmissibleTuple where
  triple:=(rankOneBundledLevel d).admissibleTriple
  pair:=AdmissiblePair.rankOne d d.property
  Q:=principalOneSICForm d
  associated:=(rankOneBundledLevel d).admissibleTriple_isAssociatedPair
  form_admissible:=isAdmissible_principalOneSICForm d d.property
  formConductor:=(rankOneFieldLevel d).f
  formConductor_spec:=principalOneSICForm_isConductor_rankOneField d
  formConductor_dvd:=by
    rw [(rankOneBundledLevel d).admissibleTriple_towerConductor]
    exact dvd_refl _
@[simp]
lemma principalRankOneAdmissibleTuple_d (d:RankOneDimension) :
    (principalRankOneAdmissibleTuple d).d=d :=
  rfl
@[simp]
lemma principalRankOneAdmissibleTuple_Q (d:RankOneDimension) :
    (principalRankOneAdmissibleTuple d).Q=principalOneSICForm d :=
  rfl
lemma principalRankOneAdmissibleTuple_formConductor (d:RankOneDimension) :
    (principalRankOneAdmissibleTuple d).formConductor =
      (principalRankOneAdmissibleTuple d).triple.towerConductor:=by
  exact (rankOneBundledLevel d).admissibleTriple_towerConductor.symm
lemma principalRankOneAdmissibleTuple_conductorRatio (d:RankOneDimension) :
    (principalRankOneAdmissibleTuple d).conductorRatio=1:=by
  rw [RankOneAdmissibleTuple.conductorRatio_eq_one_iff]
  exact congrArg Subtype.val (principalRankOneAdmissibleTuple_formConductor d)
end SIC
end
end
section -- SICs.SL2Z.DedekindReciprocity
namespace SIC
open Finset
private lemma sum_range_id_cast (n:ℕ) :
    ∑ i ∈ Finset.range n,(i:ℚ)=(n:ℚ)*((n:ℚ) - 1) / 2:=by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ,ih];push_cast;ring
private lemma sum_range_sq (n:ℕ) :
    ∑ i ∈ Finset.range n,(i:ℚ) ^ 2=(n:ℚ)*((n:ℚ) - 1)*(2*(n:ℚ) - 1) / 6:=by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ,ih];push_cast;ring
private lemma sum_range_quadratic (k:ℕ) (A B C:ℚ) :
    ∑ i ∈ Finset.range k,(A*(i:ℚ) ^ 2+B*(i:ℚ)+C) =
      A*((k:ℚ)*((k:ℚ) - 1)*(2*(k:ℚ) - 1) / 6)+B*((k:ℚ)*((k:ℚ) - 1) / 2) +
        C*(k:ℚ):=by
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,<- Finset.mul_sum,
    sum_range_sq,sum_range_id_cast,Finset.sum_const,Finset.card_range]
  ring
private lemma sum_Ico_quadratic (a b:ℕ) (hab:a <= b) (A B C:ℚ) :
    ∑ r ∈ Finset.Ico a b,(A*(r:ℚ) ^ 2+B*(r:ℚ)+C) =
      A*(∑ i ∈ Finset.range b,(i:ℚ) ^ 2 - ∑ i ∈ Finset.range a,(i:ℚ) ^ 2) +
        B*(∑ i ∈ Finset.range b,(i:ℚ) - ∑ i ∈ Finset.range a,(i:ℚ)) +
        C*((b:ℚ) - (a:ℚ)):=by
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,<- Finset.mul_sum,
    Finset.sum_Ico_eq_sub (fun i => (i:ℚ) ^ 2) hab,Finset.sum_Ico_eq_sub (fun i => (i:ℚ)) hab,
    Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub hab]
  ring
section Shift
variable (k:ℕ) (g:ℤ -> ℚ)
private lemma sum_range_succ_shift_of_periodic (hg:∀ n:ℤ,g (n+k)=g n) :
    ∑ i ∈ range k,g ((i:ℤ)+1)=∑ i ∈ range k,g (i:ℤ):=by
  have h1:∑ i ∈ range (k+1),g (i:ℤ)=∑ i ∈ range k,g ((i:ℤ)+1)+g 0:=by
    rw [Finset.sum_range_succ' (fun i => g (i:ℤ)) k]
    push_cast
    ring_nf
  have h2:∑ i ∈ range (k+1),g (i:ℤ)=∑ i ∈ range k,g (i:ℤ)+g (k:ℤ):=by
    rw [Finset.sum_range_succ]
  rw [show g (k:ℤ)=g 0 by simpa using hg 0,h1] at h2
  exact add_right_cancel h2
private lemma sum_range_shift_of_periodic (hg:∀ n:ℤ,g (n+k)=g n) (m:ℤ) :
    ∑ i ∈ range k,g ((i:ℤ)+m)=∑ i ∈ range k,g (i:ℤ):=by
  induction m using Int.induction_on with
  | zero => simp
  | succ j ih =>
      have key:=sum_range_succ_shift_of_periodic k (fun n => g (n+j))
        (fun n => by simpa [add_right_comm] using hg (n+j))
      calc ∑ i ∈ range k,g ((i:ℤ)+(j+1))
          = ∑ i ∈ range k,g ((i:ℤ)+1+j):=by
            refine Finset.sum_congr rfl fun i _ => ?_;ring_nf
        _=∑ i ∈ range k,g ((i:ℤ)+j):=key
        _=∑ i ∈ range k,g (i:ℤ):=ih
  | pred j ih =>
      have key:=sum_range_succ_shift_of_periodic k (fun n => g (n+(-j - 1)))
        (fun n => by simpa [add_right_comm] using hg (n+(-j - 1)))
      calc ∑ i ∈ range k,g ((i:ℤ)+(-j - 1))
          = ∑ i ∈ range k,g ((i:ℤ)+1+(-j - 1)):=key.symm
        _=∑ i ∈ range k,g ((i:ℤ)+-j):=by
            refine Finset.sum_congr rfl fun i _ => ?_;ring_nf
        _=∑ i ∈ range k,g (i:ℤ):=ih
end Shift
private lemma dedekindSawtooth_natCast_div_natCast {k i:ℕ} (hi0:0 < i) (hik:i < k) :
    dedekindSawtooth ((i:ℚ) / (k:ℚ))=(i:ℚ) / (k:ℚ) - 1 / 2:=by
  simpa using dedekindSawtooth_natCast_div_of_bounds (a:=i) (b:=k) (j:=0)
    (hi0.trans hik) (by omega) (by omega) (by omega)
private lemma dedekindSawtooth_sum_range_div_self (k:ℕ) (hk:0 < k) :
    ∑ i ∈ range k,dedekindSawtooth ((i:ℚ) / (k:ℚ))=0:=by
  have hkQ:(0:ℚ) < (k:ℚ):=by exact_mod_cast hk
  rw [Finset.range_eq_Ico,Finset.sum_eq_sum_Ico_succ_bot hk]
  have h0:dedekindSawtooth (((0:ℕ):ℚ) / (k:ℚ))=0:=by simp [dedekindSawtooth]
  have hstep:∑ i ∈ Finset.Ico 1 k,dedekindSawtooth ((i:ℚ) / (k:ℚ)) =
      ∑ i ∈ Finset.Ico 1 k,((0:ℚ)*(i:ℚ) ^ 2+(1 / (k:ℚ))*(i:ℚ)+(-(1 / 2))):=by
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi1,hi2⟩:=Finset.mem_Ico.mp hi
    rw [dedekindSawtooth_natCast_div_natCast hi1 hi2]
    ring
  rw [h0,zero_add,hstep,sum_Ico_quadratic 1 k hk]
  simp only [sum_range_sq,sum_range_id_cast]
  push_cast
  field_simp
  ring
private lemma dedekindSawtooth_sum_div_of_pos_of_lt_one (k:ℕ) (hk:0 < k) {x:ℚ}
    (hx0:0 < x) (hx1:x < 1) :
    ∑ i ∈ range k,dedekindSawtooth (((i:ℚ)+x) / (k:ℚ))=dedekindSawtooth x:=by
  have hkQ:(0:ℚ) < (k:ℚ):=by exact_mod_cast hk
  have hstep:∑ i ∈ range k,dedekindSawtooth (((i:ℚ)+x) / (k:ℚ)) =
      ∑ i ∈ range k,((0:ℚ)*(i:ℚ) ^ 2+(1 / (k:ℚ))*(i:ℚ)+(x / (k:ℚ) - 1 / 2)):=by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi0:(0:ℚ) <= (i:ℚ):=by positivity
    have hib1:(i:ℚ)+1 <= (k:ℚ):=by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    have hz0:0 < ((i:ℚ)+x) / (k:ℚ):=div_pos (by linarith) hkQ
    have hf:Int.fract (((i:ℚ)+x) / (k:ℚ))=((i:ℚ)+x) / (k:ℚ) :=
      Int.fract_eq_self.mpr ⟨hz0.le,(div_lt_one hkQ).mpr (by linarith)⟩
    rw [dedekindSawtooth_of_fract_ne_zero (by rw [hf];exact hz0.ne'),hf]
    ring
  have hxf:Int.fract x=x:=Int.fract_eq_self.mpr ⟨hx0.le,hx1⟩
  rw [hstep,sum_range_quadratic,
    dedekindSawtooth_of_fract_ne_zero (by rw [hxf];exact hx0.ne'),hxf]
  field_simp
  ring
lemma dedekindSawtooth_sum_div (k:ℕ) (hk:0 < k) (x:ℚ) :
    ∑ i ∈ range k,dedekindSawtooth (((i:ℚ)+x) / (k:ℚ))=dedekindSawtooth x:=by
  have hkQ:(0:ℚ) < (k:ℚ):=by exact_mod_cast hk
  set y:ℚ:=Int.fract x with hy
  set m:ℤ:=⌊x⌋ with hm
  have hsaw:dedekindSawtooth y=dedekindSawtooth x:=by
    have h:=dedekindSawtooth_add_intCast x (-m)
    rw [show x+((-m:ℤ):ℚ)=y by rw [hy,Int.fract];push_cast;ring] at h
    exact h
  set g:ℤ -> ℚ:=fun n => dedekindSawtooth (((n:ℚ)+y) / (k:ℚ)) with hg
  have hgper:∀ n:ℤ,g (n+k)=g n:=by
    intro n
    change dedekindSawtooth ((((n+k:ℤ):ℚ)+y) / (k:ℚ))=_
    rw [show (((n+k:ℤ):ℚ)+y) / (k:ℚ)=((n:ℚ)+y) / (k:ℚ)+((1:ℤ):ℚ) by
      push_cast;field_simp;ring]
    exact dedekindSawtooth_add_intCast _ 1
  have hlhs:∑ i ∈ range k,dedekindSawtooth (((i:ℚ)+x) / (k:ℚ)) =
      ∑ i ∈ range k,g ((i:ℤ)+m):=by
    refine Finset.sum_congr rfl fun i _ => ?_
    change _=dedekindSawtooth (((((i:ℤ)+m:ℤ))+y:ℚ) / (k:ℚ))
    congr 2
    rw [hy,Int.fract]
    push_cast
    ring
  rw [hlhs,sum_range_shift_of_periodic k g hgper m,<- hsaw]
  rcases eq_or_lt_of_le (Int.fract_nonneg x) with h | h
  · have hy0:y=0:=by rw [hy];exact h.symm
    rw [hy0]
    have hz:∑ i ∈ range k,g (i:ℤ) =
        ∑ i ∈ range k,dedekindSawtooth ((i:ℚ) / (k:ℚ)):=by
      refine Finset.sum_congr rfl fun i _ => ?_
      change dedekindSawtooth ((((i:ℕ):ℚ)+y) / (k:ℚ))=_
      rw [hy0,add_zero]
    rw [hz,dedekindSawtooth_sum_range_div_self k hk,
      dedekindSawtooth_of_den_eq_one (by norm_num)]
  · have hz:∑ i ∈ range k,g (i:ℤ) =
        ∑ i ∈ range k,dedekindSawtooth (((i:ℚ)+y) / (k:ℚ)):=by
      refine Finset.sum_congr rfl fun i _ => ?_
      change dedekindSawtooth ((((i:ℕ):ℚ)+y) / (k:ℚ))=_
      norm_num
    rw [hz]
    exact dedekindSawtooth_sum_div_of_pos_of_lt_one k hk h (Int.fract_lt_one x)
private lemma dedekindSum_one_eq_sum_range (n:ℕ) (hn0:0 < n) :
    dedekindSum 1 (n:ℤ)=∑ r ∈ range n,dedekindSawtooth ((r:ℚ) / (n:ℚ)) ^ 2:=by
  rw [dedekindSum_eq_sum_range 1 n hn0]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [show (r:ℚ)*((1:ℤ):ℚ) / (n:ℚ)=(r:ℚ) / (n:ℚ) by push_cast;ring]
  ring
lemma dedekindSum_one_left (n:ℕ) (hn0:0 < n) :
    dedekindSum 1 (n:ℤ)=-1 / 4+1 / (6*(n:ℚ))+(n:ℚ) / 12:=by
  have hnQ:(0:ℚ) < (n:ℚ):=by exact_mod_cast hn0
  rw [dedekindSum_eq_sum_Ico]
  have hstep:∑ r ∈ Finset.Ico 1 n,
      dedekindSawtooth ((r:ℚ) / (n:ℚ))*dedekindSawtooth ((r:ℚ)*((1:ℤ):ℚ) / (n:ℚ)) =
      ∑ r ∈ Finset.Ico 1 n,
        ((1 / (n:ℚ) ^ 2)*(r:ℚ) ^ 2+(-(1 / (n:ℚ)))*(r:ℚ)+1 / 4):=by
    refine Finset.sum_congr rfl fun r hr => ?_
    obtain ⟨hr1,hr2⟩:=Finset.mem_Ico.mp hr
    rw [show (r:ℚ)*((1:ℤ):ℚ) / (n:ℚ)=(r:ℚ) / (n:ℚ) by push_cast;ring,
      dedekindSawtooth_natCast_div_natCast hr1 hr2]
    field_simp
    ring
  rw [hstep,sum_Ico_quadratic 1 n hn0]
  simp only [sum_range_sq,sum_range_id_cast]
  push_cast
  field_simp
  ring
private lemma crt_sum {h k:ℕ} (hh:0 < h) (hk:0 < k) (hcop:Nat.Coprime h k)
    (F:ℚ -> ℚ) (hF:∀ (x:ℚ) (n:ℤ),F (x+(n:ℚ))=F x) :
    ∑ ρ ∈ range (h*k),F ((ρ:ℚ) / ((h:ℚ)*(k:ℚ))) =
      ∑ μ ∈ range k,∑ v ∈ range h,F ((μ:ℚ) / (k:ℚ)+(v:ℚ) / (h:ℚ)):=by
  classical
  have hhk:0 < h*k:=Nat.mul_pos hh hk
  have hhQ:(h:ℚ) ≠ 0:=by exact_mod_cast hh.ne'
  have hkQ:(k:ℚ) ≠ 0:=by exact_mod_cast hk.ne'
  set φ:ℕ × ℕ -> ℕ:=fun p => (h*p.1+k*p.2) % (h*k) with hφ
  have hinj:Set.InjOn φ ↑(range k ×ˢ range h):=by
    rintro ⟨μ₁,v₁⟩ hp₁ ⟨μ₂,v₂⟩ hp₂ heq
    simp only [Finset.coe_product,Set.mem_prod,Finset.mem_coe,Finset.mem_range] at hp₁ hp₂
    obtain ⟨hμ₁,hv₁⟩:=hp₁
    obtain ⟨hμ₂,hv₂⟩:=hp₂
    have hmod:Nat.ModEq (h*k) (h*μ₁+k*v₁) (h*μ₂+k*v₂):=heq
    have hdvd:((h*k:ℕ):ℤ) ∣ ((h*μ₂+k*v₂:ℕ):ℤ) - ((h*μ₁+k*v₁:ℕ):ℤ) :=
      Nat.modEq_iff_dvd.mp hmod
    push_cast at hdvd
    have hcopZ:IsCoprime (k:ℤ) (h:ℤ):=Nat.isCoprime_iff_coprime.mpr hcop.symm
    have hd2:(k:ℤ) ∣ (h:ℤ)*((μ₂:ℤ) - (μ₁:ℤ))+(k:ℤ)*((v₂:ℤ) - (v₁:ℤ)):=by
      have hd:=(Dvd.intro_left (h:ℤ) rfl:(k:ℤ) ∣ (h:ℤ)*(k:ℤ)).trans hdvd
      rwa [show (h:ℤ)*(μ₂:ℤ)+(k:ℤ)*(v₂:ℤ) -
        ((h:ℤ)*(μ₁:ℤ)+(k:ℤ)*(v₁:ℤ)) =
        (h:ℤ)*((μ₂:ℤ) - (μ₁:ℤ))+(k:ℤ)*((v₂:ℤ) - (v₁:ℤ)) by ring] at hd
    have hkA:(k:ℤ) ∣ (h:ℤ)*((μ₂:ℤ) - (μ₁:ℤ)):=by
      simpa using dvd_sub hd2 (Dvd.intro ((v₂:ℤ) - (v₁:ℤ)) rfl)
    have hμ₁Z:(μ₁:ℤ) < (k:ℤ):=by exact_mod_cast hμ₁
    have hμ₂Z:(μ₂:ℤ) < (k:ℤ):=by exact_mod_cast hμ₂
    have hA:(μ₂:ℤ) - (μ₁:ℤ)=0 :=
      Int.eq_zero_of_abs_lt_dvd (hcopZ.dvd_of_dvd_mul_left hkA) (by rw [abs_lt];omega)
    have hμeq:μ₁=μ₂:=by omega
    subst hμeq
    have hkB:((k:ℤ)*(h:ℤ)) ∣ (k:ℤ)*((v₂:ℤ) - (v₁:ℤ)):=by
      rw [show (h:ℤ)*(μ₁:ℤ)+(k:ℤ)*(v₂:ℤ) -
        ((h:ℤ)*(μ₁:ℤ)+(k:ℤ)*(v₁:ℤ))=(k:ℤ)*((v₂:ℤ) - (v₁:ℤ)) by ring,
        mul_comm (h:ℤ) (k:ℤ)] at hdvd
      exact hdvd
    have hv₁Z:(v₁:ℤ) < (h:ℤ):=by exact_mod_cast hv₁
    have hv₂Z:(v₂:ℤ) < (h:ℤ):=by exact_mod_cast hv₂
    have hB:(v₂:ℤ) - (v₁:ℤ)=0 :=
      Int.eq_zero_of_abs_lt_dvd
        ((mul_dvd_mul_iff_left (show (k:ℤ) ≠ 0 by exact_mod_cast hk.ne')).mp hkB)
        (by rw [abs_lt];omega)
    have hveq:v₁=v₂:=by omega
    subst hveq
    rfl
  have hsub:Finset.image φ (range k ×ˢ range h) ⊆ range (h*k):=by
    intro x hx
    obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (Nat.mod_lt _ hhk)
  have hcard:(range (h*k)).card <= (Finset.image φ (range k ×ˢ range h)).card:=by
    rw [Finset.card_image_of_injOn hinj,Finset.card_product,Finset.card_range,
      Finset.card_range,Finset.card_range]
    exact le_of_eq (Nat.mul_comm h k)
  rw [<- Finset.eq_of_subset_of_card_le hsub hcard,Finset.sum_image hinj,Finset.sum_product]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun v _ => ?_
  set q:ℕ:=(h*μ+k*v) / (h*k) with hq
  have hmd:φ (μ,v)+(h*k)*q=h*μ+k*v:=Nat.mod_add_div _ _
  have hcastQ:((φ (μ,v):ℕ):ℚ) =
      (h:ℚ)*(μ:ℚ)+(k:ℚ)*(v:ℚ) - (h:ℚ)*(k:ℚ)*(q:ℚ):=by
    have hc:=congrArg (fun n:ℕ => (n:ℚ)) hmd
    simp only [Nat.cast_add,Nat.cast_mul] at hc
    linarith
  rw [hcastQ,show ((h:ℚ)*(μ:ℚ)+(k:ℚ)*(v:ℚ) - (h:ℚ)*(k:ℚ)*(q:ℚ)) /
      ((h:ℚ)*(k:ℚ))=((μ:ℚ) / (k:ℚ)+(v:ℚ) / (h:ℚ))+((-(q:ℤ):ℤ):ℚ) by
    push_cast
    field_simp
    ring,hF]
section Sums
variable {h k:ℕ}
private lemma lattice_fract_ne_zero {μ v:ℕ} (hh:0 < h) (hk:0 < k)
    (hcop:Nat.Coprime h k) (hμ:μ < k) (hv:v < h) (hne:¬(μ=0 /\ v=0)) :
    Int.fract ((μ:ℚ) / (k:ℚ)+(v:ℚ) / (h:ℚ)) ≠ 0:=by
  have hhQ:(h:ℚ) ≠ 0:=by exact_mod_cast hh.ne'
  have hkQ:(k:ℚ) ≠ 0:=by exact_mod_cast hk.ne'
  intro hfr
  obtain ⟨n,hn⟩:=Int.fract_eq_zero_iff.mp hfr
  have hZ:(h:ℤ)*(μ:ℤ)+(k:ℤ)*(v:ℤ)=n*((h:ℤ)*(k:ℤ)):=by
    have hQ:(h:ℚ)*(μ:ℚ)+(k:ℚ)*(v:ℚ)=(n:ℚ)*((h:ℚ)*(k:ℚ)):=by
      field_simp at hn
      linarith [hn]
    exact_mod_cast hQ
  have hhZ:(0:ℤ) < (h:ℤ):=by exact_mod_cast hh
  have hkZ:(0:ℤ) < (k:ℤ):=by exact_mod_cast hk
  have hμZ:(μ:ℤ) < (k:ℤ):=by exact_mod_cast hμ
  have hvZ:(v:ℤ) < (h:ℤ):=by exact_mod_cast hv
  have hμ0:(0:ℤ) <= (μ:ℤ):=Int.natCast_nonneg μ
  have hv0:(0:ℤ) <= (v:ℤ):=Int.natCast_nonneg v
  have hpos:0 < (h:ℤ)*(μ:ℤ)+(k:ℤ)*(v:ℤ):=by
    rcases Nat.eq_zero_or_pos μ with rfl | hμp
    · have hvp:(0:ℤ) < (v:ℤ):=by exact_mod_cast (by omega:0 < v)
      positivity
    · have:(0:ℤ) < (μ:ℤ):=by exact_mod_cast hμp
      nlinarith
  have hlt:(h:ℤ)*(μ:ℤ)+(k:ℤ)*(v:ℤ) < 2*((h:ℤ)*(k:ℤ)):=by nlinarith
  have hn1:n=1:=by nlinarith
  rw [hn1,one_mul] at hZ
  have hdvd:(k:ℤ) ∣ (h:ℤ)*(μ:ℤ):=⟨(h:ℤ) - (v:ℤ),by linarith [hZ]⟩
  have hcopZ:IsCoprime (k:ℤ) (h:ℤ):=Nat.isCoprime_iff_coprime.mpr hcop.symm
  have hμ0':(μ:ℤ)=0 :=
    Int.eq_zero_of_abs_lt_dvd (hcopZ.dvd_of_dvd_mul_left hdvd) (by rw [abs_lt];omega)
  have hvh:(v:ℤ)=(h:ℤ) :=
    mul_left_cancel₀ hkZ.ne' (by rw [hμ0'] at hZ;linarith:(k:ℤ)*(v:ℤ)=(k:ℤ)*(h:ℤ))
  omega
private lemma lattice_sub_sawtooth_sq {μ v:ℕ} (hh:0 < h) (hk:0 < k)
    (hcop:Nat.Coprime h k) (hμ:μ < k) (hv:v < h) (hne:¬(μ=0 /\ v=0)) :
    ((μ:ℚ) / (k:ℚ)+(v:ℚ) / (h:ℚ) - 1 -
      dedekindSawtooth ((μ:ℚ) / (k:ℚ)+(v:ℚ) / (h:ℚ))) ^ 2=1 / 4:=by
  have hhQ:(0:ℚ) < (h:ℚ):=by exact_mod_cast hh
  have hkQ:(0:ℚ) < (k:ℚ):=by exact_mod_cast hk
  have hμQ:(μ:ℚ) < (k:ℚ):=by exact_mod_cast hμ
  have hvQ:(v:ℚ) < (h:ℚ):=by exact_mod_cast hv
  set z:ℚ:=(μ:ℚ) / (k:ℚ)+(v:ℚ) / (h:ℚ) with hzdef
  have hz0:0 <= z:=by rw [hzdef];positivity
  have hz2:z < 2:=by
    have h1:(μ:ℚ) / (k:ℚ) < 1:=(div_lt_one hkQ).mpr hμQ
    have h2:(v:ℚ) / (h:ℚ) < 1:=(div_lt_one hhQ).mpr hvQ
    rw [hzdef];linarith
  rw [dedekindSawtooth_of_fract_ne_zero (lattice_fract_ne_zero hh hk hcop hμ hv hne),Int.fract]
  have hfl0:0 <= ⌊z⌋:=Int.floor_nonneg.mpr hz0
  have hfl2:⌊z⌋ < 2:=Int.floor_lt.mpr (by exact_mod_cast hz2)
  have hfl:⌊z⌋=0 \/ ⌊z⌋=1:=by omega
  rcases hfl with h1 | h1 <;> rw [h1,hzdef] <;> push_cast <;> ring
private lemma reciprocity_sumT (hh:0 < h) (hk:0 < k) (hcop:Nat.Coprime h k) :
    ∑ μ ∈ range k,∑ v ∈ range h,
        ((μ:ℚ) / (k:ℚ)+(v:ℚ) / (h:ℚ) - 1 -
          dedekindSawtooth ((μ:ℚ) / (k:ℚ)+(v:ℚ) / (h:ℚ))) ^ 2 =
      (h:ℚ)*(k:ℚ) / 4+3 / 4:=by
  have hpt:∀ μ ∈ range k,
      ∑ v ∈ range h,((μ:ℚ) / (k:ℚ)+(v:ℚ) / (h:ℚ) - 1 -
          dedekindSawtooth ((μ:ℚ) / (k:ℚ)+(v:ℚ) / (h:ℚ))) ^ 2 =
        (h:ℚ) / 4+(if μ=0 then 3 / 4 else 0):=by
    intro μ hμ
    have hμk:μ < k:=Finset.mem_range.mp hμ
    rcases eq_or_ne μ 0 with rfl | hμ0
    · rw [if_pos rfl,Finset.range_eq_Ico,Finset.sum_eq_sum_Ico_succ_bot hh]
      have h00:(((0:ℕ):ℚ) / (k:ℚ)+((0:ℕ):ℚ) / (h:ℚ) - 1 -
          dedekindSawtooth (((0:ℕ):ℚ) / (k:ℚ)+((0:ℕ):ℚ) / (h:ℚ))) ^ 2=1:=by
        norm_num [dedekindSawtooth]
      have hrest:∑ v ∈ Finset.Ico 1 h,(((0:ℕ):ℚ) / (k:ℚ)+(v:ℚ) / (h:ℚ) - 1 -
          dedekindSawtooth (((0:ℕ):ℚ) / (k:ℚ)+(v:ℚ) / (h:ℚ))) ^ 2 =
          ((h:ℚ) - 1) / 4:=by
        rw [Finset.sum_congr rfl (fun v hv => lattice_sub_sawtooth_sq hh hk hcop hμk
            (Finset.mem_Ico.mp hv).2 (by have h1v:=(Finset.mem_Ico.mp hv).1;omega)),
          Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub hh]
        push_cast
        ring
      rw [h00,hrest]
      ring
    · rw [if_neg hμ0,
        Finset.sum_congr rfl (fun v hv => lattice_sub_sawtooth_sq hh hk hcop hμk
          (Finset.mem_range.mp hv) (by simp [hμ0])),
        Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      ring
  rw [Finset.sum_congr rfl hpt,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,Finset.sum_ite_eq' (range k) 0 (fun _ => (3:ℚ) / 4),
    if_pos (Finset.mem_range.mpr hk)]
  ring
private lemma reciprocity_sumS1 (hh:0 < h) (hk:0 < k) :
    ∑ μ ∈ range k,∑ v ∈ range h,((μ:ℚ) / (k:ℚ)+(v:ℚ) / (h:ℚ) - 1) ^ 2 =
      (h:ℚ)*(k:ℚ) / 6+(h:ℚ) / (6*(k:ℚ))+(k:ℚ) / (6*(h:ℚ))+1 / 2:=by
  have hhQ:(h:ℚ) ≠ 0:=by exact_mod_cast hh.ne'
  have hkQ:(k:ℚ) ≠ 0:=by exact_mod_cast hk.ne'
  have inner:∀ μ ∈ range k,
      ∑ v ∈ range h,((μ:ℚ) / (k:ℚ)+(v:ℚ) / (h:ℚ) - 1) ^ 2 =
        ((h:ℚ) / (k:ℚ) ^ 2)*(μ:ℚ) ^ 2+(-(((h:ℚ)+1) / (k:ℚ)))*(μ:ℚ) +
          (((h:ℚ) - 1)*(2*(h:ℚ) - 1) / (6*(h:ℚ))+1):=by
    intro μ _
    rw [show (∑ v ∈ range h,((μ:ℚ) / (k:ℚ)+(v:ℚ) / (h:ℚ) - 1) ^ 2) =
        ∑ v ∈ range h,((1 / (h:ℚ) ^ 2)*(v:ℚ) ^ 2 +
          (2*((μ:ℚ) / (k:ℚ) - 1) / (h:ℚ))*(v:ℚ)+((μ:ℚ) / (k:ℚ) - 1) ^ 2)
      from Finset.sum_congr rfl fun v _ => by ring,sum_range_quadratic]
    field_simp
    ring
  rw [Finset.sum_congr rfl inner,sum_range_quadratic]
  field_simp
  ring
private lemma reciprocity_sumS3 (hh:0 < h) (hk:0 < k) (hcop:Nat.Coprime h k) :
    ∑ μ ∈ range k,∑ v ∈ range h,
        dedekindSawtooth ((μ:ℚ) / (k:ℚ)+(v:ℚ) / (h:ℚ)) ^ 2 =
      -1 / 4+1 / (6*((h:ℚ)*(k:ℚ)))+(h:ℚ)*(k:ℚ) / 12:=by
  have hhk:0 < h*k:=Nat.mul_pos hh hk
  have hcrt:=crt_sum hh hk hcop (fun z => dedekindSawtooth z ^ 2)
    (fun x n => by rw [dedekindSawtooth_add_intCast])
  rw [<- hcrt,show ((h:ℚ)*(k:ℚ))=((h*k:ℕ):ℚ) by push_cast;ring,
    <- dedekindSum_one_eq_sum_range (h*k) hhk,dedekindSum_one_left (h*k) hhk]
end Sums
section Reciprocity
variable {h k:ℕ}
private lemma reciprocity_sumS (hh:0 < h) (hk:0 < k) :
    dedekindSum (h:ℤ) (k:ℤ)+dedekindSum (k:ℤ) (h:ℤ) =
      ∑ μ ∈ range k,∑ v ∈ range h,
        dedekindSawtooth ((μ:ℚ) / (k:ℚ)+(v:ℚ) / (h:ℚ)) *
          ((μ:ℚ) / (k:ℚ)+(v:ℚ) / (h:ℚ) - 1):=by
  have hhQ:(h:ℚ) ≠ 0:=by exact_mod_cast hh.ne'
  have hkQ:(k:ℚ) ≠ 0:=by exact_mod_cast hk.ne'
  have hfirst:dedekindSum (h:ℤ) (k:ℤ) =
      ∑ μ ∈ range k,∑ v ∈ range h,
        dedekindSawtooth ((μ:ℚ) / (k:ℚ)+(v:ℚ) / (h:ℚ)) *
          dedekindSawtooth ((μ:ℚ) / (k:ℚ)):=by
    rw [dedekindSum_eq_sum_range (h:ℤ) k hk]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [show (μ:ℚ)*(((h:ℕ):ℤ):ℚ) / (k:ℚ)=(μ:ℚ)*(h:ℚ) / (k:ℚ) by
        push_cast;ring,
      <- dedekindSawtooth_sum_div h hh ((μ:ℚ)*(h:ℚ) / (k:ℚ)),Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [show ((v:ℚ)+(μ:ℚ)*(h:ℚ) / (k:ℚ)) / (h:ℚ) =
      (μ:ℚ) / (k:ℚ)+(v:ℚ) / (h:ℚ) by field_simp;ring]
    ring
  have hsecond:dedekindSum (k:ℤ) (h:ℤ) =
      ∑ μ ∈ range k,∑ v ∈ range h,
        dedekindSawtooth ((μ:ℚ) / (k:ℚ)+(v:ℚ) / (h:ℚ)) *
          dedekindSawtooth ((v:ℚ) / (h:ℚ)):=by
    rw [dedekindSum_eq_sum_range (k:ℤ) h hh,Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [show (v:ℚ)*(((k:ℕ):ℤ):ℚ) / (h:ℚ)=(v:ℚ)*(k:ℚ) / (h:ℚ) by
        push_cast;ring,
      <- dedekindSawtooth_sum_div k hk ((v:ℚ)*(k:ℚ) / (h:ℚ)),Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [show ((μ:ℚ)+(v:ℚ)*(k:ℚ) / (h:ℚ)) / (k:ℚ) =
      (μ:ℚ) / (k:ℚ)+(v:ℚ) / (h:ℚ) by field_simp]
    ring
  have hE1:∀ μ ∈ range k,
      ∑ v ∈ range h,dedekindSawtooth ((μ:ℚ) / (k:ℚ)+(v:ℚ) / (h:ℚ)) *
          dedekindSawtooth ((μ:ℚ) / (k:ℚ)) =
        ∑ v ∈ range h,dedekindSawtooth ((μ:ℚ) / (k:ℚ)+(v:ℚ) / (h:ℚ)) *
          ((μ:ℚ) / (k:ℚ) - 1 / 2):=by
    intro μ hμ
    rcases eq_or_ne μ 0 with rfl | hμ0
    · rw [show dedekindSawtooth (((0:ℕ):ℚ) / (k:ℚ))=0 by simp [dedekindSawtooth],
        <- Finset.sum_mul,<- Finset.sum_mul,
        show ∑ v ∈ range h,dedekindSawtooth (((0:ℕ):ℚ) / (k:ℚ)+(v:ℚ) / (h:ℚ)) =
          ∑ v ∈ range h,dedekindSawtooth ((v:ℚ) / (h:ℚ)) from
            Finset.sum_congr rfl fun v _ => by norm_num,
        dedekindSawtooth_sum_range_div_self h hh]
      ring
    · rw [dedekindSawtooth_natCast_div_natCast (Nat.pos_of_ne_zero hμ0) (Finset.mem_range.mp hμ)]
  have hE2:∑ μ ∈ range k,∑ v ∈ range h,
        dedekindSawtooth ((μ:ℚ) / (k:ℚ)+(v:ℚ) / (h:ℚ)) *
          dedekindSawtooth ((v:ℚ) / (h:ℚ)) =
      ∑ μ ∈ range k,∑ v ∈ range h,
        dedekindSawtooth ((μ:ℚ) / (k:ℚ)+(v:ℚ) / (h:ℚ))*((v:ℚ) / (h:ℚ) - 1 / 2):=by
    have hinner:∀ μ ∈ range k,
        ∑ v ∈ range h,dedekindSawtooth ((μ:ℚ) / (k:ℚ)+(v:ℚ) / (h:ℚ)) *
            dedekindSawtooth ((v:ℚ) / (h:ℚ)) =
          (∑ v ∈ range h,dedekindSawtooth ((μ:ℚ) / (k:ℚ)+(v:ℚ) / (h:ℚ)) *
            ((v:ℚ) / (h:ℚ) - 1 / 2))+dedekindSawtooth ((μ:ℚ) / (k:ℚ))*(1 / 2):=by
      intro μ _
      have hIco:∑ v ∈ Finset.Ico 1 h,
            dedekindSawtooth ((μ:ℚ) / (k:ℚ)+(v:ℚ) / (h:ℚ)) *
              dedekindSawtooth ((v:ℚ) / (h:ℚ)) =
          ∑ v ∈ Finset.Ico 1 h,dedekindSawtooth ((μ:ℚ) / (k:ℚ)+(v:ℚ) / (h:ℚ)) *
            ((v:ℚ) / (h:ℚ) - 1 / 2) :=
        Finset.sum_congr rfl fun v hv => by
          rw [dedekindSawtooth_natCast_div_natCast (Finset.mem_Ico.mp hv).1
            (Finset.mem_Ico.mp hv).2]
      simp only [Finset.range_eq_Ico]
      rw [Finset.sum_eq_sum_Ico_succ_bot hh,Finset.sum_eq_sum_Ico_succ_bot hh,hIco,
        show dedekindSawtooth (((0:ℕ):ℚ) / (h:ℚ))=0 by simp [dedekindSawtooth],
        show dedekindSawtooth ((μ:ℚ) / (k:ℚ)+((0:ℕ):ℚ) / (h:ℚ)) =
          dedekindSawtooth ((μ:ℚ) / (k:ℚ)) by norm_num]
      push_cast
      ring
    rw [Finset.sum_congr rfl hinner,Finset.sum_add_distrib,<- Finset.sum_mul,
      dedekindSawtooth_sum_range_div_self k hk,zero_mul,add_zero]
  rw [hfirst,hsecond,Finset.sum_congr rfl hE1,hE2,<- Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [<- Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring
private lemma dedekindSum_reciprocity_nat (hh:0 < h) (hk:0 < k) (hcop:Nat.Coprime h k) :
    dedekindSum (h:ℤ) (k:ℤ)+dedekindSum (k:ℤ) (h:ℤ) =
      -1 / 4+((h:ℚ) / (k:ℚ)+(k:ℚ) / (h:ℚ)+1 / ((h:ℚ)*(k:ℚ))) / 12:=by
  have hexp:∑ μ ∈ range k,∑ v ∈ range h,
        ((μ:ℚ) / (k:ℚ)+(v:ℚ) / (h:ℚ) - 1 -
          dedekindSawtooth ((μ:ℚ) / (k:ℚ)+(v:ℚ) / (h:ℚ))) ^ 2 =
      (∑ μ ∈ range k,∑ v ∈ range h,((μ:ℚ) / (k:ℚ)+(v:ℚ) / (h:ℚ) - 1) ^ 2) -
        2*(∑ μ ∈ range k,∑ v ∈ range h,
          dedekindSawtooth ((μ:ℚ) / (k:ℚ)+(v:ℚ) / (h:ℚ)) *
            ((μ:ℚ) / (k:ℚ)+(v:ℚ) / (h:ℚ) - 1)) +
        ∑ μ ∈ range k,∑ v ∈ range h,
          dedekindSawtooth ((μ:ℚ) / (k:ℚ)+(v:ℚ) / (h:ℚ)) ^ 2:=by
    rw [Finset.mul_sum,<- Finset.sum_sub_distrib,<- Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum,<- Finset.sum_sub_distrib,<- Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [reciprocity_sumS hh hk]
  linear_combination (hexp+reciprocity_sumS1 hh hk+reciprocity_sumS3 hh hk hcop -
    reciprocity_sumT hh hk hcop) / 2
end Reciprocity
theorem dedekindSum_reciprocity {h k:ℤ} (hh:0 < h) (hk:0 < k) (hcop:IsCoprime h k) :
    dedekindSum h k+dedekindSum k h =
      -1 / 4+((h:ℚ) / (k:ℚ)+(k:ℚ) / (h:ℚ)+1 / ((h:ℚ)*(k:ℚ))) / 12:=by
  obtain ⟨H,rfl⟩:=Int.eq_ofNat_of_zero_le hh.le
  obtain ⟨K,rfl⟩:=Int.eq_ofNat_of_zero_le hk.le
  rw [dedekindSum_reciprocity_nat (by exact_mod_cast hh) (by exact_mod_cast hk)
    (Nat.isCoprime_iff_coprime.mp hcop)]
  push_cast
  ring
lemma dedekindSum_reciprocity_mul {h k:ℤ} (hh:0 < h) (hk:0 < k) (hcop:IsCoprime h k) :
    12*(h:ℚ)*(k:ℚ)*(dedekindSum h k+dedekindSum k h) =
      -3*(h:ℚ)*(k:ℚ)+(h:ℚ) ^ 2+(k:ℚ) ^ 2+1:=by
  have hhQ:(h:ℚ) ≠ 0:=Int.cast_ne_zero.mpr hh.ne'
  have hkQ:(k:ℚ) ≠ 0:=Int.cast_ne_zero.mpr hk.ne'
  rw [dedekindSum_reciprocity hh hk hcop]
  field_simp
  ring
theorem dedekindSum_reciprocity_signed {a k:ℤ}
    (ha:a ≠ 0) (hk:k ≠ 0) (hcop:IsCoprime a k) :
    12*(Int.sign k:ℚ)*dedekindSum a k +
      12*(Int.sign a:ℚ)*dedekindSum k a =
      -3*(Int.sign (a*k):ℚ) +
      (a:ℚ) / (k:ℚ)+(k:ℚ) / (a:ℚ)+1 / ((a:ℚ)*(k:ℚ)):=by
  rcases lt_or_gt_of_ne ha with ha | ha
  · rcases lt_or_gt_of_ne hk with hk | hk
    · obtain ⟨A,rfl⟩:∃ A:ℤ,a=-A:=⟨-a,by ring⟩
      obtain ⟨K,rfl⟩:∃ K:ℤ,k=-K:=⟨-k,by ring⟩
      have hA:0 < A:=by omega
      have hK:0 < K:=by omega
      have hc:IsCoprime A K:=by simpa only [neg_neg] using hcop.neg_left.neg_right
      have hrec:=dedekindSum_reciprocity hA hK hc
      simp [Int.sign_mul,Int.sign_eq_one_of_pos hA,Int.sign_eq_one_of_pos hK,
        dedekindSum_neg_left,dedekindSum_neg_right] at *
      linear_combination 12*hrec
    · obtain ⟨A,rfl⟩:∃ A:ℤ,a=-A:=⟨-a,by ring⟩
      have hA:0 < A:=by omega
      have hc:IsCoprime A k:=by simpa only [neg_neg] using hcop.neg_left
      have hrec:=dedekindSum_reciprocity hA hk hc
      simp [Int.sign_mul,Int.sign_eq_one_of_pos hA,Int.sign_eq_one_of_pos hk,
        dedekindSum_neg_left,dedekindSum_neg_right] at *
      linear_combination -12*hrec
  · rcases lt_or_gt_of_ne hk with hk | hk
    · obtain ⟨K,rfl⟩:∃ K:ℤ,k=-K:=⟨-k,by ring⟩
      have hK:0 < K:=by omega
      have hc:IsCoprime a K:=by simpa only [neg_neg] using hcop.neg_right
      have hrec:=dedekindSum_reciprocity ha hK hc
      simp [Int.sign_mul,Int.sign_eq_one_of_pos ha,Int.sign_eq_one_of_pos hK,
        dedekindSum_neg_left,dedekindSum_neg_right] at *
      linear_combination -12*hrec
    · have hrec:=dedekindSum_reciprocity ha hk hcop
      simp [Int.sign_mul,Int.sign_eq_one_of_pos ha,Int.sign_eq_one_of_pos hk] at *
      linear_combination 12*hrec
 lemma dedekindSum_self_sq_sub_one (n:ℕ) (hn:2 <= n) :
    dedekindSum (n:ℤ) ((n*n - 1:ℕ):ℤ) =
      ((n:ℚ) ^ 3 - 3*(n:ℚ) ^ 2+3) / (6*((n*n - 1:ℕ):ℚ)):=by
  have hnn:2 <= n*n:=by nlinarith
  have hnpos:0 < n:=by omega
  have hγpos:0 < n*n - 1:=by omega
  have hnZ:(0:ℤ) < ((n:ℕ):ℤ):=by exact_mod_cast hnpos
  have hγZ:(0:ℤ) < ((n*n - 1:ℕ):ℤ):=by exact_mod_cast hγpos
  have hcast:((n*n - 1:ℕ):ℤ)=(n:ℤ)*(n:ℤ) - 1:=by
    push_cast [Nat.cast_sub (by omega:1 <= n*n)];ring
  have hcop:IsCoprime ((n:ℕ):ℤ) ((n*n - 1:ℕ):ℤ) :=
    ⟨(n:ℤ),-1,by rw [hcast];ring⟩
  have hrec:=dedekindSum_reciprocity hnZ hγZ hcop
  rw [show dedekindSum ((n*n - 1:ℕ):ℤ) ((n:ℕ):ℤ) =
      -dedekindSum 1 ((n:ℕ):ℤ) by
        rw [show ((n*n - 1:ℕ):ℤ)=(-1:ℤ)+(n:ℤ)*(n:ℤ) by rw [hcast];ring,
          dedekindSum_add_mul_right,dedekindSum_neg_left],
    dedekindSum_one_left n hnpos] at hrec
  have hnQ:((n:ℕ):ℚ) ≠ 0:=by positivity
  have hγQ:((n*n - 1:ℕ):ℚ)=(n:ℚ) ^ 2 - 1:=by
    push_cast [Nat.cast_sub (by omega:1 <= n*n)];ring
  have hγQ0:(n:ℚ) ^ 2 - 1 ≠ 0:=by
    rw [<- hγQ]
    exact_mod_cast Nat.cast_ne_zero.mpr hγpos.ne'
  push_cast at hrec
  rw [hγQ] at hrec ⊢
  have hS:dedekindSum ((n:ℕ):ℤ) ((n*n - 1:ℕ):ℤ) =
      (-1 / 4+((n:ℚ) / ((n:ℚ) ^ 2 - 1)+((n:ℚ) ^ 2 - 1) / (n:ℚ) +
          1 / ((n:ℚ)*((n:ℚ) ^ 2 - 1))) / 12) +
        (-1 / 4+1 / (6*(n:ℚ))+(n:ℚ) / 12):=by
    linarith [hrec]
  rw [hS]
  field_simp
  ring
end SIC
end
section -- SICs.Principal.Quadratic.Stabilizers
noncomputable section
open scoped MatrixGroups
namespace SIC
public def principalU (d:ℕ):SL(2,ℤ) :=
  ⟨!![(d:ℤ) - 1,-1;1,0],by simp [Matrix.det_fin_two]⟩
@[simp]
lemma coe_principalU (d:ℕ) :
    (principalU d:Matrix (Fin (2)) (Fin (2)) (ℤ)) =
      !![(d:ℤ) - 1,-1;1,0] :=
  rfl
lemma coe_principalU_sq (d:ℕ) :
    ((principalU d ^ 2:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ)) =
      !![(d:ℤ) ^ 2 - 2*d,1 - (d:ℤ);(d:ℤ) - 1,-1]:=by
  rw [Matrix.SpecialLinearGroup.coe_pow,coe_principalU]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ,Matrix.mul_apply,Fin.sum_univ_two,sub_eq_add_neg,mul_comm]
  ring
lemma principalU_eq_T_zpow_mul_S (d:ℕ) :
    principalU d=ModularGroup.T ^ ((d:ℤ) - 1)*ModularGroup.S:=by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [principalU,ModularGroup.coe_T_zpow,Matrix.mul_apply,Fin.sum_univ_two]
lemma principalU_fixes_principalRoot (d:ℕ) (hd:d > 3) :
    (((d:ℝ) - 1)*principalRoot d - 1) / principalRoot d=principalRoot d:=by
  have hroot:principalRoot d ≠ 0:=ne_of_gt
    (lt_trans Real.zero_lt_one (one_lt_principalRoot d hd))
  field_simp
  nlinarith [principalRoot_satisfies_quadratic d hd]
theorem fltDenominator_principalU_principalRoot (d:ℕ) :
    fltDenominator (principalU d:Matrix (Fin (2)) (Fin (2)) (ℤ)) (principalRoot d) =
      principalRoot d:=by
  simp [fltDenominator,coe_principalU]
lemma fltDenominator_principalU_principalRoot_pos (d:ℕ) (hd:3 < d) :
    0 < fltDenominator (principalU d:Matrix (Fin (2)) (Fin (2)) (ℤ)) (principalRoot d):=by
  rw [fltDenominator_principalU_principalRoot]
  exact principalRoot_pos d hd
lemma fltDenominator_principalU_sq_principalRoot (d:ℕ) (hd:3 < d) :
    fltDenominator ((principalU d ^ 2:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ))
      (principalRoot d)=principalRoot d ^ 2:=by
  have hq:=principalRoot_satisfies_quadratic d hd
  rw [fltDenominator,coe_principalU_sq]
  norm_num
  linarith
lemma flt_principalU_principalRoot (d:ℕ) (hd:3 < d) :
    flt ((principalU d:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ)) (principalRoot d) =
      principalRoot d:=by
  simpa [flt,coe_principalU,sub_eq_add_neg] using principalU_fixes_principalRoot d hd
lemma flt_principalU_principalRoot_complex (d:ℕ) (hd:3 < d) :
    flt (principalU d:Matrix (Fin (2)) (Fin (2)) (ℤ)) (principalRoot d:ℂ)=principalRoot d:=by
  rw [<- ofReal_flt];exact_mod_cast flt_principalU_principalRoot d hd
lemma flt_principalU_sq_principalRoot (d:ℕ) (hd:3 < d) :
    flt ((principalU d ^ 2:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ)) (principalRoot d) =
      principalRoot d:=by
  apply flt_pow_of_flt_eq_self ?_ (flt_principalU_principalRoot d hd)
  rw [fltDenominator_principalU_principalRoot]
  exact (principalRoot_pos d hd).ne'
public def principalA (d:ℕ):SL(2,ℤ) :=
  principalU d ^ 3
lemma principalU_mul_principalA_mul_inv (d:ℕ) :
    principalU d*principalA d*(principalU d)⁻¹=principalA d:=by
  change principalU d*principalU d ^ 3*(principalU d)⁻¹=principalU d ^ 3
  group
@[simp]
lemma coe_principalA (d:ℕ) :
    (principalA d:Matrix (Fin (2)) (Fin (2)) (ℤ)) =
      !![((d:ℤ) - 1)*((d:ℤ) ^ 2 - 2*d - 1),
          -(d:ℤ)*((d:ℤ) - 2);
        (d:ℤ)*((d:ℤ) - 2),1 - (d:ℤ)]:=by
  rw [principalA,Matrix.SpecialLinearGroup.coe_pow,coe_principalU]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ,Matrix.mul_apply,Fin.sum_univ_two] <;>
    ring
lemma principalA_lowerLeft_pos (d:ℕ) (hd:3 < d):0 < (principalA d) 1 0:=by
  have hd4:(4:ℤ) <= (d:ℤ):=by exact_mod_cast hd
  rw [show (principalA d) 1 0=(d:ℤ)*((d:ℤ) - 2) from by simp [coe_principalA]]
  nlinarith
lemma principalA_lowerLeft_nonneg (d:ℕ) (hd:3 < d):0 <= (principalA d) 1 0 :=
  (principalA_lowerLeft_pos d hd).le
lemma principalA_eq_T_zpow_mul_S_word (d:ℕ) :
    principalA d =
      ModularGroup.T ^ ((d:ℤ) - 1)*ModularGroup.S *
        (ModularGroup.T ^ ((d:ℤ) - 1)*ModularGroup.S) *
        (ModularGroup.T ^ ((d:ℤ) - 1)*ModularGroup.S):=by
  rw [principalA,principalU_eq_T_zpow_mul_S,pow_succ,pow_two]
lemma det_principalA (d:ℕ) :
    (principalA d:Matrix (Fin (2)) (Fin (2)) (ℤ)).det=1 :=
  (principalA d).property
lemma trace_principalA (d:ℕ) :
    Matrix.trace (principalA d:Matrix (Fin (2)) (Fin (2)) (ℤ)) =
      (d:ℤ) ^ 2*((d:ℤ) - 3)+2:=by
  rw [coe_principalA,Matrix.trace_fin_two]
  simp
  ring
public def principalDilogOrder (d:ℕ):ℕ :=
  d ^ 2*(d - 3)
lemma det_principalA_sub_one (d:ℕ) (hd:3 < d) :
    ((principalA d:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1).det=-(principalDilogOrder d:ℤ):=by
  unfold principalDilogOrder
  simp only [Matrix.det_fin_two,Matrix.sub_apply,Matrix.one_apply]
  simp only [Fin.isValue,coe_principalA,neg_mul,Matrix.of_apply,
    Matrix.cons_val',Matrix.cons_val_zero,Matrix.cons_val_fin_one,
    ↓reduceIte,Matrix.cons_val_one,sub_sub_cancel_left,mul_neg,
    zero_ne_one,sub_zero,one_ne_zero,sub_neg_eq_add,
    Nat.cast_mul,Nat.cast_pow]
  rw [Nat.cast_sub (by omega:3 <= d)]
  ring
lemma zero_lt_trace_principalA (d:ℕ) (hd:d > 3) :
    0 < Matrix.trace (principalA d:Matrix (Fin (2)) (Fin (2)) (ℤ)):=by
  rw [trace_principalA]
  have hd3:0 <= (d:ℤ) - 3:=by omega
  have hnonneg:0 <= (d:ℤ) ^ 2*((d:ℤ) - 3) :=
    mul_nonneg (sq_nonneg _) hd3
  omega
public def principalJacobiFactor (d:ℕ):ℝ :=
  (d:ℝ)*((d:ℝ) - 2)*principalRoot d+(1 - (d:ℝ))
lemma fltDenominator_principalA_principalRoot (d:ℕ) :
    fltDenominator (principalA d:Matrix (Fin (2)) (Fin (2)) (ℤ)) (principalRoot d) =
      principalJacobiFactor d:=by
  rw [fltDenominator,coe_principalA,principalJacobiFactor]
  simp
lemma one_lt_principalJacobiFactor (d:ℕ) (hd:3 < d):1 < principalJacobiFactor d:=by
  have hroot:1 < principalRoot d:=one_lt_principalRoot d hd
  have hdreal:(4:ℝ) <= (d:ℝ):=by exact_mod_cast hd
  have hfac:0 < (d:ℝ)*((d:ℝ) - 2):=by nlinarith
  rw [principalJacobiFactor]
  nlinarith
lemma principalJacobiFactor_pos (d:ℕ) (hd:3 < d):0 < principalJacobiFactor d :=
  lt_trans zero_lt_one (one_lt_principalJacobiFactor d hd)
lemma fltDenominator_principalA_principalRoot_pos (d:ℕ) (hd:3 < d) :
    0 < fltDenominator (principalA d:Matrix (Fin (2)) (Fin (2)) (ℤ)) (principalRoot d):=by
  rw [fltDenominator_principalA_principalRoot]
  exact principalJacobiFactor_pos d hd
lemma principalJacobiFactor_ne_zero (d:ℕ) (hd:3 < d):principalJacobiFactor d ≠ 0 :=
  ne_of_gt (principalJacobiFactor_pos d hd)
lemma principalJacobiFactor_eq_principalRoot_pow_three (d:ℕ) (hd:3 < d) :
    principalJacobiFactor d=principalRoot d ^ 3:=by
  have hq:=principalRoot_satisfies_quadratic d hd
  rw [principalJacobiFactor]
  linear_combination -(principalRoot d+(d:ℝ) - 1)*hq
lemma one_lt_principalRoot_pow_three (d:ℕ) (hd:3 < d) :
    1 < principalRoot d ^ 3:=by
  simpa only [<- principalJacobiFactor_eq_principalRoot_pow_three d hd] using
    one_lt_principalJacobiFactor d hd
lemma principalRoot_pow_three_eq (d:ℕ) (hd:3 < d) :
    principalRoot d ^ 3 =
      (d:ℝ)*((d:ℝ) - 2)*principalRoot d+(1 - (d:ℝ)):=by
  simpa only [principalJacobiFactor] using
    (principalJacobiFactor_eq_principalRoot_pow_three d hd).symm
lemma principalRoot_pow_three_sub_one_irrational (d:ℕ) (hd:3 < d) :
    Irrational (principalRoot d ^ 3 - 1):=by
  let c:ℤ:=(principalA d) 1 0
  have hc:c ≠ 0:=ne_of_gt (principalA_lowerLeft_pos d hd)
  have hρ:Irrational (principalRoot d):=principalRoot_irrational d hd
  have hlin:principalRoot d ^ 3 - 1=(c:ℝ)*principalRoot d - d:=by
    rw [principalRoot_pow_three_eq d hd]
    simp [c,coe_principalA]
    ring
  rw [hlin]
  exact (hρ.intCast_mul hc).sub_intCast d
lemma fltDenominator_principalA_principalRoot_complex (d:ℕ) (hd:3 < d) :
    fltDenominator (principalA d:Matrix (Fin (2)) (Fin (2)) (ℤ)) (principalRoot d:ℂ) =
      (principalRoot d:ℂ) ^ 3:=by
  rw [← ofReal_fltDenominator,← Complex.ofReal_pow]
  exact congrArg Complex.ofReal ((fltDenominator_principalA_principalRoot d).trans (principalJacobiFactor_eq_principalRoot_pow_three d hd))
lemma fltDenominator_principalA_principalRoot_ne_zero (d:ℕ) (hd:3 < d) :
    fltDenominator (principalA d:Matrix (Fin (2)) (Fin (2)) (ℤ)) (principalRoot d:ℂ) ≠ 0:=by
  rw [fltDenominator_principalA_principalRoot_complex d hd]
  exact pow_ne_zero 3 (ofReal_principalRoot_ne_zero d hd)
lemma flt_principalA_principalRoot (d:ℕ) (hd:3 < d) :
    flt (principalA d:Matrix (Fin (2)) (Fin (2)) (ℤ)) (principalRoot d)=principalRoot d:=by
  have hq:=principalRoot_satisfies_quadratic d hd
  have hden:fltDenominator (principalA d:Matrix (Fin (2)) (Fin (2)) (ℤ)) (principalRoot d) ≠ 0:=by
    rw [fltDenominator_principalA_principalRoot]
    exact principalJacobiFactor_ne_zero d hd
  simp only [flt,fltDenominator,coe_principalA] at hden ⊢
  simp only [neg_mul,Fin.isValue,Matrix.of_apply,Matrix.cons_val',Matrix.cons_val_zero,
    Matrix.cons_val_fin_one,Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_one,
    Int.cast_pow,Int.cast_ofNat,Matrix.cons_val_one,Int.cast_neg] at hden ⊢
  rw [div_eq_iff hden]
  linear_combination (-(d:ℝ)*((d:ℝ) - 2))*hq
lemma principalA_numerator_principalRoot (d:ℕ) (hd:3 < d) :
    ((principalA d) 0 0:ℝ)*principalRoot d+((principalA d) 0 1:ℝ) =
      principalRoot d*principalRoot d ^ 3:=by
  have hden:((principalA d) 1 0:ℝ)*principalRoot d +
      ((principalA d) 1 1:ℝ)=principalRoot d ^ 3:=by
    simpa [coe_principalA,principalJacobiFactor] using
      principalJacobiFactor_eq_principalRoot_pow_three d hd
  have hfix:(((principalA d) 0 0:ℝ)*principalRoot d +
      ((principalA d) 0 1:ℝ)) /
      (((principalA d) 1 0:ℝ)*principalRoot d +
        ((principalA d) 1 1:ℝ))=principalRoot d:=by
    simpa only [flt,fltDenominator] using flt_principalA_principalRoot d hd
  have hden0:(((principalA d) 1 0:ℝ)*principalRoot d +
      ((principalA d) 1 1:ℝ)) ≠ 0:=by
    rw [hden]
    exact pow_ne_zero 3 (ne_of_gt (principalRoot_pos d hd))
  simpa only [hden] using (div_eq_iff hden0).mp hfix
lemma principalJacobiFactor_quadratic (d:ℕ) (hd:3 < d) :
    principalJacobiFactor d ^ 2 - ((d:ℝ) ^ 2*((d:ℝ) - 3)+2)*principalJacobiFactor d
        + 1=0:=by
  have hq:=principalRoot_satisfies_quadratic d hd
  rw [principalJacobiFactor]
  linear_combination ((d:ℝ)*((d:ℝ) - 2)) ^ 2*hq
lemma principalJacobiFactor_add_inv (d:ℕ) (hd:3 < d) :
    principalJacobiFactor d+(principalJacobiFactor d)⁻¹=(d:ℝ) ^ 2*((d:ℝ) - 3)+2:=by
  have hne:=principalJacobiFactor_ne_zero d hd
  have hq:=principalJacobiFactor_quadratic d hd
  field_simp
  linear_combination hq
public def principalUMod (d:ℕ):SL(2,ZMod d) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod d)) (principalU d)
@[simp]
lemma coe_principalUMod (d:ℕ) :
    (principalUMod d:Matrix (Fin (2)) (Fin (2)) (ZMod d))=!![-1,-1;1,0]:=by
  rw [principalUMod,Matrix.SpecialLinearGroup.map_apply_coe,
    RingHom.mapMatrix_apply,coe_principalU]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
lemma principalUMod_pow_three (d:ℕ):principalUMod d ^ 3=1:=by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  change ((principalUMod d:Matrix (Fin (2)) (Fin (2)) (ZMod d)) ^ 3) i j =
    (1:Matrix (Fin (2)) (Fin (2)) (ZMod d)) i j
  rw [coe_principalUMod]
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ,Matrix.mul_apply,Fin.sum_univ_two]
lemma principalA_mem_Gamma (d:ℕ) :
    principalA d ∈ CongruenceSubgroup.Gamma d:=by
  rw [CongruenceSubgroup.Gamma_mem']
  rw [principalA,map_pow]
  exact principalUMod_pow_three d
private lemma principalA_dedekindSum (d n:ℕ) (hn2:2 <= n) (hnd1:n+1=d) :
    dedekindSum (n:ℤ) ((d:ℤ)*((d:ℤ) - 2)) =
      ((n:ℚ) ^ 3 - 3*(n:ℚ) ^ 2+3) /
        (6*((d:ℚ)*((d:ℚ) - 2))):=by
  have haux:n*n=d*(d - 2)+1:=by
    rw [<- hnd1]
    have h2:n+1 - 2=n - 1:=by omega
    rw [h2]
    obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le hn2
    subst hk
    have hk1:2+k - 1=k+1:=by omega
    rw [hk1]
    ring
  have hnn1:1 <= n*n:=by nlinarith [haux]
  have hkey:(((n*n - 1:ℕ)):ℤ)=(d:ℤ)*((d:ℤ) - 2):=by
    rw [Nat.cast_sub hnn1]
    have:((n*n:ℕ):ℤ)=((d*(d - 2)+1:ℕ):ℤ):=by exact_mod_cast haux
    rw [this]
    push_cast [Nat.cast_sub (show 2 <= d by omega)]
    ring
  have hkeyQ:(((n*n - 1:ℕ)):ℚ)=(d:ℚ)*((d:ℚ) - 2):=by
    exact_mod_cast hkey
  rw [<- hkey,<- hkeyQ]
  exact dedekindSum_self_sq_sub_one n hn2
lemma rademacherInvariant_principalA (d:ℕ) (hd:3 < d) :
    rademacherInvariant (principalA d)=3*(d:ℚ) - 12:=by
  unfold rademacherInvariant
  rw [coe_principalA]
  simp only [neg_mul,Fin.isValue,Matrix.of_apply,Matrix.cons_val',Matrix.cons_val_zero,
    Matrix.cons_val_fin_one,Matrix.cons_val_one,ne_eq,mul_eq_zero,Int.natCast_eq_zero,not_or,
    Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_one,Int.cast_pow,
    Int.cast_ofNat,Int.sign_mul,Int.cast_neg]
  have hcond:¬d=0 /\ ¬((d:ℤ) - 2)=0:=⟨by omega,by omega⟩
  rw [if_pos hcond]
  have hd0:(0:ℤ) < (d:ℤ):=by omega
  have hd2:(0:ℤ) < (d:ℤ) - 2:=by omega
  have htr:(0:ℤ) < ((d:ℤ) - 1)*((d:ℤ) ^ 2 - 2*(d:ℤ) - 1)+(1 - (d:ℤ)):=by
    nlinarith
  rw [Int.sign_eq_one_of_pos hd0,Int.sign_eq_one_of_pos hd2,Int.sign_eq_one_of_pos htr]
  set n:=d - 1 with hndef
  clear_value n
  have hn2:2 <= n:=by omega
  have hnd1:n+1=d:=by omega
  have hndZ:(n:ℤ)=(d:ℤ) - 1:=by omega
  have hαeq:((d:ℤ) - 1)*((d:ℤ) ^ 2 - 2*(d:ℤ) - 1) =
      -(n:ℤ)+(n:ℤ)*((d:ℤ)*((d:ℤ) - 2)):=by rw [hndZ];ring
  have hfinal:=principalA_dedekindSum d n hn2 hnd1
  rw [hαeq,dedekindSum_add_mul_right,dedekindSum_neg_left,hfinal]
  rw [show (n:ℚ)=(d:ℚ) - 1 by exact_mod_cast hndZ]
  have hd2Q:(d:ℚ) - 2 ≠ 0:=by
    exact_mod_cast (show (d:ℤ) - 2 ≠ 0 by omega)
  field_simp
  ring
end SIC
end
end
section -- SICs.Principal.Ghost.Origin
noncomputable section
open Real
namespace SIC
lemma sqrt_principalJacobiFactor_add_inv (d:ℕ) (hd:3 < d) :
    Real.sqrt (principalJacobiFactor d)+(Real.sqrt (principalJacobiFactor d))⁻¹ =
      ((d:ℝ) - 2)*Real.sqrt ((d:ℝ)+1):=by
  have hjpos:=principalJacobiFactor_pos d hd
  have hdreal:(4:ℝ) <= (d:ℝ):=by exact_mod_cast hd
  have hspos:0 < Real.sqrt (principalJacobiFactor d):=Real.sqrt_pos.mpr hjpos
  have hsq:Real.sqrt (principalJacobiFactor d) ^ 2=principalJacobiFactor d :=
    Real.sq_sqrt (le_of_lt hjpos)
  have hd1:Real.sqrt ((d:ℝ)+1) ^ 2=(d:ℝ)+1:=Real.sq_sqrt (by linarith)
  have hd1pos:0 < Real.sqrt ((d:ℝ)+1):=Real.sqrt_pos.mpr (by linarith)
  have hleft:0 <= Real.sqrt (principalJacobiFactor d) +
      (Real.sqrt (principalJacobiFactor d))⁻¹:=by positivity
  have hright:0 <= ((d:ℝ) - 2)*Real.sqrt ((d:ℝ)+1):=by
    have:(0:ℝ) <= (d:ℝ) - 2:=by linarith
    positivity
  have hsum:=principalJacobiFactor_add_inv d hd
  have hsquares:(Real.sqrt (principalJacobiFactor d) +
      (Real.sqrt (principalJacobiFactor d))⁻¹) ^ 2 =
      (((d:ℝ) - 2)*Real.sqrt ((d:ℝ)+1)) ^ 2:=by
    have hinv:(Real.sqrt (principalJacobiFactor d))⁻¹ ^ 2=(principalJacobiFactor d)⁻¹:=by
      rw [inv_pow,hsq]
    have hmul:Real.sqrt (principalJacobiFactor d) *
        (Real.sqrt (principalJacobiFactor d))⁻¹=1:=mul_inv_cancel₀ (ne_of_gt hspos)
    rw [mul_pow,hd1,add_sq,hsq,hinv,mul_assoc,hmul]
    linarith [hsum]
  nlinarith [hsquares,hleft,hright]
lemma principalTripleDoubleSine_zero (d:ℕ) :
    principalTripleDoubleSine d 0 0=(doubleSine' 1 (principalRoot d) ^ 3)⁻¹:=by
  have harg:principalDoubleSineArg d 0 0=1:=by
    simp [principalDoubleSineArg]
  have hthird:principalThirdIndex d 0 0=0:=by
    simp [principalThirdIndex]
  have hsign:principalSignExp d 0 0=0:=by
    simp [principalSignExp]
  rw [principalTripleDoubleSine,hthird,hsign,harg]
  ring
lemma principalNormGhostOverlap_zero (d:ℕ) [NeZero d] :
    principalNormGhostOverlap d 0=-(((doubleSine' 1 (principalRoot d) ^ 3)⁻¹:ℝ):ℂ):=by
  have hcanon:canonicalIntPhaseSpaceRep d (0:IntPhaseSpace)=0:=by
    funext i
    simp [canonicalIntPhaseSpaceRep]
  have hmod:intPhaseSpaceMod d (0:IntPhaseSpace)=0:=by
    funext i
    simp [intPhaseSpaceMod]
  rw [principalNormGhostOverlap_of_mod_eq_zero d hmod,hcanon]
  have hsymp:intSymplecticForm (0:IntPhaseSpace) (0:IntPhaseSpace)=0:=by
    simp [intSymplecticForm]
  rw [hsymp,zpow_zero,one_mul,show (0:IntPhaseSpace) 0=0 from rfl,
    show (0:IntPhaseSpace) 1=0 from rfl,principalTripleDoubleSine_zero]
lemma principalNormGhostOverlapReal_zero (d:ℕ) [NeZero d] :
    principalNormGhostOverlapReal d 0=-(doubleSine' 1 (principalRoot d) ^ 3)⁻¹:=by
  have h:=principalNormGhostOverlap_zero d
  rw [principalNormGhostOverlapReal,h,Complex.neg_re,Complex.ofReal_re]
theorem sfPhase_zero_mul_sigmaSBase_zero_cube (d:RankOneDimension) :
    (principalRankOneAdmissibleTuple d).sfPhase (principalA d) (0:IntPhaseSpace) *
        sigmaSBase 0 (principalRoot d) ^ 3 =
      principalNormGhostOverlap d (0:IntPhaseSpace):=by
  have hc:(principalRankOneAdmissibleTuple d).conductorRatio=1 :=
    principalRankOneAdmissibleTuple_conductorRatio d
  rw [RankOneAdmissibleTuple.sfPhase_of_conductorRatio_eq_one _ hc]
  simp only [principalRankOneAdmissibleTuple_d,principalRankOneAdmissibleTuple_Q]
  have hsign:sfSignExp d (0:IntPhaseSpace)=2*(d:ℤ)+1:=by
    simp only [sfSignExp,show (0:IntPhaseSpace) 0=0 from rfl,
      show (0:IntPhaseSpace) 1=0 from rfl]
    ring
  have heval :
      (principalOneSICForm d).eval ((0:IntPhaseSpace) 0) ((0:IntPhaseSpace) 1)=0:=by
    simp [BinaryQF.eval,principalOneSICForm]
  rw [hsign,heval,neg_zero,zpow_zero,mul_one]
  have hodd:(-1:ℂ) ^ (2*(d:ℤ)+1)=-1:=by
    rw [zpow_add₀ (show (-1:ℂ) ≠ 0 by norm_num),zpow_mul]
    norm_num
  rw [hodd,rademacherInvariant_principalA d d.property,principalNormGhostOverlap_zero d]
  have hτ0:(principalRoot d:ℝ) ≠ 0:=ne_of_gt (principalRoot_pos d d.property)
  have hcast:(-π*Complex.I / 12*((3*(d:ℚ) - 12:ℚ):ℂ)) =
      -π*Complex.I / 12*(3*(d:ℂ) - 12):=by push_cast;ring
  rw [hcast]
  have hSB:sigmaSBase 0 (principalRoot d) =
      Complex.exp (π*Complex.I / (12*(principalRoot d:ℂ)) *
          ((principalRoot d:ℂ) ^ 2 - 3*(principalRoot d:ℂ)+1)) /
        (doubleSine' 1 (principalRoot d):ℂ):=by
    rw [sigmaSBase,sfExpArg,faddeevSExpArg]
    norm_num
  rw [hSB,div_pow,<- Complex.exp_nat_mul]
  have hquad:(principalRoot d:ℂ) ^ 2 - ((d:ℂ) - 1)*(principalRoot d:ℂ)+1=0:=by
    exact_mod_cast principalRoot_satisfies_quadratic d d.property
  have hexp0:-π*Complex.I / 12*(3*(d:ℂ) - 12) +
      (3:ℕ)*(π*Complex.I / (12*(principalRoot d:ℂ)) *
        ((principalRoot d:ℂ) ^ 2 - 3*(principalRoot d:ℂ)+1))=0:=by
    have hτ0':(principalRoot d:ℂ) ≠ 0:=by exact_mod_cast hτ0
    field_simp
    linear_combination (3*π*Complex.I)*hquad
  have hcombine:Complex.exp (-π*Complex.I / 12*(3*(d:ℂ) - 12)) *
      Complex.exp ((3:ℕ)*(π*Complex.I / (12*(principalRoot d:ℂ)) *
        ((principalRoot d:ℂ) ^ 2 - 3*(principalRoot d:ℂ)+1)))=1:=by
    rw [<- Complex.exp_add,hexp0,Complex.exp_zero]
  rw [show (-1:ℂ)*Complex.exp (-π*Complex.I / 12*(3*(d:ℂ) - 12)) *
        (Complex.exp ((3:ℕ)*(π*Complex.I / (12*(principalRoot d:ℂ)) *
            ((principalRoot d:ℂ) ^ 2 - 3*(principalRoot d:ℂ)+1))) /
          (doubleSine' 1 (principalRoot d):ℂ) ^ 3) =
      -(Complex.exp (-π*Complex.I / 12*(3*(d:ℂ) - 12)) *
          Complex.exp ((3:ℕ)*(π*Complex.I / (12*(principalRoot d:ℂ)) *
            ((principalRoot d:ℂ) ^ 2 - 3*(principalRoot d:ℂ)+1)))) /
        (doubleSine' 1 (principalRoot d):ℂ) ^ 3
      from by ring]
  rw [hcombine]
  push_cast
  ring
theorem doubleSine'_one_principalRoot_pow_three (d:ℕ) (hd:3 < d) :
    doubleSine' 1 (principalRoot d) ^ 3=Real.sqrt (principalJacobiFactor d):=by
  have hrho:0 < principalRoot d:=principalRoot_pos d hd
  have hsqrt_cube:Real.sqrt (principalRoot d ^ 3) =
      Real.sqrt (principalRoot d) ^ 3:=by
    rw [Real.sqrt_eq_iff_mul_self_eq (pow_nonneg hrho.le 3) (pow_nonneg (Real.sqrt_nonneg _) 3)]
    calc
      principalRoot d ^ 3 =
          (Real.sqrt (principalRoot d)*Real.sqrt (principalRoot d)) ^ 3:=by
            rw [Real.mul_self_sqrt hrho.le]
      _=Real.sqrt (principalRoot d) ^ 3*Real.sqrt (principalRoot d) ^ 3:=by ring
  rw [principalJacobiFactor_eq_principalRoot_pow_three d hd,hsqrt_cube]
  change doubleSine 1 (principalRoot d) 1 ^ 3=Real.sqrt (principalRoot d) ^ 3
  rw [doubleSine_one (principalRoot d) hrho]
lemma principalNormGhostOverlapReal_zero_eq (d:RankOneDimension) :
    principalNormGhostOverlapReal d 0=-(Real.sqrt (principalJacobiFactor d))⁻¹:=by
  rw [principalNormGhostOverlapReal_zero,doubleSine'_one_principalRoot_pow_three d d.property]
theorem neg_inv_sqrt_principalJacobiFactor_add_inv (d:ℕ) (hd:3 < d) {x:ℝ}
    (hx:x=-(Real.sqrt (principalJacobiFactor d))⁻¹) :
    x+x⁻¹=-(((d:ℝ) - 2)*Real.sqrt ((d:ℝ)+1)):=by
  have hspos:0 < Real.sqrt (principalJacobiFactor d) :=
    Real.sqrt_pos.mpr (principalJacobiFactor_pos d hd)
  have hsne:Real.sqrt (principalJacobiFactor d) ≠ 0:=ne_of_gt hspos
  rw [hx,inv_neg,inv_inv,<- sqrt_principalJacobiFactor_add_inv d hd]
  ring
theorem principalNormGhostOverlapReal_zero_add_inv (d:RankOneDimension) :
    principalNormGhostOverlapReal d 0+(principalNormGhostOverlapReal d 0)⁻¹ =
      -(((d:ℝ) - 2)*Real.sqrt ((d:ℝ)+1)) :=
  neg_inv_sqrt_principalJacobiFactor_add_inv d d.property (principalNormGhostOverlapReal_zero_eq d)
end SIC
end
end
section -- SICs.Principal.Cocycle.CanonicalReduction
noncomputable section
open scoped MatrixGroups
namespace SIC
public def principalZ (d:ℕ) (p q:ℤ):ℝ :=
  ((q:ℝ)*principalRoot d - (p:ℝ)) / (d:ℝ)
public def principalN (d:ℕ) (p q:ℤ):ℤ :=
  p*((d:ℤ) - 1) - q
public def principalAInvIndexPair (d:ℕ) (p q:ℤ):IntPhaseSpace :=
  (((principalA d)⁻¹:SL(2,ℤ)) :
    Matrix (Fin (2)) (Fin (2)) (ℤ)).mulVec ![p,q]
lemma principalAInvIndexPair_eq (d:ℕ) (p q:ℤ) :
    principalAInvIndexPair d p q =
      ![(1 - (d:ℤ))*p+(d:ℤ)*((d:ℤ) - 2)*q,
        -(d:ℤ)*((d:ℤ) - 2)*p +
          ((d:ℤ) - 1)*((d:ℤ) ^ 2 - 2*d - 1)*q]:=by
  rw [principalAInvIndexPair,Matrix.SpecialLinearGroup.SL2_inv_expl]
  funext i
  fin_cases i <;>
    simp [coe_principalA,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
public def principalAInvReductionM1 (d:ℕ) (p q:ℤ):ℤ :=
  -((d:ℤ) - 2)*p+((d:ℤ) ^ 2 - 3*d+1)*q
public def principalAInvReductionM2 (d:ℕ) (p q:ℤ):ℤ :=
  p - ((d:ℤ) - 2)*q
lemma principalAInvIndexPair_eq_reduction (d:ℕ) (p q:ℤ) :
    principalAInvIndexPair d p q =
      ![p - (d:ℤ)*principalAInvReductionM2 d p q,
        q+(d:ℤ)*principalAInvReductionM1 d p q]:=by
  rw [principalAInvIndexPair_eq]
  funext i
  fin_cases i <;>
    simp [principalAInvReductionM1,principalAInvReductionM2] <;>
    ring
lemma principalDoubleSineArg_step (d:ℕ) (hd:3 < d) (a b:ℤ) :
    ((a:ℝ)*principalRoot d - b) / d / principalRoot d+1 =
      principalDoubleSineArg d b (b*((d:ℤ) - 1) - a):=by
  have hρ0:principalRoot d ≠ 0:=ne_of_gt (principalRoot_pos d hd)
  have hd0:(d:ℝ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega)
  rw [principalDoubleSineArg]
  push_cast
  field_simp
  linear_combination (-(b:ℝ))*principalRoot_satisfies_quadratic d hd
lemma principalZ_add_one_eq (d:ℕ) (p q:ℤ) :
    principalZ d p q+1=principalDoubleSineArg d q p:=by
  rw [principalZ,principalDoubleSineArg]
  ring
lemma principalZ_div_principalRoot_add_one_eq (d:ℕ) (hd:3 < d) (p q:ℤ) :
    principalZ d p q / principalRoot d+1=principalDoubleSineArg d p (principalN d p q):=by
  rw [principalZ,principalN]
  exact principalDoubleSineArg_step d hd q p
lemma principalZ_div_principalRoot_sq_add_one_eq (d:ℕ) (hd:3 < d) (p q:ℤ) :
    principalZ d p q / principalRoot d ^ 2+1 =
      principalDoubleSineArg d (principalN d p q)
        (principalN d p q*((d:ℤ) - 1) - p):=by
  have hstep:=principalZ_div_principalRoot_add_one_eq d hd p q
  have harg:principalZ d p q / principalRoot d =
      ((p:ℝ)*principalRoot d - (principalN d p q:ℝ)) / d:=by
    rw [principalDoubleSineArg] at hstep
    linarith
  rw [sq,<- div_div,harg]
  exact principalDoubleSineArg_step d hd p (principalN d p q)
lemma nQP_principalA (d:ℕ) (hd:d ≠ 0) (p q:ℤ) :
    nQP ![(p:ℚ) / d,(q:ℚ) / d] (principalA d:Matrix (Fin (2)) (Fin (2)) (ℤ)) =
      (q:ℚ) - ((d:ℚ) - 2)*(p:ℚ):=by
  have hd':(d:ℚ) ≠ 0:=Nat.cast_ne_zero.mpr hd
  rw [nQP,coe_principalA]
  simp
  field_simp
  ring
lemma principalN_shift_eq_mul_nQP (d:ℕ) (p q:ℤ) :
    principalN d p q*((d:ℤ) - 1) - p - q=(d:ℤ)*(((d:ℤ) - 2)*p - q):=by
  rw [principalN]
  ring
lemma principalN_shift_eq_neg_nQP (d:ℕ) (hd:d ≠ 0) (p q:ℤ) :
    ((d:ℤ) - 2)*p - q =
      -nQP ![(p:ℚ) / d,(q:ℚ) / d] (principalA d:Matrix (Fin (2)) (Fin (2)) (ℤ)):=by
  rw [nQP_principalA d hd p q]
  push_cast
  ring
public def principalReductionJ (d:ℕ) (p q:ℤ):ℤ:=if p+q <= (d:ℤ) then 1 else 2
lemma principalThirdIndex_eq_reductionJ (d:ℕ) (p q:ℤ)
    (hp0:0 <= p) (hp1:p < (d:ℤ)) (hq0:0 <= q) (hq1:q < (d:ℤ))
    (hne:¬(p=0 /\ q=0)) :
    principalThirdIndex d p q=principalReductionJ d p q*(d:ℤ) - (p+q):=by
  unfold principalThirdIndex principalReductionJ
  split_ifs with h
  · have heq:(-p - q:ℤ)=(1*(d:ℤ) - (p+q))+(d:ℤ)*(-1):=by ring
    rw [heq,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) (by omega)]
  · have heq:(-p - q:ℤ)=(2*(d:ℤ) - (p+q))+(d:ℤ)*(-2):=by ring
    rw [heq,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) (by omega)]
public def principalReductionK (d:ℕ) (p q:ℤ):ℤ:=p - principalReductionJ d p q
lemma principalN_sub_principalThirdIndex_eq (d:ℕ) (p q:ℤ)
    (hp0:0 <= p) (hp1:p < (d:ℤ)) (hq0:0 <= q) (hq1:q < (d:ℤ))
    (hne:¬(p=0 /\ q=0)) :
    principalN d p q - principalThirdIndex d p q=(d:ℤ)*principalReductionK d p q:=by
  rw [principalThirdIndex_eq_reductionJ d p q hp0 hp1 hq0 hq1 hne,principalReductionK,
    principalN]
  ring
public def principalReductionL (d:ℕ) (p q:ℤ):ℤ:=((d:ℤ) - 2)*p - q
lemma principalN_shift_eq_mul_reductionL (d:ℕ) (p q:ℤ) :
    principalN d p q*((d:ℤ) - 1) - p - q=(d:ℤ)*principalReductionL d p q :=
  principalN_shift_eq_mul_nQP d p q
lemma principalZ_div_principalRoot_eq (d:ℕ) (hd:3 < d) (p q:ℤ)
    (hp0:0 <= p) (hp1:p < (d:ℤ)) (hq0:0 <= q) (hq1:q < (d:ℤ))
    (hne:¬(p=0 /\ q=0)) :
    principalZ d p q / principalRoot d =
      (principalDoubleSineArg d p (principalThirdIndex d p q) - 1) -
        (principalReductionK d p q:ℝ):=by
  have h1:=principalZ_div_principalRoot_add_one_eq d hd p q
  have hn:principalN d p q =
      principalThirdIndex d p q+(d:ℤ)*principalReductionK d p q:=by
    have:=principalN_sub_principalThirdIndex_eq d p q hp0 hp1 hq0 hq1 hne
    omega
  rw [hn,principalDoubleSineArg_snd_add_mul d (by omega) p (principalThirdIndex d p q)
    (principalReductionK d p q)] at h1
  linarith
lemma principalZ_div_principalRoot_sq_eq (d:ℕ) (hd:3 < d) (p q:ℤ)
    (hp0:0 <= p) (hp1:p < (d:ℤ)) (hq0:0 <= q) (hq1:q < (d:ℤ))
    (hne:¬(p=0 /\ q=0)) :
    principalZ d p q / principalRoot d ^ 2 =
      (principalDoubleSineArg d (principalThirdIndex d p q) q - 1) +
        (principalReductionK d p q:ℝ)*principalRoot d - (principalReductionL d p q:ℝ):=by
  have h1:=principalZ_div_principalRoot_sq_add_one_eq d hd p q
  have hn:principalN d p q =
      principalThirdIndex d p q+(d:ℤ)*principalReductionK d p q:=by
    have:=principalN_sub_principalThirdIndex_eq d p q hp0 hp1 hq0 hq1 hne
    omega
  have hmnp:principalN d p q*((d:ℤ) - 1) - p =
      q+(d:ℤ)*principalReductionL d p q:=by
    have:=principalN_shift_eq_mul_reductionL d p q
    omega
  rw [hmnp,hn,principalDoubleSineArg_fst_add_mul d (by omega) (principalThirdIndex d p q)
      (q+(d:ℤ)*principalReductionL d p q) (principalReductionK d p q),
    principalDoubleSineArg_snd_add_mul d (by omega) (principalThirdIndex d p q) q
      (principalReductionL d p q)] at h1
  linarith
end SIC
end
end
section -- SICs.Principal.Cocycle.SFReduction
noncomputable section
open Real Complex
namespace SIC
lemma sigmaSBase_triple_eq_of_canon (d:ℕ) (p q:ℤ) (w1 w2 w3:ℝ)
    (h3:w3+1=principalDoubleSineArg d q p)
    (h2:w2+1=principalDoubleSineArg d p (principalThirdIndex d p q))
    (h1:w1+1=principalDoubleSineArg d (principalThirdIndex d p q) q) :
    sigmaSBase w3 (principalRoot d)*sigmaSBase w2 (principalRoot d) *
        sigmaSBase w1 (principalRoot d) =
      (-1:ℂ) ^ principalSignExp d p q*(principalTripleDoubleSine d p q:ℂ) *
        Complex.exp (sfExpArg w1 (principalRoot d)+sfExpArg w2 (principalRoot d) +
          sfExpArg w3 (principalRoot d)):=by
  rw [sigmaSBase_eq_exp_div,sigmaSBase_eq_exp_div,sigmaSBase_eq_exp_div,h1,h2,h3,
    Complex.exp_add,Complex.exp_add,principalTripleDoubleSine]
  push_cast
  have hne1:=(doubleSine_principalDoubleSineArg_pos d q p).ne'
  have hne2:=(doubleSine_principalDoubleSineArg_pos d p (principalThirdIndex d p q)).ne'
  have hne3:=(doubleSine_principalDoubleSineArg_pos d (principalThirdIndex d p q) q).ne'
  have hcast1:((doubleSine' (principalDoubleSineArg d q p) (principalRoot d):ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hne1
  have hcast2:((doubleSine' (principalDoubleSineArg d p (principalThirdIndex d p q))
      (principalRoot d):ℝ):ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr hne2
  have hcast3:((doubleSine' (principalDoubleSineArg d (principalThirdIndex d p q) q)
      (principalRoot d):ℝ):ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr hne3
  field_simp
  have hsq:((-1:ℂ) ^ principalSignExp d p q) ^ 2=1:=by
    rw [<- zpow_natCast ((-1:ℂ) ^ principalSignExp d p q) 2,<- zpow_mul]
    exact Even.neg_one_zpow ⟨principalSignExp d p q,by ring⟩
  exact hsq.symm
theorem principal_sigmaAd_eq (d:ℕ) (p q:ℤ) :
    sigmaS (principalZ d p q) (principalRoot d) 0 0 *
        sigmaS (principalDoubleSineArg d p (principalThirdIndex d p q) - 1) (principalRoot d) 0
          (-principalReductionK d p q) *
        sigmaS (principalDoubleSineArg d (principalThirdIndex d p q) q - 1) (principalRoot d)
          (principalReductionK d p q) (-principalReductionL d p q) =
      qPochhammerFin (principalReductionK d p q)
          (principalDoubleSineArg d (principalThirdIndex d p q) q - 1) (principalRoot d) /
        (qPochhammerFin (principalReductionK d p q)
            ((principalDoubleSineArg d p (principalThirdIndex d p q) - 1) / principalRoot d)
            (-1 / principalRoot d) *
          qPochhammerFin (principalReductionL d p q)
            ((principalDoubleSineArg d (principalThirdIndex d p q) q - 1) / principalRoot d)
            (-1 / principalRoot d)) *
      ((-1:ℂ) ^ principalSignExp d p q*(principalTripleDoubleSine d p q:ℂ) *
        Complex.exp
          (sfExpArg (principalDoubleSineArg d (principalThirdIndex d p q) q - 1)
              (principalRoot d) +
            sfExpArg (principalDoubleSineArg d p (principalThirdIndex d p q) - 1)
              (principalRoot d) +
            sfExpArg (principalZ d p q) (principalRoot d))):=by
  rw [sigmaS_triple_eq,sigmaSBase_triple_eq_of_canon d p q _ _ _
    (principalZ_add_one_eq d p q) (by ring) (by ring)]
  push_cast
  ring
theorem principal_sf_reduction2 (d:ℕ) (hd:3 < d) (p q:ℤ) :
    (principalRankOneAdmissibleTuple ⟨d,hd⟩).sfPhase (principalA d) ![p,q] *
        (sigmaS (principalZ d p q) (principalRoot d) 0 0 *
          sigmaS (principalDoubleSineArg d p (principalThirdIndex d p q) - 1) (principalRoot d) 0
            (-principalReductionK d p q) *
          sigmaS (principalDoubleSineArg d (principalThirdIndex d p q) q - 1) (principalRoot d)
            (principalReductionK d p q) (-principalReductionL d p q)) /
        qPochhammerFin (-principalReductionL d p q)
          (principalZ d p q / principalJacobiFactor d) (principalRoot d) =
      (principalRankOneAdmissibleTuple ⟨d,hd⟩).sfPhase (principalA d) ![p,q] *
        (qPochhammerFin (principalReductionK d p q)
            (principalDoubleSineArg d (principalThirdIndex d p q) q - 1) (principalRoot d) /
          (qPochhammerFin (principalReductionK d p q)
              ((principalDoubleSineArg d p (principalThirdIndex d p q) - 1) / principalRoot d)
              (-1 / principalRoot d) *
            qPochhammerFin (principalReductionL d p q)
              ((principalDoubleSineArg d (principalThirdIndex d p q) q - 1) / principalRoot d)
              (-1 / principalRoot d)) *
          ((-1:ℂ) ^ principalSignExp d p q*(principalTripleDoubleSine d p q:ℂ) *
            Complex.exp
              (sfExpArg (principalDoubleSineArg d (principalThirdIndex d p q) q - 1)
                  (principalRoot d) +
                sfExpArg (principalDoubleSineArg d p (principalThirdIndex d p q) - 1)
                  (principalRoot d) +
                sfExpArg (principalZ d p q) (principalRoot d)))) /
        qPochhammerFin (-principalReductionL d p q)
          (principalZ d p q / principalJacobiFactor d) (principalRoot d):=by
  rw [principal_sigmaAd_eq d p q]
lemma qPochhammerFin_principalRoot_neg_inv (d:ℕ) (hd:3 < d) (n:ℤ) (z:ℂ) :
    qPochhammerFin n z (-1 / principalRoot d:ℝ)=qPochhammerFin n z (principalRoot d):=by
  have h:=principalRoot_add_inv d hd
  have hinv:(principalRoot d)⁻¹=(d:ℝ) - 1 - principalRoot d:=by linarith
  have hne1:(-1 / principalRoot d:ℝ)=principalRoot d+((-(d:ℤ)+1:ℤ):ℝ):=by
    rw [show (-1 / principalRoot d:ℝ)=-(principalRoot d)⁻¹ from by ring,hinv]
    push_cast;ring
  rw [hne1,Complex.ofReal_add,Complex.ofReal_intCast,qPochhammerFin_tau_add_intCast]
private lemma principalZ_div_principalJacobiFactor_eq (d:ℕ) (hd:3 < d) (p q:ℤ)
    (hp0:0 <= p) (hp1:p < (d:ℤ)) (hq0:0 <= q) (hq1:q < (d:ℤ))
    (hne:¬(p=0 /\ q=0)) :
    (principalZ d p q:ℂ) / (principalJacobiFactor d:ℂ) =
      ((principalDoubleSineArg d (principalThirdIndex d p q) q - 1:ℝ):ℂ) /
          (principalRoot d:ℂ) -
        ((principalReductionL d p q:ℤ):ℂ) / (principalRoot d:ℂ) +
        ((principalReductionK d p q:ℤ):ℂ):=by
  have hρ0:principalRoot d ≠ 0:=ne_of_gt (principalRoot_pos d hd)
  have hstep:=principalZ_div_principalRoot_sq_eq d hd p q hp0 hp1 hq0 hq1 hne
  have hzdivR:principalZ d p q / principalJacobiFactor d =
      (principalDoubleSineArg d (principalThirdIndex d p q) q - 1) / principalRoot d -
        (principalReductionL d p q:ℝ) / principalRoot d +
        (principalReductionK d p q:ℝ):=by
    rw [principalJacobiFactor_eq_principalRoot_pow_three d hd,
      show principalZ d p q / principalRoot d ^ 3 =
        (principalZ d p q / principalRoot d ^ 2) / principalRoot d by
          rw [div_div,<- pow_succ],hstep]
    field_simp
    ring
  exact_mod_cast hzdivR
theorem principal_qPoch_ell_pair_eq_one (d:ℕ) (hd:3 < d) (p q:ℤ)
    (hp0:0 <= p) (hp1:p < (d:ℤ)) (hq0:0 <= q) (hq1:q < (d:ℤ))
    (hne:¬(p=0 /\ q=0))
    (hnv:qPochhammerFin (principalReductionL d p q)
        ((principalDoubleSineArg d (principalThirdIndex d p q) q - 1) / principalRoot d)
        (principalRoot d) ≠ 0) :
    qPochhammerFin (principalReductionL d p q)
        ((principalDoubleSineArg d (principalThirdIndex d p q) q - 1) / principalRoot d)
        (-1 / principalRoot d) *
      qPochhammerFin (-principalReductionL d p q)
        (principalZ d p q / principalJacobiFactor d) (principalRoot d)=1:=by
  have hρ0:principalRoot d ≠ 0:=ne_of_gt (principalRoot_pos d hd)
  rw [show ((-1:ℂ) / (principalRoot d:ℂ))=((-1 / principalRoot d:ℝ):ℂ) from by
    push_cast;ring]
  rw [qPochhammerFin_principalRoot_neg_inv d hd]
  rw [principalZ_div_principalJacobiFactor_eq d hd p q hp0 hp1 hq0 hq1 hne]
  rw [qPochhammerFin_add_intCast (-principalReductionL d p q)
    (((principalDoubleSineArg d (principalThirdIndex d p q) q - 1:ℝ):ℂ) /
        (principalRoot d:ℂ) -
      ((principalReductionL d p q:ℤ):ℂ) / (principalRoot d:ℂ))
    (principalRoot d) (principalReductionK d p q)]
  have hm:principalRoot d+(principalRoot d)⁻¹=(((d:ℤ) - 1:ℤ):ℝ):=by
    push_cast;exact principalRoot_add_inv d hd
  have hkey:=qPochhammerFin_mul_neg_div_eq_one
    ((principalDoubleSineArg d (principalThirdIndex d p q) q - 1) / principalRoot d)
    (principalRoot d) ((d:ℤ) - 1) (principalReductionL d p q) hρ0 hm (by exact_mod_cast hnv)
  push_cast at hkey ⊢
  linear_combination hkey
lemma principalW2_div_root_eq (d:ℕ) (hd:3 < d) (p q:ℤ)
    (hp0:0 <= p) (hp1:p < (d:ℤ)) (hq0:0 <= q) (hq1:q < (d:ℤ))
    (hne:¬(p=0 /\ q=0)) :
    (principalDoubleSineArg d p (principalThirdIndex d p q) - 1) / principalRoot d =
      (principalDoubleSineArg d (principalThirdIndex d p q) q - 1) +
        ((principalReductionJ d p q - principalThirdIndex d p q:ℤ):ℝ):=by
  have hr:=principalThirdIndex_eq_reductionJ d p q hp0 hp1 hq0 hq1 hne
  have hρ0:principalRoot d ≠ 0:=ne_of_gt (principalRoot_pos d hd)
  have hd0:(d:ℝ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega)
  rw [principalDoubleSineArg,principalDoubleSineArg,hr]
  push_cast
  field_simp
  linear_combination ((p:ℝ)+q - principalReductionJ d p q*(d:ℝ)) *
    principalRoot_satisfies_quadratic d hd
theorem principal_qPoch_k_pair_eq_one (d:ℕ) (hd:3 < d) (p q:ℤ)
    (hp0:0 <= p) (hp1:p < (d:ℤ)) (hq0:0 <= q) (hq1:q < (d:ℤ))
    (hne:¬(p=0 /\ q=0))
    (hnv:qPochhammerFin (principalReductionK d p q)
        (principalDoubleSineArg d (principalThirdIndex d p q) q - 1) (principalRoot d) ≠ 0) :
    qPochhammerFin (principalReductionK d p q)
        (principalDoubleSineArg d (principalThirdIndex d p q) q - 1) (principalRoot d) /
      qPochhammerFin (principalReductionK d p q)
        ((principalDoubleSineArg d p (principalThirdIndex d p q) - 1) / principalRoot d)
        (-1 / principalRoot d)=1:=by
  rw [show ((-1:ℂ) / (principalRoot d:ℂ))=((-1 / principalRoot d:ℝ):ℂ) from by
    push_cast;ring]
  rw [qPochhammerFin_principalRoot_neg_inv d hd]
  have hshift:=principalW2_div_root_eq d hd p q hp0 hp1 hq0 hq1 hne
  have hshiftC:((principalDoubleSineArg d p (principalThirdIndex d p q):ℂ) - 1) /
        (principalRoot d:ℂ) =
      ((principalDoubleSineArg d (principalThirdIndex d p q) q:ℂ) - 1) +
        ((principalReductionJ d p q - principalThirdIndex d p q:ℤ):ℂ):=by
    exact_mod_cast hshift
  rw [hshiftC,qPochhammerFin_add_intCast]
  exact div_self hnv
lemma principal_sfExpArg_triple_eq (d:ℕ) (hd:3 < d) (p q r:ℤ) :
    sfExpArg (principalDoubleSineArg d r q - 1) (principalRoot d) +
        sfExpArg (principalDoubleSineArg d p r - 1) (principalRoot d) +
        sfExpArg (principalDoubleSineArg d q p - 1) (principalRoot d) =
      π*Complex.I / 12 *
        ((-12*(d:ℂ) ^ 2+3*(d:ℂ) ^ 3+18*(d:ℂ)*p - 6*(d:ℂ) ^ 2*p -
              6*(p:ℂ) ^ 2+6*(d:ℂ)*p ^ 2+18*(d:ℂ)*q - 6*(d:ℂ) ^ 2*q -
              12*(p:ℂ)*q - 6*(q:ℂ) ^ 2+6*(d:ℂ)*q ^ 2+18*(d:ℂ)*r -
              6*(d:ℂ) ^ 2*r - 12*(p:ℂ)*r - 12*(q:ℂ)*r - 6*(r:ℂ) ^ 2 +
              6*(d:ℂ)*r ^ 2) /
            (d:ℂ) ^ 2):=by
  have hρ0:(principalRoot d:ℂ) ≠ 0:=by
    exact_mod_cast ne_of_gt (principalRoot_pos d hd)
  have hd0:(d:ℂ) ≠ 0:=by exact_mod_cast (show (d:ℝ) ≠ 0 from
    Nat.cast_ne_zero.mpr (by omega))
  have hquad:(principalRoot d:ℂ) ^ 2 - ((d:ℂ) - 1)*(principalRoot d:ℂ)+1=0:=by
    exact_mod_cast principalRoot_satisfies_quadratic d hd
  simp only [sfExpArg,faddeevSExpArg,principalDoubleSineArg]
  push_cast
  field_simp
  linear_combination
    (3*(d:ℂ) ^ 2 - 6*d*p+6*p ^ 2 - 6*d*q+6*q ^ 2 - 6*d*r+6*r ^ 2) *
      hquad
theorem principal_phase_triple_exp_eq_one (d:ℕ) (hd:3 < d) (p q:ℤ)
    (hp0:0 <= p) (hp1:p < (d:ℤ)) (hq0:0 <= q) (hq1:q < (d:ℤ))
    (hne:¬(p=0 /\ q=0)) :
    (principalRankOneAdmissibleTuple ⟨d,hd⟩).sfPhase (principalA d) ![p,q] *
        (-1:ℂ) ^ principalSignExp d p q *
        Complex.exp
          (sfExpArg (principalDoubleSineArg d (principalThirdIndex d p q) q - 1)
              (principalRoot d) +
            sfExpArg (principalDoubleSineArg d p (principalThirdIndex d p q) - 1)
              (principalRoot d) +
            sfExpArg (principalZ d p q) (principalRoot d))=1:=by
  have hc:(principalRankOneAdmissibleTuple ⟨d,hd⟩).conductorRatio=1 :=
    principalRankOneAdmissibleTuple_conductorRatio ⟨d,hd⟩
  rw [RankOneAdmissibleTuple.sfPhase_of_conductorRatio_eq_one _ hc]
  simp only [principalRankOneAdmissibleTuple_d,principalRankOneAdmissibleTuple_Q]
  rw [rademacherInvariant_principalA d hd]
  have hz:principalZ d p q=principalDoubleSineArg d q p - 1:=by
    have:=principalZ_add_one_eq d p q;linarith
  rw [hz,principal_sfExpArg_triple_eq d hd p q (principalThirdIndex d p q)]
  have hr:=principalThirdIndex_eq_reductionJ d p q hp0 hp1 hq0 hq1 hne
  have hsign:sfSignExp d ![p,q]=(d:ℤ)+(1+d)*(1+p)*(1+q):=by
    simp only [sfSignExp,show (![p,q]:IntPhaseSpace) 0=p from rfl,
      show (![p,q]:IntPhaseSpace) 1=q from rfl]
  have heval:(principalOneSICForm d).eval ((![p,q]:IntPhaseSpace) 0)
      ((![p,q]:IntPhaseSpace) 1)=p ^ 2+(1 - (d:ℤ))*p*q+q ^ 2:=by
    simp only [BinaryQF.eval,principalOneSICForm,
      show (![p,q]:IntPhaseSpace) 0=p from rfl,show (![p,q]:IntPhaseSpace) 1=q from rfl]
    ring
  rw [hsign,heval,displacementPhase_eq_exp]
  have hcast:((3*(d:ℚ) - 12:ℚ):ℂ)=3*(d:ℂ) - 12:=by push_cast;ring
  have hd0:(d:ℂ) ≠ 0:=by
    exact_mod_cast (show (d:ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega))
  rw [hcast,hr,principalSignExp]
  rw [show (-1:ℂ)=Complex.exp (π*Complex.I) from Complex.exp_pi_mul_I.symm]
  simp only [<- Complex.exp_int_mul]
  rw [<- Complex.exp_add,<- Complex.exp_add,<- Complex.exp_add,<- Complex.exp_add]
  by_cases hcase:p+q <= (d:ℤ)
  · have hj:principalReductionJ d p q=1:=if_pos hcase
    rw [hj,min_eq_right hcase]
    obtain ⟨cp,hcp⟩:=Int.even_mul_pred_self p
    obtain ⟨cq,hcq⟩:=Int.even_mul_pred_self q
    have hcpC:(p:ℂ)*(p - 1)=(cp:ℂ)+cp:=by exact_mod_cast hcp
    have hcqC:(q:ℂ)*(q - 1)=(cq:ℂ)+cq:=by exact_mod_cast hcq
    rw [show (1:ℂ)=Complex.exp
        (((1 - cp - cq+p*q+(d:ℤ)*(1+p)*(1+q):ℤ):ℂ)*(2*π*Complex.I))
        from (Complex.exp_int_mul_two_pi_mul_I _).symm]
    congr 1
    push_cast
    field_simp
    linear_combination (-12*(d:ℂ) ^ 2)*hcpC+(-12*(d:ℂ) ^ 2)*hcqC
  · have hlt:(d:ℤ) < p+q:=not_le.mp hcase
    have hj:principalReductionJ d p q=2:=if_neg hcase
    rw [hj,min_eq_left hlt.le]
    obtain ⟨cp,hcp⟩:=Int.even_mul_succ_self p
    obtain ⟨cq,hcq⟩:=Int.even_mul_succ_self q
    have hcpC:(p:ℂ)*(p+1)=(cp:ℂ)+cp:=by exact_mod_cast hcp
    have hcqC:(q:ℂ)*(q+1)=(cq:ℂ)+cq:=by exact_mod_cast hcq
    rw [show (1:ℂ)=Complex.exp
        (((1 - cp - cq+p*q+(d:ℤ)*(2+p+q+p*q):ℤ):ℂ)*(2*π*Complex.I))
        from (Complex.exp_int_mul_two_pi_mul_I _).symm]
    congr 1
    push_cast
    field_simp
    linear_combination (-12*(d:ℂ) ^ 2)*hcpC+(-12*(d:ℂ) ^ 2)*hcqC
theorem principal_sf_reduction2_eq_one (d:ℕ) (hd:3 < d) (p q:ℤ)
    (hp0:0 <= p) (hp1:p < (d:ℤ)) (hq0:0 <= q) (hq1:q < (d:ℤ))
    (hne:¬(p=0 /\ q=0))
    (hnvK:qPochhammerFin (principalReductionK d p q)
        (principalDoubleSineArg d (principalThirdIndex d p q) q - 1) (principalRoot d) ≠ 0)
    (hnvL:qPochhammerFin (principalReductionL d p q)
        ((principalDoubleSineArg d (principalThirdIndex d p q) q - 1) / principalRoot d)
        (principalRoot d) ≠ 0) :
    (principalRankOneAdmissibleTuple ⟨d,hd⟩).sfPhase (principalA d) ![p,q] *
        (sigmaS (principalZ d p q) (principalRoot d) 0 0 *
          sigmaS (principalDoubleSineArg d p (principalThirdIndex d p q) - 1) (principalRoot d) 0
            (-principalReductionK d p q) *
          sigmaS (principalDoubleSineArg d (principalThirdIndex d p q) q - 1) (principalRoot d)
            (principalReductionK d p q) (-principalReductionL d p q)) /
        qPochhammerFin (-principalReductionL d p q)
          (principalZ d p q / principalJacobiFactor d) (principalRoot d) =
      (principalTripleDoubleSine d p q:ℂ):=by
  rw [principal_sf_reduction2 d hd p q]
  have hk:=principal_qPoch_k_pair_eq_one d hd p q hp0 hp1 hq0 hq1 hne hnvK
  have hl:=principal_qPoch_ell_pair_eq_one d hd p q hp0 hp1 hq0 hq1 hne hnvL
  have hphase:=principal_phase_triple_exp_eq_one d hd p q hp0 hp1 hq0 hq1 hne
  have hB0:qPochhammerFin (principalReductionK d p q)
      ((principalDoubleSineArg d p (principalThirdIndex d p q) - 1) / principalRoot d)
      (-1 / principalRoot d) ≠ 0:=by
    intro h0
    rw [h0,div_zero] at hk
    exact one_ne_zero hk.symm
  rw [div_eq_one_iff_eq hB0] at hk
  rw [hk]
  have hC0:qPochhammerFin (principalReductionL d p q)
      ((principalDoubleSineArg d (principalThirdIndex d p q) q - 1) / principalRoot d)
      (-1 / principalRoot d) ≠ 0:=by
    intro h0;rw [h0,zero_mul] at hl;exact one_ne_zero hl.symm
  have hF0:qPochhammerFin (-principalReductionL d p q)
      (principalZ d p q / principalJacobiFactor d) (principalRoot d) ≠ 0:=by
    intro h0;rw [h0,mul_zero] at hl;exact one_ne_zero hl.symm
  simp only [neg_div] at hB0 hC0 hl
  field_simp [hB0,hC0,hF0]
  linear_combination
    (-(principalTripleDoubleSine d p q:ℂ))*hl+(principalTripleDoubleSine d p q:ℂ)*hphase
end SIC
end
end
section -- SICs.Principal.Cocycle.PoleAvoidance
noncomputable section
open Real Complex
namespace SIC
private lemma principal_affine_div_ne_int (d:ℕ) (hd:3 < d) (a b m:ℤ) (ha:a ≠ 0) :
    ((a:ℝ)*principalRoot d+b) / d ≠ m:=by
  have hirr:Irrational (((a:ℝ)*principalRoot d+b) / d):=by
    exact (((principalRoot_irrational d hd).intCast_mul ha).add_intCast b).div_natCast
      (by omega)
  exact hirr.ne_int m
private lemma principalThirdIndex_ne_zero_of_q_eq_zero (d:ℕ) (p q:ℤ)
    (hp0:0 <= p) (hp1:p < (d:ℤ)) (hne:¬(p=0 /\ q=0)) (hq:q=0) :
    principalThirdIndex d p q ≠ 0:=by
  intro hr
  have hdvdnegp:(d:ℤ) ∣ -p:=by
    rw [Int.dvd_iff_emod_eq_zero]
    simpa [principalThirdIndex,hq] using hr
  obtain ⟨c,hc⟩:=hdvdnegp
  have hdvdp:(d:ℤ) ∣ p:=by
    refine ⟨-c,?_⟩
    linear_combination -hc
  have hp:p=0:=Int.eq_zero_of_dvd_of_nonneg_of_lt hp0 hp1 hdvdp
  exact hne ⟨hp,hq⟩
private lemma principal_k_exponent_eq (d:ℕ) (hd:3 < d) (p q k:ℤ) :
    principalDoubleSineArg d (principalThirdIndex d p q) q - 1 +
        k*principalRoot d =
      (((principalThirdIndex d p q+d*k:ℤ):ℝ)*principalRoot d - q) / d:=by
  rw [principalDoubleSineArg]
  push_cast
  have hd0:(d:ℝ) ≠ 0:=by exact_mod_cast (by omega:d ≠ 0)
  field_simp
  ring
private lemma principal_ell_exponent_eq (d:ℕ) (hd:3 < d) (p q k:ℤ) :
    (principalDoubleSineArg d (principalThirdIndex d p q) q - 1) / principalRoot d +
        k*principalRoot d =
      (((q+d*k:ℤ):ℝ)*principalRoot d +
          (principalThirdIndex d p q - q*((d:ℤ) - 1):ℤ)) / d:=by
  have hd0:(d:ℝ) ≠ 0:=by exact_mod_cast (by omega:d ≠ 0)
  have hρ0:principalRoot d ≠ 0:=(principalRoot_irrational d hd).ne_zero
  have hquad:=principalRoot_satisfies_quadratic d hd
  rw [principalDoubleSineArg]
  push_cast
  field_simp
  linear_combination (-(q:ℝ))*hquad
theorem principal_qPoch_k_ne_zero (d:ℕ) (hd:3 < d) (p q:ℤ)
    (hp0:0 <= p) (hp1:p < (d:ℤ)) (hq0:0 <= q) (hq1:q < (d:ℤ))
    (hne:¬(p=0 /\ q=0)) :
    qPochhammerFin (principalReductionK d p q)
      (principalDoubleSineArg d (principalThirdIndex d p q) q - 1) (principalRoot d) ≠ 0:=by
  have hz:(principalDoubleSineArg d (principalThirdIndex d p q) q:ℂ) - 1 =
      ((principalDoubleSineArg d (principalThirdIndex d p q) q - 1:ℝ):ℂ):=by push_cast;rfl
  rw [hz]
  let n:=principalReductionK d p q
  let z:=principalDoubleSineArg d (principalThirdIndex d p q) q - 1
  change qPochhammerFin n z (principalRoot d) ≠ 0
  refine qPochhammerFin_ne_zero_of_forall_ne_int n z (principalRoot d) ?_
  intro k _ m
  dsimp only [z]
  rw [principal_k_exponent_eq d hd]
  by_cases ha:principalThirdIndex d p q+d*k=0
  · have hq:q ≠ 0:=fun hq => principalThirdIndex_ne_zero_of_q_eq_zero
        d p q hp0 hp1 hne hq (Int.eq_zero_of_dvd_of_nonneg_of_lt
          (Int.emod_nonneg _ (by exact_mod_cast (by omega:d ≠ 0)))
          (Int.emod_lt_of_pos _ (by exact_mod_cast (by omega:0 < d)))
          ⟨-k,by linear_combination ha⟩)
    rw [ha]
    norm_num only [Int.cast_zero,zero_mul,zero_sub]
    exact neg_intCast_div_natCast_ne_int d q m (lt_of_le_of_ne hq0 hq.symm) hq1
  · simpa only [Int.cast_neg,sub_eq_add_neg] using
      principal_affine_div_ne_int d hd _ (-q) m ha
theorem principal_qPoch_ell_ne_zero (d:ℕ) (hd:3 < d) (p q:ℤ)
    (hp0:0 <= p) (hp1:p < (d:ℤ)) (hq0:0 <= q) (hq1:q < (d:ℤ))
    (hne:¬(p=0 /\ q=0)) :
    qPochhammerFin (principalReductionL d p q)
      ((principalDoubleSineArg d (principalThirdIndex d p q) q - 1) / principalRoot d)
      (principalRoot d) ≠ 0:=by
  have hz:((principalDoubleSineArg d (principalThirdIndex d p q) q:ℂ) - 1) /
        (principalRoot d:ℂ) =
      (((principalDoubleSineArg d (principalThirdIndex d p q) q - 1) / principalRoot d:ℝ) :
        ℂ):=by push_cast;rfl
  rw [hz]
  let n:=principalReductionL d p q
  let z:=(principalDoubleSineArg d (principalThirdIndex d p q) q - 1) / principalRoot d
  change qPochhammerFin n z (principalRoot d) ≠ 0
  refine qPochhammerFin_ne_zero_of_forall_ne_int n z (principalRoot d) ?_
  intro k _ m
  dsimp only [z]
  rw [principal_ell_exponent_eq d hd]
  by_cases ha:q+d*k=0
  · have hdvdq:(d:ℤ) ∣ q:=⟨-k,by linear_combination ha⟩
    have hq:q=0:=Int.eq_zero_of_dvd_of_nonneg_of_lt hq0 hq1 hdvdq
    subst q
    have hdZ0:(d:ℤ) ≠ 0:=by exact_mod_cast (by omega:d ≠ 0)
    have hdZpos:(0:ℤ) < d:=by exact_mod_cast (by omega:0 < d)
    have hr0:=Int.emod_nonneg (-p - 0) hdZ0
    have hr1:=Int.emod_lt_of_pos (-p - 0) hdZpos
    have hrne:=principalThirdIndex_ne_zero_of_q_eq_zero d p 0 hp0 hp1 hne rfl
    rw [ha]
    norm_num only [Int.cast_zero,zero_mul,zero_sub,mul_zero,sub_zero]
    intro heq
    norm_num at heq
    have hdR:(0:ℝ) < d:=by exact_mod_cast (by omega:0 < d)
    have hr0R:(0:ℝ) <= principalThirdIndex d p 0:=by
      exact_mod_cast (show 0 <= principalThirdIndex d p 0 from hr0)
    have hr1R:(principalThirdIndex d p 0:ℝ) < d:=by
      exact_mod_cast (show principalThirdIndex d p 0 < (d:ℤ) from hr1)
    have hlower:(0:ℝ) < (principalThirdIndex d p 0:ℝ) / d :=
      div_pos (lt_of_le_of_ne hr0R (Ne.symm (by exact_mod_cast hrne))) hdR
    have hupper:(principalThirdIndex d p 0:ℝ) / d < 1:=(div_lt_one hdR).2 hr1R
    have hmPos:(0:ℤ) < m:=by exact_mod_cast (heq ▸ hlower)
    have hmLt:m < 1:=by exact_mod_cast (heq ▸ hupper)
    omega
  · exact principal_affine_div_ne_int d hd _
      (principalThirdIndex d p q - q*((d:ℤ) - 1)) m ha
theorem principal_sf_reduction2_eq_one_unconditional (d:ℕ) (hd:3 < d)
    (p q:ℤ) (hp0:0 <= p) (hp1:p < (d:ℤ)) (hq0:0 <= q) (hq1:q < (d:ℤ))
    (hne:¬(p=0 /\ q=0)) :
    (principalRankOneAdmissibleTuple ⟨d,hd⟩).sfPhase (principalA d) ![p,q] *
        (sigmaS (principalZ d p q) (principalRoot d) 0 0 *
          sigmaS (principalDoubleSineArg d p (principalThirdIndex d p q) - 1) (principalRoot d) 0
            (-principalReductionK d p q) *
          sigmaS (principalDoubleSineArg d (principalThirdIndex d p q) q - 1) (principalRoot d)
            (principalReductionK d p q) (-principalReductionL d p q)) /
        qPochhammerFin (-principalReductionL d p q)
          (principalZ d p q / principalJacobiFactor d) (principalRoot d) =
      (principalTripleDoubleSine d p q:ℂ):=by
  exact principal_sf_reduction2_eq_one d hd p q hp0 hp1 hq0 hq1 hne
    (principal_qPoch_k_ne_zero d hd p q hp0 hp1 hq0 hq1 hne)
    (principal_qPoch_ell_ne_zero d hd p q hp0 hp1 hq0 hq1 hne)
end SIC
end
end
section -- SICs.Principal.Cocycle.Real
noncomputable section
open scoped MatrixGroups
namespace SIC
public noncomputable def principalSigmaAdCanonical (d:ℕ) (p q:ℤ):ℂ :=
  if p=0 /\ q=0 then
    sigmaSBase 0 (principalRoot d) ^ 3
  else
    sigmaS (principalZ d p q) (principalRoot d) 0 0 *
      sigmaS (principalDoubleSineArg d p (principalThirdIndex d p q) - 1)
        (principalRoot d) 0 (-principalReductionK d p q) *
      sigmaS (principalDoubleSineArg d (principalThirdIndex d p q) q - 1)
        (principalRoot d) (principalReductionK d p q) (-principalReductionL d p q)
public noncomputable def principalSFModularCocycleAdCanonical (d:ℕ) (p q:ℤ):ℂ :=
  principalSigmaAdCanonical d p q /
    qPochhammerFin (-principalReductionL d p q)
      (principalZ d p q / principalJacobiFactor d) (principalRoot d)
theorem sfPhase_mul_principalSFModularCocycleAdCanonical (d:ℕ) (hd:3 < d)
    (p q:ℤ) (hp0:0 <= p) (hp1:p < (d:ℤ)) (hq0:0 <= q) (hq1:q < (d:ℤ))
    (hne:¬(p=0 /\ q=0)) :
    (principalRankOneAdmissibleTuple ⟨d,hd⟩).sfPhase (principalA d) ![p,q] *
        principalSFModularCocycleAdCanonical d p q =
      (principalTripleDoubleSine d p q:ℂ):=by
  rw [principalSFModularCocycleAdCanonical,principalSigmaAdCanonical,if_neg hne]
  simpa only [mul_div_assoc] using
    principal_sf_reduction2_eq_one_unconditional d hd p q hp0 hp1 hq0 hq1 hne
theorem sfPhase_mul_principalSFModularCocycleAdCanonical_zero
    (d:RankOneDimension) :
    (principalRankOneAdmissibleTuple d).sfPhase (principalA d) (0:IntPhaseSpace) *
        principalSFModularCocycleAdCanonical d 0 0 =
      principalNormGhostOverlap d (0:IntPhaseSpace):=by
  rw [principalSFModularCocycleAdCanonical,principalSigmaAdCanonical,if_pos ⟨rfl,rfl⟩]
  simpa [principalReductionL,qPochhammerFin] using
    sfPhase_zero_mul_sigmaSBase_zero_cube d
public noncomputable def principalSFModularCocycleAd (d:ℕ) (p:IntPhaseSpace):ℂ :=
  principalSFModularCocycleAdCanonical d (canonicalIntPhaseSpaceRep d p 0)
    (canonicalIntPhaseSpaceRep d p 1)
theorem principalSFModularCocycleAd_eq_canonical (d:ℕ) (p q:ℤ)
    (hp0:0 <= p) (hp1:p < (d:ℤ)) (hq0:0 <= q) (hq1:q < (d:ℤ)) :
    principalSFModularCocycleAd d ![p,q]=principalSFModularCocycleAdCanonical d p q:=by
  rw [principalSFModularCocycleAd]
  congr 1 <;>
    simp [canonicalIntPhaseSpaceRep,Int.emod_eq_of_lt hp0 hp1,Int.emod_eq_of_lt hq0 hq1]
theorem principalSFModularCocycleAd_eq_of_modEq (d:ℕ) (p p':IntPhaseSpace)
    (hmod:intPhaseSpaceMod d p'=intPhaseSpaceMod d p) :
    principalSFModularCocycleAd d p'=principalSFModularCocycleAd d p:=by
  have hcan:=canonicalIntPhaseSpaceRep_eq_of_mod_eq d hmod
  rw [principalSFModularCocycleAd,principalSFModularCocycleAd,hcan]
theorem principalSFModularCocycleAdCanonical_ne_zero (d:RankOneDimension) (p q:ℤ)
    (hp0:0 <= p) (hp1:p < (d:ℤ)) (hq0:0 <= q) (hq1:q < (d:ℤ)) :
    principalSFModularCocycleAdCanonical d p q ≠ 0:=by
  by_cases hzero:p=0 /\ q=0
  · rw [hzero.1,hzero.2]
    intro h
    have horigin:=sfPhase_mul_principalSFModularCocycleAdCanonical_zero d
    rw [h,mul_zero] at horigin
    exact principalNormGhostOverlap_ne_zero d 0 horigin.symm
  · intro h
    have hnonzero:=sfPhase_mul_principalSFModularCocycleAdCanonical
      d d.property p q hp0 hp1 hq0 hq1 hzero
    rw [h,mul_zero] at hnonzero
    exact (Complex.ofReal_ne_zero.mpr (principalTripleDoubleSine_ne_zero d p q)) hnonzero.symm
theorem principalSFModularCocycleAd_ne_zero (d:RankOneDimension)
    (p:IntPhaseSpace):principalSFModularCocycleAd d p ≠ 0 :=
  principalSFModularCocycleAdCanonical_ne_zero d _ _
    (canonicalIntPhaseSpaceRep_nonneg (by omega) p 0) (canonicalIntPhaseSpaceRep_lt (by omega) p 0)
    (canonicalIntPhaseSpaceRep_nonneg (by omega) p 1) (canonicalIntPhaseSpaceRep_lt (by omega) p 1)
public noncomputable def principalSFModularCocycleAdInv (d:ℕ) (p:IntPhaseSpace):ℂ :=
  (principalSFModularCocycleAd d (principalAInvIndexPair d (p 0) (p 1)))⁻¹
lemma canonicalIntPhaseSpaceRep_principalAInvIndexPair_eq (d:ℕ) (p q:ℤ) :
    canonicalIntPhaseSpaceRep d (principalAInvIndexPair d p q) =
      canonicalIntPhaseSpaceRep d ![p,q]:=by
  rw [principalAInvIndexPair_eq_reduction]
  funext i
  fin_cases i
  · change (p - (d:ℤ)*principalAInvReductionM2 d p q) % (d:ℤ)=p % (d:ℤ)
    rw [show p - (d:ℤ)*principalAInvReductionM2 d p q =
        p+(d:ℤ)*(-principalAInvReductionM2 d p q) by ring,
      Int.add_mul_emod_self_left]
  · change (q+(d:ℤ)*principalAInvReductionM1 d p q) % (d:ℤ)=q % (d:ℤ)
    rw [Int.add_mul_emod_self_left]
theorem principalSFModularCocycleAdInv_eq_inv (d:ℕ) (p:IntPhaseSpace) :
    principalSFModularCocycleAdInv d p=(principalSFModularCocycleAd d p)⁻¹:=by
  have hp:![p 0,p 1]=p:=by
    funext i
    fin_cases i <;> rfl
  have hcan:=canonicalIntPhaseSpaceRep_principalAInvIndexPair_eq d (p 0) (p 1)
  rw [hp] at hcan
  unfold principalSFModularCocycleAdInv principalSFModularCocycleAd
  rw [hcan]
theorem principalSFModularCocycleAdInv_mul_self (d:RankOneDimension)
    (p:IntPhaseSpace) :
    principalSFModularCocycleAdInv d p*principalSFModularCocycleAd d p=1:=by
  rw [principalSFModularCocycleAdInv_eq_inv]
  exact inv_mul_cancel₀ (principalSFModularCocycleAd_ne_zero d p)
theorem principalSFModularCocycleAdInv_eq_of_modEq (d:ℕ) (p p':IntPhaseSpace)
    (hmod:intPhaseSpaceMod d p'=intPhaseSpaceMod d p) :
    principalSFModularCocycleAdInv d p'=principalSFModularCocycleAdInv d p:=by
  rw [principalSFModularCocycleAdInv_eq_inv,principalSFModularCocycleAdInv_eq_inv,
    principalSFModularCocycleAd_eq_of_modEq d p p' hmod]
public noncomputable def principalRealShiftConvolutionSum (d:ℕ) (lam:ℤ) [NeZero d]
    (I:PhaseSpaceTransversal d) (p:IntPhaseSpace):ℂ :=
  ∑ c:PhaseSpaceMod d,
    (standardRoot d) ^ intSymplecticForm p
        (shiftZaunerAction lam (principalU d:Matrix (Fin (2)) (Fin (2)) (ℤ)) (I.repr c)) *
      principalSFModularCocycleAd d (I.repr c) *
      principalSFModularCocycleAdInv d (I.repr c - p)
public def IsPrincipalRealShift (d:RankOneDimension) (lam:ℤ):Prop :=
  (principalRankOneAdmissibleTuple d).IsShiftCoprime lam /\
    ∀ (p:IntPhaseSpace) (I:PhaseSpaceTransversal d),
      I.repr 0=0 -> I.repr (intPhaseSpaceMod d p)=p ->
      principalRealShiftConvolutionSum d lam I p =
        if intPhaseSpaceMod d p=0 then (d:ℂ) ^ 2 else 0
private lemma dvd_intSymplecticForm_shiftZaunerAction_sub (d:ℕ) (lam:ℤ)
    (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) {p p' q q':IntPhaseSpace}
    (hp:intPhaseSpaceMod d p'=intPhaseSpaceMod d p)
    (hq:intPhaseSpaceMod d q'=intPhaseSpaceMod d q) :
    (d:ℤ) ∣ intSymplecticForm p' (shiftZaunerAction lam M q') -
      intSymplecticForm p (shiftZaunerAction lam M q):=by
  obtain ⟨a,ha⟩:=exists_eq_add_smul_of_intPhaseSpaceMod_eq d hp
  obtain ⟨b,hb⟩:=exists_eq_add_smul_of_intPhaseSpaceMod_eq d hq
  set Y:=(lam • (1:Matrix (Fin (2)) (Fin (2)) (ℤ))+M).mulVec b with hY
  have hact:shiftZaunerAction lam M q'=shiftZaunerAction lam M q+(d:ℤ) • Y:=by
    rw [hb]
    unfold shiftZaunerAction
    rw [Matrix.mulVec_add,Matrix.mulVec_smul]
  refine ⟨intSymplecticForm p Y+intSymplecticForm a (shiftZaunerAction lam M q) +
    (d:ℤ)*intSymplecticForm a Y,?_⟩
  rw [ha,hact,intSymplecticForm_add_smul_left,intSymplecticForm_add_smul,
    intSymplecticForm_add_smul]
  ring
theorem principalRealShiftConvolutionSum_eq_of_modEq (d:ℕ) (lam:ℤ) [NeZero d]
    (I I':PhaseSpaceTransversal d) {p p':IntPhaseSpace}
    (hp:intPhaseSpaceMod d p'=intPhaseSpaceMod d p) :
    principalRealShiftConvolutionSum d lam I' p' =
      principalRealShiftConvolutionSum d lam I p:=by
  unfold principalRealShiftConvolutionSum
  refine Finset.sum_congr rfl fun c _ => ?_
  have hq:intPhaseSpaceMod d (I'.repr c)=intPhaseSpaceMod d (I.repr c):=by
    rw [I.residue_repr,I'.residue_repr]
  have hdiff:intPhaseSpaceMod d (I'.repr c - p')=intPhaseSpaceMod d (I.repr c - p):=by
    funext i
    have h1:=congrFun hq i
    have h2:=congrFun hp i
    simpa [intPhaseSpaceMod] using congrArg₂ (· - ·) h1 h2
  rw [principalSFModularCocycleAd_eq_of_modEq d (I.repr c) (I'.repr c) hq,
    principalSFModularCocycleAdInv_eq_of_modEq d (I.repr c - p) (I'.repr c - p') hdiff,
    standardRoot_zpow_eq_of_dvd_sub
      (dvd_intSymplecticForm_shiftZaunerAction_sub d lam _ hp hq)]
public def PrincipalRealShiftTCC:Prop :=
  ∀ d:RankOneDimension,IsPrincipalRealShift d 1
end SIC
end
end
section -- SICs.Principal.Cocycle.WordIdentification
open scoped MatrixGroups
namespace SIC
public def principalUPowerWord (d:ℕ):ℕ -> List ℤ
  | 0 => [0]
  | n+1 => ((d:ℤ) - 1) :: principalUPowerWord d n
private lemma principalUPowerWord_ne_nil (d n:ℕ):principalUPowerWord d n ≠ []:=by
  cases n <;> simp [principalUPowerWord]
private lemma principalUPowerWord_eq_replicate (d n:ℕ) :
    principalUPowerWord d n=List.replicate n ((d:ℤ) - 1) ++ [0]:=by
  induction n with
  | zero => simp [principalUPowerWord]
  | succ n ih => simp [principalUPowerWord,ih,List.replicate_succ]
private lemma principalUPowerWord_isHJTail (d:ℕ) (hd:3 < d) (n:ℕ) :
    IsHJTail (principalUPowerWord d n):=by
  refine ⟨principalUPowerWord_ne_nil d n,?_⟩
  rw [principalUPowerWord_eq_replicate]
  simp only [List.dropLast_concat]
  intro x hx
  rw [List.mem_replicate] at hx
  rcases hx with ⟨-,rfl⟩
  omega
theorem wordToMatrix_principalUPowerWord (d n:ℕ) :
    wordToMatrix (principalUPowerWord d n)=principalU d ^ n:=by
  induction n with
  | zero => simp [principalUPowerWord,wordToMatrix]
  | succ n ih =>
      rw [principalUPowerWord,wordToMatrix_cons_of_ne_nil _ _
        (principalUPowerWord_ne_nil d n),ih,<- principalU_eq_T_zpow_mul_S,pow_succ']
theorem hjStep_principalU_pow_succ (d:ℕ) (hd:3 < d) (n:ℕ) :
    hjStep (principalU d ^ (n+1))=((d:ℤ) - 1,principalU d ^ n):=by
  rw [<- wordToMatrix_principalUPowerWord d (n+1),principalUPowerWord,
    hjStep_wordToMatrix_cons (principalUPowerWord_isHJTail d hd n),
    wordToMatrix_principalUPowerWord]
theorem hjStep_principalA (d:ℕ) (hd:3 < d) :
    hjStep (principalA d)=((d:ℤ) - 1,principalU d ^ 2):=by
  simpa only [principalA] using hjStep_principalU_pow_succ d hd 2
theorem hjStep_principalU_sq (d:ℕ) (hd:3 < d) :
    hjStep (principalU d ^ 2)=((d:ℤ) - 1,principalU d):=by
  simpa only [pow_one] using hjStep_principalU_pow_succ d hd 1
theorem hjStep_principalU (d:ℕ) (hd:3 < d) :
    hjStep (principalU d)=((d:ℤ) - 1,1):=by
  simpa only [Nat.zero_add,pow_one,pow_zero] using hjStep_principalU_pow_succ d hd 0
theorem hjStep_snd_principalA (d:ℕ) (hd:3 < d) :
    (hjStep (principalA d)).2=principalU d ^ 2:=by rw [hjStep_principalA d hd]
theorem hjStep_snd_principalU_sq (d:ℕ) (hd:3 < d) :
    (hjStep (principalU d ^ 2)).2=principalU d:=by rw [hjStep_principalU_sq d hd]
theorem hjStep_snd_principalU (d:ℕ) (hd:3 < d) :
    (hjStep (principalU d)).2=1:=by rw [hjStep_principalU d hd]
theorem principalU_sq_lowerLeft (d:ℕ):(principalU d ^ 2:SL(2,ℤ)) 1 0=(d:ℤ) - 1:=by
  rw [coe_principalU_sq]
  norm_num
theorem principalU_lowerLeft (d:ℕ):(principalU d:SL(2,ℤ)) 1 0=1:=by
  simp [coe_principalU]
end SIC
end
section -- SICs.Principal.Cocycle.Word
noncomputable section
open scoped MatrixGroups
namespace SIC
lemma principalZ_eq_principalDoubleSineArg_sub_one (d:ℕ) (p q:ℤ) :
    principalZ d p q=principalDoubleSineArg d q p - 1:=by
  rw [principalZ,principalDoubleSineArg];ring
lemma principalDoubleSineArg_sub_one_mem_Ioo (d:ℕ) (hd:3 < d) (u v:ℤ)
    (hu:0 <= u) (hu':u < (d:ℤ)) (hv:0 <= v) (hv':v < (d:ℤ)) :
    -1 < principalDoubleSineArg d u v - 1 /\
      principalDoubleSineArg d u v - 1 < principalRoot d:=by
  obtain ⟨h1,h2⟩:=principalDoubleSineArg_mem_Ioo d hd u v hu hu' hv hv'
  exact ⟨by linarith,by linarith⟩
lemma principalDoubleSineArg_sub_one_latticeFree (d:ℕ) (hd:3 < d) (u v:ℤ)
    (hu:0 <= u) (hu':u < (d:ℤ)) (hv:0 <= v) (hv':v < (d:ℤ)) (hne:¬(u=0 /\ v=0)) :
    SigmaSLatticeFree (principalRoot d) (principalDoubleSineArg d u v - 1):=by
  have hd0:((d:ℝ)) ≠ 0:=ne_of_gt (by positivity:(0:ℝ) < (d:ℝ))
  have hirr:=principalRoot_irrational d hd
  intro a b hab
  rw [principalDoubleSineArg] at hab
  have hkey:(((u - a*d:ℤ)):ℝ)*principalRoot d=(((v+b*d:ℤ)):ℝ):=by
    have hd0':(0:ℝ) < (d:ℝ):=by positivity
    push_cast
    field_simp at hab
    linarith
  have hdpos:(0:ℤ) < (d:ℤ):=by exact_mod_cast (by omega:0 < d)
  have hu_eq:u - a*d=0:=by
    by_contra hzero
    exact Irrational.ne_int (Irrational.intCast_mul hirr hzero) (v+b*d) hkey
  have hv_eq:v+b*d=0:=by
    have h0:((0:ℤ):ℝ)*principalRoot d=(((v+b*d:ℤ)):ℝ):=by
      rw [<- hu_eq];exact hkey
    exact_mod_cast (by simpa using h0.symm:((v+b*d:ℤ):ℝ)=((0:ℤ):ℝ))
  exact hne ⟨Int.eq_zero_of_dvd_of_nonneg_of_lt hu hu' ⟨a,by linear_combination hu_eq⟩,
    Int.eq_zero_of_dvd_of_nonneg_of_lt hv hv' ⟨-b,by linear_combination hv_eq⟩⟩
lemma principalThirdIndex_mem (d:ℕ) (hd:3 < d) (p q:ℤ) :
    0 <= principalThirdIndex d p q /\ principalThirdIndex d p q < (d:ℤ):=by
  have hdpos:(0:ℤ) < (d:ℤ):=by exact_mod_cast (by omega:0 < d)
  exact ⟨Int.emod_nonneg _ hdpos.ne',Int.emod_lt_of_pos _ hdpos⟩
private lemma principalThirdIndex_ne_zero_of_fst (d:ℕ) (p q:ℤ)
    (hq0:0 <= q) (hq1:q < (d:ℤ)) (hne:¬(p=0 /\ q=0)) :
    ¬(p=0 /\ principalThirdIndex d p q=0):=by
  rintro ⟨hp,hr⟩
  refine hne ⟨hp,?_⟩
  rw [principalThirdIndex,hp] at hr
  have hdvd:(d:ℤ) ∣ q:=(dvd_neg.mp (by simpa using Int.dvd_of_emod_eq_zero hr))
  exact Int.eq_zero_of_dvd_of_nonneg_of_lt hq0 hq1 hdvd
private lemma principalThirdIndex_ne_zero_of_snd (d:ℕ) (p q:ℤ)
    (hp0:0 <= p) (hp1:p < (d:ℤ)) (hne:¬(p=0 /\ q=0)) :
    ¬(principalThirdIndex d p q=0 /\ q=0):=by
  rintro ⟨hr,hq⟩
  refine hne ⟨?_,hq⟩
  rw [principalThirdIndex,hq] at hr
  have hdvd:(d:ℤ) ∣ p:=(dvd_neg.mp (by simpa using Int.dvd_of_emod_eq_zero hr))
  exact Int.eq_zero_of_dvd_of_nonneg_of_lt hp0 hp1 hdvd
theorem wordSigmaS_principalA_eq_triple (d:ℕ) (hd:3 < d) (z:ℝ)
    (h0:0 <= (principalA d) 1 0) :
    wordSigmaS z (principalRoot d) (principalA d) h0 =
      sigmaSHonest (z / principalRoot d ^ 2) (principalRoot d) *
        sigmaSHonest (z / principalRoot d) (principalRoot d) *
        sigmaSHonest z (principalRoot d):=by
  have hd4:(4:ℤ) <= (d:ℤ):=by exact_mod_cast hd
  have hAlow:(principalA d) 1 0=(d:ℤ)*((d:ℤ) - 2):=by simp [coe_principalA]
  have hAne:(principalA d) 1 0 ≠ 0:=by rw [hAlow];nlinarith
  have hU2low:=principalU_sq_lowerLeft d
  have hU2ne:(principalU d ^ 2:SL(2,ℤ)) 1 0 ≠ 0:=by rw [hU2low];omega
  have h0U2:0 <= (principalU d ^ 2:SL(2,ℤ)) 1 0:=by rw [hU2low];omega
  have hUlow:=principalU_lowerLeft d
  have hUne:(principalU d:SL(2,ℤ)) 1 0 ≠ 0:=by rw [hUlow];omega
  have h0U:0 <= (principalU d:SL(2,ℤ)) 1 0:=by rw [hUlow];omega
  have hIlow:((1:SL(2,ℤ))) 1 0=0:=by simp
  have h0I:0 <= ((1:SL(2,ℤ))) 1 0:=by rw [hIlow]
  rw [wordSigmaS_step _ _ h0 hAne (hjStep_snd_principalA d hd) h0U2,
    wordSigmaS_step _ _ h0U2 hU2ne (hjStep_snd_principalU_sq d hd) h0U,
    wordSigmaS_step _ _ h0U hUne (hjStep_snd_principalU d hd) h0I,
    wordSigmaS_of_lowerLeft_eq_zero _ _ _ h0I hIlow,
    fltDenominator_principalU_sq_principalRoot d hd,
    flt_principalU_sq_principalRoot d hd,
    fltDenominator_principalU_principalRoot d,
    flt_principalU_principalRoot d hd,Matrix.SpecialLinearGroup.coe_one,
    fltDenominator_one,flt_one,div_one]
  ring
theorem wordSigmaS_principalA (d:ℕ) (hd:3 < d) (p q:ℤ)
    (hp0:0 <= p) (hp1:p < (d:ℤ)) (hq0:0 <= q) (hq1:q < (d:ℤ))
    (h0:0 <= (principalA d) 1 0) :
    wordSigmaS (principalZ d p q) (principalRoot d) (principalA d) h0 =
      principalSigmaAdCanonical d p q:=by
  rw [wordSigmaS_principalA_eq_triple d hd,principalSigmaAdCanonical]
  by_cases hne:p=0 /\ q=0
  ·
    rw [if_pos hne]
    obtain ⟨hp,hq⟩:=hne
    subst hp
    subst hq
    rw [show principalZ d 0 0=0 by simp [principalZ],zero_div,zero_div,sigmaSHonest_zero]
    ring
  rw [if_neg hne]
  have hρpos:=principalRoot_pos d hd
  obtain ⟨hr0,hr1⟩:=principalThirdIndex_mem d hd p q
  have hfac3:sigmaSHonest (principalZ d p q) (principalRoot d) =
      sigmaS (principalZ d p q) (principalRoot d) 0 0:=by
    have hshape:=principalZ_eq_principalDoubleSineArg_sub_one d p q
    obtain ⟨hb1,hb2⟩:=principalDoubleSineArg_sub_one_mem_Ioo d hd q p hq0 hq1 hp0 hp1
    refine sigmaSHonest_eq_sigmaS _ _ _ 0 0 hρpos (by rw [hshape];exact hb1)
      (by rw [hshape];exact hb2) ?_ (by push_cast;ring)
    rw [hshape]
    exact principalDoubleSineArg_sub_one_latticeFree d hd q p hq0 hq1 hp0 hp1
      (fun h => hne ⟨h.2,h.1⟩)
  have hfac2:sigmaSHonest (principalZ d p q / principalRoot d) (principalRoot d) =
      sigmaS (principalDoubleSineArg d p (principalThirdIndex d p q) - 1) (principalRoot d) 0
        (-principalReductionK d p q):=by
    obtain ⟨hb1,hb2⟩ :=
      principalDoubleSineArg_sub_one_mem_Ioo d hd p (principalThirdIndex d p q) hp0 hp1 hr0 hr1
    refine sigmaSHonest_eq_sigmaS _ _ _ 0 _ hρpos hb1 hb2
      (principalDoubleSineArg_sub_one_latticeFree d hd p (principalThirdIndex d p q) hp0 hp1 hr0 hr1
        (principalThirdIndex_ne_zero_of_fst d p q hq0 hq1 hne)) ?_
    rw [principalZ_div_principalRoot_eq d hd p q hp0 hp1 hq0 hq1 hne]
    push_cast
    ring
  have hfac1:sigmaSHonest (principalZ d p q / principalRoot d ^ 2) (principalRoot d) =
      sigmaS (principalDoubleSineArg d (principalThirdIndex d p q) q - 1) (principalRoot d)
        (principalReductionK d p q) (-principalReductionL d p q):=by
    obtain ⟨hb1,hb2⟩ :=
      principalDoubleSineArg_sub_one_mem_Ioo d hd (principalThirdIndex d p q) q hr0 hr1 hq0 hq1
    refine sigmaSHonest_eq_sigmaS _ _ _ _ _ hρpos hb1 hb2
      (principalDoubleSineArg_sub_one_latticeFree d hd (principalThirdIndex d p q) q hr0 hr1 hq0 hq1
        (principalThirdIndex_ne_zero_of_snd d p q hp0 hp1 hne)) ?_
    rw [principalZ_div_principalRoot_sq_eq d hd p q hp0 hp1 hq0 hq1 hne]
    push_cast
    ring
  rw [hfac1,hfac2,hfac3]
  ring
end SIC
end
end
section -- SICs.Principal.Cocycle.ModularValues
noncomputable section
open scoped MatrixGroups
namespace SIC
lemma fracSymplecticFormRat_principalRoot (d:ℕ) (hd:3 < d) (p q:ℤ) :
    fracSymplecticFormRat ![(p:ℚ) / d,(q:ℚ) / d] (principalRoot d) =
      principalZ d p q:=by
  have hd0:((d:ℝ)) ≠ 0:=ne_of_gt (by positivity:(0:ℝ) < (d:ℝ))
  rw [fracSymplecticFormRat,principalZ]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Rat.cast_div,Rat.cast_intCast,
    Rat.cast_natCast]
  field_simp
lemma principalA_mem_gammaSubgroup (d:ℕ) (hd:3 < d) (p q:ℤ) :
    principalA d ∈ gammaSubgroup ![(p:ℚ) / d,(q:ℚ) / d]:=by
  have hd0:((d:ℚ)) ≠ 0:=Nat.cast_ne_zero.mpr (by omega)
  refine mem_gammaSubgroup_of_mem_Gamma (principalA_mem_Gamma d) (fun i => ?_)
  fin_cases i
  · exact ⟨p,by simp only [Fin.zero_eta,Matrix.cons_val_zero];field_simp⟩
  · exact ⟨q,by simp only [Fin.mk_one,Matrix.cons_val_one,Matrix.cons_val_fin_one];field_simp⟩
lemma principalA_mem_gammaSubgroup_shiftRationalPoint (d:ℕ) (hd:3 < d)
    (p:IntPhaseSpace):principalA d ∈ gammaSubgroup (shiftRationalPoint d p):=by
  simpa [shiftRationalPoint_eq_cons] using principalA_mem_gammaSubgroup d hd (p 0) (p 1)
lemma intCast_neg_principalReductionL_eq_nQP (d:ℕ) (hd:3 < d) (p q:ℤ) :
    ((-principalReductionL d p q:ℤ):ℚ) =
      nQP ![(p:ℚ) / d,(q:ℚ) / d] (principalA d:Matrix (Fin (2)) (Fin (2)) (ℤ)):=by
  have h:=principalN_shift_eq_neg_nQP d (by omega) p q
  push_cast at h ⊢
  rw [principalReductionL]
  push_cast
  linarith
theorem sfModularCocycleReal_principalA (d:ℕ) (hd:3 < d) (p q:ℤ)
    (hp0:0 <= p) (hp1:p < (d:ℤ)) (hq0:0 <= q) (hq1:q < (d:ℤ)) :
    sfModularCocycleReal ![(p:ℚ) / d,(q:ℚ) / d] (principalA d)
        (principalA_mem_gammaSubgroup d hd p q) (principalA_lowerLeft_nonneg d hd)
        (principalRoot d) =
      principalSFModularCocycleAdCanonical d p q:=by
  by_cases hzero:p=0 /\ q=0
  · rcases hzero with ⟨rfl,rfl⟩
    simp only [Int.cast_zero,zero_div,
      show ![(0:ℚ),(0:ℚ)]=0 by ext i;fin_cases i <;> simp,
      sfModularCocycleReal_zero]
    simpa [principalZ,principalSFModularCocycleAdCanonical,principalReductionL,
      qPochhammerFin] using
      wordSigmaS_principalA d hd 0 0 hp0 hp1 hq0 hq1 (principalA_lowerLeft_nonneg d hd)
  have hres:intPhaseSpaceMod d ![p,q] ≠ 0:=by
    intro hz
    obtain ⟨hp,hq⟩:=(intPhaseSpaceMod_eq_zero_iff_dvd d ![p,q]).mp hz
    exact hzero ⟨Int.eq_zero_of_dvd_of_nonneg_of_lt hp0 hp1 hp,
      Int.eq_zero_of_dvd_of_nonneg_of_lt hq0 hq1 hq⟩
  have hr:¬ IsIntegralIndex ![(p:ℚ) / d,(q:ℚ) / d]:=by
    simpa [shiftRationalPoint_eq_cons] using
      not_isIntegralIndex_shiftRationalPoint d (by omega) hres
  rw [sfModularCocycleReal_eq_of_nQP hr _ _ _
      (intCast_neg_principalReductionL_eq_nQP d hd p q),
    fracSymplecticFormRat_principalRoot d hd p q,
    fltDenominator_principalA_principalRoot d,flt_principalA_principalRoot d hd,
    wordSigmaS_principalA d hd p q hp0 hp1 hq0 hq1,principalSFModularCocycleAdCanonical]
lemma ofReal_principalRoot_mem_sfDomain (d:ℕ) (hd:3 < d) :
    ((principalRoot d:ℝ):ℂ) ∈ sfDomain ((principalA d):Matrix (Fin (2)) (Fin (2)) (ℤ)):=by
  rw [mem_sfDomain_ofReal_iff,fltDenominator_principalA_principalRoot]
  exact principalJacobiFactor_pos d hd
theorem sfModularCocycleReal_principalA_intIndex (d:ℕ) (hd:3 < d) (p q:ℤ)
    (hne:¬((d:ℤ) ∣ p /\ (d:ℤ) ∣ q)) :
    sfModularCocycleReal ![(p:ℚ) / d,(q:ℚ) / d] (principalA d)
        (principalA_mem_gammaSubgroup d hd p q) (principalA_lowerLeft_nonneg d hd)
        (principalRoot d) =
      principalSFModularCocycleAd d ![p,q]:=by
  have hd0:(0:ℤ) < (d:ℤ):=by exact_mod_cast (by omega:0 < d)
  have hdQ:((d:ℚ)) ≠ 0:=by
    have:(0:ℚ) < (d:ℚ):=by exact_mod_cast hd0
    exact this.ne'
  have hp0:0 <= p % (d:ℤ):=Int.emod_nonneg _ hd0.ne'
  have hp1:p % (d:ℤ) < (d:ℤ):=Int.emod_lt_of_pos _ hd0
  have hq0:0 <= q % (d:ℤ):=Int.emod_nonneg _ hd0.ne'
  have hq1:q % (d:ℤ) < (d:ℤ):=Int.emod_lt_of_pos _ hd0
  have hne':¬((d:ℤ) ∣ p % (d:ℤ) /\ (d:ℤ) ∣ q % (d:ℤ)):=by
    rintro ⟨h1,h2⟩
    refine hne ⟨?_,?_⟩
    · exact Int.mul_ediv_add_emod p (d:ℤ) ▸ dvd_add (Dvd.intro _ rfl) h1
    · exact Int.mul_ediv_add_emod q (d:ℤ) ▸ dvd_add (Dvd.intro _ rfl) h2
  have hcan:principalSFModularCocycleAd d ![p,q] =
      principalSFModularCocycleAdCanonical d (p % (d:ℤ)) (q % (d:ℤ)):=by
    rfl
  have hres_ne:intPhaseSpaceMod d ![p % (d:ℤ),q % (d:ℤ)] ≠ 0:=by
    intro hzero
    exact hne' ((intPhaseSpaceMod_eq_zero_iff_dvd d _).mp hzero)
  have hnonint :
      ¬ IsIntegralIndex ![((p % (d:ℤ):ℤ):ℚ) / d,((q % (d:ℤ):ℤ):ℚ) / d]:=by
    simpa [shiftRationalPoint_eq_cons] using
      not_isIntegralIndex_shiftRationalPoint d (by omega) hres_ne
  have hmod:intPhaseSpaceMod d ![p,q] =
      intPhaseSpaceMod d ![p % (d:ℤ),q % (d:ℤ)]:=by
    funext i
    fin_cases i <;> simp [intPhaseSpaceMod]
  rw [hcan,<- sfModularCocycleReal_principalA d hd (p % (d:ℤ)) (q % (d:ℤ)) hp0 hp1 hq0 hq1]
  refine sfModularCocycleReal_congr_of_sub_intVec _ _ _ _ _ _ (principalRoot_irrational d hd)
    hnonint (ofReal_principalRoot_mem_sfDomain d hd)
    (flt_principalA_principalRoot d hd) ?_
  simpa [shiftRationalPoint_eq_cons] using
    exists_intCast_shiftRationalPoint_sub_of_mod_eq d (by omega) hmod
theorem sfModularCocycleReal'_principalA (d:ℕ) (hd:3 < d) (p q:ℤ)
    (hq:(p=0 /\ q=0) \/ ¬((d:ℤ) ∣ p /\ (d:ℤ) ∣ q)) :
    sfModularCocycleReal' ![(p:ℚ) / d,(q:ℚ) / d] (principalA d) (principalRoot d) =
      principalSFModularCocycleAd d ![p,q]:=by
  rw [sfModularCocycleReal'_of_mem (principalA_mem_gammaSubgroup d hd p q),
    sfModularCocycleRealTotal_of_nonneg _ (principalA_lowerLeft_nonneg d hd)]
  rcases hq with ⟨hp,hq⟩ | hne
  · subst hp
    subst hq
    rw [sfModularCocycleReal_principalA d hd 0 0 le_rfl (by omega) le_rfl (by omega),
      principalSFModularCocycleAd_eq_canonical d 0 0 le_rfl (by omega) le_rfl (by omega)]
  · exact sfModularCocycleReal_principalA_intIndex d hd p q hne
end SIC
end
end
section -- SICs.Principal.Ghost.PhasedOverlaps
noncomputable section
open scoped MatrixGroups
namespace SIC
lemma principalSFPhase_convolution_identity (d:RankOneDimension)
    (p q:IntPhaseSpace) :
    standardRoot d ^ intSymplecticForm p
        (shiftZaunerAction 1 (principalU d:Matrix (Fin (2)) (Fin (2)) (ℤ)) q) *
        (principalRankOneAdmissibleTuple d).sfPhase (principalA d) (q - p) *
        (principalRankOneAdmissibleTuple d).sfPhase (principalA d) 0 =
      (principalRankOneAdmissibleTuple d).sfPhase (principalA d) (-p) *
        (principalRankOneAdmissibleTuple d).sfPhase (principalA d) q *
        displacementPhase d ^ intSymplecticForm p q:=by
  have hc:(principalRankOneAdmissibleTuple d).conductorRatio=1 :=
    principalRankOneAdmissibleTuple_conductorRatio d
  let Q:=principalOneSICForm d
  let e:=intSymplecticForm p
    (shiftZaunerAction 1 (principalU d:Matrix (Fin (2)) (Fin (2)) (ℤ)) q)
  let c:=q 0*p 1+p 0*q 1
  let t:=intSymplecticForm p q
  have hs:sfSignExp d (q - p)+sfSignExp d 0 =
      sfSignExp d (-p)+sfSignExp d q - ((d+1:ℕ):ℤ)*c:=by
    simp [sfSignExp,c]
    ring
  have ha:2*e - Q.eval ((q - p) 0) ((q - p) 1) =
      (-Q.eval ((-p) 0) ((-p) 1) - Q.eval (q 0) (q 1)+t)+(d:ℤ)*t:=by
    simp [e,t,intSymplecticForm,shiftZaunerAction,coe_principalU,
      Matrix.mulVec,dotProduct,Fin.sum_univ_two,Q,principalOneSICForm,BinaryQF.eval]
    ring
  have he:Even (t - c):=by
    refine ⟨-(p 0*q 1),?_⟩
    simp [t,c,intSymplecticForm]
    ring
  have hphase:=neg_one_zpow_mul_displacementPhase_zpow_eq d
    (sfSignExp d (q - p)+sfSignExp d 0)
    (sfSignExp d (-p)+sfSignExp d q)
    (2*e - Q.eval ((q - p) 0) ((q - p) 1))
    (-Q.eval ((-p) 0) ((-p) 1) - Q.eval (q 0) (q 1)+t) c t hs ha (he.mul_left _)
  have hphase' :
      (-1:ℂ) ^ (sfSignExp d (q - p)+sfSignExp d 0) *
          displacementPhase d ^ (2*e - (principalOneSICForm d).eval ((q - p) 0) ((q - p) 1)) =
        (-1:ℂ) ^ (sfSignExp d (-p)+sfSignExp d q) *
          displacementPhase d ^ (-(principalOneSICForm d).eval ((-p) 0) ((-p) 1) -
            (principalOneSICForm d).eval (q 0) (q 1)+t):=by
    simpa only [Q] using hphase
  have hQ0:(principalOneSICForm d).eval ((0:IntPhaseSpace) 0)
      ((0:IntPhaseSpace) 1)=0:=by
    simp [principalOneSICForm,BinaryQF.eval]
  have homega:(displacementPhase d ^ 2) ^ e=displacementPhase d ^ (2*e):=by
    change (displacementPhase d ^ (2:ℤ)) ^ e=_
    rw [<- zpow_mul]
  simp only [RankOneAdmissibleTuple.sfPhase_of_conductorRatio_eq_one _ hc,
    principalRankOneAdmissibleTuple_d,principalRankOneAdmissibleTuple_Q]
  rw [<- displacementPhase_sq]
  rw [homega,hQ0,neg_zero,zpow_zero,mul_one]
  let E:=Complex.exp (-Real.pi*Complex.I / 12 *
    (rademacherInvariant (principalA d):ℂ))
  have hsignL:(-1:ℂ) ^ sfSignExp d (q - p)*(-1:ℂ) ^ sfSignExp d 0 =
      (-1:ℂ) ^ (sfSignExp d (q - p)+sfSignExp d 0):=by
    rw [zpow_add₀ (by norm_num:(-1:ℂ) ≠ 0)]
  have hsignR:(-1:ℂ) ^ sfSignExp d (-p)*(-1:ℂ) ^ sfSignExp d q =
      (-1:ℂ) ^ (sfSignExp d (-p)+sfSignExp d q):=by
    rw [zpow_add₀ (by norm_num:(-1:ℂ) ≠ 0)]
  have hrootL:displacementPhase d ^ (2*e) *
      displacementPhase d ^ (-(principalOneSICForm d).eval ((q - p) 0) ((q - p) 1)) =
      displacementPhase d ^ (2*e - (principalOneSICForm d).eval ((q - p) 0) ((q - p) 1)):=by
    rw [show 2*e - (principalOneSICForm d).eval ((q - p) 0) ((q - p) 1) =
      2*e+(-(principalOneSICForm d).eval ((q - p) 0) ((q - p) 1)) by ring,
      zpow_add₀ (displacementPhase_ne_zero d)]
  have hrootR:displacementPhase d ^ (-(principalOneSICForm d).eval ((-p) 0) ((-p) 1)) *
        displacementPhase d ^ (-(principalOneSICForm d).eval (q 0) (q 1)) *
          displacementPhase d ^ t =
      displacementPhase d ^ (-(principalOneSICForm d).eval ((-p) 0) ((-p) 1) -
        (principalOneSICForm d).eval (q 0) (q 1)+t):=by
    rw [show -(principalOneSICForm d).eval ((-p) 0) ((-p) 1) -
        (principalOneSICForm d).eval (q 0) (q 1)+t =
      (-(principalOneSICForm d).eval ((-p) 0) ((-p) 1) +
        (-(principalOneSICForm d).eval (q 0) (q 1)))+t by ring,
      zpow_add₀ (displacementPhase_ne_zero d),zpow_add₀ (displacementPhase_ne_zero d)]
  calc
    _=E ^ 2*((-1:ℂ) ^ (sfSignExp d (q - p)+sfSignExp d 0) *
        displacementPhase d ^ (2*e - (principalOneSICForm d).eval ((q - p) 0) ((q - p) 1))):=by
      rw [<- hsignL,<- hrootL]
      dsimp only [E,e]
      ring
    _=E ^ 2*((-1:ℂ) ^ (sfSignExp d (-p)+sfSignExp d q) *
        displacementPhase d ^ (-(principalOneSICForm d).eval ((-p) 0) ((-p) 1) -
          (principalOneSICForm d).eval (q 0) (q 1)+t)):=by rw [hphase']
    _=_:=by
      rw [<- hsignR,<- hrootR]
      dsimp only [E,t]
      ring
lemma principalSFPhase_transport (d:RankOneDimension)
    (p:IntPhaseSpace) :
    (principalRankOneAdmissibleTuple d).sfPhase (principalA d) p =
      displacementPhase d ^ intSymplecticForm p (canonicalIntPhaseSpaceRep d p) *
        (principalRankOneAdmissibleTuple d).sfPhase (principalA d)
          (canonicalIntPhaseSpaceRep d p):=by
  have hmod:=intPhaseSpaceMod_canonicalIntPhaseSpaceRep d p
  have htransport :=
    (principalRankOneAdmissibleTuple d).toAdmissibleTuple.sfPhase_transport
      (principalA d) (canonicalIntPhaseSpaceRep d p) p hmod.symm
  simpa only [RankOneAdmissibleTuple.toAdmissibleTuple_d,
    principalRankOneAdmissibleTuple_d,
    RankOneAdmissibleTuple.sfPhase_toAdmissibleTuple] using htransport
public noncomputable def principalPhasedGhostOverlap (d:RankOneDimension)
    (p:IntPhaseSpace):ℂ :=
  (principalRankOneAdmissibleTuple d).sfPhase (principalA d) p *
    principalSFModularCocycleAd d p
lemma principalPhasedGhostOverlap_zero (d:RankOneDimension) :
    principalPhasedGhostOverlap d 0=principalNormGhostOverlap d 0:=by
  exact sfPhase_mul_principalSFModularCocycleAdCanonical_zero d
lemma principalPhasedGhostOverlap_eq_overlap (d:RankOneDimension)
    (p:IntPhaseSpace) (hp:intPhaseSpaceMod d p ≠ 0) :
    principalPhasedGhostOverlap d p=principalNormGhostOverlap d p:=by
  let P:=canonicalIntPhaseSpaceRep d p
  have hP0:0 <= P 0:=canonicalIntPhaseSpaceRep_nonneg (by omega) p 0
  have hP0':P 0 < (d:ℤ):=canonicalIntPhaseSpaceRep_lt (by omega) p 0
  have hP1:0 <= P 1:=canonicalIntPhaseSpaceRep_nonneg (by omega) p 1
  have hP1':P 1 < (d:ℤ):=canonicalIntPhaseSpaceRep_lt (by omega) p 1
  have hmod:intPhaseSpaceMod d P=intPhaseSpaceMod d p:=by
    funext i
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (canonicalIntPhaseSpaceRep_emod d p i)
  have hPne:¬(P 0=0 /\ P 1=0):=by
    rintro ⟨h0,h1⟩
    apply hp
    funext i
    fin_cases i
    · simpa [intPhaseSpaceMod,h0] using (congrFun hmod 0).symm
    · simpa [intPhaseSpaceMod,h1] using (congrFun hmod 1).symm
  have hcanonical:=sfPhase_mul_principalSFModularCocycleAdCanonical
    d d.property (P 0) (P 1) hP0 hP0' hP1 hP1' hPne
  have hPvec:![P 0,P 1]=P:=by
    funext i
    fin_cases i <;> rfl
  rw [hPvec] at hcanonical
  have hFc:principalSFModularCocycleAd d P =
      principalSFModularCocycleAdCanonical d (P 0) (P 1):=by
    unfold principalSFModularCocycleAd
    have hPP:canonicalIntPhaseSpaceRep d P=P :=
      canonicalIntPhaseSpaceRep_idem d p
    rw [hPP]
  have hF:=principalSFModularCocycleAd_eq_of_modEq d P p hmod.symm
  rw [principalPhasedGhostOverlap,principalSFPhase_transport,hF,hFc,mul_assoc,hcanonical]
  rw [<- principalNormGhostOverlap_canonRep d p hp]
  exact (principalNormGhostOverlap_transport d P p hmod.symm).symm
lemma principalSFPhase_ne_zero (d:RankOneDimension)
    (p:IntPhaseSpace) :
    (principalRankOneAdmissibleTuple d).sfPhase (principalA d) p ≠ 0:=by
  simpa only [RankOneAdmissibleTuple.sfPhase_toAdmissibleTuple] using
    (principalRankOneAdmissibleTuple d).toAdmissibleTuple.sfPhase_ne_zero (principalA d) p
lemma principalPhasedGhostOverlap_ne_zero (d:RankOneDimension)
    (p:IntPhaseSpace):principalPhasedGhostOverlap d p ≠ 0 :=
  mul_ne_zero (principalSFPhase_ne_zero d p)
    (principalSFModularCocycleAd_ne_zero d p)
end SIC
end
end
section -- SICs.Principal.Construction.GhostProjector
noncomputable section
open scoped MatrixGroups
namespace SIC
private lemma principalPhasedGhostOverlap_autocorrelation (d:RankOneDimension)
    (hshift:IsPrincipalRealShift d 1) (p:IntPhaseSpace)
    (I:PhaseSpaceTransversal d) (hI0:I.repr 0=0)
    (hIp:I.repr (intPhaseSpaceMod d p)=p)
    (hp:intPhaseSpaceMod d p ≠ 0) :
    (∑ q:PhaseSpaceMod d,
      displacementPhase d ^ intSymplecticForm p (I.repr q) *
        principalPhasedGhostOverlap d (I.repr q) /
          principalPhasedGhostOverlap d (I.repr q - p))=0:=by
  let ph:=fun x:IntPhaseSpace =>
    (principalRankOneAdmissibleTuple d).sfPhase (principalA d) x
  let F:=principalSFModularCocycleAd d
  have hconv:=hshift.2 p I hI0 hIp
  rw [if_neg hp] at hconv
  have hpoint (q:PhaseSpaceMod d) :
      displacementPhase d ^ intSymplecticForm p (I.repr q) *
          principalPhasedGhostOverlap d (I.repr q) /
            principalPhasedGhostOverlap d (I.repr q - p) =
        (ph 0 / ph (-p)) *
          (standardRoot d ^ intSymplecticForm p
              (shiftZaunerAction 1 (principalU d:Matrix (Fin (2)) (Fin (2)) (ℤ)) (I.repr q)) *
            F (I.repr q)*principalSFModularCocycleAdInv d (I.repr q - p)):=by
    rw [principalSFModularCocycleAdInv_eq_inv]
    change displacementPhase d ^ intSymplecticForm p (I.repr q) *
        (ph (I.repr q)*F (I.repr q)) /
          (ph (I.repr q - p)*F (I.repr q - p))=_
    have hphase:=principalSFPhase_convolution_identity d p (I.repr q)
    change standardRoot d ^ intSymplecticForm p
        (shiftZaunerAction 1 (principalU d:Matrix (Fin (2)) (Fin (2)) (ℤ)) (I.repr q)) *
          ph (I.repr q - p)*ph 0 =
        ph (-p)*ph (I.repr q)*displacementPhase d ^ intSymplecticForm p (I.repr q) at hphase
    have hratio:displacementPhase d ^ intSymplecticForm p (I.repr q)*ph (I.repr q) /
          ph (I.repr q - p) =
        (ph 0 / ph (-p)) *
          standardRoot d ^ intSymplecticForm p
            (shiftZaunerAction 1 (principalU d:Matrix (Fin (2)) (Fin (2)) (ℤ)) (I.repr q)):=by
      apply (div_eq_iff (principalSFPhase_ne_zero d (I.repr q - p))).2
      rw [show (ph 0 / ph (-p)) *
          standardRoot d ^ intSymplecticForm p
            (shiftZaunerAction 1 (principalU d:Matrix (Fin (2)) (Fin (2)) (ℤ)) (I.repr q)) *
          ph (I.repr q - p) =
        (ph 0*standardRoot d ^ intSymplecticForm p
            (shiftZaunerAction 1 (principalU d:Matrix (Fin (2)) (Fin (2)) (ℤ)) (I.repr q)) *
          ph (I.repr q - p)) / ph (-p) by rw [div_eq_mul_inv];ring]
      apply (eq_div_iff (principalSFPhase_ne_zero d (-p))).2
      calc
        _=ph (-p)*ph (I.repr q) *
            displacementPhase d ^ intSymplecticForm p (I.repr q):=by ring
        _=standardRoot d ^ intSymplecticForm p
              (shiftZaunerAction 1 (principalU d:Matrix (Fin (2)) (Fin (2)) (ℤ)) (I.repr q)) *
            ph (I.repr q - p)*ph 0:=hphase.symm
        _=_:=by ring
    calc
      _=(displacementPhase d ^ intSymplecticForm p (I.repr q)*ph (I.repr q) /
          ph (I.repr q - p))*(F (I.repr q) / F (I.repr q - p)):=by
        field_simp [principalSFPhase_ne_zero d,principalSFModularCocycleAd_ne_zero d]
      _=((ph 0 / ph (-p)) *
          standardRoot d ^ intSymplecticForm p
            (shiftZaunerAction 1 (principalU d:Matrix (Fin (2)) (Fin (2)) (ℤ)) (I.repr q))) *
          (F (I.repr q) / F (I.repr q - p)):=by rw [hratio]
      _=_:=by
        rw [div_eq_mul_inv]
        ring
  rw [Finset.sum_congr rfl fun q _ => hpoint q,<- Finset.mul_sum]
  unfold principalRealShiftConvolutionSum at hconv
  rw [hconv,mul_zero]
private lemma principalPhasedGhostOverlap_zero_add_inv_complex
    (d:RankOneDimension) :
    principalPhasedGhostOverlap d 0+(principalPhasedGhostOverlap d 0)⁻¹ =
      -(((d:ℂ) - 2)*(Real.sqrt ((d:ℝ)+1):ℂ)):=by
  have hreal:=principalNormGhostOverlapReal_zero_add_inv d
  have hcast:((principalNormGhostOverlapReal d 0:ℝ):ℂ) =
      principalPhasedGhostOverlap d 0:=by
    rw [principalPhasedGhostOverlap_zero]
    exact ofReal_principalNormGhostOverlapReal d 0
  rw [<- hcast,<- Complex.ofReal_inv,<- Complex.ofReal_add]
  exact_mod_cast hreal
lemma principalExcludedConvolution (d:RankOneDimension)
    (hshift:IsPrincipalRealShift d 1)
    (I:PhaseSpaceTransversal d) (hI0:I.repr 0=0)
    (p:PhaseSpaceMod d) (hp:p ≠ 0) :
    (∑ q:PhaseSpaceMod d,if q=0 \/ q=p then 0 else
      displacementPhase d ^ intSymplecticForm (I.repr p) (I.repr q) *
        principalNormGhostOverlap d (I.repr p - I.repr q) *
        principalNormGhostOverlap d (I.repr q)) =
      ((d:ℂ) - 2)*(Real.sqrt ((d:ℝ)+1):ℂ) *
        principalNormGhostOverlap d (I.repr p):=by
  let P:=I.repr p
  have hPmod:intPhaseSpaceMod d P=p:=I.residue_repr p
  have hPne:intPhaseSpaceMod d P ≠ 0:=by rw [hPmod];exact hp
  have hauto:=principalPhasedGhostOverlap_autocorrelation d hshift P I hI0
    (by rw [hPmod]) hPne
  let A:=principalPhasedGhostOverlap d 0 / principalPhasedGhostOverlap d (-P)
  let B:=principalPhasedGhostOverlap d P / principalPhasedGhostOverlap d 0
  let E:=fun q:PhaseSpaceMod d =>
    displacementPhase d ^ intSymplecticForm P (I.repr q) *
      principalNormGhostOverlap d (P - I.repr q) *
      principalNormGhostOverlap d (I.repr q)
  have hterm (q:PhaseSpaceMod d) :
      displacementPhase d ^ intSymplecticForm P (I.repr q) *
          principalPhasedGhostOverlap d (I.repr q) /
            principalPhasedGhostOverlap d (I.repr q - P) =
        (if q=0 then A else 0)+(if q=p then B else 0) +
          (if q=0 \/ q=p then 0 else E q):=by
    by_cases hq0:q=0
    · subst q
      simp [A,hI0,intSymplecticForm,Ne.symm hp]
    by_cases hqp:q=p
    · subst q
      rw [if_neg hq0,if_pos rfl,if_pos (Or.inr rfl),zero_add]
      simp only [P,sub_self]
      rw [show intSymplecticForm (I.repr p) (I.repr p)=0 by
        simp [intSymplecticForm]
        ring,zpow_zero,one_mul]
      dsimp only [B]
      ring
    have hqne:intPhaseSpaceMod d (I.repr q) ≠ 0:=by
      rw [I.residue_repr]
      exact hq0
    have hdiffmod:intPhaseSpaceMod d (I.repr q - P)=q - p:=by
      funext i
      have hq:=congrFun (I.residue_repr q) i
      have hp':=congrFun hPmod i
      simpa [intPhaseSpaceMod] using congrArg₂ (· - ·) hq hp'
    have hdiffne:intPhaseSpaceMod d (I.repr q - P) ≠ 0:=by
      rw [hdiffmod]
      exact sub_ne_zero.mpr hqp
    have hμq:=principalPhasedGhostOverlap_eq_overlap d (I.repr q) hqne
    have hμdiff:=principalPhasedGhostOverlap_eq_overlap d (I.repr q - P) hdiffne
    have hrecip:=principalNormGhostOverlap_reciprocal d (I.repr q - P) hdiffne
    have hneg:-(I.repr q - P)=P - I.repr q:=by
      funext i
      simp
    rw [hneg] at hrecip
    have hinv:(principalNormGhostOverlap d (I.repr q - P))⁻¹ =
        principalNormGhostOverlap d (P - I.repr q) :=
      (eq_inv_of_mul_eq_one_right hrecip).symm
    rw [if_neg hq0,if_neg hqp,if_neg (not_or_intro hq0 hqp),zero_add,hμq,
      hμdiff,div_eq_mul_inv,hinv]
    dsimp only [E]
    ring
  have hsum :
      (∑ q:PhaseSpaceMod d,
        displacementPhase d ^ intSymplecticForm P (I.repr q) *
          principalPhasedGhostOverlap d (I.repr q) /
            principalPhasedGhostOverlap d (I.repr q - P)) =
        A+B+∑ q:PhaseSpaceMod d,if q=0 \/ q=p then 0 else E q:=by
    rw [Finset.sum_congr rfl fun q _ => hterm q,Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    simp
  have hends:A+B =
      -(((d:ℂ) - 2)*(Real.sqrt ((d:ℝ)+1):ℂ)) *
        principalNormGhostOverlap d P:=by
    have hμP:=principalPhasedGhostOverlap_eq_overlap d P hPne
    have hnegP:intPhaseSpaceMod d (-P) ≠ 0:=by
      have hnegmod:intPhaseSpaceMod d (-P)=-(intPhaseSpaceMod d P):=by
        funext i
        simp [intPhaseSpaceMod]
      intro h
      apply hPne
      rw [hnegmod] at h
      exact neg_eq_zero.mp h
    have hμneg:=principalPhasedGhostOverlap_eq_overlap d (-P) hnegP
    have hrecip:=principalNormGhostOverlap_reciprocal d P hPne
    have hinv:principalNormGhostOverlap d (-P) =
        (principalNormGhostOverlap d P)⁻¹:=eq_inv_of_mul_eq_one_right hrecip
    have hνne:=principalNormGhostOverlap_ne_zero d P
    have hμ0ne:=principalPhasedGhostOverlap_ne_zero d 0
    dsimp only [A,B]
    rw [hμP,hμneg,hinv,div_inv_eq_mul,div_eq_mul_inv]
    calc
      _=(principalPhasedGhostOverlap d 0+(principalPhasedGhostOverlap d 0)⁻¹) *
          principalNormGhostOverlap d P:=by ring
      _=_:=by rw [principalPhasedGhostOverlap_zero_add_inv_complex d]
  rw [hsum] at hauto
  change (∑ q:PhaseSpaceMod d,if q=0 \/ q=p then 0 else E q)=_
  rw [show (∑ q:PhaseSpaceMod d,if q=0 \/ q=p then 0 else E q)=-(A+B) by
    linear_combination hauto]
  rw [hends]
  ring
private lemma principalGhostPrefactor_reduced (d:ℕ) (hd:3 < d) :
    Real.sqrt (((1:ℝ)*((d:ℝ) - 1)) /
        ((d:ℝ) ^ 2*((d:ℝ) ^ 2 - 1))) =
      1 / ((d:ℝ)*Real.sqrt ((d:ℝ)+1)):=by
  have hdR:(3:ℝ) < (d:ℝ):=by exact_mod_cast hd
  have hd0:(d:ℝ) ≠ 0:=by positivity
  have hd1:(d:ℝ) - 1 ≠ 0:=ne_of_gt (by linarith)
  have hd2m1:(d:ℝ) ^ 2 - 1 ≠ 0:=ne_of_gt (by nlinarith)
  have harg:((1:ℝ)*((d:ℝ) - 1)) /
      ((d:ℝ) ^ 2*((d:ℝ) ^ 2 - 1)) =
      1 / ((d:ℝ) ^ 2*((d:ℝ)+1)):=by
    field_simp [hd0,hd1,hd2m1]
    ring
  rw [harg,Real.sqrt_div (by positivity),Real.sqrt_one,
    Real.sqrt_mul (sq_nonneg (d:ℝ)),Real.sqrt_sq_eq_abs,abs_of_pos (by positivity)]
lemma principalOverlapDisplacementSum_sq (d:RankOneDimension)
    (hshift:IsPrincipalRealShift d 1)
    (I:PhaseSpaceTransversal d) (hI0:I.repr 0=0) :
    (∑ q:PhaseSpaceMod d,if q=0 then 0 else
        principalNormGhostOverlap d (I.repr q) • integerDisplacement d (I.repr q)) ^ 2 =
      ((d:ℂ) ^ 2 - 1) • (1:Matrix (Fin (d)) (Fin (d)) (ℂ)) +
        (((d:ℂ) - 2)*(Real.sqrt ((d:ℝ)+1):ℂ)) •
          (∑ q:PhaseSpaceMod d,if q=0 then 0 else
            principalNormGhostOverlap d (I.repr q) • integerDisplacement d (I.repr q)):=by
  let w:=principalNormGhostOverlap d
  have hw:RespectsPhaseSpaceResiduesAwayFromZero d
      (fun p => w p • integerDisplacement d p):=by
    intro p p' hmod hp
    dsimp only [w]
    rw [principalNormGhostOverlap_transport d p p' hmod,
      integerDisplacement_change_representative hmod,smul_smul]
    congr 1
    calc
      _=principalNormGhostOverlap d p *
          (displacementPhase d ^ intSymplecticForm p' p *
            displacementPhase d ^ (-intSymplecticForm p' p)):=by ring
      _=principalNormGhostOverlap d p:=by
        rw [<- zpow_add₀ (displacementPhase_ne_zero d),add_neg_cancel,zpow_zero,mul_one]
  exact transversalDisplacementSum_sq_eq_of_reciprocal w hw I hI0 _
    (fun p hp => principalNormGhostOverlap_reciprocal d p hp)
    (fun p hp => principalExcludedConvolution d hshift I hI0 p hp)
lemma principalGhostCandidate_expansion (d:RankOneDimension) :
    principalGhostCandidate d =
      ((1:ℂ) / (d:ℂ)) • (1:Matrix (Fin (d)) (Fin (d)) (ℂ)) +
        Real.sqrt (((1:ℝ)*((d:ℝ) - 1)) /
          ((d:ℝ) ^ 2*((d:ℝ) ^ 2 - 1))) •
          ∑ q:PhaseSpaceMod d,if q=0 then 0 else
            principalNormGhostOverlap d ((canonicalPhaseSpaceTransversal d).repr q) •
              integerDisplacement d ((canonicalPhaseSpaceTransversal d).repr q):=by
  have hsum:(∑ q:PhaseSpaceMod d,if q=0 then 0 else
      (principalGhostFiducialData d).overlaps.normalized
          ((principalGhostFiducialData d).twistedIndex
            ((canonicalPhaseSpaceTransversal d).repr q)) •
        integerDisplacement d ((canonicalPhaseSpaceTransversal d).repr q)) =
      ∑ q:PhaseSpaceMod d,if q=0 then 0 else
        principalNormGhostOverlap d ((canonicalPhaseSpaceTransversal d).repr q) •
          integerDisplacement d ((canonicalPhaseSpaceTransversal d).repr q):=by
    apply Finset.sum_congr rfl
    intro q _
    by_cases hq:q=0
    · simp [hq]
    · rw [if_neg hq,if_neg hq]
      have hpull:=congrFun (principalGhostFiducialData_integerPullback d)
        ((canonicalPhaseSpaceTransversal d).repr q)
      have hcoeff:(((principalGhostFiducialData d).overlaps.normalized
          ((principalGhostFiducialData d).twistedIndex
            ((canonicalPhaseSpaceTransversal d).repr q)):ℝ):ℂ) =
          principalNormGhostOverlap d ((canonicalPhaseSpaceTransversal d).repr q):=by
        simpa [GhostOverlapData.integerPullback,GhostFiducialData.twistedIndex,
        principalGhostFiducialData,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using hpull
      ext i j
      simp [hcoeff]
  rw [principalGhostCandidate,ghostFiducialMatrix]
  rw [hsum]
  congr 2
  · push_cast
    ring
  · rw [ghostFiducialPrefactor]
    norm_num
theorem principalGhostCandidate_idempotent_of_realShift (d:RankOneDimension)
    (hshift:IsPrincipalRealShift d 1) :
    principalGhostCandidate d ^ 2=principalGhostCandidate d:=by
  let I:=canonicalPhaseSpaceTransversal d
  let S:=∑ q:PhaseSpaceMod d,if q=0 then 0 else
    principalNormGhostOverlap d (I.repr q) • integerDisplacement d (I.repr q)
  have hI0:I.repr 0=0:=by
    funext i
    simp [I,canonicalPhaseSpaceTransversal]
  have hSsq:S ^ 2=((d:ℂ) ^ 2 - 1) • (1:Matrix (Fin (d)) (Fin (d)) (ℂ)) +
      (((d:ℂ) - 2)*(Real.sqrt ((d:ℝ)+1):ℂ)) • S:=by
    exact principalOverlapDisplacementSum_sq d hshift I hI0
  have hexp:=principalGhostCandidate_expansion d
  change principalGhostCandidate d =
      ((1:ℂ) / (d:ℂ)) • (1:Matrix (Fin (d)) (Fin (d)) (ℂ)) +
        Real.sqrt (((1:ℝ)*((d:ℝ) - 1)) /
          ((d:ℝ) ^ 2*((d:ℝ) ^ 2 - 1))) • S at hexp
  rw [hexp,principalGhostPrefactor_reduced d d.property]
  let a:ℂ:=(1:ℂ) / (d:ℂ)
  let R:ℝ:=Real.sqrt ((d:ℝ)+1)
  let b:ℝ:=1 / ((d:ℝ)*R)
  change (a • (1:Matrix (Fin (d)) (Fin (d)) (ℂ))+b • S) ^ 2 =
    a • (1:Matrix (Fin (d)) (Fin (d)) (ℂ))+b • S
  let bc:ℂ:=(b:ℂ)
  change (a • (1:Matrix (Fin (d)) (Fin (d)) (ℂ))+bc • S) ^ 2 =
    a • (1:Matrix (Fin (d)) (Fin (d)) (ℂ))+bc • S
  have hd0:(d:ℂ) ≠ 0:=by exact_mod_cast (NeZero.ne (d:ℕ))
  have hRpos:0 < R:=by
    dsimp only [R]
    exact Real.sqrt_pos.mpr (by positivity)
  have hR0r:R ≠ 0:=ne_of_gt hRpos
  have hR0:(R:ℂ) ≠ 0:=by exact_mod_cast hR0r
  have hR2r:R ^ 2=(d:ℝ)+1:=by
    dsimp only [R]
    rw [Real.sq_sqrt (by positivity)]
  have hR2:(R:ℂ) ^ 2=(d:ℂ)+1:=by exact_mod_cast hR2r
  have hbc:bc=1 / ((d:ℂ)*(R:ℂ)):=by
    dsimp only [bc,b]
    push_cast
    rfl
  have ha0:a ^ 2+bc ^ 2*((d:ℂ) ^ 2 - 1)=a:=by
    rw [hbc]
    dsimp only [a]
    field_simp [hd0,hR0]
    rw [hR2]
    ring
  have ha1:2*a*bc+bc ^ 2*(((d:ℂ) - 2)*(R:ℂ))=bc:=by
    rw [hbc]
    dsimp only [a]
    field_simp [hd0,hR0]
    ring
  exact smul_one_add_smul_sq_eq_self hSsq ha0 ha1
end SIC
end
end
section -- SICs.Quantum.RSIC
noncomputable section
open scoped MatrixGroups
namespace SIC
variable {d:ℕ} [NeZero d]
public structure IsRSIC (r:ℕ) (P:Fin d × Fin d -> Matrix (Fin (d)) (Fin (d)) (ℂ)):Prop where
  isRankRHProjector:∀ p,IsRankRHProjector r (P p)
  equiangular:∃ α:ℂ,∀ p q:Fin d × Fin d,p ≠ q -> (P p*P q).trace=α
  distinct:Function.Injective P
omit [NeZero d] in
private lemma rankRHProjector_eq_zero_of_rank_eq_zero {r:ℕ}
    {P:Matrix (Fin (d)) (Fin (d)) (ℂ)} (hP:IsRankRHProjector r P) (hr:r=0):P=0:=by
  apply Matrix.toLin'.injective
  rw [map_zero,<- LinearMap.range_eq_bot,<- Submodule.finrank_eq_zero]
  change P.rank=0
  exact hP.rank_eq.trans hr
omit [NeZero d] in
open scoped ComplexOrder in
private lemma rankRHProjector_eq_of_trace_mul_eq_rank {r:ℕ}
    {P Q:Matrix (Fin (d)) (Fin (d)) (ℂ)}
    (hP:IsRankRHProjector r P) (hQ:IsRankRHProjector r Q)
    (htrace:(P*Q).trace=(r:ℂ)):P=Q:=by
  apply sub_eq_zero.mp
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  have hherm:(P - Q).conjTranspose=P - Q:=by
    simp [hP.isHProjector.hermitian.eq,hQ.isHProjector.hermitian.eq]
  rw [hherm]
  have hPmul:P*P=P:=by simpa [pow_two] using hP.isHProjector.idempotent
  have hQmul:Q*Q=Q:=by simpa [pow_two] using hQ.isHProjector.idempotent
  rw [show (P - Q)*(P - Q)=P*P - P*Q - Q*P+Q*Q by noncomm_ring]
  simp only [Matrix.trace_add,Matrix.trace_sub,hPmul,hQmul]
  rw [trace_eq_rank_of_idempotent P hP.isHProjector.idempotent,
    trace_eq_rank_of_idempotent Q hQ.isHProjector.idempotent,
    hP.rank_eq,hQ.rank_eq,htrace,Matrix.trace_mul_comm Q P,htrace]
  ring
private lemma rsic_index_exists_ne (hd:1 < d) :
    ∃ q:Fin d × Fin d,q ≠ ((0,0):Fin d × Fin d):=by
  apply Fintype.exists_ne_of_one_lt_card
  simp only [Fintype.card_prod,Fintype.card_fin]
  nlinarith
theorem rsic_rank_pos (r:ℕ) (hd:1 < d)
    (P:Fin d × Fin d -> Matrix (Fin (d)) (Fin (d)) (ℂ)) (hrsic:IsRSIC r P):0 < r:=by
  apply Nat.pos_of_ne_zero
  intro hr
  obtain ⟨q,hq⟩:=rsic_index_exists_ne hd
  have hzero:∀ p,P p=0:=fun p =>
    rankRHProjector_eq_zero_of_rank_eq_zero (hrsic.isRankRHProjector p) hr
  apply hq
  apply hrsic.distinct
  rw [hzero q,hzero (0,0)]
private lemma rsic_equiangular_value_ne_rank (r:ℕ) (hd:1 < d)
    (P:Fin d × Fin d -> Matrix (Fin (d)) (Fin (d)) (ℂ))
    (hrsic:IsRSIC r P) (α:ℂ)
    (hα:∀ p q:Fin d × Fin d,p ≠ q -> (P p*P q).trace=α) :
    α ≠ (r:ℂ):=by
  intro hαr
  obtain ⟨q,hq⟩:=rsic_index_exists_ne hd
  have heq:P (0,0)=P q:=rankRHProjector_eq_of_trace_mul_eq_rank
    (hrsic.isRankRHProjector (0,0)) (hrsic.isRankRHProjector q) (by
      rw [hα (0,0) q hq.symm,hαr])
  exact hq (hrsic.distinct heq).symm
omit [NeZero d] in
private lemma rsic_weighted_trace_sum (r:ℕ)
    (P:Fin d × Fin d -> Matrix (Fin (d)) (Fin (d)) (ℂ)) (hrsic:IsRSIC r P)
    (α:ℂ) (hα:∀ p q:Fin d × Fin d,p ≠ q -> (P p*P q).trace=α)
    (a:Fin d × Fin d -> ℂ) (k:Fin d × Fin d) :
    ∑ p:Fin d × Fin d,a p*(P k*P p).trace =
      a k*(r:ℂ)+((∑ p:Fin d × Fin d,a p) - a k)*α:=by
  have htrace (p:Fin d × Fin d):(P p).trace=(r:ℂ) :=
    (hrsic.isRankRHProjector p).trace_eq
  have hgram (p:Fin d × Fin d) :
      (P k*P p).trace=if k=p then (r:ℂ) else α:=by
    split_ifs with hkp
    · subst p
      rw [<- sq,(hrsic.isRankRHProjector k).isHProjector.idempotent,htrace]
    · exact hα k p hkp
  rw [<- Finset.add_sum_erase Finset.univ
    (fun p => a p*(P k*P p).trace) (Finset.mem_univ k)]
  rw [hgram k,if_pos rfl]
  rw [show (∑ p ∈ Finset.univ.erase k,a p*(P k*P p).trace) =
      (∑ p ∈ Finset.univ.erase k,a p)*α by
    calc
      (∑ p ∈ Finset.univ.erase k,a p*(P k*P p).trace) =
          ∑ p ∈ Finset.univ.erase k,a p*α:=by
        apply Finset.sum_congr rfl
        intro p hp
        rw [hgram,if_neg (Finset.mem_erase.mp hp).1.symm]
      _=(∑ p ∈ Finset.univ.erase k,a p)*α:=by rw [Finset.sum_mul]]
  have hsplit:a k+∑ p ∈ Finset.univ.erase k,a p=∑ p,a p :=
    Finset.add_sum_erase Finset.univ a (Finset.mem_univ k)
  rw [show (∑ p ∈ Finset.univ.erase k,a p)=(∑ p,a p) - a k by
    linear_combination hsplit]
omit [NeZero d] in
private lemma rsic_trace_sum (r:ℕ)
    (P:Fin d × Fin d -> Matrix (Fin (d)) (Fin (d)) (ℂ)) (hrsic:IsRSIC r P)
    (α:ℂ) (hα:∀ p q:Fin d × Fin d,p ≠ q -> (P p*P q).trace=α)
    (k:Fin d × Fin d) :
    ∑ p:Fin d × Fin d,(P k*P p).trace =
      (r:ℂ)+((d:ℂ) ^ 2 - 1)*α:=by
  have h:=rsic_weighted_trace_sum r P hrsic α hα (fun _ => 1) k
  simp only [one_mul,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
    Fintype.card_fin,nsmul_eq_mul] at h
  push_cast at h
  simpa [pow_two] using h
theorem rsic_linearIndependent (r:ℕ) (hd:1 < d)
    (P:Fin d × Fin d -> Matrix (Fin (d)) (Fin (d)) (ℂ))
    (hrsic:IsRSIC r P):LinearIndependent ℂ P:=by
  have hrpos:=rsic_rank_pos r hd P hrsic
  have htrace (p:Fin d × Fin d):(P p).trace=(r:ℂ) :=
    (hrsic.isRankRHProjector p).trace_eq
  obtain ⟨α,hα⟩:=hrsic.equiangular
  have hαne:=rsic_equiangular_value_ne_rank r hd P hrsic α hα
  rw [Fintype.linearIndependent_iff]
  intro a ha k
  have hatrace:(∑ p:Fin d × Fin d,a p)*(r:ℂ)=0:=by
    have ht:=congrArg Matrix.trace ha
    simp only [Matrix.trace_sum,Matrix.trace_smul,htrace,smul_eq_mul,
      Matrix.trace_zero] at ht
    simpa only [Finset.sum_mul] using ht
  have hasum:∑ p:Fin d × Fin d,a p=0 :=
    (mul_eq_zero.mp hatrace).resolve_right (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hrpos))
  have hpair:∑ p:Fin d × Fin d,a p*(P k*P p).trace=0:=by
    have hk:=congrArg (fun M:Matrix (Fin (d)) (Fin (d)) (ℂ) => (P k*M).trace) ha
    simpa only [Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,
      smul_eq_mul,Matrix.mul_zero,Matrix.trace_zero] using hk
  rw [rsic_weighted_trace_sum r P hrsic α hα,hasum] at hpair
  have hprod:a k*((r:ℂ) - α)=0:=by linear_combination hpair
  exact (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hαne.symm)
theorem rsic_span_eq_top (r:ℕ) (hd:1 < d)
    (P:Fin d × Fin d -> Matrix (Fin (d)) (Fin (d)) (ℂ))
    (hrsic:IsRSIC r P):Submodule.span ℂ (Set.range P)=⊤:=by
  apply (rsic_linearIndependent r hd P hrsic).span_eq_top_of_card_eq_finrank
  simp only [Fintype.card_prod,Fintype.card_fin,Module.finrank_matrix,
    Module.finrank_self,mul_one]
omit [NeZero d] in
private lemma eq_zero_of_span_of_trace_mul_eq_zero
    {I:Type*} (P:I -> Matrix (Fin (d)) (Fin (d)) (ℂ))
    (hspan:Submodule.span ℂ (Set.range P)=⊤)
    (A:Matrix (Fin (d)) (Fin (d)) (ℂ)) (hA:∀ p,(P p*A).trace=0):A=0:=by
  apply Matrix.ext_iff_trace_mul_left.mpr
  have hf:=LinearMap.ext_on_range hspan
    (f:=(Matrix.traceLinearMap (Fin d) ℂ ℂ).comp (LinearMap.mulRight ℂ A))
    (g:=0) fun p ↦ hA p
  intro X
  simpa using LinearMap.congr_fun hf X
omit [NeZero d] in
private lemma eq_smul_one_of_span_of_trace_mul_eq_smul_trace
    {I:Type*} (P:I -> Matrix (Fin (d)) (Fin (d)) (ℂ))
    (hspan:Submodule.span ℂ (Set.range P)=⊤)
    (A:Matrix (Fin (d)) (Fin (d)) (ℂ)) (c:ℂ)
    (hA:∀ p,(P p*A).trace=c*(P p).trace):A=c • 1:=by
  apply sub_eq_zero.mp
  apply eq_zero_of_span_of_trace_mul_eq_zero P hspan
  intro p
  rw [Matrix.mul_sub,Matrix.trace_sub,hA,Matrix.mul_smul,Matrix.trace_smul,
    Matrix.mul_one]
  simp
theorem rsic_sum_eq (r:ℕ)
    (P:Fin d × Fin d -> Matrix (Fin (d)) (Fin (d)) (ℂ))
    (hrsic:IsRSIC r P) :
    ∑ p:Fin d × Fin d,P p=(r*d:ℝ) • 1:=by
  by_cases hd:1 < d
  · have hrpos:=rsic_rank_pos r hd P hrsic
    have htrace (p:Fin d × Fin d):(P p).trace=(r:ℂ) :=
      (hrsic.isRankRHProjector p).trace_eq
    obtain ⟨α,hα⟩:=hrsic.equiangular
    let S:=∑ p:Fin d × Fin d,P p
    let c:=((r:ℂ)+((d:ℂ) ^ 2 - 1)*α) / (r:ℂ)
    have hrow (k:Fin d × Fin d) :
        (P k*S).trace=(r:ℂ)+((d:ℂ) ^ 2 - 1)*α:=by
      simp only [S,Matrix.mul_sum,Matrix.trace_sum]
      exact rsic_trace_sum r P hrsic α hα k
    have hS:S=c • (1:Matrix (Fin (d)) (Fin (d)) (ℂ)):=by
      apply eq_smul_one_of_span_of_trace_mul_eq_smul_trace P
        (rsic_span_eq_top r hd P hrsic)
      intro k
      rw [hrow,htrace]
      simp only [c]
      field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hrpos)]
    have htraceS:=congrArg Matrix.trace hS
    simp only [S,Matrix.trace_sum,htrace,Finset.sum_const,Finset.card_univ,
      Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Matrix.trace_smul,
      Matrix.trace_one,smul_eq_mul] at htraceS
    push_cast at htraceS
    have hc:c=(r:ℂ)*(d:ℂ):=by
      apply (mul_right_cancel₀ (show (d:ℂ) ≠ 0 by exact_mod_cast NeZero.ne d))
      simpa only [mul_assoc,mul_left_comm,mul_comm] using htraceS.symm
    calc
      ∑ p:Fin d × Fin d,P p=S:=rfl
      _=c • (1:Matrix (Fin (d)) (Fin (d)) (ℂ)):=hS
      _=((r:ℂ)*(d:ℂ)) • (1:Matrix (Fin (d)) (Fin (d)) (ℂ)):=by rw [hc]
      _=(r*d:ℝ) • (1:Matrix (Fin (d)) (Fin (d)) (ℂ)):=by
        ext i j
        simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
        norm_num
  · have hd1:d=1:=by
      have hdpos:0 < d:=NeZero.pos d
      omega
    subst d
    rw [Fintype.sum_subsingleton P (0,0)]
    rw [matrix_fin_one_eq_trace_smul_one (P (0,0))]
    have htrace:(P (0,0)).trace=(r:ℂ) :=
      (hrsic.isRankRHProjector (0,0)).trace_eq
    rw [htrace]
    ext i j
    simp [Complex.real_smul]
theorem rsic_trace_formula (r:ℕ) (hd:1 < d)
    (P:Fin d × Fin d -> Matrix (Fin (d)) (Fin (d)) (ℂ))
    (hrsic:IsRSIC r P) :
    ∀ p q:Fin d × Fin d,
      (P p*P q).trace =
        if p=q then
          ((r*d*(d - r):ℝ) / (d^2 - 1)+(r*(r*d - 1):ℝ) / (d^2 - 1):ℂ)
        else
          ((r*(r*d - 1):ℝ) / (d^2 - 1):ℂ):=by
  have htrace (p:Fin d × Fin d):(P p).trace=(r:ℂ) :=
    (hrsic.isRankRHProjector p).trace_eq
  obtain ⟨α,hα⟩:=hrsic.equiangular
  have hpair:=congrArg
    (fun M:Matrix (Fin (d)) (Fin (d)) (ℂ) => (P (0,0)*M).trace)
    (rsic_sum_eq r P hrsic)
  simp only [Matrix.mul_sum,Matrix.trace_sum,Matrix.mul_smul,Matrix.trace_smul,
    Matrix.mul_one,htrace,Complex.real_smul] at hpair
  rw [rsic_trace_sum r P hrsic α hα] at hpair
  have hden:(d:ℂ) ^ 2 - 1 ≠ 0:=by
    intro hzero
    have hnat:d ^ 2=1:=by exact_mod_cast sub_eq_zero.mp hzero
    nlinarith
  have hαformula:α =
      (r:ℂ)*((r:ℂ)*(d:ℂ) - 1) / ((d:ℂ) ^ 2 - 1):=by
    apply (eq_div_iff hden).2
    push_cast at hpair ⊢
    linear_combination hpair
  intro p q
  split_ifs with hpq
  · subst q
    rw [<- sq,(hrsic.isRankRHProjector p).isHProjector.idempotent,htrace]
    push_cast
    field_simp [hden]
    ring
  · rw [hα p q hpq,hαformula]
    push_cast
    rfl
end SIC
end
end
section -- SICs.Quantum.Fiducials
noncomputable section
open Matrix
open scoped MatrixGroups
namespace SIC
variable {d:ℕ} [NeZero d]
public def WHCovariantFamily (P₀:Matrix (Fin (d)) (Fin (d)) (ℂ)) :
    Fin d × Fin d -> Matrix (Fin (d)) (Fin (d)) (ℂ) :=
  fun p => displacementOperator d p*P₀*(displacementOperator d p).conjTranspose
public def IsFiducial (r:ℕ) (P₀:Matrix (Fin (d)) (Fin (d)) (ℂ)):Prop :=
  IsRankRHProjector r P₀ /\ IsRSIC r (WHCovariantFamily P₀)
theorem IsFiducial.isRSIC {r:ℕ} {P₀:Matrix (Fin (d)) (Fin (d)) (ℂ)}
    (h:IsFiducial r P₀):IsRSIC r (WHCovariantFamily P₀):=h.2
public def overlap (P₀:Matrix (Fin (d)) (Fin (d)) (ℂ)) (p:Fin d × Fin d):ℂ :=
  (P₀*(displacementOperator d p).conjTranspose).trace
lemma WHCovariantFamily_zero (P₀:Matrix (Fin (d)) (Fin (d)) (ℂ)) :
    WHCovariantFamily P₀ ((0:Fin d),(0:Fin d))=P₀:=by
  simp [WHCovariantFamily,displacementOperator_zero,conjTranspose_one]
lemma WHCovariantFamily_trace (P₀:Matrix (Fin (d)) (Fin (d)) (ℂ)) (p:Fin d × Fin d) :
    (WHCovariantFamily P₀ p).trace=P₀.trace:=by
  unfold WHCovariantFamily
  rw [show displacementOperator d p*P₀*(displacementOperator d p).conjTranspose =
        displacementOperator d p*(P₀*(displacementOperator d p).conjTranspose) from
          (Matrix.mul_assoc _ _ _)]
  rw [Matrix.trace_mul_comm]
  rw [Matrix.mul_assoc,conjTranspose_mul_displacementOperator,Matrix.mul_one]
lemma WHCovariantFamily_isHermitian (P₀:Matrix (Fin (d)) (Fin (d)) (ℂ))
    (hP:P₀.IsHermitian) (p:Fin d × Fin d) :
    (WHCovariantFamily P₀ p).IsHermitian :=
  Matrix.isHermitian_mul_mul_conjTranspose (displacementOperator d p) hP
lemma WHCovariantFamily_idempotent (P₀:Matrix (Fin (d)) (Fin (d)) (ℂ))
    (hP:P₀ ^ 2=P₀) (p:Fin d × Fin d) :
    WHCovariantFamily P₀ p ^ 2=WHCovariantFamily P₀ p:=by
  unfold WHCovariantFamily
  rw [sq,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,
      <- Matrix.mul_assoc (displacementOperator d p).conjTranspose (displacementOperator d p),
      conjTranspose_mul_displacementOperator,Matrix.one_mul,
      <- Matrix.mul_assoc P₀ P₀,<- sq,hP]
private lemma cast_sq_sub_one_pos (d:ℕ) (hd:1 < d) :
    0 < (d ^ 2 - 1:ℝ):=by
  have hdR:(1:ℝ) < d:=by exact_mod_cast hd
  have hp:0 < ((d:ℝ) - 1)*((d:ℝ)+1):=by positivity
  nlinarith
private lemma norm_eq_sqrt_iff_normSq_eq (z:ℂ) (c:ℝ) (hc:0 <= c) :
    ‖z‖=Real.sqrt c <-> Complex.normSq z=c:=by
  rw [<- RCLike.sqrt_normSq_eq_norm]
  exact Real.sqrt_inj (Complex.normSq_nonneg z) hc
private lemma rsic_alpha_gap (d r:ℕ) (hr:0 < r) (hrd:r < d) :
    (r:ℝ) - (r*(r*d - 1):ℝ) / (d^2 - 1) =
      (d:ℝ)*((r*(d - r):ℝ) / (d^2 - 1)):=by
  have hd1:1 < d:=by omega
  have hb:0 < (d^2 - 1:ℝ):=cast_sq_sub_one_pos d hd1
  field_simp [ne_of_gt hb]
  ring
private lemma fiducial_fourier_value_zero (d r:ℕ) (hr:0 < r) (hrd:r < d) :
    (r:ℝ)^2+(d^2 - 1)*((r*(d - r):ℝ) / (d^2 - 1)) =
      (d:ℝ)*r:=by
  have hd1:1 < d:=by omega
  have hb:0 < (d^2 - 1:ℝ):=cast_sq_sub_one_pos d hd1
  field_simp [ne_of_gt hb]
  ring
private lemma fiducial_fourier_value_ne_zero (d r:ℕ) (hr:0 < r) (hrd:r < d) :
    (r:ℝ)^2 - ((r*(d - r):ℝ) / (d^2 - 1)) =
      (d:ℝ)*((r*(r*d - 1):ℝ) / (d^2 - 1)):=by
  have hd1:1 < d:=by omega
  have hb:0 < (d^2 - 1:ℝ):=cast_sq_sub_one_pos d hd1
  field_simp [ne_of_gt hb]
  ring
private lemma fiducial_fourier_pattern (d r:ℕ) [NeZero d]
    (hr:0 < r) (hrd:r < d)
    (s:Fin d × Fin d) :
    whFourierTransform d
        (fun k => if k=0 then (r:ℂ) ^ 2
          else (((r*(d - r):ℝ) / (d ^ 2 - 1):ℝ):ℂ)) s =
      (d:ℂ)*(if s=0 then (r:ℂ)
        else (((r*(r*d - 1):ℝ) / (d ^ 2 - 1):ℝ):ℂ)):=by
  rw [whFourierTransform_ite_zero]
  by_cases hs:s=0
  · simp only [hs,ite_true]
    have h:=congrArg (fun x:ℝ => (x:ℂ))
      (fiducial_fourier_value_zero d r hr hrd)
    push_cast at h
    simpa using h
  · simp only [hs,ite_false]
    have h:=congrArg (fun x:ℝ => (x:ℂ))
      (fiducial_fourier_value_ne_zero d r hr hrd)
    push_cast at h
    simpa using h
private lemma WHCovariantFamily_pair_trace_translate
    (P:Matrix (Fin (d)) (Fin (d)) (ℂ)) (a p q:Fin d × Fin d) :
    (WHCovariantFamily P (a+p)*WHCovariantFamily P (a+q)).trace =
      (WHCovariantFamily P p*WHCovariantFamily P q).trace:=by
  let A:=WHCovariantFamily P p
  let B:=WHCovariantFamily P q
  have hA:WHCovariantFamily P (a+p) =
      displacementOperator d a*A*(displacementOperator d a).conjTranspose:=by
    exact (displacementOperator_conjugation_comp d a p P).symm
  have hB:WHCovariantFamily P (a+q) =
      displacementOperator d a*B*(displacementOperator d a).conjTranspose:=by
    exact (displacementOperator_conjugation_comp d a q P).symm
  rw [hA,hB]
  have hmul :
      (displacementOperator d a*A*(displacementOperator d a).conjTranspose) *
          (displacementOperator d a*B*(displacementOperator d a).conjTranspose) =
        displacementOperator d a*(A*B)*(displacementOperator d a).conjTranspose:=by
    simp only [Matrix.mul_assoc]
    rw [<- Matrix.mul_assoc (displacementOperator d a).conjTranspose (displacementOperator d a),
      conjTranspose_mul_displacementOperator,Matrix.one_mul]
  rw [hmul]
  simpa [WHCovariantFamily,A,B] using WHCovariantFamily_trace (A*B) a
private lemma WHCovariantFamily_pair_trace
    (P:Matrix (Fin (d)) (Fin (d)) (ℂ)) (p q:Fin d × Fin d) :
    (WHCovariantFamily P p*WHCovariantFamily P q).trace =
      (WHCovariantFamily P (-p+q)*P).trace:=by
  have h:=WHCovariantFamily_pair_trace_translate P (-p) p q
  rw [<- h,neg_add_cancel]
  change (WHCovariantFamily P ((0:Fin d),(0:Fin d)) *
      WHCovariantFamily P (-p+q)).trace=_
  rw [WHCovariantFamily_zero,Matrix.trace_mul_comm]
private lemma WHCovariantFamily_rank {r:ℕ}
    (P:Matrix (Fin (d)) (Fin (d)) (ℂ)) (hP:P.rank=r) (p:Fin d × Fin d) :
    (WHCovariantFamily P p).rank=r:=by
  rw [WHCovariantFamily,
    Matrix.rank_mul_eq_left_of_isUnit_det _ _
      (Matrix.isUnit_det_of_left_inverse (displacementOperator_mul_conjTranspose d p)),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _
      (Matrix.isUnit_det_of_left_inverse (conjTranspose_mul_displacementOperator d p)),hP]
lemma WHCovariantFamily_isRankRHProjector {r:ℕ} (P:Matrix (Fin (d)) (Fin (d)) (ℂ))
    (hP:IsRankRHProjector r P) (p:Fin d × Fin d) :
    IsRankRHProjector r (WHCovariantFamily P p):={
  isHProjector:={
    hermitian:=WHCovariantFamily_isHermitian P hP.isHProjector.hermitian p
    idempotent:=WHCovariantFamily_idempotent P hP.isHProjector.idempotent p
  }
  rank_eq:=WHCovariantFamily_rank P hP.rank_eq p
}
private lemma conjugation_correlation_eq_fourier
    {M:Matrix (Fin (d)) (Fin (d)) (ℂ)} (hM:M.IsHermitian) (p:Fin d × Fin d) :
    ((displacementOperator d p*M*(displacementOperator d p).conjTranspose)*M).trace =
      (d:ℂ)⁻¹*whFourierTransform d
        (fun k => (Complex.normSq (overlap M k):ℂ)) p:=by
  simpa [whFourierTransform,overlap,mul_comm] using
    displacementOperator_conjugation_correlation d hM p
private lemma overlap_zero (P:Matrix (Fin (d)) (Fin (d)) (ℂ)) :
    overlap P 0=P.trace:=by
  change overlap P ((0:Fin d),(0:Fin d))=P.trace
  simp [overlap,displacementOperator_zero,conjTranspose_one]
private lemma normSq_fourier_eq_d_mul_correlation
    (P:Matrix (Fin (d)) (Fin (d)) (ℂ)) (hP:P.IsHermitian) (s:Fin d × Fin d) :
    whFourierTransform d (fun k => (Complex.normSq (overlap P k):ℂ)) s =
      (d:ℂ)*(WHCovariantFamily P s*P).trace:=by
  have hdC:(d:ℂ) ≠ 0:=by exact_mod_cast NeZero.ne d
  have hcorrelation:=conjugation_correlation_eq_fourier hP s
  change (WHCovariantFamily P s*P).trace =
    (d:ℂ)⁻¹*whFourierTransform d
      (fun k => (Complex.normSq (overlap P k):ℂ)) s at hcorrelation
  calc
    whFourierTransform d (fun k => (Complex.normSq (overlap P k):ℂ)) s =
        (d:ℂ)*((d:ℂ)⁻¹*whFourierTransform d
          (fun k => (Complex.normSq (overlap P k):ℂ)) s):=by field_simp
    _=(d:ℂ)*(WHCovariantFamily P s*P).trace:=by rw [<- hcorrelation]
private lemma fiducial_correlation_iff_normSq_pattern
    (P:Matrix (Fin (d)) (Fin (d)) (ℂ)) (hP:P.IsHermitian)
    (r:ℕ) (hr:0 < r) (hrd:r < d) :
    (∀ s:Fin d × Fin d,
      (WHCovariantFamily P s*P).trace =
        if s=0 then (r:ℂ)
        else (((r*(r*d - 1):ℝ) / (d ^ 2 - 1):ℝ):ℂ)) <->
      ∀ k:Fin d × Fin d,
        (Complex.normSq (overlap P k):ℂ) =
          if k=0 then (r:ℂ) ^ 2
          else (((r*(d - r):ℝ) / (d ^ 2 - 1):ℝ):ℂ):=by
  constructor
  · intro hcorrelation
    let f:Fin d × Fin d -> ℂ :=
      fun k => (Complex.normSq (overlap P k):ℂ)
    let g:Fin d × Fin d -> ℂ :=
      fun k => if k=0 then (r:ℂ) ^ 2
        else (((r*(d - r):ℝ) / (d ^ 2 - 1):ℝ):ℂ)
    have hfg:f=g:=by
      apply whFourierTransform_injective d
      funext s
      calc
        whFourierTransform d f s =
            (d:ℂ)*(WHCovariantFamily P s*P).trace :=
          normSq_fourier_eq_d_mul_correlation P hP s
        _=(d:ℂ)*(if s=0 then (r:ℂ)
            else (((r*(r*d - 1):ℝ) / (d ^ 2 - 1):ℝ):ℂ)):=by
          rw [hcorrelation]
        _=whFourierTransform d g s:=(fiducial_fourier_pattern d r hr hrd s).symm
    exact congrFun hfg
  · intro hpattern s
    change ((displacementOperator d s*P*(displacementOperator d s).conjTranspose)*P).trace=_
    rw [conjugation_correlation_eq_fourier hP]
    rw [show (fun k => (Complex.normSq (overlap P k):ℂ)) =
        (fun k => if k=0 then (r:ℂ) ^ 2
          else (((r*(d - r):ℝ) / (d ^ 2 - 1):ℝ):ℂ)) from funext hpattern,
      fiducial_fourier_pattern d r hr hrd]
    have hdC:(d:ℂ) ≠ 0:=by exact_mod_cast NeZero.ne d
    field_simp
private lemma WHCovariantFamily_isRSIC_of_correlation {r:ℕ}
    (P:Matrix (Fin (d)) (Fin (d)) (ℂ)) (hP:IsRankRHProjector r P)
    (β:ℂ) (hβ:β ≠ (r:ℂ))
    (hcorrelation:∀ s:Fin d × Fin d,
      (WHCovariantFamily P s*P).trace=if s=0 then (r:ℂ) else β) :
    IsRSIC r (WHCovariantFamily P):=by
  have htraceP:P.trace=(r:ℂ):=hP.trace_eq
  have hequiangular:∀ p q:Fin d × Fin d,p ≠ q ->
      (WHCovariantFamily P p*WHCovariantFamily P q).trace=β:=by
    intro p q hpq
    rw [WHCovariantFamily_pair_trace]
    have hdiff:-p+q ≠ 0:=fun hzero => hpq (neg_add_eq_zero.mp hzero)
    rw [hcorrelation,if_neg hdiff]
  refine {
    isRankRHProjector:=WHCovariantFamily_isRankRHProjector P hP
    equiangular:=⟨β,hequiangular⟩
    distinct:=?_
  }
  intro p q heq
  by_contra hpq
  have htrace:=hequiangular p q hpq
  rw [heq,<- sq,WHCovariantFamily_idempotent P hP.isHProjector.idempotent q,
    WHCovariantFamily_trace,htraceP] at htrace
  exact hβ htrace.symm
private lemma fiducial_overlap_normSq_pos (d r:ℕ) (hr:0 < r) (hrd:r < d) :
    0 < (r*(d - r):ℝ) / (d ^ 2 - 1):=by
  have hd1:1 < d:=by omega
  exact div_pos
    (mul_pos (by exact_mod_cast hr) (sub_pos.mpr (by exact_mod_cast hrd)))
    (cast_sq_sub_one_pos d hd1)
private lemma fiducial_correlation_value_lt_rank (d r:ℕ)
    (hr:0 < r) (hrd:r < d) :
    (r*(r*d - 1):ℝ) / (d ^ 2 - 1) < (r:ℝ):=by
  have hgap:=rsic_alpha_gap d r hr hrd
  have hdR:0 < (d:ℝ):=by exact_mod_cast lt_trans hr hrd
  nlinarith [mul_pos hdR (fiducial_overlap_normSq_pos d r hr hrd)]
theorem fiducial_normSq_condition (r:ℕ) (P₀:Matrix (Fin (d)) (Fin (d)) (ℂ))
    (hproj:IsRankRHProjector r P₀) (hr:0 < r) (hrd:r < d) :
    IsFiducial r P₀ <->
      ∀ k:Fin d × Fin d,
        (Complex.normSq (overlap P₀ k):ℂ) =
          if k=0 then (r:ℂ) ^ 2
          else (((r*(d - r):ℝ) / (d ^ 2 - 1):ℝ):ℂ):=by
  have hd1:1 < d:=by omega
  rw [<- fiducial_correlation_iff_normSq_pattern P₀ hproj.isHProjector.hermitian
    r hr hrd]
  constructor
  · intro hfid s
    by_cases hs:s=0
    · subst s
      simp only [ite_true]
      rw [show WHCovariantFamily P₀ (0:Fin d × Fin d)=P₀ by
        change WHCovariantFamily P₀ ((0,0):Fin d × Fin d)=P₀
        exact WHCovariantFamily_zero P₀]
      rw [<- sq,hproj.isHProjector.idempotent,hproj.trace_eq]
    · have hsic:=rsic_trace_formula r hd1 (WHCovariantFamily P₀) hfid.isRSIC s 0
      rw [if_neg hs] at hsic
      rw [show WHCovariantFamily P₀ (0:Fin d × Fin d)=P₀ by
        change WHCovariantFamily P₀ ((0,0):Fin d × Fin d)=P₀
        exact WHCovariantFamily_zero P₀] at hsic
      simp only [hs,ite_false]
      rw [hsic]
      push_cast
      rfl
  · intro hcorrelation
    exact ⟨hproj,WHCovariantFamily_isRSIC_of_correlation P₀ hproj _
      (by exact_mod_cast (fiducial_correlation_value_lt_rank d r hr hrd).ne) hcorrelation⟩
theorem fiducial_condition (r:ℕ) (P₀:Matrix (Fin (d)) (Fin (d)) (ℂ))
    (hproj:IsRankRHProjector r P₀) (hr:0 < r) (hrd:r < d) :
    IsFiducial r P₀ <->
      ∀ p:Fin d × Fin d,p ≠ (0,0) ->
        ‖overlap P₀ p‖=Real.sqrt ((r*(d - r):ℝ) / (d ^ 2 - 1)):=by
  rw [fiducial_normSq_condition r P₀ hproj hr hrd]
  have hc:=fiducial_overlap_normSq_pos d r hr hrd
  constructor
  · intro hpattern p hp
    apply (norm_eq_sqrt_iff_normSq_eq (overlap P₀ p) _ hc.le).2
    have hp0:p ≠ (0:Fin d × Fin d):=by
      change p ≠ ((0,0):Fin d × Fin d)
      exact hp
    exact Complex.ofReal_injective (by simpa [hp0] using hpattern p)
  · intro hnorm k
    by_cases hk:k=0
    · subst k
      simp only [ite_true]
      rw [overlap_zero,hproj.trace_eq]
      norm_num [Complex.normSq_eq_norm_sq]
    · simp only [hk,ite_false]
      change k ≠ ((0,0):Fin d × Fin d) at hk
      exact congrArg (fun x:ℝ => (x:ℂ))
        ((norm_eq_sqrt_iff_normSq_eq (overlap P₀ k) _ hc.le).mp (hnorm k hk))
theorem isFiducial_of_overlap_norm (r:ℕ) (P₀:Matrix (Fin (d)) (Fin (d)) (ℂ))
    (hproj:IsRankRHProjector r P₀) (hr:0 < r) (hrd:r < d)
    (hnorm:∀ p:Fin d × Fin d,p ≠ (0,0) ->
      ‖overlap P₀ p‖=Real.sqrt ((r*(d - r):ℝ) / (d ^ 2 - 1))) :
    IsFiducial r P₀ :=
  (fiducial_condition r P₀ hproj hr hrd).mpr hnorm
end SIC
end
end
section -- SICs.Quantum.GaloisAction
noncomputable section
namespace SIC
open scoped MatrixGroups
theorem exists_galoisExponent (d:ℕ) [NeZero d] (g:ComplexGaloisAutomorphism) :
    ∃ k:ℕ,k < dbar d /\ Nat.Coprime k (dbar d) /\
      g (displacementPhase d)=displacementPhase d ^ k:=by
  have hprim:=displacementPhase_isPrimitiveRoot d
  have hpow:g (displacementPhase d) ^ dbar d=1:=by
    rw [<- map_pow,displacementPhase_pow_dbar,map_one]
  obtain ⟨k,hk,hkeq⟩:=hprim.eq_pow_of_pow_eq_one hpow
  refine ⟨k,hk,?_,hkeq.symm⟩
  have hgprim:IsPrimitiveRoot (g (displacementPhase d)) (dbar d) :=
    hprim.map_of_injective g.injective
  rw [<- hkeq] at hgprim
  exact (hprim.pow_iff_coprime (Nat.pos_of_ne_zero (dbar_ne_zero d)) k).mp hgprim
public def galoisExponent (d:ℕ) [NeZero d] (g:ComplexGaloisAutomorphism):ℕ :=
  (exists_galoisExponent d g).choose
lemma galoisExponent_coprime (d:ℕ) [NeZero d] (g:ComplexGaloisAutomorphism) :
    Nat.Coprime (galoisExponent d g) (dbar d) :=
  (exists_galoisExponent d g).choose_spec.2.1
@[simp]
lemma map_displacementPhase (d:ℕ) [NeZero d] (g:ComplexGaloisAutomorphism) :
    g (displacementPhase d)=displacementPhase d ^ galoisExponent d g :=
  (exists_galoisExponent d g).choose_spec.2.2
lemma map_displacementPhase_zpow (d:ℕ) [NeZero d] (g:ComplexGaloisAutomorphism) (m:ℤ) :
    g (displacementPhase d ^ m)=displacementPhase d ^ ((galoisExponent d g:ℤ)*m):=by
  rw [map_zpow₀,map_displacementPhase,
    <- zpow_natCast (displacementPhase d) (galoisExponent d g),<- _root_.zpow_mul]
@[simp]
lemma map_standardRoot (d:ℕ) [NeZero d] (g:ComplexGaloisAutomorphism) :
    g (standardRoot d)=standardRoot d ^ galoisExponent d g:=by
  rw [<- displacementPhase_sq,map_pow,map_displacementPhase,<- pow_mul,<- pow_mul,Nat.mul_comm]
variable {n:Type*} [Fintype n] [DecidableEq n]
lemma mapMatrix_smul (g:ComplexGaloisAutomorphism) (c:ℂ) (M:Matrix n n ℂ) :
    g.mapMatrix (c • M)=g c • g.mapMatrix M:=by
  ext i j
  simp [AlgEquiv.mapMatrix_apply]
theorem mapMatrix_sq_eq_self (g:ComplexGaloisAutomorphism) {M:Matrix n n ℂ}
    (h:M ^ 2=M):g.mapMatrix M ^ 2=g.mapMatrix M:=by
  rw [<- map_pow,h]
theorem trace_mapMatrix (g:ComplexGaloisAutomorphism) (M:Matrix n n ℂ) :
    (g.mapMatrix M).trace=g M.trace :=
  (AddMonoidHom.map_trace g M).symm
@[simp]
lemma mapMatrix_shiftOperator (d:ℕ) [NeZero d] (g:ComplexGaloisAutomorphism) :
    (shiftOperator d).map g=shiftOperator d:=by
  ext i j
  simp only [Matrix.map_apply,shiftOperator]
  split_ifs <;> simp
@[simp]
lemma mapMatrix_phaseOperator (d:ℕ) [NeZero d] (g:ComplexGaloisAutomorphism) :
    (phaseOperator d).map g=phaseOperator d ^ galoisExponent d g:=by
  rw [phaseOperator,Matrix.diagonal_pow,Matrix.diagonal_map (by simp)]
  congr 1
  funext j
  simp only [Pi.pow_apply]
  rw [map_pow,map_standardRoot,<- pow_mul,<- pow_mul,Nat.mul_comm]
public def galoisIndexMatrix (k:ℕ):Matrix (Fin (2)) (Fin (2)) (ℤ) :=
  !![1,0;0,(k:ℤ)]
@[simp]
lemma galoisIndexMatrix_det (k:ℕ):(galoisIndexMatrix k).det=(k:ℤ):=by
  simp [galoisIndexMatrix,Matrix.det_fin_two]
lemma galoisIndexMatrix_mulVec (k:ℕ) (p:IntPhaseSpace) :
    (galoisIndexMatrix k).mulVec p=![p 0,(k:ℤ)*p 1]:=by
  funext i
  fin_cases i <;>
    simp [galoisIndexMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
theorem mapMatrix_integerDisplacement (d:ℕ) [NeZero d] (g:ComplexGaloisAutomorphism)
    (p:IntPhaseSpace) :
    g.mapMatrix (integerDisplacement d p) =
      integerDisplacement d ((galoisIndexMatrix (galoisExponent d g)).mulVec p):=by
  set k:=galoisExponent d g with hk
  set a:=(intToFin d (p 0)).val with ha
  set b:=(intToFin d (p 1)).val with hb
  have hacast:((a:ℕ):ZMod d)=((p 0:ℤ):ZMod d):=by rw [ha,intToFin_cast]
  have hbcast:((b:ℕ):ZMod d)=((p 1:ℤ):ZMod d):=by rw [hb,intToFin_cast]
  have hL:g.mapMatrix (integerDisplacement d p) =
      displacementPhase d ^ ((k:ℤ)*(p 0*p 1)) •
        (shiftOperator d ^ a*phaseOperator d ^ (k*b)):=by
    rw [integerDisplacement_eq_smul d p a b hacast hbcast,mapMatrix_smul,
      map_displacementPhase_zpow,map_mul,map_pow,map_pow]
    simp only [AlgEquiv.mapMatrix_apply]
    rw [mapMatrix_shiftOperator,mapMatrix_phaseOperator,<- hk,<- pow_mul]
  have hR:integerDisplacement d ((galoisIndexMatrix k).mulVec p) =
      displacementPhase d ^ (p 0*((k:ℤ)*p 1)) •
        (shiftOperator d ^ a*phaseOperator d ^ (k*b)):=by
    rw [galoisIndexMatrix_mulVec]
    refine (integerDisplacement_eq_smul d _ a (k*b) ?_ ?_).trans ?_
    · simpa using hacast
    · push_cast
      simpa using congrArg (fun z:ZMod d => (k:ZMod d)*z) hbcast
    · simp
  rw [hL,hR]
  congr 2
  ring
lemma galoisIndexMatrix_det_isCoprime (d:ℕ) [NeZero d] (g:ComplexGaloisAutomorphism) :
    IsCoprime ((galoisIndexMatrix (galoisExponent d g)).det) (dbar d:ℤ):=by
  rw [galoisIndexMatrix_det]
  exact Nat.isCoprime_iff_coprime.mpr (galoisExponent_coprime d g)
public def galoisExponentInv (d:ℕ) [NeZero d] (g:ComplexGaloisAutomorphism):ℕ :=
  ((galoisExponent d g:ZMod (dbar d))⁻¹).val
lemma galoisExponent_mul_galoisExponentInv (d:ℕ) [NeZero d] (g:ComplexGaloisAutomorphism) :
    ((galoisExponent d g:ℕ):ZMod (dbar d))*((galoisExponentInv d g:ℕ):ZMod (dbar d))
      = 1:=by
  rw [galoisExponentInv,ZMod.natCast_val,ZMod.cast_id]
  exact ZMod.coe_mul_inv_eq_one _ (galoisExponent_coprime d g)
lemma galoisExponentInv_coprime (d:ℕ) [NeZero d] (g:ComplexGaloisAutomorphism) :
    Nat.Coprime (galoisExponentInv d g) (dbar d):=by
  refine (ZMod.isUnit_iff_coprime _ _).mp
    (IsUnit.of_mul_eq_one ((galoisExponent d g:ℕ):ZMod (dbar d)) ?_)
  rw [mul_comm]
  exact galoisExponent_mul_galoisExponentInv d g
public def galoisInverseIndexMatrix (d:ℕ) [NeZero d] (g:ComplexGaloisAutomorphism) :
    Matrix (Fin (2)) (Fin (2)) (ℤ) :=
  galoisIndexMatrix (galoisExponentInv d g)
lemma galoisInverseIndexMatrix_det_isCoprime (d:ℕ) [NeZero d]
    (g:ComplexGaloisAutomorphism) :
    IsCoprime ((galoisInverseIndexMatrix d g).det) (dbar d:ℤ):=by
  rw [galoisInverseIndexMatrix,galoisIndexMatrix_det]
  exact Nat.isCoprime_iff_coprime.mpr (galoisExponentInv_coprime d g)
lemma galoisInverseIndexMatrix_mulVec_mulVec (d:ℕ) [NeZero d]
    (g:ComplexGaloisAutomorphism) (p:IntPhaseSpace) :
    intPhaseSpaceMod (dbar d)
        (Matrix.mulVec (galoisInverseIndexMatrix d g)
          (Matrix.mulVec (galoisIndexMatrix (galoisExponent d g)) p)) =
      intPhaseSpaceMod (dbar d) p:=by
  rw [galoisInverseIndexMatrix,galoisIndexMatrix_mulVec,galoisIndexMatrix_mulVec]
  funext i
  fin_cases i
  · simp [intPhaseSpaceMod]
  · have h:=galoisExponent_mul_galoisExponentInv d g
    simp only [intPhaseSpaceMod,Matrix.cons_val_one,Fin.mk_one]
    push_cast
    calc ((galoisExponentInv d g:ℕ):ZMod (dbar d)) *
          (((galoisExponent d g:ℕ):ZMod (dbar d))*(p 1:ZMod (dbar d)))
        = (((galoisExponent d g:ℕ):ZMod (dbar d)) *
            ((galoisExponentInv d g:ℕ):ZMod (dbar d)))*(p 1:ZMod (dbar d)):=by ring
      _=(p 1:ZMod (dbar d)):=by rw [h,one_mul]
end SIC
end
end
section -- SICs.Ghost.Live
noncomputable section
open scoped MatrixGroups
namespace SIC
public def LiveConversionCondition {d:ℕ} (s:GhostFiducialData d)
    (g:ComplexGaloisAutomorphism):Prop :=
  ∀ p:IntPhaseSpace,intPhaseSpaceMod d p ≠ 0 ->
    ‖g (s.normalizedCoefficient p)‖=1
public def liveNormalizedCoefficient (d:ℕ) [NeZero d] (s:GhostFiducialData d)
    (g:ComplexGaloisAutomorphism) (p:IntPhaseSpace):ℂ :=
  g (s.normalizedCoefficient (Matrix.mulVec (galoisInverseIndexMatrix d g) p))
theorem liveNormalizedCoefficient_mulVec (d:ℕ) [NeZero d] (s:GhostFiducialData d)
    (g:ComplexGaloisAutomorphism) (p:IntPhaseSpace) :
    liveNormalizedCoefficient d s g
        (Matrix.mulVec (galoisIndexMatrix (galoisExponent d g)) p) =
      g (s.normalizedCoefficient p):=by
  rw [liveNormalizedCoefficient]
  exact congrArg g (s.normalizedCoefficient_dbar_periodic
    (galoisInverseIndexMatrix_mulVec_mulVec d g p))
theorem IsGhostOverlapQuasiperiodic.liveNormalizedCoefficient_quasiperiodic
    {d:ℕ} [NeZero d]
    (s:GhostFiducialData d)
    (hs:IsGhostOverlapQuasiperiodic d s.normalizedCoefficient)
    (g:ComplexGaloisAutomorphism) :
    IsGhostOverlapQuasiperiodic d (liveNormalizedCoefficient d s g):=by
  intro p p' hmod hp
  set H':=galoisInverseIndexMatrix d g with hH'
  have hmod':intPhaseSpaceMod d (Matrix.mulVec H' p') =
      intPhaseSpaceMod d (Matrix.mulVec H' p) :=
    intPhaseSpaceMod_matrix_mulVec_eq H' hmod
  have hp':intPhaseSpaceMod d (Matrix.mulVec H' p) ≠ 0 :=
    intPhaseSpaceMod_matrix_mulVec_ne_zero H'
      (galoisInverseIndexMatrix_det_isCoprime d g) hp
  have hqp:=hs _ _ hmod' hp'
  rw [intSymplecticForm_matrix_mulVec] at hqp
  rw [liveNormalizedCoefficient,liveNormalizedCoefficient,hqp,map_mul,
    map_displacementPhase_zpow]
  congr 1
  refine displacementPhase_zpow_eq_of_dbar_dvd_sub ?_
  have hdvd:(dbar d:ℤ) ∣ ((galoisExponent d g:ℤ)*H'.det - 1):=by
    have h:=galoisExponent_mul_galoisExponentInv d g
    rw [hH',galoisInverseIndexMatrix,galoisIndexMatrix_det]
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ (dbar d)).mp ?_
    push_cast
    rw [sub_eq_zero,h]
  obtain ⟨t,ht⟩:=hdvd
  refine ⟨t*intSymplecticForm p' p,?_⟩
  have:(galoisExponent d g:ℤ)*(H'.det*intSymplecticForm p' p) -
      intSymplecticForm p' p =
      ((galoisExponent d g:ℤ)*H'.det - 1)*intSymplecticForm p' p:=by
    ring
  rw [this,ht]
  ring
theorem IsGhostOverlapQuasiperiodic.liveSummand_respectsResidues {d:ℕ} [NeZero d]
    (s:GhostFiducialData d)
    (hs:IsGhostOverlapQuasiperiodic d s.normalizedCoefficient)
    (g:ComplexGaloisAutomorphism) :
    RespectsPhaseSpaceResiduesAwayFromZero d
      (fun p => liveNormalizedCoefficient d s g p • integerDisplacement d p):=by
  have hqp:=hs.liveNormalizedCoefficient_quasiperiodic s g
  have h:=hqp.rawTwistedNormalizedGhostSummand_respectsResidues
    (1:Matrix (Fin (2)) (Fin (2)) (ℤ)) (by simpa using isCoprime_one_left)
  intro p p' hmod hp
  have:=h p p' hmod hp
  simpa only [rawTwistedNormalizedGhostSummand,Matrix.one_mulVec] using this
theorem IsGhostFiducialWith.mapMatrix_eq_mulVec_sum {d r:ℕ} [NeZero d]
    {P:Matrix (Fin (d)) (Fin (d)) (ℂ)} {s:GhostFiducialData d}
    (hP:IsGhostFiducialWith r P s) (g:ComplexGaloisAutomorphism)
    (I:PhaseSpaceTransversal d) :
    g.mapMatrix P =
      ((r:ℂ) / (d:ℂ)) • 1 +
        g (ghostFiducialPrefactor d r:ℂ) •
          ∑ q:PhaseSpaceMod d,if q=0 then 0 else
            g (s.normalizedCoefficient (I.repr q)) •
              integerDisplacement d
                (Matrix.mulVec (galoisIndexMatrix (galoisExponent d g)) (I.repr q)):=by
  have h1:g ((r:ℂ) / (d:ℂ)) •
      g.mapMatrix (1:Matrix (Fin (d)) (Fin (d)) (ℂ)) =
      ((r:ℂ) / (d:ℂ)) • (1:Matrix (Fin (d)) (Fin (d)) (ℂ)):=by
    simp
  have h2:∀ q:PhaseSpaceMod d,
      g.mapMatrix (if q=0 then 0 else
        s.overlaps.normalized (s.twistedIndex (I.repr q)) •
          integerDisplacement d (I.repr q)) =
        if q=0 then 0 else
          g (s.normalizedCoefficient (I.repr q)) •
            integerDisplacement d
              (Matrix.mulVec (galoisIndexMatrix (galoisExponent d g)) (I.repr q)):=by
    intro q
    by_cases hq:q=0
    · simp [hq]
    · rw [if_neg hq,if_neg hq,RCLike.real_smul_eq_coe_smul (K:=ℂ),mapMatrix_smul,
        mapMatrix_integerDisplacement]
      rfl
  rw [hP.expansion I,ghostFiducialMatrix,map_add,
    RCLike.real_smul_eq_coe_smul (K:=ℂ),mapMatrix_smul,mapMatrix_smul,map_sum,h1,
    Finset.sum_congr rfl (fun q _ => h2 q)]
  rfl
theorem IsGhostFiducialWith.mapMatrix_eq_live_sum {d r:ℕ} [NeZero d]
    {P:Matrix (Fin (d)) (Fin (d)) (ℂ)} {s:GhostFiducialData d}
    (hP:IsGhostFiducialWith r P s)
    (hs:IsGhostOverlapQuasiperiodic d s.normalizedCoefficient)
    (g:ComplexGaloisAutomorphism) (I:PhaseSpaceTransversal d) :
    g.mapMatrix P =
      ((r:ℂ) / (d:ℂ)) • 1 +
        g (ghostFiducialPrefactor d r:ℂ) •
          ∑ q:PhaseSpaceMod d,if q=0 then 0 else
            liveNormalizedCoefficient d s g (I.repr q) •
              integerDisplacement d (I.repr q):=by
  rw [hP.mapMatrix_eq_mulVec_sum g I]
  congr 2
  refine Eq.trans ?_
    (sum_transversal_mulVec_eq_of_respectsResidues
      (fun p => liveNormalizedCoefficient d s g p • integerDisplacement d p)
      (hs.liveSummand_respectsResidues s g)
      (galoisIndexMatrix (galoisExponent d g)) (galoisIndexMatrix_det_isCoprime d g) I)
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq:q=0
  · simp [hq]
  · rw [if_neg hq,if_neg hq,liveNormalizedCoefficient_mulVec]
theorem map_normalizedCoefficient_mul_neg {d:ℕ} [NeZero d]
    (s:GhostFiducialData d) (g:ComplexGaloisAutomorphism)
    (p:IntPhaseSpace) (hp:intPhaseSpaceMod d p ≠ 0) :
    g (s.normalizedCoefficient p)*g (s.normalizedCoefficient (-p))=1:=by
  rw [<- map_mul,s.normalizedCoefficient_mul_neg p hp,map_one]
theorem map_normalizedCoefficient_neg_eq_conj {d:ℕ} [NeZero d]
    (s:GhostFiducialData d) (g:ComplexGaloisAutomorphism)
    (p:IntPhaseSpace) (hp:intPhaseSpaceMod d p ≠ 0)
    (hg:‖g (s.normalizedCoefficient p)‖=1) :
    g (s.normalizedCoefficient (-p))=starRingEnd ℂ (g (s.normalizedCoefficient p)):=by
  have hmul:=map_normalizedCoefficient_mul_neg s g p hp
  rw [eq_inv_of_mul_eq_one_right hmul,Complex.inv_eq_conj hg]
theorem LiveConversionCondition.norm_liveNormalizedCoefficient {d:ℕ} [NeZero d]
    {s:GhostFiducialData d} {g:ComplexGaloisAutomorphism}
    (hg:LiveConversionCondition s g) (p:IntPhaseSpace)
    (hp:intPhaseSpaceMod d p ≠ 0) :
    ‖liveNormalizedCoefficient d s g p‖=1 :=
  hg _ (intPhaseSpaceMod_matrix_mulVec_ne_zero _
    (galoisInverseIndexMatrix_det_isCoprime d g) hp)
theorem LiveConversionCondition.liveNormalizedCoefficient_neg {d:ℕ} [NeZero d]
    {s:GhostFiducialData d} {g:ComplexGaloisAutomorphism}
    (hg:LiveConversionCondition s g) (p:IntPhaseSpace)
    (hp:intPhaseSpaceMod d p ≠ 0) :
    liveNormalizedCoefficient d s g (-p) =
      starRingEnd ℂ (liveNormalizedCoefficient d s g p):=by
  have hp':intPhaseSpaceMod d
      (Matrix.mulVec (galoisInverseIndexMatrix d g) p) ≠ 0 :=
    intPhaseSpaceMod_matrix_mulVec_ne_zero _
      (galoisInverseIndexMatrix_det_isCoprime d g) hp
  rw [liveNormalizedCoefficient,liveNormalizedCoefficient,Matrix.mulVec_neg]
  exact map_normalizedCoefficient_neg_eq_conj s g _ hp' (hg _ hp')
theorem ghostFiducialPrefactor_sq_eq_ratCast (d r:ℕ) (hr:0 < r) (hrd:r < d) :
    ((ghostFiducialPrefactor d r:ℝ):ℂ) ^ 2 =
      (((((r:ℚ)*((d:ℚ) - (r:ℚ))) /
        ((d:ℚ) ^ 2*((d:ℚ) ^ 2 - 1))):ℚ):ℂ):=by
  rw [ghostFiducialPrefactor,<- Complex.ofReal_pow,
    Real.sq_sqrt (Real.sqrt_pos.mp (ghostFiducialPrefactor_pos hr hrd)).le]
  push_cast
  ring
theorem isSelfAdjoint_map_ghostFiducialPrefactor (d r:ℕ) (hr:0 < r) (hrd:r < d)
    (g:ComplexGaloisAutomorphism) :
    IsSelfAdjoint (g (ghostFiducialPrefactor d r:ℂ)):=by
  have hreal:IsSelfAdjoint (ghostFiducialPrefactor d r:ℂ) :=
    isSelfAdjoint_iff.mpr (Complex.conj_ofReal _)
  rcases map_eq_self_or_neg_of_sq_eq_ratCast g
      (ghostFiducialPrefactor_sq_eq_ratCast d r hr hrd) with h | h <;> rw [h]
  · exact hreal
  · exact hreal.neg
theorem norm_map_ghostFiducialPrefactor_mul_dimension (d r:ℕ)
    (hr:0 < r) (hrd:r < d) (g:ComplexGaloisAutomorphism) :
    ‖g (ghostFiducialPrefactor d r:ℂ)‖*(d:ℝ) =
      Real.sqrt ((r*(d - r):ℝ) / (d ^ 2 - 1)):=by
  rw [norm_map_eq_of_sq_eq_ratCast g
      (ghostFiducialPrefactor_sq_eq_ratCast d r hr hrd),
    Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (ghostFiducialPrefactor_pos hr hrd).le,ghostFiducialPrefactor_eq_div]
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_trans hr hrd)))
theorem IsGhostFiducialWith.mapMatrix_isHermitian {d r:ℕ} [NeZero d]
    {P:Matrix (Fin (d)) (Fin (d)) (ℂ)} {s:GhostFiducialData d}
    (hP:IsGhostFiducialWith r P s)
    (g:ComplexGaloisAutomorphism) (hg:LiveConversionCondition s g)
    (hr:0 < r) (hrd:r < d) :
    (g.mapMatrix P).IsHermitian:=by
  have hs:=hP.normalizedCoefficient_quasiperiodic hr hrd
  let I:=canonicalPhaseSpaceTransversal d
  have hS:(∑ q:PhaseSpaceMod d,if q=0 then 0 else
      liveNormalizedCoefficient d s g (I.repr q) •
        integerDisplacement d (I.repr q)).IsHermitian :=
    isHermitian_transversal_sum_of_conj_symm _
      (hs.liveSummand_respectsResidues s g)
      (fun p hp => hg.liveNormalizedCoefficient_neg p hp) I
  have hA:(((r:ℂ) / (d:ℂ)) •
      (1:Matrix (Fin (d)) (Fin (d)) (ℂ))).IsHermitian :=
    Matrix.isHermitian_one.smul (isSelfAdjoint_iff.mpr (by norm_num))
  have hB:=hS.smul (isSelfAdjoint_map_ghostFiducialPrefactor d r hr hrd g)
  rw [hP.mapMatrix_eq_live_sum hs g I]
  exact hA.add hB
theorem IsGhostFiducialWith.mapMatrix_sq_eq_self {d r:ℕ} [NeZero d]
    {P:Matrix (Fin (d)) (Fin (d)) (ℂ)} {s:GhostFiducialData d}
    (hP:IsGhostFiducialWith r P s) (g:ComplexGaloisAutomorphism) :
    g.mapMatrix P ^ 2=g.mapMatrix P :=
  SIC.mapMatrix_sq_eq_self g hP.idempotent
theorem IsGhostFiducialWith.trace_mapMatrix {d r:ℕ} [NeZero d]
    {P:Matrix (Fin (d)) (Fin (d)) (ℂ)} {s:GhostFiducialData d}
    (hP:IsGhostFiducialWith r P s) (g:ComplexGaloisAutomorphism) :
    (g.mapMatrix P).trace=(r:ℂ):=by
  rw [SIC.trace_mapMatrix,hP.expansion (canonicalPhaseSpaceTransversal d),
    trace_ghostFiducialMatrix]
  simp
theorem IsGhostFiducialWith.rank_mapMatrix {d r:ℕ} [NeZero d]
    {P:Matrix (Fin (d)) (Fin (d)) (ℂ)} {s:GhostFiducialData d}
    (hP:IsGhostFiducialWith r P s) (g:ComplexGaloisAutomorphism) :
    (g.mapMatrix P).rank=r :=
  rank_eq_of_idempotent_of_trace _ (hP.mapMatrix_sq_eq_self g) (hP.trace_mapMatrix g)
theorem IsGhostFiducialWith.overlap_mapMatrix {d r:ℕ} [NeZero d]
    {P:Matrix (Fin (d)) (Fin (d)) (ℂ)} {s:GhostFiducialData d}
    (hP:IsGhostFiducialWith r P s)
    (hs:IsGhostOverlapQuasiperiodic d s.normalizedCoefficient)
    (g:ComplexGaloisAutomorphism) (p:Fin d × Fin d) (hp:p ≠ 0) :
    overlap (g.mapMatrix P) p =
      g (ghostFiducialPrefactor d r:ℂ) *
        ((d:ℂ)*liveNormalizedCoefficient d s g (finPhaseSpaceToInt p)):=by
  let I:=canonicalPhaseSpaceTransversal d
  have h0:((((r:ℂ) / (d:ℂ)) • (1:Matrix (Fin (d)) (Fin (d)) (ℂ))) *
      (displacementOperator d p).conjTranspose).trace=0:=by
    rw [Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul,Matrix.trace_conjTranspose,
      trace_displacementOperator]
    simp [hp]
  rw [overlap,hP.mapMatrix_eq_live_sum hs g I,Matrix.add_mul,Matrix.trace_add,h0,zero_add,
    Matrix.smul_mul,Matrix.trace_smul,
    trace_transversal_sum_mul_conjTranspose _
      (hs.liveSummand_respectsResidues s g) I p hp,smul_eq_mul]
theorem IsGhostFiducialWith.norm_overlap_mapMatrix {d r:ℕ} [NeZero d]
    {P:Matrix (Fin (d)) (Fin (d)) (ℂ)} {s:GhostFiducialData d}
    (hP:IsGhostFiducialWith r P s)
    (g:ComplexGaloisAutomorphism) (hg:LiveConversionCondition s g)
    (hr:0 < r) (hrd:r < d) (p:Fin d × Fin d) (hp:p ≠ 0) :
    ‖overlap (g.mapMatrix P) p‖ =
      Real.sqrt ((r*(d - r):ℝ) / (d ^ 2 - 1)):=by
  have hs:=hP.normalizedCoefficient_quasiperiodic hr hrd
  have hmod:intPhaseSpaceMod d (finPhaseSpaceToInt p) ≠ 0:=by
    intro h
    refine hp ?_
    rw [<- intPhaseSpaceToFin_finPhaseSpaceToInt d p,intPhaseSpaceToFin_eq_zero_iff]
    exact h
  rw [hP.overlap_mapMatrix hs g p hp,norm_mul,norm_mul,
    hg.norm_liveNormalizedCoefficient _ hmod,Complex.norm_natCast,mul_one,
    norm_map_ghostFiducialPrefactor_mul_dimension d r hr hrd g]
theorem IsGhostFiducialWith.mapMatrix_isFiducial {d r:ℕ} [NeZero d]
    {P:Matrix (Fin (d)) (Fin (d)) (ℂ)} {s:GhostFiducialData d}
    (hP:IsGhostFiducialWith r P s)
    (g:ComplexGaloisAutomorphism) (hg:LiveConversionCondition s g)
    (hr:0 < r) (hrd:r < d) :
    IsFiducial r (g.mapMatrix P):=by
  refine isFiducial_of_overlap_norm r _
    ⟨⟨hP.mapMatrix_isHermitian g hg hr hrd,hP.mapMatrix_sq_eq_self g⟩,
      hP.rank_mapMatrix g⟩ hr hrd ?_
  intro p hp
  exact hP.norm_overlap_mapMatrix g hg hr hrd p hp
end SIC
end
end
section -- SICs.Principal.Construction.Live
noncomputable section
open scoped MatrixGroups
namespace SIC
public def principalLiveUnitModulus:Prop :=
  ∀ d:RankOneDimension,
    ∃ g:ComplexGaloisAutomorphism,
      ∀ p:IntPhaseSpace,intPhaseSpaceMod d p ≠ 0 ->
        ‖g (principalNormGhostOverlap d p)‖=1
private lemma principal_normalizedCoefficient (d:RankOneDimension) (p:IntPhaseSpace) :
    (principalGhostFiducialData d).normalizedCoefficient p =
      principalNormGhostOverlap d p:=by
  rw [<- principalGhostFiducialData_integerPullback d]
  simp [GhostFiducialData.normalizedCoefficient,GhostOverlapData.integerPullback,
    GhostFiducialData.twistedIndex,principalGhostFiducialData]
public def principalLiveCandidate (d:RankOneDimension) (g:ComplexGaloisAutomorphism) :
    Matrix (Fin (d)) (Fin (d)) (ℂ) :=
  g.mapMatrix (principalGhostCandidate d)
theorem principalLiveCandidate_isFiducial (d:RankOneDimension)
    (g:ComplexGaloisAutomorphism)
    (hidem:principalGhostCandidate d ^ 2=principalGhostCandidate d)
    (hg:∀ p:IntPhaseSpace,intPhaseSpaceMod d p ≠ 0 ->
      ‖g (principalNormGhostOverlap d p)‖=1) :
    IsFiducial 1 (principalLiveCandidate d g):=by
  have hghost:=principalGhostCandidate_isGhostFiducialWith d hidem
  have hlive:LiveConversionCondition (principalGhostFiducialData d) g:=by
    intro p hp
    rw [principal_normalizedCoefficient d]
    exact hg p hp
  simpa only [principalLiveCandidate] using
    hghost.mapMatrix_isFiducial g hlive one_pos (by omega)
theorem exists_rankOneFiducialAboveThree
    (hidem:∀ d:RankOneDimension,
      principalGhostCandidate d ^ 2=principalGhostCandidate d)
    (hlive:principalLiveUnitModulus) (d:ℕ) (hd:d > 3) :
    haveI:NeZero d:=⟨by omega⟩
    ∃ P₀:Matrix (Fin (d)) (Fin (d)) (ℂ),IsFiducial 1 P₀:=by
  let _:NeZero d:=⟨by omega⟩
  obtain ⟨g,hg⟩:=hlive ⟨d,hd⟩
  exact ⟨principalLiveCandidate ⟨d,hd⟩ g,
    principalLiveCandidate_isFiducial ⟨d,hd⟩ g (hidem ⟨d,hd⟩) hg⟩
end SIC
end
end
section -- SICs.Principal.Construction.ShiftSymmetry
noncomputable section
open scoped MatrixGroups
namespace SIC
lemma principalSFPhase_of_mod_eq_zero (d:RankOneDimension)
    (p:IntPhaseSpace) (hp:intPhaseSpaceMod d p=0) :
    (principalRankOneAdmissibleTuple d).sfPhase (principalA d) p =
      (principalRankOneAdmissibleTuple d).sfPhase (principalA d) 0:=by
  have hcan:canonicalIntPhaseSpaceRep d p=0:=by
    funext i
    have hzero:((p i:ZMod d))=0:=congrFun hp i
    have hdvd:(d:ℤ) ∣ p i:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp hzero
    exact Int.emod_eq_zero_of_dvd hdvd
  rw [principalSFPhase_transport d p,hcan,
    show intSymplecticForm p 0=0 by simp [intSymplecticForm],zpow_zero,one_mul]
lemma principalPhasedGhostOverlap_of_mod_eq_zero (d:RankOneDimension)
    (p:IntPhaseSpace) (hp:intPhaseSpaceMod d p=0) :
    principalPhasedGhostOverlap d p=principalPhasedGhostOverlap d 0:=by
  have hF:principalSFModularCocycleAd d p=principalSFModularCocycleAd d 0 :=
    principalSFModularCocycleAd_eq_of_modEq d 0 p
      (by rw [hp];funext i;simp [intPhaseSpaceMod])
  rw [principalPhasedGhostOverlap,principalPhasedGhostOverlap,
    principalSFPhase_of_mod_eq_zero d p hp,hF]
theorem principalRealShiftSummand_mul_eq (d:RankOneDimension)
    (lam:ℤ) (p q:IntPhaseSpace) :
    standardRoot d ^ intSymplecticForm p
        (shiftZaunerAction lam (principalU d:Matrix (Fin (2)) (Fin (2)) (ℤ)) q) *
        principalSFModularCocycleAd d q *
        principalSFModularCocycleAdInv d (q - p) *
        ((principalRankOneAdmissibleTuple d).sfPhase (principalA d)
            (0:IntPhaseSpace) *
          principalPhasedGhostOverlap d (q - p)) =
      (principalRankOneAdmissibleTuple d).sfPhase (principalA d) (-p) *
        displacementPhase d ^ ((2*lam - 1)*intSymplecticForm p q) *
        principalPhasedGhostOverlap d q:=by
  have hsym:intSymplecticForm p
      (shiftZaunerAction lam (principalU d:Matrix (Fin (2)) (Fin (2)) (ℤ)) q) =
      intSymplecticForm p
          (shiftZaunerAction 1 (principalU d:Matrix (Fin (2)) (Fin (2)) (ℤ)) q) +
        (lam - 1)*intSymplecticForm p q:=by
    have hact:=shiftZaunerAction_add 1 (lam - 1)
      (principalU d:Matrix (Fin (2)) (Fin (2)) (ℤ)) q
    rw [show (1:ℤ)+(lam - 1)=lam by ring] at hact
    rw [hact,intSymplecticForm_add_smul]
  have hphase:=principalSFPhase_convolution_identity d p q
  have hxi:standardRoot d ^ ((lam - 1)*intSymplecticForm p q) *
      displacementPhase d ^ intSymplecticForm p q =
      displacementPhase d ^ ((2*lam - 1)*intSymplecticForm p q):=by
    rw [<- displacementPhase_sq]
    change (displacementPhase d ^ (2:ℤ)) ^ ((lam - 1)*intSymplecticForm p q)*_=_
    rw [<- zpow_mul,<- zpow_add₀ (displacementPhase_ne_zero d)]
    congr 1
    ring
  have hcancel:(principalSFModularCocycleAd d (q - p))⁻¹ *
      principalSFModularCocycleAd d (q - p)=1 :=
    inv_mul_cancel₀ (principalSFModularCocycleAd_ne_zero d (q - p))
  rw [principalSFModularCocycleAdInv_eq_inv,hsym,zpow_add₀ (standardRoot_ne_zero d),
    principalPhasedGhostOverlap,principalPhasedGhostOverlap]
  linear_combination (standardRoot d ^ intSymplecticForm p
        (shiftZaunerAction 1 (principalU d:Matrix (Fin (2)) (Fin (2)) (ℤ)) q) *
      standardRoot d ^ ((lam - 1)*intSymplecticForm p q) *
      principalSFModularCocycleAd d q *
      (principalRankOneAdmissibleTuple d).sfPhase (principalA d) (0:IntPhaseSpace) *
      (principalRankOneAdmissibleTuple d).sfPhase (principalA d) (q - p))*hcancel +
    (standardRoot d ^ ((lam - 1)*intSymplecticForm p q) *
      principalSFModularCocycleAd d q)*hphase +
    ((principalRankOneAdmissibleTuple d).sfPhase (principalA d) (-p) *
      (principalRankOneAdmissibleTuple d).sfPhase (principalA d) q *
      principalSFModularCocycleAd d q)*hxi
theorem principalRealShiftConvolutionSum_zero (d:RankOneDimension) (lam:ℤ)
    (I:PhaseSpaceTransversal d) :
    principalRealShiftConvolutionSum d lam I 0=(d:ℂ) ^ 2:=by
  unfold principalRealShiftConvolutionSum
  have hterm (c:PhaseSpaceMod d) :
      (standardRoot d) ^ intSymplecticForm 0
          (shiftZaunerAction lam (principalU d:Matrix (Fin (2)) (Fin (2)) (ℤ)) (I.repr c)) *
        principalSFModularCocycleAd d (I.repr c) *
        principalSFModularCocycleAdInv d (I.repr c - 0)=1:=by
    rw [sub_zero,show intSymplecticForm 0
        (shiftZaunerAction lam (principalU d:Matrix (Fin (2)) (Fin (2)) (ℤ)) (I.repr c))=0 by
      simp [intSymplecticForm],zpow_zero,one_mul,mul_comm]
    exact principalSFModularCocycleAdInv_mul_self d (I.repr c)
  rw [Finset.sum_congr rfl fun c _ => hterm c,Finset.sum_const,Finset.card_univ]
  have hcard:Fintype.card (PhaseSpaceMod d)=d ^ 2:=by simp [PhaseSpaceMod]
  rw [hcard,nsmul_eq_mul,mul_one]
  push_cast
  ring
lemma principalRankOneAdmissibleTuple_towerDimension (d:ℕ) (hd:3 < d) :
    (principalRankOneAdmissibleTuple
      ⟨d,hd⟩).toAdmissibleTuple.triple.towerDimension=d:=by
  change ((principalRankOneAdmissibleTuple
    ⟨d,hd⟩).triple.toAdmissibleTriple).towerDimension=d
  rw [RankOneAdmissibleTriple.toAdmissibleTriple_towerDimension]
  have hdim:=(principalRankOneAdmissibleTuple ⟨d,hd⟩).d_eq_dimension
  rw [principalRankOneAdmissibleTuple_d] at hdim
  exact hdim.symm
lemma isShiftCoprime_principal_one (d:ℕ) (hd:3 < d) :
    (principalRankOneAdmissibleTuple ⟨d,hd⟩).IsShiftCoprime 1:=by
  unfold RankOneAdmissibleTuple.IsShiftCoprime AdmissibleTuple.IsShiftCoprime
  rw [principalRankOneAdmissibleTuple_towerDimension d hd,
    RankOneAdmissibleTuple.toAdmissibleTuple_d,principalRankOneAdmissibleTuple_d]
  exact ⟨1,-1,by ring⟩
end SIC
end
end
section -- SICs.Principal.Construction.TCCFiniteForm
noncomputable section
namespace SIC
public noncomputable def principalPhasedShiftSum (d:RankOneDimension)
    (lam:ℤ) (p:IntPhaseSpace):ℂ :=
  ∑ c:PhaseSpaceMod d,
    displacementPhase d ^ ((2*lam - 1) *
        intSymplecticForm p ((canonicalPhaseSpaceTransversal d).repr c)) *
      (principalPhasedGhostOverlap d ((canonicalPhaseSpaceTransversal d).repr c) /
        principalPhasedGhostOverlap d ((canonicalPhaseSpaceTransversal d).repr c - p))
theorem sfPhase_zero_mul_principalRealShiftConvolutionSum (d:RankOneDimension)
    (lam:ℤ) (I:PhaseSpaceTransversal d) (p:IntPhaseSpace) :
    (principalRankOneAdmissibleTuple d).sfPhase (principalA d) (0:IntPhaseSpace) *
        principalRealShiftConvolutionSum d lam I p =
      (principalRankOneAdmissibleTuple d).sfPhase (principalA d) (-p) *
        principalPhasedShiftSum d lam p:=by
  rw [principalRealShiftConvolutionSum_eq_of_modEq d lam
    (canonicalPhaseSpaceTransversal d) I (rfl:intPhaseSpaceMod d p=intPhaseSpaceMod d p)]
  unfold principalRealShiftConvolutionSum principalPhasedShiftSum
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  set q:=(canonicalPhaseSpaceTransversal d).repr c with hq
  have h:=principalRealShiftSummand_mul_eq d lam p q
  have hν:=principalPhasedGhostOverlap_ne_zero d (q - p)
  have hdiv:principalPhasedGhostOverlap d q /
        principalPhasedGhostOverlap d (q - p) *
        principalPhasedGhostOverlap d (q - p) =
      principalPhasedGhostOverlap d q :=
    div_mul_cancel₀ _ hν
  apply mul_right_cancel₀ hν
  linear_combination h -
    ((principalRankOneAdmissibleTuple d).sfPhase (principalA d) (-p) *
      displacementPhase d ^ ((2*lam - 1)*intSymplecticForm p q))*hdiv
theorem principalPhasedShiftSum_of_mod_eq_zero (d:RankOneDimension)
    (lam:ℤ) (p:IntPhaseSpace) (hp:intPhaseSpaceMod d p=0) :
    principalPhasedShiftSum d lam p=(d:ℂ) ^ 2:=by
  have hph0:=principalSFPhase_ne_zero d (0:IntPhaseSpace)
  have hphneg:(principalRankOneAdmissibleTuple d).sfPhase (principalA d) (-p) =
      (principalRankOneAdmissibleTuple d).sfPhase (principalA d) (0:IntPhaseSpace) :=
    principalSFPhase_of_mod_eq_zero d (-p) (by rw [intPhaseSpaceMod_neg,hp];simp)
  have hconv:=sfPhase_zero_mul_principalRealShiftConvolutionSum d lam
    (canonicalPhaseSpaceTransversal d) p
  have hzero:intPhaseSpaceMod d p=intPhaseSpaceMod d (0:IntPhaseSpace):=by
    rw [hp]
    funext i
    simp [intPhaseSpaceMod]
  rw [principalRealShiftConvolutionSum_eq_of_modEq d lam
      (canonicalPhaseSpaceTransversal d) (canonicalPhaseSpaceTransversal d) hzero,
    principalRealShiftConvolutionSum_zero d lam,hphneg] at hconv
  exact (mul_left_cancel₀ hph0 hconv).symm
theorem isPrincipalRealShift_iff_phasedShiftSum (d:RankOneDimension) (lam:ℤ) :
    IsPrincipalRealShift d lam <->
      ((principalRankOneAdmissibleTuple d).IsShiftCoprime lam /\
        ∀ p:IntPhaseSpace,
          principalPhasedShiftSum d lam p =
            if intPhaseSpaceMod d p=0 then (d:ℂ) ^ 2 else 0):=by
  have hph0:=principalSFPhase_ne_zero d (0:IntPhaseSpace)
  constructor
  · rintro ⟨hcop,hconv⟩
    refine ⟨hcop,fun p => ?_⟩
    by_cases hp0:intPhaseSpaceMod d p=0
    · rw [if_pos hp0]
      exact principalPhasedShiftSum_of_mod_eq_zero d lam p hp0
    · rw [if_neg hp0]
      set P:=canonicalIntPhaseSpaceRep d p with hP
      have hPmod:=intPhaseSpaceMod_canonicalIntPhaseSpaceRep d p
      have hraw:=hconv P (canonicalPhaseSpaceTransversal d)
        (canonicalPhaseSpaceTransversal_repr_zero d)
        (by rw [hPmod,canonicalPhaseSpaceTransversal_repr_mod])
      rw [if_neg (by rw [hPmod];exact hp0)] at hraw
      have hswap:principalRealShiftConvolutionSum d lam
          (canonicalPhaseSpaceTransversal d) p =
          principalRealShiftConvolutionSum d lam (canonicalPhaseSpaceTransversal d) P :=
        principalRealShiftConvolutionSum_eq_of_modEq d lam
          (canonicalPhaseSpaceTransversal d) (canonicalPhaseSpaceTransversal d) hPmod.symm
      have hconv2:=sfPhase_zero_mul_principalRealShiftConvolutionSum d lam
        (canonicalPhaseSpaceTransversal d) p
      rw [hswap,hraw,mul_zero] at hconv2
      have hphneg:=principalSFPhase_ne_zero d (-p)
      exact (mul_eq_zero.mp hconv2.symm).resolve_left hphneg
  · rintro ⟨hcop,hfin⟩
    refine ⟨hcop,fun p I hI0 hIp => ?_⟩
    have hconv2:=sfPhase_zero_mul_principalRealShiftConvolutionSum d lam I p
    rw [hfin p] at hconv2
    by_cases hp0:intPhaseSpaceMod d p=0
    · rw [if_pos hp0] at hconv2 ⊢
      have hphneg:(principalRankOneAdmissibleTuple d).sfPhase (principalA d) (-p) =
          (principalRankOneAdmissibleTuple d).sfPhase (principalA d)
            (0:IntPhaseSpace) :=
        principalSFPhase_of_mod_eq_zero d (-p) (by rw [intPhaseSpaceMod_neg,hp0];simp)
      rw [hphneg] at hconv2
      exact mul_left_cancel₀ hph0 hconv2
    · rw [if_neg hp0] at hconv2 ⊢
      rw [mul_zero] at hconv2
      exact (mul_eq_zero.mp hconv2).resolve_left hph0
public def PrincipalFiniteShiftTCC:Prop :=
  ∀ d:RankOneDimension,
    ∀ p:IntPhaseSpace,
      principalPhasedShiftSum d 1 p =
        if intPhaseSpaceMod d p=0 then (d:ℂ) ^ 2 else 0
theorem principalFiniteShiftTCC_iff :
    PrincipalFiniteShiftTCC <-> PrincipalRealShiftTCC:=by
  unfold PrincipalFiniteShiftTCC PrincipalRealShiftTCC
  constructor
  · intro h d
    exact (isPrincipalRealShift_iff_phasedShiftSum d 1).mpr
      ⟨isShiftCoprime_principal_one d d.property,h d⟩
  · intro h d
    exact ((isPrincipalRealShift_iff_phasedShiftSum d 1).mp (h d)).2
end SIC
end
end
section -- SICs.Cocycle.SigmaS.Reflection
noncomputable section
open Complex Real
namespace SIC
theorem sigmaSHonest_mul_neg (w z ν:ℝ) (m₁ m₂:ℤ) (hν:0 < ν)
    (hz:-1 < z) (hzu:z < ν) (hlat:SigmaSLatticeFree ν z)
    (heq:z+m₁*ν+m₂=w) :
    sigmaSHonest w ν*sigmaSHonest (-w) ν =
      qPochhammerFin m₁ (z:ℂ) (ν:ℂ) /
          qPochhammerFin (-m₂) ((z:ℂ) / (ν:ℂ)) (-1 / (ν:ℂ)) *
        (qPochhammerFin (-1 - m₁) ((ν - 1 - z:ℝ):ℂ) (ν:ℂ) /
          qPochhammerFin (m₂ - 1) (((ν - 1 - z:ℝ):ℂ) / (ν:ℂ)) (-1 / (ν:ℂ))) *
        Complex.exp (2*sfExpArg z ν):=by
  have harg:-z+(1:ℤ)*ν+((-1:ℤ):ℝ)=ν - 1 - z:=by push_cast;ring
  have hlat':SigmaSLatticeFree ν (ν - 1 - z):=harg ▸ hlat.neg.add 1 (-1)
  have heq':(ν - 1 - z)+((-1 - m₁:ℤ):ℝ)*ν+((1 - m₂:ℤ):ℝ)=-w:=by
    push_cast
    linarith
  have h1:sigmaSHonest w ν=sigmaS z ν m₁ m₂ :=
    sigmaSHonest_eq_sigmaS w z ν m₁ m₂ hν hz hzu hlat heq
  have h2:sigmaSHonest (-w) ν=sigmaS (ν - 1 - z) ν (-1 - m₁) (1 - m₂) :=
    sigmaSHonest_eq_sigmaS _ _ ν _ _ hν (by linarith) (by linarith) hlat' heq'
  rw [h1,h2,sigmaS,sigmaS,show (-(1 - m₂):ℤ)=m₂ - 1 from by ring,mul_mul_mul_comm,
    sigmaSBase_mul_reflect]
theorem sigmaSHonest_mul_neg_of_mem (w ν:ℝ) (hν:0 < ν) (hw:-1 < w) (hwu:w < ν)
    (hlat:SigmaSLatticeFree ν w) :
    sigmaSHonest w ν*sigmaSHonest (-w) ν =
      (1 - Complex.exp (-(2*π*I*(w / ν)))) / (1 - Complex.exp (-(2*π*I*w))) *
        Complex.exp (2*sfExpArg w ν):=by
  have hν0:(ν:ℂ) ≠ 0:=by exact_mod_cast hν.ne'
  have hmain:=sigmaSHonest_mul_neg w w ν 0 0 hν hw hwu hlat (by push_cast;ring)
  rw [hmain,show ((-1:ℤ) - 0)=-1 from by ring,show ((0:ℤ) - 1)=-1 from by ring,
    show (-(0:ℤ))=0 from by ring,qPochhammerFin_neg_one,qPochhammerFin_neg_one]
  have h1:((ν - 1 - w:ℝ):ℂ) - (ν:ℂ)=-1 - (w:ℂ):=by push_cast;ring
  have h2:((ν - 1 - w:ℝ):ℂ) / (ν:ℂ) - (-1 / (ν:ℂ))=1 - (w:ℂ) / (ν:ℂ):=by
    push_cast
    field_simp
    ring
  have hexp1:Complex.exp (2*π*I*(-1 - (w:ℂ)))=Complex.exp (-(2*π*I*w)):=by
    rw [show (2*(π:ℂ)*I*(-1 - (w:ℂ)))=(-1:ℤ)*(2*π*I)+-(2*π*I*w) by
      push_cast;ring,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,one_mul]
  have hexp2:Complex.exp (2*π*I*(1 - (w:ℂ) / (ν:ℂ))) =
      Complex.exp (-(2*π*I*(w / ν))):=by
    rw [show (2*(π:ℂ)*I*(1 - (w:ℂ) / (ν:ℂ))) =
      (1:ℤ)*(2*π*I)+-(2*π*I*((w:ℂ) / (ν:ℂ))) by push_cast;ring,
      Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,one_mul]
  rw [h1,h2,hexp1,hexp2,qPochhammerFin,if_pos rfl,qPochhammerFin,if_pos rfl]
  field_simp
private noncomputable def reflectValue (w ν:ℝ):ℂ :=
  (1 - Complex.exp (-(2*π*I*(w / ν)))) / (1 - Complex.exp (-(2*π*I*w))) *
    Complex.exp (2*sfExpArg w ν)
private lemma sigmaSHonest_neg_add_one (w ν:ℝ) (hν:0 < ν) (hlat:SigmaSLatticeFree ν w) :
    sigmaSHonest (-(w+1)) ν*(1 - Complex.exp (-(2*π*I*(w / ν)))) =
      sigmaSHonest (-w) ν:=by
  have h:=sigmaSHonest_lattice_shift (-w) ν 0 (-1) hν hlat.neg
  rw [show -w+((0:ℤ):ℝ)*ν+((-1:ℤ):ℝ)=-(w+1) by push_cast;ring,
    show (-(-1:ℤ))=1 from rfl,qPochhammerFin_one,
    show qPochhammerFin (0:ℤ) ((-w:ℝ):ℂ) (ν:ℂ)=1 by simp [qPochhammerFin],mul_one,
    show 2*(π:ℂ)*I*(((-w:ℝ):ℂ) / (ν:ℂ))=-(2*π*I*((w:ℂ) / (ν:ℂ))) by
      push_cast;ring] at h
  exact h
private lemma reflectValue_add_one (w ν:ℝ) (hν:0 < ν) :
    reflectValue (w+1) ν*(1 - Complex.exp (-(2*π*I*(w / ν)))) =
      reflectValue w ν*(1 - Complex.exp (2*π*I*((w+1) / ν))):=by
  have hνC:(ν:ℂ) ≠ 0:=by exact_mod_cast hν.ne'
  have hper:Complex.exp (-(2*π*I*((w:ℂ)+1))) =
      Complex.exp (-(2*π*I*(w:ℂ))):=by
    rw [show -(2*(π:ℂ)*I*((w:ℂ)+1)) =
      (-1:ℤ)*(2*π*I)+-(2*π*I*(w:ℂ)) by push_cast;ring,
      Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,one_mul]
  have hquad:Complex.exp (2*sfExpArg (w+1) ν) =
      -(Complex.exp (2*sfExpArg w ν)*Complex.exp (2*π*I*(((w:ℂ)+1) / (ν:ℂ)))):=by
    rw [show 2*sfExpArg (w+1) ν =
      2*sfExpArg w ν+2*π*I*(((w:ℂ)+1) / (ν:ℂ))+-(π*I) by
        unfold sfExpArg faddeevSExpArg;push_cast;field_simp;ring]
    simp [Complex.exp_add,Complex.exp_neg,Complex.exp_pi_mul_I]
  have hE:Complex.exp (-(2*π*I*(((w:ℂ)+1) / (ν:ℂ)))) =
      (Complex.exp (2*π*I*(((w:ℂ)+1) / (ν:ℂ))))⁻¹:=Complex.exp_neg _
  have hEne:Complex.exp (2*π*I*(((w:ℂ)+1) / (ν:ℂ))) ≠ 0:=Complex.exp_ne_zero _
  unfold reflectValue
  rw [show ((w+1:ℝ):ℂ)=(w:ℂ)+1 by push_cast;ring,hper,hquad,hE]
  field_simp
  ring
private lemma sigmaSHonest_mul_neg_add_one_iff (w ν:ℝ) (hν:0 < ν)
    (hlat:SigmaSLatticeFree ν w) :
    (sigmaSHonest (w+1) ν*sigmaSHonest (-(w+1)) ν=reflectValue (w+1) ν) <->
      sigmaSHonest w ν*sigmaSHonest (-w) ν=reflectValue w ν:=by
  have hνC:(ν:ℂ) ≠ 0:=by exact_mod_cast hν.ne'
  have ha:(1:ℂ) - Complex.exp (-(2*π*I*((w:ℂ) / (ν:ℂ)))) ≠ 0:=by
    have h:=one_sub_exp_dual_ne_zero hν hlat 0
    rw [show (w:ℂ) / (ν:ℂ)+((0:ℤ):ℂ)*(-1 / (ν:ℂ))=(w:ℂ) / (ν:ℂ) by
      push_cast;ring] at h
    intro hz
    exact h (by rw [Complex.exp_neg] at hz;field_simp at hz ⊢;linear_combination -hz)
  have hb:(1:ℂ) - Complex.exp (2*π*I*(((w:ℂ)+1) / (ν:ℂ))) ≠ 0:=by
    have h:=one_sub_exp_dual_ne_zero hν hlat (-1)
    have harg':(w:ℂ) / (ν:ℂ)+((-1:ℤ):ℂ)*(-1 / (ν:ℂ)) =
        ((w:ℂ)+1) / (ν:ℂ):=by push_cast;field_simp
    rwa [harg'] at h
  have hstep:=reflectValue_add_one w ν hν
  have hA:=sigmaSHonest_add_one w ν hν hlat
  have hB:=sigmaSHonest_neg_add_one w ν hν hlat
  constructor
  · intro h
    refine mul_right_cancel₀ hb ?_
    calc sigmaSHonest w ν*sigmaSHonest (-w) ν *
          (1 - Complex.exp (2*π*I*(((w:ℂ)+1) / (ν:ℂ))))
        = sigmaSHonest (w+1) ν*sigmaSHonest (-(w+1)) ν *
            (1 - Complex.exp (-(2*π*I*((w:ℂ) / (ν:ℂ))))):=by
          rw [hA,<- hB];ring
      _=reflectValue w ν*(1 - Complex.exp (2*π*I*(((w:ℂ)+1) / (ν:ℂ)))):=by
          rw [h,hstep]
  · intro h
    refine mul_right_cancel₀ ha ?_
    calc sigmaSHonest (w+1) ν*sigmaSHonest (-(w+1)) ν *
          (1 - Complex.exp (-(2*π*I*((w:ℂ) / (ν:ℂ)))))
        = sigmaSHonest w ν*sigmaSHonest (-w) ν *
            (1 - Complex.exp (2*π*I*(((w:ℂ)+1) / (ν:ℂ)))):=by
          rw [hA,<- hB];ring
      _=reflectValue (w+1) ν*(1 - Complex.exp (-(2*π*I*((w:ℂ) / (ν:ℂ))))):=by
          rw [h,<- hstep]
private lemma sigmaSHonest_mul_neg_intCast_add (w ν:ℝ) (hν:0 < ν)
    (hlat:SigmaSLatticeFree ν w)
    (h:sigmaSHonest w ν*sigmaSHonest (-w) ν=reflectValue w ν) (n:ℤ) :
    sigmaSHonest (w+n) ν*sigmaSHonest (-(w+n)) ν=reflectValue (w+n) ν:=by
  exact SigmaSLatticeFree.add_intCast_of_add_one_iff
    (P:=fun u => sigmaSHonest u ν*sigmaSHonest (-u) ν=reflectValue u ν)
    (by
      intro u hu
      exact (sigmaSHonest_mul_neg_add_one_iff u ν hν hu).symm) hlat h n
theorem sigmaSHonest_mul_neg_closed (w ν:ℝ) (hν:0 < ν) (hlat:SigmaSLatticeFree ν w) :
    sigmaSHonest w ν*sigmaSHonest (-w) ν =
      (1 - Complex.exp (-(2*π*I*(w / ν)))) / (1 - Complex.exp (-(2*π*I*w))) *
        Complex.exp (2*sfExpArg w ν):=by
  set z:ℝ:=w - (sfShift w:ℝ) with hz
  have hlat₀:SigmaSLatticeFree ν z:=by
    have h:=hlat.add 0 (-(sfShift w))
    push_cast at h
    simpa [hz,sub_eq_add_neg] using h
  have hbase:sigmaSHonest z ν*sigmaSHonest (-z) ν=reflectValue z ν :=
    sigmaSHonest_mul_neg_of_mem z ν hν (neg_one_lt_sub_sfShift w) (sub_sfShift_lt w ν hν) hlat₀
  have h:=sigmaSHonest_mul_neg_intCast_add z ν hν hlat₀ hbase (sfShift w)
  rwa [show z+((sfShift w:ℤ):ℝ)=w by rw [hz];ring] at h
end SIC
end
end
section -- SICs.SL2Z.WordAccumulator
open MatrixGroups
namespace SIC
public def wordRademacher:(M:SL(2,ℤ)) -> 0 <= M 1 0 -> ℤ
  | M,h0 =>
    if hz:M 1 0=0 then
      M 0 1
    else
      have hpos:0 < M 1 0:=h0.lt_of_ne (Ne.symm hz)
      have h0':0 <= (hjStep M).2 1 0:=by
        rw [hjStep_snd_lowerLeft];exact Int.emod_nonneg _ hpos.ne'
      have hlt:(hjStep M).2 1 0 < M 1 0:=by
        rw [hjStep_snd_lowerLeft];exact Int.emod_lt_of_pos _ hpos
      (hjStep M).1 - 3+wordRademacher (hjStep M).2 h0'
termination_by M _ => M 1 0 |>.toNat
decreasing_by omega
theorem wordRademacher_of_lowerLeft_eq_zero (M:SL(2,ℤ)) (h0:0 <= M 1 0) (hz:M 1 0=0) :
    wordRademacher M h0=M 0 1:=by
  rw [wordRademacher,dif_pos hz]
theorem wordRademacher_step {M N:SL(2,ℤ)} (h0:0 <= M 1 0) (hz:M 1 0 ≠ 0)
    (hN:(hjStep M).2=N) (h0N:0 <= N 1 0) :
    wordRademacher M h0=(hjStep M).1 - 3+wordRademacher N h0N:=by
  subst hN
  rw [wordRademacher,dif_neg hz]
end SIC
end
section -- SICs.Cocycle.Word.Reflection
open ModularGroup MatrixGroups
open scoped MatrixGroups
namespace SIC
public noncomputable def wordSfExpArg (z τ:ℝ):(M:SL(2,ℤ)) -> 0 <= M 1 0 -> ℂ
  | M,h0 =>
    if hz:M 1 0=0 then
      0
    else
      have hpos:0 < M 1 0:=h0.lt_of_ne (Ne.symm hz)
      have h0':0 <= (hjStep M).2 1 0:=by
        rw [hjStep_snd_lowerLeft];exact Int.emod_nonneg _ hpos.ne'
      have hlt:(hjStep M).2 1 0 < M 1 0:=by
        rw [hjStep_snd_lowerLeft];exact Int.emod_lt_of_pos _ hpos
      sfExpArg (z / fltDenominator ((hjStep M).2:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)
          (flt ((hjStep M).2:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)
        + wordSfExpArg z τ (hjStep M).2 h0'
termination_by M _ => M 1 0 |>.toNat
decreasing_by omega
theorem wordSfExpArg_of_lowerLeft_eq_zero (z τ:ℝ) (M:SL(2,ℤ)) (h0:0 <= M 1 0)
    (hz:M 1 0=0):wordSfExpArg z τ M h0=0:=by
  rw [wordSfExpArg,dif_pos hz]
theorem wordSfExpArg_step (z τ:ℝ) {M N:SL(2,ℤ)} (h0:0 <= M 1 0) (hz:M 1 0 ≠ 0)
    (hN:(hjStep M).2=N) (h0N:0 <= N 1 0) :
    wordSfExpArg z τ M h0 =
      sfExpArg (z / fltDenominator (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)
          (flt (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)
        + wordSfExpArg z τ N h0N:=by
  subst hN
  rw [wordSfExpArg,dif_neg hz]
private lemma wordSigmaS_mul_neg_base {τ:ℝ} (z:ℝ) (M:SL(2,ℤ)) (h0:0 <= M 1 0)
    (hz:M 1 0=0) (hjac:0 < fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) :
    wordSigmaS z τ M h0*wordSigmaS (-z) τ M h0 *
        (1 - Complex.exp (-(2*Real.pi*Complex.I*(z:ℂ)))) =
      (1 - Complex.exp (-(2*Real.pi*Complex.I *
          ((z:ℂ) / ((fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ))))) *
        Complex.exp (2*wordSfExpArg z τ M h0):=by
  rw [wordSigmaS_of_lowerLeft_eq_zero _ _ _ _ hz,wordSigmaS_of_lowerLeft_eq_zero _ _ _ _ hz,
    wordSfExpArg_of_lowerLeft_eq_zero _ _ _ _ hz,
    fltDenominator_eq_one_of_lowerLeft_eq_zero hz hjac]
  simp
private lemma wordSigmaS_mul_neg_letter {τ:ℝ} (hτ:Irrational τ) (z:ℝ)
    (hlat:SigmaSLatticeFree τ z) {M N:SL(2,ℤ)} (hN:(hjStep M).2=N)
    (hpos:0 < M 1 0) (hjac:0 < fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) :
    let w:=z / fltDenominator (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ
    let ν:=flt (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ
    sigmaSHonest w ν*sigmaSHonest (-w) ν *
        (1 - Complex.exp (-(2*Real.pi*Complex.I*(w:ℂ)))) =
      (1 - Complex.exp (-(2*Real.pi*Complex.I *
        ((z:ℂ) / ((fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ))))) *
        Complex.exp (2*sfExpArg w ν):=by
  obtain ⟨hνpos,hJpos⟩:=flt_and_fltDenominator_pos_of_hjStep M τ hτ hpos hjac
  rw [hN] at hνpos hJpos
  have hJ0:fltDenominator (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0:=hJpos.ne'
  have hMden:fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ =
      flt (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ *
        fltDenominator (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:=by
    rw [<- hN];exact fltDenominator_hjStep M τ hτ
  set w:ℝ:=z / fltDenominator (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ with hw
  set ν:ℝ:=flt (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ with hν
  have hlatw:SigmaSLatticeFree ν w:=hlat.div_fltDenominator hJ0
  have hne:(1:ℂ) - Complex.exp (-(2*Real.pi*Complex.I*(w:ℂ))) ≠ 0:=by
    have h:=one_sub_exp_two_pi_I_ne_zero_of_forall_ne_int (-w) fun m hm =>
      hlatw.ne_intCast (-m) (by push_cast;linarith)
    rw [show (2:ℂ)*Real.pi*Complex.I*((-w:ℝ):ℂ) =
        -(2*Real.pi*Complex.I*(w:ℂ)) from by push_cast;ring] at h
    exact h
  have hstep:=sigmaSHonest_mul_neg_closed w ν hνpos hlatw
  rw [div_mul_eq_mul_div,eq_div_iff hne] at hstep
  have hquot:((w:ℝ):ℂ) / ((ν:ℝ):ℂ) =
      (z:ℂ) / ((fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ):=by
    simp [hw,hMden,div_div,mul_comm]
  rw [hquot] at hstep
  exact hstep
private lemma wordSigmaS_mul_neg_step {τ:ℝ} (hτ:Irrational τ) (z:ℝ)
    (hlat:SigmaSLatticeFree τ z) {M N:SL(2,ℤ)} (h0:0 <= M 1 0)
    (hz:M 1 0 ≠ 0) (hN:(hjStep M).2=N) (h0N:0 <= N 1 0)
    (hjac:0 < fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)
    (hih :
    wordSigmaS z τ N h0N*wordSigmaS (-z) τ N h0N *
        (1 - Complex.exp (-(2*Real.pi*Complex.I*(z:ℂ)))) =
      (1 - Complex.exp (-(2*Real.pi*Complex.I *
          ((z:ℂ) / ((fltDenominator (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ))))) *
        Complex.exp (2*wordSfExpArg z τ N h0N)) :
    wordSigmaS z τ M h0*wordSigmaS (-z) τ M h0 *
        (1 - Complex.exp (-(2*Real.pi*Complex.I*(z:ℂ)))) =
      (1 - Complex.exp (-(2*Real.pi*Complex.I *
          ((z:ℂ) / ((fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ))))) *
        Complex.exp (2*wordSfExpArg z τ M h0):=by
  have hstep:=wordSigmaS_mul_neg_letter hτ z hlat hN (h0.lt_of_ne (Ne.symm hz)) hjac
  dsimp only at hstep
  rw [wordSigmaS_step z τ h0 hz hN h0N,wordSigmaS_step (-z) τ h0 hz hN h0N,
    wordSfExpArg_step z τ h0 hz hN h0N,neg_div,mul_add,Complex.exp_add]
  simp only [Complex.ofReal_div] at hstep
  linear_combination
    (sigmaSHonest (z / fltDenominator (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)
      (flt (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) *
    sigmaSHonest (-(z / fltDenominator (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ))
      (flt (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ))*hih +
    Complex.exp (2*wordSfExpArg z τ N h0N)*hstep
theorem wordSigmaS_mul_neg {τ:ℝ} (hτ:Irrational τ) (z:ℝ)
    (hlat:SigmaSLatticeFree τ z) (M:SL(2,ℤ)) (h0:0 <= M 1 0)
    (hjac:0 < fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) :
    wordSigmaS z τ M h0*wordSigmaS (-z) τ M h0 *
        (1 - Complex.exp (-(2*Real.pi*Complex.I*(z:ℂ)))) =
      (1 - Complex.exp (-(2*Real.pi*Complex.I *
          ((z:ℂ) / ((fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ))))) *
        Complex.exp (2*wordSfExpArg z τ M h0):=by
  induction M,h0 using wordSigmaS.induct with
  | case1 M h0 hz _ => exact wordSigmaS_mul_neg_base z M h0 hz hjac
  | case2 M h0 hz hpos h0N _ _ ih =>
      have hJpos:=(flt_and_fltDenominator_pos_of_hjStep M τ hτ hpos hjac).2
      exact wordSigmaS_mul_neg_step hτ z hlat h0 hz rfl h0N hjac (ih hJpos)
private lemma wordSfExpArg_eq_base {τ:ℝ} (z:ℝ) (M:SL(2,ℤ)) (h0:0 <= M 1 0)
    (hz:M 1 0=0) (hjac:0 < fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) :
    2*wordSfExpArg z τ M h0 =
      Real.pi*Complex.I*((M 1 0:ℤ):ℂ)*(z:ℂ) ^ 2 /
          ((fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ) +
        Real.pi*Complex.I*(z:ℂ) *
          (1 / ((fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ) - 1) +
        Real.pi*Complex.I / 6 *
          ((τ:ℂ) - ((flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ) +
            ((wordRademacher M h0:ℤ):ℂ)):=by
  rw [wordSfExpArg_of_lowerLeft_eq_zero _ _ _ _ hz,
    wordRademacher_of_lowerLeft_eq_zero _ _ hz,fltDenominator_eq_one_of_lowerLeft_eq_zero hz hjac,
    flt_eq_add_of_lowerLeft_eq_zero hz hjac,hz]
  push_cast
  ring
private lemma wordSfExpArg_quadratic_coefficient {τ:ℝ} {M N:SL(2,ℤ)}
    (hNe:(hjStep M).2=N)
    (hMden:fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ =
      flt (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ *
        fltDenominator (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)
    (hJNC:((fltDenominator (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ) ≠ 0) :
    ((N 0 0:ℤ):ℂ) =
          (1+((N 1 0:ℤ):ℂ) *
              (((flt (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ) *
                ((fltDenominator (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ))) /
            ((fltDenominator (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ):=by
  have hN00:N 0 0=M 1 0:=by rw [<- hNe];exact (hjStep_snd_entries M).1
  have hN01:N 0 1=M 1 1:=by rw [<- hNe];exact hjStep_snd_topRight M
  have hdetN:(N 0 0:ℝ)*(N 1 1:ℝ) - (N 0 1:ℝ)*(N 1 0:ℝ)=1:=by
    have h:(N:Matrix (Fin (2)) (Fin (2)) (ℤ)).det=1:=N.2
    rw [Matrix.det_fin_two] at h
    exact_mod_cast h
  have hkey:1+(N 1 0:ℝ)*fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ =
      (N 0 0:ℝ)*fltDenominator (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:=by
    have hJM:fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ =
        (N 0 0:ℝ)*τ+(N 0 1:ℝ):=by
      change (M 1 0:ℝ)*τ+(M 1 1:ℝ)=_
      rw [hN00,hN01]
    have hJN:fltDenominator (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ =
        (N 1 0:ℝ)*τ+(N 1 1:ℝ):=rfl
    rw [hJM,hJN]
    linear_combination -hdetN
  have h:=congrArg (fun t:ℝ => (t:ℂ)) hkey
  simp only [hMden,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_one,
    Complex.ofReal_intCast] at h
  field_simp
  linear_combination -h
private lemma wordSfExpArg_eq_step {τ:ℝ} (hτ:Irrational τ) (z:ℝ)
    {M N:SL(2,ℤ)} (h0:0 <= M 1 0) (hz:M 1 0 ≠ 0)
    (hNe:(hjStep M).2=N) (h0N:0 <= N 1 0)
    (hjac:0 < fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)
    (hihN :
    2*wordSfExpArg z τ N h0N =
      Real.pi*Complex.I*((N 1 0:ℤ):ℂ)*(z:ℂ) ^ 2 /
          ((fltDenominator (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ) +
        Real.pi*Complex.I*(z:ℂ) *
          (1 / ((fltDenominator (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ) - 1) +
        Real.pi*Complex.I / 6 *
          ((τ:ℂ) - ((flt (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ) +
            ((wordRademacher N h0N:ℤ):ℂ))) :
    2*wordSfExpArg z τ M h0 =
      Real.pi*Complex.I*((M 1 0:ℤ):ℂ)*(z:ℂ) ^ 2 /
          ((fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ) +
        Real.pi*Complex.I*(z:ℂ) *
          (1 / ((fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ) - 1) +
        Real.pi*Complex.I / 6 *
          ((τ:ℂ) - ((flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ) +
            ((wordRademacher M h0:ℤ):ℂ)):=by
  have hpos:=h0.lt_of_ne (Ne.symm hz)
  obtain ⟨hνpos,hJpos⟩:=flt_and_fltDenominator_pos_of_hjStep M τ hτ hpos hjac
  rw [hNe] at hνpos hJpos
  have hN00:N 0 0=M 1 0:=by rw [<- hNe];exact (hjStep_snd_entries M).1
  have hMden:fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ =
      flt (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ *
        fltDenominator (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:=by
    rw [<- hNe];exact fltDenominator_hjStep M τ hτ
  have hMflt:flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ =
      ((hjStep M).1:ℝ) - 1 / flt (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:=by
    rw [<- hNe];exact flt_hjStep M τ hτ
  have hνC:((flt (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ) ≠ 0:=by
    exact_mod_cast hνpos.ne'
  have hJNC:((fltDenominator (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ) ≠ 0:=by
    exact_mod_cast hJpos.ne'
  have hc00:=wordSfExpArg_quadratic_coefficient hNe hMden hJNC
  rw [wordSfExpArg_step z τ h0 hz hNe h0N,wordRademacher_step h0 hz hNe h0N,mul_add,hihN,
    <- hN00,sfExpArg,faddeevSExpArg,hMflt,hMden]
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_intCast,Int.cast_add,Int.cast_sub,Int.cast_ofNat]
  rw [hc00]
  field_simp
  ring
theorem wordSfExpArg_eq {τ:ℝ} (hτ:Irrational τ) (z:ℝ) (M:SL(2,ℤ)) (h0:0 <= M 1 0)
    (hjac:0 < fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) :
    2*wordSfExpArg z τ M h0 =
      Real.pi*Complex.I*((M 1 0:ℤ):ℂ)*(z:ℂ) ^ 2 /
          ((fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ) +
        Real.pi*Complex.I*(z:ℂ) *
          (1 / ((fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ) - 1) +
        Real.pi*Complex.I / 6 *
          ((τ:ℂ) - ((flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ) +
            ((wordRademacher M h0:ℤ):ℂ)):=by
  induction M,h0 using wordSfExpArg.induct with
  | case1 M h0 hz _ => exact wordSfExpArg_eq_base z M h0 hz hjac
  | case2 M h0 hz hpos h0N _ _ ih =>
      have hJpos:=(flt_and_fltDenominator_pos_of_hjStep M τ hτ hpos hjac).2
      exact wordSfExpArg_eq_step hτ z h0 hz rfl h0N hjac (ih hJpos)
theorem norm_exp_two_wordSfExpArg_of_flt_eq_self {τ:ℝ} (hτ:Irrational τ) (z:ℝ)
    (M:SL(2,ℤ)) (h0:0 <= M 1 0)
    (hjac:0 < fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)
    (hfix:flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ=τ) :
    ‖Complex.exp (2*wordSfExpArg z τ M h0)‖=1:=by
  obtain ⟨x,hx⟩:∃ x:ℝ,2*wordSfExpArg z τ M h0=Real.pi*Complex.I*(x:ℂ):=by
    refine ⟨(M 1 0:ℤ)*z ^ 2 / fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ +
      z*(1 / fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ - 1) +
      (wordRademacher M h0:ℤ) / 6,?_⟩
    rw [wordSfExpArg_eq hτ z M h0 hjac,hfix]
    push_cast
    ring
  rw [hx,Complex.norm_exp]
  simp
theorem wordSigmaS_ne_zero {τ:ℝ} (hτ:Irrational τ) (z:ℝ)
    (hlat:SigmaSLatticeFree τ z) (M:SL(2,ℤ)) (h0:0 <= M 1 0)
    (hjac:0 < fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)
    (hdiv:∀ b:ℤ,z / fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ (b:ℝ)) :
    wordSigmaS z τ M h0 ≠ 0:=by
  have hfactor:(1:ℂ) - Complex.exp (-(2*Real.pi*Complex.I *
      ((z:ℂ) / ((fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ)))) ≠ 0:=by
    have h:=one_sub_exp_two_pi_I_ne_zero_of_forall_ne_int
      (-(z / fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)) fun b hb =>
        hdiv (-b) (by push_cast at hb ⊢;linarith)
    simpa only [Complex.ofReal_neg,Complex.ofReal_div,mul_neg] using h
  have hrhs:(1 - Complex.exp (-(2*Real.pi*Complex.I *
      ((z:ℂ) / ((fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ))))) *
      Complex.exp (2*wordSfExpArg z τ M h0) ≠ 0 :=
    mul_ne_zero hfactor (Complex.exp_ne_zero _)
  intro hz
  have hlhs:wordSigmaS z τ M h0*wordSigmaS (-z) τ M h0 *
      (1 - Complex.exp (-(2*Real.pi*Complex.I*(z:ℂ))))=0 :=
    mul_eq_zero.mpr (.inl (mul_eq_zero.mpr (.inl hz)))
  have href:=wordSigmaS_mul_neg hτ z hlat M h0 hjac
  rw [hlhs] at href
  exact hrhs href.symm
end SIC
end
section -- SICs.Cocycle.Modular.Reflection
noncomputable section
open ModularGroup MatrixGroups
open scoped MatrixGroups
namespace SIC
theorem sfModularCocycleReal_mul_neg {r:Fin 2 -> ℚ} {M:SL(2,ℤ)} {τ:ℝ}
    (hτ:Irrational τ) (hM:M ∈ gammaSubgroup r)
    (h0:0 <= M 1 0) (hjac:0 < fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)
    (hlat:SigmaSLatticeFree τ (fracSymplecticFormRat r τ)) :
    sfModularCocycleReal r M hM h0 τ *
          sfModularCocycleReal (-r) M (neg_mem_gammaSubgroup hM) h0 τ *
        ((1 - Complex.exp (-(2*Real.pi*Complex.I *
            ((fracSymplecticFormRat r τ:ℝ):ℂ)))) *
          ((-1:ℂ) ^ nQPInt r (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) *
            Complex.exp (2*Real.pi*Complex.I *
              ((nQPInt r (M:Matrix (Fin (2)) (Fin (2)) (ℤ)):ℂ) *
                  ((fracSymplecticFormRat r τ /
                    fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ) +
                (nQPInt r (M:Matrix (Fin (2)) (Fin (2)) (ℤ)):ℂ) *
                  ((nQPInt r (M:Matrix (Fin (2)) (Fin (2)) (ℤ)):ℂ)+1) / 2 *
                  ((flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ))) *
            (1 - Complex.exp (2*Real.pi*Complex.I *
              ((fracSymplecticFormRat r τ /
                fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ))))) =
      (1 - Complex.exp (-(2*Real.pi*Complex.I *
          ((fracSymplecticFormRat r τ /
            fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ)))) *
        Complex.exp (2*wordSfExpArg (fracSymplecticFormRat r τ) τ M h0) *
        (1 - Complex.exp (2*Real.pi*Complex.I *
          (((fracSymplecticFormRat r τ /
              fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ) +
            (nQPInt r (M:Matrix (Fin (2)) (Fin (2)) (ℤ)):ℂ) *
              ((flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ)))):=by
  set z:ℝ:=fracSymplecticFormRat r τ with hz
  set J:ℝ:=fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ with hJ
  set μ:ℝ:=flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ with hμ
  set n:ℤ:=nQPInt r (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) with hn
  set x:ℝ:=z / J with hx
  have hJ0:J ≠ 0:=hjac.ne'
  have hxC:((x:ℝ):ℂ)=((z:ℝ):ℂ) / ((J:ℝ):ℂ):=by rw [hx];push_cast;ring
  have hlatx:SigmaSLatticeFree μ x:=hlat.div_fltDenominator hJ0
  have hfac:∀ j:ℤ,
      (1:ℂ) - Complex.exp (2*Real.pi*Complex.I *
        (((x:ℝ):ℂ)+(j:ℂ)*((μ:ℝ):ℂ))) ≠ 0 :=
    fun j => hlatx.one_sub_exp_ne_zero j
  have hfacneg:∀ j:ℤ,
      (1:ℂ) - Complex.exp (2*Real.pi*Complex.I *
        (-((x:ℝ):ℂ)+(j:ℂ)*((μ:ℝ):ℂ))) ≠ 0:=by
    intro j
    have h:=hlatx.neg.one_sub_exp_ne_zero j
    rwa [Complex.ofReal_neg] at h
  have hP:qPochhammerFin n ((x:ℝ):ℂ) ((μ:ℝ):ℂ) ≠ 0 :=
    qPochhammerFin_ne_zero_of_forall_factor_ne_zero _ _ _ hfac
  have hQ:qPochhammerFin (-n) (-((x:ℝ):ℂ)) ((μ:ℝ):ℂ) ≠ 0 :=
    qPochhammerFin_ne_zero_of_forall_factor_ne_zero _ _ _ hfacneg
  have hword:=wordSigmaS_mul_neg hτ z hlat M h0 hjac
  have hrefl:=qPochhammerFin_mul_neg_reflect n ((x:ℝ):ℂ) ((μ:ℝ):ℂ) hfac
  have hr:¬ IsIntegralIndex r:=by
    intro h
    obtain ⟨a,ha⟩:=h 1
    obtain ⟨b,hb⟩:=h 0
    apply hlat a (-b)
    simp [z,fracSymplecticFormRat,ha,hb,sub_eq_add_neg]
  rw [sfModularCocycleReal_eq_of_not_isIntegralIndex hr,
    sfModularCocycleReal_eq_of_not_isIntegralIndex (hr ∘ (isIntegralIndex_neg_iff r).mp),
    fracSymplecticFormRat_neg,
    nQPInt_neg,<- hz,<- hJ,<- hμ,<- hn,<- hxC,
    show ((-z:ℝ):ℂ) / ((J:ℝ):ℂ)=-((x:ℝ):ℂ) from by rw [hxC];push_cast;ring,
    div_mul_div_comm,div_mul_eq_mul_div,div_eq_iff (mul_ne_zero hP hQ)]
  rw [<- hxC] at hword
  calc
    wordSigmaS z τ M h0*wordSigmaS (-z) τ M h0 *
        ((1 - Complex.exp (-(2*Real.pi*Complex.I*((z:ℝ):ℂ)))) *
          ((-1:ℂ) ^ n *
            Complex.exp (2*Real.pi*Complex.I *
              ((n:ℂ)*((x:ℝ):ℂ)+(n:ℂ)*((n:ℂ)+1) / 2*((μ:ℝ):ℂ))) *
            (1 - Complex.exp (2*Real.pi*Complex.I*((x:ℝ):ℂ)))))
        = (wordSigmaS z τ M h0*wordSigmaS (-z) τ M h0 *
            (1 - Complex.exp (-(2*Real.pi*Complex.I*((z:ℝ):ℂ))))) *
          ((-1:ℂ) ^ n *
            Complex.exp (2*Real.pi*Complex.I *
              ((n:ℂ)*((x:ℝ):ℂ)+(n:ℂ)*((n:ℂ)+1) / 2*((μ:ℝ):ℂ))) *
            (1 - Complex.exp (2*Real.pi*Complex.I*((x:ℝ):ℂ)))):=by ring
    _=((1 - Complex.exp (-(2*Real.pi*Complex.I*((x:ℝ):ℂ)))) *
          Complex.exp (2*wordSfExpArg z τ M h0)) *
        (qPochhammerFin n ((x:ℝ):ℂ) ((μ:ℝ):ℂ) *
          qPochhammerFin (-n) (-((x:ℝ):ℂ)) ((μ:ℝ):ℂ) *
          (1 - Complex.exp (2*Real.pi*Complex.I *
            (((x:ℝ):ℂ)+(n:ℂ)*((μ:ℝ):ℂ))))):=by
        rw [hword,<- hrefl]
    _=_:=by ring
theorem sfModularCocycleReal_mul_neg_of_flt_eq_self {r:Fin 2 -> ℚ} {M:SL(2,ℤ)} {τ:ℝ}
    (hτ:Irrational τ) (hM:M ∈ gammaSubgroup r)
    (h0:0 <= M 1 0) (hjac:0 < fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)
    (hfix:flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ=τ)
    (hlat:SigmaSLatticeFree τ (fracSymplecticFormRat r τ)) :
    sfModularCocycleReal r M hM h0 τ *
        sfModularCocycleReal (-r) M (neg_mem_gammaSubgroup hM) h0 τ =
      (-1:ℂ) ^ nQPInt r (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) *
        (Complex.exp (2*Real.pi*Complex.I*((fracSymplecticFormRat r τ:ℝ):ℂ)) *
          Complex.exp (-(2*Real.pi*Complex.I *
            ((fracSymplecticFormRat r τ /
              fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ))) *
          Complex.exp (-(2*Real.pi*Complex.I *
            ((nQPInt r (M:Matrix (Fin (2)) (Fin (2)) (ℤ)):ℂ) *
                ((fracSymplecticFormRat r τ /
                  fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ) +
              (nQPInt r (M:Matrix (Fin (2)) (Fin (2)) (ℤ)):ℂ) *
                ((nQPInt r (M:Matrix (Fin (2)) (Fin (2)) (ℤ)):ℂ)+1) / 2*(τ:ℂ))))) *
        Complex.exp (2*wordSfExpArg (fracSymplecticFormRat r τ) τ M h0):=by
  set z:ℝ:=fracSymplecticFormRat r τ with hz
  set J:ℝ:=fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ with hJdef
  set x:ℝ:=z / J with hxdef
  set n:ℤ:=nQPInt r (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) with hn
  set A:ℂ:=Complex.exp (2*Real.pi*Complex.I*((z:ℝ):ℂ)) with hA
  set Am:ℂ:=Complex.exp (-(2*Real.pi*Complex.I*((z:ℝ):ℂ))) with hAm
  set B:ℂ:=Complex.exp (2*Real.pi*Complex.I*((x:ℝ):ℂ)) with hB
  set Bm:ℂ:=Complex.exp (-(2*Real.pi*Complex.I*((x:ℝ):ℂ))) with hBm
  set C:ℂ:=Complex.exp (2*Real.pi*Complex.I *
    ((n:ℂ)*((x:ℝ):ℂ)+(n:ℂ)*((n:ℂ)+1) / 2*(τ:ℂ))) with hC
  set Cm:ℂ:=Complex.exp (-(2*Real.pi*Complex.I *
    ((n:ℂ)*((x:ℝ):ℂ)+(n:ℂ)*((n:ℂ)+1) / 2*(τ:ℂ)))) with hCm
  set E:ℂ:=Complex.exp (2*wordSfExpArg z τ M h0) with hE
  set P:ℂ:=sfModularCocycleReal r M hM h0 τ *
    sfModularCocycleReal (-r) M (neg_mem_gammaSubgroup hM) h0 τ with hP
  have hinv:∀ w:ℂ,Complex.exp (-w)*Complex.exp w=1:=by
    intro w;rw [<- Complex.exp_add];simp
  have hAmA:Am*A=1:=hinv _
  have hBmB:Bm*B=1:=hinv _
  have hCmC:Cm*C=1:=hinv _
  have hsq:((-1:ℂ) ^ n)*((-1:ℂ) ^ n)=1:=by
    rw [<- zpow_add₀ (by norm_num:(-1:ℂ) ≠ 0)]
    exact Even.neg_one_zpow ⟨n,by ring⟩
  have hreflA:(1:ℂ) - Am=-Am*(1 - A):=by
    rw [hAm,hA];linear_combination -hinv (2*Real.pi*Complex.I*((z:ℝ):ℂ))
  have hreflB:(1:ℂ) - Bm=-Bm*(1 - B):=by
    rw [hBm,hB];linear_combination -hinv (2*Real.pi*Complex.I*((x:ℝ):ℂ))
  have hlatx:SigmaSLatticeFree (flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) x :=
    hlat.div_fltDenominator hjac.ne'
  rw [hfix] at hlatx
  have hA1:(1:ℂ) - A ≠ 0:=by
    have h:=hlat.one_sub_exp_ne_zero (j:=0)
    rw [hA]
    simpa using h
  have hB1:(1:ℂ) - B ≠ 0:=by
    have h:=hlatx.one_sub_exp_ne_zero (j:=0)
    rw [hB]
    simpa using h
  obtain ⟨m,hm⟩:=div_fltDenominator_add_nQPInt_mul hM hfix hjac.ne'
  have hend:Complex.exp (2*Real.pi*Complex.I *
      (((x:ℝ):ℂ)+(n:ℂ)*(τ:ℂ)))=A:=by
    have hmC:((x:ℝ):ℂ)+(n:ℂ)*(τ:ℂ)=((z:ℝ):ℂ)+(m:ℂ):=by
      rw [<- hxdef,<- hn] at hm
      exact_mod_cast congrArg (fun t:ℝ => (t:ℂ)) hm
    rw [hmC,hA,
      show (2:ℂ)*Real.pi*Complex.I*(((z:ℝ):ℂ)+(m:ℂ)) =
        2*Real.pi*Complex.I*((z:ℝ):ℂ)+(m:ℂ)*(2*Real.pi*Complex.I) from by ring,
      Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  have hbig:=sfModularCocycleReal_mul_neg hτ hM h0 hjac hlat
  rw [<- hz,<- hJdef,<- hn,hfix] at hbig
  rw [<- hxdef,hend,<- hAm,<- hB,<- hBm,<- hC,<- hE] at hbig
  have hcan:P*Am*((-1:ℂ) ^ n*C)=Bm*E:=by
    refine mul_right_cancel₀ (mul_ne_zero hA1 hB1) ?_
    rw [hreflA,hreflB] at hbig
    linear_combination -hbig
  calc P=P*(Am*A)*(Cm*C)*(((-1:ℂ) ^ n)*((-1:ℂ) ^ n)):=by
        rw [hAmA,hCmC,hsq];ring
    _=P*Am*((-1:ℂ) ^ n*C)*(A*Cm*(-1:ℂ) ^ n):=by ring
    _=Bm*E*(A*Cm*(-1:ℂ) ^ n):=by rw [hcan]
    _=(-1:ℂ) ^ n*(A*Bm*Cm)*E:=by ring
theorem norm_sfModularCocycleReal_mul_neg_of_flt_eq_self {r:Fin 2 -> ℚ} {M:SL(2,ℤ)}
    {τ:ℝ} (hτ:Irrational τ) (hM:M ∈ gammaSubgroup r)
    (h0:0 <= M 1 0) (hjac:0 < fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)
    (hfix:flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ=τ)
    (hlat:SigmaSLatticeFree τ (fracSymplecticFormRat r τ)) :
    ‖sfModularCocycleReal r M hM h0 τ *
        sfModularCocycleReal (-r) M (neg_mem_gammaSubgroup hM) h0 τ‖=1:=by
  have hphase:∀ x:ℝ,‖Complex.exp (2*Real.pi*Complex.I*(x:ℂ))‖=1:=by
    intro x
    rw [Complex.norm_exp]
    simp
  have hphase':∀ x:ℝ,‖Complex.exp (-(2*Real.pi*Complex.I*(x:ℂ)))‖=1:=by
    intro x
    rw [Complex.norm_exp]
    simp
  rw [sfModularCocycleReal_mul_neg_of_flt_eq_self hτ hM h0 hjac hfix hlat]
  simp only [norm_mul,norm_zpow,norm_neg,norm_one,one_zpow,one_mul,hphase,hphase',
    norm_exp_two_wordSfExpArg_of_flt_eq_self hτ _ M h0 hjac hfix]
  rw [show (2:ℂ)*Real.pi*Complex.I *
        ((nQPInt r (M:Matrix (Fin (2)) (Fin (2)) (ℤ)):ℂ) *
            ((fracSymplecticFormRat r τ /
              fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ) +
          (nQPInt r (M:Matrix (Fin (2)) (Fin (2)) (ℤ)):ℂ) *
            ((nQPInt r (M:Matrix (Fin (2)) (Fin (2)) (ℤ)):ℂ)+1) / 2*(τ:ℂ)) =
      2*Real.pi*Complex.I *
        (((nQPInt r (M:Matrix (Fin (2)) (Fin (2)) (ℤ)):ℝ) *
            (fracSymplecticFormRat r τ /
              fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) +
          (nQPInt r (M:Matrix (Fin (2)) (Fin (2)) (ℤ)):ℝ) *
            ((nQPInt r (M:Matrix (Fin (2)) (Fin (2)) (ℤ)):ℝ)+1) / 2*τ:ℝ):ℂ) from by
      push_cast;ring,
    hphase']
  ring
end SIC
end
end
section -- SICs.SpecialFunctions.QPochhammer.Infinite
noncomputable section
open Complex Real Filter
open scoped Topology
namespace SIC
public noncomputable def qPochhammer (z τ:ℂ):ℂ :=
  ∏' j:ℕ,(1 - Complex.exp (2*π*I*(z+j*τ)))
lemma qPochhammer_add_intCast (z τ:ℂ) (k:ℤ) :
    qPochhammer (z+k) τ=qPochhammer z τ:=by
  unfold qPochhammer
  refine tprod_congr fun j => ?_
  congr 1
  exact exp_two_pi_I_eq_of_sub_intCast _ _ k (by ring)
lemma qPochhammer_intCast_sub_natCast_mul_eq_zero (k:ℤ) (j:ℕ) (τ:ℂ) :
    qPochhammer ((k:ℂ) - (j:ℂ)*τ) τ=0:=by
  unfold qPochhammer
  apply tprod_of_exists_eq_zero
  refine ⟨j,?_⟩
  rw [show (2:ℂ)*π*I*((k:ℂ) - (j:ℂ)*τ+(j:ℂ)*τ) =
      (k:ℂ)*(2*π*I) by ring,
    Complex.exp_int_mul_two_pi_mul_I,sub_self]
lemma qPochhammer_zero (τ:ℂ):qPochhammer 0 τ=0:=by
  simpa using qPochhammer_intCast_sub_natCast_mul_eq_zero 0 0 τ
lemma qPochhammer_exp_add_nat_mul (z τ:ℂ) (j:ℕ) :
    Complex.exp (2*π*I*(z+j*τ)) =
      Complex.exp (2*π*I*z)*Complex.exp (2*π*I*τ) ^ j:=by
  rw [show (2:ℂ)*π*I*(z+j*τ) =
      2*π*I*z+j*(2*π*I*τ) by ring,
    Complex.exp_add,Complex.exp_nat_mul]
lemma qPochhammer_exp_period_norm_lt_one (τ:ℂ) (hτ:0 < τ.im) :
    ‖Complex.exp (2*π*I*τ)‖ < 1:=by
  have hre:(2*(π:ℂ)*I*τ).re=-(2*π*τ.im):=by
    simp [Complex.mul_re,Complex.mul_im]
  rw [Complex.norm_exp,hre]
  exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
lemma qPochhammer_tau_add_intCast (z τ:ℂ) (k:ℤ) :
    qPochhammer z (τ+k)=qPochhammer z τ:=by
  unfold qPochhammer
  refine tprod_congr fun j => ?_
  congr 1
  exact exp_two_pi_I_eq_of_sub_intCast _ _ ((j:ℤ)*k) (by push_cast;ring)
lemma qPochhammer_summable_norm (z τ:ℂ) (hτ:0 < τ.im) :
    Summable (fun j:ℕ => ‖Complex.exp (2*π*I*(z+j*τ))‖):=by
  have hgeom:Summable (fun j:ℕ =>
      ‖Complex.exp (2*π*I*z)‖*‖Complex.exp (2*π*I*τ)‖ ^ j) :=
    (summable_geometric_of_lt_one (norm_nonneg _)
      (qPochhammer_exp_period_norm_lt_one τ hτ)).mul_left _
  apply hgeom.congr
  intro j
  rw [qPochhammer_exp_add_nat_mul,norm_mul,norm_pow]
lemma qPochhammer_multipliable (z τ:ℂ) (hτ:0 < τ.im) :
    Multipliable (fun j:ℕ => 1 - Complex.exp (2*π*I*(z+j*τ))):=by
  have hs:=(qPochhammer_summable_norm z τ hτ).of_norm.neg
  simpa only [sub_eq_add_neg] using Complex.multipliable_one_add_of_summable hs
lemma qPochhammer_hasProdLocallyUniformly (τ:ℂ) (hτ:0 < τ.im) :
    HasProdLocallyUniformly
      (fun j:ℕ => fun z:ℂ => 1 - Complex.exp (2*π*I*(z+j*τ)))
      (fun z => qPochhammer z τ):=by
  apply hasProdLocallyUniformly_of_forall_compact
  intro K hK
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · subst K
    rw [hasProdUniformlyOn_iff_tendstoUniformlyOn]
    exact tendstoUniformlyOn_empty
  · have hq:=qPochhammer_exp_period_norm_lt_one τ hτ
    have hbound:BddAbove
        ((fun z:ℂ => ‖Complex.exp (2*π*I*z)‖) '' K) :=
      hK.bddAbove_image (by fun_prop)
    obtain ⟨C,hC⟩:=bddAbove_def.mp hbound
    obtain ⟨z₀,hz₀⟩:=hKne
    have hC0:0 <= C :=
      (norm_nonneg (Complex.exp (2*π*I*z₀))).trans
        (hC _ (show ‖Complex.exp (2*π*I*z₀)‖ ∈
          (fun z:ℂ => ‖Complex.exp (2*π*I*z)‖) '' K from ⟨z₀,hz₀,rfl⟩))
    let u:ℕ -> ℝ:=fun j => C*‖Complex.exp (2*π*I*τ)‖ ^ j
    have hu:Summable u :=
      (summable_geometric_of_lt_one (norm_nonneg _) hq).mul_left C
    have hmajor:∀ j:ℕ,∀ z ∈ K,
        ‖-Complex.exp (2*π*I*(z+j*τ))‖ <= u j:=by
      intro j z hz
      rw [norm_neg,qPochhammer_exp_add_nat_mul,norm_mul,norm_pow]
      exact mul_le_mul_of_nonneg_right
        (hC _ (show ‖Complex.exp (2*π*I*z)‖ ∈
          (fun w:ℂ => ‖Complex.exp (2*π*I*w)‖) '' K from ⟨z,hz,rfl⟩))
        (pow_nonneg (norm_nonneg _) _)
    simpa only [qPochhammer,sub_eq_add_neg] using
      hu.hasProdUniformlyOn_nat_one_add hK
      (Filter.Eventually.of_forall hmajor) (fun _ => by fun_prop)
lemma qPochhammer_differentiable (τ:ℂ) (hτ:0 < τ.im) :
    Differentiable ℂ (fun z => qPochhammer z τ):=by
  rw [<- differentiableOn_univ]
  apply (qPochhammer_hasProdLocallyUniformly τ hτ).tendstoLocallyUniformly_finsetRange
    |>.tendstoLocallyUniformlyOn.differentiableOn
  · exact Filter.Eventually.of_forall fun _ => by
      apply Differentiable.differentiableOn
      fun_prop
  · exact isOpen_univ
lemma qPochhammer_continuous (τ:ℂ) (hτ:0 < τ.im) :
    Continuous (fun z => qPochhammer z τ) :=
  (qPochhammer_differentiable τ hτ).continuous
lemma qPochhammer_ne_zero_iff (z τ:ℂ) (hτ:0 < τ.im) :
    qPochhammer z τ ≠ 0 <->
      ∀ j:ℕ,1 - Complex.exp (2*π*I*(z+j*τ)) ≠ 0:=by
  constructor
  · intro hproduct j hfactor
    apply hproduct
    unfold qPochhammer
    exact tprod_of_exists_eq_zero ⟨j,hfactor⟩
  · intro hfactors
    unfold qPochhammer
    simpa only [sub_eq_add_neg] using
      tprod_one_add_ne_zero_of_summable
        (f:=fun j:ℕ => -Complex.exp (2*π*I*(z+j*τ)))
        (fun j => by simpa only [sub_eq_add_neg] using hfactors j)
        (by simpa only [norm_neg] using qPochhammer_summable_norm z τ hτ)
lemma qPochhammer_eq_zero_iff (z τ:ℂ) (hτ:0 < τ.im) :
    qPochhammer z τ=0 <->
      ∃ j:ℕ,∃ k:ℤ,z=k - j*τ:=by
  constructor
  · intro hzero
    have hfactor:¬ ∀ j:ℕ,
        1 - Complex.exp (2*π*I*(z+j*τ)) ≠ 0:=by
      intro h
      exact (qPochhammer_ne_zero_iff z τ hτ).mpr h hzero
    push Not at hfactor
    obtain ⟨j,hj⟩:=hfactor
    rw [sub_eq_zero] at hj
    obtain ⟨k,hk⟩:=Complex.exp_eq_one_iff.mp hj.symm
    have harg:z+(j:ℂ)*τ=(k:ℂ):=by
      apply mul_right_cancel₀ Complex.two_pi_I_ne_zero
      calc
        (z+(j:ℂ)*τ)*(2*π*I)=2*π*I*(z+j*τ):=by ring
        _=(k:ℂ)*(2*π*I):=hk
    exact ⟨j,k,by linear_combination harg⟩
  · rintro ⟨j,k,rfl⟩
    exact qPochhammer_intCast_sub_natCast_mul_eq_zero k j τ
theorem isPeriodLatticePoint_of_qPochhammer_add_zero (τ:ℂ) (hτ:0 < τ.im)
    (n:ℤ) {z:ℂ} (hz:qPochhammer (z+n*τ) τ=0) :
    IsPeriodLatticePoint τ z:=by
  obtain ⟨j,k,hrow⟩:=(qPochhammer_eq_zero_iff _ τ hτ).mp hz
  refine ⟨k,-(n+j),?_⟩
  push_cast
  linear_combination hrow
theorem qPochhammer_ne_zero_of_not_isPeriodLatticePoint {z τ:ℂ} (hτ:0 < τ.im)
    (h:¬ IsPeriodLatticePoint τ z):qPochhammer z τ ≠ 0:=by
  intro hzero
  exact h (isPeriodLatticePoint_of_qPochhammer_add_zero τ hτ 0
    (by simpa using hzero))
theorem qPochhammer_intCast_mul_add_ofReal_ne_zero (τ:ℂ) (hτ:0 < τ.im) (p:ℤ) (y:ℝ)
    (hy:∀ n:ℤ,y ≠ n):qPochhammer ((p:ℂ)*τ+y) τ ≠ 0:=by
  intro hzero
  apply not_isPeriodLatticePoint_ofReal τ hτ.ne' y hy
  exact isPeriodLatticePoint_of_qPochhammer_add_zero τ hτ p
    (by simpa only [add_comm] using hzero)
theorem eventually_qPochhammer_ne_zero (τ z:ℂ) (hτ:0 < τ.im) :
    ∀ᶠ w in 𝓝[≠] z,qPochhammer w τ ≠ 0 :=
  (eventually_not_isPeriodLatticePoint τ hτ.ne' z).mono
    fun _ hw => qPochhammer_ne_zero_of_not_isPeriodLatticePoint hτ hw
theorem finite_qPochhammer_add_int_mul_zeros_inter_compact (τ y:ℂ)
    (hτ:0 < τ.im) (n:ℤ) {K:Set ℂ} (hK:IsCompact K) :
    (K ∩ {z | qPochhammer (z+y+n*τ) τ=0}).Finite:=by
  let S:=K ∩ {z | qPochhammer (z+y+n*τ) τ=0}
  have hKy:IsCompact ((fun z:ℂ => z+y) '' K):=hK.image (continuous_add_const y)
  have hfinite:(((fun z:ℂ => z+y) '' K) ∩
      {z | IsPeriodLatticePoint τ z}).Finite:=finite_periodLattice_inter_compact τ hτ.ne' hKy
  have hsubset:(fun z:ℂ => z+y) '' S ⊆
      ((fun z:ℂ => z+y) '' K) ∩ {z | IsPeriodLatticePoint τ z}:=by
    rintro _ ⟨z,⟨hzK,hz⟩,rfl⟩
    refine ⟨⟨z,hzK,rfl⟩,?_⟩
    exact isPeriodLatticePoint_of_qPochhammer_add_zero τ hτ n
      (by simpa [add_assoc] using hz)
  exact Set.Finite.of_finite_image (hfinite.subset hsubset)
    (fun _ _ _ _ h => add_right_cancel h)
theorem eventually_qPochhammer_div_add_ne_zero (a b σ z:ℂ) (ha:a ≠ 0)
    (hσ:0 < σ.im) :
    ∀ᶠ w in 𝓝[≠] z,qPochhammer (w / a+b) σ ≠ 0:=by
  have ht:Tendsto (fun w:ℂ => w / a+b) (𝓝[≠] z) (𝓝[≠] (z / a+b)):=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · exact (((continuous_id.div_const a).add_const b).tendsto z).mono_left inf_le_left
    · filter_upwards [self_mem_nhdsWithin] with w hw
      intro h
      exact hw ((div_left_inj' ha).mp (add_right_cancel h))
  exact ht.eventually (eventually_qPochhammer_ne_zero σ (z / a+b) hσ)
theorem eventually_qPochhammer_add_int_mul_ne_zero (τ y:ℂ)
    (hτ:0 < τ.im) (n:ℤ) (z:ℂ) :
    ∀ᶠ w in 𝓝[≠] z,qPochhammer (w+y+n*τ) τ ≠ 0:=by
  simpa only [div_one,add_assoc] using
    (eventually_qPochhammer_div_add_ne_zero 1 (y+n*τ) τ z (by simp) hτ)
lemma im_nonpos_of_qPochhammer_eq_zero {z τ:ℂ} (hτ:0 < τ.im) (hz:qPochhammer z τ=0) :
    z.im <= 0:=by
  obtain ⟨j,k,rfl⟩:=(qPochhammer_eq_zero_iff z τ hτ).mp hz
  simp only [Complex.sub_im,Complex.intCast_im,Complex.mul_im,
    Complex.natCast_re,Complex.natCast_im,zero_mul,add_zero,zero_sub]
  exact neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) hτ.le)
lemma neg_one_div_im_pos (τ:ℂ) (hτ:0 < τ.im):0 < (-1 / τ:ℂ).im:=by
  have hτne:τ ≠ 0:=fun h => by simp [h] at hτ
  have hnormSq:0 < Complex.normSq τ:=Complex.normSq_pos.mpr hτne
  rw [show (-1 / τ:ℂ)=-(τ⁻¹) by ring,Complex.neg_im,Complex.inv_im,
    neg_div,neg_neg]
  exact div_pos hτ hnormSq
lemma qPochhammerFin_natCast_mul_qPochhammer_add (k:ℕ) (z τ:ℂ)
    (hτ:0 < τ.im) :
    qPochhammerFin (k:ℤ) z τ*qPochhammer (z+k*τ) τ=qPochhammer z τ:=by
  set f:ℕ -> ℂ:=fun j => 1 - Complex.exp (2*π*I*(z+j*τ)) with hf
  have hshift:(fun j:ℕ => f (j+k)) =
      fun j:ℕ => 1 - Complex.exp (2*π*I*(z+k*τ+j*τ)):=by
    funext j
    simp only [hf]
    congr 2
    push_cast
    ring
  have hmul_shift:Multipliable (fun j:ℕ => f (j+k)):=by
    rw [hshift]
    exact qPochhammer_multipliable (z+k*τ) τ hτ
  have hsplit:=hmul_shift.prod_mul_tprod_nat_mul'
  rw [show (∏' i,f (i+k))=qPochhammer (z+k*τ) τ from by rw [hshift];rfl,
      show (∏' i,f i)=qPochhammer z τ from rfl] at hsplit
  rw [<- hsplit,qPochhammerFin_natCast]
theorem qPochhammer_add_natCast_mul_ne_zero (N:ℕ) (z τ:ℂ)
    (hτ:0 < τ.im) (hz:qPochhammer z τ ≠ 0) :
    qPochhammer (z+(N:ℂ)*τ) τ ≠ 0:=by
  intro hzero
  apply hz
  rw [<- qPochhammerFin_natCast_mul_qPochhammer_add N z τ hτ,hzero,mul_zero]
theorem qPochhammer_add_intCast_mul_ne_zero (N:ℤ) (z τ:ℂ)
    (hN:0 <= N) (hτ:0 < τ.im) (hz:qPochhammer z τ ≠ 0) :
    qPochhammer (z+(N:ℂ)*τ) τ ≠ 0:=by
  have hcast:(N.toNat:ℂ)=(N:ℂ):=by exact_mod_cast Int.toNat_of_nonneg hN
  simpa only [hcast] using qPochhammer_add_natCast_mul_ne_zero N.toNat z τ hτ hz
theorem qPochhammer_add_intCast_mul_add_intCast (z τ:ℂ) (hτ:0 < τ.im) (m n:ℤ)
    (hm:qPochhammerFin m z τ ≠ 0) :
    qPochhammer (z+m*τ+n) τ =
      (qPochhammerFin m z τ)⁻¹*qPochhammer z τ:=by
  rw [show z+(m:ℂ)*τ+(n:ℂ)=(z+(m:ℂ)*τ)+(n:ℂ) from by ring,
    qPochhammer_add_intCast]
  rcases Int.lt_or_le m 0 with hm0 | hm0
  case inr =>
    have hk:(m.toNat:ℂ)=(m:ℂ):=by exact_mod_cast Int.toNat_of_nonneg hm0
    have hcore:=qPochhammerFin_natCast_mul_qPochhammer_add m.toNat z τ hτ
    rw [show ((m.toNat:ℤ))=m from Int.toNat_of_nonneg hm0,hk] at hcore
    rw [<- hcore,<- mul_assoc,inv_mul_cancel₀ hm,one_mul]
  · set k:=(-m).toNat with hkdef
    have hbase:z+(m:ℂ)*τ+(k:ℂ)*τ=z:=by
      have hmk:m+(k:ℤ)=0:=by rw [hkdef];omega
      have hmk':(m:ℂ)+(k:ℂ)=0:=by exact_mod_cast hmk
      linear_combination τ*hmk'
    have hcore:=qPochhammerFin_natCast_mul_qPochhammer_add k (z+(m:ℂ)*τ) τ hτ
    rw [hbase] at hcore
    have hHeq:qPochhammerFin (k:ℤ) (z+(m:ℂ)*τ) τ=(qPochhammerFin m z τ)⁻¹:=by
      rw [qPochhammerFin_natCast]
      unfold qPochhammerFin
      rw [if_neg hm0.ne,if_neg (by omega:¬ (0:ℤ) < m),<- hkdef,inv_inv]
      apply Finset.prod_congr rfl
      intro j _
      congr 2
      push_cast
      ring
    rw [<- hcore,hHeq]
end SIC
end
end
section -- SICs.Cocycle.UpperHalfPlane
noncomputable section
open Complex Real
open scoped Topology
open scoped MatrixGroups
namespace SIC
theorem tendsto_ofReal_add_I_div (τ:ℝ) :
    Filter.Tendsto (fun k:ℕ => (τ:ℂ)+I*(1 / ((k:ℂ)+1))) Filter.atTop
      (nhds (τ:ℂ)):=by
  convert (postTransparency:=.default) tendsto_const_nhds.add
    (tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℂ))) using 1
  all_goals simp
theorem im_ofReal_add_I_div_pos (τ:ℝ) (k:ℕ):0 < ((τ:ℂ)+I*(1 / ((k:ℂ)+1))).im:=by
  norm_num [Complex.div_im,Complex.normSq]
  positivity
public noncomputable def sfJacobiCocycleUHP (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) (z τ:ℂ):ℂ:=by
  classical
  let f:=fun w => qPochhammer (w / fltDenominator M τ) (flt M τ) / qPochhammer w τ
  exact if qPochhammer z τ ≠ 0 then f z else toMeromorphicNFAt f z z
lemma sfJacobiCocycleUHP_eq_quotient (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) (z τ:ℂ)
    (hden:qPochhammer z τ ≠ 0) :
    sfJacobiCocycleUHP M z τ =
      qPochhammer (z / fltDenominator M τ) (flt M τ) / qPochhammer z τ:=by
  simp [sfJacobiCocycleUHP,hden]
private lemma meromorphicAt_sfJacobiQuotient (M:SL(2,ℤ)) (τ:ℂ) (hτ:0 < τ.im)
    (z:ℂ):MeromorphicAt (fun w =>
      qPochhammer (w / fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)
        (flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) / qPochhammer w τ) z:=by
  have hnum:=(qPochhammer_differentiable _ (flt_im_pos M hτ)).comp
    (show Differentiable ℂ (fun w => w / fltDenominator M τ) by fun_prop)
  exact (hnum.analyticAt z).meromorphicAt.div
    ((qPochhammer_differentiable τ hτ).analyticAt z).meromorphicAt
lemma sfJacobiCocycleUHP_eq_toMeromorphicNFAt (M:SL(2,ℤ)) (z τ:ℂ) (hτ:0 < τ.im) :
    sfJacobiCocycleUHP M z τ=toMeromorphicNFAt (fun w =>
      qPochhammer (w / fltDenominator M τ) (flt M τ) / qPochhammer w τ) z z:=by
  classical
  by_cases hden:qPochhammer z τ ≠ 0
  · rw [sfJacobiCocycleUHP_eq_quotient _ _ _ hden]
    have hnum:=(qPochhammer_differentiable _ (flt_im_pos M hτ)).comp
      (show Differentiable ℂ (fun w => w / fltDenominator M τ) by fun_prop)
    exact (congrFun (toMeromorphicNFAt_eq_self.mpr
      (((hnum.analyticAt z).div ((qPochhammer_differentiable τ hτ).analyticAt z)
        hden).meromorphicNFAt)) z).symm
  · simp [sfJacobiCocycleUHP,hden]
lemma sfJacobiCocycleUHP_eq_quotient_of_num_ne_zero (M:SL(2,ℤ)) (z τ:ℂ)
    (hτ:0 < τ.im)
    (hnum:qPochhammer (z / fltDenominator M τ) (flt M τ) ≠ 0) :
    sfJacobiCocycleUHP M z τ =
      qPochhammer (z / fltDenominator M τ) (flt M τ) / qPochhammer z τ:=by
  rw [sfJacobiCocycleUHP_eq_toMeromorphicNFAt M z τ hτ]
  have hn:=(qPochhammer_differentiable _ (flt_im_pos M hτ)).comp
    (show Differentiable ℂ (fun w => w / fltDenominator M τ) by fun_prop)
  exact congrFun (toMeromorphicNFAt_eq_self.mpr (MeromorphicNFOn.div
    (hn.analyticAt z) ((qPochhammer_differentiable τ hτ).analyticAt z).meromorphicNFAt
    (Or.inr hnum))) z
lemma sfJacobiCocycleUHP_meromorphicNFAt (M:SL(2,ℤ)) (τ:ℂ) (hτ:0 < τ.im) (z:ℂ) :
    MeromorphicNFAt (fun w => sfJacobiCocycleUHP M w τ) z:=by
  let f:=fun w => qPochhammer (w / fltDenominator M τ) (flt M τ) / qPochhammer w τ
  have hf:MeromorphicOn f Set.univ:=fun w _ => meromorphicAt_sfJacobiQuotient M τ hτ w
  have heq:(fun w => sfJacobiCocycleUHP M w τ)=toMeromorphicNFOn f Set.univ:=by
    funext w
    rw [sfJacobiCocycleUHP_eq_toMeromorphicNFAt M w τ hτ,
      toMeromorphicNFOn_eq_toMeromorphicNFAt hf (Set.mem_univ w)]
  rw [heq]
  exact meromorphicNFOn_toMeromorphicNFOn f Set.univ (Set.mem_univ z)
theorem sfJacobiCocycle_inv_mul_self (M:SL(2,ℤ)) (z τ:ℂ)
    (hτ:fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0)
    (hA:qPochhammer (z / fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)
        (flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) ≠ 0)
    (hB:qPochhammer z τ ≠ 0) :
    sfJacobiCocycleUHP ((M⁻¹:SL(2,ℤ)) :
          Matrix (Fin (2)) (Fin (2)) (ℤ))
        (z / fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)
        (flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) *
      sfJacobiCocycleUHP (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) z τ=1:=by
  have hflt:=flt_inv_flt M τ hτ
  have hfltd:=fltDenominator_inv_flt M τ hτ
  rw [sfJacobiCocycleUHP_eq_quotient _ _ _ hA,
    sfJacobiCocycleUHP_eq_quotient _ _ _ hB]
  rw [hflt,show z / fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ /
      fltDenominator ((M⁻¹:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ))
        (flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)=z from by
    rw [div_div,mul_comm,hfltd,div_one]]
  field_simp
theorem sfJacobiCocycle_mul_of_num_ne_zero (M M':SL(2,ℤ)) (z τ:ℂ)
    (hτ:0 < τ.im)
    (hnum:qPochhammer (z / fltDenominator (M*M':SL(2,ℤ)) τ)
      (flt (M*M':SL(2,ℤ)) τ) ≠ 0)
    (hmid:qPochhammer (z / fltDenominator M' τ) (flt M' τ) ≠ 0) :
    sfJacobiCocycleUHP (M*M':SL(2,ℤ)) z τ =
      sfJacobiCocycleUHP M (z / fltDenominator M' τ) (flt M' τ) *
        sfJacobiCocycleUHP M' z τ:=by
  have hden:=fltDenominator_ne_zero_of_im_ne_zero M' hτ.ne'
  rw [sfJacobiCocycleUHP_eq_quotient_of_num_ne_zero _ _ _ hτ hnum,
    sfJacobiCocycleUHP_eq_quotient _ _ _ hmid,
    sfJacobiCocycleUHP_eq_quotient_of_num_ne_zero _ _ _ hτ hmid]
  simp only [Matrix.SpecialLinearGroup.coe_mul,fltDenominator_mul _ _ _ hden,
    flt_mul _ _ _ hden,div_div]
  field_simp
theorem sfJacobiCocycle_T_zpow (k:ℤ) (z τ:ℂ) (hz:qPochhammer z τ ≠ 0) :
    sfJacobiCocycleUHP ((ModularGroup.T ^ k:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ)) z τ
      = 1:=by
  rw [sfJacobiCocycleUHP_eq_quotient _ _ _ hz,fltDenominator_T_zpow,flt_T_zpow,div_one,
    qPochhammer_tau_add_intCast,div_self hz]
theorem sfJacobiCocycle_T_zpow_mul (k:ℤ) (N:SL(2,ℤ)) (z τ:ℂ) (hτ:0 < τ.im) :
    sfJacobiCocycleUHP ((ModularGroup.T ^ k*N:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ)) z τ =
      sfJacobiCocycleUHP (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) z τ:=by
  have hden:fltDenominator (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0 :=
    fltDenominator_ne_zero_of_im_ne_zero N hτ.ne'
  simp only [sfJacobiCocycleUHP,Matrix.SpecialLinearGroup.coe_mul,
    fltDenominator_mul _ _ _ hden,fltDenominator_T_zpow,one_mul,
    flt_mul _ _ _ hden,flt_T_zpow,qPochhammer_tau_add_intCast]
public noncomputable def sfPeriodProduct (r:Fin 2 -> ℚ) (τ:ℂ):ℂ :=
  qPochhammer (fracSymplecticFormRat r τ) τ
private lemma one_sub_pow_eq_prod_one_sub_mul (a:ℕ) (ha:0 < a) (w:ℂ) :
    1 - w ^ a=∏ i ∈ Finset.range a,(1 - w*Complex.exp (2*π*I / a) ^ i):=by
  rcases eq_or_ne w 0 with hw | hw
  · simp [hw,zero_pow ha.ne']
  · set ζ:ℂ:=Complex.exp (2*π*I / a) with hζ_def
    have hζ:IsPrimitiveRoot ζ a:=Complex.isPrimitiveRoot_exp a ha.ne'
    have hpoly:=X_pow_sub_C_eq_prod (α:=(1:ℂ)) (a:=(1:ℂ)) hζ ha (one_pow a)
    have heval:=congrArg (Polynomial.eval (1 / w)) hpoly
    simp only [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,
      Polynomial.eval_prod,mul_one] at heval
    have hlhs:w ^ a*((1 / w) ^ a - 1)=1 - w ^ a:=by
      rw [mul_sub,mul_one,one_div,<- mul_pow,mul_inv_cancel₀ hw,one_pow]
    have hrhs:w ^ a*∏ i ∈ Finset.range a,(1 / w - ζ ^ i) =
        ∏ i ∈ Finset.range a,(1 - w*ζ ^ i):=by
      rw [show w ^ a=∏ _i ∈ Finset.range a,w by rw [Finset.prod_const,Finset.card_range],
        <- Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      field_simp
    rw [<- hlhs,heval,hrhs]
private lemma tprod_finset_prod_comm {n:ℕ} (h:Fin n -> ℕ -> ℂ)
    (hfiber:∀ i:Fin n,Multipliable (h i)) :
    ∏' m:ℕ,∏ i:Fin n,h i m=∏ i:Fin n,∏' m:ℕ,h i m:=by
  exact Multipliable.tprod_finsetProd (s:=Finset.univ) (fun i _ => hfiber i)
private lemma tprod_one_sub_exp_mul_natCast_eq_prod (a:ℕ) (ha:0 < a) (C τ:ℂ)
    (hτ:0 < τ.im) :
    ∏' m:ℕ,(1 - Complex.exp (2*π*I*(C+(a:ℂ)*m*τ))) =
    ∏ j:Fin a,qPochhammer ((C+j) / a) τ:=by
  have step1:∀ m:ℕ,(1 - Complex.exp (2*π*I*(C+(a:ℂ)*m*τ))) =
      1 - (Complex.exp (2*π*I*(C / a+m*τ))) ^ a:=by
    intro m
    congr 2
    rw [<- Complex.exp_nat_mul]
    congr 1
    have haC:(a:ℂ) ≠ 0:=by exact_mod_cast ha.ne'
    field_simp
  have step2:∀ m:ℕ,(1 - (Complex.exp (2*π*I*(C / a+m*τ))) ^ a) =
      ∏ j:Fin a,(1 - Complex.exp (2*π*I*((C+j) / a+m*τ))):=by
    intro m
    rw [one_sub_pow_eq_prod_one_sub_mul a ha]
    rw [<- Fin.prod_univ_eq_prod_range (f:=fun i => 1 -
      Complex.exp (2*π*I*(C / a+m*τ))*Complex.exp (2*π*I / a) ^ i)]
    apply Finset.prod_congr rfl
    intro j _
    have haC:(a:ℂ) ≠ 0:=by exact_mod_cast ha.ne'
    rw [<- Complex.exp_nat_mul,<- Complex.exp_add]
    congr 2
    field_simp
    ring
  simp_rw [step1,step2]
  exact tprod_finset_prod_comm
    (fun j m => 1 - Complex.exp (2*π*I*((C+j) / a+(m:ℂ)*τ)))
    (fun j => qPochhammer_multipliable ((C+j) / a) τ hτ)
theorem sfPeriodProduct_eq_prod_finRange (r:Fin 2 -> ℚ) (d:ℕ) (hd:0 < d) (τ':ℂ)
    (hτ':0 < τ'.im) :
    sfPeriodProduct r τ'=∏ ℓ:Fin d,∏' m:ℕ,
      (1 - Complex.exp (2*π*I*(fracSymplecticFormRat r τ'+((m:ℂ)*d+(ℓ:ℂ))*τ'))):=by
  have hd':NeZero d:=⟨hd.ne'⟩
  unfold sfPeriodProduct qPochhammer
  set f:ℕ -> ℂ:=fun k => 1 - Complex.exp (2*π*I*(fracSymplecticFormRat r τ'+(k:ℂ)*τ'))
    with hf_def
  set e:ℕ ≃ Fin d × ℕ:=(Nat.divModEquiv d).trans (Equiv.prodComm ℕ (Fin d)) with he_def
  have he_symm:∀ p:Fin d × ℕ,e.symm p=p.2*d+(p.1:ℕ):=by
    intro p
    simp [he_def,Nat.divModEquiv,Equiv.prodComm]
  have hmul:Multipliable f:=qPochhammer_multipliable _ τ' hτ'
  have hjoint:Multipliable (fun p:Fin d × ℕ => f (e.symm p)):=by
    have hiff:=(Equiv.multipliable_iff e.symm (f:=f))
    exact hiff.mpr hmul
  have hfiber:∀ ℓ:Fin d,Multipliable (fun m:ℕ => f (e.symm (ℓ,m))):=by
    intro ℓ
    have heq:(fun m:ℕ => f (e.symm (ℓ,m))) =
      fun m:ℕ => 1 - Complex.exp (2*π*I *
        ((fracSymplecticFormRat r τ'+(ℓ:ℂ)*τ')+(m:ℂ)*((d:ℂ)*τ'))):=by
      funext m
      simp only [hf_def,he_symm]
      congr 2
      push_cast
      ring
    rw [heq]
    have hdim:0 < ((d:ℂ)*τ').im:=by
      have h1:((d:ℂ)*τ').im=(d:ℝ)*τ'.im:=by simp
      rw [h1]
      have hdR:(0:ℝ) < (d:ℝ):=by exact_mod_cast hd
      positivity
    exact qPochhammer_multipliable _ ((d:ℂ)*τ') hdim
  have hstep:∏' k:ℕ,f k=∏ ℓ:Fin d,∏' m:ℕ,f (e.symm (ℓ,m)):=by
    rw [<- Equiv.tprod_eq e.symm f,hjoint.tprod_prod' hfiber,tprod_fintype]
  rw [hstep]
  apply Finset.prod_congr rfl
  intro ℓ _
  apply tprod_congr
  intro m
  show f (e.symm (ℓ,m)) =
    1 - Complex.exp (2*π*I*(fracSymplecticFormRat r τ'+((m:ℂ)*d+(ℓ:ℂ))*τ'))
  rw [hf_def,he_symm]
  push_cast
  ring_nf
private lemma tprod_raw_eq_prod_sfPeriodProduct (r:Fin 2 -> ℚ) (a d:ℕ) (ha:0 < a)
    (hd:0 < d) (b:ℤ) (ℓ:Fin d) (τ:ℂ) (hτ:0 < τ.im) :
    ∏' m:ℕ,(1 - Complex.exp (2*π*I *
        (fracSymplecticFormRat r ((a*τ+b) / d)+((m:ℂ)*d+(ℓ:ℂ))*((a*τ+b) / d)))) =
    ∏ j:Fin a,sfPeriodProduct
      (fun i => if i=0 then ((d:ℚ)*(r 0 - j) - b*(ℓ+r 1)) / (a*d) else (ℓ+r 1) / d) τ
    := by
  have hdne:(d:ℂ) ≠ 0:=by exact_mod_cast hd.ne'
  have haC:(a:ℂ) ≠ 0:=by exact_mod_cast ha.ne'
  set Cℓ:ℂ:=(a:ℂ)*((ℓ:ℂ)+(r 1:ℂ)) / d*τ+(b:ℂ)*((ℓ:ℂ)+(r 1:ℂ)) / d
      - (r 0:ℂ) with hCℓ_def
  have hexpand:∀ m:ℕ,fracSymplecticFormRat r ((a*τ+b) / d) +
      ((m:ℂ)*d+(ℓ:ℂ))*((a*τ+b) / d)=(m:ℂ)*((a:ℂ)*τ+b)+Cℓ:=by
    intro m
    unfold fracSymplecticFormRat
    rw [hCℓ_def]
    field_simp
    ring
  have hkey:∀ m:ℕ,(1 - Complex.exp (2*π*I *
      (fracSymplecticFormRat r ((a*τ+b) / d)+((m:ℂ)*d+(ℓ:ℂ))*((a*τ+b) / d)))) =
      1 - Complex.exp (2*π*I*(Cℓ+(a:ℂ)*m*τ)):=by
    intro m
    rw [hexpand]
    rw [show (2:ℂ)*π*I*((m:ℂ)*((a:ℂ)*τ+b)+Cℓ) =
      2*π*I*(Cℓ+(a:ℂ)*m*τ)+(((m:ℤ)*b:ℤ):ℂ)*(2*π*I) by
      push_cast;ring]
    rw [Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  simp_rw [hkey]
  rw [tprod_one_sub_exp_mul_natCast_eq_prod a ha Cℓ τ hτ]
  apply Finset.prod_congr rfl
  intro j _
  unfold sfPeriodProduct
  have hz:(Cℓ+j) / a=fracSymplecticFormRat
      (fun i => if i=0 then ((d:ℚ)*(r 0 - j) - b*(ℓ+r 1)) / (a*d) else (ℓ+r 1) / d)
      τ:=by
    unfold fracSymplecticFormRat
    simp only [if_neg (one_ne_zero (α:=Fin 2))]
    rw [hCℓ_def]
    push_cast
    field_simp
    ring
  rw [hz]
theorem sfPeriodProduct_eq_prod_upperTriangular (r:Fin 2 -> ℚ) (a d:ℕ) (ha:0 < a)
    (hd:0 < d) (b:ℤ) (τ:ℂ) (hτ:0 < τ.im) :
    sfPeriodProduct r (((a:ℂ)*τ+(b:ℂ)) / (d:ℂ)) =
      ∏ ℓ:Fin d,∏ j:Fin a,sfPeriodProduct
        (fun i => if i=0 then ((d:ℚ)*(r 0 - j) - b*(ℓ+r 1)) / (a*d) else (ℓ+r 1) / d)
        τ:=by
  have hτ':0 < (((a:ℂ)*τ+(b:ℂ)) / (d:ℂ)).im:=by
    rw [show ((d:ℂ))=((d:ℝ):ℂ) by norm_cast,Complex.div_ofReal_im]
    have h1:((a:ℂ)*τ+(b:ℂ)).im=(a:ℝ)*τ.im:=by simp
    rw [h1]
    have haR:(0:ℝ) < (a:ℝ):=by exact_mod_cast ha
    have hdR:(0:ℝ) < (d:ℝ):=by exact_mod_cast hd
    positivity
  rw [sfPeriodProduct_eq_prod_finRange r d hd _ hτ']
  apply Finset.prod_congr rfl
  intro ℓ _
  exact tprod_raw_eq_prod_sfPeriodProduct r a d ha hd b ℓ τ hτ
theorem sfPeriodProduct_flt_div_sfPeriodProduct {r:Fin 2 -> ℚ}
    {M:SL(2,ℤ)} (hM:M ∈ gammaSubgroup r) {τ:ℂ} (hτ:0 < τ.im)
    (hprod:qPochhammer (fracSymplecticFormRat r τ) τ ≠ 0)
    (hfin:qPochhammerFin (nQPInt r (M:Matrix (Fin (2)) (Fin (2)) (ℤ)))
      (fracSymplecticFormRat r τ / fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)
        (flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) ≠ 0) :
    sfPeriodProduct r (flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) / sfPeriodProduct r τ =
      sfJacobiCocycleUHP (M:Matrix (Fin (2)) (Fin (2)) (ℤ))
          (fracSymplecticFormRat r τ) τ /
        qPochhammerFin (nQPInt r (M:Matrix (Fin (2)) (Fin (2)) (ℤ)))
          (fracSymplecticFormRat r τ / fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)
          (flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ):=by
  have hden:fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0 :=
    fltDenominator_ne_zero_of_im_ne_zero M hτ.ne'
  have hυ:0 < (flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ).im:=flt_im_pos M hτ
  obtain ⟨a,ha⟩:=ratVecAction_sub_intVec_of_mem_gammaSubgroup hM 0
  obtain ⟨b,hb⟩:=ratVecAction_sub_intVec_of_mem_gammaSubgroup hM 1
  have hn:nQPInt r (M:Matrix (Fin (2)) (Fin (2)) (ℤ))=-b:=by
    have hq:nQP r (M:Matrix (Fin (2)) (Fin (2)) (ℤ))=((-b:ℤ):ℚ):=by
      simp only [nQP,ratVecAction,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
        Matrix.map_apply] at hb ⊢
      push_cast
      linarith [hb]
    have hcast:=nQPInt_cast_of_mem hM
    rw [hq] at hcast
    exact_mod_cast hcast
  have hshift:fracSymplecticFormRat r (flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) =
      fracSymplecticFormRat r τ /
          fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ +
        (nQPInt r (M:Matrix (Fin (2)) (Fin (2)) (ℤ)):ℂ) *
          flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ+(a:ℂ):=by
    have hcov:=fracSymplecticFormRat_ratVecAction
      (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) r τ hden
    rw [M.2] at hcov
    have hexp:fracSymplecticFormRat
        (ratVecAction (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) r)
          (flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) =
        fracSymplecticFormRat r (flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) +
          (b:ℂ)*flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ - (a:ℂ):=by
      have h0:(ratVecAction (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) r 0:ℚ)=r 0+a:=by
        linarith [ha]
      have h1:(ratVecAction (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) r 1:ℚ)=r 1+b:=by
        linarith [hb]
      simp only [fracSymplecticFormRat,h0,h1]
      push_cast
      ring
    rw [hexp] at hcov
    rw [hn]
    push_cast
    push_cast at hcov
    linear_combination hcov
  rw [sfPeriodProduct,sfPeriodProduct,hshift,
    qPochhammer_add_intCast_mul_add_intCast _ _ hυ _ a hfin,
    sfJacobiCocycleUHP_eq_quotient _ _ _ hprod]
  ring
theorem not_isPeriodLatticePoint_fracSymplecticFormRat_div {r:Fin 2 -> ℚ}
    (hr:¬ IsIntegralIndex r) (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) {τ:ℂ} (hτ:τ.im ≠ 0)
    (hden:fltDenominator M τ ≠ 0) :
    ¬ IsPeriodLatticePoint (flt M τ) (fracSymplecticFormRat r τ / fltDenominator M τ):=by
  rintro ⟨m,n,h⟩
  rw [div_eq_iff hden] at h
  have hnum:fracSymplecticFormRat r τ =
      (m:ℂ)*fltDenominator M τ+(n:ℂ)*((M 0 0:ℂ)*τ+(M 0 1:ℂ)):=by
    have hden':((M 1 0:ℂ)*τ+(M 1 1:ℂ)) ≠ 0:=hden
    have hflt:flt M τ*fltDenominator M τ=(M 0 0:ℂ)*τ+(M 0 1:ℂ):=by
      rw [flt,fltDenominator,div_mul_cancel₀ _ hden']
    rw [h,add_mul,mul_assoc,hflt]
  set A:ℝ:=(r 1:ℝ) - (m:ℝ)*(M 1 0:ℝ) - (n:ℝ)*(M 0 0:ℝ) with hA
  set B:ℝ:=(r 0:ℝ)+(m:ℝ)*(M 1 1:ℝ)+(n:ℝ)*(M 0 1:ℝ) with hB
  have hlin:(A:ℂ)*τ=(B:ℂ):=by
    rw [hA,hB,fracSymplecticFormRat,fltDenominator] at *
    push_cast
    linear_combination hnum
  have hA0:A=0:=by
    have him:A*τ.im=0:=by
      have h:=congrArg Complex.im hlin
      simpa [Complex.mul_im] using h
    exact (mul_eq_zero.mp him).resolve_right hτ
  have hB0:B=0:=by
    have:=hlin
    rw [hA0] at this
    simpa using this.symm
  rw [hA] at hA0
  rw [hB] at hB0
  refine hr (isIntegralIndex_of_coords ⟨-(m*M 1 1+n*M 0 1),?_⟩
    ⟨m*M 1 0+n*M 0 0,?_⟩)
  · have:(r 0:ℝ)=((-(m*M 1 1+n*M 0 1):ℤ):ℝ):=by push_cast;linarith
    exact_mod_cast this
  · have:(r 1:ℝ)=((m*M 1 0+n*M 0 0:ℤ):ℝ):=by push_cast;linarith
    exact_mod_cast this
theorem sfPeriodProduct_ne_zero {r:Fin 2 -> ℚ} (hr:¬ IsIntegralIndex r) {τ:ℂ}
    (hτ:0 < τ.im):sfPeriodProduct r τ ≠ 0:=by
  unfold sfPeriodProduct
  apply qPochhammer_ne_zero_of_not_isPeriodLatticePoint hτ
  have hoff:=not_isPeriodLatticePoint_fracSymplecticFormRat_div hr
    (1:Matrix (Fin (2)) (Fin (2)) (ℤ)) hτ.ne' (by
      rw [fltDenominator_one]
      exact one_ne_zero)
  simpa only [flt_one,fltDenominator_one,div_one] using hoff
private lemma sfJacobiQuotient_S_shift (z τ:ℂ) (hτ:0 < τ.im)
    (m₁ m₂:ℤ) (hm₁:qPochhammerFin m₁ z τ ≠ 0)
    (hm₂:qPochhammerFin (-m₂) (z / τ) (-1 / τ) ≠ 0) :
    qPochhammer ((z+m₁*τ+m₂) / τ) (-1 / τ) /
        qPochhammer (z+m₁*τ+m₂) τ =
      qPochhammerFin m₁ z τ / qPochhammerFin (-m₂) (z / τ) (-1 / τ) *
        (qPochhammer (z / τ) (-1 / τ) / qPochhammer z τ):=by
  have hτne:τ ≠ 0:=fun h => by simp [h] at hτ
  have hτ':0 < (-1 / τ:ℂ).im:=neg_one_div_im_pos τ hτ
  have hden:=qPochhammer_add_intCast_mul_add_intCast z τ hτ m₁ m₂ hm₁
  have harg:(z+(m₁:ℂ)*τ+(m₂:ℂ)) / τ =
      z / τ+(-m₂:ℂ)*(-1 / τ)+(m₁:ℂ):=by
    field_simp
    ring
  rw [harg]
  have hnum :=
    qPochhammer_add_intCast_mul_add_intCast (z / τ) (-1 / τ) hτ' (-m₂) m₁ hm₂
  push_cast at hnum
  rw [hnum,hden]
  field_simp
private lemma sfJacobiCocycle_S_shift_eventually (z τ:ℂ) (hτ:0 < τ.im)
    (m₁ m₂:ℤ) (hm₁:qPochhammerFin m₁ z τ ≠ 0)
    (hm₂:qPochhammerFin (-m₂) (z / τ) (-1 / τ) ≠ 0) :
    (fun w => sfJacobiCocycleUHP ModularGroup.S (w+m₁*τ+m₂) τ) =ᶠ[𝓝[≠] z]
      fun w => qPochhammerFin m₁ w τ / qPochhammerFin (-m₂) (w / τ) (-1 / τ) *
        sfJacobiCocycleUHP ModularGroup.S w τ:=by
  have h₁:=(analyticAt_qPochhammerFin_of_ne_zero m₁ z τ hm₁).continuousAt
  have h₂:ContinuousAt (fun w => qPochhammerFin (-m₂) (w / τ) (-1 / τ)) z :=
    ((analyticAt_qPochhammerFin_of_ne_zero (-m₂) (z / τ) (-1 / τ) hm₂).comp
      (f:=fun w:ℂ => w / τ)
      (by fun_prop:AnalyticAt ℂ (fun w => w / τ) z)).continuousAt
  filter_upwards [eventually_qPochhammer_ne_zero τ z hτ,
    (h₁.eventually_ne hm₁).filter_mono nhdsWithin_le_nhds,
    (h₂.eventually_ne hm₂).filter_mono nhdsWithin_le_nhds] with w hw hw₁ hw₂
  have hshift:qPochhammer (w+m₁*τ+m₂) τ ≠ 0:=by
    rw [qPochhammer_add_intCast_mul_add_intCast w τ hτ m₁ m₂ hw₁]
    exact mul_ne_zero (inv_ne_zero hw₁) hw
  rw [sfJacobiCocycleUHP_eq_quotient _ _ _ hshift,
    sfJacobiCocycleUHP_eq_quotient _ _ _ hw]
  simpa [fltDenominator,flt] using
    sfJacobiQuotient_S_shift w τ hτ m₁ m₂ hw₁ hw₂
theorem sfJacobiCocycle_S_add_intCast_mul_add_intCast (z τ:ℂ) (hτ:0 < τ.im)
    (m₁ m₂:ℤ) (hm₁:qPochhammerFin m₁ z τ ≠ 0)
    (hm₂:qPochhammerFin (-m₂) (z / τ) (-1 / τ) ≠ 0) :
    sfJacobiCocycleUHP (ModularGroup.S:Matrix (Fin (2)) (Fin (2)) (ℤ)) (z+m₁*τ+m₂) τ =
      qPochhammerFin m₁ z τ / qPochhammerFin (-m₂) (z / τ) (-1 / τ) *
        sfJacobiCocycleUHP (ModularGroup.S:Matrix (Fin (2)) (Fin (2)) (ℤ)) z τ:=by
  have hleft:MeromorphicNFAt
      (fun w => sfJacobiCocycleUHP ModularGroup.S (w+m₁*τ+m₂) τ) z :=
    (sfJacobiCocycleUHP_meromorphicNFAt ModularGroup.S τ hτ
      (z+m₁*τ+m₂)).comp_analyticAt
        (g:=fun w:ℂ => w+m₁*τ+m₂) (by fun_prop)
  have hnum:=analyticAt_qPochhammerFin_of_ne_zero m₁ z τ hm₁
  have hden:AnalyticAt ℂ (fun w => qPochhammerFin (-m₂) (w / τ) (-1 / τ)) z :=
    (analyticAt_qPochhammerFin_of_ne_zero (-m₂) (z / τ) (-1 / τ) hm₂).comp (f:=fun w:ℂ => w / τ)
      (by fun_prop:AnalyticAt ℂ (fun w => w / τ) z)
  have hright:MeromorphicNFAt (fun w =>
      qPochhammerFin m₁ w τ / qPochhammerFin (-m₂) (w / τ) (-1 / τ) *
        sfJacobiCocycleUHP ModularGroup.S w τ) z :=
    (meromorphicNFAt_mul_iff_right (hnum.div hden hm₂) (div_ne_zero hm₁ hm₂)).mpr
      (sfJacobiCocycleUHP_meromorphicNFAt ModularGroup.S τ hτ z)
  exact ((hleft.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hright).mp
    (sfJacobiCocycle_S_shift_eventually z τ hτ m₁ m₂ hm₁ hm₂)).eq_of_nhds
end SIC
end
end
section -- SICs.Analysis.RemovableQuotient
noncomputable section
open Complex Filter Topology Set
namespace SIC
public def removableQuotient (N D:ℂ -> ℂ) (Z:Set ℂ) (z:ℂ):ℂ:=by
  classical
  exact if z ∈ Z then deriv N z / deriv D z else N z / D z
lemma removableQuotient_of_not_mem (N D:ℂ -> ℂ) {Z:Set ℂ} {z:ℂ} (hz:z ∉ Z) :
    removableQuotient N D Z z=N z / D z:=by
  simp [removableQuotient,hz]
lemma removableQuotient_of_mem (N D:ℂ -> ℂ) {Z:Set ℂ} {z:ℂ} (hz:z ∈ Z) :
    removableQuotient N D Z z=deriv N z / deriv D z:=by
  simp [removableQuotient,hz]
theorem differentiable_removableQuotient {N D:ℂ -> ℂ} {Z:Set ℂ}
    (hN:Differentiable ℂ N) (hD:Differentiable ℂ D)
    (hD₀:∀ z,z ∉ Z -> D z ≠ 0)
    (hNZ:∀ p ∈ Z,N p=0) (hDZ:∀ p ∈ Z,D p=0) (hD':∀ p ∈ Z,deriv D p ≠ 0) :
    Differentiable ℂ (removableQuotient N D Z):=by
  intro z
  apply AnalyticAt.differentiableAt
  by_cases hz:z ∈ Z
  · have hZ:=((hD z).hasDerivAt.eventually_ne (hD' z hz) (c:=0)).mono
      fun w hw hwZ => hw (hDZ w hwZ)
    have haN:AnalyticAt ℂ (dslope N z) z :=
      ((Complex.differentiableOn_dslope (s:=Set.univ) Filter.univ_mem).mpr
        hN.differentiableOn).analyticAt Filter.univ_mem
    have haD:AnalyticAt ℂ (dslope D z) z :=
      ((Complex.differentiableOn_dslope (s:=Set.univ) Filter.univ_mem).mpr
        hD.differentiableOn).analyticAt Filter.univ_mem
    have hg:AnalyticAt ℂ (fun w => dslope N z w / dslope D z w) z :=
      haN.div haD (by simpa only [dslope_same] using hD' z hz)
    apply hg.congr
    filter_upwards [eventually_nhdsWithin_iff.1 hZ] with w hw
    by_cases hwz:w=z
    · subst w
      simp only [removableQuotient_of_mem N D hz,dslope_same]
    · have hwZ:w ∉ Z:=hw hwz
      rw [removableQuotient_of_not_mem N D hwZ]
      simp only [dslope_of_ne _ hwz,slope_def_field,hNZ z hz,hDZ z hz,sub_zero]
      exact div_div_div_cancel_right₀ (sub_ne_zero.mpr hwz) (N w) (D w)
  · have hZn:=((hD z).continuousAt.eventually_ne (hD₀ z hz)).mono
      fun w hw hwZ => hw (hDZ w hwZ)
    have heq:removableQuotient N D Z =ᶠ[nhds z] fun w => N w / D w :=
      hZn.mono fun w hw => removableQuotient_of_not_mem N D hw
    apply ((hN.analyticAt z).div (hD.analyticAt z) (hD₀ z hz)).congr heq.symm
lemma mul_removableQuotient {N D:ℂ -> ℂ} {Z:Set ℂ}
    (hD₀:∀ z,z ∉ Z -> D z ≠ 0) (hNZ:∀ p ∈ Z,N p=0) (hDZ:∀ p ∈ Z,D p=0) (z:ℂ) :
    D z*removableQuotient N D Z z=N z:=by
  by_cases hz:z ∈ Z
  · rw [hDZ z hz,hNZ z hz]
    simp
  · rw [removableQuotient_of_not_mem N D hz]
    exact mul_div_cancel₀ (N z) (hD₀ z hz)
end SIC
end
end
section -- SICs.Analysis.RealPowerBounds
namespace SIC
lemma rpow_le_add_of_le {a p p₁ p₂:ℝ} (ha:0 < a) (h₁:p₁ <= p) (h₂:p <= p₂) :
    a ^ p <= a ^ p₁+a ^ p₂:=by
  rcases le_total 1 a with ha1 | ha1
  · exact (Real.rpow_le_rpow_of_exponent_le ha1 h₂).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg ha.le _))
  · exact (Real.rpow_le_rpow_of_exponent_ge ha ha1 h₁).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg ha.le _))
end SIC
end
section -- SICs.SpecialFunctions.Digamma.EulerLimit
noncomputable section
open Complex Real MeasureTheory Set Filter Asymptotics
namespace SIC
private noncomputable def gammaSeqKernel (n:ℕ) (x:ℝ):ℝ :=
  max (1 - x / n) 0 ^ n
private lemma gammaSeqKernel_eq_of_mem_Icc {n:ℕ} {x:ℝ}
    (hx:x ∈ Icc 0 (n:ℝ)) :
    gammaSeqKernel n x=(1 - x / n) ^ n:=by
  unfold gammaSeqKernel
  rw [max_eq_left]
  exact sub_nonneg.mpr (div_le_one_of_le₀ hx.2 (Nat.cast_nonneg n))
private lemma gammaSeqKernel_eq_zero_of_natCast_le {n:ℕ} (hn:n ≠ 0) {x:ℝ}
    (hx:(n:ℝ) <= x) :
    gammaSeqKernel n x=0:=by
  unfold gammaSeqKernel
  rw [max_eq_right,zero_pow]
  · exact hn
  · exact sub_nonpos.mpr
      ((one_le_div₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr hx)
private lemma gammaSeqKernel_le_exp_neg {n:ℕ} (hn:n ≠ 0) {x:ℝ} (hx:0 <= x) :
    gammaSeqKernel n x <= Real.exp (-x):=by
  by_cases hxn:x <= n
  · rw [gammaSeqKernel_eq_of_mem_Icc ⟨hx,hxn⟩]
    exact one_sub_div_pow_le_exp_neg hxn
  · rw [gammaSeqKernel_eq_zero_of_natCast_le hn (le_of_lt (lt_of_not_ge hxn))]
    exact Real.exp_pos (-x) |>.le
private lemma gammaSeqKernel_nonneg (n:ℕ) (x:ℝ) :
    0 <= gammaSeqKernel n x:=by
  unfold gammaSeqKernel
  exact pow_nonneg (le_max_right (1 - x / n) (0:ℝ)) n
private lemma tendsto_gammaSeqKernel (x:ℝ) (hx:0 <= x) :
    Tendsto (fun n:ℕ => gammaSeqKernel (n+1) x) atTop (nhds (Real.exp (-x))):=by
  apply Tendsto.congr'
  · filter_upwards [eventually_ge_atTop ⌈x⌉₊] with n hn
    have hxn:x <= (n+1:ℕ):=by
      rw [Nat.ceil_le] at hn
      exact hn.trans (by exact_mod_cast Nat.le_add_right n 1)
    rw [gammaSeqKernel_eq_of_mem_Icc ⟨hx,hxn⟩]
  · convert (postTransparency:=.default) (Real.tendsto_one_add_div_pow_exp (-x)).comp (tendsto_add_atTop_nat 1) using 1
    ext n
    simp only [Function.comp_apply,neg_div,sub_eq_add_neg]
private noncomputable def gammaSeqStripWeight (a b x:ℝ):ℝ :=
  x ^ (a - 1)+x ^ (b - 1)
private lemma norm_cpow_le_gammaSeqStripWeight {a b x:ℝ} {z:ℂ}
    (hx:0 < x) (ha:a <= z.re) (hb:z.re <= b) :
    ‖(x:ℂ) ^ (z - 1)‖ <= gammaSeqStripWeight a b x:=by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp only [Complex.sub_re,Complex.one_re]
  unfold gammaSeqStripWeight
  exact rpow_le_add_of_le hx (by linarith) (by linarith)
private noncomputable def gammaSeqStripError (a b:ℝ) (n:ℕ) (x:ℝ):ℝ :=
  |gammaSeqKernel (n+1) x - Real.exp (-x)| * gammaSeqStripWeight a b x
private noncomputable def gammaSeqStripBound (a b:ℝ) (x:ℝ):ℝ :=
  2*Real.exp (-x)*gammaSeqStripWeight a b x
private lemma integrableOn_gammaSeqStripBound (a b:ℝ) (ha:0 < a) (hb:0 < b) :
    IntegrableOn (gammaSeqStripBound a b) (Ioi (0:ℝ)):=by
  have haInt:=Real.GammaIntegral_convergent ha
  have hbInt:=Real.GammaIntegral_convergent hb
  unfold gammaSeqStripBound gammaSeqStripWeight
  simp only [mul_add]
  change Integrable _ (volume.restrict (Ioi (0:ℝ)))
  apply ((haInt.const_mul 2).add (hbInt.const_mul 2)).congr
  filter_upwards with x
  simp only [Pi.add_apply]
  ring
private lemma gammaSeqStripError_aestronglyMeasurable (a b:ℝ) (n:ℕ) :
    AEStronglyMeasurable (gammaSeqStripError a b n)
      (volume.restrict (Ioi (0:ℝ))):=by
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
  apply ContinuousOn.mul
  · apply Continuous.continuousOn
    unfold gammaSeqKernel
    fun_prop
  · apply ContinuousOn.add
    · exact continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx)
    · exact continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx)
private lemma gammaSeqStripError_norm_le_bound (a b:ℝ) (n:ℕ) :
    ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)),
      ‖gammaSeqStripError a b n x‖ <= gammaSeqStripBound a b x:=by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hk0:=gammaSeqKernel_nonneg (n+1) x
  have hke:=gammaSeqKernel_le_exp_neg (Nat.add_one_ne_zero n) hx.le
  have hw0:0 <= gammaSeqStripWeight a b x:=by
    unfold gammaSeqStripWeight
    exact add_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hx.le _)
  unfold gammaSeqStripError gammaSeqStripBound
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) hw0)]
  rw [abs_of_nonpos (sub_nonpos.mpr hke)]
  nlinarith [Real.exp_pos (-x)]
private lemma tendsto_integral_gammaSeqStripError (a b:ℝ) (ha:0 < a) (hb:0 < b) :
    Tendsto (fun n:ℕ => ∫ x in Ioi (0:ℝ),gammaSeqStripError a b n x)
      atTop (nhds 0):=by
  have hlim:∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)),
      Tendsto (fun n:ℕ => gammaSeqStripError a b n x) atTop (nhds 0):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    unfold gammaSeqStripError
    convert (postTransparency:=.default) (((tendsto_gammaSeqKernel x hx.le).sub tendsto_const_nhds).abs.mul_const
      (gammaSeqStripWeight a b x)) using 1
    simp
  have h:=tendsto_integral_of_dominated_convergence (gammaSeqStripBound a b)
    (gammaSeqStripError_aestronglyMeasurable a b)
    (integrableOn_gammaSeqStripBound a b ha hb)
    (gammaSeqStripError_norm_le_bound a b) hlim
  simpa using h
private lemma gammaSeq_eq_integral_kernel (z:ℂ) (hz:0 < z.re) (n:ℕ) (hn:n ≠ 0) :
    Complex.GammaSeq z n =
      ∫ x in Ioi (0:ℝ),(gammaSeqKernel n x:ℂ)*(x:ℂ) ^ (z - 1):=by
  rw [Complex.GammaSeq_eq_approx_Gamma_integral hz hn,
    intervalIntegral.integral_of_le (Nat.cast_nonneg n)]
  calc
    (∫ x in Ioc (0:ℝ) n,
        (((1 - x / n) ^ n:ℝ):ℂ)*(x:ℂ) ^ (z - 1)) =
        ∫ x in Ioc (0:ℝ) n,
          (gammaSeqKernel n x:ℂ)*(x:ℂ) ^ (z - 1):=by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      change ((((1 - x / n) ^ n:ℝ):ℂ)*(x:ℂ) ^ (z - 1)) =
        (gammaSeqKernel n x:ℂ)*(x:ℂ) ^ (z - 1)
      rw [gammaSeqKernel_eq_of_mem_Icc ⟨hx.1.le,hx.2⟩]
    _=∫ x in Ioi (0:ℝ),
          (gammaSeqKernel n x:ℂ)*(x:ℂ) ^ (z - 1):=by
      symm
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        Ioc_subset_Ioi_self
      intro x hx
      have hnx:¬x <= (n:ℝ):=fun h => hx.2 ⟨hx.1,h⟩
      rw [gammaSeqKernel_eq_zero_of_natCast_le hn (le_of_not_ge hnx)]
      simp
lemma gammaSeq_tendstoUniformlyOn_strip (a b:ℝ) (ha:0 < a) (hb:0 < b) :
    TendstoUniformlyOn (fun n z => Complex.GammaSeq z (n+1)) Complex.Gamma atTop
      {z:ℂ | a <= z.re /\ z.re <= b}:=by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have herror:∀ᶠ n:ℕ in atTop,
      ∫ x in Ioi (0:ℝ),gammaSeqStripError a b n x < ε :=
    (tendsto_order.1 (tendsto_integral_gammaSeqStripError a b ha hb)).2 ε hε
  filter_upwards [herror] with n hn
  intro z hz
  have hzpos:0 < z.re:=ha.trans_le hz.1
  let f:ℝ -> ℂ:=fun x =>
    (gammaSeqKernel (n+1) x:ℂ)*(x:ℂ) ^ (z - 1)
  let g:ℝ -> ℂ:=fun x =>
    (Real.exp (-x):ℂ)*(x:ℂ) ^ (z - 1)
  have hg:IntegrableOn g (Ioi (0:ℝ)):=by
    simpa [g] using Complex.GammaIntegral_convergent hzpos
  have hfmeas:AEStronglyMeasurable f (volume.restrict (Ioi (0:ℝ))):=by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    apply ContinuousOn.mul
    · apply Continuous.continuousOn
      unfold gammaSeqKernel
      fun_prop
    · apply continuousOn_of_forall_continuousAt
      intro x hx
      have hpow:ContinuousAt (fun w:ℂ => w ^ (z - 1)) (x:ℂ) :=
        continuousAt_cpow_const <| ofReal_mem_slitPlane.2 hx
      exact hpow.comp continuous_ofReal.continuousAt
  have hf:IntegrableOn f (Ioi (0:ℝ)):=by
    change Integrable g (volume.restrict (Ioi (0:ℝ))) at hg
    change Integrable f (volume.restrict (Ioi (0:ℝ)))
    apply hg.norm.mono' hfmeas
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hk0:=gammaSeqKernel_nonneg (n+1) x
    have hke:=gammaSeqKernel_le_exp_neg (Nat.add_one_ne_zero n) hx.le
    dsimp [f,g]
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hk0,
      abs_of_pos (Real.exp_pos (-x))]
    exact mul_le_mul_of_nonneg_right hke (norm_nonneg _)
  have herr:IntegrableOn (gammaSeqStripError a b n) (Ioi (0:ℝ)) :=
    (integrableOn_gammaSeqStripBound a b ha hb).mono'
      (gammaSeqStripError_aestronglyMeasurable a b n)
      (gammaSeqStripError_norm_le_bound a b n)
  rw [dist_eq_norm,Complex.Gamma_eq_integral hzpos,
    gammaSeq_eq_integral_kernel z hzpos (n+1) (Nat.add_one_ne_zero n)]
  unfold Complex.GammaIntegral
  change ‖(∫ x in Ioi (0:ℝ),g x) - ∫ x in Ioi (0:ℝ),f x‖ < ε
  rw [<- integral_sub hg hf]
  refine (norm_integral_le_of_norm_le herr ?_).trans_lt hn
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  unfold f g
  rw [<- sub_mul,norm_mul,<- ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_sub_comm]
  exact mul_le_mul_of_nonneg_left
    (norm_cpow_le_gammaSeqStripWeight hx hz.1 hz.2) (abs_nonneg _)
private lemma add_nat_ne_zero_of_re_pos (z:ℂ) (hz:0 < z.re) (j:ℕ) :
    z+j ≠ 0:=by
  intro h
  have hre:=congrArg Complex.re h
  simp only [Complex.add_re,Complex.natCast_re,Complex.zero_re] at hre
  have hj:0 <= (j:ℝ):=Nat.cast_nonneg j
  linarith
private lemma gammaSeq_ne_zero_of_re_pos (z:ℂ) (n:ℕ) (hn:n ≠ 0)
    (hz:0 < z.re) :
    Complex.GammaSeq z n ≠ 0:=by
  have hnC:(n:ℂ) ≠ 0:=Nat.cast_ne_zero.mpr hn
  unfold Complex.GammaSeq
  exact div_ne_zero
    (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hnC))
      (by exact_mod_cast Nat.factorial_ne_zero n))
    (Finset.prod_ne_zero_iff.mpr fun j _ => add_nat_ne_zero_of_re_pos z hz j)
public noncomputable def gammaSeqLogDeriv (z:ℂ) (n:ℕ):ℂ :=
  Complex.log n - ∑ j ∈ Finset.range (n+1),(z+j)⁻¹
public def gammaSeqTrigamma (z:ℂ) (n:ℕ):ℂ :=
  ∑ j ∈ Finset.range (n+1),(z+j)⁻¹ ^ 2
lemma gammaSeqLogDeriv_add_one (z:ℂ) (n:ℕ) :
    gammaSeqLogDeriv (z+1) n =
      gammaSeqLogDeriv z n+z⁻¹ - (z+(n+1:ℕ))⁻¹:=by
  have hsum :
      (∑ j ∈ Finset.range (n+1),((z+1)+j)⁻¹) =
        (∑ j ∈ Finset.range (n+1),(z+j)⁻¹) - z⁻¹ +
          (z+(n+1:ℕ))⁻¹:=by
    calc
      (∑ j ∈ Finset.range (n+1),((z+1)+j)⁻¹) =
          (∑ j ∈ Finset.range n,((z+1)+j)⁻¹) +
            ((z+1)+n)⁻¹:=Finset.sum_range_succ _ n
      _=(∑ j ∈ Finset.range n,(z+(j+1:ℕ))⁻¹) +
            (z+(n+1:ℕ))⁻¹:=by
          congr 1
          · apply Finset.sum_congr rfl
            intro j hj
            apply congrArg Inv.inv
            push_cast
            ring
          · apply congrArg Inv.inv
            push_cast
            ring
      _=(z⁻¹+∑ j ∈ Finset.range n,(z+(j+1:ℕ))⁻¹) - z⁻¹ +
            (z+(n+1:ℕ))⁻¹:=by ring
      _=(∑ j ∈ Finset.range (n+1),(z+j)⁻¹) - z⁻¹ +
            (z+(n+1:ℕ))⁻¹:=by
          rw [Finset.sum_range_succ']
          simp
  unfold gammaSeqLogDeriv
  rw [hsum]
  ring
lemma gammaSeqTrigamma_add_one (z:ℂ) (n:ℕ) :
    gammaSeqTrigamma (z+1) n =
      gammaSeqTrigamma z n - z⁻¹ ^ 2+(z+(n+1:ℕ))⁻¹ ^ 2:=by
  have hsum :
      (∑ j ∈ Finset.range (n+1),(((z+1)+j)⁻¹ ^ 2)) =
        (∑ j ∈ Finset.range (n+1),((z+j)⁻¹ ^ 2)) - z⁻¹ ^ 2 +
          (z+(n+1:ℕ))⁻¹ ^ 2:=by
    calc
      (∑ j ∈ Finset.range (n+1),(((z+1)+j)⁻¹ ^ 2)) =
          (∑ j ∈ Finset.range n,(((z+1)+j)⁻¹ ^ 2)) +
            ((z+1)+n)⁻¹ ^ 2:=Finset.sum_range_succ _ n
      _=(∑ j ∈ Finset.range n,((z+(j+1:ℕ))⁻¹ ^ 2)) +
            (z+(n+1:ℕ))⁻¹ ^ 2:=by
          congr 1
          · apply Finset.sum_congr rfl
            intro j hj
            apply congrArg (fun w:ℂ => w⁻¹ ^ 2)
            push_cast
            ring
          · apply congrArg (fun w:ℂ => w⁻¹ ^ 2)
            push_cast
            ring
      _=(z⁻¹ ^ 2+∑ j ∈ Finset.range n,((z+(j+1:ℕ))⁻¹ ^ 2)) -
            z⁻¹ ^ 2+(z+(n+1:ℕ))⁻¹ ^ 2:=by ring
      _=(∑ j ∈ Finset.range (n+1),((z+j)⁻¹ ^ 2)) - z⁻¹ ^ 2 +
            (z+(n+1:ℕ))⁻¹ ^ 2:=by
          rw [Finset.sum_range_succ']
          simp
  unfold gammaSeqTrigamma
  exact hsum
lemma hasDerivAt_gammaSeq (z:ℂ) (n:ℕ) (hn:n ≠ 0)
    (hz:∀ j ∈ Finset.range (n+1),z+j ≠ 0) :
    HasDerivAt (fun w => Complex.GammaSeq w n)
      (Complex.GammaSeq z n*gammaSeqLogDeriv z n) z:=by
  have hnC:(n:ℂ) ≠ 0:=Nat.cast_ne_zero.mpr hn
  have hpow:(n:ℂ) ^ z ≠ 0:=Complex.cpow_ne_zero_iff.mpr (Or.inl hnC)
  have hfac:(n.factorial:ℂ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero n
  have hden:∏ j ∈ Finset.range (n+1),(z+j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hz
  have hdiffPow:DifferentiableAt ℂ (fun w:ℂ => (n:ℂ) ^ w) z :=
    differentiableAt_id.const_cpow (Or.inl hnC)
  have hdiffDen:DifferentiableAt ℂ
      (fun w:ℂ => ∏ j ∈ Finset.range (n+1),(w+j)) z:=by
    fun_prop
  have hdiff:DifferentiableAt ℂ (fun w => Complex.GammaSeq w n) z:=by
    unfold Complex.GammaSeq
    exact (hdiffPow.mul_const (n.factorial:ℂ)).div hdiffDen hden
  have hnonzero:Complex.GammaSeq z n ≠ 0:=by
    unfold Complex.GammaSeq
    exact div_ne_zero (mul_ne_zero hpow hfac) hden
  have hlogPow:logDeriv (fun w:ℂ => (n:ℂ) ^ w) z=Complex.log n:=by
    rw [logDeriv_apply,(hasStrictDerivAt_const_cpow (x:=(n:ℂ))
      (y:=z) (Or.inl hnC)).hasDerivAt.deriv]
    exact mul_div_cancel_left₀ _ hpow
  have hlogDen:logDeriv
      (fun w:ℂ => ∏ j ∈ Finset.range (n+1),(w+j)) z =
        ∑ j ∈ Finset.range (n+1),(z+j)⁻¹:=by
    have hprod:=logDeriv_prod (s:=Finset.range (n+1))
      (f:=fun (j:ℕ) (w:ℂ) => w+j) (x:=z) hz (by
        intro j hj
        fun_prop)
    rw [hprod]
    apply Finset.sum_congr rfl
    intro j hj
    rw [logDeriv_apply]
    simp only [deriv_add_const,deriv_id'',one_div]
  have hlog:logDeriv (fun w => Complex.GammaSeq w n) z =
      gammaSeqLogDeriv z n:=by
    unfold Complex.GammaSeq gammaSeqLogDeriv
    rw [logDeriv_div (f:=fun w:ℂ => (n:ℂ) ^ w*(n.factorial:ℂ))
      (g:=fun w:ℂ => ∏ j ∈ Finset.range (n+1),(w+j)) z
      (mul_ne_zero hpow hfac) hden
      (hdiffPow.mul_const (n.factorial:ℂ)) hdiffDen,
      logDeriv_mul_const (f:=fun w:ℂ => (n:ℂ) ^ w) z
        (n.factorial:ℂ) hfac,
      hlogPow,hlogDen]
  refine hdiff.hasDerivAt.congr_deriv ?_
  rw [<- hlog,logDeriv_apply]
  field_simp
lemma logDeriv_gammaSeq (z:ℂ) (n:ℕ) (hn:n ≠ 0) (hz:0 < z.re) :
    logDeriv (fun w => Complex.GammaSeq w n) z=gammaSeqLogDeriv z n:=by
  rw [logDeriv_apply,
    (hasDerivAt_gammaSeq z n hn fun j _ => add_nat_ne_zero_of_re_pos z hz j).deriv]
  exact mul_div_cancel_left₀ _ (gammaSeq_ne_zero_of_re_pos z n hn hz)
lemma hasDerivAt_gammaSeqLogDeriv (z:ℂ) (n:ℕ)
    (hz:∀ j ∈ Finset.range (n+1),z+j ≠ 0) :
    HasDerivAt (fun w => gammaSeqLogDeriv w n)
      (gammaSeqTrigamma z n) z:=by
  unfold gammaSeqLogDeriv gammaSeqTrigamma
  have hsum:HasDerivAt (fun w:ℂ =>
      ∑ j ∈ Finset.range (n+1),(w+j)⁻¹)
      (∑ j ∈ Finset.range (n+1),-((z+j)⁻¹ ^ 2)) z:=by
    apply HasDerivAt.fun_sum
    intro j hj
    have hadd:HasDerivAt (fun w:ℂ => w+(j:ℂ)) 1 z :=
      (hasDerivAt_id z).add_const (j:ℂ)
    simpa only [Function.comp_def,inv_pow,mul_one] using
      (hasDerivAt_inv (hz j hj)).comp z hadd
  refine ((hasDerivAt_const z (Complex.log n)).sub hsum).congr_deriv ?_
  simp only [zero_sub,Finset.sum_neg_distrib,neg_neg]
theorem gammaSeqLogDeriv_tendstoLocallyUniformlyOn_strip
    (a b:ℝ) (ha:0 < a) (hb:0 < b) :
    TendstoLocallyUniformlyOn (fun n z => gammaSeqLogDeriv z (n+1))
      Complex.digamma atTop {z:ℂ | a < z.re /\ z.re < b}:=by
  let s:Set ℂ:={z | a < z.re /\ z.re < b}
  have hs:IsOpen s:=by
    change IsOpen ({z:ℂ | a < z.re} ∩ {z:ℂ | z.re < b})
    exact (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hGammaUniform :
      TendstoUniformlyOn (fun n z => Complex.GammaSeq z (n+1)) Complex.Gamma atTop s :=
    (gammaSeq_tendstoUniformlyOn_strip a b ha hb).mono fun _ hz => ⟨hz.1.le,hz.2.le⟩
  have hGammaLocal:=hGammaUniform.tendstoLocallyUniformlyOn
  have hGammaSeqDiff:∀ n:ℕ,
      DifferentiableOn ℂ (fun z => Complex.GammaSeq z (n+1)) s:=by
    intro n z hz
    have hzpos:0 < z.re:=ha.trans hz.1
    exact (hasDerivAt_gammaSeq z (n+1) (Nat.add_one_ne_zero n)
      fun j _ => add_nat_ne_zero_of_re_pos z hzpos j).differentiableAt.differentiableWithinAt
  have hGammaDerivLocal:=hGammaLocal.deriv
    (Filter.Eventually.of_forall hGammaSeqDiff) hs
  have hGammaCont:ContinuousOn Complex.Gamma s :=
    hGammaLocal.continuousOn <| Filter.Frequently.of_forall fun n =>
      (hGammaSeqDiff n).continuousOn
  have hGammaSeqDerivCont:∀ n:ℕ,
      ContinuousOn (deriv (fun z => Complex.GammaSeq z (n+1))) s:=by
    intro n
    have hprodDiff:DifferentiableOn ℂ (fun z =>
        Complex.GammaSeq z (n+1)*gammaSeqLogDeriv z (n+1)) s:=by
      intro z hz
      have hzpos:0 < z.re:=ha.trans hz.1
      exact ((hasDerivAt_gammaSeq z (n+1) (Nat.add_one_ne_zero n)
        fun j _ => add_nat_ne_zero_of_re_pos z hzpos j).mul
          (hasDerivAt_gammaSeqLogDeriv z (n+1)
            fun j _ => add_nat_ne_zero_of_re_pos z hzpos j)).differentiableAt.differentiableWithinAt
    refine hprodDiff.continuousOn.congr fun z hz => ?_
    have hzpos:0 < z.re:=ha.trans hz.1
    exact (hasDerivAt_gammaSeq z (n+1) (Nat.add_one_ne_zero n)
      fun j _ => add_nat_ne_zero_of_re_pos z hzpos j).deriv
  have hGammaDerivCont:ContinuousOn (deriv Complex.Gamma) s :=
    hGammaDerivLocal.continuousOn <| Filter.Frequently.of_forall fun n => by
      simpa only [Function.comp_apply] using hGammaSeqDerivCont n
  have hquot:=hGammaDerivLocal.div₀ hGammaLocal hGammaDerivCont hGammaCont
    (fun z hz => Complex.Gamma_ne_zero_of_re_pos (ha.trans hz.1))
  have hfinite:TendstoLocallyUniformlyOn
      (fun n z => gammaSeqLogDeriv z (n+1))
      (deriv Complex.Gamma / Complex.Gamma) atTop s:=by
    apply hquot.congr
    intro n z hz
    change deriv (fun w => Complex.GammaSeq w (n+1)) z /
        Complex.GammaSeq z (n+1)=gammaSeqLogDeriv z (n+1)
    rw [<- logDeriv_apply,
      logDeriv_gammaSeq z (n+1) (Nat.add_one_ne_zero n) (ha.trans hz.1)]
  exact hfinite.congr_right fun z _ => by
    rw [Pi.div_apply,Complex.digamma_def,logDeriv_apply]
theorem gammaSeqTrigamma_tendstoLocallyUniformlyOn_strip
    (a b:ℝ) (ha:0 < a) (hb:0 < b) :
    TendstoLocallyUniformlyOn (fun n z => gammaSeqTrigamma z (n+1))
      (deriv Complex.digamma) atTop {z:ℂ | a < z.re /\ z.re < b}:=by
  let s:Set ℂ:={z | a < z.re /\ z.re < b}
  have hs:IsOpen s:=by
    change IsOpen ({z:ℂ | a < z.re} ∩ {z:ℂ | z.re < b})
    exact (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hdiff:∀ᶠ n:ℕ in atTop,
      DifferentiableOn ℂ (fun z => gammaSeqLogDeriv z (n+1)) s:=by
    apply Filter.Eventually.of_forall
    intro n z hz
    have h:=hasDerivAt_gammaSeqLogDeriv z (n+1)
      fun j _ => add_nat_ne_zero_of_re_pos z (ha.trans hz.1) j
    exact h.differentiableAt.differentiableWithinAt
  have hderiv :=
    (gammaSeqLogDeriv_tendstoLocallyUniformlyOn_strip a b ha hb).deriv hdiff hs
  apply hderiv.congr
  intro n z hz
  simp only [Function.comp_apply]
  exact (hasDerivAt_gammaSeqLogDeriv z (n+1)
    fun j _ => add_nat_ne_zero_of_re_pos z (ha.trans hz.1) j).deriv
theorem tendsto_gammaSeqLogDeriv (z:ℂ) (hz:0 < z.re) :
    Tendsto (fun n:ℕ => gammaSeqLogDeriv z (n+1)) atTop
      (nhds (Complex.digamma z)):=by
  let a:ℝ:=z.re / 2
  let b:ℝ:=z.re+1
  have ha:0 < a:=by
    dsimp [a]
    linarith
  have hb:0 < b:=by
    dsimp [b]
    linarith
  have hzs:z ∈ {w:ℂ | a < w.re /\ w.re < b}:=by
    change a < z.re /\ z.re < b
    dsimp [a,b]
    constructor <;> linarith
  exact (gammaSeqLogDeriv_tendstoLocallyUniformlyOn_strip a b ha hb).tendsto_at hzs
theorem tendsto_gammaSeqTrigamma (z:ℂ) (hz:0 < z.re) :
    Tendsto (fun n:ℕ => gammaSeqTrigamma z (n+1)) atTop
      (nhds (deriv Complex.digamma z)):=by
  let a:ℝ:=z.re / 2
  let b:ℝ:=z.re+1
  have ha:0 < a:=by
    dsimp [a]
    linarith
  have hb:0 < b:=by
    dsimp [b]
    linarith
  have hzs:z ∈ {w:ℂ | a < w.re /\ w.re < b}:=by
    change a < z.re /\ z.re < b
    dsimp [a,b]
    constructor <;> linarith
  exact (gammaSeqTrigamma_tendstoLocallyUniformlyOn_strip a b ha hb).tendsto_at hzs
theorem hasSum_trigamma_series (z:ℂ) (hz:0 < z.re) :
    HasSum (fun n:ℕ => (z+n)⁻¹ ^ 2) (deriv Complex.digamma z):=by
  have hbound:=(Real.summable_one_div_nat_add_rpow z.re 2).mpr (by norm_num)
  have hsum:Summable (fun n:ℕ => (z+n)⁻¹ ^ 2):=by
    apply hbound.of_norm_bounded
    intro n
    have hn:0 < (n:ℝ)+z.re:=by positivity
    rw [norm_pow,norm_inv,Real.rpow_two,abs_of_pos hn,one_div,<- inv_pow]
    gcongr
    simpa [add_comm] using Complex.re_le_norm (z+n)
  rw [hsum.hasSum_iff_tendsto_nat]
  apply (tendsto_add_atTop_iff_nat 2).mp
  simpa only [gammaSeqTrigamma,Nat.add_assoc] using tendsto_gammaSeqTrigamma z hz
theorem deriv_digamma_add_one_of_re_pos (z:ℂ) (hz:0 < z.re) :
    deriv Complex.digamma (z+1)=deriv Complex.digamma z - z⁻¹ ^ 2:=by
  have ht:=(hasSum_nat_add_iff' 1).mpr (hasSum_trigamma_series z hz)
  have hs:=hasSum_trigamma_series (z+1) (by simp;linarith)
  apply hs.unique
  simpa [Nat.cast_add,add_assoc,add_comm,add_left_comm] using ht
private lemma tendsto_inv_add_nat (z:ℂ) :
    Tendsto (fun n:ℕ => (z+(n:ℂ))⁻¹) atTop (nhds 0):=by
  apply tendsto_inv₀_cobounded.comp
  exact (tendsto_const_add_cobounded z).comp tendsto_natCast_atTop_cobounded
private lemma tendsto_gammaSeqLogDeriv_of_add_one (z:ℂ)
    (hz:∀ m:ℕ,z ≠ -m)
    (h:Tendsto (fun n:ℕ => gammaSeqLogDeriv (z+1) (n+1)) atTop
      (nhds (Complex.digamma (z+1)))) :
    Tendsto (fun n:ℕ => gammaSeqLogDeriv z (n+1)) atTop
      (nhds (Complex.digamma z)):=by
  have hend:Tendsto (fun n:ℕ => (z+((n+2:ℕ):ℂ))⁻¹) atTop (nhds 0):=by
    simpa [Function.comp_def,Nat.cast_add] using
      (tendsto_inv_add_nat z).comp (tendsto_add_atTop_nat 2)
  have hrec:=h.sub_const z⁻¹ |>.add hend
  convert (postTransparency:=.default) hrec using 1
  · ext n
    rw [gammaSeqLogDeriv_add_one z (n+1)]
    simp only [Nat.cast_add,Nat.cast_one]
    ring
  · rw [Complex.digamma_apply_add_one z hz]
    ring_nf
theorem tendsto_gammaSeqLogDeriv_of_im_ne_zero (z:ℂ) (hz:z.im ≠ 0) :
    Tendsto (fun n:ℕ => gammaSeqLogDeriv z (n+1)) atTop
      (nhds (Complex.digamma z)):=by
  obtain ⟨k:ℕ,hk⟩:=exists_nat_gt (-z.re)
  have hbase:Tendsto
      (fun n:ℕ => gammaSeqLogDeriv (z+k) (n+1)) atTop
      (nhds (Complex.digamma (z+k))):=by
    apply tendsto_gammaSeqLogDeriv
    simp only [Complex.add_re,Complex.natCast_re]
    linarith
  have hshift:∀ k:ℕ,
      Tendsto (fun n:ℕ => gammaSeqLogDeriv (z+k) (n+1)) atTop
          (nhds (Complex.digamma (z+k))) ->
        Tendsto (fun n:ℕ => gammaSeqLogDeriv z (n+1)) atTop
          (nhds (Complex.digamma z)):=by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        intro hj
        apply ih
        apply tendsto_gammaSeqLogDeriv_of_add_one (z+j)
        · intro m hm
          have him:=congrArg Complex.im hm
          simp only [Complex.add_im,Complex.natCast_im,add_zero,neg_im,Complex.natCast_im,
            neg_zero] at him
          exact hz him
        · convert (postTransparency:=.default) hj using 1 <;> push_cast <;> ring_nf
  exact hshift k hbase
private lemma digamma_add_nat_of_im_ne_zero (z:ℂ) (hz:z.im ≠ 0) (k:ℕ) :
    Complex.digamma (z+k)=Complex.digamma z +
      ∑ j ∈ Finset.range k,(z+j)⁻¹:=by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,<- add_assoc,Complex.digamma_apply_add_one (z+k) (fun m hm => hz (by have:=congrArg Complex.im hm;simp at this;exact this)),ih,Finset.sum_range_succ,add_assoc]
private lemma continuousAt_digamma_of_re_pos (z:ℂ) (hz:0 < z.re) :
    ContinuousAt Complex.digamma z:=by
  let a:ℝ:=z.re / 2
  let b:ℝ:=z.re+1
  let s:Set ℂ:={w | a < w.re /\ w.re < b}
  have ha:0 < a:=by dsimp [a];linarith
  have hb:0 < b:=by dsimp [b];linarith
  have hs:IsOpen s:=by
    change IsOpen ({w:ℂ | a < w.re} ∩ {w:ℂ | w.re < b})
    exact (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hzs:z ∈ s:=by
    change a < z.re /\ z.re < b
    dsimp [a,b]
    constructor <;> linarith
  have hcont:ContinuousOn Complex.digamma s :=
    (gammaSeqLogDeriv_tendstoLocallyUniformlyOn_strip a b ha hb).continuousOn <|
      Filter.Frequently.of_forall fun n => by
        intro w hw
        have hwpos:0 < w.re:=ha.trans hw.1
        exact (hasDerivAt_gammaSeqLogDeriv w (n+1) fun j _ hzero => by
          have hre:=congrArg Complex.re hzero
          simp only [Complex.add_re,Complex.natCast_re,Complex.zero_re] at hre
          have hj:0 <= (j:ℝ):=Nat.cast_nonneg j
          linarith).continuousAt.continuousWithinAt
  exact hcont.continuousAt (hs.mem_nhds hzs)
theorem analyticAt_digamma_of_re_pos (z:ℂ) (hz:0 < z.re) :
    AnalyticAt ℂ Complex.digamma z :=
  (Complex.meromorphic_digamma z).analyticAt (continuousAt_digamma_of_re_pos z hz)
private lemma continuousAt_digamma_of_im_ne_zero (z:ℂ) (hz:z.im ≠ 0) :
    ContinuousAt Complex.digamma z:=by
  obtain ⟨k:ℕ,hk⟩:=exists_nat_gt (-z.re)
  have hzk:0 < (z+k).re:=by
    simp only [Complex.add_re,Complex.natCast_re]
    linarith
  have hcomp:ContinuousAt (fun w:ℂ => Complex.digamma (w+k)) z:=by
    have h:=ContinuousAt.comp (f:=fun w:ℂ => w+(k:ℂ))
      (g:=Complex.digamma) (continuousAt_digamma_of_re_pos (z+k) hzk)
      (continuousAt_id.add_const (k:ℂ))
    change ContinuousAt (fun w:ℂ => Complex.digamma (w+k)) z at h
    exact h
  have hsum:ContinuousAt (fun w:ℂ => ∑ j ∈ Finset.range k,(w+j)⁻¹) z:=by
    have hdiff:DifferentiableAt ℂ
        (fun w:ℂ => ∑ j ∈ Finset.range k,(w+j)⁻¹) z:=by
      apply DifferentiableAt.fun_sum
      intro j hj
      apply HasDerivAt.differentiableAt
      exact (hasDerivAt_inv fun hzero => by
        change z+(j:ℂ)=0 at hzero
        have him:=congrArg Complex.im hzero
        simp only [Complex.add_im,Complex.natCast_im,add_zero,Complex.zero_im] at him
        exact hz him).comp z ((hasDerivAt_id z).add_const (j:ℂ))
    exact hdiff.continuousAt
  apply (hcomp.sub hsum).congr_of_eventuallyEq
  filter_upwards [(isOpen_ne_fun Complex.continuous_im continuous_const).mem_nhds hz] with w hw
  change Complex.digamma w=Complex.digamma (w+k) -
    ∑ j ∈ Finset.range k,(w+j)⁻¹
  rw [digamma_add_nat_of_im_ne_zero w hw k]
  ring
private lemma differentiableAt_digamma_of_im_ne_zero (z:ℂ) (hz:z.im ≠ 0) :
    DifferentiableAt ℂ Complex.digamma z :=
  (Complex.meromorphic_digamma z).analyticAt
    (continuousAt_digamma_of_im_ne_zero z hz) |>.differentiableAt
private lemma deriv_digamma_add_one_of_im_ne_zero (z:ℂ) (hz:z.im ≠ 0) :
    deriv Complex.digamma (z+1)=deriv Complex.digamma z - z⁻¹ ^ 2:=by
  have hne:z ≠ 0:=by
    intro h
    have him:=congrArg Complex.im h
    simp only [Complex.zero_im] at him
    exact hz him
  have hleft:=(differentiableAt_digamma_of_im_ne_zero (z+1)
    (by simpa using hz)).hasDerivAt.comp z ((hasDerivAt_id z).add_const 1)
  have hright:=(differentiableAt_digamma_of_im_ne_zero z hz).hasDerivAt.add
    (hasDerivAt_inv hne)
  have heq:(Complex.digamma ∘ fun w:ℂ => id w+1) =ᶠ[nhds z]
      Complex.digamma+fun w:ℂ => w⁻¹:=by
    filter_upwards [(isOpen_ne_fun Complex.continuous_im continuous_const).mem_nhds hz] with w hw
    change Complex.digamma (w+1)=Complex.digamma w+w⁻¹
    apply Complex.digamma_apply_add_one
    intro m hm
    have him:=congrArg Complex.im hm
    simp only [neg_im,Complex.natCast_im,neg_zero] at him
    exact hw him
  have hder:=hleft.unique (hright.congr_of_eventuallyEq heq)
  simpa only [mul_one,inv_pow,sub_eq_add_neg] using hder
private lemma tendsto_gammaSeqTrigamma_of_add_one (z:ℂ) (hz:z.im ≠ 0)
    (h:Tendsto (fun n:ℕ => gammaSeqTrigamma (z+1) (n+1)) atTop
      (nhds (deriv Complex.digamma (z+1)))) :
    Tendsto (fun n:ℕ => gammaSeqTrigamma z (n+1)) atTop
      (nhds (deriv Complex.digamma z)):=by
  have hend:Tendsto (fun n:ℕ => (z+((n+2:ℕ):ℂ))⁻¹ ^ 2) atTop (nhds 0):=by
    simpa using (show Tendsto (fun n:ℕ => (z+((n+2:ℕ):ℂ))⁻¹) atTop
        (nhds 0) by
      simpa [Function.comp_def,Nat.cast_add] using
        (tendsto_inv_add_nat z).comp (tendsto_add_atTop_nat 2)).pow 2
  have hrec:=h.add_const (z⁻¹ ^ 2) |>.sub hend
  convert (postTransparency:=.default) hrec using 1
  · ext n
    rw [gammaSeqTrigamma_add_one z (n+1)]
    simp only [Nat.cast_add,Nat.cast_one]
    ring
  · rw [deriv_digamma_add_one_of_im_ne_zero z hz]
    ring_nf
theorem tendsto_gammaSeqTrigamma_of_im_ne_zero (z:ℂ) (hz:z.im ≠ 0) :
    Tendsto (fun n:ℕ => gammaSeqTrigamma z (n+1)) atTop
      (nhds (deriv Complex.digamma z)):=by
  obtain ⟨k:ℕ,hk⟩:=exists_nat_gt (-z.re)
  have hbase:Tendsto
      (fun n:ℕ => gammaSeqTrigamma (z+k) (n+1)) atTop
      (nhds (deriv Complex.digamma (z+k))):=by
    apply tendsto_gammaSeqTrigamma
    simp only [Complex.add_re,Complex.natCast_re]
    linarith
  have hshift:∀ k:ℕ,
      Tendsto (fun n:ℕ => gammaSeqTrigamma (z+k) (n+1)) atTop
          (nhds (deriv Complex.digamma (z+k))) ->
        Tendsto (fun n:ℕ => gammaSeqTrigamma z (n+1)) atTop
          (nhds (deriv Complex.digamma z)):=by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        intro hj
        apply ih
        apply tendsto_gammaSeqTrigamma_of_add_one (z+j)
        · simpa using hz
        · convert (postTransparency:=.default) hj using 1 <;> push_cast <;> ring_nf
  exact hshift k hbase
theorem tendsto_gammaSeqLogDeriv_of_mem_slitPlane (z:ℂ) (hz:z ∈ Complex.slitPlane) :
    Tendsto (fun n:ℕ => gammaSeqLogDeriv z (n+1)) atTop
      (nhds (Complex.digamma z)):=by
  rcases hz with hz | hz
  · exact tendsto_gammaSeqLogDeriv z hz
  · exact tendsto_gammaSeqLogDeriv_of_im_ne_zero z hz
theorem tendsto_gammaSeqTrigamma_of_mem_slitPlane (z:ℂ) (hz:z ∈ Complex.slitPlane) :
    Tendsto (fun n:ℕ => gammaSeqTrigamma z (n+1)) atTop
      (nhds (deriv Complex.digamma z)):=by
  rcases hz with hz | hz
  · exact tendsto_gammaSeqTrigamma z hz
  · exact tendsto_gammaSeqTrigamma_of_im_ne_zero z hz
theorem analyticAt_digamma_of_mem_slitPlane (z:ℂ) (hz:z ∈ Complex.slitPlane) :
    AnalyticAt ℂ Complex.digamma z:=by
  rcases hz with hz | hz
  · exact analyticAt_digamma_of_re_pos z hz
  · exact (Complex.meromorphic_digamma z).analyticAt
      (continuousAt_digamma_of_im_ne_zero z hz)
end SIC
end
end
section -- SICs.SpecialFunctions.Digamma.Asymptotics
noncomputable section
open Complex Real MeasureTheory Set Filter Asymptotics
namespace SIC
private lemma integral_Ioi_rpow_neg_three (N:ℕ) (hN:0 < N) :
    ∫ x in Ioi (N:ℝ),x ^ (-3:ℝ)=1 / (2*(N:ℝ) ^ 2):=by
  have hNR:0 < (N:ℝ):=Nat.cast_pos.mpr hN
  rw [integral_Ioi_rpow_of_lt (by norm_num:(-3:ℝ) < -1) hNR]
  rw [show (-3:ℝ)+1=-2 by norm_num,Real.rpow_neg hNR.le]
  field_simp [hNR.ne']
  exact (Real.rpow_natCast (N:ℝ) 2).symm
private lemma summable_rpow_nat_add_neg_three (N:ℕ) :
    Summable (fun j:ℕ => ((j:ℝ)+N) ^ (-3:ℝ)):=by
  have hall:Summable (fun j:ℕ => (j:ℝ) ^ (-3:ℝ)):=by
    rw [Real.summable_nat_rpow]
    norm_num
  simpa only [Nat.cast_add] using (summable_nat_add_iff N).mpr hall
private lemma tsum_rpow_nat_add_neg_three_le (N:ℕ) (hN:0 < N) :
    ∑' j:ℕ,((j:ℝ)+N) ^ (-3:ℝ) ≤ 3 / (2*(N:ℝ) ^ 2):=by
  let f:ℝ -> ℝ:=fun x => x ^ (-3:ℝ)
  have hNR:0 < (N:ℝ):=Nat.cast_pos.mpr hN
  have hanti:AntitoneOn f (Ici (N:ℝ)) :=
    (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by norm_num:(-3:ℝ) <= 0)).mono
      fun x hx => hNR.trans_le hx
  have hint:IntegrableOn f (Ioi (N:ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num:(-3:ℝ) < -1) hNR
  have hnonneg:∀ x ∈ Ioi (N:ℝ),0 ≤ f x :=
    fun x hx => Real.rpow_nonneg (le_of_lt <| hNR.trans hx) _
  have htail:=hanti.tsum_comp_add_le_integral N hint hnonneg
  rw [integral_Ioi_rpow_neg_three N hN] at htail
  have hsum:Summable (fun j:ℕ => f ((j:ℝ)+N)) :=
    summable_rpow_nat_add_neg_three N
  have htail':∑' j:ℕ,f (((j+1:ℕ):ℝ)+N) ≤
      1 / (2*(N:ℝ) ^ 2):=by
    convert (postTransparency:=.default) htail using 1
    congr 1
    funext j
    congr 1
    push_cast
    ring
  rw [hsum.tsum_eq_zero_add]
  have hfN:f N=1 / (N:ℝ) ^ 3:=by
    dsimp [f]
    rw [Real.rpow_neg hNR.le,one_div]
    exact congrArg Inv.inv (Real.rpow_natCast (N:ℝ) 3)
  simp only [Nat.cast_zero,zero_add]
  rw [hfN]
  have hNge:(1:ℝ) <= N:=by exact_mod_cast hN
  calc
    1 / (N:ℝ) ^ 3+∑' j:ℕ,f (((j+1:ℕ):ℝ)+N) ≤
        1 / (N:ℝ) ^ 3+1 / (2*(N:ℝ) ^ 2):=by
      exact add_le_add_right htail' _
    _ <= 3 / (2*(N:ℝ) ^ 2):=by
      rw [div_eq_mul_inv]
      field_simp
      nlinarith
private lemma sum_range_inv_nat_add_cube_le (N M:ℕ) (hN:0 < N) :
    ∑ j ∈ Finset.range M,(((N+j:ℕ):ℝ) ^ 3)⁻¹ ≤
      3 / (2*(N:ℝ) ^ 2):=by
  have hsum:=summable_rpow_nat_add_neg_three N
  calc
    (∑ j ∈ Finset.range M,(((N+j:ℕ):ℝ) ^ 3)⁻¹) =
        ∑ j ∈ Finset.range M,((j:ℝ)+N) ^ (-3:ℝ):=by
          apply Finset.sum_congr rfl
          intro j hj
          rw [Real.rpow_neg]
          · have hpow:((((N+j:ℕ):ℝ)) ^ 3) =
                ((j:ℝ)+N) ^ 3:=by
              push_cast
              ring
            exact (congrArg Inv.inv hpow).trans
              (congrArg Inv.inv (Real.rpow_natCast ((j:ℝ)+N) 3).symm)
          · positivity
    _ ≤ ∑' j:ℕ,((j:ℝ)+N) ^ (-3:ℝ):=by
      apply hsum.sum_le_tsum
      intro j hj
      exact Real.rpow_nonneg (by positivity) _
    _ <= _:=tsum_rpow_nat_add_neg_three_le N hN
private lemma slitPlane_nat_mul_add (tau:ℂ) (htau:tau ∈ Complex.slitPlane)
    (N:ℕ) (hN:0 < N) (j:ℕ):(N:ℂ)*tau+j ∈ Complex.slitPlane:=by
  rcases htau with h | h
  · left
    simp only [Complex.add_re,Complex.mul_re,Complex.natCast_re,
      Complex.natCast_im,zero_mul,sub_zero]
    positivity
  · right
    simpa using mul_ne_zero (Nat.cast_ne_zero.mpr hN.ne':(N:ℝ) ≠ 0) h
private lemma ray_denominator_pos (tau:ℂ) (htau:tau ∈ Complex.slitPlane) :
    0 < max tau.re |tau.im|:=by
  rcases htau with h | h
  · exact lt_max_of_lt_left h
  · exact lt_max_of_lt_right (abs_pos.mpr h)
public noncomputable def digammaRayConstant (tau:ℂ):ℝ :=
  1+(1+‖tau‖) / max tau.re |tau.im|
lemma digammaRayConstant_pos (tau:ℂ) (htau:tau ∈ Complex.slitPlane) :
    0 < digammaRayConstant tau:=by
  have:=ray_denominator_pos tau htau
  unfold digammaRayConstant
  positivity
lemma continuousOn_digammaRayConstant :
    ContinuousOn digammaRayConstant Complex.slitPlane:=by
  intro tau htau
  exact (continuousAt_const.add ((continuousAt_const.add continuous_norm.continuousAt).div
    (Complex.continuous_re.continuousAt.max Complex.continuous_im.continuousAt.abs)
    (ray_denominator_pos tau htau).ne')).continuousWithinAt
lemma nat_add_le_digammaRayConstant_mul_norm (tau:ℂ)
    (htau:tau ∈ Complex.slitPlane) (N j:ℕ) :
    ((N+j:ℕ):ℝ) <= digammaRayConstant tau*‖(N:ℂ)*tau+j‖:=by
  let a:ℂ:=(N:ℂ)*tau+j
  have hreal:(N:ℝ)*tau.re <= ‖a‖:=by
    have h:=Complex.re_le_norm a
    simp only [a,Complex.add_re,Complex.mul_re,Complex.natCast_re,
      Complex.natCast_im,zero_mul,sub_zero] at h
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  have him:(N:ℝ) * |tau.im| <= ‖a‖:=by
    simpa [a,abs_mul,abs_of_nonneg (Nat.cast_nonneg N:(0:ℝ) <= N)]
      using Complex.abs_im_le_norm a
  have hN:(N:ℝ) <= ‖a‖ / max tau.re |tau.im|:=by
    apply (le_div_iff₀ (ray_denominator_pos tau htau)).2
    rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg N)]
    exact max_le hreal him
  have hj:(j:ℝ) <= ‖a‖+(N:ℝ)*‖tau‖:=by
    calc
      (j:ℝ)=‖a - (N:ℂ)*tau‖:=by simp [a]
      _ <= ‖a‖+‖(N:ℂ)*tau‖:=norm_sub_le _ _
      _=‖a‖+(N:ℝ)*‖tau‖:=by simp
  have hNnorm:=mul_le_mul_of_nonneg_right hN (norm_nonneg tau)
  rw [Nat.cast_add]
  calc
    (N:ℝ)+j <= ‖a‖ / max tau.re |tau.im| +
        (‖a‖+(‖a‖ / max tau.re |tau.im|)*‖tau‖):=by linarith
    _=digammaRayConstant tau*‖a‖:=by unfold digammaRayConstant;ring
private lemma norm_slitRay_inv_le (tau:ℂ) (htau:tau ∈ Complex.slitPlane)
    (N:ℕ) (hN:0 < N) (j:ℕ) :
    ‖(((N:ℂ)*tau+j)⁻¹)‖ <= digammaRayConstant tau / ((N+j:ℕ):ℝ):=by
  have ha:=Complex.slitPlane_ne_zero (slitPlane_nat_mul_add tau htau N hN j)
  rw [norm_inv]
  apply (le_div_iff₀ (Nat.cast_pos.mpr (Nat.add_pos_left hN j))).2
  have h:=nat_add_le_digammaRayConstant_mul_norm tau htau N j
  calc
    _ <= ‖(N:ℂ)*tau+j‖⁻¹ *
        (digammaRayConstant tau*‖(N:ℂ)*tau+j‖) :=
      mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (norm_nonneg _))
    _=digammaRayConstant tau:=by field_simp [norm_ne_zero_iff.mpr ha]
private lemma norm_trigamma_remainder_le (tau:ℂ) (htau:tau ∈ Complex.slitPlane)
    (N:ℕ) (hN:0 < N) (j:ℕ) :
    ‖(((N:ℂ)*tau+j)⁻¹ ^ 2*((N:ℂ)*tau+j+1)⁻¹)‖ <=
      digammaRayConstant tau ^ 3*((((N+j:ℕ):ℝ) ^ 3)⁻¹):=by
  have hC:=(digammaRayConstant_pos tau htau).le
  have hj:=norm_slitRay_inv_le tau htau N hN j
  have hj1:=norm_slitRay_inv_le tau htau N hN (j+1)
  have hj1':‖((N:ℂ)*tau+j+1)⁻¹‖ <=
      digammaRayConstant tau / (((N+(j+1):ℕ):ℝ)):=by
    simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using hj1
  have hfrac:digammaRayConstant tau / (((N+(j+1):ℕ):ℝ)) <=
      digammaRayConstant tau / (((N+j:ℕ):ℝ)):=by
    gcongr
    omega
  rw [norm_mul,norm_pow]
  calc
    ‖((N:ℂ)*tau+j)⁻¹‖ ^ 2*‖((N:ℂ)*tau+j+1)⁻¹‖ <=
        (digammaRayConstant tau / ((N+j:ℕ):ℝ)) ^ 2 *
          (digammaRayConstant tau / ((N+(j+1):ℕ):ℝ)):=by
      gcongr
    _ <= (digammaRayConstant tau / ((N+j:ℕ):ℝ)) ^ 3:=by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left hfrac (sq_nonneg _)
    _=digammaRayConstant tau ^ 3*((((N+j:ℕ):ℝ) ^ 3)⁻¹):=by
      field_simp
private lemma gammaSeqTrigamma_sub_inv_add_endpoint (z:ℂ) (n:ℕ)
    (hz:∀ j ∈ Finset.range (n+2),z+j ≠ 0) :
    gammaSeqTrigamma z n - z⁻¹+(z+(n+1:ℕ))⁻¹ =
      ∑ j ∈ Finset.range (n+1),(z+j)⁻¹ ^ 2*(z+j+1)⁻¹:=by
  have htel:(∑ j ∈ Finset.range (n+1),
      ((z+j)⁻¹ - (z+(j+1:ℕ))⁻¹)) =
      z⁻¹ - (z+(n+1:ℕ))⁻¹:=by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero] using
      (Finset.sum_range_sub' (fun j:ℕ => (z+j)⁻¹) (n+1))
  rw [gammaSeqTrigamma]
  calc
    (∑ j ∈ Finset.range (n+1),(z+j)⁻¹ ^ 2) - z⁻¹ +
        (z+(n+1:ℕ))⁻¹ =
        (∑ j ∈ Finset.range (n+1),(z+j)⁻¹ ^ 2) -
          (z⁻¹ - (z+(n+1:ℕ))⁻¹):=by ring
    _=(∑ j ∈ Finset.range (n+1),(z+j)⁻¹ ^ 2) -
          ∑ j ∈ Finset.range (n+1),
            ((z+j)⁻¹ - (z+(j+1:ℕ))⁻¹):=by rw [htel]
    _=∑ j ∈ Finset.range (n+1),
          ((z+j)⁻¹ ^ 2 - ((z+j)⁻¹ - (z+(j+1:ℕ))⁻¹)):=by
        symm
        exact Finset.sum_sub_distrib
          (s:=Finset.range (n+1))
          (f:=fun j:ℕ => (z+j)⁻¹ ^ 2)
          (g:=fun j:ℕ => (z+j)⁻¹ - (z+(j+1:ℕ))⁻¹)
    _=_:=by
      apply Finset.sum_congr rfl
      intro j hj
      have hj':j < n+1:=Finset.mem_range.mp hj
      have hzero:z+j ≠ 0:=hz j (Finset.mem_range.mpr (by omega))
      have hzero1:z+j+1 ≠ 0:=by
        simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using
          hz (j+1) (Finset.mem_range.mpr (by omega))
      rw [show z+(j+1:ℕ)=z+j+1 by push_cast;ring]
      field_simp [hzero,hzero1]
      ring
private lemma gammaSeqTrigamma_remainder_norm_le (tau:ℂ) (htau:tau ∈ Complex.slitPlane)
    (N:ℕ) (hN:0 < N) (n:ℕ) :
    ‖gammaSeqTrigamma ((N:ℂ)*tau) n - ((N:ℂ)*tau)⁻¹ +
        ((N:ℂ)*tau+(n+1:ℕ))⁻¹‖ <=
      3*digammaRayConstant tau ^ 3 / (2*(N:ℝ) ^ 2):=by
  have hz:∀ j ∈ Finset.range (n+2),(N:ℂ)*tau+j ≠ 0 :=
    fun j _ => Complex.slitPlane_ne_zero (slitPlane_nat_mul_add tau htau N hN j)
  rw [gammaSeqTrigamma_sub_inv_add_endpoint ((N:ℂ)*tau) n hz]
  calc
    ‖∑ j ∈ Finset.range (n+1),
        (((N:ℂ)*tau+j)⁻¹ ^ 2*((N:ℂ)*tau+j+1)⁻¹)‖ <=
        ∑ j ∈ Finset.range (n+1),
          ‖(((N:ℂ)*tau+j)⁻¹ ^ 2*((N:ℂ)*tau+j+1)⁻¹)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (n+1),
          digammaRayConstant tau ^ 3*((((N+j:ℕ):ℝ) ^ 3)⁻¹):=by
      gcongr with j hj
      exact norm_trigamma_remainder_le tau htau N hN j
    _=digammaRayConstant tau ^ 3 *
          ∑ j ∈ Finset.range (n+1),((((N+j:ℕ):ℝ) ^ 3)⁻¹):=by
      simp only [Finset.mul_sum]
    _ <= digammaRayConstant tau ^ 3*(3 / (2*(N:ℝ) ^ 2)):=by
      gcongr
      · exact pow_nonneg (digammaRayConstant_pos tau htau).le _
      · exact sum_range_inv_nat_add_cube_le N (n+1) hN
    _=3*digammaRayConstant tau ^ 3 / (2*(N:ℝ) ^ 2):=by ring
theorem norm_deriv_digamma_mul_sub_inv_le (tau:ℂ) (htau:tau ∈ Complex.slitPlane)
    (N:ℕ) (hN:0 < N) :
    ‖deriv Complex.digamma ((N:ℂ)*tau) - ((N:ℂ)*tau)⁻¹‖ <=
      3*(1+(1+‖tau‖) / max tau.re |tau.im|) ^ 3 / (2*(N:ℝ) ^ 2):=by
  let z:ℂ:=(N:ℂ)*tau
  have hz:z ∈ Complex.slitPlane:=by
    simpa [z] using slitPlane_nat_mul_add tau htau N hN 0
  have htri:=tendsto_gammaSeqTrigamma_of_mem_slitPlane z hz
  have hend:Tendsto (fun n:ℕ => (z+((n+2:ℕ):ℂ))⁻¹) atTop (nhds 0):=by
    apply tendsto_inv₀_cobounded.comp
    exact (tendsto_const_add_cobounded z).comp
      (tendsto_natCast_atTop_cobounded.comp (tendsto_add_atTop_nat 2))
  have hlim:Tendsto (fun n:ℕ =>
      gammaSeqTrigamma z (n+1) - z⁻¹+(z+(n+2:ℕ))⁻¹) atTop
      (nhds (deriv Complex.digamma z - z⁻¹)):=by
    simpa only [add_zero] using (htri.sub_const z⁻¹).add hend
  apply le_of_tendsto hlim.norm
  apply Filter.Eventually.of_forall
  intro n
  simpa only [digammaRayConstant] using
    gammaSeqTrigamma_remainder_norm_le tau htau N hN (n+1)
theorem deriv_digamma_mul_sub_inv_isBigO (tau:ℂ) (htau:tau ∈ Complex.slitPlane) :
    (fun n:ℕ => deriv Complex.digamma (((n+1:ℕ):ℂ)*tau) -
      (((n+1:ℕ):ℂ)*tau)⁻¹) =O[atTop]
      (fun n:ℕ => ((((n+1:ℕ):ℝ) ^ 2)⁻¹)):=by
  apply IsBigO.of_bound (3*digammaRayConstant tau ^ 3 / 2)
  apply Filter.Eventually.of_forall
  intro n
  rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  calc
    ‖deriv Complex.digamma (((n+1:ℕ):ℂ)*tau) -
        (((n+1:ℕ):ℂ)*tau)⁻¹‖ <=
        3*digammaRayConstant tau ^ 3 / (2*(((n+1:ℕ):ℝ) ^ 2)) :=
      norm_deriv_digamma_mul_sub_inv_le tau htau (n+1) (Nat.zero_lt_succ n)
    _=3*digammaRayConstant tau ^ 3 / 2 *
          ((((n+1:ℕ):ℝ) ^ 2)⁻¹):=by ring
theorem summable_deriv_digamma_mul_sub_inv (tau:ℂ) (htau:tau ∈ Complex.slitPlane) :
    Summable (fun n:ℕ =>
      deriv Complex.digamma (((n+1:ℕ):ℂ)*tau) -
        (((n+1:ℕ):ℂ)*tau)⁻¹):=by
  have hs:Summable (fun n:ℕ => ((((n+1:ℕ):ℝ) ^ 2)⁻¹)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by decide))
  exact summable_of_isBigO_nat hs (deriv_digamma_mul_sub_inv_isBigO tau htau)
private lemma log_one_add_inv_eq_sub {a:ℂ} (ha:a ∈ Complex.slitPlane)
    (hinv:‖a⁻¹‖ < 1) :
    Complex.log (1+a⁻¹)=Complex.log (a+1) - Complex.log a:=by
  have ha0:=Complex.slitPlane_ne_zero ha
  have hw:=Complex.mem_slitPlane_of_norm_lt_one hinv
  have him:(1+a⁻¹).im=-a.im / Complex.normSq a:=by simp [Complex.inv_im]
  have harg:a.arg+(1+a⁻¹).arg ∈ Ioc (-π) π:=by
    rcases lt_trichotomy a.im 0 with h | h | h
    · have haarg:=Complex.arg_neg_iff.mpr h
      have hwarg:=Complex.arg_nonneg_iff.mpr (show 0 <= (1+a⁻¹).im by
        rw [him];exact div_nonneg (neg_nonneg.mpr h.le) (normSq_nonneg a))
      constructor <;> linarith [Complex.neg_pi_lt_arg a,Complex.arg_le_pi (1+a⁻¹)]
    · have hare:0 < a.re:=ha.resolve_right (not_ne_iff.mpr h)
      have hwre:0 < (1+a⁻¹).re:=hw.resolve_right (by simp [him,h])
      simp [Complex.arg_eq_zero_iff.mpr ⟨hare.le,h⟩,
        Complex.arg_eq_zero_iff.mpr ⟨hwre.le,by simp [him,h]⟩,Real.pi_pos.le,
        Real.pi_pos]
    · have haarg:=Complex.arg_nonneg_iff.mpr h.le
      have hwarg:=Complex.arg_neg_iff.mpr (show (1+a⁻¹).im < 0 by
        rw [him];exact div_neg_of_neg_of_pos (neg_neg_of_pos h) (normSq_pos.mpr ha0))
      constructor <;> linarith [Complex.neg_pi_lt_arg (1+a⁻¹),Complex.arg_le_pi a]
  have hlog:=Complex.log_mul ha0 (Complex.slitPlane_ne_zero hw) harg
  rw [show a*(1+a⁻¹)=a+1 by field_simp] at hlog
  rw [hlog]
  ring
private noncomputable def correctedDigammaTerm (a:ℂ):ℂ :=
  Complex.log (1+a⁻¹) - a⁻¹+(a⁻¹ - (a+1)⁻¹) / 2
private lemma norm_correctedDigammaTerm_le {a:ℂ} (ha:a ≠ 0)
    (hinv:‖a⁻¹‖ <= 1 / 2) :
    ‖correctedDigammaTerm a‖ <= (5 / 3:ℝ)*‖a⁻¹‖ ^ 3:=by
  let w:ℂ:=a⁻¹
  have hw:‖w‖ < 1:=lt_of_le_of_lt hinv (by norm_num)
  have hone:1+w ≠ 0:=by
    intro h
    have hneg:w=-1:=by linear_combination h
    rw [hneg,norm_neg,norm_one] at hw
    exact lt_irrefl 1 hw
  have hlog :
      ‖Complex.log (1+w) - (w - w ^ 2 / 2)‖ <=
        ‖w‖ ^ 3*(1 - ‖w‖)⁻¹ / 3:=by
    have htaylor:Complex.logTaylor 3 w=w - w ^ 2 / 2:=by
      norm_num [Complex.logTaylor,Finset.sum_range_succ]
      ring
    have h:=Complex.norm_log_sub_logTaylor_le 2 hw
    rw [htaylor] at h
    norm_num at h
    exact h
  have hden:(1 - ‖w‖)⁻¹ <= 2:=by
    rw [inv_le_comm₀ (sub_pos_of_lt hw) (by norm_num:(0:ℝ) < 2)]
    linarith
  have hlog' :
      ‖Complex.log (1+w) - (w - w ^ 2 / 2)‖ <= (2 / 3:ℝ)*‖w‖ ^ 3:=by
    calc
      _ <= ‖w‖ ^ 3*(1 - ‖w‖)⁻¹ / 3:=hlog
      _ <= ‖w‖ ^ 3*2 / 3:=by gcongr
      _=(2 / 3:ℝ)*‖w‖ ^ 3:=by ring
  have haone:(a+1)⁻¹=w / (1+w):=by
    dsimp [w]
    field_simp [ha,hone]
  have hrewrite:correctedDigammaTerm a =
      (Complex.log (1+w) - (w - w ^ 2 / 2)) - w ^ 3 / (2*(1+w)):=by
    unfold correctedDigammaTerm
    change Complex.log (1+w) - w+(w - (a+1)⁻¹) / 2=_
    rw [haone]
    field_simp [hone]
    ring
  have honeNorm:(1 / 2:ℝ) <= ‖1+w‖:=by
    calc
      (1 / 2:ℝ) <= 1 - ‖w‖:=by linarith
      _ <= ‖1+w‖:=by
        simpa only [norm_one,norm_neg,sub_neg_eq_add] using norm_sub_norm_le 1 (-w)
  have hsecond:‖w ^ 3 / (2*(1+w))‖ <= ‖w‖ ^ 3:=by
    rw [norm_div,norm_mul,Complex.norm_ofNat,norm_pow]
    apply (div_le_iff₀ (mul_pos (by norm_num) (norm_pos_iff.mpr hone))).2
    have hfactor:(1:ℝ) <= 2*‖1+w‖:=by linarith
    calc
      ‖w‖ ^ 3=‖w‖ ^ 3*1:=by ring
      _ <= ‖w‖ ^ 3*(2*‖1+w‖) :=
        mul_le_mul_of_nonneg_left hfactor (by positivity)
  rw [hrewrite]
  exact (norm_sub_le _ _).trans <| by linarith
private lemma gammaSeqLogDeriv_corrected_eq (z:ℂ) (hz:z ∈ Complex.slitPlane) (n:ℕ)
    (hinv:∀ j ∈ Finset.range (n+1),‖(z+j)⁻¹‖ < 1) :
    gammaSeqLogDeriv z n - Complex.log z+z⁻¹ / 2 =
      Complex.log n - Complex.log (z+(n+1:ℕ)) +
        (z+(n+1:ℕ))⁻¹ / 2 +
        ∑ j ∈ Finset.range (n+1),correctedDigammaTerm (z+j):=by
  have hlogtel:(∑ j ∈ Finset.range (n+1),Complex.log (1+(z+j)⁻¹)) =
      Complex.log (z+(n+1:ℕ)) - Complex.log z:=by
    calc
      (∑ j ∈ Finset.range (n+1),Complex.log (1+(z+j)⁻¹)) =
          ∑ j ∈ Finset.range (n+1),
            (Complex.log (z+(j+1:ℕ)) - Complex.log (z+j)):=by
        apply Finset.sum_congr rfl
        intro j hj
        rw [log_one_add_inv_eq_sub
          (by simpa using slitPlane_nat_mul_add z hz 1 (by decide) j) (hinv j hj)]
        congr 2
        push_cast
        ring
      _=-(∑ j ∈ Finset.range (n+1),
            (Complex.log (z+j) - Complex.log (z+(j+1:ℕ)))):=by
        rw [<- Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _=-(Complex.log z - Complex.log (z+(n+1:ℕ))):=by
        rw [Finset.sum_range_sub']
        simp only [Nat.cast_zero,add_zero]
      _=_:=by ring
  have hinvtel:(∑ j ∈ Finset.range (n+1),
      ((z+j)⁻¹ - (z+(j+1:ℕ))⁻¹)) =
      z⁻¹ - (z+(n+1:ℕ))⁻¹:=by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero] using
      (Finset.sum_range_sub' (fun j:ℕ => (z+j)⁻¹) (n+1))
  have hsumterm:(∑ j ∈ Finset.range (n+1),correctedDigammaTerm (z+j)) =
      (Complex.log (z+(n+1:ℕ)) - Complex.log z) -
        ∑ j ∈ Finset.range (n+1),(z+j)⁻¹ +
        (z⁻¹ - (z+(n+1:ℕ))⁻¹) / 2:=by
    calc
      (∑ j ∈ Finset.range (n+1),correctedDigammaTerm (z+j)) =
          ∑ j ∈ Finset.range (n+1),
            ((Complex.log (1+(z+j)⁻¹) - (z+j)⁻¹) +
              ((z+j)⁻¹ - (z+j+1)⁻¹) / 2):=by
        apply Finset.sum_congr rfl
        intro j hj
        unfold correctedDigammaTerm
        rfl
      _=(∑ j ∈ Finset.range (n+1),Complex.log (1+(z+j)⁻¹)) -
            (∑ j ∈ Finset.range (n+1),(z+j)⁻¹) +
            (∑ j ∈ Finset.range (n+1),
              ((z+j)⁻¹ - (z+(j+1:ℕ))⁻¹)) / 2:=by
        simp_rw [show ∀ j:ℕ,z+j+1=z+(j+1:ℕ) by
          intro j;push_cast;ring]
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_div]
      _=_:=by rw [hlogtel,hinvtel]
  unfold gammaSeqLogDeriv
  rw [hsumterm]
  ring
private lemma tendsto_correctedDigamma_endpoint (z:ℂ) (hz:z ∈ Complex.slitPlane) :
    Tendsto (fun n:ℕ =>
      Complex.log (n+1) - Complex.log (z+(n+2:ℕ)) +
        (z+(n+2:ℕ))⁻¹ / 2) atTop (nhds 0):=by
  have hinv:Tendsto (fun n:ℕ => ((((n+1:ℕ):ℂ))⁻¹)) atTop (nhds 0):=by
    apply tendsto_inv₀_cobounded.comp
    exact tendsto_natCast_atTop_cobounded.comp (tendsto_add_atTop_nat 1)
  have hratio:Tendsto (fun n:ℕ => 1+(z+1)*(((n+1:ℕ):ℂ))⁻¹)
      atTop (nhds 1):=by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
  have hlog:Tendsto (fun n:ℕ =>
      Complex.log (1+(z+1)*(((n+1:ℕ):ℂ))⁻¹)) atTop (nhds 0):=by
    simpa using hratio.clog Complex.one_mem_slitPlane
  have hlogdiff:Tendsto (fun n:ℕ =>
      Complex.log (n+1) - Complex.log (z+(n+2:ℕ))) atTop (nhds 0):=by
    have heq:(fun n:ℕ =>
        -Complex.log (1+(z+1)*(((n+1:ℕ):ℂ))⁻¹)) =ᶠ[atTop]
        (fun n:ℕ => Complex.log (n+1) - Complex.log (z+(n+2:ℕ))):=by
      filter_upwards with n
      have hnR:(0:ℝ) < ((n+1:ℕ):ℝ):=by positivity
      have hfactor:z+(n+2:ℕ) =
          ((n+1:ℕ):ℝ)*(1+(z+1)*(((n+1:ℕ):ℂ))⁻¹):=by
        field_simp
        push_cast
        ring
      rw [hfactor,Complex.log_ofReal_mul (r:=((n+1:ℕ):ℝ)) hnR]
      · rw [show (n:ℂ)+1=((n+1:ℕ):ℂ) by push_cast;ring]
        simp only [Complex.natCast_log]
        ring
      · intro hzero
        have hendzero:z+(n+2:ℕ)=0:=by rw [hfactor,hzero,mul_zero]
        exact Complex.slitPlane_ne_zero
          (by simpa using slitPlane_nat_mul_add z hz 1 (by decide) (n+2)) hendzero
    simpa only [neg_zero] using hlog.neg.congr' heq
  have hend:Tendsto (fun n:ℕ => (z+((n+2:ℕ):ℂ))⁻¹ / 2) atTop
      (nhds 0):=by
    have hinvEnd:Tendsto (fun n:ℕ => (z+((n+2:ℕ):ℂ))⁻¹) atTop
        (nhds 0):=by
      apply tendsto_inv₀_cobounded.comp
      exact (tendsto_const_add_cobounded z).comp
        (tendsto_natCast_atTop_cobounded.comp (tendsto_add_atTop_nat 2))
    simpa using hinvEnd.div_const 2
  simpa using hlogdiff.add hend
private lemma summable_inv_nat_add_cube (N:ℕ) :
    Summable (fun j:ℕ => ((((N+j:ℕ):ℝ) ^ 3)⁻¹)):=by
  simpa only [Nat.add_comm] using
    (summable_nat_add_iff N).mpr (Real.summable_nat_pow_inv.mpr (by decide:1 < 3))
private lemma norm_slitRay_inv_le_half (tau:ℂ) (htau:tau ∈ Complex.slitPlane)
    (N:ℕ) (hN:0 < N) (hlarge:2*digammaRayConstant tau <= (N:ℝ)) (j:ℕ) :
    ‖(((N:ℂ)*tau+j)⁻¹)‖ <= 1 / 2:=by
  have hC:=(digammaRayConstant_pos tau htau).le
  have hNR:(0:ℝ) < N:=Nat.cast_pos.mpr hN
  have hCN:digammaRayConstant tau / (N:ℝ) <= 1 / 2:=by
    apply (div_le_iff₀ hNR).2
    nlinarith
  have hfrac:digammaRayConstant tau / (((N+j:ℕ):ℝ)) <=
      digammaRayConstant tau / (N:ℝ):=by
    gcongr
    exact_mod_cast Nat.le_add_right N j
  exact (norm_slitRay_inv_le tau htau N hN j).trans (hfrac.trans hCN)
private lemma norm_correctedDigammaTerm_slitRay_le (tau:ℂ) (htau:tau ∈ Complex.slitPlane)
    (N:ℕ) (hN:0 < N) (hlarge:2*digammaRayConstant tau <= (N:ℝ)) (j:ℕ) :
    ‖correctedDigammaTerm ((N:ℂ)*tau+j)‖ <=
      (5 / 3:ℝ)*digammaRayConstant tau ^ 3*((((N+j:ℕ):ℝ) ^ 3)⁻¹):=by
  have hC:=(digammaRayConstant_pos tau htau).le
  have hj0:=Complex.slitPlane_ne_zero (slitPlane_nat_mul_add tau htau N hN j)
  calc
    ‖correctedDigammaTerm ((N:ℂ)*tau+j)‖ <=
        (5 / 3:ℝ)*‖((N:ℂ)*tau+j)⁻¹‖ ^ 3 :=
      norm_correctedDigammaTerm_le hj0
        (norm_slitRay_inv_le_half tau htau N hN hlarge j)
    _ <= (5 / 3:ℝ) *
        (digammaRayConstant tau / (((N+j:ℕ):ℝ))) ^ 3:=by
      gcongr
      exact norm_slitRay_inv_le tau htau N hN j
    _=(5 / 3:ℝ)*digammaRayConstant tau ^ 3 *
        ((((N+j:ℕ):ℝ) ^ 3)⁻¹):=by field_simp
private lemma hasSum_correctedDigammaTerm_slitRay (tau:ℂ) (htau:tau ∈ Complex.slitPlane)
    (N:ℕ) (hN:0 < N) (hlarge:2*digammaRayConstant tau <= (N:ℝ)) :
    HasSum (fun j:ℕ => correctedDigammaTerm ((N:ℂ)*tau+j))
      (Complex.digamma ((N:ℂ)*tau) - Complex.log ((N:ℂ)*tau) +
        ((N:ℂ)*tau)⁻¹ / 2):=by
  let z:ℂ:=(N:ℂ)*tau
  have hz:z ∈ Complex.slitPlane:=by
    simpa [z] using slitPlane_nat_mul_add tau htau N hN 0
  have hnorm:Summable (fun j:ℕ => ‖correctedDigammaTerm (z+j)‖):=by
    apply Summable.of_nonneg_of_le (fun j => norm_nonneg _)
      (fun j => by simpa only [z] using
        norm_correctedDigammaTerm_slitRay_le tau htau N hN hlarge j)
    exact (summable_inv_nat_add_cube N).mul_left
      ((5 / 3:ℝ)*digammaRayConstant tau ^ 3)
  apply (hasSum_iff_tendsto_nat_of_summable_norm hnorm).mpr
  have hleft:Tendsto (fun n:ℕ =>
      gammaSeqLogDeriv z (n+1) - Complex.log z+z⁻¹ / 2) atTop
      (nhds (Complex.digamma z - Complex.log z+z⁻¹ / 2)) :=
    ((tendsto_gammaSeqLogDeriv_of_mem_slitPlane z hz).sub_const _).add_const _
  have hend:=tendsto_correctedDigamma_endpoint z hz
  have hsum:Tendsto (fun n:ℕ =>
      ∑ j ∈ Finset.range (n+2),correctedDigammaTerm (z+j)) atTop
      (nhds (Complex.digamma z - Complex.log z+z⁻¹ / 2)):=by
    have hdiff:=hleft.sub hend
    simpa only [sub_zero] using hdiff.congr' (Filter.Eventually.of_forall fun n => by
      have hid:=gammaSeqLogDeriv_corrected_eq z hz (n+1)
        (fun j hj => lt_of_le_of_lt
          (by simpa only [z] using norm_slitRay_inv_le_half tau htau N hN hlarge j)
          (by norm_num))
      rw [show z+(n+2:ℕ)=z+(n:ℂ)+2 by push_cast;ring]
      rw [hid]
      push_cast
      ring_nf)
  apply (tendsto_add_atTop_iff_nat 2).mp
  simpa only [Function.comp_apply,z,Nat.add_comm] using hsum
theorem norm_digamma_mul_sub_log_add_half_inv_le (tau:ℂ) (htau:tau ∈ Complex.slitPlane)
    (N:ℕ) (hN:0 < N)
    (hlarge:2*(1+(1+‖tau‖) / max tau.re |tau.im|) <= (N:ℝ)) :
    ‖Complex.digamma ((N:ℂ)*tau) - Complex.log ((N:ℂ)*tau) +
        ((N:ℂ)*tau)⁻¹ / 2‖ <=
      5*(1+(1+‖tau‖) / max tau.re |tau.im|) ^ 3 / (2*(N:ℝ) ^ 2):=by
  have hsum:=hasSum_correctedDigammaTerm_slitRay tau htau N hN
    (by simpa only [digammaRayConstant] using hlarge)
  apply le_of_tendsto hsum.tendsto_sum_nat.norm
  apply Filter.Eventually.of_forall
  intro M
  calc
    ‖∑ j ∈ Finset.range M,correctedDigammaTerm ((N:ℂ)*tau+j)‖ ≤
        ∑ j ∈ Finset.range M,
          ‖correctedDigammaTerm ((N:ℂ)*tau+j)‖:=norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range M,
          (5 / 3:ℝ)*digammaRayConstant tau ^ 3 *
            ((((N+j:ℕ):ℝ) ^ 3)⁻¹):=by
      gcongr with j hj
      exact norm_correctedDigammaTerm_slitRay_le tau htau N hN
        (by simpa only [digammaRayConstant] using hlarge) j
    _=(5 / 3:ℝ)*digammaRayConstant tau ^ 3 *
          ∑ j ∈ Finset.range M,((((N+j:ℕ):ℝ) ^ 3)⁻¹):=by
      simp only [Finset.mul_sum]
    _ <= (5 / 3:ℝ)*digammaRayConstant tau ^ 3 *
          (3 / (2*(N:ℝ) ^ 2)):=by
      gcongr
      · exact mul_nonneg (by norm_num) (pow_nonneg (digammaRayConstant_pos tau htau).le _)
      · exact sum_range_inv_nat_add_cube_le N M hN
    _=5*(1+(1+‖tau‖) / max tau.re |tau.im|) ^ 3 / (2*(N:ℝ) ^ 2):=by
      unfold digammaRayConstant
      ring
theorem digamma_mul_sub_log_add_half_inv_isBigO (tau:ℂ) (htau:tau ∈ Complex.slitPlane) :
    (fun n:ℕ => Complex.digamma (((n+1:ℕ):ℂ)*tau) -
      Complex.log (((n+1:ℕ):ℂ)*tau) +
      ((((n+1:ℕ):ℂ)*tau)⁻¹) / 2) =O[atTop]
      (fun n:ℕ => ((((n+1:ℕ):ℝ) ^ 2)⁻¹)):=by
  apply IsBigO.of_bound (5*digammaRayConstant tau ^ 3 / 2)
  have hlarge:∀ᶠ n:ℕ in atTop,
      2*digammaRayConstant tau <= (((n+1:ℕ):ℝ)) :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).eventually
      (eventually_ge_atTop (2*digammaRayConstant tau))
  filter_upwards [hlarge] with n hn
  rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  calc
    ‖Complex.digamma (((n+1:ℕ):ℂ)*tau) -
        Complex.log (((n+1:ℕ):ℂ)*tau) +
        ((((n+1:ℕ):ℂ)*tau)⁻¹) / 2‖ <=
        5*digammaRayConstant tau ^ 3 /
          (2*(((n+1:ℕ):ℝ) ^ 2)):=by
      simpa only [digammaRayConstant] using
        norm_digamma_mul_sub_log_add_half_inv_le tau htau (n+1)
          (Nat.zero_lt_succ n) (by simpa only [digammaRayConstant] using hn)
    _=5*digammaRayConstant tau ^ 3 / 2 *
          ((((n+1:ℕ):ℝ) ^ 2)⁻¹):=by ring
theorem summable_digamma_mul_sub_log_add_half_inv (tau:ℂ) (htau:tau ∈ Complex.slitPlane) :
    Summable (fun n:ℕ =>
      Complex.digamma (((n+1:ℕ):ℂ)*tau) -
        Complex.log (((n+1:ℕ):ℂ)*tau) +
        ((((n+1:ℕ):ℂ)*tau)⁻¹) / 2):=by
  have hs:Summable (fun n:ℕ => ((((n+1:ℕ):ℝ) ^ 2)⁻¹)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by decide))
  exact summable_of_isBigO_nat hs (digamma_mul_sub_log_add_half_inv_isBigO tau htau)
end SIC
end
end
section -- SICs.SpecialFunctions.Digamma.Series
noncomputable section
open Complex Set Filter
namespace SIC
private lemma summableLocallyUniformlyOn_of_digammaRay_bound {f:ℕ -> ℂ -> ℂ}
    {A:ℝ} (hA:0 <= A)
    (hf:∀ n tau,tau ∈ Complex.slitPlane ->
      2*digammaRayConstant tau <= ((n+1:ℕ):ℝ) ->
      ‖f n tau‖ <= A*digammaRayConstant tau ^ 3 / (2*((n+1:ℕ):ℝ) ^ 2)) :
    SummableLocallyUniformlyOn f Complex.slitPlane:=by
  apply SummableLocallyUniformlyOn.of_locally_bounded_eventually Complex.isOpen_slitPlane
  intro K hK hKc
  obtain ⟨B,hB⟩:=hKc.bddAbove_image (continuousOn_digammaRayConstant.mono hK)
  let C:=max B 1
  have hC (tau:ℂ) (htau:tau ∈ K):digammaRayConstant tau <= C :=
    (hB (mem_image_of_mem _ htau)).trans (le_max_left _ _)
  have hs:Summable (fun n:ℕ => (((n+1:ℕ):ℝ) ^ 2)⁻¹):=by
    exact (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by decide))
  refine ⟨fun n => A*C ^ 3 / 2*(((n+1:ℕ):ℝ) ^ 2)⁻¹,
    hs.mul_left _,?_⟩
  have hlarge:∀ᶠ n:ℕ in atTop,2*C ≤ ((n+1:ℕ):ℝ) :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).eventually
      (eventually_ge_atTop (2*C))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hlarge] with n hn tau htau
  calc
    ‖f n tau‖ <= A*digammaRayConstant tau ^ 3 / (2*((n+1:ℕ):ℝ) ^ 2) :=
      hf n tau (hK htau) ((mul_le_mul_of_nonneg_left (hC tau htau) (by norm_num)).trans hn)
    _ <= A*C ^ 3 / (2*((n+1:ℕ):ℝ) ^ 2):=by
      gcongr
      · exact (digammaRayConstant_pos tau (hK htau)).le
      · exact hC tau htau
    _=_:=by ring
theorem summableLocallyUniformlyOn_trigamma_remainder :
    SummableLocallyUniformlyOn (fun n:ℕ => fun tau:ℂ =>
      deriv Complex.digamma (((n+1:ℕ):ℂ)*tau) -
        (((n+1:ℕ):ℂ)*tau)⁻¹) Complex.slitPlane:=by
  apply summableLocallyUniformlyOn_of_digammaRay_bound (A:=3) (by norm_num)
  intro n tau htau _
  exact norm_deriv_digamma_mul_sub_inv_le tau htau (n+1) (Nat.zero_lt_succ n)
theorem summableLocallyUniformlyOn_digamma_remainder :
    SummableLocallyUniformlyOn (fun n:ℕ => fun tau:ℂ =>
      Complex.digamma (((n+1:ℕ):ℂ)*tau) -
        Complex.log (((n+1:ℕ):ℂ)*tau) +
        (((n+1:ℕ):ℂ)*tau)⁻¹ / 2) Complex.slitPlane:=by
  apply summableLocallyUniformlyOn_of_digammaRay_bound (A:=5) (by norm_num)
  intro n tau htau hlarge
  exact norm_digamma_mul_sub_log_add_half_inv_le tau htau (n+1)
    (Nat.zero_lt_succ n) hlarge
private lemma slitPlane_succ_mul (n:ℕ) (tau:ℂ) (htau:tau ∈ Complex.slitPlane) :
    ((n+1:ℕ):ℂ)*tau ∈ Complex.slitPlane:=by
  rcases htau with h | h
  · left
    simpa using mul_pos (Nat.cast_pos.mpr (Nat.zero_lt_succ n) :
      (0:ℝ) < ((n+1:ℕ):ℝ)) h
  · right
    simpa using mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.add_one_ne_zero n) :
      ((n+1:ℕ):ℝ) ≠ 0) h
theorem differentiableOn_tsum_trigamma_remainder :
    DifferentiableOn ℂ (fun tau:ℂ => ∑' n:ℕ,
      (deriv Complex.digamma (((n+1:ℕ):ℂ)*tau) -
        (((n+1:ℕ):ℂ)*tau)⁻¹)) Complex.slitPlane:=by
  apply summableLocallyUniformlyOn_trigamma_remainder.differentiableOn Complex.isOpen_slitPlane
  intro n tau htau
  have hz:=slitPlane_succ_mul n tau htau
  have hmul:=(differentiableAt_id (𝕜:=ℂ) (x:=tau)).const_mul (((n+1:ℕ):ℂ))
  exact ((analyticAt_digamma_of_mem_slitPlane _ hz).deriv.differentiableAt.comp tau hmul).sub
    (hmul.inv (Complex.slitPlane_ne_zero hz))
theorem differentiableOn_tsum_digamma_remainder :
    DifferentiableOn ℂ (fun tau:ℂ => ∑' n:ℕ,
      (Complex.digamma (((n+1:ℕ):ℂ)*tau) -
        Complex.log (((n+1:ℕ):ℂ)*tau) +
        (((n+1:ℕ):ℂ)*tau)⁻¹ / 2)) Complex.slitPlane:=by
  apply summableLocallyUniformlyOn_digamma_remainder.differentiableOn Complex.isOpen_slitPlane
  intro n tau htau
  have hz:=slitPlane_succ_mul n tau htau
  have hmul:=(differentiableAt_id (𝕜:=ℂ) (x:=tau)).const_mul (((n+1:ℕ):ℂ))
  exact (((analyticAt_digamma_of_mem_slitPlane _ hz).differentiableAt.comp tau hmul).sub
    (hmul.clog hz)).add ((hmul.inv (Complex.slitPlane_ne_zero hz)).div_const 2)
end SIC
end
end
section -- SICs.SpecialFunctions.GammaZetaBounds
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology
namespace SIC
private lemma norm_Gamma_le_Gamma_re (s:ℂ) (hs:0 < s.re) :
    ‖Complex.Gamma s‖ <= Real.Gamma s.re:=by
  rw [Complex.Gamma_eq_integral hs,Complex.GammaIntegral,Real.Gamma_eq_integral hs]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [norm_mul,Complex.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos ht]
  simp
lemma analyticAt_Gamma_of_re_pos (s:ℂ) (hs:0 < s.re) :
    AnalyticAt ℂ Complex.Gamma s:=by
  have hdiff:DifferentiableOn ℂ Complex.Gamma {z:ℂ | 0 < z.re}:=by
    intro z hz
    change 0 < z.re at hz
    apply (Complex.differentiableAt_Gamma z _).differentiableWithinAt
    intro n hn
    have hre:=congrArg Complex.re hn
    simp only [neg_re,natCast_re] at hre
    have:=Nat.cast_nonneg (α:=ℝ) n
    linarith
  exact hdiff.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)
private lemma norm_le_norm_add_one (s:ℂ) (hs:0 <= s.re) :
    ‖s‖ <= ‖s+1‖:=by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [Complex.sq_norm,Complex.normSq_apply,add_re,one_re,add_im,one_im,
    add_zero]
  nlinarith
lemma norm_Gamma_le_div_norm_sq (s:ℂ) (hs:0 < s.re) :
    ‖Complex.Gamma s‖ <= Real.Gamma (s.re+2) / ‖s‖ ^ 2:=by
  have hs0:s ≠ 0:=by intro h;simp [h] at hs
  have hs1:s+1 ≠ 0:=by
    intro h
    have:=congrArg Complex.re h
    simp only [add_re,one_re,zero_re] at this
    linarith
  have hrec:Complex.Gamma (s+2)=(s+1)*s*Complex.Gamma s:=by
    rw [show s+2=(s+1)+1 by ring,
      Complex.Gamma_add_one (s+1) hs1,Complex.Gamma_add_one s hs0]
    ring
  have hbound:=norm_Gamma_le_Gamma_re (s+2) (by simp;linarith)
  rw [hrec,norm_mul,norm_mul] at hbound
  simp only [add_re,re_ofNat] at hbound
  apply (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hs0))).mpr
  calc
    ‖Complex.Gamma s‖*‖s‖ ^ 2 <= ‖s+1‖*‖s‖*‖Complex.Gamma s‖:=by
      nlinarith [mul_le_mul_of_nonneg_right (norm_le_norm_add_one s hs.le)
        (mul_nonneg (norm_nonneg s) (norm_nonneg (Complex.Gamma s)))]
    _ <= Real.Gamma (s.re+2):=hbound
theorem exists_norm_Gamma_le (a b:ℝ) (ha:-1 < a) :
    ∃ C:ℝ,0 ≤ C /\ ∀ s:ℂ,a ≤ s.re -> s.re ≤ b -> 1 ≤ |s.im| ->
      ‖Complex.Gamma s‖ <= C:=by
  have hc:ContinuousOn (fun x:ℝ => Real.Gamma (x+1)) (Icc a b) :=
    Real.differentiableOn_Gamma_Ioi.continuousOn.comp (by fun_prop)
      (fun x hx => show 0 < x+1 by linarith [hx.1])
  obtain ⟨C,hC⟩:=isCompact_Icc.bddAbove_image hc
  refine ⟨max C 0,le_max_right _ _,fun s hsa hsb hsi => ?_⟩
  have hn:1 <= ‖s‖:=hsi.trans (Complex.abs_im_le_norm s)
  have hs0:s ≠ 0:=norm_pos_iff.mp (by linarith)
  have hb:=norm_Gamma_le_Gamma_re (s+1) (by simp;linarith)
  rw [Complex.Gamma_add_one s hs0,norm_mul] at hb
  calc
    ‖Complex.Gamma s‖ <= ‖s‖*‖Complex.Gamma s‖:=by
      nlinarith [norm_nonneg (Complex.Gamma s)]
    _ <= Real.Gamma (s.re+1):=by simpa using hb
    _ <= C:=hC (mem_image_of_mem _ ⟨hsa,hsb⟩)
    _ <= max C 0:=le_max_left _ _
private lemma norm_mellin_le_endpoints {f:ℝ -> ℂ} {a b:ℝ}
    (ha:MellinConvergent f (a:ℂ)) (hb:MellinConvergent f (b:ℂ))
    {s:ℂ} (hsa:a <= s.re) (hsb:s.re <= b) :
    ‖mellin f s‖ <=
      (∫ t:ℝ in Ioi 0,‖(t:ℂ) ^ ((a:ℂ) - 1)*f t‖) +
      ∫ t:ℝ in Ioi 0,‖(t:ℂ) ^ ((b:ℂ) - 1)*f t‖:=by
  have hnorm (t:ℝ) (ht:0 < t) (z:ℂ) :
      ‖(t:ℂ) ^ (z - 1)*f t‖=t ^ (z.re - 1)*‖f t‖:=by
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ht]
    simp
  have hbound (t:ℝ) (ht:t ∈ Ioi 0) :
      ‖(t:ℂ) ^ (s - 1)*f t‖ <=
        ‖(t:ℂ) ^ ((a:ℂ) - 1)*f t‖ +
        ‖(t:ℂ) ^ ((b:ℂ) - 1)*f t‖:=by
    simp only [hnorm t ht,ofReal_re]
    rw [<- add_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact rpow_le_add_of_le ht (sub_le_sub_right hsa 1) (sub_le_sub_right hsb 1)
  have ha':IntegrableOn (fun t:ℝ => ‖(t:ℂ) ^ ((a:ℂ) - 1)*f t‖) (Ioi 0):=ha.norm
  have hb':IntegrableOn (fun t:ℝ => ‖(t:ℂ) ^ ((b:ℂ) - 1)*f t‖) (Ioi 0):=hb.norm
  refine (norm_integral_le_of_norm_le (ha'.add hb') ?_).trans_eq (integral_add ha' hb')
  exact (ae_restrict_mem measurableSet_Ioi).mono hbound
private lemma exists_norm_completedRiemannZeta₀_le (a b:ℝ) :
    ∃ C:ℝ,0 ≤ C /\ ∀ s:ℂ,a ≤ s.re -> s.re ≤ b ->
      ‖completedRiemannZeta₀ s‖ <= C:=by
  let P:=HurwitzZeta.hurwitzEvenFEPair 0
  let f:=P.f_modif
  have hf (x:ℝ):MellinConvergent f (x:ℂ) :=
    (P.isStrongFEPair_toStrongFEPair.hasMellin (x:ℂ)).1
  let C:=(∫ t:ℝ in Ioi 0,‖(t:ℂ) ^ (((a / 2:ℝ):ℂ) - 1)*f t‖) +
    ∫ t:ℝ in Ioi 0,‖(t:ℂ) ^ (((b / 2:ℝ):ℂ) - 1)*f t‖
  refine ⟨C / 2,div_nonneg (add_nonneg (integral_nonneg (fun _ => norm_nonneg _))
    (integral_nonneg (fun _ => norm_nonneg _))) (by norm_num),?_⟩
  intro s hsa hsb
  change ‖mellin f (s / 2) / 2‖ <= C / 2
  rw [norm_div,norm_ofNat]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact norm_mellin_le_endpoints (hf (a / 2)) (hf (b / 2))
    (by simpa using (div_le_div_of_nonneg_right hsa (by norm_num:(0:ℝ) <= 2)))
    (by simpa using (div_le_div_of_nonneg_right hsb (by norm_num:(0:ℝ) <= 2)))
private lemma norm_completedRiemannZeta_le (w:ℂ) :
    ‖completedRiemannZeta w‖ <=
      ‖completedRiemannZeta₀ w‖+‖w‖⁻¹+‖1 - w‖⁻¹:=by
  rw [completedRiemannZeta_eq]
  calc
    _ <= ‖completedRiemannZeta₀ w - 1 / w‖+‖1 / (1 - w)‖:=norm_sub_le _ _
    _ <= (‖completedRiemannZeta₀ w‖+‖1 / w‖)+‖1 / (1 - w)‖:=by
      gcongr
      exact norm_sub_le _ _
    _=_:=by simp [one_div]
lemma exists_norm_completedRiemannZeta_vertical_le (x:ℝ)
    (hx0:x ≠ 0) (hx1:x ≠ 1) :
    ∃ C:ℝ,∀ w:ℂ,w.re=x -> ‖completedRiemannZeta w‖ ≤ C:=by
  obtain ⟨C,_,hC⟩:=exists_norm_completedRiemannZeta₀_le x x
  refine ⟨C+|x|⁻¹+|1 - x|⁻¹,fun w hw => ?_⟩
  apply (norm_completedRiemannZeta_le w).trans
  gcongr
  · exact hC w (by simp [hw]) (by simp [hw])
  · simpa [hw] using Complex.abs_re_le_norm w
  · simpa [hw] using Complex.abs_re_le_norm (1 - w)
lemma exists_norm_completedRiemannZeta_strip_le (a b:ℝ) :
    ∃ C:ℝ,0 ≤ C /\ ∀ w:ℂ,a ≤ w.re -> w.re ≤ b -> 1 ≤ |w.im| ->
      ‖completedRiemannZeta w‖ <= C:=by
  obtain ⟨C,hC0,hC⟩:=exists_norm_completedRiemannZeta₀_le a b
  refine ⟨C+1+1,by positivity,fun w hwa hwb hwi => ?_⟩
  apply (norm_completedRiemannZeta_le w).trans
  have hn:1 <= ‖w‖:=hwi.trans (Complex.abs_im_le_norm w)
  have hn':1 <= ‖1 - w‖:=by
    simpa using hwi.trans (by simpa using Complex.abs_im_le_norm (1 - w))
  have hi:=inv_le_one_of_one_le₀ hn
  have hi':=inv_le_one_of_one_le₀ hn'
  linarith [hC w hwa hwb]
private lemma zeta_mul_Gamma_eq_completed (w:ℂ) (hwG:Complex.Gammaℝ w ≠ 0) :
    riemannZeta w*Complex.Gamma w =
      completedRiemannZeta w*Complex.Gammaℝ (w+1)*(2*Real.pi:ℂ) ^ w / 2:=by
  have hw0:w ≠ 0:=by
    rintro rfl
    exact hwG (by simp [Complex.Gammaℝ_def,Complex.Gamma_zero])
  have hp:(2*Real.pi:ℂ) ≠ 0:=mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hdup:=Complex.Gammaℝ_mul_Gammaℝ_add_one w
  rw [Complex.Gammaℂ_def,Complex.cpow_neg] at hdup
  have hg:Complex.Gamma w=Complex.Gammaℝ w*Complex.Gammaℝ (w+1) *
      (2*Real.pi:ℂ) ^ w / 2:=by
    rw [hdup]
    field_simp
  rw [riemannZeta_def_of_ne_zero hw0,hg]
  field_simp
public def gammaZetaBound (x:ℝ):ℝ :=
  Real.pi ^ (-(x+1) / 2)*Real.Gamma ((x+1) / 2)*(2*Real.pi) ^ x / 2
lemma gammaZetaBound_nonneg {x:ℝ} (hx:-1 < x):0 <= gammaZetaBound x:=by
  unfold gammaZetaBound
  exact div_nonneg (mul_nonneg
    (mul_nonneg (by positivity) (Real.Gamma_pos_of_pos (by linarith)).le) (by positivity))
    (by norm_num)
lemma continuousOn_gammaZetaBound:ContinuousOn gammaZetaBound (Ioi (-1)):=by
  unfold gammaZetaBound
  apply ContinuousOn.div_const
  apply ContinuousOn.mul
  · apply ContinuousOn.mul
    · exact (Real.continuous_const_rpow Real.pi_ne_zero).comp_continuousOn (by fun_prop)
    · exact Real.differentiableOn_Gamma_Ioi.continuousOn.comp (by fun_prop)
        (fun x hx => show 0 < (x+1) / 2 by have hx':-1 < x:=hx;linarith)
  · exact (Real.continuous_const_rpow (by positivity)).continuousOn
lemma norm_zeta_mul_Gamma_le (w:ℂ) (hw:0 < w.re) :
    ‖riemannZeta w*Complex.Gamma w‖ <= ‖completedRiemannZeta w‖*gammaZetaBound w.re:=by
  unfold gammaZetaBound
  rw [zeta_mul_Gamma_eq_completed w (Complex.Gammaℝ_ne_zero_of_re_pos hw),
    norm_div,norm_mul,norm_mul,
    Complex.Gammaℝ_def,norm_mul,
    show (2*Real.pi:ℂ)=((2*Real.pi:ℝ):ℂ) by push_cast;rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),norm_ofNat]
  have hg:=norm_Gamma_le_Gamma_re ((w+1) / 2) (by simp;linarith)
  simp only [div_ofNat_re,add_re,one_re,neg_re] at *
  calc
    _ <= ‖completedRiemannZeta w‖ *
        (Real.pi ^ (-(w.re+1) / 2)*Real.Gamma ((w.re+1) / 2)) *
        (2*Real.pi) ^ w.re / 2:=by gcongr
    _=_:=by ring
private def gammaZetaDecayBound (x:ℝ):ℝ :=
  Real.pi ^ (-(x+1) / 2)*Real.Gamma ((x+1) / 2+2)*(2*Real.pi) ^ x / 2
private lemma exists_gammaZetaDecayBound_le (a b:ℝ) (ha:-5 < a) :
    ∃ C:ℝ,0 ≤ C /\ ∀ x ∈ Icc a b,gammaZetaDecayBound x ≤ C:=by
  have hc:ContinuousOn gammaZetaDecayBound (Icc a b):=by
    unfold gammaZetaDecayBound
    apply ContinuousOn.div_const
    apply ContinuousOn.mul
    · apply ContinuousOn.mul
      · exact (Real.continuous_const_rpow Real.pi_ne_zero).comp_continuousOn (by fun_prop)
      · exact Real.differentiableOn_Gamma_Ioi.continuousOn.comp (by fun_prop)
          (fun x hx => show 0 < (x+1) / 2+2 by linarith [hx.1])
    · exact (Real.continuous_const_rpow (by positivity)).continuousOn
  obtain ⟨C,hC⟩:=isCompact_Icc.bddAbove_image hc
  exact ⟨max C 0,le_max_right _ _,fun x hx =>
    (hC (mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩
private lemma norm_zeta_mul_Gamma_le_div_norm_sq (s:ℂ) (hs:-1 < s.re)
    (hsG:Complex.Gammaℝ s ≠ 0) :
    ‖riemannZeta s*Complex.Gamma s‖ <=
      ‖completedRiemannZeta s‖*gammaZetaDecayBound s.re / ‖(s+1) / 2‖ ^ 2:=by
  unfold gammaZetaDecayBound
  rw [zeta_mul_Gamma_eq_completed s hsG,norm_div,norm_mul,norm_mul,
    Complex.Gammaℝ_def,norm_mul,
    show (2*Real.pi:ℂ)=((2*Real.pi:ℝ):ℂ) by push_cast;rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),norm_ofNat]
  have hg:=norm_Gamma_le_div_norm_sq ((s+1) / 2) (by simp;linarith)
  simp only [div_ofNat_re,add_re,one_re,neg_re] at *
  calc
    _ <= ‖completedRiemannZeta s‖ *
        (Real.pi ^ (-(s.re+1) / 2) *
          (Real.Gamma ((s.re+1) / 2+2) / ‖(s+1) / 2‖ ^ 2)) *
        (2*Real.pi) ^ s.re / 2:=by gcongr
    _=_:=by ring
private lemma one_add_im_sq_le_eight_half_norm_sq (s:ℂ) (hs:1 <= |s.im|) :
    1+s.im ^ 2 <= 8*‖(s+1) / 2‖ ^ 2:=by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [div_ofNat_re,div_ofNat_im,add_re,add_im,one_re,one_im,add_zero]
  nlinarith [sq_abs s.im,sq_nonneg (|s.im| - 1),sq_nonneg (s.re+1)]
theorem exists_norm_zeta_mul_Gamma_le (a b:ℝ) (ha:-1 < a) :
    ∃ C:ℝ,0 ≤ C /\ ∀ s:ℂ,a ≤ s.re -> s.re ≤ b -> 1 ≤ |s.im| ->
      ‖riemannZeta s*Complex.Gamma s‖ <= C / (1+s.im ^ 2):=by
  obtain ⟨Cz,hCz0,hCz⟩:=exists_norm_completedRiemannZeta_strip_le a b
  obtain ⟨Cg,hCg0,hCg⟩:=exists_gammaZetaDecayBound_le a b (by linarith)
  refine ⟨8*Cz*Cg,by positivity,fun s hsa hsb hsi => ?_⟩
  have hs:-1 < s.re:=ha.trans_le hsa
  have hsim:s.im ≠ 0:=by intro h;norm_num [h] at hsi
  have hsG:Complex.Gammaℝ s ≠ 0:=by
    rw [ne_eq,Complex.Gammaℝ_eq_zero_iff]
    rintro ⟨n,rfl⟩
    exact hsim (by simp)
  have hG:0 <= gammaZetaDecayBound s.re:=by
    unfold gammaZetaDecayBound
    have:=(Real.Gamma_pos_of_pos (show 0 < (s.re+1) / 2+2 by linarith)).le
    positivity
  have hd:=one_add_im_sq_le_eight_half_norm_sq s hsi
  have hn:0 < ‖(s+1) / 2‖ ^ 2:=by nlinarith [sq_nonneg s.im]
  calc
    _ <= ‖completedRiemannZeta s‖*gammaZetaDecayBound s.re / ‖(s+1) / 2‖ ^ 2 :=
      norm_zeta_mul_Gamma_le_div_norm_sq s hs hsG
    _ <= Cz*Cg / ‖(s+1) / 2‖ ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul (hCz s hsa hsb hsi)
        (hCg _ ⟨hsa,hsb⟩) hG hCz0) hn.le
    _ <= 8*Cz*Cg / (1+s.im ^ 2):=by
      rw [div_le_div_iff₀ hn (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hd (mul_nonneg hCz0 hCg0)]
theorem exists_norm_zeta_mul_Gamma_mul_reflected_le (c a b:ℝ)
    (ha:-1 < a) (hcb:-1 < c - b) :
    ∃ C:ℝ,0 ≤ C /\ ∀ s:ℂ,a ≤ s.re -> s.re ≤ b -> 1 ≤ |s.im| ->
      ‖(riemannZeta s*Complex.Gamma s) *
        (riemannZeta (c - s)*Complex.Gamma (c - s))‖ <= C / (1+s.im ^ 2):=by
  obtain ⟨C₁,hC₁0,hC₁⟩:=exists_norm_zeta_mul_Gamma_le a b ha
  obtain ⟨C₂,hC₂0,hC₂⟩:=exists_norm_zeta_mul_Gamma_le (c - b) (c - a) hcb
  refine ⟨C₁*C₂,mul_nonneg hC₁0 hC₂0,fun s hsa hsb hsi => ?_⟩
  have h₂:‖riemannZeta (c - s)*Complex.Gamma (c - s)‖ <= C₂:=by
    have h:‖riemannZeta (c - s)*Complex.Gamma (c - s)‖ <=
        C₂ / (1+s.im ^ 2):=by
      simpa using hC₂ (c - s) (by simp;linarith) (by simp;linarith) (by simpa)
    exact h.trans (div_le_self hC₂0 (by nlinarith [sq_nonneg s.im]))
  calc
    _=‖riemannZeta s*Complex.Gamma s‖ *
        ‖riemannZeta (c - s)*Complex.Gamma (c - s)‖:=norm_mul _ _
    _ <= (C₁ / (1+s.im ^ 2))*C₂ :=
      mul_le_mul (hC₁ s hsa hsb hsi) h₂ (norm_nonneg _) (by positivity)
    _=_:=by ring
end SIC
end
end
section -- SICs.Analysis.PuncturedNeighborhood
noncomputable section
open Complex Filter Topology
namespace SIC
theorem tendsto_add_const_nhdsNE (c z:ℂ) :
    Tendsto (fun ζ:ℂ => ζ+c) (𝓝[≠] z) (𝓝[≠] (z+c)):=by
  change Filter.map (fun ζ:ℂ => ζ+c) (𝓝[≠] z) <= 𝓝[≠] (z+c)
  exact le_of_eq ((Homeomorph.addRight c).map_punctured_nhds_eq z)
theorem eventuallyEq_comp_add_const_nhdsNE {f g:ℂ -> ℂ} {z c:ℂ}
    (h:f =ᶠ[𝓝[≠] (z+c)] g) :
    (fun w => f (w+c)) =ᶠ[𝓝[≠] z] fun w => g (w+c):=by
  simpa only [Function.comp_def] using h.comp_tendsto (tendsto_add_const_nhdsNE c z)
theorem eq_of_eventuallyEq_nhdsNE_of_continuousAt {f g:ℂ -> ℂ} {z:ℂ}
    (hf:ContinuousAt f z) (hg:ContinuousAt g z)
    (h:f =ᶠ[𝓝[≠] z] g):f z=g z:=by
  exact tendsto_nhds_unique_of_eventuallyEq
    (hf.tendsto.mono_left nhdsWithin_le_nhds)
    (hg.tendsto.mono_left nhdsWithin_le_nhds) h
private lemma eventuallyEq_add_neg_of_add {ι:Type*} [AddCommGroup ι]
    (F:ι -> ℂ -> ℂ) (c:ℂ) (v:ι)
    (h:∀ p z,(fun w => F p (w+c)) =ᶠ[𝓝[≠] z] F (p+v))
    (p:ι) (z:ℂ) :
    (fun w => F p (w - c)) =ᶠ[𝓝[≠] z] F (p - v):=by
  have hs:=eventuallyEq_comp_add_const_nhdsNE (c:=-c) (h (p - v) (z - c))
  simpa [sub_eq_add_neg,add_assoc] using hs.symm
lemma eventuallyEq_add_int_mul_of_add {ι:Type*} [AddCommGroup ι]
    (F:ι -> ℂ -> ℂ) (c:ℂ) (v:ι)
    (h:∀ p z,(fun w => F p (w+c)) =ᶠ[𝓝[≠] z] F (p+v))
    (k:ℤ) (p:ι) (z:ℂ) :
    (fun w => F p (w+(k:ℂ)*c)) =ᶠ[𝓝[≠] z] F (p+k • v):=by
  induction k using Int.induction_on generalizing p z with
  | zero => simp
  | succ i hi =>
    have hs:=eventuallyEq_comp_add_const_nhdsNE (c:=(i:ℂ)*c)
      (h p (z+(i:ℂ)*c))
    have ht:=hs.trans (hi (p+v) z)
    simpa [add_mul,add_zsmul,add_assoc,add_left_comm,add_comm] using ht
  | pred i hi =>
    have hs:=eventuallyEq_comp_add_const_nhdsNE (c:=(-((i:ℂ)*c)))
      (eventuallyEq_add_neg_of_add F c v h p (z - (i:ℂ)*c))
    have hi':(fun w => F (p - v) (w - (i:ℂ)*c)) =ᶠ[𝓝[≠] z]
        F (p - v+(-(i:ℤ)) • v):=by
      simpa only [Int.cast_neg,Int.cast_natCast,neg_mul,sub_eq_add_neg] using hi (p - v) z
    have ht:=hs.trans hi'
    simpa [sub_eq_add_neg,add_mul,add_zsmul,add_assoc,add_left_comm,add_comm]
      using ht
theorem eventually_exp_affine_ne_nhdsNE (A B c z:ℂ) (hA:A ≠ 0) :
    ∀ᶠ ζ in 𝓝[≠] z,Complex.exp (A*ζ+B) ≠ c:=by
  have hlin:HasDerivAt (fun ζ:ℂ => A*ζ+B) A z:=by
    simpa using ((hasDerivAt_id z).const_mul A).add_const B
  have hexp:HasDerivAt (fun ζ:ℂ => Complex.exp (A*ζ+B))
      (Complex.exp (A*z+B)*A) z:=by
    simpa only [Function.comp_def] using (Complex.hasDerivAt_exp (A*z+B)).comp z hlin
  exact hexp.eventually_ne (mul_ne_zero (Complex.exp_ne_zero _) hA)
theorem eventually_exp_two_pi_I_affine_ne_one_nhdsNE (A B z:ℂ) (hA:A ≠ 0) :
    ∀ᶠ ζ in 𝓝[≠] z,Complex.exp (2*Real.pi*I*(A*ζ+B)) ≠ 1:=by
  have hC:(2*Real.pi*I:ℂ) ≠ 0:=by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
  simpa only [mul_add,mul_assoc] using
    (eventually_exp_affine_ne_nhdsNE ((2*Real.pi*I)*A)
      ((2*Real.pi*I)*B) 1 z (mul_ne_zero hC hA))
end SIC
end
end
section -- SICs.Analysis.RectangleResidues
noncomputable section
open Complex Filter Set MeasureTheory
open scoped Interval Topology Real
namespace SIC
public def rectBoundaryIntegral (f:ℂ -> ℂ) (z w:ℂ):ℂ :=
  (∫ x:ℝ in z.re..w.re,f (x+z.im*I)) -
    (∫ x:ℝ in z.re..w.re,f (x+w.im*I)) +
    I • (∫ y:ℝ in z.im..w.im,f (w.re+y*I)) -
    I • (∫ y:ℝ in z.im..w.im,f (z.re+y*I))
private lemma horizontal_log_integral (a b:ℝ) (c:ℂ)
    (h:∀ x ∈ Set.uIcc a b,(x:ℂ)+c ∈ Complex.slitPlane) :
    (∫ x:ℝ in a..b,((x:ℂ)+c)⁻¹) =
      Complex.log ((b:ℂ)+c) - Complex.log ((a:ℂ)+c):=by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    convert (postTransparency:=.default) (((Complex.hasDerivAt_log (h x hx)).comp (x:ℂ)
      ((hasDerivAt_id (x:ℂ)).add_const c)).comp_ofReal) using 1 <;> simp
  · apply ContinuousOn.intervalIntegrable
    exact ((Complex.continuous_ofReal.continuousOn.add continuousOn_const).inv₀
      (fun x hx => Complex.slitPlane_ne_zero (h x hx)))
private lemma vertical_log_integral (a b:ℝ) (c:ℂ)
    (h:∀ y ∈ Set.uIcc a b,(y:ℂ)*I+c ∈ Complex.slitPlane) :
    I • (∫ y:ℝ in a..b,((y:ℂ)*I+c)⁻¹) =
      Complex.log ((b:ℂ)*I+c) - Complex.log ((a:ℂ)*I+c):=by
  rw [<- intervalIntegral.integral_smul]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro y hy
    have hd:=((Complex.hasDerivAt_log (h y hy)).comp (y:ℂ)
      (((hasDerivAt_id (y:ℂ)).mul_const I).add_const c)).comp_ofReal
    exact hd.congr_deriv (by rw [smul_eq_mul];simp only [mul_one,one_mul];ring)
  · exact (Complex.continuous_ofReal.continuousOn.mul continuousOn_const |>.add
      continuousOn_const |>.inv₀ (fun y hy => Complex.slitPlane_ne_zero (h y hy))
      |>.const_smul I).intervalIntegrable
private lemma vertical_neg_log_integral (a b:ℝ) (c:ℂ)
    (h:∀ y ∈ Set.uIcc a b,c - (y:ℂ)*I ∈ Complex.slitPlane) :
    I • (∫ y:ℝ in a..b,((y:ℂ)*I - c)⁻¹) =
      Complex.log (c - (b:ℂ)*I) - Complex.log (c - (a:ℂ)*I):=by
  rw [<- intervalIntegral.integral_smul]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro y hy
    have hd:=((Complex.hasDerivAt_log (h y hy)).comp (y:ℂ)
      (((hasDerivAt_id (y:ℂ)).mul_const I).const_sub c)).comp_ofReal
    exact hd.congr_deriv (by rw [smul_eq_mul];simp only [mul_one,one_mul,mul_neg];rw [show (c - (y:ℂ)*I)=-((y:ℂ)*I - c) by ring,inv_neg];ring)
  · have hn:∀ y ∈ uIcc a b,(y:ℂ)*I - c ≠ 0:=by
      intro y hy h0
      apply Complex.slitPlane_ne_zero (h y hy)
      rw [show c - (y:ℂ)*I=-((y:ℂ)*I - c) by ring,h0,neg_zero]
    exact ((Complex.continuous_ofReal.continuousOn.mul continuousOn_const |>.sub
      continuousOn_const |>.inv₀ hn).const_smul I).intervalIntegrable
private lemma bottom_integral (z w s:ℂ) (h₃:z.im < s.im) :
    (∫ x:ℝ in z.re..w.re,((x:ℂ)+z.im*I - s)⁻¹) =
      log ((w.re:ℂ)+z.im*I - s) -
        log ((z.re:ℂ)+z.im*I - s):=by
  have h:∀ x ∈ uIcc z.re w.re,(x:ℂ)+(z.im*I - s) ∈ slitPlane:=by
    intro x hx
    apply Complex.mem_slitPlane_iff.mpr
    right
    simp only [add_im,sub_im,ofReal_im,mul_I_im,ofReal_re]
    linarith
  simpa only [sub_eq_add_neg,add_assoc] using
    horizontal_log_integral z.re w.re (z.im*I - s) h
private lemma top_integral (z w s:ℂ) (h₄:s.im < w.im) :
    (∫ x:ℝ in z.re..w.re,((x:ℂ)+w.im*I - s)⁻¹) =
      log ((w.re:ℂ)+w.im*I - s) -
        log ((z.re:ℂ)+w.im*I - s):=by
  have h:∀ x ∈ uIcc z.re w.re,(x:ℂ)+(w.im*I - s) ∈ slitPlane:=by
    intro x hx
    apply Complex.mem_slitPlane_iff.mpr
    right
    simp only [add_im,sub_im,ofReal_im,mul_I_im,ofReal_re]
    linarith
  simpa only [sub_eq_add_neg,add_assoc] using
    horizontal_log_integral z.re w.re (w.im*I - s) h
private lemma right_integral (z w s:ℂ) (h₂:s.re < w.re) :
    I • (∫ y:ℝ in z.im..w.im,((w.re:ℂ)+y*I - s)⁻¹) =
      log ((w.re:ℂ)+w.im*I - s) -
        log ((w.re:ℂ)+z.im*I - s):=by
  have h:∀ y ∈ uIcc z.im w.im,(y:ℂ)*I+((w.re:ℂ) - s) ∈ slitPlane:=by
    intro y hy
    apply Complex.mem_slitPlane_iff.mpr
    left
    simp only [add_re,sub_re,ofReal_re,mul_I_re,ofReal_im]
    linarith
  simpa only [sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using
    vertical_log_integral z.im w.im ((w.re:ℂ) - s) h
private lemma left_integral (z w s:ℂ) (h₁:z.re < s.re) :
    I • (∫ y:ℝ in z.im..w.im,((z.re:ℂ)+y*I - s)⁻¹) =
      log (s - ((z.re:ℂ)+w.im*I)) -
        log (s - ((z.re:ℂ)+z.im*I)):=by
  have h:∀ y ∈ uIcc z.im w.im,(s - (z.re:ℂ)) - (y:ℂ)*I ∈ slitPlane:=by
    intro y hy
    apply Complex.mem_slitPlane_iff.mpr
    left
    simp only [sub_re,mul_I_re,ofReal_re,ofReal_im]
    linarith
  calc
    _=I • (∫ y:ℝ in z.im..w.im,((y:ℂ)*I - (s - (z.re:ℂ)))⁻¹):=by
      apply congrArg (fun q:ℝ -> ℂ => I • ∫ y in z.im..w.im,q y)
      funext y
      congr 1
      ring
    _=log ((s - (z.re:ℂ)) - (w.im:ℂ)*I) -
          log ((s - (z.re:ℂ)) - (z.im:ℂ)*I) :=
      vertical_neg_log_integral z.im w.im (s - (z.re:ℂ)) h
    _=_:=by
      congr 1 <;> congr 1 <;> ring
private lemma log_sub_log_neg_of_im_pos (a:ℂ) (h:0 < a.im) :
    log a - log (-a)=π*I:=by
  apply Complex.ext
  · simp [Complex.log_re]
  · simp [Complex.log_im,Complex.arg_neg_eq_arg_sub_pi_of_im_pos h]
private lemma log_neg_sub_log_of_im_neg (b:ℂ) (h:b.im < 0) :
    log (-b) - log b=π*I:=by
  simpa using log_sub_log_neg_of_im_pos (-b) (by simpa using h)
theorem integral_boundary_rect_inv_sub (z w s:ℂ) (h₁:z.re < s.re) (h₂:s.re < w.re)
    (h₃:z.im < s.im) (h₄:s.im < w.im) :
    (∫ x:ℝ in z.re..w.re,((x:ℂ)+z.im*I - s)⁻¹) -
        (∫ x:ℝ in z.re..w.re,((x:ℂ)+w.im*I - s)⁻¹) +
        I • (∫ y:ℝ in z.im..w.im,((w.re:ℂ)+y*I - s)⁻¹) -
        I • (∫ y:ℝ in z.im..w.im,((z.re:ℂ)+y*I - s)⁻¹) =
      2*π*I:=by
  let a:ℂ:=(z.re:ℂ)+w.im*I - s
  let b:ℂ:=(z.re:ℂ)+z.im*I - s
  have ha:0 < a.im:=by dsimp [a];simp only [mul_I_im,ofReal_re];linarith
  have hb:b.im < 0:=by dsimp [b];simp only [mul_I_im,ofReal_re];linarith
  rw [bottom_integral z w s h₃,top_integral z w s h₄,
    right_integral z w s h₂,left_integral z w s h₁]
  have hna:s - ((z.re:ℂ)+w.im*I)=-a:=by dsimp [a];ring
  have hnb:s - ((z.re:ℂ)+z.im*I)=-b:=by dsimp [b];ring
  rw [hna,hnb]
  have hlog₁:=log_sub_log_neg_of_im_pos a ha
  have hlog₂:=log_neg_sub_log_of_im_neg b hb
  calc
    _=(log a - log (-a))+(log (-b) - log b):=by dsimp [a,b];ring
    _=2*π*I:=by rw [hlog₁,hlog₂];ring
private lemma eventually_not_mem_finset_punctured (S:Finset ℂ) (s:ℂ) :
    ∀ᶠ ζ in 𝓝[≠] s,ζ ∉ S:=by
  have h₁:(S.erase s:Set ℂ)ᶜ ∈ 𝓝 s :=
    (S.erase s).isClosed.isOpen_compl.mem_nhds (by simp)
  have h₂:{s}ᶜ ∈ 𝓝[≠] s:=self_mem_nhdsWithin
  have h₁e:∀ᶠ ζ in 𝓝 s,ζ ∉ S.erase s:=h₁
  filter_upwards [h₁e.filter_mono nhdsWithin_le_nhds,h₂] with ζ hζ₁ hζ₂
  simp only [mem_compl_iff,mem_singleton_iff] at hζ₂
  exact fun h => hζ₁ (Finset.mem_erase.mpr ⟨hζ₂,h⟩)
private lemma principal_sum_differentiableAt (S:Finset ℂ) (R:ℂ -> ℂ)
    {ζ:ℂ} (hζ:ζ ∉ S) :
    DifferentiableAt ℂ (fun u => ∑ s ∈ S,R s*(u - s)⁻¹) ζ:=by
  apply DifferentiableAt.fun_sum
  intro s hs
  have hne:ζ ≠ s:=by intro he;exact hζ (he ▸ hs)
  exact (differentiableAt_const _).mul
    ((differentiableAt_id.sub_const s).inv (sub_ne_zero.mpr hne))
private lemma principal_product_tendsto (S:Finset ℂ) (R:ℂ -> ℂ)
    (s:ℂ) (hs:s ∈ S) :
    Tendsto (fun ζ => (ζ - s)*∑ t ∈ S,R t*(ζ - t)⁻¹)
      (𝓝[≠] s) (𝓝 (R s)):=by
  have hrest:ContinuousAt (fun ζ:ℂ => ∑ t ∈ S.erase s,R t*(ζ - t)⁻¹) s :=
    (principal_sum_differentiableAt (S.erase s) R (by simp)).continuousAt
  have hzero:Tendsto (fun ζ:ℂ => (ζ - s)*∑ t ∈ S.erase s,
      R t*(ζ - t)⁻¹) (𝓝[≠] s) (𝓝 0):=by
    have hc:ContinuousAt (fun ζ:ℂ => (ζ - s)*∑ t ∈ S.erase s,
        R t*(ζ - t)⁻¹) s:=(continuousAt_id.sub_const s).mul hrest
    simpa using hc.mono_left nhdsWithin_le_nhds
  have heq:(fun ζ:ℂ => (ζ - s)*∑ t ∈ S,R t*(ζ - t)⁻¹) =ᶠ[𝓝[≠] s]
      (fun ζ => R s+(ζ - s)*∑ t ∈ S.erase s,R t*(ζ - t)⁻¹):=by
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    rw [<- Finset.add_sum_erase S (fun t => R t*(ζ - t)⁻¹) hs]
    have hn:ζ - s ≠ 0:=sub_ne_zero.mpr hζ
    field_simp [hn]
  exact Filter.Tendsto.congr' heq.symm (by simpa using tendsto_const_nhds.add hzero)
private def residueRemainder (f:ℂ -> ℂ) (S:Finset ℂ) (R:ℂ -> ℂ):ℂ -> ℂ :=
  fun ζ => f ζ - ∑ t ∈ S,R t*(ζ - t)⁻¹
private lemma remainder_product_tendsto (f:ℂ -> ℂ) (S:Finset ℂ) (R:ℂ -> ℂ)
    (s:ℂ) (hs:s ∈ S) (hR:Tendsto (fun ζ => (ζ - s)*f ζ) (𝓝[≠] s) (𝓝 (R s))) :
    Tendsto (fun ζ => (ζ - s)*residueRemainder f S R ζ) (𝓝[≠] s) (𝓝 0):=by
  convert (postTransparency:=.default) hR.sub (principal_product_tendsto S R s hs) using 1
  · funext ζ
    dsimp [residueRemainder]
    ring
  · simp
private lemma remainder_isLittleO (f:ℂ -> ℂ) (S:Finset ℂ) (R:ℂ -> ℂ)
    (s:ℂ) (hs:s ∈ S) (hR:Tendsto (fun ζ => (ζ - s)*f ζ) (𝓝[≠] s) (𝓝 (R s))) :
    (fun ζ => residueRemainder f S R ζ - residueRemainder f S R s) =o[𝓝[≠] s]
      fun ζ => (ζ - s)⁻¹:=by
  have hprod:=remainder_product_tendsto f S R s hs hR
  have hconst:Tendsto (fun ζ:ℂ => (ζ - s)*residueRemainder f S R s)
      (𝓝[≠] s) (𝓝 0):=by
    have hc:ContinuousAt (fun ζ:ℂ => (ζ - s)*residueRemainder f S R s) s :=
      (continuousAt_id.sub_const s).mul continuousAt_const
    simpa using hc.mono_left nhdsWithin_le_nhds
  have hdiff:Tendsto (fun ζ => (residueRemainder f S R ζ - residueRemainder f S R s)*(ζ - s))
      (𝓝[≠] s) (𝓝 0):=by
    convert (postTransparency:=.default) hprod.sub hconst using 1
    · funext ζ
      ring
    · simp
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [self_mem_nhdsWithin] with ζ hζ hz
    exact False.elim ((inv_ne_zero (sub_ne_zero.mpr hζ)) hz)
  · simpa only [div_eq_mul_inv,inv_inv,mul_comm] using hdiff
private lemma remainder_differentiableAt (f:ℂ -> ℂ) (z w:ℂ) (S:Finset ℂ)
    (R:ℂ -> ℂ) (hf:DifferentiableOn ℂ f
      ([[z.re,w.re]] ×ℂ [[z.im,w.im]] \ (S:Set ℂ)))
    {ζ:ℂ} (hζ:ζ ∈ Ioo (min z.re w.re) (max z.re w.re) ×ℂ
      Ioo (min z.im w.im) (max z.im w.im) \ (S:Set ℂ)) :
    DifferentiableAt ℂ (residueRemainder f S R) ζ:=by
  have hOpen:Ioo (min z.re w.re) (max z.re w.re) ×ℂ
      Ioo (min z.im w.im) (max z.im w.im) ∈ 𝓝 ζ :=
    (isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hζ.1
  have hClosed:[[z.re,w.re]] ×ℂ [[z.im,w.im]] ∈ 𝓝 ζ :=
    Filter.mem_of_superset hOpen
      (inter_subset_inter (preimage_mono Ioo_subset_Icc_self) (preimage_mono Ioo_subset_Icc_self))
  have hComp:(S:Set ℂ)ᶜ ∈ 𝓝 ζ:=S.isClosed.isOpen_compl.mem_nhds hζ.2
  exact (hf.differentiableAt (inter_mem hClosed hComp)).sub
    (principal_sum_differentiableAt S R hζ.2)
private def residueExtension (f:ℂ -> ℂ) (S:Finset ℂ) (R:ℂ -> ℂ):ℂ -> ℂ :=
  fun ζ => if ζ ∈ S then limUnder (𝓝[≠] ζ) (residueRemainder f S R)
    else residueRemainder f S R ζ
private lemma remainder_punctured_differentiable (f:ℂ -> ℂ) (z w:ℂ)
    (S:Finset ℂ) (R:ℂ -> ℂ) (hf:DifferentiableOn ℂ f
      ([[z.re,w.re]] ×ℂ [[z.im,w.im]] \ (S:Set ℂ)))
    (s:ℂ) (hs:s ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im) :
    ∀ᶠ ζ in 𝓝[≠] s,DifferentiableAt ℂ (residueRemainder f S R) ζ:=by
  have hr:z.re < w.re:=lt_trans hs.1.1 hs.1.2
  have hi:z.im < w.im:=lt_trans hs.2.1 hs.2.2
  have hs':s ∈ Ioo (min z.re w.re) (max z.re w.re) ×ℂ
      Ioo (min z.im w.im) (max z.im w.im):=by
    simpa [min_eq_left hr.le,max_eq_right hr.le,
      min_eq_left hi.le,max_eq_right hi.le] using hs
  have hopen:Ioo (min z.re w.re) (max z.re w.re) ×ℂ
      Ioo (min z.im w.im) (max z.im w.im) ∈ 𝓝 s :=
    (isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hs'
  have hopen_e:∀ᶠ ζ in 𝓝 s,ζ ∈ Ioo (min z.re w.re) (max z.re w.re) ×ℂ
      Ioo (min z.im w.im) (max z.im w.im):=hopen
  filter_upwards [hopen_e.filter_mono nhdsWithin_le_nhds,
    eventually_not_mem_finset_punctured S s] with ζ hζ hnot
  exact remainder_differentiableAt f z w S R hf ⟨hζ,hnot⟩
private lemma extension_continuousAt_pole (f:ℂ -> ℂ) (z w:ℂ)
    (S:Finset ℂ) (R:ℂ -> ℂ) (hf:DifferentiableOn ℂ f
      ([[z.re,w.re]] ×ℂ [[z.im,w.im]] \ (S:Set ℂ)))
    (s:ℂ) (hs:s ∈ S) (hsopen:s ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im)
    (hR:Tendsto (fun ζ => (ζ - s)*f ζ) (𝓝[≠] s) (𝓝 (R s))) :
    ContinuousAt (residueExtension f S R) s:=by
  have hlim:=Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_isLittleO
    (remainder_punctured_differentiable f z w S R hf s hsopen)
    (remainder_isLittleO f S R s hs hR)
  have hupdate:ContinuousAt (Function.update (residueRemainder f S R) s
      (limUnder (𝓝[≠] s) (residueRemainder f S R))) s :=
    continuousAt_update_same.mpr hlim
  apply hupdate.congr_of_eventuallyEq
  have hnear:(S.erase s:Set ℂ)ᶜ ∈ 𝓝 s :=
    (S.erase s).isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [hnear] with ζ hζ
  by_cases hEq:ζ=s
  · subst ζ
    simp [residueExtension,hs]
  · have hn:ζ ∉ S:=by
      intro hz
      exact hζ (Finset.mem_erase.mpr ⟨hEq,hz⟩)
    simp [residueExtension,hn,hEq]
private lemma extension_continuousOn (f:ℂ -> ℂ) (z w:ℂ)
    (S:Finset ℂ) (R:ℂ -> ℂ)
    (hS:∀ s ∈ S,s ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im)
    (hf:DifferentiableOn ℂ f ([[z.re,w.re]] ×ℂ [[z.im,w.im]] \ (S:Set ℂ)))
    (hR:∀ s ∈ S,Tendsto (fun ζ => (ζ - s)*f ζ) (𝓝[≠] s) (𝓝 (R s))) :
    ContinuousOn (residueExtension f S R) ([[z.re,w.re]] ×ℂ [[z.im,w.im]]):=by
  intro ζ hζ
  by_cases hp:ζ ∈ S
  · exact (extension_continuousAt_pole f z w S R hf ζ hp (hS ζ hp) (hR ζ hp)).continuousWithinAt
  · have hcomp:(S:Set ℂ)ᶜ ∈ 𝓝 ζ:=S.isClosed.isOpen_compl.mem_nhds hp
    have hcomp_e:∀ᶠ u in 𝓝 ζ,u ∉ S:=hcomp
    have hcomp_within:(S:Set ℂ)ᶜ ∈ 𝓝[([[z.re,w.re]] ×ℂ [[z.im,w.im]])] ζ :=
      hcomp_e.filter_mono nhdsWithin_le_nhds
    have hfilter:𝓝[([[z.re,w.re]] ×ℂ [[z.im,w.im]]) \ (S:Set ℂ)] ζ =
        𝓝[([[z.re,w.re]] ×ℂ [[z.im,w.im]])] ζ:=by
      simpa only [sdiff_eq] using nhdsWithin_inter_of_mem' hcomp_within
    have hg:ContinuousWithinAt (residueRemainder f S R)
        ([[z.re,w.re]] ×ℂ [[z.im,w.im]]) ζ:=by
      change Tendsto (residueRemainder f S R)
        (𝓝[([[z.re,w.re]] ×ℂ [[z.im,w.im]])] ζ)
        (𝓝 (residueRemainder f S R ζ))
      rw [<- hfilter]
      exact (hf.continuousOn ζ ⟨hζ,hp⟩).sub
        (principal_sum_differentiableAt S R hp).continuousAt.continuousWithinAt
    apply hg.congr_of_eventuallyEq_of_mem _ hζ
    filter_upwards [hcomp_within] with u hu
    have hun:u ∉ S:=hu
    simp [residueExtension,hun]
private lemma extension_differentiableAt (f:ℂ -> ℂ) (z w:ℂ)
    (S:Finset ℂ) (R:ℂ -> ℂ) (hf:DifferentiableOn ℂ f
      ([[z.re,w.re]] ×ℂ [[z.im,w.im]] \ (S:Set ℂ)))
    {ζ:ℂ} (hζ:ζ ∈ Ioo (min z.re w.re) (max z.re w.re) ×ℂ
      Ioo (min z.im w.im) (max z.im w.im) \ (S:Set ℂ)) :
    DifferentiableAt ℂ (residueExtension f S R) ζ:=by
  apply (remainder_differentiableAt f z w S R hf hζ).congr_of_eventuallyEq
  have hcomp:(S:Set ℂ)ᶜ ∈ 𝓝 ζ:=S.isClosed.isOpen_compl.mem_nhds hζ.2
  filter_upwards [hcomp] with u hu
  have hun:u ∉ S:=hu
  simp [residueExtension,hun]
private lemma horizontal_integrable (f:ℂ -> ℂ) (z w:ℂ) (S:Finset ℂ)
    (y:ℝ) (hy:y ∈ uIcc z.im w.im) (hno:∀ s ∈ S,s.im ≠ y)
    (hc:ContinuousOn f ([[z.re,w.re]] ×ℂ [[z.im,w.im]] \ (S:Set ℂ))) :
    IntervalIntegrable (fun x:ℝ => f ((x:ℂ)+y*I)) volume z.re w.re:=by
  apply ContinuousOn.intervalIntegrable
  apply hc.comp
  · exact (Complex.continuous_ofReal.add continuous_const).continuousOn
  · intro x hx
    constructor
    · simpa only [mem_reProdIm,add_re,add_im,ofReal_re,ofReal_im,
        mul_I_re,mul_I_im,zero_add,add_zero,neg_zero] using And.intro hx hy
    · intro hmem
      exact (hno _ hmem) (by simp)
private lemma vertical_integrable (f:ℂ -> ℂ) (z w:ℂ) (S:Finset ℂ)
    (x:ℝ) (hx:x ∈ uIcc z.re w.re) (hno:∀ s ∈ S,s.re ≠ x)
    (hc:ContinuousOn f ([[z.re,w.re]] ×ℂ [[z.im,w.im]] \ (S:Set ℂ))) :
    IntervalIntegrable (fun y:ℝ => f ((x:ℂ)+y*I)) volume z.im w.im:=by
  apply ContinuousOn.intervalIntegrable
  apply hc.comp
  · exact (Complex.continuous_ofReal.mul continuous_const |>.const_add _).continuousOn
  · intro y hy
    constructor
    · simpa only [mem_reProdIm,add_re,add_im,ofReal_re,ofReal_im,
        mul_I_re,mul_I_im,zero_add,add_zero,neg_zero] using And.intro hx hy
    · intro hmem
      exact (hno _ hmem) (by simp)
private lemma boundary_side_integrable (f:ℂ -> ℂ) (z w:ℂ) (S:Finset ℂ)
    (hS:∀ s ∈ S,s ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im)
    (hc:ContinuousOn f ([[z.re,w.re]] ×ℂ [[z.im,w.im]] \ (S:Set ℂ))) :
    IntervalIntegrable (fun x:ℝ => f ((x:ℂ)+z.im*I)) volume z.re w.re /\
    IntervalIntegrable (fun x:ℝ => f ((x:ℂ)+w.im*I)) volume z.re w.re /\
    IntervalIntegrable (fun y:ℝ => f ((w.re:ℂ)+y*I)) volume z.im w.im /\
    IntervalIntegrable (fun y:ℝ => f ((z.re:ℂ)+y*I)) volume z.im w.im:=by
  have hb:∀ s ∈ S,s.im ≠ z.im:=fun s hs => ne_of_gt (hS s hs).2.1
  have ht:∀ s ∈ S,s.im ≠ w.im:=fun s hs => ne_of_lt (hS s hs).2.2
  have hr:∀ s ∈ S,s.re ≠ w.re:=fun s hs => ne_of_lt (hS s hs).1.2
  have hl:∀ s ∈ S,s.re ≠ z.re:=fun s hs => ne_of_gt (hS s hs).1.1
  exact ⟨horizontal_integrable f z w S z.im left_mem_uIcc hb hc,
    horizontal_integrable f z w S w.im right_mem_uIcc ht hc,
    vertical_integrable f z w S w.re right_mem_uIcc hr hc,
    vertical_integrable f z w S z.re left_mem_uIcc hl hc⟩
private def rectSideIntegrable (z w:ℂ) (f:ℂ -> ℂ):Prop :=
  IntervalIntegrable (fun x:ℝ => f ((x:ℂ)+z.im*I)) volume z.re w.re /\
  IntervalIntegrable (fun x:ℝ => f ((x:ℂ)+w.im*I)) volume z.re w.re /\
  IntervalIntegrable (fun y:ℝ => f ((w.re:ℂ)+y*I)) volume z.im w.im /\
  IntervalIntegrable (fun y:ℝ => f ((z.re:ℂ)+y*I)) volume z.im w.im
private lemma rectBoundaryIntegral_sub (z w:ℂ) (f g:ℂ -> ℂ)
    (hf:rectSideIntegrable z w f) (hg:rectSideIntegrable z w g) :
    rectBoundaryIntegral (fun ζ => f ζ - g ζ) z w =
      rectBoundaryIntegral f z w - rectBoundaryIntegral g z w:=by
  rcases hf with ⟨hf₁,hf₂,hf₃,hf₄⟩
  rcases hg with ⟨hg₁,hg₂,hg₃,hg₄⟩
  unfold rectBoundaryIntegral
  simp only [intervalIntegral.integral_sub hf₁ hg₁,intervalIntegral.integral_sub hf₂ hg₂,
    intervalIntegral.integral_sub hf₃ hg₃,intervalIntegral.integral_sub hf₄ hg₄,smul_sub]
  abel
private lemma rectBoundaryIntegral_finsetSum (z w:ℂ) (S:Finset ℂ) (F:ℂ -> ℂ -> ℂ)
    (h:∀ s ∈ S,rectSideIntegrable z w (F s)) :
    rectBoundaryIntegral (fun ζ => ∑ s ∈ S,F s ζ) z w =
      ∑ s ∈ S,rectBoundaryIntegral (F s) z w:=by
  have h₁:∀ s ∈ S,IntervalIntegrable (fun x:ℝ => F s (x+z.im*I)) volume z.re w.re :=
    fun s hs => (h s hs).1
  have h₂:∀ s ∈ S,IntervalIntegrable (fun x:ℝ => F s (x+w.im*I)) volume z.re w.re :=
    fun s hs => (h s hs).2.1
  have h₃:∀ s ∈ S,IntervalIntegrable (fun y:ℝ => F s (w.re+y*I)) volume z.im w.im :=
    fun s hs => (h s hs).2.2.1
  have h₄:∀ s ∈ S,IntervalIntegrable (fun y:ℝ => F s (z.re+y*I)) volume z.im w.im :=
    fun s hs => (h s hs).2.2.2
  unfold rectBoundaryIntegral
  simp only [intervalIntegral.integral_finsetSum h₁,intervalIntegral.integral_finsetSum h₂,
    intervalIntegral.integral_finsetSum h₃,intervalIntegral.integral_finsetSum h₄,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.smul_sum]
private lemma rectBoundaryIntegral_principal_term (z w s R:ℂ)
    (h₁:z.re < s.re) (h₂:s.re < w.re)
    (h₃:z.im < s.im) (h₄:s.im < w.im) :
    rectBoundaryIntegral (fun ζ => R*(ζ - s)⁻¹) z w=R*(2*π*I):=by
  have h:=integral_boundary_rect_inv_sub z w s h₁ h₂ h₃ h₄
  unfold rectBoundaryIntegral
  simp only [intervalIntegral.integral_const_mul,smul_eq_mul]
  calc
    _=R*((∫ x:ℝ in z.re..w.re,((x:ℂ)+z.im*I - s)⁻¹) -
        (∫ x:ℝ in z.re..w.re,((x:ℂ)+w.im*I - s)⁻¹) +
        I*(∫ y:ℝ in z.im..w.im,((w.re:ℂ)+y*I - s)⁻¹) -
        I*(∫ y:ℝ in z.im..w.im,((z.re:ℂ)+y*I - s)⁻¹)):=by ring
    _=_:=by simp only [smul_eq_mul] at h;rw [h]
private lemma principal_term_continuousOn (z w:ℂ) (S:Finset ℂ)
    (R:ℂ -> ℂ) (s:ℂ) (hs:s ∈ S) :
    ContinuousOn (fun ζ => R s*(ζ - s)⁻¹)
      ([[z.re,w.re]] ×ℂ [[z.im,w.im]] \ (S:Set ℂ)):=by
  intro ζ hζ
  have hne:ζ ≠ s:=by intro he;exact hζ.2 (he ▸ hs)
  exact (continuousAt_const.mul
    ((continuousAt_id.sub_const s).inv₀ (sub_ne_zero.mpr hne))).continuousWithinAt
private lemma rectBoundaryIntegral_principal_sum (z w:ℂ) (S:Finset ℂ) (R:ℂ -> ℂ)
    (hS:∀ s ∈ S,s ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im) :
    rectBoundaryIntegral (fun ζ => ∑ s ∈ S,R s*(ζ - s)⁻¹) z w =
      2*π*I*∑ s ∈ S,R s:=by
  have hterm:∀ s ∈ S,rectSideIntegrable z w (fun ζ => R s*(ζ - s)⁻¹):=by
    intro s hs
    exact boundary_side_integrable (fun ζ => R s*(ζ - s)⁻¹) z w S hS
      (principal_term_continuousOn z w S R s hs)
  calc
    _=∑ s ∈ S,rectBoundaryIntegral (fun ζ => R s*(ζ - s)⁻¹) z w :=
      rectBoundaryIntegral_finsetSum z w S (fun s ζ => R s*(ζ - s)⁻¹) hterm
    _=∑ s ∈ S,R s*(2*π*I):=by
      apply Finset.sum_congr rfl
      intro s hs
      exact rectBoundaryIntegral_principal_term z w s (R s)
        (hS s hs).1.1 (hS s hs).1.2 (hS s hs).2.1 (hS s hs).2.2
    _=_:=by rw [<- Finset.sum_mul];ring
private lemma boundary_avoids_poles (z w:ℂ) (S:Finset ℂ)
    (hS:∀ s ∈ S,s ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im) :
    (∀ x:ℝ,(x:ℂ)+z.im*I ∉ S) /\
    (∀ x:ℝ,(x:ℂ)+w.im*I ∉ S) /\
    (∀ y:ℝ,(w.re:ℂ)+y*I ∉ S) /\
    (∀ y:ℝ,(z.re:ℂ)+y*I ∉ S):=by
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    have h:=(hS _ hx).2.1
    simp only [add_im,ofReal_im,mul_I_im,ofReal_re,zero_add] at h
    exact (lt_irrefl _) h
  · intro x hx
    have h:=(hS _ hx).2.2
    simp only [add_im,ofReal_im,mul_I_im,ofReal_re,zero_add] at h
    exact (lt_irrefl _) h
  · intro y hy
    have h:=(hS _ hy).1.2
    simp only [add_re,ofReal_re,mul_I_re,ofReal_im,add_zero,neg_zero] at h
    exact (lt_irrefl _) h
  · intro y hy
    have h:=(hS _ hy).1.1
    simp only [add_re,ofReal_re,mul_I_re,ofReal_im,add_zero,neg_zero] at h
    exact (lt_irrefl _) h
private lemma rectBoundaryIntegral_extension_eq_remainder (f:ℂ -> ℂ) (z w:ℂ)
    (S:Finset ℂ) (R:ℂ -> ℂ)
    (hS:∀ s ∈ S,s ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im) :
    rectBoundaryIntegral (residueExtension f S R) z w =
      rectBoundaryIntegral (residueRemainder f S R) z w:=by
  obtain ⟨hb,ht,hr,hl⟩:=boundary_avoids_poles z w S hS
  unfold rectBoundaryIntegral
  simp only [residueExtension,hb,ht,hr,hl,ite_false]
private lemma rectBoundaryIntegral_extension_zero (f:ℂ -> ℂ) (z w:ℂ)
    (S:Finset ℂ) (R:ℂ -> ℂ)
    (hS:∀ s ∈ S,s ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im)
    (hf:DifferentiableOn ℂ f ([[z.re,w.re]] ×ℂ [[z.im,w.im]] \ (S:Set ℂ)))
    (hR:∀ s ∈ S,Tendsto (fun ζ => (ζ - s)*f ζ) (𝓝[≠] s) (𝓝 (R s))) :
    rectBoundaryIntegral (residueExtension f S R) z w=0:=by
  exact Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    (residueExtension f S R) z w (S:Set ℂ) S.finite_toSet.countable
    (extension_continuousOn f z w S R hS hf hR)
    (fun ζ hζ => extension_differentiableAt f z w S R hf hζ)
theorem integral_boundary_rect_eq_sum_residues (f:ℂ -> ℂ) (z w:ℂ) (S:Finset ℂ)
    (R:ℂ -> ℂ) (hS:∀ s ∈ S,z.re < s.re /\ s.re < w.re /\ z.im < s.im /\ s.im < w.im)
    (hf:DifferentiableOn ℂ f ([[z.re,w.re]] ×ℂ [[z.im,w.im]] \ (S:Set ℂ)))
    (hR:∀ s ∈ S,Tendsto (fun ζ => (ζ - s)*f ζ) (𝓝[≠] s) (𝓝 (R s))) :
    (∫ x:ℝ in z.re..w.re,f (x+z.im*I)) - (∫ x:ℝ in z.re..w.re,f (x+w.im*I)) +
        I • (∫ y:ℝ in z.im..w.im,f (w.re+y*I)) -
        I • (∫ y:ℝ in z.im..w.im,f (z.re+y*I)) =
      2*π*I*∑ s ∈ S,R s:=by
  have hSopen:∀ s ∈ S,s ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im:=by
    intro s hs
    rcases hS s hs with ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
  have hPcont:ContinuousOn (fun ζ => ∑ s ∈ S,R s*(ζ - s)⁻¹)
      ([[z.re,w.re]] ×ℂ [[z.im,w.im]] \ (S:Set ℂ)) :=
    fun ζ hζ => (principal_sum_differentiableAt S R hζ.2).continuousAt.continuousWithinAt
  have hFint:rectSideIntegrable z w f :=
    boundary_side_integrable f z w S hSopen hf.continuousOn
  have hPint:rectSideIntegrable z w (fun ζ => ∑ s ∈ S,R s*(ζ - s)⁻¹) :=
    boundary_side_integrable _ z w S hSopen hPcont
  have hSub:rectBoundaryIntegral (residueRemainder f S R) z w=rectBoundaryIntegral f z w -
      rectBoundaryIntegral (fun ζ => ∑ s ∈ S,R s*(ζ - s)⁻¹) z w :=
    rectBoundaryIntegral_sub z w f _ hFint hPint
  have hZero:=rectBoundaryIntegral_extension_zero f z w S R hSopen hf hR
  have hEq:=rectBoundaryIntegral_extension_eq_remainder f z w S R hSopen
  have hBoundaryF:rectBoundaryIntegral f z w =
      rectBoundaryIntegral (fun ζ => ∑ s ∈ S,R s*(ζ - s)⁻¹) z w :=
    sub_eq_zero.mp (hSub ▸ (hEq ▸ hZero))
  exact hBoundaryF.trans (rectBoundaryIntegral_principal_sum z w S R hSopen)
private def removableExtension (f:ℂ -> ℂ) (E:Finset ℂ):ℂ -> ℂ :=
  fun ζ => if ζ ∈ E then limUnder (𝓝[≠] ζ) f else f ζ
private lemma removableExtension_eq_of_not_mem (f:ℂ -> ℂ) (E:Finset ℂ)
    {ζ:ℂ} (hζ:ζ ∉ E):removableExtension f E ζ=f ζ:=by
  simp [removableExtension,hζ]
private lemma removableExtension_eventuallyEq (f:ℂ -> ℂ) (E:Finset ℂ)
    {ζ:ℂ} (hζ:ζ ∉ E):removableExtension f E =ᶠ[𝓝 ζ] f:=by
  have hnear:(E:Set ℂ)ᶜ ∈ 𝓝 ζ:=E.isClosed.isOpen_compl.mem_nhds hζ
  filter_upwards [hnear] with u hu
  exact removableExtension_eq_of_not_mem f E hu
private lemma removableExtension_bounded_sub (f:ℂ -> ℂ) (e:ℂ)
    (hb:IsBoundedUnder (· <= ·) (𝓝[≠] e) fun ζ => ‖f ζ‖) :
    IsBoundedUnder (· <= ·) (𝓝[≠] e) fun ζ => ‖f ζ - f e‖:=by
  obtain ⟨B,hB⟩:=hb
  refine ⟨B+‖f e‖,?_⟩
  have hB':∀ᶠ ζ in 𝓝[≠] e,‖f ζ‖ ≤ B:=hB
  change ∀ᶠ ζ in 𝓝[≠] e,‖f ζ - f e‖ ≤ B+‖f e‖
  filter_upwards [hB'] with ζ hζ
  exact (norm_sub_le (f ζ) (f e)).trans (by gcongr)
private lemma removableExtension_continuousAt_mem (f:ℂ -> ℂ) (E:Finset ℂ)
    (e:ℂ) (he:e ∈ E)
    (hd:∀ᶠ ζ in 𝓝[≠] e,DifferentiableAt ℂ f ζ)
    (hb:IsBoundedUnder (· <= ·) (𝓝[≠] e) fun ζ => ‖f ζ‖) :
    ContinuousAt (removableExtension f E) e:=by
  have hlim:=Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under
    hd (removableExtension_bounded_sub f e hb)
  have hu:ContinuousAt (Function.update f e ((𝓝[≠] e).limUnder f)) e :=
    continuousAt_update_same.mpr hlim
  apply hu.congr_of_eventuallyEq
  have hnear:(E.erase e:Set ℂ)ᶜ ∈ 𝓝 e :=
    (E.erase e).isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [hnear] with ζ hζ
  by_cases hEq:ζ=e
  · subst ζ
    simp [removableExtension,he]
  · have hn:ζ ∉ E:=by
      intro hz
      exact hζ (Finset.mem_erase.mpr ⟨hEq,hz⟩)
    simp [removableExtension,hn,hEq]
private lemma removableExtension_differentiableAt_mem (f:ℂ -> ℂ) (E:Finset ℂ)
    (e:ℂ) (he:e ∈ E)
    (hd:∀ᶠ ζ in 𝓝[≠] e,DifferentiableAt ℂ f ζ)
    (hb:IsBoundedUnder (· <= ·) (𝓝[≠] e) fun ζ => ‖f ζ‖) :
    DifferentiableAt ℂ (removableExtension f E) e:=by
  have hdiff:∀ᶠ ζ in 𝓝[≠] e,DifferentiableAt ℂ (removableExtension f E) ζ:=by
    filter_upwards [hd,eventually_not_mem_finset_punctured E e] with ζ hζ hnot
    exact hζ.congr_of_eventuallyEq (removableExtension_eventuallyEq f E hnot)
  exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    hdiff (removableExtension_continuousAt_mem f E e he hd hb)).differentiableAt
private lemma removableExtension_differentiableWithinAt_off (f:ℂ -> ℂ)
    (A:Set ℂ) (S E:Finset ℂ) (hf:DifferentiableOn ℂ f (A \ ((S:Set ℂ) ∪ E)))
    {ζ:ℂ} (hζ:ζ ∈ A \ (S:Set ℂ)) (hnot:ζ ∉ E) :
    DifferentiableWithinAt ℂ (removableExtension f E) (A \ (S:Set ℂ)) ζ:=by
  have hnear:(E:Set ℂ)ᶜ ∈ 𝓝 ζ:=E.isClosed.isOpen_compl.mem_nhds hnot
  have hmem:ζ ∈ A \ ((S:Set ℂ) ∪ E):=⟨hζ.1,by simp [hζ.2,hnot]⟩
  have hfd:DifferentiableWithinAt ℂ f ((A \ (S:Set ℂ)) ∩ (E:Set ℂ)ᶜ) ζ:=by
    simpa only [sdiff_eq,compl_union,inter_assoc] using hf ζ hmem
  have hfd':DifferentiableWithinAt ℂ f (A \ (S:Set ℂ)) ζ :=
    (differentiableWithinAt_inter hnear).mp hfd
  exact hfd'.congr_of_eventuallyEq
    ((removableExtension_eventuallyEq f E hnot).filter_mono nhdsWithin_le_nhds)
    (removableExtension_eq_of_not_mem f E hnot)
private lemma removableExtension_differentiableOn (f:ℂ -> ℂ) (A:Set ℂ)
    (S E:Finset ℂ) (hf:DifferentiableOn ℂ f (A \ ((S:Set ℂ) ∪ E)))
    (hd:∀ e ∈ E,∀ᶠ ζ in 𝓝[≠] e,DifferentiableAt ℂ f ζ)
    (hb:∀ e ∈ E,IsBoundedUnder (· ≤ ·) (𝓝[≠] e) fun ζ => ‖f ζ‖) :
    DifferentiableOn ℂ (removableExtension f E) (A \ (S:Set ℂ)):=by
  intro ζ hζ
  by_cases he:ζ ∈ E
  · exact (removableExtension_differentiableAt_mem f E ζ he
      (hd ζ he) (hb ζ he)).differentiableWithinAt
  · exact removableExtension_differentiableWithinAt_off f A S E hf hζ he
private lemma intervalIntegral_congr_off_finset (f g:ℂ -> ℂ) (E:Finset ℂ)
    (φ:ℝ -> ℂ) (hφ:Function.Injective φ) (hfg:∀ ζ ∉ E,f ζ=g ζ) (a b:ℝ) :
    (∫ x:ℝ in a..b,f (φ x))=∫ x:ℝ in a..b,g (φ x):=by
  have hfinite:(φ ⁻¹' (E:Set ℂ)).Finite :=
    E.finite_toSet.preimage (fun _ _ _ _ h => hφ h)
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hfinite.countable.ae_notMem (volume:Measure ℝ)] with x hx _
  exact hfg (φ x) hx
private lemma rectBoundaryIntegral_removableExtension (f:ℂ -> ℂ) (z w:ℂ) (E:Finset ℂ) :
    rectBoundaryIntegral (removableExtension f E) z w=rectBoundaryIntegral f z w:=by
  have hH (c:ℂ):Function.Injective (fun x:ℝ => (x:ℂ)+c):=by
    intro x y h
    have h':=congrArg Complex.re h
    simpa using h'
  have hV (c:ℝ):Function.Injective (fun y:ℝ => (c:ℂ)+y*I):=by
    intro x y h
    have h':=congrArg Complex.im h
    simpa using h'
  have hfg:∀ ζ ∉ E,removableExtension f E ζ=f ζ :=
    fun _ hζ => removableExtension_eq_of_not_mem f E hζ
  unfold rectBoundaryIntegral
  rw [intervalIntegral_congr_off_finset _ _ E _ (hH _) hfg,
    intervalIntegral_congr_off_finset _ _ E _ (hH _) hfg,
    intervalIntegral_congr_off_finset _ _ E _ (hV _) hfg,
    intervalIntegral_congr_off_finset _ _ E _ (hV _) hfg]
theorem integral_boundary_rect_eq_sum_residues_of_bounded (f:ℂ -> ℂ) (z w:ℂ)
    (S E:Finset ℂ) (R:ℂ -> ℂ) (hSE:Disjoint S E)
    (hS:∀ s ∈ S,z.re < s.re /\ s.re < w.re /\ z.im < s.im /\ s.im < w.im)
    (hf:DifferentiableOn ℂ f ([[z.re,w.re]] ×ℂ [[z.im,w.im]] \ ((S:Set ℂ) ∪ E)))
    (hR:∀ s ∈ S,Tendsto (fun ζ => (ζ - s)*f ζ) (𝓝[≠] s) (𝓝 (R s)))
    (hEd:∀ e ∈ E,∀ᶠ ζ in 𝓝[≠] e,DifferentiableAt ℂ f ζ)
    (hEb:∀ e ∈ E,IsBoundedUnder (· ≤ ·) (𝓝[≠] e) fun ζ => ‖f ζ‖) :
    (∫ x:ℝ in z.re..w.re,f (x+z.im*I)) - (∫ x:ℝ in z.re..w.re,f (x+w.im*I)) +
        I • (∫ y:ℝ in z.im..w.im,f (w.re+y*I)) -
        I • (∫ y:ℝ in z.im..w.im,f (z.re+y*I)) =
      2*π*I*∑ s ∈ S,R s:=by
  let g:=removableExtension f E
  have hgdiff:DifferentiableOn ℂ g
      ([[z.re,w.re]] ×ℂ [[z.im,w.im]] \ (S:Set ℂ)) :=
    removableExtension_differentiableOn f _ S E hf hEd hEb
  have hgR:∀ s ∈ S,Tendsto (fun ζ => (ζ - s)*g ζ) (𝓝[≠] s) (𝓝 (R s)):=by
    intro s hs
    have hnot:s ∉ E:=(Finset.disjoint_left.mp hSE) hs
    have hnear:g =ᶠ[𝓝[≠] s] f :=
      (removableExtension_eventuallyEq f E hnot).filter_mono nhdsWithin_le_nhds
    have hprod:(fun ζ => (ζ - s)*g ζ) =ᶠ[𝓝[≠] s]
        (fun ζ => (ζ - s)*f ζ):=hnear.mono fun ζ hζ => by
      simpa only using congrArg (fun v:ℂ => (ζ - s)*v) hζ
    exact (hR s hs).congr' hprod.symm
  have hg:=integral_boundary_rect_eq_sum_residues g z w S R hS hgdiff hgR
  exact (rectBoundaryIntegral_removableExtension f z w E).symm.trans hg
theorem differentiableOn_rect_of_Icc (f:ℂ -> ℂ) (a b Y:ℝ) (S E:Finset ℂ)
    (hab:a <= b) (hY:0 <= Y)
    (h:DifferentiableOn ℂ f ((Icc a b ×ℂ Icc (-Y) Y) \ ((S:Set ℂ) ∪ E))) :
    DifferentiableOn ℂ f
      ((Set.uIcc ((a:ℂ)+(-Y)*I).re ((b:ℂ)+Y*I).re ×ℂ
        Set.uIcc ((a:ℂ)+(-Y)*I).im ((b:ℂ)+Y*I).im) \
          ((S:Set ℂ) ∪ E)):=by
  simpa [uIcc_of_le hab,uIcc_of_le (by linarith:-Y <= Y)] using h
theorem exists_finset_removable_of_meromorphic_bounded (f:ℂ -> ℂ) (A:Set ℂ)
    (hA:IsCompact A) (S:Finset ℂ) (hf:Meromorphic f)
    (hb:∀ z ∈ A,z ∉ S -> IsBoundedUnder (· ≤ ·) (𝓝[≠] z) (fun ζ => ‖f ζ‖)) :
    ∃ E:Finset ℂ,Disjoint S E /\
      DifferentiableOn ℂ f (A \ ((S:Set ℂ) ∪ E)) /\
      (∀ e ∈ E,∀ᶠ ζ in 𝓝[≠] e,DifferentiableAt ℂ f ζ) /\
      (∀ e ∈ E,IsBoundedUnder (· ≤ ·) (𝓝[≠] e) (fun ζ => ‖f ζ‖)):=by
  have hcod:{z | AnalyticAt ℂ f z} ∈ codiscreteWithin A :=
    MeromorphicOn.eventually_codiscreteWithin_analyticAt f (fun z _ => hf z)
  have hfin:(A \ {z | AnalyticAt ℂ f z}).Finite :=
    hA.finite_sdiff_of_mem_codiscreteWithin hcod
  let E:Finset ℂ:=hfin.toFinset \ S
  have hE (z:ℂ) (hz:z ∈ E):z ∈ A /\ z ∉ S:=by
    exact ⟨(hfin.mem_toFinset.mp (Finset.mem_sdiff.mp hz).1).1,
      (Finset.mem_sdiff.mp hz).2⟩
  refine ⟨E,Finset.disjoint_left.mpr (fun _ hs he => (hE _ he).2 hs),?_,?_,?_⟩
  · intro z hz
    have han:AnalyticAt ℂ f z:=by
      by_contra hn
      exact hz.2 (Or.inr (Finset.mem_sdiff.mpr
        ⟨hfin.mem_toFinset.mpr ⟨hz.1,hn⟩,fun hs => hz.2 (Or.inl hs)⟩))
    exact han.differentiableAt.differentiableWithinAt
  · intro e he
    filter_upwards [(hf e).eventually_analyticAt] with z hz
    exact hz.differentiableAt
  · intro e he
    exact hb e (hE e he).1 (hE e he).2
theorem integral_vertical_sub_eq_neg_residue_of_rectangle (f:ℂ -> ℂ) (a b:ℝ) (R:ℂ)
    (ha:Integrable (fun t:ℝ => f ((a:ℂ)+t*I)))
    (hb:Integrable (fun t:ℝ => f ((b:ℂ)+t*I)))
    (hbottom:Tendsto (fun Y:ℝ => ∫ t:ℝ in a..b,f ((t:ℂ)+(-Y)*I))
      atTop (𝓝 0))
    (htop:Tendsto (fun Y:ℝ => ∫ t:ℝ in a..b,f ((t:ℂ)+Y*I))
      atTop (𝓝 0))
    (hrect:∀ᶠ Y:ℝ in atTop,
      (∫ t:ℝ in a..b,f ((t:ℂ)+(-Y)*I)) -
        (∫ t:ℝ in a..b,f ((t:ℂ)+Y*I)) +
        I • (∫ t:ℝ in -Y..Y,f ((b:ℂ)+t*I)) -
        I • (∫ t:ℝ in -Y..Y,f ((a:ℂ)+t*I)) =
        2*Real.pi*I*R) :
    (∫ t:ℝ,f ((a:ℂ)+t*I)*I) -
      (∫ t:ℝ,f ((b:ℂ)+t*I)*I)=-(2*Real.pi*I)*R:=by
  have hright:=intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot tendsto_id
  have hleft:=intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot tendsto_id
  have hlim:=(hbottom.sub htop).add (hright.const_smul I) |>.sub (hleft.const_smul I)
  have heq:(0:ℂ) - 0+I • (∫ t:ℝ,f ((b:ℂ)+t*I)) -
      I • (∫ t:ℝ,f ((a:ℂ)+t*I))=2*Real.pi*I*R:=by
    apply tendsto_nhds_unique hlim
    exact (tendsto_const_nhds:Tendsto (fun _:ℝ => 2*Real.pi*I*R)
      atTop (𝓝 (2*Real.pi*I*R))).congr' (hrect.mono fun Y h => h.symm)
  simp only [integral_mul_const,smul_eq_mul] at heq ⊢
  linear_combination -heq
theorem tendsto_intervalIntegral_of_uniform_bound (f:ℝ -> ℝ -> ℂ) (a b:ℝ)
    (g:ℝ -> ℝ) (hg:Tendsto g atTop (𝓝 0))
    (hbound:∀ᶠ Y:ℝ in atTop,∀ t ∈ uIcc a b,‖f t Y‖ ≤ g Y) :
    Tendsto (fun Y => ∫ t:ℝ in a..b,f t Y) atTop (𝓝 0):=by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
    (hbound.mono (fun Y hY => intervalIntegral.norm_integral_le_of_norm_le_const
      (fun t ht => hY t (uIoc_subset_uIcc ht))))
  simpa using hg.mul_const |b - a|
theorem tendsto_intervalIntegral_sum_of_bounds {ι:Type*} [Fintype ι]
    (f:ι -> ℝ -> ℝ -> ℂ) (a b:ℝ)
    (h:∀ i:ι,∃ g:ℝ -> ℝ,Tendsto g atTop (𝓝 0) /\
      ∀ᶠ Y:ℝ in atTop,∀ t ∈ uIcc a b,‖f i t Y‖ ≤ g Y) :
    Tendsto (fun Y => ∫ t:ℝ in a..b,∑ i,f i t Y) atTop (𝓝 0):=by
  choose g hg hbound using h
  have hgSum:Tendsto (fun Y => ∑ i,g i Y) atTop (𝓝 0):=by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => hg i)
  apply tendsto_intervalIntegral_of_uniform_bound _ a b _ hgSum
  filter_upwards [Filter.eventually_all.mpr hbound] with Y hY t ht
  calc
    ‖∑ i,f i t Y‖ ≤ ∑ i,‖f i t Y‖:=norm_sum_le _ _
    _ ≤ ∑ i,g i Y:=Finset.sum_le_sum (fun i _ => hY i t ht)
theorem tendsto_sub_mul_of_meromorphicOrderAt_ge_neg_one (f:ℂ -> ℂ) (s:ℂ)
    (hf:MeromorphicAt f s) (ho:((-1:ℤ):WithTop ℤ) <= meromorphicOrderAt f s) :
    ∃ R:ℂ,Tendsto (fun ζ:ℂ => (ζ - s)*f ζ) (𝓝[≠] s) (𝓝 R):=by
  let g:ℂ -> ℂ:=fun ζ => (ζ - s)*f ζ
  have hmer:MeromorphicAt g s :=
    (show AnalyticAt ℂ (fun ζ:ℂ => ζ - s) s by fun_prop).meromorphicAt.mul hf
  have hord:meromorphicOrderAt g s=(1:WithTop ℤ)+meromorphicOrderAt f s:=by
    change meromorphicOrderAt ((fun ζ:ℂ => ζ - s)*f) s=_
    rw [meromorphicOrderAt_mul
      (show AnalyticAt ℂ (fun ζ:ℂ => ζ - s) s by fun_prop).meromorphicAt hf]
    simp
  have hnonneg:0 <= meromorphicOrderAt g s:=by
    rw [hord]
    have h:=add_le_add_left ho (1:WithTop ℤ)
    simpa [add_comm] using h
  exact tendsto_nhds_of_meromorphicOrderAt_nonneg hmer hnonneg
private lemma square_subset_ball (p:ℂ) {r ε:ℝ} (hr:0 <= r) (hε:2*r < ε) :
    (Set.uIcc (p - (r+r*I)).re (p+(r+r*I)).re ×ℂ
      Set.uIcc (p - (r+r*I)).im (p+(r+r*I)).im) ⊆ Metric.ball p ε:=by
  intro ζ hζ
  have hcoords:ζ.re ∈ uIcc (p.re - r) (p.re+r) /\
      ζ.im ∈ uIcc (p.im - r) (p.im+r):=by
    simpa [mem_reProdIm] using hζ
  have bound (a b:ℝ) (hb:b ∈ uIcc (a - r) (a+r)):|b - a| <= r:=by
    rw [uIcc_of_le (by linarith)] at hb
    exact abs_le.mpr ⟨by linarith [hb.1],by linarith [hb.2]⟩
  have hre:|(ζ - p).re| <= r:=by simpa only [sub_re] using bound p.re ζ.re hcoords.1
  have him:|(ζ - p).im| <= r:=by simpa only [sub_im] using bound p.im ζ.im hcoords.2
  rw [Metric.mem_ball,dist_eq_norm]
  calc
    ‖ζ - p‖ <= |(ζ - p).re|+|(ζ - p).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ <= 2*r:=by linarith
    _ < ε:=hε
theorem eventually_rectBoundaryIntegral_square_eq_residue
    {f:ℂ -> ℂ} {p R:ℂ} (hf:MeromorphicAt f p)
    (hR:Tendsto (fun z:ℂ => (z - p)*f z) (𝓝[≠] p) (𝓝 R)) :
    ∀ᶠ r:ℝ in 𝓝[>] 0,
      rectBoundaryIntegral f (p - (r+r*I)) (p+(r+r*I)) =
        2*Real.pi*I*R:=by
  obtain ⟨ε,hε,hAnalytic⟩:=Metric.eventually_nhds_iff_ball.mp
    (eventually_nhdsWithin_iff.mp hf.eventually_analyticAt)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds
      (show (0:ℝ) < ε / 2 by positivity))] with r hr hrε
  have hrpos:0 < r:=hr
  have hrlt:r < ε / 2:=hrε
  have hleft:(p - (r+r*I)).re=p.re - r:=by simp
  have hright:(p+(r+r*I)).re=p.re+r:=by simp
  have hbottom:(p - (r+r*I)).im=p.im - r:=by simp
  have htop:(p+(r+r*I)).im=p.im+r:=by simp
  have hS:∀ s ∈ ({p}:Finset ℂ),
      (p - (r+r*I)).re < s.re /\ s.re < (p+(r+r*I)).re /\
        (p - (r+r*I)).im < s.im /\ s.im < (p+(r+r*I)).im:=by
    intro s hs
    simp only [Finset.mem_singleton] at hs
    subst s
    rw [hleft,hright,hbottom,htop]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have hdiff:DifferentiableOn ℂ f
      (Set.uIcc (p - (r+r*I)).re (p+(r+r*I)).re ×ℂ
        Set.uIcc (p - (r+r*I)).im (p+(r+r*I)).im \ ({p}:Set ℂ)):=by
    intro ζ hζ
    have hball:ζ ∈ Metric.ball p ε:=square_subset_ball p hrpos.le (by linarith) hζ.1
    have hne:ζ ∈ ({p}:Set ℂ)ᶜ:=hζ.2
    exact (hAnalytic ζ hball hne).differentiableAt.differentiableWithinAt
  have h:=integral_boundary_rect_eq_sum_residues f
    (p - (r+r*I)) (p+(r+r*I)) {p} (fun _ => R) hS
    (by simpa only [Finset.coe_singleton] using hdiff)
    (by simpa using hR)
  simpa only [rectBoundaryIntegral,Finset.sum_singleton] using h
theorem eventually_rectBoundaryIntegral_square_translate
    (f:ℂ -> ℂ) (p v:ℂ)
    (hf:MeromorphicAt f (p - v))
    (ho:(-1:WithTop ℤ) <= meromorphicOrderAt f (p - v)) :
    ∀ᶠ r:ℝ in 𝓝[>] 0,
      rectBoundaryIntegral (fun z => f (z - v))
        (p - (r+r*I)) (p+(r+r*I)) =
      rectBoundaryIntegral f ((p - v) - (r+r*I))
        ((p - v)+(r+r*I)):=by
  obtain ⟨R,hR⟩ :=
    tendsto_sub_mul_of_meromorphicOrderAt_ge_neg_one f (p - v) hf ho
  have hShift:Tendsto (fun z:ℂ => z - v) (𝓝[≠] p) (𝓝[≠] (p - v)):=by
    simpa only [sub_eq_add_neg] using tendsto_add_const_nhdsNE (-v) p
  have hR':Tendsto (fun z:ℂ => (z - p)*f (z - v)) (𝓝[≠] p) (𝓝 R):=by
    convert (postTransparency:=.default) hR.comp hShift using 1
    funext z
    congr 1
    ring
  have hf':MeromorphicAt (fun z => f (z - v)) p :=
    (meromorphicAt_comp_sub_const_iff_meromorphicAt).2 hf
  filter_upwards [eventually_rectBoundaryIntegral_square_eq_residue hf' hR',
    eventually_rectBoundaryIntegral_square_eq_residue hf hR] with r hleft hright
  rw [hleft,hright]
theorem eventually_rectBoundaryIntegral_square_eq_zero (f:ℂ -> ℂ) (p:ℂ)
    (hf:MeromorphicAt f p) (ho:0 <= meromorphicOrderAt f p) :
    ∀ᶠ r:ℝ in 𝓝[>] 0,
      rectBoundaryIntegral f (p - (r+r*I)) (p+(r+r*I))=0:=by
  obtain ⟨C,hC⟩:=tendsto_nhds_of_meromorphicOrderAt_nonneg hf ho
  have hz:Tendsto (fun z:ℂ => z - p) (𝓝[≠] p) (𝓝 0):=by
    simpa only [sub_self,id_eq] using
      (tendsto_id.sub_const p).mono_left (show 𝓝[≠] p <= 𝓝 p from nhdsWithin_le_nhds)
  have hR:Tendsto (fun z:ℂ => (z - p)*f z) (𝓝[≠] p) (𝓝 0):=by
    simpa only [zero_mul] using hz.mul hC
  simpa only [mul_zero] using eventually_rectBoundaryIntegral_square_eq_residue hf hR
theorem eventually_rectBoundaryIntegral_square_mul_sum {ι:Type*} [Fintype ι]
    (J:ℂ -> ℂ) (f:ι -> ℂ -> ℂ) (P p:ℂ)
    (hEq:J =ᶠ[𝓝[≠] p] fun z => P*∑ i,f i z)
    (hf:∀ i,MeromorphicAt (f i) p)
    (ho:∀ i,(-1:WithTop ℤ) ≤ meromorphicOrderAt (f i) p) :
    ∀ᶠ r:ℝ in 𝓝[>] 0,
      rectBoundaryIntegral J (p - (r+r*I)) (p+(r+r*I)) =
        P*∑ i,rectBoundaryIntegral (f i)
          (p - (r+r*I)) (p+(r+r*I)):=by
  classical
  choose R hR using (fun i =>
    tendsto_sub_mul_of_meromorphicOrderAt_ge_neg_one (f i) p (hf i) (ho i))
  have hSumR:Tendsto (fun z:ℂ => (z - p)*∑ i,f i z) (𝓝[≠] p)
      (𝓝 (∑ i,R i)):=by
    have h:=tendsto_finsetSum Finset.univ (fun i _ => hR i)
    convert (postTransparency:=.default) h using 1
    funext z
    simp only [Finset.mul_sum]
  have hMerSum:MeromorphicAt (fun z => P*∑ i,f i z) p:=by
    exact (MeromorphicAt.const P p).mul
      (MeromorphicAt.fun_sum (s:=Finset.univ) (by intro i _;exact hf i))
  have hMerJ:MeromorphicAt J p:=hMerSum.congr hEq.symm
  have hRJ:Tendsto (fun z:ℂ => (z - p)*J z) (𝓝[≠] p)
      (𝓝 (P*∑ i,R i)):=by
    have hP:Tendsto (fun _:ℂ => P) (𝓝[≠] p) (𝓝 P):=tendsto_const_nhds
    have h:=hP.mul hSumR
    have h':Tendsto (fun z:ℂ => (z - p)*(P*∑ i,f i z)) (𝓝[≠] p)
        (𝓝 (P*∑ i,R i)):=by
      convert (postTransparency:=.default) h using 1
      funext z
      ring
    have heq:(fun z:ℂ => (z - p)*(P*∑ i,f i z)) =ᶠ[𝓝[≠] p]
        (fun z:ℂ => (z - p)*J z):=by
      filter_upwards [hEq] with z hz
      rw [hz]
    exact h'.congr' heq
  have hJ:=eventually_rectBoundaryIntegral_square_eq_residue hMerJ hRJ
  have hF:=Filter.eventually_all.mpr
    (fun i => eventually_rectBoundaryIntegral_square_eq_residue (hf i) (hR i))
  filter_upwards [hJ,hF] with r hJ hF
  rw [hJ]
  simp_rw [hF]
  rw [<- Finset.mul_sum]
  ring
end SIC
end
end
section -- SICs.Analysis.VerticalContourShift
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology
namespace SIC
theorem verticalIntegrable_of_quadratic_decay (F:ℂ -> ℂ) (σ C:ℝ)
    (hc:Continuous (fun y:ℝ => F (σ+y*I)))
    (hC:∀ y:ℝ,1 ≤ |y| -> ‖F (σ+y*I)‖ ≤ C / (1+y ^ 2)) :
    VerticalIntegrable F σ:=by
  apply hc.locallyIntegrable.integrable_of_isBigO_cocompact
    (g:=fun y:ℝ => (1+y ^ 2)⁻¹)
  · apply Asymptotics.IsBigO.of_bound C
    filter_upwards [(tendsto_norm_cocompact_atTop (E:=ℝ)).eventually_ge_atTop 1] with y hy
    simpa [Real.norm_eq_abs,abs_of_pos (by positivity:0 < 1+y ^ 2),
      div_eq_mul_inv] using hC y (by simpa using hy)
  · exact integrable_inv_one_add_sq.integrableAtFilter _
theorem tendsto_integral_horizontal_of_quadratic_decay (f:ℂ -> ℂ) (a b C:ℝ)
    (hC:∀ s:ℂ,s.re ∈ uIcc a b -> 1 ≤ |s.im| ->
      ‖f s‖ <= C / (1+s.im ^ 2)) :
    Tendsto (fun y:ℝ => ∫ x:ℝ in a..b,f (x+y*I))
      (cocompact ℝ) (𝓝 0):=by
  have hbound (y:ℝ) (hy:1 <= |y|) :
      ‖∫ x:ℝ in a..b,f (x+y*I)‖ <= (C / (1+y ^ 2)) * |b - a|:=by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    simpa using hC (x+y*I) (by simpa using uIoc_subset_uIcc hx) (by simpa)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
    ((tendsto_norm_cocompact_atTop (E:=ℝ)).eventually_ge_atTop 1 |>.mono
      (fun y hy => hbound y (by simpa using hy)))
  have hnorm:Tendsto (fun y:ℝ => y ^ 2) (cocompact ℝ) atTop:=by
    simpa only [Function.comp_def,Real.norm_eq_abs,sq_abs] using
      (tendsto_pow_atTop (by norm_num:(2:ℕ) ≠ 0)).comp
        (tendsto_norm_cocompact_atTop (E:=ℝ))
  have hinv:Tendsto (fun y:ℝ => (1+y ^ 2)⁻¹) (cocompact ℝ) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 hnorm)
  simpa [div_eq_mul_inv] using (hinv.const_mul C).mul_const |b - a|
private lemma boundary_rect_simple_pole (f:ℂ -> ℂ) (a b c:ℝ) (r:ℂ)
    (hac:a < c) (hcb:c < b)
    (hd:∀ z:ℂ,a ≤ z.re -> z.re ≤ b -> z ≠ c -> DifferentiableAt ℂ f z)
    (hr:Tendsto (fun z:ℂ => (z - c)*f z) (𝓝[≠] (c:ℂ)) (𝓝 r))
    (Y:ℝ) (hY:0 < Y) :
    (∫ t:ℝ in a..b,f ((t:ℂ)+(-Y)*I)) -
      (∫ t:ℝ in a..b,f ((t:ℂ)+Y*I)) +
      I • (∫ t:ℝ in -Y..Y,f ((b:ℂ)+t*I)) -
      I • (∫ t:ℝ in -Y..Y,f ((a:ℂ)+t*I)) =
      2*Real.pi*I*r:=by
  have hab:a <= b:=(hac.trans hcb).le
  have hS:∀ s ∈ ({(c:ℂ)}:Finset ℂ),
      (((a:ℂ)+(-Y)*I)).re < s.re /\
        s.re < (((b:ℂ)+Y*I)).re /\
        (((a:ℂ)+(-Y)*I)).im < s.im /\
        s.im < (((b:ℂ)+Y*I)).im:=by
    intro s hs
    rcases Finset.mem_singleton.mp hs with rfl
    simpa using (show a < c /\ c < b /\ -Y < (0:ℝ) /\ (0:ℝ) < Y from
      ⟨hac,hcb,neg_lt_zero.mpr hY,hY⟩)
  have hdiff:DifferentiableOn ℂ f
      ((Icc a b ×ℂ Icc (-Y) Y) \ ({(c:ℂ)}:Set ℂ)):=by
    intro ζ hζ
    have hbox:ζ.re ∈ Icc a b /\ ζ.im ∈ Icc (-Y) Y:=by
      simpa only [mem_reProdIm] using hζ.1
    have hne:ζ ≠ (c:ℂ):=by simpa using hζ.2
    exact (hd ζ hbox.1.1 hbox.1.2 hne).differentiableWithinAt
  have h:=integral_boundary_rect_eq_sum_residues f
    ((a:ℂ)+(-Y)*I) ((b:ℂ)+Y*I)
    ({(c:ℂ)}:Finset ℂ) (fun _ => r) hS
    (by simpa [uIcc_of_le hab,uIcc_of_le (by linarith:-Y <= Y)] using hdiff)
    (by
      intro s hs
      rcases Finset.mem_singleton.mp hs with rfl
      simpa using hr)
  simpa using h
theorem integral_vertical_eq_sub_of_simple_pole (f:ℂ -> ℂ) (a b c:ℝ) (r:ℂ)
    (hac:a < c) (hcb:c < b)
    (hd:∀ z:ℂ,a ≤ z.re -> z.re ≤ b -> z ≠ c -> DifferentiableAt ℂ f z)
    (hr:Tendsto (fun z:ℂ => (z - c)*f z) (𝓝[≠] (c:ℂ)) (𝓝 r))
    (ha:Integrable (fun y:ℝ => f (a+y*I)))
    (hb:Integrable (fun y:ℝ => f (b+y*I)))
    (hh:Tendsto (fun y:ℝ => ∫ x:ℝ in a..b,f (x+y*I))
      (cocompact ℝ) (𝓝 0)) :
    (∫ y:ℝ,f (a+y*I))=(∫ y:ℝ,f (b+y*I)) - 2*Real.pi*r:=by
  have hrect:∀ᶠ Y:ℝ in atTop,
      (∫ t:ℝ in a..b,f ((t:ℂ)+(-Y)*I)) -
        (∫ t:ℝ in a..b,f ((t:ℂ)+Y*I)) +
        I • (∫ t:ℝ in -Y..Y,f ((b:ℂ)+t*I)) -
        I • (∫ t:ℝ in -Y..Y,f ((a:ℂ)+t*I)) =
        2*Real.pi*I*r:=by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with Y hY
    exact boundary_rect_simple_pole f a b c r hac hcb hd hr Y hY
  have hbottom':=hh.comp (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)
  have hbottom:Tendsto (fun Y:ℝ => ∫ t:ℝ in a..b,f ((t:ℂ)+(-Y)*I))
      atTop (𝓝 0):=by
    simpa only [Function.comp_def,ofReal_neg] using hbottom'
  have htop:Tendsto (fun Y:ℝ => ∫ t:ℝ in a..b,f ((t:ℂ)+Y*I))
      atTop (𝓝 0):=hh.mono_left atTop_le_cocompact
  have h:=integral_vertical_sub_eq_neg_residue_of_rectangle f a b r ha hb
    hbottom htop hrect
  simp only [integral_mul_const] at h
  have hc:((∫ y:ℝ,f (a+y*I)) - (∫ y:ℝ,f (b+y*I)) +
      2*Real.pi*r)*I=0:=by
    linear_combination h
  have hc':=(mul_eq_zero.mp hc).resolve_right I_ne_zero
  linear_combination hc'
private lemma continuous_vertical_inv (a:ℝ) (ha:a ≠ 0) :
    Continuous (fun y:ℝ => ((a:ℂ)+y*I)⁻¹):=by
  apply Continuous.inv₀ (by fun_prop)
  intro y h
  have:=congrArg Complex.re h
  exact ha (by simpa using this)
lemma integrable_inv_sq_add_sq (a:ℝ) (ha:a ≠ 0) :
    Integrable (fun y:ℝ => (a ^ 2+y ^ 2)⁻¹):=by
  have h:=(integrable_inv_one_add_sq.comp_div ha).const_mul (a ^ 2)⁻¹
  convert (postTransparency:=.default) h using 1
  ext y
  field_simp
private lemma integrable_vertical_inv_sq (a:ℝ) (ha:a ≠ 0) :
    Integrable (fun y:ℝ => (((a:ℂ)+y*I) ^ 2)⁻¹):=by
  simp_rw [<- inv_pow]
  apply (integrable_norm_iff ((continuous_vertical_inv a ha).pow 2).aestronglyMeasurable).mp
  change Integrable (fun y:ℝ => ‖((a:ℂ)+y*I)⁻¹ ^ 2‖)
  simp only [norm_pow,norm_inv,inv_pow,Complex.sq_norm]
  simpa [Complex.normSq_apply,pow_two] using integrable_inv_sq_add_sq a ha
private lemma tendsto_vertical_inv (a:ℝ) :
    Tendsto (fun y:ℝ => ((a:ℂ)+y*I)⁻¹) (cocompact ℝ) (𝓝 0):=by
  apply tendsto_inv₀_cobounded.comp
  apply tendsto_norm_atTop_iff_cobounded.mp
  apply tendsto_atTop_mono (fun y => ?_) (tendsto_norm_cocompact_atTop (E:=ℝ))
  simpa using Complex.abs_im_le_norm ((a:ℂ)+y*I)
private lemma integral_vertical_inv_sq (a:ℝ) (ha:a ≠ 0) :
    (∫ y:ℝ,(((a:ℂ)+y*I) ^ 2)⁻¹)=0:=by
  have hd (y:ℝ):HasDerivAt (fun y:ℝ => I*((a:ℂ)+y*I)⁻¹)
      ((((a:ℂ)+y*I) ^ 2)⁻¹) y:=by
    have hn:(a:ℂ)+y*I ≠ 0:=by
      intro h
      exact ha (by simpa using congrArg Complex.re h)
    convert! (((Complex.ofRealCLM.hasDerivAt (x:=y)).mul_const I).const_add (a:ℂ)).inv hn
      |>.const_mul I using 1
    simp [div_eq_mul_inv,<- mul_assoc]
  have ht:=(tendsto_vertical_inv a).const_mul I
  simpa using integral_of_hasDerivAt_of_tendsto hd (integrable_vertical_inv_sq a ha)
    (ht.mono_left atBot_le_cocompact) (ht.mono_left atTop_le_cocompact)
private lemma tendsto_integral_horizontal_inv_sq (a b c:ℝ) :
    Tendsto (fun y:ℝ => ∫ x:ℝ in a..b,(((x:ℂ)+y*I - c) ^ 2)⁻¹)
      (cocompact ℝ) (𝓝 0):=by
  have ht:=(tendsto_vertical_inv (a - c)).sub (tendsto_vertical_inv (b - c))
  simp only [sub_zero] at ht
  apply ht.congr'
  filter_upwards [(tendsto_norm_cocompact_atTop (E:=ℝ)).eventually_ge_atTop 1] with y hy
  have hn (x:ℝ):(x:ℂ)+y*I - c ≠ 0:=by
    intro h
    have:y=0:=by simpa using congrArg Complex.im h
    norm_num [this] at hy
  have hd (x:ℝ):HasDerivAt (fun x:ℝ => -((x:ℂ)+y*I - c)⁻¹)
      ((((x:ℂ)+y*I - c) ^ 2)⁻¹) x:=by
    convert! (((Complex.ofRealCLM.hasDerivAt (x:=x)).add_const (y*I)).sub_const
      (c:ℂ)).inv (hn x) |>.neg using 1
    simp [div_eq_mul_inv]
  have hc:Continuous (fun x:ℝ => (((x:ℂ)+y*I - c) ^ 2)⁻¹) :=
    ((by fun_prop:Continuous (fun x:ℝ => (x:ℂ)+y*I - c)).pow 2).inv₀
      (fun x => pow_ne_zero 2 (hn x))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable a b)]
  simp only [ofReal_sub,sub_add_eq_add_sub,sub_neg_eq_add]
  ring
private lemma tendsto_integral_horizontal_sub_inv_sq (f:ℂ -> ℂ)
    (a b c:ℝ) (q:ℂ) (hab:a <= b)
    (hd:∀ z:ℂ,a ≤ z.re -> z.re ≤ b -> z ≠ c -> DifferentiableAt ℂ f z)
    (hh:Tendsto (fun y:ℝ => ∫ x:ℝ in a..b,f (x+y*I))
      (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun y:ℝ => ∫ x:ℝ in a..b,
      f (x+y*I) - q / ((x:ℂ)+y*I - c) ^ 2) (cocompact ℝ) (𝓝 0):=by
  have ht:=hh.sub ((tendsto_integral_horizontal_inv_sq a b c).const_mul q)
  simp only [mul_zero,sub_zero] at ht
  apply ht.congr'
  filter_upwards [(tendsto_norm_cocompact_atTop (E:=ℝ)).eventually_ge_atTop 1] with y hy
  have hn (x:ℝ):(x:ℂ)+y*I ≠ c:=by
    intro h
    have:y=0:=by simpa using congrArg Complex.im h
    norm_num [this] at hy
  have hf:ContinuousOn (fun x:ℝ => f (x+y*I)) (uIcc a b):=by
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hc:Continuous (fun x:ℝ => (x:ℂ)+y*I):=by fun_prop
    have hf:=(hd _ (by simpa using hx.1) (by simpa using hx.2) (hn x)).continuousAt
    exact hf.comp_continuousWithinAt
      (f:=fun x:ℝ => (x:ℂ)+y*I) hc.continuousWithinAt
  have hq:Continuous (fun x:ℝ => q / ((x:ℂ)+y*I - c) ^ 2) :=
    continuous_const.div
      ((by fun_prop:Continuous (fun x:ℝ => (x:ℂ)+y*I - c)).pow 2)
      (fun x => pow_ne_zero 2 (sub_ne_zero.mpr (hn x)))
  rw [intervalIntegral.integral_sub hf.intervalIntegrable (hq.intervalIntegrable a b)]
  simp only [div_eq_mul_inv,intervalIntegral.integral_const_mul]
theorem integral_vertical_eq_sub_of_double_pole (f:ℂ -> ℂ) (a b c:ℝ) (q r:ℂ)
    (hac:a < c) (hcb:c < b)
    (hd:∀ z:ℂ,a ≤ z.re -> z.re ≤ b -> z ≠ c -> DifferentiableAt ℂ f z)
    (hr:Tendsto (fun z:ℂ => (z - c)*(f z - q / (z - c) ^ 2))
      (𝓝[≠] (c:ℂ)) (𝓝 r))
    (ha:Integrable (fun y:ℝ => f (a+y*I)))
    (hb:Integrable (fun y:ℝ => f (b+y*I)))
    (hh:Tendsto (fun y:ℝ => ∫ x:ℝ in a..b,f (x+y*I))
      (cocompact ℝ) (𝓝 0)) :
    (∫ y:ℝ,f (a+y*I))=(∫ y:ℝ,f (b+y*I)) - 2*Real.pi*r:=by
  have hi (d:ℝ) (hdc:d ≠ c) :
      Integrable (fun y:ℝ => q / ((d:ℂ)+y*I - c) ^ 2):=by
    simpa only [div_eq_mul_inv,ofReal_sub,sub_add_eq_add_sub] using
      (integrable_vertical_inv_sq (d - c) (sub_ne_zero.mpr hdc)).const_mul q
  have hz (d:ℝ) (hdc:d ≠ c) :
      (∫ y:ℝ,q / ((d:ℂ)+y*I - c) ^ 2)=0:=by
    simpa only [div_eq_mul_inv,ofReal_sub,sub_add_eq_add_sub,integral_const_mul,
      mul_zero] using congrArg (q*·) (integral_vertical_inv_sq (d - c) (sub_ne_zero.mpr hdc))
  have hd' (z:ℂ) (hza:a <= z.re) (hzb:z.re <= b) (hzc:z ≠ c) :
      DifferentiableAt ℂ (fun z => f z - q / (z - c) ^ 2) z:=by
    apply (hd z hza hzb hzc).sub
    exact (differentiableAt_const q).div ((differentiableAt_id.sub_const _).pow 2)
      (pow_ne_zero 2 (sub_ne_zero.mpr hzc))
  have h:=integral_vertical_eq_sub_of_simple_pole
    (fun z => f z - q / (z - c) ^ 2) a b c r hac hcb hd' hr (ha.sub (hi a hac.ne))
    (hb.sub (hi b hcb.ne'))
    (tendsto_integral_horizontal_sub_inv_sq f a b c q (hac.trans hcb).le hd hh)
  simpa only [integral_sub ha (hi a hac.ne),integral_sub hb (hi b hcb.ne'),
    hz a hac.ne,hz b hcb.ne',sub_zero] using h
end SIC
end
end
section -- SICs.SpecialFunctions.Mellin.Integration
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology
namespace SIC
theorem verticalIntegrable_mul_cpow {F:ℂ -> ℂ} {σ:ℝ}
    (hF:VerticalIntegrable F σ) (t:ℝ) (ht:0 < t) :
    VerticalIntegrable (fun s => F s*(t:ℂ) ^ (-s)) σ:=by
  have hc:Continuous (fun y:ℝ => (t:ℂ) ^ (-((σ:ℂ)+y*I))) :=
    Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr ht.ne'))
  exact hF.mul_bdd hc.aestronglyMeasurable (c:=t ^ (-σ)) (by
    filter_upwards with y
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]
    simp)
private lemma integrable_mellinInv_kernel_prod {F:ℂ -> ℂ} {σ:ℝ}
    (hσ:σ < 1) (hF:VerticalIntegrable F σ) (t:ℝ) :
    Integrable (fun p:ℝ × ℝ =>
      (p.1:ℂ) ^ (-((σ:ℂ)+p.2*I))*F (σ+p.2*I))
      ((volume.restrict (Ioc 0 t)).prod volume):=by
  have hr:IntegrableOn (fun x:ℝ => x ^ (-σ)) (Ioc 0 t) :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith:-1 < -σ)).1
  have hm:AEStronglyMeasurable (fun p:ℝ × ℝ =>
      Complex.exp (-((σ:ℂ)+p.2*I)*Real.log p.1)*F (σ+p.2*I))
      ((volume.restrict (Ioc 0 t)).prod volume):=by
    apply AEStronglyMeasurable.mul _ hF.aestronglyMeasurable.comp_snd
    exact (show Measurable (fun p:ℝ × ℝ =>
      Complex.exp (-((σ:ℂ)+p.2*I)*Real.log p.1)) by fun_prop).aestronglyMeasurable
  have he:(fun p:ℝ × ℝ =>
      Complex.exp (-((σ:ℂ)+p.2*I)*Real.log p.1)*F (σ+p.2*I)) =ᵐ[
      (volume.restrict (Ioc 0 t)).prod volume] (fun p:ℝ × ℝ =>
      (p.1:ℂ) ^ (-((σ:ℂ)+p.2*I))*F (σ+p.2*I)):=by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioc)] with p hp
    have hx:p.1 ∈ Ioc 0 t:=hp
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.1.ne'),
      Complex.ofReal_log hx.1.le]
    congr 2
    exact mul_comm _ _
  apply ((hr.mul_prod hF.norm).mono' (hm.congr he) ?_)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Ioc)] with p hp
  have hx:p.1 ∈ Ioc 0 t:=hp
  rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx.1]
  simp
theorem mellinInv_reflection {F:ℂ -> ℂ} (c:ℝ)
    (hF:∀ s:ℂ,F (c - s)=F s) (σ t:ℝ) (ht:0 < t) :
    mellinInv (c - σ) F t=(t:ℂ) ^ (-(c:ℂ))*mellinInv σ F t⁻¹:=by
  have hp (s:ℂ):(t:ℂ) ^ (-(c - s)) =
      (t:ℂ) ^ (-(c:ℂ))*((t⁻¹:ℝ):ℂ) ^ (-s):=by
    rw [show -((c:ℂ) - s)=-(c:ℂ)+s by ring,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne'),
      ofReal_inv,Complex.inv_cpow_ofReal_nonneg ht.le]
    simp only [Complex.cpow_neg,inv_inv]
  simp only [mellinInv,smul_eq_mul,Complex.real_smul]
  rw [<- integral_neg_eq_self (fun y:ℝ =>
    (t:ℂ) ^ (-((c - σ:ℝ)+y*I))*F ((c - σ:ℝ)+y*I))]
  have he (y:ℝ):((c - σ:ℝ):ℂ)+(-y:ℝ)*I=c - ((σ:ℂ)+y*I):=by
    push_cast
    ring
  simp_rw [he,hF,hp]
  simp only [mul_assoc,integral_const_mul]
  ring
theorem integral_mellinInv_zero_to {F:ℂ -> ℂ} {σ:ℝ}
    (hσ:σ < 1) (hF:VerticalIntegrable F σ) (t:ℝ) (ht:0 < t) :
    (∫ x:ℝ in 0..t,mellinInv σ F x) =
      (t:ℂ)*mellinInv σ (fun s => F s / (1 - s)) t:=by
  simp only [mellinInv,smul_eq_mul,Complex.real_smul]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le ht.le,
    integral_integral_swap (integrable_mellinInv_kernel_prod hσ hF t)]
  have hi (y:ℝ):(∫ x:ℝ in Ioc 0 t,
      (x:ℂ) ^ (-((σ:ℂ)+y*I))*F (σ+y*I)) =
      (t:ℂ)*((t:ℂ) ^ (-((σ:ℂ)+y*I)) *
        (F (σ+y*I) / (1 - ((σ:ℂ)+y*I)))):=by
    rw [integral_mul_const,<- intervalIntegral.integral_of_le ht.le,
      integral_cpow (Or.inl (by simp;linarith))]
    have hn:-((σ:ℂ)+y*I)+1 ≠ 0:=by
      intro h
      have:=congrArg Complex.re h
      simp at this
      linarith
    rw [Complex.ofReal_zero,Complex.zero_cpow hn,sub_zero,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne'),Complex.cpow_one]
    ring
  simp_rw [hi]
  rw [integral_const_mul]
  ring
end SIC
end
end
section -- SICs.SpecialFunctions.Mellin.ContourShift
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology
namespace SIC
theorem tendsto_integral_horizontal_mul_cpow
    (F:ℂ -> ℂ) (a b C:ℝ)
    (hC:∀ s:ℂ,s.re ∈ uIcc a b -> 1 ≤ |s.im| ->
      ‖F s‖ <= C / (1+s.im ^ 2)) (t:ℝ) (ht:0 < t) :
    Tendsto (fun y:ℝ => ∫ x:ℝ in a..b,
      F (x+y*I)*(t:ℂ) ^ (-(x+y*I))) (cocompact ℝ) (𝓝 0):=by
  have hc:Continuous (fun x:ℝ => t ^ (-x)) :=
    (Real.continuous_const_rpow ht.ne').comp continuous_neg
  obtain ⟨B,hB⟩:=(isCompact_uIcc (a:=a) (b:=b)).bddAbove_image hc.continuousOn
  apply tendsto_integral_horizontal_of_quadratic_decay (fun s => F s*(t:ℂ) ^ (-s))
    a b (C*max B 0)
  intro s hs hsi
  rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ht,neg_re]
  calc
    _ <= (C / (1+s.im ^ 2))*max B 0 :=
      mul_le_mul (hC s hs hsi)
        ((hB (mem_image_of_mem _ hs)).trans (le_max_left _ _))
        (by positivity) ((norm_nonneg _).trans (hC s hs hsi))
    _=_:=by ring
theorem mellinInv_eq_add_of_double_pole (F:ℂ -> ℂ) (a b c:ℝ) (q r:ℂ)
    (hac:a < c) (hcb:c < b) (t:ℝ) (ht:0 < t)
    (hd:∀ s:ℂ,a ≤ s.re -> s.re ≤ b -> s ≠ c -> DifferentiableAt ℂ F s)
    (hr:Tendsto (fun s:ℂ => (s - c)*(F s*(t:ℂ) ^ (-s) - q / (s - c) ^ 2))
      (𝓝[≠] (c:ℂ)) (𝓝 r))
    (ha:VerticalIntegrable F a) (hb:VerticalIntegrable F b)
    (hh:Tendsto (fun y:ℝ => ∫ x:ℝ in a..b,
      F (x+y*I)*(t:ℂ) ^ (-(x+y*I))) (cocompact ℝ) (𝓝 0)) :
    mellinInv b F t=mellinInv a F t+r:=by
  have h:=integral_vertical_eq_sub_of_double_pole (fun s => F s*(t:ℂ) ^ (-s))
    a b c q r hac hcb (fun s hsa hsb hsc => (hd s hsa hsb hsc).mul
      (differentiableAt_id.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr ht.ne')))) hr
    (verticalIntegrable_mul_cpow ha t ht) (verticalIntegrable_mul_cpow hb t ht) hh
  simp only [mellinInv,smul_eq_mul,Complex.real_smul]
  push_cast
  have hm (s:ℂ):(t:ℂ) ^ (-s)*F s=F s*(t:ℂ) ^ (-s):=mul_comm _ _
  simp_rw [hm]
  rw [h]
  field_simp
  ring_nf
  simp only [mul_comm I]
end SIC
end
end
section -- SICs.SpecialFunctions.Mellin.TrigammaTransform
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology ENNReal
namespace SIC
private lemma betaMellin_image :
    (fun x:ℝ => x / (1 - x)) '' Ioo 0 1=Ioi 0:=by
  ext t
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact div_pos hx.1 (sub_pos.mpr hx.2)
  · intro ht
    change 0 < t at ht
    have hden:0 < 1+t:=by linarith
    refine ⟨t / (1+t),⟨div_pos ht hden,(div_lt_one hden).mpr ?_⟩,?_⟩
    · linarith
    · field_simp
      ring
private lemma betaMellin_injOn :
    InjOn (fun x:ℝ => x / (1 - x)) (Ioo 0 1):=by
  intro x hx y hy hxy
  have h:=(div_eq_div_iff (sub_pos.mpr hx.2).ne'
    (sub_pos.mpr hy.2).ne').mp hxy
  nlinarith
private lemma betaMellin_hasDerivAt (x:ℝ) (hx:x ∈ Ioo 0 1) :
    HasDerivAt (fun y:ℝ => y / (1 - y)) ((1 - x)⁻¹ ^ 2) x:=by
  convert! (hasDerivAt_id x).div ((hasDerivAt_id x).const_sub 1)
    (sub_pos.mpr hx.2).ne' using 1
  simp [id_eq,inv_pow]
private lemma betaMellin_integrand (s:ℂ) (x:ℝ) (hx:x ∈ Ioo 0 1) :
    |(1 - x)⁻¹ ^ 2| •
        ((↑(x / (1 - x)):ℂ) ^ (s - 1)*(1+(↑(x / (1 - x)):ℂ))⁻¹ ^ 2) =
      (x:ℂ) ^ (s - 1)*(1 - x) ^ ((2 - s) - 1):=by
  have hx1:0 < 1 - x:=sub_pos.mpr hx.2
  have hx1C:(1 - (x:ℂ)) ≠ 0:=by exact_mod_cast hx1.ne'
  rw [abs_of_nonneg (sq_nonneg _),Complex.real_smul,Complex.ofReal_pow,
    Complex.ofReal_inv,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_div,
    Complex.div_cpow_ofReal_nonneg hx.1.le hx1.le]
  push_cast
  rw [show 2 - s - 1=-(s - 1) by ring,Complex.cpow_neg]
  field_simp [hx1C]
  ring
private lemma hasMellin_one_add_inv_sq (s:ℂ) (hs:0 < s.re) (hs2:s.re < 2) :
    HasMellin (fun t:ℝ => (1+(t:ℂ))⁻¹ ^ 2) s
      (Complex.Gamma s*Complex.Gamma (2 - s)):=by
  have hs':0 < (2 - s).re:=by simp only [sub_re,re_ofNat];linarith
  have hderiv:∀ x ∈ Ioo (0:ℝ) 1,
      HasDerivWithinAt (fun y:ℝ => y / (1 - y)) ((1 - x)⁻¹ ^ 2) (Ioo 0 1) x :=
    fun x hx => (betaMellin_hasDerivAt x hx).hasDerivWithinAt
  have hbeta:=Complex.betaIntegral_convergent hs hs'
  constructor
  · rw [MellinConvergent,<- betaMellin_image,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
        hderiv betaMellin_injOn]
    refine ((hbeta.1.mono_set Ioo_subset_Ioc_self).congr_fun ?_ measurableSet_Ioo)
    intro x hx
    exact (betaMellin_integrand s x hx).symm
  · rw [mellin,<- betaMellin_image,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv betaMellin_injOn]
    simp_rw [smul_eq_mul]
    rw [setIntegral_congr_fun measurableSet_Ioo (betaMellin_integrand s)]
    rw [<- integral_Ioc_eq_integral_Ioo,<- intervalIntegral.integral_of_le zero_le_one,
      <- Complex.betaIntegral,Complex.betaIntegral_eq_Gamma_mul_div s (2 - s) hs hs']
    norm_num
private lemma add_inv_sq_eq_scaled (a:ℝ) (ha:0 < a) :
    (fun t:ℝ => ((a:ℂ)+t)⁻¹ ^ 2) =
      fun t:ℝ => (a:ℂ)⁻¹ ^ 2 • (1+(↑(a⁻¹*t):ℂ))⁻¹ ^ 2:=by
  funext t
  have haC:(a:ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr ha.ne'
  rw [show (a:ℂ)+t=(a:ℂ)*(1+(↑(a⁻¹*t):ℂ)) by
    push_cast;field_simp]
  simp only [mul_inv,mul_pow,smul_eq_mul]
theorem hasMellin_add_inv_sq (a:ℝ) (ha:0 < a) (s:ℂ)
    (hs:0 < s.re) (hs2:s.re < 2) :
    HasMellin (fun t:ℝ => ((a:ℂ)+t)⁻¹ ^ 2) s
      (Complex.Gamma s*Complex.Gamma (2 - s)*(a:ℂ) ^ (s - 2)):=by
  have hbase:=hasMellin_one_add_inv_sq s hs hs2
  have haC:(a:ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr ha.ne'
  rw [add_inv_sq_eq_scaled a ha]
  constructor
  · exact ((MellinConvergent.comp_mul_left (inv_pos.mpr ha)).mpr hbase.1).const_smul _
  · rw [mellin_const_smul,
      mellin_comp_mul_left (fun t:ℝ => (1+(t:ℂ))⁻¹ ^ 2) s (inv_pos.mpr ha),hbase.2]
    simp only [smul_eq_mul,Complex.ofReal_inv,Complex.inv_cpow_ofReal_nonneg ha.le,
      Complex.cpow_neg,inv_inv,Complex.cpow_sub _ _ haC,Complex.cpow_ofNat]
    ring
private lemma norm_mellin_add_inv_sq (a:ℝ) (ha:0 < a) (s:ℂ)
    (t:ℝ) (ht:0 < t) :
    ‖(t:ℂ) ^ (s - 1)*((a:ℂ)+t)⁻¹ ^ 2‖ =
      ((t:ℂ) ^ ((s.re:ℂ) - 1)*((a:ℂ)+t)⁻¹ ^ 2).re:=by
  have hat:0 < a+t:=add_pos ha ht
  rw [norm_mul,norm_pow,norm_inv,<- Complex.ofReal_add,
    Complex.norm_cpow_eq_rpow_re_of_pos ht,Complex.norm_real,
    Real.norm_of_nonneg hat.le]
  rw [show (s.re:ℂ) - 1=((s.re - 1:ℝ):ℂ) by push_cast;rfl,
    <- Complex.ofReal_cpow ht.le,<- Complex.ofReal_inv,<- Complex.ofReal_pow,
    <- Complex.ofReal_mul,Complex.ofReal_re]
  simp only [sub_re,one_re]
private lemma integral_norm_mellin_add_inv_sq (a:ℝ) (ha:0 < a) (s:ℂ)
    (hs:0 < s.re) (hs2:s.re < 2) :
    (∫ t:ℝ in Ioi 0,‖(t:ℂ) ^ (s - 1)*((a:ℂ)+t)⁻¹ ^ 2‖) =
      (Complex.Gamma (s.re:ℂ)*Complex.Gamma (2 - (s.re:ℂ))).re *
        a ^ (s.re - 2):=by
  have hreal:=hasMellin_add_inv_sq a ha (s.re:ℂ) (by simpa) (by simpa)
  rw [setIntegral_congr_fun measurableSet_Ioi (norm_mellin_add_inv_sq a ha s)]
  have hint:IntegrableOn (fun t:ℝ =>
      (t:ℂ) ^ ((s.re:ℂ) - 1)*((a:ℂ)+t)⁻¹ ^ 2) (Ioi 0):=hreal.1
  have hre:(∫ t:ℝ in Ioi 0,
      ((t:ℂ) ^ ((s.re:ℂ) - 1)*((a:ℂ)+t)⁻¹ ^ 2).re) =
      (∫ t:ℝ in Ioi 0,
        (t:ℂ) ^ ((s.re:ℂ) - 1)*((a:ℂ)+t)⁻¹ ^ 2).re:=by
    simpa only [RCLike.re_to_complex] using integral_re hint
  rw [hre,show (∫ t:ℝ in Ioi 0,
      (t:ℂ) ^ ((s.re:ℂ) - 1)*((a:ℂ)+t)⁻¹ ^ 2) =
      Complex.Gamma (s.re:ℂ)*Complex.Gamma (2 - (s.re:ℂ)) *
        (a:ℂ) ^ ((s.re:ℂ) - 2) from hreal.2]
  rw [show (s.re:ℂ) - 2=((s.re - 2:ℝ):ℂ) by push_cast;rfl,
    <- Complex.ofReal_cpow ha.le,mul_re]
  simp
private lemma summable_integral_norm_mellin_inv_sq (s:ℂ)
    (hs:0 < s.re) (hs1:s.re < 1) :
    Summable (fun n:ℕ => ∫ t:ℝ in Ioi 0,
      ‖(t:ℂ) ^ (s - 1)*(((n+1:ℕ):ℂ)+t)⁻¹ ^ 2‖):=by
  have hp:Summable (fun n:ℕ => (n:ℝ) ^ (s.re - 2)):=by
    rw [Real.summable_nat_rpow]
    linarith
  have hshift:Summable (fun n:ℕ => ((n+1:ℕ):ℝ) ^ (s.re - 2)) :=
    (summable_nat_add_iff 1).mpr hp
  apply (hshift.mul_left
    (Complex.Gamma (s.re:ℂ)*Complex.Gamma (2 - (s.re:ℂ))).re).congr
  intro n
  exact (integral_norm_mellin_add_inv_sq ((n+1:ℕ):ℝ)
    (by positivity) s hs (by linarith)).symm
private lemma integrable_tsum_of_integral_norm {F:ℕ -> ℝ -> ℂ} {μ:Measure ℝ}
    (hF:∀ n,Integrable (F n) μ)
    (hsum:Summable (fun n => ∫ t,‖F n t‖ ∂μ)) :
    Integrable (fun t => ∑' n,F n t) μ:=by
  refine ⟨AEStronglyMeasurable.tsum (fun n => (hF n).aestronglyMeasurable),?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  calc
    (∫⁻ t,‖∑' n,F n t‖ₑ ∂μ) ≤ ∫⁻ t,∑' n,‖F n t‖ₑ ∂μ :=
      lintegral_mono (fun _ => enorm_tsum_le_tsum_enorm)
    _=∑' n,∫⁻ t,‖F n t‖ₑ ∂μ :=
      lintegral_tsum (fun n => (hF n).aestronglyMeasurable.enorm)
    _ < ∞:=by
      simp_rw [<- ofReal_integral_norm_eq_lintegral_enorm (hF _)]
      exact hsum.tsum_ofReal_lt_top
private lemma hasSum_mellin_trigamma_kernel (s:ℂ) (t:ℝ) (ht:0 < t) :
    HasSum (fun n:ℕ => (t:ℂ) ^ (s - 1)*(((n+1:ℕ):ℂ)+t)⁻¹ ^ 2)
      ((t:ℂ) ^ (s - 1)*(deriv Complex.digamma (t:ℂ) - (t:ℂ)⁻¹ ^ 2)):=by
  have htail:=(hasSum_nat_add_iff' 1).mpr
    (hasSum_trigamma_series (t:ℂ) (by simpa))
  simpa only [Finset.sum_range_one,Nat.cast_zero,add_zero,add_comm (t:ℂ),zero_add] using
    htail.mul_left ((t:ℂ) ^ (s - 1))
private lemma hasSum_mellin_inv_sq_integrals (s:ℂ) (hs:0 < s.re) (hs1:s.re < 1) :
    HasSum (fun n:ℕ => ∫ t:ℝ in Ioi 0,
      (t:ℂ) ^ (s - 1)*(((n+1:ℕ):ℂ)+t)⁻¹ ^ 2)
      (riemannZeta (2 - s)*Complex.Gamma s*Complex.Gamma (2 - s)):=by
  have hs':1 < (2 - s).re:=by simp only [sub_re,re_ofNat];linarith
  have hsum:Summable (fun n:ℕ => 1 / (n:ℂ) ^ (2 - s)) :=
    Complex.summable_one_div_nat_cpow.mpr hs'
  have hzeta:HasSum (fun n:ℕ => (((n+1:ℕ):ℂ) ^ (s - 2)))
      (riemannZeta (2 - s)):=by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs']
    simpa only [show s - 2=-(2 - s) by ring,Complex.cpow_neg,one_div,
      Nat.cast_add,Nat.cast_one] using ((summable_nat_add_iff 1).mpr hsum).hasSum
  have hterm (n:ℕ):(∫ t:ℝ in Ioi 0,
      (t:ℂ) ^ (s - 1)*(((n+1:ℕ):ℂ)+t)⁻¹ ^ 2) =
      Complex.Gamma s*Complex.Gamma (2 - s)*(((n+1:ℕ):ℂ) ^ (s - 2)):=by
    simpa only [mellin,smul_eq_mul,Complex.ofReal_natCast] using
      (hasMellin_add_inv_sq ((n+1:ℕ):ℝ) (by positivity) s hs (by linarith)).2
  simpa only [mul_assoc,mul_left_comm,mul_comm] using
    (hzeta.mul_left (Complex.Gamma s*Complex.Gamma (2 - s))).congr_fun hterm
theorem hasMellin_trigamma_sub_inv_sq (s:ℂ) (hs:0 < s.re) (hs1:s.re < 1) :
    HasMellin (fun t:ℝ => deriv Complex.digamma (t:ℂ) - (t:ℂ)⁻¹ ^ 2) s
      (riemannZeta (2 - s)*Complex.Gamma s*Complex.Gamma (2 - s)):=by
  let F (n:ℕ) (t:ℝ):ℂ :=
    (t:ℂ) ^ (s - 1)*(((n+1:ℕ):ℂ)+t)⁻¹ ^ 2
  have hint:∀ n,IntegrableOn (F n) (Ioi 0):=fun n =>
    (hasMellin_add_inv_sq ((n+1:ℕ):ℝ) (by positivity) s hs (by linarith)).1
  have hnorm:=summable_integral_norm_mellin_inv_sq s hs hs1
  have heq:EqOn (fun t => ∑' n,F n t)
      (fun t:ℝ => (t:ℂ) ^ (s - 1) *
        (deriv Complex.digamma (t:ℂ) - (t:ℂ)⁻¹ ^ 2)) (Ioi 0) :=
    fun t ht => (hasSum_mellin_trigamma_kernel s t ht).tsum_eq
  constructor
  · exact IntegrableOn.congr_fun (integrable_tsum_of_integral_norm hint hnorm)
      heq measurableSet_Ioi
  · change (∫ t:ℝ in Ioi 0,(t:ℂ) ^ (s - 1) *
        (deriv Complex.digamma (t:ℂ) - (t:ℂ)⁻¹ ^ 2))=_
    rw [<- setIntegral_congr_fun measurableSet_Ioi heq]
    exact (hasSum_integral_of_summable_integral_norm hint hnorm).unique
      (hasSum_mellin_inv_sq_integrals s hs hs1)
end SIC
end
end
section -- SICs.SpecialFunctions.Mellin.TrigammaInversion
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology
namespace SIC
private lemma verticalIntegrable_Gamma (σ:ℝ) (hσ:0 < σ) :
    VerticalIntegrable Complex.Gamma σ:=by
  have hcont:Continuous (fun y:ℝ => Complex.Gamma (σ+y*I)):=by
    apply continuous_iff_continuousAt.mpr
    intro y
    apply (analyticAt_Gamma_of_re_pos _ (by simpa using hσ)).continuousAt.comp
    fun_prop
  apply ((integrable_inv_sq_add_sq σ hσ.ne').const_mul (Real.Gamma (σ+2))).mono'
    hcont.aestronglyMeasurable
  filter_upwards with y
  have h:=norm_Gamma_le_div_norm_sq (σ+y*I) (by simpa using hσ)
  rw [Complex.sq_norm] at h
  simpa [Complex.normSq_apply,div_eq_mul_inv,pow_two] using h
private lemma continuous_zeta_mul_Gamma_vertical (σ:ℝ)
    (hσ2:σ < 2) (hσ1:σ ≠ 1) :
    Continuous (fun y:ℝ => riemannZeta (2 - (σ+y*I)) *
      Complex.Gamma (2 - (σ+y*I))):=by
  apply continuous_iff_continuousAt.mpr
  intro y
  have hz:2 - ((σ:ℂ)+y*I) ≠ 1:=by
    intro h
    have:=congrArg Complex.re h
    simp at this
    exact hσ1 (by linarith)
  apply ContinuousAt.mul
  · apply (differentiableAt_riemannZeta hz).continuousAt.comp
      (f:=fun y:ℝ => 2 - ((σ:ℂ)+y*I))
    fun_prop
  · apply (analyticAt_Gamma_of_re_pos _ (by simp;linarith)).continuousAt.comp
    fun_prop
theorem verticalIntegrable_trigamma_mellin (σ:ℝ)
    (hσ:0 < σ) (hσ2:σ < 2) (hσ1:σ ≠ 1) :
    VerticalIntegrable
      (fun s => riemannZeta (2 - s)*Complex.Gamma s*Complex.Gamma (2 - s)) σ:=by
  obtain ⟨C,hC⟩:=exists_norm_completedRiemannZeta_vertical_le (2 - σ)
    (by linarith) (by intro h;apply hσ1;linarith)
  have hint:=(verticalIntegrable_Gamma σ hσ).mul_bdd
    (continuous_zeta_mul_Gamma_vertical σ hσ2 hσ1).aestronglyMeasurable
    (c:=C*gammaZetaBound (2 - σ)) (by
      filter_upwards with y
      have hb:=norm_zeta_mul_Gamma_le (2 - (σ+y*I)) (by simp;linarith)
      simp only [sub_re,re_ofNat,add_re,ofReal_re,mul_re,I_re,mul_zero,
        ofReal_im,I_im,zero_mul,sub_zero,add_zero] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right (hC _ (by simp))
        (gammaZetaBound_nonneg (by linarith))))
  simpa only [VerticalIntegrable,mul_left_comm,mul_comm,mul_assoc] using hint
private lemma continuousAt_trigamma_of_re_pos (s:ℂ) (hs:0 < s.re) :
    ContinuousAt (deriv Complex.digamma) s :=
  (analyticAt_digamma_of_re_pos s hs).deriv.continuousAt
theorem mellinInv_trigamma_sub_inv_sq (σ:ℝ) (hσ:0 < σ) (hσ1:σ < 1)
    (t:ℝ) (ht:0 < t) :
    mellinInv σ (fun s => riemannZeta (2 - s)*Complex.Gamma s*Complex.Gamma (2 - s)) t =
      deriv Complex.digamma (t:ℂ) - (t:ℂ)⁻¹ ^ 2:=by
  let f:ℝ -> ℂ:=fun x => deriv Complex.digamma (x:ℂ) - (x:ℂ)⁻¹ ^ 2
  have hline (y:ℝ):mellin f (σ+y*I) =
      riemannZeta (2 - (σ+y*I))*Complex.Gamma (σ+y*I) *
        Complex.Gamma (2 - (σ+y*I)) :=
    (hasMellin_trigamma_sub_inv_sq _ (by simpa using hσ) (by simpa using hσ1)).2
  have hvertical:VerticalIntegrable (mellin f) σ:=by
    simpa only [VerticalIntegrable,hline] using
      verticalIntegrable_trigamma_mellin σ hσ (by linarith) (ne_of_lt hσ1)
  have hcont:ContinuousAt f t :=
    ((continuousAt_trigamma_of_re_pos _ (by simpa using ht)).comp
      Complex.continuous_ofReal.continuousAt).sub
        ((Complex.continuous_ofReal.continuousAt.inv₀
          (Complex.ofReal_ne_zero.mpr ht.ne')).pow 2)
  convert (postTransparency:=.default) mellinInv_mellin_eq σ f ht
    (hasMellin_trigamma_sub_inv_sq (σ:ℂ) (by simpa) (by simpa)).1 hvertical hcont using 1
  simp only [mellinInv,hline]
private lemma norm_trigamma_mellin_le_completed (s:ℂ) (hs:0 < s.re) (hs2:s.re < 2) :
    ‖riemannZeta (2 - s)*Complex.Gamma s*Complex.Gamma (2 - s)‖ <=
      ‖completedRiemannZeta (2 - s)‖ *
        (gammaZetaBound (2 - s.re)*Real.Gamma (s.re+2)) / ‖s‖ ^ 2:=by
  have hz:=norm_zeta_mul_Gamma_le (2 - s) (by simp;linarith)
  have hzr:(2 - s).re=2 - s.re:=by simp
  rw [hzr] at hz
  calc
    _=‖riemannZeta (2 - s)*Complex.Gamma (2 - s)‖*‖Complex.Gamma s‖:=by
      rw [<- norm_mul];congr 1;ring
    _ <= ‖completedRiemannZeta (2 - s)‖*gammaZetaBound (2 - s.re) *
        (Real.Gamma (s.re+2) / ‖s‖ ^ 2) :=
      mul_le_mul hz (norm_Gamma_le_div_norm_sq s hs) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (gammaZetaBound_nonneg (by linarith)))
    _=_:=by ring
private lemma exists_gammaZetaBound_mul_Gamma_le (a b:ℝ) (ha:0 < a) (hb:b < 2) :
    ∃ C:ℝ,0 ≤ C /\ ∀ x ∈ Icc a b,
      gammaZetaBound (2 - x)*Real.Gamma (x+2) <= C:=by
  have hc:ContinuousOn (fun x:ℝ => gammaZetaBound (2 - x)*Real.Gamma (x+2))
      (Icc a b):=by
    apply ContinuousOn.mul
    · exact continuousOn_gammaZetaBound.comp (by fun_prop)
        (fun x hx => show -1 < 2 - x by linarith [hx.2])
    · exact Real.differentiableOn_Gamma_Ioi.continuousOn.comp (by fun_prop)
        (fun x hx => show 0 < x+2 by linarith [hx.1])
  obtain ⟨C,hC⟩:=isCompact_Icc.bddAbove_image hc
  exact ⟨max C 0,le_max_right _ _,fun x hx =>
    (hC (mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩
private lemma one_add_im_sq_le_two_norm_sq (s:ℂ) (hs:1 <= |s.im|) :
    1+s.im ^ 2 <= 2*‖s‖ ^ 2:=by
  have him:1 <= s.im ^ 2:=by nlinarith [sq_abs s.im,sq_nonneg (|s.im| - 1)]
  rw [Complex.sq_norm,Complex.normSq_apply]
  nlinarith [sq_nonneg s.re]
theorem exists_norm_trigamma_mellin_le (a b:ℝ) (ha:0 < a) (hb:b < 2) :
    ∃ C:ℝ,0 ≤ C /\ ∀ s:ℂ,a ≤ s.re -> s.re ≤ b -> 1 ≤ |s.im| ->
      ‖riemannZeta (2 - s)*Complex.Gamma s*Complex.Gamma (2 - s)‖ <=
        C / (1+s.im ^ 2):=by
  obtain ⟨Cz,hCz0,hCz⟩:=exists_norm_completedRiemannZeta_strip_le (2 - b) (2 - a)
  obtain ⟨Cg,hCg0,hCg⟩:=exists_gammaZetaBound_mul_Gamma_le a b ha hb
  refine ⟨2*Cz*Cg,by positivity,fun s hsa hsb hsi => ?_⟩
  have hs:0 < s.re:=ha.trans_le hsa
  have hn:0 < ‖s‖ ^ 2:=sq_pos_of_pos (norm_pos_iff.mpr (by intro h;simp [h] at hs))
  have hC:‖completedRiemannZeta (2 - s)‖ <= Cz :=
    hCz _ (by simp;linarith) (by simp;linarith) (by simpa)
  have hG:0 <= gammaZetaBound (2 - s.re)*Real.Gamma (s.re+2) :=
    mul_nonneg (gammaZetaBound_nonneg (by linarith)) (Real.Gamma_pos_of_pos (by linarith)).le
  calc
    _ <= ‖completedRiemannZeta (2 - s)‖ *
        (gammaZetaBound (2 - s.re)*Real.Gamma (s.re+2)) / ‖s‖ ^ 2 :=
      norm_trigamma_mellin_le_completed s hs (by linarith)
    _ <= Cz*Cg / ‖s‖ ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul hC (hCg _ ⟨hsa,hsb⟩) hG hCz0) hn.le
    _ <= 2*Cz*Cg / (1+s.im ^ 2):=by
      rw [div_le_div_iff₀ hn (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (one_add_im_sq_le_two_norm_sq s hsi)
        (mul_nonneg hCz0 hCg0)]
theorem tendsto_integral_trigamma_mellin_horizontal
    (a b:ℝ) (ha:0 < a) (hb:b < 2) (hab:a <= b) (t:ℝ) (ht:0 < t) :
    Tendsto (fun y:ℝ => ∫ x:ℝ in a..b,
      riemannZeta (2 - (x+y*I))*Complex.Gamma (x+y*I) *
        Complex.Gamma (2 - (x+y*I))*(t:ℂ) ^ (-(x+y*I)))
      (cocompact ℝ) (𝓝 0):=by
  obtain ⟨C,_,hC⟩:=exists_norm_trigamma_mellin_le a b ha hb
  apply tendsto_integral_horizontal_mul_cpow
    (fun s => riemannZeta (2 - s)*Complex.Gamma s*Complex.Gamma (2 - s)) a b C _ t ht
  intro s hs hsi
  rw [uIcc_of_le hab] at hs
  exact hC s hs.1 hs.2 hsi
private lemma tendsto_two_sub_nhds_ne_one:Tendsto (fun s:ℂ => 2 - s) (𝓝[≠] 1) (𝓝[≠] 1):=by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h:Tendsto (fun s:ℂ => 2 - s) (𝓝 (1:ℂ)) (𝓝 (2 - 1:ℂ)) :=
      tendsto_const_nhds.sub tendsto_id
    convert (postTransparency:=.default) h.mono_left nhdsWithin_le_nhds using 1
    norm_num
  · filter_upwards [self_mem_nhdsWithin] with s hs
    change s ≠ 1 at hs
    change 2 - s ≠ 1
    intro h
    apply hs
    linear_combination -h
theorem tendsto_trigamma_mellin_residue (t:ℝ) (ht:0 < t) :
    Tendsto (fun s:ℂ => (s - 1)*(riemannZeta (2 - s)*Complex.Gamma s *
      Complex.Gamma (2 - s)*(t:ℂ) ^ (-s))) (𝓝[≠] 1) (𝓝 (-(t:ℂ)⁻¹)):=by
  have hc:ContinuousAt (fun s:ℂ => Complex.Gamma s*Complex.Gamma (2 - s) *
      (t:ℂ) ^ (-s)) 1:=by
    apply ContinuousAt.mul
    · apply ContinuousAt.mul
      · exact Complex.continuousAt_Gamma_one
      · apply (analyticAt_Gamma_of_re_pos _ (by norm_num)).continuousAt.comp
        fun_prop
    · apply (continuousAt_const_cpow (Complex.ofReal_ne_zero.mpr ht.ne')).comp
      fun_prop
  have h:=((riemannZeta_residue_one.comp tendsto_two_sub_nhds_ne_one).neg).mul
    (hc.tendsto.mono_left nhdsWithin_le_nhds)
  convert (postTransparency:=.default) h using 1
  · funext s
    simp only [Function.comp_apply]
    ring
  · norm_num [Complex.cpow_neg_one]
theorem differentiableAt_trigamma_mellin_kernel (s:ℂ)
    (hs:0 < s.re) (hs2:s.re < 2) (hs1:s ≠ 1) (t:ℝ) (ht:0 < t) :
    DifferentiableAt ℂ (fun s => riemannZeta (2 - s)*Complex.Gamma s *
      Complex.Gamma (2 - s)*(t:ℂ) ^ (-s)) s:=by
  have hz:2 - s ≠ 1:=by intro h;apply hs1;linear_combination -h
  have hd:DifferentiableAt ℂ (fun s:ℂ => 2 - s) s :=
    (differentiableAt_const (2:ℂ)).sub differentiableAt_id
  exact (((differentiableAt_riemannZeta hz).comp s hd).mul
    (analyticAt_Gamma_of_re_pos s hs).differentiableAt |>.mul
      ((analyticAt_Gamma_of_re_pos (2 - s) (by simp;linarith)).differentiableAt.comp s hd)).mul
    (differentiableAt_id.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr ht.ne')))
private lemma mellinInv_trigamma_shift (a b:ℝ)
    (ha:0 < a) (ha1:a < 1) (hb1:1 < b) (hb:b < 2) (t:ℝ) (ht:0 < t) :
    mellinInv a (fun s => riemannZeta (2 - s)*Complex.Gamma s*Complex.Gamma (2 - s)) t =
      mellinInv b (fun s => riemannZeta (2 - s)*Complex.Gamma s*Complex.Gamma (2 - s)) t +
        (t:ℂ)⁻¹:=by
  have h:=mellinInv_eq_add_of_double_pole
    (fun s => riemannZeta (2 - s)*Complex.Gamma s*Complex.Gamma (2 - s))
    a b 1 0 (-(t:ℂ)⁻¹) ha1 hb1 t ht
    (fun s hsa hsb hs1 => by
      simpa using differentiableAt_trigamma_mellin_kernel s
        (ha.trans_le hsa) (hsb.trans_lt hb) (by simpa using hs1) 1 zero_lt_one)
    (by simpa using tendsto_trigamma_mellin_residue t ht)
    (verticalIntegrable_trigamma_mellin a ha (by linarith) ha1.ne)
    (verticalIntegrable_trigamma_mellin b (by linarith) hb hb1.ne')
    (tendsto_integral_trigamma_mellin_horizontal a b ha hb (by linarith) t ht)
  linear_combination -h
theorem trigamma_sub_inv_sq_eq_mellinInv_add_inv (σ:ℝ) (hσ1:1 < σ) (hσ2:σ < 2)
    (t:ℝ) (ht:0 < t) :
    deriv Complex.digamma (t:ℂ) - (t:ℂ)⁻¹ ^ 2 =
      mellinInv σ (fun s => riemannZeta (2 - s)*Complex.Gamma s*Complex.Gamma (2 - s)) t +
        (t:ℂ)⁻¹:=by
  rw [<- mellinInv_trigamma_sub_inv_sq (1 / 2) (by norm_num) (by norm_num) t ht]
  exact mellinInv_trigamma_shift (1 / 2) σ (by norm_num) (by norm_num) hσ1 hσ2 t ht
end SIC
end
end
section -- SICs.SpecialFunctions.Mellin.DigammaInversion
noncomputable section
open Complex Real Filter MeasureTheory Set
open scoped Topology
namespace SIC
public def digammaMellinTransform (s:ℂ):ℂ :=
  -riemannZeta (1 - s)*Complex.Gamma s*Complex.Gamma (1 - s)
private lemma integral_trigamma_add_one (t:ℝ) (ht:0 < t) :
    (∫ x:ℝ in 0..t,deriv Complex.digamma ((x:ℂ)+1)) =
      Complex.digamma t+(t:ℂ)⁻¹+Real.eulerMascheroniConstant:=by
  have ha (x:ℝ) (hx:x ∈ uIcc 0 t) :
      AnalyticAt ℂ Complex.digamma ((x:ℂ)+1):=by
    rw [uIcc_of_le ht.le] at hx
    apply analyticAt_digamma_of_re_pos
    simp only [add_re,ofReal_re,one_re]
    linarith [hx.1]
  have hd (x:ℝ) (hx:x ∈ uIcc 0 t) :
      HasDerivAt (fun x:ℝ => Complex.digamma ((x:ℂ)+1))
        (deriv Complex.digamma ((x:ℂ)+1)) x:=by
    simpa using ((ha x hx).differentiableAt.hasDerivAt.comp (x:ℂ)
      ((hasDerivAt_id (x:ℂ)).add_const 1)).comp_ofReal
  have hc:ContinuousOn (fun x:ℝ => deriv Complex.digamma ((x:ℂ)+1)) (uIcc 0 t) :=
    fun x hx => ((ha x hx).deriv.continuousAt.comp
      (f:=fun x:ℝ => (x:ℂ)+1) (by fun_prop)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable,
    Complex.ofReal_zero,zero_add,Complex.digamma_one,
    Complex.digamma_apply_add_one _ (fun n hn => by
      have:=congrArg Complex.re hn
      simp at this
      have:=Nat.cast_nonneg (α:=ℝ) n
      linarith)]
  ring
private lemma mellinInv_digamma_translate (σ:ℝ) (hσ:σ ≠ 0)
    (t:ℝ) (ht:0 < t) :
    (t:ℂ)*mellinInv (σ+1) (fun s =>
      (riemannZeta (2 - s)*Complex.Gamma s*Complex.Gamma (2 - s)) / (1 - s)) t =
      mellinInv σ digammaMellinTransform t:=by
  simp only [mellinInv,smul_eq_mul,Complex.real_smul]
  rw [mul_left_comm,<- integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  have hs:(σ:ℂ)+y*I ≠ 0:=by
    intro h
    have:=congrArg Complex.re h
    exact hσ (by simpa using this)
  have he:((σ+1:ℝ):ℂ)+y*I=((σ:ℂ)+y*I)+1:=by
    push_cast
    ring
  rw [he,show (2:ℂ) - (((σ:ℂ)+y*I)+1)=1 - ((σ:ℂ)+y*I) by ring,
    Complex.Gamma_add_one _ hs,
    show -(((σ:ℂ)+y*I)+1)=-((σ:ℂ)+y*I)+(-1) by ring,
    Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne'),Complex.cpow_neg_one]
  unfold digammaMellinTransform
  rw [show (1:ℂ) - (((σ:ℂ)+y*I)+1)=-((σ:ℂ)+y*I) by ring]
  field_simp [hs,Complex.ofReal_ne_zero.mpr ht.ne']
theorem mellinInv_digamma_add_inv (σ:ℝ) (hσ:-1 < σ) (hσ0:σ < 0)
    (t:ℝ) (ht:0 < t) :
    mellinInv σ digammaMellinTransform t =
      Complex.digamma t+(t:ℂ)⁻¹+Real.eulerMascheroniConstant:=by
  rw [<- mellinInv_digamma_translate σ hσ0.ne t ht,
    <- integral_mellinInv_zero_to (by linarith:σ+1 < 1)
      (verticalIntegrable_trigamma_mellin (σ+1) (by linarith) (by linarith)
        (by linarith)) t ht,
    <- integral_trigamma_add_one t ht]
  apply intervalIntegral.integral_congr_ae
  filter_upwards with x hx
  rw [uIoc_of_le ht.le] at hx
  rw [mellinInv_trigamma_sub_inv_sq _ (by linarith) (by linarith) x hx.1,
    deriv_digamma_add_one_of_re_pos _ (by simpa using hx.1)]
private lemma differentiableAt_Gamma_of_neg_one_lt (s:ℂ) (hs:-1 < s.re)
    (hs0:s ≠ 0):DifferentiableAt ℂ Complex.Gamma s:=by
  apply Complex.differentiableAt_Gamma
  intro n hn
  cases n with
  | zero => exact hs0 (by simpa using hn)
  | succ n =>
    have:=congrArg Complex.re hn
    simp only [Nat.cast_add,Nat.cast_one,neg_re,add_re,natCast_re,one_re] at this
    have:=Nat.cast_nonneg (α:=ℝ) n
    linarith
theorem differentiableAt_digammaMellinTransform (s:ℂ) (hs:-1 < s.re)
    (hs2:s.re < 2) (hs0:s ≠ 0) (hs1:s ≠ 1) :
    DifferentiableAt ℂ digammaMellinTransform s:=by
  have hz:1 - s ≠ 1:=by intro h;apply hs0;linear_combination -h
  have hd:DifferentiableAt ℂ (fun s:ℂ => 1 - s) s :=
    differentiableAt_id.const_sub 1
  exact (((differentiableAt_riemannZeta hz).comp s hd).neg.mul
    (differentiableAt_Gamma_of_neg_one_lt s hs hs0)).mul
      ((differentiableAt_Gamma_of_neg_one_lt (1 - s) (by simp;linarith)
        (sub_ne_zero.mpr hs1.symm)).comp s hd)
theorem exists_norm_digammaMellinTransform_le (a b:ℝ) (ha:-1 < a) (hb:b < 2) :
    ∃ C:ℝ,0 ≤ C /\ ∀ s:ℂ,a ≤ s.re -> s.re ≤ b -> 1 ≤ |s.im| ->
      ‖digammaMellinTransform s‖ <= C / (1+s.im ^ 2):=by
  obtain ⟨Cg,hCg0,hCg⟩:=exists_norm_Gamma_le a b ha
  obtain ⟨Cz,hCz0,hCz⟩:=exists_norm_zeta_mul_Gamma_le (1 - b) (1 - a) (by linarith)
  refine ⟨Cg*Cz,mul_nonneg hCg0 hCz0,fun s hsa hsb hsi => ?_⟩
  have hz:‖riemannZeta (1 - s)*Complex.Gamma (1 - s)‖ <= Cz / (1+s.im ^ 2):=by
    simpa using hCz (1 - s) (by simp;linarith) (by simp;linarith) (by simpa)
  calc
    _=‖Complex.Gamma s‖*‖riemannZeta (1 - s)*Complex.Gamma (1 - s)‖:=by
      simp [digammaMellinTransform,mul_comm,mul_left_comm]
    _ <= Cg*(Cz / (1+s.im ^ 2)) :=
      mul_le_mul (hCg s hsa hsb hsi) hz (norm_nonneg _) hCg0
    _=_:=by ring
theorem verticalIntegrable_digammaMellinTransform (σ:ℝ) (hσ:-1 < σ)
    (hσ2:σ < 2) (hσ0:σ ≠ 0) (hσ1:σ ≠ 1) :
    VerticalIntegrable digammaMellinTransform σ:=by
  obtain ⟨C,_,hC⟩:=exists_norm_digammaMellinTransform_le σ σ hσ hσ2
  apply verticalIntegrable_of_quadratic_decay digammaMellinTransform σ C
  · apply continuous_iff_continuousAt.mpr
    intro y
    apply (differentiableAt_digammaMellinTransform (σ+y*I)
      (by simpa) (by simpa) (by
        intro h;apply hσ0;simpa using congrArg Complex.re h) (by
        intro h;apply hσ1;simpa using congrArg Complex.re h)).continuousAt.comp
      (f:=fun y:ℝ => (σ:ℂ)+y*I)
    fun_prop
  · intro y hy
    simpa using hC (σ+y*I) (by simp) (by simp) (by simpa)
theorem digammaMellinTransform_regularized_zero (s:ℂ) (hs:s ≠ 0) (t:ℝ) :
    s ^ 2*(digammaMellinTransform s*(t:ℂ) ^ (-s)) =
      riemannZeta₁ (1 - s)*Complex.Gamma (s+1)*Complex.Gamma (1 - s) *
        (t:ℂ) ^ (-s):=by
  have h:1 - s ≠ 1:=by intro h;apply hs;linear_combination -h
  rw [digammaMellinTransform,riemannZeta_eq_inv_sub_mul h,Complex.Gamma_add_one s hs]
  rw [show (1:ℂ) - s - 1=-s by ring]
  field_simp
theorem hasDerivAt_digammaMellinTransform_regularized_zero (t:ℝ) (ht:0 < t) :
    HasDerivAt (fun s:ℂ => riemannZeta₁ (1 - s)*Complex.Gamma (s+1) *
      Complex.Gamma (1 - s)*(t:ℂ) ^ (-s))
      (-(Real.eulerMascheroniConstant:ℂ) - Real.log t) 0:=by
  have hz:HasDerivAt riemannZeta₁ (Real.eulerMascheroniConstant:ℂ) (1 - 0):=by
    simpa using (differentiable_riemannZeta₁ 1).hasDerivAt
  have hg₁:HasDerivAt Complex.Gamma (deriv Complex.Gamma 1) ((0:ℂ)+1):=by
    simpa using Complex.differentiableAt_Gamma_one.hasDerivAt
  have hg₂:HasDerivAt Complex.Gamma (deriv Complex.Gamma 1) (1 - (0:ℂ)):=by
    simpa using Complex.differentiableAt_Gamma_one.hasDerivAt
  have hp:=(hasDerivAt_id (0:ℂ)).neg.const_cpow
    (Or.inl (Complex.ofReal_ne_zero.mpr ht.ne'))
  convert! (((hz.comp 0 ((hasDerivAt_id (0:ℂ)).const_sub 1)).mul
    (hg₁.comp 0 ((hasDerivAt_id (0:ℂ)).add_const 1))).mul
    (hg₂.comp 0 ((hasDerivAt_id (0:ℂ)).const_sub 1))).mul hp using 1
  simp [Complex.ofReal_log ht.le]
  ring
theorem tendsto_digammaMellinTransform_residue_zero (t:ℝ) (ht:0 < t) :
    Tendsto (fun s:ℂ => s *
      (digammaMellinTransform s*(t:ℂ) ^ (-s) - 1 / s ^ 2))
      (𝓝[≠] 0) (𝓝 (-(Real.eulerMascheroniConstant:ℂ) - Real.log t)):=by
  apply (hasDerivAt_digammaMellinTransform_regularized_zero t ht).tendsto_slope.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0:s ≠ 0:=hs
  simp only [slope,vsub_eq_sub,smul_eq_mul,sub_zero,zero_add,neg_zero,
    riemannZeta₁_one,Complex.Gamma_one,Complex.cpow_zero,mul_one]
  rw [<- digammaMellinTransform_regularized_zero s hs0 t]
  field_simp
theorem tendsto_digammaMellinTransform_residue_one (t:ℝ) (ht:0 < t) :
    Tendsto (fun s:ℂ => (s - 1)*digammaMellinTransform s*(t:ℂ) ^ (-s))
      (𝓝[≠] 1) (𝓝 (-(t:ℂ)⁻¹ / 2)):=by
  have hz:ContinuousAt (fun s:ℂ => riemannZeta (1 - s)) 1 :=
    (differentiableAt_riemannZeta (by norm_num:(1:ℂ) - 1 ≠ 1)).continuousAt.comp
      (f:=fun s:ℂ => 1 - s) (by fun_prop)
  have hg:ContinuousAt (fun s:ℂ => Complex.Gamma (2 - s)) 1:=by
    apply (show ContinuousAt Complex.Gamma (2 - (1:ℂ)) by
      rw [show (2:ℂ) - 1=1 by norm_num]
      exact Complex.continuousAt_Gamma_one).comp
        (f:=fun s:ℂ => 2 - s)
    fun_prop
  have hp:ContinuousAt (fun s:ℂ => (t:ℂ) ^ (-s)) 1 :=
    ContinuousAt.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr ht.ne'))
  have hh:=(((hz.mul Complex.continuousAt_Gamma_one).mul hg).mul hp).tendsto.mono_left
    (nhdsWithin_le_nhds (s:={(1:ℂ)}ᶜ))
  simp only [Pi.mul_apply,sub_self,riemannZeta_zero,Complex.Gamma_one,
    show (2:ℂ) - 1=1 by norm_num,mul_one,Complex.cpow_neg_one] at hh
  convert! hh.congr' ?_ using 1
  · congr 1
    ring
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs1:s ≠ 1:=hs
  dsimp only [Pi.mul_apply]
  rw [show (2:ℂ) - s=(1 - s)+1 by ring,
    Complex.Gamma_add_one _ (sub_ne_zero.mpr hs1.symm),digammaMellinTransform]
  ring
theorem tendsto_integral_digammaMellinTransform_horizontal (a b:ℝ)
    (ha:-1 < a) (hb:b < 2) (hab:a <= b) (t:ℝ) (ht:0 < t) :
    Tendsto (fun y:ℝ => ∫ x:ℝ in a..b,
      digammaMellinTransform (x+y*I)*(t:ℂ) ^ (-(x+y*I)))
      (cocompact ℝ) (𝓝 0):=by
  obtain ⟨C,_,hC⟩:=exists_norm_digammaMellinTransform_le a b ha hb
  apply tendsto_integral_horizontal_mul_cpow
    digammaMellinTransform a b C _ t ht
  intro s hs hsi
  rw [uIcc_of_le hab] at hs
  exact hC s hs.1 hs.2 hsi
private lemma mellinInv_digamma_shift_zero (a b:ℝ)
    (ha:-1 < a) (ha0:a < 0) (hb0:0 < b) (hb:b < 1) (t:ℝ) (ht:0 < t) :
    mellinInv b digammaMellinTransform t=mellinInv a digammaMellinTransform t +
      (-(Real.eulerMascheroniConstant:ℂ) - Real.log t):=by
  apply mellinInv_eq_add_of_double_pole digammaMellinTransform a b 0 1 _ ha0 hb0 t ht
  · intro s hsa hsb hs0
    apply differentiableAt_digammaMellinTransform s (by linarith) (by linarith)
      (by simpa using hs0)
    intro h
    have:=congrArg Complex.re h
    simp only [one_re] at this
    linarith
  · simpa using tendsto_digammaMellinTransform_residue_zero t ht
  · exact verticalIntegrable_digammaMellinTransform a ha (by linarith) ha0.ne (by linarith)
  · exact verticalIntegrable_digammaMellinTransform b (by linarith) (by linarith) hb0.ne' hb.ne
  · exact tendsto_integral_digammaMellinTransform_horizontal a b ha (by linarith)
      (by linarith) t ht
private lemma mellinInv_digamma_shift_one (a b:ℝ)
    (ha:0 < a) (ha1:a < 1) (hb1:1 < b) (hb:b < 2) (t:ℝ) (ht:0 < t) :
    mellinInv b digammaMellinTransform t=mellinInv a digammaMellinTransform t -
      (t:ℂ)⁻¹ / 2:=by
  rw [sub_eq_add_neg,<- neg_div]
  apply mellinInv_eq_add_of_double_pole digammaMellinTransform a b 1 0 _ ha1 hb1 t ht
  · intro s hsa hsb hs1
    apply differentiableAt_digammaMellinTransform s (by linarith) (by linarith)
      _ (by simpa using hs1)
    intro h
    simp [h] at hsa
    linarith
  · simpa [mul_assoc] using tendsto_digammaMellinTransform_residue_one t ht
  · exact verticalIntegrable_digammaMellinTransform a (by linarith) (by linarith) ha.ne' ha1.ne
  · exact verticalIntegrable_digammaMellinTransform b (by linarith) hb (by linarith) hb1.ne'
  · exact tendsto_integral_digammaMellinTransform_horizontal a b (by linarith) hb
      (by linarith) t ht
theorem mellinInv_digamma_sub_log_add_half_inv (σ:ℝ) (hσ1:1 < σ) (hσ2:σ < 2)
    (t:ℝ) (ht:0 < t) :
    mellinInv σ digammaMellinTransform t =
      Complex.digamma t - Complex.log t+(t:ℂ)⁻¹ / 2:=by
  rw [mellinInv_digamma_shift_one (1 / 2) σ (by norm_num) (by norm_num) hσ1 hσ2 t ht,
    mellinInv_digamma_shift_zero (-(1 / 2)) (1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) t ht,
    mellinInv_digamma_add_inv (-(1 / 2)) (by norm_num) (by norm_num) t ht,
    Complex.ofReal_log ht.le]
  ring
end SIC
end
end
section -- SICs.SpecialFunctions.Mellin.Summation
noncomputable section
open Complex MeasureTheory
namespace SIC
private lemma hasSum_nat_add_one_cpow_neg (s:ℂ) (hs:1 < s.re) :
    HasSum (fun n:ℕ => (((n+1:ℕ):ℂ) ^ (-s))) (riemannZeta s):=by
  have hsum:=(summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  simpa only [Complex.cpow_neg,one_div,Nat.cast_add,Nat.cast_one] using hsum.hasSum
private lemma summable_nat_add_one_rpow_neg (σ:ℝ) (hσ:1 < σ) :
    Summable (fun n:ℕ => (((n+1:ℕ):ℝ) ^ (-σ))):=by
  exact (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith))
private lemma norm_riemannZeta_vertical_le (σ:ℝ) (hσ:1 < σ) (y:ℝ) :
    ‖riemannZeta ((σ:ℂ)+y*I)‖ <=
      ∑' n:ℕ,(((n+1:ℕ):ℝ) ^ (-σ)):=by
  have hs:1 < ((σ:ℂ)+y*I).re:=by simpa using hσ
  rw [<- (hasSum_nat_add_one_cpow_neg _ hs).tsum_eq]
  have hn (n:ℕ):‖(((n+1:ℕ):ℂ) ^ (-((σ:ℂ)+y*I)))‖ =
      ((n+1:ℕ):ℝ) ^ (-σ):=by
    rw [<- Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    simp
  simpa only [hn] using norm_tsum_le_tsum_norm
    ((summable_nat_add_one_rpow_neg σ hσ).congr (fun n => (hn n).symm))
theorem verticalIntegrable_riemannZeta_mul {F:ℂ -> ℂ} {σ:ℝ}
    (hσ:1 < σ) (hF:VerticalIntegrable F σ) :
    VerticalIntegrable (fun s => riemannZeta s*F s) σ:=by
  have hc:Continuous (fun y:ℝ => riemannZeta ((σ:ℂ)+y*I)):=by
    apply continuous_iff_continuousAt.mpr
    intro y
    have hs:(σ:ℂ)+y*I ≠ 1:=by
      intro h
      have:=congrArg Complex.re h
      simp only [add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,
        zero_mul,sub_self,add_zero,one_re] at this
      linarith
    exact (differentiableAt_riemannZeta hs).continuousAt.comp
      (f:=fun y:ℝ => (σ:ℂ)+y*I) (by fun_prop)
  simpa only [VerticalIntegrable,mul_comm] using
    hF.mul_bdd hc.aestronglyMeasurable
      (Filter.Eventually.of_forall (norm_riemannZeta_vertical_le σ hσ))
private lemma integrable_mellinInv_kernel {F:ℂ -> ℂ} {σ:ℝ}
    (hF:VerticalIntegrable F σ) (t:ℝ) (ht:0 < t) :
    Integrable (fun y:ℝ => (t:ℂ) ^ (-((σ:ℂ)+y*I))*F (σ+y*I)):=by
  simpa only [VerticalIntegrable,mul_comm] using verticalIntegrable_mul_cpow hF t ht
private lemma integral_norm_mellinInv_kernel (F:ℂ -> ℂ) (σ t:ℝ) (ht:0 < t) :
    (∫ y:ℝ,‖(t:ℂ) ^ (-((σ:ℂ)+y*I))*F (σ+y*I)‖) =
      t ^ (-σ)*∫ y:ℝ,‖F (σ+y*I)‖:=by
  simp only [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ht,neg_re,add_re,
    ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,zero_mul,sub_self,add_zero]
  exact integral_const_mul _ _
private lemma summable_integral_norm_mellinInv_nat_mul (F:ℂ -> ℂ) (σ:ℝ)
    (hσ:1 < σ) (t:ℝ) (ht:0 < t) :
    Summable (fun n:ℕ => ∫ y:ℝ,
      ‖((((n+1:ℕ):ℝ)*t:ℝ):ℂ) ^ (-((σ:ℂ)+y*I))*F (σ+y*I)‖):=by
  have h:=(summable_nat_add_one_rpow_neg σ hσ).mul_right
    (t ^ (-σ)*∫ y:ℝ,‖F (σ+y*I)‖)
  apply h.congr
  intro n
  rw [integral_norm_mellinInv_kernel F σ _ (mul_pos (by positivity) ht),
    Real.mul_rpow (by positivity) ht.le,mul_assoc]
private lemma hasSum_mellinInv_nat_mul_kernel (F:ℂ -> ℂ) (s:ℂ) (hs:1 < s.re)
    (t:ℝ) (ht:0 < t) :
    HasSum (fun n:ℕ =>
      ((((n+1:ℕ):ℝ)*t:ℝ):ℂ) ^ (-s)*F s)
      ((t:ℂ) ^ (-s)*(riemannZeta s*F s)):=by
  have hterm (n:ℕ) :
      ((((n+1:ℕ):ℝ)*t:ℝ):ℂ) ^ (-s)*F s =
        (((n+1:ℕ):ℂ) ^ (-s))*((t:ℂ) ^ (-s)*F s):=by
    rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (by positivity) ht.le]
    simp only [Complex.ofReal_natCast,mul_assoc]
  simpa only [mul_assoc,mul_left_comm,mul_comm] using
    ((hasSum_nat_add_one_cpow_neg s hs).mul_right ((t:ℂ) ^ (-s)*F s)).congr_fun hterm
theorem hasSum_mellinInv_nat_mul {F:ℂ -> ℂ} {σ:ℝ}
    (hσ:1 < σ) (hF:VerticalIntegrable F σ) (t:ℝ) (ht:0 < t) :
    HasSum (fun n:ℕ => mellinInv σ F (((n+1:ℕ):ℝ)*t))
      (mellinInv σ (fun s => riemannZeta s*F s) t):=by
  have h:=hasSum_integral_of_summable_integral_norm
    (fun n:ℕ => integrable_mellinInv_kernel hF (((n+1:ℕ):ℝ)*t)
      (mul_pos (by positivity) ht))
    (summable_integral_norm_mellinInv_nat_mul F σ hσ t ht)
  have heq (y:ℝ):=(hasSum_mellinInv_nat_mul_kernel F (σ+y*I)
    (by simpa using hσ) t ht).tsum_eq
  simp_rw [heq] at h
  simpa only [mellinInv,smul_eq_mul,Complex.real_smul] using
    h.mul_left ((1 / (2*Real.pi):ℝ):ℂ)
end SIC
end
end

namespace WZ_SM1
open scoped Classical Topology
public def m1 : Prop := type_of% @SIC.hasSum_mellinInv_nat_mul
end WZ_SM1

section
namespace OMA.R_wp_zauner_s_conjecture_R2_H2_R1
def H1 : Prop := WZ_SM1.m1
def H2 : Prop := WZ_SM1.m1 → WZ_SM0.m0 → ∀ d : ℕ, 2 ≤ d → ∀ [NeZero d], ∃ φ : ZMod d → ℂ, OMA.S_wp_zauner_s_conjecture.herm d φ φ = 1 ∧ ∀ a b : ZMod d × ZMod d, a ≠ b → ‖OMA.S_wp_zauner_s_conjecture.herm d (OMA.S_wp_zauner_s_conjecture.displace d a.1 a.2 φ) (OMA.S_wp_zauner_s_conjecture.displace d b.1 b.2 φ)‖ ^ 2 = 1 / ((d : ℝ) + 1)
theorem main : H1 → H2 → OMA.R_wp_zauner_s_conjecture_R2.H2 :=
  fun h1 h2 => h2 h1
end OMA.R_wp_zauner_s_conjecture_R2_H2_R1
end
