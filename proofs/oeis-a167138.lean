import OMAStatements.S_oeis_a167138
import Mathlib.Algebra.MonoidAlgebra.Basic

namespace OMA.LogMoments

open PowerSeries OMA.S_oeis_a167138
open scoped PowerSeries

lemma deriv_log_unit : derivative ℂ (log ℂ) * (1+X) = 1 := by
  rw [mul_add, mul_one, deriv_log]
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_mk]
  | succ n => simp [coeff_succ_mul_X,pow_succ]

-- Differentiate the Euler equation once to see that the solution is affine.
lemma exp_log : (exp ℂ).subst (log ℂ) = 1+X := by
  let F := (exp ℂ).subst (log ℂ)
  have h : derivative ℂ F * (1+X) = F := by
    simp only [F,derivative_subst HasSubst.log,derivative_exp,mul_assoc,deriv_log_unit,mul_one]
  have hc : constantCoeff F = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    unfold F
    rw [coeff_subst' HasSubst.log,finsum_eq_single _ 0]
    · simp [coeff_zero_eq_constantCoeff_apply]
    · intro d hd
      rw [coeff_zero_eq_constantCoeff_apply,map_pow,constantCoeff_log,zero_pow hd,smul_zero]
  have hd : derivative ℂ F = 1 := by
    apply derivative.ext
    · have e := congrArg (derivative ℂ) h
      rw [Derivation.leibniz,map_add,derivative_one,derivative_X,zero_add,smul_eq_mul,
        mul_one,smul_eq_mul,add_eq_left,mul_eq_zero] at e
      rw [derivative_one]
      exact e.resolve_left (fun h0 => by simpa using congrArg constantCoeff h0)
    · simpa [hc] using congrArg constantCoeff h
  exact h.symm.trans (by rw [hd,one_mul])

-- A finite integer combination of atoms k^n. Multiplication in the monoid algebra
-- sends a pair of atoms indexed by k and j to the atom indexed by k*j.
noncomputable def moment (n : ℕ) : MonoidAlgebra ℤ ℕ →ₐ[ℤ] ℂ :=
  MonoidAlgebra.lift ℤ ℂ ℕ
    { toFun := fun k => (k:ℂ)^n
      map_one' := by simp
      map_mul' := by intros; simp [mul_pow] }

noncomputable def moments (v : MonoidAlgebra ℤ ℕ) (n : ℕ) : ℂ := moment n v

lemma add_model (v w : MonoidAlgebra ℤ ℕ) :
    transform (moments (v+w)) = transform (moments v) + transform (moments w) := by
  have he : egf (moments (v+w)) = egf (moments v) + egf (moments w) := by
    ext n
    simp [moments,egf,add_div]
  simp only [transform,he,subst_add HasSubst.log]

lemma single_model (k : ℕ) (c : ℤ) :
    transform (moments (MonoidAlgebra.single k c)) =
    (c : PowerSeries ℂ) * (1+X)^k := by
  have he : egf (moments (MonoidAlgebra.single k c)) = (c : ℂ) • exp ℂ ^ k := by
    ext n
    rw [map_smul,exp_pow_eq_rescale_exp,coeff_rescale,coeff_exp]
    simp [moments,moment,MonoidAlgebra.lift_single,egf,zsmul_eq_mul,div_eq_mul_inv,mul_assoc]
  rw [transform,he,subst_smul HasSubst.log,subst_pow HasSubst.log,exp_log,Algebra.smul_def]
  simp

lemma poly_model (p : Polynomial ℤ) :
    ∃ v : MonoidAlgebra ℤ ℕ, transform (moments v) =
      p.eval₂ (Int.castRingHom (PowerSeries ℂ)) (1+X) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨v,hv⟩ := hp
    obtain ⟨w,hw⟩ := hq
    exact ⟨v+w, by rw [add_model,hv,hw,Polynomial.eval₂_add]⟩
  | monomial n c =>
    exact ⟨MonoidAlgebra.single n c, by simp [single_model,Polynomial.eval₂_monomial]⟩

lemma model_integral (v : MonoidAlgebra ℤ ℕ) : integralSeries (transform (moments v)) := by
  induction v using MonoidAlgebra.induction_linear with
  | zero => intro n; exact ⟨0, by simpa using congrArg (coeff n) (single_model 0 0)⟩
  | add v w hv hw =>
    intro n
    obtain ⟨a,ha⟩ := hv n
    obtain ⟨b,hb⟩ := hw n
    exact ⟨a+b, by rw [add_model,map_add,ha,hb]; simp⟩
  | single k c =>
    intro n
    refine ⟨c*(k.choose n), ?_⟩
    rw [single_model,← zsmul_eq_mul, map_zsmul]
    have he : (1+X : PowerSeries ℂ)^k = (((1 + Polynomial.X : Polynomial ℂ)^k : Polynomial ℂ) : PowerSeries ℂ) := by simp
    rw [he,Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]
    simp [zsmul_eq_mul]

def agree (N : ℕ) (F G : PowerSeries ℂ) : Prop := ∀ j < N, coeff j F = coeff j G

lemma agree_subst {N : ℕ} {F G u : PowerSeries ℂ} (hu : u.constantCoeff=0) (h : agree N F G) :
    agree N (F.subst u) (G.subst u) := by
  have horder := nat_le_order (F-G) N (fun j hj => by rw [map_sub,h j hj,sub_self])
  have hbound := horder.trans (le_order_subst_left' (φ:=F-G) hu)
  intro j hj
  have hz := coeff_of_lt_order j (lt_of_lt_of_le (by exact_mod_cast hj) hbound)
  simpa [subst_sub (.of_constantCoeff_zero' hu),sub_eq_zero] using hz

lemma agree_log {N : ℕ} {F G : PowerSeries ℂ} :
    agree N (F.subst (log ℂ)) (G.subst (log ℂ)) ↔ agree N F G := by
  refine ⟨?_,agree_subst constantCoeff_log⟩
  intro h
  have unit : IsUnit ((log ℂ).coeff 1) := by simp
  let u := (log ℂ).substInvOfIsUnit unit
  have h' := agree_subst (u:=u) (by simp [u]) h
  have hu : HasSubst u := HasSubst.substInvOfIsUnit _ _
  have he : (log ℂ).subst u = X := subst_substInvOfIsUnit_right _ constantCoeff_log unit
  simpa only [subst_comp_subst_apply HasSubst.log hu, he, X_subst] using h'

lemma agree_moments (N : ℕ) (L K : ℕ → ℂ) :
    agree N (transform L) (transform K) ↔ ∀ j < N, L j = K j := by
  rw [transform,transform,agree_log]
  simp only [agree,egf,coeff_mk]
  have hfact (n : ℕ) : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  simp [div_left_inj' (hfact _)]

-- Truncating an integral series and translating the polynomial by X-1 expresses
-- every finite prefix of its moments as a combination of the atoms.
lemma approximate (L : ℕ → ℂ) (h : integralSeries (transform L)) (N : ℕ) :
    ∃ v, ∀ j < N, L j = moments v j := by
  choose z hz using h
  let p := trunc N (mk z)
  obtain ⟨v,hv⟩ := poly_model (p.comp (Polynomial.X-1))
  refine ⟨v,(agree_moments N L _).mp ?_⟩
  rw [hv,Polynomial.eval₂_comp]
  simp only [Polynomial.eval₂_sub,Polynomial.eval₂_X,Polynomial.eval₂_one,add_sub_cancel_left]
  rw [← RingHom.ext_int (C.comp (Int.castRingHom ℂ)) (Int.castRingHom (PowerSeries ℂ)),
    ← Polynomial.eval₂_map,Polynomial.eval₂_C_X_eq_coe]
  intro j hj
  simpa [p,Polynomial.coeff_coe,Polynomial.coeff_map,coeff_trunc,hj] using hz j

end OMA.LogMoments

open OMA.LogMoments OMA.S_oeis_a167138

theorem OMA.solution : type_of% @OMA.S_oeis_a167138.main := by
  intro L h m _ n
  obtain ⟨v,hv⟩ := approximate L h (n+1)
  have hx : agree (n+1) (transform (fun j => L j ^m)) (transform (moments (v^m))) := by
    apply (agree_moments _ _ _).mpr
    intro j hj
    simp [hv j hj,moments]
  rw [hx n (by omega)]
  exact model_integral _ n
