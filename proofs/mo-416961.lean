import OMAStatements.S_mo_416961

/-!
# Arc spaces are homotopy equivalent to path spaces, and jet projections are not proper

Source: https://mathoverflow.net/questions/416961
Credit: @Kay0k1
-/

namespace OMA.S_mo_416961

open PowerSeries MvPolynomial
open scoped PowerSeries.WithPiTopology

noncomputable section

variable {N : ℕ} {S : Set (MvPolynomial (Fin (N + 1)) ℂ)}

def evArc : C(Arcs S, Points S) where
  toFun := Quot.map
    (fun γ => ⟨fun i => PowerSeries.constantCoeff (γ.1 i), γ.2.1, fun f hf =>
      (comp_aeval_apply γ.1 (⟨PowerSeries.constantCoeff, fun _ => rfl⟩ : ℂ⟦X⟧ →ₐ[ℂ] ℂ) f).symm.trans
        (by rw [γ.2.2 f hf, map_zero])⟩)
    (fun _ _ ⟨u, hu⟩ => ⟨Units.map PowerSeries.constantCoeff.toMonoidHom u,
      fun i => (congrArg _ (hu i)).trans (map_mul ..)⟩)
  continuous_toFun := continuous_quot_map _ (.subtype_mk (continuous_pi fun i =>
    (WithPiTopology.continuous_constantCoeff ℂ).comp
      ((continuous_apply i).comp continuous_subtype_val)) _)

def constArc : C(Points S, Arcs S) where
  toFun := Quot.map
    (fun v => ⟨fun i => PowerSeries.C (v.1 i), by simpa using v.2.1, fun f hf =>
      (aeval_algebraMap_apply ℂ⟦X⟧ v.1 f).trans (by rw [v.2.2 f hf, map_zero])⟩)
    (fun _ _ ⟨c, hc⟩ => ⟨Units.map PowerSeries.C.toMonoidHom c,
      fun i => (congrArg _ (hc i)).trans (map_mul ..)⟩)
  continuous_toFun := continuous_quot_map _ (.subtype_mk (continuous_pi fun i =>
    (WithPiTopology.continuous_C (R := ℂ)).comp
      ((continuous_apply i).comp continuous_subtype_val)) _)

def scaleCone (s : ℂ) (γ : ArcCone S) : ArcCone S :=
  ⟨fun i => rescale s (γ.1 i), by
    simpa [rescale] using γ.2.1,
   fun f hf => by
    have h := comp_aeval_apply γ.1 (rescaleAlgHom s) f
    rw [γ.2.2 f hf, map_zero] at h
    simpa [MvPowerSeries.rescaleAlgHom_apply, rescale_eq] using h.symm⟩

def scaleArc (s : ℂ) : Arcs S → Arcs S :=
  Quot.map (scaleCone s) fun _ _ ⟨u, hu⟩ =>
    ⟨Units.map (rescale s).toMonoidHom u, fun i => (congrArg _ (hu i)).trans (map_mul ..)⟩

theorem continuous_scale :
    Continuous (fun p : unitInterval × Arcs S => scaleArc ((p.1 : ℝ) : ℂ) p.2) := by
  refine isQuotientMap_quot_mk.continuous_lift_prod_right ?_
  refine continuous_quot_mk.comp (.subtype_mk (continuous_pi fun i =>
    continuous_iff_continuousAt.2 fun p =>
      (WithPiTopology.tendsto_iff_coeff_tendsto _ _ _ _).2 fun n => ?_) _)
  simp only [coeff_rescale]
  exact (((Complex.continuous_ofReal.comp continuous_subtype_val).fst'.pow n).mul
    (((WithPiTopology.continuous_coeff ℂ n).comp
      ((continuous_apply i).comp continuous_subtype_val)).snd')).tendsto p

def arcEquiv : ContinuousMap.HomotopyEquiv (Arcs S) (Points S) where
  toFun := evArc
  invFun := constArc
  left_inv :=
    ⟨{ toFun := fun p => scaleArc ((p.1 : ℝ) : ℂ) p.2
       continuous_toFun := continuous_scale
       map_zero_left := Quot.ind fun _ => congrArg (Quot.mk _)
         (Subtype.ext (funext fun _ => RingHom.congr_fun rescale_zero _))
       map_one_left := Quot.ind fun _ => congrArg (Quot.mk _)
         (Subtype.ext (funext fun _ => RingHom.congr_fun rescale_one _)) }⟩
  right_inv := by
    rw [show (evArc (S := S)).comp constArc = .id _ from ContinuousMap.ext (Quot.ind fun _ => rfl)]

def pathEquiv (Y : Type) [TopologicalSpace Y] :
    ContinuousMap.HomotopyEquiv C(unitInterval, Y) Y where
  toFun := ⟨fun γ => γ 0, continuous_eval_const _⟩
  invFun := .const'
  left_inv :=
    ⟨{ toFun := fun p => p.2.comp (ContinuousMap.curry ⟨_, continuous_mul⟩ p.1)
       continuous_toFun := continuous_snd.compCM (by fun_prop)
       map_zero_left := fun γ => ContinuousMap.ext fun x => congrArg γ (zero_mul x)
       map_one_left := fun γ => ContinuousMap.ext fun x => congrArg γ (one_mul x) }⟩
  right_inv := .refl _

/-! jets -/

variable {n m : ℕ} {T : Set (MvPolynomial (Fin n) ℂ)}

theorem taylor (p a : Fin n → ℂ) (f : MvPolynomial (Fin n) ℂ) :
    let g := aeval (fun i => Polynomial.C (p i) + Polynomial.C (a i) * Polynomial.X) f
    g.coeff 0 = aeval p f ∧ g.coeff 1 = ∑ i, aeval p (pderiv i f) * a i := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [Polynomial.coeff_C]
  | add f g hf hg => simp_all [add_mul, Finset.sum_add_distrib]
  | mul_X f j hf =>
    simp_all [mul_add, ← mul_assoc, Polynomial.mul_coeff_zero, pderiv_X, Pi.single_apply, apply_ite,
      add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    simp only [mul_comm, mul_left_comm, add_comm]

theorem fibre_noncompact (hm : 1 ≤ m) (p w : Fin n → ℂ) (hp : ∀ f ∈ T, aeval p f = 0)
    (hw : ∀ f ∈ T, ∑ i, aeval p (pderiv i f) * w i = 0) (hw0 : w ≠ 0) (K : Set (Jets T m))
    (hK : {c : Jets T m | ∀ i, c.1 i 0 = p i} ⊆ K) : ¬ IsCompact K := by
  intro h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hw0
  have hm' : Fin.last m ≠ 0 := by simp [Fin.ext_iff]; omega
  refine (h.image (((continuous_apply_apply i (Fin.last m)).comp continuous_subtype_val).div_const (w i))).ne_univ
    (Set.eq_univ_of_forall fun z => ⟨⟨fun i => Pi.single 0 (p i) + Pi.single (Fin.last m) (z * w i),
      fun f hf l hl => ?_⟩, hK fun j => by simp [hm'.symm], by simp [hm', show w i ≠ 0 from hi]⟩)
  obtain ⟨d, hd⟩ : Polynomial.X ^ 2 ∣
      aeval (fun i => Polynomial.C (p i) + Polynomial.C (z * w i) * Polynomial.X) f :=
    Polynomial.X_pow_dvd_iff.2 fun k hk => by
      obtain ⟨h0, h1⟩ := taylor p (fun i => z * w i) f
      interval_cases k
      · rw [h0, hp f hf]
      · exact h1.trans (by simp only [mul_left_comm _ z, ← Finset.mul_sum, hw f hf, mul_zero])
  have e := congrArg (Polynomial.aeval (PowerSeries.X ^ m : ℂ⟦X⟧)) hd
  rw [comp_aeval_apply] at e
  simp [Pi.single_apply, add_mul, Finset.sum_add_distrib, apply_ite (PowerSeries.C (R := ℂ))] at e ⊢
  rw [e, ← pow_mul]
  exact PowerSeries.X_pow_dvd_iff.1 (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) l
    (Nat.lt_succ_of_le hl)

end

end OMA.S_mo_416961

open scoped PowerSeries.WithPiTopology in
theorem OMA.solution : type_of% @OMA.S_mo_416961.main := by
  refine ⟨fun N S => ⟨⟨OMA.S_mo_416961.arcEquiv,
      fun γ v hv => congrArg (Quot.mk _) (Subtype.ext (funext fun i => (hv i).symm)),
      fun v γ hγ => congrArg (Quot.mk _) (Subtype.ext (funext fun i => (hγ i).symm))⟩,
      ⟨OMA.S_mo_416961.pathEquiv _⟩, ⟨OMA.S_mo_416961.arcEquiv.trans (OMA.S_mo_416961.pathEquiv _).symm⟩⟩,
    fun n m S p w hm hp hw hw0 => ?_⟩
  have h := OMA.S_mo_416961.fibre_noncompact hm p w hp hw hw0
  exact ⟨h _ subset_rfl, fun _ => h _ (Set.subset_univ _) isCompact_univ,
    fun π hπ hproper => h _ (fun c hc => Subtype.ext (funext fun i => (hπ c i).trans (hc i)))
      (hproper.isCompact_preimage (isCompact_singleton (x := ⟨p, hp⟩)))⟩
