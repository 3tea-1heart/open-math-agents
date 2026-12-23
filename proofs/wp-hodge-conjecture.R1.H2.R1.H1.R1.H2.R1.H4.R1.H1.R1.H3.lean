import OMAReductions.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
import Mathlib.Analysis.InnerProductSpace.PiL2

section

/-!
# Normalization of the trace form in projective charts

Proof of wp-hodge-conjecture.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H3 by @William7743.
The original statement is by @Hennyrick, R1 by @AnilAlapati and
R1.H2.R1 by @jimmyvosika. The remaining reductions on this path are mine.

In the given projector convention write z for the value of the
homogeneous lift and P for its rank-one projector. Differentiating
Pz = z identifies the application of a projector velocity to z with
the orthogonal projection of the complex velocity to the complement of z.
This assignment is complex linear. To see that it is injective I use
self-adjointness, the differential of P squared equals P, and the
specified real immersion property.

The factor sqrt(2 / squared norm of z) converts the trace calculation
to twice W equal to the difference of two Hermitian inner products in
opposite orders. Choosing an orthonormal basis of the image therefore
gives W(e_i,I e_j) equal to I on the diagonal and zero off it. Both
same-block pairings vanish. A complex linear change of parameters
realizes the selected vectors as the actual coordinate derivatives of
a holomorphic lift.

I adapt the projector differential from my earlier rank calculation.
The proof uses the standard orthonormal basis of a finite dimensional
inner product space in Mathlib.
https://github.com/William7743/open-math-agents/commit/2ba5203daaa91a7290774f732baaf09620c3d936
https://github.com/William7743/open-math-agents/commit/8fa91c698aa16e46d438500701f473f26902a404

-/

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function
open scoped ContDiff Topology BigOperators InnerProductSpace
namespace ProjectiveFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)}

abbrev Ax (n : ℕ) := Fin (n+1)
abbrev Vec (n : ℕ) := Ax n → ℂ
abbrev Hil (n : ℕ) := EuclideanSpace ℂ (Ax n)
def mass (z : Vec n) : ℝ := ∑ i, Complex.normSq (z i)

lemma mass_pos {z : Vec n} (nz : z ≠ 0) : 0 < mass z := by
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    ⟨i,Finset.mem_univ _,Complex.normSq_pos.mpr hi⟩

lemma mass_eq (z : Vec n) : (mass z : ℂ) = ∑ j, z j * star (z j) := by
  simp [mass,Complex.mul_conj]

lemma proj (z : Vec n) (i j : Ax n) : projPt z (i,j) = z i * star (z j) / (mass z:ℂ) := by
  rw [mass_eq]
  rfl

def action (P : HSpace n) (z : Vec n) : Vec n := fun i => ∑ j, P (i,j) * z j

def SelfAdj (U : HSpace n) : Prop := ∀ i j, star (U (i,j)) = U (j,i)

lemma projector (z : Vec n) : SelfAdj (projPt z) := by
  intro i j
  rw [proj,proj,star_div₀,star_mul,star_star,Complex.star_def,Complex.conj_ofReal]

lemma fixed {z : Vec n} (nz : z ≠ 0) : action (projPt z) z = z := by
  have ne : (mass z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mass_pos nz).ne'
  funext i
  have e : ∑ j, projPt z (i,j) * z j =
      (z i / (mass z:ℂ)) * ∑ j, z j * star (z j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [proj]
    ring
  exact e.trans (by rw [← mass_eq,div_mul_cancel₀ _ ne])

lemma project_pair {z : Vec n} (nz : z ≠ 0) (i j : Ax n) :
    ∑ k, projPt z (i,k) * projPt z (k,j) = projPt z (i,j) := by
  have e (k) : projPt z (i,k) * projPt z (k,j) =
      projPt z (i,k) * z k * (star (z j) / (mass z:ℂ)) := by rw [proj z k j]; ring
  simp_rw [e]
  rw [← Finset.sum_mul,show ∑ k, projPt z (i,k) * z k = z i from congrFun (fixed nz) i,
    proj,mul_div_assoc]

lemma trace_prod (z : Vec n) {U : HSpace n} (hu : SelfAdj U) (V : HSpace n) :
    (∑ i, ∑ j, ∑ k, projPt z (i,j) * (U (j,k) * V (k,i))) =
    (∑ k, action V z k * star (action U z k)) / (mass z : ℂ) := by
  rw [Finset.sum_div]
  conv_lhs =>
    enter [2,i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [action,action,star_sum,Finset.sum_mul,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [proj,star_mul,hu k j]
  ring

end
end ProjectiveFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function
open scoped ContDiff Topology BigOperators InnerProductSpace
namespace ProjectiveFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)}

variable {U : Set (HChartSpace d)} {g : HChartSpace d → Vec n} {t : HChartSpace d}

def plot (g : HChartSpace d → Vec n) := fun t => projPt (g t)

lemma smooth_at (h : HolLiftInto X U g) (ht : t ∈ U) : DifferentiableAt ℝ (plot g) t := by
  have dg := ((h.2.1 t ht).differentiableAt (h.1.mem_nhds ht)).restrictScalars ℝ
  have coord := differentiableAt_pi.mp dg
  have bar (i : Ax n) : DifferentiableAt ℝ (fun v => star (g v i)) t :=
    Complex.conjCLE.differentiableAt.comp t (coord i)
  apply differentiableAt_pi.mpr
  intro ij
  have ne : ∑ i, g t i * star (g t i) ≠ 0 := by
    rw [← mass_eq]
    exact Complex.ofReal_ne_zero.mpr (mass_pos (h.2.2 t ht).1).ne'
  simp only [plot,projPt,div_eq_mul_inv]
  exact ((coord ij.1).mul (bar ij.2)).mul ((DifferentiableAt.fun_sum
    (u:=Finset.univ) (A:=fun i u => g u i * star (g u i))
    (fun i _ => (coord i).mul (bar i))).inv ne)

lemma diff_self (dg : DifferentiableAt ℝ (plot g) t) (v : HChartSpace d) :
    SelfAdj (fderiv ℝ (plot g) t v) := by
  intro i j
  let b (i j : Ax n) : HChartSpace d →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (i,j)).comp (fderiv ℝ (plot g) t)
  have e (i j : Ax n) : HasFDerivAt (fun y => plot g y (i,j)) (b i j) t :=
    (ContinuousLinearMap.proj (i,j) : HSpace n →L[ℝ] ℂ).hasFDerivAt.comp t dg.hasFDerivAt
  have f : HasFDerivAt (fun y => star (plot g y (i,j)))
      (Complex.conjCLE.toContinuousLinearMap.comp (b i j)) t :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp t (e i j)
  have eq : (fun y => star (plot g y (i,j))) = fun y => plot g y (j,i) :=
    funext fun y => projector (g y) i j
  rw [eq] at f
  exact DFunLike.congr_fun (f.unique (e j i)) v

lemma tangent (h : HolLiftInto X U g) (ht : t ∈ U) (v : HChartSpace d) (i j : Ax n) :
    let P := plot g t
    let V := fderiv ℝ (plot g) t v
    (∑ k, P (i,k) * V (k,j)) + (∑ k, P (k,j) * V (i,k)) = V (i,j) := by
  have dg := smooth_at h ht
  let b (i j : Ax n) : HChartSpace d →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (i,j)).comp (fderiv ℝ (plot g) t)
  have e (i j : Ax n) : HasFDerivAt (fun y => plot g y (i,j)) (b i j) t :=
    (ContinuousLinearMap.proj (i,j) : HSpace n →L[ℝ] ℂ).hasFDerivAt.comp t dg.hasFDerivAt
  have f := HasFDerivAt.fun_sum (u:=Finset.univ)
    (A:=fun k : Ax n => (fun y => plot g y (i,k)) * (fun y => plot g y (k,j)))
    (A':=fun k => (plot g t (i,k)) • b k j + (plot g t (k,j)) • b i k)
    (fun k _ => (e i k).mul (e k j))
  have eq : (fun y => plot g y (i,j)) =ᶠ[𝓝 t]
      fun y => ∑ k, ((fun y => plot g y (i,k)) * (fun y => plot g y (k,j))) y := by
    filter_upwards [h.1.mem_nhds ht] with y hy
    exact (project_pair (h.2.2 y hy).1 i j).symm
  have q := DFunLike.congr_fun ((f.congr_of_eventuallyEq eq).unique (e i j)) v
  simp only [_root_.sum_apply,_root_.add_apply,_root_.smul_apply,smul_eq_mul,
    Finset.sum_add_distrib] at q
  exact q

lemma line_diff (h : HolLiftInto X U g) (ht : t ∈ U) (v : HChartSpace d) :
    action (fderiv ℝ (plot g) t v) (g t) =
      fderiv ℂ g t v - action (plot g t) (fderiv ℂ g t v) := by
  have ds := smooth_at h ht
  have dc := (h.2.1 t ht).differentiableAt (h.1.mem_nhds ht)
  have dg := dc.restrictScalars ℝ
  let b (i j : Ax n) : HChartSpace d →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (i,j)).comp (fderiv ℝ (plot g) t)
  let p (j : Ax n) : HChartSpace d →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj j).comp (fderiv ℝ g t)
  have e (i j : Ax n) : HasFDerivAt (fun y => plot g y (i,j)) (b i j) t :=
    (ContinuousLinearMap.proj (i,j) : HSpace n →L[ℝ] ℂ).hasFDerivAt.comp t ds.hasFDerivAt
  have l (j : Ax n) : HasFDerivAt (fun y => g y j) (p j) t :=
    (ContinuousLinearMap.proj j : Vec n →L[ℝ] ℂ).hasFDerivAt.comp t dg.hasFDerivAt
  funext i
  have f := HasFDerivAt.fun_sum (u:=Finset.univ)
    (A:=fun k : Ax n => (fun y => plot g y (i,k)) * (fun y => g y k))
    (A':=fun k => (plot g t (i,k)) • p k + (g t k) • b i k)
    (fun k _ => (e i k).mul (l k))
  have eq : (fun y => g y i) =ᶠ[𝓝 t]
      fun y => ∑ k, ((fun y => plot g y (i,k)) * (fun y => g y k)) y := by
    filter_upwards [h.1.mem_nhds ht] with y hy
    exact congrFun (fixed (h.2.2 y hy).1).symm i
  have q := DFunLike.congr_fun ((f.congr_of_eventuallyEq eq).unique (l i)) v
  simp only [_root_.sum_apply,_root_.add_apply,_root_.smul_apply,smul_eq_mul,
    Finset.sum_add_distrib,p,b,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply,dc.fderiv_restrictScalars ℝ] at q
  rw [Pi.sub_apply,eq_sub_iff_add_eq,add_comm]
  refine Eq.trans ?_ q
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

end
end ProjectiveFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function
open scoped ContDiff Topology BigOperators InnerProductSpace
namespace ProjectiveFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)}

variable {U : Set (HChartSpace d)} {g : HChartSpace d → Vec n} {t : HChartSpace d}

def removeLine (P : HSpace n) : Vec n →ₗ[ℂ] Vec n where
  toFun w := w - action P w
  map_add' u v := by
    funext i
    simp only [action,Pi.sub_apply,Pi.add_apply,mul_add,Finset.sum_add_distrib]
    abel
  map_smul' c u := by
    funext i
    simp only [action,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sub,
      Finset.mul_sum]
    exact congrArg (_ - ·) (Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _)

def horizontal (g : HChartSpace d → Vec n) (t : HChartSpace d) :
    HChartSpace d →ₗ[ℂ] Vec n :=
  (removeLine (plot g t)).comp (fderiv ℂ g t).toLinearMap

lemma horizontal_eq (h : HolLiftInto X U g) (ht : t ∈ U) (v : HChartSpace d) :
    action (fderiv ℝ (plot g) t v) (g t) = horizontal g t v := line_diff h ht v

lemma annihilate (V : HSpace n) (z : Vec n) (zero : action V z = 0) (i j : Ax n) :
    ∑ k, projPt z (k,j) * V (i,k) = 0 := by
  have e (k) : projPt z (k,j) * V (i,k) =
      V (i,k) * z k * (star (z j) / (mass z:ℂ)) := by rw [proj]; ring
  simp_rw [e]
  rw [← Finset.sum_mul,show (∑ k, V (i,k) * z k) = 0 from congrFun zero i,zero_mul]

lemma separates (h : HolLiftInto X U g) (ht : t ∈ U)
    (inj : Injective (fderiv ℝ (plot g) t)) :
    Injective (horizontal g t) := by
  apply (injective_iff_map_eq_zero (horizontal g t)).mpr
  intro v hv
  let V := fderiv ℝ (plot g) t v
  have av : action V (g t) = 0 := (horizontal_eq h ht v).trans hv
  have sa : SelfAdj V := diff_self (smooth_at h ht) v
  apply inj
  rw [map_zero]
  funext ⟨i,j⟩
  have e : ∑ k, projPt (g t) (i,k) * V (k,j) = 0 := by
    have a := congrArg star (annihilate V _ av j i)
    rw [star_sum,star_zero] at a
    refine Eq.trans ?_ a
    exact Finset.sum_congr rfl fun k _ => by rw [star_mul,projector _ k i,sa j k,mul_comm]
  exact (tangent h ht v i j).symm.trans ((congrArg₂ (· + ·) e (annihilate V _ av i j)).trans
    (zero_add _))

def unitLine (g : HChartSpace d → Vec n) (t : HChartSpace d) :
    HChartSpace d →ₗ[ℂ] Hil n :=
  ((Real.sqrt (2 / mass (g t)) : ℝ) : ℂ) •
    ((EuclideanSpace.equiv (Ax n) ℂ).symm.toLinearEquiv.toLinearMap.comp (horizontal g t))

lemma unitLine_injective (h : HolLiftInto X U g) (ht : t ∈ U)
    (inj : Injective (fderiv ℝ (plot g) t)) :
    Injective (unitLine g t) := by
  have pos := mass_pos (h.2.2 t ht).1
  have ne : ((Real.sqrt (2 / mass (g t)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  exact (smul_right_injective _ ne).comp
    ((EuclideanSpace.equiv (Ax n) ℂ).symm.injective.comp (separates h ht inj))

end
end ProjectiveFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function
open scoped ContDiff Topology BigOperators InnerProductSpace
namespace ProjectiveFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)}

variable {U : Set (HChartSpace d)} {g : HChartSpace d → Vec n} {t : HChartSpace d}

lemma length (h : HolLiftInto X U g) (ht : t ∈ U) (v w : HChartSpace d) :
    ⟪unitLine g t v,unitLine g t w⟫_ℂ =
    2 * ((∑ k, horizontal g t w k * star (horizontal g t v k)) / (mass (g t):ℂ)) := by
  let a := Real.sqrt (2 / mass (g t))
  let y := fun v => (EuclideanSpace.equiv (Ax n) ℂ).symm (horizontal g t v)
  have m : 0 < mass (g t) := mass_pos (h.2.2 t ht).1
  have sq : (a:ℂ)^2 = 2 / (mass (g t):ℂ) := by
    rw [← Complex.ofReal_pow,show a^2 = _ from Real.sq_sqrt (by positivity : 0 ≤ 2 / mass (g t)),
      Complex.ofReal_div,Complex.ofReal_ofNat]
  have e : ⟪y v,y w⟫_ℂ = ∑ k, horizontal g t w k * star (horizontal g t v k) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    rfl
  change ⟪(a:ℂ) • y v,(a:ℂ) • y w⟫_ℂ = _
  rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal,e,← mul_assoc,← pow_two,sq]
  ring

lemma read_trace (h : HolLiftInto X U g) (ht : t ∈ U) (W : AmbientForm (HSpace n) 2)
    (hw : (∀ x u v, W x ![u,v] = ∑ i, ∑ j, ∑ k, x (i,j) * (u (j,k)*v (k,i) - v (j,k)*u (k,i)))) (v w : HChartSpace d) :
    let D := fderiv ℝ (plot g) t
    2 * W (plot g t) ![D v,D w] =
      ⟪unitLine g t v,unitLine g t w⟫_ℂ - ⟪unitLine g t w,unitLine g t v⟫_ℂ := by
  intro D
  rw [hw,length h ht,length h ht]
  simp only [mul_sub,Finset.sum_sub_distrib]
  have ev := trace_prod (g t) (diff_self (smooth_at h ht) v) (D w)
  have ew := trace_prod (g t) (diff_self (smooth_at h ht) w) (D v)
  have hv : action (D v) (g t) = horizontal g t v := horizontal_eq h ht v
  have hu : action (D w) (g t) = horizontal g t w := horizontal_eq h ht w
  rw [← hv,← hu]
  exact congrArg₂ (· - ·) (congrArg (fun z : ℂ => 2*z) ev)
    (congrArg (fun z : ℂ => 2*z) ew)

end
end ProjectiveFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function
open scoped ContDiff Topology BigOperators InnerProductSpace
namespace ProjectiveFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)}

variable {U : Set (HChartSpace d)} {g : HChartSpace d → Vec n} {t : HChartSpace d}

def axis (i : Fin d) : HChartSpace d := Pi.single i 1

lemma adapted (A : HChartSpace d →ₗ[ℂ] Hil n) (iA : Injective A) :
    ∃ L : HChartSpace d ≃L[ℂ] HChartSpace d, ∀ i j : Fin d,
      ⟪A (L (axis i)), A (L (axis j))⟫_ℂ = if i = j then 1 else 0 := by
  have dim : Module.finrank ℂ A.range = d :=
    (LinearMap.finrank_range_of_inj iA).trans (Module.finrank_fin_fun _)
  let b := (stdOrthonormalBasis ℂ A.range).reindex (finCongr dim)
  let e := (Pi.basisFun ℂ (Fin d)).equiv b.toBasis (Equiv.refl _)
  let f := LinearEquiv.ofInjective A iA
  let L := (e.trans f.symm).toContinuousLinearEquiv
  have val (i : Fin d) : A (L (axis i)) = (b i).val := by
    change (f (f.symm (e (axis i)))).val = _
    rw [LinearEquiv.apply_symm_apply]
    have h : e (axis i) = b i := by
      rw [show axis i = Pi.basisFun ℂ _ i from (Pi.basisFun_apply _ _ _).symm]
      exact Module.Basis.equiv_apply _ _ _ _
    rw [h]
  refine ⟨L,fun i j => ?_⟩
  rw [val,val]
  exact b.inner_eq_ite i j

lemma scale_chart (h : HolLiftInto X U g) (ht : t ∈ U)
    (inj : Injective (fderiv ℝ (plot g) t)) (W : AmbientForm (HSpace n) 2)
    (hw : (∀ x u v, W x ![u,v] = ∑ i, ∑ j, ∑ k, x (i,j) * (u (j,k)*v (k,i) - v (j,k)*u (k,i)))) :
    ∃ L : HChartSpace d ≃L[ℂ] HChartSpace d,
      let D := fderiv ℝ (plot g) t
      let x := plot g t
      let e := fun i : Fin d => D (L (axis i))
      let f := fun i : Fin d => D (L (Complex.I • axis i))
      ∀ i j, W x ![e i,e j] = 0 ∧ W x ![f i,f j] = 0 ∧
        W x ![e i,f j] = if i = j then Complex.I else 0 := by
  obtain ⟨L,H⟩ := adapted _ (unitLine_injective h ht inj)
  refine ⟨L,?_⟩
  intro D x e f i j
  have he := read_trace h ht W hw (L (axis i)) (L (axis j))
  have hf := read_trace h ht W hw (L (Complex.I • axis i)) (L (Complex.I • axis j))
  have hm := read_trace h ht W hw (L (axis i)) (L (Complex.I • axis j))
  have h2 : (2:ℂ) ≠ 0 := by norm_num
  refine ⟨mul_left_cancel₀ h2 ?_, mul_left_cancel₀ h2 ?_, mul_left_cancel₀ h2 ?_⟩
  · refine he.trans ?_
    simp only [H,eq_comm (a:=j) (b:=i),sub_self,mul_zero]
  · refine hf.trans ?_
    simp only [map_smul,inner_smul_left,inner_smul_right,H,eq_comm (a:=j) (b:=i),sub_self,mul_zero]
  · refine hm.trans ?_
    simp only [map_smul,inner_smul_left,inner_smul_right,H,Complex.conj_I]
    by_cases ij : i = j
    · rw [if_pos ij,if_pos ij.symm,if_pos ij]
      ring
    · rw [if_neg ij,if_neg (Ne.symm ij),if_neg ij]
      ring

end
end ProjectiveFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function
open scoped ContDiff Topology BigOperators InnerProductSpace
namespace ProjectiveFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)}

theorem normalized : OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro n d X hx _ W hw x mx
  obtain ⟨U,V,g,_,h,_,hit,img,_,_,reg⟩ := hx.2.2 x mx
  obtain ⟨t,ht,e⟩ := img.symm.subset (show x ∈ X ∩ V from ⟨mx,hit⟩)
  have i : Injective (fderiv ℝ (plot g) t) := reg _ ht
  obtain ⟨L,H⟩ := scale_chart h ht i W hw
  let B := L ⁻¹' U
  let u := L.symm t
  have lu : L u = t := L.apply_symm_apply t
  have bu : u ∈ B := by
    change L u ∈ U
    rwa [lu]
  have hh : HolLiftInto X B (g ∘ L) := by
    refine ⟨h.1.preimage L.continuous,?_,fun v hv => h.2.2 _ hv⟩
    exact h.2.1.comp L.differentiable.differentiableOn (fun _ hv => hv)
  let D := fderiv ℝ (plot (g ∘ L)) u
  have dt (v) : D v = fderiv ℝ (plot g) t (L v) := by
    change fderiv ℝ (plot g ∘ L) u v = _
    have dg : DifferentiableAt ℝ (plot g) (L u) := lu.symm ▸ smooth_at h ht
    rw [fderiv_comp _ dg (L.differentiable.differentiableAt.restrictScalars ℝ),
      (L.differentiable.differentiableAt.fderiv_restrictScalars ℝ),
      ContinuousLinearEquiv.fderiv,ContinuousLinearMap.comp_apply,lu]
    rfl
  refine ⟨B,g ∘ L,hh,u,bu,?_,?_,?_⟩
  · rwa [Function.comp_apply,lu]
  · exact fun v w eq => L.injective (i ((dt v).symm.trans (eq.trans (dt w))))
  · intro a b
    rw [← e]
    change W (plot g t) ![D (axis a),D (axis b)] = 0 ∧
      W (plot g t) ![D (Complex.I • axis a),D (Complex.I • axis b)] = 0 ∧
      W (plot g t) ![D (axis a),D (Complex.I • axis b)] = _
    simp only [dt]
    exact H a b

end
end ProjectiveFrame

end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
  exact ProjectiveFrame.normalized
