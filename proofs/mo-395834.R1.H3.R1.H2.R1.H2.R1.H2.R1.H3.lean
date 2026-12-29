import OMAReductions.R_mo_395834_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-! Parametrizing an ambiently planar disk. Credit: @damred. The planar open-mapping proof and its supporting lemmas are reused from the merged same-tree proof #394540, by the same author. -/
namespace ActualFoldingGrid
end ActualFoldingGrid
namespace FoldedConvexVertex.RealSquareStock
end FoldedConvexVertex.RealSquareStock
namespace FoldedConvexVertex.RelativeAmbientFlow
end FoldedConvexVertex.RelativeAmbientFlow
namespace FoldedConvexVertex.RimSelector
end FoldedConvexVertex.RimSelector
namespace GenuineBufferedSolidCompression
end GenuineBufferedSolidCompression
namespace GenuineCrossingNumbers
end GenuineCrossingNumbers
namespace GenuineLocalSolidExtension
end GenuineLocalSolidExtension
namespace GenuineStarStockCompression
end GenuineStarStockCompression
namespace OriginalLevelSetRectangleDegree
end OriginalLevelSetRectangleDegree
namespace SpatialMaterialShears
end SpatialMaterialShears

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
/-- Fixed unit-speed angular coordinate (in turns) on the real stock plane. -/
def realStockTurn(s:ℝ):Plane:=Complex.orthonormalBasisOneI.repr (circleMap 0 1 (2*Real.pi*s-Real.pi))
theorem realStockTurn_full_coordinate :
    Continuous realStockTurn ∧ Function.Periodic realStockTurn 1 ∧
    (∀s,‖ realStockTurn s‖=1) ∧ (∀u:Plane,‖u‖=1  →  ∃s∈Icc (0:ℝ) 1,realStockTurn s=u) ∧
    ∀s t:ℝ,|s-t|<1 → realStockTurn s= realStockTurn t → s=t:=by
  let e:=Complex.orthonormalBasisOneI.repr
  have pp:0<2*Real.pi:=by positivity
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold realStockTurn;apply e.continuous.comp;unfold circleMap;fun_prop
  · intro s;unfold realStockTurn
    rw [show 2*Real.pi*(s+1)-Real.pi=(2*Real.pi*s-Real.pi)+2*Real.pi by ring,periodic_circleMap]
  · intro s;unfold realStockTurn;rw [e.norm_map]
    have q:=circleMap_mem_sphere (0:ℂ) (show (0:ℝ)≤1 by norm_num) (2*Real.pi*s-Real.pi)
    simpa [Metric.mem_sphere,dist_zero_right] using q
  · intro u n;let z:=e.symm u
    have zu:e z=u:=e.apply_symm_apply _
    have zn:‖z‖=1:=by rw [←e.norm_map z,zu];exact n
    let s:ℝ:=(z.arg+Real.pi)/(2*Real.pi)
    have sn:s∈Icc (0:ℝ) 1:=⟨div_nonneg (by linarith [Complex.neg_pi_lt_arg z]) pp.le,
      (div_le_one pp).mpr (by linarith [Complex.arg_le_pi z])⟩
    have ang:2*Real.pi*s-Real.pi=z.arg:=by dsimp [s];field_simp;ring
    have ez:=Complex.norm_mul_exp_arg_mul_I z
    rw [zn,Complex.ofReal_one,one_mul] at ez
    refine ⟨s,sn,?_⟩;change e (circleMap 0 1 (2*Real.pi*s-Real.pi))=u
    rw [ang,←zu];apply congrArg e;simpa only [circleMap,Complex.ofReal_one,zero_add,one_mul] using ez
  · intro s t st same
    have old:=e.injective same
    have dif: |(2*Real.pi*s-Real.pi)-(2*Real.pi*t-Real.pi)|<2*Real.pi:=by
      rw [show (2*Real.pi*s-Real.pi)-(2*Real.pi*t-Real.pi)=2*Real.pi*(s-t) by ring,abs_mul,abs_of_pos pp]
      nlinarith only [mul_lt_mul_of_pos_left st pp]
    have ang:=eq_of_circleMap_eq (by norm_num : (1:ℝ)≠0) dif old
    have zz:(2*Real.pi)*(s-t)=0:=by linarith only [ang]
    exact sub_eq_zero.mp ((mul_eq_zero.mp zz).resolve_left pp.ne')
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
/-- A logarithm of the starting material vector field transports along
any family of nonzero complex vectors on a possibly wild parameter set.
Only time is an interval; the contact set need not be locally connected. -/
theorem a_nonzero_material_vector_homotopy_transports_its_logarithm
    {X:Type*}[TopologicalSpace X](H:C(Time×X,ℂ))(nz:∀z,H z≠0)
    (A:C(X,ℂ))(first:∀x,Complex.exp (A x)=H (0,x)):
    ∃B:C(X,ℂ),∀x,Complex.exp (B x)=H (1,x):=by
  let G:C(Time×X,{z:ℂ // z≠0}):=⟨fun u=>⟨H u,nz u⟩,H.continuous.subtype_mk _⟩
  let cov:=Complex.isCoveringMap_exp
  have base(x:X):G (0,x)=(⟨Complex.exp (A x),Complex.exp_ne_zero _⟩:{z:ℂ // z≠0}):=Subtype.ext (first x).symm
  let L:=cov.liftHomotopy G A base
  let B:=fun x:X=>L (1,x)
  have bc:Continuous B:=L.continuous.comp (continuous_const.prodMk continuous_id)
  refine ⟨⟨B,bc⟩,?_⟩;intro x
  have eq:=congrFun (cov.liftHomotopy_lifts G A base) (1,x)
  exact congrArg Subtype.val eq
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
/-- The round planar disk, its rim, and its exterior have the three connectedness properties used below. The exterior proof parametrizes *every* outside point by its physical radius and material direction. -/
theorem round_material_disk_rim_and_outside_are_connected :
    IsPreconnected (closedBall (0:Plane) 1) ∧ IsConnected (sphere (0:Plane) 1)
      ∧ IsPreconnected (closedBall (0:Plane) 1)ᶜ:=by
  obtain ⟨turn,_,norms,sur,_⟩:=realStockTurn_full_coordinate
  let c:Time→Plane:=fun t=>realStockTurn t.val
  have cc:Continuous c:=turn.comp continuous_subtype_val
  have cr:range c=sphere (0:Plane) 1:=by
    ext x;constructor
    · rintro ⟨t,rfl⟩;exact mem_sphere.mpr (by rw [dist_zero_right];exact norms t.val)
    · intro h;obtain ⟨t,tm,eq⟩:=sur x (by simpa using mem_sphere.mp h)
      exact ⟨⟨t,tm⟩,eq⟩
  let g:Time×↥(Ioi (1:ℝ))→Plane:=fun z=>z.2.val • c z.1
  have gc:Continuous g:=(continuous_subtype_val.comp continuous_snd).smul (cc.comp continuous_fst)
  have gr:range g=(closedBall (0:Plane) 1)ᶜ:=by
    ext x;constructor
    · rintro ⟨⟨t,r⟩,rfl⟩;change ¬dist (r.val • c t) 0≤1
      rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (lt_trans zero_lt_one r.property)]
      change ¬r.val*‖realStockTurn t.val‖≤1
      rw [norms,mul_one];exact not_le.mpr r.property
    · intro h
      have n:1<‖x‖:=by have hh:=not_le.mp (show ¬dist x 0≤1 from h);simpa using hh
      have nz:‖x‖≠0:=(lt_trans zero_lt_one n).ne'
      let u:Plane:=‖x‖⁻¹ • x
      have un:‖u‖=1:=by simp [u,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),nz]
      obtain ⟨t,tm,eq⟩:=sur u un
      refine ⟨(⟨t,tm⟩,⟨‖x‖,n⟩),?_⟩
      change ‖x‖ • realStockTurn t=x
      rw [eq];simp [u,smul_smul,nz]
  refine ⟨isPreconnected_closedBall,cr ▸ isConnected_range cc,?_⟩
  letI : PreconnectedSpace (Ioi (1:ℝ)):=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioi
  rw [←gr];exact isPreconnected_range gc
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
abbrev stockPlaneUnitDisk:=↥(closedBall (0:Plane) 1)
abbrev stockPlaneUnitRim:=↥(sphere (0:Plane) 1)
def stockRimToModelDisk:C(stockPlaneUnitRim,stockPlaneUnitDisk):=
  ⟨fun x=>⟨x.val,sphere_subset_closedBall x.property⟩,continuous_subtype_val.subtype_mk _⟩
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section
def stockSquareCoordinates:Plane ≃ₜ ℝ×ℝ where
  toFun x:=(x 0,x 1)
  invFun x:=!₂[x.1,x.2]
  left_inv x:=by ext i;fin_cases i <;>rfl
  right_inv x:=by rfl
  continuous_toFun:=by fun_prop
  continuous_invFun:=by change Continuous (fun z:ℝ×ℝ=>WithLp.toLp 2 ![z.1,z.2]);fun_prop
end
end ActualFoldingGrid
end

section
namespace FoldedConvexVertex.RelativeAmbientFlow
open Set Filter Topology
open OMA.S_mo_395834
open scoped NNReal
noncomputable section
/-- The actual registered flat embedding, not an arbitrary abstract
three-dimensional equivalence. -/
def materialPlaneAndNormal:(Plane×ℝ)≃ₗ[ℝ]Space where
  toFun x:=!₂[x.1 0,x.1 1,x.2]
  invFun x:=(!₂[x 0,x 1],x 2)
  map_add' x y:=by ext j;fin_cases j <;>rfl
  map_smul' t x:=by ext j;fin_cases j <;>rfl
  left_inv x:=by
    rcases x with ⟨u,z⟩
    apply Prod.ext
    · ext j;fin_cases j <;>rfl
    · rfl
  right_inv x:=by ext j;fin_cases j <;>rfl
end
end FoldedConvexVertex.RelativeAmbientFlow
namespace FoldedConvexVertex.RelativeAmbientFlow
open Set
open scoped NNReal
open OMA.S_mo_395834
noncomputable section
end
end FoldedConvexVertex.RelativeAmbientFlow
end

section
open Set Topology Metric Filter OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
def stockMarkAntipode:C(stockPlaneUnitRim,stockPlaneUnitRim):=
  ⟨fun z=>⟨-z.val,by simpa only [mem_sphere,dist_zero_right,norm_neg] using z.property⟩,
    by apply Continuous.subtype_mk;exact continuous_subtype_val.neg⟩
theorem stockMarkAntipode_twice(z:stockPlaneUnitRim):stockMarkAntipode (stockMarkAntipode z)=z:=by
  apply Subtype.ext;exact neg_neg z.val
/-- An odd nonvanishing reading of the whole planar material circle cannot
have a continuous logarithm. The proof uses the intermediate value theorem
only, applied to the imaginary part of two opposite putative logarithms. -/
theorem an_odd_nowhere_vanishing_true_material_circle_reading_has_no_continuous_logarithm
    (F:stockPlaneUnitRim→ℂ)(non:∀z,F z≠0)(odd:∀z,F (stockMarkAntipode z) = -F z):
    ¬∃L:C(stockPlaneUnitRim,ℂ),∀z,Complex.exp (L z)=F z:=by
  rintro ⟨L,ex⟩
  let d(z:stockPlaneUnitRim):ℝ:=(L z).im-(L (stockMarkAntipode z)).im
  have ct:Continuous d:=(Complex.continuous_im.comp L.continuous).sub
    (Complex.continuous_im.comp (L.continuous.comp stockMarkAntipode.continuous))
  have neg(z:stockPlaneUnitRim):d (stockMarkAntipode z) = -d z:=by dsimp only [d];rw [stockMarkAntipode_twice];ring
  obtain ⟨w,wm⟩:=round_material_disk_rim_and_outside_are_connected.2.1.nonempty
  let p:stockPlaneUnitRim:=⟨w,wm⟩
  letI:PreconnectedSpace stockPlaneUnitRim:=Subtype.preconnectedSpace round_material_disk_rim_and_outside_are_connected.2.1.isPreconnected
  have z0:(0:ℝ)∈range d:=by
    rcases le_total (d p) 0 with l|r
    · exact intermediate_value_univ p (stockMarkAntipode p) ct ⟨l,by rw [neg];linarith⟩
    · exact intermediate_value_univ (stockMarkAntipode p) p ct ⟨by rw [neg];linarith,r⟩
  obtain ⟨z,eq⟩:=z0
  let a:=L z-L (stockMarkAntipode z)
  have im:a.im=0:=eq
  have ar:a=(a.re:ℂ):=by apply Complex.ext <;>simp [im]
  have val:Complex.exp a=-1:=by
    rw [show a=L z-L (stockMarkAntipode z) by rfl,Complex.exp_sub,ex,ex,odd]
    field_simp [non z]
  have re:=congrArg Complex.re val
  rw [ar,Complex.exp_ofReal_re] at re
  norm_num at re
  linarith [Real.exp_pos a.re]
def genuineNegativeRadialDiskRay:C(Time×stockPlaneUnitRim,stockPlaneUnitDisk):=
  ⟨fun u=>⟨-(u.1.val • u.2.val),by
    apply mem_closedBall.mpr;rw [dist_zero_right,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg u.1.property.1]
    have hz:‖u.2.val‖=1:=by simpa only [dist_zero_right] using mem_sphere.mp u.2.property
    rw [hz,mul_one];exact u.1.property.2⟩,
    by apply Continuous.subtype_mk;exact ((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)).neg⟩
/-- An arbitrarily curved continuous injection of a genuine filled planar
material disk strictly separates the marked rim from each point on its entire
opposite radius. The separation is simultaneous and uniform. -/
theorem an_actual_injective_planar_stock_disk_has_a_positive_separation_between_every_rim_mark_and_its_whole_opposite_radius
    (f:C(stockPlaneUnitDisk,Plane))(inj:Function.Injective f):
    ∃δ:ℝ,0<δ ∧ ∀u:Time×stockPlaneUnitRim,δ≤dist (f (stockRimToModelDisk u.2)) (f (genuineNegativeRadialDiskRay u)):=by
  let z(u:Time×stockPlaneUnitRim):=dist (f (stockRimToModelDisk u.2)) (f (genuineNegativeRadialDiskRay u))
  have ct:Continuous z:=(f.continuous.comp (stockRimToModelDisk.continuous.comp continuous_snd)).dist (f.continuous.comp genuineNegativeRadialDiskRay.continuous)
  have pos(u:Time×stockPlaneUnitRim):0<z u:=by
    apply dist_pos.mpr;intro same
    have e:=congrArg Subtype.val (inj same)
    change u.2.val = -(u.1.val • u.2.val) at e
    have zero:(1+u.1.val) • u.2.val=0:=by rw [add_smul,one_smul];exact eq_neg_iff_add_eq_zero.mp e
    have non:1+u.1.val≠0:=by linarith [u.1.property.1]
    have bad:u.2.val=0:=(smul_eq_zero.mp zero).resolve_left non
    have hz:=mem_sphere.mp u.2.property
    rw [bad,dist_self] at hz;norm_num at hz
  obtain ⟨w,wm⟩:=round_material_disk_rim_and_outside_are_connected.2.1.nonempty
  letI:CompactSpace stockPlaneUnitRim:=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have ne:(univ:Set (Time×stockPlaneUnitRim)).Nonempty:=⟨(0,⟨w,wm⟩),mem_univ _⟩
  obtain ⟨u,_,low⟩:=isCompact_univ.exists_isMinOn ne ct.continuousOn
  exact ⟨z u,pos u,fun v=>low (mem_univ v)⟩
end
end ActualFoldingGrid
end

section
open Set Topology Metric Filter OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
/-- A direct quantitative planar invariance-of-domain estimate: a continuous
injective map of the closed round disk covers a complete open ball about its
marked center, of radius at least the minimum separation of a rim point from
the image of its whole opposite radius. No PL or differentiability is used. -/
theorem the_whole_aperture_of_an_arbitrary_genuinely_embedded_planar_material_disk_contains_a_positive_open_ball_about_its_marked_center
    (f:C(stockPlaneUnitDisk,Plane))(inj:Function.Injective f):
    ∃δ:ℝ,0<δ ∧ ball (f (⟨0,mem_closedBall_self zero_le_one⟩:stockPlaneUnitDisk)) δ⊆range f:=by
  let c:stockPlaneUnitDisk:=⟨0,mem_closedBall_self zero_le_one⟩
  let E:=Complex.orthonormalBasisOneI.repr.symm
  obtain ⟨δ,dp,sep⟩:=an_actual_injective_planar_stock_disk_has_a_positive_separation_between_every_rim_mark_and_its_whole_opposite_radius f inj
  refine ⟨δ,dp,?_⟩;intro y close
  by_contra miss
  let K:=closedBall (0:Plane) 1
  letI:ContractibleSpace K:=(convex_closedBall (0:Plane) (1:ℝ)).contractibleSpace ⟨0,c.property⟩
  letI:LocallyPathConnectedSpace K:=(convex_closedBall (0:Plane) (1:ℝ)).locallyPathConnectedSpace
  let F:C(stockPlaneUnitDisk,ℂ):=⟨fun p=>E (f p-y),E.continuous.comp (f.continuous.sub continuous_const)⟩
  have nz(p:stockPlaneUnitDisk):F p≠0:=by
    intro eq;exact miss ⟨p,sub_eq_zero.mp (E.injective (eq.trans (map_zero E).symm))⟩
  obtain ⟨V,⟨_,lift⟩,_⟩:=Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts F (Complex.exp_log (nz c)) (fun p=>nz p)
  let d(u:Time×stockPlaneUnitRim):Plane:=f (stockRimToModelDisk u.2)-f (genuineNegativeRadialDiskRay u)
  have cd:Continuous d:=(f.continuous.comp (stockRimToModelDisk.continuous.comp continuous_snd)).sub (f.continuous.comp genuineNegativeRadialDiskRay.continuous)
  let Z:C(Time×stockPlaneUnitRim,ℂ):=⟨fun u=>E (d u+(1-u.1.val) • (f c-y)),
    E.continuous.comp (cd.add ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_const))⟩
  have non(u:Time×stockPlaneUnitRim):Z u≠0:=by
    intro eq
    have zero:d u+(1-u.1.val)•(f c-y)=0:=E.injective (eq.trans (map_zero E).symm)
    have de:d u= -((1-u.1.val)•(f c-y)):=eq_neg_iff_add_eq_zero.mpr zero
    have lo:=sep u
    rw [dist_eq_norm] at lo;change δ≤‖d u‖ at lo
    rw [de,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith [u.1.property.2])] at lo
    have yc:‖f c-y‖<δ:=by rw [←dist_eq_norm,dist_comm];exact close
    exact (not_le_of_gt yc) (lo.trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith [u.1.property.1])))
  have r0(z:stockPlaneUnitRim):genuineNegativeRadialDiskRay (0,z)=c:=by apply Subtype.ext;change -((0:ℝ) • z.val)=0;simp
  have r1(z:stockPlaneUnitRim):genuineNegativeRadialDiskRay (1,z)=stockRimToModelDisk (stockMarkAntipode z):=by
    apply Subtype.ext;change -((1:ℝ) • z.val)= -z.val;simp
  let A:=V.comp stockRimToModelDisk
  have start(z:stockPlaneUnitRim):Complex.exp (A z)=Z (0,z):=by
    have e:=congrFun lift (stockRimToModelDisk z)
    change Complex.exp (V (stockRimToModelDisk z))=E (f (stockRimToModelDisk z)-y) at e
    change Complex.exp (V (stockRimToModelDisk z))=E ((f (stockRimToModelDisk z)-f (genuineNegativeRadialDiskRay (0,z)))+(1-(0:ℝ)) • (f c-y))
    rw [r0,sub_zero,one_smul];convert e using 2 <;>abel
  let B(z:stockPlaneUnitRim):ℂ:=E (f (stockRimToModelDisk z)-f (stockRimToModelDisk (stockMarkAntipode z)))
  have final(z:stockPlaneUnitRim):Z (1,z)=B z:=by
    change E ((f (stockRimToModelDisk z)-f (genuineNegativeRadialDiskRay (1,z)))+(1-(1:ℝ)) • (f c-y))=_
    rw [r1,sub_self,zero_smul,add_zero]
  have od(z:stockPlaneUnitRim):B (stockMarkAntipode z) = -B z:=by
    dsimp only [B];rw [stockMarkAntipode_twice,←map_neg,neg_sub]
  obtain ⟨L,exactOn⟩:=a_nonzero_material_vector_homotopy_transports_its_logarithm Z non A start
  exact an_odd_nowhere_vanishing_true_material_circle_reading_has_no_continuous_logarithm B
    (fun z=>final z ▸ non (1,z)) od ⟨L,fun z=>(exactOn z).trans (final z)⟩
end
end ActualFoldingGrid
end

section
open Set Topology Metric Filter OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
/-- Literal two-dimensional invariance of domain for arbitrary material open
sets with no smoothness, no PL data and no presupposed open image. -/
theorem every_injective_continuous_drawing_of_an_open_original_planar_material_set_into_the_plane_is_a_genuine_open_embedding
    {U:Set Plane}(uo:IsOpen U)(f:C(↥U,Plane))(inj:Function.Injective f):Topology.IsOpenEmbedding f:=by
  apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap f.continuous inj
  intro S so;apply Metric.isOpen_iff.mpr
  rintro _ ⟨p,hp,rfl⟩
  let T: Set Plane:=Subtype.val '' S
  have top:IsOpen T:=uo.isOpenMap_subtype_val _ so
  have pin:p.val∈T:=⟨p,hp,rfl⟩
  obtain ⟨r,rp,room⟩:=Metric.isOpen_iff.mp top p.val pin
  let t:=r/2;have tp:0<t:=half_pos rp
  let a(q:stockPlaneUnitDisk):Plane:=p.val+t • q.val
  have arc(q:stockPlaneUnitDisk):a q∈T:=by
    apply room;change dist (p.val+t • q.val) p.val<r
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos tp]
    have b:‖q.val‖≤1:=by simpa only [dist_zero_right] using mem_closedBall.mp q.property
    exact (mul_le_of_le_one_right tp.le b).trans_lt (by dsimp [t];linarith)
  have incl:T⊆U:=by rintro x ⟨q,hq,rfl⟩;exact q.property
  let A:C(stockPlaneUnitDisk,↥U):=⟨fun q=>⟨a q,incl (arc q)⟩,
    by apply Continuous.subtype_mk; change Continuous (fun q:stockPlaneUnitDisk=>p.val+t • q.val);fun_prop⟩
  have src:Function.Injective A:=by
    intro x y eq;have val:=congrArg Subtype.val eq
    change p.val+t • x.val=p.val+t • y.val at val
    have d:=add_left_cancel val
    exact Subtype.ext ((smul_right_injective _ tp.ne') d)
  let F:=f.comp A
  obtain ⟨δ,dp,ins⟩:=the_whole_aperture_of_an_arbitrary_genuinely_embedded_planar_material_disk_contains_a_positive_open_ball_about_its_marked_center F (inj.comp src)
  have center:A (⟨0,mem_closedBall_self zero_le_one⟩:stockPlaneUnitDisk)=p:=by apply Subtype.ext;change p.val+t • 0=p.val;simp
  refine ⟨δ,dp,?_⟩;intro z hz
  obtain ⟨w,zw⟩:=ins (by change z∈ball (f (A _)) δ;rw [center];exact hz)
  obtain ⟨q,qs,eq⟩:=arc w
  refine ⟨q,qs,?_⟩
  have id:q=A w:=Subtype.ext eq
  rw [id];exact zw
end
end ActualFoldingGrid
end

section
open Set Topology Filter Metric OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
def wetXY(q:Space):Plane:=!₂[q 0,q 1]
theorem wetXY_ct:Continuous wetXY:=by change Continuous (fun q:Space=>WithLp.toLp 2 ![q 0,q 1]);fun_prop
end
end ActualFoldingGrid
end
open Set Topology Metric Filter OMA.S_mo_395834 FoldedConvexVertex.RelativeAmbientFlow
namespace ActualFoldingGrid
noncomputable section

/-- If the image of the entire material interior can be realized in the
ordinary plane by a single target homeomorphism, then every arbitrary
injective parametrization has one exact spatial collar on the entire
original material interior. No control of its boundary values is needed. -/
theorem every_arbitrary_injective_parametrization_of_an_ambiently_planarizable_disk_image_has_one_exact_collar_on_the_whole_uncropped_original_material_interior
 (P:Blank)(f:C(P.region,Space))(E:Space≃ₜSpace)
 (hE:∀p:P.region,p.val∈interior P.region → ∃u:Plane,E (f p)=flat u)
 (inj:∀p q:P.region,p.val∈interior P.region → q.val∈interior P.region → f p=f q → p=q):
 ∃A:OpenPartialHomeomorph Space Space,∀p:P.region,p.val∈interior P.region →
      flat p.val∈A.source ∧ A (flat p.val)=f p:=by
  let I:=interior P.region
  let inc:C(↥I,P.region):=⟨fun p=>⟨p.val,interior_subset p.property⟩,by apply Continuous.subtype_mk;exact continuous_subtype_val⟩
  let g:C(↥I,Plane):=⟨fun p=>wetXY (E (f (inc p))),wetXY_ct.comp (E.continuous.comp (f.continuous.comp inc.continuous))⟩
  have eg(p:↥I):E (f (inc p))=flat (g p):=by
    obtain ⟨u,e⟩:=hE (inc p) p.property;change E (f (inc p))=flat (wetXY (E (f (inc p))));rw [e]
    have xy(q:Plane):wetXY (flat q)=q:=by ext i;fin_cases i <;>rfl
    rw [xy]
  have gi:Function.Injective g:=by
    intro p q eq
    have truef:=E.injective ((eg p).trans ((congrArg flat eq).trans (eg q).symm))
    exact Subtype.ext (congrArg (fun x:P.region=>x.val) (inj (inc p) (inc q) p.property q.property truef))
  have gp:=every_injective_continuous_drawing_of_an_open_original_planar_material_set_into_the_plane_is_a_genuine_open_embedding isOpen_interior g gi
  letI:Nonempty I:=P.hasInterior.to_subtype
  have ih:Topology.IsOpenEmbedding (Subtype.val:↥I→Plane):=(show IsOpen I from isOpen_interior).isOpenEmbedding_subtypeVal
  let B:=ih.toOpenPartialHomeomorph (Subtype.val:↥I→Plane)
  let C:=gp.toOpenPartialHomeomorph g
  let F:=B.symm.trans C
  have plane(p:↥I):p.val∈F.source ∧ F p.val=g p:=by
    have inv:B.symm p.val=p:=ih.toOpenPartialHomeomorph_left_inv
    have dom:p.val∈B.target:=B.map_source (show p∈B.source from mem_univ _)
    exact ⟨⟨dom,mem_univ _⟩,by change g (B.symm p.val)=g p;rw [inv]⟩
  let N:=materialPlaneAndNormal.toContinuousLinearEquiv.toHomeomorph
  let T:=N.symm.toOpenPartialHomeomorph.trans ((F.prod (Homeomorph.refl ℝ).toOpenPartialHomeomorph).trans (N.trans E.symm).toOpenPartialHomeomorph)
  have read(x:Plane):N.symm (flat x)=(x,0):=by change N.symm (N (x,0))=(x,0);rw [N.symm_apply_apply]
  refine ⟨T,?_⟩;intro p inside
  let q:↥I:=⟨p.val,inside⟩
  constructor
  · refine ⟨mem_univ _,?_⟩
    change N.symm (flat p.val)∈(F.prod (Homeomorph.refl ℝ).toOpenPartialHomeomorph).source ∧ _
    exact ⟨by rw [read];exact ⟨(plane q).1,mem_univ _⟩,mem_univ _⟩
  · apply E.injective
    change E (E.symm (N ((F.prod (Homeomorph.refl ℝ).toOpenPartialHomeomorph) (N.symm (flat p.val)))))=E (f p)
    rw [E.apply_symm_apply,read]
    change flat (F q.val)=E (f (inc q));rw [(plane q).2,eg]
end
end ActualFoldingGrid

open OMA.S_mo_395834 ActualFoldingGrid

theorem OMA.solution : OMA.R_mo_395834_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro P g inj E img
  exact every_arbitrary_injective_parametrization_of_an_ambiently_planarizable_disk_image_has_one_exact_collar_on_the_whole_uncropped_original_material_interior P g E img (fun _ _ _ _ h => inj h)

