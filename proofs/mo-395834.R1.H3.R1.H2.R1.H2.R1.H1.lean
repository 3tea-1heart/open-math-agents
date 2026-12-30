import OMAReductions.R_mo_395834_R1_H3_R1_H2_R1_H2_R1

/-! Geometry of marked folded stocks. Credit: @damred. -/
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
def actualEyeProjection(o:Plane)(h:ℝ)(q:Space):Plane:=o+(h/(h-q 2)) • (wetXY q-o)
def insideActualEye(o:Plane)(h:ℝ)(D:Set Plane):Set Space:=
  {q|q 2≤0 ∧ actualEyeProjection o h q∈D ∧ (q 2<0 → actualEyeProjection o h q∈interior D)}
theorem exact_perspective_weights_of_two_actual_below_lid_spatial_labels
    (o:Plane)(h:ℝ)(hp:0<h)(x y:Space)(xl:x 2≤0)(yl:y 2≤0)(a b:ℝ)(ap:0<a)(bp:0<b)(ab:a+b=1):
    ∃A B:ℝ,0<A ∧ 0<B ∧ A+B=1 ∧ A • actualEyeProjection o h x+B • actualEyeProjection o h y=actualEyeProjection o h (a • x+b • y):=by
  let d:=h-(a*x 2+b*y 2)
  have dn:0<d:=by dsimp [d];linarith [mul_nonpos_of_nonneg_of_nonpos ap.le xl,mul_nonpos_of_nonneg_of_nonpos bp.le yl]
  have px:0<h-x 2:=by linarith
  have py:0<h-y 2:=by linarith
  refine ⟨a*(h-x 2)/d,b*(h-y 2)/d,div_pos (mul_pos ap px) dn,div_pos (mul_pos bp py) dn,?_,?_⟩
  · rw [←add_div,div_eq_one_iff_eq dn.ne'];dsimp [d];nlinarith only [congrArg (fun u:ℝ=>u*h) ab]
  · ext i
    have mix : wetXY (a • x+b • y) i=a*wetXY x i+b*wetXY y i:=by fin_cases i <;>rfl
    change a*(h-x 2)/d*(o i+h/(h-x 2)*(wetXY x i-o i))+b*(h-y 2)/d*(o i+h/(h-y 2)*(wetXY y i-o i))=o i+h/d*(wetXY (a • x+b • y) i-o i)
    rw [mix];field_simp [px.ne',py.ne',dn.ne'] <;>dsimp [d] <;>ring
theorem full_solid_lid_perspective_acceptance_is_a_convex_condition
    (o:Plane)(h:ℝ)(hp:0<h)(D:Set Plane)(cv:Convex ℝ D):Convex ℝ (insideActualEye o h D):=by
  intro x hx y hy a b ap bp ab
  rcases ap.eq_or_lt with e|aa
  · have eb:b=1:=by linarith
    simpa [←e,eb] using hy
  rcases bp.eq_or_lt with e|bb
  · have ea:a=1:=by linarith
    simpa [ea,←e] using hx
  obtain ⟨A,B,Apos,Bpos,AB,key⟩:=exact_perspective_weights_of_two_actual_below_lid_spatial_labels o h hp x y hx.1 hy.1 a b aa bb ab
  have seg:actualEyeProjection o h (a • x+b • y)∈openSegment ℝ (actualEyeProjection o h x) (actualEyeProjection o h y):=⟨A,B,Apos,Bpos,AB,key⟩
  have z0:a*x 2+b*y 2≤0:=add_nonpos (mul_nonpos_of_nonneg_of_nonpos ap hx.1) (mul_nonpos_of_nonneg_of_nonpos bp hy.1)
  refine ⟨z0,key ▸ cv hx.2.1 hy.2.1 Apos.le Bpos.le AB,?_⟩
  intro low;change a*x 2+b*y 2<0 at low
  by_cases L:x 2<0
  · exact cv.openSegment_interior_self_subset_interior (hx.2.2 L) hy.2.1 seg
  · have ex:x 2=0:=le_antisymm hx.1 (le_of_not_gt L)
    have R:y 2<0:=by by_contra bad;have ey:y 2=0:=le_antisymm hy.1 (le_of_not_gt bad);simp [ex,ey] at low
    exact cv.openSegment_self_interior_subset_interior hx.2.1 (hy.2.2 R) seg
/-- A single actual viewpoint above the original aperture, with no external
facet atlas or chosen exposed-face inequalities. Strictly submerged vertices
move into the true interior; positivity of projective barycentric weights
propagates that conclusion to all submerged points of the filled polytope. -/
theorem every_registered_finite_vessel_has_one_perspective_which_places_every_strictly_submerged_solid_point_inside_its_true_planar_aperture
    (V:Vessel):∃o:Plane,∃h:ℝ,0<h ∧ o∈interior (flat ⁻¹' solid V.vertices) ∧ solid V.vertices⊆insideActualEye o h (flat ⁻¹' solid V.vertices):=by
  classical
  let D:=flat ⁻¹' solid V.vertices
  obtain ⟨o,op⟩:=V.lidHasArea
  have Dcv:Convex ℝ D:=by
    intro x hx y hy a b ap bp ab
    have e:flat (a • x+b • y)=a • flat x+b • flat y:=by ext i;fin_cases i <;>simp [flat]
    change flat (a • x+b • y)∈solid V.vertices;rw [e];exact (convex_convexHull ℝ _) hx hy ap bp ab
  have allv:∀v:V.vertices,∀ᶠ h:ℝ in 𝓝[>] 0,v.val 2<0 → actualEyeProjection o h v.val∈interior D:=by
    intro v;by_cases below:v.val 2<0
    · have good:ContinuousAt (fun h:ℝ=>actualEyeProjection o h v.val) 0:=by
        dsimp [actualEyeProjection];fun_prop (disch:=linarith)
      have fit:actualEyeProjection o 0 v.val∈interior D:=by simpa [actualEyeProjection] using op
      have nb:=good.preimage_mem_nhds (isOpen_interior.mem_nhds fit)
      filter_upwards [mem_nhdsWithin_of_mem_nhds nb] with h hh _
      exact hh
    · exact Filter.Eventually.of_forall (fun _ hh=>(below hh).elim)
  obtain ⟨h,hh,below⟩:=((Filter.eventually_all.mpr allv).and (show ∀ᶠh:ℝ in 𝓝[>] 0,0<h from self_mem_nhdsWithin)).exists
  refine ⟨o,h,below,op,convexHull_min ?_ (full_solid_lid_perspective_acceptance_is_a_convex_condition o h below D Dcv)⟩
  intro v hv
  have inside:v∈solid V.vertices:=subset_convexHull ℝ _ hv
  have vz:=V.belowLid v inside
  refine ⟨vz,?_,hh ⟨v,hv⟩⟩
  rcases vz.lt_or_eq with low|flush
  · exact interior_subset (hh ⟨v,hv⟩ low)
  · have e:flat (wetXY v)=v:=by ext i;fin_cases i <;>simp [flat,wetXY,flush]
    change actualEyeProjection o h v∈D
    have eq:actualEyeProjection o h v=wetXY v:=by simp [actualEyeProjection,flush,below.ne',add_sub_cancel_left,add_comm]
    rw [eq];change flat (wetXY v)∈solid V.vertices;rwa [e]
end
end ActualFoldingGrid
end

section
open Set Topology Filter Metric OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
def schlegelFlatLinear : Plane→ₗᵢ[ℝ]Space where
  toFun:=flat
  map_add' x y:=by ext i;fin_cases i <;>simp [flat]
  map_smul' t x:=by ext i;fin_cases i <;>simp [flat]
  norm_map' x:=by simp [EuclideanSpace.norm_eq,Fin.sum_univ_two,Fin.sum_univ_three,flat]
theorem horizontal_original_lid_labels_are_exactly_the_flat_lift_of_their_true_xy(x:Space)(xz:x 2=0):flat (wetXY x)=x:=by
  ext i;fin_cases i
  · rfl
  · rfl
  · exact xz.symm
theorem any_interior_label_of_the_true_aperture_is_absent_from_the_registered_wet_stock
    (V:Vessel)(k:Plane)(km:k∈interior (flat ⁻¹' solid V.vertices)):flat k∉V.shell:=by
  let L:=schlegelFlatLinear.toAffineIsometry
  have lid:V.lid=L '' (flat ⁻¹' solid V.vertices):=by
    ext x;constructor
    · intro h
      have ex:=horizontal_original_lid_labels_are_exactly_the_flat_lift_of_their_true_xy x h.2
      refine ⟨wetXY x,?_,ex⟩
      change flat (wetXY x)∈solid V.vertices
      rw [ex];exact h.1
    · rintro ⟨p,hp,rfl⟩;exact ⟨hp,rfl⟩
  intro wet;apply wet.2
  rw [lid,L.intrinsicInterior_image];exact ⟨k,interior_subset_intrinsicInterior km,rfl⟩
theorem true_original_projection_solves_the_affine_line_equation (o:Plane)(h:ℝ)(hp:0<h)(x:Space)(xz:x 2≤0)(i:Fin 2):
    let k:=actualEyeProjection o h x
    h*((wetXY x) i-k i)=x 2*(o i-k i):=by
  change h*((wetXY x) i-(o i+h/(h-x 2)*((wetXY x) i-o i)))=x 2*(o i-(o i+h/(h-x 2)*((wetXY x) i-o i)))
  field_simp [show h-x 2≠0 by linarith] <;>ring
end
end ActualFoldingGrid
end

section
open Set Topology Filter Metric OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
def genuineHorizontalXY(q:Space):Plane:=!₂[q 0,q 1]
theorem genuineHorizontalXY_continuous:Continuous genuineHorizontalXY:=by
  change Continuous (fun q:Space=>WithLp.toLp 2 ![q 0,q 1]);fun_prop
/-- A whole open 3-dimensional neighborhood, not just the segment itself,
is inside the vessel between any strictly submerged solid point and any point
of the true relative opening. This uses only convexity and the actual planar
opening; no half-space presentation or supporting normal oracle is needed. -/
theorem every_point_strictly_between_a_submerged_solid_label_and_an_interior_lid_observation_is_in_the_three_dimensional_interior
    (V:Vessel)(y:Space)(ys:y∈solid V.vertices)(yz:y 2<0)(p:Plane)(op:p∈interior (flat ⁻¹' solid V.vertices))
    (t:ℝ)(tp:0<t)(tl:t<1):t • y+(1-t) • flat p ∈interior (solid V.vertices):=by
  let m:=t • y+(1-t) • flat p
  let a(z:Space):ℝ:=z 2/y 2
  let u(z:Space):Plane:=(1-a z)⁻¹ • (genuineHorizontalXY z-a z • genuineHorizontalXY y)
  have ac:Continuous a:=by dsimp [a];fun_prop
  have am:a m=t:=by change (t*y 2+(1-t)*0)/y 2=t;field_simp [yz.ne] <;>ring
  have um:u m=p:=by
    dsimp only [u];rw [am];ext i;fin_cases i <;>
      change (1-t)⁻¹*(t*y _+(1-t)*p _-t*y _)=p _ <;>
      field_simp [sub_ne_zero.mpr tl.ne'] <;>ring_nf <;>rfl
  have uc:ContinuousAt u m:=by
    have c:ContinuousAt (fun z:Space=>1-a z) m:=(continuous_const.sub ac).continuousAt
    have e:1-a m≠0:=by rw [am];linarith
    have inv:ContinuousAt (fun z:Space=>(1-a z)⁻¹) m:=c.inv₀ e
    have oth:Continuous (fun z:Space=>genuineHorizontalXY z-a z • genuineHorizontalXY y):=genuineHorizontalXY_continuous.sub (ac.smul continuous_const)
    exact inv.smul oth.continuousAt
  have nearA:∀ᶠ z in 𝓝 m,a z∈Ioo (0:ℝ) 1:=ac.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by rw [am];exact ⟨tp,tl⟩))
  have nearU:∀ᶠ z in 𝓝 m,u z∈interior (flat ⁻¹' solid V.vertices):=uc.preimage_mem_nhds (isOpen_interior.mem_nhds (um ▸ op))
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [nearA,nearU] with z az uz
  have eq:z=a z • y+(1-a z) • flat (u z):=by
    have dn:1-a z≠0:=sub_ne_zero.mpr az.2.ne'
    ext i;fin_cases i
    · change z 0=a z*y 0+(1-a z)*((1-a z)⁻¹*(z 0-a z*y 0));field_simp [dn] <;>ring
    · change z 1=a z*y 1+(1-a z)*((1-a z)⁻¹*(z 1-a z*y 1));field_simp [dn] <;>ring
    · change z 2=z 2/y 2*y 2+(1-a z)*0;field_simp [yz.ne] <;>ring
  rw [eq];apply (convex_convexHull ℝ _) ys (show u z∈flat ⁻¹' solid V.vertices from interior_subset uz) az.1.le (sub_nonneg.mpr az.2.le);ring
end
end ActualFoldingGrid
end

section
open Set Topology Filter Metric OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
theorem actual_wet_spatial_label_belongs_to_the_closed_convex_body (V:Vessel)(p:Space)(pw:p∈V.shell):p∈solid V.vertices:=by
  have closed:IsClosed (solid V.vertices):=(V.vertices.finite_toSet.isCompact_convexHull ℝ).isClosed
  exact closed.frontier_subset pw.1
/-- All wet labels sharing a true perspective projection are coincident in
three-space. This is not a statement of injectivity for raw material labels.
No proof about PL approximation, crease count bounds, or an affine mark is
needed to separate *entire* wet facets in this camera. -/
theorem one_original_aperture_perspective_is_injective_on_the_whole_registered_wet_shell_without_a_single_coverage_assumption
    (V:Vessel):∃o:Plane,∃h:ℝ,0<h ∧ InjOn (actualEyeProjection o h) V.shell ∧
       ∀p∈solid V.vertices,p 2<0 → actualEyeProjection o h p∈interior (flat ⁻¹' solid V.vertices):=by
  classical
  obtain ⟨o,h,hp,_,fits⟩:=every_registered_finite_vessel_has_one_perspective_which_places_every_strictly_submerged_solid_point_inside_its_true_planar_aperture V
  have within(p:Space)(pw:p∈V.shell):p∈solid V.vertices:=actual_wet_spatial_label_belongs_to_the_closed_convex_body V p pw
  have no(p q:Space)(pw:p∈V.shell)(qw:q∈V.shell)(pq:q 2<p 2)(eq:actualEyeProjection o h p=actualEyeProjection o h q):False:=by
    have ps:=within p pw;have qs:=within q qw
    let k:=actualEyeProjection o h q
    have pz:=V.belowLid p ps
    have qz:=pq.trans_le pz
    have ki:= (fits qs).2.2 qz
    have cx(i:Fin 2):h*(wetXY p i-k i)=p 2*(o i-k i):=by
      have t:=true_original_projection_solves_the_affine_line_equation o h hp p pz i
      simpa only [k,eq] using t
    have cy(i:Fin 2):h*(wetXY q i-k i)=q 2*(o i-k i):=true_original_projection_solves_the_affine_line_equation o h hp q qz.le i
    rcases pz.lt_or_eq with low|flush
    · let t:=p 2/q 2
      have tp:0<t:=div_pos_of_neg_of_neg low qz
      have tl:t<1:=(div_lt_one_of_neg qz).mpr pq
      have mix:p=t • q+(1-t) • flat k:=by
        have coord(i:Fin 2):wetXY p i=t*wetXY q i+(1-t)*k i:=by
          have cross:h*(q 2*(wetXY p i-k i)-p 2*(wetXY q i-k i))=0:=by
            linear_combination (q 2)*(cx i)-(p 2)*(cy i)
          have b:=(mul_eq_zero.mp cross).resolve_left hp.ne'
          dsimp [t];field_simp [qz.ne];linear_combination b
        ext j;fin_cases j
        · exact coord 0
        · exact coord 1
        · change p 2=p 2/q 2*q 2+(1-t)*0;field_simp [qz.ne] <;>ring
      have intp:=every_point_strictly_between_a_submerged_solid_label_and_an_interior_lid_observation_is_in_the_three_dimensional_interior V q qs qz k ki t tp tl
      rw [←mix] at intp;exact pw.1.2 intp
    · have eqp:p=flat k:=by
        have coord(i:Fin 2):wetXY p i=k i:=by have t:=cx i;rw [flush,zero_mul] at t;exact sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left hp.ne')
        ext i;fin_cases i;exact coord 0;exact coord 1;exact flush
      exact any_interior_label_of_the_true_aperture_is_absent_from_the_registered_wet_stock V k ki (eqp ▸ pw)
  refine ⟨o,h,hp,?_,fun _ p=> (fits p).2.2⟩
  intro p pw q qw eq
  rcases lt_trichotomy (p 2) (q 2) with l|m|r
  · exact (no q p qw pw l eq.symm).elim
  · have xy(i:Fin 2):wetXY p i=wetXY q i:=by
      have a:=true_original_projection_solves_the_affine_line_equation o h hp p (V.belowLid p (within p pw)) i
      have b:=true_original_projection_solves_the_affine_line_equation o h hp q (V.belowLid q (within q qw)) i
      simp only [eq,m] at a
      exact sub_eq_zero.mp ((mul_eq_zero.mp (show h*(wetXY p i-wetXY q i)=0 by linear_combination a-b)).resolve_left hp.ne')
    ext i;fin_cases i;exact xy 0;exact xy 1;exact m
  · exact (no p q pw qw r eq).elim
end
end ActualFoldingGrid
end

section
open Set Topology Filter Metric OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
/-- Along a ray continued below any submerged solid point, minimization in
the true compact polytope finds a strictly submerged point of its *wet*
boundary. Finite half-space normals, nor a priori compactness of the
punctured wet shell, are needed. -/
theorem every_actual_submerged_solid_point_has_the_same_observed_aperture_label_as_one_actual_submerged_wet_point
    (V:Vessel)(o:Plane)(h:ℝ)(hp:0<h)(p:Space)(ps:p∈solid V.vertices)(pz:p 2<0):
    ∃w∈V.shell,w 2<0 ∧ actualEyeProjection o h w=actualEyeProjection o h p:=by
  classical
  let k:=actualEyeProjection o h p
  let L:Set Space:=⋂i:Fin 2,{x|h*(wetXY x i-k i)=x 2*(o i-k i)}
  have lc:IsClosed L:=by
    apply isClosed_iInter;intro i
    apply isClosed_eq
    · have e:Continuous (fun x:Space=>wetXY x i):=(PiLp.continuous_apply 2 _ i).comp wetXY_ct
      fun_prop
    · fun_prop
  let J:=solid V.vertices ∩ L
  have cmp:IsCompact J:=(V.vertices.finite_toSet.isCompact_convexHull ℝ).inter_right lc
  have pin:p∈J:=⟨ps,mem_iInter.mpr (fun i=>true_original_projection_solves_the_affine_line_equation o h hp p pz.le i)⟩
  let obs:C(Space,ℝ):=⟨fun x=>x 2,by fun_prop⟩
  obtain ⟨w,ws,least⟩:=cmp.exists_isMinOn ⟨p,pin⟩ obs.continuous.continuousOn
  have wl:w 2≤p 2:=least pin
  have wz:w 2<0:=wl.trans_lt pz
  have constraints(i:Fin 2):h*(wetXY w i-k i)=w 2*(o i-k i):=mem_iInter.mp ws.2 i
  have back:actualEyeProjection o h w=k:=by
    ext i
    change o i+h/(h-w 2)*(wetXY w i-o i)=k i
    field_simp [show h-w 2≠0 by linarith];linear_combination constraints i
  have edge:w∉interior (solid V.vertices):=by
    intro deep
    let D:Space:=!₂[k 0-o 0,k 1-o 1,-h]
    have cont:Continuous (fun t:ℝ=>w+t • D):=continuous_const.add (continuous_id.smul continuous_const)
    have near:∀ᶠt:ℝ in 𝓝[>] 0,w+t • D∈interior (solid V.vertices):=mem_nhdsWithin_of_mem_nhds
      (cont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (by simpa using deep)))
    obtain ⟨t,xt,tp⟩:=(near.and (show ∀ᶠ t:ℝ in 𝓝[>] 0,0<t from self_mem_nhdsWithin)).exists
    let x:=w+t • D
    have mix(i:Fin 2):wetXY x i=wetXY w i+t*(k i-o i):=by fin_cases i <;>rfl
    have xz:x 2=w 2+t*(-h):=rfl
    have hit:x∈J:=by
      refine ⟨interior_subset xt,mem_iInter.mpr ?_⟩
      intro i;change h*(wetXY x i-k i)=x 2*(o i-k i)
      rw [mix,xz];linear_combination constraints i
    have bad:w 2≤x 2:=least hit
    rw [xz] at bad;nlinarith [mul_pos tp hp]
  refine ⟨w,⟨?_,?_⟩,wz,back⟩
  · have cl:IsClosed (solid V.vertices):=(V.vertices.finite_toSet.isCompact_convexHull ℝ).isClosed
    rw [frontier,cl.closure_eq];exact ⟨ws.1,edge⟩
  · intro missed;have inL:w∈V.lid:=intrinsicInterior_subset missed;exact wz.ne inL.2
end
end ActualFoldingGrid
end

section
open Set Topology Filter Metric OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
theorem true_lid_camera_continuous_at_and_below_the_lid(o:Plane)(h:ℝ)(hp:0<h)(x:Space)(xz:x 2≤0):ContinuousAt (actualEyeProjection o h) x:=by
  change ContinuousAt (fun y:Space=>o+(h/(h-y 2)) • (wetXY y-o)) x
  have dz:ContinuousAt (fun y:Space=>h-y 2) x:=by fun_prop
  exact continuousAt_const.add ((continuousAt_const.div dz (by linarith)).smul (wetXY_ct.continuousAt.sub continuousAt_const))
theorem true_lid_camera_on_the_original_aperture_is_the_identity(o k:Plane)(h:ℝ)(hp:0<h):actualEyeProjection o h (flat k)=k:=by
  have xy:wetXY (flat k)=k:=by ext i;fin_cases i <;>rfl
  change o+(h/(h-0)) • (wetXY (flat k)-o)=k
  rw [xy,sub_zero,div_self hp.ne',one_smul];abel
theorem any_above_lid_perspective_of_a_genuine_entire_wet_stock_contains_the_whole_original_closed_aperture
    (P:Blank)(V:Vessel)(f:C(P.region,Space))(cover:range f=V.shell)(o:Plane)(h:ℝ)(hp:0<h):
    flat ⁻¹' solid V.vertices ⊆ range (fun p:P.region=>actualEyeProjection o h (f p)):=by
  classical
  obtain ⟨disk⟩:=P.disk;letI:CompactSpace P.region:=disk.symm.compactSpace
  let K:=solid V.vertices
  have kc:IsCompact K:=V.vertices.finite_toSet.isCompact_convexHull ℝ
  have cv:Convex ℝ K:=convex_convexHull ℝ _
  have wet(p:P.region):f p∈V.shell:=cover ▸ mem_range_self p
  have ins(p:P.region):f p∈K:=kc.isClosed.frontier_subset (wet p).1
  let g(p:P.region):=actualEyeProjection o h (f p)
  have gc:Continuous g:=continuous_iff_continuousAt.mpr (fun p=>(true_lid_camera_continuous_at_and_below_the_lid o h hp _ (V.belowLid _ (ins p))).comp f.continuous.continuousAt)
  have closed:IsClosed (range g):=(isCompact_range gc).isClosed
  have any(p:Space)(inK:p∈K)(sub:p 2<0):actualEyeProjection o h p∈range g:=by
    obtain ⟨w,ws,_,same⟩:=every_actual_submerged_solid_point_has_the_same_observed_aperture_label_as_one_actual_submerged_wet_point V o h hp p inK sub
    rw [←cover] at ws;rcases ws with ⟨a,rfl⟩;exact ⟨a,same⟩
  obtain ⟨b,inside⟩:=V.hasInterior
  obtain ⟨r,rp,ballIn⟩:=Metric.isOpen_iff.mp isOpen_interior b inside
  let v:=EuclideanSpace.single (2:Fin 3) (r/2)
  let y:=b-v
  have bydist:dist y b=r/2:=by
    change dist (b-v) b=r/2
    rw [dist_eq_norm,sub_sub_cancel_left,norm_neg,PiLp.norm_single,Real.norm_eq_abs,abs_of_pos (half_pos rp)]
  have yin:y∈K:=interior_subset (ballIn (show dist y b<r by rw [bydist];linarith))
  have byz:=V.belowLid b (interior_subset inside)
  have yz:y 2<0:=by change b 2-v 2<0;simp [v,PiLp.single_apply];linarith
  intro k hk
  let mix(t:ℝ):Space:=(1-t) • flat k+t • y
  have at0:mix 0=flat k:=by simp [mix]
  have cont:Continuous mix:=by dsimp [mix];fun_prop
  have target:Tendsto (fun t:ℝ=>actualEyeProjection o h (mix t)) (𝓝[>] 0) (𝓝 k):=by
    have low:mix 0 2≤0:=by rw [at0];rfl
    have cp:ContinuousAt (fun t:ℝ=>actualEyeProjection o h (mix t)) 0:=(true_lid_camera_continuous_at_and_below_the_lid o h hp _ low).comp cont.continuousAt
    have tt:=cp.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    simpa only [at0,true_lid_camera_on_the_original_aperture_is_the_identity _ _ _ hp] using tt
  apply closed.mem_of_tendsto target
  have small:∀ᶠt:ℝ in 𝓝[>] 0,t<1:=mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  filter_upwards [small,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t t1 t0
  have bary:mix t∈K:=cv hk yin (sub_nonneg.mpr t1.le) t0.le (by ring)
  have z:mix t 2<0:=by change (1-t)*0+t*y 2<0;simpa using mul_neg_of_pos_of_neg t0 yz
  exact any _ bary z
theorem one_true_lid_projective_picture_of_all_material_points_is_exactly_onto_the_filled_original_lid_no_label_omitted_at_its_rim
    (P:Blank)(V:Vessel)(f:C(P.region,Space))(cover:range f=V.shell):
    ∃o:Plane,∃h:ℝ,0<h ∧ InjOn (actualEyeProjection o h) V.shell ∧
       range (fun p:P.region=>actualEyeProjection o h (f p))=flat ⁻¹' solid V.vertices:=by
  obtain ⟨o,h,hp,inj,inside⟩:=one_original_aperture_perspective_is_injective_on_the_whole_registered_wet_shell_without_a_single_coverage_assumption V
  refine ⟨o,h,hp,inj,Subset.antisymm ?_ (any_above_lid_perspective_of_a_genuine_entire_wet_stock_contains_the_whole_original_closed_aperture P V f cover o h hp)⟩
  rintro _ ⟨p,rfl⟩
  have wet:f p∈V.shell:=cover ▸ mem_range_self p
  have ps:f p∈solid V.vertices:=actual_wet_spatial_label_belongs_to_the_closed_convex_body V _ wet
  rcases (V.belowLid _ ps).lt_or_eq with low|top
  · exact interior_subset (inside _ ps low)
  · have eq:flat (wetXY (f p))=f p:=by ext i;fin_cases i <;>simp [flat,wetXY] <;>exact top.symm
    have projection:actualEyeProjection o h (f p)=wetXY (f p):=(congrArg (actualEyeProjection o h) eq.symm).trans (true_lid_camera_on_the_original_aperture_is_the_identity _ _ _ hp)
    change actualEyeProjection o h (f p)∈flat ⁻¹' solid V.vertices
    rw [projection];change flat (wetXY (f p))∈solid V.vertices
    exact eq.symm ▸ ps
end
end ActualFoldingGrid
end

section
open Set Topology
namespace SpatialMaterialShears
noncomputable section
/-- Only the displacement is required to agree on coincident projections.
Multiple genuine material layers are allowed even at every screen point.
Compactness gives continuity of the descended quotient displacement; its
extension remains in the same interval on the entire transversal plane. -/
theorem bounded_scalar_motion_factors_through_an_actual_compact_screen
    {Y B:Type*}[TopologicalSpace Y][CompactSpace Y][TopologicalSpace B][T2Space B][NormalSpace B]
    (p:C(Y,B))(f:C(Y,ℝ))(d:ℝ)(dp:0≤d)(small:∀y,|f y|≤d)
    (compatible:∀a b,p a=p b → f a=f b):
    ∃k:C(B,ℝ),(∀y,k (p y)=f y) ∧ ∀b,|k b|≤d:=by
  classical
  let S:=range p
  let π:Y→↥S:=fun y=>⟨p y,mem_range_self y⟩
  have pq:Continuous π:=p.continuous.subtype_mk _
  have ps:Function.Surjective π:=by rintro ⟨_,y,rfl⟩;exact ⟨y,rfl⟩
  have quotient:Topology.IsQuotientMap π:=(pq.isClosedMap.isQuotientMap pq ps)
  let v:↥S→ℝ:=fun z=>f ((ps z).choose)
  have vf(y:Y):v (π y)=f y:=compatible _ _ (congrArg Subtype.val (ps (π y)).choose_spec)
  have vc:Continuous v:=quotient.continuous_iff.mpr (f.continuous.congr (fun y=>(vf y).symm))
  let V:C(↥S,ℝ):=⟨v,vc⟩
  have vb(z:↥S):V z∈Icc (-d) d:=abs_le.mp (small _)
  have ne:(Icc (-d) d).Nonempty:=⟨0,neg_nonpos.mpr dp,dp⟩
  obtain ⟨k,kb,ek⟩:=V.exists_restrict_eq_forall_mem_of_closed vb ne (isCompact_range p.continuous).isClosed
  refine ⟨k,?_,fun b=>abs_le.mpr (kb b)⟩
  intro y;exact (congrArg (fun z:C(↥S,ℝ)=>z (π y)) ek).trans (vf y)
abbrev PhysicalCoordinates:=(ℝ×ℝ)×ℝ
def moveHeight(k:C(ℝ×ℝ,ℝ)):PhysicalCoordinates≃ₜPhysicalCoordinates where
  toFun p:=(p.1,p.2+k p.1)
  invFun p:=(p.1,p.2-k p.1)
  left_inv p:=by dsimp;rw [add_sub_cancel_right]
  right_inv p:=by dsimp;rw [sub_add_cancel]
  continuous_toFun:=by fun_prop
  continuous_invFun:=by fun_prop
end
end SpatialMaterialShears
end

section
open Set Metric Topology OMA.S_mo_395834 SpatialMaterialShears FoldedConvexVertex.RelativeAmbientFlow
namespace ActualFoldingGrid
noncomputable section
def stockActualSpaceCoordinates:Space≃ₜPhysicalCoordinates:=
  materialPlaneAndNormal.toContinuousLinearEquiv.toHomeomorph.symm.trans (stockSquareCoordinates.prodCongr (Homeomorph.refl ℝ))
end
end ActualFoldingGrid
end

section
open Set Topology Metric OMA.S_mo_395834 SpatialMaterialShears
namespace ActualFoldingGrid
noncomputable section
def roofScale(h z:ℝ):ℝ:=h/(max h (h-z))
theorem roofScale_pos(h z:ℝ)(hp:0<h):0<roofScale h z:=div_pos hp (hp.trans_le (le_max_left _ _))
theorem roofScale_ct(h:ℝ)(hp:0<h):Continuous (roofScale h):=by
  change Continuous (fun z:ℝ=>h/(max h (h-z)))
  exact continuous_const.div (continuous_const.max (continuous_const.sub continuous_id)) (fun _=>(hp.trans_le (le_max_left _ _)).ne')
def clampedEye(o:Plane)(h:ℝ)(hp:0<h):PhysicalCoordinates≃ₜPhysicalCoordinates where
  toFun p:=((o 0+roofScale h p.2*(p.1.1-o 0),o 1+roofScale h p.2*(p.1.2-o 1)),p.2)
  invFun p:=((o 0+(p.1.1-o 0)/roofScale h p.2,o 1+(p.1.2-o 1)/roofScale h p.2),p.2)
  left_inv p:=by dsimp;have nz:roofScale h p.2≠0:=(roofScale_pos _ _ hp).ne';congr 2 <;>field_simp [nz] <;>ring
  right_inv p:=by dsimp;have nz:roofScale h p.2≠0:=(roofScale_pos _ _ hp).ne';congr 2 <;>field_simp [nz] <;>ring
  continuous_toFun:=by have hc:=roofScale_ct h hp;fun_prop
  continuous_invFun:=by have hc:=roofScale_ct h hp;fun_prop (disch:=intro x;exact (roofScale_pos _ _ hp).ne')
/-- Globally the eye camera has strictly positive slope at every altitude, so
nothing is deleted even above the marked lid. Its xy projection on and below
the lid is the genuine projective eye. A compact scalar height chart separates
entire physical facets and is extended across the rest of space. -/
theorem any_genuine_aperture_perspective_injective_on_the_wet_spatial_shell_has_one_global_ambient_realization_exact_on_every_labeled_material_point
    (P:Blank)(V:Vessel)(f:C(P.region,Space))(cover:range f=V.shell)
    (o:Plane)(h:ℝ)(hp:0<h)(inj:InjOn (actualEyeProjection o h) V.shell):
    ∃E:Space≃ₜSpace,∀p:P.region,E (f p)=flat (actualEyeProjection o h (f p)):=by
  classical
  obtain ⟨disk⟩:=P.disk;letI : CompactSpace P.region:=disk.symm.compactSpace
  have wet(p:P.region):f p∈V.shell:=cover ▸ mem_range_self p
  have down(p:P.region):f p 2≤0:=V.belowLid _ (actual_wet_spatial_label_belongs_to_the_closed_convex_body V _ (wet p))
  let C:=stockActualSpaceCoordinates
  let H:=C.trans (clampedEye o h hp)
  let xy:C(P.region,ℝ×ℝ):=⟨fun p=>(H (f p)).1,by fun_prop⟩
  let z:C(P.region,ℝ):=⟨fun p=>f p 2,by fun_prop⟩
  have matchxy(p:P.region):xy p=(actualEyeProjection o h (f p) 0,actualEyeProjection o h (f p) 1):=by
    change (o 0+roofScale h (f p 2)*(f p 0-o 0),o 1+roofScale h (f p 2)*(f p 1-o 1))= (o 0+h/(h-f p 2)*(f p 0-o 0),o 1+h/(h-f p 2)*(f p 1-o 1))
    have den:max h (h-f p 2)=h-f p 2:=max_eq_right (by have a:=down p;linarith)
    simp only [roofScale,den]
  let ht:C(P.region,ℝ):=⟨fun p=>|z p|,z.continuous.abs⟩
  obtain ⟨q,hq⟩:=P.hasInterior
  have ne:(univ:Set P.region).Nonempty:=⟨⟨q,interior_subset hq⟩,mem_univ _⟩
  obtain ⟨m,_,greatest⟩:=isCompact_univ.exists_isMaxOn ne ht.continuous.continuousOn
  have small(p:P.region):|z p|≤ht m:=greatest (mem_univ p)
  have comp(a b:P.region)(eq:xy a=xy b):z a=z b:=by
    rw [matchxy,matchxy] at eq
    have same:actualEyeProjection o h (f a)=actualEyeProjection o h (f b):=by
      ext i;fin_cases i;exact congrArg Prod.fst eq;exact congrArg Prod.snd eq
    exact congrArg (fun q:Space=>q 2) (inj (wet a) (wet b) same)
  obtain ⟨k,read,_⟩:=bounded_scalar_motion_factors_through_an_actual_compact_screen xy z (ht m) (abs_nonneg _) small comp
  let kNeg:C(ℝ×ℝ,ℝ):=⟨fun q=> -k q,k.continuous.neg⟩
  let E:Space≃ₜSpace := (H.trans (moveHeight kNeg)).trans C.symm
  refine ⟨E,?_⟩
  intro p
  apply C.injective
  change (xy p,z p+ -k (xy p))=((actualEyeProjection o h (f p) 0,actualEyeProjection o h (f p) 1),0)
  rw [read,add_neg_cancel,matchxy]
end
end ActualFoldingGrid
end

section
open Set Topology Metric Filter OMA.S_mo_395834 FoldedConvexVertex.RelativeAmbientFlow
namespace ActualFoldingGrid
noncomputable section
/-- If only interior material labels are singly covered, the genuine terminal
drawing has a single three-dimensional open chart over its *entire raw
interior*. Boundary labels may carry arbitrarily many coincident layers; no
flat boundary, collar, crease count or presupposed spatial extension is assumed. -/
theorem an_actual_weak_fold_with_pairwise_separated_raw_interior_labels_has_one_spatial_open_partial_homeomorphism_on_the_whole_untrimmed_material_interior
    (P:Blank)(V:Vessel)(f:C(P.region,Space))(cover:range f=V.shell)
    (inj:∀p q:P.region,p.val∈interior P.region → q.val∈interior P.region → f p=f q → p=q):
    ∃A:OpenPartialHomeomorph Space Space,∀p:P.region,p.val∈interior P.region →
      flat p.val∈A.source ∧ A (flat p.val)=f p:=by
  obtain ⟨o,h,hp,eye,onto⟩:=one_true_lid_projective_picture_of_all_material_points_is_exactly_onto_the_filled_original_lid_no_label_omitted_at_its_rim P V f cover
  obtain ⟨E,cam⟩:=any_genuine_aperture_perspective_injective_on_the_wet_spatial_shell_has_one_global_ambient_realization_exact_on_every_labeled_material_point P V f cover o h hp eye
  let I:=interior P.region
  let inc:C(↥I,P.region):=⟨fun p=>⟨p.val,interior_subset p.property⟩,by apply Continuous.subtype_mk;exact continuous_subtype_val⟩
  let g:C(↥I,Plane):=⟨fun p=>wetXY (E (f (inc p))),wetXY_ct.comp (E.continuous.comp (f.continuous.comp inc.continuous))⟩
  have eg(p:↥I):E (f (inc p))=flat (g p):=by
    have e:=cam (inc p);change E (f (inc p))=flat (wetXY (E (f (inc p))));rw [e]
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
end

section
open Set Topology Metric Filter OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
/-- An embedded disk reading forces a nonzero index at its physical center;
we retain the logarithm obstruction itself, not just the set-valued fact that
the image contains a neighborhood. -/
theorem the_rim_of_a_true_injective_material_disk_has_no_logarithm_about_its_registered_center
    (f:C(stockPlaneUnitDisk,Plane))(inj:Function.Injective f):
    let c:stockPlaneUnitDisk:=⟨0,mem_closedBall_self zero_le_one⟩
    let E:=Complex.orthonormalBasisOneI.repr.symm
    ¬∃L:C(stockPlaneUnitRim,ℂ),∀z,Complex.exp (L z)=E (f (stockRimToModelDisk z)-f c):=by
  intro c E; rintro ⟨L,log⟩
  let D:C(Time×stockPlaneUnitRim,ℂ):=⟨fun u=>E (f (stockRimToModelDisk u.2)-f (genuineNegativeRadialDiskRay u)),
    E.continuous.comp ((f.continuous.comp (stockRimToModelDisk.continuous.comp continuous_snd)).sub (f.continuous.comp genuineNegativeRadialDiskRay.continuous))⟩
  obtain ⟨δ,dp,sep⟩:=an_actual_injective_planar_stock_disk_has_a_positive_separation_between_every_rim_mark_and_its_whole_opposite_radius f inj
  have non(u:Time×stockPlaneUnitRim):D u≠0:=by
    intro eq
    have bad:f (stockRimToModelDisk u.2)=f (genuineNegativeRadialDiskRay u):=sub_eq_zero.mp (E.injective (eq.trans (map_zero E).symm))
    have z:=sep u;rw [bad,dist_self] at z;exact dp.not_ge z
  have r0(z:stockPlaneUnitRim):genuineNegativeRadialDiskRay (0,z)=c:=by apply Subtype.ext;change -((0:ℝ) • z.val)=0;simp
  have r1(z:stockPlaneUnitRim):genuineNegativeRadialDiskRay (1,z)=stockRimToModelDisk (stockMarkAntipode z):=by
    apply Subtype.ext;change -((1:ℝ) • z.val)= -z.val;simp
  have start(z:stockPlaneUnitRim):Complex.exp (L z)=D (0,z):=by change Complex.exp (L z)=E (_-f (genuineNegativeRadialDiskRay (0,z)));rw [r0];exact log z
  let B(z:stockPlaneUnitRim):ℂ:=E (f (stockRimToModelDisk z)-f (stockRimToModelDisk (stockMarkAntipode z)))
  have final(z:stockPlaneUnitRim):D (1,z)=B z:=by dsimp only [D,B,ContinuousMap.coe_mk];rw [r1]
  have od(z:stockPlaneUnitRim):B (stockMarkAntipode z) = -B z:=by
    dsimp only [B];rw [stockMarkAntipode_twice,←map_neg,neg_sub]
  obtain ⟨M,ex⟩:=a_nonzero_material_vector_homotopy_transports_its_logarithm D non L start
  exact an_odd_nowhere_vanishing_true_material_circle_reading_has_no_continuous_logarithm B
    (fun z=>by rw [←final];exact non (1,z)) od ⟨M,fun z=>(ex z).trans (final z)⟩
/-- The nonzero local index of a genuinely injective small disk propagates to
every true enclosing rim of an original material disk, provided its center is
the only material label over its physical reading. Other fibers, including
outer boundary gluings, are completely unrestricted. -/
theorem a_unique_regular_original_center_forces_the_actual_entire_material_rim_to_have_nonzero_local_index
    (f:C(stockPlaneUnitDisk,Plane))(s:ℝ)(sp:0< s)(sl:s≤1)
    (inner:∀p q:stockPlaneUnitDisk,‖p.val‖≤ s → ‖q.val‖≤ s → f p=f q → p=q)
    (c:stockPlaneUnitDisk)(center:c.val=0)(only:∀p:stockPlaneUnitDisk,f p=f c → p=c):
    let E:=Complex.orthonormalBasisOneI.repr.symm
    ¬∃L:C(stockPlaneUnitRim,ℂ),∀z,Complex.exp (L z)=E (f (stockRimToModelDisk z)-f c):=by
  intro E; rintro ⟨L,log⟩
  have ub(p:stockPlaneUnitDisk):‖p.val‖≤1:=by simpa only [dist_zero_right] using mem_closedBall.mp p.property
  have rim(z:stockPlaneUnitRim):‖z.val‖=1:=by simpa only [dist_zero_right] using mem_sphere.mp z.property
  have normP(p:stockPlaneUnitDisk):‖s • p.val‖≤ s:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos sp];exact mul_le_of_le_one_right sp.le (ub p)
  let A:C(stockPlaneUnitDisk,stockPlaneUnitDisk):=⟨fun p=>⟨s • p.val,mem_closedBall.mpr (by rw [dist_zero_right];exact (normP p).trans sl)⟩,
    by apply Continuous.subtype_mk; change Continuous (fun p:stockPlaneUnitDisk=>s • p.val);fun_prop⟩
  have one:Function.Injective (f.comp A):=by
    intro p q eq
    have e:=inner (A p) (A q) (normP p) (normP q) eq
    have ev:=congrArg Subtype.val e
    exact Subtype.ext ((smul_right_injective _ sp.ne') ev)
  let k(t:Time):ℝ:=(1-t.val)+t.val*s
  have kl(t:Time):0<k t ∧ k t≤1:=by
    have a:=t.property.1;have b:=t.property.2;dsimp [k];constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr sl)]
    · nlinarith [mul_nonneg a (sub_nonneg.mpr sl)]
  let path:C(Time×stockPlaneUnitRim,stockPlaneUnitDisk):=⟨fun u=>⟨k u.1 • u.2.val,mem_closedBall.mpr (by
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (kl _).1,rim,mul_one];exact (kl _).2)⟩,
    by apply Continuous.subtype_mk;change Continuous (fun u:Time×stockPlaneUnitRim=>k u.1 • u.2.val);dsimp [k];fun_prop⟩
  let Z:C(Time×stockPlaneUnitRim,ℂ):=⟨fun u=>E (f (path u)-f c),E.continuous.comp ((f.continuous.comp path.continuous).sub continuous_const)⟩
  have nz(u:Time×stockPlaneUnitRim):Z u≠0:=by
    intro eq;have id:=only (path u) (sub_eq_zero.mp (E.injective (eq.trans (map_zero E).symm)))
    have n:=congrArg (fun p:stockPlaneUnitDisk=>‖p.val‖) id
    change ‖k u.1 • u.2.val‖=‖c.val‖ at n;rw [center,norm_zero,norm_smul,Real.norm_eq_abs,abs_of_pos (kl _).1,rim,mul_one] at n
    exact (kl _).1.ne' n
  have p0(z:stockPlaneUnitRim):path (0,z)=stockRimToModelDisk z:=by apply Subtype.ext;change ((1-(0:ℝ))+0*s) • z.val=z.val;simp
  have p1(z:stockPlaneUnitRim):path (1,z)=A (stockRimToModelDisk z):=by apply Subtype.ext;change ((1-(1:ℝ))+1*s) • z.val=s • z.val;simp
  have zero:A (⟨0,mem_closedBall_self zero_le_one⟩:stockPlaneUnitDisk)=c:=by apply Subtype.ext;change s • 0=c.val;rw [center,smul_zero]
  have first(z:stockPlaneUnitRim):Complex.exp (L z)=Z (0,z):=by change Complex.exp (L z)=E (f (path (0,z))-f c);rw [p0];exact log z
  obtain ⟨M,finish⟩:=a_nonzero_material_vector_homotopy_transports_its_logarithm Z nz L first
  apply the_rim_of_a_true_injective_material_disk_has_no_logarithm_about_its_registered_center (f.comp A) one
  refine ⟨M,?_⟩;intro z
  have q:=finish z;change Complex.exp (M z)=E (f (path (1,z))-f c) at q
  change Complex.exp (M z)=E (f (A (stockRimToModelDisk z))-f (A _));rwa [p1,←zero] at q
end
end ActualFoldingGrid
open Set Topology Metric Filter OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
/-- A nonzero index can be spent over its entire component away from the raw
rim. In particular every pole strictly closer to the center reading than any
actual boundary mark is covered by some actual material point. -/
theorem one_nonzero_material_disk_index_covers_the_entire_ball_up_to_the_true_outer_rim
    (f:C(stockPlaneUnitDisk,Plane))(a y:Plane)
    (regular:¬∃L:C(stockPlaneUnitRim,ℂ),∀z,Complex.exp (L z)=Complex.orthonormalBasisOneI.repr.symm (f (stockRimToModelDisk z)-a))
    (near:∀z:stockPlaneUnitRim,dist y a<dist (f (stockRimToModelDisk z)) a):y∈range f:=by
  by_contra miss
  let c:stockPlaneUnitDisk:=⟨0,mem_closedBall_self zero_le_one⟩
  let D:=closedBall (0:Plane) 1
  letI:ContractibleSpace D:=(convex_closedBall (0:Plane) (1:ℝ)).contractibleSpace ⟨0,c.property⟩
  letI:LocallyPathConnectedSpace D:=(convex_closedBall (0:Plane) (1:ℝ)).locallyPathConnectedSpace
  let E:=Complex.orthonormalBasisOneI.repr.symm
  let F:C(stockPlaneUnitDisk,ℂ):=⟨fun p=>E (f p-y),E.continuous.comp (f.continuous.sub continuous_const)⟩
  have n(p:stockPlaneUnitDisk):F p≠0:=by
    intro eq;exact miss ⟨p,sub_eq_zero.mp (E.injective (eq.trans (map_zero E).symm))⟩
  obtain ⟨L,⟨_,lift⟩,_⟩:=Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts F (Complex.exp_log (n c)) (fun p=>n p)
  let u(t:Time):Plane:=(1-t.val) • (y-a)+a
  have ct:Continuous u:=((continuous_const.sub continuous_subtype_val).smul continuous_const).add continuous_const
  have displacement(t:Time):dist (u t) a≤dist y a:=by
    rw [dist_eq_norm,dist_eq_norm];dsimp [u];rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith [t.property.2])]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [t.property.1])
  let Z:C(Time×stockPlaneUnitRim,ℂ):=⟨fun p=>E (f (stockRimToModelDisk p.2)-u p.1),
    E.continuous.comp ((f.continuous.comp (stockRimToModelDisk.continuous.comp continuous_snd)).sub (ct.comp continuous_fst))⟩
  have nz(p:Time×stockPlaneUnitRim):Z p≠0:=by
    intro eq;have id:f (stockRimToModelDisk p.2)=u p.1:=sub_eq_zero.mp (E.injective (eq.trans (map_zero E).symm))
    exact (near p.2).not_ge (by rw [id];exact displacement p.1)
  have z0:u 0=y:=by change (1-(0:ℝ)) • (y-a)+a=y;simp
  have z1:u 1=a:=by change (1-(1:ℝ)) • (y-a)+a=a;simp
  have first(z:stockPlaneUnitRim):Complex.exp ((L.comp stockRimToModelDisk) z)=Z (0,z):=by
    have e:=congrFun lift (stockRimToModelDisk z)
    change Complex.exp (L (stockRimToModelDisk z))=E (f (stockRimToModelDisk z)-u 0);rw [z0];exact e
  obtain ⟨M,finish⟩:=a_nonzero_material_vector_homotopy_transports_its_logarithm Z nz (L.comp stockRimToModelDisk) first
  apply regular;refine ⟨M,?_⟩;intro z
  have t:=finish z;change Complex.exp (M z)=E (f (stockRimToModelDisk z)-u 1) at t;rwa [z1] at t
/-- Finiteness of the other fibers is not required: the only data inside
are injectivity on one small genuine disk and uniqueness of its center label.
The boundary-distance bound is sharp already for affine planar disks. -/
theorem every_single_regular_center_of_an_arbitrarily_folded_spanning_material_disk_has_the_full_boundary_distance_coverage_estimate
    (f:C(stockPlaneUnitDisk,Plane))(s:ℝ)(sp:0< s)(sl:s≤1)
    (inner:∀p q:stockPlaneUnitDisk,‖p.val‖≤ s → ‖q.val‖≤ s → f p=f q → p=q)
    (c:stockPlaneUnitDisk)(center:c.val=0)(only:∀p:stockPlaneUnitDisk,f p=f c → p=c)
    (y:Plane)(near:∀z:stockPlaneUnitRim,dist y (f c)<dist (f (stockRimToModelDisk z)) (f c)):
    y∈range f:=one_nonzero_material_disk_index_covers_the_entire_ball_up_to_the_true_outer_rim f (f c) y
      (a_unique_regular_original_center_forces_the_actual_entire_material_rim_to_have_nonzero_local_index f s sp sl inner c center only) near
end
end ActualFoldingGrid
open Set Topology Metric Filter OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
/-- Raw-coordinate, directly usable form of the local topological degree
estimate. No global condition on the stock or its target is used here. -/
theorem one_regular_single_material_label_forces_an_arbitrary_genuine_stock_patch_to_cover_every_closer_reading
    {P:Set Plane}(f:C(↥P,Plane))(q:↥P)(R:ℝ)(rp:0<R)(inside:closedBall q.val R⊆P)
    (s:ℝ)(sp:0< s)(inj:∀x y:↥P,dist x.val q.val< s → dist y.val q.val< s → f x=f y → x=y)
    (single:∀x:↥P,f x=f q → x=q)
    (y:Plane)(near:∀x:↥P,dist x.val q.val=R → dist y (f q)<dist (f x) (f q)):
    ∃x:↥P,dist x.val q.val≤R ∧ f x=y:=by
  let c:stockPlaneUnitDisk:=⟨0,mem_closedBall_self zero_le_one⟩
  let u(z:stockPlaneUnitDisk):Plane:=R • z.val+q.val
  have mag(z:stockPlaneUnitDisk):dist (u z) q.val=R*‖z.val‖:=by
    rw [dist_eq_norm];dsimp [u];rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos rp]
  have bounded(z:stockPlaneUnitDisk):dist (u z) q.val≤R:=by
    rw [mag];have nz:‖z.val‖≤1:=by simpa only [dist_zero_right] using mem_closedBall.mp z.property
    exact mul_le_of_le_one_right rp.le nz
  let A:C(stockPlaneUnitDisk,↥P):=⟨fun z=>⟨u z,inside (mem_closedBall.mpr (bounded z))⟩,by
    apply Continuous.subtype_mk;change Continuous (fun z:stockPlaneUnitDisk=>R • z.val+q.val);fun_prop⟩
  have ac:A c=q:=by apply Subtype.ext;change R • 0+q.val=q.val;simp
  have ai:Function.Injective A:=by
    intro x z same;have v:=congrArg Subtype.val same;change R • x.val+q.val=R • z.val+q.val at v
    exact Subtype.ext ((smul_right_injective _ rp.ne') (add_right_cancel v))
  let t:=min 1 (s/(2*R))
  have pos:0<t:=lt_min zero_lt_one (div_pos sp (by linarith))
  have lim(z:stockPlaneUnitDisk)(zs:‖z.val‖≤t):dist (A z).val q.val< s:=by
    change dist (u z) q.val< s;rw [mag];have b:=zs.trans (min_le_right 1 (s/(2*R)))
    have e:0<2*R:=by linarith
    have d:‖z.val‖*(2*R)≤ s:=(le_div_iff₀ e).mp b
    nlinarith
  let F:=f.comp A
  have i0:∀p z:stockPlaneUnitDisk,‖p.val‖≤t → ‖z.val‖≤t → F p=F z → p=z:=by
    intro p z p0 z0 eq;exact ai (inj (A p) (A z) (lim p p0) (lim z z0) eq)
  have singleton(z:stockPlaneUnitDisk)(eq:F z=F c):z=c:=by
    apply ai;rw [ac];apply single;change f (A z)=f (A c) at eq;rwa [ac] at eq
  have inF:y∈range F:=by
    apply every_single_regular_center_of_an_arbitrarily_folded_spanning_material_disk_has_the_full_boundary_distance_coverage_estimate F t pos (min_le_left _ _) i0 c rfl singleton y
    intro z;change dist y (f (A c))<dist (f (A (stockRimToModelDisk z))) (f (A c));rw [ac]
    apply near;change dist (u (stockRimToModelDisk z)) q.val=R
    rw [mag];have r:‖z.val‖=1:=by simpa only [dist_zero_right] using mem_sphere.mp z.property
    change R*‖z.val‖=R;rw [r,mul_one]
  obtain ⟨z,actual⟩:=inF;exact ⟨A z,bounded z,actual⟩
end
end ActualFoldingGrid
open Set Topology Metric Filter OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
/-- An isolated preimage need not be regular. If true single regular labels
occur arbitrarily near it in the stock, the reading is nevertheless open at
it. This quantitatively fences the original fiber by a compact raw annulus;
no PL link classification or presupposed local univalence is used. -/
theorem an_isolated_material_label_is_open_even_at_original_singularities_when_single_regular_labels_approach_it
    (P:Blank)(f:C(P.region,Plane))(p:P.region)(pi:p.val∈interior P.region)
    (iso:∃r:ℝ,0<r ∧ ∀x:P.region,dist x.val p.val<r → f x=f p → x=p)
    (dense:∀r:ℝ,0<r → ∃q:P.region,dist q.val p.val<r ∧ dist (f q) (f p)<r ∧
      (∀x:P.region,f x=f q → x=q) ∧ ∃s:ℝ,0< s ∧
      ∀x y:P.region,dist x.val q.val< s → dist y.val q.val< s → f x=f y → x=y)
    (η:ℝ)(en:0<η):
    ∃δ:ℝ,0<δ ∧ ∀y:Plane,dist y (f p)<δ → ∃x:P.region,dist x.val p.val<η ∧ f x=y:=by
  letI:CompactSpace P.region:=P.disk.some.symm.compactSpace
  obtain ⟨b,bp,room⟩:=Metric.isOpen_iff.mp isOpen_interior p.val pi
  obtain ⟨r,rp,alone⟩:=iso
  let R:=min η (min r b)
  have pos:0<R:=lt_min en (lt_min rp bp)
  have rη:R≤η:=min_le_left _ _
  have rr:R≤r:=(min_le_right _ _).trans (min_le_left _ _)
  have rb:R≤b:=(min_le_right _ _).trans (min_le_right _ _)
  let K:Set P.region:={x|R/3≤dist x.val p.val ∧ dist x.val p.val≤2*R/3}
  have closed:IsClosed K:=(isClosed_le continuous_const (continuous_subtype_val.dist continuous_const)).inter
    (isClosed_le (continuous_subtype_val.dist continuous_const) continuous_const)
  have absent:f p∉f '' K:=by
    rintro ⟨x,⟨low,hi⟩,eq⟩
    have same:=alone x (by linarith) eq
    rw [same,dist_self] at low;linarith
  obtain ⟨m,mp,out⟩:=Metric.isOpen_iff.mp (closed.isCompact.image f.continuous).isClosed.isOpen_compl (f p) absent
  have far(x:P.region)(xk:x∈K):m≤dist (f x) (f p):=by
    apply le_of_not_gt; intro small
    exact (out (show f x∈ball (f p) m from small)) ⟨x,xk,rfl⟩
  let j:=min (R/8) (m/4)
  have jp:0<j:=lt_min (by linarith) (by linarith)
  obtain ⟨q,qp,qf,only,s,sp,reg⟩:=dense j jp
  have qrp:dist q.val p.val<R/8:=qp.trans_le (min_le_left _ _)
  have qmp:dist (f q) (f p)< m/4:=qf.trans_le (min_le_right _ _)
  have room2(x:Plane)(xin:dist x q.val≤R/2):dist x p.val<7*R/8:=by linarith [dist_triangle x q.val p.val]
  have patch:closedBall q.val (R/2)⊆P.region:=by
    intro x xi;apply interior_subset;apply room
    have e:=room2 _ (mem_closedBall.mp xi);change dist x p.val<b;linarith
  refine ⟨m/4,by linarith,?_⟩;intro y near
  have yq:dist y (f q)< m/2:=by
    have e:=dist_triangle y (f p) (f q);rw [dist_comm (f p) (f q)] at e;linarith
  have bound(x:P.region)(xr:dist x.val q.val=R/2):dist y (f q)<dist (f x) (f q):=by
    have lo:=dist_triangle x.val p.val q.val;rw [dist_comm p.val q.val] at lo
    have hi:=dist_triangle x.val q.val p.val
    have xk:x∈K:=⟨by linarith,by linarith⟩
    have proof:=far x xk;have tri:=dist_triangle (f x) (f q) (f p);linarith
  obtain ⟨x,xi,eq⟩:=one_regular_single_material_label_forces_an_arbitrary_genuine_stock_patch_to_cover_every_closer_reading f q (R/2) (half_pos pos) patch s sp reg only y bound
  exact ⟨x,by have d:=room2 _ xi;linarith,eq⟩
end
end ActualFoldingGrid
open Set Topology Metric Filter OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
/-- Finiteness of the actual fiber follows from finite raw owners on which
the reading is injective; local sheet counts and generic smoothness are not
needed even at a highly multiply represented singular vertex. -/
theorem every_finite_injective_raw_owner_drawing_isolates_each_member_of_every_actual_fiber
    (P:Blank)(f:C(P.region,Plane))(n:ℕ)(v:Fin n→Set Plane)(cover:P.region=⋃i,v i)
    (inj:∀i,InjOn f {p:P.region|p.val∈v i})(p:P.region):
    ∃r:ℝ,0<r ∧ ∀q:P.region,dist q.val p.val<r → f q=f p → q=p:=by
  let B(i:Fin n):Set P.region:={q|q.val∈v i ∧ f q=f p}
  have small(i):Set.Subsingleton (B i):=by intro x hx y hy;exact inj i hx.1 hy.1 (hx.2.trans hy.2.symm)
  have cut:Set.Finite {q:P.region|f q=f p}:=by
    apply (finite_iUnion (fun i=>(small i).finite)).subset
    intro q eq
    have qv:q.val∈⋃i,v i:=cover ▸ q.property;obtain ⟨i,iv⟩:=mem_iUnion.mp qv
    exact mem_iUnion.mpr ⟨i,iv,eq⟩
  let K:Set P.region:={q |f q=f p} \ {p}
  have kc:IsClosed K:=(show K.Finite from cut.sdiff).isClosed
  have pm:p∈Kᶜ:=by simp [K]
  obtain ⟨r,rp,room⟩:=Metric.isOpen_iff.mp kc.isOpen_compl p pm
  refine ⟨r,rp,?_⟩;intro q close same
  by_contra diff;exact (room (show q∈ball p r from close)) ⟨same,by simpa using diff⟩
/-- Dense generic singleness in the *target* actually gives single, locally
one-to-one labels in every raw material neighborhood. The finite closed
triangles give one uncluttered open source patch; planar invariance of domain
is applied on that actual patch before testing target singleness. -/
theorem in_every_original_interior_stock_neighborhood_a_genuinely_single_regular_label_occurs_if_an_open_saturated_double_sheet_never_occurs
    (P:Blank)(f:C(P.region,Plane))(n:ℕ)(v:Fin n→Set Plane)(cover:P.region=⋃i,v i)
    (closed:∀i,IsClosed (v i))(inj:∀i,InjOn f {p:P.region|p.val∈v i})
    (dense:Dense {y:Plane|∀p q:P.region,f p=y → f q=y → p=q})
    (p:P.region)(pi:p.val∈interior P.region)(η:ℝ)(en:0<η):
    ∃q:P.region,dist q.val p.val<η ∧ dist (f q) (f p)<η ∧
      (∀x:P.region,f x=f q → x=q) ∧ ∃s:ℝ,0< s ∧
      ∀x y:P.region,dist x.val q.val< s → dist y.val q.val< s → f x=f y → x=y:=by
  classical
  have emptyFront(i:Fin n):interior (frontier (v i))=∅:=by
    apply Set.eq_empty_iff_forall_notMem.mpr;intro x hx
    exact (interior_subset hx).2 (interior_mono (frontier_subset_iff_isClosed.mpr (closed i)) hx)
  have reg:Dense (⋂i,(frontier (v i))ᶜ):=dense_iInter_of_isOpen
    (fun i=>isClosed_frontier.isOpen_compl) (fun i=>interior_eq_empty_iff_dense_compl.mp (emptyFront i))
  obtain ⟨d,dp,lim⟩:=Metric.continuousAt_iff.mp (f.continuous.continuousAt (x:=p)) η en
  let W:=ball p.val (min η d)∩interior P.region
  have wo:IsOpen W:=isOpen_ball.inter isOpen_interior
  have pn:p.val∈W:=⟨mem_ball_self (lt_min en dp),pi⟩
  obtain ⟨x,xw,xf⟩:=reg.inter_open_nonempty W wo ⟨p.val,pn⟩
  have region:x∈P.region:=interior_subset xw.2
  rw [cover] at region;obtain ⟨i,ix⟩:=mem_iUnion.mp region
  have xi:x∈interior (v i):=by
    by_contra no
    apply (mem_iInter.mp xf i)
    exact ⟨subset_closure ix,no⟩
  let T:=W∩interior (v i)
  have ot:IsOpen T:=wo.inter isOpen_interior
  let A:C(↥T,P.region):=⟨fun z=>⟨z.val,interior_subset z.property.1.2⟩,by apply Continuous.subtype_mk;exact continuous_subtype_val⟩
  let F:=f.comp A
  have fi:Function.Injective F:=by
    intro a b eq
    have e:=inj i (show A a∈{p:P.region|p.val∈v i} from (show a.val∈v i from interior_subset a.property.2))
      (show A b∈{p:P.region|p.val∈v i} from (show b.val∈v i from interior_subset b.property.2)) eq
    exact Subtype.ext (congrArg (fun z:P.region=>z.val) e)
  have home:=every_injective_continuous_drawing_of_an_open_original_planar_material_set_into_the_plane_is_a_genuine_open_embedding ot F fi
  let w:↥T:=⟨x,xw,xi⟩
  obtain ⟨y,⟨z,zy⟩,unique⟩:=dense.inter_open_nonempty (range F) home.isOpen_range ⟨F w,mem_range_self w⟩
  let q:=A z
  have close:dist q.val p.val< min η d:=z.property.1.1
  obtain ⟨s,sp,room⟩:=Metric.isOpen_iff.mp (isOpen_interior (s:=v i)) z.val z.property.2
  exact ⟨q,close.trans_le (min_le_left _ _),lim (close.trans_le (min_le_right _ _)),
    fun b eq=>unique b q (eq.trans zy) zy,s,sp,fun a b ha hb eq=>inj i (show a.val∈v i from interior_subset (room ha)) (show b.val∈v i from interior_subset (room hb)) eq⟩
end
end ActualFoldingGrid
open Set Topology Metric Filter OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
/-- Finite closed owner charts and generic single sheets force *every pair*
of interior labels to be distinct, even if a space-filling subdivision has
arbitrary folds across edges or many coincident vertices at the outset. -/
theorem an_actual_finitely_charted_material_disk_with_dense_single_readings_has_no_two_coincident_raw_interior_labels
    (P:Blank)(f:C(P.region,Plane))(n:ℕ)(v:Fin n→Set Plane)(cover:P.region=⋃i,v i)
    (closed:∀i,IsClosed (v i))(inj:∀i,InjOn f {p:P.region|p.val∈v i})
    (dense:Dense {y:Plane|∀p q:P.region,f p=y → f q=y → p=q})
    (p q:P.region)(pi:p.val∈interior P.region)(qi:q.val∈interior P.region)(same:f p=f q):p=q:=by
  by_contra unlike
  have pos:0<dist p.val q.val:=dist_pos.mpr (fun e=>unlike (Subtype.ext e))
  let r:=dist p.val q.val/3
  have rp:0<r:=by dsimp [r];linarith
  have hit(a:P.region)(ai:a.val∈interior P.region):∃δ:ℝ,0<δ ∧ ∀y:Plane,dist y (f a)<δ → ∃x:P.region,dist x.val a.val<r ∧ f x=y:=
    an_isolated_material_label_is_open_even_at_original_singularities_when_single_regular_labels_approach_it P f a ai
      (every_finite_injective_raw_owner_drawing_isolates_each_member_of_every_actual_fiber P f n v cover inj a)
      (in_every_original_interior_stock_neighborhood_a_genuinely_single_regular_label_occurs_if_an_open_saturated_double_sheet_never_occurs P f n v cover closed inj dense a ai) r rp
  obtain ⟨b,bp,left⟩:=hit p pi;obtain ⟨c,cp,right⟩:=hit q qi
  have non:(ball (f p) (min b c)).Nonempty:=⟨f p,mem_ball_self (lt_min bp cp)⟩
  obtain ⟨y,near,unique⟩:=dense.inter_open_nonempty _ isOpen_ball non
  have d:dist y (f p)< min b c:=near
  obtain ⟨u,up,uy⟩:=left y (d.trans_le (min_le_left _ _))
  obtain ⟨w,wq,wy⟩:=right y (by rw [←same];exact d.trans_le (min_le_right _ _))
  have eq:=unique u w uy wy;rw [←eq] at wq
  have tri:=dist_triangle p.val u.val q.val;rw [dist_comm p.val u.val] at tri
  dsimp [r] at up wq;linarith
end
end ActualFoldingGrid
open Set Topology Metric Filter OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
end
end ActualFoldingGrid
end

section
open Set Topology Metric Filter OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
/-- Finite closed owner charts turn failure of generic uniqueness into a
specific open target disk carrying two different continuous original material
readouts, separated by a fixed positive material distance at every point.
No differentiability, local regularity or predetermined sheet order. -/
theorem finite_closed_material_owner_drawings_either_have_dense_single_readings_or_two_uniformly_separated_label_sections_on_a_whole_target_ball
    {X:Type*}[MetricSpace X][CompactSpace X](f:C(X,Plane))(n:ℕ)(v:Fin n→Set X)
    (cover:∀p:X,∃i,p∈v i)(closed:∀i,IsClosed (v i))(injective:∀i,InjOn f (v i)):
    Dense {y:Plane|∀p q:X,f p=y → f q=y → p=q} ∨
     ∃(y:Plane)(r d:ℝ),0<r ∧ 0<d ∧ ∃i j:Fin n,i≠j ∧
      ∃a b:C(↥(ball y r),X),∀z,f (a z)=z.val ∧ f (b z)=z.val ∧
       a z∈v i ∧ b z∈v j ∧ d≤dist (a z) (b z):=by
  classical
  let D:Set Plane:={y|∀p q:X,f p=y → f q=y → p=q}
  by_cases yes:Dense D
  · exact Or.inl yes
  right
  obtain ⟨U,uo,un,void⟩:∃U:Set Plane,IsOpen U ∧ U.Nonempty ∧ ¬(U∩D).Nonempty:=by
    by_contra! h
    exact yes (dense_iff_inter_open.mpr (fun U uo un=>h U uo un))
  let j(i:Fin n):C(↥(v i),Plane):=⟨fun p=>f p.val,f.continuous.comp continuous_subtype_val⟩
  let K(i:Fin n):Set Plane:=range (j i)
  have kc(i:Fin n):IsCompact (K i):=by
    letI :CompactSpace (↥(v i)):=isCompact_iff_compactSpace.mp (closed i).isCompact
    exact isCompact_range (j i).continuous
  have inv(i:Fin n):Function.Injective (j i):=by
    intro p q eq;exact Subtype.ext (injective i p.property q.property eq)
  let e(i:Fin n):↥(v i) ≃ₜ ↥(K i):=by
    letI :CompactSpace (↥(v i)):=isCompact_iff_compactSpace.mp (closed i).isCompact
    exact ((j i).continuous.isClosedEmbedding (inv i)).isEmbedding.toHomeomorph
  have ev(i:Fin n)(p:↥(v i)):((e i) p).val=f p.val:=rfl
  have emptyFr(i:Fin n):interior (frontier (K i))=∅:=by
    apply Set.eq_empty_iff_forall_notMem.mpr;intro x hx
    exact (interior_subset hx).2 (interior_mono (frontier_subset_iff_isClosed.mpr (kc i).isClosed) hx)
  have reg:Dense (⋂i,(frontier (K i))ᶜ):=dense_iInter_of_isOpen
    (fun i=>isClosed_frontier.isOpen_compl) (fun i=>interior_eq_empty_iff_dense_compl.mp (emptyFr i))
  obtain ⟨y,yu,yr⟩:=reg.inter_open_nonempty U uo un
  have multiple:¬∀p q:X,f p=y → f q=y → p=q:=fun h=>void ⟨y,yu,h⟩
  push_neg at multiple;obtain ⟨p,q,py,qy,diff⟩:=multiple
  obtain ⟨i,iv⟩:=cover p;obtain ⟨k,kv⟩:=cover q
  have ik:i≠k:=by intro he;subst k;exact diff (injective i iv kv (py.trans qy.symm))
  have interiorHit(a:Fin n)(x:X)(xa:x∈v a)(xy:f x=y):y∈interior (K a):=by
    have mem:y∈K a:=⟨⟨x,xa⟩,xy⟩
    by_contra outside;exact (mem_iInter.mp yr a) ⟨subset_closure mem,outside⟩
  let W:=interior (K i)∩interior (K k)
  have wo:IsOpen W:=isOpen_interior.inter isOpen_interior
  have yw:y∈W:=⟨interiorHit i p iv py,interiorHit k q kv qy⟩
  let w:↥W:=⟨y,yw⟩
  have sections(a:Fin n)(incl:W⊆K a):∃g:C(↥W,X),∀z:↥W,g z∈v a ∧ f (g z)=z.val:=by
    let t:C(↥W,↥(K a)):=⟨fun z=>⟨z.val,incl z.property⟩,by apply Continuous.subtype_mk;exact continuous_subtype_val⟩
    let g:C(↥W,X):=⟨fun z=>((e a).symm (t z)).val,continuous_subtype_val.comp ((e a).symm.continuous.comp t.continuous)⟩
    refine ⟨g,?_⟩;intro z
    refine ⟨((e a).symm (t z)).property,?_⟩
    change f ((e a).symm (t z)).val=z.val
    exact (ev a ((e a).symm (t z))).symm.trans (congrArg (fun u:↥(K a)=>u.val) ((e a).apply_symm_apply (t z)))
  obtain ⟨A,a⟩:=sections i (fun _ hx=>interior_subset hx.1)
  obtain ⟨B,b⟩:=sections k (fun _ hx=>interior_subset hx.2)
  have ap:A w=p:=injective i (a w).1 iv ((a w).2.trans py.symm)
  have bq:B w=q:=injective k (b w).1 kv ((b w).2.trans qy.symm)
  let d:=dist p q/2
  have dp:0<d:=half_pos (dist_pos.mpr diff)
  let S:Set (↥W):={z|d<dist (A z) (B z)}
  have so:IsOpen S:=isOpen_lt continuous_const (A.continuous.dist B.continuous)
  have ws:w∈S:=by change d<dist (A w) (B w);rw [ap,bq];exact half_lt_self (dist_pos.mpr diff)
  have openImage:IsOpen (Subtype.val '' S):=wo.isOpenMap_subtype_val _ so
  obtain ⟨r,rp,room⟩:=Metric.isOpen_iff.mp openImage y ⟨w,ws,rfl⟩
  have incl:ball y r⊆W:=by intro z hz;obtain ⟨u,_,eq⟩:=room hz;exact eq ▸ u.property
  let jW:C(↥(ball y r),↥W):=⟨fun z=>⟨z.val,incl z.property⟩,by apply Continuous.subtype_mk;exact continuous_subtype_val⟩
  refine ⟨y,r,d,rp,dp,i,k,ik,A.comp jW,B.comp jW,?_⟩;intro z
  obtain ⟨u,us,eq⟩:=room z.property
  have zz:u=jW z:=Subtype.ext eq
  refine ⟨(a _).2,(b _).2,(a _).1,(b _).1,?_⟩
  change d≤dist (A (jW z)) (B (jW z));rw [←zz];exact le_of_lt us
end
end ActualFoldingGrid
open Set Topology Metric Filter OMA.S_mo_395834 FoldedConvexVertex.RelativeAmbientFlow
namespace ActualFoldingGrid
noncomputable section
end
end ActualFoldingGrid
end

section
open Set Topology Metric Filter OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
/-- Two continuous matching rigid owners over an open spatial window
contain two equal-radius, disjoint *round balls in the actual material*
on which the rigid images coincide exactly. No curved perspective
coordinates appear in the conclusion or assumed bounds on their distortion. -/
theorem two_continuous_separated_rigid_owner_sections_over_a_wet_window_contain_entire_disjoint_congruent_round_material_balls_with_exactly_the_same_spatial_image
    (P:Blank)(f:C(P.region,Space))(y:Plane)(r:ℝ)(rp:0<r)
    (a b:C(↥(ball y r),P.region))(ai:Function.Injective a)(bi:Function.Injective b)
    (T U:Plane→ᵃⁱ[ℝ]Space)
    (left:∀z,f (a z)=T (a z).val)(right:∀z,f (b z)=U (b z).val)
    (twin:∀z,f (a z)=f (b z))(sep:a ⟨y,mem_ball_self rp⟩≠b ⟨y,mem_ball_self rp⟩):
    ∃p q:Plane,∃s:ℝ,0<s ∧ 2*s<dist p q ∧ T p=U q ∧
       ball p s⊆interior P.region ∧ ball q s⊆interior P.region ∧
       (∀x:P.region,x.val∈ball p s → f x=T x.val) ∧
       (∀x:P.region,x.val∈ball q s → f x=U x.val) ∧
       T '' ball p s=U '' ball q s:=by
  let c:↥(ball y r):=⟨y,mem_ball_self rp⟩
  let p:Plane:=(a c).val
  let q:Plane:=(b c).val
  let read(j:C(↥(ball y r),P.region)):C(↥(ball y r),Plane):=⟨fun z=>(j z).val,continuous_subtype_val.comp j.continuous⟩
  have openRead(j:C(↥(ball y r),P.region))(ji:Function.Injective j):IsOpen (range (read j)):=by
    apply (every_injective_continuous_drawing_of_an_open_original_planar_material_set_into_the_plane_is_a_genuine_open_embedding isOpen_ball (read j) ?_).isOpen_range
    intro x z eq;exact ji (Subtype.ext eq)
  have fiti(j:C(↥(ball y r),P.region))(ji:Function.Injective j):range (read j)⊆interior P.region:=by
    apply interior_maximal _ (openRead j ji);rintro x ⟨z,rfl⟩;exact (j z).property
  have pd:0<dist p q:=dist_pos.mpr (fun e=>sep (Subtype.ext e))
  obtain ⟨A,ap,la⟩:=Metric.isOpen_iff.mp (openRead a ai) p (mem_range_self c)
  obtain ⟨B,bp,lb⟩:=Metric.isOpen_iff.mp (openRead b bi) q (mem_range_self c)
  let s:=min (min A B) (dist p q/3)
  have sp:0<s:=lt_min (lt_min ap bp) (by exact div_pos pd (by norm_num))
  have sl:2*s<dist p q:=by have z:s≤dist p q/3:=min_le_right _ _;linarith
  have pa:ball p s⊆range (read a):=(ball_subset_ball ((min_le_left _ _).trans (min_le_left A B))).trans la
  have qb:ball q s⊆range (read b):=(ball_subset_ball ((min_le_left _ _).trans (min_le_right A B))).trans lb
  have distEq(z:↥(ball y r)):dist (a z).val p=dist (b z).val q:=by
    calc
      _ = dist (T (a z).val) (T (a c).val):=(T.isometry.dist_eq _ _).symm
      _ = dist (U (b z).val) (U (b c).val):=by rw [←left,←left,twin z,twin c,right,right]
      _ = _:=U.isometry.dist_eq _ _
  refine ⟨p,q,s,sp,sl,(left c).symm.trans ((twin c).trans (right c)),pa.trans (fiti a ai),qb.trans (fiti b bi),?_,?_,?_⟩
  · intro x hx;obtain ⟨z,hz⟩:=pa hx
    have e:a z=x:=Subtype.ext hz
    exact e ▸ left z
  · intro x hx;obtain ⟨z,hz⟩:=qb hx
    have e:b z=x:=Subtype.ext hz
    exact e ▸ right z
  · apply Set.Subset.antisymm
    · rintro w ⟨x,hx,rfl⟩;obtain ⟨z,hz⟩:=pa hx;change (a z).val=x at hz;subst x
      exact ⟨(b z).val,(show dist (b z).val q<s from (distEq z).symm.trans_lt (mem_ball.mp hx)),(right z).symm.trans ((twin z).symm.trans (left z))⟩
    · rintro w ⟨x,hx,rfl⟩;obtain ⟨z,hz⟩:=qb hx;change (b z).val=x at hz;subst x
      exact ⟨(a z).val,(show dist (a z).val p<s from (distEq z).trans_lt (mem_ball.mp hx)),(left z).symm.trans ((twin z).trans (right z))⟩
end
end ActualFoldingGrid
open Set Topology Metric Filter OMA.S_mo_395834 FoldedConvexVertex.RelativeAmbientFlow
namespace ActualFoldingGrid
noncomputable section
/-- Not just a fiber or even an open patch on a distorted screen:
an interior coincidence anywhere forces two actual positive-area
congruent material disks whose rigid physical images coincide as sets,
with the same spatial center and a positive gap on the original stock. -/
theorem any_two_coincident_interior_labels_in_any_genuine_finite_crease_wet_material_stock_force_two_disjoint_equal_round_raw_disks_with_identical_rigid_space_images
    (P:Blank)(V:Vessel)(f:C(P.region,Space))(creases:HasCreasePattern P f)(cover:range f=V.shell)
    (p q:P.region)(pi:p.val∈interior P.region)(qi:q.val∈interior P.region)(eq:f p=f q)(diff:p≠q):
    ∃u v:Plane,∃s:ℝ,∃T U:Plane→ᵃⁱ[ℝ]Space,0<s ∧ 2*s<dist u v ∧ T u=U v ∧
       ball u s⊆interior P.region ∧ ball v s⊆interior P.region ∧
       (∀x:P.region,x.val∈ball u s → f x=T x.val) ∧ (∀x:P.region,x.val∈ball v s → f x=U x.val) ∧
       T '' ball u s=U '' ball v s:=by
  letI :CompactSpace P.region:=P.disk.some.symm.compactSpace
  obtain ⟨o,h,hp,eye,onto⟩:=one_true_lid_projective_picture_of_all_material_points_is_exactly_onto_the_filled_original_lid_no_label_omitted_at_its_rim P V f cover
  obtain ⟨E,cam⟩:=any_genuine_aperture_perspective_injective_on_the_wet_spatial_shell_has_one_global_ambient_realization_exact_on_every_labeled_material_point P V f cover o h hp eye
  let B:C(Space,Plane):=⟨fun x=>wetXY (E x),wetXY_ct.comp E.continuous⟩
  let g:=B.comp f
  have eg(p:P.region):E (f p)=flat (g p):=by
    change E (f p)=flat (wetXY (E (f p)));rw [cam]
    have xy(q:Plane):wetXY (flat q)=q:=by ext i;fin_cases i <;>rfl
    rw [xy]
  have sep {p q:P.region}(e:g p=g q):f p=f q:=E.injective ((eg p).trans ((congrArg flat e).trans (eg q).symm))
  obtain ⟨n,v,region,onFace⟩:=creases
  let raw(i:Fin n):Set P.region:={p|p.val∈triangle (v i)}
  have cls(i:Fin n):IsClosed (triangle (v i)):=((Set.finite_range (v i)).isCompact_convexHull ℝ).isClosed
  have closed(i:Fin n):IsClosed (raw i):=(cls i).preimage continuous_subtype_val
  have owners(p:P.region):∃i,p∈raw i:=by
    obtain ⟨i,iv⟩:=mem_iUnion.mp (show p.val∈⋃i,triangle (v i) from region ▸ p.property);exact ⟨i,iv⟩
  have inj(i:Fin n):InjOn g (raw i):=by
    obtain ⟨T,fit⟩:=onFace i;intro p pi q qi e;have truef:=sep e
    rw [fit p pi,fit q qi] at truef;exact Subtype.ext (T.injective truef)
  rcases finite_closed_material_owner_drawings_either_have_dense_single_readings_or_two_uniformly_separated_label_sections_on_a_whole_target_ball g n raw owners closed inj with gener|⟨y,r,d,rp,dp,i,j,ij,a,b,wit⟩

  · exact False.elim (diff (an_actual_finitely_charted_material_disk_with_dense_single_readings_has_no_two_coincident_raw_interior_labels P g n (fun i=>triangle (v i)) region cls inj gener p q pi qi (congrArg B eq)))
  · obtain ⟨T,ta⟩:=onFace i;obtain ⟨U,ub⟩:=onFace j
    have left0(z):f (a z)=T (a z).val:=ta _ (wit z).2.2.1
    have right0(z):f (b z)=U (b z).val:=ub _ (wit z).2.2.2.1
    have same(z):f (a z)=f (b z):=sep ((wit z).1.trans (wit z).2.1.symm)
    have ai:Function.Injective a:=by
      intro u v e;apply Subtype.ext;exact (wit u).1.symm.trans ((congrArg g e).trans (wit v).1)
    have bi:Function.Injective b:=by
      intro u v e;apply Subtype.ext;exact (wit u).2.1.symm.trans ((congrArg g e).trans (wit v).2.1)
    let c:↥(ball y r):=⟨y,mem_ball_self rp⟩
    have apart:a c≠b c:=dist_pos.mp (dp.trans_le (wit c).2.2.2.2)
    obtain ⟨u,v,s,sp,far,mid,insideA,insideB,drawA,drawB,path⟩:=two_continuous_separated_rigid_owner_sections_over_a_wet_window_contain_entire_disjoint_congruent_round_material_balls_with_exactly_the_same_spatial_image P f y r rp a b ai bi T U left0 right0 same apart
    exact ⟨u,v,s,T,U,sp,far,mid,insideA,insideB,drawA,drawB,path⟩
end
end ActualFoldingGrid
open Set Topology Metric Filter OMA.S_mo_395834 FoldedConvexVertex.RelativeAmbientFlow
namespace ActualFoldingGrid
noncomputable section
end
end ActualFoldingGrid
end

open OMA.S_mo_395834 Set Topology Metric ActualFoldingGrid
theorem OMA.solution : OMA.R_mo_395834_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro P V f crease cover
  by_cases single:∀p q:P.region,p.val∈interior P.region → q.val∈interior P.region → f p=f q → p=q
  · exact Or.inl (an_actual_weak_fold_with_pairwise_separated_raw_interior_labels_has_one_spatial_open_partial_homeomorphism_on_the_whole_untrimmed_material_interior P V f cover single)
  · push Not at single
    obtain ⟨p,q,pi,qi,eq,diff⟩:=single
    exact Or.inr (any_two_coincident_interior_labels_in_any_genuine_finite_crease_wet_material_stock_force_two_disjoint_equal_round_raw_disks_with_identical_rigid_space_images P V f crease cover p q pi qi eq diff)
