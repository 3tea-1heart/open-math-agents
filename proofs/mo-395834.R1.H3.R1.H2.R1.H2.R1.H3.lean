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
open Set Topology Metric
namespace GenuineStarStockCompression
noncomputable section
private theorem radially_ordered_positive_multiplier_is_injective
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (m : V → ℝ) (positive : ∀ x,0 < m x)
    (outward : ∀ x : V,∀ t : ℝ, 0≤t → t≤1 → m (t • x) ≤ m x) :
    Function.Injective (fun x : V => m x • x) := by
  intro x y heq
  change m x • x = m y • y at heq
  have cmp (a b : V) (eq : m a • a=m b • b) : m a ≤ m b := by
    by_contra! h
    let t := m b / m a
    have tn : 0 ≤ t := (div_pos (positive b) (positive a)).le
    have to1 : t ≤ 1 := (div_le_one (positive a)).mpr h.le
    have raw : t • b = a := by
      calc
        t • b = (m a)⁻¹ • (m b • b) := by rw [smul_smul];congr 1; dsimp [t];ring
        _ = (m a)⁻¹ • (m a • a) := congrArg (fun v => (m a)⁻¹ • v) eq.symm
        _ = a := by rw [smul_smul,inv_mul_cancel₀ (positive a).ne',one_smul]
    have hh := outward b t tn to1
    rw [raw] at hh
    exact (not_le_of_gt h) hh
  have mEq := le_antisymm (cmp x y heq) (cmp y x heq.symm)
  rw [←mEq] at heq
  have h := congrArg (fun v : V => (m x)⁻¹ • v) heq
  simpa [smul_smul,(positive x).ne'] using h
/-- Uniform radial compression on a closed star-shaped set, with exact
identity outside its arbitrary prescribed metric tube. Star-shaped does not
mean convex and the boundary is not required to be a polar graph. -/
theorem arbitrary_thin_tube_contains_the_support_of_a_true_uniform_compression_of_a_star_stock
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    (A : Set V) (ac : IsCompact A) (zero : (0:V)∈A)
    (star : ∀ x ∈ A,∀ t:ℝ,0≤t → t≤1 → t • x ∈ A)
    {δ ℓ : ℝ} (dp : 0<δ) (lp : 0<ℓ) (lo : ℓ≤1) :
    ∃ G : V ≃ₜ V, (∀ a∈A, G a=ℓ • a) ∧ (∀ x : V,δ ≤ infDist x A → G x=x) := by
  let m (x : V) := ℓ+(1-ℓ)*(min 1 (infDist x A/δ))
  have floorM (x : V) : ℓ ≤ m x := by
    dsimp [m]; have h : 0 ≤ min 1 (infDist x A/δ) :=
      le_min zero_le_one (div_nonneg infDist_nonneg dp.le)
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) h]
  have posM (x : V) := lp.trans_le (floorM x)
  have dn (x : V) (t : ℝ) (tn : 0≤t) (to1 : t≤1) : infDist (t • x) A ≤ infDist x A := by
    obtain ⟨y,hy,eq⟩ := ac.isClosed.exists_infDist_eq_dist ⟨0,zero⟩ x
    calc
      infDist (t • x) A ≤ dist (t • x) (t • y) := infDist_le_dist_of_mem (star y hy t tn to1)
      _ = t * dist x y := by rw [dist_eq_norm,dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg tn]
      _ ≤ dist x y := by nlinarith [mul_nonneg (sub_nonneg.mpr to1) (dist_nonneg (x:=x) (y:=y))]
      _ = _ := eq.symm
  have order (x : V) (t : ℝ) (tn : 0≤t) (to1 : t≤1) : m (t • x) ≤ m x := by
    dsimp [m]
    gcongr
    exact dn x t tn to1
  have cm : Continuous m := by
    dsimp [m];fun_prop
  let F : V → V := fun x => m x • x
  have cf : Continuous F := cm.smul continuous_id
  have inj : Function.Injective F := radially_ordered_positive_multiplier_is_injective m posM order
  have sur : Function.Surjective F := by
    intro y
    let h (t:ℝ) := t*m (t • y)
    have ch : Continuous h := continuous_id.mul (cm.comp (continuous_id.smul continuous_const))
    have fin : 1 ≤ h ℓ⁻¹ := by
      calc
        1 = ℓ⁻¹*ℓ := (inv_mul_cancel₀ lp.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (floorM _) (inv_nonneg.mpr lp.le)
    obtain ⟨t,_,ht⟩ := intermediate_value_Icc (a := (0:ℝ)) (b := ℓ⁻¹)
      (inv_nonneg.mpr lp.le) ch.continuousOn (show 1∈Icc (h 0) (h ℓ⁻¹) from ⟨by simp [h],fin⟩)
    refine ⟨t•y,?_⟩
    change m (t • y) • (t • y)=y
    rw [smul_smul,mul_comm,show t*m (t • y)=1 from ht,one_smul]
  have proper : IsProperMap F := by
    apply isProperMap_iff_tendsto_cocompact.mpr
    refine ⟨cf,Filter.tendsto_cocompact_cocompact_of_norm (fun ε=>?_)⟩
    refine ⟨ε/ℓ,?_⟩
    intro x hx
    change ε < ‖m x • x‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (posM x)]
    have cost := (div_lt_iff₀ lp).mp hx
    nlinarith [mul_le_mul_of_nonneg_right (floorM x) (norm_nonneg x)]
  let G := (Equiv.ofBijective F ⟨inj,sur⟩).toHomeomorphOfContinuousClosed cf proper.isClosedMap
  refine ⟨G,?_,?_⟩
  · intro a ha
    change m a • a=ℓ • a
    simp [m,infDist_zero_of_mem ha]
  · intro x hx
    change m x • x=x
    have hd : 1 ≤ infDist x A/δ := (one_le_div dp).mpr hx
    simp [m,min_eq_left hd]
end
end GenuineStarStockCompression
end

section
open Set Topology
namespace GenuineLocalSolidExtension
noncomputable section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
private theorem protected_mem {K U : Set X} (KU : K ⊆ U) (g : X ≃ₜ X)
    (fix : ∀ x ∉ K, g x = x) {x : X} (hx : x ∈ U) : g x ∈ U := by
  by_contra ng
  have nK : g x ∉ K := fun h => ng (KU h)
  have he : g x = x := g.injective (fix (g x) nK)
  exact ng (he.symm ▸ hx)
private theorem symm_outside {K : Set X} (g : X ≃ₜ X)
    (fix : ∀ x ∉ K, g x = x) : ∀ x ∉ K, g.symm x = x := by
  intro x hx
  apply g.injective
  rw [g.apply_symm_apply, fix x hx]
private noncomputable def conjExtend (e : OpenPartialHomeomorph X Y) (g : X ≃ₜ X) (y : Y) : Y := by
  classical
  exact if y ∈ e.target then e (g (e.symm y)) else y
private theorem conj_on (e : OpenPartialHomeomorph X Y) (g : X ≃ₜ X)
    {x : X} (h : x ∈ e.source) : conjExtend e g (e x) = e (g x) := by
  classical
  simp [conjExtend, e.map_source h, e.left_inv h]
private theorem conj_off (e : OpenPartialHomeomorph X Y) (g : X ≃ₜ X)
    {K : Set X} (fix : ∀ x ∉ K, g x = x) {y : Y} (h : y ∉ e '' K) :
    conjExtend e g y = y := by
  classical
  by_cases hy : y ∈ e.target
  · have nk : e.symm y ∉ K := fun q => h ⟨e.symm y,q,e.right_inv hy⟩
    simp [conjExtend,hy,fix _ nk,e.right_inv hy]
  · simp [conjExtend,hy]
private theorem conj_cont (e : OpenPartialHomeomorph X Y) (g : X ≃ₜ X)
    {K : Set X} (kc : IsCompact K) (ku : K ⊆ e.source) (fix : ∀ x ∉ K, g x=x) :
    Continuous (conjExtend e g) := by
  classical
  have closed : IsClosed (e '' K) := (kc.image_of_continuousOn (e.continuousOn.mono ku)).isClosed
  apply continuous_iff_continuousAt.mpr
  intro y
  by_cases hy : y ∈ e.target
  · have he := e.continuousAt (protected_mem ku g fix (e.map_target hy))
    have hg := g.continuous.continuousAt.comp (e.symm.continuousAt hy)
    apply (he.comp (f := fun z : Y => g (e.symm z)) (x := y) hg).congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    simp [conjExtend,hz,Function.comp_def]
  · have hp : y ∈ (e '' K)ᶜ := fun ⟨x,hx,he⟩ => hy (he ▸ e.map_source (ku hx))
    apply continuousAt_id.congr_of_eventuallyEq
    filter_upwards [closed.isOpen_compl.mem_nhds hp] with z hz
    exact conj_off e g fix hz
private theorem undo_inside (e : OpenPartialHomeomorph X Y) (g : X ≃ₜ X)
    {K : Set X} (ku : K ⊆ e.source) (fix : ∀ x ∉ K, g x=x) (y : Y) :
    conjExtend e g.symm (conjExtend e g y) = y := by
  classical
  by_cases hy : y ∈ e.target
  · have hx := e.map_target hy
    have hh : conjExtend e g y = e (g (e.symm y)) := by simp [conjExtend,hy]
    rw [hh]
    rw [conj_on e g.symm (protected_mem ku g fix hx),g.symm_apply_apply,e.right_inv hy]
  · simp [conjExtend,hy]
/-- Transplant an actual material compression through a local solid chart,
with no prescribed behavior outside the compact support of that compression. -/
theorem whole_ambient_transplant (e : OpenPartialHomeomorph X Y) (g : X ≃ₜ X)
    {K : Set X} (kc : IsCompact K) (ku : K ⊆ e.source) (fix : ∀ x ∉ K, g x=x) :
    ∃ G : Y ≃ₜ Y, (∀ x ∈ e.source, G (e x) = e (g x)) ∧ ∀ y ∉ e '' K, G y = y := by
  let G : Y ≃ₜ Y := {
    toFun := conjExtend e g
    invFun := conjExtend e g.symm
    left_inv := undo_inside e g ku fix
    right_inv := undo_inside e g.symm ku (symm_outside g fix)
    continuous_toFun := conj_cont e g kc ku fix
    continuous_invFun := conj_cont e g.symm kc ku (symm_outside g fix) }
  exact ⟨G,fun _ hx => conj_on e g hx,fun _ hy => conj_off e g fix hy⟩
end
end GenuineLocalSolidExtension
end

section
open Set Topology Metric
namespace GenuineLocalSolidExtension
noncomputable section
/-- Two local solid charts, neither globally extendible as input, admit a
global transition on the *entire* parameter stock. The input global frame
is required to match the two charts only at surface parameters near zero.
Unlike a global source rechart, this works on any open parameter pocket. -/
theorem two_local_ambient_pockets_with_a_common_material_germ_have_a_global_transition_on_their_whole_star_parameter_stock
    {V X Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    (j:OpenPartialHomeomorph V X)(k:OpenPartialHomeomorph V Y)
    (S:Set V)(sc:IsCompact S)(zero:(0:V)∈S)
    (star:∀u∈S,∀t:ℝ,0≤t → t≤1 → t • u∈S)(src:S⊆j.source)(dst:S⊆k.source)
    (Q:X≃ₜY)(h:ℝ)(hp:0<h)(germ:∀u∈S,‖u‖<h → Q (j u)=k u):
    ∃H:X≃ₜY,∀u∈S,H (j u)=k u:=by
  obtain ⟨δ,dp,room⟩:=sc.exists_cthickening_subset_open
    (j.open_source.inter k.open_source) (fun u hu=>⟨src hu,dst hu⟩)
  let K:=cthickening δ S
  have kc:IsCompact K:=sc.cthickening
  obtain ⟨b,hb⟩:=sc.bddAbove_image (f:=fun u:V=>‖u‖) continuous_norm.continuousOn
  let R:=|b|+1
  have rp:0<R:=by dsimp [R];positivity
  let t:=min 1 (h/R)
  have tp:0<t:=lt_min zero_lt_one (div_pos hp rp)
  have tl:t≤1:=min_le_left _ _
  have paid:t*R≤h:=(le_div_iff₀ rp).mp (min_le_right 1 _)
  obtain ⟨g,uniform,off⟩:=GenuineStarStockCompression.arbitrary_thin_tube_contains_the_support_of_a_true_uniform_compression_of_a_star_stock S sc zero star dp tp tl
  have fix:∀x∉K,g x=x:=by
    intro x nx;apply off
    by_contra! less
    obtain ⟨u,hu,distEq⟩:=sc.exists_infDist_eq_dist ⟨0,zero⟩ x
    exact nx (mem_cthickening_of_dist_le _ _ _ _ hu (distEq ▸ less.le))
  obtain ⟨G,gs,_⟩:=whole_ambient_transplant j g kc (fun u hu=>(room hu).1) fix
  obtain ⟨L,ls,_⟩:=whole_ambient_transplant k g kc (fun u hu=>(room hu).2) fix
  refine ⟨(G.trans Q).trans L.symm,?_⟩
  intro u hu;apply L.injective
  change L (L.symm (Q (G (j u))))=L (k u)
  rw [L.apply_symm_apply,gs u (src hu),ls u (dst hu),uniform u hu]
  apply germ _ (star u hu t tp.le tl)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos tp]
  have ub:‖u‖≤b:=hb (mem_image_of_mem _ hu)
  have below:‖u‖<R:=by dsimp [R];linarith [le_abs_self b]
  exact (mul_lt_mul_of_pos_left below tp).trans_le paid
end
end GenuineLocalSolidExtension
end

section
namespace GenuineCrossingNumbers
open OMA.S_mo_395834 Set Metric
noncomputable section
def orient (A B Z:Plane) : ℝ :=
  (B 0-A 0)*(Z 1-A 1)-(B 1-A 1)*(Z 0-A 0)
theorem cyclic_orient (a b c:Plane) : orient b c a=orient a b c := by unfold orient;ring
theorem orient_mix (a b x y:Plane) (l m:ℝ) (sum:l+m=1) :
    orient a b (l • x+m • y)=l*orient a b x+m*orient a b y := by
  simp only [orient,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  linear_combination (a 1*b 0-a 0*b 1)*sum
theorem hull_halfspace (a b:Plane) (s:Set Plane) (t:ℝ)
    (test:∀ x∈s,0≤t*orient a b x) : ∀ x∈convexHull ℝ s,0≤t*orient a b x := by
  have cv:Convex ℝ {x:Plane|0≤t*orient a b x} := by
    intro x hx y hy l m lp mp tot
    change 0≤t* orient a b (l •x + m •y)
    change 0≤t*orient a b x at hx;change 0≤t*orient a b y at hy
    rw [orient_mix _ _ _ _ _ _ tot]
    nlinarith only [mul_nonneg lp hx,mul_nonneg mp hy]
  exact fun _ hx=>convexHull_min test cv hx
theorem all_sign (A B C Z:Plane) (inT:Z∈triangle ![A,B,C]) (t:ℝ)
    (ok:0≤t*orient A B C) :
    0≤t*orient A B Z ∧ 0≤t*orient B C Z ∧ 0≤t*orient C A Z := by
  have test (p q:Plane) (ha:0≤t*orient p q A) (hb:0≤t*orient p q B) (hc:0≤t*orient p q C) :
      0≤t*orient p q Z := by
    apply hull_halfspace p q (Set.range ![A,B,C]) t _ Z inT
    rintro _ ⟨i,rfl⟩;fin_cases i <;> assumption
  have da (a b:Plane) : orient a b a=0 := by unfold orient;ring
  have db (a b:Plane) : orient a b b=0 := by unfold orient;ring
  exact ⟨test _ _ (by simp [da]) (by simp [db]) ok,
    test _ _ (by rwa [cyclic_orient]) (by simp [da]) (by simp [db]),
    test _ _ (by simp [db]) (by simpa only [cyclic_orient C A B,cyclic_orient A B C] using ok)
      (by simp [da])⟩
theorem member_strict_triangle(A B C:Plane)(a b c:ℝ)(pa:0≤a)(pb:0≤b)(pc:0≤c)(sum:a+b+c=1):
    a • A+b • B+c • C∈triangle ![A,B,C]:=by
  let w:Fin 3→ℝ:=![a,b,c]
  let Z:Fin 3→Plane:=![A,B,C]
  have ok(i:Fin 3):0≤w i:=by fin_cases i;exact pa;exact pb;exact pc
  have one:(∑i:Fin 3,w i)=1:=by simpa [w,Fin.sum_univ_three] using sum
  have e:= (convex_convexHull ℝ (range Z)).sum_mem (fun i (_:i∈Finset.univ)=>ok i) one
      (fun i (_:i∈Finset.univ)=>subset_convexHull ℝ _ (mem_range_self i))
  simpa [w,Z,triangle,Fin.sum_univ_three] using e
end
end GenuineCrossingNumbers
namespace ActualFoldingGrid
open OMA.S_mo_395834 GenuineCrossingNumbers Set Metric Filter
noncomputable section
/-- A finite family of positive clearances permits a single margin. -/
theorem finite_common_fourfold_margin(S:Finset ℝ)(pos:∀x∈S,0<x):∃r:ℝ,0<r ∧ ∀x∈S,4*r<x:=by
  induction S using Finset.induction_on with
  | empty=>exact ⟨1,by norm_num,by simp⟩
  | @insert a S ha ih=>
    have ap:=pos a (Finset.mem_insert_self _ _)
    obtain ⟨r,rp,small⟩:=ih (fun x mx=>pos x (Finset.mem_insert_of_mem mx))
    refine ⟨min r (a/8),lt_min rp (by linarith),?_⟩
    intro x h
    rcases Finset.mem_insert.mp h with e|m
    · subst x;linarith [min_le_right r (a/8)]
    · linarith [min_le_left r (a/8),small x m]
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 GenuineCrossingNumbers Set Metric Filter
noncomputable section
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 GenuineCrossingNumbers Set Metric Filter
noncomputable section
/-- Points near a material center cannot lie on a closed crease chart
which does not contain that center. This remains true at material boundary
and at degenerate or multiply crossing subdivision lines. -/
theorem finite_closed_chart_star {X:Type*}[PseudoMetricSpace X]{n:ℕ}(T:Fin n→Set X)
    (cl:∀i,IsClosed (T i))(p:X):
    ∃r:ℝ,0<r ∧ ∀q:X,dist q p<r→∀i,q∈T i→p∈T i:=by
  classical
  let B:=fun i:Fin n=>if p∈T i then ∅ else T i
  have closed(i):IsClosed (B i):=by dsimp [B];split;exact isClosed_empty;exact cl _
  have g:IsClosed (⋃i,B i):=isClosed_iUnion_of_finite closed
  have h:p∈(⋃i,B i)ᶜ:=by
    intro m;obtain ⟨i,ii⟩:=mem_iUnion.mp m;by_cases hit:p∈T i <;>simp [B,hit] at ii
  obtain ⟨r,rp,room⟩:=Metric.isOpen_iff.mp g.isOpen_compl p h
  refine ⟨r,rp,?_⟩;intro q close i qi;by_contra missed
  exact room (mem_ball.mpr close) (mem_iUnion.mpr ⟨i,by simpa [B,missed] using qi⟩)
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 GenuineCrossingNumbers Set Metric Filter
noncomputable section
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 GenuineCrossingNumbers Set Metric Filter
noncomputable section
/-- Each positive part of each ray in this small ball has constant
membership in S, including directions running exactly on creases. -/
def conicalAt (S:Set Plane)(p:Plane):Prop:=∃r:ℝ,0<r ∧ ∀v:Plane,∀a b:ℝ,0<a→0<b→
   dist (p+a • v) p<r→dist (p+b • v) p<r→(p+a • v∈S ↔ p+b • v∈S)
theorem finite_intersection_conical_at {n:ℕ}(S:Fin n→Set Plane)(p:Plane)(ok:∀i,conicalAt (S i) p):
    conicalAt (⋂i,S i) p:=by
  classical
  choose r rp h using ok
  obtain ⟨ε,ep,e⟩:=finite_common_fourfold_margin (Finset.univ.image r) (by
    intro x m;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp m;exact rp i)
  have sm(i:Fin n):ε<r i:=by have z:=e (r i) (Finset.mem_image_of_mem r (Finset.mem_univ _));linarith
  refine ⟨ε,ep,?_⟩;intro v a b ap bp ad bd
  simp only [mem_iInter];exact forall_congr' (fun i=>h i v a b ap bp (ad.trans (sm i)) (bd.trans (sm i)))
theorem honest_affine_halfspace_is_locally_conical (g:Plane→ℝ)(c:Continuous g)(p:Plane)
    (rad:∀v:Plane,∃d:ℝ,∀t:ℝ,g (p+t • v)=g p+t*d):conicalAt {q|0≤g q} p:=by
  by_cases z:g p=0
  · refine ⟨1,by norm_num,?_⟩;intro v a b ap bp _ _
    obtain ⟨d,h⟩:=rad v;change (0≤g (p+a • v)) ↔ (0≤g (p+b • v))
    rw [h a,h b,z,zero_add,zero_add]
    simp [ap,bp]
  · rcases lt_or_gt_of_ne z with neg|pos
    · obtain ⟨r,rp,closed⟩:=Metric.isOpen_iff.mp (isOpen_lt c continuous_const) p neg
      refine ⟨r,rp,?_⟩;intro v a b _ _ ad bd
      change (0≤g (p+a • v)) ↔ (0≤g (p+b • v))
      have l:g (p+a • v)<0:=closed (mem_ball.mpr ad)
      have k:g (p+b • v)<0:=closed (mem_ball.mpr bd)
      exact iff_of_false (not_le_of_gt l) (not_le_of_gt k)
    · obtain ⟨r,rp,closed⟩:=Metric.isOpen_iff.mp (isOpen_lt continuous_const c) p pos
      refine ⟨r,rp,?_⟩;intro v a b _ _ ad bd
      exact iff_of_true (show 0≤g (p+a • v) from le_of_lt (closed (mem_ball.mpr ad)))
        (show 0≤g (p+b • v) from le_of_lt (closed (mem_ball.mpr bd)))
theorem edge_halfspace_is_locally_conical (A B p:Plane)(k:ℝ):
    conicalAt {q|0≤k*orient A B q} p:=by
  apply honest_affine_halfspace_is_locally_conical _ (by unfold orient;fun_prop)
  intro v;refine ⟨k*((B 0-A 0)*v 1-(B 1-A 1)*v 0),?_⟩
  intro t;simp only [orient,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul];ring
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 GenuineCrossingNumbers Set Metric Filter
noncomputable section
/-- The weak signed edge tests characterize the ENTIRE triangle including
closed edges, not just its interior. -/
theorem whole_triangle_three_closed_sides (A B C q:Plane)(bad:orient A B C≠0):
    q∈triangle ![A,B,C] ↔ 0≤orient A B C*orient A B q ∧
       0≤orient A B C*orient B C q ∧ 0≤orient A B C*orient C A q:=by
  constructor
  · intro h;exact all_sign A B C q h (orient A B C) (mul_self_nonneg _)
  · rintro ⟨u,v,w⟩
    let d:=orient A B C
    have nd:d≠0:=bad
    have plus(t:ℝ)(h:0≤d*t):0≤t/d:=by
      rcases lt_or_gt_of_ne nd with dn|dp
      · exact div_nonneg_of_nonpos (nonpos_of_mul_nonneg_right h dn) dn.le
      · exact div_nonneg (nonneg_of_mul_nonneg_right h dp) dp.le
    let x:=orient B C q/d;let y:=orient C A q/d;let z:=orient A B q/d
    have dsum:orient B C q+orient C A q+orient A B q=orient A B C:=by unfold orient;ring
    have sum:x+y+z=1:=by dsimp [x,y,z];field_simp [nd];exact dsum
    have m:=member_strict_triangle A B C x y z (plus _ v) (plus _ w) (plus _ u) sum
    have e:x • A+y • B+z • C=q:=by
      ext k
      fin_cases k
      · change orient B C q/d*A 0+orient C A q/d*B 0+orient A B q/d*C 0=q 0
        field_simp [nd];dsimp [d,orient];ring
      · change orient B C q/d*A 1+orient C A q/d*B 1+orient A B q/d*C 1=q 1
        field_simp [nd];dsimp [d,orient];ring
    rwa [e] at m
theorem nondegenerate_stock_triangle_locally_conical (A B C p:Plane)(det:orient A B C≠0):
    conicalAt (triangle ![A,B,C]) p:=by
  let k:=orient A B C
  let H:Fin 3→Set Plane:=![{q|0≤k*orient A B q},{q|0≤k*orient B C q},{q|0≤k*orient C A q}]
  have g(i:Fin 3):conicalAt (H i) p:=by
    fin_cases i <;>exact edge_halfspace_is_locally_conical _ _ _ _
  have eq:triangle ![A,B,C]=⋂i,H i:=by
    ext q;rw [whole_triangle_three_closed_sides _ _ _ _ det,mem_iInter]
    constructor
    · rintro ⟨u,v,w⟩ i;fin_cases i;exact u;exact v;exact w
    · intro h;exact ⟨h 0,h 1,h 2⟩
  rw [eq];exact finite_intersection_conical_at H p g
theorem true_collinear_coordinates (A B q:Plane)(nd:A≠B)(h:orient A B q=0):
    ∃i:Fin 2,B i≠A i ∧ q=A+((q i-A i)/(B i-A i)) • (B-A):=by
  by_cases e:B 0=A 0
  · have f:B 1≠A 1:=by intro h;apply nd;ext j;fin_cases j;exact e.symm;exact h.symm
    refine ⟨1,f,?_⟩
    ext j;fin_cases j
    · change q 0=A 0+(q 1-A 1)/(B 1-A 1)*(B 0-A 0)
      rw [e,sub_self,mul_zero,add_zero]
      unfold orient at h;rw [e,sub_self,zero_mul,zero_sub] at h
      have m: (B 1-A 1)*(q 0-A 0)=0:=by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp m).resolve_left (sub_ne_zero.mpr f))
    · change q 1=A 1+(q 1-A 1)/(B 1-A 1)*(B 1-A 1)
      field_simp [sub_ne_zero.mpr f];ring
  · refine ⟨0,e,?_⟩;ext j;fin_cases j
    · change q 0=A 0+(q 0-A 0)/(B 0-A 0)*(B 0-A 0)
      field_simp [sub_ne_zero.mpr e];ring
    · change q 1=A 1+(q 0-A 0)/(B 0-A 0)*(B 1-A 1)
      field_simp [sub_ne_zero.mpr e];unfold orient at h;nlinarith only [h]
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 GenuineCrossingNumbers Set Metric Filter
noncomputable section
def materialEdgeScore (A B q:Plane):ℝ:=(B 0-A 0)*(q 0-A 0)+(B 1-A 1)*(q 1-A 1)
theorem real_segment_closed_tests(A B q:Plane)(nd:A≠B):
    q∈segment ℝ A B ↔ orient A B q=0 ∧ 0≤ materialEdgeScore A B q ∧
        materialEdgeScore A B q≤ materialEdgeScore A B B:=by
  let L:=materialEdgeScore A B B
  have lp:0<L:=by
    by_cases h:A 0=B 0
    · have hp:B 1-A 1≠0:=sub_ne_zero.mpr (by intro z;apply nd;ext i;fin_cases i;exact h;exact z.symm)
      dsimp [L,materialEdgeScore];nlinarith [sq_pos_of_ne_zero hp,sq_nonneg (B 0-A 0)]
    · dsimp [L,materialEdgeScore];nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm h)),sq_nonneg (B 1-A 1)]
  have score(t:ℝ):materialEdgeScore A B (A+t • (B-A))=t*L:=by
    simp only [materialEdgeScore,L,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul];ring
  constructor
  · rintro ⟨a,b,ap,bp,ab,e⟩
    have same:q=A+b • (B-A):=by
      rw [←e];ext j;simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
      linear_combination A j*ab
    rw [same,score]
    refine ⟨?_,mul_nonneg bp lp.le,?_⟩
    · simp only [orient,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul];ring
    · change b*L≤L;nlinarith [mul_nonneg ap lp.le,congrArg (fun h:ℝ=>h*L) ab]
  · rintro ⟨h,a,b⟩
    obtain ⟨i,_,loc⟩:=true_collinear_coordinates A B q nd h
    let t:=(q i-A i)/(B i-A i)
    have loc':q=A+t • (B-A):=loc
    have eq:materialEdgeScore A B q=t*L:=by rw [loc',score]
    have tp:0≤t:=nonneg_of_mul_nonneg_left (eq ▸ a) lp
    have le:t≤1:=by
      by_contra! h
      have above:=mul_lt_mul_of_pos_right h lp
      rw [one_mul,←eq] at above
      exact above.not_ge b
    refine ⟨1-t,t,by linarith,tp,by ring,?_⟩
    calc (1-t) • A+t • B=A+t • (B-A):=by module
         _=q:=loc'.symm
theorem singleton_locally_conical (A p:Plane):conicalAt {A} p:=by
  by_cases e:p=A
  · subst p;refine ⟨1,by norm_num,?_⟩;intro v a b ap bp _ _
    change (A+a • v=A) ↔ (A+b • v=A);simp [ap.ne',bp.ne']
  · have cl:IsClosed ({A}:Set Plane):=isClosed_singleton
    have near:p∈({A}:Set Plane)ᶜ:=e
    obtain ⟨r,rp,s⟩:=Metric.isOpen_iff.mp cl.isOpen_compl p near
    refine ⟨r,rp,?_⟩;intro v a b _ _ ad bd
    exact iff_of_false (s (mem_ball.mpr ad)) (s (mem_ball.mpr bd))
theorem true_original_segment_locally_conical(A B p:Plane):conicalAt (segment ℝ A B) p:=by
  by_cases eq:A=B
  · subst B;simpa using singleton_locally_conical A p
  let k:=materialEdgeScore A B B
  let H:Fin 4→Set Plane:=![{q|0≤(1:ℝ)*orient A B q},{q|0≤(-1:ℝ)*orient A B q},
    {q|0≤ materialEdgeScore A B q},{q|0≤k-materialEdgeScore A B q}]
  have h(i:Fin 4):conicalAt (H i) p:=by
    fin_cases i
    · exact edge_halfspace_is_locally_conical _ _ _ _
    · exact edge_halfspace_is_locally_conical _ _ _ _
    · apply honest_affine_halfspace_is_locally_conical (materialEdgeScore A B) (by unfold materialEdgeScore;fun_prop)
      intro v;refine ⟨(B 0-A 0)*v 0+(B 1-A 1)*v 1,?_⟩;intro t
      simp only [materialEdgeScore,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul];ring
    · apply honest_affine_halfspace_is_locally_conical (fun q=>k-materialEdgeScore A B q) (by unfold materialEdgeScore;fun_prop)
      intro v;refine ⟨-((B 0-A 0)*v 0+(B 1-A 1)*v 1),?_⟩;intro t
      simp only [materialEdgeScore,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul];ring
  have same:segment ℝ A B=⋂i,H i:=by
    ext q;rw [real_segment_closed_tests _ _ _ eq,mem_iInter];constructor
    · rintro ⟨z,lo,hi⟩ i;fin_cases i
      · change 0≤1*orient A B q;rw [z];norm_num
      · change 0≤-1*orient A B q;rw [z];norm_num
      · exact lo
      · exact sub_nonneg.mpr hi
    · intro test;have l:0≤1*orient A B q:=test 0;have r:0≤-1*orient A B q:=test 1
      exact ⟨by linarith,test 2,sub_nonneg.mp (test 3)⟩
  rw [same];exact finite_intersection_conical_at H p h
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 GenuineCrossingNumbers Set Metric Filter
noncomputable section
theorem every_closed_original_triangle_is_locally_conical(A B C p:Plane):
    conicalAt (triangle ![A,B,C]) p:=by
  by_cases z:orient A B C=0
  swap;exact nondegenerate_stock_triangle_locally_conical A B C p z
  have inside(X Y:Plane)(one:X∈range (![A,B,C]:Fin 3→Plane))(two:Y∈range (![A,B,C]:Fin 3→Plane))
      (h:A∈segment ℝ X Y ∧ B∈segment ℝ X Y ∧ C∈segment ℝ X Y):triangle ![A,B,C]=segment ℝ X Y:=by
    apply Subset.antisymm
    · apply convexHull_min _ (convex_segment X Y);rintro _ ⟨i,rfl⟩
      fin_cases i;exact h.1;exact h.2.1;exact h.2.2
    · exact segment_subset_convexHull one two
  have aa:A∈range (![A,B,C]:Fin 3→Plane):=⟨0,rfl⟩
  have bb:B∈range (![A,B,C]:Fin 3→Plane):=⟨1,rfl⟩
  have cc:C∈range (![A,B,C]:Fin 3→Plane):=⟨2,rfl⟩
  by_cases ab:A=B
  · rw [inside A C aa cc ⟨left_mem_segment _ _ _,ab ▸ left_mem_segment _ _ _,right_mem_segment _ _ _⟩]
    exact true_original_segment_locally_conical _ _ _
  have coll:Collinear ℝ ({A,B,C}:Set Plane):=by
    rw [collinear_iff_of_mem (show A∈({A,B,C}:Set Plane) by simp)]
    refine ⟨B-A,?_⟩;intro x hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl
    · exact ⟨0,by simp⟩
    · exact ⟨1,by simp⟩
    · obtain ⟨i,_,loc⟩:=true_collinear_coordinates A B x ab z
      exact ⟨(x i-A i)/(B i-A i),by simpa only [vadd_eq_add,add_comm] using loc⟩
  rcases coll.wbtw_or_wbtw_or_wbtw with m|m|m
  · rw [inside A C aa cc ⟨left_mem_segment _ _ _,m.mem_segment,right_mem_segment _ _ _⟩]
    exact true_original_segment_locally_conical _ _ _
  · rw [inside B A bb aa ⟨right_mem_segment _ _ _,left_mem_segment _ _ _,m.mem_segment⟩]
    exact true_original_segment_locally_conical _ _ _
  · rw [inside C B cc bb ⟨m.mem_segment,right_mem_segment _ _ _,left_mem_segment _ _ _⟩]
    exact true_original_segment_locally_conical _ _ _
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 GenuineCrossingNumbers Set Metric Filter
noncomputable section
/-- A single radius works for every material direction at a point of the
original blank. Each unit direction either entirely misses the stock or
is present with one and the same exact rigid spatial ray at every
smaller positive radius (and the correct original endpoint marking). -/
theorem whole_original_fold_has_a_scale_independent_rigid_link
    {P:Blank}{f:P.region→Space}(rigid:HasCreasePattern P f)(p:P.region):
    ∃r:ℝ,0<r ∧ ∀v:Plane,‖v‖=1→
       (∀t:ℝ,0<t→t<r→p.val+t • v∉P.region) ∨
       ∃E:Plane→ᵃⁱ[ℝ]Space,E p.val=f p ∧ ‖E.linearIsometry v‖=1 ∧
        ∀t:ℝ,0<t→t<r→∃q:P.region,q.val=p.val+t • v ∧ f q=f p+t • (E.linearIsometry v):=by
  classical
  obtain ⟨n,V,cover,chart⟩:=rigid
  have cone(i:Fin n):conicalAt (triangle (V i)) p.val:=by
    have e:V i=![V i 0,V i 1,V i 2]:=by funext j;fin_cases j <;>rfl
    rw [e];exact every_closed_original_triangle_is_locally_conical _ _ _ _
  choose α pos preserve using cone
  obtain ⟨b,bp,lower⟩:=finite_common_fourfold_margin (Finset.univ.image α) (by
    intro z h;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h;exact pos i)
  have bd(i:Fin n):b<α i:=by have z:=lower (α i) (Finset.mem_image_of_mem α (Finset.mem_univ _));linarith
  obtain ⟨s,sp,star⟩:=finite_closed_chart_star (fun i=>triangle (V i))
    (fun i=>(Set.finite_range (V i)).isClosed_convexHull ℝ) p.val
  let r:=min b s
  have rp:0<r:=lt_min bp sp
  have ra(i:Fin n):r<α i:=lt_of_le_of_lt (min_le_left _ _) (bd i)
  have rs:r≤ s:=min_le_right _ _
  refine ⟨r,rp,?_⟩;intro v normv
  have distance(t:ℝ)(tp:0<t):dist (p.val+t • v) p.val=t:=by
    rw [dist_eq_norm];simp [norm_smul,Real.norm_eq_abs,abs_of_pos tp,normv]
  let t0:=r/2
  have t0p:0<t0:=by dsimp [t0];linarith
  have t0r:t0<r:=by dsimp [t0];linarith
  by_cases inside:p.val+t0 • v∈P.region
  · right
    have m: p.val+t0 • v∈⋃i,triangle (V i):=(Set.ext_iff.mp cover _).mp inside
    obtain ⟨i,mi⟩:=mem_iUnion.mp m
    have cp:=star (p.val+t0 • v) (by rw [distance _ t0p];exact t0r.trans_le rs) i mi
    obtain ⟨E,eq⟩:=chart i
    refine ⟨E,(eq p cp).symm,(E.linearIsometry.norm_map v).trans normv,?_⟩
    intro t tp tr
    have ii:p.val+t • v∈triangle (V i):=(preserve i v t0 t t0p tp
      (by rw [distance _ t0p];exact t0r.trans (ra i))
      (by rw [distance _ tp];exact tr.trans (ra i))).mp mi
    have pst:p.val+t • v∈P.region:=(Set.ext_iff.mp cover _).mpr (mem_iUnion.mpr ⟨i,ii⟩)
    refine ⟨⟨_,pst⟩,rfl,?_⟩;rw [eq _ ii,eq p cp]
    change E (p.val+t • v)=E p.val+t • (E.linearIsometry v)
    calc E (p.val+t • v)=E ((t • v) +ᵥ p.val):=by rw [vadd_eq_add,add_comm]
         _=E p.val+t • (E.linearIsometry v):=by rw [E.map_vadd,map_smul,vadd_eq_add,add_comm]
  · left;intro t tp tr m;apply inside
    obtain ⟨i,mi⟩:=mem_iUnion.mp ((Set.ext_iff.mp cover _).mp m)
    apply (Set.ext_iff.mp cover _).mpr;apply mem_iUnion.mpr;refine ⟨i,?_⟩
    exact (preserve i v t t0 tp t0p (by rw [distance _ tp];exact tr.trans (ra i))
       (by rw [distance _ t0p];exact t0r.trans (ra i))).mp mi
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 GenuineCrossingNumbers Set Metric Filter
noncomputable section
def scaleAbout {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E](p:E)(k:ℝ)(q:E):E:=p+k • (q-p)
theorem scaleAbout_ratio {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E](p v:E){a:ℝ}(an:a≠0)(b:ℝ):
    scaleAbout p (b/a) (p+a • v)=p+b • v:=by
  simp [scaleAbout,smul_smul,an]
theorem scaleAbout_inverse {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E](p q:E){a b:ℝ}(an:a≠0)(bn:b≠0):
    scaleAbout p (a/b) (scaleAbout p (b/a) q)=q:=by
  simp [scaleAbout,smul_smul,an,bn]
/-- The maps linking different small material circles are the genuine
radial homotheties, and the ORIGINAL folded placement intertwines them
with the same radial homothety about the physical vertex. -/
theorem one_real_fold_transports_all_its_local_material_links
    {P:Blank}{f:P.region→Space}(rigid:HasCreasePattern P f)(p:P.region):
    ∃r:ℝ,0<r ∧ ∀a b:ℝ,0<a→a<r→0<b→b<r→∀q:P.region,dist q p=a→
        ∃u:P.region,u.val=scaleAbout p.val (b/a) q.val ∧ dist u p=b ∧ f u=scaleAbout (f p) (b/a) (f q):=by
  obtain ⟨r,rp,link⟩:=whole_original_fold_has_a_scale_independent_rigid_link rigid p
  refine ⟨r,rp,?_⟩;intro a b ap ar bp br q qd
  let v:=a⁻¹ • (q.val-p.val)
  have vn:‖v‖=1:=by
    have d:‖q.val-p.val‖=a:=by exact (dist_eq_norm q.val p.val) ▸ qd
    simp [v,norm_smul,Real.norm_eq_abs,abs_of_pos ap,d,ap.ne']
  have posq:p.val+a • v=q.val:=by simp [v,smul_smul,ap.ne']
  rcases link v vn with absent|⟨E,_,_,all⟩
  · have no:=absent a ap ar;rw [posq] at no;exact (no q.property).elim
  · obtain ⟨q0,old,atQ⟩:=all a ap ar
    have e:q0=q:=Subtype.ext (old.trans posq)
    subst q0
    obtain ⟨u,new,atU⟩:=all b bp br
    refine ⟨u,?_,?_,?_⟩
    · rw [new,←posq,scaleAbout_ratio _ _ ap.ne']
    · change dist u.val p.val=b
      rw [new,dist_eq_norm];simp [norm_smul,Real.norm_eq_abs,abs_of_pos bp,vn]
    · rw [atU,atQ,scaleAbout_ratio _ _ ap.ne']
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 GenuineCrossingNumbers Set Metric Filter
noncomputable section
/-- The actual closed material link in the stock, not an abstract
prescribed circle or an artificially completed link at a raw edge. -/
def stockMetricLink(P:Blank)(x:P.region)(a:ℝ):Set Plane:=P.region∩sphere x.val a
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 GenuineCrossingNumbers Set Metric Filter
noncomputable section
/-- Removing any one point of a product of two non-singleton
path-connected coordinate windows does not disconnect the window. -/
theorem punctured_product_window_is_path_connected {X Y:Type*}[TopologicalSpace X][TopologicalSpace Y]
    {A:Set X}{B:Set Y}(p:X×Y)(ha:IsPathConnected A)(hb:IsPathConnected B)
    (ax:∃x∈A,x≠p.1)(byy:∃y∈B,y≠p.2):
    IsPathConnected ((A ×ˢ B) \ {p}):=by
  obtain ⟨x,hx,xn⟩:=ax;obtain ⟨y,hy,yn⟩:=byy
  let S:=(A ×ˢ B) \ {p}
  have hor{a b:X}{y0:Y}(aa:a∈A)(ab:b∈A)(yy:y0∈B)(safe:y0≠p.2):
      JoinedIn S (a,y0) (b,y0):=by
    apply ((ha.joinedIn a aa b ab).prod (JoinedIn.refl (mem_singleton y0))).mono
    rintro ⟨m,n⟩ ⟨am,bn⟩;change n=y0 at bn;subst n
    exact ⟨⟨am,yy⟩,fun e=>safe (congrArg Prod.snd e)⟩
  have ver{x0:X}{a b:Y}(xx:x0∈A)(aa:a∈B)(ab:b∈B)(safe:x0≠p.1):
      JoinedIn S (x0,a) (x0,b):=by
    apply ((JoinedIn.refl (mem_singleton x0)).prod (hb.joinedIn a aa b ab)).mono
    rintro ⟨m,n⟩ ⟨am,bn⟩;change m=x0 at am;subst m
    exact ⟨⟨xx,bn⟩,fun e=>safe (congrArg Prod.fst e)⟩
  refine ⟨(x,y),⟨⟨hx,hy⟩,fun e=>xn (congrArg Prod.fst e)⟩,?_⟩
  rintro ⟨a,b⟩ ⟨⟨aa,bb⟩,diff⟩;change (a,b)≠p at diff
  by_cases safe:a=p.1
  · have other:b≠p.2:=fun e=>diff (Prod.ext safe e)
    exact (ver hx hy bb xn).trans (hor hx aa bb other)
  · exact (hor hx aa hy yn).trans (ver aa hy bb safe)
theorem time_coordinate_ball_pathconnected (c:Time){r:ℝ}(rp:0<r):IsPathConnected (ball c r):=by
  refine ⟨c,mem_ball_self rp,?_⟩;intro y my
  let h:Path c y:=⟨⟨Set.Icc.convexComb c y,Set.Icc.continuous_convexComb _ _⟩,
                      Set.Icc.convexComb_zero _ _,Set.Icc.convexComb_one _ _⟩
  refine ⟨h,?_⟩;intro t
  change (1-t.val)*c.val+t.val*y.val∈ball c.val r
  exact (convex_ball c.val r) (mem_ball_self rp) (show y.val∈ball c.val r from my)
    (sub_nonneg.mpr t.property.2) t.property.1 (by ring)
theorem time_coordinate_ball_has_another_point(c:Time){r:ℝ}(rp:0<r):∃x∈ball c r,x≠c:=by
  let d:ℝ:=min (r/2) (1/2)
  have dp:0<d:=lt_min (by linarith) (by norm_num)
  have dr:d<r:=lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have dh:d≤1/2:=min_le_right _ _
  by_cases hi:c.val≤1/2
  · let z:Time:=⟨c.val+d,⟨by linarith [c.property.1],by linarith⟩⟩
    refine ⟨z,?_,?_⟩
    · change |(c.val+d)-c.val|<r;simpa [abs_of_pos dp] using dr
    · intro e;have v:=congrArg Subtype.val e;change c.val+d=c.val at v;linarith
  · let z:Time:=⟨c.val-d,⟨by linarith,by linarith [c.property.2]⟩⟩
    refine ⟨z,?_,?_⟩
    · change |(c.val-d)-c.val|<r;rw [show c.val-d-c.val= -d by ring,abs_neg,abs_of_pos dp];exact dr
    · intro e;have v:=congrArg Subtype.val e;change c.val-d=c.val at v;linarith
theorem true_square_punctured_coordinate_window (p:Time×Time){r:ℝ}(rp:0<r):
    IsPathConnected (((ball p.1 r) ×ˢ (ball p.2 r)) \ {p}):=
  punctured_product_window_is_path_connected p (time_coordinate_ball_pathconnected _ rp)
    (time_coordinate_ball_pathconnected _ rp) (time_coordinate_ball_has_another_point _ rp)
    (time_coordinate_ball_has_another_point _ rp)
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 GenuineCrossingNumbers Set Metric Filter
noncomputable section
/-- Punctured path-connected relative neighborhoods inside any chosen
distance in the actual paper. The disk homeomorphism is used, not a
presumption that a nonconvex stock ball is convex. -/
theorem real_blank_has_arbitrarily_small_punctured_path_connected_windows (P:Blank)(p:P.region){r:ℝ}(rp:0<r):
    ∃U:Set P.region,IsOpen U ∧ p∈U ∧ U⊆ball p r ∧ IsPathConnected (U \ {p}):=by
  obtain ⟨H⟩:=P.disk
  obtain ⟨δ,dp,lim⟩:=Metric.continuousAt_iff.mp (H.symm.continuous.continuousAt (x:=H p)) r rp
  let T:=(ball (H p).1 δ) ×ˢ (ball (H p).2 δ)
  let U:=H.symm '' T
  have pI:H p∈T:=⟨mem_ball_self dp,mem_ball_self dp⟩
  have pu:p∈U:=⟨H p,pI,H.symm_apply_apply _⟩
  refine ⟨U,H.symm.isOpenMap T (isOpen_ball.prod isOpen_ball),pu,?_,?_⟩
  · rintro w ⟨q,m,rfl⟩
    have d:dist q (H p)<δ:=by rw [Prod.dist_eq];exact max_lt (mem_ball.mp m.1) (mem_ball.mp m.2)
    exact mem_ball.mpr (by simpa using lim d)
  · have c: IsPathConnected (H.symm '' (T \ {H p})):=
      (true_square_punctured_coordinate_window _ dp).image H.symm.continuous
    rw [Set.image_sdiff H.symm.injective,image_singleton,H.symm_apply_apply] at c
    exact c
/-- Every sufficiently small genuine material angle link of an original
stock lift is path-connected, also at raw stock boundary and corners.
A disconnected fan is impossible. The proof projects a punctured
topological disk window *onto* the entire original spherical link. -/
theorem true_marked_material_vertex_link_is_path_connected
    {P:Blank}{f:P.region→Space}(rigid:HasCreasePattern P f)(p:P.region):
    ∃r:ℝ,0<r ∧ ∀a:ℝ,0<a→a<r→IsPathConnected (stockMetricLink P p a):=by
  obtain ⟨r,rp,h⟩:=one_real_fold_transports_all_its_local_material_links rigid p
  obtain ⟨W,op,pw,ws,pc⟩:=real_blank_has_arbitrarily_small_punctured_path_connected_windows P p rp
  obtain ⟨δ,dp,win⟩:=Metric.isOpen_iff.mp op p pw
  let b:=min δ r/2
  have bp:0<b:=by dsimp [b];exact half_pos (lt_min dp rp)
  have bd:b<δ:=lt_of_lt_of_le (half_lt_self (lt_min dp rp)) (min_le_left _ _)
  have br:b<r:=lt_of_lt_of_le (half_lt_self (lt_min dp rp)) (min_le_right _ _)
  refine ⟨r,rp,?_⟩;intro a ap ar
  let G:=fun q:P.region=>scaleAbout p.val (a/dist q p) q.val
  have cont:ContinuousOn G (W \ {p}):=by
    intro q m;have z:dist q p≠0:=dist_ne_zero.mpr m.2
    exact (continuous_const.continuousAt.add ((continuous_const.continuousAt.div
       ((continuous_id.dist continuous_const).continuousAt) z).smul
       (continuous_subtype_val.sub continuous_const).continuousAt)).continuousWithinAt
  have eq:G '' (W \ {p})=stockMetricLink P p a:=by
    apply Subset.antisymm
    · rintro _ ⟨q,m,rfl⟩
      have qp:0<dist q p:=dist_pos.mpr m.2
      have qr:dist q p<r:=mem_ball.mp (ws m.1)
      obtain ⟨u,eu,du,_⟩:=h (dist q p) a qp qr ap ar q rfl
      change G q∈stockMetricLink P p a;change u.val=G q at eu;rw [←eu]
      exact ⟨u.property,mem_sphere.mpr du⟩
    · intro z zs;let q:P.region:=⟨z,zs.1⟩
      have dq:dist q p=a:=mem_sphere.mp zs.2
      obtain ⟨u,eu,du,_⟩:=h a b ap ar bp br q dq
      have uw:u∈W:=win (mem_ball.mpr (du.trans_lt bd))
      have un:u≠p:=dist_pos.mp (du.symm ▸ bp)
      refine ⟨u,⟨uw,un⟩,?_⟩
      change scaleAbout p.val (a/dist u p) u.val=z;rw [du,eu,scaleAbout_inverse _ _ ap.ne' bp.ne']
  rw [←eq];exact pc.image' cont
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 GenuineCrossingNumbers Set Metric Filter
noncomputable section
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 GenuineCrossingNumbers Set Metric Filter
noncomputable section
theorem actual_scalar_line_distance (p q:Plane)(a b:ℝ)(ap:0<a)(dq:dist q p=a):
    dist (scaleAbout p (b/a) q) q=|b-a|:=by
  have E:scaleAbout p (b/a) q-q=((b-a)/a) • (q-p):=by
    have e:(b-a)/a=b/a-1:=by field_simp [ap.ne']
    rw [e];unfold scaleAbout;module
  rw [dist_eq_norm,E,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos ap,←dist_eq_norm,dq,div_mul_cancel₀ _ ap.ne']
/-- A raw sheet cannot have a single isolated material direction at a
vertex: otherwise removing a nearby point of that ray would disconnect an
arbitrarily small disk neighborhood. This rules out the degenerate
singleton interval without imposing regularity of the blank outline. -/
theorem actual_material_vertex_link_has_two_distinct_real_points
    {P:Blank}{f:P.region→Space}(rigid:HasCreasePattern P f)(p:P.region):
    ∃r:ℝ,0<r ∧ ∀a:ℝ,0<a→a<r→
     ∃x∈stockMetricLink P p a,∃y∈stockMetricLink P p a,x≠y:=by
  obtain ⟨r,rp,h⟩:=one_real_fold_transports_all_its_local_material_links rigid p
  obtain ⟨s,sp,conn⟩:=true_marked_material_vertex_link_is_path_connected rigid p
  refine ⟨min r s,lt_min rp sp,?_⟩;intro a ap small
  have ar:a<r:=small.trans_le (min_le_left _ _)
  obtain ⟨q0,qs⟩:=(conn a ap (small.trans_le (min_le_right _ _))).nonempty
  let q:P.region:=⟨q0,qs.1⟩
  have dq:dist q p=a:=mem_sphere.mp qs.2
  obtain ⟨W,op,qw,_,pc⟩:=real_blank_has_arbitrarily_small_punctured_path_connected_windows P q (show 0<(1:ℝ) by norm_num)
  obtain ⟨δ,dp,win⟩:=Metric.isOpen_iff.mp op q qw
  let t:=min δ (min a (r-a))/2
  have tp:0<t:=half_pos (lt_min dp (lt_min ap (sub_pos.mpr ar)))
  have dt:t<δ:=lt_of_lt_of_le (half_lt_self (lt_min dp (lt_min ap (sub_pos.mpr ar)))) (min_le_left _ _)
  have ta:t<a:=lt_of_lt_of_le (half_lt_self (lt_min dp (lt_min ap (sub_pos.mpr ar)))) ((min_le_right _ _).trans (min_le_left _ _))
  have tr:t<r-a:=lt_of_lt_of_le (half_lt_self (lt_min dp (lt_min ap (sub_pos.mpr ar)))) ((min_le_right _ _).trans (min_le_right _ _))
  have both(b:ℝ)(bp:0<b)(br:b<r)(gap:|b-a|<δ)(ne:b≠a):
    b∈(fun u:P.region=>dist u p) '' (W \ {q}):=by
    obtain ⟨z,ze,zd,_⟩:=h a b ap ar bp br q dq
    have close:dist z q<δ:=by change dist z.val q.val<δ;rw [ze,actual_scalar_line_distance _ _ _ _ ap dq];exact gap
    refine ⟨z,⟨win (mem_ball.mpr close),?_⟩,zd⟩
    intro same;change z=q at same;rw [same,dq] at zd;exact ne zd.symm
  have low:=both (a-t) (by linarith) (by linarith) (by rw [show a-t-a= -t by ring,abs_neg,abs_of_pos tp];exact dt) (by linarith)
  have high:=both (a+t) (by linarith) (by linarith) (by simpa [abs_of_pos tp] using dt) (by linarith)
  have C:=(pc.image (continuous_id.dist continuous_const : Continuous (fun u:P.region=>dist u p))).isConnected.isPreconnected.ordConnected
  have hit:=C.out low high (show a∈Icc (a-t) (a+t) by constructor <;>linarith)
  obtain ⟨z,zm,zd⟩:=hit
  exact ⟨q0,qs,z.val,⟨z.property,mem_sphere.mpr zd⟩,fun e=>zm.2 (Subtype.ext e.symm)⟩
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 GenuineCrossingNumbers Set Metric Filter
noncomputable section
end
end ActualFoldingGrid
end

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
theorem genuine_stock_half_turn_reverses_the_raw_direction (s:ℝ):
    realStockTurn (s+1/2)= -realStockTurn s:=by
  let e:=Complex.orthonormalBasisOneI.repr
  let a:=2*Real.pi*s-Real.pi
  have ang:2*Real.pi*(s+1/2)-Real.pi=a+Real.pi:=by dsimp [a];ring
  have half:circleMap (0:ℂ) 1 (a+Real.pi)= -circleMap 0 1 a:=by
    simp [circleMap,Complex.ofReal_add,add_mul,Complex.exp_add,Complex.exp_pi_mul_I]
  change e (circleMap 0 1 (2*Real.pi*(s+1/2)-Real.pi))= -e (circleMap 0 1 a)
  rw [ang,half];exact e.map_neg _
/-- A winding stock path cannot be shadowed in a single-valued closed
angular chart. The competing radius can be ANY nonnegative real number
at each time, so this also excludes a nonzero field with a global angle
lift on a purported filling. There is no assumption of path simplicity. -/
theorem one_positive_material_turn_conflicts_with_any_closed_real_angle
    (θ α:C(Time,ℝ)){i j:ℕ}(ij:i<j)(start:θ 0=(i:ℝ))(last:θ 1=(j:ℝ))(period:α 0=α 1):
    ∃t:Time,∀rho:ℝ,0≤rho → 1≤dist (rho • realStockTurn (α t)) (realStockTurn (θ t)):=by
  let d:=fun t:Time=>θ t-α t
  have dc:Continuous d:=θ.continuous.sub α.continuous
  let k:ℤ:=⌈d 0-1/2⌉
  have low:d 0≤k+1/2:=by have b:=Int.le_ceil (d 0-1/2);change d 0≤(k:ℝ)+1/2;dsimp [k];linarith
  have adv:(i:ℝ)+1≤j:=by exact_mod_cast (Nat.succ_le_of_lt ij)
  have high:(k:ℝ)+1/2≤d 1:=by
    have e:=Int.ceil_lt_add_one (d 0-1/2)
    change (k:ℝ)+1/2≤θ 1-α 1
    change (⌈θ 0-α 0-1/2⌉:ℝ)<(θ 0-α 0-1/2)+1 at e
    dsimp [k,d];rw [start,last,←period];rw [start] at e;linarith
  obtain ⟨t,_,angle⟩:=isPreconnected_univ.intermediate_value (mem_univ (0:Time)) (mem_univ (1:Time)) dc.continuousOn ⟨low,high⟩
  have expr:θ t=(α t+1/2)+(k:ℝ):=by change θ t-α t=(k:ℝ)+1/2 at angle;linarith
  have per:realStockTurn ((α t+1/2)+(k:ℝ))=realStockTurn (α t+1/2):=by
    simpa using (realStockTurn_full_coordinate.2.1.int_mul k) (α t+1/2)
  have ant:realStockTurn (θ t)= -realStockTurn (α t):=by rw [expr,per,genuine_stock_half_turn_reverses_the_raw_direction]
  refine ⟨t,?_⟩;intro rho hp;rw [ant,dist_eq_norm,sub_neg_eq_add]
  have add:rho • realStockTurn (α t)+realStockTurn (α t)=(rho+1) • realStockTurn (α t):=by rw [add_smul,one_smul]
  rw [add,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤rho+1),realStockTurn_full_coordinate.2.2.1,mul_one];linarith
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
/-- A nonzero planar field on any simply connected, locally path
connected filling has a single continuous raw angular lift. -/
theorem nonzero_planar_field_over_a_simply_connected_filling_has_a_true_stock_angle
    {Y:Type*}[TopologicalSpace Y][SimplyConnectedSpace Y][LocallyPathConnectedSpace Y]
    (F:C(Y,Plane))(nozero:∀y,F y≠0)(y0:Y):
    ∃A:C(Y,ℝ),∀y,∃r:ℝ,0<r ∧ F y=r • realStockTurn (A y):=by
  let e:=Complex.orthonormalBasisOneI.repr
  let g:C(Y,ℂ):=⟨fun y=>e.symm (F y),e.symm.continuous.comp F.continuous⟩
  have nz(y:Y):g y≠0:=by
    intro bad;apply nozero y
    have q:=congrArg (fun z:ℂ=>e z) bad
    change e (e.symm (F y))=e 0 at q
    simpa using q
  obtain ⟨L,⟨_,lift⟩,_⟩:=Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts g
    (Complex.exp_log (nz y0)) (fun y=>nz y)
  let A:=fun y=>(L y).im/(2*Real.pi)+1/2
  have ac:Continuous A:=((Complex.continuous_im.comp L.continuous).div_const _).add continuous_const
  refine ⟨⟨A,ac⟩,?_⟩;intro y
  let z:=L y
  have H:Complex.exp z=g y:=congrFun lift y
  have ang:2*Real.pi*A y-Real.pi=z.im:=by
    dsimp [A,z];field_simp;ring
  have polar:Complex.exp z=(Real.exp z.re) • circleMap 0 1 z.im:=by
    apply Complex.ext
    · simp [Complex.exp_re,circleMap,Complex.real_smul]
    · simp [Complex.exp_im,circleMap,Complex.real_smul,Complex.exp_ofReal_re]
  refine ⟨Real.exp z.re,Real.exp_pos _,?_⟩
  change F y=Real.exp z.re • e (circleMap 0 1 (2*Real.pi*A y-Real.pi))
  rw [ang,←e.map_smul];change F y=e ((Real.exp z.re) • circleMap 0 1 z.im)
  rw [←polar,H];exact (e.apply_symm_apply _).symm
/-- Filling any loop whose planar image stays within unit distance of
a positive-winding marked raw-circle walk necessarily hits the origin.
The endpoint-identified path in the filling need not parametrize an
embedded Jordan curve. -/
theorem every_simply_connected_filling_of_a_faithful_winding_lane_meets_the_missing_center
    {Y:Type*}[TopologicalSpace Y][SimplyConnectedSpace Y][LocallyPathConnectedSpace Y]
    (F:C(Y,Plane))(q:C(Time,Y))(qe:q 0=q 1)(θ:C(Time,ℝ)){i j:ℕ}(ij:i<j)
    (start:θ 0=(i:ℝ))(last:θ 1=(j:ℝ))(near:∀t,dist (F (q t)) (realStockTurn (θ t))<1):
    ∃y,F y=0:=by
  by_contra! none
  obtain ⟨A,read⟩:=nonzero_planar_field_over_a_simply_connected_filling_has_a_true_stock_angle F none (q 0)
  obtain ⟨t,opposed⟩:=one_positive_material_turn_conflicts_with_any_closed_real_angle θ (A.comp q) ij start last (congrArg A qe)
  obtain ⟨r,rp,angle⟩:=read (q t)
  have impossible:=near t;rw [angle] at impossible
  exact (not_lt_of_ge (opposed r rp.le)) impossible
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
/-- An actual logarithm of nonzero raw vectors reads their original
turn coordinate with a positive physical length, on an arbitrary trace. -/
theorem an_actual_material_vector_logarithm_retains_the_original_real_angle
    {X:Type*}[TopologicalSpace X](F:C(X,Plane))(L:C(X,ℂ))
    (lift:∀x,Complex.exp (L x)=Complex.orthonormalBasisOneI.repr.symm (F x)):
    ∃A:C(X,ℝ),∀x,F x=‖F x‖ • realStockTurn (A x):=by
  let e:=Complex.orthonormalBasisOneI.repr
  let A:=fun x:X=>(L x).im/(2*Real.pi)+1/2
  have ac:Continuous A:=((Complex.continuous_im.comp L.continuous).div_const _).add continuous_const
  refine ⟨⟨A,ac⟩,?_⟩;intro x
  let z:=L x
  have ang:2*Real.pi*A x-Real.pi=z.im:=by dsimp [A,z];field_simp;ring
  have polar:Complex.exp z=(Real.exp z.re) • circleMap 0 1 z.im:=by
    apply Complex.ext
    · simp [Complex.exp_re,circleMap,Complex.real_smul]
    · simp [Complex.exp_im,circleMap,Complex.real_smul,Complex.exp_ofReal_re]
  have raw:F x=Real.exp z.re • realStockTurn (A x):=by
    change F x=Real.exp z.re • e (circleMap 0 1 (2*Real.pi*A x-Real.pi))
    rw [ang,←e.map_smul];change F x=e ((Real.exp z.re) • circleMap 0 1 z.im)
    rw [←polar,lift x];exact (e.apply_symm_apply _).symm
  have norm:=congrArg norm raw
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),realStockTurn_full_coordinate.2.2.1,mul_one] at norm
  change F x=‖F x‖ • realStockTurn (A x);rw [norm];exact raw
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
/-- On a connected locally path-connected physical neighborhood, a
nonliftable raw phase is already witnessed by two paths with the SAME
start and end, whose genuine lifted logs leave different ending values.
No local connectivity is needed on the original contact set itself. -/
theorem a_missing_global_log_is_witnessed_by_endpoint_disagreement_on_two_actual_paths
    {X:Type*}[TopologicalSpace X][PathConnectedSpace X][LocallyPathConnectedSpace X]
    (F:C(X,ℂ))(nz:∀x,F x≠0)(base:X)
    (bad:¬∃B:C(X,ℂ),∀x,Complex.exp (B x)=F x):
    ∃γ δ:C(Time,X),γ 0=base ∧ δ 0=base ∧ γ 1=δ 1 ∧
      ∃u v:C(Time,ℂ),u 0=Complex.log (F base) ∧ v 0=Complex.log (F base) ∧
          (∀t,Complex.exp (u t)=F (γ t)) ∧ (∀t,Complex.exp (v t)=F (δ t)) ∧ u 1≠v 1:=by
  let G:C(X,{z:ℂ // z≠0}):=⟨fun x=>⟨F x,nz x⟩,F.continuous.subtype_mk _⟩
  let pr:=fun z:ℂ=>(⟨Complex.exp z,Complex.exp_ne_zero z⟩:{z:ℂ // z≠0})
  let cov:=Complex.isCoveringMap_exp
  let e:=Complex.log (F base)
  have he:pr e=G base:=Subtype.ext (Complex.exp_log (nz base))
  by_contra! no
  have every(γ:C(Time,X))(start:γ 0=base):∃u:C(Time,ℂ),u 0=e ∧ pr ∘ u=G.comp γ:=by
    obtain ⟨u,eu,first⟩:=cov.exists_path_lifts (G.comp γ) e ((congrArg G start).trans he.symm)
    exact ⟨u,first,eu⟩
  have agree(γ δ:C(Time,X))(u v:C(Time,ℂ))(g0:γ 0=base)(d0:δ 0=base)
      (u0:u 0=e)(v0:v 0=e)(uE:pr ∘ u=G.comp γ)(vE:pr ∘ v=G.comp δ)(last:γ 1=δ 1):u 1=v 1:=by
    have ux(t:Time):Complex.exp (u t)=F (γ t):=congrArg Subtype.val (congrFun uE t)
    have vx(t:Time):Complex.exp (v t)=F (δ t):=congrArg Subtype.val (congrFun vE t)
    exact no γ δ g0 d0 last u v u0 v0 ux vx
  obtain ⟨B,⟨_,lift⟩,_⟩:=cov.isLocalHomeomorph.existsUnique_continuousMap_lifts G base e he every agree
  exact bad ⟨B,fun x=>congrArg Subtype.val (congrFun lift x)⟩
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
/-- A nonliftable nonzero reading in a connected ordinary neighborhood
forces an ACTUAL closed walk there with nonzero integer covering degree.
The loop may self-intersect, but it stays in the specified neighborhood;
no parameterization of the exact wild contact is required. -/
theorem one_true_closed_neighborhood_route_has_a_nonzero_integer_material_turn
    {X:Type*}[TopologicalSpace X][PathConnectedSpace X][LocallyPathConnectedSpace X]
    (F:C(X,ℂ))(nz:∀x,F x≠0)(base:X)(bad:¬∃B:C(X,ℂ),∀x,Complex.exp (B x)=F x):
    ∃Q:Path base base,∃L:C(Time,ℂ),(∀t,Complex.exp (L t)=F (Q t)) ∧
        ∃n:ℤ,n≠0 ∧ L 1=L 0+n*(2*Real.pi*Complex.I):=by
  obtain ⟨γ,δ,g0,d0,last,u,v,u0,v0,ue,ve,ne⟩:=
    a_missing_global_log_is_witnessed_by_endpoint_disagreement_on_two_actual_paths F nz base bad
  let e:=Complex.log (F base)
  let d:=u 1-v 1
  have shift:Complex.exp d=1:=by rw [show d=u 1-v 1 from rfl,Complex.exp_sub,ue,ve,last,div_self (nz _)]
  obtain ⟨n,num⟩:=Complex.exp_eq_one_iff.mp shift
  have nn:n≠0:=by intro zero;rw [zero,Int.cast_zero,zero_mul] at num;exact ne (sub_eq_zero.mp num)
  let g:Path base (γ 1):=⟨γ,g0,rfl⟩
  let h:Path base (γ 1):=⟨δ,d0,last.symm⟩
  let U:Path e (u 1):=⟨u,u0,rfl⟩
  let V:Path (u 1) (e+d):=⟨⟨fun t=>v (unitInterval.symm t)+d,(v.continuous.comp unitInterval.continuous_symm).add continuous_const⟩,
    by change v (unitInterval.symm 0)+d=u 1;rw [unitInterval.symm_zero];dsimp [d];abel,
    by change v (unitInterval.symm 1)+d=e+d;rw [unitInterval.symm_one,v0]⟩
  let Q:=g.trans h.symm
  let L:=U.trans V
  refine ⟨Q,L.toContinuousMap,?_,n,nn,?_⟩
  · intro t;change Complex.exp ((U.trans V) t)=F ((g.trans h.symm) t)
    simp only [Path.trans_apply];split_ifs
    · exact ue _
    · change Complex.exp (v (unitInterval.symm _)+d)=F (δ (unitInterval.symm _))
      rw [Complex.exp_add,shift,mul_one,ve]
  · change L 1=L 0+(n:ℂ)*(2*Real.pi*Complex.I)
    rw [L.target,L.source,num]
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
/-- On arbitrarily small genuine open planar disks in the allowed spatial
chart, a nonzero decoder admits an explicit logarithm. -/
theorem sufficiently_small_real_chart_disks_read_the_whole_marked_logarithm
    (F:C(Plane,ℂ))(U:Set Plane)(op:IsOpen U)(x:Plane)(xu:x∈U)(nz:F x≠0){δ:ℝ}(dp:0 < δ):
    ∃r:ℝ,0 < r ∧ r < δ ∧ ball x r⊆U ∧ ∃A:C(ball x r,ℂ),∀y:ball x r,Complex.exp (A y)=F y.val:=by
  let R:C(Plane,ℂ):=⟨fun z=>F z/F x,F.continuous.div_const _⟩
  let V:=U∩R ⁻¹' Complex.slitPlane
  have vo:IsOpen V:=op.inter (Complex.isOpen_slitPlane.preimage R.continuous)
  have incl:x∈V:=⟨xu,by change F x/F x∈Complex.slitPlane;rw [div_self nz];exact Complex.one_mem_slitPlane⟩
  obtain ⟨s,sp,room⟩:=Metric.isOpen_iff.mp vo x incl
  let r:=min s (δ/2)
  have rp:0 < r:=lt_min sp (half_pos dp)
  have rs:r ≤ s:=min_le_left _ _
  have sub:ball x r⊆V:=(ball_subset_ball rs).trans room
  have read(y:ball x r):R y.val∈Complex.slitPlane:=(sub y.property).2
  let A:=fun y:ball x r=>Complex.log (F x)+Complex.log (R y.val)
  have ac:Continuous A:=by
    have c0:Continuous (fun y:ball x r=>Complex.log (R y.val)):=by
      apply continuous_iff_continuousAt.mpr;intro y
      change ContinuousAt (Complex.log ∘ (fun z:ball x r=>R z.val)) y
      have yy:ContinuousAt (fun z:ball x r=>R z.val) y:=(R.continuous.comp continuous_subtype_val).continuousAt
      exact ContinuousAt.comp (g:=Complex.log) (f:=fun z:ball x r=>R z.val) (continuousAt_clog (read y)) yy
    exact continuous_const.add c0
  refine ⟨r,rp,(min_le_right _ _).trans_lt (half_lt_self dp),(fun y hy=>(sub hy).1),⟨A,ac⟩,?_⟩
  intro y;change Complex.exp (Complex.log (F x)+Complex.log (R y.val))=F y.val
  rw [Complex.exp_add,Complex.exp_log nz,Complex.exp_log (Complex.slitPlane_ne_zero (read y))]
  change F x*(F y.val/F x)=F y.val;field_simp
/-- Two genuine logarithm readings of the same continuous mark differ
by the same constant throughout a connected piece. -/
theorem local_log_differences_are_constant_along_one_real_subarc
    {X:Type*}[TopologicalSpace X][PreconnectedSpace X](A B:C(X,ℂ))
    (eq:∀t,Complex.exp (A t)=Complex.exp (B t))(x y:X):A x-B x=A y-B y:=by
  let L:=fun z:X=>A z-B z
  have lc:Continuous L:=A.continuous.sub B.continuous
  have one(z:X):Complex.exp (L z)=1:=by rw [show L z=A z-B z from rfl,Complex.exp_sub,eq z,div_self (Complex.exp_ne_zero _)]
  exact Complex.isCoveringMap_exp.const_of_comp lc (fun s t=>Subtype.ext ((one s).trans (one t).symm)) x y
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
/-- An arbitrary genuine lifted chart walk can be replaced by a FINITE
chain of straight segments, with its exact lifted endpoints intact.
Each segment is in a convex disk of arbitrarily small radius inside
the prescribed open chart set, equipped with its own continuous
logarithm agreeing with both endpoint log values. In particular a
nonzero integer increment is not lost by regularizing a wild path. -/
theorem every_true_logged_chart_path_has_a_finite_exact_polygonal_replacement
    (F:C(Plane,ℂ))(U:Set Plane)(op:IsOpen U)(Q:C(Time,Plane))(L:C(Time,ℂ))
    (inside:∀t,Q t∈U)(logAt:∀t,Complex.exp (L t)=F (Q t)){δ:ℝ}(dp:0 < δ):
    ∃n:ℕ,∃x:ℕ→Plane,∃l:ℕ→ℂ,x 0=Q 0 ∧ x n=Q 1 ∧ l 0=L 0 ∧ l n=L 1 ∧
      ∀i:ℕ,i < n → ∃c:Plane,∃r:ℝ,0 < r ∧ r < δ ∧ ball c r⊆U ∧
        ∃hi:x i∈ball c r,∃hj:x (i+1)∈ball c r,segment ℝ (x i) (x (i+1))⊆ball c r ∧
        ∃A:C(ball c r,ℂ),(∀y:ball c r,Complex.exp (A y)=F y.val) ∧ A ⟨x i,hi⟩=l i ∧ A ⟨x (i+1),hj⟩=l (i+1):=by
  classical
  have nz(t:Time):F (Q t)≠0:=by rw [←logAt];exact Complex.exp_ne_zero _
  choose r rp small room A ex using fun t:Time=>
    sufficiently_small_real_chart_disks_read_the_whole_marked_logarithm F U op (Q t) (inside _) (nz t) dp
  let V:=fun t:Time=>Q ⁻¹' ball (Q t) (r t)
  have opens(t:Time):IsOpen (V t):=isOpen_ball.preimage Q.continuous
  have cover:(univ:Set Time)⊆⋃t,V t:=fun t _=>mem_iUnion.mpr ⟨t,mem_ball_self (rp t)⟩
  obtain ⟨τ,start,mono,⟨n,done⟩,mesh⟩:=exists_monotone_Icc_subset_open_cover_unitInterval opens cover
  have stop:=done n le_rfl
  refine ⟨n,fun i=>Q (τ i),fun i=>L (τ i),congrArg Q start,congrArg Q stop,congrArg L start,congrArg L stop,?_⟩
  intro i _
  obtain ⟨t,h⟩:=mesh i
  have ordered:τ i ≤ τ (i+1):=mono (Nat.le_succ i)
  let S:=Icc (τ i) (τ (i+1))
  let ji:S:=⟨τ i,left_mem_Icc.mpr ordered⟩
  let jj:S:=⟨τ (i+1),right_mem_Icc.mpr ordered⟩
  let g:C(S,ball (Q t) (r t)):=⟨fun z=>⟨Q z.val,h z.property⟩,(Q.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hi:Q (τ i)∈ball (Q t) (r t):=h ji.property
  have hj:Q (τ (i+1))∈ball (Q t) (r t):=h jj.property
  let offset:=L (τ i)-A t (g ji)
  have one:Complex.exp offset=1:=by
    change Complex.exp (L (τ i)-A t (g ji))=1
    rw [Complex.exp_sub,logAt,ex t];change F (Q (τ i))/F (Q (τ i))=1;rw [div_self (nz _)]
  let B:=fun z:ball (Q t) (r t)=>A t z+offset
  have bc:Continuous B:=(A t).continuous.add continuous_const
  have expB(y:ball (Q t) (r t)):Complex.exp (B y)=F y.val:=by
    change Complex.exp (A t y+offset)=F y.val;rw [Complex.exp_add,one,mul_one,ex]
  have first:B (g ji)=L (τ i):=by dsimp only [B,offset];abel
  letI:PreconnectedSpace S:=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let BL:C(S,ℂ):=⟨fun z=>B (g z),bc.comp g.continuous⟩
  have agree(z:S):Complex.exp (BL z)=Complex.exp (L.restrict S z):=(expB (g z)).trans (logAt z.val).symm
  have along:=local_log_differences_are_constant_along_one_real_subarc BL (L.restrict S) agree ji jj
  have left:B (g ji)-L (τ i)=B (g jj)-L (τ (i+1)):=along
  rw [first,sub_self] at left
  exact ⟨Q t,r t,rp t,small t,room t,hi,hj,(convex_ball _ _).segment_subset hi hj,⟨B,bc⟩,expB,first,sub_eq_zero.mp left.symm⟩
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
/-- Edges remember their authentic local log over a convex disk;
the two lifted endpoints are not independent vertex decorations. -/
def certifiedChartEdge (F:C(Plane,ℂ))(U:Set Plane)(δ:ℝ)(u v:(Plane × ℂ)):Prop:=
  ∃c:Plane,∃r:ℝ,0 < r ∧ r < δ ∧ ball c r⊆U ∧
  ∃hi:u.1∈ball c r,∃hj:v.1∈ball c r,segment ℝ u.1 v.1⊆ball c r ∧
  ∃A:C(ball c r,ℂ),(∀y:ball c r,Complex.exp (A y)=F y.val) ∧ A ⟨u.1,hi⟩=u.2 ∧ A ⟨v.1,hj⟩=v.2
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
abbrev stockChartNode := Plane × ℂ
def shiftStockNode (h:ℂ)(u:stockChartNode):stockChartNode:=(u.1,u.2+h)
theorem certified_chart_edge_can_be_shifted_by_any_log_period
    {F:C(Plane,ℂ)}{U:Set Plane}{δ:ℝ}{u v:stockChartNode}
    (edge:certifiedChartEdge F U δ u v){h:ℂ}(one:Complex.exp h=1):
    certifiedChartEdge F U δ (shiftStockNode h u) (shiftStockNode h v):=by
  obtain ⟨c,r,rp,rs,room,hi,hj,seg,A,log,li,lj⟩:=edge
  refine ⟨c,r,rp,rs,room,hi,hj,seg,⟨fun z=>A z+h,A.continuous.add continuous_const⟩,?_,?_,?_⟩
  · intro y;change Complex.exp (A y+h)=F y.val;rw [Complex.exp_add,one,mul_one,log]
  · change A ⟨u.1,hi⟩+h=u.2+h;rw [li]
  · change A ⟨v.1,hj⟩+h=v.2+h;rw [lj]
theorem certified_chart_edge_has_a_true_log_at_every_segment_point
    {F:C(Plane,ℂ)}{U:Set Plane}{δ:ℝ}{u v:stockChartNode}
    (edge:certifiedChartEdge F U δ u v){z:Plane}(hz:z∈segment ℝ u.1 v.1):
    ∃l:ℂ,Complex.exp l=F z ∧ certifiedChartEdge F U δ u (z,l) ∧ certifiedChartEdge F U δ (z,l) v:=by
  obtain ⟨c,r,rp,rs,room,hi,hj,seg,A,log,li,lj⟩:=edge
  have zh:=seg hz
  refine ⟨A ⟨z,zh⟩,log _,?_,?_⟩
  · exact ⟨c,r,rp,rs,room,hi,zh,(convex_ball _ _).segment_subset hi zh,A,log,li,rfl⟩
  · exact ⟨c,r,rp,rs,room,zh,hj,(convex_ball _ _).segment_subset zh hj,A,log,rfl,lj⟩
theorem a_genuine_zero_length_chart_edge_cannot_have_a_lift_increment
    {F:C(Plane,ℂ)}{U:Set Plane}{δ:ℝ}{u v:stockChartNode}
    (edge:certifiedChartEdge F U δ u v)(same:u.1=v.1):u.2=v.2:=by
  obtain ⟨_,_,_,_,_,hi,hj,_,A,_,li,lj⟩:=edge
  exact li.symm.trans ((congrArg A (Subtype.ext same)).trans lj)
inductive chargedStockWalk (F:C(Plane,ℂ))(U:Set Plane)(δ:ℝ):ℕ → stockChartNode → stockChartNode → Prop
  | nil (u):chargedStockWalk F U δ 0 u u
  | tail {n u v w}:chargedStockWalk F U δ n u v → certifiedChartEdge F U δ v w →
      chargedStockWalk F U δ (n+1) u w
theorem two_true_stock_chart_walks_can_be_joined
    {F:C(Plane,ℂ)}{U:Set Plane}{δ:ℝ}{u v w:stockChartNode}{m n:ℕ}
    (P:chargedStockWalk F U δ m u v)(Q:chargedStockWalk F U δ n v w):
    chargedStockWalk F U δ (m+n) u w:=by
  induction Q with
  | nil => exact P
  | tail q last ih => exact chargedStockWalk.tail (ih P) last
theorem true_chart_walks_shift_without_changing_their_spatial_polygon
    {F:C(Plane,ℂ)}{U:Set Plane}{δ:ℝ}{u v:stockChartNode}{n:ℕ}
    (P:chargedStockWalk F U δ n u v){h:ℂ}(one:Complex.exp h=1):
    chargedStockWalk F U δ n (shiftStockNode h u) (shiftStockNode h v):=by
  induction P with
  | nil => exact .nil _
  | tail _ edge ih => exact .tail ih (certified_chart_edge_can_be_shifted_by_any_log_period edge one)
theorem consecutive_true_chart_edges_certify_a_whole_subwalk
    {F:C(Plane,ℂ)}{U:Set Plane}{δ:ℝ}(X:ℕ → stockChartNode)(i n:ℕ)
    (edges:∀j,j < n → certifiedChartEdge F U δ (X (i+j)) (X (i+j+1))):
    chargedStockWalk F U δ n (X i) (X (i+n)):=by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    exact .tail (ih (fun j hj=>edges j (Nat.lt_succ_of_lt hj))) (edges n (Nat.lt_succ_self _))
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
/-- At every self-intersection of two separate edges, one of the two
closed subpolygons has nonzero log increment. This is exact even for
overlapping collinear edges and arbitrary continuous spatial decoders:
read both actual local logs at the *same* crossing. -/
theorem one_of_the_two_subpolygons_at_a_real_crossing_retains_nonzero_degree
    {F:C(Plane,ℂ)}{U:Set Plane}{δ:ℝ}{u a b c d v:stockChartNode}{i j k:ℕ}
    (pre:chargedStockWalk F U δ i u a)(first:certifiedChartEdge F U δ a b)
    (mid:chargedStockWalk F U δ j b c)(last:certifiedChartEdge F U δ c d)
    (post:chargedStockWalk F U δ k d v)(closed:u.1=v.1)(different:u.2≠v.2)
    (period:Complex.exp (v.2-u.2)=1)
    {z:Plane}(hz1:z∈segment ℝ a.1 b.1)(hz2:z∈segment ℝ c.1 d.1):
    (∃x y:ℂ,x≠y ∧ chargedStockWalk F U δ (j+2) (z,x) (z,y)) ∨
    (∃x y:ℂ,x≠y ∧ chargedStockWalk F U δ (k+i+2) (z,x) (z,y)):=by
  obtain ⟨l,_,A,B⟩:=certified_chart_edge_has_a_true_log_at_every_segment_point first hz1
  obtain ⟨s,_,C,D⟩:=certified_chart_edge_has_a_true_log_at_every_segment_point last hz2
  by_cases eq:l=s
  · right
    let h:=v.2-u.2
    have vx:shiftStockNode h u=v:=by
      apply Prod.ext
      · exact closed
      · change u.2+(v.2-u.2)=v.2;abel
    have start:chargedStockWalk F U δ 1 (z,s) d:=.tail (.nil _) D
    have m:=two_true_stock_chart_walks_can_be_joined start post
    have sh:=true_chart_walks_shift_without_changing_their_spatial_polygon pre period
    change chargedStockWalk F U δ i (shiftStockNode h u) (shiftStockNode h a) at sh
    rw [vx] at sh
    have both:=two_true_stock_chart_walks_can_be_joined m sh
    have aft:=chargedStockWalk.tail both (certified_chart_edge_can_be_shifted_by_any_log_period A period)
    refine ⟨s,l+h,?_,?_⟩
    · intro he;rw [←eq] at he;apply different;change l=l+(v.2-u.2) at he;linear_combination he
    · convert aft using 1 <;> first | rfl | omega
  · left
    have start:chargedStockWalk F U δ 1 (z,l) b:=.tail (.nil _) B
    have m:=two_true_stock_chart_walks_can_be_joined start mid
    have both:=chargedStockWalk.tail m C
    exact ⟨l,s,eq,by convert both using 1 <;> omega⟩
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
theorem any_genuine_finite_chart_walk_has_its_exact_ordered_list_of_nodes
    {F:C(Plane,ℂ)}{U:Set Plane}{δ:ℝ}{u v:stockChartNode}{n:ℕ}
    (P:chargedStockWalk F U δ n u v):
    ∃X:ℕ → stockChartNode,X 0=u ∧ X n=v ∧
      ∀i,i < n → certifiedChartEdge F U δ (X i) (X (i+1)):=by
  induction P with
  | nil u => exact ⟨fun _=>u,rfl,rfl,by omega⟩
  | @tail n u v w _ edge ih =>
    obtain ⟨x,x0,xn,es⟩:=ih
    let y:=fun i:ℕ=>if i≤n then x i else w
    refine ⟨y,by simp [y,x0],by simp [y],?_⟩
    intro i hi
    by_cases h:i=n
    · subst i;simpa [y,xn] using edge
    · have h1:i < n:=by omega
      have h2:i+1≤n:=by omega
      simpa [y,h1.le,h2] using es i h1
theorem a_nonstationary_charge_path_matches_the_raw_decoder_at_both_ends
    {F:C(Plane,ℂ)}{U:Set Plane}{δ:ℝ}{u v:stockChartNode}{n:ℕ}
    (P:chargedStockWalk F U δ n u v)(np:0 < n):
    Complex.exp u.2=F u.1 ∧ Complex.exp v.2=F v.1:=by
  obtain ⟨X,x0,xn,es⟩:=any_genuine_finite_chart_walk_has_its_exact_ordered_list_of_nodes P
  obtain ⟨_,_,_,_,_,hi,_,_,A,log,li,_⟩:=es 0 np
  obtain ⟨_,_,_,_,_,_,hj,_,B,blog,_,lj⟩:=es (n-1) (by omega)
  have ss:n-1+1=n:=by omega
  constructor
  · rw [←x0,←li];exact log _
  · rw [←xn,←ss,←lj];exact blog _
def genuineChartChargeExists (F:C(Plane,ℂ))(U:Set Plane)(δ:ℝ)(n:ℕ):Prop:=
  ∃z:Plane,∃l s:ℂ,l≠s ∧ chargedStockWalk F U δ n (z,l) (z,s)
theorem any_nontrivial_finite_material_polygon_has_a_shortest_charged_loop
    {F:C(Plane,ℂ)}{U:Set Plane}{δ:ℝ}(some:∃n,genuineChartChargeExists F U δ n):
    ∃n:ℕ,∃X:ℕ → stockChartNode,
      (X 0).1=(X n).1 ∧ (X 0).2≠(X n).2 ∧ Complex.exp ((X n).2-(X 0).2)=1 ∧
      (∀i,i < n → certifiedChartEdge F U δ (X i) (X (i+1))) ∧
      ∀m,m < n → ¬genuineChartChargeExists F U δ m:=by
  classical
  let n:=Nat.find some
  obtain ⟨z,l,s,diff,W⟩:=Nat.find_spec some
  have pos:0 < n:=by
    by_contra wrongly;have zero:n=0:=by omega
    change chargedStockWalk F U δ n (z,l) (z,s) at W
    rw [zero] at W;cases W;exact diff rfl
  obtain ⟨exl,exs⟩:=a_nonstationary_charge_path_matches_the_raw_decoder_at_both_ends W pos
  obtain ⟨X,x0,xn,es⟩:=any_genuine_finite_chart_walk_has_its_exact_ordered_list_of_nodes W
  change X n=(z,s) at xn
  refine ⟨n,X,by rw [x0,xn],by simpa [x0,xn] using diff,?_,es,?_⟩
  · rw [x0,xn];change Complex.exp (s-l)=1
    rw [Complex.exp_sub,exs,exl,div_self];exact exl ▸ Complex.exp_ne_zero _
  · intro m hm;exact Nat.find_min some hm
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
/-- On an entire real edge, any preexisting log section of the decoder
has exactly the edge's assigned increment, including both endpoints. -/
theorem one_genuine_edge_has_the_proper_increment_in_any_external_log_chart
    {F:C(Plane,ℂ)}{U S:Set Plane}{δ:ℝ}{u v:stockChartNode}(edge:certifiedChartEdge F U δ u v)
    (inside:segment ℝ u.1 v.1⊆S)(A:C(S,ℂ))(log:∀z:S,Complex.exp (A z)=F z.val):
    u.2 - A ⟨u.1,inside (left_mem_segment _ _ _)⟩ =
      v.2 - A ⟨v.1,inside (right_mem_segment _ _ _)⟩:=by
  obtain ⟨c,r,_,_,_,hi,hj,seg,B,ex,bi,bj⟩:=edge
  let T:=segment ℝ u.1 v.1
  letI : PreconnectedSpace T:=isPreconnected_iff_preconnectedSpace.mp (convex_segment u.1 v.1).isPreconnected
  let g:C(T,ball c r):=⟨fun z=>⟨z.val,seg z.property⟩,continuous_subtype_val.subtype_mk _⟩
  let h:C(T,S):=⟨fun z=>⟨z.val,inside z.property⟩,continuous_subtype_val.subtype_mk _⟩
  let x:T:=⟨u.1,left_mem_segment _ _ _⟩
  let y:T:=⟨v.1,right_mem_segment _ _ _⟩
  have eq(z:T):Complex.exp ((B.comp g) z)=Complex.exp ((A.comp h) z):=(ex (g z)).trans (log (h z)).symm
  have e:=local_log_differences_are_constant_along_one_real_subarc (B.comp g) (A.comp h) eq x y
  rw [←bi,←bj];exact e
theorem a_finite_true_spherical_chart_polygon_in_a_single_logged_interval_has_zero_charge
    {F:C(Plane,ℂ)}{U S:Set Plane}{δ:ℝ}{n:ℕ}(X:ℕ → stockChartNode)
    (edges:∀i,i < n → certifiedChartEdge F U δ (X i) (X (i+1)))
    (inside:∀i,i < n → segment ℝ (X i).1 (X (i+1)).1⊆S)
    (A:C(S,ℂ))(logs:∀z:S,Complex.exp (A z)=F z.val)
    (start:(X 0).1∈S)(closed:(X n).1=(X 0).1):(X n).2=(X 0).2:=by
  have ins(i:ℕ)(hi:i≤n):(X i).1∈S:=by
    rcases i with _|i
    · exact start
    · exact inside i (by omega) (right_mem_segment _ _ _)
  have eql(i:ℕ)(hi:i≤n):(X i).2-A ⟨_,ins i hi⟩=(X 0).2-A ⟨_,start⟩:=by
    induction i with
    | zero => rfl
    | succ i ih =>
      have lt:i < n:=by omega
      exact (one_genuine_edge_has_the_proper_increment_in_any_external_log_chart (edges i lt) (inside i lt) A logs).symm.trans (ih lt.le)
  have tail:=eql n le_rfl
  have b:A ⟨(X n).1,ins n le_rfl⟩=A ⟨(X 0).1,start⟩:=congrArg A (Subtype.ext closed)
  rw [b] at tail;exact sub_left_inj.mp tail
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
/-- All (inclusive) end points are the original physical vertices. -/
theorem an_entire_index_interval_of_a_finite_chart_drawing_is_a_charged_walk
    {F:C(Plane,ℂ)}{U:Set Plane}{δ:ℝ}{n:ℕ}(X:ℕ → stockChartNode)
    (all:∀i,i < n → certifiedChartEdge F U δ (X i) (X (i+1)))
    {i j:ℕ}(order:i≤j)(last:j≤n):
    chargedStockWalk F U δ (j-i) (X i) (X j):=by
  have terminal:i+(j-i)=j:=by omega
  have c:=consecutive_true_chart_edges_certify_a_whole_subwalk X i (j-i)
    (fun s hs=>all (i+s) (by omega))
  rwa [terminal] at c
theorem a_shortest_true_spatial_chart_polygon_has_disjoint_nonadjacent_whole_edges
    {F:C(Plane,ℂ)}{U:Set Plane}{δ:ℝ}{n:ℕ}(X:ℕ → stockChartNode)
    (closed:(X 0).1=(X n).1)(diff:(X 0).2≠(X n).2)
    (per:Complex.exp ((X n).2-(X 0).2)=1)
    (all:∀i,i < n → certifiedChartEdge F U δ (X i) (X (i+1)))
    (min:∀m,m < n → ¬genuineChartChargeExists F U δ m)
    {i j:ℕ}(separated:i+2≤j)(cyclic:j+2≤n+i)(last:j < n):
    Disjoint (segment ℝ (X i).1 (X (i+1)).1) (segment ℝ (X j).1 (X (j+1)).1):=by
  apply Set.disjoint_left.mpr
  intro z hz1 hz2
  have pre:=an_entire_index_interval_of_a_finite_chart_drawing_is_a_charged_walk X all (i:=0) (j:=i) (by omega) (by omega)
  have mid:=an_entire_index_interval_of_a_finite_chart_drawing_is_a_charged_walk X all (i:=i+1) (j:=j) (by omega) (by omega)
  have post:=an_entire_index_interval_of_a_finite_chart_drawing_is_a_charged_walk X all (i:=j+1) (j:=n) (by omega) (by omega)
  rcases one_of_the_two_subpolygons_at_a_real_crossing_retains_nonzero_degree
      pre (all i (by omega)) mid (all j last) post closed diff per hz1 hz2 with
    ⟨l,s,ls,W⟩|⟨l,s,ls,W⟩
  · exact min _ (by omega) ⟨z,l,s,ls,W⟩
  · exact min _ (by omega) ⟨z,l,s,ls,W⟩
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
/-- If two interior vertices project to the same chart point, cut there.
When their logs do not agree the inner loop is charged; when they do,
cut out the inner loop without changing the authentic end charge. -/
theorem a_repeated_vertex_in_a_charged_loop_supplies_a_shorter_charged_loop
    {F:C(Plane,ℂ)}{U:Set Plane}{δ:ℝ}{u a b v:stockChartNode}{i j k:ℕ}
    (pre:chargedStockWalk F U δ i u a)(mid:chargedStockWalk F U δ j a b)
    (post:chargedStockWalk F U δ k b v)(closed:u.1=v.1)(different:u.2≠v.2)
    (cross:a.1=b.1):
    genuineChartChargeExists F U δ j ∨ genuineChartChargeExists F U δ (i+k):=by
  rcases u with ⟨z,l⟩;rcases a with ⟨w,h⟩;rcases b with ⟨w',h'⟩;rcases v with ⟨z',l'⟩
  change z=z' at closed;change w=w' at cross;subst z';subst w'
  by_cases eq:h=h'
  · subst h';right;exact ⟨z,l,l',different,two_true_stock_chart_walks_can_be_joined pre post⟩
  · left;exact ⟨w,h,h',eq,mid⟩
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
/-- Two consecutive segments that share a second point run along the
same ray from their common vertex. One outside endpoint lies on the
other edge, including the case of exact backtracking. -/
theorem overlapping_adjacent_genuine_chart_segments_have_one_nested_end
    {a b c z:Plane}(hz1:z∈segment ℝ a b)(hz2:z∈segment ℝ b c)(ne:z≠b):
    a∈segment ℝ b c ∨ c∈segment ℝ a b:=by
  have one:Wbtw ℝ b z a:=(mem_segment_iff_wbtw.mp hz1).symm
  have two:Wbtw ℝ b z c:=mem_segment_iff_wbtw.mp hz2
  obtain ⟨r,rr,ra⟩:=(wbtw_iff_left_eq_or_right_mem_image_Ici.mp one).resolve_left ne.symm
  obtain ⟨s,ss,sc⟩:=(wbtw_iff_left_eq_or_right_mem_image_Ici.mp two).resolve_left ne.symm
  change 1 ≤ r at rr;change 1 ≤ s at ss
  have h:=wbtw_or_wbtw_smul_vadd_of_nonneg b (z-ᵥb) (zero_le_one.trans rr) (zero_le_one.trans ss)
  rw [←ra,←sc]
  rcases h with l|l
  · left;exact mem_segment_iff_wbtw.mpr (by simpa only [AffineMap.lineMap_apply] using l)
  · right;exact mem_segment_iff_wbtw.mpr (by simpa only [AffineMap.lineMap_apply] using l.symm)
theorem two_overlapping_adjacent_lifted_edges_shorten_to_one_with_exact_end_charges
    {F:C(Plane,ℂ)}{U:Set Plane}{δ:ℝ}{a b c:stockChartNode}
    (first:certifiedChartEdge F U δ a b)(second:certifiedChartEdge F U δ b c)
    {z:Plane}(hz1:z∈segment ℝ a.1 b.1)(hz2:z∈segment ℝ b.1 c.1)(ne:z≠b.1):
    certifiedChartEdge F U δ a c:=by
  rcases overlapping_adjacent_genuine_chart_segments_have_one_nested_end hz1 hz2 ne with hi|hj
  · obtain ⟨v,r,rp,rs,room,hb,hc,seg,B,ex,lb,lc⟩:=second
    have ha:=seg hi
    have agree:=one_genuine_edge_has_the_proper_increment_in_any_external_log_chart first
      ((convex_ball v r).segment_subset ha hb) B ex
    rw [lb,sub_self] at agree
    exact ⟨v,r,rp,rs,room,ha,hc,(convex_ball _ _).segment_subset ha hc,B,ex,
      (sub_eq_zero.mp agree).symm,lc⟩
  · obtain ⟨v,r,rp,rs,room,ha,hb,seg,B,ex,la,lb⟩:=first
    have hc:=seg hj
    have agree:=one_genuine_edge_has_the_proper_increment_in_any_external_log_chart second
      ((convex_ball v r).segment_subset hb hc) B ex
    rw [lb,sub_self] at agree
    exact ⟨v,r,rp,rs,room,ha,hc,(convex_ball _ _).segment_subset ha hc,B,ex,
      la,(sub_eq_zero.mp agree.symm).symm⟩
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
/-- At the closing seam, shift the first edge by the genuine terminal
log period. Ordinary adjacent trimming then works exactly as elsewhere;
the surviving polygon need not pass through the original basepoint. -/
theorem overlapping_chart_edges_at_the_closing_seam_can_be_removed
    {F:C(Plane,ℂ)}{U:Set Plane}{δ:ℝ}{a b c d:stockChartNode}{m:ℕ}
    (first:certifiedChartEdge F U δ a b)(mid:chargedStockWalk F U δ m b c)
    (last:certifiedChartEdge F U δ c d)(same:a.1=d.1)(diff:a.2≠d.2)
    (period:Complex.exp (d.2-a.2)=1)
    {z:Plane}(hz1:z∈segment ℝ c.1 d.1)(hz2:z∈segment ℝ a.1 b.1)(ne:z≠d.1):
    genuineChartChargeExists F U δ (m+1):=by
  let h:=d.2-a.2
  have move:shiftStockNode h a=d:=by
    apply Prod.ext
    · exact same
    · change a.2+(d.2-a.2)=d.2;abel
  have sh:=certified_chart_edge_can_be_shifted_by_any_log_period first period
  change certifiedChartEdge F U δ (shiftStockNode h a) (shiftStockNode h b) at sh
  rw [move] at sh
  have hz:z∈segment ℝ d.1 (shiftStockNode h b).1:=by rw [←same];exact hz2
  have cut:=two_overlapping_adjacent_lifted_edges_shorten_to_one_with_exact_end_charges last sh hz1 hz ne
  exact ⟨b.1,b.2,b.2+h,by
    intro e;apply diff;change b.2=b.2+(d.2-a.2) at e;linear_combination e,
    chargedStockWalk.tail mid cut⟩
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
theorem a_shortest_charged_polygon_never_visits_a_vertex_twice_before_closing
    {F:C(Plane,ℂ)}{U:Set Plane}{δ:ℝ}{n:ℕ}(X:ℕ → stockChartNode)
    (closed:(X 0).1=(X n).1)(diff:(X 0).2≠(X n).2)
    (all:∀i,i < n → certifiedChartEdge F U δ (X i) (X (i+1)))
    (min:∀m,m < n → ¬genuineChartChargeExists F U δ m)
    {i j:ℕ}(ij:i < j)(last:j≤n)(proper:j-i < n):(X i).1≠(X j).1:=by
  intro cross
  have pre:=an_entire_index_interval_of_a_finite_chart_drawing_is_a_charged_walk X all (i:=0) (j:=i) (by omega) (by omega)
  have mid:=an_entire_index_interval_of_a_finite_chart_drawing_is_a_charged_walk X all (i:=i) (j:=j) (by omega) (by omega)
  have post:=an_entire_index_interval_of_a_finite_chart_drawing_is_a_charged_walk X all (i:=j) (j:=n) (by omega) (by omega)
  rcases a_repeated_vertex_in_a_charged_loop_supplies_a_shorter_charged_loop pre mid post closed diff cross with cut|cut
  · exact min _ proper cut
  · exact min _ (by omega) cut
theorem any_two_internal_adjacent_edges_of_a_shortest_charged_drawing_meet_only_at_their_joint
    {F:C(Plane,ℂ)}{U:Set Plane}{δ:ℝ}{n:ℕ}(X:ℕ → stockChartNode)
    (closed:(X 0).1=(X n).1)(diff:(X 0).2≠(X n).2)
    (all:∀i,i < n → certifiedChartEdge F U δ (X i) (X (i+1)))
    (min:∀m,m < n → ¬genuineChartChargeExists F U δ m)
    {i:ℕ}(valid:i+2≤n){z:Plane}(hz1:z∈segment ℝ (X i).1 (X (i+1)).1)
    (hz2:z∈segment ℝ (X (i+1)).1 (X (i+2)).1):z=(X (i+1)).1:=by
  by_contra ne
  have cut:=two_overlapping_adjacent_lifted_edges_shorten_to_one_with_exact_end_charges
    (all i (by omega)) (all (i+1) (by omega)) hz1 hz2 ne
  have pre:=an_entire_index_interval_of_a_finite_chart_drawing_is_a_charged_walk X all (i:=0) (j:=i) (by omega) (by omega)
  have post:=an_entire_index_interval_of_a_finite_chart_drawing_is_a_charged_walk X all (i:=i+2) (j:=n) (by omega) (by omega)
  have W:=two_true_stock_chart_walks_can_be_joined (chargedStockWalk.tail pre cut) post
  apply min (i-0+1+(n-(i+2))) (by omega)
  refine ⟨(X 0).1,(X 0).2,(X n).2,diff,?_⟩
  have endeq:((X 0).1,(X n).2)=X n:=Prod.ext closed rfl
  rw [endeq];exact W
theorem the_first_and_last_edges_of_a_shortest_charged_polygon_have_only_their_common_endpoint
    {F:C(Plane,ℂ)}{U:Set Plane}{δ:ℝ}{n:ℕ}(X:ℕ → stockChartNode)
    (closed:(X 0).1=(X n).1)(diff:(X 0).2≠(X n).2)
    (period:Complex.exp ((X n).2-(X 0).2)=1)
    (all:∀i,i < n → certifiedChartEdge F U δ (X i) (X (i+1)))
    (min:∀m,m < n → ¬genuineChartChargeExists F U δ m)
    (valid:2≤n){z:Plane}(hz1:z∈segment ℝ (X (n-1)).1 (X n).1)
    (hz2:z∈segment ℝ (X 0).1 (X 1).1):z=(X n).1:=by
  by_contra ne
  have p:n-1+1=n:=by omega
  have back:=all (n-1) (by omega)
  rw [p] at back
  have mid:=an_entire_index_interval_of_a_finite_chart_drawing_is_a_charged_walk X all (i:=1) (j:=n-1) (by omega) (by omega)
  exact min _ (by omega) (overlapping_chart_edges_at_the_closing_seam_can_be_removed (all 0 (by omega)) mid back closed diff period hz1 hz2 ne)
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
/-- One, two and zero edges cannot carry charge: a one-edge return
cannot change logs; the second edge of a two-edge return retraces the
first, so the adjacent antiparallel pair can be shortened. -/
theorem a_shortest_genuinely_charged_straight_polygon_has_at_least_three_edges
    {F:C(Plane,ℂ)}{U:Set Plane}{δ:ℝ}{n:ℕ}(X:ℕ → stockChartNode)
    (closed:(X 0).1=(X n).1)(diff:(X 0).2≠(X n).2)
    (all:∀i,i < n → certifiedChartEdge F U δ (X i) (X (i+1)))
    (min:∀m,m < n → ¬genuineChartChargeExists F U δ m):3≤n:=by
  by_contra small
  have few:n=0 ∨ n=1 ∨ n=2:=by omega
  rcases few with h|h|h
  · subst n;exact diff rfl
  · subst n;exact diff (a_genuine_zero_length_chart_edge_cannot_have_a_lift_increment (all 0 (by decide)) closed)
  · subst n
    have d:(X 0).1≠(X 1).1:=a_shortest_charged_polygon_never_visits_a_vertex_twice_before_closing X closed diff all min (i:=0) (j:=1) (by decide) (by decide) (by decide)
    apply d
    apply any_two_internal_adjacent_edges_of_a_shortest_charged_drawing_meet_only_at_their_joint X closed diff all min (i:=0) (by decide)
    · exact left_mem_segment _ _ _
    · rw [closed];exact right_mem_segment _ _ _
/-- Finite data for a genuine crossing-free chart polygon: no shared
vertex before closure and no intersection of any two whole edges except
the appropriate joint. Nothing here claims the essential contour itself
is a PL curve, or that a minimized loop must keep the original basepoint. -/
def simpleChartDrawing (n:ℕ)(x:ℕ→Plane):Prop:=
  3≤n ∧ x 0=x n ∧
  (∀i j:ℕ,i < j → j < n → x i≠x j) ∧
  (∀i j:ℕ,i+2≤j → j+2≤n+i → j < n →
    Disjoint (segment ℝ (x i) (x (i+1))) (segment ℝ (x j) (x (j+1)))) ∧
  (∀i:ℕ,i+2≤n → ∀z∈segment ℝ (x i) (x (i+1)),z∈segment ℝ (x (i+1)) (x (i+2)) → z=x (i+1)) ∧
  (∀z∈segment ℝ (x (n-1)) (x n),z∈segment ℝ (x 0) (x 1) → z=x n)
theorem a_finite_charged_spatial_chart_polygon_contains_a_simple_charged_representative
    {F:C(Plane,ℂ)}{U:Set Plane}{δ:ℝ}(some:∃n,genuineChartChargeExists F U δ n):
    ∃n:ℕ,∃X:ℕ→stockChartNode,simpleChartDrawing n (fun i=>(X i).1) ∧
      (X 0).2≠(X n).2 ∧ Complex.exp ((X n).2-(X 0).2)=1 ∧
      ∀i,i < n → certifiedChartEdge F U δ (X i) (X (i+1)):=by
  obtain ⟨n,X,cl,df,pe,e,ml⟩:=any_nontrivial_finite_material_polygon_has_a_shortest_charged_loop some
  have sz:=a_shortest_genuinely_charged_straight_polygon_has_at_least_three_edges X cl df e ml
  refine ⟨n,X,⟨sz,cl,?_,?_,?_,?_⟩,df,pe,e⟩
  · intro i j ij endj
    exact a_shortest_charged_polygon_never_visits_a_vertex_twice_before_closing X cl df e ml ij endj.le (by omega)
  · intro i j sep cy endj
    exact a_shortest_true_spatial_chart_polygon_has_disjoint_nonadjacent_whole_edges X cl df pe e ml sep cy endj
  · intro i endi z hz1 hz2
    exact any_two_internal_adjacent_edges_of_a_shortest_charged_drawing_meet_only_at_their_joint X cl df e ml endi hz1 hz2
  · intro z hz1 hz2
    exact the_first_and_last_edges_of_a_shortest_charged_polygon_have_only_their_common_endpoint X cl df pe e ml (by omega) hz1 hz2
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
/-- Preserve nonzero *integral* material degree rather than merely
a nonconstant or noncontractible unlabelled chart path. An original
basepoint can be lost when loops are trimmed. -/
theorem every_finite_chart_circuit_with_nonzero_integral_material_charge_contains_a_simple_one
    {F:C(Plane,ℂ)}{U:Set Plane}{δ:ℝ}{m:ℕ}(Y:ℕ→stockChartNode)(cl:(Y m).1=(Y 0).1)
    {k:ℤ}(nk:k≠0)(turn:(Y m).2=(Y 0).2+k*(2*Real.pi*Complex.I))
    (es:∀i,i < m → certifiedChartEdge F U δ (Y i) (Y (i+1))):
    ∃n:ℕ,∃X:ℕ→stockChartNode,simpleChartDrawing n (fun i=>(X i).1) ∧
      (∃c:ℤ,c≠0 ∧ (X n).2=(X 0).2+c*(2*Real.pi*Complex.I)) ∧
      ∀i,i < n → certifiedChartEdge F U δ (X i) (X (i+1)):=by
  have nonzero:(k:ℂ)*(2*Real.pi*Complex.I)≠0:=by
    apply mul_ne_zero (by exact_mod_cast nk);exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have diff:(Y 0).2≠(Y m).2:=by
    intro eq;apply nonzero;linear_combination -eq-turn
  have W:=consecutive_true_chart_edges_certify_a_whole_subwalk Y 0 m (by simpa using es)
  have ex:genuineChartChargeExists F U δ m:=by
    refine ⟨(Y 0).1,(Y 0).2,(Y m).2,diff,?_⟩
    have endeq:((Y 0).1,(Y m).2)=Y m:=Prod.ext cl.symm rfl
    rw [endeq];simpa using W
  obtain ⟨n,X,simple,gap,per,edges⟩:=a_finite_charged_spatial_chart_polygon_contains_a_simple_charged_representative ⟨m,ex⟩
  obtain ⟨c,hc⟩:=Complex.exp_eq_one_iff.mp per
  refine ⟨n,X,simple,⟨c,?_,by linear_combination hc⟩,edges⟩
  intro zero;subst c;simp at hc;exact gap (sub_eq_zero.mp hc).symm
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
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
/-- Two continuous parametrizations with exactly the same identifications determine an embedding of the entire first image, not just of selected vertices. -/
theorem faithful_matching_compact_parameter_fibers_induce_a_whole_embedding
    {T X Y:Type*}[TopologicalSpace T][CompactSpace T][TopologicalSpace X][T2Space X][TopologicalSpace Y]
    (F:C(T,X))(G:C(T,Y))(onto:Function.Surjective F)(same:∀s t,F s=F t ↔ G s=G t):
    ∃A:C(X,Y),Function.Injective A ∧ (∀t,A (F t)=G t) ∧ range A=range G:=by
  classical
  have quot:=F.continuous.isClosedMap.isQuotientMap F.continuous onto
  choose pick sec using onto
  let A:=fun x:X=>G (pick x)
  have read(t:T):A (F t)=G t:=(same _ _).mp (sec _)
  have ac:Continuous A:=by apply quot.continuous_iff.mpr;rw [show A ∘ F=⇑G from funext read];exact G.continuous
  refine ⟨⟨A,ac⟩,?_,read,?_⟩
  · intro x y e;exact (sec x).symm.trans (((same _ _).mpr e).trans (sec y))
  · ext y;constructor
    · rintro ⟨x,rfl⟩;exact ⟨pick x,rfl⟩
    · rintro ⟨t,rfl⟩;exact ⟨F t,read t⟩
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
/-- Linear radial filling of a marked spherical embedding, without assuming convexity of its image. -/
def materialRadialCone {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    {X:Type*}[TopologicalSpace X](w:E){a:ℝ}(F:C(X,sphere w a)):C(Time×X,E):=
  ⟨fun z=>scaleAbout w z.1.val (F z.2).val,by
   unfold scaleAbout
   exact continuous_const.add ((continuous_subtype_val.comp continuous_fst).smul
      ((continuous_subtype_val.comp (F.continuous.comp continuous_snd)).sub continuous_const))⟩
theorem materialRadialCone_dist {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    {X:Type*}[TopologicalSpace X](w:E){a:ℝ}(F:C(X,sphere w a))(z:Time×X):
    dist (materialRadialCone w F z) w=z.1.val*a:=by
  change dist (w+z.1.val • ((F z.2).val-w)) w=z.1.val*a
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg z.1.property.1,←dist_eq_norm,mem_sphere.mp (F z.2).property]
theorem materialRadialCone_collision {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    {X:Type*}[TopologicalSpace X](w:E){a:ℝ}(ap:0<a)(F:C(X,sphere w a))(inj:Function.Injective F)(s t:Time×X):
    materialRadialCone w F s=materialRadialCone w F t ↔ s.1=t.1 ∧ (s.1=0 ∨ s.2=t.2):=by
  rcases s with ⟨s,x⟩;rcases t with ⟨t,y⟩;constructor
  · intro eq
    have st:s=t:=by
      apply Subtype.ext;apply mul_right_cancel₀ ap.ne'
      rw [←materialRadialCone_dist w F (s,x),←materialRadialCone_dist w F (t,y),eq]
    subst t;refine ⟨rfl,?_⟩
    by_cases zero:s=0
    · exact Or.inl zero
    · right;apply inj;apply Subtype.ext
      have non:s.val≠0:=fun h=>zero (Subtype.ext h)
      have back(q:E):scaleAbout w (1/s.val) (scaleAbout w s.val q)=q:=by
        simpa only [div_one] using (scaleAbout_inverse w q (a:=(1:ℝ)) (b:=s.val) one_ne_zero non)
      exact (back _).symm.trans ((congrArg (scaleAbout w (1/s.val)) eq).trans (back _))
  · rintro ⟨eq,zero|same⟩
    · change s=t at eq;change s=0 at zero;subst t;subst s;simp [materialRadialCone,scaleAbout]
    · change s=t at eq;change x=y at same;subst t;subst y;rfl
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
/-- A connected set avoiding a closed carrier's frontier lies wholly on one side. -/
theorem connected_material_chart_set_missing_a_closed_rim_lies_on_one_side
    {X:Type*}[TopologicalSpace X]{A K:Set X}(ac:IsPreconnected A)(kc:IsClosed K)(miss:Disjoint A (frontier K)):
    A ⊆ interior K ∨ A ⊆ Kᶜ:=by
  apply IsPreconnected.subset_or_subset isOpen_interior kc.isOpen_compl (Set.disjoint_left.mpr fun _ h n=>n (interior_subset h)) _ ac
  intro x hx;by_cases inside:x∈K
  · left;by_contra no
    apply Set.disjoint_left.mp miss hx
    exact ⟨subset_closure inside,no⟩
  · exact Or.inr inside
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
def stockUnitSphereDir (x:Plane)(nz:x≠0):sphere (0:Plane) 1:=
  ⟨‖x‖⁻¹ • x,by rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr nz)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr nz)]⟩
theorem positive_radial_scaling_does_not_change_the_actual_stock_unit_direction (x:Plane)(nz:x≠0){a:ℝ}(ap:0<a):
   stockUnitSphereDir (a • x) (smul_ne_zero ap.ne' nz)=stockUnitSphereDir x nz:=by
  apply Subtype.ext;change ‖a • x‖⁻¹ • (a • x)=‖x‖⁻¹ • x
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ap,smul_smul,mul_inv_rev, mul_assoc,inv_mul_cancel₀ ap.ne',mul_one]
def normalizedStockRayGauge (K:Set Plane)(nz:∀x∈K,x≠0):C(↥K,sphere (0:Plane) 1):=
  ⟨fun x=>stockUnitSphereDir x.val (nz _ x.property),by
    apply Continuous.subtype_mk;exact (continuous_subtype_val.norm.inv₀ (fun x=>norm_ne_zero_iff.mpr (nz _ x.property))).smul continuous_subtype_val⟩
/-- A compact rim with precisely one intersection along every positive ray carries a continuous strictly positive radial profile without any convexity, differentiability, or polygon regularity hypothesis. -/
theorem one_ray_one_point_on_a_compact_nonconvex_rim_produces_a_continuous_reciprocal_radial_profile
    (K:Set Plane)(kc:IsCompact K)(nz:∀x∈K,x≠0)
    (ray:∀u:sphere (0:Plane) 1,∃!s:ℝ,0<s ∧ s • u.val∈K):
    ∃R:C(sphere (0:Plane) 1,ℝ),(∀u,0<R u) ∧ K=range (fun u=>(R u) • u.val):=by
  classical
  let D:=normalizedStockRayGauge K nz
  have inv(x:↥K):‖x.val‖ • (D x).val=x.val:=by
    change ‖x.val‖ • (‖x.val‖⁻¹ • x.val)=x.val;rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (nz _ x.property)),one_smul]
  have pos(x:↥K):0<‖x.val‖:=norm_pos_iff.mpr (nz _ x.property)
  have di:Function.Injective D:=by
    intro x y eq
    obtain ⟨s,_,unique⟩:=ray (D x)
    have h:‖x.val‖=‖y.val‖:=(unique _ ⟨pos x,(inv x).symm ▸ x.property⟩).trans
      (unique _ ⟨pos y,by rw [eq,inv y];exact y.property⟩).symm
    exact Subtype.ext ((inv x).symm.trans ((congrArg₂ (fun t:ℝ=>fun u:sphere (0:Plane) 1=>t • u.val) h eq).trans (inv y)))
  have onto:Function.Surjective D:=by
    intro u;obtain ⟨s,⟨sp,mem⟩,_⟩:=ray u
    refine ⟨⟨s • u.val,mem⟩,?_⟩
    have uz:u.val≠0:=ne_of_mem_sphere u.property one_ne_zero
    change stockUnitSphereDir (s • u.val) (smul_ne_zero sp.ne' uz)=u
    rw [positive_radial_scaling_does_not_change_the_actual_stock_unit_direction u.val uz sp]
    apply Subtype.ext;change ‖u.val‖⁻¹ • u.val=u.val;rw [mem_sphere_zero_iff_norm.mp u.property,inv_one,one_smul]
  letI : CompactSpace K:=isCompact_iff_compactSpace.mp kc
  let H:↥K ≃ₜ sphere (0:Plane) 1:=(D.continuous.isClosedEmbedding di).isEmbedding.toHomeomorphOfSurjective onto
  let R:C(sphere (0:Plane) 1,ℝ):=⟨fun u=>‖(H.symm u).val‖,(continuous_subtype_val.comp H.symm.continuous).norm⟩
  refine ⟨R,fun u=>pos (H.symm u),?_⟩;ext x;constructor
  · intro hx;let y:↥K:=⟨x,hx⟩;refine ⟨H y,?_⟩
    change ‖(H.symm (H y)).val‖ • (D y).val=x
    rw [H.symm_apply_apply];exact inv y
  · rintro ⟨u,rfl⟩
    have eq:D (H.symm u)=u:=H.apply_symm_apply u
    have rev:=inv (H.symm u);rw [eq] at rev
    change ‖(H.symm u).val‖ • u.val∈K
    rw [rev];exact (H.symm u).property
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
def stockDirectionalScale (R:C(sphere (0:Plane) 1,ℝ))(x:Plane):Plane:=if h:x=0 then 0 else R (stockUnitSphereDir x h) • x
theorem stockDirectionalScale_at_zero(R:C(sphere (0:Plane) 1,ℝ)):stockDirectionalScale R 0=0:=by simp [stockDirectionalScale]
theorem whole_continuity_of_scaling_by_a_continuous_directional_profile_including_the_origin
    (R:C(sphere (0:Plane) 1,ℝ)):Continuous (stockDirectionalScale R):=by
  let U:=({(0:Plane)}ᶜ:Set Plane)
  have not0(x:Plane)(hx:x∈U):x≠0:=hx
  let D:=normalizedStockRayGauge U not0
  have within:ContinuousOn (stockDirectionalScale R) U:=by
    apply continuousOn_iff_continuous_restrict.mpr
    change Continuous (fun x:↥U=>stockDirectionalScale R x.val)
    have eq:(fun x:↥U=>stockDirectionalScale R x.val)=fun x:↥U=>R (D x) • x.val:=by
      funext x;change stockDirectionalScale R x.val=R (stockUnitSphereDir x.val (not0 _ x.property)) • x.val
      exact dif_neg (not0 _ x.property)
    rw [eq];exact (R.continuous.comp D.continuous).smul continuous_subtype_val
  obtain ⟨k,bound⟩:=(isCompact_range R.continuous.norm).bddAbove
  let M:=|k|+1
  have mp:0<M:=by dsimp [M];positivity
  have normBound(x:Plane):‖stockDirectionalScale R x‖≤M*‖x‖:=by
    by_cases zero:x=0
    · subst x;simp [stockDirectionalScale]
    · rw [stockDirectionalScale,dif_neg zero,norm_smul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg x)
      exact (bound (mem_range_self (f:=fun u=>‖R u‖) (stockUnitSphereDir x zero))).trans ((le_abs_self k).trans (by dsimp [M];linarith))
  apply continuous_iff_continuousAt.mpr;intro x
  by_cases zero:x=0
  · subst x;apply Metric.continuousAt_iff.mpr;intro ε ep
    refine ⟨ε/M,div_pos ep mp,?_⟩;intro q hq
    rw [stockDirectionalScale_at_zero,dist_zero_right]
    rw [dist_zero_right] at hq
    exact (normBound q).trans_lt ((mul_comm M ‖q‖).trans_lt ((lt_div_iff₀ mp).mp hq))
  · exact within.continuousAt (isOpen_compl_singleton.mem_nhds zero)
theorem stock_directional_scalings_cancel_whenever_their_radii_are_reciprocal
   (R S:C(sphere (0:Plane) 1,ℝ))(rp:∀u,0<R u)(recip:∀u,S u*R u=1)(x:Plane):
    stockDirectionalScale S (stockDirectionalScale R x)=x:=by
  by_cases zero:x=0
  · subst x;simp [stockDirectionalScale]
  · have nz:R (stockUnitSphereDir x zero) • x≠0:=smul_ne_zero (rp _).ne' zero
    rw [show stockDirectionalScale R x = _ from dif_neg zero, show stockDirectionalScale S (R (stockUnitSphereDir x zero) • x) = _ from dif_neg nz]
    rw [positive_radial_scaling_does_not_change_the_actual_stock_unit_direction x zero (rp _),smul_smul,recip,one_smul]
theorem a_continuous_single_radial_graph_even_if_nonconvex_is_an_exact_individual_planar_jordan_chart_rim
    (R:C(sphere (0:Plane) 1,ℝ))(rp:∀u,0<R u):
    ∃H:Plane ≃ₜ Plane,H '' sphere (0:Plane) 1=range (fun u=>(R u) • u.val):=by
  let S:C(sphere (0:Plane) 1,ℝ):=⟨fun u=>(R u)⁻¹,R.continuous.inv₀ (fun u=>(rp u).ne')⟩
  let H:Plane ≃ₜ Plane:={
    toFun:=stockDirectionalScale R
    invFun:=stockDirectionalScale S
    left_inv:=stock_directional_scalings_cancel_whenever_their_radii_are_reciprocal R S rp (fun u=>inv_mul_cancel₀ (rp u).ne')
    right_inv:=stock_directional_scalings_cancel_whenever_their_radii_are_reciprocal S R (fun u=>inv_pos.mpr (rp u)) (fun u=>mul_inv_cancel₀ (rp u).ne')
    continuous_toFun:=whole_continuity_of_scaling_by_a_continuous_directional_profile_including_the_origin R
    continuous_invFun:=whole_continuity_of_scaling_by_a_continuous_directional_profile_including_the_origin S }
  have eval(u:sphere (0:Plane) 1):H u.val=R u • u.val:=by
    have nz:u.val≠0:=ne_of_mem_sphere u.property one_ne_zero
    have dir:stockUnitSphereDir u.val nz=u:=by apply Subtype.ext;change ‖u.val‖⁻¹ • u.val=u.val;rw [mem_sphere_zero_iff_norm.mp u.property,inv_one,one_smul]
    change stockDirectionalScale R u.val=_;rw [stockDirectionalScale,dif_neg nz,dir]
  refine ⟨H,?_⟩;ext z;constructor
  · rintro ⟨u,um,rfl⟩;exact ⟨⟨u,um⟩,(eval ⟨u,um⟩).symm⟩
  · rintro ⟨u,rfl⟩;exact ⟨u.val,u.property,eval u⟩
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
/-- A faithful compact marked interior rim merely has to meet every positive ray once around its own center. The true polygon may be nonconvex and different rims may use different centers. -/
theorem individual_closed_stock_owner_rims_need_only_one_oriented_positive_ray_hit_about_their_own_center
    (K:Set Plane)(c:Plane)(kc:IsCompact K)(avoids:c∉K)
    (ray:∀u:sphere (0:Plane) 1,∃!s:ℝ,0<s ∧ c+s • u.val∈K):
    ∃A:Plane ≃ₜ Plane,A '' sphere (0:Plane) 1=K:=by
  let T:Plane ≃ₜ Plane:=Homeomorph.addLeft c
  let K0:=T.symm '' K
  have inv(x:Plane):x∈K0 ↔ c+x∈K:=by
    constructor
    · rintro ⟨z,zm,eq⟩;have q:=congrArg T eq;rw [T.apply_symm_apply] at q;change T x∈K;rw [←q];exact zm
    · intro h;exact ⟨T x,h,T.symm_apply_apply x⟩
  have nz(x:Plane)(xm:x∈K0):x≠0:=by rintro rfl;exact avoids (by simpa using (inv 0).mp xm)
  have hits(u:sphere (0:Plane) 1):∃!s:ℝ,0<s ∧ s • u.val∈K0:=by
    obtain ⟨s,⟨sp,sm⟩,un⟩:=ray u
    exact ⟨s,⟨sp,(inv _).mpr sm⟩,fun z p=>un z ⟨p.1,(inv _).mp p.2⟩⟩
  obtain ⟨R,rp,vals⟩:=one_ray_one_point_on_a_compact_nonconvex_rim_produces_a_continuous_reciprocal_radial_profile K0 (kc.image T.symm.continuous) nz hits
  obtain ⟨H,hs⟩:=a_continuous_single_radial_graph_even_if_nonconvex_is_an_exact_individual_planar_jordan_chart_rim R rp
  refine ⟨H.trans T,?_⟩
  change (T ∘ H) '' sphere 0 1=K
  rw [Set.image_comp,hs,←vals];ext z;constructor
  · rintro ⟨x,xm,rfl⟩;exact (inv x).mp xm
  · intro zm;exact ⟨T.symm z,⟨z,zm,rfl⟩,T.apply_symm_apply z⟩
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
open scoped Pointwise Topology
noncomputable section
/-- A compact convex polygon (or any convex compact support) provides a continuous gauge with exact unit set its physical boundary and exact positive homogeneity along all rays from the moving material center. -/
def stockEarGauge (K:Set Plane)(c x:Plane):ℝ:=gauge ((-c) +ᵥ K) (x-c)
theorem true_centered_stock_convex_ear_gauge (K:Set Plane)(kc:Convex ℝ K)(kb:Bornology.IsBounded K)
    (c:Plane)(ci:c∈interior K):
    Continuous (stockEarGauge K c) ∧ (∀x,0≤ stockEarGauge K c x) ∧
     (∀x,0< stockEarGauge K c x ↔ x≠c) ∧ (∀x,stockEarGauge K c x<1 ↔ x∈interior K) ∧
     (∀x,stockEarGauge K c x=1 ↔ x∈frontier K) ∧
     ∀x (t:ℝ),0≤t → stockEarGauge K c (c+t • (x-c))=t*stockEarGauge K c x:=by
  let D:=(-c) +ᵥ K
  have hc:Convex ℝ D:=kc.vadd _
  have near:D∈𝓝 (0:Plane):=by
    rw [←mem_interior_iff_mem_nhds];dsimp [D];rw [interior_vadd];simpa [mem_vadd_set_iff_neg_vadd_mem,vadd_eq_add] using ci
  have bd:Bornology.IsVonNBounded ℝ D:=by
    dsimp [D];simpa using (NormedSpace.isVonNBounded_of_isBounded ℝ kb)
  refine ⟨(continuous_gauge hc near).comp (continuous_id.sub continuous_const),fun x=>gauge_nonneg _,?_,?_,?_,?_⟩
  · intro x;change 0<gauge D (x-c) ↔ _;rw [gauge_pos (absorbent_nhds_zero near) bd,sub_ne_zero]
  · intro x;change gauge D (x-c)<1 ↔ _;rw [gauge_lt_one_iff_mem_interior hc near];dsimp [D];rw [interior_vadd,mem_vadd_set_iff_neg_vadd_mem]
    simp [vadd_eq_add,add_comm]
  · intro x;change gauge D (x-c)=1 ↔ _;rw [gauge_eq_one_iff_mem_frontier hc near];have df:D=(Homeomorph.addLeft (-c)) '' K:=rfl
    rw [df,←Homeomorph.image_frontier];change x-c∈(-c)+ᵥ frontier K ↔ _;rw [mem_vadd_set_iff_neg_vadd_mem]
    simp [vadd_eq_add,add_comm]
  · intro x t ht;change gauge D ((c+t • (x-c))-c)=t*gauge D (x-c)
    rw [add_sub_cancel_left,gauge_smul_of_nonneg ht,smul_eq_mul]
/-- Every point of the punctured interior lies at its original gauge fraction along a unique
ray from the center to the actual physical support frontier. This explicit point is what a local
ear move will fix at every incident boundary datum. -/
theorem every_point_away_from_a_convex_ear_center_has_an_exact_frontier_radial_witness
    (K:Set Plane)(kc:Convex ℝ K)(kb:Bornology.IsBounded K)(c:Plane)(ci:c∈interior K)
    (x:Plane)(diff:x≠c):
    ∃q∈frontier K,x=c+(stockEarGauge K c x) • (q-c):=by
  obtain ⟨_,_,pos,_,bd,hom⟩:=true_centered_stock_convex_ear_gauge K kc kb c ci
  let r:=stockEarGauge K c x
  have rp:0<r:=(pos _).mpr diff
  let q:=c+r⁻¹ • (x-c)
  have front:q∈frontier K:=(bd q).mp (by dsimp [q];rw [hom x _ (inv_pos.mpr rp).le];exact inv_mul_cancel₀ rp.ne')
  refine ⟨q,front,?_⟩
  change x=c+r • ((c+r⁻¹ • (x-c))-c)
  rw [add_sub_cancel_left,smul_smul,mul_inv_cancel₀ rp.ne',one_smul];abel
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
def stockEarSlide (K:Set Plane)(a b x:Plane):Plane:=x+max 0 (1-stockEarGauge K a x) • (b-a)
theorem a_local_stock_ear_slide_is_continuous_and_fixes_the_entire_outside_pointwise
    (K:Set Plane)(kc:Convex ℝ K)(kb:Bornology.IsBounded K)(a b:Plane)(ai:a∈interior K):
    Continuous (stockEarSlide K a b) ∧ (∀x,x∉interior K → stockEarSlide K a b x=x) ∧ stockEarSlide K a b a=b:=by
  obtain ⟨cont,_,p,inside,_,_⟩:=true_centered_stock_convex_ear_gauge K kc kb a ai
  refine ⟨continuous_id.add ((continuous_const.max (continuous_const.sub cont)).smul continuous_const),?_,?_⟩
  · intro x hout;have h:1≤ stockEarGauge K a x:=le_of_not_gt (fun z=>hout ((inside x).mp z))
    simp [stockEarSlide,max_eq_left (sub_nonpos.mpr h)]
  · simp [stockEarSlide,stockEarGauge]
theorem a_local_stock_ear_slide_transports_every_spoke_by_its_exact_old_affine_parameter
    (K:Set Plane)(kc:Convex ℝ K)(kb:Bornology.IsBounded K)(a b:Plane)(ai:a∈interior K)
    {q:Plane}(boundary:q∈frontier K){t:ℝ}(t0:0≤t)(t1:t≤1):
    stockEarSlide K a b (a+t • (q-a))=b+t • (q-b):=by
  obtain ⟨_,_,_,_,bd,hom⟩:=true_centered_stock_convex_ear_gauge K kc kb a ai
  have eq:stockEarGauge K a (a+t • (q-a))=t:=by rw [hom q t t0,(bd q).mpr boundary,mul_one]
  rw [stockEarSlide,eq,max_eq_right (sub_nonneg.mpr t1)]
  module
theorem reversing_a_convex_ear_center_motion_recovers_every_material_point_in_the_entire_plane
    (K:Set Plane)(kc:Convex ℝ K)(kb:Bornology.IsBounded K)(a b:Plane)(ai:a∈interior K)(bi:b∈interior K):
    Function.LeftInverse (stockEarSlide K b a) (stockEarSlide K a b):=by
  obtain ⟨_,out,center⟩:=a_local_stock_ear_slide_is_continuous_and_fixes_the_entire_outside_pointwise K kc kb a b ai
  obtain ⟨_,out2,center2⟩:=a_local_stock_ear_slide_is_continuous_and_fixes_the_entire_outside_pointwise K kc kb b a bi
  intro x;by_cases hx:x∈interior K
  · by_cases eq:x=a
    · simpa only [eq,center,center2]
    · obtain ⟨q,hq,shape⟩:=every_point_away_from_a_convex_ear_center_has_an_exact_frontier_radial_witness K kc kb a ai x eq
      obtain ⟨_,nn,_,inside,_,_⟩:=true_centered_stock_convex_ear_gauge K kc kb a ai
      let t:=stockEarGauge K a x
      have t0:0≤t:=nn x
      have t1:t≤1:=((inside x).mpr hx).le
      have h:stockEarSlide K a b x=b+t • (q-b):=by
        calc
          stockEarSlide K a b x=stockEarSlide K a b (a+t • (q-a)):=congrArg _ shape
          _=b+t • (q-b):=a_local_stock_ear_slide_transports_every_spoke_by_its_exact_old_affine_parameter K kc kb a b ai hq t0 t1
      rw [h,a_local_stock_ear_slide_transports_every_spoke_by_its_exact_old_affine_parameter K kc kb b a bi hq t0 t1]
      exact shape.symm
  · rw [out x hx,out2 x hx]
theorem every_convex_support_with_two_interior_stock_centers_gives_an_ambient_spoke_preserving_ear_homeomorphism
    (K:Set Plane)(kc:Convex ℝ K)(kb:Bornology.IsBounded K)(a b:Plane)(ai:a∈interior K)(bi:b∈interior K):
    ∃H:Plane ≃ₜ Plane,H a=b ∧ (∀x,x∉interior K → H x=x) ∧
      ∀q∈frontier K,∀t∈Icc (0:ℝ) 1,H (a+t • (q-a))=b+t • (q-b):=by
  obtain ⟨C,F,h⟩:=a_local_stock_ear_slide_is_continuous_and_fixes_the_entire_outside_pointwise K kc kb a b ai
  let H:Plane ≃ₜ Plane := {
    toFun:=stockEarSlide K a b
    invFun:=stockEarSlide K b a
    left_inv:=reversing_a_convex_ear_center_motion_recovers_every_material_point_in_the_entire_plane K kc kb a b ai bi
    right_inv:=reversing_a_convex_ear_center_motion_recovers_every_material_point_in_the_entire_plane K kc kb b a bi ai
    continuous_toFun:=C
    continuous_invFun:=(a_local_stock_ear_slide_is_continuous_and_fixes_the_entire_outside_pointwise K kc kb b a bi).1 }
  exact ⟨H,h,F,fun q hq t ht=>a_local_stock_ear_slide_transports_every_spoke_by_its_exact_old_affine_parameter K kc kb a b ai hq ht.1 ht.2⟩
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
/-- A finite certificate uses only set membership, a bounded convex support, and exact segment endpoints at every source-level ear move. It contains NO homeomorphism data. An ear can be put on or taken off. -/
inductive FiniteCertifiedStockPolygonEars:Set Plane → Prop where
  | ray (K:Set Plane)(c:Plane)(kc:IsCompact K)(avoids:c∉K)
      (hits:∀u:sphere (0:Plane) 1,∃!s:ℝ,0<s ∧ c+s • u.val∈K):FiniteCertifiedStockPolygonEars K
  | bend (D rest:Set Plane)(a b p q:Plane)(dc:Convex ℝ D)(db:Bornology.IsBounded D)
      (ai:a∈interior D)(bi:b∈interior D)(pf:p∈frontier D)(qf:q∈frontier D)
      (outside:∀x∈rest,x∉interior D)
      (prior:FiniteCertifiedStockPolygonEars (rest∪segment ℝ a p∪segment ℝ a q)):
      FiniteCertifiedStockPolygonEars (rest∪segment ℝ b p∪segment ℝ b q)
theorem any_finite_actual_ear_certificate_constructs_a_global_ambient_homeomorphism_with_the_exact_polygon_as_rim
    {K:Set Plane}(cert:FiniteCertifiedStockPolygonEars K):∃H:Plane ≃ₜ Plane,H '' sphere (0:Plane) 1=K:=by
  induction cert with
  | ray K c kc avoids hits => exact individual_closed_stock_owner_rims_need_only_one_oriented_positive_ray_hit_about_their_own_center K c kc avoids hits
  | bend D rest a b p q dc db ai bi pf qf outside prior ih =>
    obtain ⟨H,base⟩:=ih
    obtain ⟨T,_,fix,spokes⟩:=every_convex_support_with_two_interior_stock_centers_gives_an_ambient_spoke_preserving_ear_homeomorphism D dc db a b ai bi
    have unchanged:T '' rest=rest:=by
      ext z;constructor
      · rintro ⟨x,h,rfl⟩;rw [fix x (outside x h)];exact h
      · intro h;exact ⟨z,h,fix z (outside z h)⟩
    have edges(u:Plane)(uf:u∈frontier D):T '' segment ℝ a u=segment ℝ b u:=by
      rw [segment_eq_image' ℝ a u,segment_eq_image' ℝ b u];ext z;constructor
      · rintro ⟨_,⟨t,tm,rfl⟩,rfl⟩;exact ⟨t,tm,(spokes u uf t tm).symm⟩
      · rintro ⟨t,tm,rfl⟩;exact ⟨_,⟨t,tm,rfl⟩,spokes u uf t tm⟩
    exact ⟨H.trans T,by change (T ∘ H) '' sphere 0 1=_;rw [Set.image_comp,base,image_union,image_union,unchanged,edges p pf,edges q qf]⟩
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
def stockEarPoly {I:Type*}(L:I→Plane→L[ℝ]ℝ)(d:I→ℝ)(M:ℝ):Set Plane:=closedBall 0 M∩⋂i,(L i) ⁻¹' Iic (d i)
/-- The ear proof needs only a table of real linear inequalities. In particular, proving the support misses all other edges need not use intersection topology or a supplied Jordan domain. No triangulation theorem is assumed here. -/
theorem finite_linear_tests_recover_every_topological_ear_support_hypothesis
    {I:Type*}[Finite I](L:I→Plane→L[ℝ]ℝ)(d:I→ℝ)(nz:∀i,∃v:Plane,L i v=1)(M:ℝ):
    let K:=stockEarPoly L d M
    Convex ℝ K ∧ Bornology.IsBounded K ∧
    (∀x, x∈K ↔ ‖x‖≤M ∧ ∀i,L i x≤ d i) ∧
    (∀x,‖x‖<M → (∀i,L i x< d i) → x∈interior K) ∧
    (∀x,(∃i,d i≤ L i x) → x∉interior K):=by
  classical
  let V:=fun i=>(L i) ⁻¹' Iic (d i)
  have convex(i:I):Convex ℝ (V i):=convex_halfSpace_le (L i).toLinearMap.isLinear (d i)
  have bound(i:I):interior (V i)=(L i) ⁻¹' Iio (d i):=by
    obtain ⟨v,hv⟩:=nz i
    have sur:Function.Surjective (L i):=fun r=>⟨r • v,by simp [map_smul,hv]⟩
    rw [←((L i).isOpenMap sur).preimage_interior_eq_interior_preimage (L i).continuous (Iic (d i)),interior_Iic]
  refine ⟨(convex_closedBall (0:Plane) M).inter (convex_iInter convex),isBounded_closedBall.subset inter_subset_left,?_,?_,?_⟩
  · intro x;change x∈closedBall 0 M∩⋂i,V i ↔ _
    simp [V,mem_closedBall,dist_zero_right]
  · intro x hM strict
    change x∈interior (closedBall 0 M∩⋂i,V i)
    rw [interior_inter,interior_iInter_of_finite]
    have xb:x∈ball (0:Plane) M:=mem_ball.mpr (by simpa only [dist_zero_right] using hM)
    have bi:x∈interior (closedBall (0:Plane) M):=interior_mono ball_subset_closedBall (by rwa [isOpen_ball.interior_eq])
    exact ⟨bi,mem_iInter.mpr (fun i=>by rw [bound i];exact strict i)⟩
  · intro x h hi;obtain ⟨i,h⟩:=h
    have inc:stockEarPoly L d M⊆V i:=fun _ h=>mem_iInter.mp h.2 i
    have inner:=interior_mono inc hi;rw [bound i] at inner;exact (not_lt_of_ge h) inner
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
/-- Each triangle-ear deformation can now be checked at the finitely many original polygon vertices alone. Consequences assert an ambient homeomorphism of the entire plane; no point-by-point trace separation is an input. -/
theorem finite_endpoint_signs_certify_a_correct_ambient_polygon_ear_preserving_every_other_material_edge
    {I J:Type*}[Finite I](L:I→Plane→L[ℝ]ℝ)(d:I→ℝ)(nz:∀i,∃v:Plane,L i v=1)(M:ℝ)
    (a b p q:Plane)(ma:‖a‖<M)(mb:‖b‖<M)(mp:‖p‖≤M)(mq:‖q‖≤M)
    (ia:∀i,L i a< d i)(ib:∀i,L i b< d i)(ip:∀i,L i p≤ d i)(iq:∀i,L i q≤ d i)
    (hp:∃i,L i p=d i)(hq:∃i,L i q=d i)(u v:J→Plane)
    (outside:∀j,∃i,d i≤ L i (u j) ∧ d i≤ L i (v j))
    (prior:FiniteCertifiedStockPolygonEars ((⋃j,segment ℝ (u j) (v j))∪segment ℝ a p∪segment ℝ a q)):
    FiniteCertifiedStockPolygonEars ((⋃j,segment ℝ (u j) (v j))∪segment ℝ b p∪segment ℝ b q):=by
  obtain ⟨kc,kb,inside,strict,excl⟩:=finite_linear_tests_recover_every_topological_ear_support_hypothesis L d nz M
  let K:=stockEarPoly L d M
  have limits(x:Plane)(hm:‖x‖≤M)(all:∀i,L i x≤ d i)(boundary:∃i,L i x=d i):x∈frontier K:=by
    obtain ⟨i,eq⟩:=boundary
    exact ⟨subset_closure ((inside x).mpr ⟨hm,all⟩),excl x ⟨i,eq.ge⟩⟩
  apply FiniteCertifiedStockPolygonEars.bend K _ a b p q kc kb (strict a ma ia) (strict b mb ib) (limits p mp ip hp) (limits q mq iq hq) _ prior
  intro z hz
  obtain ⟨j,hj⟩:=mem_iUnion.mp hz
  obtain ⟨i,ui,vi⟩:=outside j
  have hc:Convex ℝ {x:Plane|d i≤ L i x}:=convex_halfSpace_ge (L i).toLinearMap.isLinear _
  exact excl z ⟨i,hc.segment_subset ui vi hj⟩
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
theorem stockPhysicalSegmentCompact(p q:Plane):IsCompact (segment ℝ p q):=by
  rw [segment_eq_image'];apply isCompact_Icc.image;fun_prop
def stockOutwardRay (p v:Plane):Set Plane:=(fun t:ℝ=>p+t • (v-p)) '' Ici 0
theorem stockOutwardRay_closed_and_convex (p v:Plane):IsClosed (stockOutwardRay p v) ∧ Convex ℝ (stockOutwardRay p v):=by
  constructor
  · have eq:stockOutwardRay p v=(Homeomorph.addLeft p) '' ((fun t:ℝ=>t • (v-p)) '' Ici 0):=by rw [Set.image_image] <;> rfl
    rw [eq];exact (Homeomorph.addLeft p).isClosedMap _ (isClosedMap_smul_left (𝕜:=ℝ) (v-p) _ isClosed_Ici)
  · have eq:stockOutwardRay p v=(AffineMap.lineMap (k:=ℝ) p v) '' Ici 0:=by
      unfold stockOutwardRay;congr 1;funext t;rw [AffineMap.lineMap_apply_module'];abel
    rw [eq];exact (convex_Ici (𝕜:=ℝ) (0:ℝ)).affine_image _
/-- An empty triangular ear meeting a further straight side only at its first endpoint has a strict separator away from the contact. Unlike separating whole closed edges from the closed triangle, this statement does not discard legitimate contacts with the retained rim. -/
theorem one_nonoverlapping_incident_polygon_edge_gives_a_strict_line_certificate_with_correct_touching_endpoint
    (p q b v:Plane)(vp:v≠p)(nondeg:p∉ segment ℝ q b)
    (touch:∀z∈segment ℝ p v,z∈convexHull ℝ ({p,q,b}:Set Plane) → z=p):
    ∃L:Plane→L[ℝ]ℝ,L q< L p ∧ L b< L p ∧ L p≤ L v:=by
  let D:=convexHull ℝ ({p,q,b}:Set Plane)
  have pd:p∈D:=subset_convexHull _ _ (by simp)
  have qd:q∈D:=subset_convexHull _ _ (by simp)
  have bd:b∈D:=subset_convexHull _ _ (by simp)
  have inner:segment ℝ q b⊆D:=(convex_convexHull ℝ _).segment_subset qd bd
  have far:Disjoint (segment ℝ q b) (stockOutwardRay p v):=by
    apply disjoint_left.mpr;intro z front ray
    obtain ⟨t,t0,read⟩:=ray
    by_cases small:t≤1
    · have h:z∈segment ℝ p v:=by rw [segment_eq_image'];exact ⟨t,⟨t0,small⟩,read⟩
      exact nondeg (touch z h (inner front) ▸ front)
    · have tp:0<t:=lt_trans zero_lt_one (lt_of_not_ge small)
      have recip:t⁻¹∈Icc (0:ℝ) 1:=⟨inv_nonneg.mpr tp.le,(inv_le_one₀ tp).mpr (le_of_not_ge small)⟩
      have inside:v∈segment ℝ p z:=by
        rw [segment_eq_image'];refine ⟨t⁻¹,recip,?_⟩
        change p+t⁻¹ • (z-p)=v
        change p+t • (v-p)=z at read
        rw [←read,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ tp.ne',one_smul];abel
      exact vp (touch v (right_mem_segment ℝ p v) ((convex_convexHull ℝ _).segment_subset pd (inner front) inside))
  obtain ⟨closed,cv⟩:=stockOutwardRay_closed_and_convex p v
  obtain ⟨L,h,k,below,hk,above⟩:=geometric_hahn_banach_compact_closed (convex_segment (𝕜:=ℝ) q b) (stockPhysicalSegmentCompact q b) cv closed far
  have above0:k< L p:=above _ (show p∈stockOutwardRay p v from ⟨(0:ℝ),show (0:ℝ)≤0 from le_rfl,by simp⟩)
  refine ⟨L,(below q (left_mem_segment ℝ q b)).trans (hk.trans above0),(below b (right_mem_segment ℝ q b)).trans (hk.trans above0),?_⟩
  by_contra! less
  let t:ℝ:=(L p-k)/(L p-L v)+1
  have gap:0< L p-L v:=sub_pos.mpr less
  have t0:0≤t:=by dsimp [t];positivity
  have contra:k< L (p+t • (v-p)):=above _ (show p+t • (v-p)∈stockOutwardRay p v from ⟨t,t0,rfl⟩)
  simp only [map_add,map_smul,map_sub,smul_eq_mul] at contra
  have prod:t*(L p-L v)=L p-k+(L p-L v):=by dsimp [t];field_simp [gap.ne'] <;> ring
  nlinarith
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
/-- All disjoint nonincident polygon edges admit strict cut tests; the case of contact at an ear endpoint is handled by the preceding ray separator. -/
theorem one_disjoint_remaining_original_polygon_edge_has_a_single_strict_cut_for_the_whole_ear_triangle
    (p q b u v:Plane)(apart:Disjoint (convexHull ℝ ({p,q,b}:Set Plane)) (segment ℝ u v)):
    ∃(L:Plane→L[ℝ]ℝ)(h:ℝ),L p< h ∧ L q< h ∧ L b< h ∧ h< L u ∧ h< L v:=by
  have finite:({p,q,b}:Set Plane).Finite:=by simp
  obtain ⟨L,h,k,lo,hk,hi⟩:=geometric_hahn_banach_compact_closed (convex_convexHull ℝ _) (finite.isCompact_convexHull ℝ) (convex_segment (𝕜:=ℝ) u v) (stockPhysicalSegmentCompact u v).isClosed apart
  refine ⟨L,h,lo p (subset_convexHull ℝ _ (by simp)),lo q (subset_convexHull ℝ _ (by simp)),lo b (subset_convexHull ℝ _ (by simp)),hk.trans (hi u (left_mem_segment ℝ u v)),hk.trans (hi v (right_mem_segment ℝ u v))⟩
/-- Each of the two ends of the retained chord is strictly exposed relative to both interior move centers. The expression for its original center only needs to be a genuine interior chord fraction. -/
theorem moving_a_genuine_interior_chord_point_and_its_ear_apex_leaves_a_strict_supporting_line_at_one_chord_end
    (p q b:Plane)(nondeg:p∉ segment ℝ q b){t:ℝ}(tp:0<t)(tu:t≤1):
    ∃L:Plane→L[ℝ]ℝ,L q< L p ∧ L b< L p ∧ L (p+t • (q-p))< L p ∧ ∃v,L v=1:=by
  obtain ⟨L,h,below,above⟩:=geometric_hahn_banach_closed_point (convex_segment (𝕜:=ℝ) q b) (stockPhysicalSegmentCompact q b).isClosed nondeg
  have qlt: L q< L p:=(below q (left_mem_segment ℝ q b)).trans above
  have blt: L b< L p:=(below b (right_mem_segment ℝ q b)).trans above
  refine ⟨L,qlt,blt,?_,?_⟩
  · simp only [map_add,map_smul,map_sub,smul_eq_mul];nlinarith [mul_neg_of_pos_of_neg tp (sub_neg.mpr qlt)]
  · have dif:L (p-q)≠0:=by rw [map_sub];exact sub_ne_zero.mpr qlt.ne'
    refine ⟨(L (p-q))⁻¹ • (p-q),?_⟩;rw [map_smul,smul_eq_mul,inv_mul_cancel₀ dif]
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
def stockEarTriangle (p q b:Plane):Set Plane:=convexHull ℝ ({p,q,b}:Set Plane)
def stockOutsideEdgeTouchesOnlyTheMarkedEarEnd (p q b u v:Plane):Prop:=
  ∃w:Plane,w≠p ∧ ((u=p ∧ v=w) ∨ (v=p ∧ u=w)) ∧ ∀z∈segment ℝ p w,z∈stockEarTriangle p q b → z=p
def stockEarRankOneCut (p q b u v:Plane)(L:Plane→L[ℝ]ℝ)(h:ℝ):Prop:=
  L p≤ h ∧ L q≤ h ∧ L b< h ∧ L (midpoint ℝ p q)< h ∧ h≤ L u ∧ h≤ L v ∧ ∃v,L v=1
theorem a_strict_comparison_at_two_physical_vertices_makes_the_cut_normal_surjective
    (L:Plane→L[ℝ]ℝ){p q:Plane}(d:L p< L q):∃v,L v=1:=by
  have inv:L (q-p)≠0:=by rw [map_sub];exact sub_ne_zero.mpr d.ne'
  exact ⟨(L (q-p))⁻¹ • (q-p),by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ inv]⟩
theorem the_literal_stock_midpoint_satisfies_every_strict_or_half_strict_chord_cut
    (L:Plane→L[ℝ]ℝ)(p q:Plane)(h:ℝ)(pp:L p≤ h)(qq:L q≤ h)(strict:L p< h ∨ L q< h):L (midpoint ℝ p q)< h:=by
  have e:L (midpoint ℝ p q)=(L p+L q)/2:=by rw [midpoint_eq_smul_add,map_smul,map_add,smul_eq_mul,invOf_eq_inv];ring
  rw [e];rcases strict with hp|hq <;> linarith
theorem an_incident_untouched_edge_of_a_genuine_empty_ear_has_all_required_endpoint_inequalities
    (p q b u v:Plane)(nondeg:p∉ segment ℝ q b)(left:stockOutsideEdgeTouchesOnlyTheMarkedEarEnd p q b u v):
    ∃L h,stockEarRankOneCut p q b u v L h:=by
  obtain ⟨w,wp,ends,touch⟩:=left
  obtain ⟨L,qq,bb,ww⟩:=one_nonoverlapping_incident_polygon_edge_gives_a_strict_line_certificate_with_correct_touching_endpoint p q b w wp nondeg touch
  have mid:=the_literal_stock_midpoint_satisfies_every_strict_or_half_strict_chord_cut L p q (L p) le_rfl qq.le (Or.inr qq)
  have init:=a_strict_comparison_at_two_physical_vertices_makes_the_cut_normal_surjective L qq
  refine ⟨L,L p,le_rfl,qq.le,bb,mid,?_⟩
  rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨le_rfl,ww,init⟩
  · exact ⟨ww,le_rfl,init⟩
theorem all_edges_of_any_genuinely_empty_triangular_ear_admit_finite_independently_checkable_endpoint_cuts
    (p q b:Plane)(np:p∉ segment ℝ q b)(nq:q∉ segment ℝ p b)(u v:Plane)
    (edge:Disjoint (stockEarTriangle p q b) (segment ℝ u v) ∨ stockOutsideEdgeTouchesOnlyTheMarkedEarEnd p q b u v ∨ stockOutsideEdgeTouchesOnlyTheMarkedEarEnd q p b u v):
    ∃L h,stockEarRankOneCut p q b u v L h:=by
  rcases edge with sep|left|right
  · obtain ⟨L,h,pl,ql,bl,ul,vl⟩:=one_disjoint_remaining_original_polygon_edge_has_a_single_strict_cut_for_the_whole_ear_triangle p q b u v sep
    exact ⟨L,h,pl.le,ql.le,bl,the_literal_stock_midpoint_satisfies_every_strict_or_half_strict_chord_cut L p q h pl.le ql.le (Or.inl pl),
      ul.le,vl.le,a_strict_comparison_at_two_physical_vertices_makes_the_cut_normal_surjective L (pl.trans ul)⟩
  · exact an_incident_untouched_edge_of_a_genuine_empty_ear_has_all_required_endpoint_inequalities p q b u v np left
  · obtain ⟨L,h,ql,pl,bl,md,ul,vl,nonzero⟩:=an_incident_untouched_edge_of_a_genuine_empty_ear_has_all_required_endpoint_inequalities q p b u v nq right
    exact ⟨L,h,pl,ql,bl,by rwa [midpoint_comm] at md,ul,vl,nonzero⟩
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
/-- A genuinely empty nondegenerate triangular ear can always be inserted in the true planar
polygon. Nonincident edges only have to miss its closed triangle, and the two genuine adjacent
edges are allowed to share their prescribed endpoint. All the supporting lines and the convex
neighborhood for a boundary-fixing ambient plane homeomorphism are constructed. -/
theorem every_empty_triangle_on_a_simple_original_polygon_is_an_ambiently_valid_ear_move
    {J:Type*}[Finite J](p q b:Plane)(np:p∉ segment ℝ q b)(nq:q∉ segment ℝ p b)(u v:J→Plane)
    (edges:∀j,Disjoint (stockEarTriangle p q b) (segment ℝ (u j) (v j)) ∨
      stockOutsideEdgeTouchesOnlyTheMarkedEarEnd p q b (u j) (v j) ∨ stockOutsideEdgeTouchesOnlyTheMarkedEarEnd q p b (u j) (v j))
    (prior:FiniteCertifiedStockPolygonEars ((⋃j,segment ℝ (u j) (v j))∪segment ℝ (midpoint ℝ p q) p∪segment ℝ (midpoint ℝ p q) q)):
    FiniteCertifiedStockPolygonEars ((⋃j,segment ℝ (u j) (v j))∪segment ℝ b p∪segment ℝ b q):=by
  classical
  choose L h c using fun j=>all_edges_of_any_genuinely_empty_triangular_ear_admit_finite_independently_checkable_endpoint_cuts p q b np nq (u j) (v j) (edges j)
  obtain ⟨P,pq,pb,_,pr⟩:=moving_a_genuine_interior_chord_point_and_its_ear_apex_leaves_a_strict_supporting_line_at_one_chord_end p q b np zero_lt_one le_rfl
  obtain ⟨Q,qp,qb,_,qr⟩:=moving_a_genuine_interior_chord_point_and_its_ear_apex_leaves_a_strict_supporting_line_at_one_chord_end q p b nq zero_lt_one le_rfl
  let a:=midpoint ℝ p q
  have pm:P a<P p:=the_literal_stock_midpoint_satisfies_every_strict_or_half_strict_chord_cut P p q (P p) le_rfl pq.le (Or.inr pq)
  have qm:Q a<Q q:=the_literal_stock_midpoint_satisfies_every_strict_or_half_strict_chord_cut Q p q (Q q) qp.le le_rfl (Or.inl qp)
  let I:=Unit ⊕ Unit ⊕ J
  let N:I→(Plane→L[ℝ]ℝ):=Sum.elim (fun _=>P) (Sum.elim (fun _=>Q) L)
  let T:I→ℝ:=Sum.elim (fun _=>P p) (Sum.elim (fun _=>Q q) h)
  let M:=1+‖a‖+‖b‖+‖p‖+‖q‖
  have bounds:‖a‖<M ∧ ‖b‖<M ∧ ‖p‖≤M ∧ ‖q‖≤M:=by dsimp [M];have A:=norm_nonneg a;have B:=norm_nonneg b;have P:=norm_nonneg p;have Q:=norm_nonneg q;refine ⟨?_,?_,?_,?_⟩ <;> linarith
  apply finite_endpoint_signs_certify_a_correct_ambient_polygon_ear_preserving_every_other_material_edge N T _ M a b p q bounds.1 bounds.2.1 bounds.2.2.1 bounds.2.2.2 _ _ _ _ ⟨Sum.inl (),rfl⟩ ⟨Sum.inr (Sum.inl ()),rfl⟩ u v _ prior
  · intro i;rcases i with _|(_|j)
    · exact pr
    · exact qr
    · exact (c j).2.2.2.2.2.2
  · intro i;rcases i with _|(_|j)
    · exact pm
    · exact qm
    · exact (c j).2.2.2.1
  · intro i;rcases i with _|(_|j)
    · exact pb
    · exact qb
    · exact (c j).2.2.1
  · intro i;rcases i with _|(_|j)
    · exact le_rfl
    · exact qp.le
    · exact (c j).1
  · intro i;rcases i with _|(_|j)
    · exact pq.le
    · exact le_rfl
    · exact (c j).2.1
  · intro j;exact ⟨Sum.inr (Sum.inr j),(c j).2.2.2.2.1,(c j).2.2.2.2.2.1⟩
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
/-- The base case of the genuine ear construction is automatic for every bounded closed convex
polygon with interior, not an axis-chosen sample family. Also valid for smooth convex rims. -/
theorem every_bounded_closed_convex_stock_boundary_with_interior_starts_an_authentic_polygon_ear_certificate
    (D:Set Plane)(dc:Convex ℝ D)(db:Bornology.IsBounded D)(closed:IsClosed D)(c:Plane)(ci:c∈interior D):
    FiniteCertifiedStockPolygonEars (frontier D):=by
  obtain ⟨_,nn,pos,_,bd,hom⟩:=true_centered_stock_convex_ear_gauge D dc db c ci
  apply FiniteCertifiedStockPolygonEars.ray (frontier D) c
  · have cp:IsCompact D:=isCompact_iff_isClosed_bounded.mpr ⟨closed,db⟩
    exact cp.of_isClosed_subset isClosed_frontier (by simpa only [closed.closure_eq] using (frontier_subset_closure : frontier D ⊆ closure D))
  · exact fun h=>h.2 ci
  · intro u
    let x:=c+u.val
    have ux:u.val≠0:=ne_of_mem_sphere u.property one_ne_zero
    have xc:x≠c:=by dsimp [x];simpa using ux
    let g:=stockEarGauge D c x
    have gp:0<g:=(pos x).mpr xc
    have eq(t:ℝ)(ht:0≤t):stockEarGauge D c (c+t • u.val)=t*g:=by
      have h:=hom x t ht
      simpa only [x,add_sub_cancel_left] using h
    refine ⟨g⁻¹,⟨inv_pos.mpr gp,(bd _).mp (by rw [eq _ (inv_pos.mpr gp).le];exact inv_mul_cancel₀ gp.ne')⟩,?_⟩
    rintro s ⟨sp,sf⟩
    have h:stockEarGauge D c (c+s • u.val)=1:=(bd _).mpr sf
    rw [eq s sp.le] at h;field_simp;exact h
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
theorem the_literal_straight_stock_chord_is_exactly_its_two_closed_midpoint_spokes (p q:Plane):
    segment ℝ p q=segment ℝ (midpoint ℝ p q) p∪segment ℝ (midpoint ℝ p q) q:=by
  let a:=midpoint ℝ p q
  have am:a=(1/2:ℝ) • (p+q):=by simp [a,midpoint_eq_smul_add,invOf_eq_inv]
  have present:a∈segment ℝ p q:=midpoint_mem_segment p q
  apply Subset.antisymm
  · intro x hx;rw [segment_eq_image' ℝ p q] at hx
    obtain ⟨t,tm,eq⟩:=hx
    by_cases small:t≤1/2
    · left;rw [segment_eq_image'];refine ⟨1-2*t,⟨by linarith,by linarith [tm.1]⟩,?_⟩
      change a+(1-2*t) • (p-a)=x
      rw [←eq];change a+(1-2*t) • (p-a)=p+t • (q-p);rw [am];module
    · right;rw [segment_eq_image'];refine ⟨2*t-1,⟨by linarith,by linarith [tm.2]⟩,?_⟩
      change a+(2*t-1) • (q-a)=x
      rw [←eq];change a+(2*t-1) • (q-a)=p+t • (q-p);rw [am];module
  · exact union_subset ((convex_segment (𝕜:=ℝ) p q).segment_subset present (left_mem_segment ℝ p q)) ((convex_segment (𝕜:=ℝ) p q).segment_subset present (right_mem_segment ℝ p q))
/-- The ear induction uses the real single retained chord, not a supplied subdivision. -/
theorem attaching_only_the_true_two_edges_of_any_empty_original_ear_preserves_an_ambient_planar_disk_chart
    {J:Type*}[Finite J](p q b:Plane)(np:p∉ segment ℝ q b)(nq:q∉ segment ℝ p b)(u v:J→Plane)
    (edges:∀j,Disjoint (stockEarTriangle p q b) (segment ℝ (u j) (v j)) ∨
      stockOutsideEdgeTouchesOnlyTheMarkedEarEnd p q b (u j) (v j) ∨ stockOutsideEdgeTouchesOnlyTheMarkedEarEnd q p b (u j) (v j))
    (prior:FiniteCertifiedStockPolygonEars ((⋃j,segment ℝ (u j) (v j))∪segment ℝ p q)):
    FiniteCertifiedStockPolygonEars ((⋃j,segment ℝ (u j) (v j))∪segment ℝ b p∪segment ℝ b q):=by
  apply every_empty_triangle_on_a_simple_original_polygon_is_an_ambiently_valid_ear_move p q b np nq u v edges
  rwa [the_literal_straight_stock_chord_is_exactly_its_two_closed_midpoint_spokes,←union_assoc] at prior
theorem three_physical_edges_of_every_real_planar_affine_triangle_start_the_complete_ear_induction
    (A:AffineBasis (Fin 3) ℝ Plane):
    FiniteCertifiedStockPolygonEars (segment ℝ (A 0) (A 1)∪segment ℝ (A 1) (A 2)∪segment ℝ (A 0) (A 2)):=by
  let D:=convexHull ℝ (range A)
  have cp:IsCompact D:=(finite_range A).isCompact_convexHull ℝ
  have seed:=every_bounded_closed_convex_stock_boundary_with_interior_starts_an_authentic_polygon_ear_certificate D (convex_convexHull ℝ _) cp.isBounded cp.isClosed _ A.centroid_mem_interior_convexHull
  have edge(i j k:Fin 3)(ki:k≠i)(kj:k≠j):segment ℝ (A i) (A j)⊆frontier D:=by
    intro x h
    have d:x∈D:=(convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (mem_range_self i)) (subset_convexHull ℝ _ (mem_range_self j)) h
    have cv:Convex ℝ ((A.coord k) ⁻¹' ({0}:Set ℝ)):=(convex_singleton (𝕜:=ℝ) (0:ℝ)).affine_preimage _
    have z:A.coord k x=0:=cv.segment_subset (A.coord_apply_ne ki) (A.coord_apply_ne kj) h
    exact ⟨subset_closure d,fun hi=>by change x∈interior (convexHull ℝ (range A)) at hi;rw [A.interior_convexHull] at hi;exact (hi k).ne' z⟩
  have boundary:frontier D=segment ℝ (A 0) (A 1)∪segment ℝ (A 1) (A 2)∪segment ℝ (A 0) (A 2):=by
    apply Subset.antisymm
    · intro x hx
      have inside:x∈D:=cp.isClosed.closure_eq ▸ hx.1
      have nonneg:∀i,0≤A.coord i x:=by change x∈convexHull ℝ (range A) at inside;rwa [A.convexHull_eq_nonneg_coord] at inside
      have neg:¬∀i,0<A.coord i x:=by intro H;exact hx.2 (by change x∈interior (convexHull ℝ (range A));rwa [A.interior_convexHull])
      push_neg at neg
      obtain ⟨i,iz⟩:=neg;have zero:A.coord i x=0:=le_antisymm iz (nonneg i)
      have total:=A.sum_coord_apply_eq_one x
      have place:=A.linear_combination_coord_eq_self x
      simp only [Fin.sum_univ_three] at total place
      fin_cases i
      · change A.coord 0 x=0 at zero;left;right;exact ⟨_,_,nonneg 1,nonneg 2,by linarith,by simpa [zero] using place⟩
      · change A.coord 1 x=0 at zero;right;exact ⟨_,_,nonneg 0,nonneg 2,by linarith,by simpa [zero] using place⟩
      · change A.coord 2 x=0 at zero;left;left;exact ⟨_,_,nonneg 0,nonneg 1,by linarith,by simpa [zero] using place⟩
    · exact union_subset (union_subset (edge 0 1 2 (by decide) (by decide)) (edge 1 2 0 (by decide) (by decide))) (edge 0 2 1 (by decide) (by decide))
  exact boundary ▸ seed
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
/-- The actual simple-drawing predicate already rules out a collapsed collinear three-edge circuit,
without adding a hidden nondegeneracy or choosing a special coordinate frame. -/
theorem every_true_three_edge_simple_stock_drawing_has_noncollinear_actual_vertices
    (x:ℕ→Plane)(clean:simpleChartDrawing 3 x):¬Collinear ℝ ({x 0,x 1,x 2}:Set Plane):=by
  obtain ⟨_,close,unique,_,adj,join⟩:=clean
  have n01:x 0≠x 1:=unique 0 1 (by decide) (by decide)
  have n12:x 1≠x 2:=unique 1 2 (by decide) (by decide)
  intro col
  rcases col.wbtw_or_wbtw_or_wbtw with mid|mid|mid
  · have in20:x 1∈segment ℝ (x 2) (x 0):=mid.symm.mem_segment
    have in23:x 1∈segment ℝ (x (3-1)) (x 3):=by change x 1∈segment ℝ (x 2) (x 3);rwa [←close]
    exact n01 (close.trans (join _ in23 (right_mem_segment ℝ (x 0) (x 1))).symm)
  · have in01:x 2∈segment ℝ (x 0) (x 1):=mid.symm.mem_segment
    exact n12 (adj 0 (by decide) _ in01 (right_mem_segment ℝ (x 1) (x 2))).symm
  · have in12:x 0∈segment ℝ (x 1) (x 2):=mid.symm.mem_segment
    exact n01 (adj 0 (by decide) _ (left_mem_segment ℝ (x 0) (x 1)) in12)
/-- Full base case for the exact actual angular polygon predicate and its exact edge union. No
normalization, simple-domain data, nonbacktracking proof, or pre-supplied chart is an extra input. -/
theorem the_literal_registered_three_edge_circuit_is_an_ambient_planar_disk_rim
    (x:ℕ→Plane)(clean:simpleChartDrawing 3 x):FiniteCertifiedStockPolygonEars
    {z:Plane|∃i:ℕ,i<3 ∧ z∈segment ℝ (x i) (x (i+1))}:=by
  let v:Fin 3→Plane:=![x 0,x 1,x 2]
  have independent:AffineIndependent ℝ v:=affineIndependent_iff_not_collinear_set.mpr
    (every_true_three_edge_simple_stock_drawing_has_noncollinear_actual_vertices x clean)
  have top:affineSpan ℝ (range v)=⊤:=independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [OMA.S_mo_395834.Plane,finrank_euclideanSpace_fin])
  let A:AffineBasis (Fin 3) ℝ Plane:=⟨v,independent,top⟩
  have seed:=three_physical_edges_of_every_real_planar_affine_triangle_start_the_complete_ear_induction A
  have close:=clean.2.1
  have trace:{z:Plane|∃i:ℕ,i<3 ∧ z∈segment ℝ (x i) (x (i+1))}=
    segment ℝ (A 0) (A 1)∪segment ℝ (A 1) (A 2)∪segment ℝ (A 0) (A 2):=by
    change _=segment ℝ (x 0) (x 1)∪segment ℝ (x 1) (x 2)∪segment ℝ (x 0) (x 2)
    ext z;constructor
    · rintro ⟨i,hi,mem⟩;interval_cases i
      · exact Or.inl (Or.inl mem)
      · exact Or.inl (Or.inr mem)
      · right;rw [segment_symm,close];exact mem
    · rintro ((h|h)|h)
      · exact ⟨0,by decide,h⟩
      · exact ⟨1,by decide,h⟩
      · refine ⟨2,by decide,?_⟩;change z∈segment ℝ (x 2) (x 3);rw [←close,segment_symm];exact h
  exact trace.symm ▸ seed
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
/-- Subdividing any true stock chord anywhere, including at a collinear polygon vertex, never changes its closed material trace. -/
theorem insertion_of_any_collinear_original_mark_between_its_neighbors_preserves_the_exact_whole_chord
    (a b c:Plane)(between:b∈segment ℝ a c):segment ℝ a c=segment ℝ a b∪segment ℝ b c:=by
  apply Subset.antisymm
  · intro x hx
    by_cases xa:x=a
    · subst x;exact Or.inl (left_mem_segment ℝ a b)
    by_cases xc:x=c
    · subst x;exact Or.inr (right_mem_segment ℝ b c)
    have openMem:=mem_openSegment_of_ne_left_right (Ne.symm xa) (Ne.symm xc) hx
    have line:b∈range (AffineMap.lineMap (k:=ℝ) a c):=by
      rw [segment_eq_image_lineMap] at between;obtain ⟨t,tm,h⟩:=between;exact ⟨_,h⟩
    have r:=openSegment_subset_union a c line openMem
    rcases r with eq|l|r
    · change x=b at eq;subst x;exact Or.inl (right_mem_segment ℝ a b)
    · exact Or.inl (openSegment_subset_segment _ _ _ l)
    · exact Or.inr (openSegment_subset_segment _ _ _ r)
  · exact union_subset ((convex_segment (𝕜:=ℝ) a c).segment_subset (left_mem_segment ℝ a c) between) ((convex_segment (𝕜:=ℝ) a c).segment_subset between (right_mem_segment ℝ a c))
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
/-- An original straight edge leaving a closed bounded convex support crosses its actual frontier,
including when its first point is already on that frontier. -/
theorem one_original_edge_leaving_a_true_convex_ear_support_has_a_physical_frontier_crossing
    (D:Set Plane)(dc:Convex ℝ D)(db:Bornology.IsBounded D)(closed:IsClosed D)(c:Plane)(ci:c∈interior D)
    {x y:Plane}(xm:x∈D)(ym:y∉D):∃z∈segment ℝ x y,z∈frontier D:=by
  by_cases inside:x∈interior D
  · obtain ⟨cont,_,_,inner,bd,_⟩:=true_centered_stock_convex_ear_gauge D dc db c ci
    let f:ℝ→ℝ:=fun t=>stockEarGauge D c (x+t • (y-x))
    have fc:Continuous f:=cont.comp (continuous_const.add (continuous_id.smul continuous_const))
    have f0:f 0<1:=by dsimp [f];simpa using (inner x).mpr inside
    have f1:1≤f 1:=by
      have h:1≤ stockEarGauge D c y:=le_of_not_gt (fun z=>ym (interior_subset ((inner y).mp z)))
      simpa [f,add_comm] using h
    obtain ⟨t,tb,eq⟩:=intermediate_value_Icc (show (0:ℝ)≤1 by norm_num) fc.continuousOn ⟨f0.le,f1⟩
    exact ⟨_,by rw [segment_eq_image'];exact ⟨t,tb,rfl⟩,(bd _).mp eq⟩
  · exact ⟨x,left_mem_segment ℝ x y,subset_closure xm,inside⟩
/-- A straight polygon side intersecting a high cap of a convex triangle either has a sufficiently
high vertex in the triangle or meets the triangle's own actual boundary at least as high.
Crucially its outside vertices need not satisfy any height restriction. -/
theorem no_original_stock_edge_can_cross_the_strict_top_cap_without_a_high_inside_endpoint_or_a_high_boundary_contact
    (D:Set Plane)(dc:Convex ℝ D)(db:Bornology.IsBounded D)(closed:IsClosed D)(c:Plane)(ci:c∈interior D)
    (F:Plane→ᵃ[ℝ]ℝ)(u v x:Plane)(atEdge:x∈segment ℝ u v)(inside:x∈D):
    (∃y:Plane,(y=u ∨ y=v) ∧ y∈D ∧ F x≤ F y) ∨ ∃z∈segment ℝ u v,z∈frontier D ∧ F x≤ F z:=by
  have bounded:Convex ℝ (F ⁻¹' Iic (max (F u) (F v))):=(convex_Iic (𝕜:=ℝ) _).affine_preimage _
  have mx:F x≤ max (F u) (F v):=bounded.segment_subset (le_max_left (F u) (F v)) (le_max_right (F u) (F v)) atEdge
  obtain ⟨y,endpoint,high⟩:∃y:Plane,(y=u ∨ y=v) ∧ F x≤ F y:=by
    rcases le_total (F u) (F v) with a|a
    · exact ⟨v,Or.inr rfl,by rwa [max_eq_right a] at mx⟩
    · exact ⟨u,Or.inl rfl,by rwa [max_eq_left a] at mx⟩
  by_cases yi:y∈D
  · exact Or.inl ⟨y,endpoint,yi,high⟩
  right
  obtain ⟨z,zy,boundary⟩:=one_original_edge_leaving_a_true_convex_ear_support_has_a_physical_frontier_crossing D dc db closed c ci inside yi
  have ye:y∈segment ℝ u v:=by rcases endpoint with rfl|rfl;exact left_mem_segment ℝ _ _;exact right_mem_segment ℝ _ _
  have sup:Convex ℝ (F ⁻¹' Ici (F x)):=(convex_Ici (𝕜:=ℝ) _).affine_preimage _
  exact ⟨z,(convex_segment (𝕜:=ℝ) u v).segment_subset atEdge ye zy,boundary,sup.segment_subset (le_rfl: F x≤ F x) high zy⟩
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
/-- Visibility from the physical apex to the highest remaining polygon vertex in a triangular
cap. No hypothesis is made about the heights of vertices outside that cap. At the two incident
sides of the cap, actual original edges may have their permitted endpoint contacts. -/
theorem an_actual_highest_inside_polygon_vertex_is_visible_from_the_stock_ear_apex_without_crossing_any_other_edge
    {J:Type*}(D:Set Plane)(dc:Convex ℝ D)(db:Bornology.IsBounded D)(closed:IsClosed D)
    (center:Plane)(ci:center∈interior D)(F:Plane→ᵃ[ℝ]ℝ)(b d:Plane)(bmem:b∈D)(dmem:d∈D)
    (strict:F d< F b)(u v:J→Plane)
    (height:∀j y,(y=u j ∨ y=v j) → y∈D → F y≤ F d)
    (noHighContact:∀j z,z∈segment ℝ (u j) (v j) → z∈frontier D → F z≤ F d):
    ∀j,Disjoint (openSegment ℝ b d) (segment ℝ (u j) (v j)):=by
  intro j;apply disjoint_left.mpr;intro x along on
  have inside: x∈D:=dc.segment_subset bmem dmem (openSegment_subset_segment _ _ _ along)
  have taller:F d< F x:=by
    rw [openSegment_eq_image_lineMap] at along
    obtain ⟨t,tb,eq⟩:=along
    rw [←eq,F.apply_lineMap,AffineMap.lineMap_apply_module]
    simp only [smul_eq_mul]
    nlinarith [mul_pos (sub_pos.mpr tb.2) (sub_pos.mpr strict)]
  rcases no_original_stock_edge_can_cross_the_strict_top_cap_without_a_high_inside_endpoint_or_a_high_boundary_contact D dc db closed center ci F (u j) (v j) x on inside with ⟨y,e,ym,ge⟩|⟨z,ze,zb,ge⟩
  · exact taller.not_ge (ge.trans (height j y e ym))
  · exact taller.not_ge (ge.trans (noHighContact j z ze zb))
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
theorem physical_triangle_frontier_is_exactly_its_three_closed_stock_edges (A:AffineBasis (Fin 3) ℝ Plane):
    frontier (convexHull ℝ (range A))=segment ℝ (A 0) (A 1)∪segment ℝ (A 1) (A 2)∪segment ℝ (A 0) (A 2):=by
  let D:=convexHull ℝ (range A)
  have cp:IsCompact D:=(finite_range A).isCompact_convexHull ℝ
  have edge(i j k:Fin 3)(ki:k≠i)(kj:k≠j):segment ℝ (A i) (A j)⊆frontier D:=by
    intro x h
    have d:x∈D:=(convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (mem_range_self i)) (subset_convexHull ℝ _ (mem_range_self j)) h
    have cv:Convex ℝ ((A.coord k) ⁻¹' ({0}:Set ℝ)):=(convex_singleton (𝕜:=ℝ) (0:ℝ)).affine_preimage _
    have z:A.coord k x=0:=cv.segment_subset (A.coord_apply_ne ki) (A.coord_apply_ne kj) h
    exact ⟨subset_closure d,fun hi=>by change x∈interior (convexHull ℝ (range A)) at hi;rw [A.interior_convexHull] at hi;exact (hi k).ne' z⟩
  have boundary:frontier D=segment ℝ (A 0) (A 1)∪segment ℝ (A 1) (A 2)∪segment ℝ (A 0) (A 2):=by
    apply Subset.antisymm
    · intro x hx
      have inside:x∈D:=cp.isClosed.closure_eq ▸ hx.1
      have nonneg:∀i,0≤ A.coord i x:=by change x∈convexHull ℝ (range A) at inside;rwa [A.convexHull_eq_nonneg_coord] at inside
      have neg:¬∀i,0<A.coord i x:=by intro H;exact hx.2 (by change x∈interior (convexHull ℝ (range A));rwa [A.interior_convexHull])
      push_neg at neg
      obtain ⟨i,iz⟩:=neg;have zero:A.coord i x=0:=le_antisymm iz (nonneg i)
      have total:=A.sum_coord_apply_eq_one x
      have place:=A.linear_combination_coord_eq_self x
      simp only [Fin.sum_univ_three] at total place
      fin_cases i
      · change A.coord 0 x=0 at zero;left;right;exact ⟨_,_,nonneg 1,nonneg 2,by linarith,by simpa [zero] using place⟩
      · change A.coord 1 x=0 at zero;right;exact ⟨_,_,nonneg 0,nonneg 2,by linarith,by simpa [zero] using place⟩
      · change A.coord 2 x=0 at zero;left;left;exact ⟨_,_,nonneg 0,nonneg 1,by linarith,by simpa [zero] using place⟩
    · exact union_subset (union_subset (edge 0 1 2 (by decide) (by decide)) (edge 1 2 0 (by decide) (by decide))) (edge 0 2 1 (by decide) (by decide))

  exact boundary
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
/-- At every point strictly between the two base marks, the original triangle locally
occupies exactly the positive half-plane. In particular any straight segment leaving that
point toward an endpoint of positive altitude enters the actual open triangle. -/
theorem an_original_edge_leaving_an_open_ear_base_toward_positive_altitude_meets_its_actual_interior
    (A:AffineBasis (Fin 3) ℝ Plane){z y:Plane}(hz:z∈openSegment ℝ (A 0) (A 2))
    (hy:0<A.coord 1 y):∃w∈segment ℝ z y,w∈interior (convexHull ℝ (range A)):=by
  obtain ⟨r,s,rp,sp,rs,place⟩:=hz
  have coord(i:Fin 3):A.coord i z=r*A.coord i (A 0)+s*A.coord i (A 2):=by
    obtain ⟨t,tb,zz⟩:z∈AffineMap.lineMap (A 0) (A 2) '' Ioo (0:ℝ) 1:=by
      refine ⟨s,⟨sp,by linarith⟩,?_⟩
      rw [AffineMap.lineMap_apply_module,show 1-s=r by linarith];exact place
    have eq:AffineMap.lineMap (A 0) (A 2) s=z:=by
      rw [AffineMap.lineMap_apply_module,show 1-s=r by linarith];exact place
    rw [←eq,(A.coord i).apply_lineMap,AffineMap.lineMap_apply_module]
    simp only [smul_eq_mul];rw [show 1-s=r by linarith]
  have z0:0<A.coord 0 z:=by simpa [AffineBasis.coord_apply] using (show 0<A.coord 0 z by rw [coord];simpa [AffineBasis.coord_apply] using rp)
  have z2:0<A.coord 2 z:=by simpa [AffineBasis.coord_apply] using (show 0<A.coord 2 z by rw [coord];simpa [AffineBasis.coord_apply] using sp)
  have z1:A.coord 1 z=0:=by simpa [AffineBasis.coord_apply] using coord 1
  let k (i:Fin 3)(t:ℝ):ℝ:=(1-t)*A.coord i z+t*A.coord i y
  have hpos(i:Fin 3)(hh:0<A.coord i z):∀ᶠ t:ℝ in nhds 0,0<k i t:=by
    have hc:Continuous (k i):=by dsimp [k];fun_prop
    apply hc.continuousAt.eventually (lt_mem_nhds (show 0<k i 0 by simpa [k] using hh))
  have g0:=hpos 0 z0;have g2:=hpos 2 z2
  have a0:∀ᶠ t:ℝ in nhdsWithin 0 (Ioi 0),0<k 0 t:=g0.filter_mono nhdsWithin_le_nhds
  have a2:∀ᶠ t:ℝ in nhdsWithin 0 (Ioi 0),0<k 2 t:=g2.filter_mono nhdsWithin_le_nhds
  have one:∀ᶠ t:ℝ in nhdsWithin 0 (Ioi 0),t<1:=(gt_mem_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds
  have pos:∀ᶠ t:ℝ in nhdsWithin 0 (Ioi 0),0<t:=self_mem_nhdsWithin
  obtain ⟨t,xt,x1,h0,h2⟩:∃t:ℝ,0<t∧t<1∧0<k 0 t∧0<k 2 t:=(pos.and (one.and (a0.and a2))).exists
  let w:=AffineMap.lineMap z y t
  refine ⟨w,openSegment_subset_segment _ _ _ (lineMap_mem_openSegment ℝ z y ⟨xt,x1⟩),?_⟩
  rw [A.interior_convexHull]
  have atw(i:Fin 3):A.coord i w=k i t:=by dsimp only [w,k];rw [(A.coord i).apply_lineMap,AffineMap.lineMap_apply_module];rfl
  intro i;rw [atw i];fin_cases i
  · exact h0
  · dsimp [k];rw [z1];simpa using mul_pos xt hy
  · exact h2
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
/-- Barycentric reconstruction holds along the whole (unbounded) supporting line, not merely
on the segment between its two marked vertices. -/
theorem every_point_at_zero_physical_triangle_altitude_has_its_exact_original_line_parameter
    (A:AffineBasis (Fin 3) ℝ Plane){x:Plane}(zero:A.coord 1 x=0):
    AffineMap.lineMap (A 0) (A 2) (A.coord 2 x)=x:=by
  have total:=A.sum_coord_apply_eq_one x
  have place:=A.linear_combination_coord_eq_self x
  simp only [Fin.sum_univ_three,zero,zero_smul,add_zero,zero_add] at total place
  rw [AffineMap.lineMap_apply_module,show 1-A.coord 2 x=A.coord 0 x by linarith]
  exact place
/-- Genuine noncrossing polygon edges can never touch an open ear base without entering the
triangle, having a true endpoint in the open base, or covering the *entire* old base. This last
possibility is ruled out by the two actual corner marks of any simple cycle of length ≥4. -/
theorem any_original_edge_touching_the_open_underside_of_an_empty_true_ear_must_cover_both_its_marks
    (A:AffineBasis (Fin 3) ℝ Plane){u v z:Plane}(base:z∈openSegment ℝ (A 0) (A 2))
    (cross:z∈segment ℝ u v)
    (ends:∀y,y=u ∨ y=v → y∉openSegment ℝ (A 0) (A 2))
    (clear:Disjoint (interior (convexHull ℝ (range A))) (segment ℝ u v)):
    A 0∈segment ℝ u v ∧ A 2∈segment ℝ u v:=by
  let L:=AffineMap.lineMap (k:=ℝ) (A 0) (A 2)
  have hc(i:Fin 3):A.coord i z=0 ∨ i≠1:=by
    by_cases h:i=1
    · subst i;left
      have cv:Convex ℝ ((A.coord 1) ⁻¹' ({0}:Set ℝ)):=(convex_singleton (𝕜:=ℝ) (0:ℝ)).affine_preimage _
      exact cv.segment_subset (A.coord_apply_ne (by decide):A.coord 1 (A 0)=0) (A.coord_apply_ne (by decide):A.coord 1 (A 2)=0) (openSegment_subset_segment _ _ _ base)
    · exact Or.inr h
  have zb:A.coord 1 z=0:=(hc 1).resolve_right (fun k=>k rfl)
  have high(y:Plane)(own:y=u ∨ y=v):A.coord 1 y≤0:=by
    by_contra! h
    obtain ⟨w,zw,iw⟩:=an_original_edge_leaving_an_open_ear_base_toward_positive_altitude_meets_its_actual_interior A base h
    have ys:y∈segment ℝ u v:=by rcases own with rfl|rfl;exact left_mem_segment ℝ _ _;exact right_mem_segment ℝ _ _
    exact disjoint_left.mp clear iw ((convex_segment (𝕜:=ℝ) u v).segment_subset cross ys zw)
  have iu:z∈openSegment ℝ u v:=mem_openSegment_of_ne_left_right (fun e=>ends _ (Or.inl rfl) (e.symm ▸ base)) (fun e=>ends _ (Or.inr rfl) (e.symm ▸ base)) cross
  rw [openSegment_eq_image_lineMap] at iu
  obtain ⟨t,tb,zeq⟩:=iu
  have al:=congrArg (A.coord 1) zeq
  rw [(A.coord 1).apply_lineMap,AffineMap.lineMap_apply_module,zb] at al
  simp only [smul_eq_mul] at al
  have ut:=high u (Or.inl rfl);have vt:=high v (Or.inr rfl)
  have uz:A.coord 1 u=0:=by
    by_contra n;have neg:=lt_of_le_of_ne ut n
    have a1:=mul_neg_of_pos_of_neg (sub_pos.mpr tb.2) neg;have a2:=mul_nonpos_of_nonneg_of_nonpos tb.1.le vt;linarith
  have vz:A.coord 1 v=0:=by
    rw [uz,mul_zero,zero_add] at al;exact (mul_eq_zero.mp al).resolve_left tb.1.ne'
  have uu:=every_point_at_zero_physical_triangle_altitude_has_its_exact_original_line_parameter A uz
  have vv:=every_point_at_zero_physical_triangle_altitude_has_its_exact_original_line_parameter A vz
  have xinterval(y:Plane)(own:y=u ∨ y=v)(yz:A.coord 1 y=0):A.coord 2 y≤0 ∨ 1≤ A.coord 2 y:=by
    by_contra! h;apply ends y own
    rw [openSegment_eq_image_lineMap]
    exact ⟨_,h,every_point_at_zero_physical_triangle_altitude_has_its_exact_original_line_parameter A yz⟩
  have zc:A.coord 2 z∈Ioo (0:ℝ) 1:=by
    rw [openSegment_eq_image_lineMap] at base
    obtain ⟨k,kb,eq⟩:=base
    rw [←eq,(A.coord 2).apply_lineMap,AffineMap.lineMap_apply_module]
    simpa [AffineBasis.coord_apply] using kb
  have inRange:A.coord 2 z∈segment ℝ (A.coord 2 u) (A.coord 2 v):=by
    rw [←image_segment ℝ (A.coord 2)];exact ⟨z,cross,rfl⟩
  rw [segment_eq_uIcc] at inRange
  have attr := xinterval u (Or.inl rfl) uz
  have attv := xinterval v (Or.inr rfl) vz
  have edge0:(0:ℝ)∈uIcc (A.coord 2 u) (A.coord 2 v) ∧ (1:ℝ)∈uIcc (A.coord 2 u) (A.coord 2 v):=by
    rcases attr with ua|ua <;> rcases attv with va|va
    · exact False.elim (zc.1.not_ge (inRange.2.trans (max_le ua va)))
    · exact ⟨mem_uIcc_of_le ua ((by norm_num: (0:ℝ)≤1).trans va),mem_uIcc_of_le (ua.trans (by norm_num)) va⟩
    · exact ⟨mem_uIcc_of_ge va ((by norm_num: (0:ℝ)≤1).trans ua),mem_uIcc_of_ge (va.trans (by norm_num)) ua⟩
    · exact False.elim (zc.2.not_ge ((le_min ua va).trans inRange.1))
  have map0:=image_segment ℝ L (A.coord 2 u) (A.coord 2 v)
  change L (A.coord 2 u)=u at uu
  change L (A.coord 2 v)=v at vv
  rw [uu,vv,segment_eq_uIcc] at map0
  constructor
  · rw [←map0];exact ⟨0,edge0.1,by simp [L]⟩
  · rw [←map0];exact ⟨1,edge0.2,by simp [L]⟩
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
/-- All side-contact and ownership hypotheses for ear testing follow from the *original*
finite drawing predicate, with no reindexing hypothesis at the closing seam. -/
theorem real_remaining_edges_of_any_registered_simple_rim_admit_only_their_adjacent_corners_as_contacts
    {n:ℕ}(x:ℕ→Plane)(N:4≤n)(clean:simpleChartDrawing n x)(k:ℕ)(start:2≤k)(last:k<n):
    (∀z∈segment ℝ (x k) (x (k+1)),z∈segment ℝ (x 0) (x 1) → z=x 0 ∧ k+1=n) ∧
    (∀z∈segment ℝ (x k) (x (k+1)),z∈segment ℝ (x 1) (x 2) → z=x 2 ∧ k=2) ∧
    ¬(x 0∈segment ℝ (x k) (x (k+1)) ∧ x 2∈segment ℝ (x k) (x (k+1))):=by
  obtain ⟨_,cl,di,dis,adj,seam⟩:=clean
  have side0(z:Plane)(on:z∈segment ℝ (x k) (x (k+1)))(left:z∈segment ℝ (x 0) (x 1)):
      z=x 0 ∧ k+1=n:=by
    by_cases ek:k+1=n
    · have h:=seam z (by rwa [show n-1=k by omega,show n=k+1 by omega]) left
      exact ⟨h.trans cl.symm,ek⟩
    · exact False.elim (disjoint_left.mp (dis 0 k (by omega) (by omega) last) left on)
  have side2(z:Plane)(on:z∈segment ℝ (x k) (x (k+1)))(right:z∈segment ℝ (x 1) (x 2)):
      z=x 2 ∧ k=2:=by
    by_cases ek:k=2
    · subst k
      exact ⟨adj 1 (by omega) z right on,rfl⟩
    · exact False.elim (disjoint_left.mp (dis 1 k (by omega) (by omega) last) right on)
  refine ⟨side0,side2,?_⟩
  rintro ⟨p,q⟩
  have l:=(side0 _ p (left_mem_segment ℝ _ _)).2
  have r:=(side2 _ q (right_mem_segment ℝ _ _)).2
  omega
/-- The singular “owner” of a base mark is a literal endpoint of the remaining material
edge, including the final-to-initial seam. -/
theorem if_a_real_remaining_edge_of_a_registered_simple_stock_polygon_meets_its_ear_base_marks_they_are_actual_endpoints
    {n:ℕ}(x:ℕ→Plane)(N:4≤n)(clean:simpleChartDrawing n x)(k:ℕ)(start:2≤k)(last:k<n):
    (x 0∈segment ℝ (x k) (x (k+1)) → x (k+1)=x 0 ∧ x k≠x 0) ∧
    (x 2∈segment ℝ (x k) (x (k+1)) → x k=x 2 ∧ x (k+1)≠x 2):=by
  obtain ⟨a,b,_⟩:=real_remaining_edges_of_any_registered_simple_rim_admit_only_their_adjacent_corners_as_contacts x N clean k start last
  obtain ⟨_,cl,di,_,_,_⟩:=clean
  constructor
  · intro hm
    have e:=(a _ hm (left_mem_segment ℝ _ _)).2
    exact ⟨e ▸ cl.symm,Ne.symm (di 0 k (by omega) last)⟩
  · intro hm
    have e:=(b _ hm (right_mem_segment ℝ _ _)).2
    subst k
    exact ⟨rfl,Ne.symm (di 2 3 (by decide) (by omega))⟩
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
/-- If the closed ear triangle contains no extra original vertices, every remaining original
edge is disjoint from the entire closed triangle except possibly at one of its original
marks. Its infinitely many interior + base points need no separate testing. -/
theorem one_finite_vertex_test_for_a_real_simple_stock_ear_implies_separation_of_its_whole_closed_triangle
    (A:AffineBasis (Fin 3) ℝ Plane){u v:Plane}
    (ends:∀y,y=u ∨ y=v → y∈convexHull ℝ (range A) → y=A 0 ∨ y=A 2)
    (sides:∀x∈segment ℝ u v,(x∈segment ℝ (A 0) (A 1) ∨ x∈segment ℝ (A 1) (A 2)) → x=A 0 ∨ x=A 2)
    (notBoth:¬(A 0∈segment ℝ u v ∧ A 2∈segment ℝ u v)):
    ∀z∈segment ℝ u v,z∈convexHull ℝ (range A) → z=A 0 ∨ z=A 2:=by
  let D:=convexHull ℝ (range A)
  have cp:IsCompact D:=(finite_range A).isCompact_convexHull ℝ
  have coeff(x:Plane)(xm:x∈D):∀i,0≤ A.coord i x:=by change x∈convexHull ℝ (range A) at xm;rwa [A.convexHull_eq_nonneg_coord] at xm
  have pz:A.coord 1 (A 0)=0:=A.coord_apply_ne (by decide)
  have qz:A.coord 1 (A 2)=0:=A.coord_apply_ne (by decide)
  have baseZero(x:Plane)(on:x∈segment ℝ (A 0) (A 2)):A.coord 1 x=0:=by
    have cv:Convex ℝ ((A.coord 1) ⁻¹' ({0}:Set ℝ)):=(convex_singleton (𝕜:=ℝ) (0:ℝ)).affine_preimage _
    exact cv.segment_subset pz qz on
  have noPos(x:Plane)(on:x∈segment ℝ u v)(xd:x∈D):A.coord 1 x=0:=by
    obtain (⟨y,e,ym,ge⟩|⟨z,ze,zb,ge⟩):=no_original_stock_edge_can_cross_the_strict_top_cap_without_a_high_inside_endpoint_or_a_high_boundary_contact D (convex_convexHull ℝ _) cp.isBounded cp.isClosed _ A.centroid_mem_interior_convexHull (A.coord 1) u v x on xd
    · rcases ends y e ym with rfl|rfl
      · rw [pz] at ge;exact le_antisymm ge (coeff x xd 1)
      · rw [qz] at ge;exact le_antisymm ge (coeff x xd 1)
    · have h:A.coord 1 z=0:=by
        change z∈frontier (convexHull ℝ (range A)) at zb
        rw [physical_triangle_frontier_is_exactly_its_three_closed_stock_edges] at zb
        rcases zb with side|base
        · rcases sides z ze side with rfl|rfl;exact pz;exact qz
        · exact baseZero z base
      rw [h] at ge;exact le_antisymm ge (coeff x xd 1)
  have clear:Disjoint (interior D) (segment ℝ u v):=by
    apply disjoint_left.mpr;intro x xi xs
    have h:=noPos x xs (interior_subset xi)
    change x∈interior (convexHull ℝ (range A)) at xi
    rw [A.interior_convexHull] at xi
    exact (xi 1).ne' h
  have ebase(y:Plane)(e:y=u ∨ y=v):y∉openSegment ℝ (A 0) (A 2):=by
    intro on
    have d:= (convex_convexHull ℝ (range A)).segment_subset (subset_convexHull ℝ _ (mem_range_self 0)) (subset_convexHull ℝ _ (mem_range_self 2)) (openSegment_subset_segment _ _ _ on)
    have ne:A 0≠A 2:=A.ind.injective.ne (by decide)
    rcases ends y e d with rfl|rfl
    · exact ne ((left_mem_openSegment_iff (𝕜:=ℝ)).mp on)
    · exact ne ((right_mem_openSegment_iff (𝕜:=ℝ)).mp on)
  intro z on d
  by_contra! h
  have zero:=noPos z on d
  have reconstruct:=every_point_at_zero_physical_triangle_altitude_has_its_exact_original_line_parameter A zero
  have total:=A.sum_coord_apply_eq_one z
  simp only [Fin.sum_univ_three,zero,add_zero] at total
  have cc:=coeff z d
  have t0:0<A.coord 2 z:=by
    apply lt_of_le_of_ne (cc 2);intro eq;rw [←eq,AffineMap.lineMap_apply_zero] at reconstruct;exact h.1 reconstruct.symm
  have t1:A.coord 2 z<1:=by
    apply lt_of_le_of_ne (by linarith [cc 0]);intro eq;rw [eq,AffineMap.lineMap_apply_one] at reconstruct;exact h.2 reconstruct.symm
  exact notBoth (any_original_edge_touching_the_open_underside_of_an_empty_true_ear_must_cover_both_its_marks A (by rw [openSegment_eq_image_lineMap];exact ⟨_,⟨t0,t1⟩,reconstruct⟩) on ebase clear)
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
/-- If the closed triangle of three consecutive material marks is not vertex-empty, the
true subchain (indices 3,…,n−1) supplies an actual non-neighbor, NOT merely an arbitrary
maximum that might tie with one of the chord's own endpoints. The entire open chord is
disjoint from every remaining original edge, even if every candidate lies flat on the base. -/
theorem a_nonempty_actual_stock_ear_triangle_selects_an_actual_non_neighboring_visible_mark
    {n:ℕ}(x:ℕ→Plane)(N:4≤n)(clean:simpleChartDrawing n x)(A:AffineBasis (Fin 3) ℝ Plane)
    (a0:A 0=x 0)(a1:A 1=x 1)(a2:A 2=x 2)
    (existsInside:∃k:ℕ,3≤k ∧ k<n ∧ x k∈convexHull ℝ (range A)):
    ∃k:ℕ,3≤k ∧ k<n ∧ x k∈convexHull ℝ (range A) ∧
      ∀j:ℕ,2≤j → j<n → Disjoint (openSegment ℝ (x 1) (x k)) (segment ℝ (x j) (x (j+1))):=by
  classical
  let D:=convexHull ℝ (range A)
  let S:Finset ℕ:=(Finset.Ico 3 n).filter (fun k=>x k∈D)
  have st(k:ℕ):k∈S ↔ 3≤k ∧ k<n ∧ x k∈D:=by
    simp only [S,Finset.mem_filter,Finset.mem_Ico];tauto
  obtain ⟨k,ks⟩:=existsInside
  obtain ⟨k,kin,maximum⟩:=Finset.exists_max_image S (fun k=>A.coord 1 (x k)) ⟨k,(st k).mpr ks⟩
  obtain ⟨k3,kn,kd⟩:=(st k).mp kin
  have coeff(y:Plane)(inD:y∈D):∀i,0≤ A.coord i y:=by change y∈convexHull ℝ (range A) at inD;rwa [A.convexHull_eq_nonneg_coord] at inD
  have high(h:ℕ)(start:2≤h)(end':h≤n)(inside:x h∈D):A.coord 1 (x h)≤ A.coord 1 (x k):=by
    by_cases at2:h=2
    · subst h;rw [←a2,A.coord_apply_ne (by decide : (1:Fin 3)≠2)];exact coeff _ kd 1
    by_cases atn:h=n
    · subst h;rw [←clean.2.1,←a0,A.coord_apply_ne (by decide : (1:Fin 3)≠0)];exact coeff _ kd 1
    exact maximum h ((st h).mpr ⟨by omega,by omega,inside⟩)
  have lower:A.coord 1 (x k)<A.coord 1 (A 1):=by
    rw [A.coord_apply_eq];by_contra! h
    have total:=A.sum_coord_apply_eq_one (x k);have place:=A.linear_combination_coord_eq_self (x k)
    simp only [Fin.sum_univ_three] at total place
    have u0:A.coord 0 (x k)=0:=by linarith [coeff _ kd 0,coeff _ kd 2]
    have w0:A.coord 2 (x k)=0:=by linarith [coeff _ kd 0,coeff _ kd 2]
    have v1:A.coord 1 (x k)=1:=by linarith
    have eq:A 1=x k:=by simpa [u0,w0,v1] using place
    exact clean.2.2.1 1 k (by omega) kn (a1.symm.trans eq)
  refine ⟨k,k3,kn,kd,?_⟩
  intro j j2 jn
  obtain ⟨left,right,nb⟩:=real_remaining_edges_of_any_registered_simple_rim_admit_only_their_adjacent_corners_as_contacts x N clean j j2 jn
  have cp:IsCompact D:=(finite_range A).isCompact_convexHull ℝ
  rw [←a1]
  apply an_actual_highest_inside_polygon_vertex_is_visible_from_the_stock_ear_apex_without_crossing_any_other_edge (J:=Unit) D (convex_convexHull ℝ _) cp.isBounded cp.isClosed _ A.centroid_mem_interior_convexHull (A.coord 1) (A 1) (x k) (subset_convexHull ℝ _ (mem_range_self 1)) kd lower (fun _=>x j) (fun _=>x (j+1)) _ _ ()
  · intro _ y eq inside;rcases eq with rfl|rfl;exact high j j2 jn.le inside;exact high (j+1) (by omega) (by omega) inside
  · intro _ z on zb
    change z∈frontier (convexHull ℝ (range A)) at zb
    rw [physical_triangle_frontier_is_exactly_its_three_closed_stock_edges] at zb
    have eq:A.coord 1 z=0:=by
      rcases zb with (l|r)|base
      · rw [a0,a1] at l;rw [(left _ on l).1,←a0,A.coord_apply_ne (by decide : (1:Fin 3)≠0)]
      · rw [a1,a2] at r;rw [(right _ on r).1,←a2,A.coord_apply_ne (by decide : (1:Fin 3)≠2)]
      · have cv:Convex ℝ ((A.coord 1) ⁻¹' ({0}:Set ℝ)):=(convex_singleton (𝕜:=ℝ) (0:ℝ)).affine_preimage _
        exact cv.segment_subset (A.coord_apply_ne (by decide):A.coord 1 (A 0)=0) (A.coord_apply_ne (by decide):A.coord 1 (A 2)=0) base
    rw [eq];exact coeff _ kd 1
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
/-- Deleting the middle of the first three original marks, all subsequent vertices keep
their genuine order. There is no cyclic relabeling or perturbation of a held stock point. -/
def deleteFirstStockEarTip (x:ℕ→Plane)(i:ℕ):Plane:=if i=0 then x 0 else x (i+1)
theorem replacing_two_sides_by_a_genuinely_clear_chord_makes_a_smaller_registered_simple_drawing
    {n:ℕ}(x:ℕ→Plane)(N:4≤n)(clean:simpleChartDrawing n x)
    (clear:∀k:ℕ,2≤k → k<n → ∀z∈segment ℝ (x k) (x (k+1)),z∈segment ℝ (x 0) (x 2) →
      (z=x 0 ∧ k+1=n) ∨ (z=x 2 ∧ k=2)):
    simpleChartDrawing (n-1) (deleteFirstStockEarTip x):=by
  obtain ⟨_,cl,d,ds,adj,seam⟩:=clean
  have pos(i:ℕ)(nz:i≠0):deleteFirstStockEarTip x i=x (i+1):=if_neg nz
  have zero:deleteFirstStockEarTip x 0=x 0:=if_pos rfl
  have endV:deleteFirstStockEarTip x (n-1)=x n:=by rw [pos _ (by omega),show n-1+1=n by omega]
  have one:deleteFirstStockEarTip x 1=x 2:=rfl
  refine ⟨by omega,zero.trans (cl.trans endV.symm),?_,?_,?_,?_⟩
  · intro i j ij jn;rw [pos j (by omega)]
    by_cases h:i=0
    · subst i;rw [zero];exact d 0 (j+1) (by omega) (by omega)
    · rw [pos i h];exact d (i+1) (j+1) (by omega) (by omega)
  · intro i j sep away bound
    rw [pos j (by omega),pos (j+1) (by omega),pos (i+1) (by omega)]
    by_cases h:i=0
    · subst i;rw [zero]
      apply disjoint_left.mpr;intro z chord old
      rcases clear (j+1) (by omega) (by omega) z old chord with e|e <;> omega
    · rw [pos i h];exact ds (i+1) (j+1) (by omega) (by omega) (by omega)
  · intro i bound z first second
    by_cases h:i=0
    · subst i
      change z∈segment ℝ (x 0) (x 2) at first
      change z∈segment ℝ (x 2) (x 3) at second
      rcases clear 2 (by decide) (by omega) z second first with a|b
      · omega
      · exact b.1
    · rw [pos i h,pos (i+1) (by omega)] at first
      rw [pos (i+1) (by omega),pos (i+2) (by omega)] at second
      rw [pos (i+1) (by omega)]
      exact adj (i+1) (by omega) z first second
  · intro z old chord
    rw [pos (n-1-1) (by omega),endV,show n-1-1+1=n-1 by omega] at old
    rw [zero,one] at chord
    have old':z∈segment ℝ (x (n-1)) (x (n-1+1)):=by simpa only [show n-1+1=n by omega] using old
    rcases clear (n-1) (by omega) (by omega) z old' chord with a|b
    · exact a.1.trans (cl.trans endV.symm)
    · omega
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
/-- On the true registered simple drawing, the empty-ear certificate consists of only the
n−3 additional physical *vertices*. Nonadjacent-edge separation and all adjacent endpoint
contacts of the full triangle follow, including when unrelated edges prolong its base line. -/
theorem every_vertex_empty_triangle_of_the_literal_registered_simple_stock_polygon_has_a_valid_full_ear_certificate
    {n:ℕ}(x:ℕ→Plane)(N:4≤n)(clean:simpleChartDrawing n x)(A:AffineBasis (Fin 3) ℝ Plane)
    (a0:A 0=x 0)(a1:A 1=x 1)(a2:A 2=x 2)
    (empty:∀k:ℕ,3≤k → k<n → x k∉convexHull ℝ (range A)):
    ∀k:ℕ,2≤k → k<n → Disjoint (stockEarTriangle (x 0) (x 2) (x 1)) (segment ℝ (x k) (x (k+1))) ∨
      stockOutsideEdgeTouchesOnlyTheMarkedEarEnd (x 0) (x 2) (x 1) (x k) (x (k+1)) ∨
      stockOutsideEdgeTouchesOnlyTheMarkedEarEnd (x 2) (x 0) (x 1) (x k) (x (k+1)):=by
  intro k start last
  have asSet:range A=({x 0,x 2,x 1}:Set Plane):=by
    ext z;constructor
    · rintro ⟨i,rfl⟩;fin_cases i <;> simp [a0,a1,a2]
    · rintro (eq|eq|eq)
      · exact ⟨0,a0.trans eq.symm⟩
      · exact ⟨2,a2.trans eq.symm⟩
      · exact ⟨1,a1.trans eq.symm⟩
  have D:stockEarTriangle (x 0) (x 2) (x 1)=convexHull ℝ (range A):=by rw [asSet];rfl
  have D':stockEarTriangle (x 2) (x 0) (x 1)=convexHull ℝ (range A):=by rw [←D];unfold stockEarTriangle;congr 1;ext;simp [or_left_comm]
  obtain ⟨l,r,notboth⟩:=real_remaining_edges_of_any_registered_simple_rim_admit_only_their_adjacent_corners_as_contacts x N clean k start last
  obtain ⟨lown,rown⟩:=if_a_real_remaining_edge_of_a_registered_simple_stock_polygon_meets_its_ear_base_marks_they_are_actual_endpoints x N clean k start last
  have endok(k':ℕ)(start':2≤k')(last':k'≤n)(ins:x k'∈convexHull ℝ (range A)):x k'=A 0 ∨ x k'=A 2:=by
    by_cases h:k'=2
    · exact Or.inr (h ▸ a2.symm)
    by_cases h2:k'=n
    · exact Or.inl (h2 ▸ clean.2.1.symm.trans a0.symm)
    exact False.elim (empty k' (by omega) (by omega) ins)
  have noExtra:=one_finite_vertex_test_for_a_real_simple_stock_ear_implies_separation_of_its_whole_closed_triangle A (u:=x k) (v:=x (k+1))
    (fun y e ins=>by rcases e with rfl|rfl;exact endok k start last.le ins;exact endok (k+1) (by omega) (by omega) ins)
    (by intro z on ed;rw [a0,a1,a2] at ed;rw [a0,a2];rcases ed with le|ri;exact Or.inl (l z on le).1;exact Or.inr (r z on ri).1)
    (by simpa only [a0,a2] using notboth)
  rw [a0,a2] at noExtra
  by_cases p:x 0∈segment ℝ (x k) (x (k+1))
  · have c:=lown p
    refine Or.inr (Or.inl ⟨x k,c.2,Or.inr ⟨c.1,rfl⟩,?_⟩)
    intro z on dz
    rw [D] at dz
    have old:z∈segment ℝ (x k) (x (k+1)):=by rwa [c.1,segment_symm]
    rcases noExtra z old dz with ok|eq
    · exact ok
    · exact False.elim (notboth ⟨p,eq ▸ old⟩)
  by_cases q:x 2∈segment ℝ (x k) (x (k+1))
  · have c:=rown q
    refine Or.inr (Or.inr ⟨x (k+1),c.2,Or.inl ⟨c.1,rfl⟩,?_⟩)
    intro z on dz;rw [D'] at dz
    have old:z∈segment ℝ (x k) (x (k+1)):=by rwa [c.1]
    rcases noExtra z old dz with eq|ok
    · exact False.elim (p (eq ▸ old))
    · exact ok
  · left;apply disjoint_left.mpr;intro z mem on;rw [D] at mem
    rcases noExtra z on mem with eq|eq;exact p (eq ▸ on);exact q (eq ▸ on)
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
def stockPolygonTrace (n:ℕ)(x:ℕ→Plane):Set Plane:={z|∃k:ℕ,k<n ∧ z∈segment ℝ (x k) (x (k+1))}
theorem a_vertex_empty_actual_stock_ear_lifts_the_whole_ambient_disk_chart_of_the_shorter_marked_rim
    {n:ℕ}(x:ℕ→Plane)(N:4≤n)(clean:simpleChartDrawing n x)(A:AffineBasis (Fin 3) ℝ Plane)
    (a0:A 0=x 0)(a1:A 1=x 1)(a2:A 2=x 2)
    (empty:∀k:ℕ,3≤k → k<n → x k∉convexHull ℝ (range A))
    (prior:FiniteCertifiedStockPolygonEars (stockPolygonTrace (n-1) (deleteFirstStockEarTip x))):
    FiniteCertifiedStockPolygonEars (stockPolygonTrace n x):=by
  let u:Fin (n-2)→Plane:=fun j=>x (j.val+2)
  let v:Fin (n-2)→Plane:=fun j=>x (j.val+2+1)
  let E:=⋃j,segment ℝ (u j) (v j)
  have tail(z:Plane):z∈E ↔ ∃k:ℕ,2≤k ∧ k<n ∧ z∈segment ℝ (x k) (x (k+1)):=by
    simp only [E,mem_iUnion];constructor
    · rintro ⟨j,on⟩;exact ⟨j.val+2,by omega,by omega,on⟩
    · rintro ⟨k,ks,kn,on⟩
      refine ⟨⟨k-2,by omega⟩,?_⟩
      dsimp [u,v];rwa [show k-2+2=k by omega]
  have smaller:stockPolygonTrace (n-1) (deleteFirstStockEarTip x)=E∪segment ℝ (x 0) (x 2):=by
    ext z;constructor
    · rintro ⟨k,kn,on⟩
      by_cases h:k=0
      · subst k;exact Or.inr on
      · left;apply (tail z).mpr;exact ⟨k+1,by omega,by omega,by simpa [deleteFirstStockEarTip,h] using on⟩
    · rintro (rest|chord)
      · obtain ⟨k,ks,kn,on⟩:=(tail z).mp rest
        refine ⟨k-1,by omega,?_⟩
        simpa [deleteFirstStockEarTip,show k-1≠0 by omega,show k-1+1=k by omega,show k≠0 by omega] using on
      · exact ⟨0,by omega,chord⟩
  have bigger:stockPolygonTrace n x=E∪segment ℝ (x 1) (x 0)∪segment ℝ (x 1) (x 2):=by
    rw [segment_symm ℝ (x 1) (x 0)]
    ext z;constructor
    · rintro ⟨k,kn,on⟩
      rcases k with _|k
      · exact Or.inl (Or.inr on)
      rcases k with _|k
      · exact Or.inr on
      exact Or.inl (Or.inl ((tail z).mpr ⟨k+2,by omega,kn,on⟩))
    · rintro ((rest|edge)|edge)
      · obtain ⟨k,_,kn,on⟩:=(tail z).mp rest;exact ⟨k,kn,on⟩
      · exact ⟨0,by omega,edge⟩
      · exact ⟨1,by omega,edge⟩
  have opposite(i j k:Fin 3)(ij:i≠j)(ik:i≠k):A i∉segment ℝ (A j) (A k):=by
    intro on
    have cv:Convex ℝ ((A.coord i) ⁻¹' ({0}:Set ℝ)):=(convex_singleton (𝕜:=ℝ) (0:ℝ)).affine_preimage _
    have h:A.coord i (A i)=0:=cv.segment_subset (A.coord_apply_ne ij) (A.coord_apply_ne ik) on
    rw [A.coord_apply_eq] at h;norm_num at h
  have np:x 0∉segment ℝ (x 2) (x 1):=by rw [←a0,←a1,←a2];exact opposite 0 2 1 (by decide) (by decide)
  have nq:x 2∉segment ℝ (x 0) (x 1):=by rw [←a0,←a1,←a2];exact opposite 2 0 1 (by decide) (by decide)
  rw [bigger]
  apply attaching_only_the_true_two_edges_of_any_empty_original_ear_preserves_an_ambient_planar_disk_chart (x 0) (x 2) (x 1) np nq u v
  · intro j;exact every_vertex_empty_triangle_of_the_literal_registered_simple_stock_polygon_has_a_valid_full_ear_certificate x N clean A a0 a1 a2 empty (j.val+2) (by omega) (by omega)
  · rwa [smaller] at prior
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
/-- Reindex the original n stored material edges by exactly one place, preserving real
positions including the shared closing vertex. -/
def stockRimShiftOne (n:ℕ)(x:ℕ→Plane)(i:ℕ):Plane:=if i<n then x (i+1) else x 1
theorem shifting_the_marked_start_to_the_next_genuine_stock_vertex_preserves_the_original_simple_drawing
    {n:ℕ}(x:ℕ→Plane)(clean:simpleChartDrawing n x):simpleChartDrawing n (stockRimShiftOne n x):=by
  obtain ⟨N,cl,d,ds,adj,seam⟩:=clean
  let y:=stockRimShiftOne n x
  have inside(i:ℕ)(h:i<n):y i=x (i+1):=if_pos h
  have last:y n=x 1:=if_neg (by omega)
  have tail:y (n-1)=x 0:=by rw [inside _ (by omega),show n-1+1=n by omega,←cl]
  have first:y 0=x 1:=inside _ (by omega)
  have edge(i:ℕ)(h:i+1<n):segment ℝ (y i) (y (i+1))=segment ℝ (x (i+1)) (x (i+1+1)):=by rw [inside _ (by omega),inside _ h]
  have ending(i:ℕ)(h:i+1=n):segment ℝ (y i) (y (i+1))=segment ℝ (x 0) (x 1):=by
    rw [show i=n-1 by omega,tail,show n-1+1=n by omega,last]
  change simpleChartDrawing n y
  refine ⟨N,first.trans last.symm,?_,?_,?_,?_⟩
  · intro i j ij jn
    by_cases atEnd:j+1=n
    · rw [show j=n-1 by omega,tail,inside _ (by omega)];exact (d 0 (i+1) (by omega) (by omega)).symm
    · rw [inside _ (by omega),inside _ jn];exact d (i+1) (j+1) (by omega) (by omega)
  · intro i j gap wrap jn
    rw [edge i (by omega)]
    by_cases ej:j+1=n
    · rw [ending _ ej];exact (ds 0 (i+1) (by omega) (by omega) (by omega)).symm
    · rw [edge _ (by omega)];exact ds (i+1) (j+1) (by omega) (by omega) (by omega)
  · intro i bound z e1 e2
    rw [edge i (by omega)] at e1
    change z∈segment ℝ (y (i+1)) (y ((i+1)+1)) at e2
    by_cases near:i+2=n
    · rw [ending (i+1) (by omega)] at e2
      have old:z∈segment ℝ (x (n-1)) (x n):=by rwa [show n-1=i+1 by omega,show n=i+1+1 by omega]
      rw [inside (i+1) (by omega),show i+1+1=n by omega];exact seam z old e2
    · rw [edge (i+1) (by omega)] at e2;rw [inside (i+1) (by omega)];exact adj (i+1) (by omega) z e1 e2
  · intro z endEdge firstEdge
    change z∈segment ℝ (y 0) (y (0+1)) at firstEdge
    rw [edge 0 (by omega)] at firstEdge
    rw [tail,last] at endEdge
    rw [last];exact adj 0 (by omega) z endEdge firstEdge
theorem shifting_the_genuine_marked_stock_rim_one_edge_preserves_the_exact_whole_trace
    {n:ℕ}(x:ℕ→Plane)(clean:simpleChartDrawing n x):stockPolygonTrace n (stockRimShiftOne n x)=stockPolygonTrace n x:=by
  rcases clean with ⟨N,cl,_⟩;ext z;constructor
  · rintro ⟨k,kn,on⟩
    by_cases e:k+1=n
    · refine ⟨0,by omega,?_⟩
      simpa only [stockRimShiftOne,if_pos kn,e,lt_irrefl,if_false,←cl] using on
    · exact ⟨k+1,by omega,by simpa [stockRimShiftOne,kn,show k+1<n by omega] using on⟩
  · rintro ⟨k,kn,on⟩
    by_cases e:k=0
    · subst k;refine ⟨n-1,by omega,?_⟩
      simpa [stockRimShiftOne,show n-1<n by omega,show n-1+1=n by omega,←cl] using on
    · refine ⟨k-1,by omega,?_⟩
      simpa only [stockRimShiftOne,if_pos (show k-1<n by omega),show k-1+1=k by omega,if_pos kn] using on
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
theorem a_registered_simple_material_drawing_depends_only_on_its_n_plus_one_actual_entries
    {n:ℕ}{x y:ℕ→Plane}(clean:simpleChartDrawing n x)(e:∀i,i≤n → x i=y i):simpleChartDrawing n y:=by
  obtain ⟨N,cl,di,dis,adj,seam⟩:=clean
  refine ⟨N,(e 0 (by omega)).symm.trans (cl.trans (e n le_rfl)),?_,?_,?_,?_⟩
  · intro i j ij jn;rw [←e i (by omega),←e j (by omega)];exact di i j ij jn
  · intro i j ij ij' jn;rw [←e i (by omega),←e (i+1) (by omega),←e j (by omega),←e (j+1) (by omega)];exact dis i j ij ij' jn
  · intro i h z;rw [←e i (by omega),←e (i+1) (by omega),←e (i+2) (by omega)];exact adj i h z
  · intro z;rw [←e (n-1) (by omega),←e n le_rfl,←e 0 (by omega),←e 1 (by omega)];exact seam z
theorem the_literal_stock_edge_trace_depends_only_on_the_n_plus_one_listed_positions
    {n:ℕ}{x y:ℕ→Plane}(e:∀i,i≤n → x i=y i):stockPolygonTrace n x=stockPolygonTrace n y:=by
  ext z;constructor
  · rintro ⟨k,kn,on⟩;exact ⟨k,kn,by rwa [←e _ kn.le,←e _ (by omega)]⟩
  · rintro ⟨k,kn,on⟩;exact ⟨k,kn,by rwa [e _ kn.le,e _ (by omega)]⟩
/-- Arbitrary changes of the starting slot preserve the actual simple and closed physical
rim, including polygons not stored as an infinite periodic sequence after their last mark. -/
theorem arbitrary_cyclic_start_of_a_genuine_simple_stock_rim_keeps_both_its_real_trace_and_simplicity
    {n:ℕ}(x:ℕ→Plane)(clean:simpleChartDrawing n x)(r:ℕ):
    simpleChartDrawing n (fun i=>x ((r+i)%n)) ∧ stockPolygonTrace n (fun i=>x ((r+i)%n))=stockPolygonTrace n x:=by
  have hn:0<n:=by have h:=clean.1;omega
  induction r with
  | zero =>
    have e:∀i,i≤n → x i=x ((0+i)%n):=by
      intro i ib;by_cases eq:i=n
      · subst i;simpa using clean.2.1.symm
      · simp [Nat.mod_eq_of_lt (show i<n by omega)]
    exact ⟨a_registered_simple_material_drawing_depends_only_on_its_n_plus_one_actual_entries clean e,(the_literal_stock_edge_trace_depends_only_on_the_n_plus_one_listed_positions e).symm⟩
  | succ r ih =>
    let w:=fun i=>x ((r+i)%n)
    have e:∀i,i≤n → stockRimShiftOne n w i=x ((r+1+i)%n):=by
      intro i ib
      by_cases it:i<n
      · rw [stockRimShiftOne,if_pos it];dsimp [w];congr 2;omega
      · have ie:i=n:=by omega
        subst i;rw [stockRimShiftOne,if_neg (by omega)]
        simp [w,Nat.add_mod_right]
    exact ⟨a_registered_simple_material_drawing_depends_only_on_its_n_plus_one_actual_entries
      (shifting_the_marked_start_to_the_next_genuine_stock_vertex_preserves_the_original_simple_drawing w ih.1) e,
      (the_literal_stock_edge_trace_depends_only_on_the_n_plus_one_listed_positions e).symm.trans
      ((shifting_the_genuine_marked_stock_rim_one_edge_preserves_the_exact_whole_trace w ih.1).trans ih.2)⟩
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
/-- A collinear genuine consecutive mark on any simple stock contour is between its
neighbors: a reversal would make two complete adjacent pieces overlap. Removing it changes
neither simplicity nor the literal traced set. -/
theorem erasing_a_collinear_consecutive_mark_of_any_genuine_stock_rim_preserves_its_whole_simple_trace
    {n:ℕ}(x:ℕ→Plane)(N:4≤n)(clean:simpleChartDrawing n x)(col:Collinear ℝ ({x 0,x 1,x 2}:Set Plane)):
    simpleChartDrawing (n-1) (deleteFirstStockEarTip x) ∧ stockPolygonTrace (n-1) (deleteFirstStockEarTip x)=stockPolygonTrace n x:=by
  obtain ⟨_,cl,di,dis,adj,join⟩:=show simpleChartDrawing n x from clean
  have between:x 1∈segment ℝ (x 0) (x 2):=by
    rcases col.wbtw_or_wbtw_or_wbtw with ok|cross|cross
    · exact ok.mem_segment
    · exact False.elim ((di 1 2 (by decide) (by omega)) (adj 0 (by omega) _ cross.symm.mem_segment (right_mem_segment ℝ _ _)).symm)
    · exact False.elim ((di 0 1 (by decide) (by omega)) (adj 0 (by omega) _ (left_mem_segment ℝ _ _) cross.symm.mem_segment))
  have chord:=insertion_of_any_collinear_original_mark_between_its_neighbors_preserves_the_exact_whole_chord _ _ _ between
  constructor
  · apply replacing_two_sides_by_a_genuinely_clear_chord_makes_a_smaller_registered_simple_drawing x N clean
    intro k ks kn z on inside;rw [chord] at inside
    obtain ⟨left,right,_⟩:=real_remaining_edges_of_any_registered_simple_rim_admit_only_their_adjacent_corners_as_contacts x N clean k ks kn
    rcases inside with l|r;exact Or.inl (left z on l);exact Or.inr (right z on r)
  · ext z;constructor
    · rintro ⟨k,kn,on⟩
      by_cases eq:k=0
      · subst k;change z∈segment ℝ (x 0) (x 2) at on;rw [chord] at on
        rcases on with l|r;exact ⟨0,by omega,l⟩;exact ⟨1,by omega,r⟩
      · exact ⟨k+1,by omega,by simpa [deleteFirstStockEarTip,eq] using on⟩
    · rintro ⟨k,kn,on⟩
      by_cases seq:k≤1
      · refine ⟨0,by omega,?_⟩;change z∈segment ℝ (x 0) (x 2);rw [chord];interval_cases k;exact Or.inl on;exact Or.inr on
      · refine ⟨k-1,by omega,?_⟩
        simpa [deleteFirstStockEarTip,show k-1≠0 by omega,show k-1+1=k by omega,show k≠0 by omega] using on
/-- In the noncollinear case, vertex-level emptiness ensures that *the shorter actual
registered polygon is simple*. Thus the true ear surgery supplies a valid induction step
on the registered input, not a transfer assuming an unverified shorter cycle. -/
theorem deleting_a_true_vertex_empty_nonflat_ear_gives_a_smaller_genuine_simple_stock_polygon_and_exact_chart_lift
    {n:ℕ}(x:ℕ→Plane)(N:4≤n)(clean:simpleChartDrawing n x)(A:AffineBasis (Fin 3) ℝ Plane)
    (a0:A 0=x 0)(a1:A 1=x 1)(a2:A 2=x 2)
    (empty:∀k:ℕ,3≤k → k<n → x k∉convexHull ℝ (range A)):
    simpleChartDrawing (n-1) (deleteFirstStockEarTip x) ∧
    (FiniteCertifiedStockPolygonEars (stockPolygonTrace (n-1) (deleteFirstStockEarTip x)) → FiniteCertifiedStockPolygonEars (stockPolygonTrace n x)):=by
  refine ⟨?_,a_vertex_empty_actual_stock_ear_lifts_the_whole_ambient_disk_chart_of_the_shorter_marked_rim x N clean A a0 a1 a2 empty⟩
  apply replacing_two_sides_by_a_genuinely_clear_chord_makes_a_smaller_registered_simple_drawing x N clean
  intro k ks kn z on chord
  have inside:z∈stockEarTriangle (x 0) (x 2) (x 1):=by
    exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) chord
  have inside':z∈stockEarTriangle (x 2) (x 0) (x 1):=by
    exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) chord
  obtain ⟨left,right,_⟩:=real_remaining_edges_of_any_registered_simple_rim_admit_only_their_adjacent_corners_as_contacts x N clean k ks kn
  have ed:=every_vertex_empty_triangle_of_the_literal_registered_simple_stock_polygon_has_a_valid_full_ear_certificate x N clean A a0 a1 a2 empty k ks kn
  rcases ed with no|⟨w,ne,⟨a,b⟩|⟨a,b⟩,s⟩|⟨w,ne,⟨a,b⟩|⟨a,b⟩,s⟩
  · exact False.elim (disjoint_left.mp no inside on)
  · have eq:=s z (by simpa only [a,b] using on) inside
    exact Or.inl ⟨eq,(left _ (eq ▸ on) (left_mem_segment ℝ _ _)).2⟩
  · have eq:=s z (by simpa only [a,b,segment_symm ℝ w (x 0)] using on) inside
    exact Or.inl ⟨eq,(left _ (eq ▸ on) (left_mem_segment ℝ _ _)).2⟩
  · have eq:=s z (by simpa only [a,b] using on) inside'
    exact Or.inr ⟨eq,(right _ (eq ▸ on) (right_mem_segment ℝ _ _)).2⟩
  · have eq:=s z (by simpa only [a,b,segment_symm ℝ w (x 2)] using on) inside'
    exact Or.inr ⟨eq,(right _ (eq ▸ on) (right_mem_segment ℝ _ _)).2⟩
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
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
/-- A nonzero real linear probe has no interior maximum on a planar carrier. The explicit
displacement can be taken inside any specified neighborhood, without regularity of its rim. -/
theorem every_interior_material_chart_point_admits_a_strictly_higher_point_of_the_same_carrier
    (L:Plane→L[ℝ]ℝ)(v:Plane)(unit:L v=1){K:Set Plane}{x:Plane}(mem:x∈interior K):
    ∃y∈K,L x<L y:=by
  obtain ⟨r,rp,ballIn⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp mem)
  let t:=r/(2*(1+‖v‖))
  have dn:0<2*(1+‖v‖):=by positivity
  have tp:0<t:=div_pos rp dn
  have small:t*‖v‖<r:=by
    dsimp [t];rw [div_mul_eq_mul_div,div_lt_iff₀ dn];nlinarith [mul_nonneg rp.le (norm_nonneg v)]
  let y:=x+t • v
  refine ⟨y,ballIn ?_,?_⟩
  · rw [Metric.mem_ball,dist_eq_norm];simpa [y,norm_smul,Real.norm_eq_abs,abs_of_pos tp] using small
  · change L x<L (x+t • v);rw [map_add,map_smul,unit];simpa using tp
theorem on_any_nonempty_compact_planar_disk_a_linear_maximum_is_realized_at_an_actual_boundary_point
    (L:Plane→L[ℝ]ℝ)(v:Plane)(unit:L v=1){K:Set Plane}(cp:IsCompact K)(ne:K.Nonempty):
    ∃x∈frontier K,∀y∈K,L y≤ L x:=by
  obtain ⟨x,xm,optimal⟩:=cp.exists_isMaxOn ne L.continuous.continuousOn
  refine ⟨x,⟨subset_closure xm,?_⟩,fun y ym=>optimal ym⟩
  intro hi
  obtain ⟨y,ym,gt⟩:=every_interior_material_chart_point_admits_a_strictly_higher_point_of_the_same_carrier L v unit hi
  exact gt.not_ge (optimal ym)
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
def genuineUnitDiskCone (H:C(stockPlaneUnitRim,stockPlaneUnitRim)):C(Time×stockPlaneUnitRim,stockPlaneUnitDisk):=
  let D:=materialRadialCone (0:Plane) H
  have fit(z:Time×stockPlaneUnitRim):D z∈closedBall (0:Plane) 1:=by
    apply mem_closedBall.mpr;rw [materialRadialCone_dist];simpa using z.1.property.2
  ⟨fun z=>⟨D z,fit z⟩,D.continuous.subtype_mk fit⟩
theorem a_true_rotation_or_reparametrization_of_the_whole_marked_circle_cones_onto_the_whole_closed_disk
    (H:C(stockPlaneUnitRim,stockPlaneUnitRim))(onto:Function.Surjective H):Function.Surjective (genuineUnitDiskCone H):=by
  intro x;by_cases zero:x.val=0
  · obtain ⟨q,hq⟩:=round_material_disk_rim_and_outside_are_connected.2.1.nonempty
    refine ⟨(0,⟨q,hq⟩),Subtype.ext ?_⟩
    change scaleAbout (0:Plane) (0:ℝ) _=x.val;simp [scaleAbout,zero]
  · have nz:0<‖x.val‖:=norm_pos_iff.mpr zero
    have ub:‖x.val‖≤1:=by simpa only [dist_zero_right] using mem_closedBall.mp x.property
    let y:Plane:=‖x.val‖⁻¹ • x.val
    have yi:y∈sphere (0:Plane) 1:=by
      apply mem_sphere.mpr;rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr nz),inv_mul_cancel₀ nz.ne']
    obtain ⟨q,hq⟩:=onto ⟨y,yi⟩
    refine ⟨(⟨‖x.val‖,nz.le,ub⟩,q),Subtype.ext ?_⟩
    change scaleAbout (0:Plane) ‖x.val‖ (H q).val=x.val
    rw [hq];simp [scaleAbout,y,smul_smul,nz.ne']
/-- The extension is an actual homeomorphism of the two-dimensional disk, with all specified
boundary values, without orientation restrictions or an already given ambient extension. -/
theorem every_prescribed_circular_rim_homeomorphism_extends_over_the_entire_marked_bounded_disk
    (H:stockPlaneUnitRim ≃ₜ stockPlaneUnitRim):∃B:stockPlaneUnitDisk ≃ₜ stockPlaneUnitDisk,
      (∀t:stockPlaneUnitRim,B (stockRimToModelDisk t)=stockRimToModelDisk (H t)) ∧ ∀x,‖(B x).val‖=‖x.val‖:=by
  let I:C(stockPlaneUnitRim,stockPlaneUnitRim):=ContinuousMap.id _
  let M:=genuineUnitDiskCone I
  let Hm:C(stockPlaneUnitRim,stockPlaneUnitRim):=⟨H,H.continuous⟩
  let N:=genuineUnitDiskCone Hm
  have ms:Function.Surjective M:=a_true_rotation_or_reparametrization_of_the_whole_marked_circle_cones_onto_the_whole_closed_disk I Function.surjective_id
  have ns:Function.Surjective N:=a_true_rotation_or_reparametrization_of_the_whole_marked_circle_cones_onto_the_whole_closed_disk Hm H.surjective
  have same(s t:Time×stockPlaneUnitRim):M s=M t ↔ N s=N t:=by
    rw [Subtype.ext_iff,Subtype.ext_iff]
    change materialRadialCone (0:Plane) I s=materialRadialCone _ I t ↔ materialRadialCone _ Hm s=materialRadialCone _ Hm t
    rw [materialRadialCone_collision _ zero_lt_one I Function.injective_id,materialRadialCone_collision _ zero_lt_one Hm H.injective]
  obtain ⟨A,inj,read,_⟩:=faithful_matching_compact_parameter_fibers_induce_a_whole_embedding M N ms same
  have sur:Function.Surjective A:=by intro y;obtain ⟨q,rfl⟩:=ns y;exact ⟨M q,read q⟩
  let e:=Equiv.ofBijective A ⟨inj,sur⟩
  let B:=Continuous.homeoOfEquivCompactToT2 (f:=e) A.continuous
  refine ⟨B,?_,?_⟩
  · intro t
    have e1:M (1,t)=stockRimToModelDisk t:=by apply Subtype.ext;change scaleAbout (0:Plane) (1:ℝ) _=t.val;simp [scaleAbout,I]
    have e2:N (1,t)=stockRimToModelDisk (H t):=by apply Subtype.ext;change scaleAbout (0:Plane) (1:ℝ) _=(H t).val;simp [scaleAbout,Hm]
    change A (stockRimToModelDisk t)=_
    rw [←e1,read,e2]
  · intro x;obtain ⟨q,rfl⟩:=ms x
    change ‖(A (M q)).val‖=‖(M q).val‖
    rw [read,←dist_zero_right,←dist_zero_right (M q).val]
    exact (materialRadialCone_dist _ Hm q).trans (materialRadialCone_dist _ I q).symm
end
end ActualFoldingGrid
end

section
open Set Metric Topology OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
/-- A retraction from the whole *physical plane* to the actual registered
stock. Only the supplied intrinsic square chart is extended, coordinate by
coordinate; its exterior topology is not assumed. -/
theorem every_registered_blank_is_a_global_continuous_retract_of_its_entire_material_plane
    (P:Blank):∃R:C(Plane,P.region),∀p:P.region,R p.val=p:=by
  let J:=P.disk.some
  have cmp:IsCompact P.region:=isCompact_iff_compactSpace.mpr J.symm.compactSpace
  let x:C(P.region,ℝ):=⟨fun p=>(J p).1.val,continuous_subtype_val.comp (continuous_fst.comp J.continuous)⟩
  let y:C(P.region,ℝ):=⟨fun p=>(J p).2.val,continuous_subtype_val.comp (continuous_snd.comp J.continuous)⟩
  have ne:(Icc (0:ℝ) 1).Nonempty:=⟨0,by norm_num⟩
  obtain ⟨X,xs,xe⟩:=x.exists_restrict_eq_forall_mem_of_closed (fun p=>(J p).1.property) ne cmp.isClosed
  obtain ⟨Y,ys,ye⟩:=y.exists_restrict_eq_forall_mem_of_closed (fun p=>(J p).2.property) ne cmp.isClosed
  let q:C(Plane,Time×Time):=⟨fun p=>(⟨X p,xs p⟩,⟨Y p,ys p⟩),
    (X.continuous.subtype_mk xs).prodMk (Y.continuous.subtype_mk ys)⟩
  let R:C(Plane,P.region):=⟨fun p=>J.symm (q p),J.symm.continuous.comp q.continuous⟩
  refine ⟨R,?_⟩;intro p;apply J.injective
  change J (J.symm (q p.val))=J p;rw [J.apply_symm_apply]
  apply Prod.ext
  · exact Subtype.ext (congrArg (fun h:C(P.region,ℝ)=>h p) xe)
  · exact Subtype.ext (congrArg (fun h:C(P.region,ℝ)=>h p) ye)
/-- Uniform local contractibility of the *whole neighborhood* of the original
material, not just of paths already in the sheet. In particular every nearby
polygonal contour is null-homotopic away from **all** points outside the
larger tube, using the same contraction for all contours and observers. -/
theorem every_genuine_raw_stock_contracts_one_whole_positive_thickness_planar_neighborhood_inside_each_larger_tube
    (P:Blank):∃ c:P.region,∀ ε:ℝ,0<ε → ∃ ρ:ℝ,0<ρ ∧
      ∃H:C(Time×↥(thickening ρ P.region),↥(thickening ε P.region)),
         (∀x,(H (0,x)).val=x.val) ∧ (∀x,(H (1,x)).val=c.val):=by
  obtain ⟨R,fix⟩:=every_registered_blank_is_a_global_continuous_retract_of_its_entire_material_plane P
  let J:=P.disk.some
  have cmp:IsCompact P.region:=isCompact_iff_compactSpace.mpr J.symm.compactSpace
  let c:=J.symm (0,0)
  refine ⟨c,?_⟩;intro ε ep
  let O: Set Plane:={x|dist x (R x).val<ε}
  have op:IsOpen O:=isOpen_lt (continuous_id.dist (continuous_subtype_val.comp R.continuous)) continuous_const
  have inside:P.region⊆O:=by
    intro x hx;let p:P.region:=⟨x,hx⟩
    change dist p.val (R p.val).val<ε;rw [fix,dist_self];exact ep
  obtain ⟨ρ,rp,room⟩:=cmp.exists_thickening_subset_open op inside
  let U:=↥(thickening ρ P.region)
  let V:=↥(thickening ε P.region)
  have short(x:U):dist x.val (R x.val).val<ε:=room x.property
  let A:C(U,V):=⟨fun x=>⟨x.val,mem_thickening_iff.mpr ⟨_,(R x.val).property,short x⟩⟩,
    continuous_subtype_val.subtype_mk _⟩
  let B:C(U,V):=⟨fun x=>⟨(R x.val).val,self_subset_thickening ep _ (R x.val).property⟩,
    (continuous_subtype_val.comp (R.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  let F(t:Time)(x:U):Plane:=(R x.val).val + (1-t.val) • (x.val-(R x.val).val)
  have inF(t:Time)(x:U):F t x∈thickening ε P.region:=by
    apply mem_thickening_iff.mpr;refine ⟨_,(R x.val).property,?_⟩
    dsimp only [F];rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr t.property.2)]
    calc (1-t.val)*‖x.val-(R x.val).val‖ ≤ 1*‖x.val-(R x.val).val‖:=
            mul_le_mul_of_nonneg_right (by linarith [t.property.1]) (norm_nonneg _)
         _ < ε:=by simpa only [one_mul,←dist_eq_norm] using short x
  have xu:Continuous (fun z:Time×U=>(z.2:Plane)):=continuous_subtype_val.comp continuous_snd
  have tm:Continuous (fun z:Time×U=>z.1.val):=continuous_subtype_val.comp continuous_fst
  have ru:Continuous (fun z:Time×U=>(R z.2.val).val):=continuous_subtype_val.comp (R.continuous.comp xu)
  let first:A.Homotopy B:={
    toFun:=fun z=>⟨F z.1 z.2,inF z.1 z.2⟩
    continuous_toFun:=(ru.add ((continuous_const.sub tm).smul (xu.sub ru))).subtype_mk _
    map_zero_left:=by intro x;apply Subtype.ext;change (R x.val).val + (1-(0:ℝ)) • (x.val-(R x.val).val) = x.val;simp <;> abel
    map_one_left:=by intro x;apply Subtype.ext;change (R x.val).val + (1-(1:ℝ)) • (x.val-(R x.val).val) = (R x.val).val;simp }
  let C:C(U,V):=ContinuousMap.const _ ⟨c.val,self_subset_thickening ep _ c.property⟩
  let Q(t:Time)(x:U):Time×Time:=(unitInterval.symm t * (J (R x.val)).1,unitInterval.symm t * (J (R x.val)).2)
  have coord:Continuous (fun z:Time×U=>J (R z.2.val)):=J.continuous.comp (R.continuous.comp xu)
  have st:Continuous (fun z:Time×U=>unitInterval.symm z.1):=unitInterval.continuous_symm.comp continuous_fst
  have qc:Continuous (fun z:Time×U=>Q z.1 z.2):=(st.mul (continuous_fst.comp coord)).prodMk (st.mul (continuous_snd.comp coord))
  let second:B.Homotopy C:={
    toFun:=fun z=>⟨(J.symm (Q z.1 z.2)).val,self_subset_thickening ep _ (J.symm _).property⟩
    continuous_toFun:=(continuous_subtype_val.comp (J.symm.continuous.comp qc)).subtype_mk _
    map_zero_left:=by intro x;apply Subtype.ext;change (J.symm (Q 0 x)).val=(R x.val).val;simp [Q]
    map_one_left:=by intro x;apply Subtype.ext;change (J.symm (Q 1 x)).val=c.val;simp [Q,c] }
  let H:= first.trans second
  refine ⟨ρ,rp,H.toContinuousMap,?_ ,?_⟩
  · intro x;exact congrArg Subtype.val (H.map_zero_left x)
  · intro x;exact congrArg Subtype.val (H.map_one_left x)
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
/-- Bounded marked charts automatically give the true compact carrier, connected contour,
and all radial sheets; no extension to the unbounded region enters any hypothesis. -/
theorem an_intrinsically_charted_stock_disk_is_compact_with_a_connected_actual_frontier
    (K:Set Plane)(H:↥(closedBall (0:Plane) 1) ≃ₜ K)
    (rim:∀x,(H x).val∈frontier K ↔ x.val∈sphere (0:Plane) 1):
    IsCompact K ∧ IsPreconnected K ∧ IsConnected (frontier K):=by
  obtain ⟨cb,sb,_⟩:=round_material_disk_rim_and_outside_are_connected
  letI : PreconnectedSpace ↥(closedBall (0:Plane) 1):=isPreconnected_iff_preconnectedSpace.mp cb
  letI : ConnectedSpace ↥(sphere (0:Plane) 1):=isConnected_iff_connectedSpace.mp sb
  let f:C(↥(closedBall (0:Plane) 1),Plane):=⟨fun x=>(H x).val,continuous_subtype_val.comp H.continuous⟩
  have fr:range f=K:=by
    ext x;constructor
    · rintro ⟨y,rfl⟩;exact (H y).property
    · intro hx;refine ⟨H.symm ⟨x,hx⟩,?_⟩;change (H (H.symm _)).val=x;rw [H.apply_symm_apply]
  have cp:IsCompact K:=fr ▸ isCompact_range f.continuous
  have conn:IsPreconnected K:=fr ▸ isPreconnected_range f.continuous
  let j:C(↥(sphere (0:Plane) 1),↥(closedBall (0:Plane) 1)):=⟨fun x=>⟨x.val,sphere_subset_closedBall x.property⟩,continuous_subtype_val.subtype_mk _⟩
  have cr:range (f.comp j)=frontier K:=by
    ext x;constructor
    · rintro ⟨y,rfl⟩;exact (rim _).mpr y.property
    · intro hx;have kin:x∈K:=cp.isClosed.closure_eq ▸ hx.1
      let z:=H.symm ⟨x,kin⟩
      have eq:H z=⟨x,kin⟩:=H.apply_symm_apply _
      have zs:z.val∈sphere (0:Plane) 1:=(rim z).mp (by rw [eq];exact hx)
      refine ⟨⟨z.val,zs⟩,?_⟩
      change (H z).val=x;rw [eq]
  exact ⟨cp,conn,cr ▸ isConnected_range (f.comp j).continuous⟩
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section
/-- The actual physical frontier, not an artificial copy of the circle, is the boundary
homeomorph of a bounded marked disk. Its inverse is continuous without an exterior chart. -/
theorem an_intrinsic_marked_disk_chart_parametrizes_its_entire_literal_planar_frontier
    {K:Set Plane}(H:stockPlaneUnitDisk ≃ₜ K)
    (rim:∀x,(H x).val∈frontier K ↔ x.val∈sphere (0:Plane) 1):
    ∃E:stockPlaneUnitRim ≃ₜ ↥(frontier K),∀t,(E t).val=(H (stockRimToModelDisk t)).val:=by
  have kc: IsClosed K:=(an_intrinsically_charted_stock_disk_is_compact_with_a_connected_actual_frontier _ H rim).1.isClosed
  let j:C(stockPlaneUnitRim,↥(frontier K)):=⟨fun x=>⟨(H (stockRimToModelDisk x)).val,(rim _).mpr x.property⟩,
    (continuous_subtype_val.comp (H.continuous.comp stockRimToModelDisk.continuous)).subtype_mk _⟩
  have ji:Function.Injective j:=by
    intro x y h
    have e:H (stockRimToModelDisk x)=H (stockRimToModelDisk y):=Subtype.ext (congrArg (fun z:↥(frontier K)=>z.val) h)
    exact Subtype.ext (congrArg (fun z:stockPlaneUnitDisk=>z.val) (H.injective e))
  have js:Function.Surjective j:=by
    intro z
    have inK:z.val∈K:=kc.closure_eq.le z.property.1
    let x:=H.symm ⟨z.val,inK⟩
    have hx:H x=⟨z.val,inK⟩:=H.apply_symm_apply _
    have xs:x.val∈sphere (0:Plane) 1:=(rim _).mp (by rw [hx];exact z.property)
    refine ⟨⟨x.val,xs⟩,Subtype.ext ?_⟩
    change (H x).val=z.val;rw [hx]
  let e:=Equiv.ofBijective j ⟨ji,js⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f:=e) j.continuous,fun _=>rfl⟩
/-- A chosen boundary correspondence between two genuine bounded marked disks, in particular
an EXACT linear parametrization on their shared chord, always extends over the whole disks.
It does not matter how their independent fillings were originally parametrized. -/
theorem an_arbitrary_physical_boundary_reparametrization_between_two_bounded_filled_stock_cells_extends_to_a_homeomorphism
    {K L:Set Plane}(H:stockPlaneUnitDisk ≃ₜ K)(J:stockPlaneUnitDisk ≃ₜ L)
    (hk:∀x,(H x).val∈frontier K ↔ x.val∈sphere (0:Plane) 1)
    (hl:∀x,(J x).val∈frontier L ↔ x.val∈sphere (0:Plane) 1)
    (E:↥(frontier K) ≃ₜ ↥(frontier L)):
    ∃F:↥K ≃ₜ ↥L,∀(x:↥K)(hx:x.val∈frontier K),(F x).val=(E ⟨x.val,hx⟩).val:=by
  obtain ⟨U,ur⟩:=an_intrinsic_marked_disk_chart_parametrizes_its_entire_literal_planar_frontier H hk
  obtain ⟨V,vr⟩:=an_intrinsic_marked_disk_chart_parametrizes_its_entire_literal_planar_frontier J hl
  let W:=U.trans (E.trans V.symm)
  obtain ⟨B,br,_⟩:=every_prescribed_circular_rim_homeomorphism_extends_over_the_entire_marked_bounded_disk W
  refine ⟨H.symm.trans (B.trans J),?_⟩
  intro x hx
  let y:=H.symm x
  have hy:H y=x:=H.apply_symm_apply x
  have ys:y.val∈sphere (0:Plane) 1:=(hk _).mp (by rw [hy];exact hx)
  let t:stockPlaneUnitRim:=⟨y.val,ys⟩
  have eq:stockRimToModelDisk t=y:=rfl
  have marked:U t=⟨x.val,hx⟩:=by apply Subtype.ext;rw [ur,eq,hy]
  change (J (B y)).val=(E _).val
  rw [←eq,br,←vr]
  change (V (V.symm (E (U t)))).val=(E _).val
  rw [V.apply_symm_apply,marked]
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section
/-- An intrinsic closed-disk chart carrying the unit circle to the true frontier already
implies connectedness and denseness of the *ordinary planar interior*; this is not an
extra axiom in the visible-chord join. -/
theorem every_intrinsic_bounded_marked_stock_disk_is_the_closure_of_its_connected_planar_interior
    {K:Set Plane}(H:stockPlaneUnitDisk ≃ₜ K)
    (rim:∀x,(H x).val∈frontier K ↔ x.val∈sphere (0:Plane) 1):
    IsPreconnected (interior K) ∧ closure (interior K)=K:=by
  let V:=ball (0:Plane) 1
  let B:Set stockPlaneUnitDisk:=Subtype.val ⁻¹' V
  let f:C(stockPlaneUnitDisk,Plane):=⟨fun x=>(H x).val,continuous_subtype_val.comp H.continuous⟩
  have law(x:stockPlaneUnitDisk):f x∈interior K ↔ x.val∈V:=by
    let y:=H x
    have mem:(H x).val∈K:=(H x).property
    have border:(H x).val∈frontier K ↔ ¬ (H x).val∈interior K:=by
      constructor
      · exact fun h=>h.2
      · exact fun n=>⟨subset_closure mem,n⟩
    have bound:dist x.val 0≤1:=mem_closedBall.mp x.property
    change (H x).val∈interior K ↔ dist x.val 0<1
    have eq:¬(H x).val∈interior K ↔ dist x.val 0=1:=border.symm.trans ((rim x).trans mem_sphere)
    constructor
    · intro hi;exact lt_of_le_of_ne bound (fun e=>(eq.mpr e) hi)
    · intro lt;by_contra nope;exact lt.ne (eq.mp nope)
  have fB:f '' B=interior K:=by
    ext x;constructor
    · rintro ⟨z,zm,rfl⟩;exact (law z).mpr zm
    · intro h;let z:=H.symm ⟨x,interior_subset h⟩;have eq:f z=x:=congrArg Subtype.val (H.apply_symm_apply _)
      exact ⟨z,(law z).mp (eq ▸ h),eq⟩
  have vb:Subtype.val '' B=V:=by
    ext x;constructor
    · rintro ⟨y,ym,rfl⟩;exact ym
    · intro hm;exact ⟨⟨x,ball_subset_closedBall hm⟩,hm,rfl⟩
  have pre:IsPreconnected B:=by
    exact (Topology.IsInducing.subtypeVal.isPreconnected_image).mp (vb.symm ▸ (convex_ball (0:Plane) (1:ℝ)).isPreconnected)
  have all(x:stockPlaneUnitDisk):x∈closure B:=by
    apply closure_subtype.mpr
    rw [vb];change x.val∈closure (ball (0:Plane) 1)
    rw [closure_ball (0:Plane) (by norm_num : (0:ℝ)<1).ne'];exact x.property
  have closed:IsClosed K:=(an_intrinsically_charted_stock_disk_is_compact_with_a_connected_actual_frontier _ H rim).1.isClosed
  refine ⟨fB ▸ pre.image _ f.continuous.continuousOn,Subset.antisymm (closure_minimal interior_subset closed) ?_⟩
  intro x hx;let y:=H.symm ⟨x,hx⟩
  have equal:f y=x:=congrArg Subtype.val (H.apply_symm_apply _)
  have inside:f y∈closure (f '' B):=image_closure_subset_closure_image f.continuous ⟨y,all y,rfl⟩
  rwa [equal,fB] at inside
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
open scoped RealInnerProductSpace
noncomputable section
/-- A farthest actual mark gives a *strict* linear support normal, even if several original
marks have exactly equal distance to the origin. No generic projection or perturbation of
the registered simple polygon is required. Move the cyclic seam, not the physical marks. -/
theorem every_finite_original_simple_stock_polygon_has_a_cyclic_presentation_with_a_strict_support_vertex
    {n:ℕ}(x:ℕ→Plane)(clean:simpleChartDrawing n x):
    ∃y:ℕ→Plane,simpleChartDrawing n y ∧ stockPolygonTrace n y=stockPolygonTrace n x ∧
     ∃F:Plane→L[ℝ]ℝ,∃v:Plane,F v=1 ∧ ∀j:ℕ,j<n → j≠1 → F (y j)<F (y 1):=by
  classical
  have n3:=clean.1
  obtain ⟨k,kr,maxi⟩:=Finset.exists_max_image (Finset.range n) (fun j=>‖x j‖) (by exact ⟨0,Finset.mem_range.mpr (by omega)⟩)
  have kn:k<n:=Finset.mem_range.mp kr
  let r:=if k=0 then n-1 else k-1
  let y:=fun i:ℕ=>x ((r+i)%n)
  have tip:y 1=x k:=by
    by_cases zero:k=0
    · simp [y,r,zero,show n-1+1=n by omega]
    · simp [y,r,zero,show k-1+1=k by omega,Nat.mod_eq_of_lt kn]
  obtain ⟨cy,tr⟩:=arbitrary_cyclic_start_of_a_genuine_simple_stock_rim_keeps_both_its_real_trace_and_simplicity x clean r
  let F:Plane→L[ℝ]ℝ:=innerSL ℝ (y 1)
  have strict(j:ℕ)(jk:j<n)(j1:j≠1):F (y j)<F (y 1):=by
    have diff:y 1≠y j:=by
      rcases lt_or_gt_of_ne j1 with a|b
      · exact Ne.symm (cy.2.2.1 j 1 a (by omega))
      · exact cy.2.2.1 1 j b jk
    have distpos:0<‖y 1-y j‖:=norm_pos_iff.mpr (sub_ne_zero.mpr diff)
    have nd:‖y j‖≤‖y 1‖:=by rw [tip];exact maxi _ (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
    have sq:‖y j‖^2≤‖y 1‖^2:=by nlinarith [sq_nonneg (‖y 1‖-‖y j‖),mul_nonneg (sub_nonneg.mpr nd) (norm_nonneg (y j))]
    change inner ℝ (y 1) (y j) < inner ℝ (y 1) (y 1)
    rw [real_inner_self_eq_norm_sq]
    nlinarith [norm_sub_sq_real (y 1) (y j),sq_pos_of_pos distpos]
  let d:=y 1-y 0
  have fd:0<F d:=by simpa only [d,map_sub,sub_pos] using strict 0 (by omega) (by decide)
  refine ⟨y,cy,tr,F,(F d)⁻¹ • d,?_,strict⟩
  rw [map_smul,smul_eq_mul,inv_mul_cancel₀ fd.ne']
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section
/-- Bounded convex filled reference cells have the exact physical marked disk chart,
including pointwise frontier recognition. -/
theorem every_closed_bounded_convex_reference_material_cell_has_a_marked_disk_chart
    (K:Set Plane)(co:Convex ℝ K)(kc:IsCompact K)(inside:(interior K).Nonempty):
    ∃E:stockPlaneUnitDisk ≃ₜ K,∀x,(E x).val∈frontier K ↔ x.val∈sphere (0:Plane) 1:=by
  obtain ⟨H,_,closed,rim⟩:=exists_homeomorph_image_interior_closure_frontier_eq_unitBall co inside kc.isBounded
  rw [kc.isClosed.closure_eq] at closed
  have inv(x:Plane)(S:Set Plane):x∈(H '' S) ↔ H.symm x∈S:=by
    constructor
    · rintro ⟨y,hy,rfl⟩;simpa only [H.symm_apply_apply] using hy
    · intro hy;exact ⟨H.symm x,hy,H.apply_symm_apply x⟩
  let E:=H.symm.subtype (p:=fun x=>x∈closedBall (0:Plane) 1) (q:=fun x=>x∈K)
    (fun x=>by rw [←closed];exact inv x K)
  refine ⟨E,?_⟩
  intro x;change H.symm x.val∈frontier K ↔ x.val∈sphere (0:Plane) 1
  rw [←rim];exact (inv x.val (frontier K)).symm
def stockSquareCoordinates:Plane ≃ₜ ℝ×ℝ where
  toFun x:=(x 0,x 1)
  invFun x:=!₂[x.1,x.2]
  left_inv x:=by ext i;fin_cases i <;>rfl
  right_inv x:=by rfl
  continuous_toFun:=by fun_prop
  continuous_invFun:=by change Continuous (fun z:ℝ×ℝ=>WithLp.toLp 2 ![z.1,z.2]);fun_prop
def stockPhysicalUnitSquare:Set Plane:=
  stockSquareCoordinates ⁻¹' ((Icc 0 1:Set ℝ)×ˢ(Icc 0 1:Set ℝ))
theorem the_literal_physical_square_has_a_closed_disk_chart_and_its_frontier_is_exactly_its_four_true_sides:
    (∃E:stockPlaneUnitDisk ≃ₜ ↥stockPhysicalUnitSquare,∀x,(E x).val∈frontier stockPhysicalUnitSquare ↔ x.val∈sphere (0:Plane) 1) ∧
    ∀z:Plane,z∈frontier stockPhysicalUnitSquare ↔ z∈stockPhysicalUnitSquare ∧
      (z 0=0 ∨ z 0=1 ∨ z 1=0 ∨ z 1=1):=by
  let U:=stockPhysicalUnitSquare
  have home:=stockSquareCoordinates
  have compact:IsCompact U:=stockSquareCoordinates.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)
  have intEq:interior U=stockSquareCoordinates ⁻¹' ((Ioo 0 1:Set ℝ)×ˢ(Ioo 0 1:Set ℝ)):=by
    change interior (stockSquareCoordinates ⁻¹' _)=_
    rw [←stockSquareCoordinates.preimage_interior,interior_prod_eq,interior_Icc]
  have co:Convex ℝ U:=by
    intro x hx y hy a b ap bp sum
    have coord(i:Fin 2)(xm:x i∈Icc (0:ℝ) 1)(ym:y i∈Icc (0:ℝ) 1):
      a*x i+b*y i∈Icc (0:ℝ) 1:=(convex_Icc 0 1) xm ym ap bp sum
    exact ⟨coord 0 hx.1 hy.1,coord 1 hx.2 hy.2⟩
  have ins:(interior U).Nonempty:=by
    refine ⟨!₂[(1/2:ℝ),(1/2:ℝ)],?_⟩;rw [intEq]
    change (0<(1/2:ℝ) ∧ (1/2:ℝ)<1)∧(0<(1/2:ℝ)∧(1/2:ℝ)<1);norm_num
  refine ⟨every_closed_bounded_convex_reference_material_cell_has_a_marked_disk_chart U co compact ins,?_⟩
  intro z;change z∈frontier U ↔ _
  rw [frontier,compact.isClosed.closure_eq,intEq]
  change ((0≤z 0∧z 0≤1)∧(0≤z 1∧z 1≤1)) ∧ ¬((0<z 0∧z 0<1)∧(0<z 1∧z 1<1)) ↔
    ((0≤z 0∧z 0≤1)∧(0≤z 1∧z 1≤1)) ∧ _
  constructor
  · rintro ⟨h,no⟩;refine ⟨h,?_⟩;by_contra! h';apply no
    exact ⟨⟨lt_of_le_of_ne h.1.1 h'.1.symm,lt_of_le_of_ne h.1.2 h'.2.1⟩,
      lt_of_le_of_ne h.2.1 h'.2.2.1.symm,lt_of_le_of_ne h.2.2 h'.2.2.2⟩
  · rintro ⟨h,edge⟩;refine ⟨h,?_⟩;rintro ⟨⟨x0,x1⟩,y0,y1⟩;rcases edge with eq|eq|eq|eq <;>linarith
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
/-- A literal mark of a simple cyclic drawing occurs on no original side other than its two
incident ones, with the cyclic convention included explicitly. -/
theorem every_true_stock_polygon_mark_on_an_original_edge_is_one_of_its_real_incident_ends
    {n:ℕ}(x:ℕ→Plane)(clean:simpleChartDrawing n x){k j:ℕ}(kn:k<n)(jn:j<n)
    (touch:x k∈segment ℝ (x j) (x (j+1))):k=j ∨ k=j+1 ∨ (k=0 ∧ j+1=n):=by
  obtain ⟨_,cls,vert,dis,adj,seam⟩:=clean
  rcases lt_trichotomy k j with h|eq|h
  · by_cases wrap:k=0∧j+1=n
    · exact Or.inr (Or.inr wrap)
    by_cases next:k+1=j
    · subst j
      have e:=adj k (by omega) (x k) (left_mem_segment ℝ _ _) touch
      exact False.elim (vert k (k+1) (by omega) jn e)
    · exact False.elim (disjoint_left.mp (dis k j (by omega) (by omega) jn) (left_mem_segment ℝ _ _) touch)
  · exact Or.inl eq
  · by_cases next:k=j+1
    · exact Or.inr (Or.inl next)
    have back:x k∈segment ℝ (x (k-1)) (x ((k-1)+1)):=by
      rw [show (k-1)+1=k by omega];exact right_mem_segment _ _ _
    by_cases near:k=j+2
    · subst k
      have e:=adj j (by omega) (x (j+2)) touch (right_mem_segment ℝ _ _)
      exact False.elim (vert (j+1) (j+2) (by omega) kn e.symm)
    · exact False.elim (disjoint_left.mp (dis j (k-1) (by omega) (by omega) (by omega)) touch back)
def stockCloseActualPrefix (x:ℕ→Plane)(k i:ℕ):Plane:=if i≤k then x i else x 0
/-- The diagonal from mark 0 to a non-neighbor k cuts off the exact original finite subchain
0,…,k. Avoiding only the *open* diagonal already gives a genuinely simple child loop.
Endpoints on unrelated sides are excluded by original simplicity, not a genericity premise. -/
theorem every_true_visible_diagonal_cut_produces_a_smaller_simple_original_stock_subpolygon
    {n:ℕ}(x:ℕ→Plane)(clean:simpleChartDrawing n x){k:ℕ}(k2:2≤k)(far:k+2≤n)
    (vis:∀j:ℕ,j<k → Disjoint (openSegment ℝ (x 0) (x k)) (segment ℝ (x j) (x (j+1)))):
    simpleChartDrawing (k+1) (stockCloseActualPrefix x k):=by
  obtain ⟨_,cl,di,dis,adj,seam⟩:=clean
  have sm:simpleChartDrawing n x:=⟨by omega,cl,di,dis,adj,seam⟩
  let y:=stockCloseActualPrefix x k
  have old(i:ℕ)(le:i≤k):y i=x i:=if_pos le
  have endV:y (k+1)=x 0:=if_neg (by omega)
  have contact (j:ℕ)(jk:j<k)(z:Plane)(zj:z∈segment ℝ (x j) (x (j+1)))(zc:z∈segment ℝ (x k) (x 0)):
      (z=x 0 ∧ j=0) ∨ (z=x k ∧ j+1=k):=by
    by_cases a:z=x 0
    · subst z;have incid:=every_true_stock_polygon_mark_on_an_original_edge_is_one_of_its_real_incident_ends x sm (k:=0) (j:=j) (by omega) (by omega) zj
      exact Or.inl ⟨rfl,by omega⟩
    by_cases b:z=x k
    · subst z;have incid:=every_true_stock_polygon_mark_on_an_original_edge_is_one_of_its_real_incident_ends x sm (k:=k) (j:=j) (by omega) (by omega) zj
      exact Or.inr ⟨rfl,by omega⟩
    · rw [segment_symm] at zc
      exact False.elim (disjoint_left.mp (vis j jk) (mem_openSegment_of_ne_left_right (Ne.symm a) (Ne.symm b) zc) zj)
  change simpleChartDrawing (k+1) y
  refine ⟨by omega,(old 0 (by omega)).trans endV.symm,?_,?_,?_,?_⟩
  · intro i j ij jn;rw [old i (by omega),old j (by omega)]
    exact di i j ij (by omega)
  · intro i j sep away bound
    rw [old i (by omega),old (i+1) (by omega),old j (by omega)]
    by_cases endj:j=k
    · subst j;rw [endV];apply disjoint_left.mpr;intro z one two
      rcases contact i (by omega) z one two with c|c <;> omega
    · rw [old (j+1) (by omega)];exact dis i j sep (by omega) (by omega)
  · intro i hi z first second
    rw [old i (by omega),old (i+1) (by omega)] at first
    rw [old (i+1) (by omega)] at second ⊢
    by_cases fin:i+1=k
    · have fin':i+2=k+1:=by omega
      rw [fin,fin',endV] at second
      rcases contact i (by omega) z first second with c|c
      · omega
      · simpa only [fin] using c.1
    · rw [old (i+2) (by omega)] at second
      exact adj i (by omega) z first second
  · intro z chord first
    rw [show k+1-1=k by omega,old k le_rfl,endV] at chord
    rw [old 0 (by omega),old 1 (by omega)] at first
    rw [endV]
    rcases contact 0 (by omega) z first chord with c|c
    · exact c.1
    · omega
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section
def stockFiniteSegmentChain(x:ℕ→Plane)(m:ℕ):Set Plane:={z| z=x 0 ∨ ∃j:ℕ,j < m ∧ z∈segment ℝ (x j) (x (j+1))}
theorem an_entire_finite_original_stock_edge_chain_is_connected_including_both_end_marks
    (x:ℕ→Plane)(m:ℕ):IsPreconnected (stockFiniteSegmentChain x m) ∧ x m∈stockFiniteSegmentChain x m:=by
  induction m with
  | zero =>
    have e:stockFiniteSegmentChain x 0={x 0}:=by ext z;simp [stockFiniteSegmentChain]
    rw [e];exact ⟨isPreconnected_singleton,rfl⟩
  | succ m ih =>
    have e:stockFiniteSegmentChain x (m+1)=stockFiniteSegmentChain x m∪segment ℝ (x m) (x (m+1)):=by
      ext z;constructor
      · rintro (eq|⟨j,jm,mem⟩)
        · exact Or.inl (Or.inl eq)
        · by_cases eq:j=m
          · exact Or.inr (eq ▸ mem)
          · exact Or.inl (Or.inr ⟨j,by omega,mem⟩)
      · rintro ((eq|⟨j,jm,mem⟩)|last)
        · exact Or.inl eq
        · exact Or.inr ⟨j,by omega,mem⟩
        · exact Or.inr ⟨m,by omega,last⟩
    rw [e];exact ⟨ih.1.union (x m) ih.2 (left_mem_segment ℝ _ _) (convex_segment (𝕜:=ℝ) _ _).isPreconnected,Or.inr (right_mem_segment ℝ _ _)⟩
/-- All points of an actual open stock boundary arc, including all its intermediate original
marks, form a connected set even if the remaining full chord is not added. The endpoint
labels are omitted; no ambient polygon theorem or outside-region hypothesis is needed. -/
theorem the_whole_chain_of_original_polygon_edges_minus_its_two_ends_is_connected
    {n:ℕ}(x:ℕ→Plane)(clean:simpleChartDrawing n x){k:ℕ}(k2:2≤k)(kn:k<n):
    IsPreconnected ((stockFiniteSegmentChain x k) \ {x 0,x k}):=by
  let M:=stockFiniteSegmentChain (fun i=>x (i+1)) (k-2)
  let A:=insert (x 1) (openSegment ℝ (x 0) (x 1))
  let B:=insert (x (k-1)) (openSegment ℝ (x (k-1)) (x k))
  have openPiece(a b c:Plane)(cm:c∈segment ℝ a b):IsPreconnected (insert c (openSegment ℝ a b)):=by
    apply (convex_openSegment (𝕜:=ℝ) a b).isPreconnected.subset_closure (subset_insert _ _)
    apply insert_subset (segment_subset_closure_openSegment cm) subset_closure
  obtain ⟨mc,mEnd⟩:=an_entire_finite_original_stock_edge_chain_is_connected_including_both_end_marks (fun i=>x (i+1)) (k-2)
  have last:x (k-1)∈M:=by simpa only [show k-2+1=k-1 by omega] using mEnd
  have full:IsPreconnected ((A∪M)∪B):=
    ((openPiece _ _ _ (right_mem_segment ℝ (x 0) (x 1))).union (x 1) (mem_insert _ _) (Or.inl rfl) mc).union
      (x (k-1)) (Or.inr last) (mem_insert _ _) (openPiece _ _ _ (left_mem_segment ℝ (x (k-1)) (x k)))
  have nodup:=clean.2.2.1
  have eq:(stockFiniteSegmentChain x k) \ {x 0,x k}=(A∪M)∪B:=by
    ext z;constructor
    · rintro ⟨(rfl|⟨j,jb,on⟩),no⟩
      · exact False.elim (no (mem_insert _ _))
      · have n0:x 0≠z:=by rintro rfl;exact no (mem_insert _ _)
        have nk:x k≠z:=by rintro rfl;exact no (mem_insert_of_mem _ rfl)
        by_cases fst:j=0
        · subst j;change z∈segment ℝ (x 0) (x 1) at on
          exact Or.inl (Or.inl (by by_cases one:z=x 1;exact Or.inl one;exact Or.inr (mem_openSegment_of_ne_left_right n0 (Ne.symm one) on)))
        by_cases lst:j+1=k
        · right;have jlast:j=k-1:=by omega
          rw [lst,jlast] at on
          by_cases endj:z=x (k-1)
          · exact Or.inl endj
          · exact Or.inr (mem_openSegment_of_ne_left_right (Ne.symm endj) nk on)
        · left;right;right
          refine ⟨j-1,by omega,?_⟩
          simpa only [show j-1+1=j by omega] using on
    · have protect(j:ℕ)(jpos:0<j)(jk:j+1<k){z:Plane}(mem:z∈segment ℝ (x j) (x (j+1))):
          z∉({x 0,x k}:Set Plane):=by
        rintro (rfl|atK)
        · have e:=every_true_stock_polygon_mark_on_an_original_edge_is_one_of_its_real_incident_ends x clean (k:=0) (j:=j) (by omega) (by omega) mem;omega
        · have e:z=x k:=atK;rw [e] at mem
          have e':=every_true_stock_polygon_mark_on_an_original_edge_is_one_of_its_real_incident_ends x clean kn (j:=j) (by omega) mem;omega
      have inside(j:ℕ)(pos:0<j)(lt:j<k):x j∉({x 0,x k}:Set Plane):=by
        rintro (a|b)
        · exact nodup 0 j pos (by omega) a.symm
        · exact nodup j k lt kn b
      rintro ((a|mid)|b)
      · rcases a with em|op
        · rw [em];exact ⟨Or.inr ⟨0,by omega,right_mem_segment ℝ _ _⟩,inside 1 (by omega) (by omega)⟩
        · have mem: z∈segment ℝ (x 0) (x 1):=openSegment_subset_segment _ _ _ op
          refine ⟨Or.inr ⟨0,by omega,mem⟩,?_⟩
          rintro (eq|eq)
          · rw [eq] at op;exact nodup 0 1 (by omega) (by omega) (left_mem_openSegment_iff.mp op)
          · have e:z=x k:=eq;rw [e] at mem
            have bad:=every_true_stock_polygon_mark_on_an_original_edge_is_one_of_its_real_incident_ends x clean kn (j:=0) (by omega) mem;omega
      · rcases mid with one|⟨j,jb,on⟩
        · rw [one];exact ⟨Or.inr ⟨0,by omega,right_mem_segment ℝ _ _⟩,inside 1 (by omega) (by omega)⟩
        · exact ⟨Or.inr ⟨j+1,by omega,by simpa only [Nat.add_assoc,Nat.reduceAdd] using on⟩,protect (j+1) (by omega) (by omega) (by simpa only [Nat.add_assoc,Nat.reduceAdd] using on)⟩
      · rcases b with em|op
        · rw [em];exact ⟨Or.inr ⟨k-1,by omega,left_mem_segment ℝ _ _⟩,inside _ (by omega) (by omega)⟩
        · have mem:z∈segment ℝ (x (k-1)) (x k):=openSegment_subset_segment _ _ _ op
          have lastIndex:k-1+1=k:=by omega
          refine ⟨Or.inr ⟨k-1,by omega,by rwa [lastIndex]⟩,?_⟩
          rintro (eq|eq)
          · rw [eq] at mem
            have bad:=every_true_stock_polygon_mark_on_an_original_edge_is_one_of_its_real_incident_ends x clean (k:=0) (j:=k-1) (by omega) (by omega) (by rwa [lastIndex]);omega
          · have e:z=x k:=eq;rw [e,openSegment_symm] at op
            exact nodup (k-1) k (by omega) kn (left_mem_openSegment_iff.mp op).symm
  rwa [eq]
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section
/-- Promoting two actually embedded stock arcs meeting only at their common endpoint
to one embedded continuous parametrization, with no choice of polygonal filling. -/
theorem two_simple_stock_arcs_meeting_only_at_the_common_mark_join_as_one_injective_path
    {a b c:Plane}(P:Path a b)(Q:Path b c)(pi:Function.Injective P)(qi:Function.Injective Q)
    (join:∀z,z∈Set.range P → z∈Set.range Q → z=b):Function.Injective (P.trans Q):=by
  have equ(u v:unitInterval)(e:P u=Q v): (u:ℝ)=1 ∧ (v:ℝ)=0:=by
    have d:=join _ ⟨u,rfl⟩ ⟨v,e.symm⟩
    exact ⟨congrArg Subtype.val (pi (d.trans P.target.symm)),congrArg Subtype.val (qi ((e.symm.trans d).trans Q.source.symm))⟩
  intro u v e
  apply Subtype.ext
  rw [Path.trans_apply,Path.trans_apply] at e
  split_ifs at e with hu hv hv
  · have eq:=congrArg Subtype.val (pi e);dsimp at eq;linarith
  · obtain ⟨a,b⟩:=equ _ _ e;dsimp at a b;linarith
  · obtain ⟨a,b⟩:=equ _ _ e.symm;dsimp at a b;linarith
  · have eq:=congrArg Subtype.val (qi e);dsimp at eq;linarith
/-- Entire proper prefixes of the literal marked polygon are actual simple arcs. The
parametrization covers all marks and every point of each straight original edge. -/
theorem every_proper_original_marked_stock_edge_chain_has_an_injective_parameterization
    {n:ℕ}(x:ℕ→Plane)(clean:simpleChartDrawing n x):
    ∀k:ℕ,0<k → k<n → ∃ P:Path (x 0) (x k),Function.Injective P ∧ Set.range P=stockFiniteSegmentChain x k:=by
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro kp kn
    have distinct:=clean.2.2.1
    by_cases zero:k=0
    · subst k
      refine ⟨Path.segment _ _,Path.segment_injective_of_ne (distinct 0 1 (by omega) kn),?_⟩
      rw [Path.range_segment]
      ext z;constructor
      · intro hz;exact Or.inr ⟨0,by omega,hz⟩
      · rintro (rfl|⟨j,hj,hz⟩)
        · exact left_mem_segment ℝ _ _
        · have e:j=0:=by omega
          subst j;exact hz
    obtain ⟨P,pi,ran⟩:=ih (by omega) (by omega)
    let Q:=Path.segment (x k) (x (k+1))
    have qr:Set.range Q=segment ℝ (x k) (x (k+1)):=Path.range_segment _ _
    have meet:∀z,z∈Set.range P → z∈Set.range Q → z=x k:=by
      intro z hp hq
      rw [ran] at hp;rw [qr] at hq
      rcases hp with rfl|⟨j,jk,hj⟩
      · have bad:=every_true_stock_polygon_mark_on_an_original_edge_is_one_of_its_real_incident_ends x clean (k:=0) (j:=k) (by omega) (by omega) hq
        omega
      by_cases last:j+1=k
      · subst k;exact clean.2.2.2.2.1 j (by omega) z hj hq
      · exact False.elim (disjoint_left.mp (clean.2.2.2.1 j k (by omega) (by omega) (by omega)) hj hq)
    refine ⟨P.trans Q,two_simple_stock_arcs_meeting_only_at_the_common_mark_join_as_one_injective_path P Q pi (Path.segment_injective_of_ne (distinct k (k+1) (by omega) kn)) meet,?_⟩
    rw [Path.trans_range,ran,qr]
    ext z;constructor
    · rintro ((s|⟨j,jk,jp⟩)|last)
      · exact Or.inl s
      · exact Or.inr ⟨j,by omega,jp⟩
      · exact Or.inr ⟨k,by omega,last⟩
    · rintro (s|⟨j,jk,jp⟩)
      · exact Or.inl (Or.inl s)
      · by_cases eq:j=k
        · exact Or.inr (eq ▸ jp)
        · exact Or.inl (Or.inr ⟨j,by omega,jp⟩)
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
/-- Two original polygonal cycles share a diagonal. If the rest of each cycle is one
connected arc with a point genuinely outside the other filling, the closed two-dimensional
cells meet exactly in that diagonal. No control of either unbounded complement is needed. -/
theorem two_bounded_stock_fillings_join_only_across_their_actual_common_marked_chord
    {X:Type*}[TopologicalSpace X](K L D:Set X)(kc:IsClosed K)(lc:IsClosed L)
    (kd:D⊆frontier K)(ld:D⊆frontier L)(cuts:frontier K∩frontier L⊆D)
    (ak:IsPreconnected (frontier K \ D))(al:IsPreconnected (frontier L \ D))
    (ek:∃x∈frontier K \ D,x∉L)(el:∃x∈frontier L \ D,x∉K)
    (ik:IsPreconnected (interior K))(dense:K⊆closure (interior K)):
    K ∩ L = D:=by
  have kin:frontier K⊆K:=by intro x h;exact kc.closure_eq ▸ h.1
  have lin:frontier L⊆L:=by intro x h;exact lc.closure_eq ▸ h.1
  have side {A B:Set X}(ac:IsPreconnected A)(bc:IsClosed B)(di:Disjoint A (frontier B))
      (out:∃x∈A,x∉B):A⊆Bᶜ:=by
    rcases connected_material_chart_set_missing_a_closed_rim_lies_on_one_side ac bc di with inn|ext
    · obtain ⟨x,xa,xb⟩:=out;exact False.elim (xb (interior_subset (inn xa)))
    · exact ext
  have kOut:frontier K \ D⊆Lᶜ:=side ak lc (disjoint_left.mpr fun _ x y=>x.2 (cuts ⟨x.1,y⟩)) ek
  have lOut:frontier L \ D⊆Kᶜ:=side al kc (disjoint_left.mpr fun _ x y=>x.2 (cuts ⟨y,x.1⟩)) el
  have miss:Disjoint (interior K) (frontier L):=by
    apply disjoint_left.mpr
    intro x h b
    by_cases d:x∈D
    · exact (kd d).2 h
    · exact (lOut ⟨b,d⟩) (interior_subset h)
  have no:interior K⊆Lᶜ:=by
    rcases connected_material_chart_set_missing_a_closed_rim_lies_on_one_side ik lc miss with inn|out
    · have sub:K⊆L:=dense.trans (closure_minimal (inn.trans interior_subset) lc)
      obtain ⟨x,xf,xo⟩:=ek;exact False.elim (xo (sub (kin xf.1)))
    · exact out
  apply Subset.antisymm
  · intro x hx;by_contra d
    by_cases inn:x∈interior K
    · exact (no inn) hx.2
    · exact (kOut ⟨⟨subset_closure hx.1,inn⟩,d⟩) hx.2
  · intro x d;exact ⟨kin (kd d),lin (ld d)⟩
/-- A connected physical wedge cut by an exposed vertex misses an entire filled cell whenever
it misses its rim and rises strictly above the support height at even one genuine point. -/
theorem a_material_sector_containing_any_point_above_the_whole_marked_rim_misses_the_filled_disk
    (F:Plane→L[ℝ]ℝ)(v:Plane)(un:F v=1)(K W:Set Plane)(cp:IsCompact K)(ne:K.Nonempty)
    (conn:IsPreconnected W)(away:Disjoint W (frontier K))(c:ℝ)
    (all:∀y∈frontier K,F y≤c)(rise:∃x∈W,c<F x):W⊆Kᶜ:=by
  obtain ⟨y,yb,mx⟩:=on_any_nonempty_compact_planar_disk_a_linear_maximum_is_realized_at_an_actual_boundary_point F v un cp ne
  rcases connected_material_chart_set_missing_a_closed_rim_lies_on_one_side conn cp.isClosed away with sin|sout
  · obtain ⟨x,xw,gt⟩:=rise
    exact False.elim (gt.not_ge ((mx _ (interior_subset (sin xw))).trans (all _ yb)))
  · exact sout
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
/-- At every small scale a ray has a true marked source point, not just a limiting
direction. We keep t strictly between zero and one for the original edge. -/
theorem one_small_positive_stock_step_lies_in_the_ball_for_every_physical_direction
    (b u:Plane){r:ℝ}(rp:0<r):∃t:ℝ,0<t ∧ t<1 ∧ b+t • u∈ball b r:=by
  let t:=min (1/2:ℝ) (r/(2*(1+‖u‖)))
  have den:0<2*(1+‖u‖):=by positivity
  have small:r/(2*(1+‖u‖))*‖u‖<r:=by
    rw [div_mul_eq_mul_div,div_lt_iff₀ den];nlinarith [mul_nonneg rp.le (norm_nonneg u)]
  have tp:0<t:=lt_min (by norm_num) (div_pos rp den)
  refine ⟨t,tp,(min_le_left _ _).trans_lt (by norm_num),?_⟩
  rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos tp]
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg u)).trans_lt small
/-- Opposite to a physical exterior-support ray there are points strictly higher than the
entire polygon and strictly below its cut-normal in EVERY neighborhood of that endpoint. -/
theorem both_sides_of_an_inward_diagonal_reach_above_its_outer_endpoint_arbitrarily_close
    (F G:Plane→L[ℝ]ℝ)(b d q:Plane)(fall:F d<F b)(tangent:G d=G b)(left:G q<G b)
    {r:ℝ}(rp:0<r):∃x∈ball b r,G x<G b ∧ F b<F x:=by
  let h:=F b-F d
  have hp:0<h:=sub_pos.mpr fall
  let u:=h⁻¹ • (b-d)
  have fu:F u=1:=by dsimp [u];rw [map_smul,map_sub];change h⁻¹*h=1;exact inv_mul_cancel₀ hp.ne'
  have gu:G u=0:=by simp [u,map_sub,tangent]
  let z:=q-b + (1+|F (q-b)|) • u
  have fz:0<F z:=by simp only [z,map_add,map_smul,smul_eq_mul,fu,mul_one];linarith [neg_abs_le (F (q-b))]
  have gz:G z<0:=by simp only [z,map_add,map_smul,gu,smul_zero,add_zero,map_sub];linarith
  obtain ⟨t,tp,_,inside⟩:=one_small_positive_stock_step_lies_in_the_ball_for_every_physical_direction b z rp
  refine ⟨b+t • z,inside,?_,?_⟩ <;> simp only [map_add,map_smul,smul_eq_mul]
  · linarith only [mul_neg_of_pos_of_neg tp gz]
  · linarith only [mul_pos tp fz]
/-- At a strict support vertex b of the actual stock cycle, if the only nearby rim lies
on the nonnegative side of its visible diagonal, a true initial point of the *opposite*
original outgoing edge bq is outside the entire bounded disk filling. -/
theorem real_edge_leaving_on_the_other_side_of_an_exposed_stock_chord_has_an_exterior_witness
    (F G:Plane→L[ℝ]ℝ)(u:Plane)(unit:F u=1)(K:Set Plane)(cp:IsCompact K)(ne:K.Nonempty)
    (b d q:Plane)(fall:F d<F b)(tangent:G d=G b)(left:G q<G b)
    (maxi:∀y∈frontier K,F y≤F b){r:ℝ}(rp:0<r)
    (side:∀y∈frontier K,y∈ball b r → G b≤G y):
    ∃t:ℝ,0<t ∧ t<1 ∧ b+t • (q-b)∈ball b r ∧ b+t • (q-b)∉K:=by
  let W:Set Plane:=ball b r∩{x|G x<G b}
  have conn:IsPreconnected W:=((convex_ball b r).inter (convex_halfSpace_lt G.toLinearMap.isLinear (G b))).isPreconnected
  have away:Disjoint W (frontier K):=disjoint_left.mpr fun y w fr=>w.2.not_ge (side y fr w.1)
  obtain ⟨x,xb,xg,xf⟩:=both_sides_of_an_inward_diagonal_reach_above_its_outer_endpoint_arbitrarily_close F G b d q fall tangent left rp
  have empty:=a_material_sector_containing_any_point_above_the_whole_marked_rim_misses_the_filled_disk F u unit K W cp ne conn away (F b) maxi ⟨x,⟨xb,xg⟩,xf⟩
  obtain ⟨t,tp,tl,small⟩:=one_small_positive_stock_step_lies_in_the_ball_for_every_physical_direction b (q-b) rp
  refine ⟨t,tp,tl,small,empty ⟨small,?_⟩⟩
  change G (b+t • (q-b))<G b
  simp only [map_add,map_smul,map_sub,smul_eq_mul]
  linarith only [mul_neg_of_pos_of_neg tp (sub_neg.mpr left)]
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section
/-- Only the two actual incident material edges occur sufficiently near the marked vertex
of a genuine simple polygon. No angle bound or generic position is assumed. -/
theorem around_an_original_stock_mark_the_entire_geometric_rim_is_only_its_two_incident_straight_sides
    {n:ℕ}(x:ℕ→Plane)(clean:simpleChartDrawing n x):
    ∃r:ℝ,0<r ∧ ∀y∈ball (x 0) r,y∈stockPolygonTrace n x →
      y∈segment ℝ (x 0) (x 1) ∨ y∈segment ℝ (x (n-1)) (x 0):=by
  let edge:=fun j:ℕ=>segment ℝ (x j) (x (j+1))
  have ev:∀ᶠ y in 𝓝 (x 0),∀j:Fin n,0<j.val → j.val+1<n → y∉edge j.val:=by
    rw [Filter.eventually_all]
    intro j
    by_cases active:0<j.val ∧ j.val+1<n
    · have off:x 0∉edge j.val:=by
        intro hit;have inc:=every_true_stock_polygon_mark_on_an_original_edge_is_one_of_its_real_incident_ends x clean (k:=0) (j:=j.val) (by have h:=clean.1;omega) j.isLt hit
        omega
      have nb:(edge j.val)ᶜ∈𝓝 (x 0):=(stockPhysicalSegmentCompact (x j.val) (x (j.val+1))).isClosed.isOpen_compl.mem_nhds off
      filter_upwards [nb] with y yh using fun _ _=>yh
    · exact Eventually.of_forall (fun _ a b=>False.elim (active ⟨a,b⟩))
  obtain ⟨r,rp,sub⟩:=Metric.mem_nhds_iff.mp ev
  refine ⟨r,rp,?_⟩;intro y byR hit
  obtain ⟨j,jn,side⟩:=hit
  by_cases first:j=0
  · subst j;exact Or.inl side
  by_cases last:j+1=n
  · right;simpa only [show n-1=j by omega,show j+1=n by omega,←clean.2.1] using side
  · exact False.elim (sub byR ⟨j,jn⟩ (show 0<j by omega) (show j+1<n by omega) side)
theorem a_genuine_exposed_true_polygon_vertex_on_a_cut_has_a_physical_outside_mark_on_the_opposite_edge
    {n:ℕ}(x:ℕ→Plane)(clean:simpleChartDrawing n x)(K:Set Plane)(cp:IsCompact K)(ne:K.Nonempty)
    (trace:frontier K=stockPolygonTrace n x)(F G:Plane→L[ℝ]ℝ)(v:Plane)(unit:F v=1)
    (support:∀i:ℕ,i<n → F (x i)≤F (x 0))
    (d q:Plane)(inward:F d<F (x 0))(parallel:G d=G (x 0))(other:G q<G (x 0))
    (initial:G (x 0)≤G (x 1))(last:G (x 0)≤G (x (n-1))):
    ∃t:ℝ,0<t ∧ t<1 ∧ x 0+t • (q-x 0)∉K:=by
  obtain ⟨r,rp,small⟩:=around_an_original_stock_mark_the_entire_geometric_rim_is_only_its_two_incident_straight_sides x clean
  have high:∀y∈frontier K,F y≤F (x 0):=by
    intro y fy;obtain ⟨i,ib,side⟩:=(trace ▸ fy)
    have h1:=support i ib
    have h2:F (x (i+1))≤F (x 0):=by
      by_cases endi:i+1=n
      · rw [endi,←clean.2.1]
      · exact support _ (by omega)
    exact (convex_halfSpace_le F.toLinearMap.isLinear (F (x 0))).segment_subset h1 h2 side
  have wedges:∀y∈frontier K,y∈ball (x 0) r → G (x 0)≤G y:=by
    intro y fr yr
    rcases small y yr (trace ▸ fr) with left|right
    · exact (convex_halfSpace_ge G.toLinearMap.isLinear (G (x 0))).segment_subset (show G (x 0)≤G (x 0) from le_rfl) initial left
    · exact (convex_halfSpace_ge G.toLinearMap.isLinear (G (x 0))).segment_subset last (show G (x 0)≤G (x 0) from le_rfl) right
  obtain ⟨t,tp,tl,_,outside⟩:=real_edge_leaving_on_the_other_side_of_an_exposed_stock_chord_has_an_exterior_witness F G v unit K cp ne (x 0) d q inward parallel other high rp wedges
  exact ⟨t,tp,tl,outside⟩
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section
/-- Removing the complete closing side of any genuine simple polygon leaves its one open
material boundary arc, including all the nonincident original marks. -/
theorem deleting_a_whole_last_physical_side_from_a_true_simple_stock_polygon_leaves_one_connected_arc
    {n:ℕ}(x:ℕ→Plane)(clean:simpleChartDrawing n x):
    IsPreconnected (stockPolygonTrace n x \ segment ℝ (x (n-1)) (x 0)):=by
  have n3:=clean.1;have cl:=clean.2.1
  let k:=n-1
  have kn:k+1=n:=by dsimp [k];omega
  have k2:2≤k:=by dsimp [k];omega
  let D:=segment ℝ (x k) (x 0)
  have last : ∀z∈D,z∈segment ℝ (x k) (x (k+1)):=by intro z hz;change z∈segment ℝ (x k) (x 0) at hz;rwa [kn,←cl]
  have eq:stockPolygonTrace n x \ D=stockFiniteSegmentChain x k \ {x 0,x k}:=by
    ext z;constructor
    · rintro ⟨⟨j,jn,side⟩,no⟩
      have jk:j<k:=by
        by_contra! h
        have jj:j=k:=by omega
        subst j
        rw [kn,←cl] at side
        exact no side
      refine ⟨Or.inr ⟨j,jk,side⟩,?_⟩;rintro (rfl|e)
      · exact no (right_mem_segment ℝ _ _)
      · have ze:z=x k:=e;exact no (ze.symm ▸ left_mem_segment ℝ (x k) (x 0))
    · rintro ⟨(rfl|⟨j,jk,side⟩),no⟩
      · exact False.elim (no (mem_insert _ _))
      · refine ⟨⟨j,by omega,side⟩,?_⟩;intro ch
        by_cases f:j=0
        · subst j
          have e: z=x n:=clean.2.2.2.2.2 z (by have a:=last z ch;simpa only [k,show n-1+1=n by omega] using a) side
          exact no (Or.inl (e.trans cl.symm))
        by_cases h:j+1=k
        · have e:=clean.2.2.2.2.1 j (by omega) z side (by rw [h,show j+2=k+1 by omega];exact last z ch)
          exact no (Or.inr (Set.mem_singleton_iff.mpr (e.trans (congrArg x h))))
        · exact disjoint_left.mp (clean.2.2.2.1 j k (by omega) (by omega) (by omega)) side (last z ch)
  rw [show segment ℝ (x (n-1)) (x 0)=D from rfl,eq]
  exact the_whole_chain_of_original_polygon_edges_minus_its_two_ends_is_connected x clean k2 (by omega)
/-- A verified geometric opposite-edge witness is on the other polygon's literal old
boundary, not just near it or on an arbitrary ray. -/
theorem the_other_side_witness_meets_the_entire_partner_polygonal_rim_away_from_the_shared_chord
    {n m:ℕ}(x y:ℕ→Plane)(cx:simpleChartDrawing n x)(cy:simpleChartDrawing m y)
    (K:Set Plane)(cp:IsCompact K)(ne:K.Nonempty)(rk:frontier K=stockPolygonTrace n x)
    (F G:Plane→L[ℝ]ℝ)(v:Plane)(unit:F v=1)(same:y 0=x 0)
    (mx:∀i:ℕ,i<n → F (x i)≤F (x 0))
    (d:Plane)(inside:F d<F (x 0))(parallel:G d=G (x 0))(ySide:G (y 1)<G (x 0))
    (first:G (x 0)≤G (x 1))(last:G (x 0)≤G (x (n-1)))(D:Set Plane)(chord:D⊆K):
    ∃z∈stockPolygonTrace m y \ D,z∉K:=by
  have m3:=cy.1
  obtain ⟨t,tp,tl,out⟩:=a_genuine_exposed_true_polygon_vertex_on_a_cut_has_a_physical_outside_mark_on_the_opposite_edge x cx K cp ne rk F G v unit mx d (y 1) inside parallel ySide first last
  let z:=x 0+t • (y 1-x 0)
  have inEdge:z∈segment ℝ (y 0) (y 1):=by
    refine ⟨1-t,t,by linarith,tp.le,by ring,?_⟩
    rw [same];dsimp [z];module
  exact ⟨z,⟨⟨0,by omega,inEdge⟩,fun h=>out (chord h)⟩,out⟩
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section
/-- The actual rim of every finite true polygon splits into two simple arcs carrying the
two original marked endpoints. One is the raw closing edge with its exact affine parameter,
the other traverses the old sides; they have exactly the physical endpoint intersections. -/
theorem the_literal_boundary_of_a_true_finite_stock_polygon_is_an_embedded_arc_and_its_affinely_parametrized_last_edge
    {n:ℕ}(x:ℕ→Plane)(cx:simpleChartDrawing n x):
    ∃P:Path (x 0) (x (n-1)),Function.Injective P ∧ Function.Injective (Path.segment (x 0) (x (n-1))) ∧
    Set.range P ∪ Set.range (Path.segment (x 0) (x (n-1)))=stockPolygonTrace n x ∧
    (∀z,z∈Set.range P → z∈Set.range (Path.segment (x 0) (x (n-1))) → z=x 0 ∨ z=x (n-1)):=by
  let k:=n-1
  have n3:=cx.1
  have kp:0<k:=by dsimp [k];omega
  have kn:k<n:=by dsimp [k];omega
  have endV:k+1=n:=by dsimp [k];omega
  obtain ⟨P,pi,pr⟩:=every_proper_original_marked_stock_edge_chain_has_an_injective_parameterization x cx k kp kn
  have keep:∀j:ℕ,j<k → j+1<n:=by omega
  change ∃P:Path (x 0) (x k),_
  refine ⟨P,pi,Path.segment_injective_of_ne (cx.2.2.1 0 k kp kn),?_,?_⟩
  · rw [pr,Path.range_segment]
    ext z;constructor
    · rintro ((eq|⟨j,jk,on⟩)|on)
      · rw [eq];exact ⟨0,by omega,left_mem_segment _ _ _⟩
      · exact ⟨j,by omega,on⟩
      · exact ⟨k,kn,by rwa [endV,←cx.2.1,segment_symm]⟩
    · rintro ⟨j,jn,on⟩
      by_cases last:j=k
      · subst j;right;rwa [endV,←cx.2.1,segment_symm] at on
      · exact Or.inl (Or.inr ⟨j,by omega,on⟩)
  · intro z pa ch;rw [pr] at pa;rw [Path.range_segment,segment_symm] at ch
    have ch':z∈segment ℝ (x k) (x (k+1)):=by rwa [endV,←cx.2.1]
    rcases pa with eq|⟨i,ik,on⟩
    · exact Or.inl eq
    by_cases start:i=0
    · subst i;left
      have q:z=x n:=cx.2.2.2.2.2 z (by simpa only [k,endV] using ch') on
      exact q.trans cx.2.1.symm
    by_cases next:i+1=k
    · right;have eq:=cx.2.2.2.2.1 i (by omega) z on (by rw [next,show i+2=k+1 by omega];exact ch')
      exact eq.trans (congrArg x next)
    · exact False.elim (disjoint_left.mp (cx.2.2.2.1 i k (by omega) (by omega) kn) on ch')
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section
/-- Two closed material curves with the same marked parameter fibers have a homeomorphism
between their real ranges, including every individual point of each marked subarc. -/
theorem equal_fibers_on_a_compact_physical_parameter_determine_the_exact_homeomorphism_of_the_two_ranges
    {T X Y:Type*}[TopologicalSpace T][CompactSpace T][TopologicalSpace X][T2Space X][TopologicalSpace Y][T2Space Y]
    (F:C(T,X))(G:C(T,Y))(same:∀s t,F s=F t ↔ G s=G t):
    ∃E:↥(Set.range F) ≃ₜ ↥(Set.range G),∀s:T,(E ⟨F s,⟨s,rfl⟩⟩).val=G s:=by
  let f:C(T,↥(Set.range F)):=⟨fun s=>⟨F s,⟨s,rfl⟩⟩,F.continuous.subtype_mk _⟩
  let g:C(T,↥(Set.range G)):=⟨fun s=>⟨G s,⟨s,rfl⟩⟩,G.continuous.subtype_mk _⟩
  have fs:Function.Surjective f:=by rintro ⟨_,s,rfl⟩;exact ⟨s,rfl⟩
  have gs:Function.Surjective g:=by rintro ⟨_,s,rfl⟩;exact ⟨s,rfl⟩
  have ss(s t:T): f s=f t ↔ g s=g t:=by
    constructor
    · intro e;exact Subtype.ext ((same s t).mp (congrArg Subtype.val e))
    · intro e;exact Subtype.ext ((same s t).mpr (congrArg Subtype.val e))
  obtain ⟨j,ji,read,_⟩:=faithful_matching_compact_parameter_fibers_induce_a_whole_embedding f g fs ss
  have js:Function.Surjective j:=by
    intro z;obtain ⟨s,rfl⟩:=gs z;exact ⟨f s,read s⟩
  letI : CompactSpace (Set.range F):=isCompact_iff_compactSpace.mp (isCompact_range F.continuous)
  let e:=Equiv.ofBijective j ⟨ji,js⟩
  let E:=Continuous.homeoOfEquivCompactToT2 (f:=e) j.continuous
  exact ⟨E,fun s=>congrArg Subtype.val (read s)⟩
def uniteTwoGenuineStockArcs{a b:Plane}(P Q:Path a b):C(unitInterval ⊕ unitInterval,Plane):=
  ⟨Sum.elim P Q,P.continuous.sumElim Q.continuous⟩
theorem two_complementary_injective_physical_rim_arcs_have_only_the_two_true_endpoint_identifications
    {a b:Plane}(P Q:Path a b)(pi:Function.Injective P)(qi:Function.Injective Q)
    (meet:∀z,z∈Set.range P → z∈Set.range Q → z=a ∨ z=b)(s t:unitInterval):
    P s=Q t ↔ (s=0 ∧ t=0) ∨ (s=1 ∧ t=1):=by
  constructor
  · intro e;rcases meet _ ⟨s,rfl⟩ ⟨t,e.symm⟩ with e0|e1
    · exact Or.inl ⟨pi (e0.trans P.source.symm),qi ((e.symm.trans e0).trans Q.source.symm)⟩
    · exact Or.inr ⟨pi (e1.trans P.target.symm),qi ((e.symm.trans e1).trans Q.target.symm)⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact P.source.trans Q.source.symm
    · exact P.target.trans Q.target.symm
/-- Two independently parameterized closed material boundaries can be matched on *both*
complete arcs. In particular if one arc of each is the designated closing chord, the
map preserves the true normalized affine coordinate all the way along that edge. -/
theorem two_independent_two_arc_stock_rims_match_with_exact_full_side_parameters
    {a b c d:Plane}(P Q:Path a b)(U V:Path c d)(pi:Function.Injective P)(qi:Function.Injective Q)
    (ui:Function.Injective U)(vi:Function.Injective V)(m:∀z,z∈Set.range P → z∈Set.range Q → z=a ∨ z=b)
    (m':∀z,z∈Set.range U → z∈Set.range V → z=c ∨ z=d):
    ∃E:↥(Set.range (uniteTwoGenuineStockArcs P Q)) ≃ₜ ↥(Set.range (uniteTwoGenuineStockArcs U V)),
      (∀t:unitInterval,(E ⟨P t,⟨Sum.inl t,rfl⟩⟩).val=U t) ∧ (∀t:unitInterval,(E ⟨Q t,⟨Sum.inr t,rfl⟩⟩).val=V t):=by
  have pp:=two_complementary_injective_physical_rim_arcs_have_only_the_two_true_endpoint_identifications P Q pi qi m
  have qq:=two_complementary_injective_physical_rim_arcs_have_only_the_two_true_endpoint_identifications U V ui vi m'
  let F:=uniteTwoGenuineStockArcs P Q;let G:=uniteTwoGenuineStockArcs U V
  have same(s t:unitInterval⊕unitInterval): F s=F t ↔ G s=G t:=by
    rcases s with s|s <;>rcases t with t|t
    · exact pi.eq_iff.trans ui.eq_iff.symm
    · exact (pp s t).trans (qq s t).symm
    · exact eq_comm.trans (((pp t s).trans (qq t s).symm).trans eq_comm)
    · exact qi.eq_iff.trans vi.eq_iff.symm
  obtain ⟨E,read⟩:=equal_fibers_on_a_compact_physical_parameter_determine_the_exact_homeomorphism_of_the_two_ranges F G same
  exact ⟨E,fun t=>read (Sum.inl t),fun t=>read (Sum.inr t)⟩
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter
noncomputable section
def stockLeftDiamondHalf:C(Time×Time,Time×Time):=
  ⟨fun z=>(⟨z.1.val/2,by constructor <;> linarith [z.1.property.1,z.1.property.2]⟩,z.2),
    by fun_prop⟩
def stockRightDiamondHalf:C(Time×Time,Time×Time):=
  ⟨fun z=>(⟨(1+z.1.val)/2,by constructor <;> linarith [z.1.property.1,z.1.property.2]⟩,z.2),
    by fun_prop⟩
/-- Two closed planar cells can be joined along an entire original straight marked side:
the induced homeomorphism of the square to the bounded union agrees on both WHOLE input
cells, and in particular on all their remaining boundary marks. -/
theorem two_square_parametrized_material_disks_join_to_one_injective_entire_disk_along_a_true_chord
    {Y:Type*}[TopologicalSpace Y](A B:C(Time×Time,Y))(ai:Function.Injective A)(bi:Function.Injective B)
    (match':∀t:Time,A (1,t)=B (0,t))
    (crossing:range A∩range B⊆range (fun t:Time=>A (1,t))):
    ∃Q:C(Time×Time,Y),Function.Injective Q ∧
     (∀x,Q (stockLeftDiamondHalf x)=A x) ∧ (∀x,Q (stockRightDiamondHalf x)=B x) ∧
     range Q=range A∪range B:=by
  let L:=stockLeftDiamondHalf
  let R:=stockRightDiamondHalf
  have li:Function.Injective L:=by
    rintro ⟨x,u⟩ ⟨y,v⟩ h
    have eq: x.val/2=y.val/2:=congrArg (fun z:Time×Time=>z.1.val) h
    have uv:u=v:=congrArg Prod.snd h
    exact Prod.ext (Subtype.ext (by linarith)) uv
  have ri:Function.Injective R:=by
    rintro ⟨x,u⟩ ⟨y,v⟩ h
    have eq:(1+x.val)/2=(1+y.val)/2:=congrArg (fun z:Time×Time=>z.1.val) h
    have uv: (R (x,u)).2=(R (y,v)).2:=congrArg (fun z:Time×Time=>z.2) h
    exact Prod.ext (Subtype.ext (by linarith)) uv
  have seam(t:Time):L (1,t)=R (0,t):=by
    refine Prod.ext (Subtype.ext ?_) rfl;change (1:ℝ)/2=(1+0)/2;ring
  have cross(x y:Time×Time):L x=R y ↔ A x=B y:=by
    constructor
    · intro h
      have eq:x.1.val/2=(1+y.1.val)/2:=congrArg (fun z:Time×Time=>z.1.val) h
      have xf:x.1=1:=Subtype.ext (by change x.1.val=1;linarith [x.1.property.2,y.1.property.1])
      have yf:y.1=0:=Subtype.ext (by change y.1.val=0;linarith [x.1.property.2,y.1.property.1])
      have xy0:(L x).2=(R y).2:=congrArg (fun z:Time×Time=>z.2) h
      have xy:x.2=y.2:=xy0
      calc A x=A (1,x.2):=congrArg A (Prod.ext xf rfl)
        _=B (0,x.2):=match' _
        _=B y:=congrArg B (Prod.ext yf.symm xy)
    · intro h
      obtain ⟨t,xt⟩:=crossing (show A x∈range A∩range B from ⟨mem_range_self x,⟨y,h.symm⟩⟩)
      have ex:(1,t)=x:=ai xt
      have ey:(0,t)=y:=bi (((match' t).symm.trans xt).trans h)
      rw [←ex,←ey];exact seam t
  let M:C((Time×Time)⊕(Time×Time),Time×Time):=⟨Sum.elim L R,L.continuous.sumElim R.continuous⟩
  let F:C((Time×Time)⊕(Time×Time),Y):=⟨Sum.elim A B,A.continuous.sumElim B.continuous⟩
  have onto:Function.Surjective M:=by
    rintro ⟨x,y⟩;by_cases lo:2*x.val≤1
    · refine ⟨Sum.inl (⟨2*x.val,by constructor <;> linarith [x.property.1]⟩,y),Prod.ext (Subtype.ext ?_) rfl⟩
      change 2*x.val/2=x.val;ring
    · refine ⟨Sum.inr (⟨2*x.val-1,by constructor <;> linarith [x.property.2]⟩,y),Prod.ext (Subtype.ext ?_) rfl⟩
      change (1+(2*x.val-1))/2=x.val;ring
  have same(s t:(Time×Time)⊕(Time×Time)):M s=M t ↔ F s=F t:=by
    rcases s with s|s <;> rcases t with t|t
    · exact li.eq_iff.trans ai.eq_iff.symm
    · exact cross _ _
    · exact eq_comm.trans ((cross t s).trans eq_comm)
    · exact ri.eq_iff.trans bi.eq_iff.symm
  obtain ⟨Q,qi,point,rng⟩:=faithful_matching_compact_parameter_fibers_induce_a_whole_embedding M F onto same
  refine ⟨Q,qi,fun x=>point (Sum.inl x),fun x=>point (Sum.inr x),rng.trans ?_⟩
  ext y;constructor
  · rintro ⟨x,rfl⟩;rcases x with x|x
    · exact Or.inl (mem_range_self x)
    · exact Or.inr (mem_range_self x)
  · rintro (⟨x,rfl⟩|⟨x,rfl⟩)
    · exact ⟨Sum.inl x,rfl⟩
    · exact ⟨Sum.inr x,rfl⟩
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section
/-- Only the bounded side and its real frontier are parametrized. The complement is
deliberately unconstrained. -/
def stockHasAnIntrinsicMarkedDisk (R:Set Plane):Prop:=
  ∃K:Set Plane,∃H:stockPlaneUnitDisk ≃ₜ K,frontier K=R ∧
  ∀u,(H u).val∈frontier K ↔ u.val∈sphere (0:Plane) 1
theorem an_intrinsic_bounded_marked_disk_is_transportable_by_any_plane_homeomorphism
    {R S:Set Plane}(H:Plane ≃ₜ Plane)(image:H '' R=S)(prev:stockHasAnIntrinsicMarkedDisk R):
    stockHasAnIntrinsicMarkedDisk S:=by
  obtain ⟨K,E,rk,read⟩:=prev
  let L:=H '' K
  let T:=E.trans (H.isEmbedding.homeomorphImage K)
  refine ⟨L,T,?_,?_⟩
  · change frontier (H '' K)=S;rw [←H.image_frontier,rk,image]
  · intro u;change H (E u).val∈frontier (H '' K) ↔ _
    rw [←H.image_frontier]
    have eq: H (E u).val∈H '' frontier K ↔ (E u).val∈frontier K:=by
      constructor
      · rintro ⟨y,hy,e⟩;exact H.injective e ▸ hy
      · intro h;exact ⟨_,h,rfl⟩
    exact eq.trans (read u)
theorem stockHasAnIntrinsicMarkedDisk.bend (D rest:Set Plane)(a b p q:Plane)(dc:Convex ℝ D)(db:Bornology.IsBounded D)
      (ai:a∈interior D)(bi:b∈interior D)(pf:p∈frontier D)(qf:q∈frontier D)
      (outside:∀x∈rest,x∉interior D)
      (prior:stockHasAnIntrinsicMarkedDisk (rest∪segment ℝ a p∪segment ℝ a q)):
      stockHasAnIntrinsicMarkedDisk (rest∪segment ℝ b p∪segment ℝ b q):=by
  obtain ⟨T,_,fix,spokes⟩:=every_convex_support_with_two_interior_stock_centers_gives_an_ambient_spoke_preserving_ear_homeomorphism D dc db a b ai bi
  have unchanged:T '' rest=rest:=by
    ext z;constructor
    · rintro ⟨x,h,rfl⟩;rw [fix x (outside x h)];exact h
    · intro h;exact ⟨z,h,fix z (outside z h)⟩
  have edges(u:Plane)(uf:u∈frontier D):T '' segment ℝ a u=segment ℝ b u:=by
    rw [segment_eq_image' ℝ a u,segment_eq_image' ℝ b u];ext z;constructor
    · rintro ⟨_,⟨t,tm,rfl⟩,rfl⟩;exact ⟨t,tm,(spokes u uf t tm).symm⟩
    · rintro ⟨t,tm,rfl⟩;exact ⟨_,⟨t,tm,rfl⟩,spokes u uf t tm⟩
  apply an_intrinsic_bounded_marked_disk_is_transportable_by_any_plane_homeomorphism T _ prior
  rw [image_union,image_union,unchanged,edges p pf,edges q qf]
theorem finite_original_endpoint_signs_transport_bounded_marked_stock_disk_charts
    {I J:Type*}[Finite I](L:I→Plane→L[ℝ]ℝ)(d:I→ℝ)(nz:∀i,∃v:Plane,L i v=1)(M:ℝ)
    (a b p q:Plane)(ma:‖a‖<M)(mb:‖b‖<M)(mp:‖p‖≤M)(mq:‖q‖≤M)
    (ia:∀i,L i a< d i)(ib:∀i,L i b< d i)(ip:∀i,L i p≤ d i)(iq:∀i,L i q≤ d i)
    (hp:∃i,L i p=d i)(hq:∃i,L i q=d i)(u v:J→Plane)
    (outside:∀j,∃i,d i≤ L i (u j) ∧ d i≤ L i (v j))
    (prior:stockHasAnIntrinsicMarkedDisk ((⋃j,segment ℝ (u j) (v j))∪segment ℝ a p∪segment ℝ a q)):
    stockHasAnIntrinsicMarkedDisk ((⋃j,segment ℝ (u j) (v j))∪segment ℝ b p∪segment ℝ b q):=by
  obtain ⟨kc,kb,inside,strict,excl⟩:=finite_linear_tests_recover_every_topological_ear_support_hypothesis L d nz M
  let K:=stockEarPoly L d M
  have limits(x:Plane)(hm:‖x‖≤M)(all:∀i,L i x≤ d i)(boundary:∃i,L i x=d i):x∈frontier K:=by
    obtain ⟨i,eq⟩:=boundary
    exact ⟨subset_closure ((inside x).mpr ⟨hm,all⟩),excl x ⟨i,eq.ge⟩⟩
  apply stockHasAnIntrinsicMarkedDisk.bend K _ a b p q kc kb (strict a ma ia) (strict b mb ib) (limits p mp ip hp) (limits q mq iq hq) _ prior
  intro z hz
  obtain ⟨j,hj⟩:=mem_iUnion.mp hz
  obtain ⟨i,ui,vi⟩:=outside j
  have hc:Convex ℝ {x:Plane|d i≤ L i x}:=convex_halfSpace_ge (L i).toLinearMap.isLinear _
  exact excl z ⟨i,hc.segment_subset ui vi hj⟩
theorem an_empty_genuine_triangle_bend_transports_the_bounded_material_filling_without_any_exterior_chart
    {J:Type*}[Finite J](p q b:Plane)(np:p∉ segment ℝ q b)(nq:q∉ segment ℝ p b)(u v:J→Plane)
    (edges:∀j,Disjoint (stockEarTriangle p q b) (segment ℝ (u j) (v j)) ∨
      stockOutsideEdgeTouchesOnlyTheMarkedEarEnd p q b (u j) (v j) ∨ stockOutsideEdgeTouchesOnlyTheMarkedEarEnd q p b (u j) (v j))
    (prior:stockHasAnIntrinsicMarkedDisk ((⋃j,segment ℝ (u j) (v j))∪segment ℝ (midpoint ℝ p q) p∪segment ℝ (midpoint ℝ p q) q)):
    stockHasAnIntrinsicMarkedDisk ((⋃j,segment ℝ (u j) (v j))∪segment ℝ b p∪segment ℝ b q):=by
  classical
  choose L h c using fun j=>all_edges_of_any_genuinely_empty_triangular_ear_admit_finite_independently_checkable_endpoint_cuts p q b np nq (u j) (v j) (edges j)
  obtain ⟨P,pq,pb,_,pr⟩:=moving_a_genuine_interior_chord_point_and_its_ear_apex_leaves_a_strict_supporting_line_at_one_chord_end p q b np zero_lt_one le_rfl
  obtain ⟨Q,qp,qb,_,qr⟩:=moving_a_genuine_interior_chord_point_and_its_ear_apex_leaves_a_strict_supporting_line_at_one_chord_end q p b nq zero_lt_one le_rfl
  let a:=midpoint ℝ p q
  have pm:P a<P p:=the_literal_stock_midpoint_satisfies_every_strict_or_half_strict_chord_cut P p q (P p) le_rfl pq.le (Or.inr pq)
  have qm:Q a<Q q:=the_literal_stock_midpoint_satisfies_every_strict_or_half_strict_chord_cut Q p q (Q q) qp.le le_rfl (Or.inl qp)
  let I:=Unit ⊕ Unit ⊕ J
  let N:I→(Plane→L[ℝ]ℝ):=Sum.elim (fun _=>P) (Sum.elim (fun _=>Q) L)
  let T:I→ℝ:=Sum.elim (fun _=>P p) (Sum.elim (fun _=>Q q) h)
  let M:=1+‖a‖+‖b‖+‖p‖+‖q‖
  have bounds:‖a‖<M ∧ ‖b‖<M ∧ ‖p‖≤M ∧ ‖q‖≤M:=by
    dsimp only [M]
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [norm_nonneg a,norm_nonneg b,norm_nonneg p,norm_nonneg q]
  apply finite_original_endpoint_signs_transport_bounded_marked_stock_disk_charts N T _ M a b p q bounds.1 bounds.2.1 bounds.2.2.1 bounds.2.2.2 _ _ _ _ ⟨Sum.inl (),rfl⟩ ⟨Sum.inr (Sum.inl ()),rfl⟩ u v _ prior
  · intro i;rcases i with _|(_|j)
    · exact pr
    · exact qr
    · exact (c j).2.2.2.2.2.2
  · intro i;rcases i with _|(_|j)
    · exact pm
    · exact qm
    · exact (c j).2.2.2.1
  · intro i;rcases i with _|(_|j)
    · exact pb
    · exact qb
    · exact (c j).2.2.1
  · intro i;rcases i with _|(_|j)
    · exact le_rfl
    · exact qp.le
    · exact (c j).1
  · intro i;rcases i with _|(_|j)
    · exact pq.le
    · exact le_rfl
    · exact (c j).2.1
  · intro j;exact ⟨Sum.inr (Sum.inr j),(c j).2.2.2.2.1,(c j).2.2.2.2.2.1⟩
theorem attaching_the_two_true_ear_edges_to_a_bounded_filled_stock_child_preserves_its_intrinsic_marked_disk
    {J:Type*}[Finite J](p q b:Plane)(np:p∉ segment ℝ q b)(nq:q∉ segment ℝ p b)(u v:J→Plane)
    (edges:∀j,Disjoint (stockEarTriangle p q b) (segment ℝ (u j) (v j)) ∨
      stockOutsideEdgeTouchesOnlyTheMarkedEarEnd p q b (u j) (v j) ∨ stockOutsideEdgeTouchesOnlyTheMarkedEarEnd q p b (u j) (v j))
    (prior:stockHasAnIntrinsicMarkedDisk ((⋃j,segment ℝ (u j) (v j))∪segment ℝ p q)):
    stockHasAnIntrinsicMarkedDisk ((⋃j,segment ℝ (u j) (v j))∪segment ℝ b p∪segment ℝ b q):=by
  apply an_empty_genuine_triangle_bend_transports_the_bounded_material_filling_without_any_exterior_chart p q b np nq u v edges
  rwa [the_literal_straight_stock_chord_is_exactly_its_two_closed_midpoint_spokes,←union_assoc] at prior
theorem an_empty_triangle_of_the_literal_stock_polygon_lifts_every_bounded_disk_filling_of_its_true_shorter_child
    {n:ℕ}(x:ℕ→Plane)(N:4≤n)(clean:simpleChartDrawing n x)(A:AffineBasis (Fin 3) ℝ Plane)
    (a0:A 0=x 0)(a1:A 1=x 1)(a2:A 2=x 2)
    (empty:∀k:ℕ,3≤k → k<n → x k∉convexHull ℝ (range A))
    (prior:stockHasAnIntrinsicMarkedDisk (stockPolygonTrace (n-1) (deleteFirstStockEarTip x))):
    stockHasAnIntrinsicMarkedDisk (stockPolygonTrace n x):=by
  let u:Fin (n-2)→Plane:=fun j=>x (j.val+2)
  let v:Fin (n-2)→Plane:=fun j=>x (j.val+2+1)
  let E:=⋃j,segment ℝ (u j) (v j)
  have tail(z:Plane):z∈E ↔ ∃k:ℕ,2≤k ∧ k<n ∧ z∈segment ℝ (x k) (x (k+1)):=by
    simp only [E,mem_iUnion];constructor
    · rintro ⟨j,on⟩;exact ⟨j.val+2,by omega,by omega,on⟩
    · rintro ⟨k,ks,kn,on⟩
      refine ⟨⟨k-2,by omega⟩,?_⟩
      dsimp [u,v];rwa [show k-2+2=k by omega]
  have smaller:stockPolygonTrace (n-1) (deleteFirstStockEarTip x)=E∪segment ℝ (x 0) (x 2):=by
    ext z;constructor
    · rintro ⟨k,kn,on⟩
      by_cases h:k=0
      · subst k;exact Or.inr on
      · left;apply (tail z).mpr;exact ⟨k+1,by omega,by omega,by simpa [deleteFirstStockEarTip,h] using on⟩
    · rintro (rest|chord)
      · obtain ⟨k,ks,kn,on⟩:=(tail z).mp rest
        refine ⟨k-1,by omega,?_⟩
        simpa [deleteFirstStockEarTip,show k-1≠0 by omega,show k-1+1=k by omega,show k≠0 by omega] using on
      · exact ⟨0,by omega,chord⟩
  have bigger:stockPolygonTrace n x=E∪segment ℝ (x 1) (x 0)∪segment ℝ (x 1) (x 2):=by
    rw [segment_symm ℝ (x 1) (x 0)]
    ext z;constructor
    · rintro ⟨k,kn,on⟩
      rcases k with _|k
      · exact Or.inl (Or.inr on)
      rcases k with _|k
      · exact Or.inr on
      exact Or.inl (Or.inl ((tail z).mpr ⟨k+2,by omega,kn,on⟩))
    · rintro ((rest|edge)|edge)
      · obtain ⟨k,_,kn,on⟩:=(tail z).mp rest;exact ⟨k,kn,on⟩
      · exact ⟨0,by omega,edge⟩
      · exact ⟨1,by omega,edge⟩
  have opposite(i j k:Fin 3)(ij:i≠j)(ik:i≠k):A i∉segment ℝ (A j) (A k):=by
    intro on
    have cv:Convex ℝ ((A.coord i) ⁻¹' ({0}:Set ℝ)):=(convex_singleton (𝕜:=ℝ) (0:ℝ)).affine_preimage _
    have h:A.coord i (A i)=0:=cv.segment_subset (A.coord_apply_ne ij) (A.coord_apply_ne ik) on
    rw [A.coord_apply_eq] at h;norm_num at h
  have np:x 0∉segment ℝ (x 2) (x 1):=by rw [←a0,←a1,←a2];exact opposite 0 2 1 (by decide) (by decide)
  have nq:x 2∉segment ℝ (x 0) (x 1):=by rw [←a0,←a1,←a2];exact opposite 2 0 1 (by decide) (by decide)
  rw [bigger]
  apply attaching_the_two_true_ear_edges_to_a_bounded_filled_stock_child_preserves_its_intrinsic_marked_disk (x 0) (x 2) (x 1) np nq u v
  · intro j;exact every_vertex_empty_triangle_of_the_literal_registered_simple_stock_polygon_has_a_valid_full_ear_certificate x N clean A a0 a1 a2 empty (j.val+2) (by omega) (by omega)
  · rwa [smaller] at prior
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section
/-- Two genuine simple child rims of an exposed visible diagonal have disjoint bounded
fillings off that whole marked edge. The rim-arc separation is proved from the original
linear heights. No compatibility of the individual disk charts and no ambient planar
Jordan theorem appear in the hypotheses. -/
theorem two_independent_bounded_filled_stock_child_polygons_intersect_in_exactly_their_entire_common_true_cut
    {n m:ℕ}(x y:ℕ→Plane)(cx:simpleChartDrawing n x)(cy:simpleChartDrawing m y)
    (K L:Set Plane)(H:stockPlaneUnitDisk ≃ₜ K)(J:stockPlaneUnitDisk ≃ₜ L)
    (hk:∀u,(H u).val∈frontier K ↔ u.val∈sphere (0:Plane) 1)
    (hl:∀u,(J u).val∈frontier L ↔ u.val∈sphere (0:Plane) 1)
    (rk:frontier K=stockPolygonTrace n x)(rl:frontier L=stockPolygonTrace m y)
    (same:y 0=x 0)(endV:y (m-1)=x (n-1))
    (cross:stockPolygonTrace n x∩stockPolygonTrace m y⊆segment ℝ (x (n-1)) (x 0))
    (F G:Plane→L[ℝ]ℝ)(v:Plane)(unit:F v=1)
    (mx:∀i:ℕ,i < n → F (x i)≤F (x 0))(my:∀i:ℕ,i < m → F (y i)≤F (y 0))
    (down:F (x (n-1)) < F (x 0))(tangent:G (x (n-1))=G (x 0))
    (xSide:G (x 0) < G (x 1))(ySide:G (y 1) < G (x 0)):
    K ∩ L = segment ℝ (x (n-1)) (x 0):=by
  let D:=segment ℝ (x (n-1)) (x 0)
  have nx:=cx.1;have ny:=cy.1
  have dk:D⊆frontier K:=by
    intro z on;rw [rk];refine ⟨n-1,by omega,?_⟩
    rwa [show n-1+1=n by omega,←cx.2.1]
  have dl:D⊆frontier L:=by
    intro z on;rw [rl];refine ⟨m-1,by omega,?_⟩
    rwa [show m-1+1=m by omega,←cy.2.1,same,endV]
  have kdat:=an_intrinsically_charted_stock_disk_is_compact_with_a_connected_actual_frontier _ H hk
  have ldat:=an_intrinsically_charted_stock_disk_is_compact_with_a_connected_actual_frontier _ J hl
  have kc:=kdat.1.isClosed;have lc:=ldat.1.isClosed
  have dK:D⊆K:=fun _ h=>kc.closure_eq.le (dk h).1
  have dL:D⊆L:=fun _ h=>lc.closure_eq.le (dl h).1
  have ank:IsPreconnected (frontier K \ D):=by rw [rk];exact deleting_a_whole_last_physical_side_from_a_true_simple_stock_polygon_leaves_one_connected_arc x cx
  have anl:IsPreconnected (frontier L \ D):=by rw [rl];change IsPreconnected (stockPolygonTrace m y \ segment ℝ (x (n-1)) (x 0));rw [←same,←endV];exact deleting_a_whole_last_physical_side_from_a_true_simple_stock_polygon_leaves_one_connected_arc y cy
  have nonD:D.Nonempty:=⟨x 0,right_mem_segment ℝ _ _⟩
  have yout:=the_other_side_witness_meets_the_entire_partner_polygonal_rim_away_from_the_shared_chord x y cx cy K kdat.1 (nonD.mono dK) rk F G v unit same mx (x (n-1)) down tangent ySide xSide.le tangent.ge D dK
  have xout:=the_other_side_witness_meets_the_entire_partner_polygonal_rim_away_from_the_shared_chord y x cy cx L ldat.1 (nonD.mono dL) rl F (-G) v unit same.symm my (y (m-1))
    (by simpa only [endV,same] using down) (by simp only [ContinuousLinearMap.neg_apply,endV,same,tangent])
    (by simpa only [ContinuousLinearMap.neg_apply,same,neg_lt_neg_iff] using xSide)
    (by simpa only [ContinuousLinearMap.neg_apply,same,neg_le_neg_iff] using ySide.le)
    (by simp only [ContinuousLinearMap.neg_apply,endV,same,tangent,le_refl]) D dL
  have regular:=every_intrinsic_bounded_marked_stock_disk_is_the_closure_of_its_connected_planar_interior H hk
  exact two_bounded_stock_fillings_join_only_across_their_actual_common_marked_chord K L D kc lc dk dl (by rwa [rk,rl]) ank anl (by simpa only [rk] using xout) (by simpa only [rl] using yout) regular.1 regular.2.ge
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section
/-- Reverse an actually marked cyclic polygon. The seam starts at the same physical mark;
even its first and last incident edges are preserved as literal closed sets. -/
theorem reading_an_entire_marked_simple_stock_polygon_backwards_preserves_simplicity_and_every_edge
    {n:ℕ}(x:ℕ→Plane)(clean:simpleChartDrawing n x):
    let y:=fun i:ℕ=>x (n-i)
    simpleChartDrawing n y ∧ y 0=x 0 ∧
      (∀i:ℕ,i<n → segment ℝ (y i) (y (i+1))=segment ℝ (x (n-(i+1))) (x ((n-(i+1))+1))) ∧
      stockPolygonTrace n y=stockPolygonTrace n x:=by
  dsimp only
  have n3:=clean.1;have cl:=clean.2.1;have di:=clean.2.2.1
  let y:=fun i:ℕ=>x (n-i)
  have ys:y 0=x 0:=by dsimp [y];simpa only [Nat.sub_zero] using cl.symm
  have ye:y n=x 0:=by simp [y]
  have sides(i:ℕ)(iN:i<n):segment ℝ (y i) (y (i+1))=segment ℝ (x (n-(i+1))) (x ((n-(i+1))+1)):=by
    dsimp [y];rw [show n-(i+1)+1=n-i by omega,segment_symm]
  have rev:simpleChartDrawing n y:=by
    refine ⟨n3,ys.trans ye.symm,?_,?_,?_,?_⟩
    · intro i j ij jn
      by_cases zero:i=0
      · subst i;rw [ys];exact di 0 (n-j) (by omega) (by omega)
      · exact (di (n-j) (n-i) (by omega) (by omega)).symm
    · intro i j sep away bound
      rw [sides i (by omega),sides j bound]
      exact (clean.2.2.2.1 (n-(j+1)) (n-(i+1)) (by omega) (by omega) (by omega)).symm
    · intro i bound z first second
      rw [sides i (by omega)] at first
      rw [show i+2=(i+1)+1 by omega,sides (i+1) (by omega)] at second
      let k:=n-(i+2)
      have k1:k+1=n-(i+1):=by dsimp [k];omega
      have k2:k+2=n-(i+1)+1:=by omega
      have second':z∈segment ℝ (x k) (x (k+1)):=second
      have first':z∈segment ℝ (x (k+1)) (x (k+2)):=by rwa [k1,k2]
      have eq:=clean.2.2.2.2.1 k (by dsimp [k];omega) z second' first'
      change z=x (n-(i+1));rwa [←k1]
    · intro z last first
      have last': z∈segment ℝ (y (n-1)) (y ((n-1)+1)):=by simpa only [show n-1+1=n by omega] using last
      rw [sides (n-1) (by omega)] at last'
      rw [sides 0 (by omega)] at first
      have l:z∈segment ℝ (x 0) (x 1):=by simpa only [show n-(n-1+1)=0 by omega,Nat.zero_add] using last'
      have f:z∈segment ℝ (x (n-1)) (x n):=by simpa only [Nat.zero_add,show n-1+1=n by omega] using first
      have e:=clean.2.2.2.2.2 z f l
      rw [ye];exact e.trans cl.symm
  refine ⟨rev,ys,sides,?_⟩
  ext z;constructor
  · rintro ⟨i,hi,on⟩
    refine ⟨n-(i+1),by omega,?_⟩
    rw [←sides i hi];exact on
  · rintro ⟨j,hj,on⟩
    refine ⟨n-(j+1),by omega,?_⟩
    change z∈segment ℝ (y _) (y _)
    rw [sides _ (by omega),show n-(n-(j+1)+1)=j by omega]
    exact on
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section
/-- A nonneighbor visible from the apex of a genuine support triangle is strictly between the
directions of both incident material edges. This explicitly constructs the transverse normal,
even if the chosen mark is on the triangle base and the drawing has collinear subdivisions. -/
theorem an_actual_nonneighbor_inside_a_genuine_stock_tip_has_a_strict_opposite_bank_probe
    {n:ℕ}(x:ℕ→Plane)(clean:simpleChartDrawing n x)(A:AffineBasis (Fin 3) ℝ Plane)
    (a0:A 0=x 0)(a1:A 1=x 1)(a2:A 2=x 2){k:ℕ}(lo:3≤k)(hi:k<n)(ins:x k∈convexHull ℝ (range A)):
    ∃G:Plane→L[ℝ]ℝ,G (x k)=G (x 1) ∧ G (x 0)<G (x 1) ∧ G (x 1)<G (x 2):=by
  have pos:∀i,0≤A.coord i (x k):=by rwa [A.convexHull_eq_nonneg_coord] at ins
  have tot:=A.sum_coord_apply_eq_one (x k)
  have plc:=A.linear_combination_coord_eq_self (x k)
  simp only [Fin.sum_univ_three] at tot plc
  have p0:0<A.coord 0 (x k):=by
    by_contra! h
    have e:A.coord 0 (x k)=0:=le_antisymm h (pos _)
    have on:x k∈segment ℝ (x 1) (x 2):=by
      refine ⟨A.coord 1 (x k),A.coord 2 (x k),pos _,pos _,by linarith,?_⟩
      simpa only [e,zero_smul,zero_add,a1,a2] using plc
    have bad:=every_true_stock_polygon_mark_on_an_original_edge_is_one_of_its_real_incident_ends x clean hi (j:=1) (by omega) on;omega
  have p2:0<A.coord 2 (x k):=by
    by_contra! h
    have e:A.coord 2 (x k)=0:=le_antisymm h (pos _)
    have on:x k∈segment ℝ (x 0) (x 1):=by
      refine ⟨A.coord 0 (x k),A.coord 1 (x k),pos _,pos _,by linarith,?_⟩
      simpa only [e,zero_smul,add_zero,a0,a1] using plc
    have bad:=every_true_stock_polygon_mark_on_an_original_edge_is_one_of_its_real_incident_ends x clean hi (j:=0) (by omega) on;omega
  let G:Plane→L[ℝ]ℝ:=(A.coord 0 (x k)) • (A.coord 2).linear.toContinuousLinearMap -
    (A.coord 2 (x k)) • (A.coord 0).linear.toContinuousLinearMap
  have read(i:Fin 3)(y:Plane):((A.coord i).linear.toContinuousLinearMap) y=A.coord i y-A.coord i 0:=by
    change (A.coord i).linear y=_;simpa only [vsub_eq_sub,sub_zero] using (A.coord i).linearMap_vsub y (0:Plane)
  have eval(y:Plane):G y=A.coord 0 (x k)*(A.coord 2 y-A.coord 2 0)-A.coord 2 (x k)*(A.coord 0 y-A.coord 0 0):=by
    change A.coord 0 (x k)*((A.coord 2).linear.toContinuousLinearMap) y-A.coord 2 (x k)*((A.coord 0).linear.toContinuousLinearMap) y= _
    rw [read,read]
  have zero {i j:Fin 3}(h:i≠j):A.coord i (A j)=0:=A.coord_apply_ne h
  refine ⟨G,?_,?_,?_⟩
  · rw [eval,eval,←a1,zero (by decide : (2:Fin 3)≠1),zero (by decide : (0:Fin 3)≠1)];ring
  · rw [eval,eval,←a0,←a1,zero (by decide : (2:Fin 3)≠0),zero (by decide : (2:Fin 3)≠1),zero (by decide : (0:Fin 3)≠1),A.coord_apply_eq];linarith
  · rw [eval,eval,←a1,←a2,zero (by decide : (2:Fin 3)≠1),zero (by decide : (0:Fin 3)≠1),zero (by decide : (0:Fin 3)≠2),A.coord_apply_eq];linarith
theorem a_marked_ray_in_a_true_cut_plane_misses_all_of_each_strict_incident_side_except_the_shared_tip
    (G:Plane→L[ℝ]ℝ)(b d q:Plane)(bd:b≠d)(tangent:G b=G d)(side:G q≠G b):
    Disjoint (openSegment ℝ b d) (segment ℝ b q):=by
  apply disjoint_left.mpr
  intro z middle incident
  have hyper:Convex ℝ (G ⁻¹' ({G b}:Set ℝ)):=(convex_singleton _).linear_preimage G.toLinearMap
  have flat:G z=G b:=hyper.segment_subset rfl tangent.symm (openSegment_subset_segment _ _ _ middle)
  obtain ⟨a,t,_,t0,total,eq⟩:=incident
  have val:=congrArg G eq
  simp only [map_add,map_smul,smul_eq_mul,flat] at val
  have prod:t*(G q-G b)=0:=by nlinarith [congrArg (fun u:ℝ=>u*G b) total]
  have tz:t=0:= (mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr side)
  have az:a=1:=by linarith
  have bz:b=z:=by simpa only [az,tz,one_smul,zero_smul,add_zero] using eq
  exact bd (left_mem_openSegment_iff.mp (bz.symm ▸ middle))
theorem a_nonempty_true_exposed_stock_triangle_has_a_visible_whole_loop_diagonal_with_two_strict_original_edge_banks
    {n:ℕ}(x:ℕ→Plane)(clean:simpleChartDrawing n x)(A:AffineBasis (Fin 3) ℝ Plane)
    (a0:A 0=x 0)(a1:A 1=x 1)(a2:A 2=x 2)
    (inside:∃k:ℕ,3≤k ∧ k<n ∧ x k∈convexHull ℝ (range A)):
    ∃k:ℕ,3≤k ∧ k<n ∧ ∃G:Plane→L[ℝ]ℝ,G (x k)=G (x 1) ∧ G (x 0)<G (x 1) ∧ G (x 1)<G (x 2) ∧
      Disjoint (openSegment ℝ (x 1) (x k)) (stockPolygonTrace n x):=by
  have copy:=inside
  obtain ⟨h,hh,hn,_⟩:=copy
  obtain ⟨k,lo,hi,ins,away⟩:=a_nonempty_actual_stock_ear_triangle_selects_an_actual_non_neighboring_visible_mark x (by omega) clean A a0 a1 a2 inside
  obtain ⟨G,tan,left,right⟩:=an_actual_nonneighbor_inside_a_genuine_stock_tip_has_a_strict_opposite_bank_probe x clean A a0 a1 a2 lo hi ins
  have bd:x 1≠x k:=clean.2.2.1 1 k (by omega) hi
  refine ⟨k,lo,hi,G,tan,left,right,disjoint_left.mpr ?_⟩
  intro z mid sh;obtain ⟨j,jn,side⟩:=sh
  rcases Nat.eq_zero_or_pos j with rfl|jp
  · rw [segment_symm] at side
    exact disjoint_left.mp (a_marked_ray_in_a_true_cut_plane_misses_all_of_each_strict_incident_side_except_the_shared_tip G _ _ _ bd tan.symm left.ne) mid side
  · by_cases eq:j=1
    · subst j;exact disjoint_left.mp (a_marked_ray_in_a_true_cut_plane_misses_all_of_each_strict_incident_side_except_the_shared_tip G _ _ _ bd tan.symm right.ne') mid side
    · exact disjoint_left.mp (away j (by omega) jn) mid side
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section
theorem the_literal_trace_of_the_cut_child_is_its_old_edge_chain_plus_the_one_marked_diagonal
    (x:ℕ→Plane){k:ℕ}(k2:2≤k):
    stockPolygonTrace (k+1) (stockCloseActualPrefix x k)=stockFiniteSegmentChain x k ∪ segment ℝ (x 0) (x k):=by
  let y:=stockCloseActualPrefix x k
  have old(j:ℕ)(jk:j≤k):y j=x j:=if_pos jk
  have endV:y (k+1)=x 0:=if_neg (by omega)
  ext z;constructor
  · rintro ⟨j,jk,mem⟩
    change z∈segment ℝ (y j) (y (j+1)) at mem
    by_cases last:j=k
    · subst j;rw [old k le_rfl,endV,segment_symm] at mem;exact Or.inr mem
    · left;right;refine ⟨j,by omega,?_⟩;simpa only [old j (by omega),old (j+1) (by omega)] using mem
  · rintro ((eq|⟨j,jk,on⟩)|chord)
    · refine ⟨0,by omega,?_⟩
      change z∈segment ℝ (y 0) (y 1)
      rw [eq,old 0 (by omega),old 1 (by omega)];exact left_mem_segment _ _ _
    · refine ⟨j,by omega,?_⟩;change z∈segment ℝ (y j) (y (j+1))
      rwa [old j (by omega),old (j+1) (by omega)]
    · refine ⟨k,by omega,?_⟩;change z∈segment ℝ (y k) (y (k+1))
      rwa [old k le_rfl,endV,segment_symm]
/-- Complementary consecutive material subchains of the genuine original polygon meet
in exactly their two ends. This includes the actual last-to-first seam. -/
theorem the_two_cut_material_subchains_have_no_geometric_intersection_beyond_their_shared_marks
    {n:ℕ}(x:ℕ→Plane)(clean:simpleChartDrawing n x){k:ℕ}(k2:2≤k)(far:k+2≤n):
    stockFiniteSegmentChain x k ∩ stockFiniteSegmentChain (fun j=>x (k+j)) (n-k)={x 0,x k}:=by
  have old:=clean
  obtain ⟨_,cls,vert,dis,adj,seam⟩:=clean
  ext z;constructor
  · rintro ⟨(rfl|⟨i,ik,on⟩),other⟩
    · exact mem_insert _ _
    · rcases other with eq|⟨j,jk,v⟩
      · exact Or.inr (Set.mem_singleton_iff.mpr (by simpa only [Nat.add_zero] using eq))
      · change z∈segment ℝ (x (k+j)) (x (k+(j+1))) at v
        have v':z∈segment ℝ (x (k+j)) (x ((k+j)+1)):=by simpa only [Nat.add_assoc] using v
        by_cases touch:i+1=k+j
        · have ie:i+1=k:=by omega
          rw [←touch] at v'
          exact Or.inr ((adj i (by omega) z on v').trans (congrArg x ie))
        by_cases wrap:i=0∧(k+j)+1=n
        · obtain ⟨rfl,e⟩:=wrap
          have tail:z∈segment ℝ (x (n-1)) (x n):=by rw [show n-1=k+j by omega,←e];exact v'
          have h:=seam z tail on
          exact Or.inl (h.trans cls.symm)
        · exact False.elim (disjoint_left.mp (dis i (k+j) (by omega) (by omega) (by omega)) on v')
  · rintro (rfl|endV)
    · refine ⟨Or.inl rfl,Or.inr ⟨n-k-1,by omega,?_⟩⟩
      change x 0∈segment ℝ (x (k+(n-k-1))) (x (k+(n-k-1+1)))
      rw [show k+(n-k-1+1)=n by omega,cls];exact right_mem_segment _ _ _
    · have eq:z=x k:=endV;rw [eq]
      exact ⟨(an_entire_finite_original_stock_edge_chain_is_connected_including_both_end_marks x k).2,Or.inl (by simp)⟩
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section
/-- Turn the two actual halves of a visible material diagonal toward the same endpoints,
rather than supposing that the independently produced child disks have compatible rims. -/
theorem cutting_a_true_simple_stock_polygon_at_a_visible_nonadjacent_mark_yields_two_smaller_simple_rims_meeting_in_the_exact_diagonal
    {n:ℕ}(x:ℕ→Plane)(cx:simpleChartDrawing n x){k:ℕ}(k2:2≤k)(far:k+2≤n)
    (vis:Disjoint (openSegment ℝ (x 0) (x k)) (stockPolygonTrace n x)):
    let r:=fun i:ℕ=>x (n-i)
    let p:=stockCloseActualPrefix x k
    let q:=stockCloseActualPrefix r (n-k)
    simpleChartDrawing (k+1) p ∧ simpleChartDrawing (n-k+1) q ∧
      stockPolygonTrace (k+1) p ∩ stockPolygonTrace (n-k+1) q=segment ℝ (x 0) (x k) ∧
      stockPolygonTrace (k+1) p ∪ stockPolygonTrace (n-k+1) q=stockPolygonTrace n x ∪ segment ℝ (x 0) (x k):=by
  let r:=fun i:ℕ=>x (n-i)
  have old:=cx
  obtain ⟨rc,rs,sides,trace⟩:=reading_an_entire_marked_simple_stock_polygon_backwards_preserves_simplicity_and_every_edge x cx
  have rs':r 0=x 0:=rs;have re:r (n-k)=x k:=by dsimp [r];rw [show n-(n-k)=k by omega]
  have rv:Disjoint (openSegment ℝ (r 0) (r (n-k))) (stockPolygonTrace n r):=by rwa [rs',re,trace]
  have mk {v:ℕ→Plane}(cv:simpleChartDrawing n v){j:ℕ}(j2:2≤j)(jf:j+2≤n)
      (avoid:Disjoint (openSegment ℝ (v 0) (v j)) (stockPolygonTrace n v)):
      simpleChartDrawing (j+1) (stockCloseActualPrefix v j):=by
    apply every_true_visible_diagonal_cut_produces_a_smaller_simple_original_stock_subpolygon v cv j2 jf
    intro i ij
    have su:segment ℝ (v i) (v (i+1))⊆stockPolygonTrace n v:=fun z hz=>⟨i,by omega,hz⟩
    exact avoid.mono_right su
  refine ⟨mk cx k2 far vis,mk rc (by omega) (by omega) rv,?_⟩
  have rest:stockFiniteSegmentChain r (n-k)=stockFiniteSegmentChain (fun j=>x (k+j)) (n-k):=by
    ext z;constructor
    · rintro (eq|⟨i,ii,on⟩)
      · rw [eq,rs'];refine Or.inr ⟨n-k-1,by omega,?_⟩
        change x 0∈segment ℝ (x _) (x _)
        rw [show k+(n-k-1+1)=n by omega,cx.2.1];exact right_mem_segment _ _ _
      · right;refine ⟨n-(i+1)-k,by omega,?_⟩
        rw [sides i (by omega)] at on
        change z∈segment ℝ (x _) (x _)
        simpa only [show k+(n-(i+1)-k)=n-(i+1) by omega,show k+(n-(i+1)-k+1)=n-(i+1)+1 by omega] using on
    · rintro (eq|⟨j,jj,on⟩)
      · have zK:z=x k:=by simpa only [Nat.add_zero] using eq
        rw [zK,←re];exact (an_entire_finite_original_stock_edge_chain_is_connected_including_both_end_marks r _).2
      · right;refine ⟨n-(k+j+1),by omega,?_⟩
        rw [sides _ (by omega)]
        change z∈segment ℝ (x (k+j)) (x (k+(j+1))) at on
        rw [show n-(n-(k+j+1)+1)=k+j by omega]
        simpa only [Nat.add_assoc] using on
  let A:=stockFiniteSegmentChain x k;let B:=stockFiniteSegmentChain (fun j=>x (k+j)) (n-k)
  have oldUnion:A∪ B=stockPolygonTrace n x:=by
    ext z;constructor
    · rintro ((eq|⟨j,jj,on⟩)|(eq|⟨i,ii,on⟩))
      · exact ⟨0,by omega,eq.symm ▸ left_mem_segment _ _ _⟩
      · exact ⟨j,by omega,on⟩
      · exact ⟨k,by omega,by simpa only [eq,Nat.add_zero] using (left_mem_segment ℝ (x k) (x (k+1)))⟩
      · exact ⟨k+i,by omega,by simpa only [Nat.add_assoc] using on⟩
    · rintro ⟨j,jj,on⟩
      by_cases jk:j<k
      · exact Or.inl (Or.inr ⟨j,jk,on⟩)
      · refine Or.inr (Or.inr ⟨j-k,by omega,?_⟩);change z∈segment ℝ (x _) (x _)
        simpa only [show k+(j-k)=j by omega,show k+(j-k+1)=j+1 by omega] using on
  have short:A ∩ B⊆segment ℝ (x 0) (x k):=by
    rw [show A ∩ B={x 0,x k} from the_two_cut_material_subchains_have_no_geometric_intersection_beyond_their_shared_marks x cx k2 far]
    rintro z (rfl|eq)
    · exact left_mem_segment _ _ _
    · have e:z=x k:=eq;rw [e];exact right_mem_segment _ _ _
  change (stockPolygonTrace (k+1) (stockCloseActualPrefix x k) ∩ stockPolygonTrace (n-k+1) (stockCloseActualPrefix r (n-k))=_) ∧ _
  rw [the_literal_trace_of_the_cut_child_is_its_old_edge_chain_plus_the_one_marked_diagonal x k2,
    the_literal_trace_of_the_cut_child_is_its_old_edge_chain_plus_the_one_marked_diagonal r (by omega),rs',re,rest]
  constructor
  · ext z;constructor
    · rintro ⟨a|on,b|on⟩
      · exact short ⟨a,b⟩
      · exact on
      · exact on
      · exact on
    · intro h;exact ⟨Or.inr h,Or.inr h⟩
  · rw [←oldUnion];ext z;change (z∈A∨_)∨(z∈B∨_) ↔ (z∈A∨z∈B)∨_;tauto
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section
/-- All compatibility of two independent fillings of the actual children of a visible
material diagonal follows from the one original marked polygon. The child charts do not
refer to each other, and no global Schoenflies extension or outside connectedness is used. -/
theorem every_two_independent_disk_fillings_of_the_true_opposite_children_of_a_marked_stock_diagonal_meet_in_its_whole_chord_only
    {n:ℕ}(x:ℕ→Plane)(cx:simpleChartDrawing n x){k:ℕ}(k2:2≤k)(far:k+2≤n)
    (F G:Plane→L[ℝ]ℝ)(v:Plane)(unit:F v=1)(maxi:∀i:ℕ,i<n → F (x i)≤F (x 0))
    (deep:F (x k) < F (x 0))(flat:G (x k)=G (x 0))
    (right:G (x 0) < G (x 1))(left:G (x (n-1)) < G (x 0))
    (vis:Disjoint (openSegment ℝ (x 0) (x k)) (stockPolygonTrace n x))
    (K L:Set Plane)(H:stockPlaneUnitDisk ≃ₜ K)(J:stockPlaneUnitDisk ≃ₜ L)
    (hk:∀u,(H u).val∈frontier K ↔ u.val∈sphere (0:Plane) 1)
    (hl:∀u,(J u).val∈frontier L ↔ u.val∈sphere (0:Plane) 1)
    (kr:frontier K=stockPolygonTrace (k+1) (stockCloseActualPrefix x k))
    (lr:frontier L=stockPolygonTrace (n-k+1) (stockCloseActualPrefix (fun i=>x (n-i)) (n-k))):
    K∩L=segment ℝ (x 0) (x k):=by
  let r:= fun i:ℕ=>x (n-i)
  let p:=stockCloseActualPrefix x k;let q:=stockCloseActualPrefix r (n-k)
  obtain ⟨pc,qc,rimJoin,_⟩:=cutting_a_true_simple_stock_polygon_at_a_visible_nonadjacent_mark_yields_two_smaller_simple_rims_meeting_in_the_exact_diagonal x cx k2 far vis
  have pRead(i:ℕ)(hi:i≤k):p i=x i:=if_pos hi
  have qRead(i:ℕ)(hi:i≤n-k):q i=x (n-i):=if_pos hi
  have p0:p 0=x 0:=pRead 0 (by omega)
  have q0:q 0=x 0:=by rw [qRead 0 (by omega),Nat.sub_zero,←cx.2.1]
  have pk:p (k+1-1)=x k:=by rw [show k+1-1=k by omega,pRead k le_rfl]
  have qk:q (n-k+1-1)=x k:=by rw [show n-k+1-1=n-k by omega,qRead (n-k) le_rfl,show n-(n-k)=k by omega]
  have capP(i:ℕ)(hi:i<k+1):F (p i)≤F (p 0):=by rw [pRead i (by omega),p0];exact maxi i (by omega)
  have capQ(i:ℕ)(hi:i<n-k+1):F (q i)≤F (q 0):=by
    by_cases zero:i=0
    · subst i;exact le_rfl
    · rw [qRead i (by omega),q0];exact maxi _ (by omega)
  have cross:stockPolygonTrace (k+1) p ∩ stockPolygonTrace (n-k+1) q⊆segment ℝ (p (k+1-1)) (p 0):=by
    rw [pk,p0,segment_symm];exact rimJoin.le
  have eq:=two_independent_bounded_filled_stock_child_polygons_intersect_in_exactly_their_entire_common_true_cut p q pc qc K L H J hk hl kr lr (q0.trans p0.symm) (qk.trans pk.symm) cross F G v unit capP capQ
    (by simpa only [pk,p0] using deep) (by simpa only [pk,p0] using flat)
    (by simpa only [p0,pRead 1 (by omega)] using right) (by simpa only [p0,qRead 1 (by omega)] using left)
  rwa [pk,p0,segment_symm] at eq
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section
theorem any_certified_ambient_polygon_ear_rim_in_particular_bounds_a_genuine_marked_disk
    {S:Set Plane}(c:FiniteCertifiedStockPolygonEars S):stockHasAnIntrinsicMarkedDisk S:=by
  obtain ⟨H,eq⟩:=any_finite_actual_ear_certificate_constructs_a_global_ambient_homeomorphism_with_the_exact_polygon_as_rim c
  apply an_intrinsic_bounded_marked_disk_is_transportable_by_any_plane_homeomorphism H eq
  refine ⟨closedBall (0:Plane) 1,Homeomorph.refl _,?_,?_⟩
  · exact frontier_closedBall (0:Plane) one_ne_zero
  · intro u;rw [frontier_closedBall (0:Plane) one_ne_zero];rfl
/-- All nonlinear ear-selection obligations have been discharged: it only remains to
paste two bounded filled children along their common registered physical chord. Every
case of the induction now has an actual strictly smaller stock polygon as its input. -/
theorem one_bounded_true_cut_pasting_law_suffices_for_intrinsic_disks_for_every_finite_marked_stock_polygon
    (glue:∀(n:ℕ)(x:ℕ→Plane)(cx:simpleChartDrawing n x)(k:ℕ),2≤k → k+2≤n →
       ∀(F G:Plane→L[ℝ]ℝ)(v:Plane),F v=1 → (∀i:ℕ,i<n → F (x i)≤F (x 0)) →
       F (x k) < F (x 0) → G (x k)=G (x 0) → G (x 0) < G (x 1) → G (x (n-1)) < G (x 0) →
       Disjoint (openSegment ℝ (x 0) (x k)) (stockPolygonTrace n x) →
       stockHasAnIntrinsicMarkedDisk (stockPolygonTrace (k+1) (stockCloseActualPrefix x k)) →
       stockHasAnIntrinsicMarkedDisk (stockPolygonTrace (n-k+1) (stockCloseActualPrefix (fun i=>x (n-i)) (n-k))) →
       stockHasAnIntrinsicMarkedDisk (stockPolygonTrace n x)):
    ∀(n:ℕ)(x:ℕ→Plane),simpleChartDrawing n x → stockHasAnIntrinsicMarkedDisk (stockPolygonTrace n x):=by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x cx
    have n3:=cx.1
    by_cases three:n=3
    · subst n
      exact any_certified_ambient_polygon_ear_rim_in_particular_bounds_a_genuine_marked_disk (the_literal_registered_three_edge_circuit_is_an_ambient_planar_disk_rim x cx)
    have N:4≤n:=by omega
    obtain ⟨y,cy,same,F,v,unit,strict⟩:=every_finite_original_simple_stock_polygon_has_a_cyclic_presentation_with_a_strict_support_vertex x cx
    rw [←same]
    by_cases flat:Collinear ℝ ({y 0,y 1,y 2}:Set Plane)
    · obtain ⟨sm,ss⟩:=erasing_a_collinear_consecutive_mark_of_any_genuine_stock_rim_preserves_its_whole_simple_trace y N cy flat
      rw [←ss];exact ih _ (by omega) _ sm
    let j:Fin 3→Plane:=![y 0,y 1,y 2]
    have ai:AffineIndependent ℝ j:=affineIndependent_iff_not_collinear_set.mpr flat
    have top:affineSpan ℝ (range j)=⊤:=ai.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [OMA.S_mo_395834.Plane,finrank_euclideanSpace_fin])
    let A:AffineBasis (Fin 3) ℝ Plane:=⟨j,ai,top⟩
    by_cases interiorMark:∃k:ℕ,3≤k ∧ k<n ∧ y k∈convexHull ℝ (range A)
    · obtain ⟨k,lo,hi,G,tan,neg,pos,free⟩:=a_nonempty_true_exposed_stock_triangle_has_a_visible_whole_loop_diagonal_with_two_strict_original_edge_banks y cy A rfl rfl rfl interiorMark
      let z:= fun i:ℕ=>y ((1+i)%n)
      obtain ⟨cz,tr⟩:=arbitrary_cyclic_start_of_a_genuine_simple_stock_rim_keeps_both_its_real_trace_and_simplicity y cy 1
      have z0:z 0=y 1:=by simp [z,Nat.mod_eq_of_lt (by omega:1<n)]
      have z1:z 1=y 2:=by simp [z,Nat.mod_eq_of_lt (by omega:2<n)]
      have zL:z (n-1)=y 0:=by simp [z,show 1+(n-1)=n by omega]
      have zk:z (k-1)=y k:=by simp [z,show 1+(k-1)=k by omega,Nat.mod_eq_of_lt hi]
      have cz':simpleChartDrawing n z:=cz
      have vis:Disjoint (openSegment ℝ (z 0) (z (k-1))) (stockPolygonTrace n z):=by rwa [z0,zk,tr]
      have children:=cutting_a_true_simple_stock_polygon_at_a_visible_nonadjacent_mark_yields_two_smaller_simple_rims_meeting_in_the_exact_diagonal z cz' (k:=k-1) (by omega) (by omega) vis
      have fm(i:ℕ)(b:i<n):F (z i)≤F (z 0):=by
        rw [z0];change F (y ((1+i)%n))≤_
        by_cases e:(1+i)%n=1
        · rw [e]
        · exact (strict _ (Nat.mod_lt _ (by omega)) e).le
      rw [←tr]
      apply glue n z cz' (k-1) (by omega) (by omega) F G v unit fm
        (by rw [zk,z0];exact strict k hi (by omega)) (by rwa [zk,z0])
        (by rwa [z0,z1]) (by rwa [zL,z0]) vis
      · exact ih _ (by omega) _ children.1
      · exact ih _ (by omega) _ children.2.1
    · push_neg at interiorMark
      have short:=deleting_a_true_vertex_empty_nonflat_ear_gives_a_smaller_genuine_simple_stock_polygon_and_exact_chart_lift y N cy A rfl rfl rfl interiorMark
      exact an_empty_triangle_of_the_literal_stock_polygon_lifts_every_bounded_disk_filling_of_its_true_shorter_child y N cy A rfl rfl rfl interiorMark (ih _ (by omega) _ short.1)
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section
/-- At every internal chord point the two sides of a tiny neighborhood are connected and
have no remaining rim. Each must be occupied, and by a different regular-closed child.
Consequently a true interior point of the diagonal disappears from the glued frontier. -/
theorem a_two_sided_true_polygonal_chord_neighborhood_is_interior_to_the_glued_material_cells
   {X:Type*}[TopologicalSpace X](K L D W A B:Set X)(kc:IsClosed K)(lc:IsClosed L)
   (joint:K∩L=D)(dk:D⊆frontier K)(dl:D⊆frontier L)
   (denseK:K⊆closure (interior K))(denseL:L⊆closure (interior L))
   {x:X}(inD:x∈D)(nb:W∈𝓝 x)(cover:W⊆D∪(A∪B))
   (aCon:IsPreconnected A)(bCon:IsPreconnected B)
   (ak:Disjoint A (frontier K))(al:Disjoint A (frontier L))
   (bk:Disjoint B (frontier K))(bl:Disjoint B (frontier L)):x∈interior (K∪L):=by
  have xkl:x∈K∩L:=joint.symm ▸ inD
  have hit {S:Set X}(xs:x∈S)(dense:S⊆closure (interior S))(ds:D⊆frontier S):
      ∃u∈interior S,u∈A∨u∈B:=by
    obtain ⟨u,uw,us⟩:=(mem_closure_iff_nhds.mp (dense xs)) W nb
    refine ⟨u,us,?_⟩
    rcases cover uw with ud|side
    · exact False.elim ((ds ud).2 us)
    · exact side
  have force {S T:Set X}(cs:IsClosed S)(ct:IsPreconnected T)(di:Disjoint T (frontier S))
      {u:X}(us:u∈interior S)(ut:u∈T):T⊆interior S:=by
    rcases connected_material_chart_set_missing_a_closed_rim_lies_on_one_side ct cs di with ins|out
    · exact ins
    · exact False.elim (out ut (interior_subset us))
  have no {y:X}(a:y∈interior K)(b:y∈interior L):False:=by
    have d:y∈D:=joint ▸ (show y∈K∩L from ⟨interior_subset a,interior_subset b⟩)
    exact (dk d).2 a
  obtain ⟨u,uk,us⟩:=hit xkl.1 denseK dk
  obtain ⟨v,vl,vs⟩:=hit xkl.2 denseL dl
  have all:A∪B⊆K∪L:=by
    rcases us with ua|ub <;> rcases vs with va|vb
    · exact False.elim (no (force kc aCon ak uk ua va) vl)
    · exact union_subset_union (fun _ z=>interior_subset (force kc aCon ak uk ua z)) (fun _ z=>interior_subset (force lc bCon bl vl vb z))
    · intro z hz;rcases hz with za|zb
      · exact Or.inr (interior_subset (force lc aCon al vl va za))
      · exact Or.inl (interior_subset (force kc bCon bk uk ub zb))
    · exact False.elim (no (force kc bCon bk uk ub vb) vl)
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset nb
  intro y yw
  rcases cover yw with yd|side
  · have kl:y∈K∩L:=joint.symm ▸ yd
    exact Or.inl kl.1
  · exact all side
/-- Gluing across the full chord preserves regular closedness and gives the prescribed
frontier once the open diagonal is interior. Only endpoints that arise as limits of the
unchanged genuine rim arcs survive. No invariance-of-domain or outside-disk assumption. -/
theorem glued_bounded_material_disks_have_exactly_the_remaining_outer_arcs_as_frontier
    {X:Type*}[TopologicalSpace X](K L D:Set X)(kc:IsClosed K)(lc:IsClosed L)(common:K∩L=D)
    (kd:D⊆frontier K)(ld:D⊆frontier L)(regK:K⊆closure (interior K))(regL:L⊆closure (interior L))
    (seam:∀x∈D,x∈interior (K∪L) ∨ x∈closure ((frontier K \ D)∪(frontier L \ D))):
    frontier (K∪L)=closure ((frontier K \ D)∪(frontier L \ D)) ∧ K∪L⊆closure (interior (K∪L)):=by
  have kin:frontier K⊆K:=by intro x h;exact kc.closure_eq ▸ h.1
  have lin:frontier L⊆L:=by intro x h;exact lc.closure_eq ▸ h.1
  have outer {A B:Set X}(bc:IsClosed B){x:X}(fr:x∈frontier A)(n:x∉B):x∈frontier (A∪B):=by
    refine ⟨closure_mono subset_union_left fr.1,?_⟩
    intro hi
    have h: A∪B∈𝓝 x:=mem_interior_iff_mem_nhds.mp hi
    have nb:Bᶜ∈𝓝 x:=bc.isOpen_compl.mem_nhds n
    apply fr.2;apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [h,nb] with y mem nm
    exact mem.elim id (fun b=>False.elim (nm b))
  have out:(frontier K \ D)∪(frontier L \ D)⊆frontier (K∪L):=by
    intro x h;rcases h with k|l
    · apply outer lc k.1;intro lx;apply k.2;rw [←common];exact ⟨kin k.1,lx⟩
    · rw [union_comm];apply outer kc l.1;intro kx;apply l.2;rw [←common];exact ⟨kx,lin l.1⟩
  refine ⟨Subset.antisymm ?_ (closure_minimal out isClosed_frontier),?_⟩
  · intro x xb
    by_cases xd:x∈D
    · exact (seam x xd).resolve_left xb.2
    · have h:x∈K∪L:=(kc.union lc).closure_eq ▸ xb.1
      apply subset_closure
      rcases h with xm|xm
      · exact Or.inl ⟨⟨subset_closure xm,fun hi=>xb.2 (interior_mono subset_union_left hi)⟩,xd⟩
      · exact Or.inr ⟨⟨subset_closure xm,fun hi=>xb.2 (interior_mono subset_union_right hi)⟩,xd⟩
  · intro x h;rcases h with k|l
    · exact closure_mono (interior_mono subset_union_left) (regK k)
    · exact closure_mono (interior_mono subset_union_right) (regL l)
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section
/-- A genuine internal point of the physical chord has a whole material neighborhood
inside the union of two regular closed disks, if all other marked boundary arcs avoid it.
The two usable complementary sectors are derived here in the actual Euclidean plane. -/
theorem every_interior_point_of_the_true_visible_diagonal_is_an_interior_point_of_the_glued_planar_material
    (A:AffineBasis (Fin 3) ℝ Plane)(K L T:Set Plane)(tc:IsClosed T)(kc:IsClosed K)(lc:IsClosed L)
    (joint:K∩L=segment ℝ (A 0) (A 1))(kd:segment ℝ (A 0) (A 1)⊆frontier K)
    (ld:segment ℝ (A 0) (A 1)⊆frontier L)(regK:K⊆closure (interior K))(regL:L⊆closure (interior L))
    (all:frontier K∪frontier L⊆T∪segment ℝ (A 0) (A 1)) (clear:Disjoint (openSegment ℝ (A 0) (A 1)) T):
    openSegment ℝ (A 0) (A 1) ⊆ interior (K∪L):=by
  intro z hz
  let D:=segment ℝ (A 0) (A 1)
  have out:z∉T:=fun h=>disjoint_left.mp clear hz h
  obtain ⟨t,tm,hz'⟩:=(openSegment_eq_image_lineMap ℝ (A 0) (A 1) ▸ hz)
  have h0:(0:ℝ)<A.coord 0 z:=by
    rw [←hz',(A.coord 0).apply_lineMap,A.coord_apply_eq,A.coord_apply_ne (by decide:(0:Fin 3)≠1),AffineMap.lineMap_apply_module]
    simp only [smul_eq_mul,mul_one,mul_zero,add_zero];linarith [tm.2]
  have h1:(0:ℝ)<A.coord 1 z:=by
    rw [←hz',(A.coord 1).apply_lineMap,A.coord_apply_eq,A.coord_apply_ne (by decide:(1:Fin 3)≠0),AffineMap.lineMap_apply_module]
    simpa only [smul_eq_mul,mul_one,mul_zero,zero_add] using tm.1
  let good: Set Plane:={y|0<A.coord 0 y}∩{y|0<A.coord 1 y}∩Tᶜ
  have gOpen:IsOpen good:=((isOpen_lt continuous_const (A.coord 0).continuous_of_finiteDimensional).inter
    (isOpen_lt continuous_const (A.coord 1).continuous_of_finiteDimensional)).inter tc.isOpen_compl
  obtain ⟨r,rp,small⟩:=Metric.mem_nhds_iff.mp (gOpen.mem_nhds (show z∈good from ⟨⟨h0,h1⟩,out⟩))
  let G:Plane→L[ℝ]ℝ:=(A.coord 2).linear.toContinuousLinearMap
  have read(y:Plane):G y=A.coord 2 y-A.coord 2 0:=by
    change (A.coord 2).linear y=_;simpa only [vsub_eq_sub,sub_zero] using (A.coord 2).linearMap_vsub y (0:Plane)
  have c0:A.coord 2 (A 0)=0:=A.coord_apply_ne (by decide)
  have c1:A.coord 2 (A 1)=0:=A.coord_apply_ne (by decide)
  have flat:∀y∈D,G y=G (A 0):=by
    have fg:G (A 1)=G (A 0):=by rw [read,read,c0,c1]
    have hull:Convex ℝ (G ⁻¹' ({G (A 0)}:Set ℝ)):=(convex_singleton _).linear_preimage G.toLinearMap
    exact fun y hy=>hull.segment_subset rfl fg hy
  let W:=ball z r;let N:=W∩{y:Plane|G y < G (A 0)};let P:=W∩{y:Plane|G (A 0) < G y}
  have cover:W⊆D∪(N∪P):=by
    intro y yw
    rcases lt_trichotomy (G y) (G (A 0)) with lt|eq|gt
    · exact Or.inr (Or.inl ⟨yw,lt⟩)
    · left;have cy:A.coord 2 y=0:=by rw [read,read,c0] at eq;linarith
      have g:=small yw
      have tot:=A.sum_coord_apply_eq_one y;have loc:=A.linear_combination_coord_eq_self y
      simp only [Fin.sum_univ_three,cy,add_zero,zero_smul] at tot loc
      exact ⟨_,_,g.1.1.le,g.1.2.le,tot,loc⟩
    · exact Or.inr (Or.inr ⟨yw,gt⟩)
  have sides {S:Set Plane}(hs:S⊆W)(hf:∀y∈S,G y≠G (A 0)):Disjoint S (frontier K ∪ frontier L):=by
    apply disjoint_left.mpr
    intro y sy rim
    rcases all rim with t|d
    · exact (small (hs sy)).2 t
    · exact (hf y sy) (flat y d)
  have nOut:=sides (S:=N) inter_subset_left (fun _ z=>z.2.ne)
  have pOut:=sides (S:=P) inter_subset_left (fun _ z=>z.2.ne')
  exact a_two_sided_true_polygonal_chord_neighborhood_is_interior_to_the_glued_material_cells K L D W N P kc lc joint kd ld regK regL
    (openSegment_subset_segment _ _ _ hz) (ball_mem_nhds z rp) cover
    ((convex_ball z r).inter (convex_halfSpace_lt G.toLinearMap.isLinear _)).isPreconnected
    ((convex_ball z r).inter (convex_halfSpace_gt G.toLinearMap.isLinear _)).isPreconnected
    (nOut.mono_right subset_union_left) (nOut.mono_right subset_union_right)
    (pOut.mono_right subset_union_left) (pOut.mono_right subset_union_right)
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section
/-- The actual closed finite polygonal trace, not just its marked vertex set, is compact. -/
theorem the_literal_finite_union_of_true_material_edges_is_compact (n:ℕ)(x:ℕ→Plane):IsCompact (stockPolygonTrace n x):=by
  let S:=⋃i:Fin n,segment ℝ (x i.val) (x (i.val+1))
  have eq:stockPolygonTrace n x=S:=by
    ext z;constructor
    · rintro ⟨i,hi,on⟩;exact mem_iUnion.mpr ⟨⟨i,hi⟩,on⟩
    · intro hz;obtain ⟨i,on⟩:=mem_iUnion.mp hz;exact ⟨i.val,i.isLt,on⟩
  rw [eq];apply isCompact_iUnion;intro i;rw [←Path.range_segment];exact isCompact_range (Path.segment _ _).continuous
/-- The full true rim is the closure of its points after *all* original marks are removed.
In particular removing two marked cut ends does not remove either end from the frontier. -/
theorem the_actual_open_edge_interiors_are_dense_in_the_literal_entire_marked_material_polygon
    {n:ℕ}(x:ℕ→Plane)(cx:simpleChartDrawing n x):
    closure (stockPolygonTrace n x \ Set.range (fun i:Fin n=>x i.val))=stockPolygonTrace n x:=by
  have n3:=cx.1
  apply Subset.antisymm (closure_minimal diff_subset (the_literal_finite_union_of_true_material_edges_is_compact n x).isClosed)
  rintro z ⟨i,ih,on⟩
  have ne:x i≠x (i+1):=by
    by_cases last:i+1=n
    · rw [last,←cx.2.1];exact (cx.2.2.1 0 i (by omega) ih).symm
    · exact cx.2.2.1 i (i+1) (by omega) (by omega)
  apply closure_mono (s:=openSegment ℝ (x i) (x (i+1))) _ (segment_subset_closure_openSegment on)
  intro w mid
  have seg:=openSegment_subset_segment _ _ _ mid
  refine ⟨⟨i,ih,seg⟩,?_⟩
  rintro ⟨j,e⟩;change x j.val=w at e;rw [←e] at seg mid
  rcases every_true_stock_polygon_mark_on_an_original_edge_is_one_of_its_real_incident_ends x cx j.isLt ih seg with a|b|⟨c,last⟩
  · rw [a] at mid;exact ne (left_mem_openSegment_iff.mp mid)
  · rw [b,openSegment_symm] at mid;exact ne (left_mem_openSegment_iff.mp mid).symm
  · rw [c,cx.2.1,←last,openSegment_symm] at mid;exact ne (left_mem_openSegment_iff.mp mid).symm
/-- In a true material diagonal subdivision the parent's *whole* original rim equals the
closure of the parts of the two child rims away from the seam; no marked endpoint is lost. -/
theorem an_exact_visible_cut_preserves_the_parent_rim_as_the_closure_of_its_two_open_outer_arcs
    {n:ℕ}(x:ℕ→Plane)(cx:simpleChartDrawing n x){k:ℕ}(kn:k<n)(T U:Set Plane)
    (trace:T∪U=stockPolygonTrace n x ∪ segment ℝ (x 0) (x k))
    (clear:Disjoint (openSegment ℝ (x 0) (x k)) (stockPolygonTrace n x)):
    closure ((T \ segment ℝ (x 0) (x k))∪(U \ segment ℝ (x 0) (x k)))=stockPolygonTrace n x:=by
  let D:=segment ℝ (x 0) (x k);let R:=stockPolygonTrace n x
  have n3:=cx.1
  have eq:(T \ D)∪(U \ D)=R \ D:=by rw [←union_diff_distrib,trace];ext z;change (z∈R∨z∈D) ∧ z∉D ↔ z∈R ∧ z∉D;tauto
  rw [eq]
  apply Subset.antisymm (closure_minimal diff_subset (the_literal_finite_union_of_true_material_edges_is_compact n x).isClosed)
  intro z hz
  have d: z∈closure (R \ Set.range (fun i:Fin n=>x i.val)):=by
    rw [show closure (R \ Set.range (fun i:Fin n=>x i.val))=R from the_actual_open_edge_interiors_are_dense_in_the_literal_entire_marked_material_polygon x cx];exact hz
  apply closure_mono _ d
  intro u hu;refine ⟨hu.1,?_⟩;intro ud
  have at0:x 0≠u:=fun e=>hu.2 ⟨⟨0,by omega⟩,e⟩
  have atk:x k≠u:=fun e=>hu.2 ⟨⟨k,kn⟩,e⟩
  exact disjoint_left.mp clear (mem_openSegment_of_ne_left_right at0 atk ud) hu.1
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section
/-- The nonzero transverse functional really certifies an affine basis in the literal
Euclidean plane, without any generic-position condition on the rest of the original marks. -/
theorem one_mark_with_strict_transverse_height_completes_the_actual_stock_diagonal_to_an_affine_basis
    (b d q:Plane)(bd:b≠d)(G:Plane→L[ℝ]ℝ)(flat:G b=G d)(strict:G q≠G b):
    ∃A:AffineBasis (Fin 3) ℝ Plane,A 0=b ∧ A 1=d ∧ A 2=q:=by
  let m:Fin 3→Plane:=![b,d,q]
  have independent:AffineIndependent ℝ m:=by
    apply affineIndependent_iff_not_collinear_set.mpr
    intro col
    have hc:Collinear ℝ ({b,d,q}:Set Plane):=col
    have line:q∈affineSpan ℝ ({b,d}:Set Plane):=hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) bd
    obtain ⟨t,eq⟩:=mem_affineSpan_pair_iff_exists_lineMap_eq.mp line
    apply strict
    change G.toLinearMap.toAffineMap q=G b
    rw [←eq,G.toLinearMap.toAffineMap.apply_lineMap]
    change AffineMap.lineMap (G b) (G d) t=G b
    rw [←flat,AffineMap.lineMap_same_apply]
  have top:affineSpan ℝ (range m)=⊤:=independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [OMA.S_mo_395834.Plane,finrank_euclideanSpace_fin])
  exact ⟨⟨m,independent,top⟩,rfl,rfl,rfl⟩
/-- The exact frontier of the union of the independently filled actual children is the
original whole polygon, including all its marks. Every *interior* point of the new diagonal
is interior to the union and neither of its endpoints is lost. No global plane theorem. -/
theorem independently_filling_both_actual_children_recovers_the_exact_entire_parent_polygon_as_outer_frontier
    {n:ℕ}(x:ℕ→Plane)(cx:simpleChartDrawing n x){k:ℕ}(k2:2≤k)(far:k+2≤n)
    (F G:Plane→L[ℝ]ℝ)(v:Plane)(unit:F v=1)(maxi:∀i:ℕ,i<n → F (x i)≤F (x 0))
    (deep:F (x k) < F (x 0))(flat:G (x k)=G (x 0))
    (right:G (x 0) < G (x 1))(left:G (x (n-1)) < G (x 0))
    (vis:Disjoint (openSegment ℝ (x 0) (x k)) (stockPolygonTrace n x))
    (K L:Set Plane)(H:stockPlaneUnitDisk ≃ₜ K)(J:stockPlaneUnitDisk ≃ₜ L)
    (hk:∀u,(H u).val∈frontier K ↔ u.val∈sphere (0:Plane) 1)
    (hl:∀u,(J u).val∈frontier L ↔ u.val∈sphere (0:Plane) 1)
    (kr:frontier K=stockPolygonTrace (k+1) (stockCloseActualPrefix x k))
    (lr:frontier L=stockPolygonTrace (n-k+1) (stockCloseActualPrefix (fun i=>x (n-i)) (n-k))):
    frontier (K∪L)=stockPolygonTrace n x ∧ openSegment ℝ (x 0) (x k)⊆interior (K∪L):=by
  let D:=segment ℝ (x 0) (x k)
  have kn:k<n:=by omega
  have n3:=cx.1
  have joint:=every_two_independent_disk_fillings_of_the_true_opposite_children_of_a_marked_stock_diagonal_meet_in_its_whole_chord_only x cx k2 far F G v unit maxi deep flat right left vis K L H J hk hl kr lr
  obtain ⟨_,_,boundJoin,un⟩:=cutting_a_true_simple_stock_polygon_at_a_visible_nonadjacent_mark_yields_two_smaller_simple_rims_meeting_in_the_exact_diagonal x cx k2 far vis
  have unionR:frontier K∪frontier L=stockPolygonTrace n x ∪ D:=by rw [kr,lr];exact un
  have interR:frontier K∩frontier L=D:=by rw [kr,lr];exact boundJoin
  have dk:D⊆frontier K:=by rw [←interR];exact inter_subset_left
  have dl:D⊆frontier L:=by rw [←interR];exact inter_subset_right
  have kc: IsClosed K:=(an_intrinsically_charted_stock_disk_is_compact_with_a_connected_actual_frontier _ H hk).1.isClosed
  have lc: IsClosed L:=(an_intrinsically_charted_stock_disk_is_compact_with_a_connected_actual_frontier _ J hl).1.isClosed
  have rk:= (every_intrinsic_bounded_marked_stock_disk_is_the_closure_of_its_connected_planar_interior H hk).2.ge
  have rl:= (every_intrinsic_bounded_marked_stock_disk_is_the_closure_of_its_connected_planar_interior J hl).2.ge
  obtain ⟨A,a0,a1,_⟩:=one_mark_with_strict_transverse_height_completes_the_actual_stock_diagonal_to_an_affine_basis (x 0) (x k) (x 1) (cx.2.2.1 0 k (by omega) kn) G flat.symm right.ne'
  have middle:openSegment ℝ (x 0) (x k)⊆interior (K∪L):=by
    rw [←a0,←a1]
    apply every_interior_point_of_the_true_visible_diagonal_is_an_interior_point_of_the_glued_planar_material A K L (stockPolygonTrace n x)
      (the_literal_finite_union_of_true_material_edges_is_compact n x).isClosed kc lc
    · simpa only [a0,a1] using joint
    · simpa only [a0,a1] using dk
    · simpa only [a0,a1] using dl
    · exact rk
    · exact rl
    · simpa only [a0,a1] using unionR.le
    · simpa only [a0,a1] using vis
  have saved:=an_exact_visible_cut_preserves_the_parent_rim_as_the_closure_of_its_two_open_outer_arcs x cx kn (frontier K) (frontier L) unionR vis
  have seam(z:Plane)(zd:z∈D):z∈interior (K∪L) ∨ z∈closure ((frontier K \ D)∪(frontier L \ D)):=by
    rw [saved];by_cases b:x 0=z
    · exact Or.inr ⟨0,by omega,b ▸ left_mem_segment _ _ _⟩
    by_cases d:x k=z
    · exact Or.inr ⟨k,kn,d ▸ left_mem_segment _ _ _⟩
    · exact Or.inl (middle (mem_openSegment_of_ne_left_right b d zd))
  have final:=glued_bounded_material_disks_have_exactly_the_remaining_outer_arcs_as_frontier K L D kc lc joint dk dl rk rl seam
  exact ⟨final.1.trans saved,middle⟩
end
end ActualFoldingGrid
end

section
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section
def stockUnitFrame(q:Time×Time):Prop:=q.1=0 ∨ q.1=1 ∨ q.2=0 ∨ q.2=1
/-- All points of an actual open marked chord are precisely the nonterminal parameter
points on the specified side of an injectively embedded material square. -/
theorem an_actual_square_chart_with_a_linear_edge_detects_its_entire_open_chord
    (F:C(Time×Time,Plane))(fi:Function.Injective F)(b d:Plane)(bd:b≠d)(s:Time)
    (marks:∀t:Time,F (s,t)=(Path.segment b d) t)(p:Time×Time):
    F p∈openSegment ℝ b d ↔ p.1=s ∧ p.2≠0 ∧ p.2≠1:=by
  constructor
  · intro inside
    obtain ⟨t,tm,val⟩:=(openSegment_eq_image_lineMap ℝ b d ▸ inside)
    let u:Time:=⟨t,tm.1.le,tm.2.le⟩
    have eq:F (s,u)=F p:=(marks u).trans val
    have back: (s,u)=p:=fi eq
    rw [←back]
    refine ⟨rfl,?_,?_⟩
    · intro e;have a:t=0:=congrArg Subtype.val e;linarith [tm.1]
    · intro e;have a:t=1:=congrArg Subtype.val e;linarith [tm.2]
  · rintro ⟨first,z0,z1⟩
    have pair:p=(s,p.2):=Prod.ext first rfl
    have lo:0<p.2.val:=lt_of_le_of_ne p.2.property.1 (by intro eq;exact z0 (Subtype.ext eq.symm))
    have hi:p.2.val<1:=lt_of_le_of_ne p.2.property.2 (by intro eq;exact z1 (Subtype.ext eq))
    rw [openSegment_eq_image_lineMap]
    exact ⟨p.2.val,⟨lo,hi⟩,((marks p.2).symm.trans (congrArg F pair.symm))⟩
theorem the_frame_of_each_half_of_the_pasted_material_square_omits_only_its_shared_open_side
    (q:Time×Time):
    (stockUnitFrame (stockLeftDiamondHalf q) ↔ stockUnitFrame q ∧ ¬(q.1=1 ∧ q.2≠0 ∧ q.2≠1)) ∧
    (stockUnitFrame (stockRightDiamondHalf q) ↔ stockUnitFrame q ∧ ¬(q.1=0 ∧ q.2≠0 ∧ q.2≠1)):=by
  have l0: (stockLeftDiamondHalf q).1=0 ↔ q.1=0:=by
    constructor
    · intro h;apply Subtype.ext;change q.1.val=0;have e:q.1.val/2=0:=congrArg Subtype.val h;linarith
    · intro h;apply Subtype.ext;change q.1.val/2=0;rw [h];norm_num
  have l1:(stockLeftDiamondHalf q).1≠1:=by
    intro h;have e:q.1.val/2=1:=congrArg Subtype.val h;linarith [q.1.property.2]
  have r1:(stockRightDiamondHalf q).1=1 ↔ q.1=1:=by
    constructor
    · intro h;apply Subtype.ext;change q.1.val=1;have e:(1+q.1.val)/2=1:=congrArg Subtype.val h;linarith
    · intro h;apply Subtype.ext;change (1+q.1.val)/2=1;rw [h];norm_num
  have r0:(stockRightDiamondHalf q).1≠0:=by
    intro h;have e:(1+q.1.val)/2=0:=congrArg Subtype.val h;linarith [q.1.property.1]
  have endNe:(0:Time)≠1:=by intro e;have h:(0:ℝ)=1:=congrArg Subtype.val e;norm_num at h
  have nx:q.1=0 → q.1≠1:=fun h v=>endNe (h.symm.trans v)
  constructor
  · change ((stockLeftDiamondHalf q).1=0 ∨ (stockLeftDiamondHalf q).1=1 ∨ q.2=0 ∨ q.2=1) ↔ _
    rw [l0];unfold stockUnitFrame;tauto
  · change ((stockRightDiamondHalf q).1=0 ∨ (stockRightDiamondHalf q).1=1 ∨ q.2=0 ∨ q.2=1) ↔ _
    rw [r1];unfold stockUnitFrame;tauto
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section
/-- An explicit marked square, traversing three whole true sides on one arc, and the complete
fourth side linearly on the other. The four corners and both endpoints are not identified
accidentally. -/
theorem the_literal_reference_square_rim_splits_into_two_embedded_arcs_one_affine_along_its_whole_vertical_side:
    let S:=stockSquareCoordinates.symm
    ∃P:Path (S (0,0)) (S (0,1)),∃Q:Path (S (0,0)) (S (0,1)),
    Function.Injective P ∧ Function.Injective Q ∧
    (∀t:unitInterval,Q t=S (0,t.val)) ∧ (Set.range P ∪ Set.range Q=frontier stockPhysicalUnitSquare) ∧
    (∀z,z∈Set.range P → z∈Set.range Q → z=S (0,0) ∨ z=S (0,1)):=by
  let S:=stockSquareCoordinates.symm
  let B:Path (S (0,0)) (S (1,0)):=⟨⟨fun t=>S (t.val,0),S.continuous.comp (continuous_subtype_val.prodMk continuous_const)⟩,rfl,rfl⟩
  let R:Path (S (1,0)) (S (1,1)):=⟨⟨fun t=>S (1,t.val),S.continuous.comp (continuous_const.prodMk continuous_subtype_val)⟩,rfl,rfl⟩
  let U:Path (S (1,1)) (S (0,1)):=⟨⟨fun t=>S (1-t.val,1),S.continuous.comp ((continuous_const.sub continuous_subtype_val).prodMk continuous_const)⟩,
    by change S (1-(0:ℝ),1)=S (1,1);rw [sub_zero],by change S (1-(1:ℝ),1)=S (0,1);rw [sub_self]⟩
  let L:Path (S (0,0)) (S (0,1)):=⟨⟨fun t=>S (0,t.val),S.continuous.comp (continuous_const.prodMk continuous_subtype_val)⟩,rfl,rfl⟩
  have bi:Function.Injective B:=fun _ _ h=>Subtype.ext (congrArg Prod.fst (S.injective h))
  have ri:Function.Injective R:=fun _ _ h=>Subtype.ext (congrArg Prod.snd (S.injective h))
  have ui:Function.Injective U:=by intro u v e;apply Subtype.ext;have h:((1-u.val,1):ℝ×ℝ)=(1-v.val,1):=S.injective e;have f:=congrArg Prod.fst h;dsimp at f;linarith
  have li:Function.Injective L:=fun _ _ h=>Subtype.ext (congrArg Prod.snd (S.injective h))
  have br:Function.Injective (B.trans R):=by
    apply two_simple_stock_arcs_meeting_only_at_the_common_mark_join_as_one_injective_path B R bi ri
    rintro z ⟨u,rfl⟩ ⟨v,e⟩;have m:=S.injective e
    have x:(1:ℝ)=u.val:=congrArg Prod.fst m;change S (u.val,0)=S (1,0);rw [←x]
  have bru:Function.Injective ((B.trans R).trans U):=by
    apply two_simple_stock_arcs_meeting_only_at_the_common_mark_join_as_one_injective_path _ _ br ui
    intro z h j;rw [Path.trans_range] at h;rcases j with ⟨v,rfl⟩
    rcases h with ⟨u,eu⟩|⟨u,eu⟩
    · have h:(0:ℝ)=1:=congrArg Prod.snd (S.injective eu);norm_num at h
    · have h:(1:ℝ)=1-v.val:=congrArg Prod.fst (S.injective eu)
      change S (1-v.val,1)=S (1,1);rw [←h]
  refine ⟨(B.trans R).trans U,L,bru,li,fun _=>rfl,?_,?_⟩
  · rw [Path.trans_range,Path.trans_range]
    ext z;rw [the_literal_physical_square_has_a_closed_disk_chart_and_its_frontier_is_exactly_its_four_true_sides.2]
    constructor
    · rintro (((⟨u,rfl⟩|⟨u,rfl⟩)|⟨u,rfl⟩)|⟨u,rfl⟩)
      · exact ⟨⟨u.property,by change (0:ℝ)∈Icc 0 1;constructor <;>norm_num⟩,Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨⟨by change (1:ℝ)∈Icc 0 1;constructor <;>norm_num,u.property⟩,Or.inr (Or.inl rfl)⟩
      · refine ⟨⟨?_,by change (1:ℝ)∈Icc 0 1;constructor <;>norm_num⟩,Or.inr (Or.inr (Or.inr rfl))⟩
        change 0≤1-u.val ∧ 1-u.val≤1;constructor <;>linarith [u.property.1,u.property.2]
      · exact ⟨⟨by change (0:ℝ)∈Icc 0 1;constructor <;>norm_num,u.property⟩,Or.inl rfl⟩
    · rintro ⟨⟨xUnit,yUnit⟩,edge⟩
      change z 0∈Icc (0:ℝ) 1 at xUnit
      have actual:z=S (z 0,z 1):=(S.apply_symm_apply z).symm
      rcases edge with x0|x1|y0|y1
      · exact Or.inr ⟨⟨z 1,yUnit⟩,by change S (0,z 1)=z;rw [←x0];exact actual.symm⟩
      · exact Or.inl (Or.inl (Or.inr ⟨⟨z 1,yUnit⟩,by change S (1,z 1)=z;rw [←x1];exact actual.symm⟩))
      · exact Or.inl (Or.inl (Or.inl ⟨⟨z 0,xUnit⟩,by change S (z 0,0)=z;rw [←y0];exact actual.symm⟩))
      · let t:unitInterval:=⟨1-z 0,by constructor <;>linarith [xUnit.1,xUnit.2]⟩
        refine Or.inl (Or.inr ⟨t,?_⟩);change S (1-(1-z 0),1)=z
        rw [show 1-(1-z 0)=z 0 by ring,←y1];exact actual.symm
  · intro z inOther inL;rw [Path.trans_range,Path.trans_range] at inOther;obtain ⟨u,rfl⟩:=inL
    rcases inOther with (⟨v,e⟩|⟨v,e⟩)|⟨v,e⟩
    · left;have h:(0:ℝ)=u.val:=congrArg Prod.snd (S.injective e);change S (0,u.val)=_;rw [←h]
    · have h:(1:ℝ)=0:=congrArg Prod.fst (S.injective e);norm_num at h
    · right;have h:(1:ℝ)=u.val:=congrArg Prod.snd (S.injective e);change S (0,u.val)=_;rw [←h]
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section
/-- Extending an arbitrary chosen full boundary homeomorphism over the bounded cells
also preserves and reflects membership in the physical frontiers for every material point. -/
theorem every_prescribed_full_bounded_disk_boundary_matching_extends_and_detects_all_interior_marks_exactly
    {K L:Set Plane}(H:stockPlaneUnitDisk ≃ₜ K)(J:stockPlaneUnitDisk ≃ₜ L)
    (hk:∀u,(H u).val∈frontier K ↔ u.val∈sphere (0:Plane) 1)
    (hl:∀u,(J u).val∈frontier L ↔ u.val∈sphere (0:Plane) 1)(E:↥(frontier K) ≃ₜ ↥(frontier L)):
    ∃F:↥K ≃ₜ ↥L,(∀(u:↥K)(b:u.val∈frontier K),(F u).val=(E ⟨u.val,b⟩).val) ∧
      (∀u:↥K,(F u).val∈frontier L ↔ u.val∈frontier K):=by
  obtain ⟨F,fr⟩:=an_arbitrary_physical_boundary_reparametrization_between_two_bounded_filled_stock_cells_extends_to_a_homeomorphism H J hk hl E
  have closed: IsClosed K:=(an_intrinsically_charted_stock_disk_is_compact_with_a_connected_actual_frontier _ H hk).1.isClosed
  refine ⟨F,fr,?_⟩;intro u;constructor
  · intro l
    let y:↥(frontier L):=⟨(F u).val,l⟩
    let x:=E.symm y
    let v:↥K:=⟨x.val,closed.closure_eq.le x.property.1⟩
    have same:F v=F u:=by
      apply Subtype.ext
      rw [fr v (show v.val∈frontier K from x.property)]
      change (E (E.symm y)).val=(F u).val
      rw [E.apply_symm_apply]
    have eq:=F.injective same
    exact eq ▸ x.property
  · intro k;rw [fr u k];exact (E ⟨u.val,k⟩).property
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section
/-- Align arbitrary independently charted planar cells along chosen parametrizations of
both frontier arcs and keep every interior mark interior; no particular boundary
parametrization is demanded of either given disk chart. -/
theorem arbitrary_bounded_stock_disk_parameterizations_can_be_replaced_to_match_both_complete_actual_boundary_paths
    {K L:Set Plane}(H:stockPlaneUnitDisk ≃ₜ K)(J:stockPlaneUnitDisk ≃ₜ L)
    (hk:∀u,(H u).val∈frontier K ↔ u.val∈sphere (0:Plane) 1)
    (hl:∀u,(J u).val∈frontier L ↔ u.val∈sphere (0:Plane) 1)
    {a b c d:Plane}(P Q:Path a b)(U V:Path c d)(pi:Function.Injective P)(qi:Function.Injective Q)
    (ui:Function.Injective U)(vi:Function.Injective V)(m:∀z,z∈Set.range P → z∈Set.range Q → z=a ∨ z=b)
    (m':∀z,z∈Set.range U → z∈Set.range V → z=c ∨ z=d)(fr:range P∪range Q=frontier K)(gr:range U∪range V=frontier L):
    ∃F:↥K ≃ₜ ↥L,(∀u:↥K,(F u).val∈frontier L ↔ u.val∈frontier K) ∧
      (∀(z:↥K)(t:Time),z.val=P t → (F z).val=U t) ∧
      (∀(z:↥K)(t:Time),z.val=Q t → (F z).val=V t):=by
  have ran{v w:Plane}(M N:Path v w):range (uniteTwoGenuineStockArcs M N)=range M∪range N:=by
    ext z;constructor
    · rintro ⟨t,rfl⟩;rcases t with t|t
      · exact Or.inl (mem_range_self t)
      · exact Or.inr (mem_range_self t)
    · rintro (⟨t,rfl⟩|⟨t,rfl⟩)
      · exact ⟨Sum.inl t,rfl⟩
      · exact ⟨Sum.inr t,rfl⟩
  let R:=uniteTwoGenuineStockArcs P Q;let S:=uniteTwoGenuineStockArcs U V
  have br:range R=frontier K:=(ran P Q).trans fr
  have bl:range S=frontier L:=(ran U V).trans gr
  obtain ⟨j,rdP,rdQ⟩:=two_independent_two_arc_stock_rims_match_with_exact_full_side_parameters P Q U V pi qi ui vi m m'
  let e:↥(frontier K) ≃ₜ ↥(frontier L):=(Homeomorph.setCongr br.symm).trans (j.trans (Homeomorph.setCongr bl))
  obtain ⟨F,match',det⟩:=every_prescribed_full_bounded_disk_boundary_matching_extends_and_detects_all_interior_marks_exactly H J hk hl e
  refine ⟨F,det,?_,?_⟩
  · intro z t eq
    have rb:z.val∈frontier K:=by rw [eq,←fr];exact Or.inl (mem_range_self t)
    rw [match' z rb];change (j ⟨z.val,_⟩).val=U t
    have same:(⟨z.val,br.symm ▸ rb⟩:↥(range R))=⟨P t,⟨Sum.inl t,rfl⟩⟩:=Subtype.ext eq
    exact (congrArg (fun r:↥(range R)=>(j r).val) same).trans (rdP t)
  · intro z t eq
    have rb:z.val∈frontier K:=by rw [eq,←fr];exact Or.inr (mem_range_self t)
    rw [match' z rb];change (j ⟨z.val,_⟩).val=V t
    have same:(⟨z.val,br.symm ▸ rb⟩:↥(range R))=⟨Q t,⟨Sum.inr t,rfl⟩⟩:=Subtype.ext eq
    exact (congrArg (fun r:↥(range R)=>(j r).val) same).trans (rdQ t)
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section
def stockProductToPlaneFilledSquare:(Time×Time) ≃ₜ ↥stockPhysicalUnitSquare where
  toFun p:=⟨stockSquareCoordinates.symm (p.1.val,p.2.val),p.1.property,p.2.property⟩
  invFun z:=(⟨z.val 0,z.property.1⟩,⟨z.val 1,z.property.2⟩)
  left_inv p:=rfl
  right_inv z:=by apply Subtype.ext;exact stockSquareCoordinates.symm_apply_apply z.val
  continuous_toFun:=by apply Continuous.subtype_mk;exact stockSquareCoordinates.symm.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  continuous_invFun:=by apply Continuous.prodMk <;>apply Continuous.subtype_mk <;>fun_prop
theorem the_parameter_frame_of_the_true_material_square_is_precisely_its_planar_frontier
    (p:Time×Time):(stockProductToPlaneFilledSquare p).val∈frontier stockPhysicalUnitSquare ↔ stockUnitFrame p:=by
  rw [the_literal_physical_square_has_a_closed_disk_chart_and_its_frontier_is_exactly_its_four_true_sides.2]
  rw [and_iff_right (stockProductToPlaneFilledSquare p).property]
  change (p.1.val=0 ∨ p.1.val=1 ∨ p.2.val=0 ∨ p.2.val=1) ↔ _
  unfold stockUnitFrame
  have zero(t:Time):t.val=0 ↔ t=0:=⟨fun h=>Subtype.ext h,fun h=>congrArg Subtype.val h⟩
  have one(t:Time):t.val=1 ↔ t=1:=⟨fun h=>Subtype.ext h,fun h=>congrArg Subtype.val h⟩
  rw [zero,one,zero,one]
theorem there_exists_a_model_disk_chart_on_the_entire_literal_square_recognizing_exactly_its_four_true_sides:
    ∃E:stockPlaneUnitDisk ≃ₜ (Time×Time),∀u,stockUnitFrame (E u) ↔ u.val∈sphere (0:Plane) 1:=by
  obtain ⟨H,wh⟩:=the_literal_physical_square_has_a_closed_disk_chart_and_its_frontier_is_exactly_its_four_true_sides.1
  let S:=stockProductToPlaneFilledSquare
  refine ⟨H.trans S.symm,?_⟩;intro u
  change stockUnitFrame (S.symm (H u)) ↔ _
  rw [←the_parameter_frame_of_the_true_material_square_is_precisely_its_planar_frontier]
  change (S (S.symm (H u))).val∈frontier stockPhysicalUnitSquare ↔ _
  rw [S.apply_symm_apply];exact wh u
def reflectFirstStockSquareCoordinate : (Time×Time) ≃ₜ (Time×Time) where
  toFun p:=(unitInterval.symm p.1,p.2)
  invFun p:=(unitInterval.symm p.1,p.2)
  left_inv p:=by rcases p with ⟨x,y⟩;change (unitInterval.symm (unitInterval.symm x),y)=(x,y);rw [unitInterval.symm_symm]
  right_inv p:=by rcases p with ⟨x,y⟩;change (unitInterval.symm (unitInterval.symm x),y)=(x,y);rw [unitInterval.symm_symm]
  continuous_toFun:=by fun_prop
  continuous_invFun:=by fun_prop
theorem flipping_the_literal_stock_square_takes_one_whole_adjoining_side_to_the_opposite_one_and_preserves_every_rim_mark
    (p:Time×Time):stockUnitFrame (reflectFirstStockSquareCoordinate p) ↔ stockUnitFrame p:=by
  change (unitInterval.symm p.1=0 ∨ unitInterval.symm p.1=1 ∨ p.2=0 ∨ p.2=1) ↔ _
  have x0:unitInterval.symm p.1=0 ↔ p.1=1:=by
    constructor
    · intro e;have eq:=congrArg unitInterval.symm e;simpa using eq
    · intro h;simpa only [h,unitInterval.symm_one,unitInterval.symm_zero]
  have x1:unitInterval.symm p.1=1 ↔ p.1=0:=by
    constructor
    · intro e;have eq:=congrArg unitInterval.symm e;simpa using eq
    · intro h;simpa only [h,unitInterval.symm_one,unitInterval.symm_zero]
  rw [x0,x1];unfold stockUnitFrame;tauto
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section
/-- A single side of the model square can be prescribed along the entire affine closing
edge of an arbitrary bounded physical polygonal face, in the true material direction. -/
theorem every_intrinsically_filled_literal_stock_polygon_has_a_square_chart_with_exact_linear_last_side
    {n:ℕ}(x:ℕ→Plane)(cx:simpleChartDrawing n x)(K:Set Plane)(H:stockPlaneUnitDisk ≃ₜ K)
    (kr:frontier K=stockPolygonTrace n x)(hk:∀u,(H u).val∈frontier K ↔ u.val∈sphere (0:Plane) 1):
    ∃A:C(Time×Time,Plane),Function.Injective A ∧ range A=K ∧
      (∀q,A q∈frontier K ↔ stockUnitFrame q) ∧ (∀t:Time,A (0,t)=(Path.segment (x 0) (x (n-1))) t):=by
  obtain ⟨P,Q,pi,qi,side,sqR,sqm⟩:=the_literal_reference_square_rim_splits_into_two_embedded_arcs_one_affine_along_its_whole_vertical_side
  obtain ⟨U,ui,vi,pu,pm⟩:=the_literal_boundary_of_a_true_finite_stock_polygon_is_an_embedded_arc_and_its_affinely_parametrized_last_edge x cx
  obtain ⟨T,ts⟩:=the_literal_physical_square_has_a_closed_disk_chart_and_its_frontier_is_exactly_its_four_true_sides.1
  obtain ⟨F,frame,_,mark⟩:=arbitrary_bounded_stock_disk_parameterizations_can_be_replaced_to_match_both_complete_actual_boundary_paths T H ts hk P Q U (Path.segment _ _) pi qi ui vi sqm pm sqR (pu.trans kr.symm)
  let h:=stockProductToPlaneFilledSquare.trans F
  let A:C(Time×Time,Plane):=⟨fun p=>(h p).val,continuous_subtype_val.comp h.continuous⟩
  refine ⟨A,Subtype.val_injective.comp h.injective,?_,?_,?_⟩
  · ext z;constructor
    · rintro ⟨p,rfl⟩;exact (h p).property
    · intro hz;obtain ⟨p,e⟩:=h.surjective ⟨z,hz⟩;exact ⟨p,congrArg Subtype.val e⟩
  · intro p;exact (frame (stockProductToPlaneFilledSquare p)).trans (the_parameter_frame_of_the_true_material_square_is_precisely_its_planar_frontier p)
  · intro t;apply mark (stockProductToPlaneFilledSquare (0,t)) t
    exact (side t).symm
/-- Reflection of just the parameter stock interchanges the left/right role of the
unchanged seam; the physical chart, its injectivity and all frontier marks are retained. -/
theorem a_west_marked_cell_also_has_an_east_marked_square_chart_with_unchanged_directed_edge
    {K:Set Plane}{b d:Plane}(A:C(Time×Time,Plane))(ai:Function.Injective A)(ar:range A=K)
    (af:∀q,A q∈frontier K ↔ stockUnitFrame q)(aw:∀t:Time,A (0,t)=(Path.segment b d) t):
    ∃B:C(Time×Time,Plane),Function.Injective B ∧ range B=K ∧
     (∀q,B q∈frontier K ↔ stockUnitFrame q) ∧ (∀t:Time,B (1,t)=(Path.segment b d) t):=by
  let R:=reflectFirstStockSquareCoordinate
  let B:C(Time×Time,Plane):=⟨fun p=>A (R p),A.continuous.comp R.continuous⟩
  refine ⟨B,ai.comp R.injective,?_,?_,?_⟩
  · change range (A∘R)=K;rw [range_comp,range_eq_univ.mpr R.surjective,image_univ,ar]
  · intro p;exact (af (R p)).trans (flipping_the_literal_stock_square_takes_one_whole_adjoining_side_to_the_opposite_one_and_preserves_every_rim_mark p)
  · intro t;change A (unitInterval.symm 1,t)=_;rw [unitInterval.symm_one];exact aw t
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section
/-- A disk chart for the union with its exact true material frontier, not merely a
continuous surjection. The prescribed entire common chord is linear on both charts;
the glued square has the original marks on its outer frame, and no seam-interior point
is mistaken for an outside mark. -/
theorem two_square_charts_with_the_actual_linear_chord_give_a_marked_disk_for_the_whole_original_parent_frontier
    {K L:Set Plane}(kc:IsClosed K)(lc:IsClosed L)(b d:Plane)(bd:b≠d)
    (A B:C(Time×Time,Plane))(ai:Function.Injective A)(bi:Function.Injective B)
    (ar:range A=K)(br:range B=L)(kFrame:∀q,(A q∈frontier K ↔ stockUnitFrame q))(lFrame:∀q,(B q∈frontier L ↔ stockUnitFrame q))
    (east:∀t:Time,A (1,t)=(Path.segment b d) t)(west:∀t:Time,B (0,t)=(Path.segment b d) t)
    (joint:K∩L=segment ℝ b d)(kr:segment ℝ b d⊆frontier K)(lr:segment ℝ b d⊆frontier L)
    (boundary:frontier (K∪L)=(frontier K∪frontier L) \ openSegment ℝ b d)
    (square:stockPlaneUnitDisk ≃ₜ (Time×Time))(source:∀u,stockUnitFrame (square u) ↔ u.val∈sphere (0:Plane) 1):
    stockHasAnIntrinsicMarkedDisk (frontier (K∪L)):=by
  have eqs(t:Time):A (1,t)=B (0,t):=(east t).trans (west t).symm
  have on:range A∩range B⊆range (fun t:Time=>A (1,t)):=by
    rw [ar,br,joint,←Path.range_segment]
    rintro z ⟨t,rfl⟩;exact ⟨t,east t⟩
  obtain ⟨Q,qi,left,right,rng⟩:=two_square_parametrized_material_disks_join_to_one_injective_entire_disk_along_a_true_chord A B ai bi eqs on
  have covered:range Q=K∪L:=by rwa [ar,br] at rng
  have frame(q:Time×Time):Q q∈frontier (K∪L) ↔ stockUnitFrame q:=by
    have each: (∃p,stockLeftDiamondHalf p=q) ∨ ∃p,stockRightDiamondHalf p=q:=by
      obtain ⟨x,y⟩:=q;by_cases lo:2*x.val≤1
      · left;refine ⟨(⟨2*x.val,by constructor <;>linarith [x.property.1]⟩,y),Prod.ext (Subtype.ext ?_) rfl⟩;change 2*x.val/2=x.val;ring
      · right;refine ⟨(⟨2*x.val-1,by constructor <;>linarith [x.property.2]⟩,y),Prod.ext (Subtype.ext ?_) rfl⟩;change (1+(2*x.val-1))/2=x.val;ring
    rcases each with ⟨p,rfl⟩|⟨p,rfl⟩
    · have ka:A p∈K:=ar ▸ mem_range_self p
      have alone:A p∈frontier K∪frontier L ↔ A p∈frontier K:=by
        constructor
        · intro h;rcases h with yes|yes
          · exact yes
          · exact kr (joint ▸ (show A p∈K∩L from ⟨ka,lc.closure_eq.le yes.1⟩))
        · exact Or.inl
      rw [left,boundary,(the_frame_of_each_half_of_the_pasted_material_square_omits_only_its_shared_open_side p).1]
      change (A p∈frontier K∪frontier L ∧ A p∉openSegment ℝ b d) ↔ _
      rw [alone,kFrame,an_actual_square_chart_with_a_linear_edge_detects_its_entire_open_chord A ai b d bd 1 east p]
    · have kl:B p∈L:=br ▸ mem_range_self p
      have alone:B p∈frontier K∪frontier L ↔ B p∈frontier L:=by
        constructor
        · intro h;rcases h with yes|yes
          · exact lr (joint ▸ (show B p∈K∩L from ⟨kc.closure_eq.le yes.1,kl⟩))
          · exact yes
        · exact Or.inr
      rw [right,boundary,(the_frame_of_each_half_of_the_pasted_material_square_omits_only_its_shared_open_side p).2]
      change (B p∈frontier K∪frontier L ∧ B p∉openSegment ℝ b d) ↔ _
      rw [alone,lFrame,an_actual_square_chart_with_a_linear_edge_detects_its_entire_open_chord B bi b d bd 0 west p]
  let q:C(Time×Time,↥(K∪L)):=⟨fun p=>⟨Q p,covered ▸ mem_range_self p⟩,Q.continuous.subtype_mk _⟩
  have bij:Function.Bijective q:=by
    constructor
    · intro u v e;exact qi (congrArg Subtype.val e)
    · intro z;have zr:z.val∈range Q:=by rw [covered];exact z.property
      obtain ⟨p,e⟩:=zr;exact ⟨p,Subtype.ext e⟩
  let e:=Equiv.ofBijective q bij
  let E:=Continuous.homeoOfEquivCompactToT2 (f:=e) q.continuous
  refine ⟨K∪L,square.trans E,rfl,?_⟩;intro u;exact (frame (square u)).trans (source u)
end
end ActualFoldingGrid
namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section
/-- Bounded marked polygonal Schoenflies for every actual finite simple stock rim. This
constructs its entire disk, with all raw vertices and side points precisely on the round
boundary, not just its abstract bounding cycle or a filling with retraced material. -/
theorem every_finite_genuinely_simple_material_stock_polygon_bounds_an_intrinsically_parametrized_marked_disk :
    ∀(n:ℕ)(x:ℕ→Plane),simpleChartDrawing n x → stockHasAnIntrinsicMarkedDisk (stockPolygonTrace n x):=by
  apply one_bounded_true_cut_pasting_law_suffices_for_intrinsic_disks_for_every_finite_marked_stock_polygon
  intro n x cx k k2 far F G v unit maxi deep flat right left vis fill1 fill2
  obtain ⟨K,H,kr,hk⟩:=fill1; obtain ⟨L,J,lr,hl⟩:=fill2
  let r:= fun i:ℕ=>x (n-i)
  let p:=stockCloseActualPrefix x k;let q:=stockCloseActualPrefix r (n-k)
  obtain ⟨pc,qc,rimJoin,rimUnion⟩:=cutting_a_true_simple_stock_polygon_at_a_visible_nonadjacent_mark_yields_two_smaller_simple_rims_meeting_in_the_exact_diagonal x cx k2 far vis
  have pRead(i:ℕ)(hi:i≤k):p i=x i:=if_pos hi
  have qRead(i:ℕ)(hi:i≤n-k):q i=x (n-i):=if_pos hi
  have p0:p 0=x 0:=pRead 0 (by omega)
  have q0:q 0=x 0:=by rw [qRead 0 (by omega),Nat.sub_zero,←cx.2.1]
  have pk:p (k+1-1)=x k:=by rw [show k+1-1=k by omega,pRead k le_rfl]
  have qk:q (n-k+1-1)=x k:=by rw [show n-k+1-1=n-k by omega,qRead (n-k) le_rfl,show n-(n-k)=k by omega]
  obtain ⟨A,ai,ar,af,aw⟩:=every_intrinsically_filled_literal_stock_polygon_has_a_square_chart_with_exact_linear_last_side p pc K H kr hk
  obtain ⟨B,bi,br,bf,bw⟩:=every_intrinsically_filled_literal_stock_polygon_has_a_square_chart_with_exact_linear_last_side q qc L J lr hl
  rw [p0,pk] at aw;rw [q0,qk] at bw
  obtain ⟨A',ai',ar',af',ae⟩:=a_west_marked_cell_also_has_an_east_marked_square_chart_with_unchanged_directed_edge A ai ar af aw
  obtain ⟨E,det⟩:=there_exists_a_model_disk_chart_on_the_entire_literal_square_recognizing_exactly_its_four_true_sides
  obtain ⟨rim,_⟩:=independently_filling_both_actual_children_recovers_the_exact_entire_parent_polygon_as_outer_frontier x cx k2 far F G v unit maxi deep flat right left vis K L H J hk hl kr lr
  have joint:=every_two_independent_disk_fillings_of_the_true_opposite_children_of_a_marked_stock_diagonal_meet_in_its_whole_chord_only x cx k2 far F G v unit maxi deep flat right left vis K L H J hk hl kr lr
  have dc:frontier K∩frontier L=segment ℝ (x 0) (x k):=by rw [kr,lr];exact rimJoin
  have uc:frontier K∪frontier L=stockPolygonTrace n x∪segment ℝ (x 0) (x k):=by rw [kr,lr];exact rimUnion
  have bnd:frontier (K∪L)=(frontier K∪frontier L) \ openSegment ℝ (x 0) (x k):=by
    rw [rim,uc];ext z;constructor
    · intro hz;exact ⟨Or.inl hz,fun op=>disjoint_left.mp vis op hz⟩
    · rintro ⟨old|edge,notOpen⟩
      · exact old
      · by_cases h0:z=x 0
        · rw [h0];exact ⟨0,by omega,left_mem_segment _ _ _⟩
        by_cases hk':z=x k
        · rw [hk'];exact ⟨k,by omega,left_mem_segment _ _ _⟩
        exact False.elim (notOpen (mem_openSegment_of_ne_left_right (Ne.symm h0) (Ne.symm hk') edge))
  have kc: IsClosed K:=(an_intrinsically_charted_stock_disk_is_compact_with_a_connected_actual_frontier _ H hk).1.isClosed
  have lc: IsClosed L:=(an_intrinsically_charted_stock_disk_is_compact_with_a_connected_actual_frontier _ J hl).1.isClosed
  rw [←rim];exact two_square_charts_with_the_actual_linear_chord_give_a_marked_disk_for_the_whole_original_parent_frontier kc lc (x 0) (x k) (cx.2.2.1 0 k (by omega) (by omega)) A' B ai' bi ar' br af' bf ae bw joint (dc ▸ inter_subset_left) (dc ▸ inter_subset_right) bnd E det
end
end ActualFoldingGrid
end

section
open Set Metric Topology
namespace GenuineLocalSolidExtension
noncomputable section
end
end GenuineLocalSolidExtension
open Set Metric Topology OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
/-- The full punctured compact convex disk deforms back to its literal
frontier from any chosen interior center. Both the endpoint projection and
the deformation are continuous on all punctured labels at once. -/
theorem one_continuous_radial_correspondence_moves_the_entire_punctured_material_cell_between_its_true_frontier_and_its_original_labels
    (K:Set Plane)(cv:Convex ℝ K)(kc:IsCompact K)(c:Plane)(ci:c∈interior K) :
    ∃Q:C(↥(K \ {c}),↥(frontier K)),∃H:C(Time×↥(K \ {c}),↥(K \ {c})),
      (∀x,(H (0,x)).val=(Q x).val) ∧ (∀x,(H (1,x)).val=x.val):=by
  let Z:=↥(K \ {c})
  obtain ⟨cg,_,pos,_,bd,hom⟩:=true_centered_stock_convex_ear_gauge K cv kc.isBounded c ci
  let k(x:Z):ℝ:=stockEarGauge K c x.val
  have kp(x:Z):0<k x:=(pos _).mpr x.property.2
  have ck:Continuous k:=cg.comp continuous_subtype_val
  let u(x:Z):Plane:=c+(k x)⁻¹ • (x.val-c)
  have uc:Continuous u:=continuous_const.add ((ck.inv₀ (fun x=>(kp x).ne')).smul (continuous_subtype_val.sub continuous_const))
  have uq(x:Z):u x∈frontier K:=(bd _).mp (by
    dsimp only [u];rw [hom _ _ (inv_pos.mpr (kp x)).le];exact inv_mul_cancel₀ (kp x).ne')
  let Q:C(Z,↥(frontier K)):=⟨fun x=>⟨u x,uq x⟩,uc.subtype_mk _⟩
  let coeff(t:Time)(x:Z):ℝ:=(1-t.val)*(k x)⁻¹+t.val
  have cp(t:Time)(x:Z):0<coeff t x:=by
    rcases eq_or_lt_of_le t.property.2 with z|lt
    · simp [coeff,z]
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr lt) (inv_pos.mpr (kp x))) t.property.1
  let h(t:Time)(x:Z):Plane:=(1-t.val) • u x + t.val • x.val
  have hx(t:Time)(x:Z):h t x∈K \ {c}:=by
    refine ⟨cv (kc.isClosed.closure_eq.le (uq x).1) x.property.1 (sub_nonneg.mpr t.property.2) t.property.1 (by ring),?_⟩
    intro eq
    have e:h t x=c:=eq
    have ar:h t x - c=coeff t x • (x.val-c):=by dsimp only [h,coeff,u];module
    rw [e,sub_self] at ar
    rcases smul_eq_zero.mp ar.symm with v|v
    · exact (cp t x).ne' v
    · exact x.property.2 (sub_eq_zero.mp v)
  have hc:Continuous (fun z:Time×Z=>h z.1 z.2):=by
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul (uc.comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).smul ((continuous_subtype_val (p:=fun x:Plane=>x∈K \ {c})).comp continuous_snd))
  let H:C(Time×Z,Z):=⟨fun z=>⟨h z.1 z.2,hx z.1 z.2⟩,hc.subtype_mk _⟩
  exact ⟨Q,H,fun x=>by change (1-(0:ℝ)) • u x + (0:ℝ) • x.val=u x;simp,
       fun x=>by change (1-(1:ℝ)) • u x + (1:ℝ) • x.val=x.val;simp⟩
end
end ActualFoldingGrid
open Set Metric Topology OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
/-- If a planar region contains a true neighborhood of its marked point,
there is no single continuous logarithm of vectors from this point on the
entire punctured region. No regularity of the rest of the region is needed. -/
theorem an_actual_ambient_interior_point_of_any_stock_region_has_no_logarithm_on_the_region_punctured_there
    {K:Set Plane}{y:Plane}(yi:y∈interior K)
    (L:C(↥(K \ {y}),ℂ))
    (lg:∀x:↥(K \ {y}),Complex.exp (L x)=Complex.orthonormalBasisOneI.repr.symm (x.val-y)):
    False:=by
  obtain ⟨r,rp,room⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp yi)
  let d:=r/2
  have dp:0<d:=half_pos rp
  let z(t:Time):Plane:=y+d • realStockTurn t.val
  have rad(t:Time):dist (z t) y=d:=by
    simp [z,dist_eq_norm,norm_smul,Real.norm_eq_abs,abs_of_pos dp,realStockTurn_full_coordinate.2.2.1]
  have ix(t:Time):z t∈K \ {y}:=by
    constructor
    · apply room;rw [mem_ball,rad];dsimp [d];linarith
    · intro eq;have zz:z t=y:=eq;have h:=rad t;rw [zz,dist_self] at h;linarith
  have cz:Continuous z := (continuous_const (y:=y)).add ((continuous_const (y:=d)).smul (realStockTurn_full_coordinate.1.comp continuous_subtype_val))
  let w:C(Time,↥(K \ {y})):=⟨fun t=>⟨z t,ix t⟩,cz.subtype_mk _⟩
  have closed:w 0=w 1:=by
    apply Subtype.ext;change y+d • realStockTurn 0=y+d • realStockTurn 1
    have e:realStockTurn 1=realStockTurn 0:=by simpa using realStockTurn_full_coordinate.2.1 (0:ℝ)
    rw [e]
  let F:C(↥(K \ {y}),Plane):=⟨fun x=>x.val-y,continuous_subtype_val.sub continuous_const⟩
  obtain ⟨A,angle⟩:=an_actual_material_vector_logarithm_retains_the_original_real_angle F L lg
  let S:C(Time,ℝ):=⟨fun t=>t.val,continuous_subtype_val⟩
  let T:=A.comp w
  obtain ⟨t,conflict⟩:=one_positive_material_turn_conflicts_with_any_closed_real_angle S T
      (i:=0) (j:=1) (by decide) (by change (0:ℝ)=(0:ℕ);norm_num) (by change (1:ℝ)=(1:ℕ);norm_num) (congrArg A closed)
  have read:=angle (w t)
  change z t-y=‖z t-y‖ • realStockTurn (T t) at read
  have rr:‖z t-y‖=d:=by simpa only [dist_eq_norm] using rad t
  rw [rr] at read
  change y+d • realStockTurn t.val-y=_ at read
  rw [add_sub_cancel_left] at read
  have eq:realStockTurn t.val=realStockTurn (T t):=by
    have q:=congrArg (fun u:Plane=>d⁻¹ • u) read
    simpa [smul_smul,dp.ne'] using q
  have no:=conflict 1 (by norm_num)
  change 1≤dist ((1:ℝ) • realStockTurn (T t)) (realStockTurn t.val) at no
  rw [one_smul,←eq,dist_self] at no;norm_num at no
end
end ActualFoldingGrid
open Set Metric Topology OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
/-- No global planar Schaenflies theorem is needed: the full true bounded
frontier matching from the verified polygon induction identifies exactly the
two open interiors, with a genuine homeomorphism. -/
theorem the_ordinary_interior_of_any_intrinsically_marked_stock_disk_is_an_open_planar_cell
    {D:Set Plane}(J:stockPlaneUnitDisk≃ₜD)
    (rim:∀x,(J x).val∈frontier D ↔ x.val∈sphere (0:Plane) 1) :
    Nonempty (Plane≃ₜ↥(interior D)) := by
  let B:=ball (0:Plane) 1
  let i: B→stockPlaneUnitDisk:=fun x=>⟨x.val,ball_subset_closedBall x.property⟩
  let j:↥(interior D)→D:=fun y=>⟨y.val,interior_subset y.property⟩
  have ci:Continuous i:=continuous_subtype_val.subtype_mk _
  have cj:Continuous j:=continuous_subtype_val.subtype_mk _
  have good(x:B):(J (i x)).val∈interior D:=by
    by_contra bad
    have fr:(J (i x)).val∈frontier D:=⟨subset_closure (J (i x)).property,bad⟩
    have sp:= (rim (i x)).mp fr
    have near:dist x.val 0<1:=x.property
    change dist x.val 0=1 at sp;linarith
  have back(y:↥(interior D)):(J.symm (j y)).val∈B:=by
    have h:dist (J.symm (j y)).val 0 ≤ 1:=(J.symm (j y)).property
    apply lt_of_le_of_ne h;intro eq
    have fr: (J (J.symm (j y))).val∈frontier D:=(rim _).mpr eq
    rw [J.apply_symm_apply] at fr
    exact fr.2 y.property
  let T:B ≃ₜ ↥(interior D):={
    toFun:=fun x=>⟨(J (i x)).val,good x⟩
    invFun:=fun y=>⟨(J.symm (j y)).val,back y⟩
    left_inv:=by intro x;apply Subtype.ext;change (J.symm (J (i x))).val=x.val;rw [J.symm_apply_apply]
    right_inv:=by intro y;apply Subtype.ext;change (J (J.symm (j y))).val=y.val;rw [J.apply_symm_apply]
    continuous_toFun:=(continuous_subtype_val.comp (J.continuous.comp ci)).subtype_mk _
    continuous_invFun:=(continuous_subtype_val.comp (J.symm.continuous.comp cj)).subtype_mk _ }
  exact ⟨Homeomorph.unitBall.trans T⟩
end
end ActualFoldingGrid
open Set Metric Topology OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
/-- The converse side of the logarithm test: an exterior pole always admits
a genuine single-valued logarithm all the way around the true stock boundary.
The bounded disk is contracted intrinsically. Its exterior never needs a chart. -/
theorem every_point_outside_a_bounded_intrinsic_raw_disk_has_one_actual_logarithm_on_its_whole_physical_rim
    {D:Set Plane}(J:stockPlaneUnitDisk≃ₜD)(rim:∀x,(J x).val∈frontier D ↔ x.val∈sphere (0:Plane) 1)
    {c:Plane}(out:c∉D):∃L:C(↥(frontier D),ℂ),
       ∀x:↥(frontier D),Complex.exp (L x)=Complex.orthonormalBasisOneI.repr.symm (x.val-c):=by
  let D0:=stockPlaneUnitDisk
  let Z:=↥(frontier D)
  let E:=Complex.orthonormalBasisOneI.repr.symm
  have dc:IsClosed D:=(an_intrinsically_charted_stock_disk_is_compact_with_a_connected_actual_frontier _ J rim).1.isClosed
  let i:Z→D:=fun z=>⟨z.val,dc.closure_eq.le z.property.1⟩
  have ci:Continuous i:=continuous_subtype_val.subtype_mk _
  let a(z:Z):Plane:=(J.symm (i z)).val
  have ac:Continuous a:=continuous_subtype_val.comp (J.symm.continuous.comp ci)
  have kt(w:Time×Z):w.1.val • a w.2∈closedBall (0:Plane) 1:=by
    have old:‖a w.2‖≤1:=by simpa only [Metric.mem_closedBall,dist_zero_right] using (J.symm (i w.2)).property
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg w.1.property.1]
    exact (mul_le_mul_of_nonneg_left old w.1.property.1).trans (by simpa only [mul_one] using w.1.property.2)
  let p(w:Time×Z):D0:=⟨w.1.val • a w.2,kt w⟩
  have pc:Continuous p:=((continuous_subtype_val.comp continuous_fst).smul (ac.comp continuous_snd)).subtype_mk _
  let G:C(Time×Z,ℂ):=⟨fun w=>E ((J (p w)).val-c),E.continuous.comp ((continuous_subtype_val.comp (J.continuous.comp pc)).sub continuous_const)⟩
  have nz(w:Time×Z):G w≠0:=by
    intro eq;have e:(J (p w)).val=c:=sub_eq_zero.mp (E.injective (eq.trans (map_zero E).symm))
    exact out (e ▸ (J (p w)).property)
  let u:D0:=⟨0,mem_closedBall_self (by norm_num)⟩
  have base:E ((J u).val-c)≠0:=by
    intro eq;have e:(J u).val=c:=sub_eq_zero.mp (E.injective (eq.trans (map_zero E).symm));exact out (e ▸ (J u).property)
  let A:C(Z,ℂ):=ContinuousMap.const _ (Complex.log (E ((J u).val-c)))
  obtain ⟨L,log⟩:=a_nonzero_material_vector_homotopy_transports_its_logarithm G nz A (by
    intro z;have eq:p (0,z)=u:=Subtype.ext (zero_smul _ _)
    change Complex.exp (Complex.log (E ((J u).val-c)))=E ((J (p (0,z))).val-c)
    rw [eq,Complex.exp_log base])
  refine ⟨L,?_⟩;intro x
  have e:p (1,x)=J.symm (i x):=Subtype.ext (one_smul _ _)
  have q:=log x;change Complex.exp (L x)=E ((J (p (1,x))).val-c) at q
  rw [e,J.apply_symm_apply] at q;exact q
end
end ActualFoldingGrid
open Set Metric Topology OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
/-- Simultaneous zero winding for *every* contour in one common genuine
positive neighborhood of the original material, and *all* external
observers. The logarithm is continuous jointly as the observer moves:
we normalize by the observer's vector to one fixed genuine sheet point,
rather than choosing incompatible branches one observer at a time. -/
theorem one_continuous_joint_logarithm_reads_every_near_material_point_and_every_outside_observer_of_an_arbitrary_registered_blank
    (P:Blank):∃c:P.region,∀ ε:ℝ,0<ε → ∃ ρ:ℝ,0<ρ ∧
     ∃L:C((↥(thickening ρ P.region) × ↥((thickening ε P.region)ᶜ)),ℂ),
       ∀x:↥(thickening ρ P.region),∀y:↥((thickening ε P.region)ᶜ),
       Complex.exp (L (x,y))*Complex.orthonormalBasisOneI.repr.symm (c.val-y.val) =
         Complex.orthonormalBasisOneI.repr.symm (x.val-y.val) := by
  obtain ⟨c,all⟩:=every_genuine_raw_stock_contracts_one_whole_positive_thickness_planar_neighborhood_inside_each_larger_tube P
  refine ⟨c,?_⟩;intro ε ep
  obtain ⟨ρ,rp,H,start,last⟩:=all ε ep
  let U:=↥(thickening ρ P.region)
  let Y:=↥((thickening ε P.region)ᶜ)
  let E:=Complex.orthonormalBasisOneI.repr.symm
  have eqzero(x:Plane)(y:Y)(mem:x∈thickening ε P.region):E (x-y.val)≠0:=by
    intro z;have yz:x=y.val:=sub_eq_zero.mp (E.injective (z.trans (map_zero E).symm))
    exact y.property (yz ▸ mem)
  have dn(y:Y):E (c.val-y.val)≠0:=eqzero c.val y (self_subset_thickening ep _ c.property)
  let G(t:Time)(x:U)(y:Y):ℂ:= E ((H (unitInterval.symm t,x)).val-y.val) / E (c.val-y.val)
  have obs:Continuous (fun z:Time×(U×Y)=>z.2.2.val):=continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have moving:Continuous (fun z:Time×(U×Y)=>(H (unitInterval.symm z.1,z.2.1)).val):=continuous_subtype_val.comp
    (H.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)))
  have cn:Continuous (fun z:Time×(U×Y)=>G z.1 z.2.1 z.2.2):=by
    unfold G
    apply Continuous.div
    · exact E.continuous.comp (moving.sub obs)
    · exact E.continuous.comp (continuous_const.sub obs)
    · intro z;exact dn z.2.2
  let G':C(Time×(U×Y),ℂ):=⟨fun z=>G z.1 z.2.1 z.2.2,cn⟩
  have nz(z:Time×(U×Y)):G' z≠0:=div_ne_zero (eqzero _ _ (H _).property) (dn _)
  let A:C(U×Y,ℂ):=ContinuousMap.const _ 0
  have first(z:U×Y):Complex.exp (A z)=G' (0,z):=by
    change Complex.exp 0=E ((H (unitInterval.symm 0,z.1)).val-z.2.val)/E (c.val-z.2.val)
    rw [unitInterval.symm_zero,last,div_self (dn _),Complex.exp_zero]
  obtain ⟨L,log⟩:=a_nonzero_material_vector_homotopy_transports_its_logarithm G' nz A first
  refine ⟨ρ,rp,L,?_⟩;intro x y
  have eq:=log (x,y)
  change Complex.exp (L (x,y))=E ((H (unitInterval.symm 1,x)).val-y.val)/E (c.val-y.val) at eq
  rw [unitInterval.symm_one,start] at eq
  exact (eq_div_iff (dn y)).mp eq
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
open Set Metric Topology OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
/-- A true interior pole has nonzero boundary obstruction for any embedded
bounded marked disk. We do not assume the outside is a disk, polygonal
Schoenflies, an oriented edge count, or a numerical index computation. We
carry a supposed boundary log to the whole punctured bounded side, using
the off-center radial deformation in the intrinsic chart. The small actual
Euclidean circle about the pole gives the contradiction. -/
theorem the_boundary_of_an_intrinsically_marked_bounded_material_disk_cannot_admit_a_single_argument_about_any_genuine_interior_point
    {D:Set Plane}(J:stockPlaneUnitDisk≃ₜD)
    (rim:∀x,(J x).val∈frontier D ↔ x.val∈sphere (0:Plane) 1)
    {y:Plane}(yi:y∈interior D)(L:C(↥(frontier D),ℂ))
    (log:∀x:↥(frontier D),Complex.exp (L x)=Complex.orthonormalBasisOneI.repr.symm (x.val-y)) : False:=by
  let K:=closedBall (0:Plane) 1
  let c:=J.symm ⟨y,interior_subset yi⟩
  have cy:(J c).val=y:=congrArg Subtype.val (J.apply_symm_apply _)
  have ci:c.val∈interior K:=by
    rw [show interior K=ball (0:Plane) 1 from interior_closedBall _ (by norm_num)]
    change dist c.val 0<1
    apply lt_of_le_of_ne (show dist c.val 0≤1 from c.property)
    intro eq
    have d: (J c).val∈frontier D:=(rim c).mpr eq
    rw [cy] at d;exact d.2 yi
  obtain ⟨Q,H,fst,lst⟩:=one_continuous_radial_correspondence_moves_the_entire_punctured_material_cell_between_its_true_frontier_and_its_original_labels
    K (convex_closedBall _ _) (isCompact_closedBall _ _) c.val ci
  let Z:=↥(D \ {y})
  let P0:=↥(K \ {c.val})
  let inc:Z→D:=fun z=>⟨z.val,z.property.1⟩
  have ic:Continuous inc:=continuous_subtype_val.subtype_mk _
  let a(z:Z):=J.symm (inc z)
  have an(z:Z):(a z).val≠c.val:=by
    intro eq;have e:a z=c:=Subtype.ext eq
    have h:inc z=J c:=by rw [←e];exact (J.apply_symm_apply _).symm
    exact z.property.2 ((congrArg Subtype.val h).trans cy)
  let A:C(Z,P0):=⟨fun z=>⟨(a z).val,(a z).property,an z⟩,
    (continuous_subtype_val.comp (J.symm.continuous.comp ic)).subtype_mk _⟩
  let q(z:Z):stockPlaneUnitDisk:=⟨(Q (A z)).val,isClosed_closedBall.closure_eq.le (Q (A z)).property.1⟩
  have qc:Continuous q:=(continuous_subtype_val.comp (Q.continuous.comp A.continuous)).subtype_mk _
  have qs(z:Z):(q z).val∈sphere (0:Plane) 1:=by
    have hh: (q z).val∈frontier (closedBall (0:Plane) 1):=(Q (A z)).property
    rwa [frontier_closedBall _ (by norm_num)] at hh
  let S:C(Z,↥(frontier D)):=⟨fun z=>⟨(J (q z)).val,(rim _).mpr (qs z)⟩,
    (continuous_subtype_val.comp (J.continuous.comp qc)).subtype_mk _⟩
  let m(w:Time×Z):P0:=H (w.1,A w.2)
  have cm:Continuous m:=H.continuous.comp (continuous_fst.prodMk (A.continuous.comp continuous_snd))
  let p(w:Time×Z):stockPlaneUnitDisk:=⟨(m w).val,(m w).property.1⟩
  have pc:Continuous p:=(continuous_subtype_val.comp cm).subtype_mk _
  let E:=Complex.orthonormalBasisOneI.repr.symm
  let G:C(Time×Z,ℂ):=⟨fun w=>E ((J (p w)).val-y),
    E.continuous.comp ((continuous_subtype_val.comp (J.continuous.comp pc)).sub continuous_const)⟩
  have gn(w:Time×Z):G w≠0:=by
    intro eq
    have h:(J (p w)).val=y:=sub_eq_zero.mp (E.injective (eq.trans (map_zero E).symm))
    exact (m w).property.2 (congrArg Subtype.val (J.injective (Subtype.ext (h.trans cy.symm))))
  have initial(z:Z):Complex.exp ((L.comp S) z)=G (0,z):=by
    have e:p (0,z)=q z:=Subtype.ext (fst (A z))
    change Complex.exp (L (S z))=E ((J (p (0,z))).val-y)
    rw [e];exact log (S z)
  obtain ⟨F,zlog⟩:=a_nonzero_material_vector_homotopy_transports_its_logarithm G gn (L.comp S) initial
  apply an_actual_ambient_interior_point_of_any_stock_region_has_no_logarithm_on_the_region_punctured_there yi F
  intro x;have ex:p (1,x)=a x:=Subtype.ext (lst (A x))
  have v:=zlog x;change Complex.exp (F x)=E ((J (p (1,x))).val-y) at v
  rw [ex,show J (a x)=inc x from J.apply_symm_apply _] at v;exact v
end
end ActualFoldingGrid
open Set Metric Topology OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
/-- Uniform *filled-side* control. Every bounded marked disk with rim in
the same thin genuine material neighborhood stays inside the larger tube,
regardless of its shape, edge count, chart distortion, or whether the rim
encloses all of the original stock. Only the rim is tested. -/
theorem every_intrinsically_filled_disk_with_boundary_sufficiently_close_to_a_registered_stock_stays_wholly_close_to_that_stock
    (P:Blank)(ε:ℝ)(ep:0<ε):∃ρ:ℝ,0<ρ ∧
       ∀(D:Set Plane)(J:stockPlaneUnitDisk≃ₜD),
       (∀x,(J x).val∈frontier D ↔ x.val∈sphere (0:Plane) 1) →
       frontier D⊆thickening ρ P.region → D⊆thickening ε P.region:=by
  obtain ⟨c,all⟩:=one_continuous_joint_logarithm_reads_every_near_material_point_and_every_outside_observer_of_an_arbitrary_registered_blank P
  obtain ⟨ρ,rp,L,gap⟩:=all ε ep
  refine ⟨ρ,rp,?_⟩;intro D J mark near y yd
  by_contra out
  let Y:=↥((thickening ε P.region)ᶜ)
  let w:Y:=⟨y,out⟩
  let E:=Complex.orthonormalBasisOneI.repr.symm
  have nz:E (c.val-y)≠0:=by
    intro eq;have ey:c.val=y:=sub_eq_zero.mp (E.injective (eq.trans (map_zero E).symm))
    exact out (ey ▸ self_subset_thickening ep _ c.property)
  let a:C(↥(frontier D),↥(thickening ρ P.region)):=⟨fun z=>⟨z.val,near z.property⟩,
    continuous_subtype_val.subtype_mk _⟩
  let T:C(↥(frontier D),ℂ):=⟨fun z=>L (a z,w)+Complex.log (E (c.val-y)),
    (L.continuous.comp (a.continuous.prodMk continuous_const)).add continuous_const⟩
  have log(z:↥(frontier D)): Complex.exp (T z)=E (z.val-y):=by
    change Complex.exp (L (a z,w)+Complex.log (E (c.val-y)))=_
    rw [Complex.exp_add,Complex.exp_log nz];exact gap (a z) w
  have non:y∉frontier D:=by
    intro rim;have z:=log ⟨y,rim⟩
    change Complex.exp _=E (y-y) at z
    rw [sub_self,map_zero] at z;exact Complex.exp_ne_zero _ z
  have yi:y∈interior D:=by by_contra neg;exact non ⟨subset_closure yd,neg⟩
  exact the_boundary_of_an_intrinsically_marked_bounded_material_disk_cannot_admit_a_single_argument_about_any_genuine_interior_point J mark yi T log
end
end ActualFoldingGrid
open Set Metric Topology OMA.S_mo_395834
namespace FoldedConvexVertex.RelativeAmbientFlow
noncomputable section
end
end FoldedConvexVertex.RelativeAmbientFlow
end

section
open Set Metric Topology OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
/-- Each exact positive distance level, not just the union of a collar,
detects each actual material mark. The proof does not need the level to
be a manifold, a polygon, or connected. It assumes not even closedness
of the bounded stock. -/
theorem every_exact_positive_distance_level_around_any_bounded_material_stock_has_no_single_logarithm_about_any_stock_point
    (K:Set Plane)(kb:Bornology.IsBounded K)(c:Plane)(ck:c∈K)(η:ℝ)(ep:0<η)
    (L:C(↥{x:Plane|infDist x K=η},ℂ))
    (log:∀x:↥{x:Plane|infDist x K=η},Complex.exp (L x)=Complex.orthonormalBasisOneI.repr.symm (x.val-c)) : False:=by
  classical
  let d:Plane→ℝ:=fun x=>infDist x K
  have cd:Continuous d:=continuous_infDist_pt K
  let S:Set Plane:={x|d x=η}
  have close:IsClosed S:=isClosed_eq cd continuous_const
  obtain ⟨A,extn⟩:=L.exists_restrict_eq close
  let E:=Complex.orthonormalBasisOneI.repr
  let F(x:Plane):Plane:=if d x ≤ η then E (Complex.exp (A x)) else x-c
  have cf:Continuous F:=by
    apply continuous_if_le cd continuous_const
      (E.continuous.comp (Complex.continuous_exp.comp A.continuous)).continuousOn
      (continuous_id.sub continuous_const).continuousOn
    intro x h
    let s:S:=⟨x,h⟩
    have H:A x=L s:=congrArg (fun f:C(S,ℂ)=>f s) extn
    change E (Complex.exp (A x))=x-c
    rw [H,log];exact E.apply_symm_apply _
  have no(x:Plane):F x≠0:=by
    dsimp only [F];split_ifs with h
    · intro eq;exact Complex.exp_ne_zero _ (E.injective (eq.trans (map_zero E).symm))
    · intro eq;have ex:x=c:=sub_eq_zero.mp eq
      apply h;change infDist x K ≤ η;rw [ex,infDist_zero_of_mem ck];exact ep.le
  obtain ⟨M,cover⟩:=(isBounded_iff_subset_closedBall c).mp kb
  let R:=|M|+η+1
  have rp:0<R:=by dsimp only [R];positivity
  let q(t:Time):Plane:=c+R • realStockTurn t.val
  have cq:Continuous q:=(continuous_const (y:=c)).add ((continuous_const (y:=R)).smul
    (realStockTurn_full_coordinate.1.comp continuous_subtype_val))
  have rad(t:Time):dist (q t) c=R:=by
    simp [q,dist_eq_norm,norm_smul,Real.norm_eq_abs,abs_of_pos rp,realStockTurn_full_coordinate.2.2.1]
  have far(t:Time):η<d (q t):=by
    apply lt_of_lt_of_le (show η<η+1 by linarith)
    apply (le_infDist ⟨c,ck⟩).mpr
    intro y hy
    have b:dist y c ≤ M:=cover hy
    have tr:=dist_triangle (q t) y c
    rw [rad] at tr;dsimp only [R] at tr;linarith [le_abs_self M]
  let G:C(Plane,Plane):=⟨fun x=>R⁻¹ • F x,(continuous_const (y:=R⁻¹)).smul cf⟩
  let Q:C(Time,Plane):=⟨q,cq⟩
  let T:C(Time,ℝ):=⟨fun t=>t.val,continuous_subtype_val⟩
  have eq:Q 0=Q 1:=by
    change c+R • realStockTurn 0=c+R • realStockTurn 1
    have u:realStockTurn 1=realStockTurn 0:=by simpa using realStockTurn_full_coordinate.2.1 (0:ℝ)
    rw [u]
  have near(t:Time):dist (G (Q t)) (realStockTurn (T t))<1:=by
    change dist (R⁻¹ • (if d (q t) ≤ η then E (Complex.exp (A (q t))) else q t-c)) (realStockTurn t.val)<1
    rw [if_neg (not_le_of_gt (far t)),show q t-c=R • realStockTurn t.val by dsimp only [q];abel,
      smul_smul,inv_mul_cancel₀ rp.ne',one_smul,dist_self];norm_num
  obtain ⟨y,zero⟩:=every_simply_connected_filling_of_a_faithful_winding_lane_meets_the_missing_center
    G Q eq T (i:=0) (j:=1) (by decide) (by change (0:ℝ)=(0:ℕ); norm_num) (by change (1:ℝ)=(1:ℕ); norm_num) near
  exact (no y) ((smul_eq_zero.mp zero).resolve_left (inv_ne_zero rp.ne'))
end
end ActualFoldingGrid
open Set Metric Topology OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
/-- Connectedness of the neighborhood is unnecessary. Pasting over actual
open path components makes nonliftability detectable in a single component. -/
theorem one_path_component_of_any_unlogged_locally_path_connected_metric_material_reading_has_a_real_nontrivial_turn
    {X:Type*}[TopologicalSpace X][LocallyPathConnectedSpace X][NormalSpace X]
    (F:C(X,ℂ))(nz:∀x,F x≠0)(bad:¬∃B:C(X,ℂ),∀x,Complex.exp (B x)=F x):
    ∃b:X,∃Q:Path b b,∃L:C(Time,ℂ),(∀t,Complex.exp (L t)=F (Q t)) ∧
        ∃n:ℤ,n≠0 ∧ L 1=L 0+n*(2*Real.pi*Complex.I):=by
  classical
  have some:∃b:X,¬∃A:C(↥(pathComponent b),ℂ),∀y:↥(pathComponent b),Complex.exp (A y)=F y.val:=by
    by_contra! h
    let T:={S:Set X // ∃b:X,S=pathComponent b}
    have localLift(s:T):∃A:C(X,ℂ),∀y∈s.val,Complex.exp (A y)=F y:=by
      obtain ⟨S,⟨b,rfl⟩⟩:=s
      obtain ⟨B,hB⟩:=h b
      obtain ⟨A,eq⟩:=B.exists_restrict_eq (IsClopen.pathComponent b).isClosed
      refine ⟨A,?_⟩;intro x hx
      let z:↥(pathComponent b):=⟨x,hx⟩
      have ex:A x=B z:=congrArg (fun f:C(↥(pathComponent b),ℂ)=>f z) eq
      rw [ex];exact hB z
    choose A evalA using localLift
    let pc(x:X):T:=⟨pathComponent x,x,rfl⟩
    let f(x:X):ℂ:=A (pc x) x
    have cf:Continuous f:=by
      apply continuous_iff_continuousAt.mpr;intro x
      apply ((A (pc x)).continuous.continuousAt).congr_of_eventuallyEq
      filter_upwards [(IsOpen.pathComponent x).mem_nhds (mem_pathComponent_self x)] with y hy
      have e:pc y=pc x:=Subtype.ext (pathComponent_congr hy)
      change A (pc y) y=A (pc x) y;rw [e]
    exact bad ⟨⟨f,cf⟩,fun x=>evalA (pc x) x (mem_pathComponent_self x)⟩
  obtain ⟨b,hb⟩:=some
  let S:=pathComponent b
  letI:PathConnectedSpace S:=isPathConnected_iff_pathConnectedSpace.mp isPathConnected_pathComponent
  letI:LocallyPathConnectedSpace S:=(IsOpen.pathComponent b).locallyPathConnectedSpace
  let j:C(S,X):=⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨q,L,e,n,nn,last⟩:=one_true_closed_neighborhood_route_has_a_nonzero_integer_material_turn
    (F.comp j) (fun x=>nz x.val) (⟨b,mem_pathComponent_self b⟩:S) hb
  exact ⟨b,q.map j.continuous,L,e,n,nn,last⟩
/-- The nonzero log degree is retained on a genuinely simple polygon,
entirely in the prescribed possibly disconnected open region. -/
theorem every_open_material_region_with_a_nonzero_unlogged_read_contains_a_simple_charged_straight_polygon
    (F:C(Plane,ℂ))(U:Set Plane)(op:IsOpen U)(nz:∀z∈U,F z≠0)
    (bad:¬∃B:C(U,ℂ),∀z:U,Complex.exp (B z)=F z.val){δ:ℝ}(dp:0<δ):
    ∃n:ℕ,∃X:ℕ→stockChartNode,simpleChartDrawing n (fun i=>(X i).1) ∧
     (∃c:ℤ,c≠0 ∧ (X n).2=(X 0).2+c*(2*Real.pi*Complex.I)) ∧
      ∀i,i < n → certifiedChartEdge F U δ (X i) (X (i+1)):=by
  letI:LocallyPathConnectedSpace U:=op.locallyPathConnectedSpace
  obtain ⟨b,q,L,read,k,kn,last⟩:=one_path_component_of_any_unlogged_locally_path_connected_metric_material_reading_has_a_real_nontrivial_turn
    (F.restrict U) (fun x=>nz _ x.property) bad
  let Q:C(Time,Plane):=⟨fun t=>(q t).val,continuous_subtype_val.comp q.continuous⟩
  obtain ⟨m,x,l,first,term,l0,lm,edges⟩:=every_true_logged_chart_path_has_a_finite_exact_polygonal_replacement
    F U op Q L (fun t=>(q t).property) read dp
  let Y(i:ℕ):stockChartNode:=(x i,l i)
  have closed:(Y m).1=(Y 0).1:=by
    change x m=x 0;rw [term,first];exact congrArg Subtype.val (q.target.trans q.source.symm)
  exact every_finite_chart_circuit_with_nonzero_integral_material_charge_contains_a_simple_one Y closed kn
    (show l m=l 0+(k:ℂ)*(2*Real.pi*Complex.I) by rw [lm,l0,last]) edges
end
end ActualFoldingGrid
open Set Metric Topology OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
/-- Arbitrarily thin *outer* polygonal cells around the entire physical
registered stock. All material labels, including every raw boundary label,
are strictly interior to a single bounded planar cell. No global
Schoenflies or given ambient extension of the stock parametrization is
assumed. This also supplies a uniform throat through any open neighborhood
of the flat physical stock for the spatial placement theorem. -/
theorem arbitrarily_close_finite_simple_planar_cells_strictly_enclose_all_material_labels_of_any_original_registered_blank
    (P:Blank)(ε:ℝ)(ep:0<ε):
    ∃(n:ℕ)(v:ℕ→Plane)(D:Set Plane),simpleChartDrawing n v ∧ IsCompact D ∧
       frontier D=stockPolygonTrace n v ∧ P.region⊆interior D ∧ D⊆thickening ε P.region ∧
       Nonempty (Plane≃ₜ↥(interior D)):=by
  obtain ⟨ρ,rp,fill⟩:=every_intrinsically_filled_disk_with_boundary_sufficiently_close_to_a_registered_stock_stays_wholly_close_to_that_stock P ε ep
  let J:=P.disk.some
  let c:Plane:=(J.symm (0,0)).val
  have ck:c∈P.region:=(J.symm (0,0)).property
  have kc:IsCompact P.region:=isCompact_iff_compactSpace.mpr J.symm.compactSpace
  have conn:IsPreconnected P.region:=by
    let j:C(Time×Time,Plane):=⟨fun z=>(J.symm z).val,continuous_subtype_val.comp J.symm.continuous⟩
    have ran:range j=P.region:=by
      ext z;constructor
      · rintro ⟨t,rfl⟩;exact (J.symm t).property
      · intro zP;refine ⟨J ⟨z,zP⟩,congrArg Subtype.val (J.symm_apply_apply _)⟩
    rw [←ran];exact isPreconnected_range j.continuous
  let U:=thickening ρ P.region \ P.region
  have op:IsOpen U:=isOpen_thickening.sdiff kc.isClosed
  let E:=Complex.orthonormalBasisOneI.repr.symm
  let F:C(Plane,ℂ):=⟨fun x=>E (x-c),E.continuous.comp (continuous_id.sub continuous_const)⟩
  have fn(z:Plane)(hz:z∈U):F z≠0:=by
    intro eq;have ex:z=c:=sub_eq_zero.mp (E.injective (eq.trans (map_zero E).symm))
    exact hz.2 (ex.symm ▸ ck)
  have no:¬∃B:C(U,ℂ),∀x:U,Complex.exp (B x)=F x.val:=by
    rintro ⟨B,hB⟩
    let S:={x:Plane|infDist x P.region=ρ/2}
    have inside:S⊆U:=by
      intro x hx;have val:infDist x P.region=ρ/2:=hx
      constructor
      · exact (show x∈thickening ρ P.region from
          (mem_thickening_iff_infDist_lt ⟨c,ck⟩).mpr (val.trans_lt (half_lt_self rp)))
      · intro xp;rw [infDist_zero_of_mem xp] at val;linarith
    let inc:C(S,U):=⟨fun z=>⟨z.val,inside z.property⟩,continuous_subtype_val.subtype_mk _⟩
    exact every_exact_positive_distance_level_around_any_bounded_material_stock_has_no_single_logarithm_about_any_stock_point
      P.region kc.isBounded c ck (ρ/2) (half_pos rp) (B.comp inc) (fun z=>hB (inc z))
  obtain ⟨n,X,simple,⟨k,kn,last⟩,edges⟩:=every_open_material_region_with_a_nonzero_unlogged_read_contains_a_simple_charged_straight_polygon
     F U op fn no (δ:=1) zero_lt_one
  let v(i:ℕ):Plane:=(X i).1
  obtain ⟨D,H,rim,mark⟩:=every_finite_genuinely_simple_material_stock_polygon_bounds_an_intrinsically_parametrized_marked_disk n v simple
  have dc: IsCompact D:=(an_intrinsically_charted_stock_disk_is_compact_with_a_connected_actual_frontier _ H mark).1
  have inside(i:ℕ)(lim:i<n):segment ℝ (v i) (v (i+1))⊆frontier D:=by
    intro x hx;rw [rim];exact ⟨i,lim,hx⟩
  have ru:frontier D⊆U:=by
    intro x hx;rw [rim] at hx
    obtain ⟨i,lim,hx⟩:=hx
    obtain ⟨_,_,_,_,room,_,_,seg,_⟩:=edges i lim
    exact room (seg hx)
  have ci:c∈D:=by
    by_contra out
    obtain ⟨L,log⟩:=every_point_outside_a_bounded_intrinsic_raw_disk_has_one_actual_logarithm_on_its_whole_physical_rim H mark out
    have sz:=simple.1
    have start:v 0∈frontier D:=inside 0 (by omega) (left_mem_segment _ _ _)
    have z:=a_finite_true_spherical_chart_polygon_in_a_single_logged_interval_has_zero_charge X edges inside L log start simple.2.1.symm
    have ne:(k:ℂ)*(2*Real.pi*Complex.I)≠0:=mul_ne_zero (by exact_mod_cast kn) (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
    apply ne;linear_combination z-last
  have dis:Disjoint P.region (frontier D):=Set.disjoint_left.mpr fun _ hp hf=>(ru hf).2 hp
  have sit:P.region⊆interior D:=(connected_material_chart_set_missing_a_closed_rim_lies_on_one_side conn dc.isClosed dis).resolve_right (fun opp=>opp ck ci)
  exact ⟨n,v,D,simple,dc,rim,sit,fill D H mark (fun _ hx=>(ru hx).1),
    the_ordinary_interior_of_any_intrinsically_marked_stock_disk_is_an_open_planar_cell H mark⟩
end
end ActualFoldingGrid
end

section
open Set Topology Metric OMA.S_mo_395834 FoldedConvexVertex.RelativeAmbientFlow
namespace ActualFoldingGrid
noncomputable section
/-- This needs no global planar rechart and no convexity whatever. A
three-dimensional chart on an arbitrary open neighborhood of the genuine
stock which agrees with its rigid mark *only on the material* already agrees
on all the stock with one homeomorphism of the entire ambient space. The
auxiliary outer Jordan cell can be chosen inside the given neighborhood. -/
theorem one_local_solid_chart_on_the_whole_marked_material_of_any_genuine_possibly_nonconvex_blank_globalizes_exactly_on_every_original_label
    (P:Blank)(c:P.region)(A:Plane→ᵃⁱ[ℝ]Space)(r:ℝ)(rp:0<r)(inside:ball c.val r⊆P.region)
    (e:OpenPartialHomeomorph Space Space)(dom:∀p:P.region,flat p.val∈e.source)
    (mark:∀p:P.region,dist p.val c.val<r → e (flat p.val)=A p.val):
    ∃H:Space≃ₜSpace,∀p:P.region,H (flat p.val)=e (flat p.val):=by
  classical
  letI:CompactSpace P.region:=P.disk.some.symm.compactSpace
  have pc:IsCompact P.region:=isCompact_iff_compactSpace.mpr inferInstance
  let N:=materialPlaneAndNormal.toContinuousLinearEquiv.toHomeomorph
  have cf:Continuous flat:=by
    change Continuous (fun x:Plane=>N (x,(0:ℝ)))
    exact N.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨δ,dp,room⟩:=pc.exists_cthickening_subset_open (e.open_source.preimage cf)
    (fun p hp=>dom ⟨p,hp⟩)
  obtain ⟨_,_,D,_,_,_,pin,dclose,⟨B⟩⟩:=arbitrarily_close_finite_simple_planar_cells_strictly_enclose_all_material_labels_of_any_original_registered_blank P δ dp
  let cD:↥(interior D):=⟨c.val,pin c.property⟩
  let J:Plane≃ₜ↥(interior D):=(Homeomorph.addLeft (B.symm cD)).trans B
  have at0:J 0=cD:=by
    change B (B.symm cD+0)=cD;rw [add_zero,B.apply_symm_apply]
  let Jv(x:Plane):Plane:=(J x).val
  have jc:Continuous Jv:=continuous_subtype_val.comp J.continuous
  letI:Nonempty (interior D):=⟨cD⟩
  have oi:Topology.IsOpenEmbedding (Subtype.val:↥(interior D)→Plane):=isOpen_interior.isOpenEmbedding_subtypeVal
  let C:=oi.toOpenPartialHomeomorph (Subtype.val:↥(interior D)→Plane)
  let W:=J.toOpenPartialHomeomorph.trans C
  have ws(x:Plane):x∈W.source:=⟨mem_univ _,mem_univ _⟩
  have wv(x:Plane):W x=Jv x:=rfl
  let j:OpenPartialHomeomorph (Plane×ℝ) Space:=(W.prod (Homeomorph.refl ℝ).toOpenPartialHomeomorph).trans N.toOpenPartialHomeomorph
  have js(x:Plane):(x,(0:ℝ))∈j.source:=⟨⟨ws x,mem_univ _⟩,mem_univ _⟩
  have jv(x:Plane):j (x,(0:ℝ))=flat (Jv x):=rfl
  have ev(x:Plane):j (x,(0:ℝ))∈e.source:=by
    rw [jv];exact room (thickening_subset_cthickening δ P.region (dclose (interior_subset (J x).property)))
  let pre(p:P.region):Plane:=J.symm ⟨p.val,pin p.property⟩
  have cc:Continuous pre:=J.symm.continuous.comp (by apply Continuous.subtype_mk;exact continuous_subtype_val)
  obtain ⟨b,hb⟩:=(isCompact_range cc).bddAbove_image (f:=fun u:Plane=>‖u‖) continuous_norm.continuousOn
  let S:=closedBall (0:Plane) (|b|+1) ×ˢ ({0}:Set ℝ)
  have scomp:IsCompact S:=(isCompact_closedBall _ _).prod isCompact_singleton
  have sz:(0:Plane×ℝ)∈S:=by
    constructor
    · change dist (0:Plane) 0≤|b|+1;rw [dist_self];positivity
    · rfl
  have star:∀u∈S,∀t:ℝ,0≤t → t≤1 → t • u∈S:=by
    rintro ⟨x,z⟩ ⟨hx,hz⟩ t tn tl;change z=0 at hz;subst z
    constructor
    · change dist (t • x) 0 ≤ |b|+1
      rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg tn]
      exact (mul_le_of_le_one_left (norm_nonneg x) tl).trans (by simpa only [mem_closedBall,dist_zero_right] using hx)
    · change t • (0:ℝ)=0;exact smul_zero _
  let k:=j.trans e
  have ss:S⊆j.source:=by rintro ⟨x,z⟩ ⟨_,hz⟩;change z=0 at hz;subst z;exact js x
  have ds:S⊆k.source:=by rintro ⟨x,z⟩ ⟨_,hz⟩;change z=0 at hz;subst z;exact ⟨js x,ev x⟩
  obtain ⟨Q,_,_,_,lift,last⟩:=OMA.R_mo_395834_R1_H3_R1_H2_R1.every_affine_isometry_of_the_original_sheet_has_an_actual_rigid_ambient_path A
  obtain ⟨h,hp,small⟩:=Metric.continuousAt_iff.mp (jc.continuousAt (x:=0)) r rp
  obtain ⟨H,works⟩:=GenuineLocalSolidExtension.two_local_ambient_pockets_with_a_common_material_germ_have_a_global_transition_on_their_whole_star_parameter_stock
    j k S scomp sz star ss ds Q.toHomeomorph h hp (by
      rintro ⟨x,z⟩ ⟨_,hz⟩ hn;change z=0 at hz;subst z
      have hh:dist x 0<h:=by simpa [Prod.norm_def,dist_zero_right] using hn
      have nn:=small hh;change dist (Jv x) (J 0).val<r at nn;rw [at0] at nn
      let p:P.region:=⟨Jv x,inside nn⟩
      change Q (j (x,0))=e (j (x,0));rw [jv]
      exact ((last (flat (Jv x))).symm.trans (lift (Jv x))).trans (mark p nn).symm)
  refine ⟨H,?_⟩;intro p
  have val:Jv (pre p)=p.val:=congrArg Subtype.val (J.apply_symm_apply _)
  have inS:(pre p,(0:ℝ))∈S:=by
    refine ⟨?_,rfl⟩
    change dist (pre p) 0≤|b|+1;rw [dist_zero_right]
    exact (hb (mem_image_of_mem _ (mem_range_self p))).trans (by linarith [le_abs_self b])
  have matchH:=works _ inS
  change H (j (pre p,0))=e (j (pre p,0)) at matchH
  rwa [jv,val] at matchH
end
end ActualFoldingGrid
end

section
open Set Topology Metric Filter OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
/-- This is a genuine small ambient homeomorphism, not merely a material
field: all points of a physical ball are pushed along one direction and the
whole exterior is fixed. On a flattened closed boundary window pointing
inward takes all boundary labels of the open support into the interior. -/
theorem one_bounded_true_stock_ball_admits_an_arbitrarily_small_local_ambient_push_in_one_prescribed_nondegenerate_inward_direction
    (c:Plane)(r:ℝ)(rp:0<r)(v:Plane)(vn:‖v‖<1):
    ∃A:Plane≃ₜPlane,(∀x:Plane,A x=x+(max 0 (r-dist x c)) • v) ∧
      (∀x∉ball c r,A x=x) ∧ (∀x:Plane,dist (A x) x≤r*‖v‖):=by
  let k(x:Plane):ℝ:=max 0 (r-dist x c)
  let f(x:Plane):Plane:=x+k x • v
  have lip(x y:Plane):|k x-k y|≤dist x y:=by
    dsimp [k];rw [max_comm 0,max_comm 0]
    apply (abs_max_sub_max_le_abs _ _ _).trans
    have e:(r-dist x c)-(r-dist y c)= -(dist x c-dist y c):=by ring
    rw [e,abs_neg];exact abs_dist_sub_le x y c
  let I:=ContinuousLinearEquiv.refl ℝ Plane
  have approx:ApproximatesLinearOn f (I:Plane→L[ℝ]Plane) univ ‖v‖₊:=by
    intro x _ y _
    have eq:f x-f y-I (x-y)=(k x-k y) • v:=by
      change (x+k x • v)-(y+k y • v)-(x-y)=(k x-k y) • v
      rw [sub_smul];abel
    change ‖f x-f y-I (x-y)‖ ≤ ‖v‖*‖x-y‖
    rw [eq,norm_smul,Real.norm_eq_abs]
    change |k x-k y| * ‖v‖≤‖v‖*‖x-y‖
    rw [mul_comm ‖v‖,←dist_eq_norm];exact mul_le_mul_of_nonneg_right (lip x y) (norm_nonneg v)
  have hc:Subsingleton Plane ∨ ‖v‖₊ < ‖(I.symm:Plane→L[ℝ]Plane)‖₊⁻¹:=by
    right;change ‖v‖₊< ‖ContinuousLinearMap.id ℝ Plane‖₊⁻¹
    rw [ContinuousLinearMap.nnnorm_id,inv_one];exact vn
  let A:=approx.toHomeomorph f hc
  have av(x:Plane):A x=f x:=rfl
  refine ⟨A,av,?_,?_⟩
  · intro x nx;have h:r≤dist x c:=le_of_not_gt nx
    rw [av];simp [f,k,max_eq_left (sub_nonpos.mpr h)]
  · intro x;rw [av,dist_eq_norm]
    change ‖x+k x • v-x‖≤r*‖v‖
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (le_max_left (0:ℝ) (r-dist x c))]
    exact mul_le_mul_of_nonneg_right (max_le rp.le (sub_le_self _ dist_nonneg)) (norm_nonneg v)
end
end ActualFoldingGrid
open Set Topology Metric Filter OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
/-- An entire true boundary neighborhood, of size independent of the
requested displacement, can be pushed into the interior, fixing its exterior
and preserving the stock. This holds even in a distorted coordinate window:
compactness, not a Lipschitz bound on the boundary chart, controls the move. -/
theorem one_true_radially_faithful_halfplane_window_admits_an_arbitrarily_small_ambient_map_taking_its_entire_material_ball_strictly_inward
    (K:Set Plane)(p:Plane)(A:Plane≃ₜPlane)(r R:ℝ)(rp:0<R)(room:2*R<r)
    (rad:∀x:Plane,‖A x‖=dist x p)(side:∀x∈ball p r,(x∈K ↔ 0≤(A x) 1))
    (ε:ℝ)(ep:0<ε):
    ∃G:Plane≃ₜPlane,(∀x:Plane,dist (G x) x<ε) ∧ (∀x∉ball p R,G x=x) ∧
      ∀x∈K,x∈ball p R → G x∈interior K:=by
  obtain ⟨δ,dp,lim⟩:=Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0:Plane) r).uniformContinuousOn_of_continuous A.symm.continuous.continuousOn) ε ep
  let t:=min (1/2:ℝ) (δ/(2*R))
  have tp:0<t:=lt_min (by norm_num) (div_pos dp (by linarith))
  have tl:t<1:=(min_le_left _ _).trans_lt (by norm_num)
  have pay:R*t<δ:=by
    have e: t*(2*R)≤δ:=(le_div_iff₀ (by linarith : 0<2*R)).mp (min_le_right (1/2:ℝ) _)
    linarith only [e,dp]
  let v:Plane:=!₂[0,t]
  have vn:‖v‖=t:=by
    have eq:=EuclideanSpace.real_norm_sq_eq v
    simp only [Fin.sum_univ_two] at eq
    change ‖v‖^2=(0:ℝ)^2+t^2 at eq
    nlinarith [norm_nonneg v]
  obtain ⟨L,exactL,fixL,moveL⟩:=one_bounded_true_stock_ball_admits_an_arbitrarily_small_local_ambient_push_in_one_prescribed_nondegenerate_inward_direction (0:Plane) R rp v (vn.symm ▸ tl)
  let G:Plane≃ₜPlane:=(A.trans L).trans A.symm
  have act(x:Plane):A (G x)=L (A x):=A.apply_symm_apply _
  have stay(x:Plane)(no:x∉ball p R):G x=x:=by
    apply A.injective;rw [act,fixL];simpa only [mem_ball,dist_zero_right,rad] using no
  have inside(x:Plane)(hx:x∈ball p R):‖L (A x)‖<r:=by
    have d:=moveL (A x);rw [vn] at d
    have rawLess:‖A x‖<R:=(rad x).trans_lt hx
    have normV:=norm_le_norm_sub_add (L (A x)) (A x)
    rw [←dist_eq_norm] at normV
    nlinarith [mul_pos (sub_pos.mpr tl) rp]
  refine ⟨G,?_,stay,?_⟩
  · intro x;by_cases hx:x∈ball p R
    · have a: L (A x)∈closedBall (0:Plane) r:=by rw [mem_closedBall,dist_zero_right];exact (inside x hx).le
      have b:A x∈closedBall (0:Plane) r:=by rw [mem_closedBall,dist_zero_right,rad];exact (mem_ball.mp hx).le.trans (by linarith)
      have dd:dist (L (A x)) (A x)<δ:=(moveL (A x)).trans_lt (vn.symm ▸ pay)
      have vfit:=lim _ a _ b dd
      change dist (A.symm (L (A x))) x<ε
      simpa only [A.symm_apply_apply] using vfit
    · rw [stay _ hx,dist_self];exact ep
  · intro x xk hx
    let W:={y:Plane|0<(A y) 1}∩ball p r
    have wo:IsOpen W:=(isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 1).comp A.continuous)).inter isOpen_ball
    have insideRaw:W⊆K:=by intro y hy;exact (side y hy.2).mpr hy.1.le
    apply (interior_maximal insideRaw wo)
    have xx:0≤(A x) 1:=(side x (ball_subset_ball (by linarith) hx)).mp xk
    have nd:0 < max 0 (R-dist (A x) 0):=(lt_max_iff.mpr (Or.inr (by rw [dist_zero_right,rad];exact sub_pos.mpr hx)))
    constructor
    · change 0<(A (G x)) 1;rw [act,exactL]
      change 0<(A x) 1+(max 0 (R-dist (A x) 0))*t
      exact add_pos_of_nonneg_of_pos xx (mul_pos nd tp)
    · rw [mem_ball,←rad,act];exact inside x hx
end
end ActualFoldingGrid
open Set Topology Metric OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
/-- A finite collection of independently admissible local pushes can be
composed without choosing any coherent inward normal field or convexifying the
original stock. A surviving untrimmed point must have stayed put at every
preceding step; hence it is captured by any push covering its initial label.
The genuine uniform displacement adds, not the Lipschitz constants. -/
theorem finite_independent_ambient_inward_pushes_trim_the_whole_marked_stock_without_a_common_feasible_normal_direction
    (K M:Set Plane)(n:ℕ)(v:Fin n→Plane≃ₜPlane)(d:ℝ)(dn:0≤d)
    (rm:∀i:Fin n,∀x∈K,v i x=x ∨ v i x∈interior K)
    (cover:∀x∈K,x∉interior K → ∃i:Fin n,v i x∈interior K)
    (fix:∀i:Fin n,∀x∈M,v i x=x)
    (small:∀i:Fin n,∀x:Plane,dist (v i x) x≤d):
    ∃H:Plane≃ₜPlane,(∀x∈K,H x∈interior K) ∧ (∀x∈M,H x=x) ∧
      ∀x:Plane,dist (H x) x≤(n:ℝ)*d:=by
  classical
  have one:∀m:ℕ,∀w:Fin m→Plane≃ₜPlane,
      (∀i:Fin m,∀x∈K,w i x=x ∨ w i x∈interior K) →
      (∀i:Fin m,∀x∈M,w i x=x) → (∀i:Fin m,∀x:Plane,dist (w i x) x≤d) →
      ∃G:Plane≃ₜPlane,(∀x∈K,G x∈interior K ∨ (G x=x ∧ ∀i:Fin m,w i x=x ∧ w i x∉interior K)) ∧
       (∀x∈M,G x=x) ∧ ∀x:Plane,dist (G x) x≤(m:ℝ)*d:=by
    intro m;induction m with
    | zero =>
      intro w _ _ _;refine ⟨Homeomorph.refl Plane,?_,fun _ _=>rfl,?_⟩
      · intro x xk;by_cases xi:x∈interior K
        · exact Or.inl xi
        · exact Or.inr ⟨rfl,fun i=>Fin.elim0 i⟩
      · intro x;simp
    | succ m ih =>
      intro w step ft disp
      let w0:Fin m→Plane≃ₜPlane:=fun i=>w i.castSucc
      obtain ⟨G,old,fg,cost⟩:=ih w0 (fun i=>step i.castSucc) (fun i=>ft i.castSucc) (fun i=>disp i.castSucc)
      let L:=w (Fin.last m)
      refine ⟨G.trans L,?_,?_,?_⟩
      · intro x xk
        rcases old x xk with yes|⟨stick,no⟩
        · change L (G x)∈interior K ∨ _
          rcases step (Fin.last m) (G x) (interior_subset yes) with stay|hit
          · exact Or.inl (stay.symm ▸ yes)
          · exact Or.inl hit
        · change L (G x)∈interior K ∨ _
          by_cases hit:L x∈interior K
          · exact Or.inl (stick.symm ▸ hit)
          · have stay:L x=x:=(step (Fin.last m) x xk).resolve_right hit
            refine Or.inr ⟨by change L (G x)=x;rw [stick,stay],?_⟩
            intro i;refine Fin.lastCases ⟨stay,hit⟩ (fun j=>no j) i
      · intro x xm;change L (G x)=x;rw [fg x xm];exact ft _ _ xm
      · intro x;change dist (L (G x)) x≤_
        calc
          _ ≤ dist (L (G x)) (G x)+dist (G x) x:=dist_triangle _ _ _
          _ ≤ d+(m:ℝ)*d:=add_le_add (disp _ _) (cost _)
          _ = _:=by push_cast;ring
  obtain ⟨G,alt,fg,cost⟩:=one n v rm fix small
  refine ⟨G,?_,fg,cost⟩;intro x xk
  rcases alt x xk with h|⟨stuck,no⟩
  · exact h
  · by_cases inside:x∈interior K
    · simpa only [stuck] using inside
    · obtain ⟨i,hit⟩:=cover x xk inside;exact False.elim ((no i).2 hit)
end
end ActualFoldingGrid
end

section
open Set Topology Metric Filter OMA.S_mo_395834 FoldedConvexVertex.RelativeAmbientFlow
namespace ActualFoldingGrid
noncomputable section
end
end ActualFoldingGrid
open Set Topology Metric Filter OMA.S_mo_395834 FoldedConvexVertex.RelativeAmbientFlow
namespace ActualFoldingGrid
noncomputable section
theorem continuous_true_material_coordinates {X:Type*}[TopologicalSpace X]{n:ℕ}{u:X→EuclideanSpace ℝ (Fin n)}
    (h:∀i,Continuous (fun x=>u x i)):Continuous u:=
  (PiLp.continuous_toLp 2 (fun _:Fin n=>ℝ)).comp (continuous_pi h)
end
end ActualFoldingGrid
open Set Topology Metric Filter OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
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
/-- At every true raw boundary point the full local material region, not
just its intrinsic link type, is precisely the cone on one compact connected
proper nonsingleton subset in the given *ambient* physical direction circle.
All statements hold for arbitrarily small continuous radii and all directions. -/
theorem every_physical_boundary_label_of_an_actual_finite_crease_stock_has_one_literal_proper_ambient_direction_arc_which_determines_its_entire_local_region
    {P:Blank}{f:P.region→Space}(fold:HasCreasePattern P f)(p:P.region)(edge:p.val∉interior P.region):
    ∃R:ℝ,0<R ∧ ∃K:Set (sphere (0:Plane) 1),IsCompact K ∧ IsConnected K ∧
      (∃u∈K,∃v∈K,u≠v) ∧ (∃u:sphere (0:Plane) 1,u∉K) ∧
      ∀u:sphere (0:Plane) 1,∀s:ℝ,0<s → s<R → (p.val+s • u.val∈P.region ↔ u∈K):=by
  classical
  obtain ⟨r,rp,ray⟩:=whole_original_fold_has_a_scale_independent_rigid_link fold p
  obtain ⟨b,bp,conn⟩:=true_marked_material_vertex_link_is_path_connected fold p
  obtain ⟨c,cp,two⟩:=actual_material_vertex_link_has_two_distinct_real_points fold p
  let a:=min r (min b c)/2
  have pos:0<a:=half_pos (lt_min rp (lt_min bp cp))
  have small:a< min r (min b c):=half_lt_self (lt_min rp (lt_min bp cp))
  have ar:a<r:=small.trans_le (min_le_left _ _)
  have ab:a<b:=small.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have ac:a<c:=small.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let M:=stockMetricLink P p a
  letI:CompactSpace P.region:=P.disk.some.symm.compactSpace
  have raw:IsCompact P.region:=isCompact_iff_compactSpace.mpr inferInstance
  letI:CompactSpace (↥M):=isCompact_iff_compactSpace.mp (raw.inter_right isClosed_sphere)
  letI:PathConnectedSpace (↥M):=isPathConnected_iff_pathConnectedSpace.mp (conn a pos ab)
  let J(x:↥M):sphere (0:Plane) 1:=⟨a⁻¹ • (x.val-p.val),by
    have d:‖x.val-p.val‖=a:=by rw [←dist_eq_norm];exact mem_sphere.mp x.property.2
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),d,inv_mul_cancel₀ pos.ne']⟩
  have jc:Continuous J:=by
    apply Continuous.subtype_mk
    exact (continuous_const:Continuous (fun _:↥M=>a⁻¹)).smul ((continuous_subtype_val:Continuous (fun x:↥M=>x.val)).sub (continuous_const:Continuous (fun _:↥M=>p.val)))
  have back(x:↥M):p.val+a • (J x).val=x.val:=by
    change p.val+a • (a⁻¹ • (x.val-p.val))=x.val
    rw [smul_smul,mul_inv_cancel₀ pos.ne',one_smul];abel
  have ji:Function.Injective J:=by intro x y he;apply Subtype.ext;rw [←back x,←back y,he]
  let K:=range J
  have atA(u:sphere (0:Plane) 1):p.val+a • u.val∈P.region ↔ u∈K:=by
    constructor
    · intro inP
      let x:↥M:=⟨p.val+a • u.val,inP,by
        rw [mem_sphere,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos pos,mem_sphere_zero_iff_norm.mp u.property,mul_one]⟩
      refine ⟨x,Subtype.ext ?_⟩
      change a⁻¹ • (p.val+a • u.val-p.val)=u.val
      rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ pos.ne',one_smul]
    · rintro ⟨x,rfl⟩;rw [back];exact x.property.1
  have radial(u:sphere (0:Plane) 1)(t:ℝ)(tp:0<t)(tr:t<r):p.val+t • u.val∈P.region ↔ u∈K:=by
    rw [←atA]
    rcases ray u.val (mem_sphere_zero_iff_norm.mp u.property) with neg|⟨_,_,_,all⟩
    · exact ⟨fun h=>False.elim (neg _ tp tr h),fun h=>False.elim (neg _ pos ar h)⟩
    · obtain ⟨x,xe,_⟩:=all t tp tr;obtain ⟨y,ye,_⟩:=all a pos ar
      exact ⟨fun _=>ye ▸ y.property,fun _=>xe ▸ x.property⟩
  have hole:∃u:sphere (0:Plane) 1,u∉K:=by
    by_contra! h
    apply edge
    apply mem_interior_iff_mem_nhds.mpr;apply Filter.mem_of_superset (ball_mem_nhds p.val rp)
    intro x hx;by_cases eq:x=p.val
    · subst x;exact p.property
    · have diff:x-p.val≠0:=sub_ne_zero.mpr eq
      let u:=stockUnitSphereDir (x-p.val) diff
      have n:0<‖x-p.val‖:=norm_pos_iff.mpr diff
      have inP:=(radial u ‖x-p.val‖ n (by rw [←dist_eq_norm];exact hx)).mpr (h u)
      change p.val+‖x-p.val‖ • (‖x-p.val‖⁻¹ • (x-p.val))∈P.region at inP
      rw [smul_smul,mul_inv_cancel₀ n.ne',one_smul,show p.val+(x-p.val)=x by abel] at inP
      exact inP
  obtain ⟨x,hx,y,hy,ne⟩:=two a pos ac
  let X:↥M:=⟨x,hx⟩;let Y:↥M:=⟨y,hy⟩
  exact ⟨r,rp,K,isCompact_range jc,isConnected_range jc,⟨J X,mem_range_self _,J Y,mem_range_self _,fun eq=>ne (congrArg Subtype.val (ji eq))⟩,hole,radial⟩
end
end ActualFoldingGrid
end

section
open Set Topology Metric Filter OMA.S_mo_395834
open scoped OnePoint
namespace ActualFoldingGrid
noncomputable section
/-- The angular pole is prescribed geometrically; it is not the fixed pole
arising from a default orthonormal basis. -/
theorem every_prescribed_direction_of_the_actual_material_circle_is_the_infinity_pole_of_a_real_projective_line_chart
    (v:sphere (0:Plane) 1):∃E:OnePoint ℝ≃ₜsphere (0:Plane) 1,E ∞=v:=by
  have vn:‖v.val‖=1:=by simpa only [dist_zero_right] using mem_sphere.mp v.property
  have nz:v.val≠0:=by intro bad;rw [bad,norm_zero] at vn;norm_num at vn
  letI:Fact (Module.finrank ℝ Plane=Module.finrank ℝ ℝ+1):=⟨by simp⟩
  have dim:Module.finrank ℝ ℝ=Module.finrank ℝ (ℝ ∙ v.val)ᗮ:=(Submodule.finrank_orthogonal_span_singleton nz).symm
  let L:ℝ≃ₜ(ℝ ∙ v.val)ᗮ:=(FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq dim).some.toHomeomorph
  refine ⟨L.onePointCongr.trans (onePointHyperplaneHomeoUnitSphere vn),?_⟩
  change onePointHyperplaneHomeoUnitSphere vn ∞=v
  exact OnePoint.equivOfIsEmbeddingOfRangeEq_apply_infty _ _ _ _
/-- Any proper compact connected nonsingleton angular link is *ambiently*
a standard projective segment: this identifies its position in the whole
physical circle, not merely its intrinsic homeomorphism type. -/
theorem any_proper_nontrivial_compact_connected_set_of_physical_material_directions_is_an_ambient_copy_of_one_fixed_finite_real_interval
    (K:Set (sphere (0:Plane) 1))(kc:IsCompact K)(conn:IsConnected K)
    (diff:∃u∈K,∃v∈K,u≠v)(gap:∃v:sphere (0:Plane) 1, v∉K):
    ∃E:OnePoint ℝ≃ₜsphere (0:Plane) 1,
      (fun t:ℝ=>E (t:OnePoint ℝ)) '' Icc (0:ℝ) 1=K:=by
  classical
  obtain ⟨v,miss⟩:=gap
  obtain ⟨J,atPole⟩:=every_prescribed_direction_of_the_actual_material_circle_is_the_infinity_pole_of_a_real_projective_line_chart v
  let j(t:ℝ):sphere (0:Plane) 1:=J (t:OnePoint ℝ)
  have openJ:Topology.IsOpenEmbedding j:=J.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
  let F:=openJ.toOpenPartialHomeomorph j
  have dom:K⊆F.target:=by
    intro x xk
    have away:J.symm x≠∞:=by intro eq;have ex:=congrArg J eq;rw [J.apply_symm_apply,atPole] at ex;exact miss (ex ▸ xk)
    have rr:J.symm x∈range ((↑):ℝ→OnePoint ℝ):=by
      by_contra no;exact away (OnePoint.notMem_range_coe_iff.mp no)
    obtain ⟨t,xt⟩:=rr
    have actual:j t=x:=by change J (t:OnePoint ℝ)=x;rw [xt,J.apply_symm_apply]
    rw [←actual];exact F.map_source (show t∈F.source from mem_univ _)
  let A:=F.symm '' K
  have comp:IsCompact A:=kc.image_of_continuousOn (F.symm.continuousOn.mono dom)
  have con:IsConnected A:=conn.image _ (F.symm.continuousOn.mono dom)
  let a:=sInf A;let b:=sSup A
  have ab:A=Icc a b:=eq_Icc_of_connected_compact con comp
  have on:j '' A=K:=by
    ext x;constructor
    · rintro ⟨t,⟨u,uk,rfl⟩,rfl⟩;change F (F.symm u)∈K;rw [F.right_inv (dom uk)];exact uk
    · intro xk;exact ⟨F.symm x,mem_image_of_mem _ xk,F.right_inv (dom xk)⟩
  have inc:a<b:=by
    have ale:a≤b:=nonempty_Icc.mp (ab ▸ con.nonempty)
    rcases ale.lt_or_eq with less|same
    · exact less
    · exfalso;obtain ⟨u,uk,w,wk,ne⟩:=diff
      have singleton:K={j b}:=by rw [←on,ab,same,Icc_self,image_singleton]
      exact ne ((mem_singleton_iff.mp (singleton ▸ uk)).trans (mem_singleton_iff.mp (singleton ▸ wk)).symm)
  let T:ℝ≃ₜℝ:=(Homeomorph.mulLeft₀ (b-a) (sub_pos.mpr inc).ne').trans (Homeomorph.addLeft a)
  have tv(t:ℝ):T t=a+(b-a)*t:=rfl
  have full:T '' Icc (0:ℝ) 1=Icc a b:=by
    ext y;constructor
    · rintro ⟨t,⟨t0,t1⟩,rfl⟩;rw [tv];constructor <;>nlinarith [mul_nonneg (sub_nonneg.mpr inc.le) t0,mul_nonneg (sub_nonneg.mpr inc.le) (sub_nonneg.mpr t1)]
    · intro yk;obtain ⟨lo,hi⟩:=yk
      refine ⟨(y-a)/(b-a),⟨div_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr inc.le),(div_le_one (sub_pos.mpr inc)).mpr (by linarith)⟩,?_⟩
      rw [tv];field_simp [(sub_pos.mpr inc).ne'];ring
  refine ⟨T.onePointCongr.trans J,?_⟩
  change (j ∘ T) '' Icc (0:ℝ) 1=K
  rw [Set.image_comp j (T : ℝ → ℝ),full,←ab,on]
end
end ActualFoldingGrid
end

section
open Set Topology Metric Filter OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
/-- The nonnegative upper stock directions really are a compact connected
proper nonsingleton arc; no ambient sphere straightening is assumed in this
classification of the model. -/
theorem the_full_upper_material_direction_semicircle_is_an_actual_compact_connected_nonsingleton_proper_spatial_link :
    let S:=sphere (0:Plane) 1
    let B:Set (↥S):={x|0≤x.val 1}
    IsCompact B ∧ IsConnected B ∧ (∃u∈B,∃v∈B,u≠v) ∧ (∃v:↥S,v∉B):=by
  intro S B
  have rank:1<Module.rank ℝ Plane:=Module.one_lt_rank_of_one_lt_finrank (by norm_num:1<Module.finrank ℝ Plane)
  letI :ConnectedSpace (↥S):=isConnected_iff_connectedSpace.mp (isConnected_sphere rank (0:Plane) zero_le_one)
  let H(p:Plane):Plane:=!₂[p 0,|p 1|]
  have hc:Continuous H:=by
    apply continuous_true_material_coordinates;intro i;fin_cases i
    · exact PiLp.continuous_apply 2 _ 0
    · exact (PiLp.continuous_apply 2 _ 1).abs
  have square(p:Plane):‖H p‖^2=‖p‖^2:=by
    have a:=EuclideanSpace.real_norm_sq_eq (H p)
    have b:=EuclideanSpace.real_norm_sq_eq p
    simp only [Fin.sum_univ_two] at a b
    change ‖H p‖^2=(p 0)^2+|p 1|^2 at a
    rw [sq_abs] at a;exact a.trans b.symm
  let j:C(↥S,↥S):=⟨fun p=>⟨H p.val,mem_sphere_zero_iff_norm.mpr (by
    have e:=square p.val;have n:‖p.val‖=1:=mem_sphere_zero_iff_norm.mp p.property
    rw [n] at e;exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp e)⟩,
    by apply Continuous.subtype_mk;exact hc.comp continuous_subtype_val⟩
  have onto:range j=B:=by
    ext x;constructor
    · rintro ⟨p,rfl⟩;change 0≤|p.val 1|;exact abs_nonneg (p.val 1)
    · intro up;refine ⟨x,Subtype.ext ?_⟩;ext i;fin_cases i
      · rfl
      · exact abs_of_nonneg up
  have axis(i:Fin 2)(t:ℝ)(h:|t|=1):PiLp.single 2 i t∈S:=by
    apply mem_sphere_zero_iff_norm.mpr
    rw [PiLp.norm_single,Real.norm_eq_abs,h]
  let a:↥S:=⟨PiLp.single 2 0 (1:ℝ),axis 0 _ (by norm_num)⟩
  let b:↥S:=⟨PiLp.single 2 0 (-1:ℝ),axis 0 _ (by norm_num)⟩
  let z:↥S:=⟨PiLp.single 2 1 (-1:ℝ),axis 1 _ (by norm_num)⟩
  refine ⟨onto ▸ isCompact_range j.continuous,onto ▸ isConnected_range j.continuous,⟨a,?_,b,?_,?_⟩,⟨z,?_⟩⟩
  · change 0≤(PiLp.single 2 (0:Fin 2) (1:ℝ):Plane) 1;simp [PiLp.single_apply]
  · change 0≤(PiLp.single 2 (0:Fin 2) (-1:ℝ):Plane) 1;simp [PiLp.single_apply]
  · intro eq;have e:=congrArg (fun z:↥S=>z.val 0) eq
    change (PiLp.single 2 (0:Fin 2) (1:ℝ):Plane) 0=(PiLp.single 2 (0:Fin 2) (-1:ℝ):Plane) 0 at e
    norm_num [PiLp.single_apply] at e
  · change ¬0≤(PiLp.single 2 (1:Fin 2) (-1:ℝ):Plane) 1;norm_num [PiLp.single_apply]
end
end ActualFoldingGrid
open Set Topology Metric Filter OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
def stockAngularLift (g:sphere (0:Plane) 1≃ₜsphere (0:Plane) 1)(x:Plane):Plane:=
  if h:x=0 then 0 else ‖x‖ • (g (stockUnitSphereDir x h)).val
theorem a_whole_marked_direction_rechart_of_the_physical_circle_extends_homogeneously_over_every_actual_radius
    (g:sphere (0:Plane) 1≃ₜsphere (0:Plane) 1):
    ∃A:Plane≃ₜPlane,A 0=0 ∧ (∀x:Plane,‖A x‖=‖x‖) ∧
     ∀x:Plane,∀h:x≠0,A x=‖x‖ • (g (stockUnitSphereDir x h)).val:=by
  have preserve(e:sphere (0:Plane) 1≃ₜsphere (0:Plane) 1)(x:Plane):‖stockAngularLift e x‖=‖x‖:=by
    by_cases zero:x=0
    · subst x;simp [stockAngularLift]
    · rw [stockAngularLift,dif_neg zero,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg x),mem_sphere_zero_iff_norm.mp (e _).property,mul_one]
  let U:=({(0:Plane)}ᶜ:Set Plane)
  have not0(x:Plane)(hx:x∈U):x≠0:=hx
  let D:=normalizedStockRayGauge U not0
  have cont(e:sphere (0:Plane) 1≃ₜsphere (0:Plane) 1):Continuous (stockAngularLift e):=by
    have within:ContinuousOn (stockAngularLift e) U:=by
      apply continuousOn_iff_continuous_restrict.mpr
      change Continuous (fun x:↥U=>stockAngularLift e x.val)
      have eq:(fun x:↥U=>stockAngularLift e x.val)=fun x:↥U=>‖x.val‖ • (e (D x)).val:=by
        funext x;exact dif_neg (not0 _ x.property)
      rw [eq];exact continuous_subtype_val.norm.smul (continuous_subtype_val.comp (e.continuous.comp D.continuous))
    apply continuous_iff_continuousAt.mpr;intro x
    by_cases zero:x=0
    · subst x;apply Metric.continuousAt_iff.mpr;intro δ dp;refine ⟨δ,dp,?_⟩;intro q close
      simpa only [show stockAngularLift e 0=0 by simp [stockAngularLift],dist_zero_right,preserve] using close
    · exact (within x zero).continuousAt (isOpen_compl_singleton.mem_nhds zero)
  have cancel(e:sphere (0:Plane) 1≃ₜsphere (0:Plane) 1)(x:Plane):stockAngularLift e.symm (stockAngularLift e x)=x:=by
    by_cases zero:x=0
    · subst x;simp [stockAngularLift]
    · have hp:0<‖x‖:=norm_pos_iff.mpr zero
      have nz:stockAngularLift e x≠0:=norm_pos_iff.mp ((preserve _ _).symm ▸ hp)
      have dir:stockUnitSphereDir (stockAngularLift e x) nz=e (stockUnitSphereDir x zero):=by
        apply Subtype.ext;change ‖stockAngularLift e x‖⁻¹ • stockAngularLift e x=_
        rw [preserve,stockAngularLift,dif_neg zero,smul_smul,inv_mul_cancel₀ hp.ne',one_smul]
      rw [stockAngularLift,dif_neg nz,preserve,dir,e.symm_apply_apply]
      change ‖x‖ • (‖x‖⁻¹ • x)=x;rw [smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  let A:Plane≃ₜPlane:={toFun:=stockAngularLift g,invFun:=stockAngularLift g.symm,left_inv:=cancel g,right_inv:=cancel g.symm,continuous_toFun:=cont g,continuous_invFun:=cont g.symm}
  exact ⟨A,by change stockAngularLift g 0=0;simp [stockAngularLift],preserve g,fun x h=>dif_neg h⟩
end
end ActualFoldingGrid
open OnePoint
open Set Topology Metric Filter OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
/-- At every physical boundary point of the original stock, no matter how
many triangles touch there or how concave the corner is, one plane
homeomorphism sends the stock *exactly* to the closed upper half plane
in a genuine neighborhood, preserving every distance from the marked point. -/
theorem every_boundary_label_of_every_actual_finitely_creased_raw_stock_has_a_full_ambient_one_sided_material_chart_without_any_global_planar_schoenflies_assumption
    {P:Blank}{f:P.region→Space}(fold:HasCreasePattern P f)(p:P.region)(edge:p.val∉interior P.region):
    ∃A:Plane≃ₜPlane,∃r:ℝ,0<r ∧ A p.val=0 ∧
     (∀x:Plane,‖A x‖=dist x p.val) ∧ ∀x∈ball p.val r,(x∈P.region ↔ 0≤(A x) 1):=by
  obtain ⟨r,rp,K,kc,kn,notOne,gap,cone⟩:=every_physical_boundary_label_of_an_actual_finite_crease_stock_has_one_literal_proper_ambient_direction_arc_which_determines_its_entire_local_region fold p edge
  let S:=sphere (0:Plane) 1
  let B:Set (↥S):={x|0≤x.val 1}
  obtain ⟨bc,bn,both,miss⟩:=the_full_upper_material_direction_semicircle_is_an_actual_compact_connected_nonsingleton_proper_spatial_link
  obtain ⟨T,ts⟩:=any_proper_nontrivial_compact_connected_set_of_physical_material_directions_is_an_ambient_copy_of_one_fixed_finite_real_interval K kc kn notOne gap
  obtain ⟨U,us⟩:=any_proper_nontrivial_compact_connected_set_of_physical_material_directions_is_an_ambient_copy_of_one_fixed_finite_real_interval B bc bn both miss
  let J:=T.symm.trans U
  have move(u:↥S):u∈K ↔ J u∈B:=by
    constructor
    · intro ik;rw [←ts] at ik;obtain ⟨t,tin,rfl⟩:=ik;rw [←us]
      exact ⟨t,tin,by change U _=U (T.symm (T _));rw [T.symm_apply_apply]⟩
    · intro ib;rw [←us] at ib;obtain ⟨t,tin,eq⟩:=ib;rw [←ts]
      refine ⟨t,tin,?_⟩
      have pre:(t:OnePoint ℝ)=T.symm u:=U.injective eq
      exact (congrArg T pre).trans (T.apply_symm_apply u)
  obtain ⟨C,c0,norm,ray⟩:=a_whole_marked_direction_rechart_of_the_physical_circle_extends_homogeneously_over_every_actual_radius J
  let A:Plane≃ₜPlane:=(Homeomorph.addRight (-p.val)).trans C
  have av(x:Plane):A x=C (x-p.val):=rfl
  have center:A p.val=0:=by rw [av,sub_self,c0]
  have mv(x:Plane):‖A x‖=dist x p.val:=by rw [av,norm,dist_eq_norm]
  refine ⟨A,r,rp,center,mv,?_⟩
  intro x hx;by_cases eq:x=p.val
  · subst x;rw [center];exact ⟨fun _=>le_rfl,fun _=>p.property⟩
  · have d:x-p.val≠0:=sub_ne_zero.mpr eq
    have dp:0<‖x-p.val‖:=norm_pos_iff.mpr d
    let u:=stockUnitSphereDir (x-p.val) d
    have raw:p.val+‖x-p.val‖ • u.val=x:=by
      change p.val+‖x-p.val‖ • (‖x-p.val‖⁻¹ • (x-p.val))=x
      rw [smul_smul,mul_inv_cancel₀ dp.ne',one_smul];abel
    have source:=cone u ‖x-p.val‖ dp (by rw [←dist_eq_norm];exact hx)
    rw [raw] at source
    rw [source,move,av,ray _ d]
    change 0≤(J u).val 1 ↔ 0≤‖x-p.val‖*((J u).val 1)
    exact (mul_nonneg_iff_of_pos_left dp).symm
end
end ActualFoldingGrid
open Set Topology Metric Filter OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
/-- An arbitrary genuine material stock, with arbitrarily many reflex
corners, admits arbitrarily small *ambient* inward trims fixing any compact
subset of its true interior pointwise. No global planar Schoenflies theorem,
ambient source chart, or common inward vector is used. -/
theorem every_genuine_raw_finite_crease_material_disk_can_be_trimmed_strictly_inside_itself_by_arbitrarily_small_ambient_homeomorphisms_fixing_all_protected_interior_marks
    {P:Blank}{f:P.region→Space}(fold:HasCreasePattern P f)(M:Set Plane)(mc:IsCompact M)(inside:M⊆interior P.region)
    (ε:ℝ)(ep:0<ε):
    ∃A:Plane≃ₜPlane,(∀x∈P.region,A x∈interior P.region) ∧ (∀x∈M,A x=x) ∧ ∀x:Plane,dist (A x) x<ε:=by
  classical
  letI:CompactSpace P.region:=P.disk.some.symm.compactSpace
  have Kc:IsCompact P.region:=isCompact_iff_compactSpace.mpr inferInstance
  let E:=frontier P.region
  have ec:IsCompact E:=Kc.of_isClosed_subset isClosed_frontier (by intro x hx;exact Kc.isClosed.closure_eq ▸ hx.1)
  have pick(q:↥E):∃R:ℝ,0<R ∧ Disjoint (ball q.val R) M ∧ ∀η:ℝ,0<η →
      ∃H:Plane≃ₜPlane,(∀x:Plane,dist (H x) x<η) ∧ (∀x∉ball q.val R,H x=x) ∧
        ∀x∈P.region,x∈ball q.val R → H x∈interior P.region:=by
    let p:P.region:=⟨q.val,Kc.isClosed.closure_eq ▸ q.property.1⟩
    obtain ⟨A,r,rp,_,rad,side⟩:=every_boundary_label_of_every_actual_finitely_creased_raw_stock_has_a_full_ambient_one_sided_material_chart_without_any_global_planar_schoenflies_assumption fold p q.property.2
    have away:q.val∈Mᶜ:=fun im=>q.property.2 (inside im)
    obtain ⟨s,sp,avoid⟩:=Metric.isOpen_iff.mp mc.isClosed.isOpen_compl q.val away
    let R:=min s r/4
    have limR:0<R:=by dsimp [R];exact div_pos (lt_min sp rp) (by norm_num)
    have rs : R ≤ s :=by dsimp [R];linarith [min_le_left s r]
    have rr:2*R<r:=by dsimp [R];linarith [min_le_right s r]
    exact ⟨R,limR,(by rw [Set.disjoint_left];intro x xb xm;exact avoid ((ball_subset_ball rs) xb) xm),fun η z=>
      one_true_radially_faithful_halfplane_window_admits_an_arbitrarily_small_ambient_map_taking_its_entire_material_ball_strictly_inward P.region q.val A r R limR rr rad side η z⟩
  choose R rp avoid pushes using pick
  obtain ⟨t,cv⟩:=ec.elim_finite_subcover (fun q:↥E=>ball q.val (R q)) (fun _=>isOpen_ball)
    (fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (rp _)⟩)
  let n:=Fintype.card (↥t)
  let j:Fin n≃(↥t):=(Fintype.equivFin (↥t)).symm
  let q(i:Fin n):↥E:=(j i).val
  let δ:=ε/((n:ℝ)+1)
  have n0:0≤(n:ℝ):=by positivity
  have den:0<(n:ℝ)+1:=by linarith
  have dp:0<δ:=div_pos ep den
  choose H mv off hit using (fun i:Fin n=>pushes (q i) δ dp)
  obtain ⟨A,trim,fix,cost⟩:=finite_independent_ambient_inward_pushes_trim_the_whole_marked_stock_without_a_common_feasible_normal_direction P.region M n H δ dp.le
    (by intro i x xk;by_cases hx:x∈ball (q i).val (R (q i));exact Or.inr (hit i x xk hx);exact Or.inl (off i x hx))
    (by intro x xk nx
        have xe:x∈E:=⟨subset_closure xk,nx⟩
        obtain ⟨a,ha,xa⟩:=mem_iUnion₂.mp (cv xe)
        let i:=j.symm (⟨a,ha⟩:↥t)
        have eq:q i=a:=congrArg Subtype.val (j.apply_symm_apply _)
        exact ⟨i,hit i x xk (eq.symm ▸ xa)⟩)
    (fun i x xm=>off i x (fun here=>Set.disjoint_left.mp (avoid _) here xm))
    (fun i x=>(mv i x).le)
  refine ⟨A,trim,fix,fun x=>(cost x).trans_lt ?_⟩
  have id:δ*((n:ℝ)+1)=ε:=div_mul_cancel₀ _ den.ne'
  linarith
end
end ActualFoldingGrid
end

section
open Set Topology Metric Filter OMA.S_mo_395834 FoldedConvexVertex.RelativeAmbientFlow
namespace ActualFoldingGrid
noncomputable section
end
end ActualFoldingGrid
open Set Topology Metric Filter OMA.S_mo_395834
namespace ActualFoldingGrid
noncomputable section
end
end ActualFoldingGrid
open Set Topology Metric Filter OMA.S_mo_395834 FoldedConvexVertex.RelativeAmbientFlow
namespace ActualFoldingGrid
noncomputable section
end
end ActualFoldingGrid
open Set Topology Metric Filter OMA.S_mo_395834 FoldedConvexVertex.RelativeAmbientFlow
namespace ActualFoldingGrid
noncomputable section
/-- Pointwise rather than a universal logical reduction: this fixes *one*
real material disk and one drawn state before its independent local interior
approximations are chosen. No weak-embedding hypotheses are needed in this
gluing direction. -/
theorem any_continuous_spatial_drawing_of_a_triangulable_physical_disk_has_whole_marked_ambient_approximants_from_independent_local_solid_germs_only_on_material_interior_disks_containing_the_anchor
    (P:Blank)(shape:∃g:P.region→Space,HasCreasePattern P g)(f:C(P.region,Space))
    (c:P.region)(A:Plane→ᵃⁱ[ℝ]Space)(r:ℝ)(rp:0<r)(inside:ball c.val r⊆interior P.region)
    (localSolid:∀K:Set Plane,IsCompact K → K⊆interior P.region → Nonempty (↥K≃ₜP.region) → closedBall c.val (3*r/4)⊆K → ∀ε:ℝ,0<ε → ∃O:OpenPartialHomeomorph Space Space,
      (∀p:P.region,p.val∈K → flat p.val∈O.source ∧ dist (O (flat p.val)) (f p)<ε) ∧
      ∀u∈K,u∈ball c.val (3*r/4) → O (flat u)=A u)
    (ε:ℝ)(ep:0<ε):
    ∃H:Space≃ₜSpace,(∀u∈ball c.val (3*r/4),H (flat u)=A u) ∧ ∀p:P.region,dist (H (flat p.val)) (f p)<ε:=by
  obtain ⟨_,crease⟩:=shape
  letI:CompactSpace P.region:=P.disk.some.symm.compactSpace
  obtain ⟨δ,dp,lim⟩:=Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε/2) (half_pos ep)
  let M:=closedBall c.val (3*r/4)
  have core:M⊆interior P.region:=(closedBall_subset_ball (by linarith)).trans inside
  obtain ⟨B,into,hold,move⟩:=every_genuine_raw_finite_crease_material_disk_can_be_trimmed_strictly_inside_itself_by_arbitrarily_small_ambient_homeomorphisms_fixing_all_protected_interior_marks crease M (isCompact_closedBall _ _) core δ dp
  let K:=B '' P.region
  have comp:IsCompact K:=(isCompact_iff_compactSpace.mpr (inferInstance:CompactSpace P.region)).image B.continuous
  have Kinside:K⊆interior P.region:=by rintro _ ⟨x,hx,rfl⟩;exact into _ hx
  have covers(p:P.region):B p.val∈K:=mem_image_of_mem _ p.property
  have inCore:M⊆K:=by intro x xm;exact ⟨x,interior_subset (core xm),hold x xm⟩
  obtain ⟨O,loc,fix⟩:=localSolid K comp Kinside ⟨(B.image P.region).symm⟩ inCore (ε/2) (half_pos ep)
  let N:=materialPlaneAndNormal.toContinuousLinearEquiv.toHomeomorph
  let T:Space≃ₜSpace:=(N.symm.trans (B.prodCongr (Homeomorph.refl ℝ))).trans N
  have read(x:Plane):T (flat x)=flat (B x):=by
    change N ((B.prodCongr (Homeomorph.refl ℝ)) (N.symm (N (x,(0:ℝ)))))=_
    rw [N.symm_apply_apply];rfl
  let E:=T.toOpenPartialHomeomorph.trans O
  let w(p:P.region):P.region:=⟨B p.val,interior_subset (into _ p.property)⟩
  have all(p:P.region):flat p.val∈E.source:=by
    refine ⟨mem_univ _,?_⟩;change T (flat p.val)∈O.source;rw [read];exact (loc (w p) (covers p)).1
  have markE(p:P.region)(x:dist p.val c.val<3*r/4):E (flat p.val)=A p.val:=by
    change O (T (flat p.val))=A p.val;rw [read,hold _ (ball_subset_closedBall x)];exact fix p.val ((hold _ (ball_subset_closedBall x)) ▸ covers p) x
  have small:ball c.val (3*r/4)⊆P.region:=(ball_subset_closedBall.trans core).trans interior_subset
  obtain ⟨H,reads⟩:=one_local_solid_chart_on_the_whole_marked_material_of_any_genuine_possibly_nonconvex_blank_globalizes_exactly_on_every_original_label
    P c A _ (by linarith) small E all markE
  refine ⟨H,fun u hu=>(reads ⟨u,small hu⟩).trans (markE ⟨u,small hu⟩ hu),?_⟩
  intro p;rw [reads]
  change dist (O (T (flat p.val))) (f p)<ε
  rw [read]
  have a:= (loc (w p) (covers p)).2
  have b:dist (f (w p)) (f p)<ε/2:=lim (show dist (w p) p<δ from move _)
  exact (dist_triangle _ (f (w p)) _).trans_lt (by linarith)
end
end ActualFoldingGrid
end

open OMA.S_mo_395834 Set Topology Metric ActualFoldingGrid
theorem OMA.solution : OMA.R_mo_395834_R1_H3_R1_H2_R1_H2_R1.H3 :=
  any_continuous_spatial_drawing_of_a_triangulable_physical_disk_has_whole_marked_ambient_approximants_from_independent_local_solid_germs_only_on_material_interior_disks_containing_the_anchor
