import OMAReductions.R_mo_395834_R1_H3_R1

/-!
# From a relative ambient disk and an unparameterized solid collar to marked thickening

For Nandakumar R's polygonal vessel problem, as registered by Vol Case (@volcase).
Credit: @damred. On the topological side these are the relative-approximation
and neighborhood questions: the former is in the setting of Bing's tame
approximations and Craggs' small ambient disk isotopies. The reduction does
not assume that the given weak drawing is itself embedded. The rigid frame
motion used in joining the two conclusions is constructed from two mirrors.
-/
namespace OMA.R_mo_395834_R1_H3_R1_H2_R1
open OMA.S_mo_395834 Set Topology
/-- Open a flat disk already fixed by a topological ambient map into an actual
positive-width rigid neighborhood. Off that mark only the labeled compact stock
has to be approximated. No vessel, folding approximation or smoothness here. -/
def H1 : Prop :=
  ∀ (P : Blank) (c : P.region) (s r : ℝ), 0 < s → s < r →
    ∀ H : Space ≃ₜ Space, (∀ u ∈ Metric.ball c.val r, H (flat u) = flat u) →
    ∀ ε : ℝ, 0 < ε → ∃ D : C(Space, Space), UniformContinuous D ∧
      (∃ h : ℝ, 0 < h ∧ InjOn D {y : Space | ∃ p : P.region, dist y (flat p.val) < h} ∧
        ∀ p : P.region, dist p.val c.val < s → ∀ y : Space, dist y (flat p.val) < h → D y = y) ∧
      ∀ p : P.region, dist (D (flat p.val)) (H (flat p.val)) < ε
/-- Approximate the original weak finite-crease disk by a labeled ambient
image, relative to the strictly smaller planar mark of radius 3r/4. No solid collar, global uniform
continuity, rigid ambient path or quantitative modulus is assumed. -/
def H2 : Prop :=
  ∀ (P : Blank) (V : Vessel) (f : C(P.region, Space)),
    HasCreasePattern P f → range f = V.shell → ∀ (c : P.region) (A : Plane →ᵃⁱ[ℝ] Space)
    (r : ℝ), 0 < r → Metric.ball c.val r ⊆ interior P.region →
    (∀ p : P.region, dist p.val c.val < r → f p = A p.val) →
    (∀ e : ℝ, 0 < e → ∃ G : C(P.region, Space), Function.Injective G ∧ ∀ p, dist (G p) (f p) < e) →
    ∀ ε : ℝ, 0 < ε → ∃ H : Space ≃ₜ Space,
      (∀ u ∈ Metric.ball c.val (3*r/4), H (flat u) = A u) ∧
      ∀ p : P.region, dist (H (flat p.val)) (f p) < ε

section
open scoped RealInnerProductSpace
theorem space_has_a_nonzero_joint_normal_to_any_two_vectors(a b:Space):
    ∃n:Space,n≠0 ∧ ⟪a,n⟫=0 ∧ ⟪b,n⟫=0:=by
  classical
  let s:Finset Space:={a,b}
  let T:=Submodule.span ℝ (s:Set Space)
  have hc:s.card≤2:=by
    dsimp [s];exact (Finset.card_insert_le a {b}).trans (by simp)
  have hf:Module.finrank ℝ T≤2:=(finrank_span_finset_le_card s).trans hc
  have he:=T.finrank_add_finrank_orthogonal
  have hd:Module.finrank ℝ Space=3:=finrank_euclideanSpace_fin
  have hp:0<Module.finrank ℝ Tᗮ:=by omega
  obtain ⟨v,hv⟩:=Module.finrank_pos_iff_exists_ne_zero.mp hp
  refine ⟨v.val,fun z=>hv (Subtype.ext z),?_,?_⟩
  · exact Submodule.inner_right_of_mem_orthogonal (K:=T) (Submodule.subset_span (by simp [s])) v.property
  · exact Submodule.inner_right_of_mem_orthogonal (K:=T) (Submodule.subset_span (by simp [s])) v.property
theorem two_nondegenerate_mirrors_take_one_ordered_frame_to_another
    (a b u v:Space)(ha:‖a‖=‖u‖)(hb:‖b‖=‖v‖)(hab:⟪a,b⟫=0)(huv:⟪u,v⟫=0):
    ∃n m:Space,n≠0 ∧ m≠0 ∧ (fun n : Space => (ℝ ∙ n)ᗮ.reflection) m ((fun n : Space => (ℝ ∙ n)ᗮ.reflection) n a)=u ∧ (fun n : Space => (ℝ ∙ n)ᗮ.reflection) m ((fun n : Space => (ℝ ∙ n)ᗮ.reflection) n b)=v:=by
  obtain ⟨n,hn,first⟩:∃n:Space,n≠0 ∧ (fun n : Space => (ℝ ∙ n)ᗮ.reflection) n a=u:=by
    by_cases h:a=u
    · obtain ⟨n,hn,an,_⟩:=space_has_a_nonzero_joint_normal_to_any_two_vectors a b
      exact ⟨n,hn,((Submodule.reflection_eq_self_iff _).mpr (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr an)).trans h⟩
    · exact ⟨a-u,sub_ne_zero.mpr h,Submodule.reflection_sub ha⟩
  let z:=(fun n : Space => (ℝ ∙ n)ᗮ.reflection) n b
  have uz:⟪u,z⟫=0:=by
    rw [←first];exact (((fun n : Space => (ℝ ∙ n)ᗮ.reflection) n).inner_map_map a b).trans hab
  have zn:‖z‖=‖v‖:=(((fun n : Space => (ℝ ∙ n)ᗮ.reflection) n).norm_map b).trans hb
  by_cases same:z=v
  · obtain ⟨m,hm,um,vm⟩:=space_has_a_nonzero_joint_normal_to_any_two_vectors u v
    refine ⟨n,m,hn,hm,?_,?_⟩
    · rw [first];exact (Submodule.reflection_eq_self_iff _).mpr (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr um)
    · change (fun n : Space => (ℝ ∙ n)ᗮ.reflection) m z=v;rw [same];exact (Submodule.reflection_eq_self_iff _).mpr (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr vm)
  · refine ⟨n,z-v,hn,sub_ne_zero.mpr same,?_,Submodule.reflection_sub zn⟩
    rw [first];apply (Submodule.reflection_eq_self_iff _).mpr
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    rw [inner_sub_right,uz,huv,sub_self]
theorem a_continuous_rigid_motion_from_identity_to_any_pair_of_nondegenerate_mirrors(n m:Space)(hn:n≠0)(hm:m≠0):
    ∃S:Time→(Space≃ₗᵢ[ℝ]Space),Continuous (fun (p:Time×Space)=>S p.1 p.2) ∧
       (∀x,S 0 x=x) ∧ ∀x,S 1 x=(fun n : Space => (ℝ ∙ n)ᗮ.reflection) m ((fun n : Space => (ℝ ∙ n)ᗮ.reflection) n x):=by
  have rank:1<Module.rank ℝ Space:=by rw [←Module.finrank_eq_rank,finrank_euclideanSpace_fin];norm_num
  have jc:JoinedIn ({0}ᶜ:Set Space) n m:=(isPathConnected_compl_singleton_of_one_lt_rank rank 0).joinedIn _ hn _ hm
  let P:=jc.somePath
  have pn(t:Time):P t≠0:=jc.somePath_mem t
  refine ⟨fun t=>((fun n : Space => (ℝ ∙ n)ᗮ.reflection) n).trans ((fun n : Space => (ℝ ∙ n)ᗮ.reflection) (P t)),?_,?_,?_⟩
  · change Continuous (fun p:Time×Space =>(ℝ ∙ P p.1)ᗮ.reflection ((fun n : Space => (ℝ ∙ n)ᗮ.reflection) n p.2))

    have hc:Continuous (fun p:Time×Space=>P p.1):=P.continuous.comp continuous_fst
    have hl:Continuous (fun p:Time×Space=>(fun n : Space => (ℝ ∙ n)ᗮ.reflection) n p.2):=((fun n : Space => (ℝ ∙ n)ᗮ.reflection) n).continuous.comp continuous_snd
    have hn' : Continuous (fun p:Time×Space => ‖P p.1‖^2):=hc.norm.pow 2
    have hc' : Continuous (fun p:Time×Space => ⟪P p.1,(fun n : Space => (ℝ ∙ n)ᗮ.reflection) n p.2⟫ / ‖P p.1‖^2):=
      (hc.inner hl).div hn' (fun p=>pow_ne_zero _ (norm_ne_zero_iff.mpr (pn _)))
    have hh:=(((hc'.smul hc).const_smul (2:ℕ)).sub hl).neg
    convert hh using 1
    ext p
    rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply]
    simp only [Pi.neg_apply,Pi.sub_apply,Pi.smul_apply]
    module
  · intro x;change (fun n : Space => (ℝ ∙ n)ᗮ.reflection) (P 0) ((fun n : Space => (ℝ ∙ n)ᗮ.reflection) n x)=x
    rw [show P 0=n from P.source];exact Submodule.reflection_reflection _ _
  · intro x;change (fun n : Space => (ℝ ∙ n)ᗮ.reflection) (P 1) ((fun n : Space => (ℝ ∙ n)ᗮ.reflection) n x)=_;rw [show P 1=m from P.target]

theorem every_affine_isometry_of_the_original_sheet_has_an_actual_rigid_ambient_path
    (A:Plane →ᵃⁱ[ℝ] Space):
    ∃Q:Space≃ᵢSpace,∃K:C(Time×Space,Space),(∀t:Time,Isometry (fun z=>K (t,z))) ∧
        (∀z:Space,K (0,z)=z) ∧ (∀x:Plane,K (1,flat x)=A x) ∧ ∀z,K (1,z)=Q z:=by
  let i:Plane:=EuclideanSpace.single (0:Fin 2) 1
  let j:Plane:=EuclideanSpace.single (1:Fin 2) 1
  let a:Space:=EuclideanSpace.single (0:Fin 3) 1
  let b:Space:=EuclideanSpace.single (1:Fin 3) 1
  let u:=A.linearIsometry i
  let v:=A.linearIsometry j
  have n0:‖a‖=‖u‖:=by simp [a,u,i]
  have n1:‖b‖=‖v‖:=by simp [b,v,j]
  have ab:⟪a,b⟫=0:=by simp [a,b,EuclideanSpace.inner_single_left]
  have uv:⟪u,v⟫=0:=by
    change ⟪A.linearIsometry i,A.linearIsometry j⟫=0
    rw [A.linearIsometry.inner_map_map];simp [i,j,EuclideanSpace.inner_single_left]
  obtain ⟨n,m,hn,hm,x0,x1⟩:=two_nondegenerate_mirrors_take_one_ordered_frame_to_another a b u v n0 n1 ab uv
  obtain ⟨S,sc,s0,s1⟩:=a_continuous_rigid_motion_from_identity_to_any_pair_of_nondegenerate_mirrors n m hn hm
  let Q:Space≃ᵢSpace:=(S 1).toIsometryEquiv.trans (IsometryEquiv.vaddConst (A 0))
  let K:C(Time×Space,Space):=⟨fun p=>S p.1 p.2+p.1.val • A 0,
    sc.add (continuous_subtype_val.comp continuous_fst |>.smul continuous_const)⟩
  refine ⟨Q,K,?_,?_,?_,?_⟩
  · intro t;exact (IsometryEquiv.vaddConst (t.val • A 0)).isometry.comp (S t).isometry
  · intro z;change S 0 z+((0:Time):ℝ) • A 0=z;simp [s0]
  · intro x
    have sheet:x=x 0 • i+x 1 • j:=by
      ext k;fin_cases k <;> simp [i,j,PiLp.single_apply]
    have flatx:flat x=x 0 • a+x 1 • b:=by
      ext k;fin_cases k <;> simp [a,b,flat,PiLp.single_apply]
    have eq:S 1 (flat x)=A.linearIsometry x:=by
      rw [flatx,map_add,map_smul,map_smul,s1 a,s1 b,x0,x1]
      conv_rhs=>rw [sheet,map_add,map_smul,map_smul]
    change S 1 (flat x)+((1:Time):ℝ) • A 0=A x
    rw [eq];simpa using (A.map_vadd (0:Plane) x).symm
  · intro z;change S 1 z+((1:Time):ℝ) • A 0=S 1 z+A 0;simp
end

theorem main : H1 → H2 → OMA.R_mo_395834_R1_H3_R1.H2 := by
  intro solid relative P V f crease cover c A r rp inside germ weak
  obtain ⟨Q,K,rigid,k0,k1,endQ⟩ := every_affine_isometry_of_the_original_sheet_has_an_actual_rigid_ambient_path A
  refine ⟨K,rigid,k0,k1,?_⟩
  intro ε ep
  obtain ⟨G,fix,cl⟩ := relative P V f crease cover c A r rp inside germ weak (ε/2) (half_pos ep)
  let H := G.trans Q.symm.toHomeomorph
  have Hfix (u : Plane) (hu : u ∈ Metric.ball c.val (3*r/4)) : H (flat u) = flat u := by
    change Q.symm (G (flat u)) = flat u
    rw [fix u hu, ← k1 u, endQ, Q.symm_apply_apply]
  obtain ⟨D,uc,⟨h,hp,di,agreement⟩,near⟩ := solid P c (r/2) (3*r/4) (half_pos rp) (by linarith) H Hfix (ε/2) (half_pos ep)
  let T : C(Space,Space) := ⟨fun z => Q (D z), Q.continuous.comp D.continuous⟩
  refine ⟨T,Q.isometry.uniformContinuous.comp uc,⟨h,hp,Q.injective.comp_injOn di,?_⟩,?_⟩
  · intro p nearp z hz
    change Q (D z) = K (1,z)
    rw [agreement p nearp z hz,endQ]
  · intro p
    have d : dist (T (flat p.val)) (G (flat p.val)) < ε/2 := by
      change dist (Q (D (flat p.val))) (G (flat p.val)) < ε/2
      rw [← Q.apply_symm_apply (G (flat p.val)), Q.isometry.dist_eq]
      exact near p
    linarith [dist_triangle (T (flat p.val)) (G (flat p.val)) (f p), cl p]
end OMA.R_mo_395834_R1_H3_R1_H2_R1
