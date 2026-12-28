import OMAReductions.R_mo_395834_R1_H3_R1_H2_R1

/-!
# Solid opening on a marked disk of the original sheet

For Nandakumar R’s polygonal vessel problem, as registered by Vol Case.
Credit: @damred. The proof inserts a variable two-sided collar and controls the actual compact material.
-/

namespace FoldedConvexVertex.RelativeAmbientFlow
open Set Filter Topology
noncomputable section
/-- Elementary sign lemma on a connected open material half-cylinder. -/
theorem sign_is_constant_on_a_genuine_connected_sheet_side {X:Type*}[TopologicalSpace X]
    (S:Set X)(connected:IsPreconnected S)(f:X→ℝ)(cont:ContinuousOn f S)(never:∀x∈S,f x≠0):
    (∀x∈S,0<f x) ∨ ∀x∈S,f x<0:=by
  by_cases all:∀x∈S,0<f x
  · exact Or.inl all
  push Not at all
  obtain ⟨a,ha,sa⟩:=all
  refine Or.inr (fun b hb=>?_ )
  by_contra! h
  obtain ⟨q,hq,h0⟩:=connected.intermediate_value ha hb cont (show (0:ℝ)∈Icc (f a) (f b) from ⟨sa,h⟩)
  exact never q hq h0
/-- Both sides of the physical target occur in the image of the
actual open source cylinder around one fixed interior point. -/
theorem both_true_output_sides_occur_inside_any_open_cylinder_around_a_fixed_mark
    {A:Type*}[MetricSpace A](H:(A×ℝ)≃ₜ(A×ℝ))(U:Set A)(openU:IsOpen U)
    (u:A)(hu:u∈U)(h:ℝ)(h0:0<h)(fixed:H (u,0)=(u,0)):
    (∃x∈U×ˢ Ioo (-h) h,0<(H x).2) ∧ (∃x∈U×ˢ Ioo (-h) h,(H x).2<0):=by
  let V:=U×ˢ Ioo (-h) h
  have v: IsOpen V:=openU.prod isOpen_Ioo
  have pt:(u,(0:ℝ))∈H '' V:=⟨(u,0),⟨hu,neg_lt_zero.mpr h0,h0⟩,fixed⟩
  obtain ⟨r,r0,ball⟩:=Metric.mem_nhds_iff.mp ((H.isOpenMap V v).mem_nhds pt)
  have plus:(u,r/2)∈H '' V:=ball (by
    simp [Metric.mem_ball,Prod.dist_eq,abs_of_pos r0,r0,half_lt_self r0])
  have minus:(u,-(r/2))∈H '' V:=ball (by
    simp [Metric.mem_ball,Prod.dist_eq,abs_of_pos r0,r0,half_lt_self r0])
  obtain ⟨x,hx,ep⟩:=plus
  obtain ⟨y,hy,en⟩:=minus
  exact ⟨⟨x,hx,by rw [ep];exact half_pos r0⟩,⟨y,hy,by rw [en];exact neg_lt_zero.mpr (half_pos r0)⟩⟩
/-- On the real marked disk, the two full-size half-cylinders must
have opposite orientations. The estimated guard on horizontal image
can be obtained from the outer disk margin and Lip(H) times height. -/
theorem the_two_output_signs_are_opposite_and_constant_across_the_whole_marked_cylinder
    {A:Type*}[MetricSpace A](H:(A×ℝ)≃ₜ(A×ℝ))(U W:Set A)(sub:U⊆W)
    (openU:IsOpen U)(con:IsPreconnected U)(non:U.Nonempty)(h:ℝ)(h0:0<h)
    (fixed:∀u∈W,H (u,0)=(u,0))(guard:∀x∈U×ˢ Ioo (-h) h,(H x).1∈W):
    ((∀x∈U×ˢ Ioo 0 h,0<(H x).2) ∧ (∀x∈U×ˢ Ioo (-h) 0,(H x).2<0)) ∨
    ((∀x∈U×ˢ Ioo 0 h,(H x).2<0) ∧ (∀x∈U×ˢ Ioo (-h) 0,0<(H x).2)):=by
  let Up:=U×ˢ Ioo 0 h
  let Down:=U×ˢ Ioo (-h) 0
  let f(x:A×ℝ):ℝ:=(H x).2
  have nz(x:A×ℝ)(xn:x.2≠0)(hx:x∈U×ˢ Ioo (-h) h):f x≠0:=by
    intro ez
    have e:H x=((H x).1,(0:ℝ)):=Prod.ext rfl ez
    have pd:=fixed (H x).1 (guard x hx)
    have same:=H.injective (e.trans pd.symm)
    exact xn (congrArg Prod.snd same)
  have upper:=sign_is_constant_on_a_genuine_connected_sheet_side Up (con.prod isPreconnected_Ioo)
    f (continuous_snd.comp H.continuous).continuousOn (fun x hx=>nz x (ne_of_gt hx.2.1)
      ⟨hx.1,(neg_lt_zero.mpr h0).trans hx.2.1,hx.2.2⟩)
  have lower:=sign_is_constant_on_a_genuine_connected_sheet_side Down (con.prod isPreconnected_Ioo)
    f (continuous_snd.comp H.continuous).continuousOn (fun x hx=>nz x (ne_of_lt hx.2.2)
      ⟨hx.1,hx.2.1,hx.2.2.trans h0⟩)
  obtain ⟨u,hu⟩:=non
  obtain ⟨⟨p,hp,pplus⟩,⟨n,hn,nminus⟩⟩:=
    both_true_output_sides_occur_inside_any_open_cylinder_around_a_fixed_mark H U openU u hu h h0 (fixed u (sub hu))
  have split(x:A×ℝ)(hx:x∈U×ˢ Ioo (-h) h)(neq:f x≠0):x∈Up ∨ x∈Down:=by
    rcases lt_trichotomy 0 x.2 with pos|mid|neg
    · exact Or.inl ⟨hx.1,pos,hx.2.2⟩
    · have eq:x=(x.1,(0:ℝ)):=Prod.ext rfl mid.symm
      exact False.elim (neq (by change (H x).2=0; rw [eq,fixed _ (sub hx.1)]))
    · exact Or.inr ⟨hx.1,hx.2.1,neg⟩
  rcases upper with pu|nu <;> rcases lower with pd|nd
  · rcases split n hn (ne_of_lt nminus) with sn|sn
    · exact False.elim (not_lt_of_ge (pu n sn).le nminus)
    · exact False.elim (not_lt_of_ge (pd n sn).le nminus)
  · exact Or.inl ⟨pu,nd⟩
  · exact Or.inr ⟨nu,pd⟩
  · rcases split p hp (ne_of_gt pplus) with sp|sp
    · exact False.elim (not_lt_of_ge pplus.le (nu p sp))
    · exact False.elim (not_lt_of_ge pplus.le (nd p sp))
end
end FoldedConvexVertex.RelativeAmbientFlow

namespace FoldedConvexVertex.RelativeAmbientFlow
open Set
open scoped NNReal
noncomputable section
/-- Clamping independent coordinate extensions to a *round* velocity
ball, not a cube, keeps the exact Euclidean displacement budget. -/
theorem one_radial_velocity_clamp_has_exact_round_height_and_absolute_lipschitz_cost
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E](R:ℝ)(r:0<R):
    ∃P:E→E,LipschitzWith 2 P ∧ (∀x,‖P x‖≤R) ∧ ∀x,‖x‖≤R→P x=x:=by
  let m(x:E):ℝ:=max R ‖x‖
  let a(x:E):ℝ:=R/m x
  let P(x:E):E:=a x • x
  have pm(x:E):0 < m x:=r.trans_le (le_max_left _ _)
  have pa(x:E):0≤a x:=div_nonneg r.le (pm x).le
  have aa(x:E):a x≤1:=(div_le_one (pm x)).mpr (le_max_left _ _)
  have hm:LipschitzWith 1 m:=by
    simpa [m,max_comm] using ((lipschitzWith_one_norm : LipschitzWith 1 (fun x:E=>‖x‖)).max_const R)
  have side(x y:E)(order:m y ≤ m x):dist (P x) (P y)≤2*dist x y:=by
    have rev:a x≤a y:=div_le_div_of_nonneg_left r.le (pm y) order
    have id:(a y-a x)*m y=a x*(m x-m y):=by
      dsimp only [a];field_simp [(pm x).ne',(pm y).ne'] <;> ring
    have dif:(a y-a x)*‖y‖≤dist x y:=by
      calc
        (a y-a x)*‖y‖≤(a y-a x)*m y:=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr rev)
        _=a x*(m x-m y):=id
        _≤1*(m x-m y):=mul_le_mul_of_nonneg_right (aa x) (sub_nonneg.mpr order)
        _≤dist x y:=by
          have p:=hm.dist_le_mul x y
          simpa [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr order)] using p
    have part : P x-P y=a x • (x-y)+(a x-a y) • y:=by simp [P,smul_sub,sub_smul] <;> abel
    rw [dist_eq_norm,part]
    calc
      _≤‖a x • (x-y)‖+‖(a x-a y) • y‖:=norm_add_le _ _
      _≤1*‖x-y‖+dist x y:=by
        rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (pa x),abs_of_nonpos (sub_nonpos.mpr rev),neg_sub]
        exact add_le_add (mul_le_mul_of_nonneg_right (aa x) (norm_nonneg _)) dif
      _=2*dist x y:=by rw [dist_eq_norm];ring
  refine ⟨P,?_,?_,?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rcases le_total (m y) (m x) with h|h
    · exact side x y h
    · simpa only [NNReal.coe_ofNat,dist_comm (P y) (P x),dist_comm y x] using side y x h
  · intro x
    change ‖a x • x‖≤R
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pa x)]
    calc
      _≤a x*m x:=mul_le_mul_of_nonneg_left (le_max_right _ _) (pa x)
      _=R:=div_mul_cancel₀ _ (pm x).ne'
  · intro x h
    simp [P,a,m,max_eq_left h,r.ne']
end
end FoldedConvexVertex.RelativeAmbientFlow

namespace FoldedConvexVertex.RelativeAmbientFlow
open Set
open scoped NNReal
noncomputable section
/-- Collapse an inserted material collar to its plane. Each enlarged
fiber is pointwise fixed over the disk; every other physical fiber is
a singleton. The resulting lift of a true ambient bijection is itself
a global bijection, not just an injection of the original sheet. -/
theorem whole_space_lift_fixes_every_point_of_every_opened_fiber_and_transports_all_others
    {X:Type*}(C:X→X)(onto:Function.Surjective C)(M:Set X)
    (unique:∀x y,C x∉M→C x=C y→x=y)(H:X≃X)(mark:∀x∈M,H x=x):
    ∃D:X≃X,(∀x,C (D x)=H (C x)) ∧ (∀x,C x∈M→D x=x):=by
  classical
  let base(y:X):X:=(onto y).choose
  have pull(y:X):C (base y)=y:=(onto y).choose_spec
  have markBack(x:X)(h:x∈M):H.symm x=x:=by
    apply H.injective
    simp [mark x h]
  let rise(g:X→X)(x:X):X:=if C x∈M then x else base (g (C x))
  have proj(g:X→X)(ok:∀x∈M,g x=x)(x:X):C (rise g x)=g (C x):=by
    by_cases h:C x∈M
    · simp [rise,h,ok (C x) h]
    · simp [rise,h,pull]
  have fixed(g:X→X)(x:X)(h:C x∈M):rise g x=x:=by simp [rise,h]
  have invLR(g h:X→X)(back:∀x,h (g x)=x)(ok:∀x∈M,g x=x)(rev:∀x∈M,h x=x)(x:X):
      rise h (rise g x)=x:=by
    by_cases m:C x∈M
    · rw [fixed g x m,fixed h x m]
    · apply (unique x _ m ?_).symm
      rw [proj h rev,proj g ok,back]
  let D:X≃X:=⟨rise H,rise H.symm,invLR H H.symm (fun x=>H.symm_apply_apply x) mark markBack,
    invLR H.symm H (fun x=>H.apply_symm_apply x) markBack mark⟩
  exact ⟨D,proj H mark,fixed H⟩
/-- Even sheets arbitrarily close to the marked disk move by at most
(1+L)b. No lower sheet clearance or normal derivative is assumed. -/
theorem every_such_slit_lift_preserves_the_global_error_up_to_the_collar_width
    {X:Type*} [PseudoMetricSpace X](C H D:X→X)(b:ℝ)(L:ℝ≥0)
    (small:∀x,dist (C x) x≤b)(comm:∀x,C (D x)=H (C x))(lip:LipschitzWith L H):
    ∀x,dist (D x) (H x)≤(1+L)*b:=by
  intro x
  have e:=dist_triangle (D x) (C (D x)) (H x)
  rw [dist_comm (D x) (C (D x)),comm] at e
  have a:dist (H (C x)) (D x)≤b:=by simpa [comm] using small (D x)
  have c:dist (H (C x)) (H x) ≤ L*b:=(lip.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (small x) L.coe_nonneg)
  linarith
end
end FoldedConvexVertex.RelativeAmbientFlow

namespace FoldedConvexVertex.RelativeAmbientFlow
open Set
open scoped NNReal
noncomputable section
/-- Removing the inserted axial thickness, with zero deleted outside
the support. There is no sign choice within the flat band. -/
def axis (q z:ℝ):ℝ:=max (z-q) 0 + min (z+q) 0
theorem axis_cases(q z:ℝ)(q0:0≤q):
    (q ≤ z→axis q z=z-q) ∧ (z≤-q→axis q z=z+q) ∧
    (-q ≤ z→z ≤ q→axis q z=0):=by
  constructor
  · intro l
    simp [axis,max_eq_left (sub_nonneg.mpr l),min_eq_right (by linarith:0≤z+q)]
  constructor
  · intro l
    simp [axis,max_eq_right (by linarith:z-q≤0),min_eq_left (by linarith:z+q≤0)]
  · intro l u
    simp [axis,max_eq_right (by linarith:z-q≤0),min_eq_right (by linarith:0≤z+q)]
theorem axis_zero_iff_and_displacement(q z:ℝ)(q0:0≤q):
    (axis q z=0 ↔ |z|≤q) ∧ |axis q z-z|≤q:=by
  obtain ⟨hi,lo,mid⟩:=axis_cases q z q0
  rcases lt_or_ge q z with h|h
  · rw [hi h.le]
    constructor
    · constructor <;> intro H
      · exfalso;linarith
      · exfalso;linarith [(abs_le.mp H).2]
    · rw [show z-q-z= -q by ring,abs_neg,abs_of_nonneg q0]
  · rcases lt_or_ge z (-q) with v|v
    · rw [lo v.le]
      constructor
      · constructor <;> intro H
        · exfalso;linarith
        · exfalso;linarith [(abs_le.mp H).1]
      · rw [show z+q-z=q by ring,abs_of_nonneg q0]
    · rw [mid v h];simpa [abs_le.mpr ⟨v,h⟩]
theorem axis_surj(q:ℝ)(q0:0≤q):Function.Surjective (axis q):=by
  intro w
  by_cases a:0≤w
  · refine ⟨w+q,?_⟩
    rw [(axis_cases q _ q0).1 (by linarith)];ring
  · refine ⟨w-q,?_⟩
    rw [(axis_cases q _ q0).2.1 (by linarith)];ring
theorem singleton_fiber_if_the_band_is_zero_or_the_output_is_off_plane
    (q a b:ℝ)(q0:0≤q)(non:q=0 ∨ axis q a≠0)(eq:axis q a=axis q b):a=b:=by
  rcases non with rfl|non
  · have id(t:ℝ):axis 0 t=t:=by
      rcases le_total 0 t with l|l
      · simpa using (axis_cases 0 t le_rfl).1 l
      · simpa using (axis_cases 0 t le_rfl).2.1 (by simpa using l)
    simpa [id] using eq
  have inv(t:ℝ)(hh:axis q t≠0):t=if 0<axis q t then axis q t+q else axis q t-q:=by
    obtain ⟨hi,lo,mid⟩:=axis_cases q t q0
    rcases lt_or_ge q t with h|h
    · rw [hi h.le,if_pos (sub_pos.mpr h)];ring
    · have low:t< -q:=by by_contra! contra;exact hh (mid contra h)
      rw [lo low.le,if_neg (by linarith:¬0<t+q)];ring
  exact (inv a non).trans (by simpa only [←eq] using (inv b (eq ▸ non)).symm)
def collapse {A:Type*}(b:A→ℝ)(y:A×ℝ):A×ℝ:=(y.1,axis (b y.1) y.2)
def thick {A:Type*}(b:A→ℝ):Set (A×ℝ):={y|y.2=0 ∧ 0<b y.1}
theorem concrete_collapse_surjects_and_every_other_fiber_is_singleton
    {A:Type*}(b:A→ℝ)(non:∀x,0≤b x):
    Function.Surjective (collapse b) ∧
    ∀ x y,collapse b x∉thick b → collapse b x=collapse b y→x=y:=by
  constructor
  · rintro ⟨a,z⟩;obtain ⟨h,hh⟩:=axis_surj (b a) (non a) z
    exact ⟨(a,h),Prod.ext rfl hh⟩
  · rintro ⟨x,a⟩ ⟨y,c⟩ notfixed eq
    have xy:x=y:=congrArg Prod.fst eq
    subst y
    have eqz:axis (b x) a=axis (b x) c:=congrArg Prod.snd eq
    apply congrArg (fun z:ℝ=>(x,z))
    apply singleton_fiber_if_the_band_is_zero_or_the_output_is_off_plane (b x) a c (non x) _ eqz
    by_cases v:0<b x
    · exact Or.inr (fun z=>notfixed ⟨z,v⟩)
    · exact Or.inl (le_antisymm (le_of_not_gt v) (non x))
theorem true_slab_points_and_small_global_displacement
    {A:Type*} [PseudoMetricSpace A](b:A→ℝ)(non:∀x,0≤b x)(x:A×ℝ):
    (collapse b x∈thick b ↔ |x.2|≤b x.1 ∧ 0<b x.1) ∧ dist (collapse b x) x≤b x.1:=by
  obtain ⟨iff0,ab⟩:=axis_zero_iff_and_displacement (b x.1) x.2 (non x.1)
  exact ⟨and_congr_left' iff0,by simpa [collapse,Prod.dist_eq,Real.dist_eq] using ab⟩
end
end FoldedConvexVertex.RelativeAmbientFlow

namespace FoldedConvexVertex.RelativeAmbientFlow
open Set Filter Topology
noncomputable section
def trim(z:ℝ):ℝ:=max (-1) (min 1 z)
theorem axis_positive_negative_fibers_are_exact_translates (q z:ℝ)(q0:0≤q):
    (0<axis q z→q<z ∧ axis q z=z-q) ∧ (axis q z<0→z< -q ∧ axis q z=z+q):=by
  obtain ⟨hi,lo,mid⟩:=axis_cases q z q0
  rcases lt_or_ge q z with h|h
  · rw [hi h.le]
    exact ⟨fun _=>⟨h,rfl⟩,fun a=>by exfalso;linarith⟩
  · rcases lt_or_ge z (-q) with v|v
    · rw [lo v.le]
      exact ⟨fun a=>by exfalso;linarith,fun _=>⟨v,rfl⟩⟩
    · rw [mid v h];constructor <;> intro H <;> exfalso <;> linarith
/-- One local branch formula handles all three cases: strictly open top,
strictly open bottom, and the closed inserted interval including BOTH rims.
It uses only the genuine quotient identity, pointwise fixation of thick
fibers and the actual local sidedness of the normalized surface map. -/
theorem one_chart_across_the_entire_inserted_solid_fiber_and_its_two_adjacent_spatial_sides
    {A:Type*}(b:A→ℝ)(bn:∀x,0≤b x)(H D:(A×ℝ)→A×ℝ)(p:A×ℝ)
    (comm:collapse b (D p)=H (collapse b p))(fixed:collapse b p∈thick b→D p=p)
    (onPlane:collapse b p∈thick b→H (collapse b p)=collapse b p)
    (pos:0<b p.1)
    (side: (0<(collapse b p).2→0<(H (collapse b p)).2) ∧
        ((collapse b p).2<0→(H (collapse b p)).2<0)):
    D p=((H (collapse b p)).1,(H (collapse b p)).2+
      trim (p.2/(b p.1))*b (H (collapse b p)).1):=by
  let z:=H (collapse b p)
  have ex:(D p).1=z.1:=by simpa [collapse,z] using congrArg Prod.fst comm
  have ez:axis (b z.1) (D p).2=z.2:=by
    have q:=congrArg Prod.snd comm
    change axis (b (D p).1) (D p).2=z.2 at q
    rwa [ex] at q
  apply Prod.ext
  · exact ex
  change (D p).2=z.2+trim (p.2/b p.1)*b z.1
  rcases lt_trichotomy 0 (axis (b p.1) p.2) with up|eq|down
  · have c:0<z.2:=side.1 up
    have past:1≤p.2/b p.1:=(le_div_iff₀ pos).mpr (by simpa using
      (axis_positive_negative_fibers_are_exact_translates (b p.1) p.2 pos.le).1 up |>.1.le)
    have place:=(axis_positive_negative_fibers_are_exact_translates (b z.1) (D p).2 (bn z.1)).1 (ez ▸ c)
    rw [trim,min_eq_left past,max_eq_right (by norm_num :(-1:ℝ)≤1),one_mul]
    linarith [place.2]
  · have middle:collapse b p∈thick b:=⟨eq.symm,pos⟩
    have Q:z=collapse b p:=onPlane middle
    have ap: |p.2|≤b p.1:=(axis_zero_iff_and_displacement (b p.1) p.2 pos.le).1.mp eq.symm
    have unitL:(-1:ℝ)≤p.2/b p.1:=(le_div_iff₀ pos).mpr (by linarith [(abs_le.mp ap).1])
    have unitU:p.2/b p.1≤1:=(div_le_iff₀ pos).mpr (by linarith [(abs_le.mp ap).2])
    rw [fixed middle,Q]
    change p.2=axis (b p.1) p.2+trim (p.2/b p.1)*b p.1
    rw [←eq,zero_add,trim,min_eq_right unitU,max_eq_right unitL,div_mul_cancel₀ _ pos.ne']
  · have c:z.2<0:=side.2 down
    have past:p.2/b p.1≤ -1:=(div_le_iff₀ pos).mpr (by
      have u:=(axis_positive_negative_fibers_are_exact_translates (b p.1) p.2 pos.le).2 down
      linarith [u.1])
    have place:=(axis_positive_negative_fibers_are_exact_translates (b z.1) (D p).2 (bn z.1)).2 (ez ▸ c)
    rw [trim,min_eq_right (by linarith),max_eq_left past,neg_one_mul]
    linarith [place.2]
end
end FoldedConvexVertex.RelativeAmbientFlow

namespace FoldedConvexVertex.RelativeAmbientFlow
open Set Filter Topology
noncomputable section
theorem collapse_continuous {A:Type*} [TopologicalSpace A] (b:A→ℝ)(cb:Continuous b):Continuous (collapse b):=by
  change Continuous (fun x:A×ℝ=>(x.1,max (x.2-b x.1) 0 + min (x.2+b x.1) 0))
  fun_prop
/-- Only over the thicker patch must the genuine normalized ambient map
preserve the two local sides. Elsewhere either sign can switch freely.
The central rational chart proves continuity even right at both sides
of the inserted three-dimensional slab. -/
theorem whole_slit_lift_continuous_when_only_the_actual_marked_local_germ_preserves_the_two_sides
    {A:Type*}[MetricSpace A](b:A→ℝ)(bn:∀x,0≤b x)(cb:Continuous b)
    (H D:(A×ℝ)→A×ℝ)(ch:Continuous H)(ih:Function.Injective H)
    (onPlane:∀y∈thick b,H y=y)
    (coor:∀u,0<b u→∀ᶠ z in 𝓝 (u,(0:ℝ)),(0<z.2→0<(H z).2) ∧ (z.2<0→(H z).2<0))
    (comm:∀p,collapse b (D p)=H (collapse b p))(fixed:∀p,collapse b p∈thick b→D p=p):
    Continuous D:=by
  let F:=H∘collapse b
  have cc:=collapse_continuous b cb
  have cf:Continuous F:=ch.comp cc
  have hor(p:A×ℝ):(D p).1=(F p).1:=by simpa [collapse,F] using congrArg Prod.fst (comm p)
  have vert(p:A×ℝ):axis (b (F p).1) (D p).2=(F p).2:=by
    have e:=congrArg Prod.snd (comm p)
    change axis (b (D p).1) (D p).2=(F p).2 at e
    rwa [hor] at e
  have displacement(p:A×ℝ):dist (D p) (F p)≤b (F p).1:=by
    have z:=(true_slab_points_and_small_global_displacement b bn (D p)).2
    calc
      dist (D p) (F p) = dist (collapse b (D p)) (D p) := by rw [comm p];exact dist_comm _ _
      _ ≤ b (D p).1 := z
      _ = b (F p).1 := congrArg b (hor p)
  rw [continuous_iff_continuousAt]
  intro p
  by_cases zero:b (F p).1=0
  · have eq:D p=F p:=dist_le_zero.mp (by simpa [zero] using displacement p)
    apply tendsto_iff_dist_tendsto_zero.mpr
    rw [eq]
    have w:Tendsto (fun q:A×ℝ=>b (F q).1+dist (F q) (F p)) (𝓝 p) (𝓝 0):=by
      have c:Continuous (fun q:A×ℝ=>b (F q).1+dist (F q) (F p)):=
        (cb.comp (continuous_fst.comp cf)).add (cf.dist continuous_const)
      simpa only [zero,dist_self,add_zero] using (c.continuousAt (x:=p)).tendsto
    exact squeeze_zero (fun q=>dist_nonneg) (fun q=>(dist_triangle (D q) (F q) (F p)).trans
      (add_le_add (displacement q) le_rfl)) w
  rcases lt_trichotomy 0 (F p).2 with pos|mid|neg
  · have eq(q:A×ℝ)(h:0<(F q).2):D q=((F q).1,(F q).2+b (F q).1):=by
      apply Prod.ext
      · exact hor q
      · have d:=(axis_positive_negative_fibers_are_exact_translates (b (F q).1) (D q).2 (bn _)).1 ((vert q) ▸ h)
        change (D q).2=(F q).2+b (F q).1
        linarith [d.2,vert q]
    have c:Continuous (fun q:A×ℝ=>((F q).1,(F q).2+b (F q).1)):=
      (continuous_fst.comp cf).prodMk ((continuous_snd.comp cf).add (cb.comp (continuous_fst.comp cf)))
    apply c.continuousAt.congr_of_eventuallyEq
    filter_upwards [((continuous_snd.comp cf).continuousAt (x:=p)).eventually_const_lt pos] with q h
    exact eq q h
  · have good:(F p)∈thick b:=⟨mid.symm,lt_of_le_of_ne (bn _) (Ne.symm zero)⟩
    have fixedF:F p=collapse b p:=ih (onPlane (F p) good)
    have Cp:collapse b p=(p.1,0):=by
      apply Prod.ext
      · rfl
      · change (collapse b p).2=0
        rw [←fixedF,←mid]
    have pos:0<b p.1:=by simpa only [fixedF,collapse] using good.2
    let G(q:A×ℝ):A×ℝ:=((F q).1,(F q).2+trim (q.2/b q.1)*b (F q).1)
    have cg:ContinuousAt G p:=by
      dsimp only [G,trim];fun_prop (disch:=exact pos.ne')
    apply cg.congr_of_eventuallyEq
    have sides:∀ᶠ z in 𝓝 (collapse b p),(0<z.2→0<(H z).2) ∧ (z.2<0→(H z).2<0):=by rw [Cp];exact coor _ pos
    filter_upwards [((cb.comp continuous_fst).continuousAt (x:=p)).eventually_const_lt pos,
      cc.continuousAt.tendsto.eventually sides] with q width side
    exact one_chart_across_the_entire_inserted_solid_fiber_and_its_two_adjacent_spatial_sides
      b bn H D q (comm q) (fixed q) (onPlane _) width side
  · have eq(q:A×ℝ)(h:(F q).2<0):D q=((F q).1,(F q).2-b (F q).1):=by
      apply Prod.ext
      · exact hor q
      · have d:=(axis_positive_negative_fibers_are_exact_translates (b (F q).1) (D q).2 (bn _)).2 ((vert q) ▸ h)
        change (D q).2=(F q).2-b (F q).1
        linarith [d.2,vert q]
    have c:Continuous (fun q:A×ℝ=>((F q).1,(F q).2-b (F q).1)):=
      (continuous_fst.comp cf).prodMk ((continuous_snd.comp cf).sub (cb.comp (continuous_fst.comp cf)))
    apply c.continuousAt.congr_of_eventuallyEq
    filter_upwards [((continuous_snd.comp cf).continuousAt (x:=p)).eventually_lt_const neg] with q h
    exact eq q h
end
end FoldedConvexVertex.RelativeAmbientFlow

namespace FoldedConvexVertex.RelativeAmbientFlow
open Set Filter Topology
open scoped NNReal
noncomputable section
/-- Local side preservation need only be checked for the original
ambient homeomorphism, not independently for its inverse. -/
theorem inverse_side_is_forced_near_each_point_of_the_fixed_open_material_patch
    {A:Type*}[MetricSpace A](b:A→ℝ)(cb:Continuous b)(H:(A×ℝ)≃ₜ(A×ℝ))
    (mark:∀y∈thick b,H y=y)
    (side:∀u,0<b u→∀ᶠ z in 𝓝 (u,(0:ℝ)),(0<z.2→0<(H z).2) ∧ (z.2<0→(H z).2<0)):
    ∀u,0<b u→∀ᶠ z in 𝓝 (u,(0:ℝ)),(0<z.2→0<(H.symm z).2) ∧ (z.2<0→(H.symm z).2<0):=by
  intro u bu
  let c:A×ℝ:=(u,0)
  have hc:H.symm c=c:=by
    apply H.injective
    rw [H.apply_symm_apply,mark c ⟨rfl,bu⟩]
  have tend:Tendsto H.symm (𝓝 c) (𝓝 c):=by
    simpa only [hc] using (H.symm.continuous.continuousAt (x:=c)).tendsto
  have thickNear:∀ᶠ x:A×ℝ in 𝓝 c,0<b x.1:=by
    apply (isOpen_lt continuous_const (cb.comp continuous_fst)).mem_nhds bu
  filter_upwards [tend.eventually (side u bu),tend.eventually thickNear] with z sz bz
  have preserveZero (z0:(H.symm z).2=0):z.2=0:=by
    have m:=mark (H.symm z) ⟨z0,bz⟩
    rw [H.apply_symm_apply] at m
    exact (congrArg Prod.snd m).trans z0
  rw [H.apply_symm_apply] at sz
  rcases lt_trichotomy 0 (H.symm z).2 with p|p|p
  · exact ⟨fun _=>p,fun h=>(not_lt_of_ge (sz.1 p).le h).elim⟩
  · have z0:=preserveZero p.symm
    simp [z0]
  · exact ⟨fun h=>(not_lt_of_ge (sz.2 p).le h).elim,fun _=>p⟩
/-- A true global ambient homeomorphism with a solid fixed spatial disk,
uniformly as close to the given ambient map as its chosen collar width.
Not an immersion, a map on the sheet alone, or a gap assumption. -/
theorem open_the_original_marked_sheet_into_an_actual_solid_fixed_ambient_collar
    {A:Type*}[MetricSpace A](b:A→ℝ)(bn:∀x,0≤b x)(cb:Continuous b)
    (H:(A×ℝ)≃ₜ(A×ℝ))(mark:∀y∈thick b,H y=y)
    (side:∀u,0<b u→∀ᶠ z in 𝓝 (u,(0:ℝ)),(0<z.2→0<(H z).2) ∧ (z.2<0→(H z).2<0))
    (K:ℝ≥0)(hl:LipschitzWith K H)(w:ℝ)(wb:∀u,b u≤w):
    ∃D:(A×ℝ)≃ₜ(A×ℝ),(∀x,collapse b (D x)=H (collapse b x)) ∧
      (∀x,|x.2|≤b x.1→0<b x.1→D x=x) ∧
      ∀x,dist (D x) (H x) ≤ (1+K)*w:=by
  obtain ⟨onto,one⟩:=concrete_collapse_surjects_and_every_other_fiber_is_singleton b bn
  obtain ⟨T,comm,fixed⟩:=whole_space_lift_fixes_every_point_of_every_opened_fiber_and_transports_all_others
    (collapse b) onto (thick b) one H.toEquiv mark
  have invmark(y:A×ℝ)(hy:y∈thick b):H.symm y=y:=by
    apply H.injective
    rw [H.apply_symm_apply,mark y hy]
  have icomm(x:A×ℝ):collapse b (T.symm x)=H.symm (collapse b x):=by
    apply H.injective
    rw [H.apply_symm_apply]
    have c:=comm (T.symm x)
    change collapse b (T (T.symm x))=H (collapse b (T.symm x)) at c
    rw [T.apply_symm_apply] at c
    exact c.symm
  have ifixed(x:A×ℝ)(hx:collapse b x∈thick b):T.symm x=x:=by
    apply T.injective
    rw [T.apply_symm_apply,fixed x hx]
  have f:=whole_slit_lift_continuous_when_only_the_actual_marked_local_germ_preserves_the_two_sides
    b bn cb H T H.continuous H.injective mark side comm fixed
  have g:=whole_slit_lift_continuous_when_only_the_actual_marked_local_germ_preserves_the_two_sides
    b bn cb H.symm T.symm H.symm.continuous H.symm.injective invmark
    (inverse_side_is_forced_near_each_point_of_the_fixed_open_material_patch b cb H mark side) icomm ifixed
  let D:(A×ℝ)≃ₜ(A×ℝ):={toEquiv:=T,continuous_toFun:=f,continuous_invFun:=g}
  refine ⟨D,comm,?_,?_⟩
  · intro x l r
    exact fixed x ((true_slab_points_and_small_global_displacement b bn x).1.mpr ⟨l,r⟩)
  · exact every_such_slit_lift_preserves_the_global_error_up_to_the_collar_width
      (collapse b) H T w K (fun x=>((true_slab_points_and_small_global_displacement b bn x).2).trans (wb _)) comm hl
end
end FoldedConvexVertex.RelativeAmbientFlow

namespace ActualFoldingGrid
open OMA.S_mo_395834 Set Metric Filter MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
/-- n rigid panels give a global n-Lipschitz light bound on every
connected material subset, regardless of crossings, repeated visits, or
how many material sectors are arbitrarily close in the physical vessel. -/
theorem connected_material_trace_diameter_le_number_of_original_panels_times_physical_oscillation
    {X Y:Type*} [MetricSpace X] [MetricSpace Y] {n:ℕ}(T:Fin n→Set X)
    (f:X→Y)(here:∀x,∃i,x∈T i)(iso:∀i,∀x∈T i,∀y∈T i,dist x y=dist (f x) (f y))
    (C:Set X)(connected:IsPreconnected C)(η:ℝ)(nonneg:0≤η)
    (osc:∀x∈C,∀y∈C,dist (f x) (f y)≤η)(a:X)(aa:a∈C)(b:X)(bb:b∈C):
    dist a b ≤ (n:ℝ)*η :=by
  classical
  let D(i:Fin n):Set ℝ:=(fun x=>dist a x) '' (C∩T i)
  let m(i:Fin n):ℝ:=sInf (D i)
  have bd(i):BddBelow (D i):=⟨0,fun _ h=>by obtain ⟨x,_,rfl⟩:=h;exact dist_nonneg⟩
  have iv:=connected.intermediate_value aa bb (show ContinuousOn (fun x=>dist a x) C from (continuous_const.dist continuous_id).continuousOn)
  have inc:Icc 0 (dist a b)⊆⋃i:Fin n,Icc (m i) (m i+η):=by
    intro t ht
    obtain ⟨x,xc,rfl⟩:=iv (by simpa using ht)
    obtain ⟨i,xi⟩:=here x
    have mem:dist a x∈D i:=⟨x,⟨xc,xi⟩,rfl⟩
    refine mem_iUnion.mpr ⟨i,csInf_le (bd i) mem,?_⟩
    have lower:dist a x-η ≤ m i:=by
      apply le_csInf ⟨_,mem⟩
      rintro s ⟨z,⟨zc,zi⟩,rfl⟩
      have ed:dist z x≤η:=(iso i z zi x xi).le.trans (osc z zc x xc)
      linarith [dist_triangle a z x]
    linarith
  have rate : (volume (Icc 0 (dist a b)))≤∑i:Fin n,volume (Icc (m i) (m i+η)):=
    (measure_mono inc).trans (measure_iUnion_fintype_le volume _)
  simp only [Real.volume_Icc,sub_zero,add_sub_cancel_left,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at rate
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) nonneg)).mp
  simpa [ENNReal.ofReal_mul (Nat.cast_nonneg n)] using rate
/-- The measured physical field can be an arbitrary perturbed comparison
drawing, not required to be an isometry, embedding, or triangulation. -/
theorem actual_registered_finite_crease_stock_recovers_a_single_quantitative_inverse_modulus_on_every_connected_patch
    (P:Blank)(f:C(P.region,Space))(rigid:HasCreasePattern P f):
    ∃n:ℕ,∀(C:Set P.region),IsPreconnected C→∀(G:P.region→Space)(d e:ℝ),0≤d→0≤e→
      (∀x∈C,dist (G x) (f x)≤e)→(∀x∈C,∀y∈C,dist (G x) (G y)≤d)→
        ∀a∈C,∀b∈C,dist a b≤(n:ℝ)*(d+2*e):=by
  obtain ⟨n,v,cover,charts⟩:=rigid
  let panel (i:Fin n):Set P.region:={x|x.val∈triangle (v i)}
  have cv(x:P.region):∃i,x∈panel i:=by
    have m:x.val∈⋃i,triangle (v i):=cover.subset x.property
    obtain ⟨i,hi⟩:=mem_iUnion.mp m
    exact ⟨i,hi⟩
  have isom(i:Fin n)(x:P.region)(xm:x∈panel i)(y:P.region)(ym:y∈panel i):dist x y=dist (f x) (f y):=by
    obtain ⟨A,eq⟩:=charts i
    rw [eq x xm,eq y ym,A.isometry.dist_eq];rfl
  refine ⟨n,?_⟩
  intro C conn G d e dp ep close diam a ac b bc
  apply connected_material_trace_diameter_le_number_of_original_panels_times_physical_oscillation panel f cv isom C conn (d+2*e) (by linarith) _ a ac b bc
  intro x xc y yc
  have l:=dist_triangle (f x) (G x) (f y)
  have r:=dist_triangle (G x) (G y) (f y)
  rw [dist_comm (f x) (G x)] at l
  linarith [close x xc,close y yc,diam x xc y yc]
end
end ActualFoldingGrid

namespace FoldedConvexVertex.RealSquareStock
noncomputable section
/-- The diagonal of the actual gusset is (a,0,a). A later seam event
has physical x=0, hence its target abscissa v≤δ; the earlier abscissa u
can never exceed v. Equal positive abscissae cannot occur at two distinct
times on the forward south rim. These data already force a STRICT gap. -/
theorem crossing_the_real_diagonal_before_the_southern_seam_costs_strictly_more_than_the_critical_width
    (h δ a u v:ℝ)(hp:0<h)(dp:0≤δ)(order:u≤v)(seam:v≤δ)
    (strictWalk:u=v→u=0)(diag:(a-u)^2+(h-a)^2≤δ^2):
    (Real.sqrt 2-1)*h < δ :=by
  have sq:Real.sqrt 2 ^ 2 = (2:ℝ):=Real.sq_sqrt (by norm_num)
  have sp:0≤Real.sqrt 2:=Real.sqrt_nonneg _
  have ps:0<Real.sqrt 2-1:=by nlinarith
  have main:(h-u)^2≤(Real.sqrt 2*δ)^2:=by
    calc
      _ ≤ 2*((a-u)^2+(h-a)^2):=by nlinarith [sq_nonneg (2*a-u-h)]
      _ ≤ 2*δ^2:=by linarith
      _ = _ :=by rw [mul_pow,sq]
  have lin:h-u≤Real.sqrt 2*δ:=by
    by_contra neg
    have hh:=mul_self_lt_mul_self (mul_nonneg sp dp) (lt_of_not_ge neg)
    nlinarith
  have strong:h<(1+Real.sqrt 2)*δ:=by
    by_contra nt
    have tuv:u=v:=by nlinarith
    have z:=strictWalk tuv
    have d:δ=0:=by nlinarith
    subst δ
    linarith
  calc
    _ < (Real.sqrt 2-1)*((1+Real.sqrt 2)*δ):=mul_lt_mul_of_pos_left strong ps
    _ = _ :=by calc
      _ = (Real.sqrt 2 ^ 2-1)*δ:=by ring
      _ = _ :=by rw [sq];ring
/-- Both straight legs of the actual folded material switch, traversed in
opposite directions, fit in the critical closed ball about (d,0,h).
A positive target interval widening then makes a continuous selector. -/
theorem every_point_on_both_true_corner_switch_legs_fits_the_exact_critical_closed_ball
    (h:ℝ)(hp:0<h):
    let d:=(Real.sqrt 2-1)*h
    let A:=(h+d)/2
    0<d ∧ d<h ∧ (A-d)^2+(A-h)^2=d^2 ∧
      ∀t:ℝ,0≤t→t≤1→(t*A-d)^2+(t*(A-h))^2≤d^2:=by
  dsimp only
  let d:=(Real.sqrt 2-1)*h
  let A:=(h+d)/2
  change 0<d ∧ d<h ∧ (A-d)^2+(A-h)^2=d^2 ∧ _
  have sq:Real.sqrt 2 ^ 2=(2:ℝ):=Real.sq_sqrt (by norm_num)
  have sp:=Real.sqrt_nonneg (2:ℝ)
  have p:d>0:=mul_pos (by nlinarith) hp
  have sm:d<h:=by dsimp only [d];nlinarith [mul_pos (show 0<2-Real.sqrt 2 by nlinarith) hp]
  have endeq:(A-d)^2+(A-h)^2=d^2:=by
    dsimp only [A,d]
    ring_nf
    nlinarith [congrArg (fun z:ℝ=>z*(h*h)) sq]
  refine ⟨p,sm,endeq,?_⟩
  intro t tp tm
  change (t*A-d)^2+(t*(A-h))^2≤d^2
  have id:(t*A-d)^2+(t*(A-h))^2=(1-t)*d^2+t*((A-d)^2+(A-h)^2)-
    t*(1-t)*(A^2+(A-h)^2):=by ring
  rw [id,endeq]
  nlinarith [mul_nonneg (mul_nonneg tp (sub_nonneg.mpr tm)) (add_nonneg (sq_nonneg A) (sq_nonneg (A-h)))]
end
end FoldedConvexVertex.RealSquareStock

namespace FoldedConvexVertex.RimSelector
open Set Filter Topology
noncomputable section
/-- Each cell label contains the two actual time endpoints of that piece.
Inside a rigid triangle we will replace the old material path by its true
straight segment; no interior membership of the old trace is assumed. -/
inductive Itinerary {I:Type*}(U:I→Set ℝ): ℝ→ℝ→List I→Prop
  | nil (a:ℝ):Itinerary U a a []
  | cons {a m b:ℝ}{i:I}{L:List I}(advance:a < m)(initial:a∈U i)(last:m∈U i)
      (rest:Itinerary U m b L):Itinerary U a b (i::L)
/-- Finitely many closed charts suffice even if a path visits a seam
infinitely often. A last visit per used triangle gives a *strict* schedule
with no repeated chart, not merely a limiting zero-duration switch. -/
theorem finite_strict_original_endpoints_for_every_charted_continuous_rim_trace
    {I:Type*} [Fintype I](U:I→Set ℝ)(cl:∀i,IsClosed (U i))(a₀ b:ℝ)
    (ab:a₀≤b)(cover:∀t∈Icc a₀ b,∃i,t∈U i):
    ∃L:List I,L.Nodup ∧ L.length≤Fintype.card I ∧ Itinerary U a₀ b L:=by
  classical
  have build(N:ℕ):∀(S:Finset I),S.card≤N→∀a:ℝ,a₀≤a→a≤b→
      (∀t∈Ioc a b,∀j,t∈U j→j∈S)→∃L:List I,L.Nodup ∧ (∀j∈L,j∈S) ∧ Itinerary U a b L:=by
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro S sc a aa ab own
      rcases eq_or_lt_of_le ab with same|small
      · subst b; exact ⟨[],List.nodup_nil,by simp,.nil _⟩
      have nb:∀ᶠ t in 𝓝 a,∀j:I,t∈U j→a∈U j:=by
        rw [Filter.eventually_all]
        intro j
        by_cases present:a∈U j
        · exact Filter.Eventually.of_forall (fun _ _=>present)
        · filter_upwards [(cl j).isOpen_compl.mem_nhds present] with t notin
          exact fun q=>(notin q).elim
      have limit:a∈closure (Ioc a b):=by rw [closure_Ioc small.ne];exact ⟨le_rfl,ab⟩
      obtain ⟨t,inall,atb⟩:=(mem_closure_iff_nhds.mp limit) {t|∀j:I,t∈U j→a∈U j} nb
      obtain ⟨i,it⟩:=cover t ⟨aa.trans atb.1.le,atb.2⟩
      have hi:i∈S:=own t atb i it
      obtain ⟨m,hm⟩:=((isCompact_Icc (α:=ℝ) (a:=a) (b:=b)).inter_right (cl i)).exists_isGreatest
        ⟨t,⟨atb.1.le,atb.2⟩,it⟩
      have tm:t ≤ m:=hm.2 ⟨⟨atb.1.le,atb.2⟩,it⟩
      have am:a < m:=atb.1.trans_le tm
      have remaining:∀y∈Ioc m b,∀j,y∈U j→j∈S.erase i:=by
        intro y my j member
        apply Finset.mem_erase.mpr
        refine ⟨?_,own y ⟨am.trans my.1,my.2⟩ j member⟩
        intro e
        subst j
        exact (not_le_of_gt my.1) (hm.2 ⟨⟨am.le.trans my.1.le,my.2⟩,member⟩)
      obtain ⟨L,nd,coverage,tail⟩:=ih (S.erase i).card ((Finset.card_erase_lt_of_mem hi).trans_le sc)
        (S.erase i) le_rfl m (aa.trans am.le) hm.1.1.2 remaining
      refine ⟨i::L,List.nodup_cons.mpr ⟨?_,nd⟩,?_,.cons am (inall i it) hm.1.2 tail⟩
      · intro ii;exact (Finset.mem_erase.mp (coverage i ii)).1 rfl
      · intro j jj
        rcases List.mem_cons.mp jj with e|rest
        · simpa [e] using hi
        · exact (Finset.mem_erase.mp (coverage j rest)).2
  obtain ⟨L,nd,_,path⟩:=build (Fintype.card I) Finset.univ (by simp) a₀ le_rfl ab
    (by intro t ht i h;exact Finset.mem_univ _)
  exact ⟨L,nd,nd.length_le_card,path⟩
end
end FoldedConvexVertex.RimSelector

namespace FoldedConvexVertex.RimSelector
open OMA.S_mo_395834 Set Metric Filter Topology
noncomputable section
/-- Each weak zero-duration switch at ZERO physical error is fictitious:
both actual material knots were in one and the same genuine rigid chart. -/
theorem inside_one_genuine_chart_zero_physical_error_can_never_hide_a_nonzero_material_jump
    (P:Blank)(f:C(P.region,Space))(T:Set Plane)(A:Plane→ᵃⁱ[ℝ]Space)
    (trueDraw:∀p:P.region,p.val∈T→f p=A p.val)(x y:P.region)(xm:x.val∈T)(ym:y.val∈T)
    (w:Space)(xe:f x=w)(ye:f y=w):x=y:=by
  apply Subtype.ext;apply A.injective
  exact (trueDraw x xm).symm.trans (xe.trans (ye.symm.trans (trueDraw y ym)))
/-- The material interpolation and its physical target share a single affine
clock. The endpoint SOCP error inequalities suffice inside the actual rigid
panel, also when the old path made arbitrarily many excursions. -/
theorem a_real_paper_panel_material_chord_keeps_the_unchanged_physical_endpoint_error_bound
    (P:Blank)(f:C(P.region,Space))(T:Set Plane)(cv:Convex ℝ T)(inside:T⊆P.region)
    (A:Plane→ᵃⁱ[ℝ]Space)(place:∀x:P.region,x.val∈T→f x=A x.val)
    (p q:P.region)(pm:p.val∈T)(qm:q.val∈T)(u v:Space)(d:ℝ)
    (err1:dist (f p) u≤d)(err2:dist (f q) v≤d):
    ∃C:C(Time,P.region),C 0=p ∧ C 1=q ∧ ∀t:Time,
      (C t).val=AffineMap.lineMap p.val q.val t.val ∧
        dist (f (C t)) (AffineMap.lineMap u v t.val)≤d:=by
  let L(t:Time):Plane:=AffineMap.lineMap p.val q.val t.val
  have loc(t:Time):L t∈T:=cv.segment_subset pm qm (lineMap_mem_segment ℝ _ _ t.property)
  let C:C(Time,P.region):=⟨fun t=>⟨L t,inside (loc t)⟩,by
    apply Continuous.subtype_mk
    dsimp only [L];simp only [AffineMap.lineMap_apply_module]; fun_prop⟩
  refine ⟨C,Subtype.ext (by simp [C,L]),Subtype.ext (by simp [C,L]),?_⟩
  intro t
  refine ⟨rfl,?_⟩
  have actu:f (C t)=AffineMap.lineMap (f p) (f q) t.val:=by
    rw [place (C t) (loc t),place p pm,place q qm]
    exact A.toAffineMap.apply_lineMap _ _ _
  rw [actu,dist_eq_norm,AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module]
  let a:=1-t.val
  have na:0 ≤ a:=sub_nonneg.mpr t.property.2
  have nt:=t.property.1
  change ‖(a • f p+t.val • f q)-(a • u+t.val • v)‖≤d
  have eq:(a • f p+t.val • f q)-(a • u+t.val • v)=a • (f p-u)+t.val • (f q-v):=by simp only [smul_sub];abel
  rw [eq]
  calc
    _ ≤ ‖a • (f p-u)‖+‖t.val • (f q-v)‖:=norm_add_le _ _
    _ = a*dist (f p) u+t.val*dist (f q) v:=by simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg na,abs_of_nonneg nt,dist_eq_norm]
    _ ≤ a*d+t.val*d:=add_le_add (mul_le_mul_of_nonneg_left err1 na) (mul_le_mul_of_nonneg_left err2 nt)
    _ = d:=by dsimp only [a];ring
end
end FoldedConvexVertex.RimSelector

namespace FoldedConvexVertex.RimSelector
open Set
open scoped NNReal
noncomputable section
/-- The four sign combinations of the opened ambient collar and its
middle identity branch need not have globally closed sign domains.
Continuity suffices: equality with each global formula forms a closed
time set. A path may revisit one sign infinitely often. There is *no*
factor equal to the number of branches in the Lipschitz constant. -/
theorem continuous_pointwise_selection_of_finitely_many_actual_ambient_Lipschitz_maps_preserves_the_exact_constant
    {E Y I:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace Y] [Fintype I]
    (G:I→E→Y)(F:E→Y)(K:ℝ≥0)(source:∀i,LipschitzWith K (G i))(cont:Continuous F)
    (choose:∀x,∃i,F x=G i x):LipschitzWith K F:=by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let p:ℝ→E:=AffineMap.lineMap x y
  let U(i:I):Set ℝ:={t|F (p t)=G i (p t)}
  have cp:Continuous (fun t:ℝ=>p t):=by
    simp only [p,AffineMap.lineMap_apply]
    fun_prop
  have closed(i:I):IsClosed (U i):=isClosed_eq (cont.comp cp) ((source i).continuous.comp cp)
  obtain ⟨L,_,_,it⟩:=finite_strict_original_endpoints_for_every_charted_continuous_rim_trace U closed 0 1
    (by norm_num) (fun t _=>choose (p t))
  have along(a b:ℝ)(L:List I)(it:Itinerary U a b L):
      dist (F (p a)) (F (p b)) ≤ K*((b-a)*dist x y):=by
    induction it with
    | nil a=>simp
    | @cons a m b i L am ha hm rest ih=>
      have step:dist (F (p a)) (F (p m)) ≤ K*((m-a)*dist x y):=by
        change F (p a)=G i (p a) at ha
        change F (p m)=G i (p m) at hm
        rw [ha,hm]
        have h:dist (p a) (p m)=(m-a)*dist x y:=by
          rw [dist_comm];simp [p,dist_lineMap_lineMap,Real.dist_eq,abs_of_pos (sub_pos.mpr am)]
        exact ((source i).dist_le_mul _ _).trans (by rw [h])
      have add:=add_le_add step ih
      have tri:=dist_triangle (F (p a)) (F (p m)) (F (p b))
      linarith
  simpa [p] using along 0 1 L it
end
end FoldedConvexVertex.RimSelector

namespace FoldedConvexVertex.RelativeAmbientFlow
open Set
open scoped NNReal
noncomputable section
/-- Removing height q cannot expand axial distances, and changing the
height by delta costs at most delta, even across a zero-thickness fiber. -/
theorem signed_collapse_joint_sharp_one_plus_one_cost(q r z t:ℝ)(q0:0≤q)(r0:0≤r):
    |axis q z-axis r t|≤|z-t|+|q-r|:=by
  have cases(w x:ℝ)(w0:0≤w):
      (w≤x ∧ axis w x=x-w) ∨ (x≤-w ∧ axis w x=x+w) ∨
      (-w≤x ∧ x≤w ∧ axis w x=0):=by
    obtain ⟨a,b,c⟩:=axis_cases w x w0
    rcases le_total w x with hh|hh
    · exact Or.inl ⟨hh,a hh⟩
    rcases le_total x (-w) with g|g
    · exact Or.inr (Or.inl ⟨g,b g⟩)
    · exact Or.inr (Or.inr ⟨g,hh,c g hh⟩)
  have s1:=le_abs_self (z-t)
  have s2:=neg_le_abs (z-t)
  have s3:=le_abs_self (q-r)
  have s4:=neg_le_abs (q-r)
  rcases cases q z q0 with ⟨hq,eq⟩|⟨hq,eq⟩|⟨hl,hu,eq⟩ <;>
    rcases cases r t r0 with ⟨hr,er⟩|⟨hr,er⟩|⟨vl,vu,er⟩ <;>
    rw [eq,er,abs_le] <;> constructor <;> linarith
def openShear {A:Type*}(b:A→ℝ)(upper:Bool)(x:A×ℝ):A×ℝ:=
  (x.1,if upper then x.2+b x.1 else x.2-b x.1)
theorem two_shears_and_the_pinched_ambient_quotient_have_the_same_lipschitz_cost
    {A:Type*}[PseudoMetricSpace A](b:A→ℝ)(B:ℝ≥0)(ok:LipschitzWith B b)(bn:∀x,0≤b x):
    LipschitzWith (1+B) (collapse b) ∧ ∀s,LipschitzWith (1+B) (openShear b s):=by
  have base(x y:A×ℝ):dist x.1 y.1 ≤ dist x y ∧
        dist x.2 y.2 ≤ dist x y := by
    exact ⟨le_max_left _ _,le_max_right _ _⟩
  have costs(x y:A×ℝ): |b x.1-b y.1| ≤ B*dist x y:=by
    have q:=ok.dist_le_mul x.1 y.1
    rw [Real.dist_eq] at q
    exact q.trans (mul_le_mul_of_nonneg_left (base x y).1 B.coe_nonneg)
  have hori(x y:A×ℝ):dist x.1 y.1≤((1+B:ℝ≥0):ℝ)*dist x y:=by
    exact (base x y).1.trans (by
      push_cast; nlinarith [mul_nonneg B.coe_nonneg (dist_nonneg (x:=x) (y:=y))])
  constructor
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Prod.dist_eq,max_le_iff]
    refine ⟨hori x y,?_⟩
    change |axis (b x.1) x.2-axis (b y.1) y.2|≤_
    have ss:=signed_collapse_joint_sharp_one_plus_one_cost (b x.1) (b y.1) x.2 y.2 (bn _) (bn _)
    have hz:= (base x y).2
    rw [Real.dist_eq] at hz
    push_cast
    nlinarith [costs x y]
  · intro s
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Prod.dist_eq,max_le_iff]
    refine ⟨hori x y,?_⟩
    have hz:=(base x y).2
    rw [Real.dist_eq] at hz
    have hh:=costs x y
    cases s <;> simp only [openShear,Bool.false_eq_true,if_false,if_true,Real.dist_eq]
    · rw [show x.2-b x.1-(y.2-b y.1)=(x.2-y.2)-(b x.1-b y.1) by ring]
      have h:=abs_sub (x.2-y.2) (b x.1-b y.1)
      push_cast;nlinarith
    · rw [show x.2+b x.1-(y.2+b y.1)=(x.2-y.2)+(b x.1-b y.1) by ring]
      have h:=abs_add_le (x.2-y.2) (b x.1-b y.1)
      push_cast;nlinarith
end
end FoldedConvexVertex.RelativeAmbientFlow

namespace FoldedConvexVertex.RelativeAmbientFlow
open Set
open scoped NNReal
noncomputable section
/-- The ambient correction may be assembled on one short time step
by solving the *actual* perturbed identity, without an ambient extension
hypothesis. This step keeps the literal height bound on all space. -/
theorem one_bounded_small_step_is_an_actual_whole_space_homeomorphism_with_the_same_displacement
    {E:Type*}[NormedAddCommGroup E][CompleteSpace E](v:E→E)
    (lip:LipschitzWith (1/2:ℝ≥0) v)(δ:ℝ)(small:∀x,‖v x‖≤δ):
    ∃F:E≃ₜE,(∀x,F x=x+v x) ∧ LipschitzWith 2 F ∧ LipschitzWith 2 F.symm ∧ ∀x,dist (F x) x≤δ:=by
  let G(x:E):E:=x+v x
  have lg:LipschitzWith 2 G:=by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hh:=lip.dist_le_mul x y
    have it:dist (G x) (G y)≤dist x y+dist (v x) (v y):=by
      simp only [G,dist_eq_norm]
      rw [show x+v x-(y+v y)=(x-y)+(v x-v y) by abel]
      exact norm_add_le _ _
    norm_num at hh ⊢
    linarith [dist_nonneg (x:=x) (y:=y)]
  have anti(x y:E):dist x y≤(2:ℝ)*dist (G x) (G y):=by
    have hh:=lip.dist_le_mul x y
    have it:dist x y ≤ dist (G x) (G y)+dist (v x) (v y):=by
      simp only [G,dist_eq_norm]
      calc
        ‖x-y‖=‖(x+v x-(y+v y))-(v x-v y)‖:=by congr 1;abel
        _ ≤ _:=norm_sub_le _ _
    norm_num at hh
    linarith
  have onto:Function.Surjective G:=by
    intro y
    let V(x:E):E:=y-v x
    have c:ContractingWith (1/2:ℝ≥0) V:=by
      constructor
      · norm_num
      · apply LipschitzWith.of_dist_le_mul
        intro x z
        have h:dist (V x) (V z)=dist (v x) (v z):=by
          simp only [V,dist_eq_norm]
          rw [show y-v x-(y-v z)= -(v x-v z) by abel,norm_neg]
        rw [h];exact lip.dist_le_mul x z
    have f:=c.fixedPoint_isFixedPt
    let x:=ContractingWith.fixedPoint V c
    change y-v x=x at f
    exact ⟨x,by change x+v x=y;exact eq_sub_iff_add_eq.mp f.symm⟩
  have inj:Function.Injective G:=by
    intro x y eq
    exact dist_le_zero.mp (by simpa only [eq,dist_self,mul_zero] using anti x y)
  let e:=Equiv.ofBijective G ⟨inj,onto⟩
  have back:LipschitzWith 2 e.symm:=by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h:=anti (e.symm x) (e.symm y)
    change dist _ _≤2*dist (e (e.symm x)) (e (e.symm y)) at h
    simpa only [e.apply_symm_apply,NNReal.coe_ofNat] using h
  let F:E≃ₜE:={toEquiv:=e,continuous_toFun:=lg.continuous,continuous_invFun:=back.continuous}
  refine ⟨F,fun _=>rfl,lg,back,?_⟩
  intro x
  change dist (x+v x) x≤δ
  simpa only [dist_eq_norm,add_sub_cancel_left] using small x
end
end FoldedConvexVertex.RelativeAmbientFlow
namespace FoldedConvexVertex.RelativeAmbientFlow
open Set
open scoped NNReal
noncomputable section
/-- The genuine whole marked lift is a continuous selection of just
three global functions even where unrelated sheets exchange sides.
No multiplication of the Lipschitz cost by the number of charts. -/
theorem whole_marked_slab_lift_is_Lipschitz_with_no_branch_count_loss
    {A:Type*}[NormedAddCommGroup A][NormedSpace ℝ A](b:A→ℝ)(B K:ℝ≥0)
    (bl:LipschitzWith B b)(bn:∀x,0≤b x)(H D:(A×ℝ)→A×ℝ)
    (hl:LipschitzWith K H)(hi:Function.Injective H)(mark:∀y∈thick b,H y=y)
    (cd:Continuous D)(comm:∀x,collapse b (D x)=H (collapse b x))
    (fixed:∀x,collapse b x∈thick b→D x=x):
    LipschitzWith (max 1 ((1+B)*(K*(1+B)))) D:=by
  let F:=H∘collapse b
  let G:Option Bool→(A×ℝ)→A×ℝ
    | none=>id
    | some s=>(openShear b s)∘F
  have ⟨cl,sl⟩:=two_shears_and_the_pinched_ambient_quotient_have_the_same_lipschitz_cost b B bl bn
  apply FoldedConvexVertex.RimSelector.continuous_pointwise_selection_of_finitely_many_actual_ambient_Lipschitz_maps_preserves_the_exact_constant G D _ _ cd
  · intro x
    have horizontal:(D x).1=(F x).1:=by simpa only [collapse,F,Function.comp_apply] using congrArg Prod.fst (comm x)
    have vertical:axis (b (F x).1) (D x).2=(F x).2:=by
      have e:=congrArg Prod.snd (comm x)
      change axis (b (D x).1) (D x).2=(F x).2 at e
      rwa [horizontal] at e
    rcases lt_trichotomy 0 (F x).2 with pos|mid|neg
    · refine ⟨some true,Prod.ext horizontal ?_⟩
      change (D x).2=(F x).2+b (F x).1
      have d:=(axis_positive_negative_fibers_are_exact_translates (b (F x).1) (D x).2 (bn _)).1 (vertical ▸ pos)
      linarith [d.2]
    · by_cases w:0<b (F x).1
      · have m:F x∈thick b:=⟨mid.symm,w⟩
        have eq:F x=collapse b x:=hi (mark _ m)
        exact ⟨none,fixed x (eq ▸ m)⟩
      · have z:b (F x).1=0:=le_antisymm (le_of_not_gt w) (bn _)
        have lim:|((D x).2)|≤b (F x).1:=((axis_zero_iff_and_displacement _ _ (bn _)).1.mp (vertical.trans mid.symm))
        refine ⟨some true,Prod.ext horizontal ?_⟩
        change (D x).2=(F x).2+b (F x).1
        rw [←mid,z,zero_add]
        exact abs_nonpos_iff.mp (z ▸ lim)
    · refine ⟨some false,Prod.ext horizontal ?_⟩
      change (D x).2=(F x).2-b (F x).1
      have d:=(axis_positive_negative_fibers_are_exact_translates (b (F x).1) (D x).2 (bn _)).2 (vertical ▸ neg)
      linarith [d.2]
  · intro i
    cases i with
    | none=>exact LipschitzWith.id.weaken (le_max_left _ _)
    | some s=>exact ((sl s).comp (hl.comp cl)).weaken (le_max_right _ _)
end
end FoldedConvexVertex.RelativeAmbientFlow

namespace FoldedConvexVertex.RelativeAmbientFlow
open Set Filter Topology
open scoped NNReal
noncomputable section
/-- Reflection of the source solid changes no point of the original
flat stock, regardless of how its other pieces were realized. -/
def reverseNormal {A:Type*}[TopologicalSpace A]:(A×ℝ)≃ₜ(A×ℝ) where
  toFun x:=(x.1,-x.2)
  invFun x:=(x.1,-x.2)
  left_inv x:=by simp
  right_inv x:=by simp
  continuous_toFun:=continuous_fst.prodMk continuous_snd.neg
  continuous_invFun:=continuous_fst.prodMk continuous_snd.neg
theorem reverseNormal_is_an_actual_spatial_isometry {A:Type*}[PseudoMetricSpace A]: Isometry (reverseNormal (A:=A)):=by
  apply Isometry.of_dist_eq
  intro x y
  simp [reverseNormal,Prod.dist_eq,Real.dist_eq]
/-- For *any* orientation of a real ambient homeomorphism fixing the
marked plane, choose the correct signs once. Off the original plane
the source reflection is available without changing any stock point. -/
theorem one_normalization_preserves_every_original_flat_stock_point_and_has_the_correct_two_local_sides
    {A:Type*}[MetricSpace A](H:(A×ℝ)≃ₜ(A×ℝ))(U W:Set A)(sub:U⊆W)
    (openU:IsOpen U)(con:IsPreconnected U)(non:U.Nonempty)(h:ℝ)(h0:0<h)
    (fixed:∀u∈W,H (u,0)=(u,0))(guard:∀x∈U×ˢ Ioo (-h) h,(H x).1∈W)
    (K:ℝ≥0)(hl:LipschitzWith K H):
    ∃J:(A×ℝ)≃ₜ(A×ℝ),LipschitzWith K J ∧ (∀x:A,J (x,0)=H (x,0)) ∧
      ∀u∈U,∀ᶠ z in 𝓝 (u,(0:ℝ)),(0<z.2→0<(J z).2) ∧ (z.2<0→(J z).2<0):=by
  have cyl(u:A)(hu:u∈U):∀ᶠ x:A×ℝ in 𝓝 (u,0),x∈U×ˢ Ioo (-h) h:=
    (openU.prod isOpen_Ioo).mem_nhds ⟨hu,neg_lt_zero.mpr h0,h0⟩
  rcases the_two_output_signs_are_opposite_and_constant_across_the_whole_marked_cylinder
    H U W sub openU con non h h0 fixed guard with ⟨up,down⟩|⟨up,down⟩
  · refine ⟨H,hl,fun _=>rfl,?_⟩
    intro u hu
    filter_upwards [cyl u hu] with x hx
    exact ⟨fun pos=>up x ⟨hx.1,pos,hx.2.2⟩,fun neg=>down x ⟨hx.1,hx.2.1,neg⟩⟩
  · let J:=reverseNormal.trans H
    have lj:LipschitzWith K J:=by
      change LipschitzWith K (H ∘ (reverseNormal (A:=A)))
      simpa only [mul_one] using hl.comp (reverseNormal_is_an_actual_spatial_isometry (A:=A)).lipschitz
    refine ⟨J,lj,?_,?_⟩
    · intro x
      simp [J,reverseNormal]
    · intro u hu
      filter_upwards [cyl u hu] with x hx
      constructor
      · intro pos
        exact down (x.1,-x.2) ⟨hx.1,neg_lt_neg hx.2.2,neg_lt_zero.mpr pos⟩
      · intro neg
        exact up (x.1,-x.2) ⟨hx.1,neg_pos.mpr neg,by linarith [hx.2.1]⟩
/-- The guarded cylinder assumption follows directly from the usual
difference between the outer and inner disk radii: only the old
ambient Lip(H) and chosen height matter, not other material layers. -/
theorem outer_minus_inner_physical_margin_controls_the_input_guard
    {A:Type*}[MetricSpace A](H:(A×ℝ)→A×ℝ)(K:ℝ≥0)(hl:LipschitzWith K H)(c:A)
    (R r h:ℝ)(hr:0<h)(margin:R+K*h≤r)(inc:R≤r)
    (fixed:∀u∈Metric.ball c r,H (u,0)=(u,0)):
    ∀ x∈Metric.ball c R×ˢ Ioo (-h) h,(H x).1∈Metric.ball c r:=by
  intro x hx
  have ff:=fixed x.1 ((Metric.ball_subset_ball inc) hx.1)
  have ss:=hl.dist_le_mul x (x.1,0)
  rw [ff] at ss
  have hh:dist (H x).1 x.1≤dist (H x) (x.1,0):=le_max_left _ _
  have input:dist x (x.1,0)=|x.2|:=by simp [Prod.dist_eq,Real.dist_eq]
  rw [input] at ss
  have ab:|x.2|<h:=abs_lt.mpr hx.2
  have cost:=mul_le_mul_of_nonneg_left ab.le K.coe_nonneg
  exact lt_of_le_of_lt (dist_triangle (H x).1 x.1 c) (by linarith [(Metric.mem_ball.mp hx.1)])
end
end FoldedConvexVertex.RelativeAmbientFlow

namespace FoldedConvexVertex.RelativeAmbientFlow
open Set Filter Topology
open scoped NNReal
noncomputable section
/-- A relative result genuinely on every original flat stock point and
every point of a positive spatial band; no axis orientation or map on
the solid is presumed. Unrestricted existence of ambient approximants
to an arbitrary weak surface is *not* an input-free consequence. -/
theorem one_actual_UC_ambient_homeomorphism_fixes_the_entire_marked_solid_without_presuming_its_side
    {A:Type*}[NormedAddCommGroup A][NormedSpace ℝ A](H:(A×ℝ)≃ₜ(A×ℝ))(U W:Set A)(sub:U⊆W)
    (openU:IsOpen U)(con:IsPreconnected U)(non:U.Nonempty)(h:ℝ)(h0:0<h)
    (fixed:∀u∈W,H (u,0)=(u,0))(guard:∀x∈U×ˢ Ioo (-h) h,(H x).1∈W)
    (K:ℝ≥0)(hl:LipschitzWith K H)(b:A→ℝ)(B:ℝ≥0)(bl:LipschitzWith B b)
    (bn:∀x,0≤b x)(sup:∀u,0<b u→u∈U)(w:ℝ)(wb:∀u,b u≤w):
    ∃D:(A×ℝ)≃ₜ(A×ℝ),LipschitzWith (max 1 ((1+B)*(K*(1+B)))) D ∧ UniformContinuous D ∧
        (∀x,|x.2|≤b x.1→0<b x.1→D x=x) ∧ ∀u:A,dist (D (u,0)) (H (u,0))≤(1+K)*w:=by
  obtain ⟨J,lj,same,side⟩:=one_normalization_preserves_every_original_flat_stock_point_and_has_the_correct_two_local_sides
    H U W sub openU con non h h0 fixed guard K hl
  have mark(y:A×ℝ)(hy:y∈thick b):J y=y:=by
    obtain ⟨u,z⟩:=y
    obtain ⟨zero,pos⟩:=hy
    change z=0 at zero
    subst z
    exact (same u).trans (fixed u (sub (sup u pos)))
  obtain ⟨D,comm,solid,close⟩:=open_the_original_marked_sheet_into_an_actual_solid_fixed_ambient_collar
    b bn bl.continuous J mark (fun u pos=>side u (sup u pos)) K lj w wb
  have onfib(x:A×ℝ)(hx:collapse b x∈thick b):D x=x:=by
    obtain ⟨v,p⟩:=(true_slab_points_and_small_global_displacement b bn x).1.mp hx
    exact solid x v p
  have ld:=whole_marked_slab_lift_is_Lipschitz_with_no_branch_count_loss b B K bl bn J D lj J.injective mark
    D.continuous comm onfib
  refine ⟨D,ld,ld.uniformContinuous,solid,?_⟩
  intro u
  simpa only [same] using close (u,0)
end
end FoldedConvexVertex.RelativeAmbientFlow

namespace FoldedConvexVertex.RelativeAmbientFlow
open Set Filter Topology
noncomputable section
/-- No Lipschitz bound, and no modulus of continuity of the ambient
realization enters the actual uniform error on the entire original stock. -/
theorem entire_marked_collar_costs_just_its_own_width_on_flat_material
    {A:Type*}[MetricSpace A](b:A→ℝ)(bn:∀x,0≤b x)(cb:Continuous b)
    (H:(A×ℝ)≃ₜ(A×ℝ))(mark:∀y∈thick b,H y=y)
    (side:∀u,0<b u→∀ᶠ z in 𝓝 (u,(0:ℝ)),(0<z.2→0<(H z).2) ∧ (z.2<0→(H z).2<0))
    (w:ℝ)(wb:∀u,b u≤w):
    ∃D:(A×ℝ)≃ₜ(A×ℝ),(∀x,collapse b (D x)=H (collapse b x)) ∧
      (∀x,|x.2|≤b x.1→0<b x.1→D x=x) ∧
      ∀u:A,dist (D (u,0)) (H (u,0)) ≤w:=by
  obtain ⟨onto,one⟩:=concrete_collapse_surjects_and_every_other_fiber_is_singleton b bn
  obtain ⟨T,comm,fixed⟩:=whole_space_lift_fixes_every_point_of_every_opened_fiber_and_transports_all_others
    (collapse b) onto (thick b) one H.toEquiv mark
  have invmark(y:A×ℝ)(hy:y∈thick b):H.symm y=y:=by
    apply H.injective
    rw [H.apply_symm_apply,mark y hy]
  have icomm(x:A×ℝ):collapse b (T.symm x)=H.symm (collapse b x):=by
    apply H.injective
    rw [H.apply_symm_apply]
    have c:=comm (T.symm x)
    change collapse b (T (T.symm x))=H (collapse b (T.symm x)) at c
    rw [T.apply_symm_apply] at c
    exact c.symm
  have ifixed(x:A×ℝ)(hx:collapse b x∈thick b):T.symm x=x:=by
    apply T.injective
    rw [T.apply_symm_apply,fixed x hx]
  have f:=whole_slit_lift_continuous_when_only_the_actual_marked_local_germ_preserves_the_two_sides
    b bn cb H T H.continuous H.injective mark side comm fixed
  have g:=whole_slit_lift_continuous_when_only_the_actual_marked_local_germ_preserves_the_two_sides
    b bn cb H.symm T.symm H.symm.continuous H.symm.injective invmark
    (inverse_side_is_forced_near_each_point_of_the_fixed_open_material_patch b cb H mark side) icomm ifixed
  let D:(A×ℝ)≃ₜ(A×ℝ):={toEquiv:=T,continuous_toFun:=f,continuous_invFun:=g}
  refine ⟨D,comm,?_,?_⟩
  · intro x l r
    exact fixed x ((true_slab_points_and_small_global_displacement b bn x).1.mpr ⟨l,r⟩)
  · intro u
    have flatc:collapse b (u,0)=(u,0):=by
      have p:axis (b u) 0=0:=(axis_zero_iff_and_displacement (b u) 0 (bn u)).1.mpr (by simpa using bn u)
      simp [collapse,p]
    have cc:collapse b (D (u,0))=H (u,0):=by rw [show collapse b (D (u,0))=H (collapse b (u,0)) from comm _,flatc]
    rw [←cc,dist_comm]
    exact (true_slab_points_and_small_global_displacement b bn _).2.trans (wb _)
/-- On a bounded sheet neighborhood a continuous ambient realization
may be made uniformly continuous on every point of space without
assuming any global distortion estimate. The map is kept literally
unchanged throughout the chosen ball, not merely on the paper. -/
theorem arbitrary_continuous_spatial_drawing_has_a_uniformly_continuous_extension_unchanged_on_a_whole_given_ball
    {E F:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][ProperSpace E][MetricSpace F]
    (H:E→F)(cont:Continuous H)(R:ℝ)(rp:0<R):
    ∃D:C(E,F),UniformContinuous D ∧ (∀x,‖x‖≤R→D x=H x) ∧
       (Function.Injective H→InjOn D (Metric.closedBall 0 R)):=by
  obtain ⟨P,lp,inside,fix⟩:=one_radial_velocity_clamp_has_exact_round_height_and_absolute_lipschitz_cost (E:=E) R rp
  let D:C(E,F):=⟨H∘P,cont.comp lp.continuous⟩
  have hh:UniformContinuousOn H (Metric.closedBall 0 R):=
    (isCompact_closedBall (0:E) R).uniformContinuousOn_of_continuous cont.continuousOn
  have hit(x:E):P x∈Metric.closedBall (0:E) R:=by simpa only [Metric.mem_closedBall,dist_zero_right] using inside x
  have agree(x:E)(hx:‖x‖≤R):D x=H x:=congrArg H (fix x hx)
  refine ⟨D,?_,agree,?_⟩
  · apply uniformContinuousOn_univ.mp
    exact hh.comp lp.uniformContinuous.uniformContinuousOn (fun x _=>hit x)
  · intro inj x hx y hy eq
    rw [agree x (by simpa using hx),agree y (by simpa using hy)] at eq
    exact inj eq
/-- Compactly buffered marked cores admit an ordinary positive side
guard for any continuous ambient homeomorphism, without a Lipschitz
hypothesis, a derivative bound or clearance from any other sheet. -/
theorem compact_inner_disk_gives_a_uniform_two_sided_guard_under_bare_continuity
    {A:Type*}[MetricSpace A][ProperSpace A](H:(A×ℝ)≃ₜ(A×ℝ))(c:A)(R r:ℝ)(room:R<r)
    (fix:∀u∈Metric.ball c r,H (u,0)=(u,0)):
    ∃a:ℝ,0<a ∧ ∀x∈(Metric.ball c R)×ˢ Ioo (-a) a,(H x).1∈Metric.ball c r:=by
  let W: Set (A×ℝ):=(fun x:A×ℝ=>(H x).1) ⁻¹' Metric.ball c r
  have op:IsOpen W:=Metric.isOpen_ball.preimage (continuous_fst.comp H.continuous)
  have ss:(Metric.closedBall c R)×ˢ ({0}:Set ℝ)⊆W:=by
    rintro ⟨u,z⟩ ⟨uu,zz⟩
    have iz:z=0:=Set.mem_singleton_iff.mp zz
    subst z
    have ur:u∈Metric.ball c r:=Metric.mem_ball.mpr ((Metric.mem_closedBall.mp uu).trans_lt room)
    change (H (u,0)).1∈Metric.ball c r
    rw [fix u ur];exact ur
  obtain ⟨U,V,_,ov,cu,cv,uv⟩:=generalized_tube_lemma (isCompact_closedBall c R) isCompact_singleton op ss
  obtain ⟨a,ap,inside⟩:=Metric.isOpen_iff.mp ov 0 (cv (Set.mem_singleton 0))
  refine ⟨a,ap,?_⟩
  rintro ⟨u,z⟩ ⟨uu,zz⟩
  apply uv
  exact ⟨cu (Metric.ball_subset_closedBall uu),inside (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using abs_lt.mpr zz)⟩
end
end FoldedConvexVertex.RelativeAmbientFlow

namespace FoldedConvexVertex.RelativeAmbientFlow
open Set Filter Topology
open scoped NNReal
noncomputable section
theorem a_topological_side_choice_only_by_reflecting_the_source_and_preserving_every_flat_point
    {A:Type*}[MetricSpace A](H:(A×ℝ)≃ₜ(A×ℝ))(U W:Set A)(sub:U⊆W)
    (openU:IsOpen U)(con:IsPreconnected U)(non:U.Nonempty)(h:ℝ)(h0:0<h)
    (fixed:∀u∈W,H (u,0)=(u,0))(guard:∀x∈U×ˢ Ioo (-h) h,(H x).1∈W):
    ∃J:(A×ℝ)≃ₜ(A×ℝ),(∀x:A,J (x,0)=H (x,0)) ∧
      ∀u∈U,∀ᶠ z in 𝓝 (u,(0:ℝ)),(0<z.2→0<(J z).2) ∧ (z.2<0→(J z).2<0):=by
  have cyl(u:A)(hu:u∈U):∀ᶠ x:A×ℝ in 𝓝 (u,0),x∈U×ˢ Ioo (-h) h:=
    (openU.prod isOpen_Ioo).mem_nhds ⟨hu,neg_lt_zero.mpr h0,h0⟩
  rcases the_two_output_signs_are_opposite_and_constant_across_the_whole_marked_cylinder
    H U W sub openU con non h h0 fixed guard with ⟨up,down⟩|⟨up,down⟩
  · refine ⟨H,fun _=>rfl,?_⟩
    intro u hu
    filter_upwards [cyl u hu] with x hx
    exact ⟨fun pos=>up x ⟨hx.1,pos,hx.2.2⟩,fun neg=>down x ⟨hx.1,hx.2.1,neg⟩⟩
  · let J:=reverseNormal.trans H
    refine ⟨J,?_,?_⟩
    · intro x
      simp [J,reverseNormal]
    · intro u hu
      filter_upwards [cyl u hu] with x hx
      constructor
      · intro pos
        exact down (x.1,-x.2) ⟨hx.1,neg_lt_neg hx.2.2,neg_lt_zero.mpr pos⟩
      · intro neg
        exact up (x.1,-x.2) ⟨hx.1,neg_pos.mpr neg,by linarith [hx.2.1]⟩

theorem any_continuous_ambient_homeomorphism_fixing_a_flat_disk_has_a_globally_injective_exact_solidification
    {A:Type*}[NormedAddCommGroup A][NormedSpace ℝ A][ProperSpace A](H:(A×ℝ)≃ₜ(A×ℝ))
    (c:A)(r:ℝ)(rp:0<r)
    (fix:∀u∈Metric.ball c r,H (u,0)=(u,0))(ε:ℝ)(ep:0<ε):
    ∃D:(A×ℝ)≃ₜ(A×ℝ),∃h:ℝ,0<h ∧
       (∀u:A,dist u c<r/2→∀z:A×ℝ,dist z (u,0)<h→D z=z) ∧
       ∀u:A,dist (D (u,0)) (H (u,0))<ε:=by
  let R:=3*r/4
  have posR:0<R:=by dsimp [R];linarith
  have Rr:R<r:=by dsimp [R];linarith
  obtain ⟨a,ap,guard⟩:=compact_inner_disk_gives_a_uniform_two_sided_guard_under_bare_continuity H c R r Rr fix
  let w:=min (r/16) (ε/2)
  have wp:0<w:=lt_min (by positivity) (half_pos ep)
  have wr:w≤r/16:=min_le_left _ _
  have small:w<ε:=(min_le_right _ _).trans_lt (half_lt_self ep)
  let b(u:A):ℝ:=min w (max 0 (R-dist u c))
  have bl:LipschitzWith 1 b:=by
    have dd:LipschitzWith 1 (fun u:A=>dist u c):=by
      apply LipschitzWith.of_dist_le_mul
      intro u v
      simpa only [NNReal.coe_one,one_mul,Real.dist_eq] using abs_dist_sub_le u v c
    have ee:LipschitzWith 1 (fun u:A=>R-dist u c):=by
      apply LipschitzWith.of_dist_le_mul
      intro u v
      have hh:=dd.dist_le_mul u v
      simp only [Real.dist_eq] at hh ⊢
      rw [show R-dist u c-(R-dist v c)= -(dist u c-dist v c) by ring,abs_neg]
      exact hh
    have changeb:b=(fun u:A=>min (max (R-dist u c) 0) w):=by
      funext u;change min w (max 0 (R-dist u c))=min (max (R-dist u c) 0) w
      rw [min_comm w,max_comm (0:ℝ)]
    rw [changeb];exact (ee.max_const 0).min_const w
  have bn(u:A):0≤b u:=le_min wp.le (le_max_left _ _)
  have sup(u:A)(bu:0<b u):u∈Metric.ball c R:=by
    have p:0 < max 0 (R-dist u c):=bu.trans_le (min_le_right _ _)
    exact Metric.mem_ball.mpr (sub_pos.mp ((lt_max_iff.mp p).resolve_left (lt_irrefl _)))
  have bc:IsPreconnected (Metric.ball c R):=(convex_ball c R).isPreconnected
  obtain ⟨J,same,side⟩:=a_topological_side_choice_only_by_reflecting_the_source_and_preserving_every_flat_point
    H (Metric.ball c R) (Metric.ball c r) (Metric.ball_subset_ball Rr.le) Metric.isOpen_ball bc
    ⟨c,Metric.mem_ball_self posR⟩ a ap fix guard
  have mark(y:A×ℝ)(hy:y∈thick b):J y=y:=by
    rcases y with ⟨u,z⟩
    obtain ⟨zero,pos⟩:=hy
    change z=0 at zero
    subst z
    exact (same u).trans (fix u ((Metric.ball_subset_ball Rr.le) (sup u pos)))
  obtain ⟨D,_,rigid,close⟩:=entire_marked_collar_costs_just_its_own_width_on_flat_material
    b bn bl.continuous J mark (fun u pos=>side u (sup u pos)) w (fun _=>min_le_left _ _)
  refine ⟨D,w/2,half_pos wp,?_,?_⟩
  swap
  · intro u;rw [←same u];exact (close u).trans_lt small
  intro u near z short
  have hh:dist z.1 u≤dist z (u,0):=le_max_left _ _
  have vv:dist z.2 (0:ℝ)≤dist z (u,0):=le_max_right _ _
  have loc:dist z.1 c≤dist z.1 u+dist u c:=dist_triangle _ _ _
  have eq:b z.1=w:=by
    apply min_eq_left
    apply le_trans _ (le_max_right _ _)
    dsimp [R];linarith
  apply rigid z
  · rw [eq]
    simpa only [Real.dist_eq,sub_zero] using vv.trans (short.le.trans (half_le_self wp.le))
  · rwa [eq]

end
end FoldedConvexVertex.RelativeAmbientFlow

namespace FoldedConvexVertex.RelativeAmbientFlow
open Set
open scoped NNReal
noncomputable section
/-- Moving sample labels may include the whole original stock and every
point of an already thick three-dimensional rigid marked tube. Labels
may coincide physically and no inverse to the moving cloud is assumed.
The conclusion is a *single* continuous Lipschitz field on all spacetime,
not a separate discontinuously chosen extension on each time slice. -/
theorem one_global_spacetime_velocity_extends_every_prescribed_velocity_even_at_coincident_labels
    {T E I:Type*} [PseudoMetricSpace T] [PseudoMetricSpace E]
    (loc:T→I→E)(val:T→I→ℝ)(K S B:ℝ≥0)
    (spatial:∀t i j,dist (val t i) (val t j) ≤ K*dist (loc t i) (loc t j))
    (speed:∀i,LipschitzWith S (fun t=>loc t i))
    (acceleration:∀i,LipschitzWith B (fun t=>val t i)):
    ∃A:T×E→ℝ,LipschitzWith (K+K*S+B) A ∧ ∀t i,A (t,loc t i)=val t i:=by
  classical
  let cloud:Set (T×E):={z|∃ i,loc z.1 i=z.2}
  let F(z:T×E):ℝ:=if h:∃ i,loc z.1 i=z.2 then val z.1 h.choose else 0
  have respect(t:T)(i:I):F (t,loc t i)=val t i:=by
    let h:∃j,loc t j=loc t i:=⟨i,rfl⟩
    have cone:=spatial t h.choose i
    rw [h.choose_spec,dist_self,mul_zero] at cone
    have eq:=dist_le_zero.mp cone
    simpa [F,h] using eq
  have lip:LipschitzOnWith (K+K*S+B) F cloud:=by
    apply LipschitzOnWith.of_dist_le_mul
    rintro ⟨t,x⟩ ⟨i,hi⟩ ⟨u,y⟩ ⟨j,hj⟩
    change loc t i=x at hi
    change loc u j=y at hj
    subst x;subst y
    rw [respect,respect]
    let d:=dist (t,loc t i) (u,loc u j)
    have clock:dist t u ≤ d:=le_max_left _ _
    have space:dist (loc t i) (loc u j) ≤ d:=le_max_right _ _
    have aux:dist (loc t i) (loc t j) ≤ d+S*d:=calc
      _ ≤ dist (loc t i) (loc u j)+dist (loc u j) (loc t j):=dist_triangle _ _ _
      _ ≤ d+S*d:=by
        rw [dist_comm (loc u j)]
        exact add_le_add space (((speed j).dist_le_mul t u).trans (mul_le_mul_of_nonneg_left clock S.coe_nonneg))
    have fin:=dist_triangle (val t i) (val t j) (val u j)
    have a1:dist (val t i) (val t j) ≤ K*(d+S*d):=(spatial t i j).trans (mul_le_mul_of_nonneg_left aux K.coe_nonneg)
    have a2:dist (val t j) (val u j) ≤ B*d:=((acceleration j).dist_le_mul t u).trans (mul_le_mul_of_nonneg_left clock B.coe_nonneg)
    change dist (val t i) (val u j) ≤ (↑(K+K*S+B):ℝ)*d
    push_cast
    linarith
  obtain ⟨A,hA,ext⟩:=lip.extend_real
  exact ⟨A,hA,fun t i=>(ext (show (t,loc t i)∈cloud from ⟨i,rfl⟩)).symm.trans (respect t i)⟩
end
end FoldedConvexVertex.RelativeAmbientFlow

namespace FoldedConvexVertex.RelativeAmbientFlow
open Set
open scoped NNReal
open OMA.S_mo_395834
noncomputable section
/-- Uniformly bounded joint physical velocity in genuine ℝ³, even if
the moving material/marked-collar labels have multiple descriptions.
A global norm bound is retained so Picard's time interval is independent
of the starting position anywhere in ambient space. -/
theorem one_bounded_Euclidean_velocity_for_every_actual_marked_and_unmarked_label
    {T I:Type*} [PseudoMetricSpace T] (loc:T→I→Space)(val:T→I→Space)(K S B M:ℝ≥0)
    (spatial:∀j:Fin 3,∀t i k,dist (val t i j) (val t k j) ≤ K*dist (loc t i) (loc t k))
    (speed:∀i,LipschitzWith S (fun t=>loc t i))
    (acceleration:∀j:Fin 3,∀i,LipschitzWith B (fun t=>val t i j))
    (bounded:∀t i j,|val t i j|≤M):
    ∃A:T×Space→Space,∃L U:ℝ≥0,LipschitzWith L A ∧ (∀z,‖A z‖≤U) ∧ ∀t i,A (t,loc t i)=val t i:=by
  classical
  have H(j:Fin 3):∃a:T×Space→ℝ,LipschitzWith (K+K*S+B) a ∧ ∀t i,a (t,loc t i)=val t i j:=
    one_global_spacetime_velocity_extends_every_prescribed_velocity_even_at_coincident_labels
      loc (fun t i=>val t i j) K S B (spatial j) speed (acceleration j)
  choose g lg matchg using H
  let c(j:Fin 3)(z:T×Space):ℝ:=max (min (g j z) (M:ℝ)) (-(M:ℝ))
  have lc(j:Fin 3):LipschitzWith (K+K*S+B) (c j):=((lg j).min_const _).max_const _
  have small(j:Fin 3)(z:T×Space):|c j z|≤M:=abs_le.mpr
    ⟨le_max_right _ _,max_le (min_le_right _ _) (by linarith [M.coe_nonneg])⟩
  let G(z:T×Space):Fin 3→ℝ:=fun j=>c j z
  have lG:LipschitzWith (K+K*S+B) G:=by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    apply (dist_pi_le_iff (mul_nonneg (by positivity) dist_nonneg)).mpr
    exact fun j=>(lc j).dist_le_mul x y
  let A: (Fin 3→ℝ)→L[ℝ]Space:=(PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin 3=>ℝ)).symm.toContinuousLinearMap
  refine ⟨A∘G,‖A‖₊*(K+K*S+B),‖A‖₊*M,A.lipschitz.comp lG,?_,?_⟩
  · intro z
    have GG:‖G z‖≤M:=(pi_norm_le_iff_of_nonneg M.coe_nonneg).mpr (fun j=>by simpa [Real.norm_eq_abs] using small j z)
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left GG (norm_nonneg A))
  · intro t i
    ext j
    change max (min (g j (t,loc t i)) (M:ℝ)) (-(M:ℝ))=val t i j
    rw [matchg,min_eq_left (abs_le.mp (bounded t i j)).2,max_eq_left (abs_le.mp (bounded t i j)).1]
end
end FoldedConvexVertex.RelativeAmbientFlow

namespace FoldedConvexVertex.RelativeAmbientFlow
open Set
open scoped NNReal
open OMA.S_mo_395834
noncomputable section
/-- The extension takes its values in a *round* velocity ball of the
actual radius, rather than a coordinate cube with larger diagonals. -/
theorem one_bounded_true_space_velocity_for_all_marked_chords_without_any_loss_of_radius
    {T I:Type*}[PseudoMetricSpace T](loc:T→I→Space)(d:I→Space)(K S:ℝ≥0)(R:ℝ≥0)(r:0<R)
    (spatial:∀j:Fin 3,∀t i k,dist (d i j) (d k j)≤K*dist (loc t i) (loc t k))
    (speed:∀i,LipschitzWith S (fun t=>loc t i))
    (small:∀i,‖d i‖≤R)(coordinate:∀i j,|d i j|≤R):
    ∃A:T×Space→Space,∃L:ℝ≥0,LipschitzWith L A ∧ (∀p,‖A p‖≤R) ∧ ∀t i,A (t,loc t i)=d i:=by
  obtain ⟨G,L,U,hG,_,hit⟩:=one_bounded_Euclidean_velocity_for_every_actual_marked_and_unmarked_label
    loc (fun _ i=>d i) K S 0 R spatial speed (fun _ _=>LipschitzWith.const _) (fun _ i j=>coordinate i j)
  obtain ⟨P,lP,bP,matchP⟩:=one_radial_velocity_clamp_has_exact_round_height_and_absolute_lipschitz_cost (E:=Space) R r
  exact ⟨P∘G,2*L,lP.comp hG,fun p=>bP _,fun t i=>by simpa only [Function.comp_apply,hit] using matchP (d i) (small i)⟩
/-- Sharp accumulation over a finite physical isotopy: no factor from
the potentially enormous Lipschitz constants of the intervening maps
is paid in the movement of *any* ambient point. -/
theorem join_genuine_ambient_corrections_without_multiplying_their_uniform_motion_budgets
    {E I:Type*}[NormedAddCommGroup E][CompleteSpace E](loc:ℕ→I→E)(b:ℝ)
    (V:ℕ→E→E)(lv:∀k,LipschitzWith (1/2:ℝ≥0) (V k))(bv:∀k x,‖V k x‖≤b)
    (hit:∀k i,loc k i+V k (loc k i)=loc (k+1) i)(n:ℕ):
    ∃D:E≃ₜE,(∀i,D (loc 0 i)=loc n i) ∧ (∀x,dist (D x) x≤n*b) ∧
       LipschitzWith (2^n) D ∧ LipschitzWith (2^n) D.symm:=by
  induction n with
  | zero=>
    refine ⟨Homeomorph.refl E,fun _=>rfl,?_,?_,?_⟩
    · intro x;simp
    · change LipschitzWith (2^0) (@id E)
      rw [pow_zero];exact LipschitzWith.id
    · change LipschitzWith (2^0) (@id E)
      rw [pow_zero];exact LipschitzWith.id
  | succ n ih=>
    obtain ⟨D,tracks,move,ld,back⟩:=ih
    obtain ⟨F,tr,lf,bf,step⟩:=one_bounded_small_step_is_an_actual_whole_space_homeomorphism_with_the_same_displacement
      (V n) (lv n) b (bv n)
    let G:=D.trans F
    refine ⟨G,?_,?_,?_,?_⟩
    · intro i
      change F (D (loc 0 i))=loc (n+1) i
      rw [tracks,tr,hit]
    · intro x
      calc
        dist (F (D x)) x ≤ dist (F (D x)) (D x)+dist (D x) x:=dist_triangle _ _ _
        _ ≤ b+n*b:=add_le_add (step _) (move x)
        _ = ((n+1:ℕ):ℝ)*b:=by push_cast;ring
    · change LipschitzWith (2^(n+1)) (F ∘ D)
      simpa only [pow_succ',Nat.cast_ofNat] using lf.comp ld
    · change LipschitzWith (2^(n+1)) (D.symm ∘ F.symm)
      simpa only [pow_succ] using back.comp bf
end
end FoldedConvexVertex.RelativeAmbientFlow

namespace FoldedConvexVertex.RelativeAmbientFlow
open Set Filter Topology
open scoped NNReal
noncomputable section
/-- The tube has a positive radius independent of every point of the
marked half-disk. The comparison is made on *all* flat stock points,
including arbitrary other layers, with any requested absolute error. -/
theorem one_marked_planar_disk_suffices_for_an_arbitrarily_close_globally_injective_solid_tube
    {A:Type*}[NormedAddCommGroup A][NormedSpace ℝ A](H:(A×ℝ)≃ₜ(A×ℝ))
    (K:ℝ≥0)(hl:LipschitzWith K H)(c:A)(r:ℝ)(rp:0<r)
    (fix:∀u∈Metric.ball c r,H (u,0)=(u,0))(ε:ℝ)(ep:0<ε):
    ∃D:(A×ℝ)≃ₜ(A×ℝ),UniformContinuous D ∧ ∃h:ℝ,0<h ∧
       (∀u:A,dist u c<r/2→∀z:A×ℝ,dist z (u,0)<h→D z=z) ∧
       ∀u:A,dist (D (u,0)) (H (u,0))<ε:=by
  let R:=3*r/4
  have posR:0<R:=by dsimp [R];linarith
  have Rr:R<r:=by dsimp [R];linarith
  let a:=(r-R)/((K:ℝ)+1)
  have kp:0<(K:ℝ)+1:=by positivity
  have ap:0<a:=div_pos (sub_pos.mpr Rr) kp
  have km:R+K*a≤r:=by
    have mul:((K:ℝ)+1)*a=r-R:=by dsimp [a];field_simp
    linarith
  let w:=min (r/16) (ε/(2*((K:ℝ)+1)))
  have wp:0<w:=lt_min (by positivity) (div_pos ep (mul_pos (by norm_num) kp))
  have wr:w≤r/16:=min_le_left _ _
  have small:(1+(K:ℝ))*w<ε:=by
    have le:w≤ε/(2*((K:ℝ)+1)):=min_le_right _ _
    have bound: w*(2*((K:ℝ)+1))≤ε:=(le_div_iff₀ (mul_pos (by norm_num) kp)).mp le
    nlinarith
  let b(u:A):ℝ:=min w (max 0 (R-dist u c))
  have bl:LipschitzWith 1 b:=by
    have dd:LipschitzWith 1 (fun u:A=>dist u c):=by
      apply LipschitzWith.of_dist_le_mul
      intro u v
      simpa only [NNReal.coe_one,one_mul,Real.dist_eq] using abs_dist_sub_le u v c
    have ee:LipschitzWith 1 (fun u:A=>R-dist u c):=by
      apply LipschitzWith.of_dist_le_mul
      intro u v
      have hh:=dd.dist_le_mul u v
      simp only [Real.dist_eq] at hh ⊢
      rw [show R-dist u c-(R-dist v c)= -(dist u c-dist v c) by ring,abs_neg]
      exact hh
    have changeb:b=(fun u:A=>min (max (R-dist u c) 0) w):=by
      funext u;change min w (max 0 (R-dist u c))=min (max (R-dist u c) 0) w
      rw [min_comm w,max_comm (0:ℝ)]
    rw [changeb];exact (ee.max_const 0).min_const w
  have bn(u:A):0≤b u:=le_min wp.le (le_max_left _ _)
  have sup(u:A)(bu:0<b u):u∈Metric.ball c R:=by
    have p:0 < max 0 (R-dist u c):=bu.trans_le (min_le_right _ _)
    exact Metric.mem_ball.mpr (sub_pos.mp ((lt_max_iff.mp p).resolve_left (lt_irrefl _)))
  have bc:IsPreconnected (Metric.ball c R):=(convex_ball c R).isPreconnected
  obtain ⟨D,_,ud,rigid,close⟩:=one_actual_UC_ambient_homeomorphism_fixes_the_entire_marked_solid_without_presuming_its_side
    H (Metric.ball c R) (Metric.ball c r) (Metric.ball_subset_ball Rr.le) Metric.isOpen_ball bc
    ⟨c,Metric.mem_ball_self posR⟩ a ap fix
    (outer_minus_inner_physical_margin_controls_the_input_guard H K hl c R r a ap km Rr.le fix)
    K hl b 1 bl bn sup w (fun _=>min_le_left _ _)
  refine ⟨D,ud,w/2,half_pos wp,?_,fun u=>(close u).trans_lt small⟩
  intro u near z short
  have hh:dist z.1 u≤dist z (u,0):=le_max_left _ _
  have vv:dist z.2 (0:ℝ)≤dist z (u,0):=le_max_right _ _
  have loc:dist z.1 c≤dist z.1 u+dist u c:=dist_triangle _ _ _
  have eq:b z.1=w:=by
    apply min_eq_left
    apply le_trans _ (le_max_right _ _)
    dsimp [R];linarith
  apply rigid z
  · rw [eq]
    simpa only [Real.dist_eq,sub_zero] using vv.trans (short.le.trans (half_le_self wp.le))
  · rwa [eq]
end
end FoldedConvexVertex.RelativeAmbientFlow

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
/-- True spatial Euclidean distances, a single nonzero thickness on
the half-disk, a continuous uniform map on the *entire* ambient ℝ³,
and alignment everywhere on that solid. The input only fixes points
of the original planar disk. It imposes nothing on any normal germ. -/
theorem one_bilipschitz_ambient_realization_fixing_a_flat_sheet_patch_yields_the_genuine_Euclidean_solid_tube
    (H:Space≃ₜSpace)(K:ℝ≥0)(hl:LipschitzWith K H)(c:Plane)(r:ℝ)(rp:0<r)
    (fix:∀u∈Metric.ball c r,H (flat u)=flat u)(ε:ℝ)(ep:0<ε):
    ∃D:C(Space,Space),UniformContinuous D ∧ Function.Bijective D ∧ ∃h:ℝ,0<h ∧
       (∀u:Plane,dist u c<r/2→∀z:Space,dist z (flat u)<h→D z=z) ∧
       ∀u:Plane,dist (D (flat u)) (H (flat u))<ε:=by
  let e:=materialPlaneAndNormal.toContinuousLinearEquiv
  let R:=e.toHomeomorph
  let l:=‖e.toContinuousLinearMap‖₊
  let k:=‖e.symm.toContinuousLinearMap‖₊
  have lr:LipschitzWith l R:=e.toContinuousLinearMap.lipschitz
  have lb:LipschitzWith k R.symm:=e.symm.toContinuousLinearMap.lipschitz
  have ft(u:Plane):R (u,0)=flat u:=rfl
  have back(u:Plane):R.symm (flat u)=(u,0):=by rw [←ft,R.symm_apply_apply]
  let J:=(R.trans H).trans R.symm
  have lj:LipschitzWith (k*(K*l)) J:=by
    change LipschitzWith (k*(K*l)) (R.symm ∘ H ∘ R)
    exact lb.comp (hl.comp lr)
  have fJ(u:Plane)(hu:u∈Metric.ball c r):J (u,0)=(u,0):=by
    change R.symm (H (R (u,0)))=(u,0)
    rw [ft,fix u hu,back]
  have lp:0<(l:ℝ)+1:=by positivity
  have kp:0<(k:ℝ)+1:=by positivity
  let τ:=ε/((l:ℝ)+1)
  have tp:0<τ:=div_pos ep lp
  obtain ⟨T,ut,b,bp,solid,cl⟩:=one_marked_planar_disk_suffices_for_an_arbitrarily_close_globally_injective_solid_tube
    J _ lj c r rp fJ τ tp
  let S:=(R.symm.trans T).trans R
  let D:C(Space,Space):=⟨S,S.continuous⟩
  have ud:UniformContinuous D:=lr.uniformContinuous.comp (ut.comp lb.uniformContinuous)
  refine ⟨D,ud,S.bijective,b/((k:ℝ)+1),div_pos bp kp,?_,?_⟩
  · intro u uu z nz
    have d:=lb.dist_le_mul z (flat u)
    rw [back] at d
    have q:= (lt_div_iff₀ kp).mp nz
    have w:dist (R.symm z) (u,0)<b:=by nlinarith [dist_nonneg (x:=z) (y:=flat u)]
    change R (T (R.symm z))=z
    rw [solid u uu _ w,R.apply_symm_apply]
  · intro u
    have g:=lr.dist_le_mul (T (u,0)) (J (u,0))
    have co:dist (T (u,0)) (J (u,0))<τ:=cl u
    have vv:τ*((l:ℝ)+1)=ε:=div_mul_cancel₀ _ lp.ne'
    change dist (R (T (R.symm (flat u)))) (H (flat u))<ε
    rw [back]
    change dist (R (T (u,0))) (R (R.symm (H (R (u,0)))))≤_ at g
    rw [R.apply_symm_apply,ft] at g
    nlinarith [mul_nonneg l.coe_nonneg (sub_nonneg.mpr co.le)]
end
end FoldedConvexVertex.RelativeAmbientFlow

namespace FoldedConvexVertex.RelativeAmbientFlow
open Set
open scoped NNReal
open OMA.S_mo_395834
noncomputable section
/-- Actual X,d in the genuine 3-space of the registration. The
condition is only on velocities at the *intermediate marked material
positions*, with no smallness requirement on their relative slope.
The whole-space map, its inverse and the optimal spatial-displacement
bound are conclusions, not supplied certificates. -/
theorem an_actual_entire_space_bilipschitz_motion_with_exactly_the_available_marked_displacement_budget
    {I:Type*}(X d:I→Space)(K R:ℝ≥0)(rp:0<R)
    (small:∀i,‖d i‖≤R)
    (coherent:∀j:Fin 3,∀t∈Icc (0:ℝ) 1,∀i l,dist (d i j) (d l j)≤
      K*dist (X i+t • d i) (X l+t • d l)):
    ∃D:Space≃ₜSpace,(∀i,D (X i)=X i+d i) ∧ (∀z,dist (D z) z≤R) ∧
      ∃A:ℝ≥0,LipschitzWith A D ∧ LipschitzWith A D.symm:=by
  let loc(t:unitInterval)(i:I):Space:=X i+(t:ℝ) • d i
  have speed(i:I):LipschitzWith R (fun t:unitInterval=>loc t i):=by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (X i+(x:ℝ) • d i) (X i+(y:ℝ) • d i) ≤ (R:ℝ)*dist (x:ℝ) (y:ℝ)
    rw [dist_add_left,dist_eq_norm,←sub_smul,norm_smul,Real.norm_eq_abs,Real.dist_eq]
    exact (mul_le_mul_of_nonneg_left (small i) (abs_nonneg _)).trans_eq (mul_comm _ _)
  have coord(i:I)(j:Fin 3):|d i j|≤R:=by
    simpa only [←Real.norm_eq_abs] using ((PiLp.norm_apply_le (d i) j).trans (small i))
  obtain ⟨A,L,hl,bd,hit⟩:=one_bounded_true_space_velocity_for_all_marked_chords_without_any_loss_of_radius
    loc d K R R rp (fun j t i l=>coherent j t t.property i l) speed small coord
  obtain ⟨n,hn⟩:=exists_nat_gt (2*(L:ℝ)+1)
  have nr:0<(n:ℝ):=by linarith [L.coe_nonneg]
  have np:0<n:=by exact_mod_cast nr
  let q(k:ℕ):unitInterval:=⟨((min k n:ℕ):ℝ)/(n:ℝ),div_nonneg (by positivity) nr.le,
    (div_le_one nr).mpr (by exact_mod_cast min_le_right k n)⟩
  let V(k:ℕ)(z:Space):Space:=if k<n then ((1:ℝ)/n) • A (q k,z) else 0
  let p(k:ℕ)(i:I):Space:=loc (q k) i
  have scale:((1:ℝ)/n)*(L:ℝ)≤1/2:=by
    rw [one_div,inv_mul_eq_div,div_le_iff₀ nr];linarith
  have vp(k:ℕ):LipschitzWith (1/2:ℝ≥0) (V k):=by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    by_cases hk:k<n
    · simp only [V,if_pos hk,dist_smul₀,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr nr)]
      have hh:=hl.dist_le_mul (q k,x) (q k,y)
      simp only [Prod.dist_eq,dist_self,max_eq_right dist_nonneg] at hh
      calc
        _≤(1/(n:ℝ))*((L:ℝ)*dist x y):=mul_le_mul_of_nonneg_left hh (one_div_nonneg.mpr nr.le)
        _≤(1/2:ℝ)*dist x y:=by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right scale dist_nonneg
        _ = _:=by norm_num
    · simp [V,hk]
  have vb(k:ℕ)(z:Space):‖V k z‖≤(R:ℝ)/n:=by
    by_cases hk:k<n
    · simp only [V,if_pos hk,norm_smul,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr nr)]
      calc
        _≤(1/(n:ℝ))*(R:ℝ):=mul_le_mul_of_nonneg_left (bd _) (one_div_nonneg.mpr nr.le)
        _=_:=by ring
    · simp [V,hk,div_nonneg R.coe_nonneg nr.le]
  have advance(k:ℕ)(i:I):p k i+V k (p k i)=p (k+1) i:=by
    by_cases hk:k<n
    · have hq:(q k:ℝ)=k/(n:ℝ):=by simp [q,min_eq_left hk.le]
      have hnext:(q (k+1):ℝ)=((k:ℝ)+1)/n:=by simp [q,min_eq_left (Nat.succ_le_of_lt hk)]
      have actual:A (q k,p k i)=d i:=hit _ _
      simp only [V,if_pos hk,actual]
      simp only [p,loc,hq,hnext,add_assoc,←add_smul]
      rw [add_div]
    · have kn:n≤k:=le_of_not_gt hk
      have sn:n≤k+1:=kn.trans (Nat.le_succ k)
      have e:q k=q (k+1):=by
        apply Subtype.ext
        change ((min k n:ℕ):ℝ)/(n:ℝ)=((min (k+1) n:ℕ):ℝ)/(n:ℝ)
        rw [min_eq_right kn,min_eq_right sn]
      simp only [V,if_neg hk,add_zero,p,e]
  obtain ⟨D,tr,move,ld,back⟩:=join_genuine_ambient_corrections_without_multiplying_their_uniform_motion_budgets
    p ((R:ℝ)/n) V vp vb advance n
  refine ⟨D,?_,?_,2^n,ld,back⟩
  · intro i
    simpa [p,loc,q,nr.ne'] using tr i
  · intro z
    simpa [mul_div_cancel₀ _ nr.ne'] using (move z).trans_eq (show (n:ℝ)*((R:ℝ)/n)=R by field_simp)
end
end FoldedConvexVertex.RelativeAmbientFlow

namespace FoldedConvexVertex.RelativeAmbientFlow
open Set Filter Topology
open OMA.S_mo_395834
open scoped NNReal
noncomputable section
theorem any_ambient_homeomorphism_fixing_an_actual_flat_mark_has_a_global_true_solid_tube_with_small_flat_stock_error
    (H:Space≃ₜSpace)(c:Plane)(r:ℝ)(rp:0<r)
    (fix:∀u∈Metric.ball c r,H (flat u)=flat u)(ε:ℝ)(ep:0<ε):
    ∃D:Space≃ₜSpace,∃h:ℝ,0<h ∧
       (∀u:Plane,dist u c<r/2→∀z:Space,dist z (flat u)<h→D z=z) ∧
       ∀u:Plane,dist (D (flat u)) (H (flat u))<ε:=by
  let e:=materialPlaneAndNormal.toContinuousLinearEquiv
  let R:=e.toHomeomorph
  let l:=‖e.toContinuousLinearMap‖₊
  let k:=‖e.symm.toContinuousLinearMap‖₊
  have lr:LipschitzWith l R:=e.toContinuousLinearMap.lipschitz
  have lb:LipschitzWith k R.symm:=e.symm.toContinuousLinearMap.lipschitz
  have ft(u:Plane):R (u,0)=flat u:=rfl
  have back(u:Plane):R.symm (flat u)=(u,0):=by rw [←ft,R.symm_apply_apply]
  let J:=(R.trans H).trans R.symm
  have fJ(u:Plane)(hu:u∈Metric.ball c r):J (u,0)=(u,0):=by
    change R.symm (H (R (u,0)))=(u,0)
    rw [ft,fix u hu,back]
  have lp:0<(l:ℝ)+1:=by positivity
  have kp:0<(k:ℝ)+1:=by positivity
  let τ:=ε/((l:ℝ)+1)
  have tp:0<τ:=div_pos ep lp
  obtain ⟨T,b,bp,solid,cl⟩:=any_continuous_ambient_homeomorphism_fixing_a_flat_disk_has_a_globally_injective_exact_solidification
    J c r rp fJ τ tp
  let S:=(R.symm.trans T).trans R
  refine ⟨S,b/((k:ℝ)+1),div_pos bp kp,?_,?_⟩
  · intro u uu z nz
    have d:=lb.dist_le_mul z (flat u)
    rw [back] at d
    have q:= (lt_div_iff₀ kp).mp nz
    have w:dist (R.symm z) (u,0)<b:=by nlinarith [dist_nonneg (x:=z) (y:=flat u)]
    change R (T (R.symm z))=z
    rw [solid u uu _ w,R.apply_symm_apply]
  · intro u
    have g:=lr.dist_le_mul (T (u,0)) (J (u,0))
    have co:dist (T (u,0)) (J (u,0))<τ:=cl u
    have vv:τ*((l:ℝ)+1)=ε:=div_mul_cancel₀ _ lp.ne'
    change dist (R (T (R.symm (flat u)))) (H (flat u))<ε
    rw [back]
    change dist (R (T (u,0))) (R (R.symm (H (R (u,0)))))≤_ at g
    rw [R.apply_symm_apply,ft] at g
    nlinarith [mul_nonneg l.coe_nonneg (sub_nonneg.mpr co.le)]
theorem the_original_compact_stock_automatically_converts_any_solid_tube_drawing_to_a_uniform_one
    (P:Blank)(c:P.region)(r h:ℝ)(hp:0<h)(Q:Space≃ᵢSpace)(S:Space≃ₜSpace)
    (solid:∀p:P.region,dist p.val c.val<r/2→∀z:Space,dist z (flat p.val)<h→S z=Q z):
    ∃D:C(Space,Space),UniformContinuous D ∧ InjOn D {y:Space|∃p:P.region,dist y (flat p.val)<h} ∧
       (∀p:P.region,dist p.val c.val<r/2→∀z:Space,dist z (flat p.val)<h→D z=Q z) ∧
       ∀p:P.region,D (flat p.val)=S (flat p.val):=by
  letI:CompactSpace P.region:=P.disk.some.symm.compactSpace
  have cf:Continuous (fun u:Plane=>flat u):=by
    let e:=materialPlaneAndNormal.toContinuousLinearEquiv
    exact e.continuous.comp (continuous_id.prodMk continuous_const)
  have cp:Continuous (fun p:P.region=>flat p.val):=cf.comp (continuous_subtype_val : Continuous (fun p:P.region=>p.val))
  obtain ⟨M,cap⟩:=(isCompact_range cp).isBounded.subset_ball (0:Space)
  have size(p:P.region):‖flat p.val‖<M:=by
    simpa only [Metric.mem_ball,dist_zero_right] using cap (Set.mem_range_self p)
  let R:=max 1 (M+h+1)
  have rp:0<R:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨D,ud,eq,one⟩:=arbitrary_continuous_spatial_drawing_has_a_uniformly_continuous_extension_unchanged_on_a_whole_given_ball
    S S.continuous R rp
  have big(z:Space)(p:P.region)(hz:dist z (flat p.val)<h):‖z‖≤R:=by
    have d:=dist_triangle z (flat p.val) 0
    simp only [dist_zero_right] at d
    exact (by linarith [size p]:‖z‖≤M+h+1).trans (le_max_right _ _)
  refine ⟨D,ud,(one S.injective).mono ?_,?_,?_⟩
  · intro z hz;rcases hz with ⟨p,hp⟩;simpa only [Metric.mem_closedBall,dist_zero_right] using big z p hp
  · intro p near z hz;rw [eq z (big z p hz)];exact solid p near z hz
  · intro p;apply eq _ (big _ p (by simpa using hp))

end
end FoldedConvexVertex.RelativeAmbientFlow

namespace FoldedConvexVertex.RelativeAmbientFlow
open Set Filter Topology OMA.S_mo_395834
open scoped NNReal
noncomputable section
theorem any_two_strictly_nested_material_disks_admit_rigid_thickening_without_derivative_bounds
    {A:Type*}[NormedAddCommGroup A][NormedSpace ℝ A][ProperSpace A](H:(A×ℝ)≃ₜ(A×ℝ))
    (c:A)(s r:ℝ)(sp:0<s)(sr:s<r)
    (fix:∀u∈Metric.ball c r,H (u,0)=(u,0))(ε:ℝ)(ep:0<ε):
    ∃D:(A×ℝ)≃ₜ(A×ℝ),∃h:ℝ,0<h ∧
       (∀u:A,dist u c<s→∀z:A×ℝ,dist z (u,0)<h→D z=z) ∧
       ∀u:A,dist (D (u,0)) (H (u,0))<ε:=by
  let R:=(s+r)/2
  have posR:0<R:=by dsimp [R];linarith
  have Rr:R<r:=by dsimp [R];linarith
  obtain ⟨a,ap,guard⟩:=compact_inner_disk_gives_a_uniform_two_sided_guard_under_bare_continuity H c R r Rr fix
  let w:=min ((r-s)/8) (ε/2)
  have wp:0<w:=lt_min (by linarith) (half_pos ep)
  have wr:w≤(r-s)/8:=min_le_left _ _
  have small:w<ε:=(min_le_right _ _).trans_lt (half_lt_self ep)
  let b(u:A):ℝ:=min w (max 0 (R-dist u c))
  have bl:LipschitzWith 1 b:=by
    have dd:LipschitzWith 1 (fun u:A=>dist u c):=by
      apply LipschitzWith.of_dist_le_mul
      intro u v
      simpa only [NNReal.coe_one,one_mul,Real.dist_eq] using abs_dist_sub_le u v c
    have ee:LipschitzWith 1 (fun u:A=>R-dist u c):=by
      apply LipschitzWith.of_dist_le_mul
      intro u v
      have hh:=dd.dist_le_mul u v
      simp only [Real.dist_eq] at hh ⊢
      rw [show R-dist u c-(R-dist v c)= -(dist u c-dist v c) by ring,abs_neg]
      exact hh
    have changeb:b=(fun u:A=>min (max (R-dist u c) 0) w):=by
      funext u;change min w (max 0 (R-dist u c))=min (max (R-dist u c) 0) w
      rw [min_comm w,max_comm (0:ℝ)]
    rw [changeb];exact (ee.max_const 0).min_const w
  have bn(u:A):0≤b u:=le_min wp.le (le_max_left _ _)
  have sup(u:A)(bu:0<b u):u∈Metric.ball c R:=by
    have p:0 < max 0 (R-dist u c):=bu.trans_le (min_le_right _ _)
    exact Metric.mem_ball.mpr (sub_pos.mp ((lt_max_iff.mp p).resolve_left (lt_irrefl _)))
  have bc:IsPreconnected (Metric.ball c R):=(convex_ball c R).isPreconnected
  obtain ⟨J,same,side⟩:=a_topological_side_choice_only_by_reflecting_the_source_and_preserving_every_flat_point
    H (Metric.ball c R) (Metric.ball c r) (Metric.ball_subset_ball Rr.le) Metric.isOpen_ball bc
    ⟨c,Metric.mem_ball_self posR⟩ a ap fix guard
  have mark(y:A×ℝ)(hy:y∈thick b):J y=y:=by
    rcases y with ⟨u,z⟩
    obtain ⟨zero,pos⟩:=hy
    change z=0 at zero
    subst z
    exact (same u).trans (fix u ((Metric.ball_subset_ball Rr.le) (sup u pos)))
  obtain ⟨D,_,rigid,close⟩:=entire_marked_collar_costs_just_its_own_width_on_flat_material
    b bn bl.continuous J mark (fun u pos=>side u (sup u pos)) w (fun _=>min_le_left _ _)
  refine ⟨D,w/2,half_pos wp,?_,?_⟩
  swap
  · intro u;rw [←same u];exact (close u).trans_lt small
  intro u near z short
  have hh:dist z.1 u≤dist z (u,0):=le_max_left _ _
  have vv:dist z.2 (0:ℝ)≤dist z (u,0):=le_max_right _ _
  have loc:dist z.1 c≤dist z.1 u+dist u c:=dist_triangle _ _ _
  have eq:b z.1=w:=by
    apply min_eq_left
    apply le_trans _ (le_max_right _ _)
    dsimp [R];linarith
  apply rigid z
  · rw [eq]
    simpa only [Real.dist_eq,sub_zero] using vv.trans (short.le.trans (half_le_self wp.le))
  · rwa [eq]

theorem the_actual_original_stock_admits_a_true_uniform_collar_on_every_smaller_material_disk
    (H:Space≃ₜSpace)(c:Plane)(s r:ℝ)(sp:0<s)(sr:s<r)
    (fix:∀u∈Metric.ball c r,H (flat u)=flat u)(ε:ℝ)(ep:0<ε):
    ∃D:Space≃ₜSpace,∃h:ℝ,0<h ∧
       (∀u:Plane,dist u c<s→∀z:Space,dist z (flat u)<h→D z=z) ∧
       ∀u:Plane,dist (D (flat u)) (H (flat u))<ε:=by
  let e:=materialPlaneAndNormal.toContinuousLinearEquiv
  let R:=e.toHomeomorph
  let l:=‖e.toContinuousLinearMap‖₊
  let k:=‖e.symm.toContinuousLinearMap‖₊
  have lr:LipschitzWith l R:=e.toContinuousLinearMap.lipschitz
  have lb:LipschitzWith k R.symm:=e.symm.toContinuousLinearMap.lipschitz
  have ft(u:Plane):R (u,0)=flat u:=rfl
  have back(u:Plane):R.symm (flat u)=(u,0):=by rw [←ft,R.symm_apply_apply]
  let J:=(R.trans H).trans R.symm
  have fJ(u:Plane)(hu:u∈Metric.ball c r):J (u,0)=(u,0):=by
    change R.symm (H (R (u,0)))=(u,0)
    rw [ft,fix u hu,back]
  have lp:0<(l:ℝ)+1:=by positivity
  have kp:0<(k:ℝ)+1:=by positivity
  let τ:=ε/((l:ℝ)+1)
  have tp:0<τ:=div_pos ep lp
  obtain ⟨T,b,bp,solid,cl⟩:=any_two_strictly_nested_material_disks_admit_rigid_thickening_without_derivative_bounds
    J c s r sp sr fJ τ tp
  let S:=(R.symm.trans T).trans R
  refine ⟨S,b/((k:ℝ)+1),div_pos bp kp,?_,?_⟩
  · intro u uu z nz
    have d:=lb.dist_le_mul z (flat u)
    rw [back] at d
    have q:= (lt_div_iff₀ kp).mp nz
    have w:dist (R.symm z) (u,0)<b:=by nlinarith [dist_nonneg (x:=z) (y:=flat u)]
    change R (T (R.symm z))=z
    rw [solid u uu _ w,R.apply_symm_apply]
  · intro u
    have g:=lr.dist_le_mul (T (u,0)) (J (u,0))
    have co:dist (T (u,0)) (J (u,0))<τ:=cl u
    have vv:τ*((l:ℝ)+1)=ε:=div_mul_cancel₀ _ lp.ne'
    change dist (R (T (R.symm (flat u)))) (H (flat u))<ε
    rw [back]
    change dist (R (T (u,0))) (R (R.symm (H (R (u,0)))))≤_ at g
    rw [R.apply_symm_apply,ft] at g
    nlinarith [mul_nonneg l.coe_nonneg (sub_nonneg.mpr co.le)]

end
end FoldedConvexVertex.RelativeAmbientFlow

open OMA.S_mo_395834 Set Topology
open FoldedConvexVertex.RelativeAmbientFlow

theorem OMA.solution : OMA.R_mo_395834_R1_H3_R1_H2_R1.H1 := by
  intro P c s r sp sr H fix ε ep
  obtain ⟨S,h,hp,solid,cl⟩ :=
    the_actual_original_stock_admits_a_true_uniform_collar_on_every_smaller_material_disk H c.val s r sp sr fix ε ep
  let Q : Space ≃ᵢ Space := IsometryEquiv.refl Space
  have eqs (p : P.region) (near : dist p.val c.val < (2*s)/2) (z : Space)
      (hz : dist z (flat p.val) < h) : S z = Q z := by
    exact solid p.val (by linarith) z hz
  obtain ⟨D,uc,inj,eq,same⟩ :=
    the_original_compact_stock_automatically_converts_any_solid_tube_drawing_to_a_uniform_one
      P c (2*s) h hp Q S eqs
  refine ⟨D,uc,⟨h,hp,inj,?_⟩,?_⟩
  · intro p near z hz
    exact eq p (by linarith) z hz
  · intro p
    rw [same]
    exact cl p.val
