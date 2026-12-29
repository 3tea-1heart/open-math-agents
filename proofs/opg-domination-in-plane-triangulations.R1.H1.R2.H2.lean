import OMAReductions.R_opg_domination_in_plane_triangulations_R1_H1_R2
-- Credit: @Zac0dev

/- The polygonal approximation and disk crossing lemmas are adapted from
   https://github.com/openai/math/tree/main/lean/OAI/Combinatorics/PlanarL1
   under Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
   The development below combines selected lemmas in one namespace and
   uses the edge set representation of a drawing. -/
namespace PlaneDrawing
open Set Metric

/- Trim each edge at its last exit from a small vertex disk. Join the
   trimmed endpoints inside disjoint open neighborhoods, and use radial
   segments inside the disks. A shortest segment chain has no loops. -/
structure Drawing {V : Type} (G : SimpleGraph V) where
  point : V → ℂ
  point_injective : Function.Injective point
  edge : ∀ u v, G.Adj u v → Path (point u) (point v)
  edge_injective : ∀ u v h, Function.Injective (edge u v h)
  interior_avoid : ∀ u v h (t : unitInterval) w,
    0<(t:ℝ) → (t:ℝ)<1 → edge u v h t ≠ point w
  interior_disjoint : ∀ u v h x y k (s t : unitInterval),
    0<(s:ℝ) → (s:ℝ)<1 → 0<(t:ℝ) → (t:ℝ)<1 →
    edge u v h s=edge x y k t → (u=x ∧ v=y) ∨ (u=y ∧ v=x)
namespace Drawing
variable {V : Type} {G : SimpleGraph V} (D : Drawing G)

lemma point_on_edge_iff (u v : V) (h : G.Adj u v) (w : V) (t : unitInterval) :
    D.edge u v h t=D.point w ↔ (t=0 ∧ w=u) ∨ (t=1 ∧ w=v) := by
  constructor
  · intro he
    by_cases h0 : t=0
    · left
      refine ⟨h0,?_⟩
      rw [h0,Path.source] at he
      exact (D.point_injective he).symm
    by_cases h1 : t=1
    · right
      refine ⟨h1,?_⟩
      rw [h1,Path.target] at he
      exact (D.point_injective he).symm
    exact False.elim (D.interior_avoid u v h t w
      (lt_of_le_of_ne t.2.1 (by intro he; exact h0 (Subtype.ext he.symm)))
      (lt_of_le_of_ne t.2.2 (by intro he; exact h1 (Subtype.ext he))) he)
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> simp

def excludedTimes (w : V) (d : G.Dart) : Set unitInterval :=
  {t | (w≠d.fst ∨ (1/3:ℝ)≤(t:ℝ)) ∧ (w≠d.snd ∨ (t:ℝ)≤(2/3:ℝ))}

lemma excludedTimes_closed (w : V) (d : G.Dart) : IsClosed (excludedTimes w d) := by
  have hu : IsClosed {t : unitInterval | w≠d.fst} := by
    by_cases h : w≠d.fst <;> simp [h]
  have hv : IsClosed {t : unitInterval | w≠d.snd} := by
    by_cases h : w≠d.snd <;> simp [h]
  exact (hu.union (isClosed_le continuous_const continuous_subtype_val)).inter
    (hv.union (isClosed_le continuous_subtype_val continuous_const))

lemma excludedTimes_avoid (w : V) (d : G.Dart) :
    D.point w ∉ D.edge d.fst d.snd d.adj '' excludedTimes w d := by
  rintro ⟨t,ht,he⟩
  rcases (D.point_on_edge_iff _ _ _ _ t).mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rcases ht.1 with h | h
    · exact h rfl
    · norm_num at h
  · rcases ht.2 with h | h
    · exact h rfl
    · norm_num at h

variable [Fintype V]

def forbidden (w : V) : Set ℂ :=
  (⋃ v : {v : V // v≠w}, {D.point v.val}) ∪
    ⋃ d : G.Dart, D.edge d.fst d.snd d.adj '' excludedTimes w d

lemma forbidden_compact (w : V) : IsCompact (D.forbidden w) := by
  classical
  apply IsCompact.union
  · exact isCompact_iUnion (fun _ => isCompact_singleton)
  · exact isCompact_iUnion (fun d =>
      (excludedTimes_closed w d).isCompact.image (D.edge _ _ _).continuous)

omit [Fintype V] in
lemma forbidden_avoid (w : V) : D.point w ∉ D.forbidden w := by
  rintro (h | h)
  · obtain ⟨⟨v,hv⟩,he⟩ := mem_iUnion.mp h
    exact hv (D.point_injective (mem_singleton_iff.mp he).symm)
  · obtain ⟨d,hd⟩ := mem_iUnion.mp h
    exact D.excludedTimes_avoid w d hd

lemma vertex_disk (w : V) :
    ∃ r>0, ∀ z ∈ D.forbidden w, r<dist (D.point w) z := by
  have hopen := (D.forbidden_compact w).isClosed.isOpen_compl
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hopen (D.point w) (D.forbidden_avoid w)
  refine ⟨r/2,half_pos hr,fun z hz => ?_⟩
  have hnot : ¬dist z (D.point w)<r := fun h => hball h hz
  rw [dist_comm] at hnot
  linarith

lemma uniform_vertex_disks :
    ∃ r>0, ∀ w z, z ∈ D.forbidden w → 5*r<dist (D.point w) z := by
  classical
  cases isEmpty_or_nonempty V with
  | inl h => exact ⟨1,by norm_num,fun w => isEmptyElim w⟩
  | inr h =>
    choose e he hs using D.vertex_disk
    let R := Finset.univ.inf' (Finset.univ_nonempty : (Finset.univ : Finset V).Nonempty) e
    have hR : 0<R := (Finset.lt_inf'_iff _).mpr (fun w _ => he w)
    refine ⟨R/10,by positivity,fun w z hz => ?_⟩
    have hRw : R≤e w := Finset.inf'_le e (Finset.mem_univ w)
    have hz' := hs w z hz
    linarith

end Drawing

lemma path_lastExit {X : Type*} [MetricSpace X] {x y : X} (p : Path x y)
    {b r : ℝ} (hb : 0<b) (hr : 0<r)
    (hout : r<dist (p.extend b) x) :
    ∃ a : ℝ, 0<a ∧ a<b ∧ dist (p.extend a) x=r ∧
      ∀ t, a<t → t≤b → r<dist (p.extend t) x := by
  let S := Set.Icc 0 b ∩ {t : ℝ | dist (p.extend t) x≤r}
  have hS : IsCompact S := isCompact_Icc.inter_right
    (isClosed_le (p.continuous_extend.dist continuous_const) continuous_const)
  have h0 : (0:ℝ) ∈ S := by simp only [S,mem_inter_iff,mem_Icc,mem_ofPred_eq,
    Path.extend_zero,dist_self]; exact ⟨⟨le_rfl,hb.le⟩,hr.le⟩
  obtain ⟨a,ha,hamax⟩ := hS.exists_isGreatest ⟨0,h0⟩
  have hab : a<b := lt_of_le_of_ne ha.1.2 (by intro he; exact (not_le_of_gt hout) (he ▸ ha.2))
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hab.le
    (p.continuous_extend.dist continuous_const).continuousOn (⟨ha.2,hout.le⟩ :
      r ∈ Set.Icc (dist (p.extend a) x) (dist (p.extend b) x))
  have hta : t≤a := hamax ⟨⟨ha.1.1.trans ht.1,ht.2⟩,he.le⟩
  have har : dist (p.extend a) x=r := (le_antisymm hta ht.1) ▸ he
  have ha0 : 0<a := lt_of_le_of_ne ha.1.1 (by
    intro he
    rw [← he,Path.extend_zero,dist_self] at har
    exact hr.ne' har.symm)
  refine ⟨a,ha0,hab,har,fun t hat htb => ?_⟩
  by_contra! h
  exact (not_le_of_gt hat) (hamax ⟨⟨ha0.le.trans hat.le,htb⟩,h⟩)

lemma path_trimStart {X : Type*} [MetricSpace X] {x y : X} (p : Path x y)
    {b : unitInterval} {r : ℝ} (hb : 0<(b:ℝ)) (hr : 0<r)
    (hout : ∀ t : unitInterval, b≤t → r<dist (p t) x) :
    ∃ a : unitInterval, 0<(a:ℝ) ∧ a<b ∧ dist (p a) x=r ∧
      ∀ t : unitInterval, a<t → r<dist (p t) x := by
  have hb' : r<dist (p.extend b) x := by
    rw [p.extend_apply b.property]
    exact hout b le_rfl
  obtain ⟨a,ha0,hab,he,ht⟩ := path_lastExit p hb hr hb'
  let a' : unitInterval := ⟨a,ha0.le,hab.le.trans b.2.2⟩
  refine ⟨a',ha0,hab,?_,fun t hat => ?_⟩
  · change dist (p.extend (a':ℝ)) x=r at he
    rw [p.extend_apply a'.property] at he
    exact he
  · by_cases htb : t≤b
    · have ht' := ht t hat htb
      simpa only [p.extend_apply t.property] using ht'
    · exact hout t (le_of_not_ge htb)

namespace Drawing
variable {V : Type} {G : SimpleGraph V} (D : Drawing G)

lemma edge_mem_forbidden (w : V) (d : G.Dart) (t : unitInterval)
    (h : t ∈ excludedTimes w d) :
    D.edge d.fst d.snd d.adj t ∈ D.forbidden w :=
  Or.inr (mem_iUnion.mpr ⟨d,⟨t,h,rfl⟩⟩)

lemma point_mem_forbidden (w v : V) (h : v≠w) : D.point v ∈ D.forbidden w :=
  Or.inl (mem_iUnion.mpr ⟨⟨v,h⟩,rfl⟩)

structure EdgeTrim (r : ℝ) (d : G.Dart) where
  first : unitInterval
  last : unitInterval
  first_pos : 0<(first:ℝ)
  first_lt : (first:ℝ)<1/3
  last_gt : (2/3:ℝ)<(last:ℝ)
  last_lt_one : (last:ℝ)<1
  first_sphere : dist (D.edge d.fst d.snd d.adj first) (D.point d.fst)=r
  last_sphere : dist (D.edge d.fst d.snd d.adj last) (D.point d.snd)=r
  after_first : ∀ t : unitInterval, first<t →
    r<dist (D.edge d.fst d.snd d.adj t) (D.point d.fst)
  before_last : ∀ t : unitInterval, t<last →
    r<dist (D.edge d.fst d.snd d.adj t) (D.point d.snd)

lemma edgeTrim_nonempty {r : ℝ} (hr : 0<r)
    (hsep : ∀ w z, z ∈ D.forbidden w → 5*r<dist (D.point w) z) (d : G.Dart) :
    Nonempty (D.EdgeTrim r d) := by
  let p := D.edge d.fst d.snd d.adj
  let b : unitInterval := ⟨1/3,by norm_num,by norm_num⟩
  have hleft : ∀ t : unitInterval, b≤t → r<dist (p t) (D.point d.fst) := by
    intro t ht
    have hfor := D.edge_mem_forbidden d.fst d t
      ⟨Or.inr ht,Or.inl d.fst_ne_snd⟩
    have hh := hsep d.fst (p t) hfor
    rw [dist_comm] at hh
    linarith
  have hright : ∀ t : unitInterval, b≤t → r<dist (p.symm t) (D.point d.snd) := by
    intro t ht
    let t' : unitInterval := ⟨1-(t:ℝ),by linarith [t.2.2],by linarith [t.2.1]⟩
    have he : p.symm t=p t' := rfl
    have hfor := D.edge_mem_forbidden d.snd d t'
      ⟨Or.inl d.snd_ne_fst,Or.inr (by dsimp [t']; change (1/3:ℝ)≤(t:ℝ) at ht; linarith)⟩
    have hh := hsep d.snd (p t') hfor
    rw [dist_comm,← he] at hh
    linarith
  obtain ⟨a,ha0,hab,ha,haafter⟩ := path_trimStart p (by norm_num : 0<(b:ℝ)) hr hleft
  obtain ⟨z,hz0,hzb,hz,hzafter⟩ := path_trimStart p.symm (by norm_num : 0<(b:ℝ)) hr hright
  let last : unitInterval := ⟨1-(z:ℝ),by linarith [z.2.2],by linarith [z.2.1]⟩
  refine ⟨⟨a,last,ha0,hab,?_,?_,ha,?_,haafter,?_⟩⟩
  · change (1/3:ℝ)>(z:ℝ) at hzb
    change (2/3:ℝ)<1-(z:ℝ)
    linarith
  · change 1-(z:ℝ)<1
    linarith
  · exact hz
  · intro t ht
    let t' : unitInterval := ⟨1-(t:ℝ),by linarith [t.2.2],by linarith [t.2.1]⟩
    have ht' : z<t' := by
      change (t:ℝ)<1-(z:ℝ) at ht
      change (z:ℝ)<1-(t:ℝ)
      linarith
    have he : p.symm t'=p t := by
      change p ⟨1-(1-(t:ℝ)),_⟩=p t
      congr 1
      apply Subtype.ext
      dsimp
      ring
    simpa only [he] using hzafter t' ht'

namespace EdgeTrim
variable {D} {r : ℝ} {d : G.Dart} (T : D.EdgeTrim r d)

lemma first_lt_last : T.first<T.last := by
  have h := T.first_lt
  have h' := T.last_gt
  change (T.first:ℝ)<(T.last:ℝ)
  linarith

lemma middle_outside (hr : 0<r)
    (hsep : ∀ w z, z ∈ D.forbidden w → 5*r<dist (D.point w) z)
    (w : V) (t : unitInterval) (hft : T.first≤t) (htl : t≤T.last) :
    r≤dist (D.edge d.fst d.snd d.adj t) (D.point w) := by
  by_cases hw : w=d.fst
  · subst w
    rcases eq_or_lt_of_le hft with h | h
    · rw [← h,T.first_sphere]
    · exact (T.after_first t h).le
  by_cases hw' : w=d.snd
  · subst w
    rcases eq_or_lt_of_le htl with h | h
    · rw [h,T.last_sphere]
    · exact (T.before_last t h).le
  have hh := hsep w _ (D.edge_mem_forbidden w d t ⟨Or.inl hw,Or.inl hw'⟩)
  rw [dist_comm] at hh
  linarith

end EdgeTrim
end Drawing

end PlaneDrawing

namespace PlaneDrawing
open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def PolygonallyJoined (S : Set E) (x y : E) : Prop :=
  Relation.ReflTransGen (fun a b => segment ℝ a b ⊆ S) x y

lemma polygonallyJoined_of_path {S : Set E} (hS : IsOpen S) {x y : E}
    (p : Path x y) (hp : Set.range p ⊆ S) : PolygonallyJoined S x y := by
  classical
  let A := {z | z ∈ S ∧ PolygonallyJoined S x z}
  let B := S \ A
  have hA : IsOpen A := by
    apply Metric.isOpen_iff.mpr
    intro z hz
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hS z hz.1
    refine ⟨r,hr,fun w hw => ⟨hball hw,?_⟩⟩
    exact hz.2.tail ((convex_ball z r).segment_subset (by simpa using hr) hw |>.trans hball)
  have hB : IsOpen B := by
    apply Metric.isOpen_iff.mpr
    intro z hz
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hS z hz.1
    refine ⟨r,hr,fun w hw => ⟨hball hw,fun hwA => hz.2 ⟨hz.1,?_⟩⟩⟩
    exact hwA.2.tail ((convex_ball z r).segment_subset hw (by simpa using hr) |>.trans hball)
  have hd : Disjoint A B := Set.disjoint_left.mpr (fun z ha hb => hb.2 ha)
  have hu : Set.range p ⊆ A ∪ B := by
    intro z hz
    by_cases ha : z ∈ A
    · exact Or.inl ha
    · exact Or.inr ⟨hp hz,ha⟩
  have hne : (Set.range p ∩ A).Nonempty :=
    ⟨x,⟨0,p.source⟩,hp ⟨0,p.source⟩,Relation.ReflTransGen.refl⟩
  have hall := IsPreconnected.subset_left_of_subset_union hA hB hd hu hne
    (isPreconnected_range p.continuous)
  exact (hall ⟨1,p.target⟩).2

lemma finite_disjoint_open_neighborhoods {ι X : Type*} [Fintype ι] [MetricSpace X]
    (K F : ι → Set X) (hK : ∀ i, IsCompact (K i)) (hF : ∀ i, IsClosed (F i))
    (hKF : ∀ i, Disjoint (K i) (F i)) (hKK : Pairwise (fun i j => Disjoint (K i) (K j))) :
    ∃ U : ι → Set X, (∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ Disjoint (U i) (F i)) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) := by
  classical
  let O (i : ι) := F i ∪ ⋃ j : {j : ι // j≠i}, K j.val
  have hO (i : ι) : IsClosed (O i) :=
    (hF i).union (isClosed_iUnion_of_finite (fun j => (hK j).isClosed))
  have hKO (i : ι) : Disjoint (K i) (O i) := by
    apply Disjoint.union_right (hKF i)
    refine Set.disjoint_iUnion_right.mpr (fun j => ?_)
    exact hKK j.property.symm
  choose r hr hd using fun i => (hKO i).exists_thickenings (hK i) (hO i)
  refine ⟨fun i => Metric.thickening (r i) (K i),?_,?_⟩
  · intro i
    refine ⟨Metric.isOpen_thickening,Metric.self_subset_thickening (hr i) _,?_⟩
    exact (hd i).mono_right ((show F i ⊆ O i from Set.subset_union_left).trans
      (Metric.self_subset_thickening (hr i) _))
  · intro i j hij
    have hji : K j ⊆ O i := fun x hx => Or.inr (mem_iUnion.mpr ⟨⟨j,hij.symm⟩,hx⟩)
    have hij' : K i ⊆ O j := fun x hx => Or.inr (mem_iUnion.mpr ⟨⟨i,hij⟩,hx⟩)
    rcases le_total (r j) (r i) with h | h
    · exact (hd i).mono_right ((Metric.thickening_mono h _).trans
        (Metric.thickening_subset_of_subset _ hji))
    · exact ((hd j).mono_right ((Metric.thickening_mono h _).trans
        (Metric.thickening_subset_of_subset _ hij'))).symm

end PlaneDrawing

namespace PlaneDrawing
open Set Metric

lemma radial_segment_boundary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y z : E} {r : ℝ} (hr : 0<r) (hy : dist y x=r)
    (hz : z ∈ segment ℝ x y) (hlo : r≤dist z x) : z=y := by
  rw [segment_eq_image' ℝ x y] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  have he : dist (x+t•(y-x)) x=t*r := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    rw [← dist_eq_norm,hy]
  have ht1 : t=1 := le_antisymm ht.2 ((le_mul_iff_one_le_left hr).mp (by simpa [he] using hlo))
  simp [ht1]

lemma compact_segment_complex (x y : ℂ) : IsCompact (segment ℝ x y) := by
  rw [segment_eq_image' ℝ x y]
  exact isCompact_Icc.image (by fun_prop)

lemma radial_heads_intersect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y w z : E} {r : ℝ} (hr : 0<r) (hy : dist y x=r) (hw : dist w x=r)
    (hne : y≠w) (hz : z ∈ segment ℝ x y) (hz' : z ∈ segment ℝ x w) : z=x := by
  rw [segment_eq_image' ℝ x y] at hz
  rw [segment_eq_image' ℝ x w] at hz'
  obtain ⟨t,ht,rfl⟩ := hz
  obtain ⟨s,hs,he⟩ := hz'
  have hn := congrArg (fun q => dist q x) he
  simp only [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg ht.1,abs_of_nonneg hs.1] at hn
  rw [← dist_eq_norm,← dist_eq_norm,hw,hy] at hn
  have hst : s=t := (mul_right_cancel₀ hr.ne' hn)
  subst s
  by_cases ht0 : t=0
  · simp [ht0]
  · have hvec := add_left_cancel he
    have hew := (smul_right_injective E ht0) hvec
    exact False.elim (hne (sub_left_inj.mp hew).symm)

def ForwardDart {V : Type} [LinearOrder V] (G : SimpleGraph V) :=
  {d : G.Dart // d.fst<d.snd}

namespace ForwardDart
variable {V : Type} [LinearOrder V] {G : SimpleGraph V}

instance [Fintype V] [DecidableRel G.Adj] : Fintype (ForwardDart G) :=
  inferInstanceAs (Fintype {d : G.Dart // d.fst<d.snd})
lemma eq_of_endpoints (d e : ForwardDart G)
    (h : (d.val.fst=e.val.fst ∧ d.val.snd=e.val.snd) ∨
      (d.val.fst=e.val.snd ∧ d.val.snd=e.val.fst)) : d=e := by
  rcases h with h | h
  · apply Subtype.ext
    exact SimpleGraph.Dart.ext _ _ (Prod.ext h.1 h.2)
  · have hd := d.property
    rw [h.1,h.2] at hd
    exact False.elim (not_lt_of_gt e.property hd)
end ForwardDart

namespace Drawing
variable {V : Type} {G : SimpleGraph V} (D : Drawing G)

namespace EdgeTrim
variable {D} {r : ℝ} {d : G.Dart} (T : D.EdgeTrim r d)
noncomputable def middle : Path (D.edge d.fst d.snd d.adj T.first)
    (D.edge d.fst d.snd d.adj T.last) :=
  (D.edge d.fst d.snd d.adj).subpath T.first T.last

lemma middle_range : Set.range T.middle=
    D.edge d.fst d.snd d.adj '' Set.Icc T.first T.last :=
  Path.range_subpath_of_le _ _ _ T.first_lt_last.le

lemma middle_compact : IsCompact (Set.range T.middle) :=
  isCompact_range T.middle.continuous

lemma middle_avoid_vertices (w : V) : D.point w ∉ Set.range T.middle := by
  rw [T.middle_range]
  rintro ⟨t,ht,he⟩
  exact D.interior_avoid _ _ _ t w (T.first_pos.trans_le ht.1)
    ((show (t:ℝ)≤T.last from ht.2).trans_lt T.last_lt_one) he

lemma middle_radial_head {e : G.Dart} (U : D.EdgeTrim r e) (hr : 0<r)
    (hsep : ∀ w z, z ∈ D.forbidden w → 5*r<dist (D.point w) z)
    (hne : ¬ ((d.fst=e.fst ∧ d.snd=e.snd) ∨ (d.fst=e.snd ∧ d.snd=e.fst))) :
    Disjoint (Set.range T.middle)
      (segment ℝ (D.point e.fst) (D.edge e.fst e.snd e.adj U.first)) := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  rw [T.middle_range] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  have he := radial_segment_boundary hr U.first_sphere hz'
    (T.middle_outside hr hsep e.fst t ht.1 ht.2)
  exact hne (D.interior_disjoint _ _ _ _ _ _ t U.first
    (T.first_pos.trans_le ht.1) ((show (t:ℝ)≤T.last from ht.2).trans_lt T.last_lt_one)
    U.first_pos (by linarith [U.first_lt]) he)

lemma middle_radial_tail {e : G.Dart} (U : D.EdgeTrim r e) (hr : 0<r)
    (hsep : ∀ w z, z ∈ D.forbidden w → 5*r<dist (D.point w) z)
    (hne : ¬ ((d.fst=e.fst ∧ d.snd=e.snd) ∨ (d.fst=e.snd ∧ d.snd=e.fst))) :
    Disjoint (Set.range T.middle)
      (segment ℝ (D.point e.snd) (D.edge e.fst e.snd e.adj U.last)) := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  rw [T.middle_range] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  have he := radial_segment_boundary hr U.last_sphere hz'
    (T.middle_outside hr hsep e.snd t ht.1 ht.2)
  exact hne (D.interior_disjoint _ _ _ _ _ _ t U.last
    (T.first_pos.trans_le ht.1) ((show (t:ℝ)≤T.last from ht.2).trans_lt T.last_lt_one)
    (by linarith [U.last_gt]) U.last_lt_one he)
end EdgeTrim

variable [Fintype V] [LinearOrder V] {D} {r : ℝ} (T : ∀ d : ForwardDart G, D.EdgeTrim r d.val)

omit [Fintype V] in
lemma forward_middles_disjoint : Pairwise (fun d e : ForwardDart G =>
    Disjoint (Set.range (T d).middle) (Set.range (T e).middle)) := by
  intro d e hde
  apply Set.disjoint_left.mpr
  intro z hz hz'
  rw [(T d).middle_range] at hz
  rw [(T e).middle_range] at hz'
  obtain ⟨s,hs,rfl⟩ := hz
  obtain ⟨t,ht,he⟩ := hz'
  exact hde (ForwardDart.eq_of_endpoints d e (D.interior_disjoint _ _ _ _ _ _ s t
    ((T d).first_pos.trans_le hs.1) ((show (s:ℝ)≤(T d).last from hs.2).trans_lt (T d).last_lt_one)
    ((T e).first_pos.trans_le ht.1) ((show (t:ℝ)≤(T e).last from ht.2).trans_lt (T e).last_lt_one) he.symm))

noncomputable def middleObstacle (d : ForwardDart G) : Set ℂ :=
  Set.range D.point ∪ ⋃ e : {e : ForwardDart G // e≠d},
    (segment ℝ (D.point e.val.val.fst)
      (D.edge e.val.val.fst e.val.val.snd e.val.val.adj (T e.val).first)) ∪
    (segment ℝ (D.point e.val.val.snd)
      (D.edge e.val.val.fst e.val.val.snd e.val.val.adj (T e.val).last))

lemma middleObstacle_closed (d : ForwardDart G) : IsClosed (D.middleObstacle T d) := by
  classical
  exact (Set.finite_range D.point).isClosed.union (isClosed_iUnion_of_finite (fun e =>
    (compact_segment_complex _ _).isClosed.union (compact_segment_complex _ _).isClosed))

omit [Fintype V] in
lemma middleObstacle_disjoint (hr : 0<r)
    (hsep : ∀ w z, z ∈ D.forbidden w → 5*r<dist (D.point w) z) (d : ForwardDart G) :
    Disjoint (Set.range (T d).middle) (D.middleObstacle T d) := by
  apply Disjoint.union_right
  · apply Set.disjoint_left.mpr
    rintro z hz ⟨w,rfl⟩
    exact (T d).middle_avoid_vertices w hz
  · refine Set.disjoint_iUnion_right.mpr (fun e => ?_)
    have hne : ¬ ((d.val.fst=e.val.val.fst ∧ d.val.snd=e.val.val.snd) ∨
        (d.val.fst=e.val.val.snd ∧ d.val.snd=e.val.val.fst)) :=
      fun h => e.property (ForwardDart.eq_of_endpoints d e.val h).symm
    exact Disjoint.union_right ((T d).middle_radial_head (T e.val) hr hsep hne)
      ((T d).middle_radial_tail (T e.val) hr hsep hne)

lemma polygonal_middles (hr : 0<r)
    (hsep : ∀ w z, z ∈ D.forbidden w → 5*r<dist (D.point w) z) :
    ∃ U : ForwardDart G → Set ℂ,
      (∀ d, IsOpen (U d) ∧ Disjoint (U d) (D.middleObstacle T d) ∧
        PolygonallyJoined (U d)
          (D.edge d.val.fst d.val.snd d.val.adj (T d).first)
          (D.edge d.val.fst d.val.snd d.val.adj (T d).last)) ∧
      Pairwise (fun d e => Disjoint (U d) (U e)) := by
  classical
  obtain ⟨U,hU,hd⟩ := finite_disjoint_open_neighborhoods
    (fun d => Set.range (T d).middle) (D.middleObstacle T)
    (fun d => (T d).middle_compact) (D.middleObstacle_closed T)
    (D.middleObstacle_disjoint T hr hsep) (D.forward_middles_disjoint T)
  exact ⟨U,fun d => ⟨(hU d).1,(hU d).2.2,
    polygonallyJoined_of_path (hU d).1 (T d).middle (hU d).2.1⟩,hd⟩

end Drawing
end PlaneDrawing
namespace PlaneDrawing
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure SegmentChain (S : Set E) (x y : E) (length : ℕ) where
  vertex : ℕ → E
  start : vertex 0=x
  finish : vertex length=y
  segment_mem : ∀ i, i<length → segment ℝ (vertex i) (vertex (i+1)) ⊆ S

namespace SegmentChain
variable {S : Set E} {x y : E} {n : ℕ} (P : SegmentChain S x y n)

def nil (x : E) : SegmentChain S x x 0 where
  vertex _ := x
  start := rfl
  finish := rfl
  segment_mem i hi := False.elim (Nat.not_lt_zero i hi)

noncomputable def append {z : E} (h : segment ℝ y z ⊆ S) : SegmentChain S x z (n+1) where
  vertex k := if k≤n then P.vertex k else z
  start := by simpa using P.start
  finish := by simp
  segment_mem i hi := by
    by_cases hin : i<n
    · simpa [hin.le,show i+1≤n by omega] using P.segment_mem i hin
    · have hie : i=n := by omega
      subst i
      simpa [P.finish] using h

noncomputable def eraseLoop (i j : ℕ) (hij : i<j) (hjn : j≤n)
    (heq : P.vertex i=P.vertex j) : SegmentChain S x y (n-j+i) where
  vertex k := if k≤ i then P.vertex k else P.vertex (k+j-i)
  start := by simpa using P.start
  finish := by
    rcases eq_or_lt_of_le hjn with rfl | hjn
    · simpa using heq.trans P.finish
    · have hle : ¬ n-j+i≤ i := by omega
      simp only [hle,ite_false]
      convert P.finish using 1
      all_goals congr 1; omega
  segment_mem k hk := by
    by_cases hki : k< i
    · simpa [hki.le,show k+1≤ i by omega] using P.segment_mem k (by omega)
    · by_cases hke : k=i
      · subst k
        simp only [le_refl,ite_true,show ¬ i+1≤ i by omega,ite_false]
        have he : i+1+j-i=j+1 := by omega
        rw [he,heq]
        exact P.segment_mem j (by omega)
      · have hgt : i<k := by omega
        simp only [show ¬ k≤ i by omega,show ¬ k+1≤ i by omega,ite_false]
        have he : k+1+j-i=(k+j-i)+1 := by omega
        rw [he]
        exact P.segment_mem (k+j-i) (by omega)

noncomputable def shortcut (i j : ℕ) (hij : i<j) (hjn : j≤n)
    (hseg : segment ℝ (P.vertex i) (P.vertex j) ⊆ S) :
    SegmentChain S x y (n-j+i+1) where
  vertex k := if k≤ i then P.vertex k else P.vertex (k+j-i-1)
  start := by simpa using P.start
  finish := by
    simp only [show ¬ n-j+i+1≤ i by omega,ite_false]
    convert P.finish using 1
    all_goals congr 1; omega
  segment_mem k hk := by
    by_cases hki : k< i
    · simpa [hki.le,show k+1≤ i by omega] using P.segment_mem k (by omega)
    · by_cases hke : k=i
      · subst k
        simp only [le_refl,ite_true,show ¬ i+1≤ i by omega,ite_false]
        have he : i+1+j-i-1=j := by omega
        simpa [he] using hseg
      · have hgt : i<k := by omega
        simp only [show ¬ k≤ i by omega,show ¬ k+1≤ i by omega,ite_false]
        have he : k+1+j-i-1=(k+j-i-1)+1 := by omega
        rw [he]
        exact P.segment_mem (k+j-i-1) (by omega)

noncomputable def shortcutAt (i j : ℕ) (hij : i<j) (hjn : j<n) (z : E)
    (hzi : z ∈ segment ℝ (P.vertex i) (P.vertex (i+1)))
    (hzj : z ∈ segment ℝ (P.vertex j) (P.vertex (j+1))) :
    SegmentChain S x y (n-j+i+1) where
  vertex k := if k≤ i then P.vertex k else if k=i+1 then z else P.vertex (k+j-i-1)
  start := by simpa using P.start
  finish := by
    simp only [show ¬ n-j+i+1≤ i by omega,ite_false,show n-j+i+1≠i+1 by omega]
    convert P.finish using 1
    all_goals congr 1; omega
  segment_mem k hk := by
    by_cases hki : k< i
    · simpa [hki.le,show k+1≤ i by omega] using P.segment_mem k (by omega)
    · by_cases hke : k=i
      · subst k
        simp only [le_refl,ite_true,show ¬ i+1≤ i by omega,ite_false]
        exact ((convex_segment (P.vertex i) (P.vertex (i+1))).segment_subset
          (left_mem_segment ℝ _ _) hzi).trans (P.segment_mem i (by omega))
      · by_cases hke : k=i+1
        · subst k
          simp only [show ¬ i+1≤ i by omega,show ¬ i+1+1≤ i by omega,ite_false,
            ite_true,show ¬ i+1+1=i+1 by omega]
          have he : i+1+1+j-i-1=j+1 := by omega
          simpa [he] using ((convex_segment (P.vertex j) (P.vertex (j+1))).segment_subset
            hzj (right_mem_segment ℝ _ _)).trans (P.segment_mem j hjn)
        · have hgt : i+1<k := by omega
          simp only [show ¬ k≤ i by omega,show ¬ k+1≤ i by omega,ite_false,
            show k≠i+1 by omega,show k+1≠i+1 by omega]
          have he : k+1+j-i-1=(k+j-i-1)+1 := by omega
          rw [he]
          exact P.segment_mem (k+j-i-1) (by omega)
end SegmentChain

lemma PolygonallyJoined.exists_segmentChain {S : Set E} {x y : E}
    (h : PolygonallyJoined S x y) : ∃ n, Nonempty (SegmentChain S x y n) := by
  induction h with
  | refl => exact ⟨0,⟨SegmentChain.nil _⟩⟩
  | @tail y z h hyz ih =>
    obtain ⟨n,⟨P⟩⟩ := ih
    exact ⟨n+1,⟨P.append hyz⟩⟩

lemma collinear_segment_union {a b c : E} (h : Collinear ℝ ({a,b,c} : Set E)) :
    segment ℝ a c ⊆ segment ℝ a b ∪ segment ℝ b c := by
  by_cases hac : a=c
  · subst c
    simp only [segment_same,singleton_subset_iff,mem_union]
    exact Or.inl (left_mem_segment ℝ a b)
  have hb : b ∈ line[ℝ,a,c] := h.mem_affineSpan_of_mem_of_ne
    (by simp) (by simp) (by simp) hac
  obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hb
  apply (openSegment_subset_iff_segment_subset (𝕜 := ℝ)
    (s := segment ℝ a b ∪ segment ℝ b c)
    (Or.inl (left_mem_segment ℝ a b)) (Or.inr (right_mem_segment ℝ b c))).mp
  intro z hz
  rcases openSegment_subset_union a c (⟨t,ht⟩ : b ∈ Set.range (AffineMap.lineMap a c : ℝ → E)) hz with
    hzb | hzb | hzb
  · exact Or.inl (hzb ▸ right_mem_segment ℝ a b)
  · exact Or.inl (openSegment_subset_segment ℝ a b hzb)
  · exact Or.inr (openSegment_subset_segment ℝ b c hzb)

lemma collinear_of_adjacent_overlap {a b c z : E}
    (hz : z ∈ segment ℝ a b) (hz' : z ∈ segment ℝ b c) (hne : z≠b) :
    Collinear ℝ ({a,b,c} : Set E) := by
  have h₁ := (mem_segment_iff_wbtw.mp hz).collinear
  have h₂ := (mem_segment_iff_wbtw.mp hz').collinear
  have h₂' : Collinear ℝ ({c,b,z} : Set E) := by
    have hs : ({c,b,z} : Set E) = {b,z,c} := by
      ext w
      simp only [mem_insert_iff,mem_singleton_iff]
      tauto
    rw [hs]
    exact h₂
  have hh := (h₁.collinear_insert_iff_of_ne (p₁:=c) (p₂:=b) (p₃:=z)
    (by simp) (by simp) hne.symm).mpr h₂'
  exact Collinear.subset (by
    intro w hw
    simp only [mem_insert_iff,mem_singleton_iff] at hw ⊢
    tauto) hh

namespace SegmentChain
variable {S : Set E} {x y : E} {n : ℕ} (P : SegmentChain S x y n)

def IsMinimal (_P : SegmentChain S x y n) : Prop :=
  ∀ m, Nonempty (SegmentChain S x y m) → n ≤ m

def IsSimple : Prop :=
  Set.InjOn P.vertex (Set.Iic n) ∧
    ∀ i j, i<j → j<n → ∀ z,
      z ∈ segment ℝ (P.vertex i) (P.vertex (i+1)) →
      z ∈ segment ℝ (P.vertex j) (P.vertex (j+1)) →
      j=i+1 ∧ z=P.vertex j

lemma minimal_vertex_injective (h : P.IsMinimal) : Set.InjOn P.vertex (Set.Iic n) := by
  intro i hi j hj heq
  change i ≤ n at hi
  change j ≤ n at hj
  by_contra hij
  rcases lt_or_gt_of_ne hij with hij | hji
  · have hh := h (n-j+i) ⟨P.eraseLoop i j hij hj heq⟩
    omega
  · have hh := h (n-i+j) ⟨P.eraseLoop j i hji hi heq.symm⟩
    omega

lemma minimal_nonadjacent (h : P.IsMinimal) {i j : ℕ} (hij : i+1<j) (hjn : j<n) :
    Disjoint (segment ℝ (P.vertex i) (P.vertex (i+1)))
      (segment ℝ (P.vertex j) (P.vertex (j+1))) := by
  apply Set.disjoint_left.mpr
  intro z hzi hzj
  have hh := h (n-j+i+1) ⟨P.shortcutAt i j (by omega) hjn z hzi hzj⟩
  omega

lemma minimal_adjacent (h : P.IsMinimal) {i : ℕ} (hi : i+1<n) {z : E}
    (hzi : z ∈ segment ℝ (P.vertex i) (P.vertex (i+1)))
    (hzj : z ∈ segment ℝ (P.vertex (i+1)) (P.vertex (i+1+1))) : z=P.vertex (i+1) := by
  by_contra hne
  have hcol := collinear_of_adjacent_overlap hzi hzj hne
  have hseg : segment ℝ (P.vertex i) (P.vertex (i+1+1)) ⊆ S :=
    (collinear_segment_union hcol).trans (Set.union_subset (P.segment_mem i (by omega))
      (P.segment_mem (i+1) hi))
  have hh := h (n-(i+1+1)+i+1) ⟨P.shortcut i (i+1+1) (by omega) (by omega) hseg⟩
  omega

lemma minimal_simple (h : P.IsMinimal) : P.IsSimple := by
  refine ⟨P.minimal_vertex_injective h,fun i j hij hjn z hzi hzj => ?_⟩
  by_cases heq : j=i+1
  · subst j
    exact ⟨rfl,P.minimal_adjacent h hjn hzi hzj⟩
  · exact False.elim (Set.disjoint_left.mp (P.minimal_nonadjacent h (by omega) hjn) hzi hzj)
end SegmentChain

lemma PolygonallyJoined.exists_simple_segmentChain {S : Set E} {x y : E}
    (h : PolygonallyJoined S x y) :
    ∃ n, ∃ P : SegmentChain S x y n, P.IsSimple := by
  classical
  let hh := h.exists_segmentChain
  let n := Nat.find hh
  let P := Classical.choice (Nat.find_spec hh)
  exact ⟨n,P,P.minimal_simple (fun m hm => Nat.find_min' hh hm)⟩

end PlaneDrawing

namespace PlaneDrawing
open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma PolygonallyJoined.mono {S T : Set E} {x y : E}
    (h : PolygonallyJoined S x y) (hST : S ⊆ T) : PolygonallyJoined T x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail h hab ih => exact ih.tail (hab.trans hST)

namespace SegmentChain
variable {S : Set E} {x y : E} {n : ℕ} (P : SegmentChain S x y n)

def trace : Set E := {x} ∪ ⋃ i : Fin n, segment ℝ (P.vertex i) (P.vertex (i+1))

lemma trace_subset (hx : x ∈ S) : P.trace ⊆ S := by
  rintro z (rfl | hz)
  · exact hx
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact P.segment_mem i i.isLt hi

lemma vertex_mem_trace (i : ℕ) (hi : i ≤ n) : P.vertex i ∈ P.trace := by
  by_cases h0 : i=0
  · simp [h0,P.start,trace]
  · have hi' : i-1<n := by omega
    exact Or.inr (mem_iUnion.mpr ⟨⟨i-1,hi'⟩,by
      have he : i-1+1=i := by omega
      simpa only [he] using right_mem_segment ℝ (P.vertex (i-1)) (P.vertex i)⟩)

end SegmentChain

lemma radial_segment_dist_le {x y z : E} {r : ℝ} (hr : 0 ≤ r) (hy : dist y x=r)
    (hz : z ∈ segment ℝ x y) : dist z x ≤ r := by
  exact (convex_closedBall x r).segment_subset (by simpa using hr)
    (by simp [Metric.mem_closedBall,hy] : y ∈ closedBall x r) hz

namespace Drawing
variable {V : Type} [LinearOrder V] {G : SimpleGraph V} (D : Drawing G)
variable {r : ℝ} (T : ∀ d : ForwardDart G, D.EdgeTrim r d.val)

def portVertex (d : ForwardDart G) (b : Bool) : V := if b then d.val.snd else d.val.fst
noncomputable def port (d : ForwardDart G) (b : Bool) : ℂ :=
  D.edge d.val.fst d.val.snd d.val.adj (if b then (T d).last else (T d).first)
noncomputable def head (d : ForwardDart G) (b : Bool) : Set ℂ :=
  segment ℝ (D.point (portVertex d b)) (D.port T d b)

lemma port_sphere (d : ForwardDart G) (b : Bool) :
    dist (D.port T d b) (D.point (portVertex d b))=r := by
  cases b
  · exact (T d).first_sphere
  · exact (T d).last_sphere

lemma head_dist {d : ForwardDart G} {b : Bool} {z : ℂ} (hr : 0<r)
    (hz : z ∈ D.head T d b) : dist z (D.point (portVertex d b)) ≤ r :=
  radial_segment_dist_le hr.le (D.port_sphere T d b) hz

lemma ports_distinct {d e : ForwardDart G} (hde : d≠e) (b c : Bool) :
    D.port T d b ≠ D.port T e c := by
  intro he
  have h (d : ForwardDart G) (b : Bool) :
      0<((if b then (T d).last else (T d).first : unitInterval):ℝ) ∧
      ((if b then (T d).last else (T d).first : unitInterval):ℝ)<1 := by
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    · exact ⟨(T d).first_pos,by linarith [(T d).first_lt]⟩
    · exact ⟨by linarith [(T d).last_gt],(T d).last_lt_one⟩
  exact hde (ForwardDart.eq_of_endpoints d e (D.interior_disjoint _ _ _ _ _ _ _ _
    (h d b).1 (h d b).2 (h e c).1 (h e c).2 he))

lemma heads_intersect (hr : 0<r)
    (hsep : ∀ w z, z ∈ D.forbidden w → 5*r<dist (D.point w) z)
    {d e : ForwardDart G} (hde : d≠e) {b c : Bool} {z : ℂ}
    (hz : z ∈ D.head T d b) (hz' : z ∈ D.head T e c) :
    z=D.point (portVertex d b) ∧ z=D.point (portVertex e c) := by
  have heq : portVertex d b=portVertex e c := by
    by_contra hne
    have hfar := hsep (portVertex d b) (D.point (portVertex e c))
      (D.point_mem_forbidden _ _ (fun h => hne h.symm))
    have ht := dist_triangle (D.point (portVertex d b)) z (D.point (portVertex e c))
    have h₁ := D.head_dist T hr hz
    have h₂ := D.head_dist T hr hz'
    rw [dist_comm z (D.point (portVertex d b))] at h₁
    linarith
  have hw : dist (D.port T e c) (D.point (portVertex d b))=r :=
    heq ▸ D.port_sphere T e c
  have he : z=D.point (portVertex d b) := radial_heads_intersect hr
    (D.port_sphere T d b) hw (D.ports_distinct T hde b c) hz (by simpa [head,heq] using hz')
  exact ⟨he,he.trans (congrArg D.point heq)⟩

lemma vertex_mem_head (hr : 0<r)
    (hsep : ∀ w z, z ∈ D.forbidden w → 5*r<dist (D.point w) z)
    {d : ForwardDart G} {b : Bool} {w : V} (hw : D.point w ∈ D.head T d b) :
    w=portVertex d b := by
  by_contra hne
  have hfar := hsep (portVertex d b) (D.point w) (D.point_mem_forbidden _ _ hne)
  have hn := D.head_dist T hr hw
  rw [dist_comm] at hn
  linarith

lemma head_mem_obstacle {d e : ForwardDart G} (hde : e≠d) (b : Bool) :
    D.head T e b ⊆ D.middleObstacle T d := by
  intro z hz
  apply Or.inr
  refine mem_iUnion.mpr ⟨⟨e,hde⟩,?_⟩
  cases b
  · exact Or.inl hz
  · exact Or.inr hz

noncomputable def edgeRegion (U : ForwardDart G → Set ℂ) (d : ForwardDart G) : Set ℂ :=
  U d ∪ (D.head T d false ∪ D.head T d true)

lemma region_joined {U : ForwardDart G → Set ℂ} (d : ForwardDart G)
    (h : PolygonallyJoined (U d) (D.port T d false) (D.port T d true)) :
    PolygonallyJoined (D.edgeRegion T U d) (D.point d.val.fst) (D.point d.val.snd) := by
  have h₁ : PolygonallyJoined (D.edgeRegion T U d) (D.point d.val.fst) (D.port T d false) :=
    Relation.ReflTransGen.single (fun _ hz => Or.inr (Or.inl hz))
  have h₂ : PolygonallyJoined (D.edgeRegion T U d) (D.port T d true) (D.point d.val.snd) :=
    Relation.ReflTransGen.single (fun _ hz => Or.inr (Or.inr (by
      simpa [head,portVertex,segment_symm] using hz)))
  exact (h₁.trans (h.mono Set.subset_union_left)).trans h₂

lemma region_vertex (hr : 0<r)
    (hsep : ∀ w z, z ∈ D.forbidden w → 5*r<dist (D.point w) z)
    {U : ForwardDart G → Set ℂ} (hU : ∀ d, Disjoint (U d) (D.middleObstacle T d))
    {d : ForwardDart G} {w : V} (hw : D.point w ∈ D.edgeRegion T U d) :
    w=d.val.fst ∨ w=d.val.snd := by
  rcases hw with hw | hw | hw
  · exact False.elim (Set.disjoint_left.mp (hU d) hw (Or.inl ⟨w,rfl⟩))
  · exact Or.inl (D.vertex_mem_head T hr hsep hw)
  · exact Or.inr (D.vertex_mem_head T hr hsep hw)

lemma regions_intersect (hr : 0<r)
    (hsep : ∀ w z, z ∈ D.forbidden w → 5*r<dist (D.point w) z)
    {U : ForwardDart G → Set ℂ} (hU : ∀ d, Disjoint (U d) (D.middleObstacle T d))
    (hUU : Pairwise (fun d e => Disjoint (U d) (U e)))
    {d e : ForwardDart G} (hde : d≠e) {z : ℂ}
    (hz : z ∈ D.edgeRegion T U d) (hz' : z ∈ D.edgeRegion T U e) :
    (z=D.point d.val.fst ∨ z=D.point d.val.snd) ∧
      (z=D.point e.val.fst ∨ z=D.point e.val.snd) := by
  have leftHead (b : Bool) (hb : z ∈ D.head T d b) : z ∉ U e := by
    intro hu
    exact Set.disjoint_left.mp (hU e) hu (D.head_mem_obstacle T hde b hb)
  have rightHead (b : Bool) (hb : z ∈ D.head T e b) : z ∉ U d := by
    intro hu
    exact Set.disjoint_left.mp (hU d) hu (D.head_mem_obstacle T hde.symm b hb)
  rcases hz with hz | hz | hz <;> rcases hz' with hz' | hz' | hz'
  · exact False.elim (Set.disjoint_left.mp (hUU hde) hz hz')
  · exact False.elim (rightHead false hz' hz)
  · exact False.elim (rightHead true hz' hz)
  · exact False.elim (leftHead false hz hz')
  · have he := D.heads_intersect T hr hsep hde hz hz'
    exact ⟨Or.inl he.1,Or.inl he.2⟩
  · have he := D.heads_intersect T hr hsep hde hz hz'
    exact ⟨Or.inl he.1,Or.inr he.2⟩
  · exact False.elim (leftHead true hz hz')
  · have he := D.heads_intersect T hr hsep hde hz hz'
    exact ⟨Or.inr he.1,Or.inl he.2⟩
  · have he := D.heads_intersect T hr hsep hde hz hz'
    exact ⟨Or.inr he.1,Or.inr he.2⟩

end Drawing
end PlaneDrawing

namespace PlaneDrawing
open Set

namespace SegmentChain
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {S T : Set E} {x y : E} {n : ℕ} (P : SegmentChain S x y n)

def mapSet (h : S ⊆ T) : SegmentChain T x y n where
  vertex := P.vertex
  start := P.start
  finish := P.finish
  segment_mem i hi := (P.segment_mem i hi).trans h

lemma mapSet_simple (h : S ⊆ T) (hP : P.IsSimple) : (P.mapSet h).IsSimple := hP
end SegmentChain

structure PLDrawing {V : Type} [LinearOrder V] (G : SimpleGraph V) where
  point : V → ℂ
  point_injective : Function.Injective point
  count : ForwardDart G → ℕ
  chain : ∀ d : ForwardDart G, SegmentChain Set.univ (point d.val.fst) (point d.val.snd) (count d)
  simple : ∀ d, (chain d).IsSimple
  on_vertex : ∀ d w, point w ∈ (chain d).trace → w=d.val.fst ∨ w=d.val.snd
  intersect : ∀ d e, d≠e → ∀ z, z ∈ (chain d).trace → z ∈ (chain e).trace →
    (z=point d.val.fst ∨ z=point d.val.snd) ∧ (z=point e.val.fst ∨ z=point e.val.snd)

lemma Drawing.polygonal {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    (D : Drawing G) : ∃ P : PLDrawing G, P.point=D.point := by
  classical
  obtain ⟨r,hr,hsep⟩ := D.uniform_vertex_disks
  let T (d : ForwardDart G) : D.EdgeTrim r d.val :=
    Classical.choice (D.edgeTrim_nonempty hr hsep d.val)
  obtain ⟨U,hU,hUU⟩ := D.polygonal_middles T hr hsep
  have hj (d : ForwardDart G) := D.region_joined T d (hU d).2.2
  choose n P hP using fun d => (hj d).exists_simple_segmentChain
  have hstart (d : ForwardDart G) : D.point d.val.fst ∈ D.edgeRegion T U d :=
    Or.inr (Or.inl (left_mem_segment ℝ _ _))
  refine ⟨⟨D.point,D.point_injective,n,fun d => (P d).mapSet (Set.subset_univ _),
    fun d => (P d).mapSet_simple _ (hP d),?_,?_⟩,rfl⟩
  · intro d w hw
    apply D.region_vertex T hr hsep (fun d => (hU d).2.1)
    exact (P d).trace_subset (hstart d) hw
  · intro d e hde z hz hz'
    exact D.regions_intersect T hr hsep (fun d => (hU d).2.1) hUU hde
      ((P d).trace_subset (hstart d) hz) ((P e).trace_subset (hstart e) hz')

end PlaneDrawing
namespace PlaneDrawing
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace SegmentChain
variable {S : Set E} {x y : E} {n : ℕ} (P : SegmentChain S x y (n+1))

noncomputable def tail : SegmentChain S (P.vertex 1) y n where
  vertex i := P.vertex (i+1)
  start := rfl
  finish := P.finish
  segment_mem i hi := P.segment_mem (i+1) (by omega)

lemma tail_trace : P.trace=segment ℝ x (P.vertex 1) ∪ P.tail.trace := by
  apply Set.Subset.antisymm
  · rintro z (hz|hz)
    · have he : z=x := hz; subst z; exact Or.inl (left_mem_segment ℝ _ _)
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
      by_cases he : (i:ℕ)=0
      · exact Or.inl (by simpa only [he,zero_add,P.start] using hi)
      · apply Or.inr; apply Or.inr; apply Set.mem_iUnion.mpr
        refine ⟨⟨i-1,by omega⟩,?_⟩
        simpa only [tail,show (i:ℕ)-1+1=i by omega] using hi
  · rintro z (hz|hz)
    · apply Or.inr; apply Set.mem_iUnion.mpr
      exact ⟨⟨0,by omega⟩,by simpa only [zero_add,P.start] using hz⟩
    · rcases hz with hz|hz
      · have he : z=P.vertex 1 := hz; subst z
        exact Or.inr (Set.mem_iUnion.mpr ⟨⟨0,by omega⟩,
          by simpa only [zero_add,P.start] using right_mem_segment ℝ x (P.vertex 1)⟩)
      · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
        exact Or.inr (Set.mem_iUnion.mpr ⟨⟨i+1,by omega⟩,hi⟩)

lemma tail_simple (hP : P.IsSimple) : P.tail.IsSimple := by
  constructor
  · intro i hi j hj he
    change i≤n at hi
    change j≤n at hj
    have he' := hP.1 (show i+1∈Iic (n+1) from Nat.add_le_add_right hi 1)
      (show j+1∈Iic (n+1) from Nat.add_le_add_right hj 1) he
    omega
  · intro i j hij hjn z hz hz'
    obtain ⟨he,hz⟩ := hP.2 (i+1) (j+1) (by omega) (by omega) z hz hz'
    exact ⟨by omega,hz⟩

lemma head_tail_intersection (hP : P.IsSimple) {z : E}
    (hz : z∈segment ℝ x (P.vertex 1)) (hz' : z∈P.tail.trace) : z=P.vertex 1 := by
  rcases hz' with hz'|hz'
  · exact hz'
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz'
    obtain ⟨he,he'⟩ := hP.2 0 (i+1) (by omega) (by omega) z (by simpa only [P.start,zero_add] using hz) hi
    simpa only [he,zero_add] using he'

lemma first_ne (hP : P.IsSimple) : P.vertex 1≠x := by
  intro he
  have hh := hP.1 (show 1∈Iic (n+1) from Nat.le_add_left 1 n) (show 0∈Iic (n+1) from Nat.zero_le _)
    (he.trans P.start.symm)
  omega

lemma start_not_tail (hP : P.IsSimple) : x∉P.tail.trace := by
  intro hx
  exact P.first_ne hP (P.head_tail_intersection hP (left_mem_segment ℝ _ _) hx).symm

lemma finish_not_first (P : SegmentChain S x y (n+1+1)) (hP : P.IsSimple) :
    y∉segment ℝ x (P.vertex 1) := by
  intro hy
  have hlast : y∈segment ℝ (P.vertex (n+1)) (P.vertex (n+1+1)) := by
    rw [P.finish]; exact right_mem_segment ℝ _ _
  obtain ⟨he,he'⟩ := hP.2 0 (n+1) (by omega) (by omega) y
    (by simpa only [P.start,zero_add] using hy) hlast
  have hi := hP.1 (show n+1+1∈Iic (n+1+1) from by simp)
    (show n+1∈Iic (n+1+1) from Nat.le_succ _) (P.finish.trans he')
  omega
end SegmentChain
end PlaneDrawing
namespace PlaneDrawing
open Set Metric Filter

lemma PolygonallyJoined.symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {x y : E} (h : PolygonallyJoined S x y) : PolygonallyJoined S y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact (Relation.ReflTransGen.single (by rw [segment_symm]; exact hab)).trans ih

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma SegmentChain.joined_trace {S : Set E} {x y : E} {n : ℕ} (P : SegmentChain S x y n) :
    PolygonallyJoined P.trace x y := by
  have h : ∀ i, i≤n → PolygonallyJoined P.trace x (P.vertex i) := by
    intro i
    induction i with
    | zero => intro _; rw [P.start]; exact Relation.ReflTransGen.refl
    | succ i ih =>
      intro hi
      refine (ih (by omega)).tail ?_
      intro z hz
      exact Or.inr (Set.mem_iUnion.mpr ⟨⟨i,by omega⟩,hz⟩)
  simpa only [P.finish] using h n le_rfl

namespace SegmentChain
variable {S : Set E} {x y : E} {n : ℕ} (P : SegmentChain S x y n)

lemma trace_compact : IsCompact P.trace := by
  apply isCompact_singleton.union
  apply isCompact_iUnion
  intro i
  rw [segment_eq_image' ℝ]
  exact isCompact_Icc.image (by fun_prop)

end SegmentChain
namespace PLDrawing
variable {V : Type} [LinearOrder V] {G : SimpleGraph V} (P : PLDrawing G)

noncomputable def forward (u v : V) (h : G.Adj u v) : ForwardDart G := by
  classical
  exact if huv : u<v then ⟨⟨(u,v),h⟩,huv⟩ else
    ⟨⟨(v,u),h.symm⟩,lt_of_le_of_ne (le_of_not_gt huv) (Ne.symm h.ne)⟩

lemma forward_endpoints (u v : V) (h : G.Adj u v) :
    ((forward u v h).val.fst=u ∧ (forward u v h).val.snd=v) ∨
    ((forward u v h).val.fst=v ∧ (forward u v h).val.snd=u) := by
  classical
  by_cases huv : u<v <;> simp [forward,huv]

lemma forward_symm (u v : V) (h : G.Adj u v) : forward u v h=forward v u h.symm := by
  apply ForwardDart.eq_of_endpoints
  rcases forward_endpoints u v h with h₁|h₁ <;>
    rcases forward_endpoints v u h.symm with h₂|h₂
  · exact Or.inr ⟨h₁.1.trans h₂.2.symm,h₁.2.trans h₂.1.symm⟩
  · exact Or.inl ⟨h₁.1.trans h₂.1.symm,h₁.2.trans h₂.2.symm⟩
  · exact Or.inl ⟨h₁.1.trans h₂.1.symm,h₁.2.trans h₂.2.symm⟩
  · exact Or.inr ⟨h₁.1.trans h₂.2.symm,h₁.2.trans h₂.1.symm⟩

noncomputable def region (u v : V) : Set ℂ := by
  classical exact if h : G.Adj u v then (P.chain (forward u v h)).trace else ∅

lemma region_eq (u v : V) (h : G.Adj u v) :
    P.region u v=(P.chain (forward u v h)).trace := by simp [region,h]

lemma region_symm (u v : V) : P.region u v=P.region v u := by
  classical
  by_cases h : G.Adj u v
  · rw [P.region_eq u v h,P.region_eq v u h.symm,forward_symm]
  · simp [region,h,show ¬G.Adj v u from fun h' => h h'.symm]

lemma region_joined (u v : V) (h : G.Adj u v) :
    PolygonallyJoined (P.region u v) (P.point u) (P.point v) := by
  rw [P.region_eq u v h]
  rcases forward_endpoints u v h with he|he
  · simpa only [he.1,he.2] using (P.chain (forward u v h)).joined_trace
  · simpa only [he.1,he.2] using (P.chain (forward u v h)).joined_trace.symm

lemma region_start (u v : V) (h : G.Adj u v) : P.point u∈P.region u v := by
  rw [P.region_eq u v h]
  rcases forward_endpoints u v h with he|he
  · simpa only [(P.chain (forward u v h)).start,he.1] using (P.chain (forward u v h)).vertex_mem_trace 0 (Nat.zero_le _)
  · have hmem := (P.chain (forward u v h)).vertex_mem_trace (P.count (forward u v h)) le_rfl
    simpa only [(P.chain (forward u v h)).finish,he.2] using hmem

lemma region_end (u v : V) (h : G.Adj u v) : P.point v∈P.region u v := by
  rw [P.region_symm]; exact P.region_start v u h.symm

lemma region_vertex (u v : V) (h : G.Adj u v) (w : V) (hw : P.point w∈P.region u v) :
    w=u ∨ w=v := by
  rw [P.region_eq u v h] at hw
  have hh := P.on_vertex _ w hw
  rcases forward_endpoints u v h with he|he
  · simpa only [he.1,he.2] using hh
  · simpa only [he.1,he.2,or_comm] using hh

lemma region_intersect (u v w x : V) (huv : G.Adj u v) (hwx : G.Adj w x)
    (hne : ¬((u=w ∧ v=x) ∨ (u=x ∧ v=w))) {z : ℂ}
    (hz : z∈P.region u v) (hz' : z∈P.region w x) :
    (z=P.point u ∨ z=P.point v) ∧ (z=P.point w ∨ z=P.point x) := by
  rw [P.region_eq u v huv] at hz
  rw [P.region_eq w x hwx] at hz'
  have hfe : forward u v huv≠forward w x hwx := by
    intro he
    have h₁ := forward_endpoints u v huv
    rw [he] at h₁
    rcases h₁ with h₁|h₁ <;> rcases forward_endpoints w x hwx with h₂|h₂
    · exact hne (Or.inl ⟨h₁.1.symm.trans h₂.1,h₁.2.symm.trans h₂.2⟩)
    · exact hne (Or.inr ⟨h₁.1.symm.trans h₂.1,h₁.2.symm.trans h₂.2⟩)
    · exact hne (Or.inr ⟨h₁.2.symm.trans h₂.2,h₁.1.symm.trans h₂.1⟩)
    · exact hne (Or.inl ⟨h₁.2.symm.trans h₂.2,h₁.1.symm.trans h₂.1⟩)
  have hi := P.intersect _ _ hfe z hz hz'
  rcases forward_endpoints u v huv with h₁|h₁ <;>
    rcases forward_endpoints w x hwx with h₂|h₂ <;>
    simpa only [h₁.1,h₁.2,h₂.1,h₂.2,or_comm] using hi

lemma region_compact (u v : V) : IsCompact (P.region u v) := by
  classical
  by_cases h : G.Adj u v
  · rw [P.region_eq u v h]; exact (P.chain _).trace_compact
  · simp only [region,dif_neg h]; exact isCompact_empty

end PLDrawing
end PlaneDrawing
namespace PlaneDrawing.PLDrawing
open Set
variable {V : Type} [LinearOrder V] {G : SimpleGraph V} (P : PLDrawing G)

def carrier (S : Set V) : Set ℂ :=
  (⋃ v : S, {P.point v.val}) ∪ ⋃ u : S, ⋃ v : S, P.region u.val v.val

lemma point_mem_carrier {S : Set V} {v : V} (hv : v∈S) : P.point v∈P.carrier S :=
  Or.inl (mem_iUnion.mpr ⟨⟨v,hv⟩,rfl⟩)

lemma region_mem_carrier {S : Set V} {u v : V} (hu : u∈S) (hv : v∈S) :
    P.region u v ⊆ P.carrier S := fun _ hz =>
  Or.inr (mem_iUnion.mpr ⟨⟨u,hu⟩,mem_iUnion.mpr ⟨⟨v,hv⟩,hz⟩⟩)

lemma carrier_mono {S T : Set V} (h : S ⊆ T) : P.carrier S ⊆ P.carrier T := by
  rintro z (hz|hz)
  · obtain ⟨v,hv⟩ := mem_iUnion.mp hz
    rcases hv with rfl
    exact P.point_mem_carrier (h v.property)
  · obtain ⟨u,hu⟩ := mem_iUnion.mp hz
    obtain ⟨v,hv⟩ := mem_iUnion.mp hu
    exact P.region_mem_carrier (h u.property) (h v.property) hv

lemma carrier_compact [Finite V] (S : Set V) : IsCompact (P.carrier S) :=
  (isCompact_iUnion (fun _ => isCompact_singleton)).union
    (isCompact_iUnion (fun u => isCompact_iUnion (fun v => P.region_compact u.val v.val)))

lemma region_adj {u v : V} {z : ℂ} (hz : z∈P.region u v) : G.Adj u v := by
  classical
  by_contra h
  simp [region,h] at hz

lemma point_carrier_iff {S : Set V} {v : V} : P.point v∈P.carrier S ↔ v∈S := by
  constructor
  · rintro (hz|hz)
    · obtain ⟨w,hw⟩ := mem_iUnion.mp hz
      exact P.point_injective (mem_singleton_iff.mp hw) ▸ w.property
    · obtain ⟨u,hu⟩ := mem_iUnion.mp hz
      obtain ⟨w,hw⟩ := mem_iUnion.mp hu
      exact (P.region_vertex _ _ (P.region_adj hw) v hw).elim
        (fun he => he ▸ u.property) (fun he => he ▸ w.property)
  · exact P.point_mem_carrier

lemma region_carrier_intersection {S : Set V} {u v : V} (h : G.Adj u v)
    (hu : u∉S) {z : ℂ} (hz : z∈P.region u v) (hzS : z∈P.carrier S) :
    z=P.point v := by
  rcases hzS with hzS|hzS
  · obtain ⟨w,hw⟩ := mem_iUnion.mp hzS
    have he := mem_singleton_iff.mp hw
    rw [he] at hz
    rcases P.region_vertex _ _ h w.val hz with he'|he'
    · exact False.elim (hu (he' ▸ w.property))
    · exact he.trans (congrArg P.point he')
  · obtain ⟨w,hw⟩ := mem_iUnion.mp hzS
    obtain ⟨x,hx⟩ := mem_iUnion.mp hw
    have hne : ¬((u=w.val ∧ v=x.val) ∨ (u=x.val ∧ v=w.val)) := by
      rintro (he|he)
      · exact hu (he.1.symm ▸ w.property)
      · exact hu (he.1.symm ▸ x.property)
    rcases (P.region_intersect _ _ _ _ h (P.region_adj hx) hne hz hx).1 with he|he
    · have : P.point u∈P.carrier S := by rw [← he]; exact P.region_mem_carrier w.property x.property hx
      exact False.elim (hu ((P.point_carrier_iff).mp this))
    · exact he

lemma carrier_disjoint {S T : Set V} (h : Disjoint S T) :
    Disjoint (P.carrier S) (P.carrier T) := by
  rw [disjoint_left]
  intro z hz hz'
  rcases hz with hz|hz
  · obtain ⟨v,hv⟩ := mem_iUnion.mp hz
    rw [mem_singleton_iff.mp hv] at hz'
    exact disjoint_left.mp h v.property (P.point_carrier_iff.mp hz')
  · obtain ⟨u,hu⟩ := mem_iUnion.mp hz
    obtain ⟨v,hv⟩ := mem_iUnion.mp hu
    have he := P.region_carrier_intersection (P.region_adj hv)
      (fun hu => disjoint_left.mp h u.property hu) hv hz'
    rw [he] at hz'
    exact disjoint_left.mp h v.property (P.point_carrier_iff.mp hz')

end PlaneDrawing.PLDrawing
namespace PlaneDrawing
open Complex Real

/- Lift the argument of a hypothetical nonvanishing difference of paths.
   The four boundary conditions give incompatible values of the lift.
   This gives the crossing obstruction used outside a vertex disk. -/
lemma rectangle_zero (F : C(unitInterval × unitInterval, ℂ))
    (hleft : ∀ t, (F (0,t)).re < 0)
    (hright : ∀ t, 0 < (F (1,t)).re)
    (hbottom : ∀ s, 0 < (F (s,0)).im)
    (htop : ∀ s, (F (s,1)).im < 0) :
    ∃ p, F p=0 := by
  by_contra! hn
  let cov : IsCoveringMap ((↑) : ℝ → Real.Angle) := AddCircle.isCoveringMap_coe (2*π)
  let H : C(unitInterval × unitInterval, Real.Angle) :=
    ⟨fun p => (Complex.arg (F p) : Real.Angle), by
      apply continuous_iff_continuousAt.mpr
      intro p
      exact (Complex.continuousAt_arg_coe_angle (hn p)).comp F.continuous.continuousAt⟩
  have left_cont : Continuous (fun t : unitInterval => Complex.arg (-F (0,t))+π) := by
    apply Continuous.add_const
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (Complex.continuousAt_arg (by
      left
      simpa using neg_pos.mpr (hleft t))).comp
      ((F.continuous.comp (continuous_const.prodMk continuous_id)).neg.continuousAt)
  let L : C(unitInterval, ℝ) := ⟨fun t => Complex.arg (-F (0,t))+π,left_cont⟩
  have hL (t : unitInterval) : H (0,t) = (L t : Real.Angle) := by
    dsimp [H,L]
    rw [Complex.arg_neg_coe_angle (hn _)]
    simp only [add_assoc,Real.Angle.coe_pi_add_coe_pi,add_zero]
  let θ := cov.liftHomotopy H L hL
  have θ_left : ∀ t, θ (0,t)=L t := cov.liftHomotopy_zero H L hL
  have θ_lifts (p : unitInterval × unitInterval) : (θ p : Real.Angle)=H p :=
    congr_fun (cov.liftHomotopy_lifts H L hL) p
  have arg_cont (f : C(unitInterval, ℂ)) (hf : ∀ t, f t ∈ Complex.slitPlane) :
      Continuous (fun t => Complex.arg (f t)) := by
    exact continuous_iff_continuousAt.mpr fun t =>
      (Complex.continuousAt_arg (hf t)).comp f.continuous.continuousAt
  have bottom_cont : Continuous (fun s : unitInterval => Complex.arg (F (s,0))) := by
    apply arg_cont ⟨fun s => F (s,0),F.continuous.comp (continuous_id.prodMk continuous_const)⟩
    intro s
    exact Or.inr (ne_of_gt (hbottom s))
  have top_cont : Continuous (fun s : unitInterval => Complex.arg (F (s,1))) := by
    apply arg_cont ⟨fun s => F (s,1),F.continuous.comp (continuous_id.prodMk continuous_const)⟩
    intro s
    exact Or.inr (ne_of_lt (htop s))
  have right_cont : Continuous (fun t : unitInterval => Complex.arg (F (1,t))) := by
    apply arg_cont ⟨fun t => F (1,t),F.continuous.comp (continuous_const.prodMk continuous_id)⟩
    intro t
    exact Or.inl (hright t)
  have hbottom_eq : (fun s : unitInterval => θ (s,0)) = fun s => Complex.arg (F (s,0)) := by
    refine cov.eq_of_comp_eq
      (θ.continuous.comp (continuous_id.prodMk continuous_const)) bottom_cont ?_ 0 ?_
    · exact funext fun s => θ_lifts (s,0)
    · rw [θ_left]
      dsimp [L]
      rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos (hbottom 0)]
      ring
  have hright_eq : (fun t : unitInterval => θ (1,t)) = fun t => Complex.arg (F (1,t)) := by
    refine cov.eq_of_comp_eq
      (θ.continuous.comp (continuous_const.prodMk continuous_id)) right_cont ?_ 0 ?_
    · exact funext fun t => θ_lifts (1,t)
    · exact congr_fun hbottom_eq 1
  have htop_eq : (fun s : unitInterval => θ (s,1)) =
      fun s => Complex.arg (F (s,1))+2*π := by
    refine cov.eq_of_comp_eq
      (θ.continuous.comp (continuous_id.prodMk continuous_const)) (top_cont.add_const _) ?_ 0 ?_
    · funext s
      change (θ (s,1) : Real.Angle) = ((Complex.arg (F (s,1))+2*π : ℝ) : Real.Angle)
      rw [Real.Angle.coe_add,Real.Angle.coe_two_pi,add_zero]
      exact θ_lifts (s,1)
    · rw [θ_left]
      dsimp [L]
      rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg (htop 0)]
      ring
  have hb := congr_fun htop_eq 1
  have hr := congr_fun hright_eq 1
  have := Real.pi_pos
  linarith

lemma disk_re_lt_one {z : ℂ} (h : ‖z‖ ≤ 1) (hne : z ≠ 1) : z.re < 1 := by
  have hre := Complex.re_le_norm z
  have hs := Complex.sq_norm_sub_sq_re z
  have hn := norm_nonneg z
  by_contra! hc
  have he : z.re=1 := by linarith
  have hi : z.im=0 := by nlinarith [sq_nonneg z.im]
  exact hne (Complex.ext (by simpa using he) (by simpa using hi))

lemma disk_im_lt_one {z : ℂ} (h : ‖z‖ ≤ 1) (hne : z ≠ Complex.I) : z.im < 1 := by
  have him := Complex.im_le_norm z
  have hs := Complex.sq_norm_sub_sq_im z
  have hn := norm_nonneg z
  by_contra! hc
  have he : z.im=1 := by linarith
  have hr : z.re=0 := by nlinarith [sq_nonneg z.re]
  exact hne (Complex.ext (by simpa using hr) (by simpa using he))

lemma disk_opposite_arcs_meet (f g : C(unitInterval, ℂ))
    (hf : ∀ s, ‖f s‖ ≤ 1) (hg : ∀ t, ‖g t‖ ≤ 1)
    (hf0 : f 0 = -1) (hf1 : f 1 = 1)
    (hg0 : g 0 = -Complex.I) (hg1 : g 1 = Complex.I) :
    ∃ s t, f s=g t := by
  by_contra! hn
  let F : C(unitInterval × unitInterval, ℂ) :=
    ⟨fun p => f p.1-g p.2,(f.continuous.comp continuous_fst).sub
      (g.continuous.comp continuous_snd)⟩
  have hleft (t : unitInterval) : (F (0,t)).re < 0 := by
    have hne : -g t ≠ (1 : ℂ) := by
      intro he
      apply hn 0 t
      rw [hf0]
      exact (neg_eq_iff_eq_neg.mp he).symm
    have hh := disk_re_lt_one (z := -g t) (by simpa using hg t) hne
    dsimp [F]
    simp only [Complex.neg_re] at hh
    simp only [hf0,Complex.neg_re,Complex.one_re]
    linarith
  have hright (t : unitInterval) : 0 < (F (1,t)).re := by
    have hh := disk_re_lt_one (hg t) (by
      intro he
      exact hn 1 t (hf1.trans he.symm))
    dsimp [F]
    simp only [hf1,Complex.one_re]
    linarith
  have hbottom (s : unitInterval) : 0 < (F (s,0)).im := by
    have hne : -f s ≠ Complex.I := by
      intro he
      exact hn s 0 ((neg_eq_iff_eq_neg.mp he).trans hg0.symm)
    have hh := disk_im_lt_one (z := -f s) (by simpa using hf s) hne
    dsimp [F]
    simp only [hg0,Complex.neg_im,Complex.I_im] at *
    linarith
  have htop (s : unitInterval) : (F (s,1)).im < 0 := by
    have hh := disk_im_lt_one (hf s) (by
      intro he
      exact hn s 1 (he.trans hg1.symm))
    dsimp [F]
    simp only [hg1,Complex.I_im]
    linarith
  obtain ⟨⟨s,t⟩,h⟩ := rectangle_zero F hleft hright hbottom htop
  exact hn s t (sub_eq_zero.mp h)

end PlaneDrawing
namespace PlaneDrawing
open Complex Real Set

/- An explicit annular extension reduces arbitrary cyclic boundary endpoints
  to the already-proved cardinal-endpoint disk crossing obstruction. -/
noncomputable def annularConnector (a b : ℝ) :
    Path (Circle.exp a : ℂ) ((2 : ℂ) * (Circle.exp b : ℂ)) where
  toFun t := ((1 + (t : ℝ) : ℝ) : ℂ) *
    (Circle.exp ((1 - (t : ℝ)) * a + (t : ℝ) * b) : ℂ)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by norm_num

lemma norm_annularConnector (a b : ℝ) (t : unitInterval) :
    ‖annularConnector a b t‖ = 1 + (t : ℝ) := by
  change ‖((1 + (t : ℝ) : ℝ) : ℂ) *
    (Circle.exp ((1 - (t : ℝ)) * a + (t : ℝ) * b) : ℂ)‖ = _
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by linarith [t.2.1])]

lemma annularConnector_disjoint {a a' b b' : ℝ}
    (ha : a < a') (ha' : a' - a < 2 * π)
    (hb : b < b') (hb' : b' - b < 2 * π) :
    Disjoint (range (annularConnector a b)) (range (annularConnector a' b')) := by
  rw [Set.disjoint_left]
  rintro z ⟨s, hs⟩ ⟨t, ht⟩
  have he : annularConnector a b s = annularConnector a' b' t := hs.trans ht.symm
  have hn := congrArg norm he
  rw [norm_annularConnector, norm_annularConnector] at hn
  have hst : s = t := Subtype.ext (by linarith)
  subst t
  have hs0 := s.2.1
  have hs1 := s.2.2
  let u := (1 - (s : ℝ)) * a + (s : ℝ) * b
  let v := (1 - (s : ℝ)) * a' + (s : ℝ) * b'
  have huv : u < v := by
    dsimp [u,v]
    by_cases hz : (s : ℝ) = 0
    · simpa [hz] using ha
    · have hp : 0 < (s : ℝ) := lt_of_le_of_ne hs0 (Ne.symm hz)
      exact add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left ha.le (sub_nonneg.mpr hs1))
        (mul_lt_mul_of_pos_left hb hp)
  have hspan : v - u < 2 * π := by
    dsimp [u,v]
    by_cases hz : (s : ℝ) = 0
    · simpa [hz] using ha'
    · have hp : 0 < (s : ℝ) := lt_of_le_of_ne hs0 (Ne.symm hz)
      have h₁ := mul_le_mul_of_nonneg_left ha'.le (sub_nonneg.mpr hs1)
      have h₂ := mul_lt_mul_of_pos_left hb' hp
      nlinarith
  have hrad : ((1 + (s : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (by linarith : 0 < 1 + (s : ℝ)))
  have he' : Circle.exp u = Circle.exp v := by
    apply Subtype.ext
    exact mul_left_cancel₀ hrad he
  have heq := Circle.exp_injOn_Icc hspan
    (show u ∈ Icc u v from ⟨le_rfl,huv.le⟩)
    (show v ∈ Icc u v from ⟨huv.le,le_rfl⟩) he'
  exact (ne_of_lt huv) heq

lemma annularConnector_disk {a b : ℝ} {z : ℂ}
    (hz : z ∈ range (annularConnector a b)) (hn : ‖z‖ ≤ 1) :
    z = (Circle.exp a : ℂ) := by
  rcases hz with ⟨t,rfl⟩
  rw [norm_annularConnector] at hn
  have ht : t = 0 := Subtype.ext (by change (t : ℝ) = 0; linarith [t.2.1])
  subst t
  exact (annularConnector a b).source

lemma annularConnector_disjoint_disk {a b : ℝ} {S : Set ℂ}
    (hS : ∀ z ∈ S, ‖z‖ ≤ 1) (ha : (Circle.exp a : ℂ) ∉ S) :
    Disjoint (range (annularConnector a b)) S := by
  rw [Set.disjoint_left]
  intro z hz hzS
  exact ha ((annularConnector_disk hz (hS z hzS)) ▸ hzS)

lemma annular_extension_bound {a c : ℝ}
    (p : Path (Circle.exp a : ℂ) (Circle.exp c : ℂ))
    (hp : ∀ t, ‖p t‖ ≤ 1) (b d : ℝ) :
    ∀ t, ‖((annularConnector a b).symm.trans
      (p.trans (annularConnector c d))) t‖ ≤ 2 := by
  intro t
  have hm := Set.mem_range_self
    (f := ((annularConnector a b).symm.trans (p.trans (annularConnector c d)))) t
  rw [Path.trans_range, Path.symm_range, Path.trans_range] at hm
  rcases hm with hm | hm | hm
  · rcases hm with ⟨s,hs⟩
    rw [← hs, norm_annularConnector]
    linarith [s.2.2]
  · rcases hm with ⟨s,hs⟩
    rw [← hs]
    exact (hp s).trans (by norm_num)
  · rcases hm with ⟨s,hs⟩
    rw [← hs, norm_annularConnector]
    linarith [s.2.2]

lemma disk_cyclic_arcs_meet (a₀ a₁ a₂ a₃ : ℝ)
    (h₀₁ : a₀ < a₁) (h₁₂ : a₁ < a₂) (h₂₃ : a₂ < a₃)
    (hspan : a₃ < a₀ + 2 * π)
    (f : Path (Circle.exp a₀ : ℂ) (Circle.exp a₂ : ℂ))
    (g : Path (Circle.exp a₁ : ℂ) (Circle.exp a₃ : ℂ))
    (hf : ∀ s, ‖f s‖ ≤ 1) (hg : ∀ s, ‖g s‖ ≤ 1) :
    ∃ s t, f s = g t := by
  by_contra! hn
  have hfg : Disjoint (range f) (range g) := by
    rw [Set.disjoint_left]
    rintro z ⟨s,rfl⟩ ⟨t,ht⟩
    exact hn s t ht.symm
  let q₀ := annularConnector a₀ (-π)
  let q₁ := annularConnector a₁ (-π/2)
  let q₂ := annularConnector a₂ 0
  let q₃ := annularConnector a₃ (π/2)
  have hq₀₁ : Disjoint (range q₀) (range q₁) := by
    apply annularConnector_disjoint h₀₁ <;> linarith [Real.pi_pos]
  have hq₀₃ : Disjoint (range q₀) (range q₃) := by
    apply annularConnector_disjoint <;> linarith [Real.pi_pos]
  have hq₂₁ : Disjoint (range q₂) (range q₁) := by
    apply Disjoint.symm
    apply annularConnector_disjoint h₁₂ <;> linarith [Real.pi_pos]
  have hq₂₃ : Disjoint (range q₂) (range q₃) := by
    apply annularConnector_disjoint h₂₃ <;> linarith [Real.pi_pos]
  have hfg₀ : (Circle.exp a₀ : ℂ) ∉ range g := by
    exact fun hm => Set.disjoint_left.mp hfg f.source_mem_range hm
  have hfg₂ : (Circle.exp a₂ : ℂ) ∉ range g := by
    exact fun hm => Set.disjoint_left.mp hfg f.target_mem_range hm
  have hgf₁ : (Circle.exp a₁ : ℂ) ∉ range f := by
    exact fun hm => Set.disjoint_left.mp hfg hm g.source_mem_range
  have hgf₃ : (Circle.exp a₃ : ℂ) ∉ range f := by
    exact fun hm => Set.disjoint_left.mp hfg hm g.target_mem_range
  have hf' : ∀ z ∈ range f, ‖z‖ ≤ 1 := by rintro z ⟨s,rfl⟩; exact hf s
  have hg' : ∀ z ∈ range g, ‖z‖ ≤ 1 := by rintro z ⟨s,rfl⟩; exact hg s
  have hq₀g := annularConnector_disjoint_disk (b := -π) hg' hfg₀
  have hq₂g := annularConnector_disjoint_disk (b := 0) hg' hfg₂
  have hfq₁ := (annularConnector_disjoint_disk (b := -π/2) hf' hgf₁).symm
  have hfq₃ := (annularConnector_disjoint_disk (b := π/2) hf' hgf₃).symm
  let F := q₀.symm.trans (f.trans q₂)
  let G := q₁.symm.trans (g.trans q₃)
  have hFG : Disjoint (range F) (range G) := by
    simp only [F,G,Path.trans_range,Path.symm_range,
      Set.disjoint_union_left,Set.disjoint_union_right]
    exact ⟨⟨hq₀₁,hfq₁,hq₂₁⟩,⟨hq₀g,hfg,hq₂g⟩,hq₀₃,hfq₃,hq₂₃⟩
  let F' : C(unitInterval, ℂ) := ⟨fun s => F s / 2,by fun_prop⟩
  let G' : C(unitInterval, ℂ) := ⟨fun t => G t / 2,by fun_prop⟩
  have hF : ∀ s, ‖F' s‖ ≤ 1 := by
    intro s
    change ‖F s / 2‖ ≤ 1
    rw [norm_div, Complex.norm_ofNat]
    exact (div_le_one (by norm_num)).mpr (annular_extension_bound f hf (-π) 0 s)
  have hG : ∀ s, ‖G' s‖ ≤ 1 := by
    intro s
    change ‖G s / 2‖ ≤ 1
    rw [norm_div, Complex.norm_ofNat]
    exact (div_le_one (by norm_num)).mpr
      (annular_extension_bound g hg (-π/2) (π/2) s)
  have hF₀ : F' 0 = -1 := by
    change F 0 / 2 = -1
    rw [F.source]
    simp [Circle.coe_exp]
  have hF₁ : F' 1 = 1 := by
    change F 1 / 2 = 1
    rw [F.target]
    simp
  have hG₀ : G' 0 = -Complex.I := by
    change G 0 / 2 = -Complex.I
    rw [G.source]
    simp only [Circle.coe_exp, Complex.ofReal_div, Complex.ofReal_neg,
      Complex.ofReal_ofNat, Complex.exp_neg_pi_div_two_mul_I]
    ring
  have hG₁ : G' 1 = Complex.I := by
    change G 1 / 2 = Complex.I
    rw [G.target]
    simp [Circle.coe_exp, Complex.exp_pi_div_two_mul_I]
  obtain ⟨s,t,hst⟩ := disk_opposite_arcs_meet F' G' hF hG hF₀ hF₁ hG₀ hG₁
  have he : F s = G t := (div_left_inj' (by norm_num : (2 : ℂ) ≠ 0)).mp hst
  exact Set.disjoint_left.mp hFG (Set.mem_range_self s) (he ▸ Set.mem_range_self t)

open Set Real

noncomputable def exteriorToDisk (z : ℂ) : ℂ := star (z⁻¹)

lemma exteriorToDisk_injective : Function.Injective exteriorToDisk := by
  intro z w h
  exact inv_injective (star_injective h)

lemma exteriorToDisk_circle (a : ℝ) : exteriorToDisk (Circle.exp a : ℂ) = Circle.exp a := by
  change star ((Circle.exp a : ℂ)⁻¹) = _
  rw [← Circle.coe_inv, Circle.coe_inv_eq_conj]
  exact star_star _

lemma exteriorToDisk_norm {z : ℂ} (hz : 1 ≤ ‖z‖) : ‖exteriorToDisk z‖ ≤ 1 := by
  simp only [exteriorToDisk, norm_star, norm_inv]
  exact inv_le_one_of_one_le₀ hz

lemma exteriorToDisk_continuous_path {a b : ℂ} (p : Path a b)
    (hp : ∀ t, 1 ≤ ‖p t‖) : Continuous (fun t => exteriorToDisk (p t)) := by
  apply Continuous.star
  exact p.continuous.inv₀ (fun t => by
    intro h
    have := hp t
    norm_num [h] at this)

lemma exterior_cyclic_arcs_meet (a₀ a₁ a₂ a₃ : ℝ)
    (h₀₁ : a₀ < a₁) (h₁₂ : a₁ < a₂) (h₂₃ : a₂ < a₃)
    (hspan : a₃ < a₀ + 2 * π)
    (f : Path (Circle.exp a₀ : ℂ) (Circle.exp a₂ : ℂ))
    (g : Path (Circle.exp a₁ : ℂ) (Circle.exp a₃ : ℂ))
    (hf : ∀ s, 1 ≤ ‖f s‖) (hg : ∀ s, 1 ≤ ‖g s‖) :
    ∃ s t, f s = g t := by
  let F : Path (Circle.exp a₀ : ℂ) (Circle.exp a₂ : ℂ) :=
    ⟨⟨fun s => exteriorToDisk (f s), exteriorToDisk_continuous_path f hf⟩,
      by change exteriorToDisk (f 0) = _; rw [f.source, exteriorToDisk_circle], by change exteriorToDisk (f 1) = _; rw [f.target, exteriorToDisk_circle]⟩
  let G : Path (Circle.exp a₁ : ℂ) (Circle.exp a₃ : ℂ) :=
    ⟨⟨fun s => exteriorToDisk (g s), exteriorToDisk_continuous_path g hg⟩,
      by change exteriorToDisk (g 0) = _; rw [g.source, exteriorToDisk_circle], by change exteriorToDisk (g 1) = _; rw [g.target, exteriorToDisk_circle]⟩
  obtain ⟨s,t,h⟩ := disk_cyclic_arcs_meet a₀ a₁ a₂ a₃ h₀₁ h₁₂ h₂₃ hspan F G
    (fun s => exteriorToDisk_norm (hf s)) (fun t => exteriorToDisk_norm (hg t))
  exact ⟨s,t,exteriorToDisk_injective h⟩

lemma circle_exp_arg {z : ℂ} (hz : ‖z‖ = 1) : (Circle.exp (Complex.arg z) : ℂ) = z := by
  simpa only [Circle.coe_exp, hz, Complex.ofReal_one, one_mul]
    using Complex.norm_mul_exp_arg_mul_I z
open Set

lemma PolygonallyJoined.exists_path {S : Set ℂ} {x y : ℂ}
    (h : PolygonallyJoined S x y) (hx : x∈S) :
    ∃ p : Path x y, range p ⊆ S := by
  induction h with
  | refl => exact ⟨Path.refl x,by rintro z ⟨t,rfl⟩; exact hx⟩
  | @tail y z h hz ih =>
    obtain ⟨p,hp⟩ := ih
    exact ⟨p.trans (Path.segment y z),by rw [Path.trans_range,Path.range_segment]; exact union_subset hp hz⟩

end PlaneDrawing

open OMA.S_opg_domination_in_plane_triangulations
namespace PlaneDrawing
open Set
variable {V : Type} {G : SimpleGraph V}

/- Pass between unoriented edges in the statement and oriented paths.
   The reverse construction also permits an extra polygonal connection. -/
lemma toDrawing (hp : IsPlanar G) : Nonempty (Drawing G) := by
  obtain ⟨p, a, ip, ia, ends, hv, hd⟩ := hp
  let e := Complex.equivRealProdCLM.symm
  have orient (u v : V) (h : G.Adj u v) :
      ∃ f : unitInterval → unitInterval, Continuous f ∧ Function.Injective f ∧
        (∀ t : unitInterval, (t : ℝ) ∈ Ioo 0 1 → (f t : ℝ) ∈ Ioo 0 1) ∧
        a ⟨s(u,v), h⟩ (f 0) = p u ∧ a ⟨s(u,v), h⟩ (f 1) = p v := by
    have he := ends ⟨s(u,v), h⟩
    rw [Sym2.map_mk, Sym2.eq_iff] at he
    rcases he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact ⟨id, continuous_id, Function.injective_id, fun _ h => h, h₁.symm, h₂.symm⟩
    · refine ⟨unitInterval.symm, by fun_prop, unitInterval.symm_involutive.injective,
        ?_, by simpa using h₁.symm, by simpa using h₂.symm⟩
      rintro t ⟨ht,ht'⟩
      change 0 < 1 - (t : ℝ) ∧ 1 - (t : ℝ) < 1
      constructor <;> linarith
  choose f cf fi fm f0 f1 using orient
  refine ⟨⟨e ∘ p, e.injective.comp ip, fun u v h =>
    ⟨⟨fun t => e (a ⟨s(u,v), h⟩ (f u v h t)),
      e.continuous.comp ((a _).continuous.comp (cf u v h))⟩,
      congrArg e (f0 u v h), congrArg e (f1 u v h)⟩,
    fun u v h => e.injective.comp ((ia ⟨s(u,v),h⟩).comp (fi u v h)), ?_, ?_⟩⟩
  · intro u v h t w h1 h2 he
    exact hv _ _ (fm u v h t ⟨h1,h2⟩) w (e.injective he)
  · intro u v h x y k s t h1 h2 h3 h4 he
    apply Sym2.eq_iff.mp
    by_contra hn
    exact hd ⟨s(u,v),h⟩ ⟨s(x,y),k⟩ (fun hh => hn (congrArg Subtype.val hh))
      _ _ (fm u v h s ⟨h1,h2⟩) (fm x y k t ⟨h3,h4⟩) (e.injective he)

lemma join_inj {x y z : ℂ} {p : Path x y} {q : Path y z}
    (hp : Function.Injective p) (hq : Function.Injective q)
    (meet : ∀ w ∈ range p, w ∈ range q → w = y) : Function.Injective (p.trans q) := by
  have aux (a b : unitInterval) (h : p a = q b) : (b : ℝ) = 0 := by
    have h' := meet (q b) ⟨a,h⟩ ⟨b,rfl⟩
    rw [hq (h'.trans q.source.symm)]
    rfl
  intro s t he
  rw [Path.trans_apply, Path.trans_apply] at he
  apply Subtype.ext
  split_ifs at he with hs ht ht
  · have hh := congrArg Subtype.val (hp he)
    dsimp at hh
    linarith
  · have hh := aux _ _ he
    dsimp at hh
    linarith
  · have hh := aux _ _ he.symm
    dsimp at hh
    linarith
  · have hh := congrArg Subtype.val (hq he)
    dsimp at hh
    linarith

lemma SegmentChain.arc {S : Set ℂ} {x y : ℂ} {n : ℕ}
    (P : SegmentChain S x y (n+1)) (hs : P.IsSimple) :
    ∃ p : Path x y, Function.Injective p ∧ range p = P.trace := by
  induction n generalizing x with
  | zero =>
    have h := P.first_ne hs
    rw [show P.vertex 1 = y from P.finish] at h
    refine ⟨Path.segment x y, Path.segment_injective_of_ne h.symm, ?_⟩
    rw [Path.range_segment, P.tail_trace]
    have hx : P.tail.trace = {P.vertex 1} := by simp [SegmentChain.trace]
    rw [hx, show P.vertex 1 = y from P.finish, union_eq_self_of_subset_right
      (singleton_subset_iff.mpr (right_mem_segment ℝ x y))]
  | succ n ih =>
    obtain ⟨p,hp,rp⟩ := ih P.tail (P.tail_simple hs)
    refine ⟨(Path.segment x (P.vertex 1)).trans p, join_inj
      (Path.segment_injective_of_ne (P.first_ne hs).symm) hp ?_, ?_⟩
    · rw [Path.range_segment,rp]
      exact fun _ ha hb => P.head_tail_intersection hs ha hb
    · rw [Path.trans_range,Path.range_segment,rp,P.tail_trace]

lemma planar_of_regions (p : V → ℂ) (ip : Function.Injective p) (R : V → V → Set ℂ)
    (join : ∀ u v, G.Adj u v → PolygonallyJoined (R u v) (p u) (p v))
    (vert : ∀ u v, G.Adj u v → ∀ w, p w ∈ R u v → w = u ∨ w = v)
    (meet : ∀ u v w x, G.Adj u v → G.Adj w x → s(u,v) ≠ s(w,x) →
      ∀ z, z ∈ R u v → z ∈ R w x → z ∈ range p) : IsPlanar G := by
  classical
  have pick (d : G.edgeSet) : ∃ u v, G.Adj u v ∧ d.val = s(u,v) := by
    rcases d with ⟨d,hd⟩
    induction d using Sym2.inductionOn with
    | _ u v => exact ⟨u,v,hd,rfl⟩
  choose u v h he using pick
  have arc (d : G.edgeSet) : ∃ q : Path (p (u d)) (p (v d)),
      Function.Injective q ∧ range q ⊆ R (u d) (v d) := by
    obtain ⟨n,P,hs⟩ := (join _ _ (h d)).exists_simple_segmentChain
    cases n with
    | zero => exact ((h d).ne (ip (P.start.symm.trans P.finish))).elim
    | succ n =>
      obtain ⟨q,hq,heq⟩ := P.arc hs
      exact ⟨q,hq,heq.subset.trans (P.trace_subset (by
        simpa [P.start] using P.segment_mem 0 (by omega) (left_mem_segment ℝ _ _)))⟩
  choose q iq rq using arc
  have avoid (d : G.edgeSet) (t : unitInterval) (ht : (t : ℝ) ∈ Ioo 0 1) :
      q d t ∉ range p := by
    rintro ⟨w, hw⟩
    rcases vert _ _ (h d) w (hw.symm ▸ rq d (mem_range_self t)) with rfl|rfl
    · exact ht.1.ne (congrArg Subtype.val (iq d ((q d).source.trans hw)))
    · exact ht.2.ne' (congrArg Subtype.val (iq d ((q d).target.trans hw)))
  let e := Complex.equivRealProdCLM
  refine ⟨e ∘ p, fun d => ⟨e ∘ q d, e.continuous.comp (q d).continuous⟩,
    e.injective.comp ip, fun d => e.injective.comp (iq d), ?_, ?_, ?_⟩
  · intro d
    rw [he d, Sym2.map_mk]
    simp
  · intro d t ht w hw
    exact avoid d t ht ⟨w, (e.injective hw).symm⟩
  · intro d f hne a b ha hb hab
    apply avoid d a ha
    apply meet _ _ _ _ (h d) (h f) (fun h' => hne (Subtype.ext
      ((he d).trans (h'.trans (he f).symm)))) _ (rq d (mem_range_self a))
    rw [show q d a = q f b from e.injective hab]
    exact rq f (mem_range_self b)

namespace PLDrawing
variable [LinearOrder V] (P : PLDrawing G)

def free : Set ℂ := (P.carrier univ)ᶜ

lemma addable (ht : IsTriangulation G) {a b : V} (hne : a ≠ b)
    (hj : PolygonallyJoined (insert (P.point a) (insert (P.point b) P.free))
      (P.point a) (P.point b)) : G.Adj a b := by
  classical
  by_contra hn
  apply ht.2 a b hne hn
  let S := insert (P.point a) (insert (P.point b) P.free)
  let R (u v : V) := if G.Adj u v then P.region u v else S
  have split (u v : V) (h : (G ⊔ SimpleGraph.edge a b).Adj u v) :
      (G.Adj u v ∧ R u v = P.region u v) ∨
      (s(u,v) = s(a,b) ∧ R u v = S) := by
    by_cases hu : G.Adj u v
    · exact Or.inl ⟨hu, if_pos hu⟩
    · exact Or.inr ⟨Sym2.eq_iff.mpr ((SimpleGraph.edge_adj _ _ _ _).mp
        (Or.resolve_left h hu)).1, if_neg hu⟩
  have aux (z : ℂ) (hz : z ∈ S) (hc : z ∈ P.carrier univ) :
      z = P.point a ∨ z = P.point b := by
    rcases hz with h|h|h
    · exact .inl h
    · exact .inr h
    · exact (h hc).elim
  have inter (u v : V) (z : ℂ) (hz : z ∈ S) (hv : z ∈ P.region u v) :
      z ∈ range P.point := by
    rcases aux z hz (P.region_mem_carrier (mem_univ _) (mem_univ _) hv) with rfl|rfl
    all_goals exact mem_range_self _
  refine planar_of_regions P.point P.point_injective R ?_ ?_ ?_
  · intro u v h
    rcases split u v h with ⟨hu,he⟩|⟨hu,he⟩ <;> rw [he]
    · exact P.region_joined _ _ hu
    · rcases Sym2.eq_iff.mp hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hj
      · exact hj.symm
  · intro u v h w hw
    rcases split u v h with ⟨hu,he⟩|⟨hu,he⟩ <;> rw [he] at hw
    · exact P.region_vertex _ _ hu w hw
    · have hh := (aux _ hw (P.point_mem_carrier (mem_univ _))).imp
        (fun hh => P.point_injective hh) (fun hh => P.point_injective hh)
      rcases Sym2.eq_iff.mp hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hh
      · exact hh.symm
  · intro u v w x h k he z hz hw
    rcases split u v h with ⟨hu,eu⟩|⟨hu,eu⟩ <;>
      rcases split w x k with ⟨hv,ev⟩|⟨hv,ev⟩ <;> rw [eu] at hz <;> rw [ev] at hw
    · rcases (P.region_intersect u v w x hu hv (mt Sym2.eq_iff.mpr he) hz hw).1 with rfl|rfl
      all_goals exact mem_range_self _
    · exact inter _ _ _ hw hz
    · exact inter _ _ _ hz hw
    · exact (he (hu.trans hv.symm)).elim

end PLDrawing

open Metric Filter
open scoped Topology

lemma radial_unique {x a b c : ℂ} (hb : b ∈ segment ℝ x a)
    (hc : c ∈ segment ℝ x a) (he : dist b x = dist c x) : b = c := by
  by_cases ha : x = a
  · simp [← ha] at hb hc
    exact hb.trans hc.symm
  rw [segment_eq_image_lineMap] at hb hc
  obtain ⟨u,hu,rfl⟩ := hb
  obtain ⟨v,hv,rfl⟩ := hc
  rw [dist_lineMap_left, dist_lineMap_left, Real.norm_of_nonneg hu.1,
    Real.norm_of_nonneg hv.1] at he
  rw [mul_right_cancel₀ (dist_ne_zero.mpr ha) he]

def OneRay (x : ℂ) (A : Set ℂ) : Prop :=
  ∃ a : ℂ, a ≠ x ∧ segment ℝ x a ⊆ A ∧
    ∀ᶠ y in 𝓝 x, y ∈ A → y ∈ segment ℝ x a

lemma chain_rays {S : Set ℂ} {x y : ℂ} {n : ℕ} (P : SegmentChain S x y (n+1))
    (hs : P.IsSimple) :
    OneRay x P.trace ∧ OneRay y P.trace ∧
    ∀ z ∈ P.trace, ∃ a b : ℂ, ∀ᶠ w in 𝓝 z,
      w ∈ P.trace → w ∈ segment ℝ z a ∪ segment ℝ z b := by
  have first : OneRay x P.trace := by
    refine ⟨P.vertex 1, P.first_ne hs, by rw [P.tail_trace]; exact subset_union_left, ?_⟩
    filter_upwards [P.tail.trace_compact.isClosed.isOpen_compl.mem_nhds (P.start_not_tail hs)]
      with w hw h
    exact (P.tail_trace ▸ h : w ∈ segment ℝ x (P.vertex 1) ∪ P.tail.trace).resolve_right hw
  have split (a b z : ℂ) (hz : z ∈ segment ℝ a b) :
      segment ℝ a b ⊆ segment ℝ z a ∪ segment ℝ z b := by
    rw [segment_symm ℝ z a]
    exact collinear_segment_union (mem_segment_iff_wbtw.mp hz).collinear
  refine ⟨first, ?_⟩
  clear first
  induction n generalizing x with
  | zero =>
    have h : P.trace = segment ℝ x y := by
      have hx : P.tail.trace = {P.vertex 1} := by simp [SegmentChain.trace]
      rw [P.tail_trace, hx, show P.vertex 1 = y from P.finish, union_eq_self_of_subset_right
        (singleton_subset_iff.mpr (right_mem_segment ℝ x y))]
    rw [h]
    have hn := (P.first_ne hs).symm
    rw [show P.vertex 1 = y from P.finish] at hn
    refine ⟨⟨x,hn, by rw [segment_symm], Eventually.of_forall fun w hw => ?_⟩,
      fun z hz => ⟨x,y,Eventually.of_forall fun _ h => split x y z hz h⟩⟩
    rwa [segment_symm]
  | succ n ih =>
    have ho : IsOpen (segment ℝ x (P.vertex 1))ᶜ := (compact_segment_complex _ _).isClosed.isOpen_compl
    obtain ⟨⟨a,ha,asub,ah⟩,rest⟩ := ih P.tail (P.tail_simple hs)
    rw [P.tail_trace]
    constructor
    · refine ⟨a,ha,asub.trans subset_union_right,?_⟩
      filter_upwards [ho.mem_nhds (P.finish_not_first hs), ah] with w hw hw' h
      exact hw' (h.resolve_left hw)
    intro z hz
    by_cases hl : z ∈ segment ℝ x (P.vertex 1)
    · by_cases hr : z ∈ P.tail.trace
      · have he := P.head_tail_intersection hs hl hr
        subst z
        have ht : OneRay (P.vertex 1) P.tail.trace := by
          refine ⟨P.tail.vertex 1, P.tail.first_ne (P.tail_simple hs), ?_, ?_⟩
          · rw [P.tail.tail_trace]; exact subset_union_left
          · filter_upwards [P.tail.tail.trace_compact.isClosed.isOpen_compl.mem_nhds
              (P.tail.start_not_tail (P.tail_simple hs))] with w hw h
            rw [P.tail.tail_trace] at h
            exact h.resolve_right hw
        obtain ⟨b,_,_,hb⟩ := ht
        refine ⟨x,b,?_⟩
        filter_upwards [hb] with w hw h
        rw [segment_symm ℝ (P.vertex 1) x]
        exact h.imp_right hw
      · refine ⟨x,P.vertex 1,?_⟩
        filter_upwards [P.tail.trace_compact.isClosed.isOpen_compl.mem_nhds hr] with w hw h
        exact split x _ _ hl (h.resolve_right hw)
    · obtain ⟨b,c,hbc⟩ := rest z (hz.resolve_left hl)
      refine ⟨b,c,?_⟩
      filter_upwards [ho.mem_nhds hl,hbc] with w hw hw' h
      exact hw' (h.resolve_left hw)

open Real

noncomputable def around (x : ℂ) (r t : ℝ) : ℂ :=
  x + r • (Circle.exp t : ℂ)

lemma around_dist (x : ℂ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    dist (around x r t) x = r := by
  simp [around,dist_eq_norm,abs_of_pos hr]

lemma around_surj {x y : ℂ} {r : ℝ} (hr : 0 < r) (hy : dist y x = r) :
    ∃ t ∈ Ioc (-π) π, around x r t = y := by
  let z := r⁻¹ • (y - x)
  have hz : ‖z‖ = 1 := by
    rw [dist_eq_norm] at hy
    simp [z,hy,abs_of_pos hr,hr.ne']
  refine ⟨z.arg, ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩,?_⟩
  rw [around, circle_exp_arg hz, show z = r⁻¹ • (y - x) from rfl, smul_inv_smul₀ hr.ne',add_sub_cancel]

lemma around_inj {x : ℂ} {r a b : ℝ} (hr : 0 < r)
    (hb : b - a ≤ 2*π) : InjOn (around x r) (Ioc a b) := by
  intro t ht u hu he
  exact Circle.exp_injOn_Ioc hb ht hu (Subtype.ext
    (smul_right_injective ℂ hr.ne' (add_left_cancel he)))

lemma circle_cut {x y : ℂ} {r : ℝ} (hr : 0 < r) (hy : dist y x = r) :
    IsPreconnected (sphere x r \ {y}) := by
  obtain ⟨a,⟨ha,ha'⟩,rfl⟩ := around_surj hr hy
  have eq : around x r '' Ioo a (a + 2*π) = sphere x r \ {around x r a} := by
    ext z
    constructor
    · rintro ⟨t,⟨ht,ht'⟩,rfl⟩
      refine ⟨around_dist _ hr _,?_⟩
      intro he
      have h := around_inj (x:=x) (a:=a) (b:=a+2*π) hr (by linarith)
      have hh : around x r (a+2*π) = around x r a := by rw [around,Circle.exp_add_two_pi]; rfl
      exact ht'.ne (h ⟨ht,ht'.le⟩ ⟨by linarith,le_rfl⟩ ((mem_singleton_iff.mp he).trans hh.symm))
    · rintro ⟨hs,hn⟩
      obtain ⟨b,⟨hb,hb'⟩,rfl⟩ := around_surj hr (mem_sphere.mp hs)
      have hne : b ≠ a := fun he => hn (by rw [he]; rfl)
      rcases lt_or_gt_of_ne hne with h|h
      · exact ⟨b+2*π,⟨by linarith, by linarith⟩,by rw [around,Circle.exp_add_two_pi];rfl⟩
      · exact ⟨b,⟨h,by linarith⟩,rfl⟩
  rw [← eq]
  exact isPreconnected_Ioo.image _ (by unfold around; fun_prop)

/- A circle that meets the open set and its exterior must meet the
   boundary in at least two points, since a punctured circle is connected. -/
lemma fill_circle {x : ℂ} {r : ℝ} (hr : 0 < r) {U : Set ℂ} (ho : IsOpen U)
    (hm : ∃ z ∈ U, dist z x = r) {y : ℂ} (hy : dist y x = r) (hyu : y ∉ U)
    (h : ∀ z ∈ closure U, z ∉ U → dist z x = r → z ≠ y → ∀ w ∈ closure U,
      w ∉ U → dist w x = r → w ≠ y → z = w) : y ∈ closure U := by
  by_contra hn
  obtain ⟨z,hz,hzx⟩ := hm
  have bad (A : Set ℂ) (hc : IsPreconnected A) (hza : z ∈ A) (hya : y ∈ A) :
      ∃ w ∈ A, w ∈ closure U ∧ w ∉ U := by
    by_contra! he
    exact hyu (hc.subset_of_closure_inter_subset ho ⟨z,hza,hz⟩
      (fun w hw => he w hw.2 hw.1) hya)
  obtain ⟨w,hw,hwu,hwn⟩ := bad (sphere x r)
    (isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) x r) hzx hy
  have hwy : w ≠ y := by rintro rfl; contradiction
  obtain ⟨v,⟨hv,hvw⟩,hvu,hvn⟩ := bad _ (circle_cut hr hw)
    ⟨hzx,fun hh => hwn ((mem_singleton_iff.mp hh) ▸ hz)⟩ ⟨hy,hwy.symm⟩
  exact hvw (h v hvu hvn hv (by rintro rfl; contradiction) w hwu hwn hw hwy)

namespace PLDrawing
variable [LinearOrder V] [Fintype V] (P : PLDrawing G)

lemma near_carrier (x : ℂ) :
    ∀ᶠ y in 𝓝 x, y ∈ P.carrier univ →
      y = x ∨ ∃ u v, x ∈ P.region u v ∧ y ∈ P.region u v := by
  have close (s : Set ℂ) (hs : IsClosed s) : ∀ᶠ y in 𝓝 x, y ∈ s → x ∈ s := by
    by_cases h : x ∈ s
    · exact Eventually.of_forall fun _ _ => h
    filter_upwards [hs.isOpen_compl.mem_nhds h] with y hy h'
    exact (hy h').elim
  have h1 : ∀ᶠ y in 𝓝 x, ∀ u, y ∈ ({P.point u} : Set ℂ) → x ∈ ({P.point u} : Set ℂ) :=
    eventually_all.mpr fun u => close _ isClosed_singleton
  have h2 : ∀ᶠ y in 𝓝 x, ∀ u v, y ∈ P.region u v → x ∈ P.region u v :=
    eventually_all.mpr fun u => eventually_all.mpr fun v => close _ (P.region_compact u v).isClosed
  filter_upwards [h1,h2] with y hv he h
  rcases h with h|h
  · obtain ⟨u,hu⟩ := mem_iUnion.mp h
    exact .inl ((mem_singleton_iff.mp hu).trans (mem_singleton_iff.mp (hv _ hu)).symm)
  · obtain ⟨u,hu⟩ := mem_iUnion.mp h
    obtain ⟨v,hw⟩ := mem_iUnion.mp hu
    exact .inr ⟨u,v,he _ _ hw,hw⟩

lemma near_edge {u v : V} {x : ℂ} (hx : x ∈ P.region u v)
    (hu : x ≠ P.point u) (hv : x ≠ P.point v) :
    ∃ a b : ℂ, ∀ᶠ y in 𝓝 x, y ∈ P.carrier univ →
      y ∈ segment ℝ x a ∪ segment ℝ x b := by
  have h := P.region_adj hx
  obtain ⟨a,b,hab⟩ : ∃ a b : ℂ, ∀ᶠ y in 𝓝 x, y ∈ P.region u v →
      y ∈ segment ℝ x a ∪ segment ℝ x b := by
    rw [P.region_eq _ _ h] at hx ⊢
    have aux {a b : ℂ} {n} (Q : SegmentChain univ a b n) (hh : Q.IsSimple) (hne : a ≠ b)
        (hx : x ∈ Q.trace) : ∃ s t : ℂ, ∀ᶠ y in 𝓝 x, y ∈ Q.trace →
        y ∈ segment ℝ x s ∪ segment ℝ x t := by
      cases n with
      | zero => exact (hne (Q.start.symm.trans Q.finish)).elim
      | succ n => exact (chain_rays Q hh).2.2 x hx
    exact aux _ (P.simple _) (P.point_injective.ne (forward u v h).val.adj.ne) hx
  refine ⟨a,b,?_⟩
  filter_upwards [P.near_carrier x, hab] with y hy hw hm
  apply hw
  rcases hy hm with rfl|⟨w,t,hx',hy'⟩
  · exact hx
  by_cases he : (u=w ∧ v=t) ∨ (u=t ∧ v=w)
  · rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hy'
    · rwa [P.region_symm]
  exact ((P.region_intersect _ _ _ _ h (P.region_adj hx') he hx hx').1.elim hu hv).elim

lemma free_open : IsOpen P.free := (P.carrier_compact univ).isClosed.isOpen_compl

lemma rim {p x : ℂ} (hx : x ∈ closure (pathComponentIn P.free p))
    (hn : x ∉ pathComponentIn P.free p) : x ∈ P.carrier univ := by
  by_contra h
  obtain ⟨w,hw,hw'⟩ := (closure_inter_open_nonempty_iff
    (P.free_open.pathComponentIn x)).mp ⟨x,hx,mem_pathComponentIn_self h⟩
  exact hn (JoinedIn.trans hw (JoinedIn.symm hw'))

/- In the interior of a simple polygonal edge there are at most two
   local rays, even at a bend. Every sufficiently small circle must meet
   the incident face. Both intersections with the drawing therefore
   belong to the closure of that face. -/
lemma spread {p u v x} (hx : x ∈ P.region u v)
    (hu : x ≠ P.point u) (hv : x ≠ P.point v)
    (hc : x ∈ closure (pathComponentIn P.free p)) :
    ∀ᶠ y in 𝓝 x, y ∈ P.carrier univ → y ∈ closure (pathComponentIn P.free p) := by
  let U := pathComponentIn P.free p
  have nx : x ∉ U := fun h =>
    (pathComponentIn_subset h) (P.region_mem_carrier (mem_univ _) (mem_univ _) hx)
  obtain ⟨z,hz,_⟩ := Metric.mem_closure_iff.mp hc 1 one_pos
  have dz := dist_pos.mpr (show z ≠ x by rintro rfl; contradiction)
  obtain ⟨a,b,h⟩ := P.near_edge hx hu hv
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [ball_mem_nhds x hδ,ball_mem_nhds x dz] with y hy hy' hcy
  by_cases he : y = x
  · rwa [he]
  have hr := dist_pos.mpr he
  have hU : IsPreconnected U := (isPathConnected_pathComponentIn (JoinedIn.source_mem hz)).isConnected.isPreconnected
  obtain ⟨z',hz',hd⟩ := Metric.mem_closure_iff.mp hc _ hr
  have hm := hU.intermediate_value hz' hz (f:=fun w => dist w x)
    (by fun_prop) (show dist y x ∈ Icc (dist z' x) (dist z x) from
      ⟨(by rw [dist_comm]; exact hd.le), le_of_lt hy'⟩)
  refine fill_circle hr (P.free_open.pathComponentIn p) hm rfl
    (fun h' => pathComponentIn_subset h' hcy) ?_
  intro i hi ni di iy j hj nj dj jy
  have h1 := hδ' (show dist i x < δ by rw [di];exact hy) (P.rim hi ni)
  have h2 := hδ' (show dist j x < δ by rw [dj];exact hy) (P.rim hj nj)
  rcases hδ' hy hcy with h3|h3
  · exact radial_unique (h1.resolve_left fun h => iy (radial_unique h h3 di))
      (h2.resolve_left fun h => jy (radial_unique h h3 dj)) (di.trans dj.symm)
  · exact radial_unique (h1.resolve_right fun h => iy (radial_unique h h3 di))
      (h2.resolve_right fun h => jy (radial_unique h h3 dj)) (di.trans dj.symm)

omit [Fintype V] in
lemma edge_data {u v : V} (h : G.Adj u v) :
    OneRay (P.point u) (P.region u v) ∧
    ∃ q : Path (P.point u) (P.point v), Function.Injective q ∧ range q = P.region u v := by
  have aux {a b : ℂ} {n} (C : SegmentChain univ a b n) (hs : C.IsSimple) (hn : a ≠ b) :
      OneRay a C.trace ∧ OneRay b C.trace ∧
      ∃ q : Path a b, Function.Injective q ∧ range q = C.trace := by
    cases n with
    | zero => exact (hn (C.start.symm.trans C.finish)).elim
    | succ n => exact ⟨(chain_rays C hs).1, (chain_rays C hs).2.1, C.arc hs⟩
  rw [P.region_eq _ _ h]
  let d := forward u v h
  obtain ⟨l,r,q,iq,rq⟩ := aux (P.chain d) (P.simple d) (P.point_injective.ne d.val.adj.ne)
  rcases forward_endpoints u v h with hh|hh
  · refine ⟨by simpa only [d,hh.1] using l, q.cast (congrArg P.point hh.1.symm)
      (congrArg P.point hh.2.symm),iq,rq⟩
  · refine ⟨by simpa only [d,hh.2] using r, q.symm.cast (congrArg P.point hh.2.symm)
      (congrArg P.point hh.1.symm),iq.comp unitInterval.symm_involutive.injective,?_⟩
    exact q.symm_range.trans rq

/- Incidence with the face is now both open and closed along the
   interior of the edge. Taking the closure recovers its endpoints. -/
lemma touches {u v : V} {p x : ℂ} (hx : x ∈ P.region u v)
    (hu : x ≠ P.point u) (hv : x ≠ P.point v)
    (hc : x ∈ closure (pathComponentIn P.free p)) :
    P.region u v ⊆ closure (pathComponentIn P.free p) := by
  let A := P.region u v \ {P.point u,P.point v}
  let B := closure (pathComponentIn P.free p)
  obtain ⟨q,iq,rq⟩ := (P.edge_data (P.region_adj hx)).2
  have eq : q '' Ioo 0 1 = A := by
    ext y
    constructor
    · rintro ⟨t,⟨ht,ht'⟩,rfl⟩
      refine ⟨rq ▸ mem_range_self _, ?_⟩
      rintro (h|h)
      · exact ht.ne' (iq (h.trans q.source.symm))
      · exact ht'.ne (iq ((mem_singleton_iff.mp h).trans q.target.symm))
    · rintro ⟨hy,hn⟩
      rw [← rq] at hy
      obtain ⟨t,rfl⟩ := hy
      exact ⟨t,⟨lt_of_le_of_ne (show 0 ≤ t from bot_le) (fun h => hn
        (.inl (by rw [← h,q.source]))), lt_of_le_of_ne (show t ≤ 1 from le_top)
          (fun h => hn (.inr (by rw [h,q.target];rfl)))⟩,rfl⟩
  have con : IsPreconnected A := eq ▸ isPreconnected_Ioo.image _ q.continuous.continuousOn
  have hA : A ⊆ B := by
    intro y hy
    suffices x ∈ B ↔ y ∈ B from this.mp hc
    refine con.induction₂ (fun z w => z ∈ B ↔ w ∈ B) ?_
      (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) ⟨hx,by simp [hu,hv]⟩ hy
    intro z hz
    by_cases h : z ∈ B
    · have hh := P.spread hz.1 (fun e => hz.2 (.inl e)) (fun e => hz.2 (.inr e)) h
      filter_upwards [hh.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w hw hw'
      exact iff_of_true h (hw (P.region_mem_carrier (mem_univ _) (mem_univ _) hw'.1))
    · filter_upwards [mem_nhdsWithin_of_mem_nhds
        (isClosed_closure.isOpen_compl.mem_nhds h)] with w hw
      exact iff_of_false h hw
  rw [← rq]
  rintro _ ⟨t,rfl⟩
  apply closure_minimal hA isClosed_closure
  rw [← eq]
  apply mem_closure_image q.continuous.continuousAt
  rw [closure_Ioo (by exact zero_ne_one)]
  exact ⟨bot_le,le_top⟩

lemma rays (u : V) :
    ∀ᶠ z in 𝓝 (P.point u), z ∈ P.carrier univ → z ≠ P.point u →
      ∃ v, G.Adj u v ∧ z ∈ P.region u v := by
  filter_upwards [P.near_carrier (P.point u)] with z hz h hn
  obtain ⟨v,w,hv,hw⟩ := (hz h).resolve_left hn
  rcases P.region_vertex _ _ (P.region_adj hv) _ hv with rfl|rfl
  · exact ⟨w,P.region_adj hv,hw⟩
  · rw [P.region_symm] at hw
    exact ⟨v,P.region_adj hw,hw⟩

lemma can_reach {p : ℂ} {u : V} (h : P.point u ∈ closure (pathComponentIn P.free p)) :
    PolygonallyJoined (insert (P.point u) P.free) (P.point u) p := by
  have aux (v : G.neighborSet u) : ∀ᶠ z in 𝓝 (P.point u), z ∈ P.free →
      ∀ w ∈ segment ℝ (P.point u) z, w ∈ P.region u v.val → w = P.point u := by
    obtain ⟨a,ha,hs,he⟩ := (P.edge_data v.property).1
    obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp he
    have da := dist_pos.mpr ha
    filter_upwards [ball_mem_nhds _ hδ,ball_mem_nhds _ da] with z hz hz' hf w hw hwr
    have h₁ := radial_segment_dist_le (show 0 ≤ dist z (P.point u) from dist_nonneg) rfl hw
    have h₂ := hδ' (lt_of_le_of_lt h₁ hz) hwr
    have hn : z ≠ P.point u := fun e => hf (e.symm ▸ P.point_mem_carrier (mem_univ _))
    have dz := dist_pos.mpr hn
    have hv : dist z (P.point u) ∈ Icc (dist (P.point u) (P.point u)) (dist a (P.point u)) :=
      ⟨by simp,le_of_lt hz'⟩
    obtain ⟨b,hb,db⟩ := (convex_segment (𝕜:=ℝ) (P.point u) a).isPreconnected.intermediate_value
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) (f:=fun t => dist t (P.point u))
      (by fun_prop) hv
    have nb : z ≠ b := fun e => hf (P.region_mem_carrier (mem_univ _) (mem_univ _)
      (hs (e.symm ▸ hb)))
    have hwb : w ∈ segment ℝ (P.point u) b := by
      obtain ⟨c,hc,dc⟩ := (convex_segment (𝕜:=ℝ) (P.point u) b).isPreconnected.intermediate_value
        (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) (f:=fun t => dist t (P.point u))
        (by fun_prop) (show dist w (P.point u) ∈ _ from
          ⟨by simp, by exact h₁.trans db.ge⟩)
      have hh := (convex_segment (𝕜:=ℝ) (P.point u) a).segment_subset (left_mem_segment ℝ _ _) hb hc
      rwa [radial_unique h₂ hh dc.symm]
    exact radial_heads_intersect dz rfl db nb hw hwb
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp (P.rays u)
  obtain ⟨s,hs,hs'⟩ := Metric.eventually_nhds_iff.mp (eventually_all.mpr aux)
  obtain ⟨z,hz,hd⟩ := Metric.mem_closure_iff.mp h _ (lt_min hr hs)
  rw [dist_comm] at hd
  have hf := pathComponentIn_subset hz
  have seg : segment ℝ (P.point u) z ⊆ insert (P.point u) P.free := by
    intro w hw
    by_cases he : w = P.point u
    · exact .inl he
    right
    intro hcar
    have hw' := radial_segment_dist_le dist_nonneg rfl hw
    obtain ⟨v,hv,hv'⟩ := hr' (lt_of_le_of_lt hw' (lt_min_iff.mp hd).1) hcar he
    exact he (hs' (lt_min_iff.mp hd).2 ⟨v,hv⟩ hf w hw hv')
  obtain ⟨q,hq⟩ := JoinedIn.symm hz
  have hp := polygonallyJoined_of_path P.free_open q (by rintro _ ⟨t,rfl⟩;exact hq t)
  have hseg : PolygonallyJoined (insert (P.point u) P.free) (P.point u) z := .single seg
  exact Relation.ReflTransGen.trans hseg (hp.mono (subset_insert _ _))

lemma cofacial (ht : IsTriangulation G) {p : ℂ} {u v : V} (hne : u ≠ v)
    (hu : P.point u ∈ closure (pathComponentIn P.free p))
    (hv : P.point v ∈ closure (pathComponentIn P.free p)) : G.Adj u v := by
  apply P.addable ht hne
  exact ((P.can_reach hu).mono (insert_subset_insert (subset_insert _ _))).trans
    ((P.can_reach hv).symm.mono (subset_insert _ _))

lemma vertex_on {S : Set V} {x p : ℂ} (hx : x ∈ P.carrier S)
    (hc : x ∈ closure (pathComponentIn P.free p)) :
    ∃ v ∈ S, P.point v ∈ closure (pathComponentIn P.free p) := by
  rcases hx with hx|hx
  · obtain ⟨v,hv⟩ := mem_iUnion.mp hx
    exact ⟨v,v.property,(mem_singleton_iff.mp hv) ▸ hc⟩
  obtain ⟨u,hu⟩ := mem_iUnion.mp hx
  obtain ⟨v,hv⟩ := mem_iUnion.mp hu
  by_cases h : x = P.point u
  · exact ⟨u,u.property,h ▸ hc⟩
  by_cases k : x = P.point v
  · exact ⟨v,v.property,k ▸ hc⟩
  exact ⟨u,u.property,P.touches hv h k hc (P.region_start _ _ (P.region_adj hv))⟩

/- A partition without edges across it splits the compact drawing into
   two disjoint compact sets. A closest pair gives a common face. -/
include P in
lemma cut (ht : IsTriangulation G) (S : Set V)
    (closed : ∀ a ∈ S, ∀ b, G.Adj a b → b ∈ S)
    (a b : V) (ha : a ∈ S) : b ∈ S := by
  by_contra hb
  let A := P.carrier S
  let B := P.carrier Sᶜ
  have dis : Disjoint A B := P.carrier_disjoint disjoint_compl_right
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,hm⟩ := ((P.carrier_compact S).prod (P.carrier_compact Sᶜ)).exists_isMinOn
    ⟨(P.point a,P.point b),P.point_mem_carrier ha,P.point_mem_carrier hb⟩
    (f:=fun t => dist t.1 t.2) (by fun_prop)
  have mn (u v : ℂ) (hu : u ∈ A) (hv : v ∈ B) : dist x y ≤ dist u v :=
    hm (show (u,v) ∈ A ×ˢ B from ⟨hu,hv⟩)
  have pos := dist_pos.mpr (show x ≠ y by rintro rfl;exact disjoint_left.mp dis hx hy)
  let f := (AffineMap.lineMap x y : ℝ → ℂ)
  have cf : Continuous f := by unfold f; fun_prop
  have free_seg : f '' Ioo 0 1 ⊆ P.free := by
    rintro _ ⟨t,⟨ht₁,ht₂⟩,rfl⟩
    have na : f t ∉ A := by
      intro h
      have h' := mn _ _ h hy
      rw [show f t = AffineMap.lineMap x y t from rfl,dist_lineMap_right,Real.norm_of_nonneg (by linarith)] at h'
      nlinarith
    have nb : f t ∉ B := by
      intro h
      have h' := mn _ _ hx h
      rw [show f t = AffineMap.lineMap x y t from rfl,dist_left_lineMap,Real.norm_of_nonneg ht₁.le] at h'
      nlinarith
    rintro (h|h)
    · obtain ⟨u,hu⟩ := mem_iUnion.mp h
      rw [mem_singleton_iff.mp hu] at na nb
      exact nb (P.point_mem_carrier (fun h => na (P.point_mem_carrier h)))
    obtain ⟨u,hu⟩ := mem_iUnion.mp h
    obtain ⟨v,hv⟩ := mem_iUnion.mp hu
    by_cases h : u.val ∈ S
    · exact na (P.region_mem_carrier h (closed _ h _ (P.region_adj hv)) hv)
    · exact nb (P.region_mem_carrier (S:=Sᶜ) h (fun h' => h (closed _ h' _ (P.region_adj hv).symm)) hv)
  obtain ⟨t,ht'⟩ := exists_between (show (0:ℝ) < 1 from zero_lt_one)
  have sub := ((convex_Ioo (0:ℝ) 1).isPathConnected ⟨t,ht'⟩).image cf
  have sub' := sub.subset_pathComponentIn (mem_image_of_mem f ht') free_seg
  have mem (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      f s ∈ closure (pathComponentIn P.free (f t)) := by
    apply closure_mono sub'
    apply mem_closure_image cf.continuousAt
    rwa [closure_Ioo zero_ne_one]
  obtain ⟨u,hu,he⟩ := P.vertex_on hx (p:=f t) (by simpa [f] using mem 0 (by simp))
  obtain ⟨v,hv,hf⟩ := P.vertex_on hy (p:=f t) (by simpa [f] using mem 1 (by simp))
  exact hv (closed _ hu _ (P.cofacial ht (fun he => hv (he ▸ hu)) he hf))

/- A sufficiently small circle meets every incident edge once. Its
   intersection points determine the cyclic order of the neighbors. -/
structure Star (u : V) where
  r : ℝ
  pos : 0 < r
  θ : V → ℝ
  bounds : ∀ v, θ v ∈ Ioc (-π) π
  far : ∀ z ∈ P.carrier {u}ᶜ, r < dist z (P.point u)
  hit : ∀ v, G.Adj u v → around (P.point u) r (θ v) ∈ P.region u v
  unique : ∀ v, G.Adj u v → ∀ z ∈ P.region u v,
    dist z (P.point u) = r → z = around (P.point u) r (θ v)
  cover : ∀ z ∈ P.carrier univ, dist z (P.point u) = r →
    ∃ v, G.Adj u v ∧ z ∈ P.region u v

lemma star_exists (u : V) : Nonempty (P.Star u) := by
  classical
  have aux (v : V) : ∀ᶠ z in 𝓝 (P.point u), ∀ w ∈ P.region u v, z ∈ P.region u v →
      dist w (P.point u) = dist z (P.point u) → w = z := by
    by_cases h : G.Adj u v
    · obtain ⟨a,_,_,he⟩ := (P.edge_data h).1
      obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp he
      filter_upwards [ball_mem_nhds _ hr] with z hz w hw hw' hd
      exact radial_unique (hb (hd.trans_lt hz) hw) (hb hz hw') hd
    · exact Eventually.of_forall fun _ _ hw => (h (P.region_adj hw)).elim
  have hn : P.point u ∉ P.carrier {u}ᶜ := by simp [P.point_carrier_iff]
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp
    (((eventually_all.mpr aux).and (P.rays u)).and
      ((P.carrier_compact _).isClosed.isOpen_compl.eventually_mem hn))
  obtain ⟨r,hr,hr'⟩ := exists_between hδ
  have far (z : ℂ) (hz : z ∈ P.carrier {u}ᶜ) : r < dist z (P.point u) :=
    lt_of_not_ge fun h => (hb (h.trans_lt hr')).2 hz
  have port (v : V) : ∃ a ∈ Ioc (-π) π, G.Adj u v →
      around (P.point u) r a ∈ P.region u v := by
    by_cases h : G.Adj u v
    · obtain ⟨q,_,hq⟩ := (P.edge_data h).2
      have hf := far _ (P.point_mem_carrier (show v ∈ ({u}ᶜ : Set V) from h.ne.symm))
      obtain ⟨z,hz,hz'⟩ := (isPreconnected_range q.continuous).intermediate_value
        (mem_range_self (0:unitInterval)) (mem_range_self (1:unitInterval))
        (f:=fun w => dist w (P.point u)) (by fun_prop)
        (show r ∈ _ from ⟨by simpa using hr.le,by simpa using hf.le⟩)
      obtain ⟨a,ha,ha'⟩ := around_surj hr hz'
      exact ⟨a,ha,fun _ => ha'.symm ▸ hq.subset hz⟩
    · exact ⟨π,⟨by linarith [pi_pos],le_rfl⟩,fun h' => (h h').elim⟩
  choose θ ht hp using port
  refine ⟨⟨r,hr,θ,ht,far,hp,?_,?_⟩⟩
  · intro v h z hz hd
    exact ((hb (hd.trans_lt hr')).1.1 v _ (hp v h) hz
      ((around_dist _ hr _).trans hd.symm)).symm
  · intro z hz hd
    exact (hb (hd.trans_lt hr')).1.2 hz (dist_pos.mp (hd.symm ▸ hr))

namespace Star
variable {P} {u : V} (D : P.Star u)
noncomputable def pt (a : V) := around (P.point u) D.r (D.θ a)

omit [Fintype V] in
lemma dist_pt (a : V) : dist (D.pt a) (P.point u) = D.r := around_dist _ D.pos _

omit [Fintype V] in
lemma no_vertex (a b : V) : D.pt a ≠ P.point b := by
  intro h
  have he := D.dist_pt a
  rw [h] at he
  by_cases hb : b = u
  · rw [hb,dist_self] at he
    exact D.pos.ne he
  · exact (D.far _ (P.point_mem_carrier hb)).ne he.symm

omit [Fintype V] in
lemma inj {a b : V} (ha : G.Adj u a) (hb : G.Adj u b) (h : D.pt a = D.pt b) : a = b := by
  by_contra hn
  have h' : D.pt a ∈ P.region u b := h.symm ▸ D.hit b hb
  exact ((P.region_intersect u a u b ha hb (by grind [SimpleGraph.Adj.ne]) (D.hit a ha) h').1.elim
    (D.no_vertex a u) (D.no_vertex a a))

lemma interval {a b : V} {s t : ℝ}
    (ht : IsTriangulation G) (ha : G.Adj u a) (hb : G.Adj u b) (hn : a ≠ b)
    (hs : s < t) (hsa : around (P.point u) D.r s = D.pt a)
    (htb : around (P.point u) D.r t = D.pt b)
    (gap : ∀ r ∈ Ioo s t, ∀ v, G.Adj u v → around (P.point u) D.r r ≠ D.pt v) :
    G.Adj a b := by
  let f := around (P.point u) D.r
  have cf : Continuous f := by unfold f around; fun_prop
  have sub : f '' Ioo s t ⊆ P.free := by
    rintro _ ⟨r,hr,rfl⟩ hz
    obtain ⟨v,hv,hv'⟩ := D.cover _ hz (around_dist _ D.pos r)
    exact gap _ hr v hv (D.unique _ hv _ hv' (around_dist _ D.pos _))
  obtain ⟨w,hw⟩ := exists_between hs
  have pc := ((convex_Ioo s t).isPathConnected ⟨w,hw⟩).image cf
  have he := pc.subset_pathComponentIn (mem_image_of_mem f hw) sub
  have rim' (r : ℝ) (hr : r ∈ Icc s t) :
      f r ∈ closure (pathComponentIn P.free (f w)) := by
    apply closure_mono he
    apply mem_closure_image cf.continuousAt
    rwa [closure_Ioo hs.ne]
  have h1 := rim' s (left_mem_Icc.mpr hs.le)
  have h2 := rim' t (right_mem_Icc.mpr hs.le)
  rw [show f s = _ from hsa] at h1
  rw [show f t = _ from htb] at h2
  exact P.cofacial ht hn
    (P.touches (D.hit _ ha) (D.no_vertex a u) (D.no_vertex a a) h1 (P.region_end _ _ ha))
    (P.touches (D.hit _ hb) (D.no_vertex b u) (D.no_vertex b b) h2 (P.region_end _ _ hb))

lemma spoke {a : V} (ha : G.Adj u a) :
    JoinedIn (P.region u a \ ball (P.point u) D.r) (D.pt a) (P.point a) := by
  obtain ⟨q,_,rq⟩ := (P.edge_data ha).2
  have far := D.far _ (P.point_mem_carrier (show a ∈ ({u}ᶜ : Set V) from ha.ne.symm))
  obtain ⟨t,_,ht,hd,hf⟩ := path_trimStart q (b:=1) (by norm_num) D.pos (by
    intro s hs
    rw [show s = 1 from le_antisymm le_top hs, q.target]
    exact far)
  have he := D.unique _ ha _ (rq.subset (mem_range_self t)) hd
  refine ⟨(q.subpath t 1).cast he.symm q.target.symm,fun s => ?_⟩
  have hm := mem_range_self (f:=q.subpath t 1) s
  rw [q.range_subpath_of_le t 1 ht.le] at hm
  obtain ⟨w,hw,he'⟩ := hm
  change q.subpath t 1 s ∈ _
  rw [← he']
  refine ⟨rq.subset (mem_range_self w),?_⟩
  change ¬ dist (q w) (P.point u) < D.r
  apply not_lt.mpr
  rcases hw.1.eq_or_lt with rfl|h
  · exact hd.ge
  · exact (hf w h).le

def fan (S : Set V) := P.carrier S ∪ ⋃ a : S, P.region u a.val

lemma outside {a b : V} {S : Set V} (ha : G.Adj u a) (hb : G.Adj u b)
    (ha' : a ∈ S) (hb' : b ∈ S) (hu : u ∉ S)
    (hj : JoinedIn (P.carrier S) (P.point a) (P.point b)) :
    JoinedIn (fan (P:=P) (u:=u) S \ ball (P.point u) D.r) (D.pt a) (D.pt b) := by
  have inc (v : V) (hv : v ∈ S) : P.region u v ⊆ fan (P:=P) (u:=u) S :=
    fun _ h => Or.inr (mem_iUnion.mpr ⟨⟨v,hv⟩,h⟩)
  refine ((D.spoke ha).mono (sdiff_subset_sdiff_left (inc _ ha'))).trans
    ((hj.mono ?_).trans ((D.spoke hb).symm.mono (sdiff_subset_sdiff_left (inc _ hb'))))
  intro z hz
  exact ⟨Or.inl hz,not_lt.mpr (D.far _ (P.carrier_mono
    (show S ⊆ {u}ᶜ by rintro v hv rfl; contradiction) hz)).le⟩

omit [Fintype V] in
lemma fans {S T : Set V} (hs : u ∉ S) (ht : u ∉ T) (hd : Disjoint S T)
    {z : ℂ} (hz : z ∈ fan (P:=P) (u:=u) S) (hz' : z ∈ fan (P:=P) (u:=u) T) :
    z = P.point u := by
  rcases hz with hz|hz <;> rcases hz' with ht'|ht'
  · exact (disjoint_left.mp (P.carrier_disjoint hd) hz ht').elim
  · obtain ⟨v,hv⟩ := mem_iUnion.mp ht'
    have he := P.region_carrier_intersection (P.region_adj hv) hs hv hz
    exact (disjoint_left.mp hd (P.point_carrier_iff.mp (he ▸ hz)) v.property).elim
  · obtain ⟨v,hv⟩ := mem_iUnion.mp hz
    have he := P.region_carrier_intersection (P.region_adj hv) ht hv ht'
    exact (disjoint_left.mp hd v.property (P.point_carrier_iff.mp (he ▸ ht'))).elim
  · obtain ⟨a,ha⟩ := mem_iUnion.mp hz
    obtain ⟨b,hb⟩ := mem_iUnion.mp ht'
    have ne : a.val ≠ b.val := fun e => disjoint_left.mp hd (e ▸ a.property) b.property
    have hm := P.region_intersect _ _ _ _ (P.region_adj ha) (P.region_adj hb)
      (by rintro (⟨_,h⟩|⟨h,_⟩); exact ne h; exact (P.region_adj hb).ne h) ha hb
    rcases hm.1 with h|h
    · exact h
    · exact hm.2.resolve_right fun h' => ne (P.point_injective (h.symm.trans h'))

lemma cross {a b c d : V} {S T : Set V}
    (ha : G.Adj u a) (hb : G.Adj u b) (hc : G.Adj u c) (hd : G.Adj u d)
    (ha' : a ∈ S) (hb' : b ∈ T) (hc' : c ∈ S) (hd' : d ∈ T)
    (hs : u ∉ S) (ht : u ∉ T) (hst : Disjoint S T)
    (h1 : JoinedIn (P.carrier S) (P.point a) (P.point c))
    (h2 : JoinedIn (P.carrier T) (P.point b) (P.point d))
    {i j k l : ℝ} (hi : i < j) (hj : j < k) (hk : k < l) (hl : l < i + 2 * π)
    (ei : around (P.point u) D.r i = D.pt a)
    (ej : around (P.point u) D.r j = D.pt b)
    (ek : around (P.point u) D.r k = D.pt c)
    (el : around (P.point u) D.r l = D.pt d) : False := by
  obtain ⟨f,hf⟩ := D.outside ha hc ha' hc' hs h1
  obtain ⟨g,hg⟩ := D.outside hb hd hb' hd' ht h2
  let F (z : ℂ) := D.r⁻¹ • (z - P.point u)
  have cf : Continuous F := by unfold F; fun_prop
  have fi : Function.Injective F := (smul_right_injective ℂ (inv_ne_zero D.pos.ne')).comp
    (fun _ _ h => sub_left_injective h)
  have fe (t : ℝ) : (Circle.exp t : ℂ) = F (around (P.point u) D.r t) := by
    unfold F around
    rw [add_sub_cancel_left,inv_smul_smul₀ D.pos.ne']
  have fn (z : ℂ) (hz : z ∉ ball (P.point u) D.r) : 1 ≤ ‖F z‖ := by
    have h : D.r ≤ dist z (P.point u) := not_lt.mp hz
    rw [dist_eq_norm] at h
    simpa [F, norm_smul,abs_of_pos D.pos] using (one_le_inv_mul₀ D.pos).mpr h
  obtain ⟨s,t,h⟩ := exterior_cyclic_arcs_meet i j k l hi hj hk hl
    ((f.map cf).cast ((fe i).trans (congrArg F ei)) ((fe k).trans (congrArg F ek)))
    ((g.map cf).cast ((fe j).trans (congrArg F ej)) ((fe l).trans (congrArg F el)))
    (fun s => fn (f s) (hf s).2) (fun t => fn (g t) (hg t).2)
  have he : f s = g t := fi h
  have hu := fans hs ht hst (hf s).1 (he.symm ▸ (hg t).1)
  exact (hf s).2 (hu.symm ▸ mem_ball_self D.pos)

noncomputable def turn (a v : V) : ℝ :=
  if D.θ a < D.θ v then D.θ v else D.θ v + 2*π

omit [Fintype V] in
lemma turn_range (a v : V) : D.turn a v ∈ Ioc (D.θ a) (D.θ a + 2*π) := by
  have ⟨ha,hb⟩ := D.bounds a
  have ⟨hc,hd⟩ := D.bounds v
  unfold turn
  split <;> constructor <;> linarith

omit [Fintype V] in
lemma at_turn (a v : V) : around (P.point u) D.r (D.turn a v) = D.pt v := by
  unfold turn
  split
  · rfl
  · rw [around,Circle.exp_add_two_pi];rfl

omit [Fintype V] in
lemma inj_turn (a : V) {b c : V} (hb : G.Adj u b) (hc : G.Adj u c)
    (h : D.turn a b = D.turn a c) : b = c := by
  apply D.inj hb hc
  rw [← D.at_turn a b, ← D.at_turn a c, h]

omit [Fintype V] in
lemma turn_end (a : V) : D.turn a a = D.θ a + 2*π := by simp [turn]

omit [Fintype V] in
lemma turn_lt {a b : V} (ha : G.Adj u a) (hb : G.Adj u b) (hn : b ≠ a) :
    D.turn a b < D.θ a + 2*π :=
  lt_of_le_of_ne (D.turn_range a b).2 fun h =>
    hn (D.inj_turn a hb ha (h.trans (D.turn_end a).symm))

omit [Fintype V] in
lemma shift (a b c : V) : D.turn b c =
    (if D.turn a b < D.turn a c then D.turn a c else D.turn a c + 2*π) -
      (D.turn a b - D.θ b) := by
  have ⟨hb,hb'⟩ := D.bounds b
  have ⟨hc,hc'⟩ := D.bounds c
  unfold turn
  split_ifs <;> linarith

def Next (a b : V) : Prop :=
  G.Adj u a ∧ G.Adj u b ∧ a ≠ b ∧ ∀ v, G.Adj u v → D.turn a b ≤ D.turn a v

lemma next_adj (ht : IsTriangulation G) {a b : V} (h : D.Next a b) : G.Adj a b := by
  refine D.interval ht h.1 h.2.1 h.2.2.1 (D.turn_range a b).1 rfl (D.at_turn _ _) ?_
  intro t ht' v hv he
  have he' := around_inj (x:=P.point u) (a:=D.θ a) (b:=D.θ a + 2*π) D.pos
    (by linarith) ⟨ht'.1,ht'.2.le.trans (D.turn_range a b).2⟩ (D.turn_range a v)
    (he.trans (D.at_turn a v).symm)
  exact ht'.2.not_ge (he'.symm ▸ h.2.2.2 v hv)

omit [Fintype V] in
lemma next_of {a b c : V} (hb : G.Adj u b) (hc : G.Adj u c)
    (h : D.turn a b < D.turn a c)
    (he : ∀ v, G.Adj u v → D.turn a b < D.turn a v → D.turn a c ≤ D.turn a v) :
    D.Next b c := by
  refine ⟨hb,hc,fun e => h.ne (e ▸ rfl),fun v hv => ?_⟩
  rw [D.shift a b c,D.shift a b v,if_pos h]
  split
  · gcongr; exact he v hv (by assumption)
  · have h1 := (D.turn_range a c).2
    have h2 := (D.turn_range a v).1
    linarith

omit [Fintype V] in
lemma before {a b : V} (ha : G.Adj u a) (hb : G.Adj u b) (hn : b ≠ a) :
    D.Next b a ↔ ∀ v, G.Adj u v → v ≠ a → D.turn a v ≤ D.turn a b := by
  constructor
  · intro h v hv hn'
    by_contra! hh
    have hh' := h.2.2.2 v hv
    rw [D.shift a b a,D.shift a b v,if_pos hh, D.turn_end,if_pos (D.turn_lt ha hb hn)] at hh'
    linarith [D.turn_lt ha hv hn']
  · intro h
    refine D.next_of (a:=a) hb ha (by rw [D.turn_end];exact D.turn_lt ha hb hn) ?_
    intro v hv h'
    by_cases e : v = a
    · rw [e]
    · exact (h'.not_ge (h v hv e)).elim

lemma first_last {a b : V} (ha : G.Adj u a) (hb : G.Adj u b) (hn : b ≠ a) :
    (∃ c, D.Next a c) ∧ (∃ c, D.Next c a) := by
  let A := {v | G.Adj u v ∧ v ≠ a}
  have ne : A.Nonempty := ⟨b,hb,hn⟩
  obtain ⟨c,⟨hc,cn⟩,hm⟩ := Set.exists_min_image A (D.turn a) (Set.toFinite _) ne
  obtain ⟨d,⟨hd,dn⟩,hx⟩ := Set.exists_max_image A (D.turn a) (Set.toFinite _) ne
  refine ⟨⟨c,ha,hc,cn.symm,?_⟩,d,(D.before ha hd dn).mpr (fun v hv h => hx v ⟨hv,h⟩)⟩
  intro v hv
  by_cases e : v = a
  · rw [e,D.turn_end]; exact (D.turn_range _ _).2
  exact hm v ⟨hv,e⟩

lemma walk {a b c : V} (hb : G.Adj u b) (hc : G.Adj u c)
    (h : D.turn a b ≤ D.turn a c) (Q : V → Prop) (hq : Q b)
    (step : ∀ v w, D.Next v w → D.turn a b ≤ D.turn a v → D.turn a v < D.turn a w →
      D.turn a w ≤ D.turn a c → Q v → Q w) : Q c := by
  by_contra hn
  let A := {v | G.Adj u v ∧ D.turn a b ≤ D.turn a v ∧ D.turn a v ≤ D.turn a c ∧ ¬ Q v}
  obtain ⟨w,⟨hw,hbw,hwc,hnw⟩,hm⟩ := Set.exists_min_image A (D.turn a)
    (Set.toFinite _) ⟨c,hc,h,le_rfl,hn⟩
  have hbw' := lt_of_le_of_ne hbw (fun he => hnw (D.inj_turn a hb hw he ▸ hq))
  let B := {v | G.Adj u v ∧ D.turn a v < D.turn a w}
  obtain ⟨v,⟨hv,hvw⟩,hx⟩ := Set.exists_max_image B (D.turn a)
    (Set.toFinite _) ⟨b,hb,hbw'⟩
  have hbv := hx b ⟨hb,hbw'⟩
  apply hnw
  refine step v w (D.next_of hv hw hvw ?_) hbv hvw hwc ?_
  · exact fun x hy hh => le_of_not_gt (fun h' => hh.not_ge (hx x ⟨hy,h'⟩))
  · by_contra h'
    exact hvw.not_ge (hm _ ⟨hv,hbv,hvw.le.trans hwc,h'⟩)

lemma path_link (ht : IsTriangulation G) {a b x y : V} (h : D.Next a b ∨ D.Next b a)
    (hx : G.Adj u x) (hy : G.Adj u y) (hxa : x ≠ a) (hxb : x ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) :
    JoinedIn (P.carrier {v | G.Adj u v ∧ v ≠ a ∧ v ≠ b}) (P.point x) (P.point y) := by
  have ha : G.Adj u a := h.elim (fun h => h.1) (fun h => h.2.1)
  let S := {v | G.Adj u v ∧ v ≠ a ∧ v ≠ b}
  have aux (i j : V) (hi : i ∈ S) (hj : j ∈ S) (hij : D.turn a i ≤ D.turn a j) :
      JoinedIn (P.carrier S) (P.point i) (P.point j) := by
    have good (w : V) (hw : G.Adj u w) (hl : D.turn a i ≤ D.turn a w)
        (hr : D.turn a w ≤ D.turn a j) : w ∈ S := by
      refine ⟨hw,?_,?_⟩
      · rintro rfl
        rw [D.turn_end] at hr
        exact (D.turn_lt ha hj.1 hj.2.1).not_ge hr
      · rintro rfl
        rcases h with h|h
        · exact hi.2.2 (D.inj_turn a hi.1 hw (le_antisymm hl (h.2.2.2 _ hi.1)))
        · have he := (D.before ha hw h.2.2.1).mp h _ hj.1 hj.2.1
          exact hj.2.2 (D.inj_turn a hj.1 hw (le_antisymm he hr))
    refine D.walk hi.1 hj.1 hij (fun v => JoinedIn (P.carrier S) (P.point i) (P.point v))
      (JoinedIn.refl (P.point_mem_carrier hi)) ?_
    intro v w hvw hl hlt hr hpath
    have e := D.next_adj ht hvw
    obtain ⟨p,hp⟩ := (P.region_joined v w e).exists_path (P.region_start v w e)
    exact hpath.trans ⟨p,fun t => P.region_mem_carrier
      (good v hvw.1 hl (hlt.le.trans hr)) (good w hvw.2.1 (hl.trans hlt.le) hr)
      (hp (mem_range_self t))⟩
  rcases le_total (D.turn a x) (D.turn a y) with hh|hh
  · exact aux x y ⟨hx,hxa,hxb⟩ ⟨hy,hya,hyb⟩ hh
  · exact (aux y x ⟨hy,hya,hyb⟩ ⟨hx,hxa,hxb⟩ hh).symm

end Star

variable {P}
def Face (D : ∀ u, P.Star u) (u a b : V) := (D u).Next a b ∨ (D u).Next b a
namespace Face
variable {D : ∀ u, P.Star u} {u a b : V}
omit [Fintype V] in
lemma swap (h : Face D u a b) : Face D u b a := Or.symm h
omit [Fintype V] in
lemma fst (h : Face D u a b) : G.Adj u a := h.elim (fun h => h.1) (fun h => h.2.1)
lemma adj (h : Face D u a b) (ht : IsTriangulation G) : G.Adj a b :=
  h.elim ((D u).next_adj ht) (fun h => ((D u).next_adj ht h).symm)

/- If a and b are consecutive at u but u and b are separated at a,
   the two neighbors on either side of u at a are joined in the link
   of u avoiding a and b. That path would cross the edge from u to b. -/
lemma flip (h : Face D u a b) (ht : IsTriangulation G) : Face D a u b := by
  have ha := h.fst.symm
  have hb := h.adj ht
  have hu := h.swap.fst
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := (D a).first_last ha hb hu.ne.symm
  by_contra hn
  have nx : x ≠ b := fun e => hn (.inl (e ▸ hx))
  have ny : y ≠ b := fun e => hn (.inr (e ▸ hy))
  have ax := hx.2.1
  have ay := hy.1
  have ux := (D a).next_adj ht hx
  have uy := ((D a).next_adj ht hy).symm
  have path := (D u).path_link ht h ux uy ax.ne.symm nx ay.ne.symm ny
  have e1 := lt_of_le_of_ne (hx.2.2.2 _ hb) (fun e => nx ((D a).inj_turn u ax hb e))
  have e2 := lt_of_le_of_ne (((D a).before ha ay uy.ne.symm).mp hy _ hb hu.ne.symm)
    (fun e => ny ((D a).inj_turn u hb ay e).symm)
  obtain ⟨p,hp⟩ := (P.region_joined u b hu).exists_path (P.region_start _ _ hu)
  let S : Set V := {u,b}
  have hh : JoinedIn (P.carrier S) (P.point u) (P.point b) :=
    ⟨p,fun t => P.region_mem_carrier (by simp [S]) (by simp [S]) (hp (mem_range_self t))⟩
  refine (D a).cross (T:={v | G.Adj u v ∧ v ≠ a ∧ v ≠ b}) ha ax hb ay (show u ∈ S by simp [S]) ⟨ux,ax.ne.symm,nx⟩
    (show b ∈ S by simp [S]) ⟨uy,ay.ne.symm,ny⟩ ?_ ?_ ?_ hh path
    ((D a).turn_range u x).1 e1 e2 ((D a).turn_lt ha ay uy.ne.symm) rfl
    ((D a).at_turn _ _) ((D a).at_turn _ _) ((D a).at_turn _ _)
  · simp [S,ha.ne,hb.ne]
  · exact fun hz => hz.2.1 rfl
  · apply disjoint_left.mpr
    rintro z hz hz'
    rcases (show z = u ∨ z = b from hz) with rfl|rfl
    · exact hz'.1.ne rfl
    · exact hz'.2.2 rfl

end Face

variable (D : ∀ u, P.Star u)

omit [Fintype V] in
lemma next_unique {u a b c : V} (h : (D u).Next a b) (k : (D u).Next a c) : b = c :=
  (D u).inj_turn a h.2.1 k.2.1 (le_antisymm (h.2.2.2 c k.2.1) (k.2.2.2 b h.2.1))

omit [Fintype V] in
lemma prev_unique {u a b c : V} (h : (D u).Next b a) (k : (D u).Next c a) : b = c :=
  (D u).inj_turn a h.1 k.1 (le_antisymm
    (((D u).before k.2.1 k.1 k.2.2.1).mp k _ h.1 h.2.2.1)
    (((D u).before h.2.1 h.1 h.2.2.1).mp h _ k.1 k.2.2.1))

include P in
lemma small_cut (ht : IsTriangulation G) {S : Finset V} (hn : S.card < Fintype.card V)
    (hne : S.Nonempty) : ∃ a ∈ S, ∃ b ∉ S, G.Adj a b := by
  by_contra! h
  have hc : ∀ a ∈ S, ∀ b, G.Adj a b → b ∈ S :=
    fun a ha b hab => Classical.byContradiction fun hb => h a ha b hb hab
  obtain ⟨a,ha⟩ := hne
  have hh : (Finset.univ : Finset V) ⊆ S := fun b _ => P.cut ht S hc a b ha
  exact hn.not_ge (by simpa using Finset.card_le_card hh)

lemma next_exists (ht : IsTriangulation G) (hn : 3 ≤ Fintype.card V) {u a : V}
    (ha : G.Adj u a) : (∃ c, (D u).Next a c) ∧ (∃ c, (D u).Next c a) := by
  obtain ⟨x,hx,b,hb,e⟩ := P.small_cut ht (S:={u,a}) (by simp [ha.ne];omega)
    ⟨u,by simp⟩
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx hb
  rcases hx with rfl|rfl
  · exact (D _).first_last ha e hb.2
  obtain ⟨⟨c,hc⟩,_⟩ := (D _).first_last ha.symm e hb.1
  exact (D _).first_last ha ((D _).next_adj ht hc) hc.2.1.ne.symm

lemma saturated {u a b : V} (h : Face D u a b)
    (uniq : ∀ v, Face D u a v → v = b) (v : V) (hv : G.Adj u v) :
    v = a ∨ v = b := by
  by_cases he : v = a
  · exact .inl he
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := (D u).first_last h.fst hv he
  have ex := uniq x (.inl hx)
  have ey := uniq y (.inr hy)
  subst x y
  exact .inr ((D u).inj_turn a hv h.swap.fst (le_antisymm
    (((D u).before h.fst h.swap.fst hy.2.2.1).mp hy _ hv he) (hx.2.2.2 _ hv)))

lemma two_faces (ht : IsTriangulation G) (hn : 3 < Fintype.card V) {u a : V}
    (ha : G.Adj u a) :
    ∃ b c, b ≠ c ∧ Face D u a b ∧ Face D u a c ∧
      ∀ v, Face D u a v → v = b ∨ v = c := by
  obtain ⟨⟨b,hb⟩,⟨c,hc⟩⟩ := next_exists D ht hn.le ha
  have all (v : V) (h : Face D u a v) : v = b ∨ v = c :=
    h.imp (fun h' => next_unique D h' hb) (fun h' => prev_unique D h' hc)
  refine ⟨b,c,?_,.inl hb,.inr hc,all⟩
  rintro rfl
  have h : Face D u a b := .inl hb
  have uniq (v : V) (hv : Face D u a v) : v = b := (all v hv).elim id id
  have hu := saturated D h uniq
  have ha' := saturated D (h.flip ht) (fun v hv => uniq v (hv.flip ht))
  have hb' := saturated D (h.swap.flip ht) (by
    intro v hv
    rcases hu _ (hv.flip ht).swap.fst with he|he
    · exact he
    · exact ((hv.flip ht).adj ht).ne (he.symm) |>.elim)
  obtain ⟨x,hx,y,hy,he⟩ := P.small_cut ht (S:={u,a,b}) (by
    have h1 := Finset.card_insert_le u ({a,b} : Finset V)
    have h2 := Finset.card_insert_le a ({b} : Finset V)
    simp only [Finset.card_singleton] at h2
    omega) ⟨u,by simp⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl
  · exact hy (.inr (hu _ he))
  · exact hy ((ha' _ he).imp_right Or.inr)
  · exact hy ((hb' _ he).imp_right Or.inl)

include D in
lemma degree_lower (ht : IsTriangulation G) (hn : 3 ≤ Fintype.card V) (u : V) :
    2 ≤ (G.neighborSet u).ncard := by
  obtain ⟨v,hv,a,_,he⟩ := P.small_cut ht (S:={u}) (by simp;omega) ⟨u,by simp⟩
  obtain rfl := Finset.mem_singleton.mp hv
  obtain ⟨b,hb⟩ := (next_exists D ht hn he).1
  have hsub : ({a,b} : Set V) ⊆ G.neighborSet v :=
    insert_subset he (singleton_subset_iff.mpr hb.2.1)
  simpa [hb.2.2.1] using Set.ncard_le_ncard hsub

open Finset
open scoped Classical

noncomputable def edges (G : SimpleGraph V) : Finset (Finset V) :=
  G.edgeFinset.image Sym2.toFinset

noncomputable def faces : Finset (Finset V) :=
  univ.filter fun t => ∃ u a b, Face D u a b ∧ t = {u,a,b}

lemma mem_edges {e : Finset V} : e ∈ edges G ↔ ∃ u v, G.Adj u v ∧ e = {u,v} := by
  constructor
  · intro he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    induction f using Sym2.inductionOn with
    | _ u v => exact ⟨u,v,by simpa using hf,Sym2.toFinset_mk_eq⟩
  · rintro ⟨u,v,h,rfl⟩
    exact mem_image.mpr ⟨s(u,v),by simpa using h,Sym2.toFinset_mk_eq⟩

lemma mem_faces {t : Finset V} : t ∈ faces D ↔ ∃ u a b, Face D u a b ∧ t = {u,a,b} := by
  simp [faces]

lemma root_face (ht : IsTriangulation G) {t : Finset V} {u : V} (hf : t ∈ faces D)
    (hu : u ∈ t) : ∃ a b, Face D u a b ∧ t = {u,a,b} := by
  obtain ⟨x,a,b,h,rfl⟩ := (mem_faces D).mp hf
  simp only [Finset.mem_insert,Finset.mem_singleton] at hu
  rcases hu with rfl|rfl|rfl
  · exact ⟨a,b,h,rfl⟩
  · exact ⟨x,b,h.flip ht,by ext; simp;tauto⟩
  · exact ⟨x,a,h.swap.flip ht,by ext; simp;tauto⟩

lemma edge_face (ht : IsTriangulation G) {t : Finset V} {u a : V} (hf : t ∈ faces D)
    (ha : G.Adj u a) (he : ({u,a} : Finset V) ⊆ t) :
    ∃ b, Face D u a b ∧ t = {u,a,b} := by
  obtain ⟨c,b,h,rfl⟩ := root_face D ht (u:=u) hf (he (by simp))
  have hh := he (show a ∈ ({u,a} : Finset V) by simp)
  simp only [Finset.mem_insert,Finset.mem_singleton,ha.ne.symm,false_or] at hh
  rcases hh with rfl|rfl
  · exact ⟨b,h,rfl⟩
  · exact ⟨c,h.swap,by ext;simp;tauto⟩

lemma pair_faces (ht : IsTriangulation G) (hn : 3 < Fintype.card V)
    {u a : V} (ha : G.Adj u a) :
    ∃ t w : Finset V, t ≠ w ∧
      ((faces D).filter fun f => ({u,a} : Finset V) ⊆ f) = {t,w} := by
  obtain ⟨b,c,hn',hb,hc,all⟩ := two_faces D ht hn ha
  refine ⟨{u,a,b},{u,a,c},?_,?_⟩
  · intro he
    have h : b ∈ ({u,a,c} : Finset V) := he ▸ (by simp : b ∈ ({u,a,b} : Finset V))
    simp [hb.swap.fst.ne.symm,(hb.adj ht).ne.symm,hn'] at h
  ext t
  simp only [mem_filter,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨hf,h⟩
    obtain ⟨v,hv,rfl⟩ := edge_face D ht hf ha h
    rcases all v hv with rfl|rfl <;> simp
  · rintro (rfl|rfl)
    · exact ⟨(mem_faces D).mpr ⟨u,a,b,hb,rfl⟩,by simp⟩
    · exact ⟨(mem_faces D).mpr ⟨u,a,c,hc,rfl⟩,by simp⟩

lemma triple_edges (ht : IsTriangulation G) {u a b : V} (h : Face D u a b) :
    ((edges G).filter fun e => e ⊆ ({u,a,b} : Finset V)) =
      {{u,a},{u,b},{a,b}} := by
  ext e
  simp only [mem_filter,mem_edges,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨⟨x,y,hxy,rfl⟩,hsub⟩
    have hx := hsub (show x ∈ ({x,y} : Finset V) by simp)
    have hy := hsub (show y ∈ ({x,y} : Finset V) by simp)
    have hne := hxy.ne
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
      first | contradiction | simp [Finset.pair_comm]
  · rintro (rfl|rfl|rfl)
    · exact ⟨⟨u,a,h.fst,rfl⟩,by simp⟩
    · exact ⟨⟨u,b,h.swap.fst,rfl⟩,by simp⟩
    · exact ⟨⟨a,b,h.adj ht,rfl⟩,by simp⟩

lemma edge_distinct (ht : IsTriangulation G) {u a b : V} (h : Face D u a b) :
    ({u,a} : Finset V) ≠ {u,b} ∧ ({u,a} : Finset V) ≠ {a,b} ∧
    ({u,b} : Finset V) ≠ {a,b} := by
  have x := h.fst.ne
  have y := h.swap.fst.ne
  have z := (h.adj ht).ne
  refine ⟨fun he => ?_,fun he => ?_,fun he => ?_⟩
  · have ha : a ∈ ({u,b} : Finset V) := he ▸ (by simp : a ∈ ({u,a} : Finset V))
    simp [x.symm,z] at ha
  · have hu : u ∈ ({a,b} : Finset V) := he ▸ (by simp : u ∈ ({u,a} : Finset V))
    simp [x,y] at hu
  · have hu : u ∈ ({a,b} : Finset V) := he ▸ (by simp : u ∈ ({u,b} : Finset V))
    simp [x,y] at hu

lemma count_flags (ht : IsTriangulation G) (hn : 3 < Fintype.card V) :
    (edges G).card * 2 = (faces D).card * 3 := by
  apply card_mul_eq_card_mul (fun e t : Finset V => e ⊆ t)
  · intro e he
    obtain ⟨u,a,h,rfl⟩ := mem_edges.mp he
    obtain ⟨t,w,ne,hw⟩ := pair_faces D ht hn h
    change ((faces D).filter _).card = 2
    rw [hw]
    simp [ne]
  · intro t hf
    obtain ⟨u,a,b,h,rfl⟩ := (mem_faces D).mp hf
    obtain ⟨x,y,z⟩ := edge_distinct D ht h
    change ((edges G).filter _).card = 3
    rw [triple_edges D ht h]
    simp [x,y,z]

/- A function on the triangles agreeing across each edge is constant.
   First move around the link, then use connectedness of the graph. -/
lemma propagate (ht : IsTriangulation G) (hn : 3 < Fintype.card V)
    (f : Finset V → ZMod 2)
    (he : ∀ e ∈ edges G, ∀ t ∈ faces D, ∀ w ∈ faces D, e ⊆ t → e ⊆ w → f t = f w)
    (t : Finset V) (ht' : t ∈ faces D) (w : Finset V) (hw : w ∈ faces D) : f t = f w := by
  let S := {v | ∀ r ∈ faces D, v ∈ r → f t = f r}
  have local_eq (u : V) (s : Finset V) (hs : s ∈ faces D) (hu : u ∈ s) (heq : f t = f s) :
      u ∈ S := by
    obtain ⟨a,b,h,rfl⟩ := root_face D ht hs hu
    let Q (v : V) := ∀ r ∈ faces D, ({u,v} : Finset V) ⊆ r → f t = f r
    have init : Q a := fun r hr sub => heq.trans (he _ (mem_edges.mpr
      ⟨u,a,h.fst,rfl⟩) _ hs r hr (by simp) sub)
    intro r hr hur
    obtain ⟨c,d,h',rfl⟩ := root_face D ht hr hur
    have qc : Q c := by
      refine (D u).walk (a:=c) h.fst h'.fst (by rw [(D u).turn_end c];exact ((D u).turn_range c a).2)
        Q init ?_
      intro v z hvz _ _ _ qv l hl sub
      have hm : ({u,v,z} : Finset V) ∈ faces D :=
        (mem_faces D).mpr ⟨u,v,z,.inl hvz,rfl⟩
      exact (qv _ hm (by simp)).trans (he _ (mem_edges.mpr
        ⟨u,z,hvz.2.1,rfl⟩) _ hm _ hl (by simp) sub)
    exact qc _ hr (by simp)
  obtain ⟨u,a,b,h,rfl⟩ := (mem_faces D).mp ht'
  obtain ⟨x,y,z,h',rfl⟩ := (mem_faces D).mp hw
  have step (v : V) (hv : v ∈ S) (l : V) (hl : G.Adj v l) : l ∈ S := by
    obtain ⟨k,_,_,hk,_⟩ := two_faces D ht hn hl
    have hr : ({v,l,k} : Finset V) ∈ faces D := (mem_faces D).mpr ⟨v,l,k,hk,rfl⟩
    exact local_eq l _ hr (by simp) (hv _ hr (by simp))
  exact P.cut ht S step u x (local_eq u _ ht' (by simp) rfl) _ hw (by simp)

open Matrix Module

/- Over the field with two elements, both incidence matrices have
   kernel of dimension at most one, by connectedness of the vertices
   and of the triangles respectively. Their column spaces are orthogonal
   because a vertex of a triangle belongs to two of its edges. Thus
   V + F ≤ E + 2. Combining this with 3F = 2E gives the desired bound. -/
lemma rank_bound {I J : Type} [Fintype I] [Fintype J] (A : Matrix I J (ZMod 2))
    (h : ∀ f : J → ZMod 2, A *ᵥ f = 0 → ∀ x y, f x = f y) :
    Fintype.card J ≤ A.rank + 1 := by
  have hh := A.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi] at hh
  have hs : LinearMap.ker A.mulVecLin ≤ Submodule.span (ZMod 2) ({fun _ : J => (1 : ZMod 2)} :
      Set (J → ZMod 2)) := by
    intro f hf
    rw [Submodule.mem_span_singleton]
    by_cases hJ : Nonempty J
    · let x := Classical.choice hJ
      refine ⟨f x,funext fun y => ?_⟩
      simpa using h f (LinearMap.mem_ker.mp hf) x y
    · exact ⟨0,funext fun j => (hJ ⟨j⟩).elim⟩
  have le := (Submodule.finrank_mono hs).trans (finrank_span_le_card
    (R:=ZMod 2) (s:={fun _ : J => (1 : ZMod 2)}))
  simp at le
  unfold Matrix.rank
  omega

lemma rank_count {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (A : Matrix I J (ZMod 2)) (B : Matrix I K (ZMod 2)) (h : Aᵀ * B = 0) :
    A.rank + B.rank ≤ Fintype.card I := by
  have sub : LinearMap.range B.mulVecLin ≤ LinearMap.ker Aᵀ.mulVecLin := by
    rintro _ ⟨f,rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← Matrix.mulVecLin_mul,h]
    simp
  have le := Submodule.finrank_mono sub
  have hh := Aᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi] at hh
  rw [← A.rank_transpose]
  unfold Matrix.rank
  omega

lemma mod_two {a b : ZMod 2} (h : a + b = 0) : a = b :=
  (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) a b h

noncomputable def vertMatrix (G : SimpleGraph V) : Matrix ↥(edges G) V (ZMod 2) :=
  Matrix.of fun e v => if v ∈ e.val then 1 else 0

noncomputable def faceMatrix : Matrix ↥(edges G) ↥(faces D) (ZMod 2) :=
  Matrix.of fun e t => if e.val ⊆ t.val then 1 else 0

include P in
lemma vertex_rank (ht : IsTriangulation G) : Fintype.card V ≤ (vertMatrix G).rank + 1 := by
  apply rank_bound
  intro f hf a b
  apply P.cut ht {x | f a = f x} _ a b rfl
  intro x hx y hy
  have h := congrFun hf (⟨{x,y},mem_edges.mpr ⟨x,y,hy,rfl⟩⟩ : ↥(edges G))
  simp only [mulVec,dotProduct,vertMatrix,of_apply,ite_mul,one_mul,zero_mul,
    ← Finset.sum_filter,Pi.zero_apply] at h
  rw [show (univ.filter fun v => v ∈ ({x,y} : Finset V)) = {x,y} by ext; simp,
    sum_pair hy.ne] at h
  exact Eq.trans hx (mod_two h)

lemma face_rank (ht : IsTriangulation G) (hn : 3 < Fintype.card V) :
    Fintype.card ↥(faces D) ≤ (faceMatrix D).rank + 1 := by
  apply rank_bound
  intro f hf t w
  let F (s : Finset V) : ZMod 2 := if h : s ∈ faces D then f ⟨s,h⟩ else 0
  have hF (s : ↥(faces D)) : F s.val = f s := by simp [F,s.property]
  rw [← hF t,← hF w]
  refine propagate D ht hn F ?_ _ t.property _ w.property
  intro e he i hi j hj h1 h2
  have h := congrFun hf (⟨e,he⟩ : ↥(edges G))
  change (∑ s : ↥(faces D), (if e ⊆ s.val then (1:ZMod 2) else 0) * f s) = 0 at h
  simp_rw [← hF,ite_mul,one_mul,zero_mul] at h
  rw [Finset.sum_coe_sort (f:=fun s => if e ⊆ s then F s else 0),← Finset.sum_filter] at h
  obtain ⟨u,a,ha,rfl⟩ := mem_edges.mp he
  obtain ⟨l,k,hne,heq⟩ := pair_faces D ht hn ha
  rw [heq,sum_pair hne] at h
  have h' := mod_two h
  have hi' := heq.subset (mem_filter.mpr ⟨hi,h1⟩)
  have hj' := heq.subset (mem_filter.mpr ⟨hj,h2⟩)
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi' hj'
  rcases hi' with rfl|rfl <;> rcases hj' with rfl|rfl <;> first | rfl | exact h' | exact h'.symm

lemma boundary (ht : IsTriangulation G) : (vertMatrix G)ᵀ * faceMatrix D = 0 := by
  ext v t
  rw [Matrix.mul_apply]
  change (∑ e : ↥(edges G), (if v ∈ e.val then (1 : ZMod 2) else 0) *
    (if e.val ⊆ t.val then 1 else 0)) = 0
  rw [Finset.sum_coe_sort (f:=fun e : Finset V => (if v ∈ e then (1 : ZMod 2) else 0) *
    (if e ⊆ t.val then 1 else 0))]
  simp_rw [mul_ite,mul_one,mul_zero]
  rw [← Finset.sum_filter]
  obtain ⟨u,a,b,h,he⟩ := (mem_faces D).mp t.property
  obtain ⟨x,y,z⟩ := edge_distinct D ht h
  rw [he,triple_edges D ht h,sum_insert (by simp [x,y]),sum_pair z]
  have hu := h.fst.ne
  have hv := h.swap.fst.ne
  have ha := (h.adj ht).ne
  have two : (1:ZMod 2) + 1 = 0 := by decide
  by_cases h1 : v = u
  · subst v; simp [hu,hv,two]
  by_cases h2 : v = a
  · subst v; simp [h1,ha,two]
  by_cases h3 : v = b
  · subst v; simp [h1,h2,two]
  simp [h1,h2,h3]

include D in
lemma bound (ht : IsTriangulation G) (hn : 3 < Fintype.card V) :
    6 * Fintype.card V ≤ 2 * G.edgeFinset.card + 12 := by
  have h1 := P.vertex_rank ht
  have h2 := face_rank D ht hn
  have h3 := rank_count _ _ (boundary D ht)
  have h4 := count_flags D ht hn
  rw [Fintype.card_coe] at h2 h3
  have h5 : (edges G).card ≤ G.edgeFinset.card := card_image_le
  omega

end PLDrawing
end PlaneDrawing

theorem OMA.solution : OMA.R_opg_domination_in_plane_triangulations_R1_H1_R2.H2 := by
  classical
  intro V _ G hn ht
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  obtain ⟨d⟩ := PlaneDrawing.toDrawing ht.1
  obtain ⟨P,_⟩ := d.polygonal
  let D (u : V) := Classical.choice (P.star_exists u)
  rcases hn.eq_or_lt with h|h
  · have hd := Finset.sum_le_sum (s:=Finset.univ)
      (fun v _ => PlaneDrawing.PLDrawing.degree_lower D ht hn v)
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hd
    omega
  rw [show (∑ v : V, (G.neighborSet v).ncard) = 2 * G.edgeFinset.card by
    simpa [SimpleGraph.degree, Set.ncard_eq_toFinset_card', SimpleGraph.neighborFinset] using
      G.sum_degrees_eq_twice_card_edges]
  exact PlaneDrawing.PLDrawing.bound D ht h
