import OMAReductions.R_arxiv_2407_00238_R2

-- Step arxiv-2407.00238.R2.H3: hypothesis H3 of reduction arxiv-2407.00238.R2
-- Credit: @ebastos
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2407.00238.R2.H1.lean (via LTS Wiki)

/-!
# A simultaneous reduction of the antiparallel twist regions

We realize the local circle reductions of Diao, Ernst and Hetyei
(arXiv:2407.00238, Section 6) on the specified polygonal carriers.

* In a strip with 2k antiparallel half twists, group the first 2(k-1)
  twists in pairs. In each pair displace one projected vertex to create
  a third crossing. After smoothing, the new block connects vertically
  and has at most one interior circle. The last two ordinary crossings
  need at most one more interior color and close the top and bottom ports.
* Three ambient shears realize all changes at once. The height changes
  agree at the double points of the old projection. Rescaling the strip
  heights handles different twist counts. The sign selects the side
  on which the shear acts.
* We orient the new edges using the original polygon, enumerate the
  transverse double points, and count classes of the smoothing quotient.
  At the boundary we need one representative per parallel strip.

The proof works for any polygonal subdivision of the given carrier.
-/

open Set Function Topology OMA.S_arxiv_2407_00238

noncomputable section

namespace Pretzel

section Lines

/-! Directed segments and orientation recovered from a polygonal carrier. -/

abbrev J := Icc (0 : ℝ) 1
abbrev K := Ioo (0 : ℝ) 1

def pt (a b : Space) (t : ℝ) : Space := (1-t) • a + t • b

@[simp] lemma pt_zero (a b : Space) : pt a b 0 = a := by simp [pt]
@[simp] lemma pt_one (a b : Space) : pt a b 1 = b := by simp [pt]

lemma pt_apply (a b : Space) (t : ℝ) (k : Fin 3) :
    pt a b t k = (1-t)*a k + t*b k := rfl

lemma pt_flip (a b : Space) (t : ℝ) : pt a b (1-t) = pt b a t := by
  simp [pt, add_comm]

lemma pt_inj {a b : Space} (h : a ≠ b) : Injective (pt a b) := by
  intro s t he
  apply smul_left_injective ℝ (sub_ne_zero.mpr h.symm)
  change s • (b-a) = t • (b-a)
  simp only [pt, sub_smul, one_smul] at he
  simp only [smul_sub]
  exact add_left_cancel (a := a) (by simpa only [sub_eq_add_neg, add_assoc,
    add_left_comm, add_comm] using he)

lemma pt_cont (a b : Space) : Continuous (pt a b) :=
  ((continuous_const.sub continuous_id').smul continuous_const).add
    (continuous_id'.smul continuous_const)

lemma pt_nested (a b : Space) (s t u : ℝ) :
    pt (pt a b s) (pt a b t) u = pt a b ((1-u)*s + u*t) := by
  ext k
  simp only [pt_apply]
  ring

lemma seg (a b : Space) : segment ℝ a b = pt a b '' J := segment_eq_image ℝ a b

lemma seg_closed (a b : Space) : IsClosed (segment ℝ a b) := by
  rw [seg]
  exact (isCompact_Icc.image (pt_cont a b)).isClosed

lemma j0 : (0 : ℝ) ∈ J := ⟨le_rfl, zero_le_one⟩
lemma j1 : (1 : ℝ) ∈ J := ⟨zero_le_one, le_rfl⟩

lemma between_pt {s t x : ℝ} (hs : s < x) (ht : x < t) :
    ∃ u ∈ K, (1-u)*s + u*t = x := by
  have h : 0 < t - s := sub_pos.mpr (hs.trans ht)
  refine ⟨(x-s)/(t-s), ⟨div_pos (sub_pos.mpr hs) h, (div_lt_one h).2 (by linarith)⟩, ?_⟩
  field_simp
  ring

lemma finite_right {ι : Type} [Finite ι] {X : Type} [TopologicalSpace X]
    (S : ι → Set X) (hc : ∀ i, IsClosed (S i)) {f : ℝ → X} (hf : Continuous f)
    {a b : ℝ} (hab : a < b) (h : ∀ t ∈ Ioc a b, ∃ i, f t ∈ S i) :
    ∃ i, f a ∈ S i ∧ ∃ t ∈ Ioc a b, f t ∈ S i := by
  let T := {i | ∃ t ∈ Ioc a b, f t ∈ S i}
  have hs : Ioc a b ⊆ ⋃ i ∈ T, f ⁻¹' S i := by
    intro t ht
    obtain ⟨i,hi⟩ := h t ht
    exact mem_iUnion₂.mpr ⟨i, ⟨t,ht,hi⟩, hi⟩
  have hcl := closure_minimal hs (T.toFinite.isClosed_biUnion (fun i _ => (hc i).preimage hf))
  rw [closure_Ioc hab.ne] at hcl
  obtain ⟨i, hi, he⟩ := mem_iUnion₂.mp (hcl ⟨le_rfl,hab.le⟩)
  exact ⟨i,he,hi⟩

variable {n : ℕ} {P : PolygonalLink n} {a b c : Space} {d : Bool} {s t u : ℝ}

lemma pzero (P : PolygonalLink n) (i : Fin n) : P.point i 0 = P.vertex i :=
  pt_zero _ _

lemma pone (P : PolygonalLink n) (i : Fin n) : P.point i 1 = P.vertex (P.next i) :=
  pt_one _ _

lemma pclosed (P : PolygonalLink n) (i : Fin n) :
    IsClosed (P.point i '' J) := (isCompact_Icc.image (pt_cont _ _)).isClosed

lemma pin_carrier (P : PolygonalLink n) (i : Fin n) (ht : t ∈ J) :
    P.point i t ∈ P.carrier := by
  rcases ht.2.eq_or_lt with rfl | h
  · exact ⟨(P.next i, ⟨0, le_rfl, zero_lt_one⟩), (pzero _ _).trans (pone _ _).symm⟩
  exact ⟨(i, ⟨t,ht.1,h⟩), rfl⟩

lemma puniq (emb : P.embedded) {i j : Fin n} (hs : s ∈ Ico (0 : ℝ) 1)
    (ht : t ∈ Ico (0 : ℝ) 1) (he : P.point i s = P.point j t) : i = j ∧ s = t := by
  have h := emb.2 (a₁ := (i, ⟨s, hs⟩)) (a₂ := (j, ⟨t, ht⟩)) he
  exact ⟨congrArg Prod.fst h, congrArg (fun p : Position n => p.2.val) h⟩

lemma puniq_end (emb : P.embedded) {i j : Fin n} (hs : s ∈ Ioc (0 : ℝ) 1)
    (ht : t ∈ Ioc (0 : ℝ) 1) (he : P.point i s = P.point j t) : i = j ∧ s = t := by
  rcases hs.2.eq_or_lt with rfl | h1 <;> rcases ht.2.eq_or_lt with rfl | h2
  · rw [pone,pone,← pzero,← pzero P (P.next j)] at he
    exact ⟨P.next.injective (puniq emb ⟨le_rfl,zero_lt_one⟩ ⟨le_rfl,zero_lt_one⟩ he).1,rfl⟩
  · rw [pone,← pzero] at he
    exact False.elim (ht.1.ne (puniq emb ⟨le_rfl,zero_lt_one⟩ ⟨ht.1.le,h2⟩ he).2)
  · rw [pone,← pzero] at he
    exact False.elim (hs.1.ne' (puniq emb ⟨hs.1.le,h1⟩ ⟨le_rfl,zero_lt_one⟩ he).2)
  exact puniq emb ⟨hs.1.le,h1⟩ ⟨ht.1.le,h2⟩ he

def Asc (d : Bool) (s t : ℝ) : Prop := if d then s < t else t < s

def Arc (P : PolygonalLink n) (d : Bool) (a b : Space) : Prop :=
  ∃ i s t, s ∈ J ∧ t ∈ J ∧ Asc d s t ∧ P.point i s = a ∧ P.point i t = b

lemma Arc.rev (h : Arc P d a b) : Arc P (!d) b a := by
  obtain ⟨i,s,t,hs,ht,hd,ha,hb⟩ := h
  exact ⟨i,t,s,ht,hs,by cases d <;> exact hd,hb,ha⟩

lemma Arc.of_points {i : Fin n} (hs : s ∈ J) (ht : t ∈ J) (hne : a ≠ b)
    (ha : P.point i s = a) (hb : P.point i t = b) : ∃ d, Arc P d a b := by
  have hst : s ≠ t := by rintro rfl; exact hne (ha.symm.trans hb)
  rcases lt_or_gt_of_ne hst with h|h
  · exact ⟨true,i,s,t,hs,ht,h,ha,hb⟩
  · exact ⟨false,i,s,t,hs,ht,h,ha,hb⟩

lemma strict_mix (hst : s < t) (hu : u ∈ K) :
    (1-u)*s+u*t ∈ Ioo s t := by
  constructor
  · linarith only [mul_pos hu.1 (sub_pos.mpr hst)]
  · linarith only [mul_pos (sub_pos.mpr hu.2) (sub_pos.mpr hst)]

lemma Arc.split (h : Arc P d a b) (hu : u ∈ K) :
    Arc P d a (pt a b u) ∧ Arc P d (pt a b u) b := by
  obtain ⟨i,s,t,hs,ht,hd,rfl,rfl⟩ := h
  have he : pt (P.point i s) (P.point i t) u = P.point i ((1-u)*s+u*t) := pt_nested _ _ _ _ _
  rw [he]
  have hall : (1-u)*s+u*t ∈ J ∧ Asc d s ((1-u)*s+u*t) ∧ Asc d ((1-u)*s+u*t) t := by
    cases d
    · have hw := strict_mix (s := t) (t := s) hd (u := 1-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
      rw [sub_sub_cancel,add_comm] at hw
      exact ⟨⟨ht.1.trans hw.1.le,hw.2.le.trans hs.2⟩,hw.2,hw.1⟩
    · have hw := strict_mix (s := s) (t := t) hd hu
      exact ⟨⟨hs.1.trans hw.1.le,hw.2.le.trans ht.2⟩,hw.1,hw.2⟩
  exact ⟨⟨i,s,_,hs,hall.1,hall.2.1,rfl,rfl⟩,⟨i,_,t,hall.1,ht,hall.2.2,rfl,rfl⟩⟩

lemma Arc.cut (h : Arc P d (pt a b s) (pt a b t)) (hs : s < u) (ht : u < t) :
    Arc P d (pt a b s) (pt a b u) ∧ Arc P d (pt a b u) (pt a b t) := by
  obtain ⟨r,hr,he⟩ := between_pt hs ht
  have w := h.split hr
  rwa [pt_nested, he] at w

end Lines

section Orient

variable {n : ℕ} {P : PolygonalLink n} {a b c : Space} {d d' : Bool} {s t u : ℝ}

lemma Arc.unique (emb : P.embedded) (h : Arc P d a b) (g : Arc P d' a b) : d = d' := by
  obtain ⟨i,s,t,hs,ht,hd,ha,hb⟩ := h
  obtain ⟨j,v,w,hv,hw,hd',ha',hb'⟩ := g
  have mid : ∀ r ∈ K, (1-r)*s + r*t = (1-r)*v + r*w := by
    intro r hr
    have inside : ∀ {x y : ℝ}, x ∈ J → y ∈ J → x ≠ y → (1-r)*x+r*y ∈ Ico (0:ℝ) 1 := by
      intro x y hx hy ne
      rcases lt_or_gt_of_ne ne with h|h
      · have he := strict_mix h hr
        exact ⟨hx.1.trans he.1.le,he.2.trans_le hy.2⟩
      have he := strict_mix h (u := 1-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
      rw [sub_sub_cancel,add_comm] at he
      exact ⟨hy.1.trans he.1.le,he.2.trans_le hx.2⟩
    have he : pt (P.point i s) (P.point i t) r = pt (P.point j v) (P.point j w) r := by
      rw [ha,hb,ha',hb']
    exact (puniq emb (i := i) (j := j)
      (inside hs ht (by cases d; exact (show t < s from hd).ne'; exact (show s < t from hd).ne))
      (inside hv hw (by cases d'; exact (show w < v from hd').ne'; exact (show v < w from hd').ne))
      ((pt_nested _ _ s t r).symm.trans (he.trans (pt_nested _ _ v w r)))).2
  have x := mid (1/3) ⟨by norm_num,by norm_num⟩
  have y := mid (2/3) ⟨by norm_num,by norm_num⟩
  cases d <;> cases d' <;> simp_all only [Asc, Bool.false_eq_true, if_false, if_true] <;> linarith

lemma Arc.common (emb : P.embedded) (h : Arc P d a b) (g : Arc P d a c) :
    ∃ r ∈ K, ∃ q ∈ K, pt a b r = pt a c q := by
  obtain ⟨i,s,t,hs,ht,hd,ha,hb⟩ := h
  obtain ⟨j,v,w,hv,hw,hd',ha',hc⟩ := g
  have eq : i = j ∧ s = v := by
    cases d
    · exact puniq_end emb ⟨ht.1.trans_lt hd,hs.2⟩ ⟨hw.1.trans_lt hd',hv.2⟩ (ha.trans ha'.symm)
    · exact puniq emb ⟨hs.1,lt_of_lt_of_le hd ht.2⟩ ⟨hv.1,lt_of_lt_of_le hd' hw.2⟩ (ha.trans ha'.symm)
  obtain ⟨rfl,rfl⟩ := eq
  suffices ∃ r ∈ K, ∃ q ∈ K, (1-r)*s+r*t = (1-q)*s+q*w by
    obtain ⟨r,hr,q,hq,he⟩ := this
    refine ⟨r,hr,q,hq,?_⟩
    rw [← ha, ← hb, ← hc]
    exact (pt_nested _ _ _ _ _).trans (by rw [he]; exact (pt_nested _ _ _ _ _).symm)
  cases d
  · obtain ⟨x,hx,hxs⟩ := exists_between (max_lt (show t < s from hd) (show w < s from hd'))
    obtain ⟨r,hr,hr'⟩ := between_pt (lt_of_le_of_lt (le_max_left _ _) hx) hxs
    obtain ⟨q,hq,hq'⟩ := between_pt (lt_of_le_of_lt (le_max_right _ _) hx) hxs
    refine ⟨1-r,⟨by linarith [hr.2],by linarith [hr.1]⟩,1-q,
      ⟨by linarith [hq.2],by linarith [hq.1]⟩,?_⟩
    rw [sub_sub_cancel,sub_sub_cancel,add_comm,hr',← hq',add_comm]
  · obtain ⟨x,hx,hxs⟩ := exists_between (lt_min (show s < t from hd) (show s < w from hd'))
    obtain ⟨r,hr,hr'⟩ := between_pt hx (lt_of_lt_of_le hxs (min_le_left _ _))
    obtain ⟨q,hq,hq'⟩ := between_pt hx (lt_of_lt_of_le hxs (min_le_right _ _))
    exact ⟨r,hr,q,hq,hr'.trans hq'.symm⟩

lemma Arc.next (emb : P.embedded) (h : Arc P d (pt a b s) (pt a b t))
    (g : Arc P d' (pt a b t) (pt a b u)) (hab : a ≠ b) (hs : s < t) (ht : t < u) :
    d = d' := by
  by_contra hn
  have he : (!d) = d' := by cases d <;> cases d' <;> simp_all
  rw [← he] at g
  obtain ⟨r,hr,q,hq,hp⟩ := Arc.common emb h.rev g
  rw [pt_nested, pt_nested] at hp
  have h1 := strict_mix hs (u := 1-r) ⟨by linarith [hr.2],by linarith [hr.1]⟩
  rw [sub_sub_cancel,add_comm,pt_inj hab hp] at h1
  exact (strict_mix ht hq).1.not_ge h1.2.le

lemma right_arc (h : segment ℝ a b ⊆ P.carrier) (hab : a ≠ b)
    (hs : s ∈ Ico (0 : ℝ) 1) :
    ∃ t ∈ Ioc s 1, ∃ d, Arc P d (pt a b s) (pt a b t) := by
  obtain ⟨i,⟨v,hv,he⟩,t,ht,⟨w,hw,hf⟩⟩ := finite_right
    (fun i => P.point i '' J) (pclosed P) (pt_cont a b) hs.2 (by
      intro r hr
      rw [seg] at h
      obtain ⟨⟨i,u⟩,hu⟩ := h ⟨r, ⟨hs.1.trans hr.1.le,hr.2⟩, rfl⟩
      exact ⟨i, u, ⟨u.2.1,u.2.2.le⟩, hu⟩)
  exact ⟨t,ht,Arc.of_points hv hw ((pt_inj hab).ne ht.1.ne) he hf⟩

lemma left_arc (h : segment ℝ a b ⊆ P.carrier) (hab : a ≠ b)
    (hs : s ∈ Ioc (0 : ℝ) 1) :
    ∃ t ∈ Ico (0 : ℝ) s, ∃ d, Arc P d (pt a b t) (pt a b s) := by
  rw [segment_symm] at h
  obtain ⟨t,ht,d,hg⟩ := right_arc h hab.symm (s := 1-s)
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rw [pt_flip,← pt_flip a b t] at hg
  exact ⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,!d,hg.rev⟩

def patch (P : PolygonalLink n) (a b : Space) (d : Bool) : Set ℝ :=
  {x | ∃ s t, s ∈ J ∧ t ∈ J ∧ s < x ∧ x < t ∧
      Arc P d (pt a b s) (pt a b x) ∧ Arc P d (pt a b x) (pt a b t)}

lemma patch_open (P : PolygonalLink n) (a b : Space) (d : Bool) :
    IsOpen (patch P a b d) := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro x ⟨s,t,hs,ht,hx,hy,h1,h2⟩
  have hx' : x ∈ J := ⟨hs.1.trans hx.le,hy.le.trans ht.2⟩
  refine ⟨Ioo s t,?_,isOpen_Ioo,hx,hy⟩
  rintro z ⟨hz,hw⟩
  rcases lt_trichotomy z x with h|rfl|h
  · exact ⟨s,x,hs,hx',hz,h,h1.cut hz h⟩
  · exact ⟨s,t,hs,ht,hx,hy,h1,h2⟩
  exact ⟨x,t,hx',ht,h,hw,h2.cut h hw⟩

lemma patch_unique (emb : P.embedded) {x : ℝ} (h : x ∈ patch P a b d)
    (g : x ∈ patch P a b d') : d = d' := by
  obtain ⟨_,t,_,_,_,ht,_,h1⟩ := h
  obtain ⟨_,u,_,_,_,hu,_,h2⟩ := g
  obtain ⟨r,hr,hb⟩ := exists_between (lt_min ht hu)
  exact Arc.unique emb (h1.cut hr (hb.trans_le (min_le_left _ _))).1
    (h2.cut hr (hb.trans_le (min_le_right _ _))).1

def Aligned (P : PolygonalLink n) (d : Bool) (a b : Space) : Prop :=
  ∀ ⦃s t : ℝ⦄, s ∈ J → t ∈ J → s < t → ∀ {e : Bool},
    Arc P e (pt a b s) (pt a b t) → e = d

lemma aligned_exists (emb : P.embedded) (h : segment ℝ a b ⊆ P.carrier) (hab : a ≠ b) :
    ∃ d, Aligned P d a b := by
  have cover : K ⊆ patch P a b true ∪ patch P a b false := by
    intro x hx
    obtain ⟨s,hs,d,h1⟩ := left_arc h hab ⟨hx.1,hx.2.le⟩
    obtain ⟨t,ht,e,h2⟩ := right_arc h hab ⟨hx.1.le,hx.2⟩
    have := Arc.next emb h1 h2 hab hs.2 ht.1
    subst e
    have hh : x ∈ patch P a b d :=
      ⟨s,t,⟨hs.1,(hs.2.trans hx.2).le⟩,⟨(hx.1.trans ht.1).le,ht.2⟩,hs.2,ht.1,h1,h2⟩
    cases d
    · exact Or.inr hh
    · exact Or.inl hh
  have dis : Disjoint (patch P a b true) (patch P a b false) :=
    disjoint_left.mpr fun _ hx hy => Bool.noConfusion (patch_unique emb hx hy)
  obtain ⟨d, hd⟩ : ∃ d, K ⊆ patch P a b d := by
    rcases isPreconnected_Ioo.subset_or_subset (patch_open P a b true)
        (patch_open P a b false) dis cover with hp|hp
    · exact ⟨true,hp⟩
    · exact ⟨false,hp⟩
  refine ⟨d,?_⟩
  intro s t hs ht hst e he
  obtain ⟨r,hr,hq⟩ := exists_between hst
  exact patch_unique emb (d := e) ⟨s,t,hs,ht,hr,hq,he.cut hr hq⟩
    (hd ⟨hs.1.trans_lt hr,hq.trans_le ht.2⟩)

lemma Aligned.rev (h : Aligned P d a b) : Aligned P (!d) b a := by
  intro s t hs ht hst e he
  have hf := he.rev
  rw [← pt_flip a b,← pt_flip a b s] at hf
  have w := h (s := 1-t) (t := 1-s)
    ⟨by linarith [ht.2],by linarith [ht.1]⟩
    ⟨by linarith [hs.2],by linarith [hs.1]⟩ (by linarith) hf
  rw [← w,Bool.not_not]

lemma Aligned.first (h : Aligned P d a b) (hc : segment ℝ a b ⊆ P.carrier) (hab : a ≠ b) :
    ∃ t ∈ K, Arc P d a (pt a b t) := by
  obtain ⟨t,ht,e,he⟩ := right_arc hc hab ⟨le_rfl,zero_lt_one⟩
  obtain rfl := h j0 ⟨ht.1.le,ht.2⟩ ht.1 he
  obtain ⟨u,hu,hq⟩ := exists_between ht.1
  have hw := (he.cut hu hq).1
  rw [pt_zero] at hw
  exact ⟨u,⟨hu,hq.trans_le ht.2⟩,hw⟩

lemma Aligned.follows_iff (h : Aligned P d a b) (hc : segment ℝ a b ⊆ P.carrier)
    (hab : a ≠ b) : follows P a b ↔ d = true := by
  constructor
  · rintro ⟨i,s,t,u,v,hs,hst,ht,hu,huv,hv,he,hf⟩
    exact (h ⟨hu.le,(huv.trans hv).le⟩ ⟨(hu.trans huv).le,hv.le⟩ huv
      (e := true) ⟨i,s,t,⟨hs,hst.le.trans ht⟩,⟨hs.trans hst.le,ht⟩,hst,he,hf⟩).symm
  rintro rfl
  obtain ⟨t,ht,he⟩ := h.first hc hab
  obtain ⟨s,hs,hst⟩ := exists_between ht.1
  have he' : Arc P true (pt a b 0) (pt a b t) := by rw [pt_zero]; exact he
  obtain ⟨i,u,v,hu,hv,hlt,h1,h2⟩ := (he'.cut hs hst).2
  exact ⟨i,u,v,s,t,hu.1,hlt,hv.2,hs,hst,ht.2,h1,h2⟩

end Orient

section Wires

/-! A wire is one straight edge before and after the deformation.
A mark records a parameter and the height of the other strand at that double point. -/

structure Node where
  src : Space
  dst : Space

structure Wire where
  a : Node
  b : Node
  marks : Set (ℝ × ℝ)

def Wire.src (e : Wire) := pt e.a.src e.b.src
def Wire.dst (e : Wire) := pt e.a.dst e.b.dst
def Wire.vec (e : Wire) := e.b.dst - e.a.dst
def Wire.hit (e : Wire) (s : ℝ) := ∃ z, (s,z) ∈ e.marks
def Wire.trace (e : Wire) := segment ℝ e.a.src e.b.src
def traceSet (E : Set Wire) := ⋃ e ∈ E, e.trace

def EndPt (s : ℝ) : Prop := s = 0 ∨ s = 1
def Wire.stop (e : Wire) (s : ℝ) := EndPt s ∨ e.hit s

def Cross (e f : Wire) (s t : ℝ) : Prop :=
  (s,(f.dst t) 2) ∈ e.marks ∧ (t,(e.dst s) 2) ∈ f.marks ∧
  e.dst s 2 ≠ f.dst t 2 ∧ planarDet e.vec f.vec ≠ 0

def PairOk (e f : Wire) : Prop :=
  ∀ s ∈ J, ∀ t ∈ J, projectsTogether (e.dst s) (f.dst t) →
    (e = f ∧ s = t) ∨
    (EndPt s ∧ EndPt t ∧ e.dst s = f.dst t) ∨ Cross e f s t

def SelfOk (e : Wire) : Prop :=
  (∀ s z, (s,z) ∈ e.marks → s ∈ K) ∧
  (∀ s z w, (s,z) ∈ e.marks → (s,w) ∈ e.marks → z = w) ∧
  (e.a.dst 0 ≠ e.b.dst 0 ∨ e.a.dst 1 ≠ e.b.dst 1)

def Marked (E : Set Wire) : Prop :=
  ∀ e ∈ E, ∀ t, e.hit t → ∃ f ∈ E, ∃ u ∈ J,
    projectsTogether (e.dst t) (f.dst u) ∧ e.dst t 2 ≠ f.dst u 2

structure Drawing (E : Set Wire) : Prop where
  fin : E.Finite
  one : ∀ e ∈ E, SelfOk e
  two : ∀ e ∈ E, ∀ f ∈ E, PairOk e f
  real : Marked E

def Lifts (H : Space ≃ₜ Space) (E : Set Wire) :=
  ∀ e ∈ E, ∀ t ∈ J, H (e.src t) = e.dst t

def Moves (H : unitInterval → (Space ≃ₜ Space)) : Prop :=
  Continuous (fun tx : unitInterval × Space => H tx.1 tx.2) ∧
  Continuous (fun tx : unitInterval × Space => (H tx.1).symm tx.2) ∧
  ∀ x, H 0 x = x

variable {n : ℕ} {P : PolygonalLink n} {e f : Wire} {E : Set Wire} {s t u : ℝ}
  {d d' : Bool} {H : Space ≃ₜ Space}

lemma Wire.trace_eq (e : Wire) : e.trace = e.src '' J := seg _ _
lemma Wire.zero_src (e : Wire) : e.src 0 = e.a.src := pt_zero _ _
lemma Wire.one_src (e : Wire) : e.src 1 = e.b.src := pt_one _ _
lemma Wire.zero_dst (e : Wire) : e.dst 0 = e.a.dst := pt_zero _ _
lemma Wire.one_dst (e : Wire) : e.dst 1 = e.b.dst := pt_one _ _

lemma rev_proj {a b : Space} (h : projectsTogether a b) : projectsTogether b a :=
  ⟨h.1.symm,h.2.symm⟩

lemma rev_det (a b : Space) : planarDet a b = -planarDet b a := by
  unfold planarDet
  ring

lemma PairOk.rev (h : PairOk e f) : PairOk f e := by
  intro s hs t ht hp
  rcases h t ht s hs (rev_proj hp) with ⟨rfl,rfl⟩|⟨ht',hs',he⟩|⟨a,b,c,k⟩
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr (Or.inl ⟨hs',ht',he.symm⟩)
  exact Or.inr (Or.inr ⟨b,a,c.symm,by rw [rev_det]; exact neg_ne_zero.mpr k⟩)

lemma SelfOk.ne (h : SelfOk e) : e.a.dst ≠ e.b.dst := by
  intro he
  rcases h.2.2 with hn|hn <;> exact hn (by rw [he])

lemma SelfOk.hit (h : SelfOk e) (ht : e.hit t) : t ∈ K := by
  obtain ⟨z,hz⟩ := ht
  exact h.1 _ z hz

lemma SelfOk.stop (h : SelfOk e) (hs : e.stop t) : t ∈ J := by
  rcases hs with (rfl|rfl)|hm
  · exact j0
  · exact j1
  exact Ioo_subset_Icc_self (h.hit hm)

lemma PairOk.eq (h : PairOk e f) (hs : s ∈ J) (ht : t ∈ J) (he : e.dst s = f.dst t) :
    (e = f ∧ s = t) ∨ (EndPt s ∧ EndPt t) := by
  rcases h s hs t ht (by rw [he]; exact ⟨rfl,rfl⟩) with h1|h2|h3
  · exact Or.inl h1
  · exact Or.inr ⟨h2.1,h2.2.1⟩
  · exact False.elim (h3.2.2.1 (congrFun he 2))

lemma PairOk.cross (h : PairOk e f) (hs : s ∈ J) (ht : t ∈ J)
    (hp : projectsTogether (e.dst s) (f.dst t)) (hne : e.dst s ≠ f.dst t) :
    Cross e f s t := by
  rcases h s hs t ht hp with ⟨rfl,rfl⟩|h2|h3
  · exact False.elim (hne rfl)
  · exact False.elim (hne h2.2.2)
  · exact h3

lemma not_end (h : t ∈ K) : ¬ EndPt t := by
  rintro (rfl|rfl)
  · exact lt_irrefl _ h.1
  · exact lt_irrefl _ h.2

lemma Lifts.src_ne (Hok : Lifts H E) (hw : Drawing E) (he : e ∈ E) : e.a.src ≠ e.b.src := by
  intro hh
  apply (hw.one e he).ne
  rw [← e.zero_dst,← e.one_dst,← Hok e he 0 j0,← Hok e he 1 j1,e.zero_src,e.one_src,hh]

lemma Lifts.meet (Hok : Lifts H E) (hw : Drawing E) (he : e ∈ E) (hf : f ∈ E)
    (hs : s ∈ K) (ht : t ∈ J) (hp : e.src s = f.src t) : e = f ∧ s = t := by
  have hs' := Ioo_subset_Icc_self hs
  exact ((hw.two e he f hf).eq hs' ht (by rw [← Hok e he s hs',← Hok f hf t ht,hp])).resolve_right
    (fun hw' => not_end hs hw'.1)

lemma in_trace (he : e ∈ E) : e.trace ⊆ traceSet E :=
  subset_iUnion₂_of_subset e he (Subset.refl _)

lemma traceSet_iff {x : Space} :
    x ∈ traceSet E ↔ ∃ e ∈ E, ∃ s ∈ J, e.src s = x := by
  simp only [traceSet,mem_iUnion₂,Wire.trace_eq,mem_image,exists_prop]

def flipT (d : Bool) (t : ℝ) := if d then t else 1-t

@[simp] lemma flipT_true (t : ℝ) : flipT true t = t := rfl
@[simp] lemma flipT_false (t : ℝ) : flipT false t = 1-t := rfl
@[simp] lemma flipT_flip (d : Bool) (t : ℝ) : flipT d (flipT d t) = t := by
  cases d <;> simp
lemma flipT_J (d : Bool) (ht : t ∈ J) : flipT d t ∈ J := by
  cases d
  · exact ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  exact ht
lemma flipT_K (d : Bool) (ht : t ∈ K) : flipT d t ∈ K := by
  cases d
  · exact ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  exact ht

def pick {α : Type} (x y : α) (d : Bool) : α := if d then x else y

def Wire.fromN (e : Wire) (d : Bool) := pick e.a e.b d
def Wire.toN (e : Wire) (d : Bool) := e.fromN (!d)

lemma Wire.pt_src (e : Wire) (d : Bool) (s : ℝ) :
    pt (e.fromN d).src (e.toN d).src s = e.src (flipT d s) := by
  cases d
  · exact (pt_flip _ _ _).symm
  rfl

lemma Wire.pt_dst (e : Wire) (d : Bool) (s : ℝ) :
    pt (e.fromN d).dst (e.toN d).dst s = e.dst (flipT d s) := by
  cases d
  · exact (pt_flip _ _ _).symm
  rfl

lemma Wire.start_trace (e : Wire) (d : Bool) : (e.fromN d).src ∈ e.trace := by
  cases d
  · exact right_mem_segment ℝ _ _
  exact left_mem_segment ℝ _ _

lemma Wire.rev_trace (e : Wire) (d : Bool) :
    segment ℝ (e.fromN d).src (e.toN d).src = e.trace := by
  cases d
  · exact segment_symm _ _ _
  rfl

lemma Wire.align (h : Aligned P d e.a.src e.b.src) :
    Aligned P true (e.fromN d).src (e.toN d).src := by
  cases d
  · exact h.rev
  exact h

lemma Wire.aligned_to (h : Aligned P d e.a.src e.b.src) :
    Aligned P false (e.fromN (!d)).src (e.toN (!d)).src := by
  cases d
  · exact h
  exact h.rev

lemma Wire.tip_ne (h : e.a.src ≠ e.b.src) (d : Bool) :
    (e.fromN d).src ≠ (e.toN d).src := by
  cases d
  · exact h.symm
  exact h

lemma Lifts.tip (Hok : Lifts H E) (he : e ∈ E) (d : Bool) :
    H (e.fromN d).src = (e.fromN d).dst := by
  have h := Hok e he _ (flipT_J d j0)
  rwa [← e.pt_src,← e.pt_dst,pt_zero,pt_zero] at h

end Wires

section Frames

/-! Enumerating directed edges. A polygon presenting the same set can have
additional vertices, even at points that become crossings after the move. -/

structure Frame {n : ℕ} (P : PolygonalLink n) (E : Set Wire) (H : Space ≃ₜ Space) where
  emb : P.embedded
  cover : P.carrier = traceSet E
  draw : Drawing E
  lift : Lifts H E
  dir : Wire → Bool
  aligned : ∀ e ∈ E, Aligned P (dir e) e.a.src e.b.src

variable {n : ℕ} {P : PolygonalLink n} {e f : Wire} {E : Set Wire}
  {H : Space ≃ₜ Space} {d d' : Bool} {s t : ℝ}

lemma frame_exists (emb : P.embedded) (cover : P.carrier = traceSet E)
    (draw : Drawing E) (lift : Lifts H E) : Nonempty (Frame P E H) := by
  classical
  have hex : ∀ e : Wire, ∃ d, e ∈ E → Aligned P d e.a.src e.b.src := by
    intro w
    by_cases hw : w ∈ E
    · obtain ⟨d,hd⟩ := aligned_exists emb (a := w.a.src) (b := w.b.src) (by rw [cover]; exact in_trace hw)
        (lift.src_ne draw hw)
      exact ⟨d,fun _ => hd⟩
    exact ⟨false,fun h => (hw h).elim⟩
  choose dir hd using hex
  exact ⟨emb,cover,draw,lift,dir,hd⟩

lemma Arc.ne (emb : P.embedded) {a b : Space} (h : Arc P true a b) : a ≠ b := by
  rintro rfl
  exact Bool.noConfusion (show true = false from Arc.unique emb h h.rev)

namespace Frame
variable (F : Frame P E H)

lemma sub (he : e ∈ E) (F : Frame P E H) : e.trace ⊆ P.carrier := by
  rw [F.cover]
  exact in_trace he

lemma tip_arc (he : e ∈ E) (d : Bool) :
    ∃ t ∈ K, Arc P (decide (F.dir e = d)) (e.fromN d).src (e.src (flipT d t)) := by
  have ha : Aligned P (decide (F.dir e = d)) (e.fromN d).src (e.toN d).src := by
    by_cases h : F.dir e = d
    · subst d
      rw [decide_eq_true_eq.mpr rfl]
      exact Wire.align (F.aligned e he)
    have heq : d = !(F.dir e) := by
      cases hd : F.dir e <;> cases d <;> simp_all
    rw [decide_eq_false h,heq]
    exact Wire.aligned_to (F.aligned e he)
  obtain ⟨t,ht,hArc⟩ := ha.first (by rw [Wire.rev_trace]; exact F.sub he)
    (Wire.tip_ne (F.lift.src_ne F.draw he) d)
  exact ⟨t,ht,by rwa [← Wire.pt_src]⟩

lemma diff_tips (he : e ∈ E) (hf : f ∈ E) (hh : (e.fromN d).src = (f.fromN d').src)
    (hd : decide (F.dir e = d) = decide (F.dir f = d')) : e = f := by
  obtain ⟨t,ht,ht'⟩ := F.tip_arc he d
  obtain ⟨u,hu,hu'⟩ := F.tip_arc hf d'
  rw [hd,hh] at ht'
  obtain ⟨r,hr,q,hq,heq⟩ := Arc.common F.emb ht' hu'
  rw [← hh,← e.pt_src] at heq
  have simple : ∀ (w : Wire) (b : Bool) (p v : ℝ),
      pt (w.fromN b).src (pt (w.fromN b).src (w.toN b).src p) v = w.src (flipT b (v*p)) := by
    intro w b p v
    have hp := pt_nested (w.fromN b).src (w.toN b).src 0 p v
    rwa [pt_zero,mul_zero,zero_add,w.pt_src b (v*p)] at hp
  rw [simple e d,hh,← f.pt_src,simple f d'] at heq
  have hk : ∀ {a b : ℝ}, a ∈ K → b ∈ K → a*b ∈ K :=
    fun h g => ⟨mul_pos h.1 g.1,mul_lt_one_of_nonneg_of_lt_one_left h.1.le h.2 g.2.le⟩
  exact (F.lift.meet F.draw he hf (flipT_K d (hk hr ht))
    (Ioo_subset_Icc_self (flipT_K d' (hk hq hu))) heq).1

lemma start_inj (F : Frame P E H) :
    Injective (fun w : E => (w.val.fromN (F.dir w.val)).src) := by
  intro e f hh
  exact Subtype.ext (F.diff_tips e.property f.property hh (by simp))

lemma end_inj (F : Frame P E H) :
    Injective (fun w : E => (w.val.toN (F.dir w.val)).src) := by
  intro e f hh
  exact Subtype.ext (F.diff_tips e.property f.property (d := !F.dir e) (d' := !F.dir f)
    hh (by simp))

lemma next_exists (F : Frame P E H) (w : E) :
    ∃ f : E, (w.val.toN (F.dir w)).src = (f.val.fromN (F.dir f)).src := by
  let x := (w.val.toN (F.dir w)).src
  obtain ⟨⟨i,v⟩,hv⟩ := F.sub w.property (w.val.start_trace (!F.dir w))
  change P.point i v = x at hv
  let : Finite E := F.draw.fin
  obtain ⟨f,hf,t,ht,ht'⟩ := finite_right (fun f : E => f.val.trace)
    (fun _ => seg_closed _ _) (f := P.point i) (pt_cont _ _) v.property.2 (by
      intro r hr
      have hc := pin_carrier P i (t := r) ⟨v.property.1.trans hr.1.le,hr.2⟩
      rw [F.cover,traceSet] at hc
      obtain ⟨g,hg,hw⟩ := mem_iUnion₂.mp hc
      exact ⟨⟨g,hg⟩,hw⟩)
  change P.point i v ∈ f.val.trace at hf
  change P.point i t ∈ f.val.trace at ht'
  rw [← Wire.rev_trace f.val (F.dir f),seg] at hf ht'
  obtain ⟨s,hs,hs'⟩ := hf
  obtain ⟨u,hu,hu'⟩ := ht'
  have hA : Arc P true (pt (f.val.fromN (F.dir f)).src (f.val.toN (F.dir f)).src s)
      (pt (f.val.fromN (F.dir f)).src (f.val.toN (F.dir f)).src u) :=
    ⟨i,v,t,⟨v.property.1,v.property.2.le⟩,⟨v.property.1.trans ht.1.le,ht.2⟩,ht.1,hs'.symm,hu'.symm⟩
  have hsu : s < u := by
    rcases lt_trichotomy s u with h|rfl|h
    · exact h
    · exact (Arc.ne F.emb hA rfl).elim
    exact False.elim (Bool.noConfusion ((Wire.align (F.aligned _ f.property)) hu hs h hA.rev))
  have hs0 : s = 0 := by
    by_contra hn
    have hw := w.val.pt_src (F.dir w) 1
    rw [pt_one] at hw
    rw [Wire.pt_src,hv] at hs'
    have hsame := F.lift.meet F.draw f.property w.property
      (flipT_K (F.dir f) ⟨lt_of_le_of_ne hs.1 (Ne.symm hn),hsu.trans_le hu.2⟩)
      (flipT_J (F.dir w) j1) (hs'.trans hw)
    have hm := flipT_K (F.dir f) (t := s) ⟨lt_of_le_of_ne hs.1 (Ne.symm hn),hsu.trans_le hu.2⟩
    rw [hsame.2] at hm
    exact not_end hm (by cases F.dir w <;> simp [EndPt])
  rw [hs0, pt_zero,hv] at hs'
  exact ⟨f,hs'.symm⟩

end Frame

end Frames

section Tour

variable {n v : ℕ} {P : PolygonalLink n} {E : Set Wire} {H : Space ≃ₜ Space} {F : Frame P E H}

structure Tour (F : Frame P E H) (v : ℕ) where
  idx : Fin v ≃ E
  succ : Equiv.Perm (Fin v)
  chain : ∀ i, (((idx i).val).toN (F.dir (idx i))).src =
    (((idx (succ i)).val).fromN (F.dir (idx (succ i)))).src

lemma tour_exists (F : Frame P E H) : ∃ v, Nonempty (Tour F v) := by
  classical
  let _ := F.draw.fin.fintype
  let v := Fintype.card E
  let A : Fin v ≃ E := (Fintype.equivFin E).symm
  choose g hg using F.next_exists
  have hi : Injective g := by
    intro u w h
    apply F.end_inj
    exact (hg u).trans (by rw [h]; exact (hg w).symm)
  let σ := Equiv.ofBijective g ⟨hi,hi.surjective_of_finite (Equiv.refl _)⟩
  refine ⟨v,⟨A,(A.trans σ).trans A.symm,?_⟩⟩
  intro i
  simp only [Equiv.trans_apply,Equiv.apply_symm_apply]
  exact hg (A i)

namespace Tour

variable (T : Tour F v)

def wire (i : Fin v) := (T.idx i).val
def sign (i : Fin v) := F.dir (T.wire i)

lemma mem (i : Fin v) : T.wire i ∈ E := (T.idx i).property

lemma inj : Injective T.wire := fun _ _ h => T.idx.injective (Subtype.ext h)

lemma onto {e : Wire} (h : e ∈ E) : ∃ i, T.wire i = e := by
  obtain ⟨i,hi⟩ := T.idx.surjective ⟨e,h⟩
  exact ⟨i,congrArg Subtype.val hi⟩

def link : PolygonalLink v where
  vertex i := ((T.wire i).fromN (T.sign i)).dst
  next := T.succ

lemma join (i : Fin v) : T.link.vertex (T.link.next i) =
    ((T.wire i).toN (T.sign i)).dst := by
  change ((T.wire (T.succ i)).fromN (T.sign (T.succ i))).dst = ((T.wire i).fromN (!T.sign i)).dst
  rw [← F.lift.tip (T.mem _),← F.lift.tip (T.mem i)]
  exact congrArg H (T.chain i).symm

lemma point (i : Fin v) (t : ℝ) :
    T.link.point i t = (T.wire i).dst (flipT (T.sign i) t) := by
  rw [← Wire.pt_dst,PolygonalLink.point,T.join]
  rfl

lemma image_pt (i : Fin v) {t : ℝ} (ht : t ∈ J) :
    H (pt ((T.wire i).fromN (T.sign i)).src ((T.wire i).toN (T.sign i)).src t) =
      T.link.point i t := by
  rw [T.point,Wire.pt_src,F.lift _ (T.mem i) _ (flipT_J _ ht)]

lemma carrier : H '' P.carrier = T.link.carrier := by
  rw [F.cover]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨e,he,hy⟩ := mem_iUnion₂.mp hy
    obtain ⟨i,rfl⟩ := T.onto he
    rw [← Wire.rev_trace _ (T.sign i),seg] at hy
    obtain ⟨t,ht,rfl⟩ := hy
    rw [T.image_pt _ ht]
    exact pin_carrier _ i ht
  rintro ⟨⟨i,t⟩,rfl⟩
  have hj : t.val ∈ J := ⟨t.property.1,t.property.2.le⟩
  refine ⟨_,in_trace (T.mem i) ?_,T.image_pt i hj⟩
  rw [← Wire.rev_trace _ (T.sign i),seg]
  exact ⟨t,hj,rfl⟩

lemma vertex_inj : Injective T.link.vertex := by
  intro i j he
  change ((T.wire i).fromN (T.sign i)).dst = ((T.wire j).fromN (T.sign j)).dst at he
  rw [← F.lift.tip (T.mem i),← F.lift.tip (T.mem j)] at he
  exact T.idx.injective (F.start_inj (H.injective he))

lemma positive (T : Tour F v) : 0 < v := by
  let i : Fin n := ⟨0,F.emb.1⟩
  have hh := pin_carrier P i j0
  rw [F.cover,traceSet_iff] at hh
  obtain ⟨e,he,_⟩ := hh
  obtain ⟨j,_⟩ := T.onto he
  exact j.pos

lemma embedded : T.link.embedded := by
  refine ⟨T.positive,?_⟩
  rintro ⟨i,⟨s,hs⟩⟩ ⟨j,⟨t,ht⟩⟩ he
  change T.link.point i s = T.link.point j t at he
  have he' := he
  rw [T.point,T.point] at he'
  rcases (F.draw.two _ (T.mem i) _ (T.mem j)).eq
      (flipT_J _ ⟨hs.1,hs.2.le⟩) (flipT_J _ ⟨ht.1,ht.2.le⟩) he' with ⟨h,k⟩ | ⟨h,k⟩
  · obtain rfl := T.inj h
    have : s = t := by simpa using congrArg (flipT (T.sign i)) k
    subst t
    rfl
  have h0 : ∀ {r : ℝ}, r ∈ Ico (0 : ℝ) 1 → ∀ d, EndPt (flipT d r) → r = 0 := by
    rintro r hr d hd
    by_contra hn
    exact not_end (flipT_K d ⟨lt_of_le_of_ne hr.1 (Ne.symm hn),hr.2⟩) hd
  obtain rfl := h0 hs _ h
  obtain rfl := h0 ht _ k
  rw [pzero,pzero] at he
  obtain rfl := T.vertex_inj he
  rfl

lemma oriented (T : Tour F v) {G : unitInterval → (Space ≃ₜ Space)}
    (hg : Moves G) (hh : G 1 = H) : OrientedIsotopic P T.link := by
  refine ⟨G,hg.1,hg.2.1,hg.2.2,?_,?_⟩
  · rw [hh]
    exact T.carrier
  intro i j s t u w hs hst ht hu hw h1 h2 _
  rw [hh,← T.image_pt j hu] at h1
  rw [hh,← T.image_pt j hw] at h2
  have ha : Arc P true
      (pt ((T.wire j).fromN (T.sign j)).src ((T.wire j).toN (T.sign j)).src u)
      (pt ((T.wire j).fromN (T.sign j)).src ((T.wire j).toN (T.sign j)).src w) :=
    ⟨i,s,t,⟨hs,hst.le.trans ht⟩,⟨hs.trans hst.le,ht⟩,hst,H.injective h1,H.injective h2⟩
  rcases lt_trichotomy u w with h|rfl|h
  · exact h
  · exact (ha.ne F.emb rfl).elim
  · exact False.elim (Bool.noConfusion (Wire.align (F.aligned _ (T.mem j)) hw hu h ha.rev))

end Tour

end Tour

section Projection

/-! Turning a regular projection into a Diagram. -/

variable {v : ℕ} {Q : PolygonalLink v} {p q r : Position v}

lemma space_eq {x y : Space} (hp : projectsTogether x y) (hz : x 2 = y 2) : x = y := by
  ext i
  fin_cases i
  · exact hp.1
  · exact hp.2
  · exact hz

def Double (Q : PolygonalLink v) (p q : Position v) : Prop :=
  p ≠ q ∧ projectsTogether (Q.atPosition p) (Q.atPosition q)

lemma Double.rev (h : Double Q p q) : Double Q q p := ⟨h.1.symm,rev_proj h.2⟩

structure Regular (Q : PolygonalLink v) : Prop where
  emb : Q.embedded
  inner : ∀ {p q}, Double Q p q → 0 < p.2.val
  det : ∀ {p q}, Double Q p q →
    planarDet (Q.edgeVector p.1) (Q.edgeVector q.1) ≠ 0
  uniq : ∀ {p q r}, Double Q p q → Double Q p r → q = r

lemma param_unique {p' q' : Position v} (reg : Regular Q)
    (h : Double Q p q) (h' : Double Q p' q')
    (hp : p.1 = p'.1) (hq : q.1 = q'.1) : p = p' := by
  obtain ⟨i,⟨s,hs⟩⟩ := p
  obtain ⟨j,⟨t,ht⟩⟩ := q
  obtain ⟨i',⟨u,hu⟩⟩ := p'
  obtain ⟨j',⟨w,hw⟩⟩ := q'
  change i = i' at hp
  change j = j' at hq
  subst i' j'
  have hdet := reg.det h
  have h0 := h.2.1
  have h1 := h.2.2
  have h0' := h'.2.1
  have h1' := h'.2.2
  suffices s = u by subst u; rfl
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (s-u)*planarDet (Q.edgeVector i) (Q.edgeVector j) = 0
    from ?_)).resolve_right hdet
  simp only [PolygonalLink.atPosition,PolygonalLink.point,PolygonalLink.edgeVector,
    planarDet,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at h0 h1 h0' h1' ⊢
  linear_combination (Q.vertex (Q.next j) 1 - Q.vertex j 1) * (h0 - h0') -
    (Q.vertex (Q.next j) 0 - Q.vertex j 0) * (h1 - h1')

def Above (Q : PolygonalLink v) := {z : Position v × Position v |
  Double Q z.1 z.2 ∧ Q.atPosition z.2 2 < Q.atPosition z.1 2}

lemma above_finite (reg : Regular Q) : Finite (Above Q) := by
  apply Finite.of_injective (fun z : Above Q => (z.val.1.1,z.val.2.1))
  intro x y h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Subtype.ext (Prod.ext (param_unique reg x.property.1 y.property.1 h1 h2)
    (param_unique reg x.property.1.rev y.property.1.rev h2 h1))

def br (z : Above Q) (b : Bool) : Position v := if b then z.val.1 else z.val.2

lemma br_double (z : Above Q) (b : Bool) : Double Q (br z b) (br z (!b)) := by
  cases b
  · exact z.property.1.rev
  exact z.property.1

lemma br_inj (reg : Regular Q) {x y : Above Q} {a b : Bool} (he : br x a = br y b) :
    x = y ∧ a = b := by
  have h := br_double x a
  rw [he] at h
  have ht := reg.uniq h (br_double y b)
  have hx := x.property.2
  have hy := y.property.2
  cases a <;> cases b
  · exact ⟨Subtype.ext (Prod.ext ht he),rfl⟩
  · change x.val.2 = y.val.1 at he
    change x.val.1 = y.val.2 at ht
    rw [he,ht] at hx
    exact False.elim (hy.not_ge hx.le)
  · change x.val.1 = y.val.2 at he
    change x.val.2 = y.val.1 at ht
    rw [he,ht] at hx
    exact False.elim (hy.not_ge hx.le)
  · exact ⟨Subtype.ext (Prod.ext he ht),rfl⟩

lemma diagram_exists (reg : Regular Q) : ∃ c, ∃ D : Diagram v c, D.link = Q := by
  classical
  let : Finite (Above Q) := above_finite reg
  let _ := Fintype.ofFinite (Above Q)
  let m := Fintype.card (Above Q)
  let A : Fin m ≃ Above Q := (Fintype.equivFin _).symm
  refine ⟨m,⟨Q,reg.emb,fun i b => br (A i) b,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · rintro ⟨i,a⟩ ⟨j,b⟩ he
    have hw := br_inj reg (x := A i) (y := A j) (a := a) (b := b) he
    exact Prod.ext (A.injective hw.1) hw.2
  · exact fun i b => reg.inner (br_double (A i) b)
  · exact fun i => reg.det (A i).property.1
  · exact fun i => (A i).property.1.2
  · exact fun i => (A i).property.2
  · intro p q hn hp
    have h : Double Q p q := ⟨hn,hp⟩
    have hz : Q.atPosition p 2 ≠ Q.atPosition q 2 :=
      fun he => hn (reg.emb.2 (space_eq hp he))
    rcases lt_or_gt_of_ne hz with hh|hh
    · obtain ⟨i,hi⟩ := A.surjective ⟨(q,p),h.rev,hh⟩
      exact ⟨i,false,by rw [hi]; rfl,by rw [hi]; rfl⟩
    obtain ⟨i,hi⟩ := A.surjective ⟨(p,q),h,hh⟩
    exact ⟨i,true,by rw [hi]; rfl,by rw [hi]; rfl⟩

namespace Tour
variable {n : ℕ} {P : PolygonalLink n} {E : Set Wire} {H : Space ≃ₜ Space}
    {F : Frame P E H} (T : Tour F v)

def coord (p : Position v) := flipT (T.sign p.1) p.2.val

lemma coord_J (p : Position v) : T.coord p ∈ J :=
  flipT_J _ ⟨p.2.property.1,p.2.property.2.le⟩

lemma at_coord (p : Position v) : T.link.atPosition p = (T.wire p.1).dst (T.coord p) :=
  T.point _ _

lemma cross (h : Double T.link p q) : Cross (T.wire p.1) (T.wire q.1) (T.coord p) (T.coord q) := by
  apply (F.draw.two _ (T.mem p.1) _ (T.mem q.1)).cross (T.coord_J p) (T.coord_J q)
  · rw [← T.at_coord,← T.at_coord]
    exact h.2
  rw [← T.at_coord,← T.at_coord]
  exact T.embedded.2.ne h.1

lemma vector (i : Fin v) : T.link.edgeVector i =
    if T.sign i then (T.wire i).vec else -(T.wire i).vec := by
  rw [PolygonalLink.edgeVector,T.join]
  change ((T.wire i).toN (T.sign i)).dst - ((T.wire i).fromN (T.sign i)).dst = _
  cases T.sign i
  · exact (neg_sub _ _).symm
  rfl

lemma regular : Regular T.link where
  emb := T.embedded
  inner := by
    intro p q h
    have hh := (F.draw.one _ (T.mem p.1)).hit ⟨_,(T.cross h).1⟩
    have hb := flipT_K (T.sign p.1) hh
    rw [coord, flipT_flip] at hb
    exact hb.1
  det := by
    intro p q h
    have hh := (T.cross h).2.2.2
    rw [T.vector,T.vector]
    split <;> split <;> simp only [planarDet,Pi.neg_apply] at hh ⊢ <;>
      intro he <;> apply hh <;> linarith only [he]
  uniq := by
    intro p q r h h'
    have hz := (F.draw.one _ (T.mem p.1)).2.1 _ _ _ (T.cross h).1 (T.cross h').1
    rw [← T.at_coord,← T.at_coord] at hz
    exact T.embedded.2 (space_eq ⟨h.2.1.symm.trans h'.2.1,h.2.2.symm.trans h'.2.2⟩ hz)

end Tour

end Projection

section Colors

/-! Quotient classes as colors on rays. -/

variable {v m : ℕ} {Q : PolygonalLink v} {C : Type}

def MeetAt (Q : PolygonalLink v) (x : Space) : Prop :=
  ∃ y ∈ Q.carrier, projectsTogether x y ∧ x ≠ y

def Qstop (Q : PolygonalLink v) (i : Fin v) (s : ℝ) :=
  EndPt s ∨ MeetAt Q (Q.point i s)

structure Painted (Q : PolygonalLink v) (k : Space → Bool → C) : Prop where
  vertex : ∀ i b, k (Q.vertex i) b = k (Q.vertex i) true
  turn : ∀ x ∈ Q.carrier, ∀ y ∈ Q.carrier, projectsTogether x y → x ≠ y →
    ∀ b, k x b = k y (!b)
  run : ∀ i s t, s ∈ J → t ∈ J → s < t → Qstop Q i s → Qstop Q i t →
    (∀ r ∈ Ioo s t, ¬ MeetAt Q (Q.point i r)) → k (Q.point i s) true = k (Q.point i t) false
  full : ∀ c, ∃ i t, t ∈ J ∧ Qstop Q i t ∧ ∃ b, k (Q.point i t) b = c

namespace Rays

variable (D : Diagram v m)

def key : StateVertex v m → Bool → Space × Bool
  | .inl i, b => (D.link.vertex i,b)
  | .inr (i,o,f), _ => (D.link.atPosition (D.branch i o),f)

lemma vertex_distinct (i : Fin v) (j : Fin m) (o : Bool) :
    D.link.vertex i ≠ D.link.atPosition (D.branch j o) := by
  intro h
  have he := D.embedded.2 (a₁ := (i,⟨0,le_rfl,zero_lt_one⟩)) (a₂ := D.branch j o)
    ((pzero _ _).trans h)
  exact (D.interiorBranch j o).ne (congrArg (fun x : Position v => x.2.val) he)

lemma key_unique {x y : StateVertex v m} {b d : Bool} (he : key D x b = key D y d) :
    x = y := by
  have hp := congrArg Prod.fst he
  have hf := congrArg Prod.snd he
  rcases x with i|⟨i,o,f⟩ <;> rcases y with j|⟨j,p,g⟩
  · have ht := D.embedded.2 (a₁ := (i,⟨0,le_rfl,zero_lt_one⟩))
      (a₂ := (j,⟨0,le_rfl,zero_lt_one⟩)) ((pzero _ _).trans (hp.trans (pzero _ _).symm))
    exact congrArg Sum.inl (congrArg Prod.fst ht)
  · exact (vertex_distinct D i j p hp).elim
  · exact (vertex_distinct D j i o hp.symm).elim
  have hh : (i,o) = (j,p) := D.distinctBranches
    (a₁ := (i,o)) (a₂ := (j,p)) (D.embedded.2 hp)
  change f = g at hf
  cases hh
  subst g
  rfl

def color (x : Space) (b : Bool) : Quot D.seifertAdj := by
  classical
  exact Quot.mk _ (if h : ∃ a, ∃ d, key D a d = (x,b) then h.choose
    else .inl ⟨0,D.embedded.1⟩)

lemma read_key (a : StateVertex v m) (b : Bool) :
    color D (key D a b).1 (key D a b).2 = Quot.mk D.seifertAdj a := by
  have h : ∃ z, ∃ d, key D z d = key D a b := ⟨a,b,rfl⟩
  unfold color
  rw [Prod.mk.eta, dif_pos h]
  obtain ⟨d,hd⟩ := h.choose_spec
  rw [key_unique D hd]

lemma vcol (i : Fin v) (b : Bool) :
    color D (D.link.vertex i) b = Quot.mk D.seifertAdj (.inl i) := read_key D (.inl i) b

lemma ccol (i : Fin m) (o b : Bool) : color D (D.link.atPosition (D.branch i o)) b =
    Quot.mk D.seifertAdj (.inr (i,o,b)) := read_key D (.inr (i,o,b)) true

lemma switch (x : Space) (hx : x ∈ D.link.carrier) (y : Space) (hy : y ∈ D.link.carrier)
    (hp : projectsTogether x y) (hne : x ≠ y) (b : Bool) :
    color D x b = color D y (!b) := by
  obtain ⟨p,rfl⟩ := hx
  obtain ⟨q,rfl⟩ := hy
  obtain ⟨i,o,rfl,rfl⟩ := D.allDoublePoints p q (ne_of_apply_ne D.link.atPosition hne) hp
  rw [ccol,ccol]
  cases o
  · symm
    exact Quot.sound (Or.inr ⟨i,!b,rfl,by simp⟩)
  exact Quot.sound (Or.inr ⟨i,b,rfl,rfl⟩)

lemma crossing (i : Fin m) (o : Bool) :
    MeetAt D.link (D.link.atPosition (D.branch i o)) := by
  refine ⟨_,⟨D.branch i (!o),rfl⟩,?_,?_⟩
  · cases o
    · exact rev_proj (D.doublePoint i)
    exact D.doublePoint i
  intro he
  have h : (i,o) = (i,!o) :=
    D.distinctBranches (a₁ := (i,o)) (a₂ := (i,!o)) (D.embedded.2 he)
  cases o <;> simp at h

lemma endpoint (i : Fin v) (t : ℝ) (b : Bool) (ht : t ∈ J)
    (h : Qstop D.link i t) (hb : if b then t < 1 else 0 < t) :
    ∃ z, D.isEndpoint i b t z ∧ color D (D.link.point i t) b = Quot.mk D.seifertAdj z := by
  rcases h with (rfl|rfl)|⟨y,⟨q,rfl⟩,hp,hne⟩
  · cases b
    · exact (lt_irrefl (0 : ℝ) hb).elim
    exact ⟨.inl i,⟨rfl,rfl⟩,by rw [pzero,vcol]⟩
  · cases b
    · exact ⟨.inl (D.link.next i),⟨rfl,rfl⟩,by rw [pone,vcol]⟩
    exact (lt_irrefl (1 : ℝ) hb).elim
  rcases ht.2.eq_or_lt with rfl|hlt
  · rw [pone] at hp hne
    let p : Position v := (D.link.next i,⟨0,le_rfl,zero_lt_one⟩)
    have he : D.link.atPosition p = D.link.vertex (D.link.next i) := pzero _ _
    rw [← he] at hp hne
    obtain ⟨j,o,hp',_⟩ := D.allDoublePoints p q (ne_of_apply_ne _ hne) hp
    exact ((D.interiorBranch j o).ne (congrArg (fun p : Position v => p.2.val) hp')).elim
  let p : Position v := (i,⟨t,ht.1,hlt⟩)
  obtain ⟨j,o,hp',_⟩ := D.allDoublePoints p q
    (ne_of_apply_ne D.link.atPosition (show D.link.atPosition p ≠ _ from hne)) hp
  refine ⟨.inr (j,o,b),⟨congrArg Prod.fst hp'.symm,congrArg (fun p : Position v => p.2.val) hp'.symm,rfl⟩,?_⟩
  change color D (D.link.atPosition p) b = _
  rw [hp',ccol]

lemma painted : Painted D.link (color D) where
  vertex i b := by rw [vcol,vcol]
  turn := switch D
  run := by
    intro i s t hs ht hst ha hb hgap
    obtain ⟨a,he,he'⟩ := endpoint D i s true hs ha (hst.trans_le ht.2)
    obtain ⟨b,hf,hf'⟩ := endpoint D i t false ht hb (hs.1.trans_lt hst)
    rw [he',hf']
    apply Quot.sound
    refine Or.inl ⟨i,s,t,hst,he,hf,?_⟩
    intro j o hij hw
    apply hgap _ hw
    rw [← hij]
    exact crossing D j o
  full := by
    intro c
    induction c using Quot.inductionOn with
    | _ a =>
      rcases a with i|⟨i,o,f⟩
      · exact ⟨i,0,j0,Or.inl (Or.inl rfl),true,by rw [pzero,vcol]⟩
      exact ⟨(D.branch i o).1,(D.branch i o).2,⟨(D.branch i o).2.property.1,
        (D.branch i o).2.property.2.le⟩,Or.inr (crossing D i o),f,ccol D i o f⟩

end Rays

end Colors

section Flow

variable {v n : ℕ} {P : PolygonalLink n} {E E' : Set Wire} {H : Space ≃ₜ Space}
  {F : Frame P E H} {C : Type} {e f : Wire} {s t : ℝ}

structure Ink (C : Type) where
  dir : Wire → Bool
  k : Space → Bool → C

def Ink.atN (A : Ink C) (x : Node) := A.k x.dst true

def Ink.seen (A : Ink C) (E : Set Wire) : Set C :=
  {c | ∃ e ∈ E, ∃ t, e.stop t ∧ ∃ b, A.k (e.dst t) b = c}

structure Flow (P : PolygonalLink n) (A : Ink C) (E : Set Wire) : Prop where
  along : ∀ e ∈ E, Aligned P (A.dir e) e.a.src e.b.src
  cord : ∀ e ∈ E, e.trace ⊆ P.carrier ∧ e.a.src ≠ e.b.src
  tip : ∀ e ∈ E, ∀ t, EndPt t → ∀ b, A.k (e.dst t) b = A.k (e.dst t) true
  turn : ∀ e ∈ E, ∀ f ∈ E, ∀ s ∈ J, ∀ t ∈ J, projectsTogether (e.dst s) (f.dst t) →
    e.dst s 2 ≠ f.dst t 2 → ∀ b, A.k (e.dst s) b = A.k (f.dst t) (!b)
  run : ∀ e ∈ E, ∀ s t, e.stop s → e.stop t → s < t →
    (∀ r ∈ Ioo s t, ¬ e.hit r) → A.k (e.dst s) (A.dir e) = A.k (e.dst t) (!A.dir e)

lemma Flow.sub {A : Ink C} (h : Flow P A E) (hs : E' ⊆ E) : Flow P A E' where
  along e he := h.along e (hs he)
  cord e he := h.cord e (hs he)
  tip e he := h.tip e (hs he)
  turn e he f hf := h.turn e (hs he) f (hs hf)
  run e he := h.run e (hs he)

lemma flipEnd (d : Bool) (h : EndPt t) : EndPt (flipT d t) := by
  rcases h with rfl|rfl <;> cases d <;> simp [EndPt]

namespace Tour

variable (T : Tour F v)

lemma covers {x : Space} :
    x ∈ T.link.carrier ↔ ∃ e ∈ E, ∃ t ∈ J, e.dst t = x := by
  rw [← T.carrier,F.cover]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨e,he,t,ht,rfl⟩ := traceSet_iff.mp hy
    exact ⟨e,he,t,ht,(F.lift _ he _ ht).symm⟩
  rintro ⟨e,he,t,ht,rfl⟩
  exact ⟨_,traceSet_iff.mpr ⟨e,he,t,ht,rfl⟩,F.lift e he t ht⟩

lemma contains (he : e ∈ E) (hs : s ∈ J) (T : Tour F v) : e.dst s ∈ T.link.carrier :=
  T.covers.mpr ⟨e,he,s,hs,rfl⟩

lemma hit_iff (he : e ∈ E) (hs : s ∈ J) (T : Tour F v) :
    e.hit s ↔ MeetAt T.link (e.dst s) := by
  constructor
  · intro h
    obtain ⟨f,hf,t,ht,hp,hn⟩ := F.draw.real e he s h
    exact ⟨_,T.contains hf ht,hp,fun hh => hn (congrFun hh 2)⟩
  rintro ⟨x,hx,hp,hn⟩
  obtain ⟨f,hf,t,ht,rfl⟩ := T.covers.mp hx
  exact ⟨_,((F.draw.two e he f hf).cross hs ht hp hn).1⟩

lemma stop_iff (i : Fin v) (hs : s ∈ J) :
    Qstop T.link i s ↔ (T.wire i).stop (flipT (T.sign i) s) := by
  unfold Qstop Wire.stop
  rw [T.point,← T.hit_iff (T.mem i) (flipT_J (T.sign i) hs)]
  exact or_congr (Iff.intro (flipEnd _) fun h => by simpa using flipEnd (T.sign i) h) Iff.rfl

lemma flow {k : Space → Bool → C} (hp : Painted T.link k) : Flow P ⟨F.dir,k⟩ E where
  along := F.aligned
  cord e he := ⟨F.sub he,F.lift.src_ne F.draw he⟩
  tip := by
    intro e he t ht b
    obtain ⟨i,rfl⟩ := T.onto he
    let u := flipT (T.sign i) t
    have he' := T.point i u
    dsimp only [u] at he'
    rw [flipT_flip] at he'
    change k _ _ = k _ _
    rw [← he']
    rcases flipEnd (T.sign i) ht with h|h
    · rw [h,pzero]; exact hp.vertex _ _
    rw [h,pone]; exact hp.vertex _ _
  turn := by
    intro e he f hf s hs t ht h hn b
    exact hp.turn _ (T.contains he hs) _ (T.contains hf ht) h (fun heq => hn (congrFun heq 2)) b
  run := by
    intro e he s t hs ht hst hg
    obtain ⟨i,rfl⟩ := T.onto he
    have hj := (F.draw.one _ he).stop hs
    have hj' := (F.draw.one _ he).stop ht
    have aux : ∀ u w, u ∈ J → w ∈ J → u < w →
        (T.wire i).stop (flipT (T.sign i) u) → (T.wire i).stop (flipT (T.sign i) w) →
        (∀ r ∈ Ioo u w, ¬ (T.wire i).hit (flipT (T.sign i) r)) →
        k ((T.wire i).dst (flipT (T.sign i) u)) true =
        k ((T.wire i).dst (flipT (T.sign i) w)) false := by
      intro u w hu hw huw h1 h2 h3
      rw [← T.point,← T.point]
      apply hp.run i u w hu hw huw ((T.stop_iff _ hu).mpr h1) ((T.stop_iff _ hw).mpr h2)
      intro r hr
      rw [T.point,← T.hit_iff (T.mem i) (flipT_J _ ⟨hu.1.trans hr.1.le,hr.2.le.trans hw.2⟩)]
      exact h3 r hr
    change k _ (T.sign i) = k _ (!(T.sign i))
    cases hd : T.sign i
    · specialize aux (1-t) (1-s) (flipT_J false hj') (flipT_J false hj) (by linarith)
      simp only [hd,flipT_false,sub_sub_cancel] at aux
      exact (aux ht hs fun r hr => hg _ ⟨by linarith [hr.2],by linarith [hr.1]⟩).symm
    simp only [hd,flipT_true] at aux
    exact aux s t hj hj' hst hs ht hg

lemma all_seen {k : Space → Bool → C} (hp : Painted T.link k) :
    (Ink.mk F.dir k).seen E = univ := by
  apply eq_univ_of_forall
  intro c
  obtain ⟨i,t,ht,hs,b,hb⟩ := hp.full c
  rw [T.point] at hb
  exact ⟨T.wire i,T.mem i,_,(T.stop_iff i ht).mp hs,b,hb⟩

end Tour

theorem estimate (emb : P.embedded) (cover : P.carrier = traceSet E)
    (draw : Drawing E) {G : unitInterval → (Space ≃ₜ Space)}
    (mv : Moves G) (lift : Lifts (G 1) E) (b : ℕ)
    (bound : ∀ (C : Type) [Finite C] (A : Ink C), Flow P A E → A.seen E = univ →
      Nat.card C ≤ b) : braidIndex P ≤ b := by
  obtain ⟨F⟩ := frame_exists emb cover draw lift
  obtain ⟨v,⟨T⟩⟩ := tour_exists F
  obtain ⟨c,D,hd⟩ := diagram_exists T.regular
  have ho := T.oriented mv rfl
  rw [← hd] at ho
  apply le_trans (Nat.sInf_le (s := {k | ∃ (j l : ℕ) (M : Diagram j l),
    OrientedIsotopic P M.link ∧ M.seifertCircles = k})
      (m := D.seifertCircles) ⟨v,c,D,ho,rfl⟩)
  have hp := Rays.painted D
  rw [hd] at hp
  exact bound _ _ (T.flow hp) (T.all_seen hp)

end Flow

section Motion

/-! Simultaneous ambient motion. The first shear resets heights. The second
and third shears slide just the parts past height one on the chosen side. -/

/- An assignment on the projected segments descends to their compact
union if it agrees on each fiber. Tietze extension supplies a continuous
displacement on the whole coordinate plane. -/
lemma extend_fiber {X : Type} [TopologicalSpace X] [CompactSpace X]
    (f : X → ℝ × ℝ) (g : X → ℝ) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x y, f x = f y → g x = g y) :
    ∃ k : C(ℝ × ℝ, ℝ), ∀ x, k (f x) = g x := by
  classical
  let F : X → range f := fun x => ⟨f x,mem_range_self x⟩
  have hc : Continuous F := hf.subtype_mk _
  have ho : Surjective F := by
    rintro ⟨y,x,rfl⟩
    exact ⟨x,rfl⟩
  have hQ := hc.isClosedMap.isQuotientMap hc ho
  choose j hj using ho
  have he : ∀ x, g (j (F x)) = g x := fun x => h _ _ (congrArg Subtype.val (hj (F x)))
  have hgj : Continuous (g ∘ j) := by
    rw [hQ.continuous_iff]
    have heq : (g ∘ j) ∘ F = g := funext he
    rwa [heq]
  obtain ⟨k,hk⟩ := ContinuousMap.exists_restrict_eq (isCompact_range hf).isClosed ⟨_,hgj⟩
  refine ⟨k,fun x => ?_⟩
  exact (DFunLike.congr_fun hk (F x)).trans (he x)

variable {E : Set Wire}

def zPair (e f : Wire) : Prop :=
  ∀ s ∈ J, ∀ t ∈ J, projectsTogether (e.src s) (f.src t) →
    e.dst s 2 - e.src s 2 = f.dst t 2 - f.src t 2

def yPair (e f : Wire) : Prop :=
  ∀ s ∈ J, ∀ t ∈ J, e.src s 0 = f.src t 0 → e.dst s 2 = f.dst t 2 →
    e.dst s 1 - e.src s 1 = f.dst t 1 - f.src t 1

def bump (z : ℝ) : ℝ := max 0 (z - 1)

def xOk (σ : ℝ) (e : Wire) := ∀ t ∈ J, e.dst t 0 = e.src t 0 + 6/5 * bump (σ * e.dst t 2)

structure Shearable (σ : ℝ) (E : Set Wire) : Prop where
  z : ∀ e ∈ E, ∀ f ∈ E, zPair e f
  y : ∀ e ∈ E, ∀ f ∈ E, yPair e f
  x : ∀ e ∈ E, xOk σ e

lemma cart_eta (x : Space) : cart (x 0) (x 1) (x 2) = x := by
  ext i
  fin_cases i <;> rfl

lemma cont_cart {X : Type} [TopologicalSpace X] {x y z : X → ℝ}
    (hx : Continuous x) (hy : Continuous y) (hz : Continuous z) :
    Continuous fun a => cart (x a) (y a) (z a) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

def liftZ (u : C(ℝ × ℝ, ℝ)) (t : ℝ) (x : Space) : Space :=
  cart (x 0) (x 1) (x 2 + t * u (x 0,x 1))
def liftY (v : C(ℝ × ℝ, ℝ)) (t : ℝ) (x : Space) : Space :=
  cart (x 0) (x 1 + t * v (x 0,x 2)) (x 2)
def liftX (σ t : ℝ) (x : Space) : Space :=
  cart (x 0 + t * (6/5 * bump (σ * x 2))) (x 1) (x 2)

lemma cart0 (x y z : ℝ) : cart x y z 0 = x := rfl
lemma cart1 (x y z : ℝ) : cart x y z 1 = y := rfl
lemma cart2 (x y z : ℝ) : cart x y z 2 = z := rfl

variable (u v : C(ℝ × ℝ, ℝ)) (σ : ℝ)

lemma liftZ_inv (t : ℝ) (x : Space) : liftZ u (-t) (liftZ u t x) = x := by
  simp only [liftZ,cart0,cart1,cart2,neg_mul,add_neg_cancel_right,cart_eta]

lemma liftY_inv (t : ℝ) (x : Space) : liftY v (-t) (liftY v t x) = x := by
  simp only [liftY,cart0,cart1,cart2,neg_mul,add_neg_cancel_right,cart_eta]

lemma liftX_inv (t : ℝ) (x : Space) : liftX σ (-t) (liftX σ t x) = x := by
  simp only [liftX,cart0,cart1,cart2,neg_mul,add_neg_cancel_right,cart_eta]

variable {X : Type} [TopologicalSpace X] {t : X → ℝ} {x : X → Space}

lemma liftZ_cont (ht : Continuous t) (hx : Continuous x) :
    Continuous fun i => liftZ u (t i) (x i) := by
  have h := continuous_pi_iff.mp hx
  exact cont_cart (h 0) (h 1)
    ((h 2).add (ht.mul (u.continuous.comp ((h 0).prodMk (h 1)))))

lemma liftY_cont (ht : Continuous t) (hx : Continuous x) :
    Continuous fun i => liftY v (t i) (x i) := by
  have h := continuous_pi_iff.mp hx
  exact cont_cart (h 0) ((h 1).add (ht.mul (v.continuous.comp ((h 0).prodMk (h 2))))) (h 2)

lemma liftX_cont (ht : Continuous t) (hx : Continuous x) :
    Continuous fun i => liftX σ (t i) (x i) := by
  have h := continuous_pi_iff.mp hx
  have hb : Continuous fun i => bump (σ * x i 2) :=
    continuous_const.max ((continuous_const.mul (h 2)).sub continuous_const)
  exact cont_cart ((h 0).add (ht.mul (continuous_const.mul hb))) (h 1) (h 2)

def motion (τ : unitInterval) : Space ≃ₜ Space where
  toFun p := liftX σ τ (liftY v τ (liftZ u τ p))
  invFun p := liftZ u (-τ.val) (liftY v (-τ.val) (liftX σ (-τ.val) p))
  left_inv p := by simp only [liftX_inv,liftY_inv,liftZ_inv]
  right_inv p := by
    have hz := liftZ_inv u (-τ.val)
    have hy := liftY_inv v (-τ.val)
    have hx := liftX_inv σ (-τ.val)
    simp only [neg_neg] at hx hy hz
    simp only [hz,hy,hx]
  continuous_toFun := liftX_cont σ continuous_const
    (liftY_cont v continuous_const (liftZ_cont u continuous_const continuous_id'))
  continuous_invFun := liftZ_cont u continuous_const
    (liftY_cont v continuous_const (liftX_cont σ continuous_const continuous_id'))

lemma motion_moves : Moves (motion u v σ) := by
  have ht : Continuous (fun x : unitInterval × Space => x.1.val) :=
    continuous_subtype_val.comp continuous_fst
  refine ⟨liftX_cont σ ht (liftY_cont v ht (liftZ_cont u ht continuous_snd)),
    liftZ_cont u ht.neg (liftY_cont v ht.neg (liftX_cont σ ht.neg continuous_snd)),?_⟩
  intro p
  change liftX σ 0 (liftY v 0 (liftZ u 0 p)) = p
  simp only [liftX,liftY,liftZ,zero_mul,add_zero,cart_eta]

lemma make_motion {σ : ℝ} (fin : E.Finite) (h : Shearable σ E) :
    ∃ G : unitInterval → (Space ≃ₜ Space), Moves G ∧ Lifts (G 1) E := by
  let : Finite E := fin
  let _ : TopologicalSpace E := ⊥
  let _ : DiscreteTopology E := ⟨rfl⟩
  let S : E × unitInterval → Space := fun p => p.1.val.src p.2
  let D : E × unitInterval → Space := fun p => p.1.val.dst p.2
  have hs : Continuous S := continuous_prod_of_discrete_left.mpr fun e =>
    (pt_cont e.val.a.src e.val.b.src).comp (continuous_subtype_val (p := fun x => x ∈ unitInterval))
  have hd : Continuous D := continuous_prod_of_discrete_left.mpr fun e =>
    (pt_cont e.val.a.dst e.val.b.dst).comp (continuous_subtype_val (p := fun x => x ∈ unitInterval))
  have a := continuous_pi_iff.mp hs
  have b := continuous_pi_iff.mp hd
  obtain ⟨z,hz⟩ := extend_fiber (fun p => (S p 0,S p 1)) (fun p => D p 2 - S p 2)
    ((a 0).prodMk (a 1)) ((b 2).sub (a 2)) (fun p q he =>
      h.z _ p.1.property _ q.1.property _ p.2.property _ q.2.property
        ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩)
  obtain ⟨y,hy⟩ := extend_fiber (fun p => (S p 0,D p 2)) (fun p => D p 1 - S p 1)
    ((a 0).prodMk (b 2)) ((b 1).sub (a 1)) (fun p q he =>
      h.y _ p.1.property _ q.1.property _ p.2.property _ q.2.property
        (congrArg Prod.fst he) (congrArg Prod.snd he))
  refine ⟨motion z y σ,motion_moves _ _ _,?_⟩
  intro e he r hr
  let p : E × unitInterval := (⟨e,he⟩,⟨r,hr⟩)
  change liftX σ 1 (liftY y 1 (liftZ z 1 (S p))) = D p
  have hx : D p 0 = S p 0 + 6/5*bump (σ * D p 2) := h.x _ he r hr
  simp only [liftZ,liftY,liftX,cart0,cart1,cart2,one_mul,hz,hy,add_sub_cancel,
    ← hx,cart_eta]

end Motion

section Pieces

/-! Assembly rules for finite pieces of a drawing. -/

variable {C : Type} {A : Ink C} {E B : Set Wire} {e f : Wire} {s t : ℝ}

def Match (e f : Wire) := PairOk e f ∧ zPair e f

structure Piece (E : Set Wire) : Prop where
  fin : E.Finite
  one : ∀ e ∈ E, SelfOk e
  both : ∀ e ∈ E, ∀ f ∈ E, Match e f
  real : Marked E

lemma Match.rev (h : Match e f) : Match f e :=
  ⟨h.1.rev, fun s hs t ht hp => (h.2 t ht s hs (rev_proj hp)).symm⟩

lemma Match.self (h : SelfOk e) (g : e.a.src 0 ≠ e.b.src 0 ∨ e.a.src 1 ≠ e.b.src 1) :
    Match e e := by
  have h0 : ∀ a b : Space, (a 0 ≠ b 0 ∨ a 1 ≠ b 1) → ∀ x y,
      projectsTogether (pt a b x) (pt a b y) → x = y := by
    intro a b hn x y hp
    have aux : ∀ k : Fin 3, a k ≠ b k → pt a b x k = pt a b y k → x = y := by
      intro k hne he
      rw [pt_apply,pt_apply] at he
      apply sub_eq_zero.mp
      exact (mul_eq_zero.mp (show (x-y)*(a k-b k) = 0 by linarith)).resolve_right
        (sub_ne_zero.mpr hne)
    exact hn.elim (fun h1 => aux 0 h1 hp.1) (fun h1 => aux 1 h1 hp.2)
  refine ⟨fun x _ y _ hp => Or.inl ⟨rfl,h0 _ _ h.2.2 x y hp⟩,?_⟩
  intro x _ y _ hp
  rw [h0 _ _ g x y hp]

lemma Piece.draw (h : Piece E) : Drawing E :=
  ⟨h.fin,h.one,fun e he f hf => (h.both e he f hf).1,h.real⟩

lemma Piece.union (h : Piece E) (g : Piece B) (join : ∀ e ∈ E, ∀ f ∈ B, Match e f) :
    Piece (E ∪ B) where
  fin := h.fin.union g.fin
  one e he := he.elim (h.one e) (g.one e)
  both e he f hf := by
    rcases he with he|he <;> rcases hf with hf|hf
    · exact h.both e he f hf
    · exact join e he f hf
    · exact (join f hf e he).rev
    exact g.both e he f hf
  real := by
    rintro e (he|he) t ht
    · obtain ⟨f,hf,k⟩ := h.real e he t ht
      exact ⟨f,Or.inl hf,k⟩
    obtain ⟨f,hf,k⟩ := g.real e he t ht
    exact ⟨f,Or.inr hf,k⟩

lemma Piece.iUnion {ι : Type} [Finite ι] {S : ι → Set Wire}
    (h : ∀ i, Piece (S i)) (join : ∀ i j, i ≠ j → ∀ e ∈ S i, ∀ f ∈ S j, Match e f) :
    Piece (⋃ i, S i) where
  fin := finite_iUnion (fun i => (h i).fin)
  one e he := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp he
    exact (h i).one e hi
  both e he f hf := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp he
    obtain ⟨j,hj⟩ := mem_iUnion.mp hf
    by_cases hh : i = j
    · subst j; exact (h i).both e hi f hj
    exact join i j hh e hi f hj
  real := by
    intro e he t ht
    obtain ⟨i,hi⟩ := mem_iUnion.mp he
    obtain ⟨f,hf,k⟩ := (h i).real e hi t ht
    exact ⟨f,mem_iUnion.mpr ⟨i,hf⟩,k⟩

lemma trace_union (E B : Set Wire) : traceSet (E ∪ B) = traceSet E ∪ traceSet B := by
  unfold traceSet
  exact biUnion_union _ _ _

lemma trace_iUnion {ι : Type} (S : ι → Set Wire) :
    traceSet (⋃ i, S i) = ⋃ i, traceSet (S i) := by
  ext x
  simp only [mem_iUnion,traceSet_iff]
  constructor
  · rintro ⟨e,⟨i,hi⟩,h⟩
    exact ⟨i,e,hi,h⟩
  rintro ⟨i,e,he,h⟩
  exact ⟨e,⟨i,he⟩,h⟩

structure Traffic (A : Ink C) (E : Set Wire) : Prop where
  step : ∀ e ∈ E, ∀ f ∈ E, e.b = f.a → A.dir e = A.dir f
  tip : ∀ e ∈ E, ∀ t, EndPt t → ∀ b, A.k (e.dst t) b = A.k (e.dst t) true
  turn : ∀ e ∈ E, ∀ f ∈ E, ∀ s ∈ J, ∀ t ∈ J, projectsTogether (e.dst s) (f.dst t) →
    e.dst s 2 ≠ f.dst t 2 → ∀ b, A.k (e.dst s) b = A.k (f.dst t) (!b)
  run : ∀ e ∈ E, ∀ s t, e.stop s → e.stop t → s < t →
    (∀ r ∈ Ioo s t, ¬ e.hit r) → A.k (e.dst s) (A.dir e) = A.k (e.dst t) (!A.dir e)

lemma Traffic.sub (h : Traffic A E) (hs : B ⊆ E) : Traffic A B where
  step e he f hf := h.step e (hs he) f (hs hf)
  tip e he := h.tip e (hs he)
  turn e he f hf := h.turn e (hs he) f (hs hf)
  run e he := h.run e (hs he)

lemma Flow.traffic {n : ℕ} {P : PolygonalLink n} {H : Space ≃ₜ Space} (flow : Flow P A E)
    (emb : P.embedded) (cover : P.carrier = traceSet E) (draw : Drawing E) (lift : Lifts H E) :
    Traffic A E := by
  refine ⟨?_,flow.tip,flow.turn,flow.run⟩
  intro e he f hf heq
  let F : Frame P E H := ⟨emb,cover,draw,lift,A.dir,flow.along⟩
  by_contra hn
  have hh : decide (A.dir e = false) = decide (A.dir f = true) := by
    revert hn
    cases A.dir e <;> cases A.dir f <;> simp
  have := F.diff_tips he hf (d := false) (d' := true) (congrArg Node.src heq) hh
  exact hn (congrArg A.dir this)

lemma seen_union (A : Ink C) (E B : Set Wire) : A.seen (E ∪ B) = A.seen E ∪ A.seen B := by
  ext x
  constructor
  · rintro ⟨e,he,h⟩
    exact he.elim (fun h1 => Or.inl ⟨e,h1,h⟩) (fun h2 => Or.inr ⟨e,h2,h⟩)
  rintro (⟨e,he,h⟩|⟨e,he,h⟩)
  · exact ⟨e,Or.inl he,h⟩
  exact ⟨e,Or.inr he,h⟩

lemma seen_iUnion {ι : Type} (A : Ink C) (S : ι → Set Wire) :
    A.seen (⋃ i, S i) = ⋃ i, A.seen (S i) := by
  ext x
  constructor
  · rintro ⟨e,he,h⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp he
    exact mem_iUnion.mpr ⟨i,e,hi,h⟩
  intro h
  obtain ⟨i,e,he,k⟩ := mem_iUnion.mp h
  exact ⟨e,mem_iUnion.mpr ⟨i,he⟩,k⟩

lemma Traffic.start (h : Traffic A E) (he : e ∈ E) (b : Bool) :
    A.k e.a.dst b = A.atN e.a := by
  simpa only [Wire.zero_dst,Ink.atN] using h.tip e he 0 (Or.inl rfl) b

lemma Traffic.finish (h : Traffic A E) (he : e ∈ E) (b : Bool) :
    A.k e.b.dst b = A.atN e.b := by
  simpa only [Wire.one_dst,Ink.atN] using h.tip e he 1 (Or.inr rfl) b

lemma Traffic.plain (h : Traffic A E) (he : e ∈ E) (hm : e.marks = ∅) :
    A.atN e.a = A.atN e.b := by
  have hh := h.run e he 0 1 (Or.inl (Or.inl rfl)) (Or.inl (Or.inr rfl)) zero_lt_one
    (by simp [Wire.hit,hm])
  rwa [Wire.zero_dst,Wire.one_dst,h.start he,h.finish he] at hh

end Pieces

section Stretch

/-! Coordinates in a strip use downward integer levels. Affine changes of
coordinates transport marks, the projection test and the coloring rules. -/

structure Stretch where
  x : ℝ
  y : ℝ
  q : ℝ
  z : ℝ
  qne : q ≠ 0
  zne : z ≠ 0

namespace Stretch

variable (g : Stretch) {C : Type} {E : Set Wire} {e f : Wire} {s t : ℝ}

def place (p : Space) := cart (g.x + p 0) (g.y + g.q * p 1) (g.z * p 2)
def node (v : Node) : Node := ⟨g.place v.src,g.place v.dst⟩
def wire (e : Wire) : Wire := ⟨g.node e.a,g.node e.b,
  (fun p : ℝ × ℝ => (p.1,g.z*p.2)) '' e.marks⟩
def pack (E : Set Wire) := g.wire '' E
def pull (A : Ink C) : Ink C := ⟨A.dir ∘ g.wire,fun x => A.k (g.place x)⟩

lemma affine (a b : Space) (s : ℝ) :
    pt (g.place a) (g.place b) s = g.place (pt a b s) := by
  ext i
  fin_cases i <;> norm_num [pt_apply,place,cart] <;> ring

lemma src (e : Wire) (s : ℝ) : (g.wire e).src s = g.place (e.src s) := g.affine _ _ _
lemma dst (e : Wire) (s : ℝ) : (g.wire e).dst s = g.place (e.dst s) := g.affine _ _ _
lemma mem (he : e ∈ E) : g.wire e ∈ g.pack E := mem_image_of_mem _ he

lemma trace (E : Set Wire) : traceSet (g.pack E) = g.place '' traceSet E := by
  ext x
  rw [traceSet_iff]
  constructor
  · rintro ⟨_,⟨e,he,rfl⟩,t,ht,rfl⟩
    exact ⟨_,traceSet_iff.mpr ⟨e,he,t,ht,rfl⟩,(g.src e t).symm⟩
  rintro ⟨y,hy,rfl⟩
  obtain ⟨e,he,t,ht,rfl⟩ := traceSet_iff.mp hy
  exact ⟨_,g.mem he,t,ht,g.src e t⟩

lemma proj {p r : Space} :
    projectsTogether (g.place p) (g.place r) ↔ projectsTogether p r := by
  simp only [projectsTogether,place,cart0,cart1,add_right_inj,mul_right_inj' g.qne]

lemma mark {z : ℝ} (h : (s,z) ∈ e.marks) : (s,g.z*z) ∈ (g.wire e).marks :=
  ⟨(s,z),h,rfl⟩

lemma hit (e : Wire) (s : ℝ) : (g.wire e).hit s ↔ e.hit s := by
  constructor
  · rintro ⟨w,⟨⟨x,y⟩,h,he⟩⟩
    have e1 : x = s := congrArg Prod.fst he
    subst x
    exact ⟨y,h⟩
  rintro ⟨z,h⟩
  exact ⟨_,g.mark h⟩

lemma stop (e : Wire) (s : ℝ) : (g.wire e).stop s ↔ e.stop s :=
  or_congr Iff.rfl (g.hit e s)

lemma det (e f : Wire) : planarDet (g.wire e).vec (g.wire f).vec =
    g.q * planarDet e.vec f.vec := by
  simp only [planarDet,Wire.vec,wire,node,place,Pi.sub_apply,cart0,cart1]
  ring

lemma good (h : SelfOk e) : SelfOk (g.wire e) := by
  constructor
  · rintro s z ⟨⟨a,b⟩,ha,he⟩
    have : a = s := congrArg Prod.fst he
    subst s
    exact h.1 _ _ ha
  constructor
  · rintro s z w ⟨⟨a,b⟩,ha,he⟩ ⟨⟨c,d⟩,hc,hf⟩
    have : a = s := congrArg Prod.fst he
    have : c = s := congrArg Prod.fst hf
    subst a c
    have : b = d := h.2.1 _ _ _ ha hc
    subst d
    exact congrArg Prod.snd (he.symm.trans hf)
  change g.x + e.a.dst 0 ≠ g.x + e.b.dst 0 ∨
    g.y + g.q * e.a.dst 1 ≠ g.y + g.q * e.b.dst 1
  simpa only [ne_eq,add_right_inj,mul_right_inj' g.qne] using h.2.2

lemma pair (h : Match e f) : Match (g.wire e) (g.wire f) := by
  constructor
  · intro s hs t ht hp
    rw [g.dst,g.dst,g.proj] at hp
    rcases h.1 s hs t ht hp with ⟨rfl,rfl⟩|⟨a,b,c⟩|⟨a,b,c,d⟩
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨a,b,by rw [g.dst,g.dst,c]⟩)
    refine Or.inr (Or.inr ?_)
    unfold Cross
    rw [g.dst,g.dst,g.det]
    exact ⟨g.mark a,g.mark b,fun he => c (mul_left_cancel₀ g.zne he),mul_ne_zero g.qne d⟩
  intro s hs t ht hp
  rw [g.src,g.src,g.proj] at hp
  simp only [g.src,g.dst,place,cart2,← mul_sub,h.2 _ hs _ ht hp]

lemma piece (h : Piece E) : Piece (g.pack E) where
  fin := h.fin.image _
  one := by
    rintro _ ⟨e,he,rfl⟩
    exact g.good (h.one e he)
  both := by
    rintro _ ⟨e,he,rfl⟩ _ ⟨f,hf,rfl⟩
    exact g.pair (h.both _ he _ hf)
  real := by
    rintro _ ⟨e,he,rfl⟩ s hs
    obtain ⟨f,hf,t,ht,hp,hn⟩ := h.real e he s ((g.hit e s).mp hs)
    refine ⟨_,g.mem hf,t,ht,?_⟩
    rw [g.dst,g.dst,g.proj]
    exact ⟨hp,fun hq => hn (mul_left_cancel₀ g.zne hq)⟩

lemma seen (A : Ink C) (E : Set Wire) : A.seen (g.pack E) = (g.pull A).seen E := by
  ext x
  constructor
  · rintro ⟨_,⟨e,he,rfl⟩,s,hs,b,hb⟩
    rw [g.dst] at hb
    exact ⟨e,he,s,(g.stop e s).mp hs,b,hb⟩
  rintro ⟨e,he,s,hs,b,hb⟩
  exact ⟨_,g.mem he,s,(g.stop e s).mpr hs,b,by rw [g.dst]; exact hb⟩

lemma atN (A : Ink C) (v : Node) : (g.pull A).atN v = A.atN (g.node v) := rfl

lemma traffic {A : Ink C} (h : Traffic A (g.pack E)) : Traffic (g.pull A) E where
  step e he f hf heq := h.step _ (g.mem he) _ (g.mem hf) (congrArg g.node heq)
  tip := by
    intro e he s hs b
    have hh := h.tip _ (g.mem he) s hs b
    rw [g.dst] at hh
    exact hh
  turn := by
    intro e he f hf s hs t ht hp hn b
    have hh := h.turn _ (g.mem he) _ (g.mem hf) s hs t ht
    rw [g.dst,g.dst,g.proj] at hh
    exact hh hp (fun hq => hn (mul_left_cancel₀ g.zne hq)) b
  run := by
    intro e he s t hs ht hst hg
    have hh := h.run _ (g.mem he) s t ((g.stop _ _).mpr hs) ((g.stop _ _).mpr ht) hst
      (fun r hr hhit => hg r hr ((g.hit _ _).mp hhit))
    rw [g.dst,g.dst] at hh
    exact hh

end Stretch

end Stretch

section Bands

/-! Separation at the ends of successive blocks. -/

def shift (k : ℝ) : Stretch := ⟨0,k,1,1,one_ne_zero,one_ne_zero⟩

lemma shift0 (k : ℝ) (p : Space) : (shift k).place p 0 = p 0 := zero_add _
lemma shift1 (k : ℝ) (p : Space) : (shift k).place p 1 = k + p 1 := by
  simp only [shift,Stretch.place,cart1,one_mul]
lemma shift2 (k : ℝ) (p : Space) : (shift k).place p 2 = p 2 := one_mul _

def Pin (a : ℝ) (p q : Space) : Prop := p = q ∧ p 2 = a*(2*p 0-1)

def Site (l r a b : ℝ) (p q : Space) : Prop :=
  p 0 ∈ Icc (0 : ℝ) 2 ∧ p 1 ∈ Icc l r ∧
  (p 1 = l → Pin a p q) ∧ (p 1 = r → Pin b p q)

def Fence (l r a b : ℝ) (t : ℝ) (p q : Space) : Prop :=
  Site l r a b p q ∧ (p 1 = l ∨ p 1 = r → EndPt t)

def Band (l r a b : ℝ) (E : Set Wire) : Prop :=
  ∀ e ∈ E, ∀ t ∈ J,
    Fence l r a b t (e.src t) (e.dst t) ∧ Fence l r a b t (e.dst t) (e.src t)

def Bounded (L a b : ℝ) (e : Wire) : Prop :=
  (Site 0 L a b e.a.src e.a.dst ∧ Site 0 L a b e.a.dst e.a.src) ∧
  (Site 0 L a b e.b.src e.b.dst ∧ Site 0 L a b e.b.dst e.b.src) ∧
  e.a.src 1 ≠ e.b.src 1 ∧ e.a.dst 1 ≠ e.b.dst 1

variable {l r a b c t k x y L : ℝ} {p q u w : Space} {E B : Set Wire}

lemma mix_mem (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) (ht : t ∈ J) :
    (1-t)*x + t*y ∈ Icc l r := by
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hx.1 (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left hy.1 ht.1]
  · linarith only [mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left hy.2 ht.1]

lemma mix_inside (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) (hne : x ≠ y) (ht : t ∈ K) :
    (1-t)*x + t*y ∈ Ioo l r := by
  rcases lt_or_gt_of_ne hne with h|h
  · have hh := strict_mix h ht
    exact ⟨hx.1.trans_lt hh.1,hh.2.trans_le hy.2⟩
  have hh := strict_mix h (u := 1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
  rw [sub_sub_cancel,add_comm] at hh
  exact ⟨hy.1.trans_lt hh.1,hh.2.trans_le hx.2⟩

lemma site_line (h : Site l r a b p q) (g : Site l r a b u w) (hn : p 1 ≠ u 1)
    (ht : t ∈ J) : Fence l r a b t (pt p u t) (pt q w t) := by
  rcases ht.1.eq_or_lt with he|h1
  · subst t
    rw [pt_zero,pt_zero]
    exact ⟨h, fun _ => Or.inl rfl⟩
  rcases ht.2.eq_or_lt with he|h2
  · subst t
    rw [pt_one,pt_one]
    exact ⟨g,fun _ => Or.inr rfl⟩
  have hi : pt p u t 1 ∈ Ioo l r := mix_inside h.2.1 g.2.1 hn ⟨h1,h2⟩
  exact ⟨⟨mix_mem h.1 g.1 ht,Ioo_subset_Icc_self hi,fun he => (hi.1.ne' he).elim,
    fun he => (hi.2.ne he).elim⟩,fun hx => (hx.elim hi.1.ne' hi.2.ne).elim⟩

lemma band_of (h : ∀ e ∈ E, Bounded L a b e) : Band 0 L a b E := by
  intro e he s hs
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩,h1,h2⟩ := h e he
  exact ⟨site_line ha hc h1 hs,site_line hb hd h2 hs⟩

lemma Pin.slide (h : Pin a p q) (k : ℝ) : Pin a ((shift k).place p) ((shift k).place q) := by
  exact ⟨congrArg _ h.1,by rw [shift2,shift0,h.2]⟩

lemma Fence.slide (h : Fence 0 L a b t p q) (k : ℝ) :
    Fence k (k+L) a b t ((shift k).place p) ((shift k).place q) := by
  have hi : (shift k).place p 1 ∈ Icc k (k+L) := by
    rw [shift1]
    exact ⟨le_add_of_nonneg_right h.1.2.1.1,add_le_add_right h.1.2.1.2 _⟩
  have hl : (shift k).place p 1 = k → p 1 = 0 := by simp [shift1]
  have hr : (shift k).place p 1 = k+L → p 1 = L := by simp [shift1]
  exact ⟨⟨by rw [shift0]; exact h.1.1,hi,fun he => (h.1.2.2.1 (hl he)).slide k,
    fun he => (h.1.2.2.2 (hr he)).slide k⟩, fun he => h.2 (he.imp hl hr)⟩

lemma Band.slide (h : Band 0 L a b E) (k : ℝ) :
    Band k (k+L) a b ((shift k).pack E) := by
  rintro _ ⟨e,he,rfl⟩ t ht
  rw [Stretch.src,Stretch.dst]
  exact ⟨(h e he t ht).1.slide k,(h e he t ht).2.slide k⟩

lemma Fence.front (h : Fence 0 k a b t p q) (hL : 0 < L) (c : ℝ) :
    Fence 0 (k+L) a c t p q := by
  have hlt := lt_of_le_of_lt h.1.2.1.2 (lt_add_of_pos_right k hL)
  exact ⟨⟨h.1.1,⟨h.1.2.1.1,hlt.le⟩,h.1.2.2.1,fun he => (hlt.ne he).elim⟩,
    fun he => h.2 (Or.inl (he.resolve_right hlt.ne))⟩

lemma Fence.back (h : Fence k (k+L) b c t p q) (hk : 0 < k) (a : ℝ) :
    Fence 0 (k+L) a c t p q := by
  have hlt := hk.trans_le h.1.2.1.1
  exact ⟨⟨h.1.1,⟨hlt.le,h.1.2.1.2⟩,fun he => (hlt.ne' he).elim,h.1.2.2.2⟩,
    fun he => h.2 (Or.inr (he.resolve_left hlt.ne'))⟩

lemma Band.stack (h : Band 0 k a b E) (g : Band 0 L b c B) (hk : 0 < k) (hL : 0 < L) :
    Band 0 (k+L) a c (E ∪ (shift k).pack B) := by
  rintro e (he|he) t ht
  · exact ⟨(h _ he t ht).1.front hL c,(h _ he t ht).2.front hL c⟩
  exact ⟨(g.slide k _ he t ht).1.back hk a,(g.slide k _ he t ht).2.back hk a⟩

lemma Band.joint (h : Band 0 k a b E) (g : Band k r b c B) :
    ∀ e ∈ E, ∀ f ∈ B, Match e f := by
  intro e he f hf
  constructor
  · intro s hs t ht hp
    have he' := (h e he s hs).2
    have hf' := (g f hf t ht).2
    have h1 : e.dst s 1 = k := le_antisymm he'.1.2.1.2 (hp.2.symm ▸ hf'.1.2.1.1)
    have h2 := hp.2.symm.trans h1
    refine Or.inr (Or.inl ⟨he'.2 (Or.inr h1),hf'.2 (Or.inl h2),space_eq hp ?_⟩)
    rw [(he'.1.2.2.2 h1).2,(hf'.1.2.2.1 h2).2,hp.1]
  intro s hs t ht hp
  have he' := (h e he s hs).1
  have hf' := (g f hf t ht).1
  have h1 : e.src s 1 = k := le_antisymm he'.1.2.1.2 (hp.2.symm ▸ hf'.1.2.1.1)
  have h2 := hp.2.symm.trans h1
  rw [(he'.1.2.2.2 h1).1,(hf'.1.2.2.1 h2).1,sub_self,sub_self]

lemma Band.stack_piece (h : Band 0 k a b E) (g : Band 0 L b c B)
    (p1 : Piece E) (p2 : Piece B) : Piece (E ∪ (shift k).pack B) :=
  p1.union ((shift k).piece p2) (h.joint (g.slide k))

end Bands

section Travel

def Travel (e : Wire) : Prop := ∀ t ∈ J,
  e.dst t 0 = e.src t 0 + 6/5 * bump (e.dst t 2) ∧
  e.dst t 1 = e.src t 1 - 14/5 * bump (e.dst t 2)

def Still (e : Wire) : Prop := ∀ t ∈ J, e.src t = e.dst t ∧ e.dst t 2 ∈ Icc (-1 : ℝ) 1

def Moved (p : Node) : Prop :=
  p.dst 0 = p.src 0 + 6/5 * bump (p.dst 2) ∧
  p.dst 1 = p.src 1 - 14/5 * bump (p.dst 2)

def UniformLift (e : Wire) : Prop :=
  Moved e.a ∧ Moved e.b ∧ ((e.a.dst 2 ≤ 1 ∧ e.b.dst 2 ≤ 1) ∨ (1 ≤ e.a.dst 2 ∧ 1 ≤ e.b.dst 2))

variable {e : Wire} {x y t : ℝ} {E B : Set Wire}

lemma bump_low (h : x ≤ 1) : bump x = 0 := max_eq_left (sub_nonpos.mpr h)
lemma bump_high (h : 1 ≤ x) : bump x = x-1 := max_eq_right (sub_nonneg.mpr h)

lemma Still.travel (h : Still e) : Travel e := by
  intro r hr
  obtain ⟨hw,hz⟩ := h r hr
  rw [hw,bump_low hz.2]
  simp

lemma still_of (h1 : e.a.src = e.a.dst) (h2 : e.b.src = e.b.dst)
    (ha : e.a.dst 2 ∈ Icc (-1 : ℝ) 1) (hb : e.b.dst 2 ∈ Icc (-1 : ℝ) 1) : Still e := by
  intro r hr
  exact ⟨by rw [Wire.src,Wire.dst,h1,h2],mix_mem ha hb hr⟩

lemma UniformLift.travel (h : UniformLift e) : Travel e := by
  intro r hr
  have hz : bump (e.dst r 2) = (1-r)*bump (e.a.dst 2) + r*bump (e.b.dst 2) := by
    rcases h.2.2 with ⟨ha,hb⟩|⟨ha,hb⟩
    · have hle : e.dst r 2 ≤ 1 := by
        rw [Wire.dst,pt_apply]
        linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hr.2),
          mul_le_mul_of_nonneg_left hb hr.1]
      simp only [bump_low hle,bump_low ha,bump_low hb,mul_zero,add_zero]
    have hge : 1 ≤ e.dst r 2 := by
      rw [Wire.dst,pt_apply]
      linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hr.2),
        mul_le_mul_of_nonneg_left hb hr.1]
    rw [bump_high hge,bump_high ha,bump_high hb,Wire.dst,pt_apply]
    ring
  rw [hz]
  simp only [Wire.dst,Wire.src,pt_apply,h.1.1,h.1.2,h.2.1.1,h.2.1.2]
  constructor <;> ring

lemma Travel.shifted (h : Travel e) (k : ℝ) : Travel ((shift k).wire e) := by
  intro r hr
  rw [Stretch.dst,Stretch.src,shift0,shift0,shift2,shift1,shift1]
  exact ⟨(h r hr).1,by rw [(h r hr).2,add_sub_assoc]⟩

lemma Still.shifted (h : Still e) (k : ℝ) : Still ((shift k).wire e) := by
  intro r hr
  rw [Stretch.dst,Stretch.src,shift2]
  exact ⟨congrArg _ (h r hr).1,(h r hr).2⟩

lemma travel_stack (h : ∀ e ∈ E, Travel e) (g : ∀ e ∈ B, Travel e) (k : ℝ) :
    ∀ e ∈ E ∪ (shift k).pack B, Travel e := by
  rintro e (he|⟨f,hf,rfl⟩)
  · exact h _ he
  exact (g f hf).shifted k

lemma still_stack (h : ∀ e ∈ E, Still e) (g : ∀ e ∈ B, Still e) (k : ℝ) :
    ∀ e ∈ E ∪ (shift k).pack B, Still e := by
  rintro e (he|⟨f,hf,rfl⟩)
  · exact h _ he
  exact (g f hf).shifted k

def Sign (x : ℝ) := x = 1 ∨ x = -1

lemma Sign.sq (h : Sign x) : x*x = 1 := by rcases h with rfl|rfl <;> norm_num
lemma Sign.ne (h : Sign x) : x ≠ 0 := by rcases h with rfl|rfl <;> norm_num
lemma Sign.le (h : Sign x) (hy : y ∈ Icc (-1:ℝ) 1) : x*y ≤ 1 := by
  rcases h with rfl|rfl
  · rw [one_mul]; exact hy.2
  rw [neg_one_mul]
  exact neg_le.mp (by simpa using hy.1)

def Kinematics (σ q : ℝ) (e : Wire) : Prop := xOk σ e ∧ ∀ t ∈ J,
    e.dst t 1 - e.src t 1 = -(q * (14/5)) * bump (σ * e.dst t 2)

lemma Kinematics.pair {σ q : ℝ} {f : Wire} (he : Kinematics σ q e) (hf : Kinematics σ q f) :
    yPair e f := by
  intro s hs t ht _ hh
  rw [he.2 s hs,hf.2 t ht,hh]

lemma Still.kin {σ : ℝ} (h : Still e) (hσ : Sign σ) (q : ℝ) : Kinematics σ q e := by
  constructor <;> intro r hr <;>
    simp only [(h r hr).1,bump_low (hσ.le (h r hr).2),mul_zero,add_zero,sub_self]

lemma Still.place (h : Still e) {g : Stretch} (hz : Sign g.z) : Still (g.wire e) := by
  intro r hr
  rw [Stretch.src,Stretch.dst,(h r hr).1,Stretch.place,cart2]
  refine ⟨rfl,?_,hz.le (h r hr).2⟩
  rcases hz with h1|h1
  · rw [h1,one_mul]; exact (h r hr).2.1
  rw [h1,neg_one_mul]
  exact neg_le_neg (h r hr).2.2

lemma Travel.place (h : Travel e) {g : Stretch} (hz : Sign g.z) :
    Kinematics g.z g.q (g.wire e) := by
  constructor <;> intro r hr <;>
    simp only [Stretch.src,Stretch.dst,Stretch.place,cart0,cart1,cart2,← mul_assoc g.z,
      hz.sq,one_mul,(h r hr).1,(h r hr).2] <;> ring

end Travel

section Tiles

/-! Three elementary blocks. In the length-four block the left start of
the second diagonal moves from (0,3) to (6/5,1/5). The heights below make
the change of height single-valued in the original projection. -/

def bit (b : Bool) : ℝ := if b then 1 else 0
def dot (x y z : ℝ) : Node := ⟨cart x y z,cart x y z⟩
def port (a y : ℝ) (b : Bool) : Node := dot (bit b) y (if b then a else -a)
def straight (u v : Node) : Wire := ⟨u,v,∅⟩

def foot (b : Bool) : Wire := straight (port 1 0 b) (port 0 1 b)
def closeBlock : Set Wire := {foot false,foot true}

def enter (a : ℝ) (b : Bool) : Wire := straight (port a 0 b) (port (-1) 1 b)
def diag (b : Bool) : Wire :=
  ⟨port (-1) 1 b,port 1 2 (!b),{(1/2,if b then 1 else -1)}⟩
def single (a : ℝ) : Set Wire := {enter a false,enter a true,diag false,diag true}

def l1 : Node := port (-1) 1 false
def r1 : Node := ⟨cart 1 1 (-1),cart 1 1 (-3)⟩
def l2 : Node := ⟨cart 0 2 (-1),cart 0 2 1⟩
def r2 : Node := port 1 2 true
def l3 : Node := ⟨cart 0 3 1,cart (6/5) (1/5) 2⟩
def r3 : Node := ⟨cart 1 3 (-1),cart 1 3 0⟩

/- The four consecutive edges on one strand are m0, m2, m5, m7.
The other strand uses m1, m3, m4, m6. The new intersections pair
m1 with m4 at parameters 1/2 and 5/6, m2 with m4 at 2/5 and 1/3,
and m2 with m3 at 1/2 and 1/2. -/
def m0 (a : ℝ) : Wire := straight (port a 0 false) l1
def m1 (a : ℝ) : Wire := ⟨port a 0 true,r1,{(1/2,11/6)}⟩
def m2 : Wire := ⟨l1,r2,{(2/5,4/3),(1/2,-1)}⟩
def m3 : Wire := ⟨r1,l2,{(1/2,1)}⟩
def m4 (a : ℝ) : Wire := ⟨l2,l3,{(1/3,1),(5/6,(a-3)/2)}⟩
def m5 : Wire := straight r2 r3
def m6 : Wire := straight l3 (port 1 4 true)
def m7 : Wire := straight r3 (port 1 4 false)

def doubleBlock (a : ℝ) : Set Wire := {m0 a,m1 a,m2,m3,m4 a,m5,m6,m7}

lemma mem_close {e : Wire} : e ∈ closeBlock ↔ e = foot false ∨ e = foot true := Iff.rfl
lemma mem_single {e : Wire} {a : ℝ} :
    e ∈ single a ↔ e = enter a false ∨ e = enter a true ∨ e = diag false ∨ e = diag true := Iff.rfl
lemma mem_double {e : Wire} {a : ℝ} :
    e ∈ doubleBlock a ↔ e = m0 a ∨ e = m1 a ∨ e = m2 ∨ e = m3 ∨ e = m4 a ∨
      e = m5 ∨ e = m6 ∨ e = m7 := Iff.rfl

lemma foot_mem (b : Bool) : foot b ∈ closeBlock := by cases b <;> simp [mem_close]
lemma enter_mem (a : ℝ) (b : Bool) : enter a b ∈ single a := by cases b <;> simp [mem_single]
lemma diag_mem (a : ℝ) (b : Bool) : diag b ∈ single a := by cases b <;> simp [mem_single]

lemma port_slide (a k t : ℝ) (b : Bool) :
    (shift k).node (port a t b) = port a (k+t) b := by
  have h : ∀ x y z, (shift k).place (cart x y z) = cart x (k+y) z := by
    intro x y z
    simp only [shift,Stretch.place,cart0,cart1,cart2,zero_add,one_mul]
  simp only [Stretch.node,port,dot,h]

lemma close_band : Band 0 1 1 0 closeBlock := by
  apply band_of
  intro e he
  rcases mem_close.mp he with rfl|rfl <;>
    norm_num [Bounded,Site,Pin,foot,straight,port,dot,bit,cart0,cart1,cart2]

lemma single_band (a : ℝ) : Band 0 2 a 1 (single a) := by
  apply band_of
  intro e he
  rcases mem_single.mp he with rfl|rfl|rfl|rfl <;>
    norm_num [Bounded,Site,Pin,enter,straight,diag,port,dot,bit,cart0,cart1,cart2]

lemma double_band (a : ℝ) : Band 0 4 a 1 (doubleBlock a) := by
  apply band_of
  intro e he
  rcases mem_double.mp he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [Bounded,Site,Pin,m0,m1,m2,m3,m4,m5,m6,m7,straight,l1,l2,l3,r1,r2,r3,
      port,dot,bit,cart0,cart1,cart2]

lemma close_still : ∀ e ∈ closeBlock, Still e := by
  intro e he
  rcases mem_close.mp he with rfl|rfl <;>
    apply still_of rfl rfl <;> norm_num [foot,straight,port,dot,cart2]

lemma single_still {a : ℝ} (ha : a ∈ J) : ∀ e ∈ single a, Still e := by
  intro e he
  rcases mem_single.mp he with rfl|rfl|rfl|rfl <;>
    apply still_of rfl rfl <;> norm_num [enter,straight,diag,port,dot,cart2] <;>
    constructor <;> linarith [ha.1,ha.2]

lemma double_travel {a : ℝ} (ha : a ∈ J) : ∀ e ∈ doubleBlock a, Travel e := by
  intro e he
  have hx : -a ≤ 1 := by linarith [ha.1]
  rcases mem_double.mp he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    apply UniformLift.travel <;>
    norm_num [UniformLift,Moved,m0,m1,m2,m3,m4,m5,m6,m7,straight,l1,l2,l3,r1,r2,r3,
      port,dot,bit,cart0,cart1,cart2,bump_low ha.2,bump_low hx,ha.2,hx,bump,max_def]

end Tiles

section TileFacts

variable {e f : Wire} {s t a : ℝ} {E : Set Wire}

lemma close_self : ∀ e ∈ closeBlock, SelfOk e := by
  intro e he
  rcases mem_close.mp he with rfl|rfl <;>
    norm_num [SelfOk,foot,straight,port,dot,bit,cart0,cart1]

lemma single_self (a : ℝ) : ∀ e ∈ single a, SelfOk e := by
  intro e he
  rcases mem_single.mp he with rfl|rfl|rfl|rfl <;>
    norm_num [SelfOk,K,enter,straight,diag,port,dot,bit,cart0,cart1] <;>
    intros <;> subst_vars <;> norm_num at *

lemma good_marks {s t z w : ℝ} (hs : s ∈ K) (ht : t ∈ K) (hne : s ≠ t)
    (h : e.marks = {(s,z),(t,w)}) (htip : e.a.dst 0 ≠ e.b.dst 0 ∨ e.a.dst 1 ≠ e.b.dst 1) :
    SelfOk e := by
  refine ⟨?_,?_,htip⟩
  · intro u y hy
    rw [h] at hy
    rcases hy with he|he <;> simp only [mem_singleton_iff,Prod.mk.injEq] at he
    · exact he.1.symm ▸ hs
    · exact he.1.symm ▸ ht
  intro x y v hy hv
  rw [h] at hy hv
  simp only [mem_insert_iff,mem_singleton_iff,Prod.mk.injEq] at hy hv
  rcases hy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hv with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact h2.symm
  · exact (hne h1).elim
  · exact (hne h1.symm).elim
  exact h2.symm

lemma double_self (a : ℝ) : ∀ e ∈ doubleBlock a, SelfOk e := by
  intro e he
  rcases mem_double.mp he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  case inr.inr.inl =>
    exact good_marks (s := 2/5) (t := 1/2) (z := 4/3) (w := -1)
      (by norm_num [K]) (by norm_num [K]) (by norm_num) rfl
      (Or.inl (show (0:ℝ) ≠ 1 from zero_ne_one))
  case inr.inr.inr.inr.inl =>
    exact good_marks (s := 1/3) (t := 5/6) (z := 1) (w := (a-3)/2)
      (by norm_num [K]) (by norm_num [K]) (by norm_num) rfl
      (Or.inl (show (0:ℝ) ≠ 6/5 by norm_num))
  all_goals
    norm_num [SelfOk,K,m0,m1,m3,m5,m6,m7,straight,l1,l2,l3,r1,r2,r3,
      port,dot,bit,cart0,cart1] <;> intros <;> subst_vars <;> norm_num at *

lemma close_real : Marked closeBlock := by
  intro e he t h
  rcases mem_close.mp he with rfl|rfl <;> simp [Wire.hit,foot,straight] at h

lemma single_real (a : ℝ) : Marked (single a) := by
  intro e he t h
  rcases mem_single.mp he with rfl|rfl|rfl|rfl <;>
    simp [Wire.hit,enter,straight,diag] at h <;> subst t
  · refine ⟨_,diag_mem a true,1/2,by norm_num [J],?_⟩
    norm_num [projectsTogether,Wire.dst,pt_apply,diag,port,dot,bit,cart0,cart1,cart2]
  refine ⟨_,diag_mem a false,1/2,by norm_num [J],?_⟩
  norm_num [projectsTogether,Wire.dst,pt_apply,diag,port,dot,bit,cart0,cart1,cart2]

lemma hit_two {x : ℝ} (h : e.marks = {(s,a),(t,x)}) (u : ℝ) : e.hit u ↔ u = s ∨ u = t := by
  simp only [Wire.hit,h,mem_insert_iff,mem_singleton_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨y,hy⟩
    exact hy.imp And.left And.left
  rintro (rfl|rfl)
  · exact ⟨a,Or.inl ⟨rfl,rfl⟩⟩
  exact ⟨x,Or.inr ⟨rfl,rfl⟩⟩

lemma hit_m2 (u : ℝ) : m2.hit u ↔ u = 2/5 ∨ u = 1/2 :=
  hit_two (a := 4/3) (x := -1) rfl u

lemma hit_m4 (a u : ℝ) : (m4 a).hit u ↔ u = 1/3 ∨ u = 5/6 :=
  hit_two (a := 1) (x := (a-3)/2) rfl u

lemma double_real (ha : a ∈ J) : Marked (doubleBlock a) := by
  intro e he t h
  rcases mem_double.mp he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp [Wire.hit,m0,straight] at h
  · simp [Wire.hit,m1] at h
    subst t
    refine ⟨m4 a,by simp [mem_double],5/6,by norm_num [J],?_⟩
    norm_num [projectsTogether,Wire.dst,pt_apply,m1,m4,r1,l2,l3,port,dot,bit,cart0,cart1,cart2]
    linarith [ha.2]
  · rcases (hit_m2 t).mp h with rfl|rfl
    · refine ⟨m4 a,by simp [mem_double],1/3,by norm_num [J],?_⟩
      norm_num [projectsTogether,Wire.dst,pt_apply,m2,m4,l1,r2,l2,l3,port,dot,bit,cart0,cart1,cart2]
    refine ⟨m3,by simp [mem_double],1/2,by norm_num [J],?_⟩
    norm_num [projectsTogether,Wire.dst,pt_apply,m2,m3,l1,r2,r1,l2,port,dot,bit,cart0,cart1,cart2]
  · simp [Wire.hit,m3] at h
    subst t
    refine ⟨m2,by simp [mem_double],1/2,by norm_num [J],?_⟩
    norm_num [projectsTogether,Wire.dst,pt_apply,m2,m3,l1,r2,r1,l2,port,dot,bit,cart0,cart1,cart2]
  · rcases (hit_m4 a t).mp h with rfl|rfl
    · refine ⟨m2,by simp [mem_double],2/5,by norm_num [J],?_⟩
      norm_num [projectsTogether,Wire.dst,pt_apply,m2,m4,l1,r2,l2,l3,port,dot,bit,cart0,cart1,cart2]
    refine ⟨m1 a,by simp [mem_double],1/2,by norm_num [J],?_⟩
    norm_num [projectsTogether,Wire.dst,pt_apply,m1,m4,r1,l2,l3,port,dot,bit,cart0,cart1,cart2]
    linarith [ha.2]
  all_goals simp [Wire.hit,m5,m6,m7,straight] at h

end TileFacts

section Screen

/-! The finite projection checks use the same table of lines for both
pictures. Only rows four and six change planar coordinates. -/

abbrev Plot := Bool → ℝ → ℝ × ℝ

def XY (p : Space) := (p 0,p 1)

def Shows (e : Wire) (p : Plot) : Prop :=
  (∀ t, XY (e.src t) = p false t) ∧ (∀ t, XY (e.dst t) = p true t)

def nonmeet (p q : Plot) : Prop := ∀ b s t, s ∈ J → t ∈ J → p b s ≠ q b t
def abut (p q : Plot) : Prop := ∀ b s t, p b s = q b t → s = 1 ∧ t = 0

variable {e f : Wire} {p q : Plot}

lemma clear_pair (he : Shows e p) (hf : Shows f q) (hh : nonmeet p q) : Match e f := by
  constructor
  · intro s hs t ht hp
    exact (hh true s t hs ht ((he.2 _).symm.trans ((Prod.ext hp.1 hp.2).trans (hf.2 _)))).elim
  intro s hs t ht hp
  exact (hh false s t hs ht ((he.1 _).symm.trans ((Prod.ext hp.1 hp.2).trans (hf.1 _)))).elim

lemma abut_pair (he : Shows e p) (hf : Shows f q) (hn : e.b = f.a) (hh : abut p q) :
    Match e f := by
  constructor
  · intro s _ t _ hp
    obtain ⟨rfl,rfl⟩ := hh true s t ((he.2 _).symm.trans ((Prod.ext hp.1 hp.2).trans (hf.2 _)))
    exact Or.inr (Or.inl ⟨Or.inr rfl,Or.inl rfl,by rw [Wire.one_dst,Wire.zero_dst,hn]⟩)
  intro s _ t _ hp
  obtain ⟨rfl,rfl⟩ := hh false s t ((he.1 _).symm.trans ((Prod.ext hp.1 hp.2).trans (hf.1 _)))
  rw [Wire.one_dst,Wire.one_src,Wire.zero_dst,Wire.zero_src,hn]

lemma check_pair (he : Shows e p) (hf : Shows f q)
    (h1 : ∀ s t, s ∈ J → t ∈ J → p true s = q true t → Cross e f s t)
    (h2 : ∀ s t, s ∈ J → t ∈ J → p false s = q false t →
      e.dst s 2 - e.src s 2 = f.dst t 2 - f.src t 2) : Match e f := by
  constructor
  · intro s hs t ht hp
    exact Or.inr (Or.inr (h1 s t hs ht ((he.2 _).symm.trans ((Prod.ext hp.1 hp.2).trans (hf.2 _)))))
  intro s hs t ht hp
  exact h2 s t hs ht ((he.1 _).symm.trans ((Prod.ext hp.1 hp.2).trans (hf.1 _)))

def p0 : Plot := fun _ s => (0,s)
def p1 : Plot := fun _ s => (1,s)
def p2 : Plot := fun _ s => (s,1+s)
def p3 : Plot := fun _ s => (1-s,1+s)
def p4 : Plot := fun b s => if b then (6/5*s,2-9/5*s) else (0,2+s)
def p5 : Plot := fun _ s => (1,2+s)
def p6 : Plot := fun b s => if b then (6/5-s/5,1/5+19/5*s) else (s,3+s)
def p7 : Plot := fun _ s => (1-s,3+s)

lemma showF0 : Shows (foot false) p0 := by
  constructor <;> intro s <;>
    norm_num [XY,Wire.src,Wire.dst,pt_apply,foot,straight,port,dot,bit,cart0,cart1,p0]

lemma showF1 : Shows (foot true) p1 := by
  constructor <;> intro s <;>
    norm_num [XY,Wire.src,Wire.dst,pt_apply,foot,straight,port,dot,bit,cart0,cart1,p1]

lemma showS0 (a : ℝ) : Shows (enter a false) p0 := by
  constructor <;> intro s <;>
    norm_num [XY,Wire.src,Wire.dst,pt_apply,enter,straight,port,dot,bit,cart0,cart1,p0]

lemma showS1 (a : ℝ) : Shows (enter a true) p1 := by
  constructor <;> intro s <;>
    norm_num [XY,Wire.src,Wire.dst,pt_apply,enter,straight,port,dot,bit,cart0,cart1,p1]

lemma showS2 : Shows (diag false) p2 := by
  constructor <;> intro s <;>
    norm_num [XY,Wire.src,Wire.dst,pt_apply,diag,straight,port,dot,bit,cart0,cart1,p2] <;> ring

lemma showS3 : Shows (diag true) p3 := by
  constructor <;> intro s <;>
    norm_num [XY,Wire.src,Wire.dst,pt_apply,diag,straight,port,dot,bit,cart0,cart1,p3] <;> ring

lemma showM0 (a : ℝ) : Shows (m0 a) p0 := by
  constructor <;> intro s <;>
    norm_num [XY,Wire.src,Wire.dst,pt_apply,m0,straight,l1,port,dot,bit,cart0,cart1,p0]

lemma showM1 (a : ℝ) : Shows (m1 a) p1 := by
  constructor <;> intro s <;>
    norm_num [XY,Wire.src,Wire.dst,pt_apply,m1,r1,port,dot,bit,cart0,cart1,p1]

lemma showM2 : Shows (m2) p2 := by
  constructor <;> intro s <;>
    norm_num [XY,Wire.src,Wire.dst,pt_apply,m2,l1,r2,port,dot,bit,cart0,cart1,p2] <;> ring

lemma showM3 : Shows (m3) p3 := by
  constructor <;> intro s <;>
    norm_num [XY,Wire.src,Wire.dst,pt_apply,m3,r1,l2,cart0,cart1,p3] <;> ring

lemma showM4 (a : ℝ) : Shows (m4 a) p4 := by
  constructor <;> intro s <;>
    norm_num [XY,Wire.src,Wire.dst,pt_apply,m4,l2,l3,cart0,cart1,p4]
      <;> (first | ring1 | constructor <;> ring)

lemma showM5 : Shows (m5) p5 := by
  constructor <;> intro s <;>
    norm_num [XY,Wire.src,Wire.dst,pt_apply,m5,straight,r2,r3,port,dot,bit,cart0,cart1,p5] <;> ring

lemma showM6 : Shows (m6) p6 := by
  constructor <;> intro s <;>
    norm_num [XY,Wire.src,Wire.dst,pt_apply,m6,straight,l3,port,dot,bit,cart0,cart1,p6]
      <;> (first | ring1 | constructor <;> ring)

lemma showM7 : Shows (m7) p7 := by
  constructor <;> intro s <;>
    norm_num [XY,Wire.src,Wire.dst,pt_apply,m7,straight,r3,port,dot,bit,cart0,cart1,p7] <;> ring

end Screen

section Plane

lemma plane01 : nonmeet p0 p1 := by
  rintro b s t ⟨hs,hu⟩ ⟨ht,hv⟩ h
  simp only [p0,p1,Prod.mk.injEq] at h
  linarith

lemma plane02 : abut p0 p2 := by
  intro b s t h
  simp only [p0,p2,Prod.mk.injEq] at h
  constructor <;> linarith

lemma plane03 : nonmeet p0 p3 := by
  rintro b s t ⟨hs,hu⟩ ⟨ht,hv⟩ h
  simp only [p0,p3,Prod.mk.injEq] at h
  linarith

lemma plane04 : nonmeet p0 p4 := by
  rintro b s t ⟨hs,hu⟩ ⟨ht,hv⟩ h
  cases b <;> simp only [p0,p4,Prod.mk.injEq,Bool.false_eq_true,if_false,if_true] at h <;> linarith

lemma plane05 : nonmeet p0 p5 := by
  rintro b s t ⟨hs,hu⟩ ⟨ht,hv⟩ h
  simp only [p0,p5,Prod.mk.injEq] at h
  linarith

lemma plane06 : nonmeet p0 p6 := by
  rintro b s t ⟨hs,hu⟩ ⟨ht,hv⟩ h
  cases b <;> simp only [p0,p6,Prod.mk.injEq,Bool.false_eq_true,if_false,if_true] at h <;> linarith

lemma plane07 : nonmeet p0 p7 := by
  rintro b s t ⟨hs,hu⟩ ⟨ht,hv⟩ h
  simp only [p0,p7,Prod.mk.injEq] at h
  linarith

lemma plane12 : nonmeet p1 p2 := by
  rintro b s t ⟨hs,hu⟩ ⟨ht,hv⟩ h
  simp only [p1,p2,Prod.mk.injEq] at h
  linarith

lemma plane13 : abut p1 p3 := by
  intro b s t h
  simp only [p1,p3,Prod.mk.injEq] at h
  constructor <;> linarith

lemma plane15 : nonmeet p1 p5 := by
  rintro b s t ⟨hs,hu⟩ ⟨ht,hv⟩ h
  simp only [p1,p5,Prod.mk.injEq] at h
  linarith

lemma plane16 : nonmeet p1 p6 := by
  rintro b s t ⟨hs,hu⟩ ⟨ht,hv⟩ h
  cases b <;> simp only [p1,p6,Prod.mk.injEq,Bool.false_eq_true,if_false,if_true] at h <;> linarith

lemma plane17 : nonmeet p1 p7 := by
  rintro b s t ⟨hs,hu⟩ ⟨ht,hv⟩ h
  simp only [p1,p7,Prod.mk.injEq] at h
  linarith

lemma plane25 : abut p2 p5 := by
  intro b s t h
  simp only [p2,p5,Prod.mk.injEq] at h
  constructor <;> linarith

lemma plane26 : nonmeet p2 p6 := by
  rintro b s t ⟨hs,hu⟩ ⟨ht,hv⟩ h
  cases b <;> simp only [p2,p6,Prod.mk.injEq,Bool.false_eq_true,if_false,if_true] at h <;> linarith

lemma plane27 : nonmeet p2 p7 := by
  rintro b s t ⟨hs,hu⟩ ⟨ht,hv⟩ h
  simp only [p2,p7,Prod.mk.injEq] at h
  linarith

lemma plane34 : abut p3 p4 := by
  intro b s t h
  cases b <;> simp only [p3,p4,Prod.mk.injEq,Bool.false_eq_true,if_false,if_true] at h <;>
    constructor <;> linarith

lemma plane35 : nonmeet p3 p5 := by
  rintro b s t ⟨hs,hu⟩ ⟨ht,hv⟩ h
  simp only [p3,p5,Prod.mk.injEq] at h
  linarith

lemma plane36 : nonmeet p3 p6 := by
  rintro b s t ⟨hs,hu⟩ ⟨ht,hv⟩ h
  cases b <;> simp only [p3,p6,Prod.mk.injEq,Bool.false_eq_true,if_false,if_true] at h <;> linarith

lemma plane37 : nonmeet p3 p7 := by
  rintro b s t ⟨hs,hu⟩ ⟨ht,hv⟩ h
  simp only [p3,p7,Prod.mk.injEq] at h
  linarith

lemma plane45 : nonmeet p4 p5 := by
  rintro b s t ⟨hs,hu⟩ ⟨ht,hv⟩ h
  cases b <;> simp only [p4,p5,Prod.mk.injEq,Bool.false_eq_true,if_false,if_true] at h <;> linarith

lemma plane46 : abut p4 p6 := by
  intro b s t h
  cases b <;> simp only [p4,p6,Prod.mk.injEq,Bool.false_eq_true,if_false,if_true] at h <;>
    constructor <;> linarith

lemma plane47 : nonmeet p4 p7 := by
  rintro b s t ⟨hs,hu⟩ ⟨ht,hv⟩ h
  cases b <;> simp only [p4,p7,Prod.mk.injEq,Bool.false_eq_true,if_false,if_true] at h <;> linarith

lemma plane56 : nonmeet p5 p6 := by
  rintro b s t ⟨hs,hu⟩ ⟨ht,hv⟩ h
  cases b <;> simp only [p5,p6,Prod.mk.injEq,Bool.false_eq_true,if_false,if_true] at h <;> linarith

lemma plane57 : abut p5 p7 := by
  intro b s t h
  simp only [p5,p7,Prod.mk.injEq] at h
  constructor <;> linarith


lemma single23 : Match (diag false) (diag true) := by
  apply check_pair showS2 showS3
  · intro s t _ _ hp
    simp only [p2,p3,Prod.mk.injEq] at hp
    obtain ⟨rfl,rfl⟩ : s = 1/2 ∧ t = 1/2 := by constructor <;> linarith
    norm_num [Cross,Wire.vec,Wire.dst,pt_apply,planarDet,diag,port,bit,dot,cart0,cart1,cart2]
  intro s t _ _ _
  change (diag false).src s 2 - _ = (diag true).src t 2 - _
  rw [sub_self,sub_self]

lemma moved23 : Match m2 m3 := by
  apply check_pair showM2 showM3 <;> intro s t _ _ hp <;>
    simp only [p2,p3,Prod.mk.injEq] at hp <;>
    obtain ⟨rfl,rfl⟩ : s = 1/2 ∧ t = 1/2 := by constructor <;> linarith
  · norm_num [Cross,Wire.vec,Wire.dst,pt_apply,planarDet,m2,m3,l1,r1,l2,r2,
      port,bit,dot,cart0,cart1,cart2]
  norm_num [Wire.dst,Wire.src,pt_apply,m2,m3,l1,r1,l2,r2,port,dot,cart2]

lemma moved14 {a : ℝ} (ha : a ∈ J) : Match (m1 a) (m4 a) := by
  apply check_pair (showM1 a) (showM4 a)
  · intro s t _ _ hp
    simp only [p1,p4,if_true,Prod.mk.injEq] at hp
    obtain ⟨rfl,rfl⟩ : s = 1/2 ∧ t = 5/6 := by constructor <;> linarith
    norm_num [Cross,Wire.vec,Wire.dst,pt_apply,planarDet,m1,m4,r1,l2,l3,
      port,bit,dot,cart0,cart1,cart2]
    constructor <;> linarith [ha.2]
  intro s t _ _ hp
  norm_num [p1,p4] at hp

lemma moved24 (a : ℝ) : Match m2 (m4 a) := by
  apply check_pair showM2 (showM4 a)
  · intro s t _ _ hp
    simp only [p2,p4,if_true,Prod.mk.injEq] at hp
    obtain ⟨rfl,rfl⟩ : s = 2/5 ∧ t = 1/3 := by constructor <;> linarith
    norm_num [Cross,Wire.vec,Wire.dst,pt_apply,planarDet,m2,m4,l1,r2,l2,l3,
      port,bit,dot,cart0,cart1,cart2]
  rintro s t _ ⟨ht,_⟩ hp
  norm_num [p2,p4] at hp
  linarith

lemma moved67 : Match m6 m7 := by
  apply check_pair showM6 showM7
  · rintro s t ⟨_,hs⟩ ⟨ht,_⟩ hp
    simp only [p6,p7,if_true,Prod.mk.injEq] at hp
    linarith
  intro s t _ _ hp
  norm_num [p6,p7] at hp
  obtain ⟨rfl,rfl⟩ : s = 1/2 ∧ t = 1/2 := by constructor <;> linarith
  norm_num [Wire.dst,Wire.src,pt_apply,m6,m7,straight,l3,r3,port,dot,cart2]

end Plane

section TilePieces

def Fits (E : Set Wire) := ∀ e ∈ E, ∀ f ∈ E, e ≠ f → Match e f

lemma Fits.cons {e : Wire} {E : Set Wire} (h : ∀ f ∈ E, Match e f) (g : Fits E) :
    Fits (insert e E) := by
  rintro x (rfl|hx) y (h1|hy) hn
  · exact (hn h1.symm).elim
  · exact h y hy
  · subst y; exact (h x hx).rev
  exact g x hx y hy hn

lemma Fits.last (e : Wire) : Fits {e} := by
  intro f hf g hg hn
  exact (hn ((mem_singleton_iff.mp hf).trans (mem_singleton_iff.mp hg).symm)).elim

lemma Fits.piece {E : Set Wire} (h : Fits E) (fin : E.Finite)
    (hs : ∀ e ∈ E, SelfOk e) (hr : Marked E)
    (hn : ∀ e ∈ E, e.a.src 1 ≠ e.b.src 1) : Piece E := by
  refine ⟨fin,hs,?_,hr⟩
  intro e he f hf
  by_cases heq : e = f
  · subst f; exact Match.self (hs e he) (Or.inr (hn e he))
  exact h e he f hf heq

lemma close_piece : Piece closeBlock := by
  refine Fits.piece ?_ (by simp [closeBlock]) close_self close_real ?_
  case refine_2 =>
    intro e he
    rcases mem_close.mp he with rfl|rfl <;> exact zero_ne_one
  unfold closeBlock
  apply Fits.cons
  · intro f hf
    rw [mem_singleton_iff] at hf
    subst f
    exact clear_pair showF0 showF1 plane01
  exact Fits.last _

lemma single_piece (a : ℝ) : Piece (single a) := by
  refine Fits.piece ?_ (by simp [single]) (single_self a) (single_real a) ?_
  case refine_2 =>
    intro e he
    rcases mem_single.mp he with rfl|rfl|rfl|rfl <;>
      norm_num [enter,straight,diag,port,dot,cart1]
  unfold single
  apply Fits.cons
  · intro f hf
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl
    · exact clear_pair (showS0 a) (showS1 a) plane01
    · exact abut_pair (showS0 a) showS2 rfl plane02
    · exact clear_pair (showS0 a) showS3 plane03
  apply Fits.cons
  · intro f hf
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl
    · exact clear_pair (showS1 a) showS2 plane12
    · exact abut_pair (showS1 a) showS3 rfl plane13
  apply Fits.cons
  · intro f hf
    rw [mem_singleton_iff] at hf
    subst f
    exact single23
  exact Fits.last _

lemma double_piece {a : ℝ} (ha : a ∈ J) : Piece (doubleBlock a) := by
  refine Fits.piece ?_ (by simp [doubleBlock]) (double_self a) (double_real ha) ?_
  case refine_2 =>
    intro e he
    rcases mem_double.mp he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [m0,m1,m2,m3,m4,m5,m6,m7,straight,l1,l2,l3,r1,r2,r3,port,dot,cart1]
  unfold doubleBlock
  apply Fits.cons
  · intro f hf
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact clear_pair (showM0 a) (showM1 a) plane01
    · exact abut_pair (showM0 a) showM2 rfl plane02
    · exact clear_pair (showM0 a) showM3 plane03
    · exact clear_pair (showM0 a) (showM4 a) plane04
    · exact clear_pair (showM0 a) showM5 plane05
    · exact clear_pair (showM0 a) showM6 plane06
    · exact clear_pair (showM0 a) showM7 plane07
  apply Fits.cons
  · intro f hf
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
    · exact clear_pair (showM1 a) showM2 plane12
    · exact abut_pair (showM1 a) showM3 rfl plane13
    · exact moved14 ha
    · exact clear_pair (showM1 a) showM5 plane15
    · exact clear_pair (showM1 a) showM6 plane16
    · exact clear_pair (showM1 a) showM7 plane17
  apply Fits.cons
  · intro f hf
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl
    · exact moved23
    · exact moved24 a
    · exact abut_pair showM2 showM5 rfl plane25
    · exact clear_pair showM2 showM6 plane26
    · exact clear_pair showM2 showM7 plane27
  apply Fits.cons
  · intro f hf
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact abut_pair showM3 (showM4 a) rfl plane34
    · exact clear_pair showM3 showM5 plane35
    · exact clear_pair showM3 showM6 plane36
    · exact clear_pair showM3 showM7 plane37
  apply Fits.cons
  · intro f hf
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl
    · exact clear_pair (showM4 a) showM5 plane45
    · exact abut_pair (showM4 a) showM6 rfl plane46
    · exact clear_pair (showM4 a) showM7 plane47
  apply Fits.cons
  · intro f hf
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl
    · exact clear_pair showM5 showM6 plane56
    · exact abut_pair showM5 showM7 rfl plane57
  apply Fits.cons
  · intro f hf
    rw [mem_singleton_iff] at hf
    subst f
    exact moved67
  exact Fits.last _

end TilePieces

section Profile

/-! A vertical smoothing connects each top port to the bottom port on its
side. A horizontal smoothing connects the two top ports to each other and
the two bottom ports to each other. Only colors off the ports incur a cost. -/

variable {C : Type}

def Border (u v : Bool → C) (x : C) : Prop :=
  (∃ b, x = u b) ∨ (∃ b, x = v b)

structure Profile (S : Set C) (u v : Bool → C) (d : Bool) (n : ℕ) : Prop where
  vert : d = true → ∀ b, u b = v b
  horiz : d = false → u false = u true ∧ v false = v true
  cost : ∃ T : Finset C, T.card ≤ n ∧ ∀ x ∈ S, x ∈ T ∨ Border u v x

def toll (d e : Bool) : ℕ := if d || e then 0 else 1

variable {u m v : Bool → C} {d e : Bool} {n k : ℕ} {S R : Set C}

lemma Profile.stack (h : Profile S u m d n) (g : Profile R m v e k) :
    Profile (S ∪ R) u v (d && e) (n+k+toll d e) := by
  classical
  constructor
  · intro hh b
    obtain ⟨hd,he⟩ := Bool.and_eq_true _ _ |>.mp hh
    exact (h.vert hd b).trans (g.vert he b)
  · intro hh
    cases d <;> cases e
    · exact ⟨(h.horiz rfl).1,(g.horiz rfl).2⟩
    · exact ⟨(h.horiz rfl).1,by rw [← g.vert rfl,← g.vert rfl,(h.horiz rfl).2]⟩
    · exact ⟨by rw [h.vert rfl,h.vert rfl,(g.horiz rfl).1],(g.horiz rfl).2⟩
    · contradiction
  obtain ⟨T,hT,ht⟩ := h.cost
  obtain ⟨U,hU,hu⟩ := g.cost
  have mid : ∃ V : Finset C, V.card ≤ toll d e ∧ ∀ b, m b ∈ V ∨ Border u v (m b) := by
    cases d
    · cases e
      · refine ⟨{m false},by simp [toll],?_⟩
        intro b
        left
        rw [Finset.mem_singleton]
        cases b
        · rfl
        · exact (h.horiz rfl).2.symm
      exact ⟨∅,by simp,fun b => Or.inr (Or.inr ⟨b,g.vert rfl b⟩)⟩
    exact ⟨∅,by simp,fun b => Or.inr (Or.inl ⟨b,(h.vert rfl b).symm⟩)⟩
  obtain ⟨V,hV,hv⟩ := mid
  refine ⟨T ∪ U ∪ V,?_,?_⟩
  · exact (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add hT hU)) hV)
  rintro x (hx|hx)
  · rcases ht _ hx with ht'|⟨b,rfl⟩|⟨b,rfl⟩
    · exact Or.inl (by simp [ht'])
    · exact Or.inr (Or.inl ⟨b,rfl⟩)
    · exact (hv b).imp_left (fun h' => by simp [h'])
  rcases hu _ hx with hu'|⟨b,rfl⟩|⟨b,rfl⟩
  · exact Or.inl (by simp [hu'])
  · exact (hv b).imp_left (fun h' => by simp [h'])
  exact Or.inr (Or.inr ⟨b,rfl⟩)

def ports (A : Ink C) (a t : ℝ) := fun b => A.atN (port a t b)

def LocalProfile (A : Ink C) (E : Set Wire) (a b L : ℝ) (d : Bool) (n : ℕ) :=
  Profile (A.seen E) (ports A a 0) (ports A b L) d n

lemma local_stack {A : Ink C} {E B : Set Wire} {a b c L M : ℝ}
    (h : LocalProfile A E a b L d n)
    (g : LocalProfile ((shift L).pull A) B b c M e k) :
    LocalProfile A (E ∪ (shift L).pack B) a c (L+M) (d && e) (n+k+toll d e) := by
  have hh : ∀ x y, ports ((shift L).pull A) x y = ports A x (L+y) := by
    intro x y
    funext i
    exact (Stretch.atN _ _ _).trans (congrArg A.atN (port_slide _ _ _ _))
  unfold LocalProfile at *
  rw [hh,hh,add_zero] at g
  rw [seen_union,Stretch.seen]
  exact h.stack g

def ShowsIn (A : Ink C) (w : Wire) (S : Set C) :=
  ∀ t, w.stop t → ∀ b, A.k (w.dst t) b ∈ S

lemma seen_of_shows {A : Ink C} {E : Set Wire} (h : ∀ w ∈ E, ShowsIn A w S) :
    A.seen E ⊆ S := by
  rintro c ⟨w,hw,t,ht,b,rfl⟩
  exact h _ hw t ht b

lemma zero_cost {A : Ink C} {E : Set Wire}
    (h : ∀ w ∈ E, ShowsIn A w {x | Border u v x}) :
    ∃ T : Finset C, T.card ≤ 0 ∧ ∀ x ∈ A.seen E, x ∈ T ∨ Border u v x :=
  ⟨∅,le_rfl,fun _ hx => Or.inr (seen_of_shows h hx)⟩

lemma one_cost {A : Ink C} {E : Set Wire} (o : C)
    (h : ∀ w ∈ E, ShowsIn A w {x | x = o ∨ Border u v x}) :
    ∃ T : Finset C, T.card ≤ 1 ∧ ∀ x ∈ A.seen E, x ∈ T ∨ Border u v x := by
  refine ⟨{o},by simp,fun x hx => ?_⟩
  rw [Finset.mem_singleton]
  exact seen_of_shows h hx

lemma bit_eq {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

lemma flip_bit (d f : Bool) : d = f ∨ d = !f := by
  by_cases h : d = f
  · exact Or.inl h
  exact Or.inr (bit_eq h)

end Profile

section Runs

variable {C : Type} {A : Ink C} {E : Set Wire} {e f : Wire} {s t a : ℝ} {S : Set C}

lemma hit_only {z : ℝ} (h : e.marks = {(s,z)}) : ∀ u, e.hit u ↔ u = s := by
  intro u
  simp [Wire.hit,h]

structure OneRun (A : Ink C) (e : Wire) (s : ℝ) : Prop where
  first : A.k (e.dst s) (!A.dir e) = A.atN e.a
  last : A.k (e.dst s) (A.dir e) = A.atN e.b
  shows : ∀ {S : Set C}, A.atN e.a ∈ S → A.atN e.b ∈ S → ShowsIn A e S

structure TwoRuns (A : Ink C) (e : Wire) (s t : ℝ) : Prop where
  first : A.k (e.dst s) (!A.dir e) = A.atN e.a
  last : A.k (e.dst t) (A.dir e) = A.atN e.b
  mid : A.k (e.dst s) (A.dir e) = A.k (e.dst t) (!A.dir e)
  shows : ∀ {S : Set C}, A.atN e.a ∈ S → A.atN e.b ∈ S →
    A.k (e.dst s) (A.dir e) ∈ S → ShowsIn A e S

namespace Traffic

variable (h : Traffic A E)
include h

lemma show_tips (he : e ∈ E) (ha : A.atN e.a ∈ S) (hb : A.atN e.b ∈ S)
    (hi : ∀ r, e.hit r → ∀ b, A.k (e.dst r) b ∈ S) : ShowsIn A e S := by
  rintro r ((rfl|rfl)|hr) b
  · rwa [Wire.zero_dst,h.start he]
  · rwa [Wire.one_dst,h.finish he]
  exact hi r hr b

lemma clear (he : e ∈ E) (hm : e.marks = ∅) (ha : A.atN e.a ∈ S) : ShowsIn A e S := by
  exact h.show_tips he ha ((h.plain he hm) ▸ ha) (by simp [Wire.hit,hm])

lemma one (he : e ∈ E) (hs : s ∈ K) (hm : ∀ r, e.hit r ↔ r = s) : OneRun A e s := by
  have hh : e.stop s := Or.inr ((hm s).mpr rfl)
  have h1 := h.run e he 0 s (Or.inl (Or.inl rfl)) hh hs.1 (by
    intro u hu hhit
    exact hu.2.ne ((hm u).mp hhit))
  have h2 := h.run e he s 1 hh (Or.inl (Or.inr rfl)) hs.2 (by
    intro u hu hhit
    exact hu.1.ne' ((hm u).mp hhit))
  rw [Wire.zero_dst,h.start he] at h1
  rw [Wire.one_dst,h.finish he] at h2
  refine ⟨h1.symm,h2,?_⟩
  intro S ha hb
  apply h.show_tips he ha hb
  intro u hu b
  obtain rfl := (hm u).mp hu
  rcases flip_bit b (A.dir e) with rfl|rfl
  · rwa [h2]
  rwa [← h1]

lemma two (he : e ∈ E) (hs : 0 < s) (ht : t < 1) (hst : s < t)
    (hm : ∀ r, e.hit r ↔ r = s ∨ r = t) : TwoRuns A e s t := by
  have h1 : e.stop s := Or.inr ((hm s).mpr (Or.inl rfl))
  have h2 : e.stop t := Or.inr ((hm t).mpr (Or.inr rfl))
  have hl := h.run e he 0 s (Or.inl (Or.inl rfl)) h1 hs (by
    intro u hu hhit
    rcases (hm u).mp hhit with rfl|rfl <;> linarith [hu.2])
  have hr := h.run e he t 1 h2 (Or.inl (Or.inr rfl)) ht (by
    intro u hu hhit
    rcases (hm u).mp hhit with rfl|rfl <;> linarith [hu.1])
  have hx := h.run e he s t h1 h2 hst (by
    intro u hu hhit
    exact ((hm u).mp hhit).elim hu.1.ne' hu.2.ne)
  rw [Wire.zero_dst,h.start he] at hl
  rw [Wire.one_dst,h.finish he] at hr
  refine ⟨hl.symm,hr,hx,?_⟩
  intro S ha hb hm'
  apply h.show_tips he ha hb
  intro u hu b
  rcases (hm u).mp hu with rfl|rfl <;> rcases flip_bit b (A.dir e) with rfl|rfl
  · exact hm'
  · rwa [← hl]
  · rwa [hr]
  rwa [← hx]

end Traffic

end Runs

section SingleFlow

variable {C : Type} {A : Ink C} {a : ℝ} {p : Bool}

lemma glue {k : Space → Bool → C} {x y : Space} {b d : Bool} {u v : C}
    (h : ∀ f, k x f = k y (!f)) (h1 : k x b = u) (h2 : k y d = v) (hn : d = !b) :
    u = v := h1.symm.trans ((h b).trans (by rw [← hn]; exact h2))

lemma close_profile (h : Traffic A closeBlock) : LocalProfile A closeBlock 1 0 1 true 0 := by
  constructor
  · intro _ b
    exact h.plain (foot_mem b) rfl
  · simp
  apply zero_cost
  intro e he
  rcases mem_close.mp he with rfl|rfl
  · exact h.clear (foot_mem false) rfl (Or.inl ⟨false,rfl⟩)
  exact h.clear (foot_mem true) rfl (Or.inl ⟨true,rfl⟩)

lemma enter_dir (h : Traffic A (single a)) (b : Bool) :
    A.dir (enter a b) = A.dir (diag b) :=
  h.step _ (enter_mem a b) _ (diag_mem a b) rfl

lemma single_profile (h : Traffic A (single a))
    (hp : (A.dir (enter a false) = A.dir (enter a true)) ↔ p = true) :
    LocalProfile A (single a) a 1 2 p 0 := by
  have e0 := h.plain (enter_mem a false) rfl
  have e1 := h.plain (enter_mem a true) rfl
  have h0 := h.one (diag_mem a false) (s := 1/2) (by norm_num [K])
    (hit_only (z := -1) rfl)
  have h1 := h.one (diag_mem a true) (s := 1/2) (by norm_num [K])
    (hit_only (z := 1) rfl)
  have hc := h.turn _ (diag_mem a false) _ (diag_mem a true) (1/2) (by norm_num [J])
    (1/2) (by norm_num [J])
    (by norm_num [projectsTogether,Wire.dst,pt_apply,diag,port,dot,bit,cart0,cart1])
    (by norm_num [Wire.dst,pt_apply,diag,port,dot,bit,cart2])
  rw [enter_dir h,enter_dir h] at hp
  constructor
  · intro hd b
    have hw := hp.mpr hd
    cases b
    · exact e0.trans (glue hc h0.first h1.last (by rw [hw,Bool.not_not]))
    exact e1.trans (glue hc h0.last h1.first (by rw [hw])).symm
  · intro hd
    have hw := bit_eq (show A.dir (diag true) ≠ A.dir (diag false) by
      intro he
      exact Bool.noConfusion (hd.symm.trans (hp.mp he.symm)))
    exact ⟨e0.trans ((glue hc h0.first h1.first (by rw [hw])).trans e1.symm),
      (glue hc h0.last h1.last hw).symm⟩
  · apply zero_cost
    intro e he
    rcases mem_single.mp he with rfl|rfl|rfl|rfl
    · exact h.clear (enter_mem a false) rfl (Or.inl ⟨false,rfl⟩)
    · exact h.clear (enter_mem a true) rfl (Or.inl ⟨true,rfl⟩)
    · exact h0.shows (Or.inl ⟨false,e0.symm⟩) (Or.inr ⟨true,rfl⟩)
    exact h1.shows (Or.inl ⟨true,e1.symm⟩) (Or.inr ⟨false,rfl⟩)

end SingleFlow

section DoubleFlow

/-! The rerouted pair. In this block the smoothing is vertical, and every
color off the boundary is represented at the right vertex of level one. -/

lemma inM0 (a : ℝ) : m0 a ∈ doubleBlock a := by simp [mem_double]
lemma inM1 (a : ℝ) : m1 a ∈ doubleBlock a := by simp [mem_double]
lemma inM2 (a : ℝ) : m2 ∈ doubleBlock a := by simp [mem_double]
lemma inM3 (a : ℝ) : m3 ∈ doubleBlock a := by simp [mem_double]
lemma inM4 (a : ℝ) : m4 a ∈ doubleBlock a := by simp [mem_double]
lemma inM5 (a : ℝ) : m5 ∈ doubleBlock a := by simp [mem_double]
lemma inM6 (a : ℝ) : m6 ∈ doubleBlock a := by simp [mem_double]
lemma inM7 (a : ℝ) : m7 ∈ doubleBlock a := by simp [mem_double]

variable {C : Type} {A : Ink C} {a : ℝ}

lemma double_out (h : Traffic A (doubleBlock a)) :
    A.dir (m0 a) = A.dir m7 ∧ A.dir (m1 a) = A.dir m6 := by
  exact ⟨(h.step _ (inM0 a) _ (inM2 a) rfl).trans
    ((h.step _ (inM2 a) _ (inM5 a) rfl).trans (h.step _ (inM5 a) _ (inM7 a) rfl)),
    (h.step _ (inM1 a) _ (inM3 a) rfl).trans
      ((h.step _ (inM3 a) _ (inM4 a) rfl).trans (h.step _ (inM4 a) _ (inM6 a) rfl))⟩

lemma double_turns (ha : a ∈ J) (h : Traffic A (doubleBlock a)) :
    (∀ b, A.k ((m1 a).dst (1/2)) b = A.k ((m4 a).dst (5/6)) (!b)) ∧
    (∀ b, A.k (m2.dst (2/5)) b = A.k ((m4 a).dst (1/3)) (!b)) ∧
    (∀ b, A.k (m2.dst (1/2)) b = A.k (m3.dst (1/2)) (!b)) := by
  refine ⟨h.turn _ (inM1 a) _ (inM4 a) _ (by norm_num [J]) _ (by norm_num [J]) ?_ ?_,
    h.turn _ (inM2 a) _ (inM4 a) _ (by norm_num [J]) _ (by norm_num [J]) ?_ ?_,
    h.turn _ (inM2 a) _ (inM3 a) _ (by norm_num [J]) _ (by norm_num [J]) ?_ ?_⟩
  all_goals
    norm_num [projectsTogether,Wire.dst,pt_apply,m1,m2,m3,m4,l1,l2,l3,r1,r2,
      port,dot,bit,cart0,cart1,cart2]
  linarith [ha.2]

lemma double_profile (ha : a ∈ J) (h : Traffic A (doubleBlock a))
    (hanti : A.dir (m0 a) ≠ A.dir (m1 a)) :
    LocalProfile A (doubleBlock a) a 1 4 true 1 := by
  have h0 : A.atN (port a 0 false) = A.atN l1 := h.plain (inM0 a) rfl
  have h1 := h.one (inM1 a) (s := 1/2) (by norm_num [K]) (hit_only (z := 11/6) rfl)
  have h2 := h.two (inM2 a) (s := 2/5) (t := 1/2) (by norm_num) (by norm_num)
    (by norm_num) hit_m2
  have h3 := h.one (inM3 a) (s := 1/2) (by norm_num [K]) (hit_only (z := 1) rfl)
  have h4 := h.two (inM4 a) (s := 1/3) (t := 5/6) (by norm_num) (by norm_num)
    (by norm_num) (hit_m4 a)
  have h5 : A.atN r2 = A.atN r3 := h.plain (inM5 a) rfl
  have h6 : A.atN l3 = A.atN (port 1 4 true) := h.plain (inM6 a) rfl
  have h7 : A.atN r3 = A.atN (port 1 4 false) := h.plain (inM7 a) rfl
  have d02 := h.step _ (inM0 a) _ (inM2 a) rfl
  have d13 := h.step _ (inM1 a) _ (inM3 a) rfl
  have d34 := h.step _ (inM3 a) _ (inM4 a) rfl
  have d32 : A.dir m3 = !A.dir m2 := by rw [← d02,← d13]; exact bit_eq hanti.symm
  have d42 := d34.symm.trans d32
  obtain ⟨c14,c24,c23⟩ := double_turns ha h
  have a12 : A.atN l1 = A.atN l2 := glue c24 h2.first h4.first (by rw [d42])
  have b12 : A.atN r2 = A.atN l2 := glue c23 h2.last h3.last d32
  have hR : A.atN (port a 0 true) = A.atN l3 :=
    glue c14 h1.first h4.last (by rw [Bool.not_not,d13,d34])
  have hmid2 : A.k (m2.dst (2/5)) (A.dir m2) = A.atN r1 :=
    h2.mid.trans ((c23 _).trans (by have hz := h3.first; rw [d32] at hz; exact hz))
  have hmid4 : A.k ((m4 a).dst (1/3)) (A.dir (m4 a)) = A.atN r1 :=
    (by rw [d42,← c24]; exact hmid2)
  constructor
  · intro _ b
    cases b
    · exact h0.trans (a12.trans (b12.symm.trans (h5.trans h7)))
    exact hR.trans h6
  · simp
  apply one_cost (A.atN r1)
  let S := {x | x = A.atN r1 ∨ Border (ports A a 0) (ports A 1 4) x}
  have hL : A.atN l1 ∈ S := Or.inr (Or.inl ⟨false,h0.symm⟩)
  have hL2 : A.atN l2 ∈ S := a12 ▸ hL
  have hR2 : A.atN r2 ∈ S := b12.symm ▸ hL2
  have hL3 : A.atN l3 ∈ S := Or.inr (Or.inr ⟨true,h6⟩)
  have hR3 : A.atN r3 ∈ S := Or.inr (Or.inr ⟨false,h7⟩)
  intro e he
  rcases mem_double.mp he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h.clear (inM0 a) rfl (Or.inr (Or.inl ⟨false,rfl⟩))
  · exact h1.shows (Or.inr (Or.inl ⟨true,rfl⟩)) (Or.inl rfl)
  · exact h2.shows hL hR2 (Or.inl hmid2)
  · exact h3.shows (Or.inl rfl) hL2
  · exact h4.shows hL2 hL3 (Or.inl hmid4)
  · exact h.clear (inM5 a) rfl hR2
  · exact h.clear (inM6 a) rfl hL3
  exact h.clear (inM7 a) rfl hR3

end DoubleFlow

section Stacks

/-! Stacking blocks with a final pair of straight exit edges. -/

def depth (r : ℕ) : ℝ := 2*(r:ℝ)+1

lemma depth_pos (r : ℕ) : 0 < depth r := by unfold depth; positivity
lemma depth_succ (r : ℕ) : depth (r+1) = 2 + depth r := by simp [depth]; ring
lemma depth_double (p l : ℕ) : depth (2*(p+1)+l) = 4 + depth (2*p+l) := by
  simp [depth]
  ring

def ordinary : ℕ → ℝ → Set Wire
  | 0,_ => closeBlock
  | k+1,a => single a ∪ (shift 2).pack (ordinary k 1)

def blocks : ℕ → ℕ → ℝ → Set Wire
  | 0,l,a => ordinary l a
  | p+1,l,a => doubleBlock a ∪ (shift 4).pack (blocks p l 1)

structure Stack (a L : ℝ) (E : Set Wire) : Prop where
  piece : Piece E
  band : Band 0 L a 0 E
  travel : ∀ e ∈ E, Travel e

variable {a : ℝ} {C : Type} {A : Ink C} {d : Bool} {p k l : ℕ}

lemma ordinary_stack (k : ℕ) (ha : a ∈ J) (h0 : k = 0 → a = 1) :
    Stack a (depth k) (ordinary k a) ∧ ∀ e ∈ ordinary k a, Still e := by
  induction k generalizing a with
  | zero =>
    have he := h0 rfl
    subst a
    rw [ordinary,show depth 0 = 1 by norm_num [depth]]
    exact ⟨⟨close_piece,close_band,fun e he => (close_still e he).travel⟩,close_still⟩
  | succ k ih =>
    obtain ⟨h,g⟩ := ih j1 (fun _ => rfl)
    rw [ordinary,depth_succ]
    have still := still_stack (single_still ha) g 2
    exact ⟨⟨(single_band a).stack_piece h.band (single_piece a) h.piece,
      (single_band a).stack h.band (by norm_num) (depth_pos _),fun e he => (still e he).travel⟩,still⟩

lemma blocks_stack (p : ℕ) (hl : 0 < l) (ha : a ∈ J) :
    Stack a (depth (2*p+l)) (blocks p l a) := by
  induction p generalizing a with
  | zero =>
    simp only [blocks,mul_zero,zero_add]
    exact (ordinary_stack l ha (fun h => (hl.ne' h).elim)).1
  | succ p ih =>
    have h := ih j1
    rw [blocks,depth_double]
    exact ⟨(double_band a).stack_piece h.band (double_piece ha) h.piece,
      (double_band a).stack h.band (by norm_num) (depth_pos _),
      travel_stack (double_travel ha) h.travel _⟩

def firstEdge (p : ℕ) (a : ℝ) (b : Bool) : Wire :=
  if p = 0 then enter a b else if b then m1 a else m0 a

lemma first_mem (p : ℕ) (hl : 0 < l) (a : ℝ) (b : Bool) :
    firstEdge p a b ∈ blocks p l a := by
  cases p
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    exact Or.inl (enter_mem a b)
  · cases b
    · exact Or.inl (inM0 a)
    · exact Or.inl (inM1 a)

lemma first_node (p : ℕ) (a : ℝ) (b : Bool) : (firstEdge p a b).a = port a 0 b := by
  cases p <;> cases b <;> rfl

lemma first_far (p : ℕ) (a : ℝ) (b : Bool) :
    (firstEdge p a b).b.src = (port (-1) 1 b).src := by
  cases p <;> cases b <;> rfl

lemma ordinary_profile (k : ℕ) (h : Traffic A (ordinary (k+1) a))
    (hd : (A.dir (enter a false) = A.dir (enter a true)) ↔ d = true) :
    LocalProfile A (ordinary (k+1) a) a 0 (depth (k+1)) d (if d then 0 else k) := by
  induction k generalizing a A with
  | zero =>
    rw [ordinary,ordinary] at h
    have x := single_profile (h.sub subset_union_left) hd
    have y := close_profile ((shift 2).traffic (h.sub subset_union_right))
    have hh := local_stack x y
    rw [ordinary,ordinary,depth_succ,show depth 0 = 1 by norm_num [depth]]
    cases d <;> simpa [toll] using hh
  | succ k ih =>
    rw [ordinary] at h
    have h0 := h.sub subset_union_left
    have h1 := (shift 2).traffic (h.sub subset_union_right)
    have pass : ∀ b, A.dir (enter a b) = ((shift 2).pull A).dir (enter 1 (!b)) := by
      intro b
      rw [enter_dir h0]
      have g : enter 1 (!b) ∈ ordinary (k+1) 1 := Or.inl (enter_mem _ _)
      apply h.step _ (Or.inl (diag_mem a b)) _ (Or.inr ((shift 2).mem g))
      change port 1 2 (!b) = (shift 2).node (port 1 0 (!b))
      rw [port_slide,add_zero]
    have hd' := hd
    rw [pass,pass,eq_comm] at hd'
    have hh := local_stack (single_profile h0 hd) (ih h1 hd')
    rw [ordinary,depth_succ]
    cases d <;> simpa [toll] using hh

lemma blocks_profile (p : ℕ) (ha : a ∈ J) (h : Traffic A (blocks p 2 a))
    (hd : A.dir (firstEdge p a false) ≠ A.dir (firstEdge p a true)) :
    LocalProfile A (blocks p 2 a) a 0 (depth (2*p+2)) false (p+1) := by
  induction p generalizing a A with
  | zero =>
    rw [blocks,mul_zero,zero_add]
    exact ordinary_profile 1 h ⟨fun he => (hd he).elim,fun he => (Bool.noConfusion he)⟩
  | succ p ih =>
    rw [blocks] at h
    have h0 := h.sub subset_union_left
    have h1 := (shift 4).traffic (h.sub subset_union_right)
    change A.dir (m0 a) ≠ A.dir (m1 a) at hd
    have hprev : ((shift 4).pull A).dir (firstEdge p 1 false) ≠
        ((shift 4).pull A).dir (firstEdge p 1 true) := by
      have hL := h.step _ (Or.inl (inM7 a)) _
        (Or.inr ((shift 4).mem (first_mem p (l := 2) (by decide) 1 false))) (by
          change port 1 4 false = (shift 4).node (firstEdge p 1 false).a
          rw [first_node,port_slide,add_zero])
      have hR := h.step _ (Or.inl (inM6 a)) _
        (Or.inr ((shift 4).mem (first_mem p (l := 2) (by decide) 1 true))) (by
          change port 1 4 true = (shift 4).node (firstEdge p 1 true).a
          rw [first_node,port_slide,add_zero])
      intro he
      apply hd
      exact (double_out h0).1.trans (hL.trans (he.trans (hR.symm.trans (double_out h0).2.symm)))
    have hh := local_stack (double_profile ha h0 hd) (ih j1 h1 hprev)
    rw [blocks,depth_double]
    simpa [toll,Nat.add_comm] using hh

end Stacks

section Trace

/-! The source of the blocks is exactly the prescribed carrier, before
the shear. Grouping two half twists into one block preserves this trace. -/

lemma image_seg (g : Stretch) (p q : Space) :
    g.place '' segment ℝ p q = segment ℝ (g.place p) (g.place q) := by
  rw [seg,seg,image_image]
  simp only [g.affine]

lemma trace_cons (e : Wire) (E : Set Wire) : traceSet (insert e E) = e.trace ∪ traceSet E :=
  biUnion_insert _ _ _

lemma trace_singleton (e : Wire) : traceSet {e} = e.trace := by
  simp [traceSet]

lemma shift_cart (k x y z : ℝ) : (shift k).place (cart x y z) = cart x (k+y) z := by
  simp only [shift,Stretch.place,cart0,cart1,cart2,zero_add,one_mul]

lemma shift_shift (i j : ℝ) (x : Space) :
    (shift i).place ((shift j).place x) = (shift (i+j)).place x := by
  ext k
  fin_cases k
  · change (shift i).place ((shift j).place x) 0 = (shift (i+j)).place x 0
    rw [shift0,shift0,shift0]
  · change (shift i).place ((shift j).place x) 1 = (shift (i+j)).place x 1
    rw [shift1,shift1,shift1,add_assoc]
  · change (shift i).place ((shift j).place x) 2 = (shift (i+j)).place x 2
    rw [shift2,shift2,shift2]

lemma shift_none (x : Space) : (shift 0).place x = x := by
  simp only [shift,Stretch.place,zero_add,one_mul,cart_eta]

lemma trace_double (a : ℝ) : traceSet (doubleBlock a) =
    traceSet (single a) ∪ (shift 2).place '' traceSet (single 1) := by
  norm_num [doubleBlock,single,trace_cons,trace_singleton,Wire.trace,enter,straight,
    diag,m0,m1,m2,m3,m4,m5,m6,m7,l1,r1,l2,r2,l3,r3,port,dot,bit,
    image_union,image_seg,shift_cart,union_assoc]

lemma trace_blocks (p l : ℕ) (a : ℝ) :
    traceSet (blocks p l a) = traceSet (ordinary (2*p+l) a) := by
  induction p generalizing a with
  | zero => simp [blocks]
  | succ p ih =>
    have h : 2*(p+1)+l = 2*p+l+1+1 := by omega
    rw [blocks,h,ordinary,ordinary,trace_union,trace_union,Stretch.trace,ih,trace_double,
      Stretch.trace,trace_union,Stretch.trace,image_union,image_image]
    simp only [shift_shift,union_assoc,show (2:ℝ)+2=4 by norm_num]

def onLevel (i : ℕ) : ℝ := if i = 0 then 0 else 1

def raised (i : ℕ) (S : Set Space) := (shift (2*(i:ℝ))).place '' S

lemma raised_succ (i : ℕ) (S : Set Space) :
    raised i ((shift 2).place '' S) = raised (i+1) S := by
  unfold raised
  rw [image_image]
  simp only [shift_shift,Nat.cast_add,Nat.cast_one,mul_add,mul_one]

lemma raised_zero (S : Set Space) : raised 0 S = S := by
  simp [raised,shift_none]

lemma ordinary_trace (l i : ℕ) (x : Space) :
    x ∈ raised i (traceSet (ordinary l (onLevel i))) ↔
      (∃ k : ℕ, i ≤ k ∧ k < i+l ∧ x ∈ raised k (traceSet (single (onLevel k)))) ∨
      x ∈ raised (i+l) (traceSet closeBlock) := by
  induction l generalizing i with
  | zero =>
    rw [ordinary,Nat.add_zero]
    exact (or_iff_right (by rintro ⟨k,hk,hk',_⟩; omega)).symm
  | succ l ih =>
    rw [ordinary,trace_union,Stretch.trace,show ordinary l 1 = ordinary l (onLevel (i+1)) by simp [onLevel]]
    have hr : ∀ S T, raised i (S ∪ T) = raised i S ∪ raised i T :=
      fun _ _ => image_union _ _ _
    rw [hr,raised_succ,mem_union,ih,show i+1+l = i+l.succ by omega]
    constructor
    · rintro (h|(⟨k,h1,h2,h3⟩|h))
      · exact Or.inl ⟨i,le_rfl,by omega,h⟩
      · exact Or.inl ⟨k,by omega,h2,h3⟩
      exact Or.inr h
    rintro (⟨k,h1,h2,h3⟩|h)
    · rcases h1.eq_or_lt with rfl|hk
      · exact Or.inl h3
      exact Or.inr (Or.inl ⟨k,hk,h2,h3⟩)
    exact Or.inr (Or.inr h)

lemma source_trace (p l : ℕ) (x : Space) :
    x ∈ traceSet (blocks p l 0) ↔
      (∃ k : ℕ, k < 2*p+l ∧ x ∈ raised k (traceSet (single (onLevel k)))) ∨
      x ∈ raised (2*p+l) (traceSet closeBlock) := by
  rw [trace_blocks]
  have h := ordinary_trace (2*p+l) 0 x
  simpa only [raised_zero,onLevel,if_true,Nat.zero_add,Nat.zero_le,true_and] using h

end Trace

section Placement

/-! Place the normalized strip in the coordinates of pretzelCarrier. -/

def polarity (s : Strip) := strandDepth s false

lemma polarity_sign (s : Strip) : Sign (polarity s) := by
  unfold polarity strandDepth
  split
  · exact Or.inl rfl
  exact Or.inr rfl

lemma depth_side (s : Strip) (b : Bool) :
    strandDepth s b = if b then -polarity s else polarity s := by
  cases b
  · rfl
  cases h : leftOver s <;> simp [polarity,strandDepth,h]

def placeStrip (j : ℕ) (s : Strip) : Stretch :=
  ⟨4*j,1, -(1 / depth s.2.natAbs),polarity s,
    neg_ne_zero.mpr (one_div_ne_zero (depth_pos _).ne'),(polarity_sign s).ne⟩

def levelIn (i : ℕ) (s : Strip) (b : Bool) : ℝ :=
  if i = 0 then 0 else strandDepth s (!b)

def inlet (j : ℕ) (s : Strip) (i : ℕ) (b : Bool) :=
  segment ℝ (stripLevel j s (2*i) b (levelIn i s b))
    (stripLevel j s (2*i+1) b (strandDepth s b))

def slash (j : ℕ) (s : Strip) (i : ℕ) (b : Bool) :=
  segment ℝ (stripLevel j s (2*i+1) b (strandDepth s b))
    (stripLevel j s (2*i+2) (!b) (strandDepth s b))

def outlet (j : ℕ) (s : Strip) (b : Bool) :=
  segment ℝ (stripLevel j s (2*s.2.natAbs) b (strandDepth s (!b)))
    (stripLevel j s (2*s.2.natAbs+1) b 0)

variable (j : ℕ) (s : Strip)

lemma level_at (i h : ℕ) (b : Bool) (z : ℝ) :
    (placeStrip j s).place ((shift (2*(i:ℝ))).place (cart (bit b) h z)) =
      stripLevel j s (2*i+h) b (polarity s*z) := by
  rw [shift_cart]
  simp only [placeStrip,Stretch.place,cart0,cart1,cart2,stripLevel,stripHeight,lane,bit,
    depth,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  congr 1
  ring

lemma port_at (i h : ℕ) (a : ℝ) (b : Bool) :
    (placeStrip j s).place ((shift (2*(i:ℝ))).place (port a h b).src) =
      stripLevel j s (2*i+h) b (polarity s*(if b then a else -a)) :=
  level_at j s i h b _

lemma at_entry (i : ℕ) (b : Bool) :
    (placeStrip j s).place ((shift (2*(i:ℝ))).place (port (onLevel i) 0 b).src) =
      stripLevel j s (2*i) b (levelIn i s b) := by
  have hh := port_at j s i 0 (onLevel i) b
  simp only [Nat.cast_zero,Nat.add_zero] at hh
  rw [hh,levelIn,onLevel]
  by_cases hi : i = 0 <;> cases b <;> simp [hi,depth_side]

lemma at_first (i : ℕ) (b : Bool) :
    (placeStrip j s).place ((shift (2*(i:ℝ))).place (port (-1) 1 b).src) =
      stripLevel j s (2*i+1) b (strandDepth s b) := by
  have hh := port_at j s i 1 (-1) b
  rw [Nat.cast_one] at hh
  rw [hh,depth_side]
  cases b <;> simp

lemma at_end (i : ℕ) (b : Bool) :
    (placeStrip j s).place ((shift (2*(i:ℝ))).place (port 1 2 (!b)).src) =
      stripLevel j s (2*i+2) (!b) (strandDepth s b) := by
  have hh := port_at j s i 2 1 (!b)
  rw [Nat.cast_ofNat] at hh
  rw [hh,depth_side]
  cases b <;> simp

lemma entry_image (i : ℕ) (b : Bool) :
    (placeStrip j s).place '' raised i (enter (onLevel i) b).trace = inlet j s i b := by
  unfold raised Wire.trace
  rw [image_seg,image_seg]
  exact congrArg₂ (segment ℝ) (at_entry j s i b) (at_first j s i b)

lemma diag_image (i : ℕ) (b : Bool) :
    (placeStrip j s).place '' raised i (diag b).trace = slash j s i b := by
  unfold raised Wire.trace
  rw [image_seg,image_seg]
  exact congrArg₂ (segment ℝ) (at_first j s i b) (at_end j s i b)

lemma exit_image (b : Bool) :
    (placeStrip j s).place '' raised s.2.natAbs (foot b).trace = outlet j s b := by
  have h1 := port_at j s s.2.natAbs 0 1 b
  have h2 := port_at j s s.2.natAbs 1 0 b
  simp only [Nat.cast_zero,Nat.add_zero] at h1
  simp only [Nat.cast_one] at h2
  unfold raised Wire.trace foot straight outlet
  rw [image_seg,image_seg]
  simp only [h1,h2,depth_side]
  cases b <;> simp

lemma raised_union (i : ℕ) (U V : Set Space) :
    raised i (U ∪ V) = raised i U ∪ raised i V := image_union _ _ _

lemma at_single (i : ℕ) (x : Space) :
    x ∈ (placeStrip j s).place '' raised i (traceSet (single (onLevel i))) ↔
    ∃ b, x ∈ inlet j s i b ∨ x ∈ slash j s i b := by
  simp only [single,trace_cons,trace_singleton,raised_union,image_union,entry_image,diag_image,
    mem_union,Bool.exists_bool]
  tauto

lemma at_exit (x : Space) :
    x ∈ (placeStrip j s).place '' raised s.2.natAbs (traceSet closeBlock) ↔
    ∃ b, x ∈ outlet j s b := by
  simp only [closeBlock,trace_cons,trace_singleton,raised_union,image_union,exit_image,
    mem_union,Bool.exists_bool]

end Placement

section StripTrace

variable (j : ℕ) (s : Strip)

lemma inlet_zero (b : Bool) : inlet j s 0 b = segment ℝ (stripLevel j s 0 b 0)
    (stripLevel j s 1 b (strandDepth s b)) := by simp [inlet,levelIn]

lemma inlet_succ (i : ℕ) (b : Bool) :
    inlet j s (i+1) b = segment ℝ (stripLevel j s (2*i+2) b (strandDepth s (!b)))
    (stripLevel j s (2*i+3) b (strandDepth s b)) := by
  unfold inlet levelIn
  rw [if_neg (Nat.succ_ne_zero i),show 2*(i+1) = 2*i+2 by omega]

lemma strip_iff (hpos : 0 < s.2.natAbs) (x : Space) :
    x ∈ stripCarrier j s ↔
      (∃ k : ℕ, k < s.2.natAbs ∧ ∃ b, x ∈ inlet j s k b ∨ x ∈ slash j s k b) ∨
      (∃ b, x ∈ outlet j s b) := by
  simp only [stripCarrier,mem_union,mem_iUnion]
  constructor
  · rintro (((⟨b,hb⟩|⟨i,b,hb⟩)|⟨i,b,hb⟩)|⟨b,hb⟩)
    · exact Or.inl ⟨0,hpos,b,Or.inl (by rwa [inlet_zero])⟩
    · exact Or.inl ⟨i.val,i.isLt,b,Or.inr hb⟩
    · exact Or.inl ⟨i.val+1,by omega,b,Or.inl (by rwa [inlet_succ])⟩
    · exact Or.inr ⟨b,hb⟩
  rintro (⟨k,hk,b,hb|hb⟩|⟨b,hb⟩)
  · cases k with
    | zero =>
      rw [inlet_zero] at hb
      exact Or.inl (Or.inl (Or.inl ⟨b,hb⟩))
    | succ i =>
      rw [inlet_succ] at hb
      exact Or.inl (Or.inr ⟨⟨i,by omega⟩,b,hb⟩)
  · exact Or.inl (Or.inl (Or.inr ⟨⟨k,hk⟩,b,hb⟩))
  · exact Or.inr ⟨b,hb⟩

lemma strip_trace (p l : ℕ) (hr : 2*p+l = s.2.natAbs) (hl : 0 < l) :
    traceSet ((placeStrip j s).pack (blocks p l 0)) = stripCarrier j s := by
  ext x
  rw [Stretch.trace,strip_iff j s (by omega)]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [source_trace,hr] at hy
    rcases hy with ⟨k,hk,h⟩|h
    · exact Or.inl ⟨k,hk,(at_single j s k _).mp ⟨y,h,rfl⟩⟩
    · exact Or.inr ((at_exit j s _).mp ⟨y,h,rfl⟩)
  rintro (⟨k,hk,h⟩|h)
  · obtain ⟨y,hy,rfl⟩ := (at_single j s k x).mpr h
    exact ⟨y,by rw [source_trace,hr]; exact Or.inl ⟨k,hk,hy⟩,rfl⟩
  obtain ⟨y,hy,rfl⟩ := (at_exit j s x).mpr h
  exact ⟨y,by rw [source_trace,hr]; exact Or.inr hy,rfl⟩

def rim (j : ℕ) (top b : Bool) : Node := dot (lane j b) (bit top) 0

lemma top_port (b : Bool) : (placeStrip j s).node (port 0 0 b) = rim j true b := by
  cases b <;> simp [Stretch.node,Stretch.place,placeStrip,rim,port,dot,cart0,cart1,cart2,lane,bit]

lemma floor_port (b : Bool) :
    (placeStrip j s).node (port 0 (depth s.2.natAbs) b) = rim j false b := by
  have he : 1 + -(1 / depth s.2.natAbs) * depth s.2.natAbs = 0 := by
    rw [neg_mul,div_mul_cancel₀ _ (depth_pos _).ne',add_neg_cancel]
  cases b <;> simp only [Stretch.node,Stretch.place,placeStrip,rim,port,dot,cart0,cart1,
    cart2,he,lane,bit] <;> simp

lemma first_source (p : ℕ) (b : Bool) :
    ((placeStrip j s).wire (firstEdge p 0 b)).a.src = stripLevel j s 0 b 0 ∧
    ((placeStrip j s).wire (firstEdge p 0 b)).b.src =
      stripLevel j s 1 b (strandDepth s b) := by
  change (placeStrip j s).place (firstEdge p 0 b).a.src = _ ∧
    (placeStrip j s).place (firstEdge p 0 b).b.src = _
  rw [first_node,first_far]
  have h0 := at_entry j s 0 b
  have h1 := at_first j s 0 b
  simp only [Nat.cast_zero,mul_zero,shift_none,onLevel,if_true,levelIn,zero_add] at h0 h1
  exact ⟨h0,h1⟩

end StripTrace

section Column

/-! A column for each strip. Use all but the last pair of twists for
the local moves, and leave the parallel strips fixed. -/

def Allowed (σ : ℝ) (s : Strip) : Prop :=
  0 < s.2.natAbs ∧ (s.1 = false → polarity s = σ ∧ ∃ k : ℕ, s.2.natAbs = 2*(k+1))

def pairs (s : Strip) : ℕ := if s.1 then 0 else s.2.natAbs/2-1
def leftCount (s : Strip) : ℕ := if s.1 then s.2.natAbs else 2
def charge (s : Strip) : ℕ := if s.1 then 0 else s.2.natAbs/2
def price (s : Strip) : ℕ := if s.1 then 1 else s.2.natAbs/2
def column (j : ℕ) (s : Strip) :=
  (placeStrip j s).pack (blocks (pairs s) (leftCount s) 0)

def Orients {n : ℕ} (P : PolygonalLink n) (j : ℕ) (s : Strip) :=
  ((pointsDown P j s false ↔ pointsDown P j s true) ↔ s.1 = true)

def edgeColors {C : Type} (A : Ink C) (j : ℕ) (top : Bool) : Bool → C :=
  fun b => A.atN (rim j top b)

variable {σ : ℝ} {s : Strip} {n : ℕ} {P : PolygonalLink n} {C : Type} {A : Ink C}

lemma Allowed.split (h : Allowed σ s) :
    2 * pairs s + leftCount s = s.2.natAbs ∧ 0 < leftCount s := by
  unfold pairs leftCount
  cases he : s.1
  · obtain ⟨k,hk⟩ := (h.2 he).2
    simp only [Bool.false_eq_true,if_false]
    omega
  · simpa using h.1

lemma Allowed.stacked (h : Allowed σ s) :
    Stack 0 (depth s.2.natAbs) (blocks (pairs s) (leftCount s) 0) := by
  have hw := blocks_stack (pairs s) h.split.2 j0
  rwa [h.split.1] at hw

lemma column_piece (j : ℕ) (h : Allowed σ s) : Piece (column j s) :=
  (placeStrip j s).piece h.stacked.piece

lemma column_trace (j : ℕ) (h : Allowed σ s) : traceSet (column j s) = stripCarrier j s :=
  strip_trace j s _ _ h.split.1 h.split.2

lemma column_kin (j : ℕ) (hs : Sign σ) (h : Allowed σ s) :
    ∀ e ∈ column j s, Kinematics σ (placeStrip j s).q e := by
  rintro _ ⟨e,he,rfl⟩
  cases hd : s.1
  · rw [← (h.2 hd).1]
    exact (h.stacked.travel e he).place (g := placeStrip j s) (polarity_sign s)
  simp only [pairs,leftCount,hd,if_true,blocks] at he
  have h0 := (ordinary_stack _ j0 (fun hh => (h.1.ne' hh).elim)).2 e he
  exact (h0.place (g := placeStrip j s) (polarity_sign s)).kin hs _

lemma col_profile_aux {a : ℝ} {l p : ℕ} (hl : 0 < l) (ha : a ∈ J)
    (h : Traffic A (blocks p l a))
    (hd : (A.dir (firstEdge p a false) = A.dir (firstEdge p a true)) ↔ s.1 = true)
    (hp : p = pairs s) (hu : l = leftCount s) (hr : 2*p+l = s.2.natAbs) :
    LocalProfile A (blocks p l a) a 0 (depth s.2.natAbs) s.1 (charge s) := by
  cases he : s.1
  · have hn : A.dir (firstEdge p a false) ≠ A.dir (firstEdge p a true) :=
      fun hh => Bool.noConfusion (he.symm.trans (hd.mp hh))
    simp only [leftCount,he,Bool.false_eq_true,if_false] at hu
    subst l
    have hc : charge s = p+1 := by
      simp only [charge,he,Bool.false_eq_true,if_false]
      omega
    rw [← hr,hc]
    exact blocks_profile p ha h hn
  have hzero : p = 0 := by simp [hp,pairs,he]
  clear hp
  subst p
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  have heq : A.dir (enter a false) = A.dir (enter a true) := hd.mpr he
  rw [← hr,Nat.mul_zero,Nat.zero_add,show charge s = 0 by simp [charge,he]]
  exact ordinary_profile (d := true) k h ⟨fun _ => rfl,fun _ => heq⟩

lemma column_profile {j : ℕ} (h : Allowed σ s) (ho : Orients P j s)
    (hf : Flow P A (column j s)) (ht : Traffic A (column j s)) :
    Profile (A.seen (column j s)) (edgeColors A j true) (edgeColors A j false) s.1 (charge s) := by
  let g := placeStrip j s
  have hdir : ∀ b, pointsDown P j s b ↔ (g.pull A).dir (firstEdge (pairs s) 0 b) = true := by
    intro b
    have hm := g.mem (first_mem (pairs s) h.split.2 0 b)
    have hw := (hf.along _ hm).follows_iff (hf.cord _ hm).1 (hf.cord _ hm).2
    obtain ⟨h0,h1⟩ := first_source j s (pairs s) b
    unfold pointsDown
    rw [← h0,← h1]
    exact hw
  have hd : ((g.pull A).dir (firstEdge (pairs s) 0 false) =
      (g.pull A).dir (firstEdge (pairs s) 0 true)) ↔ s.1 = true := by
    unfold Orients at ho
    rw [hdir,hdir] at ho
    rw [← ho]
    cases (g.pull A).dir (firstEdge (pairs s) 0 false) <;>
      cases (g.pull A).dir (firstEdge (pairs s) 0 true) <;> simp
  have hh := col_profile_aux h.split.2 j0 (g.traffic ht) hd rfl rfl h.split.1
  have h0 : ports (g.pull A) 0 0 = edgeColors A j true := by
    funext b
    exact congrArg A.atN (top_port j s b)
  have h1 : ports (g.pull A) 0 (depth s.2.natAbs) = edgeColors A j false := by
    funext b
    exact congrArg A.atN (floor_port j s b)
  unfold LocalProfile at hh
  rw [h0,h1,← g.seen] at hh
  exact hh

end Column

section Regions

/-! Disjoint strip interiors. The source stays in the two original lanes.
The target has room for the displaced vertex between neighboring strips. -/

def localX (j : ℕ) : Set Space := {p | p 0 ∈ Icc (4*(j:ℝ)) (4*(j:ℝ)+1)}

lemma lane_range (j : ℕ) (b : Bool) :
    lane j b ∈ Icc (4*(j:ℝ)) (4*(j:ℝ)+1) := by
  cases b <;> simp [lane]

lemma between_levels (j : ℕ) (s : Strip) (i k : ℕ) (b c : Bool) (d e : ℝ) :
    segment ℝ (stripLevel j s i b d) (stripLevel j s k c e) ⊆ localX j := by
  rw [seg]
  rintro _ ⟨t,ht,rfl⟩
  exact mix_mem (lane_range j b) (lane_range j c) ht

lemma localX_strip (j : ℕ) (s : Strip) : stripCarrier j s ⊆ localX j := by
  intro x hx
  simp only [stripCarrier,mem_union,mem_iUnion] at hx
  rcases hx with (((⟨b,h⟩|⟨i,b,h⟩)|⟨i,b,h⟩)|⟨b,h⟩) <;>
    exact between_levels j s _ _ _ _ _ _ h

def Within (j : ℕ) (t : ℝ) (p q : Space) : Prop :=
  p 0 ∈ Icc (4*(j:ℝ)) (4*(j:ℝ)+2) ∧ p 1 ∈ J ∧
  (EndPt (p 1) → EndPt t ∧ p = q ∧ p 2 = 0 ∧ p ∈ localX j)

lemma within_place {j : ℕ} {s : Strip} {p q : Space} {t : ℝ}
    (h : Fence 0 (depth s.2.natAbs) 0 0 t p q)
    (hX : (placeStrip j s).place p ∈ localX j ∨ (placeStrip j s).place q ∈ localX j) :
    Within j t ((placeStrip j s).place p) ((placeStrip j s).place q) := by
  let g := placeStrip j s
  let L := depth s.2.natAbs
  have hp : 0 < L := depth_pos _
  have hv : g.place p 1 = 1 - p 1/L := by
    change 1 + -(1/L)*p 1 = _
    rw [neg_mul,one_div,inv_mul_eq_div,sub_eq_add_neg]
  have hle : p 1/L ≤ 1 := (div_le_one hp).mpr h.1.2.1.2
  have hge : 0 ≤ p 1/L := div_nonneg h.1.2.1.1 hp.le
  refine ⟨⟨le_add_of_nonneg_right h.1.1.1,add_le_add_right h.1.1.2 _⟩,?_,?_⟩
  · exact hv.symm ▸ (show 1 - p 1/L ∈ J from ⟨sub_nonneg.mpr hle, sub_le_self _ hge⟩)
  intro hend
  have ha : p 1 = 0 ∨ p 1 = L := by
    change EndPt (g.place p 1) at hend
    rw [hv] at hend
    rcases hend with he|he
    · right
      exact (div_eq_one_iff_eq hp.ne').mp (by linarith)
    left
    exact (div_eq_zero_iff.mp (show p 1 / L = 0 by linarith)).resolve_right hp.ne'
  have hn : Pin 0 p q := ha.elim h.1.2.2.1 h.1.2.2.2
  have hz : p 2 = 0 := hn.2.trans (zero_mul _)
  refine ⟨h.2 ha,congrArg _ hn.1,?_,hX.elim id ?_⟩
  · change polarity s * p 2 = 0
    rw [hz,mul_zero]
  · rw [hn.1]
    exact id

variable {σ : ℝ} {s u : Strip} {i j : ℕ} {e f : Wire} {t : ℝ}

lemma column_loc (h : Allowed σ s) (he : e ∈ column j s) (ht : t ∈ J) :
    Within j t (e.src t) (e.dst t) ∧ Within j t (e.dst t) (e.src t) := by
  have hx : e.src t ∈ localX j := by
    apply localX_strip j s
    rw [← column_trace j h]
    exact traceSet_iff.mpr ⟨e,he,t,ht,rfl⟩
  obtain ⟨w,hw,rfl⟩ := he
  rw [Stretch.src] at hx
  rw [Stretch.src,Stretch.dst]
  have hz := h.stacked.band _ hw t ht
  exact ⟨within_place hz.1 (Or.inl hx),within_place hz.2 (Or.inr hx)⟩

lemma lane_gap (h : i < j) : 4*(i:ℝ)+2 < 4*(j:ℝ) := by
  have hi : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast h
  linarith

lemma Within.separate {a b : ℝ} {p q p' q' : Space}
    (hi : Within i a p p') (hj : Within j b q q') (hne : i ≠ j) : p 0 ≠ q 0 := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact (hi.1.2.trans_lt ((lane_gap h).trans_le hj.1.1)).ne
  exact (hj.1.2.trans_lt ((lane_gap h).trans_le hi.1.1)).ne'

lemma columns_apart (h : Allowed σ s) (g : Allowed σ u) (hne : i ≠ j)
    (he : e ∈ column i s) (hf : f ∈ column j u) : Match e f ∧ yPair e f := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a ha b hb hp
    exact ((column_loc h he ha).2.separate (column_loc g hf hb).2 hne hp.1).elim
  · intro a ha b hb hp
    exact ((column_loc h he ha).1.separate (column_loc g hf hb).1 hne hp.1).elim
  intro a ha b hb hp
  exact ((column_loc h he ha).1.separate (column_loc g hf hb).1 hne hp).elim

end Regions

section Outside

/-! The inter-strip segments and the outer rectangle. The index n here
is the index of the last strip. -/

def farX (n : ℕ) (b : Bool) := if b then lane n true else (0:ℝ)
def farY (h : Bool) := if h then (2:ℝ) else -1
def corner (n : ℕ) (h b : Bool) := dot (farX n b) (farY h) 0
def sideIndex (n : ℕ) (b : Bool) : ℕ := if b then n else 0
def bridge (i : ℕ) (h : Bool) := straight (rim i h true) (rim (i+1) h false)
def lid (n : ℕ) (h : Bool) := straight (corner n h false) (corner n h true)
def side (n : ℕ) (h b : Bool) := straight (corner n h b) (rim (sideIndex n b) h b)
def row (n : ℕ) (h : Bool) : Set Wire :=
  (⋃ i : Fin n, {bridge i.val h}) ∪ {lid n h,side n h false,side n h true}
def shell (n : ℕ) := row n true ∪ row n false

variable {n i j : ℕ} {h b : Bool} {e f : Wire} {t s : ℝ}

lemma mem_row : e ∈ row n h ↔
    (∃ i : Fin n, e = bridge i.val h) ∨ e = lid n h ∨ ∃ b, e = side n h b := by
  simp only [row,mem_union,mem_iUnion,mem_insert_iff,mem_singleton_iff,Bool.exists_bool]

lemma bridge_mem (hi : i < n) (h : Bool) : bridge i h ∈ row n h :=
  mem_row.mpr (Or.inl ⟨⟨i,hi⟩,rfl⟩)

lemma lid_mem (n : ℕ) (h : Bool) : lid n h ∈ row n h := mem_row.mpr (Or.inr (Or.inl rfl))

lemma side_mem (n : ℕ) (h b : Bool) : side n h b ∈ row n h :=
  mem_row.mpr (Or.inr (Or.inr ⟨b,rfl⟩))

lemma row_sub (n : ℕ) (h : Bool) : row n h ⊆ shell n := by
  cases h
  · exact subset_union_right
  exact subset_union_left

lemma side_lane (n : ℕ) (b : Bool) : lane (sideIndex n b) b = farX n b := by
  cases b <;> simp [lane,farX,sideIndex]

lemma far_pos (n : ℕ) : 0 < lane n true := by simp [lane]; positivity

lemma far_ne (h : Bool) : farY h ≠ bit h := by cases h <;> norm_num [farY,bit]

def Flat (e : Wire) : Prop := e.marks = ∅ ∧ e.src = e.dst ∧
  (∀ t, e.dst t 2 = 0) ∧ (e.a.dst 0 ≠ e.b.dst 0 ∨ e.a.dst 1 ≠ e.b.dst 1)

lemma row_flat (he : e ∈ row n h) : Flat e := by
  rcases mem_row.mp he with ⟨i,rfl⟩|rfl|⟨b,rfl⟩
  · refine ⟨rfl,rfl,fun t => ?_,Or.inl ?_⟩
    · simp [Wire.dst,pt_apply,bridge,rim,dot,straight,cart2]
    change lane i.val true ≠ lane (i.val+1) false
    simp [lane]
    linarith
  · refine ⟨rfl,rfl,fun t => ?_,Or.inl (far_pos n).ne⟩
    simp [Wire.dst,pt_apply,lid,corner,dot,straight,cart2]
  · refine ⟨rfl,rfl,fun t => ?_,Or.inr (far_ne h)⟩
    simp [Wire.dst,pt_apply,side,corner,rim,dot,straight,cart2]

lemma Flat.one (h : Flat e) : SelfOk e := by
  refine ⟨?_,?_,h.2.2.2⟩ <;> simp [h.1]

lemma Flat.still (h : Flat e) : Still e := by
  intro r _
  rw [h.2.1,h.2.2.1]
  exact ⟨rfl,by norm_num⟩

def Apart (e f : Wire) : Prop :=
  ∀ s ∈ J, ∀ t ∈ J, projectsTogether (e.dst s) (f.dst t) → EndPt s ∧ EndPt t

lemma Apart.rev (h : Apart e f) : Apart f e :=
  fun s hs t ht hp => (h t ht s hs (rev_proj hp)).symm

lemma Apart.matches (h : Apart e f) (he : Flat e) (hf : Flat f) : Match e f := by
  constructor
  · intro s hs t ht hp
    obtain ⟨h1,h2⟩ := h s hs t ht hp
    exact Or.inr (Or.inl ⟨h1,h2,space_eq hp (by rw [he.2.2.1,hf.2.2.1])⟩)
  intro s _ t _ _
  rw [he.2.1,hf.2.1,sub_self,sub_self]

lemma Flat.piece {E : Set Wire} (h : ∀ e ∈ E, Flat e) (fin : E.Finite)
    (apart : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → Apart e f) : Piece E := by
  refine ⟨fin,fun e he => (h e he).one,?_,?_⟩
  · intro e he f hf
    by_cases hn : e = f
    · subst f
      have hw := h e he
      apply Match.self hw.one
      have ha : e.a.src = e.a.dst := by rw [← e.zero_src,← e.zero_dst,hw.2.1]
      have hb : e.b.src = e.b.dst := by rw [← e.one_src,← e.one_dst,hw.2.1]
      rw [ha,hb]
      exact hw.2.2.2
    exact (apart e he f hf hn).matches (h e he) (h f hf)
  · intro e he t ht
    simp [Wire.hit,(h e he).1] at ht

lemma bridge_x (i : ℕ) (h : Bool) (s : ℝ) :
    (bridge i h).dst s 0 = 4*(i:ℝ)+1+3*s := by
  change (1-s)*lane i true+s*lane (i+1) false = _
  simp [lane]
  ring

lemma bridge_y (i : ℕ) (h : Bool) (s : ℝ) : (bridge i h).dst s 1 = bit h := by
  change (1-s)*bit h+s*bit h = _
  ring

lemma side_x (n : ℕ) (h b : Bool) (s : ℝ) : (side n h b).dst s 0 = farX n b := by
  change (1-s)*farX n b+s*lane (sideIndex n b) b = _
  rw [side_lane]
  ring

lemma side_y (n : ℕ) (h b : Bool) (s : ℝ) :
    (side n h b).dst s 1 = (1-s)*farY h+s*bit h := rfl

lemma lid_x (n : ℕ) (h : Bool) (s : ℝ) : (lid n h).dst s 0 = s * lane n true := by
  change (1-s)*0 + s*lane n true = _
  ring

lemma lid_y (n : ℕ) (h : Bool) (s : ℝ) : (lid n h).dst s 1 = farY h := by
  change (1-s)*farY h+s*farY h = _
  ring

lemma row_y (he : e ∈ row n h) (ht : t ∈ J) :
    if h then 1 ≤ e.dst t 1 else e.dst t 1 ≤ 0 := by
  rcases mem_row.mp he with ⟨i,rfl⟩|rfl|⟨b,rfl⟩
  · rw [bridge_y]; cases h <;> simp [bit]
  · rw [lid_y]; cases h <;> norm_num [farY]
  rw [side_y]
  cases h <;> norm_num [farY,bit] <;> linarith [ht.2]

end Outside

section Separation

variable {n i j : ℕ} {h b : Bool} {e f : Wire} {t s : ℝ}

lemma bridge_bound (h : Bool) (hi : i < j) (hs : s ∈ J) :
    (bridge i h).dst s 0 < lane j true := by
  have h1 : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast hi
  rw [bridge_x]
  simp only [lane,if_true]
  linarith [hs.2]

lemma bridge_low (i : ℕ) (h : Bool) (hs : s ∈ J) :
    lane i true ≤ (bridge i h).dst s 0 := by
  rw [bridge_x]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) hs.1)

lemma gaps (h : Bool) (hne : i ≠ j) : Apart (bridge i h) (bridge j h) := by
  intro s hs t ht hp
  rcases lt_or_gt_of_ne hne with h1|h1
  · exact (((bridge_bound h h1 hs).trans_le (bridge_low j h ht)).ne hp.1).elim
  exact (((bridge_bound h h1 ht).trans_le (bridge_low i h hs)).ne' hp.1).elim

lemma bridge_side (hi : i < n) (h b : Bool) : Apart (bridge i h) (side n h b) := by
  intro s hs t _ hp
  have hw := hp.1
  rw [side_x] at hw
  cases b
  · exact (((far_pos i).trans_le (bridge_low i h hs)).ne' hw).elim
  exact ((bridge_bound h hi hs).ne hw).elim

lemma bridge_lid (n i : ℕ) (h : Bool) : Apart (bridge i h) (lid n h) := by
  intro s _ t _ hp
  have hw := hp.2
  rw [bridge_y,lid_y] at hw
  exact (far_ne h hw.symm).elim

lemma lid_side (n : ℕ) (h b : Bool) : Apart (lid n h) (side n h b) := by
  intro s _ t _ hp
  have hx := hp.1
  have hy := hp.2
  rw [lid_x,side_x] at hx
  rw [lid_y,side_y] at hy
  constructor
  · cases b
    · exact Or.inl ((mul_eq_zero.mp hx).resolve_right (far_pos n).ne')
    · exact Or.inr (mul_right_cancel₀ (far_pos n).ne' (hx.trans (one_mul _).symm))
  · exact Or.inl ((mul_eq_zero.mp (show t * (farY h - bit h) = 0 by linarith)).resolve_right
      (sub_ne_zero.mpr (far_ne h)))

lemma sides (n : ℕ) (h : Bool) {b c : Bool} (hn : side n h b ≠ side n h c) :
    Apart (side n h b) (side n h c) := by
  intro s _ t _ hp
  have hw := hp.1
  rw [side_x,side_x] at hw
  cases b <;> cases c
  · exact (hn rfl).elim
  · exact ((far_pos n).ne hw).elim
  · exact ((far_pos n).ne' hw).elim
  exact (hn rfl).elim

lemma row_piece (n : ℕ) (h : Bool) : Piece (row n h) := by
  refine Flat.piece (fun _ he => row_flat he) ?_ ?_
  · exact (finite_iUnion (fun _ => finite_singleton _)).union (by simp)
  intro e he f hf hn
  rcases mem_row.mp he with ⟨i,rfl⟩|rfl|⟨b,rfl⟩ <;>
    rcases mem_row.mp hf with ⟨j,rfl⟩|rfl|⟨c,rfl⟩
  · exact gaps h (fun he => hn (congrArg (fun x => bridge x h) he))
  · exact bridge_lid _ _ _
  · exact bridge_side i.isLt _ _
  · exact (bridge_lid _ _ _).rev
  · exact (hn rfl).elim
  · exact lid_side _ _ _
  · exact (bridge_side j.isLt _ _).rev
  · exact (lid_side _ _ _).rev
  exact sides _ _ hn

lemma shell_piece (n : ℕ) : Piece (shell n) := by
  apply (row_piece n true).union (row_piece n false)
  intro e he f hf
  refine Apart.matches ?_ (row_flat he) (row_flat hf)
  intro s hs t ht hp
  have h1 : 1 ≤ e.dst s 1 := row_y he hs
  have h2 : f.dst t 1 ≤ 0 := row_y hf ht
  linarith [hp.2]

lemma shell_flat (he : e ∈ shell n) : Flat e :=
  he.elim row_flat row_flat

lemma bridge_touch (hj : (bridge i h).dst t ∈ localX j) (ht : t ∈ J) : EndPt t := by
  have h1 := hj.1
  have h2 := hj.2
  rw [bridge_x] at h1 h2
  rcases lt_or_ge i j with ha|ha
  · have hc : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast ha
    exact Or.inr (by linarith [ht.2])
  · have hc : (j:ℝ) ≤ (i:ℝ) := by exact_mod_cast ha
    exact Or.inl (by linarith [ht.1])

lemma shell_touch (he : e ∈ shell n) (ht : t ∈ J) (hy : e.dst t 1 ∈ J) (j : ℕ) :
    EndPt (e.dst t 1) ∧ (e.dst t ∈ localX j → EndPt t) := by
  obtain ⟨h,hh⟩ : ∃ h, e ∈ row n h := he.elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)
  constructor
  · cases h
    · exact Or.inl (le_antisymm (row_y hh ht) hy.1)
    exact Or.inr (le_antisymm hy.2 (row_y hh ht))
  intro hx
  rcases mem_row.mp hh with ⟨i,rfl⟩|rfl|⟨b,rfl⟩
  · exact bridge_touch hx ht
  · rw [lid_y] at hy
    cases h <;> norm_num [J,farY] at hy
  · rw [side_y] at hy
    right
    cases h <;> norm_num [J,farY,bit] at hy <;> linarith [ht.2]

lemma shell_contact {p q : Space} (hw : Within j s p q) (he : e ∈ shell n)
    (ht : t ∈ J) (hp : projectsTogether p (e.dst t)) :
    EndPt s ∧ EndPt t ∧ p = q ∧ p = e.dst t := by
  have hy : e.dst t 1 ∈ J := hp.2 ▸ hw.2.1
  obtain ⟨ha,hb⟩ := shell_touch he ht hy j
  rw [← hp.2] at ha
  obtain ⟨hs,hq,hz,hx⟩ := hw.2.2 ha
  have heq := space_eq hp (hz.trans ((shell_flat he).2.2.1 t).symm)
  exact ⟨hs,hb (heq ▸ hx),hq,heq⟩

lemma shell_column {σ : ℝ} {u : Strip} (hu : Allowed σ u) (he : e ∈ column j u)
    (hf : f ∈ shell n) : Match e f := by
  have hg := shell_flat hf
  constructor
  · intro s hs t ht hp
    obtain ⟨h1,h2,_,h3⟩ := shell_contact (column_loc hu he hs).2 hf ht hp
    exact Or.inr (Or.inl ⟨h1,h2,h3⟩)
  intro s hs t ht hp
  rw [hg.2.1] at hp
  obtain ⟨_,_,h1,_⟩ := shell_contact (column_loc hu he hs).1 hf ht hp
  rw [h1,hg.2.1,sub_self,sub_self]

lemma flat_y {σ q : ℝ} (he : Kinematics σ q e) (hf : Flat f) : yPair e f := by
  intro s hs t _ _ hp
  rw [he.2 s hs,hp,hf.2.2.1,mul_zero,bump_low zero_le_one,mul_zero,hf.2.1,sub_self]

end Separation

section Assembly

/-! Global assembly of the diagram and the ambient isotopy. -/

def columns (L : List Strip) := ⋃ i : Fin L.length, column i.val (L.get i)
def whole (L : List Strip) := columns L ∪ shell (L.length-1)
def Suitable (σ : ℝ) (L : List Strip) := ∀ i : Fin L.length, Allowed σ (L.get i)

variable {σ : ℝ} {L : List Strip} {e f : Wire}

lemma columns_piece (h : Suitable σ L) : Piece (columns L) := by
  apply Piece.iUnion (fun i => column_piece i.val (h i))
  intro i j hij e he f hf
  exact (columns_apart (h i) (h j) (fun heq => hij (Fin.ext heq)) he hf).1

lemma whole_piece (h : Suitable σ L) : Piece (whole L) := by
  apply (columns_piece h).union (shell_piece _)
  intro e he f hf
  obtain ⟨i,hi⟩ := mem_iUnion.mp he
  exact shell_column (h i) hi hf

lemma columns_y (hs : Sign σ) (h : Suitable σ L) (he : e ∈ columns L) (hf : f ∈ columns L) :
    yPair e f := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp he
  obtain ⟨j,hj⟩ := mem_iUnion.mp hf
  by_cases hne : i = j
  · subst j
    exact (column_kin i.val hs (h i) _ hi).pair (column_kin i.val hs (h i) _ hj)
  exact (columns_apart (h i) (h j) (fun heq => hne (Fin.ext heq)) hi hj).2

lemma whole_kin (hs : Sign σ) (h : Suitable σ L) (he : e ∈ whole L) :
    ∃ q, Kinematics σ q e := by
  rcases he with he|he
  · obtain ⟨i,hi⟩ := mem_iUnion.mp he
    exact ⟨_,column_kin i.val hs (h i) _ hi⟩
  exact ⟨0,(shell_flat he).still.kin hs 0⟩

lemma whole_shear (hs : Sign σ) (h : Suitable σ L) : Shearable σ (whole L) where
  z _ he _ hf := ((whole_piece h).both _ he _ hf).2
  y e he f hf := by
    obtain ⟨q,hq⟩ := whole_kin hs h he
    obtain ⟨r,hr⟩ := whole_kin hs h hf
    rcases hf with hf|hf
    · rcases he with he|he
      · exact columns_y hs h he hf
      intro s hh t ht hx hz
      exact (flat_y hr (shell_flat he) _ ht _ hh hx.symm hz.symm).symm
    exact flat_y hq (shell_flat hf)
  x _ he := (whole_kin hs h he).choose_spec.1

lemma trace_columns (h : Suitable σ L) : traceSet (columns L) =
    ⋃ i : Fin L.length, stripCarrier i.val (L.get i) := by
  rw [columns,trace_iUnion]
  exact iUnion_congr fun i => column_trace i.val (h i)

lemma row_trace (n : ℕ) (top : Bool) :
    traceSet (row n top) =
      (⋃ i : Fin n, (bridge i.val top).trace) ∪ (lid n top).trace ∪
        (⋃ b : Bool, (side n top b).trace) := by
  rw [row,trace_union,trace_iUnion,trace_cons,trace_cons,trace_singleton]
  have hb : (⋃ b : Bool, (side n top b).trace) =
      (side n top false).trace ∪ (side n top true).trace := by
    ext x
    simp only [mem_iUnion,Bool.exists_bool,mem_union]
  simp only [trace_singleton,hb]
  ac_rfl

lemma side_source (n : ℕ) (h b : Bool) :
    (side n h b).trace =
    segment ℝ (corner n h b).src (cart (farX n b) (bit h) 0) := by
  simp only [Wire.trace,side,straight,rim,dot,side_lane]

lemma whole_trace (h : Suitable σ L) : traceSet (whole L) = pretzelCarrier L := by
  rw [whole,trace_union,trace_columns h,shell,trace_union,row_trace,row_trace]
  simp only [side_source,pretzelCarrier,iUnion_union_distrib]
  have ht : (lid (L.length-1) true).trace =
      segment ℝ (outsideTop L.length true) (outsideTop L.length false) :=
    segment_symm _ _ _
  have hb : (lid (L.length-1) false).trace =
      segment ℝ (outsideBottom L.length true) (outsideBottom L.length false) :=
    segment_symm _ _ _
  rw [ht,hb]
  have hv (b : Bool) : (corner (L.length-1) true b).src = outsideTop L.length b := rfl
  have hw (b : Bool) : (corner (L.length-1) false b).src = outsideBottom L.length b := rfl
  simp only [hv,hw,Wire.trace,bridge,straight,rim,dot,farX,bit,if_true,Bool.false_eq_true,if_false]
  ac_rfl

end Assembly

section Boundary

/-! Counting globally. For a parallel strip reserve its right-hand port.
The other strips transport both horizontal colors. One reserved column
is enough to begin the cyclic argument, in any order of the strips. -/

variable {C : Type} {A : Ink C} {L : List Strip} {j n : ℕ} {s : Strip} {U : Finset C}

structure Reserve (A : Ink C) (j : ℕ) (s : Strip) (U : Finset C) : Prop where
  seen : ∀ x ∈ A.seen (column j s), x ∈ U ∨
    Border (edgeColors A j true) (edgeColors A j false) x
  right : s.1 = true → ∀ top, edgeColors A j top true ∈ U
  through : ∀ top, edgeColors A j top false ∈ U → edgeColors A j top true ∈ U

lemma Reserve.mono {V : Finset C} (h : Reserve A j s U) (hu : U ⊆ V)
    (hp : Profile (A.seen (column j s)) (edgeColors A j true) (edgeColors A j false)
      s.1 (charge s)) : Reserve A j s V where
  seen x hx := (h.seen x hx).imp_left (fun hh => hu hh)
  right h1 top := hu (h.right h1 top)
  through top hx := by
    cases hd : s.1
    · cases top
      · rwa [← (hp.horiz hd).2]
      rwa [← (hp.horiz hd).1]
    exact hu (h.right hd top)

lemma reserve_exists (h : Profile (A.seen (column j s)) (edgeColors A j true)
    (edgeColors A j false) s.1 (charge s)) :
    ∃ U : Finset C, U.card ≤ price s ∧ Reserve A j s U := by
  classical
  obtain ⟨V,hv,hseen⟩ := h.cost
  cases hd : s.1
  · refine ⟨V,by simpa [price,charge,hd] using hv,hseen,?_,?_⟩
    · intro he; exact (Bool.noConfusion (hd.symm.trans he))
    intro top hh
    cases top
    · rwa [← (h.horiz hd).2]
    rwa [← (h.horiz hd).1]
  let x := edgeColors A j true true
  have hr : ∀ top, edgeColors A j top true ∈ insert x V := by
    intro top
    cases top
    · rw [← h.vert hd]
      exact Finset.mem_insert_self _ _
    exact Finset.mem_insert_self _ _
  refine ⟨insert x V,?_,?_,fun _ => hr,fun top _ => hr top⟩
  · apply (Finset.card_insert_le _ _).trans
    simp [price,hd]
    simpa [charge,hd] using hv
  · exact fun z hz => (hseen z hz).imp_left (fun hh => Finset.mem_insert_of_mem hh)

lemma bridge_eq (h : Traffic A (shell n)) (top : Bool) (hj : j < n) :
    edgeColors A j top true = edgeColors A (j+1) top false :=
  h.plain (row_sub n top (bridge_mem hj top)) rfl

lemma outside_eq (h : Traffic A (shell n)) (top : Bool) :
    edgeColors A n top true = edgeColors A 0 top false := by
  have hL := h.plain (row_sub n top (side_mem n top false)) rfl
  have hR := h.plain (row_sub n top (side_mem n top true)) rfl
  have hM := h.plain (row_sub n top (lid_mem n top)) rfl
  exact hR.symm.trans (hM.symm.trans hL)

lemma walk {R : ℕ → Prop} (step : ∀ i, i < n → R i → R (i+1)) {k : ℕ}
    (hk : R k) {l : ℕ} (h1 : k ≤ l) (h2 : l ≤ n) : R l := by
  induction l, h1 using Nat.le_induction with
  | base => exact hk
  | succ i _ ih => exact step i h2 (ih (by omega))

lemma all_ports (h : Traffic A (shell (L.length-1)))
    (hr : ∀ i : Fin L.length, Reserve A i.val (L.get i) U)
    (hp : ∃ k : Fin L.length, (L.get k).1 = true) (top : Bool) :
    ∀ i, i < L.length → ∀ b, edgeColors A i top b ∈ U := by
  obtain ⟨k,hk⟩ := hp
  let R := fun i => edgeColors A i top true ∈ U
  have hstep : ∀ i, i < L.length-1 → R i → R (i+1) := by
    intro i hi hh
    apply (hr ⟨i+1,by omega⟩).through top
    exact (bridge_eq h top hi) ▸ hh
  have hlast : R (L.length-1) :=
    walk hstep ((hr k).right hk top) (by omega) le_rfl
  have hstart : edgeColors A 0 top false ∈ U := (outside_eq h top) ▸ hlast
  have first : R 0 := (hr ⟨0,k.pos⟩).through top hstart
  have right : ∀ i, i < L.length → R i := fun i hi =>
    walk hstep first (Nat.zero_le _) (by omega)
  intro i hi b
  cases b
  · cases i with
    | zero => exact hstart
    | succ j =>
      rw [← bridge_eq h top (j := j) (by omega)]
      exact right j (by omega)
  exact right i hi

lemma row_seen (h : Traffic A (shell (L.length-1)))
    (hb : ∀ i, i < L.length → ∀ top b, edgeColors A i top b ∈ U)
    (hl : 0 < L.length) (top : Bool) :
    A.seen (row (L.length-1) top) ⊆ (↑U : Set C) := by
  apply seen_of_shows
  intro e he
  have hw := row_sub _ top he
  apply h.clear hw (row_flat he).1
  have side_left : A.atN (corner (L.length-1) top false) ∈ U := by
    have hh : A.atN (corner (L.length-1) top false) = edgeColors A 0 top false :=
      h.plain (row_sub _ top (side_mem _ top false)) rfl
    rw [hh]; exact hb 0 hl top false
  rcases mem_row.mp he with ⟨i,rfl⟩|rfl|⟨b,rfl⟩
  · exact hb i.val (by omega) top true
  · exact side_left
  · cases b
    · exact side_left
    have hh : A.atN (corner (L.length-1) top true) = edgeColors A (L.length-1) top true :=
      h.plain hw rfl
    exact (hh.symm ▸ hb (L.length-1) (by omega) top true : A.atN (corner (L.length-1) top true) ∈ U)

end Boundary

section Count

variable {C : Type} {A : Ink C} {L : List Strip} {σ : ℝ} {n : ℕ}
  {P : PolygonalLink n}

lemma whole_seen {U : Finset C} (h : Traffic A (shell (L.length-1)))
    (hr : ∀ i : Fin L.length, Reserve A i.val (L.get i) U)
    (hp : ∃ k : Fin L.length, (L.get k).1 = true) :
    A.seen (whole L) ⊆ (↑U : Set C) := by
  have hb : ∀ i, i < L.length → ∀ top b, edgeColors A i top b ∈ U :=
    fun i hi top => all_ports h hr hp top i hi
  have hl : 0 < L.length := hp.choose.pos
  rw [whole,seen_union,columns,seen_iUnion,shell,seen_union]
  rintro x (hh|ht|hb')
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hh
    rcases (hr i).seen x hi with hx|⟨b,rfl⟩|⟨b,rfl⟩
    · exact hx
    · exact hb i i.isLt true b
    exact hb i i.isLt false b
  · exact row_seen h hb hl true ht
  exact row_seen h hb hl false hb'

lemma count_profiles [Finite C] (h : Traffic A (whole L))
    (hp : ∃ k : Fin L.length, (L.get k).1 = true)
    (profiles : ∀ i : Fin L.length, Profile (A.seen (column i.val (L.get i)))
      (edgeColors A i.val true) (edgeColors A i.val false) (L.get i).1 (charge (L.get i)))
    (hall : A.seen (whole L) = univ) : Nat.card C ≤ (L.map price).sum := by
  classical
  let _ := Fintype.ofFinite C
  choose T hsize hres using fun i => reserve_exists (profiles i)
  let U := Finset.univ.biUnion T
  have hr : ∀ i : Fin L.length, Reserve A i.val (L.get i) U := by
    intro i
    apply (hres i).mono _ (profiles i)
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩
  have hh := whole_seen (h.sub subset_union_right) hr hp
  rw [hall] at hh
  calc
    Nat.card C = (Finset.univ : Finset C).card := by rw [Nat.card_eq_fintype_card,Finset.card_univ]
    _ ≤ U.card := Finset.card_le_card (fun x _ => hh (mem_univ x))
    _ ≤ ∑ i, (T i).card := Finset.card_biUnion_le
    _ ≤ ∑ i : Fin L.length, price (L.get i) := Finset.sum_le_sum (fun i _ => hsize i)
    _ = (L.map price).sum := Fin.sum_univ_fun_getElem L price

lemma bound_for_order (emb : P.embedded) (cover : P.carrier = pretzelCarrier L)
    (orient : ∀ i : Fin L.length, Orients P i.val (L.get i))
    (hs : Sign σ) (h : Suitable σ L) (hp : ∃ k : Fin L.length, (L.get k).1 = true) :
    braidIndex P ≤ (L.map price).sum := by
  have draw := (whole_piece h).draw
  obtain ⟨G,mv,lift⟩ := make_motion draw.fin (whole_shear hs h)
  rw [← whole_trace h] at cover
  apply estimate emb cover draw mv lift
  intro D _ B flow hall
  have ht := flow.traffic emb cover draw lift
  apply count_profiles ht hp _ hall
  intro i
  have sub : column i.val (L.get i) ⊆ whole L :=
    fun _ he => Or.inl (mem_iUnion.mpr ⟨i,he⟩)
  exact column_profile (h i) (orient i) (flow.sub sub) (ht.sub sub)

end Count

section Family

/-! Application to the larger family and its mirror. -/

def signed (rev : Bool) (z : ℤ) := if rev then -z else z
def handed (rev : Bool) : ℝ := if rev then -1 else 1
def evenSpec (rev : Bool) (k : ℕ) : Strip := (false,signed rev (2*(k:ℤ)))

def family (rev : Bool) (m : ℕ) (a : List ℕ) : List Strip :=
  (true,signed rev m) :: (true,signed rev (-(m+1))) :: a.map (evenSpec rev)

lemma abs_signed (rev : Bool) (z : ℤ) : (signed rev z).natAbs = z.natAbs := by
  cases rev <;> simp [signed]

lemma abs_even (rev : Bool) (k : ℕ) : (evenSpec rev k).2.natAbs = 2*k := by
  simp [evenSpec,abs_signed,Int.natAbs_mul]

lemma price_even (rev : Bool) (k : ℕ) : price (evenSpec rev k) = k := by
  rw [price,abs_even]
  change (if false then 1 else 2*k/2) = k
  simp

lemma price_family (rev : Bool) (m : ℕ) (a : List ℕ) :
    ((family rev m a).map price).sum = 2 + a.sum := by
  have hh : (a.map (evenSpec rev)).map price = a := by
    rw [List.map_map,show price ∘ evenSpec rev = id from funext (price_even rev),List.map_id]
  rw [family,List.map_cons,List.map_cons,hh,List.sum_cons,List.sum_cons]
  change 1+(1+a.sum) = _
  omega

lemma even_allowed (rev : Bool) {k : ℕ} (hk : 1 < k) :
    Allowed (handed rev) (evenSpec rev k) := by
  rw [Allowed,abs_even]
  refine ⟨by omega,fun _ => ⟨?_,k-1,by omega⟩⟩
  have hp : (0:ℤ) < 2*(k:ℤ) := by omega
  cases rev <;> simp [evenSpec,signed,handed,polarity,strandDepth,leftOver,hp]

lemma family_allowed (rev : Bool) {m : ℕ} {a : List ℕ}
    (hm : 1 < m) (ha : ∀ k ∈ a, 1 < k) :
    ∀ s ∈ family rev m a, Allowed (handed rev) s := by
  intro s hs
  simp only [family,List.mem_cons,List.mem_map] at hs
  rcases hs with rfl|rfl|⟨k,hk,rfl⟩
  · simp [Allowed,abs_signed]
    omega
  · simp [Allowed,abs_signed]
    omega
  · exact even_allowed rev (ha k hk)

lemma even_map (a : List ℕ) : positiveEvenStrips a = a.map (evenSpec false) := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    change evenSpec false x :: positiveEvenStrips xs = evenSpec false x :: xs.map (evenSpec false)
    rw [ih]

lemma original (m : ℕ) (a : List ℕ) :
    largerFamily m a = family false m a := by
  rw [largerFamily,even_map]
  rfl

lemma mirrored (m : ℕ) (a : List ℕ) :
    mirrorStrips (largerFamily m a) = family true m a := by
  simp only [mirrorStrips,largerFamily,even_map,List.cons_append,List.nil_append,
    List.map_cons,List.map_map]
  rfl

/- Both signs use the same construction in their respective coordinates.
No identification of a link with its mirror is needed. -/
lemma family_bound (rev : Bool) {m : ℕ} {a : List ℕ} (hm : 1 < m)
    (ha : ∀ k ∈ a, 1 < k) {v c : ℕ} {D : Diagram v c}
    (h : IsPretzelDiagram D (family rev m a)) : braidIndex D.link ≤ 2 + a.sum := by
  obtain ⟨L,hperm,_,hcover,_,horient,_⟩ := h
  have hs : Sign (handed rev) := by cases rev <;> simp [Sign,handed]
  have hL : Suitable (handed rev) L := fun i =>
    family_allowed rev hm ha _ (hperm.mem_iff.mp (L.get_mem i))
  have hp : ∃ k : Fin L.length, (L.get k).1 = true := by
    have hmem : (true,signed rev m) ∈ L := hperm.mem_iff.mpr (List.mem_cons_self ..)
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hmem
    exact ⟨i,congrArg Prod.fst hi⟩
  have hbound := bound_for_order D.embedded hcover horient hs hL hp
  rwa [(hperm.map price).sum_eq,price_family] at hbound

end Family

end Pretzel

end

open Set Function Topology OMA.S_arxiv_2407_00238 Pretzel

noncomputable section

namespace H3Work

/-! ### Part 1: Integer-scaled wire gadgets and decidable soundness checker -/

structure IntWire where
  ax : ℤ
  ay : ℤ
  az : ℤ
  bx : ℤ
  by_ : ℤ
  bz : ℤ
  cx : ℤ
  cy : ℤ
  cz : ℤ
  dx : ℤ
  dy : ℤ
  dz : ℤ
  mark : Option (ℤ × ℤ × ℤ × ℤ)
  deriving DecidableEq

def sc (n : ℤ) : ℝ := (n : ℝ) / 60

def mkPt (x y z : ℤ) : Space := cart (sc x) (sc y) (sc z)

def IntWire.toWire (w : IntWire) : Wire where
  a := ⟨mkPt w.ax w.ay w.az, mkPt w.cx w.cy w.cz⟩
  b := ⟨mkPt w.bx w.by_ w.bz, mkPt w.dx w.dy w.dz⟩
  marks := match w.mark with
    | none => ∅
    | some (sn, sd, zn, zd) => {((sn : ℝ) / (sd : ℝ), (zn : ℝ) / (zd : ℝ))}

lemma sc_mix (a b : ℤ) (t : ℝ) :
    (1 - t) * sc a + t * sc b = ((1 - t) * (a : ℝ) + t * (b : ℝ)) / 60 := by
  simp only [sc]; ring

lemma iw_src0 (w : IntWire) (t : ℝ) :
    w.toWire.src t 0 = ((1 - t) * (w.ax : ℝ) + t * (w.bx : ℝ)) / 60 := by
  change (1 - t) * sc w.ax + t * sc w.bx = _; exact sc_mix _ _ _

lemma iw_src1 (w : IntWire) (t : ℝ) :
    w.toWire.src t 1 = ((1 - t) * (w.ay : ℝ) + t * (w.by_ : ℝ)) / 60 := by
  change (1 - t) * sc w.ay + t * sc w.by_ = _; exact sc_mix _ _ _

lemma iw_src2 (w : IntWire) (t : ℝ) :
    w.toWire.src t 2 = ((1 - t) * (w.az : ℝ) + t * (w.bz : ℝ)) / 60 := by
  change (1 - t) * sc w.az + t * sc w.bz = _; exact sc_mix _ _ _

lemma iw_dst0 (w : IntWire) (t : ℝ) :
    w.toWire.dst t 0 = ((1 - t) * (w.cx : ℝ) + t * (w.dx : ℝ)) / 60 := by
  change (1 - t) * sc w.cx + t * sc w.dx = _; exact sc_mix _ _ _

lemma iw_dst1 (w : IntWire) (t : ℝ) :
    w.toWire.dst t 1 = ((1 - t) * (w.cy : ℝ) + t * (w.dy : ℝ)) / 60 := by
  change (1 - t) * sc w.cy + t * sc w.dy = _; exact sc_mix _ _ _

lemma iw_dst2 (w : IntWire) (t : ℝ) :
    w.toWire.dst t 2 = ((1 - t) * (w.cz : ℝ) + t * (w.dz : ℝ)) / 60 := by
  change (1 - t) * sc w.cz + t * sc w.dz = _; exact sc_mix _ _ _

lemma iw_vec0 (w : IntWire) : w.toWire.vec 0 = ((w.dx - w.cx : ℤ) : ℝ) / 60 := by
  change sc w.dx - sc w.cx = _; simp only [sc, Int.cast_sub]; ring

lemma iw_vec1 (w : IntWire) : w.toWire.vec 1 = ((w.dy - w.cy : ℤ) : ℝ) / 60 := by
  change sc w.dy - sc w.cy = _; simp only [sc, Int.cast_sub]; ring

lemma iw_planarDet (w1 w2 : IntWire) :
    planarDet w1.toWire.vec w2.toWire.vec =
      (((w1.dx - w1.cx) * (w2.dy - w2.cy) - (w1.dy - w1.cy) * (w2.dx - w2.cx) : ℤ) : ℝ) / 3600 := by
  unfold planarDet
  rw [iw_vec0, iw_vec1, iw_vec0, iw_vec1]
  push_cast
  ring

/-! #### 1.1 SelfOk and xOk checkers -/

def checkSelfOk (w : IntWire) : Bool :=
  (w.cx != w.dx || w.cy != w.dy) &&
  match w.mark with
  | none => true
  | some (sn, sd, _, zd) => decide (0 < sd) && decide (0 < sn) && decide (sn < sd) && decide (0 < zd)

lemma checkSelfOk_sound {w : IntWire} (h : checkSelfOk w = true) : SelfOk w.toWire := by
  unfold checkSelfOk at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at h
  obtain ⟨hne, hmk⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro s z hmem
    cases hm : w.mark with
    | none => simp [IntWire.toWire, hm] at hmem
    | some p =>
      rcases p with ⟨sn, sd, zn, zd⟩
      simp only [hm, Bool.and_eq_true, decide_eq_true_eq] at hmk
      simp only [IntWire.toWire, hm, mem_singleton_iff, Prod.mk.injEq] at hmem
      rw [hmem.1]
      have hsd : (0 : ℝ) < (sd : ℝ) := by exact_mod_cast hmk.1.1.1
      exact ⟨div_pos (by exact_mod_cast hmk.1.1.2) hsd,
        (div_lt_one hsd).mpr (by exact_mod_cast hmk.1.2)⟩
  · intro s z z' h1 h2
    cases hm : w.mark with
    | none => simp [IntWire.toWire, hm] at h1
    | some p =>
      rcases p with ⟨sn, sd, zn, zd⟩
      simp only [IntWire.toWire, hm, mem_singleton_iff, Prod.mk.injEq] at h1 h2
      rw [h1.2, h2.2]
  · rcases hne with hne | hne
    · left; change sc w.cx ≠ sc w.dx
      intro he; apply hne
      have : (w.cx : ℝ) = (w.dx : ℝ) := by unfold sc at he; linarith
      exact_mod_cast this
    · right; change sc w.cy ≠ sc w.dy
      intro he; apply hne
      have : (w.cy : ℝ) = (w.dy : ℝ) := by unfold sc at he; linarith
      exact_mod_cast this

def checkXOk (w : IntWire) : Bool :=
  (decide (w.cz ≤ 60) && decide (w.dz ≤ 60) && decide (w.cx = w.ax) && decide (w.dx = w.bx)) ||
  (decide (60 ≤ w.cz) && decide (60 ≤ w.dz) &&
    decide (5 * (w.cx - w.ax) = 6 * (w.cz - 60)) &&
    decide (5 * (w.dx - w.bx) = 6 * (w.dz - 60)))

lemma checkXOk_sound {w : IntWire} (h : checkXOk w = true) : xOk 1 w.toWire := by
  intro t ht
  rw [one_mul, iw_dst0, iw_src0, iw_dst2]
  unfold checkXOk at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hcz, hdz⟩, hca⟩, hdb⟩ | ⟨⟨⟨hcz, hdz⟩, hca⟩, hdb⟩
  · have hz1 : ((1 - t) * (w.cz : ℝ) + t * (w.dz : ℝ)) / 60 ≤ 1 := by
      have h1 : (w.cz : ℝ) ≤ 60 := by exact_mod_cast hcz
      have h2 : (w.dz : ℝ) ≤ 60 := by exact_mod_cast hdz
      nlinarith [ht.1, ht.2]
    have hb : bump (((1 - t) * (w.cz : ℝ) + t * (w.dz : ℝ)) / 60) = 0 := by
      unfold bump; exact max_eq_left (by linarith)
    rw [hb, mul_zero, add_zero, hca, hdb]
  · have hz1 : 1 ≤ ((1 - t) * (w.cz : ℝ) + t * (w.dz : ℝ)) / 60 := by
      have h1 : (60 : ℝ) ≤ (w.cz : ℝ) := by exact_mod_cast hcz
      have h2 : (60 : ℝ) ≤ (w.dz : ℝ) := by exact_mod_cast hdz
      nlinarith [ht.1, ht.2]
    have hb : bump (((1 - t) * (w.cz : ℝ) + t * (w.dz : ℝ)) / 60) =
        ((1 - t) * (w.cz : ℝ) + t * (w.dz : ℝ)) / 60 - 1 := by
      unfold bump; exact max_eq_right (by linarith)
    rw [hb]
    have h1 : 5 * ((w.cx : ℝ) - (w.ax : ℝ)) = 6 * ((w.cz : ℝ) - 60) := by exact_mod_cast hca
    have h2 : 5 * ((w.dx : ℝ) - (w.bx : ℝ)) = 6 * ((w.dz : ℝ) - 60) := by exact_mod_cast hdb
    linear_combination ((1 - t) * h1 + t * h2) / 300

/-! #### 1.2 Shared 2D segment-intersection helpers -/

private lemma lin_2d_cramer {p1x p1y p2x p2y q1x q1y q2x q2y s t : ℝ}
    (hx : (1 - s) * p1x + s * p2x = (1 - t) * q1x + t * q2x)
    (hy : (1 - s) * p1y + s * p2y = (1 - t) * q1y + t * q2y) :
    s * ((p2x - p1x) * (q2y - q1y) - (p2y - p1y) * (q2x - q1x)) =
      (q1x - p1x) * (q2y - q1y) - (q1y - p1y) * (q2x - q1x) ∧
    t * ((p2x - p1x) * (q2y - q1y) - (p2y - p1y) * (q2x - q1x)) =
      (q1x - p1x) * (p2y - p1y) - (q1y - p1y) * (p2x - p1x) := by
  constructor
  · linear_combination (q2y - q1y) * hx - (q2x - q1x) * hy
  · linear_combination (p2y - p1y) * hx - (p2x - p1x) * hy

def bboxDisjoint (p1x p1y p2x p2y q1x q1y q2x q2y : ℤ) : Bool :=
  decide (max p1x p2x < min q1x q2x) || decide (max q1x q2x < min p1x p2x) ||
  decide (max p1y p2y < min q1y q2y) || decide (max q1y q2y < min p1y p2y)

private lemma mix_int_bounds (a b : ℤ) {s : ℝ} (hs : s ∈ J) :
    ((min a b : ℤ) : ℝ) ≤ (1 - s) * (a : ℝ) + s * (b : ℝ) ∧
    (1 - s) * (a : ℝ) + s * (b : ℝ) ≤ ((max a b : ℤ) : ℝ) := by
  have ha1 : ((min a b : ℤ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast min_le_left a b
  have hb1 : ((min a b : ℤ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast min_le_right a b
  have ha2 : (a : ℝ) ≤ ((max a b : ℤ) : ℝ) := by exact_mod_cast le_max_left a b
  have hb2 : (b : ℝ) ≤ ((max a b : ℤ) : ℝ) := by exact_mod_cast le_max_right a b
  exact mix_mem ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ hs

private lemma bboxDisjoint_false {p1x p1y p2x p2y q1x q1y q2x q2y : ℤ}
    (hc : bboxDisjoint p1x p1y p2x p2y q1x q1y q2x q2y = true)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J)
    (hx : (1 - s) * (p1x : ℝ) + s * (p2x : ℝ) = (1 - t) * (q1x : ℝ) + t * (q2x : ℝ))
    (hy : (1 - s) * (p1y : ℝ) + s * (p2y : ℝ) = (1 - t) * (q1y : ℝ) + t * (q2y : ℝ)) : False := by
  unfold bboxDisjoint at hc
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
  have hpx := mix_int_bounds p1x p2x hs
  have hqx := mix_int_bounds q1x q2x ht
  have hpy := mix_int_bounds p1y p2y hs
  have hqy := mix_int_bounds q1y q2y ht
  rcases hc with ((h | h) | h) | h
  · have : ((max p1x p2x : ℤ) : ℝ) < ((min q1x q2x : ℤ) : ℝ) := by exact_mod_cast h
    linarith
  · have : ((max q1x q2x : ℤ) : ℝ) < ((min p1x p2x : ℤ) : ℝ) := by exact_mod_cast h
    linarith
  · have : ((max p1y p2y : ℤ) : ℝ) < ((min q1y q2y : ℤ) : ℝ) := by exact_mod_cast h
    linarith
  · have : ((max q1y q2y : ℤ) : ℝ) < ((min p1y p2y : ℤ) : ℝ) := by exact_mod_cast h
    linarith

private lemma dot_pos_sq_pos {ux uy vx vy : ℤ} (hdot : ux * vx + uy * vy ≠ 0) :
    (0 : ℝ) < ((ux : ℝ) ^ 2 + (uy : ℝ) ^ 2) := by
  have hne : ux ≠ 0 ∨ uy ≠ 0 := by
    by_contra h
    have ⟨h1, h2⟩ : ux = 0 ∧ uy = 0 := not_or.mp h |> fun p => ⟨not_not.mp p.1, not_not.mp p.2⟩
    rw [h1, h2] at hdot
    omega
  rcases hne with h | h
  · have : (ux : ℝ) ≠ 0 := by exact_mod_cast h
    nlinarith [sq_pos_of_ne_zero this, sq_nonneg (uy : ℝ)]
  · have : (uy : ℝ) ≠ 0 := by exact_mod_cast h
    nlinarith [sq_pos_of_ne_zero this, sq_nonneg (ux : ℝ)]

private lemma touch_p2q1 {p1x p1y p2x p2y q1x q1y q2x q2y : ℤ} {s t : ℝ}
    (hs : s ∈ J) (ht : t ∈ J)
    (hx : (1 - s) * (p1x : ℝ) + s * p2x = (1 - t) * q1x + t * q2x)
    (hy : (1 - s) * (p1y : ℝ) + s * p2y = (1 - t) * q1y + t * q2y)
    (h1 : p2x = q1x) (h2 : p2y = q1y)
    (hdot : 0 < (p2x - p1x) * (q2x - q1x) + (p2y - p1y) * (q2y - q1y)) :
    s = 1 ∧ t = 0 := by
  have hdotR : (0 : ℝ) < ((p2x - p1x : ℝ) * (q2x - q1x) + (p2y - p1y) * (q2y - q1y)) := by
    have : (0 : ℝ) < ((p2x - p1x) * (q2x - q1x) + (p2y - p1y) * (q2y - q1y) : ℤ) := by exact_mod_cast hdot
    push_cast at this; exact this
  have h1R : (p2x : ℝ) = q1x := by exact_mod_cast h1
  have h2R : (p2y : ℝ) = q1y := by exact_mod_cast h2
  have hpos : (0 : ℝ) < (p2x - p1x : ℝ) ^ 2 + (p2y - p1y : ℝ) ^ 2 := by
    have := dot_pos_sq_pos (ne_of_gt hdot); push_cast at this; exact this
  have hsum : (1 - s) * ((p2x - p1x : ℝ) ^ 2 + (p2y - p1y : ℝ) ^ 2) +
      t * ((p2x - p1x : ℝ) * (q2x - q1x) + (p2y - p1y : ℝ) * (q2y - q1y)) = 0 := by
    linear_combination -(p2x - p1x : ℝ) * (hx - h1R) - (p2y - p1y : ℝ) * (hy - h2R)
  exact ⟨by nlinarith [hs.2, ht.1], by nlinarith [hs.2, ht.1]⟩

private lemma touch_p1q2 {p1x p1y p2x p2y q1x q1y q2x q2y : ℤ} {s t : ℝ}
    (hs : s ∈ J) (ht : t ∈ J)
    (hx : (1 - s) * (p1x : ℝ) + s * p2x = (1 - t) * q1x + t * q2x)
    (hy : (1 - s) * (p1y : ℝ) + s * p2y = (1 - t) * q1y + t * q2y)
    (h1 : p1x = q2x) (h2 : p1y = q2y)
    (hdot : 0 < (p2x - p1x) * (q2x - q1x) + (p2y - p1y) * (q2y - q1y)) :
    s = 0 ∧ t = 1 := by
  have hdotR : (0 : ℝ) < ((p2x - p1x : ℝ) * (q2x - q1x) + (p2y - p1y) * (q2y - q1y)) := by
    have : (0 : ℝ) < ((p2x - p1x) * (q2x - q1x) + (p2y - p1y) * (q2y - q1y) : ℤ) := by exact_mod_cast hdot
    push_cast at this; exact this
  have h1R : (p1x : ℝ) = q2x := by exact_mod_cast h1
  have h2R : (p1y : ℝ) = q2y := by exact_mod_cast h2
  have hpos : (0 : ℝ) < (p2x - p1x : ℝ) ^ 2 + (p2y - p1y : ℝ) ^ 2 := by
    have := dot_pos_sq_pos (ne_of_gt hdot); push_cast at this; exact this
  have hsum : s * ((p2x - p1x : ℝ) ^ 2 + (p2y - p1y : ℝ) ^ 2) +
      (1 - t) * ((p2x - p1x : ℝ) * (q2x - q1x) + (p2y - p1y : ℝ) * (q2y - q1y)) = 0 := by
    linear_combination (p2x - p1x : ℝ) * (hx - h1R) + (p2y - p1y : ℝ) * (hy - h2R)
  exact ⟨by nlinarith [hs.1, ht.2], by nlinarith [hs.1, ht.2]⟩

private lemma touch_p1q1 {p1x p1y p2x p2y q1x q1y q2x q2y : ℤ} {s t : ℝ}
    (hs : s ∈ J) (ht : t ∈ J)
    (hx : (1 - s) * (p1x : ℝ) + s * p2x = (1 - t) * q1x + t * q2x)
    (hy : (1 - s) * (p1y : ℝ) + s * p2y = (1 - t) * q1y + t * q2y)
    (h1 : p1x = q1x) (h2 : p1y = q1y)
    (hdot : (p2x - p1x) * (q2x - q1x) + (p2y - p1y) * (q2y - q1y) < 0) :
    s = 0 ∧ t = 0 := by
  have hdotR : ((p2x - p1x : ℝ) * (q2x - q1x) + (p2y - p1y) * (q2y - q1y)) < 0 := by
    have : (((p2x - p1x) * (q2x - q1x) + (p2y - p1y) * (q2y - q1y) : ℤ) : ℝ) < 0 := by exact_mod_cast hdot
    push_cast at this; exact this
  have h1R : (p1x : ℝ) = q1x := by exact_mod_cast h1
  have h2R : (p1y : ℝ) = q1y := by exact_mod_cast h2
  have hpos : (0 : ℝ) < (p2x - p1x : ℝ) ^ 2 + (p2y - p1y : ℝ) ^ 2 := by
    have := dot_pos_sq_pos (ne_of_lt hdot); push_cast at this; exact this
  have hsum : s * ((p2x - p1x : ℝ) ^ 2 + (p2y - p1y : ℝ) ^ 2) +
      t * (-((p2x - p1x : ℝ) * (q2x - q1x) + (p2y - p1y : ℝ) * (q2y - q1y))) = 0 := by
    linear_combination (p2x - p1x : ℝ) * (hx - h1R) + (p2y - p1y : ℝ) * (hy - h2R)
  exact ⟨by nlinarith [hs.1, ht.1], by nlinarith [hs.1, ht.1]⟩

private lemma touch_p2q2 {p1x p1y p2x p2y q1x q1y q2x q2y : ℤ} {s t : ℝ}
    (hs : s ∈ J) (ht : t ∈ J)
    (hx : (1 - s) * (p1x : ℝ) + s * p2x = (1 - t) * q1x + t * q2x)
    (hy : (1 - s) * (p1y : ℝ) + s * p2y = (1 - t) * q1y + t * q2y)
    (h1 : p2x = q2x) (h2 : p2y = q2y)
    (hdot : (p2x - p1x) * (q2x - q1x) + (p2y - p1y) * (q2y - q1y) < 0) :
    s = 1 ∧ t = 1 := by
  have hdotR : ((p2x - p1x : ℝ) * (q2x - q1x) + (p2y - p1y) * (q2y - q1y)) < 0 := by
    have : (((p2x - p1x) * (q2x - q1x) + (p2y - p1y) * (q2y - q1y) : ℤ) : ℝ) < 0 := by exact_mod_cast hdot
    push_cast at this; exact this
  have h1R : (p2x : ℝ) = q2x := by exact_mod_cast h1
  have h2R : (p2y : ℝ) = q2y := by exact_mod_cast h2
  have hpos : (0 : ℝ) < (p2x - p1x : ℝ) ^ 2 + (p2y - p1y : ℝ) ^ 2 := by
    have := dot_pos_sq_pos (ne_of_lt hdot); push_cast at this; exact this
  have hsum : (1 - s) * ((p2x - p1x : ℝ) ^ 2 + (p2y - p1y : ℝ) ^ 2) +
      (1 - t) * (-((p2x - p1x : ℝ) * (q2x - q1x) + (p2y - p1y : ℝ) * (q2y - q1y))) = 0 := by
    linear_combination -(p2x - p1x : ℝ) * (hx - h1R) - (p2y - p1y : ℝ) * (hy - h2R)
  exact ⟨by nlinarith [hs.2, ht.2], by nlinarith [hs.2, ht.2]⟩

private lemma det_scaled {p1x p1y p2x p2y q1x q1y q2x q2y : ℤ} {s t : ℝ}
    (hx : (1 - s) * (p1x : ℝ) + s * p2x = (1 - t) * q1x + t * q2x)
    (hy : (1 - s) * (p1y : ℝ) + s * p2y = (1 - t) * q1y + t * q2y)
    (hdet : (p2x - p1x) * (q2y - q1y) - (p2y - p1y) * (q2x - q1x) ≠ 0) :
    let det := (p2x - p1x) * (q2y - q1y) - (p2y - p1y) * (q2x - q1x)
    let sNum := (q1x - p1x) * (q2y - q1y) - (q1y - p1y) * (q2x - q1x)
    let tNum := (q1x - p1x) * (p2y - p1y) - (q1y - p1y) * (p2x - p1x)
    let D := if 0 < det then det else -det
    let S := if 0 < det then sNum else -sNum
    let T := if 0 < det then tNum else -tNum
    (0 : ℝ) < (D : ℝ) ∧ s * (D : ℝ) = (S : ℝ) ∧ t * (D : ℝ) = (T : ℝ) := by
  dsimp only
  obtain ⟨hcs, hct⟩ := lin_2d_cramer hx hy
  set det := (p2x - p1x) * (q2y - q1y) - (p2y - p1y) * (q2x - q1x)
  set sNum := (q1x - p1x) * (q2y - q1y) - (q1y - p1y) * (q2x - q1x)
  set tNum := (q1x - p1x) * (p2y - p1y) - (q1y - p1y) * (p2x - p1x)
  have hcs' : s * (det : ℝ) = (sNum : ℝ) := by push_cast [det, sNum]; exact hcs
  have hct' : t * (det : ℝ) = (tNum : ℝ) := by push_cast [det, tNum]; exact hct
  by_cases hpos : 0 < det
  · simp only [if_pos hpos]
    exact ⟨by exact_mod_cast hpos, hcs', hct'⟩
  · simp only [if_neg hpos, Int.cast_neg]
    exact ⟨by exact_mod_cast (show 0 < -det by omega), by linarith, by linarith⟩

/-! #### 1.3 Generic 2D linear-equality checker (used for both zPair and yPair!) -/

def checkLinConst (v1a v1b v2a v2b : ℤ) : Bool :=
  v1a == v1b && v2a == v2b && v1a == v2a

def checkLinSame (p1x p1y p2x p2y v1a v1b q1x q1y q2x q2y v2a v2b : ℤ) : Bool :=
  p1x == q1x && p1y == q1y && p2x == q2x && p2y == q2y &&
  v1a == v2a && v1b == v2b && (p2x != p1x || p2y != p1y)

def checkLinDet (p1x p1y p2x p2y v1a v1b q1x q1y q2x q2y v2a v2b : ℤ) : Bool :=
  let det := (p2x - p1x) * (q2y - q1y) - (p2y - p1y) * (q2x - q1x)
  if det == 0 then false
  else
    let sNum := (q1x - p1x) * (q2y - q1y) - (q1y - p1y) * (q2x - q1x)
    let tNum := (q1x - p1x) * (p2y - p1y) - (q1y - p1y) * (p2x - p1x)
    let D := if 0 < det then det else -det
    let S := if 0 < det then sNum else -sNum
    let T := if 0 < det then tNum else -tNum
    decide (S < 0) || decide (D < S) || decide (T < 0) || decide (D < T) ||
    decide ((D - S) * v1a + S * v1b = (D - T) * v2a + T * v2b)

def checkLinPointSeg (px py v1a v1b q1x q1y q2x q2y v2a v2b : ℤ) : Bool :=
  let vx := q2x - q1x
  let vy := q2y - q1y
  if vx == 0 && vy == 0 then
    (px != q1x || py != q1y) || (v1a == v1b && v2a == v2b && v1a == v2a)
  else if (px - q1x) * vy - (py - q1y) * vx != 0 then true
  else
    let D := if vx != 0 then (if 0 < vx then vx else -vx) else (if 0 < vy then vy else -vy)
    let T := if vx != 0 then (if 0 < vx then px - q1x else q1x - px)
             else (if 0 < vy then py - q1y else q1y - py)
    decide (T < 0) || decide (D < T) ||
    (decide (v1a = v1b) && decide (v1a * D = (D - T) * v2a + T * v2b))

def checkLinDegen1 (p1x p1y p2x p2y v1a v1b q1x q1y q2x q2y v2a v2b : ℤ) : Bool :=
  p2x == p1x && p2y == p1y && checkLinPointSeg p1x p1y v1a v1b q1x q1y q2x q2y v2a v2b

def checkLinDegen2 (p1x p1y p2x p2y v1a v1b q1x q1y q2x q2y v2a v2b : ℤ) : Bool :=
  q2x == q1x && q2y == q1y && checkLinPointSeg q1x q1y v2a v2b p1x p1y p2x p2y v1a v1b

def checkLinParNonCol (p1x p1y p2x p2y q1x q1y q2x q2y : ℤ) : Bool :=
  let ux := p2x - p1x
  let uy := p2y - p1y
  let vx := q2x - q1x
  let vy := q2y - q1y
  (ux * vy - uy * vx == 0) && ((q1x - p1x) * uy - (q1y - p1y) * ux != 0)

def checkLinColAff (p1x p1y p2x p2y v1a v1b q1x q1y q2x q2y v2a v2b : ℤ) : Bool :=
  let ux := p2x - p1x
  let uy := p2y - p1y
  let vx := q2x - q1x
  let vy := q2y - q1y
  (ux != 0 || uy != 0) && (vx != 0 || vy != 0) && (ux * vy - uy * vx == 0) &&
  if ux != 0 then
    decide ((v1b - v1a) * vx = (v2b - v2a) * ux) &&
    decide ((v2b - v2a) * (p1x - q1x) = (v1a - v2a) * vx)
  else
    decide ((v1b - v1a) * vy = (v2b - v2a) * uy) &&
    decide ((v2b - v2a) * (p1y - q1y) = (v1a - v2a) * vy)

def checkLinEndTouch (p1x p1y p2x p2y v1a v1b q1x q1y q2x q2y v2a v2b : ℤ) : Bool :=
  let dot := (p2x - p1x) * (q2x - q1x) + (p2y - p1y) * (q2y - q1y)
  (p2x == q1x && p2y == q1y && decide (0 < dot) && v1b == v2a) ||
  (p1x == q2x && p1y == q2y && decide (0 < dot) && v1a == v2b) ||
  (p1x == q1x && p1y == q1y && decide (dot < 0) && v1a == v2a) ||
  (p2x == q2x && p2y == q2y && decide (dot < 0) && v1b == v2b)

def checkLinEq2D (p1x p1y p2x p2y v1a v1b q1x q1y q2x q2y v2a v2b : ℤ) : Bool :=
  bboxDisjoint p1x p1y p2x p2y q1x q1y q2x q2y ||
  checkLinConst v1a v1b v2a v2b ||
  checkLinSame p1x p1y p2x p2y v1a v1b q1x q1y q2x q2y v2a v2b ||
  checkLinDet p1x p1y p2x p2y v1a v1b q1x q1y q2x q2y v2a v2b ||
  checkLinDegen1 p1x p1y p2x p2y v1a v1b q1x q1y q2x q2y v2a v2b ||
  checkLinDegen2 p1x p1y p2x p2y v1a v1b q1x q1y q2x q2y v2a v2b ||
  checkLinParNonCol p1x p1y p2x p2y q1x q1y q2x q2y ||
  checkLinColAff p1x p1y p2x p2y v1a v1b q1x q1y q2x q2y v2a v2b ||
  checkLinEndTouch p1x p1y p2x p2y v1a v1b q1x q1y q2x q2y v2a v2b

private lemma checkLinDet_sound {p1x p1y p2x p2y v1a v1b q1x q1y q2x q2y v2a v2b : ℤ}
    (hc : checkLinDet p1x p1y p2x p2y v1a v1b q1x q1y q2x q2y v2a v2b = true)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J)
    (hx : (1 - s) * (p1x : ℝ) + s * p2x = (1 - t) * q1x + t * q2x)
    (hy : (1 - s) * (p1y : ℝ) + s * p2y = (1 - t) * q1y + t * q2y) :
    (1 - s) * (v1a : ℝ) + s * v1b = (1 - t) * v2a + t * v2b := by
  unfold checkLinDet at hc
  by_cases hdet0 : ((p2x - p1x) * (q2y - q1y) - (p2y - p1y) * (q2x - q1x) == 0) = true
  · rw [if_pos hdet0] at hc; exact absurd hc (by decide)
  rw [if_neg hdet0] at hc
  have hdet : (p2x - p1x) * (q2y - q1y) - (p2y - p1y) * (q2x - q1x) ≠ 0 := by
    simpa [beq_iff_eq] using hdet0
  obtain ⟨hDpos, hS, hT⟩ := det_scaled hx hy hdet
  set det := (p2x - p1x) * (q2y - q1y) - (p2y - p1y) * (q2x - q1x)
  set sNum := (q1x - p1x) * (q2y - q1y) - (q1y - p1y) * (q2x - q1x)
  set tNum := (q1x - p1x) * (p2y - p1y) - (q1y - p1y) * (p2x - p1x)
  set D := if 0 < det then det else -det
  set S := if 0 < det then sNum else -sNum
  set T := if 0 < det then tNum else -tNum
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with (((h | h) | h) | h) | h
  · have h' : (S : ℝ) < 0 := by exact_mod_cast h
    nlinarith [hs.1]
  · have h' : (D : ℝ) < S := by exact_mod_cast h
    nlinarith [hs.2]
  · have h' : (T : ℝ) < 0 := by exact_mod_cast h
    nlinarith [ht.1]
  · have h' : (D : ℝ) < T := by exact_mod_cast h
    nlinarith [ht.2]
  · have heq : ((D - S : ℤ) : ℝ) * v1a + S * v1b = ((D - T : ℤ) : ℝ) * v2a + T * v2b := by
      exact_mod_cast h
    push_cast at heq
    apply mul_right_cancel₀ hDpos.ne'
    linear_combination heq - (v1a - v1b : ℝ) * hS - (v2b - v2a : ℝ) * hT

private lemma checkLinPointSeg_sound {px py v1a v1b q1x q1y q2x q2y v2a v2b : ℤ}
    (hc : checkLinPointSeg px py v1a v1b q1x q1y q2x q2y v2a v2b = true)
    {s t : ℝ} (ht : t ∈ J)
    (hx : (px : ℝ) = (1 - t) * q1x + t * q2x)
    (hy : (py : ℝ) = (1 - t) * q1y + t * q2y) :
    (1 - s) * (v1a : ℝ) + s * v1b = (1 - t) * v2a + t * v2b := by
  unfold checkLinPointSeg at hc
  by_cases hv0 : ((q2x - q1x == 0 && q2y - q1y == 0)) = true
  · rw [if_pos hv0] at hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hv0
    have hq2x : q2x = q1x := by omega
    have hq2y : q2y = q1y := by omega
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hc
    rcases hc with (h | h) | ⟨⟨h1, h2⟩, h3⟩
    · exfalso; apply h; rw [hq2x] at hx; exact_mod_cast (by linarith : (px : ℝ) = q1x)
    · exfalso; apply h; rw [hq2y] at hy; exact_mod_cast (by linarith : (py : ℝ) = q1y)
    · rw [← h1, ← h2, h3]; ring
  rw [if_neg hv0] at hc
  by_cases hcol : ((px - q1x) * (q2y - q1y) - (py - q1y) * (q2x - q1x) != 0) = true
  · exfalso
    simp only [bne_iff_ne] at hcol
    apply hcol
    have : (((px - q1x) * (q2y - q1y) - (py - q1y) * (q2x - q1x) : ℤ) : ℝ) = 0 := by
      push_cast; linear_combination (q2y - q1y : ℝ) * hx - (q2x - q1x : ℝ) * hy
    exact_mod_cast this
  rw [if_neg hcol] at hc
  have hne : q2x - q1x ≠ 0 ∨ q2y - q1y ≠ 0 := by
    by_contra h
    have ⟨h1, h2⟩ : q2x - q1x = 0 ∧ q2y - q1y = 0 := not_or.mp h |> fun p => ⟨not_not.mp p.1, not_not.mp p.2⟩
    apply hv0; simp [h1, h2]
  set vx := q2x - q1x
  set vy := q2y - q1y
  set D : ℤ := if vx != 0 then (if 0 < vx then vx else -vx) else (if 0 < vy then vy else -vy)
  set T : ℤ := if vx != 0 then (if 0 < vx then px - q1x else q1x - px)
               else (if 0 < vy then py - q1y else q1y - py)
  have hDT : (0 : ℝ) < D ∧ t * (D : ℝ) = T := by
    by_cases hvx : vx ≠ 0
    · have hvxB : (vx != 0) = true := bne_iff_ne.mpr hvx
      by_cases hp : 0 < vx
      · simp only [D, T, hvxB, if_true, if_pos hp, vx]
        refine ⟨by exact_mod_cast hp, ?_⟩
        push_cast; linear_combination -hx
      · simp only [D, T, hvxB, if_true, if_neg hp, vx]
        refine ⟨by exact_mod_cast (show 0 < -vx by omega), ?_⟩
        push_cast; linear_combination hx
    · have hvy : vy ≠ 0 := hne.resolve_left hvx
      have hvx0 : vx = 0 := not_not.mp hvx
      have hvxB : (vx != 0) = false := by simp [hvx0]
      by_cases hp : 0 < vy
      · simp only [D, T, hvxB, Bool.false_eq_true, if_false, if_pos hp, vy]
        refine ⟨by exact_mod_cast hp, ?_⟩
        push_cast; linear_combination -hy
      · simp only [D, T, hvxB, Bool.false_eq_true, if_false, if_neg hp, vy]
        refine ⟨by exact_mod_cast (show 0 < -vy by omega), ?_⟩
        push_cast; linear_combination hy
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with (h | h) | ⟨h1, h2⟩
  · have h' : (T : ℝ) < 0 := by exact_mod_cast h
    nlinarith [ht.1, hDT.1, hDT.2]
  · have h' : (D : ℝ) < T := by exact_mod_cast h
    nlinarith [ht.2, hDT.1, hDT.2]
  · have heq : (v1a : ℝ) * D = ((D - T : ℤ) : ℝ) * v2a + T * v2b := by exact_mod_cast h2
    push_cast at heq
    rw [← h1]
    apply mul_right_cancel₀ hDT.1.ne'
    linear_combination heq - (v2b - v2a : ℝ) * hDT.2

private lemma checkLinColAff_sound {p1x p1y p2x p2y v1a v1b q1x q1y q2x q2y v2a v2b : ℤ}
    (hc : checkLinColAff p1x p1y p2x p2y v1a v1b q1x q1y q2x q2y v2a v2b = true)
    {s t : ℝ}
    (hx : (1 - s) * (p1x : ℝ) + s * p2x = (1 - t) * q1x + t * q2x)
    (hy : (1 - s) * (p1y : ℝ) + s * p2y = (1 - t) * q1y + t * q2y) :
    (1 - s) * (v1a : ℝ) + s * v1b = (1 - t) * v2a + t * v2b := by
  unfold checkLinColAff at hc
  dsimp only at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hc
  obtain ⟨⟨⟨hu, hv⟩, hdet⟩, haff⟩ := hc
  by_cases hux : p2x - p1x ≠ 0
  · rw [if_pos hux] at haff
    simp only [Bool.and_eq_true, decide_eq_true_eq] at haff
    have hvx : q2x - q1x ≠ 0 := by
      intro h0
      have : (p2x - p1x) * (q2y - q1y) = 0 := by rw [h0, mul_zero, sub_zero] at hdet; exact hdet
      exact (hv.resolve_left (not_not.mpr h0)) ((mul_eq_zero.mp this).resolve_left hux)
    have hvxR : ((q2x - q1x : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hvx
    have hs1 : ((v1b - v1a : ℤ) : ℝ) * (q2x - q1x : ℤ) =
        ((v2b - v2a : ℤ) : ℝ) * (p2x - p1x : ℤ) := by exact_mod_cast haff.1
    have hb1 : ((v2b - v2a : ℤ) : ℝ) * (p1x - q1x : ℤ) =
        ((v1a - v2a : ℤ) : ℝ) * (q2x - q1x : ℤ) := by exact_mod_cast haff.2
    push_cast at hvxR hs1 hb1
    apply mul_right_cancel₀ hvxR
    linear_combination s * hs1 - hb1 + (v2b - v2a : ℝ) * hx
  · have huy : p2y - p1y ≠ 0 := hu.resolve_left hux
    rw [if_neg hux] at haff
    simp only [Bool.and_eq_true, decide_eq_true_eq] at haff
    have hvy : q2y - q1y ≠ 0 := by
      intro h0
      have : -((p2y - p1y) * (q2x - q1x)) = 0 := by rw [h0, mul_zero, zero_sub] at hdet; exact hdet
      exact (hv.resolve_right (not_not.mpr h0)) ((mul_eq_zero.mp (neg_eq_zero.mp this)).resolve_left huy)
    have hvyR : ((q2y - q1y : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hvy
    have hs1 : ((v1b - v1a : ℤ) : ℝ) * (q2y - q1y : ℤ) =
        ((v2b - v2a : ℤ) : ℝ) * (p2y - p1y : ℤ) := by exact_mod_cast haff.1
    have hb1 : ((v2b - v2a : ℤ) : ℝ) * (p1y - q1y : ℤ) =
        ((v1a - v2a : ℤ) : ℝ) * (q2y - q1y : ℤ) := by exact_mod_cast haff.2
    push_cast at hvyR hs1 hb1
    apply mul_right_cancel₀ hvyR
    linear_combination s * hs1 - hb1 + (v2b - v2a : ℝ) * hy

lemma checkLinEq2D_sound {p1x p1y p2x p2y v1a v1b q1x q1y q2x q2y v2a v2b : ℤ}
    (hc : checkLinEq2D p1x p1y p2x p2y v1a v1b q1x q1y q2x q2y v2a v2b = true)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J)
    (hx : (1 - s) * (p1x : ℝ) + s * p2x = (1 - t) * q1x + t * q2x)
    (hy : (1 - s) * (p1y : ℝ) + s * p2y = (1 - t) * q1y + t * q2y) :
    (1 - s) * (v1a : ℝ) + s * v1b = (1 - t) * v2a + t * v2b := by
  unfold checkLinEq2D at hc
  simp only [Bool.or_eq_true] at hc
  rcases hc with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
  · exact (bboxDisjoint_false h hs ht hx hy).elim
  · unfold checkLinConst at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [← h.1.1, ← h.1.2, h.2]; ring
  · unfold checkLinSame at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, hne⟩ := h
    subst h1 h2 h3 h4 h5 h6
    have hst : s = t := by
      rcases hne with hne | hne
      · have : (p2x : ℝ) - p1x ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
        exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : (s - t) * ((p2x : ℝ) - p1x) = 0)).resolve_right this)
      · have : (p2y : ℝ) - p1y ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
        exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : (s - t) * ((p2y : ℝ) - p1y) = 0)).resolve_right this)
    rw [hst]
  · exact checkLinDet_sound h hs ht hx hy
  · unfold checkLinDegen1 at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1] at hx; rw [h.1.2] at hy
    exact checkLinPointSeg_sound h.2 ht (by linarith) (by linarith)
  · unfold checkLinDegen2 at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1] at hx; rw [h.1.2] at hy
    exact (checkLinPointSeg_sound h.2 hs (by linarith) (by linarith)).symm
  · exfalso
    unfold checkLinParNonCol at h
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
    apply h.2
    have hdet' : ((p2x - p1x : ℝ) * (q2y - q1y) - (p2y - p1y) * (q2x - q1x)) = 0 := by
      have : (((p2x - p1x) * (q2y - q1y) - (p2y - p1y) * (q2x - q1x) : ℤ) : ℝ) = 0 := by exact_mod_cast h.1
      push_cast at this; exact this
    have : (((q1x - p1x) * (p2y - p1y) - (q1y - p1y) * (p2x - p1x) : ℤ) : ℝ) = 0 := by
      push_cast; linear_combination -(p2y - p1y : ℝ) * hx + (p2x - p1x : ℝ) * hy + t * hdet'
    exact_mod_cast this
  · exact checkLinColAff_sound h hx hy
  · unfold checkLinEndTouch at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ((⟨⟨⟨h1, h2⟩, hd⟩, hv⟩ | ⟨⟨⟨h1, h2⟩, hd⟩, hv⟩) | ⟨⟨⟨h1, h2⟩, hd⟩, hv⟩) | ⟨⟨⟨h1, h2⟩, hd⟩, hv⟩
    · obtain ⟨rfl, rfl⟩ := touch_p2q1 hs ht hx hy h1 h2 hd; rw [hv]; ring
    · obtain ⟨rfl, rfl⟩ := touch_p1q2 hs ht hx hy h1 h2 hd; rw [hv]; ring
    · obtain ⟨rfl, rfl⟩ := touch_p1q1 hs ht hx hy h1 h2 hd; rw [hv]; ring
    · obtain ⟨rfl, rfl⟩ := touch_p2q2 hs ht hx hy h1 h2 hd; rw [hv]; ring

def checkZPair (w1 w2 : IntWire) : Bool :=
  checkLinEq2D w1.ax w1.ay w1.bx w1.by_ (w1.cz - w1.az) (w1.dz - w1.bz)
               w2.ax w2.ay w2.bx w2.by_ (w2.cz - w2.az) (w2.dz - w2.bz)

lemma checkZPair_sound {w1 w2 : IntWire} (h : checkZPair w1 w2 = true) :
    zPair w1.toWire w2.toWire := by
  intro s hs t ht hp
  have hx : (1 - s) * (w1.ax : ℝ) + s * w1.bx = (1 - t) * w2.ax + t * w2.bx := by
    have := hp.1; rw [iw_src0, iw_src0] at this; linarith
  have hy : (1 - s) * (w1.ay : ℝ) + s * w1.by_ = (1 - t) * w2.ay + t * w2.by_ := by
    have := hp.2; rw [iw_src1, iw_src1] at this; linarith
  have heq := checkLinEq2D_sound h hs ht hx hy
  rw [iw_dst2, iw_src2, iw_dst2, iw_src2]
  push_cast at heq
  linarith

def checkYPair (w1 w2 : IntWire) : Bool :=
  checkLinEq2D w1.ax w1.cz w1.bx w1.dz (w1.cy - w1.ay) (w1.dy - w1.by_)
               w2.ax w2.cz w2.bx w2.dz (w2.cy - w2.ay) (w2.dy - w2.by_)

lemma checkYPair_sound {w1 w2 : IntWire} (h : checkYPair w1 w2 = true) :
    yPair w1.toWire w2.toWire := by
  intro s hs t ht hpx hpz
  have hx : (1 - s) * (w1.ax : ℝ) + s * w1.bx = (1 - t) * w2.ax + t * w2.bx := by
    rw [iw_src0, iw_src0] at hpx; linarith
  have hz : (1 - s) * (w1.cz : ℝ) + s * w1.dz = (1 - t) * w2.cz + t * w2.dz := by
    rw [iw_dst2, iw_dst2] at hpz; linarith
  have heq := checkLinEq2D_sound h hs ht hx hz
  rw [iw_dst1, iw_src1, iw_dst1, iw_src1]
  push_cast at heq
  linarith

/-! #### 1.4 PairOk checker -/

def checkPairSelf (w1 w2 : IntWire) : Bool :=
  w1 == w2 && (w1.cx != w1.dx || w1.cy != w1.dy)

def checkPairDet (w1 w2 : IntWire) : Bool :=
  let det := (w1.dx - w1.cx) * (w2.dy - w2.cy) - (w1.dy - w1.cy) * (w2.dx - w2.cx)
  if det == 0 then false
  else
    let sNum := (w2.cx - w1.cx) * (w2.dy - w2.cy) - (w2.cy - w1.cy) * (w2.dx - w2.cx)
    let tNum := (w2.cx - w1.cx) * (w1.dy - w1.cy) - (w2.cy - w1.cy) * (w1.dx - w1.cx)
    let D := if 0 < det then det else -det
    let S := if 0 < det then sNum else -sNum
    let T := if 0 < det then tNum else -tNum
    if decide (S < 0) || decide (D < S) || decide (T < 0) || decide (D < T) then true
    else if (S == 0 || S == D) && (T == 0 || T == D) then
      (if S == 0 then w1.cz else w1.dz) == (if T == 0 then w2.cz else w2.dz)
    else
      let z1D := (D - S) * w1.cz + S * w1.dz
      let z2D := (D - T) * w2.cz + T * w2.dz
      (z1D != z2D) &&
      match w1.mark, w2.mark with
      | some (sn1, sd1, zn1, zd1), some (sn2, sd2, zn2, zd2) =>
        decide (0 < sd1) && decide (0 < zd1) && decide (0 < sd2) && decide (0 < zd2) &&
        decide (S * sd1 = sn1 * D) && decide (z2D * zd1 = zn1 * 60 * D) &&
        decide (T * sd2 = sn2 * D) && decide (z1D * zd2 = zn2 * 60 * D)
      | _, _ => false

def checkPairEndTouch (w1 w2 : IntWire) : Bool :=
  let dot := (w1.dx - w1.cx) * (w2.dx - w2.cx) + (w1.dy - w1.cy) * (w2.dy - w2.cy)
  (w1.dx == w2.cx && w1.dy == w2.cy && w1.dz == w2.cz && decide (0 < dot)) ||
  (w1.cx == w2.dx && w1.cy == w2.dy && w1.cz == w2.dz && decide (0 < dot)) ||
  (w1.cx == w2.cx && w1.cy == w2.cy && w1.cz == w2.cz && decide (dot < 0)) ||
  (w1.dx == w2.dx && w1.dy == w2.dy && w1.dz == w2.dz && decide (dot < 0))

def checkPairOk (w1 w2 : IntWire) : Bool :=
  checkPairSelf w1 w2 ||
  bboxDisjoint w1.cx w1.cy w1.dx w1.dy w2.cx w2.cy w2.dx w2.dy ||
  checkPairDet w1 w2 ||
  checkLinParNonCol w1.cx w1.cy w1.dx w1.dy w2.cx w2.cy w2.dx w2.dy ||
  checkPairEndTouch w1 w2

private lemma checkPairDet_sound {w1 w2 : IntWire} (h : checkPairDet w1 w2 = true)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hp : projectsTogether (w1.toWire.dst s) (w2.toWire.dst t))
    (hx : (1 - s) * (w1.cx : ℝ) + s * w1.dx = (1 - t) * w2.cx + t * w2.dx)
    (hy : (1 - s) * (w1.cy : ℝ) + s * w1.dy = (1 - t) * w2.cy + t * w2.dy) :
    (w1.toWire = w2.toWire ∧ s = t) ∨
    (EndPt s ∧ EndPt t ∧ w1.toWire.dst s = w2.toWire.dst t) ∨ Cross w1.toWire w2.toWire s t := by
  unfold checkPairDet at h
  by_cases hdet0 : ((w1.dx - w1.cx) * (w2.dy - w2.cy) - (w1.dy - w1.cy) * (w2.dx - w2.cx) == 0) = true
  · rw [if_pos hdet0] at h; exact absurd h (by decide)
  rw [if_neg hdet0] at h
  have hdet : (w1.dx - w1.cx) * (w2.dy - w2.cy) - (w1.dy - w1.cy) * (w2.dx - w2.cx) ≠ 0 := by
    simpa [beq_iff_eq] using hdet0
  obtain ⟨hDpos, hS, hT⟩ := det_scaled hx hy hdet
  set det := (w1.dx - w1.cx) * (w2.dy - w2.cy) - (w1.dy - w1.cy) * (w2.dx - w2.cx)
  set sNum := (w2.cx - w1.cx) * (w2.dy - w2.cy) - (w2.cy - w1.cy) * (w2.dx - w2.cx)
  set tNum := (w2.cx - w1.cx) * (w1.dy - w1.cy) - (w2.cy - w1.cy) * (w1.dx - w1.cx)
  set D := if 0 < det then det else -det
  set S := if 0 < det then sNum else -sNum
  set T := if 0 < det then tNum else -tNum
  by_cases hrange : (decide (S < 0) || decide (D < S) || decide (T < 0) || decide (D < T)) = true
  · exfalso
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hrange
    rcases hrange with ((h0 | h0) | h0) | h0
    · have h' : (S : ℝ) < 0 := by exact_mod_cast h0
      nlinarith [hs.1]
    · have h' : (D : ℝ) < S := by exact_mod_cast h0
      nlinarith [hs.2]
    · have h' : (T : ℝ) < 0 := by exact_mod_cast h0
      nlinarith [ht.1]
    · have h' : (D : ℝ) < T := by exact_mod_cast h0
      nlinarith [ht.2]
  rw [if_neg hrange] at h
  by_cases hend : ((S == 0 || S == D) && (T == 0 || T == D)) = true
  · rw [if_pos hend] at h
    right; left
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hend h
    obtain ⟨hSe, hTe⟩ := hend
    have hsEnd : EndPt s := by
      rcases hSe with h0 | h0
      · left; rw [h0, Int.cast_zero] at hS; exact (mul_eq_zero.mp hS).resolve_right hDpos.ne'
      · right; rw [h0] at hS; exact mul_right_cancel₀ hDpos.ne' (by linarith)
    have htEnd : EndPt t := by
      rcases hTe with h0 | h0
      · left; rw [h0, Int.cast_zero] at hT; exact (mul_eq_zero.mp hT).resolve_right hDpos.ne'
      · right; rw [h0] at hT; exact mul_right_cancel₀ hDpos.ne' (by linarith)
    refine ⟨hsEnd, htEnd, space_eq hp ?_⟩
    rw [iw_dst2, iw_dst2]
    have hSe' : (S = 0 ∨ S = D) := hSe
    have hTe' : (T = 0 ∨ T = D) := hTe
    rcases hSe' with hS0 | hSD <;> rcases hTe' with hT0 | hTD
    · have hs0 : s = 0 := by rw [hS0, Int.cast_zero] at hS; exact (mul_eq_zero.mp hS).resolve_right hDpos.ne'
      have ht0 : t = 0 := by rw [hT0, Int.cast_zero] at hT; exact (mul_eq_zero.mp hT).resolve_right hDpos.ne'
      change (if S = 0 then w1.cz else w1.dz) = (if T = 0 then w2.cz else w2.dz) at h
      rw [if_pos hS0, if_pos hT0] at h
      rw [hs0, ht0, h]; ring
    · have hs0 : s = 0 := by rw [hS0, Int.cast_zero] at hS; exact (mul_eq_zero.mp hS).resolve_right hDpos.ne'
      have ht1 : t = 1 := by rw [hTD] at hT; exact mul_right_cancel₀ hDpos.ne' (by linarith)
      have hTD0 : T ≠ 0 := by rw [hTD]; intro hc0; exact hDpos.ne' (by exact_mod_cast hc0)
      change (if S = 0 then w1.cz else w1.dz) = (if T = 0 then w2.cz else w2.dz) at h
      rw [if_pos hS0, if_neg hTD0] at h
      rw [hs0, ht1, h]; ring
    · have hs1 : s = 1 := by rw [hSD] at hS; exact mul_right_cancel₀ hDpos.ne' (by linarith)
      have ht0 : t = 0 := by rw [hT0, Int.cast_zero] at hT; exact (mul_eq_zero.mp hT).resolve_right hDpos.ne'
      have hSD0 : S ≠ 0 := by rw [hSD]; intro hc0; exact hDpos.ne' (by exact_mod_cast hc0)
      change (if S = 0 then w1.cz else w1.dz) = (if T = 0 then w2.cz else w2.dz) at h
      rw [if_neg hSD0, if_pos hT0] at h
      rw [hs1, ht0, h]; ring
    · have hs1 : s = 1 := by rw [hSD] at hS; exact mul_right_cancel₀ hDpos.ne' (by linarith)
      have ht1 : t = 1 := by rw [hTD] at hT; exact mul_right_cancel₀ hDpos.ne' (by linarith)
      have hSD0 : S ≠ 0 := by rw [hSD]; intro hc0; exact hDpos.ne' (by exact_mod_cast hc0)
      have hTD0 : T ≠ 0 := by rw [hTD]; intro hc0; exact hDpos.ne' (by exact_mod_cast hc0)
      change (if S = 0 then w1.cz else w1.dz) = (if T = 0 then w2.cz else w2.dz) at h
      rw [if_neg hSD0, if_neg hTD0] at h
      rw [hs1, ht1, h]; ring
  · rw [if_neg hend] at h
    right; right
    set z1D : ℤ := (D - S) * w1.cz + S * w1.dz
    set z2D : ℤ := (D - T) * w2.cz + T * w2.dz
    have hz1 : w1.toWire.dst s 2 * (60 * (D : ℝ)) = z1D := by
      rw [iw_dst2]; push_cast [z1D]; linear_combination (w1.dz - w1.cz : ℝ) * hS
    have hz2 : w2.toWire.dst t 2 * (60 * (D : ℝ)) = z2D := by
      rw [iw_dst2]; push_cast [z2D]; linear_combination (w2.dz - w2.cz : ℝ) * hT
    dsimp only at h
    simp only [Bool.and_eq_true, bne_iff_ne] at h
    obtain ⟨hzeq, hm⟩ := h
    cases hm1 : w1.mark with
    | none => simp [hm1] at hm
    | some p1 =>
      rcases p1 with ⟨sn1, sd1, zn1, zd1⟩
      cases hm2 : w2.mark with
      | none => simp [hm1, hm2] at hm
      | some p2 =>
        rcases p2 with ⟨sn2, sd2, zn2, zd2⟩
        simp only [hm1, hm2, Bool.and_eq_true, decide_eq_true_eq] at hm
        obtain ⟨⟨⟨⟨⟨⟨⟨hsd1, hzd1⟩, hsd2⟩, hzd2⟩, hS1⟩, hZ1⟩, hT2⟩, hZ2⟩ := hm
        have hsd1R : (0 : ℝ) < sd1 := by exact_mod_cast hsd1
        have hzd1R : (0 : ℝ) < zd1 := by exact_mod_cast hzd1
        have hsd2R : (0 : ℝ) < sd2 := by exact_mod_cast hsd2
        have hzd2R : (0 : ℝ) < zd2 := by exact_mod_cast hzd2
        refine ⟨?_, ?_, ?_, ?_⟩
        · show (s, w2.toWire.dst t 2) ∈ w1.toWire.marks
          have hm1' : w1.toWire.marks = {((sn1 : ℝ) / sd1, (zn1 : ℝ) / zd1)} := by
            simp [IntWire.toWire, hm1]
          rw [hm1', mem_singleton_iff, Prod.mk.injEq]
          constructor
          · rw [eq_div_iff hsd1R.ne']
            apply mul_right_cancel₀ hDpos.ne'
            have : (S : ℝ) * sd1 = (sn1 : ℝ) * D := by exact_mod_cast hS1
            linear_combination (sd1 : ℝ) * hS + this
          · rw [eq_div_iff hzd1R.ne']
            apply mul_right_cancel₀ (show (60 * (D : ℝ)) ≠ 0 by positivity)
            have : (z2D : ℝ) * zd1 = (zn1 : ℝ) * 60 * D := by exact_mod_cast hZ1
            linear_combination (zd1 : ℝ) * hz2 + this
        · show (t, w1.toWire.dst s 2) ∈ w2.toWire.marks
          have hm2' : w2.toWire.marks = {((sn2 : ℝ) / sd2, (zn2 : ℝ) / zd2)} := by
            simp [IntWire.toWire, hm2]
          rw [hm2', mem_singleton_iff, Prod.mk.injEq]
          constructor
          · rw [eq_div_iff hsd2R.ne']
            apply mul_right_cancel₀ hDpos.ne'
            have : (T : ℝ) * sd2 = (sn2 : ℝ) * D := by exact_mod_cast hT2
            linear_combination (sd2 : ℝ) * hT + this
          · rw [eq_div_iff hzd2R.ne']
            apply mul_right_cancel₀ (show (60 * (D : ℝ)) ≠ 0 by positivity)
            have : (z1D : ℝ) * zd2 = (zn2 : ℝ) * 60 * D := by exact_mod_cast hZ2
            linear_combination (zd2 : ℝ) * hz1 + this
        · intro heq
          apply hzeq
          have : (z1D : ℝ) = z2D := by rw [← hz1, ← hz2, heq]
          exact_mod_cast this
        · rw [iw_planarDet]
          have : (det : ℝ) ≠ 0 := by exact_mod_cast hdet
          exact div_ne_zero this (by norm_num)

lemma checkPairOk_sound {w1 w2 : IntWire} (h : checkPairOk w1 w2 = true) :
    PairOk w1.toWire w2.toWire := by
  intro s hs t ht hp
  have hx : (1 - s) * (w1.cx : ℝ) + s * w1.dx = (1 - t) * w2.cx + t * w2.dx := by
    have := hp.1; rw [iw_dst0, iw_dst0] at this; linarith
  have hy : (1 - s) * (w1.cy : ℝ) + s * w1.dy = (1 - t) * w2.cy + t * w2.dy := by
    have := hp.2; rw [iw_dst1, iw_dst1] at this; linarith
  unfold checkPairOk at h
  simp only [Bool.or_eq_true] at h
  rcases h with (((h | h) | h) | h) | h
  · unfold checkPairSelf at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
    obtain ⟨rfl, hne⟩ := h
    left; refine ⟨rfl, ?_⟩
    rcases hne with hne | hne
    · have : (w1.dx : ℝ) - w1.cx ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne.symm)
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : (s - t) * ((w1.dx : ℝ) - w1.cx) = 0)).resolve_right this)
    · have : (w1.dy : ℝ) - w1.cy ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne.symm)
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : (s - t) * ((w1.dy : ℝ) - w1.cy) = 0)).resolve_right this)
  · exact (bboxDisjoint_false h hs ht hx hy).elim
  · exact checkPairDet_sound h hs ht hp hx hy
  · exfalso
    unfold checkLinParNonCol at h
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
    apply h.2
    have hdet' : ((w1.dx - w1.cx : ℝ) * (w2.dy - w2.cy) - (w1.dy - w1.cy) * (w2.dx - w2.cx)) = 0 := by
      have : (((w1.dx - w1.cx) * (w2.dy - w2.cy) - (w1.dy - w1.cy) * (w2.dx - w2.cx) : ℤ) : ℝ) = 0 := by
        exact_mod_cast h.1
      push_cast at this; exact this
    have : (((w2.cx - w1.cx) * (w1.dy - w1.cy) - (w2.cy - w1.cy) * (w1.dx - w1.cx) : ℤ) : ℝ) = 0 := by
      push_cast; linear_combination -(w1.dy - w1.cy : ℝ) * hx + (w1.dx - w1.cx : ℝ) * hy + t * hdet'
    exact_mod_cast this
  · right; left
    unfold checkPairEndTouch at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ((⟨⟨⟨h1, h2⟩, h3⟩, hd⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, hd⟩) | ⟨⟨⟨h1, h2⟩, h3⟩, hd⟩) | ⟨⟨⟨h1, h2⟩, h3⟩, hd⟩
    · obtain ⟨rfl, rfl⟩ := touch_p2q1 hs ht hx hy h1 h2 hd
      exact ⟨Or.inr rfl, Or.inl rfl, space_eq hp (by rw [iw_dst2, iw_dst2, h3]; ring)⟩
    · obtain ⟨rfl, rfl⟩ := touch_p1q2 hs ht hx hy h1 h2 hd
      exact ⟨Or.inl rfl, Or.inr rfl, space_eq hp (by rw [iw_dst2, iw_dst2, h3]; ring)⟩
    · obtain ⟨rfl, rfl⟩ := touch_p1q1 hs ht hx hy h1 h2 hd
      exact ⟨Or.inl rfl, Or.inl rfl, space_eq hp (by rw [iw_dst2, iw_dst2, h3]; ring)⟩
    · obtain ⟨rfl, rfl⟩ := touch_p2q2 hs ht hx hy h1 h2 hd
      exact ⟨Or.inr rfl, Or.inr rfl, space_eq hp (by rw [iw_dst2, iw_dst2, h3]; ring)⟩

/-! #### 1.5 List-level checkers for Piece, Shearable, Z0Flat, and Bounds -/

def checkAllSelf (ws : List IntWire) : Bool := ws.all checkSelfOk
def checkAllXOk (ws : List IntWire) : Bool := ws.all checkXOk
def checkAllPairOk (ws : List IntWire) : Bool := ws.all fun w1 => ws.all fun w2 => checkPairOk w1 w2
def checkAllZPair (ws : List IntWire) : Bool := ws.all fun w1 => ws.all fun w2 => checkZPair w1 w2
def checkAllYPair (ws : List IntWire) : Bool := ws.all fun w1 => ws.all fun w2 => checkYPair w1 w2

def checkMarkedOne (ws : List IntWire) (w : IntWire) : Bool :=
  match w.mark with
  | none => true
  | some (sn, sd, _, _) =>
    decide (0 < sd) &&
    ws.any fun f =>
      match f.mark with
      | none => false
      | some (un, ud, _, _) =>
        decide (0 < ud) && decide (0 ≤ un) && decide (un ≤ ud) &&
        decide (((sd - sn) * w.cx + sn * w.dx) * ud = ((ud - un) * f.cx + un * f.dx) * sd) &&
        decide (((sd - sn) * w.cy + sn * w.dy) * ud = ((ud - un) * f.cy + un * f.dy) * sd) &&
        decide (((sd - sn) * w.cz + sn * w.dz) * ud ≠ ((ud - un) * f.cz + un * f.dz) * sd)

def checkAllMarked (ws : List IntWire) : Bool := ws.all (checkMarkedOne ws)

def wireSet (ws : List IntWire) : Set Wire := IntWire.toWire '' {w | w ∈ ws}

lemma checkAllMarked_sound {ws : List IntWire} (h : checkAllMarked ws = true) :
    Marked (wireSet ws) := by
  intro e he t ht
  rcases he with ⟨w, hw, rfl⟩
  have h1 := List.all_eq_true.mp h w hw
  unfold checkMarkedOne at h1
  cases hm : w.mark with
  | none => simp [Wire.hit, IntWire.toWire, hm] at ht
  | some p =>
    rcases p with ⟨sn, sd, zn, zd⟩
    simp only [Wire.hit, IntWire.toWire, hm, mem_singleton_iff, Prod.mk.injEq] at ht
    obtain ⟨_, ht_eq, _⟩ := ht
    simp only [hm, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h1
    obtain ⟨hsd, f, hf, hmatch⟩ := h1
    cases hmf : f.mark with
    | none => simp [hmf] at hmatch
    | some q =>
      rcases q with ⟨un, ud, _, _⟩
      simp only [hmf, Bool.and_eq_true, decide_eq_true_eq] at hmatch
      obtain ⟨⟨⟨⟨⟨hud, hu0⟩, hu1⟩, hx⟩, hy⟩, hz⟩ := hmatch
      have hsdR : (0 : ℝ) < sd := by exact_mod_cast hsd
      have hudR : (0 : ℝ) < ud := by exact_mod_cast hud
      refine ⟨f.toWire, ⟨f, hf, rfl⟩, (un : ℝ) / ud,
        ⟨div_nonneg (by exact_mod_cast hu0) hudR.le, (div_le_one hudR).mpr (by exact_mod_cast hu1)⟩,
        ⟨?_, ?_⟩, ?_⟩
      · rw [ht_eq, iw_dst0, iw_dst0]
        have hxR : (((sd - sn) * w.cx + sn * w.dx) * ud : ℝ) =
            (((ud - un) * f.cx + un * f.dx) * sd : ℝ) := by exact_mod_cast hx
        field_simp [hsdR.ne', hudR.ne']
        linarith
      · rw [ht_eq, iw_dst1, iw_dst1]
        have hyR : (((sd - sn) * w.cy + sn * w.dy) * ud : ℝ) =
            (((ud - un) * f.cy + un * f.dy) * sd : ℝ) := by exact_mod_cast hy
        field_simp [hsdR.ne', hudR.ne']
        linarith
      · rw [ht_eq, iw_dst2, iw_dst2]
        intro heq
        apply hz
        have : (((sd - sn) * w.cz + sn * w.dz) * ud : ℝ) =
            (((ud - un) * f.cz + un * f.dz) * sd : ℝ) := by
          field_simp [hsdR.ne', hudR.ne'] at heq
          linarith
        exact_mod_cast this

lemma wireSet_piece {ws : List IntWire}
    (hs : checkAllSelf ws = true) (hp : checkAllPairOk ws = true)
    (hz : checkAllZPair ws = true) (hm : checkAllMarked ws = true) :
    Piece (wireSet ws) where
  fin := (ws.finite_toSet).image _
  one := by rintro _ ⟨w, hw, rfl⟩; exact checkSelfOk_sound (List.all_eq_true.mp hs w hw)
  both := by
    rintro _ ⟨w1, hw1, rfl⟩ _ ⟨w2, hw2, rfl⟩
    exact ⟨checkPairOk_sound (List.all_eq_true.mp (List.all_eq_true.mp hp w1 hw1) w2 hw2),
           checkZPair_sound (List.all_eq_true.mp (List.all_eq_true.mp hz w1 hw1) w2 hw2)⟩
  real := checkAllMarked_sound hm

lemma wireSet_shearable {ws : List IntWire}
    (hz : checkAllZPair ws = true) (hy : checkAllYPair ws = true) (hx : checkAllXOk ws = true) :
    Shearable 1 (wireSet ws) where
  z := by rintro _ ⟨w1, hw1, rfl⟩ _ ⟨w2, hw2, rfl⟩
          exact checkZPair_sound (List.all_eq_true.mp (List.all_eq_true.mp hz w1 hw1) w2 hw2)
  y := by rintro _ ⟨w1, hw1, rfl⟩ _ ⟨w2, hw2, rfl⟩
          exact checkYPair_sound (List.all_eq_true.mp (List.all_eq_true.mp hy w1 hw1) w2 hw2)
  x := by rintro _ ⟨w, hw, rfl⟩; exact checkXOk_sound (List.all_eq_true.mp hx w hw)

/-! #### 1.6 Z0-flatness and Bounds checkers -/

def checkZ0Flat (w : IntWire) : Bool :=
  (decide (w.cz < 0) && decide (w.dz < 0)) ||
  (decide (0 < w.cz) && decide (0 < w.dz)) ||
  (w.cz == 0 && w.dz == 0 && w.ay == w.cy && w.by_ == w.dy) ||
  (w.cz == 0 && w.dz != 0 && w.ay == w.cy) ||
  (w.dz == 0 && w.cz != 0 && w.by_ == w.dy) ||
  (decide (w.cz * w.dz < 0) &&
    decide (w.dz * (w.cy - w.ay) = w.cz * (w.dy - w.by_)))

def checkAllZ0Flat (ws : List IntWire) : Bool := ws.all checkZ0Flat

lemma checkZ0Flat_sound {w : IntWire} (h : checkZ0Flat w = true) {s : ℝ} (hs : s ∈ J)
    (hz : w.toWire.dst s 2 = 0) : w.toWire.dst s 1 = w.toWire.src s 1 := by
  rw [iw_dst2] at hz
  have hz0 : (1 - s) * (w.cz : ℝ) + s * (w.dz : ℝ) = 0 := by linarith
  rw [iw_dst1, iw_src1]
  suffices (1 - s) * (w.cy : ℝ) + s * (w.dy : ℝ) = (1 - s) * (w.ay : ℝ) + s * (w.by_ : ℝ) by
    rw [this]
  unfold checkZ0Flat at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at h
  rcases h with (((((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | ⟨⟨h1, h2⟩, h3⟩) |
    ⟨⟨h1, h2⟩, h3⟩) | ⟨h1, h2⟩)
  · have h1R : (w.cz : ℝ) < 0 := by exact_mod_cast h1
    have h2R : (w.dz : ℝ) < 0 := by exact_mod_cast h2
    rcases hs.1.eq_or_lt with rfl | hlt <;> nlinarith [hs.2]
  · have h1R : (0 : ℝ) < w.cz := by exact_mod_cast h1
    have h2R : (0 : ℝ) < w.dz := by exact_mod_cast h2
    rcases hs.1.eq_or_lt with rfl | hlt <;> nlinarith [hs.2]
  · rw [h3, h4]
  · have hdz : (w.dz : ℝ) ≠ 0 := by exact_mod_cast h2
    rw [h1, Int.cast_zero, mul_zero, zero_add] at hz0
    have hs0 : s = 0 := (mul_eq_zero.mp hz0).resolve_right hdz
    rw [hs0, h3]; ring
  · have hcz : (w.cz : ℝ) ≠ 0 := by exact_mod_cast h2
    rw [h1, Int.cast_zero, mul_zero, add_zero] at hz0
    have hs1 : s = 1 := by
      have : 1 - s = 0 := (mul_eq_zero.mp hz0).resolve_right hcz
      linarith
    rw [hs1, h3]; ring
  · have hne : (w.dz : ℝ) - w.cz ≠ 0 := by
      intro he
      have : w.dz = w.cz := by exact_mod_cast sub_eq_zero.mp he
      rw [this] at h1
      nlinarith
    have heq : (w.dz : ℝ) * (w.cy - w.ay) = (w.cz : ℝ) * (w.dy - w.by_) := by exact_mod_cast h2
    apply sub_eq_zero.mp
    apply mul_right_cancel₀ hne
    rw [zero_mul]
    linear_combination -(w.cy - w.ay - (w.dy - w.by_) : ℝ) * hz0 + heq

def checkBoundOne (xLo xHi : ℤ) (w : IntWire) : Bool :=
  decide (xLo ≤ w.ax) && decide (w.ax ≤ xHi) &&
  decide (xLo ≤ w.bx) && decide (w.bx ≤ xHi) &&
  decide (xLo ≤ w.cx) && decide (w.cx ≤ xHi) &&
  decide (xLo ≤ w.dx) && decide (w.dx ≤ xHi) &&
  decide (0 ≤ w.ay) && decide (w.ay ≤ 60) &&
  decide (0 ≤ w.by_) && decide (w.by_ ≤ 60) &&
  decide (0 ≤ w.cy) && decide (w.cy ≤ 60) &&
  decide (0 ≤ w.dy) && decide (w.dy ≤ 60) &&
  !((w.cy == 0 || w.cy == 60) && (w.dy == 0 || w.dy == 60)) &&
  (!(w.cy == 0 || w.cy == 60) || ((w.cx == xLo || w.cx == xHi) && w.ax == w.cx && w.ay == w.cy && w.az == 0 && w.cz == 0)) &&
  (!(w.dy == 0 || w.dy == 60) || ((w.dx == xLo || w.dx == xHi) && w.bx == w.dx && w.by_ == w.dy && w.bz == 0 && w.dz == 0)) &&
  (!((w.ax == xLo || w.ax == xHi) && (w.ay == 0 || w.ay == 60)) || (w.ax == w.cx && w.ay == w.cy && w.az == 0 && w.cz == 0)) &&
  (!((w.bx == xLo || w.bx == xHi) && (w.by_ == 0 || w.by_ == 60)) || (w.bx == w.dx && w.by_ == w.dy && w.bz == 0 && w.dz == 0))

def checkAllBounds (xLo xHi : ℤ) (ws : List IntWire) : Bool := ws.all (checkBoundOne xLo xHi)

structure WireBox (xLo xHi : ℝ) (e : Wire) : Prop where
  srcX : ∀ t ∈ J, e.src t 0 ∈ Icc xLo xHi
  dstX : ∀ t ∈ J, e.dst t 0 ∈ Icc xLo xHi
  srcY : ∀ t ∈ J, e.src t 1 ∈ J
  dstY : ∀ t ∈ J, e.dst t 1 ∈ J
  dstEnd : ∀ t ∈ J, EndPt (e.dst t 1) →
    EndPt t ∧ e.src t = e.dst t ∧ e.dst t 2 = 0 ∧ (e.dst t 0 = xLo ∨ e.dst t 0 = xHi)
  srcCorner : ∀ t ∈ J, (e.src t 0 = xLo ∨ e.src t 0 = xHi) → EndPt (e.src t 1) →
    e.src t = e.dst t ∧ e.src t 2 = 0

private lemma mix_eq_lo {a b l : ℝ} {t : ℝ} (ha : l ≤ a) (hb : l ≤ b) (ht : t ∈ J)
    (heq : (1 - t) * a + t * b = l) : (t = 0 ∧ a = l) ∨ (t = 1 ∧ b = l) ∨ (a = l ∧ b = l) := by
  rcases ht.1.eq_or_lt with rfl | ht0
  · left; exact ⟨rfl, by linarith⟩
  rcases ht.2.eq_or_lt with rfl | ht1
  · right; left; exact ⟨rfl, by linarith⟩
  right; right
  have h1 : (1 - t) * (a - l) + t * (b - l) = 0 := by linarith
  exact ⟨by nlinarith, by nlinarith⟩

private lemma mix_eq_hi {a b r : ℝ} {t : ℝ} (ha : a ≤ r) (hb : b ≤ r) (ht : t ∈ J)
    (heq : (1 - t) * a + t * b = r) : (t = 0 ∧ a = r) ∨ (t = 1 ∧ b = r) ∨ (a = r ∧ b = r) := by
  rcases ht.1.eq_or_lt with rfl | ht0
  · left; exact ⟨rfl, by linarith⟩
  rcases ht.2.eq_or_lt with rfl | ht1
  · right; left; exact ⟨rfl, by linarith⟩
  right; right
  have h1 : (1 - t) * (r - a) + t * (r - b) = 0 := by linarith
  exact ⟨by nlinarith, by nlinarith⟩

lemma checkBoundOne_sound {xLo xHi : ℤ} {w : IntWire} (h : checkBoundOne xLo xHi w = true) :
    WireBox (sc xLo) (sc xHi) w.toWire := by
  unfold checkBoundOne at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    Bool.or_eq_false_iff, decide_eq_true_eq, beq_iff_eq, beq_eq_false_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hax1, hax2⟩, hbx1⟩, hbx2⟩, hcx1⟩, hcx2⟩, hdx1⟩, hdx2⟩,
    hay1⟩, hay2⟩, hby1⟩, hby2⟩, hcy1⟩, hcy2⟩, hdy1⟩, hdy2⟩, hnotboth⟩, hcport⟩, hdport⟩, hacorn⟩, hbcorn⟩ := h
  have mkX : ∀ a b : ℤ, xLo ≤ a → a ≤ xHi → xLo ≤ b → b ≤ xHi →
      ∀ t ∈ J, ((1 - t) * (a : ℝ) + t * b) / 60 ∈ Icc (sc xLo) (sc xHi) := by
    intro a b ha1 ha2 hb1 hb2 t ht
    have ha1R : (xLo : ℝ) ≤ a := by exact_mod_cast ha1
    have ha2R : (a : ℝ) ≤ xHi := by exact_mod_cast ha2
    have hb1R : (xLo : ℝ) ≤ b := by exact_mod_cast hb1
    have hb2R : (b : ℝ) ≤ xHi := by exact_mod_cast hb2
    have hm := mix_mem ⟨ha1R, ha2R⟩ ⟨hb1R, hb2R⟩ ht
    exact ⟨by unfold sc; linarith [hm.1], by unfold sc; linarith [hm.2]⟩
  have mkY : ∀ a b : ℤ, 0 ≤ a → a ≤ 60 → 0 ≤ b → b ≤ 60 →
      ∀ t ∈ J, ((1 - t) * (a : ℝ) + t * b) / 60 ∈ J := by
    intro a b ha1 ha2 hb1 hb2 t ht
    have ha1R : (0 : ℝ) ≤ a := by exact_mod_cast ha1
    have ha2R : (a : ℝ) ≤ 60 := by exact_mod_cast ha2
    have hb1R : (0 : ℝ) ≤ b := by exact_mod_cast hb1
    have hb2R : (b : ℝ) ≤ 60 := by exact_mod_cast hb2
    have hm := mix_mem ⟨ha1R, ha2R⟩ ⟨hb1R, hb2R⟩ ht
    exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have ha_eq : w.ax = w.cx → w.ay = w.cy → w.az = 0 → w.cz = 0 →
      w.toWire.src 0 = w.toWire.dst 0 ∧ w.toWire.dst 0 2 = 0 := by
    intro e1 e2 e3 e4
    refine ⟨?_, by rw [iw_dst2, e4]; norm_num⟩
    ext i; fin_cases i
    · change w.toWire.src 0 0 = w.toWire.dst 0 0; rw [iw_src0, iw_dst0, e1]; ring
    · change w.toWire.src 0 1 = w.toWire.dst 0 1; rw [iw_src1, iw_dst1, e2]; ring
    · change w.toWire.src 0 2 = w.toWire.dst 0 2; rw [iw_src2, iw_dst2, e3, e4]; ring
  have hb_eq : w.bx = w.dx → w.by_ = w.dy → w.bz = 0 → w.dz = 0 →
      w.toWire.src 1 = w.toWire.dst 1 ∧ w.toWire.dst 1 2 = 0 := by
    intro e1 e2 e3 e4
    refine ⟨?_, by rw [iw_dst2, e4]; norm_num⟩
    ext i; fin_cases i
    · change w.toWire.src 1 0 = w.toWire.dst 1 0; rw [iw_src0, iw_dst0, e1]; ring
    · change w.toWire.src 1 1 = w.toWire.dst 1 1; rw [iw_src1, iw_dst1, e2]; ring
    · change w.toWire.src 1 2 = w.toWire.dst 1 2; rw [iw_src2, iw_dst2, e3, e4]; ring
  refine ⟨fun t ht => by rw [iw_src0]; exact mkX _ _ hax1 hax2 hbx1 hbx2 t ht,
          fun t ht => by rw [iw_dst0]; exact mkX _ _ hcx1 hcx2 hdx1 hdx2 t ht,
          fun t ht => by rw [iw_src1]; exact mkY _ _ hay1 hay2 hby1 hby2 t ht,
          fun t ht => by rw [iw_dst1]; exact mkY _ _ hcy1 hcy2 hdy1 hdy2 t ht, ?_, ?_⟩
  · intro t ht hend
    rw [iw_dst1] at hend
    have hcyR1 : (0 : ℝ) ≤ w.cy := by exact_mod_cast hcy1
    have hcyR2 : (w.cy : ℝ) ≤ 60 := by exact_mod_cast hcy2
    have hdyR1 : (0 : ℝ) ≤ w.dy := by exact_mod_cast hdy1
    have hdyR2 : (w.dy : ℝ) ≤ 60 := by exact_mod_cast hdy2
    have hcases : (t = 0 ∧ (w.cy = 0 ∨ w.cy = 60)) ∨ (t = 1 ∧ (w.dy = 0 ∨ w.dy = 60)) := by
      rcases hend with h0 | h1
      · have heq : (1 - t) * (w.cy : ℝ) + t * w.dy = 0 := by linarith
        rcases mix_eq_lo hcyR1 hdyR1 ht heq with ⟨rfl, hc0⟩ | ⟨rfl, hd0⟩ | ⟨hc0, hd0⟩
        · exact Or.inl ⟨rfl, Or.inl (by exact_mod_cast hc0)⟩
        · exact Or.inr ⟨rfl, Or.inl (by exact_mod_cast hd0)⟩
        · exfalso
          have hci : w.cy = 0 := by exact_mod_cast hc0
          have hdi : w.dy = 0 := by exact_mod_cast hd0
          rcases hnotboth with ⟨hc, _⟩ | ⟨hd, _⟩
          · exact hc hci
          · exact hd hdi
      · have heq : (1 - t) * (w.cy : ℝ) + t * w.dy = 60 := by linarith
        rcases mix_eq_hi hcyR2 hdyR2 ht heq with ⟨rfl, hc60⟩ | ⟨rfl, hd60⟩ | ⟨hc60, hd60⟩
        · exact Or.inl ⟨rfl, Or.inr (by exact_mod_cast hc60)⟩
        · exact Or.inr ⟨rfl, Or.inr (by exact_mod_cast hd60)⟩
        · exfalso
          have hci : w.cy = 60 := by exact_mod_cast hc60
          have hdi : w.dy = 60 := by exact_mod_cast hd60
          rcases hnotboth with ⟨_, hc⟩ | ⟨_, hd⟩
          · exact hc hci
          · exact hd hdi
    rcases hcases with ⟨rfl, hc⟩ | ⟨rfl, hd⟩
    · rcases hcport with ⟨h1, h2⟩ | ⟨⟨⟨⟨hx, e1⟩, e2⟩, e3⟩, e4⟩
      · exact (hc.elim h1 h2).elim
      · obtain ⟨hsd, hz0⟩ := ha_eq e1 e2 e3 e4
        refine ⟨Or.inl rfl, hsd, hz0, ?_⟩
        rw [iw_dst0]
        rcases hx with rfl | rfl
        · left; unfold sc; ring
        · right; unfold sc; ring
    · rcases hdport with ⟨h1, h2⟩ | ⟨⟨⟨⟨hx, e1⟩, e2⟩, e3⟩, e4⟩
      · exact (hd.elim h1 h2).elim
      · obtain ⟨hsd, hz0⟩ := hb_eq e1 e2 e3 e4
        refine ⟨Or.inr rfl, hsd, hz0, ?_⟩
        rw [iw_dst0]
        rcases hx with rfl | rfl
        · left; unfold sc; ring
        · right; unfold sc; ring
  · intro t ht hx hy
    rw [iw_src0] at hx
    rw [iw_src1] at hy
    have haxR1 : (xLo : ℝ) ≤ w.ax := by exact_mod_cast hax1
    have haxR2 : (w.ax : ℝ) ≤ xHi := by exact_mod_cast hax2
    have hbxR1 : (xLo : ℝ) ≤ w.bx := by exact_mod_cast hbx1
    have hbxR2 : (w.bx : ℝ) ≤ xHi := by exact_mod_cast hbx2
    have hayR1 : (0 : ℝ) ≤ w.ay := by exact_mod_cast hay1
    have hayR2 : (w.ay : ℝ) ≤ 60 := by exact_mod_cast hay2
    have hbyR1 : (0 : ℝ) ≤ w.by_ := by exact_mod_cast hby1
    have hbyR2 : (w.by_ : ℝ) ≤ 60 := by exact_mod_cast hby2
    have cornerA : (w.ax = xLo ∨ w.ax = xHi) → (w.ay = 0 ∨ w.ay = 60) →
        w.ax = w.cx ∧ w.ay = w.cy ∧ w.az = 0 ∧ w.cz = 0 := by
      intro h1 h2
      rcases hacorn with hno | ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩
      · exfalso
        rcases hno with ⟨ha1, ha2⟩ | ⟨hb1, hb2⟩
        · exact h1.elim ha1 ha2
        · exact h2.elim hb1 hb2
      · exact ⟨e1, e2, e3, e4⟩
    have cornerB : (w.bx = xLo ∨ w.bx = xHi) → (w.by_ = 0 ∨ w.by_ = 60) →
        w.bx = w.dx ∧ w.by_ = w.dy ∧ w.bz = 0 ∧ w.dz = 0 := by
      intro h1 h2
      rcases hbcorn with hno | ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩
      · exfalso
        rcases hno with ⟨ha1, ha2⟩ | ⟨hb1, hb2⟩
        · exact h1.elim ha1 ha2
        · exact h2.elim hb1 hb2
      · exact ⟨e1, e2, e3, e4⟩
    have hx_cases : (t = 0 ∧ (w.ax = xLo ∨ w.ax = xHi)) ∨
        (t = 1 ∧ (w.bx = xLo ∨ w.bx = xHi)) ∨
        ((w.ax = xLo ∨ w.ax = xHi) ∧ (w.bx = xLo ∨ w.bx = xHi)) := by
      rcases hx with hlo | hhi
      · unfold sc at hlo
        have heq : (1 - t) * (w.ax : ℝ) + t * w.bx = xLo := by linarith
        rcases mix_eq_lo haxR1 hbxR1 ht heq with ⟨rfl, h0⟩ | ⟨rfl, h0⟩ | ⟨h0, h1⟩
        · exact Or.inl ⟨rfl, Or.inl (by exact_mod_cast h0)⟩
        · exact Or.inr (Or.inl ⟨rfl, Or.inl (by exact_mod_cast h0)⟩)
        · exact Or.inr (Or.inr ⟨Or.inl (by exact_mod_cast h0), Or.inl (by exact_mod_cast h1)⟩)
      · unfold sc at hhi
        have heq : (1 - t) * (w.ax : ℝ) + t * w.bx = xHi := by linarith
        rcases mix_eq_hi haxR2 hbxR2 ht heq with ⟨rfl, h0⟩ | ⟨rfl, h0⟩ | ⟨h0, h1⟩
        · exact Or.inl ⟨rfl, Or.inr (by exact_mod_cast h0)⟩
        · exact Or.inr (Or.inl ⟨rfl, Or.inr (by exact_mod_cast h0)⟩)
        · exact Or.inr (Or.inr ⟨Or.inr (by exact_mod_cast h0), Or.inr (by exact_mod_cast h1)⟩)
    have hy_cases : (t = 0 ∧ (w.ay = 0 ∨ w.ay = 60)) ∨
        (t = 1 ∧ (w.by_ = 0 ∨ w.by_ = 60)) ∨
        ((w.ay = 0 ∨ w.ay = 60) ∧ (w.by_ = 0 ∨ w.by_ = 60)) := by
      rcases hy with hlo | hhi
      · have heq : (1 - t) * (w.ay : ℝ) + t * w.by_ = 0 := by linarith
        rcases mix_eq_lo hayR1 hbyR1 ht heq with ⟨rfl, h0⟩ | ⟨rfl, h0⟩ | ⟨h0, h1⟩
        · exact Or.inl ⟨rfl, Or.inl (by exact_mod_cast h0)⟩
        · exact Or.inr (Or.inl ⟨rfl, Or.inl (by exact_mod_cast h0)⟩)
        · exact Or.inr (Or.inr ⟨Or.inl (by exact_mod_cast h0), Or.inl (by exact_mod_cast h1)⟩)
      · have heq : (1 - t) * (w.ay : ℝ) + t * w.by_ = 60 := by linarith
        rcases mix_eq_hi hayR2 hbyR2 ht heq with ⟨rfl, h0⟩ | ⟨rfl, h0⟩ | ⟨h0, h1⟩
        · exact Or.inl ⟨rfl, Or.inr (by exact_mod_cast h0)⟩
        · exact Or.inr (Or.inl ⟨rfl, Or.inr (by exact_mod_cast h0)⟩)
        · exact Or.inr (Or.inr ⟨Or.inr (by exact_mod_cast h0), Or.inr (by exact_mod_cast h1)⟩)
    rcases hx_cases with ⟨rfl, ha1⟩ | ⟨rfl, hb1⟩ | ⟨ha1, hb1⟩
    · have ha2 : w.ay = 0 ∨ w.ay = 60 := by
        rcases hy_cases with ⟨_, h0⟩ | ⟨h1, _⟩ | ⟨h0, _⟩
        · exact h0
        · norm_num at h1
        · exact h0
      obtain ⟨e1, e2, e3, e4⟩ := cornerA ha1 ha2
      obtain ⟨hsd, hz0⟩ := ha_eq e1 e2 e3 e4
      exact ⟨hsd, by rw [hsd]; exact hz0⟩
    · have hb2 : w.by_ = 0 ∨ w.by_ = 60 := by
        rcases hy_cases with ⟨h0, _⟩ | ⟨_, h1⟩ | ⟨_, h1⟩
        · norm_num at h0
        · exact h1
        · exact h1
      obtain ⟨e1, e2, e3, e4⟩ := cornerB hb1 hb2
      obtain ⟨hsd, hz0⟩ := hb_eq e1 e2 e3 e4
      exact ⟨hsd, by rw [hsd]; exact hz0⟩
    · rcases hy_cases with ⟨rfl, ha2⟩ | ⟨rfl, hb2⟩ | ⟨ha2, hb2⟩
      · obtain ⟨e1, e2, e3, e4⟩ := cornerA ha1 ha2
        obtain ⟨hsd, hz0⟩ := ha_eq e1 e2 e3 e4
        exact ⟨hsd, by rw [hsd]; exact hz0⟩
      · obtain ⟨e1, e2, e3, e4⟩ := cornerB hb1 hb2
        obtain ⟨hsd, hz0⟩ := hb_eq e1 e2 e3 e4
        exact ⟨hsd, by rw [hsd]; exact hz0⟩
      · obtain ⟨e1, e2, e3, e4⟩ := cornerA ha1 ha2
        obtain ⟨f1, f2, f3, f4⟩ := cornerB hb1 hb2
        refine ⟨?_, by rw [iw_src2, e3, f3]; norm_num⟩
        ext i; fin_cases i
        · change w.toWire.src t 0 = w.toWire.dst t 0; rw [iw_src0, iw_dst0, e1, f1]
        · change w.toWire.src t 1 = w.toWire.dst t 1; rw [iw_src1, iw_dst1, e2, f2]
        · change w.toWire.src t 2 = w.toWire.dst t 2; rw [iw_src2, iw_dst2, e3, e4, f3, f4]

/-! #### 1.7 The three concrete gadgets + decide certificates! -/

def mkPolyInt (src dst : List (ℤ × ℤ × ℤ)) (marks : List (ℕ × ℤ × ℤ × ℤ × ℤ)) : List IntWire :=
  let rec go : ℕ → List (ℤ × ℤ × ℤ) → List (ℤ × ℤ × ℤ) → List IntWire
    | i, a :: a' :: as, c :: c' :: cs =>
      let mk := (marks.find? (fun p => p.1 == i)).map (fun p => p.2)
      ⟨a.1, a.2.1, a.2.2, a'.1, a'.2.1, a'.2.2, c.1, c.2.1, c.2.2, c'.1, c'.2.1, c'.2.2, mk⟩ ::
        go (i + 1) (a' :: as) (c' :: cs)
    | _, _, _ => []
  go 0 src dst

-- Gadget 1: LEFT R2-CANCEL (16 wires, x in [0, 5/2], 0 crossings)
def g1L1Src : List (ℤ × ℤ × ℤ) :=
  [(0,60,0), (0,40,-60), (60,20,-60), (60,0,0), (78,0,-60), (96,30,-60), (114,30,-60), (132,60,-60), (150,60,0)]
def g1L1Dst : List (ℤ × ℤ × ℤ) :=
  [(0,60,0), (0,55,-60), (60,56,-60), (60,36,-60), (78,36,-60), (96,45,-60), (114,45,-60), (132,57,-60), (150,60,0)]
def g1L2Src : List (ℤ × ℤ × ℤ) := g1L1Src.map fun p => (p.1, 60 - p.2.1, -p.2.2)
def g1L2Dst : List (ℤ × ℤ × ℤ) := g1L1Dst.map fun p => (p.1, 60 - p.2.1, -p.2.2)
def g1Int : List IntWire := mkPolyInt g1L1Src g1L1Dst [] ++ mkPolyInt g1L2Src g1L2Dst []

-- Gadget 2: RIGHT A-MOVE after Stage 1 (23 wires, x in [21/10, 5], 2 crossings)
def g2B1Src : List (ℤ × ℤ × ℤ) :=
  [(126,60,0), (144,60,-60), (162,30,-60), (180,30,-60), (198,0,-60), (216,0,0), (240,0,0),
   (240,12,-60), (300,24,-60), (300,36,60), (240,48,60), (240,60,0), (216,60,0),
   (198,60,60), (180,30,60), (162,30,60), (144,0,60), (126,0,0)]
def g2B1Dst : List (ℤ × ℤ × ℤ) :=
  [(126,60,0), (144,57,-60), (162,45,-60), (180,45,-60), (198,42,-60), (216,42,-60), (240,42,-60),
   (240,54,-60), (300,33,-60), (300,27,60), (258,12,75), (258,24,75), (234,24,75),
   (198,18,60), (180,15,60), (162,15,60), (144,3,60), (126,0,0)]
def g2B2Src : List (ℤ × ℤ × ℤ) :=
  [(300,60,0), (300,48,-60), (240,36,-60), (240,30,0), (240,24,60), (300,12,60), (300,0,0)]
def g2B2Dst : List (ℤ × ℤ × ℤ) :=
  [(300,60,0), (300,57,-60), (240,36,-45), (240,30,0), (240,12,60), (300,3,60), (300,0,0)]
def g2Int : List IntWire :=
  mkPolyInt g2B1Src g2B1Dst [(7, 3, 7, -6, 7), (11, 3, 4, 1, 3)] ++
  mkPolyInt g2B2Src g2B2Dst [(1, 4, 7, -1, 1), (3, 1, 3, 5, 4)]

-- Gadget 3: ADJACENT A-MOVE (19 wires, x in [0, 5], 2 crossings)
def g3A1Src : List (ℤ × ℤ × ℤ) :=
  [(0,60,0), (0,40,-60), (60,20,-60), (60,0,0), (240,0,0), (240,12,-60), (300,24,-60),
   (300,36,60), (240,48,60), (240,60,0), (60,60,0), (60,40,60), (0,20,60), (0,0,0)]
def g3A1Dst : List (ℤ × ℤ × ℤ) :=
  [(0,60,0), (0,55,-60), (60,50,-45), (60,48,-60), (240,42,-60), (240,54,-60), (300,33,-60),
   (300,27,60), (258,12,75), (258,24,75), (78,24,75), (78,4,75), (0,5,60), (0,0,0)]
def g3Int : List IntWire :=
  mkPolyInt g3A1Src g3A1Dst [(5, 3, 7, -6, 7), (9, 1, 10, 1, 3)] ++
  mkPolyInt g2B2Src g2B2Dst [(1, 4, 7, -1, 1), (3, 1, 3, 5, 4)]

lemma g1_self : checkAllSelf g1Int = true := by decide
lemma g1_xok : checkAllXOk g1Int = true := by decide
set_option maxHeartbeats 800000 in
lemma g1_pair : checkAllPairOk g1Int = true := by decide
set_option maxHeartbeats 800000 in
lemma g1_zpair : checkAllZPair g1Int = true := by decide
set_option maxHeartbeats 800000 in
lemma g1_ypair : checkAllYPair g1Int = true := by decide
set_option maxHeartbeats 800000 in
lemma g1_marked : checkAllMarked g1Int = true := by decide
lemma g1_z0flat : checkAllZ0Flat g1Int = true := by decide
lemma g1_bounds : checkAllBounds 0 150 g1Int = true := by decide

lemma g2_self : checkAllSelf g2Int = true := by decide
lemma g2_xok : checkAllXOk g2Int = true := by decide
set_option maxHeartbeats 800000 in
lemma g2_pair : checkAllPairOk g2Int = true := by decide
set_option maxHeartbeats 800000 in
lemma g2_zpair : checkAllZPair g2Int = true := by decide
set_option maxHeartbeats 800000 in
lemma g2_ypair : checkAllYPair g2Int = true := by decide
set_option maxHeartbeats 800000 in
lemma g2_marked : checkAllMarked g2Int = true := by decide
lemma g2_z0flat : checkAllZ0Flat g2Int = true := by decide
lemma g2_bounds : checkAllBounds 126 300 g2Int = true := by decide

lemma g3_self : checkAllSelf g3Int = true := by decide
lemma g3_xok : checkAllXOk g3Int = true := by decide
set_option maxHeartbeats 800000 in
lemma g3_pair : checkAllPairOk g3Int = true := by decide
set_option maxHeartbeats 800000 in
lemma g3_zpair : checkAllZPair g3Int = true := by decide
set_option maxHeartbeats 800000 in
lemma g3_ypair : checkAllYPair g3Int = true := by decide
set_option maxHeartbeats 800000 in
lemma g3_marked : checkAllMarked g3Int = true := by decide
lemma g3_z0flat : checkAllZ0Flat g3Int = true := by decide
lemma g3_bounds : checkAllBounds 0 300 g3Int = true := by decide

end H3Work

end

open Set Function Topology OMA.S_arxiv_2407_00238 Pretzel H3Work

noncomputable section

namespace H3Stage

/-! ### Part 2: Stretched gadgets and separation from columns and modified shell -/

def gStretch (x0 σ : ℝ) (hσ : σ ≠ 0) : Stretch :=
  ⟨x0, 0, 1, σ, one_ne_zero, hσ⟩

lemma gStretch_place (x0 σ : ℝ) (hσ : σ ≠ 0) (p : Space) :
    (gStretch x0 σ hσ).place p = cart (x0 + p 0) (p 1) (σ * p 2) := by
  simp only [gStretch, Stretch.place, zero_add, one_mul]

lemma gStretch_src0 (x0 σ : ℝ) (hσ : σ ≠ 0) (e : Wire) (t : ℝ) :
    ((gStretch x0 σ hσ).wire e).src t 0 = x0 + e.src t 0 := by
  rw [Stretch.src, gStretch_place, cart0]

lemma gStretch_src1 (x0 σ : ℝ) (hσ : σ ≠ 0) (e : Wire) (t : ℝ) :
    ((gStretch x0 σ hσ).wire e).src t 1 = e.src t 1 := by
  rw [Stretch.src, gStretch_place, cart1]

lemma gStretch_src2 (x0 σ : ℝ) (hσ : σ ≠ 0) (e : Wire) (t : ℝ) :
    ((gStretch x0 σ hσ).wire e).src t 2 = σ * e.src t 2 := by
  rw [Stretch.src, gStretch_place, cart2]

lemma gStretch_dst0 (x0 σ : ℝ) (hσ : σ ≠ 0) (e : Wire) (t : ℝ) :
    ((gStretch x0 σ hσ).wire e).dst t 0 = x0 + e.dst t 0 := by
  rw [Stretch.dst, gStretch_place, cart0]

lemma gStretch_dst1 (x0 σ : ℝ) (hσ : σ ≠ 0) (e : Wire) (t : ℝ) :
    ((gStretch x0 σ hσ).wire e).dst t 1 = e.dst t 1 := by
  rw [Stretch.dst, gStretch_place, cart1]

lemma gStretch_dst2 (x0 σ : ℝ) (hσ : σ ≠ 0) (e : Wire) (t : ℝ) :
    ((gStretch x0 σ hσ).wire e).dst t 2 = σ * e.dst t 2 := by
  rw [Stretch.dst, gStretch_place, cart2]

lemma sign_ne {σ : ℝ} (hs : Sign σ) : σ ≠ 0 := by
  rcases hs with rfl | rfl <;> norm_num

lemma sign_sq {σ : ℝ} (hs : Sign σ) : σ * σ = 1 := by
  rcases hs with rfl | rfl <;> norm_num

lemma gStretch_shearable {E : Set Wire} {x0 σ : ℝ} (hs : Sign σ) (h : Shearable 1 E) :
    Shearable σ ((gStretch x0 σ (sign_ne hs)).pack E) where
  z := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨f, hf, rfl⟩ s hst t htt hp
    rw [Stretch.src, Stretch.src, Stretch.proj] at hp
    simp only [gStretch_src2, gStretch_dst2, ← mul_sub, h.z e he f hf s hst t htt hp]
  y := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨f, hf, rfl⟩ s hst t htt hx hz
    rw [gStretch_src0, gStretch_src0, add_right_inj] at hx
    rw [gStretch_dst2, gStretch_dst2] at hz
    have hz' : e.dst s 2 = f.dst t 2 := mul_left_cancel₀ (sign_ne hs) hz
    simp only [gStretch_dst1, gStretch_src1]
    exact h.y e he f hf s hst t htt hx hz'
  x := by
    rintro _ ⟨e, he, rfl⟩ t ht
    rw [gStretch_dst0, gStretch_src0, gStretch_dst2, ← mul_assoc, sign_sq hs, one_mul]
    have hx := h.x e he t ht
    rw [one_mul] at hx
    linarith

def Z0Flat (e : Wire) : Prop :=
  ∀ s ∈ J, e.dst s 2 = 0 → e.dst s 1 = e.src s 1

lemma gStretch_z0flat {e : Wire} {x0 σ : ℝ} (hσ : σ ≠ 0) (h : Z0Flat e) :
    Z0Flat ((gStretch x0 σ hσ).wire e) := by
  intro s hs hz
  rw [gStretch_dst2] at hz
  rw [gStretch_dst1, gStretch_src1]
  exact h s hs ((mul_eq_zero.mp hz).resolve_left hσ)

lemma gStretch_box {e : Wire} {a b x0 σ : ℝ} (hσ : σ ≠ 0) (h : WireBox a b e) :
    WireBox (x0 + a) (x0 + b) ((gStretch x0 σ hσ).wire e) where
  srcX t ht := by
    rw [gStretch_src0]
    exact ⟨add_le_add_right (h.srcX t ht).1 _, add_le_add_right (h.srcX t ht).2 _⟩
  dstX t ht := by
    rw [gStretch_dst0]
    exact ⟨add_le_add_right (h.dstX t ht).1 _, add_le_add_right (h.dstX t ht).2 _⟩
  srcY t ht := by rw [gStretch_src1]; exact h.srcY t ht
  dstY t ht := by rw [gStretch_dst1]; exact h.dstY t ht
  dstEnd t ht hend := by
    rw [gStretch_dst1] at hend
    obtain ⟨he, hsd, hz, hx⟩ := h.dstEnd t ht hend
    refine ⟨he, ?_, ?_, ?_⟩
    · rw [Stretch.src, Stretch.dst, hsd]
    · rw [gStretch_dst2, hz, mul_zero]
    · rw [gStretch_dst0]
      exact hx.imp (fun h1 => by rw [h1]) (fun h1 => by rw [h1])
  srcCorner t ht hx hy := by
    rw [gStretch_src0] at hx
    rw [gStretch_src1] at hy
    have hx' : e.src t 0 = a ∨ e.src t 0 = b :=
      hx.imp (fun h1 => by linarith) (fun h1 => by linarith)
    obtain ⟨hsd, hz⟩ := h.srcCorner t ht hx' hy
    exact ⟨by rw [Stretch.src, Stretch.dst, hsd], by rw [gStretch_src2, hz, mul_zero]⟩

lemma box_col_sep {a b σ : ℝ} {j : ℕ} {s : Strip} {e f : Wire}
    (he : WireBox a b e) (hs : Allowed σ s) (hf : f ∈ column j s)
    (hgap : 4 * (j : ℝ) + 2 < a ∨ b < 4 * (j : ℝ)) :
    Match e f ∧ yPair e f := by
  have hneX : ∀ p q : Space, p 0 ∈ Icc a b → q 0 ∈ Icc (4 * (j : ℝ)) (4 * (j : ℝ) + 2) → p 0 ≠ q 0 := by
    intro p q hp hq
    rcases hgap with h | h
    · exact (hq.2.trans_lt (h.trans_le hp.1)).ne'
    · exact (hp.2.trans_lt (h.trans_le hq.1)).ne
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro u hu v hv hp
    exact (hneX _ _ (he.dstX u hu) (column_loc hs hf hv).2.1 hp.1).elim
  · intro u hu v hv hp
    exact (hneX _ _ (he.srcX u hu) (column_loc hs hf hv).1.1 hp.1).elim
  · intro u hu v hv hx _
    exact (hneX _ _ (he.srcX u hu) (column_loc hs hf hv).1.1 hx).elim

lemma box_box_sep {a1 b1 a2 b2 : ℝ} {e f : Wire}
    (he : WireBox a1 b1 e) (hf : WireBox a2 b2 f) (hgap : b1 < a2) :
    Match e f ∧ yPair e f := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro u hu v hv hp
    exact (((he.dstX u hu).2.trans_lt (hgap.trans_le (hf.dstX v hv).1)).ne hp.1).elim
  · intro u hu v hv hp
    exact (((he.srcX u hu).2.trans_lt (hgap.trans_le (hf.srcX v hv).1)).ne hp.1).elim
  · intro u hu v hv hx _
    exact (((he.srcX u hu).2.trans_lt (hgap.trans_le (hf.srcX v hv).1)).ne hx).elim

def hseg (x1 x2 : ℝ) (h : Bool) : Wire :=
  straight (dot x1 (bit h) 0) (dot x2 (bit h) 0)

lemma hseg_x (x1 x2 : ℝ) (h : Bool) (t : ℝ) :
    (hseg x1 x2 h).dst t 0 = (1 - t) * x1 + t * x2 := rfl

lemma hseg_y (x1 x2 : ℝ) (h : Bool) (t : ℝ) :
    (hseg x1 x2 h).dst t 1 = bit h := by
  change (1 - t) * bit h + t * bit h = _; ring

lemma hseg_z (x1 x2 : ℝ) (h : Bool) (t : ℝ) :
    (hseg x1 x2 h).dst t 2 = 0 := by
  change (1 - t) * 0 + t * 0 = 0; ring

lemma flat_hseg {x1 x2 : ℝ} (hlt : x1 < x2) (h : Bool) : Flat (hseg x1 x2 h) :=
  ⟨rfl, rfl, hseg_z x1 x2 h, Or.inl hlt.ne⟩

def FlatAway (a b : ℝ) (f : Wire) : Prop :=
  Flat f ∧ ∀ t ∈ J, f.dst t 1 ∈ J →
    EndPt (f.dst t 1) ∧ (f.dst t 0 ≤ a ∨ b ≤ f.dst t 0) ∧
    ((f.dst t 0 = a ∨ f.dst t 0 = b) → EndPt t)

lemma flatAway_lid (a b : ℝ) (n : ℕ) (h : Bool) : FlatAway a b (lid n h) := by
  refine ⟨row_flat (lid_mem n h), fun t _ hy => ?_⟩
  rw [lid_y] at hy
  cases h <;> norm_num [J, farY] at hy

lemma flatAway_side {a b : ℝ} {n : ℕ} (ha : 0 ≤ a) (hb : b ≤ lane n true) (h c : Bool) :
    FlatAway a b (side n h c) := by
  refine ⟨row_flat (side_mem n h c), fun t ht hy => ?_⟩
  have ht1 : t = 1 := by
    rw [side_y] at hy
    cases h <;> norm_num [J, farY, bit] at hy <;> linarith [ht.2]
  refine ⟨?_, ?_, fun _ => Or.inr ht1⟩
  · rw [side_y, ht1]; cases h <;> simp [EndPt, bit]
  · rw [side_x]; cases c
    · left; exact ha
    · right; exact hb

lemma flatAway_hseg {a b x1 x2 : ℝ} (hab : a < b) (hx : x1 < x2)
    (hsep : x2 ≤ a ∨ b ≤ x1) (h : Bool) : FlatAway a b (hseg x1 x2 h) := by
  refine ⟨flat_hseg hx h, fun t ht _ => ?_⟩
  refine ⟨by rw [hseg_y]; cases h <;> simp [EndPt, bit], ?_, ?_⟩
  · rw [hseg_x]
    have hm := mix_mem (l := x1) (r := x2) ⟨le_rfl, hx.le⟩ ⟨hx.le, le_rfl⟩ ht
    rcases hsep with h1 | h1
    · left; linarith [hm.2]
    · right; linarith [hm.1]
  · rw [hseg_x]
    have hm := mix_mem (l := x1) (r := x2) ⟨le_rfl, hx.le⟩ ⟨hx.le, le_rfl⟩ ht
    intro h0
    rcases hsep with h1 | h1
    · rcases h0 with he | he
      · right; nlinarith [ht.2, hm.2]
      · linarith [hm.2]
    · rcases h0 with he | he
      · linarith [hm.1]
      · left; nlinarith [ht.1, hm.1]

lemma bridge_eq_hseg (i : ℕ) (h : Bool) :
    bridge i h = hseg (4 * (i : ℝ) + 1) (4 * (i : ℝ) + 4) h := by
  unfold bridge hseg rim straight lane
  simp only [if_true, Bool.false_eq_true, if_false, Nat.cast_add, Nat.cast_one]
  congr 2; ring

lemma flatAway_bridge {a b : ℝ} {i : ℕ} (hab : a < b)
    (hsep : 4 * (i : ℝ) + 4 ≤ a ∨ b ≤ 4 * (i : ℝ) + 1) (h : Bool) :
    FlatAway a b (bridge i h) := by
  rw [bridge_eq_hseg]
  exact flatAway_hseg hab (by linarith) hsep h

lemma box_flat_sep {a b : ℝ} {e f : Wire} (hb : WireBox a b e) (hz : Z0Flat e)
    (hf : FlatAway a b f) : Match e f ∧ yPair e f := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro s hs t ht hp
    have hfy : f.dst t 1 ∈ J := hp.2 ▸ hb.dstY s hs
    obtain ⟨hfyEnd, _, hfEnd⟩ := hf.2 t ht hfy
    have heyEnd : EndPt (e.dst s 1) := hp.2.symm ▸ hfyEnd
    obtain ⟨hsEnd, _, hez, hex⟩ := hb.dstEnd s hs heyEnd
    have hfx : f.dst t 0 = a ∨ f.dst t 0 = b := hp.1 ▸ hex
    exact Or.inr (Or.inl ⟨hsEnd, hfEnd hfx, space_eq hp (hez.trans (hf.1.2.2.1 t).symm)⟩)
  · intro s hs t ht hp
    rw [hf.1.2.1] at hp
    have hfy : f.dst t 1 ∈ J := hp.2 ▸ hb.srcY s hs
    obtain ⟨hfyEnd, hfxOut, _⟩ := hf.2 t ht hfy
    have heyEnd : EndPt (e.src s 1) := hp.2.symm ▸ hfyEnd
    have hexB := hb.srcX s hs
    have hex : e.src s 0 = a ∨ e.src s 0 = b := by
      rcases hfxOut with h1 | h1
      · left; linarith [hp.1, hexB.1]
      · right; linarith [hp.1, hexB.2]
    obtain ⟨hsd, _⟩ := hb.srcCorner s hs hex heyEnd
    rw [hsd, hf.1.2.1, sub_self, sub_self]
  · intro s hs t _ _ hpz
    rw [hf.1.2.2.1 t] at hpz
    rw [hz s hs hpz, hf.1.2.1, sub_self, sub_self]

/-! ### Part 3: Composition of Moves, Pullback of Wires, Vertical Rotation, and Stage 1 -/

lemma cart_eq {x1 y1 z1 x2 y2 z2 : ℝ} (h0 : x1 = x2) (h1 : y1 = y2) (h2 : z1 = z2) :
    cart x1 y1 z1 = cart x2 y2 z2 := by rw [h0, h1, h2]

def movesTrans (G1 G2 : unitInterval → (Space ≃ₜ Space)) (τ : unitInterval) : Space ≃ₜ Space :=
  (G1 τ).trans (G2 τ)

lemma moves_trans {G1 G2 : unitInterval → (Space ≃ₜ Space)} (h1 : Moves G1) (h2 : Moves G2) :
    Moves (movesTrans G1 G2) := by
  refine ⟨?_, ?_, ?_⟩
  · have hA : Continuous (fun tx : unitInterval × Space => (tx.1, G1 tx.1 tx.2)) :=
      continuous_fst.prodMk h1.1
    exact h2.1.comp hA
  · have hB : Continuous (fun tx : unitInterval × Space => (tx.1, (G2 tx.1).symm tx.2)) :=
      continuous_fst.prodMk h2.2.1
    exact h1.2.1.comp hB
  · intro x; change G2 0 (G1 0 x) = x; rw [h1.2.2, h2.2.2]

def mkShearZ (f : ℝ → ℝ → ℝ) (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (τ : unitInterval) : Space ≃ₜ Space where
  toFun p := cart (p 0) (p 1) (p 2 + τ.val * f (p 0) (p 1))
  invFun p := cart (p 0) (p 1) (p 2 - τ.val * f (p 0) (p 1))
  left_inv p := by simp only [cart0, cart1, cart2, add_sub_cancel_right, cart_eta]
  right_inv p := by simp only [cart0, cart1, cart2, sub_add_cancel, cart_eta]
  continuous_toFun := by
    have h := continuous_pi_iff.mp (continuous_id : Continuous (id : Space → Space))
    exact cont_cart (h 0) (h 1) ((h 2).add (continuous_const.mul (hf.comp ((h 0).prodMk (h 1)))))
  continuous_invFun := by
    have h := continuous_pi_iff.mp (continuous_id : Continuous (id : Space → Space))
    exact cont_cart (h 0) (h 1) ((h 2).sub (continuous_const.mul (hf.comp ((h 0).prodMk (h 1)))))

lemma mkShearZ_moves (f : ℝ → ℝ → ℝ) (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) :
    Moves (mkShearZ f hf) := by
  have ht : Continuous (fun tx : unitInterval × Space => tx.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hp := continuous_pi_iff.mp (continuous_snd : Continuous fun tx : unitInterval × Space => tx.2)
  refine ⟨cont_cart (hp 0) (hp 1) ((hp 2).add (ht.mul (hf.comp ((hp 0).prodMk (hp 1))))),
          cont_cart (hp 0) (hp 1) ((hp 2).sub (ht.mul (hf.comp ((hp 0).prodMk (hp 1))))),
          fun x => by change cart (x 0) (x 1) (x 2 + 0 * f (x 0) (x 1)) = x; simp [cart_eta]⟩

def mkShearY (f : ℝ → ℝ → ℝ) (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (τ : unitInterval) : Space ≃ₜ Space where
  toFun p := cart (p 0) (p 1 + τ.val * f (p 0) (p 2)) (p 2)
  invFun p := cart (p 0) (p 1 - τ.val * f (p 0) (p 2)) (p 2)
  left_inv p := by simp only [cart0, cart1, cart2, add_sub_cancel_right, cart_eta]
  right_inv p := by simp only [cart0, cart1, cart2, sub_add_cancel, cart_eta]
  continuous_toFun := by
    have h := continuous_pi_iff.mp (continuous_id : Continuous (id : Space → Space))
    exact cont_cart (h 0) ((h 1).add (continuous_const.mul (hf.comp ((h 0).prodMk (h 2))))) (h 2)
  continuous_invFun := by
    have h := continuous_pi_iff.mp (continuous_id : Continuous (id : Space → Space))
    exact cont_cart (h 0) ((h 1).sub (continuous_const.mul (hf.comp ((h 0).prodMk (h 2))))) (h 2)

lemma mkShearY_moves (f : ℝ → ℝ → ℝ) (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) :
    Moves (mkShearY f hf) := by
  have ht : Continuous (fun tx : unitInterval × Space => tx.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hp := continuous_pi_iff.mp (continuous_snd : Continuous fun tx : unitInterval × Space => tx.2)
  refine ⟨cont_cart (hp 0) ((hp 1).add (ht.mul (hf.comp ((hp 0).prodMk (hp 2))))) (hp 2),
          cont_cart (hp 0) ((hp 1).sub (ht.mul (hf.comp ((hp 0).prodMk (hp 2))))) (hp 2),
          fun x => by change cart (x 0) (x 1 + 0 * f (x 0) (x 2)) (x 2) = x; simp [cart_eta]⟩

def mkShearX (f : ℝ → ℝ → ℝ) (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (τ : unitInterval) : Space ≃ₜ Space where
  toFun p := cart (p 0 + τ.val * f (p 1) (p 2)) (p 1) (p 2)
  invFun p := cart (p 0 - τ.val * f (p 1) (p 2)) (p 1) (p 2)
  left_inv p := by simp only [cart0, cart1, cart2, add_sub_cancel_right, cart_eta]
  right_inv p := by simp only [cart0, cart1, cart2, sub_add_cancel, cart_eta]
  continuous_toFun := by
    have h := continuous_pi_iff.mp (continuous_id : Continuous (id : Space → Space))
    exact cont_cart ((h 0).add (continuous_const.mul (hf.comp ((h 1).prodMk (h 2))))) (h 1) (h 2)
  continuous_invFun := by
    have h := continuous_pi_iff.mp (continuous_id : Continuous (id : Space → Space))
    exact cont_cart ((h 0).sub (continuous_const.mul (hf.comp ((h 1).prodMk (h 2))))) (h 1) (h 2)

lemma mkShearX_moves (f : ℝ → ℝ → ℝ) (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) :
    Moves (mkShearX f hf) := by
  have ht : Continuous (fun tx : unitInterval × Space => tx.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hp := continuous_pi_iff.mp (continuous_snd : Continuous fun tx : unitInterval × Space => tx.2)
  refine ⟨cont_cart ((hp 0).add (ht.mul (hf.comp ((hp 1).prodMk (hp 2))))) (hp 1) (hp 2),
          cont_cart ((hp 0).sub (ht.mul (hf.comp ((hp 1).prodMk (hp 2))))) (hp 1) (hp 2),
          fun x => by change cart (x 0 + 0 * f (x 1) (x 2)) (x 1) (x 2) = x; simp [cart_eta]⟩

/-! #### 3.1 Pulling wires back along a piecewise-affine homeomorphism -/

def pullNode (H : Space ≃ₜ Space) (v : Node) : Node := ⟨H.symm v.src, v.dst⟩
def pullWire (H : Space ≃ₜ Space) (e : Wire) : Wire := ⟨pullNode H e.a, pullNode H e.b, e.marks⟩
def pullSet (H : Space ≃ₜ Space) (E : Set Wire) : Set Wire := pullWire H '' E
def pushInk {C : Type} (H : Space ≃ₜ Space) (A : Ink C) : Ink C := ⟨A.dir ∘ pullWire H, A.k⟩

def AffineOn (H : Space ≃ₜ Space) (E : Set Wire) : Prop :=
  ∀ e ∈ E, ∀ t ∈ J, H.symm (e.src t) = (pullWire H e).src t

lemma pullWire_dst (H : Space ≃ₜ Space) (e : Wire) : (pullWire H e).dst = e.dst := rfl
lemma pullWire_marks (H : Space ≃ₜ Space) (e : Wire) : (pullWire H e).marks = e.marks := rfl
lemma pullWire_hit (H : Space ≃ₜ Space) (e : Wire) (t : ℝ) : (pullWire H e).hit t ↔ e.hit t := Iff.rfl
lemma pullWire_stop (H : Space ≃ₜ Space) (e : Wire) (t : ℝ) : (pullWire H e).stop t ↔ e.stop t := Iff.rfl

lemma pullSet_drawing {H : Space ≃ₜ Space} {E : Set Wire} (hd : Drawing E) :
    Drawing (pullSet H E) where
  fin := hd.fin.image _
  one := by rintro _ ⟨e, he, rfl⟩; exact hd.one e he
  two := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨f, hf, rfl⟩ s hs t ht hp
    rcases hd.two e he f hf s hs t ht hp with ⟨rfl, rfl⟩ | h2 | h3
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  real := by
    rintro _ ⟨e, he, rfl⟩ t ht
    obtain ⟨f, hf, u, hu, hp, hne⟩ := hd.real e he t ht
    exact ⟨pullWire H f, mem_image_of_mem _ hf, u, hu, hp, hne⟩

lemma pullSet_trace {H : Space ≃ₜ Space} {E : Set Wire} (ha : AffineOn H E) :
    traceSet (pullSet H E) = H.symm '' traceSet E := by
  ext x
  rw [traceSet_iff]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, t, ht, rfl⟩
    exact ⟨e.src t, traceSet_iff.mpr ⟨e, he, t, ht, rfl⟩, ha e he t ht⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨e, he, t, ht, rfl⟩ := traceSet_iff.mp hy
    exact ⟨pullWire H e, mem_image_of_mem _ he, t, ht, (ha e he t ht).symm⟩

lemma pullSet_lifts {H1 H2 : Space ≃ₜ Space} {E : Set Wire}
    (ha : AffineOn H1 E) (hl : Lifts H2 E) :
    Lifts (H1.trans H2) (pullSet H1 E) := by
  rintro _ ⟨e, he, rfl⟩ t ht
  change H2 (H1 ((pullWire H1 e).src t)) = e.dst t
  rw [← ha e he t ht, H1.apply_symm_apply, hl e he t ht]

lemma pullSet_traffic {C : Type} {H : Space ≃ₜ Space} {A : Ink C} {E : Set Wire}
    (ht : Traffic A (pullSet H E)) : Traffic (pushInk H A) E where
  step e he f hf heq := ht.step (pullWire H e) (mem_image_of_mem _ he) (pullWire H f) (mem_image_of_mem _ hf) (congrArg (pullNode H) heq)
  tip e he := ht.tip (pullWire H e) (mem_image_of_mem _ he)
  turn e he f hf := ht.turn (pullWire H e) (mem_image_of_mem _ he) (pullWire H f) (mem_image_of_mem _ hf)
  run e he := ht.run (pullWire H e) (mem_image_of_mem _ he)

lemma pullSet_seen {C : Type} {H : Space ≃ₜ Space} {A : Ink C} {E : Set Wire} :
    A.seen (pullSet H E) = (pushInk H A).seen E := by
  ext c
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, t, ht, b, hb⟩
    exact ⟨e, he, t, ht, b, hb⟩
  · rintro ⟨e, he, t, ht, b, hb⟩
    exact ⟨pullWire H e, mem_image_of_mem _ he, t, ht, b, hb⟩

lemma pullSet_atN {C : Type} (H : Space ≃ₜ Space) (A : Ink C) (v : Node) :
    (pushInk H A).atN v = A.atN (pullNode H v) := rfl

lemma pullSet_follows_iff {n : ℕ} {P : PolygonalLink n} {C : Type} {H : Space ≃ₜ Space}
    {A : Ink C} {E : Set Wire} (hf : Flow P A (pullSet H E)) {e : Wire} (he : e ∈ E) :
    follows P (H.symm e.a.src) (H.symm e.b.src) ↔ (pushInk H A).dir e = true := by
  have hmem := mem_image_of_mem (pullWire H) he
  exact (hf.along _ hmem).follows_iff (hf.cord _ hmem).1 (hf.cord _ hmem).2

/-! #### 3.2 Global 180-degree vertical rotation `rotVert` -/

def rotQ (c : ℝ) : unitInterval → (Space ≃ₜ Space) :=
  movesTrans (mkShearZ (fun x _ => x - c) (continuous_fst.sub continuous_const))
    (movesTrans (mkShearX (fun _ z => -z) continuous_snd.neg)
      (mkShearZ (fun x _ => x - c) (continuous_fst.sub continuous_const)))

def rotVert (c : ℝ) : unitInterval → (Space ≃ₜ Space) :=
  movesTrans (rotQ c) (rotQ c)

lemma rotVert_moves (c : ℝ) : Moves (rotVert c) :=
  let hq : Moves (rotQ c) :=
    moves_trans (mkShearZ_moves _ _) (moves_trans (mkShearX_moves _ _) (mkShearZ_moves _ _))
  moves_trans hq hq

lemma rotQ_one (c : ℝ) (p : Space) :
    rotQ c 1 p = cart (c - p 2) (p 1) (p 0 - c) := by
  change cart (p 0 + 1 * -(p 2 + 1 * (p 0 - c))) (p 1)
    ((p 2 + 1 * (p 0 - c)) + 1 * ((p 0 + 1 * -(p 2 + 1 * (p 0 - c))) - c)) = _
  ext i; fin_cases i
  · change p 0 + 1 * -(p 2 + 1 * (p 0 - c)) = c - p 2; ring
  · rfl
  · change (p 2 + 1 * (p 0 - c)) + 1 * ((p 0 + 1 * -(p 2 + 1 * (p 0 - c))) - c) = p 0 - c; ring

lemma rotVert_one (c : ℝ) (p : Space) :
    rotVert c 1 p = cart (2 * c - p 0) (p 1) (-p 2) := by
  change rotQ c 1 (rotQ c 1 p) = _
  rw [rotQ_one, rotQ_one]
  ext i; fin_cases i
  · change c - (p 0 - c) = 2 * c - p 0; ring
  · rfl
  · change (c - p 2) - c = -p 2; ring

lemma rotVert_invol (c : ℝ) (p : Space) : rotVert c 1 (rotVert c 1 p) = p := by
  rw [rotVert_one, rotVert_one]
  ext i; fin_cases i
  · change 2 * c - (2 * c - p 0) = p 0; ring
  · rfl
  · change - -p 2 = p 2; ring

lemma rotVert_symm_one (c : ℝ) (p : Space) : (rotVert c 1).symm p = rotVert c 1 p := by
  apply (rotVert c 1).injective
  rw [Homeomorph.apply_symm_apply, rotVert_invol]

lemma rotVert_affine (c : ℝ) (a b : Space) (t : ℝ) :
    rotVert c 1 (pt a b t) = pt (rotVert c 1 a) (rotVert c 1 b) t := by
  rw [rotVert_one, rotVert_one, rotVert_one]
  ext i; fin_cases i
  · change 2 * c - ((1 - t) * a 0 + t * b 0) = (1 - t) * (2 * c - a 0) + t * (2 * c - b 0); ring
  · rfl
  · change -((1 - t) * a 2 + t * b 2) = (1 - t) * (-a 2) + t * (-b 2); ring

lemma rotVert_seg (c : ℝ) (a b : Space) :
    rotVert c 1 '' segment ℝ a b = segment ℝ (rotVert c 1 a) (rotVert c 1 b) := by
  rw [seg, seg, image_image]
  simp only [rotVert_affine]

lemma strandDepth_not (s : Strip) (b : Bool) :
    -strandDepth s b = strandDepth s (!b) := by
  cases b <;> cases h : leftOver s <;> simp [strandDepth, h]

lemma rotVert_stripLevel {n j : ℕ} (hj : j < n) (s : Strip) (l : ℕ) (b : Bool) (d : ℝ) :
    rotVert ((4 * ((n - 1 : ℕ) : ℝ) + 1) / 2) 1 (stripLevel j s l b d) =
      stripLevel (n - 1 - j) s l (!b) (-d) := by
  rw [rotVert_one]
  have hcast : ((n - 1 - j : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) - (j : ℝ) := by
    have : j ≤ n - 1 := by omega
    rw [Nat.cast_sub this]
  ext i; fin_cases i
  · change 2 * ((4 * ((n - 1 : ℕ) : ℝ) + 1) / 2) - lane j b = lane (n - 1 - j) (!b)
    rw [lane, lane, hcast]
    cases b <;> simp <;> ring
  · rfl
  · rfl

lemma rotVert_stripCarrier {n j : ℕ} (hj : j < n) (s : Strip) :
    rotVert ((4 * ((n - 1 : ℕ) : ℝ) + 1) / 2) 1 '' stripCarrier j s =
      stripCarrier (n - 1 - j) s := by
  unfold stripCarrier
  simp only [image_union, image_iUnion, rotVert_seg, rotVert_stripLevel hj s, neg_zero,
    strandDepth_not, Bool.not_not]
  have swapB : ∀ (f : Bool → Set Space), (⋃ b : Bool, f (!b)) = ⋃ b : Bool, f b := by
    intro f; ext x; simp only [mem_iUnion, Bool.exists_bool, Bool.not_false, Bool.not_true, or_comm]
  congr 1; congr 1; congr 1
  · exact swapB (fun b => segment ℝ (stripLevel (n - 1 - j) s 0 b 0)
      (stripLevel (n - 1 - j) s 1 b (strandDepth s b)))
  · exact iUnion_congr fun k => by
      simpa only [Bool.not_not] using swapB (fun b =>
        segment ℝ (stripLevel (n - 1 - j) s (2 * k.val + 1) b (strandDepth s b))
          (stripLevel (n - 1 - j) s (2 * k.val + 2) (!b) (strandDepth s b)))
  · exact iUnion_congr fun k => by
      simpa only [Bool.not_not] using swapB (fun b =>
        segment ℝ (stripLevel (n - 1 - j) s (2 * k.val + 2) b (strandDepth s (!b)))
          (stripLevel (n - 1 - j) s (2 * k.val + 3) b (strandDepth s b)))
  · simpa only [Bool.not_not] using swapB (fun b =>
      segment ℝ (stripLevel (n - 1 - j) s (2 * s.2.natAbs) b (strandDepth s (!b)))
        (stripLevel (n - 1 - j) s (2 * s.2.natAbs + 1) b 0))

lemma rotVert_pretzelCarrier (L : List Strip) (hne : 0 < L.length) :
    rotVert ((4 * ((L.length - 1 : ℕ) : ℝ) + 1) / 2) 1 '' pretzelCarrier L =
      pretzelCarrier L.reverse := by
  set n := L.length
  set c := (4 * ((n - 1 : ℕ) : ℝ) + 1) / 2
  set R := rotVert c 1
  have hRevLen : L.reverse.length = n := List.length_reverse
  have hlane : ∀ (j : ℕ) (hj : j < n) (b : Bool) (y : ℝ),
      R (cart (lane j b) y 0) = cart (lane (n - 1 - j) (!b)) y 0 := by
    intro j hj b y
    simp only [R, rotVert_one]
    have hcast : ((n - 1 - j : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) - (j : ℝ) := by
      rw [Nat.cast_sub (by omega)]
    ext i; fin_cases i
    · change 2 * c - lane j b = lane (n - 1 - j) (!b)
      simp only [c, lane, hcast]; cases b <;> simp <;> ring
    · rfl
    · change -(0 : ℝ) = 0; ring
  have hOT : ∀ b : Bool, R (outsideTop n b) = outsideTop n (!b) := by
    intro b; simp only [R, rotVert_one]
    ext i; fin_cases i
    · change 2 * c - (if b then lane (n - 1) true else 0) = if !b then lane (n - 1) true else 0
      cases b <;> simp [c, lane] <;> ring
    · rfl
    · change -(0 : ℝ) = 0; ring
  have hOB : ∀ b : Bool, R (outsideBottom n b) = outsideBottom n (!b) := by
    intro b; simp only [R, rotVert_one]
    ext i; fin_cases i
    · change 2 * c - (if b then lane (n - 1) true else 0) = if !b then lane (n - 1) true else 0
      cases b <;> simp [c, lane] <;> ring
    · rfl
    · change -(0 : ℝ) = 0; ring
  have hStrips : (⋃ j : Fin n, R '' stripCarrier j.val (L.get j)) =
      ⋃ j : Fin L.reverse.length, stripCarrier j.val (L.reverse.get j) := by
    ext x; simp only [mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      have hsc := rotVert_stripCarrier j.isLt (L.get j)
      change R '' stripCarrier j.val (L.get j) = _ at hsc
      rw [hsc] at hj
      refine ⟨⟨n - 1 - j.val, by omega⟩, ?_⟩
      have hget : L.reverse.get ⟨n - 1 - j.val, by omega⟩ = L.get j := by
        rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_reverse]
        congr 1; dsimp only [n]; omega
      rw [hget]; exact hj
    · rintro ⟨j, hj⟩
      have hjlt : j.val < n := hRevLen ▸ j.isLt
      refine ⟨⟨n - 1 - j.val, by omega⟩, ?_⟩
      have hsc := rotVert_stripCarrier (n := n) (j := n - 1 - j.val) (by omega)
        (L.get ⟨n - 1 - j.val, by omega⟩)
      change R '' stripCarrier (n - 1 - j.val) _ = _ at hsc
      rw [hsc, show n - 1 - (n - 1 - j.val) = j.val by omega]
      have hget : L.get ⟨n - 1 - j.val, by omega⟩ = L.reverse.get j := by
        rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_reverse]
      rw [hget]; exact hj
  have hBridges : (⋃ j : Fin (n - 1),
      segment ℝ (R (cart (lane j.val true) 1 0)) (R (cart (lane (j.val + 1) false) 1 0)) ∪
      segment ℝ (R (cart (lane j.val true) 0 0)) (R (cart (lane (j.val + 1) false) 0 0))) =
      ⋃ j : Fin (L.reverse.length - 1),
        segment ℝ (cart (lane j.val true) 1 0) (cart (lane (j.val + 1) false) 1 0) ∪
        segment ℝ (cart (lane j.val true) 0 0) (cart (lane (j.val + 1) false) 0 0) := by
    ext x; simp only [mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      rw [hlane j.val (by omega) true 1, hlane (j.val + 1) (by omega) false 1,
          hlane j.val (by omega) true 0, hlane (j.val + 1) (by omega) false 0] at hj
      refine ⟨⟨n - 2 - j.val, by omega⟩, ?_⟩
      have heq : n - 1 - j.val = (n - 2 - j.val) + 1 := by omega
      have heq2 : n - 1 - (j.val + 1) = n - 2 - j.val := by omega
      simp only [Bool.not_true, Bool.not_false, heq, heq2] at hj
      rw [segment_symm ℝ (cart (lane (n - 2 - j.val) true) 1 0) _,
          segment_symm ℝ (cart (lane (n - 2 - j.val) true) 0 0) _]
      exact hj
    · rintro ⟨j, hj⟩
      have hjlt : j.val < n - 1 := hRevLen ▸ j.isLt
      refine ⟨⟨n - 2 - j.val, by omega⟩, ?_⟩
      rw [hlane (n - 2 - j.val) (by omega) true 1, hlane (n - 2 - j.val + 1) (by omega) false 1,
          hlane (n - 2 - j.val) (by omega) true 0, hlane (n - 2 - j.val + 1) (by omega) false 0]
      have heq : n - 1 - (n - 2 - j.val) = j.val + 1 := by omega
      have heq2 : n - 1 - (n - 2 - j.val + 1) = j.val := by omega
      simp only [Bool.not_true, Bool.not_false, heq, heq2]
      rw [segment_symm ℝ (cart (lane (j.val + 1) false) 1 0) _,
          segment_symm ℝ (cart (lane (j.val + 1) false) 0 0) _]
      exact hj
  have hSides : (⋃ b : Bool,
      segment ℝ (outsideTop n (!b)) (R (cart (if b then lane (n - 1) true else 0) 1 0)) ∪
      segment ℝ (outsideBottom n (!b)) (R (cart (if b then lane (n - 1) true else 0) 0 0))) =
      ⋃ b : Bool,
        segment ℝ (outsideTop n b) (cart (if b then lane (n - 1) true else 0) 1 0) ∪
        segment ℝ (outsideBottom n b) (cart (if b then lane (n - 1) true else 0) 0 0) := by
    have hpt : ∀ (b : Bool) (y : ℝ),
        R (cart (if b then lane (n - 1) true else 0) y 0) =
          cart (if !b then lane (n - 1) true else 0) y 0 := by
      intro b y; simp only [R, rotVert_one]
      ext i; fin_cases i
      · change 2 * c - (if b then lane (n - 1) true else 0) = if !b then lane (n - 1) true else 0
        cases b <;> simp [c, lane] <;> ring
      · rfl
      · change -(0 : ℝ) = 0; ring
    simp only [hpt]
    ext x; simp only [mem_iUnion, Bool.exists_bool, Bool.not_false, Bool.not_true, or_comm]
  have hRseg : ∀ a b, R '' segment ℝ a b = segment ℝ (R a) (R b) := rotVert_seg c
  unfold pretzelCarrier
  have hn : L.length = n := rfl
  simp only [image_union, image_iUnion, hRseg, hRevLen, hn]
  rw [hStrips, hBridges]
  simp only [hOT, hOB]
  rw [hSides]
  simp only [Bool.not_true, Bool.not_false]
  rw [segment_symm ℝ (outsideTop n false) _, segment_symm ℝ (outsideBottom n false) _]

/-! #### 3.3 Stage 1: explicit 5-shear flype -/

def clamp01 (u : ℝ) : ℝ := max 0 (min 1 u)

def psi (y : ℝ) : ℝ :=
  max 0 (min (y - 1 / 2) (3 / 2 - y)) - max 0 (min (1 / 2 - y) (y + 1 / 2))

def bumpK (aL aR : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  min (clamp01 ((x - (aL + (k : ℝ) * (3 / 10))) / (3 / 10)))
      (clamp01 (((aR + ((5 - k : ℕ) : ℝ) * (3 / 10)) - x) / (3 / 10)))

lemma clamp01_cont : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id')

lemma psi_cont : Continuous psi :=
  (continuous_const.max ((continuous_id'.sub continuous_const).min (continuous_const.sub continuous_id'))).sub
    (continuous_const.max ((continuous_const.sub continuous_id').min (continuous_id'.add continuous_const)))

lemma bumpK_cont (aL aR : ℝ) (k : ℕ) : Continuous (bumpK aL aR k) :=
  (clamp01_cont.comp ((continuous_id'.sub continuous_const).div_const _)).min
    (clamp01_cont.comp ((continuous_const.sub continuous_id').div_const _))

lemma psi_on_J {y : ℝ} (hy : y ∈ J) : psi y = y - 1 / 2 := by
  unfold psi
  rcases le_total y (1 / 2) with h | h
  · rw [min_eq_left (by linarith [hy.1, hy.2]), max_eq_left (by linarith),
        min_eq_left (by linarith [hy.1, hy.2]), max_eq_right (by linarith)]
    ring
  · rw [min_eq_left (by linarith [hy.1, hy.2]), max_eq_right (by linarith),
        min_eq_left (by linarith [hy.1, hy.2]), max_eq_left (by linarith)]
    ring

lemma psi_neg1 : psi (-1) = 0 := by unfold psi; norm_num
lemma psi_two : psi 2 = 0 := by unfold psi; norm_num

lemma clamp01_eq_zero {u : ℝ} (h : u ≤ 0) : clamp01 u = 0 := by
  unfold clamp01; rw [min_eq_right (by linarith), max_eq_left h]

lemma clamp01_eq_one {u : ℝ} (h : 1 ≤ u) : clamp01 u = 1 := by
  unfold clamp01; rw [min_eq_left h, max_eq_right zero_le_one]

lemma clamp01_of_mem {u : ℝ} (h : u ∈ J) : clamp01 u = u := by
  unfold clamp01; rw [min_eq_right h.2, max_eq_right h.1]

lemma clamp01_mem (u : ℝ) : clamp01 u ∈ J :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma bumpK_zero_left {aL aR x : ℝ} {k : ℕ} (hx : x ≤ aL + (k : ℝ) * (3 / 10)) :
    bumpK aL aR k x = 0 := by
  unfold bumpK
  rw [clamp01_eq_zero (by linarith), min_eq_left (clamp01_mem _).1]

lemma bumpK_zero_right {aL aR x : ℝ} {k : ℕ} (hx : aR + ((5 - k : ℕ) : ℝ) * (3 / 10) ≤ x) :
    bumpK aL aR k x = 0 := by
  unfold bumpK
  rw [clamp01_eq_zero (u := ((aR + ((5 - k : ℕ) : ℝ) * (3 / 10)) - x) / (3 / 10)) (by linarith),
      min_eq_right (clamp01_mem _).1]

lemma bumpK_one {aL aR x : ℝ} {k : ℕ} (hk : k ≤ 4)
    (h1 : aL + ((k : ℝ) + 1) * (3 / 10) ≤ x)
    (h2 : x ≤ aR + ((4 - k : ℕ) : ℝ) * (3 / 10)) :
    bumpK aL aR k x = 1 := by
  unfold bumpK
  have h5 : ((5 - k : ℕ) : ℝ) = ((4 - k : ℕ) : ℝ) + 1 := by
    have : 5 - k = (4 - k) + 1 := by omega
    rw [this, Nat.cast_add, Nat.cast_one]
  rw [clamp01_eq_one (by linarith), clamp01_eq_one (by rw [h5]; linarith), min_self]

lemma bumpK_left_lin {aL aR x : ℝ} {k : ℕ} (hk : k ≤ 4) (hgap : aL + 3 / 2 ≤ aR)
    (h1 : aL + (k : ℝ) * (3 / 10) ≤ x) (h2 : x ≤ aL + ((k : ℝ) + 1) * (3 / 10)) :
    bumpK aL aR k x = (x - (aL + (k : ℝ) * (3 / 10))) / (3 / 10) := by
  unfold bumpK
  have h5 : ((5 - k : ℕ) : ℝ) = 5 - (k : ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num
  have hdn : 1 ≤ ((aR + ((5 - k : ℕ) : ℝ) * (3 / 10)) - x) / (3 / 10) := by
    have hkR : (k : ℝ) ≤ 4 := by exact_mod_cast hk
    rw [h5]; linarith
  have hup : (x - (aL + (k : ℝ) * (3 / 10))) / (3 / 10) ∈ J := ⟨by linarith, by linarith⟩
  rw [clamp01_eq_one hdn, clamp01_of_mem hup, min_eq_left hup.2]

lemma bumpK_right_lin {aL aR x : ℝ} {k : ℕ} (hk : k ≤ 4) (hgap : aL + 3 / 2 ≤ aR)
    (h1 : aR + ((4 - k : ℕ) : ℝ) * (3 / 10) ≤ x)
    (h2 : x ≤ aR + ((5 - k : ℕ) : ℝ) * (3 / 10)) :
    bumpK aL aR k x = ((aR + ((5 - k : ℕ) : ℝ) * (3 / 10)) - x) / (3 / 10) := by
  unfold bumpK
  have h5 : ((5 - k : ℕ) : ℝ) = ((4 - k : ℕ) : ℝ) + 1 := by
    have : 5 - k = (4 - k) + 1 := by omega
    rw [this, Nat.cast_add, Nat.cast_one]
  have hup : 1 ≤ (x - (aL + (k : ℝ) * (3 / 10))) / (3 / 10) := by
    have hkR : (k : ℝ) ≤ 4 := by exact_mod_cast hk
    have h4k : (0 : ℝ) ≤ ((4 - k : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hdn : ((aR + ((5 - k : ℕ) : ℝ) * (3 / 10)) - x) / (3 / 10) ∈ J := by
    rw [h5]; exact ⟨by linarith, by linarith⟩
  rw [clamp01_eq_one hup, clamp01_of_mem hdn, min_eq_right hdn.2]

def stage1 (σ aL aR : ℝ) : unitInterval → (Space ≃ₜ Space) :=
  let s0 := mkShearZ (fun x y => 2 * σ * bumpK aL aR 0 x * psi y)
    (((continuous_const.mul ((bumpK_cont aL aR 0).comp continuous_fst)).mul (psi_cont.comp continuous_snd)))
  let s1 := mkShearY (fun x z => -(σ / 2) * bumpK aL aR 1 x * z)
    (((continuous_const.mul ((bumpK_cont aL aR 1).comp continuous_fst)).mul continuous_snd))
  let s2 := mkShearZ (fun x y => 4 * σ * bumpK aL aR 2 x * psi y)
    (((continuous_const.mul ((bumpK_cont aL aR 2).comp continuous_fst)).mul (psi_cont.comp continuous_snd)))
  let s3 := mkShearY (fun x z => -(σ / 2) * bumpK aL aR 3 x * z)
    (((continuous_const.mul ((bumpK_cont aL aR 3).comp continuous_fst)).mul continuous_snd))
  let s4 := mkShearZ (fun x y => 2 * σ * bumpK aL aR 4 x * psi y)
    (((continuous_const.mul ((bumpK_cont aL aR 4).comp continuous_fst)).mul (psi_cont.comp continuous_snd)))
  movesTrans s0 (movesTrans s1 (movesTrans s2 (movesTrans s3 s4)))

lemma stage1_moves (σ aL aR : ℝ) : Moves (stage1 σ aL aR) :=
  moves_trans (mkShearZ_moves _ _) (moves_trans (mkShearY_moves _ _)
    (moves_trans (mkShearZ_moves _ _) (moves_trans (mkShearY_moves _ _) (mkShearZ_moves _ _))))

lemma mkShearZ_one (f : ℝ → ℝ → ℝ) (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) (p : Space) :
    mkShearZ f hf 1 p = cart (p 0) (p 1) (p 2 + f (p 0) (p 1)) := by
  change cart (p 0) (p 1) (p 2 + (1 : ℝ) * f (p 0) (p 1)) = _; rw [one_mul]

lemma mkShearY_one (f : ℝ → ℝ → ℝ) (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) (p : Space) :
    mkShearY f hf 1 p = cart (p 0) (p 1 + f (p 0) (p 2)) (p 2) := by
  change cart (p 0) (p 1 + (1 : ℝ) * f (p 0) (p 2)) (p 2) = _; rw [one_mul]

lemma stage1_eval (σ aL aR : ℝ) (p : Space) :
    let x := p 0
    let y0 := p 1
    let z0 := p 2
    let z1 := z0 + 2 * σ * bumpK aL aR 0 x * psi y0
    let y1 := y0 - (σ / 2) * bumpK aL aR 1 x * z1
    let z2 := z1 + 4 * σ * bumpK aL aR 2 x * psi y1
    let y2 := y1 - (σ / 2) * bumpK aL aR 3 x * z2
    let z3 := z2 + 2 * σ * bumpK aL aR 4 x * psi y2
    stage1 σ aL aR 1 p = cart x y2 z3 := by
  dsimp only [stage1, movesTrans, Homeomorph.trans_apply]
  rw [mkShearZ_one, mkShearY_one, mkShearZ_one, mkShearY_one, mkShearZ_one]
  simp only [cart0, cart1, cart2, neg_mul, ← sub_eq_add_neg]

lemma stage1_id_of_zeros {σ aL aR : ℝ} {p : Space}
    (h0 : bumpK aL aR 0 (p 0) = 0) (h1 : bumpK aL aR 1 (p 0) = 0)
    (h2 : bumpK aL aR 2 (p 0) = 0) (h3 : bumpK aL aR 3 (p 0) = 0)
    (h4 : bumpK aL aR 4 (p 0) = 0) :
    stage1 σ aL aR 1 p = p := by
  rw [stage1_eval]
  simp only [h0, h1, h2, h3, h4, mul_zero, zero_mul, add_zero, sub_zero, cart_eta]

lemma stage1_outside_left {σ aL aR : ℝ} {p : Space} (hx : p 0 ≤ aL) :
    stage1 σ aL aR 1 p = p :=
  stage1_id_of_zeros
    (bumpK_zero_left (by linarith))
    (bumpK_zero_left (by norm_num; linarith))
    (bumpK_zero_left (by norm_num; linarith))
    (bumpK_zero_left (by norm_num; linarith))
    (bumpK_zero_left (by norm_num; linarith))

lemma stage1_outside_right {σ aL aR : ℝ} {p : Space} (hx : aR + 3 / 2 ≤ p 0) :
    stage1 σ aL aR 1 p = p :=
  stage1_id_of_zeros
    (bumpK_zero_right (by norm_num; linarith))
    (bumpK_zero_right (by norm_num; linarith))
    (bumpK_zero_right (by norm_num; linarith))
    (bumpK_zero_right (by norm_num; linarith))
    (bumpK_zero_right (by norm_num; linarith))

lemma stage1_farY {σ aL aR : ℝ} {p : Space} (hy : p 1 = -1 ∨ p 1 = 2) (hz : p 2 = 0) :
    stage1 σ aL aR 1 p = p := by
  rw [stage1_eval]
  have hpsi : psi (p 1) = 0 := hy.elim (fun h => by rw [h]; exact psi_neg1) (fun h => by rw [h]; exact psi_two)
  simp only [hz, hpsi, mul_zero, add_zero, sub_zero]
  rw [← hz, cart_eta]

def flipPt (p : Space) : Space := cart (p 0) (1 - p 1) (-p 2)

lemma stage1_middle {σ aL aR : ℝ} (hs : Sign σ) {p : Space}
    (hx1 : aL + 3 / 2 ≤ p 0) (hx2 : p 0 ≤ aR) (hy : p 1 ∈ J) (hz : p 2 ∈ Icc (-1 : ℝ) 1) :
    stage1 σ aL aR 1 p = flipPt p := by
  have h0 : bumpK aL aR 0 (p 0) = 1 := bumpK_one (by omega) (by norm_num; linarith) (by norm_num; linarith)
  have h1 : bumpK aL aR 1 (p 0) = 1 := bumpK_one (by omega) (by norm_num; linarith) (by norm_num; linarith)
  have h2 : bumpK aL aR 2 (p 0) = 1 := bumpK_one (by omega) (by norm_num; linarith) (by norm_num; linarith)
  have h3 : bumpK aL aR 3 (p 0) = 1 := bumpK_one (by omega) (by norm_num; linarith) (by norm_num; linarith)
  have h4 : bumpK aL aR 4 (p 0) = 1 := bumpK_one (by omega) (by norm_num; linarith) (by norm_num; linarith)
  rw [stage1_eval]
  simp only [h0, h1, h2, h3, h4, mul_one]
  rw [psi_on_J hy]
  have hy1_eq : p 1 - σ / 2 * (p 2 + 2 * σ * (p 1 - 1 / 2)) = (1 - σ * p 2) / 2 := by
    have hsq := sign_sq hs; linear_combination -(p 1 - 1 / 2) * hsq
  have hy1_J : (1 - σ * p 2) / 2 ∈ J := by
    rcases hs with rfl | rfl <;> exact ⟨by linarith [hz.1, hz.2], by linarith [hz.1, hz.2]⟩
  rw [hy1_eq, psi_on_J hy1_J]
  have hz2_eq : p 2 + 2 * σ * (p 1 - 1 / 2) + 4 * σ * ((1 - σ * p 2) / 2 - 1 / 2) =
      2 * σ * (p 1 - 1 / 2) - p 2 := by
    have hsq := sign_sq hs; linear_combination -2 * p 2 * hsq
  have hy2_eq : (1 - σ * p 2) / 2 - σ / 2 * (p 2 + 2 * σ * (p 1 - 1 / 2) +
      4 * σ * ((1 - σ * p 2) / 2 - 1 / 2)) = 1 - p 1 := by
    rw [hz2_eq]; have hsq := sign_sq hs; linear_combination -(p 1 - 1 / 2) * hsq
  have hy2_J : 1 - p 1 ∈ J := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  rw [hy2_eq, psi_on_J hy2_J, hz2_eq]
  unfold flipPt
  congr 1; ring

lemma stage1_middle_symm {σ aL aR : ℝ} (hs : Sign σ) {p : Space}
    (hx1 : aL + 3 / 2 ≤ p 0) (hx2 : p 0 ≤ aR) (hy : p 1 ∈ J) (hz : p 2 ∈ Icc (-1 : ℝ) 1) :
    (stage1 σ aL aR 1).symm p = flipPt p := by
  apply (stage1 σ aL aR 1).injective
  rw [Homeomorph.apply_symm_apply]
  have hf : stage1 σ aL aR 1 (flipPt p) = flipPt (flipPt p) :=
    stage1_middle hs (by simpa [flipPt, cart0] using hx1) (by simpa [flipPt, cart0] using hx2)
      (by simp only [flipPt, cart1]; exact ⟨by linarith [hy.2], by linarith [hy.1]⟩)
      (by simp only [flipPt, cart2]; exact ⟨by linarith [hz.2], by linarith [hz.1]⟩)
  rw [hf]
  symm
  ext i; fin_cases i
  · rfl
  · change 1 - (1 - p 1) = p 1; ring
  · change - -p 2 = p 2; ring

lemma stage1_outside_left_symm {σ aL aR : ℝ} {p : Space} (hx : p 0 ≤ aL) :
    (stage1 σ aL aR 1).symm p = p := by
  apply (stage1 σ aL aR 1).injective
  rw [Homeomorph.apply_symm_apply, stage1_outside_left hx]

lemma stage1_outside_right_symm {σ aL aR : ℝ} {p : Space} (hx : aR + 3 / 2 ≤ p 0) :
    (stage1 σ aL aR 1).symm p = p := by
  apply (stage1 σ aL aR 1).injective
  rw [Homeomorph.apply_symm_apply, stage1_outside_right hx]

lemma stage1_farY_symm {σ aL aR : ℝ} {p : Space} (hy : p 1 = -1 ∨ p 1 = 2) (hz : p 2 = 0) :
    (stage1 σ aL aR 1).symm p = p := by
  apply (stage1 σ aL aR 1).injective
  rw [Homeomorph.apply_symm_apply, stage1_farY hy hz]

/-! Exact evaluation on the 5 left ramp subintervals and 5 right ramp subintervals! -/

lemma stage1_left_ramp {σ aL aR : ℝ} (hs : Sign σ) (hgap : aL + 3 / 2 ≤ aR)
    (b : Bool) (t : ℝ) (ht : t ∈ J) :
    let s : ℝ := if b then 1 else -1
    let y : ℝ := bit b
    (stage1 σ aL aR 1 (cart (aL + t * (3 / 10)) y 0) =
      cart (aL + t * (3 / 10)) y (t * (s * σ))) ∧
    (stage1 σ aL aR 1 (cart (aL + 3 / 10 + t * (3 / 10)) y 0) =
      cart (aL + 3 / 10 + t * (3 / 10)) (y - t * (s / 2)) (s * σ)) ∧
    (stage1 σ aL aR 1 (cart (aL + 6 / 10 + t * (3 / 10)) y 0) =
      cart (aL + 6 / 10 + t * (3 / 10)) (1 / 2) (s * σ)) ∧
    (stage1 σ aL aR 1 (cart (aL + 9 / 10 + t * (3 / 10)) y 0) =
      cart (aL + 9 / 10 + t * (3 / 10)) (1 / 2 - t * (s / 2)) (s * σ)) ∧
    (stage1 σ aL aR 1 (cart (aL + 12 / 10 + t * (3 / 10)) y 0) =
      cart (aL + 12 / 10 + t * (3 / 10)) (1 - y) ((1 - t) * (s * σ))) := by
  dsimp only
  have hpsi_y : psi (bit b) = (if b then (1 : ℝ) else -1) / 2 := by
    rw [psi_on_J (by cases b <;> simp [bit, J])]; cases b <;> norm_num [bit]
  have hpsi_half : psi (1 / 2) = 0 := by rw [psi_on_J (by norm_num [J])]; norm_num
  have hpsi_1my : psi (1 - bit b) = -(if b then (1 : ℝ) else -1) / 2 := by
    rw [psi_on_J (by cases b <;> simp [bit, J])]; cases b <;> norm_num [bit]
  have hy1_id : bit b - σ / 2 * 1 * (0 + 2 * σ * 1 * ((if b then (1 : ℝ) else -1) / 2)) = 1 / 2 := by
    rcases hs with rfl | rfl <;> cases b <;> norm_num [bit]
  have hy2_id : 1 / 2 - σ / 2 * 1 * (0 + 2 * σ * 1 * ((if b then (1 : ℝ) else -1) / 2) + 4 * σ * 1 * 0) = 1 - bit b := by
    rcases hs with rfl | rfl <;> cases b <;> norm_num [bit]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- k = 0
    rw [stage1_eval]; simp only [cart0, cart1, cart2]
    rw [bumpK_left_lin (k := 0) (by omega) hgap (by norm_num; linarith [ht.1]) (by norm_num; linarith [ht.2]),
        bumpK_zero_left (k := 1) (by norm_num; linarith [ht.2]),
        bumpK_zero_left (k := 2) (by norm_num; linarith [ht.2]),
        bumpK_zero_left (k := 3) (by norm_num; linarith [ht.2]),
        bumpK_zero_left (k := 4) (by norm_num; linarith [ht.2]), hpsi_y]
    apply cart_eq rfl <;> ring
  · -- k = 1
    rw [stage1_eval]; simp only [cart0, cart1, cart2]
    rw [bumpK_one (k := 0) (by omega) (by norm_num; linarith [ht.1]) (by norm_num; linarith [ht.2]),
        bumpK_left_lin (k := 1) (by omega) hgap (by norm_num; linarith [ht.1]) (by norm_num; linarith [ht.2]),
        bumpK_zero_left (k := 2) (by norm_num; linarith [ht.2]),
        bumpK_zero_left (k := 3) (by norm_num; linarith [ht.2]),
        bumpK_zero_left (k := 4) (by norm_num; linarith [ht.2]), hpsi_y]
    apply cart_eq rfl
    · rcases hs with rfl | rfl <;> cases b <;> simp [bit] <;> ring
    · ring
  · -- k = 2
    rw [stage1_eval]; simp only [cart0, cart1, cart2]
    rw [bumpK_one (k := 0) (by omega) (by norm_num; linarith [ht.1]) (by norm_num; linarith [ht.2]),
        bumpK_one (k := 1) (by omega) (by norm_num; linarith [ht.1]) (by norm_num; linarith [ht.2]),
        bumpK_left_lin (k := 2) (by omega) hgap (by norm_num; linarith [ht.1]) (by norm_num; linarith [ht.2]),
        bumpK_zero_left (k := 3) (by norm_num; linarith [ht.2]),
        bumpK_zero_left (k := 4) (by norm_num; linarith [ht.2]), hpsi_y, hy1_id, hpsi_half]
    apply cart_eq rfl <;> ring
  · -- k = 3
    rw [stage1_eval]; simp only [cart0, cart1, cart2]
    rw [bumpK_one (k := 0) (by omega) (by norm_num; linarith [ht.1]) (by norm_num; linarith [ht.2]),
        bumpK_one (k := 1) (by omega) (by norm_num; linarith [ht.1]) (by norm_num; linarith [ht.2]),
        bumpK_one (k := 2) (by omega) (by norm_num; linarith [ht.1]) (by norm_num; linarith [ht.2]),
        bumpK_left_lin (k := 3) (by omega) hgap (by norm_num; linarith [ht.1]) (by norm_num; linarith [ht.2]),
        bumpK_zero_left (k := 4) (by norm_num; linarith [ht.2]), hpsi_y, hy1_id, hpsi_half]
    apply cart_eq rfl
    · rcases hs with rfl | rfl <;> cases b <;> simp <;> ring
    · ring
  · -- k = 4
    rw [stage1_eval]; simp only [cart0, cart1, cart2]
    rw [bumpK_one (k := 0) (by omega) (by norm_num; linarith [ht.1]) (by norm_num; linarith [ht.2]),
        bumpK_one (k := 1) (by omega) (by norm_num; linarith [ht.1]) (by norm_num; linarith [ht.2]),
        bumpK_one (k := 2) (by omega) (by norm_num; linarith [ht.1]) (by norm_num; linarith [ht.2]),
        bumpK_one (k := 3) (by omega) (by norm_num; linarith [ht.1]) (by norm_num; linarith [ht.2]),
        bumpK_left_lin (k := 4) (by omega) hgap (by norm_num; linarith [ht.1]) (by norm_num; linarith [ht.2]),
        hpsi_y, hy1_id, hpsi_half, hy2_id, hpsi_1my]
    apply cart_eq rfl <;> ring

lemma stage1_right_ramp {σ aL aR : ℝ} (hs : Sign σ) (hgap : aL + 3 / 2 ≤ aR)
    (b : Bool) (t : ℝ) (ht : t ∈ J) :
    let s : ℝ := if b then 1 else -1
    let y : ℝ := bit b
    (stage1 σ aL aR 1 (cart (aR + t * (3 / 10)) y 0) =
      cart (aR + t * (3 / 10)) (1 - y) (t * (s * σ))) ∧
    (stage1 σ aL aR 1 (cart (aR + 3 / 10 + t * (3 / 10)) y 0) =
      cart (aR + 3 / 10 + t * (3 / 10)) (1 - y + t * (s / 2)) (s * σ)) ∧
    (stage1 σ aL aR 1 (cart (aR + 6 / 10 + t * (3 / 10)) y 0) =
      cart (aR + 6 / 10 + t * (3 / 10)) (1 / 2) (s * σ)) ∧
    (stage1 σ aL aR 1 (cart (aR + 9 / 10 + t * (3 / 10)) y 0) =
      cart (aR + 9 / 10 + t * (3 / 10)) (1 / 2 + t * (s / 2)) (s * σ)) ∧
    (stage1 σ aL aR 1 (cart (aR + 12 / 10 + t * (3 / 10)) y 0) =
      cart (aR + 12 / 10 + t * (3 / 10)) y ((1 - t) * (s * σ))) := by
  dsimp only
  have hpsi_y : psi (bit b) = (if b then (1 : ℝ) else -1) / 2 := by
    rw [psi_on_J (by cases b <;> simp [bit, J])]; cases b <;> norm_num [bit]
  have hpsi_half : psi (1 / 2) = 0 := by rw [psi_on_J (by norm_num [J])]; norm_num
  have hpsi_1my : psi (1 - bit b) = -(if b then (1 : ℝ) else -1) / 2 := by
    rw [psi_on_J (by cases b <;> simp [bit, J])]; cases b <;> norm_num [bit]
  have hy1_id : bit b - σ / 2 * 1 * (0 + 2 * σ * 1 * ((if b then (1 : ℝ) else -1) / 2)) = 1 / 2 := by
    rcases hs with rfl | rfl <;> cases b <;> norm_num [bit]
  have hy2_id : 1 / 2 - σ / 2 * 1 * (0 + 2 * σ * 1 * ((if b then (1 : ℝ) else -1) / 2) + 4 * σ * 1 * 0) = 1 - bit b := by
    rcases hs with rfl | rfl <;> cases b <;> norm_num [bit]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- first subinterval: k=4 ramps 1 -> 0
    rw [stage1_eval]; simp only [cart0, cart1, cart2]
    rw [bumpK_one (k := 0) (by omega) (by norm_num; linarith [ht.1]) (by norm_num; linarith [ht.2]),
        bumpK_one (k := 1) (by omega) (by norm_num; linarith [ht.1]) (by norm_num; linarith [ht.2]),
        bumpK_one (k := 2) (by omega) (by norm_num; linarith [ht.1]) (by norm_num; linarith [ht.2]),
        bumpK_one (k := 3) (by omega) (by norm_num; linarith [ht.1]) (by norm_num; linarith [ht.2]),
        bumpK_right_lin (k := 4) (by omega) hgap (by norm_num; linarith [ht.1]) (by norm_num; linarith [ht.2]),
        hpsi_y, hy1_id, hpsi_half, hy2_id, hpsi_1my]
    apply cart_eq rfl <;> ring
  · -- second subinterval: k=3 ramps 1 -> 0
    rw [stage1_eval]; simp only [cart0, cart1, cart2]
    rw [bumpK_one (k := 0) (by omega) (by norm_num; linarith [ht.1]) (by norm_num; linarith [ht.2]),
        bumpK_one (k := 1) (by omega) (by norm_num; linarith [ht.1]) (by norm_num; linarith [ht.2]),
        bumpK_one (k := 2) (by omega) (by norm_num; linarith [ht.1]) (by norm_num; linarith [ht.2]),
        bumpK_right_lin (k := 3) (by omega) hgap (by norm_num; linarith [ht.1]) (by norm_num; linarith [ht.2]),
        bumpK_zero_right (k := 4) (by norm_num; linarith [ht.1]), hpsi_y, hy1_id, hpsi_half]
    apply cart_eq rfl
    · rcases hs with rfl | rfl <;> cases b <;> simp [bit] <;> ring
    · ring
  · -- third subinterval: k=2 ramps 1 -> 0
    rw [stage1_eval]; simp only [cart0, cart1, cart2]
    rw [bumpK_one (k := 0) (by omega) (by norm_num; linarith [ht.1]) (by norm_num; linarith [ht.2]),
        bumpK_one (k := 1) (by omega) (by norm_num; linarith [ht.1]) (by norm_num; linarith [ht.2]),
        bumpK_right_lin (k := 2) (by omega) hgap (by norm_num; linarith [ht.1]) (by norm_num; linarith [ht.2]),
        bumpK_zero_right (k := 3) (by norm_num; linarith [ht.1]),
        bumpK_zero_right (k := 4) (by norm_num; linarith [ht.1]), hpsi_y, hy1_id, hpsi_half]
    apply cart_eq rfl <;> ring
  · -- fourth subinterval: k=1 ramps 1 -> 0
    rw [stage1_eval]; simp only [cart0, cart1, cart2]
    rw [bumpK_one (k := 0) (by omega) (by norm_num; linarith [ht.1]) (by norm_num; linarith [ht.2]),
        bumpK_right_lin (k := 1) (by omega) hgap (by norm_num; linarith [ht.1]) (by norm_num; linarith [ht.2]),
        bumpK_zero_right (k := 2) (by norm_num; linarith [ht.1]),
        bumpK_zero_right (k := 3) (by norm_num; linarith [ht.1]),
        bumpK_zero_right (k := 4) (by norm_num; linarith [ht.1]), hpsi_y]
    apply cart_eq rfl
    · rcases hs with rfl | rfl <;> cases b <;> simp [bit] <;> ring
    · ring
  · -- fifth subinterval: k=0 ramps 1 -> 0
    rw [stage1_eval]; simp only [cart0, cart1, cart2]
    rw [bumpK_right_lin (k := 0) (by omega) hgap (by norm_num; linarith [ht.1]) (by norm_num; linarith [ht.2]),
        bumpK_zero_right (k := 1) (by norm_num; linarith [ht.1]),
        bumpK_zero_right (k := 2) (by norm_num; linarith [ht.1]),
        bumpK_zero_right (k := 3) (by norm_num; linarith [ht.1]),
        bumpK_zero_right (k := 4) (by norm_num; linarith [ht.1]), hpsi_y]
    apply cart_eq rfl <;> ring

/-! #### 3.4 Invariance of stripCarrier under `flipPt` and orientation transfer! -/

lemma flipPt_affine (a b : Space) (t : ℝ) :
    flipPt (pt a b t) = pt (flipPt a) (flipPt b) t := by
  ext i; fin_cases i
  · rfl
  · change 1 - ((1 - t) * a 1 + t * b 1) = (1 - t) * (1 - a 1) + t * (1 - b 1); ring
  · change -((1 - t) * a 2 + t * b 2) = (1 - t) * (-a 2) + t * (-b 2); ring

lemma flipPt_seg (a b : Space) :
    flipPt '' segment ℝ a b = segment ℝ (flipPt a) (flipPt b) := by
  rw [seg, seg, image_image]
  simp only [flipPt_affine]

lemma flipPt_stripLevel (j : ℕ) (s : Strip) {l : ℕ} (hl : l ≤ 2 * s.2.natAbs + 1) (b : Bool) (d : ℝ) :
    flipPt (stripLevel j s l b d) = stripLevel j s (2 * s.2.natAbs + 1 - l) b (-d) := by
  ext i; fin_cases i
  · rfl
  · change 1 - stripHeight s.2.natAbs l = stripHeight s.2.natAbs (2 * s.2.natAbs + 1 - l)
    unfold stripHeight
    have hpos : (2 * (s.2.natAbs : ℝ) + 1) ≠ 0 := by positivity
    rw [Nat.cast_sub hl]
    push_cast
    field_simp [hpos]
  · rfl

lemma flipPt_stripCarrier (j : ℕ) (s : Strip) :
    flipPt '' stripCarrier j s = stripCarrier j s := by
  set r := s.2.natAbs
  unfold stripCarrier
  simp only [image_union, image_iUnion, flipPt_seg]
  have h1 : (⋃ b : Bool, segment ℝ (flipPt (stripLevel j s 0 b 0))
      (flipPt (stripLevel j s 1 b (strandDepth s b)))) =
      ⋃ b : Bool, segment ℝ (stripLevel j s (2 * r) b (strandDepth s (!b)))
        (stripLevel j s (2 * r + 1) b 0) := by
    refine iUnion_congr fun b => ?_
    rw [flipPt_stripLevel j s (by omega), flipPt_stripLevel j s (by omega),
        neg_zero, strandDepth_not, show 2 * r + 1 - 0 = 2 * r + 1 by omega,
        show 2 * r + 1 - 1 = 2 * r by omega, segment_symm]
  have h4 : (⋃ b : Bool, segment ℝ (flipPt (stripLevel j s (2 * r) b (strandDepth s (!b))))
      (flipPt (stripLevel j s (2 * r + 1) b 0))) =
      ⋃ b : Bool, segment ℝ (stripLevel j s 0 b 0)
        (stripLevel j s 1 b (strandDepth s b)) := by
    refine iUnion_congr fun b => ?_
    rw [flipPt_stripLevel j s (by omega), flipPt_stripLevel j s (by omega),
        neg_zero, strandDepth_not, Bool.not_not, show 2 * r + 1 - (2 * r) = 1 by omega,
        show 2 * r + 1 - (2 * r + 1) = 0 by omega, segment_symm]
  have h2 : (⋃ k : Fin r, ⋃ b : Bool,
      segment ℝ (flipPt (stripLevel j s (2 * k.val + 1) b (strandDepth s b)))
        (flipPt (stripLevel j s (2 * k.val + 2) (!b) (strandDepth s b)))) =
      ⋃ k : Fin r, ⋃ b : Bool,
        segment ℝ (stripLevel j s (2 * k.val + 1) b (strandDepth s b))
          (stripLevel j s (2 * k.val + 2) (!b) (strandDepth s b)) := by
    ext x; simp only [mem_iUnion]
    constructor
    · rintro ⟨k, b, hk⟩
      rw [flipPt_stripLevel j s (by omega), flipPt_stripLevel j s (by omega),
          strandDepth_not, segment_symm] at hk
      refine ⟨⟨r - 1 - k.val, by omega⟩, !b, ?_⟩
      simpa [show 2 * (r - 1 - k.val) + 1 = 2 * r + 1 - (2 * k.val + 2) by omega,
             show 2 * (r - 1 - k.val) + 2 = 2 * r + 1 - (2 * k.val + 1) by omega] using hk
    · rintro ⟨k, b, hk⟩
      refine ⟨⟨r - 1 - k.val, by omega⟩, !b, ?_⟩
      rw [flipPt_stripLevel j s (by omega), flipPt_stripLevel j s (by omega),
          strandDepth_not, Bool.not_not,
          show 2 * r + 1 - (2 * (r - 1 - k.val) + 2) = 2 * k.val + 1 by omega,
          show 2 * r + 1 - (2 * (r - 1 - k.val) + 1) = 2 * k.val + 2 by omega,
          segment_symm]
      exact hk
  have h3 : (⋃ k : Fin (r - 1), ⋃ b : Bool,
      segment ℝ (flipPt (stripLevel j s (2 * k.val + 2) b (strandDepth s (!b))))
        (flipPt (stripLevel j s (2 * k.val + 3) b (strandDepth s b)))) =
      ⋃ k : Fin (r - 1), ⋃ b : Bool,
        segment ℝ (stripLevel j s (2 * k.val + 2) b (strandDepth s (!b)))
          (stripLevel j s (2 * k.val + 3) b (strandDepth s b)) := by
    ext x; simp only [mem_iUnion]
    constructor
    · rintro ⟨k, b, hk⟩
      rw [flipPt_stripLevel j s (by omega), flipPt_stripLevel j s (by omega),
          strandDepth_not, strandDepth_not, Bool.not_not, segment_symm] at hk
      refine ⟨⟨r - 2 - k.val, by omega⟩, b, ?_⟩
      simpa [show 2 * (r - 2 - k.val) + 2 = 2 * r + 1 - (2 * k.val + 3) by omega,
             show 2 * (r - 2 - k.val) + 3 = 2 * r + 1 - (2 * k.val + 2) by omega] using hk
    · rintro ⟨k, b, hk⟩
      refine ⟨⟨r - 2 - k.val, by omega⟩, b, ?_⟩
      rw [flipPt_stripLevel j s (by omega), flipPt_stripLevel j s (by omega),
          strandDepth_not, strandDepth_not, Bool.not_not,
          show 2 * r + 1 - (2 * (r - 2 - k.val) + 3) = 2 * k.val + 2 by omega,
          show 2 * r + 1 - (2 * (r - 2 - k.val) + 2) = 2 * k.val + 3 by omega,
          segment_symm]
      exact hk
  rw [h1, h2, h3, h4]
  ac_rfl

/-! Connecting `firstEdge` direction to `foot` direction inside `column j s`! -/

lemma shift_wire_comp (k1 k2 : ℝ) (e : Wire) :
    (shift k1).wire ((shift k2).wire e) = (shift (k1 + k2)).wire e := by
  rcases e with ⟨⟨a1, a2⟩, ⟨b1, b2⟩, m⟩
  simp only [Stretch.wire, Stretch.node, shift_shift, image_image]
  congr 1
  ext ⟨s, z⟩
  simp [shift]

lemma shift_zero_wire (e : Wire) : (shift 0).wire e = e := by
  rcases e with ⟨⟨a1, a2⟩, ⟨b1, b2⟩, m⟩
  simp only [Stretch.wire, Stretch.node, shift_none]
  congr 1
  ext ⟨s, z⟩
  simp [shift]

lemma ordinary_foot_dir {C : Type} {A : Ink C} {a : ℝ} (k : ℕ) (h : Traffic A (ordinary k a)) :
    (∀ b, (shift (2 * (k : ℝ))).wire (foot b) ∈ ordinary k a) ∧
    (0 < k → (A.dir (enter a false) = A.dir (enter a true) ↔
      A.dir ((shift (2 * (k : ℝ))).wire (foot false)) =
      A.dir ((shift (2 * (k : ℝ))).wire (foot true)))) := by
  induction k generalizing a A with
  | zero =>
    refine ⟨fun b => ?_, fun h0 => (Nat.lt_irrefl 0 h0).elim⟩
    rw [Nat.cast_zero, mul_zero, shift_zero_wire]; exact foot_mem b
  | succ k ih =>
    rw [ordinary] at h
    have h0 := h.sub subset_union_left
    have h1 := (shift 2).traffic (h.sub subset_union_right)
    obtain ⟨hmem_ih, hdir_ih⟩ := ih h1
    have hfoot_mem : ∀ b, (shift (2 * ((k + 1 : ℕ) : ℝ))).wire (foot b) ∈ ordinary (k + 1) a := by
      intro b
      rw [ordinary]
      right
      have heq : (shift (2 * ((k + 1 : ℕ) : ℝ))).wire (foot b) =
          (shift 2).wire ((shift (2 * (k : ℝ))).wire (foot b)) := by
        rw [shift_wire_comp]; congr 1; push_cast; ring
      rw [heq]
      exact (shift 2).mem (hmem_ih b)
    refine ⟨hfoot_mem, fun _ => ?_⟩
    cases k with
    | zero =>
      have pass : ∀ b, A.dir (enter a b) = A.dir ((shift 2).wire (foot (!b))) := by
        intro b
        rw [enter_dir h0]
        apply h.step _ (Or.inl (diag_mem a b)) _ (Or.inr ((shift 2).mem (foot_mem (!b))))
        change port 1 2 (!b) = (shift 2).node (port 1 0 (!b))
        rw [port_slide, add_zero]
      have h2 : (2 * ((0 + 1 : ℕ) : ℝ)) = 2 := by norm_num
      rw [h2, pass false, pass true, eq_comm]
      rfl
    | succ k' =>
      have pass : ∀ b, A.dir (enter a b) = ((shift 2).pull A).dir (enter 1 (!b)) := by
        intro b
        rw [enter_dir h0]
        have g : enter 1 (!b) ∈ ordinary (k' + 1) 1 := Or.inl (enter_mem _ _)
        apply h.step _ (Or.inl (diag_mem a b)) _ (Or.inr ((shift 2).mem g))
        change port 1 2 (!b) = (shift 2).node (port 1 0 (!b))
        rw [port_slide, add_zero]
      have hfoot_eq : ∀ b, ((shift 2).pull A).dir ((shift (2 * ((k' + 1 : ℕ) : ℝ))).wire (foot b)) =
          A.dir ((shift (2 * ((k' + 2 : ℕ) : ℝ))).wire (foot b)) := by
        intro b
        change A.dir ((shift 2).wire ((shift (2 * ((k' + 1 : ℕ) : ℝ))).wire (foot b))) = _
        rw [shift_wire_comp]; congr 2; push_cast; ring
      rw [pass false, pass true, eq_comm]
      simp only [Bool.not_true, Bool.not_false]
      rw [hdir_ih (Nat.succ_pos k'), hfoot_eq false, hfoot_eq true]

lemma blocks_foot_dir {C : Type} {A : Ink C} {a : ℝ} (p l : ℕ) (hl : 0 < l)
    (h : Traffic A (blocks p l a)) :
    (∀ b, (shift (2 * ((2 * p + l : ℕ) : ℝ))).wire (foot b) ∈ blocks p l a) ∧
    (A.dir (firstEdge p a false) = A.dir (firstEdge p a true) ↔
      A.dir ((shift (2 * ((2 * p + l : ℕ) : ℝ))).wire (foot false)) =
      A.dir ((shift (2 * ((2 * p + l : ℕ) : ℝ))).wire (foot true))) := by
  induction p generalizing a A with
  | zero =>
    simp only [blocks, mul_zero, zero_add] at h ⊢
    obtain ⟨hm, hd⟩ := ordinary_foot_dir l h
    exact ⟨hm, by simpa [firstEdge] using hd hl⟩
  | succ p ih =>
    rw [blocks] at h
    have h0 := h.sub subset_union_left
    have h1 := (shift 4).traffic (h.sub subset_union_right)
    obtain ⟨hmem_ih, hdir_ih⟩ := ih h1
    have hshift : ∀ b, (shift (2 * ((2 * (p + 1) + l : ℕ) : ℝ))).wire (foot b) =
        (shift 4).wire ((shift (2 * ((2 * p + l : ℕ) : ℝ))).wire (foot b)) := by
      intro b; rw [shift_wire_comp]; congr 1; push_cast; ring
    refine ⟨fun b => by rw [blocks, hshift b]; exact Or.inr ((shift 4).mem (hmem_ih b)), ?_⟩
    have hL : A.dir (firstEdge (p + 1) a false) = ((shift 4).pull A).dir (firstEdge p 1 false) := by
      change A.dir (m0 a) = _
      exact (double_out h0).1.trans (h.step _ (Or.inl (inM7 a)) _
        (Or.inr ((shift 4).mem (first_mem p hl 1 false))) (by
          change port 1 4 false = (shift 4).node (firstEdge p 1 false).a
          rw [first_node, port_slide, add_zero]))
    have hR : A.dir (firstEdge (p + 1) a true) = ((shift 4).pull A).dir (firstEdge p 1 true) := by
      change A.dir (m1 a) = _
      exact (double_out h0).2.trans (h.step _ (Or.inl (inM6 a)) _
        (Or.inr ((shift 4).mem (first_mem p hl 1 true))) (by
          change port 1 4 true = (shift 4).node (firstEdge p 1 true).a
          rw [first_node, port_slide, add_zero]))
    rw [hL, hR, hdir_ih]
    simp only [Stretch.pull, comp_apply, hshift]

lemma column_flipped_profile {n : ℕ} {P : PolygonalLink n} {C : Type} {A : Ink C}
    {σ aL aR : ℝ} {j : ℕ} {s : Strip}
    (hs : Sign σ) (h : Allowed σ s) (ho : Orients P j s)
    (hx1 : aL + 3 / 2 ≤ 4 * (j : ℝ)) (hx2 : 4 * (j : ℝ) + 1 ≤ aR)
    (hf : Flow P A (pullSet (stage1 σ aL aR 1) (column j s)))
    (ht : Traffic (pushInk (stage1 σ aL aR 1) A) (column j s)) :
    Profile ((pushInk (stage1 σ aL aR 1) A).seen (column j s))
      (edgeColors (pushInk (stage1 σ aL aR 1) A) j true)
      (edgeColors (pushInk (stage1 σ aL aR 1) A) j false) s.1 (charge s) := by
  let S := stage1 σ aL aR 1
  let A' := pushInk S A
  let g := placeStrip j s
  obtain ⟨hmem_foot, hdir_foot⟩ := blocks_foot_dir (pairs s) (leftCount s) h.split.2 (g.traffic ht)
  rw [h.split.1] at hmem_foot hdir_foot
  have hfoot_dir : ∀ b, (g.pull A').dir ((shift (2 * (s.2.natAbs : ℝ))).wire (foot b)) = true ↔
      ¬ pointsDown P j s b := by
    intro b
    let w := g.wire ((shift (2 * (s.2.natAbs : ℝ))).wire (foot b))
    have hw_mem : w ∈ column j s := g.mem (hmem_foot b)
    have ha_src : w.a.src = stripLevel j s (2 * s.2.natAbs) b (strandDepth s (!b)) := by
      have := port_at j s s.2.natAbs 0 1 b
      simp only [Nat.cast_zero, Nat.add_zero] at this
      change g.place ((shift (2 * (s.2.natAbs : ℝ))).place (port 1 0 b).src) = _
      rw [this]; cases b <;> simp [depth_side]
    have hb_src : w.b.src = stripLevel j s (2 * s.2.natAbs + 1) b 0 := by
      have := port_at j s s.2.natAbs 1 0 b
      simp only [Nat.cast_one] at this
      change g.place ((shift (2 * (s.2.natAbs : ℝ))).place (port 0 1 b).src) = _
      rw [this]; cases b <;> simp
    have hSa : S.symm w.a.src = stripLevel j s 1 b (strandDepth s b) := by
      rw [ha_src, stage1_middle_symm hs]
      · rw [flipPt_stripLevel j s (by omega), strandDepth_not, Bool.not_not,
            show 2 * s.2.natAbs + 1 - 2 * s.2.natAbs = 1 by omega]
      · simp only [stripLevel, cart0]; linarith [(lane_range j b).1]
      · simp only [stripLevel, cart0]; linarith [(lane_range j b).2]
      · simp only [stripLevel, cart1, stripHeight]
        have hpos : (0 : ℝ) < 2 * (s.2.natAbs : ℝ) + 1 := by positivity
        exact ⟨by rw [sub_nonneg, div_le_one hpos]; push_cast; linarith, by rw [sub_le_self_iff]; positivity⟩
      · simp only [stripLevel, cart2]; cases b <;> cases hlo : leftOver s <;> norm_num [strandDepth, hlo]
    have hSb : S.symm w.b.src = stripLevel j s 0 b 0 := by
      rw [hb_src, stage1_middle_symm hs]
      · rw [flipPt_stripLevel j s (by omega), neg_zero,
            show 2 * s.2.natAbs + 1 - (2 * s.2.natAbs + 1) = 0 by omega]
      · simp only [stripLevel, cart0]; linarith [(lane_range j b).1]
      · simp only [stripLevel, cart0]; linarith [(lane_range j b).2]
      · simp only [stripLevel, cart1, stripHeight]
        have hpos : (0 : ℝ) < 2 * (s.2.natAbs : ℝ) + 1 := by positivity
        have : (2 * (s.2.natAbs : ℝ) + 1) / (2 * (s.2.natAbs : ℝ) + 1) = 1 := div_self hpos.ne'
        push_cast; rw [this, sub_self]; exact j0
      · simp only [stripLevel, cart2]; norm_num
    have hpmem := mem_image_of_mem (pullWire S) hw_mem
    have hAl := hf.along _ hpmem
    have hCord := hf.cord _ hpmem
    change A'.dir w = true ↔ ¬ pointsDown P j s b
    have hrev : Aligned P (!(A'.dir w)) (stripLevel j s 0 b 0) (stripLevel j s 1 b (strandDepth s b)) := by
      have := hAl.rev
      change Aligned P (!(A'.dir w)) (S.symm w.b.src) (S.symm w.a.src) at this
      rwa [hSa, hSb] at this
    have hfol : pointsDown P j s b ↔ (!A'.dir w) = true := by
      unfold pointsDown
      exact hrev.follows_iff
        (by rw [← hSa, ← hSb, segment_symm]; exact hCord.1)
        (by rw [← hSa, ← hSb]; exact hCord.2.symm)
    rw [hfol]
    cases A'.dir w <;> simp
  have hd : ((g.pull A').dir (firstEdge (pairs s) 0 false) =
      (g.pull A').dir (firstEdge (pairs s) 0 true)) ↔ s.1 = true := by
    rw [hdir_foot]
    unfold Orients at ho
    rw [← ho]
    have hf0 := hfoot_dir false
    have hf1 := hfoot_dir true
    cases h0 : (g.pull A').dir ((shift (2 * (s.2.natAbs : ℝ))).wire (foot false)) <;>
      cases h1 : (g.pull A').dir ((shift (2 * (s.2.natAbs : ℝ))).wire (foot true)) <;>
      simp_all
  have hh := col_profile_aux h.split.2 j0 (g.traffic ht) hd rfl rfl h.split.1
  have h0 : ports (g.pull A') 0 0 = edgeColors A' j true := by
    funext b; exact congrArg A'.atN (top_port j s b)
  have h1 : ports (g.pull A') 0 (depth s.2.natAbs) = edgeColors A' j false := by
    funext b; exact congrArg A'.atN (floor_port j s b)
  unfold LocalProfile at hh
  rw [h0, h1, ← g.seen] at hh
  exact hh

end H3Stage

end

open Set Function Topology OMA.S_arxiv_2407_00238 Pretzel H3Work H3Stage

noncomputable section

namespace H3Profiles

/-! ### Part 4A: Polyline chains and local profiles of g1Int, g2Int, g3Int -/

def chainOk : List Wire → Prop
  | [] => True
  | [_] => True
  | e :: f :: rest => e.b = f.a ∧ chainOk (f :: rest)

lemma mkPolyInt_go_chainOk (i : ℕ) (src dst : List (ℤ × ℤ × ℤ))
    (marks : List (ℕ × ℤ × ℤ × ℤ × ℤ)) :
    chainOk ((mkPolyInt.go marks i src dst).map IntWire.toWire) := by
  induction src generalizing i dst with
  | nil => simp [mkPolyInt.go, chainOk]
  | cons a as ih =>
    cases as with
    | nil => simp [mkPolyInt.go, chainOk]
    | cons a' as' =>
      cases dst with
      | nil => simp [mkPolyInt.go, chainOk]
      | cons c cs =>
        cases cs with
        | nil => simp [mkPolyInt.go, chainOk]
        | cons c' cs' =>
          have hih := ih (i + 1) (c' :: cs')
          cases as' with
          | nil => simp [mkPolyInt.go, chainOk]
          | cons a'' as'' =>
            cases cs' with
            | nil => simp [mkPolyInt.go, chainOk]
            | cons c'' cs'' =>
              simp only [mkPolyInt.go, List.map_cons, chainOk] at hih ⊢
              exact ⟨rfl, hih⟩

lemma mkPolyInt_chainOk (src dst : List (ℤ × ℤ × ℤ)) (marks : List (ℕ × ℤ × ℤ × ℤ × ℤ)) :
    chainOk ((mkPolyInt src dst marks).map IntWire.toWire) :=
  mkPolyInt_go_chainOk 0 src dst marks

lemma chainOk_drop {ws : List Wire} (h : chainOk ws) (n : ℕ) : chainOk (ws.drop n) := by
  induction n generalizing ws with
  | zero => simpa using h
  | succ n ih =>
    cases ws with
    | nil => simp [chainOk]
    | cons e rest =>
      cases rest with
      | nil => simp [chainOk]
      | cons f rest' =>
        simp only [List.drop_succ_cons]
        exact ih h.2

lemma chainOk_take {ws : List Wire} (h : chainOk ws) (n : ℕ) : chainOk (ws.take n) := by
  induction n generalizing ws with
  | zero => simp [chainOk]
  | succ n ih =>
    cases ws with
    | nil => simp [chainOk]
    | cons e rest =>
      cases rest with
      | nil => simp [chainOk]
      | cons f rest' =>
        cases n with
        | zero => simp [chainOk]
        | succ m =>
          simp only [List.take_succ_cons, chainOk]
          exact ⟨h.1, ih h.2⟩

lemma chain_dir {C : Type} {A : Ink C} {E : Set Wire} (ht : Traffic A E)
    {ws : List Wire} (hmem : ∀ w ∈ ws, w ∈ E) (hch : chainOk ws) :
    ∀ w1 ∈ ws, ∀ w2 ∈ ws, A.dir w1 = A.dir w2 := by
  induction ws with
  | nil => intro w1 h1; simp at h1
  | cons e rest ih =>
    cases rest with
    | nil =>
      intro w1 h1 w2 h2
      simp only [List.mem_singleton] at h1 h2
      rw [h1, h2]
    | cons f rest' =>
      have hef : A.dir e = A.dir f :=
        ht.step e (hmem e (List.mem_cons_self ..)) f (hmem f (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hch.1
      have hrest := ih (fun w hw => hmem w (List.mem_cons_of_mem _ hw)) hch.2
      intro w1 h1 w2 h2
      rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
      · rfl
      · exact hef.trans (hrest f (List.mem_cons_self ..) w2 h2')
      · exact (hef.trans (hrest f (List.mem_cons_self ..) w1 h1')).symm
      · exact hrest w1 h1' w2 h2'

lemma chain_plain {C : Type} {A : Ink C} {E : Set Wire} (ht : Traffic A E)
    {ws : List Wire} (hne : ws ≠ []) (hmem : ∀ w ∈ ws, w ∈ E) (hch : chainOk ws)
    (hmk : ∀ w ∈ ws, w.marks = ∅) :
    A.atN (ws.head hne).a = A.atN (ws.getLast hne).b ∧
    ∀ w ∈ ws, ShowsIn A w {A.atN (ws.head hne).a} := by
  induction ws with
  | nil => exact (hne rfl).elim
  | cons e rest ih =>
    cases rest with
    | nil =>
      have he := hmem e (List.mem_cons_self ..)
      have hm := hmk e (List.mem_cons_self ..)
      refine ⟨ht.plain he hm, fun w hw => ?_⟩
      rw [List.mem_singleton.mp hw]
      exact ht.clear he hm rfl
    | cons f rest' =>
      have he := hmem e (List.mem_cons_self ..)
      have hm := hmk e (List.mem_cons_self ..)
      have hpe : A.atN e.a = A.atN e.b := ht.plain he hm
      have hih := ih (List.cons_ne_nil f rest')
        (fun w hw => hmem w (List.mem_cons_of_mem _ hw)) hch.2
        (fun w hw => hmk w (List.mem_cons_of_mem _ hw))
      have heq_ab : A.atN e.a = A.atN f.a := hpe.trans (congrArg A.atN hch.1)
      refine ⟨heq_ab.trans hih.1, fun w hw => ?_⟩
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact ht.clear he hm rfl
      · intro t ht' b
        have h1 := hih.2 w hw' t ht' b
        simp only [mem_singleton_iff] at h1 ⊢
        exact h1.trans heq_ab.symm

lemma showsIn_mono {C : Type} {A : Ink C} {w : Wire} {S T : Set C}
    (hsub : S ⊆ T) (h : ShowsIn A w S) : ShowsIn A w T :=
  fun t ht b => hsub (h t ht b)

lemma all_none_marks {ws : List IntWire} (h : ws.all (fun w => w.mark.isNone) = true) :
    ∀ w ∈ ws.map IntWire.toWire, w.marks = ∅ := by
  intro w hw
  obtain ⟨iw, hiw, rfl⟩ := List.mem_map.mp hw
  have h1 := List.all_eq_true.mp h iw hiw
  cases hm : iw.mark with
  | none => simp [IntWire.toWire, hm]
  | some _ => simp [hm] at h1

lemma mem_wireSet_iff {ws : List IntWire} {w : Wire} :
    w ∈ wireSet ws ↔ w ∈ ws.map IntWire.toWire := by
  simp [wireSet]

/-! Local profiles of g1Int, g2Int, g3Int! -/

def g1L1I : List IntWire := mkPolyInt g1L1Src g1L1Dst []
def g1L2I : List IntWire := mkPolyInt g1L2Src g1L2Dst []
def g2B1I : List IntWire := mkPolyInt g2B1Src g2B1Dst [(7, 3, 7, -6, 7), (11, 3, 4, 1, 3)]
def g2B2I : List IntWire := mkPolyInt g2B2Src g2B2Dst [(1, 4, 7, -1, 1), (3, 1, 3, 5, 4)]
def g3A1I : List IntWire := mkPolyInt g3A1Src g3A1Dst [(5, 3, 7, -6, 7), (9, 1, 10, 1, 3)]

private lemma iw_turn_check {w1 w2 : IntWire} {s t : ℝ} {cx1 cy1 cz1 dx1 dy1 dz1 cx2 cy2 cz2 dx2 dy2 dz2 : ℤ}
    (hc1 : w1.cx = cx1) (hc2 : w1.cy = cy1) (hc3 : w1.cz = cz1)
    (hd1 : w1.dx = dx1) (hd2 : w1.dy = dy1) (hd3 : w1.dz = dz1)
    (he1 : w2.cx = cx2) (he2 : w2.cy = cy2) (he3 : w2.cz = cz2)
    (hf1 : w2.dx = dx2) (hf2 : w2.dy = dy2) (hf3 : w2.dz = dz2)
    (hx : (1 - s) * (cx1 : ℝ) + s * dx1 = (1 - t) * cx2 + t * dx2)
    (hy : (1 - s) * (cy1 : ℝ) + s * dy1 = (1 - t) * cy2 + t * dy2)
    (hz : (1 - s) * (cz1 : ℝ) + s * dz1 ≠ (1 - t) * cz2 + t * dz2) :
    projectsTogether (w1.toWire.dst s) (w2.toWire.dst t) ∧ w1.toWire.dst s 2 ≠ w2.toWire.dst t 2 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [iw_dst0, iw_dst0, hc1, hd1, he1, hf1, hx]
  · rw [iw_dst1, iw_dst1, hc2, hd2, he2, hf2, hy]
  · rw [iw_dst2, iw_dst2, hc3, hd3, he3, hf3]
    intro h; apply hz; linarith

private lemma iw_marks_eq {w : IntWire} {sn sd zn zd : ℤ} (hm : w.mark = some (sn, sd, zn, zd)) :
    w.toWire.marks = {((sn : ℝ) / sd, (zn : ℝ) / zd)} := by
  simp [IntWire.toWire, hm]

set_option maxHeartbeats 800000 in
lemma g1_profile_local {C : Type} {A : Ink C} (ht : Traffic A (wireSet g1Int)) :
    Profile (A.seen (wireSet g1Int))
      (fun b => A.atN (if b then dot (5 / 2) 1 0 else dot 0 1 0))
      (fun b => A.atN (if b then dot (5 / 2) 0 0 else dot 0 0 0)) false 0 := by
  let L1 := g1L1I.map IntWire.toWire
  let L2 := g1L2I.map IntWire.toWire
  have hmem1 : ∀ w ∈ L1, w ∈ wireSet g1Int := fun w hw => by
    rw [mem_wireSet_iff, g1Int, List.map_append]; exact List.mem_append_left _ hw
  have hmem2 : ∀ w ∈ L2, w ∈ wireSet g1Int := fun w hw => by
    rw [mem_wireSet_iff, g1Int, List.map_append]; exact List.mem_append_right _ hw
  have hch1 : chainOk L1 := mkPolyInt_chainOk _ _ _
  have hch2 : chainOk L2 := mkPolyInt_chainOk _ _ _
  have hmk1 : ∀ w ∈ L1, w.marks = ∅ := all_none_marks (by decide)
  have hmk2 : ∀ w ∈ L2, w.marks = ∅ := all_none_marks (by decide)
  obtain ⟨heq1, hsh1⟩ := chain_plain ht (by decide) hmem1 hch1 hmk1
  obtain ⟨heq2, hsh2⟩ := chain_plain ht (by decide) hmem2 hch2 hmk2
  have hTL : (L1.head (by decide)).a = dot 0 1 0 := by
    change (⟨mkPt 0 60 0, mkPt 0 60 0⟩ : Node) = dot 0 1 0
    simp only [mkPt, sc, dot]; congr 1 <;> norm_num
  have hTR : (L1.getLast (by decide)).b = dot (5 / 2) 1 0 := by
    change (⟨mkPt 150 60 0, mkPt 150 60 0⟩ : Node) = dot (5 / 2) 1 0
    simp only [mkPt, sc, dot]; congr 1 <;> norm_num
  have hBL : (L2.head (by decide)).a = dot 0 0 0 := by
    change (⟨mkPt 0 0 0, mkPt 0 0 0⟩ : Node) = dot 0 0 0
    simp only [mkPt, sc, dot]; congr 1 <;> norm_num
  have hBR : (L2.getLast (by decide)).b = dot (5 / 2) 0 0 := by
    change (⟨mkPt 150 0 0, mkPt 150 0 0⟩ : Node) = dot (5 / 2) 0 0
    simp only [mkPt, sc, dot]; congr 1 <;> norm_num
  rw [hTL, hTR] at heq1
  rw [hBL, hBR] at heq2
  refine ⟨by simp, fun _ => ⟨heq1, heq2⟩, zero_cost fun w hw => ?_⟩
  rw [mem_wireSet_iff, g1Int, List.map_append, List.mem_append] at hw
  rcases hw with hw1 | hw2
  · exact showsIn_mono (fun x hx => by
      rw [mem_singleton_iff.mp hx, hTL]; exact Or.inl ⟨false, rfl⟩) (hsh1 w hw1)
  · exact showsIn_mono (fun x hx => by
      rw [mem_singleton_iff.mp hx, hBL]; exact Or.inr ⟨false, rfl⟩) (hsh2 w hw2)

set_option maxHeartbeats 800000 in
lemma g2_profile_local {C : Type} {A : Ink C} (ht : Traffic A (wireSet g2Int))
    (hdir : A.dir (g2B1I[10].toWire) = A.dir (g2B2I[0].toWire)) :
    Profile (A.seen (wireSet g2Int))
      (fun b => A.atN (if b then dot 5 1 0 else dot (21 / 10) 1 0))
      (fun b => A.atN (if b then dot 5 0 0 else dot (21 / 10) 0 0)) true 0 := by
  let B1 := g2B1I.map IntWire.toWire
  let B2 := g2B2I.map IntWire.toWire
  have hmem1 : ∀ w ∈ B1, w ∈ wireSet g2Int := fun w hw => by
    rw [mem_wireSet_iff, g2Int, List.map_append]; exact List.mem_append_left _ hw
  have hmem2 : ∀ w ∈ B2, w ∈ wireSet g2Int := fun w hw => by
    rw [mem_wireSet_iff, g2Int, List.map_append]; exact List.mem_append_right _ hw
  have hch1 : chainOk B1 := mkPolyInt_chainOk _ _ _
  have hch2 : chainOk B2 := mkPolyInt_chainOk _ _ _
  have hd1 := chain_dir ht hmem1 hch1
  have hd2 := chain_dir ht hmem2 hch2
  let w1a := g2B1I[7].toWire
  let w1b := g2B1I[11].toWire
  let w2a := g2B2I[1].toWire
  let w2b := g2B2I[3].toWire
  have hw1a : w1a ∈ wireSet g2Int := hmem1 _ (List.mem_map_of_mem (by decide))
  have hw1b : w1b ∈ wireSet g2Int := hmem1 _ (List.mem_map_of_mem (by decide))
  have hw2a : w2a ∈ wireSet g2Int := hmem2 _ (List.mem_map_of_mem (by decide))
  have hw2b : w2b ∈ wireSet g2Int := hmem2 _ (List.mem_map_of_mem (by decide))
  have hdir1a : A.dir w1a = A.dir w2a :=
    (hd1 w1a (List.mem_map_of_mem (by decide)) _ (List.mem_map_of_mem (by decide))).trans
      (hdir.trans (hd2 _ (List.mem_map_of_mem (by decide)) w2a (List.mem_map_of_mem (by decide))))
  have hdir1b : A.dir w1b = A.dir w2b :=
    (hd1 w1b (List.mem_map_of_mem (by decide)) _ (List.mem_map_of_mem (by decide))).trans
      (hdir.trans (hd2 _ (List.mem_map_of_mem (by decide)) w2b (List.mem_map_of_mem (by decide))))
  let p1_pre := (g2B1I.take 7).map IntWire.toWire
  let p1_mid := ((g2B1I.drop 8).take 3).map IntWire.toWire
  let p1_post := (g2B1I.drop 12).map IntWire.toWire
  let p2_post := (g2B2I.drop 4).map IntWire.toWire
  have hsub_pre : ∀ w ∈ p1_pre, w ∈ wireSet g2Int := fun w hw => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    exact hmem1 _ (List.mem_map_of_mem (List.mem_of_mem_take hx))
  have hsub_mid : ∀ w ∈ p1_mid, w ∈ wireSet g2Int := fun w hw => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    exact hmem1 _ (List.mem_map_of_mem (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
  have hsub_post : ∀ w ∈ p1_post, w ∈ wireSet g2Int := fun w hw => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    exact hmem1 _ (List.mem_map_of_mem (List.mem_of_mem_drop hx))
  have hsub_p2post : ∀ w ∈ p2_post, w ∈ wireSet g2Int := fun w hw => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    exact hmem2 _ (List.mem_map_of_mem (List.mem_of_mem_drop hx))
  obtain ⟨heq_1pre, hsh_1pre⟩ := chain_plain ht (by decide) hsub_pre
    (by change chainOk ((g2B1I.take 7).map IntWire.toWire); rw [List.map_take]; exact chainOk_take hch1 7)
    (all_none_marks (by decide))
  obtain ⟨heq_1mid, hsh_1mid⟩ := chain_plain ht (by decide) hsub_mid
    (by change chainOk (((g2B1I.drop 8).take 3).map IntWire.toWire); rw [List.map_take, List.map_drop]; exact chainOk_take (chainOk_drop hch1 8) 3)
    (all_none_marks (by decide))
  obtain ⟨heq_1post, hsh_1post⟩ := chain_plain ht (by decide) hsub_post
    (by change chainOk ((g2B1I.drop 12).map IntWire.toWire); rw [List.map_drop]; exact chainOk_drop hch1 12)
    (all_none_marks (by decide))
  obtain ⟨heq_2post, hsh_2post⟩ := chain_plain ht (by decide) hsub_p2post
    (by change chainOk ((g2B2I.drop 4).map IntWire.toWire); rw [List.map_drop]; exact chainOk_drop hch2 4)
    (all_none_marks (by decide))
  have h2_0 : A.atN (g2B2I[0].toWire).a = A.atN w2a.a :=
    ht.plain (e := g2B2I[0].toWire) (hmem2 _ (List.mem_map_of_mem (by decide))) rfl
  have h2_2 : A.atN w2a.b = A.atN w2b.a :=
    ht.plain (e := g2B2I[2].toWire) (hmem2 _ (List.mem_map_of_mem (by decide))) rfl
  have hr1a := ht.one hw1a (s := 3 / 7) (by norm_num [K])
    (hit_only (z := -6 / 7) (by rw [iw_marks_eq (sn := 3) (sd := 7) (zn := -6) (zd := 7) rfl]; norm_num))
  have hr1b := ht.one hw1b (s := 3 / 4) (by norm_num [K])
    (hit_only (z := 1 / 3) (by rw [iw_marks_eq (sn := 3) (sd := 4) (zn := 1) (zd := 3) rfl]; norm_num))
  have hr2a := ht.one hw2a (s := 4 / 7) (by norm_num [K])
    (hit_only (z := -1) (by rw [iw_marks_eq (sn := 4) (sd := 7) (zn := -1) (zd := 1) rfl]; norm_num))
  have hr2b := ht.one hw2b (s := 1 / 3) (by norm_num [K])
    (hit_only (z := 5 / 4) (by rw [iw_marks_eq (sn := 1) (sd := 3) (zn := 5) (zd := 4) rfl]; norm_num))
  have ht1 := iw_turn_check (w1 := g2B1I[7]) (w2 := g2B2I[1]) (s := 3 / 7) (t := 4 / 7)
    (cx1 := 240) (cy1 := 54) (cz1 := -60) (dx1 := 300) (dy1 := 33) (dz1 := -60)
    (cx2 := 300) (cy2 := 57) (cz2 := -60) (dx2 := 240) (dy2 := 36) (dz2 := -45)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num)
  have ht2 := iw_turn_check (w1 := g2B1I[11]) (w2 := g2B2I[3]) (s := 3 / 4) (t := 1 / 3)
    (cx1 := 258) (cy1 := 24) (cz1 := 75) (dx1 := 234) (dy1 := 24) (dz1 := 75)
    (cx2 := 240) (cy2 := 30) (cz2 := 0) (dx2 := 240) (dy2 := 12) (dz2 := 60)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num)
  have hc1 := ht.turn w1a hw1a w2a hw2a (3 / 7) (by norm_num [J]) (4 / 7) (by norm_num [J]) ht1.1 ht1.2
  have hc2 := ht.turn w1b hw1b w2b hw2b (3 / 4) (by norm_num [J]) (1 / 3) (by norm_num [J]) ht2.1 ht2.2
  have hTL_node : (p1_pre.head (by decide)).a = dot (21 / 10) 1 0 := by
    change (⟨mkPt 126 60 0, mkPt 126 60 0⟩ : Node) = _; simp only [mkPt, sc, dot]; congr 1 <;> norm_num
  have hBL_node : (p1_post.getLast (by decide)).b = dot (21 / 10) 0 0 := by
    change (⟨mkPt 126 0 0, mkPt 126 0 0⟩ : Node) = _; simp only [mkPt, sc, dot]; congr 1 <;> norm_num
  have hTR_node : (g2B2I[0].toWire).a = dot 5 1 0 := by
    change (⟨mkPt 300 60 0, mkPt 300 60 0⟩ : Node) = _; simp only [mkPt, sc, dot]; congr 1 <;> norm_num
  have hBR_node : (p2_post.getLast (by decide)).b = dot 5 0 0 := by
    change (⟨mkPt 300 0 0, mkPt 300 0 0⟩ : Node) = _; simp only [mkPt, sc, dot]; congr 1 <;> norm_num
  have eTL : A.atN (dot (21 / 10) 1 0) = A.atN w1a.a := hTL_node ▸ heq_1pre
  have eM1 : A.atN w1a.b = A.atN w1b.a := heq_1mid
  have eBL : A.atN w1b.b = A.atN (dot (21 / 10) 0 0) := hBL_node ▸ heq_1post
  have eTR : A.atN (dot 5 1 0) = A.atN w2a.a := hTR_node ▸ h2_0
  have eM2 : A.atN w2a.b = A.atN w2b.a := h2_2
  have eBR : A.atN w2b.b = A.atN (dot 5 0 0) := hBR_node ▸ heq_2post
  have g_TL_M2 : A.atN w1a.a = A.atN w2a.b := glue hc1 hr1a.first hr2a.last (by rw [hdir1a, Bool.not_not])
  have g_M1_TR : A.atN w1a.b = A.atN w2a.a := glue hc1 hr1a.last hr2a.first (by rw [hdir1a])
  have g_M1_BR : A.atN w1b.a = A.atN w2b.b := glue hc2 hr1b.first hr2b.last (by rw [hdir1b, Bool.not_not])
  have g_BL_M2 : A.atN w1b.b = A.atN w2b.a := glue hc2 hr1b.last hr2b.first (by rw [hdir1b])
  have hVertL : A.atN (dot (21 / 10) 1 0) = A.atN (dot (21 / 10) 0 0) :=
    eTL.trans (g_TL_M2.trans (eM2.trans (g_BL_M2.symm.trans eBL)))
  have hVertR : A.atN (dot 5 1 0) = A.atN (dot 5 0 0) :=
    eTR.trans (g_M1_TR.symm.trans (eM1.trans (g_M1_BR.trans eBR)))
  refine ⟨fun _ b => by cases b; exact hVertL; exact hVertR, by simp, zero_cost fun w hw => ?_⟩
  let u : Bool → C := fun b => A.atN (if b then dot 5 1 0 else dot (21 / 10) 1 0)
  let v : Bool → C := fun b => A.atN (if b then dot 5 0 0 else dot (21 / 10) 0 0)
  have hBTL : A.atN (dot (21 / 10) 1 0) ∈ {x | Border u v x} := Or.inl ⟨false, rfl⟩
  have hBTR : A.atN (dot 5 1 0) ∈ {x | Border u v x} := Or.inl ⟨true, rfl⟩
  have hBBL : A.atN (dot (21 / 10) 0 0) ∈ {x | Border u v x} := Or.inr ⟨false, rfl⟩
  have hBBR : A.atN (dot 5 0 0) ∈ {x | Border u v x} := Or.inr ⟨true, rfl⟩
  have hB1a : A.atN w1a.a ∈ {x | Border u v x} := eTL ▸ hBTL
  have hB1ab : A.atN w1a.b ∈ {x | Border u v x} := (g_M1_TR.trans eTR.symm) ▸ hBTR
  have hB1ba : A.atN w1b.a ∈ {x | Border u v x} := eM1 ▸ hB1ab
  have hB1bb : A.atN w1b.b ∈ {x | Border u v x} := eBL.symm ▸ hBBL
  have hB2aa : A.atN w2a.a ∈ {x | Border u v x} := eTR ▸ hBTR
  have hB2ab : A.atN w2a.b ∈ {x | Border u v x} := g_TL_M2 ▸ hB1a
  have hB2ba : A.atN w2b.a ∈ {x | Border u v x} := eM2 ▸ hB2ab
  have hB2bb : A.atN w2b.b ∈ {x | Border u v x} := eBR.symm ▸ hBBR
  have hg2_split : g2Int = g2B1I.take 7 ++ [g2B1I[7]] ++ (g2B1I.drop 8).take 3 ++
      [g2B1I[11]] ++ g2B1I.drop 12 ++ [g2B2I[0], g2B2I[1], g2B2I[2], g2B2I[3]] ++ g2B2I.drop 4 := by
    decide
  rw [mem_wireSet_iff, hg2_split] at hw
  simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hw
  rcases hw with (((((h | rfl) | h) | rfl) | h) | (rfl | rfl | rfl | rfl)) | h
  · exact showsIn_mono (fun x hx => by rw [mem_singleton_iff.mp hx, hTL_node]; exact hBTL) (hsh_1pre w h)
  · exact hr1a.shows hB1a hB1ab
  · exact showsIn_mono (fun x hx => by rw [mem_singleton_iff.mp hx]; exact hB1ab) (hsh_1mid w h)
  · exact hr1b.shows hB1ba hB1bb
  · exact showsIn_mono (fun x hx => by rw [mem_singleton_iff.mp hx]; exact hB1bb) (hsh_1post w h)
  · exact ht.clear (e := g2B2I[0].toWire) (hmem2 _ (List.mem_map_of_mem (by decide))) rfl (hTR_node.symm ▸ hBTR)
  · exact hr2a.shows hB2aa hB2ab
  · exact ht.clear (e := g2B2I[2].toWire) (hmem2 _ (List.mem_map_of_mem (by decide))) rfl hB2ab
  · exact hr2b.shows hB2ba hB2bb
  · exact showsIn_mono (fun x hx => by rw [mem_singleton_iff.mp hx]; exact hB2bb) (hsh_2post w h)

set_option maxHeartbeats 800000 in
lemma g3_profile_local {C : Type} {A : Ink C} (ht : Traffic A (wireSet g3Int))
    (hdir : A.dir (g3A1I[8].toWire) = A.dir (g2B2I[0].toWire)) :
    Profile (A.seen (wireSet g3Int))
      (fun b => A.atN (if b then dot 5 1 0 else dot 0 1 0))
      (fun b => A.atN (if b then dot 5 0 0 else dot 0 0 0)) true 0 := by
  let A1 := g3A1I.map IntWire.toWire
  let B2 := g2B2I.map IntWire.toWire
  have hmem1 : ∀ w ∈ A1, w ∈ wireSet g3Int := fun w hw => by
    rw [mem_wireSet_iff, g3Int, List.map_append]; exact List.mem_append_left _ hw
  have hmem2 : ∀ w ∈ B2, w ∈ wireSet g3Int := fun w hw => by
    rw [mem_wireSet_iff, g3Int, List.map_append]; exact List.mem_append_right _ hw
  have hch1 : chainOk A1 := mkPolyInt_chainOk _ _ _
  have hch2 : chainOk B2 := mkPolyInt_chainOk _ _ _
  have hd1 := chain_dir ht hmem1 hch1
  have hd2 := chain_dir ht hmem2 hch2
  let w1a := g3A1I[5].toWire
  let w1b := g3A1I[9].toWire
  let w2a := g2B2I[1].toWire
  let w2b := g2B2I[3].toWire
  have hw1a : w1a ∈ wireSet g3Int := hmem1 _ (List.mem_map_of_mem (by decide))
  have hw1b : w1b ∈ wireSet g3Int := hmem1 _ (List.mem_map_of_mem (by decide))
  have hw2a : w2a ∈ wireSet g3Int := hmem2 _ (List.mem_map_of_mem (by decide))
  have hw2b : w2b ∈ wireSet g3Int := hmem2 _ (List.mem_map_of_mem (by decide))
  have hdir1a : A.dir w1a = A.dir w2a :=
    (hd1 w1a (List.mem_map_of_mem (by decide)) _ (List.mem_map_of_mem (by decide))).trans
      (hdir.trans (hd2 _ (List.mem_map_of_mem (by decide)) w2a (List.mem_map_of_mem (by decide))))
  have hdir1b : A.dir w1b = A.dir w2b :=
    (hd1 w1b (List.mem_map_of_mem (by decide)) _ (List.mem_map_of_mem (by decide))).trans
      (hdir.trans (hd2 _ (List.mem_map_of_mem (by decide)) w2b (List.mem_map_of_mem (by decide))))
  let p1_pre := (g3A1I.take 5).map IntWire.toWire
  let p1_mid := ((g3A1I.drop 6).take 3).map IntWire.toWire
  let p1_post := (g3A1I.drop 10).map IntWire.toWire
  let p2_post := (g2B2I.drop 4).map IntWire.toWire
  have hsub_pre : ∀ w ∈ p1_pre, w ∈ wireSet g3Int := fun w hw => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    exact hmem1 _ (List.mem_map_of_mem (List.mem_of_mem_take hx))
  have hsub_mid : ∀ w ∈ p1_mid, w ∈ wireSet g3Int := fun w hw => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    exact hmem1 _ (List.mem_map_of_mem (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
  have hsub_post : ∀ w ∈ p1_post, w ∈ wireSet g3Int := fun w hw => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    exact hmem1 _ (List.mem_map_of_mem (List.mem_of_mem_drop hx))
  have hsub_p2post : ∀ w ∈ p2_post, w ∈ wireSet g3Int := fun w hw => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    exact hmem2 _ (List.mem_map_of_mem (List.mem_of_mem_drop hx))
  obtain ⟨heq_1pre, hsh_1pre⟩ := chain_plain ht (by decide) hsub_pre
    (by change chainOk ((g3A1I.take 5).map IntWire.toWire); rw [List.map_take]; exact chainOk_take hch1 5)
    (all_none_marks (by decide))
  obtain ⟨heq_1mid, hsh_1mid⟩ := chain_plain ht (by decide) hsub_mid
    (by change chainOk (((g3A1I.drop 6).take 3).map IntWire.toWire); rw [List.map_take, List.map_drop]; exact chainOk_take (chainOk_drop hch1 6) 3)
    (all_none_marks (by decide))
  obtain ⟨heq_1post, hsh_1post⟩ := chain_plain ht (by decide) hsub_post
    (by change chainOk ((g3A1I.drop 10).map IntWire.toWire); rw [List.map_drop]; exact chainOk_drop hch1 10)
    (all_none_marks (by decide))
  obtain ⟨heq_2post, hsh_2post⟩ := chain_plain ht (by decide) hsub_p2post
    (by change chainOk ((g2B2I.drop 4).map IntWire.toWire); rw [List.map_drop]; exact chainOk_drop hch2 4)
    (all_none_marks (by decide))
  have h2_0 : A.atN (g2B2I[0].toWire).a = A.atN w2a.a :=
    ht.plain (e := g2B2I[0].toWire) (hmem2 _ (List.mem_map_of_mem (by decide))) rfl
  have h2_2 : A.atN w2a.b = A.atN w2b.a :=
    ht.plain (e := g2B2I[2].toWire) (hmem2 _ (List.mem_map_of_mem (by decide))) rfl
  have hr1a := ht.one hw1a (s := 3 / 7) (by norm_num [K])
    (hit_only (z := -6 / 7) (by rw [iw_marks_eq (sn := 3) (sd := 7) (zn := -6) (zd := 7) rfl]; norm_num))
  have hr1b := ht.one hw1b (s := 1 / 10) (by norm_num [K])
    (hit_only (z := 1 / 3) (by rw [iw_marks_eq (sn := 1) (sd := 10) (zn := 1) (zd := 3) rfl]; norm_num))
  have hr2a := ht.one hw2a (s := 4 / 7) (by norm_num [K])
    (hit_only (z := -1) (by rw [iw_marks_eq (sn := 4) (sd := 7) (zn := -1) (zd := 1) rfl]; norm_num))
  have hr2b := ht.one hw2b (s := 1 / 3) (by norm_num [K])
    (hit_only (z := 5 / 4) (by rw [iw_marks_eq (sn := 1) (sd := 3) (zn := 5) (zd := 4) rfl]; norm_num))
  have ht1 := iw_turn_check (w1 := g3A1I[5]) (w2 := g2B2I[1]) (s := 3 / 7) (t := 4 / 7)
    (cx1 := 240) (cy1 := 54) (cz1 := -60) (dx1 := 300) (dy1 := 33) (dz1 := -60)
    (cx2 := 300) (cy2 := 57) (cz2 := -60) (dx2 := 240) (dy2 := 36) (dz2 := -45)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num)
  have ht2 := iw_turn_check (w1 := g3A1I[9]) (w2 := g2B2I[3]) (s := 1 / 10) (t := 1 / 3)
    (cx1 := 258) (cy1 := 24) (cz1 := 75) (dx1 := 78) (dy1 := 24) (dz1 := 75)
    (cx2 := 240) (cy2 := 30) (cz2 := 0) (dx2 := 240) (dy2 := 12) (dz2 := 60)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num)
  have hc1 := ht.turn w1a hw1a w2a hw2a (3 / 7) (by norm_num [J]) (4 / 7) (by norm_num [J]) ht1.1 ht1.2
  have hc2 := ht.turn w1b hw1b w2b hw2b (1 / 10) (by norm_num [J]) (1 / 3) (by norm_num [J]) ht2.1 ht2.2
  have hTL_node : (p1_pre.head (by decide)).a = dot 0 1 0 := by
    change (⟨mkPt 0 60 0, mkPt 0 60 0⟩ : Node) = _; simp only [mkPt, sc, dot]; congr 1 <;> norm_num
  have hBL_node : (p1_post.getLast (by decide)).b = dot 0 0 0 := by
    change (⟨mkPt 0 0 0, mkPt 0 0 0⟩ : Node) = _; simp only [mkPt, sc, dot]; congr 1 <;> norm_num
  have hTR_node : (g2B2I[0].toWire).a = dot 5 1 0 := by
    change (⟨mkPt 300 60 0, mkPt 300 60 0⟩ : Node) = _; simp only [mkPt, sc, dot]; congr 1 <;> norm_num
  have hBR_node : (p2_post.getLast (by decide)).b = dot 5 0 0 := by
    change (⟨mkPt 300 0 0, mkPt 300 0 0⟩ : Node) = _; simp only [mkPt, sc, dot]; congr 1 <;> norm_num
  have eTL : A.atN (dot 0 1 0) = A.atN w1a.a := hTL_node ▸ heq_1pre
  have eM1 : A.atN w1a.b = A.atN w1b.a := heq_1mid
  have eBL : A.atN w1b.b = A.atN (dot 0 0 0) := hBL_node ▸ heq_1post
  have eTR : A.atN (dot 5 1 0) = A.atN w2a.a := hTR_node ▸ h2_0
  have eM2 : A.atN w2a.b = A.atN w2b.a := h2_2
  have eBR : A.atN w2b.b = A.atN (dot 5 0 0) := hBR_node ▸ heq_2post
  have g_TL_M2 : A.atN w1a.a = A.atN w2a.b := glue hc1 hr1a.first hr2a.last (by rw [hdir1a, Bool.not_not])
  have g_M1_TR : A.atN w1a.b = A.atN w2a.a := glue hc1 hr1a.last hr2a.first (by rw [hdir1a])
  have g_M1_BR : A.atN w1b.a = A.atN w2b.b := glue hc2 hr1b.first hr2b.last (by rw [hdir1b, Bool.not_not])
  have g_BL_M2 : A.atN w1b.b = A.atN w2b.a := glue hc2 hr1b.last hr2b.first (by rw [hdir1b])
  have hVertL : A.atN (dot 0 1 0) = A.atN (dot 0 0 0) :=
    eTL.trans (g_TL_M2.trans (eM2.trans (g_BL_M2.symm.trans eBL)))
  have hVertR : A.atN (dot 5 1 0) = A.atN (dot 5 0 0) :=
    eTR.trans (g_M1_TR.symm.trans (eM1.trans (g_M1_BR.trans eBR)))
  refine ⟨fun _ b => by cases b; exact hVertL; exact hVertR, by simp, zero_cost fun w hw => ?_⟩
  let u : Bool → C := fun b => A.atN (if b then dot 5 1 0 else dot 0 1 0)
  let v : Bool → C := fun b => A.atN (if b then dot 5 0 0 else dot 0 0 0)
  have hBTL : A.atN (dot 0 1 0) ∈ {x | Border u v x} := Or.inl ⟨false, rfl⟩
  have hBTR : A.atN (dot 5 1 0) ∈ {x | Border u v x} := Or.inl ⟨true, rfl⟩
  have hBBL : A.atN (dot 0 0 0) ∈ {x | Border u v x} := Or.inr ⟨false, rfl⟩
  have hBBR : A.atN (dot 5 0 0) ∈ {x | Border u v x} := Or.inr ⟨true, rfl⟩
  have hB1a : A.atN w1a.a ∈ {x | Border u v x} := eTL ▸ hBTL
  have hB1ab : A.atN w1a.b ∈ {x | Border u v x} := (g_M1_TR.trans eTR.symm) ▸ hBTR
  have hB1ba : A.atN w1b.a ∈ {x | Border u v x} := eM1 ▸ hB1ab
  have hB1bb : A.atN w1b.b ∈ {x | Border u v x} := eBL.symm ▸ hBBL
  have hB2aa : A.atN w2a.a ∈ {x | Border u v x} := eTR ▸ hBTR
  have hB2ab : A.atN w2a.b ∈ {x | Border u v x} := g_TL_M2 ▸ hB1a
  have hB2ba : A.atN w2b.a ∈ {x | Border u v x} := eM2 ▸ hB2ab
  have hB2bb : A.atN w2b.b ∈ {x | Border u v x} := eBR.symm ▸ hBBR
  have hg3_split : g3Int = g3A1I.take 5 ++ [g3A1I[5]] ++ (g3A1I.drop 6).take 3 ++
      [g3A1I[9]] ++ g3A1I.drop 10 ++ [g2B2I[0], g2B2I[1], g2B2I[2], g2B2I[3]] ++ g2B2I.drop 4 := by
    decide
  rw [mem_wireSet_iff, hg3_split] at hw
  simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hw
  rcases hw with (((((h | rfl) | h) | rfl) | h) | (rfl | rfl | rfl | rfl)) | h
  · exact showsIn_mono (fun x hx => by rw [mem_singleton_iff.mp hx, hTL_node]; exact hBTL) (hsh_1pre w h)
  · exact hr1a.shows hB1a hB1ab
  · exact showsIn_mono (fun x hx => by rw [mem_singleton_iff.mp hx]; exact hB1ab) (hsh_1mid w h)
  · exact hr1b.shows hB1ba hB1bb
  · exact showsIn_mono (fun x hx => by rw [mem_singleton_iff.mp hx]; exact hB1bb) (hsh_1post w h)
  · exact ht.clear (e := g2B2I[0].toWire) (hmem2 _ (List.mem_map_of_mem (by decide))) rfl (hTR_node.symm ▸ hBTR)
  · exact hr2a.shows hB2aa hB2ab
  · exact ht.clear (e := g2B2I[2].toWire) (hmem2 _ (List.mem_map_of_mem (by decide))) rfl hB2ab
  · exact hr2b.shows hB2ba hB2bb
  · exact showsIn_mono (fun x hx => by rw [mem_singleton_iff.mp hx]; exact hB2bb) (hsh_2post w h)

/-! ### Part 4B: Segment splitting, strip carriers, and gadget trace / affine lemmas -/

lemma segment_split (a b : Space) {u : ℝ} (hu : u ∈ J) :
    segment ℝ a (pt a b u) ∪ segment ℝ (pt a b u) b = segment ℝ a b := by
  ext x
  simp only [mem_union, seg, mem_image]
  constructor
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · refine ⟨t * u, ⟨mul_nonneg ht.1 hu.1, mul_le_one₀ ht.2 hu.1 hu.2⟩, ?_⟩
      have := pt_nested a b 0 u t; simp only [pt_zero, mul_zero, zero_add] at this; exact this.symm
    · refine ⟨(1 - t) * u + t, ⟨by nlinarith [ht.1, ht.2, hu.1], by nlinarith [ht.1, ht.2, hu.2]⟩, ?_⟩
      have := pt_nested a b u 1 t; simp only [pt_one, mul_one] at this; exact this.symm
  · rintro ⟨s, hs, rfl⟩
    rcases le_total s u with hsu | hus
    · left
      rcases hu.1.eq_or_lt with hu0 | hu0
      · refine ⟨0, j0, ?_⟩; have hs0 : s = 0 := by linarith [hs.1]
        rw [hs0, pt_zero, pt_zero]
      · refine ⟨s / u, ⟨div_nonneg hs.1 hu0.le, (div_le_one hu0).mpr hsu⟩, ?_⟩
        have := pt_nested a b 0 u (s / u); simp only [pt_zero, mul_zero, zero_add] at this
        rw [this, div_mul_cancel₀ _ hu0.ne']
    · right
      rcases hu.2.eq_or_lt with hu1 | hu1
      · refine ⟨1, j1, ?_⟩; have hs1 : s = 1 := by linarith [hs.2]
        rw [hs1, pt_one, pt_one]
      · have h1u : 0 < 1 - u := sub_pos.mpr hu1
        refine ⟨(s - u) / (1 - u), ⟨div_nonneg (sub_nonneg.mpr hus) h1u.le, (div_le_one h1u).mpr (by linarith [hs.2])⟩, ?_⟩
        have := pt_nested a b u 1 ((s - u) / (1 - u)); simp only [pt_one, mul_one] at this
        rw [this]; congr 1; field_simp [h1u.ne']; ring

lemma pt_cart (x1 y1 z1 x2 y2 z2 t : ℝ) :
    pt (cart x1 y1 z1) (cart x2 y2 z2) t =
      cart ((1 - t) * x1 + t * x2) ((1 - t) * y1 + t * y2) ((1 - t) * z1 + t * z2) := by
  ext i; fin_cases i <;> rfl

lemma hseg_split {x1 x2 x3 : ℝ} (h12 : x1 ≤ x2) (h23 : x2 ≤ x3) (h : Bool) :
    (hseg x1 x2 h).trace ∪ (hseg x2 x3 h).trace = (hseg x1 x3 h).trace := by
  rcases eq_or_lt_of_le (h12.trans h23) with heq | hlt
  · have e1 : x2 = x1 := le_antisymm (by linarith) h12
    have e2 : x3 = x1 := heq.symm
    subst e1 e2; simp [hseg, Wire.trace]
  · have hpos : 0 < x3 - x1 := sub_pos.mpr hlt
    let u := (x2 - x1) / (x3 - x1)
    have hu : u ∈ J := ⟨div_nonneg (sub_nonneg.mpr h12) hpos.le, (div_le_one hpos).mpr (by linarith)⟩
    have hpt : pt (cart x1 (bit h) 0) (cart x3 (bit h) 0) u = cart x2 (bit h) 0 := by
      rw [pt_cart]; apply cart_eq
      · simp only [u]; field_simp [hpos.ne']; ring
      · ring
      · ring
    have hs := segment_split (cart x1 (bit h) 0) (cart x3 (bit h) 0) hu
    rw [hpt] at hs
    exact hs

private lemma fin_exists_zero {P : Fin 0 → Prop} : (∃ k : Fin 0, P k) ↔ False :=
  ⟨fun ⟨k, _⟩ => Fin.elim0 k, False.elim⟩

private lemma fin_exists_one {P : Fin 1 → Prop} : (∃ k : Fin 1, P k) ↔ P 0 :=
  ⟨fun ⟨k, hk⟩ => by rw [Fin.eq_zero k] at hk; exact hk, fun h => ⟨0, h⟩⟩

private lemma fin_exists_two {P : Fin 2 → Prop} : (∃ k : Fin 2, P k) ↔ P 0 ∨ P 1 :=
  ⟨fun ⟨k, hk⟩ => by fin_cases k; exact Or.inl hk; exact Or.inr hk,
   fun h => h.elim (fun h0 => ⟨0, h0⟩) (fun h1 => ⟨1, h1⟩)⟩

private lemma biUnion_cons {α β : Type*} (a : α) (l : List α) (f : α → Set β) :
    (⋃ x ∈ a :: l, f x) = f a ∪ (⋃ x ∈ l, f x) := by
  ext y; simp only [mem_iUnion, List.mem_cons, exists_prop, mem_union]
  exact ⟨fun ⟨x, hx, hy⟩ => hx.elim (fun h => Or.inl (h ▸ hy)) (fun h => Or.inr ⟨x, h, hy⟩),
         fun h => h.elim (fun hy => ⟨a, Or.inl rfl, hy⟩) (fun ⟨x, hx, hy⟩ => ⟨x, Or.inr hx, hy⟩)⟩

private lemma biUnion_nil {α β : Type*} (f : α → Set β) :
    (⋃ x ∈ ([] : List α), f x) = ∅ := by
  ext y; simp

lemma strip_one_pts (j : ℕ) (rev : Bool) :
    let σ := handed rev
    let s := (true, signed rev 1)
    stripCarrier j s =
      segment ℝ (cart (4 * (j : ℝ)) 1 0) (cart (4 * (j : ℝ)) (2 / 3) (-σ)) ∪
      segment ℝ (cart (4 * (j : ℝ)) (2 / 3) (-σ)) (cart (4 * (j : ℝ) + 1) (1 / 3) (-σ)) ∪
      segment ℝ (cart (4 * (j : ℝ) + 1) (1 / 3) (-σ)) (cart (4 * (j : ℝ) + 1) 0 0) ∪
      segment ℝ (cart (4 * (j : ℝ) + 1) 1 0) (cart (4 * (j : ℝ) + 1) (2 / 3) σ) ∪
      segment ℝ (cart (4 * (j : ℝ) + 1) (2 / 3) σ) (cart (4 * (j : ℝ)) (1 / 3) σ) ∪
      segment ℝ (cart (4 * (j : ℝ)) (1 / 3) σ) (cart (4 * (j : ℝ)) 0 0) := by
  cases rev <;>
  · ext x
    simp only [stripCarrier, handed, signed, mem_union, mem_iUnion, Bool.exists_bool,
      stripLevel, stripHeight, lane, strandDepth, leftOver]
    norm_num
    have hne : Nonempty (Fin 1) := ⟨0⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases h with (((h | ⟨_, h⟩) | ⟨i, _⟩) | h)
      · tauto
      · tauto
      · exact Fin.elim0 i
      · tauto
    · rcases h with (((((h | h) | h) | h) | h) | h) <;> first
      | exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      | exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      | exact Or.inl (Or.inl (Or.inr ⟨hne, Or.inl h⟩))
      | exact Or.inl (Or.inl (Or.inr ⟨hne, Or.inr h⟩))
      | exact Or.inr (Or.inl h)
      | exact Or.inr (Or.inr h)

lemma strip_two_pts (j : ℕ) (rev : Bool) :
    let σ := handed rev
    let s := (false, signed rev 2)
    stripCarrier j s =
      segment ℝ (cart (4 * (j : ℝ)) 0 0) (cart (4 * (j : ℝ)) (1 / 5) (-σ)) ∪
      segment ℝ (cart (4 * (j : ℝ)) (1 / 5) (-σ)) (cart (4 * (j : ℝ) + 1) (2 / 5) (-σ)) ∪
      segment ℝ (cart (4 * (j : ℝ) + 1) (2 / 5) (-σ)) (cart (4 * (j : ℝ) + 1) (3 / 5) σ) ∪
      segment ℝ (cart (4 * (j : ℝ) + 1) (3 / 5) σ) (cart (4 * (j : ℝ)) (4 / 5) σ) ∪
      segment ℝ (cart (4 * (j : ℝ)) (4 / 5) σ) (cart (4 * (j : ℝ)) 1 0) ∪
      segment ℝ (cart (4 * (j : ℝ) + 1) 1 0) (cart (4 * (j : ℝ) + 1) (4 / 5) (-σ)) ∪
      segment ℝ (cart (4 * (j : ℝ) + 1) (4 / 5) (-σ)) (cart (4 * (j : ℝ)) (3 / 5) (-σ)) ∪
      segment ℝ (cart (4 * (j : ℝ)) (3 / 5) (-σ)) (cart (4 * (j : ℝ)) (1 / 2) 0) ∪
      segment ℝ (cart (4 * (j : ℝ)) (1 / 2) 0) (cart (4 * (j : ℝ)) (2 / 5) σ) ∪
      segment ℝ (cart (4 * (j : ℝ)) (2 / 5) σ) (cart (4 * (j : ℝ) + 1) (1 / 5) σ) ∪
      segment ℝ (cart (4 * (j : ℝ) + 1) (1 / 5) σ) (cart (4 * (j : ℝ) + 1) 0 0) := by
  have hmid : ∀ σ : ℝ, ∀ x : Space,
      (x ∈ segment ℝ (cart (4 * (j : ℝ)) (3 / 5) (-σ)) (cart (4 * (j : ℝ)) (1 / 2) 0) ∨
       x ∈ segment ℝ (cart (4 * (j : ℝ)) (1 / 2) 0) (cart (4 * (j : ℝ)) (2 / 5) σ)) ↔
      x ∈ segment ℝ (cart (4 * (j : ℝ)) (3 / 5) (-σ)) (cart (4 * (j : ℝ)) (2 / 5) σ) := by
    intro σ x
    have hpt : pt (cart (4 * (j : ℝ)) (3 / 5) (-σ)) (cart (4 * (j : ℝ)) (2 / 5) σ) (1 / 2) =
        cart (4 * (j : ℝ)) (1 / 2) 0 := by
      rw [pt_cart]; apply cart_eq <;> ring
    have hs := segment_split (cart (4 * (j : ℝ)) (3 / 5) (-σ)) (cart (4 * (j : ℝ)) (2 / 5) σ)
      (u := 1 / 2) (by norm_num [J])
    rw [hpt] at hs
    rw [← mem_union, hs]
  ext x
  have hm := hmid (handed rev) x
  cases rev <;>
  · simp only [handed] at hm ⊢
    norm_num at hm
    simp only [stripCarrier, signed, mem_union, mem_iUnion, Bool.exists_bool,
      stripLevel, stripHeight, lane, strandDepth, leftOver]
    norm_num
    have hne : Nonempty (Fin 1) := ⟨0⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases h with (((hA | hB) | ⟨i, hi⟩) | ⟨_, hC | hD⟩) | (hE | hF)
      · rw [segment_symm] at hA
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hA))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hB)))))
      · fin_cases i
        · norm_num at hi; rcases hi with h1 | h2
          · rw [segment_symm] at h1
            exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h1)))))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2))))
        · norm_num at hi; rcases hi with h1 | h2
          · exact Or.inl (Or.inr h1)
          · rw [segment_symm] at h2
            exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2)))))))))
      · rcases hm.mpr hC with h1 | h2
        · exact Or.inl (Or.inl (Or.inl (Or.inr h1)))
        · exact Or.inl (Or.inl (Or.inr h2))
      · rw [segment_symm] at hD
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hD))))))))
      · rw [segment_symm] at hE
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hE)))))))))
      · exact Or.inr hF
    · rcases h with ((((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11)
      · rw [segment_symm] at h1; exact Or.inr (Or.inl h1)
      · rw [segment_symm] at h2
        exact Or.inl (Or.inl (Or.inr ⟨⟨1, by decide⟩, Or.inr (by dsimp only; norm_num; exact h2)⟩))
      · rw [segment_symm] at h3; exact Or.inl (Or.inr ⟨hne, Or.inr h3⟩)
      · rw [segment_symm] at h4
        exact Or.inl (Or.inl (Or.inr ⟨⟨0, by decide⟩, Or.inl (by dsimp only; norm_num; exact h4)⟩))
      · rw [segment_symm] at h5; exact Or.inl (Or.inl (Or.inl (Or.inl h5)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h6)))
      · exact Or.inl (Or.inl (Or.inr ⟨⟨0, by decide⟩, Or.inr (by dsimp only; norm_num; exact h7)⟩))
      · exact Or.inl (Or.inr ⟨hne, Or.inl (hm.mp (Or.inl h8))⟩)
      · exact Or.inl (Or.inr ⟨hne, Or.inl (hm.mp (Or.inr h9))⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨⟨1, by decide⟩, Or.inl (by dsimp only; norm_num; exact h10)⟩))
      · exact Or.inr (Or.inr h11)

lemma gStretch_iw_src_of {x0 σ : ℝ} (hσ : σ ≠ 0) {w : IntWire}
    {ax ay az bx by_ bz : ℤ}
    (hax : w.ax = ax) (hay : w.ay = ay) (haz : w.az = az)
    (hbx : w.bx = bx) (hby : w.by_ = by_) (hbz : w.bz = bz) (t : ℝ) :
    ((gStretch x0 σ hσ).wire w.toWire).src t =
      cart (x0 + ((1 - t) * (ax : ℝ) + t * bx) / 60)
           (((1 - t) * (ay : ℝ) + t * by_) / 60)
           (σ * (((1 - t) * (az : ℝ) + t * bz) / 60)) := by
  rw [Stretch.src, gStretch_place]
  apply cart_eq
  · rw [iw_src0, hax, hbx]
  · rw [iw_src1, hay, hby]
  · rw [iw_src2, haz, hbz]

lemma gStretch_iw_trace_of {x0 σ : ℝ} (hσ : σ ≠ 0) {w : IntWire}
    {ax ay az bx by_ bz : ℤ}
    (hax : w.ax = ax) (hay : w.ay = ay) (haz : w.az = az)
    (hbx : w.bx = bx) (hby : w.by_ = by_) (hbz : w.bz = bz) :
    ((gStretch x0 σ hσ).wire w.toWire).trace =
      segment ℝ (cart (x0 + sc ax) (sc ay) (σ * sc az))
                (cart (x0 + sc bx) (sc by_) (σ * sc bz)) := by
  simp only [Wire.trace, Stretch.wire, Stretch.node, gStretch_place, IntWire.toWire, mkPt,
    cart0, cart1, cart2, hax, hay, haz, hbx, hby, hbz]

set_option maxHeartbeats 800000 in
lemma g3_trace (i : ℕ) (rev : Bool) :
    let σ := handed rev
    have hσ : σ ≠ 0 := by cases rev <;> norm_num [σ, handed]
    traceSet ((gStretch (4 * (i : ℝ)) σ hσ).pack (wireSet g3Int)) =
      stripCarrier i (true, signed rev 1) ∪
      stripCarrier (i + 1) (false, signed rev 2) ∪
      (bridge i true).trace ∪ (bridge i false).trace := by
  intro σ hσ
  have h1 := strip_one_pts i rev
  have h2 := strip_two_pts (i + 1) rev
  dsimp only at h1 h2
  rw [h1, h2]
  have hcast : 4 * ((i + 1 : ℕ) : ℝ) = 4 * (i : ℝ) + 4 := by push_cast; ring
  have hcast5 : 4 * (i : ℝ) + 4 + 1 = 4 * (i : ℝ) + 5 := by ring
  rw [hcast, hcast5]
  have hbt : (bridge i true).trace =
      segment ℝ (cart (4 * (i : ℝ) + 4) 1 0) (cart (4 * (i : ℝ) + 1) 1 0) := by
    rw [bridge_eq_hseg, hseg, Wire.trace, segment_symm]; simp [bit, straight, dot]
  have hbf : (bridge i false).trace =
      segment ℝ (cart (4 * (i : ℝ) + 1) 0 0) (cart (4 * (i : ℝ) + 4) 0 0) := by
    rw [bridge_eq_hseg, hseg, Wire.trace]; simp [bit, straight, dot]
  rw [hbt, hbf]
  have hg3_enum : g3Int = [g3A1I[0], g3A1I[1], g3A1I[2], g3A1I[3], g3A1I[4], g3A1I[5], g3A1I[6],
      g3A1I[7], g3A1I[8], g3A1I[9], g3A1I[10], g3A1I[11], g3A1I[12],
      g2B2I[0], g2B2I[1], g2B2I[2], g2B2I[3], g2B2I[4], g2B2I[5]] := by decide
  have hG3tr : traceSet ((gStretch (4 * (i : ℝ)) σ hσ).pack (wireSet g3Int)) =
      ⋃ w ∈ g3Int, ((gStretch (4 * (i : ℝ)) σ hσ).wire w.toWire).trace := by
    ext x; simp only [traceSet, Stretch.pack, wireSet, mem_iUnion, mem_image, exists_prop]
    constructor
    · rintro ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, hx⟩; exact ⟨w, hw, hx⟩
    · rintro ⟨w, hw, hx⟩; exact ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, hx⟩
  rw [hG3tr, hg3_enum]
  simp only [biUnion_cons, biUnion_nil, union_empty]
  rw [gStretch_iw_trace_of hσ (w := g3A1I[0]) (ax := 0) (ay := 60) (az := 0) (bx := 0) (by_ := 40) (bz := -60) rfl rfl rfl rfl rfl rfl,
      gStretch_iw_trace_of hσ (w := g3A1I[1]) (ax := 0) (ay := 40) (az := -60) (bx := 60) (by_ := 20) (bz := -60) rfl rfl rfl rfl rfl rfl,
      gStretch_iw_trace_of hσ (w := g3A1I[2]) (ax := 60) (ay := 20) (az := -60) (bx := 60) (by_ := 0) (bz := 0) rfl rfl rfl rfl rfl rfl,
      gStretch_iw_trace_of hσ (w := g3A1I[3]) (ax := 60) (ay := 0) (az := 0) (bx := 240) (by_ := 0) (bz := 0) rfl rfl rfl rfl rfl rfl,
      gStretch_iw_trace_of hσ (w := g3A1I[4]) (ax := 240) (ay := 0) (az := 0) (bx := 240) (by_ := 12) (bz := -60) rfl rfl rfl rfl rfl rfl,
      gStretch_iw_trace_of hσ (w := g3A1I[5]) (ax := 240) (ay := 12) (az := -60) (bx := 300) (by_ := 24) (bz := -60) rfl rfl rfl rfl rfl rfl,
      gStretch_iw_trace_of hσ (w := g3A1I[6]) (ax := 300) (ay := 24) (az := -60) (bx := 300) (by_ := 36) (bz := 60) rfl rfl rfl rfl rfl rfl,
      gStretch_iw_trace_of hσ (w := g3A1I[7]) (ax := 300) (ay := 36) (az := 60) (bx := 240) (by_ := 48) (bz := 60) rfl rfl rfl rfl rfl rfl,
      gStretch_iw_trace_of hσ (w := g3A1I[8]) (ax := 240) (ay := 48) (az := 60) (bx := 240) (by_ := 60) (bz := 0) rfl rfl rfl rfl rfl rfl,
      gStretch_iw_trace_of hσ (w := g3A1I[9]) (ax := 240) (ay := 60) (az := 0) (bx := 60) (by_ := 60) (bz := 0) rfl rfl rfl rfl rfl rfl,
      gStretch_iw_trace_of hσ (w := g3A1I[10]) (ax := 60) (ay := 60) (az := 0) (bx := 60) (by_ := 40) (bz := 60) rfl rfl rfl rfl rfl rfl,
      gStretch_iw_trace_of hσ (w := g3A1I[11]) (ax := 60) (ay := 40) (az := 60) (bx := 0) (by_ := 20) (bz := 60) rfl rfl rfl rfl rfl rfl,
      gStretch_iw_trace_of hσ (w := g3A1I[12]) (ax := 0) (ay := 20) (az := 60) (bx := 0) (by_ := 0) (bz := 0) rfl rfl rfl rfl rfl rfl,
      gStretch_iw_trace_of hσ (w := g2B2I[0]) (ax := 300) (ay := 60) (az := 0) (bx := 300) (by_ := 48) (bz := -60) rfl rfl rfl rfl rfl rfl,
      gStretch_iw_trace_of hσ (w := g2B2I[1]) (ax := 300) (ay := 48) (az := -60) (bx := 240) (by_ := 36) (bz := -60) rfl rfl rfl rfl rfl rfl,
      gStretch_iw_trace_of hσ (w := g2B2I[2]) (ax := 240) (ay := 36) (az := -60) (bx := 240) (by_ := 30) (bz := 0) rfl rfl rfl rfl rfl rfl,
      gStretch_iw_trace_of hσ (w := g2B2I[3]) (ax := 240) (ay := 30) (az := 0) (bx := 240) (by_ := 24) (bz := 60) rfl rfl rfl rfl rfl rfl,
      gStretch_iw_trace_of hσ (w := g2B2I[4]) (ax := 240) (ay := 24) (az := 60) (bx := 300) (by_ := 12) (bz := 60) rfl rfl rfl rfl rfl rfl,
      gStretch_iw_trace_of hσ (w := g2B2I[5]) (ax := 300) (ay := 12) (az := 60) (bx := 300) (by_ := 0) (bz := 0) rfl rfl rfl rfl rfl rfl]
  simp only [sc]
  norm_num
  ac_rfl

/-! Pulling back G1 and G2 along `stage1`! -/

private lemma affine_of_id {H : Space ≃ₜ Space} {e : Wire}
    (hid : ∀ t ∈ J, H.symm (e.src t) = e.src t) :
    ∀ t ∈ J, H.symm (e.src t) = (pullWire H e).src t := by
  intro t ht
  rw [hid t ht]
  change pt e.a.src e.b.src t = pt (H.symm e.a.src) (H.symm e.b.src) t
  rw [← e.zero_src, ← e.one_src, hid 0 j0, hid 1 j1, e.zero_src, e.one_src]

private lemma affine_of_fwd {H : Space ≃ₜ Space} {e : Wire} {p q : Space}
    (hfwd : ∀ t ∈ J, H (pt p q t) = e.src t) :
    (∀ t ∈ J, H.symm (e.src t) = (pullWire H e).src t) ∧
    H.symm '' e.trace = segment ℝ p q := by
  have hp : H.symm e.a.src = p := by
    have := congrArg H.symm (hfwd 0 j0); simpa [pt_zero, Wire.zero_src] using this.symm
  have hq : H.symm e.b.src = q := by
    have := congrArg H.symm (hfwd 1 j1); simpa [pt_one, Wire.one_src] using this.symm
  have hsymm : ∀ t ∈ J, H.symm (e.src t) = pt p q t := by
    intro t ht; have := congrArg H.symm (hfwd t ht); simpa using this.symm
  refine ⟨fun t ht => by
    rw [hsymm t ht]; change pt p q t = pt (H.symm e.a.src) (H.symm e.b.src) t; rw [hp, hq], ?_⟩
  rw [Wire.trace_eq, image_image, seg]
  ext x; simp only [mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, (hsymm t ht).symm⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, hsymm t ht⟩

private lemma pt_hseg_fwd (x0 d : ℝ) (b : Bool) (t : ℝ) :
    pt (cart x0 (bit b) 0) (cart (x0 + d) (bit b) 0) t = cart (x0 + t * d) (bit b) 0 := by
  rw [pt_cart]; apply cart_eq <;> ring

private lemma pt_hseg_rev (x0 d : ℝ) (b : Bool) (t : ℝ) :
    pt (cart (x0 + d) (bit b) 0) (cart x0 (bit b) 0) t = cart (x0 + (1 - t) * d) (bit b) 0 := by
  rw [pt_cart]; apply cart_eq <;> ring

set_option maxHeartbeats 800000 in
lemma g1_stage1_affine_trace {i₁ i₂ : ℕ} (hgap : i₁ + 1 < i₂) (rev : Bool) :
    let σ := handed rev
    have hσ : σ ≠ 0 := by cases rev <;> norm_num [σ, handed]
    let aL : ℝ := 4 * (i₁ : ℝ) + 1
    let aR : ℝ := 4 * ((i₂ - 1 : ℕ) : ℝ) + 21 / 10
    let S := stage1 σ aL aR 1
    let G1 := (gStretch (4 * (i₁ : ℝ)) σ hσ).pack (wireSet g1Int)
    AffineOn S G1 ∧
    S.symm '' traceSet G1 =
      stripCarrier i₁ (true, signed rev 1) ∪
      (hseg (4 * (i₁ : ℝ) + 1) (4 * (i₁ : ℝ) + 5 / 2) true).trace ∪
      (hseg (4 * (i₁ : ℝ) + 1) (4 * (i₁ : ℝ) + 5 / 2) false).trace := by
  intro σ hσ aL aR S G1
  have hs : Sign σ := by cases rev <;> simp [Sign, σ, handed]
  have hLR : aL + 3 / 2 ≤ aR := by
    have : (i₁ : ℝ) + 1 ≤ ((i₂ - 1 : ℕ) : ℝ) := by exact_mod_cast (show i₁ + 1 ≤ i₂ - 1 by omega)
    simp only [aL, aR]; linarith
  have hIdL : ∀ (w : IntWire), w.ax ≤ 60 → w.bx ≤ 60 →
      (∀ t ∈ J, S.symm (((gStretch (4 * (i₁ : ℝ)) σ hσ).wire w.toWire).src t) =
        (pullWire S ((gStretch (4 * (i₁ : ℝ)) σ hσ).wire w.toWire)).src t) ∧
      S.symm '' ((gStretch (4 * (i₁ : ℝ)) σ hσ).wire w.toWire).trace =
        ((gStretch (4 * (i₁ : ℝ)) σ hσ).wire w.toWire).trace := by
    intro w h1 h2
    have hsymm : ∀ t ∈ J, S.symm (((gStretch (4 * (i₁ : ℝ)) σ hσ).wire w.toWire).src t) =
        ((gStretch (4 * (i₁ : ℝ)) σ hσ).wire w.toWire).src t := by
      intro t ht
      apply stage1_outside_left_symm
      rw [gStretch_src0, iw_src0]
      have h1R : (w.ax : ℝ) ≤ 60 := by exact_mod_cast h1
      have h2R : (w.bx : ℝ) ≤ 60 := by exact_mod_cast h2
      simp only [aL]; nlinarith [ht.1, ht.2]
    refine ⟨affine_of_id hsymm, ?_⟩
    rw [Wire.trace_eq, image_image]
    ext x; simp only [mem_image]
    exact ⟨fun ⟨t, ht, h⟩ => ⟨t, ht, (hsymm t ht) ▸ h⟩, fun ⟨t, ht, h⟩ => ⟨t, ht, by rw [hsymm t ht, h]⟩⟩
  have hRamp : ∀ (b : Bool) (w : IntWire) (x1 x2 : ℝ),
      (∀ t ∈ J, S (pt (cart x1 (bit b) 0) (cart x2 (bit b) 0) t) =
        ((gStretch (4 * (i₁ : ℝ)) σ hσ).wire w.toWire).src t) →
      (∀ t ∈ J, S.symm (((gStretch (4 * (i₁ : ℝ)) σ hσ).wire w.toWire).src t) =
        (pullWire S ((gStretch (4 * (i₁ : ℝ)) σ hσ).wire w.toWire)).src t) ∧
      S.symm '' ((gStretch (4 * (i₁ : ℝ)) σ hσ).wire w.toWire).trace = (hseg x1 x2 b).trace :=
    fun _ _ _ _ hf => affine_of_fwd hf
  have hL1_3 := hRamp false g1L1I[3] aL (aL + 3 / 10) (fun t ht => by
    rw [pt_hseg_fwd, (stage1_left_ramp hs hLR false t ht).1,
        gStretch_iw_src_of hσ (ax := 60) (ay := 0) (az := 0) (bx := 78) (by_ := 0) (bz := -60) rfl rfl rfl rfl rfl rfl]
    apply cart_eq <;> (try simp only [aL]) <;> (try simp only [bit]) <;> (try norm_num) <;> ring)
  have hL1_4 := hRamp false g1L1I[4] (aL + 3 / 10) (aL + 6 / 10) (fun t ht => by
    rw [show aL + 6 / 10 = (aL + 3 / 10) + 3 / 10 by ring, pt_hseg_fwd, (stage1_left_ramp hs hLR false t ht).2.1,
        gStretch_iw_src_of hσ (ax := 78) (ay := 0) (az := -60) (bx := 96) (by_ := 30) (bz := -60) rfl rfl rfl rfl rfl rfl]
    apply cart_eq <;> (try simp only [aL]) <;> (try simp only [bit]) <;> (try norm_num) <;> ring)
  have hL1_5 := hRamp false g1L1I[5] (aL + 6 / 10) (aL + 9 / 10) (fun t ht => by
    rw [show aL + 9 / 10 = (aL + 6 / 10) + 3 / 10 by ring, pt_hseg_fwd, (stage1_left_ramp hs hLR false t ht).2.2.1,
        gStretch_iw_src_of hσ (ax := 96) (ay := 30) (az := -60) (bx := 114) (by_ := 30) (bz := -60) rfl rfl rfl rfl rfl rfl]
    apply cart_eq <;> (try simp only [aL]) <;> (try simp only [bit]) <;> (try norm_num) <;> ring)
  have hL1_6 := hRamp false g1L1I[6] (aL + 9 / 10) (aL + 12 / 10) (fun t ht => by
    rw [show aL + 12 / 10 = (aL + 9 / 10) + 3 / 10 by ring, pt_hseg_fwd, (stage1_left_ramp hs hLR false t ht).2.2.2.1,
        gStretch_iw_src_of hσ (ax := 114) (ay := 30) (az := -60) (bx := 132) (by_ := 60) (bz := -60) rfl rfl rfl rfl rfl rfl]
    apply cart_eq <;> (try simp only [aL]) <;> (try simp only [bit]) <;> (try norm_num) <;> ring)
  have hL1_7 := hRamp false g1L1I[7] (aL + 12 / 10) (aL + 3 / 2) (fun t ht => by
    rw [show aL + 3 / 2 = (aL + 12 / 10) + 3 / 10 by ring, pt_hseg_fwd, (stage1_left_ramp hs hLR false t ht).2.2.2.2,
        gStretch_iw_src_of hσ (ax := 132) (ay := 60) (az := -60) (bx := 150) (by_ := 60) (bz := 0) rfl rfl rfl rfl rfl rfl]
    apply cart_eq <;> (try simp only [aL]) <;> (try simp only [bit]) <;> (try norm_num) <;> ring)
  have hL2_3 := hRamp true g1L2I[3] aL (aL + 3 / 10) (fun t ht => by
    rw [pt_hseg_fwd, (stage1_left_ramp hs hLR true t ht).1,
        gStretch_iw_src_of hσ (ax := 60) (ay := 60) (az := 0) (bx := 78) (by_ := 60) (bz := 60) rfl rfl rfl rfl rfl rfl]
    apply cart_eq <;> (try simp only [aL]) <;> (try simp only [bit]) <;> (try norm_num) <;> ring)
  have hL2_4 := hRamp true g1L2I[4] (aL + 3 / 10) (aL + 6 / 10) (fun t ht => by
    rw [show aL + 6 / 10 = (aL + 3 / 10) + 3 / 10 by ring, pt_hseg_fwd, (stage1_left_ramp hs hLR true t ht).2.1,
        gStretch_iw_src_of hσ (ax := 78) (ay := 60) (az := 60) (bx := 96) (by_ := 30) (bz := 60) rfl rfl rfl rfl rfl rfl]
    apply cart_eq <;> (try simp only [aL]) <;> (try simp only [bit]) <;> (try norm_num) <;> ring)
  have hL2_5 := hRamp true g1L2I[5] (aL + 6 / 10) (aL + 9 / 10) (fun t ht => by
    rw [show aL + 9 / 10 = (aL + 6 / 10) + 3 / 10 by ring, pt_hseg_fwd, (stage1_left_ramp hs hLR true t ht).2.2.1,
        gStretch_iw_src_of hσ (ax := 96) (ay := 30) (az := 60) (bx := 114) (by_ := 30) (bz := 60) rfl rfl rfl rfl rfl rfl]
    apply cart_eq <;> (try simp only [aL]) <;> (try simp only [bit]) <;> (try norm_num) <;> ring)
  have hL2_6 := hRamp true g1L2I[6] (aL + 9 / 10) (aL + 12 / 10) (fun t ht => by
    rw [show aL + 12 / 10 = (aL + 9 / 10) + 3 / 10 by ring, pt_hseg_fwd, (stage1_left_ramp hs hLR true t ht).2.2.2.1,
        gStretch_iw_src_of hσ (ax := 114) (ay := 30) (az := 60) (bx := 132) (by_ := 0) (bz := 60) rfl rfl rfl rfl rfl rfl]
    apply cart_eq <;> (try simp only [aL]) <;> (try simp only [bit]) <;> (try norm_num) <;> ring)
  have hL2_7 := hRamp true g1L2I[7] (aL + 12 / 10) (aL + 3 / 2) (fun t ht => by
    rw [show aL + 3 / 2 = (aL + 12 / 10) + 3 / 10 by ring, pt_hseg_fwd, (stage1_left_ramp hs hLR true t ht).2.2.2.2,
        gStretch_iw_src_of hσ (ax := 132) (ay := 0) (az := 60) (bx := 150) (by_ := 0) (bz := 0) rfl rfl rfl rfl rfl rfl]
    apply cart_eq <;> (try simp only [aL]) <;> (try simp only [bit]) <;> (try norm_num) <;> ring)
  have hId0 := hIdL g1L1I[0] (by decide) (by decide)
  have hId1 := hIdL g1L1I[1] (by decide) (by decide)
  have hId2 := hIdL g1L1I[2] (by decide) (by decide)
  have hId3 := hIdL g1L2I[0] (by decide) (by decide)
  have hId4 := hIdL g1L2I[1] (by decide) (by decide)
  have hId5 := hIdL g1L2I[2] (by decide) (by decide)
  have hg1_enum : g1Int = [g1L1I[0], g1L1I[1], g1L1I[2], g1L1I[3], g1L1I[4], g1L1I[5], g1L1I[6], g1L1I[7],
      g1L2I[0], g1L2I[1], g1L2I[2], g1L2I[3], g1L2I[4], g1L2I[5], g1L2I[6], g1L2I[7]] := by decide
  constructor
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rw [hg1_enum] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hId0.1
    · exact hId1.1
    · exact hId2.1
    · exact hL1_3.1
    · exact hL1_4.1
    · exact hL1_5.1
    · exact hL1_6.1
    · exact hL1_7.1
    · exact hId3.1
    · exact hId4.1
    · exact hId5.1
    · exact hL2_3.1
    · exact hL2_4.1
    · exact hL2_5.1
    · exact hL2_6.1
    · exact hL2_7.1
  · have hsplit : ∀ b : Bool,
        (hseg aL (aL + 3 / 10) b).trace ∪ (hseg (aL + 3 / 10) (aL + 6 / 10) b).trace ∪
        (hseg (aL + 6 / 10) (aL + 9 / 10) b).trace ∪ (hseg (aL + 9 / 10) (aL + 12 / 10) b).trace ∪
        (hseg (aL + 12 / 10) (aL + 3 / 2) b).trace = (hseg aL (aL + 3 / 2) b).trace := by
      intro b
      rw [hseg_split (by linarith) (by linarith), hseg_split (by linarith) (by linarith),
          hseg_split (by linarith) (by linarith), hseg_split (by linarith) (by linarith)]
    have hG1tr : S.symm '' traceSet G1 =
        (⋃ w ∈ g1Int, S.symm '' ((gStretch (4 * (i₁ : ℝ)) σ hσ).wire w.toWire).trace) := by
      ext x; simp only [mem_image, traceSet, mem_iUnion, exists_prop, G1, Stretch.pack, wireSet]
      constructor
      · rintro ⟨y, ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, hy⟩, rfl⟩
        exact ⟨w, hw, y, hy, rfl⟩
      · rintro ⟨w, hw, y, hy, rfl⟩
        exact ⟨y, ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, hy⟩, rfl⟩
    rw [hG1tr, hg1_enum]
    simp only [biUnion_cons, biUnion_nil, union_empty]
    rw [hId0.2, hId1.2, hId2.2, hL1_3.2, hL1_4.2, hL1_5.2, hL1_6.2, hL1_7.2,
        hId3.2, hId4.2, hId5.2, hL2_3.2, hL2_4.2, hL2_5.2, hL2_6.2, hL2_7.2]
    have hOne := strip_one_pts i₁ rev
    dsimp only at hOne
    rw [hOne]
    have haL1 : aL = 4 * (i₁ : ℝ) + 1 := rfl
    have haL2 : aL + 3 / 2 = 4 * (i₁ : ℝ) + 5 / 2 := by simp only [aL]; ring
    have hsF := hsplit false
    have hsT := hsplit true
    rw [haL1, haL2] at hsF hsT
    have h6 : ((gStretch (4 * (i₁ : ℝ)) σ hσ).wire g1L1I[0].toWire).trace ∪
              ((gStretch (4 * (i₁ : ℝ)) σ hσ).wire g1L1I[1].toWire).trace ∪
              ((gStretch (4 * (i₁ : ℝ)) σ hσ).wire g1L1I[2].toWire).trace ∪
              ((gStretch (4 * (i₁ : ℝ)) σ hσ).wire g1L2I[0].toWire).trace ∪
              ((gStretch (4 * (i₁ : ℝ)) σ hσ).wire g1L2I[1].toWire).trace ∪
              ((gStretch (4 * (i₁ : ℝ)) σ hσ).wire g1L2I[2].toWire).trace =
        segment ℝ (cart (4 * (i₁ : ℝ)) 1 0) (cart (4 * (i₁ : ℝ)) (2 / 3) (-σ)) ∪
        segment ℝ (cart (4 * (i₁ : ℝ)) (2 / 3) (-σ)) (cart (4 * (i₁ : ℝ) + 1) (1 / 3) (-σ)) ∪
        segment ℝ (cart (4 * (i₁ : ℝ) + 1) (1 / 3) (-σ)) (cart (4 * (i₁ : ℝ) + 1) 0 0) ∪
        segment ℝ (cart (4 * (i₁ : ℝ) + 1) 1 0) (cart (4 * (i₁ : ℝ) + 1) (2 / 3) σ) ∪
        segment ℝ (cart (4 * (i₁ : ℝ) + 1) (2 / 3) σ) (cart (4 * (i₁ : ℝ)) (1 / 3) σ) ∪
        segment ℝ (cart (4 * (i₁ : ℝ)) (1 / 3) σ) (cart (4 * (i₁ : ℝ)) 0 0) := by
      rw [gStretch_iw_trace_of hσ (w := g1L1I[0]) (ax := 0) (ay := 60) (az := 0) (bx := 0) (by_ := 40) (bz := -60) rfl rfl rfl rfl rfl rfl,
          gStretch_iw_trace_of hσ (w := g1L1I[1]) (ax := 0) (ay := 40) (az := -60) (bx := 60) (by_ := 20) (bz := -60) rfl rfl rfl rfl rfl rfl,
          gStretch_iw_trace_of hσ (w := g1L1I[2]) (ax := 60) (ay := 20) (az := -60) (bx := 60) (by_ := 0) (bz := 0) rfl rfl rfl rfl rfl rfl,
          gStretch_iw_trace_of hσ (w := g1L2I[0]) (ax := 0) (ay := 0) (az := 0) (bx := 0) (by_ := 20) (bz := 60) rfl rfl rfl rfl rfl rfl,
          gStretch_iw_trace_of hσ (w := g1L2I[1]) (ax := 0) (ay := 20) (az := 60) (bx := 60) (by_ := 40) (bz := 60) rfl rfl rfl rfl rfl rfl,
          gStretch_iw_trace_of hσ (w := g1L2I[2]) (ax := 60) (ay := 40) (az := 60) (bx := 60) (by_ := 60) (bz := 0) rfl rfl rfl rfl rfl rfl]
      simp only [sc]
      norm_num
      rw [segment_symm ℝ (cart (4 * (i₁ : ℝ)) 0 0) (cart (4 * (i₁ : ℝ)) (1 / 3) σ),
          segment_symm ℝ (cart (4 * (i₁ : ℝ)) (1 / 3) σ) (cart (4 * (i₁ : ℝ) + 1) (2 / 3) σ),
          segment_symm ℝ (cart (4 * (i₁ : ℝ) + 1) (2 / 3) σ) (cart (4 * (i₁ : ℝ) + 1) 1 0)]
      exact (show ∀ a b c d e f : Set Space, a ∪ b ∪ c ∪ d ∪ e ∪ f = a ∪ b ∪ c ∪ f ∪ e ∪ d by
        intro _ _ _ _ _ _; ac_rfl) _ _ _ _ _ _
    have hrearr : ∀ s0 s1 s2 f0 f1 f2 f3 f4 s3 s4 s5 t0 t1 t2 t3 t4 : Set Space,
        s0 ∪ (s1 ∪ (s2 ∪ (f0 ∪ (f1 ∪ (f2 ∪ (f3 ∪ (f4 ∪ (s3 ∪ (s4 ∪ (s5 ∪ (t0 ∪ (t1 ∪ (t2 ∪ (t3 ∪ t4)))))))))))))) =
        (s0 ∪ s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5) ∪ (t0 ∪ t1 ∪ t2 ∪ t3 ∪ t4) ∪ (f0 ∪ f1 ∪ f2 ∪ f3 ∪ f4) := by
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; ac_rfl
    rw [hrearr, h6, hsplit true, hsplit false, haL1, haL2]

private lemma g2_static_trace {x0 σ : ℝ} (hσ : σ ≠ 0) :
    ((gStretch x0 σ hσ).wire g2B1I[6].toWire).trace ∪
    ((gStretch x0 σ hσ).wire g2B1I[7].toWire).trace ∪
    ((gStretch x0 σ hσ).wire g2B1I[8].toWire).trace ∪
    ((gStretch x0 σ hσ).wire g2B1I[9].toWire).trace ∪
    ((gStretch x0 σ hσ).wire g2B1I[10].toWire).trace ∪
    ((gStretch x0 σ hσ).wire g2B2I[0].toWire).trace ∪
    ((gStretch x0 σ hσ).wire g2B2I[1].toWire).trace ∪
    ((gStretch x0 σ hσ).wire g2B2I[2].toWire).trace ∪
    ((gStretch x0 σ hσ).wire g2B2I[3].toWire).trace ∪
    ((gStretch x0 σ hσ).wire g2B2I[4].toWire).trace ∪
    ((gStretch x0 σ hσ).wire g2B2I[5].toWire).trace =
      segment ℝ (cart (x0 + 4) 0 0) (cart (x0 + 4) (1 / 5) (-σ)) ∪
      segment ℝ (cart (x0 + 4) (1 / 5) (-σ)) (cart (x0 + 4 + 1) (2 / 5) (-σ)) ∪
      segment ℝ (cart (x0 + 4 + 1) (2 / 5) (-σ)) (cart (x0 + 4 + 1) (3 / 5) σ) ∪
      segment ℝ (cart (x0 + 4 + 1) (3 / 5) σ) (cart (x0 + 4) (4 / 5) σ) ∪
      segment ℝ (cart (x0 + 4) (4 / 5) σ) (cart (x0 + 4) 1 0) ∪
      segment ℝ (cart (x0 + 4 + 1) 1 0) (cart (x0 + 4 + 1) (4 / 5) (-σ)) ∪
      segment ℝ (cart (x0 + 4 + 1) (4 / 5) (-σ)) (cart (x0 + 4) (3 / 5) (-σ)) ∪
      segment ℝ (cart (x0 + 4) (3 / 5) (-σ)) (cart (x0 + 4) (1 / 2) 0) ∪
      segment ℝ (cart (x0 + 4) (1 / 2) 0) (cart (x0 + 4) (2 / 5) σ) ∪
      segment ℝ (cart (x0 + 4) (2 / 5) σ) (cart (x0 + 4 + 1) (1 / 5) σ) ∪
      segment ℝ (cart (x0 + 4 + 1) (1 / 5) σ) (cart (x0 + 4 + 1) 0 0) := by
  rw [gStretch_iw_trace_of hσ (w := g2B1I[6]) (ax := 240) (ay := 0) (az := 0) (bx := 240) (by_ := 12) (bz := -60) rfl rfl rfl rfl rfl rfl,
      gStretch_iw_trace_of hσ (w := g2B1I[7]) (ax := 240) (ay := 12) (az := -60) (bx := 300) (by_ := 24) (bz := -60) rfl rfl rfl rfl rfl rfl,
      gStretch_iw_trace_of hσ (w := g2B1I[8]) (ax := 300) (ay := 24) (az := -60) (bx := 300) (by_ := 36) (bz := 60) rfl rfl rfl rfl rfl rfl,
      gStretch_iw_trace_of hσ (w := g2B1I[9]) (ax := 300) (ay := 36) (az := 60) (bx := 240) (by_ := 48) (bz := 60) rfl rfl rfl rfl rfl rfl,
      gStretch_iw_trace_of hσ (w := g2B1I[10]) (ax := 240) (ay := 48) (az := 60) (bx := 240) (by_ := 60) (bz := 0) rfl rfl rfl rfl rfl rfl,
      gStretch_iw_trace_of hσ (w := g2B2I[0]) (ax := 300) (ay := 60) (az := 0) (bx := 300) (by_ := 48) (bz := -60) rfl rfl rfl rfl rfl rfl,
      gStretch_iw_trace_of hσ (w := g2B2I[1]) (ax := 300) (ay := 48) (az := -60) (bx := 240) (by_ := 36) (bz := -60) rfl rfl rfl rfl rfl rfl,
      gStretch_iw_trace_of hσ (w := g2B2I[2]) (ax := 240) (ay := 36) (az := -60) (bx := 240) (by_ := 30) (bz := 0) rfl rfl rfl rfl rfl rfl,
      gStretch_iw_trace_of hσ (w := g2B2I[3]) (ax := 240) (ay := 30) (az := 0) (bx := 240) (by_ := 24) (bz := 60) rfl rfl rfl rfl rfl rfl,
      gStretch_iw_trace_of hσ (w := g2B2I[4]) (ax := 240) (ay := 24) (az := 60) (bx := 300) (by_ := 12) (bz := 60) rfl rfl rfl rfl rfl rfl,
      gStretch_iw_trace_of hσ (w := g2B2I[5]) (ax := 300) (ay := 12) (az := 60) (bx := 300) (by_ := 0) (bz := 0) rfl rfl rfl rfl rfl rfl]
  simp only [sc]
  norm_num
  have h5 : x0 + 4 + 1 = x0 + 5 := by ring
  rw [h5]

private lemma hrearr23 {α : Type*}
    (f0 f1 f2 f3 f4 f5 s0 s1 s2 s3 s4 t5 t4 t3 t2 t1 t0 s5 s6 s7 s8 s9 s10 : Set α) :
    f0 ∪ (f1 ∪ (f2 ∪ (f3 ∪ (f4 ∪ (f5 ∪ (s0 ∪ (s1 ∪ (s2 ∪ (s3 ∪ (s4 ∪ (t5 ∪ (t4 ∪ (t3 ∪ (t2 ∪ (t1 ∪ (t0 ∪ (s5 ∪ (s6 ∪ (s7 ∪ (s8 ∪ (s9 ∪ s10))))))))))))))))))))) =
    (s0 ∪ s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5 ∪ s6 ∪ s7 ∪ s8 ∪ s9 ∪ s10) ∪
    (t0 ∪ t1 ∪ t2 ∪ t3 ∪ t4 ∪ t5) ∪ (f0 ∪ f1 ∪ f2 ∪ f3 ∪ f4 ∪ f5) := by
  have hF : f0 ∪ (f1 ∪ (f2 ∪ (f3 ∪ (f4 ∪ f5)))) = f0 ∪ f1 ∪ f2 ∪ f3 ∪ f4 ∪ f5 := by simp only [union_assoc]
  have hSL : s0 ∪ (s1 ∪ (s2 ∪ (s3 ∪ s4))) = s0 ∪ s1 ∪ s2 ∪ s3 ∪ s4 := by simp only [union_assoc]
  have hT : t5 ∪ (t4 ∪ (t3 ∪ (t2 ∪ (t1 ∪ t0)))) = t0 ∪ t1 ∪ t2 ∪ t3 ∪ t4 ∪ t5 := by ac_rfl
  have hSR : s5 ∪ (s6 ∪ (s7 ∪ (s8 ∪ (s9 ∪ s10)))) = s5 ∪ s6 ∪ s7 ∪ s8 ∪ s9 ∪ s10 := by simp only [union_assoc]
  have hS : (s0 ∪ s1 ∪ s2 ∪ s3 ∪ s4) ∪ (s5 ∪ s6 ∪ s7 ∪ s8 ∪ s9 ∪ s10) =
      s0 ∪ s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5 ∪ s6 ∪ s7 ∪ s8 ∪ s9 ∪ s10 := by simp only [union_assoc]
  calc f0 ∪ (f1 ∪ (f2 ∪ (f3 ∪ (f4 ∪ (f5 ∪ (s0 ∪ (s1 ∪ (s2 ∪ (s3 ∪ (s4 ∪ (t5 ∪ (t4 ∪ (t3 ∪ (t2 ∪ (t1 ∪ (t0 ∪ (s5 ∪ (s6 ∪ (s7 ∪ (s8 ∪ (s9 ∪ s10)))))))))))))))))))))
      = (f0 ∪ (f1 ∪ (f2 ∪ (f3 ∪ (f4 ∪ f5))))) ∪ ((s0 ∪ (s1 ∪ (s2 ∪ (s3 ∪ s4)))) ∪ ((t5 ∪ (t4 ∪ (t3 ∪ (t2 ∪ (t1 ∪ t0))))) ∪ (s5 ∪ (s6 ∪ (s7 ∪ (s8 ∪ (s9 ∪ s10))))))) := by
        simp only [union_assoc]
    _ = (f0 ∪ f1 ∪ f2 ∪ f3 ∪ f4 ∪ f5) ∪ ((s0 ∪ s1 ∪ s2 ∪ s3 ∪ s4) ∪ ((t0 ∪ t1 ∪ t2 ∪ t3 ∪ t4 ∪ t5) ∪ (s5 ∪ s6 ∪ s7 ∪ s8 ∪ s9 ∪ s10))) := by
        rw [hF, hSL, hT, hSR]
    _ = ((s0 ∪ s1 ∪ s2 ∪ s3 ∪ s4) ∪ (s5 ∪ s6 ∪ s7 ∪ s8 ∪ s9 ∪ s10)) ∪ (t0 ∪ t1 ∪ t2 ∪ t3 ∪ t4 ∪ t5) ∪ (f0 ∪ f1 ∪ f2 ∪ f3 ∪ f4 ∪ f5) := by
        ac_rfl
    _ = _ := by rw [hS]

set_option maxHeartbeats 800000 in
lemma g2_stage1_affine_trace {i₁ i₂ : ℕ} (hgap : i₁ + 1 < i₂) (rev : Bool) :
    let σ := handed rev
    have hσ : σ ≠ 0 := by cases rev <;> norm_num [σ, handed]
    let aL : ℝ := 4 * (i₁ : ℝ) + 1
    let aR : ℝ := 4 * ((i₂ - 1 : ℕ) : ℝ) + 21 / 10
    let S := stage1 σ aL aR 1
    let G2 := (gStretch (4 * ((i₂ - 1 : ℕ) : ℝ)) σ hσ).pack (wireSet g2Int)
    AffineOn S G2 ∧
    S.symm '' traceSet G2 =
      stripCarrier i₂ (false, signed rev 2) ∪
      (hseg aR (4 * (i₂ : ℝ)) true).trace ∪
      (hseg aR (4 * (i₂ : ℝ)) false).trace := by
  intro σ hσ aL aR S G2
  have hs : Sign σ := by cases rev <;> simp [Sign, σ, handed]
  have hLR : aL + 3 / 2 ≤ aR := by
    have : (i₁ : ℝ) + 1 ≤ ((i₂ - 1 : ℕ) : ℝ) := by exact_mod_cast (show i₁ + 1 ≤ i₂ - 1 by omega)
    simp only [aL, aR]; linarith
  have hi2 : 4 * (i₂ : ℝ) = 4 * ((i₂ - 1 : ℕ) : ℝ) + 4 := by
    have : (i₂ : ℝ) = ((i₂ - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show i₂ = (i₂ - 1) + 1 by omega)
    linarith
  have hIdR : ∀ (w : IntWire), 216 ≤ w.ax → 216 ≤ w.bx →
      (∀ t ∈ J, S.symm (((gStretch (4 * ((i₂ - 1 : ℕ) : ℝ)) σ hσ).wire w.toWire).src t) =
        (pullWire S ((gStretch (4 * ((i₂ - 1 : ℕ) : ℝ)) σ hσ).wire w.toWire)).src t) ∧
      S.symm '' ((gStretch (4 * ((i₂ - 1 : ℕ) : ℝ)) σ hσ).wire w.toWire).trace =
        ((gStretch (4 * ((i₂ - 1 : ℕ) : ℝ)) σ hσ).wire w.toWire).trace := by
    intro w h1 h2
    have hsymm : ∀ t ∈ J, S.symm (((gStretch (4 * ((i₂ - 1 : ℕ) : ℝ)) σ hσ).wire w.toWire).src t) =
        ((gStretch (4 * ((i₂ - 1 : ℕ) : ℝ)) σ hσ).wire w.toWire).src t := by
      intro t ht
      apply stage1_outside_right_symm
      rw [gStretch_src0, iw_src0]
      have h1R : (216 : ℝ) ≤ w.ax := by exact_mod_cast h1
      have h2R : (216 : ℝ) ≤ w.bx := by exact_mod_cast h2
      simp only [aR]; nlinarith [ht.1, ht.2]
    refine ⟨affine_of_id hsymm, ?_⟩
    rw [Wire.trace_eq, image_image]
    ext x; simp only [mem_image]
    exact ⟨fun ⟨t, ht, h⟩ => ⟨t, ht, (hsymm t ht) ▸ h⟩, fun ⟨t, ht, h⟩ => ⟨t, ht, by rw [hsymm t ht, h]⟩⟩
  have hRamp : ∀ (b : Bool) (w : IntWire) (x1 x2 : ℝ),
      (∀ t ∈ J, S (pt (cart x1 (bit b) 0) (cart x2 (bit b) 0) t) =
        ((gStretch (4 * ((i₂ - 1 : ℕ) : ℝ)) σ hσ).wire w.toWire).src t) →
      (∀ t ∈ J, S.symm (((gStretch (4 * ((i₂ - 1 : ℕ) : ℝ)) σ hσ).wire w.toWire).src t) =
        (pullWire S ((gStretch (4 * ((i₂ - 1 : ℕ) : ℝ)) σ hσ).wire w.toWire)).src t) ∧
      S.symm '' ((gStretch (4 * ((i₂ - 1 : ℕ) : ℝ)) σ hσ).wire w.toWire).trace = (hseg x1 x2 b).trace :=
    fun _ _ _ _ hf => affine_of_fwd hf
  have hRampRev : ∀ (b : Bool) (w : IntWire) (x1 x2 : ℝ),
      (∀ t ∈ J, S (pt (cart x2 (bit b) 0) (cart x1 (bit b) 0) t) =
        ((gStretch (4 * ((i₂ - 1 : ℕ) : ℝ)) σ hσ).wire w.toWire).src t) →
      (∀ t ∈ J, S.symm (((gStretch (4 * ((i₂ - 1 : ℕ) : ℝ)) σ hσ).wire w.toWire).src t) =
        (pullWire S ((gStretch (4 * ((i₂ - 1 : ℕ) : ℝ)) σ hσ).wire w.toWire)).src t) ∧
      S.symm '' ((gStretch (4 * ((i₂ - 1 : ℕ) : ℝ)) σ hσ).wire w.toWire).trace = (hseg x1 x2 b).trace := by
    intro _ _ _ _ hf
    obtain ⟨h1, h2⟩ := affine_of_fwd hf
    exact ⟨h1, h2.trans (segment_symm _ _ _)⟩
  have hB1_0 := hRamp false g2B1I[0] aR (aR + 3 / 10) (fun t ht => by
    rw [pt_hseg_fwd, (stage1_right_ramp hs hLR false t ht).1,
        gStretch_iw_src_of hσ (ax := 126) (ay := 60) (az := 0) (bx := 144) (by_ := 60) (bz := -60) rfl rfl rfl rfl rfl rfl]
    apply cart_eq <;> (try simp only [aR]) <;> (try simp only [bit]) <;> (try norm_num) <;> ring)
  have hB1_1 := hRamp false g2B1I[1] (aR + 3 / 10) (aR + 6 / 10) (fun t ht => by
    rw [show aR + 6 / 10 = (aR + 3 / 10) + 3 / 10 by ring, pt_hseg_fwd, (stage1_right_ramp hs hLR false t ht).2.1,
        gStretch_iw_src_of hσ (ax := 144) (ay := 60) (az := -60) (bx := 162) (by_ := 30) (bz := -60) rfl rfl rfl rfl rfl rfl]
    apply cart_eq <;> (try simp only [aR]) <;> (try simp only [bit]) <;> (try norm_num) <;> ring)
  have hB1_2 := hRamp false g2B1I[2] (aR + 6 / 10) (aR + 9 / 10) (fun t ht => by
    rw [show aR + 9 / 10 = (aR + 6 / 10) + 3 / 10 by ring, pt_hseg_fwd, (stage1_right_ramp hs hLR false t ht).2.2.1,
        gStretch_iw_src_of hσ (ax := 162) (ay := 30) (az := -60) (bx := 180) (by_ := 30) (bz := -60) rfl rfl rfl rfl rfl rfl]
    apply cart_eq <;> (try simp only [aR]) <;> (try simp only [bit]) <;> (try norm_num) <;> ring)
  have hB1_3 := hRamp false g2B1I[3] (aR + 9 / 10) (aR + 12 / 10) (fun t ht => by
    rw [show aR + 12 / 10 = (aR + 9 / 10) + 3 / 10 by ring, pt_hseg_fwd, (stage1_right_ramp hs hLR false t ht).2.2.2.1,
        gStretch_iw_src_of hσ (ax := 180) (ay := 30) (az := -60) (bx := 198) (by_ := 0) (bz := -60) rfl rfl rfl rfl rfl rfl]
    apply cart_eq <;> (try simp only [aR]) <;> (try simp only [bit]) <;> (try norm_num) <;> ring)
  have hB1_4 := hRamp false g2B1I[4] (aR + 12 / 10) (aR + 3 / 2) (fun t ht => by
    rw [show aR + 3 / 2 = (aR + 12 / 10) + 3 / 10 by ring, pt_hseg_fwd, (stage1_right_ramp hs hLR false t ht).2.2.2.2,
        gStretch_iw_src_of hσ (ax := 198) (ay := 0) (az := -60) (bx := 216) (by_ := 0) (bz := 0) rfl rfl rfl rfl rfl rfl]
    apply cart_eq <;> (try simp only [aR]) <;> (try simp only [bit]) <;> (try norm_num) <;> ring)
  have hB1_12 := hRampRev true g2B1I[12] (aR + 12 / 10) (aR + 3 / 2) (fun t ht => by
    rw [show aR + 3 / 2 = (aR + 12 / 10) + 3 / 10 by ring, pt_hseg_rev,
        (stage1_right_ramp hs hLR true (1 - t) (flipT_J false ht)).2.2.2.2,
        gStretch_iw_src_of hσ (ax := 216) (ay := 60) (az := 0) (bx := 198) (by_ := 60) (bz := 60) rfl rfl rfl rfl rfl rfl]
    apply cart_eq <;> (try simp only [aR]) <;> (try simp only [bit]) <;> (try norm_num) <;> ring)
  have hB1_13 := hRampRev true g2B1I[13] (aR + 9 / 10) (aR + 12 / 10) (fun t ht => by
    rw [show aR + 12 / 10 = (aR + 9 / 10) + 3 / 10 by ring, pt_hseg_rev,
        (stage1_right_ramp hs hLR true (1 - t) (flipT_J false ht)).2.2.2.1,
        gStretch_iw_src_of hσ (ax := 198) (ay := 60) (az := 60) (bx := 180) (by_ := 30) (bz := 60) rfl rfl rfl rfl rfl rfl]
    apply cart_eq <;> (try simp only [aR]) <;> (try simp only [bit]) <;> (try norm_num) <;> ring)
  have hB1_14 := hRampRev true g2B1I[14] (aR + 6 / 10) (aR + 9 / 10) (fun t ht => by
    rw [show aR + 9 / 10 = (aR + 6 / 10) + 3 / 10 by ring, pt_hseg_rev,
        (stage1_right_ramp hs hLR true (1 - t) (flipT_J false ht)).2.2.1,
        gStretch_iw_src_of hσ (ax := 180) (ay := 30) (az := 60) (bx := 162) (by_ := 30) (bz := 60) rfl rfl rfl rfl rfl rfl]
    apply cart_eq <;> (try simp only [aR]) <;> (try simp only [bit]) <;> (try norm_num) <;> ring)
  have hB1_15 := hRampRev true g2B1I[15] (aR + 3 / 10) (aR + 6 / 10) (fun t ht => by
    rw [show aR + 6 / 10 = (aR + 3 / 10) + 3 / 10 by ring, pt_hseg_rev,
        (stage1_right_ramp hs hLR true (1 - t) (flipT_J false ht)).2.1,
        gStretch_iw_src_of hσ (ax := 162) (ay := 30) (az := 60) (bx := 144) (by_ := 0) (bz := 60) rfl rfl rfl rfl rfl rfl]
    apply cart_eq <;> (try simp only [aR]) <;> (try simp only [bit]) <;> (try norm_num) <;> ring)
  have hB1_16 := hRampRev true g2B1I[16] aR (aR + 3 / 10) (fun t ht => by
    rw [pt_hseg_rev,
        (stage1_right_ramp hs hLR true (1 - t) (flipT_J false ht)).1,
        gStretch_iw_src_of hσ (ax := 144) (ay := 0) (az := 60) (bx := 126) (by_ := 0) (bz := 0) rfl rfl rfl rfl rfl rfl]
    apply cart_eq <;> (try simp only [aR]) <;> (try simp only [bit]) <;> (try norm_num) <;> ring)
  have hB1_5 := hIdR g2B1I[5] (by decide) (by decide)
  have hB1_6 := hIdR g2B1I[6] (by decide) (by decide)
  have hB1_7 := hIdR g2B1I[7] (by decide) (by decide)
  have hB1_8 := hIdR g2B1I[8] (by decide) (by decide)
  have hB1_9 := hIdR g2B1I[9] (by decide) (by decide)
  have hB1_10 := hIdR g2B1I[10] (by decide) (by decide)
  have hB1_11 := hIdR g2B1I[11] (by decide) (by decide)
  have hB2_0 := hIdR g2B2I[0] (by decide) (by decide)
  have hB2_1 := hIdR g2B2I[1] (by decide) (by decide)
  have hB2_2 := hIdR g2B2I[2] (by decide) (by decide)
  have hB2_3 := hIdR g2B2I[3] (by decide) (by decide)
  have hB2_4 := hIdR g2B2I[4] (by decide) (by decide)
  have hB2_5 := hIdR g2B2I[5] (by decide) (by decide)
  have hg2_enum : g2Int = [g2B1I[0], g2B1I[1], g2B1I[2], g2B1I[3], g2B1I[4], g2B1I[5], g2B1I[6],
      g2B1I[7], g2B1I[8], g2B1I[9], g2B1I[10], g2B1I[11], g2B1I[12], g2B1I[13], g2B1I[14],
      g2B1I[15], g2B1I[16], g2B2I[0], g2B2I[1], g2B2I[2], g2B2I[3], g2B2I[4], g2B2I[5]] := by decide
  constructor
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rw [hg2_enum] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hB1_0.1
    · exact hB1_1.1
    · exact hB1_2.1
    · exact hB1_3.1
    · exact hB1_4.1
    · exact hB1_5.1
    · exact hB1_6.1
    · exact hB1_7.1
    · exact hB1_8.1
    · exact hB1_9.1
    · exact hB1_10.1
    · exact hB1_11.1
    · exact hB1_12.1
    · exact hB1_13.1
    · exact hB1_14.1
    · exact hB1_15.1
    · exact hB1_16.1
    · exact hB2_0.1
    · exact hB2_1.1
    · exact hB2_2.1
    · exact hB2_3.1
    · exact hB2_4.1
    · exact hB2_5.1
  · have hsplit : ∀ b : Bool,
        (hseg aR (aR + 3 / 10) b).trace ∪ (hseg (aR + 3 / 10) (aR + 6 / 10) b).trace ∪
        (hseg (aR + 6 / 10) (aR + 9 / 10) b).trace ∪ (hseg (aR + 9 / 10) (aR + 12 / 10) b).trace ∪
        (hseg (aR + 12 / 10) (aR + 3 / 2) b).trace ∪ (hseg (aR + 3 / 2) (4 * (i₂ : ℝ)) b).trace =
        (hseg aR (4 * (i₂ : ℝ)) b).trace := by
      intro b
      have h1 : aR + 3 / 2 ≤ 4 * (i₂ : ℝ) := by rw [hi2]; simp only [aR]; linarith
      rw [hseg_split (by linarith) (by linarith), hseg_split (by linarith) (by linarith),
          hseg_split (by linarith) (by linarith), hseg_split (by linarith) (by linarith),
          hseg_split (by linarith) h1]
    have hG2tr : S.symm '' traceSet G2 =
        (⋃ w ∈ g2Int, S.symm '' ((gStretch (4 * ((i₂ - 1 : ℕ) : ℝ)) σ hσ).wire w.toWire).trace) := by
      ext x; simp only [mem_image, traceSet, mem_iUnion, exists_prop, G2, Stretch.pack, wireSet]
      constructor
      · rintro ⟨y, ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, hy⟩, rfl⟩; exact ⟨w, hw, y, hy, rfl⟩
      · rintro ⟨w, hw, y, hy, rfl⟩; exact ⟨y, ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, hy⟩, rfl⟩
    rw [hG2tr, hg2_enum]
    simp only [biUnion_cons, biUnion_nil, union_empty]
    rw [hB1_0.2, hB1_1.2, hB1_2.2, hB1_3.2, hB1_4.2, hB1_5.2, hB1_6.2, hB1_7.2, hB1_8.2, hB1_9.2,
        hB1_10.2, hB1_11.2, hB1_12.2, hB1_13.2, hB1_14.2, hB1_15.2, hB1_16.2,
        hB2_0.2, hB2_1.2, hB2_2.2, hB2_3.2, hB2_4.2, hB2_5.2]
    have h5tr : ((gStretch (4 * ((i₂ - 1 : ℕ) : ℝ)) σ hσ).wire g2B1I[5].toWire).trace =
        (hseg (aR + 3 / 2) (4 * (i₂ : ℝ)) false).trace := by
      rw [gStretch_iw_trace_of hσ (w := g2B1I[5]) (ax := 216) (ay := 0) (az := 0) (bx := 240) (by_ := 0) (bz := 0) rfl rfl rfl rfl rfl rfl,
          hseg, Wire.trace, hi2]
      simp only [aR, sc, straight, dot, bit]; norm_num
      congr 1 <;> (apply cart_eq <;> ring)
    have h11tr : ((gStretch (4 * ((i₂ - 1 : ℕ) : ℝ)) σ hσ).wire g2B1I[11].toWire).trace =
        (hseg (aR + 3 / 2) (4 * (i₂ : ℝ)) true).trace := by
      rw [gStretch_iw_trace_of hσ (w := g2B1I[11]) (ax := 240) (ay := 60) (az := 0) (bx := 216) (by_ := 60) (bz := 0) rfl rfl rfl rfl rfl rfl,
          hseg, Wire.trace, hi2, segment_symm]
      simp only [aR, sc, straight, dot, bit]; norm_num
      congr 1 <;> (apply cart_eq <;> ring)
    have hTwo := strip_two_pts i₂ rev
    dsimp only at hTwo
    rw [hTwo, hi2, h5tr, h11tr, hrearr23, g2_static_trace hσ, hsplit true, hsplit false, hi2]

end H3Profiles

end

open Set Function Topology OMA.S_arxiv_2407_00238 Pretzel H3Work H3Stage H3Profiles

noncomputable section

namespace H3Main

/-! ### Part 5A: Orientation under a globally affine homeomorphism -/

def OrientsUnder {n : ℕ} (H0 : Space ≃ₜ Space) (P : PolygonalLink n) (j : ℕ) (s : Strip) : Prop :=
  (follows P (H0.symm (stripLevel j s 0 false 0)) (H0.symm (stripLevel j s 1 false (strandDepth s false))) ↔
   follows P (H0.symm (stripLevel j s 0 true 0)) (H0.symm (stripLevel j s 1 true (strandDepth s true)))) ↔
  s.1 = true

lemma orientsUnder_refl {n : ℕ} {P : PolygonalLink n} {j : ℕ} {s : Strip}
    (h : Orients P j s) : OrientsUnder (Homeomorph.refl Space) P j s := h

lemma orientsUnder_rotVert {n m j : ℕ} {P : PolygonalLink m} (hj : j < n) {s : Strip}
    (h : Orients P (n - 1 - j) s) :
    OrientsUnder (rotVert ((4 * ((n - 1 : ℕ) : ℝ) + 1) / 2) 1) P j s := by
  unfold OrientsUnder
  have hS : ∀ b, (rotVert ((4 * ((n - 1 : ℕ) : ℝ) + 1) / 2) 1).symm (stripLevel j s 0 b 0) =
      stripLevel (n - 1 - j) s 0 (!b) 0 ∧
      (rotVert ((4 * ((n - 1 : ℕ) : ℝ) + 1) / 2) 1).symm (stripLevel j s 1 b (strandDepth s b)) =
      stripLevel (n - 1 - j) s 1 (!b) (strandDepth s (!b)) := by
    intro b
    rw [rotVert_symm_one, rotVert_symm_one, rotVert_stripLevel hj s, rotVert_stripLevel hj s,
        neg_zero, strandDepth_not]
    exact ⟨rfl, rfl⟩
  rw [(hS false).1, (hS false).2, (hS true).1, (hS true).2]
  simp only [Bool.not_false, Bool.not_true]
  exact (iff_congr iff_comm Iff.rfl).mpr h

lemma column_profile_under {n : ℕ} {P : PolygonalLink n} {C : Type} {A : Ink C}
    {H0 H : Space ≃ₜ Space} {σ : ℝ} {j : ℕ} {s : Strip}
    (h : Allowed σ s) (ho : OrientsUnder H0 P j s)
    (hH : ∀ b, H.symm (stripLevel j s 0 b 0) = H0.symm (stripLevel j s 0 b 0) ∧
               H.symm (stripLevel j s 1 b (strandDepth s b)) = H0.symm (stripLevel j s 1 b (strandDepth s b)))
    (hf : Flow P A (pullSet H (column j s)))
    (ht : Traffic (pushInk H A) (column j s)) :
    Profile ((pushInk H A).seen (column j s))
      (edgeColors (pushInk H A) j true) (edgeColors (pushInk H A) j false) s.1 (charge s) := by
  let A' := pushInk H A
  let g := placeStrip j s
  have hdir : ∀ b, follows P (H0.symm (stripLevel j s 0 b 0))
      (H0.symm (stripLevel j s 1 b (strandDepth s b))) ↔
      (g.pull A').dir (firstEdge (pairs s) 0 b) = true := by
    intro b
    have hm := g.mem (first_mem (pairs s) h.split.2 0 b)
    have hfol := pullSet_follows_iff hf hm
    obtain ⟨h0, h1⟩ := first_source j s (pairs s) b
    rw [h0, h1, (hH b).1, (hH b).2] at hfol
    exact hfol
  have hd : ((g.pull A').dir (firstEdge (pairs s) 0 false) =
      (g.pull A').dir (firstEdge (pairs s) 0 true)) ↔ s.1 = true := by
    unfold OrientsUnder at ho
    rw [hdir false, hdir true] at ho
    rw [← ho]
    cases (g.pull A').dir (firstEdge (pairs s) 0 false) <;>
      cases (g.pull A').dir (firstEdge (pairs s) 0 true) <;> simp
  have hh := col_profile_aux h.split.2 j0 (g.traffic ht) hd rfl rfl h.split.1
  have h0 : ports (g.pull A') 0 0 = edgeColors A' j true := by
    funext b; exact congrArg A'.atN (top_port j s b)
  have h1 : ports (g.pull A') 0 (depth s.2.natAbs) = edgeColors A' j false := by
    funext b; exact congrArg A'.atN (floor_port j s b)
  unfold LocalProfile at hh
  rw [h0, h1, ← g.seen] at hh
  exact hh

lemma column_flipped_profile_under {n : ℕ} {P : PolygonalLink n} {C : Type} {A : Ink C}
    {H0 : Space ≃ₜ Space} {σ aL aR : ℝ} {j : ℕ} {s : Strip}
    (hs : Sign σ) (h : Allowed σ s) (ho : OrientsUnder H0 P j s)
    (hx1 : aL + 3 / 2 ≤ 4 * (j : ℝ)) (hx2 : 4 * (j : ℝ) + 1 ≤ aR)
    (hf : Flow P A (pullSet (H0.trans (stage1 σ aL aR 1)) (column j s)))
    (ht : Traffic (pushInk (H0.trans (stage1 σ aL aR 1)) A) (column j s)) :
    Profile ((pushInk (H0.trans (stage1 σ aL aR 1)) A).seen (column j s))
      (edgeColors (pushInk (H0.trans (stage1 σ aL aR 1)) A) j true)
      (edgeColors (pushInk (H0.trans (stage1 σ aL aR 1)) A) j false) s.1 (charge s) := by
  let S := stage1 σ aL aR 1
  let H := H0.trans S
  let A' := pushInk H A
  let g := placeStrip j s
  obtain ⟨hmem_foot, hdir_foot⟩ := blocks_foot_dir (pairs s) (leftCount s) h.split.2 (g.traffic ht)
  rw [h.split.1] at hmem_foot hdir_foot
  have hfoot_dir : ∀ b, (g.pull A').dir ((shift (2 * (s.2.natAbs : ℝ))).wire (foot b)) = true ↔
      ¬ follows P (H0.symm (stripLevel j s 0 b 0)) (H0.symm (stripLevel j s 1 b (strandDepth s b))) := by
    intro b
    let w := g.wire ((shift (2 * (s.2.natAbs : ℝ))).wire (foot b))
    have hw_mem : w ∈ column j s := g.mem (hmem_foot b)
    have ha_src : w.a.src = stripLevel j s (2 * s.2.natAbs) b (strandDepth s (!b)) := by
      have := port_at j s s.2.natAbs 0 1 b
      simp only [Nat.cast_zero, Nat.add_zero] at this
      change g.place ((shift (2 * (s.2.natAbs : ℝ))).place (port 1 0 b).src) = _
      rw [this]; cases b <;> simp [depth_side]
    have hb_src : w.b.src = stripLevel j s (2 * s.2.natAbs + 1) b 0 := by
      have := port_at j s s.2.natAbs 1 0 b
      simp only [Nat.cast_one] at this
      change g.place ((shift (2 * (s.2.natAbs : ℝ))).place (port 0 1 b).src) = _
      rw [this]; cases b <;> simp
    have hHa : H.symm w.a.src = H0.symm (stripLevel j s 1 b (strandDepth s b)) := by
      change H0.symm (S.symm w.a.src) = _
      congr 1
      rw [ha_src, stage1_middle_symm hs]
      · rw [flipPt_stripLevel j s (by omega), strandDepth_not, Bool.not_not,
            show 2 * s.2.natAbs + 1 - 2 * s.2.natAbs = 1 by omega]
      · simp only [stripLevel, cart0]; linarith [(lane_range j b).1]
      · simp only [stripLevel, cart0]; linarith [(lane_range j b).2]
      · simp only [stripLevel, cart1, stripHeight]
        have hpos : (0 : ℝ) < 2 * (s.2.natAbs : ℝ) + 1 := by positivity
        exact ⟨by rw [sub_nonneg, div_le_one hpos]; push_cast; linarith, by rw [sub_le_self_iff]; positivity⟩
      · simp only [stripLevel, cart2]; cases b <;> cases hlo : leftOver s <;> norm_num [strandDepth, hlo]
    have hHb : H.symm w.b.src = H0.symm (stripLevel j s 0 b 0) := by
      change H0.symm (S.symm w.b.src) = _
      congr 1
      rw [hb_src, stage1_middle_symm hs]
      · rw [flipPt_stripLevel j s (by omega), neg_zero,
            show 2 * s.2.natAbs + 1 - (2 * s.2.natAbs + 1) = 0 by omega]
      · simp only [stripLevel, cart0]; linarith [(lane_range j b).1]
      · simp only [stripLevel, cart0]; linarith [(lane_range j b).2]
      · simp only [stripLevel, cart1, stripHeight]
        have hpos : (0 : ℝ) < 2 * (s.2.natAbs : ℝ) + 1 := by positivity
        have : (2 * (s.2.natAbs : ℝ) + 1) / (2 * (s.2.natAbs : ℝ) + 1) = 1 := div_self hpos.ne'
        push_cast; rw [this, sub_self]; exact j0
      · simp only [stripLevel, cart2]; norm_num
    have hpmem := mem_image_of_mem (pullWire H) hw_mem
    have hAl := hf.along _ hpmem
    have hCord := hf.cord _ hpmem
    change A'.dir w = true ↔ _
    have hrev : Aligned P (!(A'.dir w)) (H0.symm (stripLevel j s 0 b 0))
        (H0.symm (stripLevel j s 1 b (strandDepth s b))) := by
      have := hAl.rev
      change Aligned P (!(A'.dir w)) (H.symm w.b.src) (H.symm w.a.src) at this
      rwa [hHa, hHb] at this
    have hfol : follows P (H0.symm (stripLevel j s 0 b 0)) (H0.symm (stripLevel j s 1 b (strandDepth s b))) ↔
        (!A'.dir w) = true :=
      hrev.follows_iff
        (by rw [← hHa, ← hHb, segment_symm]; exact hCord.1)
        (by rw [← hHa, ← hHb]; exact hCord.2.symm)
    rw [hfol]
    cases A'.dir w <;> simp
  have hd : ((g.pull A').dir (firstEdge (pairs s) 0 false) =
      (g.pull A').dir (firstEdge (pairs s) 0 true)) ↔ s.1 = true := by
    rw [hdir_foot]
    unfold OrientsUnder at ho
    rw [← ho]
    have hf0 := hfoot_dir false
    have hf1 := hfoot_dir true
    cases h0 : (g.pull A').dir ((shift (2 * (s.2.natAbs : ℝ))).wire (foot false)) <;>
      cases h1 : (g.pull A').dir ((shift (2 * (s.2.natAbs : ℝ))).wire (foot true)) <;>
      simp_all
  have hh := col_profile_aux h.split.2 j0 (g.traffic ht) hd rfl rfl h.split.1
  have h0 : ports (g.pull A') 0 0 = edgeColors A' j true := by
    funext b; exact congrArg A'.atN (top_port j s b)
  have h1 : ports (g.pull A') 0 (depth s.2.natAbs) = edgeColors A' j false := by
    funext b; exact congrArg A'.atN (floor_port j s b)
  unfold LocalProfile at hh
  rw [h0, h1, ← g.seen] at hh
  exact hh

private lemma gStretch_iw_a_of {x0 σ : ℝ} (hσ : σ ≠ 0) {w : IntWire}
    {ax ay az : ℤ} (hax : w.ax = ax) (hay : w.ay = ay) (haz : w.az = az) :
    ((gStretch x0 σ hσ).wire w.toWire).a.src = cart (x0 + sc ax) (sc ay) (σ * sc az) := by
  simp only [Stretch.wire, Stretch.node, gStretch_place, IntWire.toWire, mkPt, cart0, cart1, cart2, hax, hay, haz]

private lemma gStretch_iw_b_of {x0 σ : ℝ} (hσ : σ ≠ 0) {w : IntWire}
    {bx by_ bz : ℤ} (hbx : w.bx = bx) (hby : w.by_ = by_) (hbz : w.bz = bz) :
    ((gStretch x0 σ hσ).wire w.toWire).b.src = cart (x0 + sc bx) (sc by_) (σ * sc bz) := by
  simp only [Stretch.wire, Stretch.node, gStretch_place, IntWire.toWire, mkPt, cart0, cart1, cart2, hbx, hby, hbz]

lemma antiparallel_dir_eq {n : ℕ} {P : PolygonalLink n} {C : Type} {A : Ink C}
    {H0 H : Space ≃ₜ Space} {E : Set Wire} {j : ℕ} {rev : Bool} {wL wR : Wire}
    (ho : OrientsUnder H0 P j (false, signed rev 2))
    (hwL : wL ∈ E) (hwR : wR ∈ E)
    (hLa : H.symm wL.a.src = H0.symm (stripLevel j (false, signed rev 2) 1 false (strandDepth (false, signed rev 2) false)))
    (hLb : H.symm wL.b.src = H0.symm (stripLevel j (false, signed rev 2) 0 false 0))
    (hRa : H.symm wR.a.src = H0.symm (stripLevel j (false, signed rev 2) 0 true 0))
    (hRb : H.symm wR.b.src = H0.symm (stripLevel j (false, signed rev 2) 1 true (strandDepth (false, signed rev 2) true)))
    (hf : Flow P A (pullSet H E)) :
    (pushInk H A).dir wL = (pushInk H A).dir wR := by
  let s : Strip := (false, signed rev 2)
  have hmL := mem_image_of_mem (pullWire H) hwL
  have hmR := mem_image_of_mem (pullWire H) hwR
  have hrevL : Aligned P (!((pushInk H A).dir wL))
      (H0.symm (stripLevel j s 0 false 0)) (H0.symm (stripLevel j s 1 false (strandDepth s false))) := by
    have := (hf.along _ hmL).rev
    change Aligned P (!((pushInk H A).dir wL)) (H.symm wL.b.src) (H.symm wL.a.src) at this
    rwa [hLa, hLb] at this
  have hfolL : follows P (H0.symm (stripLevel j s 0 false 0))
      (H0.symm (stripLevel j s 1 false (strandDepth s false))) ↔
      (!((pushInk H A).dir wL)) = true :=
    hrevL.follows_iff
      (by rw [← hLa, ← hLb, segment_symm]; exact (hf.cord _ hmL).1)
      (by rw [← hLa, ← hLb]; exact (hf.cord _ hmL).2.symm)
  have hfolR : follows P (H0.symm (stripLevel j s 0 true 0))
      (H0.symm (stripLevel j s 1 true (strandDepth s true))) ↔
      (pushInk H A).dir wR = true := by
    have := pullSet_follows_iff hf hwR
    rwa [hRa, hRb] at this
  unfold OrientsUnder at ho
  rw [hfolL, hfolR] at ho
  have hsF : s.1 = false := rfl
  cases h1 : (pushInk H A).dir wL <;> cases h2 : (pushInk H A).dir wR <;> simp_all

/-! ### Part 5B: Case 1 — Adjacent strips (`i₂ = i₁ + 1`) using Gadget 3 -/

def rowAdj (n i₁ : ℕ) (h : Bool) : Set Wire :=
  (⋃ j : {k : Fin n // k.val ≠ i₁}, {bridge j.val.val h}) ∪ {lid n h, side n h false, side n h true}

def shellAdj (n i₁ : ℕ) : Set Wire := rowAdj n i₁ true ∪ rowAdj n i₁ false

lemma rowAdj_sub (n i₁ : ℕ) (h : Bool) : rowAdj n i₁ h ⊆ row n h := by
  rintro e (he | he)
  · obtain ⟨j, hj⟩ := mem_iUnion.mp he
    rw [mem_singleton_iff.mp hj]
    exact bridge_mem j.val.isLt h
  · exact Or.inr he

lemma shellAdj_sub (n i₁ : ℕ) : shellAdj n i₁ ⊆ shell n :=
  union_subset_union (rowAdj_sub n i₁ true) (rowAdj_sub n i₁ false)

lemma shellAdj_piece (n i₁ : ℕ) : Piece (shellAdj n i₁) := by
  have hsub := shellAdj_sub n i₁
  have hp := shell_piece n
  exact ⟨hp.fin.subset hsub, fun e he => hp.one e (hsub he),
    fun e he f hf => hp.both e (hsub he) f (hsub hf),
    fun e he t ht => by simp [Wire.hit, (shell_flat (hsub he)).1] at ht⟩

lemma shellAdj_flatAway {n i₁ : ℕ} (hi : i₁ + 1 ≤ n) {f : Wire} (hf : f ∈ shellAdj n i₁) :
    FlatAway (4 * (i₁ : ℝ)) (4 * (i₁ : ℝ) + 5) f := by
  have hlt : 4 * (i₁ : ℝ) < 4 * (i₁ : ℝ) + 5 := by linarith
  have hn : 4 * (i₁ : ℝ) + 5 ≤ lane n true := by
    have : (i₁ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hi
    simp only [lane, if_true]; linarith
  have hrow : ∀ h, f ∈ rowAdj n i₁ h → FlatAway (4 * (i₁ : ℝ)) (4 * (i₁ : ℝ) + 5) f := by
    intro h hmem
    rcases hmem with hbr | hrest
    · obtain ⟨⟨j, hjne⟩, hj⟩ := mem_iUnion.mp hbr
      rw [mem_singleton_iff.mp hj]
      apply flatAway_bridge hlt
      rcases lt_or_gt_of_ne hjne with h1 | h1
      · left; have : (j.val : ℝ) + 1 ≤ (i₁ : ℝ) := by exact_mod_cast h1
        dsimp only; linarith
      · right; have : (i₁ : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast h1
        dsimp only; linarith
    · rcases hrest with rfl | rfl | rfl
      · exact flatAway_lid _ _ n h
      · exact flatAway_side (by positivity) hn h false
      · exact flatAway_side (by positivity) hn h true
  exact hf.elim (hrow true) (hrow false)

lemma rowAdj_trace {n i₁ : ℕ} (hi : i₁ < n) (h : Bool) :
    traceSet (rowAdj n i₁ h) ∪ (bridge i₁ h).trace = traceSet (row n h) := by
  ext x
  simp only [mem_union, traceSet, mem_iUnion, exists_prop, rowAdj, row, mem_insert_iff,
    mem_singleton_iff]
  constructor
  · rintro (⟨e, (⟨⟨j, _⟩, rfl⟩ | rfl | rfl | rfl), hx⟩ | hx)
    · exact ⟨bridge j.val h, Or.inl ⟨j, rfl⟩, hx⟩
    · exact ⟨lid n h, Or.inr (Or.inl rfl), hx⟩
    · exact ⟨side n h false, Or.inr (Or.inr (Or.inl rfl)), hx⟩
    · exact ⟨side n h true, Or.inr (Or.inr (Or.inr rfl)), hx⟩
    · exact ⟨bridge i₁ h, Or.inl ⟨⟨i₁, hi⟩, rfl⟩, hx⟩
  · rintro ⟨e, (⟨j, rfl⟩ | rfl | rfl | rfl), hx⟩
    · by_cases hjeq : j.val = i₁
      · right; rwa [← hjeq]
      · left; exact ⟨bridge j.val h, Or.inl ⟨⟨j, hjeq⟩, rfl⟩, hx⟩
    · left; exact ⟨lid n h, Or.inr (Or.inl rfl), hx⟩
    · left; exact ⟨side n h false, Or.inr (Or.inr (Or.inl rfl)), hx⟩
    · left; exact ⟨side n h true, Or.inr (Or.inr (Or.inr rfl)), hx⟩

set_option maxHeartbeats 800000 in
lemma bound_adj {n : ℕ} {P : PolygonalLink n} {L : List Strip} {rev : Bool} {i₁ : ℕ}
    {G0 : unitInterval → (Space ≃ₜ Space)}
    (mv0 : Moves G0)
    (haff0 : ∀ a b t, (G0 1).symm (pt a b t) = pt ((G0 1).symm a) ((G0 1).symm b) t)
    (emb : P.embedded) (cover : G0 1 '' P.carrier = pretzelCarrier L)
    (hL : Suitable (handed rev) L)
    (horient : ∀ j : Fin L.length, OrientsUnder (G0 1) P j.val (L.get j))
    (hi : i₁ + 1 < L.length)
    (h1 : L.get ⟨i₁, by omega⟩ = (true, signed rev 1))
    (h2 : L.get ⟨i₁ + 1, hi⟩ = (false, signed rev 2)) :
    braidIndex P ≤ 1 + ∑ j : Fin L.length with j.val ≠ i₁ ∧ j.val ≠ i₁ + 1, price (L.get j) := by
  let σ := handed rev
  have hs : Sign σ := by cases rev <;> simp [Sign, σ, handed]
  have hσ : σ ≠ 0 := sign_ne hs
  let g3 := gStretch (4 * (i₁ : ℝ)) σ hσ
  let G3 : Set Wire := g3.pack (wireSet g3Int)
  let cols : Set Wire := ⋃ j : {k : Fin L.length // k.val ≠ i₁ ∧ k.val ≠ i₁ + 1},
    column j.val.val (L.get j.val)
  let sh : Set Wire := shellAdj (L.length - 1) i₁
  let E : Set Wire := G3 ∪ cols ∪ sh
  have hG3_box : ∀ e ∈ G3, WireBox (4 * (i₁ : ℝ)) (4 * (i₁ : ℝ) + 5) e ∧ Z0Flat e := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have hb := gStretch_box (x0 := 4 * (i₁ : ℝ)) hσ (checkBoundOne_sound (List.all_eq_true.mp g3_bounds w hw))
    have hz := gStretch_z0flat (x0 := 4 * (i₁ : ℝ)) hσ (fun s hst hz0 => checkZ0Flat_sound (List.all_eq_true.mp g3_z0flat w hw) hst hz0)
    have hlo : 4 * (i₁ : ℝ) + sc 0 = 4 * (i₁ : ℝ) := by norm_num [sc]
    have hhi : 4 * (i₁ : ℝ) + sc 300 = 4 * (i₁ : ℝ) + 5 := by norm_num [sc]
    rw [hlo, hhi] at hb
    exact ⟨hb, hz⟩
  have hG3_col : ∀ j : Fin L.length, j.val ≠ i₁ → j.val ≠ i₁ + 1 →
      ∀ e ∈ G3, ∀ f ∈ column j.val (L.get j), Match e f ∧ yPair e f := by
    intro j hj1 hj2 e he f hf
    apply box_col_sep (hG3_box e he).1 (hL j) hf
    rcases lt_or_gt_of_ne hj1 with hlt | hgt
    · left; have : (j.val : ℝ) + 1 ≤ (i₁ : ℝ) := by exact_mod_cast hlt
      linarith
    · right; have : (i₁ : ℝ) + 2 ≤ (j.val : ℝ) := by exact_mod_cast (show i₁ + 2 ≤ j.val by omega)
      linarith
  have hG3_sh : ∀ e ∈ G3, ∀ f ∈ sh, Match e f ∧ yPair e f := fun e he f hf =>
    box_flat_sep (hG3_box e he).1 (hG3_box e he).2 (shellAdj_flatAway (by omega) hf)
  have hcols_piece : Piece cols := by
    dsimp only [cols]
    apply Piece.iUnion (fun j : {k : Fin L.length // k.val ≠ i₁ ∧ k.val ≠ i₁ + 1} => column_piece j.val.val (hL j.val))
    intro j k hjk e he f hf
    exact (columns_apart (hL j.val) (hL k.val) (fun heq => hjk (Subtype.ext (Fin.ext heq))) he hf).1
  have hG3_piece : Piece G3 := g3.piece (wireSet_piece g3_self g3_pair g3_zpair g3_marked)
  have hsh_piece : Piece sh := shellAdj_piece (L.length - 1) i₁
  have hE_piece : Piece E := by
    refine (hG3_piece.union hcols_piece ?_).union hsh_piece ?_
    · intro e he f hf
      obtain ⟨j, hj⟩ := mem_iUnion.mp hf
      exact (hG3_col j.val j.property.1 j.property.2 e he f hj).1
    · rintro e (he | he) f hf
      · exact (hG3_sh e he f hf).1
      · obtain ⟨j, hj⟩ := mem_iUnion.mp he
        exact shell_column (hL j.val) hj (shellAdj_sub _ _ hf)
  have hE_shear : Shearable σ E := by
    have hG3_sh' := gStretch_shearable (x0 := 4 * (i₁ : ℝ)) hs (wireSet_shearable g3_zpair g3_ypair g3_xok)
    refine ⟨fun e he f hf => (hE_piece.both e he f hf).2, ?_, ?_⟩
    · intro e he f hf
      rcases he with (he | he) | he <;> rcases hf with (hf | hf) | hf
      · exact hG3_sh'.y e he f hf
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hf
        exact (hG3_col j.val j.property.1 j.property.2 e he f hj).2
      · exact (hG3_sh e he f hf).2
      · obtain ⟨j, hj⟩ := mem_iUnion.mp he
        intro s hst t htt hx hz
        exact ((hG3_col j.val j.property.1 j.property.2 f hf e hj).2 t htt s hst hx.symm hz.symm).symm
      · obtain ⟨j, hj⟩ := mem_iUnion.mp he
        obtain ⟨k, hk⟩ := mem_iUnion.mp hf
        by_cases hjk : j = k
        · subst hjk; exact (column_kin j.val.val hs (hL j.val) e hj).pair (column_kin j.val.val hs (hL j.val) f hk)
        · exact (columns_apart (hL j.val) (hL k.val) (fun heq => hjk (Subtype.ext (Fin.ext heq))) hj hk).2
      · obtain ⟨j, hj⟩ := mem_iUnion.mp he
        exact flat_y (column_kin j.val.val hs (hL j.val) e hj) (shell_flat (shellAdj_sub _ _ hf))
      · intro s hst t htt hx hz
        exact ((hG3_sh f hf e he).2 t htt s hst hx.symm hz.symm).symm
      · obtain ⟨k, hk⟩ := mem_iUnion.mp hf
        intro s hst t htt hx hz
        exact (flat_y (column_kin k.val.val hs (hL k.val) f hk) (shell_flat (shellAdj_sub _ _ he)) t htt s hst hx.symm hz.symm).symm
      · exact flat_y ((shell_flat (shellAdj_sub _ _ he)).still.kin hs 0) (shell_flat (shellAdj_sub _ _ hf))
    · rintro e ((he | he) | he)
      · exact hG3_sh'.x e he
      · obtain ⟨j, hj⟩ := mem_iUnion.mp he
        exact (column_kin j.val.val hs (hL j.val) e hj).1
      · exact ((shell_flat (shellAdj_sub _ _ he)).still.kin hs 0).1
  -- Trace of E equals pretzelCarrier L!
  have hE_trace : traceSet E = pretzelCarrier L := by
    rw [← whole_trace hL]
    have hsh_tr : traceSet sh ∪ (bridge i₁ true).trace ∪ (bridge i₁ false).trace = traceSet (shell (L.length - 1)) := by
      dsimp only [sh]
      rw [shellAdj, trace_union, shell, trace_union]
      have ht := rowAdj_trace (n := L.length - 1) (i₁ := i₁) (by omega) true
      have hf := rowAdj_trace (n := L.length - 1) (i₁ := i₁) (by omega) false
      rw [← ht, ← hf]; ac_rfl
    have hcols_tr : traceSet cols ∪ stripCarrier i₁ (L.get ⟨i₁, by omega⟩) ∪
        stripCarrier (i₁ + 1) (L.get ⟨i₁ + 1, hi⟩) = traceSet (columns L) := by
      dsimp only [cols]
      rw [trace_columns hL, trace_iUnion]
      ext x; simp only [mem_union, mem_iUnion]
      constructor
      · rintro ((⟨j, hj⟩ | hx) | hx)
        · rw [column_trace j.val.val (hL j.val)] at hj; exact ⟨j.val, hj⟩
        · exact ⟨⟨i₁, by omega⟩, hx⟩
        · exact ⟨⟨i₁ + 1, hi⟩, hx⟩
      · rintro ⟨j, hj⟩
        by_cases hj1 : j.val = i₁
        · left; right; have heq : j = ⟨i₁, by omega⟩ := Fin.ext hj1; rw [heq] at hj; exact hj
        · by_cases hj2 : j.val = i₁ + 1
          · right; have heq : j = ⟨i₁ + 1, hi⟩ := Fin.ext hj2; rw [heq] at hj; exact hj
          · left; left; refine ⟨⟨j, hj1, hj2⟩, ?_⟩
            rwa [column_trace j.val (hL j)]
    have hg3_tr := g3_trace i₁ rev
    dsimp only at hg3_tr
    dsimp only [E]
    rw [trace_union, trace_union, hg3_tr, ← h1, ← h2, whole, trace_union, ← hsh_tr, ← hcols_tr]
    ac_rfl
  -- Motion + pullback along G0!
  obtain ⟨G2, mv2, lift2⟩ := make_motion hE_piece.fin hE_shear
  have haffE : AffineOn (G0 1) E := fun e _ t _ => haff0 e.a.src e.b.src t
  have hcoverP : P.carrier = traceSet (pullSet (G0 1) E) := by
    rw [pullSet_trace haffE, hE_trace, ← cover]
    exact ((G0 1).toEquiv.symm_image_image P.carrier).symm
  apply estimate emb hcoverP (pullSet_drawing hE_piece.draw)
    (moves_trans mv0 mv2) (pullSet_lifts haffE lift2)
  intro C _ A flow hall
  have htr0 := flow.traffic emb hcoverP (pullSet_drawing hE_piece.draw) (pullSet_lifts haffE lift2)
  have ht : Traffic (pushInk (G0 1) A) E := pullSet_traffic htr0
  let A' := pushInk (G0 1) A
  have hall' : A'.seen E = univ := by rw [← pullSet_seen]; exact hall
  -- Profiles of columns j ∉ {i₁, i₁ + 1}
  have hcol_prof : ∀ j : Fin L.length, j.val ≠ i₁ → j.val ≠ i₁ + 1 →
      Profile (A'.seen (column j.val (L.get j))) (edgeColors A' j.val true)
        (edgeColors A' j.val false) (L.get j).1 (charge (L.get j)) := by
    intro j hj1 hj2
    have hsub : column j.val (L.get j) ⊆ E := fun _ hw =>
      Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j, hj1, hj2⟩, hw⟩))
    exact column_profile_under (hL j) (horient j) (fun _ => ⟨rfl, rfl⟩)
      (flow.sub (image_mono hsub)) (ht.sub hsub)
  -- Profile of G3!
  have hG3_sub : G3 ⊆ E := fun _ hw => Or.inl (Or.inl hw)
  have hG3_dir : (g3.pull A').dir (g3A1I[8].toWire) = (g3.pull A').dir (g2B2I[0].toWire) := by
    apply antiparallel_dir_eq (H0 := G0 1) (H := G0 1) (j := i₁ + 1) (rev := rev)
      (by rw [← h2]; exact horient ⟨i₁ + 1, hi⟩)
      (hG3_sub (g3.mem ⟨g3A1I[8], by decide, rfl⟩))
      (hG3_sub (g3.mem ⟨g2B2I[0], by decide, rfl⟩)) _ _ _ _ flow
    · congr 1
      rw [show g3 = gStretch (4 * (i₁ : ℝ)) σ hσ from rfl,
          gStretch_iw_a_of hσ (w := g3A1I[8]) (ax := 240) (ay := 48) (az := 60) rfl rfl rfl]
      cases rev <;>
      · simp only [stripLevel, stripHeight, lane, strandDepth, leftOver, signed, handed, σ, sc]
        norm_num; apply cart_eq <;> ring
    · congr 1
      rw [show g3 = gStretch (4 * (i₁ : ℝ)) σ hσ from rfl,
          gStretch_iw_b_of hσ (w := g3A1I[8]) (bx := 240) (by_ := 60) (bz := 0) rfl rfl rfl]
      cases rev <;>
      · simp only [stripLevel, stripHeight, lane, signed, handed, σ, sc]
        norm_num; apply cart_eq <;> ring
    · congr 1
      rw [show g3 = gStretch (4 * (i₁ : ℝ)) σ hσ from rfl,
          gStretch_iw_a_of hσ (w := g2B2I[0]) (ax := 300) (ay := 60) (az := 0) rfl rfl rfl]
      cases rev <;>
      · simp only [stripLevel, stripHeight, lane, signed, handed, σ, sc]
        norm_num; apply cart_eq <;> ring
    · congr 1
      rw [show g3 = gStretch (4 * (i₁ : ℝ)) σ hσ from rfl,
          gStretch_iw_b_of hσ (w := g2B2I[0]) (bx := 300) (by_ := 48) (bz := -60) rfl rfl rfl]
      cases rev <;>
      · simp only [stripLevel, stripHeight, lane, strandDepth, leftOver, signed, handed, σ, sc]
        norm_num; apply cart_eq <;> ring
  have hG3_prof := g3_profile_local (g3.traffic (ht.sub hG3_sub)) hG3_dir
  have hG3_ports : ∀ top : Bool,
      (g3.pull A').atN (dot 0 (bit top) 0) = edgeColors A' i₁ top false ∧
      (g3.pull A').atN (dot 5 (bit top) 0) = edgeColors A' (i₁ + 1) top true := by
    intro top; constructor
    · change A'.atN (g3.node (dot 0 (bit top) 0)) = A'.atN (rim i₁ top false)
      congr 1; simp [g3, Stretch.node, gStretch_place, dot, rim, lane, cart0, cart1, cart2]
    · change A'.atN (g3.node (dot 5 (bit top) 0)) = A'.atN (rim (i₁ + 1) top true)
      congr 1; simp only [g3, Stretch.node, gStretch_place, dot, rim, lane, if_true, Nat.cast_add, Nat.cast_one,
        cart0, cart1, cart2]
      congr 1 <;> (apply cart_eq <;> ring)
  have hG3_p01 : (g3.pull A').atN (dot 0 1 0) = edgeColors A' i₁ true false := by
    simpa [bit] using (hG3_ports true).1
  have hG3_p00 : (g3.pull A').atN (dot 0 0 0) = edgeColors A' i₁ false false := by
    simpa [bit] using (hG3_ports false).1
  have hG3_p51 : (g3.pull A').atN (dot 5 1 0) = edgeColors A' (i₁ + 1) true true := by
    simpa [bit] using (hG3_ports true).2
  have hG3_p50 : (g3.pull A').atN (dot 5 0 0) = edgeColors A' (i₁ + 1) false true := by
    simpa [bit] using (hG3_ports false).2
  -- Counting with U = {edgeColors A' (i₁ + 1) true true} ∪ ⋃_{j ∉ {i₁, i₁+1}} T j!
  classical
  let _ := Fintype.ofFinite C
  let I := Finset.univ.filter (fun j : Fin L.length => j.val ≠ i₁ ∧ j.val ≠ i₁ + 1)
  have hres_ex : ∀ j : Fin L.length, ∃ T : Finset C,
      (j.val ≠ i₁ ∧ j.val ≠ i₁ + 1 → T.card ≤ price (L.get j) ∧ Reserve A' j.val (L.get j) T) := by
    intro j
    by_cases hj : j.val ≠ i₁ ∧ j.val ≠ i₁ + 1
    · obtain ⟨T, hT, hr⟩ := reserve_exists (hcol_prof j hj.1 hj.2)
      exact ⟨T, fun _ => ⟨hT, hr⟩⟩
    · exact ⟨∅, fun h => (hj h).elim⟩
  choose T hT using hres_ex
  let x0 := edgeColors A' (i₁ + 1) true true
  let U : Finset C := insert x0 (I.biUnion T)
  have hRU : ∀ j : Fin L.length, j.val ≠ i₁ → j.val ≠ i₁ + 1 → Reserve A' j.val (L.get j) U := by
    intro j hj1 hj2
    apply ((hT j ⟨hj1, hj2⟩).2).mono _ (hcol_prof j hj1 hj2)
    intro c hc
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1, hj2⟩, hc⟩)
  have hG3_vertR : edgeColors A' (i₁ + 1) true true = edgeColors A' (i₁ + 1) false true := by
    have hv : (g3.pull A').atN (dot 5 1 0) = (g3.pull A').atN (dot 5 0 0) := by
      simpa using hG3_prof.vert rfl true
    rwa [hG3_p51, hG3_p50] at hv
  have hsh_tr : Traffic A' sh := ht.sub (fun _ hw => Or.inr hw)
  have hbr_eq : ∀ top (j : ℕ), j < L.length - 1 → j ≠ i₁ →
      edgeColors A' j top true = edgeColors A' (j + 1) top false := by
    intro top j hj hne
    have hmem : bridge j top ∈ sh := by
      have : bridge j top ∈ rowAdj (L.length - 1) i₁ top :=
        Or.inl (mem_iUnion.mpr ⟨⟨⟨j, hj⟩, hne⟩, rfl⟩)
      cases top; exact Or.inr this; exact Or.inl this
    exact hsh_tr.plain hmem rfl
  have hout_eq : ∀ top, edgeColors A' (L.length - 1) top true = edgeColors A' 0 top false := by
    intro top
    have hsubR : ∀ e ∈ ({lid (L.length - 1) top, side (L.length - 1) top false, side (L.length - 1) top true} : Set Wire), e ∈ sh := by
      intro e he
      cases top; exact Or.inr (Or.inr he); exact Or.inl (Or.inr he)
    have hL' := hsh_tr.plain (hsubR _ (Or.inr (Or.inl rfl))) rfl
    have hR' := hsh_tr.plain (hsubR _ (Or.inr (Or.inr rfl))) rfl
    have hM' := hsh_tr.plain (hsubR _ (Or.inl rfl)) rfl
    exact hR'.symm.trans (hM'.symm.trans hL')
  -- Walk from i₁ + 1 to n-1, wrap to 0, walk to i₁!
  have hright_hi : ∀ top k, i₁ + 1 ≤ k → k < L.length → edgeColors A' k top true ∈ U := by
    intro top k hk1 hk2
    have hbase : edgeColors A' (i₁ + 1) top true ∈ U := by
      cases top
      · rw [← hG3_vertR]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_self _ _
    have hstep : ∀ j, j < L.length - 1 → i₁ + 1 ≤ j →
        edgeColors A' j top true ∈ U → edgeColors A' (j + 1) top true ∈ U := by
      intro j hj hji hU
      have hbr := hbr_eq top j hj (by omega)
      exact (hRU ⟨j + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)).through top (hbr ▸ hU)
    induction k, hk1 using Nat.le_induction with
    | base => exact hbase
    | succ j hji ih => exact hstep j (by omega) hji (ih (by omega))
  have hstart : ∀ top, edgeColors A' 0 top false ∈ U := fun top =>
    hout_eq top ▸ hright_hi top (L.length - 1) (by omega) (by omega)
  have hright_lo : ∀ top k, k < i₁ → edgeColors A' k top true ∈ U := by
    intro top k hk
    induction k with
    | zero => exact (hRU ⟨0, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)).through top (hstart top)
    | succ j ih =>
      have hbr := hbr_eq top j (by omega) (by omega)
      exact (hRU ⟨j + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)).through top (hbr ▸ ih (by omega))
  have hport_L : ∀ top k, k < L.length → k ≠ i₁ + 1 → edgeColors A' k top false ∈ U := by
    intro top k hk hne
    cases k with
    | zero => exact hstart top
    | succ j =>
      rw [← hbr_eq top j (by omega) (by omega)]
      rcases lt_or_gt_of_ne (show j ≠ i₁ by omega) with hlt | hgt
      · exact hright_lo top j hlt
      · exact hright_hi top j (by omega) (by omega)
  have hport_R : ∀ top k, k < L.length → k ≠ i₁ → edgeColors A' k top true ∈ U := by
    intro top k hk hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hright_lo top k hlt
    · exact hright_hi top k (by omega) hk
  -- Every seen color of E is in U!
  have hseenU : A'.seen E ⊆ (↑U : Set C) := by
    dsimp only [E, cols]
    rw [seen_union, seen_union, seen_iUnion]
    rintro c ((hc | hc) | hc)
    · -- G3
      rw [g3.seen] at hc
      obtain ⟨V, hV0, hVseen⟩ := hG3_prof.cost
      have hVemp : V = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hV0)
      rcases hVseen c hc with hV | ⟨b, rfl⟩ | ⟨b, rfl⟩
      · rw [hVemp] at hV; simp at hV
      · cases b
        · change (g3.pull A').atN (dot 0 1 0) ∈ (↑U : Set C); rw [hG3_p01]; exact hport_L true i₁ (by omega) (by omega)
        · change (g3.pull A').atN (dot 5 1 0) ∈ (↑U : Set C); rw [hG3_p51]; exact hport_R true (i₁ + 1) hi (by omega)
      · cases b
        · change (g3.pull A').atN (dot 0 0 0) ∈ (↑U : Set C); rw [hG3_p00]; exact hport_L false i₁ (by omega) (by omega)
        · change (g3.pull A').atN (dot 5 0 0) ∈ (↑U : Set C); rw [hG3_p50]; exact hport_R false (i₁ + 1) hi (by omega)
    · -- cols
      obtain ⟨⟨j, hj1, hj2⟩, hjc⟩ := mem_iUnion.mp hc
      rcases (hRU j hj1 hj2).seen c hjc with h1 | ⟨b, rfl⟩ | ⟨b, rfl⟩
      · exact h1
      · cases b; exact hport_L true j.val j.isLt hj2; exact hport_R true j.val j.isLt hj1
      · cases b; exact hport_L false j.val j.isLt hj2; exact hport_R false j.val j.isLt hj1
    · -- sh
      have hrow_seen : ∀ top, A'.seen (rowAdj (L.length - 1) i₁ top) ⊆ (↑U : Set C) := by
        intro top
        have hsideL_mem : side (L.length - 1) top false ∈ sh := by
          have : side (L.length - 1) top false ∈ rowAdj (L.length - 1) i₁ top := Or.inr (Or.inr (Or.inl rfl))
          cases top; exact Or.inr this; exact Or.inl this
        have hsideL : A'.atN (corner (L.length - 1) top false) ∈ U := by
          have hh : A'.atN (corner (L.length - 1) top false) = edgeColors A' 0 top false :=
            hsh_tr.plain hsideL_mem rfl
          rw [hh]; exact hstart top
        apply seen_of_shows
        intro e he
        have hw : e ∈ sh := by cases top; exact Or.inr he; exact Or.inl he
        have hfl := shell_flat (shellAdj_sub _ _ hw)
        apply hsh_tr.clear hw hfl.1
        rcases he with hbr | rfl | rfl | rfl
        · obtain ⟨⟨j, hjne⟩, rfl⟩ := mem_iUnion.mp hbr
          exact hport_R top j.val (by omega) hjne
        · exact hsideL
        · exact hsideL
        · have hh : A'.atN (corner (L.length - 1) top true) = edgeColors A' (L.length - 1) top true :=
            hsh_tr.plain hw rfl
          change A'.atN (corner (L.length - 1) top true) ∈ (↑U : Set C)
          rw [hh]; exact hport_R top (L.length - 1) (by omega) (by omega)
      dsimp only [sh] at hc
      rw [shellAdj, seen_union] at hc
      exact hc.elim (fun h => hrow_seen true h) (fun h => hrow_seen false h)
  rw [hall'] at hseenU
  calc
    Nat.card C = (Finset.univ : Finset C).card := by rw [Nat.card_eq_fintype_card, Finset.card_univ]
    _ ≤ U.card := Finset.card_le_card (fun c _ => hseenU (mem_univ c))
    _ ≤ 1 + (I.biUnion T).card := by
      dsimp only [U]; have := Finset.card_insert_le x0 (I.biUnion T); omega
    _ ≤ 1 + ∑ j ∈ I, (T j).card := Nat.add_le_add_left Finset.card_biUnion_le 1
    _ ≤ 1 + ∑ j ∈ I, price (L.get j) := Nat.add_le_add_left
      (Finset.sum_le_sum fun j hj => (hT j (Finset.mem_filter.mp hj).2).1) 1

/-! ### Part 5C: Case 2 — Non-adjacent strips (`i₁ + 1 < i₂`) using Stage 1 + Gadgets 1 & 2 -/

def brShortL (i₁ : ℕ) (h : Bool) : Wire :=
  hseg (4 * (i₁ : ℝ) + 5 / 2) (4 * ((i₁ + 1 : ℕ) : ℝ)) h

def brShortR (i₂ : ℕ) (h : Bool) : Wire :=
  hseg (4 * ((i₂ - 1 : ℕ) : ℝ) + 1) (4 * ((i₂ - 1 : ℕ) : ℝ) + 21 / 10) h

def rowNonAdj (n i₁ i₂ : ℕ) (h : Bool) : Set Wire :=
  (⋃ j : {k : Fin n // k.val ≠ i₁ ∧ k.val ≠ i₂ - 1}, {bridge j.val.val h}) ∪
  {brShortL i₁ h, brShortR i₂ h, lid n h, side n h false, side n h true}

def shellNonAdj (n i₁ i₂ : ℕ) : Set Wire :=
  rowNonAdj n i₁ i₂ true ∪ rowNonAdj n i₁ i₂ false

lemma brShortL_flat (i₁ : ℕ) (h : Bool) : Flat (brShortL i₁ h) :=
  flat_hseg (by push_cast; linarith) h

lemma brShortR_flat (i₂ : ℕ) (h : Bool) : Flat (brShortR i₂ h) :=
  flat_hseg (by linarith) h

lemma rowNonAdj_flat {n i₁ i₂ : ℕ} {h : Bool} {e : Wire} (he : e ∈ rowNonAdj n i₁ i₂ h) : Flat e := by
  rcases he with hbr | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨j, hj⟩ := mem_iUnion.mp hbr
    rw [mem_singleton_iff.mp hj]
    exact row_flat (bridge_mem j.val.isLt h)
  · exact brShortL_flat i₁ h
  · exact brShortR_flat i₂ h
  · exact row_flat (lid_mem n h)
  · exact row_flat (side_mem n h false)
  · exact row_flat (side_mem n h true)

lemma shellNonAdj_flat {n i₁ i₂ : ℕ} {e : Wire} (he : e ∈ shellNonAdj n i₁ i₂) : Flat e :=
  he.elim rowNonAdj_flat rowNonAdj_flat

lemma rowNonAdj_y {n i₁ i₂ : ℕ} {h : Bool} {e : Wire} (he : e ∈ rowNonAdj n i₁ i₂ h) {t : ℝ} (ht : t ∈ J) :
    if h then 1 ≤ e.dst t 1 else e.dst t 1 ≤ 0 := by
  rcases he with hbr | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨j, hj⟩ := mem_iUnion.mp hbr; rw [mem_singleton_iff.mp hj]
    exact row_y (bridge_mem j.val.isLt h) ht
  · rw [brShortL, hseg_y]; cases h <;> simp [bit]
  · rw [brShortR, hseg_y]; cases h <;> simp [bit]
  · exact row_y (lid_mem n h) ht
  · exact row_y (side_mem n h false) ht
  · exact row_y (side_mem n h true) ht

private lemma apart_hseg_hseg {a1 b1 a2 b2 : ℝ} (h1 : a1 < b1) (h2 : a2 < b2)
    (hdis : b1 < a2 ∨ b2 < a1) (h : Bool) : Apart (hseg a1 b1 h) (hseg a2 b2 h) := by
  intro s hs t ht hp
  have hx1 := mix_mem (l := a1) (r := b1) ⟨le_rfl, h1.le⟩ ⟨h1.le, le_rfl⟩ hs
  have hx2 := mix_mem (l := a2) (r := b2) ⟨le_rfl, h2.le⟩ ⟨h2.le, le_rfl⟩ ht
  have hx := hp.1
  rw [hseg_x, hseg_x] at hx
  rcases hdis with hd | hd <;> linarith [hx1.1, hx1.2, hx2.1, hx2.2]

private lemma apart_hseg_lid {a b : ℝ} (n : ℕ) (h : Bool) : Apart (hseg a b h) (lid n h) := by
  intro s _ t _ hp; have hy := hp.2; rw [hseg_y, lid_y] at hy; exact (far_ne h hy.symm).elim

private lemma apart_hseg_side {a b : ℝ} {n : ℕ} (ha : 0 < a) (hab : a ≤ b) (hb : b < lane n true) (h c : Bool) :
    Apart (hseg a b h) (side n h c) := by
  intro s hs t _ hp
  have hx := hp.1; rw [hseg_x, side_x] at hx
  have hm := mix_mem (l := a) (r := b) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hs
  cases c
  · simp [farX] at hx; linarith [hm.1, hm.2]
  · simp [farX] at hx; linarith [hm.1, hm.2]

lemma rowNonAdj_piece {n i₁ i₂ : ℕ} (hgap : i₁ + 1 < i₂) (hi2 : i₂ ≤ n) (h : Bool) :
    Piece (rowNonAdj n i₁ i₂ h) := by
  refine Flat.piece (fun _ he => rowNonAdj_flat he) ?_ ?_
  · exact (finite_iUnion (fun _ => finite_singleton _)).union (by simp)
  have hLlt : 4 * (i₁ : ℝ) + 5 / 2 < 4 * ((i₁ + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hRlt : 4 * ((i₂ - 1 : ℕ) : ℝ) + 1 < 4 * ((i₂ - 1 : ℕ) : ℝ) + 21 / 10 := by linarith
  have hLR : 4 * ((i₁ + 1 : ℕ) : ℝ) < 4 * ((i₂ - 1 : ℕ) : ℝ) + 1 := by
    have : ((i₁ + 1 : ℕ) : ℝ) ≤ ((i₂ - 1 : ℕ) : ℝ) := by exact_mod_cast (show i₁ + 1 ≤ i₂ - 1 by omega)
    linarith
  have hLhi : 4 * ((i₁ + 1 : ℕ) : ℝ) < lane n true := by
    have : ((i₁ + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (show i₁ + 1 < n by omega)
    simp only [lane, if_true]; linarith
  have hRhi : 4 * ((i₂ - 1 : ℕ) : ℝ) + 21 / 10 < lane n true := by
    have : ((i₂ - 1 : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show (i₂ - 1) + 1 ≤ n by omega)
    simp only [lane, if_true]; linarith
  have hbrL : ∀ j : Fin n, j.val ≠ i₁ → Apart (bridge j.val h) (brShortL i₁ h) := by
    intro j hj; rw [bridge_eq_hseg, brShortL]
    apply apart_hseg_hseg (by linarith) hLlt
    rcases lt_or_gt_of_ne hj with h1 | h1
    · left; have : (j.val : ℝ) + 1 ≤ (i₁ : ℝ) := by exact_mod_cast h1
      linarith
    · right; have : ((i₁ + 1 : ℕ) : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast h1
      linarith
  have hbrR : ∀ j : Fin n, j.val ≠ i₂ - 1 → Apart (bridge j.val h) (brShortR i₂ h) := by
    intro j hj; rw [bridge_eq_hseg, brShortR]
    apply apart_hseg_hseg (by linarith) hRlt
    rcases lt_or_gt_of_ne hj with h1 | h1
    · left; have : (j.val : ℝ) + 1 ≤ ((i₂ - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    · right; have : ((i₂ - 1 : ℕ) : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast h1
      linarith
  intro e he f hf hne
  rcases he with heB | rfl | rfl | rfl | rfl | rfl <;>
  rcases hf with hfB | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨⟨j, _⟩, rfl⟩ := mem_iUnion.mp heB
    obtain ⟨⟨k, _⟩, rfl⟩ := mem_iUnion.mp hfB
    exact gaps h (fun hjk => hne (congrArg (fun x => bridge x h) hjk))
  · obtain ⟨⟨j, hj1, _⟩, rfl⟩ := mem_iUnion.mp heB; exact hbrL j hj1
  · obtain ⟨⟨j, _, hj2⟩, rfl⟩ := mem_iUnion.mp heB; exact hbrR j hj2
  · obtain ⟨⟨j, _⟩, rfl⟩ := mem_iUnion.mp heB; exact bridge_lid n j.val h
  · obtain ⟨⟨j, _⟩, rfl⟩ := mem_iUnion.mp heB; exact bridge_side j.isLt h false
  · obtain ⟨⟨j, _⟩, rfl⟩ := mem_iUnion.mp heB; exact bridge_side j.isLt h true
  · obtain ⟨⟨k, hk1, _⟩, rfl⟩ := mem_iUnion.mp hfB; exact (hbrL k hk1).rev
  · exact (hne rfl).elim
  · exact apart_hseg_hseg hLlt hRlt (Or.inl hLR) h
  · exact apart_hseg_lid n h
  · exact apart_hseg_side (by positivity) hLlt.le hLhi h false
  · exact apart_hseg_side (by positivity) hLlt.le hLhi h true
  · obtain ⟨⟨k, _, hk2⟩, rfl⟩ := mem_iUnion.mp hfB; exact (hbrR k hk2).rev
  · exact (apart_hseg_hseg hLlt hRlt (Or.inl hLR) h).rev
  · exact (hne rfl).elim
  · exact apart_hseg_lid n h
  · exact apart_hseg_side (by positivity) hRlt.le hRhi h false
  · exact apart_hseg_side (by positivity) hRlt.le hRhi h true
  · obtain ⟨⟨k, _⟩, rfl⟩ := mem_iUnion.mp hfB; exact (bridge_lid n k.val h).rev
  · exact (apart_hseg_lid n h).rev
  · exact (apart_hseg_lid n h).rev
  · exact (hne rfl).elim
  · exact lid_side n h false
  · exact lid_side n h true
  · obtain ⟨⟨k, _⟩, rfl⟩ := mem_iUnion.mp hfB; exact (bridge_side k.isLt h false).rev
  · exact (apart_hseg_side (by positivity) hLlt.le hLhi h false).rev
  · exact (apart_hseg_side (by positivity) hRlt.le hRhi h false).rev
  · exact (lid_side n h false).rev
  · exact (hne rfl).elim
  · exact sides n h hne
  · obtain ⟨⟨k, _⟩, rfl⟩ := mem_iUnion.mp hfB; exact (bridge_side k.isLt h true).rev
  · exact (apart_hseg_side (by positivity) hLlt.le hLhi h true).rev
  · exact (apart_hseg_side (by positivity) hRlt.le hRhi h true).rev
  · exact (lid_side n h true).rev
  · exact sides n h hne
  · exact (hne rfl).elim

lemma shellNonAdj_piece {n i₁ i₂ : ℕ} (hgap : i₁ + 1 < i₂) (hi2 : i₂ ≤ n) :
    Piece (shellNonAdj n i₁ i₂) := by
  apply (rowNonAdj_piece hgap hi2 true).union (rowNonAdj_piece hgap hi2 false)
  intro e he f hf
  refine Apart.matches ?_ (rowNonAdj_flat he) (rowNonAdj_flat hf)
  intro s hs t ht hp
  have h1 : 1 ≤ e.dst s 1 := rowNonAdj_y he hs
  have h2 : f.dst t 1 ≤ 0 := rowNonAdj_y hf ht
  linarith [hp.2]

lemma shellNonAdj_flatAway_G1 {n i₁ i₂ : ℕ} (hgap : i₁ + 1 < i₂) (hi2 : i₂ ≤ n)
    {f : Wire} (hf : f ∈ shellNonAdj n i₁ i₂) :
    FlatAway (4 * (i₁ : ℝ)) (4 * (i₁ : ℝ) + 5 / 2) f := by
  have hlt : 4 * (i₁ : ℝ) < 4 * (i₁ : ℝ) + 5 / 2 := by linarith
  have hn : 4 * (i₁ : ℝ) + 5 / 2 ≤ lane n true := by
    have : (i₁ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show i₁ + 1 ≤ n by omega)
    simp only [lane, if_true]; linarith
  have hrow : ∀ h, f ∈ rowNonAdj n i₁ i₂ h → FlatAway (4 * (i₁ : ℝ)) (4 * (i₁ : ℝ) + 5 / 2) f := by
    intro h hm
    rcases hm with hbr | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨⟨j, hj1, _⟩, rfl⟩ := mem_iUnion.mp hbr
      apply flatAway_bridge hlt
      rcases lt_or_gt_of_ne hj1 with h1 | h1
      · left; have : (j.val : ℝ) + 1 ≤ (i₁ : ℝ) := by exact_mod_cast h1
        dsimp only; linarith
      · right; have : (i₁ : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast h1
        dsimp only; linarith
    · exact flatAway_hseg hlt (by push_cast; linarith) (Or.inr le_rfl) h
    · have : (i₁ : ℝ) + 1 ≤ ((i₂ - 1 : ℕ) : ℝ) := by exact_mod_cast (show i₁ + 1 ≤ i₂ - 1 by omega)
      exact flatAway_hseg hlt (by linarith) (Or.inr (by linarith)) h
    · exact flatAway_lid _ _ n h
    · exact flatAway_side (by positivity) hn h false
    · exact flatAway_side (by positivity) hn h true
  exact hf.elim (hrow true) (hrow false)

lemma shellNonAdj_flatAway_G2 {n i₁ i₂ : ℕ} (hgap : i₁ + 1 < i₂) (hi2 : i₂ ≤ n)
    {f : Wire} (hf : f ∈ shellNonAdj n i₁ i₂) :
    FlatAway (4 * ((i₂ - 1 : ℕ) : ℝ) + 21 / 10) (4 * ((i₂ - 1 : ℕ) : ℝ) + 5) f := by
  have hlt : 4 * ((i₂ - 1 : ℕ) : ℝ) + 21 / 10 < 4 * ((i₂ - 1 : ℕ) : ℝ) + 5 := by linarith
  have hn : 4 * ((i₂ - 1 : ℕ) : ℝ) + 5 ≤ lane n true := by
    have : ((i₂ - 1 : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show (i₂ - 1) + 1 ≤ n by omega)
    simp only [lane, if_true]; linarith
  have hrow : ∀ h, f ∈ rowNonAdj n i₁ i₂ h →
      FlatAway (4 * ((i₂ - 1 : ℕ) : ℝ) + 21 / 10) (4 * ((i₂ - 1 : ℕ) : ℝ) + 5) f := by
    intro h hm
    rcases hm with hbr | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨⟨j, _, hj2⟩, rfl⟩ := mem_iUnion.mp hbr
      apply flatAway_bridge hlt
      rcases lt_or_gt_of_ne hj2 with h1 | h1
      · left; have : (j.val : ℝ) + 1 ≤ ((i₂ - 1 : ℕ) : ℝ) := by exact_mod_cast h1
        dsimp only; linarith
      · right; have : ((i₂ - 1 : ℕ) : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast h1
        dsimp only; linarith
    · have : ((i₁ + 1 : ℕ) : ℝ) ≤ ((i₂ - 1 : ℕ) : ℝ) := by exact_mod_cast (show i₁ + 1 ≤ i₂ - 1 by omega)
      exact flatAway_hseg hlt (by push_cast; linarith) (Or.inl (by linarith)) h
    · exact flatAway_hseg hlt (by linarith) (Or.inl le_rfl) h
    · exact flatAway_lid _ _ n h
    · exact flatAway_side (by positivity) hn h false
    · exact flatAway_side (by positivity) hn h true
  exact hf.elim (hrow true) (hrow false)

private lemma hseg_column_match {σ : ℝ} {u : Strip} {j : ℕ} {e : Wire} {x1 x2 : ℝ} {h : Bool}
    (hu : Allowed σ u) (he : e ∈ column j u)
    (htouch : ∀ t ∈ J, (hseg x1 x2 h).dst t ∈ localX j → EndPt t) :
    Match e (hseg x1 x2 h) := by
  have hcontact : ∀ {s t : ℝ} {p q : Space}, Within j s p q → t ∈ J →
      projectsTogether p ((hseg x1 x2 h).dst t) → EndPt s ∧ EndPt t ∧ p = q ∧ p = (hseg x1 x2 h).dst t := by
    intro s t p q hw ht hp
    have hendY : EndPt (p 1) := by
      rw [hp.2, hseg_y]; cases h <;> simp [EndPt, bit]
    obtain ⟨hs, hq, hz, hx⟩ := hw.2.2 hendY
    have heq := space_eq hp (hz.trans (hseg_z x1 x2 h t).symm)
    exact ⟨hs, htouch t ht (heq ▸ hx), hq, heq⟩
  constructor
  · intro s hs t ht hp
    obtain ⟨h1, h2, _, h3⟩ := hcontact (column_loc hu he hs).2 ht hp
    exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
  · intro s hs t ht hp
    obtain ⟨_, _, h1, _⟩ := hcontact (column_loc hu he hs).1 ht hp
    rw [h1, show (hseg x1 x2 h).src = (hseg x1 x2 h).dst from rfl, sub_self, sub_self]

lemma shellNonAdj_column {n i₁ i₂ j : ℕ} {σ : ℝ} {u : Strip} {e f : Wire}
    (hu : Allowed σ u) (he : e ∈ column j u) (hf : f ∈ shellNonAdj n i₁ i₂) :
    Match e f := by
  have hrow : ∀ h, f ∈ rowNonAdj n i₁ i₂ h → Match e f := by
    intro h hm
    rcases hm with hbr | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨⟨k, _⟩, rfl⟩ := mem_iUnion.mp hbr
      exact shell_column hu he (row_sub n h (bridge_mem k.isLt h))
    · apply hseg_column_match hu he
      intro t ht hx
      have h1 := hx.1; have h2 := hx.2; rw [hseg_x] at h1 h2
      rcases lt_or_ge j (i₁ + 1) with hj | hj
      · have : (j : ℝ) ≤ (i₁ : ℝ) := by exact_mod_cast (show j ≤ i₁ by omega)
        push_cast at h1 h2; nlinarith [ht.1, ht.2]
      · have : (i₁ : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj
        right; push_cast at h1 h2 ⊢; nlinarith [ht.1, ht.2]
    · apply hseg_column_match hu he
      intro t ht hx
      have h1 := hx.1; have h2 := hx.2; rw [hseg_x] at h1 h2
      rcases le_or_gt j (i₂ - 1) with hj | hj
      · have : (j : ℝ) ≤ ((i₂ - 1 : ℕ) : ℝ) := by exact_mod_cast hj
        left; nlinarith [ht.1, ht.2]
      · have : ((i₂ - 1 : ℕ) : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj
        nlinarith [ht.1, ht.2]
    · exact shell_column hu he (row_sub n h (lid_mem n h))
    · exact shell_column hu he (row_sub n h (side_mem n h false))
    · exact shell_column hu he (row_sub n h (side_mem n h true))
  exact hf.elim (hrow true) (hrow false)

private lemma stripCarrier_z {j : ℕ} {s : Strip} {p : Space} (hp : p ∈ stripCarrier j s) :
    p 2 ∈ Icc (-1 : ℝ) 1 := by
  have hsd : ∀ b : Bool, strandDepth s b ∈ Icc (-1 : ℝ) 1 := fun b => by
    cases b <;> cases h : leftOver s <;> norm_num [strandDepth, h]
  have hsegZ : ∀ a b : Space, a 2 ∈ Icc (-1 : ℝ) 1 → b 2 ∈ Icc (-1 : ℝ) 1 →
      ∀ x ∈ segment ℝ a b, x 2 ∈ Icc (-1 : ℝ) 1 := by
    intro a b ha hb x hx
    rw [seg] at hx; obtain ⟨t, ht, rfl⟩ := hx
    exact mix_mem ha hb ht
  unfold stripCarrier at hp
  simp only [mem_union, mem_iUnion] at hp
  rcases hp with (((⟨b, h⟩ | ⟨k, b, h⟩) | ⟨k, b, h⟩) | ⟨b, h⟩)
  · exact hsegZ _ _ (by simp only [stripLevel, cart2]; norm_num) (by simpa [stripLevel, cart2] using hsd b) _ h
  · exact hsegZ _ _ (by simpa [stripLevel, cart2] using hsd b) (by simpa [stripLevel, cart2] using hsd b) _ h
  · exact hsegZ _ _ (by simpa [stripLevel, cart2] using hsd (!b)) (by simpa [stripLevel, cart2] using hsd b) _ h
  · exact hsegZ _ _ (by simpa [stripLevel, cart2] using hsd (!b)) (by simp only [stripLevel, cart2]; norm_num) _ h

set_option maxHeartbeats 800000 in
private lemma shellNonAdj_stage1_affine_trace {n i₁ i₂ : ℕ} {σ : ℝ}
    (hs : Sign σ) (hgap : i₁ + 1 < i₂) (hi2 : i₂ ≤ n) :
    let aL : ℝ := 4 * (i₁ : ℝ) + 1
    let aR : ℝ := 4 * ((i₂ - 1 : ℕ) : ℝ) + 21 / 10
    let S := stage1 σ aL aR 1
    let sh := shellNonAdj n i₁ i₂
    AffineOn S sh ∧
    S.symm '' traceSet sh ∪
      (hseg (4 * (i₁ : ℝ) + 1) (4 * (i₁ : ℝ) + 5 / 2) true).trace ∪
      (hseg (4 * (i₁ : ℝ) + 1) (4 * (i₁ : ℝ) + 5 / 2) false).trace ∪
      (hseg aR (4 * (i₂ : ℝ)) true).trace ∪
      (hseg aR (4 * (i₂ : ℝ)) false).trace = traceSet (shell n) := by
  intro aL aR S sh
  have hAff_id : ∀ e : Wire, (∀ t ∈ J, S.symm (e.src t) = e.src t) →
      (∀ t ∈ J, S.symm (e.src t) = (pullWire S e).src t) ∧ S.symm '' e.trace = e.trace := by
    intro e hid
    constructor
    · intro t ht
      rw [hid t ht]
      change pt e.a.src e.b.src t = pt (S.symm e.a.src) (S.symm e.b.src) t
      rw [← e.zero_src, ← e.one_src, hid 0 j0, hid 1 j1, e.zero_src, e.one_src]
    · rw [Wire.trace_eq, image_image]
      ext x; simp only [mem_image]
      exact ⟨fun ⟨t, ht, h⟩ => ⟨t, ht, (hid t ht) ▸ h⟩, fun ⟨t, ht, h⟩ => ⟨t, ht, by rw [hid t ht, h]⟩⟩
  have hAff_flip : ∀ e : Wire, (∀ t ∈ J, S.symm (e.src t) = flipPt (e.src t)) →
      (∀ t ∈ J, S.symm (e.src t) = (pullWire S e).src t) ∧ S.symm '' e.trace = flipPt '' e.trace := by
    intro e hfl
    constructor
    · intro t ht
      rw [hfl t ht]
      change flipPt (pt e.a.src e.b.src t) = pt (S.symm e.a.src) (S.symm e.b.src) t
      rw [flipPt_affine, ← e.zero_src, ← e.one_src, hfl 0 j0, hfl 1 j1, e.zero_src, e.one_src]
    · rw [Wire.trace_eq, image_image, image_image]
      ext x; simp only [mem_image]
      exact ⟨fun ⟨t, ht, h⟩ => ⟨t, ht, (hfl t ht) ▸ h⟩, fun ⟨t, ht, h⟩ => ⟨t, ht, by rw [hfl t ht, h]⟩⟩
  have hflip_hseg : ∀ x1 x2 h, flipPt '' (hseg x1 x2 h).trace = (hseg x1 x2 (!h)).trace := by
    intro x1 x2 h
    rw [hseg, Wire.trace, flipPt_seg, hseg, Wire.trace]
    have hp : ∀ x, flipPt (cart x (bit h) 0) = cart x (bit (!h)) 0 := fun x => by
      unfold flipPt; cases h <;> simp [bit, cart0, cart1, cart2]
    simp only [straight, dot, hp]
  have hId_lid : ∀ h, ∀ t ∈ J, S.symm ((lid n h).src t) = (lid n h).src t := by
    intro h t _
    apply stage1_farY_symm
    · change (lid n h).dst t 1 = -1 ∨ (lid n h).dst t 1 = 2
      rw [lid_y]; cases h <;> simp [farY]
    · exact (row_flat (lid_mem n h)).2.2.1 t
  have hId_side : ∀ h c, ∀ t ∈ J, S.symm ((side n h c).src t) = (side n h c).src t := by
    intro h c t _
    cases c
    · apply stage1_outside_left_symm
      change (side n h false).dst t 0 ≤ aL
      rw [side_x]; simp only [farX, aL, Bool.false_eq_true, if_false]; positivity
    · apply stage1_outside_right_symm
      change aR + 3 / 2 ≤ (side n h true).dst t 0
      rw [side_x]
      have : ((i₂ - 1 : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show (i₂ - 1) + 1 ≤ n by omega)
      simp only [farX, lane, aR, if_true]; linarith
  have hFl_hseg : ∀ {x1 x2 : ℝ} (h1 : aL + 3 / 2 ≤ x1) (h2 : x2 ≤ aR) (h12 : x1 ≤ x2) (h : Bool),
      ∀ t ∈ J, S.symm ((hseg x1 x2 h).src t) = flipPt ((hseg x1 x2 h).src t) := by
    intro x1 x2 h1 h2 h12 h t ht
    have hm := mix_mem (l := x1) (r := x2) ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩ ht
    exact stage1_middle_symm hs
      (by change aL + 3 / 2 ≤ (hseg x1 x2 h).dst t 0; rw [hseg_x]; linarith [hm.1])
      (by change (hseg x1 x2 h).dst t 0 ≤ aR; rw [hseg_x]; linarith [hm.2])
      (by change (hseg x1 x2 h).dst t 1 ∈ J; rw [hseg_y]; cases h <;> simp [bit, J])
      (by change (hseg x1 x2 h).dst t 2 ∈ Icc (-1 : ℝ) 1; rw [hseg_z]; norm_num)
  have hBr : ∀ (j : Fin n) (hj1 : j.val ≠ i₁) (hj2 : j.val ≠ i₂ - 1) (h : Bool),
      (∀ t ∈ J, S.symm ((bridge j.val h).src t) = (pullWire S (bridge j.val h)).src t) ∧
      (S.symm '' (bridge j.val h).trace = if i₁ < j.val ∧ j.val < i₂ - 1 then (bridge j.val (!h)).trace else (bridge j.val h).trace) := by
    intro j hj1 hj2 h
    rcases lt_or_gt_of_ne hj1 with hlt | hgt
    · have hid : ∀ t ∈ J, S.symm ((bridge j.val h).src t) = (bridge j.val h).src t := fun t ht => by
        apply stage1_outside_left_symm
        change (bridge j.val h).dst t 0 ≤ aL; rw [bridge_x]
        have : (j.val : ℝ) + 1 ≤ (i₁ : ℝ) := by exact_mod_cast hlt
        simp only [aL]; linarith [ht.2]
      refine ⟨(hAff_id _ hid).1, ?_⟩
      rw [if_neg (by omega), (hAff_id _ hid).2]
    · rcases lt_or_gt_of_ne hj2 with hmid | hgt2
      · have hfl : ∀ t ∈ J, S.symm ((bridge j.val h).src t) = flipPt ((bridge j.val h).src t) := by
          rw [bridge_eq_hseg]
          have h1 : (i₁ : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hgt
          have h2 : (j.val : ℝ) + 1 ≤ ((i₂ - 1 : ℕ) : ℝ) := by exact_mod_cast hmid
          exact hFl_hseg (by simp only [aL]; linarith) (by simp only [aR]; linarith) (by linarith) h
        refine ⟨(hAff_flip _ hfl).1, ?_⟩
        rw [if_pos ⟨hgt, hmid⟩, (hAff_flip _ hfl).2, bridge_eq_hseg, bridge_eq_hseg, hflip_hseg]
      · have hid : ∀ t ∈ J, S.symm ((bridge j.val h).src t) = (bridge j.val h).src t := fun t ht => by
          apply stage1_outside_right_symm
          change aR + 3 / 2 ≤ (bridge j.val h).dst t 0; rw [bridge_x]
          have : ((i₂ - 1 : ℕ) : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hgt2
          simp only [aR]; linarith [ht.1]
        refine ⟨(hAff_id _ hid).1, ?_⟩
        rw [if_neg (by omega), (hAff_id _ hid).2]
  have hShortL_fl : ∀ h, ∀ t ∈ J, S.symm ((brShortL i₁ h).src t) = flipPt ((brShortL i₁ h).src t) := fun h => by
    have : ((i₁ + 1 : ℕ) : ℝ) ≤ ((i₂ - 1 : ℕ) : ℝ) := by exact_mod_cast (show i₁ + 1 ≤ i₂ - 1 by omega)
    exact hFl_hseg (by simp only [aL]; linarith) (by simp only [aR]; linarith) (by push_cast; linarith) h
  have hShortR_fl : ∀ h, ∀ t ∈ J, S.symm ((brShortR i₂ h).src t) = flipPt ((brShortR i₂ h).src t) := fun h => by
    have : (i₁ : ℝ) + 1 ≤ ((i₂ - 1 : ℕ) : ℝ) := by exact_mod_cast (show i₁ + 1 ≤ i₂ - 1 by omega)
    exact hFl_hseg (by simp only [aL]; linarith) (by simp only [aR]; linarith) (by linarith) h
  constructor
  · have hrowAff : ∀ h, AffineOn S (rowNonAdj n i₁ i₂ h) := by
      intro h e he
      rcases he with hbr | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨⟨j, hj1, hj2⟩, rfl⟩ := mem_iUnion.mp hbr; exact (hBr j hj1 hj2 h).1
      · exact (hAff_flip _ (hShortL_fl h)).1
      · exact (hAff_flip _ (hShortR_fl h)).1
      · exact (hAff_id _ (hId_lid h)).1
      · exact (hAff_id _ (hId_side h false)).1
      · exact (hAff_id _ (hId_side h true)).1
    rintro e (he | he); exact hrowAff true e he; exact hrowAff false e he
  · have hhi1 : 4 * (i₁ : ℝ) + 1 ≤ 4 * (i₁ : ℝ) + 5 / 2 := by linarith
    have hhi2 : 4 * (i₁ : ℝ) + 5 / 2 ≤ 4 * ((i₁ + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hbrL_comb : ∀ h, (hseg (4 * (i₁ : ℝ) + 1) (4 * (i₁ : ℝ) + 5 / 2) h).trace ∪
        (brShortL i₁ h).trace = (bridge i₁ h).trace := fun h => by
      rw [brShortL, hseg_split hhi1 hhi2, bridge_eq_hseg]; congr 1; push_cast; ring
    have hbrR_comb : ∀ h, (brShortR i₂ h).trace ∪ (hseg aR (4 * (i₂ : ℝ)) h).trace =
        (bridge (i₂ - 1) h).trace := fun h => by
      have h1 : 4 * ((i₂ - 1 : ℕ) : ℝ) + 1 ≤ aR := by simp only [aR]; linarith
      have h2 : aR ≤ 4 * (i₂ : ℝ) := by
        have : (i₂ : ℝ) = ((i₂ - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show i₂ = (i₂ - 1) + 1 by omega)
        simp only [aR]; linarith
      rw [brShortR, hseg_split h1 h2, bridge_eq_hseg]
      have : 4 * (i₂ : ℝ) = 4 * ((i₂ - 1 : ℕ) : ℝ) + 4 := by
        have : (i₂ : ℝ) = ((i₂ - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show i₂ = (i₂ - 1) + 1 by omega)
        linarith
      rw [this]
    ext x
    simp only [mem_union, mem_image, traceSet, mem_iUnion, exists_prop, sh, shellNonAdj, shell]
    have hmem_rowS : ∀ (h : Bool),
        (∃ e, e ∈ rowNonAdj n i₁ i₂ h ∧ x ∈ S.symm '' e.trace) ↔
        (∃ j : Fin n, j.val ≠ i₁ ∧ j.val ≠ i₂ - 1 ∧
          x ∈ (if i₁ < j.val ∧ j.val < i₂ - 1 then (bridge j.val (!h)).trace else (bridge j.val h).trace)) ∨
        x ∈ (brShortL i₁ (!h)).trace ∨ x ∈ (brShortR i₂ (!h)).trace ∨
        x ∈ (lid n h).trace ∨ x ∈ (side n h false).trace ∨ x ∈ (side n h true).trace := by
      intro h
      constructor
      · rintro ⟨e, he, hx⟩
        simp only [rowNonAdj, mem_union, mem_iUnion, mem_insert_iff, mem_singleton_iff] at he
        rcases he with ⟨⟨j, hj1, hj2⟩, rfl⟩ | rfl | rfl | rfl | rfl | rfl
        · rw [(hBr j hj1 hj2 h).2] at hx; exact Or.inl ⟨j, hj1, hj2, hx⟩
        · rw [(hAff_flip _ (hShortL_fl h)).2, brShortL, hflip_hseg] at hx; exact Or.inr (Or.inl hx)
        · rw [(hAff_flip _ (hShortR_fl h)).2, brShortR, hflip_hseg] at hx; exact Or.inr (Or.inr (Or.inl hx))
        · rw [(hAff_id _ (hId_lid h)).2] at hx; exact Or.inr (Or.inr (Or.inr (Or.inl hx)))
        · rw [(hAff_id _ (hId_side h false)).2] at hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx))))
        · rw [(hAff_id _ (hId_side h true)).2] at hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx))))
      · rintro (⟨j, hj1, hj2, hx⟩ | hx | hx | hx | hx | hx)
        · exact ⟨bridge j.val h, Or.inl (mem_iUnion.mpr ⟨⟨j, hj1, hj2⟩, rfl⟩), by rw [(hBr j hj1 hj2 h).2]; exact hx⟩
        · exact ⟨brShortL i₁ h, Or.inr (Or.inl rfl), by rw [(hAff_flip _ (hShortL_fl h)).2, brShortL, hflip_hseg]; exact hx⟩
        · exact ⟨brShortR i₂ h, Or.inr (Or.inr (Or.inl rfl)), by rw [(hAff_flip _ (hShortR_fl h)).2, brShortR, hflip_hseg]; exact hx⟩
        · exact ⟨lid n h, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by rw [(hAff_id _ (hId_lid h)).2]; exact hx⟩
        · exact ⟨side n h false, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by rw [(hAff_id _ (hId_side h false)).2]; exact hx⟩
        · exact ⟨side n h true, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by rw [(hAff_id _ (hId_side h true)).2]; exact hx⟩
    have hLHS : (∃ y, (∃ e, (e ∈ rowNonAdj n i₁ i₂ true ∨ e ∈ rowNonAdj n i₁ i₂ false) ∧ y ∈ e.trace) ∧ S.symm y = x) ↔
        (∃ e, e ∈ rowNonAdj n i₁ i₂ true ∧ x ∈ S.symm '' e.trace) ∨
        (∃ e, e ∈ rowNonAdj n i₁ i₂ false ∧ x ∈ S.symm '' e.trace) := by
      constructor
      · rintro ⟨y, ⟨e, he | he, hy⟩, rfl⟩
        · left; exact ⟨e, he, y, hy, rfl⟩
        · right; exact ⟨e, he, y, hy, rfl⟩
      · rintro (⟨e, he, y, hy, rfl⟩ | ⟨e, he, y, hy, rfl⟩)
        · exact ⟨y, ⟨e, Or.inl he, hy⟩, rfl⟩
        · exact ⟨y, ⟨e, Or.inr he, hy⟩, rfl⟩
    rw [hLHS, hmem_rowS true, hmem_rowS false]
    simp only [Bool.not_true, Bool.not_false, row, mem_union, mem_iUnion, mem_insert_iff, mem_singleton_iff]
    have hRHS : (∃ e, (((∃ j : Fin n, e = bridge j.val true) ∨ e = lid n true ∨ e = side n true false ∨ e = side n true true) ∨
        ((∃ j : Fin n, e = bridge j.val false) ∨ e = lid n false ∨ e = side n false false ∨ e = side n false true)) ∧ x ∈ e.trace) ↔
        (∃ j : Fin n, x ∈ (bridge j.val true).trace ∨ x ∈ (bridge j.val false).trace) ∨
        x ∈ (lid n true).trace ∨ x ∈ (side n true false).trace ∨ x ∈ (side n true true).trace ∨
        x ∈ (lid n false).trace ∨ x ∈ (side n false false).trace ∨ x ∈ (side n false true).trace := by
      constructor
      · rintro ⟨e, (⟨j, rfl⟩ | rfl | rfl | rfl) | (⟨j, rfl⟩ | rfl | rfl | rfl), hx⟩
        · exact Or.inl ⟨j, Or.inl hx⟩
        · exact Or.inr (Or.inl hx)
        · exact Or.inr (Or.inr (Or.inl hx))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hx)))
        · exact Or.inl ⟨j, Or.inr hx⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx)))))
      · rintro (⟨j, hx | hx⟩ | hx | hx | hx | hx | hx | hx)
        · exact ⟨bridge j.val true, Or.inl (Or.inl ⟨j, rfl⟩), hx⟩
        · exact ⟨bridge j.val false, Or.inr (Or.inl ⟨j, rfl⟩), hx⟩
        · exact ⟨lid n true, Or.inl (Or.inr (Or.inl rfl)), hx⟩
        · exact ⟨side n true false, Or.inl (Or.inr (Or.inr (Or.inl rfl))), hx⟩
        · exact ⟨side n true true, Or.inl (Or.inr (Or.inr (Or.inr rfl))), hx⟩
        · exact ⟨lid n false, Or.inr (Or.inr (Or.inl rfl)), hx⟩
        · exact ⟨side n false false, Or.inr (Or.inr (Or.inr (Or.inl rfl))), hx⟩
        · exact ⟨side n false true, Or.inr (Or.inr (Or.inr (Or.inr rfl))), hx⟩
    rw [hRHS]
    have hL1 : ∀ h, x ∈ (bridge i₁ h).trace ↔
        x ∈ (hseg (4 * (i₁ : ℝ) + 1) (4 * (i₁ : ℝ) + 5 / 2) h).trace ∨ x ∈ (brShortL i₁ h).trace :=
      fun h => by rw [← hbrL_comb h]; rfl
    have hR1 : ∀ h, x ∈ (bridge (i₂ - 1) h).trace ↔
        x ∈ (brShortR i₂ h).trace ∨ x ∈ (hseg aR (4 * (i₂ : ℝ)) h).trace :=
      fun h => by rw [← hbrR_comb h]; rfl
    constructor
    · rintro ((((((⟨j, _, _, hx⟩ | hx | hx | hx | hx | hx) | (⟨j, _, _, hx⟩ | hx | hx | hx | hx | hx)) | hx) | hx) | hx) | hx)
      · left; refine ⟨j, ?_⟩; split_ifs at hx
        · exact Or.inr hx
        · exact Or.inl hx
      · left; exact ⟨⟨i₁, by omega⟩, Or.inr ((hL1 false).mpr (Or.inr hx))⟩
      · left; exact ⟨⟨i₂ - 1, by omega⟩, Or.inr ((hR1 false).mpr (Or.inl hx))⟩
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr (Or.inl hx))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hx)))
      · left; refine ⟨j, ?_⟩; split_ifs at hx
        · exact Or.inl hx
        · exact Or.inr hx
      · left; exact ⟨⟨i₁, by omega⟩, Or.inl ((hL1 true).mpr (Or.inr hx))⟩
      · left; exact ⟨⟨i₂ - 1, by omega⟩, Or.inl ((hR1 true).mpr (Or.inl hx))⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx)))))
      · left; exact ⟨⟨i₁, by omega⟩, Or.inl ((hL1 true).mpr (Or.inl hx))⟩
      · left; exact ⟨⟨i₁, by omega⟩, Or.inr ((hL1 false).mpr (Or.inl hx))⟩
      · left; exact ⟨⟨i₂ - 1, by omega⟩, Or.inl ((hR1 true).mpr (Or.inr hx))⟩
      · left; exact ⟨⟨i₂ - 1, by omega⟩, Or.inr ((hR1 false).mpr (Or.inr hx))⟩
    · rintro (⟨j, hx | hx⟩ | hx | hx | hx | hx | hx | hx)
      · by_cases hj1 : j.val = i₁
        · rw [hj1, hL1 true] at hx
          rcases hx with hx | hx
          · exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl hx))))))
        · by_cases hj2 : j.val = i₂ - 1
          · rw [hj2, hR1 true] at hx
            rcases hx with hx | hx
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hx)))))))
            · exact Or.inl (Or.inr hx)
          · by_cases hmid : i₁ < j.val ∧ j.val < i₂ - 1
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl ⟨j, hj1, hj2, by rw [if_pos hmid]; exact hx⟩)))))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨j, hj1, hj2, by rw [if_neg hmid]; exact hx⟩)))))
      · by_cases hj1 : j.val = i₁
        · rw [hj1, hL1 false] at hx
          rcases hx with hx | hx
          · exact Or.inl (Or.inl (Or.inr hx))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl hx))))))
        · by_cases hj2 : j.val = i₂ - 1
          · rw [hj2, hR1 false] at hx
            rcases hx with hx | hx
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl hx)))))))
            · exact Or.inr hx
          · by_cases hmid : i₁ < j.val ∧ j.val < i₂ - 1
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨j, hj1, hj2, by rw [if_pos hmid]; exact hx⟩)))))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl ⟨j, hj1, hj2, by rw [if_neg hmid]; exact hx⟩)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hx))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx)))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx)))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx)))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx)))))))))

set_option maxHeartbeats 800000 in
lemma bound_nonadj {n : ℕ} {P : PolygonalLink n} {L : List Strip} {rev : Bool} {i₁ i₂ : ℕ}
    {G0 : unitInterval → (Space ≃ₜ Space)}
    (mv0 : Moves G0)
    (haff0 : ∀ a b t, (G0 1).symm (pt a b t) = pt ((G0 1).symm a) ((G0 1).symm b) t)
    (emb : P.embedded) (cover : G0 1 '' P.carrier = pretzelCarrier L)
    (hL : Suitable (handed rev) L)
    (horient : ∀ j : Fin L.length, OrientsUnder (G0 1) P j.val (L.get j))
    (hgap : i₁ + 1 < i₂) (hi2 : i₂ < L.length)
    (h1 : L.get ⟨i₁, by omega⟩ = (true, signed rev 1))
    (h2 : L.get ⟨i₂, hi2⟩ = (false, signed rev 2)) :
    braidIndex P ≤ 1 + ∑ j : Fin L.length with j.val ≠ i₁ ∧ j.val ≠ i₂, price (L.get j) := by
  let σ := handed rev
  have hs : Sign σ := by cases rev <;> simp [Sign, σ, handed]
  have hσ : σ ≠ 0 := sign_ne hs
  let aL : ℝ := 4 * (i₁ : ℝ) + 1
  let aR : ℝ := 4 * ((i₂ - 1 : ℕ) : ℝ) + 21 / 10
  let S := stage1 σ aL aR 1
  let H := (G0 1).trans S
  let g1 := gStretch (4 * (i₁ : ℝ)) σ hσ
  let g2 := gStretch (4 * ((i₂ - 1 : ℕ) : ℝ)) σ hσ
  let G1 : Set Wire := g1.pack (wireSet g1Int)
  let G2 : Set Wire := g2.pack (wireSet g2Int)
  let cols : Set Wire := ⋃ j : {k : Fin L.length // k.val ≠ i₁ ∧ k.val ≠ i₂},
    column j.val.val (L.get j.val)
  let sh : Set Wire := shellNonAdj (L.length - 1) i₁ i₂
  let E : Set Wire := G1 ∪ G2 ∪ cols ∪ sh
  have hG1_box : ∀ e ∈ G1, WireBox (4 * (i₁ : ℝ)) (4 * (i₁ : ℝ) + 5 / 2) e ∧ Z0Flat e := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have hb := gStretch_box (x0 := 4 * (i₁ : ℝ)) hσ (checkBoundOne_sound (List.all_eq_true.mp g1_bounds w hw))
    have hz := gStretch_z0flat (x0 := 4 * (i₁ : ℝ)) hσ (fun s hst hz0 => checkZ0Flat_sound (List.all_eq_true.mp g1_z0flat w hw) hst hz0)
    have hlo : 4 * (i₁ : ℝ) + sc 0 = 4 * (i₁ : ℝ) := by norm_num [sc]
    have hhi : 4 * (i₁ : ℝ) + sc 150 = 4 * (i₁ : ℝ) + 5 / 2 := by norm_num [sc]
    rw [hlo, hhi] at hb; exact ⟨hb, hz⟩
  have hG2_box : ∀ e ∈ G2, WireBox aR (4 * ((i₂ - 1 : ℕ) : ℝ) + 5) e ∧ Z0Flat e := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have hb := gStretch_box (x0 := 4 * ((i₂ - 1 : ℕ) : ℝ)) hσ (checkBoundOne_sound (List.all_eq_true.mp g2_bounds w hw))
    have hz := gStretch_z0flat (x0 := 4 * ((i₂ - 1 : ℕ) : ℝ)) hσ (fun s hst hz0 => checkZ0Flat_sound (List.all_eq_true.mp g2_z0flat w hw) hst hz0)
    have hlo : 4 * ((i₂ - 1 : ℕ) : ℝ) + sc 126 = aR := by simp only [aR, sc]; norm_num
    have hhi : 4 * ((i₂ - 1 : ℕ) : ℝ) + sc 300 = 4 * ((i₂ - 1 : ℕ) : ℝ) + 5 := by norm_num [sc]
    rw [hlo, hhi] at hb; exact ⟨hb, hz⟩
  have hG1_G2 : ∀ e ∈ G1, ∀ f ∈ G2, Match e f ∧ yPair e f := fun e he f hf => by
    apply box_box_sep (hG1_box e he).1 (hG2_box f hf).1
    have : (i₁ : ℝ) + 1 ≤ ((i₂ - 1 : ℕ) : ℝ) := by exact_mod_cast (show i₁ + 1 ≤ i₂ - 1 by omega)
    simp only [aR]; linarith
  have hG1_col : ∀ j : Fin L.length, j.val ≠ i₁ →
      ∀ e ∈ G1, ∀ f ∈ column j.val (L.get j), Match e f ∧ yPair e f := by
    intro j hj e he f hf
    apply box_col_sep (hG1_box e he).1 (hL j) hf
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · left; have : (j.val : ℝ) + 1 ≤ (i₁ : ℝ) := by exact_mod_cast hlt
      linarith
    · right; have : (i₁ : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hgt
      linarith
  have hG2_col : ∀ j : Fin L.length, j.val ≠ i₂ →
      ∀ e ∈ G2, ∀ f ∈ column j.val (L.get j), Match e f ∧ yPair e f := by
    intro j hj e he f hf
    apply box_col_sep (hG2_box e he).1 (hL j) hf
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · left; have : (j.val : ℝ) ≤ ((i₂ - 1 : ℕ) : ℝ) := by exact_mod_cast (show j.val ≤ i₂ - 1 by omega)
      simp only [aR]; linarith
    · right; have : ((i₂ - 1 : ℕ) : ℝ) + 2 ≤ (j.val : ℝ) := by exact_mod_cast (show (i₂ - 1) + 2 ≤ j.val by omega)
      linarith
  have hG1_sh : ∀ e ∈ G1, ∀ f ∈ sh, Match e f ∧ yPair e f := fun e he f hf =>
    box_flat_sep (hG1_box e he).1 (hG1_box e he).2 (shellNonAdj_flatAway_G1 hgap (by omega) hf)
  have hG2_sh : ∀ e ∈ G2, ∀ f ∈ sh, Match e f ∧ yPair e f := fun e he f hf =>
    box_flat_sep (hG2_box e he).1 (hG2_box e he).2 (shellNonAdj_flatAway_G2 hgap (by omega) hf)
  have hG1_piece : Piece G1 := g1.piece (wireSet_piece g1_self g1_pair g1_zpair g1_marked)
  have hG2_piece : Piece G2 := g2.piece (wireSet_piece g2_self g2_pair g2_zpair g2_marked)
  have hcols_piece : Piece cols := by
    dsimp only [cols]
    apply Piece.iUnion (fun j : {k : Fin L.length // k.val ≠ i₁ ∧ k.val ≠ i₂} => column_piece j.val.val (hL j.val))
    intro j k hjk e he f hf
    exact (columns_apart (hL j.val) (hL k.val) (fun heq => hjk (Subtype.ext (Fin.ext heq))) he hf).1
  have hsh_piece : Piece sh := shellNonAdj_piece hgap (by omega)
  have hE_piece : Piece E := by
    refine ((hG1_piece.union hG2_piece (fun e he f hf => (hG1_G2 e he f hf).1)).union hcols_piece ?_).union hsh_piece ?_
    · rintro e (he | he) f hf
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hf; exact (hG1_col j.val j.property.1 e he f hj).1
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hf; exact (hG2_col j.val j.property.2 e he f hj).1
    · rintro e ((he | he) | he) f hf
      · exact (hG1_sh e he f hf).1
      · exact (hG2_sh e he f hf).1
      · obtain ⟨j, hj⟩ := mem_iUnion.mp he; exact shellNonAdj_column (hL j.val) hj hf
  have hE_shear : Shearable σ E := by
    have h1s := gStretch_shearable (x0 := 4 * (i₁ : ℝ)) hs (wireSet_shearable g1_zpair g1_ypair g1_xok)
    have h2s := gStretch_shearable (x0 := 4 * ((i₂ - 1 : ℕ) : ℝ)) hs (wireSet_shearable g2_zpair g2_ypair g2_xok)
    refine ⟨fun e he f hf => (hE_piece.both e he f hf).2, ?_, ?_⟩
    · intro e he f hf
      rcases he with ((he | he) | he) | he <;> rcases hf with ((hf | hf) | hf) | hf
      · exact h1s.y e he f hf
      · exact (hG1_G2 e he f hf).2
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hf; exact (hG1_col j.val j.property.1 e he f hj).2
      · exact (hG1_sh e he f hf).2
      · intro s hst t htt hx hz; exact ((hG1_G2 f hf e he).2 t htt s hst hx.symm hz.symm).symm
      · exact h2s.y e he f hf
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hf; exact (hG2_col j.val j.property.2 e he f hj).2
      · exact (hG2_sh e he f hf).2
      · obtain ⟨j, hj⟩ := mem_iUnion.mp he
        intro s hst t htt hx hz; exact ((hG1_col j.val j.property.1 f hf e hj).2 t htt s hst hx.symm hz.symm).symm
      · obtain ⟨j, hj⟩ := mem_iUnion.mp he
        intro s hst t htt hx hz; exact ((hG2_col j.val j.property.2 f hf e hj).2 t htt s hst hx.symm hz.symm).symm
      · obtain ⟨j, hj⟩ := mem_iUnion.mp he
        obtain ⟨k, hk⟩ := mem_iUnion.mp hf
        by_cases hjk : j = k
        · subst hjk; exact (column_kin j.val.val hs (hL j.val) e hj).pair (column_kin j.val.val hs (hL j.val) f hk)
        · exact (columns_apart (hL j.val) (hL k.val) (fun heq => hjk (Subtype.ext (Fin.ext heq))) hj hk).2
      · obtain ⟨j, hj⟩ := mem_iUnion.mp he
        exact flat_y (column_kin j.val.val hs (hL j.val) e hj) (shellNonAdj_flat hf)
      · intro s hst t htt hx hz; exact ((hG1_sh f hf e he).2 t htt s hst hx.symm hz.symm).symm
      · intro s hst t htt hx hz; exact ((hG2_sh f hf e he).2 t htt s hst hx.symm hz.symm).symm
      · obtain ⟨k, hk⟩ := mem_iUnion.mp hf
        intro s hst t htt hx hz
        exact (flat_y (column_kin k.val.val hs (hL k.val) f hk) (shellNonAdj_flat he) t htt s hst hx.symm hz.symm).symm
      · exact flat_y ((shellNonAdj_flat he).still.kin hs 0) (shellNonAdj_flat hf)
    · rintro e (((he | he) | he) | he)
      · exact h1s.x e he
      · exact h2s.x e he
      · obtain ⟨j, hj⟩ := mem_iUnion.mp he; exact (column_kin j.val.val hs (hL j.val) e hj).1
      · exact ((shellNonAdj_flat he).still.kin hs 0).1
  -- AffineOn S E and S.symm '' traceSet E = pretzelCarrier L!
  obtain ⟨hAffG1, hTrG1⟩ := g1_stage1_affine_trace hgap rev
  obtain ⟨hAffG2, hTrG2⟩ := g2_stage1_affine_trace hgap rev
  have hAff_id : ∀ e : Wire, (∀ t ∈ J, S.symm (e.src t) = e.src t) →
      (∀ t ∈ J, S.symm (e.src t) = (pullWire S e).src t) ∧ S.symm '' e.trace = e.trace := by
    intro e hid
    refine ⟨fun t ht => by
      rw [hid t ht]; change pt e.a.src e.b.src t = pt (S.symm e.a.src) (S.symm e.b.src) t
      rw [← e.zero_src, ← e.one_src, hid 0 j0, hid 1 j1, e.zero_src, e.one_src], ?_⟩
    rw [Wire.trace_eq, image_image]; ext x; simp only [mem_image]
    exact ⟨fun ⟨t, ht, h⟩ => ⟨t, ht, hid t ht ▸ h⟩, fun ⟨t, ht, h⟩ => ⟨t, ht, by rw [hid t ht, h]⟩⟩
  have hAff_flip : ∀ e : Wire, (∀ t ∈ J, S.symm (e.src t) = flipPt (e.src t)) →
      (∀ t ∈ J, S.symm (e.src t) = (pullWire S e).src t) ∧ S.symm '' e.trace = flipPt '' e.trace := by
    intro e hfl
    refine ⟨fun t ht => by
      rw [hfl t ht]; change flipPt (pt e.a.src e.b.src t) = pt (S.symm e.a.src) (S.symm e.b.src) t
      rw [← e.zero_src, ← e.one_src, hfl 0 j0, hfl 1 j1, e.zero_src, e.one_src, flipPt_affine], ?_⟩
    rw [Wire.trace_eq, image_image, image_image]
    ext x; simp only [mem_image]
    exact ⟨fun ⟨t, ht, h⟩ => ⟨t, ht, hfl t ht ▸ h⟩, fun ⟨t, ht, h⟩ => ⟨t, ht, by rw [hfl t ht, h]⟩⟩
  have hCol_symm : ∀ (j : Fin L.length), j.val ≠ i₁ → j.val ≠ i₂ →
      AffineOn S (column j.val (L.get j)) ∧
      S.symm '' traceSet (column j.val (L.get j)) = stripCarrier j.val (L.get j) := by
    intro j hj1 hj2
    rcases lt_or_gt_of_ne hj1 with hlt | hgt
    · have hId : ∀ e ∈ column j.val (L.get j), ∀ t ∈ J, S.symm (e.src t) = e.src t := by
        intro e he t ht
        apply stage1_outside_left_symm
        have hloc : e.src t ∈ localX j.val := localX_strip j.val (L.get j)
          (column_trace j.val (hL j) ▸ traceSet_iff.mpr ⟨e, he, t, ht, rfl⟩)
        have : (j.val : ℝ) + 1 ≤ (i₁ : ℝ) := by exact_mod_cast hlt
        simp only [aL]; linarith [hloc.2]
      refine ⟨fun e he => (hAff_id e (hId e he)).1, ?_⟩
      rw [traceSet, image_iUnion₂]
      have : (⋃ e ∈ column j.val (L.get j), S.symm '' e.trace) = traceSet (column j.val (L.get j)) :=
        iUnion₂_congr fun e he => (hAff_id e (hId e he)).2
      rw [this, column_trace j.val (hL j)]
    · rcases lt_or_gt_of_ne hj2 with hmid | hgt2
      · have hFl : ∀ e ∈ column j.val (L.get j), ∀ t ∈ J, S.symm (e.src t) = flipPt (e.src t) := by
          intro e he t ht
          have hmem : e.src t ∈ stripCarrier j.val (L.get j) :=
            column_trace j.val (hL j) ▸ traceSet_iff.mpr ⟨e, he, t, ht, rfl⟩
          have hloc := localX_strip j.val (L.get j) hmem
          have h1 : (i₁ : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hgt
          have h2 : (j.val : ℝ) ≤ ((i₂ - 1 : ℕ) : ℝ) := by exact_mod_cast (show j.val ≤ i₂ - 1 by omega)
          exact stage1_middle_symm hs (by simp only [aL]; linarith [hloc.1])
            (by simp only [aR]; linarith [hloc.2]) (column_loc (hL j) he ht).1.2.1 (stripCarrier_z hmem)
        refine ⟨fun e he => (hAff_flip e (hFl e he)).1, ?_⟩
        rw [traceSet, image_iUnion₂]
        have : (⋃ e ∈ column j.val (L.get j), S.symm '' e.trace) = flipPt '' traceSet (column j.val (L.get j)) := by
          rw [traceSet, image_iUnion₂]; exact iUnion₂_congr fun e he => (hAff_flip e (hFl e he)).2
        rw [this, column_trace j.val (hL j), flipPt_stripCarrier]
      · have hId : ∀ e ∈ column j.val (L.get j), ∀ t ∈ J, S.symm (e.src t) = e.src t := by
          intro e he t ht
          apply stage1_outside_right_symm
          have hloc : e.src t ∈ localX j.val := localX_strip j.val (L.get j)
            (column_trace j.val (hL j) ▸ traceSet_iff.mpr ⟨e, he, t, ht, rfl⟩)
          have : ((i₂ - 1 : ℕ) : ℝ) + 2 ≤ (j.val : ℝ) := by exact_mod_cast (show (i₂ - 1) + 2 ≤ j.val by omega)
          simp only [aR]; linarith [hloc.1]
        refine ⟨fun e he => (hAff_id e (hId e he)).1, ?_⟩
        rw [traceSet, image_iUnion₂]
        have : (⋃ e ∈ column j.val (L.get j), S.symm '' e.trace) = traceSet (column j.val (L.get j)) :=
          iUnion₂_congr fun e he => (hAff_id e (hId e he)).2
        rw [this, column_trace j.val (hL j)]
  have hSh_aff_tr := shellNonAdj_stage1_affine_trace (n := L.length - 1) hs hgap (by omega)
  dsimp only at hSh_aff_tr
  have hAffS : AffineOn S E := by
    rintro e (((he | he) | he) | he)
    · exact hAffG1 e he
    · exact hAffG2 e he
    · obtain ⟨j, hj⟩ := mem_iUnion.mp he; exact (hCol_symm j.val j.property.1 j.property.2).1 e hj
    · exact hSh_aff_tr.1 e he
  have hAffH : AffineOn H E := fun e he t ht => by
    change (G0 1).symm (S.symm (e.src t)) = pt ((G0 1).symm (S.symm e.a.src)) ((G0 1).symm (S.symm e.b.src)) t
    rw [hAffS e he t ht, ← haff0]; rfl
  have hE_traceS : S.symm '' traceSet E = pretzelCarrier L := by
    dsimp only [E]
    rw [← whole_trace hL, whole, trace_union, trace_union, trace_union, trace_union,
        image_union, image_union, image_union, hTrG1, hTrG2, ← h1, ← h2]
    have hcols_tr : S.symm '' traceSet cols ∪ stripCarrier i₁ (L.get ⟨i₁, by omega⟩) ∪
        stripCarrier i₂ (L.get ⟨i₂, hi2⟩) = traceSet (columns L) := by
      dsimp only [cols]
      rw [trace_columns hL, trace_iUnion, image_iUnion]
      ext x; simp only [mem_union, mem_iUnion]
      constructor
      · rintro ((⟨j, hj⟩ | hx) | hx)
        · rw [(hCol_symm j.val j.property.1 j.property.2).2] at hj; exact ⟨j.val, hj⟩
        · exact ⟨⟨i₁, by omega⟩, hx⟩
        · exact ⟨⟨i₂, hi2⟩, hx⟩
      · rintro ⟨j, hj⟩
        by_cases hj1 : j.val = i₁
        · left; right; have heq : j = ⟨i₁, by omega⟩ := Fin.ext hj1; rw [heq] at hj; exact hj
        · by_cases hj2 : j.val = i₂
          · right; have heq : j = ⟨i₂, hi2⟩ := Fin.ext hj2; rw [heq] at hj; exact hj
          · left; left; refine ⟨⟨j, hj1, hj2⟩, ?_⟩
            rwa [(hCol_symm j hj1 hj2).2]
    have hrearr8 : ∀ a b1 b2 c d1 d2 e f : Set Space,
        ((a ∪ b1 ∪ b2) ∪ (c ∪ d1 ∪ d2) ∪ e) ∪ f = (e ∪ a ∪ c) ∪ (f ∪ b1 ∪ b2 ∪ d1 ∪ d2) := by
      intro _ _ _ _ _ _ _ _; ac_rfl
    rw [hrearr8, hcols_tr, hSh_aff_tr.2]
  -- Motion + estimate!
  obtain ⟨G2m, mv2, lift2⟩ := make_motion hE_piece.fin hE_shear
  have hcoverP : P.carrier = traceSet (pullSet H E) := by
    rw [pullSet_trace hAffH, show (H.symm : Space → Space) = (G0 1).symm ∘ S.symm from rfl,
        image_comp, hE_traceS, ← cover]
    exact ((G0 1).toEquiv.symm_image_image P.carrier).symm
  apply estimate emb hcoverP (pullSet_drawing hE_piece.draw)
    (moves_trans (moves_trans mv0 (stage1_moves σ aL aR)) mv2)
    (pullSet_lifts hAffH lift2)
  intro C _ A flow hall
  have htr0 := flow.traffic emb hcoverP (pullSet_drawing hE_piece.draw) (pullSet_lifts hAffH lift2)
  have ht : Traffic (pushInk H A) E := pullSet_traffic htr0
  let A' := pushInk H A
  have hall' : A'.seen E = univ := by rw [← pullSet_seen]; exact hall
  -- Profiles of columns j ∉ {i₁, i₂}
  have hcol_prof : ∀ j : Fin L.length, j.val ≠ i₁ → j.val ≠ i₂ →
      Profile (A'.seen (column j.val (L.get j))) (edgeColors A' j.val true)
        (edgeColors A' j.val false) (L.get j).1 (charge (L.get j)) := by
    intro j hj1 hj2
    have hsub : column j.val (L.get j) ⊆ E := fun _ hw =>
      Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j, hj1, hj2⟩, hw⟩))
    rcases lt_or_gt_of_ne hj1 with hlt | hgt
    · apply column_profile_under (H0 := G0 1) (H := H) (hL j) (horient j) _
        (flow.sub (image_mono hsub)) (ht.sub hsub)
      intro b
      have hL1 : ∀ l d, S.symm (stripLevel j.val (L.get j) l b d) = stripLevel j.val (L.get j) l b d := fun l d => by
        apply stage1_outside_left_symm
        have : (j.val : ℝ) + 1 ≤ (i₁ : ℝ) := by exact_mod_cast hlt
        simp only [stripLevel, cart0, aL]; linarith [(lane_range j.val b).2]
      exact ⟨congrArg (G0 1).symm (hL1 0 0), congrArg (G0 1).symm (hL1 1 _)⟩
    · rcases lt_or_gt_of_ne hj2 with hmid | hgt2
      · apply column_flipped_profile_under hs (hL j) (horient j) _ _
          (flow.sub (image_mono hsub)) (ht.sub hsub)
        · have : (i₁ : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hgt
          simp only [aL]; linarith
        · have : (j.val : ℝ) ≤ ((i₂ - 1 : ℕ) : ℝ) := by exact_mod_cast (show j.val ≤ i₂ - 1 by omega)
          simp only [aR]; linarith
      · apply column_profile_under (H0 := G0 1) (H := H) (hL j) (horient j) _
          (flow.sub (image_mono hsub)) (ht.sub hsub)
        intro b
        have hR1 : ∀ l d, S.symm (stripLevel j.val (L.get j) l b d) = stripLevel j.val (L.get j) l b d := fun l d => by
          apply stage1_outside_right_symm
          have : ((i₂ - 1 : ℕ) : ℝ) + 2 ≤ (j.val : ℝ) := by exact_mod_cast (show (i₂ - 1) + 2 ≤ j.val by omega)
          simp only [stripLevel, cart0, aR]; linarith [(lane_range j.val b).1]
        exact ⟨congrArg (G0 1).symm (hR1 0 0), congrArg (G0 1).symm (hR1 1 _)⟩
  -- Profiles of G1 and G2!
  have hG1_sub : G1 ⊆ E := fun _ hw => Or.inl (Or.inl (Or.inl hw))
  have hG2_sub : G2 ⊆ E := fun _ hw => Or.inl (Or.inl (Or.inr hw))
  have hG1_prof := g1_profile_local (g1.traffic (ht.sub hG1_sub))
  have hG2_dir : (g2.pull A').dir (g2B1I[10].toWire) = (g2.pull A').dir (g2B2I[0].toWire) := by
    have hIdR_pt : ∀ p : Space, aR + 3 / 2 ≤ p 0 → H.symm p = (G0 1).symm p := fun p hp =>
      congrArg (G0 1).symm (stage1_outside_right_symm hp)
    have hi2_cast : 4 * ((i₂ - 1 : ℕ) : ℝ) + 4 = 4 * (i₂ : ℝ) := by
      have : (i₂ : ℝ) = ((i₂ - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show i₂ = (i₂ - 1) + 1 by omega)
      linarith
    apply antiparallel_dir_eq (H0 := G0 1) (H := H) (j := i₂) (rev := rev)
      (by rw [← h2]; exact horient ⟨i₂, hi2⟩)
      (hG2_sub (g2.mem ⟨g2B1I[10], by decide, rfl⟩))
      (hG2_sub (g2.mem ⟨g2B2I[0], by decide, rfl⟩)) _ _ _ _ flow
    · have ha := gStretch_iw_a_of hσ (x0 := 4 * ((i₂ - 1 : ℕ) : ℝ)) (w := g2B1I[10]) (ax := 240) (ay := 48) (az := 60) rfl rfl rfl
      change H.symm ((gStretch (4 * ((i₂ - 1 : ℕ) : ℝ)) σ hσ).wire g2B1I[10].toWire).a.src = _
      rw [ha, hIdR_pt _ (by simp only [aR, sc, cart0]; norm_num; linarith)]
      congr 1
      cases rev <;>
      · simp only [stripLevel, stripHeight, lane, strandDepth, leftOver, signed, handed, σ, sc]
        norm_num; push_cast; apply cart_eq <;> linarith
    · have hb := gStretch_iw_b_of hσ (x0 := 4 * ((i₂ - 1 : ℕ) : ℝ)) (w := g2B1I[10]) (bx := 240) (by_ := 60) (bz := 0) rfl rfl rfl
      change H.symm ((gStretch (4 * ((i₂ - 1 : ℕ) : ℝ)) σ hσ).wire g2B1I[10].toWire).b.src = _
      rw [hb, hIdR_pt _ (by simp only [aR, sc, cart0]; norm_num; linarith)]
      congr 1
      cases rev <;>
      · simp only [stripLevel, stripHeight, lane, signed, handed, σ, sc]
        norm_num; push_cast; apply cart_eq <;> linarith
    · have ha := gStretch_iw_a_of hσ (x0 := 4 * ((i₂ - 1 : ℕ) : ℝ)) (w := g2B2I[0]) (ax := 300) (ay := 60) (az := 0) rfl rfl rfl
      change H.symm ((gStretch (4 * ((i₂ - 1 : ℕ) : ℝ)) σ hσ).wire g2B2I[0].toWire).a.src = _
      rw [ha, hIdR_pt _ (by simp only [aR, sc, cart0]; norm_num; linarith)]
      congr 1
      cases rev <;>
      · simp only [stripLevel, stripHeight, lane, signed, handed, σ, sc]
        norm_num; push_cast; apply cart_eq <;> linarith
    · have hb := gStretch_iw_b_of hσ (x0 := 4 * ((i₂ - 1 : ℕ) : ℝ)) (w := g2B2I[0]) (bx := 300) (by_ := 48) (bz := -60) rfl rfl rfl
      change H.symm ((gStretch (4 * ((i₂ - 1 : ℕ) : ℝ)) σ hσ).wire g2B2I[0].toWire).b.src = _
      rw [hb, hIdR_pt _ (by simp only [aR, sc, cart0]; norm_num; linarith)]
      congr 1
      cases rev <;>
      · simp only [stripLevel, stripHeight, lane, strandDepth, leftOver, signed, handed, σ, sc]
        norm_num; push_cast; apply cart_eq <;> linarith
  have hG2_prof := g2_profile_local (g2.traffic (ht.sub hG2_sub)) hG2_dir
  have hG1_ports : ∀ top : Bool,
      (g1.pull A').atN (dot 0 (bit top) 0) = edgeColors A' i₁ top false ∧
      (g1.pull A').atN (dot (5 / 2) (bit top) 0) = A'.atN (dot (4 * (i₁ : ℝ) + 5 / 2) (bit top) 0) := by
    intro top; constructor
    · change A'.atN (g1.node (dot 0 (bit top) 0)) = A'.atN (rim i₁ top false)
      congr 1; simp [g1, Stretch.node, gStretch_place, dot, rim, lane, cart0, cart1, cart2]
    · change A'.atN (g1.node (dot (5 / 2) (bit top) 0)) = _
      congr 1; simp [g1, Stretch.node, gStretch_place, dot, cart0, cart1, cart2]
  have hG2_ports : ∀ top : Bool,
      (g2.pull A').atN (dot (21 / 10) (bit top) 0) = A'.atN (dot aR (bit top) 0) ∧
      (g2.pull A').atN (dot 5 (bit top) 0) = edgeColors A' i₂ top true := by
    intro top; constructor
    · change A'.atN (g2.node (dot (21 / 10) (bit top) 0)) = _
      congr 1; simp [g2, Stretch.node, gStretch_place, dot, aR, cart0, cart1, cart2]
    · change A'.atN (g2.node (dot 5 (bit top) 0)) = A'.atN (rim i₂ top true)
      have : 4 * ((i₂ - 1 : ℕ) : ℝ) + 5 = 4 * (i₂ : ℝ) + 1 := by
        have : (i₂ : ℝ) = ((i₂ - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show i₂ = (i₂ - 1) + 1 by omega)
        linarith
      congr 1; simp only [g2, Stretch.node, gStretch_place, dot, rim, lane, if_true, cart0, cart1, cart2]
      congr 1 <;> (apply cart_eq <;> linarith)
  have hG1_p01 : (g1.pull A').atN (dot 0 1 0) = edgeColors A' i₁ true false := by
    simpa [bit] using (hG1_ports true).1
  have hG1_p00 : (g1.pull A').atN (dot 0 0 0) = edgeColors A' i₁ false false := by
    simpa [bit] using (hG1_ports false).1
  have hG1_pr1 : (g1.pull A').atN (dot (5 / 2) 1 0) = A'.atN (dot (4 * (i₁ : ℝ) + 5 / 2) 1 0) := by
    simpa [bit] using (hG1_ports true).2
  have hG1_pr0 : (g1.pull A').atN (dot (5 / 2) 0 0) = A'.atN (dot (4 * (i₁ : ℝ) + 5 / 2) 0 0) := by
    simpa [bit] using (hG1_ports false).2
  have hG2_pl1 : (g2.pull A').atN (dot (21 / 10) 1 0) = A'.atN (dot aR 1 0) := by
    simpa [bit] using (hG2_ports true).1
  have hG2_pl0 : (g2.pull A').atN (dot (21 / 10) 0 0) = A'.atN (dot aR 0 0) := by
    simpa [bit] using (hG2_ports false).1
  have hG2_p51 : (g2.pull A').atN (dot 5 1 0) = edgeColors A' i₂ true true := by
    simpa [bit] using (hG2_ports true).2
  have hG2_p50 : (g2.pull A').atN (dot 5 0 0) = edgeColors A' i₂ false true := by
    simpa [bit] using (hG2_ports false).2
  -- Shell traffic equalities!
  have hsh_tr : Traffic A' sh := ht.sub (fun _ hw => Or.inr hw)
  have hbr_eq : ∀ top (j : ℕ), j < L.length - 1 → j ≠ i₁ → j ≠ i₂ - 1 →
      edgeColors A' j top true = edgeColors A' (j + 1) top false := by
    intro top j hj h1' h2'
    have hm : bridge j top ∈ sh := by
      have : bridge j top ∈ rowNonAdj (L.length - 1) i₁ i₂ top :=
        Or.inl (mem_iUnion.mpr ⟨⟨⟨j, hj⟩, h1', h2'⟩, rfl⟩)
      cases top; exact Or.inr this; exact Or.inl this
    exact hsh_tr.plain hm rfl
  have hshortL_eq : ∀ top, A'.atN (dot (4 * (i₁ : ℝ) + 5 / 2) (bit top) 0) =
      edgeColors A' (i₁ + 1) top false := by
    intro top
    have hm : brShortL i₁ top ∈ sh := by
      cases top; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inl (Or.inr (Or.inl rfl))
    have hp := hsh_tr.plain hm rfl
    have hr : (brShortL i₁ top).b = rim (i₁ + 1) top false := by
      simp [brShortL, hseg, straight, rim, lane]
    change A'.atN (brShortL i₁ top).a = A'.atN (rim (i₁ + 1) top false)
    rw [← hr]; exact hp
  have hshortR_eq : ∀ top, edgeColors A' (i₂ - 1) top true = A'.atN (dot aR (bit top) 0) := by
    intro top
    have hm : brShortR i₂ top ∈ sh := by
      cases top; exact Or.inr (Or.inr (Or.inr (Or.inl rfl))); exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
    have hp := hsh_tr.plain hm rfl
    have hl : (brShortR i₂ top).a = rim (i₂ - 1) top true := by
      simp [brShortR, hseg, straight, rim, lane]
    change A'.atN (rim (i₂ - 1) top true) = A'.atN (brShortR i₂ top).b
    rw [← hl]; exact hp
  have hG1_jump : ∀ top, edgeColors A' i₁ top false = edgeColors A' (i₁ + 1) top false := by
    intro top
    have hh := hG1_prof.horiz rfl
    cases top
    · have hh0 : (g1.pull A').atN (dot 0 0 0) = (g1.pull A').atN (dot (5 / 2) 0 0) := hh.2
      rw [hG1_p00, hG1_pr0] at hh0
      exact hh0.trans (by simpa [bit] using hshortL_eq false)
    · have hh1 : (g1.pull A').atN (dot 0 1 0) = (g1.pull A').atN (dot (5 / 2) 1 0) := hh.1
      rw [hG1_p01, hG1_pr1] at hh1
      exact hh1.trans (by simpa [bit] using hshortL_eq true)
  have hG2_vertR : edgeColors A' i₂ true true = edgeColors A' i₂ false true := by
    have hv : (g2.pull A').atN (dot 5 1 0) = (g2.pull A').atN (dot 5 0 0) := by
      simpa using hG2_prof.vert rfl true
    rwa [hG2_p51, hG2_p50] at hv
  have hout_eq : ∀ top, edgeColors A' (L.length - 1) top true = edgeColors A' 0 top false := by
    intro top
    have hsubR : ∀ e ∈ ({lid (L.length - 1) top, side (L.length - 1) top false, side (L.length - 1) top true} : Set Wire), e ∈ sh := by
      intro e he
      cases top; exact Or.inr (Or.inr (Or.inr (Or.inr he))); exact Or.inl (Or.inr (Or.inr (Or.inr he)))
    have hL' := hsh_tr.plain (hsubR _ (Or.inr (Or.inl rfl))) rfl
    have hR' := hsh_tr.plain (hsubR _ (Or.inr (Or.inr rfl))) rfl
    have hM' := hsh_tr.plain (hsubR _ (Or.inl rfl)) rfl
    exact hR'.symm.trans (hM'.symm.trans hL')
  -- Reserve counting!
  classical
  let _ := Fintype.ofFinite C
  let I := Finset.univ.filter (fun j : Fin L.length => j.val ≠ i₁ ∧ j.val ≠ i₂)
  have hres_ex : ∀ j : Fin L.length, ∃ T : Finset C,
      (j.val ≠ i₁ ∧ j.val ≠ i₂ → T.card ≤ price (L.get j) ∧ Reserve A' j.val (L.get j) T) := by
    intro j
    by_cases hj : j.val ≠ i₁ ∧ j.val ≠ i₂
    · obtain ⟨T, hT, hr⟩ := reserve_exists (hcol_prof j hj.1 hj.2)
      exact ⟨T, fun _ => ⟨hT, hr⟩⟩
    · exact ⟨∅, fun h => (hj h).elim⟩
  choose T hT using hres_ex
  let x0 := edgeColors A' i₂ true true
  let U : Finset C := insert x0 (I.biUnion T)
  have hRU : ∀ j : Fin L.length, j.val ≠ i₁ → j.val ≠ i₂ → Reserve A' j.val (L.get j) U := by
    intro j hj1 hj2
    apply ((hT j ⟨hj1, hj2⟩).2).mono _ (hcol_prof j hj1 hj2)
    intro c hc
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1, hj2⟩, hc⟩)
  -- Walk 1: i₂ → n - 1
  have hright_hi : ∀ top k, i₂ ≤ k → k < L.length → edgeColors A' k top true ∈ U := by
    intro top k hk1 hk2
    have hbase : edgeColors A' i₂ top true ∈ U := by
      cases top; rw [← hG2_vertR]; exact Finset.mem_insert_self _ _; exact Finset.mem_insert_self _ _
    induction k, hk1 using Nat.le_induction with
    | base => exact hbase
    | succ j hji ih =>
      have hbr := hbr_eq top j (by omega) (by omega) (by omega)
      exact (hRU ⟨j + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)).through top (hbr ▸ ih (by omega))
  have hstart : ∀ top, edgeColors A' 0 top false ∈ U := fun top =>
    hout_eq top ▸ hright_hi top (L.length - 1) (by omega) (by omega)
  -- Walk 2: 0 → i₁ - 1
  have hright_lo : ∀ top k, k < i₁ → edgeColors A' k top true ∈ U := by
    intro top k hk
    induction k with
    | zero => exact (hRU ⟨0, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)).through top (hstart top)
    | succ j ih =>
      have hbr := hbr_eq top j (by omega) (by omega) (by omega)
      exact (hRU ⟨j + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)).through top (hbr ▸ ih (by omega))
  have hi1_L : ∀ top, edgeColors A' i₁ top false ∈ U := fun top => by
    cases hi1 : i₁ with
    | zero => exact hstart top
    | succ j => rw [← hbr_eq top j (by omega) (by omega) (by omega)]; exact hright_lo top j (by omega)
  have hi1_succ_L : ∀ top, edgeColors A' (i₁ + 1) top false ∈ U := fun top =>
    hG1_jump top ▸ hi1_L top
  -- Walk 3: i₁ + 1 → i₂ - 1
  have hright_mid : ∀ top k, i₁ + 1 ≤ k → k < i₂ → edgeColors A' k top true ∈ U := by
    intro top k hk1 hk2
    induction k, hk1 using Nat.le_induction with
    | base => exact (hRU ⟨i₁ + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)).through top (hi1_succ_L top)
    | succ j hji ih =>
      have hbr := hbr_eq top j (by omega) (by omega) (by omega)
      exact (hRU ⟨j + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)).through top (hbr ▸ ih (by omega))
  have hport_R : ∀ top k, k < L.length → k ≠ i₁ → edgeColors A' k top true ∈ U := by
    intro top k hk hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hright_lo top k hlt
    · rcases lt_or_ge k i₂ with hmid | hhi
      · exact hright_mid top k (by omega) hmid
      · exact hright_hi top k hhi hk
  have hport_L : ∀ top k, k < L.length → k ≠ i₂ → edgeColors A' k top false ∈ U := by
    intro top k hk hne
    by_cases hk1 : k = i₁
    · rw [hk1]; exact hi1_L top
    · by_cases hk2 : k = i₁ + 1
      · rw [hk2]; exact hi1_succ_L top
      · cases k with
        | zero => exact hstart top
        | succ j =>
          rw [← hbr_eq top j (by omega) (by omega) (by omega)]
          exact hport_R top j (by omega) (by omega)
  -- Every seen color of E is in U!
  have hseenU : A'.seen E ⊆ (↑U : Set C) := by
    dsimp only [E, cols]
    rw [seen_union, seen_union, seen_union, seen_iUnion]
    rintro c (((hc | hc) | hc) | hc)
    · -- G1
      rw [g1.seen] at hc
      obtain ⟨V, hV0, hVseen⟩ := hG1_prof.cost
      have hVemp : V = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hV0)
      rcases hVseen c hc with hV | ⟨b, rfl⟩ | ⟨b, rfl⟩
      · rw [hVemp] at hV; simp at hV
      · cases b
        · change (g1.pull A').atN (dot 0 1 0) ∈ (↑U : Set C); rw [hG1_p01]; exact hi1_L true
        · change (g1.pull A').atN (dot (5 / 2) 1 0) ∈ (↑U : Set C)
          rw [hG1_pr1, show A'.atN (dot (4 * (i₁ : ℝ) + 5 / 2) 1 0) = edgeColors A' (i₁ + 1) true false by simpa [bit] using hshortL_eq true]
          exact hi1_succ_L true
      · cases b
        · change (g1.pull A').atN (dot 0 0 0) ∈ (↑U : Set C); rw [hG1_p00]; exact hi1_L false
        · change (g1.pull A').atN (dot (5 / 2) 0 0) ∈ (↑U : Set C)
          rw [hG1_pr0, show A'.atN (dot (4 * (i₁ : ℝ) + 5 / 2) 0 0) = edgeColors A' (i₁ + 1) false false by simpa [bit] using hshortL_eq false]
          exact hi1_succ_L false
    · -- G2
      rw [g2.seen] at hc
      obtain ⟨V, hV0, hVseen⟩ := hG2_prof.cost
      have hVemp : V = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hV0)
      rcases hVseen c hc with hV | ⟨b, rfl⟩ | ⟨b, rfl⟩
      · rw [hVemp] at hV; simp at hV
      · cases b
        · change (g2.pull A').atN (dot (21 / 10) 1 0) ∈ (↑U : Set C)
          rw [hG2_pl1, show A'.atN (dot aR 1 0) = edgeColors A' (i₂ - 1) true true by simpa [bit] using (hshortR_eq true).symm]
          exact hright_mid true (i₂ - 1) (by omega) (by omega)
        · change (g2.pull A').atN (dot 5 1 0) ∈ (↑U : Set C); rw [hG2_p51]; exact hport_R true i₂ hi2 (by omega)
      · cases b
        · change (g2.pull A').atN (dot (21 / 10) 0 0) ∈ (↑U : Set C)
          rw [hG2_pl0, show A'.atN (dot aR 0 0) = edgeColors A' (i₂ - 1) false true by simpa [bit] using (hshortR_eq false).symm]
          exact hright_mid false (i₂ - 1) (by omega) (by omega)
        · change (g2.pull A').atN (dot 5 0 0) ∈ (↑U : Set C); rw [hG2_p50]; exact hport_R false i₂ hi2 (by omega)
    · -- cols
      obtain ⟨⟨j, hj1, hj2⟩, hjc⟩ := mem_iUnion.mp hc
      rcases (hRU j hj1 hj2).seen c hjc with h1 | ⟨b, rfl⟩ | ⟨b, rfl⟩
      · exact h1
      · cases b; exact hport_L true j.val j.isLt hj2; exact hport_R true j.val j.isLt hj1
      · cases b; exact hport_L false j.val j.isLt hj2; exact hport_R false j.val j.isLt hj1
    · -- sh
      have hrow_seen : ∀ top, A'.seen (rowNonAdj (L.length - 1) i₁ i₂ top) ⊆ (↑U : Set C) := by
        intro top
        have hsideL_mem : side (L.length - 1) top false ∈ sh := by
          have : side (L.length - 1) top false ∈ rowNonAdj (L.length - 1) i₁ i₂ top :=
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          cases top; exact Or.inr this; exact Or.inl this
        have hsideL : A'.atN (corner (L.length - 1) top false) ∈ U := by
          have hh : A'.atN (corner (L.length - 1) top false) = edgeColors A' 0 top false :=
            hsh_tr.plain hsideL_mem rfl
          rw [hh]; exact hstart top
        apply seen_of_shows
        intro e he
        have hw : e ∈ sh := by cases top; exact Or.inr he; exact Or.inl he
        have hfl := shellNonAdj_flat hw
        apply hsh_tr.clear hw hfl.1
        rcases he with hbr | rfl | rfl | rfl | rfl | rfl
        · obtain ⟨⟨j, hj1, _⟩, rfl⟩ := mem_iUnion.mp hbr
          exact hport_R top j.val (by omega) hj1
        · change A'.atN (dot (4 * (i₁ : ℝ) + 5 / 2) (bit top) 0) ∈ (↑U : Set C)
          rw [hshortL_eq top]; exact hi1_succ_L top
        · change A'.atN (dot (4 * ((i₂ - 1 : ℕ) : ℝ) + 1) (bit top) 0) ∈ (↑U : Set C)
          have : dot (4 * ((i₂ - 1 : ℕ) : ℝ) + 1) (bit top) 0 = rim (i₂ - 1) top true := by
            simp [rim, lane]
          rw [this]; exact hright_mid top (i₂ - 1) (by omega) (by omega)
        · exact hsideL
        · exact hsideL
        · have hh : A'.atN (corner (L.length - 1) top true) = edgeColors A' (L.length - 1) top true :=
            hsh_tr.plain hw rfl
          change A'.atN (corner (L.length - 1) top true) ∈ (↑U : Set C)
          rw [hh]; exact hport_R top (L.length - 1) (by omega) (by omega)
      dsimp only [sh] at hc
      rw [shellNonAdj, seen_union] at hc
      exact hc.elim (fun h => hrow_seen true h) (fun h => hrow_seen false h)
  rw [hall'] at hseenU
  calc
    Nat.card C = (Finset.univ : Finset C).card := by rw [Nat.card_eq_fintype_card, Finset.card_univ]
    _ ≤ U.card := Finset.card_le_card (fun c _ => hseenU (mem_univ c))
    _ ≤ 1 + (I.biUnion T).card := by
      dsimp only [U]; have := Finset.card_insert_le x0 (I.biUnion T); omega
    _ ≤ 1 + ∑ j ∈ I, (T j).card := Nat.add_le_add_left Finset.card_biUnion_le 1
    _ ≤ 1 + ∑ j ∈ I, price (L.get j) := Nat.add_le_add_left
      (Finset.sum_le_sum fun j hj => (hT j (Finset.mem_filter.mp hj).2).1) 1

/-! ### Part 5D: Combining ordered/reversed cases and proving H3 -/

lemma sum_filter_two {L : List Strip} {i₁ i₂ : Fin L.length} (hne : i₁ ≠ i₂) :
    (∑ j : Fin L.length with j.val ≠ i₁.val ∧ j.val ≠ i₂.val, price (L.get j)) +
    price (L.get i₁) + price (L.get i₂) = (L.map price).sum := by
  have htot : ∑ j : Fin L.length, price (L.get j) = (L.map price).sum :=
    Fin.sum_univ_fun_getElem L price
  rw [← htot]
  have h1 : Finset.univ = insert i₁ (insert i₂ (Finset.univ.filter fun j : Fin L.length => j.val ≠ i₁.val ∧ j.val ≠ i₂.val)) := by
    ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
    by_cases h1 : j = i₁
    · exact Or.inl h1
    · by_cases h2 : j = i₂
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨fun h => h1 (Fin.ext h), fun h => h2 (Fin.ext h)⟩)
  have hni1 : i₁ ∉ insert i₂ (Finset.univ.filter fun j : Fin L.length => j.val ≠ i₁.val ∧ j.val ≠ i₂.val) := by
    simp [hne]
  have hni2 : i₂ ∉ Finset.univ.filter fun j : Fin L.length => j.val ≠ i₁.val ∧ j.val ≠ i₂.val := by
    simp
  conv_rhs => rw [h1, Finset.sum_insert hni1, Finset.sum_insert hni2]
  omega

lemma bound_ordered {n : ℕ} {P : PolygonalLink n} {L : List Strip} {rev : Bool} {i₁ i₂ : Fin L.length}
    {G0 : unitInterval → (Space ≃ₜ Space)}
    (mv0 : Moves G0)
    (haff0 : ∀ a b t, (G0 1).symm (pt a b t) = pt ((G0 1).symm a) ((G0 1).symm b) t)
    (emb : P.embedded) (cover : G0 1 '' P.carrier = pretzelCarrier L)
    (hL : Suitable (handed rev) L)
    (horient : ∀ j : Fin L.length, OrientsUnder (G0 1) P j.val (L.get j))
    (hlt : i₁.val < i₂.val)
    (h1 : L.get i₁ = (true, signed rev 1))
    (h2 : L.get i₂ = (false, signed rev 2)) :
    braidIndex P ≤ (L.map price).sum - 1 := by
  have hne : i₁ ≠ i₂ := fun h => hlt.ne (congrArg Fin.val h)
  have hsum := sum_filter_two hne
  have hp1 : price (L.get i₁) = 1 := by rw [h1]; simp [price]
  have hp2 : price (L.get i₂) = 1 := by
    rw [h2]; simp [price, abs_signed]
  have hbd : braidIndex P ≤ 1 + ∑ j : Fin L.length with j.val ≠ i₁.val ∧ j.val ≠ i₂.val, price (L.get j) := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hgap
    · have h2' : L.get ⟨i₁.val + 1, by omega⟩ = (false, signed rev 2) := by
        convert h2 using 2; exact Fin.ext heq
      have h' := bound_adj mv0 haff0 emb cover hL horient (by omega) h1 h2'
      have heq' : i₁.val + 1 = i₂.val := heq
      rwa [heq'] at h'
    · exact bound_nonadj mv0 haff0 emb cover hL horient hgap i₂.isLt h1 h2
  omega

def excFamily (rev : Bool) (a : List ℕ) : List Strip :=
  (true, signed rev 1) :: (true, signed rev (-3)) :: (a ++ [2, 1]).map (evenSpec rev)

lemma price_excFamily (rev : Bool) (a : List ℕ) :
    ((excFamily rev a).map price).sum = 2 + (a ++ [2, 1]).sum := by
  have hh : ((a ++ [2, 1]).map (evenSpec rev)).map price = a ++ [2, 1] := by
    rw [List.map_map, show price ∘ evenSpec rev = id from funext (price_even rev), List.map_id]
  rw [excFamily, List.map_cons, List.map_cons, hh, List.sum_cons, List.sum_cons]
  change 1 + (1 + (a ++ [2, 1]).sum) = _
  omega

lemma even_allowed_pos (rev : Bool) {k : ℕ} (hk : 0 < k) :
    Allowed (handed rev) (evenSpec rev k) := by
  rw [Allowed, abs_even]
  refine ⟨by omega, fun _ => ⟨?_, k - 1, by omega⟩⟩
  have hp : (0 : ℤ) < 2 * (k : ℤ) := by omega
  cases rev <;> simp [evenSpec, signed, handed, polarity, strandDepth, leftOver, hp]

lemma excFamily_allowed (rev : Bool) {a : List ℕ} (ha : ∀ k ∈ a, 2 ≤ k) :
    ∀ s ∈ excFamily rev a, Allowed (handed rev) s := by
  intro s hs
  simp only [excFamily, List.mem_cons, List.mem_map] at hs
  rcases hs with rfl | rfl | ⟨k, hk, rfl⟩
  · simp [Allowed, abs_signed]
  · simp [Allowed, abs_signed]
  · apply even_allowed_pos rev
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with h | rfl | rfl
    · have := ha k h; omega
    · omega
    · omega

lemma exc_original (a : List ℕ) : exceptionalFamily a = excFamily false a := by
  rw [exceptionalFamily, even_map]; rfl

lemma exc_mirrored (a : List ℕ) : mirrorStrips (exceptionalFamily a) = excFamily true a := by
  simp only [mirrorStrips, exceptionalFamily, even_map, List.cons_append, List.nil_append,
    List.map_cons, List.map_map]
  rfl

lemma exc_family_bound (rev : Bool) {a : List ℕ} (ha : ∀ k ∈ a, 2 ≤ k)
    {v c : ℕ} {D : Diagram v c} (h : IsPretzelDiagram D (excFamily rev a)) :
    braidIndex D.link ≤ 1 + (a ++ [2, 1]).sum := by
  obtain ⟨L, hperm, _, hcover, _, horient, _⟩ := h
  have hL : Suitable (handed rev) L := fun i =>
    excFamily_allowed rev ha _ (hperm.mem_iff.mp (L.get_mem i))
  have hmem1 : (true, signed rev 1) ∈ L := hperm.mem_iff.mpr (List.mem_cons_self ..)
  have hmem2 : (false, signed rev 2) ∈ L := hperm.mem_iff.mpr (by
    apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
    refine List.mem_map.mpr ⟨1, by simp, ?_⟩
    simp [evenSpec])
  obtain ⟨i₁, hi₁⟩ := List.mem_iff_get.mp hmem1
  obtain ⟨i₂, hi₂⟩ := List.mem_iff_get.mp hmem2
  have hne : i₁ ≠ i₂ := by
    intro he; subst he
    have := hi₁.symm.trans hi₂
    simp at this
  have hsum : (L.map price).sum = 2 + (a ++ [2, 1]).sum :=
    (hperm.map price).sum_eq.trans (price_excFamily rev a)
  suffices braidIndex D.link ≤ (L.map price).sum - 1 by omega
  rcases lt_or_gt_of_ne (fun he => hne (Fin.ext he)) with hlt | hgt
  · exact bound_ordered (G0 := fun _ => Homeomorph.refl Space)
      ⟨continuous_snd, continuous_snd, fun _ => rfl⟩ (fun _ _ _ => rfl)
      D.embedded (by simpa using hcover) hL (fun j => orientsUnder_refl (horient j)) hlt hi₁ hi₂
  · let n := L.length
    have hpos : 0 < n := i₁.pos
    let c0 := (4 * ((n - 1 : ℕ) : ℝ) + 1) / 2
    have hRevLen : L.reverse.length = n := List.length_reverse
    have hLrev : Suitable (handed rev) L.reverse := fun j =>
      excFamily_allowed rev ha _ (hperm.mem_iff.mp (List.mem_reverse.mp (L.reverse.get_mem j)))
    have hcoverRev : rotVert c0 1 '' D.link.carrier = pretzelCarrier L.reverse := by
      rw [hcover]; exact rotVert_pretzelCarrier L hpos
    have horientRev : ∀ j : Fin L.reverse.length, OrientsUnder (rotVert c0 1) D.link j.val (L.reverse.get j) := by
      intro j
      have hjlt : j.val < n := hRevLen ▸ j.isLt
      have hget : L.reverse.get j = L.get ⟨n - 1 - j.val, by omega⟩ := by
        rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_reverse]
      rw [hget]
      exact orientsUnder_rotVert hjlt (horient ⟨n - 1 - j.val, by omega⟩)
    let j₁ : Fin L.reverse.length := ⟨n - 1 - i₁.val, by omega⟩
    let j₂ : Fin L.reverse.length := ⟨n - 1 - i₂.val, by omega⟩
    have hj₁ : L.reverse.get j₁ = (true, signed rev 1) := by
      have : L.reverse.get j₁ = L.get i₁ := by
        rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_reverse]; congr 1; dsimp only [j₁, n]; omega
      exact this.trans hi₁
    have hj₂ : L.reverse.get j₂ = (false, signed rev 2) := by
      have : L.reverse.get j₂ = L.get i₂ := by
        rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_reverse]; congr 1; dsimp only [j₂, n]; omega
      exact this.trans hi₂
    have hbd := bound_ordered (G0 := rotVert c0) (rotVert_moves c0)
      (fun a b t => by rw [rotVert_symm_one, rotVert_symm_one, rotVert_symm_one, rotVert_affine])
      D.embedded hcoverRev hLrev horientRev (show j₁.val < j₂.val by simp only [j₁, j₂]; omega) hj₁ hj₂
    have hsumRev : (L.reverse.map price).sum = (L.map price).sum :=
      (List.reverse_perm L |>.map price).sum_eq
    rwa [hsumRev] at hbd

theorem h3_solution :
    ∀ a : List ℕ, (∀ k ∈ a, 2 ≤ k) →
      ∀ (v c : ℕ) (D : Diagram v c),
        (IsPretzelDiagram D (exceptionalFamily a) ∨
          IsPretzelDiagram D (mirrorStrips (exceptionalFamily a))) →
        braidIndex D.link ≤ 1 + (a ++ [2, 1]).sum := by
  intro a ha v c D h
  rcases h with h | h
  · rw [exc_original] at h
    exact exc_family_bound false ha h
  · rw [exc_mirrored] at h
    exact exc_family_bound true ha h

end H3Main

end

theorem OMA.solution : OMA.R_arxiv_2407_00238_R2.H3 :=
  H3Main.h3_solution

