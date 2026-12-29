import OMAStatements.S_e_worst_case_triangulation_dilation

-- Reduction e-worst-case-triangulation-dilation.R1 of Worst-case dilation of minimum-dilation triangulations (1.44116 vs 1.5949)
-- Credit: @PythonProgrammer77
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_e_worst_case_triangulation_dilation_R1

open Filter Topology OMA.S_e_worst_case_triangulation_dilation

/-- Mesh size tends to zero. -/
def H1 : Prop :=
  ∀ t : ℝ, 0 < t → ∀ᶠ n in atTop, (regularPolygon n).Nontrivial ∧
    ∀ x : Pt, ‖x‖ = 1 → ∃ a ∈ regularPolygon n, dist a x < t

/-- Boundary walks are uniformly short and asymptotically straight locally. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop,
    ∀ E, IsTriangulation (regularPolygon n) E →
    ∀ x ∈ regularPolygon n, ∀ y ∈ regularPolygon n,
    ∃ l : List Pt, l.head? = some x ∧ l.getLast? = some y ∧
      List.IsChain (fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) l ∧
      ((l.zip l.tail).map (fun q => dist q.1 q.2)).sum ≤ 2 * dist x y ∧
      (dist x y < r → ((l.zip l.tail).map (fun q => dist q.1 q.2)).sum ≤
        (1 + ε) * dist x y)

/-- Finite comparisons, without assuming any limit exists. -/
def H3 : Prop :=
  ∀ P : Set Pt, P.Finite → ∀ ε : ℝ, 0 < ε →
    ∃ᶠ n in atTop, mdt P ≤ mdt (regularPolygon n) + ε

lemma reg_fin (n : ℕ) : (regularPolygon n).Finite := by
  let f : ℕ → Pt := fun k =>
    !₂[Real.cos (2 * Real.pi * k / n), Real.sin (2 * Real.pi * k / n)]
  apply ((Set.finite_lt_nat n).image f).subset
  rintro _ ⟨k,h,rfl⟩
  exact ⟨k,h,rfl⟩

lemma on_circle {n : ℕ} {x : Pt} (hx : x ∈ regularPolygon n) : ‖x‖ = 1 := by
  obtain ⟨k, _, rfl⟩ := hx
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]

lemma strict_chord {x y z : Pt} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (h : y ∈ segment ℝ x z) (hne : y ≠ x) (hne' : y ≠ z) : False := by
  have hs : Sbtw ℝ x y z := ⟨mem_segment_iff_wbtw.mp h, hne, hne'⟩
  simpa [hx,hy,hz] using hs.dist_lt_max_dist (0 : Pt)

lemma near_endpoint {x y z p : Pt} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hne : y ≠ z) (h : p ∈ segment ℝ x y) (g : p ∈ segment ℝ x z) : p = x := by
  by_contra hpx
  have h₁ := (mem_segment_iff_wbtw.mp h).right_mem_affineSpan_of_left_ne (Ne.symm hpx)
  have h₂ := (mem_segment_iff_wbtw.mp g).right_mem_affineSpan_of_left_ne (Ne.symm hpx)
  have hc : Collinear ℝ ({y,x,z} : Set Pt) :=
    collinear_triple_of_mem_affineSpan_pair h₁ (left_mem_affineSpan_pair _ _ _) h₂
  have hb := hc.wbtw_of_dist_eq_of_dist_le (p := (0 : Pt)) (r := 1)
    (by simpa using hy) (by simpa using hx.le) (by simpa using hz) hne
  exact strict_chord hy hx hz (mem_segment_iff_wbtw.mpr hb)
    ((mem_segment_iff_wbtw.mp h).left_ne_right_of_ne_left hpx)
    ((mem_segment_iff_wbtw.mp g).left_ne_right_of_ne_left hpx)

lemma endpoint_or_disjoint {x y z w p : Pt}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hne : s(x,y) ≠ s(z,w)) (h : p ∈ segment ℝ x y) (g : p ∈ segment ℝ z w)
    (he : x = z ∨ x = w ∨ y = z ∨ y = w) :
    (p = x ∨ p = y) ∧ (p = z ∨ p = w) := by
  rw [Ne, Sym2.eq_iff] at hne
  rcases he with rfl | rfl | rfl | rfl
  · have h' := near_endpoint hx hy hw (by tauto) h g
    exact ⟨.inl h',.inl h'⟩
  · rw [segment_symm] at g
    have h' := near_endpoint hx hy hz (by tauto) h g
    exact ⟨.inl h',.inr h'⟩
  · rw [segment_symm] at h
    have h' := near_endpoint hy hx hw (by tauto) h g
    exact ⟨.inr h',.inl h'⟩
  · rw [segment_symm] at h g
    have h' := near_endpoint hy hx hz (by tauto) h g
    exact ⟨.inr h',.inr h'⟩

lemma chord_compact (a b : Pt) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

lemma nearby_chord {a b c d : Pt} {t : ℝ} (ha : dist c a < t) (hb : dist d b < t) :
    segment ℝ c d ⊆ Metric.thickening t (segment ℝ a b) :=
  ((convex_segment a b).thickening t).segment_subset
    (Metric.mem_thickening_iff.mpr ⟨a,left_mem_segment ℝ a b,ha⟩)
    (Metric.mem_thickening_iff.mpr ⟨b,right_mem_segment ℝ a b,hb⟩)

lemma extend_graph {P : Set Pt} (hP : P.Finite) {E : Set (Pt × Pt)}
    (hE : IsPlaneGraph P E) : ∃ G, IsTriangulation P G ∧ E ⊆ G := by
  let S := {G | IsPlaneGraph P G ∧ E ⊆ G}
  have hf : S.Finite := (hP.prod hP).powerset.subset (by
    intro G hG e he
    exact ⟨(hG.1.1 e he).1,(hG.1.1 e he).2.1⟩)
  obtain ⟨G,⟨hG,hsub⟩,hm⟩ := hf.exists_maximalFor id S ⟨E,hE,Set.Subset.rfl⟩
  refine ⟨G,⟨hG,?_⟩,hsub⟩
  intro x _ y _ _ h
  have hs : G ⊆ insert (x,y) G := Set.subset_insert _ _
  exact .inl (hm ⟨h,hsub.trans hs⟩ hs (Set.mem_insert _ _))

/-- When edges have no endpoint in common, compactness gives a positive margin. -/
lemma stable_pair {P : Set Pt} {E : Set (Pt × Pt)} (he : IsPlaneGraph P E)
    {e g : Pt × Pt} (h : e ∈ E) (k : g ∈ E) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ f : Pt → Pt, (∀ x ∈ P, dist (f x) x < t) →
      (∀ x ∈ P, ‖f x‖ = 1) → s(f e.1,f e.2) ≠ s(f g.1,f g.2) →
      ∀ p ∈ segment ℝ (f e.1) (f e.2) ∩ segment ℝ (f g.1) (f g.2),
        (p = f e.1 ∨ p = f e.2) ∧ (p = f g.1 ∨ p = f g.2) := by
  obtain ⟨a,b,_⟩ := he.1 e h
  obtain ⟨c,d,_⟩ := he.1 g k
  by_cases hh : e.1 = g.1 ∨ e.1 = g.2 ∨ e.2 = g.1 ∨ e.2 = g.2
  · filter_upwards with t f _ hf hne p hp
    apply endpoint_or_disjoint (hf _ a) (hf _ b) (hf _ c) (hf _ d) hne hp.1 hp.2
    rcases hh with u|u|u|u <;> simp [u]
  have dj : Disjoint (segment ℝ e.1 e.2) (segment ℝ g.1 g.2) := by
    refine Set.disjoint_left.mpr ?_
    intro p hp hq
    have hne : s(e.1,e.2) ≠ s(g.1,g.2) := by rw [Ne, Sym2.eq_iff]; tauto
    obtain ⟨hp',hq'⟩ := he.2.2 e h g k hne p ⟨hp,hq⟩
    rcases hp' with rfl|rfl <;> exact hh (by tauto)
  obtain ⟨u,hu,hs⟩ := dj.exists_thickenings (chord_compact _ _) (chord_compact _ _).isClosed
  filter_upwards [gt_mem_nhds hu] with t ht f hf _ _ p hp
  have hl (x) (hx : x ∈ P) := lt_trans (hf x hx) (show t < u from ht)
  exact False.elim (Set.disjoint_left.mp hs
    (nearby_chord (hl _ a) (hl _ b) hp.1) (nearby_chord (hl _ c) (hl _ d) hp.2))

lemma lift_graph (mesh : H1) {n : ℕ} {E : Set (Pt × Pt)}
    (he : IsPlaneGraph (regularPolygon n) E) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ m in atTop, ∃ (G : Set (Pt × Pt)) (f : Pt → Pt),
      IsTriangulation (regularPolygon m) G ∧
      (∀ x ∈ regularPolygon n, f x ∈ regularPolygon m ∧ dist (f x) x < u) ∧
      ∀ e ∈ E, (f e.1,f e.2) ∈ G ∧ dist (f e.1) (f e.2) ≤ (1 + u) * dist e.1 e.2 := by
  have hf : E.Finite := ((reg_fin n).prod (reg_fin n)).subset
    (fun e h => ⟨(he.1 e h).1,(he.1 e h).2.1⟩)
  have hs : ∀ᶠ t : ℝ in 𝓝 0, ∀ e ∈ E, ∀ g ∈ E, ∀ f : Pt → Pt,
      (∀ x ∈ regularPolygon n, dist (f x) x < t) →
      (∀ x ∈ regularPolygon n, ‖f x‖ = 1) → s(f e.1,f e.2) ≠ s(f g.1,f g.2) →
      ∀ p ∈ segment ℝ (f e.1) (f e.2) ∩ segment ℝ (f g.1) (f g.2),
        (p = f e.1 ∨ p = f e.2) ∧ (p = f g.1 ∨ p = f g.2) :=
    hf.eventually_all.mpr fun _ h => hf.eventually_all.mpr fun _ k => stable_pair he h k
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, ∀ e ∈ E,
      t < dist e.1 e.2 / 2 ∧ t < u * dist e.1 e.2 / 2 := by
    apply hf.eventually_all.mpr
    intro e h
    have hpos := dist_pos.mpr (he.1 e h).2.2
    exact (gt_mem_nhds (by positivity : 0 < dist e.1 e.2 / 2) : ∀ᶠ t : ℝ in 𝓝 0, t < dist e.1 e.2 / 2).and
      (gt_mem_nhds (by positivity : 0 < u * dist e.1 e.2 / 2))
  obtain ⟨t,ht,tu,hts,htd⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (((show ∀ᶠ t in 𝓝 0, t < u from gt_mem_nhds hu).and (hs.and hsmall)).filter_mono
      nhdsWithin_le_nhds)).exists
  filter_upwards [mesh t ht] with m hm
  choose! f hf' using fun x (hx : x ∈ regularPolygon n) => hm.2 x (on_circle hx)
  have inQ (x) (h : x ∈ regularPolygon n) := (hf' x h).1
  have close (x) (h : x ∈ regularPolygon n) := (hf' x h).2
  let F : Pt × Pt → Pt × Pt := fun e => (f e.1,f e.2)
  have valid : IsPlaneGraph (regularPolygon m) (F '' E) := by
    refine ⟨?_,?_,?_⟩
    · rintro _ ⟨e,h,rfl⟩
      obtain ⟨a,b,_⟩ := he.1 e h
      refine ⟨inQ _ a,inQ _ b,?_⟩
      change f e.1 ≠ f e.2
      intro hh
      have hc := close _ a
      rw [hh, dist_comm] at hc
      linarith [(htd e h).1,close _ b,dist_triangle e.1 (f e.2) e.2]
    · rintro _ ⟨e,h,rfl⟩ w hw h₁ h₂ hw'
      obtain ⟨a,b,_⟩ := he.1 e h
      exact strict_chord (on_circle (inQ _ a)) (on_circle hw) (on_circle (inQ _ b)) hw' h₁ h₂
    · rintro _ ⟨e,h,rfl⟩ _ ⟨g,k,rfl⟩
      exact hts e h g k f close (fun x hx => on_circle (inQ x hx))
  obtain ⟨G,hG,hinc⟩ := extend_graph (reg_fin m) valid
  refine ⟨G,f,hG,fun x h => ⟨inQ _ h,(close x h).trans tu⟩,?_⟩
  intro e h
  obtain ⟨a,b,_⟩ := he.1 e h
  refine ⟨hinc ⟨e,h,rfl⟩,?_⟩
  have hc := close _ b
  rw [dist_comm] at hc
  linarith [(htd e h).2,close _ a,dist_triangle (f e.1) e.1 (f e.2),dist_triangle e.1 e.2 (f e.2)]

lemma walk_lower {E : Set (Pt × Pt)} {x y : Pt} {l : List Pt} (a : l.head? = some x)
    (b : l.getLast? = some y) (c : l.IsChain (fun i j => (i,j) ∈ E ∨ (j,i) ∈ E))
    {F : Pt → ℝ} {k : ℝ}
    (h : ∀ i j, (i,j) ∈ E ∨ (j,i) ∈ E → F i ≤ k * dist i j + F j) :
    F x ≤ k * ((l.zip l.tail).map (fun q => dist q.1 q.2)).sum + F y := by
  induction l generalizing x with
  | nil => simp at a
  | cons i l ih =>
    simp only [List.head?_cons,Option.some.injEq] at a
    subst x
    cases l with
    | nil => simp at b; simp [b]
    | cons j t =>
      rw [List.getLast?_cons_cons] at b
      obtain ⟨c₁,c₂⟩ := List.isChain_cons_cons.mp c
      have hd := ih (x := j) rfl b c₂
      simp only [List.tail_cons,List.zip_cons_cons,List.map_cons,List.sum_cons] at hd ⊢
      linarith [h i j c₁]

lemma path_upper {E : Set (Pt × Pt)} {x y : Pt} {l : List Pt} (a : l.head? = some x)
    (b : l.getLast? = some y) (c : l.IsChain (fun i j => (i,j) ∈ E ∨ (j,i) ∈ E)) :
    pathLength E x y ≤ ((l.zip l.tail).map (fun q => dist q.1 q.2)).sum := by
  refine csInf_le ⟨0,?_⟩ ⟨l,a,b,c,rfl⟩
  rintro _ ⟨s,_,_,_,rfl⟩
  exact List.sum_nonneg fun z hz => by
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hz
    exact dist_nonneg

lemma path_lower {E : Set (Pt × Pt)} {x y : Pt} {l : List Pt} (a : l.head? = some x)
    (b : l.getLast? = some y) (c : l.IsChain (fun i j => (i,j) ∈ E ∨ (j,i) ∈ E)) :
    dist x y ≤ pathLength E x y := by
  refine le_csInf ⟨_,l,a,b,c,rfl⟩ ?_
  rintro _ ⟨s,h₁,h₂,h₃,rfl⟩
  simpa using walk_lower h₁ h₂ h₃ (F := fun i => dist i y) (k := 1)
    (fun i j _ => by simpa using dist_triangle i j y)

lemma path_step {P : Set Pt} {E : Set (Pt × Pt)}
    (he : IsPlaneGraph P E)
    (hc : ∀ x ∈ P, ∀ y ∈ P, ∃ l : List Pt, l.head? = some x ∧ l.getLast? = some y ∧
      l.IsChain (fun i j => (i,j) ∈ E ∨ (j,i) ∈ E))
    {x y z : Pt} (hz : z ∈ P) (h : (x,y) ∈ E ∨ (y,x) ∈ E) :
    pathLength E x z ≤ dist x y + pathLength E y z := by
  have hy : y ∈ P := h.elim (fun p => (he.1 _ p).2.1) (fun p => (he.1 _ p).1)
  obtain ⟨l,a,b,c⟩ := hc _ hy _ hz
  rw [← sub_le_iff_le_add']
  refine le_csInf ⟨_,l,a,b,c,rfl⟩ ?_
  rintro _ ⟨s,h₁,h₂,h₃,rfl⟩
  cases s with
  | nil => simp at h₁
  | cons i s =>
    simp at h₁
    subst i
    have hb : (x::y::s).getLast? = some z := by rwa [List.getLast?_cons_cons]
    have w := path_upper (x := x) rfl hb (List.isChain_cons_cons.mpr ⟨h,h₃⟩)
    simp only [List.tail_cons,List.zip_cons_cons,List.map_cons,List.sum_cons] at w ⊢
    linarith

lemma pull_walk {P Q : Set Pt} {E G : Set (Pt × Pt)} {x y z : Pt}
    (hc : ∀ x ∈ P, ∀ y ∈ P, ∃ l : List Pt, l.head? = some x ∧ l.getLast? = some y ∧
      l.IsChain (fun i j => (i,j) ∈ E ∨ (j,i) ∈ E))
    (hg : IsPlaneGraph Q G)
    (hd : ∀ x ∈ Q, ∀ y ∈ Q, ∃ l : List Pt, l.head? = some x ∧ l.getLast? = some y ∧
      l.IsChain (fun i j => (i,j) ∈ G ∨ (j,i) ∈ G))
    (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ Q) {f : Pt → Pt}
    {k : ℝ} (hk : 0 < k)
    (h : ∀ e ∈ E, (f e.1,f e.2) ∈ G ∧ dist (f e.1) (f e.2) ≤ k * dist e.1 e.2) :
    pathLength G (f x) z ≤ k * pathLength E x y + pathLength G (f y) z := by
  obtain ⟨l,a,b,c⟩ := hc _ hx _ hy
  rw [← sub_le_iff_le_add, mul_comm, ← div_le_iff₀ hk]
  refine le_csInf ⟨_,l,a,b,c,rfl⟩ ?_
  rintro _ ⟨s,h₁,h₂,h₃,rfl⟩
  rw [div_le_iff₀ hk, mul_comm,sub_le_iff_le_add]
  apply walk_lower h₁ h₂ h₃ (F := fun i => pathLength G (f i) z)
  intro i j hij
  rcases hij with he|he
  · obtain ⟨w,hw⟩ := h (i,j) he
    exact (path_step hg hd hz (.inl w)).trans (add_le_add_left hw _)
  · obtain ⟨w,hw⟩ := h (j,i) he
    change dist (f j) (f i) ≤ k * dist j i at hw
    rw [dist_comm,dist_comm j i] at hw
    exact (path_step hg hd hz (.inr w)).trans (add_le_add_left hw _)

lemma minimum {P : Set Pt} (hf : P.Finite) :
    ∃ E, IsTriangulation P E ∧ dilation P E = mdt P := by
  have he : IsPlaneGraph P ∅ := by simp [IsPlaneGraph]
  obtain ⟨G,hG,_⟩ := extend_graph hf he
  let S := {E | IsTriangulation P E}
  have hs : S.Finite := (hf.prod hf).powerset.subset (by
    intro E hE e h
    exact ⟨(hE.1.1 e h).1,(hE.1.1 e h).2.1⟩)
  obtain ⟨E,hE,hmin⟩ := hs.toFinset.exists_min_image (dilation P)
    ⟨G,hs.mem_toFinset.mpr hG⟩
  have ht : IsTriangulation P E := hs.mem_toFinset.mp hE
  refine ⟨E,ht, le_antisymm (le_csInf ⟨_,E,ht,rfl⟩ ?_) (csInf_le ?_ ⟨E,ht,rfl⟩)⟩
  · rintro _ ⟨F,hF,rfl⟩
    exact hmin F (hs.mem_toFinset.mpr hF)
  · exact (hs.image (dilation P)).bddBelow.mono (by
      rintro _ ⟨F,hF,rfl⟩
      exact ⟨F,hF,rfl⟩)

lemma dil_bound {P : Set Pt} {E : Set (Pt × Pt)} (hf : P.Finite)
    {x y : Pt} (hx : x ∈ P) (hy : y ∈ P) (h : x ≠ y) :
    pathLength E x y ≤ dilation P E * dist x y := by
  rw [← div_le_iff₀ (dist_pos.mpr h)]
  refine le_csSup ?_ ⟨x,hx,y,hy,h,rfl⟩
  refine ((hf.prod hf).image (fun e => pathLength E e.1 e.2 / dist e.1 e.2)).bddAbove.mono ?_
  rintro _ ⟨i,hi,j,hj,_,rfl⟩
  exact ⟨(i,j),⟨hi,hj⟩,rfl⟩

lemma mdt_upper {P : Set Pt} {E : Set (Pt × Pt)} (ht : IsTriangulation P E)
    {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → pathLength E x y ≤ k * dist x y) :
    mdt P ≤ k := by
  refine le_trans (b := dilation P E) (csInf_le ?_ ⟨E,ht,rfl⟩) (Real.sSup_le ?_ hk)
  · refine ⟨0,?_⟩
    rintro _ ⟨G,_,rfl⟩
    apply Real.sSup_nonneg
    rintro _ ⟨i,_,j,_,_,rfl⟩
    refine div_nonneg (Real.sInf_nonneg ?_) dist_nonneg
    rintro _ ⟨s,_,_,_,rfl⟩
    exact List.sum_nonneg fun z hz => by
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hz
      exact dist_nonneg
  · rintro _ ⟨x,hx,y,hy,hne,rfl⟩
    exact (div_le_iff₀ (dist_pos.mpr hne)).mpr (h x hx y hy hne)

/-- Bounds useful both for the liminf and for absorbing the multiplicative error. -/
lemma crude (mesh : H1) (arc : H2) :
    ∀ᶠ n in atTop, 1 ≤ mdt (regularPolygon n) ∧ mdt (regularPolygon n) ≤ 2 := by
  obtain ⟨_,_,hs⟩ := arc 1 one_pos
  filter_upwards [mesh 1 one_pos,hs] with n hn hb
  obtain ⟨E,ht,hd⟩ := minimum (reg_fin n)
  constructor
  · obtain ⟨x,hx,y,hy,hne⟩ := hn.1
    obtain ⟨_,a,b,c,_⟩ := hb E ht x hx y hy
    rw [← hd, ← mul_le_mul_iff_left₀ (dist_pos.mpr hne),one_mul]
    exact (path_lower a b c).trans (dil_bound (reg_fin n) hx hy hne)
  · apply mdt_upper ht (by norm_num)
    intro x hx y hy _
    obtain ⟨_,a,b,c,h,_⟩ := hb E ht x hx y hy
    exact (path_upper a b c).trans h

lemma cost {d c t r ε s : ℝ} (hc : 1 ≤ c) (hc' : c ≤ 2)
    (ht : 0 < t) (ht' : t ≤ 1) (he : 0 < ε)
    (hr : 0 < r) (h : r ≤ d) (ht₁ : t ≤ ε / 4) (ht₂ : t ≤ ε * r / 32)
    (hs : s ≤ d + 2 * t) :
    4 * t + ((1 + t) * (c * s) + 4 * t) ≤ (c + ε) * d := by
  have h₁ : (1 + t) * c ≤ c + 2 * t := by nlinarith
  have h₂ : (1 + t) * c ≤ 4 := by linarith
  have h₃ : (1 + t) * (c * s) ≤ (1 + t) * c * (d + 2*t) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hs (mul_nonneg (by linarith) (by linarith))
  have hd : 0 < d := hr.trans_le h
  linarith [mul_le_mul_of_nonneg_right h₁ hd.le, mul_le_mul_of_nonneg_right h₂ ht.le,
    mul_le_mul_of_nonneg_right ht₁ hd.le, mul_le_mul_of_nonneg_left h he.le]

/-- Copy a fixed coarse near-minimizer into every sufficiently fine regular
polygon. Only the additive tolerance is uniform in the coarse size. -/
lemma transfer (mesh : H1) (arc : H2) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ m in atTop,
      mdt (regularPolygon m) ≤ mdt (regularPolygon n) + ε := by
  obtain ⟨r,hr,hb⟩ := arc ε he
  let t := min 1 (min (ε / 4) (ε * r / 32))
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := min_le_left _ _
  have ht₁ : t ≤ ε / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have ht₂ : t ≤ ε * r / 32 := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [mesh t ht,hb,crude mesh arc] with n hn hnb cn
  obtain ⟨E,hE,hmin⟩ := minimum (reg_fin n)
  have conn : ∀ x ∈ regularPolygon n, ∀ y ∈ regularPolygon n,
      ∃ l : List Pt, l.head? = some x ∧ l.getLast? = some y ∧
        l.IsChain (fun i j => (i,j) ∈ E ∨ (j,i) ∈ E) := by
    intro x hx y hy
    obtain ⟨l,a,b,c,_⟩ := hnb E hE x hx y hy
    exact ⟨l,a,b,c⟩
  filter_upwards [lift_graph mesh hE.1 ht,hb] with m hm hmb
  obtain ⟨G,f,hG,hf,hinc⟩ := hm
  have conn' : ∀ x ∈ regularPolygon m, ∀ y ∈ regularPolygon m,
      ∃ l : List Pt, l.head? = some x ∧ l.getLast? = some y ∧
        l.IsChain (fun i j => (i,j) ∈ G ∨ (j,i) ∈ G) := by
    intro x hx y hy
    obtain ⟨l,a,b,c,_⟩ := hmb G hG x hx y hy
    exact ⟨l,a,b,c⟩
  have global (x) (hx : x ∈ regularPolygon m) (y) (hy : y ∈ regularPolygon m) :
      pathLength G x y ≤ 2 * dist x y := by
    obtain ⟨_,a,b,c,h,_⟩ := hmb G hG x hx y hy
    exact (path_upper a b c).trans h
  have triangle (x) (hx : x ∈ regularPolygon m) (y) (hy : y ∈ regularPolygon m)
      (z) (hz : z ∈ regularPolygon m) :
      pathLength G x z ≤ pathLength G x y + pathLength G y z := by
    simpa using pull_walk conn' hG.1 conn' hx hy hz (f := id) one_pos
      (fun e h => ⟨h,by simp⟩)
  apply mdt_upper hG (by linarith [cn.1])
  intro x hx y hy _
  by_cases h : dist x y < r
  · obtain ⟨_,a,b,c,_,hshort⟩ := hmb G hG x hx y hy
    exact ((path_upper a b c).trans (hshort h)).trans
      (mul_le_mul_of_nonneg_right (by linarith [cn.1]) dist_nonneg)
  obtain ⟨a,ha,hax⟩ := hn.2 _ (on_circle hx)
  obtain ⟨b,hb',hby⟩ := hn.2 _ (on_circle hy)
  obtain ⟨hfa,hfa'⟩ := hf a ha
  obtain ⟨hfb,hfb'⟩ := hf b hb'
  have ha' : pathLength G x (f a) ≤ 4 * t := by
    rw [dist_comm] at hax hfa'
    exact (global _ hx _ hfa).trans (by linarith [dist_triangle x a (f a)])
  have hb'' : pathLength G (f b) y ≤ 4 * t :=
    (global _ hfb _ hy).trans (by linarith [dist_triangle (f b) b y])
  have hab : pathLength E a b ≤ mdt (regularPolygon n) * dist a b := by
    by_cases heq : a = b
    · subst b
      rw [dist_self,mul_zero]
      simpa using path_upper (l := [a]) (E := E) (x := a) (y := a) rfl rfl (by simp)
    · rw [← hmin]
      exact dil_bound (reg_fin n) ha hb' heq
  have hcost := pull_walk conn hG.1 conn' ha hb' hy (by linarith : 0 < 1 + t) hinc
  have hd : dist a b ≤ dist x y + 2 * t := by
    rw [dist_comm] at hby
    linarith [dist_triangle a x b,dist_triangle x y b]
  refine (triangle x hx (f a) hfa y hy).trans ?_
  refine le_trans ?_ (cost cn.1 cn.2 ht ht' he hr (le_of_not_gt h) ht₁ ht₂ hd)
  exact add_le_add ha' (hcost.trans (add_le_add
    (mul_le_mul_of_nonneg_left hab (by linarith)) hb''))

lemma regular_limit (mesh : H1) (arc : H2) :
    ∃ c : ℝ, Tendsto (fun n => mdt (regularPolygon n)) atTop (𝓝 c) := by
  let u : ℕ → ℝ := fun n => mdt (regularPolygon n)
  have hb : IsBoundedUnder (· ≥ ·) atTop u :=
    ⟨1,(crude mesh arc).mono fun _ hn => hn.1⟩
  have hb' : IsBoundedUnder (· ≤ ·) atTop u :=
    ⟨2,(crude mesh arc).mono fun _ hn => hn.2⟩
  let c := liminf u atTop
  refine ⟨c,tendsto_order.mpr ⟨fun _ h => eventually_lt_of_lt_liminf h hb,?_⟩⟩
  intro b h
  have he : 0 < (b - c) / 2 := by linarith
  have freq : ∃ᶠ n in atTop, u n < c + (b - c) / 2 :=
    frequently_lt_of_liminf_lt hb'.isCoboundedUnder_ge
      (show c < c + (b - c) / 2 by linarith)
  obtain ⟨n,hn,htr⟩ := (freq.and_eventually (transfer mesh arc _ he)).exists
  filter_upwards [htr] with m hm
  change u m ≤ u n + (b - c) / 2 at hm
  change u m < b
  linarith

theorem main : H1 → H2 → H3 → type_of% @OMA.S_e_worst_case_triangulation_dilation.main := by
  intro mesh arc comp
  obtain ⟨c,hc⟩ := regular_limit mesh arc
  refine ⟨c,hc,?_⟩
  intro P hp
  by_contra! h
  have e : 0 < (mdt P - c) / 2 := by linarith
  obtain ⟨n,h₁,h₂⟩ := ((comp P hp _ e).and_eventually
    ((tendsto_order.mp hc).2 (c + (mdt P - c) / 2) (by linarith))).exists
  linarith

end OMA.R_e_worst_case_triangulation_dilation_R1
