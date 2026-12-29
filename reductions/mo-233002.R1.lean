import OMAStatements.S_mo_233002

-- Problem: Mal'cev completions of finitely generated torsion-free nilpotent groups
-- Source: https://mathoverflow.net/questions/233002
-- Credit: @Aranduil

/-!
The known implication (2) to (1) is proved here for any two uniform lattices
in a connected locally compact Hausdorff group, with quasi-isometry constants
2 and 1 for suitable generators. Compare Cornulier, §19.1.3, p. 3 of
https://arxiv.org/pdf/1212.2229#page=3 .

For (1) to (2), H1 is Malcev's existence theorem, as described by Dekimpe
in §2, pp. 6–7, especially the text around Definition 2.8 in
https://arxiv.org/pdf/1603.07654#page=7 .
H2 is the open rigidity step in a metric-free form for cocompact lattices.
Compare Cornulier, Conjecture 19.114 and the paragraph following it in
https://arxiv.org/pdf/1212.2229#page=46 .
Both ambient groups have Euclidean underlying spaces, so they are simply
connected. The conclusion asks only for an ambient isomorphism, with no
prescribed action on either lattice.
-/

namespace OMA.R_mo_233002_R1

open Set SimpleGraph OMA.S_mo_233002
open scoped Pointwise Manifold ContDiff

universe u v w

/-- Malcev's existence theorem, with the nilpotent Lie group presented
in exponential coordinates. Finitely generated groups have small copies. -/
def H1 : Prop :=
  ∀ (Γ : Type) [Group Γ] [Group.FG Γ] [Group.IsNilpotent Γ] [IsMulTorsionFree Γ],
    ∃ (d : ℕ) (operations : Group (EuclideanSpace ℝ (Fin d))),
      let N := EuclideanSpace ℝ (Fin d)
      letI : Group N := operations
      LieGroup (modelWithCornersSelf ℝ N) ∞ N ∧ Group.IsNilpotent N ∧
        HasUniformLatticeEmbedding Γ N

/-- Rigidity for lattices in two specified simply connected nilpotent Lie
groups. The two maps need only have finite sets of increments and finite
sets of errors. The isomorphism need not extend either map. -/
def H2 : Prop :=
  ∀ (d e : ℕ) (op : Group (EuclideanSpace ℝ (Fin d)))
      (op' : Group (EuclideanSpace ℝ (Fin e))),
    let N := EuclideanSpace ℝ (Fin d)
    let L := EuclideanSpace ℝ (Fin e)
    letI : Group N := op
    letI : Group L := op'
    LieGroup (modelWithCornersSelf ℝ N) ∞ N → Group.IsNilpotent N →
    LieGroup (modelWithCornersSelf ℝ L) ∞ L → Group.IsNilpotent L →
    ∀ (Γ : Subgroup N) (Λ : Subgroup L),
      DiscreteTopology Γ → CompactSpace (N ⧸ Γ) →
      DiscreteTopology Λ → CompactSpace (L ⧸ Λ) →
      ∀ (F : Γ → Λ) (R : Λ → Γ),
        (∀ s : Γ, (Set.range fun x : Γ => (F x)⁻¹ * F (x*s)).Finite) →
        (∀ t : Λ, (Set.range fun y : Λ => (R y)⁻¹ * R (y*t)).Finite) →
        (Set.range fun x : Γ => x⁻¹ * R (F x)).Finite →
        (Set.range fun y : Λ => y⁻¹ * F (R y)).Finite →
        Nonempty (N ≃ₜ* L)


variable {G : Type u} {H : Type v} {L : Type w} [Group G] [Group H] [Group L]

section Topology

variable [TopologicalSpace L] [IsTopologicalGroup L]

/-- Compactness of the coset space gives a compact set of representatives.
The inverse converts right translates into left translates. -/
lemma compact_domain [LocallyCompactSpace L] (f : G →* L) [CompactSpace (L ⧸ f.range)] :
    ∃ C : Set L, IsCompact C ∧ ∀ l : L, ∃ x : G, (f x)⁻¹ * l ∈ C := by
  let q : L → L ⧸ f.range := QuotientGroup.mk
  choose D compact inside using (fun a : L =>
    exists_compact_mem_nhds a)
  let U (a : L) := q '' interior (D a)
  have hopen : ∀ a, IsOpen (U a) :=
    fun a => QuotientGroup.isOpenMap_coe _ isOpen_interior
  have cov : (univ : Set (L ⧸ f.range)) ⊆ ⋃ a, U a := by
    intro l _
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective l
    exact mem_iUnion.mpr ⟨a,a,mem_interior_iff_mem_nhds.mpr (inside a),rfl⟩
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover _ hopen cov
  refine ⟨(⋃ a ∈ F, D a)⁻¹, (F.finite_toSet.isCompact_biUnion (fun a _ => compact a)).inv,?_⟩
  intro l
  obtain ⟨a,ha,x,hx,he⟩ := mem_iUnion₂.mp (hF (mem_univ (q l⁻¹)))
  obtain ⟨b,hb⟩ := QuotientGroup.eq.mp he
  refine ⟨b⁻¹, ?_⟩
  rw [map_inv, inv_inv, hb, Set.mem_inv, mul_assoc, inv_mul_cancel, mul_one, inv_inv]
  exact mem_iUnion₂.mpr ⟨a,ha,interior_subset hx⟩

lemma common_domain [LocallyCompactSpace L] (f : G →* L) (p : H →* L)
    [CompactSpace (L ⧸ f.range)] [CompactSpace (L ⧸ p.range)] :
    ∃ K : Set L, IsCompact K ∧ 1 ∈ interior K ∧ (∀ x ∈ K, x⁻¹ ∈ K) ∧
      (∀ l : L, ∃ x : G, (f x)⁻¹ * l ∈ interior K) ∧
      (∀ l : L, ∃ y : H, (p y)⁻¹ * l ∈ interior K) := by
  obtain ⟨A,hA,hf⟩ := compact_domain f
  obtain ⟨B,hB,hp⟩ := compact_domain p
  obtain ⟨C,hC,h⟩ := exists_compact_superset ((hA.union hB).insert (1 : L))
  have sub : insert (1 : L) (A ∪ B) ⊆ interior (C ∪ C⁻¹) :=
    h.trans (interior_mono subset_union_left)
  refine ⟨C ∪ C⁻¹,hC.union hC.inv,sub (mem_insert _ _),?_,?_,?_⟩
  · intro l hl
    rcases hl with h | h
    · exact Or.inr (by simpa only [Set.mem_inv,inv_inv])
    · exact Or.inl h
  · intro l
    obtain ⟨x,hx⟩ := hf l
    exact ⟨x,sub (mem_insert_of_mem _ (Or.inl hx))⟩
  · intro l
    obtain ⟨x,hx⟩ := hp l
    exact ⟨x,sub (mem_insert_of_mem _ (Or.inr hx))⟩

lemma choose_generators [T2Space L] (f : G →* L) (hf : Function.Injective f)
    [DiscreteTopology f.range] {K : Set L} (hK : IsCompact K) :
    ∃ S : Finset G, ∀ x : G, x ∈ S ↔ f x ∈ K * K * (K * K) := by
  classical
  let C := K * K * (K * K)
  have hc : IsCompact C := (hK.mul hK).mul (hK.mul hK)
  have hd : IsDiscrete (↑f.range : Set L) := isDiscrete_iff_discreteTopology.mpr inferInstance
  have hclosed : IsClosed (↑f.range : Set L) := Subgroup.isClosed_of_discrete
  have fin : (C ∩ (↑f.range : Set L)).Finite :=
    (hc.inter_right hclosed).finite (hd.mono inter_subset_right)
  have hfin : (f ⁻¹' C).Finite :=
    (fin.preimage hf.injOn).subset (fun x hx => ⟨hx,x,rfl⟩)
  exact ⟨hfin.toFinset,fun x => hfin.mem_toFinset⟩

end Topology

section Generators

variable {K : Set L} {f : G →* L} {S : Finset G}

lemma short_step (gen : ∀ x : G, x ∈ S ↔ f x ∈ K*K*(K*K))
    {x y : G} {a b c d : L} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hd : d ∈ K)
    (eq : (f x)⁻¹ * f y = a*b*(c*d)) :
    (wordGraph S).Adj x y ∨ x = y := by
  by_cases h : x = y
  · exact Or.inr h
  refine Or.inl ⟨h,Or.inl ((gen _).mpr ?_)⟩
  rw [map_mul,map_inv,eq]
  exact Set.mem_mul.mpr ⟨_,Set.mem_mul.mpr ⟨_,ha,_,hb,rfl⟩,
    _,Set.mem_mul.mpr ⟨_,hc,_,hd,rfl⟩,rfl⟩

lemma step_dist {x y : G} (h : (wordGraph S).Adj x y ∨ x = y) :
    (wordGraph S).dist x y ≤ 1 := by
  rcases h with h | rfl
  · exact (dist_eq_one_iff_adj.mpr h).le
  · simp

lemma same_patch (gen : ∀ x : G, x ∈ S ↔ f x ∈ K*K*(K*K))
    (one : (1 : L) ∈ K) (sym : ∀ x ∈ K, x⁻¹ ∈ K)
    {x y : G} {l : L} (hx : (f x)⁻¹ * l ∈ K) (hy : (f y)⁻¹ * l ∈ K) :
    (wordGraph S).Adj x y ∨ x = y :=
  short_step gen hx (sym _ hy) one one (by group)

/-- The overlap graph of the open patches is connected. Each overlap
gives equal vertices or a single edge in the Cayley graph. -/
lemma graph_connected [TopologicalSpace L] [IsTopologicalGroup L] [PreconnectedSpace L]
    (gen : ∀ x : G, x ∈ S ↔ f x ∈ K*K*(K*K))
    (one : (1 : L) ∈ interior K) (sym : ∀ x ∈ K, x⁻¹ ∈ K)
    (cover : ∀ l : L, ∃ x : G, (f x)⁻¹ * l ∈ interior K) :
    (wordGraph S).Connected := by
  let U (x : G) : Set L := {l | (f x)⁻¹ * l ∈ interior K}
  have op : ∀ x, IsOpen (U x) :=
    fun x => isOpen_interior.preimage (continuous_const.mul continuous_id)
  have ne : ∀ x, (U x).Nonempty :=
    fun x => ⟨f x,show (f x)⁻¹ * f x ∈ interior K by rwa [inv_mul_cancel]⟩
  have full : (⋃ x, U x) = univ := eq_univ_of_forall fun l => mem_iUnion.mpr (cover l)
  have conn : IsPreconnected (⋃ x, U x) := full.symm ▸ isPreconnected_univ
  have edge : ∀ {x y}, (U x ∩ U y).Nonempty → (wordGraph S).Reachable x y := by
    rintro x y ⟨l,hx,hy⟩
    rcases same_patch gen (interior_subset one) sym
        (x := x) (y := y) (l := l) (interior_subset hx) (interior_subset hy) with h | rfl
    · exact h.reachable
    · exact Reachable.rfl
  constructor
  intro x y
  induction conn.transGen_of_iUnion op x y (ne x) (ne y) with
  | single h => exact edge h
  | tail _ h ih => exact ih.trans (edge h)

lemma break_step (gen : ∀ x : G, x ∈ S ↔ f x ∈ K*K*(K*K))
    (sym : ∀ x ∈ K, x⁻¹ ∈ K) {x y : G} (edge : (wordGraph S).Adj x y) :
    ∃ a ∈ K, ∃ b ∈ K, ∃ c ∈ K, ∃ d ∈ K, (f x)⁻¹ * f y = a*b*(c*d) := by
  have explode : ∀ u v : G, u⁻¹*v ∈ S →
      ∃ a ∈ K, ∃ b ∈ K, ∃ c ∈ K, ∃ d ∈ K, (f u)⁻¹ * f v = a*b*(c*d) := by
    intro u v h
    have hc := (gen _).mp h
    rw [map_mul,map_inv] at hc
    obtain ⟨_,⟨a,ha,b,hb,rfl⟩,_,⟨c,hc,d,hd,rfl⟩,eq⟩ := hc
    exact ⟨a,ha,b,hb,c,hc,d,hd,eq.symm⟩
  rcases edge.2 with h | h
  · exact explode _ _ h
  · obtain ⟨a,ha,b,hb,c,hc,d,hd,eq⟩ := explode _ _ h
    exact ⟨_,sym _ hd,_,sym _ hc,_,sym _ hb,_,sym _ ha,
      by rw [← inv_inv ((f x)⁻¹ * f y),mul_inv_rev,inv_inv,eq]; group⟩

end Generators

/-- Lift an edge between nearby lattice points across the common compact
domain. Approximating its midpoint costs at most two target edges. -/
lemma lift_edge {K : Set L} {f : G →* L} {p : H →* L} {S : Finset G} {T : Finset H}
    (gen : ∀ x : G, x ∈ S ↔ f x ∈ K*K*(K*K))
    (tar : ∀ y : H, y ∈ T ↔ p y ∈ K*K*(K*K))
    (sym : ∀ x ∈ K, x⁻¹ ∈ K) (cov : ∀ l : L, ∃ y : H, (p y)⁻¹*l ∈ K)
    (conn : (wordGraph T).Connected) (F : G → H) (near : ∀ x, (p (F x))⁻¹*f x ∈ K)
    {x y : G} (h : (wordGraph S).Adj x y) :
    (wordGraph T).dist (F x) (F y) ≤ 2 := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,eq⟩ := break_step gen sym h
  obtain ⟨z,hz⟩ := cov (f x * (a*b))
  have h₁ : (wordGraph T).dist (F x) z ≤ 1 :=
    step_dist (short_step tar (near x) ha hb (sym _ hz) (by group))
  have h₂ : (wordGraph T).dist z (F y) ≤ 1 := by
    apply step_dist
    apply short_step tar hz hc hd (sym _ (near y))
    calc
      _ = ((p z)⁻¹*f x)*((f x)⁻¹*f y)*((p (F y))⁻¹*f y)⁻¹ := by group
      _ = _ := by rw [eq]; group
  exact conn.dist_triangle.trans (add_le_add h₁ h₂)

/-- Edge control propagates along a shortest walk. -/
lemma lipschitz_on_graph {A : Type*} {B : Type*} {X : SimpleGraph A} {Y : SimpleGraph B}
    (hx : X.Connected) (hy : Y.Connected) (F : A → B) (k : ℕ)
    (step : ∀ {x y}, X.Adj x y → Y.dist (F x) (F y) ≤ k)
    (x y : A) : Y.dist (F x) (F y) ≤ k * X.dist x y := by
  obtain ⟨w,hw⟩ := hx.exists_walk_length_eq_dist x y
  rw [← hw]
  clear hw
  induction w with
  | nil => simp
  | cons h _ ih =>
    rw [Walk.length_cons, Nat.mul_succ, Nat.add_comm]
    exact hy.dist_triangle.trans (add_le_add (step h) ih)

/-- Any two discrete cocompact subgroups of a common connected locally
compact Hausdorff group have word metrics with constants 2 and 1. -/
theorem uniform_lattices [TopologicalSpace L] [IsTopologicalGroup L]
    [T2Space L] [LocallyCompactSpace L] [ConnectedSpace L]
    (hg : HasUniformLatticeEmbedding G L) (hh : HasUniformLatticeEmbedding H L) :
    ∃ (S : Finset G) (T : Finset H),
      (wordGraph S).Connected ∧ (wordGraph T).Connected ∧
        ∃ F : G → H,
          (∀ x y : G,
            ((wordGraph S).dist x y : ℝ) / 2 - 1 ≤ ((wordGraph T).dist (F x) (F y) : ℝ) ∧
            ((wordGraph T).dist (F x) (F y) : ℝ) ≤ 2 * ((wordGraph S).dist x y : ℝ)) ∧
          ∀ z : H, ∃ x : G, ((wordGraph T).dist z (F x) : ℝ) ≤ 1 := by
  obtain ⟨f,hf,df,cf⟩ := hg
  obtain ⟨p,hp,dp,cp⟩ := hh
  obtain ⟨K,hK,one,sym,covG,covH⟩ := common_domain f p
  obtain ⟨S,gen⟩ := choose_generators f hf hK
  obtain ⟨T,tar⟩ := choose_generators p hp hK
  have cG := graph_connected gen one sym covG
  have cH := graph_connected tar one sym covH
  have coverG : ∀ l : L, ∃ x : G, (f x)⁻¹*l ∈ K := by
    intro l
    obtain ⟨x,hx⟩ := covG l
    exact ⟨x,interior_subset hx⟩
  have coverH : ∀ l : L, ∃ y : H, (p y)⁻¹*l ∈ K := by
    intro l
    obtain ⟨y,hy⟩ := covH l
    exact ⟨y,interior_subset hy⟩
  choose F hF using fun x => coverH (f x)
  choose R hR using fun y => coverG (p y)
  have Fbound := lipschitz_on_graph cG cH F 2 (lift_edge gen tar sym coverH cH F hF)
  have Rbound := lipschitz_on_graph cH cG R 2 (lift_edge tar gen sym coverG cG R hR)
  have nearG : ∀ x : G, (wordGraph S).dist x (R (F x)) ≤ 1 := by
    intro x
    have e : (f x)⁻¹*p (F x) ∈ K := by simpa using sym _ (hF x)
    exact step_dist (same_patch gen (interior_subset one) sym e (hR _))
  have nearH : ∀ y : H, (wordGraph T).dist y (F (R y)) ≤ 1 := by
    intro y
    have e : (p y)⁻¹*f (R y) ∈ K := by simpa using sym _ (hR y)
    exact step_dist (same_patch tar (interior_subset one) sym e (hF _))
  refine ⟨S,T,cG,cH,F,?_,fun y => ⟨R y, by exact_mod_cast nearH y⟩⟩
  intro x y
  have last : (wordGraph S).dist (R (F y)) y ≤ 1 := by rw [dist_comm]; exact nearG y
  have lower : (wordGraph S).dist x y ≤ 1 + (2 * (wordGraph T).dist (F x) (F y) + 1) :=
    cG.dist_triangle.trans (add_le_add (nearG x)
      (cG.dist_triangle.trans (add_le_add (Rbound _ _) last)))
  have lower' : ((wordGraph S).dist x y : ℝ) ≤
      1 + (2 * ((wordGraph T).dist (F x) (F y) : ℝ) + 1) := by exact_mod_cast lower
  exact ⟨by linarith, by exact_mod_cast Fbound x y⟩

theorem malcev_implies_qi (h : CommonMalcevCompletion G H) : QuasiIsometric G H := by
  obtain ⟨d,ops,hL,_,hg,hh⟩ := h
  let L := EuclideanSpace ℝ (Fin d)
  let : Group L := ops
  let : LieGroup (modelWithCornersSelf ℝ L) ∞ L := hL
  let : IsTopologicalGroup L := topologicalGroup_of_lieGroup (modelWithCornersSelf ℝ L) ∞
  obtain ⟨S,T,cG,cH,F,hF,dense⟩ := uniform_lattices hg hh
  refine ⟨S,T,cG,cH,F,2,1,by norm_num,by norm_num,?_,dense⟩
  intro x y
  exact ⟨(hF x y).1, (hF x y).2.trans (by linarith)⟩


section Differences

lemma left_bound {S : Finset G} (conn : (wordGraph S).Connected) (x s : G) :
    (wordGraph S).dist x (x*s) ≤ (wordGraph S).dist 1 s := by
  have adj : ∀ {a b}, (wordGraph S).Adj a b →
      (wordGraph S).dist (x*a) (x*b) ≤ 1 := by
    intro a b h
    apply step_dist
    left
    refine ⟨fun h' => h.1 (mul_left_cancel h'),?_⟩
    simpa [mul_assoc] using h.2
  simpa using lipschitz_on_graph conn conn (fun g => x*g) 1 adj 1 s

/-- Bounded differences on a word graph range over a finite set. -/
lemma ball_finite (S : Finset G) (m : ℕ) :
    ∃ A : Set G, A.Finite ∧ ∀ {x y : G} (p : (wordGraph S).Walk x y),
      p.length ≤ m → x⁻¹*y ∈ A := by
  induction m with
  | zero =>
    refine ⟨{1},finite_singleton _,?_⟩
    intro x y p hp
    cases p with
    | nil => simp
    | cons h q => simp at hp
  | succ m ih =>
    obtain ⟨A,hA,hp⟩ := ih
    let U : Set G := (S : Set G) ∪ (fun s : G => s⁻¹) '' (S : Set G)
    have hU : U.Finite := S.finite_toSet.union (S.finite_toSet.image _)
    refine ⟨insert 1 (U * A), (hU.mul hA).insert _,?_⟩
    intro x y p h
    cases p with
    | nil => simp
    | @cons x z y h' q =>
      rw [Walk.length_cons] at h
      have hx : x⁻¹*z ∈ U := by
        rcases h'.2 with h' | h'
        · exact Or.inl h'
        · exact Or.inr ⟨_,h',by simp⟩
      exact mem_insert_of_mem _ (Set.mem_mul.mpr
        ⟨_,hx,_,hp q (Nat.le_of_succ_le_succ h),by group⟩)

lemma finite_diff {S : Finset G} (conn : (wordGraph S).Connected) {I : Type*}
    (a b : I → G) (C : ℝ) (bound : ∀ i, ((wordGraph S).dist (a i) (b i) : ℝ) ≤ C) :
    (range fun i => (a i)⁻¹ * b i).Finite := by
  obtain ⟨m,hm⟩ := exists_nat_gt C
  obtain ⟨A,hA,inside⟩ := ball_finite S m
  apply hA.subset
  rintro _ ⟨i,rfl⟩
  obtain ⟨p,hp⟩ := conn.exists_walk_length_eq_dist (a i) (b i)
  exact inside p (hp.trans_le (Nat.cast_le.mp ((bound i).trans hm.le)))

/-- Neither map is required to be a homomorphism. -/
lemma finite_increments (q : QuasiIsometric G H) :
    ∃ (F : G → H) (R : H → G),
      (∀ s : G, (range fun x : G => (F x)⁻¹ * F (x*s)).Finite) ∧
      (∀ t : H, (range fun y : H => (R y)⁻¹ * R (y*t)).Finite) ∧
      (range fun x : G => x⁻¹ * R (F x)).Finite ∧
      (range fun y : H => y⁻¹ * F (R y)).Finite := by
  obtain ⟨S,T,cG,cH,F,A,B,hA,_,both,dense⟩ := q
  choose R hR using dense
  have ha : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have reverse : ∀ x y : G, ((wordGraph S).dist x y : ℝ) ≤
      (((wordGraph T).dist (F x) (F y) : ℝ) + B)*A := by
    intro x y
    apply (div_le_iff₀ ha).mp
    linarith [(both x y).1]
  have tri : ∀ x y z : H, ((wordGraph T).dist x z : ℝ) ≤
      ((wordGraph T).dist x y : ℝ) + ((wordGraph T).dist y z : ℝ) := by
    intro x y z
    exact_mod_cast cH.dist_triangle (u := x) (v := y) (w := z)
  refine ⟨F,R,?_,?_,?_,?_⟩
  · intro s
    apply finite_diff cH F (fun x => F (x*s)) (A * ((wordGraph S).dist 1 s : ℝ) + B)
    intro x
    exact (both _ _).2.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (left_bound cG x s)) ha.le) _)
  · intro t
    apply finite_diff cG R (fun y => R (y*t)) ((((wordGraph T).dist 1 t : ℝ) + 3*B)*A)
    intro y
    refine (reverse _ _).trans (mul_le_mul_of_nonneg_right ?_ ha.le)
    have h : ((wordGraph T).dist y (y*t) : ℝ) ≤ (wordGraph T).dist 1 t :=
      Nat.cast_le.mpr (left_bound cH y t)
    have h' := hR y
    rw [dist_comm] at h'
    linarith [tri (F (R y)) y (F (R (y*t))),tri y (y*t) (F (R (y*t))), hR (y*t)]
  · apply finite_diff cG id (fun x => R (F x)) ((B+B)*A)
    intro x
    exact (reverse x _).trans (mul_le_mul_of_nonneg_right (add_le_add_left (hR _) _) ha.le)
  · exact finite_diff cH id (fun y => F (R y)) B hR

lemma transport_increments {G' : Type*} {H' : Type*} [Group G'] [Group H']
    (a : G ≃* G') (b : H ≃* H') (F : G → H)
    (h : ∀ s : G, (range fun x : G => (F x)⁻¹ * F (x*s)).Finite) (s : G') :
    (range fun x : G' => (b (F (a.symm x)))⁻¹ * b (F (a.symm (x*s)))).Finite := by
  apply ((h (a.symm s)).image b).subset
  rintro _ ⟨x,rfl⟩
  exact ⟨_,⟨a.symm x,rfl⟩,by simp⟩

lemma transport_error {G' : Type*} [Group G'] (a : G ≃* G') (F : G → G)
    (h : (range fun x : G => x⁻¹ * F x).Finite) :
    (range fun x : G' => x⁻¹ * a (F (a.symm x))).Finite := by
  apply (h.image a).subset
  rintro _ ⟨x,rfl⟩
  exact ⟨_,⟨a.symm x,rfl⟩,by simp⟩

end Differences

section Transfer

/-- A finitely generated group in any universe has a small copy. -/
lemma obtain_lattice [Group.FG G] [Group.IsNilpotent G] [IsMulTorsionFree G]
    (h₁ : H1) :
    ∃ (d : ℕ) (operations : Group (EuclideanSpace ℝ (Fin d))),
      let N := EuclideanSpace ℝ (Fin d)
      letI : Group N := operations
      LieGroup (modelWithCornersSelf ℝ N) ∞ N ∧ Group.IsNilpotent N ∧
        HasUniformLatticeEmbedding G N := by
  obtain ⟨α,_,φ,hφ⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp
    (inferInstance : Group.FG G)
  let : Small.{0} G := small_of_surjective hφ
  let e : Shrink.{0} G ≃* G := Shrink.mulEquiv
  let : Group.FG (Shrink.{0} G) := Group.fg_of_surjective
    (f := e.symm.toMonoidHom) e.symm.surjective
  let : Group.IsNilpotent (Shrink.{0} G) := (Group.isNilpotent_congr e).mpr inferInstance
  let : IsMulTorsionFree (Shrink.{0} G) :=
    Function.Injective.isMulTorsionFree e.toMonoidHom e.injective
  obtain ⟨d,ops,hN,hn,f,hf,df,cf⟩ := h₁ (Shrink.{0} G)
  let N := EuclideanSpace ℝ (Fin d)
  let : Group N := ops
  have he : (f.comp e.symm.toMonoidHom).range = f.range := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr e.symm.surjective,
      ← MonoidHom.range_eq_map]
  refine ⟨d,ops,hN,hn,f.comp e.symm.toMonoidHom,hf.comp e.symm.injective,?_,?_⟩
  · rw [he]
    exact df
  · rw [he]
    exact cf

/-- Transport a uniform lattice without any normality assumption. -/
lemma transfer_lattice {N : Type*} [Group N] [TopologicalSpace N]
    [IsTopologicalGroup N] [LocallyCompactSpace N] [TopologicalSpace L]
    (e : N ≃ₜ* L) (h : HasUniformLatticeEmbedding G N) :
    HasUniformLatticeEmbedding G L := by
  obtain ⟨f,hf,hd,hc⟩ := h
  let g := e.toMulEquiv.toMonoidHom.comp f
  refine ⟨g,e.injective.comp hf,?_,?_⟩
  · have eq : (g.range : Set L) = e '' (f.range : Set N) := by
      ext y
      change (∃ x, e (f x) = y) ↔ ∃ z, (∃ x, f x = z) ∧ e z = y
      constructor
      · rintro ⟨x,rfl⟩
        exact ⟨_,⟨x,rfl⟩,rfl⟩
      · rintro ⟨_,⟨x,rfl⟩,rfl⟩
        exact ⟨x,rfl⟩
    have d : IsDiscrete (f.range : Set N) := isDiscrete_iff_discreteTopology.mpr hd
    apply (isDiscrete_iff_discreteTopology (s := (g.range : Set L))).mp
    rw [eq]
    exact d.image e.toHomeomorph.isEmbedding.isInducing
  · obtain ⟨C,hC,cover⟩ := compact_domain f
    apply isCompact_univ_iff.mp
    apply ((hC.inv.image e.continuous).image
      (QuotientGroup.continuous_mk (N := g.range))).of_isClosed_subset isClosed_univ
    intro z _
    obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨x,hx⟩ := cover (e.symm y)⁻¹
    refine ⟨y * e (f x), ⟨e.symm y * f x, ?_, ?_⟩,
      QuotientGroup.mk_mul_of_mem y (show e (f x) ∈ g.range from ⟨x,rfl⟩)⟩
    · simpa [Set.mem_inv] using hx
    · change e (e.symm y * f x) = y * e (f x)
      rw [map_mul, e.apply_symm_apply]

end Transfer

theorem main : H1 → H2 → type_of% @OMA.S_mo_233002.main := by
  intro h₁ h₂ G H _ _ _ _ _ _ _ _
  refine ⟨fun q => ?_,malcev_implies_qi⟩
  obtain ⟨F,R,hF,hR,hRF,hFR⟩ := finite_increments q
  obtain ⟨d,op,hN,hn,f,hf,df,cf⟩ := obtain_lattice (G := G) h₁
  obtain ⟨e,op',hL,hl,p,hp,dp,cp⟩ := obtain_lattice (G := H) h₁
  let N := EuclideanSpace ℝ (Fin d)
  let L := EuclideanSpace ℝ (Fin e)
  let : Group N := op
  let : Group L := op'
  let : LieGroup (modelWithCornersSelf ℝ N) ∞ N := hN
  let : IsTopologicalGroup N := topologicalGroup_of_lieGroup (modelWithCornersSelf ℝ N) ∞
  let a := MonoidHom.ofInjective hf
  let b := MonoidHom.ofInjective hp
  let F' := fun x => b (F (a.symm x))
  let R' := fun y => a (R (b.symm y))
  have rg : (range fun x => x⁻¹ * R' (F' x)).Finite := by
    simpa [F',R'] using transport_error a (fun x => R (F x)) hRF
  have rh : (range fun y => y⁻¹ * F' (R' y)).Finite := by
    simpa [F',R'] using transport_error b (fun y => F (R y)) hFR
  obtain ⟨iso⟩ := h₂ d e op op' hN hn hL hl f.range p.range df cf dp cp F' R'
    (transport_increments a b F hF) (transport_increments b a R hR) rg rh
  exact ⟨e,op',hL,hl,transfer_lattice iso ⟨f,hf,df,cf⟩,p,hp,dp,cp⟩

end OMA.R_mo_233002_R1
