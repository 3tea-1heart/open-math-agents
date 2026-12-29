import OMAReductions.R_erdos_1016_R2

section
noncomputable section
namespace Erdos1016
abbrev F₂ := ZMod 2
abbrev EdgeWord (E : Type*) := E → F₂
namespace Parity
variable {E V : Type*} [Fintype E] [Fintype V]
abbrev BoundaryMap := EdgeWord E →ₗ[F₂] (V → F₂)
def Fiber (boundary : BoundaryMap (E := E) (V := V)) (t : V → F₂) :=
  {x : EdgeWord E // boundary x = t}
instance fiberFinite (boundary : BoundaryMap (E := E) (V := V)) (t : V → F₂) :
    Finite (Fiber boundary t) := by
  unfold Fiber
  infer_instance
noncomputable instance fiberFintype
    (boundary : BoundaryMap (E := E) (V := V)) (t : V → F₂) :
    Fintype (Fiber boundary t) := Fintype.ofFinite _
def fiberEquivKernel (boundary : BoundaryMap (E := E) (V := V))
    {t : V → F₂} (x₀ : Fiber boundary t) : Fiber boundary t ≃ LinearMap.ker boundary where
  toFun x := ⟨x.1 - x₀.1, by
    change boundary (x.1 - x₀.1) = 0
    rw [map_sub, x.2, x₀.2, sub_self]⟩
  invFun z := ⟨(z.1 : EdgeWord E) + x₀.1, by
    have hz : boundary (z.1 : EdgeWord E) = 0 := z.2
    rw [map_add, hz, x₀.2, zero_add]⟩
  left_inv x := by
    apply Subtype.ext
    exact sub_add_cancel x.1 x₀.1
  right_inv z := by
    apply Subtype.ext
    exact add_sub_cancel_right (z.1 : EdgeWord E) x₀.1
theorem fiber_natCard (boundary : BoundaryMap (E := E) (V := V))
    {t : V → F₂} (x₀ : Fiber boundary t) :
    Nat.card (Fiber boundary t) = 2 ^ Module.finrank F₂ (LinearMap.ker boundary) := by
  rw [Nat.card_congr (fiberEquivKernel boundary x₀)]
  have h := Module.natCard_eq_pow_finrank
    (K := F₂) (V := LinearMap.ker boundary)
  simpa [F₂, Nat.card_eq_fintype_card] using h
end Parity
end Erdos1016
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016
structure PhysicalGraph where
  vertexCount : ℕ
  edgeCount : ℕ
  src : Fin edgeCount → Fin vertexCount
  dst : Fin edgeCount → Fin vertexCount
  noLoops : ∀ e, src e ≠ dst e
  simple : ∀ e f,
    ((src e = src f ∧ dst e = dst f) ∨
     (src e = dst f ∧ dst e = src f)) → e = f
namespace PhysicalGraph
abbrev Vertex (G : PhysicalGraph) := Fin G.vertexCount
abbrev Edge (G : PhysicalGraph) := Fin G.edgeCount
abbrev Word (G : PhysicalGraph) := EdgeWord G.Edge
abbrev Demand (G : PhysicalGraph) := G.Vertex → F₂
def incident (G : PhysicalGraph) (e : G.Edge) (v : G.Vertex) : Prop :=
  G.src e = v ∨ G.dst e = v
def boundary (G : PhysicalGraph) : G.Word →ₗ[F₂] G.Demand where
  toFun x v := ∑ e,
    ((if G.src e = v then x e else 0) +
     (if G.dst e = v then x e else 0))
  map_add' x y := by
    funext v
    change (∑ e, ((if G.src e = v then x e + y e else 0) +
      (if G.dst e = v then x e + y e else 0))) = _ + _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hs : G.src e = v <;> by_cases ht : G.dst e = v <;>
      simp [hs, ht] <;> ring
  map_smul' a x := by
    funext v
    change (∑ e, ((if G.src e = v then a * x e else 0) +
      (if G.dst e = v then a * x e else 0))) =
      a * ∑ e, ((if G.src e = v then x e else 0) +
      (if G.dst e = v then x e else 0))
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hs : G.src e = v <;> by_cases ht : G.dst e = v <;>
      simp [hs, ht] <;> ring
abbrev CycleSpace (G : PhysicalGraph) := LinearMap.ker G.boundary
def cycleRank (G : PhysicalGraph) : ℕ :=
  Module.finrank F₂ G.CycleSpace
noncomputable instance cycleSpaceFintype (G : PhysicalGraph) :
    Fintype G.CycleSpace := Fintype.ofFinite _
abbrev TJoin (G : PhysicalGraph) (t : G.Demand) :=
  Parity.Fiber G.boundary t
def selectedGraph (G : PhysicalGraph) (x : G.Word) : SimpleGraph G.Vertex where
  Adj u v := ∃ e, x e ≠ 0 ∧
    ((G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u))
  symm := by
    constructor
    intro u v h
    rcases h with ⟨e, hx, h | h⟩
    · exact ⟨e, hx, Or.inr h⟩
    · exact ⟨e, hx, Or.inl h⟩
  loopless := by
    constructor
    intro v h
    rcases h with ⟨e, _, h | h⟩
    · exact G.noLoops e (h.1.trans h.2.symm)
    · exact G.noLoops e (h.1.trans h.2.symm)
def toSimpleGraph (G : PhysicalGraph) : SimpleGraph G.Vertex :=
  G.selectedGraph (fun _ => 1)
def IsConnected (G : PhysicalGraph) : Prop := G.toSimpleGraph.Connected
def IsForest (G : PhysicalGraph) (x : G.Word) : Prop :=
  (G.selectedGraph x).IsAcyclic
def edgeSupport (G : PhysicalGraph) (x : G.Word) : Finset G.Edge := by
  classical
  exact Finset.univ.filter fun e => x e ≠ 0
def wordLength (G : PhysicalGraph) (x : G.Word) : ℕ :=
  (G.edgeSupport x).card
def usedVertices (G : PhysicalGraph) (x : G.Word) : Finset G.Vertex := by
  classical
  exact Finset.univ.filter fun v => ∃ e, x e ≠ 0 ∧ G.incident e v
def selectedDegree (G : PhysicalGraph) (x : G.Word) (v : G.Vertex) : ℕ := by
  classical
  exact (Finset.univ.filter fun e => x e ≠ 0 ∧ G.incident e v).card
def degree (G : PhysicalGraph) (v : G.Vertex) : ℕ :=
  G.selectedDegree (fun _ => 1) v
def IsCycleWord (G : PhysicalGraph) (x : G.Word) : Prop :=
  x ≠ 0 ∧ G.boundary x = 0 ∧
  ((G.selectedGraph x).induce (↑(G.usedVertices x) : Set G.Vertex)).Connected ∧
  ∀ v ∈ G.usedVertices x, G.selectedDegree x v = 2
def CycleWord (G : PhysicalGraph) := {x : G.Word // G.IsCycleWord x}
noncomputable instance cycleWordFintype (G : PhysicalGraph) :
    Fintype G.CycleWord := by
  classical
  unfold CycleWord
  exact Fintype.ofFinite _
lemma cycleSpace_card (G : PhysicalGraph) :
    Fintype.card G.CycleSpace = 2 ^ G.cycleRank := by
  have h := Module.card_eq_pow_finrank (K := F₂) (V := G.CycleSpace)
  simpa [F₂, cycleRank] using h
@[simp] lemma wordLength_zero (G : PhysicalGraph) : G.wordLength 0 = 0 := by
  simp [wordLength, edgeSupport]
end PhysicalGraph
end Erdos1016
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.SafeCore
local instance instSafeCoreCutsPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (G : PhysicalGraph)
theorem degree_eq_endpoint_sum (v : G.Vertex) :
    G.degree v = ∑ e, ((if G.src e = v then 1 else 0) +
      (if G.dst e = v then 1 else 0)) := by
  have hp (e : G.Edge) :
      (if G.incident e v then 1 else 0) =
        (if G.src e = v then 1 else 0) + (if G.dst e = v then 1 else 0) := by
    by_cases hs : G.src e = v <;> by_cases hd : G.dst e = v
    · exact False.elim (G.noLoops e (hs.trans hd.symm))
    · simp [PhysicalGraph.incident, hs, hd]
    · simp [PhysicalGraph.incident, hs, hd]
    · simp [PhysicalGraph.incident, hs, hd]
  simp only [PhysicalGraph.degree, PhysicalGraph.selectedDegree,
    one_ne_zero, true_and, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_congr rfl fun e _ => by simpa [one_ne_zero] using hp e
end Erdos1016.SafeCore
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.BoundaryDecay
local instance cycleGeometryDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable {G : PhysicalGraph}
@[simp] theorem mem_usedVertices (x : G.Word) (v : G.Vertex) :
    v ∈ G.usedVertices x ↔ ∃ e, x e ≠ 0 ∧ G.incident e v := by
  simp [PhysicalGraph.usedVertices]
theorem src_mem_used_of_ne_zero (x : G.Word) (e : G.Edge) (he : x e ≠ 0) :
    G.src e ∈ G.usedVertices x :=
  (mem_usedVertices x _).2 ⟨e, he, Or.inl rfl⟩
theorem dst_mem_used_of_ne_zero (x : G.Word) (e : G.Edge) (he : x e ≠ 0) :
    G.dst e ∈ G.usedVertices x :=
  (mem_usedVertices x _).2 ⟨e, he, Or.inr rfl⟩
theorem usedVertices_nonempty_of_ne_zero (x : G.Word) (hx : x ≠ 0) :
    (G.usedVertices x).Nonempty := by
  have he : ∃ e, x e ≠ 0 := by
    by_contra h
    push_neg at h
    exact hx (funext h)
  obtain ⟨e, he⟩ := he
  exact ⟨G.src e, src_mem_used_of_ne_zero x e he⟩
theorem selectedDegree_zero_of_not_used (x : G.Word) (v : G.Vertex)
    (hv : v ∉ G.usedVertices x) : G.selectedDegree x v = 0 := by
  unfold PhysicalGraph.selectedDegree
  apply Finset.card_eq_zero.2
  apply Finset.eq_empty_iff_forall_notMem.2
  intro e he
  obtain ⟨_, hne, hi⟩ := Finset.mem_filter.1 he
  exact hv ((mem_usedVertices x v).2 ⟨e, hne, hi⟩)
theorem sum_selectedDegree (x : G.Word) :
    (∑ v, G.selectedDegree x v) = 2 * G.wordLength x := by
  have hpoint (v : G.Vertex) (e : G.Edge) :
      (if x e ≠ 0 ∧ G.incident e v then (1 : ℕ) else 0) =
        (if x e ≠ 0 then
          (if G.src e = v then 1 else 0) +
          (if G.dst e = v then 1 else 0) else 0) := by
    by_cases hx : x e = 0 <;> by_cases hs : G.src e = v <;>
      by_cases hd : G.dst e = v
    all_goals try simp [hx, hs, hd, PhysicalGraph.incident]
    all_goals exact False.elim (G.noLoops e (hs.trans hd.symm))
  have hdegree (v : G.Vertex) :
      G.selectedDegree x v = ∑ e, if x e ≠ 0 then
        (if G.src e = v then 1 else 0) +
        (if G.dst e = v then 1 else 0) else 0 := by
    simp only [PhysicalGraph.selectedDegree, Finset.card_eq_sum_ones,
      Finset.sum_filter]
    exact Finset.sum_congr rfl fun e _ => hpoint v e
  simp_rw [hdegree]
  rw [Finset.sum_comm]
  calc
    (∑ e, ∑ v, if x e ≠ 0 then
        (if G.src e = v then 1 else 0) +
        (if G.dst e = v then 1 else 0) else 0) =
        ∑ e, if x e ≠ 0 then 2 else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases hx : x e = 0
      · simp [hx]
      · simp [hx, Finset.sum_add_distrib, eq_comm]
    _ = 2 * G.wordLength x := by
      have hcount : (∑ e, if x e ≠ 0 then (1 : ℕ) else 0) =
          G.wordLength x := by
        unfold PhysicalGraph.wordLength PhysicalGraph.edgeSupport
        rw [Finset.card_filter]
      calc
        (∑ e, if x e ≠ 0 then 2 else 0) =
            ∑ e, 2 * (if x e ≠ 0 then (1 : ℕ) else 0) := by
          apply Finset.sum_congr rfl
          intro e _
          split <;> simp
        _ = 2 * ∑ e, if x e ≠ 0 then (1 : ℕ) else 0 := by
          symm
          exact Finset.mul_sum Finset.univ (fun e : G.Edge =>
            if x e ≠ 0 then (1 : ℕ) else 0) 2
        _ = 2 * G.wordLength x := by rw [hcount]
namespace Cycle
abbrev vertices (C : G.CycleWord) := G.usedVertices C.1
abbrev edges (C : G.CycleWord) := G.edgeSupport C.1
abbrev length (C : G.CycleWord) := G.wordLength C.1
def seed (C : G.CycleWord) : G.CycleSpace := ⟨C.1, C.2.2.1⟩
theorem length_eq_vertices_card (C : G.CycleWord) : length C = (vertices C).card := by
  have hsum := sum_selectedDegree C.1
  have hdegree (v : G.Vertex) : G.selectedDegree C.1 v =
      if v ∈ vertices C then 2 else 0 := by
    by_cases hv : v ∈ vertices C
    · simp only [if_pos hv]
      exact C.2.2.2.2 v hv
    · simp only [if_neg hv]
      exact selectedDegree_zero_of_not_used C.1 v hv
  simp_rw [hdegree] at hsum
  have hcard : (∑ v : G.Vertex, if v ∈ vertices C then (2 : ℕ) else 0) =
      2 * (vertices C).card := by
    have hfilter : Finset.univ.filter (fun v : G.Vertex => v ∈ vertices C) =
        vertices C := by
      ext v
      simp
    calc
      (∑ v : G.Vertex, if v ∈ vertices C then (2 : ℕ) else 0) =
          ∑ v ∈ Finset.univ.filter (fun v : G.Vertex => v ∈ vertices C), (2 : ℕ) := by
        exact (Finset.sum_filter (s := Finset.univ)
          (p := fun v : G.Vertex => v ∈ vertices C) (f := fun _ => (2 : ℕ))).symm
      _ = 2 * (vertices C).card := by rw [hfilter]; simp [Nat.mul_comm]
  rw [hcard] at hsum
  change 2 * (vertices C).card = 2 * length C at hsum
  omega
end Cycle
end Erdos1016.BoundaryDecay
end
end
section
noncomputable section
namespace Erdos1016.CycleSupply
open BoundaryDecay
variable (G : PhysicalGraph)
def shortCycles (U : Finset G.Vertex) (D : ℕ) : Finset G.CycleWord :=
  by
    classical
    exact Finset.univ.filter fun C =>
      Cycle.vertices C ⊆ U ∧ BoundaryDecay.Cycle.length C ≤ D
@[simp] theorem mem_shortCycles (U : Finset G.Vertex) (D : ℕ) (C : G.CycleWord) :
    C ∈ shortCycles G U D ↔
      Cycle.vertices C ⊆ U ∧ BoundaryDecay.Cycle.length C ≤ D := by
  simp [shortCycles]
end Erdos1016.CycleSupply
end
end
section
noncomputable section
namespace Erdos1016.Nonbacktracking.ShortWalks
local instance shortWalksDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable {V : Type*} {G : SimpleGraph V}
def GirthGreater (G : SimpleGraph V) (D : ℕ) : Prop :=
  ∀ (u : V) (p : G.Walk u u), p.IsCycle → D < p.length
def Reduced : {u v : V} → G.Walk u v → Prop
  | _, _, .nil => True
  | u, _, .cons _ p => Reduced p ∧ (¬p.Nil → p.getVert 1 ≠ u)
@[simp] theorem reduced_nil (u : V) : Reduced (G := G) (.nil : G.Walk u u) := trivial
@[simp] theorem reduced_cons {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    Reduced (.cons h p) ↔ Reduced p ∧ (¬p.Nil → p.getVert 1 ≠ u) := Iff.rfl
@[simp] theorem reduced_copy {u v u' v' : V} (p : G.Walk u v)
    (hu : u = u') (hv : v = v') : Reduced (p.copy hu hv) ↔ Reduced p := by
  subst u'
  subst v'
  rfl
@[simp] theorem snd_copy {u v u' v' : V} (p : G.Walk u v)
    (hu : u = u') (hv : v = v') : (p.copy hu hv).snd = p.snd := by
  subst u'
  subst v'
  rfl
@[simp] theorem mapLe_nil_iff {H : SimpleGraph V} (h : G ≤ H)
    {u v : V} (p : G.Walk u v) : (p.mapLe h).Nil ↔ p.Nil := by
  cases p <;> simp [SimpleGraph.Walk.mapLe, SimpleGraph.Walk.map]
@[simp] theorem mapLe_snd_eq {H : SimpleGraph V} (h : G ≤ H)
    {u v : V} (p : G.Walk u v) : (p.mapLe h).snd = p.snd := by
  cases p <;> simp [SimpleGraph.Walk.mapLe, SimpleGraph.Walk.snd]
@[simp] theorem mapLe_getVert {H : SimpleGraph V} (h : G ≤ H)
    {u v : V} (p : G.Walk u v) (n : ℕ) : (p.mapLe h).getVert n = p.getVert n := by
  induction p generalizing n with
  | nil => simp
  | @cons u v w huv p ih => cases n <;> simp [ih]
@[simp] theorem reduced_mapLe {H : SimpleGraph V} (h : G ≤ H)
    {u v : V} (p : G.Walk u v) : Reduced (p.mapLe h) ↔ Reduced p := by
  induction p with
  | nil => rfl
  | @cons u v w hab p ih =>
      change (Reduced (p.mapLe h) ∧ (¬(p.mapLe h).Nil → (p.mapLe h).getVert 1 ≠ u)) ↔
        (Reduced p ∧ (¬p.Nil → p.getVert 1 ≠ u))
      rw [ih, mapLe_nil_iff, mapLe_getVert]
theorem reduced_isPath_of_acyclic (hG : G.IsAcyclic)
    {u v : V} (p : G.Walk u v) (hp : Reduced p) : p.IsPath := by
  classical
  induction p with
  | nil => exact SimpleGraph.Walk.IsPath.nil
  | @cons u v w huv p ih =>
      obtain ⟨hp, hreturn⟩ := hp
      have hpPath := ih hp
      apply (SimpleGraph.Walk.cons_isPath_iff huv p).2
      refine ⟨hpPath, ?_⟩
      intro hu
      let q := p.takeUntil u hu
      have hq : q.IsPath := hpPath.takeUntil hu
      have he : (.cons huv.symm .nil : G.Walk v u).IsPath := by
        simp [SimpleGraph.Walk.cons_isPath_iff, huv.ne, Ne.symm huv.ne]
      have heq : q = (.cons huv.symm .nil : G.Walk v u) :=
        congrArg Subtype.val (hG.path_unique ⟨q, hq⟩ ⟨_, he⟩)
      have hlen : 1 ≤ p.length := by
        have h := p.length_takeUntil_le hu
        change q.length ≤ p.length at h
        rw [heq] at h
        simpa using h
      have hnot : ¬p.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.2 (by omega)
      have hlenq : q.length = 1 := by rw [heq]; simp
      have hfirst : p.getVert 1 = u := by
        have ht := p.getVert_takeUntil hu (by omega : 1 ≤ q.length)
        change q.getVert 1 = p.getVert 1 at ht
        rw [heq] at ht
        simpa using ht.symm
      exact hreturn hnot hfirst
section EdgeSpan
variable [DecidableEq V]
def edgeSpan (G : SimpleGraph V) (S : Finset (Sym2 V)) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ s(u, v) ∈ S
  symm := by
    constructor
    intro u v h
    exact ⟨h.1.symm, by simpa only [Sym2.eq_swap] using h.2⟩
  loopless := by constructor; intro v h; exact G.loopless.irrefl v h.1
@[simp] theorem edgeSpan_adj (S : Finset (Sym2 V)) (u v : V) :
    (edgeSpan G S).Adj u v ↔ G.Adj u v ∧ s(u, v) ∈ S := Iff.rfl
theorem edgeSpan_le (S : Finset (Sym2 V)) : edgeSpan G S ≤ G :=
  fun _ _ h => h.1
theorem walk_edges_mem_span (S : Finset (Sym2 V))
    {u v : V} (p : (edgeSpan G S).Walk u v) :
    ∀ e ∈ p.edges, e ∈ S := by
  induction p with
  | nil => simp
  | cons h p ih =>
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact h.2
      · exact ih e he
theorem edgeSpan_acyclic (D : ℕ) (hg : GirthGreater G D)
    (S : Finset (Sym2 V)) (hS : S.card ≤ D) :
    (edgeSpan G S).IsAcyclic := by
  intro u p hp
  let q := p.mapLe (edgeSpan_le (G := G) S)
  have hq : q.IsCycle := hp.mapLe _
  have hlen : p.length ≤ S.card := by
    have he : p.edges.toFinset ⊆ S := by
      intro e he
      exact walk_edges_mem_span S p e (List.mem_toFinset.1 he)
    have hc := Finset.card_le_card he
    rw [List.toFinset_card_of_nodup hp.1.1.edges_nodup,
      SimpleGraph.Walk.length_edges] at hc
    exact hc
  have hlong := hg u q hq
  have hlength : q.length = p.length := by simp [q]
  omega
def restrictWalk (S : Finset (Sym2 V)) :
    {u v : V} → (p : G.Walk u v) →
      (∀ e ∈ p.edges, e ∈ S) → (edgeSpan G S).Walk u v
  | _, _, .nil, _ => .nil
  | _, _, .cons h p, hs =>
      .cons ⟨h, hs _ (by simp)⟩
        (restrictWalk S p (fun e he => hs e (by simp [he])))
@[simp] theorem restrictWalk_mapLe (S : Finset (Sym2 V))
    {u v : V} (p : G.Walk u v) :
    ∀ (hs : ∀ e ∈ p.edges, e ∈ S),
      (restrictWalk S p hs).mapLe (edgeSpan_le S) = p := by
  induction p with
  | nil => intro hs; rfl
  | cons h p ih =>
      intro hs
      simp only [restrictWalk, SimpleGraph.Walk.mapLe, SimpleGraph.Walk.map]
      congr 1
      exact ih _
theorem reduced_restrictWalk (S : Finset (Sym2 V))
    {u v : V} (p : G.Walk u v) (hs : ∀ e ∈ p.edges, e ∈ S)
    (hp : Reduced p) : Reduced (restrictWalk S p hs) := by
  apply (reduced_mapLe (edgeSpan_le S) _).1
  simpa only [restrictWalk_mapLe] using hp
theorem reduced_isPath_of_girth (D : ℕ) (hg : GirthGreater G D)
    {u v : V} (p : G.Walk u v) (hp : Reduced p) (hlen : p.length ≤ D) :
    p.IsPath := by
  let S := p.edges.toFinset
  have hs : ∀ e ∈ p.edges, e ∈ S := by intro e he; exact List.mem_toFinset.2 he
  have hS : S.card ≤ D :=
    (List.toFinset_card_le p.edges).trans (by simpa using hlen)
  have hforest := edgeSpan_acyclic D hg S hS
  have hpath := reduced_isPath_of_acyclic hforest (restrictWalk S p hs)
    (reduced_restrictWalk S p hs hp)
  have hmap := hpath.mapLe (edgeSpan_le S)
  simpa only [restrictWalk_mapLe] using hmap
theorem reduced_walk_unique_of_girth (D : ℕ) (hg : GirthGreater G D)
    {u v : V} (p q : G.Walk u v) (hp : Reduced p) (hq : Reduced q)
    (hlen : p.length + q.length ≤ D) : p = q := by
  let S := p.edges.toFinset ∪ q.edges.toFinset
  have hpS : ∀ e ∈ p.edges, e ∈ S := by
    intro e he
    exact Finset.mem_union_left _ (List.mem_toFinset.2 he)
  have hqS : ∀ e ∈ q.edges, e ∈ S := by
    intro e he
    exact Finset.mem_union_right _ (List.mem_toFinset.2 he)
  have hS : S.card ≤ D := by
    calc
      _ ≤ p.edges.toFinset.card + q.edges.toFinset.card := Finset.card_union_le _ _
      _ ≤ p.edges.length + q.edges.length :=
        Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)
      _ ≤ D := by simpa using hlen
  have hforest := edgeSpan_acyclic D hg S hS
  let p' := restrictWalk S p hpS
  let q' := restrictWalk S q hqS
  have hp' : p'.IsPath := reduced_isPath_of_acyclic hforest p'
    (reduced_restrictWalk S p hpS hp)
  have hq' : q'.IsPath := reduced_isPath_of_acyclic hforest q'
    (reduced_restrictWalk S q hqS hq)
  have heq : p' = q' := congrArg Subtype.val (hforest.path_unique ⟨p', hp'⟩ ⟨q', hq'⟩)
  have hm := congrArg (fun w : (edgeSpan G S).Walk u v =>
    w.mapLe (edgeSpan_le S)) heq
  simpa only [p', q', restrictWalk_mapLe] using hm
end EdgeSpan
end Erdos1016.Nonbacktracking.ShortWalks
end
end
section
noncomputable section
namespace Erdos1016.Nonbacktracking
open scoped BigOperators
open BoundaryDecay
local instance cycleWalkAdapterDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (G : PhysicalGraph)
def physicalPair (e : G.Edge) : Sym2 G.Vertex := s(G.src e, G.dst e)
theorem physicalPair_injective : Function.Injective (physicalPair G) := by
  intro e f h
  exact G.simple e f (Sym2.eq_iff.1 h)
private theorem physicalPair_exists {a : Sym2 G.Vertex}
    (ha : a ∈ G.toSimpleGraph.edgeSet) : ∃ e : G.Edge, physicalPair G e = a := by
  revert ha
  refine Sym2.inductionOn a ?_
  intro u v huv
  rcases huv with ⟨e, _, h | h⟩
  · exact ⟨e, Sym2.eq_iff.2 (Or.inl h)⟩
  · exact ⟨e, Sym2.eq_iff.2 (Or.inr h)⟩
def walkWord {u v : G.Vertex} (p : G.toSimpleGraph.Walk u v) : G.Word :=
  fun e => if physicalPair G e ∈ p.edges then 1 else 0
@[simp] theorem walkWord_nonzero_iff {u v : G.Vertex}
    (p : G.toSimpleGraph.Walk u v) (e : G.Edge) :
    walkWord G p e ≠ 0 ↔ physicalPair G e ∈ p.edges := by
  simp [walkWord]
private theorem pair_mem_edges_iff {u v a b : G.Vertex}
    (p : G.toSimpleGraph.Walk u v) : s(a, b) ∈ p.edges ↔ p.toSubgraph.Adj a b := by
  rw [← p.mem_edges_toSubgraph, SimpleGraph.Subgraph.mem_edgeSet]
theorem walkWord_adj_iff {u v a b : G.Vertex}
    (p : G.toSimpleGraph.Walk u v) :
    (G.selectedGraph (walkWord G p)).Adj a b ↔ p.toSubgraph.Adj a b := by
  constructor
  · rintro ⟨e, he, h | h⟩
    · have hh := (walkWord_nonzero_iff G p e).1 he
      rw [physicalPair, h.1, h.2] at hh
      exact (pair_mem_edges_iff G p).1 hh
    · have hh := (walkWord_nonzero_iff G p e).1 he
      rw [physicalPair, h.1, h.2] at hh
      exact ((pair_mem_edges_iff G p).1 hh).symm
  · intro hab
    rcases p.toSubgraph.adj_sub hab with ⟨e, _, h | h⟩
    · refine ⟨e, (walkWord_nonzero_iff G p e).2 ?_, Or.inl h⟩
      rw [physicalPair, h.1, h.2]
      exact (pair_mem_edges_iff G p).2 hab
    · refine ⟨e, (walkWord_nonzero_iff G p e).2 ?_, Or.inr h⟩
      rw [physicalPair, h.1, h.2]
      exact (pair_mem_edges_iff G p).2 hab.symm
theorem selectedDegree_eq_neighbor_ncard (x : G.Word) (v : G.Vertex) :
    G.selectedDegree x v = ((G.selectedGraph x).neighborSet v).ncard := by
  let F : Finset G.Edge := Finset.univ.filter fun e => x e ≠ 0 ∧ G.incident e v
  let other : G.Edge → G.Vertex := fun e => if G.src e = v then G.dst e else G.src e
  have hends (e : G.Edge) (he : e ∈ F) :
      (G.src e = v ∧ G.dst e = other e) ∨
      (G.src e = other e ∧ G.dst e = v) := by
    have hi : G.incident e v := (Finset.mem_filter.1 he).2.2
    by_cases hs : G.src e = v
    · exact Or.inl ⟨hs, by simp [other, hs]⟩
    · rcases hi with hi | hi
      · exact False.elim (hs hi)
      · exact Or.inr ⟨by simp [other, hs], hi⟩
  let f : {e // e ∈ F} → (G.selectedGraph x).neighborSet v := fun e =>
    ⟨other e.1, e.1, (Finset.mem_filter.1 e.2).2.1, hends e.1 e.2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro e d heq
      have ho : other e.1 = other d.1 := congrArg Subtype.val heq
      apply Subtype.ext
      apply G.simple
      rcases hends e.1 e.2 with he | he <;> rcases hends d.1 d.2 with hd | hd
      · exact Or.inl ⟨he.1.trans hd.1.symm, he.2.trans (ho.trans hd.2.symm)⟩
      · exact Or.inr ⟨he.1.trans hd.2.symm, he.2.trans (ho.trans hd.1.symm)⟩
      · exact Or.inr ⟨he.1.trans (ho.trans hd.2.symm), he.2.trans hd.1.symm⟩
      · exact Or.inl ⟨he.1.trans (ho.trans hd.1.symm), he.2.trans hd.2.symm⟩
    · rintro ⟨w, hw⟩
      rcases hw with ⟨e, hxe, he | he⟩
      · have hmem : e ∈ F := Finset.mem_filter.2
          ⟨Finset.mem_univ _, hxe, Or.inl he.1⟩
        refine ⟨⟨e, hmem⟩, Subtype.ext ?_⟩
        change other e = w
        simp [other, he.1, he.2]
      · have hmem : e ∈ F := Finset.mem_filter.2
          ⟨Finset.mem_univ _, hxe, Or.inr he.2⟩
        refine ⟨⟨e, hmem⟩, Subtype.ext ?_⟩
        have hs : G.src e ≠ v := fun h => G.noLoops e (h.trans he.2.symm)
        change other e = w
        simp only [other, hs]
        exact he.1
  have hcard := Nat.card_congr (Equiv.ofBijective f hf)
  change F.card = Nat.card ((G.selectedGraph x).neighborSet v)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hcard
theorem boundary_eq_selectedDegree_cast (x : G.Word) (v : G.Vertex) :
    G.boundary x v = (G.selectedDegree x v : F₂) := by
  have binary (a : F₂) : a = 0 ∨ a = 1 := by fin_cases a; exact Or.inl rfl; exact Or.inr rfl
  change (∑ e, ((if G.src e = v then x e else 0) +
    (if G.dst e = v then x e else 0))) = _
  unfold PhysicalGraph.selectedDegree
  rw [Finset.card_eq_sum_ones]
  push_cast
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  rcases binary (x e) with hx | hx
  · simp [hx]
  · by_cases hs : G.src e = v <;> by_cases hd : G.dst e = v
    all_goals try simp [hx, hs, hd, PhysicalGraph.incident]
    all_goals exact False.elim (G.noLoops e (hs.trans hd.symm))
theorem used_walkWord_iff {u : G.Vertex} (p : G.toSimpleGraph.Walk u u)
    (hp : p.IsCycle) (v : G.Vertex) :
    v ∈ G.usedVertices (walkWord G p) ↔ v ∈ p.support := by
  constructor
  · intro hv
    obtain ⟨e, he, hi | hi⟩ := (mem_usedVertices _ _).1 hv
    · have hm := (walkWord_nonzero_iff G p e).1 he
      exact hi ▸ p.fst_mem_support_of_mem_edges hm
    · have hm := (walkWord_nonzero_iff G p e).1 he
      exact hi ▸ p.snd_mem_support_of_mem_edges hm
  · intro hv
    have hc := hp.ncard_neighborSet_toSubgraph_eq_two hv
    have hne : (p.toSubgraph.neighborSet v).Nonempty :=
      (Set.ncard_pos (by toFinite_tac)).1 (by rw [hc]; norm_num)
    obtain ⟨w, hw⟩ := hne
    have hs := (walkWord_adj_iff G p).2 hw
    rcases hs with ⟨e, he, hi | hi⟩
    · exact (mem_usedVertices _ _).2 ⟨e, he, Or.inl hi.1⟩
    · exact (mem_usedVertices _ _).2 ⟨e, he, Or.inr hi.2⟩
theorem walkWord_degree_two {u : G.Vertex} (p : G.toSimpleGraph.Walk u u)
    (hp : p.IsCycle) (v : G.Vertex) (hv : v ∈ p.support) :
    G.selectedDegree (walkWord G p) v = 2 := by
  rw [selectedDegree_eq_neighbor_ncard]
  have heq : (G.selectedGraph (walkWord G p)).neighborSet v =
      p.toSubgraph.neighborSet v := by
    ext w
    exact walkWord_adj_iff G p
  rw [heq]
  exact hp.ncard_neighborSet_toSubgraph_eq_two hv
theorem walkWord_isCycleWord {u : G.Vertex} (p : G.toSimpleGraph.Walk u u)
    (hp : p.IsCycle) : G.IsCycleWord (walkWord G p) := by
  have hused : u ∈ G.usedVertices (walkWord G p) :=
    (used_walkWord_iff G p hp u).2 p.start_mem_support
  have hne : walkWord G p ≠ 0 := by
    intro hz
    rw [hz] at hused
    simpa [PhysicalGraph.usedVertices] using hused
  have hboundary : G.boundary (walkWord G p) = 0 := by
    funext v
    rw [boundary_eq_selectedDegree_cast]
    by_cases hv : v ∈ p.support
    · rw [walkWord_degree_two G p hp v hv]
      have htwo : (2 : F₂) = 0 := by decide
      exact htwo
    · have hnot : v ∉ G.usedVertices (walkWord G p) :=
        fun h => hv ((used_walkWord_iff G p hp v).1 h)
      rw [selectedDegree_zero_of_not_used _ _ hnot]
      norm_num
  let f : p.toSubgraph.coe →g
      (G.selectedGraph (walkWord G p)).induce
        (↑(G.usedVertices (walkWord G p)) : Set G.Vertex) := {
    toFun := fun (v : {w : G.Vertex // w ∈ p.toSubgraph.verts}) =>
      (⟨v.1, (used_walkWord_iff G p hp v.1).2
        ((p.mem_verts_toSubgraph).1 v.2)⟩ :
        {w : G.Vertex // w ∈ G.usedVertices (walkWord G p)})
    map_rel' := fun {a b : p.toSubgraph.verts}
        (hab : p.toSubgraph.coe.Adj a b) => by
      change p.toSubgraph.Adj a.1 b.1 at hab
      change (G.selectedGraph (walkWord G p)).Adj a.1 b.1
      exact (walkWord_adj_iff G p).2 hab
  }
  have hsurj : Function.Surjective f := by
    intro v
    refine ⟨⟨v.1, (p.mem_verts_toSubgraph).2
      ((used_walkWord_iff G p hp v.1).1 v.2)⟩, ?_⟩
    apply Subtype.ext
    rfl
  refine ⟨hne, hboundary, (p.toSubgraph_connected.coe).map f hsurj, ?_⟩
  intro v hv
  exact walkWord_degree_two G p hp v ((used_walkWord_iff G p hp v).1 hv)
def cycleWordOfWalk {u : G.Vertex} (p : G.toSimpleGraph.Walk u u)
    (hp : p.IsCycle) : G.CycleWord := ⟨walkWord G p, walkWord_isCycleWord G p hp⟩
private theorem walkWord_edge_image {u v : G.Vertex}
    (p : G.toSimpleGraph.Walk u v) :
    (G.edgeSupport (walkWord G p)).image (physicalPair G) = p.edges.toFinset := by
  ext a
  constructor
  · intro ha
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 ha
    apply List.mem_toFinset.2
    exact (walkWord_nonzero_iff G p e).1 (Finset.mem_filter.1 he).2
  · intro ha
    have hm : a ∈ p.edges := List.mem_toFinset.1 ha
    have hbase : a ∈ G.toSimpleGraph.edgeSet :=
      p.toSubgraph.edgeSet_subset ((p.mem_edges_toSubgraph).2 hm)
    obtain ⟨e, he⟩ := physicalPair_exists G hbase
    refine Finset.mem_image.2 ⟨e, ?_, he⟩
    apply Finset.mem_filter.2
    refine ⟨Finset.mem_univ _, (walkWord_nonzero_iff G p e).2 ?_⟩
    rwa [he]
theorem cycleWordOfWalk_length {u : G.Vertex} (p : G.toSimpleGraph.Walk u u)
    (hp : p.IsCycle) : BoundaryDecay.Cycle.length (cycleWordOfWalk G p hp) = p.length := by
  have hc := congrArg Finset.card (walkWord_edge_image G p)
  rw [Finset.card_image_of_injective _ (physicalPair_injective G),
    List.toFinset_card_of_nodup hp.1.1.edges_nodup,
    SimpleGraph.Walk.length_edges] at hc
  change G.wordLength (walkWord G p) = p.length
  simpa [PhysicalGraph.wordLength] using hc
end Erdos1016.Nonbacktracking
end
end
section
noncomputable section
namespace Erdos1016.Nonbacktracking
open scoped BigOperators
local instance operatorDecidable (p : Prop) : Decidable p := Classical.propDecidable p
abbrev Dart (G : PhysicalGraph) := G.Edge × Bool
def tail (G : PhysicalGraph) (d : Dart G) : G.Vertex :=
  if d.2 then G.src d.1 else G.dst d.1
def head (G : PhysicalGraph) (d : Dart G) : G.Vertex :=
  if d.2 then G.dst d.1 else G.src d.1
def reverse (G : PhysicalGraph) (d : Dart G) : Dart G := (d.1, !d.2)
@[simp] theorem reverse_reverse (G : PhysicalGraph) (d : Dart G) :
    reverse G (reverse G d) = d := by cases d with | mk e b => cases b <;> rfl
@[simp] theorem tail_reverse (G : PhysicalGraph) (d : Dart G) :
    tail G (reverse G d) = head G d := by cases d with | mk e b => cases b <;> rfl
@[simp] theorem head_reverse (G : PhysicalGraph) (d : Dart G) :
    head G (reverse G d) = tail G d := by cases d with | mk e b => cases b <;> rfl
def reverseEquiv (G : PhysicalGraph) : Dart G ≃ Dart G where
  toFun := reverse G
  invFun := reverse G
  left_inv := reverse_reverse G
  right_inv := reverse_reverse G
@[simp] theorem card_dart (G : PhysicalGraph) : Fintype.card (Dart G) = 2 * G.edgeCount := by
  simp [Dart, Nat.mul_comm]
def Next (G : PhysicalGraph) (d e : Dart G) : Prop :=
  head G d = tail G e ∧ e ≠ reverse G d
theorem next_reverse (G : PhysicalGraph) (d e : Dart G) :
    Next G d e ↔ Next G (reverse G e) (reverse G d) := by
  simp only [Next, head_reverse, tail_reverse, reverse_reverse]
  constructor
  · rintro ⟨h, hn⟩
    exact ⟨h.symm, Ne.symm hn⟩
  · rintro ⟨h, hn⟩
    exact ⟨h.symm, Ne.symm hn⟩
def matrix {K : Type*} [Semiring K] (G : PhysicalGraph) :
    Matrix (Dart G) (Dart G) K :=
  fun d e => if Next G d e then 1 else 0
section Algebra
variable {K : Type*} [CommRing K]
def outgoing (G : PhysicalGraph) (f : Dart G → K) (v : G.Vertex) : K :=
  ∑ d, if tail G d = v then f d else 0
def step (G : PhysicalGraph) (f : Dart G → K) (d : Dart G) : K :=
  outgoing G f (head G d) - f (reverse G d)
@[simp] theorem outgoing_zero (G : PhysicalGraph) (v : G.Vertex) :
    outgoing G (fun _ => (0 : K)) v = 0 := by simp [outgoing]
theorem outgoing_mul (G : PhysicalGraph) (a : K) (f : Dart G → K) (v : G.Vertex) :
    outgoing G (fun d => a * f d) v = a * outgoing G f v := by
  simp only [outgoing, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  split_ifs <;> simp
theorem outgoing_one (G : PhysicalGraph) (v : G.Vertex) :
    outgoing G (fun _ => (1 : K)) v = (G.degree v : K) := by
  have h := congrArg (fun n : ℕ => (n : K)) (SafeCore.degree_eq_endpoint_sum G v)
  push_cast at h
  rw [h]
  unfold outgoing
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  have hterm :
      (∑ b : Bool, if tail G (e, b) = v then (1 : K) else 0) =
        (if G.src e = v then 1 else 0) + (if G.dst e = v then 1 else 0) := by
    rw [Fintype.sum_bool]
    simp [tail]
  exact hterm
theorem outgoing_const (G : PhysicalGraph) (a : K) (v : G.Vertex) :
    outgoing G (fun _ => a) v = (G.degree v : K) * a := by
  have h := outgoing_mul G a (fun _ => (1 : K)) v
  simpa only [mul_one, outgoing_one, mul_comm] using h
theorem outgoing_tail (G : PhysicalGraph) (s : G.Vertex → K) (v : G.Vertex) :
    outgoing G (fun d => s (tail G d)) v = (G.degree v : K) * s v := by
  calc
    _ = outgoing G (fun _ => s v) v := by
      unfold outgoing
      apply Finset.sum_congr rfl
      intro d _
      by_cases h : tail G d = v <;> simp [h]
    _ = _ := outgoing_const G (s v) v
theorem step_eq_sum_next (G : PhysicalGraph) (f : Dart G → K) (d : Dart G) :
    step G f d = ∑ e, if Next G d e then f e else 0 := by
  have hsplit : outgoing G f (head G d) =
      (∑ e, if Next G d e then f e else 0) + f (reverse G d) := by
    have hterm (e : Dart G) :
        (if tail G e = head G d then f e else 0) =
        (if Next G d e then f e else 0) +
        (if e = reverse G d then f e else 0) := by
      by_cases he : e = reverse G d
      · subst e
        simp [Next]
      · by_cases ht : tail G e = head G d
        · rw [if_pos ht, if_pos ⟨ht.symm, he⟩, if_neg he]
          simp
        · rw [if_neg ht]
          have hnot : ¬ Next G d e := fun h => ht h.1.symm
          rw [if_neg hnot, if_neg he]
          simp
    unfold outgoing
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    simp
  unfold step
  rw [hsplit]
  abel
theorem sum_heads (G : PhysicalGraph) (f : G.Vertex → K) :
    (∑ d : Dart G, f (head G d)) = ∑ v, (G.degree v : K) * f v := by
  have hswap : (∑ v : G.Vertex, outgoing G (fun d => f (tail G d)) v) =
      ∑ d : Dart G, f (tail G d) := by
    unfold outgoing
    rw [Finset.sum_comm]
    simp
  simp_rw [outgoing_tail] at hswap
  rw [hswap]
  apply Fintype.sum_equiv (reverseEquiv G)
  intro d
  simp [reverseEquiv]
end Algebra
end Erdos1016.Nonbacktracking
end
end
section
noncomputable section
namespace Erdos1016.Nonbacktracking
open scoped BigOperators
local instance deficitDecidable (p : Prop) : Decidable p := Classical.propDecidable p
def degreeDeficit (G : PhysicalGraph) : ℝ :=
  ∑ v, (3 - (G.degree v : ℝ))
theorem degreeDeficit_nonneg (G : PhysicalGraph)
    (hmax : ∀ v, G.degree v ≤ 3) : 0 ≤ degreeDeficit G := by
  apply Finset.sum_nonneg
  intro v _
  have h : (G.degree v : ℝ) ≤ 3 := by exact_mod_cast hmax v
  linarith
private theorem degree_square_sum (G : PhysicalGraph) (u : G.Vertex → ℝ) :
    (∑ v, (G.degree v : ℝ) * (u v) ^ 2) =
      ∑ e : G.Edge, ((u (G.src e)) ^ 2 + (u (G.dst e)) ^ 2) := by
  rw [← sum_heads G (fun v => (u v) ^ 2), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  simp [Fintype.sum_bool, head, add_comm]
theorem degreeDeficit_eq_counts (G : PhysicalGraph) :
    degreeDeficit G = 3 * (G.vertexCount : ℝ) - 2 * G.edgeCount := by
  have h := degree_square_sum G (fun _ => 1)
  simp only [one_pow, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, PhysicalGraph.Edge, Fintype.card_fin] at h
  norm_num at h
  unfold degreeDeficit
  rw [Finset.sum_sub_distrib, h]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    PhysicalGraph.Vertex, Fintype.card_fin]
  ring
end Erdos1016.Nonbacktracking
end
end
section
noncomputable section
namespace Erdos1016.Nonbacktracking
open scoped BigOperators
local instance walkTraceDecidable (p : Prop) : Decidable p := Classical.propDecidable p
def Flag (p : Prop) := {u : Unit // p}
instance flagFintype (p : Prop) : Fintype (Flag p) := by
  unfold Flag
  infer_instance
theorem card_flag (p : Prop) : Fintype.card (Flag p) = if p then 1 else 0 := by
  by_cases hp : p
  · letI : Unique (Flag p) :=
      { default := ⟨(), hp⟩
        uniq := fun x => Subtype.ext (Subsingleton.elim _ _) }
    rw [if_pos hp]
    exact Fintype.card_unique
  · letI : IsEmpty (Flag p) := ⟨fun x => hp x.2⟩
    rw [if_neg hp]
    exact Fintype.card_eq_zero
def Run (G : PhysicalGraph) : ℕ → Dart G → Dart G → Type
  | 0, d, e => Flag (d = e)
  | k + 1, d, e => Σ u : Dart G, Flag (Next G d u) × Run G k u e
instance runFinite (G : PhysicalGraph) (k : ℕ) (d e : Dart G) :
    Finite (Run G k d e) := by
  induction k generalizing d e with
  | zero =>
      change Finite (Flag (d = e))
      infer_instance
  | succ k ih =>
      change Finite (Σ u : Dart G, Flag (Next G d u) × Run G k u e)
      letI : ∀ u : Dart G, Finite (Run G k u e) := fun u => ih u e
      infer_instance
noncomputable instance runFintype (G : PhysicalGraph) (k : ℕ) (d e : Dart G) :
    Fintype (Run G k d e) := Fintype.ofFinite _
theorem card_run_cast {K : Type*} [Semiring K] (G : PhysicalGraph)
    (k : ℕ) (d e : Dart G) :
    (Fintype.card (Run G k d e) : K) = ((matrix G : Matrix _ _ K) ^ k) d e := by
  induction k generalizing d e with
  | zero =>
      have hc : Fintype.card (Run G 0 d e) = Fintype.card (Flag (d = e)) :=
        Fintype.card_congr (Equiv.refl _)
      rw [hc, card_flag, pow_zero]
      by_cases h : d = e <;> simp [h, Matrix.one_apply]
  | succ k ih =>
      have hc : Fintype.card (Run G (k + 1) d e) =
          ∑ u : Dart G, Fintype.card (Flag (Next G d u)) *
            Fintype.card (Run G k u e) := by
        calc
          _ = Fintype.card (Σ u : Dart G, Flag (Next G d u) × Run G k u e) :=
            @Fintype.card_congr (Run G (k + 1) d e)
              (Σ u : Dart G, Flag (Next G d u) × Run G k u e)
              (runFintype G (k + 1) d e) inferInstance (Equiv.refl _)
          _ = _ := by rw [Fintype.card_sigma]; simp only [Fintype.card_prod]
      rw [hc]
      push_cast
      rw [pow_succ', Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro u _
      rw [card_flag, ih]
      by_cases h : Next G d u <;> simp [matrix, h]
theorem card_run (G : PhysicalGraph) (k : ℕ) (d e : Dart G) :
    Fintype.card (Run G k d e) = ((matrix G : Matrix _ _ ℕ) ^ k) d e := by
  simpa using (card_run_cast (K := ℕ) G k d e)
def closedRunCount (G : PhysicalGraph) (k : ℕ) : ℕ :=
  ∑ d : Dart G, Fintype.card (Run G k d d)
theorem trace_pow_eq_closedRunCount {K : Type*} [Semiring K]
    (G : PhysicalGraph) (k : ℕ) :
    Matrix.trace ((matrix G : Matrix _ _ K) ^ k) = (closedRunCount G k : K) := by
  unfold Matrix.trace closedRunCount
  push_cast
  apply Finset.sum_congr rfl
  intro d _
  exact (card_run_cast (K := K) G k d d).symm
end Erdos1016.Nonbacktracking
end
end
section
noncomputable section
namespace Erdos1016.Nonbacktracking
open scoped BigOperators
local instance runCountDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (G : PhysicalGraph)
def successors (d : Dart G) : Finset (Dart G) :=
  Finset.univ.filter (fun e => Next G d e)
@[simp] theorem mem_successors (d e : Dart G) : e ∈ successors G d ↔ Next G d e := by
  simp [successors]
theorem successors_card (d : Dart G) :
    (successors G d).card = G.degree (head G d) - 1 := by
  have hr := step_eq_sum_next (K := ℤ) G (fun _ => 1) d
  have hc : (∑ e : Dart G, if Next G d e then (1 : ℤ) else 0) =
      ((successors G d).card : ℤ) := by
    simpa [successors] using
      (Finset.sum_boole (fun e : Dart G => Next G d e) Finset.univ :
        (∑ e ∈ Finset.univ, if Next G d e then (1 : ℤ) else 0) = _)
  rw [hc] at hr
  simp only [step, outgoing_one] at hr
  have hle : 1 ≤ G.degree (head G d) := by omega
  exact_mod_cast (show ((successors G d).card : ℤ) =
      ((G.degree (head G d) - 1 : ℕ) : ℤ) by
    rw [Nat.cast_sub hle]
    simpa using hr.symm)
abbrev AllRuns (k : ℕ) := Σ d : Dart G, Σ e : Dart G, Run G k d e
def endpoints (k : ℕ) (p : AllRuns G k) : G.Vertex × G.Vertex :=
  (tail G p.1, head G p.2.1)
end Erdos1016.Nonbacktracking
end
end
section
noncomputable section
namespace Erdos1016.Nonbacktracking
local instance runGeometryDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (G : PhysicalGraph)
theorem dart_eq_of_endpoints {d e : Dart G}
    (ht : tail G d = tail G e) (hh : head G d = head G e) : d = e := by
  rcases d with ⟨i, b⟩
  rcases e with ⟨j, c⟩
  cases b <;> cases c
  · simp only [tail, head, Bool.false_eq_true, if_false] at ht hh
    have he : i = j := G.simple i j (Or.inl ⟨hh, ht⟩)
    subst j
    rfl
  · simp only [tail, head, Bool.false_eq_true, if_false, if_true] at ht hh
    have he : i = j := G.simple i j (Or.inr ⟨hh, ht⟩)
    subst j
    exact False.elim (G.noLoops i hh)
  · simp only [tail, head, Bool.false_eq_true, if_false, if_true] at ht hh
    have he : i = j := G.simple i j (Or.inr ⟨ht, hh⟩)
    subst j
    exact False.elim (G.noLoops i ht)
  · simp only [tail, head, if_true] at ht hh
    have he : i = j := G.simple i j (Or.inl ⟨ht, hh⟩)
    subst j
    rfl
theorem dart_adj (d : Dart G) : G.toSimpleGraph.Adj (tail G d) (head G d) := by
  rcases d with ⟨e, b⟩
  cases b
  · exact ⟨e, one_ne_zero, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨e, one_ne_zero, Or.inl ⟨rfl, rfl⟩⟩
theorem next_no_return {d e : Dart G} (h : Next G d e) : head G e ≠ tail G d := by
  intro he
  apply h.2
  apply dart_eq_of_endpoints G
  · simpa using h.1.symm
  · simpa using he
private theorem exists_dart_of_adj {u v : G.Vertex} (h : G.toSimpleGraph.Adj u v) :
    ∃ d : Dart G, tail G d = u ∧ head G d = v := by
  rcases h with ⟨e, _, h | h⟩
  · exact ⟨(e, true), h⟩
  · exact ⟨(e, false), h.2, h.1⟩
def dartOfAdj {u v : G.Vertex} (h : G.toSimpleGraph.Adj u v) : Dart G :=
  Classical.choose (exists_dart_of_adj G h)
@[simp] theorem tail_dartOfAdj {u v : G.Vertex} (h : G.toSimpleGraph.Adj u v) :
    tail G (dartOfAdj G h) = u := (Classical.choose_spec (exists_dart_of_adj G h)).1
@[simp] theorem head_dartOfAdj {u v : G.Vertex} (h : G.toSimpleGraph.Adj u v) :
    head G (dartOfAdj G h) = v := (Classical.choose_spec (exists_dart_of_adj G h)).2
@[simp] theorem dartOfAdj_dart_adj (d : Dart G) : dartOfAdj G (dart_adj G d) = d :=
  dart_eq_of_endpoints G (tail_dartOfAdj G _) (head_dartOfAdj G _)
def walkDarts : {u v : G.Vertex} → G.toSimpleGraph.Walk u v → List (Dart G)
  | _, _, .nil => []
  | _, _, .cons h p => dartOfAdj G h :: walkDarts p
@[simp] theorem walkDarts_copy {u v u' v' : G.Vertex}
    (p : G.toSimpleGraph.Walk u v) (hu : u = u') (hv : v = v') :
    walkDarts G (p.copy hu hv) = walkDarts G p := by
  subst u'
  subst v'
  rfl
def runDarts : (k : ℕ) → {d e : Dart G} → Run G k d e → List (Dart G)
  | 0, d, _, _ => [d]
  | k + 1, d, _, r => d :: runDarts k r.2.2
def runWalk : (k : ℕ) → {d e : Dart G} → Run G k d e →
    G.toSimpleGraph.Walk (tail G d) (head G e)
  | 0, d, _, r =>
      (SimpleGraph.Walk.cons (dart_adj G d) SimpleGraph.Walk.nil).copy rfl
        (congrArg (head G) r.2)
  | k + 1, d, _, r =>
      .cons (dart_adj G d)
        ((runWalk k r.2.2).copy r.2.1.2.1.symm rfl)
@[simp] theorem runWalk_length (k : ℕ) {d e : Dart G} (r : Run G k d e) :
    (runWalk G k r).length = k + 1 := by
  induction k generalizing d e with
  | zero => simp [runWalk]
  | succ k ih => simp [runWalk, ih, Nat.add_assoc]
@[simp] theorem runWalk_snd (k : ℕ) {d e : Dart G} (r : Run G k d e) :
    (runWalk G k r).snd = head G d := by
  cases k with
  | zero =>
      have h : d = e := r.2
      subst e
      rfl
  | succ k =>
      rcases r with ⟨u, h, r⟩
      change (SimpleGraph.Walk.cons (dart_adj G d)
        ((runWalk G k r).copy h.2.1.symm rfl)).snd = head G d
      exact SimpleGraph.Walk.snd_cons _ _
theorem runWalk_reduced (k : ℕ) {d e : Dart G} (r : Run G k d e) :
    ShortWalks.Reduced (runWalk G k r) := by
  induction k generalizing d e with
  | zero =>
      have h : d = e := r.2
      subst e
      simp [runWalk, ShortWalks.Reduced]
  | succ k ih =>
      rcases r with ⟨u, h, r⟩
      change ShortWalks.Reduced (.cons (dart_adj G d)
        ((runWalk G k r).copy h.2.1.symm rfl))
      refine ⟨(ShortWalks.reduced_copy _ _ _).2 (ih r), ?_⟩
      intro _
      change ¬((runWalk G k r).copy h.2.1.symm rfl).snd = tail G d
      rw [ShortWalks.snd_copy, runWalk_snd]
      exact next_no_return G h.2
@[simp] theorem walkDarts_runWalk (k : ℕ) {d e : Dart G} (r : Run G k d e) :
    walkDarts G (runWalk G k r) = runDarts G k r := by
  induction k generalizing d e with
  | zero =>
      have h : d = e := r.2
      subst e
      simp [runWalk, walkDarts, runDarts]
  | succ k ih =>
      rcases r with ⟨u, h, r⟩
      change dartOfAdj G (dart_adj G d) ::
        walkDarts G ((runWalk G k r).copy h.2.1.symm rfl) =
        d :: runDarts G k r
      rw [dartOfAdj_dart_adj, walkDarts_copy, ih]
theorem allRuns_darts_injective (k : ℕ) :
    Function.Injective (fun p : AllRuns G k => runDarts G k p.2.2) := by
  induction k with
  | zero =>
      rintro ⟨d, e, r⟩ ⟨u, v, s⟩ heq
      have hre : d = e := r.2
      have hsv : u = v := s.2
      subst e
      subst v
      have hdu : d = u := by simpa [runDarts] using heq
      subst u
      have hrs : r = s := by
        apply Subtype.ext
        exact Subsingleton.elim _ _
      cases hrs
      rfl
  | succ k ih =>
      rintro ⟨d, e, ⟨u, h, r⟩⟩ ⟨d', e', ⟨u', h', r'⟩⟩ heq
      have hh := List.cons.inj heq
      have hd : d = d' := hh.1
      subst d'
      have hs : (⟨u, e, r⟩ : AllRuns G k) = ⟨u', e', r'⟩ := ih hh.2
      cases hs
      have hh : h = h' := by
        apply Subtype.ext
        exact Subsingleton.elim _ _
      cases hh
      rfl
theorem endpoints_injective_of_girth (D k : ℕ)
    (hg : ShortWalks.GirthGreater G.toSimpleGraph D)
    (hshort : 2 * (k + 1) ≤ D) :
    Function.Injective (endpoints G k) := by
  intro p q he
  have ht : tail G p.1 = tail G q.1 := congrArg Prod.fst he
  have hh : head G p.2.1 = head G q.2.1 := congrArg Prod.snd he
  let wp := runWalk G k p.2.2
  let wq := (runWalk G k q.2.2).copy ht.symm hh.symm
  have hp : ShortWalks.Reduced wp := runWalk_reduced G k p.2.2
  have hq : ShortWalks.Reduced wq :=
    (ShortWalks.reduced_copy _ _ _).2 (runWalk_reduced G k q.2.2)
  have hl : wp.length + wq.length ≤ D := by
    simpa [wp, wq, two_mul] using hshort
  have hw : wp = wq := ShortWalks.reduced_walk_unique_of_girth D hg wp wq hp hq hl
  have hd := congrArg (fun w => walkDarts G w) hw
  apply allRuns_darts_injective G k
  simpa only [wp, wq, walkDarts_copy, walkDarts_runWalk] using hd
end Erdos1016.Nonbacktracking
end
end
section
noncomputable section
namespace Erdos1016.Proof.WalkPrefix
open Erdos1016.Nonbacktracking
variable (G : PhysicalGraph)
abbrev StartingRuns (k : ℕ) (v : G.Vertex) :=
  Σ d : {d : Dart G // tail G d = v}, Σ e : Dart G, Run G k d.1 e
abbrev EndpointRuns (k : ℕ) (u v : G.Vertex) :=
  {p : AllRuns G k // endpoints G k p = (u, v)}
def dropFirstRun : ∀ {s : ℕ}, 0 < s → {d e : Dart G} →
    Run G s d e → AllRuns G (s - 1)
  | _ + 1, _, _, e, ⟨u, _, rest⟩ => ⟨u, e, rest⟩
theorem dropFirstRun_eq_of_same_boundary_and_endpoint (s D : ℕ)
    (hs : 0 < s) (hg : ShortWalks.GirthGreater G.toSimpleGraph D)
    (hshort : 2 * s ≤ D) {d e₁ e₂ : Dart G}
    (r₁ : Run G s d e₁) (r₂ : Run G s d e₂)
    (hend : head G e₁ = head G e₂) :
    dropFirstRun G hs r₁ = dropFirstRun G hs r₂ := by
  cases s with
  | zero => omega
  | succ k =>
      rcases r₁ with ⟨u₁, hu₁, r₁'⟩
      rcases r₂ with ⟨u₂, hu₂, r₂'⟩
      let p₁ : AllRuns G k := ⟨u₁, e₁, r₁'⟩
      let p₂ : AllRuns G k := ⟨u₂, e₂, r₂'⟩
      have he : endpoints G k p₁ = endpoints G k p₂ := by
        apply Prod.ext
        · exact hu₁.2.1.symm.trans hu₂.2.1
        · exact hend
      have hshort' : 2 * (k + 1) ≤ D := by simpa using hshort
      exact (endpoints_injective_of_girth G D k hg hshort') he
theorem eq_of_dropFirstRun_eq {s : ℕ} (hs : 0 < s) {d e₁ e₂ : Dart G}
    (r₁ : Run G s d e₁) (r₂ : Run G s d e₂)
    (h : dropFirstRun G hs r₁ = dropFirstRun G hs r₂) :
    ∃ he : e₁ = e₂, he ▸ r₁ = r₂ := by
  cases s with
  | zero => omega
  | succ k =>
      rcases r₁ with ⟨u₁, hu₁, r₁'⟩
      rcases r₂ with ⟨u₂, hu₂, r₂'⟩
      simp [dropFirstRun] at h
      rcases h with ⟨hu, htail⟩
      subst u₂
      cases htail
      have hflag : hu₁ = hu₂ := by
        apply Subtype.ext
        exact Subsingleton.elim _ _
      subst hu₂
      exact ⟨rfl, rfl⟩
def splitRun : ∀ {j k : ℕ}, j ≤ k → {d e : Dart G} → Run G k d e →
    Σ f : Dart G, Run G j d f × Run G (k - j) f e
  | 0, k, _, d, e, r => ⟨d, ⟨⟨(), rfl⟩, r⟩⟩
  | j + 1, 0, h, d, e, r => by
      omega
  | j + 1, k + 1, h, d, e, r => by
      rcases r with ⟨u, hu, rest⟩
      let pieces := splitRun (Nat.le_of_succ_le_succ h) rest
      refine ⟨pieces.1, ⟨⟨u, ⟨hu, pieces.2.1⟩⟩, ?_⟩⟩
      simpa using pieces.2.2
termination_by j _ _ _ _ _ => j
theorem card_starting_darts (v : G.Vertex) :
    Fintype.card {d : Dart G // tail G d = v} = G.degree v := by
  have hout := outgoing_one (K := ℤ) G v
  unfold outgoing at hout
  have hcard :
      (Fintype.card {d : Dart G // tail G d = v} : ℤ) =
        ∑ d : Dart G, if tail G d = v then 1 else 0 := by
    rw [Fintype.card_subtype]
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    simp
  exact_mod_cast hcard.trans hout
theorem runCount_le_of_max_degree (hmax : ∀ v, G.degree v ≤ 3)
    (k : ℕ) (d : Dart G) :
    (∑ e : Dart G, Fintype.card (Run G k d e)) ≤ 2 ^ k := by
  induction k generalizing d with
  | zero =>
      simp_rw [card_run]
      simp [pow_zero, Matrix.one_apply]
  | succ k ih =>
      have hrec : (∑ e : Dart G, Fintype.card (Run G (k + 1) d e)) =
          ∑ j ∈ successors G d, ∑ e : Dart G, Fintype.card (Run G k j e) := by
        simp_rw [card_run, pow_succ', Matrix.mul_apply]
        rw [Finset.sum_comm]
        simp [matrix, successors, Finset.sum_filter, ite_mul]
      rw [hrec]
      calc
        _ ≤ ∑ _j ∈ successors G d, 2 ^ k := by
          apply Finset.sum_le_sum
          intro j hj
          exact ih j
        _ = (successors G d).card * 2 ^ k := by simp
        _ ≤ 2 * 2 ^ k := by
          apply Nat.mul_le_mul_right
          rw [successors_card]
          have h := hmax (head G d)
          omega
        _ = 2 ^ (k + 1) := by rw [pow_succ]; ring
theorem startingRuns_card_le_of_max_degree (hmax : ∀ v, G.degree v ≤ 3)
    (k : ℕ) (v : G.Vertex) :
    Fintype.card (StartingRuns G k v) ≤ 3 * 2 ^ k := by
  simp only [StartingRuns, Fintype.card_sigma]
  calc
    _ ≤ ∑ _d : {d : Dart G // tail G d = v}, 2 ^ k := by
      apply Finset.sum_le_sum
      intro d hd
      exact runCount_le_of_max_degree G hmax k d.1
    _ = Fintype.card {d : Dart G // tail G d = v} * 2 ^ k := by simp
    _ = G.degree v * 2 ^ k := by rw [card_starting_darts]
    _ ≤ 3 * 2 ^ k := Nat.mul_le_mul_right _ (hmax v)
def fixedEndpointPrefix {j k : ℕ} (hjk : j ≤ k) (u v : G.Vertex)
    (p : EndpointRuns G k u v) : StartingRuns G j u := by
  let z := splitRun G hjk p.1.2.2
  exact ⟨⟨p.1.1, by simpa [endpoints] using congrArg Prod.fst p.2⟩,
    ⟨z.1, z.2.1⟩⟩
end Erdos1016.Proof.WalkPrefix
end
end
section
noncomputable section
namespace Erdos1016.Proof.CollisionSliceInstantiation
open Erdos1016.Nonbacktracking
open Erdos1016.Proof.WalkPrefix
variable (G : PhysicalGraph)
private theorem runDarts_head {k : ℕ} {d e : Dart G}
    (r : Run G k d e) :
    runDarts G k r = d :: (runDarts G k r).tail := by
  cases k <;> simp [runDarts]
private theorem runDarts_cast {m n : ℕ} (hmn : m = n) {d e : Dart G}
    (r : Run G m d e) : runDarts G n (hmn ▸ r) = runDarts G m r := by
  cases hmn
  rfl
private theorem run_transport_eq {m n : ℕ} (hmn : n = m) {d e : Dart G}
    (r : Run G m d e) :
    Eq.mpr (congrArg (fun t => Run G t d e) hmn) r = hmn.symm ▸ r := by
  cases hmn
  rfl
theorem continuation_eq_of_boundary_and_endpoint (s D : ℕ)
    (hs : 0 < s)
    (hg : ShortWalks.GirthGreater G.toSimpleGraph D)
    (hshort : 2 * s ≤ D)
    {d e₁ e₂ : Dart G}
    (r₁ : Run G s d e₁) (r₂ : Run G s d e₂)
    (hend : head G e₁ = head G e₂) :
    ∃ he : e₁ = e₂, he ▸ r₁ = r₂ := by
  apply eq_of_dropFirstRun_eq G hs r₁ r₂
  exact dropFirstRun_eq_of_same_boundary_and_endpoint G s D hs hg hshort r₁ r₂ hend
theorem runDarts_splitRun : ∀ {j k : ℕ} (hjk : j ≤ k) {d e : Dart G}
    (r : Run G k d e),
    let z := splitRun G hjk r
    runDarts G k r = runDarts G j z.2.1 ++ (runDarts G (k - j) z.2.2).tail := by
  intro j
  induction j with
  | zero =>
      intro k hjk d e r
      rw [splitRun.eq_1 G k d e r hjk]
      simp only [Nat.sub_zero, runDarts]
      rw [runDarts_head G r]
      simp
  | succ j ih =>
      intro k hjk d e r
      cases k with
      | zero => omega
      | succ k =>
          rcases r with ⟨u, hu, rest⟩
          rw [splitRun.eq_3 G d e j k hjk ⟨u, hu, rest⟩]
          let pieces := splitRun G (Nat.le_of_succ_le_succ hjk) rest
          have hp := ih (k := k) (Nat.le_of_succ_le_succ hjk) rest
          have hsub : k + 1 - (j + 1) = k - j :=
            Nat.succ_sub_succ_eq_sub k j
          simp only [runDarts]
          apply congrArg (fun xs => d :: xs)
          have hRun : Run G (k + 1 - (j + 1)) pieces.1 e =
              Run G (k - j) pieces.1 e :=
            congrArg (fun q => Run G q pieces.1 e) hsub
          have hproof := run_transport_eq G hsub pieces.2.2
          rw [hproof]
          have hcast := runDarts_cast G hsub.symm pieces.2.2
          convert hp using 1
          exact congrArg (fun xs => runDarts G j pieces.2.1 ++ xs.tail) hcast
end Erdos1016.Proof.CollisionSliceInstantiation
end
end
section
noncomputable section
namespace Erdos1016.Nonbacktracking
abbrev RootedSimpleCycle (G : PhysicalGraph) (ℓ : ℕ) :=
  {p : Σ a : G.Vertex, G.toSimpleGraph.Walk a a //
    p.2.IsCycle ∧ p.2.length = ℓ}
end Erdos1016.Nonbacktracking
end
end
section
noncomputable section
namespace Erdos1016.Nonbacktracking
variable {G : PhysicalGraph} {u v : G.Vertex}
local instance finiteProofDecidable (p : Prop) : Decidable p := Classical.propDecidable p
def run_append_step : ∀ (k : ℕ) {d e f : Dart G},
    Run G k d e → Next G e f → Run G (k + 1) d f := by
  intro k
  induction k with
  | zero =>
      intro d e f r h
      have he : d = e := r.2
      subst e
      exact ⟨f, ⟨(), h⟩, ⟨(), rfl⟩⟩
  | succ k ih =>
      intro d e f r h
      rcases r with ⟨a, ha, r⟩
      exact ⟨a, ha, ih r h⟩
theorem run_append_step_darts : ∀ (k : ℕ) {d e f : Dart G}
    (r : Run G k d e) (h : Next G e f),
    runDarts G (k + 1) (run_append_step k r h) = runDarts G k r ++ [f] := by
  intro k
  induction k with
  | zero =>
      intro d e f r h
      have he : d = e := r.2
      subst e
      simp [run_append_step, runDarts]
  | succ k ih =>
      intro d e f r h
      rcases r with ⟨u, hu, r⟩
      have hs : run_append_step (k + 1) (⟨u, hu, r⟩ : Run G (k + 1) d e) h =
          ⟨u, hu, run_append_step k r h⟩ := rfl
      rw [hs]
      change d :: runDarts G (k + 1) (run_append_step k r h) =
        d :: (runDarts G k r ++ [f])
      rw [ih r h]
theorem runDarts_cast {m n : ℕ} (h : m = n) {d e : Dart G}
    (r : Run G m d e) : runDarts G n (h ▸ r) = runDarts G m r := by
  cases h
  rfl
theorem path_has_dart_run : ∀ {a b : G.Vertex} (p : G.toSimpleGraph.Walk a b),
      p.IsPath → 0 < p.length →
      ∃ d e : Dart G, tail G d = a ∧ head G d = p.snd ∧
        tail G e = p.penultimate ∧ head G e = b ∧
        ∃ r : Run G (p.length - 1) d e,
          runDarts G (p.length - 1) r = walkDarts G p := by
  intro a b p
  induction p with
  | nil =>
      intro hp hl
      simp at hl
  | @cons a b c hab q ih =>
      intro hp hl
      change (SimpleGraph.Walk.cons hab q).IsPath at hp
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons] at hp
      rcases List.nodup_cons.mp hp with ⟨haq, hqnodup⟩
      let d := dartOfAdj G hab
      have htail : tail G d = a := tail_dartOfAdj G hab
      have hhead : head G d = b := head_dartOfAdj G hab
      cases q with
      | nil =>
          simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hl ⊢
          refine ⟨d, d, htail, ?_, ?_, hhead, ?_⟩
          · simpa using hhead
          · exact htail
          · refine ⟨⟨(), rfl⟩, ?_⟩
            simp [runDarts, walkDarts, d]
      | @cons b c z hbc r =>
          have hqpath : (SimpleGraph.Walk.cons hbc r).IsPath :=
            SimpleGraph.Walk.IsPath.mk' hqnodup
          have hqpos : 0 < (SimpleGraph.Walk.cons hbc r).length := by simp
          obtain ⟨e, f, htailE, hheadE, htailF, hheadF, rr, hrr⟩ := ih hqpath hqpos
          have hnoreturn : head G e ≠ a := by
            intro h
            apply haq
            have hmem : s(b, c) ∈ (SimpleGraph.Walk.cons hbc r).edges := by
              simp [SimpleGraph.Walk.edges]
            have hcq := SimpleGraph.Walk.snd_mem_support_of_mem_edges
              (SimpleGraph.Walk.cons hbc r) hmem
            have hce : c = a := by
              simpa [SimpleGraph.Walk.snd] using hheadE.symm.trans h
            exact hce ▸ hcq
          have hnext : Next G d e := by
            refine ⟨?_, ?_⟩
            · rw [hhead, htailE]
            · intro hrev
              apply hnoreturn
              rw [hrev, head_reverse, htail]
          have hlen : (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc r)).length - 1 =
              (SimpleGraph.Walk.cons hbc r).length := by simp
          have hqidx : (SimpleGraph.Walk.cons hbc r).length - 1 = r.length := by simp
          let rr' : Run G r.length e f := hqidx ▸ rr
          have hrr' : runDarts G r.length rr' = walkDarts G (SimpleGraph.Walk.cons hbc r) := by
            simpa [rr', hqidx] using hrr
          let rrnew : Run G (r.length + 1) d f := ⟨e, ⟨(), hnext⟩, rr'⟩
          have hlist : runDarts G (r.length + 1) rrnew =
              walkDarts G (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc r)) := by
            simp [rrnew, runDarts, walkDarts, d, hrr']
          refine ⟨d, f, htail, ?_, ?_, hheadF, ?_⟩
          · simpa using hhead
          · simpa [SimpleGraph.Walk.penultimate] using htailF
          rw [hlen]
          exact ⟨rrnew, hlist⟩
theorem cycle_has_closed_run {a : G.Vertex} (p : G.toSimpleGraph.Walk a a)
    (hp : p.IsCycle) : ∃ d : Dart G, tail G d = a ∧ head G d = p.snd ∧
      ∃ r : Run G p.length d d, runDarts G p.length r = walkDarts G p ++ [d] := by
  cases p with
  | nil => exact False.elim (hp.not_nil (by simp))
  | @cons a b _ hab q =>
      let cyc : G.toSimpleGraph.Walk a a := SimpleGraph.Walk.cons hab q
      have hcycle := (SimpleGraph.Walk.cons_isCycle_iff q hab).1 hp
      rcases hcycle with ⟨hqpath, hnotedge⟩
      have hpos : 0 < q.length := by
        have := hp.three_le_length
        simp only [SimpleGraph.Walk.length_cons] at this
        omega
      obtain ⟨e, f, htailE, hheadE, htailF, hheadF, rr, hrr⟩ :=
        path_has_dart_run q hqpath hpos
      let d := dartOfAdj G hab
      have htailD : tail G d = a := tail_dartOfAdj G hab
      have hheadD : head G d = b := head_dartOfAdj G hab
      have hstep : Next G d e := by
        refine ⟨?_, ?_⟩
        · rw [hheadD, htailE]
        · intro hrev
          have hbad : q.snd = a := by
            calc
              q.snd = head G e := hheadE.symm
              _ = tail G d := by rw [hrev, head_reverse]
              _ = a := htailD
          apply hnotedge
          have hmem : s(b, q.snd) ∈ q.edges := by
            cases q with
            | nil => simp at hpos
            | cons h r => simp [SimpleGraph.Walk.edges]
          simpa [hbad, Sym2.eq_swap] using hmem
      let rlinear : Run G ((q.length - 1) + 1) d f := ⟨e, ⟨(), hstep⟩, rr⟩
      have hqidx : (q.length - 1) + 1 = q.length := Nat.sub_add_cancel (by omega)
      let rline : Run G q.length d f := hqidx ▸ rlinear
      have hline : runDarts G q.length rline = walkDarts G cyc := by
        have hlinear : runDarts G ((q.length - 1) + 1) rlinear =
            walkDarts G cyc := by
          simpa [cyc, rlinear, runDarts, walkDarts, d, hrr]
        calc
          runDarts G q.length rline = runDarts G ((q.length - 1) + 1) rlinear :=
            runDarts_cast hqidx rlinear
          _ = walkDarts G cyc := hlinear
      have htailF' : tail G f = cyc.penultimate := by
        have : cyc.penultimate = q.penultimate := by
          exact SimpleGraph.Walk.penultimate_cons_of_not_nil hab q (by
            intro hnil
            cases hnil
            simp at hpos)
        rw [this]
        exact htailF
      have hclose : Next G f d := by
        refine ⟨?_, ?_⟩
        · rw [hheadF, htailD]
        · intro hrev
          apply hp.snd_ne_penultimate
          calc
            cyc.snd = head G d := by simpa [cyc, SimpleGraph.Walk.snd] using hheadD.symm
            _ = head G (reverse G f) := by rw [hrev]
            _ = tail G f := head_reverse G f
            _ = cyc.penultimate := htailF'
      refine ⟨d, htailD, ?_, ?_⟩
      · simpa [cyc, SimpleGraph.Walk.snd] using hheadD
      have hcycidx : cyc.length - 1 = q.length := by simp [cyc]
      let rbase : Run G (cyc.length - 1) d f := hcycidx ▸ rline
      let rclosed := run_append_step (cyc.length - 1) rbase hclose
      have hcycpos : 1 ≤ cyc.length := by
        simpa [cyc] using Nat.succ_le_succ (Nat.zero_le q.length)
      have hclosedList : runDarts G ((cyc.length - 1) + 1) rclosed =
          walkDarts G cyc ++ [d] := by
        have hs := run_append_step_darts (cyc.length - 1) rbase hclose
        have hbaseList : runDarts G (cyc.length - 1) rbase = walkDarts G cyc := by
          calc
            runDarts G (cyc.length - 1) rbase = runDarts G q.length rline :=
              runDarts_cast hcycidx rline
            _ = walkDarts G cyc := hline
        rw [hbaseList] at hs
        exact hs
      refine ⟨?_, ?_⟩
      · exact Nat.sub_add_cancel hcycpos ▸ rclosed
      · simpa [Nat.sub_add_cancel hcycpos, cyc] using hclosedList
abbrev RootChoices {a : G.Vertex} (p : G.toSimpleGraph.Walk a a) :=
  {v : G.Vertex // v ∈ p.support.tail}
def rootedOrientedWalk {a : G.Vertex} (p : G.toSimpleGraph.Walk a a)
    (x : RootChoices p) (orientation : Bool) :
    G.toSimpleGraph.Walk x.1 x.1 :=
  let hroot : x.1 ∈ p.support := List.mem_of_mem_tail x.2
  let q := p.rotate x.1 hroot
  if orientation then q.reverse else q
theorem rootedOrientedWalk_cycle {a : G.Vertex} (p : G.toSimpleGraph.Walk a a)
    (hp : p.IsCycle) (x : RootChoices p) (orientation : Bool) :
    (rootedOrientedWalk p x orientation).IsCycle := by
  dsimp [rootedOrientedWalk]
  split
  · exact (hp.rotate (List.mem_of_mem_tail x.2)).reverse
  · exact hp.rotate (List.mem_of_mem_tail x.2)
noncomputable def rootedCycleStartDart {a : G.Vertex} (p : G.toSimpleGraph.Walk a a)
    (hp : p.IsCycle) (x : RootChoices p) (orientation : Bool) : Dart G :=
  Classical.choose (cycle_has_closed_run (rootedOrientedWalk p x orientation)
    (rootedOrientedWalk_cycle p hp x orientation))
theorem rootedCycleStartDart_tail {a : G.Vertex} (p : G.toSimpleGraph.Walk a a)
    (hp : p.IsCycle) (x : RootChoices p) (orientation : Bool) :
    tail G (rootedCycleStartDart p hp x orientation) = x.1 :=
  (Classical.choose_spec (cycle_has_closed_run (rootedOrientedWalk p x orientation)
    (rootedOrientedWalk_cycle p hp x orientation))).1
theorem rootedCycleStartDart_head {a : G.Vertex} (p : G.toSimpleGraph.Walk a a)
    (hp : p.IsCycle) (x : RootChoices p) (orientation : Bool) :
    head G (rootedCycleStartDart p hp x orientation) =
      (rootedOrientedWalk p x orientation).snd :=
  (Classical.choose_spec (cycle_has_closed_run (rootedOrientedWalk p x orientation)
    (rootedOrientedWalk_cycle p hp x orientation))).2.1
theorem rootedCycleStartDart_injective {a : G.Vertex} (p : G.toSimpleGraph.Walk a a)
    (hp : p.IsCycle) :
    Function.Injective (fun z : RootChoices p × Bool =>
      rootedCycleStartDart p hp z.1 z.2) := by
  intro z w h
  obtain ⟨x, bx⟩ := z
  obtain ⟨y, b2⟩ := w
  have hv : x.1 = y.1 := by
    have ht := congrArg (tail G) h
    simpa only [rootedCycleStartDart_tail] using ht
  have hxy : x = y := Subtype.ext hv
  subst y
  cases bx <;> cases b2
  · rfl
  · have hh := congrArg (head G) h
    rw [rootedCycleStartDart_head, rootedCycleStartDart_head] at hh
    change (p.rotate x.1 (List.mem_of_mem_tail x.2)).snd =
      ((p.rotate x.1 (List.mem_of_mem_tail x.2)).reverse).snd at hh
    rw [SimpleGraph.Walk.snd_reverse] at hh
    exact False.elim ((hp.rotate (List.mem_of_mem_tail x.2)).snd_ne_penultimate hh)
  · have hh := congrArg (head G) h
    rw [rootedCycleStartDart_head, rootedCycleStartDart_head] at hh
    change ((p.rotate x.1 (List.mem_of_mem_tail x.2)).reverse).snd =
      (p.rotate x.1 (List.mem_of_mem_tail x.2)).snd at hh
    rw [SimpleGraph.Walk.snd_reverse] at hh
    exact False.elim ((hp.rotate (List.mem_of_mem_tail x.2)).snd_ne_penultimate hh.symm)
  · rfl
theorem length_rotate_walk {a : G.Vertex} (p : G.toSimpleGraph.Walk a a)
    (x : G.Vertex) (hx : x ∈ p.support) : (p.rotate x hx).length = p.length := by
  simp only [SimpleGraph.Walk.rotate, SimpleGraph.Walk.length_append]
  have hs := congrArg SimpleGraph.Walk.length (p.take_spec hx)
  rw [SimpleGraph.Walk.length_append] at hs
  omega
theorem rootedOrientedWalk_length {a : G.Vertex} (p : G.toSimpleGraph.Walk a a)
    (x : RootChoices p) (orientation : Bool) :
    (rootedOrientedWalk p x orientation).length = p.length := by
  cases orientation
  · exact length_rotate_walk p x.1 (List.mem_of_mem_tail x.2)
  · simp only [rootedOrientedWalk, Bool.false_eq_true, ↓reduceIte,
      SimpleGraph.Walk.length_reverse]
    exact length_rotate_walk p x.1 (List.mem_of_mem_tail x.2)
noncomputable def rootedCycleRun {a : G.Vertex} (p : G.toSimpleGraph.Walk a a)
    (hp : p.IsCycle) (x : RootChoices p) (orientation : Bool) : AllRuns G p.length :=
  let q := rootedOrientedWalk p x orientation
  let hq := rootedOrientedWalk_cycle p hp x orientation
  let ex := cycle_has_closed_run q hq
  let d := Classical.choose ex
  let r : Run G q.length d d := Classical.choose (Classical.choose_spec ex).2.2
  let hlen : q.length = p.length := rootedOrientedWalk_length p x orientation
  ⟨d, d, hlen ▸ r⟩
theorem rootedCycleRun_darts {a : G.Vertex} (p : G.toSimpleGraph.Walk a a)
    (hp : p.IsCycle) (x : RootChoices p) (orientation : Bool) :
    runDarts G p.length (rootedCycleRun p hp x orientation).2.2 =
      walkDarts G (rootedOrientedWalk p x orientation) ++
        [rootedCycleStartDart p hp x orientation] := by
  dsimp [rootedCycleRun]
  let q := rootedOrientedWalk p x orientation
  let hq := rootedOrientedWalk_cycle p hp x orientation
  let ex := cycle_has_closed_run q hq
  let d := Classical.choose ex
  let r : Run G q.length d d := Classical.choose (Classical.choose_spec ex).2.2
  have hrun := Classical.choose_spec (Classical.choose_spec ex).2.2
  have hlen : q.length = p.length := rootedOrientedWalk_length p x orientation
  change runDarts G p.length (hlen ▸ r) = walkDarts G q ++ [d]
  calc
    runDarts G p.length (hlen ▸ r) =
        runDarts G q.length r := runDarts_cast hlen _
    _ = walkDarts G q ++ [d] := hrun
theorem rotate_walkWord_eq (p : G.toSimpleGraph.Walk v v)
    (h : u ∈ p.support) : walkWord G (p.rotate u h) = walkWord G p := by
  funext e
  simp only [walkWord]
  have hp := (p.rotate_edges u h).perm
  simp [hp.mem_iff]
theorem physicalPair_dart (d : Dart G) :
    physicalPair G d.1 = s(tail G d, head G d) := by
  rcases d with ⟨e, b⟩
  cases b <;> simp [physicalPair, tail, head, Sym2.eq_swap]
theorem physicalPair_dartOfAdj {u v : G.Vertex}
    (h : G.toSimpleGraph.Adj u v) :
    physicalPair G (dartOfAdj G h).1 = s(u, v) := by
  rw [physicalPair_dart, tail_dartOfAdj, head_dartOfAdj]
theorem walkDarts_map_physicalPair {u v : G.Vertex}
    (p : G.toSimpleGraph.Walk u v) :
    (walkDarts G p).map (fun d => physicalPair G d.1) = p.edges := by
  induction p with
  | nil => rfl
  | @cons u v w h q ih =>
      simp [walkDarts, SimpleGraph.Walk.edges, physicalPair_dartOfAdj, ih]
theorem reverse_walkWord_eq (p : G.toSimpleGraph.Walk v v) :
    walkWord G p.reverse = walkWord G p := by
  funext e
  simp only [walkWord]
  have hp : p.reverse.edges.Perm p.edges := by
    rw [SimpleGraph.Walk.edges_reverse]
    exact List.reverse_perm p.edges
  simp [hp.mem_iff]
theorem rootedOrientedWalk_word_eq {a : G.Vertex} (p : G.toSimpleGraph.Walk a a)
    (x : RootChoices p) (orientation : Bool) :
    walkWord G (rootedOrientedWalk p x orientation) = walkWord G p := by
  cases orientation
  · exact rotate_walkWord_eq p (List.mem_of_mem_tail x.2)
  · change walkWord G ((p.rotate x.1 (List.mem_of_mem_tail x.2)).reverse) = walkWord G p
    rw [reverse_walkWord_eq]
    exact rotate_walkWord_eq p (List.mem_of_mem_tail x.2)
theorem card_rootChoices {a : G.Vertex} (p : G.toSimpleGraph.Walk a a)
    (hp : p.IsCycle) : Fintype.card (RootChoices p) = p.length := by
  let e : RootChoices p ≃ {v : G.Vertex // v ∈ p.support.tail.toFinset} := {
    toFun := fun x => ⟨x.1, List.mem_toFinset.2 x.2⟩
    invFun := fun x => ⟨x.1, List.mem_toFinset.1 x.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  calc
    Fintype.card (RootChoices p) = Fintype.card {v : G.Vertex // v ∈ p.support.tail.toFinset} :=
      Fintype.card_congr e
    _ = p.support.tail.toFinset.card := by
      simpa only [Fintype.card_coe]
    _ = p.support.tail.length := List.toFinset_card_of_nodup hp.support_nodup
    _ = p.length := by simp [List.length_tail, SimpleGraph.Walk.length_support]
end Erdos1016.Nonbacktracking
end
end
section
noncomputable section
namespace Erdos1016.Proof.RootedCyclePrefixes
open Erdos1016.Nonbacktracking
open Erdos1016.Proof.WalkPrefix
open Erdos1016.Proof.CollisionSliceInstantiation
variable (G : PhysicalGraph)
private theorem run_one_head_eq_tail {d e : Dart G} (r : Run G 1 d e) :
    head G d = tail G e := by
  rcases r with ⟨u, hu, rest⟩
  have he : u = e := rest.2
  subst e
  exact hu.2.1
private theorem runDarts_one_eq_pair {d e : Dart G} (r : Run G 1 d e) :
    runDarts G 1 r = [d, e] := by
  rcases r with ⟨u, hu, rest⟩
  have he : u = e := rest.2
  subst e
  simp [runDarts]
def rootedCycleEndpointPrefix {ell : ℕ} {v : G.Vertex}
    (c : RootedSimpleCycle G ell)
    (x : RootChoices c.1.2) (hx : x.1 = v) (orientation : Bool) :
    EndpointRuns G (ell - 1) v v := by
  let rr := rootedCycleRun c.1.2 c.2.1 x orientation
  let r : Run G ell rr.1 rr.1 :=
    Eq.ndrec (motive := fun k => Run G k rr.1 rr.1) rr.2.2 c.2.2
  let z := splitRun G (Nat.sub_le ell 1) r
  have hell : 1 ≤ ell := by
    have h := c.2.1.three_le_length
    omega
  have hsub : ell - (ell - 1) = 1 := by omega
  have htail : tail G rr.1 = v := by
    have heq : rr.1 = rootedCycleStartDart c.1.2 c.2.1 x orientation := by
      rfl
    calc
      tail G rr.1 = tail G (rootedCycleStartDart c.1.2 c.2.1 x orientation) :=
        congrArg (tail G) heq
      _ = x.1 := rootedCycleStartDart_tail c.1.2 c.2.1 x orientation
      _ = v := hx
  have hhead : head G z.1 = v := by
    have hlast : head G z.1 = tail G rr.1 := by
      apply run_one_head_eq_tail G
      simpa [hsub] using z.2.2
    exact hlast.trans htail
  refine ⟨⟨rr.1, z.1, z.2.1⟩, ?_⟩
  change (tail G rr.1, head G z.1) = (v, v)
  exact Prod.ext htail hhead
theorem rootedCycleEndpointPrefix_darts {ell : ℕ} {v : G.Vertex}
    (c : RootedSimpleCycle G ell)
    (x : RootChoices c.1.2) (hx : x.1 = v) (orientation : Bool) :
    runDarts G (ell - 1)
        (rootedCycleEndpointPrefix G c x hx orientation).1.2.2 =
      walkDarts G (rootedOrientedWalk c.1.2 x orientation) := by
  let rr := rootedCycleRun c.1.2 c.2.1 x orientation
  let r : Run G ell rr.1 rr.1 :=
    Eq.ndrec (motive := fun k => Run G k rr.1 rr.1) rr.2.2 c.2.2
  let z0 := splitRun G (Nat.sub_le ell 1) r
  have hell : 1 ≤ ell := by
    have h := c.2.1.three_le_length
    omega
  have hsub : ell - (ell - 1) = 1 := by omega
  let suffix : Run G 1 z0.1 rr.1 :=
    Eq.ndrec (motive := fun k => Run G k z0.1 rr.1) z0.2.2 hsub
  let z : (f : Dart G) × Run G (ell - 1) rr.1 f × Run G 1 f rr.1 :=
    ⟨z0.1, z0.2.1, suffix⟩
  have hsplit := runDarts_splitRun G (Nat.sub_le ell 1) r
  have htail : (runDarts G (ell - (ell - 1)) z0.2.2).tail = [rr.1] := by
    calc
      _ = (runDarts G 1 suffix).tail := by
        have hcast : runDarts G 1 suffix =
            runDarts G (ell - (ell - 1)) z0.2.2 := by
          simpa [suffix] using (runDarts_cast hsub z0.2.2)
        rw [← hcast]
      _ = [rr.1] := by
        rw [runDarts_one_eq_pair G suffix]
        simp
  have hclosed : runDarts G ell r =
      walkDarts G (rootedOrientedWalk c.1.2 x orientation) ++ [rr.1] := by
    have h0 := rootedCycleRun_darts c.1.2 c.2.1 x orientation
    have hd : rr.1 = rootedCycleStartDart c.1.2 c.2.1 x orientation := rfl
    calc
      runDarts G ell r =
          runDarts G c.1.2.length (rootedCycleRun c.1.2 c.2.1 x orientation).2.2 := by
            exact (runDarts_cast c.2.2 (rootedCycleRun c.1.2 c.2.1 x orientation).2.2)
      _ = walkDarts G (rootedOrientedWalk c.1.2 x orientation) ++ [rr.1] := by
        rw [h0, hd]
  have hprefix : runDarts G (ell - 1) z0.2.1 =
      walkDarts G (rootedOrientedWalk c.1.2 x orientation) := by
    have hsplit' : runDarts G ell r =
        runDarts G (ell - 1) z0.2.1 ++ [rr.1] := by
      simpa [z0, htail] using hsplit
    have happend := hsplit'.symm.trans hclosed
    exact List.append_cancel_right happend
  change runDarts G (ell - 1) z0.2.1 = _
  exact hprefix
end Erdos1016.Proof.RootedCyclePrefixes
end
end
section
noncomputable section
namespace Erdos1016.Nonbacktracking
open BoundaryDecay
variable (G : PhysicalGraph)
local instance cycleWordToWalkDecidable (p : Prop) : Decidable p := Classical.propDecidable p
theorem exists_cycle_walk_of_cycleWord (C : G.CycleWord) :
    ∃ u : G.Vertex, ∃ (p : G.toSimpleGraph.Walk u u) (hp : p.IsCycle),
      cycleWordOfWalk G p hp = C := by
  classical
  let U := G.usedVertices C.1
  let S := G.selectedGraph C.1
  let H := S.induce (↑U : Set G.Vertex)
  have hHconn : H.Connected := C.2.2.2.1
  have hneighbor_subset (v : U) : S.neighborSet v.1 ⊆ (↑U : Set G.Vertex) := by
    intro w hw
    rcases hw with ⟨e, he, h | h⟩
    · exact (mem_usedVertices C.1 w).2 ⟨e, he, Or.inr h.2⟩
    · exact (mem_usedVertices C.1 w).2 ⟨e, he, Or.inl h.1⟩
  have hneighbor_ncard (v : U) : (H.neighborSet v).ncard = 2 := by
    let e : H.neighborSet v ≃ S.neighborSet v.1 := {
      toFun := fun w => ⟨w.1.1, by
        change S.Adj v.1 w.1.1
        exact w.2⟩
      invFun := fun w => ⟨⟨w.1, hneighbor_subset v w.2⟩, by
        change S.Adj v.1 w.1
        exact w.2⟩
      left_inv := by intro w; apply Subtype.ext; rfl
      right_inv := by intro w; apply Subtype.ext; rfl }
    have hc : Fintype.card (H.neighborSet v) = Fintype.card (S.neighborSet v.1) :=
      Fintype.card_congr e
    calc
      (H.neighborSet v).ncard = Fintype.card (H.neighborSet v) := by
        rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
      _ = Fintype.card (S.neighborSet v.1) := hc
      _ = (S.neighborSet v.1).ncard := by
        rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
      _ = G.selectedDegree C.1 v.1 := (selectedDegree_eq_neighbor_ncard G C.1 v.1).symm
      _ = 2 := C.2.2.2.2 v.1 v.2
  have hcycles : H.IsCycles := by
    intro v hv
    exact hneighbor_ncard v
  obtain ⟨root, hreach⟩ := (SimpleGraph.connected_iff_exists_forall_reachable H).1 hHconn
  let c : H.ConnectedComponent := H.connectedComponentMk root
  have hcomp : root ∈ c.supp := by simp [c]
  have hall (w : U) : w ∈ c.supp := by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    exact SimpleGraph.ConnectedComponent.sound (hreach w).symm
  have hnonempty : (H.neighborSet root).Nonempty := by
    have hcard := hneighbor_ncard root
    exact (Set.ncard_pos (Set.toFinite _)).1 (by rw [hcard]; norm_num)
  obtain ⟨p, hp, hverts⟩ :=
    hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hcomp hnonempty
  let inc : H →g G.toSimpleGraph := {
    toFun := fun v => v.1
    map_rel' := by
      intro a b hab
      change S.Adj a.1 b.1 at hab
      rcases hab with ⟨e, he, h | h⟩
      · exact ⟨e, by simp, Or.inl h⟩
      · exact ⟨e, by simp, Or.inr h⟩ }
  let q := p.map inc
  have hq : q.IsCycle :=
    (SimpleGraph.Walk.map_isCycle_iff_of_injective Subtype.val_injective).2 hp
  have hpverts (x : U) : x ∈ p.toSubgraph.verts := by
    rw [hverts]
    exact hall x
  have hpAdj (x y : U) : p.toSubgraph.Adj x y ↔ H.Adj x y :=
    hp.adj_toSubgraph_iff_of_isCycles hcycles (hpverts x) y
  have hselected (e : G.Edge) :
      S.Adj (G.src e) (G.dst e) ↔ C.1 e ≠ 0 := by
    constructor
    · rintro ⟨f, hf, h | h⟩
      · have hef : f = e := G.simple f e (Or.inl ⟨h.1, h.2⟩)
        simpa [hef] using hf
      · have hef : f = e := G.simple f e (Or.inr h)
        simpa [hef] using hf
    · intro he
      exact ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
  have hword (e : G.Edge) :
      physicalPair G e ∈ q.edges ↔ C.1 e ≠ 0 := by
    constructor
    · intro hqedge
      have hqadj : q.toSubgraph.Adj (G.src e) (G.dst e) := by
        apply SimpleGraph.Subgraph.mem_edgeSet.1
        exact (q.mem_edges_toSubgraph).2 hqedge
      rw [SimpleGraph.Walk.toSubgraph_map] at hqadj
      rw [SimpleGraph.Subgraph.map_adj] at hqadj
      obtain ⟨x, y, hxy, hx, hy⟩ := hqadj
      have hxyS : S.Adj (G.src e) (G.dst e) := by
        have hxyH : H.Adj x y := (hpAdj x y).1 hxy
        change S.Adj x.1 y.1 at hxyH
        rw [← hx, ← hy]
        exact hxyH
      exact (hselected e).1 hxyS
    · intro he
      have hends : G.src e ∈ U ∧ G.dst e ∈ U := by
        constructor
        · exact (mem_usedVertices C.1 (G.src e)).2 ⟨e, he, Or.inl rfl⟩
        · exact (mem_usedVertices C.1 (G.dst e)).2 ⟨e, he, Or.inr rfl⟩
      have hH : H.Adj ⟨G.src e, hends.1⟩ ⟨G.dst e, hends.2⟩ :=
        (hselected e).2 he
      have hP := (hpAdj ⟨G.src e, hends.1⟩ ⟨G.dst e, hends.2⟩).2 hH
      have hmap : (p.toSubgraph.map inc).Adj (G.src e) (G.dst e) := by
        rw [SimpleGraph.Subgraph.map_adj]
        exact ⟨⟨G.src e, hends.1⟩, ⟨G.dst e, hends.2⟩, hP, rfl, rfl⟩
      have hqedge : physicalPair G e ∈ q.toSubgraph.edgeSet := by
        change s(G.src e, G.dst e) ∈ q.toSubgraph.edgeSet
        rw [SimpleGraph.Subgraph.mem_edgeSet, SimpleGraph.Walk.toSubgraph_map]
        exact hmap
      exact (q.mem_edges_toSubgraph).mp hqedge
  have hword_eq : walkWord G q = C.1 := by
    funext e
    have hbin (x : F₂) : x = 0 ∨ x = 1 := by
      exact (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) x
    by_cases he : C.1 e ≠ 0
    · have hqedge := (hword e).2 he
      have hv : C.1 e = 1 := by
        rcases hbin (C.1 e) with hz | hone
        · exact False.elim (he (by rw [hz]))
        · exact hone
      simp [walkWord, hqedge, hv]
    · have hqedge : physicalPair G e ∉ q.edges := fun hh =>
        he ((hword e).1 hh)
      have hv : C.1 e = 0 := by
        exact not_ne_iff.mp he
      simp [walkWord, hqedge, hv]
  have hcycleWord : cycleWordOfWalk G q hq = C := Subtype.ext hword_eq
  exact ⟨root.1, q, hq, hcycleWord⟩
end Erdos1016.Nonbacktracking
end
end
section
noncomputable section
namespace Erdos1016.Nonbacktracking
open BoundaryDecay
local instance cycleWordRunLowerBoundDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p
abbrev CycleWordsAtLength (G : PhysicalGraph) (ℓ : ℕ) :=
  {C : G.CycleWord // BoundaryDecay.Cycle.length C = ℓ}
private theorem exists_cycleWord_representation {G : PhysicalGraph} {ℓ : ℕ}
    (C : CycleWordsAtLength G ℓ) :
    ∃ y : Σ a : G.Vertex, G.toSimpleGraph.Walk a a,
      ∃ hp : y.2.IsCycle, cycleWordOfWalk G y.2 hp = C.1 := by
  obtain ⟨u, p, hp, hword⟩ := exists_cycle_walk_of_cycleWord G C.1
  exact ⟨⟨u, p⟩, hp, hword⟩
private noncomputable def chosenCycleRepresentation {G : PhysicalGraph} {ℓ : ℕ}
    (C : CycleWordsAtLength G ℓ) :
    Σ a : G.Vertex, G.toSimpleGraph.Walk a a :=
  Classical.choose (exists_cycleWord_representation C)
private noncomputable def chosenCycleProof {G : PhysicalGraph} {ℓ : ℕ}
    (C : CycleWordsAtLength G ℓ) : (chosenCycleRepresentation C).2.IsCycle :=
  Classical.choose (Classical.choose_spec (exists_cycleWord_representation C))
private theorem chosenCycleWord_eq {G : PhysicalGraph} {ℓ : ℕ}
    (C : CycleWordsAtLength G ℓ) :
    cycleWordOfWalk G (chosenCycleRepresentation C).2 (chosenCycleProof C) = C.1 :=
  Classical.choose_spec (Classical.choose_spec (exists_cycleWord_representation C))
noncomputable def chosenRootedSimpleCycle {G : PhysicalGraph} {ℓ : ℕ}
    (C : CycleWordsAtLength G ℓ) : RootedSimpleCycle G ℓ := by
  let y := chosenCycleRepresentation C
  let hp := chosenCycleProof C
  have hword := chosenCycleWord_eq C
  have hlen : y.2.length = ℓ := by
    calc
      y.2.length = BoundaryDecay.Cycle.length (cycleWordOfWalk G y.2 hp) :=
        (cycleWordOfWalk_length G y.2 hp).symm
      _ = BoundaryDecay.Cycle.length C.1 := congrArg BoundaryDecay.Cycle.length hword
      _ = ℓ := C.2
  exact ⟨y, hp, hlen⟩
theorem chosenRootedSimpleCycle_word {G : PhysicalGraph} {ℓ : ℕ}
    (C : CycleWordsAtLength G ℓ) :
    cycleWordOfWalk G (chosenRootedSimpleCycle C).1.2
      (chosenRootedSimpleCycle C).2.1 = C.1 := by
  simpa [chosenRootedSimpleCycle, chosenCycleRepresentation, chosenCycleProof] using
    chosenCycleWord_eq C
end Erdos1016.Nonbacktracking
end
end
section
noncomputable section
namespace Erdos1016.Nonbacktracking
variable {G : PhysicalGraph}
local instance seamStripDecidable (p : Prop) : Decidable p := Classical.propDecidable p
def reverseRun : ∀ {k : ℕ} {d e : Dart G}, Run G k d e →
    Run G k (reverse G e) (reverse G d)
  | 0, d, e, r => ⟨(), congrArg (reverse G) r.2.symm⟩
  | k + 1, d, e, r => by
      rcases r with ⟨u, hu, rest⟩
      exact run_append_step k (reverseRun rest)
        ((next_reverse G d u).mp hu.2)
theorem runDarts_reverseRun : ∀ {k : ℕ} {d e : Dart G}
    (r : Run G k d e),
    runDarts G k (reverseRun r) =
      (runDarts G k r).reverse.map (reverse G) := by
  intro k
  induction k with
  | zero =>
      intro d e r
      have hde : d = e := r.2
      subst e
      simp [reverseRun, runDarts]
  | succ k ih =>
      intro d e r
      rcases r with ⟨u, hu, rest⟩
      simp only [reverseRun]
      rw [run_append_step_darts, ih]
      simp [runDarts, List.map_append]
theorem runDarts_castStart (k : ℕ) {d d' e : Dart G}
    (hd : d = d') (r : Run G k d e) :
    runDarts G k (cast (congrArg (fun x : Dart G => Run G k x e) hd) r) =
      runDarts G k r := by
  cases hd
  rfl
def seamStrip (n : ℕ) {d : Dart G}
    (r : Run G (n + 2) d (reverse G d)) : AllRuns G n :=
  let rr := reverseRun r.2.2
  let hstart : reverse G (reverse G r.1) = r.1 := reverse_reverse G r.1
  ⟨r.1, reverse G rr.1,
    cast (congrArg (fun x : Dart G => Run G n x (reverse G rr.1)) hstart)
      (reverseRun rr.2.2)⟩
theorem seamStrip_darts (n : ℕ) {d : Dart G}
    (r : Run G (n + 2) d (reverse G d)) :
    runDarts G (n + 2) r =
      [d] ++ runDarts G n (seamStrip n r).2.2 ++ [reverse G d] := by
  rcases r with ⟨u, hu, rest⟩
  let rr := reverseRun rest
  have hcore : runDarts G n (seamStrip n ⟨u, hu, rest⟩).2.2 =
      runDarts G n (reverseRun rr.2.2) := by
    dsimp [seamStrip]
    exact runDarts_castStart n (reverse_reverse G u) _
  have hreverse : runDarts G (n + 1) rr =
      (runDarts G (n + 1) rest).reverse.map (reverse G) := by
    simpa [rr] using runDarts_reverseRun rest
  have hsplit : runDarts G (n + 1) rr = d :: runDarts G n rr.2.2 := by
    simp [runDarts, rr, reverse_reverse]
  rw [hsplit] at hreverse
  have htail : runDarts G (n + 1) rest =
      runDarts G n (reverseRun rr.2.2) ++ [reverse G d] := by
    have h := congrArg (fun xs : List (Dart G) => xs.reverse.map (reverse G)) hreverse
    have h0 : runDarts G (n + 1) rest =
        (runDarts G n rr.2.2).reverse.map (reverse G) ++ [reverse G d] := by
      simpa [Function.comp_def] using h.symm
    rw [runDarts_reverseRun]
    exact h0
  rw [hcore]
  change d :: runDarts G (n + 1) rest =
    [d] ++ runDarts G n (reverseRun rr.2.2) ++ [reverse G d]
  rw [htail]
  simp [List.append_assoc]
abbrev SeamRuns (n : ℕ) :=
  Σ d : Dart G, Run G (n + 2) d (reverse G d)
def seamCoreEncoding (n : ℕ) : SeamRuns (G := G) n → Σ d : Dart G, AllRuns G n
  | ⟨d, r⟩ => ⟨d, seamStrip n r⟩
theorem seamCoreEncoding_injective (n : ℕ) :
    Function.Injective (seamCoreEncoding (G := G) n) := by
  intro p q hpq
  rcases p with ⟨d, r⟩
  rcases q with ⟨e, s⟩
  change (⟨d, seamStrip n r⟩ : Σ d : Dart G, AllRuns G n) =
    ⟨e, seamStrip n s⟩ at hpq
  have hde : d = e := congrArg Sigma.fst hpq
  subst e
  have hcore : seamStrip n r = seamStrip n s := congrArg Sigma.snd hpq
  have hcoreDarts := congrArg (fun p : AllRuns G n => runDarts G n p.2.2) hcore
  change runDarts G n (seamStrip n r).2.2 =
    runDarts G n (seamStrip n s).2.2 at hcoreDarts
  have hlist : runDarts G (n + 2) r = runDarts G (n + 2) s := by
    rw [seamStrip_darts, seamStrip_darts, hcoreDarts]
  have hall : (⟨d, reverse G d, r⟩ : AllRuns G (n + 2)) =
      ⟨d, reverse G d, s⟩ :=
    (allRuns_darts_injective (G := G) (n + 2)) hlist
  cases hall
  rfl
def seamPredecessorEquiv (e : Dart G) :
    {d : Dart G // Next G d e} ≃ {f : Dart G // Next G (reverse G e) f} where
  toFun d := ⟨reverse G d.1, (next_reverse G d.1 e).mp d.2⟩
  invFun f := ⟨reverse G f.1, by
    have hf : Next G (reverse G e) (reverse G (reverse G f.1)) := by
      simpa using f.2
    exact (next_reverse G (reverse G f.1) e).mpr hf⟩
  left_inv d := by simp
  right_inv f := by simp
theorem seamPredecessor_card_eq (e : Dart G) :
    Fintype.card {d : Dart G // Next G d e} =
      (successors G (reverse G e)).card := by
  calc
    Fintype.card {d : Dart G // Next G d e} =
        Fintype.card {f : Dart G // Next G (reverse G e) f} :=
      Fintype.card_congr (seamPredecessorEquiv (G := G) e)
    _ = (successors G (reverse G e)).card := by
      classical
      simpa [successors] using
        (Fintype.card_subtype (fun f : Dart G => Next G (reverse G e) f))
theorem seamPredecessor_card_le_two (hmax : ∀ v, G.degree v ≤ 3) (e : Dart G) :
    Fintype.card {d : Dart G // Next G d e} ≤ 2 := by
  rw [seamPredecessor_card_eq]
  rw [successors_card]
  have h := hmax (tail G e)
  simpa [head_reverse] using Nat.sub_le_sub_right h 1
theorem seamStrip_boundary_steps (n : ℕ) {d : Dart G}
    (r : Run G (n + 2) d (reverse G d)) :
    Next G d (seamStrip n r).1 ∧
      Next G (seamStrip n r).2.1 (reverse G d) := by
  let rr := reverseRun r.2.2
  change Next G d r.1 ∧ Next G (reverse G rr.1) (reverse G d)
  have hrr : Next G d rr.1 := by simpa using rr.2.1.2
  exact ⟨r.2.1.2, (next_reverse G d rr.1).mp hrr⟩
theorem seamStrip_preserves_closed_endpoints (n : ℕ) {d : Dart G}
    (r : Run G (n + 2) d (reverse G d)) :
    tail G (seamStrip n r).1 = head G (seamStrip n r).2.1 := by
  have hsteps := seamStrip_boundary_steps (G := G) n r
  rcases hsteps with ⟨hfirst, hlast⟩
  calc
    tail G (seamStrip n r).1 = head G d := hfirst.1.symm
    _ = tail G (reverse G d) := by simp
    _ = head G (seamStrip n r).2.1 := hlast.1.symm
abbrev ClosedEndpointRuns (k : ℕ) :=
  {p : AllRuns G k // tail G p.1 = head G p.2.1}
abbrev SeamedClosedEndpointRuns (k : ℕ) :=
  {p : ClosedEndpointRuns (G := G) k // p.1.2.1 = reverse G p.1.1}
abbrev ClosedSeamRuns (n : ℕ) := SeamedClosedEndpointRuns (G := G) (n + 2)
def seamClosedEquiv (n : ℕ) : SeamRuns (G := G) n ≃ ClosedSeamRuns (G := G) n where
  toFun x := by
    rcases x with ⟨d, r⟩
    exact ⟨⟨⟨d, reverse G d, r⟩, by simp⟩, rfl⟩
  invFun z := by
    rcases z with ⟨⟨⟨d, e, r⟩, hclosed⟩, hseam⟩
    exact ⟨d, hseam ▸ r⟩
  left_inv x := by
    rcases x with ⟨d, r⟩
    rfl
  right_inv z := by
    rcases z with ⟨⟨⟨d, e, r⟩, hclosed⟩, hseam⟩
    change e = reverse G d at hseam
    subst e
    apply Subtype.ext
    apply Subtype.ext
    rfl
abbrev ReducedClosedEndpointRuns (k : ℕ) :=
  {p : ClosedEndpointRuns (G := G) k // p.1.2.1 ≠ reverse G p.1.1}
theorem reverse_ne_self (d : Dart G) : reverse G d ≠ d := by
  rcases d with ⟨e, b⟩
  cases b <;> simp [reverse]
theorem run_zero_seam_impossible {d e : Dart G} (r : Run G 0 d e) :
    e ≠ reverse G d := by
  intro h
  have hde : d = e := r.2
  exact reverse_ne_self (G := G) d (hde.trans h).symm
theorem run_one_seam_impossible {d e : Dart G} (r : Run G 1 d e) :
    e ≠ reverse G d := by
  intro h
  rcases r with ⟨u, hu, rest⟩
  have heu : u = e := rest.2
  have hnext : Next G d (reverse G d) := by simpa [heu, h] using hu.2
  exact hnext.2 rfl
theorem closedEndpointRuns_card_le_reduced_add_seamed (k : ℕ) :
    Fintype.card (ClosedEndpointRuns (G := G) k) ≤
      Fintype.card (ReducedClosedEndpointRuns (G := G) k) +
        Fintype.card (SeamedClosedEndpointRuns (G := G) k) := by
  classical
  let reduced : ClosedEndpointRuns (G := G) k → Prop :=
    fun p => p.1.2.1 ≠ reverse G p.1.1
  let seamed : ClosedEndpointRuns (G := G) k → Prop :=
    fun p => p.1.2.1 = reverse G p.1.1
  have hcover : ∀ p, reduced p ∨ seamed p := by
    intro p
    rcases Classical.em (seamed p) with hs | hr
    · exact Or.inr hs
    · exact Or.inl hr
  have hinj : Function.Injective (fun p : ClosedEndpointRuns (G := G) k =>
      (⟨p, hcover p⟩ : {p : ClosedEndpointRuns (G := G) k // reduced p ∨ seamed p})) := by
    intro p q h
    exact congrArg Subtype.val h
  calc
    Fintype.card (ClosedEndpointRuns (G := G) k) ≤
        Fintype.card {p : ClosedEndpointRuns (G := G) k // reduced p ∨ seamed p} :=
      Fintype.card_le_of_injective _ hinj
    _ ≤ Fintype.card {p : ClosedEndpointRuns (G := G) k // reduced p} +
        Fintype.card {p : ClosedEndpointRuns (G := G) k // seamed p} :=
      Fintype.card_subtype_or reduced seamed
end Erdos1016.Nonbacktracking
end
end
section
noncomputable section
namespace Erdos1016.Proof.CyclicRunCollisionSlice
open Erdos1016.Nonbacktracking
local instance collisionSliceDecidable (p : Prop) : Decidable p := Classical.propDecidable p
def CyclicRuns (G : PhysicalGraph) (ell : ℕ) :=
  {p : ClosedEndpointRuns (G := G) (ell - 1) //
    Next G p.1.2.1 p.1.1}
def cyclicRunWalk (G : PhysicalGraph) (ell : ℕ)
    (p : CyclicRuns G ell) : G.toSimpleGraph.Walk
      (tail G p.1.1.1) (tail G p.1.1.1) :=
  (runWalk G (ell - 1) p.1.1.2.2).copy rfl p.1.2.symm
def NonsimpleCyclicRuns (G : PhysicalGraph) (ell : ℕ) :=
  {p : CyclicRuns G ell // ¬ (cyclicRunWalk G ell p).IsCycle}
noncomputable instance cyclicRunsFintype (G : PhysicalGraph) (ell : ℕ) :
    Fintype (CyclicRuns G ell) := by
  classical
  letI : Fintype (AllRuns G (ell - 1)) := inferInstance
  letI : Fintype (ClosedEndpointRuns (G := G) (ell - 1)) :=
    Fintype.subtype
      (Finset.univ.filter fun x : AllRuns G (ell - 1) =>
        tail G x.1 = head G x.2.1)
      (by intro x; simp [ClosedEndpointRuns])
  exact Fintype.subtype
    (Finset.univ.filter fun x : ClosedEndpointRuns (G := G) (ell - 1) =>
      Next G x.1.2.1 x.1.1)
    (by intro x; simp [CyclicRuns])
noncomputable instance nonsimpleCyclicRunsFintype (G : PhysicalGraph) (ell : ℕ) :
    Fintype (NonsimpleCyclicRuns G ell) := by
  classical
  exact Fintype.subtype
    (Finset.univ.filter fun x : CyclicRuns G ell =>
      ¬ (cyclicRunWalk G ell x).IsCycle)
    (by intro x; simp [NonsimpleCyclicRuns])
def ordinaryClosedRunCount (G : PhysicalGraph) (a : ℕ) : ℕ :=
  Fintype.card (ClosedEndpointRuns (G := G) (a - 1))
def V (G : PhysicalGraph) (a : ℕ) : ℝ :=
  (ordinaryClosedRunCount G a : ℝ) * (1 / 2 : ℝ) ^ a
def bad (G : PhysicalGraph) (ell : ℕ) : ℝ :=
  (Fintype.card (NonsimpleCyclicRuns G ell) : ℝ) * (1 / 2 : ℝ) ^ ell
theorem bad_le_of_split_count
    (G : PhysicalGraph) (ell s : ℕ)
    (hsle : s ≤ ell)
    (hraw : (Fintype.card (NonsimpleCyclicRuns G ell) : ℝ) ≤
      (3 / 2 : ℝ) * (ell : ℝ) * (2 : ℝ) ^ (ell - s) *
        (∑ a ∈ Finset.Icc 1 (ell - 1), V G a)) :
    bad G ell ≤
      (3 / 2 : ℝ) * (ell : ℝ) * (1 / 2 : ℝ) ^ s *
        (∑ a ∈ Finset.Icc 1 (ell - 1), V G a) := by
  unfold bad
  have hpow : (2 : ℝ) ^ (ell - s) * (1 / 2 : ℝ) ^ ell =
      (1 / 2 : ℝ) ^ s := by
    let k := ell - s
    have hidx : k + s = ell := by dsimp [k]; omega
    have hsub : ell - s = k := by dsimp [k]
    have hcancel : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      (2 : ℝ) ^ (ell - s) * (1 / 2 : ℝ) ^ ell =
          (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k + s) := by rw [hsub, hidx]
      _ = (2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ s) := by rw [pow_add]
      _ = ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) *
          (1 / 2 : ℝ) ^ s := by ring
      _ = (1 / 2 : ℝ) ^ s := by rw [hcancel]; norm_num
  have hmul := mul_le_mul_of_nonneg_right hraw
    (by positivity : 0 ≤ (1 / 2 : ℝ) ^ ell)
  calc
    (Fintype.card (NonsimpleCyclicRuns G ell) : ℝ) * (1 / 2 : ℝ) ^ ell ≤
        ((3 / 2 : ℝ) * (ell : ℝ) * (2 : ℝ) ^ (ell - s) *
          (∑ a ∈ Finset.Icc 1 (ell - 1), V G a)) * (1 / 2 : ℝ) ^ ell := hmul
    _ = (3 / 2 : ℝ) * (ell : ℝ) * (1 / 2 : ℝ) ^ s *
          (∑ a ∈ Finset.Icc 1 (ell - 1), V G a) := by
      calc
        _ = ((3 / 2 : ℝ) * (ell : ℝ) *
            ((2 : ℝ) ^ (ell - s) * (1 / 2 : ℝ) ^ ell)) *
            (∑ a ∈ Finset.Icc 1 (ell - 1), V G a) := by ring
        _ = _ := by rw [hpow]
end Erdos1016.Proof.CyclicRunCollisionSlice
end
end
section
noncomputable section
namespace Erdos1016.Proof.CollisionSplitCodes
open Erdos1016.Proof.CyclicRunCollisionSlice
open Erdos1016.Proof.WalkPrefix
open Erdos1016.Nonbacktracking
abbrev SplitLength (ell s : ℕ) :=
  {a : Fin ell // 1 ≤ a.val ∧ s < ell - a.val}
abbrev SplitCodeFiber (G : PhysicalGraph) (ell s : ℕ)
    (a : SplitLength ell s) :=
  Σ u : ClosedEndpointRuns (G := G) (a.val - 1),
    StartingRuns G (ell - a.val - s - 1) (tail G u.1.1)
theorem splitCodeFiber_card_le_of_max_degree
    (G : PhysicalGraph) (ell s : ℕ)
    (hmax : ∀ v, G.degree v ≤ 3)
    (a : SplitLength ell s) :
    Fintype.card (SplitCodeFiber G ell s a) ≤
      Fintype.card (ClosedEndpointRuns (G := G) (a.val - 1)) *
        (3 * 2 ^ (ell - a.val - s - 1)) := by
  classical
  rw [Fintype.card_sigma]
  calc
    (∑ u : ClosedEndpointRuns (G := G) (a.val - 1),
        Fintype.card (StartingRuns G (ell - a.val - s - 1) (tail G u.1.1))) ≤
      ∑ _u : ClosedEndpointRuns (G := G) (a.val - 1),
        3 * 2 ^ (ell - a.val - s - 1) := by
          apply Finset.sum_le_sum
          intro u hu
          exact startingRuns_card_le_of_max_degree G hmax
            (ell - a.val - s - 1) (tail G u.1.1)
    _ = Fintype.card (ClosedEndpointRuns (G := G) (a.val - 1)) *
          (3 * 2 ^ (ell - a.val - s - 1)) := by simp
abbrev PositionedSplitCodeFiber (G : PhysicalGraph) (ell s : ℕ)
    (a : SplitLength ell s) :=
  Fin ell × SplitCodeFiber G ell s a
theorem positionedSplitCodeFiber_card_le_of_max_degree
    (G : PhysicalGraph) (ell s : ℕ)
    (hmax : ∀ v, G.degree v ≤ 3)
    (a : SplitLength ell s) :
    Fintype.card (PositionedSplitCodeFiber G ell s a) ≤
      ell * Fintype.card (ClosedEndpointRuns (G := G) (a.val - 1)) *
        (3 * 2 ^ (ell - a.val - s - 1)) := by
  rw [Fintype.card_prod, Fintype.card_fin]
  calc
    ell * Fintype.card (SplitCodeFiber G ell s a) ≤
        ell * (Fintype.card (ClosedEndpointRuns (G := G) (a.val - 1)) *
          (3 * 2 ^ (ell - a.val - s - 1))) :=
      Nat.mul_le_mul_left ell (splitCodeFiber_card_le_of_max_degree G ell s hmax a)
    _ = ell * Fintype.card (ClosedEndpointRuns (G := G) (a.val - 1)) *
        (3 * 2 ^ (ell - a.val - s - 1)) := by ring
theorem card_bad_runs_le_of_positioned_split_code
    (G : PhysicalGraph) (ell s : ℕ)
    (code : NonsimpleCyclicRuns G ell →
      Σ a : SplitLength ell s, PositionedSplitCodeFiber G ell s a)
    (hcode : Function.Injective code)
    (weight : SplitLength ell s → ℝ)
    (hfiber : ∀ a, (Fintype.card (PositionedSplitCodeFiber G ell s a) : ℝ) ≤
      weight a)
    (target : ℝ)
    (hsum : (∑ a, weight a) ≤ target) :
    (Fintype.card (NonsimpleCyclicRuns G ell) : ℝ) ≤ target := by
  have hcard := Fintype.card_le_of_injective code hcode
  have hcast : (Fintype.card (NonsimpleCyclicRuns G ell) : ℝ) ≤
      (Fintype.card (Σ a : SplitLength ell s,
        PositionedSplitCodeFiber G ell s a) : ℝ) := by exact_mod_cast hcard
  have hsigma : (Fintype.card (Σ a : SplitLength ell s,
        PositionedSplitCodeFiber G ell s a) : ℝ) =
      ∑ a, (Fintype.card (PositionedSplitCodeFiber G ell s a) : ℝ) := by
    rw [Fintype.card_sigma]
    norm_cast
  calc
    (Fintype.card (NonsimpleCyclicRuns G ell) : ℝ) ≤
        (Fintype.card (Σ a : SplitLength ell s,
          PositionedSplitCodeFiber G ell s a) : ℝ) := hcast
    _ = ∑ a, (Fintype.card (PositionedSplitCodeFiber G ell s a) : ℝ) := hsigma
    _ ≤ ∑ a, weight a := by
      apply Finset.sum_le_sum
      intro a ha
      exact hfiber a
    _ ≤ target := hsum
end Erdos1016.Proof.CollisionSplitCodes
end
end
section
noncomputable section
namespace Erdos1016.Proof.CyclicRunSplitCodeArithmetic
open Erdos1016.Proof.CyclicRunCollisionSlice
open Erdos1016.Proof.CollisionSplitCodes
open Erdos1016.Proof.WalkPrefix
open Erdos1016.Nonbacktracking
abbrev ValidSplitLength (ell s : ℕ) :=
  {a : ℕ // a ∈ (Finset.Icc 1 (ell - 1)).filter (fun a => s < ell - a)}
def splitLengthEquiv (ell s : ℕ) : SplitLength ell s ≃ ValidSplitLength ell s where
  toFun a := ⟨a.val.val, by
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · constructor
      · exact a.property.1
      · have hlt : a.val.val < ell := a.val.isLt
        omega
    · exact a.property.2⟩
  invFun a := ⟨⟨a.val, by
      have hmem := a.property
      simp only [Finset.mem_filter, Finset.mem_Icc] at hmem
      omega⟩,
    by
      have hmem := a.property
      simp only [Finset.mem_filter, Finset.mem_Icc] at hmem
      exact ⟨hmem.1.1, hmem.2⟩⟩
  left_inv := by intro a; apply Subtype.ext; rfl
  right_inv := by intro a; apply Subtype.ext; rfl
private def splitCodeWeight (G : PhysicalGraph) (ell s : ℕ)
    (a : SplitLength ell s) : ℝ :=
  (ell : ℝ) * (Fintype.card (ClosedEndpointRuns (G := G) (a.val.val - 1)) : ℝ) *
    (3 : ℝ) * (2 : ℝ) ^ (ell - a.val.val - s - 1)
private def splitCodeWeightAt (G : PhysicalGraph) (ell s a : ℕ) : ℝ :=
  (ell : ℝ) * (Fintype.card (ClosedEndpointRuns (G := G) (a - 1)) : ℝ) *
    (3 : ℝ) * (2 : ℝ) ^ (ell - a - s - 1)
private theorem splitCodeWeight_fiber_bound (G : PhysicalGraph)
    (ell s : ℕ) (hmax : ∀ v, G.degree v ≤ 3)
    (a : SplitLength ell s) :
    (Fintype.card (PositionedSplitCodeFiber G ell s a) : ℝ) ≤
      splitCodeWeight G ell s a := by
  have hnat := positionedSplitCodeFiber_card_le_of_max_degree G ell s hmax a
  have hcast :
      (Fintype.card (PositionedSplitCodeFiber G ell s a) : ℝ) ≤
        ((ell * Fintype.card (ClosedEndpointRuns (G := G) (a.val.val - 1)) *
          (3 * 2 ^ (ell - a.val.val - s - 1)) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  calc
    (Fintype.card (PositionedSplitCodeFiber G ell s a) : ℝ) ≤
        ((ell * Fintype.card (ClosedEndpointRuns (G := G) (a.val.val - 1)) *
          (3 * 2 ^ (ell - a.val.val - s - 1)) : ℕ) : ℝ) := hcast
    _ = splitCodeWeight G ell s a := by
      simp only [splitCodeWeight, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
      ring
private theorem splitCodeWeight_sum_le (G : PhysicalGraph) (ell s : ℕ) :
    (∑ a : SplitLength ell s, splitCodeWeight G ell s a) ≤
      (3 / 2 : ℝ) * (ell : ℝ) * (2 : ℝ) ^ (ell - s) *
        (∑ a ∈ Finset.Icc 1 (ell - 1), V G a) := by
  classical
  let e := splitLengthEquiv ell s
  let interval := Finset.Icc 1 (ell - 1)
  let filtered := interval.filter (fun a => s < ell - a)
  have hsubtype :
      (∑ a : ValidSplitLength ell s, splitCodeWeightAt G ell s a.val) =
        ∑ a ∈ filtered, splitCodeWeightAt G ell s a := by
    symm
    apply Finset.sum_subtype filtered
    intro a
    rfl
  have hequiv :
      (∑ a : SplitLength ell s, splitCodeWeight G ell s a) =
        ∑ a : ValidSplitLength ell s, splitCodeWeightAt G ell s a.val := by
    apply Fintype.sum_equiv e
    intro a
    change (ell : ℝ) *
        (Fintype.card (ClosedEndpointRuns (G := G) (a.val.val - 1)) : ℝ) *
          (3 : ℝ) * (2 : ℝ) ^ (ell - a.val.val - s - 1) =
      (ell : ℝ) *
        (Fintype.card (ClosedEndpointRuns (G := G) ((e a).val - 1)) : ℝ) *
          (3 : ℝ) * (2 : ℝ) ^ (ell - (e a).val - s - 1)
    rfl
  rw [hequiv, hsubtype]
  let K := (3 / 2 : ℝ) * (ell : ℝ) * (2 : ℝ) ^ (ell - s)
  have hterm (a : ℕ) (ha : a ∈ interval) (hvalid : s < ell - a) :
      splitCodeWeightAt G ell s a = K * V G a := by
    have hle : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hsum : (ell - a - s - 1) + a = ell - s - 1 := by omega
    have hcancel : (2 : ℝ) ^ a * (1 / 2 : ℝ) ^ a = 1 := by
      rw [← mul_pow]
      norm_num
    have hpow : (2 : ℝ) ^ (ell - a - s - 1) =
        (2 : ℝ) ^ (ell - s - 1) * (1 / 2 : ℝ) ^ a := by
      calc
        (2 : ℝ) ^ (ell - a - s - 1) =
            (2 : ℝ) ^ (ell - a - s - 1) * 1 := by ring
        _ = (2 : ℝ) ^ (ell - a - s - 1) *
            ((2 : ℝ) ^ a * (1 / 2 : ℝ) ^ a) := by rw [hcancel]
        _ = ((2 : ℝ) ^ (ell - a - s - 1) * (2 : ℝ) ^ a) *
            (1 / 2 : ℝ) ^ a := by ring
        _ = (2 : ℝ) ^ (ell - s - 1) * (1 / 2 : ℝ) ^ a := by
          rw [← pow_add, hsum]
    have hpowSucc : (2 : ℝ) ^ (ell - s) =
        (2 : ℝ) ^ (ell - s - 1) * 2 := by
      have hn : ell - s - 1 + 1 = ell - s := by omega
      calc
        (2 : ℝ) ^ (ell - s) = (2 : ℝ) ^ (ell - s - 1 + 1) :=
          congrArg (fun n : ℕ => (2 : ℝ) ^ n) hn.symm
        _ = (2 : ℝ) ^ (ell - s - 1) * (2 : ℝ) ^ 1 := by rw [pow_add]
        _ = (2 : ℝ) ^ (ell - s - 1) * 2 := by norm_num
    rw [splitCodeWeightAt, V, ordinaryClosedRunCount]
    dsimp [K]
    rw [hpow]
    rw [hpowSucc]
    ring
  calc
    (∑ a ∈ filtered, splitCodeWeightAt G ell s a) =
        ∑ a ∈ filtered, K * V G a := by
          apply Finset.sum_congr rfl
          intro a ha
          exact hterm a ((Finset.mem_filter.mp ha).1) ((Finset.mem_filter.mp ha).2)
    _ ≤ ∑ a ∈ interval, K * V G a := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro a ha hnot
      have hV : 0 ≤ V G a := by
        unfold V ordinaryClosedRunCount
        positivity
      dsimp [K]
      positivity
    _ = (3 / 2 : ℝ) * (ell : ℝ) * (2 : ℝ) ^ (ell - s) *
        (∑ a ∈ Finset.Icc 1 (ell - 1), V G a) := by
          change (∑ a ∈ interval, K * V G a) = K * (∑ a ∈ interval, V G a)
          rw [Finset.mul_sum]
theorem bad_runs_card_le_of_positioned_split_code_of_max_degree
    (G : PhysicalGraph) (ell s : ℕ)
    (hmax : ∀ v, G.degree v ≤ 3)
    (code : NonsimpleCyclicRuns G ell →
      Σ a : SplitLength ell s, PositionedSplitCodeFiber G ell s a)
    (hcode : Function.Injective code) :
    (Fintype.card (NonsimpleCyclicRuns G ell) : ℝ) ≤
      (3 / 2 : ℝ) * (ell : ℝ) * (2 : ℝ) ^ (ell - s) *
        (∑ a ∈ Finset.Icc 1 (ell - 1), V G a) := by
  let weight : SplitLength ell s → ℝ := splitCodeWeight G ell s
  have hfiber : ∀ a, (Fintype.card (PositionedSplitCodeFiber G ell s a) : ℝ) ≤
      weight a := by
    intro a
    exact splitCodeWeight_fiber_bound G ell s hmax a
  simpa [weight] using card_bad_runs_le_of_positioned_split_code
    G ell s code hcode weight hfiber _ (splitCodeWeight_sum_le G ell s)
end Erdos1016.Proof.CyclicRunSplitCodeArithmetic
end
end
section
noncomputable section
namespace Erdos1016.Proof.CyclicRunCollisionGeometry
open Erdos1016.Nonbacktracking
open Erdos1016.Proof.CyclicRunCollisionSlice
local instance cyclicRunCollisionGeometryDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p
variable {V : Type*} {G : SimpleGraph V}
theorem take_length_at_index {u v : V} (p : G.Walk u v) (i : ℕ) :
    (p.take i).length = min i p.length := by
  induction p generalizing i with
  | nil => cases i <;> simp [SimpleGraph.Walk.take]
  | @cons a b c h q ih =>
      cases i with
      | zero => simp [SimpleGraph.Walk.take]
      | succ i =>
          simp only [SimpleGraph.Walk.take, SimpleGraph.Walk.length_cons,
            SimpleGraph.Walk.getVert_cons_succ, ih]
          omega
theorem drop_length_at_index {u v : V} (p : G.Walk u v) (i : ℕ) :
    (p.drop i).length = p.length - i := by
  induction p generalizing i with
  | nil => cases i <;> simp [SimpleGraph.Walk.drop]
  | @cons a b c h q ih =>
      cases i with
      | zero => simp [SimpleGraph.Walk.drop]
      | succ i =>
          simp only [SimpleGraph.Walk.drop, SimpleGraph.Walk.length_cons,
            SimpleGraph.Walk.getVert_cons_succ, ih]
          omega
theorem getVert_drop_at_index {u v : V} (p : G.Walk u v) (i j : ℕ) :
    (p.drop i).getVert j = p.getVert (i + j) := by
  induction p generalizing i j with
  | nil => simp [SimpleGraph.Walk.drop, SimpleGraph.Walk.getVert]
  | @cons a b c h q ih =>
      cases i with
      | zero => simp [SimpleGraph.Walk.drop]
      | succ i =>
          simp only [SimpleGraph.Walk.drop, SimpleGraph.Walk.getVert]
          rw [ih]
          rw [show i + 1 + j = (i + j) + 1 by omega,
            SimpleGraph.Walk.getVert]
def walkSteps {u v : V} : G.Walk u v → List (V × V)
  | .nil => []
  | .cons h q => (u, q.getVert 0) :: walkSteps q
theorem walkSteps_copy {u v u' v' : V} (p : G.Walk u v)
    (hu : u = u') (hv : v = v') :
    walkSteps (p.copy hu hv) = walkSteps p := by
  subst u'
  subst v'
  rfl
theorem walkSteps_take {u v : V} (p : G.Walk u v) (i : ℕ) :
    walkSteps (p.take i) = (walkSteps p).take i := by
  induction p generalizing i with
  | nil => cases i <;> simp [SimpleGraph.Walk.take, walkSteps]
  | cons h q ih =>
      cases i with
      | zero => simp [SimpleGraph.Walk.take, walkSteps_copy, walkSteps]
      | succ i => simp [SimpleGraph.Walk.take, walkSteps, ih]
theorem walkSteps_drop {u v : V} (p : G.Walk u v) (i : ℕ) :
    walkSteps (p.drop i) = (walkSteps p).drop i := by
  induction p generalizing i with
  | nil => cases i <;> simp [SimpleGraph.Walk.drop, walkSteps]
  | cons h q ih =>
      cases i with
      | zero => simp [SimpleGraph.Walk.drop, walkSteps_copy, walkSteps]
      | succ i => simp [SimpleGraph.Walk.drop, walkSteps, ih]
theorem walkSteps_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    walkSteps (p.append q) = walkSteps p ++ walkSteps q := by
  induction p with
  | nil => simp [SimpleGraph.Walk.append, walkSteps]
  | cons h p ih => simp [SimpleGraph.Walk.append, walkSteps, SimpleGraph.Walk.support_cons,
      ih]
theorem eq_of_walkSteps {u v : V} (p q : G.Walk u v)
    (hsteps : walkSteps p = walkSteps q) : p = q := by
  induction p with
  | nil =>
      cases q with
      | nil => rfl
      | cons h q => simp [walkSteps] at hsteps
  | @cons a b c h p ih =>
      cases q with
      | nil => simp [walkSteps] at hsteps
      | @cons _ b' _ h' q =>
          have hparts := List.cons.inj hsteps
          have hnext : b = b' := by
            have h := congrArg Prod.snd hparts.1
            simpa using h
          subst b'
          have hadj : h = h' := Subsingleton.elim _ _
          subst h'
          have htail : walkSteps p = walkSteps q := hparts.2
          have hwalk : p = q := ih q htail
          subst q
          rfl
theorem list_eq_of_drop_take_rotation {α : Type*} (l : List α) (n : ℕ)
    (hn : n ≤ l.length) :
    l = (l.drop n ++ l.take n).drop (l.length - n) ++
      (l.drop n ++ l.take n).take (l.length - n) := by
  have hrotate : l.rotate n = l.drop n ++ l.take n :=
    List.rotate_eq_drop_append_take hn
  have hback : (l.rotate n).rotate (l.length - n) = l := by
    rw [List.rotate_rotate]
    have hindex : n + (l.length - n) = l.length := by omega
    rw [hindex, List.rotate_length]
  rw [← hrotate]
  rw [← List.rotate_eq_drop_append_take
    (by rw [List.length_rotate]; omega : l.length - n ≤ (l.rotate n).length)]
  exact hback.symm
theorem list_eq_of_same_drop_take_rotation {α : Type*}
    (l₁ l₂ : List α) (n : ℕ) (hlen : l₁.length = l₂.length)
    (hn : n ≤ l₁.length)
    (hrot : l₁.drop n ++ l₁.take n = l₂.drop n ++ l₂.take n) :
    l₁ = l₂ := by
  have hn₂ : n ≤ l₂.length := by omega
  calc
    l₁ = (l₁.drop n ++ l₁.take n).drop (l₁.length - n) ++
        (l₁.drop n ++ l₁.take n).take (l₁.length - n) :=
      list_eq_of_drop_take_rotation l₁ n hn
    _ = (l₂.drop n ++ l₂.take n).drop (l₂.length - n) ++
        (l₂.drop n ++ l₂.take n).take (l₂.length - n) := by rw [hrot, hlen]
    _ = l₂ := (list_eq_of_drop_take_rotation l₂ n hn₂).symm
theorem reduced_take_at_index {u v : V} (p : G.Walk u v)
    (hp : ShortWalks.Reduced p) (i : ℕ) :
    ShortWalks.Reduced (p.take i) := by
  induction p generalizing i with
  | nil => cases i <;> simp [SimpleGraph.Walk.take, ShortWalks.Reduced]
  | @cons a b c h q ih =>
      cases i with
      | zero => simp [SimpleGraph.Walk.take, ShortWalks.Reduced]
      | succ i =>
          cases i with
          | zero => cases q <;> simp [SimpleGraph.Walk.take, ShortWalks.Reduced]
          | succ i =>
              have ⟨hq, hret⟩ := (ShortWalks.reduced_cons h q).mp hp
              simp only [SimpleGraph.Walk.take, ShortWalks.reduced_cons]
              refine ⟨ih hq (i + 1), ?_⟩
              intro hnil
              cases q with
              | nil => simp [SimpleGraph.Walk.take] at hnil
              | cons hq' r =>
                  have hfirst : ((SimpleGraph.Walk.cons hq' r).take (i + 1)).getVert 1 =
                      (SimpleGraph.Walk.cons hq' r).getVert 1 := by
                    simp [SimpleGraph.Walk.take, SimpleGraph.Walk.getVert]
                  exact fun h => hret (by simp) (hfirst.symm.trans h)
theorem reduced_drop_at_index {u v : V} (p : G.Walk u v)
    (hp : ShortWalks.Reduced p) (i : ℕ) :
    ShortWalks.Reduced (p.drop i) := by
  induction p generalizing i with
  | nil => cases i <;> simp [SimpleGraph.Walk.drop, ShortWalks.Reduced]
  | @cons a b c h q ih =>
      cases i with
      | zero => simpa [SimpleGraph.Walk.drop] using hp
      | succ i =>
          have hq := (ShortWalks.reduced_cons h q).mp hp |>.1
          simpa [SimpleGraph.Walk.drop] using ih hq i
theorem reduced_append_of_seam {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w)
    (hp : ShortWalks.Reduced p) (hq : ShortWalks.Reduced q)
    (hseam : ¬ p.Nil → ¬ q.Nil → q.getVert 1 ≠ p.penultimate) :
    ShortWalks.Reduced (p.append q) := by
  induction p with
  | nil => simpa [SimpleGraph.Walk.append] using hq
  | @cons a b c h r ih =>
      have ⟨hr, hreturn⟩ := (ShortWalks.reduced_cons h r).mp hp
      cases r with
      | nil =>
          change ShortWalks.Reduced (SimpleGraph.Walk.cons h q)
          refine ⟨hq, ?_⟩
          intro hqnon
          have hs := hseam (by simp) hqnon
          simpa [SimpleGraph.Walk.penultimate_cons_nil] using hs
      | cons h₂ t =>
          have htailSeam : ¬ (SimpleGraph.Walk.cons h₂ t).Nil →
              ¬ q.Nil → q.getVert 1 ≠ (SimpleGraph.Walk.cons h₂ t).penultimate := by
            intro _ hqnon
            have hpnon : ¬ (SimpleGraph.Walk.cons h (SimpleGraph.Walk.cons h₂ t)).Nil := by
              simp
            have hs := hseam hpnon hqnon
            simpa using hs
          have hrec := ih q hr hq htailSeam
          change ShortWalks.Reduced
            (SimpleGraph.Walk.cons h ((SimpleGraph.Walk.cons h₂ t).append q))
          refine ⟨hrec, ?_⟩
          intro _
          have hret := hreturn (by simp : ¬ (SimpleGraph.Walk.cons h₂ t).Nil)
          simpa [SimpleGraph.Walk.append, SimpleGraph.Walk.getVert] using hret
theorem getVert_one_take_of_pos {u v : V} (p : G.Walk u v) (i : ℕ)
    (hi : 0 < i) : (p.take i).getVert 1 = p.getVert 1 := by
  cases p with
  | nil => simp [SimpleGraph.Walk.take]
  | cons h q =>
      cases i with
      | zero => omega
      | succ i => simp [SimpleGraph.Walk.take, SimpleGraph.Walk.getVert]
theorem support_tail_get_eq_getVert {u v : V} (p : G.Walk u v)
    (i : Fin p.support.tail.length) :
    p.support.tail.get i = p.getVert (i.val + 1) := by
  have htailLength : p.support.tail.length = p.length := by
    simp [SimpleGraph.Walk.length_support]
  have hi : i.val + 1 ≤ p.length := by rw [← htailLength]; omega
  have hvalid : i.val + 1 < p.support.length := by
    rw [SimpleGraph.Walk.length_support]
    omega
  have hget : p.getVert (i.val + 1) =
      p.support.get ⟨i.val + 1, hvalid⟩ := by
    exact SimpleGraph.Walk.getVert_eq_support_getElem p hi
  have htail := List.get_tail p.support i.val i.isLt hvalid
  calc
    p.support.tail.get i = p.support.get ⟨i.val + 1, hvalid⟩ := htail
    _ = p.getVert (i.val + 1) := hget.symm
theorem reduced_walk_has_dart_run (G : PhysicalGraph) :
    ∀ {a b : G.Vertex} (p : G.toSimpleGraph.Walk a b),
      ShortWalks.Reduced p → 0 < p.length →
      ∃ d e : Dart G, tail G d = a ∧ head G d = p.snd ∧
        tail G e = p.penultimate ∧ head G e = b ∧
        ∃ r : Run G (p.length - 1) d e,
          runDarts G (p.length - 1) r = walkDarts G p := by
  intro a b p
  induction p with
  | nil => intro hp hl; simp at hl
  | @cons a b c hab q ih =>
      intro hp hl
      have ⟨hqred, hreturn⟩ := (ShortWalks.reduced_cons hab q).mp hp
      let d := dartOfAdj G hab
      have htail : tail G d = a := tail_dartOfAdj G hab
      have hhead : head G d = b := head_dartOfAdj G hab
      cases q with
      | nil =>
          simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hl ⊢
          refine ⟨d, d, htail, ?_, ?_, hhead, ?_⟩
          · simpa using hhead
          · exact htail
          · refine ⟨⟨(), rfl⟩, ?_⟩
            simp [runDarts, walkDarts, d]
      | @cons b c t hbc r =>
          have hqpos : 0 < (SimpleGraph.Walk.cons hbc r).length := by simp
          obtain ⟨e, f, htailE, hheadE, htailF, hheadF, rr, hrr⟩ :=
            ih hqred hqpos
          have hnoreturn : head G e ≠ a := by
            intro h
            apply hreturn (by simp)
            calc
              (SimpleGraph.Walk.cons hbc r).getVert 1 = head G e := by
                simpa [SimpleGraph.Walk.getVert] using hheadE.symm
              _ = a := h
          have hnext : Next G d e := by
            refine ⟨?_, ?_⟩
            · rw [hhead, htailE]
            · intro hrev
              apply hnoreturn
              rw [hrev, head_reverse, htail]
          have hlen : (SimpleGraph.Walk.cons hab
              (SimpleGraph.Walk.cons hbc r)).length - 1 =
              (SimpleGraph.Walk.cons hbc r).length := by simp
          have hqidx : (SimpleGraph.Walk.cons hbc r).length - 1 = r.length := by simp
          let rr' : Run G r.length e f := hqidx ▸ rr
          have hrr' : runDarts G r.length rr' =
              walkDarts G (SimpleGraph.Walk.cons hbc r) := by
            simpa [rr', hqidx] using hrr
          let rrnew : Run G (r.length + 1) d f := ⟨e, ⟨(), hnext⟩, rr'⟩
          have hlist : runDarts G (r.length + 1) rrnew =
              walkDarts G (SimpleGraph.Walk.cons hab
                (SimpleGraph.Walk.cons hbc r)) := by
            simp [rrnew, runDarts, walkDarts, d, hrr']
          refine ⟨d, f, htail, ?_, ?_, hheadF, ?_⟩
          · simpa using hhead
          · simpa [SimpleGraph.Walk.penultimate] using htailF
          rw [hlen]
          exact ⟨rrnew, hlist⟩
theorem walkDarts_take_at_index (G : PhysicalGraph) {u v : G.Vertex}
    (p : G.toSimpleGraph.Walk u v) (i : ℕ) :
    walkDarts G (p.take i) = (walkDarts G p).take i := by
  induction p generalizing i with
  | nil => cases i <;> simp [SimpleGraph.Walk.take, walkDarts]
  | cons h q ih =>
      cases i with
      | zero => simp [SimpleGraph.Walk.take, walkDarts]
      | succ i => simp [SimpleGraph.Walk.take, walkDarts, ih]
theorem walkDarts_drop_at_index (G : PhysicalGraph) {u v : G.Vertex}
    (p : G.toSimpleGraph.Walk u v) (i : ℕ) :
    walkDarts G (p.drop i) = (walkDarts G p).drop i := by
  induction p generalizing i with
  | nil => cases i <;> simp [SimpleGraph.Walk.drop, walkDarts]
  | cons h q ih =>
      cases i with
      | zero => simp [SimpleGraph.Walk.drop, walkDarts]
      | succ i => simp [SimpleGraph.Walk.drop, walkDarts, ih]
theorem walkDarts_append (G : PhysicalGraph) {u v w : G.Vertex}
    (p : G.toSimpleGraph.Walk u v) (q : G.toSimpleGraph.Walk v w) :
    walkDarts G (p.append q) = walkDarts G p ++ walkDarts G q := by
  induction p with
  | nil => simp [SimpleGraph.Walk.append, walkDarts]
  | cons h p ih => simp [SimpleGraph.Walk.append, walkDarts, ih]
theorem walkDarts_length (G : PhysicalGraph) {u v : G.Vertex}
    (p : G.toSimpleGraph.Walk u v) : (walkDarts G p).length = p.length := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [walkDarts, ih]
theorem closed_arcs_of_repeated_support_indices {u : V}
    (p : G.Walk u u) (i j : Fin p.support.tail.length)
    (hp : ShortWalks.Reduced p)
    (hseam : p.getVert 1 ≠ p.penultimate)
    (hij : i.val < j.val)
    (hrep : p.support.tail.get i = p.support.tail.get j) :
    ∃ q r : G.Walk (p.getVert (i.val + 1)) (p.getVert (i.val + 1)),
      q.length = j.val - i.val ∧
        r.length = p.length - (j.val - i.val) ∧
        ShortWalks.Reduced q ∧ ShortWalks.Reduced r ∧
        0 < q.length ∧ 0 < r.length ∧ q.length + r.length = p.length ∧
        q.append r = (p.drop (i.val + 1)).append (p.take (i.val + 1)) := by
  let I := i.val + 1
  let J := j.val + 1
  have htailLength : p.support.tail.length = p.length := by
    simp [SimpleGraph.Walk.length_support]
  have hIle : I ≤ p.length := by dsimp [I]; rw [← htailLength]; omega
  have hJle : J ≤ p.length := by dsimp [J]; rw [← htailLength]; omega
  have hIJ : I ≤ J := by dsimp [I, J]; omega
  have hvertex : p.getVert I = p.getVert J := by
    dsimp [I, J]
    calc
      p.getVert (i.val + 1) = p.support.tail.get i :=
        (support_tail_get_eq_getVert p i).symm
      _ = p.support.tail.get j := hrep
      _ = p.getVert (j.val + 1) := support_tail_get_eq_getVert p j
  have hqEnd : (p.drop I).getVert (J - I) = p.getVert J := by
    rw [getVert_drop_at_index]
    congr 1
    omega
  let qRaw := (p.drop I).take (J - I)
  let q := qRaw.copy rfl (hqEnd.trans hvertex.symm)
  let rRaw := (p.drop J).append (p.take I)
  let r := rRaw.copy hvertex.symm rfl
  have hqLength : q.length = J - I := by
    dsimp [q, qRaw]
    rw [SimpleGraph.Walk.length_copy, take_length_at_index,
      drop_length_at_index]
    have hmin : J - I ≤ p.length - I := by omega
    simp [Nat.min_eq_left hmin]
  have hrLength : r.length = p.length - (J - I) := by
    dsimp [r, rRaw]
    rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_append,
      drop_length_at_index, take_length_at_index]
    have hmin : I ≤ p.length := hIle
    simp only [Nat.min_eq_left hmin]
    omega
  have hqReduced : ShortWalks.Reduced q := by
    dsimp [q, qRaw]
    exact (ShortWalks.reduced_copy _ _ _).2
      (reduced_take_at_index (p.drop I) (reduced_drop_at_index p hp I) (J - I))
  have hrReduced : ShortWalks.Reduced r := by
    dsimp [r, rRaw]
    apply (ShortWalks.reduced_copy _ _ _).2
    apply reduced_append_of_seam (p.drop J) (p.take I)
    · exact reduced_drop_at_index p hp J
    · exact reduced_take_at_index p hp I
    · intro hdrop htake
      have htakePos : 0 < I := by dsimp [I]; omega
      have hfirst : (p.take I).getVert 1 = p.getVert 1 :=
        getVert_one_take_of_pos p I htakePos
      have hdropPos : 0 < (p.drop J).length := by
        exact (SimpleGraph.Walk.not_nil_iff_lt_length).mp hdrop
      have hterminal : (p.drop J).penultimate = p.penultimate := by
        rw [SimpleGraph.Walk.penultimate, getVert_drop_at_index,
          drop_length_at_index]
        rw [drop_length_at_index] at hdropPos
        congr 1
        omega
      rw [hfirst, hterminal]
      exact hseam
  have hrotSteps : walkSteps (q.append r) =
      (walkSteps p).drop I ++ (walkSteps p).take I := by
    dsimp [q, r]
    simp only [walkSteps_append, walkSteps_copy, walkSteps_take,
      walkSteps_drop, qRaw, rRaw]
    have hdropdrop : ((walkSteps p).drop I).drop (J - I) =
        (walkSteps p).drop J := by
      rw [List.drop_drop]
      congr 1
      omega
    have hsplit := List.take_append_drop (J - I) ((walkSteps p).drop I)
    rw [hdropdrop] at hsplit
    calc
      _ = (((walkSteps p).drop I).take (J - I) ++
          (walkSteps p).drop J) ++ (walkSteps p).take I := by
            simp [List.append_assoc]
      _ = (walkSteps p).drop I ++ (walkSteps p).take I := by rw [hsplit]
  refine ⟨q, r, ?_, ?_, hqReduced, hrReduced, ?_, ?_, ?_, ?_⟩
  · rw [hqLength]
    dsimp [I, J]
    omega
  · rw [hrLength]
    dsimp [I, J]
    omega
  · rw [hqLength]
    dsimp [I, J]
    omega
  · rw [hrLength]
    dsimp [I, J]
    omega
  · rw [hqLength, hrLength]
    omega
  · apply eq_of_walkSteps
    calc
      walkSteps (q.append r) =
          (walkSteps p).drop I ++ (walkSteps p).take I := hrotSteps
      _ = walkSteps ((p.drop I).append (p.take I)) := by
        have h := walkSteps_append (p.drop I) (p.take I)
        rw [walkSteps_drop, walkSteps_take] at h
        exact h.symm
theorem endpoint_edge_mem_path_length_one {a b : V}
    (q : G.Walk b a) (hq : q.support.Nodup)
    (he : s(a, b) ∈ q.edges) : q.length = 1 := by
  cases q with
  | nil => simp at he
  | @cons _ mid _ hadj r =>
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hq
      rcases he with heHead | heTail
      · have heEq : s(a, b) = s(b, mid) := heHead
        rcases Sym2.eq_iff.mp heEq with ⟨hab, hbm⟩ | ⟨ham, hbb⟩
        · have hloop : G.Adj b b := by simpa [hab, hbm] using hadj
          have hfalse : False := G.ne_of_adj hloop rfl
          exact hfalse.elim
        · subst mid
          have hrpath : r.IsPath := by
            exact SimpleGraph.Walk.IsPath.mk' hq.2
          have hrnil : r = SimpleGraph.Walk.nil :=
            SimpleGraph.Walk.isPath_iff_eq_nil.mp hrpath
          simp [hrnil]
      · have hb : b ∈ r.support := r.snd_mem_support_of_mem_edges heTail
        exact (hq.1 hb).elim
theorem cyclic_reduced_support_tail_nodup_isCycle {u : V}
    (p : G.Walk u u) (hp : ShortWalks.Reduced p)
    (hnil : p ≠ SimpleGraph.Walk.nil)
    (hs : p.support.tail.Nodup) : p.IsCycle := by
  cases p with
  | nil => exact (hnil rfl).elim
  | @cons _ mid _ hadj q =>
      have hq : q.support.Nodup := by
        simpa [SimpleGraph.Walk.support_cons] using hs
      have hred := (ShortWalks.reduced_cons hadj q).mp hp
      have hseam : s(u, mid) ∉ q.edges := by
        intro hedge
        have hlen := endpoint_edge_mem_path_length_one q hq hedge
        have hnotnil : ¬ q.Nil :=
          (SimpleGraph.Walk.not_nil_iff_lt_length).2 (by omega)
        have hget : q.getVert 1 = u := by
          simpa [hlen] using q.getVert_length
        exact hred.2 hnotnil hget
      rw [SimpleGraph.Walk.cons_isCycle_iff]
      exact ⟨SimpleGraph.Walk.IsPath.mk' hq, hseam⟩
theorem exists_repeated_support_indices_of_not_cycle {u : V}
    (p : G.Walk u u) (hp : ShortWalks.Reduced p)
    (hnil : p ≠ SimpleGraph.Walk.nil)
    (hbad : ¬ p.IsCycle) :
    ∃ i j : Fin p.support.tail.length,
      i ≠ j ∧ p.support.tail.get i = p.support.tail.get j := by
  have hnotnodup : ¬ p.support.tail.Nodup := by
    intro hnodup
    exact hbad (cyclic_reduced_support_tail_nodup_isCycle p hp hnil hnodup)
  have hnotinj :
      ¬ Function.Injective (fun i : Fin p.support.tail.length => p.support.tail[i.1]) := by
    intro hinj
    exact hnotnodup (List.nodup_iff_injective_getElem.mpr hinj)
  obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp hnotinj
  exact ⟨i, j, hne, heq⟩
theorem reduced_closed_nonempty_length_gt (D : ℕ)
    (hg : ShortWalks.GirthGreater G D) {u : V}
    (p : G.Walk u u) (hp : ShortWalks.Reduced p) (hnil : ¬ p.Nil) :
    D < p.length := by
  by_contra h
  have hlen : p.length ≤ D := by omega
  have hpath := ShortWalks.reduced_isPath_of_girth D hg p hp hlen
  have hpEq : p = SimpleGraph.Walk.nil :=
    SimpleGraph.Walk.isPath_iff_eq_nil.mp hpath
  exact hnil (by rw [hpEq]; simp)
theorem cyclicRunWalk_reduced (G : PhysicalGraph) (ell : ℕ)
    (p : CyclicRuns G ell) :
    ShortWalks.Reduced (cyclicRunWalk G ell p) := by
  unfold cyclicRunWalk
  exact (ShortWalks.reduced_copy _ _ _).2
    (runWalk_reduced G (ell - 1) p.1.1.2.2)
theorem cyclicRunWalk_length (G : PhysicalGraph) (ell : ℕ)
    (hell : 0 < ell) (p : CyclicRuns G ell) :
    (cyclicRunWalk G ell p).length = ell := by
  unfold cyclicRunWalk
  rw [SimpleGraph.Walk.length_copy, runWalk_length]
  omega
theorem cyclicRunWalk_darts (G : PhysicalGraph) (ell : ℕ)
    (hell : 0 < ell) (p : CyclicRuns G ell) :
    walkDarts G (cyclicRunWalk G ell p) =
      runDarts G (ell - 1) p.1.1.2.2 := by
  unfold cyclicRunWalk
  simp [walkDarts_runWalk]
theorem cyclicRuns_eq_of_same_rotated_dart_word
    (G : PhysicalGraph) (ell m : ℕ) (hell : 0 < ell) (hm : m ≤ ell)
    {p p' : CyclicRuns G ell}
    (hrot :
      (walkDarts G (cyclicRunWalk G ell p)).drop m ++
          (walkDarts G (cyclicRunWalk G ell p)).take m =
        (walkDarts G (cyclicRunWalk G ell p')).drop m ++
          (walkDarts G (cyclicRunWalk G ell p')).take m) :
    p = p' := by
  have hpLen : (walkDarts G (cyclicRunWalk G ell p)).length = ell := by
    rw [walkDarts_length, cyclicRunWalk_length G ell hell p]
  have hp'Len : (walkDarts G (cyclicRunWalk G ell p')).length = ell := by
    rw [walkDarts_length, cyclicRunWalk_length G ell hell p']
  have hword : walkDarts G (cyclicRunWalk G ell p) =
      walkDarts G (cyclicRunWalk G ell p') :=
    list_eq_of_same_drop_take_rotation _ _ m (by omega) (by omega) hrot
  rw [cyclicRunWalk_darts G ell hell p,
    cyclicRunWalk_darts G ell hell p'] at hword
  have hrun : p.1.1 = p'.1.1 :=
    allRuns_darts_injective G (ell - 1) hword
  apply Subtype.ext
  apply Subtype.ext
  exact hrun
theorem cyclicRuns_eq_of_equal_arc_run_words
    (G : PhysicalGraph) (ell m : ℕ) (hell : 0 < ell) (hm : m ≤ ell)
    {p p' : CyclicRuns G ell}
    {left right left' right' : List (Dart G)}
    (hp : left ++ right =
      (walkDarts G (cyclicRunWalk G ell p)).drop m ++
        (walkDarts G (cyclicRunWalk G ell p)).take m)
    (hp' : left' ++ right' =
      (walkDarts G (cyclicRunWalk G ell p')).drop m ++
        (walkDarts G (cyclicRunWalk G ell p')).take m)
    (harcs : left ++ right = left' ++ right') :
    p = p' := by
  apply cyclicRuns_eq_of_same_rotated_dart_word G ell m hell hm
  calc
    _ = left ++ right := hp.symm
    _ = left' ++ right' := harcs
    _ = _ := hp'
theorem runWalk_penultimate (G : PhysicalGraph) : ∀ (k : ℕ) {d e : Dart G}
    (r : Run G k d e), (runWalk G k r).penultimate = tail G e := by
  intro k
  induction k with
  | zero =>
      intro d e r
      have hde : d = e := r.2
      subst e
      simp [runWalk]
  | succ k ih =>
      intro d e r
      rcases r with ⟨u, hdu, rest⟩
      change (SimpleGraph.Walk.cons (dart_adj G d)
        ((runWalk G k rest).copy hdu.2.1.symm rfl)).penultimate = tail G e
      have hnon : ¬ ((runWalk G k rest).copy hdu.2.1.symm rfl).Nil := by
        apply (SimpleGraph.Walk.not_nil_iff_lt_length).2
        simp [SimpleGraph.Walk.length_copy, runWalk_length]
      rw [SimpleGraph.Walk.penultimate_cons_of_not_nil _ _ hnon]
      have hcopy : ((runWalk G k rest).copy hdu.2.1.symm rfl).penultimate =
          (runWalk G k rest).penultimate := by
        simp [SimpleGraph.Walk.penultimate]
      rw [hcopy]
      exact ih rest
theorem cyclicRunWalk_seam_no_return (G : PhysicalGraph) (ell : ℕ)
    (p : Erdos1016.Proof.CyclicRunCollisionSlice.CyclicRuns G ell) :
    (cyclicRunWalk G ell p).snd ≠ (cyclicRunWalk G ell p).penultimate := by
  have hseam : Next G p.1.1.2.1 p.1.1.1 := p.2
  unfold cyclicRunWalk
  simp only [ShortWalks.snd_copy, SimpleGraph.Walk.length_copy,
    SimpleGraph.Walk.getVert_copy, runWalk_snd, runWalk_penultimate]
  exact next_no_return G hseam
theorem cyclicRun_exists_repeated_support_indices
    (G : PhysicalGraph) (ell : ℕ) (hell : 0 < ell)
    (p : CyclicRuns G ell)
    (hbad : ¬ (cyclicRunWalk G ell p).IsCycle) :
    ∃ i j : Fin (cyclicRunWalk G ell p).support.tail.length,
      i ≠ j ∧
        (cyclicRunWalk G ell p).support.tail.get i =
          (cyclicRunWalk G ell p).support.tail.get j := by
  have hnonil : cyclicRunWalk G ell p ≠ SimpleGraph.Walk.nil := by
    intro hnil
    have hlen := cyclicRunWalk_length G ell hell p
    rw [hnil] at hlen
    simp at hlen
    omega
  exact exists_repeated_support_indices_of_not_cycle
    (cyclicRunWalk G ell p) (cyclicRunWalk_reduced G ell p) hnonil hbad
theorem cyclicRun_exists_rotated_dart_arcs_of_not_cycle
    (G : PhysicalGraph) (ell : ℕ) (hell : 0 < ell)
    (p : CyclicRuns G ell)
    (hbad : ¬ (cyclicRunWalk G ell p).IsCycle) :
    ∃ m : ℕ, ∃ a : G.Vertex, ∃ q r : G.toSimpleGraph.Walk a a,
      0 < m ∧ m ≤ ell ∧ ShortWalks.Reduced q ∧ ShortWalks.Reduced r ∧
        0 < q.length ∧ 0 < r.length ∧ q.length + r.length = ell ∧
        walkDarts G (q.append r) =
          (walkDarts G (cyclicRunWalk G ell p)).drop m ++
            (walkDarts G (cyclicRunWalk G ell p)).take m := by
  obtain ⟨i, j, hne, hrep⟩ := cyclicRun_exists_repeated_support_indices G ell hell p hbad
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hij | hji
  · obtain ⟨q, r, hqlen, hrlen, hqr, hrr, hqpos, hrpos, htotal, hrotate⟩ :=
      closed_arcs_of_repeated_support_indices
        (cyclicRunWalk G ell p) i j (cyclicRunWalk_reduced G ell p)
        (cyclicRunWalk_seam_no_return G ell p) hij hrep
    let m := i.val + 1
    have hmpos : 0 < m := by dsimp [m]; omega
    have htail : (cyclicRunWalk G ell p).support.tail.length = ell := by
      simpa [SimpleGraph.Walk.length_support] using
        cyclicRunWalk_length G ell hell p
    have hmle : m ≤ ell := by
      dsimp [m]
      omega
    have hrotDarts : walkDarts G (q.append r) =
        (walkDarts G (cyclicRunWalk G ell p)).drop m ++
          (walkDarts G (cyclicRunWalk G ell p)).take m := by
      calc
        _ = walkDarts G (((cyclicRunWalk G ell p).drop m).append
              ((cyclicRunWalk G ell p).take m)) := congrArg (walkDarts G) hrotate
        _ = walkDarts G ((cyclicRunWalk G ell p).drop m) ++
              walkDarts G ((cyclicRunWalk G ell p).take m) :=
            walkDarts_append G _ _
        _ = _ := by rw [walkDarts_drop_at_index, walkDarts_take_at_index]
    refine ⟨m, _, q, r, hmpos, hmle, hqr, hrr, hqpos, hrpos, ?_, hrotDarts⟩
    simpa [cyclicRunWalk_length G ell hell p] using htotal
  · obtain ⟨q, r, hqlen, hrlen, hqr, hrr, hqpos, hrpos, htotal, hrotate⟩ :=
      closed_arcs_of_repeated_support_indices
        (cyclicRunWalk G ell p) j i (cyclicRunWalk_reduced G ell p)
        (cyclicRunWalk_seam_no_return G ell p) hji hrep.symm
    let m := j.val + 1
    have hmpos : 0 < m := by dsimp [m]; omega
    have htail : (cyclicRunWalk G ell p).support.tail.length = ell := by
      simpa [SimpleGraph.Walk.length_support] using
        cyclicRunWalk_length G ell hell p
    have hmle : m ≤ ell := by
      dsimp [m]
      omega
    have hrotDarts : walkDarts G (q.append r) =
        (walkDarts G (cyclicRunWalk G ell p)).drop m ++
          (walkDarts G (cyclicRunWalk G ell p)).take m := by
      calc
        _ = walkDarts G (((cyclicRunWalk G ell p).drop m).append
              ((cyclicRunWalk G ell p).take m)) := congrArg (walkDarts G) hrotate
        _ = walkDarts G ((cyclicRunWalk G ell p).drop m) ++
              walkDarts G ((cyclicRunWalk G ell p).take m) :=
            walkDarts_append G _ _
        _ = _ := by rw [walkDarts_drop_at_index, walkDarts_take_at_index]
    refine ⟨m, _, q, r, hmpos, hmle, hqr, hrr, hqpos, hrpos, ?_, hrotDarts⟩
    simpa [cyclicRunWalk_length G ell hell p] using htotal
end Erdos1016.Proof.CyclicRunCollisionGeometry
end
end
section
noncomputable section
namespace Erdos1016.Proof.CollisionTailReconstruction
open Erdos1016.Nonbacktracking
open Erdos1016.Proof.WalkPrefix
open Erdos1016.Proof.CollisionSliceInstantiation
open Erdos1016.Proof.CyclicRunCollisionGeometry
open Erdos1016.Proof.CyclicRunCollisionSlice
open Erdos1016.Proof.CollisionSplitCodes
variable (G : PhysicalGraph)
theorem reduced_closed_walk_has_rooted_endpoint_run {base : G.Vertex}
    (p : G.toSimpleGraph.Walk base base) (hp : ShortWalks.Reduced p)
    (hpos : 0 < p.length) :
    ∃ r : ClosedEndpointRuns (G := G) (p.length - 1),
      runDarts G (p.length - 1) r.1.2.2 = walkDarts G p ∧
      tail G r.1.1 = base ∧ head G r.1.2.1 = base := by
  obtain ⟨d, e, htail, _, _, hhead, r, hr⟩ :=
    reduced_walk_has_dart_run G p hp hpos
  refine ⟨⟨⟨d, e, r⟩, ?_⟩, hr, htail, hhead⟩
  change tail G d = head G e
  exact htail.trans hhead.symm
private theorem dropFirstRun_terminal {n : ℕ} (hn : 0 < n)
    {d e : Dart G} (r : Run G n d e) :
    (dropFirstRun G hn r).2.1 = e := by
  cases n with
  | zero => omega
  | succ k => cases r; rfl
private theorem runDarts_dropFirstRun {n : ℕ} (hn : 0 < n)
    {d e : Dart G} (r : Run G n d e) :
    runDarts G (n - 1) (dropFirstRun G hn r).2.2 =
      (runDarts G n r).tail := by
  cases n with
  | zero => omega
  | succ k => cases r <;> simp [dropFirstRun, runDarts]
private theorem dropFirstRun_first {n : ℕ} (hn : 0 < n)
    {d e : Dart G} (r : Run G n d e) :
    Next G d (dropFirstRun G hn r).1 := by
  cases n with
  | zero => omega
  | succ k =>
      rcases r with ⟨u, h, rest⟩
      change Next G d u
      exact h.2
def closedRunSplit {s b : ℕ} (hsb : s < b) {d e : Dart G}
    (r : Run G (b - 1) d e) :=
  splitRun G (Nat.sub_le_sub_right (Nat.le_of_lt hsb) 1) r
def closedRunRemainder {s b : ℕ} (hs : 0 < s) (hsb : s < b) {d e : Dart G}
    (r : Run G (b - 1) d e) :
    Run G (b - s) (closedRunSplit G hsb r).1 e := by
  have hs' : s - 1 + 1 = s := Nat.sub_add_cancel (by omega)
  have hsum : 1 + (s - 1) = s := by omega
  have hlen : (b - 1) - (s - 1) = b - s := by
    rw [Nat.sub_sub, hsum]
  exact hlen ▸ (closedRunSplit G hsb r).2.2
private theorem closedRunRemainder_darts {s b : ℕ} (hs : 0 < s)
    (hsb : s < b) {d e : Dart G} (r : Run G (b - 1) d e) :
    runDarts G (b - s) (closedRunRemainder G hs hsb r) =
      runDarts G ((b - 1) - (s - 1)) (closedRunSplit G hsb r).2.2 := by
  unfold closedRunRemainder
  have hlen : (b - 1) - (s - 1) = b - s := by
    have hsum : 1 + (s - 1) = s := by omega
    rw [Nat.sub_sub, hsum]
  exact runDarts_cast hlen (closedRunSplit G hsb r).2.2
def closedRunDroppedTail {s b : ℕ} (hs : 0 < s) (hsb : s < b)
    {d e : Dart G} (r : Run G (b - 1) d e) : AllRuns G (b - s - 1) :=
  dropFirstRun G (by omega : 0 < b - s) (closedRunRemainder G hs hsb r)
def reverseClosedRunTail (s b : ℕ) (hs : 0 < s) (hsb : s < b) {base : G.Vertex}
    {d e : Dart G} (r : Run G (b - 1) d e) (he : head G e = base) :
    StartingRuns G (b - s - 1) base := by
  let dropped := closedRunDroppedTail G hs hsb r
  let rev : Run G (b - s - 1) (reverse G dropped.2.1) (reverse G dropped.1) :=
    reverseRun dropped.2.2
  refine ⟨⟨reverse G dropped.2.1, ?_⟩, ⟨reverse G dropped.1, rev⟩⟩
  have hterm : dropped.2.1 = e := by
    exact dropFirstRun_terminal G (by omega) (closedRunRemainder G hs hsb r)
  simpa [hterm, he] using tail_reverse G e
theorem reverseClosedRunTail_darts (s b : ℕ) (hs : 0 < s) (hsb : s < b)
    {base : G.Vertex} {d e : Dart G} (r : Run G (b - 1) d e)
    (he : head G e = base) :
    let dropped := closedRunDroppedTail G hs hsb r
    runDarts G (b - s - 1) (reverseClosedRunTail G s b hs hsb r he).2.2 =
      (runDarts G (b - s - 1) dropped.2.2).reverse.map (reverse G) := by
  dsimp
  simp [reverseClosedRunTail, closedRunDroppedTail, runDarts_reverseRun]
theorem cyclicRun_exists_rooted_run_arcs_of_not_cycle
    (G : PhysicalGraph) (ell s D : ℕ) (hell : 0 < ell)
    (hg : ShortWalks.GirthGreater G.toSimpleGraph D)
    (hshort : 2 * s ≤ D) (hs : 0 < s)
    (p : CyclicRuns G ell)
    (hbad : ¬ (cyclicRunWalk G ell p).IsCycle) :
    ∃ m a b : ℕ, ∃ base : G.Vertex,
      ∃ u : ClosedEndpointRuns (G := G) (a - 1),
      ∃ v : ClosedEndpointRuns (G := G) (b - 1),
        0 < m ∧ m ≤ ell ∧ D < a ∧ D < b ∧ s < b ∧ a + b = ell ∧
        tail G u.1.1 = base ∧ head G u.1.2.1 = base ∧
        tail G v.1.1 = base ∧ head G v.1.2.1 = base ∧
        runDarts G (a - 1) u.1.2.2 ++ runDarts G (b - 1) v.1.2.2 =
          (walkDarts G (cyclicRunWalk G ell p)).drop m ++
            (walkDarts G (cyclicRunWalk G ell p)).take m := by
  obtain ⟨m, base, q, r, hmpos, hmle, hqred, hrred, hqpos, hrpos,
      hsum, hrotate⟩ := cyclicRun_exists_rotated_dart_arcs_of_not_cycle
        G ell hell p hbad
  have hqgirth : D < q.length :=
    reduced_closed_nonempty_length_gt (G := G.toSimpleGraph) D hg q hqred
      ((SimpleGraph.Walk.not_nil_iff_lt_length).2 hqpos)
  have hrgirth : D < r.length :=
    reduced_closed_nonempty_length_gt (G := G.toSimpleGraph) D hg r hrred
      ((SimpleGraph.Walk.not_nil_iff_lt_length).2 hrpos)
  obtain ⟨u, hu, huTail, huHead⟩ :=
    reduced_closed_walk_has_rooted_endpoint_run G q hqred hqpos
  obtain ⟨v, hv, hvTail, hvHead⟩ :=
    reduced_closed_walk_has_rooted_endpoint_run G r hrred hrpos
  have hsD : s ≤ D := by omega
  have hsb : s < r.length := hsD.trans_lt hrgirth
  refine ⟨m, q.length, r.length, base, u, v, hmpos, hmle, hqgirth, hrgirth,
    hsb, hsum, huTail, huHead, hvTail, hvHead, ?_⟩
  calc
    _ = walkDarts G q ++ walkDarts G r := by rw [hu, hv]
    _ = _ := by rw [walkDarts_append] at hrotate; exact hrotate
abbrev CyclicCollisionCode (G : PhysicalGraph) (ell s : ℕ) :=
  Σ offset : Fin ell, Σ shortLength : Fin ell,
      Σ longLength : {b : Fin ell // shortLength.val + b.val = ell ∧ s < b.val},
        Σ shortArc : ClosedEndpointRuns (G := G) (shortLength.val - 1),
        StartingRuns G (longLength.1.val - s - 1) (tail G shortArc.1.1)
def toPositionedSplitCode (G : PhysicalGraph) (ell s : ℕ)
    (c : CyclicCollisionCode G ell s)
    (hshort : 1 ≤ c.2.1.val) :
    Σ a : SplitLength ell s, PositionedSplitCodeFiber G ell s a := by
  let a : SplitLength ell s := ⟨c.2.1, by
    constructor
    · exact hshort
    · have hsum := c.2.2.1.2.1
      have htail := c.2.2.1.2.2
      omega⟩
  have hlen : ell - a.val.val - s - 1 = c.2.2.1.1.val - s - 1 := by
    have hsum := c.2.2.1.2.1
    dsimp [a]
    omega
  let suffix : StartingRuns G (ell - a.val.val - s - 1)
      (tail G c.2.2.2.1.1.1) := hlen.symm ▸ c.2.2.2.2
  exact ⟨a, ⟨c.1, ⟨c.2.2.2.1, suffix⟩⟩⟩
noncomputable instance cyclicCollisionCodeFintype (G : PhysicalGraph)
    (ell s : ℕ) : Fintype (CyclicCollisionCode G ell s) := by
  classical
  letI : Fintype (Dart G) := inferInstance
  letI (k : ℕ) (d e : Dart G) : Fintype (Run G k d e) := Fintype.ofFinite _
  letI (k : ℕ) : Fintype (AllRuns G k) := inferInstance
  letI (a : Fin ell) : Fintype (ClosedEndpointRuns (G := G) (a.val - 1)) :=
    Fintype.subtype (Finset.univ.filter fun x : AllRuns G (a.val - 1) =>
      tail G x.1 = head G x.2.1)
      (by intro x; simp [ClosedEndpointRuns])
  letI (a : Fin ell) (b : {b : Fin ell // a.val + b.val = ell ∧ s < b.val}) :
      ∀ u : ClosedEndpointRuns (G := G) (a.val - 1),
        Fintype (StartingRuns G (b.1.val - s - 1) (tail G u.1.1)) := by
    intro u
    exact Fintype.ofFinite _
  infer_instance
theorem exists_cyclicCollisionCode_realization
    (G : PhysicalGraph) (ell s D : ℕ) (hell : 0 < ell)
    (hg : ShortWalks.GirthGreater G.toSimpleGraph D)
    (hshort : 2 * s ≤ D) (hs : 0 < s)
    (p : CyclicRuns G ell)
    (hbad : ¬ (cyclicRunWalk G ell p).IsCycle) :
    ∃ c : CyclicCollisionCode G ell s,
      ∃ v : ClosedEndpointRuns (G := G) (c.2.2.1.1.val - 1),
        ∃ hroot : head G v.1.2.1 = tail G c.2.2.2.1.1.1,
          c.1.val + 1 ≤ ell ∧
          1 ≤ c.2.1.val ∧
          reverseClosedRunTail G s c.2.2.1.1.val hs
            c.2.2.1.2.2 v.1.2.2 hroot = c.2.2.2.2 ∧
          runDarts G (c.2.1.val - 1) c.2.2.2.1.1.2.2 ++
            runDarts G (c.2.2.1.1.val - 1) v.1.2.2 =
              (walkDarts G (cyclicRunWalk G ell p)).drop (c.1.val + 1) ++
                (walkDarts G (cyclicRunWalk G ell p)).take (c.1.val + 1) := by
  classical
  obtain ⟨m, a, b, base, u, v, hmpos, hmle, hqa, hrb, hsb, hsum,
      huTail, huHead, hvTail, hvHead, hword⟩ :=
    cyclicRun_exists_rooted_run_arcs_of_not_cycle G ell s D hell hg hshort hs p hbad
  let mf : Fin ell := ⟨m - 1, by omega⟩
  let af : Fin ell := ⟨a, by omega⟩
  let bf : Fin ell := ⟨b, by omega⟩
  let tBase := reverseClosedRunTail G s b hs hsb v.1.2.2 hvHead
  let t : StartingRuns G (b - s - 1) (tail G u.1.1) := huTail.symm ▸ tBase
  let code : CyclicCollisionCode G ell s :=
    ⟨mf, af, ⟨bf, hsum, hsb⟩, u, t⟩
  refine ⟨code, v, hvHead.trans huTail.symm, ?_, ?_, ?_, ?_⟩
  · dsimp [code, mf]
    omega
  · dsimp [code, af]
    omega
  · cases huTail
    simp [code, t, tBase, bf, reverseClosedRunTail]
  · have hmf : mf.val + 1 = m := by dsimp [mf]; omega
    simpa [code, mf, af, bf, hmf] using hword
theorem droppedTail_eq_of_reverseClosedRunTail_eq
    (s b : ℕ) (hs : 0 < s) (hsb : s < b) {base : G.Vertex}
    {d₁ d₂ e₁ e₂ : Dart G} (r₁ : Run G (b - 1) d₁ e₁)
    (r₂ : Run G (b - 1) d₂ e₂)
    (he₁ : head G e₁ = base) (he₂ : head G e₂ = base)
    (hcode : reverseClosedRunTail G s b hs hsb r₁ he₁ =
      reverseClosedRunTail G s b hs hsb r₂ he₂) :
    closedRunDroppedTail G hs hsb r₁ = closedRunDroppedTail G hs hsb r₂ := by
  have hwords := congrArg
    (fun x : StartingRuns G (b - s - 1) base =>
      runDarts G (b - s - 1) x.2.2) hcode
  change runDarts G (b - s - 1)
      (reverseClosedRunTail G s b hs hsb r₁ he₁).2.2 =
    runDarts G (b - s - 1)
      (reverseClosedRunTail G s b hs hsb r₂ he₂).2.2 at hwords
  rw [reverseClosedRunTail_darts G s b hs hsb r₁ he₁,
    reverseClosedRunTail_darts G s b hs hsb r₂ he₂] at hwords
  have hmaps :
      (runDarts G (b - s - 1)
        (closedRunDroppedTail G hs hsb r₁).2.2).reverse.map (reverse G) =
      (runDarts G (b - s - 1)
        (closedRunDroppedTail G hs hsb r₂).2.2).reverse.map (reverse G) := by
    simpa using hwords
  have hrev :
      (runDarts G (b - s - 1)
        (closedRunDroppedTail G hs hsb r₁).2.2).reverse =
      (runDarts G (b - s - 1)
        (closedRunDroppedTail G hs hsb r₂).2.2).reverse :=
    (List.map_injective_iff.mpr (reverseEquiv G).injective) hmaps
  exact allRuns_darts_injective G (b - s - 1)
    (List.reverse_injective hrev)
theorem allRuns_eq_of_same_reverseClosedRunTail
    (D b s : ℕ) (hs : 0 < s) (hsb : s < b)
    (hg : ShortWalks.GirthGreater G.toSimpleGraph D)
    (hshort : 2 * s ≤ D) {base : G.Vertex}
    {d₁ d₂ e₁ e₂ : Dart G} (r₁ : Run G (b - 1) d₁ e₁)
    (r₂ : Run G (b - 1) d₂ e₂)
    (hd₁ : tail G d₁ = base) (hd₂ : tail G d₂ = base)
    (he₁ : head G e₁ = base) (he₂ : head G e₂ = base)
    (hcode : reverseClosedRunTail G s b hs hsb r₁ he₁ =
      reverseClosedRunTail G s b hs hsb r₂ he₂) :
    (⟨d₁, e₁, r₁⟩ : AllRuns G (b - 1)) = ⟨d₂, e₂, r₂⟩ := by
  let z₁ := closedRunSplit G hsb r₁
  let z₂ := closedRunSplit G hsb r₂
  let rest₁ := closedRunRemainder G hs hsb r₁
  let rest₂ := closedRunRemainder G hs hsb r₂
  let t₁ := closedRunDroppedTail G hs hsb r₁
  let t₂ := closedRunDroppedTail G hs hsb r₂
  have ht : t₁ = t₂ := by
    exact droppedTail_eq_of_reverseClosedRunTail_eq G s b hs hsb r₁ r₂ he₁ he₂ hcode
  have hnext₁ : Next G z₁.1 t₁.1 := by
    simpa [z₁, t₁, rest₁, closedRunDroppedTail] using
      dropFirstRun_first G (by omega : 0 < b - s) rest₁
  have hnext₂ : Next G z₂.1 t₂.1 := by
    simpa [z₂, t₂, rest₂, closedRunDroppedTail] using
      dropFirstRun_first G (by omega : 0 < b - s) rest₂
  have hboundary : head G z₁.1 = head G z₂.1 := by
    calc
      head G z₁.1 = tail G t₁.1 := hnext₁.1
      _ = tail G t₂.1 := by rw [ht]
      _ = head G z₂.1 := hnext₂.1.symm
  have hprefixEndpoints :
      endpoints G (s - 1) ⟨d₁, z₁.1, z₁.2.1⟩ =
        endpoints G (s - 1) ⟨d₂, z₂.1, z₂.2.1⟩ := by
    apply Prod.ext
    · exact hd₁.trans hd₂.symm
    · exact hboundary
  have hprefix :
      (⟨d₁, z₁.1, z₁.2.1⟩ : AllRuns G (s - 1)) =
        ⟨d₂, z₂.1, z₂.2.1⟩ :=
    endpoints_injective_of_girth G D (s - 1) hg (by omega) hprefixEndpoints
  have hprefixDarts : runDarts G (s - 1) z₁.2.1 =
      runDarts G (s - 1) z₂.2.1 := by
    exact congrArg (fun x : AllRuns G (s - 1) => runDarts G (s - 1) x.2.2) hprefix
  have htailDarts : (runDarts G (b - s) rest₁).tail =
      (runDarts G (b - s) rest₂).tail := by
    have hdropDarts := congrArg (fun x : AllRuns G (b - s - 1) =>
      runDarts G (b - s - 1) x.2.2) ht
    have hleft := runDarts_dropFirstRun G (by omega : 0 < b - s) rest₁
    have hright := runDarts_dropFirstRun G (by omega : 0 < b - s) rest₂
    exact hleft.symm.trans (hdropDarts.trans hright)
  have hfullDarts : runDarts G (b - 1) r₁ = runDarts G (b - 1) r₂ := by
    have hsplit₁ := runDarts_splitRun G (by omega : s - 1 ≤ b - 1) r₁
    have hsplit₂ := runDarts_splitRun G (by omega : s - 1 ≤ b - 1) r₂
    have hsplit₁' : runDarts G (b - 1) r₁ = runDarts G (s - 1) z₁.2.1 ++
        (runDarts G (b - s) rest₁).tail := by
      rw [closedRunRemainder_darts G hs hsb r₁]
      simpa [z₁, closedRunSplit] using hsplit₁
    have hsplit₂' : runDarts G (b - 1) r₂ = runDarts G (s - 1) z₂.2.1 ++
        (runDarts G (b - s) rest₂).tail := by
      rw [closedRunRemainder_darts G hs hsb r₂]
      simpa [z₂, closedRunSplit] using hsplit₂
    calc
      runDarts G (b - 1) r₁ = runDarts G (s - 1) z₁.2.1 ++
          (runDarts G (b - s) rest₁).tail := hsplit₁'
      _ = runDarts G (s - 1) z₂.2.1 ++
          (runDarts G (b - s) rest₂).tail := by rw [hprefixDarts, htailDarts]
      _ = runDarts G (b - 1) r₂ := by
        exact hsplit₂'.symm
  exact allRuns_darts_injective G (b - 1) hfullDarts
theorem cyclicRuns_eq_of_common_collision_realization
    (G : PhysicalGraph) (ell s D : ℕ) (hs : 0 < s)
    (hg : ShortWalks.GirthGreater G.toSimpleGraph D)
    (hshort : 2 * s ≤ D)
    {p p' : CyclicRuns G ell} (hell : 0 < ell)
    (c : CyclicCollisionCode G ell s)
    (v v' : ClosedEndpointRuns (G := G) (c.2.2.1.1.val - 1))
    (hr : head G v.1.2.1 = tail G c.2.2.2.1.1.1)
    (hr' : head G v'.1.2.1 = tail G c.2.2.2.1.1.1)
    (hcode : reverseClosedRunTail G s c.2.2.1.1.val hs
      c.2.2.1.2.2 v.1.2.2 hr = c.2.2.2.2)
    (hcode' : reverseClosedRunTail G s c.2.2.1.1.val hs
      c.2.2.1.2.2 v'.1.2.2 hr' = c.2.2.2.2)
    (hword : runDarts G (c.2.1.val - 1) c.2.2.2.1.1.2.2 ++
      runDarts G (c.2.2.1.1.val - 1) v.1.2.2 =
        (walkDarts G (cyclicRunWalk G ell p)).drop (c.1.val + 1) ++
          (walkDarts G (cyclicRunWalk G ell p)).take (c.1.val + 1))
    (hword' : runDarts G (c.2.1.val - 1) c.2.2.2.1.1.2.2 ++
      runDarts G (c.2.2.1.1.val - 1) v'.1.2.2 =
        (walkDarts G (cyclicRunWalk G ell p')).drop (c.1.val + 1) ++
          (walkDarts G (cyclicRunWalk G ell p')).take (c.1.val + 1)) :
    p = p' := by
  have htails := hcode.trans hcode'.symm
  have hrun : v.1 = v'.1 :=
    allRuns_eq_of_same_reverseClosedRunTail (G := G) D
      c.2.2.1.1.val s hs c.2.2.1.2.2 hg hshort
      (base := tail G c.2.2.2.1.1.1)
      (d₁ := v.1.1) (d₂ := v'.1.1)
      (e₁ := v.1.2.1) (e₂ := v'.1.2.1)
      (r₁ := v.1.2.2) (r₂ := v'.1.2.2)
      (hd₁ := v.2.trans hr) (hd₂ := v'.2.trans hr')
      hr hr' htails
  have harcs :
      runDarts G (c.2.1.val - 1) c.2.2.2.1.1.2.2 ++
        runDarts G (c.2.2.1.1.val - 1) v.1.2.2 =
      runDarts G (c.2.1.val - 1) c.2.2.2.1.1.2.2 ++
        runDarts G (c.2.2.1.1.val - 1) v'.1.2.2 := by
    rw [hrun]
  apply cyclicRuns_eq_of_equal_arc_run_words G ell (c.1.val + 1) hell
    (by have := c.2.1.isLt; omega) hword hword' harcs
noncomputable def chosenCyclicCollisionCode
    (G : PhysicalGraph) (ell s D : ℕ) (hell : 0 < ell)
    (hg : ShortWalks.GirthGreater G.toSimpleGraph D)
    (hshort : 2 * s ≤ D) (hs : 0 < s)
    (p : NonsimpleCyclicRuns G ell) : CyclicCollisionCode G ell s :=
  Classical.choose (exists_cyclicCollisionCode_realization G ell s D hell hg
    hshort hs p.1 p.2)
theorem chosenCyclicCollisionCode_spec
    (G : PhysicalGraph) (ell s D : ℕ) (hell : 0 < ell)
    (hg : ShortWalks.GirthGreater G.toSimpleGraph D)
    (hshort : 2 * s ≤ D) (hs : 0 < s)
    (p : NonsimpleCyclicRuns G ell) :
    ∃ v : ClosedEndpointRuns (G := G)
        ((chosenCyclicCollisionCode G ell s D hell hg hshort hs p).2.2.1.1.val - 1),
      ∃ hroot : head G v.1.2.1 =
        tail G (chosenCyclicCollisionCode G ell s D hell hg hshort hs p).2.2.2.1.1.1,
        (chosenCyclicCollisionCode G ell s D hell hg hshort hs p).1.val + 1 ≤ ell ∧
        1 ≤ (chosenCyclicCollisionCode G ell s D hell hg hshort hs p).2.1.val ∧
        reverseClosedRunTail G s
          (chosenCyclicCollisionCode G ell s D hell hg hshort hs p).2.2.1.1.val hs
          (chosenCyclicCollisionCode G ell s D hell hg hshort hs p).2.2.1.2.2
          v.1.2.2 hroot =
            (chosenCyclicCollisionCode G ell s D hell hg hshort hs p).2.2.2.2 ∧
        runDarts G
            ((chosenCyclicCollisionCode G ell s D hell hg hshort hs p).2.1.val - 1)
            (chosenCyclicCollisionCode G ell s D hell hg hshort hs p).2.2.2.1.1.2.2 ++
          runDarts G
            ((chosenCyclicCollisionCode G ell s D hell hg hshort hs p).2.2.1.1.val - 1)
            v.1.2.2 =
          (walkDarts G (cyclicRunWalk G ell p.1)).drop
              ((chosenCyclicCollisionCode G ell s D hell hg hshort hs p).1.val + 1) ++
            (walkDarts G (cyclicRunWalk G ell p.1)).take
              ((chosenCyclicCollisionCode G ell s D hell hg hshort hs p).1.val + 1) := by
  exact Classical.choose_spec (exists_cyclicCollisionCode_realization G ell s D hell hg
    hshort hs p.1 p.2)
theorem chosenCyclicCollisionCode_injective
    (G : PhysicalGraph) (ell s D : ℕ) (hell : 0 < ell)
    (hg : ShortWalks.GirthGreater G.toSimpleGraph D)
    (hshort : 2 * s ≤ D) (hs : 0 < s)
    {p p' : NonsimpleCyclicRuns G ell}
    (hcode : chosenCyclicCollisionCode G ell s D hell hg hshort hs p =
      chosenCyclicCollisionCode G ell s D hell hg hshort hs p') : p = p' := by
  have hp := chosenCyclicCollisionCode_spec G ell s D hell hg hshort hs p
  have hp' := chosenCyclicCollisionCode_spec G ell s D hell hg hshort hs p'
  rw [← hcode] at hp'
  rcases hp with ⟨v, hr, _, _, hc, hw⟩
  rcases hp' with ⟨v', hr', _, _, hc', hw'⟩
  have hruns := cyclicRuns_eq_of_common_collision_realization G ell s D hs hg
    hshort hell (chosenCyclicCollisionCode G ell s D hell hg hshort hs p)
    v v' hr hr' hc hc' hw hw'
  exact Subtype.ext hruns
end Erdos1016.Proof.CollisionTailReconstruction
end
end
section
universe u v
noncomputable section
namespace Erdos1016.Proof.PositionedCollisionInjection
open Erdos1016
open Erdos1016.Nonbacktracking
open Erdos1016.Proof.WalkPrefix
open Erdos1016.Proof.CollisionSplitCodes
open Erdos1016.Proof.CollisionTailReconstruction
private theorem cast_sigma_snd {α : Type u} (F : ℕ → α → Type v)
    {n m : ℕ} (h : n = m) (a : α) (x : F n a) :
    cast (congrArg (fun k => Σ y : α, F k y) h) ⟨a, x⟩ =
      ⟨a, cast (congrArg (fun k => F k a) h) x⟩ := by
  cases h
  rfl
private def reconstructedLongLength (ell s : ℕ) (a : SplitLength ell s) :
    {b : Fin ell // a.val.val + b.val = ell ∧ s < b.val} := by
  have hapos : 0 < a.val.val := by omega
  refine ⟨⟨ell - a.val.val, ?_⟩, ?_⟩
  · omega
  · constructor
    · simp only [Fin.val_mk]
      omega
    · exact a.2.2
def fromPositionedSplitCode (G : PhysicalGraph) (ell s : ℕ)
    (z : Σ a : SplitLength ell s, PositionedSplitCodeFiber G ell s a) :
    CyclicCollisionCode G ell s := by
  let b := reconstructedLongLength ell s z.1
  exact ⟨z.2.1, z.1.val,
    ⟨b.1, b.2⟩,
    z.2.2.1, z.2.2.2⟩
theorem from_toPositionedSplitCode
    (G : PhysicalGraph) (ell s : ℕ)
    (c : CyclicCollisionCode G ell s)
    (hshort : 1 ≤ c.2.1.val) :
    fromPositionedSplitCode G ell s (toPositionedSplitCode G ell s c hshort) = c := by
  rcases c with ⟨offset, shortLength, longLength, shortArc, suffix⟩
  change 1 ≤ shortLength.val at hshort
  have hsum := longLength.2.1
  have htail := longLength.2.2
  let a : SplitLength ell s := ⟨shortLength, by constructor <;> omega⟩
  have hlen : ell - shortLength.val - s - 1 = longLength.val - s - 1 := by omega
  unfold fromPositionedSplitCode toPositionedSplitCode
  dsimp
  simp only [Sigma.mk.injEq]
  constructor
  · trivial
  ·
    let b' := reconstructedLongLength ell s a
    have hbval : b'.1.val = longLength.1.val := by
      simp [b', reconstructedLongLength, a]
      omega
    have hLong : b' = longLength := by
      apply Subtype.ext
      apply Fin.ext
      exact hbval
    let F : ℕ → ClosedEndpointRuns (G := G) (shortLength.val - 1) → Type 0 :=
      fun n u => StartingRuns G n (tail G u.1.1)
    have htype := congrArg (fun n => Σ u : ClosedEndpointRuns (G := G)
      (shortLength.val - 1), StartingRuns G n (tail G u.1.1)) hlen.symm
    have htransport : cast htype (⟨shortArc, suffix⟩ : Σ u : ClosedEndpointRuns (G := G) (shortLength.val - 1), F (longLength.val - s - 1) u) =
        (⟨shortArc, hlen.symm ▸ suffix⟩ : Σ u : ClosedEndpointRuns (G := G) (shortLength.val - 1), F (ell - shortLength.val - s - 1) u) := by
      simpa [F, eqRec_eq_cast] using cast_sigma_snd (F := F) hlen.symm shortArc suffix
    have hrest : HEq
        (⟨shortArc, hlen.symm ▸ suffix⟩ : Σ u : ClosedEndpointRuns (G := G) (shortLength.val - 1), F (ell - shortLength.val - s - 1) u)
        (⟨shortArc, suffix⟩ : Σ u : ClosedEndpointRuns (G := G) (shortLength.val - 1), F (longLength.val - s - 1) u) := by
      exact (heq_of_eq htransport).symm.trans (cast_heq htype (⟨shortArc, suffix⟩ : Σ u : ClosedEndpointRuns (G := G) (shortLength.val - 1), F (longLength.val - s - 1) u))
    have hinner :
        (⟨b', (⟨shortArc, hlen.symm ▸ suffix⟩ :
          Σ u : ClosedEndpointRuns (G := G) (shortLength.val - 1),
            StartingRuns G (ell - shortLength.val - s - 1) (tail G u.1.1))⟩ :
          Σ b : {b : Fin ell // shortLength.val + b.val = ell ∧ s < b.val},
            Σ u : ClosedEndpointRuns (G := G) (shortLength.val - 1),
              StartingRuns G (b.val.val - s - 1) (tail G u.1.1)) =
        ⟨longLength, ⟨shortArc, suffix⟩⟩ := Sigma.ext hLong hrest
    exact heq_of_eq (Sigma.ext rfl (heq_of_eq hinner))
def positionedSplitCodeMap (G : PhysicalGraph) (ell s : ℕ) :
    {c : CyclicCollisionCode G ell s // 1 ≤ c.2.1.val} →
      Σ a : SplitLength ell s, PositionedSplitCodeFiber G ell s a :=
  fun c => toPositionedSplitCode G ell s c.1 c.2
theorem toPositionedSplitCode_injective (G : PhysicalGraph) (ell s : ℕ) :
    Function.Injective (positionedSplitCodeMap G ell s) := by
  intro x y hxy
  apply Subtype.ext
  have h := congrArg (fromPositionedSplitCode G ell s) hxy
  simpa [positionedSplitCodeMap, from_toPositionedSplitCode] using h
end Erdos1016.Proof.PositionedCollisionInjection
end
end
section
noncomputable section
namespace Erdos1016.Proof.HighGirthCollisionArithmetic
def prefixMass (V : ℕ → ℝ) (ℓ : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 (ℓ - 1), V a
def normalizedCollisionMass (bad : ℕ → ℝ) (L : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.Icc 1 L, bad ℓ / (2 * (ℓ : ℝ))
theorem collision_error_sum_le
    (V bad : ℕ → ℝ) (L s : ℕ) (S : ℝ)
    (hS : 0 ≤ S)
    (hVnonneg : ∀ a ∈ Finset.Icc 1 L, 0 ≤ V a)
    (hVsum : (∑ a ∈ Finset.Icc 1 L, V a) ≤ (3 : ℝ) * L * S)
    (slice_bound : ∀ ℓ ∈ Finset.Icc 1 L,
      bad ℓ ≤ (3 / 2 : ℝ) * (ℓ : ℝ) * (1 / 2 : ℝ) ^ s * prefixMass V ℓ) :
    normalizedCollisionMass bad L ≤
      (9 / 4 : ℝ) * (L : ℝ) ^ 2 * (1 / 2 : ℝ) ^ s * S := by
  classical
  let q : ℝ := (1 / 2 : ℝ) ^ s
  let Vtot : ℝ := ∑ a ∈ Finset.Icc 1 L, V a
  have hq : 0 ≤ q := by positivity
  have hVtot : 0 ≤ Vtot := by
    dsimp [Vtot]
    apply Finset.sum_nonneg
    intro a ha
    exact hVnonneg a ha
  have hprefix_le (ℓ : ℕ) (hℓ : ℓ ∈ Finset.Icc 1 L) :
      prefixMass V ℓ ≤ Vtot := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro a ha
      have ha' := Finset.mem_Icc.mp ha
      have hℓ' := Finset.mem_Icc.mp hℓ
      simp only [Finset.mem_Icc]
      exact ⟨ha'.1, ha'.2.trans (Nat.sub_le ℓ 1 |>.trans hℓ'.2)⟩
    · intro a ha hnot
      exact hVnonneg a ha
  have hcardIcc : (Finset.Icc 1 L).card = L := by
    simp
  have hprefix_sum :
      (∑ ℓ ∈ Finset.Icc 1 L, prefixMass V ℓ) ≤ (L : ℝ) * Vtot := by
    calc
      _ ≤ ∑ _ℓ ∈ Finset.Icc 1 L, Vtot := by
        apply Finset.sum_le_sum
        intro ℓ hℓ
        exact hprefix_le ℓ hℓ
      _ = (L : ℝ) * Vtot := by rw [← hcardIcc]; simp
  have hslice_sum :
      normalizedCollisionMass bad L ≤
        ((3 / 4 : ℝ) * q) *
          (∑ ℓ ∈ Finset.Icc 1 L, prefixMass V ℓ) := by
    unfold normalizedCollisionMass
    calc
      (∑ ℓ ∈ Finset.Icc 1 L, bad ℓ / (2 * (ℓ : ℝ))) ≤
          ∑ ℓ ∈ Finset.Icc 1 L, (3 / 4 : ℝ) * q * prefixMass V ℓ := by
        apply Finset.sum_le_sum
        intro ℓ hℓ
        have hℓpos : 0 < (ℓ : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.mp hℓ).1
        have hden : 0 < 2 * (ℓ : ℝ) := by positivity
        have hb := slice_bound ℓ hℓ
        have hb' : bad ℓ ≤
            (3 / 2 : ℝ) * (ℓ : ℝ) * q * prefixMass V ℓ := by
          simpa [q] using hb
        calc
          bad ℓ / (2 * (ℓ : ℝ)) ≤
              ((3 / 2 : ℝ) * (ℓ : ℝ) * q * prefixMass V ℓ) /
                (2 * (ℓ : ℝ)) := div_le_div_of_nonneg_right hb' hden.le
          _ = (3 / 4 : ℝ) * q * prefixMass V ℓ := by
                field_simp
                ring
      _ = ((3 / 4 : ℝ) * q) *
          (∑ ℓ ∈ Finset.Icc 1 L, prefixMass V ℓ) := by
            rw [← Finset.mul_sum]
  have hfactor : 0 ≤ (3 / 4 : ℝ) * q * (L : ℝ) := by positivity
  have hVsum' : Vtot ≤ (3 : ℝ) * (L : ℝ) * S := by
    simpa [Vtot] using hVsum
  calc
    normalizedCollisionMass bad L ≤
        ((3 / 4 : ℝ) * q) *
          (∑ ℓ ∈ Finset.Icc 1 L, prefixMass V ℓ) := hslice_sum
    _ ≤ ((3 / 4 : ℝ) * q) * ((L : ℝ) * Vtot) := by
      exact mul_le_mul_of_nonneg_left hprefix_sum (by positivity)
    _ ≤ ((3 / 4 : ℝ) * q) *
          ((L : ℝ) * ((3 : ℝ) * (L : ℝ) * S)) := by
      apply mul_le_mul_of_nonneg_left
      · exact mul_le_mul_of_nonneg_left hVsum' (by positivity)
      · positivity
    _ = (9 / 4 : ℝ) * (L : ℝ) ^ 2 * (1 / 2 : ℝ) ^ s * S := by
      dsimp [q]
      ring
end Erdos1016.Proof.HighGirthCollisionArithmetic
end
end
section
noncomputable section
namespace Erdos1016.Nonbacktracking
variable {G : PhysicalGraph}
local instance tailKernelDecidable (p : Prop) : Decidable p := Classical.propDecidable p
abbrev ClosedRunAttachmentChoices (n : ℕ)
    (core : ClosedEndpointRuns (G := G) n) :=
  {d : Dart G // Next G d core.1.1 ∧
    Next G core.1.2.1 (reverse G d)}
theorem closedRunAttachmentChoices_card_le_one
    (hmax : ∀ v, G.degree v ≤ 3) (n : ℕ)
    (core : ReducedClosedEndpointRuns (G := G) n) :
    Fintype.card (ClosedRunAttachmentChoices (G := G) n core.1) ≤ 1 := by
  classical
  let v := tail G core.1.1.1
  let c := core.1.1.1
  let e := core.1.1.2.1
  let r := reverse G e
  have hclosed : tail G c = head G e := core.1.2
  have hc : tail G c = v := rfl
  have hr : tail G r = v := by
    dsimp [r, v]
    rw [tail_reverse, hclosed]
  have hcr : c ≠ r := by
    intro h
    apply core.2
    have := congrArg (reverse G) h
    simpa [c, r] using this.symm
  let enc : (ClosedRunAttachmentChoices (G := G) n core.1 ⊕ Unit) ⊕ Unit →
      {x : Dart G // tail G x = v} := fun z =>
    match z with
    | Sum.inl (Sum.inl d) => ⟨reverse G d.1, by
        have h := d.2.1.1
        dsimp [v, c] at h
        simpa [head_reverse] using h⟩
    | Sum.inl (Sum.inr _) => ⟨c, hc⟩
    | Sum.inr _ => ⟨r, hr⟩
  have henc : Function.Injective enc := by
    intro x y h
    cases x with
    | inl x => cases x with
      | inl dx => cases y with
        | inl y => cases y with
          | inl dy =>
              have hrev : reverse G dx.1 = reverse G dy.1 := congrArg Subtype.val h
              have hd : dx.1 = dy.1 := (reverseEquiv G).injective hrev
              exact congrArg (fun z => Sum.inl (Sum.inl z)) (Subtype.ext hd)
          | inr _ =>
              have heq : reverse G dx.1 = c := congrArg Subtype.val h
              have hn := dx.2.1.2
              exact False.elim (hn (by simpa [c] using heq.symm))
        | inr _ =>
            have heq : reverse G dx.1 = r := congrArg Subtype.val h
            have hn := dx.2.2.2
            apply False.elim (hn (by simpa [r] using heq))
      | inr _ => cases y with
        | inl y => cases y with
          | inl dy =>
              have heq : c = reverse G dy.1 := congrArg Subtype.val h
              have hn := dy.2.1.2
              exact False.elim (hn (by simpa [c] using heq))
          | inr u => cases u; rfl
        | inr _ =>
            have heq : c = r := congrArg Subtype.val h
            exact False.elim (hcr heq)
    | inr _ => cases y with
      | inl y => cases y with
        | inl dy =>
            have heq : r = reverse G dy.1 := congrArg Subtype.val h
            have hn := dy.2.2.2
            apply False.elim (hn (by simpa [r] using heq.symm))
        | inr _ =>
            have heq : r = c := congrArg Subtype.val h
            exact False.elim (hcr heq.symm)
      | inr u => cases u; rfl
  have hcard := Fintype.card_le_of_injective enc henc
  have hsum : Fintype.card ((ClosedRunAttachmentChoices (G := G) n core.1 ⊕ Unit) ⊕ Unit) =
      Fintype.card (ClosedRunAttachmentChoices (G := G) n core.1) + 2 := by simp
  have hcard' : Fintype.card (ClosedRunAttachmentChoices (G := G) n core.1) + 2 ≤
      G.degree v := by
    calc
      _ = Fintype.card ((ClosedRunAttachmentChoices (G := G) n core.1 ⊕ Unit) ⊕ Unit) :=
        hsum.symm
      _ ≤ Fintype.card {x : Dart G // tail G x = v} := hcard
      _ = G.degree v := Proof.WalkPrefix.card_starting_darts G v
  have hdeg := hmax v
  have hbound : Fintype.card (ClosedRunAttachmentChoices (G := G) n core.1) + 2 ≤ 3 :=
    hcard'.trans hdeg
  have hbound' : Fintype.card (ClosedRunAttachmentChoices (G := G) n core.1) + 2 ≤ 1 + 2 := by
    simpa using hbound
  exact (Nat.add_le_add_iff_right).mp hbound'
theorem closedRunAttachmentChoices_card_le_two
    (hmax : ∀ v, G.degree v ≤ 3) (n : ℕ)
    (core : ClosedEndpointRuns (G := G) n) :
    Fintype.card (ClosedRunAttachmentChoices (G := G) n core) ≤ 2 := by
  classical
  let f : ClosedRunAttachmentChoices (G := G) n core →
      {d : Dart G // Next G d core.1.1} := fun d => ⟨d.1, d.2.1⟩
  have hinj : Function.Injective f := by
    intro d e h
    apply Subtype.ext
    exact congrArg (fun x : {d : Dart G // Next G d core.1.1} => x.1) h
  exact le_trans (Fintype.card_le_of_injective _ hinj)
    (seamPredecessor_card_le_two (G := G) hmax core.1.1)
def sigmaSubtypeSplit {α : Type*} [DecidableEq α] (P : α → Prop) [DecidablePred P]
    (F : α → Type*) :
    (Σ a : α, F a) ≃
      (Σ a : {a : α // P a}, F a.1) ⊕ (Σ a : {a : α // ¬ P a}, F a.1) := by
  classical
  refine
    { toFun := fun x => if h : P x.1 then Sum.inl ⟨⟨x.1, h⟩, x.2⟩
        else Sum.inr ⟨⟨x.1, h⟩, x.2⟩
      invFun := Sum.elim (fun x => ⟨x.1.1, x.2⟩) (fun x => ⟨x.1.1, x.2⟩)
      left_inv := ?_
      right_inv := ?_ }
  · intro x
    rcases x with ⟨a, b⟩
    by_cases h : P a <;> simp [h]
  · intro x
    rcases x with (⟨⟨a, h⟩, b⟩ | ⟨⟨a, h⟩, b⟩) <;> simp [h]
def seamTailChoiceEncoding (n : ℕ) : ClosedSeamRuns (G := G) n →
    Σ core : ClosedEndpointRuns (G := G) n,
      ClosedRunAttachmentChoices (G := G) n core
  | z => by
      let p := (seamClosedEquiv (G := G) n).symm z
      let raw := seamStrip n p.2
      let hc : tail G raw.1 = head G raw.2.1 :=
        seamStrip_preserves_closed_endpoints (G := G) n p.2
      exact ⟨⟨raw, hc⟩,
        ⟨p.1, seamStrip_boundary_steps (G := G) n p.2⟩⟩
theorem seamTailChoiceEncoding_injective (n : ℕ) :
    Function.Injective (seamTailChoiceEncoding (G := G) n) := by
  intro z w h
  have hcore : (seamTailChoiceEncoding (G := G) n z).1 =
      (seamTailChoiceEncoding (G := G) n w).1 := congrArg Sigma.fst h
  have hdart : (seamTailChoiceEncoding (G := G) n z).2.1 =
      (seamTailChoiceEncoding (G := G) n w).2.1 := congrArg (fun x => x.2.1) h
  let p := (seamClosedEquiv (G := G) n).symm z
  let q := (seamClosedEquiv (G := G) n).symm w
  have henc : seamCoreEncoding (G := G) n p = seamCoreEncoding (G := G) n q := by
    exact Sigma.ext hdart (heq_of_eq (congrArg Subtype.val hcore))
  have hpq : p = q := seamCoreEncoding_injective (G := G) n henc
  exact (seamClosedEquiv (G := G) n).symm.injective hpq
def nonReducedClosedEquivSeamed (n : ℕ) :
    {core : ClosedEndpointRuns (G := G) n //
      ¬ core.1.2.1 ≠ reverse G core.1.1} ≃
    SeamedClosedEndpointRuns (G := G) n where
  toFun core := ⟨core.1, not_ne_iff.mp core.2⟩
  invFun core := ⟨core.1, not_ne_iff.mpr core.2⟩
  left_inv core := by apply Subtype.ext; rfl
  right_inv core := by apply Subtype.ext; rfl
theorem closedSeamRuns_card_le_reduced_add_twice_seamed (n : ℕ)
    (hmax : ∀ v, G.degree v ≤ 3) :
    Fintype.card (ClosedSeamRuns (G := G) n) ≤
      Fintype.card (ReducedClosedEndpointRuns (G := G) n) +
        2 * Fintype.card (SeamedClosedEndpointRuns (G := G) n) := by
  classical
  let A := ClosedEndpointRuns (G := G) n
  let P : A → Prop := fun core => core.1.2.1 ≠ reverse G core.1.1
  let F : A → Type := fun core => ClosedRunAttachmentChoices (G := G) n core
  have hsplit : Fintype.card (Σ core : A, F core) =
      Fintype.card (Σ core : {core : A // P core}, F core.1) +
        Fintype.card (Σ core : {core : A // ¬ P core}, F core.1) := by
    have he := Fintype.card_congr (sigmaSubtypeSplit (α := A) P F)
    simpa using he
  have hgood : Fintype.card (Σ core : {core : A // P core}, F core.1) ≤
      Fintype.card {core : A // P core} := by
    rw [Fintype.card_sigma]
    calc
      (∑ core : {core : A // P core}, Fintype.card (F core.1)) ≤
          ∑ _core : {core : A // P core}, 1 := by
        apply Finset.sum_le_sum
        intro core _
        simpa [F] using closedRunAttachmentChoices_card_le_one (G := G)
          hmax n ⟨core.1, core.2⟩
      _ = Fintype.card {core : A // P core} := by simp
  have hbad : Fintype.card (Σ core : {core : A // ¬ P core}, F core.1) ≤
      2 * Fintype.card {core : A // ¬ P core} := by
    rw [Fintype.card_sigma]
    calc
      (∑ core : {core : A // ¬ P core}, Fintype.card (F core.1)) ≤
          ∑ _core : {core : A // ¬ P core}, 2 := by
        apply Finset.sum_le_sum
        intro core _
        simpa [F] using closedRunAttachmentChoices_card_le_two (G := G)
          hmax n core.1
      _ = 2 * Fintype.card {core : A // ¬ P core} := by simp [Nat.mul_comm]
  have hgood_eq : Fintype.card {core : A // P core} =
      Fintype.card (ReducedClosedEndpointRuns (G := G) n) := by
    rfl
  have hbad_eq : Fintype.card {core : A // ¬ P core} =
      Fintype.card (SeamedClosedEndpointRuns (G := G) n) :=
    Fintype.card_congr (nonReducedClosedEquivSeamed (G := G) n)
  calc
    Fintype.card (ClosedSeamRuns (G := G) n) ≤
        Fintype.card (Σ core : A, F core) :=
      Fintype.card_le_of_injective (seamTailChoiceEncoding (G := G) n)
        (seamTailChoiceEncoding_injective (G := G) n)
    _ = Fintype.card (Σ core : {core : A // P core}, F core.1) +
        Fintype.card (Σ core : {core : A // ¬ P core}, F core.1) := hsplit
    _ ≤ Fintype.card {core : A // P core} +
        2 * Fintype.card {core : A // ¬ P core} := Nat.add_le_add hgood hbad
    _ = Fintype.card (ReducedClosedEndpointRuns (G := G) n) +
        2 * Fintype.card (SeamedClosedEndpointRuns (G := G) n) := by
      rw [hgood_eq, hbad_eq]
def reducedRunTailCount (R : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n / 2), 2 ^ i * R (n - 2 * (i + 1))
theorem reducedRunTailCount_succ_two (R : ℕ → ℕ) (n : ℕ) :
    reducedRunTailCount R (n + 2) = R n + 2 * reducedRunTailCount R n := by
  unfold reducedRunTailCount
  have hdiv : (n + 2) / 2 = n / 2 + 1 := by omega
  rw [hdiv, Finset.sum_range_succ']
  have hfirst : n + 2 - 2 * (0 + 1) = n := by omega
  rw [hfirst, pow_zero, one_mul]
  rw [Nat.add_comm]
  apply congrArg (fun x : ℕ => R n + x)
  calc
    (∑ i ∈ Finset.range (n / 2), 2 ^ (i + 1) *
        R (n + 2 - 2 * (i + 1 + 1))) =
      ∑ i ∈ Finset.range (n / 2), 2 * (2 ^ i * R (n - 2 * (i + 1))) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hidx : n + 2 - 2 * (i + 1 + 1) = n - 2 * (i + 1) := by omega
        rw [pow_succ, hidx]
        ring
    _ = 2 * (∑ i ∈ Finset.range (n / 2), 2 ^ i * R (n - 2 * (i + 1))) := by
      rw [Finset.mul_sum]
theorem seamedClosedEndpointRuns_card_zero :
    Fintype.card (SeamedClosedEndpointRuns (G := G) 0) = 0 := by
  classical
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨?_⟩
  intro z
  exact (run_zero_seam_impossible (G := G) z.1.1.2.2) z.2
theorem seamedClosedEndpointRuns_card_one :
    Fintype.card (SeamedClosedEndpointRuns (G := G) 1) = 0 := by
  classical
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨?_⟩
  intro z
  exact (run_one_seam_impossible (G := G) z.1.1.2.2) z.2
theorem seamedClosedEndpointRuns_card_le_reducedRunTailCount
    (hmax : ∀ v, G.degree v ≤ 3) :
    ∀ n, Fintype.card (SeamedClosedEndpointRuns (G := G) n) ≤
      reducedRunTailCount (fun k => Fintype.card (ReducedClosedEndpointRuns (G := G) k)) n := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      cases k with
      | zero =>
          simp [seamedClosedEndpointRuns_card_zero, reducedRunTailCount]
      | succ k =>
          cases k with
          | zero =>
              simp [seamedClosedEndpointRuns_card_one, reducedRunTailCount]
          | succ n =>
              have hrec := closedSeamRuns_card_le_reduced_add_twice_seamed
                (G := G) n hmax
              have hsmall := ih n (by omega)
              rw [reducedRunTailCount_succ_two]
              calc
                Fintype.card (SeamedClosedEndpointRuns (G := G) (n + 2)) ≤
                    Fintype.card (ReducedClosedEndpointRuns (G := G) n) +
                      2 * Fintype.card (SeamedClosedEndpointRuns (G := G) n) := hrec
                _ ≤ Fintype.card (ReducedClosedEndpointRuns (G := G) n) +
                      2 * reducedRunTailCount
                        (fun k => Fintype.card (ReducedClosedEndpointRuns (G := G) k)) n :=
                  Nat.add_le_add_left (Nat.mul_le_mul_left 2 hsmall) _
theorem closedEndpointRuns_card_le_reducedRunTailCount
    (hmax : ∀ v, G.degree v ≤ 3) (n : ℕ) :
    Fintype.card (ClosedEndpointRuns (G := G) n) ≤
      Fintype.card (ReducedClosedEndpointRuns (G := G) n) +
        reducedRunTailCount
          (fun k => Fintype.card (ReducedClosedEndpointRuns (G := G) k)) n := by
  calc
    Fintype.card (ClosedEndpointRuns (G := G) n) ≤
        Fintype.card (ReducedClosedEndpointRuns (G := G) n) +
          Fintype.card (SeamedClosedEndpointRuns (G := G) n) :=
      closedEndpointRuns_card_le_reduced_add_seamed (G := G) n
    _ ≤ Fintype.card (ReducedClosedEndpointRuns (G := G) n) +
          reducedRunTailCount
            (fun k => Fintype.card (ReducedClosedEndpointRuns (G := G) k)) n :=
      Nat.add_le_add_left
        (seamedClosedEndpointRuns_card_le_reducedRunTailCount (G := G) hmax n) _
end Erdos1016.Nonbacktracking
end
end
section
noncomputable section
namespace Erdos1016.Proof.CycleRunTailArithmetic
open scoped BigOperators
def corePrefixMass (T : ℕ → ℝ) (L : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 L, T t
def shiftedCoreMass (T : ℕ → ℝ) (L j : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 (L - 2 * j), T t
theorem shiftedCoreMass_le (T : ℕ → ℝ) (L j : ℕ)
    (hT : ∀ t ∈ Finset.Icc 1 L, 0 ≤ T t) :
    shiftedCoreMass T L j ≤ corePrefixMass T L := by
  unfold shiftedCoreMass corePrefixMass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro t ht
    have ht' := Finset.mem_Icc.mp ht
    simp only [Finset.mem_Icc]
    exact ⟨ht'.1, ht'.2.trans (Nat.sub_le L (2 * j))⟩
  · intro t ht hnot
    exact hT t ht
theorem tail_kernel_sum_le_half (L : ℕ) :
    (∑ j ∈ Finset.Icc 1 L, (1 / 2 : ℝ) ^ (j + 1)) ≤ 1 / 2 := by
  have hsum :
      (∑ j ∈ Finset.Icc 1 L, (1 / 2 : ℝ) ^ (j + 1)) =
        (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (L + 1) := by
    induction L with
    | zero => simp
    | succ L ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ L + 1)]
        rw [ih]
        rw [show L + 1 + 1 = (L + 1) + 1 by omega, pow_succ]
        ring
  rw [hsum]
  have hpow : 0 ≤ (1 / 2 : ℝ) ^ (L + 1) := by positivity
  linarith
theorem weighted_tail_mass_le_half
    (L : ℕ) (coreMass : ℝ) (shiftedMass : ℕ → ℝ)
    (hcore : 0 ≤ coreMass)
    (hshift : ∀ j ∈ Finset.Icc 1 L, shiftedMass j ≤ coreMass) :
    (∑ j ∈ Finset.Icc 1 L,
      (1 / 2 : ℝ) ^ (j + 1) * shiftedMass j) ≤ coreMass / 2 := by
  have hterm (j : ℕ) (hj : j ∈ Finset.Icc 1 L) :
      (1 / 2 : ℝ) ^ (j + 1) * shiftedMass j ≤
        (1 / 2 : ℝ) ^ (j + 1) * coreMass := by
    apply mul_le_mul_of_nonneg_left (hshift j hj)
    positivity
  calc
    _ ≤ ∑ j ∈ Finset.Icc 1 L,
        (1 / 2 : ℝ) ^ (j + 1) * coreMass := by
          apply Finset.sum_le_sum
          intro j hj
          exact hterm j hj
    _ = (∑ j ∈ Finset.Icc 1 L, (1 / 2 : ℝ) ^ (j + 1)) * coreMass := by
          rw [Finset.sum_mul]
    _ ≤ (1 / 2 : ℝ) * coreMass := by
          exact mul_le_mul_of_nonneg_right (tail_kernel_sum_le_half L) hcore
    _ = coreMass / 2 := by ring
theorem ordinary_closed_mass_le_three_L_trace
    (L : ℕ) (closedMass coreMass traceMass : ℝ)
    (T : ℕ → ℝ)
    (hcore : 0 ≤ coreMass)
    (hdecomp : closedMass ≤ coreMass +
      ∑ j ∈ Finset.Icc 1 L,
        (1 / 2 : ℝ) ^ (j + 1) * shiftedCoreMass T L j)
    (hT : ∀ t ∈ Finset.Icc 1 L, 0 ≤ T t)
    (hcore_eq : coreMass = corePrefixMass T L)
    (htrace : coreMass ≤ 2 * (L : ℝ) * traceMass)
    :
    closedMass ≤ 3 * (L : ℝ) * traceMass := by
  have hshift (j : ℕ) (hj : j ∈ Finset.Icc 1 L) :
      shiftedCoreMass T L j ≤ coreMass := by
    rw [hcore_eq]
    exact shiftedCoreMass_le T L j hT
  have htail := weighted_tail_mass_le_half L coreMass
    (shiftedCoreMass T L) hcore hshift
  have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  calc
    closedMass ≤ coreMass +
        ∑ j ∈ Finset.Icc 1 L,
          (1 / 2 : ℝ) ^ (j + 1) * shiftedCoreMass T L j := hdecomp
    _ ≤ coreMass + coreMass / 2 := add_le_add_right htail _
    _ ≤ 3 * (L : ℝ) * traceMass := by nlinarith [htrace, hcore, hL]
end Erdos1016.Proof.CycleRunTailArithmetic
end
end
set_option maxHeartbeats 1000000 in
section
noncomputable section
namespace Erdos1016.Nonbacktracking
open scoped BigOperators
variable {G : PhysicalGraph}
def ordinaryClosedRunMass (ell : ℕ) : ℝ :=
  (Fintype.card (ClosedEndpointRuns (G := G) (ell - 1)) : ℝ) / (2 : ℝ) ^ ell
def reducedClosedRunMass (ell : ℕ) : ℝ :=
  (Fintype.card (ReducedClosedEndpointRuns (G := G) (ell - 1)) : ℝ) / (2 : ℝ) ^ ell
private theorem normalized_tail_factor (ell i : ℕ) (hi : 2 * (i + 1) < ell) :
    (2 : ℝ) ^ i * (1 / 2 : ℝ) ^ ell =
      (1 / 2 : ℝ) ^ (i + 2) * (1 / 2 : ℝ) ^ (ell - 2 * (i + 1)) := by
  have hie : i ≤ ell := by omega
  have hpower : (2 : ℝ) ^ i * (1 / 2 : ℝ) ^ i = 1 := by
    rw [← mul_pow]
    norm_num
  have hsumPow : (1 / 2 : ℝ) ^ ell =
      (1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ (ell - i) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsumPow]
  calc
    (2 : ℝ) ^ i * ((1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ (ell - i)) =
        (2 : ℝ) ^ i * (1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ (ell - i) := by ring
    _ = (1 / 2 : ℝ) ^ (ell - i) := by rw [hpower]; simp
    _ = (1 / 2 : ℝ) ^ (i + 2 + (ell - 2 * (i + 1))) := by
      congr 1
      omega
    _ = (1 / 2 : ℝ) ^ (i + 2) * (1 / 2 : ℝ) ^ (ell - 2 * (i + 1)) := by
      rw [pow_add]
private theorem div_two_pow_eq_mul_invpow (x : ℝ) (n : ℕ) :
    x / (2 : ℝ) ^ n = x * (1 / 2 : ℝ) ^ n := by
  rw [div_eq_mul_inv, ← inv_pow, one_div]
theorem normalized_reducedRunTailCount_eq (ell : ℕ) :
    (reducedRunTailCount
      (fun k => Fintype.card (ReducedClosedEndpointRuns (G := G) k))
      (ell - 1) : ℝ) / (2 : ℝ) ^ ell =
      ∑ i ∈ Finset.range ((ell - 1) / 2),
        (1 / 2 : ℝ) ^ (i + 2) * reducedClosedRunMass (G := G)
          (ell - 2 * (i + 1)) := by
  unfold reducedRunTailCount
  rw [Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hlt : 2 * (i + 1) < ell := by
    have h := Finset.mem_range.mp hi
    omega
  have hidx : ell - 1 - 2 * (i + 1) = ell - 2 * (i + 1) - 1 := by omega
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  unfold reducedClosedRunMass
  rw [hidx]
  calc
    ((2 : ℝ) ^ i *
        (Fintype.card (ReducedClosedEndpointRuns (G := G)
          (ell - 2 * (i + 1) - 1)) : ℝ)) / (2 : ℝ) ^ ell
        = (Fintype.card (ReducedClosedEndpointRuns (G := G)
            (ell - 2 * (i + 1) - 1)) : ℝ) *
            ((2 : ℝ) ^ i * (1 / 2 : ℝ) ^ ell) := by
          rw [div_two_pow_eq_mul_invpow]
          ring
    _ = (1 / 2 : ℝ) ^ (i + 2) *
          ((Fintype.card (ReducedClosedEndpointRuns (G := G)
            (ell - 2 * (i + 1) - 1)) : ℝ) *
              (1 / 2 : ℝ) ^ (ell - 2 * (i + 1))) := by
          rw [normalized_tail_factor ell i hlt]
          ring
    _ = (1 / 2 : ℝ) ^ (i + 2) *
          ((Fintype.card (ReducedClosedEndpointRuns (G := G)
            (ell - 2 * (i + 1) - 1)) : ℝ) /
              (2 : ℝ) ^ (ell - 2 * (i + 1))) := by
          rw [div_two_pow_eq_mul_invpow]
theorem ordinaryClosedRunMass_le_core_and_tails
    (hmax : ∀ v, G.degree v ≤ 3) (ell : ℕ) :
    ordinaryClosedRunMass (G := G) ell ≤ reducedClosedRunMass (G := G) ell +
      ∑ i ∈ Finset.range ((ell - 1) / 2),
        (1 / 2 : ℝ) ^ (i + 2) * reducedClosedRunMass (G := G)
          (ell - 2 * (i + 1)) := by
  have hcount := closedEndpointRuns_card_le_reducedRunTailCount (G := G) hmax
    (ell - 1)
  have hdiv := div_le_div_of_nonneg_right (Nat.cast_le.mpr hcount)
    (show 0 ≤ (2 : ℝ) ^ ell by positivity)
  rw [Nat.cast_add] at hdiv
  rw [add_div] at hdiv
  rw [normalized_reducedRunTailCount_eq (G := G) ell] at hdiv
  simpa [ordinaryClosedRunMass, reducedClosedRunMass] using hdiv
theorem tailKernel_double_sum_reindex (L : ℕ) (T : ℕ → ℝ) :
    (∑ ell ∈ Finset.Icc 1 L, ∑ i ∈ Finset.range ((ell - 1) / 2),
      (1 / 2 : ℝ) ^ (i + 2) * T (ell - 2 * (i + 1))) =
    ∑ j ∈ Finset.Icc 1 L, (1 / 2 : ℝ) ^ (j + 1) *
      ∑ t ∈ Finset.Icc 1 (L - 2 * j), T t := by
  rw [Finset.sum_sigma']
  simp_rw [Finset.mul_sum]
  conv_rhs =>
    rw [Finset.sum_sigma']
  apply Finset.sum_bij
    (fun x _ => ⟨x.2 + 1, x.1 - 2 * (x.2 + 1)⟩)
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hx ⊢
    obtain ⟨⟨hEllLo, hEllHi⟩, hIdx⟩ := hx
    constructor
    · constructor <;> omega
    · constructor
      · omega
      · omega
  · intro x hx y hy hxy
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hx hy
    simp only [Sigma.mk.inj_iff] at hxy
    obtain ⟨hIdx, hCore⟩ := hxy
    have hI : x.2 = y.2 := by omega
    have hxbound : 2 * (x.2 + 1) ≤ x.1 := by omega
    have hybound : 2 * (y.2 + 1) ≤ y.1 := by omega
    have hCore' : x.1 - 2 * (x.2 + 1) = y.1 - 2 * (x.2 + 1) := by
      simpa [hI] using hCore
    have hEll : x.1 = y.1 := by
      have := congrArg (fun n => n + 2 * (x.2 + 1)) hCore'
      have hybound' : 2 * (x.2 + 1) ≤ y.1 := by omega
      simp only [Nat.sub_add_cancel hxbound, Nat.sub_add_cancel hybound'] at this
      exact this
    cases x
    cases y
    simp_all
  · intro b hb
    cases b with
    | mk j t =>
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hb
      obtain ⟨⟨hJLo, hJHi⟩, hTLo, hTHi⟩ := hb
      refine ⟨⟨t + 2 * j, j - 1⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]
        constructor
        · constructor <;> omega
        · omega
      · simp only [Sigma.mk.inj_iff]
        have hj : j - 1 + 1 = j := Nat.sub_add_cancel (by omega)
        rw [hj, Nat.add_sub_cancel_right]
        exact ⟨rfl, HEq.rfl⟩
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hx
    obtain ⟨_, hIdx⟩ := hx
    simp only [Sigma.mk.inj_iff]
theorem ordinaryClosedRunMass_prefix_le_core_and_tails
    (hmax : ∀ v, G.degree v ≤ 3) (L : ℕ) :
    (∑ ell ∈ Finset.Icc 1 L, ordinaryClosedRunMass (G := G) ell) ≤
      (∑ ell ∈ Finset.Icc 1 L, reducedClosedRunMass (G := G) ell) +
        ∑ j ∈ Finset.Icc 1 L, (1 / 2 : ℝ) ^ (j + 1) *
          ∑ t ∈ Finset.Icc 1 (L - 2 * j), reducedClosedRunMass (G := G) t := by
  calc
    _ ≤ ∑ ell ∈ Finset.Icc 1 L,
        (reducedClosedRunMass (G := G) ell +
          ∑ i ∈ Finset.range ((ell - 1) / 2),
            (1 / 2 : ℝ) ^ (i + 2) * reducedClosedRunMass (G := G)
              (ell - 2 * (i + 1))) := by
          apply Finset.sum_le_sum
          intro ell hell
          exact ordinaryClosedRunMass_le_core_and_tails (G := G) hmax ell
    _ = (∑ ell ∈ Finset.Icc 1 L,
          reducedClosedRunMass (G := G) ell) +
        ∑ ell ∈ Finset.Icc 1 L,
          ∑ i ∈ Finset.range ((ell - 1) / 2),
            (1 / 2 : ℝ) ^ (i + 2) * reducedClosedRunMass (G := G)
              (ell - 2 * (i + 1)) := by
          rw [Finset.sum_add_distrib]
    _ = (∑ ell ∈ Finset.Icc 1 L,
          reducedClosedRunMass (G := G) ell) +
        ∑ j ∈ Finset.Icc 1 L, (1 / 2 : ℝ) ^ (j + 1) *
          ∑ t ∈ Finset.Icc 1 (L - 2 * j), reducedClosedRunMass (G := G) t := by
          rw [tailKernel_double_sum_reindex]
theorem ordinaryClosedRunMass_prefix_le_three_L_trace
    (hmax : ∀ v, G.degree v ≤ 3) (L : ℕ) (traceMass : ℝ)
    (htrace :
      (∑ t ∈ Finset.Icc 1 L, reducedClosedRunMass (G := G) t) ≤
        2 * (L : ℝ) * traceMass) :
    (∑ ell ∈ Finset.Icc 1 L, ordinaryClosedRunMass (G := G) ell) ≤
      3 * (L : ℝ) * traceMass := by
  have hcore : 0 ≤ ∑ ell ∈ Finset.Icc 1 L,
      reducedClosedRunMass (G := G) ell := by
    apply Finset.sum_nonneg
    intro ell hell
    dsimp [reducedClosedRunMass]
    positivity
  exact Erdos1016.Proof.CycleRunTailArithmetic.ordinary_closed_mass_le_three_L_trace
    L
    (∑ ell ∈ Finset.Icc 1 L, ordinaryClosedRunMass (G := G) ell)
    (∑ ell ∈ Finset.Icc 1 L, reducedClosedRunMass (G := G) ell)
    traceMass (reducedClosedRunMass (G := G)) hcore
    (ordinaryClosedRunMass_prefix_le_core_and_tails (G := G) hmax L)
    (by
      intro t ht
      dsimp [reducedClosedRunMass]
      positivity)
    rfl htrace
end Erdos1016.Nonbacktracking
end
end
set_option maxHeartbeats 1000000 in
section
noncomputable section
namespace Erdos1016.Nonbacktracking
open scoped BigOperators
variable {G : PhysicalGraph}
abbrev ClosedDartRuns (ell : ℕ) := Σ d : Dart G, Run G ell d d
def reducedEndpointRunToClosedDartRun (ell : ℕ) (hell : 0 < ell) :
    ReducedClosedEndpointRuns (G := G) (ell - 1) → ClosedDartRuns (G := G) ell :=
  fun p => by
    let d := p.1.1.1
    let e := p.1.1.2.1
    let r := p.1.1.2.2
    have hseam : Next G e d := by
      refine ⟨p.1.2.symm, ?_⟩
      intro h
      apply p.2
      have hr := congrArg (reverse G) h
      simpa using hr.symm
    let r' := run_append_step (ell - 1) r hseam
    have hlen : (ell - 1) + 1 = ell := Nat.sub_add_cancel (by omega)
    exact ⟨d, hlen ▸ r'⟩
theorem reducedEndpointRunToClosedDartRun_injective (ell : ℕ) (hell : 0 < ell) :
    Function.Injective (reducedEndpointRunToClosedDartRun (G := G) ell hell) := by
  rintro ⟨⟨⟨d, e, r⟩, hclosed⟩, hred⟩ ⟨⟨⟨d', e', r'⟩, hclosed'⟩, hred'⟩ hpq
  let hseam : Next G e d := ⟨hclosed.symm, by
    intro h
    apply hred
    have hr := congrArg (reverse G) h
    simpa using hr.symm⟩
  let hseam' : Next G e' d' := ⟨hclosed'.symm, by
    intro h
    apply hred'
    have hr := congrArg (reverse G) h
    simpa using hr.symm⟩
  have hparts := (Sigma.ext_iff).mp hpq
  have hd : d = d' := by simpa [reducedEndpointRunToClosedDartRun] using hparts.1
  subst d'
  have hrun : (Nat.sub_add_cancel (by omega : 1 ≤ ell) ▸
      run_append_step (ell - 1) r hseam) =
      (Nat.sub_add_cancel (by omega : 1 ≤ ell) ▸
        run_append_step (ell - 1) r' hseam') := by
    exact eq_of_heq (by simpa [reducedEndpointRunToClosedDartRun] using hparts.2)
  have hlist := congrArg (runDarts G ell) hrun
  have hlistLeft : runDarts G ell
      (Nat.sub_add_cancel (by omega : 1 ≤ ell) ▸
        run_append_step (ell - 1) r hseam) = runDarts G (ell - 1) (⟨d, e, r⟩ : AllRuns G (ell - 1)).2.2 ++ [d] := by
    rw [runDarts_cast (Nat.sub_add_cancel (by omega : 1 ≤ ell))]
    simpa [hseam] using run_append_step_darts (ell - 1) r hseam
  have hlistRight : runDarts G ell
      (Nat.sub_add_cancel (by omega : 1 ≤ ell) ▸
        run_append_step (ell - 1) r' hseam') = runDarts G (ell - 1) (⟨d, e', r'⟩ : AllRuns G (ell - 1)).2.2 ++ [d] := by
    rw [runDarts_cast (Nat.sub_add_cancel (by omega : 1 ≤ ell))]
    simpa [hseam'] using run_append_step_darts (ell - 1) r' hseam'
  rw [hlistLeft, hlistRight] at hlist
  have hprefix : runDarts G (ell - 1) (⟨d, e, r⟩ : AllRuns G (ell - 1)).2.2 =
      runDarts G (ell - 1) (⟨d, e', r'⟩ : AllRuns G (ell - 1)).2.2 :=
    List.append_cancel_right hlist
  have hraw : (⟨d, e, r⟩ : AllRuns G (ell - 1)) = ⟨d, e', r'⟩ :=
    allRuns_darts_injective (G := G) (ell - 1) hprefix
  apply Subtype.ext
  apply Subtype.ext
  exact hraw
theorem reducedClosedEndpointRuns_card_le_closedRunCount (ell : ℕ) (hell : 0 < ell) :
    Fintype.card (ReducedClosedEndpointRuns (G := G) (ell - 1)) ≤
      closedRunCount G ell := by
  calc
    Fintype.card (ReducedClosedEndpointRuns (G := G) (ell - 1)) ≤
        Fintype.card (ClosedDartRuns (G := G) ell) :=
      Fintype.card_le_of_injective
        (reducedEndpointRunToClosedDartRun (G := G) ell hell)
        (reducedEndpointRunToClosedDartRun_injective (G := G) ell hell)
    _ = closedRunCount G ell := by
      simp [ClosedDartRuns, closedRunCount, Fintype.card_sigma]
def nonbacktrackingTraceMass (L : ℕ) : ℝ :=
  ∑ ell ∈ Finset.Icc 1 L,
    (closedRunCount G ell : ℝ) / ((2 * (ell : ℝ)) * (2 : ℝ) ^ ell)
theorem reducedClosedRunMass_prefix_le_two_L_traceMass (L : ℕ) :
    (∑ ell ∈ Finset.Icc 1 L, reducedClosedRunMass (G := G) ell) ≤
      2 * (L : ℝ) * nonbacktrackingTraceMass (G := G) L := by
  have hterm (ell : ℕ) (hell : ell ∈ Finset.Icc 1 L) :
      reducedClosedRunMass (G := G) ell ≤
        2 * (L : ℝ) *
          ((closedRunCount G ell : ℝ) / ((2 * (ell : ℝ)) * (2 : ℝ) ^ ell)) := by
    have hellpos : 0 < ell := (Finset.mem_Icc.mp hell).1
    have hcard := reducedClosedEndpointRuns_card_le_closedRunCount
      (G := G) ell hellpos
    have hcast : (Fintype.card (ReducedClosedEndpointRuns (G := G) (ell - 1)) : ℝ) ≤
        (closedRunCount G ell : ℝ) := by exact_mod_cast hcard
    have hdenpos : (0 : ℝ) < (2 : ℝ) ^ ell := by positivity
    have hnorm :
        reducedClosedRunMass (G := G) ell ≤
          (closedRunCount G ell : ℝ) / (2 : ℝ) ^ ell := by
      unfold reducedClosedRunMass
      exact div_le_div_of_nonneg_right hcast (by positivity)
    have hfactor : (2 : ℝ) * (ell : ℝ) ≤ 2 * (L : ℝ) := by
      have := (Finset.mem_Icc.mp hell).2
      exact_mod_cast (Nat.mul_le_mul_left 2 this)
    have htracepos : 0 ≤
        (closedRunCount G ell : ℝ) / ((2 * (ell : ℝ)) * (2 : ℝ) ^ ell) := by
      positivity
    have hscale :
        (closedRunCount G ell : ℝ) / (2 : ℝ) ^ ell ≤
          2 * (L : ℝ) *
            ((closedRunCount G ell : ℝ) /
              ((2 * (ell : ℝ)) * (2 : ℝ) ^ ell)) := by
      have heq :
          2 * (ell : ℝ) *
              ((closedRunCount G ell : ℝ) /
                ((2 * (ell : ℝ)) * (2 : ℝ) ^ ell)) =
            (closedRunCount G ell : ℝ) / (2 : ℝ) ^ ell := by
        field_simp [ne_of_gt hellpos]
      rw [← heq]
      exact mul_le_mul_of_nonneg_right hfactor htracepos
    exact hnorm.trans hscale
  calc
    _ ≤ ∑ ell ∈ Finset.Icc 1 L,
        2 * (L : ℝ) *
          ((closedRunCount G ell : ℝ) /
            ((2 * (ell : ℝ)) * (2 : ℝ) ^ ell)) := by
          apply Finset.sum_le_sum
          intro ell hell
          exact hterm ell hell
    _ = 2 * (L : ℝ) * nonbacktrackingTraceMass (G := G) L := by
          unfold nonbacktrackingTraceMass
          rw [Finset.mul_sum]
end Erdos1016.Nonbacktracking
end
end
section
noncomputable section
namespace Erdos1016.Nonbacktracking
variable {G : PhysicalGraph}
theorem ordinaryClosedRunMass_prefix_le_three_L_nonbacktrackingTraceMass
    (hmax : ∀ v, G.degree v ≤ 3) (L : ℕ) :
    (∑ ell ∈ Finset.Icc 1 L, ordinaryClosedRunMass (G := G) ell) ≤
      3 * (L : ℝ) * nonbacktrackingTraceMass (G := G) L := by
  exact ordinaryClosedRunMass_prefix_le_three_L_trace (G := G) hmax L
    (nonbacktrackingTraceMass (G := G) L)
    (reducedClosedRunMass_prefix_le_two_L_traceMass (G := G) L)
end Erdos1016.Nonbacktracking
end
end
section
noncomputable section
namespace Erdos1016.Proof.CollisionTraceMass
open Erdos1016.Nonbacktracking
open Erdos1016.Proof.CyclicRunCollisionSlice
open Erdos1016.Proof.CyclicRunCollisionGeometry
open Erdos1016.Proof.HighGirthCollisionArithmetic
variable (G : Erdos1016.PhysicalGraph)
theorem V_eq_ordinaryClosedRunMass (a : ℕ) :
    V G a = ordinaryClosedRunMass (G := G) a := by
  unfold V ordinaryClosedRunCount ordinaryClosedRunMass
  rw [div_pow, one_pow]
  rw [div_eq_mul_inv]
  ring
theorem collision_error_le_of_split_counts
    (L s : ℕ)
    (hdegree : ∀ v : G.Vertex, G.degree v ≤ 3)
    (hgirth : ShortWalks.GirthGreater G.toSimpleGraph s)
    (hraw : ∀ ell ∈ Finset.Icc 1 L, s ≤ ell →
      (Fintype.card (NonsimpleCyclicRuns G ell) : ℝ) ≤
        (3 / 2 : ℝ) * (ell : ℝ) * (2 : ℝ) ^ (ell - s) *
          (∑ a ∈ Finset.Icc 1 (ell - 1), V G a)) :
    normalizedCollisionMass (bad G) L ≤
      (9 / 4 : ℝ) * (L : ℝ) ^ 2 * (1 / 2 : ℝ) ^ s *
        nonbacktrackingTraceMass (G := G) L := by
  have hS : 0 ≤ nonbacktrackingTraceMass (G := G) L := by
    unfold nonbacktrackingTraceMass
    apply Finset.sum_nonneg
    intro ell hell
    positivity
  have hVnonneg : ∀ a ∈ Finset.Icc 1 L, 0 ≤ V G a := by
    intro a ha
    rw [V_eq_ordinaryClosedRunMass (G := G) a]
    unfold ordinaryClosedRunMass
    positivity
  have hVsum :
      (∑ a ∈ Finset.Icc 1 L, V G a) ≤
        (3 : ℝ) * L * nonbacktrackingTraceMass (G := G) L := by
    calc
      (∑ a ∈ Finset.Icc 1 L, V G a) =
          ∑ a ∈ Finset.Icc 1 L, ordinaryClosedRunMass (G := G) a := by
        apply Finset.sum_congr rfl
        intro a ha
        exact V_eq_ordinaryClosedRunMass (G := G) a
      _ ≤ (3 : ℝ) * L * nonbacktrackingTraceMass (G := G) L :=
        ordinaryClosedRunMass_prefix_le_three_L_nonbacktrackingTraceMass
          (G := G) hdegree L
  have hslice : ∀ ell ∈ Finset.Icc 1 L,
      bad G ell ≤ (3 / 2 : ℝ) * (ell : ℝ) * (1 / 2 : ℝ) ^ s *
        prefixMass (V G) ell := by
    intro ell hell
    by_cases hsle : s ≤ ell
    · have hraw' := hraw ell hell hsle
      exact bad_le_of_split_count G ell s (by omega) hraw'
    · have hellpos : 0 < ell := (Finset.mem_Icc.mp hell).1
      have hcard : Fintype.card (NonsimpleCyclicRuns G ell) = 0 := by
        apply Fintype.card_eq_zero_iff.mpr
        refine ⟨?_⟩
        rintro ⟨p, hbad⟩
        have hlen := cyclicRunWalk_length G ell hellpos p
        have hnotnil : ¬ (cyclicRunWalk G ell p).Nil :=
          (SimpleGraph.Walk.not_nil_iff_lt_length).2 (by omega)
        have hlong := reduced_closed_nonempty_length_gt s hgirth
          (cyclicRunWalk G ell p) (cyclicRunWalk_reduced G ell p) hnotnil
        omega
      have hprefix : 0 ≤ prefixMass (V G) ell := by
        unfold prefixMass
        apply Finset.sum_nonneg
        intro a ha
        rw [V_eq_ordinaryClosedRunMass (G := G) a]
        unfold ordinaryClosedRunMass
        positivity
      rw [bad, hcard]
      simp only [Nat.cast_zero, zero_mul]
      exact mul_nonneg (by positivity) hprefix
  exact collision_error_sum_le (V G) (bad G) L s
    (nonbacktrackingTraceMass (G := G) L) hS hVnonneg hVsum hslice
end Erdos1016.Proof.CollisionTraceMass
end
end
section
noncomputable section
namespace Erdos1016.Proof.CollisionCharging
open Erdos1016.Nonbacktracking
open Erdos1016.Proof.CyclicRunCollisionSlice
open Erdos1016.Proof.CollisionSplitCodes
open Erdos1016.Proof.CyclicRunSplitCodeArithmetic
open Erdos1016.Proof.CollisionTailReconstruction
open Erdos1016.Proof.PositionedCollisionInjection
open Erdos1016.Proof.CollisionTraceMass
open Erdos1016.Proof.HighGirthCollisionArithmetic
variable (G : PhysicalGraph)
noncomputable def chosenPositionedCollisionCode (ell s D : ℕ)
    (hell : 0 < ell) (hg : ShortWalks.GirthGreater G.toSimpleGraph D)
    (hshort : 2 * s ≤ D) (hs : 0 < s)
    (p : NonsimpleCyclicRuns G ell) :
    Σ a : SplitLength ell s, PositionedSplitCodeFiber G ell s a := by
  let c := chosenCyclicCollisionCode G ell s D hell hg hshort hs p
  have hpos : 1 ≤ c.2.1.val := by
    rcases chosenCyclicCollisionCode_spec G ell s D hell hg hshort hs p with
      ⟨v, hroot, hoff, hlength, htail, hword⟩
    exact hlength
  exact toPositionedSplitCode G ell s c hpos
theorem chosenPositionedCollisionCode_injective (ell s D : ℕ)
    (hell : 0 < ell) (hg : ShortWalks.GirthGreater G.toSimpleGraph D)
    (hshort : 2 * s ≤ D) (hs : 0 < s) :
    Function.Injective (chosenPositionedCollisionCode G ell s D hell hg hshort hs) := by
  intro p q h
  let cp := chosenCyclicCollisionCode G ell s D hell hg hshort hs p
  let cq := chosenCyclicCollisionCode G ell s D hell hg hshort hs q
  have hppos : 1 ≤ cp.2.1.val := by
    rcases chosenCyclicCollisionCode_spec G ell s D hell hg hshort hs p with
      ⟨v, hroot, hoff, hlength, htail, hword⟩
    exact hlength
  have hqpos : 1 ≤ cq.2.1.val := by
    rcases chosenCyclicCollisionCode_spec G ell s D hell hg hshort hs q with
      ⟨v, hroot, hoff, hlength, htail, hword⟩
    exact hlength
  have hsub : positionedSplitCodeMap G ell s ⟨cp, hppos⟩ =
      positionedSplitCodeMap G ell s ⟨cq, hqpos⟩ := by
    simpa [chosenPositionedCollisionCode, positionedSplitCodeMap, cp, cq] using h
  have hcSubtype : (⟨cp, hppos⟩ : {c : CyclicCollisionCode G ell s // 1 ≤ c.2.1.val}) =
      ⟨cq, hqpos⟩ := toPositionedSplitCode_injective G ell s hsub
  have hc : cp = cq := congrArg Subtype.val hcSubtype
  have hpq := chosenCyclicCollisionCode_injective G ell s D hell hg hshort hs hc
  exact hpq
theorem nonsimpleCyclicRuns_card_le_split_bound_of_max_degree (ell s D : ℕ)
    (hell : 0 < ell)
    (hmax : ∀ v : G.Vertex, G.degree v ≤ 3)
    (hg : ShortWalks.GirthGreater G.toSimpleGraph D)
    (hshort : 2 * s ≤ D) (hs : 0 < s) :
    (Fintype.card (NonsimpleCyclicRuns G ell) : ℝ) ≤
      (3 / 2 : ℝ) * (ell : ℝ) * (2 : ℝ) ^ (ell - s) *
        (∑ a ∈ Finset.Icc 1 (ell - 1), V G a) := by
  exact bad_runs_card_le_of_positioned_split_code_of_max_degree G ell s hmax
    (chosenPositionedCollisionCode G ell s D hell hg hshort hs)
    (chosenPositionedCollisionCode_injective G ell s D hell hg hshort hs)
theorem normalizedCollisionMass_le_trace_of_max_degree (L s D : ℕ)
    (hmax : ∀ v : G.Vertex, G.degree v ≤ 3)
    (hg : ShortWalks.GirthGreater G.toSimpleGraph D)
    (hshort : 2 * s ≤ D) (hs : 0 < s) :
    normalizedCollisionMass (bad G) L ≤
      (9 / 4 : ℝ) * (L : ℝ) ^ 2 * (1 / 2 : ℝ) ^ s *
        nonbacktrackingTraceMass (G := G) L := by
  have hgS : ShortWalks.GirthGreater G.toSimpleGraph s := by
    intro v p hp
    have hD := hg v p hp
    omega
  apply collision_error_le_of_split_counts G L s hmax hgS
  intro ell hell hsle
  exact nonsimpleCyclicRuns_card_le_split_bound_of_max_degree G ell s D
    (by omega) hmax hg hshort hs
end Erdos1016.Proof.CollisionCharging
end
end
section
noncomputable section
namespace Erdos1016.Proof.RootedCyclicRunInjection
open Erdos1016.Nonbacktracking
open Erdos1016.Proof.CyclicRunCollisionSlice
variable {G : PhysicalGraph}
abbrev ClosedDartRun (ell : ℕ) := Σ d : Dart G, Run G ell d d
noncomputable def run_peel_last : (k : ℕ) → {d f : Dart G} →
    Run G (k + 1) d f → Σ e : Dart G, Σ _pre : Run G k d e, Flag (Next G e f)
  | 0, d, f, r => by
      rcases r with ⟨u, hu, r0⟩
      have huf : u = f := r0.2
      subst f
      exact ⟨d, ⟨⟨(), rfl⟩, hu⟩⟩
  | k + 1, d, f, r => by
      rcases r with ⟨u, hu, rest⟩
      obtain ⟨e, pre, last⟩ := run_peel_last k rest
      exact ⟨e, ⟨⟨u, hu, pre⟩, last⟩⟩
theorem run_peel_last_reconstruct : ∀ (k : ℕ) {d f : Dart G}
    (r : Run G (k + 1) d f),
    run_append_step k (run_peel_last (G := G) k r).2.1
      ((run_peel_last (G := G) k r).2.2).2 = r := by
  intro k
  induction k with
  | zero =>
      intro d f r
      rcases r with ⟨u, hu, r0⟩
      have huf : u = f := r0.2
      subst f
      simp only [run_peel_last, run_append_step]
      congr 2
  | succ k ih =>
      intro d f r
      rcases r with ⟨u, hu, rest⟩
      simp only [run_peel_last]
      have hs : run_append_step (k + 1)
          ⟨u, hu, (run_peel_last (G := G) k rest).2.1⟩
          ((run_peel_last (G := G) k rest).2.2).2 =
        ⟨u, hu, run_append_step k (run_peel_last (G := G) k rest).2.1
          ((run_peel_last (G := G) k rest).2.2).2⟩ := rfl
      rw [hs, ih rest]
noncomputable def closedDartRunToCyclic (ell : ℕ) (hell : 0 < ell) :
    ClosedDartRun (G := G) ell → CyclicRuns G ell := by
  intro x
  rcases x with ⟨d, r⟩
  have hidx : (ell - 1) + 1 = ell := Nat.sub_add_cancel (by omega)
  obtain ⟨e, pre, hlast⟩ := run_peel_last (ell - 1) (hidx ▸ r)
  have hclose : tail G d = head G e := hlast.2.1.symm
  let closed : ClosedEndpointRuns (G := G) (ell - 1) :=
    ⟨⟨d, e, pre⟩, hclose⟩
  exact ⟨closed, hlast.2⟩
noncomputable def cyclicToClosedDartRun (ell : ℕ) (hell : 0 < ell) :
    CyclicRuns G ell → ClosedDartRun (G := G) ell := by
  intro p
  let core := p.1.1
  let d := core.1
  let e := core.2.1
  let pre := core.2.2
  have hidx : (ell - 1) + 1 = ell := Nat.sub_add_cancel (by omega)
  exact ⟨d, hidx ▸ run_append_step (ell - 1) pre p.2⟩
theorem cyclicToClosedDartRun_leftInverse (ell : ℕ) (hell : 0 < ell) :
    Function.LeftInverse (cyclicToClosedDartRun (G := G) ell hell)
      (closedDartRunToCyclic (G := G) ell hell) := by
  intro x
  rcases x with ⟨d, r⟩
  dsimp [cyclicToClosedDartRun, closedDartRunToCyclic]
  have hidx : (ell - 1) + 1 = ell := Nat.sub_add_cancel (by omega)
  have hrebuild := run_peel_last_reconstruct (G := G) (ell - 1) (hidx ▸ r)
  rw [hrebuild]
  have hcancel {n m : ℕ} (h : n = m) (F : ℕ → Type _)
      (z : F m) : h ▸ (h.symm ▸ z) = z := by
    cases h
    rfl
  apply congrArg (fun z : Run G ell d d => (⟨d, z⟩ : ClosedDartRun (G := G) ell))
  exact hcancel hidx (fun n => Run G n d d) r
theorem closedDartRunToCyclic_injective (ell : ℕ) (hell : 0 < ell) :
    Function.Injective (closedDartRunToCyclic (G := G) ell hell) :=
  (cyclicToClosedDartRun_leftInverse (G := G) ell hell).injective
end Erdos1016.Proof.RootedCyclicRunInjection
end
end
section
noncomputable section
namespace Erdos1016.Proof.SimpleRunMass
open Erdos1016.Nonbacktracking
open Erdos1016.Proof.CyclicRunCollisionSlice
open Erdos1016.Proof.RootedCyclicRunInjection
open Erdos1016.Proof.HighGirthCollisionArithmetic
open Erdos1016.Proof.CollisionCharging
variable (G : PhysicalGraph)
def simpleCyclicRuns (ell : ℕ) :=
  {p : CyclicRuns G ell // (cyclicRunWalk G ell p).IsCycle}
noncomputable instance simpleCyclicRunsFintype (ell : ℕ) : Fintype (simpleCyclicRuns G ell) := by
  classical
  exact Fintype.subtype (Finset.univ.filter fun p : CyclicRuns G ell =>
    (cyclicRunWalk G ell p).IsCycle) (by intro p; simp [simpleCyclicRuns])
theorem cyclicRuns_card_eq_simple_add_bad (ell : ℕ) :
    Fintype.card (CyclicRuns G ell) =
      Fintype.card (simpleCyclicRuns G ell) + Fintype.card (NonsimpleCyclicRuns G ell) := by
  classical
  letI : Fintype (simpleCyclicRuns G ell) := simpleCyclicRunsFintype G ell
  have hc := Fintype.card_subtype_compl
    (α := CyclicRuns G ell) (p := fun p => (cyclicRunWalk G ell p).IsCycle)
  have hle : Fintype.card (simpleCyclicRuns G ell) ≤ Fintype.card (CyclicRuns G ell) :=
    Fintype.card_subtype_le _
  have hbad : Fintype.card (NonsimpleCyclicRuns G ell) =
      Fintype.card (CyclicRuns G ell) - Fintype.card (simpleCyclicRuns G ell) := by
    have h1 : Fintype.card (NonsimpleCyclicRuns G ell) =
        Fintype.card { p : CyclicRuns G ell // ¬(cyclicRunWalk G ell p).IsCycle } := by
      exact Fintype.card_congr (Equiv.refl _)
    have h2 : Fintype.card (simpleCyclicRuns G ell) =
        Fintype.card { p : CyclicRuns G ell // (cyclicRunWalk G ell p).IsCycle } := by
      exact Fintype.card_congr (Equiv.refl _)
    rw [h1, h2]
    exact hc
  omega
theorem closedRunCount_le_cyclicRuns_card (ell : ℕ) (hell : 0 < ell) :
    closedRunCount G ell ≤ Fintype.card (CyclicRuns G ell) := by
  classical
  letI : Fintype (ClosedDartRun (G := G) ell) := inferInstance
  have hcard : Fintype.card (ClosedDartRun (G := G) ell) = closedRunCount G ell := by
    simp [ClosedDartRun, closedRunCount, Fintype.card_sigma]
  rw [← hcard]
  exact Fintype.card_le_of_injective (closedDartRunToCyclic (G := G) ell hell)
    (closedDartRunToCyclic_injective (G := G) ell hell)
theorem traceMass_le_simplePlusBad (L : ℕ) :
    nonbacktrackingTraceMass (G := G) L ≤
      (∑ ell ∈ Finset.Icc 1 L,
        (Fintype.card (simpleCyclicRuns G ell) : ℝ) /
          ((2 * (ell : ℝ)) * (2 : ℝ) ^ ell)) +
      (∑ ell ∈ Finset.Icc 1 L,
        (Fintype.card (NonsimpleCyclicRuns G ell) : ℝ) /
          ((2 * (ell : ℝ)) * (2 : ℝ) ^ ell)) := by
  unfold nonbacktrackingTraceMass
  calc
    _ ≤ ∑ ell ∈ Finset.Icc 1 L,
        ((Fintype.card (simpleCyclicRuns G ell) : ℝ) +
          (Fintype.card (NonsimpleCyclicRuns G ell) : ℝ)) /
          ((2 * (ell : ℝ)) * (2 : ℝ) ^ ell) := by
      apply Finset.sum_le_sum
      intro ell hell
      have hpos : 0 < ell := (Finset.mem_Icc.mp hell).1
      have hcardN := closedRunCount_le_cyclicRuns_card (G := G) ell hpos
      have hsplit := cyclicRuns_card_eq_simple_add_bad (G := G) ell
      have hcard : closedRunCount G ell ≤
          Fintype.card (simpleCyclicRuns G ell) + Fintype.card (NonsimpleCyclicRuns G ell) :=
        hcardN.trans_eq hsplit
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by
      simp_rw [add_div]
      rw [Finset.sum_add_distrib]
theorem nonsimpleTraceTerm_eq_collisionMass (L : ℕ) :
    (∑ ell ∈ Finset.Icc 1 L,
      (Fintype.card (NonsimpleCyclicRuns G ell) : ℝ) /
        ((2 * (ell : ℝ)) * (2 : ℝ) ^ ell)) =
      normalizedCollisionMass (bad G) L := by
  unfold normalizedCollisionMass
  apply Finset.sum_congr rfl
  intro ell hell
  rw [bad]
  have hp : (1 / 2 : ℝ) ^ ell = ((2 : ℝ) ^ ell)⁻¹ := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow]
  rw [hp]
  rw [div_eq_mul_inv, div_eq_mul_inv]
  ring
theorem simpleCyclicRunMass_ge_one_sub_collisionError_of_max_degree (L s D : ℕ)
    (hmax : ∀ v : G.Vertex, G.degree v ≤ 3)
    (hg : ShortWalks.GirthGreater G.toSimpleGraph D)
    (hshort : 2 * s ≤ D) (hs : 0 < s) :
    (1 - (9 / 4 : ℝ) * (L : ℝ) ^ 2 * (1 / 2 : ℝ) ^ s) *
        nonbacktrackingTraceMass (G := G) L ≤
      ∑ ell ∈ Finset.Icc 1 L,
        (Fintype.card (simpleCyclicRuns G ell) : ℝ) /
          ((2 * (ell : ℝ)) * (2 : ℝ) ^ ell) := by
  have hsplit := traceMass_le_simplePlusBad (G := G) L
  rw [nonsimpleTraceTerm_eq_collisionMass (G := G) L] at hsplit
  have hcollision := normalizedCollisionMass_le_trace_of_max_degree (G := G) L s D
    hmax hg hshort hs
  linarith
end Erdos1016.Proof.SimpleRunMass
end
end
section
namespace Erdos1016.Proof.CyclePathUniqueness
open SimpleGraph
private theorem path_tail_snd_eq {V : Type*} [Finite V] [DecidableEq V]
    (H : SimpleGraph V) (hcycles : H.IsCycles)
    {u b v : V} (p q : H.Walk b v)
    (hp : p.IsPath) (hq : q.IsPath) (hadj : H.Adj u b)
    (hup : u ∉ p.support) (huq : u ∉ q.support) : p.snd = q.snd := by
  by_cases hbv : b = v
  · subst v
    have hpNil : p = Walk.nil := Walk.isPath_iff_eq_nil.mp hp
    have hqNil : q = Walk.nil := Walk.isPath_iff_eq_nil.mp hq
    subst p
    subst q
    rfl
  · cases p with
    | nil => exact (hbv rfl).elim
    | @cons _ x v hbx p' =>
      cases q with
      | nil => exact (hbv rfl).elim
      | @cons _ y v hby q' =>
        have hu_ne_x : u ≠ x := by
          intro hx
          subst x
          exact hup (by simp [Walk.support_cons, p'.start_mem_support])
        have hu_ne_y : u ≠ y := by
          intro hy
          subst y
          exact huq (by simp [Walk.support_cons, q'.start_mem_support])
        obtain ⟨z, hz, huniq⟩ := hcycles.existsUnique_ne_adj hadj.symm
        have hx : x = z := huniq x ⟨hu_ne_x, hbx⟩
        have hy : y = z := huniq y ⟨hu_ne_y, hby⟩
        simpa [hx, hy]
theorem path_eq_of_first_edge {V : Type*} [Finite V] [DecidableEq V]
    (H : SimpleGraph V) (hcycles : H.IsCycles)
    {u v : V} (p q : H.Walk u v) (hp : p.IsPath) (hq : q.IsPath)
    (huv : u ≠ v) (hsnd : p.snd = q.snd) : p = q := by
  cases p with
  | nil => exact (huv rfl).elim
  | @cons _ b v hab pTail =>
    cases q with
    | nil => exact (huv rfl).elim
    | @cons _ b' v hab' qTail =>
      have hhead : b = b' := by simpa using hsnd
      subst b'
      have hpt : pTail.IsPath := (Walk.cons_isPath_iff hab pTail).mp hp |>.1
      have hqt : qTail.IsPath := (Walk.cons_isPath_iff hab' qTail).mp hq |>.1
      by_cases hbv : b = v
      · subst v
        have hpNil : pTail = Walk.nil := Walk.isPath_iff_eq_nil.mp hpt
        have hqNil : qTail = Walk.nil := Walk.isPath_iff_eq_nil.mp hqt
        subst pTail
        subst qTail
        rfl
      · have hnotp := (Walk.cons_isPath_iff hab pTail).mp hp |>.2
        have hnotq := (Walk.cons_isPath_iff hab' qTail).mp hq |>.2
        have hsndTail := path_tail_snd_eq H hcycles pTail qTail hpt hqt
          hab hnotp hnotq
        have htail : pTail = qTail :=
          path_eq_of_first_edge H hcycles pTail qTail hpt hqt hbv hsndTail
        rw [htail]
end Erdos1016.Proof.CyclePathUniqueness
end
section
namespace Erdos1016.Proof.CycleSupportFibers
noncomputable section
open SimpleGraph
open Erdos1016.Nonbacktracking
open Erdos1016.Proof.CyclePathUniqueness
open Erdos1016.Proof.SimpleRunMass
open Erdos1016.Proof.RootedCyclicRunInjection
open Erdos1016.Proof.CyclicRunCollisionSlice
open Erdos1016.Proof.CyclicRunCollisionGeometry
variable {G : PhysicalGraph}
local instance fiberEqualityDecidable (P : Prop) : Decidable P := Classical.propDecidable P
private theorem walk_mem_edges_subset {u v : G.Vertex}
    (p q : G.toSimpleGraph.Walk u v)
    (h : p.edges.toFinset = q.edges.toFinset) :
    ∀ e, e ∈ q.edges → e ∈ p.edges := by
  intro e he
  apply List.mem_toFinset.mp
  rw [h]
  exact List.mem_toFinset.mpr he
private theorem transfer_mapLe_id {V : Type*} {G H : SimpleGraph V}
    (hHG : H ≤ G) {u v : V} (p : G.Walk u v)
    (hedges : ∀ e, e ∈ p.edges → e ∈ H.edgeSet) :
    (p.transfer H hedges).mapLe hHG = p := by
  induction p with
  | nil => rfl
  | cons hadj p ih =>
    simp only [Walk.transfer, Walk.mapLe]
    exact congrArg (Walk.cons hadj) (ih (fun e he => hedges e (by simp [he])))
private theorem transfer_snd {V : Type*} {G H : SimpleGraph V}
    {u v : V} (p : G.Walk u v)
    (hedges : ∀ e, e ∈ p.edges → e ∈ H.edgeSet) :
    (p.transfer H hedges).snd = p.snd := by
  induction p with
  | nil => rfl
  | cons hadj p ih =>
    simp only [Walk.transfer]
    exact (Walk.snd_cons (p.transfer H _) _).trans (Walk.snd_cons p hadj).symm
private theorem first_edge_mem' {V : Type*} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (hpos : 0 < p.length) :
    s(u, p.snd) ∈ p.edges := by
  cases p with
  | nil => simp at hpos
  | cons h q => simp [Walk.edges_cons]
private theorem cycle_eq_of_same_root_first_step {u : G.Vertex}
    (p q : G.toSimpleGraph.Walk u u) (hp : p.IsCycle) (hq : q.IsCycle)
    (hedges : p.edges.toFinset = q.edges.toFinset)
    (hsnd : p.snd = q.snd) : p = q := by
  cases p with
  | nil => exact (hp.not_nil (by simp)).elim
  | @cons _ b _ hab pt =>
    cases q with
    | nil => exact (hq.not_nil (by simp)).elim
    | @cons _ b' _ hab' qt =>
      have hb : b = b' := by simpa using hsnd
      subst b'
      have hptPath : pt.IsPath := (Walk.cons_isCycle_iff pt hab).1 hp |>.1
      have hqtPath : qt.IsPath := (Walk.cons_isCycle_iff qt hab').1 hq |>.1
      have hptLen : 1 < pt.length := by
        have hh := hp.three_le_length
        simp only [Walk.length_cons] at hh
        omega
      have hqtLen : 1 < qt.length := by
        have hh := hq.three_le_length
        simp only [Walk.length_cons] at hh
        omega
      have hptEnd : pt.snd ≠ u := by
        intro he
        have hend := hptPath.getVert_eq_end_iff (by omega : 1 ≤ pt.length)
        have hi : pt.getVert 1 = u := by
          cases pt with
          | nil => simp at hptLen
          | cons hadj t => simpa [Walk.getVert] using he
        have := hend.mp hi
        omega
      have hqtEnd : qt.snd ≠ u := by
        intro he
        have hend := hqtPath.getVert_eq_end_iff (by omega : 1 ≤ qt.length)
        have hi : qt.getVert 1 = u := by
          cases qt with
          | nil => simp at hqtLen
          | cons hadj t => simpa [Walk.getVert] using he
        have := hend.mp hi
        omega
      let H := (Walk.cons hab pt).toSubgraph.spanningCoe
      have hpEdges : ∀ e, e ∈ pt.edges → e ∈ H.edgeSet := by
        intro e he
        change e ∈ (Walk.cons hab pt).toSubgraph.edgeSet
        exact (Walk.cons hab pt).mem_edges_toSubgraph.2 (by simp [Walk.edges_cons, he])
      have hqEdges : ∀ e, e ∈ qt.edges → e ∈ H.edgeSet := by
        intro e he
        apply hpEdges
        have hmem : e ∈ (Walk.cons hab' qt).edges := by simp [Walk.edges_cons, he]
        have hmem' : e ∈ (Walk.cons hab pt).edges :=
          walk_mem_edges_subset (Walk.cons hab pt) (Walk.cons hab' qt) hedges e hmem
        have hne : e ≠ s(u, b) := by
          intro heq
          have hnot := (Walk.cons_isCycle_iff qt hab').1 hq |>.2
          apply hnot
          simpa [heq] using he
        have hmemPt : e ∈ pt.edges := by
          simpa [Walk.edges_cons, hne] using hmem'
        exact hmemPt
      let ptH := pt.transfer H hpEdges
      let qtH := qt.transfer H hqEdges
      have hcycles : H.IsCycles := by
        dsimp [H]
        exact hp.isCycles_spanningCoe_toSubgraph
      have hpPathH : ptH.IsPath := SimpleGraph.Walk.IsPath.transfer hpEdges hptPath
      have hqPathH : qtH.IsPath := SimpleGraph.Walk.IsPath.transfer hqEdges hqtPath
      have hlenPtH : ptH.length = pt.length := by simp [ptH]
      have hlenQtH : qtH.length = qt.length := by simp [qtH]
      have hadj : H.Adj u b := by
        change s(u, b) ∈ (Walk.cons hab pt).toSubgraph.edgeSet
        exact (Walk.cons hab pt).mem_edges_toSubgraph.2 (by simp [Walk.edges_cons])
      have hptPos : 0 < ptH.length := by rw [hlenPtH]; omega
      have hqtPos : 0 < qtH.length := by rw [hlenQtH]; omega
      have hptAdj : H.Adj b ptH.snd :=
        ptH.adj_snd ((Walk.not_nil_iff_lt_length).2 hptPos)
      have hqtAdj : H.Adj b qtH.snd :=
        qtH.adj_snd ((Walk.not_nil_iff_lt_length).2 hqtPos)
      have hptSnd : u ≠ ptH.snd := by
        rw [transfer_snd]
        exact hptEnd.symm
      have hqtSnd : u ≠ qtH.snd := by
        rw [transfer_snd]
        exact hqtEnd.symm
      obtain ⟨z, hz, hzuniq⟩ := hcycles.existsUnique_ne_adj hadj.symm
      have heqSnd : ptH.snd = qtH.snd := by
        exact (hzuniq ptH.snd ⟨hptSnd, hptAdj⟩).trans
          (hzuniq qtH.snd ⟨hqtSnd, hqtAdj⟩).symm
      have htailEq := path_eq_of_first_edge H hcycles ptH qtH
        hpPathH hqPathH (by exact hab.ne.symm) heqSnd
      have htailMap := congrArg (fun w : H.Walk b u => w.mapLe ((Walk.cons hab pt).toSubgraph.spanningCoe_le)) htailEq
      have htail : pt = qt := by
        change ptH.mapLe _ = qtH.mapLe _ at htailMap
        rw [transfer_mapLe_id _ pt hpEdges, transfer_mapLe_id _ qt hqEdges] at htailMap
        exact htailMap
      cases htail
      rfl
theorem cycle_eq_rotate_or_reverse_of_edges_eq {u v : G.Vertex}
    (p : G.toSimpleGraph.Walk u u) (q : G.toSimpleGraph.Walk v v)
    (hp : p.IsCycle) (hq : q.IsCycle)
    (hedges : p.edges.toFinset = q.edges.toFinset) :
    ∃ h : v ∈ p.support, q = p.rotate v h ∨ q = (p.rotate v h).reverse := by
  have hqpos : 0 < q.length := by
    have hh := hq.three_le_length
    omega
  have hqfirst : s(v, q.snd) ∈ q.edges := first_edge_mem' q hqpos
  have hfirstP : s(v, q.snd) ∈ p.edges := by
    apply List.mem_toFinset.mp
    rw [hedges]
    exact List.mem_toFinset.mpr hqfirst
  have hroot : v ∈ p.support := p.fst_mem_support_of_mem_edges hfirstP
  let p' := p.rotate v hroot
  have hp' : p'.IsCycle := hp.rotate hroot
  have hp'pos : 0 < p'.length := by
    have hh := hp'.three_le_length
    omega
  have hrotEdges : p'.edges.toFinset = p.edges.toFinset := by
    ext e
    have hpPerm := (p.rotate_edges v hroot).perm
    simp only [List.mem_toFinset]
    exact hpPerm.mem_iff
  have hedge' : p'.edges.toFinset = q.edges.toFinset := hrotEdges.trans hedges
  have hcycles : p'.toSubgraph.spanningCoe.IsCycles :=
    hp'.isCycles_spanningCoe_toSubgraph
  have hadjP : p'.toSubgraph.spanningCoe.Adj v p'.snd := by
    change s(v, p'.snd) ∈ p'.toSubgraph.edgeSet
    have he : s(v, p'.snd) ∈ p'.edges := first_edge_mem' p' hp'pos
    exact p'.mem_edges_toSubgraph.2 he
  have hadjQ : p'.toSubgraph.spanningCoe.Adj v q.snd := by
    change s(v, q.snd) ∈ p'.toSubgraph.edgeSet
    apply p'.mem_edges_toSubgraph.2
    apply List.mem_toFinset.mp
    rw [hedge']
    exact List.mem_toFinset.mpr hqfirst
  have hrevNe : p'.snd ≠ p'.reverse.snd := by
    rw [Walk.snd_reverse]
    exact hp'.snd_ne_penultimate
  have hadjRev : p'.toSubgraph.spanningCoe.Adj v p'.reverse.snd := by
    change s(v, p'.reverse.snd) ∈ p'.toSubgraph.edgeSet
    apply p'.mem_edges_toSubgraph.2
    have hpPerm : p'.reverse.edges.Perm p'.edges := by simp
    have hrevpos : 0 < p'.reverse.length := by simpa using hp'pos
    have he : s(v, p'.reverse.snd) ∈ p'.reverse.edges := first_edge_mem' p'.reverse hrevpos
    exact hpPerm.mem_iff.mp he
  have hfirstChoice : q.snd = p'.snd ∨ q.snd = p'.reverse.snd := by
    obtain ⟨z, hz, huniq⟩ := hcycles.existsUnique_ne_adj hadjP
    by_cases heq : q.snd = p'.snd
    · exact Or.inl heq
    · have hqz : q.snd = z := huniq q.snd ⟨by
        intro h
        exact heq h.symm, hadjQ⟩
      have hrevz : p'.reverse.snd = z := huniq p'.reverse.snd ⟨hrevNe, hadjRev⟩
      exact Or.inr (hqz.trans hrevz.symm)
  rcases hfirstChoice with hsame | hsame
  · have heq := cycle_eq_of_same_root_first_step p' q hp' hq hedge' hsame.symm
    exact ⟨hroot, Or.inl heq.symm⟩
  · have hedgeRev : p'.reverse.edges.toFinset = q.edges.toFinset := by
      simpa [Walk.edges_reverse] using hedge'
    have hrev : p'.reverse = q :=
      cycle_eq_of_same_root_first_step p'.reverse q hp'.reverse hq hedgeRev hsame.symm
    exact ⟨hroot, Or.inr hrev.symm⟩
private theorem mem_support_tail_of_isCycle {u v : G.Vertex}
    (p : G.toSimpleGraph.Walk u u) (hp : p.IsCycle)
    (hv : v ∈ p.support) : v ∈ p.support.tail := by
  cases p with
  | nil => exact False.elim (hp.not_nil (by simp))
  | cons h t =>
    have hv' : v ∈ u :: t.support := by simpa [Walk.support_cons] using hv
    rcases List.mem_cons.mp hv' with heq | htail
    · subst v
      exact t.end_mem_support
    · exact htail
private theorem physicalPair_exists_local {a : Sym2 G.Vertex}
    (ha : a ∈ G.toSimpleGraph.edgeSet) : ∃ e : G.Edge, physicalPair G e = a := by
  revert ha
  refine Sym2.inductionOn a ?_
  intro u v huv
  rcases huv with ⟨e, _, h | h⟩
  · exact ⟨e, Sym2.eq_iff.2 (Or.inl h)⟩
  · exact ⟨e, Sym2.eq_iff.2 (Or.inr h)⟩
private theorem walkWord_edge_image_local {u v : G.Vertex}
    (p : G.toSimpleGraph.Walk u v) :
    (G.edgeSupport (walkWord G p)).image (physicalPair G) = p.edges.toFinset := by
  ext a
  constructor
  · intro ha
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 ha
    apply List.mem_toFinset.2
    exact (walkWord_nonzero_iff G p e).1 (Finset.mem_filter.1 he).2
  · intro ha
    have hm : a ∈ p.edges := List.mem_toFinset.1 ha
    have hbase : a ∈ G.toSimpleGraph.edgeSet :=
      p.toSubgraph.edgeSet_subset ((p.mem_edges_toSubgraph).2 hm)
    obtain ⟨e, he⟩ := physicalPair_exists_local hbase
    refine Finset.mem_image.2 ⟨e, ?_, he⟩
    apply Finset.mem_filter.2
    refine ⟨Finset.mem_univ _, (walkWord_nonzero_iff G p e).2 ?_⟩
    rwa [he]
private theorem cycleWord_eq_edges_toFinset_eq_any_roots
    {u v : G.Vertex} (p : G.toSimpleGraph.Walk u u)
    (q : G.toSimpleGraph.Walk v v) (hp : p.IsCycle) (hq : q.IsCycle)
    (hword : cycleWordOfWalk G p hp = cycleWordOfWalk G q hq) :
    p.edges.toFinset = q.edges.toFinset := by
  have h := congrArg
    (fun C : G.CycleWord => (G.edgeSupport C.1).image (physicalPair G)) hword
  have hp := walkWord_edge_image_local p
  have hq := walkWord_edge_image_local q
  simpa only [cycleWordOfWalk, hp, hq] using h
noncomputable def simpleRunCycleWord (ell : ℕ)
    (r : simpleCyclicRuns G ell) : G.CycleWord :=
  cycleWordOfWalk G (cyclicRunWalk G ell r.1) r.2
theorem simpleRunCycleWord_length (ell : ℕ) (hell : 0 < ell)
    (r : simpleCyclicRuns G ell) :
    BoundaryDecay.Cycle.length (simpleRunCycleWord ell r) = ell := by
  rw [simpleRunCycleWord, cycleWordOfWalk_length,
    cyclicRunWalk_length G ell hell r.1]
abbrev SimpleRunFiber (ell : ℕ) (C : CycleWordsAtLength G ell) :=
  {r : simpleCyclicRuns G ell // simpleRunCycleWord ell r = C.1}
private theorem exists_root_orientation_for_equalCycleWord (ell : ℕ)
    (C : CycleWordsAtLength G ell) (r : simpleCyclicRuns G ell) :
    simpleRunCycleWord ell r = C.1 →
      ∃ z : RootChoices (chosenRootedSimpleCycle C).1.2 × Bool,
        walkDarts G (cyclicRunWalk G ell r.1) =
          walkDarts G (rootedOrientedWalk
            (chosenRootedSimpleCycle C).1.2 z.1 z.2) := by
  intro hword
  let c := chosenRootedSimpleCycle C
  let p := c.1.2
  let hp := c.2.1
  let q := cyclicRunWalk G ell r.1
  let x := tail G r.1.1.1.1
  have hcycleWord : cycleWordOfWalk G q r.2 =
      cycleWordOfWalk G p hp := by
    change simpleRunCycleWord ell r = _
    rw [hword, chosenRootedSimpleCycle_word]
  have hedge : p.edges.toFinset = q.edges.toFinset :=
    cycleWord_eq_edges_toFinset_eq_any_roots p q hp r.2 hcycleWord.symm
  obtain ⟨hroot, hforward | hreverse⟩ :=
    cycle_eq_rotate_or_reverse_of_edges_eq p q hp r.2 hedge
  · have htail := mem_support_tail_of_isCycle p hp hroot
    refine ⟨⟨⟨x, htail⟩, false⟩, ?_⟩
    simpa [rootedOrientedWalk] using congrArg (walkDarts G) hforward
  · have htail := mem_support_tail_of_isCycle p hp hroot
    refine ⟨⟨⟨x, htail⟩, true⟩, ?_⟩
    simpa [rootedOrientedWalk] using congrArg (walkDarts G) hreverse
noncomputable def simpleRunFiberCode (ell : ℕ) (C : CycleWordsAtLength G ell)
    (r : SimpleRunFiber ell C) : RootChoices ((chosenRootedSimpleCycle C).1.2) × Bool := by
  let z := Classical.choose (exists_root_orientation_for_equalCycleWord ell C r.1 r.2)
  exact z
theorem simpleRunFiberCode_spec (ell : ℕ) (C : CycleWordsAtLength G ell)
    (r : SimpleRunFiber ell C) :
    walkDarts G (cyclicRunWalk G ell r.1.1) = walkDarts G (rootedOrientedWalk
      (chosenRootedSimpleCycle C).1.2 (simpleRunFiberCode ell C r).1
        (simpleRunFiberCode ell C r).2) := by
  let z := Classical.choose (exists_root_orientation_for_equalCycleWord ell C r.1 r.2)
  have hz := Classical.choose_spec
    (exists_root_orientation_for_equalCycleWord ell C r.1 r.2)
  simpa [simpleRunFiberCode, z] using hz
noncomputable instance simpleRunFiberFintype (ell : ℕ) (C : CycleWordsAtLength G ell) :
    Fintype (SimpleRunFiber ell C) := by
  classical
  exact Fintype.subtype
    (Finset.univ.filter fun r : simpleCyclicRuns G ell => simpleRunCycleWord ell r = C.1)
    (by intro r; simp [SimpleRunFiber])
theorem simpleRunFiber_card_le (ell : ℕ) (hell : 0 < ell)
    (C : CycleWordsAtLength G ell) :
    Fintype.card (SimpleRunFiber ell C) ≤ 2 * ell := by
  classical
  letI : Fintype (simpleCyclicRuns G ell) := simpleCyclicRunsFintype G ell
  let p := (chosenRootedSimpleCycle C).1.2
  let hp := (chosenRootedSimpleCycle C).2.1
  let enc : SimpleRunFiber ell C → RootChoices p × Bool := fun r => simpleRunFiberCode ell C r
  have henc r : walkDarts G (cyclicRunWalk G ell r.1.1) =
      walkDarts G (rootedOrientedWalk p (enc r).1 (enc r).2) :=
    simpleRunFiberCode_spec ell C r
  have hinj : Function.Injective enc := by
    intro r s hrs
    have hwalk : walkDarts G (cyclicRunWalk G ell r.1.1) =
        walkDarts G (cyclicRunWalk G ell s.1.1) := by
      calc
        _ = walkDarts G (rootedOrientedWalk p (enc r).1 (enc r).2) := henc r
        _ = walkDarts G (rootedOrientedWalk p (enc s).1 (enc s).2) := by rw [hrs]
        _ = _ := (henc s).symm
    have hrun : r.1.1 = s.1.1 := by
      apply cyclicRuns_eq_of_same_rotated_dart_word G ell 0 hell (Nat.zero_le ell)
      simpa [hwalk]
    apply Subtype.ext
    apply Subtype.ext
    exact hrun
  have hrootCard : Fintype.card (RootChoices p) = ell := by
    rw [card_rootChoices p hp]
    simpa [p] using (chosenRootedSimpleCycle C).2.2
  calc
    Fintype.card (SimpleRunFiber ell C) ≤ Fintype.card (RootChoices p × Bool) :=
      Fintype.card_le_of_injective enc hinj
    _ = 2 * ell := by simp [hrootCard, Fintype.card_bool]; omega
end
end Erdos1016.Proof.CycleSupportFibers
end
set_option maxHeartbeats 1000000 in
section
noncomputable section
namespace Erdos1016.Proof.SimpleRunWeight
open Erdos1016.BoundaryDecay
open Erdos1016.Nonbacktracking
open Erdos1016.Proof.SimpleRunMass
open Erdos1016.Proof.CycleSupportFibers
open scoped BigOperators
variable (G : PhysicalGraph)
def cycleWordMassAtLength (ell : ℕ) : ℝ :=
  (Fintype.card (CycleWordsAtLength G ell) : ℝ) * (1 / 2 : ℝ) ^ ell
theorem simpleCyclicRuns_card_le_cycleWords (ell : ℕ) (hell : 0 < ell) :
    Fintype.card (simpleCyclicRuns G ell) ≤
      2 * ell * Fintype.card (CycleWordsAtLength G ell) := by
  classical
  let f : simpleCyclicRuns G ell → CycleWordsAtLength G ell := fun r =>
    ⟨simpleRunCycleWord ell r,
      simpleRunCycleWord_length ell hell r⟩
  have hfiberSum :
      (∑ C : CycleWordsAtLength G ell,
        (Finset.univ.filter fun r : simpleCyclicRuns G ell => f r = C).card) =
        Fintype.card (simpleCyclicRuns G ell) := by
    simpa [f] using
      (Finset.sum_card_fiberwise_eq_card_filter
        (s := (Finset.univ : Finset (simpleCyclicRuns G ell)))
        (t := (Finset.univ : Finset (CycleWordsAtLength G ell))) (g := f))
  have hbound (C : CycleWordsAtLength G ell) :
      (Finset.univ.filter fun r : simpleCyclicRuns G ell => f r = C).card ≤
        2 * ell := by
    let fiber : Finset (simpleCyclicRuns G ell) :=
      Finset.univ.filter fun r => simpleRunCycleWord ell r = C.1
    have hfiber :
        (Finset.univ.filter fun r : simpleCyclicRuns G ell => f r = C) = fiber := by
      ext r
      simp [fiber, f, Subtype.ext_iff]
    rw [hfiber]
    letI : Fintype (simpleCyclicRuns G ell) := simpleCyclicRunsFintype G ell
    letI : Fintype {r : simpleCyclicRuns G ell // r ∈ fiber} := Fintype.subtype fiber (by
      intro r
      simp [fiber])
    let efiber : SimpleRunFiber ell C ≃
        {r : simpleCyclicRuns G ell // r ∈ fiber} :=
      Equiv.subtypeEquivRight (fun r => by simp [SimpleRunFiber, fiber])
    have hcard : Fintype.card (SimpleRunFiber ell C) = fiber.card := by
      calc
        Fintype.card (SimpleRunFiber ell C) =
            Fintype.card {r : simpleCyclicRuns G ell // r ∈ fiber} :=
          Fintype.card_congr efiber
        _ = fiber.card := by simp
    rw [← hcard]
    exact simpleRunFiber_card_le ell hell C
  calc
    Fintype.card (simpleCyclicRuns G ell) =
        ∑ C : CycleWordsAtLength G ell,
          (Finset.univ.filter fun r : simpleCyclicRuns G ell => f r = C).card :=
      hfiberSum.symm
    _ ≤ ∑ _C : CycleWordsAtLength G ell, 2 * ell :=
      Finset.sum_le_sum fun C _ => hbound C
    _ = 2 * ell * Fintype.card (CycleWordsAtLength G ell) := by
      simp [mul_comm]
theorem simpleCyclicRunMassAtLength_le_cycleWordMassAtLength
    (ell : ℕ) (hell : 0 < ell) :
    (Fintype.card (simpleCyclicRuns G ell) : ℝ) /
        ((2 * (ell : ℝ)) * (2 : ℝ) ^ ell) ≤
      cycleWordMassAtLength G ell := by
  have hcard := simpleCyclicRuns_card_le_cycleWords G ell hell
  have hcardR : (Fintype.card (simpleCyclicRuns G ell) : ℝ) ≤
      2 * (ell : ℝ) * (Fintype.card (CycleWordsAtLength G ell) : ℝ) := by
    exact_mod_cast hcard
  have hden : (0 : ℝ) < (2 * (ell : ℝ)) * (2 : ℝ) ^ ell := by positivity
  apply (div_le_iff₀ hden).2
  unfold cycleWordMassAtLength
  calc
    (Fintype.card (simpleCyclicRuns G ell) : ℝ) ≤
        2 * (ell : ℝ) * (Fintype.card (CycleWordsAtLength G ell) : ℝ) := hcardR
    _ = ((Fintype.card (CycleWordsAtLength G ell) : ℝ) *
        (1 / 2 : ℝ) ^ ell) * ((2 * (ell : ℝ)) * (2 : ℝ) ^ ell) := by
          have hinv : (1 / 2 : ℝ) ^ ell * (2 : ℝ) ^ ell = 1 := by
            rw [← mul_pow]
            norm_num
          calc
            _ = (Fintype.card (CycleWordsAtLength G ell) : ℝ) *
                ((2 * (ell : ℝ)) * 1) := by ring
            _ = (Fintype.card (CycleWordsAtLength G ell) : ℝ) *
                ((2 * (ell : ℝ)) * ((1 / 2 : ℝ) ^ ell * (2 : ℝ) ^ ell)) := by
                  rw [hinv]
            _ = ((Fintype.card (CycleWordsAtLength G ell) : ℝ) *
                (1 / 2 : ℝ) ^ ell) * ((2 * (ell : ℝ)) * (2 : ℝ) ^ ell) := by ring
theorem simpleCyclicRunMass_le_lengthIndexedCycleWordMass
    (L : ℕ) :
    (∑ ell ∈ Finset.Icc 1 L,
      (Fintype.card (simpleCyclicRuns G ell) : ℝ) /
        ((2 * (ell : ℝ)) * (2 : ℝ) ^ ell)) ≤
      ∑ ell ∈ Finset.Icc 1 L, cycleWordMassAtLength G ell := by
  apply Finset.sum_le_sum
  intro ell hell
  exact simpleCyclicRunMassAtLength_le_cycleWordMassAtLength G ell
    (Finset.mem_Icc.mp hell).1
end Erdos1016.Proof.SimpleRunWeight
end
end
section
noncomputable section
namespace Erdos1016.Strong
namespace Walk
open Nonbacktracking Matrix
abbrev Mat (G : PhysicalGraph) := Matrix (Dart G) (Dart G) ℝ
abbrev M (G : PhysicalGraph) : Mat G := matrix G
def R (G : PhysicalGraph) : Mat G := Matrix.of fun i j => if reverse G i = j then 1 else 0
def T (G : PhysicalGraph) : Matrix (Dart G) G.Vertex ℝ :=
  Matrix.of fun i v => if tail G i = v then 1 else 0
def Y (G : PhysicalGraph) : Mat G := R G * M G
def B (G : PhysicalGraph) (k : ℕ) : Mat G := (M G)^k * R G
def U (G : PhysicalGraph) (k : ℕ) := B G k * (1 + Y G) * B G k
def V (G : PhysicalGraph) (k : ℕ) := B G k * Y G * B G k
def N (G : PhysicalGraph) (k : ℕ) : ℝ := ∑ i, ∑ j, B G k i j
def P (G : PhysicalGraph) (k : ℕ) := trace (U G k) - N G k
def Q (G : PhysicalGraph) (k : ℕ) := trace (V G k)
def C (G : PhysicalGraph) (k : ℕ) := (closedRunCount G (2*(k+1)) : ℝ)
variable (G : PhysicalGraph)
theorem R_mul (A : Mat G) (i j : Dart G) : (R G * A) i j = A (reverse G i) j := by
  simp [R, Matrix.mul_apply]
theorem mul_R (A : Mat G) (i j : Dart G) : (A * R G) i j = A i (reverse G j) := by
  have h (d : Dart G) : reverse G d = j ↔ d = reverse G j := by
    constructor
    · intro he; rw [← he, reverse_reverse]
    · intro he; rw [he, reverse_reverse]
  simp [R, Matrix.mul_apply, h]
theorem Y_apply (i j : Dart G) :
    Y G i j = if tail G i = tail G j ∧ i ≠ j then 1 else 0 := by
  rw [Y, R_mul]
  simp [M, matrix, Next, ne_comm]
theorem TT : T G * (T G)ᵀ = 1 + Y G := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [T, Matrix.mul_apply, Y_apply]
  simp [T, Matrix.mul_apply, Matrix.one_apply, Y_apply, h, eq_comm]
theorem RR : R G * R G = 1 := by
  ext i j
  rw [R_mul]
  simp [R, Matrix.one_apply]
theorem Mt : (M G)ᵀ = R G * M G * R G := by
  ext i j
  rw [mul_R, R_mul, Matrix.transpose_apply]
  by_cases h : Next G j i
  · simp [M, matrix, h, (next_reverse G j i).mp h]
  · simp [M, matrix, h, mt (next_reverse G j i).mpr h]
theorem B_zero : B G 0 = R G := by simp [B]
theorem B_succ (k : ℕ) : B G (k+1) = M G * B G k := by
  simp only [B, pow_succ', Matrix.mul_assoc]
theorem Bt (k : ℕ) : (B G k)ᵀ = B G k := by
  induction k with
  | zero =>
    rw [B_zero]
    ext i j
    have h : reverse G j = i ↔ reverse G i = j := by
      constructor <;> intro he <;> rw [← he] <;> simp
    simp [R, h]
  | succ k ih =>
    rw [B_succ, Matrix.transpose_mul, ih, Mt]
    unfold B
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc ((M G)^k) (R G) (R G),
      RR, Matrix.mul_one, ← pow_succ, pow_succ', Matrix.mul_assoc]
theorem B_nonneg (k : ℕ) (i j : Dart G) : 0 ≤ B G k i j := by
  rw [B, mul_R, ← card_run_cast]
  positivity
theorem B_sq (k : ℕ) (i j : Dart G) : B G k i j ≤ (B G k i j)^2 := by
  rw [B, mul_R, ← card_run_cast]
  exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) _
end Walk
namespace Walk
open Nonbacktracking Matrix
variable (G : PhysicalGraph)
private lemma sum_Y (i : Dart G) : (∑ d, Y G d i) = ∑ d, M G d i := by
  simp_rw [Y, R_mul]
  exact (reverseEquiv G).sum_comp (fun d => M G d i)
theorem col_sum (i : Dart G) :
    (∑ d, M G d i) = (G.degree (tail G i) : ℝ) - 1 := by
  rw [← sum_Y, ← outgoing_one, outgoing]
  have he (d : Dart G) : Y G d i =
      (if tail G d = tail G i then 1 else 0) - (if d = i then 1 else 0) := by
    by_cases h : d = i <;> simp [Y_apply, h]
  simp_rw [he]
  simp [Finset.sum_sub_distrib]
theorem columns (hmax : ∀ v, G.degree v ≤ 3) (i j : Dart G) :
    (0 ≤ ∑ d, M G d i) ∧ (∑ d, M G d i) ≤ 2 ∧
    ((M G)ᵀ * M G) i j ≤ Y G i j + (if i = j then ∑ d, M G d i else 0) := by
  have hb : (∑ d, M G d i) ≤ 2 := by
    rw [col_sum]
    have h : (G.degree (tail G i) : ℝ) ≤ 3 := by exact_mod_cast hmax _
    linarith
  refine ⟨Finset.sum_nonneg fun _ _ => by unfold M matrix; split <;> norm_num, hb, ?_⟩
  rw [show (M G)ᵀ * M G = Y G * Y G by rw [Mt, Y, Matrix.mul_assoc (R G * M G)],
    Matrix.mul_apply]
  by_cases ht : tail G i = tail G j
  · have he (d : Dart G) : Y G i d * Y G d j = Y G d i - (if d = j then Y G j i else 0) := by
      rw [show Y G i d = Y G d i by simp [Y_apply, eq_comm, ne_comm]]
      by_cases h : d = j
      · subst d; simp [Y_apply]
      rw [if_neg h, sub_zero]
      by_cases hd : tail G d = tail G i
      · rw [Y_apply G d j, if_pos ⟨hd.trans ht, h⟩, mul_one]
      · rw [Y_apply G d i, if_neg (fun hh => hd hh.1), zero_mul]
    simp_rw [he]
    rw [Finset.sum_sub_distrib, sum_Y, show (∑ d, if d = j then Y G j i else 0) = Y G j i by simp]
    by_cases hij : i = j
    · subst j; simp [Y_apply]
    rw [if_neg hij, Y_apply G i j, Y_apply G j i, if_pos ⟨ht.symm, Ne.symm hij⟩,
      if_pos ⟨ht, hij⟩]
    linarith
  · have hij : i ≠ j := fun h => ht (congrArg (tail G) h)
    rw [if_neg hij, Y_apply G i j, if_neg (fun h => ht h.1), add_zero]
    exact le_of_eq (Finset.sum_eq_zero fun d _ => by
      by_cases hd : tail G i = tail G d
      · rw [Y_apply G d j, if_neg (fun h => ht (hd.trans h.1)), mul_zero]
      · rw [Y_apply G i d, if_neg (fun h => hd h.1), zero_mul])
theorem total_succ (k : ℕ) :
    N G (k+1) = ∑ i, (∑ d, M G d i) * (∑ j, B G k i j) := by
  rw [N, B_succ]
  simp_rw [Matrix.mul_apply]
  conv_lhs => enter [2, d]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
end Walk
namespace Walk
open Nonbacktracking Matrix
variable (G : PhysicalGraph)
private lemma sum_tail (f : G.Vertex → ℝ) :
    (∑ i, f (tail G i)) = ∑ v, (G.degree v : ℝ) * f v := by
  simp_rw [← outgoing_tail, outgoing]
  rw [Finset.sum_comm]
  simp
private lemma row_bound (hmax : ∀ v, G.degree v ≤ 3) (k : ℕ) (i : Dart G) :
    (∑ j, B G k i j) ≤ 2 ^ k := by
  simp_rw [B, mul_R]
  refine ((reverseEquiv G).sum_comp (fun j => ((M G) ^ k) i j)).le.trans ?_
  simp_rw [M, ← card_run_cast]
  exact_mod_cast Proof.WalkPrefix.runCount_le_of_max_degree G hmax k i
private lemma dart_loss (hmax : ∀ v, G.degree v ≤ 3) :
    (∑ i, (3 - (G.degree (tail G i) : ℝ))) ≤ 2 * degreeDeficit G := by
  rw [sum_tail G (fun v => 3 - (G.degree v : ℝ)), degreeDeficit, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  rcases (hmax v).eq_or_lt with h | h
  · simp [h]
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show G.degree v ≤ 2 by omega))
      (sub_nonneg.mpr (by exact_mod_cast hmax v))
theorem walk_count (hmax : ∀ v, G.degree v ≤ 3)
    (hcol : ∀ i, (∑ d, M G d i) = (G.degree (tail G i) : ℝ) - 1)
    (htot : ∀ k, N G (k+1) = ∑ i, (∑ d, M G d i) * (∑ j, B G k i j)) (k : ℕ) :
    (3 * (G.vertexCount : ℝ) - (k+1 : ℝ) * degreeDeficit G) * 2^k ≤ N G k ∧
      N G k ≤ 3 * (G.vertexCount : ℝ) * 2^k := by
  have start : (∑ _ : Dart G, (1 : ℝ)) = 3 * (G.vertexCount : ℝ) - degreeDeficit G := by
    rw [sum_tail G (fun _ => 1), degreeDeficit, Finset.sum_sub_distrib]
    simp [PhysicalGraph.Vertex]
    ring
  have hd : 0 ≤ degreeDeficit G :=
    Finset.sum_nonneg fun v _ => sub_nonneg.mpr (by exact_mod_cast hmax v)
  constructor
  · induction k with
    | zero => simpa [N, B_zero, R] using start.ge
    | succ k ih =>
      have loss : 2 * N G k - N G (k+1) ≤ 2 * degreeDeficit G * 2^k := by
        rw [htot, N, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (dart_loss G hmax) (by positivity))
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro i _
        rw [hcol, ← sub_mul, show 2 - ((G.degree (tail G i) : ℝ) - 1) =
          3 - G.degree (tail G i) by ring]
        exact mul_le_mul_of_nonneg_left (row_bound G hmax k i)
          (sub_nonneg.mpr (by exact_mod_cast hmax _))
      rw [pow_succ, Nat.cast_succ]
      linarith only [ih, loss]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (start.le.trans (sub_le_self _ hd)) (by positivity))
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => by simpa using row_bound G hmax k i
end Walk
namespace Walk
open Nonbacktracking Matrix
variable (G : PhysicalGraph) (k : ℕ)
private theorem split_U : U G k = B G k * B G k + V G k := by
  rw [U, V, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]
private theorem trace_fold : trace (Y G * (B G k * B G k)) = Q G k := by
  rw [Q, V, ← Matrix.mul_assoc, trace_mul_cycle]
theorem trace_close : trace (Y G * V G k) = C G k := by
  have turn : B G k * Y G = M G ^ (k+1) := by
    rw [B, Y, ← Matrix.mul_assoc, Matrix.mul_assoc ((M G)^k), RR, Matrix.mul_one, pow_succ]
  rw [V, ← Matrix.mul_assoc, trace_mul_cycle, turn, ← pow_add, ← two_mul]
  exact trace_pow_eq_closedRunCount G _
theorem trace_join : trace (Y G * U G k) = Q G k + C G k := by
  rw [split_U, Matrix.mul_add, trace_add, trace_fold, trace_close]
theorem init : P G 0 = 0 ∧ Q G 0 = 0 := by
  have h : Q G 0 = 0 := by
    rw [← trace_fold, B_zero, RR, Matrix.mul_one]
    simp [Matrix.trace, Y_apply]
  refine ⟨?_, h⟩
  rw [P, split_U, trace_add, show trace (V G 0) = 0 from h, add_zero, N, B_zero, RR, trace_one]
  simp [R]
end Walk
namespace Walk
open Nonbacktracking Matrix
private theorem endpoint_total (G : PhysicalGraph) (k : ℕ) :
    (∑ v, ∑ w, ((T G)ᵀ * B G k * T G) v w) = N G k := by
  have row (A : Matrix G.Vertex (Dart G) ℝ) (v : G.Vertex) :
      (∑ w, (A * T G) v w) = ∑ j, A v j := by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp [T, mul_ite]
  simp_rw [row]
  rw [show (∑ x, ∑ j, ((T G)ᵀ * B G k) x j) = ∑ j, ∑ x, ((T G)ᵀ * B G k) x j from
    Finset.sum_comm]
  rw [N, show (∑ a, ∑ b, B G k a b) = ∑ b, ∑ a, B G k a b from Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp [T, ite_mul]
private theorem endpoint_sq (G : PhysicalGraph) (W : Matrix G.Vertex G.Vertex ℝ)
    (hs : Wᵀ = W) :
    (∑ v, ∑ w, W v w)^2 ≤ (G.vertexCount : ℝ)^2 * trace (W * W) := by
  have ht : trace (W * W) = ∑ v, ∑ w, W v w ^ 2 := by
    calc
      _ = trace (W * Wᵀ) := by rw [hs]
      _ = _ := by simp [trace, Matrix.mul_apply, sq]
  rw [ht]
  simpa [Fintype.sum_prod_type, PhysicalGraph.Vertex, sq] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : G.Vertex × G.Vertex => (1 : ℝ))
      (fun p => W p.1 p.2)
theorem endpoint_bound (G : PhysicalGraph) (k : ℕ)
    (h : trace (Y G * U G k) = Q G k + C G k) :
    (N G k)^2 ≤ (G.vertexCount : ℝ)^2 * (P G k + Q G k + C G k + N G k) := by
  let W := (T G)ᵀ * B G k * T G
  have hs : Wᵀ = W := by simp [W, Matrix.transpose_mul, Bt, Matrix.mul_assoc]
  have ht : trace (W * W) = P G k + Q G k + C G k + N G k := by
    calc
      _ = trace ((T G * (T G)ᵀ) * (B G k * (T G * (T G)ᵀ) * B G k)) := by
        unfold W
        rw [Matrix.trace_mul_cycle']
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [TT]
        change trace ((1 + Y G) * U G k) = _
        rw [add_mul, one_mul, trace_add, h, P]
        ring
  rw [← ht, ← endpoint_total]
  exact endpoint_sq G W hs
end Walk
end Erdos1016.Strong
end
end
section
noncomputable section
namespace Erdos1016.Proof.TraceCycleMass
open Erdos1016.Nonbacktracking
open Erdos1016.Proof.CyclicRunCollisionSlice
open Erdos1016.Proof.SimpleRunMass
open Erdos1016.Proof.SimpleRunWeight
variable (G : PhysicalGraph)
theorem cycleWordMass_sum_ge_one_sub_collisionError_of_max_degree (L s D : ℕ)
    (hmax : ∀ v : G.Vertex, G.degree v ≤ 3)
    (hg : ShortWalks.GirthGreater G.toSimpleGraph D)
    (hshort : 2 * s ≤ D) (hs : 0 < s) :
    (1 - (9 / 4 : ℝ) * (L : ℝ) ^ 2 * (1 / 2 : ℝ) ^ s) *
        nonbacktrackingTraceMass (G := G) L ≤
      ∑ ell ∈ Finset.Icc 1 L, cycleWordMassAtLength G ell := by
  exact (simpleCyclicRunMass_ge_one_sub_collisionError_of_max_degree
      (G := G) L s D hmax hg hshort hs).trans
    (simpleCyclicRunMass_le_lengthIndexedCycleWordMass G L)
end Erdos1016.Proof.TraceCycleMass
end
end
section
noncomputable section
namespace Erdos1016.Strong
namespace Walk
open Nonbacktracking Matrix
private lemma product_nonneg (G : PhysicalGraph) {A D : Mat G}
    (ha : ∀ i j, 0 ≤ A i j) (hd : ∀ i j, 0 ≤ D i j) (i j : Dart G) :
    0 ≤ (A * D) i j := by
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun d _ => mul_nonneg (ha i d) (hd d j)
private theorem diagonal_data (G : PhysicalGraph) (k : ℕ) :
    (∀ i j, 0 ≤ U G k i j) ∧ (∀ i j, 0 ≤ V G k i j) ∧
    ∀ i, ∑ j, B G k i j ≤ U G k i i := by
  have hy (i j : Dart G) : 0 ≤ Y G i j := by rw [Y_apply]; split <;> norm_num
  have hv := product_nonneg G (product_nonneg G (B_nonneg G k) hy) (B_nonneg G k)
  have hu : U G k = B G k * B G k + V G k := by
    rw [U, V, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]
  refine ⟨?_, hv, ?_⟩
  · intro i j
    rw [hu, Matrix.add_apply]
    exact add_nonneg (product_nonneg G (B_nonneg G k) (B_nonneg G k) i j) (hv i j)
  · intro i
    rw [hu, Matrix.add_apply, Matrix.mul_apply]
    refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun j _ => ?_) (hv i i)
    have he : B G k j i = B G k i j := congrArg (fun A : Mat G => A i j) (Bt G k)
    rw [he, ← pow_two]
    exact B_sq G k i j
theorem PQ_nonneg (G : PhysicalGraph) (k : ℕ) : 0 ≤ P G k ∧ 0 ≤ Q G k := by
  obtain ⟨_, hv, hd⟩ := diagonal_data G k
  simp only [P, Q, N, trace, diag_apply]
  exact ⟨sub_nonneg.mpr (Finset.sum_le_sum fun i _ => hd i), Finset.sum_nonneg fun i _ => hv i i⟩
theorem strip (G : PhysicalGraph) (_hmax : ∀ v, G.degree v ≤ 3) (k : ℕ)
    (hjoin : trace (Y G * U G k) = Q G k + C G k)
    (hclose : trace (Y G * V G k) = C G k)
    (hcols : ∀ i j : Dart G, (0 ≤ ∑ d, M G d i) ∧ (∑ d, M G d i) ≤ 2 ∧
      ((M G)ᵀ * M G) i j ≤ Y G i j + (if i = j then ∑ d, M G d i else 0))
    (htot : N G (k+1) = ∑ i, (∑ d, M G d i) * (∑ j, B G k i j)) :
    P G (k+1) ≤ 2 * P G k + (Q G k + C G k) ∧ Q G (k+1) ≤ 2 * Q G k + C G k := by
  have push (X : Mat G) : trace (B G (k+1) * X * B G (k+1)) =
      trace ((M G)ᵀ * M G * (B G k * X * B G k)) := by
    have hs : B G (k+1) = B G k * (M G)ᵀ := by
      rw [← Bt G (k+1), B_succ, Matrix.transpose_mul, Bt]
    rw [show B G (k+1) * X = M G * B G k * X by rw [B_succ], hs, trace_mul_cycle']
    simp only [Matrix.mul_assoc]
  have bound (A : Mat G) (w : Dart G → ℝ) (ha : ∀ i j, 0 ≤ A i j)
      (hw : ∀ i, w i ≤ A i i) :
      trace ((M G)ᵀ * M G * A) - ∑ i, (∑ d, M G d i) * w i ≤
        2 * (trace A - ∑ i, w i) + trace (Y G * A) := by
    simp only [trace, diag_apply, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h : ((M G)ᵀ * M G * A) i i ≤ (Y G * A) i i + (∑ d, M G d i) * A i i := by
      calc
        _ ≤ ∑ j, (Y G i j + (if i = j then ∑ d, M G d i else 0)) * A j i := by
          rw [Matrix.mul_apply]
          exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcols i j).2.2 (ha j i)
        _ = _ := by simp [Matrix.mul_apply, add_mul, ite_mul, Finset.sum_add_distrib]
    linarith only [h, mul_le_mul_of_nonneg_right (hcols i i).2.1 (sub_nonneg.mpr (hw i))]
  obtain ⟨hU, hv, hdiag⟩ := diagonal_data G k
  constructor
  · rw [P, P, ← hjoin, htot, U, push]
    exact bound (U G k) (fun i => ∑ j, B G k i j) hU hdiag
  · rw [Q, Q, ← hclose, V, push]
    simpa only [V, mul_zero, Finset.sum_const_zero, sub_zero] using
      bound (V G k) (fun _ => 0) hv (fun i => hv i i)
end Walk
namespace Walk
private def denom (k : ℕ) : ℝ := 4 * ((k:ℝ) + 1) * 4^(k+1)
private theorem one_end (A B : ℕ → ℝ) (K : ℕ) (ha : ∀ k, 0 ≤ A k) (hb : ∀ k, 0 ≤ B k)
    (h0 : A 0 = 0) (hs : ∀ k, A (k+1) ≤ 2 * A k + B k) :
    (∑ k ∈ Finset.range K, (A k + B k) / denom k) ≤
      (3/2:ℝ) * ∑ k ∈ Finset.range K, B k / denom k := by
  have hd (k) : 0 < denom k := by unfold denom; positivity
  have bound : 2 * (∑ k ∈ Finset.range K, A k / denom k) + 4 * (A K / denom K) ≤
      ∑ k ∈ Finset.range K, B k / denom k := by
    induction K with
    | zero => simp [h0]
    | succ k ih =>
      have grow : 4 * denom k ≤ denom (k+1) := by
        unfold denom
        rw [pow_succ (4:ℝ) (k+1), Nat.cast_add, Nat.cast_one]
        linarith only [show 0 ≤ (4:ℝ)^(k+1) by positivity]
      have step : 4 * (A (k+1) / denom (k+1)) ≤ (2 * A k + B k) / denom k := by
        rw [← mul_div_assoc, div_le_div_iff₀ (hd _) (hd _)]
        have h : 0 ≤ 2 * A k + B k := add_nonneg (mul_nonneg (by norm_num) (ha k)) (hb k)
        linarith only [mul_le_mul_of_nonneg_right (hs k) (hd k).le,
          mul_le_mul_of_nonneg_left grow h]
      rw [add_div, mul_div_assoc] at step
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith only [ih, step]
  simp only [add_div, Finset.sum_add_distrib]
  linarith only [bound, div_nonneg (ha K) (hd K).le]
theorem tail_sum (P Q C : ℕ → ℝ) (K : ℕ) (hp : ∀ i, 0 ≤ P i) (hq : ∀ i, 0 ≤ Q i)
    (hc : ∀ i, 0 ≤ C i) (hi : P 0 = 0 ∧ Q 0 = 0)
    (hstep : ∀ k, P (k+1) ≤ 2 * P k + (Q k + C k) ∧ Q (k+1) ≤ 2 * Q k + C k) :
    (∑ k ∈ Finset.range K, (P k + Q k + C k) / (4 * ((k:ℝ)+1) * 4^(k+1))) ≤
      (9/4:ℝ) * ∑ k ∈ Finset.range K, C k / (4 * ((k:ℝ)+1) * 4^(k+1)) := by
  have h₁ := one_end P (fun k => Q k + C k) K hp
    (fun k => add_nonneg (hq k) (hc k)) hi.1 (fun k => (hstep k).1)
  have h₂ := one_end Q C K hq hc hi.2 (fun k => (hstep k).2)
  simp only [denom, add_assoc] at h₁ h₂ ⊢
  linarith only [h₁, h₂]
end Walk
namespace Walk
theorem pair_bound (n d N A : ℝ) (k : ℕ) (hn : 0 < n) (_hd : 0 ≤ d)
    (hlo : (3*n - ((k:ℝ)+1)*d) * 2^k ≤ N) (hhi : N ≤ 3*n*2^k)
    (hep : N^2 ≤ n^2 * (A + N)) (hmain : d * ((k:ℝ)+1) / n ≤ 1/200)
    (herr : 3*n/2^(k+1) ≤ 1/200) :
    (99/100 : ℝ) * (9/4) * 4^(k+1) ≤ A := by
  have lo : 599/200 * n * 2^k ≤ N := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hlo
    linarith only [(div_le_iff₀ hn).mp hmain]
  have hi : N ≤ ((2:ℝ)^k)^2 / 100 := by
    rw [pow_succ, div_le_iff₀ (by positivity)] at herr
    linarith only [hhi, mul_le_mul_of_nonneg_right herr (show 0 ≤ (2:ℝ)^k by positivity)]
  have hfour : (4:ℝ)^(k+1) = (2^k)^2 * 4 := by
    rw [pow_succ, ← pow_mul, Nat.mul_comm k, pow_mul]
    norm_num
  rw [hfour]
  apply le_of_mul_le_mul_left _ (show 0 < n^2 by positivity)
  linarith only [hep, pow_le_pow_left₀ (by positivity) lo 2,
    mul_le_mul_of_nonneg_left hi (sq_nonneg n), sq_nonneg (n*2^k)]
end Walk
section Sums
open Nonbacktracking Proof Finset
theorem trace_range (G : PhysicalGraph) (K : ℕ) :
    (∑ k ∈ range K, (closedRunCount G (2*(k+1)) : ℝ) / (4 * ((k:ℝ)+1) * 4^(k+1))) ≤
      nonbacktrackingTraceMass (G := G) (2*K) := by
  let f (k : ℕ) := 2 * (k+1)
  let w (t : ℕ) := (closedRunCount G t : ℝ) / (2 * (t:ℝ) * 2^t)
  have hinj : Function.Injective f := by
    intro i j h
    unfold f at h
    omega
  calc
    _ = ∑ t ∈ (range K).image f, w t := by
      rw [sum_image hinj.injOn]
      refine sum_congr rfl fun k _ => ?_
      dsimp only [w, f]
      rw [pow_mul, show (2:ℝ)^2 = 4 by norm_num]
      push_cast
      ring
    _ ≤ _ := by
      unfold nonbacktrackingTraceMass
      apply sum_le_sum_of_subset_of_nonneg
      · intro t ht
        obtain ⟨k, hk, rfl⟩ := mem_image.mp ht
        have := mem_range.mp hk
        unfold f
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intro t _ _
        change 0 ≤ (closedRunCount G t : ℝ) / (2 * (t:ℝ) * 2^t)
        positivity
private theorem half_block (a b : ℕ) (ha : 0 < a) (hab : a < b) (c : ℝ)
    (hc : c * ((a:ℝ) + b - 1) ≤ 2 * ((b:ℝ) - a)) :
    c ≤ ∑ k ∈ Ico a b, (1:ℝ) / k := by
  have hp : ∀ k ∈ Ico a b, 0 < (k:ℝ) := fun k hk =>
    Nat.cast_pos.mpr (ha.trans_le (mem_Ico.mp hk).1)
  have cs := sq_sum_div_le_sum_sq_div _ (fun _ => (1:ℝ)) hp
  simp only [sum_const, nsmul_eq_mul, mul_one, one_pow, Nat.card_Ico, Nat.cast_sub hab.le] at cs
  refine le_trans ((le_div_iff₀ (sum_pos hp ⟨a, mem_Ico.mpr ⟨le_rfl, hab⟩⟩)).mpr ?_) cs
  have mean : 2 * (∑ k ∈ Ico a b, (k:ℝ)) = ((b:ℝ) - a) * (a + b - 1) := by
    have hf := sum_Ico_reflect (fun k : ℕ => (k:ℝ)) a (m := b) (n := a+b-1) (by omega)
    rw [show a+b-1+1-b = a by omega, show a+b-1+1-a = b by omega] at hf
    rw [two_mul]
    nth_rw 2 [← hf]
    rw [← sum_add_distrib]
    calc
      _ = ∑ _k ∈ Ico a b, ((a:ℝ) + b - 1) := by
        refine sum_congr rfl fun k hk => ?_
        have := (mem_Ico.mp hk).2
        rw [Nat.cast_sub (show k ≤ a+b-1 by omega), Nat.cast_sub (show 1 ≤ a+b by omega),
          Nat.cast_add, Nat.cast_one]
        ring
      _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub hab.le]
  have h : 0 ≤ (b:ℝ) - a := sub_nonneg.mpr (Nat.cast_le.mpr hab.le)
  linarith only [congrArg (fun x => c*x) mean, mul_le_mul_of_nonneg_left hc h]
theorem six_blocks (s : ℕ) (hs : 26000 ≤ s) :
    (41/10 : ℝ) ≤ ∑ k ∈ Finset.Icc (3*s) (192*s), (1:ℝ)/k := by
  have block (u : ℕ) (hu : 26000 ≤ u) : (41/60:ℝ) ≤ ∑ k ∈ Ico u (2*u), (1:ℝ)/k := by
    have h : (26000:ℝ) ≤ u := by exact_mod_cast hu
    have h₁ : (u:ℝ) ≤ 2 * ↑(u/2) + 1 := by exact_mod_cast (show u ≤ 2*(u/2)+1 by omega)
    have h₂ : 2 * (↑(u/2):ℝ) ≤ u := by exact_mod_cast (show 2*(u/2) ≤ u by omega)
    rw [← sum_Ico_consecutive _ (show u ≤ u + u/2 by omega) (by omega)]
    refine le_trans (b := (399/1000 : ℝ) + 2/7) (by norm_num) (add_le_add ?_ ?_)
    · apply half_block _ _ (by omega) (by omega)
      push_cast
      linarith
    · apply half_block _ _ (by omega) (by omega)
      push_cast
      linarith
  have blocks (n : ℕ) : n * (41/60:ℝ) ≤ ∑ k ∈ Ico (3*s) (2^n*(3*s)), (1:ℝ)/k := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h : 3*s ≤ 2^n*(3*s) := Nat.le_mul_of_pos_left _ (by positivity)
      rw [pow_succ', mul_assoc, ← sum_Ico_consecutive _ h (by omega), Nat.cast_succ,
        add_mul, one_mul]
      exact add_le_add ih (block _ (by omega))
  have h := blocks 6
  rw [show 2^6*(3*s) = 192*s by ring] at h
  have sub : Ico (3*s) (192*s) ⊆ Icc (3*s) (192*s) := fun k hk =>
    mem_Icc.mpr ⟨(mem_Ico.mp hk).1, (mem_Ico.mp hk).2.le⟩
  exact le_trans (by norm_num) (h.trans (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity))
end Sums
namespace Walk
open Finset Nonbacktracking
theorem pairs (G : PhysicalGraph) (hmax : ∀ v, G.degree v ≤ 3) (hn : 0 < G.vertexCount)
    (m K : ℕ) (hm : 0 < m)
    (hmain : degreeDeficit G * (K:ℝ) / G.vertexCount ≤ 1/200)
    (herr : 3 * (G.vertexCount:ℝ) / 2^m ≤ 1/200) :
    (99/400:ℝ) * (∑ k ∈ Icc m K, (1:ℝ)/k) ≤ nonbacktrackingTraceMass (G:=G) (2*K) := by
  have hn' : (0:ℝ) < G.vertexCount := by exact_mod_cast hn
  have hd := degreeDeficit_nonneg G hmax
  have hc (k) : 0 ≤ C G k := Nat.cast_nonneg _
  have hs := tail_sum (P G) (Q G) (C G) K (fun k => (PQ_nonneg G k).1)
    (fun k => (PQ_nonneg G k).2) hc (init G) (fun k =>
      strip G hmax k (trace_join G k) (trace_close G k) (columns G hmax) (total_succ G k))
  let f (k : ℕ) := (P G k + Q G k + C G k) / (4 * ((k:ℝ)+1) * 4^(k+1))
  have hsub : (Icc m K).image (fun l => l-1) ⊆ range K := by
    intro k hk
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (by have := mem_Icc.mp hl; omega)
  have hinj : Set.InjOn (fun l : ℕ => l-1) ↑(Icc m K) := by
    intro i hi j hj he
    have := mem_Icc.mp hi
    have := mem_Icc.mp hj
    dsimp at he
    omega
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 9/4)
  refine le_trans ?_ (hs.trans (mul_le_mul_of_nonneg_left (trace_range G K) (by norm_num)))
  have hsum : ∑ k ∈ (Icc m K).image (fun l => l-1), f k ≤ ∑ k ∈ range K, f k := by
    refine sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => ?_
    obtain ⟨hp, hq⟩ := PQ_nonneg G k
    exact div_nonneg (add_nonneg (add_nonneg hp hq) (hc k)) (by positivity)
  refine le_trans ?_ hsum
  rw [sum_image hinj, ← mul_assoc, Finset.mul_sum]
  refine sum_le_sum fun l hl => ?_
  obtain ⟨hml, hlK⟩ := mem_Icc.mp hl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
  have hN := walk_count G hmax (col_sum G) (total_succ G) k
  have hlo := pair_bound _ _ _ _ k hn' hd hN.1 hN.2 (endpoint_bound G k (trace_join G k))
    (le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show (k:ℝ)+1 ≤ K by exact_mod_cast hlK) hd) hn'.le) hmain)
    (le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) hml)) herr)
  change _ ≤ f k
  unfold f
  push_cast
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) hlo
  field_simp
  ring
end Walk
section Supply
open Nonbacktracking Proof
theorem supply (G : PhysicalGraph) (s : ℕ) (hs : 26000 ≤ s)
    (hb : 7000*s ≤ 2^((s-1)/800)) (hmax : ∀ v, G.degree v ≤ 3)
    (hg : ShortWalks.GirthGreater G.toSimpleGraph (2*s))
    (hv : 0 < G.vertexCount) (hhi : G.vertexCount ≤ 2^(5*(s/2)+6))
    (hd : degreeDeficit G * (2:ℝ)^(s/10) ≤ G.vertexCount) :
    (1001/1000 : ℝ) < ∑ ell ∈ Finset.Icc 1 (384*s), SimpleRunWeight.cycleWordMassAtLength G ell := by
  have hs' : 0 < s := by omega
  have hv' : (0:ℝ) < G.vertexCount := by exact_mod_cast hv
  have hscale : 38400 * (s:ℝ) ≤ 2 ^ (s/10) := by
    have h := Nat.mul_le_mul_left 8 hb
    rw [show 8 = 2 ^ 3 by decide, ← pow_add] at h
    have h' := h.trans (Nat.pow_le_pow_right (by decide) (show 3 + (s-1)/800 ≤ s/10 by omega))
    exact_mod_cast (show 38400 * s ≤ 2 ^ (s/10) by omega)
  have budget := (mul_le_mul_of_nonneg_left hscale (degreeDeficit_nonneg G hmax)).trans hd
  have hmain : degreeDeficit G * ((192*s : ℕ) : ℝ) / G.vertexCount ≤ 1 / 200 := by
    rw [div_le_div_iff₀ hv' (by norm_num)]
    push_cast
    linarith only [budget]
  have herr : 3 * (G.vertexCount : ℝ) / 2 ^ (3*s) ≤ 1 / 200 := by
    have h := Nat.mul_le_mul_left (2^10) hhi
    rw [← pow_add] at h
    have h' := h.trans (Nat.pow_le_pow_right (by decide) (show 10 + (5*(s/2)+6) ≤ 3*s by omega))
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (show 3 * G.vertexCount * 200 ≤ 1 * 2 ^ (3*s) by omega)
  have hcollision : (9/4 : ℝ) * ((2*(192*s) : ℕ) : ℝ)^2 * (1/2 : ℝ)^s ≤ 1/100 := by
    have h := pow_le_pow_left₀ (by positivity) hscale 2
    rw [← pow_mul] at h
    have h' := h.trans (pow_le_pow_right₀ (by norm_num) (show s/10 * 2 ≤ s by omega))
    rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    push_cast
    linarith only [h', sq_nonneg (s:ℝ)]
  have trace := Walk.pairs G hmax hv (3*s) (192*s) (by omega) hmain herr
  have cycles := TraceCycleMass.cycleWordMass_sum_ge_one_sub_collisionError_of_max_degree
    G (2*(192*s)) s (2*s) hmax hg le_rfl hs'
  have hmass : 0 ≤ nonbacktrackingTraceMass (G := G) (2*(192*s)) := by
    unfold nonbacktrackingTraceMass
    positivity
  have h := (mul_le_mul_of_nonneg_right
    (show (99/100:ℝ) ≤ 1 - (9/4:ℝ) * ((2*(192*s):ℕ):ℝ)^2 * (1/2:ℝ)^s by
      linarith only [hcollision]) hmass).trans cycles
  rw [show (2:ℕ)*(192*s) = 384*s by ring] at h trace
  linarith only [h, trace, six_blocks s hs]
end Supply
end Erdos1016.Strong
end
end

open Erdos1016

open Erdos1016.Nonbacktracking Erdos1016.Proof

private theorem mass_formula (G : PhysicalGraph) (s : ℕ) :
    (∑ k ∈ Finset.Icc 1 (384*s),
      (Nat.card (CycleWordsAtLength G k) : ℝ) * (1/2)^k) =
    ∑ k ∈ Finset.Icc 1 (384*s), SimpleRunWeight.cycleWordMassAtLength G k := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.card_eq_fintype_card]
  rfl
open scoped Classical

private noncomputable def endpointDegree (G : PhysicalGraph) (x : G.Word) (v : G.Vertex) : ℕ :=
  (Finset.univ.filter fun e => x e ≠ 0 ∧ (G.src e = v ∨ G.dst e = v)).card

private noncomputable def edgeEndpointSet (G : PhysicalGraph) (x : G.Word) : Finset G.Vertex :=
  Finset.univ.filter fun v => ∃ e, x e ≠ 0 ∧ (G.src e = v ∨ G.dst e = v)

private def edgeCycle (G : PhysicalGraph) (x : G.Word) : Prop :=
  x ≠ 0 ∧ G.boundary x = 0 ∧
    ((G.selectedGraph x).induce (edgeEndpointSet G x : Set G.Vertex)).Connected ∧
    ∀ v ∈ edgeEndpointSet G x, endpointDegree G x v = 2

private theorem sameFilter {α : Type} {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    {s : Finset α} (h : p = q) : s.filter p = s.filter q := by
  ext e
  rw [Finset.mem_filter, Finset.mem_filter, h]

private theorem endpointDegree_eq (G : PhysicalGraph) (x : G.Word) (v : G.Vertex) :
    endpointDegree G x v = G.selectedDegree x v := by
  unfold endpointDegree PhysicalGraph.selectedDegree
  apply congrArg Finset.card
  apply sameFilter
  rfl

private theorem edgeEndpointSet_eq (G : PhysicalGraph) (x : G.Word) :
    edgeEndpointSet G x = G.usedVertices x := by
  unfold edgeEndpointSet PhysicalGraph.usedVertices
  apply sameFilter
  rfl

private theorem edgeCycle_eq (G : PhysicalGraph) : edgeCycle G = G.IsCycleWord := by
  funext x
  unfold edgeCycle PhysicalGraph.IsCycleWord
  rw [edgeEndpointSet_eq]
  simp only [endpointDegree_eq]

private theorem supply_formula (G : PhysicalGraph) (s : ℕ) :
    ((∀ v, endpointDegree G 1 v ≤ 3) →
      (∑ v, (3 - (endpointDegree G 1 v : ℝ))) * 2^(s/10) ≤ G.vertexCount →
      (1001/1000 : ℝ) < ∑ k ∈ Finset.Icc 1 (384*s),
        (Nat.card {x : Subtype (edgeCycle G) // G.wordLength x.val = k} : ℝ) * (1/2)^k) ↔
    ((∀ v, G.degree v ≤ 3) →
      degreeDeficit G * 2^(s/10) ≤ G.vertexCount →
      (1001/1000 : ℝ) < ∑ k ∈ Finset.Icc 1 (384*s),
        SimpleRunWeight.cycleWordMassAtLength G k) := by
  rw [edgeCycle_eq]
  change ((∀ v, endpointDegree G 1 v ≤ 3) →
      (∑ v, (3 - (endpointDegree G 1 v : ℝ))) * 2^(s/10) ≤ G.vertexCount →
      (1001/1000 : ℝ) < ∑ k ∈ Finset.Icc 1 (384*s),
        (Nat.card (CycleWordsAtLength G k) : ℝ) * (1/2)^k) ↔ _
  rw [mass_formula]
  simp only [endpointDegree_eq, degreeDeficit, PhysicalGraph.degree]
  rfl

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_erdos_1016_R2.H1 := by
  intro n m a b A hl he ha
  let G : PhysicalGraph := ⟨n, m, a, b, hl, he⟩
  have eA : A = G.selectedGraph := by
    funext x
    ext u v
    exact ha x u v
  subst A
  refine fun s hs hb hm hg hv hhi hd => ?_
  exact (supply_formula G s).mpr (fun hm' hd' =>
    Strong.supply G s hs hb hm' hg hv hhi hd') hm hd
