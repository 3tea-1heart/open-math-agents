import OMAReductions.R_arxiv_2504_19201_R1_H2_R2
-- Credit: @kumagi

/-!
# Two boundary states for a five-cycle double cover

Source: Mazzuoccolo and Mkrtchyan, arXiv:2504.19201, Conjectures 9–11.

A side of a two-edge cut is represented by triples of labels. Internal
labels occur twice and two labels occur once. Unused labels are harmless.
Parity forces the two singletons to have the same membership in each
layer. The two states record whether layer zero omits or uses them.

A sufficient local inequality is 4 times the first cost plus 6 times the
second cost at most the number of rows. The weights correspond to an
edge density of 3/5 in the distinguished layer. Adding the inequalities
on the two sides gives a compatible state with at most one tenth missed.

For a marked Petersen colouring we prove this weighted inequality by
pulling back ten covers, keeping the marked edge fixed. This also works
when one side admits a Petersen colouring and the other side uses a
different construction. The general side estimate H1 remains open.
-/
namespace OMA.R_arxiv_2504_19201_R1_H2_R2_H2_R1
open OMA.S_arxiv_2504_19201 OMA.R_arxiv_2504_19201_R1
open OMA.R_arxiv_2504_19201_R1_H2_R2 Finset
open scoped Classical
variable {n m : ℕ}

/-- The open estimate is local to one side. Only the mask at a is prescribed.
The two singleton labels need not lie on different rows. -/
def H1 : Prop := ∀ (n m : ℕ) (V : Set (Fin n)) (E : Set (Fin m))
    (I : Fin n → Set (Fin m)) (a : Fin m), a ∈ E →
    (∀ v ∈ V, I v ⊆ E) → (∀ v ∈ V, (I v).ncard = 3) →
    (∃ b ∈ E, a ≠ b ∧ ∀ e ∈ E,
      {v | v ∈ V ∧ e ∈ I v}.ncard ≤ 2 ∧
      ({v | v ∈ V ∧ e ∈ I v}.ncard = 1 ↔ e = a ∨ e = b)) →
    (¬ ∃ c : Fin m → Fin 3, ∀ v ∈ V, Set.InjOn c (I v)) →
    (¬ (let T := (![(2,3,8),(0,1,6),(7,10,12),(0,4,5),(5,10,13),
        (1,2,7),(9,12,14),(6,11,14),(8,11,13),(3,4,9)] :
        Fin 10 → Fin 15 × Fin 15 × Fin 15)
      ∃ (p : Fin m → Fin 15) (q : Fin n → Fin 10), p a = 0 ∧
        ∀ v ∈ V, ∃ x y z : Fin m, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ I v = {x,y,z} ∧
          (p x,p y,p z) = T (q v))) →
    (∃ C : Fin 5 → Set (Fin m), (∀ i, C i ⊆ E) ∧
      (∀ i, ∀ v ∈ V, Even (I v ∩ C i).ncard) ∧
      (∀ e ∈ E, {i | e ∈ C i}.ncard = 2)) →
    ∃ D : Bool → Fin 5 → Set (Fin m),
      (∀ t i, D t i ⊆ E) ∧
      (∀ t i, ∀ v ∈ V, Even (I v ∩ D t i).ncard) ∧
      (∀ t, ∀ e ∈ E, {i | e ∈ D t i}.ncard = 2) ∧
      (∀ t i, a ∈ D t i ↔ i = 1 ∨ i = (if t then 0 else 2)) ∧
      4*{v | v ∈ V ∧ (I v ∩ D false 0).ncard = 0}.ncard +
      6*{v | v ∈ V ∧ (I v ∩ D true 0).ncard = 0}.ncard ≤ V.ncard

/-- With a proper three-colouring one can attain both states at zero cost,
even without any condition on column multiplicities. -/
def H2 : Prop := ∀ (n m : ℕ) (V : Set (Fin n)) (E : Set (Fin m))
    (I : Fin n → Set (Fin m)) (a : Fin m), a ∈ E →
    (∀ v ∈ V, I v ⊆ E) → (∀ v ∈ V, (I v).ncard = 3) →
    (∃ c : Fin m → Fin 3, ∀ v ∈ V, Set.InjOn c (I v)) →
    ∃ D : Bool → Fin 5 → Set (Fin m),
      (∀ t i, D t i ⊆ E) ∧
      (∀ t i, ∀ v ∈ V, Even (I v ∩ D t i).ncard) ∧
      (∀ t, ∀ e ∈ E, {i | e ∈ D t i}.ncard = 2) ∧
      (∀ t i, a ∈ D t i ↔ i = 1 ∨ i = (if t then 0 else 2)) ∧
      4*{v | v ∈ V ∧ (I v ∩ D false 0).ncard = 0}.ncard +
      6*{v | v ∈ V ∧ (I v ∩ D true 0).ncard = 0}.ncard ≤ V.ncard

theorem H2_holds : H2 := by
  intro n m V E I a ha sub cubic col
  obtain ⟨c,hc⟩ := col
  let d (t : Bool) := Equiv.swap (c a) (if t then 2 else 0)
  let P (i : Fin 5) (k : Fin 3) := i.val < 3 ∧ i.val ≠ k.val
  let D (t : Bool) (i : Fin 5) := {e ∈ E | P i (d t (c e))}
  have row : ∀ (x y z : Fin 3) (i : Fin 5), x ≠ y → x ≠ z → y ≠ z →
      (if P i x then 1 else 0) + (if P i y then 1 else 0) + (if P i z then 1 else 0) =
        (if i.val < 3 then 2 else 0 : ℕ) := by
    unfold P
    decide
  have count (t i) (v) (hv : v ∈ V) : (I v ∩ D t i).ncard =
      (if i.val < 3 then 2 else 0) := by
    obtain ⟨x,y,z,xy,xz,yz,eq⟩ := Set.ncard_eq_three.mp (cubic v hv)
    have mx : x ∈ I v := by simp [eq]
    have my : y ∈ I v := by simp [eq]
    have mz : z ∈ I v := by simp [eq]
    rw [eq,ncard_triple_inter x y z xy xz yz]
    simp only [D,Set.mem_ofPred_eq,sub v hv mx,sub v hv my,sub v hv mz,true_and]
    exact row _ _ _ i (fun h => xy (hc v hv mx my ((d t).injective h)))
      (fun h => xz (hc v hv mx mz ((d t).injective h)))
      (fun h => yz (hc v hv my mz ((d t).injective h)))
  have zero (t) : {v | v ∈ V ∧ (I v ∩ D t 0).ncard = 0} = ∅ := by
    ext v
    by_cases h : v ∈ V <;> simp [h,count]
  refine ⟨D,fun _ _ _ h => h.1,?_,?_,?_,?_⟩
  · intro t i v hv
    rw [count t i v hv]
    split <;> decide
  · intro t e he
    rw [ncard_setOf_fin,Fin.sum_univ_five]
    simp only [D,Set.mem_ofPred_eq,he,true_and]
    generalize d t (c e) = k
    fin_cases k <;> unfold P <;> decide
  · intro t i
    simp only [D,Set.mem_ofPred_eq,ha,true_and,d,Equiv.swap_apply_left]
    cases t <;> fin_cases i <;> unfold P <;> decide
  · simp [zero]


/-- Average separately over the four and the six possible missed vertices. -/
lemma choose_two (cost : Fin 10 → ℕ) :
    ∃ r s : Fin 10, r.val < 4 ∧ 4 ≤ s.val ∧ 4*cost r + 6*cost s ≤ ∑ k, cost k := by
  let L := univ.filter fun k : Fin 10 => k.val < 4
  let R := univ \ L
  obtain ⟨r,hr,lo⟩ := exists_min_image L cost (show L.Nonempty from ⟨0,by decide⟩)
  obtain ⟨s,hs,hi⟩ := exists_min_image R cost (show R.Nonempty from ⟨4,by decide⟩)
  refine ⟨r,s,(mem_filter.mp hr).2,?_,?_⟩
  · exact le_of_not_gt fun h => (mem_sdiff.mp hs).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  · have hl := sum_le_sum (s := L) (fun i h => lo i h)
    have hh := sum_le_sum (s := R) (fun i h => hi i h)
    rw [sum_const,show L.card = 4 by decide,smul_eq_mul] at hl
    rw [sum_const,show R.card = 6 by decide,smul_eq_mul] at hh
    rw [← sum_sdiff (subset_univ L),add_comm]
    exact Nat.add_le_add hh hl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
/-- A marked version of the Petersen pullback in Theorem 6 of the source.
The ten rows are the stars of the Petersen graph in order of the vertex
missed by each distinguished nine-cycle. Each integer stores a layer, with
bit j recording edge j. All masks are checked in the kernel. -/
lemma petersen (V : Set (Fin n)) (E : Set (Fin m)) (I : Fin n → Set (Fin m))
    (a : Fin m) (ha : a ∈ E) (sub : ∀ v ∈ V, I v ⊆ E)
    (pattern : let T := (![(2,3,8),(0,1,6),(7,10,12),(0,4,5),(5,10,13),
        (1,2,7),(9,12,14),(6,11,14),(8,11,13),(3,4,9)] :
        Fin 10 → Fin 15 × Fin 15 × Fin 15)
      ∃ (p : Fin m → Fin 15) (q : Fin n → Fin 10), p a = 0 ∧
        ∀ v ∈ V, ∃ x y z : Fin m, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ I v = {x,y,z} ∧
          (p x,p y,p z) = T (q v)) :
    ∃ D : Bool → Fin 5 → Set (Fin m),
      (∀ t i, D t i ⊆ E) ∧
      (∀ t i, ∀ v ∈ V, Even (I v ∩ D t i).ncard) ∧
      (∀ t, ∀ e ∈ E, {i | e ∈ D t i}.ncard = 2) ∧
      (∀ t i, a ∈ D t i ↔ i = 1 ∨ i = (if t then 0 else 2)) ∧
      4*{v | v ∈ V ∧ (I v ∩ D false 0).ncard = 0}.ncard +
      6*{v | v ∈ V ∧ (I v ∩ D true 0).ncard = 0}.ncard ≤ V.ncard := by
  let T := (![(2,3,8),(0,1,6),(7,10,12),(0,4,5),(5,10,13),
        (1,2,7),(9,12,14),(6,11,14),(8,11,13),(3,4,9)] :
        Fin 10 → Fin 15 × Fin 15 × Fin 15)
  let M : Fin 10 → Fin 5 → ℕ :=
    ![![15090,21601,31,19208,9604],![20404,10337,31,14088,20674],
      ![25462,2393,1187,31744,4748],![26570,10337,31,5680,22916],
      ![7125,1187,31744,8504,16974],![8041,31,27184,9604,20674],
      ![11485,8487,5680,19208,20674],![13227,16977,31744,1212,2374],
      ![18157,4755,31744,8504,2374],![29157,31,5680,19208,11458]]
  let w (k : Fin 10) (i : Fin 5) (e : Fin 15) := M k i / 2^e.val % 2
  have tw : ∀ k e, w k 0 e + w k 1 e + w k 2 e + w k 3 e + w k 4 e = 2 := by
    unfold w M
    decide +kernel
  have mark : ∀ k i, w k i 0 = 1 ↔ i = 1 ∨ i = (if k.val < 4 then 2 else 0) := by
    unfold w M
    decide +kernel
  have rows : ∀ k i j,
      let cnt := w k i (T j).1 + w k i (T j).2.1 + w k i (T j).2.2
      cnt % 2 = 0 ∧ (i = 0 → (cnt = 0 ↔ k = j)) := by
    unfold w T M
    decide +kernel
  obtain ⟨p,q,hp,pat⟩ := pattern
  let D (k : Fin 10) (i : Fin 5) := {e ∈ E | w k i (p e) = 1}
  have bit (k i) (e : Fin m) (he : e ∈ E) :
      (if e ∈ D k i then (1 : ℕ) else 0) = w k i (p e) := by
    simp only [D,Set.mem_ofPred_eq,he,true_and,w]
    split <;> omega
  have count (k i) (v) (hv : v ∈ V) :
      Even (I v ∩ D k i).ncard ∧ (i = 0 → ((I v ∩ D k i).ncard = 0 ↔ k = q v)) := by
    obtain ⟨x,y,z,xy,xz,yz,eq,h⟩ := pat v hv
    change (p x,p y,p z) = T (q v) at h
    have data := rows k i (q v)
    rw [← h] at data
    rw [eq,ncard_triple_inter x y z xy xz yz,
      bit _ _ x (sub v hv (by simp [eq])),bit _ _ y (sub v hv (by simp [eq])),
      bit _ _ z (sub v hv (by simp [eq])),Nat.even_iff]
    exact data
  let cost (k : Fin 10) := {v | v ∈ V ∧ (I v ∩ D k 0).ncard = 0}.ncard
  have total : ∑ k, cost k = V.ncard := by
    have each (k) : cost k = ∑ v, if v ∈ V ∧ k = q v then (1 : ℕ) else 0 := by
      unfold cost
      rw [ncard_setOf_fin]
      apply sum_congr rfl
      intro v _
      by_cases hv : v ∈ V
      · simp only [hv,true_and,(count k 0 v hv).2 rfl]
      · simp [hv]
    simp_rw [each]
    rw [sum_comm]
    have eq : V = {v | v ∈ V} := rfl
    conv_rhs => rw [eq,ncard_setOf_fin]
    apply sum_congr rfl
    intro v _
    by_cases hv : v ∈ V <;> simp [hv]
  obtain ⟨r,s,hr,hs,hb⟩ := choose_two cost
  let j (t : Bool) := if t then s else r
  refine ⟨fun t => D (j t),fun _ _ _ h => h.1,fun t i v hv => (count _ _ v hv).1,?_,?_,?_⟩
  · intro t e he
    rw [ncard_setOf_fin,Fin.sum_univ_five]
    simp only [bit _ _ e he]
    exact tw _ _
  · intro t i
    simp only [D,Set.mem_ofPred_eq,ha,true_and,hp,mark]
    cases t <;> simp [j,hr,not_lt.mpr hs]
  · exact hb.trans total.le

/-- Count occurrences of a label on one side. -/
lemma columns (G : Graph (Fin n) (Fin m)) (loop : ∀ e v, ¬G.IsLoopAt e v)
    (S : Set (Fin n)) (e : Fin m) (he : e ∈ G.edgeSet) :
    {v | v ∈ S ∧ G.Inc e v}.ncard ≤ 2 ∧
    ({v | v ∈ S ∧ G.Inc e v}.ncard = 1 ↔ ∃ x ∈ S, ∃ y ∉ S, G.IsLink e x y) := by
  constructor
  · obtain ⟨x,y,h⟩ := Graph.exists_isLink_of_mem_edgeSet he
    have ne : x ≠ y := by rintro rfl; exact loop e x h
    rw [← Set.ncard_pair ne]
    exact Set.ncard_le_ncard (fun _ hv => hv.2.eq_or_eq_of_isLink h)
  rw [Set.ncard_eq_one]
  constructor
  · rintro ⟨x,eq⟩
    have hx : x ∈ S ∧ G.Inc e x := by
      change x ∈ {v | v ∈ S ∧ G.Inc e v}
      rw [eq]
      rfl
    obtain ⟨y,hy⟩ := hx.2
    refine ⟨x,hx.1,y,?_,hy⟩
    intro ys
    have yy : y ∈ {v | v ∈ S ∧ G.Inc e v} := ⟨ys,hy.inc_right⟩
    rw [eq,Set.mem_singleton_iff] at yy
    subst y
    exact loop e x hy
  · rintro ⟨x,hx,y,hy,h⟩
    refine ⟨x,?_⟩
    ext v
    simp only [Set.mem_ofPred_eq,Set.mem_singleton_iff]
    constructor
    · rintro ⟨hv,inc⟩
      exact (inc.eq_or_eq_of_isLink h).resolve_right (fun eq => hy (eq ▸ hv))
    · rintro rfl
      exact ⟨hx,h.inc_left⟩

/-- The parity constraint at the boundary, including for a layer that
is only even on this side. -/
lemma boundary (G : Graph (Fin n) (Fin m)) (loop : ∀ e v, ¬G.IsLoopAt e v)
    (S : Set (Fin n)) (a b : Fin m) (ne : a ≠ b)
    (cut : ∀ e, (∃ x ∈ S, ∃ y ∉ S, G.IsLink e x y) ↔ e = a ∨ e = b)
    (X : Set (Fin m)) (sub : X ⊆ G.edgeSet)
    (ev : ∀ v ∈ S, Even (degreeIn G X v)) : a ∈ X ↔ b ∈ X := by
  let w (e) := {v | v ∈ S ∧ G.Inc e v}.ncard
  let f (e) := if e ∈ X then w e else 0
  have single (e) (h : e = a ∨ e = b) : w e = 1 := by
    have h' := (cut e).mpr h
    obtain ⟨_,_,_,_,link⟩ := h'
    exact (columns G loop S e link.edge_mem).2.mpr ((cut e).mpr h)
  have total : Even (∑ e, f e) := by
    have sum : (∑ e, f e) = ∑ v, if v ∈ S then degreeIn G X v else 0 := by
      simp only [f,w,ncard_setOf_fin,degree_sum,Finset.ite_sum_zero]
      rw [sum_comm]
      apply sum_congr rfl
      intro v _
      apply sum_congr rfl
      intro e _
      by_cases hx : e ∈ X <;> by_cases hv : v ∈ S <;> simp [hx,hv]
    rw [sum]
    apply Finset.even_sum
    intro v _
    split
    · exact ev v ‹_›
    · decide
  have rest : Even (∑ e ∈ univ \ ({a,b} : Finset (Fin m)), f e) := by
    apply Finset.even_sum
    intro e he
    by_cases hx : e ∈ X
    · have out : ¬(e = a ∨ e = b) := by simpa using (mem_sdiff.mp he).2
      have h := columns G loop S e (sub hx)
      have nw : w e ≠ 1 := fun hw => out ((cut e).mp (h.2.mp hw))
      have le : w e ≤ 2 := h.1
      rw [show f e = w e from if_pos hx,Nat.even_iff]
      omega
    · simp [f,hx]
  rw [← sum_sdiff (subset_univ ({a,b} : Finset (Fin m))), Nat.even_add, sum_pair ne] at total
  have both := total.mp rest
  simp only [f,single a (Or.inl rfl),single b (Or.inr rfl)] at both
  by_cases ha : a ∈ X <;> by_cases hb : b ∈ X <;> simp [ha,hb] at both ⊢

/-- Solve the two local states while requiring no parity outside S. -/
lemma side (unc : H1) (col : H2)
    (G : Graph (Fin n) (Fin m)) (loop : ∀ e v, ¬G.IsLoopAt e v)
    (cubic : ∀ v ∈ G.vertexSet, (G.incidenceSet v).ncard = 3)
    (S : Set (Fin n)) (sv : S ⊆ G.vertexSet) (a b : Fin m) (ne : a ≠ b)
    (cut : ∀ e, (∃ x ∈ S, ∃ y ∉ S, G.IsLink e x y) ↔ e = a ∨ e = b)
    (C : Fin 5 → Set (Fin m)) (sub : ∀ i, C i ⊆ G.edgeSet)
    (ev : ∀ i, ∀ v ∈ G.vertexSet, Even (degreeIn G (C i) v))
    (tw : ∀ e ∈ G.edgeSet, {i | e ∈ C i}.ncard = 2) :
    ∃ D : Bool → Fin 5 → Set (Fin m),
      (∀ t i, D t i ⊆ G.edgeSet) ∧
      (∀ t i, ∀ v ∈ S, Even (degreeIn G (D t i) v)) ∧
      (∀ t, ∀ e ∈ G.edgeSet, {i | e ∈ D t i}.ncard = 2) ∧
      (∀ t i, ∀ e, e = a ∨ e = b → (e ∈ D t i ↔ i = 1 ∨ i = (if t then 0 else 2))) ∧
      4*{v | v ∈ S ∧ degreeIn G (D false 0) v = 0}.ncard +
      6*{v | v ∈ S ∧ degreeIn G (D true 0) v = 0}.ncard ≤ S.ncard := by
  have mem (e) (h : e = a ∨ e = b) : e ∈ G.edgeSet := by
    obtain ⟨_,_,_,_,link⟩ := (cut e).mpr h
    exact link.edge_mem
  have inc : ∀ v ∈ S, G.incidenceSet v ⊆ G.edgeSet :=
    fun v _ e he => ((Graph.mem_incidenceSet v e).mp he).edge_mem
  have ha := mem a (Or.inl rfl)
  have deg := fun v (h : v ∈ S) => cubic v (sv h)
  have localPair :
    ∃ D : Bool → Fin 5 → Set (Fin m),
      (∀ t i, D t i ⊆ G.edgeSet) ∧
      (∀ t i, ∀ v ∈ S, Even (G.incidenceSet v ∩ D t i).ncard) ∧
      (∀ t, ∀ e ∈ G.edgeSet, {i | e ∈ D t i}.ncard = 2) ∧
      (∀ t i, a ∈ D t i ↔ i = 1 ∨ i = (if t then 0 else 2)) ∧
      4*{v | v ∈ S ∧ (G.incidenceSet v ∩ D false 0).ncard = 0}.ncard +
      6*{v | v ∈ S ∧ (G.incidenceSet v ∩ D true 0).ncard = 0}.ncard ≤ S.ncard := by
    by_cases good : ∃ c : Fin m → Fin 3, ∀ v ∈ S, Set.InjOn c (G.incidenceSet v)
    · exact col n m S G.edgeSet G.incidenceSet a ha inc deg good
    by_cases pt : (let T := (![(2,3,8),(0,1,6),(7,10,12),(0,4,5),(5,10,13),
        (1,2,7),(9,12,14),(6,11,14),(8,11,13),(3,4,9)] :
        Fin 10 → Fin 15 × Fin 15 × Fin 15)
      ∃ (p : Fin m → Fin 15) (q : Fin n → Fin 10), p a = 0 ∧
        ∀ v ∈ S, ∃ x y z : Fin m, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ G.incidenceSet v = {x,y,z} ∧
          (p x,p y,p z) = T (q v))
    · exact petersen S G.edgeSet G.incidenceSet a ha inc pt
    apply unc n m S G.edgeSet G.incidenceSet a ha inc deg _ good pt
    · exact ⟨C,sub,fun i v h => ev i v (sv h),tw⟩
    · refine ⟨b,mem b (Or.inr rfl),ne,?_⟩
      intro e he
      simp only [Graph.mem_incidenceSet]
      have h := columns G loop S e he
      exact ⟨h.1,h.2.trans (cut e)⟩
  obtain ⟨D,ds,de,dt,da,budget⟩ := localPair
  refine ⟨D,ds,de,dt,?_,budget⟩
  intro t i e h
  rcases h with h|h <;> rw [h]
  · exact da t i
  exact (boundary G loop S a b ne cut _ (ds t i) (de t i)).symm.trans (da t i)

/-- Glue both states independently and choose the cheaper global state. -/
lemma glue (unc : H1) (col : H2)
    (G : Graph (Fin n) (Fin m)) (loop : ∀ e v, ¬G.IsLoopAt e v)
    (cubic : ∀ v ∈ G.vertexSet, (G.incidenceSet v).ncard = 3)
    (W : Set (Fin n))
    (two : {e | ∃ x ∈ W, ∃ y ∉ W, G.IsLink e x y}.ncard = 2)
    (C : Fin 5 → Set (Fin m)) (sub : ∀ i, C i ⊆ G.edgeSet)
    (ev : ∀ i, ∀ v ∈ G.vertexSet, Even (degreeIn G (C i) v))
    (tw : ∀ e ∈ G.edgeSet, {i | e ∈ C i}.ncard = 2) :
    ∃ D : Fin 5 → Set (Fin m),
      (∀ i, D i ⊆ G.edgeSet) ∧
      (∀ i, ∀ v ∈ G.vertexSet, Even (degreeIn G (D i) v)) ∧
      (∀ e ∈ G.edgeSet, {i | e ∈ D i}.ncard = 2) ∧
      10*{v | v ∈ G.vertexSet ∧ degreeIn G (D 0) v = 0}.ncard ≤ G.vertexSet.ncard := by
  obtain ⟨a,b,ne,pair⟩ := Set.ncard_eq_two.mp two
  let S := G.vertexSet ∩ W
  let T := G.vertexSet \ S
  have cut (e) : (∃ x ∈ S, ∃ y ∉ S, G.IsLink e x y) ↔ e = a ∨ e = b := by
    have origin : (∃ x ∈ W, ∃ y ∉ W, G.IsLink e x y) ↔ e = a ∨ e = b :=
      Set.ext_iff.mp pair e
    rw [← origin]
    constructor
    · rintro ⟨x,hx,y,hy,l⟩
      exact ⟨x,hx.2,y,fun h => hy ⟨l.right_mem,h⟩,l⟩
    · rintro ⟨x,hx,y,hy,l⟩
      exact ⟨x,⟨l.left_mem,hx⟩,y,fun h => hy h.2,l⟩
  have cut' (e) : (∃ x ∈ T, ∃ y ∉ T, G.IsLink e x y) ↔ e = a ∨ e = b := by
    rw [← cut]
    constructor
    · rintro ⟨x,hx,y,hy,l⟩
      exact ⟨y,Classical.byContradiction fun h => hy ⟨l.right_mem,h⟩,x,hx.2,l.symm⟩
    · rintro ⟨x,hx,y,hy,l⟩
      exact ⟨y,⟨l.right_mem,hy⟩,x,fun h => h.2 hx,l.symm⟩
  obtain ⟨A,asub,ae,atw,am,ab⟩ :=
    side unc col G loop cubic S (fun _ h => h.1) a b ne cut C sub ev tw
  obtain ⟨B,bsub,be,btw,bm,bb⟩ :=
    side unc col G loop cubic T (fun _ h => h.1) a b ne cut' C sub ev tw
  let touch (e : Fin m) := ∃ x ∈ S, G.Inc e x
  let D (t : Bool) (i : Fin 5) := {e | if touch e then e ∈ A t i else e ∈ B t i}
  have left (t i) (v) (hv : v ∈ S) :
      degreeIn G (D t i) v = degreeIn G (A t i) v := by
    unfold degreeIn
    congr 1
    ext e
    simp only [Set.mem_inter_iff,Graph.mem_incidenceSet,D,Set.mem_ofPred_eq]
    exact and_congr_right fun h => by rw [if_pos (show touch e from ⟨v,hv,h⟩)]
  have right (t i) (v) (hv : v ∈ T) :
      degreeIn G (D t i) v = degreeIn G (B t i) v := by
    unfold degreeIn
    congr 1
    ext e
    simp only [Set.mem_inter_iff,Graph.mem_incidenceSet,D,Set.mem_ofPred_eq]
    apply and_congr_right
    intro inc
    split
    · rename_i ht
      obtain ⟨x,hx,y,link⟩ := ht
      have eq := inc.eq_of_isLink_of_ne_left link (fun h => hv.2 (h.symm ▸ hx))
      have h := (cut e).mp ⟨x,hx,y,eq ▸ hv.2,link⟩
      exact (am t i e h).trans (bm t i e h).symm
    · rfl
  let cost (V : Set (Fin n)) (X : Set (Fin m)) := {v | v ∈ V ∧ degreeIn G X v = 0}
  have add (t) : (cost G.vertexSet (D t 0)).ncard =
      (cost S (A t 0)).ncard + (cost T (B t 0)).ncard := by
    have l : cost G.vertexSet (D t 0) ∩ S = cost S (A t 0) := by
      ext v
      by_cases h : v ∈ S
      · simp [cost,h,h.1,left _ _ v h]
      · simp [cost,h]
    have r : cost G.vertexSet (D t 0) \ S = cost T (B t 0) := by
      ext v
      by_cases h : v ∈ T
      · simp [cost,h,h.1,h.2,right _ _ v h]
      · by_cases hv : v ∈ G.vertexSet
        · have s : v ∈ S := by by_contra hn; exact h ⟨hv,hn⟩
          simp [cost,h,s]
        · simp [cost,h,hv]
    rw [← Set.ncard_inter_add_ncard_sdiff_eq_ncard (cost G.vertexSet (D t 0)) S,l,r]
  have budget : 4*(cost G.vertexSet (D false 0)).ncard +
      6*(cost G.vertexSet (D true 0)).ncard ≤ G.vertexSet.ncard := by
    have size : S.ncard + T.ncard = G.vertexSet.ncard := by
      rw [show T = G.vertexSet \ W from by ext v; simp [T,S]]
      exact Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _
    rw [add,add,← size]
    dsimp only [cost]
    omega
  have pick : ∃ t, 10*(cost G.vertexSet (D t 0)).ncard ≤ G.vertexSet.ncard := by
    by_cases h : 10*(cost G.vertexSet (D true 0)).ncard ≤ G.vertexSet.ncard
    · exact ⟨true,h⟩
    · exact ⟨false,by omega⟩
  obtain ⟨t,ht⟩ := pick
  refine ⟨D t,?_,?_,?_,ht⟩
  · intro i e he
    change (if touch e then e ∈ A t i else e ∈ B t i) at he
    split at he
    · exact asub t i he
    · exact bsub t i he
  · intro i v hv
    by_cases h : v ∈ S
    · rw [left t i v h]
      exact ae t i v h
    · rw [right t i v ⟨hv,h⟩]
      exact be t i v ⟨hv,h⟩
  · intro e he
    by_cases h : touch e
    · simpa only [D,Set.mem_ofPred_eq,if_pos h] using atw t e he
    · simpa only [D,Set.mem_ofPred_eq,if_neg h] using btw t e he

/-- The first three layers of an improved cover meet all the cut tests.
The fourth layer supplies the actual witness for binary completion. -/
theorem main : H1 → H2 → OMA.R_arxiv_2504_19201_R1_H2_R2.H2 := by
  intro unc col n m G loop cubic _ _ _ C hc _ bad cut
  obtain ⟨W,two⟩ := cut
  obtain ⟨D,sub,ev,tw,bound⟩ := glue unc col G loop cubic W two C hc.1 hc.2.1 hc.2.2
  let A : Fin 3 → Set (Fin m) := ![D 0,D 1,D 2]
  have count (e) (he : e ∈ G.edgeSet) :
      {i | e ∈ A i}.ncard + (if e ∈ D 3 then 1 else 0) +
        (if e ∈ D 4 then 1 else 0) = 2 := by
    have h := tw e he
    rw [ncard_setOf_fin,Fin.sum_univ_five] at h
    rw [ncard_setOf_fin,Fin.sum_univ_three]
    exact h
  refine ⟨A,?_,?_,?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact sub 0
    · exact sub 1
    · exact sub 2
  · intro i
    fin_cases i
    · exact ev 0
    · exact ev 1
    · exact ev 2
  · change {v | v ∈ G.vertexSet ∧ degreeIn G (D 0) v = 0}.ncard < _
    omega
  · intro e he
    have := count e he
    omega
  intro F U S _ _ closed _
  have dis : ∀ e ∈ F, e ∉ U := fun _ a b => Nat.zero_ne_one (a.2.symm.trans b.2)
  apply (completion G F U dis).mpr _ S closed
  refine ⟨U ∩ D 3,fun _ h => h.1,?_⟩
  have eq : F ∪ U ∩ D 3 = D 3 := by
    ext e
    simp only [F,U,Set.mem_union,Set.mem_inter_iff,Set.mem_ofPred_eq]
    by_cases he : e ∈ G.edgeSet
    · have h := count e he
      have bit (k : ℕ) (P Q : Prop) [Decidable P] [Decidable Q]
          (cnt : k + (if P then 1 else 0) + (if Q then 1 else 0) = 2) :
          (k = 0 ∨ k = 1 ∧ P) ↔ P := by
        by_cases hp : P <;> by_cases hq : Q <;> simp [hp,hq] at cnt ⊢ <;> omega
      simp only [he,true_and]
      exact bit _ _ (e ∈ D 4) h
    · exact iff_of_false (by simp [he]) (fun h => he (sub 3 h))
  rw [eq]
  intro v
  by_cases h : v ∈ G.vertexSet
  · exact ev 3 v h
  · rw [degreeIn_eq_zero G v h]
    decide

end OMA.R_arxiv_2504_19201_R1_H2_R2_H2_R1
