import OMAReductions.R_oeis_a229005_R2

/-!
Chvátal and Erdős, "A note on Hamiltonian circuits", Theorem 1 (1972).
We use the successors on a longest circuit of all neighbors of an exterior component.
Reduction and two-coloring formulation by @thatoneguy006.
https://www.renyi.hu/~p_erdos/1972-02.pdf
-/

namespace ChvatalErdos
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
variable {x y z w a b c d : V} {S T U : Finset V} {A : Set (V × V)}

/-- A simple path, recording both its vertices and its directed edges. -/
inductive Route (E : V → V → Prop) : V → V → Finset V → Set (V × V) → Prop
  | one (x : V) : Route E x x {x} ∅
  | step {x y z : V} {S : Finset V} {A : Set (V × V)} (e : E x y) (fresh : x ∉ S) (tail : Route E y z S A) :
      Route E x z (insert x S) (insert (x,y) A)

theorem Route.first (p : Route E x y S A) : x ∈ S := by
  cases p <;> simp

theorem Route.last (p : Route E x y S A) : y ∈ S := by
  induction p with
  | one => simp
  | step _ _ _ ih => exact mem_insert_of_mem ih

theorem Route.edge (p : Route E x y S A) (h : (a,b) ∈ A) :
    a ∈ S ∧ b ∈ S ∧ E a b ∧ b ≠ x := by
  induction p with
  | one => simp at h
  | @step x y z S A e fresh tail ih =>
    rcases Set.mem_insert_iff.mp h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨mem_insert_self .., mem_insert_of_mem tail.first, e,
        fun h => fresh (h ▸ tail.first)⟩
    · obtain ⟨ha, hb, hab, _⟩ := ih h
      exact ⟨mem_insert_of_mem ha, mem_insert_of_mem hb, hab, fun h => fresh (h ▸ hb)⟩

theorem Route.pred (p : Route E x y S A) (h : (a,b) ∈ A) (k : (c,b) ∈ A) :
    a = c := by
  induction p with
  | one => simp at h
  | @step x y z S A e fresh tail ih =>
    rcases Set.mem_insert_iff.mp h with h | h <;> rcases Set.mem_insert_iff.mp k with k | k
    · exact (Prod.mk.inj (h.trans k.symm)).1
    · exact ((tail.edge k).2.2.2 (Prod.mk.inj h).2).elim
    · exact ((tail.edge h).2.2.2 (Prod.mk.inj k).2).elim
    · exact ih h k

theorem Route.next (p : Route E x y S A) (h : a ∈ S) : a = y ∨ ∃ b, (a,b) ∈ A := by
  induction p with
  | one => exact Or.inl (mem_singleton.mp h)
  | step e fresh tail ih =>
    rcases mem_insert.mp h with rfl | h
    · exact .inr ⟨_, Set.mem_insert ..⟩
    rcases ih h with h | ⟨b,h⟩
    · exact .inl h
    exact .inr ⟨b, Set.mem_insert_of_mem _ h⟩

/-- Cutting a directed edge splits the route into two disjoint paths. -/
theorem Route.cut (p : Route E x y S A) (h : (a,b) ∈ A) :
    ∃ T U B C, Route E x a T B ∧ Route E b y U C ∧ Disjoint T U ∧
      S = T ∪ U ∧ ∀ e ∈ A, e ≠ (a,b) → e ∈ B ∨ e ∈ C := by
  induction p with
  | one => simp at h
  | @step x y z S A e fresh tail ih =>
    rcases Set.mem_insert_iff.mp h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      refine ⟨_, _, _, _, .one a, tail, ?_, ?_, ?_⟩
      · simpa using fresh
      · simp
      · intro t ht ne
        exact .inr ((Set.mem_insert_iff.mp ht).resolve_left ne)
    obtain ⟨T, U, B, C, q, r, dj, eq, sub⟩ := ih h
    rw [eq, mem_union, not_or] at fresh
    refine ⟨_, _, _, _, .step e fresh.1 q, r, disjoint_insert_left.mpr ⟨fresh.2,dj⟩,
      by rw [eq, insert_union], ?_⟩
    intro t ht ne
    rcases Set.mem_insert_iff.mp ht with rfl | ht
    · exact .inl (Set.mem_insert ..)
    exact (sub t ht ne).imp_left (Set.mem_insert_of_mem _)

theorem Route.join (p : Route E x y S A) {B : Set (V × V)}
    (e : E y z) (q : Route E z w T B) (dj : Disjoint S T) :
    ∃ C, Route E x w (S ∪ T) C ∧ A ⊆ C ∧ B ⊆ C ∧ (y,z) ∈ C := by
  induction p with
  | one =>
    rw [singleton_union]
    refine ⟨_, .step e (by simpa using dj) q, Set.empty_subset _, ?_, Set.mem_insert ..⟩
    exact Set.subset_insert ..
  | @step x r y S A f fresh tail ih =>
    obtain ⟨h,dj⟩ := disjoint_insert_left.mp dj
    obtain ⟨C, p', sub, sub', he⟩ := ih e dj
    rw [insert_union]
    exact ⟨_, .step f (by simp [fresh,h]) p', Set.insert_subset_insert sub,
      sub'.trans (Set.subset_insert ..), Set.mem_insert_of_mem _ he⟩

def Path (E : V → V → Prop) (x y : V) (S : Finset V) := ∃ A, Route E x y S A

theorem Path.one (x : V) : Path E x x {x} := ⟨_, .one x⟩

theorem Path.join (p : Path E x y S) (e : E y z) (q : Path E z w T) (dj : Disjoint S T) :
    Path E x w (S ∪ T) := by
  obtain ⟨_,p⟩ := p
  obtain ⟨_,q⟩ := q
  obtain ⟨C,r,_⟩ := p.join e q dj
  exact ⟨C,r⟩

theorem Path.push (p : Path E x y S) (e : E y z) (fresh : z ∉ S) :
    Path E x z (insert z S) := by
  simpa using p.join e (.one z) (by simpa using fresh)

theorem Path.rev (p : Path E x y S) (sym : ∀ a b, E a b → E b a) : Path E y x S := by
  obtain ⟨_,p⟩ := p
  induction p with
  | one => exact .one _
  | step e fresh _ ih => exact ih.push (sym _ _ e) fresh

def Loop (E : V → V → Prop) (S : Finset V) := ∃ x y, Path E x y S ∧ E y x

def Cyc (x y : V) (A : Set (V × V)) := insert (y,x) A

theorem Route.cycEdge (p : Route E x y S A) (e : E y x) (h : (a,b) ∈ Cyc x y A) :
    a ∈ S ∧ b ∈ S ∧ E a b := by
  rcases Set.mem_insert_iff.mp h with h | h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨p.last, p.first, e⟩
  exact ⟨(p.edge h).1, (p.edge h).2.1, (p.edge h).2.2.1⟩

theorem Route.cycPred (p : Route E x y S A) (h : (a,b) ∈ Cyc x y A)
    (k : (c,b) ∈ Cyc x y A) : a = c := by
  rcases Set.mem_insert_iff.mp h with h | h <;> rcases Set.mem_insert_iff.mp k with k | k
  · exact (Prod.mk.inj (h.trans k.symm)).1
  · exact ((p.edge k).2.2.2 (Prod.mk.inj h).2).elim
  · exact ((p.edge h).2.2.2 (Prod.mk.inj k).2).elim
  · exact p.pred h k

theorem Route.rotate (p : Route E x y S A) (e : E y x) (h : (a,b) ∈ Cyc x y A) :
    ∃ B, Route E b a S B ∧ ∀ t ∈ Cyc x y A, t ≠ (a,b) → t ∈ B := by
  rcases Set.mem_insert_iff.mp h with h | h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨_,p,fun _ k ne => (Set.mem_insert_iff.mp k).resolve_left ne⟩
  obtain ⟨T, U, B, C, q, r, dj, eq, sub⟩ := p.cut h
  obtain ⟨D, joined, s, s', k⟩ := r.join e q dj.symm
  rw [union_comm, ← eq] at joined
  refine ⟨D, joined, ?_⟩
  intro t ht ne
  rcases Set.mem_insert_iff.mp ht with rfl | ht
  · exact k
  exact (sub t ht ne).elim (fun l => s' l) (fun l => s l)

def Linked (E : V → V → Prop) (T : Finset V) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, ∃ U ⊆ T, Path E x y U

theorem Linked.enlarge (sym : ∀ a b, E a b → E b a) (link : Linked E T)
    (hx : x ∈ T) (hxy : E x y) (hy : y ∉ T) : Linked E (insert y T) := by
  have toNew (v) (hv : v ∈ T) : ∃ U ⊆ insert y T, Path E v y U := by
    obtain ⟨U, sub, p⟩ := link v hv x hx
    exact ⟨_, insert_subset_insert _ sub, p.push hxy (fun h => hy (sub h))⟩
  intro v hv w hw
  rcases mem_insert.mp hv with ev | hv <;> rcases mem_insert.mp hw with ew | hw
  · subst v w
    exact ⟨_, singleton_subset_iff.mpr (mem_insert_self ..), .one _⟩
  · subst v
    obtain ⟨U, sub, p⟩ := toNew w hw
    exact ⟨U, sub, p.rev sym⟩
  · subst w
    exact toNew v hv
  · obtain ⟨U, sub, p⟩ := link v hv w hw
    exact ⟨U, sub.trans (subset_insert ..), p⟩

theorem component [Fintype V] (sym : ∀ a b, E a b → E b a) (outside : x ∉ S) :
    ∃ T : Finset V, x ∈ T ∧ Disjoint T S ∧ Linked E T ∧
      ∀ u ∈ T, ∀ v ∉ S, E u v → v ∈ T := by
  classical
  let family := univ.filter (fun T => x ∈ T ∧ Disjoint T S ∧ Linked E T)
  have ne : family.Nonempty := by
    refine ⟨{x}, mem_filter.mpr ⟨mem_univ _, by simp, by simpa using outside, ?_⟩⟩
    intro v hv w hw
    rw [mem_singleton.mp hv, mem_singleton.mp hw]
    exact ⟨_, Subset.rfl, .one x⟩
  obtain ⟨T, ht, maximal⟩ := exists_max_image family card ne
  obtain ⟨_, hx, dj, link⟩ := mem_filter.mp ht
  refine ⟨T, hx, dj, link, ?_⟩
  intro u hu v hv e
  by_contra fresh
  have k := maximal (insert v T) (mem_filter.mpr ⟨mem_univ _, mem_insert_of_mem hx,
    disjoint_insert_left.mpr ⟨hv,dj⟩, link.enlarge sym hu e fresh⟩)
  rw [card_insert_of_notMem fresh] at k
  omega

/-- When the endpoints of a spanning path on S both see T, we can enlarge S. -/
theorem splice (sym : ∀ a b, E a b → E b a) (maximal : ∀ U, Loop E U → U.card ≤ S.card)
    (dj : Disjoint T S) (link : Linked E T) (p : Path E x y S)
    (hx : ∃ u ∈ T, E u x) (hy : ∃ v ∈ T, E v y) : False := by
  obtain ⟨u,hu,ex⟩ := hx
  obtain ⟨v,hv,ey⟩ := hy
  obtain ⟨U, sub, q⟩ := link v hv u hu
  have h := maximal (S ∪ U) ⟨x, u, p.join (sym _ _ ey) q (dj.symm.mono_right sub), ex⟩
  have hu' := (Classical.choose_spec q).last
  exact h.not_gt (card_lt_card ⟨subset_union_left, fun back =>
    disjoint_left.mp dj hu (back (mem_union_right _ hu'))⟩)

/-- Two distinct attachment edges a → b and c → d cannot have adjacent successors.
Reverse the b-to-c arc, traverse the chord b → d and the d-to-a arc, and close
through the component. -/
theorem Route.noChord (p : Route E x y S A) (e : E y x)
    (sym : ∀ a b, E a b → E b a) (maximal : ∀ U, Loop E U → U.card ≤ S.card)
    (dj : Disjoint T S) (link : Linked E T)
    (h : (a,b) ∈ Cyc x y A) (k : (c,d) ∈ Cyc x y A)
    (ha : ∃ u ∈ T, E u a) (hc : ∃ u ∈ T, E u c) (ne : b ≠ d) : ¬ E b d := by
  intro edge
  obtain ⟨B,q,sub⟩ := p.rotate e h
  have other := sub _ k (fun eq => ne (Prod.mk.inj eq.symm).2)
  obtain ⟨P,Q,L,R,left,right,sep,eq,_⟩ := q.cut other
  have path := Path.join (Path.rev ⟨L,left⟩ sym) edge ⟨R,right⟩ sep
  rw [← eq] at path
  exact splice sym maximal dj link path hc ha

def CutCondition (E : V → V → Prop) : Prop :=
  ∀ S D : Finset V, (∀ x ∈ S, ∀ y ∈ S, ¬ E x y) →
    D.card < S.card → ∀ c : V → Bool,
    (∀ x ∉ D, ∀ y ∉ D, E x y → c x = c y) →
    ∀ x ∉ D, ∀ y ∉ D, c x = c y

theorem longest_spans [Fintype V] (sym : ∀ a b, E a b → E b a) (irr : ∀ a, ¬ E a a)
    (cond : CutCondition E) (loopS : Loop E S) (maximal : ∀ U, Loop E U → U.card ≤ S.card)
    (outside : z ∉ S) : False := by
  classical
  obtain ⟨x,y,⟨A,p⟩,e⟩ := loopS
  obtain ⟨T, hz, dj, link, closed⟩ := component (E := E) sym outside
  let D := S.filter (fun a => ∃ u ∈ T, E u a)
  have next (a) : ∃ b, a ∈ S → (a,b) ∈ Cyc x y A := by
    by_cases ha : a ∈ S
    · rcases p.next ha with rfl | ⟨b,k⟩
      · exact ⟨x, fun _ => Set.mem_insert ..⟩
      exact ⟨b, fun _ => Set.mem_insert_of_mem _ k⟩
    exact ⟨x, fun h => (ha h).elim⟩
  choose f hf using next
  have edge (a) (ha : a ∈ D) := hf a (mem_filter.mp ha).1
  have seen (a) (ha : a ∈ D) : ∃ u ∈ T, E u a := (mem_filter.mp ha).2
  have interior (a) (ha : a ∈ D) : f a ∈ S := (p.cycEdge e (edge a ha)).2.1
  have avoid (a) (ha : a ∈ D) : ¬ ∃ u ∈ T, E u (f a) := by
    obtain ⟨_,q,_⟩ := p.rotate e (edge a ha)
    exact fun k => splice sym maximal dj link ⟨_,q⟩ k (seen a ha)
  let I := insert z (D.image f)
  have independent : ∀ u ∈ I, ∀ v ∈ I, ¬ E u v := by
    intro u hu v hv h
    rcases mem_insert.mp hu with eu | hu <;> rcases mem_insert.mp hv with ev | hv
    · subst u v
      exact irr z h
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
      exact avoid a ha ⟨z,hz,eu ▸ h⟩
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
      exact avoid a ha ⟨z,hz,sym _ _ (ev ▸ h)⟩
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hv
    exact p.noChord e sym maximal dj link (edge a ha) (edge c hc)
      (seen a ha) (seen c hc) (fun eq => irr _ (eq ▸ h)) h
  have small : D.card < I.card := by
    have inj : Set.InjOn f ↑D := by
      intro a ha c hc eq
      have k := edge a ha
      rw [eq] at k
      exact p.cycPred k (edge c hc)
    have fresh : z ∉ D.image f := by
      rintro h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact outside (interior a ha)
    unfold I
    rw [card_insert_of_notMem fresh, card_image_of_injOn inj]
    omega
  obtain ⟨a,ha,hao⟩ : ∃ a ∈ S, a ∉ D := by
    by_cases hx : x ∈ D
    · exact ⟨_, interior x hx, fun k => avoid x hx (seen _ k)⟩
    exact ⟨x,p.first,hx⟩
  let color := fun v => decide (v ∈ T)
  have survive (u) (hu : u ∈ T) (v) (hv : v ∉ D) (h : E u v) : v ∈ T := by
    apply closed u hu v _ h
    exact fun k => hv (mem_filter.mpr ⟨k,u,hu,h⟩)
  have edgeColor : ∀ u ∉ D, ∀ v ∉ D, E u v → color u = color v := by
    intro u hu v hv h
    have iff' : u ∈ T ↔ v ∈ T :=
      ⟨fun k => survive u k v hv h, fun k => survive v k u hu (sym _ _ h)⟩
    simp [color,iff']
  have outsideD : z ∉ D := fun k => outside (mem_filter.mp k).1
  have conflict := cond I D independent small color edgeColor z outsideD a hao
  simp [color,hz,disjoint_right.mp dj ha] at conflict

theorem Route.sequence (p : Route E x y S A) :
    ∃ l : List V, (x :: l).IsChain E ∧ (x :: l).getLast (by simp) = y ∧
      (x :: l).toFinset = S ∧ l.length + 1 = S.card := by
  induction p with
  | one => exact ⟨[], by simp⟩
  | @step x y z S A h fresh _ ih =>
    obtain ⟨l, chain, last, contents, len⟩ := ih
    refine ⟨y :: l, List.isChain_cons_cons.mpr ⟨h,chain⟩, ?_, ?_, ?_⟩
    · simpa using last
    · rw [List.toFinset_cons, contents]
    · rw [List.length_cons, len, card_insert_of_notMem fresh]

theorem enumerate {n : ℕ} {F : Fin (n+1) → Fin (n+1) → Prop} (p : Loop F univ) :
    ∃ σ : Equiv.Perm (Fin (n+1)), ∀ i, F (σ i) (σ (i+1)) := by
  obtain ⟨x,y,⟨A,p⟩,e⟩ := p
  obtain ⟨l, chain, last, contents, len⟩ := p.sequence
  let L := x :: l
  have sz : L.length = n+1 := by simpa [L] using len
  let f (i : Fin (n+1)) := L[i.val]'(by rw [sz]; exact i.isLt)
  have surj : Function.Surjective f := by
    intro a
    have ha : a ∈ L := List.mem_toFinset.mp (by rw [show L = x :: l from rfl, contents]; exact mem_univ _)
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp ha
    exact ⟨⟨i, by rwa [← sz]⟩,eq⟩
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨surj,rfl⟩), ?_⟩
  intro i
  change F (f i) (f (i + 1))
  rcases lt_or_eq_of_le (Fin.le_last i) with h | h
  · unfold f
    have k : i.val + 1 < L.length := by
      rw [sz]
      exact Nat.succ_lt_succ h
    simp only [Fin.val_add_one_of_lt h]
    exact List.isChain_iff_getElem.mp chain _ k
  · subst i
    rw [Fin.last_add_one]
    change L.getLast (by simp [L]) = y at last
    rw [List.getLast_eq_getElem] at last
    have eq : f (Fin.last n) = y := by
      unfold f
      simpa only [sz, Fin.val_last, Nat.add_sub_cancel] using last
    rw [eq]
    exact e

theorem spanning [Fintype V] (sym : ∀ a b, E a b → E b a) (irr : ∀ a, ¬ E a a)
    (cond : CutCondition E) (h : ∃ x y, E x y) : Loop E univ := by
  classical
  let family := univ.filter (Loop E)
  obtain ⟨x,y,e⟩ := h
  have ne : family.Nonempty := by
    have p := Path.push (Path.one x) e (by
      intro h
      exact irr x (mem_singleton.mp h ▸ e))
    exact ⟨_,mem_filter.mpr ⟨mem_univ _, x,y,p,sym _ _ e⟩⟩
  obtain ⟨S, hs, maximal⟩ := exists_max_image family card ne
  have hs' := (mem_filter.mp hs).2
  have eq : S = univ := by
    apply eq_univ_of_forall
    intro z
    by_contra hz
    exact longest_spans sym irr cond hs'
      (fun U k => maximal U (mem_filter.mpr ⟨mem_univ _, k⟩)) hz
  rwa [← eq]

end ChvatalErdos

open ChvatalErdos Finset

theorem OMA.solution : OMA.R_oeis_a229005_R2.H4 := by
  intro n hn E irr sym cond
  apply enumerate
  apply spanning sym irr cond
  by_contra none
  have independent : ∀ x ∈ (univ : Finset (Fin (n+1))), ∀ y ∈ univ, ¬ E x y :=
    fun x _ y _ h => none ⟨x,y,h⟩
  have h := cond univ ∅ independent (by simp) (fun i => decide (i = 0))
    (fun x hx y hy e => (none ⟨x,y,e⟩).elim) 0 (by simp) (Fin.last n) (by simp)
  have ne : Fin.last n ≠ 0 := by
    intro eq
    have k := congrArg Fin.val eq
    simp at k
    omega
  simp [ne] at h
