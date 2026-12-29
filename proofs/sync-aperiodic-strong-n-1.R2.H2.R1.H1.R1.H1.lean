import OMAReductions.R_sync_aperiodic_strong_n_1_R2_H2_R1_H1_R1

-- Step sync-aperiodic-strong-n-1.R2.H2.R1.H1.R1.H1
-- Credit: @JonRad2001
-- Related reductions: 353562 (components) and 398260 (reserve).

/-!
# A short reset from retractions onto pairs in one letter image

For one letter a, suppose every pair of distinct points of its image
can be fixed while any third point is sent to one of the two.
In a strongly connected aperiodic automaton this suffices for n - 1.

Pass to the quotient by a minimal nontrivial stable equivalence. Unless
a collapses each block, a pair in one block induces a partial order.
Its restriction to the letter image in each block is a chain. A count
of extremal points pays for lifting the quotient reset.

The last lemma derives the pair condition from the reserve in H1.
Neither a bound on fibres nor a pre-existing reset is needed.
-/

namespace ImagePair

open Finset OMA.S_sync_aperiodic_strong_n_1
variable {n k c : ℕ} {d : Aut n k}

lemma append_act (d : Aut n k) (v w : List (Fin k)) (x : Fin n) :
    act d (v ++ w) x = act d w (act d v x) := by simp [act]

def Stable (d : Aut n k) (E : Fin n → Fin n → Prop) : Prop :=
  ∀ b x y, E x y → E (d x b) (d y b)

def Atom (d : Aut n k) (E : Fin n → Fin n → Prop) : Prop :=
  Equivalence E ∧ Stable d E ∧ (∃ x y, E x y ∧ x ≠ y) ∧
  ∀ D : Fin n → Fin n → Prop, Equivalence D → Stable d D →
    (∀ x y, D x y → E x y) → (∃ x y, E x y ∧ ¬ D x y) → ∀ x y, D x y → x = y

def OnImage (d : Aut n k) (a : Fin k) (x : Fin n) : Prop := ∃ i, d i a = x

def Retracts (d : Aut n k) (a : Fin k) : Prop :=
  ∀ x y, OnImage d a x → OnImage d a y → x ≠ y →
    ∃ t, act d t x = x ∧ act d t y = y ∧ ∀ z, act d t z = x ∨ act d t z = y

def NoSwap (d : Aut n k) (a : Fin k) : Prop :=
  ∀ x y, OnImage d a x → OnImage d a y → ∀ t, act d t x = y → act d t y = x → x = y

lemma stable_act {R : Fin n → Fin n → Prop} (h : Stable d R)
    (w : List (Fin k)) {x y : Fin n} (e : R x y) : R (act d w x) (act d w y) := by
  induction w generalizing x y with
  | nil => exact e
  | cons b v ih => exact ih (h b x y e)

/-- A minimal nontrivial stable equivalence exists on at least two states. -/
theorem atom_exists (d : Aut n k) (hn : 2 ≤ n) : ∃ E, Atom d E := by
  classical
  let G (E : Fin n → Fin n → Prop) := univ.filter fun p : Fin n × Fin n => E p.1 p.2
  let A (E : Fin n → Fin n → Prop) :=
    Equivalence E ∧ Stable d E ∧ ∃ x y, E x y ∧ x ≠ y
  let P (j : ℕ) := ∃ E, A E ∧ (G E).card = j
  have someP : ∃ j, P j := by
    refine ⟨_, fun _ _ => True, ⟨⟨fun _ => trivial, fun _ => trivial,
      fun _ _ => trivial⟩, fun _ _ _ _ => trivial, ⟨0, by omega⟩,
      ⟨1, by omega⟩, trivial, ?_⟩, rfl⟩
    simp
  obtain ⟨E, ⟨he, se, ne⟩, count⟩ := Nat.find_spec someP
  refine ⟨E, he, se, ne, ?_⟩
  intro D hd sd sub diff x y hxy
  by_contra xy
  have inc : G D ⊆ G E := fun p hp =>
    mem_filter.mpr ⟨mem_univ _, sub _ _ (mem_filter.mp hp).2⟩
  have le : (G E).card ≤ (G D).card := by
    rw [count]
    exact Nat.find_min' someP ⟨D, ⟨hd, sd, x, y, hxy, xy⟩, rfl⟩
  obtain ⟨p, q, pe, pd⟩ := diff
  have h : (p,q) ∈ G E := mem_filter.mpr ⟨mem_univ _, pe⟩
  rw [← eq_of_subset_of_card_le inc le] at h
  exact pd (mem_filter.mp h).2

/-- Number the blocks using a strictly smaller state space. -/
theorem number_blocks {E : Fin n → Fin n → Prop} (he : Equivalence E)
    (ne : ∃ x y, E x y ∧ x ≠ y) :
    ∃ (c : ℕ) (π : Fin n → Fin c), c < n ∧ Function.Surjective π ∧
      ∀ x y, π x = π y ↔ E x y := by
  classical
  let B (x : Fin n) := univ.filter (E x)
  have iffB (x y) : B x = B y ↔ E x y := by
    constructor
    · intro e
      have hy : y ∈ B y := mem_filter.mpr ⟨mem_univ _, he.refl _⟩
      rw [← e] at hy
      exact (mem_filter.mp hy).2
    · intro e
      ext z
      simp only [B, mem_filter, mem_univ, true_and]
      exact ⟨he.trans (he.symm e), he.trans e⟩
  let C := univ.image B
  let π := fun x => C.equivFin ⟨B x, mem_image_of_mem B (mem_univ x)⟩
  refine ⟨C.card, π, ?_, ?_, ?_⟩
  · have le : C.card ≤ n := by simpa [C] using (card_image_le (s := univ) (f := B))
    apply lt_of_le_of_ne le
    intro eq
    have inj : Set.InjOn B (↑(univ : Finset (Fin n))) := card_image_iff.mp (by
      change C.card = _
      simpa using eq)
    obtain ⟨x, y, e, diff⟩ := ne
    exact diff (inj (mem_univ x) (mem_univ y) ((iffB x y).mpr e))
  · intro i
    obtain ⟨⟨b,hb⟩, hi⟩ := C.equivFin.surjective i
    obtain ⟨x, _, rfl⟩ := mem_image.mp hb
    exact ⟨x, hi⟩
  · intro x y
    exact ⟨fun h => (iffB _ _).mp (congrArg Subtype.val (C.equivFin.injective h)),
      fun h => congrArg C.equivFin (Subtype.ext ((iffB x y).mpr h))⟩

/-- A retraction lifts a swap in the quotient back to the original pair. -/
theorem quotient_pair (hs : Strong d) (a : Fin k) (rt : Retracts d a)
    (no : NoSwap d a) (π : Fin n → Fin c) (onto : Function.Surjective π)
    (hom : ∀ b x y, π x = π y → π (d x b) = π (d y b)) :
    ∃ e : Aut c k, Strong e ∧ Retracts e a ∧ NoSwap e a ∧
      ∀ w x, π (act d w x) = act e w (π x) := by
  classical
  choose r hr using onto
  let e : Aut c k := fun i b => π (d (r i) b)
  have step (x b) : π (d x b) = e (π x) b := hom b _ _ (hr (π x)).symm
  have run (w : List (Fin k)) (x) : π (act d w x) = act e w (π x) := by
    induction w generalizing x with
    | nil => rfl
    | cons b w ih =>
      change π (act d w (d x b)) = act e w (e (π x) b)
      rw [ih, step]
  have lift (i) (hi : OnImage e a i) : ∃ x, OnImage d a x ∧ π x = i := by
    obtain ⟨j, rfl⟩ := hi
    exact ⟨d (r j) a, ⟨r j, rfl⟩, rfl⟩
  refine ⟨e, ?_, ?_, ?_, run⟩
  · intro i j
    obtain ⟨w, hw⟩ := hs (r i) (r j)
    exact ⟨w, by rw [← hr i, ← run, hw, hr]⟩
  · intro i j hi hj diff
    obtain ⟨x, hx, rfl⟩ := lift i hi
    obtain ⟨y, hy, rfl⟩ := lift j hj
    obtain ⟨t, tx, ty, all⟩ := rt x y hx hy (fun eq => diff (congrArg π eq))
    refine ⟨t, by rw [← run, tx], by rw [← run, ty], ?_⟩
    intro z
    rw [← hr z, ← run]
    exact (all (r z)).imp (congrArg π) (congrArg π)
  · intro i j hi hj w wij wji
    by_contra diff
    obtain ⟨x, hx, rfl⟩ := lift i hi
    obtain ⟨y, hy, rfl⟩ := lift j hj
    obtain ⟨t, tx, ty, all⟩ := rt x y hx hy (fun eq => diff (congrArg π eq))
    apply diff
    apply congrArg π
    apply no x y hx hy (w ++ t)
    · rw [append_act]
      refine (all _).resolve_left (fun eq => diff ?_)
      rw [← eq, run, run, wij, ← run, ty]
    · rw [append_act]
      refine (all _).resolve_right (fun eq => diff ?_)
      rw [← eq, run, run, wji, ← run, tx]

/-- Minimality gives antisymmetry. The image of the chosen letter in each block is a chain. -/
theorem atom_order {E : Fin n → Fin n → Prop} (atom : Atom d E)
    (a : Fin k) (rt : Retracts d a) (no : NoSwap d a)
    (p q : Fin n) (hp : OnImage d a p) (hq : OnImage d a q)
    (pq : E p q) (ne : p ≠ q) :
    ∃ R : Fin n → Fin n → Prop,
      (∀ x, R x x) ∧ (∀ x y, R x y → R y x → x = y) ∧
      (∀ x y z, R x y → R y z → R x z) ∧ Stable d R ∧
      (∀ x y, R x y → E x y) ∧
      ∀ x y, OnImage d a x → OnImage d a y → E x y → R x y ∨ R y x := by
  obtain ⟨he, se, _, minimal⟩ := atom
  let R (x y) := E x y ∧ ∀ w, act d w x = q → act d w y = p → False
  have rr (x) : R x x := ⟨he.refl _, fun _ g h => ne (h.symm.trans g)⟩
  have rp : R p q := ⟨pq, fun w u v => ne (no p q hp hq w u v)⟩
  have rq : ¬ R q p := fun h => h.2 [] rfl rfl
  have stable : Stable d R := by
    intro b x y h
    exact ⟨se b _ _ h.1, fun w f g => h.2 (b :: w) f g⟩
  have trans (x y z) (h : R x y) (g : R y z) : R x z := by
    refine ⟨he.trans h.1 g.1, ?_⟩
    intro w xq zp
    obtain ⟨t, tp, tq, all⟩ := rt p q hp hq ne
    rcases all (act d w y) with l | l
    · exact h.2 (w ++ t) (by rw [append_act, xq, tq]) (by rwa [append_act])
    · exact g.2 (w ++ t) (by rwa [append_act]) (by rw [append_act, zp, tp])
  have anti (x y) (h : R x y) (g : R y x) : x = y := by
    let D (i j) := R i j ∧ R j i
    have eqv : Equivalence D := ⟨fun _ => ⟨rr _, rr _⟩, fun f => ⟨f.2, f.1⟩,
      fun f u => ⟨trans _ _ _ f.1 u.1, trans _ _ _ u.2 f.2⟩⟩
    exact minimal D eqv (fun b i j f => ⟨stable b i j f.1, stable b j i f.2⟩)
      (fun _ _ f => f.1.1) ⟨p,q,pq,fun f => rq f.2⟩ x y ⟨h,g⟩
  refine ⟨R, rr, anti, trans, stable, fun _ _ e => e.1, ?_⟩
  intro x y hx hy e
  by_cases same : x = y
  · subst y
    exact .inl (rr _)
  obtain ⟨t, tx, ty, all⟩ := rt x y hx hy same
  let D (i j) := E i j ∧ ∀ v, act d t (act d v i) = act d t (act d v j)
  have de : Equivalence D := ⟨fun i => ⟨he.refl i, fun _ => rfl⟩,
    fun f => ⟨he.symm f.1, fun v => (f.2 v).symm⟩,
    fun f g => ⟨he.trans f.1 g.1, fun v => (f.2 v).trans (g.2 v)⟩⟩
  have ds : Stable d D := fun b i j f => ⟨se b i j f.1, fun v => f.2 (b :: v)⟩
  have nxy : ¬ D x y := fun h => same (tx.symm.trans ((h.2 []).trans ty))
  have sep : ∃ v, act d t (act d v p) ≠ act d t (act d v q) := by
    by_contra! h
    exact ne (minimal D de ds (fun _ _ f => f.1) ⟨x,y,e,nxy⟩ p q ⟨pq,h⟩)
  obtain ⟨v,hv⟩ := sep
  have h := stable_act stable t (stable_act stable v rp)
  rcases all (act d v p) with f | f <;> rcases all (act d v q) with g | g
  · exact (hv (f.trans g.symm)).elim
  · exact .inl (by rwa [f,g] at h)
  · exact .inr (by rwa [f,g] at h)
  · exact (hv (f.trans g.symm)).elim

/-- A shortest path to T visits distinct states outside T until the last step. -/
lemma route (hs : Strong d) (x : Fin n) (T : Finset (Fin n)) (ne : T.Nonempty) :
    ∃ w, w.length + T.card ≤ n ∧ act d w x ∈ T := by
  classical
  let P (j : ℕ) := ∃ w : List (Fin k), w.length = j ∧ act d w x ∈ T
  have someP : ∃ j, P j := by
    obtain ⟨y,hy⟩ := ne
    obtain ⟨w,hw⟩ := hs x y
    exact ⟨w.length,w,rfl,hw.symm ▸ hy⟩
  obtain ⟨w,len,last⟩ := Nat.find_spec someP
  have best (v : List (Fin k)) (h : act d v x ∈ T) : w.length ≤ v.length :=
    len ▸ Nat.find_min' someP ⟨v,rfl,h⟩
  let p := fun i : Fin w.length => act d (w.take i.val) x
  have outside (i : Fin w.length) : p i ∈ Tᶜ := by
    apply mem_compl.mpr
    intro hi
    have := best (w.take i.val) hi
    rw [List.length_take] at this
    omega
  have diff (i j : Fin w.length) (lt : i < j) (eq : p i = p j) : False := by
    have hit : act d (w.take i.val ++ w.drop j.val) x ∈ T := by
      rw [append_act, show act d (w.take i.val) x = act d (w.take j.val) x from eq,
        ← append_act, List.take_append_drop]
      exact last
    have := best _ hit
    rw [List.length_append, List.length_take, List.length_drop] at this
    omega
  let f : Fin w.length → {i // i ∈ Tᶜ} := fun i => ⟨p i, outside i⟩
  have inj : Function.Injective f := by
    intro i j h
    have e : p i = p j := congrArg Subtype.val h
    rcases lt_trichotomy i j with l | l | l
    · exact (diff i j l e).elim
    · exact l
    · exact (diff j i l e.symm).elim
  have h := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin, Fintype.card_coe, card_compl, Fintype.card_fin] at h
  have cap := card_le_univ T
  rw [Fintype.card_fin] at cap
  exact ⟨w, by omega, last⟩

/-- Find a maximal element above a prescribed point. -/
lemma extremum (R : Fin n → Fin n → Prop) (rr : ∀ x, R x x)
    (anti : ∀ x y, R x y → R y x → x = y) (tr : ∀ x y z, R x y → R y z → R x z)
    (P : Fin n → Prop) (x) (hx : P x) :
    ∃ y, P y ∧ R x y ∧ ∀ z, P z → R y z → z = y := by
  classical
  let A := univ.filter fun z => P z ∧ R x z
  let L (i) := univ.filter fun j => R j i
  obtain ⟨y,hy,large⟩ := exists_max_image A (fun i => (L i).card)
    ⟨x,mem_filter.mpr ⟨mem_univ _,hx,rr x⟩⟩
  obtain ⟨py,le⟩ := (mem_filter.mp hy).2
  refine ⟨y,py,le,?_⟩
  intro z pz yz
  have hz : z ∈ A := mem_filter.mpr ⟨mem_univ _,pz,tr _ _ _ le yz⟩
  have sub : L y ⊆ L z := fun i hi =>
    mem_filter.mpr ⟨mem_univ _,tr _ _ _ (mem_filter.mp hi).2 yz⟩
  have zz : z ∈ L z := mem_filter.mpr ⟨mem_univ _,rr z⟩
  rw [← eq_of_subset_of_card_le sub (large z hz)] at zz
  exact anti _ _ (mem_filter.mp zz).2 yz

/-- Every block contains an extremal point. Equality forces a greatest element in every block. -/
lemma extrema_count (π : Fin n → Fin c) (onto : Function.Surjective π)
    (R : Fin n → Fin n → Prop) (rr : ∀ x, R x x)
    (anti : ∀ x y, R x y → R y x → x = y) (tr : ∀ x y z, R x y → R y z → R x z)
    (same : ∀ x y, R x y → π x = π y) :
    ∃ T : Finset (Fin n), c ≤ T.card ∧ (∀ t ∈ T, ∀ y, R t y → y = t) ∧
      (T.card ≤ c → ∀ i, ∃ t, ∀ x, π x = i → R x t) := by
  classical
  let T := univ.filter fun t => ∀ y, R t y → y = t
  have above (x) : ∃ t ∈ T, R x t := by
    obtain ⟨t,_,le,hi⟩ := extremum R rr anti tr (fun _ => True) x trivial
    exact ⟨t, mem_filter.mpr ⟨mem_univ _, fun y => hi y trivial⟩, le⟩
  have all : T.image π = univ := by
    apply eq_univ_of_forall
    intro i
    obtain ⟨x,rfl⟩ := onto i
    obtain ⟨t,ht,xt⟩ := above x
    exact mem_image.mpr ⟨t,ht,(same _ _ xt).symm⟩
  have count : (T.image π).card = c := by rw [all,card_univ,Fintype.card_fin]
  have bound : c ≤ T.card := count ▸ card_image_le
  refine ⟨T, bound, fun _ h => (mem_filter.mp h).2, ?_⟩
  intro small i
  have inj : Set.InjOn π (↑T) := card_image_iff.mp (count.trans (le_antisymm bound small))
  obtain ⟨t,ht,pi⟩ := mem_image.mp (show i ∈ T.image π by rw [all]; exact mem_univ _)
  refine ⟨t, ?_⟩
  intro x hx
  obtain ⟨u,hu,xu⟩ := above x
  rwa [← inj hu ht ((same _ _ xu).symm.trans (hx.trans pi.symm))]

/-- Lift a quotient reset using the order on each block. -/
theorem finish_order (hs : Strong d) (π : Fin n → Fin c) (onto : Function.Surjective π)
    (hom : ∀ b x y, π x = π y → π (d x b) = π (d y b))
    (u : List (Fin k)) (i : Fin c) (cost : u.length ≤ c - 1)
    (one : ∀ x, π (act d u x) = i)
    (R : Fin n → Fin n → Prop) (rr : ∀ x, R x x)
    (anti : ∀ x y, R x y → R y x → x = y) (tr : ∀ x y z, R x y → R y z → R x z)
    (stable : Stable d R) (same : ∀ x y, R x y → π x = π y)
    (a : Fin k) (chain : ∀ x y, OnImage d a x → OnImage d a y →
        π x = π y → R x y ∨ R y x) :
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧ Reset d w := by
  classical
  have hc : 0 < c := Fin.pos i
  let rev (x y) := R y x
  have ra (x y) (h : rev x y) (g : rev y x) : x = y := anti _ _ g h
  have rt (x y z) (h : rev x y) (g : rev y z) : rev x z := tr _ _ _ g h
  obtain ⟨T,num,maximal,top⟩ := extrema_count π onto R rr anti tr same
  by_cases small : T.card ≤ c
  · obtain ⟨g,good⟩ := top small i
    obtain ⟨S,lower,minimal,_⟩ := extrema_count π onto rev rr ra rt
      (fun x y h => (same y x h).symm)
    obtain ⟨v,hv,hit⟩ := route hs g S (card_pos.mp (by omega))
    refine ⟨u ++ v, by rw [List.length_append]; omega, act d v g, ?_⟩
    intro x
    rw [append_act]
    exact minimal _ hit _ (stable_act stable v (good _ (one x)))
  obtain ⟨x,hx⟩ := onto i
  let P (y) := ∃ z, π z = i ∧ d z a = y
  obtain ⟨l,⟨z,hz,rfl⟩,_,minl⟩ := extremum rev rr ra rt P (d x a) ⟨x,hx,rfl⟩
  have below (t) (ht : π t = i) : R (d z a) (d t a) := by
    rcases chain _ _ ⟨z,rfl⟩ ⟨t,rfl⟩ (hom a z t (hz.trans ht.symm)) with h | h
    · exact h
    · rw [minl _ ⟨t,ht,rfl⟩ h]
      exact rr _
  obtain ⟨v,hv,hit⟩ := route hs (d z a) T (card_pos.mp (by omega))
  refine ⟨u ++ a :: v, by rw [List.length_append,List.length_cons]; omega, act d v (d z a), ?_⟩
  intro y
  rw [append_act]
  exact maximal _ hit _ (stable_act stable v (below _ (one y)))

/-- Only the retractions and absence of swaps on the letter image are needed. -/
theorem short_reset (d : Aut n k) (hn : 1 ≤ n) (hs : Strong d)
    (a : Fin k) (rt : Retracts d a) (no : NoSwap d a) :
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧ Reset d w := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n = 1
    · subst n
      refine ⟨[], by simp, ⟨0,by omega⟩, fun x => ?_⟩
      exact Subsingleton.elim _ _
    obtain ⟨E,atom⟩ := atom_exists d (by omega)
    obtain ⟨c,π,less,onto,classes⟩ := number_blocks atom.1 atom.2.2.1
    have hom (b x y) (h : π x = π y) : π (d x b) = π (d y b) :=
      (classes _ _).mpr (atom.2.1 b _ _ ((classes _ _).mp h))
    obtain ⟨e,es,er,en,run⟩ := quotient_pair hs a rt no π onto hom
    have pos : 1 ≤ c := Fin.pos (π ⟨0,hn⟩)
    obtain ⟨u,cost,i,one⟩ := ih c less e pos es er en
    have landed (x) : π (act d u x) = i := (run u x).trans (one (π x))
    by_cases diff : ∃ x y, E x y ∧ d x a ≠ d y a
    · obtain ⟨x,y,hxy,ne⟩ := diff
      obtain ⟨R,rr,anti,tr,stable,sub,chain⟩ :=
        atom_order atom a rt no _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ (atom.2.1 a _ _ hxy) ne
      exact finish_order hs π onto hom u i cost landed R rr anti tr stable
        (fun _ _ h => (classes _ _).mpr (sub _ _ h)) a
        (fun x y hx hy g => chain x y hx hy ((classes _ _).mp g))
    push Not at diff
    obtain ⟨x,hx⟩ := onto i
    refine ⟨u ++ [a], by rw [List.length_append,List.length_singleton]; omega, d x a, ?_⟩
    intro y
    rw [append_act]
    exact diff _ _ ((classes _ _).mp ((landed y).trans hx.symm))

/-- Steering one point at a time gives a simultaneous retraction onto a pair. -/
def Steer (d : Aut n k) (a : Fin k) : Prop :=
  ∀ x y, OnImage d a x → OnImage d a y → x ≠ y → ∀ z,
    ∃ t, act d t x = x ∧ act d t y = y ∧ (act d t z = x ∨ act d t z = y)

theorem retract_of_steer (a : Fin k) (st : Steer d a) : Retracts d a := by
  classical
  intro x y hx hy ne
  have build (S : Finset (Fin n)) :
      ∃ t, act d t x = x ∧ act d t y = y ∧
        ∀ z ∈ S, act d t z = x ∨ act d t z = y := by
    induction S using Finset.induction_on with
    | empty => exact ⟨[],rfl,rfl,by simp⟩
    | @insert z S _ ih =>
      obtain ⟨v,vx,vy,ok⟩ := ih
      obtain ⟨t,tx,ty,hit⟩ := st x y hx hy ne (act d v z)
      refine ⟨v ++ t, by rw [append_act,vx,tx], by rw [append_act,vy,ty], ?_⟩
      intro i hi
      rw [append_act]
      rcases mem_insert.mp hi with rfl | old
      · exact hit
      · rcases ok i old with l | l
        · exact .inl (by rw [l,tx])
        · exact .inr (by rw [l,ty])
  obtain ⟨t,tx,ty,ok⟩ := build univ
  exact ⟨t,tx,ty,fun z => ok _ (mem_univ z)⟩

theorem no_swap (ha : Aperiodic d) (a : Fin k) : NoSwap d a := by
  intro x y _ _ w h g
  have back (j : ℕ) (e : (act d w)^[j] x = (act d w)^[j] y) : x = y := by
    induction j with
    | zero => exact e
    | succ j ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h, g] at e
      exact ih e.symm
  obtain ⟨j,hj⟩ := ha w
  have eq := congrFun hj x
  rw [Function.iterate_succ_apply,h] at eq
  exact back j eq

/-- The aperiodic case with one additional hypothesis. -/
theorem aperiodic_reset (d : Aut n k) (hn : 1 ≤ n) (hs : Strong d) (ha : Aperiodic d)
    (a : Fin k) (st : Steer d a) :
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧ Reset d w :=
  short_reset d hn hs a (retract_of_steer a st) (no_swap ha a)

/-- For an idempotent letter its image consists of its fixed points. -/
theorem fixed_pair_reset (d : Aut n k) (hn : 1 ≤ n) (hs : Strong d) (ha : Aperiodic d)
    (a : Fin k) (idem : ∀ x, d (d x a) a = d x a)
    (st : ∀ x y, d x a = x → d y a = y → x ≠ y → ∀ z,
      ∃ t, act d t x = x ∧ act d t y = y ∧ (act d t z = x ∨ act d t z = y)) :
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧ Reset d w := by
  apply aperiodic_reset d hn hs ha a
  rintro x y ⟨u,rfl⟩ ⟨v,rfl⟩
  exact st _ _ (idem u) (idem v)

variable {δ : Aut n k}

def CanSteer (δ : Aut n k) (a : Fin k) : Prop :=
  ∀ x y, δ x a = x → δ y a = y → ∀ t,
    ∃ w, act δ w x = x ∧ act δ w y = y ∧
      (act δ w t = x ∨ act δ w t = y)

lemma steer (a : Fin k)
    (reserve : ∀ S : Finset (Fin n), S.Nonempty → (∃ x, x ∉ S) →
      ∃ (x : Fin n) (b : Fin k), x ∉ S ∧ δ x b ∈ S ∧
        ∀ y ∈ S, (δ y a = y ∨ ∃ z ∉ S, ∃ c, δ z c = y) → δ y b = y) :
    CanSteer δ a := by
  classical
  intro x y fx fy t
  let P (u : Fin n) := ∃ w, act δ w x = x ∧ act δ w y = y ∧
    (act δ w u = x ∨ act δ w u = y)
  let S := univ.filter P
  have memS (u) : u ∈ S ↔ P u := by simp [S]
  have hx : x ∈ S := (memS x).mpr ⟨[], rfl, rfl, Or.inl rfl⟩
  have hy : y ∈ S := (memS y).mpr ⟨[], rfl, rfl, Or.inr rfl⟩
  change P t
  by_contra ht
  obtain ⟨u, b, hu, into, fix⟩ := reserve S ⟨x, hx⟩ ⟨t, fun h => ht ((memS t).mp h)⟩
  obtain ⟨w, wx, wy, hit⟩ := (memS _).mp into
  apply hu
  refine (memS u).mpr ⟨b :: w, ?_, ?_, hit⟩
  · change act δ w (δ x b) = x
    rwa [fix x hx (Or.inl fx)]
  · change act δ w (δ y b) = y
    rwa [fix y hy (Or.inl fy)]

end ImagePair

theorem OMA.solution : OMA.R_sync_aperiodic_strong_n_1_R2_H2_R1_H1_R1.H1 := by
  intro n k δ hn hs ha _ _ _ _ idem _ res _ _
  obtain ⟨a, h⟩ := res
  apply ImagePair.fixed_pair_reset δ hn hs ha a (idem a)
  intro x y hx hy _
  exact ImagePair.steer a h x y hx hy
