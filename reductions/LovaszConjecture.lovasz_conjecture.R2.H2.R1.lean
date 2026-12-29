import OMAReductions.R_LovaszConjecture_lovasz_conjecture_R2

-- Reduction LovaszConjecture.lovasz_conjecture.R2.H2.R1 of step LovaszConjecture.lovasz_conjecture.R2.H2
-- Credit: @dchaplinsky

namespace OMA.R_LovaszConjecture_lovasz_conjecture_R2_H2_R1

open SimpleGraph LovaszConjecture Finset

-- The two-colour formulation comes from the parent by @KOTATOYADA.
/-- Even components. The local condition holds for complete multipartite
components, and also whenever each vertex misses fewer than a quarter
of the vertices in its component, excluding itself. No transitivity is
needed for this cycle theorem. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G A B : SimpleGraph V),
    G.Connected →
    (∀ x y, G.Adj x y ↔ A.Adj x y ∨ B.Adj x y) →
    (∀ x y, A.Adj x y → ¬ B.Adj x y) →
    (∀ C : A.ConnectedComponent, Even (Nat.card C.supp)) →
    (∀ C : B.ConnectedComponent, Even (Nat.card C.supp)) →
    (∀ x : V,
    (∀ y z, A.Adj x y → A.Reachable x z → A.Adj x z ∨ A.Adj y z) ∨
    (∀ z, A.Reachable x z →
      4 * {v : V | A.Reachable z v ∧ v ≠ z ∧ ¬ A.Adj z v}.ncard <
      {v : V | A.Reachable z v}.ncard)) → (∀ x : V,
    (∀ y z, B.Adj x y → B.Reachable x z → B.Adj x z ∨ B.Adj y z) ∨
    (∀ z, B.Reachable x z →
      4 * {v : V | B.Reachable z v ∧ v ≠ z ∧ ¬ B.Adj z v}.ncard <
      {v : V | B.Reachable z v}.ncard)) →
    (∀ C : A.ConnectedComponent, HasHamiltonianPath C.toSimpleGraph) →
    (∀ C : B.ConnectedComponent, HasHamiltonianPath C.toSimpleGraph) →
    ∀ a : V, ∃ p : G.Walk a a, p.IsHamiltonianCycle

/-- After interchanging colours if needed, A has an odd component or
a component with both a non-dominating edge and a vertex missing at
least a quarter of the component. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G A B : SimpleGraph V),
    G.Connected → IsVertexTransitive G →
    (∀ K : SimpleGraph V, K ≤ G → K.Connected → IsVertexTransitive K → G ≤ K) →
    (∀ x y, G.Adj x y ↔ A.Adj x y ∨ B.Adj x y) →
    (∀ e : G ≃g G, ∀ x y, A.Adj (e x) (e y) ↔ A.Adj x y) →
    (∀ e : G ≃g G, ∀ x y, B.Adj (e x) (e y) ↔ B.Adj x y) →
    (∃ x y, A.Adj x y) → (∃ x y, B.Adj x y) →
    (∀ x y, A.Adj x y → ¬ B.Reachable x y) →
    (∀ x y, B.Adj x y → ¬ A.Reachable x y) →
    (∀ C : A.ConnectedComponent, HasHamiltonianPath C.toSimpleGraph) →
    (∀ C : B.ConnectedComponent, HasHamiltonianPath C.toSimpleGraph) →
    ((∃ C : A.ConnectedComponent, Odd (Nat.card C.supp)) ∨
      ∃ x y z u, A.Adj x y ∧ A.Reachable x z ∧ ¬ A.Adj x z ∧ ¬ A.Adj y z ∧
        A.Reachable x u ∧ {v : V | A.Reachable u v}.ncard ≤
          4 * {v : V | A.Reachable u v ∧ v ≠ u ∧ ¬ A.Adj u v}.ncard) →
    HasHamiltonianPath G

theorem pair143 {V : Type} [Fintype V] [DecidableEq V] (A : SimpleGraph V)
    (even : ∀ C : A.ConnectedComponent, Even (Nat.card C.supp))
    (paths : ∀ C : A.ConnectedComponent,
      ∃ (a b : C.supp) (p : C.toSimpleGraph.Walk a b), p.IsHamiltonian) :
    ∃ f : V → V, (Function.Involutive f ∧ ∀ w, A.Adj w (f w)) := by
  classical
  have pair (C : A.ConnectedComponent) :
      ∃ g : C.supp → C.supp, (Function.Involutive g ∧ ∀ w, C.toSimpleGraph.Adj w (g w)) := by
    obtain ⟨a,b,p,hp⟩ := paths C
    let e := hp.getVertEquiv
    have size : Even p.support.length := by
      rw [hp.length_support,← Nat.card_eq_fintype_card]
      exact even C
    obtain ⟨m,hm⟩ := size
    let sh (i : ℕ) := if i % 2 = 0 then i+1 else i-1
    have bound (i : Fin p.support.length) : sh i.val < p.support.length := by
      have := i.isLt
      unfold sh
      split <;> omega
    let swap (i : Fin p.support.length) : Fin p.support.length := ⟨sh i.val,bound i⟩
    have inv (i : Fin p.support.length) : swap (swap i) = i := by
      apply Fin.ext
      change sh (sh i.val) = i.val
      unfold sh
      split_ifs <;> omega
    have edge (i : Fin p.support.length) : C.toSimpleGraph.Adj (e i) (e (swap i)) := by
      change C.toSimpleGraph.Adj (p.getVert i.val) (p.getVert (sh i.val))
      have hi := i.isLt
      have hj := bound i
      have plen := p.length_support
      unfold sh at hj ⊢
      split at hj <;> rename_i h
      · rw [if_pos h]
        exact p.adj_getVert_succ (by omega)
      · rw [if_neg h]
        have e' := p.adj_getVert_succ (i := i.val-1) (by omega)
        rw [show i.val-1+1 = i.val by omega] at e'
        exact e'.symm
    refine ⟨fun x => e (swap (e.symm x)),?_,?_⟩
    · intro x
      simp only [Equiv.symm_apply_apply,inv,Equiv.apply_symm_apply]
    · intro x
      simpa only [Equiv.apply_symm_apply] using edge (e.symm x)
  choose g hg using pair
  let f (x : V) := (g (A.connectedComponentMk x) ⟨x,rfl⟩).val
  have eq (C : A.ConnectedComponent) (x : C.supp) : f x.val = (g C x).val := by
    obtain ⟨x,hx⟩ := x
    rw [C.mem_supp_iff] at hx
    subst C
    rfl
  have twice (C : A.ConnectedComponent) (x : C.supp) : f (f x.val) = x.val := by
    rw [eq C x,eq C (g C x),(hg C).1 x]
  exact ⟨f,fun x => twice (A.connectedComponentMk x) ⟨x,rfl⟩,
    fun x => (hg (A.connectedComponentMk x)).2 ⟨x,rfl⟩⟩

theorem par143 {V : Type} [Fintype V] [DecidableEq V] (A B : SimpleGraph V) (f g : V → V) (hf : (Function.Involutive f ∧ ∀ w, A.Adj w (f w))) (hg : (Function.Involutive g ∧ ∀ w, B.Adj w (g w)))
    (x : V) (c : V → Bool) (hc : ∀ v, c (g v) = c v)
    (off : ∀ v, v ≠ x → v ≠ f x → c (f v) = c v) : c (f x) = c x := by
  -- Any set closed under a matching contains an even number of vertices.
  have even (S : Finset V) (G : SimpleGraph V) (h : V → V) (mh : (Function.Involutive h ∧ ∀ w, G.Adj w (h w)))
      (stable : ∀ v ∈ S, h v ∈ S) : (∑ _v ∈ S, (1 : ZMod 2)) = 0 :=
    sum_involution (fun v _ => h v) (fun _ _ => by decide)
      (fun v _ _ => (mh.2 v).ne') stable (fun v _ => mh.1 v)
  by_contra ne
  let S := univ.filter (fun v => c v = c x)
  have xs : x ∈ S := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have full : (∑ _v ∈ S, (1 : ZMod 2)) = 0 := by
    refine even S B g hg fun v hv => ?_
    exact mem_filter.mpr ⟨mem_univ _,(hc v).trans (mem_filter.mp hv).2⟩
  have rest : (∑ _v ∈ S.erase x, (1 : ZMod 2)) = 0 := by
    refine even (S.erase x) A f hf fun v hv => ?_
    obtain ⟨vx,vs⟩ := mem_erase.mp hv
    have eq := (mem_filter.mp vs).2
    have vf : v ≠ f x := by rintro rfl; exact ne eq
    have fx : f v ≠ x := fun e => vf ((hf.1 v).symm.trans (congrArg f e))
    exact mem_erase.mpr ⟨fx,mem_filter.mpr ⟨mem_univ _,(off v vx vf).trans eq⟩⟩
  rw [← sum_erase_add _ _ xs, rest, zero_add] at full
  exact one_ne_zero full

theorem flip143 {V : Type} [DecidableEq V] (A : SimpleGraph V) (f : V → V) (hf : (Function.Involutive f ∧ ∀ w, A.Adj w (f w))) (x y : V)
    (ne : x ≠ y) (other : f x ≠ y) (h : A.Adj x y) (k : A.Adj (f x) (f y)) :
    ∃ t, (Function.Involutive t ∧ ∀ w, A.Adj w (t w)) ∧ t x = y ∧ t y = x ∧ t (f x) = f y ∧ t (f y) = f x ∧
      ∀ v, v ≠ x → v ≠ f x → v ≠ y → v ≠ f y → t v = f v := by
  -- Conjugating the matching by this transposition reconnects just the two pairs.
  let s := Equiv.swap (f x) y
  let t := fun v => s (f (s v))
  have sx : s x = x := Equiv.swap_apply_of_ne_of_ne (hf.2 x).ne ne
  have sy : s y = f x := by unfold s; rw [Equiv.swap_apply_def,if_neg other.symm,if_pos rfl]
  have sfx : s (f x) = y := Equiv.swap_apply_left _ _
  have sfy : s (f y) = f y := Equiv.swap_apply_of_ne_of_ne k.ne' (hf.2 y).ne'
  have tx : t x = y := by unfold t; rw [sx,sfx]
  have ty : t y = x := by unfold t; rw [sy,hf.1 x,sx]
  have tfx : t (f x) = f y := by unfold t; rw [sfx,sfy]
  have tfy : t (f y) = f x := by unfold t; rw [sfy,hf.1 y,sy]
  have rest (v : V) (vx : v ≠ x) (vfx : v ≠ f x) (vy : v ≠ y) (vfy : v ≠ f y) :
      t v = f v := by
    have sv : s v = v := Equiv.swap_apply_of_ne_of_ne vfx vy
    unfold t
    rw [sv]
    exact Equiv.swap_apply_of_ne_of_ne (hf.1.injective.ne vx)
      (fun e => vfy ((hf.1 v).symm.trans (congrArg f e)))
  refine ⟨t,⟨?_,?_⟩,tx,ty,tfx,tfy,rest⟩
  · intro v
    have ss (u : V) : s (s u) = u := Equiv.swap_apply_self _ _ _
    unfold t
    rw [ss,hf.1,ss]
  · intro v
    by_cases vx : v = x
    · rw [vx,tx]; exact h
    by_cases vy : v = y
    · rw [vy,ty]; exact h.symm
    by_cases vfx : v = f x
    · rw [vfx,tfx]; exact k
    by_cases vfy : v = f y
    · rw [vfy,tfy]; exact k.symm
    rw [rest v vx vfx vy vfy]
    exact hf.2 v

lemma sym143 {V : Type} {f g : V → V} {x y : V} (h : (∀ label : V → Bool, (∀ vertex, label (f vertex) = label vertex) → (∀ vertex, label (g vertex) = label vertex) → label x = label y)) :
    (∀ label : V → Bool, (∀ vertex, label (f vertex) = label vertex) → (∀ vertex, label (g vertex) = label vertex) → label y = label x) := fun c a b => (h c a b).symm

lemma trans143 {V : Type} {f g : V → V} {x y z : V}
    (h : (∀ label : V → Bool, (∀ vertex, label (f vertex) = label vertex) → (∀ vertex, label (g vertex) = label vertex) → label x = label y)) (k : (∀ label : V → Bool, (∀ vertex, label (f vertex) = label vertex) → (∀ vertex, label (g vertex) = label vertex) → label y = label z)) :
    (∀ label : V → Bool, (∀ vertex, label (f vertex) = label vertex) → (∀ vertex, label (g vertex) = label vertex) → label x = label z) := fun c a b => (h c a b).trans (k c a b)

lemma step143 {V : Type} {f g : V → V} (x : V) : (∀ label : V → Bool, (∀ vertex, label (f vertex) = label vertex) → (∀ vertex, label (g vertex) = label vertex) → label (f x) = label x) :=
  fun _ a _ => a x

-- Within one old component, only one old edge can have changed colour.
lemma inside143 {V : Type} [Fintype V] [DecidableEq V] (A B : SimpleGraph V) (f g : V → V) (hf : (Function.Involutive f ∧ ∀ w, A.Adj w (f w))) (hg : (Function.Involutive g ∧ ∀ w, B.Adj w (g w)))
    (x y : V) (dis : ¬ (∀ label : V → Bool, (∀ vertex, label (f vertex) = label vertex) → (∀ vertex, label (g vertex) = label vertex) → label x = label y)) (c : V → Bool) (hc : ∀ v, c (g v) = c v)
    (off : ∀ v, v ≠ x → v ≠ f x → v ≠ y → v ≠ f y → c (f v) = c v) :
    c (f x) = c x := by
  classical
  let d := fun v => if (∀ label : V → Bool, (∀ vertex, label (f vertex) = label vertex) → (∀ vertex, label (g vertex) = label vertex) → label x = label v) then c v else false
  have eq {v w : V} (h : (∀ label : V → Bool, (∀ vertex, label (f vertex) = label vertex) → (∀ vertex, label (g vertex) = label vertex) → label v = label w)) : (∀ label : V → Bool, (∀ vertex, label (f vertex) = label vertex) → (∀ vertex, label (g vertex) = label vertex) → label x = label v) ↔ (∀ label : V → Bool, (∀ vertex, label (f vertex) = label vertex) → (∀ vertex, label (g vertex) = label vertex) → label x = label w) :=
    ⟨fun a => trans143 a h,fun a => trans143 a (sym143 h)⟩
  have agree (v : V) : d (g v) = d v := by
    have e : (∀ label : V → Bool, (∀ vertex, label (f vertex) = label vertex) → (∀ vertex, label (g vertex) = label vertex) → label (g v) = label v) := fun _ _ b => b v
    simp only [d,eq e,hc]
  have atx := par143 A B f g hf hg x d agree (by
    intro v h1 h2
    simp only [d,eq (step143 v)]
    by_cases same : (∀ label : V → Bool, (∀ vertex, label (f vertex) = label vertex) → (∀ vertex, label (g vertex) = label vertex) → label x = label v)
    · have h3 : v ≠ y := by rintro rfl; exact dis same
      have h4 : v ≠ f y := by
        intro e
        rw [e] at same
        exact dis (trans143 same (step143 y))
      rw [off v h1 h2 h3 h4]
    · simp [same])
  have xx : (∀ label : V → Bool, (∀ vertex, label (f vertex) = label vertex) → (∀ vertex, label (g vertex) = label vertex) → label x = label x) := fun _ _ _ => rfl
  simpa only [d,if_pos (sym143 (step143 x)),if_pos xx] using atx

theorem enlarge143 {V : Type} [Fintype V] [DecidableEq V] (A B : SimpleGraph V) (f g : V → V) (hf : (Function.Involutive f ∧ ∀ w, A.Adj w (f w)))
    (hg : (Function.Involutive g ∧ ∀ w, B.Adj w (g w))) (x y : V) (dis : ¬ (∀ label : V → Bool, (∀ vertex, label (f vertex) = label vertex) → (∀ vertex, label (g vertex) = label vertex) → label x = label y))
    (h : A.Adj x y) (k : A.Adj (f x) (f y)) :
    ∃ t, (Function.Involutive t ∧ ∀ w, A.Adj w (t w)) ∧
      {p : V × V | (∀ label : V → Bool, (∀ vertex, label (f vertex) = label vertex) → (∀ vertex, label (g vertex) = label vertex) → label p.1 = label p.2)}.ncard <
      {p : V × V | (∀ label : V → Bool, (∀ vertex, label (t vertex) = label vertex) → (∀ vertex, label (g vertex) = label vertex) → label p.1 = label p.2)}.ncard := by
  have other : f x ≠ y := by
    intro e
    rw [← e] at dis
    exact dis (sym143 (step143 x))
  obtain ⟨t,mt,tx,ty,tx',ty',off⟩ := flip143 A f hf x y h.ne other h k
  refine ⟨t,mt,Set.ncard_lt_ncard ?_ (Set.toFinite _)⟩
  constructor
  · intro p old c ht bg
    have he (v : V) (e1 : v ≠ x) (e2 : v ≠ f x) (e3 : v ≠ y) (e4 : v ≠ f y) :
        c (f v) = c v := by rw [← off v e1 e2 e3 e4,ht]
    have hx := inside143 A B f g hf hg x y dis c bg he
    have hy := inside143 A B f g hf hg y x (fun a => dis (sym143 a)) c bg
      (fun v i j u w => he v u w i j)
    apply old c _ bg
    intro v
    by_cases h1 : v = x
    · rw [h1,hx]
    by_cases h2 : v = f x
    · rw [h2,hf.1 x,hx]
    by_cases h3 : v = y
    · rw [h3,hy]
    by_cases h4 : v = f y
    · rw [h4,hf.1 y,hy]
    exact he v h1 h2 h3 h4
  · intro back
    apply dis
    apply back (show (x,y) ∈ {p : V × V | (∀ label : V → Bool, (∀ vertex, label (t vertex) = label vertex) → (∀ vertex, label (g vertex) = label vertex) → label p.1 = label p.2)} from ?_)
    intro c ht _
    exact (by simpa only [tx] using (ht x).symm : c x = c y)

lemma cover143 {V : Type} [Fintype V] (A : SimpleGraph V) (f : V → V) (hf : (Function.Involutive f ∧ ∀ w, A.Adj w (f w))) (x y : V)
    (r : A.Reachable x y)
    (dense : ∀ z, A.Reachable x z →
      4 * {v : V | A.Reachable z v ∧ v ≠ z ∧ ¬ A.Adj z v}.ncard <
      {v : V | A.Reachable z v}.ncard) :
    ∃ v, A.Reachable x v ∧ (v = x ∨ f v = x ∨ (A.Adj x v ∧ A.Adj (f x) (f v))) ∧
      (v = y ∨ f v = y ∨ (A.Adj y v ∧ A.Adj (f y) (f v))) := by
  let C := {v : V | A.Reachable x v}
  let S (z : V) := {v : V | A.Reachable z v ∧ v ≠ z ∧ ¬ A.Adj z v}
  let B (z : V) := S z ∪ (f ⁻¹' S (f z))
  have small (z : V) (hz : A.Reachable x z) : 4 * (S z).ncard < C.ncard := by
    have eq : {v : V | A.Reachable z v} = C :=
      Set.ext fun _ => ⟨fun h => hz.trans h, fun h => hz.symm.trans h⟩
    rw [← eq]
    exact dense z hz
  have bound (z : V) (hz : A.Reachable x z) : 2 * (B z).ncard < C.ncard := by
    have a := small z hz
    have b := small (f z) (hz.trans (hf.2 z).reachable)
    have pre : (f ⁻¹' S (f z)).ncard ≤ (S (f z)).ncard :=
      Set.ncard_le_ncard_of_injOn f (fun _ h => h) hf.1.injective.injOn
    have both : (B z).ncard ≤ (S z).ncard + (f ⁻¹' S (f z)).ncard :=
      Set.ncard_union_le _ _
    omega
  have total : (B x ∪ B y).ncard < C.ncard := by
    have bx := bound x .rfl
    have by' := bound y r
    have := Set.ncard_union_le (B x) (B y)
    omega
  obtain ⟨v, hv, out⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard total
  have ok (z : V) (hz : A.Reachable x z) (h : v ∉ B z) :
      v = z ∨ f v = z ∨ (A.Adj z v ∧ A.Adj (f z) (f v)) := by
    by_cases eq : v = z
    · exact Or.inl eq
    have reach : A.Reachable z v := hz.symm.trans hv
    refine Or.inr (Or.inr ⟨?_, ?_⟩)
    · exact Classical.byContradiction fun he => h (Or.inl ⟨reach, eq, he⟩)
    · have fr := ((hf.2 z).reachable.symm.trans reach).trans (hf.2 v).reachable
      exact Classical.byContradiction fun he => h (Or.inr ⟨fr, hf.1.injective.ne eq, he⟩)
  exact ⟨v, hv, ok x .rfl (fun h => out (Or.inl h)), ok y r (fun h => out (Or.inr h))⟩

theorem internal143 {V : Type} [Fintype V] [DecidableEq V] (A B : SimpleGraph V) (f g : V → V) (hf : (Function.Involutive f ∧ ∀ w, A.Adj w (f w))) (hg : (Function.Involutive g ∧ ∀ w, B.Adj w (g w)))
    (best : ∀ t, (Function.Involutive t ∧ ∀ w, A.Adj w (t w)) →
      {p : V × V | (∀ label : V → Bool, (∀ vertex, label (t vertex) = label vertex) → (∀ vertex, label (g vertex) = label vertex) → label p.1 = label p.2)}.ncard ≤
      {p : V × V | (∀ label : V → Bool, (∀ vertex, label (f vertex) = label vertex) → (∀ vertex, label (g vertex) = label vertex) → label p.1 = label p.2)}.ncard)
    (localA : (∀ x : V,
    (∀ y z, A.Adj x y → A.Reachable x z → A.Adj x z ∨ A.Adj y z) ∨
    (∀ z, A.Reachable x z →
      4 * {v : V | A.Reachable z v ∧ v ≠ z ∧ ¬ A.Adj z v}.ncard <
      {v : V | A.Reachable z v}.ncard))) (x y : V) (h : A.Adj x y) : (∀ label : V → Bool, (∀ vertex, label (f vertex) = label vertex) → (∀ vertex, label (g vertex) = label vertex) → label x = label y) := by
  have force (a b : V) (ab : A.Adj a b) (cd : A.Adj (f a) (f b)) : (∀ label : V → Bool, (∀ vertex, label (f vertex) = label vertex) → (∀ vertex, label (g vertex) = label vertex) → label a = label b) := by
    by_contra dis
    obtain ⟨t,mt,lt⟩ := enlarge143 A B f g hf hg a b dis ab cd
    exact lt.not_ge (best t mt)
  have link (a b : V)
      (m : b = a ∨ f b = a ∨ (A.Adj a b ∧ A.Adj (f a) (f b))) : (∀ label : V → Bool, (∀ vertex, label (f vertex) = label vertex) → (∀ vertex, label (g vertex) = label vertex) → label a = label b) := by
    rcases m with e|e|⟨u,v⟩
    · subst b
      exact fun _ _ _ => rfl
    · rw [← e]
      exact step143 b
    · exact force a b u v
  rcases localA x with ax|ax
  · rcases localA y with ay|ay
    · by_cases d : A.Adj (f x) (f y)
      · exact force x y h d
      have u := (ax (f x) (f y) (hf.2 x) (h.reachable.trans (hf.2 y).reachable)).resolve_right d
      have v := (ay (f y) (f x) (hf.2 y) (h.symm.reachable.trans (hf.2 x).reachable)).resolve_right
        (fun a => d a.symm)
      refine trans143 (force x (f y) u ?_) (step143 y)
      rw [hf.1 y]
      exact v.symm
    · obtain ⟨z,_,p,q⟩ := cover143 A f hf y x h.symm.reachable ay
      exact trans143 (link x z q) (sym143 (link y z p))
  · obtain ⟨z,_,p,q⟩ := cover143 A f hf x y h.reachable ax
    exact trans143 (link x z p) (sym143 (link y z q))

theorem global143 {V : Type} [Fintype V] [DecidableEq V] (G A B : SimpleGraph V) (con : G.Connected)
    (union : ∀ x y, G.Adj x y ↔ A.Adj x y ∨ B.Adj x y)
    (mA : ∃ f, (Function.Involutive f ∧ ∀ w, A.Adj w (f w))) (mB : ∃ g, (Function.Involutive g ∧ ∀ w, B.Adj w (g w)))
    (localA : (∀ x : V,
    (∀ y z, A.Adj x y → A.Reachable x z → A.Adj x z ∨ A.Adj y z) ∨
    (∀ z, A.Reachable x z →
      4 * {v : V | A.Reachable z v ∧ v ≠ z ∧ ¬ A.Adj z v}.ncard <
      {v : V | A.Reachable z v}.ncard))) (localB : (∀ x : V,
    (∀ y z, B.Adj x y → B.Reachable x z → B.Adj x z ∨ B.Adj y z) ∨
    (∀ z, B.Reachable x z →
      4 * {v : V | B.Reachable z v ∧ v ≠ z ∧ ¬ B.Adj z v}.ncard <
      {v : V | B.Reachable z v}.ncard))) :
    ∃ f g, (Function.Involutive f ∧ ∀ w, A.Adj w (f w)) ∧ (Function.Involutive g ∧ ∀ w, B.Adj w (g w)) ∧ ∀ x y, (∀ label : V → Bool, (∀ vertex, label (f vertex) = label vertex) → (∀ vertex, label (g vertex) = label vertex) → label x = label y) := by
  classical
  let S := {p : (V → V) × (V → V) | (Function.Involutive p.1 ∧ ∀ w, A.Adj w (p.1 w)) ∧ (Function.Involutive p.2 ∧ ∀ w, B.Adj w (p.2 w))}
  let size := fun f g : V → V => {p : V × V | (∀ label : V → Bool, (∀ vertex, label (f vertex) = label vertex) → (∀ vertex, label (g vertex) = label vertex) → label p.1 = label p.2)}.ncard
  obtain ⟨u,hu⟩ := mA
  obtain ⟨v,hv⟩ := mB
  have ne : S.Nonempty := ⟨(u,v),hu,hv⟩
  obtain ⟨⟨f,g⟩,⟨hf,hg⟩,best⟩ := Set.exists_max_image S (fun p => size p.1 p.2) (Set.toFinite _) ne
  have rot (a b : V → V) (x y : V) : (∀ label : V → Bool, (∀ vertex, label (a vertex) = label vertex) → (∀ vertex, label (b vertex) = label vertex) → label x = label y) ↔ (∀ label : V → Bool, (∀ vertex, label (b vertex) = label vertex) → (∀ vertex, label (a vertex) = label vertex) → label x = label y) :=
    ⟨fun h c j i => h c i j, fun h c j i => h c i j⟩
  have rev (a b : V → V) : size a b = size b a := by
    unfold size
    congr 1
    ext z
    exact rot a b z.1 z.2
  have Astep := internal143 A B f g hf hg
    (fun t ht => best (t,g) ⟨ht,hg⟩) localA
  have Bstep := internal143 B A g f hg hf (by
    intro t ht
    change size t f ≤ size g f
    rw [rev t f,rev g f]
    exact best (f,t) ⟨hf,ht⟩) localB
  have walk (a b : V) (p : G.Walk a b) : (∀ label : V → Bool, (∀ vertex, label (f vertex) = label vertex) → (∀ vertex, label (g vertex) = label vertex) → label a = label b) := by
    induction p with
    | nil => exact fun _ _ _ => rfl
    | cons h _ ih =>
      refine trans143 ?_ ih
      rcases (union _ _).mp h with d|d
      · exact Astep _ _ d
      · exact (rot _ _ _ _).mpr (Bstep _ _ d)
  exact ⟨f,g,hf,hg,fun x y => (con x y).elim (walk x y)⟩

theorem cycle143 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (a : V) (f g : V → V) (hf : (Function.Involutive f ∧ ∀ w, G.Adj w (f w)))
    (hg : (Function.Involutive g ∧ ∀ w, G.Adj w (g w))) (diff : ∀ x, f x ≠ g x) (jc : ∀ x y, (∀ label : V → Bool, (∀ vertex, label (f vertex) = label vertex) → (∀ vertex, label (g vertex) = label vertex) → label x = label y)) :
    ∃ p : G.Walk a a, p.IsHamiltonianCycle := by
  classical
  let H : SimpleGraph V := {
    Adj := fun x y => y = f x ∨ y = g x
    symm := by
      constructor
      intro x y he
      rcases he with rfl | rfl
      · exact Or.inl (hf.1 x).symm
      · exact Or.inr (hg.1 x).symm
    loopless := by
      constructor
      intro x he
      exact he.elim (hf.2 x).ne (hg.2 x).ne }
  have le : H ≤ G := by
    intro x y he
    rcases he with rfl | rfl
    · exact hf.2 x
    · exact hg.2 x
  have two : H.IsCycles := by
    intro x _
    have nbr : H.neighborSet x = {f x, g x} := by
      ext y
      rfl
    rw [nbr, Set.ncard_pair (diff x)]
  let C := H.connectedComponentMk a
  let c : V → Bool := fun x => decide (x ∈ C.supp)
  have cf (x : V) : c (f x) = c x :=
    decide_eq_decide.mpr (C.mem_supp_congr_adj (show H.Adj x (f x) from Or.inl rfl)).symm
  have cg (x : V) : c (g x) = c x :=
    decide_eq_decide.mpr (C.mem_supp_congr_adj (show H.Adj x (g x) from Or.inr rfl)).symm
  have ha : a ∈ C.supp := rfl
  have all (x : V) : x ∈ C.supp :=
    (decide_eq_decide.mp (jc x a c cf cg)).mpr ha
  obtain ⟨p, hp, verts⟩ :=
    two.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp ha ⟨f a, Or.inl rfl⟩
  have ham : p.IsHamiltonianCycle := by
    refine ⟨hp, hp.isPath_tail.isHamiltonian_of_mem ?_⟩
    intro x
    have mem : x ∈ p.support := p.mem_verts_toSubgraph.mp (verts.symm ▸ all x)
    rw [p.support_tail_of_not_nil hp.not_nil]
    rcases p.mem_support_iff.mp mem with rfl | h
    · exact p.end_mem_tail_support hp.not_nil
    · exact h
  exact ⟨p.map (.ofLE le), ham.map Function.bijective_id⟩

theorem assemble143 {V : Type} [Fintype V] [DecidableEq V] (G A B : SimpleGraph V) (con : G.Connected)
    (union : ∀ x y, G.Adj x y ↔ A.Adj x y ∨ B.Adj x y)
    (dis : ∀ x y, A.Adj x y → ¬ B.Adj x y)
    (mA : ∃ f, (Function.Involutive f ∧ ∀ w, A.Adj w (f w))) (mB : ∃ g, (Function.Involutive g ∧ ∀ w, B.Adj w (g w)))
    (localA : (∀ x : V,
    (∀ y z, A.Adj x y → A.Reachable x z → A.Adj x z ∨ A.Adj y z) ∨
    (∀ z, A.Reachable x z →
      4 * {v : V | A.Reachable z v ∧ v ≠ z ∧ ¬ A.Adj z v}.ncard <
      {v : V | A.Reachable z v}.ncard))) (localB : (∀ x : V,
    (∀ y z, B.Adj x y → B.Reachable x z → B.Adj x z ∨ B.Adj y z) ∨
    (∀ z, B.Reachable x z →
      4 * {v : V | B.Reachable z v ∧ v ≠ z ∧ ¬ B.Adj z v}.ncard <
      {v : V | B.Reachable z v}.ncard))) (a : V) :
    ∃ p : G.Walk a a, p.IsHamiltonianCycle := by
  obtain ⟨f,g,hf,hg,conn⟩ := global143 G A B con union mA mB localA localB
  have sm (x : V) : f x ≠ g x := by
    intro eq
    exact dis x _ (hf.2 x) (eq.symm ▸ hg.2 x)
  exact cycle143 G a f g ⟨hf.1,fun x => (union _ _).mpr (Or.inl (hf.2 x))⟩
    ⟨hg.1,fun x => (union _ _).mpr (Or.inr (hg.2 x))⟩ sm conn

theorem full143 {V : Type} [Fintype V] [DecidableEq V] (G A B : SimpleGraph V) (con : G.Connected)
    (union : ∀ x y, G.Adj x y ↔ A.Adj x y ∨ B.Adj x y)
    (dis : ∀ x y, A.Adj x y → ¬ B.Adj x y)
    (eA : ∀ C : A.ConnectedComponent, Even (Nat.card C.supp))
    (eB : ∀ C : B.ConnectedComponent, Even (Nat.card C.supp))
    (localA : (∀ x : V,
    (∀ y z, A.Adj x y → A.Reachable x z → A.Adj x z ∨ A.Adj y z) ∨
    (∀ z, A.Reachable x z →
      4 * {v : V | A.Reachable z v ∧ v ≠ z ∧ ¬ A.Adj z v}.ncard <
      {v : V | A.Reachable z v}.ncard))) (localB : (∀ x : V,
    (∀ y z, B.Adj x y → B.Reachable x z → B.Adj x z ∨ B.Adj y z) ∨
    (∀ z, B.Reachable x z →
      4 * {v : V | B.Reachable z v ∧ v ≠ z ∧ ¬ B.Adj z v}.ncard <
      {v : V | B.Reachable z v}.ncard)))
    (pA : ∀ C : A.ConnectedComponent, ∃ (a b : C.supp) (p : C.toSimpleGraph.Walk a b), p.IsHamiltonian)
    (pB : ∀ C : B.ConnectedComponent, ∃ (a b : C.supp) (p : C.toSimpleGraph.Walk a b), p.IsHamiltonian)
    (a : V) : ∃ p : G.Walk a a, p.IsHamiltonianCycle :=
  assemble143 G A B con union dis (pair143 A eA pA) (pair143 B eB pB) localA localB a

theorem done143 : H1 := by
  intro V ft de G A B
  exact full143 G A B

theorem main : H1 → H2 → OMA.R_LovaszConjecture_lovasz_conjecture_R2.H2 := by
  intro h1 h2 V ft de G A B con tr mn ab invA invB ha hb da db pa pb
  have good (K : SimpleGraph V)
      (bad : ((∃ C : K.ConnectedComponent, Odd (Nat.card C.supp)) ∨
      ∃ x y z u, K.Adj x y ∧ K.Reachable x z ∧ ¬ K.Adj x z ∧ ¬ K.Adj y z ∧
        K.Reachable x u ∧ {v : V | K.Reachable u v}.ncard ≤
          4 * {v : V | K.Reachable u v ∧ v ≠ u ∧ ¬ K.Adj u v}.ncard) → HasHamiltonianPath G) :
      HasHamiltonianPath G ∨
        (∀ C : K.ConnectedComponent, Even (Nat.card C.supp)) ∧ (∀ x : V,
    (∀ y z, K.Adj x y → K.Reachable x z → K.Adj x z ∨ K.Adj y z) ∨
    (∀ z, K.Reachable x z →
      4 * {v : V | K.Reachable z v ∧ v ≠ z ∧ ¬ K.Adj z v}.ncard <
      {v : V | K.Reachable z v}.ncard)) := by
    by_cases h : HasHamiltonianPath G
    · exact Or.inl h
    right
    constructor
    · intro C
      by_contra no
      exact h (bad (Or.inl ⟨C,Nat.not_even_iff_odd.mp no⟩))
    · intro x
      by_contra! no
      obtain ⟨⟨y,z,adj,rz,nx,ny⟩,⟨u,ru,ge⟩⟩ := no
      exact h (bad (Or.inr ⟨x,y,z,u,adj,rz,nx,ny,ru,ge⟩))
  rcases good A (h2 G A B con tr mn ab invA invB ha hb da db pa pb) with win|⟨ea,ra⟩
  · exact win
  have ba (x y : V) : G.Adj x y ↔ B.Adj x y ∨ A.Adj x y := (ab x y).trans or_comm
  rcases good B (h2 G B A con tr mn ba invB invA hb ha db da pb pa) with win|⟨eb,rb⟩
  · exact win
  obtain ⟨a,_,_⟩ := ha
  obtain ⟨p,hp⟩ := h1 G A B con ab (fun x y h k => da x y h k.reachable) ea eb ra rb pa pb a
  exact ⟨_, a, p.tail, hp.isHamiltonian_tail⟩

end OMA.R_LovaszConjecture_lovasz_conjecture_R2_H2_R1
