import OMAReductions.R_e_topp46_3d_orth_2bend_R1

-- Credit: @jaykobdetar
-- A classification of the high cost case, and a geometric problem
-- with exactly one blocked pair at the best vertex.

namespace OMA.R_e_topp46_3d_orth_2bend_R1_H2_R1

open SimpleGraph Finset OMA.S_e_topp46_3d_orth_2bend

/- The six-clique drawing theorem, including lower-degree inputs. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.maxDegree ≤ 6 →
    (∀ v, ∃ C : Finset (Fin n), v ∈ C ∧ C.card = 6 ∧
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y) →
    ∃ p r, Drawing G p r

/- If a vertex has neither a neighboring twin nor a K5, the local
pairing obstruction forces a whole K_{3,3,3} component. It suffices
that an auxiliary drawing retains edges away from the switch. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsRegularOfDegree 6 →
    (∀ v f, Function.Involutive f → (∀ x, f x ≠ x ↔ G.Adj v x) → ∃ x, G.Adj x (f x)) →
    (∃ v, ¬ ((∃ u, G.Adj v u ∧ ∀ x, G.Adj v x → x ≠ u → G.Adj u x) ∨
      ∃ a b c d, G.Adj v a ∧ G.Adj v b ∧ G.Adj v c ∧ G.Adj v d ∧
        G.Adj a b ∧ G.Adj a c ∧ G.Adj a d ∧ G.Adj b c ∧ G.Adj b d ∧ G.Adj c d)) →
    (∀ v f, Function.Involutive f → (∀ x, f x ≠ x ↔ G.Adj v x) →
      (univ.filter fun x => G.Adj x (f x)).card = 2 →
      ∀ u w a b, f u = w → G.Adj u w → G.Adj a b →
        u ≠ a → w ≠ b → ¬ G.Adj u a → ¬ G.Adj w b →
        ∃ F : SimpleGraph (Fin n),
          (∀ x y, x ≠ u → x ≠ w → x ≠ a → x ≠ b → G.Adj x y → F.Adj x y) ∧
          ∃ p r, Drawing F p r) →
    ∃ p r, Drawing G p r

/- This step is now restricted to the case of exactly one blocked pair.
A switch at that pair removes every block in the chosen pairing. Thus
each auxiliary drawing is of a graph with a smoothable vertex. -/
def H3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    7 < n → G.IsRegularOfDegree 6 →
    (∀ v, (∃ u, G.Adj v u ∧ ∀ x, G.Adj v x → x ≠ u → G.Adj u x) ∨
      ∃ a b c d, G.Adj v a ∧ G.Adj v b ∧ G.Adj v c ∧ G.Adj v d ∧
        G.Adj a b ∧ G.Adj a c ∧ G.Adj a d ∧ G.Adj b c ∧ G.Adj b d ∧ G.Adj c d) →
    (∃ v f, Function.Involutive f ∧ (∀ x, f x ≠ x ↔ G.Adj v x) ∧
      (univ.filter fun x => G.Adj x (f x)).card = 2) →
    (∀ v f, Function.Involutive f → (∀ x, f x ≠ x ↔ G.Adj v x) →
      ∃ x, G.Adj x (f x)) →
    (∀ v f, Function.Involutive f → (∀ x, f x ≠ x ↔ G.Adj v x) →
      (univ.filter fun x => G.Adj x (f x)).card = 2 →
      ∀ u w a b, f u = w → G.Adj u w → G.Adj a b →
        u ≠ a → w ≠ b → ¬ G.Adj u a → ¬ G.Adj w b →
        ∃ F : SimpleGraph (Fin n), (∀ i j, F.Adj i j ↔
          (G.Adj i j ∧ ¬ ((i = u ∧ j = w) ∨ (i = w ∧ j = u) ∨
                           (i = a ∧ j = b) ∨ (i = b ∧ j = a))) ∨
          (i = u ∧ j = a) ∨ (i = a ∧ j = u) ∨ (i = w ∧ j = b) ∨ (i = b ∧ j = w)) ∧
          (∀ x, f x ≠ x ↔ F.Adj v x) ∧ (∀ x, ¬ F.Adj x (f x)) ∧
          ∃ p r, Drawing F p r) →
    ∃ p r, Drawing G p r

/-- The counted endpoints come in pairs. In particular, a positive count
strictly below four is exactly two. -/
lemma small_cost {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {f : Fin n → Fin n} (inv : Function.Involutive f)
    (lo : 0 < (univ.filter fun x => G.Adj x (f x)).card)
    (hi : (univ.filter fun x => G.Adj x (f x)).card < 4) :
    (univ.filter fun x => G.Adj x (f x)).card = 2 := by
  let S := univ.filter (fun x => G.Adj x (f x))
  have mate (x) (hx : x ∈ S) : f x ∈ S := by
    apply mem_filter.mpr
    rw [inv x]
    exact ⟨mem_univ _,(mem_filter.mp hx).2.symm⟩
  obtain ⟨a,ha⟩ := card_pos.mp lo
  have ma := mate a ha
  have ne := (mem_filter.mp ha).2.ne
  have both : ({a,f a} : Finset (Fin n)) ⊆ S := by
    intro y hy
    rcases mem_insert.mp hy with rfl|h
    · exact ha
    · rw [mem_singleton] at h
      exact h.symm ▸ ma
  have rev : S ⊆ ({a,f a} : Finset (Fin n)) := by
    intro b hb
    by_contra out
    rw [mem_insert,mem_singleton] at out
    have mb := mate b hb
    have nb := (mem_filter.mp hb).2.ne
    have na : f b ≠ a := fun eq => out (.inr ((inv b).symm.trans (congrArg f eq)))
    have nf : f b ≠ f a := fun eq => out (.inl (inv.injective eq))
    have ba : b ≠ a := fun eq => out (.inl eq)
    have bf : b ≠ f a := fun eq => out (.inr eq)
    have sub : ({b,f b,a,f a} : Finset (Fin n)) ⊆ S := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      change a ∈ S at ha
      grind
    have bound := card_le_card sub
    have count : ({b,f b,a,f a} : Finset (Fin n)).card = 4 := by
      simp [nb,ba,bf,na,nf,ne]
    rw [count] at bound
    exact hi.not_ge bound
  exact (congrArg Finset.card (Subset.antisymm rev both)).trans (card_pair ne)

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/- Two disjoint missing edges extend to a pairing with at most one blocked pair. -/
set_option maxHeartbeats 800000 in
lemma two_gaps (reg : G.IsRegularOfDegree 6) (dense : (∀ v (f : Fin n → Fin n), Function.Involutive f →
    (∀ x, f x ≠ x ↔ G.Adj v x) →
    4 ≤ (univ.filter (fun x => G.Adj x (f x))).card))
    (v a b c d : Fin n) (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hd : G.Adj v d) (ab : a ≠ b) (cd : c ≠ d) (g : ¬ G.Adj a b) (h : ¬ G.Adj c d) :
    a = c ∨ a = d ∨ b = c ∨ b = d := by
  by_contra bad
  let S : Finset (Fin n) := {a,b,c,d}
  have size : S.card = 4 := by
    simp only [not_or] at bad
    simp [S, ab, cd, bad.1, bad.2.1, bad.2.2.1, bad.2.2.2]
  have sub : S ⊆ G.neighborFinset v := by
    intro x hx
    simp only [S, mem_insert, mem_singleton] at hx
    rw [mem_neighborFinset]
    grind
  have rest : (G.neighborFinset v \ S).card = 2 := by
    rw [card_sdiff_of_subset sub, size, card_neighborFinset_eq_degree, reg v]
  obtain ⟨p,q,ne,r⟩ := card_eq_two.mp rest
  have pn : p ∉ S := (mem_sdiff.mp (show p ∈ G.neighborFinset v \ S by rw [r]; simp)).2
  have qn : q ∉ S := (mem_sdiff.mp (show q ∈ G.neighborFinset v \ S by rw [r]; simp)).2
  have cover : G.neighborFinset v = {p,q} ∪ S := by rw [← r, sdiff_union_of_subset sub]
  let f := fun x => if x = a then b else if x = b then a else if x = c then d
    else if x = d then c else if x = p then q else if x = q then p else x
  simp only [S, mem_insert, mem_singleton] at pn qn
  have inv : Function.Involutive f := by
    intro x
    simp only [f]
    grind
  have mv (x) : f x ≠ x ↔ G.Adj v x := by
    rw [← mem_neighborFinset, cover]
    simp only [S, f, mem_union, mem_insert, mem_singleton]
    grind
  have sub' : (univ.filter (fun x => G.Adj x (f x))) ⊆ ({p,q} : Finset (Fin n)) := by
    intro x hx
    have z := (mem_filter.mp hx).2
    have gn : ¬ G.Adj b a := fun e => g e.symm
    have hn : ¬ G.Adj d c := fun e => h e.symm
    have xn := z.ne
    simp only [f] at z xn
    simp only [mem_insert, mem_singleton]
    grind
  have upper := card_le_card sub'
  rw [card_pair ne] at upper
  have lower := dense v f inv mv
  omega

/-- Three pairwise nonadjacent neighbors would force two disjoint gaps
at one of these neighbors, because its other two neighbors lie outside. -/
lemma no_triangle (reg : G.IsRegularOfDegree 6) (dense : (∀ v (f : Fin n → Fin n), Function.Involutive f →
    (∀ x, f x ≠ x ↔ G.Adj v x) →
    4 ≤ (univ.filter (fun x => G.Adj x (f x))).card))
    (v a b c : Fin n) (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (gab : ¬ G.Adj a b) (gac : ¬ G.Adj a c) (gbc : ¬ G.Adj b c) : False := by
  let S : Finset (Fin n) := {a,b,c}
  let T := G.neighborFinset v \ S
  let B := insert v (G.neighborFinset v)
  have size (x) : (G.neighborFinset x).card = 6 := reg x
  have sub : S ⊆ G.neighborFinset v := by
    intro x hx
    simp only [S, mem_insert, mem_singleton] at hx
    rw [mem_neighborFinset]
    grind
  have sT : T.card = 3 := by
    unfold T
    rw [card_sdiff_of_subset sub, size]
    simp [S, ab, ac, bc]
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨htv,hts⟩ := mem_sdiff.mp ht
  have vt := (G.mem_neighborFinset v t).mp htv
  simp only [S, mem_insert, mem_singleton] at hts
  have complete (x) (hx : x ∈ G.neighborFinset v) (nt : t ≠ x) : G.Adj t x := by
    have vx := (G.mem_neighborFinset v x).mp hx
    by_contra h
    have h₁ := two_gaps G reg dense v a b t x ha hb vt vx ab nt gab h
    have h₂ := two_gaps G reg dense v a c t x ha hc vt vx ac nt gac h
    have h₃ := two_gaps G reg dense v b c t x hb hc vt vx bc nt gbc h
    grind
  have ts : B.erase t = G.neighborFinset t := by
    have sb : B.card = 7 := by
      unfold B
      rw [card_insert_of_notMem, size]
      simp [mem_neighborFinset]
    refine eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨ne,hx⟩ := mem_erase.mp hx
      rw [mem_neighborFinset]
      rcases mem_insert.mp hx with rfl | e
      · exact vt.symm
      · exact complete x e ne.symm
    · rw [size, card_erase_of_mem (show t ∈ B from mem_insert_of_mem htv), sb]
  have small : G.neighborFinset a ∩ B ⊆ insert v T := by
    intro x hx
    obtain ⟨hx,h⟩ := mem_inter.mp hx
    have ax := (G.mem_neighborFinset a x).mp hx
    rcases mem_insert.mp h with h|h
    · exact mem_insert.mpr (.inl h)
    apply mem_insert_of_mem
    refine mem_sdiff.mpr ⟨h, ?_⟩
    simp only [S, mem_insert, mem_singleton]
    have ne := ax.ne
    grind
  have large : 1 < (G.neighborFinset a \ B).card := by
    have bnd := card_le_card small
    have bnd' := card_insert_le v T
    have sum := card_sdiff_add_card_inter (G.neighborFinset a) B
    rw [size] at sum
    omega
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp large
  obtain ⟨ha₁,hp⟩ := mem_sdiff.mp hp
  obtain ⟨ha₂,hq⟩ := mem_sdiff.mp hq
  have vp : ¬ G.Adj v p := fun e => hp (mem_insert_of_mem ((G.mem_neighborFinset v p).mpr e))
  have tq : ¬ G.Adj t q := by
    intro e
    have h := (G.mem_neighborFinset t q).mpr e
    rw [← ts] at h
    exact hq (mem_erase.mp h).2
  have tv : t ∈ B := mem_insert_of_mem htv
  have vv : v ∈ B := mem_insert_self _ _
  have va := complete a ((G.mem_neighborFinset v a).mpr ha) (by grind)
  have e := two_gaps G reg dense a v p t q ha.symm ((G.mem_neighborFinset a p).mp ha₁)
    va.symm ((G.mem_neighborFinset a q).mp ha₂) (by grind) (by grind) vp tq
  have vn := vt.ne
  grind

lemma near_clique (reg : G.IsRegularOfDegree 6) (dense : (∀ v (f : Fin n → Fin n), Function.Involutive f →
    (∀ x, f x ≠ x ↔ G.Adj v x) →
    4 ≤ (univ.filter (fun x => G.Adj x (f x))).card)) (v : Fin n) :
    ∃ z, G.Adj v z ∧ ∀ x y, G.Adj v x → G.Adj v y →
      x ≠ y → ¬ G.Adj x y → x = z ∨ y = z := by
  by_cases h : ∃ a b, G.Adj v a ∧ G.Adj v b ∧ a ≠ b ∧ ¬ G.Adj a b
  · obtain ⟨a,b,ha,hb,ab,g⟩ := h
    by_cases p : ∃ c, G.Adj v c ∧ b ≠ c ∧ a ≠ c ∧ ¬ G.Adj b c
    · obtain ⟨c,hc,bc,ac,g'⟩ := p
      have ac' : G.Adj a c := by
        by_contra e
        exact no_triangle G reg dense v a b c ha hb hc ab ac bc g e g'
      refine ⟨b,hb,?_⟩
      intro x y hx hy ne gap
      have e := two_gaps G reg dense v a b x y ha hb hx hy ab ne g gap
      have e' := two_gaps G reg dense v b c x y hb hc hx hy bc ne g' gap
      have ca := ac'.symm
      grind
    · refine ⟨a,ha,?_⟩
      intro x y hx hy ne gap
      have e := two_gaps G reg dense v a b x y ha hb hx hy ab ne g gap
      have gn : ¬ G.Adj y x := fun z => gap z.symm
      by_contra q
      rcases e with e|e|e|e
      · exact q (.inl e.symm)
      · exact q (.inr e.symm)
      · subst x; exact p ⟨y,hy,ne,fun z => q (.inr z.symm),gap⟩
      · subst y; exact p ⟨x,hx,ne.symm,fun z => q (.inl z.symm),gn⟩
  · obtain ⟨z,hz⟩ := (G.degree_pos_iff_exists_adj v).mp (by rw [reg v]; decide)
    exact ⟨z,hz,fun x y hx hy ne gap => (h ⟨x,y,hx,hy,ne,gap⟩).elim⟩

theorem covered_of_dense (reg : G.IsRegularOfDegree 6) (dense : (∀ v (f : Fin n → Fin n), Function.Involutive f →
    (∀ x, f x ≠ x ↔ G.Adj v x) →
    4 ≤ (univ.filter (fun x => G.Adj x (f x))).card)) : (∀ v, ∃ C : Finset (Fin n), v ∈ C ∧ C.card = 6 ∧
    ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y) := by
  intro v
  obtain ⟨z,hz,h⟩ := near_clique G reg dense v
  let C := (G.neighborFinset v).erase z
  refine ⟨insert v C,mem_insert_self _ _,?_,?_⟩
  · have hv : v ∉ C := by simp [C,mem_neighborFinset]
    rw [card_insert_of_notMem hv]
    exact (card_erase_add_one ((G.mem_neighborFinset v z).mpr hz)).trans (reg v)
  · intro x hx y hy ne
    simp only [C,mem_insert,mem_erase,mem_neighborFinset] at hx hy
    rcases hx with rfl | ⟨xn,hx⟩
    · rcases hy with rfl | ⟨_,hy⟩
      · exact (ne rfl).elim
      · exact hy
    rcases hy with rfl | ⟨yn,hy⟩
    · exact hx.symm
    by_contra gap
    exact (h x y hx hy ne gap).elim xn yn

theorem main : H1 → H2 → H3 → OMA.R_e_topp46_3d_orth_2bend_R1.H2 := by
  classical
  intro clique special one n G inst big reg k pos witness optimal drawings
  by_cases dense : 4 ≤ k
  · refine clique n G (G.maxDegree_le_of_forall_degree_le 6 (fun x => (reg x).le)) ?_
    apply covered_of_dense G reg
    exact fun v f inv mv => dense.trans (optimal v f inv mv)
  obtain ⟨v,f,inv,mv,cost⟩ := witness
  have exactTwo := small_cost G inv (by rwa [cost]) (by rw [cost];omega)
  have two : k = 2 := cost.symm.trans exactTwo
  rw [two] at optimal drawings
  have blocked : ∀ t g, Function.Involutive g → (∀ x, g x ≠ x ↔ G.Adj t x) →
      ∃ x, G.Adj x (g x) := by
    intro s g ig mg
    have p := optimal s g ig mg
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) p)
    exact ⟨x,(mem_filter.mp hx).2⟩
  by_cases structureAll : ∀ z, (∃ u, G.Adj z u ∧ ∀ x, G.Adj z x → x ≠ u → G.Adj u x) ∨
      ∃ a b c d, G.Adj z a ∧ G.Adj z b ∧ G.Adj z c ∧ G.Adj z d ∧
        G.Adj a b ∧ G.Adj a c ∧ G.Adj a d ∧ G.Adj b c ∧ G.Adj b d ∧ G.Adj c d
  · refine one n G big reg structureAll ⟨v,f,inv,mv,exactTwo⟩ blocked ?_
    intro t g ig mg kg u w a b gu uw ab ua wb nu nw
    obtain ⟨F,adj,draw⟩ := drawings t g ig mg kg u w a b gu uw ab ua wb nu nw
    obtain ⟨ff,lt⟩ := OMA.R_e_topp46_3d_orth_2bend_R1.switch_improves
      G F t g ig mg u w a b gu uw ua wb nu nw adj
    rw [kg] at lt
    refine ⟨F,adj,ff,?_,draw⟩
    intro x e
    have plus : 0 < (univ.filter fun y => F.Adj y (g y)).card :=
      card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,e⟩⟩
    exact lt.ne (small_cost F ig plus (by omega))

  · apply special n G reg blocked (Classical.not_forall.mp structureAll)
    intro t g ig mg kg u w a b gu uw ab ua wb nu nw
    obtain ⟨F,adj,draw⟩ := drawings t g ig mg kg u w a b gu uw ab ua wb nu nw
    refine ⟨F,?_,draw⟩
    intro x y xu xw xa xb xy
    apply (adj x y).mpr
    exact .inl ⟨xy,by grind⟩

end OMA.R_e_topp46_3d_orth_2bend_R1_H2_R1
