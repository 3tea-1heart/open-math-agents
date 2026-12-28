import OMAReductions.R_Erdos151_erdos_151_R1_H1_R2_H1_R1_H1_R1
-- Credit: @ThatServerGuy

/-!
Choose an eight-vertex graph with independence number three. For
each membership pattern short of the full intersection, designate an
independent set of slots. A triangle touching the cut is eliminated,
so this replacement stays within the four-clique-free class.
-/
namespace Multi151
open SimpleGraph Finset
open scoped Classical

def Exchange : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 4 →
    (∀ D : SimpleGraph (Fin n), D.CliqueFree 4 → (D.cliqueFinset 3).card < (G.cliqueFinset 3).card →
      D.cliqueTransversalNumber < G.cliqueTransversalNumber) →
    ∀ (C : Finset (Fin n)),
    (∃ v ∈ C, ∃ x y, G.Adj v x ∧ G.Adj v y ∧ G.Adj x y) →
    ∀ R : SimpleGraph (Fin n), R.CliqueFree 3 →
    (∀ v ∈ C, ∀ x ∉ C, ∀ y ∉ C, R.Adj v x → R.Adj v y → ¬ G.Adj x y) →
    ∃ S A : Finset (Fin n), S ⊆ Cᶜ ∧
      (∀ t ⊆ S, G.IsClique (t : Set (Fin n)) → 2 ≤ t.card →
        ∃ z ∉ C, ∀ x ∈ t, G.Adj z x) ∧
      A ⊆ C ∧ A.Nonempty ∧ R.IsIndepSet (A : Set (Fin n)) ∧
      (∀ v ∈ A, ∀ x ∈ S, ¬ R.Adj v x) ∧
      n < S.card + A.card + G.cliqueTransversalNumber

variable {n : ℕ} {G F R : SimpleGraph (Fin n)} {C : Finset (Fin n)}

private lemma largest (D : SimpleGraph (Fin n)) :
    ∃ L : Finset (Fin n), L.card + D.cliqueTransversalNumber = n ∧
      ∀ t ⊆ L, D.IsClique (t : Set (Fin n)) → 2 ≤ t.card → ∃ z, ∀ y ∈ t, D.Adj z y := by
  have hu : D.IsCliqueTransversal univ := by
    intro t ht
    obtain ⟨x,_,hx,_,_⟩ := one_lt_card_iff.mp ht.2
    exact ⟨x,hx,mem_univ _⟩
  obtain ⟨X,hX,eq⟩ := Nat.sInf_mem (s := {k | ∃ X, D.IsCliqueTransversal X ∧ X.card = k})
    ⟨_,univ,hu,rfl⟩
  change X.card = D.cliqueTransversalNumber at eq
  refine ⟨Xᶜ,?_,?_⟩
  · rw [card_compl,Fintype.card_fin,← eq,Nat.sub_add_cancel (by simpa using card_le_univ X)]
  intro T sub cl c
  by_contra! no
  have big : D.IsBigMaximalClique T := by
    refine ⟨⟨cl,?_⟩,c⟩
    intro Z cz tz x hx
    by_contra xt
    obtain ⟨y,hy,non⟩ := no x
    exact non (cz hx (tz hy) (fun e => xt (e.symm ▸ hy)))
  obtain ⟨x,xt,hx⟩ := hX T big
  exact mem_compl.mp (sub xt) hx

private lemma cap (S : Finset (Fin n))
    (free : ∀ t ⊆ S, G.IsClique (t : Set (Fin n)) → 2 ≤ t.card →
        ∃ z ∉ C, ∀ x ∈ t, G.Adj z x) :
    S.card + G.cliqueTransversalNumber ≤ n := by
  have cover : G.IsCliqueTransversal Sᶜ := by
    intro t ht
    by_contra! miss
    have ts : t ⊆ S := fun x hx => not_not.mp (fun h => miss _ hx (mem_compl.mpr h))
    obtain ⟨x,_,hx⟩ := free t ts ht.1.1 ht.2
    have ext : G.IsClique (↑(insert x t) : Set (Fin n)) := by
      rw [coe_insert]
      exact ht.1.1.insert fun y hy _ => hx y hy
    have xt : x ∈ t := ht.1.2 ext (subset_insert _ _) (mem_insert_self _ _)
    exact (hx x xt).ne rfl
  have h : G.cliqueTransversalNumber ≤ Sᶜ.card :=
    Nat.sInf_le (s := {k | ∃ T, G.IsCliqueTransversal T ∧ T.card = k}) ⟨_,cover,rfl⟩
  rw [card_compl,Fintype.card_fin] at h
  have hs := card_le_univ S
  rw [Fintype.card_fin] at hs
  omega

private lemma remove_triangles
    (old : ∀ {a b}, a ∉ C → b ∉ C → (F.Adj a b ↔ G.Adj a b))
    (no : ∀ {v x y}, v ∈ C → F.Adj v x → F.Adj v y → F.Adj x y → False)
    (hit : ∃ v ∈ C, ∃ x y, G.Adj v x ∧ G.Adj v y ∧ G.Adj x y) :
    (F.cliqueFinset 3).card < (G.cliqueFinset 3).card := by
  apply card_lt_card
  refine ⟨?_,?_⟩
  · intro t h
    obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp h)
    have ha := fun h => no h ab ac bc
    have hb := fun h => no h ab.symm bc ac
    have hc := fun h => no h ac.symm bc.symm ab
    exact mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr
      ⟨(old ha hb).mp ab,(old ha hc).mp ac,(old hb hc).mp bc⟩)
  · intro inc
    obtain ⟨v,hv,x,y,vx,vy,xy⟩ := hit
    have h : ({v,x,y} : Finset (Fin n)) ∈ G.cliqueFinset 3 :=
      mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨vx,vy,xy⟩)
    obtain ⟨e,f,g⟩ := is3Clique_triple_iff.mp (mem_cliqueFinset_iff.mp (inc h))
    exact no hv e f g

theorem block_exchange : Exchange := by
  intro n G four minimal C hit R tf compatible
  let F : SimpleGraph (Fin n) := {
    Adj := fun a b => if a ∈ C ∨ b ∈ C then R.Adj a b else G.Adj a b
    symm := ⟨by
      intro a b h
      by_cases ha : a ∈ C <;> by_cases hb : b ∈ C <;>
        simp [ha,hb] at h ⊢ <;> exact h.symm⟩
    loopless := ⟨by
      intro a h
      split at h <;> exact h.ne rfl⟩
  }
  have old {a b} (ha : a ∉ C) (hb : b ∉ C) : F.Adj a b ↔ G.Adj a b := by simp [F,ha,hb]
  have new {a b} (ha : a ∈ C) : F.Adj a b ↔ R.Adj a b := by simp [F,ha]
  have no {v x y} (h : v ∈ C) (vx : F.Adj v x) (vy : F.Adj v y) (xy : F.Adj x y) : False := by
    have a := (new h).mp vx
    have b := (new h).mp vy
    have ne (z : R.Adj x y) := tf _ (is3Clique_triple_iff.mpr ⟨a,b,z⟩)
    by_cases hx : x ∈ C
    · exact ne ((new hx).mp xy)
    by_cases hy : y ∈ C
    · exact ne ((new hy).mp xy.symm).symm
    exact compatible v h x hx y hy a b ((old hx hy).mp xy)
  have noFourF : F.CliqueFree 4 := by
    intro t ht
    obtain ⟨cl,sz⟩ := F.isNClique_iff.mp ht
    have away (a) (ha : a ∈ t) : a ∉ C := by
      intro ac
      have more : 1 < (t.erase a).card := by
        have := card_erase_add_one ha
        omega
      obtain ⟨b,c,hb,hc,bc⟩ := one_lt_card_iff.mp more
      obtain ⟨ba,bt⟩ := mem_erase.mp hb
      obtain ⟨ca,ct⟩ := mem_erase.mp hc
      exact no ac (cl ha bt ba.symm) (cl ha ct ca.symm) (cl bt ct bc)
    exact four t (G.isNClique_iff.mpr ⟨fun a ha b hb ne =>
      (old (away a ha) (away b hb)).mp (cl ha hb ne),sz⟩)
  have strict := minimal F noFourF (remove_triangles old no hit)
  obtain ⟨L,sz,fr⟩ := largest F
  let S := L \ C
  let A := L ∩ C
  have sz' : n < S.card + A.card + G.cliqueTransversalNumber := by
    have eq : S.card + A.card = L.card := card_sdiff_add_card_inter L C
    omega
  have ext : ∀ t ⊆ S, G.IsClique (t : Set (Fin n)) → 2 ≤ t.card →
        ∃ z ∉ C, ∀ x ∈ t, G.Adj z x := by
    intro t hs cl c
    have nx {x} (hx : x ∈ t) := (mem_sdiff.mp (hs hx)).2
    have cl' : F.IsClique (t : Set (Fin n)) := fun _ ha _ hb ne =>
      (old (nx ha) (nx hb)).mpr (cl ha hb ne)
    obtain ⟨z,hz⟩ := fr t (hs.trans sdiff_subset) cl' c
    obtain ⟨a,b,ha,hb,ne⟩ := one_lt_card_iff.mp c
    have nz := fun h => no h (hz a ha) (hz b hb) (cl' ha hb ne)
    exact ⟨z,nz,fun x hx => (old nz (nx hx)).mp (hz x hx)⟩
  have safe {v x} (hv : v ∈ A) (hx : x ∈ L) (adj : R.Adj v x) : False := by
    obtain ⟨vl,vc⟩ := mem_inter.mp hv
    have vx := (new vc).mpr adj
    have cl : F.IsClique (({v,x} : Finset (Fin n)) : Set (Fin n)) := by
      rw [coe_insert,coe_singleton,isClique_pair]
      exact fun _ => vx
    obtain ⟨z,hz⟩ := fr {v,x} (insert_subset vl (singleton_subset_iff.mpr hx))
      cl (by rw [card_pair vx.ne])
    exact no vc vx (hz v (by simp)).symm (hz x (by simp)).symm
  refine ⟨S,A,fun _ h => mem_compl.mpr (mem_sdiff.mp h).2,ext,inter_subset_right,?_,?_,?_,sz'⟩
  · have := cap S ext
    exact card_pos.mp (by omega)
  · exact fun _ hv _ hx _ => safe hv (mem_inter.mp hx).1
  · exact fun _ hv _ hx => safe hv (mem_sdiff.mp hx).1

end Multi151

/- Extract an exterior set together with the vertices activating independent guards. -/
namespace GuardTriple151
open Finset SimpleGraph 
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}

def Outside (G : SimpleGraph (Fin n)) (C S : Finset (Fin n)) : Prop :=
  S ⊆ Cᶜ ∧ ∀ t ⊆ S, G.IsClique (t : Set (Fin n)) → 2 ≤ t.card →
    ∃ z ∉ C, ∀ x ∈ t, G.Adj z x

theorem activate (four : G.CliqueFree 4)
    (minimal : ∀ D : SimpleGraph (Fin n), D.CliqueFree 4 →
      (D.cliqueFinset 3).card < (G.cliqueFinset 3).card →
      D.cliqueTransversalNumber < G.cliqueTransversalNumber)
    (touched : ∃ v ∈ C, ∃ x y, G.Adj v x ∧ G.Adj v y ∧ G.Adj x y)
    (T : SimpleGraph (Fin n)) (tf : T.CliqueFree 3)
    (L : Fin n → Finset (Fin n))
    (independent : ∀ v ∈ C, G.IsIndepSet (L v : Set (Fin n)))
    (dis : ∀ v ∈ C, ∀ w ∈ C, T.Adj v w → Disjoint (L v) (L w)) :
    ∃ A S, A ⊆ C ∧ T.IsIndepSet (A : Set (Fin n)) ∧
      Outside G C S ∧ (∀ v ∈ A, ∀ x ∈ S, x ∉ L v) ∧
      n < S.card + A.card + G.cliqueTransversalNumber := by
  let R : SimpleGraph (Fin n) := {
    Adj := fun x y => if x ∈ C then (if y ∈ C then T.Adj x y else y ∈ L x)
                       else (if y ∈ C then x ∈ L y else False)
    symm := ⟨by
      intro x y e
      by_cases a : x ∈ C <;> by_cases b : y ∈ C <;>
        simp [a,b] at e ⊢ <;> first | exact e | exact e.symm⟩
    loopless := ⟨by
      intro x e
      by_cases a : x ∈ C <;> simp [a] at e⟩
  }
  have inner {x y} (a : x ∈ C) (b : y ∈ C) : R.Adj x y ↔ T.Adj x y := by simp [R,a,b]
  have cross {x y} (a : x ∈ C) (b : y ∉ C) : R.Adj x y ↔ y ∈ L x := by simp [R,a,b]
  have outer {x y} (a : x ∉ C) (b : y ∉ C) : ¬ R.Adj x y := by simp [R,a,b]
  have two {x y z} (a : x ∈ C) (b : y ∈ C) (c : z ∉ C)
      (xy : R.Adj x y) (xz : R.Adj x z) (yz : R.Adj y z) : False :=
    disjoint_left.mp (dis x a y b ((inner a b).mp xy)) ((cross a c).mp xz) ((cross b c).mp yz)
  have free : R.CliqueFree 3 := by
    intro t ht
    obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := is3Clique_iff.mp ht
    by_cases a : x ∈ C
    · by_cases b : y ∈ C
      · by_cases c : z ∈ C
        · exact tf _ (is3Clique_triple_iff.mpr
            ⟨(inner a b).mp xy,(inner a c).mp xz,(inner b c).mp yz⟩)
        · exact two a b c xy xz yz
      · by_cases c : z ∈ C
        · exact two a c b xz xy yz.symm
        · exact outer b c yz
    · by_cases b : y ∈ C
      · by_cases c : z ∈ C
        · exact two b c a yz xy.symm xz.symm
        · exact outer a c xz
      · exact outer a b xy
  have compat : ∀ v ∈ C, ∀ x ∉ C, ∀ y ∉ C, R.Adj v x → R.Adj v y → ¬ G.Adj x y := by
    intro v a x b y c vx vy xy
    exact independent v a ((cross a b).mp vx) ((cross a c).mp vy) xy.ne xy
  obtain ⟨S,A,out,extend,sub,ne,ind,safe,sz⟩ :=
    Multi151.block_exchange n G four minimal C touched R free compat
  refine ⟨A,S,sub,?_,⟨out,extend⟩,?_,sz⟩
  · intro x hx y hy nxy xy
    exact ind hx hy nxy ((inner (sub hx) (sub hy)).mpr xy)
  intro v hv x hx hxL
  exact safe v hv x hx ((cross (sub hv) (mem_compl.mp (out hx))).mpr hxL)

lemma three_points {A : Finset (Fin n)} (h : 3 ≤ A.card) :
    ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < A.card)
  obtain ⟨y,hy,yx⟩ := exists_mem_ne (by omega : 1 < A.card) x
  have neg : ¬ A ⊆ {x,y} := by
    intro inc
    have := card_le_card inc
    rw [card_pair yx.symm] at this
    omega
  obtain ⟨z,hz,out⟩ := not_subset.mp neg
  simp only [mem_insert,mem_singleton,not_or] at out
  exact ⟨x,hx,y,hy,z,hz,yx.symm,Ne.symm out.1,Ne.symm out.2⟩

lemma embed (size : C.card ≤ 8) :
    ∃ f : Fin n → Fin 8, Set.InjOn f (C : Set (Fin n)) := by
  let e : ↥C ≃ Fin C.card := Fintype.equivFinOfCardEq (by simp)
  let f := fun x => if h : x ∈ C then Fin.castLE size (e ⟨x,h⟩) else (0 : Fin 8)
  refine ⟨f,?_⟩
  intro x hx y hy hxy
  have hx' : x ∈ C := hx
  have hy' : y ∈ C := hy
  simp [f,hx',hy'] at hxy
  exact hxy

end GuardTriple151

/-
# Eight slots for four intersecting guards

The graph is an eight-cycle with three opposite pairs added, omitting
the pair 0,4. An exterior point belongs to a subset of the four guards.
Its four membership bits encode a number from 0 through 14 if the
intersection of all four guards is empty. The mask gives the slots
joined to that point. Every independent triple of slots collectively
covers one whole guard.
-/
namespace GuardFour151

/-- Bit masks for neighbours in the eight-cycle with three diameters. -/
private def neighbours (i : Fin 8) : ℕ :=
  match i.val with
  | 0 => 130
  | 1 => 37
  | 2 => 74
  | 3 => 148
  | 4 => 40
  | 5 => 82
  | 6 => 164
  | _ => 73

/-- Slots for the fourteen proper nonempty membership types and the empty type. -/
private def positions (p : Fin 15) : ℕ :=
  match p.val with
  | 0 => 0
  | 1 => 2
  | 2 => 16
  | 3 => 18
  | 4 => 4
  | 5 => 40
  | 6 => 20
  | 7 => 146
  | 8 => 1
  | 9 => 9
  | 10 => 17
  | 11 => 81
  | 12 => 5
  | 13 => 40
  | _ => 21

abbrev R (i j : Fin 8) : Prop := (neighbours i).testBit j.val = true
abbrev mask (p : Fin 15) (i : Fin 8) : Prop := (positions p).testBit i.val = true
abbrev has (p : Fin 15) (b : Fin 4) : Prop := p.val.testBit b.val = true

theorem symm : ∀ i j, R i j → R j i := by decide +kernel
theorem irref : ∀ i, ¬ R i i := by decide +kernel
theorem tf : ∀ i j k, R i j → R i k → R j k → False := by decide +kernel

theorem noFour : ∀ i j k l,
    i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    R i j ∨ R i k ∨ R i l ∨ R j k ∨ R j l ∨ R k l := by decide +kernel

theorem ind : ∀ p i j, mask p i → mask p j → ¬ R i j := by decide +kernel

theorem shared : ∀ p q i, mask p i → mask q i → ∃ b, has p b ∧ has q b := by
  decide +kernel

theorem guard : ∀ i j k,
    i ≠ j → i ≠ k → j ≠ k → ¬ R i j → ¬ R i k → ¬ R j k →
    ∃ b, ∀ p, has p b → mask p i ∨ mask p j ∨ mask p k := by decide +kernel

end GuardFour151

/-
# Four independent guards across a cut of at most eight vertices

When the four guards have no common exterior point, a large exterior
set can avoid one of them. 
-/
namespace GuardFour151
open Finset SimpleGraph GuardTriple151
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}

private lemma code4 : ∀ a b c d : Bool, ¬ (a = true ∧ b = true ∧ c = true ∧ d = true) →
    ∃ p : Fin 15, (has p 0 ↔ a = true) ∧ (has p 1 ↔ b = true) ∧
      (has p 2 ↔ c = true) ∧ (has p 3 ↔ d = true) := by
  decide +kernel

lemma encode (P : Fin 4 → Prop) (miss : ¬ ∀ i, P i) :
    ∃ p : Fin 15, ∀ i, has p i ↔ P i := by
  have h : ¬ (decide (P 0) = true ∧ decide (P 1) = true ∧ decide (P 2) = true ∧
        decide (P 3) = true) := by
    simp only [decide_eq_true_eq]
    rintro ⟨a,b,c,d⟩
    apply miss
    intro i
    fin_cases i
    · exact a
    · exact b
    · exact c
    exact d
  obtain ⟨p,a,b,c,d⟩ := code4 _ _ _ _ h
  simp only [decide_eq_true_eq] at a b c d
  refine ⟨p,?_⟩
  intro i
  fin_cases i
  · exact a
  · exact b
  · exact c
  exact d

lemma slots {A : Finset (Fin n)} (three : 3 ≤ A.card) (f : Fin n → Fin 8)
    (inj : Set.InjOn f (A : Set (Fin n)))
    (free : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ R (f x) (f y)) :
    A.card = 3 ∧ ∃ b, ∀ p, has p b → ∃ v ∈ A, mask p (f v) := by
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := three_points three
  have nx := mt (inj hx hy) xy
  have ny := mt (inj hx hz) xz
  have nz := mt (inj hy hz) yz
  have a := free x hx y hy xy
  have b := free x hx z hz xz
  have c := free y hy z hz yz
  constructor
  · suffices sub : A ⊆ {x,y,z} by
      have := card_le_card sub
      simp [xy,xz,yz] at this
      omega
    intro u hu
    by_contra out
    simp only [mem_insert,mem_singleton,not_or] at out
    have ux : x ≠ u := Ne.symm out.1
    have uy : y ≠ u := Ne.symm out.2.1
    have uz : z ≠ u := Ne.symm out.2.2
    have more := noFour _ _ _ _ nx ny (mt (inj hx hu) ux) nz (mt (inj hy hu) uy) (mt (inj hz hu) uz)
    exact more.elim a fun t => t.elim b fun t => t.elim (free x hx u hu ux) fun t =>
      t.elim c fun t => t.elim (free y hy u hu uy) (free z hz u hu uz)
  obtain ⟨i,h⟩ := guard _ _ _ nx ny nz a b c
  refine ⟨i,?_⟩
  intro p hp
  rcases h p hp with h|h|h
  · exact ⟨x,hx,h⟩
  · exact ⟨y,hy,h⟩
  exact ⟨z,hz,h⟩

theorem avoidance (four : G.CliqueFree 4)
    (minimal : ∀ D : SimpleGraph (Fin n), D.CliqueFree 4 →
      (D.cliqueFinset 3).card < (G.cliqueFinset 3).card →
      D.cliqueTransversalNumber < G.cliqueTransversalNumber) (size : C.card ≤ 8)
    (touch : ∃ v ∈ C, ∃ x y, G.Adj v x ∧ G.Adj v y ∧ G.Adj x y)
    (tight : ∀ S, Outside G C S → S.card + 2 + G.cliqueTransversalNumber ≤ n)
    (I : Fin 4 → Finset (Fin n))
    (stable : ∀ i, G.IsIndepSet (I i : Set (Fin n)))
    (miss : ¬ ∃ x ∉ C, ∀ i, x ∈ I i) :
    ∃ S, Outside G C S ∧ S.card + 2 + G.cliqueTransversalNumber = n ∧
      ∃ i, Disjoint S (I i) := by
  have patterns (x : Fin n) : ∃ p, ∀ i, has p i ↔ x ∉ C ∧ x ∈ I i := by
    apply encode
    intro all
    exact miss ⟨x,(all 0).1,fun i => (all i).2⟩
  choose pattern hp using patterns
  obtain ⟨f,hf⟩ := embed size
  let T : SimpleGraph (Fin n) := {
    Adj := fun x y => R (f x) (f y)
    symm := ⟨fun {x y} h => GuardFour151.symm _ _ h⟩
    loopless := ⟨fun x => irref _⟩
  }
  have clean : T.CliqueFree 3 := by
    intro t ht
    obtain ⟨x,y,z,xy,xz,yz,_⟩ := is3Clique_iff.mp ht
    exact tf (f x) (f y) (f z) xy xz yz
  let L := fun v => univ.filter fun x => mask (pattern x) (f v)
  have independent (v) (_ : v ∈ C) : G.IsIndepSet (L v : Set (Fin n)) := by
    intro x hx y hy ne
    obtain ⟨i,u,w⟩ := shared (pattern x) (pattern y) (f v) (mem_filter.mp hx).2 (mem_filter.mp hy).2
    exact stable i ((hp x i).mp u).2 ((hp y i).mp w).2 ne
  have apart (v) (_ : v ∈ C) (w) (_ : w ∈ C) (vw : T.Adj v w) : Disjoint (L v) (L w) := by
    refine disjoint_left.mpr ?_
    intro x xv xw
    exact ind (pattern x) (f v) (f w) (mem_filter.mp xv).2 (mem_filter.mp xw).2 vw
  obtain ⟨A,S,sub,ok,out,avoid,gain⟩ := activate four minimal touch T clean L independent apart
  have bound := tight S out
  obtain ⟨three,i,hit⟩ := slots (A:=A) (by omega) f (hf.mono sub)
    (fun _ a _ b ne => ok a b ne)
  refine ⟨S,out,by omega,i,disjoint_left.mpr ?_⟩
  intro x xs xi
  obtain ⟨v,hv,m⟩ := hit (pattern x) ((hp x i).mpr ⟨mem_compl.mp (out.1 xs),xi⟩)
  exact avoid v hv x xs (mem_filter.mpr ⟨mem_univ _,m⟩)

def H2 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 4 →
  (∀ J : SimpleGraph (Fin n), J.CliqueFree 4 →
    (J.cliqueFinset 3).card < (G.cliqueFinset 3).card →
    J.cliqueTransversalNumber < G.cliqueTransversalNumber) →
  ∀ C : Finset (Fin n), C.card ≤ 8 →
    (∃ v ∈ C, ∃ x y, G.Adj v x ∧ G.Adj v y ∧ G.Adj x y) →
    let out := fun S : Finset (Fin n) => S ⊆ Cᶜ ∧ ∀ t ⊆ S, G.IsClique (t : Set (Fin n)) →
      2 ≤ t.card → ∃ z ∉ C, ∀ x ∈ t, G.Adj z x
    (∀ S, out S → S.card + 2 + G.cliqueTransversalNumber ≤ n) →
    ∀ I : Fin 4 → Finset (Fin n), (∀ i, G.IsIndepSet (I i : Set (Fin n))) →
      (¬ ∃ x ∉ C, ∀ i, x ∈ I i) →
      ∃ S, out S ∧ S.card + 2 + G.cliqueTransversalNumber = n ∧ ∃ i, Disjoint S (I i)


theorem second : H2 := by
  intro n G four minimal C size touch out tight I stable miss
  exact avoidance four minimal size touch tight I stable miss

end GuardFour151

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R1_H1_R2_H1_R1_H1_R1.H2 := by
  exact GuardFour151.second
