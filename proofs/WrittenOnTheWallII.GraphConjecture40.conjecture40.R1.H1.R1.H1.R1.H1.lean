import OMAReductions.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H1_R1_H1_R1

/-!
# Order at most ten: the hypotheses force a Hamiltonian path

Both classes have five vertices. Let `a0`, `b0` be the nonadjacent pair of degree sum at most four.
The condition on pairs `{a0, x}` shows that `a0` has degree two and that its two neighbours are joined
to the whole class `A`; likewise for `b0`. The condition on the triple `{a0, a3, a4}` (and its mirror
image) supplies the last edges of a Hamiltonian path, so the path cover number is at most one.
-/

namespace OMA.WowII40Small
open SimpleGraph Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma both {x y : V} {p : V → Prop} [DecidablePred p]
    (h : 2 ≤ (({x, y} : Finset V).filter p).card) : p x ∧ p y := by
  constructor
  · by_contra hx
    have : ({x, y} : Finset V).filter p ⊆ {y} := by
      intro z hz
      simp only [mem_filter, mem_insert, mem_singleton] at hz ⊢
      rcases hz with ⟨rfl | rfl, h2⟩
      · exact absurd h2 hx
      · rfl
    have := card_le_card this
    simp at this; omega
  · by_contra hy
    have : ({x, y} : Finset V).filter p ⊆ {x} := by
      intro z hz
      simp only [mem_filter, mem_insert, mem_singleton] at hz ⊢
      rcases hz with ⟨rfl | rfl, h2⟩
      · rfl
      · exact absurd h2 hy
    have := card_le_card this
    simp at this; omega

/-- The richness condition for one side. -/
def Rich (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : Prop :=
  ∀ S ⊆ A, 2 ≤ S.card →
    S.card ≤ (B.filter (fun b => 2 ≤ (S.filter (fun a => G.Adj a b)).card)).card

lemma pair {A B : Finset V} (hS : Rich G A B) {a x : V} (ha : a ∈ A) (hx : x ∈ A) (hne : a ≠ x) :
    2 ≤ (B.filter (fun b => G.Adj a b ∧ G.Adj x b)).card := by
  have h := hS {a, x} (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
    (by rw [card_pair hne])
  rw [card_pair hne] at h
  refine h.trans (card_le_card ?_)
  intro b hb
  rw [mem_filter] at hb ⊢
  exact ⟨hb.1, both hb.2⟩

lemma sub_nb {B : Finset V} (a x : V) :
    B.filter (fun b => G.Adj a b ∧ G.Adj x b) ⊆ G.neighborFinset a := by
  intro b hb
  rw [mem_filter] at hb
  exact (G.mem_neighborFinset a b).mpr hb.2.1

lemma two_le_degree {A B : Finset V} (hS : Rich G A B) {a : V} (ha : a ∈ A) (h : 1 < A.card) :
    2 ≤ G.degree a := by
  obtain ⟨x, hx, hne⟩ := exists_mem_ne h a
  exact (pair hS ha hx hne.symm).trans (card_le_card (sub_nb a x))

lemma full {A B : Finset V} (hS : Rich G A B) {a : V} (ha : a ∈ A) (hd : G.degree a ≤ 2)
    {x b : V} (hx : x ∈ A) (hb : G.Adj a b) : G.Adj x b := by
  by_cases hne : a = x
  · exact hne ▸ hb
  · have e := eq_of_subset_of_card_le (sub_nb (G := G) (B := B) a x)
      (le_trans hd (pair hS ha hx hne))
    have : b ∈ G.neighborFinset a := (G.mem_neighborFinset a b).mpr hb
    rw [← e, mem_filter] at this
    exact this.2.2

lemma tri {A B : Finset V} (hS : Rich G A B) {a y z b0 b1 b2 b3 b4 : V}
    (ha : a ∈ A) (hy : y ∈ A) (hz : z ∈ A) (hay : a ≠ y) (haz : a ≠ z) (hyz : y ≠ z)
    (hB : ∀ b ∈ B, b = b0 ∨ b = b1 ∨ b = b2 ∨ b = b3 ∨ b = b4)
    (h0y : ¬ G.Adj y b0) (h0 : ¬ G.Adj a b0) (h3 : ¬ G.Adj a b3) (h4 : ¬ G.Adj a b4) :
    (G.Adj y b3 ∧ G.Adj z b3) ∨ (G.Adj y b4 ∧ G.Adj z b4) := by
  have c3 : ({a, y, z} : Finset V).card = 3 := card_eq_three.mpr ⟨a, y, z, hay, haz, hyz, rfl⟩
  have h := hS {a, y, z}
    (by intro w hw; simp at hw; rcases hw with rfl | rfl | rfl <;> assumption) (by omega)
  rw [c3] at h
  have red : ∀ b, ¬ G.Adj a b →
      2 ≤ (({a, y, z} : Finset V).filter (fun w => G.Adj w b)).card → G.Adj y b ∧ G.Adj z b := by
    intro b hab hc
    rw [filter_insert, if_neg hab] at hc
    exact both hc
  by_contra hno
  push Not at hno
  have : B.filter (fun b => 2 ≤ (({a, y, z} : Finset V).filter (fun w => G.Adj w b)).card)
      ⊆ {b1, b2} := by
    intro b hb
    rw [mem_filter] at hb
    rcases hB b hb.1 with rfl | rfl | rfl | rfl | rfl
    · exact absurd (red _ h0 hb.2).1 h0y
    · simp
    · simp
    · have := red _ h3 hb.2; exact absurd this.2 (hno.1 this.1)
    · have := red _ h4 hb.2; exact absurd this.2 (hno.2 this.1)
  have := (card_le_card this).trans card_le_two
  omega

/-- The path, with all ten vertices listed. -/
lemma cover (hV : Fintype.card V = 10) {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : V}
    (hall : ∀ v, v ∈ [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9])
    (e0 : G.Adj v0 v1) (e1 : G.Adj v1 v2) (e2 : G.Adj v2 v3) (e3 : G.Adj v3 v4) (e4 : G.Adj v4 v5)
    (e5 : G.Adj v5 v6) (e6 : G.Adj v6 v7) (e7 : G.Adj v7 v8) (e8 : G.Adj v8 v9) :
    G.pathCoverNumber ≤ 1 := by
  let p : G.Walk v0 v9 := .cons e0 (.cons e1 (.cons e2 (.cons e3 (.cons e4 (.cons e5
    (.cons e6 (.cons e7 (.cons e8 .nil))))))))
  have hs : p.support = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] := rfl
  have hu : p.support.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro v
    rw [List.mem_toFinset, hs]
    exact hall v
  have hn : p.support.Nodup := by
    have h1 := List.card_toFinset p.support
    rw [hu, Finset.card_univ, hV] at h1
    have h2 : p.support.dedup = p.support :=
      (List.dedup_sublist _).eq_of_length (by rw [← h1, hs]; rfl)
    exact List.dedup_eq_self.mp h2
  apply Nat.sInf_le
  refine ⟨{Finset.univ}, card_singleton _, ?_, ?_, ?_⟩
  · intro s hs t ht hne
    rw [mem_singleton] at hs ht
    exact absurd (hs.trans ht.symm) hne
  · intro v _
    simp
  · intro s hs
    rw [mem_singleton] at hs
    exact ⟨v0, v9, p, (Walk.isPath_def p).mpr hn, hs.trans hu.symm⟩

/-- A five-element class, listed from one vertex and two others. -/
lemma five {A : Finset V} (h5 : A.card = 5) {a0 a1 a2 : V} (h0 : a0 ∈ A) (h1 : a1 ∈ A) (h2 : a2 ∈ A)
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∃ a3 a4, a3 ∈ A ∧ a4 ∈ A ∧ a3 ≠ a4 ∧ a0 ≠ a3 ∧ a0 ≠ a4 ∧ a1 ≠ a3 ∧ a1 ≠ a4 ∧ a2 ≠ a3 ∧ a2 ≠ a4 ∧
      ∀ a ∈ A, a = a0 ∨ a = a1 ∨ a = a2 ∨ a = a3 ∨ a = a4 := by
  have c3 : ({a0, a1, a2} : Finset V).card = 3 := card_eq_three.mpr ⟨a0, a1, a2, h01, h02, h12, rfl⟩
  have sub : ({a0, a1, a2} : Finset V) ⊆ A := by
    intro w hw; simp at hw; rcases hw with rfl | rfl | rfl <;> assumption
  have c2 : (A \ {a0, a1, a2}).card = 2 := by
    rw [card_sdiff_of_subset sub, h5, c3]
  obtain ⟨a3, a4, hne, he⟩ := card_eq_two.mp c2
  have m3 : a3 ∈ A \ {a0, a1, a2} := by rw [he]; simp
  have m4 : a4 ∈ A \ {a0, a1, a2} := by rw [he]; simp
  simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at m3 m4
  refine ⟨a3, a4, m3.1, m4.1, hne, Ne.symm m3.2.1, Ne.symm m4.2.1, Ne.symm m3.2.2.1,
    Ne.symm m4.2.2.1, Ne.symm m3.2.2.2, Ne.symm m4.2.2.2, ?_⟩
  intro a ha
  by_cases hm : a ∈ ({a0, a1, a2} : Finset V)
  · simp only [mem_insert, mem_singleton] at hm
    tauto
  · have : a ∈ A \ {a0, a1, a2} := mem_sdiff.mpr ⟨ha, hm⟩
    rw [he] at this
    simp only [mem_insert, mem_singleton] at this
    tauto

lemma swap5 {v a b c d e : V} (h : v = a ∨ v = b ∨ v = c ∨ v = d ∨ v = e) :
    v = a ∨ v = b ∨ v = c ∨ v = e ∨ v = d := by
  rcases h with h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inr h)))
  · exact .inr (.inr (.inr (.inl h)))

lemma inA {v a0 a1 a2 a a' b0 b1 b2 b b' : V} (h : v = a0 ∨ v = a1 ∨ v = a2 ∨ v = a ∨ v = a') :
    v ∈ [b0, a1, b', a, b, a', b1, a0, b2, a2] := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp

lemma inB {v a0 a1 a2 a a' b0 b1 b2 b b' : V} (h : v = b0 ∨ v = b1 ∨ v = b2 ∨ v = b ∨ v = b') :
    v ∈ [b0, a1, b', a, b, a', b1, a0, b2, a2] := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxHeartbeats 1000000 in
theorem hamiltonian {A B : Finset V} (hV : Fintype.card V = 10) (hU : A ∪ B = Finset.univ)
    (iA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) (iB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hA : A.card = 5) (hB : B.card = 5) (rA : Rich G A B) (rB : Rich G B A)
    {a0 b0 : V} (ha0 : a0 ∈ A) (hb0 : b0 ∈ B) (hn : ¬ G.Adj a0 b0)
    (hd : G.degree a0 + G.degree b0 < 5) : G.pathCoverNumber ≤ 1 := by
  have da := two_le_degree rA ha0 (by omega)
  have db := two_le_degree rB hb0 (by omega)
  have side : ∀ v, v ∈ A ∨ v ∈ B := fun v => mem_union.mp (hU ▸ mem_univ v)
  have toB : ∀ {a v}, a ∈ A → G.Adj a v → v ∈ B := fun {a v} ha h =>
    (side v).resolve_left fun hv => iA a ha v hv h
  have toA : ∀ {b v}, b ∈ B → G.Adj b v → v ∈ A := fun {b v} hb h =>
    (side v).resolve_right fun hv => iB b hb v hv h
  obtain ⟨b1, b2, hb12, eb⟩ := card_eq_two.mp (show (G.neighborFinset a0).card = 2 by
    have : (G.neighborFinset a0).card = G.degree a0 := rfl
    omega)
  obtain ⟨a1, a2, ha12, ea⟩ := card_eq_two.mp (show (G.neighborFinset b0).card = 2 by
    have : (G.neighborFinset b0).card = G.degree b0 := rfl
    omega)
  have nb : ∀ b, G.Adj a0 b ↔ b = b1 ∨ b = b2 := by
    intro b; rw [← mem_neighborFinset, eb]; simp
  have na : ∀ a, G.Adj b0 a ↔ a = a1 ∨ a = a2 := by
    intro a; rw [← mem_neighborFinset, ea]; simp
  have a0b1 : G.Adj a0 b1 := (nb b1).mpr (.inl rfl)
  have a0b2 : G.Adj a0 b2 := (nb b2).mpr (.inr rfl)
  have b0a1 : G.Adj b0 a1 := (na a1).mpr (.inl rfl)
  have b0a2 : G.Adj b0 a2 := (na a2).mpr (.inr rfl)
  have mb1 := toB ha0 a0b1
  have mb2 := toB ha0 a0b2
  have ma1 := toA hb0 b0a1
  have ma2 := toA hb0 b0a2
  have n01 : a0 ≠ a1 := by rintro rfl; exact hn b0a1.symm
  have n02 : a0 ≠ a2 := by rintro rfl; exact hn b0a2.symm
  have m01 : b0 ≠ b1 := by rintro rfl; exact hn a0b1
  have m02 : b0 ≠ b2 := by rintro rfl; exact hn a0b2
  obtain ⟨a3, a4, ma3, ma4, n34, n03, n04, n13, n14, n23, n24, lA⟩ := five hA ha0 ma1 ma2 n01 n02 ha12
  obtain ⟨b3, b4, mb3, mb4, m34, m03, m04, m13, m14, m23, m24, lB⟩ := five hB hb0 mb1 mb2 m01 m02 hb12
  have fA : ∀ {x}, x ∈ A → G.Adj x b1 ∧ G.Adj x b2 := fun {x} hx =>
    ⟨full rA ha0 (by omega) hx a0b1, full rA ha0 (by omega) hx a0b2⟩
  have fB : ∀ {y}, y ∈ B → G.Adj y a1 ∧ G.Adj y a2 := fun {y} hy =>
    ⟨full rB hb0 (by omega) hy b0a1, full rB hb0 (by omega) hy b0a2⟩
  have no : ∀ {b}, b1 ≠ b → b2 ≠ b → ¬ G.Adj a0 b := fun {b} h1 h2 h =>
    ((nb b).mp h).elim (fun e => h1 e.symm) (fun e => h2 e.symm)
  have no' : ∀ {a}, a1 ≠ a → a2 ≠ a → ¬ G.Adj b0 a := fun {a} h1 h2 h =>
    ((na a).mp h).elim (fun e => h1 e.symm) (fun e => h2 e.symm)
  have tA := tri rA ha0 ma3 ma4 n03 n04 n34 lB (fun h => no' n13 n23 h.symm) hn
    (no m13 m23) (no m14 m24)
  have tB := tri rB hb0 mb3 mb4 m03 m04 m34 lA (fun h => no m13 m23 h.symm) (fun h => hn h.symm)
    (no' n13 n23) (no' n14 n24)
  -- `b` is joined to `a` and `a'`, and `a` to `b` and `b'`
  have fin : ∀ a a' b b', a' ∈ A → b' ∈ B →
      (∀ v ∈ A, v = a0 ∨ v = a1 ∨ v = a2 ∨ v = a ∨ v = a') →
      (∀ v ∈ B, v = b0 ∨ v = b1 ∨ v = b2 ∨ v = b ∨ v = b') →
      G.Adj a b → G.Adj a' b → G.Adj b' a → G.pathCoverNumber ≤ 1 := by
    intro a a' b b' ma' mb' LA LB h1 h2 h3
    refine cover (v0 := b0) (v1 := a1) (v2 := b') (v3 := a) (v4 := b) (v5 := a') (v6 := b1)
      (v7 := a0) (v8 := b2) (v9 := a2) hV ?_ b0a1 (fB mb').1.symm h3 h1 h2.symm (fA ma').1
      a0b1.symm a0b2 (fA ma2).2.symm
    intro v
    rcases side v with hv | hv
    · exact inA (LA v hv)
    · exact inB (LB v hv)
  have lA' : ∀ v ∈ A, v = a0 ∨ v = a1 ∨ v = a2 ∨ v = a4 ∨ v = a3 := fun v hv =>
    swap5 (lA v hv)
  have lB' : ∀ v ∈ B, v = b0 ∨ v = b1 ∨ v = b2 ∨ v = b4 ∨ v = b3 := fun v hv =>
    swap5 (lB v hv)
  rcases tA with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases tB with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact fin a3 a4 b3 b4 ma4 mb4 lA lB h1 h2 h4
  · exact fin a4 a3 b3 b4 ma3 mb4 lA' lB h2 h1 h4
  · exact fin a3 a4 b4 b3 ma4 mb3 lA lB' h1 h2 h3
  · exact fin a4 a3 b4 b3 ma3 mb3 lA' lB' h2 h1 h3

end OMA.WowII40Small

theorem OMA.solution :
    OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H1_R1_H1_R1.H1 := by
  intro V _ _ G _ A B hV hdis hU iA iB hA hAB _ _ hpc _ _ rA rB ⟨a, ha, b, hb, hn, hd⟩
  have hc : A.card + B.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdis, hU, Finset.card_univ]
  have h := OMA.WowII40Small.hamiltonian (G := G) (by omega) hU iA iB (by omega) (by omega)
    rA rB ha hb hn (by omega)
  omega
