import OMAReductions.R_opg_hoand_reed_conjecture_R3_H1_R1

namespace OMA.R_opg_hoand_reed_conjecture_R3_H1_R1_H1_R1
open OMA.S_opg_hoand_reed_conjecture Finset Function

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj],
    Fintype.card V ≤ 10 → (∀ v, ¬ G.Adj v v) → (∀ v, 2 ≤ outdegree G v) →
    (∀ S : Finset V, S.Nonempty → S.card < Fintype.card V →
      ∃ v ∈ S, (S.filter fun w => G.Adj v w).card < 2) →
    (∀ (S T : Finset V) (r s : ℕ), S.Nonempty → T.Nonempty →
      0 < r → 0 < s → r + s = 2 →
      (∀ v ∈ S, r ≤ (S.filter fun w => G.Adj v w).card) →
      (∀ v ∈ T, s ≤ (T.filter fun w => G.Adj v w).card) →
      2 ≤ ((S : Set V) ∩ (T : Set V)).ncard) →
    (¬ ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    (∀ a b, G.Adj a b → ¬ G.Adj b a) →
    ∃ (len : Fin 2 → ℕ) (C : (j : Fin 2) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G (C j)) ∧
      ∀ j : Fin 2, (Set.range (C j) ∩ ⋃ (i : Fin 2) (_ : i < j), Set.range (C i)).ncard ≤ 1

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj],
    Fintype.card V ≤ 10 → (∀ v, ¬ G.Adj v v) → (∀ v, 3 ≤ outdegree G v) →
    (∀ S : Finset V, S.Nonempty → S.card < Fintype.card V →
      ∃ v ∈ S, (S.filter fun w => G.Adj v w).card < 3) →
    (∀ (S T : Finset V) (r s : ℕ), S.Nonempty → T.Nonempty →
      0 < r → 0 < s → r + s = 3 →
      (∀ v ∈ S, r ≤ (S.filter fun w => G.Adj v w).card) →
      (∀ v ∈ T, s ≤ (T.filter fun w => G.Adj v w).card) →
      2 ≤ ((S : Set V) ∩ (T : Set V)).ncard) →
    (¬ ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    (∀ a b, G.Adj a b → ¬ G.Adj b a) →
    ∃ (len : Fin 3 → ℕ) (C : (j : Fin 3) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G (C j)) ∧
      ∀ j : Fin 3, (Set.range (C j) ∩ ⋃ (i : Fin 3) (_ : i < j), Set.range (C i)).ncard ≤ 1

section
variable {V : Type} [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]

private lemma oneCycle (loop : ∀ v, ¬ G.Adj v v) (deg : ∀ v, 1 ≤ outdegree G v) :
    ∃ m : ℕ, ∃ c : Fin m → V, IsDirectedCycle G c := by
  have next : ∀ x, ∃ y, G.Adj x y := by
    intro x
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (univ.filter (G.Adj x)).card from deg x)
    exact ⟨y,(mem_filter.mp hy).2⟩
  choose f hf using next
  obtain ⟨a⟩ := ‹Nonempty V›
  obtain ⟨i,j,lt,eq⟩ : ∃ i j : ℕ, i < j ∧ f^[i] a = f^[j] a := by
    obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => f^[i] a)
    rcases ne.lt_or_gt with h | h
    · exact ⟨i,j,h,e⟩
    · exact ⟨j,i,h,e.symm⟩
  let b := f^[i] a
  have per : IsPeriodicPt f (j-i) b := by
    change f^[j-i] (f^[i] a) = f^[i] a
    rw [← iterate_add_apply,Nat.sub_add_cancel lt.le,eq]
  let m := minimalPeriod f b
  have pos : 0 < m := per.minimalPeriod_pos (by omega)
  have two : 2 ≤ m := by
    by_contra bad
    have fixed : f b = b := minimalPeriod_eq_one_iff_isFixedPt.mp (show m = 1 by omega)
    have h := hf b
    rw [fixed] at h
    exact loop b h
  let c : Fin m → V := fun t => f^[t.val] b
  refine ⟨m,c,two,?_,?_⟩
  · exact fun s t h => Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod
      (f := f) (x := b) s.isLt t.isLt).mp h)
  intro t
  have : NeZero m := ⟨by omega⟩
  have rot : (finRotate m t).val = (t.val + 1) % m := by
    rw [finRotate_apply,Fin.val_add,Fin.val_one']
    exact Nat.add_mod_mod _ _ _
  change G.Adj (f^[t.val] b) (f^[(finRotate m t).val] b)
  rw [rot,show f^[(t.val+1)%m] b = f^[t.val+1] b from iterate_mod_minimalPeriod_eq,
    iterate_succ_apply']
  exact hf _

omit [Nonempty V] in
private lemma oriented (k : ℕ) (two : 2 ≤ k) (loop : ∀ v, ¬ G.Adj v v)
    (deg : ∀ v, k ≤ outdegree G v)
    (overlap : ∀ (S T : Finset V) (r s : ℕ), S.Nonempty → T.Nonempty →
      0 < r → 0 < s → r + s = k →
      (∀ v ∈ S, r ≤ (S.filter fun w => G.Adj v w).card) →
      (∀ v ∈ T, s ≤ (T.filter fun w => G.Adj v w).card) →
      2 ≤ ((S : Set V) ∩ (T : Set V)).ncard) :
    ∀ a b, G.Adj a b → ¬ G.Adj b a := by
  classical
  intro a b ab ba
  have ne : b ≠ a := fun e => loop a (e ▸ ab)
  let S : Finset V := {a,b}
  let T := univ.erase a
  have ds : ∀ v ∈ S, 1 ≤ (S.filter fun w => G.Adj v w).card := by
    intro v hv
    apply card_pos.mpr
    rcases mem_insert.mp hv with h | h
    · subst v
      exact ⟨b,mem_filter.mpr ⟨by simp [S],ab⟩⟩
    · have e := mem_singleton.mp h
      subst v
      exact ⟨a,mem_filter.mpr ⟨by simp [S],ba⟩⟩
  have dt : ∀ v ∈ T, k-1 ≤ (T.filter fun w => G.Adj v w).card := by
    intro v _
    let N := univ.filter (G.Adj v)
    have sub : N ⊆ insert a (T.filter (G.Adj v)) := by
      intro x hx
      by_cases e : x = a
      · exact mem_insert.mpr (.inl e)
      exact mem_insert.mpr (.inr (mem_filter.mpr
        ⟨mem_erase.mpr ⟨e,mem_univ _⟩,(mem_filter.mp hx).2⟩))
    have lim := card_le_card sub
    rw [card_insert_of_notMem (fun h => (notMem_erase a univ) (mem_filter.mp h).1)] at lim
    have low : k ≤ N.card := deg v
    have le : k ≤ (T.filter fun w => G.Adj v w).card + 1 := low.trans lim
    omega
  have count := overlap S T 1 (k-1) ⟨a,by simp [S]⟩ ⟨b,by simp [T,ne]⟩
    (by omega) (by omega) (by omega) ds dt
  have sub : (S : Set V) ∩ (T : Set V) ⊆ {b} := by
    intro z hz
    exact mem_singleton.mp ((mem_insert.mp hz.1).resolve_left (mem_erase.mp hz.2).1)
  have upper := Set.ncard_le_ncard sub
  rw [Set.ncard_singleton] at upper
  omega

-- A vertex with four predecessors leaves at most five possible
-- second neighbors. Every successor would have to hit all the others.
private lemma degreeBound (size : Fintype.card V ≤ 10) (k : ℕ)
    (loop : ∀ v, ¬ G.Adj v v) (deg : ∀ v, k ≤ outdegree G v)
    (tri : ¬ ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (asym : ∀ x y, G.Adj x y → ¬ G.Adj y x) : k ≤ 3 := by
  classical
  by_contra! high
  let I (x : V) := univ.filter (fun y => G.Adj y x)
  let O (x : V) := univ.filter (G.Adj x)
  have lo : ∀ x, 4 ≤ (O x).card := fun x => le_trans high (deg x)
  obtain ⟨v,hv⟩ : ∃ v, 4 ≤ (I v).card := by
    by_contra! small
    have lt : (∑ x, (I x).card) < ∑ x, (O x).card :=
      sum_lt_sum_of_nonempty univ_nonempty fun x _ => (small x).trans_le (lo x)
    have eq : (∑ x, (I x).card) = ∑ x, (O x).card := by
      simp only [I,O,card_filter]
      rw [sum_comm]
    exact lt.ne eq
  let D := univ \ insert v (I v)
  have cap : D.card ≤ 5 := by
    dsimp only [D]
    rw [card_sdiff_of_subset (subset_univ _),card_univ,
      card_insert_of_notMem (show v ∉ I v from fun h => loop v (mem_filter.mp h).2)]
    omega
  have inside : O v ⊆ D := by
    intro x hx
    have vx := (mem_filter.mp hx).2
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro h
    rcases mem_insert.mp h with e | h
    · subst x; exact loop v vx
    · exact asym _ _ vx (mem_filter.mp h).2
  have complete : ∀ x ∈ O v, ∀ y ∈ O v, y ≠ x → G.Adj x y := by
    intro x hx y hy ne
    have vx := (mem_filter.mp hx).2
    have sub : O x ⊆ D.erase x := by
      intro z hz
      have xz := (mem_filter.mp hz).2
      refine mem_erase.mpr ⟨fun e => loop x (e ▸ xz),mem_sdiff.mpr ⟨mem_univ _,?_⟩⟩
      intro h
      rcases mem_insert.mp h with e | h
      · subst z; exact asym _ _ vx xz
      · exact tri ⟨v,x,z,vx,xz,(mem_filter.mp h).2⟩
    have eq := eq_of_subset_of_card_le sub (by
      rw [card_erase_of_mem (inside hx)]
      have := lo x
      omega)
    have mem : y ∈ O x := eq.symm ▸ mem_erase.mpr ⟨ne,inside hy⟩
    exact (mem_filter.mp mem).2
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < (O v).card by have := lo v; omega)
  exact asym x y (complete x hx y hy ne.symm) (complete y hy x hx ne)
end

theorem main : H1 → H2 → OMA.R_opg_hoand_reed_conjecture_R3_H1_R1.H1 := by
  intro pair triple V _ _ G _ k size loop deg small overlap tri
  by_cases z : k = 0
  · subst k
    exact ⟨fun _ => 0,fun j => Fin.elim0 j,fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩
  by_cases o : k = 1
  · subst k
    obtain ⟨m,c,h⟩ := oneCycle G loop deg
    refine ⟨fun _ => m,fun _ => c,fun _ => h,?_⟩
    intro j
    have none : ∀ i : Fin 1, ¬ i < j := fun i => by omega
    simp [none]
  have asym := oriented G k (by omega) loop deg overlap
  have bound := degreeBound G size k loop deg tri asym
  rcases show k = 2 ∨ k = 3 by omega with e | e
  · subst k; exact pair V G size loop deg small overlap tri asym
  · subst k; exact triple V G size loop deg small overlap tri asym

end OMA.R_opg_hoand_reed_conjecture_R3_H1_R1_H1_R1


