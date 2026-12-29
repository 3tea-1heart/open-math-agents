import OMAReductions.R_opg_hoand_reed_conjecture_R3_H2_R1

namespace OMA.R_opg_hoand_reed_conjecture_R3_H2_R1_H1_R1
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
    (∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    (∀ a b, G.Adj a b → ¬ G.Adj b a) →
    (∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a →
      ∃ x, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ G.Adj x a ∧ G.Adj x b ∧ outdegree G x = 2) →
    ∃ (len : Fin 2 → ℕ) (C : (j : Fin 2) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G (C j)) ∧
      ∀ j : Fin 2, (Set.range (C j) ∩ ⋃ (i : Fin 2) (_ : i < j), Set.range (C i)).ncard ≤ 1

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (k : ℕ), 3 ≤ k → k ≤ 4 →
    Fintype.card V ≤ 10 → (∀ v, ¬ G.Adj v v) → (∀ v, k ≤ outdegree G v) →
    (∀ S : Finset V, S.Nonempty → S.card < Fintype.card V →
      ∃ v ∈ S, (S.filter fun w => G.Adj v w).card < k) →
    (∀ (S T : Finset V) (r s : ℕ), S.Nonempty → T.Nonempty →
      0 < r → 0 < s → r + s = k →
      (∀ v ∈ S, r ≤ (S.filter fun w => G.Adj v w).card) →
      (∀ v ∈ T, s ≤ (T.filter fun w => G.Adj v w).card) →
      2 ≤ ((S : Set V) ∩ (T : Set V)).ncard) →
    (∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    (∀ a b, G.Adj a b → ¬ G.Adj b a) →
    (∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a →
      ∃ x, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ G.Adj x a ∧ G.Adj x b ∧ outdegree G x = k) →
    ∃ (len : Fin k → ℕ) (C : (j : Fin k) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G (C j)) ∧
      ∀ j : Fin k, (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)).ncard ≤ 1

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

private lemma upper (size : Fintype.card V ≤ 10) (k : ℕ)
    (loop : ∀ v, ¬ G.Adj v v) (deg : ∀ v, k ≤ outdegree G v)
    (asym : ∀ x y, G.Adj x y → ¬ G.Adj y x) : k ≤ 4 := by
  classical
  by_contra! high
  let I (v : V) := univ.filter (fun x => G.Adj x v)
  let O (v : V) := univ.filter (G.Adj v)
  have lt : (∑ v, (I v).card) < ∑ v, (O v).card := by
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro v _
    have sep : Disjoint (I v) (O v) := disjoint_left.mpr fun _ hx hy =>
      asym _ _ (mem_filter.mp hx).2 (mem_filter.mp hy).2
    have miss : v ∉ I v ∪ O v := by simp [I,O,loop]
    have lim := (insert v (I v ∪ O v)).card_le_univ
    rw [card_insert_of_notMem miss,card_union_of_disjoint sep] at lim
    have low : k ≤ (O v).card := deg v
    omega
  apply lt.ne
  simp only [I,O,card_filter]
  rw [sum_comm]

-- After deleting two triangle vertices, minimum outdegree must
-- drop by two. Equality identifies a tight common predecessor.
omit [Nonempty V] in
private lemma witness (k : ℕ) (two : 2 ≤ k) (loop : ∀ v, ¬ G.Adj v v)
    (deg : ∀ v, k ≤ outdegree G v)
    (overlap : ∀ (S T : Finset V) (r s : ℕ), S.Nonempty → T.Nonempty →
      0 < r → 0 < s → r + s = k →
      (∀ v ∈ S, r ≤ (S.filter fun w => G.Adj v w).card) →
      (∀ v ∈ T, s ≤ (T.filter fun w => G.Adj v w).card) →
      2 ≤ ((S : Set V) ∩ (T : Set V)).ncard)
    (asym : ∀ a b, G.Adj a b → ¬ G.Adj b a)
    (a b c : V) (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a) :
    ∃ x, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ G.Adj x a ∧ G.Adj x b ∧ outdegree G x = k := by
  classical
  let S : Finset V := {a,b,c}
  let T := univ.filter fun v => v ≠ a ∧ v ≠ b
  have ac : c ≠ a := by intro e; subst c; exact loop a ca
  have cb : c ≠ b := by intro e; subst c; exact loop b bc
  have ds : ∀ v ∈ S, 1 ≤ (S.filter fun w => G.Adj v w).card := by
    intro v hv
    apply card_pos.mpr
    simp only [S,mem_insert,mem_singleton] at hv
    rcases hv with e | e | e
    · subst v; exact ⟨b,mem_filter.mpr ⟨by simp [S],ab⟩⟩
    · subst v; exact ⟨c,mem_filter.mpr ⟨by simp [S],bc⟩⟩
    · subst v; exact ⟨a,mem_filter.mpr ⟨by simp [S],ca⟩⟩
  obtain ⟨x,hx,low⟩ : ∃ x ∈ T, (T.filter fun y => G.Adj x y).card < k-1 := by
    by_contra! dt
    have many := overlap S T 1 (k-1) ⟨a,by simp [S]⟩
      ⟨c,mem_filter.mpr ⟨mem_univ _,ac,cb⟩⟩ (by omega) (by omega) (by omega) ds dt
    have sub : (S : Set V) ∩ (T : Set V) ⊆ {c} := by
      rintro z ⟨zs,zt⟩
      have h := (mem_filter.mp (show z ∈ T from zt)).2
      have m : z ∈ S := zs
      simpa [S,h.1,h.2] using m
    have le := Set.ncard_le_ncard sub
    rw [Set.ncard_singleton] at le
    omega
  let F := T.filter fun y => G.Adj x y
  let N := univ.filter fun y => G.Adj x y
  have sub : N ⊆ insert a (insert b F) := by
    intro y hy
    by_cases ya : y = a
    · exact mem_insert.mpr (.inl ya)
    by_cases yb : y = b
    · exact mem_insert.mpr (.inr (mem_insert.mpr (.inl yb)))
    exact mem_insert.mpr (.inr (mem_insert.mpr (.inr
      (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ya,yb⟩,(mem_filter.mp hy).2⟩))))
  have lt : F.card < k-1 := low
  have bound : (insert a (insert b F)).card ≤ k := by
    have := card_insert_le a (insert b F)
    have h := card_insert_le b F
    omega
  have kN : k ≤ N.card := deg x
  have eq := eq_of_subset_of_card_le sub (bound.trans kN)
  have xa : G.Adj x a := (mem_filter.mp (show a ∈ N by rw [eq]; simp)).2
  have xb : G.Adj x b := (mem_filter.mp (show b ∈ N by rw [eq]; simp)).2
  obtain ⟨na,nb⟩ := (mem_filter.mp hx).2
  refine ⟨x,na,nb,?_,xa,xb,le_antisymm ((card_le_card sub).trans bound) kN⟩
  intro h
  subst x
  exact asym b c bc xb
end

theorem main : H1 → H2 → OMA.R_opg_hoand_reed_conjecture_R3_H2_R1.H1 := by
  intro pair larger V _ _ G _ k size loop deg small overlap tri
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
  have cap := upper G size k loop deg asym
  have tight := witness G k (by omega) loop deg overlap asym
  by_cases h : k = 2
  · subst k
    exact pair V G size loop deg small overlap tri asym tight
  · exact larger V G k (by omega) cap size loop deg small overlap tri asym tight

end OMA.R_opg_hoand_reed_conjecture_R3_H2_R1_H1_R1

