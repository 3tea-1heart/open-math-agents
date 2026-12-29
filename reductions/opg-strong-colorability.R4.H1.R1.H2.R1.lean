import OMAReductions.R_opg_strong_colorability_R4_H1_R1
import Mathlib

-- Reduction opg-strong-colorability.R4.H1.R1.H2.R1 of step opg-strong-colorability.R4.H1.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_opg_strong_colorability_R4_H1_R1_H2_R1

open Finset

-- The block matrix in the parent by @MonMothma1ABY motivated the Hall argument.
-- https://github.com/lefttosolve2/open-math-agents/pull/362471
--
-- Work on slots indexed by block and old color. J omits the unique bad edge.
-- L and K are the two Hall sets obtained by trying to lower the cost at
-- opposite ends of an edge between colors o and h. The row conditions include
-- every unused color as a possible destination.
--
-- For two permutations a and b, an arc i to j means assigning a to i forces
-- a at j if j has just these two choices. Freeze two sets S and T with their
-- respective permutations l and t. An edge into a frozen set that precludes
-- b gives a source. An edge that precludes a gives a sink. The remaining
-- test is ordinary directed reachability, including paths of length zero.
-- The certificate uses only four permutations, independent of the block count.
--
-- H1 covers a full union of Hall sets. Every way to freeze just one block
-- already has a path from a source to a sink. H2 has a common missing color
-- supplied in at least three blocks and assumes only the binary obstruction.
-- These are sufficient conditions to be proved separately.

def H1 : Prop :=
  ∀ {B : Type} [Fintype B] [DecidableEq B] (D : ℕ), 2 ≤ D →
    let C := Fin (2*D)
    ∀ (J : B × C → B × C → Prop) [DecidableRel J] (X Y Z : B) (o h g : C),
    let N := fun i => univ.filter (J i)
    let m := fun i => ((N i).filter fun j => j.2 = h).card
    let r := m (Z,o)
    X ≠ Y → Z ≠ X → Z ≠ Y → o ≠ h → g ≠ o → g ≠ h →
    (∀ i j, J i j → J j i ∧ i.1 ≠ j.1 ∧ i.2 ≠ j.2) →
    (∀ i, (N i).card ≤ D) → (N (X,o)).card < D → (N (Y,o)).card < D →
    m (X,o) = 0 → m (Y,o) = 0 →
    2 ≤ r → r ≤ m (Z,g) →
    (∀ j, ¬J (Z,o) (j,g)) → (∀ j, ¬J (Z,g) (j,o)) →
    ∀ (W : B) (L K : Finset C), J (Z,o) (W,h) →
    let n := fun i => ((N i).filter fun j => j.2 = o).card
    let s := n (W,h)
    (o ∈ L ∧ g ∈ L ∧ h ∉ L ∧ D+r ≤ L.card+1 ∧
      ∀ a ∈ L, ((∃ j, J (Z,a) (j,o)) ∨ r ≤ m (Z,a)) ∧
        ∀ b ∉ L, b ≠ h → ∃ j, J (Z,a) (j,b)) →
    (h ∈ K ∧ o ∉ K ∧ D+s ≤ K.card+1 ∧
      ∀ a ∈ K, ((∃ j, J (W,a) (j,h)) ∨ J (X,o) (W,a) ∨ J (Y,o) (W,a) ∨ s ≤ n (W,a)) ∧
        ∀ b ∉ K, b ≠ o → ∃ j, J (W,a) (j,b)) →
    r+s ≤ (L ∩ K).card+2 → L ∪ K = univ →
    let A := fun i j (a b : Equiv.Perm C) => ∃ u v, J (i,u) (j,v) ∧ a u = b v
    (∀ P, P ≠ X → P ≠ Y → ∀ a b t : Equiv.Perm C, a o ≠ b o →
      ∃ i j, i ≠ P ∧ j ≠ P ∧ (i = X ∨ A i P b t) ∧ (j = Y ∨ A j P a t) ∧
        Relation.ReflTransGen (fun u v => u ≠ P ∧ v ≠ P ∧ A u v a b) i j) →
    ∃ (a b l t : Equiv.Perm C) (S T : Set B),
      let U := (S ∪ T)ᶜ
      let F := fun i c => (∃ k ∈ S, A i k c l) ∨ ∃ k ∈ T, A i k c t
      a o ≠ b o ∧ X ∈ U ∧ Y ∈ U ∧ (∀ i ∈ S, ∀ j ∈ T, ¬ A i j l t) ∧
      ∀ i ∈ U, i = X ∨ F i b →
      ∀ j ∈ U, j = Y ∨ F j a →
        ¬ Relation.ReflTransGen (fun i j => i ∈ U ∧ j ∈ U ∧ A i j a b) i j

def H2 : Prop :=
  ∀ {B : Type} [Fintype B] [DecidableEq B] (D : ℕ), 2 ≤ D →
    let C := Fin (2*D)
    ∀ (J : B × C → B × C → Prop) [DecidableRel J] (X Y Z : B) (o h g : C),
    let N := fun i => univ.filter (J i)
    let m := fun i => ((N i).filter fun j => j.2 = h).card
    let r := m (Z,o)
    X ≠ Y → Z ≠ X → Z ≠ Y → o ≠ h → g ≠ o → g ≠ h →
    (∀ i j, J i j → J j i ∧ i.1 ≠ j.1 ∧ i.2 ≠ j.2) →
    (∀ i, (N i).card ≤ D) → (N (X,o)).card < D → (N (Y,o)).card < D →
    m (X,o) = 0 → m (Y,o) = 0 →
    2 ≤ r → r ≤ m (Z,g) →
    (∀ j, ¬J (Z,o) (j,g)) → (∀ j, ¬J (Z,g) (j,o)) →
    ∀ (W : B) (L K : Finset C), J (Z,o) (W,h) →
    let n := fun i => ((N i).filter fun j => j.2 = o).card
    let s := n (W,h)
    (o ∈ L ∧ g ∈ L ∧ h ∉ L ∧ D+r ≤ L.card+1 ∧
      ∀ a ∈ L, ((∃ j, J (Z,a) (j,o)) ∨ r ≤ m (Z,a)) ∧
        ∀ b ∉ L, b ≠ h → ∃ j, J (Z,a) (j,b)) →
    (h ∈ K ∧ o ∉ K ∧ D+s ≤ K.card+1 ∧
      ∀ a ∈ K, ((∃ j, J (W,a) (j,h)) ∨ J (X,o) (W,a) ∨ J (Y,o) (W,a) ∨ s ≤ n (W,a)) ∧
        ∀ b ∉ K, b ≠ o → ∃ j, J (W,a) (j,b)) →
    r+s ≤ (L ∩ K).card+2 → (∃ d ∉ L ∪ K, ∃ H : Finset B, 3 ≤ H.card ∧
      ∀ j ∈ H, (∃ a ∈ L, J (Z,a) (j,d)) ∨ (∃ a ∈ K, J (W,a) (j,d))) →
    let A := fun i j (a b : Equiv.Perm C) => ∃ u v, J (i,u) (j,v) ∧ a u = b v
    (∀ a b : Equiv.Perm C, a o ≠ b o → Relation.ReflTransGen (fun i j => A i j a b) X Y) →
    ∃ (a b l t : Equiv.Perm C) (S T : Set B),
      let U := (S ∪ T)ᶜ
      let F := fun i c => (∃ k ∈ S, A i k c l) ∨ ∃ k ∈ T, A i k c t
      a o ≠ b o ∧ X ∈ U ∧ Y ∈ U ∧ (∀ i ∈ S, ∀ j ∈ T, ¬ A i j l t) ∧
      ∀ i ∈ U, i = X ∨ F i b →
      ∀ j ∈ U, j = Y ∨ F j a →
        ¬ Relation.ReflTransGen (fun i j => i ∈ U ∧ j ∈ U ∧ A i j a b) i j

variable {V : Type} [Fintype V] [DecidableEq V] {D : ℕ}
  {p : V → V} {R : V → V → Prop} [DecidableRel R]
  {c : V → Fin (2*D)} {x y z v : V} {β : Fin (2*D)}

-- Hall deficiency with one possibly invalid diagonal. Apply it on color
-- indices, with unrestricted rows for unused colors, including a fixed color.
lemma obstruction {C : Type} [Fintype C] [DecidableEq C] (A : C → Finset C) (q : C)
    (diag : ∀ a, a ≠ q → a ∈ A a)
    (fail : ¬ ∃ f : C → C, Function.Injective f ∧ ∀ a, f a ∈ A a) :
    ∃ L : Finset C, q ∈ L ∧ ∀ a ∈ L, ∀ b ∈ A a, b ∈ L ∧ b ≠ q := by
  have hn : ¬ ∀ S : Finset C, S.card ≤ (S.biUnion A).card := by
    intro h
    exact fail ((all_card_le_biUnion_card_iff_existsInjective' A).mp h)
  push Not at hn
  obtain ⟨L,h⟩ := hn
  have sub : L.erase q ⊆ L.biUnion A := by
    intro a ha
    obtain ⟨ne,hL⟩ := mem_erase.mp ha
    exact mem_biUnion.mpr ⟨a,hL,diag a ne⟩
  have low := card_le_card sub
  have hq : q ∈ L := by
    by_contra he
    rw [erase_eq_of_notMem he] at low
    omega
  have he : L.erase q = L.biUnion A := by
    apply eq_of_subset_of_card_le sub
    rw [card_erase_of_mem hq]
    omega
  refine ⟨L,hq,?_⟩
  intro a ha b hb
  have hm : b ∈ L.biUnion A := mem_biUnion.mpr ⟨a,ha,hb⟩
  rw [← he, mem_erase] at hm
  exact hm.symm

-- Replacing the unique positive contribution in a block strictly lowers cost.
lemma cheaper (M : V → ℕ) (d : V → Fin (2*D))
    (bd : ∀ i j, p i = p j → d i = d j → i = j) (cz : c z = c x)
    (pos : 0 < M z) (outside : ∀ i, p i ≠ p z → d i = c i)
    (small : ∀ i, p i = p z → d i = c x → M i < M z) :
    (∑ i, if d i = c x then M i else 0) < ∑ i, if c i = c x then M i else 0 := by
  let old := fun i => if c i = c x then M i else 0
  let newc := fun i => if d i = c x then M i else 0
  have one : ∃ u, p u = p z ∧ newc u < M z ∧
      ∀ i, p i = p z → i ≠ u → newc i = 0 := by
    by_cases h : ∃ i, p i = p z ∧ d i = c x
    · obtain ⟨u,hu,he⟩ := h
      refine ⟨u,hu,by simpa [newc,he] using small u hu he,?_⟩
      intro i hi ne
      exact if_neg (fun eq => ne (bd _ _ (hi.trans hu.symm) (eq.trans he.symm)))
    push Not at h
    exact ⟨z,rfl,by simpa [newc,h z rfl] using pos,fun i hi _ => if_neg (h i hi)⟩
  obtain ⟨u,hu,low,zero⟩ := one
  let e := Equiv.swap u z
  change (∑ i, newc i) < ∑ i, old i
  rw [← Equiv.sum_comp e old]
  have hlt : newc u < old (e u) := by simpa [e,old,cz] using low
  apply sum_lt_sum _ ⟨u,mem_univ _,hlt⟩
  intro i _
  by_cases eq : i = u
  · exact eq.symm ▸ hlt.le
  by_cases hi : p i = p z
  · rw [zero i hi eq]
    exact Nat.zero_le _
  have iz : i ≠ z := fun h => hi (congrArg p h)
  simp [e,Equiv.swap_apply_of_ne_of_ne eq iz,newc,old,outside i hi]

-- A matching respects the exceptional edge and freezes the protected color.
lemma no_improvement
    (sym : ∀ i j, R i j → R j i) (sep : ∀ i j, R i j → p i ≠ p j)
    (bc : ∀ i j, p i = p j → c i = c j → i = j)
    (sole : ∀ i j, R i j → c i = c j → (i = x ∧ j = y) ∨ (i = y ∧ j = x))
    (gx : ¬ (p x = p z ∧ c x ≠ β)) (gy : ¬ (p y = p z ∧ c y ≠ β))
    (ne : β ≠ c z)
    (ok : V → Prop) [DecidablePred ok]
    (best : ∀ d : V → Fin (2*D),
      (∀ i j, p i = p j → d i = d j → i = j) →
      (∀ i j, R i j → d i = d j → (i = x ∧ j = y) ∨ (i = y ∧ j = x)) →
      d x = c x → d y = c y → (∀ i, d i = β ↔ c i = β) →
      (∀ i, p i ≠ p z → d i = c i) → (∀ i, p i = p z → d i = c z → ok i) → False) :
    let A := fun a : Fin (2*D) => univ.filter fun b =>
      ∀ i, p i = p z → c i = a → a ≠ β →
        b ≠ β ∧ (b = c z → ok i) ∧ ∀ j, R i j → c j ≠ b
    ¬ ∃ f : Fin (2*D) → Fin (2*D), Function.Injective f ∧ ∀ a, f a ∈ A a := by
  intro A h
  obtain ⟨f,hi,hf⟩ := h
  let d := fun i => if p i = p z ∧ c i ≠ β then f (c i) else c i
  have at_row (i : V) (hp : p i = p z) (hn : c i ≠ β) :
      d i ≠ β ∧ (d i = c z → ok i) ∧ ∀ j, R i j → c j ≠ d i := by
    have hd : d i = f (c i) := if_pos ⟨hp,hn⟩
    rw [hd]
    exact (mem_filter.mp (hf (c i))).2 i hp rfl hn
  have off (i : V) (hp : p i ≠ p z) : d i = c i := if_neg (fun h => hp h.1)
  have hb (i : V) : d i = β ↔ c i = β := by
    by_cases hi : p i = p z ∧ c i ≠ β
    · exact iff_of_false (at_row i hi.1 hi.2).1 hi.2
    rw [show d i = c i from if_neg hi]
  have same (i j : V) (hp : p i = p j) (eq : d i = d j) : i = j := by
    apply bc i j hp
    by_cases h : p i = p z
    · have h' := hp.symm.trans h
      by_cases hbi : c i = β
      · exact hbi.trans ((hb j).mp (eq.symm.trans ((hb i).mpr hbi))).symm
      have hbj : c j ≠ β := fun hj => hbi ((hb i).mp (eq.trans ((hb j).mpr hj)))
      exact hi (by simpa [d,h,h',hbi,hbj] using eq)
    have h' : p j ≠ p z := fun e => h (hp.trans e)
    exact (off i h).symm.trans (eq.trans (off j h'))
  have fixed (i j : V) (r : R i j) (eq : d i = d j) : d i = c i := by
    by_cases h : p i = p z ∧ c i ≠ β
    · have out : p j ≠ p z := fun e => sep _ _ r (h.1.trans e.symm)
      exact False.elim ((at_row i h.1 h.2).2.2 j r ((off j out).symm.trans eq.symm))
    exact if_neg h
  have sd : ∀ i j, R i j → d i = d j → (i = x ∧ j = y) ∨ (i = y ∧ j = x) := by
    intro i j rij he
    exact sole i j rij ((fixed i j rij he).symm.trans
      (he.trans (fixed j i (sym i j rij) he.symm)))
  apply best d same sd (if_neg gx) (if_neg gy) hb off
  intro i hp he
  exact (at_row i hp (fun h => ne (((hb i).mpr h).symm.trans he))).2.1 he

-- Read all forced external incidences from the same Hall witness.
lemma pressure
    (sym : ∀ i j, R i j → R j i) (sep : ∀ i j, R i j → p i ≠ p j)
    (bc : ∀ i j, p i = p j → c i = c j → i = j)
    (sole : ∀ i j, R i j → c i = c j → (i = x ∧ j = y) ∨ (i = y ∧ j = x))
    (gx : ¬ (p x = p z ∧ c x ≠ β)) (gy : ¬ (p y = p z ∧ c y ≠ β))
    (ne : β ≠ c z)
    (ok : V → Prop)
    (best : ∀ d : V → Fin (2*D),
      (∀ i j, p i = p j → d i = d j → i = j) →
      (∀ i j, R i j → d i = d j → (i = x ∧ j = y) ∨ (i = y ∧ j = x)) →
      d x = c x → d y = c y → (∀ i, d i = β ↔ c i = β) →
      (∀ i, p i ≠ p z → d i = c i) → (∀ i, p i = p z → d i = c z → ok i) → False) :
    ∃ L : Finset (Fin (2*D)), c z ∈ L ∧ β ∉ L ∧
      (∀ a ∈ L, ∃ i, p i = p z ∧ c i = a) ∧
      (∀ i, p i = p z → c i ∈ L →
        ((∃ j, R i j ∧ c j = c z) ∨ ¬ok i) ∧
        ∀ b, b ∉ L → b ≠ β → ∃ j, R i j ∧ c j = b) := by
  classical
  let A := fun a : Fin (2*D) => univ.filter fun b =>
    ∀ i, p i = p z → c i = a → a ≠ β →
      b ≠ β ∧ (b = c z → ok i) ∧ ∀ j, R i j → c j ≠ b
  have fail : ¬ ∃ f : Fin (2*D) → Fin (2*D), Function.Injective f ∧ ∀ a, f a ∈ A a :=
    no_improvement sym sep bc sole gx gy ne ok best
  have diag : ∀ a, a ≠ c z → a ∈ A a := by
    intro a ha
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro i hi he hn
    refine ⟨hn,fun eq => False.elim (ha eq),?_⟩
    intro j hj eq
    rcases sole i j hj (he.trans eq.symm) with hh | hh
    · exact gx (hh.1 ▸ (show p i = p z ∧ c i ≠ β from ⟨hi,he.symm ▸ hn⟩))
    · exact gy (hh.1 ▸ (show p i = p z ∧ c i ≠ β from ⟨hi,he.symm ▸ hn⟩))
  obtain ⟨L,hx,hL⟩ := obstruction A (c z) diag fail
  have present : ∀ a ∈ L, ∃ i, p i = p z ∧ c i = a ∧ a ≠ β := by
    intro a ha
    by_contra h
    have allowed : c z ∈ A a := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro i hi eq hn
      exact False.elim (h ⟨i,hi,eq,hn⟩)
    exact (hL a ha (c z) allowed).2 rfl
  have hn : β ∉ L := by
    intro h
    obtain ⟨_,_,_,bad⟩ := present β h
    exact bad rfl
  refine ⟨L,hx,hn,?_,?_⟩
  · intro a ha
    obtain ⟨i,hi,eq,_⟩ := present a ha
    exact ⟨i,hi,eq⟩
  intro i hi ha
  have avail (b : Fin (2*D)) (hb : b ≠ β)
      (cost : b = c z → ok i) (miss : ¬ ∃ j, R i j ∧ c j = b) :
      b ∈ L ∧ b ≠ c z := by
    apply hL _ ha
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro k hk he _
    have ki : k = i := bc k i (hk.trans hi.symm) he
    subst k
    exact ⟨hb,cost,fun j hj eq => miss ⟨j,hj,eq⟩⟩
  constructor
  · by_cases ht : ¬ok i
    · exact Or.inr ht
    left
    by_contra miss
    exact (avail (c z) ne.symm (fun _ => of_not_not ht) miss).2 rfl
  · intro b hl hb
    by_contra miss
    exact hl (avail b hb (fun e => False.elim (hl (e.symm ▸ hx))) miss).1

omit [DecidableEq V] in
lemma reverse_cost (sym : ∀ i j, R i j → R j i) (d : V → Fin (2*D))
    (a b : Fin (2*D)) :
    (∑ i, if d i = a then (univ.filter fun j => R i j ∧ d j = b).card else 0) =
    ∑ i, if d i = b then (univ.filter fun j => R i j ∧ d j = a).card else 0 := by
  have f (s t : Fin (2*D)) (i : V) :
      (if d i = s then (univ.filter fun j => R i j ∧ d j = t).card else 0) =
      ∑ j : V, if d i = s ∧ R i j ∧ d j = t then 1 else 0 := by
    by_cases hi : d i = s
    · simp [hi, sum_boole]
    simp [hi]
  simp_rw [f]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have e : R j i ↔ R i j := ⟨sym j i, sym i j⟩
  simp only [e, and_comm, and_left_comm, and_assoc]

-- Moving h must also leave both ends of the bad edge without an h neighbor.
lemma beta_rows
    (sym : ∀ i j, R i j → R j i) (sep : ∀ i j, R i j → p i ≠ p j)
    (bc : ∀ i j, p i = p j → c i = c j → i = j)
    (sole : ∀ i j, R i j → c i = c j → (i = x ∧ j = y) ∨ (i = y ∧ j = x))
    (eq : c x = c y) (ne : β ≠ c x)
    (hx : ∀ i, R x i → c i ≠ β) (hy : ∀ i, R y i → c i ≠ β)
    (minim : ∀ d : V → Fin (2*D),
      (∀ i j, p i = p j → d i = d j → i = j) → d x = d y →
      (∀ i j, R i j → d i = d j → (i = x ∧ j = y) ∨ (i = y ∧ j = x)) →
      d x = c x → (∀ i, R x i → d i ≠ β) → (∀ i, R y i → d i ≠ β) →
      (∑ i, if c i = c x then (univ.filter fun j => R i j ∧ c j = β).card else 0) ≤
      ∑ i, if d i = c x then (univ.filter fun j => R i j ∧ d j = β).card else 0)
    (cv : c v = β) (pos : 0 < (univ.filter fun j => R v j ∧ c j = c x).card) :
    let M := fun i => (univ.filter fun j => R i j ∧ c j = c x).card
    ∃ L : Finset (Fin (2*D)), β ∈ L ∧ c x ∉ L ∧
      (∀ a ∈ L, ∃ i, p i = p v ∧ c i = a) ∧
      (∀ i, p i = p v → c i ∈ L →
        ((∃ j, R i j ∧ c j = β) ∨ R x i ∨ R y i ∨ M v ≤ M i) ∧
        ∀ b, b ∉ L → b ≠ c x → ∃ j, R i j ∧ c j = b) := by
  intro M
  let ok := fun i => M i < M v ∧ ¬ R x i ∧ ¬ R y i
  have gx : ¬(p x = p v ∧ c x ≠ c x) := fun h => h.2 rfl
  have gy : ¬(p y = p v ∧ c y ≠ c x) := fun h => h.2 eq.symm
  have test := pressure (z := v) sym sep bc sole gx gy (cv.symm ▸ ne.symm) ok
  have best : ∀ d : V → Fin (2*D),
      (∀ i j, p i = p j → d i = d j → i = j) →
      (∀ i j, R i j → d i = d j → (i = x ∧ j = y) ∨ (i = y ∧ j = x)) →
      d x = c x → d y = c y → (∀ i, d i = c x ↔ c i = c x) →
      (∀ i, p i ≠ p v → d i = c i) → (∀ i, p i = p v → d i = c v → ok i) → False := by
    intro d bd sd dx dy ha off allowed
    have nox : ∀ i, R x i → d i ≠ β := by
      intro i hi h
      by_cases hp : p i = p v
      · exact (allowed i hp (h.trans cv.symm)).2.1 hi
      exact hx i hi ((off i hp).symm.trans h)
    have noy : ∀ i, R y i → d i ≠ β := by
      intro i hi h
      by_cases hp : p i = p v
      · exact (allowed i hp (h.trans cv.symm)).2.2 hi
      exact hy i hi ((off i hp).symm.trans h)
    have h := minim d bd (dx.trans (eq.trans dy.symm)) sd dx nox noy
    rw [reverse_cost sym c, reverse_cost sym d] at h
    simp only [ha] at h
    have low := cheaper (c := c) (x := v) (z := v) M d bd rfl pos off
      (fun i hp he => (allowed i hp he).1)
    rw [cv] at low
    exact (not_lt_of_ge h) low
  obtain ⟨L,hv,hx',hp,hr⟩ := test best
  rw [cv] at hv hr
  refine ⟨L,hv,hx',hp,?_⟩
  intro i hi ha
  obtain ⟨h,hb⟩ := hr i hi ha
  refine ⟨?_,hb⟩
  rcases h with h|h
  · exact Or.inl h
  right
  unfold ok at h
  by_cases ht : M v ≤ M i
  · exact Or.inr (Or.inr ht)
  by_cases hu : R x i
  · exact Or.inl hu
  exact Or.inr (Or.inl (of_not_not (fun hn => h ⟨by omega,hu,hn⟩)))

-- Moving o with h fixed preserves the two absence conditions automatically.
lemma alpha_rows
    (sym : ∀ i j, R i j → R j i) (sep : ∀ i j, R i j → p i ≠ p j)
    (bc : ∀ i j, p i = p j → c i = c j → i = j)
    (sole : ∀ i j, R i j → c i = c j → (i = x ∧ j = y) ∨ (i = y ∧ j = x))
    (eq : c x = c y) (ne : β ≠ c x)
    (hx : ∀ i, R x i → c i ≠ β) (hy : ∀ i, R y i → c i ≠ β)
    (minim : ∀ d : V → Fin (2*D),
      (∀ i j, p i = p j → d i = d j → i = j) → d x = d y →
      (∀ i j, R i j → d i = d j → (i = x ∧ j = y) ∨ (i = y ∧ j = x)) →
      d x = c x → (∀ i, R x i → d i ≠ β) → (∀ i, R y i → d i ≠ β) →
      (∑ i, if c i = c x then (univ.filter fun j => R i j ∧ c j = β).card else 0) ≤
      ∑ i, if d i = c x then (univ.filter fun j => R i j ∧ d j = β).card else 0)
    (cz : c z = c x) (pos : 0 < (univ.filter fun j => R z j ∧ c j = β).card) :
    let M := fun i => (univ.filter fun j => R i j ∧ c j = β).card
    ∃ L : Finset (Fin (2*D)), c x ∈ L ∧ β ∉ L ∧
      (∀ a ∈ L, ∃ i, p i = p z ∧ c i = a) ∧
      (∀ i, p i = p z → c i ∈ L →
        ((∃ j, R i j ∧ c j = c x) ∨ M z ≤ M i) ∧
        ∀ b, b ∉ L → b ≠ β → ∃ j, R i j ∧ c j = b) := by
  intro M
  have gx : ¬(p x = p z ∧ c x ≠ β) := by
    intro h
    obtain ⟨j,hj⟩ := card_pos.mp pos
    have he := (mem_filter.mp hj).2
    exact hx j (bc _ _ h.1 cz.symm ▸ he.1) he.2
  have gy : ¬(p y = p z ∧ c y ≠ β) := by
    intro h
    obtain ⟨j,hj⟩ := card_pos.mp pos
    have he := (mem_filter.mp hj).2
    exact hy j (bc _ _ h.1 (eq.symm.trans cz.symm) ▸ he.1) he.2
  have test := pressure (z := z) sym sep bc sole gx gy (fun e => ne (e.trans cz))
    (fun i => M i < M z)
  suffices hs : ∀ d : V → Fin (2*D),
      (∀ i j, p i = p j → d i = d j → i = j) →
      (∀ i j, R i j → d i = d j → (i = x ∧ j = y) ∨ (i = y ∧ j = x)) →
      d x = c x → d y = c y → (∀ i, d i = β ↔ c i = β) →
      (∀ i, p i ≠ p z → d i = c i) → (∀ i, p i = p z → d i = c z → M i < M z) → False by
    simpa only [cz,not_lt] using test hs
  intro d bd sd dx dy hb off allowed
  have h := minim d bd (dx.trans (eq.trans dy.symm)) sd dx
    (fun i hi hn => hx i hi ((hb i).mp hn)) (fun i hi hn => hy i hi ((hb i).mp hn))
  simp only [hb] at h
  exact (not_lt_of_ge h) (cheaper (c := c) M d bd cz pos off
    (fun i hp he => allowed i hp (he.trans cz.symm)))

-- Repeated occurrences of the protected color enlarge each Hall set.
lemma slack {L : Finset (Fin (2*D))}
    (deg : (univ.filter (R z)).card ≤ D) (out : β ∉ L)
    (seen : ∀ b, b ∉ L → b ≠ β → ∃ j, R z j ∧ c j = b) :
    D + (univ.filter fun i => R z i ∧ c i = β).card ≤ L.card + 1 := by
  let N := univ.filter (R z)
  let B := univ.filter fun i => R z i ∧ c i = β
  have sub : B ⊆ N := fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩
  have inc : (insert β L)ᶜ ⊆ (N \ B).image c := by
    intro b hb
    have h := mem_compl.mp hb
    obtain ⟨y,hy,he⟩ := seen b (fun e => h (mem_insert_of_mem e))
      (fun e => h (mem_insert.mpr (Or.inl e)))
    refine mem_image.mpr ⟨y,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hy⟩,?_⟩,he⟩
    intro hy'
    exact h (mem_insert.mpr (Or.inl (he.symm.trans (mem_filter.mp hy').2.2)))
  have h := (card_le_card inc).trans card_image_le
  rw [card_compl,card_insert_of_notMem out,Fintype.card_fin,card_sdiff_of_subset sub] at h
  have := card_le_card sub
  change N.card ≤ D at deg
  change D + B.card ≤ _
  omega

lemma overlap {L K : Finset (Fin (2*D))} {r s : ℕ}
    (hl : D + r ≤ L.card+1) (hk : D + s ≤ K.card+1) :
    r+s ≤ (L ∩ K).card+2 := by
  have hi := card_union_add_card_inter L K
  have hu : (L ∪ K).card ≤ 2*D := by simpa using card_le_univ (L ∪ K)
  omega

-- Use the first choice precisely on the region reachable from a source.
lemma complete_two {W C : Type} (A : W → W → C → C → Prop)
    (sym : ∀ i j a b, A i j a b → A j i b a)
    (diag : ∀ i j a, ¬ A i j a a)
    (s t : W) {D' : Type} (w : C → D') (a b : C) (ab : w a ≠ w b)
    (U : Set W) (hs : s ∈ U) (ht : t ∈ U)
    (f : W → C)
    (outside : ∀ i ∉ U, ∀ j ∉ U, ¬ A i j (f i) (f j))
    (sep :
      let edge := fun i j => i ∈ U ∧ j ∈ U ∧ A i j a b
      ∀ i ∈ U, i = s ∨ (∃ k ∉ U, A i k b (f k)) →
      ∀ j ∈ U, j = t ∨ (∃ k ∉ U, A j k a (f k)) →
      ¬ Relation.ReflTransGen edge i j) :
    ∃ g : W → C, w (g s) ≠ w (g t) ∧ ∀ i j, ¬ A i j (g i) (g j) := by
  classical
  let edge := fun i j => i ∈ U ∧ j ∈ U ∧ A i j a b
  let L := fun i => i = s ∨ (∃ k ∉ U, A i k b (f k))
  let R := fun i => i = t ∨ (∃ k ∉ U, A i k a (f k))
  let cl := {j | ∃ i ∈ U, L i ∧ Relation.ReflTransGen edge i j}
  have start (i : W) (hi : i ∈ U) (h : L i) : i ∈ cl :=
    ⟨i,hi,h,Relation.ReflTransGen.refl⟩
  have stop (j : W) (hj : j ∈ U) (h : R j) : j ∉ cl := by
    rintro ⟨i,hi,hl,hpath⟩
    exact sep i hi hl j hj h hpath
  let g := fun i => if i ∈ U then (if i ∈ cl then a else b) else f i
  have ga (i : W) (hi : i ∈ U) (hl : i ∈ cl) : g i = a := by simp [g,hi,hl]
  have gb (i : W) (hi : i ∈ U) (hl : i ∉ cl) : g i = b := by simp [g,hi,hl]
  have gf (i : W) (hi : i ∉ U) : g i = f i := if_neg hi
  have cross (i j : W) (hi : i ∈ U) (hj : j ∉ U) : ¬ A i j (g i) (g j) := by
    rw [gf j hj]
    by_cases hl : i ∈ cl
    · rw [ga i hi hl]
      exact fun h => stop i hi (Or.inr ⟨j,hj,h⟩) hl
    · rw [gb i hi hl]
      exact fun h => hl (start i hi (Or.inr ⟨j,hj,h⟩))
  have go (i j : W) (hi : i ∈ U) (hj : j ∈ U) (hl : i ∈ cl) (hr : j ∉ cl) :
      ¬ A i j (g i) (g j) := by
    rw [ga i hi hl,gb j hj hr]
    intro h
    obtain ⟨v,hv,hv',hp⟩ := hl
    exact hr ⟨v,hv,hv',hp.tail (show edge i j from ⟨hi,hj,h⟩)⟩
  refine ⟨g,?_,?_⟩
  · rw [ga s hs (start s hs (Or.inl rfl)),gb t ht (stop t ht (Or.inl rfl))]
    exact ab
  intro i j
  by_cases hi : i ∈ U <;> by_cases hj : j ∈ U
  · by_cases hl : i ∈ cl <;> by_cases hr : j ∈ cl
    · rw [ga i hi hl,ga j hj hr]
      exact diag i j a
    · exact go i j hi hj hl hr
    · exact fun h => go j i hj hi hr hl (sym i j _ _ h)
    · rw [gb i hi hl,gb j hj hr]
      exact diag i j b
  · exact cross i j hi hj
  · exact fun h => cross j i hj hi (sym i j _ _ h)
  · rw [gf i hi,gf j hj]
    exact outside i hi j hj

-- Trying each of the two ordinary choices at one block recovers the full path.
lemma through_pivot {B C : Type}
    {A : B → B → C → C → Prop}
    (rev : ∀ i j a b, A i j a b → A j i b a)
    (diag : ∀ i j a, ¬ A i j a a)
    {X Y P : B} {a b : C}
    (pivot : ∀ t, ∃ i j, i ≠ P ∧ j ≠ P ∧ (i = X ∨ A i P b t) ∧ (j = Y ∨ A j P a t) ∧
      Relation.ReflTransGen (fun u v => u ≠ P ∧ v ≠ P ∧ A u v a b) i j) :
    Relation.ReflTransGen (fun i j => A i j a b) X Y := by
  let E := fun i j => A i j a b
  have walk (i j : B)
      (p : Relation.ReflTransGen (fun u v => u ≠ P ∧ v ≠ P ∧ E u v) i j) :
      Relation.ReflTransGen E X i → Relation.ReflTransGen E X j := by
    induction p with
    | refl => exact id
    | tail _ e ih => exact fun h => (ih h).tail e.2.2
  by_cases seen : Relation.ReflTransGen E X P
  · obtain ⟨i,j,_,_,hi,hj,p⟩ := pivot a
    have hj' : j = Y := hj.resolve_right (diag j P a)
    subst j
    apply walk i _ p
    rcases hi with rfl|e
    · exact .refl
    exact seen.tail (rev _ _ _ _ e)
  · obtain ⟨i,j,_,_,hi,hj,p⟩ := pivot b
    have hi' : i = X := hi.resolve_right (diag i P b)
    subst i
    have endj := walk X _ p .refl
    rcases hj with rfl|e
    · exact endj
    exact (seen (endj.tail e)).elim
-- More than 2D distinct rows cannot all be supplied by two slots.
lemma third_column {B C : Type} [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C]
    {J : B × C → B × C → Prop} [DecidableRel J]
    (sym : ∀ i j, J i j → J j i)
    (deg : ∀ i, (univ.filter (J i)).card ≤ D)
    {Z W : B} (zw : Z ≠ W)
    {L K : Finset C} (large : 2*D < L.card + K.card)
    {d : C}
    (hl : ∀ a ∈ L, ∃ j, J (Z,a) (j,d))
    (hk : ∀ a ∈ K, ∃ j, J (W,a) (j,d)) :
    ∃ H : Finset B, 3 ≤ H.card ∧
      ∀ j ∈ H, (∃ a ∈ L, J (Z,a) (j,d)) ∨ (∃ a ∈ K, J (W,a) (j,d)) := by
  classical
  let H := univ.filter fun j => (∃ a ∈ L, J (Z,a) (j,d)) ∨ (∃ a ∈ K, J (W,a) (j,d))
  let F := fun j => univ.filter (J (j,d))
  let X := L.image (fun a => (Z,a))
  let Y := K.image (fun a => (W,a))
  have sub : X ∪ Y ⊆ H.biUnion F := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      obtain ⟨j,hj⟩ := hl a ha
      exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,.inl ⟨a,ha,hj⟩⟩,
        mem_filter.mpr ⟨mem_univ _,sym _ _ hj⟩⟩
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      obtain ⟨j,hj⟩ := hk a ha
      exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,.inr ⟨a,ha,hj⟩⟩,
        mem_filter.mpr ⟨mem_univ _,sym _ _ hj⟩⟩
  have disj : Disjoint X Y := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,e⟩ := mem_image.mp hj
    exact zw (congrArg Prod.fst e.symm)
  have count : (X ∪ Y).card = L.card + K.card := by
    rw [card_union_of_disjoint disj]
    unfold X Y
    rw [card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e),
      card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e)]
  refine ⟨H,?_,fun j hj => (mem_filter.mp hj).2⟩
  have total : L.card+K.card ≤ H.card * D := calc
    _ = (X ∪ Y).card := count.symm
    _ ≤ (H.biUnion F).card := card_le_card sub
    _ ≤ ∑ j ∈ H, (F j).card := card_biUnion_le
    _ ≤ ∑ _ ∈ H, D := sum_le_sum (fun j _ => deg (j,d))
    _ = _ := by simp
  by_contra hn
  have h := Nat.mul_le_mul_right D (show H.card ≤ 2 by omega)
  omega

-- Lift permutations to the original vertices, including the omitted edge.
omit [Fintype V] [DecidableEq V] [DecidableRel R] in
lemma table_solution {J : (V × Fin (2*D)) → (V × Fin (2*D)) → Prop}
    (sole : ∀ i j, R i j → c i = c j → (i = x ∧ j = y) ∨ (i = y ∧ j = x))
    (bc : ∀ i j, p i = p j → c i = c j → i = j)
    (eq : c x = c y)
    (table : ∀ i j, R i j → c i ≠ c j → J (p i,c i) (p j,c j))
    (f : V → Equiv.Perm (Fin (2*D)))
    (diff : f (p x) (c x) ≠ f (p y) (c x))
    (avoid : ∀ i j, ¬ ∃ u v, J (i,u) (j,v) ∧ f i u = f j v) :
    ∃ d : V → Fin (2*D), (∀ i j, p i = p j → d i = d j → i = j) ∧
      ∀ i j, R i j → d i ≠ d j := by
  refine ⟨fun i => f (p i) (c i),?_,?_⟩
  · intro i j hp he
    change f (p i) (c i) = f (p j) (c j) at he
    apply bc i j hp
    rw [hp] at he
    exact (f (p j)).injective he
  intro i j hij he
  change f (p i) (c i) = f (p j) (c j) at he
  by_cases hc : c i = c j
  · rcases sole i j hij hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [← eq] at he
      exact diff he
    · rw [← eq] at he
      exact diff he.symm
  exact avoid (p i) (p j) ⟨c i,c j,table i j hij hc,he⟩

omit [DecidableEq V] in
lemma row_sizes {W C : Type} [Fintype W] [Fintype C] [DecidableEq W] [DecidableEq C]
    {e : V → W × C} (inj : Function.Injective e)
    (A : W × C → W × C → Prop) [DecidableRel A]
    (slots : ∀ u v, A u v ↔ ∃ i j, e i = u ∧ e j = v ∧ R i j ∧ (e i).2 ≠ (e j).2)
    {n : ℕ} (deg : ∀ i, (univ.filter (R i)).card ≤ n) :
    (∀ u, (univ.filter (A u)).card ≤ n) ∧
    (∀ i j, R i j → (e i).2 = (e j).2 → (univ.filter (A (e i))).card < n) := by
  have sub (i : V) : (univ.filter (A (e i))) ⊆
      ((univ.filter (R i)).filter fun j => (e i).2 ≠ (e j).2).image e := by
    intro v hv
    obtain ⟨i',j,ei,ej,r,h⟩ := (slots _ _).mp (mem_filter.mp hv).2
    obtain rfl := inj ei
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,r⟩,h⟩,ej⟩
  constructor
  · intro u
    by_cases hi : ∃ i, e i = u
    · obtain ⟨i,rfl⟩ := hi
      exact (card_le_card (sub i)).trans (card_image_le.trans ((card_filter_le _ _).trans (deg i)))
    have empty : univ.filter (A u) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨i,_,ei,_⟩ := (slots _ _).mp (mem_filter.mp hv).2
      exact hi ⟨i,ei⟩
    simp [empty]
  · intro i j hij he
    apply lt_of_le_of_lt ((card_le_card (sub i)).trans card_image_le)
    apply lt_of_lt_of_le _ (deg i)
    apply card_lt_card
    refine ⟨filter_subset _ _,?_⟩
    intro h
    exact (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ _,hij⟩))).2 he

-- Transferring the counts is lossless for distinct colors.
lemma count_slots {g : V → V × Fin (2*D)}
    (hg : Function.Injective g) (snd : ∀ i, (g i).2 = c i)
    {J : V × Fin (2*D) → V × Fin (2*D) → Prop} [DecidableRel J]
    (slots : ∀ u v, J u v ↔ ∃ i j, g i = u ∧ g j = v ∧ R i j ∧ c i ≠ c j)
    (i : V) (h : Fin (2*D)) (hne : c i ≠ h) :
    ((univ.filter (J (g i))).filter fun j => j.2 = h).card =
      (univ.filter fun j => R i j ∧ c j = h).card := by
  let T := univ.filter fun j => R i j ∧ c j = h
  have eq : ((univ.filter (J (g i))).filter fun j => j.2 = h) = T.image g := by
    ext u
    constructor
    · intro hu
      obtain ⟨hu',h'⟩ := mem_filter.mp hu
      obtain ⟨k,j,e,f,r,_⟩ := (slots _ _).mp (mem_filter.mp hu').2
      have ki := hg e
      subst k
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,r,by rw [← snd j,f,h']⟩,f⟩
    · intro hu
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
      obtain ⟨r,he⟩ := (mem_filter.mp hj).2
      have e := (slots _ _).mpr ⟨i,j,rfl,rfl,r,he.symm ▸ hne⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,e⟩,(snd j).trans he⟩
  rw [eq,card_image_of_injective _ hg]

omit [Fintype V] [DecidableEq V] [DecidableRel R] in
lemma project {g : V → V × Fin (2*D)}
    (hg : Function.Injective g) (snd : ∀ i, (g i).2 = c i)
    {J : V × Fin (2*D) → V × Fin (2*D) → Prop}
    (slots : ∀ u v, J u v ↔ ∃ i j, g i = u ∧ g j = v ∧ R i j ∧ c i ≠ c j)
    (i : V) (t : Fin (2*D)) (nt : c i ≠ t) :
    (∃ j, R i j ∧ c j = t) ↔ ∃ b, J (g i) (b,t) := by
  constructor
  · rintro ⟨j,r,h⟩
    exact ⟨(g j).1,(slots _ _).mpr ⟨i,j,rfl,Prod.ext rfl ((snd j).trans h),r,h.symm ▸ nt⟩⟩
  · rintro ⟨b,h⟩
    obtain ⟨k,j,e,f,hkj,_⟩ := (slots _ _).mp h
    have ki := hg e
    subst k
    exact ⟨j,hkj,(snd j).symm.trans (congrArg Prod.snd f)⟩

-- First solve the entire family admitting a single exceptional block.
-- A common omitted color requires the extra capacity bound in third_column.
lemma solve_table (h1 : H1) (h2 : H2) :
  ∀ {B : Type} [Fintype B] [DecidableEq B] (D : ℕ), 2 ≤ D →
    let C := Fin (2*D)
    ∀ (J : B × C → B × C → Prop) [DecidableRel J] (X Y Z : B) (o h g : C),
    let N := fun i => univ.filter (J i)
    let m := fun i => ((N i).filter fun j => j.2 = h).card
    let r := m (Z,o)
    X ≠ Y → Z ≠ X → Z ≠ Y → o ≠ h → g ≠ o → g ≠ h →
    (∀ i j, J i j → J j i ∧ i.1 ≠ j.1 ∧ i.2 ≠ j.2) →
    (∀ i, (N i).card ≤ D) → (N (X,o)).card < D → (N (Y,o)).card < D →
    m (X,o) = 0 → m (Y,o) = 0 →
    2 ≤ r → r ≤ m (Z,g) →
    (∀ j, ¬J (Z,o) (j,g)) → (∀ j, ¬J (Z,g) (j,o)) →
    ∀ (W : B) (L K : Finset C), J (Z,o) (W,h) →
    let n := fun i => ((N i).filter fun j => j.2 = o).card
    let s := n (W,h)
    (o ∈ L ∧ g ∈ L ∧ h ∉ L ∧ D+r ≤ L.card+1 ∧
      ∀ a ∈ L, ((∃ j, J (Z,a) (j,o)) ∨ r ≤ m (Z,a)) ∧
        ∀ b ∉ L, b ≠ h → ∃ j, J (Z,a) (j,b)) →
    (h ∈ K ∧ o ∉ K ∧ D+s ≤ K.card+1 ∧
      ∀ a ∈ K, ((∃ j, J (W,a) (j,h)) ∨ J (X,o) (W,a) ∨ J (Y,o) (W,a) ∨ s ≤ n (W,a)) ∧
        ∀ b ∉ K, b ≠ o → ∃ j, J (W,a) (j,b)) →
    ∃ f : B → Equiv.Perm C, f X o ≠ f Y o ∧
      ∀ i j, ¬ ∃ u v, J (i,u) (j,v) ∧ f i u = f j v := by
  classical
  intro B _ _ D hd C J _ X Y Z o h g N m r xy zx zy oh go gh
    shape deg dx dy mx my rr rg ng no W L K zw n s low high
  have sym : ∀ i j, J i j → J j i := fun i j e => (shape _ _ e).1
  have ps : 0 < s := by
    exact card_pos.mpr ⟨(Z,o),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,sym _ _ zw⟩,rfl⟩⟩
  have vl : D+r ≤ L.card+1 := low.2.2.2.1
  have vk : D+s ≤ K.card+1 := high.2.2.1
  have common : r+s ≤ (L ∩ K).card+2 := overlap vl vk
  let A := fun i j (a b : Equiv.Perm C) => ∃ u v, J (i,u) (j,v) ∧ a u = b v
  have rev : ∀ i j a b, A i j a b → A j i b a := by
    rintro i j a b ⟨u,v,h,e⟩
    exact ⟨v,u,sym _ _ h,e.symm⟩
  have diag : ∀ i j a, ¬ A i j a a := by
    rintro i j a ⟨u,v,h,e⟩
    exact (shape _ _ h).2.2 (a.injective e)
  have finish := complete_two A rev diag X Y (fun a => a o)
  by_cases reach : ∀ P, P ≠ X → P ≠ Y → ∀ a b t : Equiv.Perm C, a o ≠ b o →
      ∃ i j, i ≠ P ∧ j ≠ P ∧ (i = X ∨ A i P b t) ∧ (j = Y ∨ A j P a t) ∧
        Relation.ReflTransGen (fun u v => u ≠ P ∧ v ≠ P ∧ A u v a b) i j
  · have gate :
      ∃ (a b l t : Equiv.Perm C) (S T : Set B),
        let U := (S ∪ T)ᶜ
        let F := fun i c => (∃ k ∈ S, A i k c l) ∨ ∃ k ∈ T, A i k c t
        a o ≠ b o ∧ X ∈ U ∧ Y ∈ U ∧ (∀ i ∈ S, ∀ j ∈ T, ¬ A i j l t) ∧
        ∀ i ∈ U, i = X ∨ F i b →
        ∀ j ∈ U, j = Y ∨ F j a →
          ¬ Relation.ReflTransGen (fun i j => i ∈ U ∧ j ∈ U ∧ A i j a b) i j := by
      by_cases full : L ∪ K = univ
      · exact h1 D hd J X Y Z o h g xy zx zy oh go gh shape deg dx dy mx my rr rg ng no
          W L K zw low high common full reach
      obtain ⟨d,hd'⟩ : ∃ d, d ∉ L ∪ K := by
        by_contra! hh
        exact full (eq_univ_of_forall hh)
      have dl : d ∉ L := fun hl => hd' (mem_union_left _ hl)
      have dk : d ∉ K := fun hk => hd' (mem_union_right _ hk)
      have dh : d ≠ h := fun e => dk (e.symm ▸ high.1)
      have d0 : d ≠ o := fun e => dl (e.symm ▸ low.1)
      have force := third_column (D := D) sym deg (show Z ≠ W from (shape _ _ zw).2.1)
        (L := L) (K := K) (by omega) (d := d)
        (fun a ha => (low.2.2.2.2 a ha).2 d dl dh)
        (fun a ha => (high.2.2.2 a ha).2 d dk d0)
      exact h2 D hd J X Y Z o h g xy zx zy oh go gh shape deg dx dy mx my rr rg ng no
        W L K zw low high common ⟨d,hd',force⟩
        (fun a b ab => through_pivot rev diag (P := Z) (fun t => reach Z zx zy a b t ab))
    obtain ⟨a,b,l,t,S,T,gate⟩ := gate
    let U := (S ∪ T)ᶜ
    let f := fun k => if k ∈ S then l else t
    obtain ⟨ne,hX,hY,cross,cut⟩ := gate
    have mem (k : B) (hk : k ∉ U) (hs : k ∉ S) : k ∈ T :=
      (show k ∈ S ∨ k ∈ T from of_not_not hk).resolve_left hs
    have boundary (i j : B) (c : Equiv.Perm C)
        (hi : i = j ∨ (∃ k ∉ U, A i k c (f k))) :
        i = j ∨ ((∃ k ∈ S, A i k c l) ∨ ∃ k ∈ T, A i k c t) := by
      rcases hi with h|⟨k,hk,h⟩
      · exact .inl h
      right
      by_cases hs : k ∈ S
      · exact .inl ⟨k,hs,by simpa only [f,if_pos hs] using h⟩
      · exact .inr ⟨k,mem k hk hs,by simpa only [f,if_neg hs] using h⟩
    refine finish a b ne U hX hY f ?_ ?_
    · intro i hi j hj
      unfold f
      by_cases si : i ∈ S <;> by_cases sj : j ∈ S
      · rw [if_pos si,if_pos sj]
        exact diag _ _ _
      · rw [if_pos si,if_neg sj]
        exact cross i si j (mem j hj sj)
      · rw [if_neg si,if_pos sj]
        exact fun e => cross j sj i (mem i hi si) (rev i j t l e)
      · rw [if_neg si,if_neg sj]
        exact diag _ _ _
    · intro edge i hi fi j hj fj
      exact cut i hi (boundary i X _ fi) j hj (boundary j Y _ fj)
  obtain ⟨P,bad⟩ := not_forall.mp reach
  obtain ⟨px,bad⟩ := Classical.not_imp.mp bad
  obtain ⟨py,bad⟩ := Classical.not_imp.mp bad
  obtain ⟨a,bad⟩ := not_forall.mp bad
  obtain ⟨b,bad⟩ := not_forall.mp bad
  obtain ⟨t,bad⟩ := not_forall.mp bad
  obtain ⟨ab,blocked⟩ := Classical.not_imp.mp bad
  refine finish a b ab {u | u ≠ P} px.symm py.symm (fun _ => t) ?_ ?_
  · intro i _ j _
    exact diag i j t
  · intro edge i hi fi j hj fj path
    apply blocked
    refine ⟨i,j,hi,hj,?_,?_,path⟩
    · rcases fi with h|⟨k,hk,h⟩
      · exact Or.inl h
      have e : k = P := of_not_not hk
      exact Or.inr (e ▸ h)
    · rcases fj with h|⟨k,hk,h⟩
      · exact Or.inl h
      have e : k = P := of_not_not hk
      exact Or.inr (e ▸ h)

-- Embed vertices injectively as block and color pairs, leaving empty slots isolated.
set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → OMA.R_opg_strong_colorability_R4_H1_R1.H2 := by
  classical
  intro h1 h2 V _ _ D hd p R _ N B E _ sym sep deg _ _ x y xy _ c ec β ne hx hy
    best z cz zx zy M F two _ _ hv
  obtain ⟨bc,eq,sole⟩ := ec
  obtain ⟨v,pv,hf,no,large⟩ := hv
  obtain ⟨_,vo,ng⟩ := mem_filter.mp hf
  have mz : 0 < (univ.filter fun i => R z i ∧ c i = β).card :=
    lt_of_lt_of_le (by decide : 0 < 2) two
  obtain ⟨w,hw⟩ := card_pos.mp mz
  obtain ⟨zw,cw⟩ := (mem_filter.mp hw).2
  have vb : c v ≠ β := fun h => ng w zw (cw.trans h.symm)
  have sw : 0 < (univ.filter fun i => R w i ∧ c i = c x).card :=
    card_pos.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,sym _ _ zw,cz⟩⟩
  obtain ⟨L,lo,lh,lp,lr⟩ := alpha_rows sym sep bc sole eq ne hx hy
    (fun d bd de sd => best d ⟨bd,de,sd⟩) cz mz
  obtain ⟨K,kh,ko,kp,kr⟩ := beta_rows sym sep bc sole eq ne hx hy
    (fun d bd de sd => best d ⟨bd,de,sd⟩) cw sw
  have vl : c v ∈ L := by
    by_contra hn
    obtain ⟨j,e,h⟩ := (lr z rfl (cz.symm ▸ lo)).2 _ hn vb
    exact ng _ e h
  have cl := slack (deg z) lh (lr z rfl (cz.symm ▸ lo)).2
  have ck := slack (deg w) ko (kr w rfl (cw.symm ▸ kh)).2
  let e := fun i => (p i,c i)
  have inj : Function.Injective e :=
    fun i j h => bc i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  let J := fun u t => ∃ i j, e i = u ∧ e j = t ∧ R i j ∧ c i ≠ c j
  have slots : ∀ u t, J u t ↔ ∃ i j, e i = u ∧ e j = t ∧ R i j ∧ c i ≠ c j :=
    fun _ _ => Iff.rfl
  have edge : ∀ i j, R i j → c i ≠ c j → J (e i) (e j) :=
    fun i j h he => ⟨i,j,rfl,rfl,h,he⟩
  have shape : ∀ i j, J i j → J j i ∧ i.1 ≠ j.1 ∧ i.2 ≠ j.2 := by
    rintro _ _ ⟨i,j,rfl,rfl,r,h⟩
    exact ⟨edge j i (sym i j r) h.symm,sep i j r,h⟩
  have ez : e z = (p z,c x) := Prod.ext rfl cz
  have ev : e v = (p z,c v) := Prod.ext pv rfl
  have ey : e y = (p y,c x) := Prod.ext rfl eq.symm
  have ew : e w = (p w,β) := Prod.ext rfl cw
  have count := count_slots (c := c) inj (fun _ => rfl) slots
  have proj := project (c := c) inj (fun _ => rfl) slots
  have nzb : c z ≠ β := fun h => ne (h.symm.trans cz)
  have nwo : c w ≠ c x := fun h => ne (cw.symm.trans h)
  have nyb : c y ≠ β := fun h => ne (h.symm.trans eq.symm)
  have sizes := row_sizes inj J (fun _ _ => Iff.rfl) deg
  have mx : (univ.filter fun j => R x j ∧ c j = β).card = 0 := by
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr (fun i hi =>
      hx i (mem_filter.mp hi).2.1 (mem_filter.mp hi).2.2)
  have my : (univ.filter fun j => R y j ∧ c j = β).card = 0 := by
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr (fun i hi =>
      hy i (mem_filter.mp hi).2.1 (mem_filter.mp hi).2.2)
  have dx := sizes.2 x y xy eq
  have dy := sizes.2 y x (sym _ _ xy) eq.symm
  have hit : J (p z,c x) (p w,β) := by
    rw [← ez,← ew]
    exact edge _ _ zw (fun h => nwo (h.symm.trans cz))
  have lift : ∀ a b, R a b → c a ≠ c b → J (p a,c a) (p b,c b) := edge
  suffices sol : ∃ f : V → Equiv.Perm (Fin (2*D)), f (p x) (c x) ≠ f (p y) (c x) ∧
      ∀ i j, ¬ ∃ u v, J (i,u) (j,v) ∧ f i u = f j v by
    obtain ⟨f,hf,hf'⟩ := sol
    exact table_solution sole bc eq lift f hf hf'
  refine solve_table h1 h2 D hd J (p x) (p y) (p z) (c x) β (c v)
    (sep _ _ xy) zx zy ne.symm vo vb shape sizes.1 dx (ey ▸ dy)
    ?_ ?_ ?_ ?_ ?_ ?_ (p w) L K hit ?_ ?_
  all_goals try dsimp only
  · exact (count x β ne.symm).trans mx
  · rw [← ey]
    exact (count y β nyb).trans my
  · rw [← ez, count _ _ nzb]
    exact two
  · rw [← ez, ← ev, count _ _ nzb, count _ _ vb]
    exact large
  · intro j hj
    rw [← ez] at hj
    obtain ⟨a,ha,hca⟩ := (proj z _ (fun e => vo (e.symm.trans cz))).mpr ⟨j,hj⟩
    exact ng a ha hca
  · intro j hj
    rw [← ev] at hj
    obtain ⟨a,ha,hca⟩ := (proj v _ vo).mpr ⟨j,hj⟩
    exact no a ha hca
  · rw [← ez, count _ _ nzb]
    refine ⟨lo,vl,lh,cl,?_⟩
    intro a ha
    obtain ⟨i,hi,ci⟩ := lp a ha
    have ei : e i = (p z,a) := Prod.ext hi ci
    have ib : c i ≠ β := fun h => lh ((ci.symm.trans h) ▸ ha)
    rw [← ei, count _ _ ib]
    obtain ⟨hcost,hall⟩ := lr i hi (ci.symm ▸ ha)
    constructor
    · rcases hcost with ⟨j,hj,he⟩ | hcost
      · have ineq : c i ≠ c j := by
          intro hh
          rcases sole _ _ hj hh with h|h
          · exact zx (hi.symm.trans (congrArg p h.1))
          · exact zy (hi.symm.trans (congrArg p h.1))
        exact Or.inl ((proj i _ (he ▸ ineq)).mp ⟨j,hj,he⟩)
      exact Or.inr hcost
    · intro b hb hne
      exact (proj i b (fun h => hb ((ci.symm.trans h) ▸ ha))).mp (hall b hb hne)
  · rw [← ew, count _ _ nwo]
    refine ⟨kh,ko,ck,?_⟩
    intro a ha
    obtain ⟨i,hi,ci⟩ := kp a ha
    have ei : e i = (p w,a) := Prod.ext hi ci
    have io : c i ≠ c x := fun h => ko ((ci.symm.trans h) ▸ ha)
    rw [← ei, count _ _ io]
    obtain ⟨hcost,hall⟩ := kr i hi (ci.symm ▸ ha)
    constructor
    · rcases hcost with ⟨j,hj,he⟩|hi'|hi'|hi'
      · have ib : c i ≠ β := by
          intro hb
          rcases sole _ _ hj (hb.trans he.symm) with h|h
          · exact io (congrArg c h.1)
          · exact io ((congrArg c h.1).trans eq.symm)
        exact Or.inl ((proj i _ ib).mp ⟨j,hj,he⟩)
      · exact Or.inr (Or.inl (edge _ _ hi' io.symm))
      · rw [← ey]
        exact Or.inr (Or.inr (Or.inl (edge _ _ hi' (fun h => io (h.symm.trans eq.symm)))))
      exact Or.inr (Or.inr (Or.inr hi'))
    · intro b hb hne
      exact (proj i b (fun h => hb ((ci.symm.trans h) ▸ ha))).mp (hall b hb hne)

end OMA.R_opg_strong_colorability_R4_H1_R1_H2_R1

