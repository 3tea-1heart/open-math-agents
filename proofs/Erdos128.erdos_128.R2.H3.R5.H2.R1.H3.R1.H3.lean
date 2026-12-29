import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.FinCases
import Mathlib.Data.Nat.BitIndices

-- Credit: @Tina-Sprant
-- Upper bound on the number of isomorphism classes at order 12, H3 of #384102.
-- The known counts are listed at https://houseofgraphs.org/MTF .
-- For the one-vertex expansion method see J. Goedgebeur (2013), section 5.2.3,
-- https://backoffice.biblio.ugent.be/download/3235187/5754827#page=147 .
-- The tables and isomorphisms here were independently regenerated from K2.
-- The checker never needs the representatives to be pairwise nonisomorphic.

open Finset
namespace SmallMTF

private abbrev Graph (n : Nat) := Fin n → Fin n → Bool

private structure Clean {n : Nat} (F : Graph n) : Prop where
  loop : ∀ i, F i i = false
  symm : ∀ i j, F i j = F j i
  tri : ∀ i j k, F i j = true → F i k = true → F j k = true → False

private structure Full {n : Nat} (F : Graph n) : Prop extends Clean F where
  missing : ∀ i j, i ≠ j → F i j = false → ∃ k, F i k = true ∧ F j k = true

private def put {n : Nat} (F : Graph n) (x y i j : Fin n) :=
  F i j || decide (i = x ∧ j = y ∨ i = y ∧ j = x)

private theorem put_iff {n : Nat} {F : Graph n} {x y i j : Fin n} :
    put F x y i j = true ↔ F i j = true ∨ (i = x ∧ j = y ∨ i = y ∧ j = x) := by
  simp [put]

private theorem put_clean {n : Nat} {F : Graph n} (hf : Clean F)
    {x y : Fin n} (hne : x ≠ y) (hh : ¬∃ k, F x k = true ∧ F y k = true) :
    Clean (put F x y) := by
  have loop (i) : put F x y i i = false := by
    cases h : put F x y i i with
    | false => rfl
    | true =>
      rcases put_iff.mp h with e | ⟨e,f⟩ | ⟨e,f⟩
      · rw [hf.loop] at e; contradiction
      · exact (hne (e.symm.trans f)).elim
      · exact (hne (f.symm.trans e)).elim
  have flip (i j) (h : put F x y i j = true) : put F x y j i = true := by
    apply put_iff.mpr
    rcases put_iff.mp h with e | ⟨e,f⟩ | ⟨e,f⟩
    · exact Or.inl ((hf.symm j i).trans e)
    · exact Or.inr (Or.inr ⟨f,e⟩)
    · exact Or.inr (Or.inl ⟨f,e⟩)
  have no (k) (hx : put F x y x k = true) (hy : put F x y y k = true) : False := by
    apply hh
    refine ⟨k,?_,?_⟩
    · rcases put_iff.mp hx with h | ⟨_,rfl⟩ | ⟨h,_⟩
      · exact h
      · rw [loop] at hy; contradiction
      · exact (hne h).elim
    · rcases put_iff.mp hy with h | ⟨h,_⟩ | ⟨_,rfl⟩
      · exact h
      · exact (hne h.symm).elim
      · rw [loop] at hx; contradiction
  refine ⟨loop,?_,?_⟩
  · intro i j
    cases h : put F x y i j with
    | true => exact (flip i j h).symm
    | false =>
      cases e : put F x y j i with
      | false => rfl
      | true =>
        have bad := flip _ _ e
        rw [h] at bad; contradiction
  · intro i j k hij hik hjk
    rcases put_iff.mp hij with e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rcases put_iff.mp hik with f | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rcases put_iff.mp hjk with g | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact hf.tri _ _ _ e f g
        · exact no _ (flip _ _ hij) (flip _ _ hik)
        · exact no _ (flip _ _ hik) (flip _ _ hij)
      · exact no _ hij (flip _ _ hjk)
      · exact no _ (flip _ _ hjk) hij
    · exact no _ hik hjk
    · exact no _ hjk hik

private theorem complete {n : Nat} (F : Graph n) (hf : Clean F) :
    ∃ H : Graph n, Full H ∧ ∀ i j, F i j = true → H i j = true := by
  classical
  let pool := (univ : Finset (Graph n)).filter
    (fun H => Clean H ∧ ∀ i j, F i j = true → H i j = true)
  let edges (H : Graph n) := (univ : Finset (Fin n × Fin n)).filter
    (fun p => H p.1 p.2 = true)
  have hF : F ∈ pool := mem_filter.mpr ⟨mem_univ _,hf,fun _ _ h => h⟩
  obtain ⟨H,hH,hmax⟩ := pool.exists_max_image (fun A => (edges A).card) ⟨_,hF⟩
  obtain ⟨hclean,hsub⟩ := (mem_filter.mp hH).2
  refine ⟨H,⟨hclean,?_⟩,hsub⟩
  intro i j hne hn
  by_contra h
  have hmore : put H i j ∈ pool := mem_filter.mpr
    ⟨mem_univ _,put_clean hclean hne h,fun a b e => put_iff.mpr (Or.inl (hsub a b e))⟩
  have lt : edges H ⊂ edges (put H i j) := by
    constructor
    · intro p hp
      exact mem_filter.mpr ⟨mem_univ _,put_iff.mpr (Or.inl (mem_filter.mp hp).2)⟩
    · intro rev
      have hij : (i,j) ∈ edges (put H i j) :=
        mem_filter.mpr ⟨mem_univ _,put_iff.mpr (Or.inr (Or.inl ⟨rfl,rfl⟩))⟩
      have e : H i j = true := (mem_filter.mp (rev hij)).2
      rw [hn] at e; contradiction
  exact (not_lt_of_ge (hmax _ hmore)) (card_lt_card lt)

private def Good {n : Nat} (F : Graph n) (v : Fin n) : Prop :=
  (∀ x y, (∀ z, F x z = F y z) → x = y) ∨
    ∃ x, x ≠ v ∧ ∀ z, F x z = F v z

private theorem good_vertex {n : Nat} (F : Graph (n+1)) : ∃ v, Good F v := by
  by_cases he : ∀ x y, (∀ z, F x z = F y z) → x = y
  · exact ⟨Fin.last n,Or.inl he⟩
  · by_contra h
    apply he
    intro x y hxy
    by_contra hne
    exact h ⟨y,Or.inr ⟨x,hne,hxy⟩⟩

private def liftPerm {n : Nat} (e : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) where
  toFun := Fin.lastCases (motive := fun _ => Fin (n+1)) (Fin.last n) (fun i => (e i).castSucc)
  invFun := Fin.lastCases (motive := fun _ => Fin (n+1)) (Fin.last n) (fun i => (e.symm i).castSucc)
  left_inv := by intro i; cases i using Fin.lastCases <;> simp
  right_inv := by intro i; cases i using Fin.lastCases <;> simp

private theorem lift_here {n : Nat} (e : Equiv.Perm (Fin n)) (i : Fin n) :
    liftPerm e i.castSucc = (e i).castSucc := by simp [liftPerm]

private theorem lift_last {n : Nat} (e : Equiv.Perm (Fin n)) :
    liftPerm e (Fin.last n) = Fin.last n := by simp [liftPerm]

private theorem mask_exists (n : Nat) (f : Fin n → Bool) :
    ∃ s : Nat, s < 2 ^ n ∧ ∀ i : Fin n, s.testBit i.val = f i := by
  induction n with
  | zero => exact ⟨0,by decide,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨s,hs,H⟩ := ih (fun i => f i.castSucc)
    cases e : f (Fin.last n) with
    | false =>
      refine ⟨s,by rw [pow_succ];omega,?_⟩
      intro i
      cases i using Fin.lastCases with
      | last => exact (Nat.testBit_lt_two_pow hs).trans e.symm
      | cast i => exact H i
    | true =>
      refine ⟨2^n+s,by rw [pow_succ];omega,?_⟩
      intro i
      cases i using Fin.lastCases with
      | last => simp [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow hs,e]
      | cast i => exact (Nat.testBit_two_pow_add_gt i.isLt s).trans (H i)

private def row (a i : Nat) := (a >>> (12 * i)) &&& 4095
private def arc (a i j : Nat) := (row a i).testBit j

private def InBook {n : Nat} (F : Graph n) (L : List Nat) :=
  ∃ a ∈ L, ∃ e : Equiv.Perm (Fin n), ∀ i j, F (e i) (e j) = arc a i.val j.val

private def ListsAll (n : Nat) (L : List Nat) :=
  ∀ F : Graph n, Full F → InBook F L

private def renameGraph {n : Nat} (F : Graph n) (p : Equiv.Perm (Fin n)) : Graph n :=
  fun i j => F (p i) (p j)

private theorem full_rename {n : Nat} {F : Graph n} (h : Full F)
    (p : Equiv.Perm (Fin n)) : Full (renameGraph F p) := by
  refine ⟨⟨fun i => h.loop _,fun i j => h.symm _ _,fun i j k => h.tri _ _ _⟩,?_⟩
  intro i j hne hij
  obtain ⟨k,hi,hj⟩ := h.missing (p i) (p j) (p.injective.ne hne) hij
  refine ⟨p.symm k,?_⟩
  simpa only [renameGraph,Equiv.apply_symm_apply] using And.intro hi hj

private theorem good_rename {n : Nat} {F : Graph n} {v : Fin n} (h : Good F v)
    (p : Equiv.Perm (Fin n)) (x : Fin n) (he : p x = v) :
    Good (renameGraph F p) x := by
  rcases h with h | ⟨y,hy,ht⟩
  · left
    intro i j eq
    apply p.injective
    apply h
    intro z
    simpa only [renameGraph,Equiv.apply_symm_apply] using eq (p.symm z)
  · right
    refine ⟨p.symm y,?_,?_⟩
    · intro eq
      apply hy
      rw [← he,← eq,p.apply_symm_apply]
    · intro z
      simp only [renameGraph,p.apply_symm_apply,he,ht]

private def deletion {n : Nat} (F : Graph (n+1)) : Graph n :=
  fun i j => F i.castSucc j.castSucc

private theorem del_clean {n : Nat} {F : Graph (n+1)} (hf : Full F) :
    Clean (deletion F) :=
  ⟨fun i => hf.loop i.castSucc,fun i j => hf.symm i.castSucc j.castSucc,
   fun i j k => hf.tri i.castSucc j.castSucc k.castSucc⟩

-- Once F loses its last vertex, complete the remaining triangle-free graph.
-- Newly inserted edges can only join two former neighbors of that vertex.
private theorem restored {n : Nat} {F : Graph (n+1)} (hf : Full F)
    {H : Graph n} (hh : Full H)
    (sub : ∀ i j, deletion F i j = true → H i j = true) (i j : Fin n) :
    F i.castSucc j.castSucc = (H i j && !(F i.castSucc (Fin.last n) &&
      F j.castSucc (Fin.last n))) := by
  cases hij : F i.castSucc j.castSucc with
  | true =>
    have h : H i j = true := sub i j hij
    have hn : ¬ (F i.castSucc (Fin.last n) = true ∧ F j.castSucc (Fin.last n) = true) :=
      fun h => hf.tri _ _ _ hij h.1 h.2
    have zero : (F i.castSucc (Fin.last n) && F j.castSucc (Fin.last n)) = false := by
      cases e : (F i.castSucc (Fin.last n) && F j.castSucc (Fin.last n)) with
      | false => rfl
      | true => exact (hn (Bool.and_eq_true_iff.mp e)).elim
    rw [h,zero]
    rfl
  | false =>
    cases h : H i j with
    | false => rfl
    | true =>
      have ne : i.castSucc ≠ j.castSucc := by
        intro eq
        have eq' : i = j := Fin.castSucc_inj.mp eq
        rw [eq',hh.loop] at h; contradiction
      obtain ⟨k,a,b⟩ := hf.missing _ _ ne hij
      cases k using Fin.lastCases with
      | last => rw [a,b]; rfl
      | cast k => exact (hh.tri _ _ _ h (sub i k a) (sub j k b)).elim

private structure Parent {n : Nat} (F : Graph (n+1)) (a : Nat) : Prop where
  full : Full F
  good : Good F (Fin.last n)
  edges : ∀ i j : Fin n, F i.castSucc j.castSucc =
    (arc a i.val j.val && !(F i.castSucc (Fin.last n) && F j.castSucc (Fin.last n)))

private theorem previous {n : Nat} {L : List Nat} (old : ListsAll n L)
    (F : Graph (n+1)) (hf : Full F) :
    ∃ a ∈ L, ∃ p : Equiv.Perm (Fin (n+1)), Parent (renameGraph F p) a := by
  obtain ⟨v,hv⟩ := good_vertex F
  let q := Equiv.swap (Fin.last n) v
  have hq := full_rename hf q
  obtain ⟨H,hH,sub⟩ := complete _ (del_clean hq)
  obtain ⟨a,ha,e,he⟩ := old H hH
  let p := (liftPerm e).trans q
  have hp : p (Fin.last n) = v := by simp [p,q,lift_last]
  refine ⟨a,ha,p,full_rename hf p,good_rename hv p _ hp,?_⟩
  intro i j
  have h := restored hq hH sub (e i) (e j)
  rw [he] at h
  simpa only [renameGraph,p,Equiv.trans_apply,lift_here,lift_last] using h

private def Neighborhood {n : Nat} (F : Graph (n+1)) (s : Nat) :=
  ∀ i : Fin n, s.testBit i.val = F i.castSucc (Fin.last n)

private theorem equation {n a s : Nat} {F : Graph (n+1)}
    (h : Parent F a) (hs : Neighborhood F s) (i j : Fin n) :
    F i.castSucc j.castSucc =
      (arc a i.val j.val && !(s.testBit i.val && s.testBit j.val)) := by
  rw [h.edges,hs,hs]

private theorem clone_row {n a : Nat} {F : Graph (n+1)}
    (h : Parent F a) (i : Fin n)
    (hi : ∀ z, F i.castSucc z = F (Fin.last n) z) : Neighborhood F (row a i.val) := by
  intro j
  have hx : F i.castSucc (Fin.last n) = false := (hi _).trans (h.full.loop _)
  change arc a i.val j.val = _
  rw [h.full.symm,← hi,h.edges,hx]
  simp

-- The rejection tests describe small sets of forbidden neighborhood bits.
-- An undominated old vertex or a destroyed common neighborhood violates
-- maximality. Equality of two old rows violates the choice of deletion.
private def Separate {n : Nat} (F : Graph n) : Prop :=
  ∀ i j, (∀ z, F i z = F j z) → i = j

private theorem old_true {n a s : Nat} {F : Graph (n+1)}
    (h : Parent F a) (hs : Neighborhood F s) (i j : Fin n)
    (he : F i.castSucc j.castSucc = true) : arc a i.val j.val = true := by
  rw [equation h hs] at he
  exact (Bool.and_eq_true_iff.mp he).1

private theorem last_ne {n : Nat} (i : Fin n) : i.castSucc ≠ Fin.last n := by
  intro he
  have h : i.val = n := congrArg Fin.val he
  exact i.isLt.ne h

private theorem distinct_old {n : Nat} {i j : Fin n} (h : i ≠ j) :
    i.castSucc ≠ j.castSucc := fun e => h (Fin.castSucc_inj.mp e)

section
variable {n a s : Nat} {F : Graph (n+1)}
  (h : Parent F a) (hs : Neighborhood F s)
include h hs

private theorem dominated (i : Fin n)
    (hi : s.testBit i.val = false)
    (hd : ∀ k : Fin n, arc a i.val k.val = true → s.testBit k.val = false) :
    False := by
  obtain ⟨k,ik,vk⟩ := h.full.missing _ _ (last_ne i) ((hs i).symm.trans hi)
  cases k using Fin.lastCases with
  | last => rw [h.full.loop] at vk; contradiction
  | cast k =>
    have hz := hd k (old_true h hs i k ik)
    rw [hs,h.full.symm,vk] at hz
    contradiction

private theorem witnessed (i j : Fin n) (ne : i ≠ j)
    (hm : arc a i.val j.val = false)
    (hi : s.testBit i.val = true) (hj : s.testBit j.val = false)
    (hd : ∀ k : Fin n, arc a i.val k.val = true → arc a j.val k.val = true →
      s.testBit k.val = true) : False := by
  have hf : F i.castSucc j.castSucc = false := by rw [equation h hs,hm];rfl
  obtain ⟨k,ik,jk⟩ := h.full.missing _ _ (distinct_old ne) hf
  cases k using Fin.lastCases with
  | last => rw [hs,jk] at hj; contradiction
  | cast k =>
    have hk := hd k (old_true h hs i k ik) (old_true h hs j k jk)
    rw [equation h hs,hi,hk] at ik
    simp at ik

private theorem same_inside (sep : Separate F) (i j : Fin n) (ne : i ≠ j)
    (hi : s.testBit i.val = true) (hj : s.testBit j.val = true)
    (hd : ∀ k : Fin n, arc a i.val k.val ≠ arc a j.val k.val →
      s.testBit k.val = true) : False := by
  apply distinct_old ne
  apply sep
  intro k
  cases k using Fin.lastCases with
  | last => rw [← hs,← hs,hi,hj]
  | cast k =>
    rw [equation h hs,equation h hs,hi,hj]
    cases hk : s.testBit k.val with
    | true => simp
    | false =>
      have eq : arc a i.val k.val = arc a j.val k.val := by
        by_contra he
        have hp := hd k he
        rw [hk] at hp; contradiction
      rw [eq]

private theorem same_outside (sep : Separate F) (i j : Fin n) (ne : i ≠ j)
    (he : row a i.val = row a j.val)
    (hi : s.testBit i.val = false) (hj : s.testBit j.val = false) : False := by
  apply distinct_old ne
  apply sep
  intro k
  cases k using Fin.lastCases with
  | last => rw [← hs,← hs,hi,hj]
  | cast k => rw [equation h hs,equation h hs,hi,hj];simp only [arc,he]
end

private def stamp (i : Nat) : Nat := 1 <<< i
private theorem stamp_bit (i : Nat) : (stamp i).testBit i = true := by
  simp [stamp,Nat.shiftLeft_eq]

private def allSets (n : Nat) := 2^(2^n)-1
private theorem all_bit {n s : Nat} (hs : s < 2^n) :
    (allSets n).testBit s = true := by simp [allSets,hs]

-- Column i lists every subset of an eleven-element set containing i.
private def column (i : Nat) : Nat :=
  match i with
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000
  | 6 => 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000
  | 7 => 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000
  | 8 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000
  | 9 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 10 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked_columns :
    ((List.range 11).all fun i => (List.range 2048).all fun s =>
      (column i).testBit s == s.testBit i) = true := by
  decide +kernel

private theorem column_ok (i : Fin 11) (s : Fin 2048) :
    (column i.val).testBit s.val = s.val.testBit i.val :=
  beq_iff_eq.mp (List.all_eq_true.mp
    (List.all_eq_true.mp checked_columns _ (List.mem_range.mpr i.isLt)) _
    (List.mem_range.mpr s.isLt))


private def opposing (yes no i : Nat) :=
  (if yes.testBit i then allSets 11 ^^^ column i else 0) |||
  (if no.testBit i then column i else 0)

private def unionBits (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | i::is => f i ||| unionBits f is

private theorem union_bit {f : Nat → Nat} {xs : List Nat} {i s : Nat}
    (hi : i ∈ xs) (h : (f i).testBit s = true) : (unionBits f xs).testBit s = true := by
  induction xs with
  | nil => simp at hi
  | cons j xs ih =>
    rw [unionBits,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp hi with rfl | hh
    · exact Or.inl h
    · exact Or.inr (ih hh)

private def avoid (n yes no : Nat) : Nat := unionBits (opposing yes no) (List.range n)

private theorem required {n yes no s : Nat} (hn : n ≤ 11) (hs : s < 2^11)
    (hf : (avoid n yes no).testBit s = false) (i : Fin n) :
    (yes.testBit i.val = true → s.testBit i.val = true) ∧
    (no.testBit i.val = true → s.testBit i.val = false) := by
  have neg (hb : (opposing yes no i.val).testBit s = true) : False := by
    have hp : (avoid n yes no).testBit s = true :=
      union_bit (List.mem_range.mpr i.isLt) hb
    rw [hf] at hp; contradiction
  have hc : (column i.val).testBit s = s.testBit i.val :=
    column_ok ⟨i.val,lt_of_lt_of_le i.isLt hn⟩ ⟨s,hs⟩
  constructor
  · intro hy
    cases e : s.testBit i.val with
    | true => rfl
    | false =>
      apply False.elim
      apply neg
      rw [opposing,if_pos hy,Nat.testBit_or,Nat.testBit_xor,hc,all_bit hs,e]
      rfl
  · intro hy
    cases e : s.testBit i.val with
    | false => rfl
    | true =>
      apply False.elim
      apply neg
      rw [opposing,if_pos hy,Nat.testBit_or,hc,e,Bool.or_true]

private def screen (n a i j k : Nat) : Nat :=
  if i < n ∧ j < n ∧ i ≠ j then
    match k with
    | 0 => avoid n 0 (stamp i ||| row a i)
    | 1 => if arc a i j then allSets n
           else avoid n (stamp i ||| (row a i &&& row a j)) (stamp j)
    | 2 => avoid n (stamp i ||| stamp j ||| (row a i ^^^ row a j)) 0
    | _ => if row a i = row a j then avoid n 0 (stamp i ||| stamp j)
           else allSets n
  else allSets n

private theorem screen_ok {n a s : Nat} {F : Graph (n+1)} (h : Parent F a)
    (hs : Neighborhood F s) (sep : Separate F) (hn : n ≤ 11) (hv : s < 2^n)
    (u v k : Nat) : (screen n a u v k).testBit s = true := by
  have hbound : s < 2^11 := hv.trans_le (Nat.pow_le_pow_right (by decide) hn)
  unfold screen
  split
  · rename_i hu
    obtain ⟨hu,hv',hne⟩ := hu
    let i : Fin n := ⟨u,hu⟩
    let j : Fin n := ⟨v,hv'⟩
    have ne : i ≠ j := fun h => hne (congrArg Fin.val h)
    split
    · cases e : (avoid n 0 (stamp u ||| row a u)).testBit s with
      | true => rfl
      | false =>
        have t := required hn hbound e
        apply False.elim
        apply dominated h hs i ((t i).2 (by rw [Nat.testBit_or];exact Bool.or_eq_true_iff.mpr (Or.inl (stamp_bit _))))
        intro z hz
        exact (t z).2 (by rw [Nat.testBit_or];exact Bool.or_eq_true_iff.mpr (Or.inr hz))
    · cases he : arc a u v with
      | true => exact all_bit hv
      | false =>
        change (avoid n (stamp u ||| (row a u &&& row a v)) (stamp v)).testBit s = true
        cases e : (avoid n (stamp u ||| (row a u &&& row a v)) (stamp v)).testBit s with
        | true => rfl
        | false =>
          have t := required hn hbound e
          apply False.elim
          refine witnessed h hs i j ne he ((t i).1 ?_) ((t j).2 (stamp_bit v)) ?_
          · simp [Nat.testBit_or,i,stamp_bit]
          · intro z hx hy
            apply (t z).1
            rw [Nat.testBit_or,Nat.testBit_and]
            exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨hx,hy⟩))
    · cases e : (avoid n (stamp u ||| stamp v ||| (row a u ^^^ row a v)) 0).testBit s with
      | true => rfl
      | false =>
        have t := required hn hbound e
        apply False.elim
        refine same_inside h hs sep i j ne ((t i).1 ?_) ((t j).1 ?_) ?_
        · simp [Nat.testBit_or,i,stamp_bit]
        · simp [Nat.testBit_or,j,stamp_bit]
        · intro z hz
          apply (t z).1
          rw [Nat.testBit_or,Nat.testBit_xor]
          apply Bool.or_eq_true_iff.mpr
          right
          change (arc a i.val z.val ^^ arc a j.val z.val) = true
          exact (show ∀ x y : Bool, x ≠ y → (x ^^ y) = true by decide) _ _ hz
    · split
      · rename_i he
        cases e : (avoid n 0 (stamp u ||| stamp v)).testBit s with
        | true => rfl
        | false =>
          have t := required hn hbound e
          apply False.elim
          exact same_outside h hs sep i j ne he ((t i).2 (by simp [Nat.testBit_or,i,stamp_bit]))
            ((t j).2 (by simp [Nat.testBit_or,j,stamp_bit]))
      · exact all_bit hv
  · exact all_bit hv

-- A row names a graph at one order, a list of exclusion tests and a list of
-- surviving neighborhoods, each with a bijection to a graph at the next order.
private abbrev Record := Nat × List Nat × List Nat

private def keep (n a : Nat) : List Nat → Nat
  | [] => allSets n
  | w :: ws => screen n a (w &&& 15) ((w >>> 4) &&& 15) (w >>> 8) &&& keep n a ws

private theorem retained {n a s : Nat} {F : Graph (n+1)}
    (h : Parent F a) (hs : Neighborhood F s) (sep : Separate F)
    (hn : n ≤ 11) (hv : s < 2^n) (xs : List Nat) :
    (keep n a xs).testBit s = true := by
  induction xs with
  | nil => exact all_bit hv
  | cons w ws ih =>
    rw [keep,Nat.testBit_and,screen_ok h hs sep hn hv,ih]
    rfl

private def clones (n a : Nat) := unionBits (fun i => stamp (row a i)) (List.range n)
private def tests (n a : Nat) (xs : List Nat) := keep n a xs ||| clones n a

private theorem supported {n a : Nat} {F : Graph (n+1)}
    (h : Parent F a) (hn : n ≤ 11) (xs : List Nat) :
    ∃ s, Neighborhood F s ∧ (tests n a xs).testBit s = true := by
  rcases h.good with sep | ⟨u,ne,he⟩
  · obtain ⟨s,hv,hs⟩ := mask_exists n (fun i => F i.castSucc (Fin.last n))
    refine ⟨s,hs,?_⟩
    rw [tests,Nat.testBit_or,retained h hs sep hn hv,Bool.true_or]
  · cases u using Fin.lastCases with
    | last => exact (ne rfl).elim
    | cast i =>
      refine ⟨_,clone_row h i he,?_⟩
      rw [tests,Nat.testBit_or,Bool.or_eq_true]
      right
      exact union_bit (List.mem_range.mpr i.isLt) (stamp_bit _)

private def child (n a s i j : Nat) : Bool :=
  if i < n then
    if j < n then arc a i j && !(s.testBit i && s.testBit j)
    else s.testBit i
  else if j < n then s.testBit j else false

private theorem child_exact {n a s : Nat} {F : Graph (n+1)}
    (h : Parent F a) (hs : Neighborhood F s) (i j : Fin (n+1)) :
    F i j = child n a s i.val j.val := by
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last => simp [child,h.full.loop]
    | cast j =>
      simp only [child,Fin.val_last,Fin.val_castSucc,lt_self_iff_false,if_false,j.isLt,if_true]
      exact (h.full.symm _ _).trans (hs j).symm
  | cast i =>
    cases j using Fin.lastCases with
    | last =>
      simp only [child,Fin.val_last,Fin.val_castSucc,lt_self_iff_false,if_false,i.isLt,if_true]
      exact (hs i).symm
    | cast j =>
      simp only [child,Fin.val_castSucc,i.isLt,j.isLt,if_true]
      exact equation h hs i j

private def pattern (w : Nat) := w &&& 2047
private def target (w : Nat) := (w >>> 11) &&& 255
private def imageAt (w i : Nat) := (w >>> (19+4*i)) &&& 15
private def sourceAt (w i : Nat) := (w >>> (67+4*i)) &&& 15

private def certify (n a b w : Nat) :=
  (List.range (n+1)).all fun i =>
    let x := imageAt w i
    let y := sourceAt w i
    decide (x < n+1 ∧ y < n+1 ∧ sourceAt w x = i ∧ imageAt w y = i) &&
    (List.range (n+1)).all fun j =>
      child n a (pattern w) i j == arc b x (imageAt w j)

private def accepts (n a : Nat) (L : List Nat) (w : Nat) : Bool :=
  match L[target w]? with
  | none => false
  | some b => certify n a b w

private theorem accepted {n a w : Nat} {F : Graph (n+1)}
    (h : Parent F a) (hs : Neighborhood F (pattern w)) {L : List Nat}
    (ok : accepts n a L w = true) : InBook F L := by
  unfold accepts at ok
  cases hb : L[target w]? with
  | none => simp [hb] at ok
  | some b =>
    have hc : certify n a b w = true := by simpa only [hb] using ok
    simp only [certify,List.all_eq_true,List.mem_range,Bool.and_eq_true_iff,
      decide_eq_true_eq,beq_iff_eq] at hc
    let e : Equiv.Perm (Fin (n+1)) :=
      { toFun := fun i => ⟨imageAt w i.val,(hc _ i.isLt).1.1⟩
        invFun := fun i => ⟨sourceAt w i.val,(hc _ i.isLt).1.2.1⟩
        left_inv := fun i => Fin.ext (hc _ i.isLt).1.2.2.1
        right_inv := fun i => Fin.ext (hc _ i.isLt).1.2.2.2 }
    have eq (i j : Fin (n+1)) : F i j = arc b (e i).val (e j).val :=
      (child_exact h hs i j).trans ((hc _ i.isLt).2 _ j.isLt)
    refine ⟨b,List.mem_of_getElem? hb,e.symm,?_⟩
    intro i j
    simpa only [Equiv.apply_symm_apply] using eq (e.symm i) (e.symm j)

private def stated (xs : List Nat) := unionBits (fun w => stamp (pattern w)) xs

private theorem stated_bit {xs : List Nat} {s : Nat} (h : (stated xs).testBit s = true) :
    ∃ w ∈ xs, pattern w = s := by
  induction xs with
  | nil => simp [stated,unionBits] at h
  | cons w ws ih =>
    simp only [stated,unionBits,Nat.testBit_or,Bool.or_eq_true_iff] at h
    rcases h with h | h
    · refine ⟨w,List.mem_cons_self,?_⟩
      simpa only [stamp,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq] using h
    · obtain ⟨v,hv,e⟩ := ih h
      exact ⟨v,List.mem_cons_of_mem _ hv,e⟩

private def inspectRow (n : Nat) (L : List Nat) (r : Record) : Bool :=
  let required := tests n r.1 r.2.1
  ((required &&& stated r.2.2) == required) && r.2.2.all (accepts n r.1 L)

private theorem row_sound {n a : Nat} {L xs ys : List Nat} {F : Graph (n+1)}
    (hn : n ≤ 11) (h : Parent F a)
    (ok : inspectRow n L (a,xs,ys) = true) : InBook F L := by
  obtain ⟨s,hs,hb⟩ := supported h hn xs
  have cond : (tests n a xs &&& stated ys) = tests n a xs ∧ ys.all (accepts n a L) = true := by
    simpa only [inspectRow,Bool.and_eq_true_iff,beq_iff_eq] using ok
  have hb' := hb
  rw [← cond.1,Nat.testBit_and,hb,Bool.true_and] at hb'
  obtain ⟨w,hw,rfl⟩ := stated_bit hb'
  exact accepted h hs (List.all_eq_true.mp cond.2 _ hw)

private theorem append_checked {α : Type} {f : α → Bool} {xs ys : List α}
    (x : xs.all f = true) (y : ys.all f = true) : (xs ++ ys).all f = true := by
  rw [List.all_append,x,y]
  rfl

private theorem extend_all {n : Nat} {before after : List Nat}
    (old : ListsAll n before) (hn : n ≤ 11) (table : List Record)
    (eq : table.map Prod.fst = before) (ok : table.all (inspectRow n after) = true) :
    ListsAll (n+1) after := by
  intro F hf
  obtain ⟨a,ha,p,hp⟩ := previous old F hf
  rw [← eq] at ha
  obtain ⟨⟨c,xs,ys⟩,hr,hc⟩ := List.mem_map.mp ha
  change c = a at hc
  subst c
  have t := row_sound hn hp (List.all_eq_true.mp ok _ hr)
  obtain ⟨b,hb,e,he⟩ := t
  exact ⟨b,hb,e.trans p,he⟩

private theorem initial_layer : ListsAll 2 [0x1002] := by
  intro F h
  have h01 : F 0 1 = true := by
    cases e : F 0 1 with
    | true => rfl
    | false =>
      obtain ⟨k,a,b⟩ := h.missing 0 1 (by decide) e
      fin_cases k
      · have z : F 0 0 = true := a
        rw [h.loop] at z; contradiction
      · have z : F 1 1 = true := b
        rw [h.loop] at z; contradiction
  have h10 := (h.symm 1 0).trans h01
  refine ⟨0x1002,List.mem_cons_self,Equiv.refl _,?_⟩
  intro i j
  fin_cases i <;> fin_cases j
  · exact h.loop 0
  · exact h01
  · exact h10
  · exact h.loop 1

private theorem pigeon (L : List Nat) (classified : ListsAll 12 L) (hlen : L.length < 148) :
    ∀ F : Fin 148 → (Fin 12 → Fin 12 → Bool),
    (∀ t, (∀ i, F t i i = false) ∧ (∀ i j, F t i j = F t j i) ∧
      (∀ i j, i ≠ j → (F t i j = false ↔ ∃ z, F t i z = true ∧ F t j z = true))) →
    ∃ i j, i ≠ j ∧ ∃ e : Fin 12 ≃ Fin 12, ∀ u v, F i u v = F j (e u) (e v) := by
  intro F hf
  have good (t) : Full (F t) := by
    obtain ⟨loop,symm,h⟩ := hf t
    refine ⟨⟨loop,symm,?_⟩,fun i j ne => (h i j ne).mp⟩
    intro i j k ij ik jk
    by_cases ne : i = j
    · rw [ne,loop] at ij; contradiction
    · have hz := (h i j ne).mpr ⟨k,ik,jk⟩
      rw [hz] at ij; contradiction
  have pick (t) : ∃ k : Fin L.length, ∃ e : Equiv.Perm (Fin 12),
      ∀ i j, F t (e i) (e j) = arc (L.get k) i.val j.val := by
    obtain ⟨a,ha,e,he⟩ := classified (F t) (good t)
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp ha
    exact ⟨⟨k,hk⟩,e,he⟩
  let idx (t) := Classical.choose (pick t)
  have mapAt (t) : ∃ e : Equiv.Perm (Fin 12), ∀ i j,
      F t (e i) (e j) = arc (L.get (idx t)) i.val j.val := Classical.choose_spec (pick t)
  obtain ⟨i,j,hne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt idx (by simpa using hlen)
  obtain ⟨p,hp⟩ := mapAt i
  obtain ⟨q,hq⟩ := mapAt j
  refine ⟨i,j,hne,p.symm.trans q,?_⟩
  intro u v
  have h := hp (p.symm u) (p.symm v)
  rw [p.apply_symm_apply,p.apply_symm_apply,eq] at h
  exact h.trans (hq _ _).symm

-- Extension from 2 to 3 vertices. Each adjacency row occupies 12 bits.
private def book3 : List Nat := [
  0x1001006
]

private def table2_0 : List Record := [
  (0x1002,
   [0x10, 0x210],
   [0x10800000000010800001, 0x10080000000010080002])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked2_0 : table2_0.all (inspectRow 2 book3) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem layer3 : ListsAll 3 book3 :=
  extend_all initial_layer (by decide) (table2_0) (by decide +kernel)
    (checked2_0)

-- Extension from 3 to 4 vertices. Each adjacency row occupies 12 bits.
private def book4 : List Nat := [
  0x100100100e,
  0x6009009006
]

private def table3_0 : List Record := [
  (0x1001006,
   [0x21, 0x2, 0x210, 0x121, 0x112],
   [0x190800000000190800001, 0x190800000000190800806])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked3_0 : table3_0.all (inspectRow 3 book4) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem layer4 : ListsAll 4 book4 :=
  extend_all layer3 (by decide) (table3_0) (by decide +kernel)
    (checked3_0)

-- Extension from 4 to 5 vertices. Each adjacency row occupies 12 bits.
private def book5 : List Nat := [
  0x100100100101e,
  0xe01101101100e,
  0x3006009018014
]

private def table4_0 : List Record := [
  (0x100100100e,
   [0x21, 0x221, 0x32, 0x121, 0x112, 0x321],
   [0x2190800000002190800001, 0x219080000000219080080e]),
  (0x6009009006,
   [0x230, 0x330, 0x221, 0x321],
   [0x2190800000002190801003, 0x2189000000002189001005, 0x1218080000001920080806, 0x1a10800000001a10800809, 0x12098000000018a100100a, 0x118a0000000009a100100c])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked4_0 : table4_0.all (inspectRow 4 book5) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem layer5 : ListsAll 5 book5 :=
  extend_all layer4 (by decide) (table4_0) (by decide +kernel)
    (checked4_0)

-- Extension from 5 to 6 vertices. Each adjacency row occupies 12 bits.
private def book6 : List Nat := [
  0x100100100100103e,
  0x1e02102102102101e,
  0x300e01101103002c,
  0xe00e03103103100e
]

private def table5_0 : List Record := [
  (0x100100100101e,
   [0x21, 0x221, 0x332, 0x231, 0x112, 0x321],
   [0x2a19080000002a190800001, 0x2a19080000002a19080081e]),
  (0xe01101101100e,
   [0x240, 0x340, 0x221, 0x321, 0x231, 0x331, 0x232, 0x332],
   [0x2a19080000002a19080180e, 0x22990800000022990800811]),
  (0x3006009018014,
   [0x10, 0x110, 0x101, 0x142, 0x103, 0x21, 0x230, 0x134, 0x32, 0x121],
   [0x10aa18000000190aa001003, 0x2129808000001a920081006, 0x21a9080000001aa10801009, 0x1a28090000001a280901014, 0x1228818000001a029081018])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked5_0 : table5_0.all (inspectRow 5 book6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem layer6 : ListsAll 6 book6 :=
  extend_all layer5 (by decide) (table5_0) (by decide +kernel)
    (checked5_0)

-- Extension from 6 to 7 vertices. Each adjacency row occupies 12 bits.
private def book7 : List Nat := [
  0x100100100100100107e,
  0x3e04104104104104103e,
  0x301e02102102106005c,
  0x701e021021060060058,
  0x1e01e06106106106101e,
  0xe00300e05105107002c
]

private def table6_0 : List Record := [
  (0x100100100100103e,
   [0x21, 0x221, 0x332, 0x231, 0x112, 0x321],
   [0x32a19080000032a190800001, 0x32a19080000032a19080083e]),
  (0x1e02102102102101e,
   [0x250, 0x350, 0x221, 0x321, 0x231, 0x331, 0x232, 0x332],
   [0x32a19080000032a19080201e, 0x2b21908000002b2190800821]),
  (0x300e01101103002c,
   [0x232, 0x332, 0x21, 0x110, 0x101, 0x154, 0x112, 0x113, 0x32, 0x43, 0x240, 0x145, 0x152, 0x153],
   [0x20329908000021b108281803, 0x32a19080000032a19080280e, 0x2a3190800000232990801011, 0x308192a00000308192a0282c, 0x2a1930800000132a18801830]),
  (0xe00e03103103100e,
   [0x240, 0x340, 0x250, 0x350, 0x254, 0x354],
   [0x1932a008000021932808200e, 0x2a3190800000232990802031])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked6_0 : table6_0.all (inspectRow 6 book7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem layer7 : ListsAll 7 book7 :=
  extend_all layer6 (by decide) (table6_0) (by decide +kernel)
    (checked6_0)

-- Extension from 7 to 8 vertices. Each adjacency row occupies 12 bits.
private def book8 : List Nat := [
  0x10010010010010010010fe,
  0x7e08108108108108108107e,
  0x303e0410410410410c00bc,
  0x703e0410410410c00c00b8,
  0x3e03e0c10c10c10c10c103e,
  0x1e00301e0a10a10a10e005c,
  0x700701e0210210e00e00d8,
  0x1e00701e0a10a10e00e0058,
  0x1e01e01e0e10e10e10e101e,
  0x3400e08308a0510c107002c
]

private def table7_0 : List Record := [
  (0x100100100100100107e,
   [0x21, 0x221, 0x332, 0x231, 0x112, 0x321],
   [0x3b2a190800003b2a190800001, 0x3b2a190800003b2a19080087e]),
  (0x3e04104104104104103e,
   [0x260, 0x360, 0x221, 0x321, 0x231, 0x331, 0x232, 0x332],
   [0x3b2a190800003b2a19080203e, 0x33aa1908000033aa190800841]),
  (0x301e02102102106005c,
   [0x232, 0x332, 0x242, 0x342, 0x243, 0x343],
   [0x82193b280001082a1bb01803, 0x3b2a190800003b2a19080281e, 0x32ba190800002bb2190801021, 0x388219328000388219328285c, 0x32a19388000013b2a18801860]),
  (0x701e021021060060058,
   [0x221, 0x321, 0x243, 0x343, 0x21, 0x32, 0x110, 0x120, 0x101, 0x102, 0x131, 0x141, 0x132, 0x142],
   [0x3b2a190800003b2a190803007, 0x3b2a190800003b2a19080381e, 0x32ba190800002bb2190801821, 0x21b10b8280001283b21883058, 0x2b90a1b000028310a1b81860]),
  (0x1e01e06106106106101e,
   [0x250, 0x350, 0x260, 0x360, 0x265, 0x365],
   [0x3b2a190800003b2a19080401e, 0x32ba190800002bb2190802061]),
  (0xe00300e05105107002c,
   [0x232, 0x332, 0x264, 0x364, 0x65, 0x110, 0x101, 0x152, 0x153, 0x240, 0x260, 0x154, 0x156],
   [0x190bab2000002118bb2803003, 0x1a93b200800021b13a808280e, 0x1a93238080001231ba808382c, 0x3b2a190800003b2a190804834, 0x3b2a118800003b2a118804838, 0x32a39908000023b2990802851, 0x3a2b190800003a2b190804864, 0x3a2b118800003a2b118804868, 0x32a19388000013b2a18803870])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked7_0 : table7_0.all (inspectRow 7 book8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem layer8 : ListsAll 8 book8 :=
  extend_all layer7 (by decide) (table7_0) (by decide +kernel)
    (checked7_0)

-- Extension from 8 to 9 vertices. Each adjacency row occupies 12 bits.
private def book9 : List Nat := [
  0x10010010010010010010011fe,
  0xfe1011011011011011011010fe,
  0x307e08108108108108118017c,
  0x707e081081081081180180178,
  0xf07e081081081180180180170,
  0x7e07e18118118118118118107e,
  0x3e00303e1411411411411c00bc,
  0x700703e0410410411c01c01b8,
  0x3e00703e1411411411c01c00b8,
  0xb810703e1411411410c00c00b8,
  0x3e03e03e1c11c11c11c11c103e,
  0x1e01e00301e1a11a11a11e005c,
  0x5c01e10301e1a11a11a10e005c,
  0x6401e10311a0a10a11810e005c,
  0x1e00700701e1211211e01e00d8,
  0x2a01e0071140a11810e01c0058
]

private def table8_0 : List Record := [
  (0x10010010010010010010fe,
   [0x21, 0x221, 0x332, 0x231, 0x112, 0x321],
   [0x43b2a190800043b2a190800001, 0x43b2a190800043b2a1908008fe]),
  (0x7e08108108108108108107e,
   [0x270, 0x370, 0x221, 0x321, 0x231, 0x331, 0x232, 0x332],
   [0x43b2a190800043b2a19080287e, 0x3c32a19080003c32a190800881]),
  (0x303e0410410410410c00bc,
   [0x232, 0x332, 0x242, 0x342, 0x243, 0x343],
   [0x82a1943b00010832a1c381803, 0x43b2a190800043b2a19080303e, 0x3b42a1908000343aa190801041, 0x4082a193b0004082a193b030bc, 0x3b2a19408000143b2a188018c0]),
  (0x703e0410410410c00c00b8,
   [0x221, 0x321, 0x243, 0x343, 0x253, 0x353, 0x254, 0x354],
   [0x43b2a190800043b2a190803807, 0x43b2a190800043b2a19080403e, 0x3b42a1908000343aa190801841, 0x43b2a190800043b2a1908048b8, 0x3b2a1c1080001c3b2a108020c0]),
  (0x3e03e0c10c10c10c10c103e,
   [0x260, 0x360, 0x270, 0x370, 0x276, 0x376],
   [0x43b2a190800043b2a19080503e, 0x3b42a1908000343aa1908028c1]),
  (0x1e00301e0a10a10a10e005c,
   [0x232, 0x332, 0x242, 0x342, 0x243, 0x343],
   [0x38821943280014082a1bb04803, 0x43b2a190800043b2a19080581e, 0x43b2a190800043b2a19080605c, 0x3b2c219080002c3b21908030a1, 0x3b2a19408000143b2a188040e0]),
  (0x700701e0210210e00e00d8,
   [0x221, 0x321, 0x243, 0x343, 0x276, 0x376, 0x43, 0x54, 0x131, 0x141, 0x132, 0x142, 0x163, 0x173, 0x164, 0x174],
   [0x12843b2188002a1b90c0304807, 0x43b2a190800043b2a19080701e, 0x3b2c219080002c3b2190803821, 0x3a1b10c0280014283b218870d8, 0x382c10a1b0002c0310a1b848e0]),
  (0x1e00701e0a10a10e00e0058,
   [0x221, 0x321, 0x243, 0x343, 0x275, 0x375, 0x110, 0x120, 0x101, 0x102, 0x163, 0x164],
   [0x3c32a19080003c32a190807007, 0x1231c3a8080021b13ac008601e, 0x43b2a190800043b2a19080782a, 0x2bb41a1080002bb41a1080782c, 0x43b29a10800043b29a10807832, 0x2bb4219080002bb42190807834, 0x3c0290a1b0003c0290a1b07058, 0x42b3a190800042b3a19080788a, 0x3ab41a1080002c339a1080788c, 0x42b39a10800042b39a10807892, 0x3ab4219080002c33a190807894, 0x3b2c219080002c3b21908040a1, 0x382c10a1b0002c0310a1b840e0]),
  (0x1e01e01e0e10e10e10e101e,
   [0x250, 0x350, 0x260, 0x360, 0x265, 0x365],
   [0x21943b2808002a1943b008501e, 0x3b2c219080002c3b21908050e1]),
  (0x3400e08308a0510c107002c,
   [0x110, 0x101, 0x153, 0x104, 0x137, 0x142, 0x176, 0x121, 0x165, 0x10, 0x21, 0x32, 0x43, 0x7, 0x54, 0x65, 0x76, 0x210],
   [0x389942b2000024118b2b807807, 0x39a943200800241b13a808680e, 0x3832429908002431a908387813, 0x322941b88000214339a8807815, 0x192a43380800211b2c38087816, 0x1c2b12083800382b1c21087817, 0x2109c03b2800210842bb18682c, 0x32994388200021c38329086834, 0x3b2a41908000243b2990806851, 0x1a920c3830001903ac32087868, 0x120340b9a800212838c1b06870, 0x1bb042a1080023b19408286883, 0x1083c232980022909843b0688a, 0x11aba3400800129b23c00878a8, 0x200bc11ab0002280c11b3868c1, 0x3398a92400000bc2131a8078c8, 0x232b91c0800012bb41a08078e0, 0x2410a9b38000389241b28078e8])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked8_0 : table8_0.all (inspectRow 8 book9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem layer9 : ListsAll 9 book9 :=
  extend_all layer8 (by decide) (table8_0) (by decide +kernel)
    (checked8_0)

-- Extension from 9 to 10 vertices. Each adjacency row occupies 12 bits.
private def book10 : List Nat := [
  0x10010010010010010010010013fe,
  0x1fe2012012012012012012012011fe,
  0x30fe1011011011011011013002fc,
  0x70fe1011011011011013003002f8,
  0xf0fe1011011011013003003002f0,
  0xfe0fe3013013013013013013010fe,
  0x7e00307e28128128128128138017c,
  0x700707e081081081081380380378,
  0x7e00707e281281281281380380178,
  0x17820707e281281281281180180178,
  0xf00f07e081081081380380380370,
  0x7e00f07e281281281380380380170,
  0x7e07e07e38138138138138138107e,
  0x3e03e00303e3413413413413c00bc,
  0xbc03e20303e3413413413411c00bc,
  0xc403e20323a1411411413011c00bc,
  0xcc03e2032321411413013011c00bc,
  0x3e00700703e2412412413c03c01b8,
  0x3e03e00703e3413413413c03c00b8,
  0x4a03e0072341411413011c03800b8,
  0xb803e20703e3413413411c01c00b8,
  0xd803e2072261413013011c01c00b8,
  0xb80b830703e3413413410c00c00b8,
  0x3e03e03e03e3c13c13c13c13c103e,
  0x6401e01e20321a1a11a13811e005c,
  0x6c01e01e2032121a13813811e005c,
  0x2505c01e10321a1a11a13800e0258,
  0x2d05c01e1032121a13803800e0250,
  0xc806421630311a0a12211810e005c,
  0xd801e20720701e3213211e01e00d8,
  0x8c02a2120071140a13012601c0058
]

private def table9_0 : List Record := [
  (0x10010010010010010010011fe,
   [0x21, 0x221, 0x332, 0x231, 0x112, 0x321],
   [0x4c3b2a1908004c3b2a190800001, 0x4c3b2a1908004c3b2a1908009fe]),
  (0xfe1011011011011011011010fe,
   [0x280, 0x380, 0x221, 0x321, 0x231, 0x331, 0x232, 0x332],
   [0x4c3b2a1908004c3b2a1908028fe, 0x44bb2a19080044bb2a190800901]),
  (0x307e08108108108108118017c,
   [0x232, 0x332, 0x242, 0x342, 0x243, 0x343],
   [0x832a194c3801083b2a1cc01803, 0x4c3b2a1908004c3b2a19080307e, 0x43cb2a1908003cc32a190801081, 0x48832a19438048832a19438317c, 0x43b2a194880014c3b2a18801980]),
  (0x707e081081081081180180178,
   [0x221, 0x321, 0x243, 0x343, 0x253, 0x353, 0x254, 0x354],
   [0x4c3b2a1908004c3b2a190803807, 0x4c3b2a1908004c3b2a19080407e, 0x43cb2a1908003cc32a190801881, 0x4c3b2a1908004c3b2a190804978, 0x43b2a1c908001cc3b2a10802180]),
  (0xf07e081081081180180180170,
   [0x221, 0x321, 0x231, 0x331, 0x232, 0x332],
   [0x4c3b2a1908004c3b2a19080500f, 0x4c3b2a1908004c3b2a19080587e, 0x43cb2a1908003cc32a190802081, 0x483990b2a400483990b2a405170, 0x3c990b2a400384190b2a482180]),
  (0x7e07e18118118118118118107e,
   [0x270, 0x370, 0x280, 0x380, 0x287, 0x387],
   [0x4c3b2a1908004c3b2a19080607e, 0x43cb2a1908003cc32a190802981]),
  (0x3e00303e1411411411411c00bc,
   [0x232, 0x332, 0x242, 0x342, 0x243, 0x343],
   [0x4082a194bb00148832a1c384803, 0x4c3b2a1908004c3b2a19080683e, 0x4c3b2a1908004c3b2a1908070bc, 0x43b4aa19080034c3aa190803141, 0x43b2a194880014c3b2a188041c0]),
  (0x700703e0410410411c01c01b8,
   [0x221, 0x321, 0x243, 0x343, 0x253, 0x353, 0x254, 0x354],
   [0x1082a1cc3b00190832a4c385007, 0x4c3b2a1908004c3b2a19080883e, 0x43b4aa19080034c3aa190803841, 0x49082a1c3b0049082a1c3b089b8, 0x43b2a1c908001cc3b2a108051c0]),
  (0x3e00703e1411411411c01c00b8,
   [0x221, 0x321, 0x243, 0x343, 0x253, 0x353, 0x254, 0x354],
   [0x44bb2a19080044bb2a190808807, 0x4c3b2a1908004c3b2a19080903e, 0x4c3b2a1908004c3b2a19080a0b8, 0x43b4aa19080034c3aa190804141, 0x43b2a1c908001cc3b2a108059c0]),
  (0xb810703e1411411410c00c00b8,
   [0x280, 0x380, 0x221, 0x321, 0x243, 0x343, 0x253, 0x353, 0x254, 0x354],
   [0x44bb2a19080044bb2a19080a03e, 0x4c3b2a1908004c3b2a19080b0b8, 0x403490aa1b803483990aa4050c0, 0x41082a1cbb0014882a1c3b08907, 0x43b4aa19080034c3aa190804941]),
  (0x3e03e03e1c11c11c11c11c103e,
   [0x260, 0x360, 0x270, 0x370, 0x276, 0x376],
   [0x4c3b2a1908004c3b2a19080b83e, 0x43b4aa19080034c3aa1908061c1]),
  (0x1e01e00301e1a11a11a11e005c,
   [0x232, 0x332, 0x242, 0x342, 0x243, 0x343],
   [0x43882194b28014c082a1bb0b003, 0x21b14c3a80802a1b94c3008681e, 0x21b143ac808012a39cc3008905c, 0x43b2ca1908002cc3b21908069a1, 0x43b2a194880014c3b2a188091e0]),
  (0x5c01e10301e1a11a11a10e005c,
   [0x280, 0x380, 0x232, 0x332, 0x242, 0x342, 0x243, 0x343],
   [0x21b14bac008029239cc3008901e, 0x21894c03ab002a100cc3398905c, 0x43b2a194880014c3b2a1880a0e0, 0x3c082194b280144882a1bb0a103, 0x43b2ca1908002cc3b21908071a1])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked9_0 : table9_0.all (inspectRow 9 book10) = true := by
  decide +kernel

private def table9_1 : List Record := [
  (0x6401e10311a0a10a11810e005c,
   [0x243, 0x343, 0x110, 0x101, 0x163, 0x164, 0x76, 0x270, 0x176, 0x167, 0x112, 0x178, 0x125, 0x32, 0x43, 0x54, 0x183, 0x184],
   [0x44bb2a19080044bb2a19080c01e, 0x321c0bc829001b248c38290c85c, 0x12838cc21b0021b0410cab8a864, 0x43b2ca1908002cc3b21908078a1, 0x4c3b2a1908004c3b2a19080e0c8, 0x4c3b29a108004c3b29a1080e0d0, 0x33c021c892801bc482a093080e0, 0x280c121cb3801300ca1abc0a903, 0x421b13ca80801ca3143a808c91a, 0x43b2a1c908001cc3b2a10808181, 0x4b3c021892804b3c0218928e188, 0x4b3c01a092804b3c01a0928e190, 0x432c82109b8034843a09928e1c8, 0x432c8190a380348438a1928e1d0]),
  (0x1e00700701e1211211e01e00d8,
   [0x221, 0x321, 0x243, 0x343, 0x285, 0x385, 0x276, 0x376, 0x163, 0x173, 0x164, 0x174],
   [0x1218cbb4280029218c3cb008807, 0x2100cc2bb1802a109c84338a01e, 0xa4c033a99003b1a14084a8e06a, 0x124c033a98803b1a140c828e06c, 0x9cc033aa1003b1a10c04a8e072, 0x11cc033aa0803b1a10c4828e074, 0xa4c03b299003b2194084a8e0aa, 0x124c03b298803b21940c828e0ac, 0x9cc03b2a1003b2190c04a8e0b2, 0x11cc03b2a0803b2190c4828e0b4, 0x4c3b2a1908004c3b2a19080e8d8, 0x43b2ca1908002cc3b2190808921, 0xa4a833c1900391a34084a8e14a, 0x124a833c1880391a340c828e14c, 0x9ca833c2100391a30c04a8e152, 0x11ca833c2080391a30c4828e154, 0xa4a83b419003921b4084a8e18a, 0x124a83b418803921b40c828e18c, 0x9ca83b421003921b0c04a8e192, 0x11ca83b420803921b0c4828e194, 0x3c02c90a1b002c48310a1b8a1e0]),
  (0x2a01e0071140a11810e01c0058,
   [0x110, 0x101, 0x163, 0x132, 0x108, 0x135, 0x184, 0x231, 0x32, 0x136, 0x10, 0x8, 0x102, 0x123, 0x21, 0x150, 0x141, 0x54, 0x151, 0x182, 0x114, 0x43, 0x107],
   [0x10a9bcb420018a1302c3c8d807, 0x31a414b82880231c8bc2810d01e, 0x11ab84b420802131b8c4828e023, 0x298813cc32001920c842bb0d82a, 0x321a8bc8410018a4b438290d858, 0xa33acc0118021b3ac00c90e068, 0x4c3b2a1908004c3b2a19080f08c, 0x3c4b2a1908003c4b2a19080f092, 0x43b2ca1908002cc3b21908098a1, 0x3c349209a802bc3018a14898e0, 0xa4384b2990023b194084a8e105, 0x42100bcab1801ca09403ab0d914, 0x1943b4828a0023b2904c098e150, 0x2bb449a090002b43c9a09009981, 0x2b844891a3002b404891a3899c0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked9_1 : table9_1.all (inspectRow 9 book10) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem layer10 : ListsAll 10 book10 :=
  extend_all layer9 (by decide) (table9_0 ++ (table9_1)) (by decide +kernel)
    (append_checked checked9_0 (checked9_1))

-- Extension from 10 to 11 vertices. Each adjacency row occupies 12 bits.
private def book11 : List Nat := [
  0x10010010010010010010010010017fe,
  0x3fe4014014014014014014014014013fe,
  0x31fe2012012012012012012016005fc,
  0x71fe2012012012012012016006005f8,
  0xf1fe2012012012012016006006005f0,
  0x1f1fe2012012012016006006006005e0,
  0x1fe1fe6016016016016016016016011fe,
  0xfe0030fe5015015015015015017002fc,
  0x70070fe1011011011011017007006f8,
  0xfe0070fe5015015015015017007002f8,
  0x2f84070fe5015015015015013003002f8,
  0xf00f0fe1011011011017007007006f0,
  0xfe00f0fe5015015015017007007002f0,
  0x2f040f0fe5015015015013003003002f0,
  0xfe0fe0fe7017017017017017017010fe,
  0x7e07e00307e68168168168168178017c,
  0x17c07e40307e68168168168168138017c,
  0x18407e40347a28128128128160138017c,
  0x18c07e40347228128128160160138017c,
  0x7e00700707e481481481481780780378,
  0x7e07e00707e681681681681780780178,
  0x8a07e007474281281281601380700178,
  0x9a07e007464281281601601380700178,
  0x17807e40707e681681681681380380178,
  0x19807e407466281281601601380380178,
  0x1b807e407446281601601601380380178,
  0x17817860707e681681681681180180178,
  0xf00f00f07e081081081780780780770,
  0x7e00f00f07e481481481780780780370,
  0x37040f40f07e481481481380380380370,
  0x7e07e00f07e681681681780780780170,
  0x9607e00f468281281601380700700170,
  0x7e07e07e07e78178178178178178107e,
  0x3e03e03e00303e7417417417417c00bc,
  0xbc03e03e40303e7417417417413c00bc,
  0xc403e03e40343a3413413417013c00bc,
  0xcc03e03e4034323413417017013c00bc,
  0xdc03e03e4034223417017017013c00bc,
  0x1cc03e4324034323413416016013c00bc,
  0x450bc03e20343a3413413417001c04b8,
  0x4d0bc03e2034323413417007001c04b0,
  0x5d0bc03e2034223417007007001c04a0,
  0x1880c443660323a1411414413011c00bc,
  0x1980c442660323a1414414413011c00bc,
  0xf0cc03e2032321411417007005c04b0,
  0x4d0cc03e2036321411417007001c04b0,
  0x3e03e00700703e6416416417c07c01b8,
  0x1b803e40740703e6416416413c03c01b8,
  0x4a03e03e0074343413417013c07800b8,
  0xb803e03e40703e7417417413c03c00b8,
  0xd803e03e4074263417017013c03c00b8,
  0x14a03e4340074343413416013c06800b8,
  0x1d803e4264074263416016013c03c00b8,
  0x10c04a4320072341411416014c03800b8,
  0x2b044a03e4072345415413011c03800b8,
  0x4b0d803e2076241413017001c05804b0,
  0x2706401e01e2036181a11a17805c0458,
  0xc806401e41660321a1a15213811e005c,
  0xd806401e40660321a5215213811e005c,
  0xe406c01e41a6036121a13817011e005c,
  0x8902505c41610321a1a15203800e0650
]

private def table10_0 : List Record := [
  (0x10010010010010010010010013fe,
   [0x21, 0x221, 0x332, 0x231, 0x112, 0x321],
   [0x54c3b2a1908054c3b2a190800001, 0x54c3b2a1908054c3b2a190800bfe]),
  (0x1fe2012012012012012012012011fe,
   [0x290, 0x390, 0x221, 0x321, 0x231, 0x331, 0x232, 0x332],
   [0x54c3b2a1908054c3b2a1908031fe, 0x4d43b2a190804d43b2a190800a01]),
  (0x30fe1011011011011011013002fc,
   [0x232, 0x332, 0x242, 0x342, 0x243, 0x343],
   [0x83b2a1954c010843b2a1d481803, 0x54c3b2a1908054c3b2a1908038fe, 0x4c53b2a19080454bb2a190801101, 0x5083b2a194c05083b2a194c03afc, 0x4c3b2a195080154c3b2a18801b00]),
  (0x70fe1011011011011013003002f8,
   [0x221, 0x321, 0x243, 0x343, 0x253, 0x353, 0x254, 0x354],
   [0x54c3b2a1908054c3b2a190804007, 0x54c3b2a1908054c3b2a1908048fe, 0x4c53b2a19080454bb2a190801901, 0x54c3b2a1908054c3b2a1908052f8, 0x4c3b2a1d10801d4c3b2a10802300]),
  (0xf0fe1011011011013003003002f0,
   [0x221, 0x321, 0x231, 0x331, 0x232, 0x332],
   [0x54c3b2a1908054c3b2a19080580f, 0x54c3b2a1908054c3b2a1908060fe, 0x4c53b2a19080454bb2a190802101, 0x54c3b2a1908054c3b2a190806af0, 0x4c3b2a519080254c3b2990802b00]),
  (0xfe0fe3013013013013013013010fe,
   [0x280, 0x380, 0x290, 0x390, 0x298, 0x398],
   [0x54c3b2a1908054c3b2a1908070fe, 0x4c53b2a19080454bb2a190803301]),
  (0x7e00307e28128128128128138017c,
   [0x232, 0x332, 0x242, 0x342, 0x243, 0x343],
   [0x48832a19543815083b2a1cc05003, 0x54c3b2a1908054c3b2a19080787e, 0x54c3b2a1908054c3b2a19080817c, 0x4c3d32a190803d4c32a190803a81, 0x4c3b2a195080154c3b2a18804b80]),
  (0x700707e081081081081380380378,
   [0x221, 0x321, 0x243, 0x343, 0x253, 0x353, 0x254, 0x354],
   [0x10832a1d4c3819083b2a54c05807, 0x54c3b2a1908054c3b2a19080987e, 0x4c3d32a190803d4c32a190804081, 0x510832a1cc38510832a1cc389b78, 0x4c3b2a1d10801d4c3b2a10805b80]),
  (0x7e00707e281281281281380380178,
   [0x221, 0x321, 0x243, 0x343, 0x253, 0x353, 0x254, 0x354],
   [0x4d43b2a190804d43b2a190809807, 0x54c3b2a1908054c3b2a19080a07e, 0x54c3b2a1908054c3b2a19080b978, 0x4c3d32a190803d4c32a190804a81, 0x4c3b2a1d10801d4c3b2a10806380]),
  (0x17820707e281281281281180180178,
   [0x290, 0x390, 0x221, 0x321, 0x243, 0x343, 0x253, 0x353, 0x254, 0x354],
   [0x4d43b2a190804d43b2a19080b87e, 0x54c3b2a1908054c3b2a19080d178, 0x4c3b2a1d10801d4c3b2a10806980, 0x490832a1d438150832a1cc389a07, 0x4c3d32a190803d4c32a190805281]),
  (0xf00f07e081081081380380380370,
   [0x221, 0x321, 0x231, 0x331, 0x232, 0x332],
   [0x54c3b2a1908054c3b2a19080d80f, 0x54c3b2a1908054c3b2a19080e07e, 0x4c3d32a190803d4c32a190805881, 0x54c3b2a1908054c3b2a19080eb70, 0x483d190b2a403d04190b2a486b80]),
  (0x7e00f07e281281281380380380170,
   [0x221, 0x321, 0x231, 0x331, 0x232, 0x332],
   [0x4d43b2a190804d43b2a19080e00f, 0x54c3b2a1908054c3b2a19080f07e, 0x4d03990b2a404d03990b2a40e170, 0x4c3d32a190803d4c32a190806281, 0x483d190b2a403d04190b2a486380]),
  (0x7e07e07e38138138138138138107e,
   [0x270, 0x370, 0x280, 0x380, 0x287, 0x387],
   [0x54c3b2a1908054c3b2a19081007e, 0x4c3d32a190803d4c32a190807381]),
  (0x3e03e00303e3413413413413c00bc,
   [0x232, 0x332, 0x242, 0x342, 0x243, 0x343],
   [0x4c082a1953b01548832a1c38d003, 0x54c3b2a1908054c3b2a19081083e, 0x54c3b2a1908054c3b2a1908110bc, 0x4c3b52a19080354c3aa190807b41, 0x4c3b2a195080154c3b2a1880a3c0]),
  (0xbc03e20303e3413413413411c00bc,
   [0x290, 0x390, 0x232, 0x332, 0x242, 0x342, 0x243, 0x343],
   [0x4d43b2a190804d43b2a19081103e, 0x454882a193b04c5082a193b110bc, 0x4c3b2a195080154c3b2a1880b9c0, 0x44882a1953b014d0832a1c38ba03, 0x4c3b52a19080354c3aa190808341])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked10_0 : table10_0.all (inspectRow 10 book11) = true := by
  decide +kernel

private def table10_1 : List Record := [
  (0xc403e20323a1411411413011c00bc,
   [0x243, 0x343, 0x253, 0x353, 0x254, 0x354],
   [0x4d43b2a190804d43b2a19081183e, 0x3500c92a1bc04b00d2192bc128bc, 0x3138aa1d4c01083caa1c350c8c4, 0x4c3b52a19080354c3aa190808941, 0x3c482a1d09301c4d032a093891c0, 0x300c92a1d3c01380d2a1b448ca03, 0x53138aa1cc0488342193ad12a3a, 0x4c3b2a1d10801d4c3b2a10809301]),
  (0xcc03e2032321411413013011c00bc,
   [0x232, 0x332, 0x254, 0x354, 0x110, 0x101, 0x174, 0x175, 0x87, 0x280, 0x187, 0x178, 0x112, 0x113, 0x54, 0x65, 0x126, 0x136, 0x32, 0x43],
   [0x4d43b2a190804d43b2a19081203e, 0x3500c992a3c04b00d192a3c120bc, 0x3050c992a3c04300d192a3c930cc, 0x4c3b52a19080354c3aa190809141, 0x4c3b2a195080154c3b2a1880c1c0, 0x300c992a53c01380d21b2c48c203, 0x4c53b2a19080454bb2a190813232, 0x300cd192a3c03380d192a4489301]),
  (0x3e00700703e2412412413c03c01b8,
   [0x221, 0x321, 0x243, 0x343, 0x253, 0x353, 0x254, 0x354],
   [0x14b0543aa18834aa4190d038e807, 0x54c3b2a1908054c3b2a19081703e, 0x54c3b2a1908054c3b2a1908179b8, 0x4c3b52a19080354c3aa190809a41, 0x4c3b2a1d10801d4c3b2a1080e3c0]),
  (0x3e03e00703e3413413413c03c00b8,
   [0x221, 0x321, 0x243, 0x343, 0x253, 0x353, 0x254, 0x354],
   [0x4c53b2a19080454bb2a190817007, 0x12a39d4c30082a1b94c35009103e, 0x54c3b2a1908054c3b2a1908188b8, 0x4c3b52a19080354c3aa19080a341, 0x4c3b2a1d10801d4c3b2a1080f3c0]),
  (0x4a03e0072341411413011c03800b8,
   [0x254, 0x354, 0x110, 0x101, 0x173, 0x132, 0x109, 0x136, 0x194, 0x195, 0x161, 0x9, 0x231, 0x32, 0x54, 0x65, 0x114, 0x115, 0x137, 0x141, 0x151, 0x174, 0x175],
   [0x1084c2a539b01bb102a0d4c16807, 0x4d43b2a190804d43b2a19081803e, 0x18b3c2a549001933c2a50c81684a, 0x3c5482a118b043cd02a118b198b8, 0x4c3b52a19080354c3aa19080a941, 0x3c482a5118b0244d032918b8b1c0, 0x4c53b2a19080454bb2a190819a34, 0x4c3b2a519080254c3b299080b301, 0x4c3b2a195080154c3b2a1880fb80]),
  (0xb803e20703e3413413411c01c00b8,
   [0x290, 0x390, 0x221, 0x321, 0x243, 0x343, 0x253, 0x353, 0x254, 0x354],
   [0x4d43b2a190804d43b2a19081883e, 0x2a109d4843382a100d4b439970b8, 0x4483510aa1b834d03990aa40e1c0, 0x4c53b2a19080454bb2a190817a07, 0x4c3b52a19080354c3aa19080bb41]),
  (0xd803e2072261413013011c01c00b8,
   [0x221, 0x321, 0x243, 0x343, 0x110, 0x120, 0x101, 0x102, 0x175, 0x106, 0x159, 0x21, 0x32, 0x131, 0x141, 0x132, 0x142, 0x43, 0x54],
   [0x4d43b2a190804d43b2a19081903e, 0x54c3b2a1908054c3b2a19081b84b, 0x54c3b2a1890054c3b2a18901b84d, 0x54c3b29a108054c3b29a1081b853, 0x54c3b29a090054c3b29a0901b855, 0x43a29c90d03012d483c32189a0b8, 0x43a29d4908302a5483c3190930d8, 0x4c3b52a19080354c3aa19080c141, 0x3c482d10a1b02c4d0310a1b8c9c0, 0x44928d3a1b002cd20b9943013207, 0x4c53b2a19080454bb2a19081a226, 0x4c3b2d2190802d4c3b219080cb01]),
  (0xb80b830703e3413413410c00c00b8,
   [0x280, 0x380, 0x290, 0x390, 0x298, 0x398],
   [0x2a109cc0533812a00d4b4399703e, 0x2a33d4c0109832a3c5481098d0b8, 0x2a1bd10cc0303193854c2a08d8c0, 0x4c1082a1d3b0154882a1c3b17307, 0x4c3b52a19080354c3aa19080d341]),
  (0x3e03e03e03e3c13c13c13c13c103e,
   [0x260, 0x360, 0x270, 0x370, 0x276, 0x376],
   [0x2a1954c3b00832a1954c3809003e, 0x4c3b52a19080354c3aa1908103c1])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked10_1 : table10_1.all (inspectRow 10 book11) = true := by
  decide +kernel

private def table10_2 : List Record := [
  (0x6401e01e20321a1a11a13811e005c,
   [0x243, 0x343, 0x287, 0x387, 0x110, 0x101, 0x163, 0x164, 0x76, 0x270, 0x280, 0x167, 0x168, 0x152, 0x125, 0x232, 0x242, 0x193, 0x194, 0x197, 0x198],
   [0x4a1b1543a8082d21b94c3009181e, 0x321c8c3d02901baa50cc0311205c, 0x29209854c3b0219085434ba9a064, 0x54c3b2a1908054c3b2a19081c8c8, 0x54c3b29a108054c3b29a1081c8d0, 0x54bc32a1908054bc32a19081c948, 0x54bc329a108054bc329a1081c950, 0x4c3b2d2190802d4c3b21908119a1, 0x343c821d09281bcc502a093121e0, 0x842b95321c820431b90ad49a203, 0x4a1b143d28081d2a394c3009221a, 0x5321c8c382905321c8c38291ca88, 0x531a48c382905321c8bc0291ca90, 0x4b2150c283983520c9c03a91cac8, 0x4b1950c283a03520c9843a91cad0, 0x5321c8bc0290531a48c38291cb08, 0x531a48bc0290531a48bc0291cb10, 0x4b2150ba8418350a49c03a91cb48, 0x4b1950ba8420350a49843a91cb50, 0x4c3b2a1d10801d4c3b2a10812381]),
  (0x6c01e01e2032121a13813811e005c,
   [0x232, 0x332, 0x287, 0x387, 0x110, 0x101, 0x164, 0x105, 0x149, 0x152, 0x153, 0x65, 0x241, 0x167, 0x168, 0x76, 0x146],
   [0x992b0543ca020993384c529281e, 0x992b5043ca028993384c521205c, 0x2990a054c3b021908534c3a9906c, 0x3120cd3842982b1250c04b99c8a5, 0x31a0cd3842902b1250c48399c8a9, 0x3a918a054c30190d04abc321c8d4, 0x3a990a054c30190d04ac3b21c8d8, 0x54c3b2a1908054c3b2a19081d8e4, 0x54c3b2a1188054c3b2a11881d8e8, 0x3120cd403a982b2150c04b99c925, 0x31a0cd403a902b2150c48399c929, 0x42918a054bb0195084abc321c954, 0x42990a054bb0195084ac3b21c958, 0x54bc32a1908054bc32a19081d964, 0x54bc32a1188054bc32a11881d968, 0x4c3b2d2190802d4c3b21908121a1, 0x4c3b2a195080154c3b2a188191e0, 0x842b99532481843138aa5493203, 0x4a1b143d28081d2a394c30093212, 0x4c3b2a519080254c3b2990812b81]),
  (0x2505c01e10321a1a11a13800e0258,
   [0x243, 0x343, 0x110, 0x101, 0x162, 0x120, 0x189, 0x191, 0x118, 0x76, 0x121, 0x156, 0x32, 0x125, 0x197, 0x21, 0x9, 0x43, 0x54, 0x250, 0x113, 0x114, 0x163, 0x164, 0x123, 0x193, 0x124, 0x194],
   [0x4b3a84190a50052c4b8a1931c80f, 0x4b3a842109d0052c4ba09931c817, 0x4a1b153ac0082d1239cc3009801e, 0x1280c21d4b3819300caa53c14025, 0xa1cb54382902ba1b0cc0511805c, 0x48992b403d200d212b043c99c86c, 0x48a12b403d180d212b403c99c874, 0x54c3b2a1908054c3b2a19081e089, 0x54c3b29a108054c3b29a1081e091, 0x33a9021d0cc01884d42a393140e0, 0xc012a1d34b818c8132a3d414103, 0x1cc3b2a510801cc3b2a51081e128, 0x24c3b29d10801cc3b2d21081e130, 0x4c3b2d2190802d4c3b21908139a1, 0x121b4d2b84082b09ba4c5011821a, 0x1218cd042bb02b18814c53a18258, 0x109cbb042d200b9b290454a1cac8, 0x10a4bb042d180b9b294054a1cad0, 0x3118c4a83d200ab152044b99cb0a, 0x3120c4a83d180ab152404b99cb12, 0x4c3b2a1d10801d4c3b2a10814380])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked10_2 : table10_2.all (inspectRow 10 book11) = true := by
  decide +kernel

private def table10_3 : List Record := [
  (0x2d05c01e1032121a13803800e0250,
   [0x232, 0x332, 0x110, 0x101, 0x162, 0x163, 0x185, 0x152, 0x153, 0x196, 0x118, 0x10, 0x125, 0x135, 0x32, 0x43, 0x167, 0x112, 0x113],
   [0x4a1b153ac0082d1239cc3009981e, 0x23548c1902b843a848d21b11c02d, 0x4a1895403ab02d2100cc3399985c, 0x44b82d0992302cd40309923960e0, 0x3cc2853192082cc5238990316103, 0x4c3b2d2190802d4c3b21908141a1, 0x3c4b252990082c4d3a3190096a12, 0x43c8a50192b02c5480b193a16a50, 0x4c3b2a519080254c3b2990814b80]),
  (0xc806421630311a0a12211810e005c,
   [0x110, 0x101, 0x164, 0x148, 0x152, 0x183, 0x187, 0x121, 0x159, 0x9, 0x242, 0x32, 0x125, 0x189, 0x21, 0x43, 0x137, 0x241, 0x146, 0x54, 0x98, 0x184, 0x131, 0x194, 0x132, 0x123, 0x198, 0x10],
   [0x24539b0814a840cba8531219e00f, 0x4c53b2a19080454bb2a19081c81e, 0x22b39d044890291bc4d300a1b05c, 0x11b828d44a30211c030cd2b95864, 0x4c3b2d2190802d4c3b21908150a1, 0x192838d4c2302193040d4ab958c8, 0x11b82d0c4a30291c030cd23950e0, 0x44a131d2b80824d131c2b809d11a, 0x44ab3a51188024d33c2918815981, 0x32b9c120d48010b454a3a981b988, 0x4c21b153a8082549b143a809d216, 0x4c3b2a519080254c3b2990815a21, 0x33a949a0d400130cd422b981ba24, 0xb82cd311a402b04a3891d41b303, 0x1952838cc2304192838d4a31cb12, 0x11d3b2a44880411bb2a4d081e350]),
  (0xd801e20720701e3213211e01e00d8,
   [0x290, 0x390, 0x221, 0x321, 0x243, 0x343, 0x285, 0x385, 0x276, 0x376],
   [0x123b1d42c808292439cb5009781e, 0x44d3a2b1809044d3a2b18091b86b, 0x44d3a2b1810844d3a2b18811b86d, 0x44d39ab2009044d3a29b0091b873, 0x44d39ab2010844d3a29b0811b875, 0x44d322b9809044d23ab18091b8ab, 0x44d322b9810844d23ab18811b8ad, 0x44d31aba009044d23a9b0091b8b3, 0x44d31aba010844d23a9b0811b8b5, 0x23c2b54810982a44b3d0109978d8, 0x2cd3a431809044aba5318091b94b, 0x2cd3a431810844aba5318811b94d, 0x2cd39c32009044aba51b0091b953, 0x2cd39c32010844aba51b0811b955, 0x2cd32439809044aa3d318091b98b, 0x2cd32439810844aa3d318811b98d, 0x2cd31c3a009044aa3d1b0091b993, 0x2cd31c3a010844aa3d1b0811b995, 0x43a1b510c8282954b043a18979e0, 0x49218d3b42802d1218c3cb017a07, 0x3c521318ac8040cd293a3181ba6a, 0x3c520b192c8040cd293a1b01ba6c, 0x3c519320ac8040cd2923b181ba72, 0x3c518b212c8040cd29239b01ba74, 0x34521398ac8040cad13a3181baaa, 0x34520b992c8040cad13a1b01baac, 0x345193a0ac8040cad123b181bab2, 0x34518ba12c8040cad1239b01bab4, 0x4c3b2d2190802d4c3b2190817b21, 0x3ad21318c48040952cba3181bb4a, 0x3ad20b19448040952cba1b01bb4c, 0x3ad19320c48040952ca3b181bb52, 0x3ad18b21448040952ca39b01bb54, 0x32d21398c4804092d4ba3181bb8a, 0x32d20b9944804092d4ba1b01bb8c, 0x32d193a0c4804092d4a3b181bb92, 0x32d18ba144804092d4a39b01bb94])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked10_3 : table10_3.all (inspectRow 10 book11) = true := by
  decide +kernel

private def table10_4 : List Record := [
  (0x8c02a2120071140a13012601c0058,
   [0x110, 0x101, 0x163, 0x131, 0x108, 0x182, 0x137, 0x189, 0x194, 0x170, 0x146, 0x10, 0x87, 0x105, 0x98, 0x32, 0x102, 0x115, 0x159, 0x141, 0x210, 0x21, 0x43, 0x54, 0x65, 0x76, 0x9],
   [0x4c120d31ba802d4920b9c301a807, 0x4321b952848820d349c3a811e01e, 0x24ab1d4381082ca1bc530811a82a, 0x13b42504a89829bcc13050a1a858, 0x243b1d4a80902a4c39d30091a88c, 0x4c3b2d2190802d4c3b219081a8a1, 0x43b4ad20918234c3a980951e0e8, 0x1bc3252c809029c4ba350091a914, 0x234399528c8020c3c9d32901e185, 0x1a413d084ab0294300cd3a19a9c0, 0x1acb253c01082c1a3cb50811aa12, 0x234a98d394002409cbd31281e223, 0x18ca351403a82c18b03d2491aa60, 0x3acb451a09002c353c9a0901ab01, 0x284c3b5118a0243b2d0118c9e350])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked10_4 : table10_4.all (inspectRow 10 book11) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem layer11 : ListsAll 11 book11 :=
  extend_all layer10 (by decide) (table10_0 ++ (table10_1 ++ (table10_2 ++ (table10_3 ++ (table10_4))))) (by decide +kernel)
    (append_checked checked10_0 (append_checked checked10_1 (append_checked checked10_2 (append_checked checked10_3 (checked10_4)))))

-- Extension from 11 to 12 vertices. Each adjacency row occupies 12 bits.
private def book12 : List Nat := [
  0x1001001001001001001001001001001ffe,
  0x7fe8018018018018018018018018018017fe,
  0x33fe401401401401401401401401c00bfc,
  0x73fe401401401401401401401c00c00bf8,
  0xf3fe401401401401401401c00c00c00bf0,
  0x1f3fe401401401401401c00c00c00c00be0,
  0x3fe3fec01c01c01c01c01c01c01c01c013fe,
  0x1fe0031fea01a01a01a01a01a01a01e005fc,
  0x70071fe201201201201201201e00e00df8,
  0x1fe0071fea01a01a01a01a01a01e00e005f8,
  0x5f88071fea01a01a01a01a01a016006005f8,
  0xf00f1fe201201201201201e00e00e00df0,
  0x1fe00f1fea01a01a01a01a01e00e00e005f0,
  0x5f080f1fea01a01a01a01a016006006005f0,
  0x1f01f1fe201201201201e00e00e00e00de0,
  0x1fe01f1fea01a01a01a01e00e00e00e005e0,
  0x1fe1fe1fee01e01e01e01e01e01e01e011fe,
  0xfe0fe0030fed01d01d01d01d01d01f002fc,
  0x2fc0fe8030fed01d01d01d01d01d017002fc,
  0x3040fe8038fa501501501501501c017002fc,
  0x30c0fe8038f2501501501501c01c017002fc,
  0x31c0fe8038e2501501501c01c01c017002fc,
  0xfe0070070fe901901901901901f00f006f8,
  0xfe0fe0070fed01d01d01d01d01f00f002f8,
  0x10a0fe0078f4501501501501c01700e002f8,
  0x11a0fe0078e4501501501c01c01700e002f8,
  0x2f80fe8070fed01d01d01d01d017007002f8,
  0x3180fe8078e6501501501c01c017007002f8,
  0x3380fe8078c6501501c01c01c017007002f8,
  0x3780fe807886501c01c01c01c017007002f8,
  0x2f82f8c070fed01d01d01d01d013003002f8,
  0xf00f00f0fe101101101101f00f00f00ef0,
  0xfe00f00f0fe901901901901f00f00f006f0,
  0x6f080f80f0fe9019019019017007007006f0,
  0xfe0fe00f0fed01d01d01d01f00f00f002f0,
  0x1160fe00f8e8501501501c01700e00e002f0,
  0x1320fe00f8cc501501c01c01700700e002f0,
  0x2f00fe80f0fed01d01d01d017007007002f0,
  0x3700fe80f88e501c01c01c017007007002f0,
  0x2f02f0c0f0fed01d01d01d013003003002f0,
  0xfe0fe0fe0fef01f01f01f01f01f01f010fe,
  0x7e07e07e00307ee81e81e81e81e81f8017c,
  0x17c07e07e80307ee81e81e81e81e8178017c,
  0x18407e07e80387a681681681681e0178017c,
  0x18c07e07e803872681681681e01e0178017c,
  0x19c07e07e803862681681e01e01e0178017c,
  0x1bc07e07e803842681e01e01e01e0178017c,
  0x38c07e872803872681681681c01c0178017c,
  0x39c07e862803862681681c01c01c0178017c,
  0x8517c07e40387a681681681681e00380978,
  0x8d17c07e403872681681681e00e00380970,
  0x9d17c07e403862681681e00e00e00380960,
  0xbd17c07e403842681e00e00e00e00380940,
  0x308184876c0347a28128128188160138017c,
  0x318184866c0347a28128188188160138017c,
  0x338184846c0347a28188188188160138017c,
  0x71888486680347a28128188188160138017c,
  0xf18c07e403472281281281e00e00b80970,
  0x8d18c07e403c72281281281e00e00380970,
  0x8f18c07e403c70281281281e00e00b00970,
  0x33018c84ec0347228188188160160138017c,
  0x63098c84e40347228188188160160138017c,
  0x7e07e00700707ec81c81c81c81f80f80378,
  0x9a07e007007864481481c01c01780f00378,
  0x37807e80780707ec81c81c81c81780780378,
  0x39807e807807866481481c01c01780780378,
  0x7e07e07e00707ee81e81e81e81f80f80178,
  0x8a07e07e007874681681681e01780f00178,
  0x9a07e07e007864681681e01e01780f00178,
  0x17807e07e80707ee81e81e81e81780780178,
  0x19807e07e807866681681e01e01780780178,
  0x1b807e07e807846681e01e01e01780780178,
  0x28a07e874007874681681681c01780d00178,
  0x29a07e864007864681681c01c01780d00178,
  0x39807e866807866681681c01c01780780178,
  0x3b807e846807846681c01c01c01780780178,
  0x20c08a872007474281281281c01980700178,
  0x57088a07e807474a81a81a81601380700178,
  0x17809a07e807464a81a81e01e01380700178,
  0x19809a07e807c64281281e01e01380700178,
  0x21c09a862007464281281c01c01980700178,
  0x9917807e407866681681e00e00380380960,
  0x17817807ec0707ee81e81e81e81380380178,
  0x1b817807ec07846681e01e01e01380380178,
  0x8b19807e407c64281281601e00380b00970,
  0x8f19807e407c60281281601e00b00b00970,
  0x36019881ec07466881881601601380380178,
  0xf1b807e407446281601601e00b80b80970,
  0x1b81b807ec07c46281e01e01e01380380178,
  0x178178178e0707ee81e81e81e81180180178,
  0x7e00f00f00f07e881881881f80f80f80770,
  0x7e07e00f00f07ec81c81c81f80f80f80370,
  0x9607e00f00f868481481c01780f00f00370,
  0x37007e80f80f07ec81c81c81780780780370,
  0x7e07e07e00f07ee81e81e81f80f80f80170,
  0x9607e07e00f868681681e01780f00f00170,
  0x7e07e07e07e07ef81f81f81f81f81f8107e,
  0xc403e03e03e80383a741741741f017c00bc,
  0xcc03e03e03e803832741741f01f017c00bc,
  0xdc03e03e03e803822741f01f01f017c00bc,
  0x1cc03e03e832803832741741e01e017c00bc,
  0x450bc03e03e40383a741741741f003c08b8,
  0x4d0bc03e03e403832741741f00f003c08b0,
  0x5d0bc03e03e403822741f00f00f003c08a0,
  0xcc0bc03e03ec03832741741f01f013c00bc,
  0x14d0bc03e832403832741741e00e003c08b0,
  0x1c40bc03e83ac0383a741741741e013c00bc,
  0x1cc0bc03e832c03832741741e01e013c00bc,
  0x470c403e03e403c38341341341f00b808b8,
  0x1880c403e836c0343a341341a417013c00bc,
  0x1980c403e826c0343a341a41a417013c00bc,
  0x1b80c403e806c0343aa41a41a417013c00bc,
  0x3880c4836836c0343a3413418417013c00bc,
  0x3980c4826826c0343a3418418417013c00bc,
  0x59884403e82680343a341a41a417013c00bc,
  0x78884483683680343a3413418417013c00bc,
  0x70cc03e03e403432341341701f00bc08b8,
  0xf0cc03e03e403432341341f00f00bc08b0,
  0x470cc03e03e403c30341341701f00b808b8,
  0x4d0cc03e03e403c32341341f00f003c08b0,
  0x1940cc03e82ac03432341a41701e013c00bc,
  0x1b00cc03e80ec03432a41a417017013c00bc,
  0x1c40cc03e83ac03c32341341701e013c00bc,
  0x3b00cc80e80ec034328418417017013c00bc,
  0x5308cc03e80e403432a41a417017013c00bc,
  0x7308cc80e80e4034328418417017013c00bc,
  0x14d0dc03e832403c22341701e00e003c08b0,
  0x71cc03e432403432341341601e00bc08b8,
  0x471cc03e432403c30341341601e00b808b8,
  0x14e1cc03ec30403c30341341e01e01a800bc,
  0x1cc1cc03ec32c03c32341341e01e013c00bc,
  0x1090450bc83620343a341341a407001c0cb0,
  0x1190450bc82620343a341a40a407001c0ca0,
  0x1b803e03e80780703ee41e41e417c07c01b8,
  0x10c04a03e832007434341341e01ac07800b8,
  0x11204a03e82c007434341a417013c0e800b8,
  0x19804a03e826807434341a41e013c07800b8,
  0x30c04a832832007434341341c018c07800b8,
  0x4b084a03e03e807434b41b417013c07800b8,
  0x5b084a03e80e807434a41a417013c07800b8,
  0x1d80b803e826c07826741e01e013c03c00b8,
  0x4b0d803e03e407c24341701f003c0b808b0,
  0x10b0d803e834407426341701e003c0ac08b0,
  0x14b0d803e834407c24341701e003c0a808b0,
  0x532b044a03e407a24541d003011c0b808a8,
  0x7108c886480e41660321a8a15213811e005c,
  0x2890d886401ec0660321a521d203811e0854
]

private def table11_0 : List Record := [
  (0x10010010010010010010010010017fe,
   [0x21, 0x221, 0x332, 0x231, 0x112, 0x321],
   [0x5d4c3b2a19085d4c3b2a190800001, 0x5d4c3b2a19085d4c3b2a190800ffe]),
  (0x3fe4014014014014014014014014013fe,
   [0x2a0, 0x3a0, 0x221, 0x321, 0x231, 0x331, 0x232, 0x332],
   [0x5d4c3b2a19085d4c3b2a1908033fe, 0x55cc3b2a190855cc3b2a190800c01]),
  (0x31fe2012012012012012012016005fc,
   [0x232, 0x332, 0x242, 0x342, 0x243, 0x343],
   [0x843b2a195d49084c3b2a1dd01803, 0x5d4c3b2a19085d4c3b2a1908039fe, 0x54dc3b2a19084dd43b2a190801201, 0x58843b2a1954d8843b2a195483dfc, 0x54c3b2a1958815d4c3b2a18801e00]),
  (0x71fe2012012012012012016006005f8,
   [0x221, 0x321, 0x243, 0x343, 0x253, 0x353, 0x254, 0x354],
   [0x5d4c3b2a19085d4c3b2a190804007, 0x5d4c3b2a19085d4c3b2a1908049fe, 0x54dc3b2a19084dd43b2a190801a01, 0x5d4c3b2a19085d4c3b2a1908055f8, 0x54c3b2a1d9081dd4c3b2a10802600]),
  (0xf1fe2012012012012016006006005f0,
   [0x221, 0x321, 0x231, 0x331, 0x232, 0x332],
   [0x5d4c3b2a19085d4c3b2a19080580f, 0x5d4c3b2a19085d4c3b2a1908061fe, 0x54dc3b2a19084dd43b2a190802201, 0x5d4c3b2a19085d4c3b2a190806df0, 0x54c3b2a5990825d4c3b2990802e00]),
  (0x1f1fe2012012012016006006006005e0,
   [0x221, 0x321, 0x231, 0x331, 0x232, 0x332],
   [0x5d4c3b2a19085d4c3b2a19080701f, 0x5d4c3b2a19085d4c3b2a1908079fe, 0x54dc3b2a19084dd43b2a190802a01, 0x584a190c3b2d584a190c3b2d075e0, 0x4da190c3b2d4852190c3b2d82e00]),
  (0x1fe1fe6016016016016016016016011fe,
   [0x290, 0x390, 0x2a0, 0x3a0, 0x2a9, 0x3a9],
   [0x5d4c3b2a19085d4c3b2a1908081fe, 0x54dc3b2a19084dd43b2a190803601]),
  (0xfe0030fe5015015015015015017002fc,
   [0x232, 0x332, 0x242, 0x342, 0x243, 0x343],
   [0x5083b2a195cc158843b2a1d485003, 0x5d4c3b2a19085d4c3b2a1908088fe, 0x5d4c3b2a19085d4c3b2a1908092fc, 0x54c5bb2a190845d4bb2a190803d01, 0x54c3b2a1958815d4c3b2a18804f00]),
  (0x70070fe1011011011011017007006f8,
   [0x221, 0x321, 0x243, 0x343, 0x253, 0x353, 0x254, 0x354],
   [0x1083b2a1dd4c190843b2a5d485807, 0x5d4c3b2a19085d4c3b2a19080b0fe, 0x54c5bb2a190845d4bb2a190804101, 0x59083b2a1d4c59083b2a1d4c0b6f8, 0x54c3b2a1d9081dd4c3b2a10805f00]),
  (0xfe0070fe5015015015015017007002f8,
   [0x221, 0x321, 0x243, 0x343, 0x253, 0x353, 0x254, 0x354],
   [0x55cc3b2a190855cc3b2a19080b007, 0x5d4c3b2a19085d4c3b2a19080b8fe, 0x5d4c3b2a19085d4c3b2a19080d2f8, 0x54c5bb2a190845d4bb2a190804d01, 0x54c3b2a1d9081dd4c3b2a10806700]),
  (0x2f84070fe5015015015015013003002f8,
   [0x2a0, 0x3a0, 0x221, 0x321, 0x243, 0x343, 0x253, 0x353, 0x254, 0x354],
   [0x55cc3b2a190855cc3b2a19080d0fe, 0x5d4c3b2a19085d4c3b2a19080f2f8, 0x54c3b2a1d9081dd4c3b2a10806b00, 0x51083b2a1dcc15883b2a1d4c0b407, 0x54c5bb2a190845d4bb2a190805501]),
  (0xf00f0fe1011011011017007007006f0,
   [0x221, 0x321, 0x231, 0x331, 0x232, 0x332],
   [0x5d4c3b2a19085d4c3b2a19080f80f, 0x5d4c3b2a19085d4c3b2a1908100fe, 0x54c5bb2a190845d4bb2a190805901, 0x5d4c3b2a19085d4c3b2a190810ef0, 0x54c3b2a5990825d4c3b2990807700]),
  (0xfe00f0fe5015015015017007007002f0,
   [0x221, 0x321, 0x231, 0x331, 0x232, 0x332],
   [0x55cc3b2a190855cc3b2a19081000f, 0x5d4c3b2a19085d4c3b2a1908110fe, 0x5d4c3b2a19085d4c3b2a190812af0, 0x54c5bb2a190845d4bb2a190806501, 0x54c3b2a5990825d4c3b2990807f00]),
  (0x2f040f0fe5015015015013003003002f0,
   [0x2a0, 0x3a0, 0x221, 0x321, 0x231, 0x331, 0x232, 0x332],
   [0x55cc3b2a190855cc3b2a1908128fe, 0x5d4c3b2a19085d4c3b2a190813af0, 0x5045990bb2a4c584a190bb2d07300, 0x55cc3b2a190855cc3b2a190810c0f, 0x54c5bb2a190845d4bb2a190806d01]),
  (0xfe0fe0fe7017017017017017017010fe,
   [0x280, 0x380, 0x290, 0x390, 0x298, 0x398],
   [0x5d4c3b2a19085d4c3b2a1908140fe, 0x54c5bb2a190845d4bb2a190808701])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked11_0 : table11_0.all (inspectRow 11 book12) = true := by
  decide +kernel

private def table11_1 : List Record := [
  (0x7e07e00307e68168168168168178017c,
   [0x232, 0x332, 0x242, 0x342, 0x243, 0x343],
   [0x548832a195c395d083b2a1cc0f003, 0x5d4c3b2a19085d4c3b2a19081487e, 0x5d4c3b2a19085d4c3b2a19081517c, 0x54c3db2a19083dd4c32a190808e81, 0x54c3b2a1958815d4c3b2a1880bf80]),
  (0x17c07e40307e68168168168168138017c,
   [0x2a0, 0x3a0, 0x232, 0x332, 0x242, 0x342, 0x243, 0x343],
   [0x55cc3b2a190855cc3b2a19081507e, 0x4dd0832a1943d4d8832a19439517c, 0x54c3b2a1958815d4c3b2a1880d380, 0x4d0832a195c3955883b2a1cc0d403, 0x54c3db2a19083dd4c32a190809681]),
  (0x18407e40347a28128128128160138017c,
   [0x243, 0x343, 0x253, 0x353, 0x254, 0x354],
   [0x55cc3b2a190855cc3b2a19081587e, 0x3d80d132a1c4d380daa193449717c, 0x3940b2a1dd49084532a1cbd8e984, 0x54c3db2a19083dd4c32a190809a81, 0x44d032a1d8939cd583b2a0940a380, 0x380d132a1dc49400db2a1bcd0ec03, 0x5b940b2a1d4d083caa194359747a, 0x54c3b2a1d9081dd4c3b2a1080a601]),
  (0x18c07e40347228128128160160138017c,
   [0x232, 0x332, 0x254, 0x354, 0x264, 0x364, 0x265, 0x365],
   [0x55cc3b2a190855cc3b2a19081607e, 0x3d80d1932a44d380da1932c49697c, 0x3858d1932a44cb80da1932c51818c, 0x54c3db2a19083dd4c32a19080a281, 0x54c3b2a1958815d4c3b2a1880db80, 0x380d1932a5c49400daa1bb4d0e403, 0x54dc3b2a19084dd43b2a190817c72, 0x54c3b2a5990825d4c3b299080ae01]),
  (0x7e00700707e481481481481780780378,
   [0x221, 0x321, 0x243, 0x343, 0x253, 0x353, 0x254, 0x354],
   [0x510832a1dcc39d9083b2a54c10807, 0x5d4c3b2a19085d4c3b2a19081f07e, 0x5d4c3b2a19085d4c3b2a190820378, 0x54c3db2a19083dd4c32a19080b481, 0x54c3b2a1d9081dd4c3b2a10810780]),
  (0x7e07e00707e681681681681780780178,
   [0x221, 0x321, 0x243, 0x343, 0x253, 0x353, 0x254, 0x354],
   [0x54dc3b2a19084dd43b2a19081f007, 0x5d4c3b2a19085d4c3b2a19082107e, 0x5d4c3b2a19085d4c3b2a190822978, 0x54c3db2a19083dd4c32a19080be81, 0x54c3b2a1d9081dd4c3b2a10811780]),
  (0x8a07e007474281281281601380700178,
   [0x254, 0x354, 0x264, 0x364, 0x265, 0x365],
   [0x10854b2a5c1b9c39032a0dd49d007, 0x55cc3b2a190855cc3b2a19082187e, 0x18bc4b2a5d10193c4b2a58d01d08a, 0x44dd032a118bcc55832a118ba4178, 0x54c3db2a19083dd4c32a19080c281, 0x44d032a5918ba4d583b2918c0cb80, 0x54dc3b2a19084dd43b2a190824474, 0x54c3b2a5990825d4c3b299080ce01, 0x54c3b2a1958815d4c3b2a18811f00]),
  (0x9a07e007464281281601601380700178,
   [0x243, 0x343, 0x265, 0x365, 0x110, 0x101, 0x183, 0x184, 0x98, 0x120, 0x102, 0x187, 0x171, 0x1a8, 0x12a, 0x43, 0x54, 0x123, 0x124, 0x221, 0x132, 0x142, 0x65, 0x76],
   [0x54dc3b2a19084dd43b2a19081f807, 0x55cc3b2a190855cc3b2a19082207e, 0x3cdc521b28904bd45a1b28902489a, 0x5d4c3b2a19085d4c3b2a190827178, 0x54c3db2a19083dd4c32a19080ca81, 0x54c3b2a1d9081dd4c3b2a10812380, 0x54dc3b2a19084dd43b2a190824c64, 0x3cc55a1b28903c54da1b28900ce01, 0x3cc521b2d8901c54daa3b09012700]),
  (0x17807e40707e681681681681380380178,
   [0x2a0, 0x3a0, 0x221, 0x321, 0x243, 0x343, 0x253, 0x353, 0x254, 0x354],
   [0x55cc3b2a190855cc3b2a19082287e, 0x5d4c3b2a19085d4c3b2a190829178, 0x54c3b2a1d9081dd4c3b2a10812b80, 0x54dc3b2a19084dd43b2a190820407, 0x54c3db2a19083dd4c32a19080d681])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked11_1 : table11_1.all (inspectRow 11 book12) = true := by
  decide +kernel

private def table11_2 : List Record := [
  (0x19807e407466281281601601380380178,
   [0x221, 0x321, 0x243, 0x343, 0x265, 0x365, 0x110, 0x120, 0x101, 0x102, 0x185, 0x186, 0x21, 0x32, 0x131, 0x141, 0x132, 0x142, 0x43, 0x54, 0x137, 0x147],
   [0x55cc3b2a190855cc3b2a19082307e, 0x44dd03290a1bcc5583290a1ba5178, 0x44dd03290a1bcc5583290a1ba0998, 0x54c3db2a19083dd4c32a19080da81, 0x44d032d90a1bacd583b10a1c0e380, 0x54dc3b2a19084dd43b2a190820c07, 0x54dc3b2a19084dd43b2a190825466, 0x54c3b2da19082dd4c3b219080e601]),
  (0x1b807e407446281601601601380380178,
   [0x221, 0x321, 0x243, 0x343, 0x253, 0x353, 0x254, 0x354],
   [0x55cc3b2a190855cc3b2a19082387e, 0x55cc3b2a190855cc3b2a190829978, 0x5d4c3b2a19085d4c3b2a19082c1b8, 0x54c3db2a19083dd4c32a19080e281, 0x54c3b2a1d9081dd4c3b2a10813380, 0x4d130dc2a1b8355a8c2194b818407, 0x54dc3b2a19084dd43b2a190825c46, 0x54c3b5aa190835d4c3aa19080ee01]),
  (0x17817860707e681681681681180180178,
   [0x290, 0x390, 0x2a0, 0x3a0, 0x2a9, 0x3a9],
   [0x54dc3b2a19084dd43b2a19082907e, 0x5d4c3b2a19085d4c3b2a19082c978, 0x54c3b2a1d9081dd4c3b2a10813980, 0x5490832a1dc395d0832a1cc39f607, 0x54c3db2a19083dd4c32a19080f681]),
  (0xf00f00f07e081081081780780780770,
   [0x221, 0x321, 0x231, 0x331, 0x232, 0x332],
   [0x19385d4c32a0bb2a4990dd041380f, 0x5d4c3b2a19085d4c3b2a19082d07e, 0x54c3db2a19083dd4c32a19080f881, 0x5990832a54c3d990832a54c3ad770, 0x5483d990b2a43dd04190b2a493f80]),
  (0x7e00f00f07e481481481780780780370,
   [0x221, 0x321, 0x231, 0x331, 0x232, 0x332],
   [0x55cc3b2a190855cc3b2a19082d00f, 0x5d4c3b2a19085d4c3b2a19082d87e, 0x5d4c3b2a19085d4c3b2a19082eb70, 0x54c3db2a19083dd4c32a190810481, 0x4d03d990b2a43d584190b2a492f80]),
  (0x37040f40f07e481481481380380380370,
   [0x2a0, 0x3a0, 0x221, 0x321, 0x231, 0x331, 0x232, 0x332],
   [0x55cc3b2a190855cc3b2a19082e87e, 0x4b2a4190dd03995b854c32a0ad370, 0x4d03d990b2a43d584190b2a490b80, 0x5190832a5cc39d90832a54c3ad40f, 0x54c3db2a19083dd4c32a190810c81]),
  (0x7e07e00f07e681681681780780780170,
   [0x221, 0x321, 0x231, 0x331, 0x232, 0x332],
   [0x54dc3b2a19084dd43b2a19082d80f, 0x5d4c3b2a19085d4c3b2a19082f07e, 0x54d83990b2a44dd03990b2a42d970, 0x54c3db2a19083dd4c32a190811681, 0x5483d990b2a43dd04190b2a491780]),
  (0x9607e00f468281281601380700700170,
   [0x221, 0x321, 0x265, 0x365, 0x110, 0x120, 0x101, 0x102, 0x184, 0x187, 0x43, 0x13a, 0x171, 0x172, 0x21, 0x32, 0x151, 0x161, 0x152, 0x162],
   [0x54dc3b2a19084dd43b2a19082e00f, 0x55cc3b2a190855cc3b2a19082f87e, 0x44dd0329a10bcc558329a10bae096, 0x3cd85109a32c4bd05909a32c2e170, 0x54c3db2a19083dd4c32a190811a81, 0x4d459b290a3bcd402a0b19592380, 0x4dbc10a1b2d4853c10a1b2dae468, 0x3cc55a3290983c54daa3099012601, 0x3c855909a32c3c505909a32c91f00]),
  (0x7e07e07e07e78178178178178178107e,
   [0x270, 0x370, 0x280, 0x380, 0x287, 0x387],
   [0x5d4c3b2a19085d4c3b2a19083007e, 0x54c3db2a19083dd4c32a190814781]),
  (0x3e03e03e00303e7417417417417c00bc,
   [0x232, 0x332, 0x242, 0x342, 0x243, 0x343],
   [0x54c082a195bb15d48832a1c3ac803, 0x2a1b95d4c300b2a1c15d4b809483e, 0x2a1b954c3580932a41dd4b80a10bc, 0x54c3b5aa190835d4c3aa190814f41, 0x54c3b2a1958815d4c3b2a188217c0]),
  (0xbc03e03e40303e7417417417413c00bc,
   [0x2a0, 0x3a0, 0x232, 0x332, 0x242, 0x342, 0x243, 0x343],
   [0x2a1b95cc3500b12a41dd4b80a103e, 0x2a1b94c35d009932c25d4b80af0bc, 0x54c3b2a1958815d4c3b2a18822bc0, 0x4c5082a195bb14dd0832a1c3a9403, 0x54c3b5aa190835d4c3aa190815741])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked11_2 : table11_2.all (inspectRow 11 book12) = true := by
  decide +kernel

private def table11_3 : List Record := [
  (0xc403e03e40343a3413413417013c00bc,
   [0x243, 0x343, 0x253, 0x353, 0x254, 0x354],
   [0x55cc3b2a190855cc3b2a19083083e, 0x3aa1d0cc58311baa58d4c031310bc, 0x4b138aa1dd410d03caa1c35a98c4, 0x54c3b5aa190835d4c3aa190815b41, 0x3cc502a1d8931c54d832a093963c0, 0x3480d12a1dbc13d00daa1b44a9c03, 0x52a1b94c5b009daa3954c300b143a, 0x54c3b2a1d9081dd4c3b2a10816701]),
  (0xcc03e03e4034323413417017013c00bc,
   [0x232, 0x332, 0x254, 0x354, 0x298, 0x398, 0x110, 0x101, 0x174, 0x175, 0x87, 0x280, 0x290, 0x178, 0x179, 0x162, 0x163, 0x126, 0x136, 0x1a4, 0x1a5],
   [0x55cc3b2a190855cc3b2a19083103e, 0x55cc3b2a190855cc3b2a1908340bc, 0x34858d192a3c43500d992a3cb58cc, 0x5d4c3b2a19085d4c3b2a19083c194, 0x5d4c3b2a11885d4c3b2a11883c198, 0x5d4c3b2299085d4c3b2299083c1a4, 0x5d4c3b2291885d4c3b2291883c1a8, 0x5d44bb2a19085d44bb2a19083c294, 0x5d44bb2a11885d44bb2a11883c298, 0x5d44bb2299085d44bb2299083c2a4, 0x5d44bb2291885d44bb2291883c2a8, 0x54c3b5aa190835d4c3aa190816341, 0x54c3b2a1958815d4c3b2a188233c0, 0x84b4195baa5204b9c10b2dd25403, 0x54c5bb2a190845d4bb2a190832432, 0x54c3b2a5990825d4c3b2990816f01]),
  (0xdc03e03e4034223417017017013c00bc,
   [0x232, 0x332, 0x242, 0x342, 0x243, 0x343],
   [0x55cc3b2a190855cc3b2a19083183e, 0xa1933d84c52a89933854c5a310bc, 0x34858d2192bc43500d92a1bcb50dc, 0x54c3b5aa190835d4c3aa190816b41, 0x54c3b2a1958815d4c3b2a18823bc0, 0x84b42195bad184b940b2a5d17c03, 0x4c528ba195b014dd30c2a1b82c422, 0x54c3b2da19082dd4c3b2190817701]),
  (0x1cc03e4324034323413416016013c00bc,
   [0x232, 0x332, 0x254, 0x354, 0x286, 0x386, 0x110, 0x101, 0x174, 0x175, 0x87, 0x290, 0x197, 0x179, 0x112, 0x113, 0x32, 0x43, 0x162, 0x182, 0x163, 0x183],
   [0x55cc3b2a190855cc3b2a19083203e, 0x55cc3b2a190855cc3b2a1908358bc, 0x5d4c3b2a19085d4c3b2a1908411cc, 0x54c3b5aa190835d4c3aa190817b41, 0x54c3b2a1958815d4c3b2a188253c0, 0x4d2a0db99430355928cc21b820c03, 0x2a5483dc3190acc231dd1083ac432, 0x54c3b2a5990825d4c3b2990818601]),
  (0x450bc03e20343a3413413417001c04b8,
   [0x243, 0x343, 0x253, 0x353, 0x254, 0x354],
   [0x54dc3b2a19084dd43b2a19083283e, 0x1300caa1dd3c19380d32a5c499045, 0x545c882a193b4dc5082a193b328bc, 0x3c3102a1d8d498855cb2a413991c0, 0xc8132a1dbd418d013b2a45c99203, 0x54c3b5aa190835d4c3aa190818b41, 0x3c5b102a18d4c8855c2a1b9332c3a, 0xcd8132a1bd448d0132a1bdc32cb8, 0x54c3b2a1d9081dd4c3b2a10819700]),
  (0x4d0bc03e2034323413417007001c04b0,
   [0x232, 0x332, 0x254, 0x354, 0x110, 0x101, 0x172, 0x173, 0x87, 0x120, 0x130, 0x1a1, 0x119, 0x102, 0x103, 0x167, 0x32, 0x43, 0x112, 0x113, 0x178],
   [0x54dc3b2a19084dd43b2a19083303e, 0x44b1b95d2a082a55bc9943084084d, 0x545c882a193b4dc5082a193b330bc, 0x54c3b2a1958815d4c3b2a188289c0, 0x544882a195bb15cd0832a1c3a8a03, 0x54c3b5aa190835d4c3aa190819341, 0x54c5bb2a190845d4bb2a190834c32, 0x544d882a193b45cd082a193b34cb0, 0x54c3b2a5990825d4c3b2990819f00])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked11_3 : table11_3.all (inspectRow 11 book12) = true := by
  decide +kernel

private def table11_4 : List Record := [
  (0x5d0bc03e2034223417007007001c04a0,
   [0x232, 0x332, 0x242, 0x342, 0x243, 0x343],
   [0x54dc3b2a19084dd43b2a19083383e, 0x2bdd0ca190344c3050daa1b93605d, 0x545c882a193b4dc5082a193b338bc, 0x33c04a1958ad183cd58b2a141c9c0, 0xcb42195bad184b940b2a559ca03, 0x54c3b5aa190835d4c3aa190819b41, 0x28d3c2195b049c83c15b2a509dc22, 0x2bd0ca1958341cb850db2a411dca0, 0x54c3b2da19082dd4c3b219081a700]),
  (0x1880c443660323a1411414413011c00bc,
   [0x254, 0x354, 0x110, 0x101, 0x174, 0x175, 0x121, 0x112, 0x183, 0x131, 0x1a6, 0x162, 0x12a, 0x43, 0x32, 0x139, 0x198, 0x54, 0x65, 0x241, 0x251, 0x87, 0x194, 0x195, 0x1a4, 0x1a5, 0x291],
   [0x3d584c2a09934d3b582a109c398bc, 0x1041b8dcaa5328a4b81945b51e8c4, 0x54c3b5aa190835d4c3aa19081a941, 0x183138dd2a4c2a083c995c351e988, 0x3d04c2a589932543d832909c9c1c0, 0x4d5b3c2a11884d5b3c2a11883823a, 0x4d33c2a59188255bc4b291881b301, 0x54dc3b2a19084dd43b2a190838436, 0x54c3b2a5990825d4c3b299081b441, 0x4c00d1aa15bb13dd082a31c4abe03]),
  (0x1980c442660323a1414414413011c00bc,
   [0x243, 0x343, 0x110, 0x101, 0x175, 0x159, 0x162, 0x193, 0x194, 0xa9, 0x251, 0x198, 0x12a, 0x65, 0x252, 0x126, 0x21, 0x157, 0x43, 0x54, 0x183, 0x184, 0x123, 0x124, 0x132, 0x142],
   [0x4c580d21a93b4b5d081aa13c3a0bc, 0x3c31521a8dc8138d5ca32c182a8c4, 0x54c3b5aa190835d4c3aa19081b141, 0x133a29dd0c842a104d3c3598bf998, 0x53c482a1d8931dc4d032a0939e9c0, 0x3c5b1521a8c84b0d5c1aa3903b23a, 0x54c3b2a1d9081dd4c3b2a1081e301, 0x54dc3b2a19084dd43b2a190838c26, 0x54c3b2da19082dd4c3b219081bc41, 0xc84321dba9520541b9328dca7e03]),
  (0xf0cc03e2032321411417007005c04b0,
   [0x232, 0x332, 0x254, 0x354, 0x120, 0x130, 0x102, 0x103, 0x1a4, 0x1a5, 0x1a6, 0x109, 0x87, 0x172, 0x173, 0x32, 0x43, 0x142, 0x152, 0x143, 0x153],
   [0x40993b2a5d48190dbb2a4c503e80f, 0x54dc3b2a19084dd43b2a19083a83e, 0x4399082a5cd31895d02a4c3b3d8cc, 0x54c3b5aa190835d4c3aa19081c941, 0x354882a195bc15480db2a1c3ab203, 0x40aa3d195b049b05b94c2a50bea32, 0x53580c992a3c4db00d192a3c3dcb0, 0x4d40358992a3b55c8390a1ac28dc0, 0x3043d5992a0cb384c5992a0d1cf00]),
  (0x4d0cc03e2036321411417007001c04b0,
   [0x232, 0x332, 0x254, 0x354, 0x110, 0x101, 0x172, 0x173, 0x194, 0x195, 0x127, 0x137, 0x21, 0x190, 0x178, 0x112, 0x113, 0x54, 0x65, 0x174, 0x175],
   [0x54dc3b2a19084dd43b2a19083b83e, 0x431b95d2a4883295c521cb882484d, 0x3b1902a0d5cc11885d32cc23ae0cc, 0x54c3b5aa190835d4c3aa19081d141, 0x3b1902a58d4c21085d32cc1b9f9c0, 0xd4305b992a4b504ac10a1dbab203, 0x53580c992a3c4db00d192a3c3ecb0, 0x44d2ba5b1900acd5ba431900b4e32, 0x3043d5992a0cb384c5992a0d1df00]),
  (0x3e03e00700703e6416416417c07c01b8,
   [0x221, 0x321, 0x243, 0x343, 0x253, 0x353, 0x254, 0x354],
   [0x12a18dc3d4b03192a0d4c5b82d007, 0x2a100dd4b439b2a109dd04bc2903e, 0x5d4c3b2a19085d4c3b2a1908429b8, 0x54c3b5aa190835d4c3aa19081f641, 0x54c3b2a1d9081dd4c3b2a1082dfc0]),
  (0x1b803e40740703e6416416413c03c01b8,
   [0x2a0, 0x3a0, 0x221, 0x321, 0x243, 0x343, 0x253, 0x353, 0x254, 0x354],
   [0x55cc3b2a190855cc3b2a19084283e, 0x4dd1082a1c3b54d9082a1c3b429b8, 0x54c3b2a1d9081dd4c3b2a1082ebc0, 0x154b05c3aa18b54aa4190d83aec07, 0x54c3b5aa190835d4c3aa190820641])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked11_4 : table11_4.all (inspectRow 11 book12) = true := by
  decide +kernel

private def table11_5 : List Record := [
  (0x4a03e03e0074343413417013c07800b8,
   [0x254, 0x354, 0x298, 0x398, 0x110, 0x101, 0x173, 0x136, 0x10a, 0x1a2, 0x161, 0xa, 0x1a7, 0x87, 0x174, 0x175, 0x231, 0x102, 0x1a4, 0x1a5, 0x178, 0x179, 0x1a8, 0x1a9],
   [0x92d24c5bb19baa10c304d5b4807, 0x39aa515cc030aba1d8cc53013283e, 0x309aba4c5d01192a3dc34850b484a, 0x39aa514c58309baa58cc5301330b8, 0x5d4c3b2a19085d4c3b2a190843912, 0x454dbb229908454dbb2299084391c, 0x5d4c3b2299085d4c3b22990843922, 0x454dbb2a1908454dbb2a19084392c, 0x5d4c3b2a19085d4c3b2a190844198, 0x5d4c3b2299085d4c3b229908441a8, 0x5d44bb2a19085d44bb2a190843a12, 0x4d45bb229908455cbb22990843a1c, 0x5d44bb2299085d44bb22990843a22, 0x4d45bb2a1908455cbb2a190843a2c, 0x5d44bb2a19085d44bb2a190844298, 0x5d44bb2299085d44bb229908442a8, 0x54c3b5aa190835d4c3aa190821b41, 0x3cc502a5918b2454d832918ba23c0, 0x512a39cc5b009daa394c3500b3434, 0x5bcc502a118b5bcc502a118b44514, 0x5bcc5022918b5bcc5022918b44524, 0x53cb582990a43dc85428a1933c590, 0x53cb582190ac3dc8540aa1933c5a0, 0x5bc4d02a118b5bc4d02a118b44614, 0x5bc4d022918b5bc4d022918b44624, 0x304d23891adc0c4835939a2d3c690, 0x304d2b891a5c0c4835b91a2d3c6a0, 0x54c3b2a5990825d4c3b2990822701, 0x54c3b2a1958815d4c3b2a1882ff80]),
  (0xb803e03e40703e7417417413c03c00b8,
   [0x2a0, 0x3a0, 0x221, 0x321, 0x243, 0x343, 0x253, 0x353, 0x254, 0x354],
   [0x12a39dcc3500b12a41d4bd80a283e, 0x2a109dd04c33b29900dd3cc22d8b8, 0x4c503590aa1bb4dd03990aa42dbc0, 0x54c5bb2a190845d4bb2a190842c07, 0x54c3b5aa190835d4c3aa190822f41])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked11_5 : table11_5.all (inspectRow 11 book12) = true := by
  decide +kernel

private def table11_6 : List Record := [
  (0xd803e03e4074263417017013c03c00b8,
   [0x221, 0x321, 0x243, 0x343, 0x298, 0x398, 0x110, 0x120, 0x101, 0x102, 0x175, 0x106, 0x15a, 0x163, 0x164],
   [0x512a39dcc300ada1b94c3500b503e, 0x3a2950cc58319baa58cd0431358b8, 0x4c3a29dd10832a5d483c3190c10d8, 0x55cb3c2a190855cb3c2a19084410a, 0x5d4c3b2a19085d4c3b2a19084710b, 0x55cb3c2a189055cb3c2a18904410c, 0x5d4c3b2a18905d4c3b2a18904710d, 0x55cb3c29a10855cb3c29a10844112, 0x5d4c3b29a1085d4c3b29a10847113, 0x55cb3c29a09055cb3c29a09044114, 0x5d4c3b29a0905d4c3b29a09047115, 0x544b3da9a09035cd3c29a0904412a, 0x544b3da9a10835cd3c29a1084412c, 0x544b3daa189035cd3c2a189044132, 0x544b3daa190835cd3c2a190844134, 0x5bcc50290a1b5bcc50290a1b4714a, 0x5d4c3b2a19085d4c3b2a19084794b, 0x5bcc5028921b5bcc502909a34714c, 0x5d4c3b2a18905d4c3b2a18904794d, 0x5bcc502909a35bcc5028921b47152, 0x5d4c3b29a1085d4c3b29a10847953, 0x5bcc502891a35bcc502891a347154, 0x5d4c3b29a0905d4c3b29a09047955, 0x55c33caa190855b4bc2a19084420a, 0x5d44bb2a19085d44bb2a19084720b, 0x55c33caa189055b4bc2a18904420c, 0x5d44bb2a18905d44bb2a18904720d, 0x55c33ca9a10855b4bc29a10844212, 0x5d44bb29a1085d44bb29a10847213, 0x55c33ca9a09055b4bc29a09044214, 0x5d44bb29a0905d44bb29a09047215, 0x54c33da9a09035d4bc29a0904422a, 0x54c33da9a10835d4bc29a1084422c, 0x54c33daa189035d4bc2a189044232, 0x54c33daa190835d4bc2a190844234, 0x5bc4d0290a1b5bc4d0290a1b4724a, 0x5d44bb2a19085d44bb2a190847a4b, 0x5bc4d028921b5bc4d02909a34724c, 0x5d44bb2a18905d44bb2a189047a4d, 0x5bc4d02909a35bc4d028921b47252, 0x5d44bb29a1085d44bb29a10847a53, 0x5bc4d02891a35bc4d02891a347254, 0x5d44bb29a0905d44bb29a09047a55, 0x54c3b5aa190835d4c3aa190823341, 0x3cc502d90a1b2c54d8310a1ba3bc0, 0x4c5128dba1b02cdd20b9943041407, 0x512a39cc5b009daa394c3500b5c26, 0x54c3b2da19082dd4c3b2190823f01]),
  (0x14a03e4340074343413416013c06800b8,
   [0x254, 0x354, 0x286, 0x386, 0x110, 0x101, 0x173, 0x132, 0x10a, 0x136, 0x138, 0x231, 0x21, 0x43, 0x114, 0x115, 0x137, 0x141, 0x151, 0x102, 0x174, 0x175, 0x176, 0x178],
   [0x14c318dbaa5028d4a4193db03e807, 0x512a39dcc300ada1b94c3500b303e, 0x33cdd022918c43c855a2918b4405a, 0x33cdd02a118c43c855aa118b4406a, 0x1baa0943584d180ad24c5b393a8b8, 0x53cc58290a1b3dcc50290a1b470d8, 0x53cc58210a9b3dcc50128a1b470e8, 0x43cdd022918b43cdd022918b4411a, 0x43cdd02a118b43cdd02a118b4412a, 0x18c33caa5d101934bc2a58d03b94a, 0x53cb58290a1c3dc854290a1b47198, 0x53cb58210a9c3dc854128a1b471a8, 0x54c3b5aa190835d4c3aa190824341, 0x43cd02a5918b244dd032918ba73c0, 0x512a39cdc300a5a9b94c3500b3c34, 0x54c3b2a5990825d4c3b2990824e01, 0x4c33d8992a53054bc10a1adae680])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked11_6 : table11_6.all (inspectRow 11 book12) = true := by
  decide +kernel

private def table11_7 : List Record := [
  (0x1d803e4264074263416016013c03c00b8,
   [0x221, 0x321, 0x243, 0x343, 0x286, 0x386, 0x110, 0x120, 0x101, 0x102, 0x175, 0x106, 0x108, 0x131, 0x141, 0x132, 0x142, 0x43, 0x54, 0x163, 0x183, 0x164, 0x184],
   [0x512a39dcc300ada1b94c3500b583e, 0x55cc03109aa3d5cc03109aa3c784b, 0x55cc03091aa3d5cc03109a2bc784d, 0x55cc0310a29bd5cc03118aa3c7853, 0x55cc0309229bd5cc03118a2bc7855, 0x55cc3b2a190855cc3b2a1908460b8, 0x55cb04109aa3d5cb04109aa3c790b, 0x55cb04091aa3d5cb04109a2bc790d, 0x55cb0410a29bd5cb04118aa3c7913, 0x55cb0409229bd5cb04118a2bc7915, 0x4c3a29dd10832a5d483c3190b59d8, 0x54c3b5aa190835d4c3aa190825341, 0x3c4d02d90a1b2c4d58310a1ba9bc0, 0x4d128dba1c30355928c21cb825407, 0x295483dc3218acc231d90d03a9c26, 0x54c3b2da19082dd4c3b2190825e01]),
  (0x10c04a4320072341411416014c03800b8,
   [0x254, 0x354, 0x110, 0x101, 0x173, 0x131, 0x109, 0x192, 0x138, 0x19a, 0x1a4, 0x1a5, 0xa, 0x187, 0x21, 0x132, 0x54, 0x65, 0x116, 0x280, 0x124, 0x125, 0x134, 0x135],
   [0x430995baa548310dad21c3c828007, 0x188142a5cd3b211b8832dc54a804a, 0x412a4bd850b1a9bdb0cc0512448b8, 0x1900b2a5d4bc21900bb2dd44a810c, 0x54c3b5aa190835d4c3aa190826141, 0x4d5b3c2a18904d5b3c2a189044a34, 0x4bb502a58994245854b2909ba8380, 0x54dc3b2a19084dd43b2a190844c32, 0x53c482a5918b25c4d032918ba84c0, 0x54c3b2a5990825d4c3b2990828601]),
  (0x2b044a03e4072345415413011c03800b8,
   [0x254, 0x354, 0x110, 0x101, 0x173, 0x132, 0x109, 0x136, 0x231, 0x21, 0x161, 0x192, 0x114, 0x115, 0x43, 0x137, 0x32, 0x141, 0x151, 0x102, 0x12a, 0x54, 0x65, 0x13a, 0x174, 0x175, 0x194, 0x195],
   [0x48433da2990d305cbc22990d47017, 0x48433daa190d305cbc2a190d47027, 0x54dc3b2a19084dd43b2a19084503e, 0x5d4c3b2a19085d4c3b2a190848053, 0x3b404da2918d303cdd22918c4705a, 0x5d4c3b2299085d4c3b22990848063, 0x3b404daa118d303cdd2a118c4706a, 0x14aa09d85343a9d0814c35ba3a0b8, 0x44ba31850d929255cb84309ac78d8, 0x44bab1850d921255cbc0309ac78e8, 0x5044bd92a09b35c4b8218a95279c0, 0x4bc305210a9d835cd4128a1bc7a15, 0x4bc305290a1d835cd4290a1bc7a25, 0x1baa095b5044a980d24c5b393a234, 0x41aa14dd0833aa3580cc539939ab0, 0x5343cd9aa09035bcc521a89027b01, 0x4c531589aa3ac5483909b25abb80, 0x145318dbaa482c8d24193db03e407, 0x305cab891a5448c035b91a2d3c41e, 0x305ca3891ad448c035939a2d3c42e, 0x1c5010dcaa3b2ca508195bb43e44a, 0x54c3b5aa190835d4c3aa190826d41]),
  (0x4b0d803e2076241413017001c05804b0,
   [0x120, 0x102, 0x173, 0x130, 0x195, 0x151, 0x1a4, 0x119, 0x161, 0x135, 0x21, 0x12a, 0x114, 0x54, 0x142, 0x32, 0x146, 0x123, 0x43, 0x65, 0x157, 0x221, 0x252, 0x116, 0x109, 0x1a2, 0x175, 0x10, 0x76, 0x191, 0x103, 0x164, 0x87, 0x231, 0x243, 0x254, 0x137, 0x108, 0x159, 0x14a],
   [0x4480b1dba5292955a389b044c780f, 0x54dc3b2a19084dd43b2a19084683e, 0x3c31a0dd29482a0d5c9bc1304004b, 0x43b180dc952a2925d48841b3c785a, 0x453a31d80c92ad15cb84309a478b8, 0x543a29dc90832da5483c3190c00d8, 0x54c3b5aa190835d4c3aa19082a141, 0x48453d92a09b345cb8218a952a1c0, 0x544928dba1b02dcd20b9943040207, 0x4d4583109aa3c55c83109aa3c7a26, 0x3b454da29188343cdd2291882a301, 0x54c5bb2a190845d4bb2a190847c34, 0x4c52925809b3acdd00c3139a404b0, 0x344d58929a3b3c48518922daa580, 0x3c52a15b1884ac855a439b10c0624, 0x3043d59a2894b384c59a28952a700])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked11_7 : table11_7.all (inspectRow 11 book12) = true := by
  decide +kernel

private def table11_8 : List Record := [
  (0x2706401e01e2036181a11a17805c0458,
   [0x243, 0x343, 0x287, 0x387, 0x120, 0x102, 0x190, 0x162, 0x126, 0x193, 0x194, 0xa9, 0x221, 0x165, 0x119, 0x197, 0x198, 0xa, 0x151, 0x191, 0x163, 0x164, 0x167, 0x168],
   [0x54a1b15c3a80add21b94c300b601e, 0x9044ba1dd32993c3082a55cc0827, 0x28a1d35cc3812ba1935cc050bd864, 0x54c3b2da19082dd4c3b21908361a1, 0xac3d4db21902bb4c25190d83da03, 0x921cd5843ab2b39900cc55a3bc58, 0x24d3c3582891acd3c31d8092444c8, 0x1cd3c35828922cd3c3185892444d0, 0x24d43b582891acd43b1d809244548, 0x1cd43b5828922cd43b18589244550, 0x2c3cd58a1932b3cc05190a5bbdc0, 0x10a1b55ac384ab0193a4c5d0bbe18, 0x4351a4d90a83acb58513c218c4688, 0x43521cd90a83acb585143a18c4690, 0x3b51a4d90a842cb05d13c218c4708, 0x3b521cd90a842cb05d143a18c4710, 0x2843b559218cab04c3d9920d3bf80]),
  (0xc806401e41660321a1a15213811e005c,
   [0x110, 0x101, 0x164, 0x168, 0x149, 0x152, 0x193, 0x197, 0x12a, 0x241, 0x173, 0xa, 0x1a4, 0x146, 0xa9, 0x242, 0x198, 0x54, 0x1a9, 0x32, 0x1a8, 0x10, 0x21, 0x194, 0x125, 0x98, 0x19a, 0x65, 0x43, 0x87],
   [0x50a49c5bab1253a9894304dc380f, 0x54a1b15c3a80add21b94c300b681e, 0x3520c9c583a9253a958cb041b905c, 0x2b1250c05cb99b928d5c04b23f064, 0xd044ba59932a53c3082995cc38a3, 0x3b1a48c05d29193add0c48323f0c8, 0x241b128dd483a1950435cba8c8150, 0x54c3b2da19082dd4c3b21908369a1, 0x35404ba58992a53cb582909c391e0, 0x150c81ac3db2154218a835cbc420b, 0x4d2131c5ab80a55a939cb400b721a, 0xd042b95b21ca50431b90adcc4283, 0x3c9a3142d85098d2dba44b0147a88, 0x31b82c15d20ca1834db9528c47289, 0x3b1a48c052d909badd1448324728a, 0x255ac34838994d2b9b4588124428b, 0x4d42b3a59188255cb3c2918837381, 0x48a193db42d2051298c3b4dc4407, 0x54a1b145ba80a5d29b94c300b7416, 0xc843a9db215205439b128dcc4423, 0x2d1231c3d8489d0aa3dc348147c24, 0x31283c1dca0d201b3dc92d0c47425, 0x32909a3dcc0520192dd33cc0c7426, 0x24dbc3502891cad3c31d809244427, 0x54c3b2a5990825d4c3b2990837521, 0xb842d5b11a4ab04523891dcc5e03, 0x54a1b143ad8095d2a39cc300bc612, 0x54a1b143a8588dd2a39cc30143e50, 0x54c3b2a1958815d4c3b2a1883c701, 0x5d4c3b2a19085d4c3b2a190848f10, 0x54c3b2a190d80dd4c3b2a19043f40, 0x39ad80c54b21421ad948d033c8750])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked11_8 : table11_8.all (inspectRow 11 book12) = true := by
  decide +kernel

private def table11_9 : List Record := [
  (0xd806401e40660321a5215213811e005c,
   [0x243, 0x343, 0x110, 0x101, 0x168, 0x189, 0x193, 0x194, 0x125, 0x157, 0xa9, 0x170, 0x112, 0x173, 0x174, 0x1a9, 0x12a, 0x87, 0x197, 0x43, 0x54, 0x280, 0x198, 0x179, 0x186, 0x123, 0x124],
   [0x54a1b15c3a80add21b94c300b801e, 0x2ba189584d432918d05cc33a3805c, 0x2ba18905cd432118d05cc33ab8864, 0x921cbdd042b2a39300cc559bb0d8, 0x2931c3d04d8a129bb4d8450a471c8, 0x293243d04d89929bb4dc050a471d0, 0x5343c821d8929dbcc502a0933e1e0, 0x510984ac3db215b218a8454bc720b, 0x510a04ac3db195b218ac054bc7213, 0x3121bcdac050a8b1bda4c5013b21a, 0x5d4c3b2a19085d4c3b2a190849289, 0x5d4c3b29a1085d4c3b29a10849291, 0x54c3b2a1d9081dd4c3b2a1083cb81, 0x1cd42b395a081cd42b395a0849388, 0x24d42b3959881cd42b3d920849390, 0x54a1b145ba80a5d29b94c300b8c06, 0x54c3b2da19082dd4c3b2190837d21, 0x2884bc21db151843395aa0d4be603])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked11_9 : table11_9.all (inspectRow 11 book12) = true := by
  decide +kernel

private def table11_10 : List Record := [
  (0xe406c01e41a6036121a13817011e005c,
   [0x110, 0x101, 0x164, 0x105, 0x149, 0x153, 0x197, 0x13a, 0x172, 0x1a8, 0x121, 0x186, 0x10, 0x21, 0x32, 0x65, 0x43, 0x87, 0x76, 0x54, 0xa9, 0x98, 0xa, 0x210],
   [0x100d1a2b5bc49c00922b3dcd47007, 0x100d4a3c5ab19c3a289305cd4400f, 0x4d21b15c3a80ad5a1b94c300bd01e, 0x2884bc1359a518433a5892d4c7023, 0x50a9b5a43c8135921bcac050c9027, 0x182b930a5d4c1908434a5bad47029, 0x1ac35a154883ba1c84535a90c902b, 0x182bc354d8a11aa3c348d8154402d, 0x2b1a50c584b923928d5c4831bc02e, 0x325cbc12818d48433da51289c702f, 0x3a918a584d432918d85344ba3d05c, 0x43b121dcd082a9a5d483b410bd06c, 0x3891ab045cd218925b3844d2c7086, 0x20bcc5d3299032c3ca1d90d049087, 0xb9329845cd21892543834dac4096, 0x2884d41a59339bc300da2954c40a3, 0x133c48258d1aa13c4d028d9b3c0a5, 0x3891a34d58429a28db03c4d1440a6, 0x435a4d380a91cb3dad14009a470a7, 0x21b2c3d5c809229bb4c5d0093c0d4, 0x21b2c3dd48092a1bb4c5d0093d0e4, 0x1ab138a5d4c1908344a53adc4129, 0x42313ac85d09992dbcb5040a47150, 0x2432b9485d09992d3cc5830a44158, 0x3c31a14d58829a2d5c83c310bc168, 0x54c3b2da19082dd4c3b219083d1a1, 0x42311ad0dc839a9584b53c20c41d0, 0x192b8458d4a329934048dd23bd1e0, 0x10a1d2b5bc49b00922c3d4dc4207, 0x4d21b145ba80a55a9b94c300bc216, 0x4b21d0c05ba91bda950cc03247250, 0x34a0d1c05ba91bd2958cb04244254, 0x3c4d20b591a8244d5a8b91b03c283, 0x493a840d5a1b1a5b48410d2bc7284, 0x493ab421d8d018db4bc2a51044285, 0x2544b90b29d80d44ba1d932849286, 0x545b21c8903acdad0c03b1a147287, 0x3a4d4032d9189c4bdaa5090347290, 0x23c84532d9189b4bd2a5890444292, 0x24c5598b29383c548a1db12849294, 0x51da840cba134da3184150abc7296, 0x14bc028d5a1b1a5448310dabc42c4, 0x1dc54a0b3928543c9a0b5928492d0, 0x29dd4033c920cc1ba2d8d103472d4, 0x2dd1a3144b80d49a135bc280c9350, 0x32c054d9a093abb485d1a0943d381, 0x3a4d0811db2c1c48590d22bb44390, 0x2b44d01a58939bc4855a28933c3c0, 0x285891bb244d48092a59b3c5473d0, 0x1a54c035ab90a4c3929d58833c40b, 0x3120cd5bc029ab39a58c85413d41a, 0xa843c9359a518343a5092dcc4423, 0x52990a04dc3b1da108534c3ac7428, 0x32d44dba091834bc2dd2091849429, 0x52993243d8489d8aa3d34c014442a, 0x4a5b43d028994adbb41d08124742b, 0x132548bc58299c3a2d0c85b13c458, 0x2d1a0904dc3b1d21085c4b3ac4468, 0x41d084abdb121cb5a12850c3c7508, 0x41d0a4b15ab81cb58a93d24044509, 0x1c5480abdb121cc5212858b3c4518, 0x54c3b2a5990825d4c3b299083c521, 0x33cc51aa09580bcc55aa311849528, 0x4bd90a051c2b4a59500b1c3ac7529, 0x5343c820d9929dbcc50290a347540, 0x344bd92a09d038cd45aa131849548, 0x15cbc32a518851cbc32a158849550, 0x10d82b9b4254c881b2392dd447558, 0x35404ba0d9929d3cb58290a444560, 0x395884ac531a49b259280d43c7568, 0x1a54c05b2b90acc3921d58833d603, 0x118d04dabc322c3118a055cbbd612, 0x4b2190badc0518592d24c3b0c4650, 0x2b848d591a342b4050d91a3cbd701, 0x40509a2db13ca48589ab39453c710, 0x5343a8195a0c9d84c5392a0b44740, 0x85a995234c3ca9081c23b5d47750])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked11_10 : table11_10.all (inspectRow 11 book12) = true := by
  decide +kernel

private def table11_11 : List Record := [
  (0x8902505c41610321a1a15203800e0650,
   [0x110, 0x101, 0x162, 0x120, 0x189, 0x191, 0x118, 0x12a, 0x76, 0x156, 0x123, 0x32, 0x197, 0x125, 0x43, 0x21, 0x221, 0x173, 0xa9, 0x54, 0x130, 0x121, 0x113, 0xa, 0x114, 0x164, 0x10, 0x65, 0x87, 0x98, 0x124, 0x134, 0x194, 0x1a4],
   [0x39a840dd4b212a1bd948d0344800f, 0x54a1b15bac00add1239cc300c381e, 0x54dbb2a190844dd043b2a190c381f, 0x152c0825c9b3a51c00ca95bb42025, 0xd2349dc3a812d3a1c14b058c305c, 0x1cbc0825d132a1d44882d93b42089, 0x34bc52a5891823d44db28918420e0, 0xcc39825b152a0d4c182b95b42103, 0x54c3b2da19082dd4c3b21908419a1, 0x1524b1dabc00ad411ba4b580c321a, 0x10a4d35c2839abc20b1c85d143a58, 0x1c3ab5d10a4aa04c338d195c82c8, 0x10dc52a4b1b84ba409b295d043ad8, 0x4d42b3a59188255cb3c2918842380, 0x1ca5315bac00ac51239cdb00c3416, 0x18a54b5c38292c3a1b0cd85143c54, 0x142bb5c98a52824bb409d15c8464, 0x18dc4ba531284a3c318ad95043c74, 0x54c3b2a5990825d4c3b2990842520, 0x11a4b55ba840ab40a39cd58143e12, 0x11a48d5843ab2b41900cd5ba43650, 0xac3cdb192528343a489955c8702, 0x11dbb2a4d0c049a0c3b2d59043f12])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked11_11 : table11_11.all (inspectRow 11 book12) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem layer12 : ListsAll 12 book12 :=
  extend_all layer11 (by decide) (table11_0 ++ (table11_1 ++ (table11_2 ++ (table11_3 ++ (table11_4 ++ (table11_5 ++ (table11_6 ++ (table11_7 ++ (table11_8 ++ (table11_9 ++ (table11_10 ++ (table11_11)))))))))))) (by decide +kernel)
    (append_checked checked11_0 (append_checked checked11_1 (append_checked checked11_2 (append_checked checked11_3 (append_checked checked11_4 (append_checked checked11_5 (append_checked checked11_6 (append_checked checked11_7 (append_checked checked11_8 (append_checked checked11_9 (append_checked checked11_10 (checked11_11))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem book12_short : book12.length < 148 := by
  decide +kernel

end SmallMTF
open SmallMTF

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1.H3 :=
  pigeon book12 layer12 book12_short
