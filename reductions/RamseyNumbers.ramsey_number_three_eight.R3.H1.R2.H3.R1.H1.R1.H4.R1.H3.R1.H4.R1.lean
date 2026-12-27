import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H3_R1
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases

-- Credit: @lfzax
/- If at least five pairs meet the missing singleton label, at most
one triple contains this label. Hence there are no repeated supports.
A permutation puts the pairs into one of three positions. Add a full
support to encode the independent-set bound in the Hall inequality.
For the remaining two counts, disjoint triples avoiding the missing
label must be adjacent, as the two rows have no possible common neighbour. -/
open Finset SimpleGraph
open scoped Classical
namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1

def H1 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)) (m : Fin 7) (x : Fin 7 → Fin 20),
    F.CliqueFree 3 → Fᶜ.CliqueFree 7 →
    (∀ i, 1 ≤ (A i).card ∧ (A i).card ≤ 3) →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ y, (univ.filter (fun i => y ∈ A i)).card = 6) →
    (∀ S : Finset (Fin 20), Fᶜ.IsClique S → S.card ≤ (S.biUnion A).card) →
    (∀ i, F.degree i + (A i).card = 7) →
    (∀ L : Finset (Fin 7), L.card = 4 → 4 ≤ (univ.filter (fun i => A i ⊆ L)).card) →
    (∀ i, A i ≠ {m}) → (∀ a, a ≠ m → A (x a) = {a}) →
    (∀ p : Finset (Fin 7), p.card = 2 → (univ.filter (fun i => A i = p)).card ≤ 1) →
    (∀ a, a ≠ m → (univ.filter (fun i => (A i).card = 2 ∧ a ∈ A i)).card ≤ 4) →
    (∀ a b : Fin 7, a ≠ b → a ≠ m → b ≠ m → (∃ i, A i = {a,b}) → F.Adj (x a) (x b)) →
    (∀ a b c : Fin 7, a ≠ b → a ≠ c → a ≠ m → b ≠ c → b ≠ m → c ≠ m →
      (∃ i, A i = {a,m}) → (∃ i, A i = {a,b}) → (∃ i, A i = {a,c}) →
      (∃ i, A i = {b,m}) → (∃ i, A i = {c,m}) → False) →
    (∀ z i j, (A z).card = 3 → (A i).card = 2 → (A j).card = 2 →
      A i ⊆ A z → A j ⊆ A z → ∀ a, a ≠ m → a ∈ A i → a ∈ A j → A i = A j) →
    let copies := fun t => (univ.filter (fun i => A i = t)).card
    (∀ t : Finset (Fin 7), t.card = 3 → 2 ≤ copies t →
      m ∈ t ∧ copies t = 2 ∧ (∀ i, (A i).card = 2 → ¬ A i ⊆ t) ∧
      (∀ a ∈ t, ∀ b ∈ t, a ≠ m → b ≠ m → a ≠ b → F.Adj (x a) (x b))) →
    (∀ t : Finset (Fin 7), t.card = 3 → copies t = 2 → ∀ a ∈ t, a ≠ m →
      (univ.filter fun i => a ∈ A i ∧ (A i).card = 2).card ≤ 2) →
    (univ.filter (fun i => (A i).card = 1)).card = 6 →
    (univ.filter (fun i => (A i).card = 2)).card = 6 →
    let q := (univ.filter (fun i => (A i).card = 2 ∧ m ∈ A i)).card
    q + (univ.filter (fun i => (A i).card = 3 ∧ m ∈ A i)).card = 6 →
    (univ.filter (fun i => (A i).card = 3 ∧ m ∉ A i)).card = 2 + q →
    (q = 3 ∨ q = 4) →
    (∀ i j, (A i).card = 3 → (A j).card = 3 → m ∉ A i → m ∉ A j →
      Disjoint (A i) (A j) → F.Adj i j) → False

def H2 : Prop :=
  ∀ T : Finset (Finset (Fin 7)),
    let P : Finset (Finset (Fin 7)) := {{0,1},{0,6},{1,6},{2,6},{3,6},{4,6}}
    T.card = 8 → (∀ t ∈ T, t.card = 3) →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card =
      if a = 6 then 6 else 5) →
    (∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ ((((univ : Finset (Fin 7)).erase 6).image
        fun a => ({a} : Finset (Fin 7))) ∪ P ∪ T), ∃ i, L i = r)) → False

def H3 : Prop :=
  ∀ T : Finset (Finset (Fin 7)),
    let P : Finset (Finset (Fin 7)) := {{0,1},{0,6},{2,6},{3,6},{4,6},{5,6}}
    T.card = 8 → (∀ t ∈ T, t.card = 3) →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card =
      if a = 6 then 6 else 5) →
    (∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ ((((univ : Finset (Fin 7)).erase 6).image
        fun a => ({a} : Finset (Fin 7))) ∪ P ∪ T), ∃ i, L i = r)) → False

def H4 : Prop :=
  ∀ T : Finset (Finset (Fin 7)),
    let P : Finset (Finset (Fin 7)) := {{0,6},{1,6},{2,6},{3,6},{4,6},{5,6}}
    T.card = 8 → (∀ t ∈ T, t.card = 3) →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card =
      if a = 6 then 6 else 5) →
    (∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ ((((univ : Finset (Fin 7)).erase 6).image
        fun a => ({a} : Finset (Fin 7))) ∪ P ∪ T), ∃ i, L i = r)) → False

namespace LocalLift

/-- Add an isolated vertex carrying all seven labels. An independent
set containing that vertex has at most six other vertices. -/
theorem lift (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7))
    (tri : F.CliqueFree 3) (noSeven : Fᶜ.CliqueFree 7)
    (apart : ∀ i j, F.Adj i j → Disjoint (A i) (A j))
    (hall : ∀ I : Finset (Fin 20), Fᶜ.IsClique I → I.card ≤ (I.biUnion A).card) :
    ∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)),
      G.CliqueFree 3 ∧ (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      L 0 = univ ∧ (∀ i : Fin 20, L i.succ = A i) := by
  let G : SimpleGraph (Fin 21) :=
    { Adj := Fin.cases (fun _ => False) (fun i => Fin.cases False (F.Adj i))
      symm := ⟨by
        intro i j h
        cases i using Fin.cases with
        | zero => exact False.elim h
        | succ i =>
          cases j using Fin.cases with
          | zero => exact h
          | succ j => exact (show F.Adj i j from h).symm⟩
      loopless := ⟨by
        intro i
        cases i using Fin.cases with
        | zero => exact fun h => h
        | succ i => exact F.loopless.irrefl i⟩ }
  let L : Fin 21 → Finset (Fin 7) := Fin.cases univ A
  refine ⟨G,L,?_,?_,?_,rfl,fun _ => rfl⟩
  · intro C hc
    obtain ⟨x,y,z,xy,xz,yz,_⟩ := is3Clique_iff.mp hc
    cases x using Fin.cases with
    | zero => exact xy
    | succ x =>
      cases y using Fin.cases with
      | zero => exact xy
      | succ y =>
        cases z using Fin.cases with
        | zero => exact xz
        | succ z => exact tri {x,y,z} (is3Clique_triple_iff.mpr ⟨xy,xz,yz⟩)
  · intro i j e
    cases i using Fin.cases with
    | zero => exact False.elim e
    | succ i =>
      cases j using Fin.cases with
      | zero => exact False.elim e
      | succ j => exact apart i j e
  intro I free
  let J := univ.filter (fun j : Fin 20 => j.succ ∈ I)
  have memJ (j : Fin 20) : j ∈ J ↔ j.succ ∈ I := by simp [J]
  have independent : Fᶜ.IsClique J := by
    intro x hx y hy ne
    exact ⟨ne,(free ((memJ x).mp hx) ((memJ y).mp hy) (fun e => ne (Fin.succ_inj.mp e))).2⟩
  let s : Fin 20 ↪ Fin 21 := ⟨Fin.succ,fun _ _ eq => Fin.succ_inj.mp eq⟩
  have memMap (j : Fin 20) : j.succ ∈ J.map s ↔ j.succ ∈ I := by
    change s j ∈ J.map s ↔ _
    rw [mem_map']
    exact memJ j
  have missing : (0 : Fin 21) ∉ J.map s := by
    intro h
    obtain ⟨j,_,eq⟩ := mem_map.mp h
    exact Fin.succ_ne_zero j eq
  by_cases hzero : (0 : Fin 21) ∈ I
  · have eq : I = insert 0 (J.map s) := by
      ext i
      refine Fin.cases (by simp [hzero]) (fun j => ?_) i
      simpa only [mem_insert,Fin.succ_ne_zero,false_or] using (memMap j).symm
    have big : (univ : Finset (Fin 7)) ⊆ I.biUnion L := by
      intro y _
      exact mem_biUnion.mpr ⟨0,hzero,show y ∈ (univ : Finset (Fin 7)) from mem_univ y⟩
    have le := (hall J independent).trans (card_le_univ _)
    rw [Fintype.card_fin] at le
    have ne : J.card ≠ 7 := fun h => noSeven J ⟨independent,h⟩
    apply le_trans _ (card_le_card big)
    rw [eq,card_insert_of_notMem missing,card_map,card_univ,Fintype.card_fin]
    omega
  · have eq : I = J.map s := by
      ext i
      exact Fin.cases (iff_of_false hzero missing) (fun j => (memMap j).symm) i
    have sub : J.biUnion A ⊆ I.biUnion L := by
      intro y hy
      obtain ⟨j,hj,hy⟩ := mem_biUnion.mp hy
      exact mem_biUnion.mpr ⟨j.succ,(memJ j).mp hj,hy⟩
    have count : I.card = J.card := by rw [eq,card_map]
    exact count.trans_le ((hall J independent).trans (card_le_card sub))

end LocalLift

namespace HighLift

/-- At least five pairs contain m, so at most one triple can contain m.
Hall excludes repeated singletons, and every repeated triple would use m. -/
theorem injective {F : SimpleGraph (Fin 20)} {A : Fin 20 → Finset (Fin 7)}
    {m : Fin 7} {q : ℕ}
    (sz : ∀ i, 1 ≤ (A i).card ∧ (A i).card ≤ 3)
    (apart : ∀ i j, F.Adj i j → Disjoint (A i) (A j))
    (hall : ∀ S : Finset (Fin 20), Fᶜ.IsClique S → S.card ≤ (S.biUnion A).card)
    (once : ∀ p : Finset (Fin 7), p.card = 2 → (univ.filter (fun i => A i = p)).card ≤ 1)
    (repeated : ∀ t : Finset (Fin 7), t.card = 3 →
      2 ≤ (univ.filter (fun i => A i = t)).card → m ∈ t)
    (balance : q + (univ.filter (fun i => (A i).card = 3 ∧ m ∈ A i)).card = 6)
    (high : 5 ≤ q) : Function.Injective A := by
  intro i j eq
  by_contra ne
  let C := univ.filter fun k => A k = A i
  have many : 2 ≤ C.card := by
    have sub : ({i,j} : Finset (Fin 20)) ⊆ C := insert_subset
      (mem_filter.mpr ⟨mem_univ _,rfl⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,eq.symm⟩))
    exact (card_pair ne).symm.le.trans (card_le_card sub)
  have same {k} (hk : k ∈ C) : A k = A i := (mem_filter.mp hk).2
  obtain ⟨a,ha⟩ := card_pos.mp (sz i).1
  have free : Fᶜ.IsClique C := by
    intro u hu v hv diff
    exact ⟨diff,fun e => disjoint_left.mp (apart _ _ e)
      (by rwa [same hu] : a ∈ A u) (by rwa [same hv])⟩
  have sub : C.biUnion A ⊆ A i := by
    intro b hb
    obtain ⟨k,hk,bk⟩ := mem_biUnion.mp hb
    rwa [same hk] at bk
  have two := many.trans ((hall C free).trans (card_le_card sub))
  have notPair : (A i).card ≠ 2 := fun h => (Nat.not_succ_le_self 1) (many.trans (once _ h))
  have three : (A i).card = 3 := by have := (sz i).2; omega
  have hit := repeated (A i) three many
  have incl : C ⊆ univ.filter (fun k => (A k).card = 3 ∧ m ∈ A k) := by
    intro k hk
    exact mem_filter.mpr ⟨mem_univ _,by rw [same hk]; exact ⟨three,hit⟩⟩
  have twice := many.trans (card_le_card incl)
  omega

/-- The extension works even before proving injectivity. If the original
rows are distinct and have size at most three, the full row is new. -/
theorem lift (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7))
    (tri : F.CliqueFree 3) (noSeven : Fᶜ.CliqueFree 7)
    (apart : ∀ i j, F.Adj i j → Disjoint (A i) (A j))
    (hall : ∀ S : Finset (Fin 20), Fᶜ.IsClique S → S.card ≤ (S.biUnion A).card) :
    ∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ (univ.image A), ∃ i, L i = r) := by
  obtain ⟨G,L,free,dis,bound,zero,row⟩ := LocalLift.lift F A tri noSeven apart hall
  refine ⟨G,L,free,dis,bound,?_⟩
  intro r hr
  rcases mem_insert.mp hr with rfl|h
  · exact ⟨0,zero⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact ⟨i.succ,row i⟩

end HighLift

namespace HighLabels

/-- Fix the centre and put the extra edge on labels zero and one. -/
private theorem place (m a b : Fin 7) (ma : m ≠ a) (mb : m ≠ b) (ab : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin 7), σ m = 6 ∧ σ a = 0 ∧ σ b = 1 := by
  have inj : Function.Injective (![m,a,b] : Fin 3 → Fin 7) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ma,mb,ab,ma.symm,mb.symm,ab.symm]
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair ![m,a,b] ![6,0,1] inj
    (by intro i j; fin_cases i <;> fin_cases j <;> decide)
  exact ⟨σ,hσ 0,hσ 1,hσ 2⟩

/-- If the omitted spoke touches the extra edge, its endpoint goes to
one. Otherwise move its endpoint to five while fixing the extra edge. -/
private theorem place_omitted (m d : Fin 7) (md : m ≠ d) (e : Finset (Fin 7))
    (two : e.card = 2) (out : m ∉ e) :
    ∃ σ : Equiv.Perm (Fin 7), σ m = 6 ∧ e.map σ.toEmbedding = {0,1} ∧
      (σ d = 5 ∨ σ d = 1) := by
  obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp two
  have ma : m ≠ a := fun h => out (by simp [h])
  have mb : m ≠ b := fun h => out (by simp [h])
  by_cases da : d = a
  · obtain ⟨σ,hm,hb,ha⟩ := place m b a mb ma ab.symm
    refine ⟨σ,hm,?_,.inr (da ▸ ha)⟩
    rw [map_insert,map_singleton,Equiv.coe_toEmbedding,ha,hb]
    decide
  obtain ⟨σ,hm,ha,hb⟩ := place m a b ma mb ab
  by_cases db : d = b
  · exact ⟨σ,hm,by simp [ha,hb],.inr (db ▸ hb)⟩
  let τ := Equiv.swap (σ d) (5 : Fin 7)
  have fix (i : Fin 7) (ne : i ≠ d) (other : σ i ≠ 5) : τ (σ i) = σ i :=
    Equiv.swap_apply_of_ne_of_ne (σ.injective.ne ne) other
  have fm := (fix m md (by rw [hm]; decide)).trans hm
  have fa := (fix a (Ne.symm da) (by rw [ha]; decide)).trans ha
  have fb := (fix b (Ne.symm db) (by rw [hb]; decide)).trans hb
  refine ⟨σ.trans τ,fm,?_,.inl (Equiv.swap_apply_left _ _)⟩
  simp only [map_insert,map_singleton,Equiv.coe_toEmbedding,Equiv.trans_apply,fa,fb]

/-- With six distinct edges and at least five spokes, the only possible
change to the full star is replacing one spoke by one ordinary edge. -/
theorem normalize (P : Finset (Finset (Fin 7))) (m : Fin 7)
    (pairs : ∀ p ∈ P, p.card = 2) (six : P.card = 6)
    (high : 5 ≤ (P.filter (fun p => m ∈ p)).card) :
    ∃ σ : Equiv.Perm (Fin 7), σ m = 6 ∧
      (P.image (fun p => p.map σ.toEmbedding) = {{0,1},{0,6},{1,6},{2,6},{3,6},{4,6}} ∨
       P.image (fun p => p.map σ.toEmbedding) = {{0,1},{0,6},{2,6},{3,6},{4,6},{5,6}} ∨
       P.image (fun p => p.map σ.toEmbedding) = {{0,6},{1,6},{2,6},{3,6},{4,6},{5,6}}) := by
  let S := fun k : Fin 7 => univ.filter (fun e : Finset (Fin 7) => e.card = 2 ∧ k ∈ e)
  have count : ∀ k, (S k).card = 6 := by unfold S; decide +kernel
  have full : S 6 = {{0,6},{1,6},{2,6},{3,6},{4,6},{5,6}} := by unfold S; decide +kernel
  have move (σ : Equiv.Perm (Fin 7)) (hm : σ m = 6) :
      (S m).image (fun p => p.map σ.toEmbedding) = S 6 := by
    apply eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
      obtain ⟨sz,hit⟩ := (mem_filter.mp hp).2
      exact mem_filter.mpr ⟨mem_univ _,(card_map _).trans sz,mem_map.mpr ⟨m,hit,hm⟩⟩
    rw [card_image_of_injective _ (Finset.map_injective σ.toEmbedding),count,count]
  have common : 5 ≤ (P ∩ S m).card := by
    apply high.trans
    refine card_le_card fun e he => ?_
    obtain ⟨hp,hm⟩ := mem_filter.mp he
    exact mem_inter.mpr ⟨hp,mem_filter.mpr ⟨mem_univ _,pairs _ hp,hm⟩⟩
  by_cases many : 6 ≤ (P ∩ S m).card
  · have ep : P ∩ S m = P := eq_of_subset_of_card_le inter_subset_left (six.le.trans many)
    have es : P ∩ S m = S m := eq_of_subset_of_card_le inter_subset_right ((count m).le.trans many)
    refine ⟨Equiv.swap m 6,Equiv.swap_apply_left _ _,.inr (.inr ?_)⟩
    rw [ep.symm.trans es,move _ (Equiv.swap_apply_left _ _),full]
  have five : (P ∩ S m).card = 5 := by omega
  obtain ⟨e,he⟩ := card_eq_one.mp (show (P \ S m).card = 1 by
    rw [card_sdiff,inter_comm,five,six])
  obtain ⟨v,hv⟩ := card_eq_one.mp (show (S m \ P).card = 1 by
    rw [card_sdiff,five,count])
  have eo := mem_sdiff.mp (show e ∈ P \ S m by rw [he]; exact mem_singleton_self _)
  have vo := mem_sdiff.mp (show v ∈ S m \ P by rw [hv]; exact mem_singleton_self _)
  have two := pairs e eo.1
  have out : m ∉ e := fun h => eo.2 (mem_filter.mpr ⟨mem_univ _,two,h⟩)
  obtain ⟨sz,hit⟩ := (mem_filter.mp vo.1).2
  obtain ⟨d,hd⟩ := card_eq_one.mp (show (v.erase m).card = 1 by
    rw [card_erase_of_mem hit,sz])
  have md : m ≠ d := (mem_erase.mp (show d ∈ v.erase m by rw [hd]; exact mem_singleton_self _)).1.symm
  have eq : v = {d,m} := by
    calc
      _ = insert m (v.erase m) := (insert_erase hit).symm
      _ = _ := by rw [hd,pair_comm]
  have changeP : P = insert e ((S m).erase v) := by
    ext p
    constructor
    · intro hp
      by_cases h : p ∈ S m
      · exact mem_insert.mpr (.inr (mem_erase.mpr ⟨fun eq => vo.2 (eq ▸ hp),h⟩))
      have h' : p ∈ P \ S m := mem_sdiff.mpr ⟨hp,h⟩
      rw [he,mem_singleton] at h'
      exact mem_insert.mpr (.inl h')
    intro hp
    rcases mem_insert.mp hp with rfl|hp
    · exact eo.1
    obtain ⟨ne,hs⟩ := mem_erase.mp hp
    by_contra miss
    have h : p ∈ S m \ P := mem_sdiff.mpr ⟨hs,miss⟩
    rw [hv,mem_singleton] at h
    exact ne h
  obtain ⟨σ,hm,edge,whereD⟩ := place_omitted m d md e two out
  refine ⟨σ,hm,?_⟩
  rw [changeP,image_insert,image_erase (Finset.map_injective σ.toEmbedding),move σ hm,
    full,edge,eq,map_insert,map_singleton,Equiv.coe_toEmbedding,hm]
  rcases whereD with h|h <;> rw [h] <;> decide

end HighLabels

namespace HighColumns

/-- Input for HighLabels.normalize, before relabelling. -/
theorem pair_data (A : Fin 20 → Finset (Fin 7)) (m : Fin 7) (inj : Function.Injective A)
    (pairs : (univ.filter (fun i => (A i).card = 2)).card = 6)
    (high : 5 ≤ (univ.filter (fun i => (A i).card = 2 ∧ m ∈ A i)).card) :
    let P := (univ.filter fun i => (A i).card = 2).image A
    (∀ p ∈ P, p.card = 2) ∧ P.card = 6 ∧ 5 ≤ (P.filter (fun p => m ∈ p)).card := by
  intro P
  refine ⟨?_,(card_image_of_injective _ inj).trans pairs,?_⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp hi).2
  · unfold P
    rw [filter_image,card_image_of_injective _ inj,filter_filter]
    exact high

private theorem split_counts (A : Fin 20 → Finset (Fin 7))
    (sz : ∀ i, 1 ≤ (A i).card ∧ (A i).card ≤ 3) (U : Finset (Fin 20)) :
    (U.filter fun i => (A i).card = 1).card +
      (U.filter fun i => (A i).card = 2).card +
      (U.filter fun i => (A i).card = 3).card = U.card := by
  have first := card_filter_add_card_filter_not (s := U) (fun i => (A i).card = 1)
  have rest := card_filter_add_card_filter_not (s := U.filter fun i => (A i).card ≠ 1)
    (fun i => (A i).card = 2)
  have two : (U.filter fun i => (A i).card ≠ 1 ∧ (A i).card = 2) =
      U.filter fun i => (A i).card = 2 := by
    apply filter_congr
    intro i _
    omega
  have three : (U.filter fun i => (A i).card ≠ 1 ∧ (A i).card ≠ 2) =
      U.filter fun i => (A i).card = 3 := by
    apply filter_congr
    intro i _
    have := sz i
    omega
  rw [filter_filter,filter_filter,two,three] at rest
  rw [Nat.add_assoc,rest]
  exact first

/-- The missing column keeps six occurrences. Each other column has
one singleton, leaving five occurrences among the pairs and triples.
Transport the Hall witness by the very same permutation. -/
theorem transport (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7))
    (m : Fin 7) (x : Fin 7 → Fin 20)
    (tri : F.CliqueFree 3) (noSeven : Fᶜ.CliqueFree 7)
    (sz : ∀ i, 1 ≤ (A i).card ∧ (A i).card ≤ 3)
    (apart : ∀ i j, F.Adj i j → Disjoint (A i) (A j))
    (cols : ∀ y, (univ.filter (fun i => y ∈ A i)).card = 6)
    (hall : ∀ S : Finset (Fin 20), Fᶜ.IsClique S → S.card ≤ (S.biUnion A).card)
    (miss : ∀ i, A i ≠ {m}) (single : ∀ a, a ≠ m → A (x a) = {a})
    (ones : (univ.filter (fun i => (A i).card = 1)).card = 6)
    (pairs : (univ.filter (fun i => (A i).card = 2)).card = 6)
    (inj : Function.Injective A) (σ : Equiv.Perm (Fin 7)) (hm : σ m = 6) :
    let P := (univ.filter fun i => (A i).card = 2).image A
    let T := (univ.filter fun i => (A i).card = 3).image A
    let P' := P.image fun p => p.map σ.toEmbedding
    let T' := T.image fun t => t.map σ.toEmbedding
    P'.card = 6 ∧ T'.card = 8 ∧ (∀ p ∈ P', p.card = 2) ∧ (∀ t ∈ T', t.card = 3) ∧
    (∀ a, (P'.filter (fun p => a ∈ p)).card + (T'.filter (fun t => a ∈ t)).card =
      if a = 6 then 6 else 5) ∧
    (∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ ((((univ : Finset (Fin 7)).erase 6).image
        fun a => ({a} : Finset (Fin 7))) ∪ P' ∪ T'), ∃ i, L i = r)) := by
  intro P T P' T'
  have triples : (univ.filter (fun i => (A i).card = 3)).card = 8 := by
    have total := split_counts A sz univ
    rw [ones,pairs,card_univ,Fintype.card_fin] at total
    omega
  let B := fun k : ℕ => ((univ.filter fun i => (A i).card = k).image A).image
    (fun t => t.map σ.toEmbedding)
  have count (k) : (B k).card = (univ.filter (fun i => (A i).card = k)).card := by
    unfold B
    rw [card_image_of_injective _ (Finset.map_injective σ.toEmbedding),
      card_image_of_injective _ inj]
  have size (k) (t) (ht : t ∈ B k) : t.card = k := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact (card_map _).trans (mem_filter.mp hi).2
  have ordinary {a} (ne : a ≠ 6) : σ.symm a ≠ m := by
    intro eq
    exact ne ((σ.apply_symm_apply a).symm.trans ((congrArg σ eq).trans hm))
  refine ⟨(count 2).trans pairs,(count 3).trans triples,size 2,size 3,?_,?_⟩
  · intro a
    let U := univ.filter fun i => σ.symm a ∈ A i
    have col (k) : ((B k).filter fun t => a ∈ t).card =
        (U.filter fun i => (A i).card = k).card := by
      unfold U B
      rw [filter_image,card_image_of_injective _ (Finset.map_injective σ.toEmbedding),
        filter_image,card_image_of_injective _ inj,filter_filter,filter_filter]
      simp only [mem_map_equiv,and_comm]
    change ((B 2).filter fun p => a ∈ p).card + ((B 3).filter fun t => a ∈ t).card = _
    rw [col,col]
    let S := U.filter fun i => (A i).card = 1
    have one {i} (hi : i ∈ S) : A i = {σ.symm a} := by
      obtain ⟨hU,h1⟩ := mem_filter.mp hi
      exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mp hU).2)
        (by rw [h1,card_singleton])).symm
    have total : S.card + (U.filter fun i => (A i).card = 2).card +
        (U.filter fun i => (A i).card = 3).card = 6 := (split_counts A sz U).trans (cols _)
    by_cases eq : a = 6
    · have empty : S = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi =>
        miss i (by rw [one hi,eq,← hm,Equiv.symm_apply_apply])
      have zero : S.card = 0 := card_eq_zero.mpr empty
      rw [if_pos eq]
      omega
    have oneRow : S.card = 1 := by
      refine card_eq_one.mpr ⟨x (σ.symm a),?_⟩
      ext i
      rw [mem_singleton]
      refine ⟨fun hi => inj ((one hi).trans (single _ (ordinary eq)).symm),?_⟩
      rintro rfl
      simp [S,U,single _ (ordinary eq)]
    rw [if_neg eq]
    omega
  obtain ⟨G,M,gtri,dis,ih,cover⟩ := HighLift.lift F A tri noSeven apart hall
  let L : Fin 21 → Finset (Fin 7) := fun i => (M i).map σ.toEmbedding
  refine ⟨G,L,gtri,fun i j e => (disjoint_map _).mpr (dis i j e),?_,?_⟩
  · intro I hi
    have sub : (I.biUnion M).map σ.toEmbedding ⊆ I.biUnion L := by
      intro a ha
      obtain ⟨b,hb,eq⟩ := mem_map.mp ha
      obtain ⟨i,hi,bi⟩ := mem_biUnion.mp hb
      exact mem_biUnion.mpr ⟨i,hi,mem_map.mpr ⟨b,bi,eq⟩⟩
    have cap := card_le_card sub
    rw [card_map] at cap
    exact (ih I hi).trans cap
  intro r hr
  have row (i : Fin 20) : ∃ j, L j = (A i).map σ.toEmbedding := by
    obtain ⟨j,hj⟩ := cover (A i) (mem_insert.mpr (.inr (mem_image.mpr ⟨i,mem_univ _,rfl⟩)))
    exact ⟨j,by dsimp only [L]; rw [hj]⟩
  have mapped (k) (h : r ∈ B k) : ∃ j, L j = r := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact row i
  rcases mem_insert.mp hr with rfl|h
  · obtain ⟨j,hj⟩ := cover univ (mem_insert_self _ _)
    refine ⟨j,?_⟩
    dsimp only [L]
    rw [hj]
    exact eq_of_subset_of_card_le (subset_univ _) (le_of_eq (by rw [card_map]))
  rcases mem_union.mp h with h|ht
  · rcases mem_union.mp h with h|hp
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      simpa [single _ (ordinary (mem_erase.mp ha).1)] using row (x (σ.symm a))
    exact mapped 2 hp
  exact mapped 3 ht

end HighColumns

namespace Complement

/-- Two triples covering the six ordinary labels must be adjacent.
Otherwise adjoining j to the neighbourhood of i violates Hall. -/
theorem forced (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)) (m : Fin 7)
    (tri : F.CliqueFree 3)
    (apart : ∀ i j, F.Adj i j → Disjoint (A i) (A j))
    (hall : ∀ I : Finset (Fin 20), Fᶜ.IsClique I → I.card ≤ (I.biUnion A).card)
    (missing : ∀ k, A k ≠ {m})
    (i j : Fin 20) (degree : F.degree i + (A i).card = 7)
    (hi : (A i).card = 3) (hj : (A j).card = 3)
    (mi : m ∉ A i) (mj : m ∉ A j) (dis : Disjoint (A i) (A j)) : F.Adj i j := by
  have all : insert m (A i ∪ A j) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    have out : m ∉ A i ∪ A j := by simp [mi,mj]
    rw [card_univ,Fintype.card_fin,card_insert_of_notMem out,card_union_of_disjoint dis,hi,hj]
  have noCommon {k} (ik : F.Adj i k) (jk : F.Adj j k) : False := by
    have sub : A k ⊆ {m} := by
      intro a ha
      have h : a ∈ insert m (A i ∪ A j) := by rw [all]; exact mem_univ _
      rcases mem_insert.mp h with e | h
      · exact mem_singleton.mpr e
      rcases mem_union.mp h with u | v
      · exact (disjoint_left.mp (apart _ _ ik) u ha).elim
      · exact (disjoint_left.mp (apart _ _ jk) v ha).elim
    have one := hall {k} (by
      intro u hu v hv uv
      exact (uv ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm)).elim)
    rw [card_singleton,singleton_biUnion] at one
    exact missing k (eq_of_subset_of_card_le sub (by rw [card_singleton]; exact one))
  by_contra miss
  let I := insert j (F.neighborFinset i)
  have free : Fᶜ.IsClique I := by
    intro u hu v hv uv
    refine ⟨uv,fun e => ?_⟩
    rcases mem_insert.mp hu with uj | un <;> rcases mem_insert.mp hv with vj | vn
    · exact uv (uj.trans vj.symm)
    · exact noCommon ((F.mem_neighborFinset _ _).mp vn) (uj ▸ e)
    · exact noCommon ((F.mem_neighborFinset _ _).mp un) (vj ▸ e.symm)
    · exact tri {i,u,v} (is3Clique_triple_iff.mpr
        ⟨(F.mem_neighborFinset _ _).mp un,(F.mem_neighborFinset _ _).mp vn,e⟩)
  have sub : I.biUnion A ⊆ (A i)ᶜ := by
    intro a ha
    obtain ⟨k,hk,ak⟩ := mem_biUnion.mp ha
    apply mem_compl.mpr
    intro ai
    rcases mem_insert.mp hk with rfl | hk
    · exact disjoint_left.mp dis ai ak
    · exact disjoint_left.mp (apart _ _ ((F.mem_neighborFinset _ _).mp hk)) ai ak
  have bound := (hall I free).trans (card_le_card sub)
  have fresh : j ∉ F.neighborFinset i := mt (F.mem_neighborFinset _ _).mp miss
  unfold I at bound
  rw [card_insert_of_notMem fresh,card_neighborFinset_eq_degree,card_compl,Fintype.card_fin] at bound
  omega

end Complement

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H3_R1.H4 := by
  intro lo h2 h3 h4 F A m x tri noSeven sz apart cols hall deg cover miss single once bound
    edges missingStar unique copies repeated _matching twice s p q w d large
  by_cases high : 5 ≤ q
  · have inj := HighLift.injective sz apart hall once (fun t ht h => (repeated t ht h).1) w high
    let P := (univ.filter (fun i => (A i).card = 2)).image A
    obtain ⟨sizeP,cardP,highP⟩ := HighColumns.pair_data A m inj p high
    obtain ⟨σ,hm,shape⟩ := HighLabels.normalize P m sizeP cardP highP
    obtain ⟨_,eight,_,sizes,balance,witness⟩ :=
      HighColumns.transport F A m x tri noSeven sz apart cols hall miss single s p inj σ hm
    rcases shape with e|e|e
    · unfold P at e
      rw [e] at balance witness
      exact h2 _ eight sizes balance witness
    · unfold P at e
      rw [e] at balance witness
      exact h3 _ eight sizes balance witness
    · unfold P at e
      rw [e] at balance witness
      exact h4 _ eight sizes balance witness
  · apply lo F A m x tri noSeven sz apart cols hall deg cover miss single once bound
      edges missingStar unique repeated twice s p w d (by change q = 3 ∨ q = 4; omega)
    exact fun i j => Complement.forced F A m tri apart hall miss i j (deg i)

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1
