import OMAReductions.R_opg_hoand_reed_conjecture_R3_H1_R1_H1_R1

-- Credit: @Falcury

/-!
Welhan proved the degree-three case of Hoàng–Reed in general
(Discrete Math., https://www.sciencedirect.com/science/article/pii/S0012365X10000701).
We prove a stronger conclusion in this small-order, girth-at-least-four setting
by a direct argument. At every center the three out-neighbors and the three
in-neighbors match to the same three middle vertices, giving a spanning
collection of four-cycles disjoint off that center.
-/
namespace CenteredSquares
open Finset
open scoped Classical
variable {V : Type} {E : V → V → Prop} {d : ℕ}

structure ShortFree (E : V → V → Prop) : Prop where
  loop : ∀ a, ¬ E a a
  reverse : ∀ a b, E a b → ¬ E b a
  tri : ∀ a b c, E a b → E b c → ¬ E c a

def Local (E : V → V → Prop) (d : ℕ) : Prop :=
  ∀ v (S : Finset V), (∀ a ∈ S, E v a) → S.Nonempty → S.card ≤ d →
    ∃ a ∈ S, ∀ b ∈ S, ¬ E a b

def rev (E : V → V → Prop) (a b : V) := E b a

lemma ShortFree.rev_free (h : ShortFree E) : ShortFree (rev E) :=
  ⟨h.loop,fun a b => h.reverse b a,fun a b c ba cb => h.tri c b a cb ba⟩

lemma ShortFree.local_three (h : ShortFree E) : Local E 3 := by
  intro _ S _ ne small
  by_contra! nxt
  obtain ⟨a,ha⟩ := ne
  obtain ⟨b,hb,ab⟩ := nxt a ha
  obtain ⟨c,hc,bc⟩ := nxt b hb
  obtain ⟨z,hz,cz⟩ := nxt c hc
  have ab' : a ≠ b := by rintro rfl; exact h.loop _ ab
  have bc' : b ≠ c := by rintro rfl; exact h.loop _ bc
  have cz' : c ≠ z := by rintro rfl; exact h.loop _ cz
  have ac : a ≠ c := by rintro rfl; exact h.reverse _ _ ab bc
  have bz : b ≠ z := by rintro rfl; exact h.reverse _ _ bc cz
  have az : a ≠ z := by rintro rfl; exact h.tri _ _ _ ab bc cz
  have sub : ({a,b,c,z} : Finset V) ⊆ S := insert_subset ha (insert_subset hb
    (insert_subset hc (singleton_subset_iff.mpr hz)))
  have four : ({a,b,c,z} : Finset V).card = 4 := by simp [ab',bc',cz',ac,bz,az]
  exact (by decide : ¬ 4 ≤ 3) (four ▸ (card_le_card sub).trans small)

variable [Fintype V]
noncomputable def N (E : V → V → Prop) (a : V) : Finset V := univ.filter (E a)
@[simp] lemma mem_N {a b : V} : b ∈ N E a ↔ E a b := by simp [N]

/-- At a sink of a subfamily S, at most d - |S| successors lie in O.
This proves Hall's inequalities, including when O is just a chosen d-subset. -/
lemma matching (loc : Local E d) (deg : ∀ v, d ≤ (N E v).card)
    (v : V) (O : Finset V) (sub : O ⊆ N E v) (sz : O.card = d) :
    ∃ f : ↥O → V, Function.Injective f ∧ ∀ a : ↥O, E a (f a) ∧ f a ∉ O := by
  let t (a : ↥O) := N E a \ O
  have hall (A : Finset ↥O) : A.card ≤ (A.biUnion t).card := by
    rcases A.eq_empty_or_nonempty with rfl|ne
    · simp
    let S := A.image (fun a : ↥O => a.val)
    have sc : S.card = A.card := card_image_of_injective A Subtype.val_injective
    have so : S ⊆ O := image_subset_iff.mpr (fun x _ => x.property)
    obtain ⟨a,ha,sink⟩ := loc v S (fun _ hx => mem_N.mp (sub (so hx)))
      (ne.image _) ((card_le_card so).trans_eq sz)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    have ss : N E x ⊆ (O \ S) ∪ A.biUnion t := by
      intro b hb
      by_cases bo : b ∈ O
      · exact mem_union_left _ (mem_sdiff.mpr ⟨bo,fun bs => sink b bs (mem_N.mp hb)⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨x,hx,mem_sdiff.mpr ⟨hb,bo⟩⟩)
    have h := (deg x).trans ((card_le_card ss).trans (card_union_le _ _))
    rw [card_sdiff_of_subset so,sz,sc] at h
    have := card_le_card so
    omega
  obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hall
  exact ⟨f,inj,fun a => by simpa [t] using hf a⟩

lemma mem_rev {a b : V} : b ∈ N (rev E) a ↔ E b a := mem_N

def M' (v : V) (O I : Finset V) [DecidableEq V] := univ \ insert v (O ∪ I)

lemma count (h : ShortFree E) (v : V) {O : Finset V} (sub : O ⊆ N E v) :
    (M' v O (N (rev E) v)).card + (O.card + (N (rev E) v).card + 1) = Fintype.card V := by
  have dis : Disjoint O (N (rev E) v) := disjoint_left.mpr
    (fun a ha hb => h.reverse v a (mem_N.mp (sub ha)) (mem_rev.mp hb))
  have no : v ∉ O ∪ N (rev E) v := by
    intro hv
    rcases mem_union.mp hv with u|u
    · exact h.loop v (mem_N.mp (sub u))
    · exact h.loop v (mem_rev.mp u)
  have he := card_le_univ (insert v (O ∪ N (rev E) v))
  unfold M'
  rw [card_sdiff_of_subset (subset_univ _),card_univ]
  rw [card_insert_of_notMem no,card_union_of_disjoint dis] at he ⊢
  omega

lemma toMiddle (h : ShortFree E) (loc : Local E d) (deg : ∀ a, d ≤ (N E a).card)
    (v : V) (O : Finset V) (sub : O ⊆ N E v) (sz : O.card = d) :
    ∃ f : ↥O → ↥(M' v O (N (rev E) v)), Function.Injective f ∧
      ∀ a : ↥O, E a (f a) := by
  obtain ⟨f,inj,hf⟩ := matching loc deg v O sub sz
  have fm (a : ↥O) : f a ∈ M' v O (N (rev E) v) := by
    have va := mem_N.mp (sub a.property)
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro bad
    rcases mem_insert.mp bad with eq|u
    · exact h.reverse _ _ va (eq ▸ (hf a).1)
    rcases mem_union.mp u with ao|ai
    · exact (hf a).2 ao
    · exact h.tri _ _ _ va (hf a).1 (mem_rev.mp ai)
  exact ⟨fun a => ⟨f a,fm a⟩,fun _ _ e => inj (congrArg Subtype.val e),fun a => (hf a).1⟩

lemma regular (h : ShortFree E) (loc : Local E d) (deg : ∀ a, d ≤ (N E a).card)
    (small : Fintype.card V ≤ 3*d+1) :
    ∀ v, (N E v).card = d ∧ (N (rev E) v).card = d ∧
      (M' v (N E v) (N (rev E) v)).card = d := by
  have cap (v : V) : (N (rev E) v).card ≤ d := by
    obtain ⟨O,sub,sz⟩ := exists_subset_card_eq (deg v)
    obtain ⟨f,inj,_⟩ := toMiddle h loc deg v O sub sz
    have le := Fintype.card_le_of_injective f inj
    rw [Fintype.card_coe,Fintype.card_coe] at le
    have := count h v sub
    omega
  have sum : (∑ v, (N (rev E) v).card) = ∑ v, (N E v).card := by
    simp only [N,card_filter,rev]
    exact sum_comm
  have balance (v : V) : (N E v).card = (N (rev E) v).card := by
    by_contra n
    exact (sum_lt_sum (s := univ) (f := fun a => (N (rev E) a).card)
      (g := fun a => (N E a).card) (fun a _ => (cap a).trans (deg a))
      ⟨v,mem_univ _,lt_of_le_of_ne ((cap v).trans (deg v)) (Ne.symm n)⟩).ne sum
  intro v
  have o := le_antisymm ((balance v).le.trans (cap v)) (deg v)
  have i := (balance v).symm.trans o
  refine ⟨o,i,?_⟩
  obtain ⟨f,inj,_⟩ := toMiddle h loc deg v (N E v) Subset.rfl o
  have le := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_coe] at le
  have := count h v (O := N E v) Subset.rfl
  omega

lemma paths (h : ShortFree E) (loc : Local E d) (loc' : Local (rev E) d)
    (deg : ∀ a, d ≤ (N E a).card) (small : Fintype.card V ≤ 3*d+1) (v : V) :
    ∃ a b c : Fin d → V, Function.Injective a ∧ Function.Injective b ∧
      Function.Injective c ∧ ∀ j, E v (a j) ∧ E (a j) (b j) ∧ E (b j) (c j) ∧ E (c j) v := by
  have reg := regular h loc deg small
  obtain ⟨o,i,m⟩ := reg v
  obtain ⟨f,injf,hf⟩ := toMiddle h loc deg v _ Subset.rfl o
  have other : ∃ g : ↥(N (rev E) v) → ↥(M' v (N E v) (N (rev E) v)),
      Function.Injective g ∧ ∀ w : ↥(N (rev E) v), E (g w) w := by
    have p := toMiddle h.rev_free loc' (fun a => (reg a).2.1.ge) v _ Subset.rfl i
    change ∃ g : ↥(N (rev E) v) → ↥(M' v (N (rev E) v) (N E v)),
      Function.Injective g ∧ ∀ w : ↥(N (rev E) v), E (g w) w at p
    have symm : M' v (N (rev E) v) (N E v) = M' v (N E v) (N (rev E) v) := by
      unfold M'
      rw [union_comm]
    rwa [symm] at p
  obtain ⟨g,injg,hg⟩ := other
  let F := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨injf, by rw [Fintype.card_coe,Fintype.card_coe,o,m]⟩)
  let G := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨injg, by rw [Fintype.card_coe,Fintype.card_coe,i,m]⟩)
  let B := (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans m)).symm
  refine ⟨fun j => F.symm (B j),fun j => B j,fun j => G.symm (B j),
    Subtype.val_injective.comp (F.symm.injective.comp B.injective),
    Subtype.val_injective.comp B.injective,
    Subtype.val_injective.comp (G.symm.injective.comp B.injective),?_⟩
  intro j
  refine ⟨mem_N.mp (F.symm (B j)).property,?_,?_,mem_rev.mp (G.symm (B j)).property⟩
  · have e : E (F.symm (B j)) (F (F.symm (B j))) := hf _
    rwa [F.apply_symm_apply] at e
  · have e : E (G (G.symm (B j))) (G.symm (B j)) := hg _
    rwa [G.apply_symm_apply] at e

def square (v a b c : V) : Fin 4 → V
  | 0 => v
  | 1 => a
  | 2 => b
  | 3 => c

omit [Fintype V] in
lemma separate (h : ShortFree E) (v : V) (a b c : Fin d → V)
    (ia : Function.Injective a) (ib : Function.Injective b) (ic : Function.Injective c)
    (path : ∀ j, E v (a j) ∧ E (a j) (b j) ∧ E (b j) (c j) ∧ E (c j) v)
    (i j : Fin d) (k l : Fin 4) :
    square v (a i) (b i) (c i) k = square v (a j) (b j) (c j) l →
      k = l ∧ (k = 0 ∨ i = j) := by
  have va (r) : v ≠ a r := fun e => h.loop v (e.symm ▸ (path r).1)
  have vb (r) : v ≠ b r := fun e =>
    h.reverse v (a r) (path r).1 (e.symm ▸ (path r).2.1)
  have vc (r) : v ≠ c r := fun e => h.loop v (e.symm ▸ (path r).2.2.2)
  have ab (r s) : a r ≠ b s := fun e =>
    h.tri _ _ _ (path s).2.2.1 (path s).2.2.2 (e ▸ (path r).1)
  have ac (r s) : a r ≠ c s := fun e =>
    h.reverse _ _ (path r).1 (e.symm ▸ (path s).2.2.2)
  have bc (r s) : b r ≠ c s := fun e =>
    h.tri _ _ _ (path r).1 (path r).2.1 (e.symm ▸ (path s).2.2.2)
  fin_cases k <;> fin_cases l <;>
    simp [square,va,vb,vc,ab,ac,bc,Ne.symm (va i),Ne.symm (vb i),Ne.symm (vc i),
      Ne.symm (ab j i),Ne.symm (bc j i),Ne.symm (ac j i),ia.eq_iff,ib.eq_iff,ic.eq_iff]

open OMA.S_opg_hoand_reed_conjecture

/-- At every prescribed center we obtain d four-cycles meeting only there.
For d = 3 the two local sink conditions follow from ShortFree alone. -/
theorem centered (G : Digraph V) (h : ShortFree G.Adj)
    (loc : Local G.Adj d) (loc' : Local (rev G.Adj) d)
    (deg : ∀ a, d ≤ (N G.Adj a).card) (small : Fintype.card V ≤ 3*d+1) (v : V) :
    Fintype.card V = 3*d+1 ∧ ∃ C : Fin d → Fin 4 → V,
      (∀ i, IsDirectedCycle G (C i) ∧ C i 0 = v) ∧
      ∀ i j, i ≠ j → ∀ w ∈ Set.range (C i) ∩ Set.range (C j), w = v := by
  obtain ⟨o,i,m⟩ := regular h loc deg small v
  have num := count h v (O := N G.Adj v) Subset.rfl
  obtain ⟨a,b,c,ia,ib,ic,p⟩ := paths h loc loc' deg small v
  have sep := separate h v a b c ia ib ic p
  refine ⟨by omega,fun j => square v (a j) (b j) (c j),?_,?_⟩
  · intro j
    refine ⟨⟨by decide,fun k l e => (sep j j k l e).1,?_⟩,rfl⟩
    intro k
    fin_cases k
    · exact (p j).1
    · exact (p j).2.1
    · exact (p j).2.2.1
    · exact (p j).2.2.2
  · rintro j k n w ⟨⟨r,rfl⟩,⟨s,e⟩⟩
    have r0 := (sep j k r s e.symm).2.resolve_right n
    subst r
    rfl

end CenteredSquares

open CenteredSquares OMA.S_opg_hoand_reed_conjecture

theorem OMA.solution : OMA.R_opg_hoand_reed_conjecture_R3_H1_R1_H1_R1.H2 := by
  intro V _ _ G _ small loop degree _ _ tri rev'
  have h : ShortFree G.Adj := ⟨loop,rev',fun a b c ab bc ca => tri ⟨a,b,c,ab,bc,ca⟩⟩
  have deg : ∀ a, 3 ≤ (N G.Adj a).card := by
    intro a
    refine (degree a).trans (Finset.card_le_card ?_)
    intro b hb
    exact mem_N.mpr (Finset.mem_filter.mp hb).2
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨_,C,hc,meet⟩ := centered G h h.local_three h.rev_free.local_three deg small v
  refine ⟨fun _ => 4,C,fun j => (hc j).1,?_⟩
  intro j
  apply Set.ncard_le_one_iff (Set.toFinite _) |>.mpr
  have only (w : V) (hw : w ∈ Set.range (C j) ∩ ⋃ (i : Fin 3) (_ : i < j), Set.range (C i)) :
      w = v := by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hw.2
    obtain ⟨lt,wi⟩ := Set.mem_iUnion.mp hi
    exact meet i j lt.ne w ⟨wi,hw.1⟩
  exact fun a b ha hb => (only a ha).trans (only b hb).symm

