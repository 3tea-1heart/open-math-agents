import OMAReductions.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1

-- Reduction Erdos151.erdos_151.R3.H2.R1.H2.R1.H2.R1.H1.R1 of step Erdos151.erdos_151.R3.H2.R1.H2.R1.H2.R1.H1
-- Credit: @ThatServerGuy

/-!
Restrict the square incidence problem to an inclusion-minimal tight family.
It remains impossible to sign that family, but any one of its triangles
can be left as the unique monochromatic triangle. Changing any edge of
that triangle then forces another monochromatic triangle.
-/

namespace OMA.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H1_R1
open Finset SimpleGraph
open scoped Classical

def H1 : Prop := ∀ (n : ℕ) (U : Finset (Finset (Fin n))),
  let E := fun t : Finset (Fin n) => t.sym2.filter fun e => ¬ e.IsDiag
  let V := U.biUnion E
  U.Nonempty → V.card = U.card →
  (∀ X ⊆ V, X.card ≤ (U.filter fun t => ∃ e ∈ X, e ∈ E t).card) →
  ∃ T ⊆ U, T.Nonempty ∧ (T.biUnion E).card = T.card ∧
    (∀ A ⊂ T, A.Nonempty → A.card < (A.biUnion E).card) ∧
    (∀ t ∈ U, E t ⊆ T.biUnion E → t ∈ T) ∧
    (∀ a ∈ T, ∀ e ∈ T.biUnion E,
      ∃ f : Finset (Fin n) → Sym2 (Fin n), Set.InjOn f (↑(T.erase a)) ∧
        ∀ t ∈ T.erase a, f t ∈ (E t).erase e)

def H2 : Prop := ∀ (n : ℕ) (U T : Finset (Finset (Fin n))),
  let E := fun t : Finset (Fin n) => t.sym2.filter fun e => ¬ e.IsDiag
  let hit := fun (P : Finset (Sym2 (Fin n))) (t : Finset (Fin n)) => ∃ e ∈ P, e ∈ E t
  let V := U.biUnion E
  let W := T.biUnion E
  T ⊆ U → V.card = U.card → W.card = T.card →
  (∀ X ⊆ V, X.card ≤ (U.filter (hit X)).card) →
  (∀ P ⊆ V, ∀ N ⊆ V, Disjoint P N → N.Nonempty →
    (∀ t ∈ U, hit P t ↔ hit N t) → False) →
  ∀ P ⊆ W, ∀ N ⊆ W, Disjoint P N → N.Nonempty →
    (∀ t ∈ T, hit P t ↔ hit N t) → False

def H3 : Prop := ∀ (n : ℕ) (T : Finset (Finset (Fin n))),
  let E := fun t : Finset (Fin n) => t.sym2.filter fun e => ¬ e.IsDiag
  let hit := fun (P : Finset (Sym2 (Fin n))) (t : Finset (Fin n)) => ∃ e ∈ P, e ∈ E t
  let W := T.biUnion E
  (∀ A ⊂ T, A.Nonempty → A.card < (A.biUnion E).card) →
  (∀ a ∈ T, ∀ e ∈ W,
      ∃ f : Finset (Fin n) → Sym2 (Fin n), Set.InjOn f (↑(T.erase a)) ∧
        ∀ t ∈ T.erase a, f t ∈ (E t).erase e) →
  ∀ a ∈ T, ∀ e ∈ W, ∃ P ⊆ W, e ∈ P ∧
    ∀ t ∈ T.erase a, hit P t ∧ hit (W \ P) t

def H4 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 35 ≤ n → 12 ≤ Erdos151.H n →
  Erdos151.H n = Erdos151.H (n - 1) + 1 →
  (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
  (∀ J : SimpleGraph (Fin n), J.edgeFinset.card < G.edgeFinset.card →
    J.cliqueTransversalNumber < G.cliqueTransversalNumber) →
  let E := fun t : Finset (Fin n) => t.sym2.filter fun e => ¬ e.IsDiag
  let hit := fun (P : Finset (Sym2 (Fin n))) (t : Finset (Fin n)) => ∃ e ∈ P, e ∈ E t
  let U := G.cliqueFinset 3
  let V := U.biUnion E
  V.card = U.card → (∀ t ∈ U, G.IsBigMaximalClique t) →
  (∀ P ⊆ V, ∀ N ⊆ V, Disjoint P N → N.Nonempty →
    (∀ t ∈ U, hit P t ↔ hit N t) → False) →
  (∀ X ⊆ V, X.card ≤ (U.filter (hit X)).card) →
  ∀ T ⊆ U,
    let W := T.biUnion E
    T.Nonempty → W.card = T.card →
    (∀ A ⊂ T, A.Nonempty → A.card < (A.biUnion E).card) →
    (∀ t ∈ U, E t ⊆ W → t ∈ T) →
    (∀ a ∈ T, ∀ e ∈ W, ∃ f : Finset (Fin n) → Sym2 (Fin n),
      Set.InjOn f (↑(T.erase a)) ∧ ∀ t ∈ T.erase a, f t ∈ (E t).erase e) →
    (∀ P ⊆ W, ∀ N ⊆ W, Disjoint P N → N.Nonempty →
      (∀ t ∈ T, hit P t ↔ hit N t) → False) →
    (∀ a ∈ T, ∃ P ⊆ W, E a ⊆ P ∧
      (∀ t ∈ T.erase a, hit P t ∧ hit (W \ P) t) ∧
      ∀ e ∈ E a, ∃ t ∈ T.erase a, E t ∩ P = {e}) →
    G.cliqueTransversalNumber ≤ n - Erdos151.H n

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro extract lift paint last n G hn hh jump deg crit active hits rigid hall eq maximal
  let U := G.cliqueFinset 3
  let E := fun t : Finset (Fin n) => t.sym2.filter fun e => ¬ e.IsDiag
  let V := U.biUnion E
  let hit := fun (P : Finset (Sym2 (Fin n))) (t : Finset (Fin n)) => ∃ e ∈ P, e ∈ E t
  have mem (e) : e ∈ V ↔ active e := by
    simp only [V,U,E,active,mem_biUnion,mem_filter]
  have same (X) (t) : hit X t ↔ hits X t := by
    simp only [hit,hits,E,mem_filter]
  have card : V.card = U.card := by
    rw [show V = univ.filter active from by ext e; simp only [mem,mem_filter,mem_univ,true_and]]
    exact eq
  have col : ∀ X ⊆ V, X.card ≤ (U.filter (hit X)).card := by
    intro X sub
    rw [show U.filter (hit X) = U.filter (hits X) from filter_congr (fun t _ => same X t)]
    exact hall X (fun e h => (mem e).mp (sub h))
  have deny : ∀ P ⊆ V, ∀ N ⊆ V, Disjoint P N → N.Nonempty →
      (∀ t ∈ U, hit P t ↔ hit N t) → False := by
    intro P hp N hn' dis ne bal
    exact rigid P N dis (fun e h => (mem e).mp (hp h)) (fun e h => (mem e).mp (hn' h))
      ne (fun t h => (same P t).symm.trans ((bal t h).trans (same N t)))
  by_cases non : U.Nonempty
  case neg =>
    have tf : G.CliqueFree 3 := fun t h => non ⟨t,mem_cliqueFinset_iff.mpr h⟩
    apply OMA.R_Erdos151_erdos_151_R3.bound_of_hitting G G tf
    intro t ht
    obtain ⟨x,y,hx,hy,ne⟩ := one_lt_card_iff.mp ht.2
    exact ⟨x,hx,y,hy,ht.1.1 hx hy ne⟩
  obtain ⟨T,sub,ne,tight,strict,closed,matching⟩ := extract n U non card col
  let W := T.biUnion E
  have block := lift n U T sub card tight col deny
  refine last n G hn hh jump deg crit card maximal deny col T sub ne tight strict closed matching block ?_
  intro a ha
  have many : 1 < (E a).card := by
    obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp (sub ha))
    refine one_lt_card_iff.mpr ⟨s(x,y),s(x,z),?_,?_,?_⟩
    · simp [E,xy.ne]
    · simp [E,xz.ne]
    simp [yz.ne,xz.ne]
  have within : E a ⊆ W := fun e h => mem_biUnion.mpr ⟨a,ha,h⟩
  obtain ⟨f,g,hf,hg,fg⟩ := one_lt_card_iff.mp many
  obtain ⟨P,pw,fp,rest⟩ := paint n T strict matching a ha f (within hf)
  have mono : E a ⊆ P := by
    intro x hx
    by_contra miss
    apply block P pw (W \ P) sdiff_subset ((disjoint_left.mpr (fun _ h k => (mem_sdiff.mp k).2 h))) ⟨x,mem_sdiff.mpr ⟨within hx,miss⟩⟩
    intro t ht
    by_cases h : t = a
    · subst t
      exact iff_of_true ⟨f,fp,hf⟩ ⟨x,mem_sdiff.mpr ⟨within hx,miss⟩,hx⟩
    exact iff_of_true (rest t (mem_erase.mpr ⟨h,ht⟩)).1 (rest t (mem_erase.mpr ⟨h,ht⟩)).2
  refine ⟨P,pw,mono,rest,?_⟩
  intro e he
  by_contra! missing
  have ew := within he
  apply block (P.erase e) ((erase_subset _ _).trans pw) (W \ P.erase e) sdiff_subset
    (disjoint_left.mpr (fun _ h k => (mem_sdiff.mp k).2 h)) ⟨e,mem_sdiff.mpr ⟨ew,notMem_erase _ _⟩⟩
  intro t ht
  by_cases h : t = a
  · subst t
    have other : hit (P.erase e) a := by
      by_cases eq' : f = e
      · exact ⟨g,mem_erase.mpr ⟨by exact eq' ▸ fg.symm,mono hg⟩,hg⟩
      exact ⟨f,mem_erase.mpr ⟨eq',fp⟩,hf⟩
    exact iff_of_true other ⟨e,mem_sdiff.mpr ⟨ew,notMem_erase _ _⟩,he⟩
  have ht' := mem_erase.mpr ⟨h,ht⟩
  obtain ⟨⟨x,xp,xt⟩,y,yn,yt⟩ := rest t ht'
  refine iff_of_true ?_ ⟨y,mem_sdiff.mpr ⟨(mem_sdiff.mp yn).1,
    fun i => (mem_sdiff.mp yn).2 (mem_of_mem_erase i)⟩,yt⟩
  by_contra no
  have only (z) (zp : z ∈ P) (zt : z ∈ E t) : z = e := by
    by_contra diff
    exact no ⟨z,mem_erase.mpr ⟨diff,zp⟩,zt⟩
  apply missing t ht'
  exact eq_singleton_iff_unique_mem.mpr
    ⟨(only x xp xt) ▸ mem_inter.mpr ⟨xt,xp⟩,fun z hz =>
      only z (mem_inter.mp hz).2 (mem_inter.mp hz).1⟩

end OMA.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H1_R1
