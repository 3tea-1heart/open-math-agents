import OMAReductions.R_Erdos151_erdos_151_R1_H1_R2_H1_R1

-- Reduction Erdos151.erdos_151.R1.H1.R2.H1.R1.H1.R1 of step Erdos151.erdos_151.R1.H1.R2.H1.R1.H1
-- Credit: @ThatServerGuy

/-!
Choose a four-clique-free representative of minimum triangle count.
Across small cuts the exterior can avoid one of four independent sets.
Simultaneous replacements give a matching into the exterior of a missed
clique for every auxiliary triangle-free graph. The last step remains open.
-/
namespace OMA.R_Erdos151_erdos_151_R1_H1_R2_H1_R1_H1_R1
open SimpleGraph Finset
open scoped Classical

def H1 : Prop := ∀ (n : ℕ) (F : SimpleGraph (Fin n)), F.CliqueFree 4 →
  n - Erdos151.H n < F.cliqueTransversalNumber →
  ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧
    n - Erdos151.H n < G.cliqueTransversalNumber ∧
    (∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w) ∧
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) ∧
    (∀ J : SimpleGraph (Fin n), J.CliqueFree 4 →
      (J.cliqueFinset 3).card < (G.cliqueFinset 3).card →
      J.cliqueTransversalNumber < G.cliqueTransversalNumber)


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


def H3 : Prop := ∀ (n : ℕ) (G F : SimpleGraph (Fin n)),
  n - Erdos151.H n < G.cliqueTransversalNumber → F.CliqueFree 3 →
  let P := fun x => univ.filter fun w => G.Adj w x ∧
    (∀ u v, G.Adj w u → G.Adj w v → ¬ G.Adj u v) ∧ (∀ v, G.Adj w v ↔ F.Adj w v)
  ∃ t Y : Finset (Fin n), G.IsBigMaximalClique t ∧ F.IsIndepSet ↑t ∧
    Disjoint t Y ∧ Y.card + t.card = Erdos151.H n ∧ F.IsIndepSet ↑Y ∧
    (∀ y ∈ Y, ¬ ∃ x ∈ t, F.Adj y x) ∧ ∀ x ∈ t,
      (∃ f : ↥(P x) → Fin n, Function.Injective f ∧ ∀ w, f w ∈ Y ∧ G.Adj w.val (f w)) ∧
      (P x).card + t.card ≤ Erdos151.H n


def H4 : Prop := ∀ (m : ℕ) (G : SimpleGraph (Fin (m+1))),
  let n := m+1
  Erdos151.H m < Erdos151.H n → G.CliqueFree 4 →
  (∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w) →
  (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
  (∀ C : Finset (Fin n), C.card ≤ 8 →
    (∃ v ∈ C, ∃ x y, G.Adj v x ∧ G.Adj v y ∧ G.Adj x y) →
    let out := fun S : Finset (Fin n) => S ⊆ Cᶜ ∧ ∀ t ⊆ S, G.IsClique (t : Set (Fin n)) →
      2 ≤ t.card → ∃ z ∉ C, ∀ x ∈ t, G.Adj z x
    (∀ S, out S → S.card + 2 + G.cliqueTransversalNumber ≤ n) →
    ∀ I : Fin 4 → Finset (Fin n), (∀ i, G.IsIndepSet (I i : Set (Fin n))) →
      (¬ ∃ x ∉ C, ∀ i, x ∈ I i) →
      ∃ S, out S ∧ S.card + 2 + G.cliqueTransversalNumber = n ∧ ∃ i, Disjoint S (I i)) →
  (∀ F : SimpleGraph (Fin n), F.CliqueFree 3 →
    let P := fun x => univ.filter fun w => G.Adj w x ∧
    (∀ u v, G.Adj w u → G.Adj w v → ¬ G.Adj u v) ∧ (∀ v, G.Adj w v ↔ F.Adj w v)
  ∃ t Y : Finset (Fin n), G.IsBigMaximalClique t ∧ F.IsIndepSet ↑t ∧
    Disjoint t Y ∧ Y.card + t.card = Erdos151.H n ∧ F.IsIndepSet ↑Y ∧
    (∀ y ∈ Y, ¬ ∃ x ∈ t, F.Adj y x) ∧ ∀ x ∈ t,
      (∃ f : ↥(P x) → Fin n, Function.Injective f ∧ ∀ w, f w ∈ Y ∧ G.Adj w.val (f w)) ∧
      (P x).card + t.card ≤ Erdos151.H n) →
  G.cliqueTransversalNumber ≤ n - Erdos151.H n


theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos151_erdos_151_R1_H1_R2_H1_R1.H1 := by
  intro select guards matchings last m F jump four _ _ _ _
  by_contra! fault
  obtain ⟨G,free,bad,diam,degree,minimal⟩ := select (m+1) F four fault
  exact bad.not_ge (last m G jump free diam degree (guards _ G free minimal)
    (fun T tf => matchings _ G T bad tf))

end OMA.R_Erdos151_erdos_151_R1_H1_R2_H1_R1_H1_R1
