import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1
import Mathlib

-- Reduction LinearArboricityConjecture.linear_arboricity_conjecture.R1.H2.R2
-- Credit: @TheBeems
-- Adapt the induced-layer restriction in LDArb.restrict_decomp
-- (proof of R1.H2.R1.H1, credit LD, building on Ian Qvist).
-- Fill all deficits in one lift of order 8|V| by selecting the first
-- deficit many perfect matchings of the eight binary labels.

namespace OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1_H2_R2
open LinearArboricityConjecture SimpleGraph

private theorem countLabels (r : ℕ) (hr : r ≤ 6) (i : Fin 8) :
    (Finset.univ.filter (fun j : Fin 8 => i ≠ j ∧ (i.val ^^^ j.val) ≤ r)).card = r := by
  have table : ∀ n : Fin 7, ∀ a : Fin 8,
      (Finset.univ.filter (fun b : Fin 8 => a ≠ b ∧ (a.val ^^^ b.val) ≤ n.val)).card =
        n.val := by decide
  exact table ⟨r, by omega⟩ i

private theorem liftBound (d k : ℕ) (hd : d ≤ 6)
    (reg : ∀ {W : Type} [Fintype W] (H : SimpleGraph W),
      (∀ w, (H.neighborSet w).ncard = d) → HasLinearForestDecomposition H k)
    {V : Type} [Fintype V] (G : SimpleGraph V)
    (bound : ∀ v, (G.neighborSet v).ncard ≤ d) :
    HasLinearForestDecomposition G k := by
  classical
  let r := fun v => d - (G.neighborSet v).ncard
  let H : SimpleGraph (V × Fin 8) :=
    { Adj := fun p q => (p.2 = q.2 ∧ G.Adj p.1 q.1) ∨
        (p.1 = q.1 ∧ p.2 ≠ q.2 ∧ (p.2.val ^^^ q.2.val) ≤ r p.1)
      symm := ⟨fun p q h => by
        rcases h with ⟨e, a⟩ | ⟨e, ne, b⟩
        · exact Or.inl ⟨e.symm, a.symm⟩
        · refine Or.inr ⟨e.symm, ne.symm, ?_⟩
          rw [Nat.xor_comm, ← e]
          exact b⟩
      loopless := ⟨fun p h => by
        rcases h with ⟨_, a⟩ | ⟨_, ne, _⟩
        · exact G.loopless.irrefl _ a
        · exact ne rfl⟩ }
  have regular : ∀ p, (H.neighborSet p).ncard = d := by
    rintro ⟨v, i⟩
    let J := Finset.univ.filter (fun j : Fin 8 => i ≠ j ∧ (i.val ^^^ j.val) ≤ r v)
    let base := fun x : V => (x, i)
    let col := fun j : Fin 8 => (v, j)
    have splitN : H.neighborSet (v, i) =
        base '' G.neighborSet v ∪ col '' (J : Set (Fin 8)) := by
      ext ⟨u, j⟩
      change H.Adj (v, i) (u, j) ↔ _
      constructor
      · rintro (⟨e, a⟩ | ⟨e, ne, b⟩)
        · exact Or.inl ⟨u, a, Prod.ext rfl e⟩
        · exact Or.inr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne, b⟩, Prod.ext e rfl⟩
      · rintro (⟨x, hx, he⟩ | ⟨l, hl, he⟩)
        · change (x, i) = (u, j) at he
          cases he
          exact Or.inl ⟨rfl, hx⟩
        · change (v, l) = (u, j) at he
          cases he
          exact Or.inr ⟨rfl, (Finset.mem_filter.mp hl).2⟩
    have dis : Disjoint (base '' G.neighborSet v) (col '' (J : Set (Fin 8))) := by
      rw [Set.disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ ⟨j, hj, eq⟩
      have vu : v = u := congrArg Prod.fst eq
      subst u
      exact G.loopless.irrefl v hu
    have ib : Function.Injective base := fun _ _ h => congrArg Prod.fst h
    have ic : Function.Injective col := fun _ _ h => congrArg Prod.snd h
    rw [splitN, Set.ncard_union_eq dis (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ ib, Set.ncard_image_of_injective _ ic,
      Set.ncard_coe_finset]
    have hj : J.card = r v := countLabels _ ((Nat.sub_le _ _).trans hd) _
    rw [hj]
    exact Nat.add_sub_of_le (bound v)
  obtain ⟨D, hD, part⟩ := reg H regular
  let f := fun v : V => (v, (0 : Fin 8))
  have inj : Function.Injective f := fun _ _ h => congrArg Prod.fst h
  have layer (u v : V) : H.Adj (f u) (f v) ↔ G.Adj u v := by simp [H, f]
  refine ⟨fun i => (D i).comap f, ?_, ?_⟩
  · intro i
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact SimpleGraph.IsAcyclic.comap
        (⟨f, fun h => h⟩ : (D i).comap f →g D i) inj (hD i).1.1
    · intro v
      have sub : f '' ((D i).comap f).neighborSet v ⊆ (D i).neighborSet (f v) := by
        rintro _ ⟨x, hx, rfl⟩
        exact hx
      rw [← Set.ncard_image_of_injective _ inj]
      exact (Set.ncard_le_ncard sub (Set.toFinite _)).trans ((hD i).1.2 _)
    · intro u v uv
      exact (layer u v).mp ((hD i).2 uv)
  · intro u v
    rw [← layer u v, part (f u) (f v)] <;> rfl

def H1 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    (∀ v, (G.neighborSet v).ncard = 3) → HasLinearForestDecomposition G 2

def H2 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    (∀ v, (G.neighborSet v).ncard = 5) → HasLinearForestDecomposition G 3

def H3 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    (∀ v, (G.neighborSet v).ncard = 6) → HasLinearForestDecomposition G 4

theorem main : H1 → H2 → H3 →
    OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1.H2 := by
  intro cubic five six V _ G _ lo hi
  have deg (v : V) : (G.neighborSet v).ncard ≤ G.maxDegree := by
    rw [Set.ncard_eq_toFinset_card', ← G.neighborFinset_def, G.card_neighborFinset_eq_degree]
    exact G.degree_le_maxDegree v
  have bound (k : ℕ) (h : HasLinearForestDecomposition G k) :
      linearArboricity G ≤ k := Nat.sInf_le h
  by_cases a : G.maxDegree ≤ 3
  · exact (bound 2 (liftBound 3 2 (by decide) @cubic G
      (fun v => (deg v).trans a))).trans (by omega)
  by_cases b : G.maxDegree ≤ 5
  · exact (bound 3 (liftBound 5 3 (by decide) @five G
      (fun v => (deg v).trans b))).trans (by omega)
  exact (bound 4 (liftBound 6 4 le_rfl @six G
    (fun v => (deg v).trans hi))).trans (by omega)

end OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1_H2_R2
