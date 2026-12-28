import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H1_R1_H1_R2_H1_R1
import Mathlib

-- Credit: @yi908478-oss
-- Source: https://sas.uwaterloo.ca/~rwoldfor/papers/pairwise/paper.pdf
/-!
The rank tables describe Walecki's Hamiltonian path decomposition
of the complete graphs on eight and ten vertices. Restrict each
path to the given graph, discarding vertices and edges as needed.
An edge whose endpoints have consecutive ranks is a bridge in any
such subgraph, by separating the two sides of the rank cut.
-/

open SimpleGraph LinearArboricityConjecture

namespace PathRanks

variable {V : Type}

def Next (a b : ℕ) : Prop := a + 1 = b ∨ b + 1 = a

local instance (a b : ℕ) : Decidable (Next a b) := by unfold Next; infer_instance

theorem linear (G : SimpleGraph V) (f : V → ℕ) (inj : Function.Injective f)
    (step : ∀ x y, G.Adj x y → Next (f x) (f y)) : IsLinearForest G := by
  have bridge (x y : V) (e : f x + 1 = f y) : G.IsBridge s(x, y) := by
    apply isBridge_iff.mpr
    rintro ⟨p⟩
    have cut {a b : V} (p : (G.deleteEdges {s(x,y)}).Walk a b) : f a ≤ f x → f b ≤ f x := by
      induction p with
      | nil => exact id
      | @cons a b c h q ih =>
        intro ha
        apply ih
        obtain ⟨hadj,havoid⟩ := deleteEdges_adj.mp h
        have hstep := step _ _ hadj
        unfold Next at hstep
        by_contra! bad
        have ha' : a = x := inj (by omega)
        have hb' : b = y := inj (by omega)
        apply havoid
        rw [ha',hb']
        exact Set.mem_singleton _
    have := cut p (le_refl _)
    omega
  constructor
  · rw [isAcyclic_iff_forall_isBridge]
    rintro ⟨x,y⟩ he
    rcases step x y ((G.mem_edgeSet).mp he) with h|h
    · exact bridge _ _ h
    · change G.IsBridge s(x,y)
      rw [Sym2.eq_swap]
      exact bridge _ _ h
  · intro v
    have h : (G.neighborSet v).ncard ≤ ({f v - 1, f v + 1} : Set ℕ).ncard := by
      apply Set.ncard_le_ncard_of_injOn f _ (inj.injOn)
      intro x hx
      have h := step v x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      unfold Next at h
      omega
    apply h.trans
    exact (Set.ncard_insert_le (f v - 1) ({f v + 1} : Set ℕ)).trans (by simp)

theorem arrange {n k : ℕ} (G : SimpleGraph V) (f : V → Fin n) (finj : Function.Injective f)
    (pos : Fin k → Fin n → ℕ)
    (hinj : ∀ i x y, pos i x = pos i y → x = y)
    (covers : ∀ u v, G.Adj u v → ∃ i, Next (pos i (f u)) (pos i (f v)) ∧
      ∀ j, Next (pos j (f u)) (pos j (f v)) → j = i) :
    HasLinearForestDecomposition G k := by
  let D : Fin k → SimpleGraph V := fun i => {
    Adj u v := G.Adj u v ∧ Next (pos i (f u)) (pos i (f v))
    symm := ⟨fun _ _ h => ⟨h.1.symm,(show _ ∨ _ from h.2).elim (fun e => Or.inr e) (fun e => Or.inl e)⟩⟩
    loopless := ⟨fun x h => h.1.ne rfl⟩ }
  refine ⟨D, fun i => ⟨linear (D i) (fun u => pos i (f u)) ?_ (fun _ _ h => h.2),
    fun _ _ h => h.1⟩, fun u v => ?_⟩
  · exact fun {_ _} h => finj (hinj i _ _ h)
  · constructor
    · intro e
      obtain ⟨i,h,unique⟩ := covers u v e
      exact ⟨i,⟨e,h⟩,fun j hj => unique _ hj.2⟩
    · rintro ⟨i,h,_⟩
      exact h.1

theorem full8 [Fintype V] (G : SimpleGraph V) (le : Fintype.card V ≤ 8) :
    HasLinearForestDecomposition G 4 := by
  let r : Fin 4 → Fin 8 → ℕ := ![
    ![0,2,4,6,7,5,3,1],
    ![1,0,2,4,6,7,5,3],
    ![3,1,0,2,4,6,7,5],
    ![5,3,1,0,2,4,6,7]]
  have he : Fintype.card V ≤ Fintype.card (Fin 8) := by simpa using le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le he
  have hi : ∀ i x y, r i x = r i y → x = y := by decide +kernel
  have cover : ∀ x y, x ≠ y → ∃ i, Next (r i x) (r i y) ∧
      ∀ j, Next (r j x) (r j y) → j = i := by decide +kernel
  exact arrange G e e.injective r hi (fun x y h => cover _ _ (e.injective.ne h.ne))

theorem full10 [Fintype V] (G : SimpleGraph V) (le : Fintype.card V ≤ 10) :
    HasLinearForestDecomposition G 5 := by
  let r : Fin 5 → Fin 10 → ℕ := ![
    ![0,2,4,6,8,9,7,5,3,1],
    ![1,0,2,4,6,8,9,7,5,3],
    ![3,1,0,2,4,6,8,9,7,5],
    ![5,3,1,0,2,4,6,8,9,7],
    ![7,5,3,1,0,2,4,6,8,9]]
  have he : Fintype.card V ≤ Fintype.card (Fin 10) := by simpa using le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le he
  have hi : ∀ i x y, r i x = r i y → x = y := by decide +kernel
  have cover : ∀ x y, x ≠ y → ∃ i, Next (r i x) (r i y) ∧
      ∀ j, Next (r j x) (r j y) → j = i := by decide +kernel
  exact arrange G e e.injective r hi (fun x y h => cover _ _ (e.injective.ne h.ne))

theorem dense [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (small : Fintype.card V ≤ 10) (hk : 2 ≤ k)
    (reg : ∀ v, (G.neighborSet v).ncard = 2 * k)
    (lo : Fintype.card V + 3 < 4 * k) : HasLinearForestDecomposition G (k+1) := by
  obtain ⟨x⟩ := ‹Nonempty V›
  have bound := degree_lt_card_verts (G := G) x
  have eq := reg x
  rw [Set.ncard_eq_toFinset_card'] at eq
  change (G.neighborFinset x).card = 2 * k at eq
  rw [G.card_neighborFinset_eq_degree] at eq
  have : k = 3 ∨ k = 4 := by omega
  rcases this with rfl|rfl
  · exact full8 G (by omega)
  · exact full10 G small
end PathRanks

theorem OMA.solution : OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H1_R1_H1_R2_H1_R1.H1 := by
  intro V fin ne G dec k n hk degree dense
  exact PathRanks.dense G k n hk degree dense
