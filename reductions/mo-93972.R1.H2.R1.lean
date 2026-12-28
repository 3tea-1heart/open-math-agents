import OMAReductions.R_mo_93972_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_93972_R1_H2_R1
open Finset

private abbrev Cell (ℓ : ℕ) := Fin ℓ × Fin 8

private def Balanced {ℓ : ℕ} (A : Finset (Cell ℓ)) : Prop :=
  ∀ b, (A.filter (fun p => p.1 = b)).card = 4

private def Safe {ℓ : ℕ} (T A : Finset (Cell ℓ)) : Prop :=
  (T ∩ A).card ≤ 3 ∨ (T \ A).card ≤ 3

private def Solvable {ℓ : ℕ} {ι : Type} (S : ι → Finset (Cell ℓ)) : Prop :=
  ∃ A, Balanced A ∧ ∀ j, Safe (S j) A

private def Transversal {ℓ : ℕ} {ι : Type} (S : ι → Finset (Cell ℓ)) : Prop :=
  ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, x.1 = y.1 → x = y

private def Exchange {ℓ : ℕ} (A : Finset (Cell ℓ)) (p q : Cell ℓ) : Finset (Cell ℓ) :=
  A.map (Equiv.swap p q).toEmbedding

private def Toggle {ℓ : ℕ} (A : Finset (Cell ℓ)) (p : Cell ℓ) : Finset (Cell ℓ) :=
  if p ∈ A then A.erase p else insert p A

private def Repair {ℓ : ℕ} {ι : Type} (S : ι → Finset (Cell ℓ))
    (i : ι) (p : Cell ℓ) (A : Finset (Cell ℓ)) : Prop :=
  Balanced A ∧ Safe ((S i).erase p) A ∧ ∀ j, j ≠ i → Safe (S j) A

private def Pivotal {ℓ : ℕ} {ι : Type} (S : ι → Finset (Cell ℓ))
    (i : ι) (p : Cell ℓ) (A : Finset (Cell ℓ)) : Prop :=
  Repair S i p A ∧
  ((p ∈ A ∧ (S i ∩ A).card = 4) ∨ (p ∉ A ∧ (S i \ A).card = 4)) ∧
  ((∃ j, j ≠ i ∧ p ∈ S j ∧ ¬ Safe (S j) (Toggle A p)) ∨
   ∀ q, q.1 = p.1 → (q ∈ A ↔ p ∉ A) →
     ∃ j, j ≠ i ∧ q ∈ S j ∧ ¬ Safe (S j) (Exchange A p q))

/-- Locate the obstruction to repairing a coloring by a single exchange. -/
def H1 : Prop :=
  ∀ (ℓ : ℕ) (ι : Type) (S : ι → Finset (Cell ℓ)), Transversal S →
    ∀ (i : ι) (p : Cell ℓ) (A : Finset (Cell ℓ)), p ∈ S i →
      Repair S i p A → ¬ Solvable S → Pivotal S i p A

/-- Every trimmable incidence comes with a balanced split that satisfies all
other rows. The deficient color has exactly four cells in the repaired row.
At an unshared pivot the four possible exchanges each identify a distinct
blocking row. In particular its block contains at least five occupied cells.
The remaining task can start from any of these certified splits and blockers.
A row of size nine can be left fixed when it is the only such row. -/
def H2 : Prop := ∀ (ℓ : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (S : ι → Finset (Cell ℓ)),
  (∀ i, (S i).card ≤ 9) →
  (∀ i, S i = ∅ ∨ 8 ≤ (S i).card) →
  (∃ i, (S i).card = 9) →
  Transversal S →
  (∀ x, (univ.filter (fun i => x ∈ S i)).card ≤ 2) →
  (∃ K : Finset ι, K.card < (univ.filter (fun x =>
    2 ≤ (K.filter (fun i => x ∈ S i)).card)).card) →
  (∀ i j, i ≠ j → (S i).Nonempty → ¬ S i ⊆ S j) →
  (∀ i, (∃ j, j ≠ i ∧ (S j).card = 9) →
    ∀ p ∈ S i, ∃ A, Pivotal S i p A) →
  Solvable S

private theorem safe_small {ℓ : ℕ} {T A : Finset (Cell ℓ)}
    (h : T.card ≤ 7) : Safe T A := by
  have e := card_sdiff_add_card_inter T A
  unfold Safe
  omega

private theorem safe_subset {ℓ : ℕ} {T U A : Finset (Cell ℓ)}
    (h : T ⊆ U) (ok : Safe U A) : Safe T A := by
  rcases ok with ok | ok
  · refine Or.inl ((card_le_card ?_).trans ok)
    intro p hp
    exact mem_inter.mpr ⟨h (mem_inter.mp hp).1, (mem_inter.mp hp).2⟩
  · refine Or.inr ((card_le_card ?_).trans ok)
    intro p hp
    exact mem_sdiff.mpr ⟨h (mem_sdiff.mp hp).1, (mem_sdiff.mp hp).2⟩

theorem main : H1 → H2 → OMA.R_mo_93972_R1.H2 := by
  classical
  intro exchange critical ℓ ι _ _ S size nine tr deg core _
  have solve (n : ℕ) (T : ι → Finset (Cell ℓ)) (measure : ∑ i, (T i).card = n)
      (sizeT : ∀ i, (T i).card ≤ 9) (large : ∀ i, T i = ∅ ∨ 8 ≤ (T i).card)
      (nineT : ∃ i, (T i).card = 9) (trT : Transversal T)
      (degT : ∀ p, (univ.filter (fun i => p ∈ T i)).card ≤ 2) : Solvable T := by
    induction n using Nat.strong_induction_on generalizing T with
    | h n ih =>
      by_contra bad
      have dense : ∃ K : Finset ι, K.card < (univ.filter (fun p =>
          2 ≤ (K.filter (fun i => p ∈ T i)).card)).card := by
        by_contra! sparse
        exact bad (OMA.R_mo_93972_R1.pseudoforest_rows T sizeT trT degT sparse)
      have witness (i : ι) (canTrim : ∃ j, j ≠ i ∧ (T j).card = 9)
          (p : Cell ℓ) (hp : p ∈ T i) : ∃ A, Pivotal T i p A := by
        let U (j : ι) : Finset (Cell ℓ) :=
          if j = i then (if 8 ≤ ((T i).erase p).card then (T i).erase p else ∅) else T j
        have sub (j) : U j ⊆ T j := by
          by_cases h : j = i
          · subst j
            simp only [U, if_pos rfl]
            split
            · exact erase_subset _ _
            · exact empty_subset _
          · simp [U, h]
        have lt : (∑ j, (U j).card) < n := by
          rw [← measure]
          apply sum_lt_sum
          · exact fun j _ => card_le_card (sub j)
          · refine ⟨i, mem_univ _, ?_⟩
            have step := card_erase_of_mem hp
            simp only [U, if_pos rfl]
            have pos : 0 < (T i).card := card_pos.mpr ⟨p, hp⟩
            split
            · omega
            · simpa only [card_empty] using pos
        have largeU (j) : U j = ∅ ∨ 8 ≤ (U j).card := by
          by_cases h : j = i
          · subst j
            simp only [U, if_pos rfl]
            split <;> simp_all
          · simpa [U, h] using large j
        obtain ⟨j, hj, h9⟩ := canTrim
        obtain ⟨A, bal, safe⟩ := ih _ lt U rfl
          (fun k => (card_le_card (sub k)).trans (sizeT k)) largeU
          ⟨j, by simpa [U, hj] using h9⟩
          (fun k x hx y hy eq => trT k x (sub k hx) y (sub k hy) eq)
          (fun x => (card_le_card (show (univ.filter (fun k => x ∈ U k)) ⊆
            (univ.filter (fun k => x ∈ T k)) from fun k hk =>
              mem_filter.mpr ⟨mem_univ _, sub k (mem_filter.mp hk).2⟩)).trans (degT x))
        have small : Safe ((T i).erase p) A := by
          by_cases keep : 8 ≤ ((T i).erase p).card
          · simpa [U, keep] using safe i
          · exact safe_small (by omega)
        refine ⟨A, exchange ℓ ι T trT i p A hp ⟨bal, small, ?_⟩ bad⟩
        intro k hk
        simpa [U, hk] using safe k
      have antichain (i j) (ne : i ≠ j) (hn : (T i).Nonempty) (sub : T i ⊆ T j) : False := by
        have canTrim : ∃ k, k ≠ i ∧ (T k).card = 9 := by
          obtain ⟨k, hk⟩ := nineT
          by_cases eq : k = i
          · subst k
            exact ⟨j, ne.symm, by have := card_le_card sub; have := sizeT j; omega⟩
          · exact ⟨k, eq, hk⟩
        obtain ⟨p, hp⟩ := hn
        obtain ⟨A, ⟨balance, _, others⟩, _⟩ := witness i canTrim p hp
        apply bad
        refine ⟨A, balance, fun k => ?_⟩
        by_cases eq : k = i
        · subst k
          exact safe_subset sub (others j ne.symm)
        · exact others k eq
      exact bad (critical ℓ ι T sizeT large nineT trT degT dense antichain witness)
  exact solve _ S rfl size
    (fun i => Or.inr ((core i).trans (card_filter_le _ _))) nine tr deg

end OMA.R_mo_93972_R1_H2_R1
