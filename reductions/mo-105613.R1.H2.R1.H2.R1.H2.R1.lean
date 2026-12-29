import OMAReductions.R_mo_105613_R1_H2_R1_H2_R1
/-!
We strengthen the saturated degree-block case to all orders n ≥ 9, with
no connectivity or missing-shortcut assumptions. The remaining hypothesis
requires a genuine nonuniform pair of total-degree blocks in the original
large connected nontransitive problem.
-/
namespace OMA.R_mo_105613_R1_H2_R1_H2_R1_H2_R1
open OMA.S_mo_105613

/-- Underlying edge relation is constant on each off-diagonal pair
of full total-degree classes. -/
def H1 : Prop :=
  ∀ (n : ℕ), 9 ≤ n → ∀ A B : Fin n → Fin n → Prop,
    WellFounded A → WellFounded B →
    (let d : Fin n → ℕ := fun v =>
      Nat.card {u : Fin n // A u v} + Nat.card {u : Fin n // A v u}
    ∀ x y u v : Fin n, x ≠ y → u ≠ v → d x = d u → d y = d v →
      ((A x y ∨ A y x) ↔ (A u v ∨ A v u))) →
    HaveSameDeck A B → Isomorphic A B

/-- Remaining original problem with an edge and a nonedge having
the same two endpoint total degrees. -/
def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → 5 ≤ n → ∀ (A B : Fin n → Fin n → Prop),
    WellFounded A → WellFounded B →
    (∃ x y z, A x y ∧ A y z ∧ ¬ A x z) → (∃ x y z, B x y ∧ B y z ∧ ¬ B x z) →
    (∀ v, ∃ w, A v w ∨ A w v) → (∀ v, ∃ w, B v w ∨ B w v) →
    (¬ ∃ S : Set (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, ¬ A u w ∧ ¬ A w u) →
    (¬ ∃ S : Set (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, ¬ B u w ∧ ¬ B w u) →
    (let d : Fin n → ℕ := fun v =>
      Nat.card {u : Fin n // A u v} + Nat.card {u : Fin n // A v u}
    ∃ x y u v : Fin n, x ≠ y ∧ u ≠ v ∧ d x = d u ∧ d y = d v ∧
      (A x y ∨ A y x) ∧ ¬ (A u v ∨ A v u)) →
    HaveSameDeck A B → Isomorphic A B

theorem main : H1 → H2 → OMA.R_mo_105613_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn h5 A B wa wb sa sb ia ib ca cb deck
  let d : Fin n → ℕ := fun v =>
    Nat.card {u : Fin n // A u v} + Nat.card {u : Fin n // A v u}
  by_cases sat : ∀ x y u v : Fin n, x ≠ y → u ≠ v → d x = d u → d y = d v →
      ((A x y ∨ A y x) ↔ (A u v ∨ A v u))
  · exact h1 n (by omega) A B wa wb sat deck
  · have mixed : ∃ x y u v : Fin n, x ≠ y ∧ u ≠ v ∧ d x = d u ∧ d y = d v ∧
        (A x y ∨ A y x) ∧ ¬ (A u v ∨ A v u) := by
      by_contra no
      apply sat
      intro x y u v ne1 ne2 dx dy
      constructor
      · intro p
        by_contra q
        exact no ⟨x,y,u,v,ne1,ne2,dx,dy,p,q⟩
      · intro q
        by_contra p
        exact no ⟨u,v,x,y,ne2,ne1,dx.symm,dy.symm,q,p⟩
    exact h2 n hn h5 A B wa wb sa sb ia ib ca cb mixed deck

end OMA.R_mo_105613_R1_H2_R1_H2_R1_H2_R1

