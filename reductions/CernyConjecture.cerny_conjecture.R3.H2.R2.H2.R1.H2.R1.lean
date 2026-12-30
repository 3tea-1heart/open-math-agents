import OMAReductions.R_CernyConjecture_cerny_conjecture_R3_H2_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Eliminate two major classes of synchronizing height systems for all n >= 7:
-- (H1) Systems admitting a synchronizing balanced (Eulerian) weighted sub-alphabet
--      of admissible maps (Kari 2003), proved via rational preimage dimension growth.
-- (H2) Systems admitting an admissible full-cycle permutation (Dubuc 1998,
--      including the extremal Cerny family C_n where g univ = (n - 1)^2),
--      proved via Cayley-Hamilton tail identities on perturbed stochastic matrices.
-- (H3) The residual open step is strictly easier than the parent target: both
--      balanced/Eulerian sub-alphabets and all circular/full-cycle systems
--      (in particular the sharp extremal family C_n) are excluded.

namespace OMA.R_CernyConjecture_cerny_conjecture_R3_H2_R2_H2_R1_H2_R1

open Finset

/-- Kari's quadratic bound for height systems with a synchronizing balanced
weighted sub-alphabet of admissible maps. -/
def H1 : Prop :=
  ∀ (Q : Type) [Fintype Q] [DecidableEq Q], 7 ≤ Fintype.card Q →
  ∀ g : Finset Q → ℕ, (∀ S, g S = 0 ↔ S.card ≤ 1) → Monotone g →
  let n := Fintype.card Q
  let A (f : Q → Q) := ∀ S, g S ≤ g (S.image f) + 1
  ∀ (L : Finset (Q → Q)) (w : (Q → Q) → ℕ),
    (∀ f ∈ L, A f ∧ 0 < w f) →
    (∃ u : List (Q → Q), (∀ f ∈ u, f ∈ L) ∧
      (univ.image (fun x => u.foldl (fun y f => f y) x)).card ≤ 1) →
    (∀ y : Q, ∑ f ∈ L, w f * (univ.filter (fun x => f x = y)).card = ∑ f ∈ L, w f) →
    g univ ≤ (n - 1) ^ 2

/-- Dubuc's quadratic bound for height systems admitting an admissible
full-cycle permutation on the state set. -/
def H2 : Prop :=
  ∀ (Q : Type) [Fintype Q] [DecidableEq Q], 7 ≤ Fintype.card Q →
  ∀ g : Finset Q → ℕ, (∀ S, g S = 0 ↔ S.card ≤ 1) → Monotone g →
  let n := Fintype.card Q
  let A (f : Q → Q) := ∀ S, g S ≤ g (S.image f) + 1
  (∀ S, 1 < S.card → ∃ f, A f ∧ g (S.image f) < g S) →
  (∃ σ : Equiv.Perm Q, σ.IsCycle ∧ σ.support = univ ∧ A σ) →
  g univ ≤ (n - 1) ^ 2

/-- Residual extremal problem for non-circular, non-Eulerian height systems. -/
def H3 : Prop :=
  ∀ (Q : Type) [Fintype Q] [DecidableEq Q], 7 ≤ Fintype.card Q →
  ∀ g : Finset Q → ℕ, (∀ S, g S = 0 ↔ S.card ≤ 1) → Monotone g →
  let n := Fintype.card Q
  let A (f : Q → Q) := ∀ S, g S ≤ g (S.image f) + 1
  (∀ S, 1 < S.card → ∃ f, A f ∧ g (S.image f) < g S) →
  (∀ L : Finset Q, L.Nonempty → (∀ f, A f → ∀ x ∈ L, f x ∈ L) → L = univ) →
  (∀ S, g S < 2^n) →
  (∀ f, A f → let r := (univ.image f).card
              5 ≤ r ∧ (n-1)^2+n+1 < 2^(r-1)*(n-r+3)) →
  (¬ ∃ (L : Finset (Q → Q)) (w : (Q → Q) → ℕ),
    (∀ f ∈ L, A f ∧ 0 < w f) ∧
    (∃ u : List (Q → Q), (∀ f ∈ u, f ∈ L) ∧
      (univ.image (fun x => u.foldl (fun y f => f y) x)).card ≤ 1) ∧
    ∀ y : Q, ∑ f ∈ L, w f * (univ.filter (fun x => f x = y)).card = ∑ f ∈ L, w f) →
  (¬ ∃ σ : Equiv.Perm Q, σ.IsCycle ∧ σ.support = univ ∧ A σ) →
  let C (m : ℕ) := if m ≤ 6 then (m+1).choose 3 else (m-1)^2
  ∀ q : Q,
  let M : DFA {f // A f} Q := ⟨fun x a => a.val x,q,∅⟩
  let e := M.evalFrom
  ((∀ x y, x ≠ y → ∃ w, n < g {e x w,e y w}) ∧
  (∀ x y z, x ≠ y → ∀ f, A f → ∃ w, e x w = z ∧ f (e y w) ≠ f z) ∧
  (∀ E : Finset (Finset Q), E.Nonempty → (∀ P ∈ E, P.card = 2) →
    (∀ f, A f → ∀ P ∈ E, 1 < (P.image f).card → P.image f ∈ E) →
    3*(n-1) < 2*E.card) ∧
  (∃ x y : Q, x ≠ y ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (p : Q → I),
    Function.Surjective p → Fintype.card I < n →
    (∀ f, A f → ∀ a b, p a = p b → p (f a) = p (f b)) →
    let m := Fintype.card I
    let F := fun i => univ.filter (fun a => p a = i)
    let d := (univ.biUnion fun i => (F i).powersetCard 2).card
    p x = p y ∧ ∀ i, 7 ≤ (F i).card ∧ ∀ j, 1 ≤ j → j ≤ (F i).card →
      (n-1)^2+n+2 < 2^((F i).card-j)*(C m+(m-1)+(n-(F i).card)+2)+(j-1)*d+j)) →
  g univ ≤ (n-1)^2

theorem main : H1 → H2 → H3 → OMA.R_CernyConjecture_cerny_conjecture_R3_H2_R2_H2_R1.H2 := by
  classical
  intro hBal hCyc hRem Q inst dec hn g zero mono
  dsimp only
  intro down strong bnd rank q hStruct
  by_cases hb : ∃ (L : Finset (Q → Q)) (w : (Q → Q) → ℕ),
      (∀ f ∈ L, (∀ S, g S ≤ g (S.image f) + 1) ∧ 0 < w f) ∧
      (∃ u : List (Q → Q), (∀ f ∈ u, f ∈ L) ∧
        (univ.image (fun x => u.foldl (fun y f => f y) x)).card ≤ 1) ∧
      ∀ y : Q, ∑ f ∈ L, w f * (univ.filter (fun x => f x = y)).card = ∑ f ∈ L, w f
  · obtain ⟨L, w, hLw, hu, hdeg⟩ := hb
    exact hBal Q hn g zero mono L w hLw hu hdeg
  · by_cases hc : ∃ σ : Equiv.Perm Q, σ.IsCycle ∧ σ.support = univ ∧
        ∀ S, g S ≤ g (S.image σ) + 1
    · exact hCyc Q hn g zero mono down hc
    · exact hRem Q hn g zero mono down strong bnd rank hb hc q hStruct

end OMA.R_CernyConjecture_cerny_conjecture_R3_H2_R2_H2_R1_H2_R1
