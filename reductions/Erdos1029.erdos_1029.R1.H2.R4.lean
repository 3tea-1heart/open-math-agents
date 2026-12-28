import OMAReductions.R_Erdos1029_erdos_1029_R1
import Mathlib

-- Reduction Erdos1029.erdos_1029.R1.H2.R4
-- Credit: @TheBeems
-- Switch a seed graph across a vertex cut. The parity of each triangle
-- is invariant. On a candidate set the desired edge colour prescribes
-- all pairwise agreements of the vertex bits (at most two local words).

namespace OMA.R_Erdos1029_erdos_1029_R1_H2_R4
open Finset

private theorem parity (X Y Z A B C D : Prop)
    (h₁ : (X ↔ Y) ↔ (A ↔ D)) (h₂ : (Y ↔ Z) ↔ (B ↔ D))
    (h₃ : (X ↔ Z) ↔ (C ↔ D)) : (A ↔ (B ↔ C)) ↔ D := by
  classical
  by_cases hx : X <;> by_cases hy : Y <;> by_cases hz : Z <;> by_cases hd : D <;>
    simp_all

/-- Finite pattern avoidance. Once a bit at one anchor is chosen, its
agreements fix all other bits in that set, if consistent. -/
def H1 : Prop :=
  ∀ n k : ℕ, 2 ≤ k → ∀ F : Finset (Finset (Fin n) × Bool),
    (∀ p ∈ F, p.1.card = k) → 2 * F.card < 2^k →
    ∀ code : (Finset (Fin n) × Bool) → Fin n → Fin n → Prop,
    ∃ f : Fin n → Prop, ∀ p ∈ F, ∃ x ∈ p.1, ∃ y ∈ p.1,
      x ≠ y ∧ ¬ ((f x ↔ f y) ↔ code p x y)

/-- Find a seed with few sets of constant triangle parity.
The Boolean tag records odd (true) or even (false) parity. -/
def H2 : Prop :=
  ∀ a : ℕ, ∃ N : ℕ, ∀ s : ℕ, N ≤ s →
    let k := 2 * (2 * s + 1)
    let n := a * (k * 2 ^ (2 * s + 1))
    ∃ (G : SimpleGraph (Fin n)) (F : Finset (Finset (Fin n) × Bool)),
      (∀ p ∈ F, p.1.card = k) ∧ 2 * F.card < 2^k ∧
      ∀ (S : Finset (Fin n)) (b : Bool), S.card = k →
        (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → y ≠ z → x ≠ z →
          ((G.Adj x y ↔ (G.Adj y z ↔ G.Adj x z)) ↔ b = true)) →
        (S,b) ∈ F

theorem main : H1 → H2 → OMA.R_Erdos1029_erdos_1029_R1.H2 := by
  classical
  intro avoid seed a
  obtain ⟨N, hN⟩ := seed a
  refine ⟨N, ?_⟩
  intro s hs
  let k := 2 * (2 * s + 1)
  let n := a * (k * 2 ^ (2 * s + 1))
  obtain ⟨G, F, size, few, cover⟩ := hN s hs
  obtain ⟨f, escapes⟩ := avoid n k (by dsimp [k]; omega) F size few
    (fun p x y => (G.Adj x y ↔ p.2 = true))
  let H : SimpleGraph (Fin n) :=
    { Adj := fun x y => x ≠ y ∧ (G.Adj x y ↔ (f x ↔ f y))
      symm := ⟨fun x y h => ⟨Ne.symm h.1,
        ⟨fun e => (h.2.mp e.symm).symm, fun e => (h.2.mpr e.symm).symm⟩⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have exclude (S : Finset (Fin n)) (b : Bool) (card : S.card = k)
      (mono : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (H.Adj x y ↔ b = true)) : False := by
    have pair (x : Fin n) (hx : x ∈ S) (y : Fin n) (hy : y ∈ S) (ne : x ≠ y) :
        (f x ↔ f y) ↔ (G.Adj x y ↔ b = true) := by
      have h := mono x hx y hy ne
      change (x ≠ y ∧ (G.Adj x y ↔ (f x ↔ f y))) ↔ b = true at h
      tauto
    have tag : (S,b) ∈ F := by
      apply cover S b card
      intro x hx y hy z hz xy yz xz
      exact parity _ _ _ _ _ _ _ (pair x hx y hy xy) (pair y hy z hz yz) (pair x hx z hz xz)
    obtain ⟨x, hx, y, hy, ne, bad⟩ := escapes (S,b) tag
    exact bad (pair x hx y hy ne)
  refine ⟨H, ?_, ?_⟩
  · intro S hS
    apply exclude S true hS.2
    intro x hx y hy ne
    exact iff_of_true (hS.1 hx hy ne) rfl
  · intro S hS
    apply exclude S false hS.2
    intro x hx y hy ne
    exact iff_of_false ((H.compl_adj x y).mp (hS.1 hx hy ne)).2 (by decide)

end OMA.R_Erdos1029_erdos_1029_R1_H2_R4
