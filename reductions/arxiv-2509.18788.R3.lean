import OMAStatements.S_arxiv_2509_18788
import Mathlib

/-!
# Diagonal vs Off-Diagonal Split of Spanning-Forest Connection Inequality (arxiv-2509.18788)

Splits `forestWeight G lam (Conn (u, 0) (v, 1)) ≤ forestWeight G lam (Conn (u, 0) (v, 0))`
into the diagonal case `u = v` and the off-diagonal case `u ≠ v`.
-/

namespace OMA.R_arxiv_2509_18788_R3

open OMA.S_arxiv_2509_18788

/-- Diagonal case `u = v`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (lam : ℝ), 0 < lam →
    ∀ u : V,
      forestWeight G lam (fun F => Conn F (u, 0) (u, 1)) ≤
        forestWeight G lam (fun F => Conn F (u, 0) (u, 0))

/-- Off-diagonal case `u ≠ v`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (lam : ℝ), 0 < lam →
    ∀ u v : V, u ≠ v →
      forestWeight G lam (fun F => Conn F (u, 0) (v, 1)) ≤
        forestWeight G lam (fun F => Conn F (u, 0) (v, 0))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2509_18788.main := by
  intro h1 h2 V _ _ G lam hlam u v
  by_cases huv : u = v
  · subst huv; exact h1 V G lam hlam u
  · exact h2 V G lam hlam u v huv

end OMA.R_arxiv_2509_18788_R3
