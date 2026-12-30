import OMAReductions.R_arxiv_2204_04299_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_arxiv_2204_04299_R2_H1_R1

open OMA.S_arxiv_2204_04299

def H1 : Prop :=
  ∀ (n : ℕ), Even n → ∀ (k : ℕ), 4 ≤ k →
    ∀ (W : SimpleGraph (Fin n)), IsRealization W (fun _ => k) →
      (∃ z : Fin n, ∀ Q : SimpleGraph (Fin n), Q ≤ W →
        (∀ v, ¬ Q.Adj z v) →
        (∀ x y, Q.Adj x y → k + 1 ≤ (Q.neighborSet y).ncard +
          {w | Q.Adj x w ∧ w ≠ y ∧ (Q.neighborSet w).ncard = k}.ncard) →
        Q.Colorable 2) → HasDisjointOneFactors W k

/- The remaining step uses a deterministic edge deletion rule and bipartiteness.
   For each z, start with W minus the edges at z and delete every edge
   failing either direction of the displayed inequality. Every subgraph
   satisfying the inequality survives each deletion round, since degrees
   are bounded by k. The stable graph therefore suffices for the test. -/
def H2 : Prop :=
  ∀ (n : ℕ), Even n → ∀ (k : ℕ), 4 ≤ k → 2 * k < n →
    ∀ (W : SimpleGraph (Fin n)) (e : Equiv.Perm (Fin n)),
      IsRealization W (fun _ => k) → ¬ W.Colorable 2 →
      (∀ u v x y, e u < e v → e x < e y → u ≠ y → v ≠ x →
        W.Adj u x → W.Adj v y → W.Adj u y ∨ W.Adj v x) →
      ∃ z : Fin n, ∀ Q : SimpleGraph (Fin n), Q ≤ W →
        (∀ v, ¬ Q.Adj z v) →
        (∀ x y, Q.Adj x y → k + 1 ≤ (Q.neighborSet y).ncard +
          {w | Q.Adj x w ∧ w ≠ y ∧ (Q.neighborSet w).ncard = k}.ncard) →
        Q.Colorable 2

theorem main : H1 → H2 → OMA.R_arxiv_2204_04299_R2.H1 := by
  intro hSound hOrder n he k hk hn W e hW hb ho
  exact hSound n he k hk W hW (hOrder n he k hk hn W e hW hb ho)

end OMA.R_arxiv_2204_04299_R2_H1_R1
