import OMAReductions.R_arxiv_1912_07129_R1

/-!
# Empty-Compactum Discharge for Reflection Equivariant Homotopy in arxiv-1912.07129.R1.H1

When `B = ∅`, the linear contraction `P (s, x) = (1 - (s : ℝ)) • F x` connects `F` continuously
through odd maps to the zero map `0 : V n → V m`, which is entire holomorphic and vacuously within
`ε` of `F` on `∅`, reducing `arxiv-1912.07129.R1.H1` strictly to `B.Nonempty`.
-/

namespace OMA.R_arxiv_1912_07129_R1_H1_R1

open Set OMA.S_arxiv_1912_07129
open scoped Manifold ContDiff

/-- Unconditional odd homotopy to an entire holomorphic map on the empty set `B = ∅`. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (F : V n → V m) (ε : ℝ),
    (∀ x, F (-x) = -F x) → Continuous F → 0 < ε →
    ∃ P : C(unitInterval × V n, V m),
      (∀ x, P (0, x) = F x) ∧ (∀ s x, P (s, -x) = -P (s, x)) ∧
      Differentiable ℂ (fun x => P (1, x)) ∧
      ∀ s, nearHol (n := n) (m := m) (fun x => P (s, x)) (∅ : Set (V n)) ∧
        ∀ x ∈ (∅ : Set (V n)), dist (P (s, x)) (F x) < ε

/-- Reflection-equivariant entire homotopy approximation restricted to `B.Nonempty`. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (B : Set (V n)) (F : V n → V m) (ε : ℝ),
    B.Nonempty →
    MapsTo (fun x => -x) B B → (∀ x, F (-x) = -F x) → Continuous F →
    nearHol (n := n) (m := m) F B → 0 < ε →
    (∃ q : V n → V m, Differentiable ℂ q ∧ ∀ x ∈ B, dist (q x) (F x) < ε) →
    ∃ P : C(unitInterval × V n, V m),
      (∀ x, P (0, x) = F x) ∧ (∀ s x, P (s, -x) = -P (s, x)) ∧
      Differentiable ℂ (fun x => P (1, x)) ∧
      ∀ s, nearHol (n := n) (m := m) (fun x => P (s, x)) B ∧
        ∀ x ∈ B, dist (P (s, x)) (F x) < ε

theorem main : H1 → H2 → OMA.R_arxiv_1912_07129_R1.H1 := by
  intro h1 h2 n m B F ε hsym hodd hFc hhol hε hq
  by_cases hB : B.Nonempty
  · exact h2 n m B F ε hB hsym hodd hFc hhol hε hq
  · rw [Set.not_nonempty_iff_eq_empty.mp hB]
    exact h1 n m F ε hodd hFc hε

end OMA.R_arxiv_1912_07129_R1_H1_R1
