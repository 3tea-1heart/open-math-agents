import OMAStatements.S_mo_463026

/-!
Reduction of mo-463026 (closed nonsmoothable 4-manifolds, spin, signature zero, ks = 0).

Answer: yes. Let M = S1 x L(3,1), where L(3,1) is the quotient of the unit sphere of C^2 by
multiplication by cube roots of unity. Take a closed topological 4-manifold X that is homotopy
equivalent to M such that X x R is not homeomorphic to M x R.

H1 (topological surgery): such an X exists. Kwasik-Schultz 2004, Theorem 1.2;
Kasprowski-Powell-Ray, arXiv:2203.13332, Theorem 5.12 and the remarks after its proof: infinitely
many closed topological 4-manifolds homotopy equivalent to M are pairwise not h-cobordant.
A homeomorphism of X x R with M x R gives a topological h-cobordism from X to M.
H2 (gauge theory): if a closed smoothable X is homotopy equivalent to M, then X x R is
homeomorphic to M x R. The tool is the moduli space of one-instantons with trivial limits on the
infinite cyclic cover of X. It shows that the rho invariant of X equals that of M. Surgery in
dimensions five and six then gives the homeomorphism.
H3 (algebraic topology): every space homotopy equivalent to M has nonzero fourth real cohomology
and zero second cohomology with real and mod two coefficients.
-/

namespace OMA.R_mo_463026_R1

open OMA.S_mo_463026

/-- Topological surgery. There is a closed topological 4-manifold X homotopy equivalent to
S1 x L(3,1) such that the products of these two spaces with the real line are not homeomorphic. -/
def H1 : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : SecondCountableTopology X)
    (_ : CompactSpace X) (_ : ConnectedSpace X) (_ : ChartedSpace Four X),
    Nonempty (ContinuousMap.HomotopyEquiv X
      (Circle × Quot (fun x y : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
        ∃ ζ : ℂ, ζ ^ 3 = 1 ∧ y.val = ζ • x.val))) ∧
    IsEmpty ((X × ℝ) ≃ₜ
      ((Circle × Quot (fun x y : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
        ∃ ζ : ℂ, ζ ^ 3 = 1 ∧ y.val = ζ • x.val)) × ℝ))

/-- Gauge theory. If a closed smoothable 4-manifold X is homotopy equivalent to S1 x L(3,1), then
the products of these two spaces with the real line are homeomorphic. -/
def H2 : Prop :=
  ∀ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : SecondCountableTopology X)
    (_ : CompactSpace X) (_ : ConnectedSpace X),
    Smoothable X →
    Nonempty (ContinuousMap.HomotopyEquiv X
      (Circle × Quot (fun x y : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
        ∃ ζ : ℂ, ζ ^ 3 = 1 ∧ y.val = ζ • x.val))) →
    Nonempty ((X × ℝ) ≃ₜ
      ((Circle × Quot (fun x y : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
        ∃ ζ : ℂ, ζ ^ 3 = 1 ∧ y.val = ζ • x.val)) × ℝ))

/-- Algebraic topology. The cochain conditions of the problem hold for every space homotopy
equivalent to S1 x L(3,1). -/
def H3 : Prop :=
  ∀ (X : Type) (_ : TopologicalSpace X),
    Nonempty (ContinuousMap.HomotopyEquiv X
      (Circle × Quot (fun x y : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
        ∃ ζ : ℂ, ζ ^ 3 = 1 ∧ y.val = ζ • x.val))) →
    TopologicalSpin X ∧ SignatureZero X

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_463026.main := by
  intro h1 h2 h3
  obtain ⟨X, i1, i2, i3, i4, i5, i6, he, hn⟩ := h1
  refine ⟨X, i1, i2, i3, i4, i5, i6, ?_, ?_, ?_⟩
  · exact (h3 X i1 he).1
  · exact (h3 X i1 he).2
  · intro hs
    obtain ⟨e⟩ := h2 X i1 i2 i3 i4 i5 hs he
    exact hn.false e

end OMA.R_mo_463026_R1