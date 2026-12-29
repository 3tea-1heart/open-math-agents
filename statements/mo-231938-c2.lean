-- corrects: mo-231938
import Mathlib

/-!
# Centralizers of a dense subgroup of a maximal compact subgroup of a reductive group

Source: https://mathoverflow.net/questions/231938
Credit: @yhay81

The source states the following and asks for a reference. Let `G` be a reductive algebraic group
(a comment under the question specifies: a complex reductive group), `K` a maximal compact subgroup
of `G` and `H` a dense subgroup of `K`. Then the centralizer of `H` in `G` equals the centralizer
of `K` in `G`, and both are equal to the center of `G`.

The former edition only stated the case `G = GL_n(ℂ)`, `K = U(n)`, without the subgroup `H`.
This edition states the quoted assertion for every reductive `G`, every maximal compact
subgroup `K` of `G` and every dense subgroup `H` of `K`. The request for a reference is not a
mathematical statement and is left out.

Conventions.
* A complex linear algebraic group is a Zariski closed subgroup `G` of some `GL_n(ℂ)`. It need not
  be connected.
* Such a group is called reductive when, after a change of basis of `ℂ^n`, it is stable under
  conjugate transpose. For Zariski closed subgroups of `GL_n(ℂ)` this is equivalent to having a
  trivial unipotent radical; that reductive groups in the latter sense have this property is a
  theorem of Mostow (Self-adjoint groups, Ann. of Math. 62, 1955).
* Compactness and density refer to the usual (Hausdorff) topology of `GL_n(ℂ)`.
* `K` and `H` are subgroups of the group `G`, and centralizers and the center are taken in `G`.

Comments under the question deduce the assertion from the Zariski density of `K` in `G`. The proof
given with this edition conjugates `K` into the unitary matrices and then uses complex powers of
positive definite matrices in `G`.
-/

namespace OMA.S_mo_231938_c2

/-- `G` is a Zariski closed subgroup of `GL_n(ℂ)`: it is cut out in `GL_n(ℂ)` by a set of
polynomials in the matrix entries. -/
def IsAlgebraic {n : ℕ} (G : Subgroup (GL (Fin n) ℂ)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin n × Fin n) ℂ), ∀ g : GL (Fin n) ℂ,
    g ∈ G ↔ ∀ P ∈ S, MvPolynomial.eval (fun ij => g.val ij.1 ij.2) P = 0

/-- `G` is a complex reductive linear algebraic group: it is Zariski closed and, for some change of
basis `h`, the conjugate group `h G h⁻¹` is stable under conjugate transpose (`star`). -/
def IsReductive {n : ℕ} (G : Subgroup (GL (Fin n) ℂ)) : Prop :=
  IsAlgebraic G ∧ ∃ h : GL (Fin n) ℂ, ∀ g ∈ G, ∃ g' ∈ G, h * g' * h⁻¹ = star (h * g * h⁻¹)

/-- `K` is a maximal compact subgroup of the topological group `G`. -/
def IsMaximalCompact {G : Type*} [Group G] [TopologicalSpace G] (K : Subgroup G) : Prop :=
  Maximal (fun L : Subgroup G => IsCompact (L : Set G)) K

/-- For a complex reductive group `G`, a maximal compact subgroup `K` of `G` and a subgroup `H` of
`K` that is dense in `K`, the centralizers of `H` and of `K` in `G` are equal, and they are equal to
the center of `G`. -/
theorem main :
    ∀ (n : ℕ) (G : Subgroup (GL (Fin n) ℂ)), IsReductive G →
      ∀ K : Subgroup G, IsMaximalCompact K →
        ∀ H : Subgroup G, H ≤ K → (K : Set G) ⊆ closure (H : Set G) →
          Subgroup.centralizer (H : Set G) = Subgroup.centralizer (K : Set G) ∧
            Subgroup.centralizer (K : Set G) = Subgroup.center G := by
  sorry

end OMA.S_mo_231938_c2
