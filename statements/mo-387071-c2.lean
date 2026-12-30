-- corrects: mo-387071
import Mathlib

/-!
# A Mednykh formula for one-relator groups and for all finitely presented groups

Source: https://mathoverflow.net/questions/387071
Credit: @yhay81

Mednykh's formula: for a closed orientable surface `S` and a finite group `G`,
`∑_V d(V)^χ(S) = |G|^(χ(S) - 1) |Hom(π₁ S, G)|`, the sum being over the irreducible complex
representations `V` of `G`, with `d(V) = dim V`. For nonorientable surfaces there is a version in
which each `V` is weighted by its Frobenius-Schur indicator. The question asks whether this is a
special case of something valid for more general groups, for example one-relator groups, with
`χ(S)` replaced by something, and whether there is a version for `ℤ/3`.

The question is open-ended. The statement below answers it affirmatively, with weights on the
representations, and shows that for `ℤ/3` an unweighted formula of Mednykh's shape does not exist.

For every finite group `G` and every complete list `V i` of its irreducible complex
representations:

1. One-relator groups. For `Γ = ⟨x₁, …, x_k ∣ w⟩`,
   `∑_V d(V) a_w(V) = |G|^((2 - k) - 1) |Hom(Γ, G)|`, where `a_w(V)` is the average of the
   character of `V` over the values of the word `w` on `G^k`. The number `2 - k` takes the place
   of `χ(S)`.
2. This contains Mednykh's formula: for the genus `g` relator, `a_w(V) = d(V)^(1 - 2g)`, and the
   formula becomes the one above with `χ(S) = 2 - 2g`.
3. It contains the nonorientable version: for the relator `x₁² ⋯ x_n²`,
   `d(V) a_w(V) = ν(V)^n d(V)^(2 - n)`, where `ν(V)` is the Frobenius-Schur indicator.
4. Finitely presented groups. With `r` relators the sum is over `r`-tuples of irreducible
   representations, and `χ(S)` is replaced by `1 - k + r`.
5. The case `ℤ/3`: `∑_V d(V) ν₃(V) = |Hom(ℤ/3, G)|`, where `ν₃(V)` is the average of the values
   of the character of `V` at the cubes `g³`.
6. For `ℤ/3` there is no unweighted formula of the same shape: there are no real exponents `e`, `f` for which
   `∑_V d(V)^e = |G|^f |Hom(ℤ/3, G)|` holds for all finite groups `G`. A comment under the
   question gives the reason, by comparing groups with and without elements of order `3`.

The former edition stated only a fact about the finite quotients of one particular one-relator
group, and nothing about Mednykh's formula.

Conventions: `Hom(Γ, G)` is the set of all homomorphisms, not taken up to conjugation. The empty
word (`g = 0` or `n = 0`) is allowed and corresponds to the sphere.
-/

namespace OMA.S_mo_387071_c2

open CategoryTheory

/-- `V` lists every irreducible complex representation of `G` exactly once up to isomorphism. -/
def IsCompleteIrreps {G ι : Type} [Group G] (V : ι → FDRep ℂ G) : Prop :=
  (∀ i, Simple (V i)) ∧ (∀ i j, Nonempty (V i ≅ V j) → i = j) ∧
    ∀ W : FDRep ℂ G, Simple W → ∃ i, Nonempty (W ≅ V i)

/-- The weight `a_w(V)`: the average of the character of `V` over the values of the word `w`,
that is `|G|^(-k) ∑_{x ∈ G^k} χ_V(w(x))`. -/
noncomputable def weight {G : Type} [Group G] [Fintype G] {k : ℕ} (w : FreeGroup (Fin k))
    (V : FDRep ℂ G) : ℂ :=
  (∑ x : Fin k → G, V.character (FreeGroup.lift x w)) / (Fintype.card G : ℂ) ^ k

/-- The weight of a tuple of representations, one for each relator:
`|G|^(-k) ∑_{x ∈ G^k} ∏_j χ_{V_j}(w_j(x))`. -/
noncomputable def jointWeight {G : Type} [Group G] [Fintype G] {k r : ℕ}
    (w : Fin r → FreeGroup (Fin k)) (V : Fin r → FDRep ℂ G) : ℂ :=
  (∑ x : Fin k → G, ∏ j, (V j).character (FreeGroup.lift x (w j))) / (Fintype.card G : ℂ) ^ k

/-- The average of `χ_V(g^m)` over `g ∈ G`. For `m = 2` it is the Frobenius-Schur indicator. -/
noncomputable def indicator {G : Type} [Group G] [Fintype G] (m : ℕ) (V : FDRep ℂ G) : ℂ :=
  (∑ g : G, V.character (g ^ m)) / (Fintype.card G : ℂ)

/-- The relator `[x₀, x₁] [x₂, x₃] ⋯`, with `[a, b] = a b a⁻¹ b⁻¹`, of the closed orientable surface of genus `g`,
a product of `g` commutators in `2 g` generators. -/
def orientableWord (g : ℕ) : FreeGroup (Fin (2 * g)) :=
  (List.ofFn fun i : Fin g =>
    FreeGroup.of (⟨2 * i, by omega⟩ : Fin (2 * g)) * FreeGroup.of ⟨2 * i + 1, by omega⟩ *
      (FreeGroup.of ⟨2 * i, by omega⟩)⁻¹ * (FreeGroup.of ⟨2 * i + 1, by omega⟩)⁻¹).prod

/-- The relator `x₀² x₁² ⋯` of the connected sum of `n` projective planes. -/
def nonorientableWord (n : ℕ) : FreeGroup (Fin n) :=
  (List.ofFn fun i : Fin n => FreeGroup.of i ^ 2).prod

theorem main :
    (∀ (G ι : Type) [Group G] [Fintype G] [Fintype ι] (V : ι → FDRep ℂ G), IsCompleteIrreps V →
      -- 1. every one-relator group, with `2 - k` in the place of the Euler characteristic
      (∀ (k : ℕ) (w : FreeGroup (Fin k)),
        ∑ i, (Module.finrank ℂ (V i) : ℂ) * weight w (V i)
          = (Fintype.card G : ℂ) ^ ((2 - k : ℤ) - 1) * Nat.card (PresentedGroup {w} →* G)) ∧
      -- 2. orientable surfaces, where the weight is a power of the dimension, and Mednykh's formula
      (∀ g : ℕ,
        (∀ i, weight (orientableWord g) (V i) = (Module.finrank ℂ (V i) : ℂ) ^ (1 - 2 * g : ℤ)) ∧
        ∑ i, (Module.finrank ℂ (V i) : ℂ) ^ (2 - 2 * g : ℤ)
          = (Fintype.card G : ℂ) ^ ((2 - 2 * g : ℤ) - 1)
            * Nat.card (PresentedGroup {orientableWord g} →* G)) ∧
      -- 3. nonorientable surfaces, where the Frobenius-Schur indicator appears
      (∀ n : ℕ,
        (∀ i, weight (nonorientableWord n) (V i)
          = indicator 2 (V i) ^ n * (Module.finrank ℂ (V i) : ℂ) ^ (1 - n : ℤ)) ∧
        ∑ i, indicator 2 (V i) ^ n * (Module.finrank ℂ (V i) : ℂ) ^ (2 - n : ℤ)
          = (Fintype.card G : ℂ) ^ ((2 - n : ℤ) - 1)
            * Nat.card (PresentedGroup {nonorientableWord n} →* G)) ∧
      -- 4. every finite presentation, with `1 - k + r` in the place of the Euler characteristic
      (∀ (k r : ℕ) (w : Fin r → FreeGroup (Fin k)),
        ∑ i : Fin r → ι, (∏ j, (Module.finrank ℂ (V (i j)) : ℂ)) * jointWeight w (fun j => V (i j))
          = (Fintype.card G : ℂ) ^ ((1 - k + r : ℤ) - 1)
            * Nat.card (PresentedGroup (Set.range w) →* G)) ∧
      -- 5. the group `ℤ/3`
      ∑ i, (Module.finrank ℂ (V i) : ℂ) * indicator 3 (V i)
        = Nat.card (Multiplicative (ZMod 3) →* G)) ∧
    -- 6. for `ℤ/3` there is no unweighted formula of the same shape
    ¬ ∃ e f : ℝ, ∀ (G ι : Type) [Group G] [Fintype G] [Fintype ι] (V : ι → FDRep ℂ G),
      IsCompleteIrreps V →
        ∑ i, (Module.finrank ℂ (V i) : ℝ) ^ e
          = (Fintype.card G : ℝ) ^ f * Nat.card (Multiplicative (ZMod 3) →* G) := by
  sorry

end OMA.S_mo_387071_c2
