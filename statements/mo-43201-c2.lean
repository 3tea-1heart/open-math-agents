-- corrects: mo-43201
import Mathlib

/-!
# High-dimensional analogue of Skew

Source: https://mathoverflow.net/questions/43201
Credit: @yhay81

Let `G` and `A` be abelian groups, with `G` acting trivially on `A`. The source recalls that
`Skew(f)(g₁, g₂) = f(g₁, g₂) - f(g₂, g₁)` turns every 2-cocycle `f` into an alternating biadditive
map, and asks: is there an analogue of `Skew` for higher `n` that starts with an arbitrary
`n`-cocycle and outputs a map that is additive in each coordinate? (An alternating output is fine.)
Ideally, the map applied a second time should act like multiplication by `n`.

The former edition stated only the recalled fact for `n = 2`. This edition states a positive answer
for every `n`. The analogue is the signed sum over all permutations of the arguments,
`skew f (g₁, ..., gₙ) = ∑ σ, sign σ • f (g_σ(1), ..., g_σ(n))`. The statement says:
* for `n = 2` it is the map `Skew` of the source;
* for every `n` and every `n`-cocycle `f`, `skew f` is additive in each coordinate;
* `skew f` is alternating: it vanishes when two arguments are equal;
* `skew (skew f) = n! • skew f`.

The factor in the last item is `n!`, not `n`. The two agree for `n = 2`, the case of the source, but
not for `n ≥ 3`; so the wish that the source introduces with the word `Ideally` is met with `n!` in
place of `n`.

Conventions: cocycles are inhomogeneous and not assumed normalized. `IsCocycle f` is
`f(g₂, ..., gₙ₊₁) + ∑ (-1)^j f(g₁, ..., gⱼ + gⱼ₊₁, ..., gₙ₊₁) + (-1)^(n+1) f(g₁, ..., gₙ) = 0`
(sum over `1 ≤ j ≤ n`), which for `n = 2` is the identity in the source. `Fin.contractNth j` adds the
entries at the zero-based positions `j` and `j + 1`, and for the last `j` it drops the last entry.
-/

namespace OMA.S_mo_43201_c2

/-- The signed sum over all permutations of the arguments. -/
def skew {G A : Type} [AddCommGroup A] {n : ℕ} (f : (Fin n → G) → A) (g : Fin n → G) : A :=
  ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) • f (g ∘ σ)

/-- Inhomogeneous `n`-cocycles of `G` with values in `A`, for the trivial action. -/
def IsCocycle {G A : Type} [AddCommGroup G] [AddCommGroup A] {n : ℕ}
    (f : (Fin n → G) → A) : Prop :=
  ∀ g : Fin (n + 1) → G,
    f (fun i => g i.succ) +
      ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j.val + 1) • f (Fin.contractNth j (· + ·) g) = 0

theorem main : ∀ (G A : Type) [AddCommGroup G] [AddCommGroup A],
    (∀ (f : (Fin 2 → G) → A) (a b : G), skew f ![a, b] = f ![a, b] - f ![b, a]) ∧
    ∀ (n : ℕ) (f : (Fin n → G) → A), IsCocycle f →
      (∀ (g : Fin n → G) (i : Fin n) (a b : G),
        skew f (Function.update g i (a + b)) =
          skew f (Function.update g i a) + skew f (Function.update g i b)) ∧
      (∀ (g : Fin n → G) (i j : Fin n), i ≠ j → g i = g j → skew f g = 0) ∧
      (∀ g : Fin n → G, skew (skew f) g = n.factorial • skew f g) := by
  sorry

end OMA.S_mo_43201_c2
