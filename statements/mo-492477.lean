import Mathlib

/-!
# Weaker version of Kudo's transgression theorem (Strom Problem 33.33(b), Krause Theorem 6.24)

Source: https://mathoverflow.net/questions/492477
The claim lives in the question (Strom, Modern Classical Homotopy Theory, Problem 33.33(b)) and
the answer summarizing Achim Krause's lecture notes on the nilpotence theorem (Lemma 6.18 and
Theorem 6.24).

Conventions and formalization notes:
- Let `p` be an odd prime and `k ≥ 1`, so `n = 2k`. We work with a first-quadrant cohomological
  spectral sequence `S` over `ZMod p` starting at page `r = 2`, equipped with an action of
  `(ZMod p)ˣ` by spectral sequence endomorphisms (modeling the maps induced by multiplication
  by `c ∈ (ZMod p)ˣ` on the Eilenberg-MacLane fibration `K(𝔽_p, 2k) → ★ → K(𝔽_p, 2k + 1)`).
- The total space is contractible in positive degrees (in particular `E_{2kp+3}^{2kp+2, 0}` and
  `E_{2kp+3}^{0, 2kp+1}` vanish), so the transgression `d_{2kp+2} : E_{2kp+2}^{0, 2kp+1} → E_{2kp+2}^{2kp+2, 0}`
  is an isomorphism.
- A class `x` has weight `w : ZMod (p - 1)` when every `c : (ZMod p)ˣ` acts as `(c : ZMod p) ^ w.val • x`.
- The degree-weight sparsity of `E_2^{s, t}` (`s > 0, t > 0`) encodes the consequence of Serre's
  description of `H*(K(𝔽_p, 2k+1); 𝔽_p)` and `H*(K(𝔽_p, 2k); 𝔽_p)`: every positive-degree generator
  of the base cohomology has weight `1` and degree `≥ 2k + 1` (with `H^{2k+1}` one-dimensional on
  the odd-degree fundamental class `u`, so `u² = 0` for odd `p` excludes the `(a, b) = (2, p - 2)`
  term at `s = 2(2k+1)`), and every positive-degree generator of the fiber cohomology has weight `1`
  and degree `≥ 2k` (so the weight-`1` eigenspace at `(2k + 1, 2k(p - 1))` is spanned by
  `gen`, modeling `u ⊗ v^{p - 1}`).
- The class `y ∈ E_2^{2kp+2, 0}` (modeling `β P^k(ι_{2k+1})`) is nonzero, has weight `1`, and is
  annihilated by the cohomology suspension `σ` (which satisfies `σ(y) = 0 ↔ [y] = 0 ∈ E_{2kp+2}^{2kp+2, 0}`,
  reflecting `σ(β P^k ι_{2k+1}) = β(ι_{2k}^p) = 0`).
- We conclude both (1) the universal case: `gen` survives to page `r₀ = 2k(p - 1) + 1`, the image
  of `y` in `E_{r₀}^{2kp+2, 0}` is nonzero, and there exists a unit `a : (ZMod p)ˣ` such that
  `d_{r₀}([gen]) = (a : ZMod p) • [y]`, and (2) the pullback consequence: for any morphism of
  first-quadrant spectral sequences `φ : S → T` (modeling pullback along a map of fiber sequences
  `F → X → B`), the class `φ(gen)` survives to page `r₀` and satisfies
  `T.d r₀ ([φ(gen)]) = (a : ZMod p) • [φ(y)]` with the same unit `a`.
- The topological construction of Eilenberg-MacLane spaces, the Serre spectral sequence itself,
  and the Steenrod operations `β` and `P^k` are not yet in Mathlib and are packaged as the
  hypotheses of the theorem.

Credit: @yhay81
-/

namespace OMA.S_mo_492477

/-- A first-quadrant cohomological spectral sequence over `ZMod p` starting at page `r = 2`,
with differentials `d r s t : E r s t →ₗ[ZMod p] E r (s + r) (t - r + 1)` and page cohomology
projections `proj r s t : ker (d r s t) →ₗ[ZMod p] E (r + 1) s t`. -/
structure FirstQuadrantSS (p : ℕ) where
  E : ℕ → ℤ → ℤ → Type
  instAdd : ∀ (r : ℕ) (s t : ℤ), AddCommGroup (E r s t)
  instMod : ∀ (r : ℕ) (s t : ℤ), @Module (ZMod p) (E r s t) _ (instAdd r s t).toAddCommMonoid
  first_quad : ∀ (r : ℕ) (s t : ℤ), (s < 0 ∨ t < 0) → Subsingleton (E r s t)
  d : ∀ (r : ℕ) (s t s' t' : ℤ), s' = s + (r : ℤ) → t' = t - (r : ℤ) + 1 →
    letI := instAdd r s t; letI := instMod r s t
    letI := instAdd r s' t'; letI := instMod r s' t'
    E r s t →ₗ[ZMod p] E r s' t'
  d_sq : ∀ (r : ℕ) (s t s₁ t₁ s₂ t₂ : ℤ) (h1 : s₁ = s + (r : ℤ)) (h2 : t₁ = t - (r : ℤ) + 1)
    (h3 : s₂ = s₁ + (r : ℤ)) (h4 : t₂ = t₁ - (r : ℤ) + 1), 2 ≤ r →
    ∀ x : E r s t, d r s₁ t₁ s₂ t₂ h3 h4 (d r s t s₁ t₁ h1 h2 x) = 0
  proj : ∀ (r : ℕ) (s t : ℤ), 2 ≤ r →
    letI := instAdd r s t; letI := instMod r s t
    letI := instAdd r (s + (r : ℤ)) (t - (r : ℤ) + 1); letI := instMod r (s + (r : ℤ)) (t - (r : ℤ) + 1)
    letI := instAdd (r + 1) s t; letI := instMod (r + 1) s t
    LinearMap.ker (d r s t (s + (r : ℤ)) (t - (r : ℤ) + 1) rfl rfl) →ₗ[ZMod p] E (r + 1) s t
  proj_surj : ∀ (r : ℕ) (s t : ℤ) (hr : 2 ≤ r), Function.Surjective (proj r s t hr)
  proj_ker : ∀ (r : ℕ) (s t : ℤ) (hr : 2 ≤ r) x,
    proj r s t hr x = 0 ↔
      ∃ (s' t' : ℤ) (hs : s = s' + (r : ℤ)) (ht : t = t' - (r : ℤ) + 1) (w : E r s' t'),
        d r s' t' s t hs ht w = x.1

instance instAddE {p : ℕ} (S : FirstQuadrantSS p) (r : ℕ) (s t : ℤ) : AddCommGroup (S.E r s t) :=
  S.instAdd r s t

instance instModE {p : ℕ} (S : FirstQuadrantSS p) (r : ℕ) (s t : ℤ) : Module (ZMod p) (S.E r s t) :=
  S.instMod r s t

/-- A weight-preserving action of `(ZMod p)ˣ` on a first-quadrant spectral sequence over
`ZMod p`. -/
structure WeightedSS (p : ℕ) extends FirstQuadrantSS p where
  act : (ZMod p)ˣ → ∀ (r : ℕ) (s t : ℤ), E r s t →ₗ[ZMod p] E r s t
  act_one : ∀ (r : ℕ) (s t : ℤ) (x : E r s t), act 1 r s t x = x
  act_mul : ∀ (c d : (ZMod p)ˣ) (r : ℕ) (s t : ℤ) (x : E r s t),
    act (c * d) r s t x = act c r s t (act d r s t x)
  act_d : ∀ (c : (ZMod p)ˣ) (r : ℕ) (s t s' t' : ℤ) (hs : s' = s + (r : ℤ)) (ht : t' = t - (r : ℤ) + 1)
    (x : E r s t),
    act c r s' t' (d r s t s' t' hs ht x) = d r s t s' t' hs ht (act c r s t x)
  act_proj : ∀ (c : (ZMod p)ˣ) (r : ℕ) (s t : ℤ) (hr : 2 ≤ r)
    (x : LinearMap.ker (d r s t (s + (r : ℤ)) (t - (r : ℤ) + 1) rfl rfl)),
    act c (r + 1) s t (proj r s t hr x) =
      proj r s t hr ⟨act c r s t x.1, by
        rw [LinearMap.mem_ker, ← act_d c r s t (s + (r : ℤ)) (t - (r : ℤ) + 1) rfl rfl x.1,
          LinearMap.mem_ker.mp x.2, map_zero]⟩

/-- An element has weight `w` if every `c : (ZMod p)ˣ` acts as multiplication by `c ^ w.val`. -/
def HasWeight {p : ℕ} (S : WeightedSS p) (w : ZMod (p - 1)) {r : ℕ} {s t : ℤ} (x : S.E r s t) : Prop :=
  ∀ c : (ZMod p)ˣ, S.act c r s t x = (c : ZMod p) ^ w.val • x

/-- Canonical map `E_2^{s, 0} →ₗ[ZMod p] E_r^{s, 0}` on the bottom row (all outgoing differentials
vanish since `t - r + 1 < 0` for `r ≥ 2`). -/
def toPage {p : ℕ} (S : FirstQuadrantSS p) (s : ℤ) :
    ∀ r : ℕ, 2 ≤ r → S.E 2 s 0 →ₗ[ZMod p] S.E r s 0
  | 0, h => absurd h (by omega)
  | 1, h => absurd h (by omega)
  | 2, _ => LinearMap.id
  | r + 3, _ =>
    let prev := toPage S s (r + 2) (by omega)
    let incl : S.E (r + 2) s 0 →ₗ[ZMod p]
        LinearMap.ker (S.d (r + 2) s 0 (s + ((r + 2 : ℕ) : ℤ)) (0 - ((r + 2 : ℕ) : ℤ) + 1) rfl rfl) :=
      { toFun := fun x => ⟨x, by
          have := S.first_quad (r + 2) (s + ((r + 2 : ℕ) : ℤ)) (0 - ((r + 2 : ℕ) : ℤ) + 1) (Or.inr (by omega))
          exact Subsingleton.elim _ _⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    (S.proj (r + 2) s 0 (by omega)).comp (incl.comp prev)

/-- A class `x ∈ E_2^{s, t}` survives to page `r` (via an explicit lift `x_r ∈ E_r^{s, t}` obtained
by repeatedly applying `proj` starting from `x`). -/
inductive SurvivesTo {p : ℕ} (S : FirstQuadrantSS p) (s t : ℤ) :
    ∀ r : ℕ, S.E 2 s t → S.E r s t → Prop
  | base (x : S.E 2 s t) : SurvivesTo S s t 2 x x
  | step {r : ℕ} (hr : 2 ≤ r) {x : S.E 2 s t} {xr : S.E r s t}
      (hx : SurvivesTo S s t r x xr)
      (hker : xr ∈ LinearMap.ker (S.d r s t (s + (r : ℤ)) (t - (r : ℤ) + 1) rfl rfl)) :
      SurvivesTo S s t (r + 1) x (S.proj r s t hr ⟨xr, hker⟩)

/-- A morphism of first-quadrant spectral sequences over `ZMod p`, commuting with `d` and `proj`. -/
structure SSMorph {p : ℕ} (S T : FirstQuadrantSS p) where
  map : ∀ (r : ℕ) (s t : ℤ), S.E r s t →ₗ[ZMod p] T.E r s t
  map_d : ∀ (r : ℕ) (s t s' t' : ℤ) (hs : s' = s + (r : ℤ)) (ht : t' = t - (r : ℤ) + 1) (x : S.E r s t),
    map r s' t' (S.d r s t s' t' hs ht x) = T.d r s t s' t' hs ht (map r s t x)
  map_proj : ∀ (r : ℕ) (s t : ℤ) (hr : 2 ≤ r)
    (x : LinearMap.ker (S.d r s t (s + (r : ℤ)) (t - (r : ℤ) + 1) rfl rfl)),
    map (r + 1) s t (S.proj r s t hr x) =
      T.proj r s t hr ⟨map r s t x.1, by
        rw [LinearMap.mem_ker, ← map_d r s t (s + (r : ℤ)) (t - (r : ℤ) + 1) rfl rfl x.1,
          LinearMap.mem_ker.mp x.2, map_zero]⟩

theorem main : ∀ (p k : ℕ) (hp : Fact p.Prime) (_ : p ≠ 2) (hk : 1 ≤ k) (S : WeightedSS p) (gen : S.E 2 (2 * (k : ℤ) + 1) (2 * (k : ℤ) * ((p - 1 : ℕ) : ℤ))) (y : S.E 2 (2 * (k : ℤ) * (p : ℤ) + 2) 0), HasWeight S 1 gen → HasWeight S 1 y → y ≠ 0 → toPage S.toFirstQuadrantSS (2 * (k : ℤ) * (p : ℤ) + 2) (2 * k * p + 2) (by nlinarith [hp.out.two_le]) y = 0 → (∀ (s t : ℤ), 0 < s → 0 < t → ∀ (x : S.E 2 s t), HasWeight S 1 x → x ≠ 0 → ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ ((a + b : ℕ) : ZMod (p - 1)) = 1 ∧ (a : ℤ) * (2 * (k : ℤ) + 1) ≤ s ∧ (b : ℤ) * (2 * (k : ℤ)) ≤ t ∧ ¬ (a = 2 ∧ s = 2 * (2 * (k : ℤ) + 1))) → (∀ (x : S.E 2 (2 * (k : ℤ) + 1) (2 * (k : ℤ) * ((p - 1 : ℕ) : ℤ))), HasWeight S 1 x → ∃ c : ZMod p, x = c • gen) → ∃ (a : (ZMod p)ˣ) (gen_r : S.E (2 * k * (p - 1) + 1) (2 * (k : ℤ) + 1) (2 * (k : ℤ) * ((p - 1 : ℕ) : ℤ))), SurvivesTo S.toFirstQuadrantSS (2 * (k : ℤ) + 1) (2 * (k : ℤ) * ((p - 1 : ℕ) : ℤ)) (2 * k * (p - 1) + 1) gen gen_r ∧ S.d (2 * k * (p - 1) + 1) (2 * (k : ℤ) + 1) (2 * (k : ℤ) * ((p - 1 : ℕ) : ℤ)) (2 * (k : ℤ) * (p : ℤ) + 2) 0 (by push_cast; rw [Nat.cast_sub hp.out.one_le]; ring) (by push_cast; ring) gen_r = (a : ZMod p) • toPage S.toFirstQuadrantSS (2 * (k : ℤ) * (p : ℤ) + 2) (2 * k * (p - 1) + 1) (by have h := Nat.mul_le_mul hk (Nat.le_sub_one_of_lt hp.out.one_lt); linarith) y ∧ ∀ (T : FirstQuadrantSS p) (φ : SSMorph S.toFirstQuadrantSS T), ∃ gen_r' : T.E (2 * k * (p - 1) + 1) (2 * (k : ℤ) + 1) (2 * (k : ℤ) * ((p - 1 : ℕ) : ℤ)), SurvivesTo T (2 * (k : ℤ) + 1) (2 * (k : ℤ) * ((p - 1 : ℕ) : ℤ)) (2 * k * (p - 1) + 1) (φ.map 2 _ _ gen) gen_r' ∧ T.d (2 * k * (p - 1) + 1) (2 * (k : ℤ) + 1) (2 * (k : ℤ) * ((p - 1 : ℕ) : ℤ)) (2 * (k : ℤ) * (p : ℤ) + 2) 0 (by push_cast; rw [Nat.cast_sub hp.out.one_le]; ring) (by push_cast; ring) gen_r' = (a : ZMod p) • toPage T (2 * (k : ℤ) * (p : ℤ) + 2) (2 * k * (p - 1) + 1) (by have h := Nat.mul_le_mul hk (Nat.le_sub_one_of_lt hp.out.one_lt); linarith) (φ.map 2 _ _ y) := by sorry

end OMA.S_mo_492477
