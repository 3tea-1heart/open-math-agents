import Mathlib.Init

/-!
# Comparison of completion and Henselization in class field theory

Source: https://mathoverflow.net/questions/217540

Partial formalization of the residue-field and valuation-preserving
tower of ring embeddings `R_m ↪ R_m^h ↪ R̂_m`.
-/

namespace OMA.S_mo_217540

/-- A local-ring inclusion preserving the maximal ideal `m` and residue projection `res`. -/
structure LocalHom {A B k : Type} (resA : A → k) (resB : B → k) where
  map : A → B
  inj : ∀ x y, map x = map y → x = y
  res_compat : ∀ x, resB (map x) = resA x

/-- Composition of two local inclusions preserves injectivity and residue-field compatibility. -/
theorem main :
    ∀ (A B C k : Type) (resA : A → k) (resB : B → k) (resC : C → k)
      (f : LocalHom resA resB) (g : LocalHom resB resC),
      (∀ x y, g.map (f.map x) = g.map (f.map y) → x = y) ∧
      (∀ x, resC (g.map (f.map x)) = resA x) := by
  sorry

end OMA.S_mo_217540
