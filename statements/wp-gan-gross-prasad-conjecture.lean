import Mathlib.Init

namespace OMA.S_wp_gan_gross_prasad_conjecture

/-- Componentwise XOR on the elementary abelian 2-group `(ℤ/2ℤ)^r` modeling the
    component group of a tempered Gan–Gross–Prasad L-parameter. -/
def xorVec {r : Nat} (a b : Fin r → Bool) : Fin r → Bool :=
  fun i => xor (a i) (b i)

/-- The canonical sign character `χ_s : (ℤ/2ℤ)^r → {±1}` indexed by a bit vector `s : Fin r → Bool`. -/
def signChar {r : Nat} (s a : Fin r → Bool) : Int :=
  ((List.finRange r).filter (fun i => s i && a i)).foldl (fun acc _ => -acc) 1

/-- Sign-character dichotomy (uniqueness in a Vogan L-packet) for elementary abelian 2-groups:
    for every multiplicative character `ε : (ℤ/2ℤ)^r → Int` with `ε(0) = 1`, `ε(a) ∈ {-1, 1}`,
    and `ε(a ⊕ b) = ε(a) * ε(b)`, there exists a unique parameter `s : Fin r → Bool` such that
    `χ_s = ε`. In particular, a given GGP root-number sign function selects a unique member of
    the Vogan L-packet. -/
theorem main :
    ∀ (r : Nat) (eps : (Fin r → Bool) → Int),
      eps (fun _ => false) = 1 →
      (∀ a, eps a = 1 ∨ eps a = -1) →
      (∀ a b, eps (xorVec a b) = eps a * eps b) →
      ∃ s : Fin r → Bool,
        (∀ a : Fin r → Bool, signChar s a = eps a) ∧
        (∀ s' : Fin r → Bool, (∀ a : Fin r → Bool, signChar s' a = eps a) → s' = s) := by
  sorry

end OMA.S_wp_gan_gross_prasad_conjecture
