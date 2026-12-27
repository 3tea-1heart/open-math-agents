import OMAReductions.R_mo_296422_R1

/-!
# Elimination of Exponent `p = 2` in mo-296422.R1.H2

Every group of exponent `2` is abelian, whereas `OMA.R_mo_296422_R1.tarski_special_case` proves
that no infinite group of prime exponent `p` whose nontrivial proper subgroups all have order `p`
can be commutative. Thus any prime-exponent Tarski monster satisfies `3 ≤ p`.
-/

namespace OMA.R_mo_296422_R1_H2_R1

/-- Impossibility of an infinite Tarski monster of exponent `2`. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G], Infinite G → (∀ g : G, g ^ 2 = 1) →
    ¬ ∀ H : Subgroup G, H ≠ ⊤ → H ≠ ⊥ → Nat.card H = 2

/-- Existence of a prime-exponent Tarski monster restricted to odd primes `3 ≤ p`. -/
def H2 : Prop :=
  ∃ (p : ℕ) (G : Type) (_ : Group G), 3 ≤ p ∧ p.Prime ∧ Infinite G ∧
    (∀ g : G, g ^ p = 1) ∧
    ∀ H : Subgroup G, H ≠ ⊤ → H ≠ ⊥ → Nat.card H = 2 ∨ Nat.card H = p

theorem main : H1 → H2 → OMA.R_mo_296422_R1.H2 := by
  intro _ ⟨p, G, inst, hp3, hp, hinf, hexp, hcard⟩
  refine @Exists.intro ℕ _ p (@Exists.intro Type _ G (@Exists.intro (Group G) _ inst ?_))
  let _ : Group G := inst
  refine ⟨hp, hinf, hexp, fun H htop hbot => ?_⟩
  rcases hcard H htop hbot with hc2 | hcp
  · exfalso
    have hfin : Finite H := Nat.finite_of_card_ne_zero (by omega)
    let ft : Fintype H := @Fintype.ofFinite H hfin
    have hcard_ft : @Fintype.card H ft = 2 := by
      have := @Nat.card_eq_fintype_card H ft
      omega
    have hnt : Nontrivial H := (@Fintype.one_lt_card_iff_nontrivial H ft).mp (by omega)
    obtain ⟨⟨x, hxH⟩, hx1⟩ : ∃ x : H, x ≠ 1 := @exists_ne H hnt 1
    have hpow2 : (⟨x, hxH⟩ : H) ^ 2 = 1 := by
      rw [← hcard_ft]
      exact @pow_card_eq_one H _ ft ⟨x, hxH⟩
    have hx2 : x ^ 2 = 1 := congrArg Subtype.val hpow2
    have hxp : x ^ p = 1 := hexp x
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
    have hx_eq1 : x = 1 := by
      calc x = 1 ^ k * x := by simp
        _ = (x ^ 2) ^ k * x := by rw [hx2]
        _ = x ^ (2 * k + 1) := by rw [← pow_mul, pow_succ]
        _ = x ^ p := by rw [hk]
        _ = 1 := hxp
    exact hx1 (Subtype.ext hx_eq1)
  · exact hcp

end OMA.R_mo_296422_R1_H2_R1
