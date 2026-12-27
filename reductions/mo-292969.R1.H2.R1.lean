import OMAReductions.R_mo_292969_R1

/-! Alternating syllables modulo the full twist. -/

-- Credit: @qixingyiguan
-- Total exponent construction adapted from @perturbedmuffin in mo-292969.R1.

namespace OMA.R_mo_292969_R1_H2_R1

open OMA.S_mo_292969

/-- Existence only, in the fixed source. Zero represents the half twist,
one and two represent the two proper positive powers of st modulo the full twist. -/
def H1 : Prop :=
  let s := generator (⊤ : SimpleGraph (Fin 2)) 0
  let t := generator (⊤ : SimpleGraph (Fin 2)) 1
  let L (i : Fin 3) := if i = 0 then s * t * s else (s * t) ^ i.val
  ∀ g : ThreeStrandBraid, ∃ (l : List (Fin 3)) (m : ℤ),
    l.IsChain (fun i j => (i = 0 ∧ j ≠ 0) ∨ (i ≠ 0 ∧ j = 0)) ∧
    g = (l.map L).prod * ((s * t) ^ 3) ^ m

/-- Local ping-pong inclusions inside the ambient Artin group. The sets may overlap
but each must avoid the cyclic subgroup of full twists. -/
def H2 : Prop :=
  ∀ (ι : Type) (A : SimpleGraph ι) (i j : ι) (x y : ArtinGroup A),
    let a := x * generator A i * x⁻¹
    let b := y * generator A j * y⁻¹
    let L (p : Fin 3) := if p = 0 then a * b * a else (a * b) ^ p.val
    ¬ Commute a b → a * b * a = b * a * b →
    ∃ D : Fin 3 → Set (ArtinGroup A),
      (∀ p, L p ∈ D p) ∧
      (∀ p q, ((p = 0 ∧ q ≠ 0) ∨ (p ≠ 0 ∧ q = 0)) →
        ∀ h ∈ D q, L p * h ∈ D p) ∧
      ∀ p (m : ℤ), ((a * b) ^ 3) ^ m ∉ D p

private theorem track {G H : Type} [Group G] [Group H] (φ : G →* H)
    (L : Fin 3 → G) (W : Fin 3 → H) (D : Fin 3 → Set H)
    (letter : ∀ p, φ (L p) = W p) (seed : ∀ p, W p ∈ D p)
    (step : ∀ p q, ((p = 0 ∧ q ≠ 0) ∨ (p ≠ 0 ∧ q = 0)) →
      ∀ h ∈ D q, W p * h ∈ D p)
    (p : Fin 3) (l : List (Fin 3))
    (chain : (p :: l).IsChain (fun i j => (i = 0 ∧ j ≠ 0) ∨ (i ≠ 0 ∧ j = 0))) :
    φ (((p :: l).map L).prod) ∈ D p := by
  induction l generalizing p with
  | nil => simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, letter] using seed p
  | cons q l ih =>
    obtain ⟨adj, rest⟩ := List.isChain_cons_cons.mp chain
    rw [List.map_cons, List.prod_cons, map_mul, letter]
    exact step p q adj _ (ih q rest)

private theorem exponent {ι : Type} (A : SimpleGraph ι) :
    ∃ σ : ArtinGroup A →* Multiplicative ℤ,
      ∀ i, σ (generator A i) = Multiplicative.ofAdd 1 := by
  have rels : ∀ r ∈ relators A,
      FreeGroup.lift (fun _ : ι => Multiplicative.ofAdd (1 : ℤ)) r = 1 := by
    rintro r ⟨i, j, _, h | h⟩ <;> rcases h with ⟨_, rfl⟩ <;>
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_cancel]
  exact ⟨PresentedGroup.toGroup rels, fun _ => PresentedGroup.toGroup.of rels⟩

theorem main : H1 → H2 → OMA.R_mo_292969_R1.H2 := by
  intro normal domains ι A i j x y
  dsimp only
  intro nc braid φ h0 h1
  let s := generator (⊤ : SimpleGraph (Fin 2)) 0
  let t := generator (⊤ : SimpleGraph (Fin 2)) 1
  let a := x * generator A i * x⁻¹
  let b := y * generator A j * y⁻¹
  let L (p : Fin 3) := if p = 0 then s * t * s else (s * t) ^ p.val
  let W (p : Fin 3) := if p = 0 then a * b * a else (a * b) ^ p.val
  have hs : φ s = a := h0
  have ht : φ t = b := h1
  have letter (p) : φ (L p) = W p := by simp [L, W, apply_ite φ, hs, ht]
  obtain ⟨D, seed, step, avoid⟩ := domains ι A i j x y nc braid
  apply (injective_iff_map_eq_one φ).2
  intro g hg
  obtain ⟨l, m, chain, form⟩ := normal g
  change g = (l.map L).prod * ((s * t) ^ 3) ^ m at form
  rw [form, map_mul, map_zpow, map_pow, map_mul, hs, ht] at hg
  cases l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, map_one, one_mul] at hg
    obtain ⟨σ, hσ⟩ := exponent A
    have ha : σ a = Multiplicative.ofAdd 1 := by simp [a, hσ]
    have hb : σ b = Multiplicative.ofAdd 1 := by simp [b, hσ]
    have eq := congrArg (fun u => (σ u).toAdd) hg
    have hz : m = 0 := by
      simp only [map_zpow, map_pow, map_mul, ha, hb, map_one, toAdd_zpow, toAdd_pow,
        toAdd_mul, toAdd_ofAdd, toAdd_one, zsmul_eq_mul, nsmul_eq_mul] at eq
      have hm : m * 6 = 0 := eq
      exact (mul_eq_zero.mp hm).resolve_right (by decide)
    simp [form, hz]
  | cons p l =>
    have inD := track φ L W D letter seed step p l chain
    rw [eq_inv_of_mul_eq_one_left hg, ← zpow_neg] at inD
    exact (avoid p (-m) inD).elim

end OMA.R_mo_292969_R1_H2_R1

