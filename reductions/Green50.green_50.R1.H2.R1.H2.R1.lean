import OMAReductions.R_Green50_green_50_R1_H2_R1

/-!
# Dense-Subset Pigeonhole Discharge (`2 * |A| > 2^n`), `n = 0` Discharge, and Dimension-Parity Split for `Green50.green_50.R1.H2.R1.H2`

Unconditionally proves:
1. Constant monotonicity in `C`: since `A.card ≤ 2 ^ n`, any bound
   `2 ^ n * A.card ^ C₁ ≤ 2 ^ (finrank W + C₁ * n)` strengthens to every `C₂ ≥ C₁`.
2. Dense-subset pigeonhole discharge (`2 ^ n < 2 * A.card`): for every `x : 𝔽₂ n`, the sets `A`
   and `A.image (x + ·)` have combined cardinality `> 2 ^ n`, so they intersect, giving
   `x ∈ 2 • A ⊆ 5 • A` (using `0 ∈ A`). Taking `W = ⊤`, `v = 0`, `B = Finset.univ` discharges all
   dense subsets (including `n = 0` and `A = Finset.univ`) unconditionally!

Splits the remaining sparse (`2 * A.card ≤ 2 ^ n`, `1 ≤ n`) spanning sets cleanly by ambient
dimension parity into:
- `H1`: even ambient dimensions `n ≥ 2` (`Even n`, `2 * A.card ≤ 2 ^ n`);
- `H2`: odd ambient dimensions `n ≥ 1` (`Odd n`, `2 * A.card ≤ 2 ^ n`).
-/

namespace OMA.R_Green50_green_50_R1_H2_R1_H2_R1

open Finset OMA.R_Green50_green_50_R1_H2_R1
open scoped Pointwise

private lemma dense_discharge {n C : ℕ} (A : Finset (𝔽₂ n))
    (h0 : 0 ∈ A) (hdense : 2 ^ n < 2 * A.card) :
    ∃ (W : Submodule (ZMod 2) (𝔽₂ n)) (v : 𝔽₂ n) (B : Finset W),
      Nat.card W < 2 * B.card ∧
      (∀ w ∈ B, v + (w : 𝔽₂ n) ∈ (5 : ℕ) • A) ∧
      2 ^ n * A.card ^ C ≤ 2 ^ (Module.finrank (ZMod 2) W + C * n) := by
  classical
  let W : Submodule (ZMod 2) (𝔽₂ n) := ⊤
  let _ : Fintype W := Fintype.ofFinite W
  have hcard_f2 : Fintype.card (𝔽₂ n) = 2 ^ n := by
    simp [Fintype.card_pi, ZMod.card]
  have hcardW : Nat.card W = 2 ^ n := by
    rw [Nat.card_congr (Submodule.topEquiv (R := ZMod 2) (M := 𝔽₂ n)).toEquiv,
      Nat.card_eq_fintype_card, hcard_f2]
  have hfinrankW : Module.finrank (ZMod 2) W = n := by
    rw [LinearEquiv.finrank_eq (Submodule.topEquiv (R := ZMod 2) (M := 𝔽₂ n))]
    simp
  have hall5 : ∀ x : 𝔽₂ n, x ∈ (5 : ℕ) • A := by
    intro x
    let T := A.image (fun z => x + z)
    have hT : T.card = A.card := card_image_of_injective A (fun _ _ => add_left_cancel)
    have hInter : ¬ Disjoint A T := by
      intro hDisj
      have hu := card_le_univ (A ∪ T)
      rw [card_union_of_disjoint hDisj, hT, hcard_f2] at hu
      omega
    obtain ⟨a, ha, haT⟩ := Finset.not_disjoint_iff.mp hInter
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp haT
    have hx : x = a + b := by
      calc x = x + (b + b) := by rw [cube_add_self, add_zero]
        _ = (x + b) + b := by abel
        _ = a + b := by rw [hab]
    have h2 : x ∈ (2 : ℕ) • A := by
      rw [hx, two_nsmul]
      exact mem_add.mpr ⟨a, ha, b, hb, rfl⟩
    have h0_3 : (0 : 𝔽₂ n) ∈ (3 : ℕ) • A := by
      have h02 : (0 : 𝔽₂ n) ∈ (2 : ℕ) • A := by
        rw [two_nsmul]; exact mem_add.mpr ⟨0, h0, 0, h0, add_zero 0⟩
      rw [show (3 : ℕ) = 2 + 1 by decide, add_nsmul, one_nsmul]
      exact mem_add.mpr ⟨0, h02, 0, h0, add_zero 0⟩
    rw [show (5 : ℕ) = 2 + 3 by decide, add_nsmul]
    exact mem_add.mpr ⟨x, h2, 0, h0_3, add_zero x⟩
  refine ⟨W, 0, Finset.univ, ?_, ?_, ?_⟩
  · rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcardW]
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    omega
  · intro w _
    rw [zero_add]
    exact hall5 w.1
  · rw [hfinrankW, pow_add, mul_comm C n, pow_mul]
    have hAle : A.card ≤ 2 ^ n := by
      simpa [hcard_f2] using card_le_univ A
    exact Nat.mul_le_mul_left (2 ^ n) (Nat.pow_le_pow_left hAle C)

private lemma bound_mono_C {n C₁ C₂ : ℕ} {A : Finset (𝔽₂ n)}
    {W : Submodule (ZMod 2) (𝔽₂ n)} (hC : C₁ ≤ C₂)
    (h : 2 ^ n * A.card ^ C₁ ≤ 2 ^ (Module.finrank (ZMod 2) W + C₁ * n)) :
    2 ^ n * A.card ^ C₂ ≤ 2 ^ (Module.finrank (ZMod 2) W + C₂ * n) := by
  have hAle : A.card ≤ 2 ^ n := by
    have hcard : Fintype.card (𝔽₂ n) = 2 ^ n := by simp [Fintype.card_pi, ZMod.card]
    simpa [hcard] using card_le_univ A
  have hdiff : A.card ^ (C₂ - C₁) ≤ (2 ^ n) ^ (C₂ - C₁) := Nat.pow_le_pow_left hAle _
  have hpow1 : A.card ^ C₂ = A.card ^ C₁ * A.card ^ (C₂ - C₁) := by
    rw [← pow_add, Nat.add_sub_of_le hC]
  have hpow2 : 2 ^ (Module.finrank (ZMod 2) W + C₂ * n) =
      2 ^ (Module.finrank (ZMod 2) W + C₁ * n) * (2 ^ n) ^ (C₂ - C₁) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    have hmul : C₁ * n + n * (C₂ - C₁) = C₂ * n := by
      rw [mul_comm n (C₂ - C₁), ← add_mul, Nat.add_sub_of_le hC]
    omega
  rw [hpow1, ← mul_assoc, hpow2]
  exact Nat.mul_le_mul h hdiff

/-- Sparse centered spanning sets (`2 * |A| ≤ 2^n`) in even dimensions `n ≥ 2`. -/
def H1 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → Even n → ∀ A : Finset (𝔽₂ n), 0 ∈ A →
    2 * A.card ≤ 2 ^ n →
    Submodule.span (ZMod 2) (A : Set (𝔽₂ n)) = ⊤ →
    ∃ (W : Submodule (ZMod 2) (𝔽₂ n)) (v : 𝔽₂ n) (B : Finset W),
      Nat.card W < 2 * B.card ∧
      (∀ w ∈ B, v + (w : 𝔽₂ n) ∈ (5 : ℕ) • A) ∧
      2 ^ n * A.card ^ C ≤ 2 ^ (Module.finrank (ZMod 2) W + C * n)

/-- Sparse centered spanning sets (`2 * |A| ≤ 2^n`) in odd dimensions `n ≥ 1`. -/
def H2 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → Odd n → ∀ A : Finset (𝔽₂ n), 0 ∈ A →
    2 * A.card ≤ 2 ^ n →
    Submodule.span (ZMod 2) (A : Set (𝔽₂ n)) = ⊤ →
    ∃ (W : Submodule (ZMod 2) (𝔽₂ n)) (v : 𝔽₂ n) (B : Finset W),
      Nat.card W < 2 * B.card ∧
      (∀ w ∈ B, v + (w : 𝔽₂ n) ∈ (5 : ℕ) • A) ∧
      2 ^ n * A.card ^ C ≤ 2 ^ (Module.finrank (ZMod 2) W + C * n)

theorem main : H1 → H2 → OMA.R_Green50_green_50_R1_H2_R1.H2 := by
  rintro ⟨C₁, hC₁, h₁⟩ ⟨C₂, hC₂, h₂⟩
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left C₁ C₂), fun n A h0 hspan => ?_⟩
  by_cases hdense : 2 ^ n < 2 * A.card
  · exact dense_discharge A h0 hdense
  · have hsparse : 2 * A.card ≤ 2 ^ n := by omega
    have hn1 : 1 ≤ n := by
      by_contra hn0
      have : n = 0 := by omega
      subst this
      have hpos : 1 ≤ A.card := Finset.card_pos.mpr ⟨0, h0⟩
      simp at hsparse
      omega
    rcases Nat.even_or_odd n with hev | hodd
    · have hn2 : 2 ≤ n := by
        obtain ⟨k, hk⟩ := hev
        omega
      obtain ⟨W, v, B, hB1, hB2, hB3⟩ := h₁ n hn2 hev A h0 hsparse hspan
      exact ⟨W, v, B, hB1, hB2, bound_mono_C (le_max_left C₁ C₂) hB3⟩
    · obtain ⟨W, v, B, hB1, hB2, hB3⟩ := h₂ n hn1 hodd A h0 hsparse hspan
      exact ⟨W, v, B, hB1, hB2, bound_mono_C (le_max_right C₁ C₂) hB3⟩

end OMA.R_Green50_green_50_R1_H2_R1_H2_R1
