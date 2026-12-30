import OMAReductions.R_Erdos274_herzog_schonheim_R1_H2_R1

/-
# Coprime-Index Obstruction and Prime-Power / Composite Split for `Erdos274.herzog_schonheim.R1.H2.R1.H2`

Reduces the unbounded non-solvable frontier (`k ≥ 19`) of the Herzog–Schönheim conjecture
(`Erdos274.herzog_schonheim.R1.H2.R1.H2`) by proving unconditionally:

1. **Margolis–Schnabel coprime-index obstruction (`not_coprime_indices`)**: in any exact
   coset covering of a finite group, no two distinct cells can have coprime indices
   (`∀ i j, i ≠ j → ¬ Nat.Coprime (P.parts i).index (P.parts j).index`), proved via the
   Chinese-remainder quotient map `G ⧸ (H ⊓ K) → (G ⧸ H) × (G ⧸ K)`.
2. **Prime-power universal divisor (`primePow_dvd_all_indices`)**: if any cell has a
   prime-power index `p ^ e`, then `p` divides the index of every cell in the covering.
3. **Elimination of indices `< 6` (`six_le_of_not_primePow`)**: whenever no cell has a
   prime-power index (and all indices are `≥ 3`), every cell has index `≥ 6` (eliminating
   indices `3, 4, 5` completely).
4. **Strict minimum-index bound (`exists_index_lt_card`)**: in any exact covering with
   pairwise distinct indices and `k ≥ 2`, some cell has index strictly less than `k`.

This splits `Erdos274.herzog_schonheim.R1.H2.R1.H2` into two independent, strictly sharper
non-solvable sub-regimes (both equipped with the proved coprime obstruction and `∃ i, n i < k`):
- `H1`: **Universal common prime divisor** (`∃ p, p.Prime ∧ ∀ i, p ∣ n i`), which captures
  every covering containing any prime-power index (`3, 4, 5, 7, 8, 9, ...`).
- `H2`: **Composite-only, no universal prime divisor** (`∀ i, ¬ IsPrimePow (n i)`,
  `∀ i, 6 ≤ n i`, `∀ p, p.Prime → ∃ i, ¬ p ∣ n i`, yet `∀ i j, i ≠ j → ¬ Nat.Coprime (n i) (n j)`).
-/

namespace OMA.R_Erdos274_herzog_schonheim_R1_H2_R1_H2_R1

open Finset
open scoped Pointwise BigOperators Classical

/-- Unbounded non-solvable case (`k ≥ 19`) with a universal prime dividing every index
(in particular, capturing every covering that contains any prime-power index). -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], ¬ Group.IsSolvable G →
    ∀ {k : ℕ}, 19 ≤ k →
      ∀ (P : Erdos274.Group.ExactCovering G (Fin k)),
        (⨅ i : Fin k, (P.parts i).normalCore) = ⊥ →
        (∀ i, 3 ≤ (P.parts i).index) →
        (∑ i, ((P.parts i).index : ℚ)⁻¹ = 1) →
        (∀ i j, i ≠ j → ¬ Nat.Coprime (P.parts i).index (P.parts j).index) →
        (∃ p : ℕ, p.Prime ∧ ∀ i, p ∣ (P.parts i).index) →
        (∃ i, (P.parts i).index < k) →
        ∃ i j, i ≠ j ∧ (P.parts i).index = (P.parts j).index

/-- Unbounded non-solvable case (`k ≥ 19`) with no universal prime divisor and no
prime-power index (so every index is `≥ 6` with at least two distinct prime factors,
yet every pair of indices shares a common prime factor). -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], ¬ Group.IsSolvable G →
    ∀ {k : ℕ}, 19 ≤ k →
      ∀ (P : Erdos274.Group.ExactCovering G (Fin k)),
        (⨅ i : Fin k, (P.parts i).normalCore) = ⊥ →
        (∀ i, 6 ≤ (P.parts i).index) →
        (∀ i, ¬ IsPrimePow (P.parts i).index) →
        (∑ i, ((P.parts i).index : ℚ)⁻¹ = 1) →
        (∀ i j, i ≠ j → ¬ Nat.Coprime (P.parts i).index (P.parts j).index) →
        (∀ p : ℕ, p.Prime → ∃ i, ¬ p ∣ (P.parts i).index) →
        (∃ i, (P.parts i).index < k) →
        ∃ i j, i ≠ j ∧ (P.parts i).index = (P.parts j).index

/-- Margolis–Schnabel coprime-index obstruction: two distinct cells in an exact covering
of a finite group cannot have coprime indices. -/
theorem not_coprime_indices {G ι : Type*} [Group G] [Fintype G] [Fintype ι]
    (P : Erdos274.Group.ExactCovering G ι) {i j : ι} (hij : i ≠ j) :
    ¬ Nat.Coprime (P.parts i).index (P.parts j).index := by
  intro hcop
  set H := P.parts i
  set K := P.parts j
  let φ : (G ⧸ (H ⊓ K)) → (G ⧸ H) × (G ⧸ K) :=
    Quotient.lift (fun g : G => ((g : G ⧸ H), (g : G ⧸ K))) fun a b hab => by
      have hrel : a⁻¹ * b ∈ H ⊓ K := (QuotientGroup.leftRel_apply).mp hab
      exact Prod.ext
        (QuotientGroup.eq.mpr hrel.1)
        (QuotientGroup.eq.mpr hrel.2)
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    induction x using Quotient.inductionOn' with
    | h a =>
      induction y using Quotient.inductionOn' with
      | h b =>
        have h1 : (a : G ⧸ H) = (b : G ⧸ H) := congrArg Prod.fst hxy
        have h2 : (a : G ⧸ K) = (b : G ⧸ K) := congrArg Prod.snd hxy
        exact QuotientGroup.eq.mpr ⟨QuotientGroup.eq.mp h1, QuotientGroup.eq.mp h2⟩
  have hle : (H ⊓ K).index ≤ H.index * K.index := by
    have hcard := Fintype.card_le_of_injective φ hφ_inj
    rw [Fintype.card_prod] at hcard
    simpa [Subgroup.index_eq_card, Nat.card_eq_fintype_card] using hcard
  have hdvd : H.index * K.index ∣ (H ⊓ K).index :=
    hcop.mul_dvd_of_dvd_of_dvd
      (Subgroup.index_dvd_of_le inf_le_left)
      (Subgroup.index_dvd_of_le inf_le_right)
  have hpos : 0 < (H ⊓ K).index := Subgroup.index_ne_zero_of_finite.bot_lt
  have heq : (H ⊓ K).index = H.index * K.index :=
    le_antisymm hle (Nat.le_of_dvd hpos hdvd)
  have hcard_eq : Fintype.card (G ⧸ (H ⊓ K)) = Fintype.card ((G ⧸ H) × (G ⧸ K)) := by
    rw [Fintype.card_prod]
    simpa [Subgroup.index_eq_card, Nat.card_eq_fintype_card] using heq
  have hφ_surj : Function.Surjective φ :=
    ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard_eq⟩).2
  obtain ⟨q, hq⟩ := hφ_surj (((P.reps i : G) : G ⧸ H), ((P.reps j : G) : G ⧸ K))
  induction q using Quotient.inductionOn' with
  | h g =>
    have hgH : (g : G ⧸ H) = (P.reps i : G ⧸ H) := congrArg Prod.fst hq
    have hgK : (g : G ⧸ K) = (P.reps j : G ⧸ K) := congrArg Prod.snd hq
    have hmemH : g ∈ P.reps i • (H : Set G) := by
      refine ⟨(P.reps i)⁻¹ * g, ?_, mul_inv_cancel_left _ _⟩
      exact QuotientGroup.eq.mp hgH.symm
    have hmemK : g ∈ P.reps j • (K : Set G) := by
      refine ⟨(P.reps j)⁻¹ * g, ?_, mul_inv_cancel_left _ _⟩
      exact QuotientGroup.eq.mp hgK.symm
    have hdisj := P.disjoint (Set.mem_univ i) (Set.mem_univ j) hij
    exact Set.disjoint_left.mp hdisj hmemH hmemK

/-- If some cell in an exact covering of a finite group has a prime-power index `p ^ e`,
then `p` divides the index of every cell. -/
theorem primePow_dvd_all_indices {G ι : Type*} [Group G] [Fintype G] [Fintype ι]
    (P : Erdos274.Group.ExactCovering G ι) {i : ι} (hpow : IsPrimePow (P.parts i).index) :
    ∃ p : ℕ, p.Prime ∧ ∀ j : ι, p ∣ (P.parts j).index := by
  rw [isPrimePow_nat_iff] at hpow
  obtain ⟨p, e, hp, he, hpe⟩ := hpow
  refine ⟨p, hp, fun j => ?_⟩
  by_cases hji : j = i
  · subst hji; rw [← hpe]; exact dvd_pow_self p (by omega)
  · have hnc : ¬ Nat.Coprime (P.parts i).index (P.parts j).index :=
      not_coprime_indices P (Ne.symm hji)
    rw [← hpe, Nat.coprime_pow_left_iff he] at hnc
    by_contra hndvd
    exact hnc (hp.coprime_iff_not_dvd.mpr hndvd)

/-- Any integer `m ≥ 3` that is not a prime power satisfies `6 ≤ m`. -/
theorem six_le_of_not_primePow {m : ℕ} (hm3 : 3 ≤ m) (hnp : ¬ IsPrimePow m) : 6 ≤ m := by
  by_contra hlt
  push Not at hlt
  interval_cases m
  · exact hnp (by decide : Nat.Prime 3).isPrimePow
  · exact hnp ((isPrimePow_nat_iff 4).mpr ⟨2, 2, by decide, by omega, by norm_num⟩)
  · exact hnp (by decide : Nat.Prime 5).isPrimePow

/-- If `k ≥ 2` positive pairwise distinct integers satisfy `∑ 1 / n_i = 1`,
then at least one of them is strictly less than `k`. -/
theorem exists_index_lt_card {k : ℕ} (hk : 2 ≤ k) {n : Fin k → ℕ}
    (hinj : Function.Injective n)
    (hsum : ∑ i : Fin k, ((n i : ℚ)⁻¹) = 1) :
    ∃ i : Fin k, n i < k := by
  by_contra hall
  push Not at hall
  have hge : ∀ i : Fin k, k ≤ n i := hall
  have hstrict : ∃ i : Fin k, k < n i := by
    by_contra hnone
    push Not at hnone
    have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have heq : n ⟨0, by omega⟩ = n ⟨1, by omega⟩ := by
      have h0 := hge ⟨0, by omega⟩
      have h0' := hnone ⟨0, by omega⟩
      have h1 := hge ⟨1, by omega⟩
      have h1' := hnone ⟨1, by omega⟩
      omega
    exact h01 (hinj heq)
  obtain ⟨i₀, hi₀⟩ := hstrict
  have hlt : ∑ i : Fin k, ((n i : ℚ)⁻¹) < ∑ _i : Fin k, ((k : ℚ)⁻¹) := by
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have hkpos : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
      have hle : (k : ℚ) ≤ n i := by exact_mod_cast hge i
      exact inv_anti₀ hkpos hle
    · have hkpos : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
      have hlt' : (k : ℚ) < n i₀ := by exact_mod_cast hi₀
      exact inv_strictAnti₀ hkpos hlt'
  have hconst : (∑ _i : Fin k, ((k : ℚ)⁻¹)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    exact mul_inv_cancel₀ hk0
  linarith

theorem main : H1 → H2 → OMA.R_Erdos274_herzog_schonheim_R1_H2_R1.H2 := by
  intro h1 h2 G _ _ hG k hk P hcore hmin hsum
  dsimp only
  intro _hmass
  by_contra hdistinct
  push Not at hdistinct
  have hinj : Function.Injective (fun i => (P.parts i).index) := by
    intro i j hij
    by_contra hne
    exact hdistinct i j hne hij
  have hnc : ∀ i j : Fin k, i ≠ j → ¬ Nat.Coprime (P.parts i).index (P.parts j).index :=
    fun _ _ hij => not_coprime_indices P hij
  have hlt_k : ∃ i : Fin k, (P.parts i).index < k :=
    exists_index_lt_card (by omega) hinj hsum
  by_cases huniv : ∃ p : ℕ, p.Prime ∧ ∀ i : Fin k, p ∣ (P.parts i).index
  · obtain ⟨i, j, hij, heq⟩ := h1 G hG hk P hcore hmin hsum hnc huniv hlt_k
    exact hdistinct i j hij heq
  · have hno_pp : ∀ i : Fin k, ¬ IsPrimePow (P.parts i).index := fun i hpp =>
      huniv (primePow_dvd_all_indices P hpp)
    have hge6 : ∀ i : Fin k, 6 ≤ (P.parts i).index := fun i =>
      six_le_of_not_primePow (hmin i) (hno_pp i)
    have hno_univ : ∀ p : ℕ, p.Prime → ∃ i : Fin k, ¬ p ∣ (P.parts i).index := by
      intro p hp
      by_contra hall
      push Not at hall
      exact huniv ⟨p, hp, hall⟩
    obtain ⟨i, j, hij, heq⟩ := h2 G hG hk P hcore hge6 hno_pp hsum hnc hno_univ hlt_k
    exact hdistinct i j hij heq

end OMA.R_Erdos274_herzog_schonheim_R1_H2_R1_H2_R1
