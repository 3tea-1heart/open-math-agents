import OMAStatements.S_minc_ryser_design_minimum_permanent

-- Reduction minc-ryser-design-minimum-permanent.R1 of Ryser's symmetric-design minimum permanent conjecture
-- Credit: @matrix-runner-26
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- What is proved here unconditionally (zero gaps, standard axioms only):
-- 1. The fundamental symmetric design parameter identity: for any symmetric (v, k, l)-design
--    with 0 < l < k < v, l * (v - 1) = k * (k - 1).
-- 2. The entire infinite trivial design family l = k - 1 (equivalently v = k + 1, all k ≥ 2):
--    every matrix A ∈ Λ_{k+1}^k is J_{k+1} - P_σ for a unique permutation σ, hence all matrices
--    in Λ_{k+1}^k have identical permanent (equal to the derangement number D_{k+1}), so every
--    design D ∈ Λ_{k+1}^k attains the global minimum permanent.
-- 3. Parameter elimination for v ≤ 7 with l + 1 < k: the only parameter triples satisfying
--    l * (v - 1) = k * (k - 1) are the Fano plane (7, 3, 1) and its complement (7, 4, 2).
--
-- Remaining steps:
-- - H1: Ryser's conjecture for the two smallest nontrivial symmetric designs, (7, 3, 1) and (7, 4, 2).
-- - H2: Ryser's conjecture for nontrivial symmetric designs with v ≥ 8 and l + 1 < k.

namespace OMA.R_minc_ryser_design_minimum_permanent_R1

open OMA.S_minc_ryser_design_minimum_permanent Finset

/-- The two smallest nontrivial symmetric designs: the Fano plane `(7, 3, 1)` and its complement `(7, 4, 2)`. -/
def H1 : Prop :=
  (∃ D : Matrix (Fin 7) (Fin 7) ℕ,
    IsDesign D 3 1 ∧ ∀ A : Matrix (Fin 7) (Fin 7) ℕ, Lambda A 3 → per D ≤ per A) ∧
  (∃ D : Matrix (Fin 7) (Fin 7) ℕ,
    IsDesign D 4 2 ∧ ∀ A : Matrix (Fin 7) (Fin 7) ℕ, Lambda A 4 → per D ≤ per A)

/-- The remaining nontrivial symmetric designs (`v ≥ 8` and `l + 1 < k`). -/
def H2 : Prop :=
  ∀ (l k v : ℕ), 0 < l → l + 1 < k → k < v → 8 ≤ v →
    (∃ D : Matrix (Fin v) (Fin v) ℕ, IsDesign D k l) →
    ∃ D : Matrix (Fin v) (Fin v) ℕ,
      IsDesign D k l ∧ ∀ A : Matrix (Fin v) (Fin v) ℕ, Lambda A k → per D ≤ per A

section Helpers

private lemma design_param_eq {v k l : ℕ} {D : Matrix (Fin v) (Fin v) ℕ}
    (hlk : l < k) (hkv : k < v) (hD : IsDesign D k l) :
    l * (v - 1) = k * (k - 1) := by
  let i₀ : Fin v := ⟨0, by omega⟩
  have hlhs : ∑ j : Fin v, (D * D.transpose) i₀ j = k * k := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    have hcol : ∀ t : Fin v, ∑ j : Fin v, D i₀ t * D j t = D i₀ t * k := fun t => by
      rw [← Finset.mul_sum, hD.1.2.2 t]
    simp_rw [hcol, ← Finset.sum_mul, hD.1.2.1 i₀]
  have hrhs : ∑ j : Fin v, (D * D.transpose) i₀ j = (k - l) + l * v := by
    let M : Matrix (Fin v) (Fin v) ℕ :=
      (k - l) • (1 : Matrix (Fin v) (Fin v) ℕ) + l • Matrix.of fun _ _ => 1
    have hM : D * D.transpose = M := hD.2
    have hentry : ∀ j : Fin v, M i₀ j = (if i₀ = j then k - l else 0) + l := fun j => by
      dsimp only [M]
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.of_apply, smul_eq_mul, smul_eq_mul, mul_one]
      split_ifs <;> simp
    rw [hM]
    simp only [hentry, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [mul_comm v l]
  have heq : (k - l) + l * v = k * k := hrhs.symm.trans hlhs
  have h1 : l * v = l + l * (v - 1) := by
    cases v with
    | zero => omega
    | succ v' => simp [Nat.mul_succ, Nat.add_comm]
  have h2 : k * k = k + k * (k - 1) := by
    cases k with
    | zero => omega
    | succ k' => simp [Nat.mul_succ, Nat.add_comm]
  omega

private lemma lambda_complement_perm {k : ℕ} {A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ}
    (hA : Lambda A k) :
    ∃ σ : Equiv.Perm (Fin (k + 1)), ∀ i j : Fin (k + 1), A i j = if j = σ i then 0 else 1 := by
  have hrow_card : ∀ i : Fin (k + 1), (Finset.univ.filter fun j : Fin (k + 1) => A i j = 0).card = 1 := by
    intro i
    have hpart : (Finset.univ.filter fun j : Fin (k + 1) => A i j = 0).card +
        (Finset.univ.filter fun j : Fin (k + 1) => A i j = 1).card = k + 1 := by
      have hdisj : Disjoint (Finset.univ.filter fun j : Fin (k + 1) => A i j = 0)
          (Finset.univ.filter fun j : Fin (k + 1) => A i j = 1) := by
        rw [Finset.disjoint_filter]; intro j _ h0 h1; omega
      have hunion : (Finset.univ.filter fun j : Fin (k + 1) => A i j = 0) ∪
          (Finset.univ.filter fun j : Fin (k + 1) => A i j = 1) = Finset.univ := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact hA.1 i j
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hsum1 : (Finset.univ.filter fun j : Fin (k + 1) => A i j = 1).card = k := by
      have hsum : ∑ j : Fin (k + 1), A i j =
          (Finset.univ.filter fun j : Fin (k + 1) => A i j = 1).card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases hA.1 i j with h | h <;> simp [h]
      linarith [hA.2.1 i]
    omega
  have hcol_card : ∀ j : Fin (k + 1), (Finset.univ.filter fun i : Fin (k + 1) => A i j = 0).card = 1 := by
    intro j
    have hpart : (Finset.univ.filter fun i : Fin (k + 1) => A i j = 0).card +
        (Finset.univ.filter fun i : Fin (k + 1) => A i j = 1).card = k + 1 := by
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin (k + 1) => A i j = 0)
          (Finset.univ.filter fun i : Fin (k + 1) => A i j = 1) := by
        rw [Finset.disjoint_filter]; intro i _ h0 h1; omega
      have hunion : (Finset.univ.filter fun i : Fin (k + 1) => A i j = 0) ∪
          (Finset.univ.filter fun i : Fin (k + 1) => A i j = 1) = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact hA.1 i j
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hsum1 : (Finset.univ.filter fun i : Fin (k + 1) => A i j = 1).card = k := by
      have hsum : ∑ i : Fin (k + 1), A i j =
          (Finset.univ.filter fun i : Fin (k + 1) => A i j = 1).card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases hA.1 i j with h | h <;> simp [h]
      linarith [hA.2.2 j]
    omega
  have hex : ∀ i : Fin (k + 1), ∃ j : Fin (k + 1), A i j = 0 ∧ ∀ j', A i j' = 0 → j' = j := by
    intro i
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (hrow_card i)
    refine ⟨j, ?_, ?_⟩
    · have : j ∈ Finset.univ.filter fun j : Fin (k + 1) => A i j = 0 := by rw [hj]; simp
      exact (Finset.mem_filter.mp this).2
    · intro j' hj'
      have : j' ∈ Finset.univ.filter fun j : Fin (k + 1) => A i j = 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩
      rw [hj] at this; exact Finset.mem_singleton.mp this
  choose f hf0 hfuniq using hex
  have hfinj : Function.Injective f := by
    intro i₁ i₂ hfeq
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp (hcol_card (f i₁))
    have hm1 : i₁ ∈ Finset.univ.filter fun i : Fin (k + 1) => A i (f i₁) = 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf0 i₁⟩
    have hm2 : i₂ ∈ Finset.univ.filter fun i : Fin (k + 1) => A i (f i₁) = 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hfeq]; exact hf0 i₂⟩
    rw [hi₀] at hm1 hm2
    exact (Finset.mem_singleton.mp hm1).trans (Finset.mem_singleton.mp hm2).symm
  let σ : Equiv.Perm (Fin (k + 1)) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  refine ⟨σ, fun i j => ?_⟩
  by_cases h : j = σ i
  · subst h; simp only [↓reduceIte]; exact hf0 i
  · simp only [h, ↓reduceIte]
    rcases hA.1 i j with h0 | h1
    · exact absurd (hfuniq i j h0) h
    · exact h1

private lemma per_eq_of_complement_perm {v : ℕ} {A B : Matrix (Fin v) (Fin v) ℕ}
    {σ τ : Equiv.Perm (Fin v)}
    (hA : ∀ i j, A i j = if j = σ i then 0 else 1)
    (hB : ∀ i j, B i j = if j = τ i then 0 else 1) :
    per A = per B := by
  unfold per
  let e : Equiv.Perm (Fin v) ≃ Equiv.Perm (Fin v) := Equiv.mulLeft (τ * σ⁻¹)
  rw [← Equiv.sum_comp e (fun π => ∏ i : Fin v, B i (π i))]
  refine Finset.sum_congr rfl fun π _ => Finset.prod_congr rfl fun i _ => ?_
  rw [hA, hB]
  have hiff : π i = σ i ↔ (e π) i = τ i := by
    change π i = σ i ↔ (τ * σ⁻¹) (π i) = τ i
    constructor
    · intro h; rw [h]; simp [Equiv.Perm.mul_apply]
    · intro h
      have h' : τ (σ⁻¹ (π i)) = τ i := h
      have h1 : σ⁻¹ (π i) = i := τ.injective h'
      calc π i = σ (σ⁻¹ (π i)) := (σ.apply_symm_apply _).symm
        _ = σ i := by rw [h1]
  by_cases h : π i = σ i
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (mt hiff.mpr h)]

private lemma ryser_trivial_family {k l : ℕ} {D : Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ}
    (hD : IsDesign D k l) :
    ∀ A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ, Lambda A k → per D ≤ per A := by
  intro A hA
  obtain ⟨σ, hσ⟩ := lambda_complement_perm hD.1
  obtain ⟨τ, hτ⟩ := lambda_complement_perm hA
  exact le_of_eq (per_eq_of_complement_perm hσ hτ)

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_minc_ryser_design_minimum_permanent.main := by
  intro h1 h2 l k v hl hlk hkv hex
  obtain ⟨D, hD⟩ := hex
  have hparam : l * (v - 1) = k * (k - 1) := design_param_eq hlk hkv hD
  by_cases htriv : l + 1 = k
  · have hveq : v = k + 1 := by
      have h1' : (k - 1) * (v - 1) = (k - 1) * k := by
        have hlk1 : l = k - 1 := by omega
        rw [← hlk1, hparam, mul_comm, hlk1]
      have hk1 : 0 < k - 1 := by omega
      have h2' : v - 1 = k := Nat.eq_of_mul_eq_mul_left hk1 h1'
      omega
    subst hveq
    exact ⟨D, hD, ryser_trivial_family hD⟩
  · have hlk2 : l + 1 < k := by omega
    by_cases hv8 : 8 ≤ v
    · exact h2 l k v hl hlk2 hkv hv8 ⟨D, hD⟩
    · have hv7 : v ≤ 7 := by omega
      have hcases : (l = 1 ∧ k = 3 ∧ v = 7) ∨ (l = 2 ∧ k = 4 ∧ v = 7) := by
        interval_cases v <;> interval_cases k <;> interval_cases l <;> omega
      rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact h1.1
      · exact h1.2

end OMA.R_minc_ryser_design_minimum_permanent_R1
