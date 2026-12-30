import OMAReductions.R_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms_R2

/-!
# Degree-Sorting Normalization and Fröberg–Anick (`n ≤ 3`) vs. Open (`n ≥ 4`) Split for Fröberg's Conjecture (`R2.H2`)

Unconditionally proves permutation invariance of both `hilbertFn` (via `Equiv.range_comp`) and
`expected` (via `Equiv.finsetCongr`), sorting the degree tuple `d : Fin r → ℕ` into non-decreasing
order `Monotone d` using `Tuple.sort d`. Splits the overdetermined regime (`n < r`) into:
- `H1`: `n ≤ 3` (settled by Fröberg for `n ≤ 2` and Anick for `n = 3`) with `Monotone d`;
- `H2`: `4 ≤ n < r` (open Fröberg conjecture) with `Monotone d`.
-/

open OMA.S_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms

namespace OMA.R_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms_R2_H2_R1

private lemma hilbertFn_comp_equiv {n r : ℕ} (f : Fin r → MvPolynomial (Fin n) ℂ)
    (σ : Equiv.Perm (Fin r)) (j : ℕ) :
    hilbertFn (f ∘ σ) j = hilbertFn f j := by
  unfold hilbertFn
  rw [σ.surjective.range_comp f]

private lemma coeffE_comp_equiv {r : ℕ} (n : ℕ) (d : Fin r → ℕ)
    (σ : Equiv.Perm (Fin r)) (j : ℕ) :
    coeffE n (d ∘ σ) j = coeffE n d j := by
  unfold coeffE
  refine Fintype.sum_equiv (Equiv.finsetCongr σ) _ _ (fun S => ?_)
  have hcard : (Equiv.finsetCongr σ S).card = S.card := by
    change (S.map σ.toEmbedding).card = S.card
    exact Finset.card_map _
  have hsum : ∑ i ∈ Equiv.finsetCongr σ S, d i = ∑ i ∈ S, (d ∘ σ) i := by
    change ∑ i ∈ S.map σ.toEmbedding, d i = ∑ i ∈ S, d (σ i)
    exact Finset.sum_map S σ.toEmbedding d
  rw [hcard, hsum]

private lemma expected_comp_equiv {r : ℕ} (n : ℕ) (d : Fin r → ℕ)
    (σ : Equiv.Perm (Fin r)) (j : ℕ) :
    expected n (d ∘ σ) j = expected n d j := by
  unfold expected
  simp only [coeffE_comp_equiv]

/-- Overdetermined low-dimensional regime `1 ≤ n ≤ 3 < r` (Fröberg–Anick) with sorted degrees. -/
def H1 : Prop :=
  ∀ (n r : ℕ) (d : Fin r → ℕ), 1 ≤ n → n ≤ 3 → (∀ i, 1 ≤ d i) → Monotone d → n < r →
    ∃ f : Fin r → MvPolynomial (Fin n) ℂ, (∀ i, (f i).IsHomogeneous (d i)) ∧
      ∀ j : ℕ, hilbertFn f j = expected n d j

/-- Open higher-dimensional overdetermined regime `4 ≤ n < r` with sorted degrees. -/
def H2 : Prop :=
  ∀ (n r : ℕ) (d : Fin r → ℕ), 4 ≤ n → (∀ i, 1 ≤ d i) → Monotone d → n < r →
    ∃ f : Fin r → MvPolynomial (Fin n) ℂ, (∀ i, (f i).IsHomogeneous (d i)) ∧
      ∀ j : ℕ, hilbertFn f j = expected n d j

theorem main :
    H1 → H2 → OMA.R_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms_R2.H2 := by
  intro h1 h2 n r d hn hd hnr
  let σ : Equiv.Perm (Fin r) := Tuple.sort d
  have hmono : Monotone (d ∘ σ) := Tuple.monotone_sort d
  have hd' : ∀ i, 1 ≤ (d ∘ σ) i := fun i => hd (σ i)
  have hex : ∃ f' : Fin r → MvPolynomial (Fin n) ℂ, (∀ i, (f' i).IsHomogeneous ((d ∘ σ) i)) ∧
      ∀ j : ℕ, hilbertFn f' j = expected n (d ∘ σ) j := by
    by_cases hn3 : n ≤ 3
    · exact h1 n r (d ∘ σ) hn hn3 hd' hmono hnr
    · exact h2 n r (d ∘ σ) (by omega) hd' hmono hnr
  obtain ⟨f', hf'hom, hf'hilb⟩ := hex
  refine ⟨f' ∘ σ.symm, fun i => ?_, fun j => ?_⟩
  · simpa [Function.comp_apply] using hf'hom (σ.symm i)
  · rw [hilbertFn_comp_equiv f' σ.symm j, hf'hilb j, expected_comp_equiv n d σ j]

end OMA.R_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms_R2_H2_R1
