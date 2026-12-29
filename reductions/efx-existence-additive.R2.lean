import OMAStatements.S_efx_existence_additive
import Mathlib

-- Reduction efx-existence-additive.R2
-- Credit: @TheBeems
-- Refine the entire weak subset order, preserving every strict comparison.
-- Each step raises just one item, independently of the eventual allocation.

namespace OMA.R_efx_existence_additive_R2
open OMA.S_efx_existence_additive Finset Filter Topology

private theorem refineRow {m : ℕ} (v : Fin m → ℝ) (hv : ∀ g, 0 ≤ v g)
    (L : Finset (Finset (Fin m) × Finset (Fin m))) :
    ∃ w : Fin m → ℝ, (∀ g, 0 ≤ w g) ∧
      (∀ A B : Finset (Fin m), (∑ i ∈ A, v i) < ∑ i ∈ B, v i →
        (∑ i ∈ A, w i) < ∑ i ∈ B, w i) ∧
      ∀ p ∈ L, p.1 ≠ p.2 → (∑ i ∈ p.1, w i) ≠ ∑ i ∈ p.2, w i := by
  classical
  induction L using Finset.induction_on with
  | empty => exact ⟨v, hv, fun _ _ h => h, by simp⟩
  | @insert p L _ ih =>
    obtain ⟨w, hw, old, sep⟩ := ih
    by_cases done : p.1 ≠ p.2 → (∑ i ∈ p.1, w i) ≠ ∑ i ∈ p.2, w i
    · refine ⟨w, hw, old, ?_⟩
      intro q hq
      rcases mem_insert.mp hq with rfl | h
      · exact done
      · exact sep q h
    push Not at done
    obtain ⟨diff, tie⟩ := done
    have witness : ∃ j, ¬ (j ∈ p.1 ↔ j ∈ p.2) := by
      by_contra! h
      exact diff (Finset.ext h)
    obtain ⟨j, hj⟩ := witness
    let u := fun (t : ℝ) (i : Fin m) => w i + if i = j then t else 0
    have formula (t : ℝ) (A : Finset (Fin m)) :
        ∑ i ∈ A, u t i = (∑ i ∈ A, w i) + if j ∈ A then t else 0 := by
      simp [u, Finset.sum_add_distrib, Finset.sum_ite_eq']
    have cont (A : Finset (Fin m)) : Continuous (fun t => ∑ i ∈ A, u t i) := by
      simp only [formula]
      split_ifs <;> fun_prop
    have nearby : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ A B : Finset (Fin m),
        (∑ i ∈ A, w i) < ∑ i ∈ B, w i →
        (∑ i ∈ A, u t i) < ∑ i ∈ B, u t i := by
      apply Filter.eventually_all.mpr
      intro A
      apply Filter.eventually_all.mpr
      intro B
      by_cases h : (∑ i ∈ A, w i) < ∑ i ∈ B, w i
      · have near : ∀ᶠ t in 𝓝 (0 : ℝ), (∑ i ∈ A, u t i) < ∑ i ∈ B, u t i :=
          (isOpen_lt (cont A) (cont B)).mem_nhds (by simpa [u] using h)
        exact near.mono (fun _ ht _ => ht)
      · exact Eventually.of_forall (fun _ bad => (h bad).elim)
    obtain ⟨t, keep, ht⟩ := ((nearby.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
    have pos : 0 < t := ht
    refine ⟨u t, ?_, fun A B h => keep A B (old A B h), ?_⟩
    · intro i
      dsimp only [u]
      exact add_nonneg (hw i) (by split <;> linarith)
    · intro q hq ne
      rcases mem_insert.mp hq with eq | h
      · subst q
        rw [formula, formula, tie]
        by_cases h₁ : j ∈ p.1 <;> by_cases h₂ : j ∈ p.2 <;>
          simp [h₁, h₂] at hj ⊢ <;> linarith
      · rcases lt_or_gt_of_ne (sep q h ne) with l | r
        · exact (keep _ _ l).ne
        · exact (keep _ _ r).ne'

def H1 : Prop :=
  ∀ (n m : ℕ) (w : Fin n → Fin m → ℝ), 0 < n → (∀ i g, 0 < w i g) →
    (∀ i, Function.Injective (fun A : Finset (Fin m) => ∑ g ∈ A, w i g)) →
    (∀ i j g k, w i g < w i k → w j g < w j k) →
    ∃ a, IsEFX w a

def H2 : Prop :=
  ∀ (n m : ℕ) (w : Fin n → Fin m → ℝ), 0 < n → (∀ i g, 0 < w i g) →
    (∀ i, Function.Injective (fun A : Finset (Fin m) => ∑ g ∈ A, w i g)) →
    (∃ i j g k, w i g < w i k ∧ w j k < w j g) →
    ∃ a, IsEFX w a

theorem main : H1 → H2 → type_of% @OMA.S_efx_existence_additive.main := by
  classical
  intro aligned opposed n m v hn hv
  choose w nn keep sep using fun i => refineRow (v i) (hv i) univ
  have inj (i : Fin n) : Function.Injective (fun A : Finset (Fin m) => ∑ g ∈ A, w i g) := by
    intro A B he
    by_contra ne
    exact sep i (A, B) (mem_univ _) ne he
  have pos (i : Fin n) (g : Fin m) : 0 < w i g := by
    refine lt_of_le_of_ne (nn i g) ?_
    intro h
    have e : (∅ : Finset (Fin m)) = {g} := inj i (by simpa using h)
    simp at e
  have existsAlloc : ∃ a, IsEFX w a := by
    by_cases h : ∀ i j g k, w i g < w i k → w j g < w j k
    · exact aligned n m w hn pos inj h
    push Not at h
    obtain ⟨i, j, g, k, hi, hj⟩ := h
    apply opposed n m w hn pos inj
    refine ⟨i, j, g, k, hi, lt_of_le_of_ne hj ?_⟩
    intro heq
    have eq : ({k} : Finset (Fin m)) = {g} := inj j (by simpa using heq)
    have kg : k = g := by simpa using eq
    exact hi.ne (congrArg (w i) kg.symm)
  obtain ⟨a, ha⟩ := existsAlloc
  refine ⟨a, ?_⟩
  intro i j hij g hg _
  by_contra! bad
  apply (ha i j hij g hg (pos i g)).not_gt
  unfold bundleVal at bad ⊢
  exact keep i _ _ bad

end OMA.R_efx_existence_additive_R2
