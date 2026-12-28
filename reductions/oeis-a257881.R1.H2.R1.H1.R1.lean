import OMAReductions.R_oeis_a257881_R1_H2_R1
import Mathlib

/-!
# Forward opportunities for Rule 1 from zero
Credit: @Zihanbubu. Source: https://oeis.org/A257881.
We use the inclusive lower endpoint from the upstream statement.
Count ascents and the ascents blocked by prior translates separately.
If z is missing, every unblocked ascent must consume a different
positive displacement smaller than z.
-/

namespace OMA.R_oeis_a257881_R1_H2_R1_H1_R1

open OMA.S_oeis_a257881
open scoped Classical

-- The following private lemmas from step_rule through step_choice
-- are from @mythintios's R1 (omitting the unused x_injective).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/167597
private theorem step_rule (A D : List ℤ) :
    step A D ∉ D ∧ A.headD 0 + step A D ∉ A ∧
    (step A D < 0 ∧ 1 ≤ A.headD 0 + step A D ∧
      (∀ h : ℤ, 1 ≤ A.headD 0 + h → h < 0 → h ∉ D →
        A.headD 0 + h ∉ A → h ≤ step A D) ∨
     0 < step A D ∧
      (∀ h : ℤ, 1 ≤ A.headD 0 + h → h < 0 → h ∉ D → A.headD 0 + h ∈ A) ∧
      (∀ h : ℤ, 0 < h → h ∉ D → A.headD 0 + h ∉ A → step A D ≤ h)) := by
  classical
  unfold step
  split
  next hex =>
    let S : Set ℤ := {h | 1 - A.headD 0 ≤ h ∧ h < 0 ∧ h ∉ D ∧ A.headD 0 + h ∉ A}
    have hn : S.Nonempty := hex
    have hb : BddAbove S := ⟨0, fun _ h => le_of_lt h.2.1⟩
    have hs := Int.csSup_mem hn hb
    exact ⟨hs.2.2.1, hs.2.2.2, Or.inl ⟨hs.2.1, by linarith [hs.1],
      fun h h₁ h₂ h₃ h₄ => le_csSup hb ⟨by linarith, h₂, h₃, h₄⟩⟩⟩
  next hex =>
    let S : Set ℤ := {h | 0 < h ∧ h ∉ D ∧ A.headD 0 + h ∉ A}
    have hb : BddBelow S := ⟨0, fun _ h => le_of_lt h.1⟩
    have hfinite : {z : ℤ | z ∈ A ++ D}.Finite := by
      convert (A ++ D).toFinset.finite_toSet using 1
      ext z
      exact List.mem_toFinset.symm
    obtain ⟨K, hK⟩ := hfinite.bddAbove
    let h := max 0 (max K (K - A.headD 0)) + 1
    have hpos : 0 < h := by dsimp [h]; omega
    have hlarge : K < h ∧ K < A.headD 0 + h := by dsimp [h]; omega
    have hn : S.Nonempty := ⟨h, hpos,
      fun hm => (not_le_of_gt hlarge.1) (hK (show h ∈ A ++ D from List.mem_append_right _ hm)),
      fun hm => (not_le_of_gt hlarge.2) (hK (show _ ∈ A ++ D from List.mem_append_left _ hm))⟩
    have hs := Int.csInf_mem hn hb
    refine ⟨hs.2.1, hs.2.2, Or.inr ⟨hs.1, ?_, fun h h₁ h₂ h₃ => csInf_le hb ⟨h₁, h₂, h₃⟩⟩⟩
    intro h h₁ h₂ h₃
    by_contra h₄
    exact hex ⟨h, by linarith, h₂, h₃, h₄⟩

private theorem step_eq (a d : ℤ) (n : ℕ) :
    x a d (n + 1) = x a d n + y a d (n + 1) := by
  rfl

private theorem x_history (a d z : ℤ) (n : ℕ) :
    z ∈ (state a d n).1 ↔ ∃ i ≤ n, x a d i = z := by
  induction n with
  | zero => simp [state, x, eq_comm]
  | succ n ih =>
    change z ∈ x a d (n + 1) :: (state a d n).1 ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨n + 1, le_rfl, h.symm⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      rcases eq_or_lt_of_le hi with rfl | hi
      · exact Or.inl h.symm
      · exact Or.inr ⟨i, by omega, h⟩

private theorem y_history (a d z : ℤ) (n : ℕ) :
    z ∈ (state a d n).2 ↔ ∃ i ≤ n, y a d i = z := by
  induction n with
  | zero => simp [state, y, eq_comm]
  | succ n ih =>
    change z ∈ y a d (n + 1) :: (state a d n).2 ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨n + 1, le_rfl, h.symm⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      rcases eq_or_lt_of_le hi with rfl | hi
      · exact Or.inl h.symm
      · exact Or.inr ⟨i, by omega, h⟩

private theorem y_injective (a d : ℤ) : Function.Injective (y a d) := by
  apply Function.Injective.of_lt_imp_ne
  intro i j hij heq
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have h := (step_rule (state a d j).1 (state a d j).2).1
  apply h
  exact (y_history a d _ j).2 ⟨i, by omega, heq⟩

private theorem step_choice (a d : ℤ) (n : ℕ) :
    (y a d (n + 1) < 0 ∧ 1 ≤ x a d (n + 1) ∧
      (∀ h : ℤ, 1 ≤ x a d n + h → h < 0 → (∀ i ≤ n, y a d i ≠ h) →
        (∀ i ≤ n, x a d i ≠ x a d n + h) → h ≤ y a d (n + 1))) ∨
    (0 < y a d (n + 1) ∧
      (∀ h : ℤ, 1 ≤ x a d n + h → h < 0 → (∀ i ≤ n, y a d i ≠ h) →
        ∃ i ≤ n, x a d i = x a d n + h) ∧
      (∀ h : ℤ, 0 < h → (∀ i ≤ n, y a d i ≠ h) →
        (∀ i ≤ n, x a d i ≠ x a d n + h) → y a d (n + 1) ≤ h)) := by
  classical
  have h :
      (y a d (n + 1) < 0 ∧ 1 ≤ x a d (n + 1) ∧
        (∀ h : ℤ, 1 ≤ x a d n + h → h < 0 → h ∉ (state a d n).2 →
          x a d n + h ∉ (state a d n).1 → h ≤ y a d (n + 1))) ∨
      (0 < y a d (n + 1) ∧
        (∀ h : ℤ, 1 ≤ x a d n + h → h < 0 → h ∉ (state a d n).2 →
          x a d n + h ∈ (state a d n).1) ∧
        (∀ h : ℤ, 0 < h → h ∉ (state a d n).2 →
          x a d n + h ∉ (state a d n).1 → y a d (n + 1) ≤ h)) :=
    (step_rule (state a d n).1 (state a d n).2).2.2
  simpa only [x_history, y_history, not_exists, not_and] using h

open Finset

def H1 : Prop :=
  ∀ d : ℤ, 0 ≤ d → ∀ M : ℕ, ∃ N ≥ M,
    49 * N ≤ 100 * ((range N).filter fun n => 0 < y 0 d (n+1)).card

def H2 : Prop :=
  ∀ d z : ℤ, 0 ≤ d → 0 < z → ∃ K : ℕ, ∀ N ≥ K,
    100 * ((range N).filter fun n =>
      0 < y 0 d (n+1) ∧ ∃ i ≤ n, x 0 d i = x 0 d n + z).card ≤ 48 * N

theorem main : H1 → H2 → OMA.R_oeis_a257881_R1_H2_R1.H1 := by
  intro up block a d z ha ha' hd hz
  have ha0 : a = 0 := by omega
  subst a
  by_contra! miss
  obtain ⟨K,hK⟩ := block d z hd hz
  let R := Ioo (0:ℤ) z
  obtain ⟨N,hN,high⟩ := up d hd (K+100*R.card+1)
  have low := hK N (by omega)
  let P := (range N).filter fun n => 0 < y 0 d (n+1)
  let B := (range N).filter fun n =>
    0 < y 0 d (n+1) ∧ ∃ i ≤ n, x 0 d i = x 0 d n + z
  change 49*N ≤ 100*P.card at high
  change 100*B.card ≤ 48*N at low
  have bound : (P \ B).card ≤ R.card := by
    apply card_le_card_of_injOn (fun n => y 0 d (n+1))
    · intro n hn
      obtain ⟨hp,hnB⟩ := mem_sdiff.mp hn
      obtain ⟨hr,hy⟩ := mem_filter.mp hp
      have fresh : ∀ i ≤ n, x 0 d i ≠ x 0 d n + z := by
        intro i hi e
        exact hnB (mem_filter.mpr ⟨hr,hy,i,hi,e⟩)
      rcases step_choice 0 d n with h | h
      · omega
      have le := h.2.2 z hz (fun i _ => miss i) fresh
      exact mem_Ioo.mpr ⟨hy,lt_of_le_of_ne le (miss (n+1))⟩
    · intro i _ j _ e
      exact Nat.succ.inj (y_injective 0 d e)
  have hsub : P ⊆ (P \ B) ∪ B := by
    intro n hn
    by_cases hm : n ∈ B
    · exact mem_union_right _ hm
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hn,hm⟩)
  have sz := (card_le_card hsub).trans (card_union_le _ _)
  omega

end OMA.R_oeis_a257881_R1_H2_R1_H1_R1
