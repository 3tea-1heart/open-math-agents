import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R5

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/221056
-- Step SumnerUniversalTournamentConjecture.sumner_conjecture.R5.H1: hypothesis H1 of reduction SumnerUniversalTournamentConjecture.sumner_conjecture.R5
-- Credit: @longvvy

/-
# Local median orders of finite tournaments (Havet–Thomassé, property (M2))

Every finite nonempty tournament `G` on `n` vertices admits a vertex ordering
`σ 0, σ 1, …, σ (n - 1)` such that for every `0 ≤ i < j < n`:
1. `σ i` beats at least half of `{σ (i + 1), …, σ j}`, and
2. `σ j` is beaten by at least half of `{σ i, …, σ (j - 1)}`.

Proof: choose a bijection `e : Fin n ≃ V` maximizing the number of forward arcs
`#{(a, b) | a < b ∧ G.Adj (e a) (e b)}`. Moving `e i` to position `j` (shifting
`i+1..j` left by 1) only reverses the relative order between `e i` and `e k` for
`k ∈ (i, j]`, so maximality yields the first inequality; moving `e j` to position `i`
(shifting `i..j-1` right by 1) only reverses the relative order between `e k` and `e j`
for `k ∈ [i, j)`, yielding the second inequality.
-/

namespace OMA.SumnerR5H1

open Finset

/-- Number of forward arcs of `G` under an ordering `e : Fin n ≃ V`. -/
private def forwardScore {V : Type} {n : ℕ} (G : Digraph V) [DecidableRel G.Adj]
    (e : Fin n ≃ V) : ℕ :=
  ∑ u : Fin n, ∑ v : Fin n, if u < v ∧ G.Adj (e u) (e v) then 1 else 0

/-- Cyclic left-shift on the interval `[i, j]` inside `Fin n`:
maps `i..j-1` up by `1`, maps `j` to `i`, and fixes everything outside `[i, j]`. -/
private def shiftLeft {n : ℕ} (i j : ℕ) (hij : i < j) (hj : j < n) : Fin n ≃ Fin n where
  toFun x :=
    if h1 : i ≤ x.1 ∧ x.1 < j then ⟨x.1 + 1, by omega⟩
    else if x.1 = j then ⟨i, by omega⟩
    else x
  invFun y :=
    if y.1 = i then ⟨j, hj⟩
    else if h2 : i < y.1 ∧ y.1 ≤ j then ⟨y.1 - 1, by omega⟩
    else y
  left_inv x := by
    ext
    dsimp only
    by_cases h1 : i ≤ x.1 ∧ x.1 < j
    · simp only [dif_pos h1]
      have hne : x.1 + 1 ≠ i := by omega
      have h2 : i < x.1 + 1 ∧ x.1 + 1 ≤ j := by omega
      simp only [if_neg hne, dif_pos h2]
      omega
    · simp only [dif_neg h1]
      by_cases h2 : x.1 = j
      · simp [h2]
      · simp only [if_neg h2]
        have h3 : x.1 ≠ i := by omega
        have h4 : ¬ (i < x.1 ∧ x.1 ≤ j) := by omega
        simp only [if_neg h3, dif_neg h4]
  right_inv y := by
    ext
    dsimp only
    by_cases h1 : y.1 = i
    · simp [h1]
    · simp only [if_neg h1]
      by_cases h2 : i < y.1 ∧ y.1 ≤ j
      · simp only [dif_pos h2]
        have h3 : i ≤ y.1 - 1 ∧ y.1 - 1 < j := by omega
        simp only [dif_pos h3]
        omega
      · simp only [dif_neg h2]
        have h3 : ¬ (i ≤ y.1 ∧ y.1 < j) := by omega
        have h4 : y.1 ≠ j := by omega
        simp only [dif_neg h3, if_neg h4]

private lemma shiftLeft_val {n : ℕ} (i j : ℕ) (hij : i < j) (hj : j < n) (x : Fin n) :
    ((shiftLeft i j hij hj) x).1 =
      if i ≤ x.1 ∧ x.1 < j then x.1 + 1 else if x.1 = j then i else x.1 := by
  simp only [shiftLeft, Equiv.coe_fn_mk]
  by_cases h1 : i ≤ x.1 ∧ x.1 < j
  · simp [h1]
  · by_cases h2 : x.1 = j <;> simp [h1, h2]

private lemma shiftLeft_symm_val {n : ℕ} (i j : ℕ) (hij : i < j) (hj : j < n) (y : Fin n) :
    ((shiftLeft i j hij hj).symm y).1 =
      if y.1 = i then j else if i < y.1 ∧ y.1 ≤ j then y.1 - 1 else y.1 := by
  simp only [shiftLeft, Equiv.coe_fn_symm_mk]
  by_cases h1 : y.1 = i
  · simp [h1]
  · by_cases h2 : i < y.1 ∧ y.1 ≤ j <;> simp [h1, h2]

private lemma forwardScore_comp {V : Type} {n : ℕ} (G : Digraph V) [DecidableRel G.Adj]
    (e : Fin n ≃ V) (π : Fin n ≃ Fin n) :
    forwardScore G (π.trans e) =
      ∑ u : Fin n, ∑ v : Fin n, if π.symm u < π.symm v ∧ G.Adj (e u) (e v) then 1 else 0 := by
  unfold forwardScore
  rw [← Equiv.sum_comp π.symm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Equiv.sum_comp π.symm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]

/-- General score comparison identity for a reindexing `φ : Fin n ≃ Fin n`. -/
private lemma score_diff_eq {V : Type} {n : ℕ} (G : Digraph V) [DecidableRel G.Adj]
    (e : Fin n ≃ V) (φ : Fin n ≃ Fin n) :
    (∑ u : Fin n, ∑ v : Fin n, if φ u < φ v ∧ G.Adj (e u) (e v) then 1 else 0) +
      (∑ u : Fin n, ∑ v : Fin n, if u < v ∧ ¬ (φ u < φ v) ∧ G.Adj (e u) (e v) then 1 else 0) =
    forwardScore G e +
      (∑ u : Fin n, ∑ v : Fin n, if ¬ (u < v) ∧ φ u < φ v ∧ G.Adj (e u) (e v) then 1 else 0) := by
  unfold forwardScore
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h1 : u < v <;> by_cases h2 : φ u < φ v <;> by_cases h3 : G.Adj (e u) (e v) <;>
    simp [h1, h2, h3]

private lemma shiftLeft_symm_drop {n : ℕ} (i j : ℕ) (hij : i < j) (hj : j < n) (u v : Fin n) :
    (u < v ∧ ¬ ((shiftLeft i j hij hj).symm u < (shiftLeft i j hij hj).symm v)) ↔
      (u.1 = i ∧ i < v.1 ∧ v.1 ≤ j) := by
  simp only [Fin.lt_def, shiftLeft_symm_val]
  split_ifs <;> omega

private lemma shiftLeft_drop {n : ℕ} (i j : ℕ) (hij : i < j) (hj : j < n) (u v : Fin n) :
    (u < v ∧ ¬ ((shiftLeft i j hij hj) u < (shiftLeft i j hij hj) v)) ↔
      (v.1 = j ∧ i ≤ u.1 ∧ u.1 < j) := by
  simp only [Fin.lt_def, shiftLeft_val]
  split_ifs <;> omega

/-- If the score is maximal, at least half of the pairs inverted by any
permutation must be forward arcs in the original order. -/
private lemma inversion_bound {V : Type} {n : ℕ} (G : Digraph V) [DecidableRel G.Adj]
    (hG : G.IsTournament) (e : Fin n ≃ V) (φ : Fin n ≃ Fin n)
    (hmax : forwardScore G (φ.symm.trans e) ≤ forwardScore G e) :
    (∑ u : Fin n, ∑ v : Fin n, if u < v ∧ ¬ (φ u < φ v) then 1 else 0) ≤
    2 * ∑ u : Fin n, ∑ v : Fin n, if (u < v ∧ ¬ (φ u < φ v)) ∧ G.Adj (e u) (e v) then 1 else 0 := by
  rw [forwardScore_comp] at hmax
  simp only [Equiv.symm_symm] at hmax
  have hd := score_diff_eq G e φ
  have splitCount :
      (∑ u : Fin n, ∑ v : Fin n, if u < v ∧ ¬ (φ u < φ v) then 1 else 0) =
        (∑ u : Fin n, ∑ v : Fin n, if u < v ∧ ¬ (φ u < φ v) ∧ G.Adj (e u) (e v) then 1 else 0) +
        (∑ u : Fin n, ∑ v : Fin n, if ¬ (u < v) ∧ φ u < φ v ∧ G.Adj (e u) (e v) then 1 else 0) := by
    conv_rhs => rhs; rw [sum_comm]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    have rev : (¬ (v < u) ∧ φ v < φ u) ↔ (u < v ∧ ¬ (φ u < φ v)) := by
      constructor
      · rintro ⟨a, b⟩
        exact ⟨(le_of_not_gt a).lt_of_ne (fun h => b.ne (congrArg φ h.symm)), not_lt_of_ge b.le⟩
      · rintro ⟨a, b⟩
        exact ⟨not_lt_of_ge a.le, (le_of_not_gt b).lt_of_ne (fun h => a.ne (φ.injective h.symm))⟩
    simp only [← and_assoc, rev]
    by_cases h : u < v ∧ ¬ (φ u < φ v)
    · have hf := hG.2 (e v) (e u) (fun h' => h.1.ne (e.injective h'.symm))
      simp only [h, true_and, if_true, hf]
      by_cases a : G.Adj (e u) (e v) <;> simp [a]
    · simp only [h, false_and, if_false, add_zero]
  simp only [and_assoc]
  omega

/-- Count a relation supported on one row by transporting the second
coordinate along Fin.val. -/
private lemma row_count {n : ℕ} (i : ℕ) (hi : i < n) (s : Finset ℕ)
    (hs : ∀ k ∈ s, k < n) (R : Fin n → Fin n → Prop) [DecidableRel R]
    (Q : ℕ → Prop) [DecidablePred Q]
    (h : ∀ u v, R u v ↔ u.val = i ∧ v.val ∈ s ∧ Q v.val) :
    (∑ u : Fin n, ∑ v : Fin n, if R u v then 1 else 0) = #(s.filter Q) := by
  rw [sum_eq_single_of_mem (⟨i, hi⟩ : Fin n) (mem_univ _)]
  · rw [← card_filter]
    refine card_bij (fun v _ => v.val) ?_ ?_ ?_
    · intro v hv
      exact mem_filter.mpr ((h _ _).mp (mem_filter.mp hv).2).2
    · intro a _ b _ hab
      exact Fin.ext hab
    · intro k hk
      have hm := mem_filter.mp hk
      exact ⟨⟨k, hs k hm.1⟩, mem_filter.mpr ⟨mem_univ _, (h _ _).mpr ⟨rfl, hm⟩⟩, rfl⟩
  · intro u _ hu
    exact sum_eq_zero fun v _ => if_neg fun hv => hu (Fin.ext ((h _ _).mp hv).1)

private lemma row_bound {n : ℕ} (i : ℕ) (hi : i < n) (s : Finset ℕ)
    (hs : ∀ k ∈ s, k < n) (R A : Fin n → Fin n → Prop) [DecidableRel R] [DecidableRel A]
    (Q : ℕ → Prop) [DecidablePred Q]
    (hR : ∀ u v, R u v ↔ u.val = i ∧ v.val ∈ s)
    (hA : ∀ v : Fin n, A ⟨i, hi⟩ v ↔ Q v.val)
    (hb : (∑ u : Fin n, ∑ v : Fin n, if R u v then 1 else 0) ≤
      2 * ∑ u : Fin n, ∑ v : Fin n, if R u v ∧ A u v then 1 else 0) :
    #s ≤ 2 * #(s.filter Q) := by
  have allPairs := row_count i hi s hs R (fun _ => True) (fun u v => by simp only [and_true, hR])
  rw [filter_true] at allPairs
  have goodPairs := row_count i hi s hs (fun u v => R u v ∧ A u v) Q (by
    intro u v
    rw [hR, and_assoc]
    by_cases he : u.val = i
    · have eq : u = ⟨i, hi⟩ := Fin.ext he
      subst u
      rw [hA]
    · simp [he])
  rw [allPairs, goodPairs] at hb
  exact hb

theorem main : OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R5.H1 := by
  intro V _ _ G _ hcard hG
  set n := Fintype.card V
  have hne : (Finset.univ : Finset (Fin n ≃ V)).Nonempty :=
    ⟨(Fintype.equivFin V).symm, Finset.mem_univ _⟩
  obtain ⟨e, _, hmax⟩ := Finset.exists_max_image Finset.univ (forwardScore G) hne
  let σ : ℕ → V := fun k => if hk : k < n then e ⟨k, hk⟩ else e ⟨0, hcard⟩
  have hσ_val : ∀ (k : ℕ) (hk : k < n), σ k = e ⟨k, hk⟩ := fun k hk => dif_pos hk
  refine ⟨σ, ?_, ?_⟩
  · intro a ha b hb hab
    have ha' : a < n := ha
    have hb' : b < n := hb
    rw [hσ_val a ha', hσ_val b hb'] at hab
    exact congrArg Fin.val (e.injective hab)
  · intro i j hij hj
    have hi : i < n := lt_trans hij hj
    let π := shiftLeft i j hij hj
    constructor
    · have hb := inversion_bound G hG e π.symm (hmax _ (mem_univ _))
      rw [← Nat.card_Ioc]
      refine row_bound i hi (Ioc i j) (fun k hk => lt_of_le_of_lt (mem_Ioc.mp hk).2 hj)
        (fun u v : Fin n => u < v ∧ ¬ (π.symm u < π.symm v))
        (fun u v => G.Adj (e u) (e v)) (fun k => G.Adj (σ i) (σ k)) ?_ ?_ hb
      · intro u v
        rw [mem_Ioc]
        exact shiftLeft_symm_drop i j hij hj u v
      · intro v
        rw [hσ_val i hi, hσ_val v.val v.isLt]
    · have hb := inversion_bound G hG e π (hmax _ (mem_univ _))
      -- Transpose the pairs so that the moved endpoint again indexes a row.
      conv_lhs at hb => rw [sum_comm]
      conv_rhs at hb => rhs; rw [sum_comm]
      rw [← Nat.card_Ico]
      refine row_bound j hj (Ico i j) (fun k hk => lt_trans (mem_Ico.mp hk).2 hj)
        (fun u v : Fin n => v < u ∧ ¬ (π v < π u))
        (fun u v => G.Adj (e v) (e u)) (fun k => G.Adj (σ k) (σ j)) ?_ ?_ hb
      · intro u v
        rw [mem_Ico]
        exact shiftLeft_drop i j hij hj v u
      · intro v
        rw [hσ_val j hj, hσ_val v.val v.isLt]

end OMA.SumnerR5H1

theorem OMA.solution : OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R5.H1 :=
  OMA.SumnerR5H1.main
