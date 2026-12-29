import OMAStatements.S_mo_420356
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OMA.P_mo_420356

open OMA.S_mo_420356
open OMA.S_mo_420356.RecursiveRunoff

/-! ### Part 2: Eventual periodicity and universal bound `B n` -/

private def ValidTable {n : ℕ} (f : Table n) : Prop :=
  ∀ S : Menu n, S.Nonempty → ∃ i ∈ S, f S = some i

private lemma find?_finRange_mem {n : ℕ} {p : Fin n → Bool} {i : Fin n}
    (h : (List.finRange n).find? p = some i) : p i = true :=
  (List.find?_eq_some_iff_append.mp h).1

private lemma extreme_mem {n : ℕ} {α : Type*} [LinearOrder α] (largest : Bool)
    (score : Scores n α) (S : Menu n) {i : Fin n}
    (h : extreme largest score S = some i) : i ∈ S := by
  have hp := find?_finRange_mem h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  exact hp.1

private lemma uniqueExtrema_valid {n : ℕ} {p : Ranking n → ℝ} (hu : UniqueExtrema p) :
    ValidTable (initial (profileScores p)).1 ∧ ValidTable (initial (profileScores p)).2 := by
  constructor
  · intro S hS
    have hsome := (hu S hS).1
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hsome
    exact ⟨i, extreme_mem true (profileScores p) S hi, hi⟩
  · intro S hS
    have hsome := (hu S hS).2
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hsome
    exact ⟨i, extreme_mem false (profileScores p) S hi, hi⟩

private lemma find?_mem_of_nonempty {n : ℕ} {S : Menu n} (hS : S.Nonempty) :
    ∃ i ∈ S, (List.finRange n).find? (fun i => decide (i ∈ S)) = some i := by
  obtain ⟨a, ha⟩ := hS
  have hex : ∃ i ∈ List.finRange n, decide (i ∈ S) = true :=
    ⟨a, List.mem_finRange a, decide_eq_true ha⟩
  have hsome : ((List.finRange n).find? (fun i => decide (i ∈ S))).isSome = true :=
    List.find?_isSome.mpr hex
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨i, decide_eq_true_eq.mp (find?_finRange_mem hi), hi⟩

private lemma survivorAux_valid {n : ℕ} {f : Table n} (hf : ValidTable f) :
    ∀ (k : ℕ) (S : Menu n), S.Nonempty → S.card ≤ k + 1 →
      ∃ i ∈ S, survivorAux f k S = some i := by
  intro k
  induction k with
  | zero =>
    intro S hS hcard
    have h1 : S.card = 1 := le_antisymm hcard (Finset.one_le_card.mpr hS)
    simp only [survivorAux, h1, ↓reduceIte]
    exact find?_mem_of_nonempty hS
  | succ k ih =>
    intro S hS hcard
    simp only [survivorAux]
    by_cases h1 : S.card = 1
    · rw [if_pos h1]
      exact find?_mem_of_nonempty hS
    · rw [if_neg h1]
      obtain ⟨j, hjS, hfj⟩ := hf S hS
      rw [hfj]
      dsimp only
      rw [if_pos hjS]
      have hcard_ge2 : 2 ≤ S.card := by
        have := Finset.one_le_card.mpr hS
        omega
      have herase_card : (S.erase j).card = S.card - 1 := Finset.card_erase_of_mem hjS
      have herase_ne : (S.erase j).Nonempty := Finset.card_pos.mp (by omega)
      have herase_le : (S.erase j).card ≤ k + 1 := by omega
      obtain ⟨i, hi, hres⟩ := ih (S.erase j) herase_ne herase_le
      exact ⟨i, Finset.mem_of_mem_erase hi, hres⟩

private lemma survivor_valid {n : ℕ} {f : Table n} (hf : ValidTable f) :
    ValidTable (survivor f) := by
  intro S hS
  apply survivorAux_valid hf n S hS
  have hle : S.card ≤ Fintype.card (Fin n) := Finset.card_le_univ S
  simp only [Fintype.card_fin] at hle
  omega

private lemma evolve_valid {n : ℕ} {x : State n} (hx : ValidTable x.1 ∧ ValidTable x.2) :
    ∀ k : ℕ, ValidTable (evolve x k).1 ∧ ValidTable (evolve x k).2 := by
  intro k
  induction k with
  | zero => exact hx
  | succ k ih =>
    simp only [evolve, step]
    exact ⟨survivor_valid ih.2, survivor_valid ih.1⟩

private lemma evolve_periodic {n : ℕ} (x : State n) {a d : ℕ}
    (h : evolve x (a + d) = evolve x a) :
    ∀ k : ℕ, evolve x (a + k + d) = evolve x (a + k) := by
  intro k
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have h1 : a + (k + 1) + d = (a + k + d) + 1 := by omega
    have h2 : a + (k + 1) = (a + k) + 1 := by omega
    rw [h1, h2, evolve, evolve, ih]

private lemma clause2_proof :
    ∃ B : ℕ → ℕ, ∀ (n : ℕ), 0 < n →
      ∀ p : Ranking n → ℝ, Simplex p → UniqueExtrema p →
        (∀ k, (result p k).isSome = true) ∧
        ∃ a d : ℕ, 0 < d ∧ a + d ≤ B n ∧ ∀ k, result p (a + k + d) = result p (a + k) := by
  refine ⟨fun n => Fintype.card (State n), fun n hn p _ hu => ?_⟩
  set x := initial (profileScores p)
  have hval := evolve_valid (uniqueExtrema_valid hu)
  constructor
  · intro k
    have huniv : (Finset.univ : Menu n).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    obtain ⟨i, _, hi⟩ := (hval k).1 Finset.univ huniv
    change ((evolve x k).1 Finset.univ).isSome = true
    rw [hi]; rfl
  · let f : Fin (Fintype.card (State n) + 1) → State n := fun k => evolve x k.val
    have hlt : Fintype.card (State n) < Fintype.card (Fin (Fintype.card (State n) + 1)) := by
      simp
    obtain ⟨u, v, huv, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
    have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt_uv | hlt_vu
    · refine ⟨u.val, v.val - u.val, by omega, by dsimp only; have := v.isLt; omega, fun k => ?_⟩
      have hper := evolve_periodic x (a := u.val) (d := v.val - u.val)
        (by rw [show u.val + (v.val - u.val) = v.val by omega]; exact heq.symm) k
      simp only [result, winner, x, hper]
    · refine ⟨v.val, u.val - v.val, by omega, by dsimp only; have := u.isLt; omega, fun k => ?_⟩
      have hper := evolve_periodic x (a := v.val) (d := u.val - v.val)
        (by rw [show v.val + (u.val - v.val) = u.val by omega]; exact heq) k
      simp only [result, winner, x, hper]

/-! ### Part 1: Explicit 5-candidate FourPhases profile avoiding countable hyperplanes -/

private lemma mem_perms5 {l : List (Fin 5)}
    (h : ∀ a : Fin 5, l.count a = (List.finRange 5).count a) :
    l ∈ (List.finRange 5).permutations.toFinset :=
  List.mem_toFinset.mpr (List.mem_permutations.mpr (List.perm_iff_count.mpr h))

private def r0 : Ranking 5 := ⟨[3, 0, 2, 1, 4], mem_perms5 (by decide)⟩
private def r1 : Ranking 5 := ⟨[1, 2, 4, 3, 0], mem_perms5 (by decide)⟩
private def r2 : Ranking 5 := ⟨[0, 4, 3, 1, 2], mem_perms5 (by decide)⟩
private def r3 : Ranking 5 := ⟨[3, 1, 2, 0, 4], mem_perms5 (by decide)⟩
private def r4 : Ranking 5 := ⟨[0, 1, 4, 3, 2], mem_perms5 (by decide)⟩
private def r5 : Ranking 5 := ⟨[2, 1, 3, 4, 0], mem_perms5 (by decide)⟩
private def r6 : Ranking 5 := ⟨[4, 2, 1, 3, 0], mem_perms5 (by decide)⟩
private def r7 : Ranking 5 := ⟨[4, 2, 0, 1, 3], mem_perms5 (by decide)⟩
private def r8 : Ranking 5 := ⟨[0, 3, 1, 4, 2], mem_perms5 (by decide)⟩

private def ballots : List (Ranking 5 × ℕ) :=
  [(r0, 388), (r1, 154), (r2, 209), (r3, 33), (r4, 134), (r5, 266), (r6, 179), (r7, 379), (r8, 237)]

private def intScore : Scores 5 ℕ := fun S i =>
  (ballots.map fun rw => if firstOn rw.1.val S = some i then rw.2 else 0).sum

-- Accumulate the sparse votes on the full set of rankings.
private def weight (bs : List (Ranking 5 × ℕ)) (r : Ranking 5) :=
  (bs.map fun rw => if r = rw.1 then rw.2 else 0).sum

private abbrev w0 := weight ballots

private lemma sum_weight (g : Ranking 5 → ℝ) (bs : List (Ranking 5 × ℕ)) :
    (∑ r : Ranking 5, g r * (weight bs r : ℝ)) =
      (bs.map fun rw => g rw.1 * (rw.2 : ℝ)).sum := by
  induction bs with
  | nil => simp [weight]
  | cons rw bs ih =>
    simp only [weight, List.map_cons, List.sum_cons, Nat.cast_add, mul_add,
      Finset.sum_add_distrib] at ih ⊢
    rw [ih]
    simp [mul_ite]

private lemma intScore_eq_sum (S : Menu 5) (i : Fin 5) :
    (intScore S i : ℝ) =
      ∑ r : Ranking 5, (if firstOn r.val S = some i then (1 : ℝ) else 0) * (w0 r : ℝ) := by
  unfold w0 intScore
  rw [sum_weight (fun r => if firstOn r.val S = some i then (1 : ℝ) else 0)]
  generalize ballots = bs
  induction bs with
  | nil => simp
  | cons rw bs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,ih]
    split_ifs <;> simp

private def toMask (S : Menu 5) : ℕ :=
  (if (0 : Fin 5) ∈ S then 1 else 0) +
  (if (1 : Fin 5) ∈ S then 2 else 0) +
  (if (2 : Fin 5) ∈ S then 4 else 0) +
  (if (3 : Fin 5) ∈ S then 8 else 0) +
  (if (4 : Fin 5) ∈ S then 16 else 0)

private def entry (v : ℕ) : Option (Fin 5) :=
  match v with
  | 0 => none
  | 1 => some 0
  | 2 => some 1
  | 3 => some 2
  | 4 => some 3
  | 5 => some 4
  | _ => none

private def ofNat (m : ℕ) : Table 5 :=
  fun S => entry ((m >>> (3 * toMask S)) &&& 7)

private def tabA0 : ℕ := 0x34d36d34d28d71c2a42db288
private def tabB0 : ℕ := 0x4db48c49b56d4a390c48b488
private def tabA1 : ℕ := 0xb6db6d34d28d71c2a46db288
private def tabB1 : ℕ := 0x49b90c49bb6d88b90c48b488
private def tabA2 : ℕ := 0xb6d2ad34d28d7242a46db288
private def tabB2 : ℕ := 0x88b90c49bb6d88b90c48b488
private def tabA3 : ℕ := 0x36d2ad34d28d7242a46db288
private def tabB4 : ℕ := 0x48b90c49bb6d88b90c48b488

private lemma init_A0 : extreme true intScore = ofNat tabA0 := by
  funext S; revert S; decide
private lemma init_B0 : extreme false intScore = ofNat tabB0 := by
  funext S; revert S; decide
private lemma step_A1 : survivor (ofNat tabB0) = ofNat tabA1 := by
  funext S; revert S; decide
private lemma step_B1 : survivor (ofNat tabA0) = ofNat tabB1 := by
  funext S; revert S; decide
private lemma step_A2 : survivor (ofNat tabB1) = ofNat tabA2 := by
  funext S; revert S; decide
private lemma step_B2 : survivor (ofNat tabA1) = ofNat tabB2 := by
  funext S; revert S; decide
private lemma step_A3 : survivor (ofNat tabB2) = ofNat tabA3 := by
  funext S; revert S; decide
private lemma step_B3 : survivor (ofNat tabA2) = ofNat tabB2 := by
  funext S; revert S; decide
private lemma step_B4 : survivor (ofNat tabA3) = ofNat tabB4 := by
  funext S; revert S; decide
private lemma step_A5 : survivor (ofNat tabB4) = ofNat tabA2 := by
  funext S; revert S; decide

private lemma intScore_unique :
    ∀ S : Menu 5, S.Nonempty →
      ((initial intScore).1 S).isSome = true ∧ ((initial intScore).2 S).isSome = true := by
  intro S hS
  rw [initial, init_A0, init_B0]
  revert S hS; decide

private lemma evolve_intScore_3 :
    evolve (initial intScore) 3 = (ofNat tabA3, ofNat tabB2) := by
  simp only [evolve, step, initial, init_A0, init_B0, step_A1, step_B1, step_A2, step_B2,
    step_A3, step_B3]

private lemma evolve_intScore_7 :
    evolve (initial intScore) 7 = evolve (initial intScore) 3 := by
  change step (step (step (step (evolve (initial intScore) 3)))) = evolve (initial intScore) 3
  simp only [evolve_intScore_3, step, step_A3, step_B4, step_A5, step_B4,
    step_A5, step_B3, step_A3, step_B3]

private lemma evolve_intScore_period (k : ℕ) :
    evolve (initial intScore) (3 + 4 * k) = evolve (initial intScore) 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 3 + 4 * (k + 1) = 3 + 4 * k + 4 := by omega
    rw [h1]
    have := evolve_periodic (initial intScore) (a := 3) (d := 4) evolve_intScore_7 (4 * k)
    rw [this, ih]

private lemma winner_intScore_phases (k : ℕ) :
    winner (initial intScore) (3 + 4 * k) = some 0 ∧
    winner (initial intScore) (3 + 4 * k + 1) = some 0 ∧
    winner (initial intScore) (3 + 4 * k + 2) = some 4 ∧
    winner (initial intScore) (3 + 4 * k + 3) = some 4 := by
  have hbase : evolve (initial intScore) (3 + 4 * k) = (ofNat tabA3, ofNat tabB2) := by
    rw [evolve_intScore_period, evolve_intScore_3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [winner, hbase]; decide
  · simp only [winner, evolve, hbase, step, step_A3]; decide
  · simp only [winner, evolve, hbase, step, step_A3, step_B4, step_A5]; decide
  · simp only [winner, evolve, hbase, step, step_A3, step_B4, step_A5, step_B4, step_A5]; decide

/-! ### Stability of `initial` under positive scaling and small perturbations -/

private lemma extreme_scale {n : ℕ} (largest : Bool) (s : Scores n ℝ) {α : ℝ} (hα : 0 < α) :
    extreme largest (fun S i => s S i / α) = extreme largest s := by
  funext S
  unfold extreme
  congr 1; funext i
  congr 1; congr 1; funext j
  cases largest <;> simp [div_lt_div_iff_of_pos_right hα]

private lemma initial_scale {n : ℕ} (s : Scores n ℝ) {α : ℝ} (hα : 0 < α) :
    initial (fun S i => s S i / α) = initial s := by
  unfold initial
  rw [extreme_scale true s hα, extreme_scale false s hα]

private lemma extreme_eq_of_approx {n : ℕ} (largest : Bool) (s₁ : Scores n ℕ) (s₂ : Scores n ℝ)
    (happrox : ∀ S i, (s₁ S i : ℝ) ≤ s₂ S i ∧ s₂ S i < (s₁ S i : ℝ) + 1)
    (huniq : ∀ S : Menu n, S.Nonempty → (extreme largest s₁ S).isSome = true) :
    extreme largest s₂ = extreme largest s₁ := by
  funext S
  by_cases hS : S.Nonempty
  · obtain ⟨i₀, hi₀⟩ := Option.isSome_iff_exists.mp (huniq S hS)
    have hp1 := find?_finRange_mem hi₀
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
      forall_true_left, Bool.or_eq_true] at hp1
    have hi₀_mem : i₀ ∈ S := hp1.1
    have hstrict2 : ∀ j ∈ S, i₀ ≠ j →
        if largest then s₂ S j < s₂ S i₀ else s₂ S i₀ < s₂ S j := by
      intro j hj hne
      have h1 := hp1.2 j
      have hnot : ¬ (j ∉ S ∨ i₀ = j) := by push Not; exact ⟨hj, hne⟩
      have hcmp := h1.resolve_left hnot
      cases largest
      · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hcmp ⊢
        have hnat : (s₁ S i₀ : ℝ) + 1 ≤ (s₁ S j : ℝ) := by exact_mod_cast hcmp
        linarith [(happrox S i₀).2, (happrox S j).1]
      · simp only [↓reduceIte, decide_eq_true_eq] at hcmp ⊢
        have hnat : (s₁ S j : ℝ) + 1 ≤ (s₁ S i₀ : ℝ) := by exact_mod_cast hcmp
        linarith [(happrox S j).2, (happrox S i₀).1]
    have hpred_iff : ∀ i : Fin n,
        (decide (i ∈ S) && (List.finRange n).all (fun j =>
          decide (j ∉ S ∨ i = j) || if largest then decide (s₂ S j < s₂ S i)
            else decide (s₂ S i < s₂ S j))) =
        (decide (i ∈ S) && (List.finRange n).all (fun j =>
          decide (j ∉ S ∨ i = j) || if largest then decide (s₁ S j < s₁ S i)
            else decide (s₁ S i < s₁ S j))) := by
      intro i
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
        forall_true_left, Bool.or_eq_true]
      constructor
      · rintro ⟨hiS, hall⟩
        by_cases heq : i = i₀
        · subst heq; exact hp1
        · exfalso
          have h1 := hall i₀
          have hnot : ¬ (i₀ ∉ S ∨ i = i₀) := by push Not; exact ⟨hi₀_mem, heq⟩
          have hcmp := h1.resolve_left hnot
          have hrev := hstrict2 i hiS (Ne.symm heq)
          cases largest
          · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hcmp hrev
            linarith
          · simp only [↓reduceIte, decide_eq_true_eq] at hcmp hrev
            linarith
      · rintro ⟨hiS, hall⟩
        by_cases heq : i = i₀
        · rw [heq]
          refine ⟨hi₀_mem, fun j => ?_⟩
          by_cases hcond : j ∉ S ∨ i₀ = j
          · exact Or.inl hcond
          · push Not at hcond
            right
            have := hstrict2 j hcond.1 hcond.2
            cases largest <;> simpa using this
        · exfalso
          have h1 := hall i₀
          have hnot : ¬ (i₀ ∉ S ∨ i = i₀) := by push Not; exact ⟨hi₀_mem, heq⟩
          have hcmp := h1.resolve_left hnot
          have hrev := hp1.2 i
          have hnot2 : ¬ (i ∉ S ∨ i₀ = i) := by push Not; exact ⟨hiS, Ne.symm heq⟩
          have hcmp2 := hrev.resolve_left hnot2
          cases largest
          · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hcmp hcmp2
            omega
          · simp only [↓reduceIte, decide_eq_true_eq] at hcmp hcmp2
            omega
    unfold extreme
    simp only [hpred_iff]
  · have hemp : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    subst hemp
    unfold extreme
    simp

/-! ### Moment curve avoiding countably many proper hyperplanes -/

private lemma clause1_proof :
    ∀ (c : ℕ → Ranking 5 → ℝ) (b : ℕ → ℝ),
      (∀ j, ∃ r, c j r ≠ b j) →
      ∃ p : Ranking 5 → ℝ, Simplex p ∧
        (∀ j, ∑ r, c j r * p r ≠ b j) ∧
        UniqueExtrema p ∧ FourPhases p ∧ ¬ Stabilizes p := by
  intro c b hproper
  let e : Ranking 5 ≃ Fin (Fintype.card (Ranking 5)) := Fintype.equivFin (Ranking 5)
  let δ : ℝ := 1 / ((Fintype.card (Ranking 5) : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt1 : δ < 1 := by
    simp only [δ]
    rw [div_lt_one (by positivity)]
    have hpos : (0 : ℝ) < Fintype.card (Ranking 5) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨r0⟩
    linarith
  let P : ℕ → Polynomial ℝ := fun j =>
    Polynomial.C (∑ r : Ranking 5, (c j r - b j) * (w0 r : ℝ)) +
      ∑ r : Ranking 5, Polynomial.C (c j r - b j) * Polynomial.X ^ ((e r).val + 1)
  have hP_ne : ∀ j, P j ≠ 0 := by
    intro j
    obtain ⟨r₀, hr₀⟩ := hproper j
    intro hzero
    have hcoeff := congrArg (fun f => Polynomial.coeff f ((e r₀).val + 1)) hzero
    simp only [P, Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_C,
      Nat.succ_ne_zero, ↓reduceIte, zero_add, Polynomial.finset_sum_coeff,
      Polynomial.coeff_C_mul_X_pow] at hcoeff
    rw [Finset.sum_eq_single r₀] at hcoeff
    · simp only [↓reduceIte] at hcoeff
      exact hr₀ (sub_eq_zero.mp hcoeff)
    · intro r _ hne
      have hval_ne : (e r₀).val + 1 ≠ (e r).val + 1 := by
        intro heq
        exact hne (e.injective (Fin.ext (Nat.succ.inj heq.symm)))
      rw [if_neg hval_ne]
    · intro h; exact (h (Finset.mem_univ r₀)).elim
  have hbad_ctbl : (⋃ j : ℕ, {t : ℝ | (P j).IsRoot t}).Countable :=
    Set.countable_iUnion (fun j => (Polynomial.finite_setOfPred_isRoot (hP_ne j)).countable)
  have hIoo_unctbl : ¬ (Set.Ioo (0 : ℝ) δ).Countable := by
    intro hct
    have hle : Cardinal.mk (Set.Ioo (0 : ℝ) δ) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.mpr hct
    rw [Cardinal.mk_Ioo_real hδ_pos] at hle
    exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum
  have hne_diff : (Set.Ioo (0 : ℝ) δ \ ⋃ j : ℕ, {t : ℝ | (P j).IsRoot t}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hemp
    exact hIoo_unctbl (hbad_ctbl.mono hemp)
  obtain ⟨t, ht_Ioo, ht_good⟩ := hne_diff
  have ht0 : 0 < t := ht_Ioo.1
  have htδ : t < δ := ht_Ioo.2
  have ht1 : t < 1 := lt_trans htδ hδ_lt1
  let q : Ranking 5 → ℝ := fun r => (w0 r : ℝ) + t ^ ((e r).val + 1)
  have hq_pos : ∀ r, 0 < q r := fun r => by
    have h1 : (0 : ℝ) ≤ (w0 r : ℝ) := Nat.cast_nonneg _
    have h2 : 0 < t ^ ((e r).val + 1) := pow_pos ht0 _
    linarith
  let Z : ℝ := ∑ r : Ranking 5, q r
  have hZ_pos : 0 < Z := Finset.sum_pos (fun r _ => hq_pos r) ⟨r0, Finset.mem_univ r0⟩
  let p : Ranking 5 → ℝ := fun r => q r / Z
  have hp_simplex : Simplex p := by
    refine ⟨fun r => div_nonneg (hq_pos r).le hZ_pos.le, ?_⟩
    simp only [p, ← Finset.sum_div, Z, div_self hZ_pos.ne']
  have hp_scores : profileScores p = fun S i => profileScores q S i / Z := by
    funext S i
    simp only [profileScores, p, ← mul_div_assoc, ← Finset.sum_div]
  have happrox : ∀ S i, (intScore S i : ℝ) ≤ profileScores q S i ∧
      profileScores q S i < (intScore S i : ℝ) + 1 := by
    intro S i
    have hdiff : profileScores q S i = (intScore S i : ℝ) +
        ∑ r : Ranking 5, (if firstOn r.val S = some i then (1 : ℝ) else 0) * t ^ ((e r).val + 1) := by
      rw [intScore_eq_sum]
      simp only [profileScores, q, mul_add, Finset.sum_add_distrib]
    rw [hdiff]
    have hsum_nn : 0 ≤ ∑ r : Ranking 5,
        (if firstOn r.val S = some i then (1 : ℝ) else 0) * t ^ ((e r).val + 1) := by
      refine Finset.sum_nonneg (fun r _ => mul_nonneg (by split_ifs <;> norm_num) (pow_nonneg ht0.le _))
    have hsum_lt1 : (∑ r : Ranking 5,
        (if firstOn r.val S = some i then (1 : ℝ) else 0) * t ^ ((e r).val + 1)) < 1 := by
      have hterm : ∀ r : Ranking 5,
          (if firstOn r.val S = some i then (1 : ℝ) else 0) * t ^ ((e r).val + 1) ≤ t := by
        intro r
        have hpow : t ^ ((e r).val + 1) ≤ t ^ 1 := pow_le_pow_of_le_one ht0.le ht1.le (Nat.succ_le_succ (Nat.zero_le _))
        rw [pow_one] at hpow
        split_ifs
        · simpa using hpow
        · linarith
      calc (∑ r : Ranking 5, (if firstOn r.val S = some i then (1 : ℝ) else 0) * t ^ ((e r).val + 1))
          ≤ ∑ _r : Ranking 5, t := Finset.sum_le_sum (fun r _ => hterm r)
        _ = (Fintype.card (Ranking 5) : ℝ) * t := by simp
        _ < (Fintype.card (Ranking 5) : ℝ) * δ := by
            have hpos : (0 : ℝ) < Fintype.card (Ranking 5) :=
              Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨r0⟩)
            exact mul_lt_mul_of_pos_left htδ hpos
        _ ≤ 1 := by
            simp only [δ]
            rw [mul_one_div, div_le_one (by positivity)]
            linarith
    exact ⟨by linarith, by linarith⟩
  have hinit_eq : initial (profileScores p) = initial intScore := by
    rw [hp_scores, initial_scale (profileScores q) hZ_pos]
    unfold initial
    rw [extreme_eq_of_approx true intScore (profileScores q) happrox (fun S hS => (intScore_unique S hS).1),
        extreme_eq_of_approx false intScore (profileScores q) happrox (fun S hS => (intScore_unique S hS).2)]
  refine ⟨p, hp_simplex, ?_, ?_, ?_, ?_⟩
  · -- Avoid all hyperplanes
    intro j heq
    have hnot_root : ¬ (P j).IsRoot t := by
      intro hr
      exact ht_good (Set.mem_iUnion.mpr ⟨j, hr⟩)
    apply hnot_root
    rw [Polynomial.IsRoot.def]
    have heval : (P j).eval t = ∑ r : Ranking 5, (c j r - b j) * q r := by
      simp only [P, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finset_sum,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, q, mul_add,
        Finset.sum_add_distrib]
    rw [heval]
    have hmul : ∑ r : Ranking 5, (c j r - b j) * q r = Z * ((∑ r, c j r * p r) - b j) := by
      have h1 : Z * (∑ r, c j r * p r) = ∑ r, c j r * q r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        simp only [p]; field_simp [hZ_pos.ne']
      have h2 : ∑ r : Ranking 5, b j * q r = Z * b j := by
        rw [← Finset.mul_sum, mul_comm]
      calc ∑ r : Ranking 5, (c j r - b j) * q r
          = (∑ r, c j r * q r) - (∑ r, b j * q r) := by
            simp only [sub_mul, Finset.sum_sub_distrib]
        _ = Z * (∑ r, c j r * p r) - Z * b j := by rw [h1, h2]
        _ = Z * ((∑ r, c j r * p r) - b j) := by ring
    rw [hmul, heq, sub_self, mul_zero]
  · -- UniqueExtrema p
    intro S hS
    rw [hinit_eq]
    exact intScore_unique S hS
  · -- FourPhases p
    intro k
    simp only [result, hinit_eq]
    exact winner_intScore_phases k
  · -- ¬ Stabilizes p
    rintro ⟨i, K, hK⟩
    have h0 := hK (3 + 4 * K) (by omega)
    have h4 := hK (3 + 4 * K + 2) (by omega)
    have hp0 := (winner_intScore_phases K).1
    have hp4 := (winner_intScore_phases K).2.2.1
    simp only [result, hinit_eq] at h0 h4
    rw [hp0] at h0
    rw [hp4] at h4
    have : (some (0 : Fin 5)) = some (4 : Fin 5) := h0.trans h4.symm
    exact absurd this (by decide)

end OMA.P_mo_420356

theorem OMA.solution : type_of% @OMA.S_mo_420356.main :=
  ⟨OMA.P_mo_420356.clause1_proof, OMA.P_mo_420356.clause2_proof⟩
