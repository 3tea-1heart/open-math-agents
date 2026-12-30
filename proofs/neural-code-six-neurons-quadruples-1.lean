import OMAStatements.S_neural_code_six_neurons_quadruples_1
import Mathlib

namespace OMA.NEURALCODESIXNEURONSQUADRUPLES1

open OMA.S_neural_code_six_neurons_quadruples_1

open OMA.S_neural_code_six_neurons_quadruples_1

abbrev E := EuclideanSpace ℝ (Fin 2)

def HP (a b c : ℝ) : Set E := {p | c < a * p 0 + b * p 1}

theorem HP_open (a b c : ℝ) : IsOpen (HP a b c) := by
  have h1 : Continuous fun p : E => a * p 0 + b * p 1 := by fun_prop
  exact isOpen_lt continuous_const h1

theorem HP_convex (a b c : ℝ) : Convex ℝ (HP a b c) := by
  intro p hp q hq s t hs ht hst
  have hp' : c < a * p 0 + b * p 1 := hp
  have hq' : c < a * q 0 + b * q 1 := hq
  have h := (convex_Ioi c) (Set.mem_Ioi.2 hp') (Set.mem_Ioi.2 hq') hs ht hst
  rw [Set.mem_Ioi, smul_eq_mul, smul_eq_mul] at h
  show c < a * (s • p + t • q) 0 + b * (s • p + t • q) 1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linarith

def U : Fin 6 → Set E :=
  ![HP 1 0 (-10),
    HP 1 0 (-10) ∩ HP (-1) 0 (-1),
    HP 1 0 (-1),
    HP 1 0 (-10) ∩ HP 1 1 2,
    HP 1 0 (-10) ∩ HP 1 (-1) 2,
    HP 1 0 (-10) ∩ HP (-1) 0 3]

theorem U_open (i : Fin 6) : IsOpen (U i) := by
  fin_cases i
  · exact (HP_open _ _ _)
  · exact (HP_open _ _ _).inter (HP_open _ _ _)
  · exact (HP_open _ _ _)
  · exact (HP_open _ _ _).inter (HP_open _ _ _)
  · exact (HP_open _ _ _).inter (HP_open _ _ _)
  · exact (HP_open _ _ _).inter (HP_open _ _ _)

theorem U_convex (i : Fin 6) : Convex ℝ (U i) := by
  fin_cases i
  · exact (HP_convex _ _ _)
  · exact (HP_convex _ _ _).inter (HP_convex _ _ _)
  · exact (HP_convex _ _ _)
  · exact (HP_convex _ _ _).inter (HP_convex _ _ _)
  · exact (HP_convex _ _ _).inter (HP_convex _ _ _)
  · exact (HP_convex _ _ _).inter (HP_convex _ _ _)

def ofB (b : Fin 6 → Bool) : Finset (Fin 6) := Finset.univ.filter (fun i => b i = true)

theorem mem_ofB (b : Fin 6 → Bool) (i : Fin 6) : i ∈ ofB b ↔ b i = true := by
  unfold ofB
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩

theorem exB (P : Prop) : ∃ b : Bool, (b = true ↔ P) := by
  by_cases h : P
  · exact ⟨true, ⟨fun _ => h, fun _ => rfl⟩⟩
  · exact ⟨false, ⟨fun h1 => Bool.noConfusion h1, fun h1 => absurd h1 h⟩⟩

def codeF : Finset (Finset (Fin 6)) :=
  {{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 5}, {0, 1, 4, 5}, {0, 2, 3, 4}, {0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {0, 2, 3}, {0, 2, 4}, {0, 1}, {0, 2}, ∅}

theorem table : ∀ a0 a1 a2 a3 a4 a5 : Bool,
    (¬(¬(a0 = true) ∧ a2 = true) ∧
     ¬(¬(a1 = true) ∧ ¬(a2 = true)) ∧
     ¬(a2 = true ∧ a5 = true) ∧
     ¬(a1 = true ∧ a3 = true ∧ a4 = true)) →
    ofB ![a0, a0 && a1, a2, a0 && a3, a0 && a4, a0 && a5] ∈ codeF := by
  intro a0 a1 a2 a3 a4 a5
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases a5 <;> decide +kernel

theorem rel (p : E) :
    ¬(¬(p ∈ HP 1 0 (-10)) ∧ p ∈ HP 1 0 (-1)) ∧
    ¬(¬(p ∈ HP (-1) 0 (-1)) ∧ ¬(p ∈ HP 1 0 (-1))) ∧
    ¬(p ∈ HP 1 0 (-1) ∧ p ∈ HP (-1) 0 3) ∧
    ¬(p ∈ HP (-1) 0 (-1) ∧ p ∈ HP 1 1 2 ∧ p ∈ HP 1 (-1) 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨u, v⟩
    have u' : ¬(((-10) : ℝ) < 1 * p 0 + 0 * p 1) := u
    have v' : ((-1) : ℝ) < 1 * p 0 + 0 * p 1 := v
    linarith
  · rintro ⟨u, v⟩
    have u' : ¬(((-1) : ℝ) < (-1) * p 0 + 0 * p 1) := u
    have v' : ¬(((-1) : ℝ) < 1 * p 0 + 0 * p 1) := v
    linarith
  · rintro ⟨u, v⟩
    have u' : ((-1) : ℝ) < 1 * p 0 + 0 * p 1 := u
    have v' : (3 : ℝ) < (-1) * p 0 + 0 * p 1 := v
    linarith
  · rintro ⟨u, v, w⟩
    have u' : ((-1) : ℝ) < (-1) * p 0 + 0 * p 1 := u
    have v' : (2 : ℝ) < 1 * p 0 + 1 * p 1 := v
    have w' : (2 : ℝ) < 1 * p 0 + (-1) * p 1 := w
    linarith

theorem word_mem (σ : Finset (Fin 6)) (p : E) (h : ∀ i, p ∈ U i ↔ i ∈ σ) : σ ∈ code := by
  obtain ⟨a0, ha0⟩ := exB (p ∈ HP 1 0 (-10))
  obtain ⟨a1, ha1⟩ := exB (p ∈ HP (-1) 0 (-1))
  obtain ⟨a2, ha2⟩ := exB (p ∈ HP 1 0 (-1))
  obtain ⟨a3, ha3⟩ := exB (p ∈ HP 1 1 2)
  obtain ⟨a4, ha4⟩ := exB (p ∈ HP 1 (-1) 2)
  obtain ⟨a5, ha5⟩ := exB (p ∈ HP (-1) 0 3)
  have g0 : (0 : Fin 6) ∈ σ ↔ (a0) = true := by
    rw [ha0]
    exact (h 0).symm
  have g1 : (1 : Fin 6) ∈ σ ↔ (a0 && a1) = true := by
    rw [Bool.and_eq_true, ha0, ha1]
    exact (h 1).symm
  have g2 : (2 : Fin 6) ∈ σ ↔ (a2) = true := by
    rw [ha2]
    exact (h 2).symm
  have g3 : (3 : Fin 6) ∈ σ ↔ (a0 && a3) = true := by
    rw [Bool.and_eq_true, ha0, ha3]
    exact (h 3).symm
  have g4 : (4 : Fin 6) ∈ σ ↔ (a0 && a4) = true := by
    rw [Bool.and_eq_true, ha0, ha4]
    exact (h 4).symm
  have g5 : (5 : Fin 6) ∈ σ ↔ (a0 && a5) = true := by
    rw [Bool.and_eq_true, ha0, ha5]
    exact (h 5).symm
  have hσ : σ = ofB ![a0, a0 && a1, a2, a0 && a3, a0 && a4, a0 && a5] := by
    ext i
    rw [mem_ofB]
    fin_cases i
    · exact g0
    · exact g1
    · exact g2
    · exact g3
    · exact g4
    · exact g5
  obtain ⟨r0, r1, r2, r3⟩ := rel p
  have hw := table a0 a1 a2 a3 a4 a5
    ⟨fun hc => r0 ⟨fun hw => hc.1 (ha0.2 hw), ha2.1 hc.2⟩,
     fun hc => r1 ⟨fun hw => hc.1 (ha1.2 hw), fun hw => hc.2 (ha2.2 hw)⟩,
     fun hc => r2 ⟨ha2.1 hc.1, ha5.1 hc.2⟩,
     fun hc => r3 ⟨ha1.1 hc.1, ha3.1 hc.2.1, ha4.1 hc.2.2⟩⟩
  rw [hσ]
  exact hw

theorem word_real (σ : Finset (Fin 6)) (h : σ ∈ code) : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  simp only [code, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · refine ⟨!₂[(0 : ℝ), (3 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show (((-10) : ℝ) < 1 * 0 + 0 * 3) from by norm_num) (by decide)
    · exact iff_of_true (show (((-10) : ℝ) < 1 * 0 + 0 * 3) ∧ (((-1) : ℝ) < (-1) * 0 + 0 * 3) from by norm_num) (by decide)
    · exact iff_of_true (show (((-1) : ℝ) < 1 * 0 + 0 * 3) from by norm_num) (by decide)
    · exact iff_of_true (show (((-10) : ℝ) < 1 * 0 + 0 * 3) ∧ ((2 : ℝ) < 1 * 0 + 1 * 3) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-10) : ℝ) < 1 * 0 + 0 * 3) ∧ ((2 : ℝ) < 1 * 0 + (-1) * 3)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-10) : ℝ) < 1 * 0 + 0 * 3) ∧ ((3 : ℝ) < (-1) * 0 + 0 * 3)) from by norm_num) (by decide)
  · refine ⟨!₂[(0 : ℝ), ((-14) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show (((-10) : ℝ) < 1 * 0 + 0 * (-14)) from by norm_num) (by decide)
    · exact iff_of_true (show (((-10) : ℝ) < 1 * 0 + 0 * (-14)) ∧ (((-1) : ℝ) < (-1) * 0 + 0 * (-14)) from by norm_num) (by decide)
    · exact iff_of_true (show (((-1) : ℝ) < 1 * 0 + 0 * (-14)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-10) : ℝ) < 1 * 0 + 0 * (-14)) ∧ ((2 : ℝ) < 1 * 0 + 1 * (-14))) from by norm_num) (by decide)
    · exact iff_of_true (show (((-10) : ℝ) < 1 * 0 + 0 * (-14)) ∧ ((2 : ℝ) < 1 * 0 + (-1) * (-14)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-10) : ℝ) < 1 * 0 + 0 * (-14)) ∧ ((3 : ℝ) < (-1) * 0 + 0 * (-14))) from by norm_num) (by decide)
  · refine ⟨!₂[((-9) : ℝ), (12 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show (((-10) : ℝ) < 1 * (-9) + 0 * 12) from by norm_num) (by decide)
    · exact iff_of_true (show (((-10) : ℝ) < 1 * (-9) + 0 * 12) ∧ (((-1) : ℝ) < (-1) * (-9) + 0 * 12) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-1) : ℝ) < 1 * (-9) + 0 * 12)) from by norm_num) (by decide)
    · exact iff_of_true (show (((-10) : ℝ) < 1 * (-9) + 0 * 12) ∧ ((2 : ℝ) < 1 * (-9) + 1 * 12) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-10) : ℝ) < 1 * (-9) + 0 * 12) ∧ ((2 : ℝ) < 1 * (-9) + (-1) * 12)) from by norm_num) (by decide)
    · exact iff_of_true (show (((-10) : ℝ) < 1 * (-9) + 0 * 12) ∧ ((3 : ℝ) < (-1) * (-9) + 0 * 12) from by norm_num) (by decide)
  · refine ⟨!₂[((-9) : ℝ), ((-14) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show (((-10) : ℝ) < 1 * (-9) + 0 * (-14)) from by norm_num) (by decide)
    · exact iff_of_true (show (((-10) : ℝ) < 1 * (-9) + 0 * (-14)) ∧ (((-1) : ℝ) < (-1) * (-9) + 0 * (-14)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-1) : ℝ) < 1 * (-9) + 0 * (-14))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-10) : ℝ) < 1 * (-9) + 0 * (-14)) ∧ ((2 : ℝ) < 1 * (-9) + 1 * (-14))) from by norm_num) (by decide)
    · exact iff_of_true (show (((-10) : ℝ) < 1 * (-9) + 0 * (-14)) ∧ ((2 : ℝ) < 1 * (-9) + (-1) * (-14)) from by norm_num) (by decide)
    · exact iff_of_true (show (((-10) : ℝ) < 1 * (-9) + 0 * (-14)) ∧ ((3 : ℝ) < (-1) * (-9) + 0 * (-14)) from by norm_num) (by decide)
  · refine ⟨!₂[(3 : ℝ), (0 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show (((-10) : ℝ) < 1 * 3 + 0 * 0) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-10) : ℝ) < 1 * 3 + 0 * 0) ∧ (((-1) : ℝ) < (-1) * 3 + 0 * 0)) from by norm_num) (by decide)
    · exact iff_of_true (show (((-1) : ℝ) < 1 * 3 + 0 * 0) from by norm_num) (by decide)
    · exact iff_of_true (show (((-10) : ℝ) < 1 * 3 + 0 * 0) ∧ ((2 : ℝ) < 1 * 3 + 1 * 0) from by norm_num) (by decide)
    · exact iff_of_true (show (((-10) : ℝ) < 1 * 3 + 0 * 0) ∧ ((2 : ℝ) < 1 * 3 + (-1) * 0) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-10) : ℝ) < 1 * 3 + 0 * 0) ∧ ((3 : ℝ) < (-1) * 3 + 0 * 0)) from by norm_num) (by decide)
  · refine ⟨!₂[(0 : ℝ), ((-2) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show (((-10) : ℝ) < 1 * 0 + 0 * (-2)) from by norm_num) (by decide)
    · exact iff_of_true (show (((-10) : ℝ) < 1 * 0 + 0 * (-2)) ∧ (((-1) : ℝ) < (-1) * 0 + 0 * (-2)) from by norm_num) (by decide)
    · exact iff_of_true (show (((-1) : ℝ) < 1 * 0 + 0 * (-2)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-10) : ℝ) < 1 * 0 + 0 * (-2)) ∧ ((2 : ℝ) < 1 * 0 + 1 * (-2))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-10) : ℝ) < 1 * 0 + 0 * (-2)) ∧ ((2 : ℝ) < 1 * 0 + (-1) * (-2))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-10) : ℝ) < 1 * 0 + 0 * (-2)) ∧ ((3 : ℝ) < (-1) * 0 + 0 * (-2))) from by norm_num) (by decide)
  · refine ⟨!₂[((-3) : ℝ), (6 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show (((-10) : ℝ) < 1 * (-3) + 0 * 6) from by norm_num) (by decide)
    · exact iff_of_true (show (((-10) : ℝ) < 1 * (-3) + 0 * 6) ∧ (((-1) : ℝ) < (-1) * (-3) + 0 * 6) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-1) : ℝ) < 1 * (-3) + 0 * 6)) from by norm_num) (by decide)
    · exact iff_of_true (show (((-10) : ℝ) < 1 * (-3) + 0 * 6) ∧ ((2 : ℝ) < 1 * (-3) + 1 * 6) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-10) : ℝ) < 1 * (-3) + 0 * 6) ∧ ((2 : ℝ) < 1 * (-3) + (-1) * 6)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-10) : ℝ) < 1 * (-3) + 0 * 6) ∧ ((3 : ℝ) < (-1) * (-3) + 0 * 6)) from by norm_num) (by decide)
  · refine ⟨!₂[((-3) : ℝ), ((-14) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show (((-10) : ℝ) < 1 * (-3) + 0 * (-14)) from by norm_num) (by decide)
    · exact iff_of_true (show (((-10) : ℝ) < 1 * (-3) + 0 * (-14)) ∧ (((-1) : ℝ) < (-1) * (-3) + 0 * (-14)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-1) : ℝ) < 1 * (-3) + 0 * (-14))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-10) : ℝ) < 1 * (-3) + 0 * (-14)) ∧ ((2 : ℝ) < 1 * (-3) + 1 * (-14))) from by norm_num) (by decide)
    · exact iff_of_true (show (((-10) : ℝ) < 1 * (-3) + 0 * (-14)) ∧ ((2 : ℝ) < 1 * (-3) + (-1) * (-14)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-10) : ℝ) < 1 * (-3) + 0 * (-14)) ∧ ((3 : ℝ) < (-1) * (-3) + 0 * (-14))) from by norm_num) (by decide)
  · refine ⟨!₂[((-9) : ℝ), ((-11) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show (((-10) : ℝ) < 1 * (-9) + 0 * (-11)) from by norm_num) (by decide)
    · exact iff_of_true (show (((-10) : ℝ) < 1 * (-9) + 0 * (-11)) ∧ (((-1) : ℝ) < (-1) * (-9) + 0 * (-11)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-1) : ℝ) < 1 * (-9) + 0 * (-11))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-10) : ℝ) < 1 * (-9) + 0 * (-11)) ∧ ((2 : ℝ) < 1 * (-9) + 1 * (-11))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-10) : ℝ) < 1 * (-9) + 0 * (-11)) ∧ ((2 : ℝ) < 1 * (-9) + (-1) * (-11))) from by norm_num) (by decide)
    · exact iff_of_true (show (((-10) : ℝ) < 1 * (-9) + 0 * (-11)) ∧ ((3 : ℝ) < (-1) * (-9) + 0 * (-11)) from by norm_num) (by decide)
  · refine ⟨!₂[(1 : ℝ), (2 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show (((-10) : ℝ) < 1 * 1 + 0 * 2) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-10) : ℝ) < 1 * 1 + 0 * 2) ∧ (((-1) : ℝ) < (-1) * 1 + 0 * 2)) from by norm_num) (by decide)
    · exact iff_of_true (show (((-1) : ℝ) < 1 * 1 + 0 * 2) from by norm_num) (by decide)
    · exact iff_of_true (show (((-10) : ℝ) < 1 * 1 + 0 * 2) ∧ ((2 : ℝ) < 1 * 1 + 1 * 2) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-10) : ℝ) < 1 * 1 + 0 * 2) ∧ ((2 : ℝ) < 1 * 1 + (-1) * 2)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-10) : ℝ) < 1 * 1 + 0 * 2) ∧ ((3 : ℝ) < (-1) * 1 + 0 * 2)) from by norm_num) (by decide)
  · refine ⟨!₂[(1 : ℝ), ((-14) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show (((-10) : ℝ) < 1 * 1 + 0 * (-14)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-10) : ℝ) < 1 * 1 + 0 * (-14)) ∧ (((-1) : ℝ) < (-1) * 1 + 0 * (-14))) from by norm_num) (by decide)
    · exact iff_of_true (show (((-1) : ℝ) < 1 * 1 + 0 * (-14)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-10) : ℝ) < 1 * 1 + 0 * (-14)) ∧ ((2 : ℝ) < 1 * 1 + 1 * (-14))) from by norm_num) (by decide)
    · exact iff_of_true (show (((-10) : ℝ) < 1 * 1 + 0 * (-14)) ∧ ((2 : ℝ) < 1 * 1 + (-1) * (-14)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-10) : ℝ) < 1 * 1 + 0 * (-14)) ∧ ((3 : ℝ) < (-1) * 1 + 0 * (-14))) from by norm_num) (by decide)
  · refine ⟨!₂[((-3) : ℝ), ((-5) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show (((-10) : ℝ) < 1 * (-3) + 0 * (-5)) from by norm_num) (by decide)
    · exact iff_of_true (show (((-10) : ℝ) < 1 * (-3) + 0 * (-5)) ∧ (((-1) : ℝ) < (-1) * (-3) + 0 * (-5)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-1) : ℝ) < 1 * (-3) + 0 * (-5))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-10) : ℝ) < 1 * (-3) + 0 * (-5)) ∧ ((2 : ℝ) < 1 * (-3) + 1 * (-5))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-10) : ℝ) < 1 * (-3) + 0 * (-5)) ∧ ((2 : ℝ) < 1 * (-3) + (-1) * (-5))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-10) : ℝ) < 1 * (-3) + 0 * (-5)) ∧ ((3 : ℝ) < (-1) * (-3) + 0 * (-5))) from by norm_num) (by decide)
  · refine ⟨!₂[(1 : ℝ), ((-1) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show (((-10) : ℝ) < 1 * 1 + 0 * (-1)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-10) : ℝ) < 1 * 1 + 0 * (-1)) ∧ (((-1) : ℝ) < (-1) * 1 + 0 * (-1))) from by norm_num) (by decide)
    · exact iff_of_true (show (((-1) : ℝ) < 1 * 1 + 0 * (-1)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-10) : ℝ) < 1 * 1 + 0 * (-1)) ∧ ((2 : ℝ) < 1 * 1 + 1 * (-1))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-10) : ℝ) < 1 * 1 + 0 * (-1)) ∧ ((2 : ℝ) < 1 * 1 + (-1) * (-1))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-10) : ℝ) < 1 * 1 + 0 * (-1)) ∧ ((3 : ℝ) < (-1) * 1 + 0 * (-1))) from by norm_num) (by decide)
  · refine ⟨!₂[((-14) : ℝ), ((-14) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬((((-10) : ℝ) < 1 * (-14) + 0 * (-14))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-10) : ℝ) < 1 * (-14) + 0 * (-14)) ∧ (((-1) : ℝ) < (-1) * (-14) + 0 * (-14))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-1) : ℝ) < 1 * (-14) + 0 * (-14))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-10) : ℝ) < 1 * (-14) + 0 * (-14)) ∧ ((2 : ℝ) < 1 * (-14) + 1 * (-14))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-10) : ℝ) < 1 * (-14) + 0 * (-14)) ∧ ((2 : ℝ) < 1 * (-14) + (-1) * (-14))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-10) : ℝ) < 1 * (-14) + 0 * (-14)) ∧ ((3 : ℝ) < (-1) * (-14) + 0 * (-14))) from by norm_num) (by decide)

theorem main' : 
    IsConvexCode code
    := by
  refine ⟨2, U, ⟨U_open, fun σ => ⟨word_real σ, ?_⟩⟩, U_convex⟩
  rintro ⟨p, h⟩
  exact word_mem σ p h

end OMA.NEURALCODESIXNEURONSQUADRUPLES1

theorem OMA.solution : type_of% @OMA.S_neural_code_six_neurons_quadruples_1.main := by
  exact OMA.NEURALCODESIXNEURONSQUADRUPLES1.main'
