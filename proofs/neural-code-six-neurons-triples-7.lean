import OMAStatements.S_neural_code_six_neurons_triples_7
import Mathlib

namespace OMA.NEURALCODESIXNEURONSTRIPLES7

open OMA.S_neural_code_six_neurons_triples_7

open OMA.S_neural_code_six_neurons_triples_7

abbrev E := EuclideanSpace ℝ (Fin 3)

def HP (a b c d : ℝ) : Set E := {p | d < a * p 0 + b * p 1 + c * p 2}

theorem HP_open (a b c d : ℝ) : IsOpen (HP a b c d) := by
  have h1 : Continuous fun p : E => a * p 0 + b * p 1 + c * p 2 := by fun_prop
  exact isOpen_lt continuous_const h1

theorem HP_convex (a b c d : ℝ) : Convex ℝ (HP a b c d) := by
  intro p hp q hq s t hs ht hst
  have hp' : d < a * p 0 + b * p 1 + c * p 2 := hp
  have hq' : d < a * q 0 + b * q 1 + c * q 2 := hq
  have h := (convex_Ioi d) (Set.mem_Ioi.2 hp') (Set.mem_Ioi.2 hq') hs ht hst
  rw [Set.mem_Ioi, smul_eq_mul, smul_eq_mul] at h
  show d < a * (s • p + t • q) 0 + b * (s • p + t • q) 1 + c * (s • p + t • q) 2
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linarith

def U : Fin 6 → Set E :=
  ![HP 0 0 1 0,
    HP 2 2 1 (-2) ∩ (HP (-2) 0 1 (-2) ∩ (HP 0 (-2) 3 0 ∩ HP 0 0 2 (-1))),
    HP (-1) 0 (-1) 1,
    HP 0 (-1) (-1) 1,
    HP 0 2 (-7) (-1) ∩ (HP 0 (-2) 7 0 ∩ (HP 4 0 12 (-1) ∩ (HP (-4) 0 (-4) (-1) ∩ HP 0 0 (-1) (-1)))),
    HP 1 1 (-1) 1]

theorem U_open (i : Fin 6) : IsOpen (U i) := by
  fin_cases i
  · exact (HP_open _ _ _ _)
  · exact (HP_open _ _ _ _).inter ((HP_open _ _ _ _).inter ((HP_open _ _ _ _).inter (HP_open _ _ _ _)))
  · exact (HP_open _ _ _ _)
  · exact (HP_open _ _ _ _)
  · exact (HP_open _ _ _ _).inter ((HP_open _ _ _ _).inter ((HP_open _ _ _ _).inter ((HP_open _ _ _ _).inter (HP_open _ _ _ _))))
  · exact (HP_open _ _ _ _)

theorem U_convex (i : Fin 6) : Convex ℝ (U i) := by
  fin_cases i
  · exact (HP_convex _ _ _ _)
  · exact (HP_convex _ _ _ _).inter ((HP_convex _ _ _ _).inter ((HP_convex _ _ _ _).inter (HP_convex _ _ _ _)))
  · exact (HP_convex _ _ _ _)
  · exact (HP_convex _ _ _ _)
  · exact (HP_convex _ _ _ _).inter ((HP_convex _ _ _ _).inter ((HP_convex _ _ _ _).inter ((HP_convex _ _ _ _).inter (HP_convex _ _ _ _))))
  · exact (HP_convex _ _ _ _)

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
  {{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {0, 2, 3}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 4, 5}, {1, 3, 4}, {2, 3, 5}, {0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5}, {1, 3}, {1, 4}, {2, 3}, {2, 5}, {3, 5}, {0}, {1}, {2}, {3}, {5}, ∅}

theorem andB {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  subst ha
  subst hb
  rfl

theorem notB (a : Bool) (h : ¬(a = true)) : (!a) = true := by
  cases a
  · rfl
  · exact absurd rfl h

theorem negB (a : Bool) (P : Prop) (h : a = true ↔ P) (hn : (!a) = true) : ¬P := by
  intro hp
  have h1 := h.2 hp
  subst h1
  exact absurd hn (by decide)

def allB (f : Bool → Bool) : Bool := f false && f true

theorem allB_spec (f : Bool → Bool) (h : allB f = true) (a : Bool) : f a = true := by
  unfold allB at h
  rw [Bool.and_eq_true] at h
  cases a
  · exact h.1
  · exact h.2

def hypB (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Bool) : Bool :=
  !(a0 && (a5 && (a6 && a12))) &&
    (!(!a0 && (a1 && (a3 && a5))) &&
    (!(!a1 && (a7 && (a9 && a10))) &&
    (!(a1 && (a3 && (a10 && a12))) &&
    (!(a0 && (a6 && a7)) &&
    (!(!a0 && (!a3 && a8)) &&
    (!(!a0 && (a2 && (a3 && a12))) &&
    (!(a5 && !a10) &&
    (!(!a7 && !a8) &&
    (!(!a2 && (a9 && a10)) &&
    (!(a0 && (a1 && (a5 && a6))) &&
    (!(a0 && (a2 && (a6 && a12))) &&
    (!(a2 && (!a4 && a9)) &&
    (!(a3 && (a5 && (a7 && a9))) &&
    !(a5 && (a8 && (a11 && a12))))))))))))))))

def chk : Bool :=
  allB fun a0 => allB fun a1 => allB fun a2 => allB fun a3 => allB fun a4 => allB fun a5 => allB fun a6 => allB fun a7 => allB fun a8 => allB fun a9 => allB fun a10 => allB fun a11 => allB fun a12 =>
    (!hypB a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 || decide (ofB ![a0, a1 && (a2 && (a3 && a4)), a5, a6, a7 && (a8 && (a9 && (a10 && a11))), a12] ∈ codeF))

theorem chk_true : chk = true := by decide +kernel

theorem table (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Bool) (h : hypB a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 = true) :
    ofB ![a0, a1 && (a2 && (a3 && a4)), a5, a6, a7 && (a8 && (a9 && (a10 && a11))), a12] ∈ codeF := by
  have e0 := allB_spec _ chk_true a0
  have e1 := allB_spec _ e0 a1
  have e2 := allB_spec _ e1 a2
  have e3 := allB_spec _ e2 a3
  have e4 := allB_spec _ e3 a4
  have e5 := allB_spec _ e4 a5
  have e6 := allB_spec _ e5 a6
  have e7 := allB_spec _ e6 a7
  have e8 := allB_spec _ e7 a8
  have e9 := allB_spec _ e8 a9
  have e10 := allB_spec _ e9 a10
  have e11 := allB_spec _ e10 a11
  have e12 := allB_spec _ e11 a12
  have h1 : (!hypB a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 || decide (ofB ![a0, a1 && (a2 && (a3 && a4)), a5, a6, a7 && (a8 && (a9 && (a10 && a11))), a12] ∈ codeF)) = true := e12
  rw [h] at h1
  have h2 : decide (ofB ![a0, a1 && (a2 && (a3 && a4)), a5, a6, a7 && (a8 && (a9 && (a10 && a11))), a12] ∈ codeF) = true := h1
  exact of_decide_eq_true h2

theorem rel (p : E) :
    ¬(p ∈ HP 0 0 1 0 ∧ p ∈ HP (-1) 0 (-1) 1 ∧ p ∈ HP 0 (-1) (-1) 1 ∧ p ∈ HP 1 1 (-1) 1) ∧
    ¬(¬(p ∈ HP 0 0 1 0) ∧ p ∈ HP 2 2 1 (-2) ∧ p ∈ HP 0 (-2) 3 0 ∧ p ∈ HP (-1) 0 (-1) 1) ∧
    ¬(¬(p ∈ HP 2 2 1 (-2)) ∧ p ∈ HP 0 2 (-7) (-1) ∧ p ∈ HP 4 0 12 (-1) ∧ p ∈ HP (-4) 0 (-4) (-1)) ∧
    ¬(p ∈ HP 2 2 1 (-2) ∧ p ∈ HP 0 (-2) 3 0 ∧ p ∈ HP (-4) 0 (-4) (-1) ∧ p ∈ HP 1 1 (-1) 1) ∧
    ¬(p ∈ HP 0 0 1 0 ∧ p ∈ HP 0 (-1) (-1) 1 ∧ p ∈ HP 0 2 (-7) (-1)) ∧
    ¬(¬(p ∈ HP 0 0 1 0) ∧ ¬(p ∈ HP 0 (-2) 3 0) ∧ p ∈ HP 0 (-2) 7 0) ∧
    ¬(¬(p ∈ HP 0 0 1 0) ∧ p ∈ HP (-2) 0 1 (-2) ∧ p ∈ HP 0 (-2) 3 0 ∧ p ∈ HP 1 1 (-1) 1) ∧
    ¬(p ∈ HP (-1) 0 (-1) 1 ∧ ¬(p ∈ HP (-4) 0 (-4) (-1))) ∧
    ¬(¬(p ∈ HP 0 2 (-7) (-1)) ∧ ¬(p ∈ HP 0 (-2) 7 0)) ∧
    ¬(¬(p ∈ HP (-2) 0 1 (-2)) ∧ p ∈ HP 4 0 12 (-1) ∧ p ∈ HP (-4) 0 (-4) (-1)) ∧
    ¬(p ∈ HP 0 0 1 0 ∧ p ∈ HP 2 2 1 (-2) ∧ p ∈ HP (-1) 0 (-1) 1 ∧ p ∈ HP 0 (-1) (-1) 1) ∧
    ¬(p ∈ HP 0 0 1 0 ∧ p ∈ HP (-2) 0 1 (-2) ∧ p ∈ HP 0 (-1) (-1) 1 ∧ p ∈ HP 1 1 (-1) 1) ∧
    ¬(p ∈ HP (-2) 0 1 (-2) ∧ ¬(p ∈ HP 0 0 2 (-1)) ∧ p ∈ HP 4 0 12 (-1)) ∧
    ¬(p ∈ HP 0 (-2) 3 0 ∧ p ∈ HP (-1) 0 (-1) 1 ∧ p ∈ HP 0 2 (-7) (-1) ∧ p ∈ HP 4 0 12 (-1)) ∧
    ¬(p ∈ HP (-1) 0 (-1) 1 ∧ p ∈ HP 0 (-2) 7 0 ∧ p ∈ HP 0 0 (-1) (-1) ∧ p ∈ HP 1 1 (-1) 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨u, v, w, t⟩
    have u' : (0 : ℝ) < 0 * p 0 + 0 * p 1 + 1 * p 2 := u
    have v' : (1 : ℝ) < (-1) * p 0 + 0 * p 1 + (-1) * p 2 := v
    have w' : (1 : ℝ) < 0 * p 0 + (-1) * p 1 + (-1) * p 2 := w
    have t' : (1 : ℝ) < 1 * p 0 + 1 * p 1 + (-1) * p 2 := t
    linarith
  · rintro ⟨u, v, w, t⟩
    have u' : ¬((0 : ℝ) < 0 * p 0 + 0 * p 1 + 1 * p 2) := u
    have v' : ((-2) : ℝ) < 2 * p 0 + 2 * p 1 + 1 * p 2 := v
    have w' : (0 : ℝ) < 0 * p 0 + (-2) * p 1 + 3 * p 2 := w
    have t' : (1 : ℝ) < (-1) * p 0 + 0 * p 1 + (-1) * p 2 := t
    linarith
  · rintro ⟨u, v, w, t⟩
    have u' : ¬(((-2) : ℝ) < 2 * p 0 + 2 * p 1 + 1 * p 2) := u
    have v' : ((-1) : ℝ) < 0 * p 0 + 2 * p 1 + (-7) * p 2 := v
    have w' : ((-1) : ℝ) < 4 * p 0 + 0 * p 1 + 12 * p 2 := w
    have t' : ((-1) : ℝ) < (-4) * p 0 + 0 * p 1 + (-4) * p 2 := t
    linarith
  · rintro ⟨u, v, w, t⟩
    have u' : ((-2) : ℝ) < 2 * p 0 + 2 * p 1 + 1 * p 2 := u
    have v' : (0 : ℝ) < 0 * p 0 + (-2) * p 1 + 3 * p 2 := v
    have w' : ((-1) : ℝ) < (-4) * p 0 + 0 * p 1 + (-4) * p 2 := w
    have t' : (1 : ℝ) < 1 * p 0 + 1 * p 1 + (-1) * p 2 := t
    linarith
  · rintro ⟨u, v, w⟩
    have u' : (0 : ℝ) < 0 * p 0 + 0 * p 1 + 1 * p 2 := u
    have v' : (1 : ℝ) < 0 * p 0 + (-1) * p 1 + (-1) * p 2 := v
    have w' : ((-1) : ℝ) < 0 * p 0 + 2 * p 1 + (-7) * p 2 := w
    linarith
  · rintro ⟨u, v, w⟩
    have u' : ¬((0 : ℝ) < 0 * p 0 + 0 * p 1 + 1 * p 2) := u
    have v' : ¬((0 : ℝ) < 0 * p 0 + (-2) * p 1 + 3 * p 2) := v
    have w' : (0 : ℝ) < 0 * p 0 + (-2) * p 1 + 7 * p 2 := w
    linarith
  · rintro ⟨u, v, w, t⟩
    have u' : ¬((0 : ℝ) < 0 * p 0 + 0 * p 1 + 1 * p 2) := u
    have v' : ((-2) : ℝ) < (-2) * p 0 + 0 * p 1 + 1 * p 2 := v
    have w' : (0 : ℝ) < 0 * p 0 + (-2) * p 1 + 3 * p 2 := w
    have t' : (1 : ℝ) < 1 * p 0 + 1 * p 1 + (-1) * p 2 := t
    linarith
  · rintro ⟨u, v⟩
    have u' : (1 : ℝ) < (-1) * p 0 + 0 * p 1 + (-1) * p 2 := u
    have v' : ¬(((-1) : ℝ) < (-4) * p 0 + 0 * p 1 + (-4) * p 2) := v
    linarith
  · rintro ⟨u, v⟩
    have u' : ¬(((-1) : ℝ) < 0 * p 0 + 2 * p 1 + (-7) * p 2) := u
    have v' : ¬((0 : ℝ) < 0 * p 0 + (-2) * p 1 + 7 * p 2) := v
    linarith
  · rintro ⟨u, v, w⟩
    have u' : ¬(((-2) : ℝ) < (-2) * p 0 + 0 * p 1 + 1 * p 2) := u
    have v' : ((-1) : ℝ) < 4 * p 0 + 0 * p 1 + 12 * p 2 := v
    have w' : ((-1) : ℝ) < (-4) * p 0 + 0 * p 1 + (-4) * p 2 := w
    linarith
  · rintro ⟨u, v, w, t⟩
    have u' : (0 : ℝ) < 0 * p 0 + 0 * p 1 + 1 * p 2 := u
    have v' : ((-2) : ℝ) < 2 * p 0 + 2 * p 1 + 1 * p 2 := v
    have w' : (1 : ℝ) < (-1) * p 0 + 0 * p 1 + (-1) * p 2 := w
    have t' : (1 : ℝ) < 0 * p 0 + (-1) * p 1 + (-1) * p 2 := t
    linarith
  · rintro ⟨u, v, w, t⟩
    have u' : (0 : ℝ) < 0 * p 0 + 0 * p 1 + 1 * p 2 := u
    have v' : ((-2) : ℝ) < (-2) * p 0 + 0 * p 1 + 1 * p 2 := v
    have w' : (1 : ℝ) < 0 * p 0 + (-1) * p 1 + (-1) * p 2 := w
    have t' : (1 : ℝ) < 1 * p 0 + 1 * p 1 + (-1) * p 2 := t
    linarith
  · rintro ⟨u, v, w⟩
    have u' : ((-2) : ℝ) < (-2) * p 0 + 0 * p 1 + 1 * p 2 := u
    have v' : ¬(((-1) : ℝ) < 0 * p 0 + 0 * p 1 + 2 * p 2) := v
    have w' : ((-1) : ℝ) < 4 * p 0 + 0 * p 1 + 12 * p 2 := w
    linarith
  · rintro ⟨u, v, w, t⟩
    have u' : (0 : ℝ) < 0 * p 0 + (-2) * p 1 + 3 * p 2 := u
    have v' : (1 : ℝ) < (-1) * p 0 + 0 * p 1 + (-1) * p 2 := v
    have w' : ((-1) : ℝ) < 0 * p 0 + 2 * p 1 + (-7) * p 2 := w
    have t' : ((-1) : ℝ) < 4 * p 0 + 0 * p 1 + 12 * p 2 := t
    linarith
  · rintro ⟨u, v, w, t⟩
    have u' : (1 : ℝ) < (-1) * p 0 + 0 * p 1 + (-1) * p 2 := u
    have v' : (0 : ℝ) < 0 * p 0 + (-2) * p 1 + 7 * p 2 := v
    have w' : ((-1) : ℝ) < 0 * p 0 + 0 * p 1 + (-1) * p 2 := w
    have t' : (1 : ℝ) < 1 * p 0 + 1 * p 1 + (-1) * p 2 := t
    linarith

theorem word_mem (σ : Finset (Fin 6)) (p : E) (h : ∀ i, p ∈ U i ↔ i ∈ σ) : σ ∈ code := by
  obtain ⟨a0, ha0⟩ := exB (p ∈ HP 0 0 1 0)
  obtain ⟨a1, ha1⟩ := exB (p ∈ HP 2 2 1 (-2))
  obtain ⟨a2, ha2⟩ := exB (p ∈ HP (-2) 0 1 (-2))
  obtain ⟨a3, ha3⟩ := exB (p ∈ HP 0 (-2) 3 0)
  obtain ⟨a4, ha4⟩ := exB (p ∈ HP 0 0 2 (-1))
  obtain ⟨a5, ha5⟩ := exB (p ∈ HP (-1) 0 (-1) 1)
  obtain ⟨a6, ha6⟩ := exB (p ∈ HP 0 (-1) (-1) 1)
  obtain ⟨a7, ha7⟩ := exB (p ∈ HP 0 2 (-7) (-1))
  obtain ⟨a8, ha8⟩ := exB (p ∈ HP 0 (-2) 7 0)
  obtain ⟨a9, ha9⟩ := exB (p ∈ HP 4 0 12 (-1))
  obtain ⟨a10, ha10⟩ := exB (p ∈ HP (-4) 0 (-4) (-1))
  obtain ⟨a11, ha11⟩ := exB (p ∈ HP 0 0 (-1) (-1))
  obtain ⟨a12, ha12⟩ := exB (p ∈ HP 1 1 (-1) 1)
  have g0 : (0 : Fin 6) ∈ σ ↔ (a0) = true := by
    rw [ha0]
    exact (h 0).symm
  have g1 : (1 : Fin 6) ∈ σ ↔ (a1 && (a2 && (a3 && a4))) = true := by
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, ha1, ha2, ha3, ha4]
    exact (h 1).symm
  have g2 : (2 : Fin 6) ∈ σ ↔ (a5) = true := by
    rw [ha5]
    exact (h 2).symm
  have g3 : (3 : Fin 6) ∈ σ ↔ (a6) = true := by
    rw [ha6]
    exact (h 3).symm
  have g4 : (4 : Fin 6) ∈ σ ↔ (a7 && (a8 && (a9 && (a10 && a11)))) = true := by
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, ha7, ha8, ha9, ha10, ha11]
    exact (h 4).symm
  have g5 : (5 : Fin 6) ∈ σ ↔ (a12) = true := by
    rw [ha12]
    exact (h 5).symm
  have hσ : σ = ofB ![a0, a1 && (a2 && (a3 && a4)), a5, a6, a7 && (a8 && (a9 && (a10 && a11))), a12] := by
    ext i
    rw [mem_ofB]
    fin_cases i
    · exact g0
    · exact g1
    · exact g2
    · exact g3
    · exact g4
    · exact g5
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14⟩ := rel p
  have k0 : (!(a0 && (a5 && (a6 && a12)))) = true := by
    refine notB _ (fun hc => ?_)
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hc
    exact r0 ⟨ha0.1 hc.1, ha5.1 hc.2.1, ha6.1 hc.2.2.1, ha12.1 hc.2.2.2⟩
  have k1 : (!(!a0 && (a1 && (a3 && a5)))) = true := by
    refine notB _ (fun hc => ?_)
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hc
    exact r1 ⟨negB a0 _ ha0 hc.1, ha1.1 hc.2.1, ha3.1 hc.2.2.1, ha5.1 hc.2.2.2⟩
  have k2 : (!(!a1 && (a7 && (a9 && a10)))) = true := by
    refine notB _ (fun hc => ?_)
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hc
    exact r2 ⟨negB a1 _ ha1 hc.1, ha7.1 hc.2.1, ha9.1 hc.2.2.1, ha10.1 hc.2.2.2⟩
  have k3 : (!(a1 && (a3 && (a10 && a12)))) = true := by
    refine notB _ (fun hc => ?_)
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hc
    exact r3 ⟨ha1.1 hc.1, ha3.1 hc.2.1, ha10.1 hc.2.2.1, ha12.1 hc.2.2.2⟩
  have k4 : (!(a0 && (a6 && a7))) = true := by
    refine notB _ (fun hc => ?_)
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    exact r4 ⟨ha0.1 hc.1, ha6.1 hc.2.1, ha7.1 hc.2.2⟩
  have k5 : (!(!a0 && (!a3 && a8))) = true := by
    refine notB _ (fun hc => ?_)
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    exact r5 ⟨negB a0 _ ha0 hc.1, negB a3 _ ha3 hc.2.1, ha8.1 hc.2.2⟩
  have k6 : (!(!a0 && (a2 && (a3 && a12)))) = true := by
    refine notB _ (fun hc => ?_)
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hc
    exact r6 ⟨negB a0 _ ha0 hc.1, ha2.1 hc.2.1, ha3.1 hc.2.2.1, ha12.1 hc.2.2.2⟩
  have k7 : (!(a5 && !a10)) = true := by
    refine notB _ (fun hc => ?_)
    rw [Bool.and_eq_true] at hc
    exact r7 ⟨ha5.1 hc.1, negB a10 _ ha10 hc.2⟩
  have k8 : (!(!a7 && !a8)) = true := by
    refine notB _ (fun hc => ?_)
    rw [Bool.and_eq_true] at hc
    exact r8 ⟨negB a7 _ ha7 hc.1, negB a8 _ ha8 hc.2⟩
  have k9 : (!(!a2 && (a9 && a10))) = true := by
    refine notB _ (fun hc => ?_)
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    exact r9 ⟨negB a2 _ ha2 hc.1, ha9.1 hc.2.1, ha10.1 hc.2.2⟩
  have k10 : (!(a0 && (a1 && (a5 && a6)))) = true := by
    refine notB _ (fun hc => ?_)
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hc
    exact r10 ⟨ha0.1 hc.1, ha1.1 hc.2.1, ha5.1 hc.2.2.1, ha6.1 hc.2.2.2⟩
  have k11 : (!(a0 && (a2 && (a6 && a12)))) = true := by
    refine notB _ (fun hc => ?_)
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hc
    exact r11 ⟨ha0.1 hc.1, ha2.1 hc.2.1, ha6.1 hc.2.2.1, ha12.1 hc.2.2.2⟩
  have k12 : (!(a2 && (!a4 && a9))) = true := by
    refine notB _ (fun hc => ?_)
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    exact r12 ⟨ha2.1 hc.1, negB a4 _ ha4 hc.2.1, ha9.1 hc.2.2⟩
  have k13 : (!(a3 && (a5 && (a7 && a9)))) = true := by
    refine notB _ (fun hc => ?_)
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hc
    exact r13 ⟨ha3.1 hc.1, ha5.1 hc.2.1, ha7.1 hc.2.2.1, ha9.1 hc.2.2.2⟩
  have k14 : (!(a5 && (a8 && (a11 && a12)))) = true := by
    refine notB _ (fun hc => ?_)
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hc
    exact r14 ⟨ha5.1 hc.1, ha8.1 hc.2.1, ha11.1 hc.2.2.1, ha12.1 hc.2.2.2⟩
  have hh : hypB a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 = true := by
    unfold hypB
    exact andB k0 (andB k1 (andB k2 (andB k3 (andB k4 (andB k5 (andB k6 (andB k7 (andB k8 (andB k9 (andB k10 (andB k11 (andB k12 (andB k13 k14)))))))))))))
  have hw := table a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 hh
  rw [hσ]
  exact hw

theorem word_real (σ : Finset (Fin 6)) (h : σ ∈ code) : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  simp only [code, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · refine ⟨!₂[((-6) : ℝ), (4 : ℝ), (3 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show ((0 : ℝ) < 0 * (-6) + 0 * 4 + 1 * 3) from by norm_num) (by decide)
    · exact iff_of_true (show (((-2) : ℝ) < 2 * (-6) + 2 * 4 + 1 * 3) ∧ ((((-2) : ℝ) < (-2) * (-6) + 0 * 4 + 1 * 3) ∧ (((0 : ℝ) < 0 * (-6) + (-2) * 4 + 3 * 3) ∧ (((-1) : ℝ) < 0 * (-6) + 0 * 4 + 2 * 3))) from by norm_num) (by decide)
    · exact iff_of_true (show ((1 : ℝ) < (-1) * (-6) + 0 * 4 + (-1) * 3) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 0 * (-6) + (-1) * 4 + (-1) * 3)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-1) : ℝ) < 0 * (-6) + 2 * 4 + (-7) * 3) ∧ (((0 : ℝ) < 0 * (-6) + (-2) * 4 + 7 * 3) ∧ ((((-1) : ℝ) < 4 * (-6) + 0 * 4 + 12 * 3) ∧ ((((-1) : ℝ) < (-4) * (-6) + 0 * 4 + (-4) * 3) ∧ (((-1) : ℝ) < 0 * (-6) + 0 * 4 + (-1) * 3))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 1 * (-6) + 1 * 4 + (-1) * 3)) from by norm_num) (by decide)
  · refine ⟨!₂[(1 : ℝ), ((-2) : ℝ), ((1/2) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show ((0 : ℝ) < 0 * 1 + 0 * (-2) + 1 * (1/2)) from by norm_num) (by decide)
    · exact iff_of_true (show (((-2) : ℝ) < 2 * 1 + 2 * (-2) + 1 * (1/2)) ∧ ((((-2) : ℝ) < (-2) * 1 + 0 * (-2) + 1 * (1/2)) ∧ (((0 : ℝ) < 0 * 1 + (-2) * (-2) + 3 * (1/2)) ∧ (((-1) : ℝ) < 0 * 1 + 0 * (-2) + 2 * (1/2)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < (-1) * 1 + 0 * (-2) + (-1) * (1/2))) from by norm_num) (by decide)
    · exact iff_of_true (show ((1 : ℝ) < 0 * 1 + (-1) * (-2) + (-1) * (1/2)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-1) : ℝ) < 0 * 1 + 2 * (-2) + (-7) * (1/2)) ∧ (((0 : ℝ) < 0 * 1 + (-2) * (-2) + 7 * (1/2)) ∧ ((((-1) : ℝ) < 4 * 1 + 0 * (-2) + 12 * (1/2)) ∧ ((((-1) : ℝ) < (-4) * 1 + 0 * (-2) + (-4) * (1/2)) ∧ (((-1) : ℝ) < 0 * 1 + 0 * (-2) + (-1) * (1/2)))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 1 * 1 + 1 * (-2) + (-1) * (1/2))) from by norm_num) (by decide)
  · refine ⟨!₂[((-1/2) : ℝ), (0 : ℝ), ((1/8) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show ((0 : ℝ) < 0 * (-1/2) + 0 * 0 + 1 * (1/8)) from by norm_num) (by decide)
    · exact iff_of_true (show (((-2) : ℝ) < 2 * (-1/2) + 2 * 0 + 1 * (1/8)) ∧ ((((-2) : ℝ) < (-2) * (-1/2) + 0 * 0 + 1 * (1/8)) ∧ (((0 : ℝ) < 0 * (-1/2) + (-2) * 0 + 3 * (1/8)) ∧ (((-1) : ℝ) < 0 * (-1/2) + 0 * 0 + 2 * (1/8)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < (-1) * (-1/2) + 0 * 0 + (-1) * (1/8))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 0 * (-1/2) + (-1) * 0 + (-1) * (1/8))) from by norm_num) (by decide)
    · exact iff_of_true (show (((-1) : ℝ) < 0 * (-1/2) + 2 * 0 + (-7) * (1/8)) ∧ (((0 : ℝ) < 0 * (-1/2) + (-2) * 0 + 7 * (1/8)) ∧ ((((-1) : ℝ) < 4 * (-1/2) + 0 * 0 + 12 * (1/8)) ∧ ((((-1) : ℝ) < (-4) * (-1/2) + 0 * 0 + (-4) * (1/8)) ∧ (((-1) : ℝ) < 0 * (-1/2) + 0 * 0 + (-1) * (1/8))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 1 * (-1/2) + 1 * 0 + (-1) * (1/8))) from by norm_num) (by decide)
  · refine ⟨!₂[(1 : ℝ), (4 : ℝ), (3 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show ((0 : ℝ) < 0 * 1 + 0 * 4 + 1 * 3) from by norm_num) (by decide)
    · exact iff_of_true (show (((-2) : ℝ) < 2 * 1 + 2 * 4 + 1 * 3) ∧ ((((-2) : ℝ) < (-2) * 1 + 0 * 4 + 1 * 3) ∧ (((0 : ℝ) < 0 * 1 + (-2) * 4 + 3 * 3) ∧ (((-1) : ℝ) < 0 * 1 + 0 * 4 + 2 * 3))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < (-1) * 1 + 0 * 4 + (-1) * 3)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 0 * 1 + (-1) * 4 + (-1) * 3)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-1) : ℝ) < 0 * 1 + 2 * 4 + (-7) * 3) ∧ (((0 : ℝ) < 0 * 1 + (-2) * 4 + 7 * 3) ∧ ((((-1) : ℝ) < 4 * 1 + 0 * 4 + 12 * 3) ∧ ((((-1) : ℝ) < (-4) * 1 + 0 * 4 + (-4) * 3) ∧ (((-1) : ℝ) < 0 * 1 + 0 * 4 + (-1) * 3))))) from by norm_num) (by decide)
    · exact iff_of_true (show ((1 : ℝ) < 1 * 1 + 1 * 4 + (-1) * 3) from by norm_num) (by decide)
  · refine ⟨!₂[((-6) : ℝ), ((-5) : ℝ), (1 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show ((0 : ℝ) < 0 * (-6) + 0 * (-5) + 1 * 1) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-2) : ℝ) < 2 * (-6) + 2 * (-5) + 1 * 1) ∧ ((((-2) : ℝ) < (-2) * (-6) + 0 * (-5) + 1 * 1) ∧ (((0 : ℝ) < 0 * (-6) + (-2) * (-5) + 3 * 1) ∧ (((-1) : ℝ) < 0 * (-6) + 0 * (-5) + 2 * 1)))) from by norm_num) (by decide)
    · exact iff_of_true (show ((1 : ℝ) < (-1) * (-6) + 0 * (-5) + (-1) * 1) from by norm_num) (by decide)
    · exact iff_of_true (show ((1 : ℝ) < 0 * (-6) + (-1) * (-5) + (-1) * 1) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-1) : ℝ) < 0 * (-6) + 2 * (-5) + (-7) * 1) ∧ (((0 : ℝ) < 0 * (-6) + (-2) * (-5) + 7 * 1) ∧ ((((-1) : ℝ) < 4 * (-6) + 0 * (-5) + 12 * 1) ∧ ((((-1) : ℝ) < (-4) * (-6) + 0 * (-5) + (-4) * 1) ∧ (((-1) : ℝ) < 0 * (-6) + 0 * (-5) + (-1) * 1))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 1 * (-6) + 1 * (-5) + (-1) * 1)) from by norm_num) (by decide)
  · refine ⟨!₂[((-9/4) : ℝ), ((9/4) : ℝ), ((3/4) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show ((0 : ℝ) < 0 * (-9/4) + 0 * (9/4) + 1 * (3/4)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-2) : ℝ) < 2 * (-9/4) + 2 * (9/4) + 1 * (3/4)) ∧ ((((-2) : ℝ) < (-2) * (-9/4) + 0 * (9/4) + 1 * (3/4)) ∧ (((0 : ℝ) < 0 * (-9/4) + (-2) * (9/4) + 3 * (3/4)) ∧ (((-1) : ℝ) < 0 * (-9/4) + 0 * (9/4) + 2 * (3/4))))) from by norm_num) (by decide)
    · exact iff_of_true (show ((1 : ℝ) < (-1) * (-9/4) + 0 * (9/4) + (-1) * (3/4)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 0 * (-9/4) + (-1) * (9/4) + (-1) * (3/4))) from by norm_num) (by decide)
    · exact iff_of_true (show (((-1) : ℝ) < 0 * (-9/4) + 2 * (9/4) + (-7) * (3/4)) ∧ (((0 : ℝ) < 0 * (-9/4) + (-2) * (9/4) + 7 * (3/4)) ∧ ((((-1) : ℝ) < 4 * (-9/4) + 0 * (9/4) + 12 * (3/4)) ∧ ((((-1) : ℝ) < (-4) * (-9/4) + 0 * (9/4) + (-4) * (3/4)) ∧ (((-1) : ℝ) < 0 * (-9/4) + 0 * (9/4) + (-1) * (3/4))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 1 * (-9/4) + 1 * (9/4) + (-1) * (3/4))) from by norm_num) (by decide)
  · refine ⟨!₂[((-4) : ℝ), (7 : ℝ), (1 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show ((0 : ℝ) < 0 * (-4) + 0 * 7 + 1 * 1) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-2) : ℝ) < 2 * (-4) + 2 * 7 + 1 * 1) ∧ ((((-2) : ℝ) < (-2) * (-4) + 0 * 7 + 1 * 1) ∧ (((0 : ℝ) < 0 * (-4) + (-2) * 7 + 3 * 1) ∧ (((-1) : ℝ) < 0 * (-4) + 0 * 7 + 2 * 1)))) from by norm_num) (by decide)
    · exact iff_of_true (show ((1 : ℝ) < (-1) * (-4) + 0 * 7 + (-1) * 1) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 0 * (-4) + (-1) * 7 + (-1) * 1)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-1) : ℝ) < 0 * (-4) + 2 * 7 + (-7) * 1) ∧ (((0 : ℝ) < 0 * (-4) + (-2) * 7 + 7 * 1) ∧ ((((-1) : ℝ) < 4 * (-4) + 0 * 7 + 12 * 1) ∧ ((((-1) : ℝ) < (-4) * (-4) + 0 * 7 + (-4) * 1) ∧ (((-1) : ℝ) < 0 * (-4) + 0 * 7 + (-1) * 1))))) from by norm_num) (by decide)
    · exact iff_of_true (show ((1 : ℝ) < 1 * (-4) + 1 * 7 + (-1) * 1) from by norm_num) (by decide)
  · refine ⟨!₂[(6 : ℝ), ((-3) : ℝ), (1 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show ((0 : ℝ) < 0 * 6 + 0 * (-3) + 1 * 1) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-2) : ℝ) < 2 * 6 + 2 * (-3) + 1 * 1) ∧ ((((-2) : ℝ) < (-2) * 6 + 0 * (-3) + 1 * 1) ∧ (((0 : ℝ) < 0 * 6 + (-2) * (-3) + 3 * 1) ∧ (((-1) : ℝ) < 0 * 6 + 0 * (-3) + 2 * 1)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < (-1) * 6 + 0 * (-3) + (-1) * 1)) from by norm_num) (by decide)
    · exact iff_of_true (show ((1 : ℝ) < 0 * 6 + (-1) * (-3) + (-1) * 1) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-1) : ℝ) < 0 * 6 + 2 * (-3) + (-7) * 1) ∧ (((0 : ℝ) < 0 * 6 + (-2) * (-3) + 7 * 1) ∧ ((((-1) : ℝ) < 4 * 6 + 0 * (-3) + 12 * 1) ∧ ((((-1) : ℝ) < (-4) * 6 + 0 * (-3) + (-4) * 1) ∧ (((-1) : ℝ) < 0 * 6 + 0 * (-3) + (-1) * 1))))) from by norm_num) (by decide)
    · exact iff_of_true (show ((1 : ℝ) < 1 * 6 + 1 * (-3) + (-1) * 1) from by norm_num) (by decide)
  · refine ⟨!₂[((-1) : ℝ), (3 : ℝ), ((7/8) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show ((0 : ℝ) < 0 * (-1) + 0 * 3 + 1 * (7/8)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-2) : ℝ) < 2 * (-1) + 2 * 3 + 1 * (7/8)) ∧ ((((-2) : ℝ) < (-2) * (-1) + 0 * 3 + 1 * (7/8)) ∧ (((0 : ℝ) < 0 * (-1) + (-2) * 3 + 3 * (7/8)) ∧ (((-1) : ℝ) < 0 * (-1) + 0 * 3 + 2 * (7/8))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < (-1) * (-1) + 0 * 3 + (-1) * (7/8))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 0 * (-1) + (-1) * 3 + (-1) * (7/8))) from by norm_num) (by decide)
    · exact iff_of_true (show (((-1) : ℝ) < 0 * (-1) + 2 * 3 + (-7) * (7/8)) ∧ (((0 : ℝ) < 0 * (-1) + (-2) * 3 + 7 * (7/8)) ∧ ((((-1) : ℝ) < 4 * (-1) + 0 * 3 + 12 * (7/8)) ∧ ((((-1) : ℝ) < (-4) * (-1) + 0 * 3 + (-4) * (7/8)) ∧ (((-1) : ℝ) < 0 * (-1) + 0 * 3 + (-1) * (7/8))))) from by norm_num) (by decide)
    · exact iff_of_true (show ((1 : ℝ) < 1 * (-1) + 1 * 3 + (-1) * (7/8)) from by norm_num) (by decide)
  · refine ⟨!₂[((3/8) : ℝ), ((-9/8) : ℝ), ((-3/16) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((0 : ℝ) < 0 * (3/8) + 0 * (-9/8) + 1 * (-3/16))) from by norm_num) (by decide)
    · exact iff_of_true (show (((-2) : ℝ) < 2 * (3/8) + 2 * (-9/8) + 1 * (-3/16)) ∧ ((((-2) : ℝ) < (-2) * (3/8) + 0 * (-9/8) + 1 * (-3/16)) ∧ (((0 : ℝ) < 0 * (3/8) + (-2) * (-9/8) + 3 * (-3/16)) ∧ (((-1) : ℝ) < 0 * (3/8) + 0 * (-9/8) + 2 * (-3/16)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < (-1) * (3/8) + 0 * (-9/8) + (-1) * (-3/16))) from by norm_num) (by decide)
    · exact iff_of_true (show ((1 : ℝ) < 0 * (3/8) + (-1) * (-9/8) + (-1) * (-3/16)) from by norm_num) (by decide)
    · exact iff_of_true (show (((-1) : ℝ) < 0 * (3/8) + 2 * (-9/8) + (-7) * (-3/16)) ∧ (((0 : ℝ) < 0 * (3/8) + (-2) * (-9/8) + 7 * (-3/16)) ∧ ((((-1) : ℝ) < 4 * (3/8) + 0 * (-9/8) + 12 * (-3/16)) ∧ ((((-1) : ℝ) < (-4) * (3/8) + 0 * (-9/8) + (-4) * (-3/16)) ∧ (((-1) : ℝ) < 0 * (3/8) + 0 * (-9/8) + (-1) * (-3/16))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 1 * (3/8) + 1 * (-9/8) + (-1) * (-3/16))) from by norm_num) (by decide)
  · refine ⟨!₂[((-2) : ℝ), (1 : ℝ), ((-3) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((0 : ℝ) < 0 * (-2) + 0 * 1 + 1 * (-3))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-2) : ℝ) < 2 * (-2) + 2 * 1 + 1 * (-3)) ∧ ((((-2) : ℝ) < (-2) * (-2) + 0 * 1 + 1 * (-3)) ∧ (((0 : ℝ) < 0 * (-2) + (-2) * 1 + 3 * (-3)) ∧ (((-1) : ℝ) < 0 * (-2) + 0 * 1 + 2 * (-3))))) from by norm_num) (by decide)
    · exact iff_of_true (show ((1 : ℝ) < (-1) * (-2) + 0 * 1 + (-1) * (-3)) from by norm_num) (by decide)
    · exact iff_of_true (show ((1 : ℝ) < 0 * (-2) + (-1) * 1 + (-1) * (-3)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-1) : ℝ) < 0 * (-2) + 2 * 1 + (-7) * (-3)) ∧ (((0 : ℝ) < 0 * (-2) + (-2) * 1 + 7 * (-3)) ∧ ((((-1) : ℝ) < 4 * (-2) + 0 * 1 + 12 * (-3)) ∧ ((((-1) : ℝ) < (-4) * (-2) + 0 * 1 + (-4) * (-3)) ∧ (((-1) : ℝ) < 0 * (-2) + 0 * 1 + (-1) * (-3)))))) from by norm_num) (by decide)
    · exact iff_of_true (show ((1 : ℝ) < 1 * (-2) + 1 * 1 + (-1) * (-3)) from by norm_num) (by decide)
  · refine ⟨!₂[((-4) : ℝ), (2 : ℝ), (3 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show ((0 : ℝ) < 0 * (-4) + 0 * 2 + 1 * 3) from by norm_num) (by decide)
    · exact iff_of_true (show (((-2) : ℝ) < 2 * (-4) + 2 * 2 + 1 * 3) ∧ ((((-2) : ℝ) < (-2) * (-4) + 0 * 2 + 1 * 3) ∧ (((0 : ℝ) < 0 * (-4) + (-2) * 2 + 3 * 3) ∧ (((-1) : ℝ) < 0 * (-4) + 0 * 2 + 2 * 3))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < (-1) * (-4) + 0 * 2 + (-1) * 3)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 0 * (-4) + (-1) * 2 + (-1) * 3)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-1) : ℝ) < 0 * (-4) + 2 * 2 + (-7) * 3) ∧ (((0 : ℝ) < 0 * (-4) + (-2) * 2 + 7 * 3) ∧ ((((-1) : ℝ) < 4 * (-4) + 0 * 2 + 12 * 3) ∧ ((((-1) : ℝ) < (-4) * (-4) + 0 * 2 + (-4) * 3) ∧ (((-1) : ℝ) < 0 * (-4) + 0 * 2 + (-1) * 3))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 1 * (-4) + 1 * 2 + (-1) * 3)) from by norm_num) (by decide)
  · refine ⟨!₂[((-6) : ℝ), ((-4) : ℝ), (3 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show ((0 : ℝ) < 0 * (-6) + 0 * (-4) + 1 * 3) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-2) : ℝ) < 2 * (-6) + 2 * (-4) + 1 * 3) ∧ ((((-2) : ℝ) < (-2) * (-6) + 0 * (-4) + 1 * 3) ∧ (((0 : ℝ) < 0 * (-6) + (-2) * (-4) + 3 * 3) ∧ (((-1) : ℝ) < 0 * (-6) + 0 * (-4) + 2 * 3)))) from by norm_num) (by decide)
    · exact iff_of_true (show ((1 : ℝ) < (-1) * (-6) + 0 * (-4) + (-1) * 3) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 0 * (-6) + (-1) * (-4) + (-1) * 3)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-1) : ℝ) < 0 * (-6) + 2 * (-4) + (-7) * 3) ∧ (((0 : ℝ) < 0 * (-6) + (-2) * (-4) + 7 * 3) ∧ ((((-1) : ℝ) < 4 * (-6) + 0 * (-4) + 12 * 3) ∧ ((((-1) : ℝ) < (-4) * (-6) + 0 * (-4) + (-4) * 3) ∧ (((-1) : ℝ) < 0 * (-6) + 0 * (-4) + (-1) * 3))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 1 * (-6) + 1 * (-4) + (-1) * 3)) from by norm_num) (by decide)
  · refine ⟨!₂[((-4) : ℝ), ((-5) : ℝ), (3 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show ((0 : ℝ) < 0 * (-4) + 0 * (-5) + 1 * 3) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-2) : ℝ) < 2 * (-4) + 2 * (-5) + 1 * 3) ∧ ((((-2) : ℝ) < (-2) * (-4) + 0 * (-5) + 1 * 3) ∧ (((0 : ℝ) < 0 * (-4) + (-2) * (-5) + 3 * 3) ∧ (((-1) : ℝ) < 0 * (-4) + 0 * (-5) + 2 * 3)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < (-1) * (-4) + 0 * (-5) + (-1) * 3)) from by norm_num) (by decide)
    · exact iff_of_true (show ((1 : ℝ) < 0 * (-4) + (-1) * (-5) + (-1) * 3) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-1) : ℝ) < 0 * (-4) + 2 * (-5) + (-7) * 3) ∧ (((0 : ℝ) < 0 * (-4) + (-2) * (-5) + 7 * 3) ∧ ((((-1) : ℝ) < 4 * (-4) + 0 * (-5) + 12 * 3) ∧ ((((-1) : ℝ) < (-4) * (-4) + 0 * (-5) + (-4) * 3) ∧ (((-1) : ℝ) < 0 * (-4) + 0 * (-5) + (-1) * 3))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 1 * (-4) + 1 * (-5) + (-1) * 3)) from by norm_num) (by decide)
  · refine ⟨!₂[((-3/2) : ℝ), ((3/2) : ℝ), ((1/2) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show ((0 : ℝ) < 0 * (-3/2) + 0 * (3/2) + 1 * (1/2)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-2) : ℝ) < 2 * (-3/2) + 2 * (3/2) + 1 * (1/2)) ∧ ((((-2) : ℝ) < (-2) * (-3/2) + 0 * (3/2) + 1 * (1/2)) ∧ (((0 : ℝ) < 0 * (-3/2) + (-2) * (3/2) + 3 * (1/2)) ∧ (((-1) : ℝ) < 0 * (-3/2) + 0 * (3/2) + 2 * (1/2))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < (-1) * (-3/2) + 0 * (3/2) + (-1) * (1/2))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 0 * (-3/2) + (-1) * (3/2) + (-1) * (1/2))) from by norm_num) (by decide)
    · exact iff_of_true (show (((-1) : ℝ) < 0 * (-3/2) + 2 * (3/2) + (-7) * (1/2)) ∧ (((0 : ℝ) < 0 * (-3/2) + (-2) * (3/2) + 7 * (1/2)) ∧ ((((-1) : ℝ) < 4 * (-3/2) + 0 * (3/2) + 12 * (1/2)) ∧ ((((-1) : ℝ) < (-4) * (-3/2) + 0 * (3/2) + (-4) * (1/2)) ∧ (((-1) : ℝ) < 0 * (-3/2) + 0 * (3/2) + (-1) * (1/2))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 1 * (-3/2) + 1 * (3/2) + (-1) * (1/2))) from by norm_num) (by decide)
  · refine ⟨!₂[((-3) : ℝ), (7 : ℝ), (2 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show ((0 : ℝ) < 0 * (-3) + 0 * 7 + 1 * 2) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-2) : ℝ) < 2 * (-3) + 2 * 7 + 1 * 2) ∧ ((((-2) : ℝ) < (-2) * (-3) + 0 * 7 + 1 * 2) ∧ (((0 : ℝ) < 0 * (-3) + (-2) * 7 + 3 * 2) ∧ (((-1) : ℝ) < 0 * (-3) + 0 * 7 + 2 * 2)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < (-1) * (-3) + 0 * 7 + (-1) * 2)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 0 * (-3) + (-1) * 7 + (-1) * 2)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-1) : ℝ) < 0 * (-3) + 2 * 7 + (-7) * 2) ∧ (((0 : ℝ) < 0 * (-3) + (-2) * 7 + 7 * 2) ∧ ((((-1) : ℝ) < 4 * (-3) + 0 * 7 + 12 * 2) ∧ ((((-1) : ℝ) < (-4) * (-3) + 0 * 7 + (-4) * 2) ∧ (((-1) : ℝ) < 0 * (-3) + 0 * 7 + (-1) * 2))))) from by norm_num) (by decide)
    · exact iff_of_true (show ((1 : ℝ) < 1 * (-3) + 1 * 7 + (-1) * 2) from by norm_num) (by decide)
  · refine ⟨!₂[((1/4) : ℝ), ((-1) : ℝ), ((-1/4) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((0 : ℝ) < 0 * (1/4) + 0 * (-1) + 1 * (-1/4))) from by norm_num) (by decide)
    · exact iff_of_true (show (((-2) : ℝ) < 2 * (1/4) + 2 * (-1) + 1 * (-1/4)) ∧ ((((-2) : ℝ) < (-2) * (1/4) + 0 * (-1) + 1 * (-1/4)) ∧ (((0 : ℝ) < 0 * (1/4) + (-2) * (-1) + 3 * (-1/4)) ∧ (((-1) : ℝ) < 0 * (1/4) + 0 * (-1) + 2 * (-1/4)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < (-1) * (1/4) + 0 * (-1) + (-1) * (-1/4))) from by norm_num) (by decide)
    · exact iff_of_true (show ((1 : ℝ) < 0 * (1/4) + (-1) * (-1) + (-1) * (-1/4)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-1) : ℝ) < 0 * (1/4) + 2 * (-1) + (-7) * (-1/4)) ∧ (((0 : ℝ) < 0 * (1/4) + (-2) * (-1) + 7 * (-1/4)) ∧ ((((-1) : ℝ) < 4 * (1/4) + 0 * (-1) + 12 * (-1/4)) ∧ ((((-1) : ℝ) < (-4) * (1/4) + 0 * (-1) + (-4) * (-1/4)) ∧ (((-1) : ℝ) < 0 * (1/4) + 0 * (-1) + (-1) * (-1/4)))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 1 * (1/4) + 1 * (-1) + (-1) * (-1/4))) from by norm_num) (by decide)
  · refine ⟨!₂[(0 : ℝ), ((-1/4) : ℝ), (0 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((0 : ℝ) < 0 * 0 + 0 * (-1/4) + 1 * 0)) from by norm_num) (by decide)
    · exact iff_of_true (show (((-2) : ℝ) < 2 * 0 + 2 * (-1/4) + 1 * 0) ∧ ((((-2) : ℝ) < (-2) * 0 + 0 * (-1/4) + 1 * 0) ∧ (((0 : ℝ) < 0 * 0 + (-2) * (-1/4) + 3 * 0) ∧ (((-1) : ℝ) < 0 * 0 + 0 * (-1/4) + 2 * 0))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < (-1) * 0 + 0 * (-1/4) + (-1) * 0)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 0 * 0 + (-1) * (-1/4) + (-1) * 0)) from by norm_num) (by decide)
    · exact iff_of_true (show (((-1) : ℝ) < 0 * 0 + 2 * (-1/4) + (-7) * 0) ∧ (((0 : ℝ) < 0 * 0 + (-2) * (-1/4) + 7 * 0) ∧ ((((-1) : ℝ) < 4 * 0 + 0 * (-1/4) + 12 * 0) ∧ ((((-1) : ℝ) < (-4) * 0 + 0 * (-1/4) + (-4) * 0) ∧ (((-1) : ℝ) < 0 * 0 + 0 * (-1/4) + (-1) * 0)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 1 * 0 + 1 * (-1/4) + (-1) * 0)) from by norm_num) (by decide)
  · refine ⟨!₂[((-6) : ℝ), ((-5) : ℝ), ((-3) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((0 : ℝ) < 0 * (-6) + 0 * (-5) + 1 * (-3))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-2) : ℝ) < 2 * (-6) + 2 * (-5) + 1 * (-3)) ∧ ((((-2) : ℝ) < (-2) * (-6) + 0 * (-5) + 1 * (-3)) ∧ (((0 : ℝ) < 0 * (-6) + (-2) * (-5) + 3 * (-3)) ∧ (((-1) : ℝ) < 0 * (-6) + 0 * (-5) + 2 * (-3))))) from by norm_num) (by decide)
    · exact iff_of_true (show ((1 : ℝ) < (-1) * (-6) + 0 * (-5) + (-1) * (-3)) from by norm_num) (by decide)
    · exact iff_of_true (show ((1 : ℝ) < 0 * (-6) + (-1) * (-5) + (-1) * (-3)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-1) : ℝ) < 0 * (-6) + 2 * (-5) + (-7) * (-3)) ∧ (((0 : ℝ) < 0 * (-6) + (-2) * (-5) + 7 * (-3)) ∧ ((((-1) : ℝ) < 4 * (-6) + 0 * (-5) + 12 * (-3)) ∧ ((((-1) : ℝ) < (-4) * (-6) + 0 * (-5) + (-4) * (-3)) ∧ (((-1) : ℝ) < 0 * (-6) + 0 * (-5) + (-1) * (-3)))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 1 * (-6) + 1 * (-5) + (-1) * (-3))) from by norm_num) (by decide)
  · refine ⟨!₂[((-6) : ℝ), (5 : ℝ), ((-3) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((0 : ℝ) < 0 * (-6) + 0 * 5 + 1 * (-3))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-2) : ℝ) < 2 * (-6) + 2 * 5 + 1 * (-3)) ∧ ((((-2) : ℝ) < (-2) * (-6) + 0 * 5 + 1 * (-3)) ∧ (((0 : ℝ) < 0 * (-6) + (-2) * 5 + 3 * (-3)) ∧ (((-1) : ℝ) < 0 * (-6) + 0 * 5 + 2 * (-3))))) from by norm_num) (by decide)
    · exact iff_of_true (show ((1 : ℝ) < (-1) * (-6) + 0 * 5 + (-1) * (-3)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 0 * (-6) + (-1) * 5 + (-1) * (-3))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-1) : ℝ) < 0 * (-6) + 2 * 5 + (-7) * (-3)) ∧ (((0 : ℝ) < 0 * (-6) + (-2) * 5 + 7 * (-3)) ∧ ((((-1) : ℝ) < 4 * (-6) + 0 * 5 + 12 * (-3)) ∧ ((((-1) : ℝ) < (-4) * (-6) + 0 * 5 + (-4) * (-3)) ∧ (((-1) : ℝ) < 0 * (-6) + 0 * 5 + (-1) * (-3)))))) from by norm_num) (by decide)
    · exact iff_of_true (show ((1 : ℝ) < 1 * (-6) + 1 * 5 + (-1) * (-3)) from by norm_num) (by decide)
  · refine ⟨!₂[(1 : ℝ), ((-1) : ℝ), ((-2) : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((0 : ℝ) < 0 * 1 + 0 * (-1) + 1 * (-2))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-2) : ℝ) < 2 * 1 + 2 * (-1) + 1 * (-2)) ∧ ((((-2) : ℝ) < (-2) * 1 + 0 * (-1) + 1 * (-2)) ∧ (((0 : ℝ) < 0 * 1 + (-2) * (-1) + 3 * (-2)) ∧ (((-1) : ℝ) < 0 * 1 + 0 * (-1) + 2 * (-2))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < (-1) * 1 + 0 * (-1) + (-1) * (-2))) from by norm_num) (by decide)
    · exact iff_of_true (show ((1 : ℝ) < 0 * 1 + (-1) * (-1) + (-1) * (-2)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-1) : ℝ) < 0 * 1 + 2 * (-1) + (-7) * (-2)) ∧ (((0 : ℝ) < 0 * 1 + (-2) * (-1) + 7 * (-2)) ∧ ((((-1) : ℝ) < 4 * 1 + 0 * (-1) + 12 * (-2)) ∧ ((((-1) : ℝ) < (-4) * 1 + 0 * (-1) + (-4) * (-2)) ∧ (((-1) : ℝ) < 0 * 1 + 0 * (-1) + (-1) * (-2)))))) from by norm_num) (by decide)
    · exact iff_of_true (show ((1 : ℝ) < 1 * 1 + 1 * (-1) + (-1) * (-2)) from by norm_num) (by decide)
  · refine ⟨!₂[((-4) : ℝ), ((-4) : ℝ), (3 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_true (show ((0 : ℝ) < 0 * (-4) + 0 * (-4) + 1 * 3) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-2) : ℝ) < 2 * (-4) + 2 * (-4) + 1 * 3) ∧ ((((-2) : ℝ) < (-2) * (-4) + 0 * (-4) + 1 * 3) ∧ (((0 : ℝ) < 0 * (-4) + (-2) * (-4) + 3 * 3) ∧ (((-1) : ℝ) < 0 * (-4) + 0 * (-4) + 2 * 3)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < (-1) * (-4) + 0 * (-4) + (-1) * 3)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 0 * (-4) + (-1) * (-4) + (-1) * 3)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-1) : ℝ) < 0 * (-4) + 2 * (-4) + (-7) * 3) ∧ (((0 : ℝ) < 0 * (-4) + (-2) * (-4) + 7 * 3) ∧ ((((-1) : ℝ) < 4 * (-4) + 0 * (-4) + 12 * 3) ∧ ((((-1) : ℝ) < (-4) * (-4) + 0 * (-4) + (-4) * 3) ∧ (((-1) : ℝ) < 0 * (-4) + 0 * (-4) + (-1) * 3))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 1 * (-4) + 1 * (-4) + (-1) * 3)) from by norm_num) (by decide)
  · refine ⟨!₂[(0 : ℝ), ((-1/2) : ℝ), (0 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((0 : ℝ) < 0 * 0 + 0 * (-1/2) + 1 * 0)) from by norm_num) (by decide)
    · exact iff_of_true (show (((-2) : ℝ) < 2 * 0 + 2 * (-1/2) + 1 * 0) ∧ ((((-2) : ℝ) < (-2) * 0 + 0 * (-1/2) + 1 * 0) ∧ (((0 : ℝ) < 0 * 0 + (-2) * (-1/2) + 3 * 0) ∧ (((-1) : ℝ) < 0 * 0 + 0 * (-1/2) + 2 * 0))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < (-1) * 0 + 0 * (-1/2) + (-1) * 0)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 0 * 0 + (-1) * (-1/2) + (-1) * 0)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-1) : ℝ) < 0 * 0 + 2 * (-1/2) + (-7) * 0) ∧ (((0 : ℝ) < 0 * 0 + (-2) * (-1/2) + 7 * 0) ∧ ((((-1) : ℝ) < 4 * 0 + 0 * (-1/2) + 12 * 0) ∧ ((((-1) : ℝ) < (-4) * 0 + 0 * (-1/2) + (-4) * 0) ∧ (((-1) : ℝ) < 0 * 0 + 0 * (-1/2) + (-1) * 0))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 1 * 0 + 1 * (-1/2) + (-1) * 0)) from by norm_num) (by decide)
  · refine ⟨!₂[((-6) : ℝ), ((-1) : ℝ), (0 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((0 : ℝ) < 0 * (-6) + 0 * (-1) + 1 * 0)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-2) : ℝ) < 2 * (-6) + 2 * (-1) + 1 * 0) ∧ ((((-2) : ℝ) < (-2) * (-6) + 0 * (-1) + 1 * 0) ∧ (((0 : ℝ) < 0 * (-6) + (-2) * (-1) + 3 * 0) ∧ (((-1) : ℝ) < 0 * (-6) + 0 * (-1) + 2 * 0)))) from by norm_num) (by decide)
    · exact iff_of_true (show ((1 : ℝ) < (-1) * (-6) + 0 * (-1) + (-1) * 0) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 0 * (-6) + (-1) * (-1) + (-1) * 0)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-1) : ℝ) < 0 * (-6) + 2 * (-1) + (-7) * 0) ∧ (((0 : ℝ) < 0 * (-6) + (-2) * (-1) + 7 * 0) ∧ ((((-1) : ℝ) < 4 * (-6) + 0 * (-1) + 12 * 0) ∧ ((((-1) : ℝ) < (-4) * (-6) + 0 * (-1) + (-4) * 0) ∧ (((-1) : ℝ) < 0 * (-6) + 0 * (-1) + (-1) * 0))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 1 * (-6) + 1 * (-1) + (-1) * 0)) from by norm_num) (by decide)
  · refine ⟨!₂[((-1) : ℝ), ((-5) : ℝ), (0 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((0 : ℝ) < 0 * (-1) + 0 * (-5) + 1 * 0)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-2) : ℝ) < 2 * (-1) + 2 * (-5) + 1 * 0) ∧ ((((-2) : ℝ) < (-2) * (-1) + 0 * (-5) + 1 * 0) ∧ (((0 : ℝ) < 0 * (-1) + (-2) * (-5) + 3 * 0) ∧ (((-1) : ℝ) < 0 * (-1) + 0 * (-5) + 2 * 0)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < (-1) * (-1) + 0 * (-5) + (-1) * 0)) from by norm_num) (by decide)
    · exact iff_of_true (show ((1 : ℝ) < 0 * (-1) + (-1) * (-5) + (-1) * 0) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-1) : ℝ) < 0 * (-1) + 2 * (-5) + (-7) * 0) ∧ (((0 : ℝ) < 0 * (-1) + (-2) * (-5) + 7 * 0) ∧ ((((-1) : ℝ) < 4 * (-1) + 0 * (-5) + 12 * 0) ∧ ((((-1) : ℝ) < (-4) * (-1) + 0 * (-5) + (-4) * 0) ∧ (((-1) : ℝ) < 0 * (-1) + 0 * (-5) + (-1) * 0))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 1 * (-1) + 1 * (-5) + (-1) * 0)) from by norm_num) (by decide)
  · refine ⟨!₂[((-1) : ℝ), (3 : ℝ), (0 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((0 : ℝ) < 0 * (-1) + 0 * 3 + 1 * 0)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-2) : ℝ) < 2 * (-1) + 2 * 3 + 1 * 0) ∧ ((((-2) : ℝ) < (-2) * (-1) + 0 * 3 + 1 * 0) ∧ (((0 : ℝ) < 0 * (-1) + (-2) * 3 + 3 * 0) ∧ (((-1) : ℝ) < 0 * (-1) + 0 * 3 + 2 * 0)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < (-1) * (-1) + 0 * 3 + (-1) * 0)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 0 * (-1) + (-1) * 3 + (-1) * 0)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-1) : ℝ) < 0 * (-1) + 2 * 3 + (-7) * 0) ∧ (((0 : ℝ) < 0 * (-1) + (-2) * 3 + 7 * 0) ∧ ((((-1) : ℝ) < 4 * (-1) + 0 * 3 + 12 * 0) ∧ ((((-1) : ℝ) < (-4) * (-1) + 0 * 3 + (-4) * 0) ∧ (((-1) : ℝ) < 0 * (-1) + 0 * 3 + (-1) * 0))))) from by norm_num) (by decide)
    · exact iff_of_true (show ((1 : ℝ) < 1 * (-1) + 1 * 3 + (-1) * 0) from by norm_num) (by decide)
  · refine ⟨!₂[((-1) : ℝ), ((-1) : ℝ), (0 : ℝ)], fun i => ?_⟩
    fin_cases i
    · exact iff_of_false (show ¬(((0 : ℝ) < 0 * (-1) + 0 * (-1) + 1 * 0)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-2) : ℝ) < 2 * (-1) + 2 * (-1) + 1 * 0) ∧ ((((-2) : ℝ) < (-2) * (-1) + 0 * (-1) + 1 * 0) ∧ (((0 : ℝ) < 0 * (-1) + (-2) * (-1) + 3 * 0) ∧ (((-1) : ℝ) < 0 * (-1) + 0 * (-1) + 2 * 0)))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < (-1) * (-1) + 0 * (-1) + (-1) * 0)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 0 * (-1) + (-1) * (-1) + (-1) * 0)) from by norm_num) (by decide)
    · exact iff_of_false (show ¬((((-1) : ℝ) < 0 * (-1) + 2 * (-1) + (-7) * 0) ∧ (((0 : ℝ) < 0 * (-1) + (-2) * (-1) + 7 * 0) ∧ ((((-1) : ℝ) < 4 * (-1) + 0 * (-1) + 12 * 0) ∧ ((((-1) : ℝ) < (-4) * (-1) + 0 * (-1) + (-4) * 0) ∧ (((-1) : ℝ) < 0 * (-1) + 0 * (-1) + (-1) * 0))))) from by norm_num) (by decide)
    · exact iff_of_false (show ¬(((1 : ℝ) < 1 * (-1) + 1 * (-1) + (-1) * 0)) from by norm_num) (by decide)

theorem main' : 
    IsConvexCode code
    := by
  refine ⟨3, U, ⟨U_open, fun σ => ⟨word_real σ, ?_⟩⟩, U_convex⟩
  rintro ⟨p, h⟩
  exact word_mem σ p h

end OMA.NEURALCODESIXNEURONSTRIPLES7

theorem OMA.solution : type_of% @OMA.S_neural_code_six_neurons_triples_7.main := by
  exact OMA.NEURALCODESIXNEURONSTRIPLES7.main'
