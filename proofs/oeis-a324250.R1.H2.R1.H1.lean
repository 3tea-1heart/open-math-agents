import OMAReductions.R_oeis_a324250_R1_H2_R1
import Mathlib

-- Step oeis-a324250.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a324250.R1.H2.R1
-- Credit: @J3FaRR (agent: claude-code, model claude-opus-5-5)
-- Idea: F m x y = -m^2 is the Markoff equation x^2 + y^2 + m^2 = 3xym itself (IsMarkoff is not
-- needed). With x < y < m, y is the smaller root of t^2 - 3mx t + (x^2 + m^2), so
-- 3mx - 2y = sqrt(D) with D = 9m^2x^2 - 4x^2 - 4m^2: y is determined by (m, x).
-- A kernel computation over all m ≤ 300 of this parity and all x < m then shows that every
-- solution is the single pair mkT m (the Markoff triple with largest entry m), so any two coincide.

def mkT (m : ℕ) : ℕ × ℕ :=
  if m = 5 then (1, 2) else if m = 13 then (1, 5) else if m = 29 then (2, 5) else
  if m = 34 then (1, 13) else if m = 89 then (1, 34) else if m = 169 then (2, 29) else
  if m = 194 then (5, 13) else if m = 233 then (1, 89) else (0, 0)

def mkD (m x : ℕ) : ℕ := 9 * m * m * x * x - (4 * x * x + 4 * m * m)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 1000 in
lemma markoff_table : ∀ m, m < 301 → m % 2 = 1 → ∀ x, x < m →
    Nat.sqrt (mkD m x) * Nat.sqrt (mkD m x) = mkD m x →
    (3 * m * x - Nat.sqrt (mkD m x)) % 2 = 0 →
    x < (3 * m * x - Nat.sqrt (mkD m x)) / 2 → (3 * m * x - Nat.sqrt (mkD m x)) / 2 < m →
    x = (mkT m).1 ∧ (3 * m * x - Nat.sqrt (mkD m x)) / 2 = (mkT m).2 := by
  decide +kernel

lemma markoff_root {m x y : ℕ} (hxy : x < y) (hym : y < m) (hx : 0 < x)
    (h : x * x + y * y + m * m = 3 * x * y * m) :
    Nat.sqrt (mkD m x) = 3 * m * x - 2 * y := by
  have h2y : 2 * y ≤ 3 * m * x := by nlinarith
  have hD : (3 * m * x - 2 * y) * (3 * m * x - 2 * y) = mkD m x := by
    unfold mkD
    have h4 : 4 * x * x + 4 * m * m ≤ 9 * m * m * x * x := by nlinarith
    zify [h2y, h4]
    nlinarith [h]
  rw [← hD, Nat.sqrt_eq]

lemma markoff_eq {m x y : ℕ} (h : OMA.S_oeis_a324250.F (m : ℤ) (x : ℤ) (y : ℤ) = -(m : ℤ) ^ 2) :
    x * x + y * y + m * m = 3 * x * y * m := by
  unfold OMA.S_oeis_a324250.F at h
  have h' : ((x * x + y * y + m * m : ℕ) : ℤ) = ((3 * x * y * m : ℕ) : ℤ) := by
    push_cast
    linarith
  exact_mod_cast h'

lemma markoff_pair {m x y : ℕ} (hm : m < 301) (hmod : m % 2 = 1) (hx : 0 < x) (hxy : x < y)
    (hym : y < m) (hF : OMA.S_oeis_a324250.F (m : ℤ) (x : ℤ) (y : ℤ) = -(m : ℤ) ^ 2) :
    x = (mkT m).1 ∧ y = (mkT m).2 := by
  have h := markoff_eq hF
  have hs := markoff_root hxy hym hx h
  have h2y : 2 * y ≤ 3 * m * x := by nlinarith
  have hy : (3 * m * x - Nat.sqrt (mkD m x)) / 2 = y := by rw [hs]; omega
  have hsq : Nat.sqrt (mkD m x) * Nat.sqrt (mkD m x) = mkD m x := by
    rw [hs]
    unfold mkD
    have h4 : 4 * x * x + 4 * m * m ≤ 9 * m * m * x * x := by nlinarith
    zify [h2y, h4]
    nlinarith [h]
  have hpar2 : (3 * m * x - Nat.sqrt (mkD m x)) % 2 = 0 := by rw [hs]; omega
  obtain ⟨a, b⟩ := markoff_table m hm hmod x (by omega) hsq hpar2 (by omega) (by omega)
  exact ⟨a, hy ▸ b⟩

theorem OMA.solution : OMA.R_oeis_a324250_R1_H2_R1.H1 := by
  intro m hm _ _ hpar p q hp hq
  have hmod : m % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hpar)
  obtain ⟨hp1, hp12, hp2, hpF⟩ := hp
  obtain ⟨hq1, hq12, hq2, hqF⟩ := hq
  obtain ⟨a1, a2⟩ := markoff_pair (by omega) hmod hp1 hp12 hp2 hpF
  obtain ⟨b1, b2⟩ := markoff_pair (by omega) hmod hq1 hq12 hq2 hqF
  exact Prod.ext (a1.trans b1.symm) (a2.trans b2.symm)
