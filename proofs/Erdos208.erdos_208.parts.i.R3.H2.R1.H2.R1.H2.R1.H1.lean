import OMAReductions.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1

/-
Erdős 208 (i) — Apache-2.0. Ported and reorganized for Lean 4.33.1.
Short-interval argument adapted from Max Guillabert, max-otc/crx-erdos-208,
Solution.lean, following Granville. The statement and the squarefree sequence
are imported from Formal Conjectures (Copyright 2025 The Formal Conjectures Authors).
Joint radical bound and its dependencies from OpenAI, openai/math, lean/OAI
@ 0a7d702ba75db81ba09de7600adeefcd637588c1, via the rational specialization
used in Peilin Liu's jsp-000737-lean @ 103c3009c4563e483cc3c9ae883917f01f048851
and the shared Erdos873 Lean 4.33.1 port. Arithmetic and tensor lemmas from
lefttosolve2/open-math-agents ABC.abc.variants.quality.R3 @ cdebf15c1181655de010ca6aef6ea326b82de276
(based on openai/math @ 25d68c071b4859f800ddbe07a3d51f37830104d2).
See the repository LICENSE. Original modules are indicated in the text.
-/

namespace Gap208
private lemma compressed {u t p : ℕ} (hu : 0 < u) (ht : t ≤ u)
    {δ : ℝ} (hp : (u : ℝ)^δ ≤ (p : ℝ)) (hd : p^2 ∣ u+t) :
    ∃ m : ℕ, 0 < m ∧ u+t ∣ m^2 ∧
      Real.log m ≤ Real.log 2 + (1-δ) * Real.log u := by
  have xu : 0 < (u : ℝ) := by positivity
  have xp : 0 < (p : ℝ) := (Real.rpow_pos_of_pos xu _).trans_le hp
  obtain ⟨q, hq⟩ := hd
  let m := p * q
  have he : u+t = p*m := by rw [hq, pow_two, mul_assoc]
  have hm : 0 < m := Nat.pos_of_dvd_of_pos (show m ∣ u+t by rw [he]; exact dvd_mul_left ..)
    (by omega)
  refine ⟨m, hm, ?_, ?_⟩
  · refine ⟨q, ?_⟩
    rw [hq]
    exact mul_pow p q 2 |>.trans (by ring)
  · have hl := Real.log_le_log (Real.rpow_pos_of_pos xu _) hp
    rw [Real.log_rpow xu] at hl
    have hu' : ((p * m : ℕ) : ℝ) ≤ 2 * (u : ℝ) := by
      rw [← he, Nat.cast_add]
      linarith [Nat.cast_le (α := ℝ) |>.mpr ht]
    rw [Nat.cast_mul] at hu'
    have hlog := Real.log_le_log (by positivity) hu'
    rw [Real.log_mul xp.ne' (by positivity), Real.log_mul (by norm_num) xu.ne'] at hlog
    linarith

end Gap208

theorem OMA.solution : OMA.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1.H1 :=
  @Gap208.compressed
