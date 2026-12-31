import OMAReductions.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1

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
/-- Escape the exceptional polynomial on independent choices of nearby offsets. -/
private lemma grid {k u : ℕ} (hu : 0 < u) {P : MvPolynomial (Fin k) ℚ}
    (hp : P ≠ 0) {T : Finset ℕ} (hT : P.totalDegree < T.card) :
    ∃ t : Fin k → ℕ, (∀ i, t i ∈ T) ∧
      MvPolynomial.aeval (fun i => -(u : ℚ) / t i) P ≠ 0 := by
  let f (t : ℕ) := -(u : ℚ) / t
  have hf : Function.Injective f := by
    intro a b hab
    have hu' : -(u : ℚ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast hu.ne')
    simp only [f, div_eq_mul_inv, mul_right_inj' hu', inv_inj, Nat.cast_inj] at hab
    exact hab
  by_contra! he
  apply hp
  apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P (fun _ => T.image f)
  · intro i
    rw [Finset.card_image_of_injective _ hf]
    exact (P.degreeOf_le_totalDegree i).trans_lt hT
  · intro x hx
    choose t ht htx using fun i => Finset.mem_image.mp (hx i)
    rw [← show f ∘ t = x from funext htx]
    exact he t ht

end Gap208

theorem OMA.solution : OMA.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1.H1 :=
  @Gap208.grid
