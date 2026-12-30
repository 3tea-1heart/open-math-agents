import OMAReductions.R_Erdos873_erdos_873_R5_H2_R1_H2_R1

/-
Erdős 873. Apache-2.0. Adapted for Lean 4.33.1 and split by proof dependencies.
Peilin Liu (with OpenAI Codex), jsp-000737-lean @ 103c3009c4563e483cc3c9ae883917f01f048851,
JSP724 and JSP737. Statement from Formal Conjectures (Copyright 2025 The Formal Conjectures Authors).
OpenAI, openai/math, lean/OAI @ 0a7d702ba75db81ba09de7600adeefcd637588c1.
Shared arithmetic and tensor library adapted from the Lean 4.33.1 port in
lefttosolve2/open-math-agents, ABC.abc.variants.quality.R3 @ cdebf15c1181655de010ca6aef6ea326b82de276
(based on openai/math @ 25d68c071b4859f800ddbe07a3d51f37830104d2).
See the repository LICENSE. Source module names are retained in comments.
-/

namespace Close873
open scoped Classical


open scoped NNRat

/-- A nonzero polynomial cannot vanish on a sufficiently large Cartesian power. -/
lemma avoid {m : ℕ} {P : MvPolynomial (Fin m) ℚ} (hP : P ≠ 0) (T : Finset ℚ)
    (hcard : P.totalDegree < T.card) :
    ∃ z : Fin m → ℚ, (∀ i, z i ∈ T) ∧ MvPolynomial.aeval z P ≠ 0 := by
  by_contra! h
  have ht : 0 < T.card := Nat.zero_lt_of_lt hcard
  have hall : ∀ z ∈ Fintype.piFinset (fun _ : Fin m => T), MvPolynomial.eval z P = 0 := by
    intro z hz
    rw [← MvPolynomial.aeval_eq_eval]
    exact h z (Fintype.mem_piFinset.mp hz)
  have hsz := MvPolynomial.schwartz_zippel_totalDegree hP T
  rw [Finset.filter_true_of_mem hall, Fintype.card_piFinset] at hsz
  have hn : (T.card : ℚ≥0) ^ m ≠ 0 := by positivity
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow,
    div_self hn] at hsz
  exact hsz.not_gt ((div_lt_one (by positivity)).mpr (by exact_mod_cast hcard))

end Close873


theorem OMA.solution : OMA.R_Erdos873_erdos_873_R5_H2_R1_H2_R1.H1 :=
  @Close873.avoid
