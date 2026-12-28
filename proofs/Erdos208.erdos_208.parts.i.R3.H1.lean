import OMAReductions.R_Erdos208_erdos_208_parts_i_R3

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

open Filter Erdos208.erdos208

theorem OMA.solution : OMA.R_Erdos208_erdos_208_parts_i_R3.H1 := by
  intro intervals
  intro ε hε
  have mono : StrictMono s := Nat.nth_strictMono Nat.squarefree_infinite
  apply Asymptotics.IsBigO.of_bound'
  filter_upwards [mono.tendsto_atTop.eventually
    (intervals ε hε)] with n h
  obtain ⟨m, hm, hlt, hle⟩ := h
  have hnext : s (n+1) ≤ m :=
    (Nat.isLeast_nth_of_infinite Nat.squarefree_infinite (n+1)).2
      ⟨hm, fun k hk => (mono.monotone (Nat.le_of_lt_succ hk)).trans_lt hlt⟩
  have hnonneg : 0 ≤ (s (n+1) : ℝ) - s n :=
    sub_nonneg.mpr (Nat.cast_le.mpr (mono.monotone (Nat.le_succ n)))
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact sub_le_iff_le_add'.mpr ((Nat.cast_le.mpr hnext).trans hle)
