import OMAReductions.R_Erdos873_erdos_873_R5_H2_R1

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

noncomputable section
open Finset Filter Real Erdos873
open scoped Classical
namespace Close873
lemma few_close (short_interval : Divisors) (δ : ℝ) (hδ : 0 < δ) :
    ∃ r : ℕ, ∀ a : ℕ → ℕ, 0 < a 0 → StrictMono a → ∀ i k : ℕ, r < k →
      (a i : ℝ) * (1 + (L a i k : ℝ)^(-δ)) < a (i+r) := by
  obtain ⟨r, hB⟩ := short_interval δ hδ
  refine ⟨r, ?_⟩
  intro a h0 ha i k hrk
  have hl : 0 < L a i k := (term_pos h0 ha _).trans_le (term_le h0 ha hrk)
  by_contra! h
  let S := (range (r+1)).image (fun j => a (i+j))
  have hi : Function.Injective (fun j => a (i+j)) := ha.injective.comp (add_right_injective i)
  have hc : S.card ≤ r := by
    apply hB (L a i k) hl (a i) (by exact_mod_cast term_pos h0 ha i)
    intro d hd
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hd
    have hj' : j ≤ r := Nat.le_of_lt_succ (mem_range.mp hj)
    exact ⟨dvd_lcm (f := fun j => a (i+j)) (mem_range.mpr (hj'.trans_lt hrk)),
      by exact_mod_cast ha.monotone (Nat.le_add_right i j),
      (Nat.cast_le.mpr (ha.monotone (Nat.add_le_add_left hj' i))).trans h⟩
  rw [show S.card = r+1 by unfold S; rw [card_image_of_injective _ hi, card_range]] at hc
  omega


end Close873

theorem OMA.solution : OMA.R_Erdos873_erdos_873_R5_H2_R1.H1 :=
  Close873.few_close
