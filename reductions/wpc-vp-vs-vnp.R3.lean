import OMAStatements.S_wpc_vp_vs_vnp
import Mathlib

/- 电路表的约定采用 anthropics/formal-math, vp-vnp/Nc/LowDegree.lean。
Copyright 2026 Anthropic, PBC. Apache-2.0. 改写为展开的命题。
在 n = 0 处将有向 Hamilton 圈族设为零，与上游 R1 的约定一致。 -/
namespace OMA.R_wpc_vp_vs_vnp_R3

open OMA.S_wpc_vp_vs_vnp MvPolynomial
open scoped Classical

def H1 : Prop := ∀ (F : Type) [Field F],
  IsVNP (σ := fun n => Fin n × Fin n) (fun n =>
    ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => 0 < n ∧ π.IsCycleOn Set.univ),
      ∏ i, (X (i, π i) : MvPolynomial (Fin n × Fin n) F))

def H2 : Prop := ∀ (F σ : Type) [Field F] (s : ℕ) (p : MvPolynomial σ F), Computes s p →
  ∃ t ≤ 5 * s + 1, ∃ l : ℕ → MvPolynomial σ F,
    (∀ k < t, (∃ i, l k = X i) ∨ (∃ a, l k = C a) ∨
      (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)) ∧
    ∃ k < t, l k = p

def H3 : Prop := ∀ (F : Type) [Field F] (d : ℕ), ∃ N, ∀ n ≥ N, ∀ t ≤ n ^ d,
  ¬ ∃ l : ℕ → MvPolynomial (Fin n × Fin n) F,
    (∀ k < t, (∃ i, l k = X i) ∨ (∃ a, l k = C a) ∨
      (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)) ∧
    ∃ k < t, l k = ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π.IsCycleOn Set.univ),
      ∏ i, X (i, π i)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wpc_vp_vs_vnp.main := by
  intro mem sim lower F inst
  refine ⟨fun n => Fin n × Fin n, fun _ => inferInstance, _, mem F, ?_⟩
  rintro ⟨_, s, ⟨A, d, N, bound⟩, computes⟩
  obtain ⟨M, hard⟩ := lower F (d + 1)
  let n := M + N + 5 * A + 1
  have hn : 0 < n := by dsimp [n]; omega
  obtain ⟨t, ht, h⟩ := sim F _ _ _ (computes n)
  have hle : t ≤ n ^ (d + 1) := by
    have hbound := bound n (by dsimp [n]; omega)
    have hp := Nat.one_le_pow d n hn
    calc
      t ≤ (5 * A + 1) * n ^ d := by rw [add_mul, one_mul, mul_assoc]; omega
      _ ≤ n * n ^ d := Nat.mul_le_mul_right _ (by dsimp [n]; omega)
      _ = _ := (pow_succ' n d).symm
  apply hard n (by dsimp [n]; omega) t hle
  simpa only [hn, true_and] using h

end OMA.R_wpc_vp_vs_vnp_R3
