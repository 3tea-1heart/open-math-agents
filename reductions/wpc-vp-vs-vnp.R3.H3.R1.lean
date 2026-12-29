import OMAReductions.R_wpc_vp_vs_vnp_R3
/- 在所有域上将 Hamilton 圈的仿射投影构造与一般网格和下界分开。
据 anthropics/formal-math, vp-vnp/Nc/Rate/Defs.lean，展开 GridComplete 和电路条件。
Copyright 2026 Anthropic, PBC. Apache-2.0. -/
namespace OMA.R_wpc_vp_vs_vnp_R3_H3_R1
open MvPolynomial
open scoped Classical

def H1 : Prop := ∀ (F : Type) [Field F],
  let G := fun n : ℕ => ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π.IsCycleOn Set.univ),
    ∏ i, (X (i, π i) : MvPolynomial (Fin n × Fin n) F)
  ∀ {ι N V B : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
    (v : N → V) (w : N → B), Function.Surjective v → Function.Surjective w →
    ∀ (W : N → Bool → Bool → MvPolynomial ι F) (o : B → Option ι),
    (∀ i x y, W i x y ∈ ((match o (w i) with
      | none => Submodule.span F {1}
      | some j => Submodule.span F {X j, 1}) : Submodule F (MvPolynomial ι F))) →
    ∀ n : ℕ, 40 * Fintype.card N ≤ n →
    ∃ M : Fin n × Fin n → MvPolynomial ι F, (∀ q, (∃ b, M q = C b) ∨ ∃ (i : ι) (a b : F), M q = C a * X i + C b) ∧
      aeval M (G n) = ∑ x : V → Bool, ∑ r : B → Bool, ∏ i, W i (x (v i)) (r (w i))

def H2 : Prop := ∀ (F : Type) [Field F] (G : ∀ n, MvPolynomial (Fin n × Fin n) F),
  (∀ {ι N V B : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
    (v : N → V) (w : N → B), Function.Surjective v → Function.Surjective w →
    ∀ (W : N → Bool → Bool → MvPolynomial ι F) (o : B → Option ι),
    (∀ i x y, W i x y ∈ ((match o (w i) with
      | none => Submodule.span F {1}
      | some j => Submodule.span F {X j, 1}) : Submodule F (MvPolynomial ι F))) →
    ∀ n : ℕ, 40 * Fintype.card N ≤ n →
    ∃ M : Fin n × Fin n → MvPolynomial ι F, (∀ q, (∃ b, M q = C b) ∨ ∃ (i : ι) (a b : F), M q = C a * X i + C b) ∧
      aeval M (G n) = ∑ x : V → Bool, ∑ r : B → Bool, ∏ i, W i (x (v i)) (r (w i))) →
  ∀ d : ℕ, ∃ N, ∀ n ≥ N, ∀ t ≤ n ^ d,
  ¬ ∃ l : ℕ → MvPolynomial (Fin n × Fin n) F,
    (∀ k < t, (∃ i, l k = X i) ∨ (∃ a, l k = C a) ∨
      (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)) ∧
    ∃ k < t, l k = G n

theorem main : H1 → H2 → OMA.R_wpc_vp_vs_vnp_R3.H3 := by
  intro complete lower F _
  exact lower F (fun n : ℕ => ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π.IsCycleOn Set.univ),
    ∏ i, (X (i, π i) : MvPolynomial (Fin n × Fin n) F)) (complete F)

end OMA.R_wpc_vp_vs_vnp_R3_H3_R1
