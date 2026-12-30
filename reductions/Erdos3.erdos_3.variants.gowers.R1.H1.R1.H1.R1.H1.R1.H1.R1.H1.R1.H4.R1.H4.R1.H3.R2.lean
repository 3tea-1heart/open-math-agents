import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
import Mathlib

namespace OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R2
open Finset Real
open scoped Classical

private theorem normRow (N a : ℕ) (h : ℕ → ℝ) (u : ℕ → ℂ)
    (hh : ∀ x, |h x| ≤ 1) (hu : ∀ x, ‖u x‖ ≤ 1) :
    ‖∑ x ∈ Icc 1 N, ((h x * h (x+a) : ℝ) : ℂ) * u x‖ ≤ (N : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ Icc 1 N, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro x _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have hp : |h x| * |h (x+a)| ≤ 1 := by
        simpa using mul_le_mul (hh x) (hh (x+a)) (abs_nonneg _) zero_le_one
      simpa using mul_le_mul hp (hu x) (norm_nonneg _) zero_le_one
    _ = N := by simp [Nat.card_Icc]

private theorem manyRows (N : ℕ) (hN : 3 ≤ N) (H : Finset ℕ)
    (sub : H ⊆ Icc 1 (N - 1)) (f : ℕ → ℝ) (t : ℝ) (ht : 0 < t)
    (bd : ∀ a ∈ H, f a ≤ N) (mass : 2 * t * (N : ℝ)^2 ≤ ∑ a ∈ H, f a) :
    ∃ S : Finset ℕ, S ⊆ H ∧ t * N ≤ S.card ∧ ∀ a ∈ S, t * N ≤ f a := by
  let S := H.filter (fun a => t * (N : ℝ) ≤ f a)
  have hsub : H ⊆ Finset.range N := by
    intro a ha
    have h := (Finset.mem_Icc.mp (sub ha)).2
    exact Finset.mem_range.mpr (by omega)
  have hc₀ : H.card ≤ N := by simpa using Finset.card_le_card hsub
  have hc : (H.card : ℝ) ≤ N := by exact_mod_cast hc₀
  have hm : (∑ a ∈ H, f a) ≤ (S.card : ℝ) * N + (H.card : ℝ) * (t * N) := calc
    _ ≤ ∑ a ∈ H, ((if t * (N : ℝ) ≤ f a then (N : ℝ) else 0) + t * N) := by
      apply Finset.sum_le_sum
      intro a ha
      by_cases hh : t * (N : ℝ) ≤ f a
      · rw [if_pos hh]
        exact (bd a ha).trans (le_add_of_nonneg_right (by positivity))
      · simpa only [if_neg hh, zero_add] using (lt_of_not_ge hh).le
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp [S, nsmul_eq_mul]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlim : (t * (N : ℝ)) * N ≤ (S.card : ℝ) * N := by
    have hh := mul_le_mul_of_nonneg_right hc (show 0 ≤ t * (N : ℝ) by positivity)
    nlinarith only [mass, hm, hh]
  exact ⟨S, fun _ ha => (Finset.mem_filter.mp ha).1,
    le_of_not_gt (fun hlt => (not_lt_of_ge hlim) (mul_lt_mul_of_pos_right hlt hNpos)), fun _ ha => (Finset.mem_filter.mp ha).2⟩

-- Averaged linearization in the abelian and higher-step regimes.
def H1 : Prop := ∀ s : ℕ, s = 1 → ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ,
  ∀ (N b : ℕ) (M ρ : ℝ) (h : ℕ → ℝ) (H : Finset ℕ),
  let Mat (t k : ℕ) := Matrix (Fin (t + 1) × Fin k) (Fin (t + 1) × Fin k) ℝ
  ∀ (Fc : Mat s b → ℂ) (ξ : Fin b → Fin b → ℤ),
  3 ≤ N → 1 ≤ b → 1 ≤ M → 0 < ρ → ρ ≤ 1 → (∀ x, |h x| ≤ 1) →
  (∀ x ∉ Icc 1 N, h x = 0) → H ⊆ Icc 1 (N - 1) →
  let U (t k : ℕ) (A : Mat t k) := (∀ i j p q, j < i → A (i, p) (j, q) = 0) ∧
    (∀ i p q, A (i, p) (i, q) = if p = q then 1 else 0)
  let Fp (t k : ℕ) (L : ℝ) (f : Mat t k → ℂ) := (∀ X, U t k X → ‖f X‖ ≤ 1) ∧
    (∀ X γ, U t k X → U t k γ → (∀ u v, ∃ z : ℤ, γ u v = z) → f (X * γ) = f X) ∧
    (∀ X E', U t k X → U t k E' → ∀ d ≥ 0, (∀ u v, |(E' - 1) u v| ≤ d) → ‖f (E' * X) - f X‖ ≤ L * d)
  let CM (v : Fin b → Fin b → ℝ) : Mat s b :=
    fun a c => (if a = c then 1 else 0) + (if a.1.val = 0 ∧ c.1.val = s then v a.2 c.2 else 0)
  Fp s b M Fc → (∀ p q, |(ξ p q : ℝ)| ≤ M) → (∃ p q, ξ p q ≠ 0) →
  (∀ X, U s b X → ∀ v, Fc (CM v * X) =
    Complex.exp (((2 * Real.pi * ∑ p, ∑ q, (ξ p q : ℝ) * v p q : ℝ) : ℂ) * Complex.I) * Fc X) →
  ∀ g : ℕ → ℕ → Mat s b, (∀ a ∈ H, (∀ n, U s b (g a n)) ∧
    (∀ i j, i < j → ∀ p q, ∃ Q : Polynomial ℝ, Q.natDegree ≤ j.val - i.val ∧
      ∀ n, g a n (i, p) (j, q) = Q.eval (n : ℝ))) →
  ρ * (N : ℝ)^2 ≤ ∑ a ∈ H, ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * Fc (g a x)‖ →
  let E := C * ((b : ℝ) + log M + log (1 / ρ) + 1) ^ D
  exp E < N → let b1 := ⌊E⌋₊ + 1
  ∃ (G : ℕ → ℕ → Mat (s + 1) b1) (F1 : Mat (s + 1) b1 → ℂ),
  (∀ x a, U (s + 1) b1 (G x a)) ∧ (∀ i j : Fin (s + 2), i < j → ∀ p q : Fin b1,
    ∃ Q : Fin (j.val - i.val + 1) → Fin (j.val - i.val + 1) → ℝ,
    (∀ u v, j.val - i.val < u.val + v.val ∨ s < u.val → Q u v = 0) ∧
    ∀ x a, G x a (i, p) (j, q) = ∑ u, ∑ v, Q u v * (x : ℝ) ^ u.val * (a : ℝ) ^ v.val) ∧
  Fp (s + 1) b1 (exp E) F1 ∧
  2 * exp (-E) * (N : ℝ)^2 ≤ ∑ a ∈ H, ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * F1 (G x a)‖

def H2 : Prop := ∀ s : ℕ, 2 ≤ s → ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ,
  ∀ (N b : ℕ) (M ρ : ℝ) (h : ℕ → ℝ) (H : Finset ℕ),
  let Mat (t k : ℕ) := Matrix (Fin (t + 1) × Fin k) (Fin (t + 1) × Fin k) ℝ
  ∀ (Fc : Mat s b → ℂ) (ξ : Fin b → Fin b → ℤ),
  3 ≤ N → 1 ≤ b → 1 ≤ M → 0 < ρ → ρ ≤ 1 → (∀ x, |h x| ≤ 1) →
  (∀ x ∉ Icc 1 N, h x = 0) → H ⊆ Icc 1 (N - 1) →
  let U (t k : ℕ) (A : Mat t k) := (∀ i j p q, j < i → A (i, p) (j, q) = 0) ∧
    (∀ i p q, A (i, p) (i, q) = if p = q then 1 else 0)
  let Fp (t k : ℕ) (L : ℝ) (f : Mat t k → ℂ) := (∀ X, U t k X → ‖f X‖ ≤ 1) ∧
    (∀ X γ, U t k X → U t k γ → (∀ u v, ∃ z : ℤ, γ u v = z) → f (X * γ) = f X) ∧
    (∀ X E', U t k X → U t k E' → ∀ d ≥ 0, (∀ u v, |(E' - 1) u v| ≤ d) → ‖f (E' * X) - f X‖ ≤ L * d)
  let CM (v : Fin b → Fin b → ℝ) : Mat s b :=
    fun a c => (if a = c then 1 else 0) + (if a.1.val = 0 ∧ c.1.val = s then v a.2 c.2 else 0)
  Fp s b M Fc → (∀ p q, |(ξ p q : ℝ)| ≤ M) → (∃ p q, ξ p q ≠ 0) →
  (∀ X, U s b X → ∀ v, Fc (CM v * X) =
    Complex.exp (((2 * Real.pi * ∑ p, ∑ q, (ξ p q : ℝ) * v p q : ℝ) : ℂ) * Complex.I) * Fc X) →
  ∀ g : ℕ → ℕ → Mat s b, (∀ a ∈ H, (∀ n, U s b (g a n)) ∧
    (∀ i j, i < j → ∀ p q, ∃ Q : Polynomial ℝ, Q.natDegree ≤ j.val - i.val ∧
      ∀ n, g a n (i, p) (j, q) = Q.eval (n : ℝ))) →
  ρ * (N : ℝ)^2 ≤ ∑ a ∈ H, ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * Fc (g a x)‖ →
  let E := C * ((b : ℝ) + log M + log (1 / ρ) + 1) ^ D
  exp E < N → let b1 := ⌊E⌋₊ + 1
  ∃ (G : ℕ → ℕ → Mat (s + 1) b1) (F1 : Mat (s + 1) b1 → ℂ),
  (∀ x a, U (s + 1) b1 (G x a)) ∧ (∀ i j : Fin (s + 2), i < j → ∀ p q : Fin b1,
    ∃ Q : Fin (j.val - i.val + 1) → Fin (j.val - i.val + 1) → ℝ,
    (∀ u v, j.val - i.val < u.val + v.val ∨ s < u.val → Q u v = 0) ∧
    ∀ x a, G x a (i, p) (j, q) = ∑ u, ∑ v, Q u v * (x : ℝ) ^ u.val * (a : ℝ) ^ v.val) ∧
  Fp (s + 1) b1 (exp E) F1 ∧
  2 * exp (-E) * (N : ℝ)^2 ≤ ∑ a ∈ H, ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * F1 (G x a)‖

theorem main : H1 → H2 → OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
  intro h1 h2 s hs
  have key := if e : s = 1 then h1 s e else h2 s (by omega)
  obtain ⟨C,hC,D,hD⟩ := key
  refine ⟨C,hC,D,?_⟩
  intro N b M η δ h H Mat Fc ξ hn hb hm hη hη' hδ hδ' hh supp sub dense
  intro U Fp CM hf hξ nz central corr E hE b1
  choose! g hg using corr
  have mass : (η*δ) * (N : ℝ)^2 ≤
      ∑ a ∈ H, ‖∑ x ∈ Icc 1 N, ((h x * h (x+a) : ℝ) : ℂ) * Fc (g a x)‖ := by
    calc
      _ = δ * N * (η * N) := by ring
      _ ≤ (H.card : ℝ) * (η * N) :=
        mul_le_mul_of_nonneg_right dense (by positivity)
      _ = ∑ _a ∈ H, η * (N : ℝ) := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun a ha => (hg a ha).2.2
  have out := hD N b M (η*δ) h H Fc ξ hn hb hm (by positivity)
    (by simpa using mul_le_mul hη' hδ' hδ.le zero_le_one) hh supp sub hf hξ nz central g
    (fun a ha => ⟨(hg a ha).1,(hg a ha).2.1⟩) mass
  have eq : C * ((b : ℝ) + log M + log (1 / (η*δ)) + 1)^D = E := by
    dsimp only [E]
    rw [show 1 / (η*δ) = (1 / η) * (1 / δ) by rw [div_mul_div_comm, one_mul],
      Real.log_mul (by positivity : (1:ℝ) / η ≠ 0) (by positivity : (1:ℝ) / δ ≠ 0), ← add_assoc]
  rw [eq] at out
  obtain ⟨G,F,hG,poly,hF,total⟩ := out hE
  let f (a : ℕ) := ‖∑ x ∈ Icc 1 N, ((h x * h (x+a) : ℝ) : ℂ) * F (G x a)‖
  have bd : ∀ a ∈ H, f a ≤ N := fun a _ =>
    normRow N a h (fun x => F (G x a)) hh (fun x => hF.1 _ (hG x a))
  obtain ⟨S,hS,size,good⟩ := manyRows N hn H sub f (exp (-E)) (exp_pos _) bd total
  exact ⟨G,F,S,hG,poly,hF,hS,size,good⟩

end OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R2
