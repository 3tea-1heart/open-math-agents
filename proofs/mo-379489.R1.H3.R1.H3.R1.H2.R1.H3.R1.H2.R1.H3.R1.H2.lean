import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1
import Mathlib

/-!
Reduction of mo-379489.R1.H3.R1.H3.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2 (two-scale sticky
upgrade from alpha-planiness at scale delta to strict planiness at scale rho = delta^(1/N0))
into three modular components:
- H1: local anisotropic rescaling volume lower bound inside a single rho-tube;
- H2: extraction of a measurable plany normal field and a rho-separated, heavy,
  multi-scale sticky subfamily Q of rho-tubes covering T;
- H3: dyadic (K, lambda) grid pigeonholing on Q and two-case closure via strict planiness
  or the inductive bound at scale rho.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1

open OMA.S_mo_379489 MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

/-- Local anisotropic rescaling volume bound inside a single `ρ`-tube. -/
def H1 : Prop :=
  let S := Space 3; let P := Direction 3 × S; let e := ENNReal.ofReal
  let tb (r : ℝ) (p : P) := {x : S | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • ↑p.1) ≤ r}
  let NC (δ η : ℝ) (T : Finset P) (V : Set S) := MeasurableSet V ∧ T.Nonempty ∧ (∀ p ∈ T, ‖p.2‖ ≤ 2) ∧
    (∀ p ∈ T, ∀ q ∈ T, p ≠ q → δ ≤ dist (p.1 : S) ↑q.1 ∨ δ ≤ dist p.2 q.2) ∧
    (T.card : ℝ) ≤ δ ^ (-η) / δ ^ 2 ∧ (∀ (U : S ≃ₗᵢ[ℝ] S) x₀ (a b c : ℝ), 0 < a → 0 < b → 0 < c → ∀ T' ⊆ T,
      (∀ p ∈ T', tb δ p ⊆ (fun z => U z + x₀) '' {z | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}) →
      (T'.card : ℝ) ≤ δ ^ (-η) * (a * b * c) * T.card) ∧
    (∀ p ∈ T, e (δ ^ η * δ ^ 2) ≤ volume (tb δ p ∩ V))
  let FS (m : ℕ) (σ δ : ℝ) (T : Finset P) := ∀ k ∈ Finset.Ioo 0 m, ∃ Q : Finset P,
    (Q.card : ℝ) ≤ δ ^ (-σ) / (δ ^ ((k : ℝ) / m)) ^ 2 ∧ ∀ p ∈ T, ∃ q ∈ Q, tb δ p ⊆ tb (δ ^ ((k : ℝ) / m)) q
  ∀ {δ ρ η η₁ σ₁ ε' C₁ M θ : ℝ} {m₁ : ℕ}, 0 < δ → 0 < ρ → ρ ≤ 1 / 4 → δ / (4 * ρ) ≤ 1 / 2 →
    0 < η → 0 < η₁ → 0 < σ₁ → 0 < C₁ → 0 < M → 0 < θ →
    (∀ T' V', NC (δ / (4 * ρ)) η₁ T' V' → FS m₁ σ₁ (δ / (4 * ρ)) T' → e (C₁ * (δ / (4 * ρ)) ^ ε') ≤ volume V') →
    ∀ T V q Tq Sq, NC δ η T V → MeasurableSet Sq → Tq ⊆ T → (∀ p ∈ Tq, tb δ p ⊆ tb (ρ / 4) q) →
    M ≤ Tq.card → e (θ * Tq.card * δ ^ 2) ≤ ∑ p ∈ Tq, volume (tb δ p ∩ Sq) →
    (∀ j ∈ Finset.Ioo 0 m₁, ∃ (r : ℝ) (Uj : Finset P), 0 < r ∧ r ≤ ρ / 16 ∧ δ / (4 * ρ) + 75 * r / (4 * ρ) ≤ (δ / (4 * ρ)) ^ ((j : ℝ) / m₁) ∧
      (Uj.card : ℝ) ≤ (δ / (4 * ρ)) ^ (-σ₁) / ((δ / (4 * ρ)) ^ ((j : ℝ) / m₁)) ^ 2 ∧ ∀ p ∈ Tq, ∃ u ∈ Uj, tb δ p ⊆ tb r u) →
    4608 * δ ^ (-2 * η) * (16 / θ) * (512 * δ ^ (-η) * ρ ^ 2 * T.card / M) ≤ (δ / (4 * ρ)) ^ (-η₁) →
    δ ^ (-2 * η) ≤ (δ / (4 * ρ)) ^ (-η₁) → (δ / (4 * ρ)) ^ η₁ * (δ / (4 * ρ)) ^ 2 ≤ θ / 2 * δ ^ 2 / (64 * ρ ^ 2) →
    e (C₁ * 64 * ρ ^ 2 * (δ / (4 * ρ)) ^ ε') ≤ volume Sq

/-- Extraction of a measurable plany normal field and a `ρ`-separated, heavy,
multi-scale sticky subfamily `Q ⊆ T` of `ρ`-tubes. -/
def H2 : Prop :=
  open Classical in
  let S := Space 3; let P := Direction 3 × S; let e := ENNReal.ofReal
  let tb (r:ℝ) (p:P) := {x:S | ∃ t ∈ Icc (0:ℝ) 1, dist x (p.2+t•↑p.1) ≤ r}
  let sep (r:ℝ) (Q:Finset P) := ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → r ≤ dist (a.1:S) ↑b.1 ∨ r ≤ dist a.2 b.2
  let NC (δ η:ℝ) (T:Finset P) (V:Set S) := MeasurableSet V ∧ T.Nonempty ∧ (∀ p ∈ T, ‖p.2‖ ≤ 2) ∧ sep δ T ∧
    (T.card:ℝ) ≤ δ^(-η)/δ^2 ∧ (∀ (U:S≃ₗᵢ[ℝ]S) x₀ (a b c:ℝ), 0 < a → 0 < b → 0 < c → ∀ T' ⊆ T,
      (∀ p ∈ T', tb δ p ⊆ (fun z => U z+x₀) '' {z | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}) →
      (T'.card:ℝ) ≤ δ^(-η)*(a*b*c)*T.card) ∧ (∀ p ∈ T, e (δ^η*δ^2) ≤ volume (tb δ p ∩ V))
  let FS (m:ℕ) (σ δ:ℝ) (T:Finset P) := ∀ k ∈ Finset.Ioo 0 m, ∃ Q:Finset P,
    (Q.card:ℝ) ≤ δ^(-σ)/(δ^((k:ℝ)/m))^2 ∧ ∀ p ∈ T, ∃ q ∈ Q, tb δ p ⊆ tb (δ^((k:ℝ)/m)) q
  ∀ (m₁ m₂ N₀ L:ℕ), 2 ≤ m₁ → 2 ≤ m₂ → 5 ≤ N₀ → 2 ≤ L → ∀ (σ σ₁ σ₂ η:ℝ), 0 < σ → 0 < σ₁ → 0 < σ₂ → 0 < η →
  2*η+σ+2/((L:ℝ)*N₀*m₁) < σ₁*(1-1/N₀) → (N₀:ℝ)*(σ+2/((L:ℝ)*N₀*m₂)) < σ₂ →
  ∃ δ₀ > (0:ℝ), ∀ δ > 0, δ ≤ δ₀ → let ρ := δ^((1:ℝ)/N₀); let d := δ/(4*ρ); let c := δ^(-σ)/(δ^(((L:ℝ)+1)/((L:ℝ)*N₀)))^2
  ∀ T V, NC δ η T V → FS (L*N₀*m₁*m₂) σ δ T →
  e (T.card*(δ^η*δ^2)/2) ≤ ∫⁻ x in {x ∈ V | ∃ n:Direction 3, (T.filter fun p => x ∈ tb δ p).card ≤
    8*(T.filter fun p => x ∈ tb δ p ∧ |⟪(p.1:S), ↑n⟫| ≤ ρ).card}, ∑ p ∈ T, (tb δ p).indicator 1 x →
  ∃ (n:S→Direction 3), ∃ Q Tof, Measurable n ∧ Q ⊆ T ∧ sep ρ Q ∧ (Q.card:ℝ) ≤ c ∧ (∀ q ∈ Q, Tof q ⊆ T) ∧
  PairwiseDisjoint (Q:Set P) Tof ∧ (∀ q ∈ Q, ∀ p ∈ Tof q, tb δ p ⊆ tb (ρ/4) q) ∧
  (∀ q ∈ Q, (T.card:ℝ)*δ^η/(49e12*c) ≤ (Tof q).card) ∧
  (∀ q ∈ Q, ∀ j ∈ Finset.Ioo 0 m₁, ∃ (r:ℝ) (Uj:Finset P), 0 < r ∧ r ≤ ρ/16 ∧ d+75*r/(4*ρ) ≤ d^((j:ℝ)/m₁) ∧
    (Uj.card:ℝ) ≤ d^(-σ₁)/(d^((j:ℝ)/m₁))^2 ∧ ∀ p ∈ Tof q, ∃ u ∈ Uj, tb δ p ⊆ tb r u) ∧
  FS m₂ σ₂ ρ Q ∧ e (T.card*(δ^η*δ^2)/3e12) ≤
    ∑ q ∈ Q, ∫⁻ x in V, ∑ p ∈ Tof q, if |⟪(p.1:S), ↑(n x)⟫| ≤ ρ then (tb δ p).indicator 1 x else 0

/-- Dyadic `(K, λ)` grid pigeonholing on `Q` and two-case closure via `hstrict` or `habove`. -/
def H3 : Prop :=
  open Classical in
  let S := Space 3; let P := Direction 3 × S; let e := ENNReal.ofReal
  let tb (r:ℝ) (p:P) := {x:S | ∃ t ∈ Icc (0:ℝ) 1, dist x (p.2+t•↑p.1) ≤ r}
  let sep (r:ℝ) (Q:Finset P) := ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → r ≤ dist (a.1:S) ↑b.1 ∨ r ≤ dist a.2 b.2
  let NC (δ η:ℝ) (T:Finset P) (V:Set S) := MeasurableSet V ∧ T.Nonempty ∧ (∀ p ∈ T, ‖p.2‖ ≤ 2) ∧ sep δ T ∧
    (T.card:ℝ) ≤ δ^(-η)/δ^2 ∧ (∀ (U:S≃ₗᵢ[ℝ]S) x₀ (a b c:ℝ), 0 < a → 0 < b → 0 < c → ∀ T' ⊆ T,
      (∀ p ∈ T', tb δ p ⊆ (fun z => U z+x₀) '' {z | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}) →
      (T'.card:ℝ) ≤ δ^(-η)*(a*b*c)*T.card) ∧ (∀ p ∈ T, e (δ^η*δ^2) ≤ volume (tb δ p ∩ V))
  let SP (δ η:ℝ) (T:Finset P) (V:Set S) := ∃ n:S → Direction 3, Measurable n ∧
    e (T.card*(δ^η*δ^2)) ≤ ∫⁻ x in V, ∑ p ∈ T, if |⟪(p.1:S), ↑(n x)⟫| ≤ δ^(1-η) then (tb δ p).indicator 1 x else 0
  ∀ (ε₂ ε' ε'' η η₁ η₂ μ C:ℝ) (N₀:ℕ), 0 < ε₂ → 0 < ε' → 0 < ε'' → 0 < η → 0 < η₁ → 0 < η₂ → 0 < μ → 0 < C → 5 ≤ N₀ →
  (1-1/(N₀:ℝ))*ε'+1/N₀*ε₂ < ε'' → ε'+2*η-η₂/(2*N₀) < ε'' →
  (N₀:ℝ)*(10*η+3*μ) < min η₁ η₂ → (N₀:ℝ)*(2*η+μ) < η₂/4 →
  ∃ δ₀ > (0:ℝ), ∀ δ > 0, δ ≤ δ₀ → let ρ := δ^((1:ℝ)/N₀); let c := δ^(-μ)/ρ^2
  ∀ T V (n:S→Direction 3) Q Tof, NC δ η T V → Measurable n → Q ⊆ T → sep ρ Q → (Q.card:ℝ) ≤ c →
  (∀ q ∈ Q, Tof q ⊆ T) → PairwiseDisjoint (Q:Set P) Tof → (∀ q ∈ Q, ∀ p ∈ Tof q, tb δ p ⊆ tb (ρ/4) q) →
  (∀ q ∈ Q, (T.card:ℝ)*δ^η/(49e12*c) ≤ (Tof q).card) →
  (∀ q ∈ Q, ∀ Sq, MeasurableSet Sq → e (δ^(3*η+2*μ)*(Tof q).card*δ^2) ≤ ∑ p ∈ Tof q, volume (tb δ p ∩ Sq) →
    e (C*64*ρ^2*(δ/(4*ρ))^ε') ≤ volume Sq) →
  (∀ Q' ⊆ Q, ∀ W, NC ρ η₁ Q' W → e (C*ρ^ε') ≤ volume W) →
  (∀ Q' ⊆ Q, ∀ W, NC ρ η₂ Q' W → SP ρ η₂ Q' W → e (C*ρ^ε₂) ≤ volume W) →
  e (T.card*(δ^η*δ^2)/3e12) ≤
    (∑ q ∈ Q, ∫⁻ x in V, ∑ p ∈ Tof q, if |⟪(p.1:S), ↑(n x)⟫| ≤ ρ then (tb δ p).indicator 1 x else 0) →
  e (δ^ε'') ≤ volume V

lemma exists_rpow_le_one {K α : ℝ} (hK : 0 < K) (hα : 0 < α) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → K * δ ^ α ≤ 1 := by
  let δ₀ : ℝ := min (1 / 2 : ℝ) ((1 / (K + 1)) ^ (1 / α))
  refine ⟨δ₀, lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _), ?_⟩
  intro δ hδpos hδle
  have hle : δ ≤ (1 / (K + 1)) ^ (1 / α) := hδle.trans (min_le_right _ _)
  have hpow : δ ^ α ≤ 1 / (K + 1) := by
    calc δ ^ α ≤ ((1 / (K + 1)) ^ (1 / α)) ^ α := Real.rpow_le_rpow hδpos.le hle hα.le
      _ = (1 / (K + 1)) ^ ((1 / α) * α) := (Real.rpow_mul (by positivity) _ _).symm
      _ = (1 / (K + 1)) ^ (1 : ℝ) := by congr 1; field_simp [hα.ne']
      _ = 1 / (K + 1) := Real.rpow_one _
  calc K * δ ^ α ≤ K * (1 / (K + 1)) := mul_le_mul_of_nonneg_left hpow hK.le
    _ = K / (K + 1) := by ring
    _ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)

lemma cwa_alg_simp {δ ρ η μ Tcard : ℝ} (hδpos : 0 < δ) (hρpos : 0 < ρ) (hTpos : 0 < Tcard) :
    4608 * δ ^ (-2 * η) * (16 / δ ^ (3 * η + 2 * μ)) *
      (512 * δ ^ (-η) * ρ ^ 2 * Tcard / (Tcard * δ ^ η / (49e12 * (δ ^ (-μ) / ρ ^ 2)))) =
      (4608 * 16 * 512 * 49e12) * δ ^ (-(7 * η + 3 * μ)) := by
  have hinv1 : δ ^ (-2 * η) = (δ ^ (2 * η))⁻¹ := by
    rw [show (-2 * η : ℝ) = -(2 * η) by ring]; exact Real.rpow_neg hδpos.le _
  have hinv2 : δ ^ (-η) = (δ ^ η)⁻¹ := Real.rpow_neg hδpos.le _
  have hinv3 : δ ^ (-μ) = (δ ^ μ)⁻¹ := Real.rpow_neg hδpos.le _
  have hinv4 : δ ^ (-(7 * η + 3 * μ)) = (δ ^ (7 * η + 3 * μ))⁻¹ := Real.rpow_neg hδpos.le _
  have hprod : δ ^ (7 * η + 3 * μ) =
      δ ^ (2 * η) * δ ^ (3 * η + 2 * μ) * δ ^ η * δ ^ η * δ ^ μ := by
    rw [← Real.rpow_add hδpos, ← Real.rpow_add hδpos, ← Real.rpow_add hδpos,
      ← Real.rpow_add hδpos]; congr 1; ring
  rw [hinv1, hinv2, hinv3, hinv4, hprod]
  have hp1 : δ ^ (2 * η) ≠ 0 := (Real.rpow_pos_of_pos hδpos _).ne'
  have hp2 : δ ^ (3 * η + 2 * μ) ≠ 0 := (Real.rpow_pos_of_pos hδpos _).ne'
  have hp3 : δ ^ η ≠ 0 := (Real.rpow_pos_of_pos hδpos _).ne'
  have hp4 : δ ^ μ ≠ 0 := (Real.rpow_pos_of_pos hδpos _).ne'
  field_simp [hTpos.ne', hρpos.ne', hp1, hp2, hp3, hp4]

lemma param_ineqs {ε ε₂ η₁ η₂ σ₁ σ₂ : ℝ} {m₁ m₂ N₀ : ℕ}
    (_hεpos : 0 < ε) (hε₂pos : 0 < ε₂) (hε₂lt : ε₂ < ε)
    (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂) (hN₀ : 5 ≤ N₀)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) :
    let Δ : ℝ := min (ε - ε₂) (η₂ / 2)
    let ε' : ℝ := ε + Δ / (4 * (N₀ : ℝ))
    let ε'' : ℝ := ε - Δ / (4 * (N₀ : ℝ))
    let M₂ : ℕ := m₁ * m₂
    let σ_min : ℝ := min σ₁ σ₂
    let θ : ℝ := min (min η₁ η₂) (min σ_min Δ) / (100 * (N₀ : ℝ))
    let L : ℕ := max 2 (Nat.ceil (10 / θ) + 1)
    let σ : ℝ := θ / 10
    let η : ℝ := θ / 100
    let γ : ℝ := 1 / ((L : ℝ) * N₀)
    let μ : ℝ := σ + 2 * γ
    0 < ε' ∧ ε < ε' ∧ 0 < ε'' ∧ ε'' < ε ∧ 2 ≤ M₂ ∧ 0 < σ_min ∧ 2 ≤ L ∧
    0 < σ ∧ 0 < η ∧ 0 < μ ∧ (4 / 5 : ℝ) ≤ 1 - 1 / (N₀ : ℝ) ∧
    2 * η + σ + 2 / ((L : ℝ) * N₀ * m₁) < σ₁ * (1 - 1 / (N₀ : ℝ)) ∧
    (N₀ : ℝ) * (σ + 2 / ((L : ℝ) * N₀ * M₂)) < σ_min ∧
    (1 - 1 / (N₀ : ℝ)) * ε' + 1 / (N₀ : ℝ) * ε₂ < ε'' ∧
    ε' + 2 * η - η₂ / (2 * (N₀ : ℝ)) < ε'' ∧
    10 * η + 3 * μ < η₁ * (1 - 1 / (N₀ : ℝ)) ∧
    (N₀ : ℝ) * (10 * η + 3 * μ) < min η₁ η₂ ∧
    (N₀ : ℝ) * (2 * η + μ) < η₂ / 4 := by
  intro Δ ε' ε'' M₂ σ_min θ L σ η γ μ
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by positivity
  have hN₀_ge5r : (5 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀
  have hΔ_pos : 0 < Δ := lt_min (by linarith) (by linarith)
  have hΔ_le_eps : Δ ≤ ε - ε₂ := min_le_left _ _
  have hΔ_le_eta : Δ ≤ η₂ / 2 := min_le_right _ _
  have hε'_gt : ε < ε' := by
    dsimp [ε']
    have : 0 < Δ / (4 * (N₀ : ℝ)) := by positivity
    linarith
  have hε'_pos : 0 < ε' := by linarith
  have hε''_pos : 0 < ε'' := by
    dsimp [ε'']
    have h1 : Δ / (4 * (N₀ : ℝ)) ≤ Δ / 20 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hε''_lt : ε'' < ε := by
    dsimp [ε'']
    have : 0 < Δ / (4 * (N₀ : ℝ)) := by positivity
    linarith
  have hM₂_ge2 : 2 ≤ M₂ := by
    dsimp [M₂]; have : 2 * 2 ≤ m₁ * m₂ := Nat.mul_le_mul hm₁ hm₂; omega
  have hσ_min_pos : 0 < σ_min := lt_min hσ₁ hσ₂
  have hθ_pos : 0 < θ := by
    dsimp [θ]
    have hmin : 0 < min (min η₁ η₂) (min σ_min Δ) := lt_min (lt_min hη₁ hη₂) (lt_min hσ_min_pos hΔ_pos)
    positivity
  have hθ_le_η₁ : θ * (100 * (N₀ : ℝ)) ≤ η₁ := by
    dsimp [θ]; rw [div_mul_cancel₀ _ (by positivity)]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hθ_le_η₂ : θ * (100 * (N₀ : ℝ)) ≤ η₂ := by
    dsimp [θ]; rw [div_mul_cancel₀ _ (by positivity)]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hθ_le_σmin : θ * (100 * (N₀ : ℝ)) ≤ σ_min := by
    dsimp [θ]; rw [div_mul_cancel₀ _ (by positivity)]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hθ_le_σ₁ : θ * (100 * (N₀ : ℝ)) ≤ σ₁ := hθ_le_σmin.trans (min_le_left _ _)
  have hθ_le_Δ : θ * (100 * (N₀ : ℝ)) ≤ Δ := by
    dsimp [θ]; rw [div_mul_cancel₀ _ (by positivity)]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hL_ge2 : 2 ≤ L := le_max_left _ _
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hL_gt : 10 / θ < (L : ℝ) := by
    have h1 : (Nat.ceil (10 / θ) + 1 : ℕ) ≤ L := le_max_right _ _
    have h2 : (Nat.ceil (10 / θ) : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast h1
    linarith [Nat.le_ceil (10 / θ)]
  have hinvL : 1 / (L : ℝ) < θ / 10 := by
    rw [div_lt_div_iff₀ hL_pos (by norm_num)]
    have hmul := mul_lt_mul_of_pos_right hL_gt hθ_pos
    rw [div_mul_cancel₀ 10 hθ_pos.ne'] at hmul; linarith
  have hσ_pos : 0 < σ := by dsimp [σ]; linarith
  have hη_pos : 0 < η := by dsimp [η]; linarith
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  have hμ_pos : 0 < μ := by dsimp [μ]; linarith
  have hm₁_ge2 : (2 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hm₁
  have hM₂_ge2r : (2 : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast hM₂_ge2
  have hN45 : (4 / 5 : ℝ) ≤ 1 - 1 / (N₀ : ℝ) := by
    have : 1 / (N₀ : ℝ) ≤ 1 / 5 := by rw [div_le_div_iff₀ hN₀_pos (by norm_num)]; linarith
    linarith
  have hθ5 : 5 * θ ≤ θ * (N₀ : ℝ) := by
    have := mul_le_mul_of_nonneg_left hN₀_ge5r hθ_pos.le; linarith
  have h2_1 : 2 * η + σ + 2 / ((L : ℝ) * N₀ * m₁) < σ₁ * (1 - 1 / (N₀ : ℝ)) := by
    have hterm : 2 / ((L : ℝ) * N₀ * m₁) ≤ 1 / (L : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hL_pos]
      have hNm : (2 : ℝ) ≤ (N₀ : ℝ) * (m₁ : ℝ) := by
        calc (2 : ℝ) ≤ 5 * 2 := by norm_num
          _ ≤ (N₀ : ℝ) * (m₁ : ℝ) := mul_le_mul hN₀_ge5r hm₁_ge2 (by norm_num) (by positivity)
      have := mul_le_mul_of_nonneg_left hNm hL_pos.le
      linarith
    have hσ₁_lb : 500 * θ ≤ σ₁ := by linarith [hθ5, hθ_le_σ₁]
    have hrhs : 400 * θ ≤ σ₁ * (1 - 1 / (N₀ : ℝ)) := by
      have := mul_le_mul hσ₁_lb hN45 (by norm_num) hσ₁.le; linarith
    dsimp [η, σ]; linarith
  have h2_2 : (N₀ : ℝ) * (σ + 2 / ((L : ℝ) * N₀ * M₂)) < σ_min := by
    have hterm : (N₀ : ℝ) * (2 / ((L : ℝ) * N₀ * M₂)) ≤ 1 / (L : ℝ) := by
      rw [show (N₀ : ℝ) * (2 / ((L : ℝ) * N₀ * M₂)) = 2 / ((L : ℝ) * M₂) by field_simp [hN₀_pos.ne']]
      rw [div_le_div_iff₀ (by positivity) hL_pos]
      have := mul_le_mul_of_nonneg_left hM₂_ge2r hL_pos.le; linarith
    have hmul : (N₀ : ℝ) * (σ + 2 / ((L : ℝ) * N₀ * M₂)) =
        (N₀ : ℝ) * σ + (N₀ : ℝ) * (2 / ((L : ℝ) * N₀ * M₂)) := by ring
    rw [hmul]
    have h1 : (N₀ : ℝ) * σ = θ * (100 * (N₀ : ℝ)) / 1000 := by dsimp [σ]; ring
    have hσm_lb : 500 * θ ≤ σ_min := by linarith [hθ5, hθ_le_σmin]
    linarith [hθ_le_σmin, hinvL, hterm, h1, hσm_lb]
  have h3_1 : (1 - 1 / (N₀ : ℝ)) * ε' + 1 / (N₀ : ℝ) * ε₂ < ε'' := by
    dsimp [ε', ε'']
    have h1 : (1 - 1 / (N₀ : ℝ)) * (ε + Δ / (4 * (N₀ : ℝ))) + 1 / (N₀ : ℝ) * ε₂ =
        ε - (ε - ε₂) / (N₀ : ℝ) + Δ / (4 * (N₀ : ℝ)) - Δ / (4 * (N₀ : ℝ) ^ 2) := by
      field_simp [hN₀_pos.ne']; ring
    rw [h1]
    have h2 : Δ / (N₀ : ℝ) ≤ (ε - ε₂) / (N₀ : ℝ) := div_le_div_of_nonneg_right hΔ_le_eps hN₀_pos.le
    have h3 : 0 < Δ / (4 * (N₀ : ℝ) ^ 2) := by positivity
    have h4 : 0 < Δ / (2 * (N₀ : ℝ)) := by positivity
    have h5 : Δ / (4 * (N₀ : ℝ)) + Δ / (4 * (N₀ : ℝ)) = Δ / (2 * (N₀ : ℝ)) := by ring
    have h6 : Δ / (2 * (N₀ : ℝ)) + Δ / (2 * (N₀ : ℝ)) = Δ / (N₀ : ℝ) := by ring
    linarith
  have h3_2 : ε' + 2 * η - η₂ / (2 * (N₀ : ℝ)) < ε'' := by
    dsimp [ε', ε'', η]
    have h1 : Δ / (N₀ : ℝ) ≤ η₂ / (2 * (N₀ : ℝ)) := by
      have := div_le_div_of_nonneg_right hΔ_le_eta hN₀_pos.le
      have heq : (η₂ / 2) / (N₀ : ℝ) = η₂ / (2 * (N₀ : ℝ)) := by ring
      linarith
    have h2 : 2 * (θ / 100) ≤ Δ / (500 * (N₀ : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have heq : 2 * (θ / 100) * (500 * (N₀ : ℝ)) = θ * (10 * (N₀ : ℝ)) := by ring
      rw [heq]; linarith [hθ5, hθ_le_Δ]
    have h3 : Δ / (500 * (N₀ : ℝ)) < Δ / (2 * (N₀ : ℝ)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hpos : 0 < Δ * (N₀ : ℝ) := mul_pos hΔ_pos hN₀_pos
      linarith
    have h4 : Δ / (4 * (N₀ : ℝ)) + Δ / (4 * (N₀ : ℝ)) = Δ / (2 * (N₀ : ℝ)) := by ring
    have h5 : Δ / (2 * (N₀ : ℝ)) + Δ / (2 * (N₀ : ℝ)) = Δ / (N₀ : ℝ) := by ring
    linarith
  have h3_3 : 10 * η + 3 * μ < η₁ * (1 - 1 / (N₀ : ℝ)) := by
    dsimp [μ]
    have hterm : 6 * γ ≤ 6 * (1 / (L : ℝ)) / 5 := by
      dsimp [γ]
      have h1 : 6 * (1 / ((L : ℝ) * N₀)) = 6 / ((L : ℝ) * N₀) := by ring
      rw [h1, div_le_div_iff₀ (by positivity) (by norm_num)]
      rw [show 6 * (1 / (L : ℝ)) * ((L : ℝ) * N₀) = 6 * (N₀ : ℝ) by field_simp [hL_pos.ne']]; linarith
    have hη₁_lb : 500 * θ ≤ η₁ := by linarith [hθ5, hθ_le_η₁]
    have hrhs : 400 * θ ≤ η₁ * (1 - 1 / (N₀ : ℝ)) := by
      have := mul_le_mul hη₁_lb hN45 (by norm_num) hη₁.le; linarith
    dsimp [η, σ]; linarith
  have h3_4 : (N₀ : ℝ) * (10 * η + 3 * μ) < min η₁ η₂ := by
    dsimp [μ]
    have hmul : (N₀ : ℝ) * (10 * η + 3 * (σ + 2 * γ)) =
        (N₀ : ℝ) * (10 * η + 3 * σ) + 6 * (1 / (L : ℝ)) := by
      dsimp [γ]
      have hterm : (N₀ : ℝ) * (6 * (1 / ((L : ℝ) * N₀))) = 6 * (1 / (L : ℝ)) := by
        field_simp [hN₀_pos.ne']
      calc (N₀ : ℝ) * (10 * η + 3 * (σ + 2 * (1 / ((L : ℝ) * N₀))))
          = (N₀ : ℝ) * (10 * η + 3 * σ) + (N₀ : ℝ) * (6 * (1 / ((L : ℝ) * N₀))) := by ring
        _ = (N₀ : ℝ) * (10 * η + 3 * σ) + 6 * (1 / (L : ℝ)) := by rw [hterm]
    rw [hmul]
    have h1 : (N₀ : ℝ) * (10 * η + 3 * σ) = 4 * θ * (N₀ : ℝ) / 10 := by dsimp [η, σ]; ring
    have hmin_lb : θ * (100 * (N₀ : ℝ)) ≤ min η₁ η₂ := le_min hθ_le_η₁ hθ_le_η₂
    have h6 : 6 * (1 / (L : ℝ)) < 6 * (θ / 10) := by linarith
    linarith [hθ5, hmin_lb, h1, h6]
  have h3_5 : (N₀ : ℝ) * (2 * η + μ) < η₂ / 4 := by
    dsimp [μ]
    have hmul : (N₀ : ℝ) * (2 * η + (σ + 2 * γ)) =
        (N₀ : ℝ) * (2 * η + σ) + 2 * (1 / (L : ℝ)) := by
      dsimp [γ]
      have hterm : (N₀ : ℝ) * (2 * (1 / ((L : ℝ) * N₀))) = 2 * (1 / (L : ℝ)) := by
        field_simp [hN₀_pos.ne']
      calc (N₀ : ℝ) * (2 * η + (σ + 2 * (1 / ((L : ℝ) * N₀))))
          = (N₀ : ℝ) * (2 * η + σ) + (N₀ : ℝ) * (2 * (1 / ((L : ℝ) * N₀))) := by ring
        _ = (N₀ : ℝ) * (2 * η + σ) + 2 * (1 / (L : ℝ)) := by rw [hterm]
    rw [hmul]
    have h1 : (N₀ : ℝ) * (2 * η + σ) = 12 * θ * (N₀ : ℝ) / 100 := by dsimp [η, σ]; ring
    have h2 : 2 * (1 / (L : ℝ)) < 2 * (θ / 10) := by linarith
    linarith [hθ5, hθ_le_η₂, h1, h2]
  exact ⟨hε'_pos, hε'_gt, hε''_pos, hε''_lt, hM₂_ge2, hσ_min_pos, hL_ge2,
    hσ_pos, hη_pos, hμ_pos, hN45, h2_1, h2_2, h3_1, h3_2, h3_3, h3_4, h3_5⟩

theorem main : H1 → H2 → H3 →
    OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 ε hεpos hεle1 habove hstrict N₀ hN₀_ge5 _hN₀_lt
  classical
  rcases hstrict with ⟨ε₂, hε₂pos, hε₂lt, m₂, hm₂, σ₂, hσ₂, η₂, hη₂, δ₂, hδ₂, C₂, hC₂, hstr⟩
  let Δ : ℝ := min (ε - ε₂) (η₂ / 2)
  let ε' : ℝ := ε + Δ / (4 * (N₀ : ℝ))
  let ε'' : ℝ := ε - Δ / (4 * (N₀ : ℝ))
  have hε'_gt_pre : ε < ε' := by
    dsimp [ε', Δ]
    have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by positivity
    have hΔ_pos : 0 < min (ε - ε₂) (η₂ / 2) := lt_min (by linarith) (by linarith)
    have : 0 < min (ε - ε₂) (η₂ / 2) / (4 * (N₀ : ℝ)) := by positivity
    linarith
  obtain ⟨m₁, hm₁, σ₁, hσ₁, η₁, hη₁, δ₁, hδ₁, C₁, hC₁, hab⟩ := habove ε' hε'_gt_pre
  let M₂ : ℕ := m₁ * m₂
  let σ_min : ℝ := min σ₁ σ₂
  let θ : ℝ := min (min η₁ η₂) (min σ_min Δ) / (100 * (N₀ : ℝ))
  let L : ℕ := max 2 (Nat.ceil (10 / θ) + 1)
  let σ : ℝ := θ / 10
  let η : ℝ := θ / 100
  let γ : ℝ := 1 / ((L : ℝ) * N₀)
  let μ : ℝ := σ + 2 * γ
  obtain ⟨hε'_pos, hε'_gt, hε''_pos, hε''_lt, hM₂_ge2, hσ_min_pos, hL_ge2,
    hσ_pos, hη_pos, hμ_pos, hN45, h2_1, h2_2, h3_1, h3_2, h3_3, h3_4, h3_5⟩ :=
    param_ineqs hεpos hε₂pos hε₂lt hm₁ hm₂ hN₀_ge5 hσ₁ hσ₂ hη₁ hη₂
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by positivity
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  let δ_min : ℝ := min δ₁ δ₂
  let C_min : ℝ := min C₁ C₂
  have hδ_min_p : 0 < δ_min := lt_min hδ₁ hδ₂
  have hC_min_p : 0 < C_min := lt_min hC₁ hC₂
  obtain ⟨δ₀₂, hδ₀₂, hH2⟩ := h2 m₁ M₂ N₀ L hm₁ hM₂_ge2 hN₀_ge5 hL_ge2 σ σ₁ σ_min η hσ_pos hσ₁ hσ_min_pos hη_pos h2_1 h2_2
  obtain ⟨δ₀₃, hδ₀₃, hH3⟩ := h3 ε₂ ε' ε'' η η₁ η₂ μ C_min N₀ hε₂pos hε'_pos hε''_pos hη_pos hη₁ hη₂ hμ_pos hC_min_p
    hN₀_ge5 h3_1 h3_2 h3_4 h3_5
  obtain ⟨δ_ρ, hδ_ρp, hδ_ρ⟩ := exists_rpow_le_one (K := 1 / min δ_min (1 / 4)) (α := 1 / (N₀ : ℝ))
    (by positivity) (by positivity)
  obtain ⟨δ_d1, hδ_d1p, hδ_d1⟩ := exists_rpow_le_one (K := 1 / (4 * min δ_min (1 / 2)))
    (α := 1 - 1 / (N₀ : ℝ)) (by positivity) (by linarith)
  change 0 < η at hη_pos
  change 0 < μ at hμ_pos
  change 10 * η + 3 * μ < η₁ * (1 - 1 / (N₀ : ℝ)) at h3_3
  let Kcwa : ℝ := 4608 * 16 * 512 * 49e12
  obtain ⟨δ_cwa, hδ_cwap, hδ_cwa⟩ := exists_rpow_le_one (K := Kcwa)
    (α := η₁ * (1 - 1 / (N₀ : ℝ)) - (7 * η + 3 * μ))
    (by dsimp [Kcwa]; positivity) (by linarith [h3_3, hη_pos])
  obtain ⟨δ_card, hδ_cardp, hδ_card⟩ := exists_rpow_le_one (K := 1)
    (α := η₁ * (1 - 1 / (N₀ : ℝ)) - 2 * η) one_pos (by linarith [h3_3, hη_pos, hμ_pos])
  obtain ⟨δ_sh, hδ_shp, hδ_sh⟩ := exists_rpow_le_one (K := 8)
    (α := η₁ * (1 - 1 / (N₀ : ℝ)) - (3 * η + 2 * μ))
    (by norm_num) (by linarith [h3_3, hη_pos, hμ_pos])
  let δL := min (min δ_ρ δ_d1) (min δ_cwa (min δ_card δ_sh))
  have hδLp : 0 < δL := lt_min (lt_min hδ_ρp hδ_d1p) (lt_min hδ_cwap (lt_min hδ_cardp hδ_shp))
  let m : ℕ := L * N₀ * m₁ * M₂
  have hm_ge2 : 2 ≤ m := by
    dsimp [m]
    have h1 : 1 ≤ N₀ * m₁ * M₂ := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    calc 2 ≤ L := hL_ge2
      _ = L * 1 := (Nat.mul_one L).symm
      _ ≤ L * (N₀ * m₁ * M₂) := Nat.mul_le_mul_left L h1
      _ = L * N₀ * m₁ * M₂ := by ring
  refine ⟨ε'', hε''_pos, hε''_lt, m, hm_ge2, σ, hσ_pos, η, hη_pos,
    min (min δ₀₂ δ₀₃) δL, lt_min (lt_min hδ₀₂ hδ₀₃) hδLp, 1, one_pos, ?_⟩
  intro δ hδpos hδle T V hnc hfs hpl
  have hδ₂' : δ ≤ δ₀₂ := (hδle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδ₃' : δ ≤ δ₀₃ := (hδle.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδL' : δ ≤ δL := hδle.trans (min_le_right _ _)
  obtain ⟨n, Q₂, Tof, hn, hQ₂sub, hQ₂sep, hQ₂card, hTof_sub, hTof_disj, hTof_in,
    hTof_heavy, hTof_subscales, hQ₂fsM, hmass⟩ :=
    hH2 δ hδpos hδ₂' T V hnc hfs hpl
  let ρ : ℝ := δ ^ ((1 : ℝ) / (N₀ : ℝ))
  let δ' : ℝ := δ / (4 * ρ)
  have hρpos : 0 < ρ := Real.rpow_pos_of_pos hδpos _
  have hδ'pos : 0 < δ' := by dsimp [δ']; positivity
  have hδ'eq : δ' = (1 / 4) * δ ^ (1 - 1 / (N₀ : ℝ)) := by
    dsimp [δ', ρ]; rw [Real.rpow_sub hδpos, Real.rpow_one]; ring
  have hρ_min : ρ ≤ min δ_min (1 / 4) := by
    have h := hδ_ρ δ hδpos ((hδL'.trans (min_le_left _ _)).trans (min_le_left _ _))
    have hpos : 0 < min δ_min (1 / 4) := lt_min hδ_min_p (by norm_num)
    calc ρ = min δ_min (1 / 4) * (1 / min δ_min (1 / 4) * ρ) := by field_simp [hpos.ne']
      _ ≤ min δ_min (1 / 4) * 1 := mul_le_mul_of_nonneg_left h hpos.le
      _ = min δ_min (1 / 4) := mul_one _
  have hρle : ρ ≤ 1 / 4 := hρ_min.trans (min_le_right _ _)
  have hρle1 : ρ ≤ 1 := hρle.trans (by norm_num)
  have hρle_δ₁ : ρ ≤ δ₁ := (hρ_min.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hρle_δ₂ : ρ ≤ δ₂ := (hρ_min.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδ'_min : δ' ≤ min δ_min (1 / 2) := by
    have h := hδ_d1 δ hδpos ((hδL'.trans (min_le_left _ _)).trans (min_le_right _ _))
    have hpos : 0 < min δ_min (1 / 2) := lt_min hδ_min_p (by norm_num)
    rw [hδ'eq]
    calc (1 / 4) * δ ^ (1 - 1 / (N₀ : ℝ))
        = min δ_min (1 / 2) * (1 / (4 * min δ_min (1 / 2)) * δ ^ (1 - 1 / (N₀ : ℝ))) := by
            field_simp [hpos.ne']
      _ ≤ min δ_min (1 / 2) * 1 := mul_le_mul_of_nonneg_left h hpos.le
      _ = min δ_min (1 / 2) := mul_one _
  have hδ'_le1 : δ' ≤ δ₁ := (hδ'_min.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδ'_half : δ' ≤ 1 / 2 := hδ'_min.trans (min_le_right _ _)
  have hδ'_neg : δ ^ (-η₁ * (1 - 1 / (N₀ : ℝ))) ≤ δ' ^ (-η₁) := by
    rw [hδ'eq, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hδpos.le _), ← Real.rpow_mul hδpos.le]
    have h14 : (1 : ℝ) ≤ (1 / 4 : ℝ) ^ (-η₁) := by
      calc (1 : ℝ) = (1 / 4 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
        _ ≤ (1 / 4 : ℝ) ^ (-η₁) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    rw [show (1 - 1 / (N₀ : ℝ)) * -η₁ = -η₁ * (1 - 1 / (N₀ : ℝ)) by ring]
    calc δ ^ (-η₁ * (1 - 1 / (N₀ : ℝ))) = 1 * δ ^ (-η₁ * (1 - 1 / (N₀ : ℝ))) := (one_mul _).symm
      _ ≤ (1 / 4 : ℝ) ^ (-η₁) * δ ^ (-η₁ * (1 - 1 / (N₀ : ℝ))) :=
          mul_le_mul_of_nonneg_right h14 (Real.rpow_nonneg hδpos.le _)
  have hr0_eq : δ ^ (-σ) / (δ ^ (((L : ℝ) + 1) / ((L : ℝ) * N₀))) ^ 2 = δ ^ (-μ) / ρ ^ 2 := by
    have h1 : δ ^ (((L : ℝ) + 1) / ((L : ℝ) * N₀)) = ρ * δ ^ γ := by
      dsimp [ρ, γ]; rw [← Real.rpow_add hδpos]; congr 1
      field_simp [hL_pos.ne', hN₀_pos.ne']
    rw [h1, mul_pow]
    have h2 : (δ ^ γ) ^ 2 = δ ^ (2 * γ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hδpos.le]; congr 1; push_cast; ring
    rw [h2, div_mul_eq_div_div, div_right_comm, ← Real.rpow_sub hδpos]
    congr 2; dsimp [μ]; ring
  rw [hr0_eq] at hQ₂card hTof_heavy
  -- Derive FS m₁ σ₁ ρ Q' and FS m₂ σ₂ ρ Q' for any Q' ⊆ Q₂ from hQ₂fsM
  have hQ₂_fs1 : ∀ Q' ⊆ Q₂, ∀ k ∈ Finset.Ioo 0 m₁, ∃ R : Finset (Direction 3 × Space 3),
      (R.card : ℝ) ≤ ρ ^ (-σ₁) / (ρ ^ ((k : ℝ) / m₁)) ^ 2 ∧
      ∀ p ∈ Q', ∃ q ∈ R, {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • ↑p.1) ≤ ρ} ⊆
        {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (q.2 + t • ↑q.1) ≤ ρ ^ ((k : ℝ) / m₁)} := by
    intro Q' hsub k hk
    rw [Finset.mem_Ioo] at hk
    have hk' : k * m₂ ∈ Finset.Ioo 0 M₂ := by
      rw [Finset.mem_Ioo]; dsimp [M₂]; exact ⟨Nat.mul_pos hk.1 (by omega), Nat.mul_lt_mul_of_pos_right hk.2 (by omega)⟩
    obtain ⟨R, hRc, hRcov⟩ := hQ₂fsM (k * m₂) hk'
    have hdiv : ((k * m₂ : ℕ) : ℝ) / (M₂ : ℝ) = (k : ℝ) / (m₁ : ℝ) := by
      dsimp [M₂]; push_cast; have hm2ne : (m₂ : ℝ) ≠ 0 := by positivity
      exact mul_div_mul_right (k : ℝ) (m₁ : ℝ) hm2ne
    rw [hdiv] at hRc hRcov
    have hpow : ρ ^ (-σ_min) ≤ ρ ^ (-σ₁) :=
      Real.rpow_le_rpow_of_exponent_ge hρpos hρle1 (by linarith [min_le_left σ₁ σ₂])
    exact ⟨R, hRc.trans (div_le_div_of_nonneg_right hpow (sq_nonneg _)), fun p hp => hRcov p (hsub hp)⟩
  have hQ₂_fs2 : ∀ Q' ⊆ Q₂, ∀ k ∈ Finset.Ioo 0 m₂, ∃ R : Finset (Direction 3 × Space 3),
      (R.card : ℝ) ≤ ρ ^ (-σ₂) / (ρ ^ ((k : ℝ) / m₂)) ^ 2 ∧
      ∀ p ∈ Q', ∃ q ∈ R, {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • ↑p.1) ≤ ρ} ⊆
        {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (q.2 + t • ↑q.1) ≤ ρ ^ ((k : ℝ) / m₂)} := by
    intro Q' hsub k hk
    rw [Finset.mem_Ioo] at hk
    have hk' : m₁ * k ∈ Finset.Ioo 0 M₂ := by
      rw [Finset.mem_Ioo]; dsimp [M₂]; exact ⟨Nat.mul_pos (by omega) hk.1, Nat.mul_lt_mul_of_pos_left hk.2 (by omega)⟩
    obtain ⟨R, hRc, hRcov⟩ := hQ₂fsM (m₁ * k) hk'
    have hdiv : ((m₁ * k : ℕ) : ℝ) / (M₂ : ℝ) = (k : ℝ) / (m₂ : ℝ) := by
      dsimp [M₂]; push_cast; have hm1ne : (m₁ : ℝ) ≠ 0 := by positivity
      exact mul_div_mul_left (k : ℝ) (m₂ : ℝ) hm1ne
    rw [hdiv] at hRc hRcov
    have hpow : ρ ^ (-σ_min) ≤ ρ ^ (-σ₂) :=
      Real.rpow_le_rpow_of_exponent_ge hρpos hρle1 (by linarith [min_le_right σ₁ σ₂])
    exact ⟨R, hRc.trans (div_le_div_of_nonneg_right hpow (sq_nonneg _)), fun p hp => hRcov p (hsub hp)⟩
  have hloc : ∀ q ∈ Q₂, ∀ Sq, MeasurableSet Sq →
      ENNReal.ofReal (δ ^ (3 * η + 2 * μ) * ((Tof q).card : ℝ) * δ ^ 2) ≤
        ∑ p ∈ Tof q, volume ({x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • ↑p.1) ≤ δ} ∩ Sq) →
      ENNReal.ofReal (C_min * 64 * ρ ^ 2 * δ' ^ ε') ≤ volume Sq := by
    intro q hq Sq hSq_meas hSq_mass
    let M : ℝ := (T.card : ℝ) * δ ^ η / (49e12 * (δ ^ (-μ) / ρ ^ 2))
    let θ_sh : ℝ := δ ^ (3 * η + 2 * μ)
    have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hnc.2.1.card_pos
    have hMpos : 0 < M := by dsimp [M]; positivity
    have hθsh_pos : 0 < θ_sh := Real.rpow_pos_of_pos hδpos _
    have hab_d' : ∀ (T' : Finset (Direction 3 × Space 3)) (V' : Set (Space 3)),
        (MeasurableSet V' ∧ T'.Nonempty ∧ (∀ p ∈ T', ‖p.2‖ ≤ 2) ∧
          (∀ p ∈ T', ∀ q ∈ T', p ≠ q → δ' ≤ dist (p.1 : Space 3) ↑q.1 ∨ δ' ≤ dist p.2 q.2) ∧
          (T'.card : ℝ) ≤ δ' ^ (-η₁) / δ' ^ 2 ∧
          (∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) x₀ a b c, 0 < a → 0 < b → 0 < c → ∀ T'' ⊆ T',
            (∀ p ∈ T'', {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • ↑p.1) ≤ δ'} ⊆
              (fun z => U z + x₀) '' {z | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}) →
            (T''.card : ℝ) ≤ δ' ^ (-η₁) * (a * b * c) * T'.card) ∧
          (∀ p ∈ T', ENNReal.ofReal (δ' ^ η₁ * δ' ^ 2) ≤
            volume ({x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • ↑p.1) ≤ δ'} ∩ V'))) →
        (∀ k ∈ Finset.Ioo 0 m₁, ∃ R : Finset (Direction 3 × Space 3),
          (R.card : ℝ) ≤ δ' ^ (-σ₁) / (δ' ^ ((k : ℝ) / m₁)) ^ 2 ∧
          ∀ p ∈ T', ∃ q ∈ R, {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • ↑p.1) ≤ δ'} ⊆
            {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (q.2 + t • ↑q.1) ≤ δ' ^ ((k : ℝ) / m₁)}) →
        ENNReal.ofReal (C_min * δ' ^ ε') ≤ volume V' := by
      intro T' V' hnc' hfs'
      have hv := hab δ' hδ'pos hδ'_le1 T' V' hnc'
        ⟨T', Finset.Subset.refl _, by linarith [Nat.cast_nonneg (α := ℝ) T'.card], hfs'⟩
      exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left C₁ C₂)
        (Real.rpow_nonneg hδ'pos.le _))).trans hv
    apply h1 hδpos hρpos hρle hδ'_half hη_pos hη₁ hσ₁ hC_min_p hMpos hθsh_pos
      hab_d' T V q (Tof q) Sq hnc hSq_meas (hTof_sub q hq) (hTof_in q hq)
      (hTof_heavy q hq) hSq_mass (hTof_subscales q hq)
    · have hc := hδ_cwa δ hδpos ((hδL'.trans (min_le_right _ _)).trans (min_le_left _ _))
      have hsimp : 4608 * δ ^ (-2 * η) * (16 / θ_sh) *
          (512 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) / M) =
          Kcwa * δ ^ (-(7 * η + 3 * μ)) :=
        cwa_alg_simp hδpos hρpos hTpos
      rw [hsimp]
      have hsplit : Kcwa * δ ^ (-(7 * η + 3 * μ)) =
          (Kcwa * δ ^ (η₁ * (1 - 1 / (N₀ : ℝ)) - (7 * η + 3 * μ))) *
            δ ^ (-η₁ * (1 - 1 / (N₀ : ℝ))) := by
        rw [mul_assoc Kcwa, ← Real.rpow_add hδpos]; congr 2; ring
      rw [hsplit]
      calc (Kcwa * δ ^ (η₁ * (1 - 1 / (N₀ : ℝ)) - (7 * η + 3 * μ))) *
            δ ^ (-η₁ * (1 - 1 / (N₀ : ℝ)))
          ≤ 1 * δ ^ (-η₁ * (1 - 1 / (N₀ : ℝ))) := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hδpos.le _)
        _ = δ ^ (-η₁ * (1 - 1 / (N₀ : ℝ))) := one_mul _
        _ ≤ δ' ^ (-η₁) := hδ'_neg
    · have hcd := hδ_card δ hδpos (((hδL'.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _))
      have hsplit : δ ^ (-2 * η) =
          (1 * δ ^ (η₁ * (1 - 1 / (N₀ : ℝ)) - 2 * η)) * δ ^ (-η₁ * (1 - 1 / (N₀ : ℝ))) := by
        rw [one_mul, ← Real.rpow_add hδpos]; congr 1; ring
      rw [hsplit]
      calc (1 * δ ^ (η₁ * (1 - 1 / (N₀ : ℝ)) - 2 * η)) * δ ^ (-η₁ * (1 - 1 / (N₀ : ℝ)))
          ≤ 1 * δ ^ (-η₁ * (1 - 1 / (N₀ : ℝ))) := mul_le_mul_of_nonneg_right hcd (Real.rpow_nonneg hδpos.le _)
        _ = δ ^ (-η₁ * (1 - 1 / (N₀ : ℝ))) := one_mul _
        _ ≤ δ' ^ (-η₁) := hδ'_neg
    · have hsh := hδ_sh δ hδpos (((hδL'.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _))
      have hrhs : θ_sh / 2 * δ ^ 2 / (64 * ρ ^ 2) = (θ_sh / 8) * δ' ^ 2 := by
        dsimp [δ']; field_simp [hρpos.ne']; ring
      rw [hrhs]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg δ')
      have hδ'_pos_le : δ' ^ η₁ ≤ δ ^ (η₁ * (1 - 1 / (N₀ : ℝ))) := by
        rw [hδ'eq, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hδpos.le _), ← Real.rpow_mul hδpos.le]
        have h14 : (1 / 4 : ℝ) ^ η₁ ≤ 1 := by
          calc (1 / 4 : ℝ) ^ η₁ ≤ (1 / 4 : ℝ) ^ (0 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hη₁.le
            _ = 1 := Real.rpow_zero _
        rw [show (1 - 1 / (N₀ : ℝ)) * η₁ = η₁ * (1 - 1 / (N₀ : ℝ)) by ring]
        calc (1 / 4 : ℝ) ^ η₁ * δ ^ (η₁ * (1 - 1 / (N₀ : ℝ)))
            ≤ 1 * δ ^ (η₁ * (1 - 1 / (N₀ : ℝ))) := mul_le_mul_of_nonneg_right h14 (Real.rpow_nonneg hδpos.le _)
          _ = δ ^ (η₁ * (1 - 1 / (N₀ : ℝ))) := one_mul _
      refine hδ'_pos_le.trans ?_
      have hsplit : δ ^ (η₁ * (1 - 1 / (N₀ : ℝ))) =
          (δ ^ (η₁ * (1 - 1 / (N₀ : ℝ)) - (3 * η + 2 * μ))) * θ_sh := by
        dsimp [θ_sh]; rw [← Real.rpow_add hδpos]; congr 1; ring
      rw [hsplit]
      have hdiv8 : δ ^ (η₁ * (1 - 1 / (N₀ : ℝ)) - (3 * η + 2 * μ)) ≤ 1 / 8 := by linarith
      calc δ ^ (η₁ * (1 - 1 / (N₀ : ℝ)) - (3 * η + 2 * μ)) * θ_sh
          ≤ (1 / 8) * θ_sh := mul_le_mul_of_nonneg_right hdiv8 hθsh_pos.le
        _ = θ_sh / 8 := by ring
  have hvol := hH3 δ hδpos hδ₃' T V n Q₂ Tof hnc hn hQ₂sub hQ₂sep hQ₂card hTof_sub hTof_disj
    hTof_in hTof_heavy hloc
    (fun Q' hsub W hnc' => (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left C₁ C₂)
      (Real.rpow_nonneg hρpos.le _))).trans (hab ρ hρpos hρle_δ₁ Q' W hnc'
        ⟨Q', Finset.Subset.refl _, by linarith [Nat.cast_nonneg (α := ℝ) Q'.card], hQ₂_fs1 Q' hsub⟩))
    (fun Q' hsub W hnc' hsp' => (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right C₁ C₂)
      (Real.rpow_nonneg hρpos.le _))).trans (hstr ρ hρpos hρle_δ₂ Q' W hnc' (hQ₂_fs2 Q' hsub) hsp'))
    hmass
  simpa only [one_mul] using hvol

end OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1

namespace Child0

-- Credit: @bigdegenenergy

namespace OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1

open OMA.S_mo_379489 OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1 MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

abbrev S := Space 3
abbrev D := Direction 3
abbrev P := D × S

def tb (r : ℝ) (p : P) : Set S :=
  {x : S | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : S)) ≤ r}

def prism (U : S ≃ₗᵢ[ℝ] S) (x₀ : S) (a b c : ℝ) : Set S :=
  (fun z : S => U z + x₀) '' {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}

lemma volume_box_Icc {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ} (h0 : a₀ ≤ b₀) (h1 : a₁ ≤ b₁) (_h2 : a₂ ≤ b₂) :
    volume {z : S | z 0 ∈ Icc a₀ b₀ ∧ z 1 ∈ Icc a₁ b₁ ∧ z 2 ∈ Icc a₂ b₂} =
      ENNReal.ofReal ((b₀ - a₀) * (b₁ - a₁) * (b₂ - a₂)) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 3)
  let box : Set (Fin 3 → ℝ) := Set.univ.pi ![Icc a₀ b₀, Icc a₁ b₁, Icc a₂ b₂]
  have hpre : {z : S | z 0 ∈ Icc a₀ b₀ ∧ z 1 ∈ Icc a₁ b₁ ∧ z 2 ∈ Icc a₂ b₂} =
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' box := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, box, Set.mem_univ_pi]
    constructor
    · rintro ⟨hz0, hz1, hz2⟩ i
      fin_cases i
      · exact hz0
      · exact hz1
      · exact hz2
    · intro h
      exact ⟨h 0, h 1, h 2⟩
  rw [hpre]
  have hmeas_box : MeasurableSet box :=
    MeasurableSet.univ_pi (fun i => by fin_cases i <;> exact measurableSet_Icc)
  rw [hmp.measure_preimage hmeas_box.nullMeasurableSet, volume_pi_pi, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Real.volume_Icc]
  rw [← ENNReal.ofReal_mul (sub_nonneg.mpr h0),
    ← ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h1))]

lemma volume_prism (U : S ≃ₗᵢ[ℝ] S) (x₀ : S) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    volume (prism U x₀ a b c) = ENNReal.ofReal (a * b * c) := by
  unfold prism
  have himg : (fun z : S => U z + x₀) '' {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c} =
      (fun y : S => y + x₀) '' (U '' {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}) := by
    rw [Set.image_image]
  rw [himg]
  have hadd : volume ((fun y : S => y + x₀) '' (U '' {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c})) =
      volume (U '' {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}) := by
    have hpre : (fun y : S => y + x₀) '' (U '' {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}) =
        (fun y : S => y + (-x₀)) ⁻¹' (U '' {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}) := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨w, hw, rfl⟩
        simpa [add_assoc] using hw
      · intro hy
        exact ⟨y + (-x₀), hy, by abel⟩
    rw [hpre, measure_preimage_add_right]
  rw [hadd]
  have hmeas : MeasurableSet {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c} := by
    have hpre : {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c} =
        ((fun z : S => z 0) ⁻¹' Icc 0 a) ∩ ((fun z : S => z 1) ⁻¹' Icc 0 b) ∩
        ((fun z : S => z 2) ⁻¹' Icc 0 c) := by ext z; simp [and_assoc]
    rw [hpre]
    exact ((measurableSet_Icc.preimage (EuclideanSpace.proj 0).continuous.measurable).inter
      (measurableSet_Icc.preimage (EuclideanSpace.proj 1).continuous.measurable)).inter
      (measurableSet_Icc.preimage (EuclideanSpace.proj 2).continuous.measurable)
  rw [U.image_eq_preimage_symm, U.symm.measurePreserving.measure_preimage hmeas.nullMeasurableSet]
  simpa using volume_box_Icc ha hb hc

lemma exists_isometry_e0 (u : D) :
    ∃ U : S ≃ₗᵢ[ℝ] S, U (EuclideanSpace.single 0 1) = (u : S) := by
  let e0 : S := EuclideanSpace.single 0 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hu : ‖(u : S)‖ = 1 := by simp
  by_cases h : (u : S) = e0
  · exact ⟨LinearIsometryEquiv.refl ℝ S, h.symm⟩
  · let w : S := (u : S) - e0
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr h
    have hw_sq : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_ne)
    let f : S →ₗ[ℝ] S :=
      LinearMap.id - ((2 / ‖w‖ ^ 2) • (innerSL ℝ w : S →ₗ[ℝ] ℝ)).smulRight w
    have hf_apply : ∀ x : S, f x = x - (2 * ⟪w, x⟫ / ‖w‖ ^ 2) • w := by
      intro x
      simp [f, mul_div_assoc, div_mul_eq_mul_div]
    have hf_norm : ∀ x : S, ‖f x‖ = ‖x‖ := by
      intro x
      rw [hf_apply]
      have hsq : ‖x - (2 * ⟪w, x⟫ / ‖w‖ ^ 2) • w‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_sub_sq_real, inner_smul_right, real_inner_comm x w, norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs]
        field_simp [hw_sq]
        ring
      nlinarith [norm_nonneg (x - (2 * ⟪w, x⟫ / ‖w‖ ^ 2) • w), norm_nonneg x]
    have hf_invol : ∀ x : S, f (f x) = x := by
      intro x
      rw [hf_apply, hf_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hcoeff : 2 * (⟪w, x⟫ - 2 * ⟪w, x⟫ / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 =
          -(2 * ⟪w, x⟫ / ‖w‖ ^ 2) := by
        field_simp [hw_sq]
        ring
      rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]
    let e : S ≃ₗ[ℝ] S := LinearEquiv.ofLinearMap f f (LinearMap.ext hf_invol) (LinearMap.ext hf_invol)
    let U : S ≃ₗᵢ[ℝ] S := { e with norm_map' := hf_norm }
    refine ⟨U, ?_⟩
    change f e0 = (u : S)
    rw [hf_apply]
    have hnorm_w : ‖w‖ ^ 2 = 2 - 2 * ⟪(u : S), e0⟫ := by
      dsimp [w]
      rw [norm_sub_sq_real, hu, he0]
      ring
    have hinner : ⟪w, e0⟫ = ⟪(u : S), e0⟫ - 1 := by
      dsimp [w]
      rw [inner_sub_left, real_inner_self_eq_norm_sq, he0]
      ring
    have hc : 2 * ⟪w, e0⟫ / ‖w‖ ^ 2 = -1 := by
      rw [hinner, hnorm_w]
      rw [div_eq_iff (by rw [← hnorm_w]; exact hw_sq)]
      ring
    rw [hc, neg_one_smul, sub_neg_eq_add]
    dsimp [w]
    abel

lemma tb_subset_prism {r : ℝ} (_hr : 0 < r) (p : P) :
    ∃ (U : S ≃ₗᵢ[ℝ] S) (x₀ : S), tb r p ⊆ prism U x₀ (1 + 2 * r) (2 * r) (2 * r) := by
  obtain ⟨U, hU⟩ := exists_isometry_e0 p.1
  let shift : S := WithLp.toLp 2 (fun _ => -r)
  refine ⟨U, p.2 + U shift, ?_⟩
  rintro x ⟨t, ht, hdist⟩
  let d : S := U.symm (x - p.2) - t • (EuclideanSpace.single 0 1 : S)
  have hnorm : ‖d‖ ≤ r := by
    have heq : U d = x - (p.2 + t • (p.1 : S)) := by
      dsimp [d]
      rw [map_sub, LinearIsometryEquiv.apply_symm_apply, map_smul, hU]
      abel
    rw [← U.norm_map, heq, ← dist_eq_norm]
    exact hdist
  have hcoord : ∀ i : Fin 3, |d i| ≤ r := fun i => (PiLp.norm_apply_le d i).trans hnorm
  let z : S := U.symm (x - p.2) - shift
  refine ⟨z, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · have h0 := abs_le.mp (hcoord 0)
      have hd0 : d 0 = (U.symm (x - p.2)) 0 - t := by simp [d, EuclideanSpace.single]
      have hz0 : z 0 = (U.symm (x - p.2)) 0 + r := by simp [z, shift]
      rw [mem_Icc, hz0]
      constructor <;> linarith [ht.1, ht.2, h0.1, h0.2, hd0]
    · have h1 := abs_le.mp (hcoord 1)
      have hd1 : d 1 = (U.symm (x - p.2)) 1 := by simp [d, EuclideanSpace.single]
      have hz1 : z 1 = (U.symm (x - p.2)) 1 + r := by simp [z, shift]
      rw [mem_Icc, hz1]
      constructor <;> linarith [h1.1, h1.2, hd1]
    · have h2 := abs_le.mp (hcoord 2)
      have hd2 : d 2 = (U.symm (x - p.2)) 2 := by simp [d, EuclideanSpace.single]
      have hz2 : z 2 = (U.symm (x - p.2)) 2 + r := by simp [z, shift]
      rw [mem_Icc, hz2]
      constructor <;> linarith [h2.1, h2.2, hd2]
  · dsimp [z]
    rw [map_sub, LinearIsometryEquiv.apply_symm_apply]
    abel

lemma volume_tb_le {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 2) (p : P) :
    volume (tb r p) ≤ ENNReal.ofReal (8 * r ^ 2) := by
  obtain ⟨U, x₀, hsub⟩ := tb_subset_prism hr p
  calc volume (tb r p)
      ≤ volume (prism U x₀ (1 + 2 * r) (2 * r) (2 * r)) := measure_mono hsub
    _ = ENNReal.ofReal ((1 + 2 * r) * (2 * r) * (2 * r)) :=
        volume_prism U x₀ (by linarith) (by linarith) (by linarith)
    _ ≤ ENNReal.ofReal (8 * r ^ 2) := by
        apply ENNReal.ofReal_le_ofReal
        nlinarith

lemma volume_tb_inter_cube_le {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (p : P) (x₀ : S) :
    volume (tb r p ∩ {x : S | ∀ i : Fin 3, x i ∈ Ico (x₀ i) (x₀ i + s)}) ≤
      ENNReal.ofReal (8 * s * r ^ 2) := by
  obtain ⟨U, hU⟩ := exists_isometry_e0 p.1
  let xc : S := x₀ + WithLp.toLp 2 (fun _ => s / 2)
  let zc0 : ℝ := (U.symm (xc - p.2)) 0
  let shift : S := WithLp.toLp 2 ![zc0 - s, -r, -r]
  have hsub : tb r p ∩ {x : S | ∀ i : Fin 3, x i ∈ Ico (x₀ i) (x₀ i + s)} ⊆
      prism U (p.2 + U shift) (2 * s) (2 * r) (2 * r) := by
    rintro x ⟨⟨t, _ht, hdist⟩, hcube⟩
    let d : S := U.symm (x - p.2) - t • (EuclideanSpace.single 0 1 : S)
    have hnorm : ‖d‖ ≤ r := by
      have heq : U d = x - (p.2 + t • (p.1 : S)) := by
        dsimp [d]
        rw [map_sub, LinearIsometryEquiv.apply_symm_apply, map_smul, hU]
        abel
      rw [← U.norm_map, heq, ← dist_eq_norm]
      exact hdist
    have hxc : ‖x - xc‖ ≤ s := by
      have hsq : ‖x - xc‖ ^ 2 ≤ s ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        have hc : ∀ i : Fin 3, (x - xc) i ^ 2 ≤ (s / 2) ^ 2 := by
          intro i
          have hi := hcube i
          have hsub_i : (x - xc) i = x i - (x₀ i + s / 2) := by simp [xc]
          rw [hsub_i]
          nlinarith [hi.1, hi.2]
        nlinarith [hc 0, hc 1, hc 2]
      nlinarith [norm_nonneg (x - xc)]
    have h0_diff : |(U.symm (x - p.2)) 0 - zc0| ≤ s := by
      have heq : (U.symm (x - p.2)) 0 - zc0 = (U.symm (x - xc)) 0 := by
        dsimp [zc0]
        rw [← PiLp.sub_apply, ← map_sub]
        exact congrArg (fun v : S => v 0) (congrArg U.symm (by abel))
      rw [heq]
      calc |(U.symm (x - xc)) 0| ≤ ‖U.symm (x - xc)‖ := PiLp.norm_apply_le (U.symm (x - xc)) 0
        _ = ‖x - xc‖ := U.symm.norm_map _
        _ ≤ s := hxc
    let z : S := U.symm (x - p.2) - shift
    refine ⟨z, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · have h0 := abs_le.mp h0_diff
        have hz0 : z 0 = (U.symm (x - p.2)) 0 - (zc0 - s) := by simp [z, shift]
        rw [mem_Icc, hz0]; constructor <;> linarith
      · have h1 := abs_le.mp ((PiLp.norm_apply_le d 1).trans hnorm)
        have hd1 : d 1 = (U.symm (x - p.2)) 1 := by simp [d, EuclideanSpace.single]
        have hz1 : z 1 = (U.symm (x - p.2)) 1 + r := by simp [z, shift]
        rw [mem_Icc, hz1]; constructor <;> linarith
      · have h2 := abs_le.mp ((PiLp.norm_apply_le d 2).trans hnorm)
        have hd2 : d 2 = (U.symm (x - p.2)) 2 := by simp [d, EuclideanSpace.single]
        have hz2 : z 2 = (U.symm (x - p.2)) 2 + r := by simp [z, shift]
        rw [mem_Icc, hz2]; constructor <;> linarith
    · dsimp [z]
      rw [map_sub, LinearIsometryEquiv.apply_symm_apply]
      abel
  calc volume (tb r p ∩ {x : S | ∀ i : Fin 3, x i ∈ Ico (x₀ i) (x₀ i + s)})
      ≤ volume (prism U (p.2 + U shift) (2 * s) (2 * r) (2 * r)) := measure_mono hsub
    _ = ENNReal.ofReal ((2 * s) * (2 * r) * (2 * r)) :=
        volume_prism U _ (by linarith) (by linarith) (by linarith)
    _ = ENNReal.ofReal (8 * s * r ^ 2) := by congr 1; ring

lemma det_adjoint_eq (L : S →ₗ[ℝ] S) : L.adjoint.det = L.det := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis, ← LinearMap.det_toMatrix b.toBasis]
  have htr : LinearMap.toMatrix b.toBasis b.toBasis L.adjoint =
      Matrix.transpose (LinearMap.toMatrix b.toBasis b.toBasis L) := by
    ext i j
    simp only [Matrix.transpose_apply, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis, b.repr_apply_apply]
    rw [LinearMap.adjoint_inner_right, real_inner_comm]
  rw [htr, Matrix.det_transpose]

lemma abs_det_isometry (U : S ≃ₗᵢ[ℝ] S) : |U.toLinearEquiv.toLinearMap.det| = 1 := by
  have hadj : U.toLinearEquiv.toLinearMap.adjoint = U.symm.toLinearEquiv.toLinearMap := by
    apply LinearMap.ext_iff.mpr
    intro y
    apply ext_inner_left ℝ
    intro x
    rw [LinearMap.adjoint_inner_right]
    change ⟪U x, y⟫ = ⟪x, U.symm y⟫
    rw [← U.inner_map_map x (U.symm y), LinearIsometryEquiv.apply_symm_apply]
  have hsq : U.toLinearEquiv.toLinearMap.det ^ 2 = 1 := by
    calc U.toLinearEquiv.toLinearMap.det ^ 2
        = U.toLinearEquiv.toLinearMap.det * U.toLinearEquiv.toLinearMap.adjoint.det := by
            rw [det_adjoint_eq, sq]
      _ = (U.toLinearEquiv.toLinearMap ∘ₗ U.symm.toLinearEquiv.toLinearMap).det := by
            rw [hadj, LinearMap.det_comp]
      _ = (LinearMap.id : S →ₗ[ℝ] S).det := by
            congr 1; ext x; simp
      _ = 1 := LinearMap.det_id
  rw [← Real.sqrt_sq_eq_abs, hsq, Real.sqrt_one]

lemma svd_prism_enclosure (L : S →ₗ[ℝ] S) (hdet : L.det ≠ 0) (y₀ : S) :
    ∃ (U : S ≃ₗᵢ[ℝ] S) (x₀ : S) (a b c : ℝ),
      0 < a ∧ 0 < b ∧ 0 < c ∧ a * b * c = 8 * |L.det| ∧
      (fun z : S => L z + y₀) '' {z : S | z 0 ∈ Icc 0 1 ∧ z 1 ∈ Icc 0 1 ∧ z 2 ∈ Icc 0 1} ⊆
        prism U x₀ a b c := by
  let T : S →ₗ[ℝ] S := L ∘ₗ L.adjoint
  have hTsym : T.IsSymmetric := by
    intro x y
    change ⟪L (L.adjoint x), y⟫ = ⟪x, L (L.adjoint y)⟫
    rw [← LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
  have hfin : Module.finrank ℝ S = 3 := by simp [S]
  let b : OrthonormalBasis (Fin 3) ℝ S := hTsym.eigenvectorBasis hfin
  let lam : Fin 3 → ℝ := hTsym.eigenvalues hfin
  have hlam_eq : ∀ i : Fin 3, lam i = ‖L.adjoint (b i)‖ ^ 2 := by
    intro i
    have heig : T (b i) = (lam i) • (b i) := hTsym.apply_eigenvectorBasis hfin i
    have h1 : ⟪b i, T (b i)⟫ = lam i := by
      rw [heig, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i]
      ring
    have h2 : ⟪b i, T (b i)⟫ = ‖L.adjoint (b i)‖ ^ 2 := by
      change ⟪b i, L (L.adjoint (b i))⟫ = ‖L.adjoint (b i)‖ ^ 2
      rw [← LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    linarith
  have hlam_nonneg : ∀ i : Fin 3, 0 ≤ lam i := fun i => by rw [hlam_eq i]; positivity
  have hprod_lam : ∏ i : Fin 3, lam i = L.det ^ 2 := by
    have h1 : T.det = ∏ i : Fin 3, lam i := by simpa [lam] using hTsym.det_eq_prod_eigenvalues hfin
    have h2 : T.det = L.det ^ 2 := by
      dsimp [T]
      rw [LinearMap.det_comp, det_adjoint_eq, sq]
    linarith
  have hlam_pos : ∀ i : Fin 3, 0 < lam i := by
    intro i
    refine lt_of_le_of_ne (hlam_nonneg i) ?_
    intro h0
    have hprod0 : ∏ j : Fin 3, lam j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) h0.symm
    rw [hprod_lam] at hprod0
    exact hdet (sq_eq_zero_iff.mp hprod0)
  let U : S ≃ₗᵢ[ℝ] S := (EuclideanSpace.basisFun (Fin 3) ℝ).equiv b (Equiv.refl (Fin 3))
  let s : Fin 3 → ℝ := fun i => Real.sqrt (lam i)
  have hs_pos : ∀ i, 0 < s i := fun i => Real.sqrt_pos.mpr (hlam_pos i)
  let c₀ : S := WithLp.toLp 2 (fun _ => (1 / 2 : ℝ))
  let off : S := WithLp.toLp 2 s
  refine ⟨U, L c₀ + y₀ - U off, 2 * s 0, 2 * s 1, 2 * s 2,
    by linarith [hs_pos 0], by linarith [hs_pos 1], by linarith [hs_pos 2], ?_, ?_⟩
  · have hprod_s : s 0 * s 1 * s 2 = |L.det| := by
      have hnn : 0 ≤ s 0 * s 1 * s 2 := by positivity
      have hsq : (s 0 * s 1 * s 2) ^ 2 = L.det ^ 2 := by
        calc (s 0 * s 1 * s 2) ^ 2
            = (s 0) ^ 2 * (s 1) ^ 2 * (s 2) ^ 2 := by ring
          _ = lam 0 * lam 1 * lam 2 := by
              rw [Real.sq_sqrt (hlam_pos 0).le, Real.sq_sqrt (hlam_pos 1).le,
                Real.sq_sqrt (hlam_pos 2).le]
          _ = ∏ i : Fin 3, lam i := by simp [Fin.prod_univ_three]
          _ = L.det ^ 2 := hprod_lam
      rw [← Real.sqrt_sq hnn, hsq, Real.sqrt_sq_eq_abs]
    linarith
  · rintro _ ⟨z, ⟨hz0, hz1, hz2⟩, rfl⟩
    let w : S := z - c₀
    have hw_norm : ‖w‖ ≤ 1 := by
      have hsq : ‖w‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        have s0 : w 0 ^ 2 ≤ 1 / 4 := by
          have : w 0 = z 0 - 1 / 2 := by simp [w, c₀]
          rw [this]; nlinarith [hz0.1, hz0.2]
        have s1 : w 1 ^ 2 ≤ 1 / 4 := by
          have : w 1 = z 1 - 1 / 2 := by simp [w, c₀]
          rw [this]; nlinarith [hz1.1, hz1.2]
        have s2 : w 2 ^ 2 ≤ 1 / 4 := by
          have : w 2 = z 2 - 1 / 2 := by simp [w, c₀]
          rw [this]; nlinarith [hz2.1, hz2.2]
        linarith
      nlinarith [norm_nonneg w]
    let u : S := U.symm (L w) + off
    refine ⟨u, ?_, ?_⟩
    · have hcoord : ∀ i : Fin 3, |U.symm (L w) i| ≤ s i := by
        intro i
        have hi : U.symm (L w) i = ⟪b i, L w⟫ := by
          have hrep : U.symm (L w) = b.repr (L w) := by
            apply U.injective
            rw [LinearIsometryEquiv.apply_symm_apply]
            symm
            rw [OrthonormalBasis.equiv_apply_euclideanSpace]
            simpa only [b.repr_apply_apply] using b.sum_repr' (L w)
          rw [hrep, b.repr_apply_apply]
        rw [hi, ← LinearMap.adjoint_inner_left]
        have hnorm_adj : ‖L.adjoint (b i)‖ = s i := by
          rw [← Real.sqrt_sq (norm_nonneg _), ← hlam_eq i]
        calc |⟪L.adjoint (b i), w⟫|
            ≤ ‖L.adjoint (b i)‖ * ‖w‖ := abs_real_inner_le_norm _ _
          _ ≤ s i * 1 := by rw [hnorm_adj]; exact mul_le_mul_of_nonneg_left hw_norm (hs_pos i).le
          _ = s i := mul_one _
      refine ⟨?_, ?_, ?_⟩
      · have h0 := abs_le.mp (hcoord 0)
        have hu0 : u 0 = U.symm (L w) 0 + s 0 := by simp [u, off]
        rw [mem_Icc, hu0]; constructor <;> linarith
      · have h1 := abs_le.mp (hcoord 1)
        have hu1 : u 1 = U.symm (L w) 1 + s 1 := by simp [u, off]
        rw [mem_Icc, hu1]; constructor <;> linarith
      · have h2 := abs_le.mp (hcoord 2)
        have hu2 : u 2 = U.symm (L w) 2 + s 2 := by simp [u, off]
        rw [mem_Icc, hu2]; constructor <;> linarith
    · dsimp [u, w]
      rw [map_add, LinearIsometryEquiv.apply_symm_apply, map_sub]
      abel

lemma tb_flip (r : ℝ) (p : P) :
    tb r (⟨-(p.1 : S), by simp⟩, p.2 + (p.1 : S)) = tb r p := by
  ext x
  constructor
  · rintro ⟨t, ht, hdist⟩
    refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    have heq : p.2 + (1 - t) • (p.1 : S) = p.2 + (p.1 : S) + t • -(p.1 : S) := by module
    rw [heq]
    exact hdist
  · rintro ⟨t, ht, hdist⟩
    refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    have heq : p.2 + (p.1 : S) + (1 - t) • -(p.1 : S) = p.2 + t • (p.1 : S) := by module
    rw [heq]
    exact hdist

lemma tb_subset_tb_coords {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (p q : P)
    (hsub : tb r₁ p ⊆ tb r₂ q) :
    (‖(p.1 : S) - (q.1 : S)‖ ≤ 4 * r₂ ∧ ‖p.2 - q.2‖ ≤ 3 * r₂) ∨
    (‖(p.1 : S) + (q.1 : S)‖ ≤ 4 * r₂ ∧ ‖p.2 - (q.2 + (q.1 : S))‖ ≤ 3 * r₂) := by
  have hp0 : p.2 ∈ tb r₁ p := ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp [hr₁]⟩
  have hp1 : p.2 + (p.1 : S) ∈ tb r₁ p := ⟨1, ⟨zero_le_one, le_refl 1⟩, by simp [hr₁]⟩
  obtain ⟨t₀, ht₀, hd₀⟩ := hsub hp0
  obtain ⟨t₁, ht₁, hd₁⟩ := hsub hp1
  rw [dist_eq_norm] at hd₀ hd₁
  have hp_norm : ‖(p.1 : S)‖ = 1 := by simp
  have hq_norm : ‖(q.1 : S)‖ = 1 := by simp
  have hdiff : ‖(p.1 : S) - (t₁ - t₀) • (q.1 : S)‖ ≤ 2 * r₂ := by
    have heq : (p.1 : S) - (t₁ - t₀) • (q.1 : S) =
        (p.2 + (p.1 : S) - (q.2 + t₁ • (q.1 : S))) - (p.2 - (q.2 + t₀ • (q.1 : S))) := by module
    rw [heq]
    exact (norm_sub_le _ _).trans (by linarith)
  have habs_lb : 1 - 2 * r₂ ≤ |t₁ - t₀| := by
    have h1 : ‖(p.1 : S)‖ - ‖(t₁ - t₀) • (q.1 : S)‖ ≤ ‖(p.1 : S) - (t₁ - t₀) • (q.1 : S)‖ :=
      norm_sub_norm_le _ _
    rw [hp_norm, norm_smul, Real.norm_eq_abs, hq_norm, mul_one] at h1
    linarith
  by_cases hle : t₀ ≤ t₁
  · left
    have hdt : 1 - 2 * r₂ ≤ t₁ - t₀ := by rwa [abs_of_nonneg (by linarith)] at habs_lb
    have ht₀_le : t₀ ≤ 2 * r₂ := by linarith [ht₁.2]
    constructor
    · have heq : (p.1 : S) - (q.1 : S) =
          ((p.1 : S) - (t₁ - t₀) • (q.1 : S)) + (t₁ - t₀ - 1) • (q.1 : S) := by module
      rw [heq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, hq_norm, mul_one]
      have habs : |t₁ - t₀ - 1| ≤ 2 * r₂ := abs_le.mpr ⟨by linarith, by linarith [ht₀.1, ht₁.2]⟩
      linarith
    · have heq : p.2 - q.2 = (p.2 - (q.2 + t₀ • (q.1 : S))) + t₀ • (q.1 : S) := by abel
      rw [heq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, hq_norm, mul_one, abs_of_nonneg ht₀.1]
      linarith
  · right
    have hdt : 1 - 2 * r₂ ≤ t₀ - t₁ := by
      have : |t₁ - t₀| = t₀ - t₁ := by rw [abs_of_neg (by linarith)]; ring
      linarith
    have ht₀_ge : 1 - 2 * r₂ ≤ t₀ := by linarith [ht₁.1]
    constructor
    · have heq : (p.1 : S) + (q.1 : S) =
          ((p.1 : S) - (t₁ - t₀) • (q.1 : S)) + (t₁ - t₀ + 1) • (q.1 : S) := by module
      rw [heq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, hq_norm, mul_one]
      have habs : |t₁ - t₀ + 1| ≤ 2 * r₂ := abs_le.mpr ⟨by linarith [ht₀.2, ht₁.1], by linarith⟩
      linarith
    · have heq : p.2 - (q.2 + (q.1 : S)) =
          (p.2 - (q.2 + t₀ • (q.1 : S))) + (t₀ - 1) • (q.1 : S) := by module
      rw [heq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, hq_norm, mul_one]
      have habs : |t₀ - 1| ≤ 2 * r₂ := abs_le.mpr ⟨by linarith, by linarith [ht₀.2]⟩
      linarith

lemma tb_subset_of_close {r₁ α β : ℝ} {p q : P}
    (h1 : ‖(p.1 : S) - (q.1 : S)‖ ≤ α) (h2 : ‖p.2 - q.2‖ ≤ β) :
    tb r₁ p ⊆ tb (r₁ + α + β) q := by
  rintro x ⟨t, ht, hdist⟩
  refine ⟨t, ht, ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  have heq : x - (q.2 + t • (q.1 : S)) =
      (x - (p.2 + t • (p.1 : S))) + (p.2 - q.2) + t • ((p.1 : S) - (q.1 : S)) := by module
  rw [heq]
  have h1' : ‖t • ((p.1 : S) - (q.1 : S))‖ ≤ α := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc t * ‖(p.1 : S) - (q.1 : S)‖ ≤ 1 * α := mul_le_mul ht.2 h1 (norm_nonneg _) zero_le_one
      _ = α := one_mul α
  calc ‖(x - (p.2 + t • (p.1 : S))) + (p.2 - q.2) + t • ((p.1 : S) - (q.1 : S))‖
      ≤ ‖(x - (p.2 + t • (p.1 : S))) + (p.2 - q.2)‖ + ‖t • ((p.1 : S) - (q.1 : S))‖ := norm_add_le _ _
    _ ≤ ‖x - (p.2 + t • (p.1 : S))‖ + ‖p.2 - q.2‖ + ‖t • ((p.1 : S) - (q.1 : S))‖ := by
        linarith [norm_add_le (x - (p.2 + t • (p.1 : S))) (p.2 - q.2)]
    _ ≤ r₁ + α + β := by linarith

/-- Maximal separated subset of a finite set with respect to a symmetric reflexive-free relation. -/
lemma exists_maximal_separated {α : Type*} [DecidableEq α] (A : Finset α)
    (close : α → α → Prop) [DecidableRel close] (hclose_symm : ∀ x y, close x y → close y x)
    (hclose_refl : ∀ x, close x x) :
    ∃ B ⊆ A, (∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬ close x y) ∧
      (∀ x ∈ A, ∃ y ∈ B, close x y) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨B, hBs, hBsep, hBcov⟩ := ih
    by_cases h : ∃ y ∈ B, close a y
    · refine ⟨B, hBs.trans (Finset.subset_insert a s), hBsep, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact h
      · exact hBcov x hxs
    · push Not at h
      refine ⟨insert a B, Finset.insert_subset_insert a hBs, ?_, ?_⟩
      · intro x hx y hy hne
        rcases Finset.mem_insert.mp hx with hxa | hxB <;>
        rcases Finset.mem_insert.mp hy with hya | hyB
        · exact (hne (hxa.trans hya.symm)).elim
        · rw [hxa]; exact h y hyB
        · rw [hya]; intro hc; exact h x hxB (hclose_symm x a hc)
        · exact hBsep x hxB y hyB hne
      · intro x hx
        rcases Finset.mem_insert.mp hx with hxa | hxs
        · rw [hxa]; exact ⟨a, Finset.mem_insert_self a B, hclose_refl a⟩
        · obtain ⟨y, hyB, hxy⟩ := hBcov x hxs
          exact ⟨y, Finset.mem_insert_of_mem hyB, hxy⟩

/-- Greedy graph coloring: if every vertex in `A` has strictly fewer than `k` neighbors in `A`,
then `A` can be colored with `Fin k` so that no two adjacent vertices share a color. -/
lemma exists_fin_coloring {α : Type*} [DecidableEq α] (A : Finset α) {k : ℕ} (hk : 0 < k)
    (adj : α → α → Prop) [DecidableRel adj]
    (hdeg : ∀ x ∈ A, (A.filter fun y => y ≠ x ∧ adj x y).card < k)
    (hsymm : ∀ x y, adj x y → adj y x) :
    ∃ col : α → Fin k, ∀ x ∈ A, ∀ y ∈ A, x ≠ y → adj x y → col x ≠ col y := by
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0, hk⟩, by simp⟩
  | @insert a s ha ih =>
    have hdeg_s : ∀ x ∈ s, (s.filter fun y => y ≠ x ∧ adj x y).card < k := by
      intro x hx
      refine lt_of_le_of_lt (Finset.card_le_card ?_) (hdeg x (Finset.mem_insert_of_mem hx))
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_insert] at hy ⊢
      exact ⟨Or.inr hy.1, hy.2⟩
    obtain ⟨col, hcol⟩ := ih hdeg_s
    let nbrs : Finset α := s.filter (fun y => adj a y)
    have hnbr_lt : nbrs.card < k := by
      refine lt_of_le_of_lt (Finset.card_le_card ?_) (hdeg a (Finset.mem_insert_self a s))
      intro y hy
      simp only [nbrs, Finset.mem_filter, Finset.mem_insert] at hy ⊢
      exact ⟨Or.inr hy.1, fun hya => ha (hya ▸ hy.1), hy.2⟩
    have hused_lt : (nbrs.image col).card < (Finset.univ : Finset (Fin k)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt Finset.card_image_le hnbr_lt
    have hex : ∃ c : Fin k, c ∉ nbrs.image col := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset (Fin k)) ⊆ nbrs.image col := fun c _ => hall c
      exact not_lt_of_ge (Finset.card_le_card hsub) hused_lt
    obtain ⟨c, hc⟩ := hex
    refine ⟨fun x => if x = a then c else col x, ?_⟩
    intro x hx y hy hne hadj
    rcases Finset.mem_insert.mp hx with hxa | hxs <;>
    rcases Finset.mem_insert.mp hy with hya | hys
    · exact (hne (hxa.trans hya.symm)).elim
    · rw [hxa] at hne hadj ⊢
      simp only [ite_true, if_neg (Ne.symm hne)]
      intro heq
      exact hc (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hys, hadj⟩, heq.symm⟩)
    · rw [hya] at hne hadj ⊢
      simp only [if_neg hne, ite_true]
      intro heq
      exact hc (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxs, hsymm x a hadj⟩, heq⟩)
    · have hxne : x ≠ a := fun h => ha (h ▸ hxs)
      have hyne : y ≠ a := fun h => ha (h ▸ hys)
      simp only [if_neg hxne, if_neg hyne]
      exact hcol x hxs y hys hne hadj

/-!  Piece 1B: Anisotropic rescaling inside a ρ-tube and local volume bound -/

noncomputable def diagLinear (d₀ d₁ d₂ : ℝ) : S →ₗ[ℝ] S where
  toFun z := WithLp.toLp 2 ![d₀ * z 0, d₁ * z 1, d₂ * z 2]
  map_add' x y := by
    ext i; fin_cases i <;> simp [mul_add]
  map_smul' c x := by
    ext i; fin_cases i <;> simp [mul_left_comm]

lemma det_diagLinear (d₀ d₁ d₂ : ℝ) : (diagLinear d₀ d₁ d₂).det = d₀ * d₁ * d₂ := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis, Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, b.repr_apply_apply]
  simp [b, diagLinear, PiLp.inner_apply, EuclideanSpace.single]

noncomputable def diagEquiv (d₀ d₁ d₂ : ℝ) (h0 : d₀ ≠ 0) (h1 : d₁ ≠ 0) (h2 : d₂ ≠ 0) :
    S ≃ₗ[ℝ] S :=
  LinearEquiv.ofLinearMap (diagLinear d₀ d₁ d₂) (diagLinear d₀⁻¹ d₁⁻¹ d₂⁻¹)
    (by
      ext x i
      fin_cases i <;> simp [diagLinear, mul_inv_cancel_left₀ h0, mul_inv_cancel_left₀ h1,
        mul_inv_cancel_left₀ h2])
    (by
      ext x i
      fin_cases i <;> simp [diagLinear, inv_mul_cancel_left₀ h0, inv_mul_cancel_left₀ h1,
        inv_mul_cancel_left₀ h2])

lemma norm_aniso_le {ρ : ℝ} (hρpos : 0 < ρ) (hρle : ρ ≤ 1) (w : S) :
    ‖diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ)) w‖ ≤ (1 / (4 * ρ)) * ‖w‖ := by
  have hc : 0 < 1 / (4 * ρ) := by positivity
  have h14 : (1 / 4 : ℝ) ≤ 1 / (4 * ρ) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hsq : ‖diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ)) w‖ ^ 2 ≤
      ((1 / (4 * ρ)) * ‖w‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, diagLinear, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have h0 : (1 / 4 * w 0) ^ 2 ≤ (1 / (4 * ρ)) ^ 2 * w 0 ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    nlinarith
  nlinarith [norm_nonneg (diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ)) w),
    mul_nonneg hc.le (norm_nonneg w)]

lemma pullback_prism_aniso (U : S ≃ₗᵢ[ℝ] S) (q2 : S) {ρ : ℝ} (hρpos : 0 < ρ)
    (U' : S ≃ₗᵢ[ℝ] S) (x₀' : S) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ (U'' : S ≃ₗᵢ[ℝ] S) (x₀'' : S) (a' b' c' : ℝ),
      0 < a' ∧ 0 < b' ∧ 0 < c' ∧ a' * b' * c' = 512 * ρ ^ 2 * (a * b * c) ∧
      (fun x : S => diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ)) (U.symm (x - q2))) ⁻¹'
        prism U' x₀' a b c ⊆ prism U'' x₀'' a' b' c' := by
  let Ainv : S →ₗ[ℝ] S := diagLinear 4 (4 * ρ) (4 * ρ)
  let L : S →ₗ[ℝ] S :=
    U.toLinearEquiv.toLinearMap ∘ₗ Ainv ∘ₗ U'.toLinearEquiv.toLinearMap ∘ₗ diagLinear a b c
  have hdetL : |L.det| = 64 * ρ ^ 2 * (a * b * c) := by
    dsimp [L, Ainv]
    rw [LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_comp, abs_mul, abs_mul, abs_mul,
      abs_det_isometry U, abs_det_isometry U', det_diagLinear, det_diagLinear]
    rw [abs_of_pos (by positivity : 0 < 4 * (4 * ρ) * (4 * ρ)),
      abs_of_pos (by positivity : 0 < a * b * c)]
    ring
  have hdet_ne : L.det ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hdetL
    have : 0 < 64 * ρ ^ 2 * (a * b * c) := by positivity
    linarith
  obtain ⟨U'', x₀'', a', b', c', ha', hb', hc', hvol', hsub'⟩ :=
    svd_prism_enclosure L hdet_ne (q2 + U (Ainv x₀'))
  refine ⟨U'', x₀'', a', b', c', ha', hb', hc', ?_, ?_⟩
  · rw [hvol', hdetL]; ring
  · intro x hx
    rcases hx with ⟨w, ⟨hw0, hw1, hw2⟩, heq⟩
    let z : S := WithLp.toLp 2 ![w 0 / a, w 1 / b, w 2 / c]
    have hz : z ∈ {z : S | z 0 ∈ Icc 0 1 ∧ z 1 ∈ Icc 0 1 ∧ z 2 ∈ Icc 0 1} := by
      refine ⟨?_, ?_, ?_⟩
      · simp only [z, Matrix.cons_val_zero, mem_Icc]
        exact ⟨div_nonneg hw0.1 ha.le, (div_le_one ha).mpr hw0.2⟩
      · simp only [z, Matrix.cons_val_one, mem_Icc]
        exact ⟨div_nonneg hw1.1 hb.le, (div_le_one hb).mpr hw1.2⟩
      · simp only [z, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mem_Icc]
        exact ⟨div_nonneg hw2.1 hc.le, (div_le_one hc).mpr hw2.2⟩
    have hdiag_z : diagLinear a b c z = w := by
      ext i
      fin_cases i <;> simp [diagLinear, z, mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ hb.ne',
        mul_div_cancel₀ _ hc.ne']
    have hx_eq : L z + (q2 + U (Ainv x₀')) = x := by
      have hA : ∀ v : S, Ainv (diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ)) v) = v := by
        intro v
        ext i
        fin_cases i
        · simp [Ainv, diagLinear]
        · change (4 * ρ) * (1 / (4 * ρ) * v 1) = v 1
          field_simp [hρpos.ne']
        · change (4 * ρ) * (1 / (4 * ρ) * v 2) = v 2
          field_simp [hρpos.ne']
      dsimp only at heq
      have h1 : Ainv (U' w + x₀') = U.symm (x - q2) := by
        rw [heq, hA]
      calc L z + (q2 + U (Ainv x₀'))
          = U (Ainv (U' (diagLinear a b c z))) + (q2 + U (Ainv x₀')) := rfl
        _ = U (Ainv (U' w)) + U (Ainv x₀') + q2 := by rw [hdiag_z]; abel
        _ = U (Ainv (U' w + x₀')) + q2 := by rw [← map_add, ← map_add]
        _ = U (U.symm (x - q2)) + q2 := by rw [h1]
        _ = x := by rw [LinearIsometryEquiv.apply_symm_apply]; abel
    rw [← hx_eq]
    exact hsub' ⟨z, hz, rfl⟩

lemma unit_diff_le {r : ℝ} (hr : 0 < r) {u v : S} (hu : r ≤ ‖u‖) (hv : r ≤ ‖v‖) :
    ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ (2 / r) * ‖u - v‖ := by
  have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le hr hu
  have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le hr hv
  have heq : ‖u‖⁻¹ • u - ‖v‖⁻¹ • v =
      ‖u‖⁻¹ • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • v := by module
  rw [heq]
  have h1 : ‖‖u‖⁻¹ • (u - v)‖ = ‖u‖⁻¹ * ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos)]
  have h2 : ‖(‖u‖⁻¹ - ‖v‖⁻¹) • v‖ = |‖v‖ - ‖u‖| / ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hsub : ‖u‖⁻¹ - ‖v‖⁻¹ = (‖v‖ - ‖u‖) / (‖u‖ * ‖v‖) := by
      field_simp [hu_pos.ne', hv_pos.ne']
    rw [hsub, abs_div, abs_of_pos (mul_pos hu_pos hv_pos)]
    field_simp [hu_pos.ne', hv_pos.ne']
  have h3 : |‖v‖ - ‖u‖| ≤ ‖u - v‖ := by
    rw [abs_sub_comm]
    exact abs_norm_sub_norm_le u v
  calc ‖‖u‖⁻¹ • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • v‖
      ≤ ‖‖u‖⁻¹ • (u - v)‖ + ‖(‖u‖⁻¹ - ‖v‖⁻¹) • v‖ := norm_add_le _ _
    _ = ‖u‖⁻¹ * ‖u - v‖ + |‖v‖ - ‖u‖| / ‖u‖ := by rw [h1, h2]
    _ ≤ ‖u‖⁻¹ * ‖u - v‖ + ‖u - v‖ / ‖u‖ := by
        gcongr
    _ = (2 / ‖u‖) * ‖u - v‖ := by ring
    _ ≤ (2 / r) * ‖u - v‖ := by
        gcongr

lemma volume_aniso_image (U : S ≃ₗᵢ[ℝ] S) (q2 : S) {ρ : ℝ} (hρpos : 0 < ρ) (E : Set S) :
    volume ((fun x : S => diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ)) (U.symm (x - q2))) '' E) =
      ENNReal.ofReal (1 / (64 * ρ ^ 2)) * volume E := by
  let A : S →ₗ[ℝ] S := diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ))
  have himg : (fun x : S => A (U.symm (x - q2))) '' E =
      (A ∘ₗ U.symm.toLinearEquiv.toLinearMap) '' ((fun x : S => x + (-q2)) '' E) := by
    ext y
    simp only [Set.mem_image, LinearMap.comp_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x + (-q2), ⟨x, hx, rfl⟩, by simp [sub_eq_add_neg]⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by simp [sub_eq_add_neg]⟩
  rw [himg, Measure.addHaar_image_linearMap]
  have hdet : |(A ∘ₗ U.symm.toLinearEquiv.toLinearMap).det| = 1 / (64 * ρ ^ 2) := by
    rw [LinearMap.det_comp, abs_mul, abs_det_isometry U.symm, mul_one, det_diagLinear]
    rw [abs_of_pos (by positivity)]
    ring
  rw [hdet]
  congr 1
  have hpre : (fun x : S => x + (-q2)) '' E = (fun x : S => x + q2) ⁻¹' E := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa [add_assoc] using hx
    · intro hy; exact ⟨y + q2, hy, by abel⟩
  rw [hpre, measure_preimage_add_right]

/-!  Packing in `D × S`, measurable plany normal, and local `habove` volume bound -/

lemma packing_bound_prod {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (u₁ u₂ : S)
    (A : Finset P)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → r ≤ dist (p.1 : S) (q.1 : S) ∨ r ≤ dist p.2 q.2)
    (hball : ∀ p ∈ A, dist (p.1 : S) u₁ ≤ R ∧ dist p.2 u₂ ≤ R) :
    (A.card : ℝ) ≤ (4 * R / r + 1) ^ 6 := by
  let box3 (c : S) (rad : ℝ) : Set S :=
    {z : S | z 0 ∈ Icc (c 0 - rad) (c 0 + rad) ∧
      z 1 ∈ Icc (c 1 - rad) (c 1 + rad) ∧ z 2 ∈ Icc (c 2 - rad) (c 2 + rad)}
  let obox3 (c : S) (rad : ℝ) : Set S :=
    {z : S | ∀ i : Fin 3, |z i - c i| < rad}
  let B (p : P) : Set (S × S) := obox3 (p.1 : S) (r / 4) ×ˢ obox3 p.2 (r / 4)
  let Big : Set (S × S) := box3 u₁ (R + r / 4) ×ˢ box3 u₂ (R + r / 4)
  have hB_meas : ∀ p : P, MeasurableSet (B p) := by
    intro p
    have ho : ∀ c : S, MeasurableSet (obox3 c (r / 4)) := fun c => by
      have : obox3 c (r / 4) = ⋂ i : Fin 3, (fun z : S => |z i - c i|) ⁻¹' Iio (r / 4) := by
        ext z; simp [obox3]
      rw [this]
      exact MeasurableSet.iInter fun i =>
        measurableSet_Iio.preimage (((EuclideanSpace.proj i).continuous.sub continuous_const).abs.measurable)
    exact (ho _).prod (ho _)
  have hB_disj : Set.PairwiseDisjoint (A : Set P) B := by
    intro p hp q hq hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨hx1, hy1⟩ ⟨hx2, hy2⟩
    have hcoord_dist : ∀ (a b x : S), (∀ i : Fin 3, |x i - a i| < r / 4) →
        (∀ i : Fin 3, |x i - b i| < r / 4) → dist a b < r := by
      intro a b x ha hb
      rw [dist_eq_norm]
      have hsq : ‖a - b‖ ^ 2 < r ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        have hi : ∀ i : Fin 3, (a - b) i ^ 2 < (r / 2) ^ 2 := by
          intro i
          have h1 : |a i - b i| < r / 2 := by
            calc |a i - b i| = |(a i - x i) + (x i - b i)| := by ring_nf
              _ ≤ |a i - x i| + |x i - b i| := abs_add_le _ _
              _ = |x i - a i| + |x i - b i| := by rw [abs_sub_comm]
              _ < r / 4 + r / 4 := add_lt_add (ha i) (hb i)
              _ = r / 2 := by ring
          have h2 : |(a - b) i| < r / 2 := by simpa [PiLp.sub_apply] using h1
          have h3 : |(a - b) i| ^ 2 < (r / 2) ^ 2 := by nlinarith [abs_nonneg ((a - b) i)]
          simpa [sq_abs] using h3
        nlinarith [hi 0, hi 1, hi 2]
      nlinarith [norm_nonneg (a - b)]
    rcases hsep p hp q hq hne with h1 | h2
    · exact not_lt_of_ge h1 (hcoord_dist (p.1 : S) (q.1 : S) x hx1 hx2)
    · exact not_lt_of_ge h2 (hcoord_dist p.2 q.2 y hy1 hy2)
  have hB_sub : (⋃ p ∈ A, B p) ⊆ Big := by
    rintro ⟨x, y⟩ hxy
    simp only [Set.mem_iUnion] at hxy
    rcases hxy with ⟨p, hpA, hx, hy⟩
    obtain ⟨hd1, hd2⟩ := hball p hpA
    have hstep : ∀ (v u c : S), dist c u ≤ R → (∀ i : Fin 3, |v i - c i| < r / 4) →
        v ∈ box3 u (R + r / 4) := by
      intro v u c hdc hv
      have hcoord : ∀ i : Fin 3, v i ∈ Icc (u i - (R + r / 4)) (u i + (R + r / 4)) := by
        intro i
        have hc_le : |c i - u i| ≤ R := by
          have := PiLp.norm_apply_le (c - u) i
          rw [← dist_eq_norm] at this
          exact this.trans hdc
        have hv_lt := hv i
        have htri : |v i - u i| ≤ R + r / 4 := by
          calc |v i - u i| = |(v i - c i) + (c i - u i)| := by ring_nf
            _ ≤ |v i - c i| + |c i - u i| := abs_add_le _ _
            _ ≤ r / 4 + R := add_le_add hv_lt.le hc_le
            _ = R + r / 4 := by ring
        have habs := abs_le.mp htri
        exact ⟨by linarith, by linarith⟩
      exact ⟨hcoord 0, hcoord 1, hcoord 2⟩
    exact ⟨hstep x u₁ (p.1 : S) hd1 hx, hstep y u₂ p.2 hd2 hy⟩
  have hB_vol : ∀ p : P, ENNReal.ofReal ((r / 2) ^ 6) ≤ volume (B p) := by
    intro p
    have hbox_sub : ∀ c : S,
        {z : S | z 0 ∈ Ioo (c 0 - r / 4) (c 0 + r / 4) ∧
          z 1 ∈ Ioo (c 1 - r / 4) (c 1 + r / 4) ∧
          z 2 ∈ Ioo (c 2 - r / 4) (c 2 + r / 4)} ⊆ obox3 c (r / 4) := by
      intro c z ⟨h0, h1, h2⟩ i
      fin_cases i
      · change |z 0 - c 0| < r / 4; exact abs_lt.mpr ⟨by linarith [h0.1], by linarith [h0.2]⟩
      · change |z 1 - c 1| < r / 4; exact abs_lt.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
      · change |z 2 - c 2| < r / 4; exact abs_lt.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩
    have ho_vol : ∀ c : S, ENNReal.ofReal ((r / 2) ^ 3) ≤ volume (obox3 c (r / 4)) := by
      intro c
      have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 3)
      let ioo : Set (Fin 3 → ℝ) := Set.univ.pi ![Ioo (c 0 - r / 4) (c 0 + r / 4),
        Ioo (c 1 - r / 4) (c 1 + r / 4), Ioo (c 2 - r / 4) (c 2 + r / 4)]
      have hpre : {z : S | z 0 ∈ Ioo (c 0 - r / 4) (c 0 + r / 4) ∧
            z 1 ∈ Ioo (c 1 - r / 4) (c 1 + r / 4) ∧
            z 2 ∈ Ioo (c 2 - r / 4) (c 2 + r / 4)} =
          (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' ioo := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, ioo, Set.mem_univ_pi]
        constructor
        · rintro ⟨h0, h1, h2⟩ i; fin_cases i <;> assumption
        · intro h; exact ⟨h 0, h 1, h 2⟩
      have hmeas_ioo : MeasurableSet ioo :=
        MeasurableSet.univ_pi (fun i => by fin_cases i <;> exact measurableSet_Ioo)
      calc ENNReal.ofReal ((r / 2) ^ 3)
          = volume ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' ioo) := by
              rw [hmp.measure_preimage hmeas_ioo.nullMeasurableSet, volume_pi_pi, Fin.prod_univ_three]
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.head_cons, Matrix.tail_cons, Real.volume_Ioo]
              have hr2 : 0 ≤ r / 2 := by positivity
              have hs0 : c 0 + r / 4 - (c 0 - r / 4) = r / 2 := by ring
              have hs1 : c 1 + r / 4 - (c 1 - r / 4) = r / 2 := by ring
              have hs2 : c 2 + r / 4 - (c 2 - r / 4) = r / 2 := by ring
              rw [hs0, hs1, hs2, ← ENNReal.ofReal_mul hr2, ← ENNReal.ofReal_mul (mul_nonneg hr2 hr2)]
              congr 1; ring
        _ ≤ volume (obox3 c (r / 4)) := by rw [← hpre]; exact measure_mono (hbox_sub c)
    dsimp [B]
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    calc ENNReal.ofReal ((r / 2) ^ 6)
        = ENNReal.ofReal ((r / 2) ^ 3) * ENNReal.ofReal ((r / 2) ^ 3) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ ≤ volume (obox3 (p.1 : S) (r / 4)) * volume (obox3 p.2 (r / 4)) :=
            mul_le_mul' (ho_vol _) (ho_vol _)
  have hBig_vol : volume Big = ENNReal.ofReal ((2 * R + r / 2) ^ 6) := by
    dsimp [Big]
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    have hb : ∀ c : S, volume (box3 c (R + r / 4)) = ENNReal.ofReal ((2 * R + r / 2) ^ 3) := by
      intro c
      have h := volume_box_Icc (a₀ := c 0 - (R + r / 4)) (b₀ := c 0 + (R + r / 4))
        (a₁ := c 1 - (R + r / 4)) (b₁ := c 1 + (R + r / 4))
        (a₂ := c 2 - (R + r / 4)) (b₂ := c 2 + (R + r / 4))
        (by linarith) (by linarith) (by linarith)
      rw [h]; congr 1; ring
    rw [hb u₁, hb u₂, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hchain : ENNReal.ofReal ((A.card : ℝ) * (r / 2) ^ 6) ≤ ENNReal.ofReal ((2 * R + r / 2) ^ 6) := by
    calc ENNReal.ofReal ((A.card : ℝ) * (r / 2) ^ 6)
        = ∑ _p ∈ A, ENNReal.ofReal ((r / 2) ^ 6) := by
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ENNReal.ofReal_natCast]
      _ ≤ ∑ p ∈ A, volume (B p) := Finset.sum_le_sum fun p _ => hB_vol p
      _ = volume (⋃ p ∈ A, B p) :=
            (measure_biUnion_finset hB_disj fun p _ => hB_meas p).symm
      _ ≤ volume Big := measure_mono hB_sub
      _ = ENNReal.ofReal ((2 * R + r / 2) ^ 6) := hBig_vol
  have hreal : (A.card : ℝ) * (r / 2) ^ 6 ≤ (2 * R + r / 2) ^ 6 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hchain
  have hpos : (0 : ℝ) < (r / 2) ^ 6 := by positivity
  rw [← le_div_iff₀ hpos] at hreal
  calc (A.card : ℝ) ≤ (2 * R + r / 2) ^ 6 / (r / 2) ^ 6 := hreal
    _ = ((2 * R + r / 2) / (r / 2)) ^ 6 := (div_pow _ _ 6).symm
    _ = (4 * R / r + 1) ^ 6 := by congr 1; field_simp [hr.ne']; ring

open Classical in
lemma exists_measurable_plany_normal (δ θ : ℝ) (T : Finset P) (V : Set S)
    (_hV : MeasurableSet V) (htb_meas : ∀ p : P, MeasurableSet (tb δ p)) :
    ∃ n : S → D, Measurable n ∧
      ∀ x ∈ V, (∃ n₀ : D, (T.filter fun p => x ∈ tb δ p).card ≤
          8 * (T.filter fun p => x ∈ tb δ p ∧ |⟪(p.1 : S), (n₀ : S)⟫| ≤ θ).card) →
        (T.filter fun p => x ∈ tb δ p).card ≤
          8 * (T.filter fun p => x ∈ tb δ p ∧ |⟪(p.1 : S), (n x : S)⟫| ≤ θ).card := by
  classical
  let good : Finset P → Prop := fun F =>
    ∃ n₀ : D, F.card ≤ 8 * (F.filter fun p => |⟪(p.1 : S), (n₀ : S)⟫| ≤ θ).card
  let d₀ : D := ⟨EuclideanSpace.single 0 1, by simp⟩
  let pickN : Finset P → D := fun F => if h : good F then Classical.choose h else d₀
  let F_of (x : S) : Finset P := T.filter (fun p => x ∈ tb δ p)
  let n : S → D := fun x => pickN (F_of x)
  refine ⟨n, ?_, ?_⟩
  · -- Measurable n: preimage of any measurable set U ⊆ D is a finite union of measurable fibers
    intro U _hU
    let fiber : Finset P → Set S := fun F =>
      (⋂ p ∈ F, tb δ p) ∩ (⋂ p ∈ T \ F, (tb δ p)ᶜ)
    have hpre : n ⁻¹' U = ⋃ F ∈ T.powerset.filter (fun F => pickN F ∈ U), fiber F := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · intro hxU
        refine ⟨F_of x, ⟨Finset.filter_subset _ _, hxU⟩, ?_, ?_⟩
        · simp only [Set.mem_iInter, F_of, Finset.mem_filter]
          intro p ⟨_, hp⟩; exact hp
        · simp only [Set.mem_iInter, Finset.mem_sdiff, F_of, Finset.mem_filter, Set.mem_compl_iff]
          intro p ⟨hpT, hnot⟩ hmem; exact hnot ⟨hpT, hmem⟩
      · rintro ⟨F, ⟨hFT, hFU⟩, hxF, hxNotF⟩
        have hEq : F_of x = F := by
          ext p
          simp only [F_of, Finset.mem_filter]
          constructor
          · rintro ⟨hpT, hmem⟩
            by_contra hpF
            have := Set.mem_iInter₂.mp hxNotF p (Finset.mem_sdiff.mpr ⟨hpT, hpF⟩)
            exact this hmem
          · intro hpF
            exact ⟨hFT hpF, Set.mem_iInter₂.mp hxF p hpF⟩
        dsimp [n]
        rw [hEq]
        exact hFU
    rw [hpre]
    refine Finset.measurableSet_biUnion _ fun F _ => ?_
    exact (Finset.measurableSet_biInter F fun p _ => htb_meas p).inter
      (Finset.measurableSet_biInter (T \ F) fun p _ => (htb_meas p).compl)
  · intro x _hxV ⟨n₀, hcard⟩
    have hgood : good (F_of x) := by
      refine ⟨n₀, ?_⟩
      simpa only [F_of, Finset.filter_filter] using hcard
    have hspec := Classical.choose_spec hgood
    have hn_eq : n x = Classical.choose hgood := by simp [n, pickN, hgood]
    rw [hn_eq]
    simpa only [F_of, Finset.filter_filter] using hspec

/-!  Local anisotropic rescaling volume bound (`local_volume_bound`) -/

def flipTube (p : P) : P :=
  (⟨-(p.1 : S), by simp⟩, p.2 + (p.1 : S))

open Classical in
noncomputable def orientTube (q p : P) : P :=
  if ‖(p.1 : S) - (q.1 : S)‖ ≤ ‖(p.1 : S) + (q.1 : S)‖ then p else flipTube p

lemma tb_orientTube (r : ℝ) (q p : P) : tb r (orientTube q p) = tb r p := by
  classical
  unfold orientTube
  split_ifs
  · rfl
  · exact tb_flip r p

lemma orientTube_coords {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 4 * r₂ < 1) {p q : P}
    (hsub : tb r₁ p ⊆ tb r₂ q) :
    ‖((orientTube q p).1 : S) - (q.1 : S)‖ ≤ 4 * r₂ ∧
      ‖(orientTube q p).2 - q.2‖ ≤ 7 * r₂ := by
  classical
  have hq : ‖(q.1 : S)‖ = 1 := by simp
  rcases tb_subset_tb_coords hr₁ p q hsub with ⟨hd, hb⟩ | ⟨hd, hb⟩
  · have hplus : 1 < ‖(p.1 : S) + (q.1 : S)‖ := by
      have heq : (2 : ℝ) • (q.1 : S) = ((p.1 : S) + (q.1 : S)) - ((p.1 : S) - (q.1 : S)) := by module
      have h1 : ‖(2 : ℝ) • (q.1 : S)‖ ≤ ‖(p.1 : S) + (q.1 : S)‖ + ‖(p.1 : S) - (q.1 : S)‖ := by
        rw [heq]; exact norm_sub_le _ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), hq, mul_one] at h1
      linarith
    have hle : ‖(p.1 : S) - (q.1 : S)‖ ≤ ‖(p.1 : S) + (q.1 : S)‖ := by linarith
    simp only [orientTube, if_pos hle]
    have hr₂_nn : 0 ≤ r₂ := by linarith [norm_nonneg ((p.1 : S) - (q.1 : S))]
    exact ⟨hd, by linarith⟩
  · have hminus : 1 < ‖(p.1 : S) - (q.1 : S)‖ := by
      have heq : (2 : ℝ) • (q.1 : S) = ((p.1 : S) + (q.1 : S)) - ((p.1 : S) - (q.1 : S)) := by module
      have h1 : ‖(2 : ℝ) • (q.1 : S)‖ ≤ ‖(p.1 : S) + (q.1 : S)‖ + ‖(p.1 : S) - (q.1 : S)‖ := by
        rw [heq]; exact norm_sub_le _ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), hq, mul_one] at h1
      linarith
    have hnot : ¬ ‖(p.1 : S) - (q.1 : S)‖ ≤ ‖(p.1 : S) + (q.1 : S)‖ := by linarith
    simp only [orientTube, if_neg hnot, flipTube]
    constructor
    · have heq : -(p.1 : S) - (q.1 : S) = -((p.1 : S) + (q.1 : S)) := by abel
      rw [heq, norm_neg]
      exact hd
    · have heq : p.2 + (p.1 : S) - q.2 = (p.2 - (q.2 + (q.1 : S))) + ((p.1 : S) + (q.1 : S)) := by abel
      rw [heq]
      exact (norm_add_le _ _).trans (by linarith)

lemma orientTube_coords_rev {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 4 * r₂ < 1) {op u : P}
    (hsub : tb r₁ op ⊆ tb r₂ u) :
    ‖((orientTube op u).1 : S) - (op.1 : S)‖ ≤ 4 * r₂ ∧
      ‖(orientTube op u).2 - op.2‖ ≤ 11 * r₂ := by
  classical
  have hc := orientTube_coords hr₁ hr₂ hsub
  have heq1 : ‖(u.1 : S) - (op.1 : S)‖ = ‖(op.1 : S) - (u.1 : S)‖ := norm_sub_rev _ _
  have heq2 : ‖(u.1 : S) + (op.1 : S)‖ = ‖(op.1 : S) + (u.1 : S)‖ := by rw [add_comm]
  dsimp [orientTube] at hc ⊢
  by_cases h1 : ‖(op.1 : S) - (u.1 : S)‖ ≤ ‖(op.1 : S) + (u.1 : S)‖
  · have h1' : ‖(u.1 : S) - (op.1 : S)‖ ≤ ‖(u.1 : S) + (op.1 : S)‖ := by rwa [heq1, heq2]
    rw [if_pos h1] at hc
    rw [if_pos h1']
    exact ⟨by rw [norm_sub_rev]; exact hc.1,
      by rw [norm_sub_rev]; linarith [hc.2, norm_nonneg (op.2 - u.2)]⟩
  · have h1' : ¬ ‖(u.1 : S) - (op.1 : S)‖ ≤ ‖(u.1 : S) + (op.1 : S)‖ := by rwa [heq1, heq2]
    rw [if_neg h1] at hc
    rw [if_neg h1']
    simp only [flipTube] at hc ⊢
    have hd : ‖-(u.1 : S) - (op.1 : S)‖ ≤ 4 * r₂ := by
      have heq : -(u.1 : S) - (op.1 : S) = -(op.1 : S) - (u.1 : S) := by abel
      rw [heq]; exact hc.1
    refine ⟨hd, ?_⟩
    have heq : u.2 + (u.1 : S) - op.2 = -(op.2 + (op.1 : S) - u.2) - (-(u.1 : S) - (op.1 : S)) := by abel
    rw [heq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]
    linarith [hc.2]

open Classical in
/-- Anisotropic rescaling of a single tube relative to `q` and an isometry `U` with `U e₀ = q.1`. -/
noncomputable def anisoMapTube (U : S ≃ₗᵢ[ℝ] S) (q : P) (ρ : ℝ) (p : P) : P :=
  let A : S →ₗ[ℝ] S := diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ))
  let op := orientTube q p
  let w := A (U.symm (op.1 : S))
  let d₀ : D := ⟨EuclideanSpace.single 0 1, by simp⟩
  if hw : w ≠ 0 then
    (⟨‖w‖⁻¹ • w, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hw)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]⟩,
      A (U.symm (op.2 - q.2)))
  else (d₀, A (U.symm (op.2 - q.2)))

lemma aniso_norm_lb {U : S ≃ₗᵢ[ℝ] S} {q : P} (hU : U (EuclideanSpace.single 0 1) = (q.1 : S))
    {ρ : ℝ} (hρle : ρ ≤ 1 / 4) {v : S} (hv : ‖v - (q.1 : S)‖ ≤ 5 * ρ / 4) :
    1 / 8 ≤ ‖diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ)) (U.symm v)‖ := by
  have hdiff : ‖U.symm v - EuclideanSpace.single 0 1‖ ≤ 5 * ρ / 4 := by
    have heq : U (U.symm v - EuclideanSpace.single 0 1) = v - (q.1 : S) := by
      rw [map_sub, LinearIsometryEquiv.apply_symm_apply, hU]
    rw [← U.norm_map, heq]
    exact hv
  have h0_diff : |(U.symm v) 0 - 1| ≤ 5 * ρ / 4 := by
    have h1 := PiLp.norm_apply_le (U.symm v - (EuclideanSpace.single 0 1 : S)) 0
    simpa [PiLp.sub_apply, EuclideanSpace.single] using h1.trans hdiff
  have hv0 : 1 / 2 ≤ (U.symm v) 0 := by
    have := (abs_le.mp h0_diff).1
    linarith
  have hA0 : |(diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ)) (U.symm v)) 0| ≤
      ‖diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ)) (U.symm v)‖ :=
    PiLp.norm_apply_le (diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ)) (U.symm v)) 0
  have hval : (diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ)) (U.symm v)) 0 =
      (1 / 4) * (U.symm v) 0 := by simp [diagLinear]
  rw [hval, abs_of_nonneg (by linarith)] at hA0
  linarith

lemma aniso_norm_ub {U : S ≃ₗᵢ[ℝ] S} {q : P} (hU : U (EuclideanSpace.single 0 1) = (q.1 : S))
    {ρ : ℝ} (hρpos : 0 < ρ) {v : S} (hv1 : ‖v‖ = 1) (hvd : ‖v - (q.1 : S)‖ ≤ ρ) :
    ‖diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ)) (U.symm v)‖ ≤ 1 := by
  have hdiff : ‖U.symm v - EuclideanSpace.single 0 1‖ ≤ ρ := by
    have heq : U (U.symm v - EuclideanSpace.single 0 1) = v - (q.1 : S) := by
      rw [map_sub, LinearIsometryEquiv.apply_symm_apply, hU]
    rw [← U.norm_map, heq]
    exact hvd
  have hc0 : |(U.symm v) 0| ≤ 1 := by
    calc |(U.symm v) 0| ≤ ‖U.symm v‖ := PiLp.norm_apply_le (U.symm v) 0
      _ = ‖v‖ := U.symm.norm_map v
      _ = 1 := hv1
  have hc1 : |(U.symm v) 1| ≤ ρ := by
    have := PiLp.norm_apply_le (U.symm v - (EuclideanSpace.single 0 1 : S)) 1
    simpa [PiLp.sub_apply, EuclideanSpace.single] using this.trans hdiff
  have hc2 : |(U.symm v) 2| ≤ ρ := by
    have := PiLp.norm_apply_le (U.symm v - (EuclideanSpace.single 0 1 : S)) 2
    simpa [PiLp.sub_apply, EuclideanSpace.single] using this.trans hdiff
  have hsq : ‖diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ)) (U.symm v)‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, diagLinear, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have s0 : (1 / 4 * (U.symm v) 0) ^ 2 ≤ 1 / 16 := by
      have h : |(U.symm v) 0| ^ 2 ≤ 1 ^ 2 := by gcongr
      rw [sq_abs] at h
      linarith [show (1 / 4 * (U.symm v) 0) ^ 2 = (1 / 16) * (U.symm v) 0 ^ 2 by ring]
    have s1 : (1 / (4 * ρ) * (U.symm v) 1) ^ 2 ≤ 1 / 16 := by
      have h1 : |(U.symm v) 1| ^ 2 ≤ ρ ^ 2 := by gcongr
      rw [sq_abs] at h1
      have hpos : 0 ≤ (1 / (4 * ρ)) ^ 2 := sq_nonneg _
      calc (1 / (4 * ρ) * (U.symm v) 1) ^ 2
          = (1 / (4 * ρ)) ^ 2 * (U.symm v) 1 ^ 2 := by ring
        _ ≤ (1 / (4 * ρ)) ^ 2 * ρ ^ 2 := mul_le_mul_of_nonneg_left h1 hpos
        _ = 1 / 16 := by field_simp [hρpos.ne']; ring
    have s2 : (1 / (4 * ρ) * (U.symm v) 2) ^ 2 ≤ 1 / 16 := by
      have h2 : |(U.symm v) 2| ^ 2 ≤ ρ ^ 2 := by gcongr
      rw [sq_abs] at h2
      have hpos : 0 ≤ (1 / (4 * ρ)) ^ 2 := sq_nonneg _
      calc (1 / (4 * ρ) * (U.symm v) 2) ^ 2
          = (1 / (4 * ρ)) ^ 2 * (U.symm v) 2 ^ 2 := by ring
        _ ≤ (1 / (4 * ρ)) ^ 2 * ρ ^ 2 := mul_le_mul_of_nonneg_left h2 hpos
        _ = 1 / 16 := by field_simp [hρpos.ne']; ring
    linarith
  nlinarith [norm_nonneg (diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ)) (U.symm v))]

lemma anisoMapTube_in {U : S ≃ₗᵢ[ℝ] S} {q : P} (hU : U (EuclideanSpace.single 0 1) = (q.1 : S))
    {δ ρ : ℝ} (hδpos : 0 < δ) (hρpos : 0 < ρ) (hρle : ρ ≤ 1 / 4) {p : P}
    (hsub : tb δ p ⊆ tb (ρ / 4) q) :
    (fun x : S => diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ)) (U.symm (x - q.2))) '' tb δ p ⊆
      tb (δ / (4 * ρ)) (anisoMapTube U q ρ p) := by
  classical
  let A : S →ₗ[ℝ] S := diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ))
  let op := orientTube q p
  let w := A (U.symm (op.1 : S))
  have hcoords := orientTube_coords hδpos.le (by linarith) hsub
  have hdir : ‖(op.1 : S) - (q.1 : S)‖ ≤ ρ := by linarith [hcoords.1]
  have hAw_lb : 1 / 8 ≤ ‖w‖ := aniso_norm_lb hU hρle (by linarith)
  have hAw_ub : ‖w‖ ≤ 1 := aniso_norm_ub hU hρpos (by simp) hdir
  have hAw_ne : w ≠ 0 := norm_pos_iff.mp (by linarith)
  rintro _ ⟨x, hx, rfl⟩
  rw [← tb_orientTube δ q p] at hx
  rcases hx with ⟨t, ht, hdist⟩
  refine ⟨t * ‖w‖, ⟨mul_nonneg ht.1 (norm_nonneg w), ?_⟩, ?_⟩
  · calc t * ‖w‖ ≤ 1 * 1 := mul_le_mul ht.2 hAw_ub (norm_nonneg w) zero_le_one
      _ = 1 := one_mul 1
  · have hmt : anisoMapTube U q ρ p = (⟨‖w‖⁻¹ • w, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hAw_ne)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hAw_ne)]⟩, A (U.symm (op.2 - q.2))) := by
      dsimp only [anisoMapTube]
      exact dif_pos hAw_ne
    rw [hmt, dist_eq_norm]
    have hsmul : (t * ‖w‖) • (‖w‖⁻¹ • w) = t • w := by
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hAw_ne), mul_one]
    rw [hsmul]
    have hlin : A (U.symm (x - q.2)) - (A (U.symm (op.2 - q.2)) + t • w) =
        A (U.symm (x - (op.2 + t • (op.1 : S)))) := by
      dsimp [w]
      rw [← map_smul, ← map_smul, ← map_add, ← map_add, ← map_sub, ← map_sub]
      congr 2; abel
    rw [hlin]
    calc ‖A (U.symm (x - (op.2 + t • (op.1 : S))))‖
        ≤ (1 / (4 * ρ)) * ‖U.symm (x - (op.2 + t • (op.1 : S)))‖ :=
            norm_aniso_le hρpos (by linarith) _
      _ = (1 / (4 * ρ)) * dist x (op.2 + t • (op.1 : S)) := by
            rw [U.symm.norm_map, dist_eq_norm]
      _ ≤ (1 / (4 * ρ)) * δ := mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = δ / (4 * ρ) := by ring

lemma anisoMapTube_base_le2 {U : S ≃ₗᵢ[ℝ] S} {q : P}
    {δ ρ : ℝ} (hδpos : 0 < δ) (hρpos : 0 < ρ) (hρle : ρ ≤ 1 / 4) {p : P}
    (hsub : tb δ p ⊆ tb (ρ / 4) q) :
    ‖(anisoMapTube U q ρ p).2‖ ≤ 2 := by
  classical
  have hcoords := orientTube_coords hδpos.le (by linarith) hsub
  have h2 : (anisoMapTube U q ρ p).2 =
      diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ)) (U.symm ((orientTube q p).2 - q.2)) := by
    dsimp [anisoMapTube]; split_ifs <;> rfl
  rw [h2]
  calc ‖diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ)) (U.symm ((orientTube q p).2 - q.2))‖
      ≤ (1 / (4 * ρ)) * ‖U.symm ((orientTube q p).2 - q.2)‖ :=
          norm_aniso_le hρpos (by linarith) _
    _ = (1 / (4 * ρ)) * ‖(orientTube q p).2 - q.2‖ := by rw [U.symm.norm_map]
    _ ≤ (1 / (4 * ρ)) * (7 * (ρ / 4)) := mul_le_mul_of_nonneg_left hcoords.2 (by positivity)
    _ = 7 / 16 := by field_simp [hρpos.ne']; ring
    _ ≤ 2 := by norm_num

lemma anisoMapTube_subscale {U : S ≃ₗᵢ[ℝ] S} {q : P}
    (hU : U (EuclideanSpace.single 0 1) = (q.1 : S))
    {δ ρ r_j : ℝ} (hδpos : 0 < δ) (hρpos : 0 < ρ) (hρle : ρ ≤ 1 / 4) (hrj_le : r_j ≤ ρ / 16)
    {p u : P} (hsub_q : tb δ p ⊆ tb (ρ / 4) q) (hsub_u : tb δ p ⊆ tb r_j u) :
    tb (δ / (4 * ρ)) (anisoMapTube U q ρ p) ⊆
      tb (δ / (4 * ρ) + 75 * r_j / (4 * ρ)) (anisoMapTube U q ρ u) := by
  classical
  let A : S →ₗ[ℝ] S := diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ))
  let op := orientTube q p
  have hop_coords := orientTube_coords hδpos.le (by linarith) hsub_q
  have hpu_op : tb δ op ⊆ tb r_j u := by rw [tb_orientTube]; exact hsub_u
  let ou := orientTube op u
  have hou_coords := orientTube_coords_rev hδpos.le (by linarith) hpu_op
  have hou_eq : orientTube q u = ou := by
    have hdu_q : ‖(ou.1 : S) - (q.1 : S)‖ ≤ 5 * ρ / 4 := by
      have heq : (ou.1 : S) - (q.1 : S) = ((ou.1 : S) - (op.1 : S)) + ((op.1 : S) - (q.1 : S)) := by abel
      rw [heq]
      exact (norm_add_le _ _).trans (by linarith [hou_coords.1, hop_coords.1])
    have hq1 : ‖(q.1 : S)‖ = 1 := by simp
    have hplus : 1 < ‖(ou.1 : S) + (q.1 : S)‖ := by
      have heq : (2 : ℝ) • (q.1 : S) = ((ou.1 : S) + (q.1 : S)) - ((ou.1 : S) - (q.1 : S)) := by module
      have h1 : ‖(2 : ℝ) • (q.1 : S)‖ ≤ ‖(ou.1 : S) + (q.1 : S)‖ + ‖(ou.1 : S) - (q.1 : S)‖ := by
        rw [heq]; exact norm_sub_le _ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), hq1, mul_one] at h1
      linarith
    dsimp [orientTube, ou]
    split_ifs with h1 h2 h3
    · rfl
    · exfalso
      have hneg : ‖(u.1 : S) + (q.1 : S)‖ = ‖((flipTube u).1 : S) - (q.1 : S)‖ := by
        simp only [flipTube]; rw [show -(u.1 : S) - (q.1 : S) = -((u.1 : S) + (q.1 : S)) by abel, norm_neg]
      have hpos' : ‖(u.1 : S) - (q.1 : S)‖ = ‖((flipTube u).1 : S) + (q.1 : S)‖ := by
        simp only [flipTube]; rw [show -(u.1 : S) + (q.1 : S) = -((u.1 : S) - (q.1 : S)) by abel, norm_neg]
      have hlt1 : ‖(u.1 : S) + (q.1 : S)‖ < 1 := by
        rw [hneg]; have : ou = flipTube u := by simp [ou, orientTube, if_neg h2]
        rw [← this]; linarith
      have hgt1 : 1 < ‖(u.1 : S) - (q.1 : S)‖ := by
        rw [hpos']; have : ou = flipTube u := by simp [ou, orientTube, if_neg h2]
        rw [← this]; exact hplus
      linarith
    · exfalso
      have : ou = u := by simp [ou, orientTube, if_pos h3]
      rw [this] at hdu_q hplus
      linarith
    · rfl
  have hvp_lb : 1 / 8 ≤ ‖A (U.symm (op.1 : S))‖ :=
    aniso_norm_lb hU hρle (by linarith [hop_coords.1])
  have hvu_lb : 1 / 8 ≤ ‖A (U.symm (ou.1 : S))‖ := by
    apply aniso_norm_lb hU hρle
    have heq : (ou.1 : S) - (q.1 : S) = ((ou.1 : S) - (op.1 : S)) + ((op.1 : S) - (q.1 : S)) := by abel
    rw [heq]
    exact (norm_add_le _ _).trans (by linarith [hou_coords.1, hop_coords.1])
  have hvp_ne : A (U.symm (op.1 : S)) ≠ 0 := norm_pos_iff.mp (by linarith)
  have hvu_ne : A (U.symm (ou.1 : S)) ≠ 0 := norm_pos_iff.mp (by linarith)
  have hdir_diff : ‖((anisoMapTube U q ρ p).1 : S) - ((anisoMapTube U q ρ u).1 : S)‖ ≤
      64 * r_j / (4 * ρ) := by
    have hmp : ((anisoMapTube U q ρ p).1 : S) = ‖A (U.symm (op.1 : S))‖⁻¹ • A (U.symm (op.1 : S)) := by
      dsimp only [anisoMapTube]; rw [dif_pos hvp_ne]
    have hmu : ((anisoMapTube U q ρ u).1 : S) = ‖A (U.symm (ou.1 : S))‖⁻¹ • A (U.symm (ou.1 : S)) := by
      have hvu_ne' : A (U.symm ((orientTube q u).1 : S)) ≠ 0 := by rwa [hou_eq]
      dsimp only [anisoMapTube]; rw [dif_pos hvu_ne']; simp only [hou_eq]; rfl
    rw [hmp, hmu]
    calc ‖‖A (U.symm (op.1 : S))‖⁻¹ • A (U.symm (op.1 : S)) -
          ‖A (U.symm (ou.1 : S))‖⁻¹ • A (U.symm (ou.1 : S))‖
        ≤ (2 / (1 / 8)) * ‖A (U.symm (op.1 : S)) - A (U.symm (ou.1 : S))‖ :=
            unit_diff_le (by norm_num) hvp_lb hvu_lb
      _ = 16 * ‖A (U.symm ((op.1 : S) - (ou.1 : S)))‖ := by
            rw [← map_sub, ← map_sub]; ring_nf
      _ ≤ 16 * ((1 / (4 * ρ)) * ‖U.symm ((op.1 : S) - (ou.1 : S))‖) :=
            mul_le_mul_of_nonneg_left (norm_aniso_le hρpos (by linarith) _) (by norm_num)
      _ = 16 * ((1 / (4 * ρ)) * ‖(ou.1 : S) - (op.1 : S)‖) := by
            rw [U.symm.norm_map, norm_sub_rev]
      _ ≤ 16 * ((1 / (4 * ρ)) * (4 * r_j)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hou_coords.1 (by positivity)) (by norm_num)
      _ = 64 * r_j / (4 * ρ) := by ring
  have hbase_diff : ‖(anisoMapTube U q ρ p).2 - (anisoMapTube U q ρ u).2‖ ≤ 11 * r_j / (4 * ρ) := by
    have hmp : (anisoMapTube U q ρ p).2 = A (U.symm (op.2 - q.2)) := by
      dsimp only [anisoMapTube]; split_ifs <;> rfl
    have hmu : (anisoMapTube U q ρ u).2 = A (U.symm (ou.2 - q.2)) := by
      have h1 : (anisoMapTube U q ρ u).2 = A (U.symm ((orientTube q u).2 - q.2)) := by
        dsimp only [anisoMapTube]; split_ifs <;> rfl
      rw [h1, hou_eq]
    rw [hmp, hmu]
    have heq : A (U.symm (op.2 - q.2)) - A (U.symm (ou.2 - q.2)) = A (U.symm (op.2 - ou.2)) := by
      rw [← map_sub, ← map_sub]; congr 2; abel
    rw [heq]
    calc ‖A (U.symm (op.2 - ou.2))‖
        ≤ (1 / (4 * ρ)) * ‖U.symm (op.2 - ou.2)‖ := norm_aniso_le hρpos (by linarith) _
      _ = (1 / (4 * ρ)) * ‖ou.2 - op.2‖ := by rw [U.symm.norm_map, norm_sub_rev]
      _ ≤ (1 / (4 * ρ)) * (11 * r_j) := mul_le_mul_of_nonneg_left hou_coords.2 (by positivity)
      _ = 11 * r_j / (4 * ρ) := by ring
  have hsub_t := tb_subset_of_close (r₁ := δ / (4 * ρ)) hdir_diff hbase_diff
  have hsum : δ / (4 * ρ) + 64 * r_j / (4 * ρ) + 11 * r_j / (4 * ρ) =
      δ / (4 * ρ) + 75 * r_j / (4 * ρ) := by ring
  rwa [hsum] at hsub_t

/-- Local volume lower bound inside `tb (ρ / 4) q` via anisotropic rescaling and `habove`. -/
lemma local_volume_bound
    {δ ρ η η₁ σ₁ ε' δ₁ C₁ M_low θ_sh : ℝ} {m₁ : ℕ}
    (hδpos : 0 < δ) (hρpos : 0 < ρ) (hρle : ρ ≤ 1 / 4)
    (_hδ'le : δ / (4 * ρ) ≤ δ₁) (hδ'le1 : δ / (4 * ρ) ≤ 1 / 2)
    (_hηpos : 0 < η) (_hη₁pos : 0 < η₁) (_hσ₁pos : 0 < σ₁) (_hC₁pos : 0 < C₁)
    (hM_low : 0 < M_low) (hθ_sh : 0 < θ_sh)
    (habove_inst : ∀ (T' : Finset P) (V' : Set S),
      MeasurableSet V' → T'.Nonempty → (∀ p ∈ T', ‖p.2‖ ≤ 2) →
      (∀ p ∈ T', ∀ q ∈ T', p ≠ q →
        δ / (4 * ρ) ≤ dist (p.1 : S) (q.1 : S) ∨ δ / (4 * ρ) ≤ dist p.2 q.2) →
      (T'.card : ℝ) ≤ (δ / (4 * ρ)) ^ (-η₁) / (δ / (4 * ρ)) ^ 2 →
      (∀ (U : S ≃ₗᵢ[ℝ] S) x₀ a b c, 0 < a → 0 < b → 0 < c → ∀ T'' ⊆ T',
        (∀ p ∈ T'', tb (δ / (4 * ρ)) p ⊆ prism U x₀ a b c) →
        (T''.card : ℝ) ≤ (δ / (4 * ρ)) ^ (-η₁) * (a * b * c) * T'.card) →
      (∀ p ∈ T', ENNReal.ofReal ((δ / (4 * ρ)) ^ η₁ * (δ / (4 * ρ)) ^ 2) ≤
        volume (tb (δ / (4 * ρ)) p ∩ V')) →
      (∀ j ∈ Finset.Ioo 0 m₁, ∃ Q : Finset P,
        (Q.card : ℝ) ≤ (δ / (4 * ρ)) ^ (-σ₁) / ((δ / (4 * ρ)) ^ ((j : ℝ) / m₁)) ^ 2 ∧
        ∀ p ∈ T', ∃ q ∈ Q, tb (δ / (4 * ρ)) p ⊆ tb ((δ / (4 * ρ)) ^ ((j : ℝ) / m₁)) q) →
      ENNReal.ofReal (C₁ * (δ / (4 * ρ)) ^ ε') ≤ volume V')
    (T : Finset P) (q : P) (T_q : Finset P) (S_q : Set S)
    (hSq_meas : MeasurableSet S_q) (hTq_sub : T_q ⊆ T)
    (hTq_in : ∀ p ∈ T_q, tb δ p ⊆ tb (ρ / 4) q)
    (hT_card : (T.card : ℝ) ≤ δ ^ (-η) / δ ^ 2)
    (hT_wolff : ∀ (U : S ≃ₗᵢ[ℝ] S) x₀ a b c, 0 < a → 0 < b → 0 < c → ∀ T' ⊆ T,
      (∀ p ∈ T', tb δ p ⊆ prism U x₀ a b c) →
      (T'.card : ℝ) ≤ δ ^ (-η) * (a * b * c) * T.card)
    (hTq_heavy : M_low ≤ (T_q.card : ℝ))
    (hSq_mass : ENNReal.ofReal (θ_sh * (T_q.card : ℝ) * δ ^ 2) ≤
      ∑ p ∈ T_q, volume (tb δ p ∩ S_q))
    (hsub_scales : ∀ j ∈ Finset.Ioo 0 m₁, ∃ (r_j : ℝ) (U_j : Finset P),
      0 < r_j ∧ r_j ≤ ρ / 16 ∧
      δ / (4 * ρ) + 75 * r_j / (4 * ρ) ≤ (δ / (4 * ρ)) ^ ((j : ℝ) / (m₁ : ℝ)) ∧
      (U_j.card : ℝ) ≤ (δ / (4 * ρ)) ^ (-σ₁) / ((δ / (4 * ρ)) ^ ((j : ℝ) / (m₁ : ℝ))) ^ 2 ∧
      ∀ p ∈ T_q, ∃ u ∈ U_j, tb δ p ⊆ tb r_j u)
    (hCWA_num : (4608 : ℝ) * δ ^ (-2 * η) * (16 / θ_sh) *
      (512 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) / M_low) ≤ (δ / (4 * ρ)) ^ (-η₁))
    (hCard_num : (T_q.card : ℝ) ≤ (δ / (4 * ρ)) ^ (-η₁) / (δ / (4 * ρ)) ^ 2)
    (hShade_num : (δ / (4 * ρ)) ^ η₁ * (δ / (4 * ρ)) ^ 2 ≤ (θ_sh / 2) * δ ^ 2 / (64 * ρ ^ 2)) :
    ENNReal.ofReal (C₁ * 64 * ρ ^ 2 * (δ / (4 * ρ)) ^ ε') ≤ volume S_q := by
  classical
  let δ' : ℝ := δ / (4 * ρ)
  have hδ'pos : 0 < δ' := by dsimp [δ']; positivity
  have hδle_half : δ ≤ 1 / 2 := by
    have : δ ≤ 2 * ρ := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * ρ)).mp hδ'le1
      linarith
    linarith
  let T_q1 : Finset P := T_q.filter (fun p => ENNReal.ofReal ((θ_sh / 2) * δ ^ 2) ≤ volume (tb δ p ∩ S_q))
  have hTq1_card : (θ_sh / 16) * (T_q.card : ℝ) ≤ (T_q1.card : ℝ) := by
    have hsum_le : ∑ p ∈ T_q, volume (tb δ p ∩ S_q) ≤
        ENNReal.ofReal ((T_q1.card : ℝ) * (8 * δ ^ 2) + (T_q.card : ℝ) * ((θ_sh / 2) * δ ^ 2)) := by
      have hsplit : ∑ p ∈ T_q, volume (tb δ p ∩ S_q) =
          (∑ p ∈ T_q1, volume (tb δ p ∩ S_q)) + (∑ p ∈ T_q \ T_q1, volume (tb δ p ∩ S_q)) := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff)]
        congr 1; ext p; simp only [Finset.mem_union, Finset.mem_sdiff, T_q1, Finset.mem_filter]; tauto
      rw [hsplit, ENNReal.ofReal_add (by positivity) (by positivity)]
      refine add_le_add ?_ ?_
      · calc ∑ p ∈ T_q1, volume (tb δ p ∩ S_q)
            ≤ ∑ _p ∈ T_q1, ENNReal.ofReal (8 * δ ^ 2) := Finset.sum_le_sum fun p _ =>
                (measure_mono Set.inter_subset_left).trans (volume_tb_le hδpos hδle_half p)
          _ = ENNReal.ofReal ((T_q1.card : ℝ) * (8 * δ ^ 2)) := by
                rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
                  ENNReal.ofReal_natCast]
      · calc ∑ p ∈ T_q \ T_q1, volume (tb δ p ∩ S_q)
            ≤ ∑ _p ∈ T_q \ T_q1, ENNReal.ofReal ((θ_sh / 2) * δ ^ 2) := by
                refine Finset.sum_le_sum fun p hp => ?_
                have hnot : ¬ ENNReal.ofReal ((θ_sh / 2) * δ ^ 2) ≤ volume (tb δ p ∩ S_q) := by
                  simp only [Finset.mem_sdiff, T_q1, Finset.mem_filter] at hp
                  exact fun h => hp.2 ⟨hp.1, h⟩
                exact le_of_not_ge hnot
          _ = ENNReal.ofReal (((T_q \ T_q1).card : ℝ) * ((θ_sh / 2) * δ ^ 2)) := by
                rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
                  ENNReal.ofReal_natCast]
          _ ≤ ENNReal.ofReal ((T_q.card : ℝ) * ((θ_sh / 2) * δ ^ 2)) := by
                apply ENNReal.ofReal_le_ofReal
                have hle : ((T_q \ T_q1).card : ℝ) ≤ (T_q.card : ℝ) := by
                  exact_mod_cast Finset.card_le_card Finset.sdiff_subset
                exact mul_le_mul_of_nonneg_right hle (by positivity)
    have hreal : θ_sh * (T_q.card : ℝ) * δ ^ 2 ≤
        (T_q1.card : ℝ) * (8 * δ ^ 2) + (T_q.card : ℝ) * ((θ_sh / 2) * δ ^ 2) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hSq_mass.trans hsum_le)
    have hd2 : 0 < δ ^ 2 := sq_pos_of_pos hδpos
    have hdiv : θ_sh * (T_q.card : ℝ) ≤ (T_q1.card : ℝ) * 8 + (T_q.card : ℝ) * (θ_sh / 2) := by
      have : (θ_sh * (T_q.card : ℝ)) * δ ^ 2 ≤
          ((T_q1.card : ℝ) * 8 + (T_q.card : ℝ) * (θ_sh / 2)) * δ ^ 2 := by linarith
      exact le_of_mul_le_mul_right this hd2
    linarith
  have hTq1_ne : T_q1.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    rw [hempty, Finset.card_empty, Nat.cast_zero] at hTq1_card
    have hpos : 0 < (θ_sh / 16) * (T_q.card : ℝ) := by
      have : 0 < (T_q.card : ℝ) := lt_of_lt_of_le hM_low hTq_heavy
      positivity
    linarith
  obtain ⟨U, hU⟩ := exists_isometry_e0 q.1
  let A : S →ₗ[ℝ] S := diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ))
  let Φ : S → S := fun x => A (U.symm (x - q.2))
  let V' : Set S := Φ '' S_q
  let mapTube : P → P := anisoMapTube U q ρ
  have hΦ_meas : MeasurableSet V' := by
    have hpre : V' = (fun y : S => U (diagLinear 4 (4 * ρ) (4 * ρ) y) + q.2) ⁻¹' S_q := by
      ext y
      simp only [V', Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hAinv : diagLinear 4 (4 * ρ) (4 * ρ) (A (U.symm (x - q.2))) = U.symm (x - q.2) := by
          ext i; fin_cases i
          · simp [A, diagLinear]
          · change (4 * ρ) * (1 / (4 * ρ) * (U.symm (x - q.2)) 1) = (U.symm (x - q.2)) 1
            field_simp [hρpos.ne']
          · change (4 * ρ) * (1 / (4 * ρ) * (U.symm (x - q.2)) 2) = (U.symm (x - q.2)) 2
            field_simp [hρpos.ne']
        rw [hAinv, LinearIsometryEquiv.apply_symm_apply, sub_add_cancel]
        exact hx
      · intro hy
        refine ⟨U (diagLinear 4 (4 * ρ) (4 * ρ) y) + q.2, hy, ?_⟩
        dsimp [Φ]
        rw [add_sub_cancel_right, LinearIsometryEquiv.symm_apply_apply]
        ext i; fin_cases i
        · simp [A, diagLinear]
        · change (1 / (4 * ρ)) * (4 * ρ * y 1) = y 1
          field_simp [hρpos.ne']
        · change (1 / (4 * ρ)) * (4 * ρ * y 2) = y 2
          field_simp [hρpos.ne']
    rw [hpre]
    have hcont : Continuous (fun y : S => U (diagLinear 4 (4 * ρ) (4 * ρ) y) + q.2) :=
      (U.continuous.comp (diagLinear 4 (4 * ρ) (4 * ρ)).continuous_of_finiteDimensional).add continuous_const
    exact hSq_meas.preimage hcont.measurable
  let close : P → P → Prop := fun a b => dist (a.1 : S) (b.1 : S) < δ' ∧ dist a.2 b.2 < δ'
  obtain ⟨T_q'', hTq''_sub, hTq''_sep, hTq''_cov⟩ :=
    exists_maximal_separated (T_q1.image mapTube) close
      (fun x y h => ⟨by rw [dist_comm]; exact h.1, by rw [dist_comm]; exact h.2⟩)
      (fun x => ⟨by simp [hδ'pos], by simp [hδ'pos]⟩)
  have hTq''_ne : T_q''.Nonempty := by
    obtain ⟨p, hp⟩ := hTq1_ne
    obtain ⟨p', hp', _⟩ := hTq''_cov (mapTube p) (Finset.mem_image_of_mem mapTube hp)
    exact ⟨p', hp'⟩
  have hcoll_bound : ∀ p' ∈ T_q'',
      ((T_q1.filter fun p => close (mapTube p) p').card : ℝ) ≤ 4608 * δ ^ (-2 * η) := by
    intro p' _hp'
    obtain ⟨U', x₀', hpr'⟩ := tb_subset_prism (show 0 < 3 * δ' by positivity) p'
    obtain ⟨U'', x₀'', a', b', c', ha', hb', hc', hvol', hpull⟩ :=
      pullback_prism_aniso U q.2 hρpos U' x₀'
        (a := 1 + 2 * (3 * δ')) (b := 2 * (3 * δ')) (c := 2 * (3 * δ'))
        (by positivity) (by positivity) (by positivity)
    let T_coll : Finset P := T_q1.filter (fun p => close (mapTube p) p')
    have hcoll_sub : T_coll ⊆ T := (Finset.filter_subset _ _).trans
      ((Finset.filter_subset _ _).trans hTq_sub)
    have hcoll_in : ∀ p ∈ T_coll, tb δ p ⊆ prism U'' x₀'' a' b' c' := by
      intro p hp
      have hp1 : p ∈ T_q1 := (Finset.mem_filter.mp hp).1
      have hcl : close (mapTube p) p' := (Finset.mem_filter.mp hp).2
      have hpq : p ∈ T_q := (Finset.mem_filter.mp hp1).1
      intro x hx
      apply hpull
      change Φ x ∈ prism U' x₀' (1 + 2 * (3 * δ')) (2 * (3 * δ')) (2 * (3 * δ'))
      apply hpr'
      have h1 : Φ x ∈ tb δ' (mapTube p) := anisoMapTube_in hU hδpos hρpos hρle (hTq_in p hpq) ⟨x, hx, rfl⟩
      have h2 : tb δ' (mapTube p) ⊆ tb (δ' + δ' + δ') p' :=
        tb_subset_of_close (by rw [← dist_eq_norm]; exact hcl.1.le)
          (by rw [← dist_eq_norm]; exact hcl.2.le)
      have h3 : δ' + δ' + δ' = 3 * δ' := by ring
      rw [h3] at h2
      exact h2 h1
    have hwolff := hT_wolff U'' x₀'' a' b' c' ha' hb' hc' T_coll hcoll_sub hcoll_in
    have hvol_le : a' * b' * c' ≤ 4608 * δ ^ 2 := by
      rw [hvol']
      have h1 : 1 + 2 * (3 * δ') ≤ 4 := by linarith
      have h2 : (1 + 2 * (3 * δ')) * (2 * (3 * δ')) * (2 * (3 * δ')) ≤ 144 * δ' ^ 2 := by
        calc (1 + 2 * (3 * δ')) * (2 * (3 * δ')) * (2 * (3 * δ'))
            = (1 + 2 * (3 * δ')) * (36 * δ' ^ 2) := by ring
          _ ≤ 4 * (36 * δ' ^ 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 144 * δ' ^ 2 := by ring
      have h3 : 512 * ρ ^ 2 * (144 * δ' ^ 2) = 4608 * δ ^ 2 := by
        dsimp [δ']; field_simp [hρpos.ne']; ring
      calc 512 * ρ ^ 2 * ((1 + 2 * (3 * δ')) * (2 * (3 * δ')) * (2 * (3 * δ')))
          ≤ 512 * ρ ^ 2 * (144 * δ' ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 4608 * δ ^ 2 := h3
    have hsplit : δ ^ (-2 * η) = δ ^ (-η) * δ ^ (-η) := by
      rw [← Real.rpow_add hδpos]; congr 1; ring
    calc (T_coll.card : ℝ)
        ≤ δ ^ (-η) * (a' * b' * c') * (T.card : ℝ) := hwolff
      _ ≤ δ ^ (-η) * (4608 * δ ^ 2) * (δ ^ (-η) / δ ^ 2) := by
            have h1 : δ ^ (-η) * (a' * b' * c') ≤ δ ^ (-η) * (4608 * δ ^ 2) :=
              mul_le_mul_of_nonneg_left hvol_le (Real.rpow_nonneg hδpos.le _)
            exact mul_le_mul h1 hT_card (Nat.cast_nonneg _) (by positivity)
      _ = 4608 * (δ ^ (-η) * δ ^ (-η)) := by field_simp [hδpos.ne']
      _ = 4608 * δ ^ (-2 * η) := by rw [← hsplit]
  have hTq1_le_Tq'' : (T_q1.card : ℝ) ≤ 4608 * δ ^ (-2 * η) * (T_q''.card : ℝ) := by
    have hcov : T_q1 ⊆ T_q''.biUnion (fun p' => T_q1.filter fun p => close (mapTube p) p') := by
      intro p hp
      obtain ⟨p', hp', hcl⟩ := hTq''_cov (mapTube p) (Finset.mem_image_of_mem mapTube hp)
      exact Finset.mem_biUnion.mpr ⟨p', hp', Finset.mem_filter.mpr ⟨hp, hcl⟩⟩
    have hcard_le : (T_q1.card : ℝ) ≤
        ∑ p' ∈ T_q'', ((T_q1.filter fun p => close (mapTube p) p').card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    calc (T_q1.card : ℝ)
        ≤ ∑ p' ∈ T_q'', ((T_q1.filter fun p => close (mapTube p) p').card : ℝ) := hcard_le
      _ ≤ ∑ _p' ∈ T_q'', (4608 * δ ^ (-2 * η)) := Finset.sum_le_sum fun p' hp' => hcoll_bound p' hp'
      _ = 4608 * δ ^ (-2 * η) * (T_q''.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hTq''_bd : ∀ p' ∈ T_q'', ‖p'.2‖ ≤ 2 := by
    intro p' hp'
    rcases Finset.mem_image.mp (hTq''_sub hp') with ⟨p, hp1, rfl⟩
    exact anisoMapTube_base_le2 hδpos hρpos hρle (hTq_in p (Finset.mem_filter.mp hp1).1)
  have hTq''_sep' : ∀ p₁ ∈ T_q'', ∀ p₂ ∈ T_q'', p₁ ≠ p₂ →
      δ' ≤ dist (p₁.1 : S) (p₂.1 : S) ∨ δ' ≤ dist p₁.2 p₂.2 := by
    intro p₁ hp₁ p₂ hp₂ hne
    have hnot := hTq''_sep p₁ hp₁ p₂ hp₂ hne
    dsimp [close] at hnot
    by_cases h1 : δ' ≤ dist (p₁.1 : S) (p₂.1 : S)
    · exact Or.inl h1
    · right; push Not at h1
      by_contra h2; push Not at h2
      exact hnot ⟨h1, h2⟩
  have hTq''_card : (T_q''.card : ℝ) ≤ δ' ^ (-η₁) / δ' ^ 2 := by
    have hle : (T_q''.card : ℝ) ≤ (T_q.card : ℝ) := by
      have h1 : T_q''.card ≤ (T_q1.image mapTube).card := Finset.card_le_card hTq''_sub
      have h2 : (T_q1.image mapTube).card ≤ T_q1.card := Finset.card_image_le
      have h3 : T_q1.card ≤ T_q.card := Finset.card_le_card (Finset.filter_subset _ _)
      exact_mod_cast h1.trans (h2.trans h3)
    exact hle.trans hCard_num
  have hTq''_wolff : ∀ (U' : S ≃ₗᵢ[ℝ] S) x₀' a b c, 0 < a → 0 < b → 0 < c → ∀ T'' ⊆ T_q'',
      (∀ p' ∈ T'', tb δ' p' ⊆ prism U' x₀' a b c) →
      (T''.card : ℝ) ≤ δ' ^ (-η₁) * (a * b * c) * (T_q''.card : ℝ) := by
    intro U' x₀' a b c ha hb hc T'' hT''_sub hT''_in
    obtain ⟨U'', x₀'', a', b', c', ha', hb', hc', hvol', hpull⟩ :=
      pullback_prism_aniso U q.2 hρpos U' x₀' ha hb hc
    have hex_pre : ∀ p' ∈ T'', ∃ p ∈ T_q1, mapTube p = p' := fun p' hp' =>
      Finset.mem_image.mp (hTq''_sub (hT''_sub hp'))
    let pre (p' : P) : P := if h : p' ∈ T'' then Classical.choose (hex_pre p' h) else q
    let T_pre : Finset P := T''.image pre
    have hpre_card : T_pre.card = T''.card := by
      refine Finset.card_image_of_injOn ?_
      intro p₁ hp₁ p₂ hp₂ heq
      have h1 : mapTube (pre p₁) = p₁ := by
        have hp₁' : p₁ ∈ T'' := Finset.mem_coe.mp hp₁
        dsimp only [pre]; rw [dif_pos hp₁']; exact (Classical.choose_spec (hex_pre p₁ hp₁')).2
      have h2 : mapTube (pre p₂) = p₂ := by
        have hp₂' : p₂ ∈ T'' := Finset.mem_coe.mp hp₂
        dsimp only [pre]; rw [dif_pos hp₂']; exact (Classical.choose_spec (hex_pre p₂ hp₂')).2
      rw [← h1, ← h2, heq]
    have hpre_sub : T_pre ⊆ T := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨p', hp', rfl⟩
      have hp1 : pre p' ∈ T_q1 := by
        simp only [pre, dif_pos hp']; exact (Classical.choose_spec (hex_pre p' hp')).1
      exact hTq_sub (Finset.mem_filter.mp hp1).1
    have hpre_in : ∀ p ∈ T_pre, tb δ p ⊆ prism U'' x₀'' a' b' c' := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨p', hp', rfl⟩
      have hspec : pre p' ∈ T_q1 ∧ mapTube (pre p') = p' := by
        simp only [pre, dif_pos hp']; exact Classical.choose_spec (hex_pre p' hp')
      intro x hx
      apply hpull
      apply hT''_in p' hp'
      rw [← hspec.2]
      exact anisoMapTube_in hU hδpos hρpos hρle (hTq_in (pre p') (Finset.mem_filter.mp hspec.1).1) ⟨x, hx, rfl⟩
    have hwolff := hT_wolff U'' x₀'' a' b' c' ha' hb' hc' T_pre hpre_sub hpre_in
    rw [hpre_card, hvol'] at hwolff
    have hTq''_lb : M_low * (θ_sh / 16) / (4608 * δ ^ (-2 * η)) ≤ (T_q''.card : ℝ) := by
      have h1 : M_low * (θ_sh / 16) ≤ (T_q1.card : ℝ) := by
        have := mul_le_mul_of_nonneg_left hTq_heavy (by positivity : 0 ≤ θ_sh / 16)
        linarith
      have hpos : 0 < 4608 * δ ^ (-2 * η) := by positivity
      rw [div_le_iff₀ hpos]
      linarith
    have hTq''_pos : 0 < (T_q''.card : ℝ) := Nat.cast_pos.mpr hTq''_ne.card_pos
    have hratio : 512 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) ≤ δ' ^ (-η₁) * (T_q''.card : ℝ) := by
      have hstep : 512 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) ≤
          (4608 * δ ^ (-2 * η) * (16 / θ_sh) *
            (512 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) / M_low)) * (T_q''.card : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hTq''_lb
          (by positivity : 0 ≤ 4608 * δ ^ (-2 * η) * (16 / θ_sh) *
            (512 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) / M_low))
        have hcancel : 4608 * δ ^ (-2 * η) * (16 / θ_sh) *
            (512 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) / M_low) *
            (M_low * (θ_sh / 16) / (4608 * δ ^ (-2 * η))) =
            512 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) := by
          have hpow_ne : δ ^ (-2 * η) ≠ 0 := (Real.rpow_pos_of_pos hδpos _).ne'
          field_simp [hθ_sh.ne', hM_low.ne', hpow_ne]
        linarith
      exact hstep.trans (mul_le_mul_of_nonneg_right hCWA_num hTq''_pos.le)
    calc (T''.card : ℝ)
        ≤ δ ^ (-η) * (512 * ρ ^ 2 * (a * b * c)) * (T.card : ℝ) := hwolff
      _ = (a * b * c) * (512 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ)) := by ring
      _ ≤ (a * b * c) * (δ' ^ (-η₁) * (T_q''.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = δ' ^ (-η₁) * (a * b * c) * (T_q''.card : ℝ) := by ring
  have hTq''_shade : ∀ p' ∈ T_q'',
      ENNReal.ofReal (δ' ^ η₁ * δ' ^ 2) ≤ volume (tb δ' p' ∩ V') := by
    intro p' hp'
    rcases Finset.mem_image.mp (hTq''_sub hp') with ⟨p, hp1, rfl⟩
    have hpq : p ∈ T_q := (Finset.mem_filter.mp hp1).1
    have hsh : ENNReal.ofReal ((θ_sh / 2) * δ ^ 2) ≤ volume (tb δ p ∩ S_q) :=
      (Finset.mem_filter.mp hp1).2
    have hsub_inter : Φ '' (tb δ p ∩ S_q) ⊆ tb δ' (mapTube p) ∩ V' := by
      rintro _ ⟨x, ⟨hxt, hxs⟩, rfl⟩
      exact ⟨anisoMapTube_in hU hδpos hρpos hρle (hTq_in p hpq) ⟨x, hxt, rfl⟩, ⟨x, hxs, rfl⟩⟩
    calc ENNReal.ofReal (δ' ^ η₁ * δ' ^ 2)
        ≤ ENNReal.ofReal ((θ_sh / 2) * δ ^ 2 / (64 * ρ ^ 2)) := ENNReal.ofReal_le_ofReal hShade_num
      _ = ENNReal.ofReal (1 / (64 * ρ ^ 2)) * ENNReal.ofReal ((θ_sh / 2) * δ ^ 2) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ ≤ ENNReal.ofReal (1 / (64 * ρ ^ 2)) * volume (tb δ p ∩ S_q) :=
            mul_le_mul' le_rfl hsh
      _ = volume (Φ '' (tb δ p ∩ S_q)) := (volume_aniso_image U q.2 hρpos _).symm
      _ ≤ volume (tb δ' (mapTube p) ∩ V') := measure_mono hsub_inter
  have hTq''_fs : ∀ j ∈ Finset.Ioo 0 m₁, ∃ Q : Finset P,
      (Q.card : ℝ) ≤ δ' ^ (-σ₁) / (δ' ^ ((j : ℝ) / m₁)) ^ 2 ∧
      ∀ p' ∈ T_q'', ∃ u' ∈ Q, tb δ' p' ⊆ tb (δ' ^ ((j : ℝ) / m₁)) u' := by
    intro j hj
    obtain ⟨r_j, U_j, _hrj_pos, hrj_le, hrad_le, hUj_card, hUj_cov⟩ := hsub_scales j hj
    refine ⟨U_j.image mapTube, ?_, ?_⟩
    · have hle : ((U_j.image mapTube).card : ℝ) ≤ (U_j.card : ℝ) := by
        exact_mod_cast Finset.card_image_le
      exact hle.trans hUj_card
    · intro p' hp'
      rcases Finset.mem_image.mp (hTq''_sub hp') with ⟨p, hp1, rfl⟩
      have hpq : p ∈ T_q := (Finset.mem_filter.mp hp1).1
      obtain ⟨u, hu, hpu⟩ := hUj_cov p hpq
      refine ⟨mapTube u, Finset.mem_image_of_mem mapTube hu, ?_⟩
      have hsub_t := anisoMapTube_subscale hU hδpos hρpos hρle hrj_le (hTq_in p hpq) hpu
      intro x hx
      rcases hsub_t hx with ⟨t, ht, hdist⟩
      exact ⟨t, ht, hdist.trans hrad_le⟩
  have hvolV' : ENNReal.ofReal (C₁ * δ' ^ ε') ≤ volume V' :=
    habove_inst T_q'' V' hΦ_meas hTq''_ne hTq''_bd hTq''_sep' hTq''_card hTq''_wolff
      hTq''_shade hTq''_fs
  rw [show volume V' = ENNReal.ofReal (1 / (64 * ρ ^ 2)) * volume S_q from
    volume_aniso_image U q.2 hρpos S_q] at hvolV'
  have hmul : ENNReal.ofReal (64 * ρ ^ 2) * ENNReal.ofReal (C₁ * δ' ^ ε') ≤
      ENNReal.ofReal (64 * ρ ^ 2) * (ENNReal.ofReal (1 / (64 * ρ ^ 2)) * volume S_q) :=
    mul_le_mul' le_rfl hvolV'
  have hlhs : ENNReal.ofReal (C₁ * 64 * ρ ^ 2 * (δ / (4 * ρ)) ^ ε') =
      ENNReal.ofReal (64 * ρ ^ 2) * ENNReal.ofReal (C₁ * δ' ^ ε') := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; dsimp [δ']; ring
  have hrhs : ENNReal.ofReal (64 * ρ ^ 2) * (ENNReal.ofReal (1 / (64 * ρ ^ 2)) * volume S_q) =
      volume S_q := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have hcancel : 64 * ρ ^ 2 * (1 / (64 * ρ ^ 2)) = 1 := by field_simp [hρpos.ne']
    rw [hcancel, ENNReal.ofReal_one, one_mul]
  rw [hlhs, ← hrhs]
  exact hmul

end OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1

theorem result : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
  open OMA.S_mo_379489 OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1 in
  intro δ ρ η η₁ σ₁ ε' C₁ M_low θ_sh m₁ hδpos hρpos hρle hδ'le1
    hηpos hη₁pos hσ₁pos hC₁pos hM_low hθ_sh habove T V q T_q S_q
    hnc hSq_meas hTq_sub hTq_in hTq_heavy hSq_mass hsub_scales
    hCWA_num hCard_exp hShade_num
  have hT_card : (T.card : ℝ) ≤ δ ^ (-η) / δ ^ 2 := hnc.2.2.2.2.1
  have hT_wolff : ∀ (U : S ≃ₗᵢ[ℝ] S) x₀ a b c, 0 < a → 0 < b → 0 < c → ∀ T' ⊆ T,
      (∀ p ∈ T', tb δ p ⊆ prism U x₀ a b c) →
      (T'.card : ℝ) ≤ δ ^ (-η) * (a * b * c) * T.card := hnc.2.2.2.2.2.1
  have hCard_num : (T_q.card : ℝ) ≤ (δ / (4 * ρ)) ^ (-η₁) / (δ / (4 * ρ)) ^ 2 := by
    obtain ⟨U, x₀, hsub_p⟩ := tb_subset_prism (show 0 < ρ / 4 by positivity) q
    have hvol_le : (1 + 2 * (ρ / 4)) * (2 * (ρ / 4)) * (2 * (ρ / 4)) ≤ ρ ^ 2 := by nlinarith
    have hw := hT_wolff U x₀ (1 + 2 * (ρ / 4)) (2 * (ρ / 4)) (2 * (ρ / 4))
      (by positivity) (by positivity) (by positivity) T_q hTq_sub
      (fun p hp => (hTq_in p hp).trans hsub_p)
    have hpow2 : δ ^ (-η) * δ ^ (-η) = δ ^ (-2 * η) := by
      rw [← Real.rpow_add hδpos]; congr 1; ring
    have h1 : (T_q.card : ℝ) ≤ δ ^ (-2 * η) * ρ ^ 2 / δ ^ 2 := by
      calc (T_q.card : ℝ)
          ≤ δ ^ (-η) * ((1 + 2 * (ρ / 4)) * (2 * (ρ / 4)) * (2 * (ρ / 4))) * (T.card : ℝ) := hw
        _ ≤ δ ^ (-η) * ρ ^ 2 * (δ ^ (-η) / δ ^ 2) := by
              have h1a : δ ^ (-η) * ((1 + 2 * (ρ / 4)) * (2 * (ρ / 4)) * (2 * (ρ / 4))) ≤
                  δ ^ (-η) * ρ ^ 2 := mul_le_mul_of_nonneg_left hvol_le (Real.rpow_nonneg hδpos.le _)
              have h1b : 0 ≤ δ ^ (-η) * ((1 + 2 * (ρ / 4)) * (2 * (ρ / 4)) * (2 * (ρ / 4))) := by positivity
              exact mul_le_mul h1a hT_card (Nat.cast_nonneg _) (by positivity)
        _ = (δ ^ (-η) * δ ^ (-η)) * ρ ^ 2 / δ ^ 2 := by ring
        _ = δ ^ (-2 * η) * ρ ^ 2 / δ ^ 2 := by rw [hpow2]
    have h2 : δ ^ (-2 * η) * ρ ^ 2 / δ ^ 2 ≤ δ ^ (-2 * η) / (δ / (4 * ρ)) ^ 2 := by
      have heq : δ ^ (-2 * η) / (δ / (4 * ρ)) ^ 2 = 16 * (δ ^ (-2 * η) * ρ ^ 2 / δ ^ 2) := by
        field_simp [hδpos.ne', hρpos.ne']; ring
      rw [heq]; have : 0 ≤ δ ^ (-2 * η) * ρ ^ 2 / δ ^ 2 := by positivity
      linarith
    exact h1.trans (h2.trans (div_le_div_of_nonneg_right hCard_exp (sq_nonneg _)))
  exact local_volume_bound
    hδpos hρpos hρle hδ'le1 hδ'le1 hηpos hη₁pos hσ₁pos hC₁pos hM_low hθ_sh
    (fun T' V' hV hne hbd hsep hcard hwolff hshade hfs =>
      habove T' V' ⟨hV, hne, hbd, hsep, hcard, hwolff, hshade⟩ hfs)
    T q T_q S_q hSq_meas hTq_sub hTq_in hT_card hT_wolff hTq_heavy hSq_mass
    hsub_scales hCWA_num hCard_num hShade_num


end Child0

namespace Child1

-- Credit: @bigdegenenergy

namespace OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2

open OMA.S_mo_379489 OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1 MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

abbrev S := Space 3
abbrev D := Direction 3
abbrev P := D × S

def tb (r : ℝ) (p : P) : Set S :=
  {x : S | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : S)) ≤ r}

def prism (U : S ≃ₗᵢ[ℝ] S) (x₀ : S) (a b c : ℝ) : Set S :=
  (fun z : S => U z + x₀) '' {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}

def NC (δ η : ℝ) (T : Finset P) (V : Set S) : Prop :=
  MeasurableSet V ∧ T.Nonempty ∧ (∀ p ∈ T, ‖p.2‖ ≤ 2) ∧
  (∀ p ∈ T, ∀ q ∈ T, p ≠ q → δ ≤ dist (p.1 : S) (q.1 : S) ∨ δ ≤ dist p.2 q.2) ∧
  (T.card : ℝ) ≤ δ ^ (-η) / δ ^ 2 ∧
  (∀ (U : S ≃ₗᵢ[ℝ] S) x₀ a b c, 0 < a → 0 < b → 0 < c → ∀ T' ⊆ T,
    (∀ p ∈ T', tb δ p ⊆ prism U x₀ a b c) →
    (T'.card : ℝ) ≤ δ ^ (-η) * (a * b * c) * T.card) ∧
  (∀ p ∈ T, ENNReal.ofReal (δ ^ η * δ ^ 2) ≤ volume (tb δ p ∩ V))

def FS (m : ℕ) (σ δ : ℝ) (T : Finset P) : Prop :=
  ∀ k ∈ Finset.Ioo 0 m, ∃ Q : Finset P,
    (Q.card : ℝ) ≤ δ ^ (-σ) / (δ ^ ((k : ℝ) / m)) ^ 2 ∧
    ∀ p ∈ T, ∃ q ∈ Q, tb δ p ⊆ tb (δ ^ ((k : ℝ) / m)) q

lemma measurableSet_tb (r : ℝ) (p : P) : MeasurableSet (tb r p) := by
  have heq : tb r p = (fun q : ℝ × S => p.2 + q.1 • (p.1 : S) + q.2) ''
      (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : S) r) := by
    ext x
    constructor
    · rintro ⟨t, ht, hdist⟩
      refine ⟨(t, x - (p.2 + t • (p.1 : S))), ⟨ht, ?_⟩, add_sub_cancel _ _⟩
      simpa [Metric.mem_closedBall, dist_eq_norm] using hdist
    · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
      refine ⟨t, ht, ?_⟩
      simpa [Metric.mem_closedBall, dist_eq_norm] using hu
  rw [heq]
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : S) r) :=
    isCompact_Icc.prod (isCompact_closedBall (0 : S) r)
  have hcont : Continuous (fun q : ℝ × S => p.2 + q.1 • (p.1 : S) + q.2) := by fun_prop
  exact (hcomp.image hcont).isClosed.measurableSet

lemma volume_box_Icc {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ} (h0 : a₀ ≤ b₀) (h1 : a₁ ≤ b₁) (_h2 : a₂ ≤ b₂) :
    volume {z : S | z 0 ∈ Icc a₀ b₀ ∧ z 1 ∈ Icc a₁ b₁ ∧ z 2 ∈ Icc a₂ b₂} =
      ENNReal.ofReal ((b₀ - a₀) * (b₁ - a₁) * (b₂ - a₂)) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 3)
  let box : Set (Fin 3 → ℝ) := Set.univ.pi ![Icc a₀ b₀, Icc a₁ b₁, Icc a₂ b₂]
  have hpre : {z : S | z 0 ∈ Icc a₀ b₀ ∧ z 1 ∈ Icc a₁ b₁ ∧ z 2 ∈ Icc a₂ b₂} =
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' box := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, box, Set.mem_univ_pi]
    constructor
    · rintro ⟨hz0, hz1, hz2⟩ i; fin_cases i <;> assumption
    · intro h; exact ⟨h 0, h 1, h 2⟩
  rw [hpre]
  have hmeas_box : MeasurableSet box :=
    MeasurableSet.univ_pi (fun i => by fin_cases i <;> exact measurableSet_Icc)
  rw [hmp.measure_preimage hmeas_box.nullMeasurableSet, volume_pi_pi, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Real.volume_Icc]
  rw [← ENNReal.ofReal_mul (sub_nonneg.mpr h0),
    ← ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h1))]

lemma volume_prism (U : S ≃ₗᵢ[ℝ] S) (x₀ : S) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    volume (prism U x₀ a b c) = ENNReal.ofReal (a * b * c) := by
  unfold prism
  have himg : (fun z : S => U z + x₀) '' {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c} =
      (fun y : S => y + x₀) '' (U '' {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}) := by
    rw [Set.image_image]
  rw [himg]
  have hadd : volume ((fun y : S => y + x₀) '' (U '' {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c})) =
      volume (U '' {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}) := by
    have hpre : (fun y : S => y + x₀) '' (U '' {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}) =
        (fun y : S => y + (-x₀)) ⁻¹' (U '' {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}) := by
      ext y; simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨w, hw, rfl⟩; simpa [add_assoc] using hw
      · intro hy; exact ⟨y + (-x₀), hy, by abel⟩
    rw [hpre, measure_preimage_add_right]
  rw [hadd]
  have hmeas : MeasurableSet {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c} := by
    have hpre : {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c} =
        ((fun z : S => z 0) ⁻¹' Icc 0 a) ∩ ((fun z : S => z 1) ⁻¹' Icc 0 b) ∩
        ((fun z : S => z 2) ⁻¹' Icc 0 c) := by ext z; simp [and_assoc]
    rw [hpre]
    exact ((measurableSet_Icc.preimage (EuclideanSpace.proj 0).continuous.measurable).inter
      (measurableSet_Icc.preimage (EuclideanSpace.proj 1).continuous.measurable)).inter
      (measurableSet_Icc.preimage (EuclideanSpace.proj 2).continuous.measurable)
  rw [U.image_eq_preimage_symm, U.symm.measurePreserving.measure_preimage hmeas.nullMeasurableSet]
  simpa using volume_box_Icc ha hb hc

lemma exists_isometry_e0 (u : D) :
    ∃ U : S ≃ₗᵢ[ℝ] S, U (EuclideanSpace.single 0 1) = (u : S) := by
  let e0 : S := EuclideanSpace.single 0 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hu : ‖(u : S)‖ = 1 := by simp
  by_cases h : (u : S) = e0
  · exact ⟨LinearIsometryEquiv.refl ℝ S, h.symm⟩
  · let w : S := (u : S) - e0
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr h
    have hw_sq : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_ne)
    let f : S →ₗ[ℝ] S :=
      LinearMap.id - ((2 / ‖w‖ ^ 2) • (innerSL ℝ w : S →ₗ[ℝ] ℝ)).smulRight w
    have hf_apply : ∀ x : S, f x = x - (2 * ⟪w, x⟫ / ‖w‖ ^ 2) • w := by
      intro x; simp [f, mul_div_assoc, div_mul_eq_mul_div]
    have hf_norm : ∀ x : S, ‖f x‖ = ‖x‖ := by
      intro x; rw [hf_apply]
      have hsq : ‖x - (2 * ⟪w, x⟫ / ‖w‖ ^ 2) • w‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_sub_sq_real, inner_smul_right, real_inner_comm x w, norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs]
        field_simp [hw_sq]; ring
      nlinarith [norm_nonneg (x - (2 * ⟪w, x⟫ / ‖w‖ ^ 2) • w), norm_nonneg x]
    have hf_invol : ∀ x : S, f (f x) = x := by
      intro x
      rw [hf_apply, hf_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hcoeff : 2 * (⟪w, x⟫ - 2 * ⟪w, x⟫ / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 =
          -(2 * ⟪w, x⟫ / ‖w‖ ^ 2) := by field_simp [hw_sq]; ring
      rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]
    let e : S ≃ₗ[ℝ] S := LinearEquiv.ofLinearMap f f (LinearMap.ext hf_invol) (LinearMap.ext hf_invol)
    let U : S ≃ₗᵢ[ℝ] S := { e with norm_map' := hf_norm }
    refine ⟨U, ?_⟩
    change f e0 = (u : S)
    rw [hf_apply]
    have hnorm_w : ‖w‖ ^ 2 = 2 - 2 * ⟪(u : S), e0⟫ := by
      dsimp [w]; rw [norm_sub_sq_real, hu, he0]; ring
    have hinner : ⟪w, e0⟫ = ⟪(u : S), e0⟫ - 1 := by
      dsimp [w]; rw [inner_sub_left, real_inner_self_eq_norm_sq, he0]; ring
    have hc : 2 * ⟪w, e0⟫ / ‖w‖ ^ 2 = -1 := by
      rw [hinner, hnorm_w, div_eq_iff (by rw [← hnorm_w]; exact hw_sq)]; ring
    rw [hc, neg_one_smul, sub_neg_eq_add]; dsimp [w]; abel

lemma tb_subset_prism {r : ℝ} (_hr : 0 < r) (p : P) :
    ∃ (U : S ≃ₗᵢ[ℝ] S) (x₀ : S), tb r p ⊆ prism U x₀ (1 + 2 * r) (2 * r) (2 * r) := by
  obtain ⟨U, hU⟩ := exists_isometry_e0 p.1
  let shift : S := WithLp.toLp 2 (fun _ => -r)
  refine ⟨U, p.2 + U shift, ?_⟩
  rintro x ⟨t, ht, hdist⟩
  let d : S := U.symm (x - p.2) - t • (EuclideanSpace.single 0 1 : S)
  have hnorm : ‖d‖ ≤ r := by
    have heq : U d = x - (p.2 + t • (p.1 : S)) := by
      dsimp [d]; rw [map_sub, LinearIsometryEquiv.apply_symm_apply, map_smul, hU]; abel
    rw [← U.norm_map, heq, ← dist_eq_norm]; exact hdist
  have hcoord : ∀ i : Fin 3, |d i| ≤ r := fun i => (PiLp.norm_apply_le d i).trans hnorm
  let z : S := U.symm (x - p.2) - shift
  refine ⟨z, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · have h0 := abs_le.mp (hcoord 0)
      have hd0 : d 0 = (U.symm (x - p.2)) 0 - t := by simp [d, EuclideanSpace.single]
      have hz0 : z 0 = (U.symm (x - p.2)) 0 + r := by simp [z, shift]
      rw [mem_Icc, hz0]; constructor <;> linarith [ht.1, ht.2, h0.1, h0.2, hd0]
    · have h1 := abs_le.mp (hcoord 1)
      have hd1 : d 1 = (U.symm (x - p.2)) 1 := by simp [d, EuclideanSpace.single]
      have hz1 : z 1 = (U.symm (x - p.2)) 1 + r := by simp [z, shift]
      rw [mem_Icc, hz1]; constructor <;> linarith [h1.1, h1.2, hd1]
    · have h2 := abs_le.mp (hcoord 2)
      have hd2 : d 2 = (U.symm (x - p.2)) 2 := by simp [d, EuclideanSpace.single]
      have hz2 : z 2 = (U.symm (x - p.2)) 2 + r := by simp [z, shift]
      rw [mem_Icc, hz2]; constructor <;> linarith [h2.1, h2.2, hd2]
  · dsimp [z]; rw [map_sub, LinearIsometryEquiv.apply_symm_apply]; abel

lemma volume_tb_le {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 2) (p : P) :
    volume (tb r p) ≤ ENNReal.ofReal (8 * r ^ 2) := by
  obtain ⟨U, x₀, hsub⟩ := tb_subset_prism hr p
  calc volume (tb r p)
      ≤ volume (prism U x₀ (1 + 2 * r) (2 * r) (2 * r)) := measure_mono hsub
    _ = ENNReal.ofReal ((1 + 2 * r) * (2 * r) * (2 * r)) :=
        volume_prism U x₀ (by linarith) (by linarith) (by linarith)
    _ ≤ ENNReal.ofReal (8 * r ^ 2) := by apply ENNReal.ofReal_le_ofReal; nlinarith

def flipTube (p : P) : P := (⟨-(p.1 : S), by simp⟩, p.2 + (p.1 : S))

lemma tb_flip (r : ℝ) (p : P) : tb r (flipTube p) = tb r p := by
  ext x; constructor
  · rintro ⟨t, ht, hdist⟩
    refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    have heq : p.2 + (1 - t) • (p.1 : S) = p.2 + (p.1 : S) + t • -(p.1 : S) := by module
    rw [heq]; exact hdist
  · rintro ⟨t, ht, hdist⟩
    refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    have heq : p.2 + (p.1 : S) + (1 - t) • -(p.1 : S) = p.2 + t • (p.1 : S) := by module
    dsimp [flipTube]; rw [heq]; exact hdist

lemma tb_subset_tb_coords {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (p q : P)
    (hsub : tb r₁ p ⊆ tb r₂ q) :
    (‖(p.1 : S) - (q.1 : S)‖ ≤ 4 * r₂ ∧ ‖p.2 - q.2‖ ≤ 3 * r₂) ∨
    (‖(p.1 : S) + (q.1 : S)‖ ≤ 4 * r₂ ∧ ‖p.2 - (q.2 + (q.1 : S))‖ ≤ 3 * r₂) := by
  have hp0 : p.2 ∈ tb r₁ p := ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp [hr₁]⟩
  have hp1 : p.2 + (p.1 : S) ∈ tb r₁ p := ⟨1, ⟨zero_le_one, le_refl 1⟩, by simp [hr₁]⟩
  obtain ⟨t₀, ht₀, hd₀⟩ := hsub hp0
  obtain ⟨t₁, ht₁, hd₁⟩ := hsub hp1
  rw [dist_eq_norm] at hd₀ hd₁
  have hp_norm : ‖(p.1 : S)‖ = 1 := by simp
  have hq_norm : ‖(q.1 : S)‖ = 1 := by simp
  have hdiff : ‖(p.1 : S) - (t₁ - t₀) • (q.1 : S)‖ ≤ 2 * r₂ := by
    have heq : (p.1 : S) - (t₁ - t₀) • (q.1 : S) =
        (p.2 + (p.1 : S) - (q.2 + t₁ • (q.1 : S))) - (p.2 - (q.2 + t₀ • (q.1 : S))) := by module
    rw [heq]; exact (norm_sub_le _ _).trans (by linarith)
  have habs_lb : 1 - 2 * r₂ ≤ |t₁ - t₀| := by
    have h1 : ‖(p.1 : S)‖ - ‖(t₁ - t₀) • (q.1 : S)‖ ≤ ‖(p.1 : S) - (t₁ - t₀) • (q.1 : S)‖ :=
      norm_sub_norm_le _ _
    rw [hp_norm, norm_smul, Real.norm_eq_abs, hq_norm, mul_one] at h1; linarith
  by_cases hle : t₀ ≤ t₁
  · left
    have hdt : 1 - 2 * r₂ ≤ t₁ - t₀ := by rwa [abs_of_nonneg (by linarith)] at habs_lb
    have ht₀_le : t₀ ≤ 2 * r₂ := by linarith [ht₁.2]
    constructor
    · have heq : (p.1 : S) - (q.1 : S) =
          ((p.1 : S) - (t₁ - t₀) • (q.1 : S)) + (t₁ - t₀ - 1) • (q.1 : S) := by module
      rw [heq]; refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, hq_norm, mul_one]
      have habs : |t₁ - t₀ - 1| ≤ 2 * r₂ := abs_le.mpr ⟨by linarith, by linarith [ht₀.1, ht₁.2]⟩
      linarith
    · have heq : p.2 - q.2 = (p.2 - (q.2 + t₀ • (q.1 : S))) + t₀ • (q.1 : S) := by abel
      rw [heq]; refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, hq_norm, mul_one, abs_of_nonneg ht₀.1]; linarith
  · right
    have hdt : 1 - 2 * r₂ ≤ t₀ - t₁ := by
      have : |t₁ - t₀| = t₀ - t₁ := by rw [abs_of_neg (by linarith)]; ring
      linarith
    have ht₀_ge : 1 - 2 * r₂ ≤ t₀ := by linarith [ht₁.1]
    constructor
    · have heq : (p.1 : S) + (q.1 : S) =
          ((p.1 : S) - (t₁ - t₀) • (q.1 : S)) + (t₁ - t₀ + 1) • (q.1 : S) := by module
      rw [heq]; refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, hq_norm, mul_one]
      have habs : |t₁ - t₀ + 1| ≤ 2 * r₂ := abs_le.mpr ⟨by linarith [ht₀.2, ht₁.1], by linarith⟩
      linarith
    · have heq : p.2 - (q.2 + (q.1 : S)) =
          (p.2 - (q.2 + t₀ • (q.1 : S))) + (t₀ - 1) • (q.1 : S) := by module
      rw [heq]; refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, hq_norm, mul_one]
      have habs : |t₀ - 1| ≤ 2 * r₂ := abs_le.mpr ⟨by linarith, by linarith [ht₀.2]⟩
      linarith

lemma tb_subset_of_close {r₁ α β : ℝ} {p q : P}
    (h1 : ‖(p.1 : S) - (q.1 : S)‖ ≤ α) (h2 : ‖p.2 - q.2‖ ≤ β) :
    tb r₁ p ⊆ tb (r₁ + α + β) q := by
  rintro x ⟨t, ht, hdist⟩
  refine ⟨t, ht, ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  have heq : x - (q.2 + t • (q.1 : S)) =
      (x - (p.2 + t • (p.1 : S))) + (p.2 - q.2) + t • ((p.1 : S) - (q.1 : S)) := by module
  rw [heq]
  have h1' : ‖t • ((p.1 : S) - (q.1 : S))‖ ≤ α := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc t * ‖(p.1 : S) - (q.1 : S)‖ ≤ 1 * α := mul_le_mul ht.2 h1 (norm_nonneg _) zero_le_one
      _ = α := one_mul α
  calc ‖(x - (p.2 + t • (p.1 : S))) + (p.2 - q.2) + t • ((p.1 : S) - (q.1 : S))‖
      ≤ ‖(x - (p.2 + t • (p.1 : S))) + (p.2 - q.2)‖ + ‖t • ((p.1 : S) - (q.1 : S))‖ := norm_add_le _ _
    _ ≤ ‖x - (p.2 + t • (p.1 : S))‖ + ‖p.2 - q.2‖ + ‖t • ((p.1 : S) - (q.1 : S))‖ := by
        linarith [norm_add_le (x - (p.2 + t • (p.1 : S))) (p.2 - q.2)]
    _ ≤ r₁ + α + β := by linarith

open Classical in
noncomputable def orientTube (q p : P) : P :=
  if ‖(p.1 : S) - (q.1 : S)‖ ≤ ‖(p.1 : S) + (q.1 : S)‖ then p else flipTube p

lemma tb_orientTube (r : ℝ) (q p : P) : tb r (orientTube q p) = tb r p := by
  classical
  unfold orientTube; split_ifs
  · rfl
  · exact tb_flip r p

lemma orientTube_coords {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 4 * r₂ < 1) {p q : P}
    (hsub : tb r₁ p ⊆ tb r₂ q) :
    ‖((orientTube q p).1 : S) - (q.1 : S)‖ ≤ 4 * r₂ ∧
      ‖(orientTube q p).2 - q.2‖ ≤ 7 * r₂ := by
  classical
  have hq : ‖(q.1 : S)‖ = 1 := by simp
  rcases tb_subset_tb_coords hr₁ p q hsub with ⟨hd, hb⟩ | ⟨hd, hb⟩
  · have hplus : 1 < ‖(p.1 : S) + (q.1 : S)‖ := by
      have heq : (2 : ℝ) • (q.1 : S) = ((p.1 : S) + (q.1 : S)) - ((p.1 : S) - (q.1 : S)) := by module
      have h1 : ‖(2 : ℝ) • (q.1 : S)‖ ≤ ‖(p.1 : S) + (q.1 : S)‖ + ‖(p.1 : S) - (q.1 : S)‖ := by
        rw [heq]; exact norm_sub_le _ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), hq, mul_one] at h1; linarith
    have hle : ‖(p.1 : S) - (q.1 : S)‖ ≤ ‖(p.1 : S) + (q.1 : S)‖ := by linarith
    simp only [orientTube, if_pos hle]
    have hr₂_nn : 0 ≤ r₂ := by linarith [norm_nonneg ((p.1 : S) - (q.1 : S))]
    exact ⟨hd, by linarith⟩
  · have hminus : 1 < ‖(p.1 : S) - (q.1 : S)‖ := by
      have heq : (2 : ℝ) • (q.1 : S) = ((p.1 : S) + (q.1 : S)) - ((p.1 : S) - (q.1 : S)) := by module
      have h1 : ‖(2 : ℝ) • (q.1 : S)‖ ≤ ‖(p.1 : S) + (q.1 : S)‖ + ‖(p.1 : S) - (q.1 : S)‖ := by
        rw [heq]; exact norm_sub_le _ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), hq, mul_one] at h1; linarith
    have hnot : ¬ ‖(p.1 : S) - (q.1 : S)‖ ≤ ‖(p.1 : S) + (q.1 : S)‖ := by linarith
    simp only [orientTube, if_neg hnot, flipTube]
    constructor
    · have heq : -(p.1 : S) - (q.1 : S) = -((p.1 : S) + (q.1 : S)) := by abel
      rw [heq, norm_neg]; exact hd
    · have heq : p.2 + (p.1 : S) - q.2 = (p.2 - (q.2 + (q.1 : S))) + ((p.1 : S) + (q.1 : S)) := by abel
      rw [heq]; exact (norm_add_le _ _).trans (by linarith)

lemma orientTube_coords_rev {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 4 * r₂ < 1) {op u : P}
    (hsub : tb r₁ op ⊆ tb r₂ u) :
    ‖((orientTube op u).1 : S) - (op.1 : S)‖ ≤ 4 * r₂ ∧
      ‖(orientTube op u).2 - op.2‖ ≤ 11 * r₂ := by
  classical
  have hc := orientTube_coords hr₁ hr₂ hsub
  have heq1 : ‖(u.1 : S) - (op.1 : S)‖ = ‖(op.1 : S) - (u.1 : S)‖ := norm_sub_rev _ _
  have heq2 : ‖(u.1 : S) + (op.1 : S)‖ = ‖(op.1 : S) + (u.1 : S)‖ := by rw [add_comm]
  dsimp [orientTube] at hc ⊢
  by_cases h1 : ‖(op.1 : S) - (u.1 : S)‖ ≤ ‖(op.1 : S) + (u.1 : S)‖
  · have h1' : ‖(u.1 : S) - (op.1 : S)‖ ≤ ‖(u.1 : S) + (op.1 : S)‖ := by rwa [heq1, heq2]
    rw [if_pos h1] at hc; rw [if_pos h1']
    exact ⟨by rw [norm_sub_rev]; exact hc.1,
      by rw [norm_sub_rev]; linarith [hc.2, norm_nonneg (op.2 - u.2)]⟩
  · have h1' : ¬ ‖(u.1 : S) - (op.1 : S)‖ ≤ ‖(u.1 : S) + (op.1 : S)‖ := by rwa [heq1, heq2]
    rw [if_neg h1] at hc; rw [if_neg h1']
    simp only [flipTube] at hc ⊢
    have hd : ‖-(u.1 : S) - (op.1 : S)‖ ≤ 4 * r₂ := by
      have heq : -(u.1 : S) - (op.1 : S) = -(op.1 : S) - (u.1 : S) := by abel
      rw [heq]; exact hc.1
    refine ⟨hd, ?_⟩
    have heq : u.2 + (u.1 : S) - op.2 = -(op.2 + (op.1 : S) - u.2) - (-(u.1 : S) - (op.1 : S)) := by abel
    rw [heq]; refine (norm_sub_le _ _).trans ?_; rw [norm_neg]; linarith [hc.2]

lemma tube_trans_close {δ r : ℝ} (hδ : 0 ≤ δ) (hδr : δ ≤ 2 * r) (hr : 4 * r < 1)
    {p p₀ u : P} (hp : tb δ p ⊆ tb r u) (hp₀ : tb δ p₀ ⊆ tb r u) :
    tb δ p ⊆ tb (24 * r) p₀ := by
  have hc1 := orientTube_coords hδ hr hp
  have hc2 := orientTube_coords hδ hr hp₀
  have hd : ‖((orientTube u p).1 : S) - ((orientTube u p₀).1 : S)‖ ≤ 8 * r := by
    have heq : ((orientTube u p).1 : S) - ((orientTube u p₀).1 : S) =
        (((orientTube u p).1 : S) - (u.1 : S)) - (((orientTube u p₀).1 : S) - (u.1 : S)) := by abel
    rw [heq]; exact (norm_sub_le _ _).trans (by linarith [hc1.1, hc2.1])
  have hb : ‖(orientTube u p).2 - (orientTube u p₀).2‖ ≤ 14 * r := by
    have heq : (orientTube u p).2 - (orientTube u p₀).2 =
        ((orientTube u p).2 - u.2) - ((orientTube u p₀).2 - u.2) := by abel
    rw [heq]; exact (norm_sub_le _ _).trans (by linarith [hc1.2, hc2.2])
  have hsub := tb_subset_of_close (r₁ := δ) hd hb
  rw [tb_orientTube, tb_orientTube] at hsub
  intro x hx
  rcases hsub hx with ⟨t, ht, hdist⟩
  exact ⟨t, ht, hdist.trans (by linarith)⟩

lemma tube_overlap_close {δ ρ r : ℝ} (hδ : 0 ≤ δ) (hρ : 0 < ρ) (hr : r ≤ ρ / 16)
    {p q u : P} (hq : tb δ p ⊆ tb (ρ / 4) q) (hu : tb δ p ⊆ tb r u) :
    (dist (q.1 : S) (u.1 : S) ≤ 3 * ρ ∧ dist q.2 u.2 ≤ 3 * ρ) ∨
    (dist (q.1 : S) (-(u.1 : S)) ≤ 3 * ρ ∧ dist q.2 (u.2 + (u.1 : S)) ≤ 3 * ρ) := by
  rcases tb_subset_tb_coords hδ p q hq with ⟨hdq, hbq⟩ | ⟨hdq, hbq⟩ <;>
  rcases tb_subset_tb_coords hδ p u hu with ⟨hdu, hbu⟩ | ⟨hdu, hbu⟩
  · left
    rw [dist_eq_norm, dist_eq_norm]
    constructor
    · have heq : (q.1 : S) - (u.1 : S) = ((p.1 : S) - (u.1 : S)) - ((p.1 : S) - (q.1 : S)) := by abel
      rw [heq]; exact (norm_sub_le _ _).trans (by linarith)
    · have heq : q.2 - u.2 = (p.2 - u.2) - (p.2 - q.2) := by abel
      rw [heq]; exact (norm_sub_le _ _).trans (by linarith)
  · right
    rw [dist_eq_norm, dist_eq_norm]
    constructor
    · have heq : (q.1 : S) - -(u.1 : S) = ((p.1 : S) + (u.1 : S)) - ((p.1 : S) - (q.1 : S)) := by abel
      rw [heq]; exact (norm_sub_le _ _).trans (by linarith)
    · have heq : q.2 - (u.2 + (u.1 : S)) = (p.2 - (u.2 + (u.1 : S))) - (p.2 - q.2) := by abel
      rw [heq]; exact (norm_sub_le _ _).trans (by linarith)
  · right
    rw [dist_eq_norm, dist_eq_norm]
    have hdir : ‖(q.1 : S) - -(u.1 : S)‖ ≤ ρ + 4 * r := by
      have heq : (q.1 : S) - -(u.1 : S) = ((p.1 : S) + (q.1 : S)) - ((p.1 : S) - (u.1 : S)) := by abel
      rw [heq]; exact (norm_sub_le _ _).trans (by linarith)
    refine ⟨by linarith, ?_⟩
    have heq : q.2 - (u.2 + (u.1 : S)) =
        (p.2 - u.2) - (p.2 - (q.2 + (q.1 : S))) - ((q.1 : S) - -(u.1 : S)) := by abel
    rw [heq]
    calc ‖(p.2 - u.2) - (p.2 - (q.2 + (q.1 : S))) - ((q.1 : S) - -(u.1 : S))‖
        ≤ ‖(p.2 - u.2) - (p.2 - (q.2 + (q.1 : S)))‖ + ‖(q.1 : S) - -(u.1 : S)‖ := norm_sub_le _ _
      _ ≤ ‖p.2 - u.2‖ + ‖p.2 - (q.2 + (q.1 : S))‖ + ‖(q.1 : S) - -(u.1 : S)‖ := by
          linarith [norm_sub_le (p.2 - u.2) (p.2 - (q.2 + (q.1 : S)))]
      _ ≤ 3 * ρ := by linarith
  · left
    rw [dist_eq_norm, dist_eq_norm]
    have hdir : ‖(q.1 : S) - (u.1 : S)‖ ≤ ρ + 4 * r := by
      have heq : (q.1 : S) - (u.1 : S) = ((p.1 : S) + (q.1 : S)) - ((p.1 : S) + (u.1 : S)) := by abel
      rw [heq]; exact (norm_sub_le _ _).trans (by linarith)
    refine ⟨by linarith, ?_⟩
    have heq : q.2 - u.2 =
        (p.2 - (u.2 + (u.1 : S))) - (p.2 - (q.2 + (q.1 : S))) - ((q.1 : S) - (u.1 : S)) := by abel
    rw [heq]
    calc ‖(p.2 - (u.2 + (u.1 : S))) - (p.2 - (q.2 + (q.1 : S))) - ((q.1 : S) - (u.1 : S))‖
        ≤ ‖(p.2 - (u.2 + (u.1 : S))) - (p.2 - (q.2 + (q.1 : S)))‖ + ‖(q.1 : S) - (u.1 : S)‖ := norm_sub_le _ _
      _ ≤ ‖p.2 - (u.2 + (u.1 : S))‖ + ‖p.2 - (q.2 + (q.1 : S))‖ + ‖(q.1 : S) - (u.1 : S)‖ := by
          linarith [norm_sub_le (p.2 - (u.2 + (u.1 : S))) (p.2 - (q.2 + (q.1 : S)))]
      _ ≤ 3 * ρ := by linarith

lemma tube_sup_contain {δ ρ r : ℝ} (hδ : 0 ≤ δ) (hρpos : 0 < ρ) (hρ : ρ ≤ 1 / 4) (hr : 4 * r < 1)
    {p q u : P} (hq : tb δ p ⊆ tb (ρ / 4) q) (hu : tb δ p ⊆ tb r u) :
    tb ρ q ⊆ tb (5 * ρ + 15 * r) u := by
  have hcq := orientTube_coords_rev hδ (by linarith) hq
  have hcu := orientTube_coords_rev hδ hr hu
  have hd : ‖((orientTube p q).1 : S) - ((orientTube p u).1 : S)‖ ≤ ρ + 4 * r := by
    have heq : ((orientTube p q).1 : S) - ((orientTube p u).1 : S) =
        (((orientTube p q).1 : S) - (p.1 : S)) - (((orientTube p u).1 : S) - (p.1 : S)) := by abel
    rw [heq]; exact (norm_sub_le _ _).trans (by linarith [hcq.1, hcu.1])
  have hb : ‖(orientTube p q).2 - (orientTube p u).2‖ ≤ 11 * (ρ / 4) + 11 * r := by
    have heq : (orientTube p q).2 - (orientTube p u).2 =
        ((orientTube p q).2 - p.2) - ((orientTube p u).2 - p.2) := by abel
    rw [heq]; exact (norm_sub_le _ _).trans (by linarith [hcq.2, hcu.2])
  have hsub := tb_subset_of_close (r₁ := ρ) hd hb
  rw [tb_orientTube, tb_orientTube] at hsub
  intro x hx
  rcases hsub hx with ⟨t, ht, hdist⟩
  exact ⟨t, ht, hdist.trans (by linarith)⟩

lemma exists_maximal_separated {α : Type*} [DecidableEq α] (A : Finset α)
    (close : α → α → Prop) [DecidableRel close] (hclose_symm : ∀ x y, close x y → close y x)
    (hclose_refl : ∀ x, close x x) :
    ∃ B ⊆ A, (∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬ close x y) ∧
      (∀ x ∈ A, ∃ y ∈ B, close x y) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨B, hBs, hBsep, hBcov⟩ := ih
    by_cases h : ∃ y ∈ B, close a y
    · refine ⟨B, hBs.trans (Finset.subset_insert a s), hBsep, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact h
      · exact hBcov x hxs
    · push Not at h
      refine ⟨insert a B, Finset.insert_subset_insert a hBs, ?_, ?_⟩
      · intro x hx y hy hne
        rcases Finset.mem_insert.mp hx with hxa | hxB <;>
        rcases Finset.mem_insert.mp hy with hya | hyB
        · exact (hne (hxa.trans hya.symm)).elim
        · rw [hxa]; exact h y hyB
        · rw [hya]; intro hc; exact h x hxB (hclose_symm x a hc)
        · exact hBsep x hxB y hyB hne
      · intro x hx
        rcases Finset.mem_insert.mp hx with hxa | hxs
        · rw [hxa]; exact ⟨a, Finset.mem_insert_self a B, hclose_refl a⟩
        · obtain ⟨y, hyB, hxy⟩ := hBcov x hxs
          exact ⟨y, Finset.mem_insert_of_mem hyB, hxy⟩

lemma exists_fin_coloring {α : Type*} [DecidableEq α] (A : Finset α) {k : ℕ} (hk : 0 < k)
    (adj : α → α → Prop) [DecidableRel adj]
    (hdeg : ∀ x ∈ A, (A.filter fun y => y ≠ x ∧ adj x y).card < k)
    (hsymm : ∀ x y, adj x y → adj y x) :
    ∃ col : α → Fin k, ∀ x ∈ A, ∀ y ∈ A, x ≠ y → adj x y → col x ≠ col y := by
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0, hk⟩, by simp⟩
  | @insert a s ha ih =>
    have hdeg_s : ∀ x ∈ s, (s.filter fun y => y ≠ x ∧ adj x y).card < k := by
      intro x hx
      refine lt_of_le_of_lt (Finset.card_le_card ?_) (hdeg x (Finset.mem_insert_of_mem hx))
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_insert] at hy ⊢
      exact ⟨Or.inr hy.1, hy.2⟩
    obtain ⟨col, hcol⟩ := ih hdeg_s
    let nbrs : Finset α := s.filter (fun y => adj a y)
    have hnbr_lt : nbrs.card < k := by
      refine lt_of_le_of_lt (Finset.card_le_card ?_) (hdeg a (Finset.mem_insert_self a s))
      intro y hy
      simp only [nbrs, Finset.mem_filter, Finset.mem_insert] at hy ⊢
      exact ⟨Or.inr hy.1, fun hya => ha (hya ▸ hy.1), hy.2⟩
    have hused_lt : (nbrs.image col).card < (Finset.univ : Finset (Fin k)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt Finset.card_image_le hnbr_lt
    have hex : ∃ c : Fin k, c ∉ nbrs.image col := by
      by_contra hall; push Not at hall
      have hsub : (Finset.univ : Finset (Fin k)) ⊆ nbrs.image col := fun c _ => hall c
      exact not_lt_of_ge (Finset.card_le_card hsub) hused_lt
    obtain ⟨c, hc⟩ := hex
    refine ⟨fun x => if x = a then c else col x, ?_⟩
    intro x hx y hy hne hadj
    rcases Finset.mem_insert.mp hx with hxa | hxs <;>
    rcases Finset.mem_insert.mp hy with hya | hys
    · exact (hne (hxa.trans hya.symm)).elim
    · rw [hxa] at hne hadj ⊢
      simp only [ite_true, if_neg (Ne.symm hne)]
      intro heq
      exact hc (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hys, hadj⟩, heq.symm⟩)
    · rw [hya] at hne hadj ⊢
      simp only [if_neg hne, ite_true]
      intro heq
      exact hc (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxs, hsymm x a hadj⟩, heq⟩)
    · have hxne : x ≠ a := fun h => ha (h ▸ hxs)
      have hyne : y ≠ a := fun h => ha (h ▸ hys)
      simp only [if_neg hxne, if_neg hyne]
      exact hcol x hxs y hys hne hadj

lemma packing_bound_prod {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (u₁ u₂ : S)
    (A : Finset P)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → r ≤ dist (p.1 : S) (q.1 : S) ∨ r ≤ dist p.2 q.2)
    (hball : ∀ p ∈ A, dist (p.1 : S) u₁ ≤ R ∧ dist p.2 u₂ ≤ R) :
    (A.card : ℝ) ≤ (4 * R / r + 1) ^ 6 := by
  let box3 (c : S) (rad : ℝ) : Set S :=
    {z : S | z 0 ∈ Icc (c 0 - rad) (c 0 + rad) ∧
      z 1 ∈ Icc (c 1 - rad) (c 1 + rad) ∧ z 2 ∈ Icc (c 2 - rad) (c 2 + rad)}
  let obox3 (c : S) (rad : ℝ) : Set S :=
    {z : S | ∀ i : Fin 3, |z i - c i| < rad}
  let B (p : P) : Set (S × S) := obox3 (p.1 : S) (r / 4) ×ˢ obox3 p.2 (r / 4)
  let Big : Set (S × S) := box3 u₁ (R + r / 4) ×ˢ box3 u₂ (R + r / 4)
  have hB_meas : ∀ p : P, MeasurableSet (B p) := by
    intro p
    have ho : ∀ c : S, MeasurableSet (obox3 c (r / 4)) := fun c => by
      have : obox3 c (r / 4) = ⋂ i : Fin 3, (fun z : S => |z i - c i|) ⁻¹' Iio (r / 4) := by
        ext z; simp [obox3]
      rw [this]
      exact MeasurableSet.iInter fun i =>
        measurableSet_Iio.preimage (((EuclideanSpace.proj i).continuous.sub continuous_const).abs.measurable)
    exact (ho _).prod (ho _)
  have hB_disj : Set.PairwiseDisjoint (A : Set P) B := by
    intro p hp q hq hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨hx1, hy1⟩ ⟨hx2, hy2⟩
    have hcoord_dist : ∀ (a b x : S), (∀ i : Fin 3, |x i - a i| < r / 4) →
        (∀ i : Fin 3, |x i - b i| < r / 4) → dist a b < r := by
      intro a b x ha hb
      rw [dist_eq_norm]
      have hsq : ‖a - b‖ ^ 2 < r ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        have hi : ∀ i : Fin 3, (a - b) i ^ 2 < (r / 2) ^ 2 := by
          intro i
          have h1 : |a i - b i| < r / 2 := by
            calc |a i - b i| = |(a i - x i) + (x i - b i)| := by ring_nf
              _ ≤ |a i - x i| + |x i - b i| := abs_add_le _ _
              _ = |x i - a i| + |x i - b i| := by rw [abs_sub_comm]
              _ < r / 4 + r / 4 := add_lt_add (ha i) (hb i)
              _ = r / 2 := by ring
          have h2 : |(a - b) i| < r / 2 := by simpa [PiLp.sub_apply] using h1
          have h3 : |(a - b) i| ^ 2 < (r / 2) ^ 2 := by nlinarith [abs_nonneg ((a - b) i)]
          simpa [sq_abs] using h3
        nlinarith [hi 0, hi 1, hi 2]
      nlinarith [norm_nonneg (a - b)]
    rcases hsep p hp q hq hne with h1 | h2
    · exact not_lt_of_ge h1 (hcoord_dist (p.1 : S) (q.1 : S) x hx1 hx2)
    · exact not_lt_of_ge h2 (hcoord_dist p.2 q.2 y hy1 hy2)
  have hB_sub : (⋃ p ∈ A, B p) ⊆ Big := by
    rintro ⟨x, y⟩ hxy
    simp only [Set.mem_iUnion] at hxy
    rcases hxy with ⟨p, hpA, hx, hy⟩
    obtain ⟨hd1, hd2⟩ := hball p hpA
    have hstep : ∀ (v u c : S), dist c u ≤ R → (∀ i : Fin 3, |v i - c i| < r / 4) →
        v ∈ box3 u (R + r / 4) := by
      intro v u c hdc hv
      have hcoord : ∀ i : Fin 3, v i ∈ Icc (u i - (R + r / 4)) (u i + (R + r / 4)) := by
        intro i
        have hc_le : |c i - u i| ≤ R := by
          have := PiLp.norm_apply_le (c - u) i
          rw [← dist_eq_norm] at this; exact this.trans hdc
        have htri : |v i - u i| ≤ R + r / 4 := by
          calc |v i - u i| = |(v i - c i) + (c i - u i)| := by ring_nf
            _ ≤ |v i - c i| + |c i - u i| := abs_add_le _ _
            _ ≤ r / 4 + R := add_le_add (hv i).le hc_le
            _ = R + r / 4 := by ring
        have habs := abs_le.mp htri; exact ⟨by linarith, by linarith⟩
      exact ⟨hcoord 0, hcoord 1, hcoord 2⟩
    exact ⟨hstep x u₁ (p.1 : S) hd1 hx, hstep y u₂ p.2 hd2 hy⟩
  have hB_vol : ∀ p : P, ENNReal.ofReal ((r / 2) ^ 6) ≤ volume (B p) := by
    intro p
    have hbox_sub : ∀ c : S,
        {z : S | z 0 ∈ Ioo (c 0 - r / 4) (c 0 + r / 4) ∧
          z 1 ∈ Ioo (c 1 - r / 4) (c 1 + r / 4) ∧
          z 2 ∈ Ioo (c 2 - r / 4) (c 2 + r / 4)} ⊆ obox3 c (r / 4) := by
      intro c z ⟨h0, h1, h2⟩ i
      fin_cases i
      · change |z 0 - c 0| < r / 4; exact abs_lt.mpr ⟨by linarith [h0.1], by linarith [h0.2]⟩
      · change |z 1 - c 1| < r / 4; exact abs_lt.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
      · change |z 2 - c 2| < r / 4; exact abs_lt.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩
    have ho_vol : ∀ c : S, ENNReal.ofReal ((r / 2) ^ 3) ≤ volume (obox3 c (r / 4)) := by
      intro c
      have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 3)
      let ioo : Set (Fin 3 → ℝ) := Set.univ.pi ![Ioo (c 0 - r / 4) (c 0 + r / 4),
        Ioo (c 1 - r / 4) (c 1 + r / 4), Ioo (c 2 - r / 4) (c 2 + r / 4)]
      have hpre : {z : S | z 0 ∈ Ioo (c 0 - r / 4) (c 0 + r / 4) ∧
            z 1 ∈ Ioo (c 1 - r / 4) (c 1 + r / 4) ∧
            z 2 ∈ Ioo (c 2 - r / 4) (c 2 + r / 4)} =
          (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' ioo := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_preimage, ioo, Set.mem_univ_pi]
        constructor
        · rintro ⟨h0, h1, h2⟩ i; fin_cases i <;> assumption
        · intro h; exact ⟨h 0, h 1, h 2⟩
      have hmeas_ioo : MeasurableSet ioo :=
        MeasurableSet.univ_pi (fun i => by fin_cases i <;> exact measurableSet_Ioo)
      calc ENNReal.ofReal ((r / 2) ^ 3)
          = volume ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' ioo) := by
              rw [hmp.measure_preimage hmeas_ioo.nullMeasurableSet, volume_pi_pi, Fin.prod_univ_three]
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.head_cons, Matrix.tail_cons, Real.volume_Ioo]
              have hr2 : 0 ≤ r / 2 := by positivity
              have hs0 : c 0 + r / 4 - (c 0 - r / 4) = r / 2 := by ring
              have hs1 : c 1 + r / 4 - (c 1 - r / 4) = r / 2 := by ring
              have hs2 : c 2 + r / 4 - (c 2 - r / 4) = r / 2 := by ring
              rw [hs0, hs1, hs2, ← ENNReal.ofReal_mul hr2, ← ENNReal.ofReal_mul (mul_nonneg hr2 hr2)]
              congr 1; ring
        _ ≤ volume (obox3 c (r / 4)) := by rw [← hpre]; exact measure_mono (hbox_sub c)
    dsimp [B]; rw [Measure.volume_eq_prod, Measure.prod_prod]
    calc ENNReal.ofReal ((r / 2) ^ 6)
        = ENNReal.ofReal ((r / 2) ^ 3) * ENNReal.ofReal ((r / 2) ^ 3) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ ≤ volume (obox3 (p.1 : S) (r / 4)) * volume (obox3 p.2 (r / 4)) :=
            mul_le_mul' (ho_vol _) (ho_vol _)
  have hBig_vol : volume Big = ENNReal.ofReal ((2 * R + r / 2) ^ 6) := by
    dsimp [Big]; rw [Measure.volume_eq_prod, Measure.prod_prod]
    have hb : ∀ c : S, volume (box3 c (R + r / 4)) = ENNReal.ofReal ((2 * R + r / 2) ^ 3) := by
      intro c
      have h := volume_box_Icc (a₀ := c 0 - (R + r / 4)) (b₀ := c 0 + (R + r / 4))
        (a₁ := c 1 - (R + r / 4)) (b₁ := c 1 + (R + r / 4))
        (a₂ := c 2 - (R + r / 4)) (b₂ := c 2 + (R + r / 4))
        (by linarith) (by linarith) (by linarith)
      rw [h]; congr 1; ring
    rw [hb u₁, hb u₂, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hchain : ENNReal.ofReal ((A.card : ℝ) * (r / 2) ^ 6) ≤ ENNReal.ofReal ((2 * R + r / 2) ^ 6) := by
    calc ENNReal.ofReal ((A.card : ℝ) * (r / 2) ^ 6)
        = ∑ _p ∈ A, ENNReal.ofReal ((r / 2) ^ 6) := by
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ENNReal.ofReal_natCast]
      _ ≤ ∑ p ∈ A, volume (B p) := Finset.sum_le_sum fun p _ => hB_vol p
      _ = volume (⋃ p ∈ A, B p) := (measure_biUnion_finset hB_disj fun p _ => hB_meas p).symm
      _ ≤ volume Big := measure_mono hB_sub
      _ = ENNReal.ofReal ((2 * R + r / 2) ^ 6) := hBig_vol
  have hreal : (A.card : ℝ) * (r / 2) ^ 6 ≤ (2 * R + r / 2) ^ 6 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hchain
  have hpos : (0 : ℝ) < (r / 2) ^ 6 := by positivity
  rw [← le_div_iff₀ hpos] at hreal
  calc (A.card : ℝ) ≤ (2 * R + r / 2) ^ 6 / (r / 2) ^ 6 := hreal
    _ = ((2 * R + r / 2) / (r / 2)) ^ 6 := (div_pow _ _ 6).symm
    _ = (4 * R / r + 1) ^ 6 := by congr 1; field_simp [hr.ne']; ring

open Classical in
lemma exists_measurable_plany_normal (δ θ : ℝ) (T : Finset P) (V : Set S) :
    ∃ n : S → D, Measurable n ∧
      ∀ x ∈ V, (∃ n₀ : D, (T.filter fun p => x ∈ tb δ p).card ≤
          8 * (T.filter fun p => x ∈ tb δ p ∧ |⟪(p.1 : S), (n₀ : S)⟫| ≤ θ).card) →
        (T.filter fun p => x ∈ tb δ p).card ≤
          8 * (T.filter fun p => x ∈ tb δ p ∧ |⟪(p.1 : S), (n x : S)⟫| ≤ θ).card := by
  classical
  let good : Finset P → Prop := fun F =>
    ∃ n₀ : D, F.card ≤ 8 * (F.filter fun p => |⟪(p.1 : S), (n₀ : S)⟫| ≤ θ).card
  let d₀ : D := ⟨EuclideanSpace.single 0 1, by simp⟩
  let pickN : Finset P → D := fun F => if h : good F then Classical.choose h else d₀
  let F_of (x : S) : Finset P := T.filter (fun p => x ∈ tb δ p)
  let n : S → D := fun x => pickN (F_of x)
  refine ⟨n, ?_, ?_⟩
  · intro U _hU
    let fiber : Finset P → Set S := fun F =>
      (⋂ p ∈ F, tb δ p) ∩ (⋂ p ∈ T \ F, (tb δ p)ᶜ)
    have hpre : n ⁻¹' U = ⋃ F ∈ T.powerset.filter (fun F => pickN F ∈ U), fiber F := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · intro hxU
        refine ⟨F_of x, ⟨Finset.filter_subset _ _, hxU⟩, ?_, ?_⟩
        · simp only [Set.mem_iInter, F_of, Finset.mem_filter]; intro p ⟨_, hp⟩; exact hp
        · simp only [Set.mem_iInter, Finset.mem_sdiff, F_of, Finset.mem_filter, Set.mem_compl_iff]
          intro p ⟨hpT, hnot⟩ hmem; exact hnot ⟨hpT, hmem⟩
      · rintro ⟨F, ⟨hFT, hFU⟩, hxF, hxNotF⟩
        have hEq : F_of x = F := by
          ext p; simp only [F_of, Finset.mem_filter]; constructor
          · rintro ⟨hpT, hmem⟩; by_contra hpF
            exact Set.mem_iInter₂.mp hxNotF p (Finset.mem_sdiff.mpr ⟨hpT, hpF⟩) hmem
          · intro hpF; exact ⟨hFT hpF, Set.mem_iInter₂.mp hxF p hpF⟩
        dsimp [n]; rw [hEq]; exact hFU
    rw [hpre]
    refine Finset.measurableSet_biUnion _ fun F _ => ?_
    exact (Finset.measurableSet_biInter F fun p _ => measurableSet_tb δ p).inter
      (Finset.measurableSet_biInter (T \ F) fun p _ => (measurableSet_tb δ p).compl)
  · intro x _hxV ⟨n₀, hcard⟩
    have hgood : good (F_of x) := by
      refine ⟨n₀, ?_⟩; simpa only [F_of, Finset.filter_filter] using hcard
    have hspec := Classical.choose_spec hgood
    have hn_eq : n x = Classical.choose hgood := by simp [n, pickN, hgood]
    rw [hn_eq]; simpa only [F_of, Finset.filter_filter] using hspec

lemma thr_rpow_le_one {K α : ℝ} (hK : 0 < K) (hα : 0 < α) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → K * δ ^ α ≤ 1 := by
  let δ₀ : ℝ := min (1 / 2 : ℝ) ((1 / (K + 1)) ^ (1 / α))
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hδ₀_lt1 : δ₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨δ₀, hδ₀_pos, hδ₀_lt1, ?_⟩
  intro δ hδpos hδle
  have hle : δ ≤ (1 / (K + 1)) ^ (1 / α) := hδle.trans (min_le_right _ _)
  have hpow : δ ^ α ≤ 1 / (K + 1) := by
    calc δ ^ α ≤ ((1 / (K + 1)) ^ (1 / α)) ^ α := Real.rpow_le_rpow hδpos.le hle hα.le
      _ = (1 / (K + 1)) ^ ((1 / α) * α) := (Real.rpow_mul (by positivity) _ _).symm
      _ = (1 / (K + 1)) ^ (1 : ℝ) := by congr 1; field_simp [hα.ne']
      _ = 1 / (K + 1) := Real.rpow_one _
  calc K * δ ^ α ≤ K * (1 / (K + 1)) := mul_le_mul_of_nonneg_left hpow hK.le
    _ = K / (K + 1) := by ring
    _ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)

lemma exists_rpow_le_one_finset {ι : Type*} (s : Finset ι) (K α : ι → ℝ)
    (hK : ∀ i ∈ s, 0 < K i) (hα : ∀ i ∈ s, 0 < α i) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ i ∈ s, K i * δ ^ (α i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1 / 2, by norm_num, by norm_num, by simp⟩
  | @insert a t ha ih =>
    obtain ⟨δ₁, hδ₁p, hδ₁1, h1⟩ := thr_rpow_le_one (hK a (Finset.mem_insert_self a t))
      (hα a (Finset.mem_insert_self a t))
    obtain ⟨δ₂, hδ₂p, hδ₂1, h2⟩ := ih
      (fun i hi => hK i (Finset.mem_insert_of_mem hi))
      (fun i hi => hα i (Finset.mem_insert_of_mem hi))
    refine ⟨min δ₁ δ₂, lt_min hδ₁p hδ₂p, lt_of_le_of_lt (min_le_left _ _) hδ₁1, ?_⟩
    intro δ hδp hδl i hi
    rcases Finset.mem_insert.mp hi with rfl | hit
    · exact h1 δ hδp (hδl.trans (min_le_left _ _))
    · exact h2 δ hδp (hδl.trans (min_le_right _ _)) i hit

lemma sum_union_le_ennreal {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ≥0∞) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have hun : s ∪ t = s ∪ (t \ s) := (Finset.union_sdiff_self_eq_union).symm
  rw [hun, Finset.sum_union Finset.disjoint_sdiff]
  exact add_le_add le_rfl (Finset.sum_le_sum_of_subset Finset.sdiff_subset)

lemma sum_biUnion_le_ennreal {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ≥0∞) : ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact (sum_union_le_ennreal (t a) (s.biUnion t) f).trans (add_le_add le_rfl ih)

lemma exists_ge_of_sum_ge_ennreal {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ≥0∞)
    {c : ℝ} (hc : 0 ≤ c) (hsum : ENNReal.ofReal ((s.card : ℝ) * c) ≤ ∑ a ∈ s, f a) :
    ∃ a ∈ s, ENNReal.ofReal c ≤ f a := by
  by_contra hall; push Not at hall
  have hlt : ∀ a ∈ s, (f a).toReal < c := by
    intro a ha
    have hfin : f a ≠ ⊤ := ne_top_of_lt (hall a ha)
    have hlt' := hall a ha
    rw [← ENNReal.ofReal_toReal hfin] at hlt'
    have hc_pos : 0 < c := by
      by_contra hnot; push Not at hnot
      have hc0 : c = 0 := le_antisymm hnot hc
      rw [hc0, ENNReal.ofReal_zero] at hlt'
      exact not_lt_of_ge bot_le hlt'
    exact (ENNReal.ofReal_lt_ofReal_iff hc_pos).mp hlt'
  have hsum_real : ∑ a ∈ s, (f a).toReal < (s.card : ℝ) * c := by
    calc ∑ a ∈ s, (f a).toReal < ∑ _a ∈ s, c := Finset.sum_lt_sum_of_nonempty hs hlt
      _ = (s.card : ℝ) * c := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsum_eq : ∑ a ∈ s, f a = ENNReal.ofReal (∑ a ∈ s, (f a).toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => ENNReal.toReal_nonneg)]
    exact Finset.sum_congr rfl fun a ha => (ENNReal.ofReal_toReal (ne_top_of_lt (hall a ha))).symm
  rw [hsum_eq] at hsum
  have hle := (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun a _ => ENNReal.toReal_nonneg)).mp hsum
  linarith

lemma mem_filter_any {α : Type*} {p : α → Prop} (i : DecidablePred p) (s : Finset α) (a : α) :
    a ∈ @Finset.filter α p i s ↔ a ∈ s ∧ p a := Finset.mem_filter

lemma aux_cancel (a d : ℝ) (hd : d ≠ 0) : d * (a / (16 * d)) = a / 16 := by
  field_simp

set_option maxHeartbeats 4000000 in
open Classical in
lemma extract_Q2_core
    {m₁ m₂ N₀ L : ℕ} (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂) (hN₀ : 5 ≤ N₀) (hL : 2 ≤ L)
    {σ σ₁ σ₂ η δ : ℝ} (hσ : 0 < σ) (_hσ₁ : 0 < σ₁) (_hσ₂ : 0 < σ₂) (hη : 0 < η)
    (hδpos : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (hρle : δ ^ ((1 : ℝ) / (N₀ : ℝ)) ≤ 1 / 4)
    (hδ'le : δ / (4 * δ ^ ((1 : ℝ) / (N₀ : ℝ))) ≤ 1 / 2)
    (hr0_le : 24 * δ ^ ((((L + 1) * m₁ * m₂ : ℕ) : ℝ) / ((L * N₀ * m₁ * m₂ : ℕ) : ℝ)) ≤
      δ ^ ((1 : ℝ) / (N₀ : ℝ)) / 8)
    (hδ_le_2r0 : δ ≤ 2 * δ ^ ((((L + 1) * m₁ * m₂ : ℕ) : ℝ) / ((L * N₀ * m₁ * m₂ : ℕ) : ℝ)))
    (hsub_num : ∀ j ∈ Finset.Ioo 0 m₁,
      let ρ : ℝ := δ ^ ((1 : ℝ) / (N₀ : ℝ))
      let δ' : ℝ := δ / (4 * ρ)
      let r_j : ℝ := δ ^ (((m₂ * (L * m₁ + L * j * (N₀ - 1) + 1) : ℕ) : ℝ) / ((L * N₀ * m₁ * m₂ : ℕ) : ℝ))
      r_j ≤ ρ / 16 ∧
      δ' + 75 * r_j / (4 * ρ) ≤ δ' ^ ((j : ℝ) / (m₁ : ℝ)) ∧
      (64 * 8 * ((65 ^ 6 + 1 : ℕ) : ℝ) * (m₁ : ℝ) * ((2 * 13 ^ 6 : ℕ) : ℝ)) *
        δ ^ (-2 * η - σ) * (ρ / r_j) ^ 2 ≤ δ' ^ (-σ₁) / (δ' ^ ((j : ℝ) / (m₁ : ℝ))) ^ 2)
    (hsup2_num : ∀ j ∈ Finset.Ioo 0 m₂,
      let ρ : ℝ := δ ^ ((1 : ℝ) / (N₀ : ℝ))
      let r_s : ℝ := δ ^ (((m₁ * (L * j + 1) : ℕ) : ℝ) / ((L * N₀ * m₁ * m₂ : ℕ) : ℝ))
      4 * r_s < 1 ∧
      5 * ρ + 15 * r_s ≤ ρ ^ ((j : ℝ) / (m₂ : ℝ)) ∧
      δ ^ (-σ) / r_s ^ 2 ≤ ρ ^ (-σ₂) / (ρ ^ ((j : ℝ) / (m₂ : ℝ))) ^ 2)
    (T : Finset P) (V : Set S)
    (hnc : NC δ η T V) (hfs : FS (L * N₀ * m₁ * m₂) σ δ T)
    (hpl : ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 2) ≤
      ∫⁻ x in {x ∈ V | ∃ n : D, (T.filter fun p => x ∈ tb δ p).card ≤
        8 * (T.filter fun p => x ∈ tb δ p ∧ |⟪(p.1 : S), (n : S)⟫| ≤ δ ^ ((1 : ℝ) / (N₀ : ℝ))).card},
        ∑ p ∈ T, (tb δ p).indicator (1 : S → ℝ≥0∞) x) :
    let ρ : ℝ := δ ^ ((1 : ℝ) / (N₀ : ℝ))
    let δ' : ℝ := δ / (4 * ρ)
    let r₀ : ℝ := δ ^ ((((L + 1) * m₁ * m₂ : ℕ) : ℝ) / ((L * N₀ * m₁ * m₂ : ℕ) : ℝ))
    ∃ (n : S → D) (Q₂ : Finset P) (T_of : P → Finset P),
      Measurable n ∧ Q₂ ⊆ T ∧
      (∀ q₁ ∈ Q₂, ∀ q₂ ∈ Q₂, q₁ ≠ q₂ →
        ρ ≤ dist (q₁.1 : S) (q₂.1 : S) ∨ ρ ≤ dist q₁.2 q₂.2) ∧
      (Q₂.card : ℝ) ≤ δ ^ (-σ) / r₀ ^ 2 ∧
      (∀ q ∈ Q₂, T_of q ⊆ T) ∧
      Set.PairwiseDisjoint (Q₂ : Set P) T_of ∧
      (∀ q ∈ Q₂, ∀ p ∈ T_of q, tb δ p ⊆ tb (ρ / 4) q) ∧
      (∀ q ∈ Q₂, (T.card : ℝ) * δ ^ η / (640 * ((65 ^ 6 + 1 : ℕ) : ℝ) * (δ ^ (-σ) / r₀ ^ 2)) ≤
        ((T_of q).card : ℝ)) ∧
      (∀ q ∈ Q₂, ∀ j ∈ Finset.Ioo 0 m₁, ∃ (r_j : ℝ) (U_j : Finset P),
        0 < r_j ∧ r_j ≤ ρ / 16 ∧
        δ' + 75 * r_j / (4 * ρ) ≤ δ' ^ ((j : ℝ) / (m₁ : ℝ)) ∧
        (U_j.card : ℝ) ≤ δ' ^ (-σ₁) / (δ' ^ ((j : ℝ) / (m₁ : ℝ))) ^ 2 ∧
        ∀ p ∈ T_of q, ∃ u ∈ U_j, tb δ p ⊆ tb r_j u) ∧
      FS m₂ σ₂ ρ Q₂ ∧
      ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (32 * ((65 ^ 6 + 1 : ℕ) : ℝ))) ≤
        ∑ q ∈ Q₂, ∫⁻ x in V, ∑ p ∈ T_of q,
          if |⟪(p.1 : S), (n x : S)⟫| ≤ ρ then (tb δ p).indicator (1 : S → ℝ≥0∞) x else 0 := by
  classical
  let m : ℕ := L * N₀ * m₁ * m₂
  let ρ : ℝ := δ ^ ((1 : ℝ) / (N₀ : ℝ))
  let δ' : ℝ := δ / (4 * ρ)
  let r₀ : ℝ := δ ^ ((((L + 1) * m₁ * m₂ : ℕ) : ℝ) / (m : ℝ))
  have hρpos : 0 < ρ := Real.rpow_pos_of_pos hδpos _
  have hr₀pos : 0 < r₀ := Real.rpow_pos_of_pos hδpos _
  rcases hnc with ⟨hVmeas, hTne, _hTbd, _hTsep, _hTcard, hTwolff, _hTshade⟩
  -- Step 1: Extract measurable plany normal field n
  obtain ⟨n, hn_meas, hn_spec⟩ := exists_measurable_plany_normal δ ρ T V
  let wp (p : P) : ℝ≥0∞ :=
    ∫⁻ x in V, if |⟪(p.1 : S), (n x : S)⟫| ≤ ρ then (tb δ p).indicator (1 : S → ℝ≥0∞) x else 0
  have hmeas_term : ∀ p : P, Measurable (fun x : S =>
      if |⟪(p.1 : S), (n x : S)⟫| ≤ ρ then (tb δ p).indicator (1 : S → ℝ≥0∞) x else 0) := by
    intro p
    have hcond : MeasurableSet {x : S | |⟪(p.1 : S), (n x : S)⟫| ≤ ρ} := by
      have hcont : Continuous (fun d : D => |⟪(p.1 : S), (d : S)⟫|) :=
        (continuous_const.inner continuous_subtype_val).abs
      exact measurableSet_Iic.preimage (hcont.measurable.comp hn_meas)
    exact Measurable.ite hcond (measurable_const.indicator (measurableSet_tb δ p)) measurable_const
  have hwp_le : ∀ p : P, wp p ≤ ENNReal.ofReal (8 * δ ^ 2) := by
    intro p
    calc wp p ≤ ∫⁻ x in V, (tb δ p).indicator (1 : S → ℝ≥0∞) x := by
            refine lintegral_mono fun x => ?_
            split_ifs
            · exact le_rfl
            · exact bot_le
      _ = volume (tb δ p ∩ V) := by
            rw [lintegral_indicator_one (measurableSet_tb δ p),
              Measure.restrict_apply (measurableSet_tb δ p)]
      _ ≤ volume (tb δ p) := measure_mono Set.inter_subset_left
      _ ≤ ENNReal.ofReal (8 * δ ^ 2) := volume_tb_le hδpos hδhalf p
  have htotal_pl : ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 16) ≤ ∑ p ∈ T, wp p := by
    let Vp : Set S := {x ∈ V | ∃ n₀ : D, (T.filter fun p => x ∈ tb δ p).card ≤
      8 * (T.filter fun p => x ∈ tb δ p ∧ |⟪(p.1 : S), (n₀ : S)⟫| ≤ ρ).card}
    have hpt : ∀ x ∈ Vp,
        ∑ p ∈ T, (tb δ p).indicator (1 : S → ℝ≥0∞) x ≤
          8 * ∑ p ∈ T, if |⟪(p.1 : S), (n x : S)⟫| ≤ ρ then (tb δ p).indicator (1 : S → ℝ≥0∞) x else 0 := by
      intro x hx
      have hcard := hn_spec x hx.1 hx.2
      have hL : ∑ p ∈ T, (tb δ p).indicator (1 : S → ℝ≥0∞) x =
          ((T.filter fun p => x ∈ tb δ p).card : ℝ≥0∞) := by
        rw [Finset.card_filter]; push_cast
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases h : x ∈ tb δ p <;> simp [Set.indicator, h]
      have hR : ∑ p ∈ T, (if |⟪(p.1 : S), (n x : S)⟫| ≤ ρ then (tb δ p).indicator (1 : S → ℝ≥0∞) x else 0) =
          ((T.filter fun p => x ∈ tb δ p ∧ |⟪(p.1 : S), (n x : S)⟫| ≤ ρ).card : ℝ≥0∞) := by
        rw [Finset.card_filter]; push_cast
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases h1 : x ∈ tb δ p <;> by_cases h2 : |⟪(p.1 : S), (n x : S)⟫| ≤ ρ <;>
          simp [Set.indicator, h1, h2]
      rw [hL, hR]
      exact_mod_cast hcard
    have hVp_meas : MeasurableSet Vp := by
      have heq : Vp = V ∩ ⋃ A ∈ T.powerset.filter (fun A => ∃ n₀ : D, A.card ≤
          8 * (A.filter fun p => |⟪(p.1 : S), (n₀ : S)⟫| ≤ ρ).card),
          ((⋂ p ∈ A, tb δ p) ∩ (⋂ p ∈ T \ A, (tb δ p)ᶜ)) := by
        ext x; simp only [Vp, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iUnion,
          Finset.mem_filter, Finset.mem_powerset, Set.mem_iInter, Set.mem_compl_iff,
          Finset.mem_sdiff]
        constructor
        · rintro ⟨hxV, n₀, hn₀⟩
          refine ⟨hxV, T.filter (fun p => x ∈ tb δ p), ⟨Finset.filter_subset _ _, n₀, ?_⟩, ?_, ?_⟩
          · have hf : (T.filter fun p => x ∈ tb δ p).filter (fun p => |⟪(p.1 : S), (n₀ : S)⟫| ≤ ρ) =
                T.filter (fun p => x ∈ tb δ p ∧ |⟪(p.1 : S), (n₀ : S)⟫| ≤ ρ) := by
              ext p; simp [Finset.mem_filter, and_assoc]
            rw [hf]; exact hn₀
          · intro p hp; exact (Finset.mem_filter.mp hp).2
          · intro p ⟨hpT, hpnot⟩ hxin; exact hpnot (Finset.mem_filter.mpr ⟨hpT, hxin⟩)
        · rintro ⟨hxV, A, ⟨hAsub, n₀, hn₀⟩, hAin, hAout⟩
          have hAf : T.filter (fun p => x ∈ tb δ p) = A := by
            ext p; simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hpT, hxin⟩; by_contra hnot; exact hAout p ⟨hpT, hnot⟩ hxin
            · intro hpA; exact ⟨hAsub hpA, hAin p hpA⟩
          refine ⟨hxV, n₀, ?_⟩
          have hf : T.filter (fun p => x ∈ tb δ p ∧ |⟪(p.1 : S), (n₀ : S)⟫| ≤ ρ) =
              A.filter (fun p => |⟪(p.1 : S), (n₀ : S)⟫| ≤ ρ) := by
            ext p; simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hpT, hxin, hang⟩; exact ⟨hAf ▸ Finset.mem_filter.mpr ⟨hpT, hxin⟩, hang⟩
            · rintro ⟨hpA, hang⟩; exact ⟨hAsub hpA, hAin p hpA, hang⟩
          rw [hAf, hf]; exact hn₀
      rw [heq]
      refine hVmeas.inter (Finset.measurableSet_biUnion _ fun A _ => ?_)
      exact (Finset.measurableSet_biInter _ fun p _ => measurableSet_tb δ p).inter
        (Finset.measurableSet_biInter _ fun p _ => (measurableSet_tb δ p).compl)
    have hint1 : ∫⁻ x in Vp, ∑ p ∈ T, (tb δ p).indicator (1 : S → ℝ≥0∞) x ≤
        8 * ∫⁻ x in V, ∑ p ∈ T,
          if |⟪(p.1 : S), (n x : S)⟫| ≤ ρ then (tb δ p).indicator (1 : S → ℝ≥0∞) x else 0 := by
      calc ∫⁻ x in Vp, ∑ p ∈ T, (tb δ p).indicator (1 : S → ℝ≥0∞) x
          ≤ ∫⁻ x in Vp, 8 * ∑ p ∈ T,
              if |⟪(p.1 : S), (n x : S)⟫| ≤ ρ then (tb δ p).indicator (1 : S → ℝ≥0∞) x else 0 :=
              setLIntegral_mono' hVp_meas hpt
        _ = 8 * ∫⁻ x in Vp, ∑ p ∈ T,
              if |⟪(p.1 : S), (n x : S)⟫| ≤ ρ then (tb δ p).indicator (1 : S → ℝ≥0∞) x else 0 :=
              lintegral_const_mul _ (Finset.measurable_sum T fun p _ => hmeas_term p)
        _ ≤ 8 * ∫⁻ x in V, ∑ p ∈ T,
              if |⟪(p.1 : S), (n x : S)⟫| ≤ ρ then (tb δ p).indicator (1 : S → ℝ≥0∞) x else 0 :=
              mul_le_mul' le_rfl (lintegral_mono_set (fun _ hx => hx.1))
    have hsum_eq : ∫⁻ x in V, ∑ p ∈ T,
        (if |⟪(p.1 : S), (n x : S)⟫| ≤ ρ then (tb δ p).indicator (1 : S → ℝ≥0∞) x else 0) =
        ∑ p ∈ T, wp p :=
      lintegral_finsetSum T (fun p _ => hmeas_term p)
    rw [hsum_eq] at hint1
    have h8 : ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 2) =
        8 * ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 16) := by
      have h8e : (8 : ℝ≥0∞) = ENNReal.ofReal 8 := by norm_num
      rw [h8e, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
    have hle8 : 8 * ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 16) ≤ 8 * ∑ p ∈ T, wp p :=
      h8 ▸ hpl.trans hint1
    have h8inv : (8 : ℝ≥0∞)⁻¹ * (8 : ℝ≥0∞) = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
    calc ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 16)
        = (8 : ℝ≥0∞)⁻¹ * (8 * ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 16)) := by
            rw [← mul_assoc (8 : ℝ≥0∞)⁻¹, h8inv, one_mul]
      _ ≤ (8 : ℝ≥0∞)⁻¹ * (8 * ∑ p ∈ T, wp p) := mul_le_mul' le_rfl hle8
      _ = ∑ p ∈ T, wp p := by
            rw [← mul_assoc (8 : ℝ≥0∞)⁻¹, h8inv, one_mul]
  -- Step 2: Apply FS at scale r₀, replace by representatives Q_rep ⊆ T, take maximal (ρ/16)-net Q_net
  have hk0_mem : (L + 1) * m₁ * m₂ ∈ Finset.Ioo 0 m := by
    rw [Finset.mem_Ioo]
    have hm12 : 0 < m₁ * m₂ := by nlinarith
    constructor
    · positivity
    · dsimp [m]
      have h1 : L + 1 < L * N₀ := by nlinarith
      calc (L + 1) * m₁ * m₂ = (L + 1) * (m₁ * m₂) := by ring
        _ < (L * N₀) * (m₁ * m₂) := Nat.mul_lt_mul_of_pos_right h1 hm12
        _ = L * N₀ * m₁ * m₂ := by ring
  obtain ⟨Q_raw, hQraw_card, hQraw_cov⟩ := hfs ((L + 1) * m₁ * m₂) hk0_mem
  let Q_used : Finset P := Q_raw.filter (fun u => ∃ p ∈ T, tb δ p ⊆ tb r₀ u)
  let rep (u : P) : P := if h : ∃ p ∈ T, tb δ p ⊆ tb r₀ u then Classical.choose h else u
  let Q_rep : Finset P := Q_used.image rep
  have hQrep_sub : Q_rep ⊆ T := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨u, hu, rfl⟩
    have hex : ∃ p ∈ T, tb δ p ⊆ tb r₀ u := (Finset.mem_filter.mp hu).2
    dsimp only [rep]; rw [dif_pos hex]; exact (Classical.choose_spec hex).1
  have hQrep_card : (Q_rep.card : ℝ) ≤ δ ^ (-σ) / r₀ ^ 2 := by
    have hle : (Q_rep.card : ℝ) ≤ (Q_raw.card : ℝ) := by
      exact_mod_cast Finset.card_image_le.trans (Finset.card_le_card (Finset.filter_subset _ _))
    exact hle.trans hQraw_card
  have hQrep_cov : ∀ p ∈ T, ∃ q ∈ Q_rep, tb δ p ⊆ tb (24 * r₀) q := by
    intro p hp
    obtain ⟨u, hu_raw, hpu⟩ := hQraw_cov p hp
    have hex : ∃ p' ∈ T, tb δ p' ⊆ tb r₀ u := ⟨p, hp, hpu⟩
    have hu_used : u ∈ Q_used := Finset.mem_filter.mpr ⟨hu_raw, hex⟩
    refine ⟨rep u, Finset.mem_image_of_mem rep hu_used, ?_⟩
    have hrep_sub : tb δ (rep u) ⊆ tb r₀ u := by
      dsimp only [rep]; rw [dif_pos hex]; exact (Classical.choose_spec hex).2
    exact tube_trans_close hδpos.le hδ_le_2r0 (by linarith) hpu hrep_sub
  -- Maximal (ρ/16)-separated net Q_net ⊆ Q_rep
  let close16 : P → P → Prop := fun a b => dist (a.1 : S) (b.1 : S) < ρ / 16 ∧ dist a.2 b.2 < ρ / 16
  obtain ⟨Q_net, hQnet_sub, hQnet_sep, hQnet_cov⟩ :=
    exists_maximal_separated Q_rep close16
      (fun x y h => ⟨by rw [dist_comm]; exact h.1, by rw [dist_comm]; exact h.2⟩)
      (fun x => ⟨by simp [show 0 < ρ / 16 by positivity], by simp [show 0 < ρ / 16 by positivity]⟩)
  have hQnet_covT : ∀ p ∈ T, ∃ q ∈ Q_net, tb δ p ⊆ tb (ρ / 4) q := by
    intro p hp
    obtain ⟨qr, hqr, hpqr⟩ := hQrep_cov p hp
    obtain ⟨q, hq, hcl⟩ := hQnet_cov qr hqr
    refine ⟨q, hq, ?_⟩
    have h1 := tb_subset_of_close (r₁ := 24 * r₀) (p := qr) (q := q) hcl.1.le hcl.2.le
    intro x hx
    rcases h1 (hpqr hx) with ⟨t, ht, hd⟩
    exact ⟨t, ht, hd.trans (by linarith [hcl.1, hcl.2, hr0_le])⟩
  -- Disjoint assignment T → Q_net
  let assign (p : P) : P := if h : p ∈ T then Classical.choose (hQnet_covT p h) else p
  let T_of (q : P) : Finset P := T.filter (fun p => assign p = q)
  have hTof_sub : ∀ q, T_of q ⊆ T := fun q => Finset.filter_subset _ _
  have hTof_disj : Set.PairwiseDisjoint (Q_net : Set P) T_of := by
    intro q₁ _ q₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  have hTof_in : ∀ q ∈ Q_net, ∀ p ∈ T_of q, tb δ p ⊆ tb (ρ / 4) q := by
    intro q _ p hp
    have hpT : p ∈ T := (Finset.mem_filter.mp hp).1
    have hass : assign p = q := (Finset.mem_filter.mp hp).2
    rw [← hass]; dsimp only [assign]; rw [dif_pos hpT]
    exact (Classical.choose_spec (hQnet_covT p hpT)).2
  -- Step 3: Greedy coloring of Q_net with Δcol = 65^6 + 1 colors (isolated so Fin Δcol does not leak)
  have hΔpos : (0 : ℝ) < ((65 ^ 6 + 1 : ℕ) : ℝ) := by norm_num
  have hΔne : ((65 ^ 6 + 1 : ℕ) : ℝ) ≠ 0 := hΔpos.ne'
  have hC13pos : (0 : ℝ) < ((2 * 13 ^ 6 : ℕ) : ℝ) := by norm_num
  have hQ₁_ex : ∃ Q₁ ⊆ Q_net,
      (∀ q₁ ∈ Q₁, ∀ q₂ ∈ Q₁, q₁ ≠ q₂ →
        ρ ≤ dist (q₁.1 : S) (q₂.1 : S) ∨ ρ ≤ dist q₁.2 q₂.2) ∧
      ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (16 * ((65 ^ 6 + 1 : ℕ) : ℝ))) ≤
        ∑ q ∈ Q₁, ∑ p ∈ T_of q, wp p := by
    let Δcol : ℕ := 65 ^ 6 + 1
    let adj : P → P → Prop := fun a b => dist (a.1 : S) (b.1 : S) < ρ ∧ dist a.2 b.2 < ρ
    have hdeg : ∀ x ∈ Q_net, (Q_net.filter fun y => y ≠ x ∧ adj x y).card < Δcol := by
      intro x _hx
      let nbr := Q_net.filter (fun y => y ≠ x ∧ adj x y)
      have hsep_nbr : ∀ p ∈ nbr, ∀ q ∈ nbr, p ≠ q →
          ρ / 16 ≤ dist (p.1 : S) (q.1 : S) ∨ ρ / 16 ≤ dist p.2 q.2 := by
        intro p hp q hq hne
        have hnot := hQnet_sep p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hne
        dsimp [close16] at hnot
        by_cases h1 : ρ / 16 ≤ dist (p.1 : S) (q.1 : S)
        · exact Or.inl h1
        · right; push Not at h1; by_contra h2; push Not at h2; exact hnot ⟨h1, h2⟩
      have hball_nbr : ∀ p ∈ nbr, dist (p.1 : S) (x.1 : S) ≤ ρ ∧ dist p.2 x.2 ≤ ρ := by
        intro p hp
        have hadj := (Finset.mem_filter.mp hp).2.2
        exact ⟨by rw [dist_comm]; exact hadj.1.le, by rw [dist_comm]; exact hadj.2.le⟩
      have hpack := packing_bound_prod (r := ρ / 16) (R := ρ) (by positivity) hρpos.le
        (x.1 : S) x.2 nbr hsep_nbr hball_nbr
      have hval : (4 * ρ / (ρ / 16) + 1) ^ 6 = ((65 ^ 6 : ℕ) : ℝ) := by
        have : 4 * ρ / (ρ / 16) + 1 = 65 := by field_simp [hρpos.ne']; ring
        rw [this]; norm_num
      rw [hval] at hpack
      have hnat : nbr.card ≤ 65 ^ 6 := by exact_mod_cast hpack
      change nbr.card < Δcol
      dsimp [Δcol]; omega
    obtain ⟨col, hcol⟩ := exists_fin_coloring Q_net (k := Δcol) (by dsimp [Δcol]; norm_num) adj hdeg
      (fun x y h => ⟨by rw [dist_comm]; exact h.1, by rw [dist_comm]; exact h.2⟩)
    have hsum_part : ∑ p ∈ T, wp p = ∑ c : Fin Δcol, ∑ q ∈ Q_net.filter (fun q => col q = c), ∑ p ∈ T_of q, wp p := by
      have h1 : ∑ p ∈ T, wp p = ∑ q ∈ Q_net, ∑ p ∈ T_of q, wp p := by
        rw [← Finset.sum_biUnion hTof_disj]
        congr 1; ext p; simp only [Finset.mem_biUnion, T_of, Finset.mem_filter]
        constructor
        · intro hpT
          have hq := (Classical.choose_spec (hQnet_covT p hpT)).1
          exact ⟨assign p, by dsimp only [assign]; rw [dif_pos hpT]; exact hq, hpT, rfl⟩
        · rintro ⟨_, _, hpT, _⟩; exact hpT
      rw [h1]
      exact (Finset.sum_fiberwise_of_maps_to (s := Q_net) (t := Finset.univ) (g := col) (fun _ _ => Finset.mem_univ _)
        (fun q => ∑ p ∈ T_of q, wp p)).symm
    have hsum' : ENNReal.ofReal (((Finset.univ : Finset (Fin Δcol)).card : ℝ) *
        ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (16 * (Δcol : ℝ)))) ≤
        ∑ c : Fin Δcol, ∑ q ∈ Q_net.filter (fun q => col q = c), ∑ p ∈ T_of q, wp p := by
      rw [← hsum_part, Finset.card_univ, Fintype.card_fin]
      have heq : (Δcol : ℝ) * ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (16 * (Δcol : ℝ))) =
          (T.card : ℝ) * (δ ^ η * δ ^ 2) / 16 := aux_cancel _ _ hΔne
      rw [heq]; exact htotal_pl
    have hnn_c : 0 ≤ (T.card : ℝ) * (δ ^ η * δ ^ 2) / (16 * (Δcol : ℝ)) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Real.rpow_nonneg hδpos.le _) (sq_nonneg _)))
        (mul_nonneg (by norm_num) hΔpos.le)
    obtain ⟨c_win, _, hc_win⟩ := exists_ge_of_sum_ge_ennreal Finset.univ
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, by dsimp [Δcol]; norm_num⟩⟩)
      (fun c => ∑ q ∈ Q_net.filter (fun q => col q = c), ∑ p ∈ T_of q, wp p)
      hnn_c hsum'
    refine ⟨Q_net.filter (fun q => col q = c_win), Finset.filter_subset _ _, ?_, hc_win⟩
    intro q₁ h1 q₂ h2 hne
    have hcol_eq : col q₁ = col q₂ := (Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm
    have hnot_adj : ¬ adj q₁ q₂ := fun hadj =>
      hcol q₁ (Finset.filter_subset _ _ h1) q₂ (Finset.filter_subset _ _ h2) hne hadj hcol_eq
    dsimp [adj] at hnot_adj
    by_cases hd1 : ρ ≤ dist (q₁.1 : S) (q₂.1 : S)
    · exact Or.inl hd1
    · right; push Not at hd1; by_contra hd2; push Not at hd2; exact hnot_adj ⟨hd1, hd2⟩
  obtain ⟨Q₁, hQ₁_sub_net, hQ₁_sep, hc_win⟩ := hQ₁_ex
  let Δcol : ℕ := 65 ^ 6 + 1
  have hQ₁_sub_T : Q₁ ⊆ T := hQ₁_sub_net.trans (hQnet_sub.trans hQrep_sub)
  have hQ₁_card : (Q₁.card : ℝ) ≤ δ ^ (-σ) / r₀ ^ 2 := by
    have hle : (Q₁.card : ℝ) ≤ (Q_rep.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hQ₁_sub_net).trans (Finset.card_le_card hQnet_sub)
    exact hle.trans hQrep_card
  -- Upper bound on |T_of q| for q ∈ Q₁ by CWA
  have hTof_ub : ∀ q ∈ Q₁, ((T_of q).card : ℝ) ≤ δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) := by
    intro q hq
    obtain ⟨U, x₀, hpr⟩ := tb_subset_prism (show 0 < ρ / 4 by positivity) q
    have hin : ∀ p ∈ T_of q, tb δ p ⊆ prism U x₀ (1 + 2 * (ρ / 4)) (2 * (ρ / 4)) (2 * (ρ / 4)) :=
      fun p hp => (hTof_in q (hQ₁_sub_net hq) p hp).trans hpr
    have hw := hTwolff U x₀ (1 + 2 * (ρ / 4)) (2 * (ρ / 4)) (2 * (ρ / 4))
      (by positivity) (by positivity) (by positivity) (T_of q) (hTof_sub q) hin
    have hvol : (1 + 2 * (ρ / 4)) * (2 * (ρ / 4)) * (2 * (ρ / 4)) ≤ ρ ^ 2 := by nlinarith
    exact hw.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hvol (Real.rpow_nonneg hδpos.le _)) (Nat.cast_nonneg _))
  have hmass_q_ub : ∀ q ∈ Q₁,
      ∑ p ∈ T_of q, wp p ≤ ENNReal.ofReal (8 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) * δ ^ 2) := by
    intro q hq
    calc ∑ p ∈ T_of q, wp p
        ≤ ∑ _p ∈ T_of q, ENNReal.ofReal (8 * δ ^ 2) := Finset.sum_le_sum fun p _ => hwp_le p
      _ = ENNReal.ofReal (((T_of q).card : ℝ) * (8 * δ ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (8 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) * δ ^ 2) := by
            apply ENNReal.ofReal_le_ofReal
            have := mul_le_mul_of_nonneg_right (hTof_ub q hq) (by positivity : 0 ≤ 8 * δ ^ 2)
            linarith
  -- Step 4: Filter Q₁ by heavy M_low and sub-scale coverings U_j
  let M_low : ℝ := (T.card : ℝ) * δ ^ η / (640 * (Δcol : ℝ) * (δ ^ (-σ) / r₀ ^ 2))
  -- For each j ∈ Ioo 0 m₁, get U_j from FS at k_sub(j)
  have hsub_ex : ∀ j ∈ Finset.Ioo 0 m₁, ∃ U_j : Finset P,
      let r_j : ℝ := δ ^ (((m₂ * (L * m₁ + L * j * (N₀ - 1) + 1) : ℕ) : ℝ) / (m : ℝ))
      (U_j.card : ℝ) ≤ δ ^ (-σ) / r_j ^ 2 ∧ ∀ p ∈ T, ∃ u ∈ U_j, tb δ p ⊆ tb r_j u := by
    intro j hj
    rw [Finset.mem_Ioo] at hj
    have hk_mem : m₂ * (L * m₁ + L * j * (N₀ - 1) + 1) ∈ Finset.Ioo 0 m := by
      rw [Finset.mem_Ioo]
      constructor
      · positivity
      · dsimp [m]
        have h1 : L * m₁ + L * j * (N₀ - 1) + 1 < L * N₀ * m₁ := by
          have hjle : j + 1 ≤ m₁ := hj.2
          have hsub : N₀ = (N₀ - 1) + 1 := by omega
          have hstep : L * j * (N₀ - 1) + L * (N₀ - 1) ≤ L * m₁ * (N₀ - 1) := by
            have : j + 1 ≤ m₁ := hjle
            calc L * j * (N₀ - 1) + L * (N₀ - 1) = L * (j + 1) * (N₀ - 1) := by ring
              _ ≤ L * m₁ * (N₀ - 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
          have hge2 : 2 ≤ L * (N₀ - 1) := by
            have h1 : 1 ≤ N₀ - 1 := by omega
            calc 2 ≤ L := hL
              _ = L * 1 := (Nat.mul_one L).symm
              _ ≤ L * (N₀ - 1) := Nat.mul_le_mul_left L h1
          have hsplit : L * N₀ * m₁ = L * m₁ + L * m₁ * (N₀ - 1) := by
            calc L * N₀ * m₁ = L * ((N₀ - 1) + 1) * m₁ := by rw [← hsub]
              _ = L * m₁ + L * m₁ * (N₀ - 1) := by ring
          omega
        calc m₂ * (L * m₁ + L * j * (N₀ - 1) + 1)
            < m₂ * (L * N₀ * m₁) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
          _ = L * N₀ * m₁ * m₂ := by ring
    exact hfs _ hk_mem
  let U_of (j : ℕ) : Finset P := if h : j ∈ Finset.Ioo 0 m₁ then Classical.choose (hsub_ex j h) else ∅
  let r_sub (j : ℕ) : ℝ := δ ^ (((m₂ * (L * m₁ + L * j * (N₀ - 1) + 1) : ℕ) : ℝ) / (m : ℝ))
  let U_jq (j : ℕ) (q : P) : Finset P :=
    (U_of j).filter (fun u => ∃ p ∈ T_of q, tb δ p ⊆ tb (r_sub j) u)
  let B_sub (j : ℕ) : ℝ :=
    (64 * 8 * (Δcol : ℝ) * (m₁ : ℝ) * ((2 * 13 ^ 6 : ℕ) : ℝ)) * δ ^ (-2 * η - σ) * (ρ / r_sub j) ^ 2
  -- Overlap bound: each u ∈ U_of j belongs to U_jq j q for at most 2 * 13^6 values of q ∈ Q₁
  have hoverlap : ∀ j ∈ Finset.Ioo 0 m₁,
      ∑ q ∈ Q₁, ((U_jq j q).card : ℝ) ≤ ((2 * 13 ^ 6 : ℕ) : ℝ) * ((U_of j).card : ℝ) := by
    intro j hj
    have hrj_le : r_sub j ≤ ρ / 16 := (hsub_num j hj).1
    have hswap : ∑ q ∈ Q₁, (U_jq j q).card =
        ∑ u ∈ U_of j, (Q₁.filter fun q => ∃ p ∈ T_of q, tb δ p ⊆ tb (r_sub j) u).card := by
      simp only [U_jq, Finset.card_filter]
      exact Finset.sum_comm
    have hcast : ∑ q ∈ Q₁, ((U_jq j q).card : ℝ) =
        ∑ u ∈ U_of j, ((Q₁.filter fun q => ∃ p ∈ T_of q, tb δ p ⊆ tb (r_sub j) u).card : ℝ) := by
      exact_mod_cast hswap
    rw [hcast]
    calc ∑ u ∈ U_of j, ((Q₁.filter fun q => ∃ p ∈ T_of q, tb δ p ⊆ tb (r_sub j) u).card : ℝ)
        ≤ ∑ _u ∈ U_of j, ((2 * 13 ^ 6 : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun u _hu => ?_
            let A := Q₁.filter fun q => ∃ p ∈ T_of q, tb δ p ⊆ tb (r_sub j) u
            let A₁ := A.filter fun q => dist (q.1 : S) (u.1 : S) ≤ 3 * ρ ∧ dist q.2 u.2 ≤ 3 * ρ
            let A₂ := A.filter fun q => dist (q.1 : S) (-(u.1 : S)) ≤ 3 * ρ ∧ dist q.2 (u.2 + (u.1 : S)) ≤ 3 * ρ
            have hA_sub : A ⊆ A₁ ∪ A₂ := by
              intro q hq
              have hq1 : q ∈ Q₁ := (Finset.mem_filter.mp hq).1
              obtain ⟨p, hp, hpu⟩ := (Finset.mem_filter.mp hq).2
              have hpq : tb δ p ⊆ tb (ρ / 4) q := hTof_in q (hQ₁_sub_net hq1) p hp
              rcases tube_overlap_close hδpos.le hρpos hrj_le hpq hpu with h | h
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, h⟩)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, h⟩)
            have h1 := packing_bound_prod (r := ρ) (R := 3 * ρ) hρpos (by positivity)
              (u.1 : S) u.2 A₁
              (fun a ha b hb hne => hQ₁_sep a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
                b (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1 hne)
              (fun a ha => (Finset.mem_filter.mp ha).2)
            have h2 := packing_bound_prod (r := ρ) (R := 3 * ρ) hρpos (by positivity)
              (-(u.1 : S)) (u.2 + (u.1 : S)) A₂
              (fun a ha b hb hne => hQ₁_sep a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
                b (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1 hne)
              (fun a ha => (Finset.mem_filter.mp ha).2)
            have hval : (4 * (3 * ρ) / ρ + 1) ^ 6 = ((13 ^ 6 : ℕ) : ℝ) := by
              have : 4 * (3 * ρ) / ρ + 1 = 13 := by field_simp [hρpos.ne']; ring
              rw [this]; norm_num
            rw [hval] at h1 h2
            have hcard_u : (A.card : ℝ) ≤ (A₁.card : ℝ) + (A₂.card : ℝ) := by
              exact_mod_cast (Finset.card_le_card hA_sub).trans (Finset.card_union_le A₁ A₂)
            have h2_eq : ((2 * 13 ^ 6 : ℕ) : ℝ) = ((13 ^ 6 : ℕ) : ℝ) + ((13 ^ 6 : ℕ) : ℝ) := by
              push_cast; ring
            linarith
      _ = ((2 * 13 ^ 6 : ℕ) : ℝ) * ((U_of j).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
  let Q_light : Finset P := Q₁.filter (fun q => ((T_of q).card : ℝ) < M_low)
  let Q_bad (j : ℕ) : Finset P := Q₁.filter (fun q => B_sub j < ((U_jq j q).card : ℝ))
  let Q₂ : Finset P := Q₁.filter (fun q =>
    M_low ≤ ((T_of q).card : ℝ) ∧ ∀ j ∈ Finset.Ioo 0 m₁, ((U_jq j q).card : ℝ) ≤ B_sub j)
  have hQ₂_mem : ∀ q, q ∈ Q₂ ↔ q ∈ Q₁ ∧ (M_low ≤ ((T_of q).card : ℝ) ∧
      ∀ j ∈ Finset.Ioo 0 m₁, ((U_jq j q).card : ℝ) ≤ B_sub j) :=
    fun q => mem_filter_any _ Q₁ q
  -- Mass lost to Q_light ≤ 1/(80 * Δcol) * |T| δ^η δ^2
  have hlight_mass : ∑ q ∈ Q_light, ∑ p ∈ T_of q, wp p ≤
      ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (64 * (Δcol : ℝ))) := by
    calc ∑ q ∈ Q_light, ∑ p ∈ T_of q, wp p
        ≤ ∑ q ∈ Q_light, ENNReal.ofReal (((T_of q).card : ℝ) * (8 * δ ^ 2)) := by
            refine Finset.sum_le_sum fun q _ => ?_
            calc ∑ p ∈ T_of q, wp p
                ≤ ∑ _p ∈ T_of q, ENNReal.ofReal (8 * δ ^ 2) := Finset.sum_le_sum fun p _ => hwp_le p
              _ = ENNReal.ofReal (((T_of q).card : ℝ) * (8 * δ ^ 2)) := by
                    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
                      ENNReal.ofReal_natCast]
      _ ≤ ∑ _q ∈ Q_light, ENNReal.ofReal (M_low * (8 * δ ^ 2)) := by
            refine Finset.sum_le_sum fun q hq => ENNReal.ofReal_le_ofReal ?_
            exact mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hq).2.le (by positivity)
      _ = ENNReal.ofReal ((Q_light.card : ℝ) * (M_low * (8 * δ ^ 2))) := by
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (64 * (Δcol : ℝ))) := by
            apply ENNReal.ofReal_le_ofReal
            have hql : (Q_light.card : ℝ) ≤ δ ^ (-σ) / r₀ ^ 2 :=
              (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans hQ₁_card
            have hM : (δ ^ (-σ) / r₀ ^ 2) * (M_low * (8 * δ ^ 2)) =
                (T.card : ℝ) * (δ ^ η * δ ^ 2) / (80 * (Δcol : ℝ)) := by
              dsimp [M_low]
              have hne1 : δ ^ (-σ) / r₀ ^ 2 ≠ 0 := by positivity
              field_simp [hne1, hΔne]; ring
            have hMnn : 0 ≤ M_low * (8 * δ ^ 2) := by
              dsimp [M_low]
              exact mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hδpos.le _))
                (mul_nonneg (mul_nonneg (by norm_num) hΔpos.le) (div_nonneg (Real.rpow_nonneg hδpos.le _) (sq_nonneg _))))
                (mul_nonneg (by norm_num) (sq_nonneg _))
            have hle1 : (Q_light.card : ℝ) * (M_low * (8 * δ ^ 2)) ≤
                (δ ^ (-σ) / r₀ ^ 2) * (M_low * (8 * δ ^ 2)) :=
              mul_le_mul_of_nonneg_right hql hMnn
            have h80 : (T.card : ℝ) * (δ ^ η * δ ^ 2) / (80 * (Δcol : ℝ)) ≤
                (T.card : ℝ) * (δ ^ η * δ ^ 2) / (64 * (Δcol : ℝ)) :=
              div_le_div_of_nonneg_left
                (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Real.rpow_nonneg hδpos.le _) (sq_nonneg _)))
                (mul_pos (by norm_num) hΔpos) (by linarith)
            linarith
  -- Mass lost to Q_bad j for each j ∈ Ioo 0 m₁
  have hbad_mass : ∀ j ∈ Finset.Ioo 0 m₁,
      ∑ q ∈ Q_bad j, ∑ p ∈ T_of q, wp p ≤
        ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (64 * (Δcol : ℝ) * (m₁ : ℝ))) := by
    intro j hj
    have hUj_card : ((U_of j).card : ℝ) ≤ δ ^ (-σ) / (r_sub j) ^ 2 := by
      dsimp only [U_of]; rw [dif_pos hj]; exact (Classical.choose_spec (hsub_ex j hj)).1
    have hBpos : 0 < B_sub j := by
      dsimp [B_sub]; have : 0 < r_sub j := Real.rpow_pos_of_pos hδpos _; positivity
    have hQbad_card : ((Q_bad j).card : ℝ) ≤
        ((2 * 13 ^ 6 : ℕ) : ℝ) * (δ ^ (-σ) / (r_sub j) ^ 2) / B_sub j := by
      rw [le_div_iff₀ hBpos]
      calc ((Q_bad j).card : ℝ) * B_sub j
          = ∑ _q ∈ Q_bad j, B_sub j := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ q ∈ Q_bad j, ((U_jq j q).card : ℝ) :=
              Finset.sum_le_sum fun q hq => (Finset.mem_filter.mp hq).2.le
        _ ≤ ∑ q ∈ Q₁, ((U_jq j q).card : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
        _ ≤ ((2 * 13 ^ 6 : ℕ) : ℝ) * ((U_of j).card : ℝ) := hoverlap j hj
        _ ≤ ((2 * 13 ^ 6 : ℕ) : ℝ) * (δ ^ (-σ) / (r_sub j) ^ 2) :=
              mul_le_mul_of_nonneg_left hUj_card (Nat.cast_nonneg _)
    calc ∑ q ∈ Q_bad j, ∑ p ∈ T_of q, wp p
        ≤ ∑ _q ∈ Q_bad j, ENNReal.ofReal (8 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) * δ ^ 2) :=
            Finset.sum_le_sum fun q hq => hmass_q_ub q (Finset.mem_filter.mp hq).1
      _ = ENNReal.ofReal (((Q_bad j).card : ℝ) * (8 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) * δ ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (64 * (Δcol : ℝ) * (m₁ : ℝ))) := by
            apply ENNReal.ofReal_le_ofReal
            have hnn_ub : 0 ≤ 8 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) * δ ^ 2 :=
              mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hδpos.le _))
                (sq_nonneg _)) (Nat.cast_nonneg _)) (sq_nonneg _)
            have hmul := mul_le_mul_of_nonneg_right hQbad_card hnn_ub
            have heq : ((2 * 13 ^ 6 : ℕ) : ℝ) * (δ ^ (-σ) / (r_sub j) ^ 2) / B_sub j *
                (8 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) * δ ^ 2) =
                (T.card : ℝ) * (δ ^ η * δ ^ 2) / (64 * (Δcol : ℝ) * (m₁ : ℝ)) := by
              dsimp [B_sub]
              have hrj_pos : 0 < r_sub j := Real.rpow_pos_of_pos hδpos _
              have hsplit : δ ^ (-2 * η - σ) = δ ^ (-η) * δ ^ (-η) * δ ^ (-σ) := by
                rw [← Real.rpow_add hδpos, ← Real.rpow_add hδpos]; congr 1; ring
              have hinv : δ ^ (-η) = (δ ^ η)⁻¹ := Real.rpow_neg hδpos.le η
              rw [hsplit, div_pow]
              have hne_c : ((2 * 13 ^ 6 : ℕ) : ℝ) ≠ 0 := hC13pos.ne'
              have hne_m : (m₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have hne_s : δ ^ (-σ) ≠ 0 := (Real.rpow_pos_of_pos hδpos _).ne'
              have hne_p : δ ^ η ≠ 0 := (Real.rpow_pos_of_pos hδpos _).ne'
              rw [hinv]
              field_simp [hrj_pos.ne', hρpos.ne', hne_c, hΔne, hne_m, hne_s, hne_p]
            linarith
  -- Conclude Q₂ retains at least 1/2 of Q₁ mass = 1/(32 * Δcol) * |T| δ^η δ^2
  have hQ₂_mass : ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (32 * (Δcol : ℝ))) ≤
      ∑ q ∈ Q₂, ∑ p ∈ T_of q, wp p := by
    have hcov : Q₁ ⊆ Q₂ ∪ (Q_light ∪ (Finset.Ioo 0 m₁).biUnion Q_bad) := by
      intro q hq
      by_cases h1 : M_low ≤ ((T_of q).card : ℝ)
      · by_cases h2 : ∀ j ∈ Finset.Ioo 0 m₁, ((U_jq j q).card : ℝ) ≤ B_sub j
        · exact Finset.mem_union_left _ ((hQ₂_mem q).mpr ⟨hq, h1, h2⟩)
        · push Not at h2
          rcases h2 with ⟨j, hj, hlt⟩
          exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨hq, hlt⟩⟩))
      · push Not at h1
        exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, h1⟩))
    have hsum_le : ∑ q ∈ Q₁, ∑ p ∈ T_of q, wp p ≤
        (∑ q ∈ Q₂, ∑ p ∈ T_of q, wp p) +
        (∑ q ∈ Q_light, ∑ p ∈ T_of q, wp p) +
        ∑ j ∈ Finset.Ioo 0 m₁, ∑ q ∈ Q_bad j, ∑ p ∈ T_of q, wp p := by
      calc ∑ q ∈ Q₁, ∑ p ∈ T_of q, wp p
          ≤ ∑ q ∈ Q₂ ∪ (Q_light ∪ (Finset.Ioo 0 m₁).biUnion Q_bad), ∑ p ∈ T_of q, wp p :=
              Finset.sum_le_sum_of_subset hcov
        _ ≤ (∑ q ∈ Q₂, ∑ p ∈ T_of q, wp p) +
            ∑ q ∈ Q_light ∪ (Finset.Ioo 0 m₁).biUnion Q_bad, ∑ p ∈ T_of q, wp p :=
              sum_union_le_ennreal _ _ _
        _ ≤ (∑ q ∈ Q₂, ∑ p ∈ T_of q, wp p) +
            ((∑ q ∈ Q_light, ∑ p ∈ T_of q, wp p) +
            ∑ q ∈ (Finset.Ioo 0 m₁).biUnion Q_bad, ∑ p ∈ T_of q, wp p) :=
              add_le_add le_rfl (sum_union_le_ennreal _ _ _)
        _ ≤ (∑ q ∈ Q₂, ∑ p ∈ T_of q, wp p) +
            (∑ q ∈ Q_light, ∑ p ∈ T_of q, wp p) +
            ∑ j ∈ Finset.Ioo 0 m₁, ∑ q ∈ Q_bad j, ∑ p ∈ T_of q, wp p := by
              rw [add_assoc]
              exact add_le_add le_rfl (add_le_add le_rfl (sum_biUnion_le_ennreal _ _ _))
    have hbad_sum : ∑ j ∈ Finset.Ioo 0 m₁, ∑ q ∈ Q_bad j, ∑ p ∈ T_of q, wp p ≤
        ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (64 * (Δcol : ℝ))) := by
      calc ∑ j ∈ Finset.Ioo 0 m₁, ∑ q ∈ Q_bad j, ∑ p ∈ T_of q, wp p
          ≤ ∑ _j ∈ Finset.Ioo 0 m₁,
              ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (64 * (Δcol : ℝ) * (m₁ : ℝ))) :=
              Finset.sum_le_sum fun j hj => hbad_mass j hj
        _ = ENNReal.ofReal (((Finset.Ioo 0 m₁).card : ℝ) *
              ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (64 * (Δcol : ℝ) * (m₁ : ℝ)))) := by
              rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
                ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (64 * (Δcol : ℝ))) := by
              apply ENNReal.ofReal_le_ofReal
              have hcard_ioo : ((Finset.Ioo 0 m₁).card : ℝ) ≤ (m₁ : ℝ) := by
                rw [Nat.card_Ioo]; exact_mod_cast Nat.sub_le m₁ 1
              have hnn : 0 ≤ (T.card : ℝ) * (δ ^ η * δ ^ 2) / (64 * (Δcol : ℝ) * (m₁ : ℝ)) :=
                div_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Real.rpow_nonneg hδpos.le _) (sq_nonneg _)))
                  (mul_nonneg (mul_nonneg (by norm_num) hΔpos.le) (Nat.cast_nonneg _))
              have hle := mul_le_mul_of_nonneg_right hcard_ioo hnn
              have heq : (m₁ : ℝ) * ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (64 * (Δcol : ℝ) * (m₁ : ℝ))) =
                  (T.card : ℝ) * (δ ^ η * δ ^ 2) / (64 * (Δcol : ℝ)) := by
                have hmne : (m₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                field_simp [hmne]
              linarith
    -- Now: ofReal(A/16) ≤ mass(Q₂) + ofReal(A/64) + ofReal(A/64) = mass(Q₂) + ofReal(A/32)
    have hcomb : ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (16 * (Δcol : ℝ))) ≤
        (∑ q ∈ Q₂, ∑ p ∈ T_of q, wp p) +
        ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (32 * (Δcol : ℝ))) := by
      have hadd32 : ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (64 * (Δcol : ℝ))) +
          ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (64 * (Δcol : ℝ))) =
          ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (32 * (Δcol : ℝ))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
      calc ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (16 * (Δcol : ℝ)))
          ≤ ∑ q ∈ Q₁, ∑ p ∈ T_of q, wp p := hc_win
        _ ≤ (∑ q ∈ Q₂, ∑ p ∈ T_of q, wp p) +
            ((∑ q ∈ Q_light, ∑ p ∈ T_of q, wp p) +
            ∑ j ∈ Finset.Ioo 0 m₁, ∑ q ∈ Q_bad j, ∑ p ∈ T_of q, wp p) := by
              rw [← add_assoc]; exact hsum_le
        _ ≤ (∑ q ∈ Q₂, ∑ p ∈ T_of q, wp p) +
            (ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (64 * (Δcol : ℝ))) +
            ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (64 * (Δcol : ℝ)))) :=
              add_le_add le_rfl (add_le_add hlight_mass hbad_sum)
        _ = (∑ q ∈ Q₂, ∑ p ∈ T_of q, wp p) +
            ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (32 * (Δcol : ℝ))) := by rw [hadd32]
    have hsplit16 : ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (16 * (Δcol : ℝ))) =
        ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (32 * (Δcol : ℝ))) +
        ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (32 * (Δcol : ℝ))) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    rw [hsplit16] at hcomb
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hcomb
  -- Step 5: Assemble all outputs
  have hQ₂_sub_Q₁ : Q₂ ⊆ Q₁ := fun q hq => ((hQ₂_mem q).mp hq).1
  have hQ₂_ne_Tof : ∀ q ∈ Q₂, (T_of q).Nonempty := by
    intro q hq
    have hge := ((hQ₂_mem q).mp hq).2.1
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hge
    have hpos : 0 < M_low := by
      dsimp [M_low]
      have : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hTne.card_pos
      positivity
    linarith
  refine ⟨n, Q₂, T_of, hn_meas, hQ₂_sub_Q₁.trans hQ₁_sub_T,
    fun q₁ h1 q₂ h2 hne => hQ₁_sep q₁ (hQ₂_sub_Q₁ h1) q₂ (hQ₂_sub_Q₁ h2) hne,
    (Nat.cast_le.mpr (Finset.card_le_card hQ₂_sub_Q₁)).trans hQ₁_card,
    fun q _ => hTof_sub q,
    hTof_disj.subset (hQ₂_sub_Q₁.trans hQ₁_sub_net),
    fun q hq p hp => hTof_in q (hQ₁_sub_net (hQ₂_sub_Q₁ hq)) p hp,
    fun q hq => ((hQ₂_mem q).mp hq).2.1, ?_, ?_, ?_⟩
  · -- Sub-scale coverings for Q₂
    intro q hq j hj
    refine ⟨r_sub j, U_jq j q, Real.rpow_pos_of_pos hδpos _, (hsub_num j hj).1,
      (hsub_num j hj).2.1, (((hQ₂_mem q).mp hq).2.2 j hj).trans (hsub_num j hj).2.2, ?_⟩
    intro p hp
    have hpT : p ∈ T := hTof_sub q hp
    have hcov : ∀ p ∈ T, ∃ u ∈ U_of j, tb δ p ⊆ tb (r_sub j) u := by
      dsimp only [U_of]; rw [dif_pos hj]; exact (Classical.choose_spec (hsub_ex j hj)).2
    obtain ⟨u, hu, hpu⟩ := hcov p hpT
    exact ⟨u, Finset.mem_filter.mpr ⟨hu, p, hp, hpu⟩, hpu⟩
  · -- FS m₂ σ₂ ρ Q₂
    intro j hj
    rw [Finset.mem_Ioo] at hj
    have hk_mem : m₁ * (L * j + 1) ∈ Finset.Ioo 0 m := by
      rw [Finset.mem_Ioo]
      refine ⟨by positivity, ?_⟩
      dsimp [m]
      have h1 : L * j + 1 < L * N₀ * m₂ := by
        have e1 : L * (j + 1) ≤ L * m₂ := Nat.mul_le_mul_left L hj.2
        have e2 : L * m₂ * 1 ≤ L * m₂ * N₀ := Nat.mul_le_mul_left _ (by omega)
        have e3 : L * m₂ * N₀ = L * N₀ * m₂ := by ring
        have e4 : L * (j + 1) = L * j + L := by ring
        omega
      calc m₁ * (L * j + 1) < m₁ * (L * N₀ * m₂) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
        _ = L * N₀ * m₁ * m₂ := by ring
    obtain ⟨Q_s, hQs_card, hQs_cov⟩ := hfs _ hk_mem
    obtain ⟨h4r, hrad, hcard⟩ := hsup2_num j (Finset.mem_Ioo.mpr hj)
    refine ⟨Q_s, hQs_card.trans hcard, ?_⟩
    intro q hq
    obtain ⟨p, hp⟩ := hQ₂_ne_Tof q hq
    obtain ⟨u, hu, hpu⟩ := hQs_cov p (hTof_sub q hp)
    refine ⟨u, hu, ?_⟩
    have hsup := tube_sup_contain hδpos.le hρpos hρle h4r
      (hTof_in q (hQ₁_sub_net (hQ₂_sub_Q₁ hq)) p hp) hpu
    intro x hx
    rcases hsup hx with ⟨t, ht, hd⟩
    exact ⟨t, ht, hd.trans hrad⟩
  · -- Final plany mass equality
    refine hQ₂_mass.trans ?_
    refine Finset.sum_le_sum fun q _ => ?_
    rw [lintegral_finsetSum (T_of q) (fun p _ => hmeas_term p)]

end OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2

set_option maxHeartbeats 4000000 in
theorem result : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
  open OMA.S_mo_379489 OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
    OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2 in
  intro m₁ m₂ N₀ L hm₁ hm₂ hN₀ hL σ σ₁ σ₂ η hσ hσ₁ hσ₂ hη hgap1 hgap2
  classical
  have hm₁p : (0 : ℝ) < (m₁ : ℝ) := by positivity
  have hm₂p : (0 : ℝ) < (m₂ : ℝ) := by positivity
  have hN₀p : (0 : ℝ) < (N₀ : ℝ) := by positivity
  have hLp : (0 : ℝ) < (L : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < ((L * N₀ * m₁ * m₂ : ℕ) : ℝ) := by positivity
  -- Thresholds via thr_rpow_le_one and exists_rpow_le_one_finset
  obtain ⟨δ_ρ, hδ_ρp, _, hδ_ρ⟩ := thr_rpow_le_one (K := 4) (α := 1 / (N₀ : ℝ)) (by norm_num) (by positivity)
  obtain ⟨δ_δ', hδ_δ'p, _, hδ_δ'⟩ := thr_rpow_le_one (K := 1 / 2) (α := 1 - 1 / (N₀ : ℝ)) (by norm_num) (by
    have hN5 : (1 : ℝ) / (N₀ : ℝ) ≤ 1 / 5 := by
      rw [div_le_div_iff₀ hN₀p (by norm_num)]; simp only [one_mul]; exact_mod_cast hN₀
    linarith)
  obtain ⟨δ_r0, hδ_r0p, _, hδ_r0⟩ := thr_rpow_le_one (K := 192) (α := 1 / ((L : ℝ) * N₀)) (by norm_num) (by positivity)
  obtain ⟨δ_2r0, hδ_2r0p, _, hδ_2r0⟩ := thr_rpow_le_one (K := 1 / 2)
    (α := 1 - ((L : ℝ) + 1) / ((L : ℝ) * N₀)) (by norm_num) (by
      have h1 : ((L : ℝ) + 1) / ((L : ℝ) * N₀) < 1 := by
        rw [div_lt_one (by positivity)]
        have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
        have hN5 : (5 : ℝ) ≤ N₀ := by exact_mod_cast hN₀
        nlinarith
      linarith)
  -- Sub-scale thresholds for j ∈ Ioo 0 m₁
  let s1 := Finset.Ioo 0 m₁
  obtain ⟨δ_sub1, hδ_sub1p, _, hδ_sub1⟩ := exists_rpow_le_one_finset s1
    (K := fun _ => 16)
    (α := fun j => ((j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ)) + 1 / ((L : ℝ) * N₀ * m₁))
    (fun _ _ => by norm_num) (fun j hj => by
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Ioo.mp hj).1
      have hN5 : (1 : ℝ) / (N₀ : ℝ) ≤ 1 / 5 := by
        rw [div_le_div_iff₀ hN₀p (by norm_num)]; simp only [one_mul]; exact_mod_cast hN₀
      have hsub : 0 < 1 - 1 / (N₀ : ℝ) := by linarith
      have : 0 < ((j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ)) := by positivity
      positivity)
  obtain ⟨δ_sub2a, hδ_sub2ap, _, hδ_sub2a⟩ := exists_rpow_le_one_finset s1
    (K := fun _ => 2)
    (α := fun j => (1 - (j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ)))
    (fun _ _ => by norm_num) (fun j hj => by
      have hjlt : (j : ℝ) < (m₁ : ℝ) := by exact_mod_cast (Finset.mem_Ioo.mp hj).2
      have h1 : 0 < 1 - (j : ℝ) / (m₁ : ℝ) := by rw [sub_pos, div_lt_one hm₁p]; exact hjlt
      have hN5 : (1 : ℝ) / (N₀ : ℝ) ≤ 1 / 5 := by
        rw [div_le_div_iff₀ hN₀p (by norm_num)]; simp only [one_mul]; exact_mod_cast hN₀
      have h2 : 0 < 1 - 1 / (N₀ : ℝ) := by linarith
      exact mul_pos h1 h2)
  obtain ⟨δ_sub2b, hδ_sub2bp, _, hδ_sub2b⟩ := exists_rpow_le_one_finset s1
    (K := fun _ => 150)
    (α := fun _ => 1 / ((L : ℝ) * N₀ * m₁))
    (fun _ _ => by norm_num) (fun _ _ => by positivity)
  let Ksub : ℝ := 64 * 8 * ((65 ^ 6 + 1 : ℕ) : ℝ) * (m₁ : ℝ) * ((2 * 13 ^ 6 : ℕ) : ℝ)
  obtain ⟨δ_sub3, hδ_sub3p, _, hδ_sub3⟩ := thr_rpow_le_one (K := Ksub)
    (α := σ₁ * (1 - 1 / (N₀ : ℝ)) - (2 * η + σ + 2 / ((L : ℝ) * N₀ * m₁)))
    (by dsimp [Ksub]; positivity) (by linarith)
  -- Super-scale thresholds for j ∈ Ioo 0 m₂
  let s2 := Finset.Ioo 0 m₂
  obtain ⟨δ_sup2a, hδ_sup2ap, _, hδ_sup2a⟩ := exists_rpow_le_one_finset s2
    (K := fun _ => 10)
    (α := fun j => (1 - (j : ℝ) / (m₂ : ℝ)) / (N₀ : ℝ))
    (fun _ _ => by norm_num) (fun j hj => by
      have hjlt : (j : ℝ) < (m₂ : ℝ) := by exact_mod_cast (Finset.mem_Ioo.mp hj).2
      have h1 : 0 < 1 - (j : ℝ) / (m₂ : ℝ) := by rw [sub_pos, div_lt_one hm₂p]; exact hjlt
      positivity)
  obtain ⟨δ_sup2b, hδ_sup2bp, _, hδ_sup2b⟩ := exists_rpow_le_one_finset s2
    (K := fun _ => 30)
    (α := fun _ => 1 / ((L : ℝ) * N₀ * m₂))
    (fun _ _ => by norm_num) (fun _ _ => by positivity)
  obtain ⟨δ_sup2c, hδ_sup2cp, _, hδ_sup2c⟩ := exists_rpow_le_one_finset s2
    (K := fun _ => 5)
    (α := fun j => ((j : ℝ) / (m₂ : ℝ)) / (N₀ : ℝ) + 1 / ((L : ℝ) * N₀ * m₂))
    (fun _ _ => by norm_num) (fun j hj => by
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Ioo.mp hj).1
      positivity)
  obtain ⟨δ_sup2d, hδ_sup2dp, _, hδ_sup2d⟩ := thr_rpow_le_one (K := 1)
    (α := σ₂ / (N₀ : ℝ) - (σ + 2 / ((L : ℝ) * N₀ * m₂)))
    one_pos (by
      have h1 : σ + 2 / ((L : ℝ) * N₀ * m₂) < σ₂ / (N₀ : ℝ) := by
        rw [lt_div_iff₀ hN₀p]; linarith
      linarith)
  let δA := min (min (1 / 2 : ℝ) δ_ρ) (min δ_δ' (min δ_r0 δ_2r0))
  let δB := min (min δ_sub1 δ_sub2a) (min δ_sub2b δ_sub3)
  let δC := min (min δ_sup2a δ_sup2b) (min δ_sup2c δ_sup2d)
  let δ₀ := min (min δA δB) δC
  have hδ₀_pos : 0 < δ₀ := by
    dsimp [δ₀, δA, δB, δC]
    exact lt_min (lt_min (lt_min (lt_min (by norm_num) hδ_ρp) (lt_min hδ_δ'p (lt_min hδ_r0p hδ_2r0p)))
      (lt_min (lt_min hδ_sub1p hδ_sub2ap) (lt_min hδ_sub2bp hδ_sub3p)))
      (lt_min (lt_min hδ_sup2ap hδ_sup2bp) (lt_min hδ_sup2cp hδ_sup2dp))
  refine ⟨δ₀, hδ₀_pos, ?_⟩
  intro δ hδpos hδle
  dsimp only
  intro T V hnc hfs hpl
  have hδA : δ ≤ δA := (hδle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδB : δ ≤ δB := (hδle.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδC : δ ≤ δC := hδle.trans (min_le_right _ _)
  have hδhalf : δ ≤ 1 / 2 := (hδA.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hρpos : 0 < δ ^ ((1 : ℝ) / (N₀ : ℝ)) := Real.rpow_pos_of_pos hδpos _
  have hρle : δ ^ ((1 : ℝ) / (N₀ : ℝ)) ≤ 1 / 4 := by
    have h := hδ_ρ δ hδpos ((hδA.trans (min_le_left _ _)).trans (min_le_right _ _))
    linarith
  have hδ'eq : δ / (4 * δ ^ ((1 : ℝ) / (N₀ : ℝ))) = (1 / 4) * δ ^ (1 - 1 / (N₀ : ℝ)) := by
    rw [Real.rpow_sub hδpos, Real.rpow_one]; ring
  have hδ'le : δ / (4 * δ ^ ((1 : ℝ) / (N₀ : ℝ))) ≤ 1 / 2 := by
    rw [hδ'eq]
    have h := hδ_δ' δ hδpos ((hδA.trans (min_le_right _ _)).trans (min_le_left _ _))
    linarith
  have hexp0 : (((L + 1) * m₁ * m₂ : ℕ) : ℝ) / ((L * N₀ * m₁ * m₂ : ℕ) : ℝ) =
      ((L : ℝ) + 1) / ((L : ℝ) * N₀) := by
    push_cast; field_simp [hLp.ne', hN₀p.ne', hm₁p.ne', hm₂p.ne']
  have hr0_eq : δ ^ ((((L + 1) * m₁ * m₂ : ℕ) : ℝ) / ((L * N₀ * m₁ * m₂ : ℕ) : ℝ)) =
      δ ^ ((1 : ℝ) / (N₀ : ℝ)) * δ ^ (1 / ((L : ℝ) * N₀)) := by
    rw [← Real.rpow_add hδpos]; congr 1
    push_cast; field_simp [hLp.ne', hN₀p.ne', hm₁p.ne', hm₂p.ne']
  have hr0_le : 24 * δ ^ ((((L + 1) * m₁ * m₂ : ℕ) : ℝ) / ((L * N₀ * m₁ * m₂ : ℕ) : ℝ)) ≤
      δ ^ ((1 : ℝ) / (N₀ : ℝ)) / 8 := by
    rw [hr0_eq]
    have h := hδ_r0 δ hδpos (((hδA.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _))
    have h1 : δ ^ (1 / ((L : ℝ) * N₀)) ≤ 1 / 192 := by linarith
    calc 24 * (δ ^ ((1 : ℝ) / (N₀ : ℝ)) * δ ^ (1 / ((L : ℝ) * N₀)))
        ≤ 24 * (δ ^ ((1 : ℝ) / (N₀ : ℝ)) * (1 / 192)) := by
            gcongr
      _ = δ ^ ((1 : ℝ) / (N₀ : ℝ)) / 8 := by ring
  have hδ_le_2r0 : δ ≤ 2 * δ ^ ((((L + 1) * m₁ * m₂ : ℕ) : ℝ) / ((L * N₀ * m₁ * m₂ : ℕ) : ℝ)) := by
    have h := hδ_2r0 δ hδpos (((hδA.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _))
    rw [hexp0]
    have hsplit : δ = δ ^ (1 - ((L : ℝ) + 1) / ((L : ℝ) * N₀)) * δ ^ (((L : ℝ) + 1) / ((L : ℝ) * N₀)) := by
      rw [← Real.rpow_add hδpos, sub_add_cancel, Real.rpow_one]
    have hpos : 0 < δ ^ (((L : ℝ) + 1) / ((L : ℝ) * N₀)) := Real.rpow_pos_of_pos hδpos _
    have h1 : δ ^ (1 - ((L : ℝ) + 1) / ((L : ℝ) * N₀)) ≤ 2 := by linarith
    exact hsplit.le.trans (mul_le_mul_of_nonneg_right h1 hpos.le)
  have hcore := extract_Q2_core hm₁ hm₂ hN₀ hL hσ hσ₁ hσ₂ hη hδpos hδhalf hρle hδ'le hr0_le hδ_le_2r0
    (by
    -- Sub-scale numerical bounds
    intro j hj
    dsimp only
    let ρ := δ ^ ((1 : ℝ) / (N₀ : ℝ))
    have hρpos1 : 0 < ρ := hρpos
    let δ' := δ / (4 * ρ)
    let r_j := δ ^ (((m₂ * (L * m₁ + L * j * (N₀ - 1) + 1) : ℕ) : ℝ) / ((L * N₀ * m₁ * m₂ : ℕ) : ℝ))
    have hrj_eq : r_j = ρ * δ ^ (((j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ)) + 1 / ((L : ℝ) * N₀ * m₁)) := by
      dsimp [r_j, ρ]; rw [← Real.rpow_add hδpos]; congr 1
      have hN1 : ((N₀ - 1 : ℕ) : ℝ) = (N₀ : ℝ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ N₀ by omega), Nat.cast_one]
      push_cast; rw [hN1]; field_simp [hLp.ne', hN₀p.ne', hm₁p.ne', hm₂p.ne'] <;> ring
    have hδ'_pow : δ' ^ ((j : ℝ) / (m₁ : ℝ)) =
        (1 / 4 : ℝ) ^ ((j : ℝ) / (m₁ : ℝ)) * δ ^ (((j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ))) := by
      have : δ' = (1 / 4) * δ ^ (1 - 1 / (N₀ : ℝ)) := hδ'eq
      rw [this, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hδpos.le _),
        ← Real.rpow_mul hδpos.le]; congr 2; ring
    have h14_ge : (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) ^ ((j : ℝ) / (m₁ : ℝ)) := by
      have hjle : (j : ℝ) / (m₁ : ℝ) ≤ 1 := (div_le_one hm₁p).mpr (by exact_mod_cast (Finset.mem_Ioo.mp hj).2.le)
      calc (1 / 4 : ℝ) = (1 / 4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 / 4 : ℝ) ^ ((j : ℝ) / (m₁ : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hjle
    have h14_le : (1 / 4 : ℝ) ^ ((j : ℝ) / (m₁ : ℝ)) ≤ 1 := by
      have hjnn : 0 ≤ (j : ℝ) / (m₁ : ℝ) := by positivity
      calc (1 / 4 : ℝ) ^ ((j : ℝ) / (m₁ : ℝ)) ≤ (1 / 4 : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hjnn
        _ = 1 := Real.rpow_zero _
    refine ⟨?_, ?_, ?_⟩
    · have h := hδ_sub1 δ hδpos ((hδB.trans (min_le_left _ _)).trans (min_le_left _ _)) j hj
      have h1 : δ ^ (((j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ)) + 1 / ((L : ℝ) * N₀ * m₁)) ≤ 1 / 16 := by linarith
      change r_j ≤ ρ / 16
      rw [hrj_eq]
      calc ρ * δ ^ (((j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ)) + 1 / ((L : ℝ) * N₀ * m₁))
          ≤ ρ * (1 / 16) := mul_le_mul_of_nonneg_left h1 hρpos.le
        _ = ρ / 16 := by ring
    · have ha := hδ_sub2a δ hδpos ((hδB.trans (min_le_left _ _)).trans (min_le_right _ _)) j hj
      have hb := hδ_sub2b δ hδpos ((hδB.trans (min_le_right _ _)).trans (min_le_left _ _)) j hj
      have hpart1 : δ' ≤ (1 / 2) * δ' ^ ((j : ℝ) / (m₁ : ℝ)) := by
        rw [hδ'_pow, show δ' = (1 / 4) * δ ^ (1 - 1 / (N₀ : ℝ)) from hδ'eq]
        have hsplit : δ ^ (1 - 1 / (N₀ : ℝ)) =
            δ ^ ((1 - (j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ))) *
            δ ^ (((j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ))) := by
          rw [← Real.rpow_add hδpos]; congr 1; ring
        rw [hsplit]
        have hp1 : 0 < δ ^ (((j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ))) := Real.rpow_pos_of_pos hδpos _
        have hstep : (1 / 4) * δ ^ ((1 - (j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ))) ≤
            (1 / 2) * (1 / 4 : ℝ) ^ ((j : ℝ) / (m₁ : ℝ)) := by linarith
        calc (1 / 4) * (δ ^ ((1 - (j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ))) *
              δ ^ (((j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ))))
            = ((1 / 4) * δ ^ ((1 - (j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ)))) *
              δ ^ (((j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ))) := by ring
          _ ≤ ((1 / 2) * (1 / 4 : ℝ) ^ ((j : ℝ) / (m₁ : ℝ))) *
              δ ^ (((j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ))) :=
              mul_le_mul_of_nonneg_right hstep hp1.le
          _ = (1 / 2) * ((1 / 4 : ℝ) ^ ((j : ℝ) / (m₁ : ℝ)) *
              δ ^ (((j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ)))) := by ring
      have hpart2 : 75 * r_j / (4 * ρ) ≤ (1 / 2) * δ' ^ ((j : ℝ) / (m₁ : ℝ)) := by
        rw [hrj_eq, hδ'_pow, Real.rpow_add hδpos]
        have hcancel : 75 * (ρ * (δ ^ (((j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ))) *
            δ ^ (1 / ((L : ℝ) * N₀ * m₁)))) / (4 * ρ) =
            (75 / 4 * δ ^ (1 / ((L : ℝ) * N₀ * m₁))) *
            δ ^ (((j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ))) := by
          field_simp [hρpos1.ne']
        rw [hcancel]
        have hp1 : 0 < δ ^ (((j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ))) := Real.rpow_pos_of_pos hδpos _
        have hstep : 75 / 4 * δ ^ (1 / ((L : ℝ) * N₀ * m₁)) ≤
            (1 / 2) * (1 / 4 : ℝ) ^ ((j : ℝ) / (m₁ : ℝ)) := by linarith
        calc (75 / 4 * δ ^ (1 / ((L : ℝ) * N₀ * m₁))) *
              δ ^ (((j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ)))
            ≤ ((1 / 2) * (1 / 4 : ℝ) ^ ((j : ℝ) / (m₁ : ℝ))) *
              δ ^ (((j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ))) :=
              mul_le_mul_of_nonneg_right hstep hp1.le
          _ = (1 / 2) * ((1 / 4 : ℝ) ^ ((j : ℝ) / (m₁ : ℝ)) *
              δ ^ (((j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ)))) := by ring
      linarith
    · have hc := hδ_sub3 δ hδpos ((hδB.trans (min_le_right _ _)).trans (min_le_right _ _))
      have hδ'p_pos : 0 < (δ' ^ ((j : ℝ) / (m₁ : ℝ))) ^ 2 := by
        have : 0 < δ' := by dsimp [δ']; positivity
        positivity
      rw [le_div_iff₀ hδ'p_pos]
      have hprod_eq : (ρ / r_j) ^ 2 * (δ' ^ ((j : ℝ) / (m₁ : ℝ))) ^ 2 =
          ((1 / 4 : ℝ) ^ ((j : ℝ) / (m₁ : ℝ))) ^ 2 * δ ^ (-(2 / ((L : ℝ) * N₀ * m₁))) := by
        rw [hrj_eq, hδ'_pow, Real.rpow_add hδpos]
        have hne1 : δ ^ (((j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ))) ≠ 0 :=
          (Real.rpow_pos_of_pos hδpos _).ne'
        have hne2 : δ ^ (1 / ((L : ℝ) * N₀ * m₁)) ≠ 0 := (Real.rpow_pos_of_pos hδpos _).ne'
        have hsq : (δ ^ (1 / ((L : ℝ) * N₀ * m₁))) ^ 2 = δ ^ (2 / ((L : ℝ) * N₀ * m₁)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hδpos.le]; congr 1; push_cast; ring
        rw [Real.rpow_neg hδpos.le, ← hsq]
        field_simp [hρpos1.ne', hne1, hne2]
      have hδ'_neg : δ ^ (-σ₁ * (1 - 1 / (N₀ : ℝ))) ≤ δ' ^ (-σ₁) := by
        have : δ' = (1 / 4) * δ ^ (1 - 1 / (N₀ : ℝ)) := hδ'eq
        rw [this, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hδpos.le _),
          ← Real.rpow_mul hδpos.le]
        have h14_ge1 : (1 : ℝ) ≤ (1 / 4 : ℝ) ^ (-σ₁) := by
          calc (1 : ℝ) = (1 / 4 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
            _ ≤ (1 / 4 : ℝ) ^ (-σ₁) :=
                Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
        have hcomm : (1 - 1 / (N₀ : ℝ)) * -σ₁ = -σ₁ * (1 - 1 / (N₀ : ℝ)) := by ring
        rw [hcomm]
        calc δ ^ (-σ₁ * (1 - 1 / (N₀ : ℝ))) = 1 * δ ^ (-σ₁ * (1 - 1 / (N₀ : ℝ))) := (one_mul _).symm
          _ ≤ (1 / 4 : ℝ) ^ (-σ₁) * δ ^ (-σ₁ * (1 - 1 / (N₀ : ℝ))) :=
              mul_le_mul_of_nonneg_right h14_ge1 (Real.rpow_nonneg hδpos.le _)
      have h14sq : ((1 / 4 : ℝ) ^ ((j : ℝ) / (m₁ : ℝ))) ^ 2 ≤ 1 := by
        have h0 : 0 ≤ (1 / 4 : ℝ) ^ ((j : ℝ) / (m₁ : ℝ)) := Real.rpow_nonneg (by norm_num) _
        calc ((1 / 4 : ℝ) ^ ((j : ℝ) / (m₁ : ℝ))) ^ 2
            = (1 / 4 : ℝ) ^ ((j : ℝ) / (m₁ : ℝ)) * (1 / 4 : ℝ) ^ ((j : ℝ) / (m₁ : ℝ)) := sq _
          _ ≤ 1 * 1 := mul_le_mul h14_le h14_le h0 zero_le_one
          _ = 1 := one_mul 1
      calc Ksub * δ ^ (-2 * η - σ) * (ρ / r_j) ^ 2 * (δ' ^ ((j : ℝ) / (m₁ : ℝ))) ^ 2
          = Ksub * δ ^ (-2 * η - σ) * ((ρ / r_j) ^ 2 * (δ' ^ ((j : ℝ) / (m₁ : ℝ))) ^ 2) := by ring
        _ = Ksub * δ ^ (-2 * η - σ) *
              (((1 / 4 : ℝ) ^ ((j : ℝ) / (m₁ : ℝ))) ^ 2 * δ ^ (-(2 / ((L : ℝ) * N₀ * m₁)))) := by
              rw [hprod_eq]
        _ ≤ Ksub * δ ^ (-2 * η - σ) * (1 * δ ^ (-(2 / ((L : ℝ) * N₀ * m₁)))) := by
              have hnn : 0 ≤ Ksub * δ ^ (-2 * η - σ) := by dsimp [Ksub]; positivity
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right h14sq (Real.rpow_nonneg hδpos.le _)) hnn
        _ = (Ksub * δ ^ (σ₁ * (1 - 1 / (N₀ : ℝ)) - (2 * η + σ + 2 / ((L : ℝ) * N₀ * m₁)))) *
              δ ^ (-σ₁ * (1 - 1 / (N₀ : ℝ))) := by
              have e : δ ^ (-2 * η - σ) * δ ^ (-(2 / ((L : ℝ) * N₀ * m₁))) =
                  δ ^ (σ₁ * (1 - 1 / (N₀ : ℝ)) - (2 * η + σ + 2 / ((L : ℝ) * N₀ * m₁))) *
                    δ ^ (-σ₁ * (1 - 1 / (N₀ : ℝ))) := by
                rw [← Real.rpow_add hδpos, ← Real.rpow_add hδpos]; congr 1; ring
              linear_combination Ksub * e
        _ ≤ 1 * δ ^ (-σ₁ * (1 - 1 / (N₀ : ℝ))) :=
              mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hδpos.le _)
        _ = δ ^ (-σ₁ * (1 - 1 / (N₀ : ℝ))) := one_mul _
        _ ≤ δ' ^ (-σ₁) := hδ'_neg)
    (by
    -- Super-scale 2 bounds
    intro j hj
    dsimp only
    let ρ := δ ^ ((1 : ℝ) / (N₀ : ℝ))
    let r_s := δ ^ (((m₁ * (L * j + 1) : ℕ) : ℝ) / ((L * N₀ * m₁ * m₂ : ℕ) : ℝ))
    have hrs_eq : r_s = ρ ^ ((j : ℝ) / (m₂ : ℝ)) * δ ^ (1 / ((L : ℝ) * N₀ * m₂)) := by
      dsimp [r_s, ρ]; rw [← Real.rpow_mul hδpos.le, ← Real.rpow_add hδpos]; congr 1
      push_cast; field_simp [hLp.ne', hN₀p.ne', hm₁p.ne', hm₂p.ne'] <;> ring
    have ha := hδ_sup2a δ hδpos ((hδC.trans (min_le_left _ _)).trans (min_le_left _ _)) j hj
    have hb := hδ_sup2b δ hδpos ((hδC.trans (min_le_left _ _)).trans (min_le_right _ _)) j hj
    have hc := hδ_sup2c δ hδpos ((hδC.trans (min_le_right _ _)).trans (min_le_left _ _)) j hj
    have hd := hδ_sup2d δ hδpos ((hδC.trans (min_le_right _ _)).trans (min_le_right _ _))
    refine ⟨?_, ?_, ?_⟩
    · have hrs_eq2 : r_s = δ ^ (((j : ℝ) / (m₂ : ℝ)) / (N₀ : ℝ) + 1 / ((L : ℝ) * N₀ * m₂)) := by
        dsimp [r_s]; congr 1; push_cast; field_simp [hLp.ne', hN₀p.ne', hm₁p.ne', hm₂p.ne'] <;> ring
      change 4 * r_s < 1
      rw [hrs_eq2]
      have hpp : 0 < δ ^ (((j : ℝ) / (m₂ : ℝ)) / (N₀ : ℝ) + 1 / ((L : ℝ) * N₀ * m₂)) := Real.rpow_pos_of_pos hδpos _
      linarith
    · have h1 : 5 * ρ ≤ (1 / 2) * ρ ^ ((j : ℝ) / (m₂ : ℝ)) := by
        have hsplit : ρ = δ ^ ((1 - (j : ℝ) / (m₂ : ℝ)) / (N₀ : ℝ)) * ρ ^ ((j : ℝ) / (m₂ : ℝ)) := by
          dsimp [ρ]; rw [← Real.rpow_mul hδpos.le, ← Real.rpow_add hδpos]; congr 1; ring
        have hp : 0 < ρ ^ ((j : ℝ) / (m₂ : ℝ)) := Real.rpow_pos_of_pos hρpos _
        have ha' : 5 * δ ^ ((1 - (j : ℝ) / (m₂ : ℝ)) / (N₀ : ℝ)) ≤ 1 / 2 := by linarith
        calc 5 * ρ = 5 * (δ ^ ((1 - (j : ℝ) / (m₂ : ℝ)) / (N₀ : ℝ)) * ρ ^ ((j : ℝ) / (m₂ : ℝ))) :=
              congrArg (fun y : ℝ => 5 * y) hsplit
          _ = (5 * δ ^ ((1 - (j : ℝ) / (m₂ : ℝ)) / (N₀ : ℝ))) * ρ ^ ((j : ℝ) / (m₂ : ℝ)) := by ring
          _ ≤ (1 / 2) * ρ ^ ((j : ℝ) / (m₂ : ℝ)) := mul_le_mul_of_nonneg_right ha' hp.le
      have h2 : 15 * r_s ≤ (1 / 2) * ρ ^ ((j : ℝ) / (m₂ : ℝ)) := by
        rw [hrs_eq]
        have hp : 0 < ρ ^ ((j : ℝ) / (m₂ : ℝ)) := Real.rpow_pos_of_pos hρpos _
        have hb' : 15 * δ ^ (1 / ((L : ℝ) * N₀ * m₂)) ≤ 1 / 2 := by linarith
        calc 15 * (ρ ^ ((j : ℝ) / (m₂ : ℝ)) * δ ^ (1 / ((L : ℝ) * N₀ * m₂)))
            = (15 * δ ^ (1 / ((L : ℝ) * N₀ * m₂))) * ρ ^ ((j : ℝ) / (m₂ : ℝ)) := by ring
          _ ≤ (1 / 2) * ρ ^ ((j : ℝ) / (m₂ : ℝ)) := mul_le_mul_of_nonneg_right hb' hp.le
      linarith
    · have hp2 : 0 < (ρ ^ ((j : ℝ) / (m₂ : ℝ))) ^ 2 := by
        have : 0 < ρ ^ ((j : ℝ) / (m₂ : ℝ)) := Real.rpow_pos_of_pos hρpos _; positivity
      rw [le_div_iff₀ hp2]
      have hcancel : δ ^ (-σ) / r_s ^ 2 * (ρ ^ ((j : ℝ) / (m₂ : ℝ))) ^ 2 =
          δ ^ (-(σ + 2 / ((L : ℝ) * N₀ * m₂))) := by
        rw [hrs_eq, mul_pow]
        have hne1 : (ρ ^ ((j : ℝ) / (m₂ : ℝ))) ^ 2 ≠ 0 := hp2.ne'
        have hsq : (δ ^ (1 / ((L : ℝ) * N₀ * m₂))) ^ 2 = δ ^ (2 / ((L : ℝ) * N₀ * m₂)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hδpos.le]; congr 1; push_cast; ring
        rw [hsq, div_mul_eq_mul_div, mul_comm ((ρ ^ ((j : ℝ) / (m₂ : ℝ))) ^ 2) (δ ^ (2 / ((L : ℝ) * N₀ * m₂))),
          mul_div_mul_right _ _ hne1, ← Real.rpow_sub hδpos]
        congr 1; ring
      rw [hcancel]
      have hρ_neg : ρ ^ (-σ₂) = δ ^ (-(σ₂ / (N₀ : ℝ))) := by
        dsimp [ρ]; rw [← Real.rpow_mul hδpos.le]; congr 1; ring
      rw [hρ_neg]
      have hsplit : δ ^ (-(σ + 2 / ((L : ℝ) * N₀ * m₂))) =
          (1 * δ ^ (σ₂ / (N₀ : ℝ) - (σ + 2 / ((L : ℝ) * N₀ * m₂)))) * δ ^ (-(σ₂ / (N₀ : ℝ))) := by
        rw [one_mul, ← Real.rpow_add hδpos]; congr 1; ring
      rw [hsplit]
      calc (1 * δ ^ (σ₂ / (N₀ : ℝ) - (σ + 2 / ((L : ℝ) * N₀ * m₂)))) * δ ^ (-(σ₂ / (N₀ : ℝ)))
          ≤ 1 * δ ^ (-(σ₂ / (N₀ : ℝ))) := mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg hδpos.le _)
        _ = δ ^ (-(σ₂ / (N₀ : ℝ))) := one_mul _)
    T V hnc hfs hpl
  rcases hcore with ⟨n, Q₂, T_of, hn, hQ₂sub, hQ₂sep, hQ₂card, hTof_sub, hTof_disj, hTof_in,
    hTof_heavy, hTof_sub_sc, hQ₂fs, hmass⟩
  rw [hexp0] at hQ₂card hTof_heavy
  refine ⟨n, Q₂, T_of, hn, hQ₂sub, hQ₂sep, hQ₂card, hTof_sub, hTof_disj, hTof_in, ?_, hTof_sub_sc, hQ₂fs, ?_⟩
  · intro q hq
    have hcpos : 0 < δ ^ (-σ) / (δ ^ (((L : ℝ) + 1) / ((L : ℝ) * N₀))) ^ 2 := by
      have h1 : 0 < δ ^ (-σ) := Real.rpow_pos_of_pos hδpos _
      have h2 : 0 < δ ^ (((L : ℝ) + 1) / ((L : ℝ) * N₀)) := Real.rpow_pos_of_pos hδpos _
      positivity
    have hnum : (640 : ℝ) * ((65 ^ 6 + 1 : ℕ) : ℝ) ≤ 49e12 := by norm_num
    have hle : (T.card : ℝ) * δ ^ η / (49e12 * (δ ^ (-σ) / (δ ^ (((L : ℝ) + 1) / ((L : ℝ) * N₀))) ^ 2)) ≤
        (T.card : ℝ) * δ ^ η / (640 * ((65 ^ 6 + 1 : ℕ) : ℝ) *
          (δ ^ (-σ) / (δ ^ (((L : ℝ) + 1) / ((L : ℝ) * N₀))) ^ 2)) := by
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right hnum hcpos.le)
    exact hle.trans (hTof_heavy q hq)
  · have hnum : (32 : ℝ) * ((65 ^ 6 + 1 : ℕ) : ℝ) ≤ 3e12 := by norm_num
    have hle : (T.card : ℝ) * (δ ^ η * δ ^ 2) / 3e12 ≤
        (T.card : ℝ) * (δ ^ η * δ ^ 2) / (32 * ((65 ^ 6 + 1 : ℕ) : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hnum
    exact (ENNReal.ofReal_le_ofReal hle).trans hmass

end Child1

namespace Child2

-- Credit: @bigdegenenergy

namespace OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3

open OMA.S_mo_379489 OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1 MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

abbrev S := Space 3
abbrev D := Direction 3
abbrev P := D × S

def tb (r : ℝ) (p : P) : Set S :=
  {x : S | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : S)) ≤ r}

def prism (U : S ≃ₗᵢ[ℝ] S) (x₀ : S) (a b c : ℝ) : Set S :=
  (fun z : S => U z + x₀) '' {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}

def NC (δ η : ℝ) (T : Finset P) (V : Set S) : Prop :=
  MeasurableSet V ∧ T.Nonempty ∧ (∀ p ∈ T, ‖p.2‖ ≤ 2) ∧
  (∀ p ∈ T, ∀ q ∈ T, p ≠ q → δ ≤ dist (p.1 : S) (q.1 : S) ∨ δ ≤ dist p.2 q.2) ∧
  (T.card : ℝ) ≤ δ ^ (-η) / δ ^ 2 ∧
  (∀ (U : S ≃ₗᵢ[ℝ] S) x₀ a b c, 0 < a → 0 < b → 0 < c → ∀ T' ⊆ T,
    (∀ p ∈ T', tb δ p ⊆ prism U x₀ a b c) →
    (T'.card : ℝ) ≤ δ ^ (-η) * (a * b * c) * T.card) ∧
  (∀ p ∈ T, ENNReal.ofReal (δ ^ η * δ ^ 2) ≤ volume (tb δ p ∩ V))

def SP (δ η : ℝ) (T : Finset P) (V : Set S) : Prop :=
  ∃ n : S → D, Measurable n ∧
    ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2)) ≤
      ∫⁻ x in V, ∑ p ∈ T,
        if |⟪(p.1 : S), (n x : S)⟫| ≤ δ ^ (1 - η) then (tb δ p).indicator (1 : S → ℝ≥0∞) x else 0

lemma measurableSet_tb (r : ℝ) (p : P) : MeasurableSet (tb r p) := by
  have heq : tb r p = (fun q : ℝ × S => p.2 + q.1 • (p.1 : S) + q.2) ''
      (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : S) r) := by
    ext x
    constructor
    · rintro ⟨t, ht, hdist⟩
      refine ⟨(t, x - (p.2 + t • (p.1 : S))), ⟨ht, ?_⟩, add_sub_cancel _ _⟩
      simpa [Metric.mem_closedBall, dist_eq_norm] using hdist
    · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
      refine ⟨t, ht, ?_⟩
      simpa [Metric.mem_closedBall, dist_eq_norm] using hu
  rw [heq]
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : S) r) :=
    isCompact_Icc.prod (isCompact_closedBall (0 : S) r)
  have hcont : Continuous (fun q : ℝ × S => p.2 + q.1 • (p.1 : S) + q.2) := by fun_prop
  exact (hcomp.image hcont).isClosed.measurableSet

lemma volume_box_Icc {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ} (h0 : a₀ ≤ b₀) (h1 : a₁ ≤ b₁) (_h2 : a₂ ≤ b₂) :
    volume {z : S | z 0 ∈ Icc a₀ b₀ ∧ z 1 ∈ Icc a₁ b₁ ∧ z 2 ∈ Icc a₂ b₂} =
      ENNReal.ofReal ((b₀ - a₀) * (b₁ - a₁) * (b₂ - a₂)) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 3)
  let box : Set (Fin 3 → ℝ) := Set.univ.pi ![Icc a₀ b₀, Icc a₁ b₁, Icc a₂ b₂]
  have hpre : {z : S | z 0 ∈ Icc a₀ b₀ ∧ z 1 ∈ Icc a₁ b₁ ∧ z 2 ∈ Icc a₂ b₂} =
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' box := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, box, Set.mem_univ_pi]
    constructor
    · rintro ⟨hz0, hz1, hz2⟩ i; fin_cases i <;> assumption
    · intro h; exact ⟨h 0, h 1, h 2⟩
  rw [hpre]
  have hmeas_box : MeasurableSet box :=
    MeasurableSet.univ_pi (fun i => by fin_cases i <;> exact measurableSet_Icc)
  rw [hmp.measure_preimage hmeas_box.nullMeasurableSet, volume_pi_pi, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Real.volume_Icc]
  rw [← ENNReal.ofReal_mul (sub_nonneg.mpr h0),
    ← ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h1))]

lemma volume_prism (U : S ≃ₗᵢ[ℝ] S) (x₀ : S) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    volume (prism U x₀ a b c) = ENNReal.ofReal (a * b * c) := by
  unfold prism
  have himg : (fun z : S => U z + x₀) '' {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c} =
      (fun y : S => y + x₀) '' (U '' {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}) := by
    rw [Set.image_image]
  rw [himg]
  have hadd : volume ((fun y : S => y + x₀) '' (U '' {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c})) =
      volume (U '' {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}) := by
    have hpre : (fun y : S => y + x₀) '' (U '' {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}) =
        (fun y : S => y + (-x₀)) ⁻¹' (U '' {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}) := by
      ext y; simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨w, hw, rfl⟩; simpa [add_assoc] using hw
      · intro hy; exact ⟨y + (-x₀), hy, by abel⟩
    rw [hpre, measure_preimage_add_right]
  rw [hadd]
  have hmeas : MeasurableSet {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c} := by
    have hpre : {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c} =
        ((fun z : S => z 0) ⁻¹' Icc 0 a) ∩ ((fun z : S => z 1) ⁻¹' Icc 0 b) ∩
        ((fun z : S => z 2) ⁻¹' Icc 0 c) := by ext z; simp [and_assoc]
    rw [hpre]
    exact ((measurableSet_Icc.preimage (EuclideanSpace.proj 0).continuous.measurable).inter
      (measurableSet_Icc.preimage (EuclideanSpace.proj 1).continuous.measurable)).inter
      (measurableSet_Icc.preimage (EuclideanSpace.proj 2).continuous.measurable)
  rw [U.image_eq_preimage_symm, U.symm.measurePreserving.measure_preimage hmeas.nullMeasurableSet]
  simpa using volume_box_Icc ha hb hc

lemma exists_isometry_e0 (u : D) :
    ∃ U : S ≃ₗᵢ[ℝ] S, U (EuclideanSpace.single 0 1) = (u : S) := by
  let e0 : S := EuclideanSpace.single 0 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hu : ‖(u : S)‖ = 1 := by simp
  by_cases h : (u : S) = e0
  · exact ⟨LinearIsometryEquiv.refl ℝ S, h.symm⟩
  · let w : S := (u : S) - e0
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr h
    have hw_sq : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_ne)
    let f : S →ₗ[ℝ] S :=
      LinearMap.id - ((2 / ‖w‖ ^ 2) • (innerSL ℝ w : S →ₗ[ℝ] ℝ)).smulRight w
    have hf_apply : ∀ x : S, f x = x - (2 * ⟪w, x⟫ / ‖w‖ ^ 2) • w := by
      intro x; simp [f, mul_div_assoc, div_mul_eq_mul_div]
    have hf_norm : ∀ x : S, ‖f x‖ = ‖x‖ := by
      intro x; rw [hf_apply]
      have hsq : ‖x - (2 * ⟪w, x⟫ / ‖w‖ ^ 2) • w‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_sub_sq_real, inner_smul_right, real_inner_comm x w, norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs]
        field_simp [hw_sq]; ring
      nlinarith [norm_nonneg (x - (2 * ⟪w, x⟫ / ‖w‖ ^ 2) • w), norm_nonneg x]
    have hf_invol : ∀ x : S, f (f x) = x := by
      intro x
      rw [hf_apply, hf_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hcoeff : 2 * (⟪w, x⟫ - 2 * ⟪w, x⟫ / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 =
          -(2 * ⟪w, x⟫ / ‖w‖ ^ 2) := by field_simp [hw_sq]; ring
      rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]
    let U : S ≃ₗᵢ[ℝ] S :=
      { toLinearEquiv := LinearEquiv.ofLinear f f (LinearMap.ext hf_invol) (LinearMap.ext hf_invol)
        norm_map' := hf_norm }
    refine ⟨U, ?_⟩
    change f e0 = (u : S)
    rw [hf_apply]
    have hinner : 2 * ⟪w, e0⟫ = -(‖w‖ ^ 2) := by
      have hnorm_w : ‖w‖ ^ 2 = ‖(u : S)‖ ^ 2 - 2 * ⟪(u : S), e0⟫ + ‖e0‖ ^ 2 := by
        dsimp [w]; rw [norm_sub_sq_real]
      have hinner_w : ⟪w, e0⟫ = ⟪(u : S), e0⟫ - ‖e0‖ ^ 2 := by
        dsimp [w]; rw [inner_sub_left, real_inner_self_eq_norm_sq]
      rw [hu, he0] at hnorm_w; rw [he0] at hinner_w; linarith
    have hdiv : 2 * ⟪w, e0⟫ / ‖w‖ ^ 2 = -1 := by rw [hinner, neg_div, div_self hw_sq]
    rw [hdiv, neg_one_smul, sub_neg_eq_add]; dsimp [w]; abel

lemma tb_subset_prism {r : ℝ} (hr : 0 < r) (p : P) :
    ∃ (U : S ≃ₗᵢ[ℝ] S) (x₀ : S), tb r p ⊆ prism U x₀ (1 + 2 * r) (2 * r) (2 * r) := by
  obtain ⟨U, hU⟩ := exists_isometry_e0 p.1
  let shift : S := WithLp.toLp 2 ![-r, -r, -r]
  refine ⟨U, p.2 + U shift, ?_⟩
  rintro x ⟨t, ht, hdist⟩
  let d : S := U.symm (x - p.2) - t • (EuclideanSpace.single 0 1 : S)
  have hnorm : ‖d‖ ≤ r := by
    have heq : U d = x - (p.2 + t • (p.1 : S)) := by
      dsimp [d]; rw [map_sub, LinearIsometryEquiv.apply_symm_apply, map_smul, hU]; abel
    rw [← U.norm_map, heq, ← dist_eq_norm]; exact hdist
  let z : S := U.symm (x - p.2) - shift
  refine ⟨z, ?_, ?_⟩
  · have hcoord : ∀ i : Fin 3, |d i| ≤ r := fun i => (PiLp.norm_apply_le d i).trans hnorm
    refine ⟨?_, ?_, ?_⟩
    · have h0 := abs_le.mp (hcoord 0)
      have hd0 : d 0 = (U.symm (x - p.2)) 0 - t := by simp [d, EuclideanSpace.single]
      have hz0 : z 0 = (U.symm (x - p.2)) 0 + r := by simp [z, shift]
      rw [mem_Icc, hz0]; constructor <;> linarith [ht.1, ht.2]
    · have h1 := abs_le.mp (hcoord 1)
      have hd1 : d 1 = (U.symm (x - p.2)) 1 := by simp [d, EuclideanSpace.single]
      have hz1 : z 1 = (U.symm (x - p.2)) 1 + r := by simp [z, shift]
      rw [mem_Icc, hz1]; constructor <;> linarith
    · have h2 := abs_le.mp (hcoord 2)
      have hd2 : d 2 = (U.symm (x - p.2)) 2 := by simp [d, EuclideanSpace.single]
      have hz2 : z 2 = (U.symm (x - p.2)) 2 + r := by simp [z, shift]
      rw [mem_Icc, hz2]; constructor <;> linarith
  · dsimp [z]; rw [map_sub, LinearIsometryEquiv.apply_symm_apply]; abel

lemma volume_tb_le {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 2) (p : P) :
    volume (tb r p) ≤ ENNReal.ofReal (8 * r ^ 2) := by
  obtain ⟨U, x₀, hsub⟩ := tb_subset_prism hr p
  calc volume (tb r p)
      ≤ volume (prism U x₀ (1 + 2 * r) (2 * r) (2 * r)) := measure_mono hsub
    _ = ENNReal.ofReal ((1 + 2 * r) * (2 * r) * (2 * r)) :=
        volume_prism U x₀ (by linarith) (by linarith) (by linarith)
    _ ≤ ENNReal.ofReal (8 * r ^ 2) := by apply ENNReal.ofReal_le_ofReal; nlinarith

lemma volume_tb_inter_cube_le {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (p : P) (x₀ : S) :
    volume (tb r p ∩ {x : S | ∀ i : Fin 3, x i ∈ Ico (x₀ i) (x₀ i + s)}) ≤
      ENNReal.ofReal (8 * s * r ^ 2) := by
  obtain ⟨U, hU⟩ := exists_isometry_e0 p.1
  let xc : S := x₀ + WithLp.toLp 2 (fun _ => s / 2)
  let zc0 : ℝ := (U.symm (xc - p.2)) 0
  let shift : S := WithLp.toLp 2 ![zc0 - s, -r, -r]
  have hsub : tb r p ∩ {x : S | ∀ i : Fin 3, x i ∈ Ico (x₀ i) (x₀ i + s)} ⊆
      prism U (p.2 + U shift) (2 * s) (2 * r) (2 * r) := by
    rintro x ⟨⟨t, _ht, hdist⟩, hcube⟩
    let d : S := U.symm (x - p.2) - t • (EuclideanSpace.single 0 1 : S)
    have hnorm : ‖d‖ ≤ r := by
      have heq : U d = x - (p.2 + t • (p.1 : S)) := by
        dsimp [d]; rw [map_sub, LinearIsometryEquiv.apply_symm_apply, map_smul, hU]; abel
      rw [← U.norm_map, heq, ← dist_eq_norm]; exact hdist
    have hxc : ‖x - xc‖ ≤ s := by
      have hsq : ‖x - xc‖ ^ 2 ≤ s ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        have hc : ∀ i : Fin 3, (x - xc) i ^ 2 ≤ (s / 2) ^ 2 := by
          intro i; have hi := hcube i
          have hsub_i : (x - xc) i = x i - (x₀ i + s / 2) := by simp [xc]
          rw [hsub_i]; nlinarith [hi.1, hi.2]
        nlinarith [hc 0, hc 1, hc 2]
      nlinarith [norm_nonneg (x - xc)]
    have h0_diff : |(U.symm (x - p.2)) 0 - zc0| ≤ s := by
      have heq : (U.symm (x - p.2)) 0 - zc0 = (U.symm (x - xc)) 0 := by
        dsimp [zc0]; rw [← PiLp.sub_apply, ← map_sub]
        exact congrArg (fun v : S => v 0) (congrArg U.symm (by abel))
      rw [heq]
      calc |(U.symm (x - xc)) 0| ≤ ‖U.symm (x - xc)‖ := PiLp.norm_apply_le (U.symm (x - xc)) 0
        _ = ‖x - xc‖ := U.symm.norm_map _
        _ ≤ s := hxc
    let z : S := U.symm (x - p.2) - shift
    refine ⟨z, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · have h0 := abs_le.mp h0_diff
        have hz0 : z 0 = (U.symm (x - p.2)) 0 - (zc0 - s) := by simp [z, shift]
        rw [mem_Icc, hz0]; constructor <;> linarith
      · have h1 := abs_le.mp ((PiLp.norm_apply_le d 1).trans hnorm)
        have hd1 : d 1 = (U.symm (x - p.2)) 1 := by simp [d, EuclideanSpace.single]
        have hz1 : z 1 = (U.symm (x - p.2)) 1 + r := by simp [z, shift]
        rw [mem_Icc, hz1]; constructor <;> linarith
      · have h2 := abs_le.mp ((PiLp.norm_apply_le d 2).trans hnorm)
        have hd2 : d 2 = (U.symm (x - p.2)) 2 := by simp [d, EuclideanSpace.single]
        have hz2 : z 2 = (U.symm (x - p.2)) 2 + r := by simp [z, shift]
        rw [mem_Icc, hz2]; constructor <;> linarith
    · dsimp [z]; rw [map_sub, LinearIsometryEquiv.apply_symm_apply]; abel
  calc volume (tb r p ∩ {x : S | ∀ i : Fin 3, x i ∈ Ico (x₀ i) (x₀ i + s)})
      ≤ volume (prism U (p.2 + U shift) (2 * s) (2 * r) (2 * r)) := measure_mono hsub
    _ = ENNReal.ofReal ((2 * s) * (2 * r) * (2 * r)) :=
        volume_prism U _ (by linarith) (by linarith) (by linarith)
    _ = ENNReal.ofReal (8 * s * r ^ 2) := by congr 1; ring

lemma tb_subset_tb_coords {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (p q : P)
    (hsub : tb r₁ p ⊆ tb r₂ q) :
    (‖(p.1 : S) - (q.1 : S)‖ ≤ 4 * r₂ ∧ ‖p.2 - q.2‖ ≤ 3 * r₂) ∨
    (‖(p.1 : S) + (q.1 : S)‖ ≤ 4 * r₂ ∧ ‖p.2 - (q.2 + (q.1 : S))‖ ≤ 3 * r₂) := by
  have hp0 : p.2 ∈ tb r₁ p := ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp [hr₁]⟩
  have hp1 : p.2 + (p.1 : S) ∈ tb r₁ p := ⟨1, ⟨zero_le_one, le_refl 1⟩, by simp [hr₁]⟩
  obtain ⟨t₀, ht₀, hd₀⟩ := hsub hp0
  obtain ⟨t₁, ht₁, hd₁⟩ := hsub hp1
  rw [dist_eq_norm] at hd₀ hd₁
  have hp_norm : ‖(p.1 : S)‖ = 1 := by simp
  have hq_norm : ‖(q.1 : S)‖ = 1 := by simp
  have hdiff : ‖(p.1 : S) - (t₁ - t₀) • (q.1 : S)‖ ≤ 2 * r₂ := by
    have heq : (p.1 : S) - (t₁ - t₀) • (q.1 : S) =
        (p.2 + (p.1 : S) - (q.2 + t₁ • (q.1 : S))) - (p.2 - (q.2 + t₀ • (q.1 : S))) := by module
    rw [heq]; exact (norm_sub_le _ _).trans (by linarith)
  have habs_lb : 1 - 2 * r₂ ≤ |t₁ - t₀| := by
    have h1 : ‖(p.1 : S)‖ - ‖(t₁ - t₀) • (q.1 : S)‖ ≤ ‖(p.1 : S) - (t₁ - t₀) • (q.1 : S)‖ :=
      norm_sub_norm_le _ _
    rw [hp_norm, norm_smul, Real.norm_eq_abs, hq_norm, mul_one] at h1; linarith
  by_cases hle : t₀ ≤ t₁
  · left
    have hdt : 1 - 2 * r₂ ≤ t₁ - t₀ := by rwa [abs_of_nonneg (by linarith)] at habs_lb
    have ht₀_le : t₀ ≤ 2 * r₂ := by linarith [ht₁.2]
    have hdir : ‖(p.1 : S) - (q.1 : S)‖ ≤ 4 * r₂ := by
      have heq : (p.1 : S) - (q.1 : S) =
          ((p.1 : S) - (t₁ - t₀) • (q.1 : S)) + (t₁ - t₀ - 1) • (q.1 : S) := by module
      rw [heq]
      calc ‖((p.1 : S) - (t₁ - t₀) • (q.1 : S)) + (t₁ - t₀ - 1) • (q.1 : S)‖
          ≤ ‖(p.1 : S) - (t₁ - t₀) • (q.1 : S)‖ + ‖(t₁ - t₀ - 1) • (q.1 : S)‖ := norm_add_le _ _
        _ ≤ 2 * r₂ + |t₁ - t₀ - 1| * 1 := by rw [norm_smul, Real.norm_eq_abs, hq_norm]; linarith
        _ ≤ 4 * r₂ := by
            have habs : |t₁ - t₀ - 1| ≤ 2 * r₂ := abs_le.mpr ⟨by linarith, by linarith [ht₀.1, ht₁.2]⟩
            linarith
    have hbase : ‖p.2 - q.2‖ ≤ 3 * r₂ := by
      have heq : p.2 - q.2 = (p.2 - (q.2 + t₀ • (q.1 : S))) + t₀ • (q.1 : S) := by module
      rw [heq]
      calc ‖(p.2 - (q.2 + t₀ • (q.1 : S))) + t₀ • (q.1 : S)‖
          ≤ ‖p.2 - (q.2 + t₀ • (q.1 : S))‖ + ‖t₀ • (q.1 : S)‖ := norm_add_le _ _
        _ ≤ r₂ + |t₀| * 1 := by rw [norm_smul, Real.norm_eq_abs, hq_norm]; linarith
        _ = r₂ + t₀ := by rw [abs_of_nonneg ht₀.1, mul_one]
        _ ≤ 3 * r₂ := by linarith
    exact ⟨hdir, hbase⟩
  · right
    have hdt : 1 - 2 * r₂ ≤ t₀ - t₁ := by
      have : |t₁ - t₀| = -(t₁ - t₀) := abs_of_neg (by linarith)
      linarith
    have ht₀_ge : 1 - 2 * r₂ ≤ t₀ := by linarith [ht₁.1]
    have hdir : ‖(p.1 : S) + (q.1 : S)‖ ≤ 4 * r₂ := by
      have heq : (p.1 : S) + (q.1 : S) =
          ((p.1 : S) - (t₁ - t₀) • (q.1 : S)) + (t₁ - t₀ + 1) • (q.1 : S) := by module
      rw [heq]
      calc ‖((p.1 : S) - (t₁ - t₀) • (q.1 : S)) + (t₁ - t₀ + 1) • (q.1 : S)‖
          ≤ ‖(p.1 : S) - (t₁ - t₀) • (q.1 : S)‖ + ‖(t₁ - t₀ + 1) • (q.1 : S)‖ := norm_add_le _ _
        _ ≤ 2 * r₂ + |t₁ - t₀ + 1| * 1 := by rw [norm_smul, Real.norm_eq_abs, hq_norm]; linarith
        _ ≤ 4 * r₂ := by
            have habs : |t₁ - t₀ + 1| ≤ 2 * r₂ := abs_le.mpr ⟨by linarith [ht₀.2, ht₁.1], by linarith⟩
            linarith
    have hbase : ‖p.2 - (q.2 + (q.1 : S))‖ ≤ 3 * r₂ := by
      have heq : p.2 - (q.2 + (q.1 : S)) =
          (p.2 - (q.2 + t₀ • (q.1 : S))) + (t₀ - 1) • (q.1 : S) := by module
      rw [heq]
      calc ‖(p.2 - (q.2 + t₀ • (q.1 : S))) + (t₀ - 1) • (q.1 : S)‖
          ≤ ‖p.2 - (q.2 + t₀ • (q.1 : S))‖ + ‖(t₀ - 1) • (q.1 : S)‖ := norm_add_le _ _
        _ ≤ r₂ + |t₀ - 1| * 1 := by rw [norm_smul, Real.norm_eq_abs, hq_norm]; linarith
        _ ≤ 3 * r₂ := by
            have habs : |t₀ - 1| ≤ 2 * r₂ := abs_le.mpr ⟨by linarith, by linarith [ht₀.2]⟩
            linarith
    exact ⟨hdir, hbase⟩

lemma measurableSet_cube_Ico (x₀ : S) (s : ℝ) :
    MeasurableSet {x : S | ∀ i : Fin 3, x i ∈ Ico (x₀ i) (x₀ i + s)} := by
  have hpre : {x : S | ∀ i : Fin 3, x i ∈ Ico (x₀ i) (x₀ i + s)} =
      ⋂ i : Fin 3, (fun x : S => x i) ⁻¹' Ico (x₀ i) (x₀ i + s) := by
    ext x; simp
  rw [hpre]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Ico.preimage (EuclideanSpace.proj i).continuous.measurable

lemma volume_cube_Ico (x₀ : S) {s : ℝ} (hs : 0 ≤ s) :
    volume {x : S | ∀ i : Fin 3, x i ∈ Ico (x₀ i) (x₀ i + s)} = ENNReal.ofReal (s ^ 3) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 3)
  let box : Set (Fin 3 → ℝ) := Set.univ.pi (fun i => Ico (x₀ i) (x₀ i + s))
  have hpre : {x : S | ∀ i : Fin 3, x i ∈ Ico (x₀ i) (x₀ i + s)} =
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' box := by
    ext z; simp [box]
  rw [hpre]
  have hmeas_box : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  rw [hmp.measure_preimage hmeas_box.nullMeasurableSet, volume_pi_pi, Fin.prod_univ_three]
  simp only [Real.volume_Ico, add_sub_cancel_left]
  rw [← ENNReal.ofReal_mul hs, ← ENNReal.ofReal_mul (mul_nonneg hs hs)]
  congr 1; ring

lemma cube_hits_tb_subset {ρ : ℝ} (hρ : 0 < ρ) (q : P) (x₀ : S)
    (h : ∃ y, y ∈ tb (ρ / 4) q ∧ ∀ i : Fin 3, y i ∈ Ico (x₀ i) (x₀ i + ρ / 10)) :
    {x : S | ∀ i : Fin 3, x i ∈ Ico (x₀ i) (x₀ i + ρ / 10)} ⊆ tb ρ q := by
  rcases h with ⟨y, ⟨t, ht, hdy⟩, hy⟩
  intro x hx
  refine ⟨t, ht, ?_⟩
  have hxy : dist x y ≤ ρ / 5 := by
    rw [dist_eq_norm]
    have hsq : ‖x - y‖ ^ 2 ≤ (ρ / 5) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      have hc : ∀ i : Fin 3, (x - y) i ^ 2 ≤ (ρ / 10) ^ 2 := by
        intro i; have hxi := hx i; have hyi := hy i
        have hsub : (x - y) i = x i - y i := rfl
        rw [hsub]; nlinarith [hxi.1, hxi.2, hyi.1, hyi.2]
      nlinarith [hc 0, hc 1, hc 2]
    nlinarith [norm_nonneg (x - y)]
  exact (dist_triangle x y (q.2 + t • (q.1 : S))).trans (by linarith)

lemma tube_angle_close {δ ρ : ℝ} (hδ : 0 ≤ δ) {p q : P}
    (hsub : tb δ p ⊆ tb (ρ / 4) q) (u : D) (hang : |⟪(p.1 : S), (u : S)⟫| ≤ ρ) :
    |⟪(q.1 : S), (u : S)⟫| ≤ 2 * ρ := by
  have hu : ‖(u : S)‖ = 1 := by simp
  rcases tb_subset_tb_coords hδ p q hsub with ⟨hd, _⟩ | ⟨hd, _⟩
  · have hcs : |⟪(q.1 : S) - (p.1 : S), (u : S)⟫| ≤ ρ := by
      calc |⟪(q.1 : S) - (p.1 : S), (u : S)⟫|
          ≤ ‖(q.1 : S) - (p.1 : S)‖ * ‖(u : S)‖ := abs_real_inner_le_norm _ _
        _ = ‖(p.1 : S) - (q.1 : S)‖ := by rw [hu, mul_one, norm_sub_rev]
        _ ≤ 4 * (ρ / 4) := hd
        _ = ρ := by ring
    have heq : ⟪(q.1 : S), (u : S)⟫ = ⟪(p.1 : S), (u : S)⟫ + ⟪(q.1 : S) - (p.1 : S), (u : S)⟫ := by
      rw [inner_sub_left]; ring
    rw [heq]; exact (abs_add_le _ _).trans (by linarith)
  · have hcs : |⟪(q.1 : S) + (p.1 : S), (u : S)⟫| ≤ ρ := by
      calc |⟪(q.1 : S) + (p.1 : S), (u : S)⟫|
          ≤ ‖(q.1 : S) + (p.1 : S)‖ * ‖(u : S)‖ := abs_real_inner_le_norm _ _
        _ = ‖(p.1 : S) + (q.1 : S)‖ := by rw [hu, mul_one, add_comm]
        _ ≤ 4 * (ρ / 4) := hd
        _ = ρ := by ring
    have heq : ⟪(q.1 : S), (u : S)⟫ = ⟪(q.1 : S) + (p.1 : S), (u : S)⟫ - ⟪(p.1 : S), (u : S)⟫ := by
      rw [inner_add_left]; ring
    rw [heq]; exact (abs_sub _ _).trans (by linarith)

lemma exists_argmax_on_set {α : Type*} (s : Set α) (hs : s.Nonempty) (f : α → ℕ) (B : ℕ)
    (hb : ∀ x ∈ s, f x ≤ B) : ∃ x₀ ∈ s, ∀ x ∈ s, f x ≤ f x₀ := by
  classical
  let vals : Finset ℕ := (Finset.range (B + 1)).filter (fun k => ∃ x ∈ s, f x = k)
  have hne : vals.Nonempty := by
    rcases hs with ⟨x, hx⟩
    exact ⟨f x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hb x hx)), x, hx, rfl⟩⟩
  let m := vals.max' hne
  have hm_mem : m ∈ vals := Finset.max'_mem vals hne
  obtain ⟨x₀, hx₀, hfx₀⟩ := (Finset.mem_filter.mp hm_mem).2
  refine ⟨x₀, hx₀, fun x hx => ?_⟩
  rw [hfx₀]
  exact Finset.le_max' vals (f x)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hb x hx)), x, hx, rfl⟩)

lemma nc_card_lb {δ η : ℝ} {T : Finset P} {V : Set S}
    (hδpos : 0 < δ) (hδhalf : δ ≤ 1 / 2) (hnc : NC δ η T V) :
    (1 / 8 : ℝ) * δ ^ η / δ ^ 2 ≤ (T.card : ℝ) := by
  rcases hnc.2.1 with ⟨p₀, hp₀⟩
  obtain ⟨U, x₀, hsub⟩ := tb_subset_prism hδpos p₀
  have hw := hnc.2.2.2.2.2.1 U x₀ (1 + 2 * δ) (2 * δ) (2 * δ)
    (by linarith) (by linarith) (by linarith) {p₀} (Finset.singleton_subset_iff.mpr hp₀)
    (fun p hp => by rw [Finset.mem_singleton.mp hp]; exact hsub)
  rw [Finset.card_singleton, Nat.cast_one] at hw
  have hvol : (1 + 2 * δ) * (2 * δ) * (2 * δ) ≤ 8 * δ ^ 2 := by nlinarith
  have h1 : (1 : ℝ) ≤ δ ^ (-η) * (8 * δ ^ 2) * (T.card : ℝ) := by
    refine hw.trans ?_
    have hnn : 0 ≤ δ ^ (-η) := Real.rpow_nonneg hδpos.le _
    have hmul : δ ^ (-η) * ((1 + 2 * δ) * (2 * δ) * (2 * δ)) ≤ δ ^ (-η) * (8 * δ ^ 2) :=
      mul_le_mul_of_nonneg_left hvol hnn
    exact mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg _)
  have hinv : δ ^ (-η) = (δ ^ η)⁻¹ := Real.rpow_neg hδpos.le _
  rw [hinv] at h1
  have hp1 : 0 < δ ^ η := Real.rpow_pos_of_pos hδpos _
  have hp2 : 0 < δ ^ 2 := sq_pos_of_pos hδpos
  rw [div_le_iff₀ hp2]
  have hmul := mul_le_mul_of_nonneg_left h1 hp1.le
  have hcancel : δ ^ η * ((δ ^ η)⁻¹ * (8 * δ ^ 2) * (T.card : ℝ)) = 8 * ((T.card : ℝ) * δ ^ 2) := by
    field_simp [hp1.ne'] <;> ring
  rw [mul_one, hcancel] at hmul
  linarith

lemma thr_rpow_le_one {K α : ℝ} (hK : 0 < K) (hα : 0 < α) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → K * δ ^ α ≤ 1 := by
  let δ₀ : ℝ := min (1 / 2 : ℝ) ((1 / (K + 1)) ^ (1 / α))
  refine ⟨δ₀, lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _), ?_⟩
  intro δ hδpos hδle
  have hle : δ ≤ (1 / (K + 1)) ^ (1 / α) := hδle.trans (min_le_right _ _)
  have hpow : δ ^ α ≤ 1 / (K + 1) := by
    calc δ ^ α ≤ ((1 / (K + 1)) ^ (1 / α)) ^ α := Real.rpow_le_rpow hδpos.le hle hα.le
      _ = (1 / (K + 1)) ^ ((1 / α) * α) := (Real.rpow_mul (by positivity) _ _).symm
      _ = (1 / (K + 1)) ^ (1 : ℝ) := by congr 1; field_simp [hα.ne']
      _ = 1 / (K + 1) := Real.rpow_one _
  calc K * δ ^ α ≤ K * (1 / (K + 1)) := mul_le_mul_of_nonneg_left hpow hK.le
    _ = K / (K + 1) := by ring
    _ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)

lemma log_inv_le_rpow {δ β : ℝ} (hδ : 0 < δ) (hβ : 0 < β) :
    Real.log (1 / δ) ≤ (1 / β) * δ ^ (-β) := by
  have h1 : Real.log ((1 / δ) ^ β) ≤ (1 / δ) ^ β - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by positivity) _)
  rw [Real.log_rpow (by positivity)] at h1
  have h2 : (1 / δ) ^ β = δ ^ (-β) := by
    rw [one_div, Real.inv_rpow hδ.le, Real.rpow_neg hδ.le]
  rw [h2] at h1
  have h3 : β * Real.log (1 / δ) ≤ δ ^ (-β) := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 / β by positivity)
  have hcancel : 1 / β * (β * Real.log (1 / δ)) = Real.log (1 / δ) := by field_simp [hβ.ne']
  rw [hcancel] at h4
  exact h4

lemma exists_ge_of_sum_ge_ennreal {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ≥0∞)
    {c : ℝ} (hc : 0 ≤ c) (hsum : ENNReal.ofReal ((s.card : ℝ) * c) ≤ ∑ a ∈ s, f a) :
    ∃ a ∈ s, ENNReal.ofReal c ≤ f a := by
  by_contra hall; push Not at hall
  have hlt : ∀ a ∈ s, (f a).toReal < c := by
    intro a ha
    have hfin : f a ≠ ⊤ := ne_top_of_lt (hall a ha)
    have hlt' := hall a ha
    rw [← ENNReal.ofReal_toReal hfin] at hlt'
    have hc_pos : 0 < c := by
      by_contra hnot; push Not at hnot
      have hc0 : c = 0 := le_antisymm hnot hc
      rw [hc0, ENNReal.ofReal_zero] at hlt'
      exact not_lt_of_ge bot_le hlt'
    exact (ENNReal.ofReal_lt_ofReal_iff hc_pos).mp hlt'
  have hsum_real : ∑ a ∈ s, (f a).toReal < (s.card : ℝ) * c := by
    calc ∑ a ∈ s, (f a).toReal < ∑ _a ∈ s, c := Finset.sum_lt_sum_of_nonempty hs hlt
      _ = (s.card : ℝ) * c := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsum_eq : ∑ a ∈ s, f a = ENNReal.ofReal (∑ a ∈ s, (f a).toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => ENNReal.toReal_nonneg)]
    exact Finset.sum_congr rfl fun a ha => (ENNReal.ofReal_toReal (ne_top_of_lt (hall a ha))).symm
  rw [hsum_eq] at hsum
  have hle := (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun a _ => ENNReal.toReal_nonneg)).mp hsum
  linarith

lemma setLIntegral_zero_of_forall {s : Set S} (hs : MeasurableSet s) {f : S → ℝ≥0∞}
    (h : ∀ x ∈ s, f x = 0) : ∫⁻ x in s, f x = 0 := by
  rw [setLIntegral_congr_fun hs (g := fun _ => 0) (fun x hx => h x hx)]
  simp

set_option maxHeartbeats 4000000 in
/-- Step 1 of H3: dyadic pigeonholing on plany multiplicity `m_q(x) ∈ [2^j, 2^(j+1))`. -/
lemma dyadic_pigeonhole_K
    {δ ρ mass₀ : ℝ} {J : ℕ} (hδ : 0 ≤ δ) (hJ : 1 ≤ J) (hmass₀ : 0 ≤ mass₀)
    {T Q : Finset P} {V : Set S} {n : S → D} {Tof : P → Finset P}
    (hV : MeasurableSet V) (hn : Measurable n)
    (hTof_sub : ∀ q ∈ Q, Tof q ⊆ T)
    (hTof_in : ∀ q ∈ Q, ∀ p ∈ Tof q, tb δ p ⊆ tb (ρ / 4) q)
    (hJ_gt : T.card < 2 ^ J)
    (hmass : ENNReal.ofReal mass₀ ≤
      ∑ q ∈ Q, ∫⁻ x in V, ∑ p ∈ Tof q,
        if |⟪(p.1 : S), (n x : S)⟫| ≤ ρ then (tb δ p).indicator (1 : S → ℝ≥0∞) x else 0) :
    ∃ (j : ℕ) (Sq : P → Set S),
      j < J ∧
      (∀ q ∈ Q, MeasurableSet (Sq q)) ∧
      (∀ q ∈ Q, Sq q ⊆ V ∩ tb (ρ / 4) q) ∧
      (∀ q ∈ Q, ∀ x ∈ Sq q, |⟪(q.1 : S), (n x : S)⟫| ≤ 2 * ρ) ∧
      (∀ q ∈ Q, ∀ A, MeasurableSet A →
        ENNReal.ofReal ((2 : ℝ) ^ j) * volume (Sq q ∩ A) ≤
          ∑ p ∈ Tof q, volume (tb δ p ∩ (Sq q ∩ A))) ∧
      ENNReal.ofReal (mass₀ / (J : ℝ)) ≤
        ∑ q ∈ Q, ENNReal.ofReal (2 * (2 : ℝ) ^ j) * volume (Sq q) := by
  classical
  let mq (q : P) (x : S) : ℕ :=
    ((Tof q).filter (fun p => x ∈ tb δ p ∧ |⟪(p.1 : S), (n x : S)⟫| ≤ ρ)).card
  have hterm_meas : ∀ p : P, Measurable (fun x : S =>
      if x ∈ tb δ p ∧ |⟪(p.1 : S), (n x : S)⟫| ≤ ρ then (1 : ℕ) else 0) := by
    intro p
    have hcond : MeasurableSet {x : S | x ∈ tb δ p ∧ |⟪(p.1 : S), (n x : S)⟫| ≤ ρ} := by
      have hcont : Continuous (fun d : D => |⟪(p.1 : S), (d : S)⟫|) :=
        (continuous_const.inner continuous_subtype_val).abs
      exact (measurableSet_tb δ p).inter (measurableSet_Iic.preimage (hcont.measurable.comp hn))
    exact Measurable.ite hcond measurable_const measurable_const
  have hmq_meas : ∀ q : P, Measurable (mq q) := by
    intro q
    have heq : mq q = fun x => ∑ p ∈ Tof q,
        if x ∈ tb δ p ∧ |⟪(p.1 : S), (n x : S)⟫| ≤ ρ then (1 : ℕ) else 0 := by
      funext x; simp only [mq, Finset.card_filter]
    rw [heq]
    exact Finset.measurable_sum (Tof q) (fun p _ => hterm_meas p)
  have hmq_eq : ∀ q x,
      (∑ p ∈ Tof q, if |⟪(p.1 : S), (n x : S)⟫| ≤ ρ then (tb δ p).indicator (1 : S → ℝ≥0∞) x else 0) =
        (mq q x : ℝ≥0∞) := by
    intro q x
    simp only [mq, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h1 : x ∈ tb δ p <;> by_cases h2 : |⟪(p.1 : S), (n x : S)⟫| ≤ ρ <;>
      simp [Set.indicator, h1, h2]
  let Sj (j : ℕ) (q : P) : Set S := {x ∈ V | 2 ^ j ≤ mq q x ∧ mq q x < 2 ^ (j + 1)}
  have hSj_meas : ∀ j q, MeasurableSet (Sj j q) := by
    intro j q
    have heq : Sj j q = V ∩ (mq q ⁻¹' Set.Ico (2 ^ j) (2 ^ (j + 1))) := by
      exact Set.ext fun x => Iff.rfl
    rw [heq]
    exact hV.inter ((MeasurableSet.of_discrete).preimage (hmq_meas q))
  have hSj_disj : ∀ q, Set.PairwiseDisjoint (Finset.range J : Set ℕ) (fun j => Sj j q) := by
    intro q i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hi hj
    have hi1 : 2 ^ i ≤ mq q x ∧ mq q x < 2 ^ (i + 1) := hi.2
    have hj1 : 2 ^ j ≤ mq q x ∧ mq q x < 2 ^ (j + 1) := hj.2
    have hlt : i < j ∨ j < i := lt_or_gt_of_ne hij
    rcases hlt with h | h
    · have : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) h
      omega
    · have : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h
      omega
  have hmq_sum : ∀ q ∈ Q,
      (∫⁻ x in V, (mq q x : ℝ≥0∞)) = ∑ j ∈ Finset.range J, ∫⁻ x in Sj j q, (mq q x : ℝ≥0∞) := by
    intro q hq
    let U : Set S := ⋃ j ∈ Finset.range J, Sj j q
    have hU_sub : U ⊆ V := by
      rintro x hx; simp only [U, Set.mem_iUnion] at hx; rcases hx with ⟨_, _, hx'⟩; exact hx'.1
    have hU_eq : ∫⁻ x in V, (mq q x : ℝ≥0∞) = ∫⁻ x in U, (mq q x : ℝ≥0∞) := by
      have hzero : ∀ x ∈ V \ U, (mq q x : ℝ≥0∞) = 0 := by
        rintro x ⟨hxV, hxnot⟩
        have hm0 : mq q x = 0 := by
          by_contra hne
          have hpos : 0 < mq q x := Nat.pos_of_ne_zero hne
          have hltJ : mq q x < 2 ^ J :=
            lt_of_le_of_lt ((Finset.card_filter_le _ _).trans (Finset.card_le_card (hTof_sub q hq))) hJ_gt
          let k := Nat.log 2 (mq q x)
          have hk_lt : k < J := (Nat.log_lt_iff_lt_pow (by norm_num) hne).mpr hltJ
          have hk_ge : 2 ^ k ≤ mq q x := Nat.pow_log_le_self 2 hne
          have hk_ub : mq q x < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (mq q x)
          exact hxnot (Set.mem_biUnion (Finset.mem_range.mpr hk_lt) ⟨hxV, hk_ge, hk_ub⟩)
        simp [hm0]
      have hsplit : V = U ∪ (V \ U) := (Set.union_diff_cancel hU_sub).symm
      rw [hsplit, lintegral_union (hV.diff (Finset.measurableSet_biUnion _ fun j _ => hSj_meas j q))
        disjoint_sdiff_self_right]
      have hz : ∫⁻ x in V \ U, (mq q x : ℝ≥0∞) = 0 := by
        exact setLIntegral_zero_of_forall
          (hV.diff (Finset.measurableSet_biUnion _ fun j _ => hSj_meas j q)) hzero
      rw [hz, add_zero]
    rw [hU_eq, lintegral_biUnion_finset (hSj_disj q) (fun j _ => hSj_meas j q)]
  have hsum_swap : ENNReal.ofReal mass₀ ≤
      ∑ j ∈ Finset.range J, ∑ q ∈ Q, ∫⁻ x in Sj j q, (mq q x : ℝ≥0∞) := by
    calc ENNReal.ofReal mass₀
        ≤ ∑ q ∈ Q, ∫⁻ x in V, (mq q x : ℝ≥0∞) := by
            refine hmass.trans_eq (Finset.sum_congr rfl fun q _ => ?_)
            exact lintegral_congr fun x => hmq_eq q x
      _ = ∑ q ∈ Q, ∑ j ∈ Finset.range J, ∫⁻ x in Sj j q, (mq q x : ℝ≥0∞) :=
            Finset.sum_congr rfl hmq_sum
      _ = ∑ j ∈ Finset.range J, ∑ q ∈ Q, ∫⁻ x in Sj j q, (mq q x : ℝ≥0∞) := Finset.sum_comm
  have hJp : (0 : ℝ) < (J : ℝ) := by positivity
  have hsum_card : ENNReal.ofReal (((Finset.range J).card : ℝ) * (mass₀ / (J : ℝ))) ≤
      ∑ j ∈ Finset.range J, ∑ q ∈ Q, ∫⁻ x in Sj j q, (mq q x : ℝ≥0∞) := by
    rw [Finset.card_range, mul_div_cancel₀ _ hJp.ne']
    exact hsum_swap
  obtain ⟨j, hj_mem, hj_win⟩ := exists_ge_of_sum_ge_ennreal (Finset.range J)
    (Finset.nonempty_range_iff.mpr (by omega))
    (fun j => ∑ q ∈ Q, ∫⁻ x in Sj j q, (mq q x : ℝ≥0∞))
    (by positivity) hsum_card
  refine ⟨j, Sj j, Finset.mem_range.mp hj_mem, fun q _ => hSj_meas j q, ?_, ?_, ?_, ?_⟩
  · intro q hq x hx
    refine ⟨hx.1, ?_⟩
    have hpos : 0 < mq q x := lt_of_lt_of_le (Nat.pow_pos (by norm_num)) hx.2.1
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    have hp' := Finset.mem_filter.mp hp
    exact hTof_in q hq p hp'.1 hp'.2.1
  · intro q hq x hx
    have hpos : 0 < mq q x := lt_of_lt_of_le (Nat.pow_pos (by norm_num)) hx.2.1
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    have hp' := Finset.mem_filter.mp hp
    exact tube_angle_close hδ (hTof_in q hq p hp'.1) (n x) hp'.2.2
  · intro q _ A hA
    have hmeas_SA : MeasurableSet (Sj j q ∩ A) := (hSj_meas j q).inter hA
    have h1 : ENNReal.ofReal ((2 : ℝ) ^ j) * volume (Sj j q ∩ A) ≤
        ∫⁻ x in Sj j q ∩ A, (mq q x : ℝ≥0∞) := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono' hmeas_SA fun x hx => ?_
      have hcast : ENNReal.ofReal ((2 : ℝ) ^ j) = ((2 ^ j : ℕ) : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_natCast]; congr 1; push_cast; rfl
      rw [hcast]
      exact_mod_cast hx.1.2.1
    refine h1.trans ?_
    have h2 : ∫⁻ x in Sj j q ∩ A, (mq q x : ℝ≥0∞) ≤
        ∫⁻ x in Sj j q ∩ A, ∑ p ∈ Tof q, (tb δ p).indicator (1 : S → ℝ≥0∞) x := by
      refine lintegral_mono fun x => ?_
      rw [← hmq_eq q x]
      refine Finset.sum_le_sum fun p _ => ?_
      split_ifs
      · exact le_rfl
      · exact bot_le
    refine h2.trans ?_
    rw [lintegral_finsetSum (Tof q) (f := fun p x => (tb δ p).indicator (1 : S → ℝ≥0∞) x)
      (fun p _ => measurable_const.indicator (measurableSet_tb δ p))]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [lintegral_indicator_one (measurableSet_tb δ p), Measure.restrict_apply (measurableSet_tb δ p)]
  · refine hj_win.trans (Finset.sum_le_sum fun q _ => ?_)
    rw [← setLIntegral_const]
    refine setLIntegral_mono' (hSj_meas j q) fun x hx => ?_
    have hcast : ENNReal.ofReal (2 * (2 : ℝ) ^ j) = ((2 ^ (j + 1) : ℕ) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast]; congr 1; push_cast; ring
    rw [hcast]
    exact_mod_cast hx.2.2.le

set_option maxHeartbeats 4000000 in
/-- Step 2 of H3: grid of `(ρ/10)`-cubes covering `[-4,4)^3` and dyadic pigeonholing on density
`λ = 2^(-(i+1))`. -/
lemma dyadic_grid_density
    {ρ K mass₁ : ℝ} {I : ℕ} (hρpos : 0 < ρ) (hρle : ρ ≤ 1 / 4) (hK : 1 ≤ K)
    (hmass₁ : 0 ≤ mass₁) (hI : 1 ≤ I)
    {Q : Finset P} {V : Set S} {Sq : P → Set S}
    (hQbd : ∀ q ∈ Q, ‖q.2‖ ≤ 2)
    (hSq_meas : ∀ q ∈ Q, MeasurableSet (Sq q))
    (hSq_sub : ∀ q ∈ Q, Sq q ⊆ V ∩ tb (ρ / 4) q)
    (hmass : ENNReal.ofReal mass₁ ≤ ∑ q ∈ Q, ENNReal.ofReal (2 * K) * volume (Sq q))
    (htail : 2 * K * (Q.card : ℝ) * 729 * (2 : ℝ) ^ (-(I : ℝ)) ≤ mass₁ / 2) :
    let s : ℝ := ρ / 10
    let V_K : Set S := ⋃ q ∈ Q, Sq q
    ∃ (lam : ℝ) (G : Finset (ℕ × ℕ × ℕ)),
      0 < lam ∧ lam ≤ 1 / 2 ∧
      let x₀ : ℕ × ℕ × ℕ → S := fun idx =>
        WithLp.toLp 2 ![-4 + (idx.1 : ℝ) * s, -4 + (idx.2.1 : ℝ) * s, -4 + (idx.2.2 : ℝ) * s]
      let B : ℕ × ℕ × ℕ → Set S := fun idx =>
        {x : S | ∀ i : Fin 3, x i ∈ Ico (x₀ idx i) (x₀ idx i + s)}
      let W : Set S := ⋃ idx ∈ G, B idx
      Set.PairwiseDisjoint (G : Set (ℕ × ℕ × ℕ)) B ∧
      MeasurableSet W ∧
      ENNReal.ofReal lam * volume W ≤ volume V ∧
      (∀ idx ∈ G, ENNReal.ofReal (lam * s ^ 3) ≤ volume (B idx ∩ V_K) ∧
        volume (B idx ∩ V_K) ≤ ENNReal.ofReal (2 * lam * s ^ 3)) ∧
      ENNReal.ofReal (mass₁ / (2 * (I : ℝ))) ≤
        ∑ q ∈ Q, ENNReal.ofReal (2 * K) * volume (Sq q ∩ W) := by
  classical
  intro s V_K
  have hs_pos : 0 < s := by dsimp [s]; positivity
  let Ng : ℕ := Nat.ceil (8 / s) + 1
  have hNg_ge : 8 / s ≤ (Ng : ℝ) := by
    dsimp [Ng]; push_cast; linarith [Nat.le_ceil (8 / s)]
  have hNg_le : (Ng : ℝ) * s ≤ 9 := by
    dsimp [Ng]; push_cast
    have h1 : (Nat.ceil (8 / s) : ℝ) < 8 / s + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (Nat.ceil (8 / s) : ℝ) + 1 ≤ 8 / s + 2 := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hs_pos.le
    have h4 : (8 / s + 2) * s = 8 + 2 * s := by field_simp [hs_pos.ne']
    rw [h4] at h3
    dsimp [s] at h3 ⊢; linarith
  let Gall : Finset (ℕ × ℕ × ℕ) := Finset.range Ng ×ˢ (Finset.range Ng ×ˢ Finset.range Ng)
  let x₀ : ℕ × ℕ × ℕ → S := fun idx =>
    WithLp.toLp 2 ![-4 + (idx.1 : ℝ) * s, -4 + (idx.2.1 : ℝ) * s, -4 + (idx.2.2 : ℝ) * s]
  let B : ℕ × ℕ × ℕ → Set S := fun idx =>
    {x : S | ∀ i : Fin 3, x i ∈ Ico (x₀ idx i) (x₀ idx i + s)}
  have hB_meas : ∀ idx, MeasurableSet (B idx) := fun idx => measurableSet_cube_Ico (x₀ idx) s
  have hB_vol : ∀ idx, volume (B idx) = ENNReal.ofReal (s ^ 3) := fun idx =>
    volume_cube_Ico (x₀ idx) hs_pos.le
  have hB_disj : Set.PairwiseDisjoint (Gall : Set (ℕ × ℕ × ℕ)) B := by
    intro a _ b _ hab
    rw [Function.onFun, Set.disjoint_left]
    intro x hxa hxb
    apply hab
    have hcoord : ∀ (k₁ k₂ : ℕ) (v : ℝ),
        v ∈ Ico (-4 + (k₁ : ℝ) * s) (-4 + (k₁ : ℝ) * s + s) →
        v ∈ Ico (-4 + (k₂ : ℝ) * s) (-4 + (k₂ : ℝ) * s + s) → k₁ = k₂ := by
      intro k₁ k₂ v h1 h2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
        have := mul_le_mul_of_nonneg_right hle hs_pos.le
        linarith [h1.2, h2.1]
      · have hle : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
        have := mul_le_mul_of_nonneg_right hle hs_pos.le
        linarith [h2.2, h1.1]
    have hc0 : a.1 = b.1 := hcoord a.1 b.1 (x 0) (by simpa [B, x₀] using hxa 0) (by simpa [B, x₀] using hxb 0)
    have hc1 : a.2.1 = b.2.1 := hcoord a.2.1 b.2.1 (x 1) (by simpa [B, x₀] using hxa 1) (by simpa [B, x₀] using hxb 1)
    have hc2 : a.2.2 = b.2.2 := hcoord a.2.2 b.2.2 (x 2) (by simpa [B, x₀] using hxa 2) (by simpa [B, x₀] using hxb 2)
    ext <;> assumption
  have hcov_tb : ∀ q ∈ Q, tb (ρ / 4) q ⊆ ⋃ idx ∈ Gall, B idx := by
    intro q hq x ⟨t, ht, hdist⟩
    have hx_norm : ‖x‖ < 4 := by
      have h1 : ‖x - (q.2 + t • (q.1 : S))‖ ≤ ρ / 4 := by rwa [← dist_eq_norm]
      have h2 : ‖q.2 + t • (q.1 : S)‖ ≤ 3 := by
        calc ‖q.2 + t • (q.1 : S)‖ ≤ ‖q.2‖ + ‖t • (q.1 : S)‖ := norm_add_le _ _
          _ ≤ 2 + |t| * 1 := by rw [norm_smul, Real.norm_eq_abs, show ‖(q.1 : S)‖ = 1 by simp]; linarith [hQbd q hq]
          _ = 2 + t := by rw [abs_of_nonneg ht.1, mul_one]
          _ ≤ 3 := by linarith [ht.2]
      have h3 : ‖x‖ ≤ ‖x - (q.2 + t • (q.1 : S))‖ + ‖q.2 + t • (q.1 : S)‖ := by
        simpa [sub_add_cancel] using norm_add_le (x - (q.2 + t • (q.1 : S))) (q.2 + t • (q.1 : S))
      linarith
    have hxi : ∀ i : Fin 3, -4 ≤ x i ∧ x i < 4 := fun i => by
      have habs : |x i| < 4 := lt_of_le_of_lt (PiLp.norm_apply_le x i) hx_norm
      exact ⟨(abs_lt.mp habs).1.le, (abs_lt.mp habs).2⟩
    let k (i : Fin 3) : ℕ := Nat.floor ((x i + 4) / s)
    have hk_lt : ∀ i : Fin 3, k i < Ng := fun i => by
      have h1 : ((k i : ℕ) : ℝ) ≤ (x i + 4) / s := Nat.floor_le (div_nonneg (by linarith [(hxi i).1]) hs_pos.le)
      have h2 : (x i + 4) / s < 8 / s := div_lt_div_of_pos_right (by linarith [(hxi i).2]) hs_pos
      have h3 : ((k i : ℕ) : ℝ) < (Ng : ℝ) := lt_of_le_of_lt h1 (lt_of_lt_of_le h2 hNg_ge)
      exact_mod_cast h3
    have hk_mem : ∀ i : Fin 3, x i ∈ Ico (-4 + (k i : ℝ) * s) (-4 + (k i : ℝ) * s + s) := fun i => by
      have hfl : ((k i : ℕ) : ℝ) ≤ (x i + 4) / s := Nat.floor_le (div_nonneg (by linarith [(hxi i).1]) hs_pos.le)
      have hlt : (x i + 4) / s < ((k i : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
      have h1 := mul_le_mul_of_nonneg_right hfl hs_pos.le
      have h2 := mul_lt_mul_of_pos_right hlt hs_pos
      rw [div_mul_cancel₀ _ hs_pos.ne'] at h1 h2
      exact ⟨by linarith, by linarith⟩
    refine Set.mem_iUnion₂.mpr ⟨(k 0, k 1, k 2), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hk_lt 0),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hk_lt 1), Finset.mem_range.mpr (hk_lt 2)⟩⟩, ?_⟩
    intro i; fin_cases i
    · simpa [x₀] using hk_mem 0
    · simpa [x₀] using hk_mem 1
    · simpa [x₀] using hk_mem 2
  have hVK_meas : MeasurableSet V_K := Finset.measurableSet_biUnion Q fun q hq => hSq_meas q hq
  have hVK_sub_V : V_K ⊆ V := by
    rintro x hx; simp only [V_K, Set.mem_iUnion] at hx; rcases hx with ⟨q, hq, hxq⟩; exact (hSq_sub q hq hxq).1
  let Gtail : Finset (ℕ × ℕ × ℕ) :=
    Gall.filter fun idx => volume (B idx ∩ V_K) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(I : ℝ)) * s ^ 3)
  let Gi (i : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    Gall.filter fun idx =>
      ENNReal.ofReal ((2 : ℝ) ^ (-((i + 1 : ℕ) : ℝ)) * s ^ 3) < volume (B idx ∩ V_K) ∧
      volume (B idx ∩ V_K) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ)) * s ^ 3)
  have hGall_part : ∀ idx ∈ Gall, idx ∈ Gtail ∨ ∃ i ∈ Finset.range I, idx ∈ Gi i := by
    intro idx hidx
    by_cases ht : volume (B idx ∩ V_K) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(I : ℝ)) * s ^ 3)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hidx, ht⟩)
    · right
      push Not at ht
      have hle0 : volume (B idx ∩ V_K) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(0 : ℝ)) * s ^ 3) := by
        simp only [neg_zero, Real.rpow_zero, one_mul, ← hB_vol idx]
        exact measure_mono Set.inter_subset_left
      let S_idx : Finset ℕ := (Finset.range (I + 1)).filter fun k =>
        volume (B idx ∩ V_K) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ)) * s ^ 3)
      have h0_mem : 0 ∈ S_idx := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using hle0⟩
      let i := S_idx.max' ⟨0, h0_mem⟩
      have hi_mem : i ∈ S_idx := Finset.max'_mem S_idx ⟨0, h0_mem⟩
      have hi_le : volume (B idx ∩ V_K) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ)) * s ^ 3) :=
        (Finset.mem_filter.mp hi_mem).2
      have hi_lt : i < I := by
        have hleI : i ≤ I := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi_mem).1)
        refine lt_of_le_of_ne hleI fun heq => ?_
        rw [heq] at hi_le
        exact not_lt_of_ge hi_le ht
      have hi_gt : ENNReal.ofReal ((2 : ℝ) ^ (-((i + 1 : ℕ) : ℝ)) * s ^ 3) < volume (B idx ∩ V_K) := by
        by_contra hnot; push Not at hnot
        have hmem1 : i + 1 ∈ S_idx :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnot⟩
        have hle1 : i + 1 ≤ i := Finset.le_max' S_idx (i + 1) hmem1
        omega
      exact ⟨i, Finset.mem_range.mpr hi_lt, Finset.mem_filter.mpr ⟨hidx, hi_gt, hi_le⟩⟩
  have hSq_decomp : ∀ q ∈ Q,
      volume (Sq q) ≤ volume (Sq q ∩ ⋃ idx ∈ Gtail, B idx) +
        ∑ i ∈ Finset.range I, volume (Sq q ∩ ⋃ idx ∈ Gi i, B idx) := by
    intro q hq
    have hsub : Sq q ⊆ (Sq q ∩ ⋃ idx ∈ Gtail, B idx) ∪
        ⋃ i ∈ Finset.range I, (Sq q ∩ ⋃ idx ∈ Gi i, B idx) := by
      intro x hx
      have hxG : x ∈ ⋃ idx ∈ Gall, B idx := hcov_tb q hq (hSq_sub q hq hx).2
      simp only [Set.mem_iUnion] at hxG
      rcases hxG with ⟨idx, hidx, hxB⟩
      rcases hGall_part idx hidx with ht | ⟨i, hi, hgi⟩
      · exact Or.inl ⟨hx, Set.mem_biUnion ht hxB⟩
      · exact Or.inr (Set.mem_biUnion hi ⟨hx, Set.mem_biUnion hgi hxB⟩)
    calc volume (Sq q)
        ≤ volume ((Sq q ∩ ⋃ idx ∈ Gtail, B idx) ∪
            ⋃ i ∈ Finset.range I, (Sq q ∩ ⋃ idx ∈ Gi i, B idx)) := measure_mono hsub
      _ ≤ volume (Sq q ∩ ⋃ idx ∈ Gtail, B idx) +
            volume (⋃ i ∈ Finset.range I, (Sq q ∩ ⋃ idx ∈ Gi i, B idx)) := measure_union_le _ _
      _ ≤ volume (Sq q ∩ ⋃ idx ∈ Gtail, B idx) +
            ∑ i ∈ Finset.range I, volume (Sq q ∩ ⋃ idx ∈ Gi i, B idx) :=
            add_le_add le_rfl (measure_biUnion_finset_le _ _)
  have htail_vol : ∑ q ∈ Q, ENNReal.ofReal (2 * K) * volume (Sq q ∩ ⋃ idx ∈ Gtail, B idx) ≤
      ENNReal.ofReal (mass₁ / 2) := by
    have hstep : ∀ q ∈ Q, volume (Sq q ∩ ⋃ idx ∈ Gtail, B idx) ≤
        ENNReal.ofReal (729 * (2 : ℝ) ^ (-(I : ℝ))) := by
      intro q hq
      have h1 : volume (Sq q ∩ ⋃ idx ∈ Gtail, B idx) ≤ volume (V_K ∩ ⋃ idx ∈ Gtail, B idx) :=
        measure_mono (Set.inter_subset_inter_left _ (Set.subset_biUnion_of_mem hq))
      have h2 : V_K ∩ ⋃ idx ∈ Gtail, B idx = ⋃ idx ∈ Gtail, (B idx ∩ V_K) := by
        rw [Set.inter_iUnion₂]; exact Set.iUnion₂_congr fun idx _ => Set.inter_comm _ _
      rw [h2] at h1
      calc volume (Sq q ∩ ⋃ idx ∈ Gtail, B idx)
          ≤ volume (⋃ idx ∈ Gtail, (B idx ∩ V_K)) := h1
        _ ≤ ∑ idx ∈ Gtail, volume (B idx ∩ V_K) := measure_biUnion_finset_le _ _
        _ ≤ ∑ _idx ∈ Gtail, ENNReal.ofReal ((2 : ℝ) ^ (-(I : ℝ)) * s ^ 3) :=
              Finset.sum_le_sum fun idx hidx => (Finset.mem_filter.mp hidx).2
        _ = ENNReal.ofReal ((Gtail.card : ℝ) * ((2 : ℝ) ^ (-(I : ℝ)) * s ^ 3)) := by
              rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
                ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (729 * (2 : ℝ) ^ (-(I : ℝ))) := by
              apply ENNReal.ofReal_le_ofReal
              have hcard : (Gtail.card : ℝ) ≤ (Ng : ℝ) ^ 3 := by
                have hle : Gtail.card ≤ Gall.card := Finset.card_le_card (Finset.filter_subset _ _)
                have heq : Gall.card = Ng ^ 3 := by
                  simp [Gall, Finset.card_product, Finset.card_range]; ring
                exact_mod_cast hle.trans_eq heq
              have hprod : (Gtail.card : ℝ) * s ^ 3 ≤ 729 := by
                calc (Gtail.card : ℝ) * s ^ 3 ≤ (Ng : ℝ) ^ 3 * s ^ 3 :=
                      mul_le_mul_of_nonneg_right hcard (by positivity)
                  _ = ((Ng : ℝ) * s) ^ 3 := by ring
                  _ ≤ 9 ^ 3 := pow_le_pow_left₀ (by positivity) hNg_le 3
                  _ = 729 := by norm_num
              calc (Gtail.card : ℝ) * ((2 : ℝ) ^ (-(I : ℝ)) * s ^ 3)
                  = ((Gtail.card : ℝ) * s ^ 3) * (2 : ℝ) ^ (-(I : ℝ)) := by ring
                _ ≤ 729 * (2 : ℝ) ^ (-(I : ℝ)) :=
                    mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg (by norm_num) _)
    calc ∑ q ∈ Q, ENNReal.ofReal (2 * K) * volume (Sq q ∩ ⋃ idx ∈ Gtail, B idx)
        ≤ ∑ _q ∈ Q, ENNReal.ofReal (2 * K) * ENNReal.ofReal (729 * (2 : ℝ) ^ (-(I : ℝ))) :=
            Finset.sum_le_sum fun q hq => mul_le_mul' le_rfl (hstep q hq)
      _ = ENNReal.ofReal (2 * K * (Q.card : ℝ) * 729 * (2 : ℝ) ^ (-(I : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            congr 1; ring
      _ ≤ ENNReal.ofReal (mass₁ / 2) := ENNReal.ofReal_le_ofReal htail
  have hmain_sum : ENNReal.ofReal (mass₁ / 2) ≤
      ∑ i ∈ Finset.range I, ∑ q ∈ Q, ENNReal.ofReal (2 * K) * volume (Sq q ∩ ⋃ idx ∈ Gi i, B idx) := by
    have hcomb : ENNReal.ofReal mass₁ ≤ ENNReal.ofReal (mass₁ / 2) +
        ∑ i ∈ Finset.range I, ∑ q ∈ Q, ENNReal.ofReal (2 * K) * volume (Sq q ∩ ⋃ idx ∈ Gi i, B idx) := by
      calc ENNReal.ofReal mass₁
          ≤ ∑ q ∈ Q, ENNReal.ofReal (2 * K) * volume (Sq q) := hmass
        _ ≤ ∑ q ∈ Q, ENNReal.ofReal (2 * K) *
              (volume (Sq q ∩ ⋃ idx ∈ Gtail, B idx) +
              ∑ i ∈ Finset.range I, volume (Sq q ∩ ⋃ idx ∈ Gi i, B idx)) :=
              Finset.sum_le_sum fun q hq => mul_le_mul' le_rfl (hSq_decomp q hq)
        _ = (∑ q ∈ Q, ENNReal.ofReal (2 * K) * volume (Sq q ∩ ⋃ idx ∈ Gtail, B idx)) +
              ∑ i ∈ Finset.range I, ∑ q ∈ Q, ENNReal.ofReal (2 * K) * volume (Sq q ∩ ⋃ idx ∈ Gi i, B idx) := by
              simp_rw [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
              rw [Finset.sum_comm]
        _ ≤ ENNReal.ofReal (mass₁ / 2) +
              ∑ i ∈ Finset.range I, ∑ q ∈ Q, ENNReal.ofReal (2 * K) * volume (Sq q ∩ ⋃ idx ∈ Gi i, B idx) :=
              add_le_add htail_vol le_rfl
    have hsplit : ENNReal.ofReal mass₁ = ENNReal.ofReal (mass₁ / 2) + ENNReal.ofReal (mass₁ / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    rw [hsplit] at hcomb
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hcomb
  have hIp : (0 : ℝ) < (I : ℝ) := by positivity
  have hsum_card : ENNReal.ofReal (((Finset.range I).card : ℝ) * (mass₁ / (2 * (I : ℝ)))) ≤
      ∑ i ∈ Finset.range I, ∑ q ∈ Q, ENNReal.ofReal (2 * K) * volume (Sq q ∩ ⋃ idx ∈ Gi i, B idx) := by
    rw [Finset.card_range]
    have heq : (I : ℝ) * (mass₁ / (2 * (I : ℝ))) = mass₁ / 2 := by field_simp [hIp.ne']
    rw [heq]; exact hmain_sum
  obtain ⟨i, hi_mem, hi_win⟩ := exists_ge_of_sum_ge_ennreal (Finset.range I)
    (Finset.nonempty_range_iff.mpr (by omega))
    (fun i => ∑ q ∈ Q, ENNReal.ofReal (2 * K) * volume (Sq q ∩ ⋃ idx ∈ Gi i, B idx))
    (by positivity) hsum_card
  let lam : ℝ := (2 : ℝ) ^ (-((i + 1 : ℕ) : ℝ))
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos (by norm_num) _
  have hlam_le : lam ≤ 1 / 2 := by
    dsimp [lam]
    have h1 : (-((i + 1 : ℕ) : ℝ)) ≤ -1 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i]
    calc (2 : ℝ) ^ (-((i + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      _ = 1 / 2 := by norm_num
  have h2lam : 2 * lam = (2 : ℝ) ^ (-(i : ℝ)) := by
    dsimp [lam]
    have h1 : (-(i : ℝ)) = 1 + (-((i + 1 : ℕ) : ℝ)) := by push_cast; ring
    rw [h1, Real.rpow_add (by norm_num), Real.rpow_one]
  have hGi_sub : Gi i ⊆ Gall := Finset.filter_subset _ _
  have hGi_disj : Set.PairwiseDisjoint (Gi i : Set (ℕ × ℕ × ℕ)) B := hB_disj.subset hGi_sub
  refine ⟨lam, Gi i, hlam_pos, hlam_le, hGi_disj,
    Finset.measurableSet_biUnion (Gi i) (fun idx _ => hB_meas idx), ?_, ?_, hi_win⟩
  · -- lam * volume W ≤ volume V
    have hvolW : volume (⋃ idx ∈ Gi i, B idx) = ∑ idx ∈ Gi i, ENNReal.ofReal (s ^ 3) := by
      rw [measure_biUnion_finset hGi_disj (fun idx _ => hB_meas idx)]
      exact Finset.sum_congr rfl fun idx _ => hB_vol idx
    have hdisj_inter : Set.PairwiseDisjoint (Gi i : Set (ℕ × ℕ × ℕ)) (fun idx => B idx ∩ V_K) :=
      hGi_disj.mono fun idx => Set.inter_subset_left
    have hsubV : (⋃ idx ∈ Gi i, (B idx ∩ V_K)) ⊆ V := by
      rintro x hx; simp only [Set.mem_iUnion] at hx
      rcases hx with ⟨_, _, _, hxK⟩; exact hVK_sub_V hxK
    calc ENNReal.ofReal lam * volume (⋃ idx ∈ Gi i, B idx)
        = ∑ idx ∈ Gi i, ENNReal.ofReal (lam * s ^ 3) := by
            rw [hvolW, Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => (ENNReal.ofReal_mul hlam_pos.le).symm
      _ ≤ ∑ idx ∈ Gi i, volume (B idx ∩ V_K) :=
            Finset.sum_le_sum fun idx hidx => (Finset.mem_filter.mp hidx).2.1.le
      _ = volume (⋃ idx ∈ Gi i, (B idx ∩ V_K)) :=
            (measure_biUnion_finset hdisj_inter (fun idx _ => (hB_meas idx).inter hVK_meas)).symm
      _ ≤ volume V := measure_mono hsubV
  · intro idx hidx
    have hf := (Finset.mem_filter.mp hidx).2
    exact ⟨hf.1.le, by rw [h2lam]; exact hf.2⟩

set_option maxHeartbeats 4000000 in
/-- Step 3 of H3: heavy-tube filtering `Q_final`, `NC` at scale `ρ`, and two-case closure via
`hstr` (Case 1: `K * lam ≤ ρ ^ (-η₂ / 2)`) or `hab` (Case 2: `K * lam > ρ ^ (-η₂ / 2)`). -/
lemma dyadic_grid_closure
    {δ ρ ε₂ ε' ε'' η η₁ η₂ μ C K lam : ℝ} {J I : ℕ}
    (hδpos : 0 < δ) (hδhalf : δ ≤ 1 / 2) (hρpos : 0 < ρ) (hρle : ρ ≤ 1 / 4)
    (hC : 0 < C) (hη : 0 < η) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hμ : 0 < μ)
    (hK : 1 ≤ K) (hlam_pos : 0 < lam) (_hlam_le : lam ≤ 1 / 2) (hJ : 1 ≤ J) (hI : 1 ≤ I)
    {T Q : Finset P} {V : Set S} {n : S → D} {Tof : P → Finset P}
    {Sq : P → Set S} {G : Finset (ℕ × ℕ × ℕ)}
    (hnc : NC δ η T V) (hQsub : Q ⊆ T)
    (hQsep : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → ρ ≤ dist (a.1 : S) (b.1 : S) ∨ ρ ≤ dist a.2 b.2)
    (hQcard : (Q.card : ℝ) ≤ δ ^ (-μ) / ρ ^ 2)
    (hTof_sub : ∀ q ∈ Q, Tof q ⊆ T)
    (hTof_disj : Set.PairwiseDisjoint (Q : Set P) Tof)
    (hTof_in : ∀ q ∈ Q, ∀ p ∈ Tof q, tb δ p ⊆ tb (ρ / 4) q)
    (hTof_heavy : ∀ q ∈ Q, (T.card : ℝ) * δ ^ η / (49e12 * (δ ^ (-μ) / ρ ^ 2)) ≤ ((Tof q).card : ℝ))
    (hSq_meas : ∀ q ∈ Q, MeasurableSet (Sq q))
    (hSq_sub : ∀ q ∈ Q, Sq q ⊆ V ∩ tb (ρ / 4) q)
    (hSq_ang : ∀ q ∈ Q, ∀ x ∈ Sq q, |⟪(q.1 : S), (n x : S)⟫| ≤ 2 * ρ)
    (hSq_mult : ∀ q ∈ Q, ∀ A, MeasurableSet A →
      ENNReal.ofReal K * volume (Sq q ∩ A) ≤ ∑ p ∈ Tof q, volume (tb δ p ∩ (Sq q ∩ A)))
    (hG_disj : Set.PairwiseDisjoint (G : Set (ℕ × ℕ × ℕ)) (fun idx =>
      let s := ρ / 10
      let x₀ : S := WithLp.toLp 2 ![-4 + (idx.1 : ℝ) * s, -4 + (idx.2.1 : ℝ) * s, -4 + (idx.2.2 : ℝ) * s]
      {x : S | ∀ i : Fin 3, x i ∈ Ico (x₀ i) (x₀ i + s)}))
    (hV_lb : ENNReal.ofReal lam * volume (⋃ idx ∈ G,
      let s := ρ / 10
      let x₀ : S := WithLp.toLp 2 ![-4 + (idx.1 : ℝ) * s, -4 + (idx.2.1 : ℝ) * s, -4 + (idx.2.2 : ℝ) * s]
      {x : S | ∀ i : Fin 3, x i ∈ Ico (x₀ i) (x₀ i + s)}) ≤ volume V)
    (hB_dens : ∀ idx ∈ G,
      let s := ρ / 10
      let x₀ : S := WithLp.toLp 2 ![-4 + (idx.1 : ℝ) * s, -4 + (idx.2.1 : ℝ) * s, -4 + (idx.2.2 : ℝ) * s]
      let B := {x : S | ∀ i : Fin 3, x i ∈ Ico (x₀ i) (x₀ i + s)}
      volume (B ∩ ⋃ q ∈ Q, Sq q) ≤ ENNReal.ofReal (2 * lam * s ^ 3))
    (hW_mass : ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 3e12 / (J : ℝ) / (2 * (I : ℝ))) ≤
      ∑ q ∈ Q, ENNReal.ofReal (2 * K) * volume (Sq q ∩ ⋃ idx ∈ G,
        let s := ρ / 10
        let x₀ : S := WithLp.toLp 2 ![-4 + (idx.1 : ℝ) * s, -4 + (idx.2.1 : ℝ) * s, -4 + (idx.2.2 : ℝ) * s]
        {x : S | ∀ i : Fin 3, x i ∈ Ico (x₀ i) (x₀ i + s)}))
    (hloc : ∀ q ∈ Q, ∀ A, MeasurableSet A →
      ENNReal.ofReal (δ ^ (3 * η + 2 * μ) * ((Tof q).card : ℝ) * δ ^ 2) ≤
        ∑ p ∈ Tof q, volume (tb δ p ∩ A) →
      ENNReal.ofReal (C * 64 * ρ ^ 2 * (δ / (4 * ρ)) ^ ε') ≤ volume A)
    (hab : ∀ Q' ⊆ Q, ∀ W, NC ρ η₁ Q' W → ENNReal.ofReal (C * ρ ^ ε') ≤ volume W)
    (hstr : ∀ Q' ⊆ Q, ∀ W, NC ρ η₂ Q' W → SP ρ η₂ Q' W → ENNReal.ofReal (C * ρ ^ ε₂) ≤ volume W)
    (hnum_loc : 24e12 * (J : ℝ) * (I : ℝ) * δ ^ (η + μ) ≤ 1)
    (hnum_card1 : δ ^ (-μ) ≤ ρ ^ (-η₁)) (hnum_card2 : δ ^ (-μ) ≤ ρ ^ (-η₂))
    (hnum_wolff1 : (49e12 * 192e12 * (J : ℝ) * (I : ℝ)) * δ ^ (-4 * η - μ) ≤ ρ ^ (-η₁))
    (hnum_wolff2 : (49e12 * 192e12 * (J : ℝ) * (I : ℝ)) * δ ^ (-4 * η - μ) ≤ ρ ^ (-η₂))
    (hnum_shade1 : ρ ^ η₁ ≤ δ ^ (3 * η + 2 * μ) / 800)
    (hnum_shade2 : ρ ^ η₂ ≤ δ ^ (3 * η + 2 * μ) / 800)
    (hnum_ang : 2 * ρ ≤ ρ ^ (1 - η₂))
    (hnum_sp : 384e12 * (J : ℝ) * (I : ℝ) * ρ ^ (η₂ / 2) * δ ^ (-2 * η - μ) ≤ 1)
    (hnum_case1 : δ ^ ε'' ≤ 4 * C ^ 2 * (δ / (4 * ρ)) ^ ε' * ρ ^ ε₂)
    (hnum_case2 : δ ^ ε'' ≤ 8 * C ^ 2 * (δ / (4 * ρ)) ^ ε' * δ ^ (2 * η) * ρ ^ (-η₂ / 2) * ρ ^ ε') :
    ENNReal.ofReal (δ ^ ε'') ≤ volume V := by
  classical
  let s : ℝ := ρ / 10
  have hs_pos : 0 < s := by dsimp [s]; positivity
  let x₀ : ℕ × ℕ × ℕ → S := fun idx =>
    WithLp.toLp 2 ![-4 + (idx.1 : ℝ) * s, -4 + (idx.2.1 : ℝ) * s, -4 + (idx.2.2 : ℝ) * s]
  let B : ℕ × ℕ × ℕ → Set S := fun idx =>
    {x : S | ∀ i : Fin 3, x i ∈ Ico (x₀ idx i) (x₀ idx i + s)}
  let W : Set S := ⋃ idx ∈ G, B idx
  have hB_meas : ∀ idx, MeasurableSet (B idx) := fun idx => measurableSet_cube_Ico (x₀ idx) s
  have hB_vol : ∀ idx, volume (B idx) = ENNReal.ofReal (s ^ 3) := fun idx =>
    volume_cube_Ico (x₀ idx) hs_pos.le
  have hW_meas : MeasurableSet W := Finset.measurableSet_biUnion G fun idx _ => hB_meas idx
  have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hnc.2.1.card_pos
  have hJp : (0 : ℝ) < (J : ℝ) := by positivity
  have hIp : (0 : ℝ) < (I : ℝ) := by positivity
  have hKpos : 0 < K := by linarith
  let mass_W : ℝ := (T.card : ℝ) * (δ ^ η * δ ^ 2) / (6e12 * (J : ℝ) * (I : ℝ))
  have hmassW_eq : (T.card : ℝ) * (δ ^ η * δ ^ 2) / 3e12 / (J : ℝ) / (2 * (I : ℝ)) = mass_W := by
    dsimp [mass_W]; field_simp [hJp.ne', hIp.ne']; ring
  have hW_mass' : ENNReal.ofReal mass_W ≤ ∑ q ∈ Q, ENNReal.ofReal (2 * K) * volume (Sq q ∩ W) := by
    rw [← hmassW_eq]; exact hW_mass
  have hQne : Q.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.sum_empty] at hW_mass'
    have hpos : 0 < mass_W := by dsimp [mass_W]; positivity
    have hlt : (0 : ℝ≥0∞) < ENNReal.ofReal mass_W := ENNReal.ofReal_pos.mpr hpos
    exact not_lt_of_ge hW_mass' hlt
  have hQpos : (0 : ℝ) < (Q.card : ℝ) := Nat.cast_pos.mpr hQne.card_pos
  -- Upper bound on |Tof q| for all q ∈ Q via CWA on tb (ρ/4) q
  have hTof_ub : ∀ q ∈ Q, ((Tof q).card : ℝ) ≤ δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) := by
    intro q hq
    obtain ⟨U, y₀, hpr⟩ := tb_subset_prism (show 0 < ρ / 4 by positivity) q
    have hw := hnc.2.2.2.2.2.1 U y₀ (1 + 2 * (ρ / 4)) (2 * (ρ / 4)) (2 * (ρ / 4))
      (by positivity) (by positivity) (by positivity) (Tof q) (hTof_sub q hq)
      (fun p hp => (hTof_in q hq p hp).trans hpr)
    have hvol : (1 + 2 * (ρ / 4)) * (2 * (ρ / 4)) * (2 * (ρ / 4)) ≤ ρ ^ 2 := by nlinarith
    have h1 : δ ^ (-η) * ((1 + 2 * (ρ / 4)) * (2 * (ρ / 4)) * (2 * (ρ / 4))) ≤ δ ^ (-η) * ρ ^ 2 :=
      mul_le_mul_of_nonneg_left hvol (Real.rpow_nonneg hδpos.le _)
    exact hw.trans (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _))
  -- Filter Q to heavy tubes Q_final
  let thresh : ℝ := mass_W / (4 * K * (Q.card : ℝ))
  let Q_final : Finset P := Q.filter fun q => ENNReal.ofReal thresh ≤ volume (Sq q ∩ W)
  have hQf_sub : Q_final ⊆ Q := Finset.filter_subset _ _
  have hQf_mass : ENNReal.ofReal (mass_W / 2) ≤
      ∑ q ∈ Q_final, ENNReal.ofReal (2 * K) * volume (Sq q ∩ W) := by
    have hsplit : ∑ q ∈ Q, ENNReal.ofReal (2 * K) * volume (Sq q ∩ W) =
        (∑ q ∈ Q_final, ENNReal.ofReal (2 * K) * volume (Sq q ∩ W)) +
        (∑ q ∈ Q \ Q_final, ENNReal.ofReal (2 * K) * volume (Sq q ∩ W)) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff]
      congr 1; ext q; simp [Q_final]; tauto
    have hlow : ∑ q ∈ Q \ Q_final, ENNReal.ofReal (2 * K) * volume (Sq q ∩ W) ≤
        ENNReal.ofReal (mass_W / 2) := by
      calc ∑ q ∈ Q \ Q_final, ENNReal.ofReal (2 * K) * volume (Sq q ∩ W)
          ≤ ∑ _q ∈ Q \ Q_final, ENNReal.ofReal (2 * K) * ENNReal.ofReal thresh := by
              refine Finset.sum_le_sum fun q hq => mul_le_mul' le_rfl ?_
              have hnot : ¬ ENNReal.ofReal thresh ≤ volume (Sq q ∩ W) := by
                simp only [Finset.mem_sdiff, Q_final, Finset.mem_filter] at hq
                exact fun h => hq.2 ⟨hq.1, h⟩
              exact le_of_not_ge hnot
        _ = ENNReal.ofReal (((Q \ Q_final).card : ℝ) * (2 * K * thresh)) := by
              rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal (mass_W / 2) := by
              apply ENNReal.ofReal_le_ofReal
              have hle : ((Q \ Q_final).card : ℝ) ≤ (Q.card : ℝ) := by
                exact_mod_cast Finset.card_le_card Finset.sdiff_subset
              have hmul := mul_le_mul_of_nonneg_right hle (show 0 ≤ 2 * K * thresh by dsimp [thresh, mass_W]; positivity)
              have heq : (Q.card : ℝ) * (2 * K * thresh) = mass_W / 2 := by
                dsimp [thresh]; field_simp [hQpos.ne', hKpos.ne']; ring
              linarith
    have hcomb : ENNReal.ofReal mass_W ≤
        (∑ q ∈ Q_final, ENNReal.ofReal (2 * K) * volume (Sq q ∩ W)) + ENNReal.ofReal (mass_W / 2) := by
      calc ENNReal.ofReal mass_W
          ≤ ∑ q ∈ Q, ENNReal.ofReal (2 * K) * volume (Sq q ∩ W) := hW_mass'
        _ = (∑ q ∈ Q_final, ENNReal.ofReal (2 * K) * volume (Sq q ∩ W)) +
            (∑ q ∈ Q \ Q_final, ENNReal.ofReal (2 * K) * volume (Sq q ∩ W)) := hsplit
        _ ≤ (∑ q ∈ Q_final, ENNReal.ofReal (2 * K) * volume (Sq q ∩ W)) +
            ENNReal.ofReal (mass_W / 2) := add_le_add le_rfl hlow
    have hsp : ENNReal.ofReal mass_W = ENNReal.ofReal (mass_W / 2) + ENNReal.ofReal (mass_W / 2) := by
      rw [← ENNReal.ofReal_add (by dsimp [mass_W]; positivity) (by dsimp [mass_W]; positivity)]
      congr 1; ring
    rw [hsp] at hcomb
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hcomb
  have hQf_ne : Q_final.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp; rw [hemp, Finset.sum_empty] at hQf_mass
    have hpos : 0 < mass_W / 2 := by dsimp [mass_W]; positivity
    exact not_lt_of_ge hQf_mass (ENNReal.ofReal_pos.mpr hpos)
  -- For every q ∈ Q_final, local mass threshold holds, so hloc applies
  have hQf_loc_mass : ∀ q ∈ Q_final,
      ENNReal.ofReal (δ ^ (3 * η + 2 * μ) * ((Tof q).card : ℝ) * δ ^ 2) ≤
        ∑ p ∈ Tof q, volume (tb δ p ∩ (Sq q ∩ W)) := by
    intro q hq
    have hqQ : q ∈ Q := hQf_sub hq
    have hvol_ge : ENNReal.ofReal thresh ≤ volume (Sq q ∩ W) := (Finset.mem_filter.mp hq).2
    have h1 : ENNReal.ofReal (K * thresh) ≤ ∑ p ∈ Tof q, volume (tb δ p ∩ (Sq q ∩ W)) := by
      calc ENNReal.ofReal (K * thresh)
          = ENNReal.ofReal K * ENNReal.ofReal thresh := ENNReal.ofReal_mul hKpos.le
        _ ≤ ENNReal.ofReal K * volume (Sq q ∩ W) := mul_le_mul' le_rfl hvol_ge
        _ ≤ ∑ p ∈ Tof q, volume (tb δ p ∩ (Sq q ∩ W)) := hSq_mult q hqQ W hW_meas
    refine (ENNReal.ofReal_le_ofReal ?_).trans h1
    have hKt : K * thresh = (T.card : ℝ) * (δ ^ η * δ ^ 2) / (24e12 * (J : ℝ) * (I : ℝ) * (Q.card : ℝ)) := by
      dsimp [thresh, mass_W]; field_simp [hKpos.ne', hJp.ne', hIp.ne', hQpos.ne']; ring
    rw [hKt]
    have hdivQ : (T.card : ℝ) * (δ ^ η * δ ^ 2) / (24e12 * (J : ℝ) * (I : ℝ) * (δ ^ (-μ) / ρ ^ 2)) ≤
        (T.card : ℝ) * (δ ^ η * δ ^ 2) / (24e12 * (J : ℝ) * (I : ℝ) * (Q.card : ℝ)) := by
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      exact mul_le_mul_of_nonneg_left hQcard (by positivity)
    refine le_trans ?_ hdivQ
    have hTof_le := hTof_ub q hqQ
    have hstep1 : δ ^ (3 * η + 2 * μ) * ((Tof q).card : ℝ) * δ ^ 2 ≤
        δ ^ (3 * η + 2 * μ) * (δ ^ (-η) * ρ ^ 2 * (T.card : ℝ)) * δ ^ 2 := by
      have h1a := mul_le_mul_of_nonneg_left hTof_le (Real.rpow_nonneg hδpos.le (3 * η + 2 * μ))
      exact mul_le_mul_of_nonneg_right h1a (sq_nonneg _)
    refine hstep1.trans ?_
    have hrhs_eq : (T.card : ℝ) * (δ ^ η * δ ^ 2) / (24e12 * (J : ℝ) * (I : ℝ) * (δ ^ (-μ) / ρ ^ 2)) =
        (1 / (24e12 * (J : ℝ) * (I : ℝ) * δ ^ (η + μ))) *
          (δ ^ (3 * η + 2 * μ) * (δ ^ (-η) * ρ ^ 2 * (T.card : ℝ)) * δ ^ 2) := by
      have hinv1 : δ ^ (-μ) = (δ ^ μ)⁻¹ := Real.rpow_neg hδpos.le _
      have hinv2 : δ ^ (-η) = (δ ^ η)⁻¹ := Real.rpow_neg hδpos.le _
      have hsum1 : δ ^ (3 * η + 2 * μ) = δ ^ η * δ ^ η * δ ^ η * δ ^ μ * δ ^ μ := by
        rw [← Real.rpow_add hδpos, ← Real.rpow_add hδpos, ← Real.rpow_add hδpos, ← Real.rpow_add hδpos]
        congr 1; ring
      have hsum2 : δ ^ (η + μ) = δ ^ η * δ ^ μ := Real.rpow_add hδpos η μ
      rw [hinv1, hinv2, hsum1, hsum2]
      have hp1 : δ ^ η ≠ 0 := (Real.rpow_pos_of_pos hδpos _).ne'
      have hp2 : δ ^ μ ≠ 0 := (Real.rpow_pos_of_pos hδpos _).ne'
      field_simp [hJp.ne', hIp.ne', hρpos.ne', hp1, hp2]
    rw [hrhs_eq]
    have hge1 : 1 ≤ 1 / (24e12 * (J : ℝ) * (I : ℝ) * δ ^ (η + μ)) :=
      (one_le_div (by positivity)).mpr hnum_loc
    have hnn : 0 ≤ δ ^ (3 * η + 2 * μ) * (δ ^ (-η) * ρ ^ 2 * (T.card : ℝ)) * δ ^ 2 := by positivity
    calc δ ^ (3 * η + 2 * μ) * (δ ^ (-η) * ρ ^ 2 * (T.card : ℝ)) * δ ^ 2
        = 1 * (δ ^ (3 * η + 2 * μ) * (δ ^ (-η) * ρ ^ 2 * (T.card : ℝ)) * δ ^ 2) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hge1 hnn
  have hQf_loc : ∀ q ∈ Q_final,
      ENNReal.ofReal (C * 64 * ρ ^ 2 * (δ / (4 * ρ)) ^ ε') ≤ volume (Sq q ∩ W) := fun q hq =>
    hloc q (hQf_sub hq) (Sq q ∩ W) ((hSq_meas q (hQf_sub hq)).inter hW_meas) (hQf_loc_mass q hq)
  -- Lower bound on |Q_final|
  have hQf_card_lb : δ ^ (2 * η) / (192e12 * (J : ℝ) * (I : ℝ) * ρ ^ 2) ≤ (Q_final.card : ℝ) := by
    have hub_each : ∀ q ∈ Q_final,
        ENNReal.ofReal (2 * K) * volume (Sq q ∩ W) ≤
          ENNReal.ofReal (16 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) * δ ^ 2) := by
      intro q hq
      have h1 : ENNReal.ofReal K * volume (Sq q ∩ W) ≤
          ENNReal.ofReal (8 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) * δ ^ 2) := by
        calc ENNReal.ofReal K * volume (Sq q ∩ W)
            ≤ ∑ p ∈ Tof q, volume (tb δ p ∩ (Sq q ∩ W)) := hSq_mult q (hQf_sub hq) W hW_meas
          _ ≤ ∑ _p ∈ Tof q, ENNReal.ofReal (8 * δ ^ 2) := Finset.sum_le_sum fun p _ =>
                (measure_mono Set.inter_subset_left).trans (volume_tb_le hδpos hδhalf p)
          _ = ENNReal.ofReal (((Tof q).card : ℝ) * (8 * δ ^ 2)) := by
                rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
                  ENNReal.ofReal_natCast]
          _ ≤ ENNReal.ofReal (8 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) * δ ^ 2) := by
                apply ENNReal.ofReal_le_ofReal
                have := mul_le_mul_of_nonneg_right (hTof_ub q (hQf_sub hq)) (by positivity : 0 ≤ 8 * δ ^ 2)
                linarith
      calc ENNReal.ofReal (2 * K) * volume (Sq q ∩ W)
          = ENNReal.ofReal 2 * (ENNReal.ofReal K * volume (Sq q ∩ W)) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
        _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (8 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) * δ ^ 2) :=
              mul_le_mul' le_rfl h1
        _ = ENNReal.ofReal (16 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) * δ ^ 2) := by
              rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
    have hsum_ub : ENNReal.ofReal (mass_W / 2) ≤
        ENNReal.ofReal ((Q_final.card : ℝ) * (16 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) * δ ^ 2)) := by
      calc ENNReal.ofReal (mass_W / 2)
          ≤ ∑ q ∈ Q_final, ENNReal.ofReal (2 * K) * volume (Sq q ∩ W) := hQf_mass
        _ ≤ ∑ _q ∈ Q_final, ENNReal.ofReal (16 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) * δ ^ 2) :=
              Finset.sum_le_sum hub_each
        _ = ENNReal.ofReal ((Q_final.card : ℝ) * (16 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) * δ ^ 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
                ENNReal.ofReal_natCast]
    have hreal : mass_W / 2 ≤ (Q_final.card : ℝ) * (16 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) * δ ^ 2) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsum_ub
    have hden_pos : 0 < 16 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) * δ ^ 2 := by positivity
    rw [div_le_iff₀ (by positivity)]
    have heq : (mass_W / 2) / (16 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) * δ ^ 2) =
        δ ^ (2 * η) / (192e12 * (J : ℝ) * (I : ℝ) * ρ ^ 2) := by
      dsimp [mass_W]
      have hinv : δ ^ (-η) = (δ ^ η)⁻¹ := Real.rpow_neg hδpos.le _
      have h2e : δ ^ (2 * η) = δ ^ η * δ ^ η := by rw [← Real.rpow_add hδpos]; congr 1; ring
      rw [hinv, h2e]
      have hp1 : δ ^ η ≠ 0 := (Real.rpow_pos_of_pos hδpos _).ne'
      field_simp [hJp.ne', hIp.ne', hρpos.ne', hTpos.ne', hδpos.ne', hp1]; ring
    have hdiv := (div_le_iff₀ hden_pos).mpr hreal
    rw [heq] at hdiv
    exact (div_le_iff₀ (by positivity)).mp hdiv
  -- Shared NC verification for any η' ∈ {η₁, η₂}
  have hNC_of : ∀ {η' : ℝ}, 0 < η' → δ ^ (-μ) ≤ ρ ^ (-η') →
      (49e12 * 192e12 * (J : ℝ) * (I : ℝ)) * δ ^ (-4 * η - μ) ≤ ρ ^ (-η') →
      ρ ^ η' ≤ δ ^ (3 * η + 2 * μ) / 800 → NC ρ η' Q_final W := by
    intro η' hη' hcard' hwolff' hshade'
    refine ⟨hW_meas, hQf_ne, fun q hq => hnc.2.2.1 q (hQsub (hQf_sub hq)),
      fun a ha b hb hne => hQsep a (hQf_sub ha) b (hQf_sub hb) hne, ?_, ?_, ?_⟩
    · have hle : (Q_final.card : ℝ) ≤ (Q.card : ℝ) := by exact_mod_cast Finset.card_le_card hQf_sub
      exact hle.trans (hQcard.trans (div_le_div_of_nonneg_right hcard' (sq_nonneg _)))
    · -- Wolff bound for Q_final
      intro U y₀ a b c ha hb hc Q' hQ'sub hQ'in
      let T' : Finset P := Q'.biUnion Tof
      have hT'_sub : T' ⊆ T := by
        intro p hp; rcases Finset.mem_biUnion.mp hp with ⟨q, hq, hpq⟩
        exact hTof_sub q (hQf_sub (hQ'sub hq)) hpq
      have hT'_in : ∀ p ∈ T', tb δ p ⊆ prism U y₀ a b c := by
        intro p hp; rcases Finset.mem_biUnion.mp hp with ⟨q, hq, hpq⟩
        have h1 : tb δ p ⊆ tb (ρ / 4) q := hTof_in q (hQf_sub (hQ'sub hq)) p hpq
        have h2 : tb (ρ / 4) q ⊆ tb ρ q := fun x ⟨t, ht, hd⟩ => ⟨t, ht, hd.trans (by linarith)⟩
        exact h1.trans (h2.trans (hQ'in q hq))
      have hwT := hnc.2.2.2.2.2.1 U y₀ a b c ha hb hc T' hT'_sub hT'_in
      have hT'_card : (Q'.card : ℝ) * ((T.card : ℝ) * δ ^ η / (49e12 * (δ ^ (-μ) / ρ ^ 2))) ≤
          (T'.card : ℝ) := by
        have hdisj : Set.PairwiseDisjoint (Q' : Set P) Tof :=
          hTof_disj.subset (hQ'sub.trans hQf_sub)
        have hcard_eq : T'.card = ∑ q ∈ Q', (Tof q).card := Finset.card_biUnion hdisj
        have hcast : (T'.card : ℝ) = ∑ q ∈ Q', ((Tof q).card : ℝ) := by exact_mod_cast hcard_eq
        rw [hcast]
        calc (Q'.card : ℝ) * ((T.card : ℝ) * δ ^ η / (49e12 * (δ ^ (-μ) / ρ ^ 2)))
            = ∑ _q ∈ Q', ((T.card : ℝ) * δ ^ η / (49e12 * (δ ^ (-μ) / ρ ^ 2))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ q ∈ Q', ((Tof q).card : ℝ) :=
                Finset.sum_le_sum fun q hq => hTof_heavy q (hQf_sub (hQ'sub hq))
      have hchain : (Q'.card : ℝ) * ((T.card : ℝ) * δ ^ η / (49e12 * (δ ^ (-μ) / ρ ^ 2))) ≤
          δ ^ (-η) * (a * b * c) * (T.card : ℝ) := hT'_card.trans hwT
      have hQ'_ub : (Q'.card : ℝ) ≤ (49e12 * δ ^ (-2 * η - μ) / ρ ^ 2) * (a * b * c) := by
        have hpos_m : 0 < (T.card : ℝ) * δ ^ η / (49e12 * (δ ^ (-μ) / ρ ^ 2)) := by positivity
        have h1 := (le_div_iff₀ hpos_m).mpr hchain
        refine h1.trans_eq ?_
        have hinv1 : δ ^ (-η) = (δ ^ η)⁻¹ := Real.rpow_neg hδpos.le _
        have hinv2 : δ ^ (-μ) = (δ ^ μ)⁻¹ := Real.rpow_neg hδpos.le _
        have hinv3 : δ ^ (-2 * η - μ) = (δ ^ η)⁻¹ * (δ ^ η)⁻¹ * (δ ^ μ)⁻¹ := by
          rw [← Real.rpow_neg hδpos.le, ← Real.rpow_neg hδpos.le, ← Real.rpow_add hδpos, ← Real.rpow_add hδpos]
          congr 1; ring
        rw [hinv1, hinv2, hinv3]
        have hp1 : δ ^ η ≠ 0 := (Real.rpow_pos_of_pos hδpos _).ne'
        have hp2 : δ ^ μ ≠ 0 := (Real.rpow_pos_of_pos hδpos _).ne'
        field_simp [hTpos.ne', hρpos.ne', hp1, hp2]
      have hstep_qf : 49e12 * δ ^ (-2 * η - μ) / ρ ^ 2 ≤ ρ ^ (-η') * (Q_final.card : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hQf_card_lb
          (show 0 ≤ (49e12 * 192e12 * (J : ℝ) * (I : ℝ)) * δ ^ (-4 * η - μ) by positivity)
        have heq : (49e12 * 192e12 * (J : ℝ) * (I : ℝ)) * δ ^ (-4 * η - μ) *
            (δ ^ (2 * η) / (192e12 * (J : ℝ) * (I : ℝ) * ρ ^ 2)) =
            49e12 * δ ^ (-2 * η - μ) / ρ ^ 2 := by
          have hadd : δ ^ (-4 * η - μ) * δ ^ (2 * η) = δ ^ (-2 * η - μ) := by
            rw [← Real.rpow_add hδpos]; congr 1; ring
          calc (49e12 * 192e12 * (J : ℝ) * (I : ℝ)) * δ ^ (-4 * η - μ) *
                (δ ^ (2 * η) / (192e12 * (J : ℝ) * (I : ℝ) * ρ ^ 2))
              = (49e12 * (δ ^ (-4 * η - μ) * δ ^ (2 * η)) / ρ ^ 2) *
                ((192e12 * (J : ℝ) * (I : ℝ)) / (192e12 * (J : ℝ) * (I : ℝ))) := by ring
            _ = 49e12 * δ ^ (-2 * η - μ) / ρ ^ 2 := by
                rw [hadd, div_self (by positivity), mul_one]
        rw [heq] at hmul
        exact hmul.trans (mul_le_mul_of_nonneg_right hwolff' (Nat.cast_nonneg _))
      calc (Q'.card : ℝ) ≤ (49e12 * δ ^ (-2 * η - μ) / ρ ^ 2) * (a * b * c) := hQ'_ub
        _ ≤ (ρ ^ (-η') * (Q_final.card : ℝ)) * (a * b * c) :=
              mul_le_mul_of_nonneg_right hstep_qf (by positivity)
        _ = ρ ^ (-η') * (a * b * c) * (Q_final.card : ℝ) := by ring
    · -- Shading for q ∈ Q_final via volume_tb_inter_cube_le
      intro q hq
      let Gq : Finset (ℕ × ℕ × ℕ) := G.filter fun idx => (B idx ∩ Sq q).Nonempty
      have hGq_sub_tb : ∀ idx ∈ Gq, B idx ⊆ tb ρ q := by
        intro idx hidx
        rcases (Finset.mem_filter.mp hidx).2 with ⟨y, hyB, hyS⟩
        exact cube_hits_tb_subset hρpos q (x₀ idx) ⟨y, (hSq_sub q (hQf_sub hq) hyS).2, hyB⟩
      have hGq_vol : ENNReal.ofReal ((Gq.card : ℝ) * s ^ 3) ≤ volume (tb ρ q ∩ W) := by
        have hdisj : Set.PairwiseDisjoint (Gq : Set (ℕ × ℕ × ℕ)) B :=
          hG_disj.subset (Finset.filter_subset _ _)
        have hsub : (⋃ idx ∈ Gq, B idx) ⊆ tb ρ q ∩ W := by
          rintro x hx; simp only [Set.mem_iUnion] at hx
          rcases hx with ⟨idx, hidx, hxB⟩
          exact ⟨hGq_sub_tb idx hidx hxB, Set.mem_biUnion (Finset.filter_subset _ _ hidx) hxB⟩
        calc ENNReal.ofReal ((Gq.card : ℝ) * s ^ 3)
            = ∑ _idx ∈ Gq, ENNReal.ofReal (s ^ 3) := by
                rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
                  ENNReal.ofReal_natCast]
          _ = ∑ idx ∈ Gq, volume (B idx) := Finset.sum_congr rfl fun idx _ => (hB_vol idx).symm
          _ = volume (⋃ idx ∈ Gq, B idx) :=
                (measure_biUnion_finset hdisj fun idx _ => hB_meas idx).symm
          _ ≤ volume (tb ρ q ∩ W) := measure_mono hsub
      have hmass_ub : ∑ p ∈ Tof q, volume (tb δ p ∩ (Sq q ∩ W)) ≤
          ENNReal.ofReal (((Tof q).card : ℝ) * ((Gq.card : ℝ) * (8 * s * δ ^ 2))) := by
        have hcover : Sq q ∩ W ⊆ ⋃ idx ∈ Gq, B idx := by
          rintro x ⟨hxS, hxW⟩
          simp only [W, Set.mem_iUnion] at hxW
          rcases hxW with ⟨idx, hidx, hxB⟩
          exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hidx, ⟨x, hxB, hxS⟩⟩) hxB
        calc ∑ p ∈ Tof q, volume (tb δ p ∩ (Sq q ∩ W))
            ≤ ∑ p ∈ Tof q, volume (⋃ idx ∈ Gq, (tb δ p ∩ B idx)) := by
                refine Finset.sum_le_sum fun p _ => measure_mono ?_
                rintro x ⟨hxp, hxSW⟩
                rcases Set.mem_iUnion₂.mp (hcover hxSW) with ⟨idx, hidx, hxB⟩
                exact Set.mem_biUnion hidx ⟨hxp, hxB⟩
          _ ≤ ∑ p ∈ Tof q, ∑ idx ∈ Gq, volume (tb δ p ∩ B idx) :=
                Finset.sum_le_sum fun p _ => measure_biUnion_finset_le _ _
          _ ≤ ∑ _p ∈ Tof q, ∑ _idx ∈ Gq, ENNReal.ofReal (8 * s * δ ^ 2) :=
                Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun idx _ =>
                  volume_tb_inter_cube_le hδpos hs_pos p (x₀ idx)
          _ = ENNReal.ofReal (((Tof q).card : ℝ) * ((Gq.card : ℝ) * (8 * s * δ ^ 2))) := by
                simp only [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                  ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ((hQf_loc_mass q hq).trans hmass_ub)
      have hTof_pos : (0 : ℝ) < ((Tof q).card : ℝ) :=
        lt_of_lt_of_le (by positivity) (hTof_heavy q (hQf_sub hq))
      have hGq_lb : δ ^ (3 * η + 2 * μ) / (8 * s) ≤ (Gq.card : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have hpos2 : 0 < ((Tof q).card : ℝ) * δ ^ 2 := by positivity
        have h1 : (δ ^ (3 * η + 2 * μ)) * (((Tof q).card : ℝ) * δ ^ 2) ≤
            ((Gq.card : ℝ) * (8 * s)) * (((Tof q).card : ℝ) * δ ^ 2) := by linarith
        exact le_of_mul_le_mul_right h1 hpos2
      have hvol_lb : ρ ^ η' * ρ ^ 2 ≤ (Gq.card : ℝ) * s ^ 3 := by
        have hmul := mul_le_mul_of_nonneg_right hGq_lb (by positivity : 0 ≤ s ^ 3)
        have heq : δ ^ (3 * η + 2 * μ) / (8 * s) * s ^ 3 = (δ ^ (3 * η + 2 * μ) / 800) * ρ ^ 2 := by
          dsimp [s]; field_simp [hρpos.ne']; ring
        rw [heq] at hmul
        exact (mul_le_mul_of_nonneg_right hshade' (sq_nonneg ρ)).trans hmul
      exact (ENNReal.ofReal_le_ofReal hvol_lb).trans hGq_vol
  -- Pick one representative q₀ ∈ Q_final for K and lam bounds
  rcases hQf_ne with ⟨q₀, hq₀⟩
  have hloc₀ := hQf_loc q₀ hq₀
  -- Lower bound on lam: lam ≥ 4 * C * (δ / (4 * ρ)) ^ ε'
  have hlam_lb : 4 * C * (δ / (4 * ρ)) ^ ε' ≤ lam := by
    let Gq₀ : Finset (ℕ × ℕ × ℕ) := G.filter fun idx => (B idx ∩ Sq q₀).Nonempty
    have hGq₀_sub : ∀ idx ∈ Gq₀, B idx ⊆ tb ρ q₀ := fun idx hidx => by
      rcases (Finset.mem_filter.mp hidx).2 with ⟨y, hyB, hyS⟩
      exact cube_hits_tb_subset hρpos q₀ (x₀ idx) ⟨y, (hSq_sub q₀ (hQf_sub hq₀) hyS).2, hyB⟩
    have hcov₀ : Sq q₀ ∩ W ⊆ ⋃ idx ∈ Gq₀, (B idx ∩ ⋃ q ∈ Q, Sq q) := by
      rintro x ⟨hxS, hxW⟩
      simp only [W, Set.mem_iUnion] at hxW
      rcases hxW with ⟨idx, hidx, hxB⟩
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hidx, ⟨x, hxB, hxS⟩⟩)
        ⟨hxB, Set.mem_biUnion (hQf_sub hq₀) hxS⟩
    have hGq₀_card : ENNReal.ofReal ((Gq₀.card : ℝ) * s ^ 3) ≤ ENNReal.ofReal (8 * ρ ^ 2) := by
      have hdisj : Set.PairwiseDisjoint (Gq₀ : Set (ℕ × ℕ × ℕ)) B :=
        hG_disj.subset (Finset.filter_subset _ _)
      have hsub : (⋃ idx ∈ Gq₀, B idx) ⊆ tb ρ q₀ := Set.iUnion₂_subset hGq₀_sub
      calc ENNReal.ofReal ((Gq₀.card : ℝ) * s ^ 3)
          = ∑ idx ∈ Gq₀, volume (B idx) := by
              rw [Finset.sum_congr rfl fun idx _ => hB_vol idx, Finset.sum_const, nsmul_eq_mul,
                ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        _ = volume (⋃ idx ∈ Gq₀, B idx) :=
              (measure_biUnion_finset hdisj fun idx _ => hB_meas idx).symm
        _ ≤ volume (tb ρ q₀) := measure_mono hsub
        _ ≤ ENNReal.ofReal (8 * ρ ^ 2) := volume_tb_le hρpos (by linarith) q₀
    have hSq₀_ub : volume (Sq q₀ ∩ W) ≤ ENNReal.ofReal (16 * lam * ρ ^ 2) := by
      calc volume (Sq q₀ ∩ W)
          ≤ volume (⋃ idx ∈ Gq₀, (B idx ∩ ⋃ q ∈ Q, Sq q)) := measure_mono hcov₀
        _ ≤ ∑ idx ∈ Gq₀, volume (B idx ∩ ⋃ q ∈ Q, Sq q) := measure_biUnion_finset_le _ _
        _ ≤ ∑ _idx ∈ Gq₀, ENNReal.ofReal (2 * lam * s ^ 3) :=
              Finset.sum_le_sum fun idx hidx => hB_dens idx (Finset.filter_subset _ _ hidx)
        _ = ENNReal.ofReal (2 * lam) * ENNReal.ofReal ((Gq₀.card : ℝ) * s ^ 3) := by
              rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
        _ ≤ ENNReal.ofReal (2 * lam) * ENNReal.ofReal (8 * ρ ^ 2) := mul_le_mul' le_rfl hGq₀_card
        _ = ENNReal.ofReal (16 * lam * ρ ^ 2) := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hloc₀.trans hSq₀_ub)
    have h1 : (4 * C * (δ / (4 * ρ)) ^ ε') * (16 * ρ ^ 2) ≤ lam * (16 * ρ ^ 2) := by linarith
    exact le_of_mul_le_mul_right h1 (by positivity)
  -- Split into Case 1 (K * lam ≤ ρ ^ (-η₂ / 2)) and Case 2 (K * lam > ρ ^ (-η₂ / 2))
  by_cases hcase : K * lam ≤ ρ ^ (-η₂ / 2)
  · -- Case 1: Prove SP ρ η₂ Q_final W and apply hstr
    have hNC2 : NC ρ η₂ Q_final W := hNC_of hη₂ hnum_card2 hnum_wolff2 hnum_shade2
    have hSP2 : SP ρ η₂ Q_final W := by
      let cnt (x : S) : ℕ := (Q_final.filter fun q => x ∈ Sq q).card
      let d₀ : D := ⟨EuclideanSpace.single 0 1, by simp⟩
      have hex_pt : ∀ idx ∈ G, ∃ x₀' ∈ B idx, ∀ x ∈ B idx, cnt x ≤ cnt x₀' := fun idx _ =>
        exists_argmax_on_set (B idx) ⟨x₀ idx, fun i => ⟨le_refl _, by linarith⟩⟩ cnt Q_final.card
          (fun x _ => Finset.card_filter_le _ _)
      let xstar (idx : ℕ × ℕ × ℕ) : S := if h : idx ∈ G then Classical.choose (hex_pt idx h) else 0
      let nW (x : S) : D :=
        if h : ∃ idx ∈ G, x ∈ B idx then n (xstar (Classical.choose h)) else d₀
      have hnW_meas : Measurable nW := by
        -- Piecewise constant on finitely many disjoint measurable sets B idx
        intro U hU
        let G_U : Finset (ℕ × ℕ × ℕ) := G.filter fun idx => n (xstar idx) ∈ U
        have hpre : nW ⁻¹' U = (⋃ idx ∈ G_U, B idx) ∪ (if d₀ ∈ U then Wᶜ else ∅) := by
          ext x
          by_cases hxW : ∃ idx ∈ G, x ∈ B idx
          · have hidx_mem : Classical.choose hxW ∈ G := (Classical.choose_spec hxW).1
            have hidx_in : x ∈ B (Classical.choose hxW) := (Classical.choose_spec hxW).2
            have huniq : ∀ idx ∈ G, x ∈ B idx → idx = Classical.choose hxW := by
              intro idx hidx hxB
              by_contra hne
              exact Set.disjoint_left.mp (hG_disj hidx hidx_mem hne) hxB hidx_in
            have hnotWc : x ∉ Wᶜ := fun h => h (Set.mem_biUnion hidx_mem hidx_in)
            simp only [Set.mem_preimage, nW, dif_pos hxW, Set.mem_union, Set.mem_iUnion,
              G_U, Finset.mem_filter]
            constructor
            · intro hmem
              exact Or.inl ⟨Classical.choose hxW, ⟨hidx_mem, hmem⟩, hidx_in⟩
            · rintro (⟨idx, ⟨hidx, hmem⟩, hxB⟩ | h2)
              · rwa [← huniq idx hidx hxB]
              · split_ifs at h2 with hd
                · exact absurd h2 hnotWc
                · exact absurd h2 (Set.notMem_empty x)
          · have hxWc : x ∈ Wᶜ := by
              intro h; exact hxW (by simpa only [W, Set.mem_iUnion, exists_prop] using h)
            simp only [Set.mem_preimage, nW, dif_neg hxW, Set.mem_union, Set.mem_iUnion,
              G_U, Finset.mem_filter]
            constructor
            · intro hd; right; simp [hd, hxWc]
            · rintro (⟨idx, ⟨hidx, _⟩, hxB⟩ | h2)
              · exact absurd ⟨idx, hidx, hxB⟩ hxW
              · split_ifs at h2 with hd
                · exact hd
                · exact absurd h2 (Set.notMem_empty x)
        rw [hpre]
        refine (Finset.measurableSet_biUnion G_U fun idx _ => hB_meas idx).union ?_
        split_ifs
        · exact hW_meas.compl
        · exact MeasurableSet.empty
      refine ⟨nW, hnW_meas, ?_⟩
      -- Per-cube lower bound on plany integral
      have hcube_lb : ∀ idx ∈ G,
          ∑ q ∈ Q_final, volume (Sq q ∩ B idx) ≤
            ENNReal.ofReal (2 * lam) * ∫⁻ y in B idx, ∑ q ∈ Q_final,
              if |⟪(q.1 : S), (nW y : S)⟫| ≤ ρ ^ (1 - η₂) then (tb ρ q).indicator (1 : S → ℝ≥0∞) y else 0 := by
        intro idx hidx
        let xb := xstar idx
        have hxb_in : xb ∈ B idx := by
          dsimp only [xb, xstar]; rw [dif_pos hidx]; exact (Classical.choose_spec (hex_pt idx hidx)).1
        have hxb_max : ∀ x ∈ B idx, cnt x ≤ cnt xb := by
          dsimp only [xb, xstar]; rw [dif_pos hidx]; exact (Classical.choose_spec (hex_pt idx hidx)).2
        have hsum_cnt : ∑ q ∈ Q_final, volume (Sq q ∩ B idx) ≤
            ENNReal.ofReal (2 * lam * s ^ 3) * (cnt xb : ℝ≥0∞) := by
          have h1 : ∑ q ∈ Q_final, volume (Sq q ∩ B idx) =
              ∫⁻ x in B idx ∩ ⋃ q ∈ Q, Sq q, (cnt x : ℝ≥0∞) := by
            have hmeas_q : ∀ q ∈ Q_final, Measurable ((Sq q).indicator (1 : S → ℝ≥0∞)) :=
              fun q hq => measurable_const.indicator (hSq_meas q (hQf_sub hq))
            have h2 : ∑ q ∈ Q_final, volume (Sq q ∩ B idx) =
                ∫⁻ x in B idx, ∑ q ∈ Q_final, (Sq q).indicator (1 : S → ℝ≥0∞) x := by
              rw [lintegral_finsetSum Q_final hmeas_q]
              refine Finset.sum_congr rfl fun q hq => ?_
              rw [lintegral_indicator_one (hSq_meas q (hQf_sub hq)),
                Measure.restrict_apply (hSq_meas q (hQf_sub hq))]
            rw [h2]
            have hcnt_eq : ∀ x, ∑ q ∈ Q_final, (Sq q).indicator (1 : S → ℝ≥0∞) x = (cnt x : ℝ≥0∞) := by
              intro x; simp only [cnt, Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun q _ => ?_
              by_cases h : x ∈ Sq q <;> simp [Set.indicator, h]
            simp_rw [hcnt_eq]
            have hsplit : B idx = (B idx ∩ ⋃ q ∈ Q, Sq q) ∪ (B idx \ ⋃ q ∈ Q, Sq q) :=
              (Set.inter_union_diff _ _).symm
            have hVKm : MeasurableSet (⋃ q ∈ Q, Sq q) :=
              Finset.measurableSet_biUnion Q fun q hq => hSq_meas q hq
            conv_lhs => rw [hsplit]
            rw [lintegral_union ((hB_meas idx).diff hVKm) (disjoint_sdiff_self_right.mono_left Set.inter_subset_right)]
            have hz : ∫⁻ x in B idx \ ⋃ q ∈ Q, Sq q, (cnt x : ℝ≥0∞) = 0 := by
              refine setLIntegral_zero_of_forall ((hB_meas idx).diff hVKm) fun x hx => ?_
              have h0 : cnt x = 0 := by
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro q hq hxq
                exact hx.2 (Set.mem_biUnion (hQf_sub hq) hxq)
              simp [h0]
            rw [hz, add_zero]
          rw [h1]
          calc ∫⁻ x in B idx ∩ ⋃ q ∈ Q, Sq q, (cnt x : ℝ≥0∞)
              ≤ ∫⁻ _x in B idx ∩ ⋃ q ∈ Q, Sq q, (cnt xb : ℝ≥0∞) :=
                  setLIntegral_mono' ((hB_meas idx).inter (Finset.measurableSet_biUnion Q fun q hq => hSq_meas q hq))
                    fun x hx => by exact_mod_cast hxb_max x hx.1
            _ = (cnt xb : ℝ≥0∞) * volume (B idx ∩ ⋃ q ∈ Q, Sq q) := setLIntegral_const _ _
            _ ≤ (cnt xb : ℝ≥0∞) * ENNReal.ofReal (2 * lam * s ^ 3) := mul_le_mul' le_rfl (hB_dens idx hidx)
            _ = ENNReal.ofReal (2 * lam * s ^ 3) * (cnt xb : ℝ≥0∞) := mul_comm _ _
        have hint_lb : ENNReal.ofReal (s ^ 3) * (cnt xb : ℝ≥0∞) ≤
            ∫⁻ y in B idx, ∑ q ∈ Q_final,
              if |⟪(q.1 : S), (nW y : S)⟫| ≤ ρ ^ (1 - η₂) then (tb ρ q).indicator (1 : S → ℝ≥0∞) y else 0 := by
          have hpt : ∀ y ∈ B idx, (cnt xb : ℝ≥0∞) ≤ ∑ q ∈ Q_final,
              if |⟪(q.1 : S), (nW y : S)⟫| ≤ ρ ^ (1 - η₂) then (tb ρ q).indicator (1 : S → ℝ≥0∞) y else 0 := by
            intro y hy
            have hnW_eq : nW y = n xb := by
              have hex : ∃ idx' ∈ G, y ∈ B idx' := ⟨idx, hidx, hy⟩
              have hch : Classical.choose hex = idx := by
                by_contra hne
                exact Set.disjoint_left.mp (hG_disj (Classical.choose_spec hex).1 hidx hne)
                  (Classical.choose_spec hex).2 hy
              dsimp only [nW]; rw [dif_pos hex, hch]
            rw [hnW_eq]
            have hsub_f : Q_final.filter (fun q => xb ∈ Sq q) ⊆ Q_final := Finset.filter_subset _ _
            calc (cnt xb : ℝ≥0∞)
                = ∑ _q ∈ Q_final.filter (fun q => xb ∈ Sq q), (1 : ℝ≥0∞) := by
                    simp [cnt]
              _ ≤ ∑ q ∈ Q_final.filter (fun q => xb ∈ Sq q),
                    (if |⟪(q.1 : S), (n xb : S)⟫| ≤ ρ ^ (1 - η₂) then (tb ρ q).indicator (1 : S → ℝ≥0∞) y else 0) := by
                    refine Finset.sum_le_sum fun q hq => ?_
                    have hqQf : q ∈ Q_final := (Finset.mem_filter.mp hq).1
                    have hxbS : xb ∈ Sq q := (Finset.mem_filter.mp hq).2
                    have hang : |⟪(q.1 : S), (n xb : S)⟫| ≤ ρ ^ (1 - η₂) :=
                      (hSq_ang q (hQf_sub hqQf) xb hxbS).trans hnum_ang
                    have hy_tb : y ∈ tb ρ q :=
                      cube_hits_tb_subset hρpos q (x₀ idx) ⟨xb, (hSq_sub q (hQf_sub hqQf) hxbS).2, hxb_in⟩ hy
                    simp [hang, Set.indicator, hy_tb]
              _ ≤ ∑ q ∈ Q_final,
                    (if |⟪(q.1 : S), (n xb : S)⟫| ≤ ρ ^ (1 - η₂) then (tb ρ q).indicator (1 : S → ℝ≥0∞) y else 0) :=
                    Finset.sum_le_sum_of_subset hsub_f
          calc ENNReal.ofReal (s ^ 3) * (cnt xb : ℝ≥0∞)
              = (cnt xb : ℝ≥0∞) * volume (B idx) := by rw [hB_vol idx, mul_comm]
            _ = ∫⁻ _y in B idx, (cnt xb : ℝ≥0∞) := (setLIntegral_const _ _).symm
            _ ≤ _ := setLIntegral_mono' (hB_meas idx) hpt
        calc ∑ q ∈ Q_final, volume (Sq q ∩ B idx)
            ≤ ENNReal.ofReal (2 * lam * s ^ 3) * (cnt xb : ℝ≥0∞) := hsum_cnt
          _ = ENNReal.ofReal (2 * lam) * (ENNReal.ofReal (s ^ 3) * (cnt xb : ℝ≥0∞)) := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          _ ≤ ENNReal.ofReal (2 * lam) * ∫⁻ y in B idx, ∑ q ∈ Q_final,
                if |⟪(q.1 : S), (nW y : S)⟫| ≤ ρ ^ (1 - η₂) then (tb ρ q).indicator (1 : S → ℝ≥0∞) y else 0 :=
                mul_le_mul' le_rfl hint_lb
      -- Sum hcube_lb over idx ∈ G
      have hW_int : ENNReal.ofReal (mass_W / 2) ≤
          ENNReal.ofReal (4 * K * lam) * ∫⁻ y in W, ∑ q ∈ Q_final,
            if |⟪(q.1 : S), (nW y : S)⟫| ≤ ρ ^ (1 - η₂) then (tb ρ q).indicator (1 : S → ℝ≥0∞) y else 0 := by
        have hvol_sum : ∀ q ∈ Q_final, volume (Sq q ∩ W) = ∑ idx ∈ G, volume (Sq q ∩ B idx) := by
          intro q hq
          have heq : Sq q ∩ W = ⋃ idx ∈ G, (Sq q ∩ B idx) := by ext x; simp [W]
          rw [heq]
          exact measure_biUnion_finset (hG_disj.mono fun idx => Set.inter_subset_right)
            fun idx _ => (hSq_meas q (hQf_sub hq)).inter (hB_meas idx)
        calc ENNReal.ofReal (mass_W / 2)
            ≤ ∑ q ∈ Q_final, ENNReal.ofReal (2 * K) * volume (Sq q ∩ W) := hQf_mass
          _ = ENNReal.ofReal (2 * K) * ∑ q ∈ Q_final, ∑ idx ∈ G, volume (Sq q ∩ B idx) := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun q hq => by rw [hvol_sum q hq]
          _ = ENNReal.ofReal (2 * K) * ∑ idx ∈ G, ∑ q ∈ Q_final, volume (Sq q ∩ B idx) := by
                rw [Finset.sum_comm]
          _ ≤ ENNReal.ofReal (2 * K) * ∑ idx ∈ G, ENNReal.ofReal (2 * lam) * ∫⁻ y in B idx, ∑ q ∈ Q_final,
                if |⟪(q.1 : S), (nW y : S)⟫| ≤ ρ ^ (1 - η₂) then (tb ρ q).indicator (1 : S → ℝ≥0∞) y else 0 :=
                mul_le_mul' le_rfl (Finset.sum_le_sum hcube_lb)
          _ = ENNReal.ofReal (4 * K * lam) * ∫⁻ y in W, ∑ q ∈ Q_final,
                if |⟪(q.1 : S), (nW y : S)⟫| ≤ ρ ^ (1 - η₂) then (tb ρ q).indicator (1 : S → ℝ≥0∞) y else 0 := by
                rw [← Finset.mul_sum, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
                  show 2 * K * (2 * lam) = 4 * K * lam by ring,
                  ← lintegral_biUnion_finset hG_disj fun idx _ => hB_meas idx]
      -- Divide by 4 * K * lam using hcase and nc_card_lb
      have hcard_T_lb : (1 / 8 : ℝ) * δ ^ η / δ ^ 2 ≤ (T.card : ℝ) := nc_card_lb hδpos hδhalf hnc
      have hnum_check : (Q_final.card : ℝ) * (ρ ^ η₂ * ρ ^ 2) * (4 * K * lam) ≤ mass_W / 2 := by
        have h1 : (Q_final.card : ℝ) * (ρ ^ η₂ * ρ ^ 2) ≤ δ ^ (-μ) * ρ ^ η₂ := by
          have hqle : (Q_final.card : ℝ) ≤ δ ^ (-μ) / ρ ^ 2 :=
            (Nat.cast_le.mpr (Finset.card_le_card hQf_sub)).trans hQcard
          have hmul := mul_le_mul_of_nonneg_right hqle (show 0 ≤ ρ ^ η₂ * ρ ^ 2 by positivity)
          have hcancel : δ ^ (-μ) / ρ ^ 2 * (ρ ^ η₂ * ρ ^ 2) = δ ^ (-μ) * ρ ^ η₂ := by
            field_simp [hρpos.ne']
          linarith
        have h2 : (Q_final.card : ℝ) * (ρ ^ η₂ * ρ ^ 2) * (4 * K * lam) ≤
            4 * δ ^ (-μ) * ρ ^ (η₂ / 2) := by
          have hprod : (δ ^ (-μ) * ρ ^ η₂) * (4 * ρ ^ (-η₂ / 2)) = 4 * δ ^ (-μ) * ρ ^ (η₂ / 2) := by
            have hadd : ρ ^ η₂ * ρ ^ (-η₂ / 2) = ρ ^ (η₂ / 2) := by
              rw [← Real.rpow_add hρpos]; congr 1; ring
            calc (δ ^ (-μ) * ρ ^ η₂) * (4 * ρ ^ (-η₂ / 2))
                = 4 * δ ^ (-μ) * (ρ ^ η₂ * ρ ^ (-η₂ / 2)) := by ring
              _ = 4 * δ ^ (-μ) * ρ ^ (η₂ / 2) := by rw [hadd]
          rw [← hprod]
          exact mul_le_mul h1 (by linarith) (by positivity) (by positivity)
        have h3 : δ ^ (2 * η) / (96e12 * (J : ℝ) * (I : ℝ)) ≤ mass_W / 2 := by
          dsimp [mass_W]
          have hmul := mul_le_mul_of_nonneg_right hcard_T_lb (show 0 ≤ δ ^ η * δ ^ 2 by positivity)
          have hcancel : (1 / 8 : ℝ) * δ ^ η / δ ^ 2 * (δ ^ η * δ ^ 2) = δ ^ (2 * η) / 8 := by
            have h2e : δ ^ (2 * η) = δ ^ η * δ ^ η := by rw [← Real.rpow_add hδpos]; congr 1; ring
            rw [h2e]; field_simp [hδpos.ne']
          rw [hcancel] at hmul
          have hdiv := div_le_div_of_nonneg_right hmul (show 0 ≤ 6e12 * (J : ℝ) * (I : ℝ) by positivity)
          have heq : (δ ^ (2 * η) / 8) / (6e12 * (J : ℝ) * (I : ℝ)) / 2 =
              δ ^ (2 * η) / (96e12 * (J : ℝ) * (I : ℝ)) := by ring
          linarith
        refine h2.trans (le_trans ?_ h3)
        rw [le_div_iff₀ (by positivity)]
        have hrew : 4 * δ ^ (-μ) * ρ ^ (η₂ / 2) * (96e12 * (J : ℝ) * (I : ℝ)) =
            (384e12 * (J : ℝ) * (I : ℝ) * ρ ^ (η₂ / 2) * δ ^ (-2 * η - μ)) * δ ^ (2 * η) := by
          have hadd : δ ^ (-2 * η - μ) * δ ^ (2 * η) = δ ^ (-μ) := by
            rw [← Real.rpow_add hδpos]; congr 1; ring
          calc 4 * δ ^ (-μ) * ρ ^ (η₂ / 2) * (96e12 * (J : ℝ) * (I : ℝ))
              = 384e12 * (J : ℝ) * (I : ℝ) * ρ ^ (η₂ / 2) * δ ^ (-μ) := by ring
            _ = 384e12 * (J : ℝ) * (I : ℝ) * ρ ^ (η₂ / 2) * (δ ^ (-2 * η - μ) * δ ^ (2 * η)) := by rw [hadd]
            _ = _ := by ring
        rw [hrew]
        calc (384e12 * (J : ℝ) * (I : ℝ) * ρ ^ (η₂ / 2) * δ ^ (-2 * η - μ)) * δ ^ (2 * η)
            ≤ 1 * δ ^ (2 * η) := mul_le_mul_of_nonneg_right hnum_sp (Real.rpow_nonneg hδpos.le _)
          _ = δ ^ (2 * η) := one_mul _
      have h4pos : 0 < 4 * K * lam := by positivity
      have hfin_ne0 : ENNReal.ofReal (4 * K * lam) ≠ 0 := (ENNReal.ofReal_pos.mpr h4pos).ne'
      have hfin_top : ENNReal.ofReal (4 * K * lam) ≠ ⊤ := ENNReal.ofReal_ne_top
      have hinv : (ENNReal.ofReal (4 * K * lam))⁻¹ * ENNReal.ofReal (4 * K * lam) = 1 :=
        ENNReal.inv_mul_cancel hfin_ne0 hfin_top
      have hmul_le : ENNReal.ofReal (4 * K * lam) * ENNReal.ofReal ((Q_final.card : ℝ) * (ρ ^ η₂ * ρ ^ 2)) ≤
          ENNReal.ofReal (4 * K * lam) * ∫⁻ y in W, ∑ q ∈ Q_final,
            if |⟪(q.1 : S), (nW y : S)⟫| ≤ ρ ^ (1 - η₂) then (tb ρ q).indicator (1 : S → ℝ≥0∞) y else 0 := by
        rw [← ENNReal.ofReal_mul h4pos.le, mul_comm (4 * K * lam)]
        exact (ENNReal.ofReal_le_ofReal hnum_check).trans hW_int
      calc ENNReal.ofReal ((Q_final.card : ℝ) * (ρ ^ η₂ * ρ ^ 2))
          = (ENNReal.ofReal (4 * K * lam))⁻¹ *
              (ENNReal.ofReal (4 * K * lam) * ENNReal.ofReal ((Q_final.card : ℝ) * (ρ ^ η₂ * ρ ^ 2))) := by
              rw [← mul_assoc (ENNReal.ofReal (4 * K * lam))⁻¹, hinv, one_mul]
        _ ≤ (ENNReal.ofReal (4 * K * lam))⁻¹ *
              (ENNReal.ofReal (4 * K * lam) * ∫⁻ y in W, ∑ q ∈ Q_final,
                if |⟪(q.1 : S), (nW y : S)⟫| ≤ ρ ^ (1 - η₂) then (tb ρ q).indicator (1 : S → ℝ≥0∞) y else 0) :=
              mul_le_mul' le_rfl hmul_le
        _ = _ := by rw [← mul_assoc (ENNReal.ofReal (4 * K * lam))⁻¹, hinv, one_mul]
    have hvolW : ENNReal.ofReal (C * ρ ^ ε₂) ≤ volume W := hstr Q_final hQf_sub W hNC2 hSP2
    calc ENNReal.ofReal (δ ^ ε'')
        ≤ ENNReal.ofReal (4 * C ^ 2 * (δ / (4 * ρ)) ^ ε' * ρ ^ ε₂) := ENNReal.ofReal_le_ofReal hnum_case1
      _ = ENNReal.ofReal (4 * C * (δ / (4 * ρ)) ^ ε') * ENNReal.ofReal (C * ρ ^ ε₂) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ ≤ ENNReal.ofReal lam * volume W := mul_le_mul' (ENNReal.ofReal_le_ofReal hlam_lb) hvolW
      _ ≤ volume V := hV_lb
  · -- Case 2: K * lam > ρ ^ (-η₂ / 2), apply hab
    push Not at hcase
    have hNC1 : NC ρ η₁ Q_final W := hNC_of hη₁ hnum_card1 hnum_wolff1 hnum_shade1
    have hvolW : ENNReal.ofReal (C * ρ ^ ε') ≤ volume W := hab Q_final hQf_sub W hNC1
    -- Upper bound on K from hloc₀ and total tube volume in Tof q₀
    have hK_ub : K * (C * 64 * ρ ^ 2 * (δ / (4 * ρ)) ^ ε') ≤ 8 * δ ^ (-2 * η) * ρ ^ 2 := by
      have h1 : ENNReal.ofReal (K * (C * 64 * ρ ^ 2 * (δ / (4 * ρ)) ^ ε')) ≤
          ENNReal.ofReal (8 * δ ^ (-2 * η) * ρ ^ 2) := by
        calc ENNReal.ofReal (K * (C * 64 * ρ ^ 2 * (δ / (4 * ρ)) ^ ε'))
            = ENNReal.ofReal K * ENNReal.ofReal (C * 64 * ρ ^ 2 * (δ / (4 * ρ)) ^ ε') :=
                ENNReal.ofReal_mul hKpos.le
          _ ≤ ENNReal.ofReal K * volume (Sq q₀ ∩ W) := mul_le_mul' le_rfl hloc₀
          _ ≤ ∑ p ∈ Tof q₀, volume (tb δ p ∩ (Sq q₀ ∩ W)) := hSq_mult q₀ (hQf_sub hq₀) W hW_meas
          _ ≤ ∑ _p ∈ Tof q₀, ENNReal.ofReal (8 * δ ^ 2) := Finset.sum_le_sum fun p _ =>
                (measure_mono Set.inter_subset_left).trans (volume_tb_le hδpos hδhalf p)
          _ = ENNReal.ofReal (((Tof q₀).card : ℝ) * (8 * δ ^ 2)) := by
                rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
                  ENNReal.ofReal_natCast]
          _ ≤ ENNReal.ofReal (8 * δ ^ (-2 * η) * ρ ^ 2) := by
                apply ENNReal.ofReal_le_ofReal
                have hTcard := hnc.2.2.2.2.1
                have hTof_le := hTof_ub q₀ (hQf_sub hq₀)
                have h2e : δ ^ (-η) * δ ^ (-η) = δ ^ (-2 * η) := by
                  rw [← Real.rpow_add hδpos]; congr 1; ring
                calc ((Tof q₀).card : ℝ) * (8 * δ ^ 2)
                    ≤ (δ ^ (-η) * ρ ^ 2 * (T.card : ℝ)) * (8 * δ ^ 2) :=
                        mul_le_mul_of_nonneg_right hTof_le (by positivity)
                  _ ≤ (δ ^ (-η) * ρ ^ 2 * (δ ^ (-η) / δ ^ 2)) * (8 * δ ^ 2) := by
                        have h1a := mul_le_mul_of_nonneg_left hTcard (show 0 ≤ δ ^ (-η) * ρ ^ 2 by positivity)
                        exact mul_le_mul_of_nonneg_right h1a (by positivity)
                  _ = 8 * (δ ^ (-η) * δ ^ (-η)) * ρ ^ 2 := by field_simp [hδpos.ne'] <;> ring
                  _ = 8 * δ ^ (-2 * η) * ρ ^ 2 := by rw [h2e]
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    have hlam_lb2 : 8 * C * (δ / (4 * ρ)) ^ ε' * δ ^ (2 * η) * ρ ^ (-η₂ / 2) ≤ lam := by
      have hK_le : K ≤ δ ^ (-2 * η) / (8 * C * (δ / (4 * ρ)) ^ ε') := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : (K * (8 * C * (δ / (4 * ρ)) ^ ε')) * (8 * ρ ^ 2) ≤ δ ^ (-2 * η) * (8 * ρ ^ 2) := by linarith
        exact le_of_mul_le_mul_right h1 (by positivity)
      have hmul := mul_le_mul_of_nonneg_right hK_le hlam_pos.le
      have hlt : ρ ^ (-η₂ / 2) ≤ δ ^ (-2 * η) / (8 * C * (δ / (4 * ρ)) ^ ε') * lam := hcase.le.trans hmul
      have hpos_fac : 0 < 8 * C * (δ / (4 * ρ)) ^ ε' * δ ^ (2 * η) := by positivity
      have hmul2 := mul_le_mul_of_nonneg_left hlt hpos_fac.le
      have hcancel : (8 * C * (δ / (4 * ρ)) ^ ε' * δ ^ (2 * η)) *
          (δ ^ (-2 * η) / (8 * C * (δ / (4 * ρ)) ^ ε') * lam) = lam := by
        have h1 : δ ^ (2 * η) * δ ^ (-2 * η) = 1 := by
          rw [← Real.rpow_add hδpos]; simp
        have hne : 8 * C * (δ / (4 * ρ)) ^ ε' ≠ 0 := by positivity
        calc (8 * C * (δ / (4 * ρ)) ^ ε' * δ ^ (2 * η)) *
              (δ ^ (-2 * η) / (8 * C * (δ / (4 * ρ)) ^ ε') * lam)
            = ((8 * C * (δ / (4 * ρ)) ^ ε') / (8 * C * (δ / (4 * ρ)) ^ ε')) *
              (δ ^ (2 * η) * δ ^ (-2 * η)) * lam := by ring
          _ = lam := by rw [div_self hne, h1, one_mul, one_mul]
      rw [hcancel] at hmul2
      linarith
    calc ENNReal.ofReal (δ ^ ε'')
        ≤ ENNReal.ofReal (8 * C ^ 2 * (δ / (4 * ρ)) ^ ε' * δ ^ (2 * η) * ρ ^ (-η₂ / 2) * ρ ^ ε') :=
            ENNReal.ofReal_le_ofReal hnum_case2
      _ = ENNReal.ofReal (8 * C * (δ / (4 * ρ)) ^ ε' * δ ^ (2 * η) * ρ ^ (-η₂ / 2)) *
            ENNReal.ofReal (C * ρ ^ ε') := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ ≤ ENNReal.ofReal lam * volume W := mul_le_mul' (ENNReal.ofReal_le_ofReal hlam_lb2) hvolW
      _ ≤ volume V := hV_lb

end OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3

set_option maxHeartbeats 4000000 in
theorem result : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
  open OMA.S_mo_379489 OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
    OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3 in
  intro ε₂ ε' ε'' η η₁ η₂ μ C N₀ hε₂ hε' hε'' hη hη₁ hη₂ hμ hC hN₀ hc1 hc2 hc3 hc4
  classical
  have hN₀p : (0 : ℝ) < (N₀ : ℝ) := by positivity
  have hN₀5 : (5 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmin_η : 10 * η + 3 * μ < min η₁ η₂ / (N₀ : ℝ) := by
    rw [lt_div_iff₀ hN₀p]; linarith
  have hmin_η₁ : 10 * η + 3 * μ < η₁ / (N₀ : ℝ) :=
    hmin_η.trans_le (div_le_div_of_nonneg_right (min_le_left _ _) hN₀p.le)
  have hmin_η₂ : 10 * η + 3 * μ < η₂ / (N₀ : ℝ) :=
    hmin_η.trans_le (div_le_div_of_nonneg_right (min_le_right _ _) hN₀p.le)
  have hsp_gap : 2 * η + μ < η₂ / (4 * (N₀ : ℝ)) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  let β : ℝ := min (min ((η + μ) / 8) ((min η₁ η₂ / (N₀ : ℝ) - (4 * η + μ)) / 8))
    (min ((η₂ / (2 * (N₀ : ℝ)) - (2 * η + μ)) / 8) (1 / 2))
  have hβpos : 0 < β := by
    dsimp [β]
    refine lt_min (lt_min (by linarith) (by linarith)) (lt_min ?_ (by norm_num))
    have : η₂ / (4 * (N₀ : ℝ)) < η₂ / (2 * (N₀ : ℝ)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have : 0 < η₂ * (N₀ : ℝ) := mul_pos hη₂ hN₀p; linarith
    linarith
  have hβ_loc : 2 * β ≤ (η + μ) / 4 := by
    have h : β ≤ (η + μ) / 8 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hβ_w : 2 * β ≤ (min η₁ η₂ / (N₀ : ℝ) - (4 * η + μ)) / 4 := by
    have h : β ≤ (min η₁ η₂ / (N₀ : ℝ) - (4 * η + μ)) / 8 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hβ_sp : 2 * β ≤ (η₂ / (2 * (N₀ : ℝ)) - (2 * η + μ)) / 4 := by
    have h : β ≤ (η₂ / (2 * (N₀ : ℝ)) - (2 * η + μ)) / 8 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hβ_half : β ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let M_I : ℝ := 6 + 4 * η + 2 * μ
  let CJ : ℝ := (3 + η) / (Real.log 2 * β) + 3
  let CI : ℝ := M_I / (Real.log 2 * β) + 2
  have hCJp : 0 < CJ := by dsimp [CJ]; positivity
  have hCIp : 0 < CI := by dsimp [CI, M_I]; positivity
  -- Thresholds via thr_rpow_le_one
  obtain ⟨δ_ρ, hδ_ρp, hδ_ρ⟩ := thr_rpow_le_one (K := 4) (α := 1 / (N₀ : ℝ)) (by norm_num) (by positivity)
  obtain ⟨δ_tail, hδ_tailp, hδ_tail⟩ := thr_rpow_le_one (K := 11664 * 48e12 * CJ)
    (α := 3 - 2 / (N₀ : ℝ) + η + μ - β) (by positivity) (by
      have : 2 / (N₀ : ℝ) ≤ 2 / 5 := by rw [div_le_div_iff₀ hN₀p (by norm_num)]; linarith
      linarith)
  obtain ⟨δ_loc, hδ_locp, hδ_loc⟩ := thr_rpow_le_one (K := 24e12 * CJ * CI)
    (α := η + μ - 2 * β) (by positivity) (by linarith)
  obtain ⟨δ_w1, hδ_w1p, hδ_w1⟩ := thr_rpow_le_one (K := 49e12 * 192e12 * CJ * CI)
    (α := η₁ / (N₀ : ℝ) - (4 * η + μ) - 2 * β) (by positivity) (by
      have hle : min η₁ η₂ / (N₀ : ℝ) ≤ η₁ / (N₀ : ℝ) := div_le_div_of_nonneg_right (min_le_left _ _) hN₀p.le
      linarith)
  obtain ⟨δ_w2, hδ_w2p, hδ_w2⟩ := thr_rpow_le_one (K := 49e12 * 192e12 * CJ * CI)
    (α := η₂ / (N₀ : ℝ) - (4 * η + μ) - 2 * β) (by positivity) (by
      have hle : min η₁ η₂ / (N₀ : ℝ) ≤ η₂ / (N₀ : ℝ) := div_le_div_of_nonneg_right (min_le_right _ _) hN₀p.le
      linarith)
  obtain ⟨δ_sh1, hδ_sh1p, hδ_sh1⟩ := thr_rpow_le_one (K := 800)
    (α := η₁ / (N₀ : ℝ) - (3 * η + 2 * μ)) (by norm_num) (by linarith)
  obtain ⟨δ_sh2, hδ_sh2p, hδ_sh2⟩ := thr_rpow_le_one (K := 800)
    (α := η₂ / (N₀ : ℝ) - (3 * η + 2 * μ)) (by norm_num) (by linarith)
  obtain ⟨δ_ang, hδ_angp, hδ_ang⟩ := thr_rpow_le_one (K := 2)
    (α := η₂ / (N₀ : ℝ)) (by norm_num) (by positivity)
  obtain ⟨δ_sp, hδ_spp, hδ_sp⟩ := thr_rpow_le_one (K := 384e12 * CJ * CI)
    (α := η₂ / (2 * (N₀ : ℝ)) - (2 * η + μ) - 2 * β) (by positivity) (by
      have : η₂ / (4 * (N₀ : ℝ)) < η₂ / (2 * (N₀ : ℝ)) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have : 0 < η₂ * (N₀ : ℝ) := mul_pos hη₂ hN₀p; linarith
      linarith)
  obtain ⟨δ_c1, hδ_c1p, hδ_c1⟩ := thr_rpow_le_one (K := (4 : ℝ) ^ ε' / (4 * C ^ 2))
    (α := ε'' - ((1 - 1 / (N₀ : ℝ)) * ε' + 1 / (N₀ : ℝ) * ε₂)) (by positivity) (by linarith)
  obtain ⟨δ_c2, hδ_c2p, hδ_c2⟩ := thr_rpow_le_one (K := (4 : ℝ) ^ ε' / (8 * C ^ 2))
    (α := ε'' - (ε' + 2 * η - η₂ / (2 * (N₀ : ℝ)))) (by positivity) (by linarith)
  let δA := min (min (1 / 2 : ℝ) δ_ρ) (min δ_tail δ_loc)
  let δB := min (min δ_w1 δ_w2) (min δ_sh1 δ_sh2)
  let δC := min (min δ_ang δ_sp) (min δ_c1 δ_c2)
  let δ₀ := min (min δA δB) δC
  have hδ₀p : 0 < δ₀ := by
    dsimp [δ₀, δA, δB, δC]
    exact lt_min (lt_min (lt_min (lt_min (by norm_num) hδ_ρp) (lt_min hδ_tailp hδ_locp))
      (lt_min (lt_min hδ_w1p hδ_w2p) (lt_min hδ_sh1p hδ_sh2p)))
      (lt_min (lt_min hδ_angp hδ_spp) (lt_min hδ_c1p hδ_c2p))
  refine ⟨δ₀, hδ₀p, ?_⟩
  intro δ hδpos hδle
  dsimp only
  intro T V n Q Tof hnc hn hQsub hQsep hQcard hTof_sub hTof_disj hTof_in hTof_heavy
    hloc hab hstr hmass
  have hδA : δ ≤ δA := (hδle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδB : δ ≤ δB := (hδle.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδC : δ ≤ δC := hδle.trans (min_le_right _ _)
  have hδhalf : δ ≤ 1 / 2 := (hδA.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδlt1 : δ < 1 := lt_of_le_of_lt hδhalf (by norm_num)
  let ρ : ℝ := δ ^ ((1 : ℝ) / (N₀ : ℝ))
  have hρpos : 0 < ρ := Real.rpow_pos_of_pos hδpos _
  have hρle : ρ ≤ 1 / 4 := by
    have h := hδ_ρ δ hδpos ((hδA.trans (min_le_left _ _)).trans (min_le_right _ _))
    linarith
  have hδ_negβ_ge1 : (1 : ℝ) ≤ δ ^ (-β) := by
    calc (1 : ℝ) = δ ^ (0 : ℝ) := (Real.rpow_zero δ).symm
      _ ≤ δ ^ (-β) := Real.rpow_le_rpow_of_exponent_ge hδpos hδlt1.le (by linarith)
  -- Dyadic counts J and I
  let J : ℕ := Nat.ceil ((3 + η) * Real.log (1 / δ) / Real.log 2) + 2
  let I : ℕ := Nat.ceil (M_I * Real.log (1 / δ) / Real.log 2) + 1
  have hJ1 : 1 ≤ J := by dsimp [J]; omega
  have hI1 : 1 ≤ I := by dsimp [I]; omega
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (by rw [one_lt_div hδpos]; exact hδlt1)
  have hJ_ub : (J : ℝ) ≤ CJ * δ ^ (-β) := by
    have hceil : (Nat.ceil ((3 + η) * Real.log (1 / δ) / Real.log 2) : ℝ) <
        (3 + η) * Real.log (1 / δ) / Real.log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hlog := log_inv_le_rpow hδpos hβpos
    have hterm : (3 + η) * Real.log (1 / δ) / Real.log 2 ≤ (3 + η) / (Real.log 2 * β) * δ ^ (-β) := by
      have h1 := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (3 + η) / Real.log 2 by positivity)
      have heq1 : (3 + η) / Real.log 2 * Real.log (1 / δ) = (3 + η) * Real.log (1 / δ) / Real.log 2 := by ring
      have heq2 : (3 + η) / Real.log 2 * (1 / β * δ ^ (-β)) = (3 + η) / (Real.log 2 * β) * δ ^ (-β) := by ring
      linarith
    dsimp [J, CJ]; push_cast
    linarith [mul_le_mul_of_nonneg_left hδ_negβ_ge1 (show (0 : ℝ) ≤ 3 by norm_num)]
  have hI_ub : (I : ℝ) ≤ CI * δ ^ (-β) := by
    have hceil : (Nat.ceil (M_I * Real.log (1 / δ) / Real.log 2) : ℝ) <
        M_I * Real.log (1 / δ) / Real.log 2 + 1 := Nat.ceil_lt_add_one (by dsimp [M_I]; positivity)
    have hlog := log_inv_le_rpow hδpos hβpos
    have hterm : M_I * Real.log (1 / δ) / Real.log 2 ≤ M_I / (Real.log 2 * β) * δ ^ (-β) := by
      have h1 := mul_le_mul_of_nonneg_left hlog (show 0 ≤ M_I / Real.log 2 by dsimp [M_I]; positivity)
      have heq1 : M_I / Real.log 2 * Real.log (1 / δ) = M_I * Real.log (1 / δ) / Real.log 2 := by ring
      have heq2 : M_I / Real.log 2 * (1 / β * δ ^ (-β)) = M_I / (Real.log 2 * β) * δ ^ (-β) := by ring
      linarith
    dsimp [I, CI]; push_cast
    linarith [mul_le_mul_of_nonneg_left hδ_negβ_ge1 (show (0 : ℝ) ≤ 2 by norm_num)]
  have hJI_ub : (J : ℝ) * (I : ℝ) ≤ CJ * CI * δ ^ (-2 * β) := by
    have h2β : δ ^ (-β) * δ ^ (-β) = δ ^ (-2 * β) := by
      rw [← Real.rpow_add hδpos]; congr 1; ring
    calc (J : ℝ) * (I : ℝ) ≤ (CJ * δ ^ (-β)) * (CI * δ ^ (-β)) :=
          mul_le_mul hJ_ub hI_ub (Nat.cast_nonneg _) (by positivity)
      _ = CJ * CI * (δ ^ (-β) * δ ^ (-β)) := by ring
      _ = CJ * CI * δ ^ (-2 * β) := by rw [h2β]
  have hT_lt_2J : T.card < 2 ^ J := by
    have hreal : (T.card : ℝ) < (2 : ℝ) ^ J := by
      have hlog_lt : Real.log ((1 / δ) ^ (3 + η)) < Real.log ((2 : ℝ) ^ J) := by
        rw [Real.log_rpow (by positivity), Real.log_pow]
        have hceil := Nat.le_ceil ((3 + η) * Real.log (1 / δ) / Real.log 2)
        have hJge : (3 + η) * Real.log (1 / δ) / Real.log 2 + 1 < (J : ℝ) := by
          dsimp [J]; push_cast; linarith
        have hmul := mul_lt_mul_of_pos_right hJge hlog2
        rw [add_mul, div_mul_cancel₀ _ hlog2.ne'] at hmul
        linarith
      have hpow_lt : (1 / δ) ^ (3 + η) < (2 : ℝ) ^ J :=
        (Real.log_lt_log_iff (Real.rpow_pos_of_pos (by positivity) _) (by positivity)).mp hlog_lt
      have hcard_le : (T.card : ℝ) ≤ (1 / δ) ^ (3 + η) := by
        have h1 : δ ^ (-η) / δ ^ 2 = (1 / δ) ^ (2 + η) := by
          rw [one_div, Real.inv_rpow hδpos.le, Real.rpow_add hδpos, Real.rpow_two,
            Real.rpow_neg hδpos.le, div_eq_mul_inv, mul_inv, mul_comm]
        have h2 : (1 / δ) ^ (2 + η) ≤ (1 / δ) ^ (3 + η) :=
          Real.rpow_le_rpow_of_exponent_le (by rw [one_le_div hδpos]; exact hδlt1.le) (by linarith)
        exact hnc.2.2.2.2.1.trans (h1 ▸ h2)
      exact lt_of_le_of_lt hcard_le hpow_lt
    exact_mod_cast hreal
  have h2_negI : (2 : ℝ) ^ (-(I : ℝ)) ≤ δ ^ M_I := by
    have hlog_le : Real.log ((2 : ℝ) ^ (-(I : ℝ))) ≤ Real.log (δ ^ M_I) := by
      rw [Real.log_rpow (by norm_num), Real.log_rpow hδpos]
      have hceil := Nat.le_ceil (M_I * Real.log (1 / δ) / Real.log 2)
      have hIge : M_I * Real.log (1 / δ) / Real.log 2 ≤ (I : ℝ) := by
        dsimp [I]; push_cast; linarith
      have hmul := mul_le_mul_of_nonneg_right hIge hlog2.le
      rw [div_mul_cancel₀ _ hlog2.ne', one_div, Real.log_inv] at hmul
      linarith
    exact (Real.log_le_log_iff (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hδpos _)).mp hlog_le
  -- Step 1: dyadic pigeonhole on K
  obtain ⟨j, Sq, hj_lt, hSq_meas, hSq_sub, hSq_ang, hSq_mult, hK_mass⟩ :=
    dyadic_pigeonhole_K hδpos.le hJ1 (by positivity) hnc.1 hn hTof_sub hTof_in hT_lt_2J hmass
  let K : ℝ := (2 : ℝ) ^ j
  have hK1 : 1 ≤ K := by
    dsimp [K]; exact one_le_pow₀ (by norm_num)
  have hK_ub_J : K ≤ 8 * δ ^ (-(3 + η)) := by
    have hj_le : (j : ℝ) ≤ (3 + η) * Real.log (1 / δ) / Real.log 2 + 3 := by
      have hj1 : (j : ℝ) ≤ (J : ℝ) := by exact_mod_cast hj_lt.le
      have hceil : (Nat.ceil ((3 + η) * Real.log (1 / δ) / Real.log 2) : ℝ) <
          (3 + η) * Real.log (1 / δ) / Real.log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
      dsimp [J] at hj1; push_cast at hj1; linarith
    have hlog_le : Real.log K ≤ Real.log (8 * δ ^ (-(3 + η))) := by
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hδpos _).ne',
        show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow, Real.log_rpow hδpos]
      rw [Real.log_pow]
      have hmul := mul_le_mul_of_nonneg_right hj_le hlog2.le
      rw [add_mul, div_mul_cancel₀ _ hlog2.ne', one_div, Real.log_inv] at hmul
      push_cast; linarith
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_le
  -- Step 2: grid density pigeonhole on lam
  have htail_ok : 2 * K * (Q.card : ℝ) * 729 * (2 : ℝ) ^ (-(I : ℝ)) ≤
      (T.card : ℝ) * (δ ^ η * δ ^ 2) / 3e12 / (J : ℝ) / 2 := by
    have hcard_T : (1 / 8 : ℝ) * δ ^ η / δ ^ 2 ≤ (T.card : ℝ) := nc_card_lb hδpos hδhalf hnc
    have hrhs_lb : δ ^ (2 * η) / (48e12 * (J : ℝ)) ≤
        (T.card : ℝ) * (δ ^ η * δ ^ 2) / 3e12 / (J : ℝ) / 2 := by
      have hmul := mul_le_mul_of_nonneg_right hcard_T (show 0 ≤ δ ^ η * δ ^ 2 by positivity)
      have hcancel : (1 / 8 : ℝ) * δ ^ η / δ ^ 2 * (δ ^ η * δ ^ 2) = δ ^ (2 * η) / 8 := by
        have h2e : δ ^ (2 * η) = δ ^ η * δ ^ η := by rw [← Real.rpow_add hδpos]; congr 1; ring
        rw [h2e]; field_simp [hδpos.ne']
      rw [hcancel] at hmul
      have hdiv := div_le_div_of_nonneg_right hmul (show 0 ≤ 3e12 * (J : ℝ) * 2 by positivity)
      have h1 : (T.card : ℝ) * (δ ^ η * δ ^ 2) / 3e12 / (J : ℝ) / 2 =
          (T.card : ℝ) * (δ ^ η * δ ^ 2) / (3e12 * (J : ℝ) * 2) := by ring
      have h2 : (δ ^ (2 * η) / 8) / (3e12 * (J : ℝ) * 2) = δ ^ (2 * η) / (48e12 * (J : ℝ)) := by ring
      linarith
    have hlhs_ub : 2 * K * (Q.card : ℝ) * 729 * (2 : ℝ) ^ (-(I : ℝ)) ≤
        11664 * δ ^ (3 - 2 / (N₀ : ℝ) + 3 * η + μ) := by
      have hρ2 : ρ ^ 2 = δ ^ (2 / (N₀ : ℝ)) := by
        dsimp [ρ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hδpos.le]; congr 1; push_cast; ring
      have hprod : 2 * (8 * δ ^ (-(3 + η))) * (δ ^ (-μ) / ρ ^ 2) * 729 * δ ^ M_I =
          11664 * δ ^ (3 - 2 / (N₀ : ℝ) + 3 * η + μ) := by
        rw [hρ2, div_eq_mul_inv, ← Real.rpow_neg hδpos.le]
        have hpow : δ ^ (-(3 + η)) * δ ^ (-μ) * δ ^ (-(2 / (N₀ : ℝ))) * δ ^ M_I =
            δ ^ (3 - 2 / (N₀ : ℝ) + 3 * η + μ) := by
          rw [← Real.rpow_add hδpos, ← Real.rpow_add hδpos, ← Real.rpow_add hδpos]
          congr 1; dsimp [M_I]; ring
        calc 2 * (8 * δ ^ (-(3 + η))) * (δ ^ (-μ) * δ ^ (-(2 / (N₀ : ℝ)))) * 729 * δ ^ M_I
            = 11664 * (δ ^ (-(3 + η)) * δ ^ (-μ) * δ ^ (-(2 / (N₀ : ℝ))) * δ ^ M_I) := by ring
          _ = 11664 * δ ^ (3 - 2 / (N₀ : ℝ) + 3 * η + μ) := by rw [hpow]
      rw [← hprod]
      have h1 : 2 * K * (Q.card : ℝ) * 729 ≤ 2 * (8 * δ ^ (-(3 + η))) * (δ ^ (-μ) / ρ ^ 2) * 729 := by
        have h1a : 2 * K ≤ 2 * (8 * δ ^ (-(3 + η))) := by linarith
        have h1b := mul_le_mul h1a hQcard (Nat.cast_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_right h1b (by norm_num)
      exact mul_le_mul h1 h2_negI (Real.rpow_nonneg (by norm_num) _) (by positivity)
    refine hlhs_ub.trans (le_trans ?_ hrhs_lb)
    rw [le_div_iff₀ (by positivity)]
    have hht := hδ_tail δ hδpos ((hδA.trans (min_le_right _ _)).trans (min_le_left _ _))
    calc 11664 * δ ^ (3 - 2 / (N₀ : ℝ) + 3 * η + μ) * (48e12 * (J : ℝ))
        ≤ 11664 * δ ^ (3 - 2 / (N₀ : ℝ) + 3 * η + μ) * (48e12 * (CJ * δ ^ (-β))) := by
            have h1 := mul_le_mul_of_nonneg_left hJ_ub (by norm_num : (0 : ℝ) ≤ 48e12)
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (11664 * 48e12 * CJ * δ ^ (3 - 2 / (N₀ : ℝ) + η + μ - β)) * δ ^ (2 * η) := by
            have hadd : δ ^ (3 - 2 / (N₀ : ℝ) + η + μ - β) * δ ^ (2 * η) =
                δ ^ (3 - 2 / (N₀ : ℝ) + 3 * η + μ) * δ ^ (-β) := by
              rw [← Real.rpow_add hδpos, ← Real.rpow_add hδpos]; congr 1; ring
            calc 11664 * δ ^ (3 - 2 / (N₀ : ℝ) + 3 * η + μ) * (48e12 * (CJ * δ ^ (-β)))
                = 11664 * 48e12 * CJ * (δ ^ (3 - 2 / (N₀ : ℝ) + 3 * η + μ) * δ ^ (-β)) := by ring
              _ = 11664 * 48e12 * CJ * (δ ^ (3 - 2 / (N₀ : ℝ) + η + μ - β) * δ ^ (2 * η)) := by rw [← hadd]
              _ = _ := by ring
      _ ≤ 1 * δ ^ (2 * η) := mul_le_mul_of_nonneg_right hht (Real.rpow_nonneg hδpos.le _)
      _ = δ ^ (2 * η) := one_mul _
  obtain ⟨lam, G, hlam_pos, hlam_le, hG_disj, _hW_meas, hV_lb, hB_dens_both, hW_mass⟩ :=
    dyadic_grid_density hρpos hρle hK1 (by positivity) hI1
      (fun q hq => hnc.2.2.1 q (hQsub hq)) hSq_meas hSq_sub hK_mass htail_ok
  -- Step 3: verify all numeric bounds and close via dyadic_grid_closure
  have hρ_pow : ∀ a : ℝ, ρ ^ a = δ ^ (a / (N₀ : ℝ)) := fun a => by
    dsimp [ρ]; rw [← Real.rpow_mul hδpos.le]; congr 1; ring
  have hδ'_pow : (δ / (4 * ρ)) ^ ε' = (1 / (4 : ℝ) ^ ε') * δ ^ ((1 - 1 / (N₀ : ℝ)) * ε') := by
    have heq : δ / (4 * ρ) = (1 / 4) * δ ^ (1 - 1 / (N₀ : ℝ)) := by
      dsimp [ρ]; rw [Real.rpow_sub hδpos, Real.rpow_one]; ring
    rw [heq, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hδpos.le _),
      ← Real.rpow_mul hδpos.le, one_div (4 : ℝ), Real.inv_rpow (by norm_num), one_div ((4 : ℝ) ^ ε')]
  apply dyadic_grid_closure hδpos hδhalf hρpos hρle hC hη hη₁ hη₂ hμ hK1 hlam_pos hlam_le hJ1 hI1
    hnc hQsub hQsep hQcard hTof_sub hTof_disj hTof_in hTof_heavy
    hSq_meas hSq_sub hSq_ang hSq_mult hG_disj hV_lb (fun idx hidx => (hB_dens_both idx hidx).2)
    hW_mass hloc hab hstr
  · -- hnum_loc
    have h := hδ_loc δ hδpos ((hδA.trans (min_le_right _ _)).trans (min_le_right _ _))
    calc 24e12 * (J : ℝ) * (I : ℝ) * δ ^ (η + μ)
        = 24e12 * ((J : ℝ) * (I : ℝ)) * δ ^ (η + μ) := by ring
      _ ≤ 24e12 * (CJ * CI * δ ^ (-2 * β)) * δ ^ (η + μ) := by
            have h1 := mul_le_mul_of_nonneg_left hJI_ub (by norm_num : (0 : ℝ) ≤ 24e12)
            exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hδpos.le _)
      _ = 24e12 * CJ * CI * δ ^ (η + μ - 2 * β) := by
            have e : δ ^ (-2 * β) * δ ^ (η + μ) = δ ^ (η + μ - 2 * β) := by
              rw [← Real.rpow_add hδpos]; congr 1; ring
            linear_combination (24e12 * CJ * CI) * e
      _ ≤ 1 := h
  · -- hnum_card1
    rw [hρ_pow]
    refine Real.rpow_le_rpow_of_exponent_ge hδpos hδlt1.le ?_
    rw [neg_div]
    linarith only [hmin_η₁, hη, hμ]
  · -- hnum_card2
    rw [hρ_pow]
    refine Real.rpow_le_rpow_of_exponent_ge hδpos hδlt1.le ?_
    rw [neg_div]
    linarith only [hmin_η₂, hη, hμ]
  · -- hnum_wolff1
    have h := hδ_w1 δ hδpos ((hδB.trans (min_le_left _ _)).trans (min_le_left _ _))
    rw [hρ_pow]
    calc (49e12 * 192e12 * (J : ℝ) * (I : ℝ)) * δ ^ (-4 * η - μ)
        = 49e12 * 192e12 * ((J : ℝ) * (I : ℝ)) * δ ^ (-4 * η - μ) := by ring
      _ ≤ 49e12 * 192e12 * (CJ * CI * δ ^ (-2 * β)) * δ ^ (-4 * η - μ) := by
            have h1 := mul_le_mul_of_nonneg_left hJI_ub (by norm_num : (0 : ℝ) ≤ 49e12 * 192e12)
            exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hδpos.le _)
      _ = (49e12 * 192e12 * CJ * CI * δ ^ (η₁ / (N₀ : ℝ) - (4 * η + μ) - 2 * β)) * δ ^ (-η₁ / (N₀ : ℝ)) := by
            have hadd : δ ^ (η₁ / (N₀ : ℝ) - (4 * η + μ) - 2 * β) * δ ^ (-η₁ / (N₀ : ℝ)) =
                δ ^ (-2 * β) * δ ^ (-4 * η - μ) := by
              rw [← Real.rpow_add hδpos, ← Real.rpow_add hδpos]; congr 1; ring
            calc 49e12 * 192e12 * (CJ * CI * δ ^ (-2 * β)) * δ ^ (-4 * η - μ)
                = 49e12 * 192e12 * CJ * CI * (δ ^ (-2 * β) * δ ^ (-4 * η - μ)) := by ring
              _ = 49e12 * 192e12 * CJ * CI * (δ ^ (η₁ / (N₀ : ℝ) - (4 * η + μ) - 2 * β) * δ ^ (-η₁ / (N₀ : ℝ))) := by
                  rw [← hadd]
              _ = _ := by ring
      _ ≤ 1 * δ ^ (-η₁ / (N₀ : ℝ)) := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hδpos.le _)
      _ = δ ^ (-η₁ / (N₀ : ℝ)) := one_mul _
  · -- hnum_wolff2
    have h := hδ_w2 δ hδpos ((hδB.trans (min_le_left _ _)).trans (min_le_right _ _))
    rw [hρ_pow]
    calc (49e12 * 192e12 * (J : ℝ) * (I : ℝ)) * δ ^ (-4 * η - μ)
        = 49e12 * 192e12 * ((J : ℝ) * (I : ℝ)) * δ ^ (-4 * η - μ) := by ring
      _ ≤ 49e12 * 192e12 * (CJ * CI * δ ^ (-2 * β)) * δ ^ (-4 * η - μ) := by
            have h1 := mul_le_mul_of_nonneg_left hJI_ub (by norm_num : (0 : ℝ) ≤ 49e12 * 192e12)
            exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hδpos.le _)
      _ = (49e12 * 192e12 * CJ * CI * δ ^ (η₂ / (N₀ : ℝ) - (4 * η + μ) - 2 * β)) * δ ^ (-η₂ / (N₀ : ℝ)) := by
            have hadd : δ ^ (η₂ / (N₀ : ℝ) - (4 * η + μ) - 2 * β) * δ ^ (-η₂ / (N₀ : ℝ)) =
                δ ^ (-2 * β) * δ ^ (-4 * η - μ) := by
              rw [← Real.rpow_add hδpos, ← Real.rpow_add hδpos]; congr 1; ring
            calc 49e12 * 192e12 * (CJ * CI * δ ^ (-2 * β)) * δ ^ (-4 * η - μ)
                = 49e12 * 192e12 * CJ * CI * (δ ^ (-2 * β) * δ ^ (-4 * η - μ)) := by ring
              _ = 49e12 * 192e12 * CJ * CI * (δ ^ (η₂ / (N₀ : ℝ) - (4 * η + μ) - 2 * β) * δ ^ (-η₂ / (N₀ : ℝ))) := by
                  rw [← hadd]
              _ = _ := by ring
      _ ≤ 1 * δ ^ (-η₂ / (N₀ : ℝ)) := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hδpos.le _)
      _ = δ ^ (-η₂ / (N₀ : ℝ)) := one_mul _
  · -- hnum_shade1
    have h := hδ_sh1 δ hδpos ((hδB.trans (min_le_right _ _)).trans (min_le_left _ _))
    rw [hρ_pow, le_div_iff₀ (by norm_num)]
    have hsplit : 800 * δ ^ (η₁ / (N₀ : ℝ)) =
        (800 * δ ^ (η₁ / (N₀ : ℝ) - (3 * η + 2 * μ))) * δ ^ (3 * η + 2 * μ) := by
      rw [mul_assoc, ← Real.rpow_add hδpos]; congr 2; ring
    have hcomm : δ ^ (η₁ / (N₀ : ℝ)) * 800 = 800 * δ ^ (η₁ / (N₀ : ℝ)) := mul_comm _ _
    rw [hcomm, hsplit]
    calc (800 * δ ^ (η₁ / (N₀ : ℝ) - (3 * η + 2 * μ))) * δ ^ (3 * η + 2 * μ)
        ≤ 1 * δ ^ (3 * η + 2 * μ) := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hδpos.le _)
      _ = δ ^ (3 * η + 2 * μ) := one_mul _
  · -- hnum_shade2
    have h := hδ_sh2 δ hδpos ((hδB.trans (min_le_right _ _)).trans (min_le_right _ _))
    rw [hρ_pow, le_div_iff₀ (by norm_num)]
    have hsplit : 800 * δ ^ (η₂ / (N₀ : ℝ)) =
        (800 * δ ^ (η₂ / (N₀ : ℝ) - (3 * η + 2 * μ))) * δ ^ (3 * η + 2 * μ) := by
      rw [mul_assoc, ← Real.rpow_add hδpos]; congr 2; ring
    have hcomm : δ ^ (η₂ / (N₀ : ℝ)) * 800 = 800 * δ ^ (η₂ / (N₀ : ℝ)) := mul_comm _ _
    rw [hcomm, hsplit]
    calc (800 * δ ^ (η₂ / (N₀ : ℝ) - (3 * η + 2 * μ))) * δ ^ (3 * η + 2 * μ)
        ≤ 1 * δ ^ (3 * η + 2 * μ) := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hδpos.le _)
      _ = δ ^ (3 * η + 2 * μ) := one_mul _
  · -- hnum_ang
    have h := hδ_ang δ hδpos ((hδC.trans (min_le_left _ _)).trans (min_le_left _ _))
    have hsplit : ρ = ρ ^ η₂ * ρ ^ (1 - η₂) := by
      rw [← Real.rpow_add hρpos, add_sub_cancel, Real.rpow_one]
    calc 2 * ρ = 2 * (ρ ^ η₂ * ρ ^ (1 - η₂)) := congrArg (fun y : ℝ => 2 * y) hsplit
      _ = 2 * (δ ^ (η₂ / (N₀ : ℝ)) * ρ ^ (1 - η₂)) := by rw [hρ_pow η₂]
      _ = (2 * δ ^ (η₂ / (N₀ : ℝ))) * ρ ^ (1 - η₂) := by ring
      _ ≤ 1 * ρ ^ (1 - η₂) := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hρpos.le _)
      _ = ρ ^ (1 - η₂) := one_mul _
  · -- hnum_sp
    have h := hδ_sp δ hδpos ((hδC.trans (min_le_left _ _)).trans (min_le_right _ _))
    rw [hρ_pow]
    calc 384e12 * (J : ℝ) * (I : ℝ) * δ ^ (η₂ / 2 / (N₀ : ℝ)) * δ ^ (-2 * η - μ)
        = 384e12 * ((J : ℝ) * (I : ℝ)) * (δ ^ (η₂ / 2 / (N₀ : ℝ)) * δ ^ (-2 * η - μ)) := by ring
      _ ≤ 384e12 * (CJ * CI * δ ^ (-2 * β)) * (δ ^ (η₂ / 2 / (N₀ : ℝ)) * δ ^ (-2 * η - μ)) := by
            have h1 := mul_le_mul_of_nonneg_left hJI_ub (by norm_num : (0 : ℝ) ≤ 384e12)
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 384e12 * CJ * CI * δ ^ (η₂ / (2 * (N₀ : ℝ)) - (2 * η + μ) - 2 * β) := by
            have hadd : δ ^ (-2 * β) * (δ ^ (η₂ / 2 / (N₀ : ℝ)) * δ ^ (-2 * η - μ)) =
                δ ^ (η₂ / (2 * (N₀ : ℝ)) - (2 * η + μ) - 2 * β) := by
              rw [← Real.rpow_add hδpos, ← Real.rpow_add hδpos]; congr 1; ring
            calc 384e12 * (CJ * CI * δ ^ (-2 * β)) * (δ ^ (η₂ / 2 / (N₀ : ℝ)) * δ ^ (-2 * η - μ))
                = 384e12 * CJ * CI * (δ ^ (-2 * β) * (δ ^ (η₂ / 2 / (N₀ : ℝ)) * δ ^ (-2 * η - μ))) := by ring
              _ = _ := by rw [hadd]
      _ ≤ 1 := h
  · -- hnum_case1
    have h := hδ_c1 δ hδpos ((hδC.trans (min_le_right _ _)).trans (min_le_left _ _))
    rw [hδ'_pow, hρ_pow]
    have hrhs : 4 * C ^ 2 * (1 / (4 : ℝ) ^ ε' * δ ^ ((1 - 1 / (N₀ : ℝ)) * ε')) * δ ^ (ε₂ / (N₀ : ℝ)) =
        (4 * C ^ 2 / (4 : ℝ) ^ ε') * δ ^ ((1 - 1 / (N₀ : ℝ)) * ε' + 1 / (N₀ : ℝ) * ε₂) := by
      have hadd : δ ^ ((1 - 1 / (N₀ : ℝ)) * ε') * δ ^ (ε₂ / (N₀ : ℝ)) =
          δ ^ ((1 - 1 / (N₀ : ℝ)) * ε' + 1 / (N₀ : ℝ) * ε₂) := by
        rw [← Real.rpow_add hδpos]; congr 1; ring
      calc 4 * C ^ 2 * (1 / (4 : ℝ) ^ ε' * δ ^ ((1 - 1 / (N₀ : ℝ)) * ε')) * δ ^ (ε₂ / (N₀ : ℝ))
          = (4 * C ^ 2 / (4 : ℝ) ^ ε') * (δ ^ ((1 - 1 / (N₀ : ℝ)) * ε') * δ ^ (ε₂ / (N₀ : ℝ))) := by ring
        _ = _ := by rw [hadd]
    rw [hrhs]
    have hsplit : δ ^ ε'' =
        δ ^ (ε'' - ((1 - 1 / (N₀ : ℝ)) * ε' + 1 / (N₀ : ℝ) * ε₂)) *
          δ ^ ((1 - 1 / (N₀ : ℝ)) * ε' + 1 / (N₀ : ℝ) * ε₂) := by
      rw [← Real.rpow_add hδpos]; congr 1; ring
    rw [hsplit]
    have hle1 : δ ^ (ε'' - ((1 - 1 / (N₀ : ℝ)) * ε' + 1 / (N₀ : ℝ) * ε₂)) ≤ 4 * C ^ 2 / (4 : ℝ) ^ ε' := by
      have hpos1 : 0 < 4 * C ^ 2 / (4 : ℝ) ^ ε' := by positivity
      have hmul := mul_le_mul_of_nonneg_left h hpos1.le
      have hcancel : (4 * C ^ 2 / (4 : ℝ) ^ ε') * ((4 : ℝ) ^ ε' / (4 * C ^ 2) *
          δ ^ (ε'' - ((1 - 1 / (N₀ : ℝ)) * ε' + 1 / (N₀ : ℝ) * ε₂))) =
          δ ^ (ε'' - ((1 - 1 / (N₀ : ℝ)) * ε' + 1 / (N₀ : ℝ) * ε₂)) := by
        have hne1 : (4 : ℝ) ^ ε' ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        have hne2 : 4 * C ^ 2 ≠ 0 := by positivity
        field_simp [hne1, hne2]
      linarith
    exact mul_le_mul_of_nonneg_right hle1 (Real.rpow_nonneg hδpos.le _)
  · -- hnum_case2
    have h := hδ_c2 δ hδpos ((hδC.trans (min_le_right _ _)).trans (min_le_right _ _))
    rw [hδ'_pow, hρ_pow, hρ_pow]
    have hrhs : 8 * C ^ 2 * (1 / (4 : ℝ) ^ ε' * δ ^ ((1 - 1 / (N₀ : ℝ)) * ε')) * δ ^ (2 * η) *
        δ ^ (-η₂ / 2 / (N₀ : ℝ)) * δ ^ (ε' / (N₀ : ℝ)) =
        (8 * C ^ 2 / (4 : ℝ) ^ ε') * δ ^ (ε' + 2 * η - η₂ / (2 * (N₀ : ℝ))) := by
      have hadd : δ ^ ((1 - 1 / (N₀ : ℝ)) * ε') * δ ^ (2 * η) *
          δ ^ (-η₂ / 2 / (N₀ : ℝ)) * δ ^ (ε' / (N₀ : ℝ)) =
          δ ^ (ε' + 2 * η - η₂ / (2 * (N₀ : ℝ))) := by
        rw [← Real.rpow_add hδpos, ← Real.rpow_add hδpos, ← Real.rpow_add hδpos]
        congr 1; ring
      calc 8 * C ^ 2 * (1 / (4 : ℝ) ^ ε' * δ ^ ((1 - 1 / (N₀ : ℝ)) * ε')) * δ ^ (2 * η) *
            δ ^ (-η₂ / 2 / (N₀ : ℝ)) * δ ^ (ε' / (N₀ : ℝ))
          = (8 * C ^ 2 / (4 : ℝ) ^ ε') * (δ ^ ((1 - 1 / (N₀ : ℝ)) * ε') * δ ^ (2 * η) *
              δ ^ (-η₂ / 2 / (N₀ : ℝ)) * δ ^ (ε' / (N₀ : ℝ))) := by ring
        _ = _ := by rw [hadd]
    rw [hrhs]
    have hsplit : δ ^ ε'' =
        δ ^ (ε'' - (ε' + 2 * η - η₂ / (2 * (N₀ : ℝ)))) *
          δ ^ (ε' + 2 * η - η₂ / (2 * (N₀ : ℝ))) := by
      rw [← Real.rpow_add hδpos]; congr 1; ring
    rw [hsplit]
    have hle1 : δ ^ (ε'' - (ε' + 2 * η - η₂ / (2 * (N₀ : ℝ)))) ≤ 8 * C ^ 2 / (4 : ℝ) ^ ε' := by
      have hpos1 : 0 < 8 * C ^ 2 / (4 : ℝ) ^ ε' := by positivity
      have hmul := mul_le_mul_of_nonneg_left h hpos1.le
      have hcancel : (8 * C ^ 2 / (4 : ℝ) ^ ε') * ((4 : ℝ) ^ ε' / (8 * C ^ 2) *
          δ ^ (ε'' - (ε' + 2 * η - η₂ / (2 * (N₀ : ℝ))))) =
          δ ^ (ε'' - (ε' + 2 * η - η₂ / (2 * (N₀ : ℝ)))) := by
        have hne1 : (4 : ℝ) ^ ε' ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        have hne2 : 8 * C ^ 2 ≠ 0 := by positivity
        field_simp [hne1, hne2]
      linarith
    exact mul_le_mul_of_nonneg_right hle1 (Real.rpow_nonneg hδpos.le _)

end Child2

theorem OMA.solution : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 :=
  OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.main Child0.result Child1.result Child2.result
