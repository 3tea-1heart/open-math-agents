import OMAReductions.R_g_ip_proximity_delta_minus_1_R2_H3_R1
import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Data.Int.GCD

/-!
# Proof of `g-ip-proximity-delta-minus-1.R2.H3.R1.H3`

Author: Xavier Butler (with AI research assistance)

Two-magnitude (bimodular `{0, ±q, ±2q}`) proximity bound in kernel form:
- Case 1 (`B` bimodular `{0, ±q, ±2q}`): elementary Veselov–Chirkov vertex-edge argument
  with `2 × 2` parity uniqueness and `basis_bound`.
- Case 2 (`[c; B]` bimodular `{0, ±q, ±2q}`): support-restricted rank decomposition,
  unimodular vertex integrality, and Veselov–Chirkov Theorem 1 via PID lattice splitting.
-/

namespace OMA.IPProximityR2H3R1H3

open OMA.S_g_ip_proximity_delta_minus_1
open OMA.R_g_ip_proximity_delta_minus_1_R2_H3_R1
open Matrix

/-! ### Section 1: Sign-Flip Reduction to `v ≥ 0` -/

private def augment {r s : ℕ} (c : Fin s → ℤ) (B : Matrix (Fin r) (Fin s) ℤ) :
    Matrix (Fin (r + 1)) (Fin s) ℤ :=
  Matrix.of (Fin.cons c (fun i => B i))

private lemma abs_minor_col_scale {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (σ : Fin n → ℤ) (hσ : ∀ j, σ j = 1 ∨ σ j = -1) (e : Fin m → Fin n) :
    |minor (Matrix.of fun i j => A i j * σ j) e| = |minor A e| := by
  unfold minor
  have hsub : (Matrix.of fun i j => A i j * σ j).submatrix id e =
      (A.submatrix id e) * Matrix.diagonal (fun j => σ (e j)) := by
    ext i j
    simp [Matrix.mul_diagonal]
  rw [hsub, Matrix.det_mul, Matrix.det_diagonal, abs_mul]
  have hprod : |∏ j : Fin m, σ (e j)| = 1 := by
    rw [Finset.abs_prod]
    apply Finset.prod_eq_one
    intro j _
    rcases hσ (e j) with h | h <;> simp [h]
  rw [hprod, mul_one]

private lemma reduce_nonneg {r s g D : ℕ}
    (B : Matrix (Fin r) (Fin s) ℤ) (c : Fin s → ℤ) (v : Fin s → ℝ)
    (hr : ∃ e, minor B e ≠ 0)
    (hb : ∀ e, (g : ℤ) * |minor B e| ≤ D)
    (hc : ∀ f, |minor (augment c B) f| ≤ (D : ℤ))
    (hv : ∀ i, ∑ j, (B i j : ℝ) * v j = 0)
    (hi : ∀ d : Fin s → ℝ, (∀ i, ∑ j, (B i j : ℝ) * d j = 0) →
      (∀ j, (∃ a : ℤ, v j = a) → d j = 0) → d = 0)
    (ha : ∀ x : Fin s → ℤ, (∀ i, ∑ j, B i j * x j = 0) →
      (∀ j, ⌊min 0 (v j)⌋ ≤ x j ∧ x j ≤ ⌈max 0 (v j)⌉) → x = 0) :
    ∃ (B' : Matrix (Fin r) (Fin s) ℤ) (c' : Fin s → ℤ) (v' : Fin s → ℝ),
      (∀ e, |minor B' e| = |minor B e|) ∧
      (∀ f, |minor (augment c' B') f| = |minor (augment c B) f|) ∧
      (∃ e, minor B' e ≠ 0) ∧
      (∀ e, (g : ℤ) * |minor B' e| ≤ D) ∧
      (∀ f, |minor (augment c' B') f| ≤ (D : ℤ)) ∧
      (∀ j, 0 ≤ v' j) ∧
      (∑ j, (c' j : ℝ) * v' j = ∑ j, (c j : ℝ) * v j) ∧
      (∀ i, ∑ j, (B' i j : ℝ) * v' j = 0) ∧
      (∀ d : Fin s → ℝ, (∀ i, ∑ j, (B' i j : ℝ) * d j = 0) →
        (∀ j, (∃ a : ℤ, v' j = a) → d j = 0) → d = 0) ∧
      (∀ x : Fin s → ℤ, (∀ i, ∑ j, B' i j * x j = 0) →
        (∀ j, 0 ≤ x j ∧ x j ≤ ⌈v' j⌉) → x = 0) := by
  classical
  let σ : Fin s → ℤ := fun j => if v j < 0 then -1 else 1
  have hσ : ∀ j, σ j = 1 ∨ σ j = -1 := fun j => by
    dsimp [σ]; split_ifs <;> simp
  have hσ_sq : ∀ j, σ j * σ j = 1 := fun j => by
    rcases hσ j with h | h <;> simp [h]
  have hσ_sq_r : ∀ j, (σ j : ℝ) * (σ j : ℝ) = 1 := fun j => by
    exact_mod_cast hσ_sq j
  let B' : Matrix (Fin r) (Fin s) ℤ := Matrix.of fun i j => B i j * σ j
  let c' : Fin s → ℤ := fun j => c j * σ j
  let v' : Fin s → ℝ := fun j => (σ j : ℝ) * v j
  have hB_abs : ∀ e, |minor B' e| = |minor B e| :=
    fun e => abs_minor_col_scale B σ hσ e
  have hM_eq : augment c' B' = Matrix.of (fun i j => augment c B i j * σ j) := by
    ext i j
    refine Fin.cases ?_ (fun k => ?_) i <;> simp [augment, B', c']
  have hM_abs : ∀ f, |minor (augment c' B') f| = |minor (augment c B) f| := fun f => by
    rw [hM_eq]
    exact abs_minor_col_scale (augment c B) σ hσ f
  refine ⟨B', c', v', hB_abs, hM_abs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨e, he⟩ := hr
    refine ⟨e, fun h0 => he ?_⟩
    have := hB_abs e
    rw [h0, abs_zero] at this
    exact abs_eq_zero.mp this.symm
  · intro e; rw [hB_abs e]; exact hb e
  · intro f; rw [hM_abs f]; exact hc f
  · intro j
    dsimp [v', σ]
    split_ifs with h
    · push_cast; linarith
    · push_cast; linarith
  · apply Finset.sum_congr rfl
    intro j _
    dsimp [c', v']
    rcases hσ j with h | h <;> simp [h]
  · intro i
    have hsum : ∑ j, (B' i j : ℝ) * v' j = ∑ j, (B i j : ℝ) * v j := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp [B', v']
      rcases hσ j with h | h <;> simp [h]
    rw [hsum, hv i]
  · intro d hd hdz
    let d₀ : Fin s → ℝ := fun j => (σ j : ℝ) * d j
    have hd₀_ker : ∀ i, ∑ j, (B i j : ℝ) * d₀ j = 0 := by
      intro i
      have : ∑ j, (B i j : ℝ) * d₀ j = ∑ j, (B' i j : ℝ) * d j := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp [B', d₀]; push_cast; ring
      rw [this, hd i]
    have hd₀_zero : ∀ j, (∃ a : ℤ, v j = a) → d₀ j = 0 := by
      intro j ⟨a, ha_eq⟩
      have hv' : ∃ a' : ℤ, v' j = a' := ⟨σ j * a, by simp [v', ha_eq]⟩
      simp [d₀, hdz j hv']
    have h0 := hi d₀ hd₀_ker hd₀_zero
    funext j
    have hj : (σ j : ℝ) * d j = 0 := congrFun h0 j
    have hne : (σ j : ℝ) ≠ 0 := by rcases hσ j with h | h <;> simp [h]
    exact (mul_eq_zero.mp hj).resolve_left hne
  · intro x hx hxb
    let x₀ : Fin s → ℤ := fun j => σ j * x j
    have hx₀_ker : ∀ i, ∑ j, B i j * x₀ j = 0 := by
      intro i
      have : ∑ j, B i j * x₀ j = ∑ j, B' i j * x j := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp [B', x₀]; ring
      rw [this, hx i]
    have hx₀_box : ∀ j, ⌊min 0 (v j)⌋ ≤ x₀ j ∧ x₀ j ≤ ⌈max 0 (v j)⌉ := by
      intro j
      obtain ⟨hlo, hhi⟩ := hxb j
      by_cases hneg : v j < 0
      · have hσj : σ j = -1 := by simp [σ, hneg]
        have hv'j : v' j = -v j := by simp [v', hσj]
        rw [min_eq_right hneg.le, max_eq_left hneg.le, Int.ceil_zero]
        rw [hv'j, Int.ceil_neg] at hhi
        simp only [x₀, hσj, neg_one_mul]
        omega
      · have hnn : 0 ≤ v j := not_lt.mp hneg
        have hσj : σ j = 1 := by simp [σ, hneg]
        have hv'j : v' j = v j := by simp [v', hσj]
        rw [min_eq_left hnn, max_eq_right hnn, Int.floor_zero]
        rw [hv'j] at hhi
        simp only [x₀, hσj, one_mul]
        exact ⟨hlo, hhi⟩
    have h0 := ha x₀ hx₀_ker hx₀_box
    funext j
    have hj : σ j * x j = 0 := congrFun h0 j
    have hne : σ j ≠ 0 := by rcases hσ j with h | h <;> simp [h]
    exact (mul_eq_zero.mp hj).resolve_left hne

/-! ### Section 2: Case 1 — Bimodular `B` (`|minor B f| ∈ {0, q, 2q}`) -/

private lemma det_one_updateCol {r : ℕ} (i : Fin r) (u : Fin r → ℝ) :
    (Matrix.of fun a b => if b = i then u a else (1 : Matrix (Fin r) (Fin r) ℝ) a b).det = u i := by
  classical
  let M : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.of fun a b => if b = i then u a else (1 : Matrix (Fin r) (Fin r) ℝ) a b
  change M.det = u i
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin r))]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id]
    rw [Finset.prod_eq_single i]
    · simp [M]
    · intro b _ hbi; simp [M, hbi, Matrix.one_apply]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · intro σ _ hσ1
    have hmove : ∃ b : Fin r, b ≠ i ∧ σ b ≠ b := by
      by_contra hall
      push Not at hall
      apply hσ1
      refine Equiv.Perm.ext fun b => ?_
      change σ b = b
      by_cases hbi : b = i
      · subst hbi
        by_contra hne
        have hfix := hall (σ b) hne
        exact hne (σ.injective hfix)
      · exact hall b hbi
    obtain ⟨b, hbi, hsb⟩ := hmove
    have hzero : M (σ b) b = 0 := by
      simp [M, hbi, Matrix.one_apply, hsb]
    have hprod0 : (∏ c : Fin r, M (σ c) c) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ b) hzero
    rw [hprod0, smul_zero]
  · intro h1; exact (h1 (Finset.mem_univ _)).elim

private lemma det_two_updateCol {r : ℕ} {i₁ i₂ : Fin r} (h12 : i₁ ≠ i₂) (u₁ u₂ : Fin r → ℝ) :
    (Matrix.of fun a b =>
      if b = i₁ then u₁ a else if b = i₂ then u₂ a else (1 : Matrix (Fin r) (Fin r) ℝ) a b).det =
    u₁ i₁ * u₂ i₂ - u₁ i₂ * u₂ i₁ := by
  classical
  let M : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun a b =>
    if b = i₁ then u₁ a else if b = i₂ then u₂ a else (1 : Matrix (Fin r) (Fin r) ℝ) a b
  change M.det = _
  rw [Matrix.det_apply]
  let sw : Equiv.Perm (Fin r) := Equiv.swap i₁ i₂
  have hsw_ne : sw ≠ 1 := by
    intro h
    have := Equiv.Perm.ext_iff.mp h i₁
    simp [sw] at this
    exact h12 this.symm
  have hsupp : ∀ σ : Equiv.Perm (Fin r), σ ≠ 1 → σ ≠ sw →
      Equiv.Perm.sign σ • ∏ b : Fin r, M (σ b) b = 0 := by
    intro σ h1 h2
    have hmove : ∃ b : Fin r, b ≠ i₁ ∧ b ≠ i₂ ∧ σ b ≠ b := by
      by_contra hall
      push Not at hall
      have hfix : ∀ b, b ≠ i₁ → b ≠ i₂ → σ b = b := hall
      by_cases hσ1 : σ i₁ = i₁
      · apply h1
        refine Equiv.Perm.ext fun b => ?_
        change σ b = b
        by_cases hb1 : b = i₁
        · simp [hb1, hσ1]
        · by_cases hb2 : b = i₂
          · subst hb2
            by_contra hne
            by_cases h1' : σ b = i₁
            · exact hb1 (σ.injective (h1'.trans hσ1.symm))
            · exact hne (σ.injective (hfix (σ b) h1' hne))
          · exact hfix b hb1 hb2
      · have hσ1_eq : σ i₁ = i₂ := by
          by_contra hne
          exact hσ1 (σ.injective (hfix (σ i₁) hσ1 hne))
        have hσ2_eq : σ i₂ = i₁ := by
          by_contra hne
          by_cases h2' : σ i₂ = i₂
          · exact h12 (σ.injective (hσ1_eq.trans h2'.symm))
          · exact h2' (σ.injective (hfix (σ i₂) hne h2'))
        apply h2
        refine Equiv.Perm.ext fun b => ?_
        by_cases hb1 : b = i₁
        · simp [hb1, hσ1_eq, sw]
        · by_cases hb2 : b = i₂
          · simp [hb2, hσ2_eq, sw]
          · rw [hfix b hb1 hb2, Equiv.swap_apply_of_ne_of_ne hb1 hb2]
    obtain ⟨b, hb1, hb2, hsb⟩ := hmove
    have hz : M (σ b) b = 0 := by simp [M, hb1, hb2, Matrix.one_apply, hsb]
    have hprod0 : (∏ c : Fin r, M (σ c) c) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ b) hz
    rw [hprod0, smul_zero]
  rw [Finset.sum_eq_add (1 : Equiv.Perm (Fin r)) sw hsw_ne.symm
    (fun σ _ hne => hsupp σ hne.1 hne.2)
    (fun h => (h (Finset.mem_univ _)).elim)
    (fun h => (h (Finset.mem_univ _)).elim)]
  have hterm1 : Equiv.Perm.sign (1 : Equiv.Perm (Fin r)) • ∏ b : Fin r, M ((1 : Equiv.Perm (Fin r)) b) b = u₁ i₁ * u₂ i₂ := by
    simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id]
    rw [Finset.prod_eq_mul i₁ i₂ h12
      (fun b _ hb => by simp [M, hb.1, hb.2, Matrix.one_apply])
      (fun h => (h (Finset.mem_univ _)).elim)
      (fun h => (h (Finset.mem_univ _)).elim)]
    simp [M, h12.symm]
  have hterm2 : Equiv.Perm.sign sw • ∏ b : Fin r, M (sw b) b = -(u₁ i₂ * u₂ i₁) := by
    rw [Equiv.Perm.sign_swap h12]
    simp only [Units.neg_smul, one_smul]
    congr 1
    rw [Finset.prod_eq_mul i₁ i₂ h12
      (fun b _ hb => by simp [M, sw, Equiv.swap_apply_of_ne_of_ne hb.1 hb.2, hb.1, hb.2, Matrix.one_apply])
      (fun h => (h (Finset.mem_univ _)).elim)
      (fun h => (h (Finset.mem_univ _)).elim)]
    simp [M, sw, h12.symm]
  rw [hterm1, hterm2]
  ring

private lemma case1_div_q_mul_v {r s : ℕ} {B : Matrix (Fin r) (Fin s) ℤ} {v : Fin s → ℝ}
    {q : ℤ} (hq : 0 < q) (hbi : ∀ f, |minor B f| = 0 ∨ |minor B f| = q ∨ |minor B f| = 2 * q)
    (hv : ∀ i, ∑ j, (B i j : ℝ) * v j = 0) {e : Fin r → Fin s}
    (hin : ∀ j ∈ (Finset.univ \ Finset.univ.image e), ∃ a : ℤ, v j = a) (k : Fin s) :
    ∃ m : ℤ, (minor B e : ℝ) * v k = ((q * m : ℤ) : ℝ) := by
  rw [coord_sum hv e k]
  have hdiv : ∀ f, q ∣ minor B f := by
    intro f
    rcases hbi f with h | h | h
    · rw [abs_eq_zero.mp h]; exact dvd_zero q
    · rcases abs_eq (by omega : 0 ≤ q) |>.mp h with h' | h'
      · rw [h']
      · rw [h']; exact dvd_neg.mpr dvd_rfl
    · rcases abs_eq (by omega : 0 ≤ 2 * q) |>.mp h with h' | h'
      · rw [h']; exact dvd_mul_left q 2
      · rw [h']; exact dvd_neg.mpr (dvd_mul_left q 2)
  choose u hu using hin
  have hterm : ∀ j, (hj : j ∈ (Finset.univ \ Finset.univ.image e)) →
      ∃ m : ℤ, ((∑ l : Fin (r + 1), if (Fin.cons j e : Fin (r + 1) → Fin s) l = k then
        (-1 : ℤ) ^ l.val * minor B ((Fin.cons j e : Fin (r + 1) → Fin s) ∘ l.succAbove) else 0 : ℤ) : ℝ) * v j =
        ((q * m : ℤ) : ℝ) := by
    intro j hj
    have hdvd : q ∣ ∑ l : Fin (r + 1), if (Fin.cons j e : Fin (r + 1) → Fin s) l = k then
        (-1 : ℤ) ^ l.val * minor B ((Fin.cons j e : Fin (r + 1) → Fin s) ∘ l.succAbove) else 0 := by
      apply Finset.dvd_sum
      intro l _
      split_ifs
      · exact dvd_mul_of_dvd_right (hdiv _) _
      · exact dvd_zero q
    obtain ⟨m, hm⟩ := hdvd
    refine ⟨m * u j hj, ?_⟩
    rw [hu j hj, hm]
    push_cast
    ring
  classical
  let mfun : Fin s → ℤ := fun j =>
    if hj : j ∈ (Finset.univ \ Finset.univ.image e) then (hterm j hj).choose else 0
  refine ⟨∑ j ∈ (Finset.univ \ Finset.univ.image e), mfun j, ?_⟩
  rw [Int.cast_mul, Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  dsimp only [mfun]
  rw [dif_pos hj, ← Int.cast_mul]
  exact (hterm j hj).choose_spec

private lemma case1_vertex_det_two_q {r s : ℕ} {B : Matrix (Fin r) (Fin s) ℤ} {v : Fin s → ℝ}
    {q : ℤ} (hq : 0 < q) (hbi : ∀ f, |minor B f| = 0 ∨ |minor B f| = q ∨ |minor B f| = 2 * q)
    (hv : ∀ i, ∑ j, (B i j : ℝ) * v j = 0)
    (hv_nn : ∀ j, 0 ≤ v j)
    (ha : ∀ x : Fin s → ℤ, (∀ i, ∑ j, B i j * x j = 0) →
      (∀ j, 0 ≤ x j ∧ x j ≤ ⌈v j⌉) → x = 0)
    (hv_nz : v ≠ 0) {e : Fin r → Fin s} (he : minor B e ≠ 0)
    (hin : ∀ j ∈ (Finset.univ \ Finset.univ.image e), ∃ a : ℤ, v j = a) :
    |minor B e| = 2 * q ∧ ∀ k, ∃ a : ℤ, 2 * v k = a := by
  have hdet : |minor B e| = 2 * q := by
    rcases hbi e with h0 | hq' | h2q
    · exact (he (abs_eq_zero.mp h0)).elim
    · exfalso
      have hall : ∀ k, ∃ a : ℤ, v k = a := by
        intro k
        obtain ⟨m, hm⟩ := case1_div_q_mul_v hq hbi hv hin k
        have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
        rcases abs_eq (by omega : 0 ≤ q) |>.mp hq' with heq | heq
        · refine ⟨m, ?_⟩
          rw [heq, Int.cast_mul] at hm
          exact mul_left_cancel₀ hq_ne hm
        · refine ⟨-m, ?_⟩
          rw [heq, Int.cast_neg, Int.cast_mul] at hm
          rw [Int.cast_neg]
          apply mul_left_cancel₀ hq_ne
          linarith
      apply hv_nz
      choose w hw using hall
      have hw_ker : ∀ i, ∑ j, B i j * w j = 0 := by
        intro i; have := hv i; simp_rw [hw] at this; exact_mod_cast this
      have hw_box : ∀ j, 0 ≤ w j ∧ w j ≤ ⌈v j⌉ := by
        intro j
        rw [hw j, Int.ceil_intCast]
        exact ⟨by exact_mod_cast (hw j ▸ hv_nn j), le_rfl⟩
      have h0 := ha w hw_ker hw_box
      funext j; simp [hw, h0]
    · exact h2q
  refine ⟨hdet, fun k => ?_⟩
  obtain ⟨m, hm⟩ := case1_div_q_mul_v hq hbi hv hin k
  have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rcases abs_eq (by omega : 0 ≤ 2 * q) |>.mp hdet with heq | heq
  · refine ⟨m, ?_⟩
    rw [heq] at hm
    push_cast at hm
    apply mul_left_cancel₀ hq_ne
    linarith
  · refine ⟨-m, ?_⟩
    rw [heq] at hm
    push_cast at hm ⊢
    apply mul_left_cancel₀ hq_ne
    linarith

/-- Key `2 × 2` parity uniqueness lemma: for any bimodular basis `e` (`|minor B e| = 2q`),
    if `w₁, w₂ ∈ ker_ℝ B` are integer outside `e` and neither is integer everywhere,
    then `w₁ + w₂` is integer everywhere. -/
private lemma case1_parity_unique {r s : ℕ} {B : Matrix (Fin r) (Fin s) ℤ}
    {q : ℤ} (hq : 0 < q) (hbi : ∀ f, |minor B f| = 0 ∨ |minor B f| = q ∨ |minor B f| = 2 * q)
    {e : Fin r → Fin s} (he : |minor B e| = 2 * q)
    {w₁ w₂ : Fin s → ℝ}
    (hw₁ : ∀ i, ∑ j, (B i j : ℝ) * w₁ j = 0)
    (hw₂ : ∀ i, ∑ j, (B i j : ℝ) * w₂ j = 0)
    (hin₁ : ∀ j ∈ (Finset.univ \ Finset.univ.image e), ∃ a : ℤ, w₁ j = a)
    (hin₂ : ∀ j ∈ (Finset.univ \ Finset.univ.image e), ∃ a : ℤ, w₂ j = a)
    (hni₁ : ¬ ∀ k, ∃ a : ℤ, w₁ k = a)
    (hni₂ : ¬ ∀ k, ∃ a : ℤ, w₂ k = a) :
    ∀ k, ∃ a : ℤ, w₁ k + w₂ k = a := by
  classical
  have hne_e : minor B e ≠ 0 := by intro h0; rw [h0, abs_zero] at he; omega
  have he_inj : Function.Injective e := minor_inj hne_e
  let Be : Matrix (Fin r) (Fin r) ℤ := B.submatrix id e
  let BeR : Matrix (Fin r) (Fin r) ℝ := Be.map (Int.castRingHom ℝ)
  have hBeR_det : BeR.det = (minor B e : ℝ) := by
    simpa [BeR, Be, minor] using (RingHom.map_det (Int.castRingHom ℝ) Be).symm
  have hBeR_ne : BeR.det ≠ 0 := by rw [hBeR_det]; exact_mod_cast hne_e
  have hBeR_inv : BeR⁻¹ * BeR = 1 := Matrix.nonsing_inv_mul BeR (isUnit_iff_ne_zero.mpr hBeR_ne)
  let BR : Matrix (Fin r) (Fin s) ℝ := B.map (Int.castRingHom ℝ)
  let U : Matrix (Fin r) (Fin s) ℝ := BeR⁻¹ * BR
  -- 1. Entry formula: `(minor B e) * U i j = minor B (update e i j)`
  have hU_entry : ∀ (i : Fin r) (j : Fin s),
      (minor B e : ℝ) * U i j = (minor B (Function.update e i j) : ℝ) := by
    intro i j
    let C : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun a b => if b = i then BR a j else BeR a b
    have hC_eq : C = (B.submatrix id (Function.update e i j)).map (Int.castRingHom ℝ) := by
      ext a b; by_cases hbi' : b = i <;> simp [C, BR, BeR, Be, hbi']
    have hmul : BeR⁻¹ * C = Matrix.of fun a b => if b = i then U a j else (1 : Matrix (Fin r) (Fin r) ℝ) a b := by
      ext a b
      by_cases hbi' : b = i
      · subst hbi'; simp [U, C, Matrix.mul_apply]
      · have h1 := congrFun (congrFun hBeR_inv a) b
        simpa [C, hbi', Matrix.mul_apply] using h1
    have hdet_mul : (BeR⁻¹ * C).det = U i j := by rw [hmul]; exact det_one_updateCol i (fun a => U a j)
    have hdet_lhs : (BeR⁻¹ * C).det = (minor B (Function.update e i j) : ℝ) / (minor B e : ℝ) := by
      have hC_det : C.det = (minor B (Function.update e i j) : ℝ) := by
        simpa [hC_eq, minor] using (RingHom.map_det (Int.castRingHom ℝ) (B.submatrix id (Function.update e i j))).symm
      rw [Matrix.det_mul, Matrix.det_nonsing_inv, hC_det, hBeR_det, Ring.inverse_eq_inv', div_eq_inv_mul]
    rw [hdet_mul] at hdet_lhs
    have hneR : (minor B e : ℝ) ≠ 0 := by exact_mod_cast hne_e
    field_simp [hneR] at hdet_lhs
    linarith
  -- 2. `2 * U i j` is an integer `Z i j`
  have h2U_int : ∀ (i : Fin r) (j : Fin s), ∃ z : ℤ, 2 * U i j = (z : ℝ) := by
    intro i j
    have h := hU_entry i j
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have hdiv : q ∣ minor B (Function.update e i j) := by
      rcases hbi (Function.update e i j) with h0 | hq' | h2q'
      · rw [abs_eq_zero.mp h0]; exact dvd_zero q
      · rcases abs_eq (by omega : 0 ≤ q) |>.mp hq' with h' | h'
        · rw [h']
        · rw [h']; exact dvd_neg.mpr dvd_rfl
      · rcases abs_eq (by omega : 0 ≤ 2 * q) |>.mp h2q' with h' | h'
        · rw [h']; exact dvd_mul_left q 2
        · rw [h']; exact dvd_neg.mpr (dvd_mul_left q 2)
    obtain ⟨m, hm⟩ := hdiv
    rcases abs_eq (by omega : 0 ≤ 2 * q) |>.mp he with heq | heq
    · refine ⟨m, ?_⟩; rw [heq, hm] at h; push_cast at h; apply mul_left_cancel₀ hq_ne; linarith
    · refine ⟨-m, ?_⟩; rw [heq, hm] at h; push_cast at h ⊢; apply mul_left_cancel₀ hq_ne; linarith
  choose Z hZ using h2U_int
  -- 3. `2 × 2` determinant parity obstruction: `2 ∣ Z i₁ j₁ * Z i₂ j₂ - Z i₁ j₂ * Z i₂ j₁`
  have hZ_even : ∀ {i₁ i₂ : Fin r} (_ : i₁ ≠ i₂) (j₁ j₂ : Fin s),
      2 ∣ (Z i₁ j₁ * Z i₂ j₂ - Z i₁ j₂ * Z i₂ j₁) := by
    intro i₁ i₂ h12 j₁ j₂
    let e' : Fin r → Fin s := Function.update (Function.update e i₁ j₁) i₂ j₂
    let C : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.of fun a b => if b = i₁ then BR a j₁ else if b = i₂ then BR a j₂ else BeR a b
    have hC_eq : C = (B.submatrix id e').map (Int.castRingHom ℝ) := by
      ext a b
      by_cases hb2 : b = i₂
      · subst hb2; simp [C, e', h12.symm, BR]
      · by_cases hb1 : b = i₁
        · subst hb1; simp [C, e', hb2, BR]
        · simp [C, e', hb1, hb2, BeR, Be]
    have hmul : BeR⁻¹ * C = Matrix.of fun a b =>
        if b = i₁ then U a j₁ else if b = i₂ then U a j₂ else (1 : Matrix (Fin r) (Fin r) ℝ) a b := by
      ext a b
      by_cases hb1 : b = i₁
      · subst hb1; simp [U, C, Matrix.mul_apply]
      · by_cases hb2 : b = i₂
        · subst hb2; simp [U, C, hb1, Matrix.mul_apply]
        · have h1 := congrFun (congrFun hBeR_inv a) b
          simpa [C, hb1, hb2, Matrix.mul_apply] using h1
    have hdet_mul : (BeR⁻¹ * C).det = U i₁ j₁ * U i₂ j₂ - U i₁ j₂ * U i₂ j₁ := by
      rw [hmul, det_two_updateCol h12 (fun a => U a j₁) (fun a => U a j₂), mul_comm (U i₂ j₁)]
    have hdet_lhs : (BeR⁻¹ * C).det = (minor B e' : ℝ) / (minor B e : ℝ) := by
      have hC_det : C.det = (minor B e' : ℝ) := by
        simpa [hC_eq, minor] using (RingHom.map_det (Int.castRingHom ℝ) (B.submatrix id e')).symm
      rw [Matrix.det_mul, Matrix.det_nonsing_inv, hC_det, hBeR_det, Ring.inverse_eq_inv', div_eq_inv_mul]
    have heqR : (minor B e : ℝ) * ((Z i₁ j₁ * Z i₂ j₂ - Z i₁ j₂ * Z i₂ j₁ : ℤ) : ℝ) =
        4 * (minor B e' : ℝ) := by
      have hneR : (minor B e : ℝ) ≠ 0 := by exact_mod_cast hne_e
      rw [hdet_mul] at hdet_lhs
      have h1 : (minor B e : ℝ) * (U i₁ j₁ * U i₂ j₂ - U i₁ j₂ * U i₂ j₁) = (minor B e' : ℝ) := by
        field_simp [hneR] at hdet_lhs; linarith
      have hz11 := hZ i₁ j₁; have hz22 := hZ i₂ j₂
      have hz12 := hZ i₁ j₂; have hz21 := hZ i₂ j₁
      have h4 : ((Z i₁ j₁ * Z i₂ j₂ - Z i₁ j₂ * Z i₂ j₁ : ℤ) : ℝ) =
          4 * (U i₁ j₁ * U i₂ j₂ - U i₁ j₂ * U i₂ j₁) := by
        push_cast; rw [← hz11, ← hz22, ← hz12, ← hz21]; ring
      rw [h4]; linarith
    have heqZ : minor B e * (Z i₁ j₁ * Z i₂ j₂ - Z i₁ j₂ * Z i₂ j₁) = 4 * minor B e' := by
      exact_mod_cast heqR
    have hdiv_e' : q ∣ minor B e' := by
      rcases hbi e' with h0 | hq' | h2q'
      · rw [abs_eq_zero.mp h0]; exact dvd_zero q
      · rcases abs_eq (by omega : 0 ≤ q) |>.mp hq' with h' | h'
        · rw [h']
        · rw [h']; exact dvd_neg.mpr dvd_rfl
      · rcases abs_eq (by omega : 0 ≤ 2 * q) |>.mp h2q' with h' | h'
        · rw [h']; exact dvd_mul_left q 2
        · rw [h']; exact dvd_neg.mpr (dvd_mul_left q 2)
    obtain ⟨m, hm⟩ := hdiv_e'
    rcases abs_eq (by omega : 0 ≤ 2 * q) |>.mp he with h2q | h2q
    · rw [h2q, hm] at heqZ
      refine ⟨m, ?_⟩; nlinarith
    · rw [h2q, hm] at heqZ
      refine ⟨-m, ?_⟩; nlinarith
  -- 4. All odd columns of `Z` have the exact same parity pattern `(Z i j) % 2`
  have hcol_par : ∀ (j₁ j₂ : Fin s),
      (∃ i, ¬ 2 ∣ Z i j₁) → (∃ i, ¬ 2 ∣ Z i j₂) → ∀ i, 2 ∣ (Z i j₁ + Z i j₂) := by
    intro j₁ j₂ ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ i
    by_contra hnot
    by_cases h1 : 2 ∣ Z i j₁
    · have h2 : ¬ 2 ∣ Z i j₂ := fun h2 => hnot (dvd_add h1 h2)
      have hi_ne : i ≠ i₁ := fun heq => hi₁ (heq ▸ h1)
      have hev := hZ_even hi_ne j₁ j₂
      obtain ⟨k1, hk1⟩ := h1
      have hprod_ev : 2 ∣ Z i j₁ * Z i₁ j₂ := ⟨k1 * Z i₁ j₂, by rw [hk1]; ring⟩
      have hprod2_ev : 2 ∣ Z i j₂ * Z i₁ j₁ := by
        have := dvd_sub hprod_ev hev
        rwa [sub_sub_cancel] at this
      have ha1 : Z i j₂ % 2 = 1 := by omega
      have ha2 : Z i₁ j₁ % 2 = 1 := by omega
      obtain ⟨m, hm⟩ := hprod2_ev
      have hmod : (Z i j₂ * Z i₁ j₁) % 2 = 0 := by omega
      rw [Int.mul_emod, ha1, ha2] at hmod
      norm_num at hmod
    · have h2 : 2 ∣ Z i j₂ := by omega
      have hi_ne : i ≠ i₂ := fun heq => hi₂ (heq ▸ h2)
      have hev := hZ_even hi_ne j₁ j₂
      obtain ⟨k2, hk2⟩ := h2
      have hprod_ev : 2 ∣ Z i j₂ * Z i₂ j₁ := ⟨k2 * Z i₂ j₁, by rw [hk2]; ring⟩
      have hprod1_ev : 2 ∣ Z i j₁ * Z i₂ j₂ := by
        have := dvd_add hev hprod_ev
        rwa [sub_add_cancel] at this
      have ha1 : Z i j₁ % 2 = 1 := by omega
      have ha2 : Z i₂ j₂ % 2 = 1 := by omega
      obtain ⟨m, hm⟩ := hprod1_ev
      have hmod : (Z i j₁ * Z i₂ j₂) % 2 = 0 := by omega
      rw [Int.mul_emod, ha1, ha2] at hmod
      norm_num at hmod
  -- 5. Express `2 * w (e i) = - ∑_{j ∉ e} Z i j * w_int j` for any `w ∈ ker B` integral outside `e`
  have hexpr : ∀ (w : Fin s → ℝ), (∀ i, ∑ j, (B i j : ℝ) * w j = 0) →
      (∀ j ∈ (Finset.univ \ Finset.univ.image e), ∃ a : ℤ, w j = a) →
      ∃ u : Fin s → ℤ, (∀ j ∈ (Finset.univ \ Finset.univ.image e), w j = u j) ∧
        ∀ i : Fin r, 2 * w (e i) = ((-(∑ j ∈ (Finset.univ \ Finset.univ.image e), Z i j * u j) : ℤ) : ℝ) := by
    intro w hw hwin
    let u : Fin s → ℤ := fun j => ⌊w j⌋
    have hu : ∀ j ∈ (Finset.univ \ Finset.univ.image e), w j = (u j : ℝ) := by
      intro j hj; obtain ⟨a, ha⟩ := hwin j hj; simp [u, ha]
    refine ⟨u, hu, fun i => ?_⟩
    -- Multiply `B w = 0` on the left by `BeR⁻¹`: `∑ j, U i j * w j = 0`
    have hUw : ∑ j : Fin s, U i j * w j = 0 := by
      calc ∑ j : Fin s, U i j * w j
          = ∑ j : Fin s, (∑ k : Fin r, BeR⁻¹ i k * (B k j : ℝ)) * w j := by
            apply Finset.sum_congr rfl; intro j _; simp [U, BR, Matrix.mul_apply]
        _ = ∑ k : Fin r, BeR⁻¹ i k * (∑ j : Fin s, (B k j : ℝ) * w j) := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro k _; rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _; ring
        _ = 0 := by simp [hw]
    -- Split `∑ j` into `image e` and `univ \ image e`
    have hsplit := Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image e)) (f := fun j => U i j * w j)
    rw [hUw] at hsplit
    have himg : ∑ j ∈ Finset.univ.image e, U i j * w j = w (e i) := by
      rw [Finset.sum_image (fun a _ b _ hab => he_inj hab)]
      rw [Finset.sum_eq_single i]
      · have hUi : U i (e i) = 1 := by
          have := congrFun (congrFun hBeR_inv i) i
          simpa [U, BeR, Be, BR, Matrix.mul_apply, Matrix.one_apply] using this
        rw [hUi, one_mul]
      · intro k _ hki
        have hUk : U i (e k) = 0 := by
          have := congrFun (congrFun hBeR_inv i) k
          simpa [U, BeR, Be, BR, Matrix.mul_apply, Matrix.one_apply, hki.symm] using this
        rw [hUk, zero_mul]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [himg] at hsplit
    have h2eq : 2 * w (e i) = -(∑ j ∈ (Finset.univ \ Finset.univ.image e), (2 * U i j) * w j) := by
      have hsum_eq : ∑ j ∈ (Finset.univ \ Finset.univ.image e), (2 * U i j) * w j =
          2 * ∑ j ∈ (Finset.univ \ Finset.univ.image e), U i j * w j := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      linarith
    rw [h2eq]
    push_cast
    rw [neg_inj]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hZ i j, hu j hj]
  obtain ⟨u₁, hu₁, he₁⟩ := hexpr w₁ hw₁ hin₁
  obtain ⟨u₂, hu₂, he₂⟩ := hexpr w₂ hw₂ hin₂
  -- Since `w₁` is not integral everywhere, there is some `j₁ ∉ e` with `u₁ j₁` odd and column `j₁` odd
  have hodd_exist : ∀ (w : Fin s → ℝ) (u : Fin s → ℤ),
      (∀ j ∈ (Finset.univ \ Finset.univ.image e), w j = u j) →
      (∀ i : Fin r, 2 * w (e i) = ((-(∑ j ∈ (Finset.univ \ Finset.univ.image e), Z i j * u j) : ℤ) : ℝ)) →
      (¬ ∀ k, ∃ a : ℤ, w k = a) →
      (∃ j₀ ∈ (Finset.univ \ Finset.univ.image e), ∃ i₀, ¬ 2 ∣ Z i₀ j₀) ∧
      ∀ (j₀ : Fin s), (∃ i₀, ¬ 2 ∣ Z i₀ j₀) →
        ∀ i : Fin r, 2 ∣ ((∑ j ∈ (Finset.univ \ Finset.univ.image e), Z i j * u j) + Z i j₀) := by
    intro w u hu hew hni
    -- There exists some `i*` where `∑ j ∉ e, Z i* j * u j` is odd
    have hex_i : ∃ i : Fin r, ¬ 2 ∣ ∑ j ∈ (Finset.univ \ Finset.univ.image e), Z i j * u j := by
      by_contra hall; push Not at hall
      apply hni
      intro k
      by_cases hk : k ∈ (Finset.univ \ Finset.univ.image e)
      · exact ⟨u k, hu k hk⟩
      · have hmem : k ∈ Set.range e := by simpa [mem_out] using hk
        obtain ⟨i, rfl⟩ := hmem
        obtain ⟨m, hm⟩ := hall i
        refine ⟨-m, ?_⟩
        have := hew i
        rw [hm] at this; push_cast at this ⊢; linarith
    obtain ⟨i_star, hi_star⟩ := hex_i
    -- Therefore some `j* ∉ e` has `¬ 2 ∣ Z i_star j* * u j*`, hence `¬ 2 ∣ Z i_star j*`
    have hex_j : ∃ j₀ ∈ (Finset.univ \ Finset.univ.image e), ¬ 2 ∣ Z i_star j₀ := by
      by_contra hall; push Not at hall
      apply hi_star
      apply Finset.dvd_sum
      intro j hj
      exact dvd_mul_of_dvd_left (hall j hj) _
    obtain ⟨j_star, hj_star, hZ_star⟩ := hex_j
    refine ⟨⟨j_star, hj_star, i_star, hZ_star⟩, fun j₀ hj₀ i => ?_⟩
    let O := (Finset.univ \ Finset.univ.image e).filter (fun j => ∃ i', ¬ 2 ∣ Z i' j)
    have hmod : ∀ i' : Fin r,
        2 ∣ (∑ j ∈ (Finset.univ \ Finset.univ.image e), Z i' j * u j) -
            Z i' j₀ * (∑ j ∈ O, u j) := by
      intro i'
      rw [Finset.mul_sum]
      have hsplitO : ∑ j ∈ (Finset.univ \ Finset.univ.image e), Z i' j * u j =
          (∑ j ∈ O, Z i' j * u j) +
          (∑ j ∈ (Finset.univ \ Finset.univ.image e) \ O, Z i' j * u j) := by
        rw [add_comm, Finset.sum_sdiff (Finset.filter_subset _ _)]
      rw [hsplitO, add_sub_right_comm]
      apply dvd_add
      · rw [← Finset.sum_sub_distrib]
        apply Finset.dvd_sum
        intro j hj
        have hj_odd : ∃ i'', ¬ 2 ∣ Z i'' j := (Finset.mem_filter.mp hj).2
        have hpar := hcol_par j j₀ hj_odd hj₀ i'
        have hdiff : 2 ∣ (Z i' j - Z i' j₀) := by omega
        have heq : Z i' j * u j - Z i' j₀ * u j = (Z i' j - Z i' j₀) * u j := by ring
        rw [heq]
        exact dvd_mul_of_dvd_left hdiff _
      · apply Finset.dvd_sum
        intro j hj
        have hnot_odd : ¬ ∃ i'', ¬ 2 ∣ Z i'' j := by
          intro h; exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1, h⟩)
        push Not at hnot_odd
        exact dvd_mul_of_dvd_left (hnot_odd i') _
    have hsum_u_odd : ¬ 2 ∣ ∑ j ∈ O, u j := by
      intro hev
      have h1 := hmod i_star
      have h2 : 2 ∣ Z i_star j₀ * ∑ j ∈ O, u j := dvd_mul_of_dvd_right hev _
      exact hi_star (by omega)
    have hmod_i := hmod i
    have hodd_mul : 2 ∣ (Z i j₀ * (∑ j ∈ O, u j) + Z i j₀) := by
      have : Z i j₀ * (∑ j ∈ O, u j) + Z i j₀ = Z i j₀ * ((∑ j ∈ O, u j) + 1) := by ring
      rw [this]
      exact dvd_mul_of_dvd_right (by omega) _
    omega
  obtain ⟨⟨j₀, _, hj₀⟩, hpar₁⟩ := hodd_exist w₁ u₁ hu₁ he₁ hni₁
  obtain ⟨_, hpar₂⟩ := hodd_exist w₂ u₂ hu₂ he₂ hni₂
  intro k
  by_cases hk : k ∈ (Finset.univ \ Finset.univ.image e)
  · exact ⟨u₁ k + u₂ k, by rw [hu₁ k hk, hu₂ k hk]; push_cast; ring⟩
  · have hmem : k ∈ Set.range e := by simpa [mem_out] using hk
    obtain ⟨i, rfl⟩ := hmem
    have h1 := hpar₁ j₀ hj₀ i
    have h2 := hpar₂ j₀ hj₀ i
    have hsum_even : 2 ∣ ((∑ j ∈ (Finset.univ \ Finset.univ.image e), Z i j * u₁ j) +
        (∑ j ∈ (Finset.univ \ Finset.univ.image e), Z i j * u₂ j)) := by omega
    obtain ⟨m, hm⟩ := hsum_even
    refine ⟨-m, ?_⟩
    have hw1 := he₁ i
    have hw2 := he₂ i
    have hcomb : 2 * (w₁ (e i) + w₂ (e i)) =
        ((-( (∑ j ∈ (Finset.univ \ Finset.univ.image e), Z i j * u₁ j) +
             (∑ j ∈ (Finset.univ \ Finset.univ.image e), Z i j * u₂ j) ) : ℤ) : ℝ) := by
      push_cast at hw1 hw2 ⊢; linarith
    rw [hm] at hcomb
    push_cast at hcomb ⊢
    linarith

/-- Helper: given a set `T ⊆ Fin s` such that `∀ d ∈ ker_ℝ B, (∀ j ∈ T, d j = 0) → d = 0`,
    there exists a basis `e` of `B` with `minor B e ≠ 0` and `(Finset.univ \ image e) ⊆ T`. -/
private lemma complete_basis_in {r s : ℕ} {B : Matrix (Fin r) (Fin s) ℤ} {T : Finset (Fin s)}
    (hr : ∃ e, minor B e ≠ 0)
    (hT : ∀ d : Fin s → ℝ, (∀ i, ∑ j, (B i j : ℝ) * d j = 0) →
      (∀ j ∈ T, d j = 0) → d = 0) :
    ∃ e : Fin r → Fin s, minor B e ≠ 0 ∧ (Finset.univ \ Finset.univ.image e) ⊆ T := by
  classical
  let bad := fun e : Fin r → Fin s => (Finset.univ \ Finset.univ.image e).filter fun j => j ∉ T
  obtain ⟨e, he, hm⟩ := OMA.R_g_ip_proximity_delta_minus_1_R2.least_weight (fun e => minor B e ≠ 0)
    (fun e => (bad e).card) hr
  refine ⟨e, he, fun j hj => ?_⟩
  by_contra hjT
  let t : Fin (r + 1) → Fin s := Fin.cons j e
  have ht : Function.Injective t :=
    Fin.cons_injective_of_injective (mem_out.mp hj) (minor_inj he)
  have hn : (fun k => ((∑ l : Fin (r + 1), if t l = k then (-1 : ℤ) ^ l.val * minor B (t ∘ l.succAbove) else 0 : ℤ) : ℝ)) ≠ 0 := by
    intro h
    have hh : ((∑ l : Fin (r + 1), if t l = (t 0) then (-1 : ℤ) ^ l.val * minor B (t ∘ l.succAbove) else 0 : ℤ) : ℝ) = 0 := congrFun h (t 0)
    rw [step_at ht, show ((-1 : ℤ) ^ (0 : Fin (r + 1)).val * minor B (t ∘ (0 : Fin (r + 1)).succAbove)) = minor B e from cof0 B e j] at hh
    exact he (by exact_mod_cast hh)
  have witness : ∃ k ∈ T, (∑ l : Fin (r + 1), if t l = k then (-1 : ℤ) ^ l.val * minor B (t ∘ l.succAbove) else 0) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hn
    apply hT _ (step_ker_real B t)
    intro k hk
    rw [hnone k hk, Int.cast_zero]
  obtain ⟨k, hkT, hk'⟩ := witness
  have hmem : k ∈ Set.range t := by
    by_contra hn'
    exact hk' (step_zero hn' B)
  obtain ⟨i, rfl⟩ := hmem
  rw [step_at ht] at hk'
  have he' : minor B (t ∘ i.succAbove) ≠ 0 := fun h => hk' (by simp [h])
  have sub : bad (t ∘ i.succAbove) ⊆ bad e := by
    intro a ha
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
    have hne : a ≠ t i := fun eq => ha2 (eq.symm ▸ hkT)
    exact Finset.mem_filter.mpr ⟨(out_exchange (e := e) (j := j) (i := i) ha1 hne).1, ha2⟩
  apply (not_lt_of_ge (hm _ he'))
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset sub).mpr
  refine ⟨j, Finset.mem_filter.mpr ⟨hj, hjT⟩, ?_⟩
  intro hbad
  have hne : j ≠ t i := fun eq => hjT (eq.symm ▸ hkT)
  exact (out_exchange (e := e) (j := j) (i := i) (Finset.mem_filter.mp hbad).1 hne).2 rfl

/-- Complete proof of Case 1 (`B` bimodular `{0, ±q, ±2q}`). -/
private theorem case1_bimodular_B {r s g D : ℕ}
    (B : Matrix (Fin r) (Fin s) ℤ) (c : Fin s → ℤ) (v : Fin s → ℝ)
    (hle : g ≤ D) (hr : ∃ e, minor B e ≠ 0)
    (hb : ∀ e, (g : ℤ) * |minor B e| ≤ D)
    (hc : ∀ f, |minor (augment c B) f| ≤ (D : ℤ))
    (hv_nn : ∀ j, 0 ≤ v j)
    (hv : ∀ i, ∑ j, (B i j : ℝ) * v j = 0)
    (hi : ∀ d : Fin s → ℝ, (∀ i, ∑ j, (B i j : ℝ) * d j = 0) →
      (∀ j, (∃ a : ℤ, v j = a) → d j = 0) → d = 0)
    (ha : ∀ x : Fin s → ℤ, (∀ i, ∑ j, B i j * x j = 0) →
      (∀ j, 0 ≤ x j ∧ x j ≤ ⌈v j⌉) → x = 0)
    {q : ℤ} (hq : 0 < q) (hbi : ∀ f, |minor B f| = 0 ∨ |minor B f| = q ∨ |minor B f| = 2 * q) :
    (∑ j, (c j : ℝ) * v j) ≤ (D : ℝ) - g := by
  classical
  by_cases hv0 : v = 0
  · have hgd : (g : ℝ) ≤ D := by exact_mod_cast hle
    simpa [hv0] using sub_nonneg.mpr hgd
  -- Every vertex basis has `|minor B e| = 2q` and `2 v ∈ ℤ^s`
  obtain ⟨e₀, he₀, hin₀⟩ := complete_basis hr hi
  obtain ⟨hdet₀, hv_half⟩ := case1_vertex_det_two_q hq hbi hv hv_nn ha hv0 he₀ hin₀
  have hv_not_int : ¬ ∀ k, ∃ a : ℤ, v k = a := by
    intro hall
    apply hv0
    choose w hw using hall
    have hw_ker : ∀ i, ∑ j, B i j * w j = 0 := by
      intro i; have := hv i; simp_rw [hw] at this; exact_mod_cast this
    have hw_box : ∀ j, 0 ≤ w j ∧ w j ≤ ⌈v j⌉ := by
      intro j; rw [hw j, Int.ceil_intCast]
      exact ⟨by exact_mod_cast (hw j ▸ hv_nn j), le_rfl⟩
    have h0 := ha w hw_ker hw_box
    funext j; simp [hw, h0]
  -- Define `I₀ = {j | v j = 0}`, `I = {j | v j ∈ ℤ}`
  let I : Finset (Fin s) := Finset.univ.filter fun j => ∃ a : ℤ, v j = a
  let I₀ : Finset (Fin s) := Finset.univ.filter fun j => v j = 0
  let vInt : Fin s → ℤ := fun j => ⌊v j⌋
  have hvInt_eq : ∀ j ∈ I, v j = (vInt j : ℝ) := by
    intro j hj; obtain ⟨a, ha'⟩ := (Finset.mem_filter.mp hj).2; simp [vInt, ha']
  -- Define `N₀ = {w : Fin s → ℤ | B w = 0 ∧ (∀ j ∈ I₀, w j = 0) ∧ (∀ j ∈ I, w j ≤ vInt j)}`
  let inN₀ (w : Fin s → ℤ) : Prop :=
    (∀ i, ∑ j, B i j * w j = 0) ∧ (∀ j ∈ I₀, w j = 0) ∧ (∀ j ∈ I, w j ≤ vInt j)
  have h0_inN₀ : inN₀ 0 := by
    refine ⟨fun i => by simp, fun j _ => rfl, fun j hj => ?_⟩
    have hnn := hv_nn j
    rw [hvInt_eq j hj] at hnn
    exact_mod_cast hnn
  -- Maximize `Φ(w) = ∑ j ∈ I, w j` over `w ∈ N₀` (bounded above by `∑ j ∈ I, vInt j`)
  let Φ (w : Fin s → ℤ) : ℤ := ∑ j ∈ I, w j
  have hΦ_le : ∀ w, inN₀ w → Φ w ≤ ∑ j ∈ I, vInt j :=
    fun w hw => Finset.sum_le_sum fun j hj => hw.2.2 j hj
  -- Since `Φ 0 = 0`, `M = max {Φ w | inN₀ w}` exists via Nat well-ordering on `∑ vInt - Φ w`
  have hex_maxΦ : ∃ w₀, inN₀ w₀ ∧ ∀ w, inN₀ w → Φ w ≤ Φ w₀ := by
    let gap (w : Fin s → ℤ) : ℕ := ((∑ j ∈ I, vInt j) - Φ w).toNat
    have hex_n : ∃ n : ℕ, ∃ w, inN₀ w ∧ gap w = n := ⟨gap 0, 0, h0_inN₀, rfl⟩
    let n₀ := Nat.find hex_n
    obtain ⟨w₀, hw₀, hgap₀⟩ := Nat.find_spec hex_n
    refine ⟨w₀, hw₀, fun w hw => ?_⟩
    have hle_n : n₀ ≤ gap w := Nat.find_min' hex_n ⟨w, hw, rfl⟩
    have h1 := hΦ_le w hw
    have h2 := hΦ_le w₀ hw₀
    dsimp [gap] at hgap₀ hle_n
    omega
  obtain ⟨w_max, hw_max, hmaxΦ⟩ := hex_maxΦ
  let M : ℤ := Φ w_max
  -- The set of maximizers `Y = {w | inN₀ w ∧ Φ w = M}` is finite!
  have hY_fin : Set.Finite {w : Fin s → ℤ | inN₀ w ∧ Φ w = M} := by
    -- Each `w ∈ Y` is determined by `w|_I`, and each `w j` for `j ∈ I` lies in `[M - ∑_{k ≠ j} vInt k, vInt j]`
    let L : ℤ := M - ∑ k ∈ I, vInt k
    let U : ℤ := ∑ k ∈ I, vInt k
    have hvInt_nn : ∀ k ∈ I, 0 ≤ vInt k := by
      intro k hk; have hnn := hv_nn k; rw [hvInt_eq k hk] at hnn; exact_mod_cast hnn
    let box : Set (I → ℤ) := Set.pi Set.univ fun _ => Set.Icc L U
    have hbox_fin : box.Finite := Set.Finite.pi fun _ => Set.finite_Icc L U
    have hinj : Set.InjOn (fun (w : Fin s → ℤ) (j : I) => w j.1) {w | inN₀ w ∧ Φ w = M} := by
      intro w₁ hw₁ w₂ hw₂ heq
      have hdiff_ker : ∀ i, ∑ j, (B i j : ℝ) * ((w₁ j : ℝ) - (w₂ j : ℝ)) = 0 := by
        intro i
        have h1 : ∑ j, (B i j : ℝ) * (w₁ j : ℝ) = 0 := by exact_mod_cast hw₁.1.1 i
        have h2 : ∑ j, (B i j : ℝ) * (w₂ j : ℝ) = 0 := by exact_mod_cast hw₂.1.1 i
        calc ∑ j, (B i j : ℝ) * ((w₁ j : ℝ) - (w₂ j : ℝ))
            = (∑ j, (B i j : ℝ) * (w₁ j : ℝ)) - (∑ j, (B i j : ℝ) * (w₂ j : ℝ)) := by
              rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _; ring
          _ = 0 := by rw [h1, h2, sub_self]
      have hdiff_zero : ∀ j, (∃ a : ℤ, v j = a) → (w₁ j : ℝ) - (w₂ j : ℝ) = 0 := by
        intro j hj
        have hjI : j ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
        have hjeq := congrFun heq ⟨j, hjI⟩
        simp [hjeq]
      have h0 := hi _ hdiff_ker hdiff_zero
      funext j
      have hj : (w₁ j : ℝ) - (w₂ j : ℝ) = 0 := congrFun h0 j
      exact_mod_cast sub_eq_zero.mp hj
    have hmaps : Set.MapsTo (fun (w : Fin s → ℤ) (j : I) => w j.1) {w | inN₀ w ∧ Φ w = M} box := by
      intro w ⟨hw, hΦw⟩ ⟨j, hj⟩ _
      refine ⟨?_, ?_⟩
      · -- `w j = M - ∑_{k ∈ I \ {j}} w k ≥ M - ∑_{k ∈ I} vInt k = L`
        have hsum_other : ∑ k ∈ I.erase j, w k ≤ ∑ k ∈ I, vInt k := by
          calc ∑ k ∈ I.erase j, w k
              ≤ ∑ k ∈ I.erase j, vInt k := Finset.sum_le_sum fun k hk => hw.2.2 k (Finset.mem_of_mem_erase hk)
            _ ≤ ∑ k ∈ I, vInt k := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j I)
                fun k hk _ => hvInt_nn k hk
        have hadd := Finset.add_sum_erase I w hj
        dsimp [Φ] at hΦw
        dsimp [L]; linarith
      · have hle1 := hw.2.2 j hj
        have hle2 : vInt j ≤ ∑ k ∈ I, vInt k :=
          Finset.single_le_sum (fun k hk => hvInt_nn k hk) hj
        dsimp [U]; linarith
    exact Set.Finite.of_finite_image (hbox_fin.subset (Set.image_subset_iff.mpr hmaps)) hinj
  -- Pick `y ∈ Y` maximizing `∑ j, (y j)^2` (hence extreme in `N₀`!)
  let Yfin : Finset (Fin s → ℤ) := hY_fin.toFinset
  have hY_ne : Yfin.Nonempty := ⟨w_max, hY_fin.mem_toFinset.mpr ⟨hw_max, rfl⟩⟩
  obtain ⟨y, hy_mem, hy_max⟩ := Finset.exists_max_image Yfin (fun w => ∑ j : Fin s, w j * w j) hY_ne
  obtain ⟨hy_inN₀, hy_Φ⟩ := hY_fin.mem_toFinset.mp hy_mem
  have hy_extreme : ∀ p q' : Fin s → ℤ, inN₀ p → inN₀ q' → (∀ j, 2 * y j = p j + q' j) →
      p = y ∧ q' = y := by
    intro p q' hp hq' hmid
    have hΦ_mid : 2 * Φ y = Φ p + Φ q' := by
      dsimp [Φ]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => hmid j
    have hp_le := hmaxΦ p hp
    have hq'_le := hmaxΦ q' hq'
    have hp_Φ : Φ p = M := by linarith
    have hq'_Φ : Φ q' = M := by linarith
    have hp_sq : ∑ j : Fin s, p j * p j ≤ ∑ j : Fin s, y j * y j :=
      hy_max p (hY_fin.mem_toFinset.mpr ⟨hp, hp_Φ⟩)
    have hq'_sq : ∑ j : Fin s, q' j * q' j ≤ ∑ j : Fin s, y j * y j :=
      hy_max q' (hY_fin.mem_toFinset.mpr ⟨hq', hq'_Φ⟩)
    have hsq_id : ∑ j : Fin s, (p j - q' j) * (p j - q' j) =
        2 * (∑ j : Fin s, p j * p j) + 2 * (∑ j : Fin s, q' j * q' j) -
        4 * (∑ j : Fin s, y j * y j) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have hm := hmid j
      have : 4 * (y j * y j) = (p j + q' j) * (p j + q' j) := by
        calc 4 * (y j * y j) = (2 * y j) * (2 * y j) := by ring
          _ = (p j + q' j) * (p j + q' j) := by rw [hm]
      linarith [show (p j - q' j) * (p j - q' j) = 2 * (p j * p j) + 2 * (q' j * q' j) - (p j + q' j) * (p j + q' j) by ring]
    have hsq_le : ∑ j : Fin s, (p j - q' j) * (p j - q' j) ≤ 0 := by linarith
    have hsq_eq : ∀ j : Fin s, (p j - q' j) * (p j - q' j) = 0 := by
      have hge := Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
        (f := fun j : Fin s => (p j - q' j) * (p j - q' j)) (fun j _ => mul_self_nonneg _)
      have h0 : ∑ j : Fin s, (p j - q' j) * (p j - q' j) = 0 :=
        le_antisymm hsq_le (Finset.sum_nonneg fun j _ => mul_self_nonneg _)
      intro j; exact hge.mp h0 j (Finset.mem_univ j)
    have hpq : ∀ j, p j = q' j := fun j => by
      have := hsq_eq j; nlinarith
    constructor <;> (funext j; have := hmid j; have := hpq j; omega)
  -- Now construct the extreme ray `r` of `C_y`:
  let Iy : Finset (Fin s) := I.filter fun j => y j = vInt j
  let inCy (r' : Fin s → ℝ) : Prop :=
    (∀ i, ∑ j, (B i j : ℝ) * r' j = 0) ∧
    (∀ j ∈ I₀ ∪ Iy, r' j = 0) ∧
    (∀ j ∈ I, r' j ≤ 0)
  have hyv_inCy : inCy (fun j => (y j : ℝ) - v j) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      have h1 : ∑ j, (B i j : ℝ) * (y j : ℝ) = 0 := by exact_mod_cast hy_inN₀.1 i
      calc ∑ j, (B i j : ℝ) * ((y j : ℝ) - v j)
          = (∑ j, (B i j : ℝ) * (y j : ℝ)) - (∑ j, (B i j : ℝ) * v j) := by
            rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _; ring
        _ = 0 := by rw [h1, hv i, sub_self]
    · intro j hj
      rcases Finset.mem_union.mp hj with hj0 | hjy
      · have hv0j : v j = 0 := (Finset.mem_filter.mp hj0).2
        have hy0j : y j = 0 := hy_inN₀.2.1 j hj0
        simp [hv0j, hy0j]
      · obtain ⟨hjI, hyvj⟩ := Finset.mem_filter.mp hjy
        dsimp only
        rw [hvInt_eq j hjI, hyvj, sub_self]
    · intro j hj
      dsimp only
      rw [hvInt_eq j hj]
      have hle' : (y j : ℝ) ≤ (vInt j : ℝ) := by exact_mod_cast hy_inN₀.2.2 j hj
      linarith
  have hyv_nz : (fun j => (y j : ℝ) - v j) ≠ 0 := by
    intro h
    apply hv_not_int
    intro k
    have hk : (y k : ℝ) - v k = 0 := congrFun h k
    exact ⟨y k, by linarith⟩
  -- Pick nonzero `r_raw ∈ C_y` maximizing `|{j ∈ I | r_raw j = 0}|`
  have hex_ray : ∃ r_raw : Fin s → ℝ, inCy r_raw ∧ r_raw ≠ 0 ∧
      ∀ r' : Fin s → ℝ, inCy r' → r' ≠ 0 →
        (I.filter fun j => r' j = 0).card ≤ (I.filter fun j => r_raw j = 0).card := by
    let score (r' : Fin s → ℝ) : ℕ := I.card - (I.filter fun j => r' j = 0).card
    have hex_n : ∃ n : ℕ, ∃ r' : Fin s → ℝ, inCy r' ∧ r' ≠ 0 ∧ score r' = n :=
      ⟨score _, _, hyv_inCy, hyv_nz, rfl⟩
    obtain ⟨r_raw, hr_in, hr_nz, hr_sc⟩ := Nat.find_spec hex_n
    refine ⟨r_raw, hr_in, hr_nz, fun r' hr' hr'_nz => ?_⟩
    have hmin := Nat.find_min' hex_n ⟨r', hr', hr'_nz, rfl⟩
    have hle1 : (I.filter fun j => r' j = 0).card ≤ I.card := Finset.card_filter_le _ _
    have hle2 : (I.filter fun j => r_raw j = 0).card ≤ I.card := Finset.card_filter_le _ _
    dsimp [score] at hr_sc hmin
    omega
  obtain ⟨r_raw, hr_inCy, hr_nz, hr_maxZ⟩ := hex_ray
  let Zr : Finset (Fin s) := I.filter fun j => r_raw j = 0
  -- There exists `j₀ ∈ I \ Zr` (since `r_raw ≠ 0` and `hi`), and `r_raw j₀ < 0`
  have hex_j0 : ∃ j₀ ∈ I, r_raw j₀ < 0 := by
    by_contra hall; push Not at hall
    apply hr_nz
    apply hi r_raw hr_inCy.1
    intro j hj
    have hjI : j ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    exact le_antisymm (hr_inCy.2.2 j hjI) (hall j hjI)
  obtain ⟨j₀, hj₀_I, hr_j0_neg⟩ := hex_j0
  -- Show `ker B ∩ {w | ∀ j ∈ Zr ∪ {j₀}, w j = 0} = {0}` (1-dimensional ray!)
  have h1D : ∀ w : Fin s → ℝ, (∀ i, ∑ j, (B i j : ℝ) * w j = 0) →
      (∀ j ∈ insert j₀ Zr, w j = 0) → w = 0 := by
    intro w hw_ker hw_zero
    by_contra hw_nz
    -- If `w` vanishes on all of `I`, then `w = 0` by `hi`!
    have hex_wI : ∃ j ∈ I, w j ≠ 0 := by
      by_contra hall; push Not at hall
      exact hw_nz (hi w hw_ker fun j hj => hall j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩))
    obtain ⟨jw, hjw_I, hwnz⟩ := hex_wI
    -- Choose sign `σw ∈ {1, -1}` so that `w' = σw • w` has `w' jw > 0`
    let w' : Fin s → ℝ := if 0 < w jw then w else fun j => -w j
    have hw'_ker : ∀ i, ∑ j, (B i j : ℝ) * w' j = 0 := by
      intro i; dsimp [w']; split_ifs
      · exact hw_ker i
      · simp_rw [mul_neg, Finset.sum_neg_distrib, hw_ker i, neg_zero]
    have hw'_zero : ∀ j ∈ insert j₀ Zr, w' j = 0 := by
      intro j hj; dsimp [w']; split_ifs <;> simp [hw_zero j hj]
    have hw'_pos : 0 < w' jw := by
      dsimp [w']; split_ifs with h
      · exact h
      · have : w jw < 0 := lt_of_le_of_ne (not_lt.mp h) hwnz
        linarith
    -- Pick `j* ∈ {j ∈ I | w' j > 0}` minimizing `(-r_raw j) / w' j`
    let Pset : Finset (Fin s) := I.filter fun j => 0 < w' j
    have hPne : Pset.Nonempty := ⟨jw, Finset.mem_filter.mpr ⟨hjw_I, hw'_pos⟩⟩
    obtain ⟨j_star, hj_star_mem, hj_star_min⟩ :=
      Finset.exists_min_image Pset (fun j => (-r_raw j) / w' j) hPne
    obtain ⟨hj_star_I, hw'_star_pos⟩ := Finset.mem_filter.mp hj_star_mem
    have hj_star_not_Zr : j_star ∉ Zr := fun h => by
      have := hw'_zero j_star (Finset.mem_insert_of_mem h); linarith
    have hr_star_neg : r_raw j_star < 0 := by
      have hle := hr_inCy.2.2 j_star hj_star_I
      have hne : r_raw j_star ≠ 0 := fun h0 => hj_star_not_Zr (Finset.mem_filter.mpr ⟨hj_star_I, h0⟩)
      exact lt_of_le_of_ne hle hne
    let t : ℝ := (-r_raw j_star) / w' j_star
    have ht_pos : 0 < t := div_pos (neg_pos.mpr hr_star_neg) hw'_star_pos
    let r' : Fin s → ℝ := fun j => r_raw j + t * w' j
    have hr'_inCy : inCy r' := by
      refine ⟨?_, ?_, ?_⟩
      · intro i
        calc ∑ j, (B i j : ℝ) * (r_raw j + t * w' j)
            = (∑ j, (B i j : ℝ) * r_raw j) + t * (∑ j, (B i j : ℝ) * w' j) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro j _; ring
          _ = 0 := by rw [hr_inCy.1 i, hw'_ker i, mul_zero, add_zero]
      · intro j hj
        have hr0 : r_raw j = 0 := hr_inCy.2.1 j hj
        have hjI : j ∈ I := by
          rcases Finset.mem_union.mp hj with hj0 | hjy
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨0, by simpa using (Finset.mem_filter.mp hj0).2⟩⟩
          · exact (Finset.mem_filter.mp hjy).1
        have hw0 : w' j = 0 := hw'_zero j (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hjI, hr0⟩))
        simp [r', hr0, hw0]
      · intro j hj
        by_cases hpos : 0 < w' j
        · have hle := hj_star_min j (Finset.mem_filter.mpr ⟨hj, hpos⟩)
          have hmul : t * w' j ≤ -r_raw j := (le_div_iff₀ hpos).mp hle
          dsimp [r']; linarith
        · have hwle : w' j ≤ 0 := not_lt.mp hpos
          have hrle := hr_inCy.2.2 j hj
          dsimp [r']; nlinarith
    have hr'_nz : r' ≠ 0 := by
      intro h0
      have hj0_eq : r' j₀ = 0 := congrFun h0 j₀
      have hw0_j0 : w' j₀ = 0 := hw'_zero j₀ (Finset.mem_insert_self j₀ Zr)
      dsimp [r'] at hj0_eq
      rw [hw0_j0, mul_zero, add_zero] at hj0_eq
      linarith
    have hsub : Zr ⊂ I.filter fun j => r' j = 0 := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun j hj => ?_, fun heq => ?_⟩
      · obtain ⟨hjI, hr0⟩ := Finset.mem_filter.mp hj
        have hw0 := hw'_zero j (Finset.mem_insert_of_mem hj)
        exact Finset.mem_filter.mpr ⟨hjI, by simp [r', hr0, hw0]⟩
      · have hmem_star : j_star ∈ I.filter fun j => r' j = 0 := by
          refine Finset.mem_filter.mpr ⟨hj_star_I, ?_⟩
          dsimp [r', t]
          field_simp [hw'_star_pos.ne']
          ring
        rw [← heq] at hmem_star
        exact hj_star_not_Zr hmem_star
    have hlt := Finset.card_lt_card hsub
    have hle := hr_maxZ r' hr'_inCy hr'_nz
    dsimp only [Zr] at hlt
    omega
  -- Extend `insert j₀ Zr` to a vertex basis `e'` of `B`!
  obtain ⟨e', he', he'_sub⟩ := complete_basis_in hr h1D
  have he'_inI : ∀ j ∈ (Finset.univ \ Finset.univ.image e'), ∃ a : ℤ, v j = a := by
    intro j hj
    have hjT := he'_sub hj
    rcases Finset.mem_insert.mp hjT with rfl | hjZ
    · exact (Finset.mem_filter.mp hj₀_I).2
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hjZ).1).2
  obtain ⟨hdet', _⟩ := case1_vertex_det_two_q hq hbi hv hv_nn ha hv0 he' he'_inI
  -- Check `j₀ ∉ image e'` (otherwise `r_raw` vanishes on all of `univ \ image e'`, hence `r_raw = 0`!)
  have hj0_out : j₀ ∈ (Finset.univ \ Finset.univ.image e') := by
    by_contra hnot
    have hr_out0 : ∀ j ∈ (Finset.univ \ Finset.univ.image e'), r_raw j = 0 := by
      intro j hj
      have hjT := he'_sub hj
      rcases Finset.mem_insert.mp hjT with rfl | hjZ
      · exact (hnot hj).elim
      · exact (Finset.mem_filter.mp hjZ).2
    apply hr_nz
    funext k
    have hcs := coord_sum hr_inCy.1 e' k
    have hsum0 : ∑ j ∈ (Finset.univ \ Finset.univ.image e'),
        ((∑ l : Fin (r + 1), if (Fin.cons j e' : Fin (r + 1) → Fin s) l = k then
          (-1 : ℤ) ^ l.val * minor B ((Fin.cons j e' : Fin (r + 1) → Fin s) ∘ l.succAbove) else 0 : ℤ) : ℝ) * r_raw j = 0 := by
      apply Finset.sum_eq_zero; intro j hj; rw [hr_out0 j hj, mul_zero]
    rw [hsum0] at hcs
    have hneR : (minor B e' : ℝ) ≠ 0 := by exact_mod_cast he'
    exact (mul_eq_zero.mp hcs).resolve_left hneR
  -- Rescale `r_raw` to `dir` with `dir j₀ = -1` (positive scaling since `r_raw j₀ < 0`!)
  let α : ℝ := (-1) / r_raw j₀
  have hα_pos : 0 < α := div_pos_of_neg_of_neg (by norm_num) hr_j0_neg
  let dir : Fin s → ℝ := fun j => α * r_raw j
  have hdir_j0 : dir j₀ = -1 := by dsimp [dir, α]; rw [div_mul_cancel₀ _ hr_j0_neg.ne]
  have hdir_ker : ∀ i, ∑ j, (B i j : ℝ) * dir j = 0 := scale_kernel hr_inCy.1 α
  have hdir_out : ∀ j ∈ (Finset.univ \ Finset.univ.image e'), j ≠ j₀ → dir j = 0 := by
    intro j hj hne
    have hjT := he'_sub hj
    rcases Finset.mem_insert.mp hjT with rfl | hjZ
    · exact (hne rfl).elim
    · simp [dir, (Finset.mem_filter.mp hjZ).2]
  have hdir_in_out : ∀ j ∈ (Finset.univ \ Finset.univ.image e'), ∃ a : ℤ, dir j = a := by
    intro j hj
    by_cases hjj : j = j₀
    · exact ⟨-1, by rw [hjj, hdir_j0]; norm_num⟩
    · exact ⟨0, by rw [hdir_out j hj hjj]; norm_num⟩
  have hdir_inCy' : inCy dir := by
    refine ⟨hdir_ker, fun j hj => by simp [dir, hr_inCy.2.1 j hj],
      fun j hj => mul_nonpos_of_nonneg_of_nonpos hα_pos.le (hr_inCy.2.2 j hj)⟩
  -- Key bound `|dir k| ≤ 1` for EVERY `k : Fin s`!
  have hdir_abs_le : ∀ k : Fin s, |dir k| ≤ 1 := by
    intro k
    have hcs := coord_sum hdir_ker e' k
    rw [Finset.sum_eq_single_of_mem j₀ hj0_out (fun j hj hne => by rw [hdir_out j hj hne, mul_zero]),
      hdir_j0] at hcs
    have hstep_le : |∑ l : Fin (r + 1), if (Fin.cons j₀ e' : Fin (r + 1) → Fin s) l = k then
        (-1 : ℤ) ^ l.val * minor B ((Fin.cons j₀ e' : Fin (r + 1) → Fin s) ∘ l.succAbove) else 0| ≤ 2 * q := by
      have hinj : Function.Injective (Fin.cons j₀ e' : Fin (r + 1) → Fin s) :=
        Fin.cons_injective_of_injective (mem_out.mp hj0_out) (minor_inj he')
      by_cases hk : k ∈ Set.range (Fin.cons j₀ e' : Fin (r + 1) → Fin s)
      · obtain ⟨l, rfl⟩ := hk
        rw [step_at hinj, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        rcases hbi ((Fin.cons j₀ e' : Fin (r + 1) → Fin s) ∘ l.succAbove) with h | h | h <;> omega
      · rw [step_zero hk B, abs_zero]; omega
    have hmul_abs : |(minor B e' : ℝ)| * |dir k| ≤ |(minor B e' : ℝ)| * 1 := by
      rw [← abs_mul, hcs, mul_neg_one, abs_neg, mul_one]
      have hdetR : |(minor B e' : ℝ)| = ((2 * q : ℤ) : ℝ) := by exact_mod_cast hdet'
      rw [hdetR]
      exact_mod_cast hstep_le
    have hpos : (0 : ℝ) < |(minor B e' : ℝ)| := abs_pos.mpr (by exact_mod_cast he')
    exact le_of_mul_le_mul_left hmul_abs hpos
  -- Rule out `dir ∈ ℤ^s` (otherwise `y ± dir ∈ N₀`, contradicting `hy_extreme`)!
  have hdir_not_int : ¬ ∀ k, ∃ a : ℤ, dir k = a := by
    intro hall
    choose rZ hrZ using hall
    have hrZ_ker : ∀ i, ∑ j, B i j * rZ j = 0 := by
      intro i; have := hdir_ker i; simp_rw [hrZ] at this; exact_mod_cast this
    have hrZ_abs : ∀ j, |rZ j| ≤ 1 := fun j => by
      have := hdir_abs_le j; rw [hrZ j] at this; exact_mod_cast this
    have hp_inN₀ : inN₀ (fun j => y j + rZ j) := by
      refine ⟨fun i => ?_, fun j hj0 => ?_, fun j hjI => ?_⟩
      · calc ∑ j, B i j * (y j + rZ j)
            = (∑ j, B i j * y j) + (∑ j, B i j * rZ j) := by
              rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _; ring
          _ = 0 := by rw [hy_inN₀.1 i, hrZ_ker i, add_zero]
      · dsimp only
        have hr0 : dir j = 0 := hdir_inCy'.2.1 j (Finset.mem_union_left _ hj0)
        have hrZ0 : rZ j = 0 := by exact_mod_cast (hrZ j).symm.trans hr0
        rw [hy_inN₀.2.1 j hj0, hrZ0, add_zero]
      · dsimp only
        have hrle : rZ j ≤ 0 := by
          have := hdir_inCy'.2.2 j hjI; rw [hrZ j] at this; exact_mod_cast this
        have hyle := hy_inN₀.2.2 j hjI; omega
    have hq'_inN₀ : inN₀ (fun j => y j - rZ j) := by
      refine ⟨fun i => ?_, fun j hj0 => ?_, fun j hjI => ?_⟩
      · calc ∑ j, B i j * (y j - rZ j)
            = (∑ j, B i j * y j) - (∑ j, B i j * rZ j) := by
              rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _; ring
          _ = 0 := by rw [hy_inN₀.1 i, hrZ_ker i, sub_self]
      · dsimp only
        have hr0 : dir j = 0 := hdir_inCy'.2.1 j (Finset.mem_union_left _ hj0)
        have hrZ0 : rZ j = 0 := by exact_mod_cast (hrZ j).symm.trans hr0
        rw [hy_inN₀.2.1 j hj0, hrZ0, sub_zero]
      · dsimp only
        by_cases hjy : y j = vInt j
        · have hr0 : dir j = 0 := hdir_inCy'.2.1 j (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hjI, hjy⟩))
          have hrZ0 : rZ j = 0 := by exact_mod_cast (hrZ j).symm.trans hr0
          omega
        · have hlt : y j ≤ vInt j - 1 := by have := hy_inN₀.2.2 j hjI; omega
          have habs := abs_le.mp (hrZ_abs j)
          omega
    have hmid : ∀ j, 2 * y j = (y j + rZ j) + (y j - rZ j) := fun j => by ring
    have heq := (hy_extreme _ _ hp_inN₀ hq'_inN₀ hmid).1
    have h0j : y j₀ + rZ j₀ = y j₀ := congrFun heq j₀
    have hrZ_j0 : rZ j₀ = 0 := by omega
    have : dir j₀ = 0 := by rw [hrZ j₀, hrZ_j0]; norm_num
    linarith [hdir_j0]
  -- By `case1_parity_unique`, `p := v + dir` is an INTEGER vector!
  have hp_int : ∀ k, ∃ a : ℤ, v k + dir k = a :=
    case1_parity_unique hq hbi hdet' hv hdir_ker he'_inI hdir_in_out hv_not_int hdir_not_int
  choose p hp_eq using hp_int
  have hp_inN₀ : inN₀ p := by
    refine ⟨fun i => ?_, fun j hj0 => ?_, fun j hjI => ?_⟩
    · have hsum : ∑ j, (B i j : ℝ) * (p j : ℝ) = 0 := by
        calc ∑ j, (B i j : ℝ) * (p j : ℝ)
            = (∑ j, (B i j : ℝ) * v j) + (∑ j, (B i j : ℝ) * dir j) := by
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro j _; rw [← hp_eq j]; ring
          _ = 0 := by rw [hv i, hdir_ker i, add_zero]
      exact_mod_cast hsum
    · have hv0j : v j = 0 := (Finset.mem_filter.mp hj0).2
      have hr0j : dir j = 0 := hdir_inCy'.2.1 j (Finset.mem_union_left _ hj0)
      have hp0 : (p j : ℝ) = 0 := by linarith [hp_eq j]
      exact_mod_cast hp0
    · have hrle := hdir_inCy'.2.2 j hjI
      have hveq := hvInt_eq j hjI
      have hple : (p j : ℝ) ≤ (vInt j : ℝ) := by linarith [hp_eq j]
      exact_mod_cast hple
  -- Check `p ∈ [0, ⌈v⌉]`!
  have hp_box : ∀ j, 0 ≤ p j ∧ p j ≤ ⌈v j⌉ := by
    intro j
    by_cases hj0 : j ∈ I₀
    · have hp0 := hp_inN₀.2.1 j hj0
      have hv0j : v j = 0 := (Finset.mem_filter.mp hj0).2
      rw [hp0, hv0j, Int.ceil_zero]; exact ⟨le_rfl, le_rfl⟩
    · by_cases hjI : j ∈ I
      · have hv_pos : 0 < v j := lt_of_le_of_ne (hv_nn j) (fun h => hj0 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h.symm⟩))
        have hveq := hvInt_eq j hjI
        have hvInt_ge1 : 1 ≤ vInt j := by
          have : (0 : ℝ) < (vInt j : ℝ) := by linarith
          have : (0 : ℤ) < vInt j := by exact_mod_cast this
          omega
        have hple : p j ≤ vInt j := hp_inN₀.2.2 j hjI
        have hpge : vInt j - 1 ≤ p j := by
          have h1 : -1 ≤ dir j := (abs_le.mp (hdir_abs_le j)).1
          have h2 : ((vInt j - 1 : ℤ) : ℝ) ≤ (p j : ℝ) := by push_cast; linarith [hp_eq j]
          exact_mod_cast h2
        rw [hveq, Int.ceil_intCast]; omega
      · -- `v j ∉ ℤ` and `2 * v j ∈ ℤ`, so `v j = m + 1/2` with `m ≥ 0` and `⌈v j⌉ = m + 1`!
        obtain ⟨a, ha2⟩ := hv_half j
        have ha_odd : ¬ 2 ∣ a := by
          intro ⟨m, hm⟩
          apply hjI
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨m, ?_⟩⟩
          rw [hm] at ha2; push_cast at ha2; linarith
        have ha_nn : 0 ≤ a := by
          have hnn := hv_nn j
          have hnnR : (0 : ℝ) ≤ (a : ℝ) := by linarith
          exact_mod_cast hnnR
        have ha_ge1 : 1 ≤ a := by omega
        -- `|p j - v j| = |dir j| ≤ 1`, and `2 * p j - a` is odd, so `|2 * p j - a| ≤ 2` forces `|2 * p j - a| = 1`!
        have hdiff : |(2 * p j - a : ℤ)| ≤ 2 := by
          have h1 := hdir_abs_le j
          have h2 : ((2 * p j - a : ℤ) : ℝ) = 2 * dir j := by push_cast; linarith [hp_eq j, ha2]
          have h3 : |((2 * p j - a : ℤ) : ℝ)| ≤ 2 := by rw [h2, abs_mul]; norm_num; linarith
          exact_mod_cast h3
        have hdiff_bounds := abs_le.mp hdiff
        have hp_range : 2 * p j = a - 1 ∨ 2 * p j = a + 1 := by omega
        have hceil : 2 * ⌈v j⌉ = a + 1 := by
          have hlt1 : ((a - 1) / 2 : ℤ) < ⌈v j⌉ := by
            have h1 : (((a - 1) / 2 : ℤ) : ℝ) < v j := by
              have hdiv : 2 * ((a - 1) / 2) = a - 1 := by omega
              have hdivR : (2 : ℝ) * (((a - 1) / 2 : ℤ) : ℝ) = (a : ℝ) - 1 := by exact_mod_cast hdiv
              linarith
            have h2 := Int.le_ceil (v j)
            have h3 : (((a - 1) / 2 : ℤ) : ℝ) < (⌈v j⌉ : ℝ) := lt_of_lt_of_le h1 h2
            exact_mod_cast h3
          have hle2 : ⌈v j⌉ ≤ (a + 1) / 2 := by
            rw [Int.ceil_le]
            have hdiv : 2 * ((a + 1) / 2) = a + 1 := by omega
            have hdivR : (2 : ℝ) * (((a + 1) / 2 : ℤ) : ℝ) = (a : ℝ) + 1 := by exact_mod_cast hdiv
            linarith
          omega
        omega
  -- By box-minimality `ha`, `p = 0`, hence `v = -dir`!
  have hp0 : p = 0 := ha p hp_inN₀.1 hp_box
  have hv_eq_neg_dir : ∀ j, v j = -dir j := fun j => by
    have h1 := hp_eq j
    rw [hp0] at h1
    simp only [Pi.zero_apply, Int.cast_zero] at h1
    linarith
  -- Apply `basis_bound` on `e'`: `∑_{j ∉ e'} |v j| = |v j₀| = 1 ≤ 2q - 1 = |minor B e'| - 1`!
  apply basis_bound c hb hc hv he'
  rw [Finset.sum_eq_single_of_mem j₀ hj0_out
    (fun j hj hne => by rw [hv_eq_neg_dir j, hdir_out j hj hne, neg_zero, abs_zero])]
  rw [hv_eq_neg_dir j₀, hdir_j0, neg_neg, abs_one]
  have hdetR : |(minor B e' : ℝ)| = ((2 * q : ℤ) : ℝ) := by exact_mod_cast hdet'
  rw [hdetR]
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  push_cast
  linarith

/-! ### Section 3: PID Lattice Splitting, Unimodular Row Reduction, and Vertex Pushing -/

/-- Any saturated `ℤ`-submodule `K` of `Fin m → ℤ` splits via a unimodular matrix `U ∈ GL_m(ℤ)`
    whose first `k` columns form a `ℤ`-basis of `K`. -/
private lemma pid_saturated_split {m : ℕ} (K : Submodule ℤ (Fin m → ℤ))
    (hsat : ∀ (n : ℤ) (x : Fin m → ℤ), n ≠ 0 → n • x ∈ K → x ∈ K) :
    ∃ (k : ℕ) (_ : k ≤ m) (U : Matrix (Fin m) (Fin m) ℤ),
      |U.det| = 1 ∧
      (∀ (j : Fin m), j.val < k → (fun i => U i j) ∈ K) ∧
      (∀ (x : Fin m → ℤ), x ∈ K ↔ ∀ j : Fin m, k ≤ j.val → (U⁻¹ *ᵥ x) j = 0) := by
  classical
  let std : Module.Basis (Fin m) ℤ (Fin m → ℤ) := Pi.basisFun ℤ (Fin m)
  obtain ⟨k, o, hko, bO, bN, a, hsnf⟩ :=
    Submodule.exists_smith_normal_form_of_le std K ⊤ le_top
  -- Convert `bO` into a basis of `Fin m → ℤ` and show `o = m`
  let bO_full : Module.Basis (Fin o) ℤ (Fin m → ℤ) := bO.map (LinearEquiv.ofTop ⊤ rfl)
  have hom : o = m := by
    have h1 := Module.finrank_eq_card_basis bO_full
    have h2 := Module.finrank_eq_card_basis std
    simp only [Fintype.card_fin] at h1 h2
    omega
  subst o
  -- Build unimodular matrix `U` with columns `bO_full j`
  let U : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j => bO_full j i
  have hU_eq : U = std.toMatrix bO_full := by
    ext i j
    simp [U, std, Module.Basis.toMatrix_apply, Pi.basisFun_repr]
  have hU_unit : IsUnit U.det := by
    let V : Matrix (Fin m) (Fin m) ℤ := bO_full.toMatrix std
    have hUV : U * V = 1 := by
      rw [hU_eq]
      exact std.toMatrix_mul_toMatrix_flip bO_full
    exact isUnit_iff_exists_inv.mpr ⟨V.det, by rw [← Matrix.det_mul, hUV, Matrix.det_one]⟩
  have hU_abs_det : |U.det| = 1 := by
    rcases Int.isUnit_iff.mp hU_unit with h | h <;> simp [h]
  have hU_mul_inv : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hU_unit
  have hU_inv_mul : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hU_unit
  have hU_mulVec : ∀ c : Fin m → ℤ, U *ᵥ c = ∑ j : Fin m, c j • bO_full j := by
    intro c
    ext i
    simp [U, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  -- Every column `j < k` lies in `K` by saturation
  have hcol_inK : ∀ j : Fin m, j.val < k → (fun i => U i j) ∈ K := by
    intro j hj
    let idx : Fin k := ⟨j.val, hj⟩
    have h1 : (bN idx : Fin m → ℤ) = a idx • bO_full j := by
      have hcast : Fin.castLE hko idx = j := Fin.ext rfl
      simpa [bO_full, hcast] using hsnf idx
    have ha_ne : a idx ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at h1
      have hbn0 : bN idx = 0 := Subtype.ext h1
      exact bN.ne_zero idx hbn0
    have hmem : a idx • bO_full j ∈ K := h1 ▸ (bN idx).2
    have hmem' : bO_full j ∈ K := hsat (a idx) (bO_full j) ha_ne hmem
    simpa [U] using hmem'
  refine ⟨k, hko, U, hU_abs_det, hcol_inK, fun x => ?_⟩
  have hx_eq : U *ᵥ (U⁻¹ *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, hU_mul_inv, Matrix.one_mulVec]
  constructor
  · intro hxK
    -- Express `⟨x, hxK⟩` in basis `bN`: `x = ∑ idx : Fin k, (bN.repr ⟨x, hxK⟩ idx * a idx) • bO_full (castLE idx)`
    let d : Fin k → ℤ := fun idx => bN.repr ⟨x, hxK⟩ idx
    have hx_sum : x = ∑ idx : Fin k, (d idx * a idx) • bO_full (Fin.castLE hko idx) := by
      have hcoe : (∑ idx : Fin k, d idx • (bN idx : Fin m → ℤ)) = x := by
        have h1 := congrArg Subtype.val (bN.sum_repr ⟨x, hxK⟩)
        rw [AddSubmonoidClass.coe_finsetSum] at h1
        exact h1
      rw [← hcoe]
      apply Finset.sum_congr rfl
      intro idx _
      have h1 : (bN idx : Fin m → ℤ) = a idx • bO_full (Fin.castLE hko idx) := by
        simpa [bO_full] using hsnf idx
      rw [h1, smul_smul]
    let c : Fin m → ℤ := fun j => if hj : j.val < k then d ⟨j.val, hj⟩ * a ⟨j.val, hj⟩ else 0
    have hUc : U *ᵥ c = x := by
      rw [hU_mulVec, hx_sum]
      symm
      have hfilt : ∑ j : Fin m, c j • bO_full j =
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < k), c j • bO_full j := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro j _ hj
        have hnot : ¬ j.val < k := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        simp [c, hnot]
      rw [hfilt]
      refine Finset.sum_nbij (fun idx : Fin k => Fin.castLE hko idx)
        (fun idx _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, idx.isLt⟩)
        (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun idx _ => by simp [c, idx.isLt])
    have hinv_eq : U⁻¹ *ᵥ x = c := by
      rw [← hUc, Matrix.mulVec_mulVec, hU_inv_mul, Matrix.one_mulVec]
    intro j hj
    rw [hinv_eq]
    simp [c, not_lt.mpr hj]
  · intro hzero
    rw [← hx_eq, hU_mulVec]
    apply Submodule.sum_mem
    intro j _
    by_cases hj : j.val < k
    · exact Submodule.smul_mem K _ (by simpa [U] using hcol_inK j hj)
    · rw [hzero j (not_lt.mp hj), zero_smul]
      exact Submodule.zero_mem K

/-- Given a nonzero integer row vector `a : Fin (k + 1) → ℤ`, there exists a unimodular matrix
    `U ∈ GL_{k+1}(ℤ)` (`|U.det| = 1`) and `d > 0` such that `a ᵥ* U = (d, 0, ..., 0)`. -/
private lemma row_unimodular_reduce {k : ℕ} (a : Fin (k + 1) → ℤ) (ha : a ≠ 0) :
    ∃ (U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) (d : ℤ),
      |U.det| = 1 ∧ 0 < d ∧ ∀ j : Fin (k + 1), ∑ i, a i * U i j = if j = 0 then d else 0 := by
  classical
  let φ : (Fin (k + 1) → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := fun x => ∑ i, a i * x i
      map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; ring }
  let K : Submodule ℤ (Fin (k + 1) → ℤ) := LinearMap.ker φ
  have hsat : ∀ (n : ℤ) (x : Fin (k + 1) → ℤ), n ≠ 0 → n • x ∈ K → x ∈ K := by
    intro n x hn hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [map_smul, smul_eq_mul] at hx
    exact (mul_eq_zero.mp hx).resolve_left hn
  obtain ⟨k₀, hk₀_le, U₀, hU₀_det, hcolK, hmemK⟩ := pid_saturated_split K hsat
  -- Show `k₀ = k`: `< k + 1` because `a ≠ 0`, and `≥ k` because any two columns outside `K` have a combination in `K`!
  have hk₀_lt : k₀ < k + 1 := by
    by_contra hge
    have hk₀_eq : k₀ = k + 1 := by omega
    apply ha
    funext i
    have hunit : IsUnit U₀.det := Int.isUnit_iff.mpr (abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hU₀_det)
    have hmul : U₀ * U₀⁻¹ = 1 := Matrix.mul_nonsing_inv U₀ hunit
    have hei_inK : Pi.single i (1 : ℤ) ∈ K := (hmemK _).mpr fun j hj => by omega
    rw [LinearMap.mem_ker] at hei_inK
    simpa [φ, Pi.single_apply] using hei_inK
  have hk₀_ge : k ≤ k₀ := by
    by_contra hlt
    -- Two distinct indices `j₁, j₂ ≥ k₀`
    let j₁ : Fin (k + 1) := ⟨k₀, hk₀_lt⟩
    let j₂ : Fin (k + 1) := ⟨k₀ + 1, by omega⟩
    have hj12 : j₁ ≠ j₂ := by intro h; have := congrArg Fin.val h; dsimp [j₁, j₂] at this; omega
    have hunit : IsUnit U₀.det := Int.isUnit_iff.mpr (abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hU₀_det)
    have hinv : U₀⁻¹ * U₀ = 1 := Matrix.nonsing_inv_mul U₀ hunit
    let c₁ : Fin (k + 1) → ℤ := fun i => U₀ i j₁
    let c₂ : Fin (k + 1) → ℤ := fun i => U₀ i j₂
    have hc1_notK : c₁ ∉ K := by
      intro hmem
      have h0 := (hmemK c₁).mp hmem j₁ (le_rfl)
      have h1 : (U₀⁻¹ *ᵥ c₁) j₁ = 1 := by
        have := congrFun (congrFun hinv j₁) j₁
        simpa [c₁, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply] using this
      omega
    have hd1_ne : φ c₁ ≠ 0 := fun h0 => hc1_notK (LinearMap.mem_ker.mpr h0)
    -- `φ c₂ • c₁ - φ c₁ • c₂ ∈ K`!
    let w : Fin (k + 1) → ℤ := φ c₂ • c₁ - φ c₁ • c₂
    have hw_inK : w ∈ K := by
      rw [LinearMap.mem_ker]
      simp only [w, map_sub, map_smul, smul_eq_mul]
      ring
    have hw_j2 : (U₀⁻¹ *ᵥ w) j₂ = 0 := (hmemK w).mp hw_inK j₂ (by dsimp [j₂]; omega)
    have hcalc : (U₀⁻¹ *ᵥ w) j₂ = -φ c₁ := by
      have hc1_j2 : (U₀⁻¹ *ᵥ c₁) j₂ = 0 := by
        have := congrFun (congrFun hinv j₂) j₁
        simpa [c₁, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, hj12.symm] using this
      have hc2_j2 : (U₀⁻¹ *ᵥ c₂) j₂ = 1 := by
        have := congrFun (congrFun hinv j₂) j₂
        simpa [c₂, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply] using this
      dsimp [w]
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp [hc1_j2, hc2_j2]
    exact hd1_ne (by linarith)
  have hk₀_eq : k₀ = k := by omega
  -- Column `Fin.last k` is outside `K`, columns `0 .. k-1` are in `K`.
  -- Permute column `Fin.last k` to column `0` (via `Equiv.swap 0 (Fin.last k)`), and flip sign of col 0 if needed!
  let sw : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 (Fin.last k)
  let d_raw : ℤ := ∑ i, a i * U₀ i (Fin.last k)
  have hd_raw_ne : d_raw ≠ 0 := by
    intro h0
    have hmem : (fun i => U₀ i (Fin.last k)) ∈ K := LinearMap.mem_ker.mpr h0
    have hunit : IsUnit U₀.det := Int.isUnit_iff.mpr (abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hU₀_det)
    have hinv : U₀⁻¹ * U₀ = 1 := Matrix.nonsing_inv_mul U₀ hunit
    have h1 := (hmemK _).mp hmem (Fin.last k) (by simp [hk₀_eq])
    have h2 : (U₀⁻¹ *ᵥ (fun i => U₀ i (Fin.last k))) (Fin.last k) = 1 := by
      have := congrFun (congrFun hinv (Fin.last k)) (Fin.last k)
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply] using this
    omega
  let sgn : ℤ := if d_raw < 0 then -1 else 1
  have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  -- Permute columns: `j ↦ if j = 0 then Fin.last k else j.pred` (just use `Fin.cycleRange` or `Equiv.Perm`: `Fin.cons (Fin.last k) Fin.castSucc`!)
  let perm : Fin (k + 1) ≃ Fin (k + 1) :=
    { toFun := fun j => if h : j = 0 then Fin.last k else ⟨j.val - 1, by omega⟩
      invFun := fun j => if h : j = Fin.last k then 0 else ⟨j.val + 1, by
        have := j.isLt; have : j.val ≠ k := fun heq => h (Fin.ext heq); omega⟩
      left_inv := fun j => by
        by_cases h : j = 0
        · simp [h]
        · have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun h0 => h (Fin.ext h0))
          have hne : (⟨j.val - 1, by omega⟩ : Fin (k + 1)) ≠ Fin.last k := by
            intro heq; have := congrArg Fin.val heq; simp at this; omega
          simp [h, hne]
          exact Fin.ext (by dsimp; omega)
      right_inv := fun j => by
        by_cases h : j = Fin.last k
        · simp [h]
        · have hne : (⟨j.val + 1, by
            have := j.isLt; have : j.val ≠ k := fun heq => h (Fin.ext heq); omega⟩ : Fin (k + 1)) ≠ 0 := by
            intro heq; have := congrArg Fin.val heq; simp at this
          simp [h, hne] }
  let U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
    Matrix.of fun i j => (if j = 0 then sgn else 1) * U₀ i (perm j)
  have hU_det : |U.det| = 1 := by
    have hfac : U = (U₀.submatrix id perm) * Matrix.diagonal (fun j => if j = 0 then sgn else 1) := by
      ext i j; simp [U, Matrix.mul_diagonal, mul_comm]
    rw [hfac, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_permute', abs_mul, abs_mul]
    have hdiag_abs : |∏ j : Fin (k + 1), (if j = 0 then sgn else 1)| = 1 := by
      rw [Finset.abs_prod]
      apply Finset.prod_eq_one
      intro j _; split_ifs <;> simp [hsgn_abs]
    rw [hU₀_det, hdiag_abs]
    rcases Int.units_eq_one_or (Equiv.Perm.sign perm) with h | h <;> simp [h]
  refine ⟨U, sgn * d_raw, hU_det, ?_, fun j => ?_⟩
  · dsimp [sgn]; split_ifs with h
    · linarith
    · have : 0 < d_raw := lt_of_le_of_ne (not_lt.mp h) hd_raw_ne.symm
      linarith
  · by_cases hj : j = 0
    · subst hj
      simp only [if_true, U, Matrix.of_apply, perm, Equiv.coe_fn_mk, dite_true, d_raw]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    · simp only [hj, if_false, U, Matrix.of_apply, one_mul]
      have hlt : (perm j).val < k₀ := by
        simp only [perm, Equiv.coe_fn_mk, dif_neg hj, hk₀_eq]
        have := j.isLt
        have : 0 < j.val := Nat.pos_of_ne_zero (fun h0 => hj (Fin.ext h0))
        omega
      exact LinearMap.mem_ker.mp (hcolK (perm j) hlt)

/-- If rows `T ⊆ Fin m` of `A : Matrix (Fin m) (Fin k) ℤ` have trivial real kernel,
    then some `k`-tuple of rows in `T` has nonzero determinant. -/
private lemma exists_basis_rows {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℤ) (T : Finset (Fin m))
    (hker : ∀ d : Fin k → ℝ, (∀ i ∈ T, ∑ j, (A i j : ℝ) * d j = 0) → d = 0) :
    ∃ I : Fin k → Fin m, (∀ a, I a ∈ T) ∧ (A.submatrix I id).det ≠ 0 := by
  classical
  let AR : Matrix (Fin m) (Fin k) ℝ := A.map (Int.castRingHom ℝ)
  let row (i : Fin m) : Fin k → ℝ := fun j => (A i j : ℝ)
  -- Show `Submodule.span ℝ (row '' (T : Set (Fin m))) = ⊤`
  have hspan : Submodule.span ℝ (Set.range fun i : T => row i.1) = ⊤ := by
    by_contra hne
    -- Pick a basis of `W := span ...`; since `W ≠ ⊤`, `finrank W < k`, so we can find a nonzero functional vanishing on `W`
    let W : Submodule ℝ (Fin k → ℝ) := Submodule.span ℝ (Set.range fun i : T => row i.1)
    have hex_notW : ∃ x : Fin k → ℝ, x ∉ W := by
      by_contra hall; push Not at hall
      exact hne (Submodule.eq_top_iff'.mpr hall)
    obtain ⟨x_out, hx_out⟩ := hex_notW
    let q : (Fin k → ℝ) ⧸ W := Submodule.Quotient.mk x_out
    have hq : q ≠ 0 := fun h0 => hx_out ((Submodule.Quotient.mk_eq_zero W).mp h0)
    -- Pick a linear functional `ψ : ((Fin k → ℝ) ⧸ W) →ₗ[ℝ] ℝ` with `ψ q ≠ 0`
    let bQ := Module.Basis.ofVectorSpace ℝ ((Fin k → ℝ) ⧸ W)
    have hex_idx : ∃ idx, bQ.repr q idx ≠ 0 := by
      by_contra hall; push Not at hall
      apply hq
      rw [← bQ.sum_repr q]
      simp [hall]
    obtain ⟨idx, hidx⟩ := hex_idx
    let φ : (Fin k → ℝ) →ₗ[ℝ] ℝ := (bQ.coord idx).comp W.mkQ
    let d : Fin k → ℝ := fun j => φ (Pi.single j 1)
    have hd_orth : ∀ i ∈ T, ∑ j, (A i j : ℝ) * d j = 0 := by
      intro i hi
      have hrow_eq : row i = ∑ j : Fin k, (A i j : ℝ) • Pi.single j (1 : ℝ) := by
        ext j; simp [row, Finset.sum_apply, Pi.single_apply]
      have hphi_row : φ (row i) = 0 := by
        have hmem : row i ∈ W := Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
        have hmk : W.mkQ (row i) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hmem
        simp [φ, hmk]
      rw [hrow_eq, map_sum] at hphi_row
      simpa [d, smul_eq_mul] using hphi_row
    have hd0 := hker d hd_orth
    -- Then `φ = 0` on all of `Fin k → ℝ`, contradicting `φ x_out = bQ.repr q idx ≠ 0`!
    have hx_eq : x_out = ∑ j : Fin k, x_out j • Pi.single j (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hphi_x : φ x_out = 0 := by
      rw [hx_eq, map_sum]
      apply Finset.sum_eq_zero; intro j _
      rw [map_smul]
      have : φ (Pi.single j 1) = 0 := congrFun hd0 j
      rw [this, smul_zero]
    exact hidx (by simpa [φ, q, Module.Basis.coord_apply] using hphi_x)
  -- Extract a basis of `Fin k → ℝ` from `Set.range fun i : T => row i.1`
  obtain ⟨s₀, hs₀_sub, hs₀_span, hs₀_li⟩ :=
    exists_linearIndependent ℝ (Set.range fun i : T => row i.1)
  have hs₀_top : Submodule.span ℝ s₀ = ⊤ := hs₀_span.trans hspan
  let b : Module.Basis s₀ ℝ (Fin k → ℝ) :=
    Module.Basis.mk hs₀_li (by rw [Subtype.range_coe, hs₀_top])
  let _ : Fintype s₀ := Set.Finite.fintype (Set.finite_range _ |>.subset hs₀_sub)
  have hcard : Fintype.card s₀ = k := by
    have h1 := Module.finrank_eq_card_basis b
    have h2 : Module.finrank ℝ (Fin k → ℝ) = k := Module.finrank_fin_fun ℝ
    omega
  let e_idx : Fin k ≃ s₀ := (Fintype.equivFinOfCardEq hcard).symm
  have hpick : ∀ a : Fin k, ∃ i ∈ T, row i = (e_idx a).1 := by
    intro a
    obtain ⟨⟨i, hi⟩, heq⟩ := hs₀_sub (e_idx a).2
    exact ⟨i, hi, heq⟩
  choose I hI_mem hI_row using hpick
  refine ⟨I, hI_mem, ?_⟩
  -- Show `(A.submatrix I id).det ≠ 0` by showing its real cast has det ≠ 0 (linearly independent rows!)
  intro hdet0
  have hdetR : ((A.submatrix I id).map (Int.castRingHom ℝ)).det = 0 := by
    simpa [hdet0] using (RingHom.map_det (Int.castRingHom ℝ) (A.submatrix I id)).symm
  obtain ⟨w, hw_ne, hw_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetR
  have htrans : ∀ a : Fin k, ∑ j, (A (I a) j : ℝ) * w j = 0 := fun a => by
    have := congrFun hw_mul a
    simpa [Matrix.mulVec, dotProduct] using this
  -- Since `row (I a) = b (e_idx a)` spans `Fin k → ℝ`, `w = 0`!
  apply hw_ne
  funext j
  let ej : Fin k → ℝ := Pi.single j (1 : ℝ)
  have hrep := b.sum_repr ej
  have hdot : ∑ l : Fin k, ej l * w l = 0 := by
    rw [← hrep]
    simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro x _
    have hmul : ∑ l : Fin k, b.repr ej x * b x l * w l =
        b.repr ej x * ∑ l : Fin k, b x l * w l := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro l _; ring
    rw [hmul]
    have hx_eq : b x = row (I (e_idx.symm x)) := by
      have := hI_row (e_idx.symm x)
      simp only [Equiv.apply_symm_apply] at this
      simpa [b] using this.symm
    rw [hx_eq]
    have h0 : ∑ l : Fin k, row (I (e_idx.symm x)) l * w l = 0 := htrans (e_idx.symm x)
    rw [h0, mul_zero]
  simpa [ej, Pi.single_apply] using hdot

/-- Elementary vertex-pushing lemma (ZERO topology!):
    From any feasible point `x₀` of a bounded polyhedron `P = {x | ∀ i ∈ S, (A x)_i ≤ b i}`,
    pushing along kernel directions of tight constraints reaches a basic feasible vertex `u ∈ P`
    with `f · u ≤ f · x₀`. -/
private lemma push_to_vertex {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℤ) (b : Fin m → ℤ)
    (S : Finset (Fin m)) (f : Fin k → ℝ)
    (hbdd : ∀ (x d : Fin k → ℝ), d ≠ 0 → (∀ i ∈ S, ∑ j, (A i j : ℝ) * x j ≤ b i) →
      ∃ i ∈ S, 0 < ∑ j, (A i j : ℝ) * d j)
    (x₀ : Fin k → ℝ) (hx₀ : ∀ i ∈ S, ∑ j, (A i j : ℝ) * x₀ j ≤ b i) :
    ∃ u : Fin k → ℝ,
      (∀ i ∈ S, ∑ j, (A i j : ℝ) * u j ≤ b i) ∧
      (∑ j, f j * u j ≤ ∑ j, f j * x₀ j) ∧
      ∃ I : Fin k → Fin m, (∀ a, I a ∈ S) ∧ (A.submatrix I id).det ≠ 0 ∧
        ∀ a, ∑ j, (A (I a) j : ℝ) * u j = b (I a) := by
  classical
  -- Strong induction on the number of strictly slack constraints `n = |{i ∈ S | (A x)_i < b i}|`
  suffices h : ∀ (n : ℕ) (x : Fin k → ℝ),
      (∀ i ∈ S, ∑ j, (A i j : ℝ) * x j ≤ b i) →
      (S.filter fun i => ∑ j, (A i j : ℝ) * x j < b i).card ≤ n →
      ∃ u : Fin k → ℝ,
        (∀ i ∈ S, ∑ j, (A i j : ℝ) * u j ≤ b i) ∧
        (∑ j, f j * u j ≤ ∑ j, f j * x j) ∧
        ∃ I : Fin k → Fin m, (∀ a, I a ∈ S) ∧ (A.submatrix I id).det ≠ 0 ∧
          ∀ a, ∑ j, (A (I a) j : ℝ) * u j = b (I a) by
    exact h S.card x₀ hx₀ (Finset.card_filter_le _ _)
  intro n
  induction n with
  | zero =>
    intro x hx hcard
    have htight : ∀ i ∈ S, ∑ j, (A i j : ℝ) * x j = b i := by
      intro i hi
      have hnot : i ∉ S.filter fun i => ∑ j, (A i j : ℝ) * x j < b i := by
        rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)]
        exact Finset.notMem_empty i
      have hge : (b i : ℝ) ≤ ∑ j, (A i j : ℝ) * x j := by
        by_contra hlt; exact hnot (Finset.mem_filter.mpr ⟨hi, not_le.mp hlt⟩)
      exact le_antisymm (hx i hi) hge
    have hker : ∀ d : Fin k → ℝ, (∀ i ∈ S, ∑ j, (A i j : ℝ) * d j = 0) → d = 0 := by
      intro d hd
      by_contra hne
      obtain ⟨i, hi, hpos⟩ := hbdd x d hne hx
      linarith [hd i hi]
    obtain ⟨I, hI_mem, hI_det⟩ := exists_basis_rows A S hker
    exact ⟨x, hx, le_rfl, I, hI_mem, hI_det, fun a => htight (I a) (hI_mem a)⟩
  | succ n ih =>
    intro x hx hcard
    let T : Finset (Fin m) := S.filter fun i => ∑ j, (A i j : ℝ) * x j = b i
    by_cases hker : ∀ d : Fin k → ℝ, (∀ i ∈ T, ∑ j, (A i j : ℝ) * d j = 0) → d = 0
    · obtain ⟨I, hI_mem, hI_det⟩ := exists_basis_rows A T hker
      exact ⟨x, hx, le_rfl, I, fun a => (Finset.mem_filter.mp (hI_mem a)).1, hI_det,
        fun a => (Finset.mem_filter.mp (hI_mem a)).2⟩
    · push Not at hker
      obtain ⟨d₀, hd₀_T, hd₀_ne⟩ := hker
      -- Choose sign so `∑ j, f j * d j ≤ 0`
      let d : Fin k → ℝ := if ∑ j, f j * d₀ j ≤ 0 then d₀ else fun j => -d₀ j
      have hd_ne : d ≠ 0 := by
        dsimp [d]; split_ifs
        · exact hd₀_ne
        · intro h0; apply hd₀_ne; funext j
          have hj : -d₀ j = 0 := congrFun h0 j
          change d₀ j = 0; linarith
      have hd_T : ∀ i ∈ T, ∑ j, (A i j : ℝ) * d j = 0 := by
        intro i hi; dsimp [d]; split_ifs
        · exact hd₀_T i hi
        · simp_rw [mul_neg, Finset.sum_neg_distrib, hd₀_T i hi, neg_zero]
      have hd_obj : ∑ j, f j * d j ≤ 0 := by
        dsimp [d]; split_ifs with h
        · exact h
        · have hgt : 0 < ∑ j, f j * d₀ j := not_le.mp h
          simp_rw [mul_neg, Finset.sum_neg_distrib]; linarith
      -- Find active blocking constraint `i* ∈ Pos` minimizing `(b i - (A x)_i) / (A d)_i`
      let Pos : Finset (Fin m) := S.filter fun i => 0 < ∑ j, (A i j : ℝ) * d j
      have hPos_ne : Pos.Nonempty := by
        obtain ⟨i, hi, hpos⟩ := hbdd x d hd_ne hx
        exact ⟨i, Finset.mem_filter.mpr ⟨hi, hpos⟩⟩
      obtain ⟨i_star, hi_star_mem, hi_star_min⟩ :=
        Finset.exists_min_image Pos
          (fun i => ((b i : ℝ) - ∑ j, (A i j : ℝ) * x j) / (∑ j, (A i j : ℝ) * d j)) hPos_ne
      obtain ⟨hi_star_S, hAd_star_pos⟩ := Finset.mem_filter.mp hi_star_mem
      have hi_star_slack : ∑ j, (A i_star j : ℝ) * x j < b i_star := by
        refine lt_of_le_of_ne (hx i_star hi_star_S) fun heq => ?_
        have := hd_T i_star (Finset.mem_filter.mpr ⟨hi_star_S, heq⟩)
        linarith
      let t : ℝ := ((b i_star : ℝ) - ∑ j, (A i_star j : ℝ) * x j) / (∑ j, (A i_star j : ℝ) * d j)
      have ht_pos : 0 < t := div_pos (sub_pos.mpr hi_star_slack) hAd_star_pos
      let x' : Fin k → ℝ := fun j => x j + t * d j
      have hAx' : ∀ i, ∑ j, (A i j : ℝ) * x' j =
          (∑ j, (A i j : ℝ) * x j) + t * (∑ j, (A i j : ℝ) * d j) := by
        intro i
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _; dsimp [x']; ring
      have hx'_feas : ∀ i ∈ S, ∑ j, (A i j : ℝ) * x' j ≤ b i := by
        intro i hi
        rw [hAx' i]
        by_cases hpos : 0 < ∑ j, (A i j : ℝ) * d j
        · have hle := hi_star_min i (Finset.mem_filter.mpr ⟨hi, hpos⟩)
          have hmul : t * (∑ j, (A i j : ℝ) * d j) ≤ (b i : ℝ) - ∑ j, (A i j : ℝ) * x j :=
            (le_div_iff₀ hpos).mp hle
          linarith
        · have hle : ∑ j, (A i j : ℝ) * d j ≤ 0 := not_lt.mp hpos
          have := hx i hi
          nlinarith
      have hx'_obj : ∑ j, f j * x' j ≤ ∑ j, f j * x j := by
        have hfx' : ∑ j, f j * x' j = (∑ j, f j * x j) + t * (∑ j, f j * d j) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro j _; dsimp [x']; ring
        rw [hfx']; nlinarith
      have hsub_slack : (S.filter fun i => ∑ j, (A i j : ℝ) * x' j < b i) ⊂
          (S.filter fun i => ∑ j, (A i j : ℝ) * x j < b i) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun i hi => ?_, fun heq => ?_⟩
        · obtain ⟨hiS, hlt'⟩ := Finset.mem_filter.mp hi
          refine Finset.mem_filter.mpr ⟨hiS, lt_of_le_of_ne (hx i hiS) fun heq0 => ?_⟩
          have hd0 := hd_T i (Finset.mem_filter.mpr ⟨hiS, heq0⟩)
          rw [hAx' i, heq0, hd0, mul_zero, add_zero] at hlt'
          exact lt_irrefl _ hlt'
        · have hmem : i_star ∈ S.filter fun i => ∑ j, (A i j : ℝ) * x j < b i :=
            Finset.mem_filter.mpr ⟨hi_star_S, hi_star_slack⟩
          rw [← heq] at hmem
          have hlt' := (Finset.mem_filter.mp hmem).2
          rw [hAx' i_star] at hlt'
          have hcancel : t * (∑ j, (A i_star j : ℝ) * d j) = (b i_star : ℝ) - ∑ j, (A i_star j : ℝ) * x j :=
            div_mul_cancel₀ _ hAd_star_pos.ne'
          linarith
      have hcard' : (S.filter fun i => ∑ j, (A i j : ℝ) * x' j < b i).card ≤ n := by
        have hlt := Finset.card_lt_card hsub_slack
        omega
      obtain ⟨u, hu_feas, hu_obj, I, hI_mem, hI_det, hI_eq⟩ := ih x' hx'_feas hcard'
      exact ⟨u, hu_feas, hu_obj.trans hx'_obj, I, hI_mem, hI_det, hI_eq⟩

/-- Cramer denominator clearing for any basic feasible solution `A_I u = b_I`. -/
private lemma cramer_vertex_clear {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℤ) (b : Fin m → ℤ)
    (I : Fin k → Fin m) (u : Fin k → ℝ)
    (hu : ∀ a, ∑ j, (A (I a) j : ℝ) * u j = b (I a)) :
    ∀ j : Fin k, ∃ z : ℤ, ((A.submatrix I id).det : ℝ) * u j = z := by
  intro j
  let M : Matrix (Fin k) (Fin k) ℤ := A.submatrix I id
  let MR : Matrix (Fin k) (Fin k) ℝ := M.map (Int.castRingHom ℝ)
  have hMR_u : MR *ᵥ u = fun a => (b (I a) : ℝ) := by
    funext a; simpa [MR, M, Matrix.mulVec, dotProduct] using hu a
  have hadj : MR.adjugate * MR = MR.det • (1 : Matrix (Fin k) (Fin k) ℝ) := Matrix.adjugate_mul MR
  have h1 : (MR.adjugate *ᵥ (MR *ᵥ u)) j = MR.det * u j := by
    rw [Matrix.mulVec_mulVec, hadj, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
  have hadj_map : MR.adjugate = M.adjugate.map (Int.castRingHom ℝ) := by
    simpa [MR] using (RingHom.map_adjugate (Int.castRingHom ℝ) M).symm
  have hdet_map : MR.det = (M.det : ℝ) := by
    simpa [MR] using (RingHom.map_det (Int.castRingHom ℝ) M).symm
  refine ⟨∑ a : Fin k, M.adjugate j a * b (I a), ?_⟩
  rw [← hdet_map, ← h1, hMR_u, hadj_map]
  simp [Matrix.mulVec, dotProduct]

/-! ### Section 4: Veselov–Chirkov Theorem 1 (Full-Dimensional Bimodular Polytopes Have Integer Points) -/

private theorem bimodular_int_point : ∀ (k m : ℕ) (A : Matrix (Fin m) (Fin k) ℤ)
    (b : Fin m → ℤ) (S : Finset (Fin m)),
    (∀ I : Fin k → Fin m, (∀ a, I a ∈ S) → |(A.submatrix I id).det| ≤ 2) →
    (∀ (x d : Fin k → ℝ), d ≠ 0 → (∀ i ∈ S, ∑ j, (A i j : ℝ) * x j ≤ b i) →
      ∃ i ∈ S, 0 < ∑ j, (A i j : ℝ) * d j) →
    (∃ x₀ : Fin k → ℝ, ∀ i ∈ S, ∑ j, (A i j : ℝ) * x₀ j < b i) →
    ∃ z : Fin k → ℤ, ∀ i ∈ S, ∑ j, A i j * z j ≤ b i := by
  intro k
  induction k with
  | zero =>
    intro m A b S _ _ ⟨x₀, hx₀⟩
    refine ⟨finZeroElim, fun i hi => ?_⟩
    have hlt := hx₀ i hi
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hlt ⊢
    have h0 : (0 : ℤ) < b i := by exact_mod_cast hlt
    omega
  | succ k ih =>
    intro m A b S hbi hbdd ⟨x₀, hx₀⟩
    classical
    -- Step 1: Choose a minimal-cardinality subset `S' ⊆ S` defining the exact same polytope `P`
    have hex_S' : ∃ S' ⊆ S,
        (∀ x : Fin (k + 1) → ℝ, (∀ i ∈ S', ∑ j, (A i j : ℝ) * x j ≤ b i) →
          ∀ i ∈ S, ∑ j, (A i j : ℝ) * x j ≤ b i) ∧
        ∀ i₁ ∈ S', ∃ x₁ : Fin (k + 1) → ℝ,
          (∀ i ∈ S'.erase i₁, ∑ j, (A i j : ℝ) * x₁ j ≤ b i) ∧
          (b i₁ : ℝ) < ∑ j, (A i₁ j : ℝ) * x₁ j := by
      let Psub (T : Finset (Fin m)) : Prop :=
        T ⊆ S ∧ ∀ x : Fin (k + 1) → ℝ, (∀ i ∈ T, ∑ j, (A i j : ℝ) * x j ≤ b i) →
          ∀ i ∈ S, ∑ j, (A i j : ℝ) * x j ≤ b i
      have hex_n : ∃ n : ℕ, ∃ T, Psub T ∧ T.card = n :=
        ⟨S.card, S, ⟨Finset.Subset.rfl, fun _ h => h⟩, rfl⟩
      obtain ⟨S', hS'_sub, hS'_card⟩ := Nat.find_spec hex_n
      refine ⟨S', hS'_sub.1, hS'_sub.2, fun i₁ hi₁ => ?_⟩
      by_contra hred
      push Not at hred
      have hP_erase : Psub (S'.erase i₁) := by
        refine ⟨(Finset.erase_subset i₁ S').trans hS'_sub.1, fun x hx => ?_⟩
        apply hS'_sub.2 x
        intro i hi
        by_cases hie : i = i₁
        · subst hie; exact hred x hx
        · exact hx i (Finset.mem_erase.mpr ⟨hie, hi⟩)
      have hlt : (S'.erase i₁).card < S'.card := Finset.card_erase_lt_of_mem hi₁
      have hmin := Nat.find_min' hex_n ⟨S'.erase i₁, hP_erase, rfl⟩
      omega
    obtain ⟨S', hS'_sub, hS'_equiv, hS'_irred⟩ := hex_S'
    -- `S'` is nonempty (otherwise `d = Pi.single 0 1` violates `hbdd`)
    have hS'_ne : S'.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0_feas : ∀ i ∈ S, ∑ j, (A i j : ℝ) * (0 : Fin (k + 1) → ℝ) j ≤ b i :=
        hS'_equiv 0 (by simp [hemp])
      let e0 : Fin (k + 1) → ℝ := Pi.single 0 1
      obtain ⟨i, hi, hpos⟩ := hbdd 0 e0
        (fun h => by have := congrFun h 0; simp [e0] at this) h0_feas
      have hfeas_t : ∀ t : ℝ, ∀ j ∈ S, ∑ l, (A j l : ℝ) * (t • e0) l ≤ b j :=
        fun t => hS'_equiv _ (by simp [hemp])
      let t_big : ℝ := ((b i : ℝ) + 1) / (∑ l, (A i l : ℝ) * e0 l)
      have h1 := hfeas_t t_big i hi
      have h2 : ∑ l, (A i l : ℝ) * (t_big • e0) l = (b i : ℝ) + 1 := by
        simp only [Pi.smul_apply, smul_eq_mul]
        have : ∑ l, (A i l : ℝ) * (t_big * e0 l) = t_big * ∑ l, (A i l : ℝ) * e0 l := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro l _; ring
        rw [this]
        exact div_mul_cancel₀ _ hpos.ne'
      linarith
    obtain ⟨i₁, hi₁⟩ := hS'_ne
    obtain ⟨x₁, hx₁_rest, hx₁_gt⟩ := hS'_irred i₁ hi₁
    -- Step 2: Find strict relative interior point `p₁` on the facet `(A p₁)_{i₁} = b i₁`
    have hx₀_lt1 : ∑ j, (A i₁ j : ℝ) * x₀ j < b i₁ := hx₀ i₁ (hS'_sub hi₁)
    let denom : ℝ := (∑ j, (A i₁ j : ℝ) * x₁ j) - (∑ j, (A i₁ j : ℝ) * x₀ j)
    have hdenom_pos : 0 < denom := by dsimp [denom]; linarith
    let lam : ℝ := ((b i₁ : ℝ) - ∑ j, (A i₁ j : ℝ) * x₀ j) / denom
    have hlam_pos : 0 < lam := div_pos (by linarith) hdenom_pos
    have hlam_lt1 : lam < 1 := by
      rw [div_lt_one hdenom_pos]; dsimp [denom]; linarith
    let p₁ : Fin (k + 1) → ℝ := fun j => (1 - lam) * x₀ j + lam * x₁ j
    have hAp₁ : ∀ i, ∑ j, (A i j : ℝ) * p₁ j =
        (1 - lam) * (∑ j, (A i j : ℝ) * x₀ j) + lam * (∑ j, (A i j : ℝ) * x₁ j) := by
      intro i
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _; dsimp [p₁]; ring
    have hp₁_eq : ∑ j, (A i₁ j : ℝ) * p₁ j = b i₁ := by
      rw [hAp₁ i₁]
      have hmul : lam * denom = (b i₁ : ℝ) - ∑ j, (A i₁ j : ℝ) * x₀ j :=
        div_mul_cancel₀ _ hdenom_pos.ne'
      dsimp [denom] at hmul; linarith
    have hp₁_lt : ∀ i ∈ S'.erase i₁, ∑ j, (A i j : ℝ) * p₁ j < b i := by
      intro i hi
      rw [hAp₁ i]
      have hlt0 : ∑ j, (A i j : ℝ) * x₀ j < b i := hx₀ i (hS'_sub (Finset.mem_of_mem_erase hi))
      have hle1 : ∑ j, (A i j : ℝ) * x₁ j ≤ b i := hx₁_rest i hi
      nlinarith
    -- Step 3: Row `A i₁` is nonzero; apply `row_unimodular_reduce`!
    have ha1_ne : A i₁ ≠ 0 := by
      intro h0
      have h1 : ∑ j, (A i₁ j : ℝ) * x₀ j = 0 := by simp [h0]
      have h2 : ∑ j, (A i₁ j : ℝ) * x₁ j = 0 := by simp [h0]
      linarith
    obtain ⟨U, d, hU_det, hd_pos, hAU_row⟩ := row_unimodular_reduce (A i₁) ha1_ne
    have hU_unit : IsUnit U.det := Int.isUnit_iff.mpr (abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hU_det)
    let UR : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := U.map (Int.castRingHom ℝ)
    have hUR_det : |UR.det| = 1 := by
      have : UR.det = (U.det : ℝ) := by simpa [UR] using (RingHom.map_det (Int.castRingHom ℝ) U).symm
      rw [this]; exact_mod_cast hU_det
    have hUR_ne : UR.det ≠ 0 := fun h0 => by rw [h0, abs_zero] at hUR_det; norm_num at hUR_det
    have hUR_mul_inv : UR * UR⁻¹ = 1 := Matrix.mul_nonsing_inv UR (isUnit_iff_ne_zero.mpr hUR_ne)
    have hUR_inv_mul : UR⁻¹ * UR = 1 := Matrix.nonsing_inv_mul UR (isUnit_iff_ne_zero.mpr hUR_ne)
    -- Transformed system `A' := A * U`
    let A' : Matrix (Fin m) (Fin (k + 1)) ℤ := A * U
    have hA'_mulVec : ∀ (y : Fin (k + 1) → ℝ) (i : Fin m),
        ∑ j, (A' i j : ℝ) * y j = ∑ l, (A i l : ℝ) * (UR *ᵥ y) l := by
      intro y i
      have h1 : ∑ j, (A' i j : ℝ) * y j = ∑ j, (∑ l, (A i l : ℝ) * (U l j : ℝ)) * y j := by
        apply Finset.sum_congr rfl; intro j _; simp [A', Matrix.mul_apply]
      rw [h1]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro l _
      simp_rw [mul_assoc, ← Finset.mul_sum]
      simp [UR, Matrix.mulVec, dotProduct]
    have hA'_i1 : ∀ j : Fin (k + 1), A' i₁ j = if j = 0 then d else 0 := fun j => by
      simpa [A', Matrix.mul_apply] using hAU_row j
    have hA'_bi : ∀ I : Fin (k + 1) → Fin m, (∀ a, I a ∈ S') → |(A'.submatrix I id).det| ≤ 2 := by
      intro I hI
      have hsub : A'.submatrix I id = (A.submatrix I id) * U := by
        ext a b; simp [A', Matrix.mul_apply]
      rw [hsub, Matrix.det_mul, abs_mul, hU_det, mul_one]
      exact hbi I fun a => hS'_sub (hI a)
    have hA'_bdd : ∀ (y dir : Fin (k + 1) → ℝ), dir ≠ 0 →
        (∀ i ∈ S', ∑ j, (A' i j : ℝ) * y j ≤ b i) →
        ∃ i ∈ S', 0 < ∑ j, (A' i j : ℝ) * dir j := by
      intro y dir hdir hy
      have hUdir_ne : UR *ᵥ dir ≠ 0 := by
        intro h0; apply hdir
        have := congrArg (UR⁻¹ *ᵥ ·) h0
        rw [Matrix.mulVec_mulVec, hUR_inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact this
      have hx_feas : ∀ i ∈ S, ∑ l, (A i l : ℝ) * (UR *ᵥ y) l ≤ b i :=
        hS'_equiv _ fun i hi => by rw [← hA'_mulVec]; exact hy i hi
      obtain ⟨i, hiS, hpos⟩ := hbdd (UR *ᵥ y) (UR *ᵥ dir) hUdir_ne hx_feas
      -- If `∀ j ∈ S', (A' dir)_j ≤ 0`, then `y + t • dir` stays in `P'` for all `t ≥ 0`, contradicting `hbdd`!
      by_contra hall; push Not at hall
      let t_big : ℝ := ((b i : ℝ) + 1 - ∑ l, (A i l : ℝ) * (UR *ᵥ y) l) /
          (∑ l, (A i l : ℝ) * (UR *ᵥ dir) l)
      have ht_nn : 0 ≤ t_big := div_nonneg (by linarith [hx_feas i hiS]) hpos.le
      have hfeas_t : ∀ j ∈ S', ∑ l, (A j l : ℝ) * (UR *ᵥ (fun a => y a + t_big * dir a)) l ≤ b j := by
        intro j hj
        rw [← hA'_mulVec]
        have hsum : ∑ a, (A' j a : ℝ) * (y a + t_big * dir a) =
            (∑ a, (A' j a : ℝ) * y a) + t_big * (∑ a, (A' j a : ℝ) * dir a) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro a _; ring
        rw [hsum]
        have := hy j hj
        have := hall j hj
        nlinarith
      have hi_le := hS'_equiv _ hfeas_t i hiS
      have hlin : ∑ l, (A i l : ℝ) * (UR *ᵥ (fun a => y a + t_big * dir a)) l =
          (∑ l, (A i l : ℝ) * (UR *ᵥ y) l) + t_big * (∑ l, (A i l : ℝ) * (UR *ᵥ dir) l) := by
        have hvec : UR *ᵥ (fun a => y a + t_big * dir a) = (UR *ᵥ y) + t_big • (UR *ᵥ dir) := by
          change UR *ᵥ (y + t_big • dir) = _
          rw [Matrix.mulVec_add, Matrix.mulVec_smul]
        rw [hvec]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro l _; ring
      rw [hlin, div_mul_cancel₀ _ hpos.ne'] at hi_le
      linarith
    -- Define `Abar : Matrix (Fin m) (Fin k) ℤ` and `hcol : Fin m → ℤ`, `S'' := S'.erase i₁`
    let Abar : Matrix (Fin m) (Fin k) ℤ := Matrix.of fun i j => A' i j.succ
    let hcol : Fin m → ℤ := fun i => A' i 0
    let S'' : Finset (Fin m) := S'.erase i₁
    -- Key determinant identity: `d * |(Abar.submatrix J id).det| ≤ 2` for all `J` in `S''`
    have hAbar_det_le : ∀ J : Fin k → Fin m, (∀ a, J a ∈ S'') →
        d * |(Abar.submatrix J id).det| ≤ 2 := by
      intro J hJ
      let I : Fin (k + 1) → Fin m := Fin.cons i₁ J
      have hI_in : ∀ a, I a ∈ S' := fun a =>
        Fin.cases hi₁ (fun b => Finset.mem_of_mem_erase (hJ b)) a
      have hdet_eq : (A'.submatrix I id).det = d * (Abar.submatrix J id).det := by
        rw [Matrix.det_succ_row_zero]
        rw [Finset.sum_eq_single (0 : Fin (k + 1))]
        · simp only [Fin.val_zero, pow_zero, one_mul, Matrix.submatrix_apply, id, I, Fin.cons_zero,
            hA'_i1, if_true]
          rfl
        · intro j _ hj
          simp [I, hA'_i1, hj]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      have hle2 := hA'_bi I hI_in
      rw [hdet_eq, abs_mul, abs_of_pos hd_pos] at hle2
      exact hle2
    -- Slice boundedness helper: for any `c₀ : ℤ` with `d * c₀ ≤ b i₁`, `Abar` is bounded on `S''` with RHS `b - c₀ • hcol`
    have hAbar_bdd : ∀ (c₀ : ℤ), d * c₀ ≤ b i₁ →
        ∀ (ybar dbar : Fin k → ℝ), dbar ≠ 0 →
        (∀ i ∈ S'', ∑ j, (Abar i j : ℝ) * ybar j ≤ (b i - c₀ * hcol i : ℤ)) →
        ∃ i ∈ S'', 0 < ∑ j, (Abar i j : ℝ) * dbar j := by
      intro c₀ hc₀ ybar dbar hdbar hybar
      let y_full : Fin (k + 1) → ℝ := Fin.cons (c₀ : ℝ) ybar
      let d_full : Fin (k + 1) → ℝ := Fin.cons 0 dbar
      have hdf_ne : d_full ≠ 0 := by
        intro h0; apply hdbar; funext j; simpa [d_full] using congrFun h0 j.succ
      have hyf_feas : ∀ i ∈ S', ∑ j, (A' i j : ℝ) * y_full j ≤ b i := by
        intro i hi
        rw [Fin.sum_univ_succ]
        by_cases hie : i = i₁
        · subst hie
          simp only [hA'_i1, if_true, Fin.succ_ne_zero, if_false, Int.cast_zero, zero_mul,
            Finset.sum_const_zero, add_zero, y_full, Fin.cons_zero]
          exact_mod_cast hc₀
        · have hi'' : i ∈ S'' := Finset.mem_erase.mpr ⟨hie, hi⟩
          have h1 := hybar i hi''
          push_cast at h1
          have hsum : ∑ j : Fin k, (A' i j.succ : ℝ) * y_full j.succ = ∑ j : Fin k, (Abar i j : ℝ) * ybar j := by
            apply Finset.sum_congr rfl; intro j _; simp [Abar, y_full]
          rw [hsum]
          change (hcol i : ℝ) * (c₀ : ℝ) + ∑ j : Fin k, (Abar i j : ℝ) * ybar j ≤ (b i : ℝ)
          linarith
      obtain ⟨i, hiS', hpos⟩ := hA'_bdd y_full d_full hdf_ne hyf_feas
      have hne : i ≠ i₁ := by
        intro hie; subst hie
        rw [Fin.sum_univ_succ] at hpos
        simp [hA'_i1, d_full] at hpos
      refine ⟨i, Finset.mem_erase.mpr ⟨hne, hiS'⟩, ?_⟩
      rw [Fin.sum_univ_succ] at hpos
      simpa [Abar, d_full] using hpos
    -- Transformed interior point `y₀ := UR⁻¹ *ᵥ x₀` and facet interior point `q₁ := UR⁻¹ *ᵥ p₁`
    let y₀ : Fin (k + 1) → ℝ := UR⁻¹ *ᵥ x₀
    let q₁ : Fin (k + 1) → ℝ := UR⁻¹ *ᵥ p₁
    have hUy0 : UR *ᵥ y₀ = x₀ := by dsimp [y₀]; rw [Matrix.mulVec_mulVec, hUR_mul_inv, Matrix.one_mulVec]
    have hUq1 : UR *ᵥ q₁ = p₁ := by dsimp [q₁]; rw [Matrix.mulVec_mulVec, hUR_mul_inv, Matrix.one_mulVec]
    have hy0_lt : ∀ i ∈ S', ∑ j, (A' i j : ℝ) * y₀ j < b i := by
      intro i hi; rw [hA'_mulVec, hUy0]; exact hx₀ i (hS'_sub hi)
    have hq1_eq : (d : ℝ) * q₁ 0 = b i₁ := by
      have h := hp₁_eq
      rw [← hUq1, ← hA'_mulVec, Fin.sum_univ_succ] at h
      simpa [hA'_i1] using h
    have hq1_lt : ∀ i ∈ S'', ∑ j, (A' i j : ℝ) * q₁ j < b i := by
      intro i hi; rw [hA'_mulVec, hUq1]; exact hp₁_lt i hi
    -- Prove `d ≤ 2`: apply `push_to_vertex` on `Abar` or directly check `d * 1 ≤ 2`!
    have hd_le2 : d ≤ 2 := by
      -- For `k = 0`, `Abar` is `m × 0` with `det = 1`; for `k ≥ 1`, `push_to_vertex` on `(A', b, S')` isn't even needed:
      -- `q₁` has `A' q₁ ≤ b` on `S'`, and `Abar` is bounded on `S''` at `q₁ ∘ Fin.succ` (with real shift `q₁ 0`),
      -- OR simply apply `push_to_vertex` to `(A', b, S')` at `q₁` with `f = 0` — wait, `I` might not contain `i₁`!
      -- Instead, check directly: `∀ dbar ≠ 0`, `∃ i ∈ S''`, `(Abar dbar)_i > 0` (by `hA'_bdd` at `q₁` and `Fin.cons 0 dbar`!),
      -- so `∀ dbar, (∀ i ∈ S'', (Abar dbar)_i = 0) → dbar = 0`, so `exists_basis_rows Abar S''` gives `J` with `|(Abar_J).det| ≥ 1`!
      have hker_bar : ∀ dbar : Fin k → ℝ, (∀ i ∈ S'', ∑ j, (Abar i j : ℝ) * dbar j = 0) → dbar = 0 := by
        intro dbar hbar
        by_contra hne
        let d_full : Fin (k + 1) → ℝ := Fin.cons 0 dbar
        have hdf_ne : d_full ≠ 0 := fun h0 => hne (funext fun j => by simpa [d_full] using congrFun h0 j.succ)
        have hq1_feas : ∀ i ∈ S', ∑ j, (A' i j : ℝ) * q₁ j ≤ b i := fun i hi => by
          by_cases hie : i = i₁
          · subst hie; rw [Fin.sum_univ_succ]; simp [hA'_i1, hq1_eq]
          · exact (hq1_lt i (Finset.mem_erase.mpr ⟨hie, hi⟩)).le
        obtain ⟨i, hiS', hpos⟩ := hA'_bdd q₁ d_full hdf_ne hq1_feas
        have hne1 : i ≠ i₁ := by
          intro hie; subst hie; rw [Fin.sum_univ_succ] at hpos; simp [hA'_i1, d_full] at hpos
        have h0 := hbar i (Finset.mem_erase.mpr ⟨hne1, hiS'⟩)
        rw [Fin.sum_univ_succ] at hpos
        simp [Abar, d_full] at h0 hpos
        linarith
      obtain ⟨J, hJ_mem, hJ_det⟩ := exists_basis_rows Abar S'' hker_bar
      have hge1 : 1 ≤ |(Abar.submatrix J id).det| := by have := abs_pos.mpr hJ_det; omega
      have hle2 := hAbar_det_le J hJ_mem
      nlinarith
    -- Helper to lift an integer solution `(c₀, zbar)` in `y`-coords back to `z = U *ᵥ (Fin.cons c₀ zbar)` in `S`
    have hlift : ∀ (c₀ : ℤ) (zbar : Fin k → ℤ),
        d * c₀ ≤ b i₁ → (∀ i ∈ S'', ∑ j, Abar i j * zbar j ≤ b i - c₀ * hcol i) →
        ∃ z : Fin (k + 1) → ℤ, ∀ i ∈ S, ∑ j, A i j * z j ≤ b i := by
      intro c₀ zbar hc₀ hzbar
      let z_y : Fin (k + 1) → ℤ := Fin.cons c₀ zbar
      let z : Fin (k + 1) → ℤ := U *ᵥ z_y
      refine ⟨z, fun i hi => ?_⟩
      have hfeas_S' : ∀ i' ∈ S', ∑ j, (A i' j : ℝ) * (z j : ℝ) ≤ b i' := by
        intro i' hi'
        have hzR : ∀ j, (z j : ℝ) = (UR *ᵥ fun a => (z_y a : ℝ)) j := fun j => by
          simp [z, UR, Matrix.mulVec, dotProduct]
        simp_rw [hzR]
        rw [← hA'_mulVec, Fin.sum_univ_succ]
        by_cases hie : i' = i₁
        · subst hie
          simp only [hA'_i1, if_true, Fin.succ_ne_zero, if_false, Int.cast_zero, zero_mul,
            Finset.sum_const_zero, add_zero, z_y, Fin.cons_zero]
          exact_mod_cast hc₀
        · have hi'' : i' ∈ S'' := Finset.mem_erase.mpr ⟨hie, hi'⟩
          have h1 : ((∑ j, Abar i' j * zbar j : ℤ) : ℝ) ≤ ((b i' - c₀ * hcol i' : ℤ) : ℝ) := by
            exact_mod_cast hzbar i' hi''
          push_cast at h1
          have hsum : ∑ j : Fin k, (A' i' j.succ : ℝ) * (z_y j.succ : ℝ) =
              ∑ j : Fin k, (Abar i' j : ℝ) * (zbar j : ℝ) := by
            apply Finset.sum_congr rfl; intro j _; simp [Abar, z_y]
          rw [hsum, show z_y 0 = c₀ from rfl]
          dsimp only [hcol] at h1
          linarith
      have hreal := hS'_equiv (fun j => (z j : ℝ)) hfeas_S' i hi
      exact_mod_cast hreal
    -- Step 4: Case split on `d ∣ b i₁`!
    by_cases hdvd : d ∣ b i₁
    · -- Case (i): `b i₁ = d * c₀`; recurse on `k` with slice `y_0 = c₀` and interior point `q₁ ∘ Fin.succ`!
      obtain ⟨c₀, hc₀_eq⟩ := hdvd
      have hq1_0 : q₁ 0 = (c₀ : ℝ) := by
        have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
        have h1 : (d : ℝ) * q₁ 0 = (d : ℝ) * (c₀ : ℝ) := by rw [hq1_eq, hc₀_eq]; push_cast; ring
        exact mul_left_cancel₀ hdR h1
      have hAbar_bi : ∀ J : Fin k → Fin m, (∀ a, J a ∈ S'') → |(Abar.submatrix J id).det| ≤ 2 := by
        intro J hJ; have := hAbar_det_le J hJ; nlinarith
      have hAbar_int : ∃ ybar : Fin k → ℝ, ∀ i ∈ S'', ∑ j, (Abar i j : ℝ) * ybar j < (b i - c₀ * hcol i : ℤ) := by
        refine ⟨fun j => q₁ j.succ, fun i hi => ?_⟩
        have h1 := hq1_lt i hi
        rw [Fin.sum_univ_succ, hq1_0] at h1
        push_cast
        have hsum : ∑ j : Fin k, (Abar i j : ℝ) * q₁ j.succ = ∑ j : Fin k, (A' i j.succ : ℝ) * q₁ j.succ := rfl
        rw [hsum]; dsimp [hcol]; linarith
      obtain ⟨zbar, hzbar⟩ := ih m Abar (fun i => b i - c₀ * hcol i) S'' hAbar_bi
        (hAbar_bdd c₀ (by omega)) hAbar_int
      exact hlift c₀ zbar (by omega) hzbar
    · -- Case (ii): `d = 2` and `b i₁` is odd!
      have hd2 : d = 2 := by
        by_contra hne
        have hd1 : d = 1 := by omega
        exact hdvd (by rw [hd1]; exact one_dvd _)
      have hAbar_uni : ∀ J : Fin k → Fin m, (∀ a, J a ∈ S'') → |(Abar.submatrix J id).det| ≤ 1 := by
        intro J hJ; have := hAbar_det_le J hJ; rw [hd2] at this; omega
      let c₀ : ℤ := (b i₁ - 1) / 2
      have hc₀_2 : 2 * c₀ = b i₁ - 1 := by
        have hodd : ¬ 2 ∣ b i₁ := hd2 ▸ hdvd
        omega
      have hdc0_le : d * c₀ ≤ b i₁ := by rw [hd2]; omega
      -- Push from `y₀` along `f = Pi.single 0 1` to get vertex `v_star` with `2 * v_star 0 ≤ b i₁ - 1 = 2 * c₀`!
      obtain ⟨v_star, hv_feas, hv_obj, Iv, hIv_mem, hIv_det, hIv_eq⟩ :=
        push_to_vertex A' b S' (Pi.single 0 1) hA'_bdd y₀ (fun i hi => (hy0_lt i hi).le)
      have hv0_le_y0 : v_star 0 ≤ y₀ 0 := by
        simpa [Pi.single_apply] using hv_obj
      have hy0_lt_b : (2 : ℝ) * y₀ 0 < b i₁ := by
        have h := hy0_lt i₁ hi₁
        rw [Fin.sum_univ_succ] at h
        simpa [hA'_i1, hd2] using h
      have hv0_lt_b : (2 : ℝ) * v_star 0 < b i₁ := by linarith
      obtain ⟨zv, hzv⟩ := cramer_vertex_clear A' b Iv v_star hIv_eq 0
      have hv0_half : ∃ a : ℤ, (2 : ℝ) * v_star 0 = a := by
        have hle2 := abs_le.mp (hA'_bi Iv hIv_mem)
        have hcases : (A'.submatrix Iv id).det = 1 ∨ (A'.submatrix Iv id).det = -1 ∨
            (A'.submatrix Iv id).det = 2 ∨ (A'.submatrix Iv id).det = -2 := by omega
        rcases hcases with h1 | h1 | h1 | h1
        · exact ⟨2 * zv, by rw [h1] at hzv; push_cast at hzv ⊢; linarith⟩
        · exact ⟨-2 * zv, by rw [h1] at hzv; push_cast at hzv ⊢; linarith⟩
        · exact ⟨zv, by rw [h1] at hzv; push_cast at hzv ⊢; linarith⟩
        · exact ⟨-zv, by rw [h1] at hzv; push_cast at hzv ⊢; linarith⟩
      obtain ⟨av, hav⟩ := hv0_half
      have hav_le : av ≤ 2 * c₀ := by
        have hlt : (av : ℝ) < (b i₁ : ℝ) := by linarith
        have hltZ : av < b i₁ := by exact_mod_cast hlt
        omega
      have hv0_le_c0 : v_star 0 ≤ (c₀ : ℝ) := by
        have : (av : ℝ) ≤ (2 * c₀ : ℤ) := by exact_mod_cast hav_le
        push_cast at this; linarith
      have hc0_lt_q1 : (c₀ : ℝ) < q₁ 0 := by
        have h1 : (2 : ℝ) * q₁ 0 = b i₁ := by
          have := hq1_eq; rw [hd2] at this; norm_cast at this
        have h2 : (2 : ℝ) * (c₀ : ℝ) = (b i₁ : ℝ) - 1 := by exact_mod_cast hc₀_2
        linarith
      -- Convex combination `z_star` of `v_star` and `q₁` with `z_star 0 = c₀`!
      let μ : ℝ := ((c₀ : ℝ) - v_star 0) / (q₁ 0 - v_star 0)
      have hμ_nn : 0 ≤ μ := div_nonneg (by linarith) (by linarith)
      have hμ_le1 : μ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      let z_star : Fin (k + 1) → ℝ := fun j => (1 - μ) * v_star j + μ * q₁ j
      have hz_star_0 : z_star 0 = (c₀ : ℝ) := by
        dsimp [z_star]
        have hmul : μ * (q₁ 0 - v_star 0) = (c₀ : ℝ) - v_star 0 :=
          div_mul_cancel₀ _ (by linarith)
        linarith
      have hz_star_feas : ∀ i ∈ S'', ∑ j, (Abar i j : ℝ) * z_star j.succ ≤ (b i - c₀ * hcol i : ℤ) := by
        intro i hi
        have hiS' : i ∈ S' := Finset.mem_of_mem_erase hi
        have h1 := hv_feas i hiS'
        have h2 := (hq1_lt i hi).le
        have hcomb : ∑ j, (A' i j : ℝ) * z_star j ≤ b i := by
          have hlin : ∑ j, (A' i j : ℝ) * z_star j =
              (1 - μ) * (∑ j, (A' i j : ℝ) * v_star j) + μ * (∑ j, (A' i j : ℝ) * q₁ j) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro j _; dsimp [z_star]; ring
          rw [hlin]; nlinarith
        rw [Fin.sum_univ_succ, hz_star_0] at hcomb
        push_cast
        have hsum : ∑ j : Fin k, (Abar i j : ℝ) * z_star j.succ = ∑ j : Fin k, (A' i j.succ : ℝ) * z_star j.succ := rfl
        rw [hsum]; dsimp [hcol]; linarith
      -- Push to a vertex `ubar` of the UNIMODULAR slice `Abar ybar ≤ b - c₀ • hcol`!
      obtain ⟨ubar, hubar_feas, _, Ju, hJu_mem, hJu_det, hJu_eq⟩ :=
        push_to_vertex Abar (fun i => b i - c₀ * hcol i) S'' 0
          (hAbar_bdd c₀ hdc0_le) (fun j => z_star j.succ) hz_star_feas
      have hubar_int : ∀ j : Fin k, ∃ z : ℤ, ubar j = z := by
        intro j
        obtain ⟨zj, hzj⟩ := cramer_vertex_clear Abar (fun i => b i - c₀ * hcol i) Ju ubar hJu_eq j
        have hle1 := abs_le.mp (hAbar_uni Ju hJu_mem)
        have hcases : (Abar.submatrix Ju id).det = 1 ∨ (Abar.submatrix Ju id).det = -1 := by omega
        rcases hcases with h1 | h1
        · exact ⟨zj, by rw [h1] at hzj; push_cast at hzj; linarith⟩
        · exact ⟨-zj, by rw [h1] at hzj; push_cast at hzj ⊢; linarith⟩
      choose zbar hzbar_eq using hubar_int
      have hzbar_feas : ∀ i ∈ S'', ∑ j, Abar i j * zbar j ≤ b i - c₀ * hcol i := by
        intro i hi
        have h := hubar_feas i hi
        simp_rw [hzbar_eq] at h
        exact_mod_cast h
      exact hlift c₀ zbar hdc0_le hzbar_feas


/-! ### Section 5: Case 2 — Bimodular `[c; B]` (`|minor [c; B] f| ∈ {0, q, 2q}`) -/

/-- Multilinearity divisibility: if `d` divides every determinant formed by picking `p` columns
    from `M₁` together with fixed columns `C₀`, then `d` divides `det [M₁ * W | C₀]`. -/
private lemma det_dvd_mul_cols {n m p : ℕ} (hp : p ≤ n) (hm : 0 < m)
    (M₁ : Matrix (Fin n) (Fin m) ℤ) (W : Matrix (Fin m) (Fin p) ℤ)
    (C₀ : Matrix (Fin n) (Fin n) ℤ) (d : ℤ)
    (hdvd : ∀ f : Fin p → Fin m,
      d ∣ (Matrix.of fun i (j : Fin n) =>
        if h : j.val < p then M₁ i (f ⟨j.val, h⟩) else C₀ i j).det) :
    d ∣ (Matrix.of fun i (j : Fin n) =>
      if h : j.val < p then (M₁ * W) i ⟨j.val, h⟩ else C₀ i j).det := by
  classical
  have hdvd_sum_col : ∀ (Mbase : Matrix (Fin n) (Fin n) ℤ) (j₀ : Fin n)
      (s : Finset (Fin m)) (coeff : Fin m → ℤ) (col : Fin m → Fin n → ℤ),
      (∀ a ∈ s, d ∣ (Mbase.updateCol j₀ (col a)).det) →
      d ∣ (Mbase.updateCol j₀ (∑ a ∈ s, coeff a • col a)).det := by
    intro Mbase j₀ s coeff col hcol
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      rw [Matrix.det_eq_zero_of_column_eq_zero j₀ (fun i => by simp)]
      exact dvd_zero d
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Matrix.det_updateCol_add, Matrix.det_updateCol_smul]
      exact dvd_add (dvd_mul_of_dvd_right (hcol a (Finset.mem_insert_self a s)) _)
        (ih fun b hb => hcol b (Finset.mem_insert_of_mem hb))
  suffices h : ∀ (t : ℕ) (ht : t ≤ p) (f : Fin p → Fin m),
      d ∣ (Matrix.of fun i (j : Fin n) =>
        if h1 : j.val < t then (M₁ * W) i ⟨j.val, lt_of_lt_of_le h1 ht⟩
        else if h2 : j.val < p then M₁ i (f ⟨j.val, h2⟩)
        else C₀ i j).det by
    have hfin := h p le_rfl (fun _ => ⟨0, hm⟩)
    convert hfin using 2
    ext i j
    by_cases hj : j.val < p <;> simp [hj]
  intro t
  induction t with
  | zero =>
    intro ht f
    convert hdvd f using 2
    ext i j
    simp
  | succ t ih =>
    intro ht f
    let j₀ : Fin n := ⟨t, by omega⟩
    let Mbase : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i (j : Fin n) =>
      if h1 : j.val < t then (M₁ * W) i ⟨j.val, by omega⟩
      else if h2 : j.val < p then M₁ i (f ⟨j.val, h2⟩)
      else C₀ i j
    have hupd : (Matrix.of fun i (j : Fin n) =>
        if h1 : j.val < t + 1 then (M₁ * W) i ⟨j.val, lt_of_lt_of_le h1 ht⟩
        else if h2 : j.val < p then M₁ i (f ⟨j.val, h2⟩)
        else C₀ i j) =
        Mbase.updateCol j₀ (∑ a : Fin m, W a ⟨t, by omega⟩ • fun i => M₁ i a) := by
      ext i j
      by_cases hjj : j = j₀
      · subst hjj
        simp only [Matrix.of_apply, j₀, lt_add_iff_pos_right, zero_lt_one, dite_true,
          Matrix.updateCol_self, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply]
        apply Finset.sum_congr rfl; intro a _; ring
      · have hjne : j.val ≠ t := fun heq => hjj (Fin.ext heq)
        rw [Matrix.updateCol_ne hjj]
        by_cases hlt : j.val < t
        · have hlt1 : j.val < t + 1 := by omega
          simp only [Matrix.of_apply, Mbase, dif_pos hlt1, dif_pos hlt]
        · have hlt1 : ¬ j.val < t + 1 := by omega
          simp only [Matrix.of_apply, Mbase, dif_neg hlt1, dif_neg hlt]
    rw [hupd]
    apply hdvd_sum_col Mbase j₀ Finset.univ (fun a => W a ⟨t, by omega⟩) (fun a i => M₁ i a)
    intro a _
    have hstep := ih (by omega) (Function.update f ⟨t, by omega⟩ a)
    convert hstep using 2
    ext i j
    by_cases hjj : j = j₀
    · subst hjj
      have hltp : t < p := by omega
      simp [Mbase, j₀, hltp]
    · have hjne : j.val ≠ t := fun heq => hjj (Fin.ext heq)
      rw [Matrix.updateCol_ne hjj]
      by_cases hlt : j.val < t
      · simp [Mbase, hlt]
      · by_cases h2 : j.val < p
        · have hidx_ne : (⟨j.val, h2⟩ : Fin p) ≠ ⟨t, by omega⟩ := fun h => hjne (congrArg (fun z : Fin p => z.val) h)
          simp [Mbase, hlt, h2, hidx_ne]
        · simp [Mbase, hlt, h2]

/-- Unimodular bounded nonempty polytope `{t | ∀ i ∈ S, (A t)_i ≤ b i}` has an integer point. -/
private lemma unimodular_int_point {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℤ)
    (b : Fin m → ℤ) (S : Finset (Fin m))
    (huni : ∀ I : Fin k → Fin m, (∀ a, I a ∈ S) → |(A.submatrix I id).det| ≤ 1)
    (hbdd : ∀ (x d : Fin k → ℝ), d ≠ 0 → (∀ i ∈ S, ∑ j, (A i j : ℝ) * x j ≤ b i) →
      ∃ i ∈ S, 0 < ∑ j, (A i j : ℝ) * d j)
    (x₀ : Fin k → ℝ) (hx₀ : ∀ i ∈ S, ∑ j, (A i j : ℝ) * x₀ j ≤ b i) :
    ∃ z : Fin k → ℤ, ∀ i ∈ S, ∑ j, A i j * z j ≤ b i := by
  obtain ⟨u, hu_feas, _, I, hI_mem, hI_det, hI_eq⟩ := push_to_vertex A b S 0 hbdd x₀ hx₀
  have hu_int : ∀ j : Fin k, ∃ z : ℤ, u j = z := by
    intro j
    obtain ⟨zj, hzj⟩ := cramer_vertex_clear A b I u hI_eq j
    have hle1 := abs_le.mp (huni I hI_mem)
    have hcases : (A.submatrix I id).det = 1 ∨ (A.submatrix I id).det = -1 := by omega
    rcases hcases with h1 | h1
    · exact ⟨zj, by rw [h1] at hzj; push_cast at hzj; linarith⟩
    · exact ⟨-zj, by rw [h1] at hzj; push_cast at hzj ⊢; linarith⟩
  choose z hz using hu_int
  refine ⟨z, fun i hi => ?_⟩
  have h := hu_feas i hi
  simp_rw [hz] at h
  exact_mod_cast h

/-- Stacking `[A; -A]` preserves `|k × k minor| ≤ bound`. -/
private lemma stack_neg_minor_le {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℤ) (bound : ℤ)
    (hA : ∀ I : Fin k → Fin m, |(A.submatrix I id).det| ≤ bound) :
    let A2 : Matrix (Fin (m + m)) (Fin k) ℤ := Matrix.of fun i j =>
      if h : i.val < m then A ⟨i.val, h⟩ j else -A ⟨i.val - m, by omega⟩ j
    ∀ I : Fin k → Fin (m + m), |(A2.submatrix I id).det| ≤ bound := by
  intro A2 I
  let J : Fin k → Fin m := fun a => if h : (I a).val < m then ⟨(I a).val, h⟩ else ⟨(I a).val - m, by omega⟩
  let σ : Fin k → ℤ := fun a => if (I a).val < m then 1 else -1
  have hfac : A2.submatrix I id = Matrix.diagonal σ * (A.submatrix J id) := by
    ext a b
    rw [Matrix.diagonal_mul]
    by_cases h : (I a).val < m <;> simp [A2, J, σ, h]
  rw [hfac, Matrix.det_mul, Matrix.det_diagonal, abs_mul]
  have hprod : |∏ a : Fin k, σ a| = 1 := by
    rw [Finset.abs_prod]
    apply Finset.prod_eq_one
    intro a _; dsimp [σ]; split_ifs <;> norm_num
  rw [hprod, one_mul]
  exact hA J

/-- Gale-duality block-determinant identity for the PID splitting `U = [A | W]` of `ker_ℤ(MS)`. -/
private lemma case2_gale_pair {r s m r' k : ℕ} (hr'_le : r' ≤ r) (hk_eq : k = m - (r' + 1))
    (hr'1_le_m : r' + 1 ≤ m)
    (M : Matrix (Fin (r + 1)) (Fin s) ℤ) (emb : Fin m → Fin s) (e_out : Fin (r - r') → Fin s)
    (U : Matrix (Fin m) (Fin m) ℤ) (hU_det : |U.det| = 1)
    (hU_colK : ∀ (j : Fin m), j.val < k → ∀ i : Fin (r + 1), ∑ a : Fin m, M i (emb a) * U a j = 0)
    (I : Fin k → Fin m) (fS : Fin (r' + 1) → Fin m)
    (hI_inj : Function.Injective I) (hfS_inj : Function.Injective fS)
    (hdisj : Disjoint (Finset.univ.image I) (Finset.univ.image fS)) :
    let MS : Matrix (Fin (r + 1)) (Fin m) ℤ := M.submatrix id emb
    let A : Matrix (Fin m) (Fin k) ℤ := Matrix.of fun a j => U a ⟨j.val, by omega⟩
    let W : Matrix (Fin m) (Fin (r' + 1)) ℤ := Matrix.of fun a j => U a ⟨k + j.val, by omega⟩
    let C : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ := Matrix.of fun i j =>
      if h : j.val < r' + 1 then (MS * W) i ⟨j.val, h⟩ else M i (e_out ⟨j.val - (r' + 1), by omega⟩)
    let combine : Fin (r + 1) → Fin s := fun l =>
      if h : l.val < r' + 1 then emb (fS ⟨l.val, h⟩) else e_out ⟨l.val - (r' + 1), by omega⟩
    |C.det| * |(A.submatrix I id).det| = |minor M combine| := by
  classical
  intro MS A W C combine
  have hIF_inj : Function.Injective (Sum.elim I fS) := by
    intro x₁ x₂ heq
    cases x₁ with
    | inl a₁ =>
      cases x₂ with
      | inl a₂ => exact congrArg Sum.inl (hI_inj heq)
      | inr b₂ =>
        exfalso
        have h1 : I a₁ ∈ Finset.univ.image I := Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have h2 : I a₁ ∈ Finset.univ.image fS := by
          rw [show I a₁ = fS b₂ from heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        exact Finset.disjoint_left.mp hdisj h1 h2
    | inr b₁ =>
      cases x₂ with
      | inl a₂ =>
        exfalso
        have h1 : I a₂ ∈ Finset.univ.image I := Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have h2 : I a₂ ∈ Finset.univ.image fS := by
          rw [show I a₂ = fS b₁ from heq.symm]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        exact Finset.disjoint_left.mp hdisj h1 h2
      | inr b₂ => exact congrArg Sum.inr (hfS_inj heq)
  have hcard_eq : Fintype.card (Fin k ⊕ Fin (r' + 1)) = Fintype.card (Fin m) := by simp; omega
  let e_IF : Fin k ⊕ Fin (r' + 1) ≃ Fin m :=
    Equiv.ofBijective (Sum.elim I fS) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hIF_inj, hcard_eq⟩)
  let e_mid : Fin (r + 1) ⊕ Fin k ≃ Fin m ⊕ Fin (r - r') :=
    { toFun := fun x => match x with
        | Sum.inl l => if h : l.val < r' + 1 then Sum.inl ⟨k + l.val, by omega⟩ else Sum.inr ⟨l.val - (r' + 1), by omega⟩
        | Sum.inr a => Sum.inl ⟨a.val, by omega⟩
      invFun := fun y => match y with
        | Sum.inl j => if h : j.val < k then Sum.inr ⟨j.val, h⟩ else Sum.inl ⟨j.val - k, by omega⟩
        | Sum.inr b => Sum.inl ⟨(r' + 1) + b.val, by omega⟩
      left_inv := fun x => by
        cases x with
        | inl l =>
          by_cases h : l.val < r' + 1
          · have hnot : ¬ k + l.val < k := by omega
            simp only [dif_pos h, dif_neg hnot]
            exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
          · simp only [dif_neg h]
            exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
        | inr a => simp [a.isLt]
      right_inv := fun y => by
        cases y with
        | inl j =>
          by_cases h : j.val < k
          · simp [h]
          · have hlt : j.val - k < r' + 1 := by omega
            simp only [dif_neg h, dif_pos hlt]
            exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
        | inr b =>
          have hnot : ¬ (r' + 1) + b.val < r' + 1 := by omega
          simp only [dif_neg hnot]
          exact congrArg Sum.inr (Fin.ext (by dsimp; omega)) }
  let L : Matrix (Fin (r + 1) ⊕ Fin k) (Fin m ⊕ Fin (r - r')) ℤ :=
    Matrix.fromBlocks MS (M.submatrix id e_out)
      (Matrix.of fun a j => if I a = j then 1 else 0) 0
  let R_raw : Matrix (Fin m ⊕ Fin (r - r')) (Fin m ⊕ Fin (r - r')) ℤ := Matrix.fromBlocks U 0 0 1
  let R : Matrix (Fin m ⊕ Fin (r - r')) (Fin (r + 1) ⊕ Fin k) ℤ := R_raw.submatrix id e_mid
  have hLR : L * R = Matrix.fromBlocks C 0 (Matrix.of fun a l =>
      if h : l.val < r' + 1 then W (I a) ⟨l.val, h⟩ else 0) (A.submatrix I id) := by
    ext row col
    cases row with
    | inl i =>
      cases col with
      | inl l =>
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, L, R, R_raw, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.submatrix_apply, id]
        by_cases hl : l.val < r' + 1
        · simp only [e_mid, Equiv.coe_fn_mk, dif_pos hl, Matrix.fromBlocks_apply₁₁,
            Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
            C, Matrix.of_apply, Matrix.mul_apply, W]
        · simp only [e_mid, Equiv.coe_fn_mk, dif_neg hl, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add,
            C, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one]
          simp
      | inr b =>
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, L, R, R_raw, e_mid, Equiv.coe_fn_mk,
          Matrix.submatrix_apply, id, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
        exact hU_colK ⟨b.val, by omega⟩ b.isLt i
    | inr a =>
      cases col with
      | inl l =>
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, L, R, R_raw, Matrix.submatrix_apply, id,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
          Finset.sum_const_zero, add_zero, Matrix.of_apply]
        by_cases hl : l.val < r' + 1
        · simp only [e_mid, Equiv.coe_fn_mk, dif_pos hl, Matrix.fromBlocks_apply₁₁,
            ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, W,
            Matrix.of_apply]
        · simp only [e_mid, Equiv.coe_fn_mk, dif_neg hl, Matrix.fromBlocks_apply₁₂,
            Matrix.zero_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
            ↓reduceIte]
      | inr b =>
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, L, R, R_raw, e_mid, Equiv.coe_fn_mk,
          Matrix.submatrix_apply, id, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
          Matrix.of_apply, A]
        simp
  have hdet1 : |(L * R).det| = |C.det| * |(A.submatrix I id).det| := by
    rw [hLR, Matrix.det_fromBlocks_zero₁₂, abs_mul]
  let L_sq : Matrix (Fin (r + 1) ⊕ Fin k) (Fin (r + 1) ⊕ Fin k) ℤ := L.submatrix id e_mid
  let R_sq : Matrix (Fin (r + 1) ⊕ Fin k) (Fin (r + 1) ⊕ Fin k) ℤ := R_raw.submatrix e_mid e_mid
  have hmul_sq : L * R = L_sq * R_sq := by
    ext x y
    simp only [Matrix.mul_apply, L_sq, R_sq, R, Matrix.submatrix_apply, id]
    exact (Equiv.sum_comp e_mid (fun z => L x z * R_raw z (e_mid y))).symm
  have hdet_Rsq : |R_sq.det| = 1 := by
    rw [show R_sq.det = R_raw.det from Matrix.det_submatrix_equiv_self e_mid R_raw,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
    exact hU_det
  let e_IF_full : Fin (r + 1) ⊕ Fin k ≃ Fin m ⊕ Fin (r - r') :=
    { toFun := fun x => match x with
        | Sum.inl l => if h : l.val < r' + 1 then Sum.inl (fS ⟨l.val, h⟩) else Sum.inr ⟨l.val - (r' + 1), by omega⟩
        | Sum.inr a => Sum.inl (I a)
      invFun := fun y => match y with
        | Sum.inl j => match e_IF.symm j with
          | Sum.inl a => Sum.inr a
          | Sum.inr b => Sum.inl ⟨b.val, by omega⟩
        | Sum.inr b => Sum.inl ⟨(r' + 1) + b.val, by omega⟩
      left_inv := fun x => by
        cases x with
        | inl l =>
          by_cases h : l.val < r' + 1
          · simp only [dif_pos h]
            have he : e_IF.symm (fS ⟨l.val, h⟩) = Sum.inr ⟨l.val, h⟩ := by
              apply e_IF.injective; simp [e_IF]
            rw [he]
          · simp only [dif_neg h]
            exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
        | inr a =>
          have he : e_IF.symm (I a) = Sum.inl a := by apply e_IF.injective; simp [e_IF]
          simp [he]
      right_inv := fun y => by
        cases y with
        | inl j =>
          cases he : e_IF.symm j with
          | inl a =>
            have hj : I a = j := by have := e_IF.apply_symm_apply j; rw [he] at this; simpa [e_IF] using this
            simp only [he, hj]
          | inr b =>
            have hj : fS b = j := by have := e_IF.apply_symm_apply j; rw [he] at this; simpa [e_IF] using this
            simp only [he, dif_pos b.isLt, Fin.eta, hj]
        | inr b =>
          have hnot : ¬ (r' + 1) + b.val < r' + 1 := by omega
          simp only [dif_neg hnot]
          exact congrArg Sum.inr (Fin.ext (by dsimp; omega)) }
  let σ_col : Equiv.Perm (Fin (r + 1) ⊕ Fin k) := e_IF_full.trans e_mid.symm
  have hL_perm : L_sq.submatrix id σ_col =
      Matrix.fromBlocks (M.submatrix id combine) (M.submatrix id (emb ∘ I)) 0 1 := by
    ext row col
    have he_eq : e_mid (σ_col col) = e_IF_full col := e_mid.apply_symm_apply (e_IF_full col)
    simp only [L_sq, Matrix.submatrix_apply, id, he_eq]
    cases row with
    | inl i =>
      cases col with
      | inl l =>
        by_cases hl : l.val < r' + 1
        · simp only [L, e_IF_full, Equiv.coe_fn_mk, dif_pos hl, Matrix.fromBlocks_apply₁₁,
            combine, MS, Matrix.submatrix_apply, id]
        · simp only [L, e_IF_full, Equiv.coe_fn_mk, dif_neg hl, Matrix.fromBlocks_apply₁₁,
            Matrix.fromBlocks_apply₁₂, combine, Matrix.submatrix_apply, id]
      | inr a =>
        simp only [L, e_IF_full, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          MS, Matrix.submatrix_apply, id, Function.comp_apply]
    | inr a =>
      cases col with
      | inl l =>
        by_cases hl : l.val < r' + 1
        · simp only [L, e_IF_full, Equiv.coe_fn_mk, dif_pos hl, Matrix.fromBlocks_apply₂₁,
            Matrix.of_apply, Matrix.zero_apply, ite_eq_right_iff]
          intro heq
          exfalso
          have h1 : I a ∈ Finset.univ.image I := Finset.mem_image_of_mem _ (Finset.mem_univ _)
          have h2 : I a ∈ Finset.univ.image fS := by
            rw [heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          exact Finset.disjoint_left.mp hdisj h1 h2
        · simp only [L, e_IF_full, Equiv.coe_fn_mk, dif_neg hl, Matrix.fromBlocks_apply₂₂,
            Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      | inr b =>
        simp only [L, e_IF_full, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.of_apply, hI_inj.eq_iff, Matrix.one_apply]
  have hdet_Lsq : |L_sq.det| = |minor M combine| := by
    have h1 : |(L_sq.submatrix id σ_col).det| = |L_sq.det| := by
      rw [Matrix.det_permute', abs_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ_col) with h | h <;> simp [h]
    rw [← h1, hL_perm, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    rfl
  rw [← hdet1, hmul_sq, Matrix.det_mul, abs_mul, hdet_Lsq, hdet_Rsq, mul_one]

/-- Cramer construction of `z₀ ∈ ℤ^m` solving `MS *ᵥ z₀ = (t, 0, ..., 0)` when `|minor M (combine fS)| = t`. -/
private lemma case2_cramer_z0 {r s m r' : ℕ} (hr'_le : r' ≤ r)
    (B : Matrix (Fin r) (Fin s) ℤ) (c : Fin s → ℤ)
    (S : Finset (Fin s)) (emb : Fin m → Fin s) (hemb_mem : ∀ a, emb a ∈ S) (hemb_inj : Function.Injective emb)
    (e_out : Fin (r - r') → Fin s)
    (hB_dep : ∀ f : Fin r → Fin s, r' < (Finset.univ.image f ∩ S).card → minor B f = 0)
    (fS : Fin (r' + 1) → Fin m) (t : ℤ) (ht : 0 < t)
    (hdet_t : |minor (augment c B) (fun l =>
      if h : l.val < r' + 1 then emb (fS ⟨l.val, h⟩) else e_out ⟨l.val - (r' + 1), by omega⟩)| = t) :
    ∃ z₀ : Fin m → ℤ, (∑ a : Fin m, c (emb a) * z₀ a = t) ∧
      (∀ i : Fin r, ∑ a : Fin m, B i (emb a) * z₀ a = 0) := by
  classical
  let M : Matrix (Fin (r + 1)) (Fin s) ℤ := augment c B
  let MS : Matrix (Fin (r + 1)) (Fin m) ℤ := M.submatrix id emb
  let comb : Fin (r + 1) → Fin s := fun l =>
    if h : l.val < r' + 1 then emb (fS ⟨l.val, h⟩) else e_out ⟨l.val - (r' + 1), by omega⟩
  have hfS_nz : minor M comb ≠ 0 := fun h0 => by rw [h0, abs_zero] at hdet_t; omega
  have hfS_inj : Function.Injective fS := fun a₁ a₂ h => by
    have hci := minor_inj hfS_nz
    have h1 : comb ⟨a₁.val, by omega⟩ = comb ⟨a₂.val, by omega⟩ := by
      simp only [comb, dif_pos a₁.isLt, dif_pos a₂.isLt, h]
    exact Fin.ext (congrArg (fun z : Fin (r + 1) => z.val) (hci h1))
  let Mf : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ := M.submatrix id comb
  have hMf_det : Mf.det = minor M comb := rfl
  let sgn : ℤ := if minor M comb = t then 1 else -1
  have hdet_t' : |minor M comb| = t := hdet_t
  have hsgn_mul : sgn * Mf.det = t := by
    dsimp [sgn]; rw [hMf_det]
    rcases abs_eq ht.le |>.mp hdet_t' with h | h
    · simp [h]
    · have hne : minor M comb ≠ t := by omega
      rw [if_neg hne, h]; ring
  let e0 : Fin (r + 1) → ℤ := Pi.single 0 1
  let y : Fin (r + 1) → ℤ := fun l => sgn * (Mf.adjugate *ᵥ e0) l
  have hy_out0 : ∀ l : Fin (r + 1), r' + 1 ≤ l.val → y l = 0 := by
    intro l hl
    dsimp [y]
    suffices h0 : (Mf.adjugate *ᵥ e0) l = 0 by rw [h0, mul_zero]
    rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply]
    rw [Matrix.det_succ_column _ l]
    rw [Finset.sum_eq_single (0 : Fin (r + 1))]
    · simp only [Matrix.updateCol_self, e0, Pi.single_eq_same, mul_one]
      have hsub : (Mf.updateCol l e0).submatrix (0 : Fin (r + 1)).succAbove l.succAbove =
          B.submatrix id (comb ∘ l.succAbove) := by
        ext a b
        have hne_l : l.succAbove b ≠ l := Fin.succAbove_ne l b
        simp [Mf, hne_l, M, augment]
      rw [hsub]
      have hB0 : minor B (comb ∘ l.succAbove) = 0 := by
        apply hB_dep
        have hss : Finset.univ.image (emb ∘ fS) ⊆ Finset.univ.image (comb ∘ l.succAbove) ∩ S := by
          intro x hx
          obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
          have hne_l : (⟨b.val, by omega⟩ : Fin (r + 1)) ≠ l := fun h => by
            have := congrArg (fun z : Fin (r + 1) => z.val) h; dsimp at this; omega
          obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne_l
          refine Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩, hemb_mem _⟩
          simp only [Function.comp_apply, hj, comb, dif_pos b.isLt]
        have hcard : (Finset.univ.image (emb ∘ fS)).card = r' + 1 := by
          rw [Finset.card_image_of_injective _ (hemb_inj.comp hfS_inj), Finset.card_fin]
        have hle := Finset.card_le_card hss
        omega
      rw [show (B.submatrix id (comb ∘ l.succAbove)).det = minor B (comb ∘ l.succAbove) from rfl, hB0, mul_zero]
    · intro i _ hi
      simp [Matrix.updateCol_self, e0, Pi.single_eq_of_ne hi]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  let z₀ : Fin m → ℤ := fun a =>
    if ha : a ∈ Finset.univ.image fS then
      y ⟨(Finset.mem_image.mp ha).choose.val, by omega⟩
    else 0
  have hMS_z0 : ∀ i : Fin (r + 1), ∑ a : Fin m, MS i a * z₀ a = if i = 0 then t else 0 := by
    intro i
    have hMf_y : ∑ l : Fin (r + 1), Mf i l * y l = if i = 0 then t else 0 := by
      have hmul := congrFun (congrArg (· *ᵥ e0) (Matrix.mul_adjugate Mf)) i
      rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at hmul
      have h1 : (Mf *ᵥ y) i = sgn * (Mf *ᵥ (Mf.adjugate *ᵥ e0)) i := by
        change (Mf *ᵥ (sgn • (Mf.adjugate *ᵥ e0))) i = _
        rw [Matrix.mulVec_smul]; rfl
      rw [hmul] at h1
      have h2 : sgn * (Mf.det * e0 i) = if i = 0 then t else 0 := by
        by_cases hi : i = 0
        · subst hi; simp [e0, hsgn_mul]
        · simp [e0, hi]
      simpa [Matrix.mulVec, dotProduct, h2] using h1
    rw [← hMf_y]
    have hsupp : ∑ a : Fin m, MS i a * z₀ a = ∑ a ∈ Finset.univ.image fS, MS i a * z₀ a := by
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ ha; simp only [z₀, dif_neg ha, mul_zero]
    rw [hsupp, Finset.sum_image (f := fun a => MS i a * z₀ a) (fun a₁ _ a₂ _ h => hfS_inj h)]
    have hfilt : ∑ l : Fin (r + 1), Mf i l * y l =
        ∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => l.val < r' + 1), Mf i l * y l := by
      symm; apply Finset.sum_subset (Finset.filter_subset _ _)
      intro l _ hl
      have hge : r' + 1 ≤ l.val := not_lt.mp fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)
      rw [hy_out0 l hge, mul_zero]
    rw [hfilt]
    refine Finset.sum_nbij (fun idx : Fin (r' + 1) => (⟨idx.val, by omega⟩ : Fin (r + 1)))
      (fun idx _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, idx.isLt⟩)
      (fun a₁ _ a₂ _ h => Fin.ext (congrArg (fun z : Fin (r + 1) => z.val) h))
      (fun l hl => ⟨⟨l.val, (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2⟩,
        Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩) ?_
    intro idx _
    have hmem : fS idx ∈ Finset.univ.image fS := Finset.mem_image_of_mem _ (Finset.mem_univ idx)
    have hch : (Finset.mem_image.mp hmem).choose = idx :=
      hfS_inj (Finset.mem_image.mp hmem).choose_spec.2
    simp only [z₀, dif_pos hmem, hch, Mf, MS, comb, dif_pos idx.isLt, Matrix.submatrix_apply, id]
  refine ⟨z₀, ?_, fun i => ?_⟩
  · simpa [MS, M, augment] using hMS_z0 0
  · simpa [MS, M, augment] using hMS_z0 i.succ

/-- Complete proof of Case 2 (`[c; B]` bimodular `{0, ±q, ±2q}`). -/
private theorem case2_bimodular_M {r s g D : ℕ}
    (B : Matrix (Fin r) (Fin s) ℤ) (c : Fin s → ℤ) (v : Fin s → ℝ)
    (hle : g ≤ D) (hr : ∃ e, minor B e ≠ 0)
    (hb : ∀ e, (g : ℤ) * |minor B e| ≤ D)
    (hc : ∀ f, |minor (augment c B) f| ≤ (D : ℤ))
    (hv_nn : ∀ j, 0 ≤ v j)
    (hv : ∀ i, ∑ j, (B i j : ℝ) * v j = 0)
    (hi : ∀ d : Fin s → ℝ, (∀ i, ∑ j, (B i j : ℝ) * d j = 0) →
      (∀ j, (∃ a : ℤ, v j = a) → d j = 0) → d = 0)
    (ha : ∀ x : Fin s → ℤ, (∀ i, ∑ j, B i j * x j = 0) →
      (∀ j, 0 ≤ x j ∧ x j ≤ ⌈v j⌉) → x = 0)
    {q : ℤ} (hq : 0 < q)
    (hbi : ∀ f, |minor (augment c B) f| = 0 ∨ |minor (augment c B) f| = q ∨
      |minor (augment c B) f| = 2 * q) :
    (∑ j, (c j : ℝ) * v j) ≤ (D : ℝ) - g := by
  classical
  let M : Matrix (Fin (r + 1)) (Fin s) ℤ := augment c B
  by_cases hcv_le0 : ∑ j, (c j : ℝ) * v j ≤ 0
  · have hgd : (g : ℝ) ≤ D := by exact_mod_cast hle
    linarith only [hcv_le0, hgd]
  have hcv_pos : 0 < ∑ j, (c j : ℝ) * v j := not_le.mp hcv_le0
  have hv_nz : v ≠ 0 := by intro h0; simp [h0] at hcv_pos
  -- Step 1: Restrict to the positive support `S = {j | 0 < v j}`
  let S : Finset (Fin s) := Finset.univ.filter fun j => 0 < v j
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hv_nz; funext j
    have hnot : j ∉ S := by rw [hemp]; exact Finset.notMem_empty j
    have : ¬ 0 < v j := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
    exact le_antisymm (not_lt.mp this) (hv_nn j)
  have hv_zero_out : ∀ j, j ∉ S → v j = 0 := fun j hj => by
    have : ¬ 0 < v j := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
    exact le_antisymm (not_lt.mp this) (hv_nn j)
  let m : ℕ := S.card
  have hm_pos : 0 < m := Finset.card_pos.mpr hS_ne
  let ι : Fin m ≃ S := S.equivFin.symm
  let emb : Fin m → Fin s := fun a => (ι a).1
  have hemb_mem : ∀ a : Fin m, emb a ∈ S := fun a => (ι a).2
  have hemb_inj : Function.Injective emb := fun a₁ a₂ h => ι.injective (Subtype.ext h)
  let vS : Fin m → ℝ := fun a => v (emb a)
  have hvS_pos : ∀ a : Fin m, 0 < vS a := fun a => (Finset.mem_filter.mp (hemb_mem a)).2
  let MS : Matrix (Fin (r + 1)) (Fin m) ℤ := M.submatrix id emb
  let extZ (x : Fin m → ℤ) : Fin s → ℤ := fun j => if hj : j ∈ S then x (ι.symm ⟨j, hj⟩) else 0
  have hextZ_sum : ∀ (row : Fin s → ℤ) (x : Fin m → ℤ),
      ∑ j : Fin s, row j * extZ x j = ∑ a : Fin m, row (emb a) * x a := by
    intro row x
    have hsub : ∑ j : Fin s, row j * extZ x j = ∑ j ∈ S, row j * extZ x j := by
      symm; apply Finset.sum_subset (Finset.subset_univ S)
      intro j _ hj; simp [extZ, hj]
    rw [hsub]; symm
    refine Finset.sum_nbij emb (fun a _ => hemb_mem a) (fun a₁ _ a₂ _ h => hemb_inj h)
      (fun j hj => ⟨ι.symm ⟨j, Finset.mem_coe.mp hj⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
        congrArg Subtype.val (ι.apply_symm_apply ⟨j, Finset.mem_coe.mp hj⟩)⟩)
      (fun a _ => by
        simp only [extZ, dif_pos (hemb_mem a)]
        have h1 : ι.symm ⟨emb a, hemb_mem a⟩ = a := by apply ι.injective; apply Subtype.ext; exact congrArg Subtype.val (ι.apply_symm_apply ⟨emb a, hemb_mem a⟩)
        rw [h1])
  have hvS_sum_eq : ∀ (row : Fin s → ℝ),
      ∑ a : Fin m, row (emb a) * vS a = ∑ j : Fin s, row j * v j := by
    intro row
    have hsub : ∑ j : Fin s, row j * v j = ∑ j ∈ S, row j * v j := by
      symm; apply Finset.sum_subset (Finset.subset_univ S)
      intro j _ hj; rw [hv_zero_out j hj, mul_zero]
    rw [hsub]
    refine Finset.sum_nbij emb (fun a _ => hemb_mem a) (fun a₁ _ a₂ _ h => hemb_inj h)
      (fun j hj => ⟨ι.symm ⟨j, Finset.mem_coe.mp hj⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
        congrArg Subtype.val (ι.apply_symm_apply ⟨j, Finset.mem_coe.mp hj⟩)⟩)
      (fun a _ => rfl)
  -- Step 2: Find basis `e` of `B` maximizing `|image e ∩ S|` AND having `v_j ∈ ℤ` for all `j ∉ image e`!
  have hex_max_e : ∃ e₀ : Fin r → Fin s, minor B e₀ ≠ 0 ∧
      ∀ f : Fin r → Fin s, minor B f ≠ 0 →
        (Finset.univ.image f ∩ S).card ≤ (Finset.univ.image e₀ ∩ S).card := by
    obtain ⟨e₀, he₀, hmin⟩ := OMA.R_g_ip_proximity_delta_minus_1_R2.least_weight
      (fun f : Fin r → Fin s => minor B f ≠ 0)
      (fun f => r - (Finset.univ.image f ∩ S).card) hr
    refine ⟨e₀, he₀, fun f hf => ?_⟩
    have h1 : (Finset.univ.image f ∩ S).card ≤ r :=
      (Finset.card_le_card Finset.inter_subset_left).trans (Finset.card_image_le.trans (by simp))
    have h2 : (Finset.univ.image e₀ ∩ S).card ≤ r :=
      (Finset.card_le_card Finset.inter_subset_left).trans (Finset.card_image_le.trans (by simp))
    have hle' := hmin f hf
    omega
  obtain ⟨e_init, he_init, hmax_inter⟩ := hex_max_e
  let r' : ℕ := (Finset.univ.image e_init ∩ S).card
  let E_out : Finset (Fin s) := Finset.univ.image e_init \ S
  have hr'_le : r' ≤ r :=
    (Finset.card_le_card Finset.inter_subset_left).trans (Finset.card_image_le.trans (by simp))
  have hE_out_card : E_out.card = r - r' := by
    have hcard_img : (Finset.univ.image e_init).card = r := by
      rw [Finset.card_image_of_injective _ (minor_inj he_init), Finset.card_fin]
    have hdisj := Finset.card_sdiff_add_card_inter (Finset.univ.image e_init) S
    dsimp [E_out, r'] at *
    omega
  have hB_dep : ∀ f : Fin r → Fin s, r' < (Finset.univ.image f ∩ S).card → minor B f = 0 := by
    intro f hgt; by_contra hne; have := hmax_inter f hne; omega
  have hM_dep : ∀ f : Fin (r + 1) → Fin s, r' + 1 < (Finset.univ.image f ∩ S).card → minor M f = 0 := by
    intro f hgt
    unfold minor
    rw [Matrix.det_succ_row_zero]
    apply Finset.sum_eq_zero; intro l _
    have hsub : ((M.submatrix id f).submatrix Fin.succ l.succAbove) = B.submatrix id (f ∘ l.succAbove) := by
      ext a b; simp [M, augment]
    rw [hsub]
    have hcard_le : (Finset.univ.image f ∩ S).card ≤ (Finset.univ.image (f ∘ l.succAbove) ∩ S).card + 1 := by
      have hss : Finset.univ.image f ∩ S ⊆ insert (f l) (Finset.univ.image (f ∘ l.succAbove) ∩ S) := by
        intro x hx
        obtain ⟨hx_img, hxS⟩ := Finset.mem_inter.mp hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx_img
        by_cases hil : i = l
        · subst hil; exact Finset.mem_insert_self _ _
        · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hil
          exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by simp [hj]⟩, hxS⟩)
      exact (Finset.card_le_card hss).trans (Finset.card_insert_le _ _)
    have hB0 : minor B (f ∘ l.succAbove) = 0 := hB_dep (f ∘ l.succAbove) (by omega)
    rw [show (B.submatrix id (f ∘ l.succAbove)).det = minor B (f ∘ l.succAbove) from rfl, hB0, mul_zero]
  have hex_good_e : ∃ e : Fin r → Fin s, minor B e ≠ 0 ∧
      Finset.univ.image e \ S = E_out ∧
      (∀ j ∈ (Finset.univ \ Finset.univ.image e), ∃ a : ℤ, v j = a) := by
    let good (f : Fin r → Fin s) : Prop := minor B f ≠ 0 ∧ Finset.univ.image f \ S = E_out
    let bad (f : Fin r → Fin s) : Finset (Fin s) :=
      (Finset.univ \ Finset.univ.image f).filter fun j => ¬ ∃ a : ℤ, v j = a
    obtain ⟨e, ⟨he_nz, he_out⟩, he_min⟩ :=
      OMA.R_g_ip_proximity_delta_minus_1_R2.least_weight good (fun f => (bad f).card) ⟨e_init, he_init, rfl⟩
    refine ⟨e, he_nz, he_out, fun j hj => ?_⟩
    by_contra hjf
    have hjS : j ∈ S := by by_contra hjS'; exact hjf ⟨0, by simpa using hv_zero_out j hjS'⟩
    let t : Fin (r + 1) → Fin s := Fin.cons j e
    have ht : Function.Injective t := Fin.cons_injective_of_injective (mem_out.mp hj) (minor_inj he_nz)
    have hn : (fun k => ((∑ l : Fin (r + 1), if t l = k then (-1 : ℤ) ^ l.val * minor B (t ∘ l.succAbove) else 0 : ℤ) : ℝ)) ≠ 0 := by
      intro h
      have hh : ((∑ l : Fin (r + 1), if t l = (t 0) then (-1 : ℤ) ^ l.val * minor B (t ∘ l.succAbove) else 0 : ℤ) : ℝ) = 0 := congrFun h (t 0)
      rw [step_at ht, cof0 B e j] at hh
      exact he_nz (by exact_mod_cast hh)
    have witness : ∃ k, (∃ a : ℤ, v k = a) ∧
        (∑ l : Fin (r + 1), if t l = k then (-1 : ℤ) ^ l.val * minor B (t ∘ l.succAbove) else 0) ≠ 0 := by
      by_contra hnone; push Not at hnone
      apply hn; apply hi _ (step_ker_real B t)
      intro k hk; rw [hnone k hk, Int.cast_zero]
    obtain ⟨k, hk_int, hk_nz⟩ := witness
    have hmem : k ∈ Set.range t := by by_contra hn'; exact hk_nz (step_zero hn' B)
    obtain ⟨i, rfl⟩ := hmem
    rw [step_at ht] at hk_nz
    have he'_nz : minor B (t ∘ i.succAbove) ≠ 0 := fun h0 => hk_nz (by simp [h0])
    have hti_inS : t i ∈ S := by
      by_contra hti_notS
      have hcard_e : (Finset.univ.image e ∩ S).card = r' := by
        have h1 := Finset.card_sdiff_add_card_inter (Finset.univ.image e) S
        have h2 : (Finset.univ.image e).card = r := by
          rw [Finset.card_image_of_injective _ (minor_inj he_nz), Finset.card_fin]
        rw [he_out, hE_out_card] at h1; omega
      have hss : insert j (Finset.univ.image e ∩ S) ⊆ Finset.univ.image (t ∘ i.succAbove) ∩ S := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · refine Finset.mem_inter.mpr ⟨?_, hjS⟩
          have h0ne : (0 : Fin (r + 1)) ≠ i := by
            intro h0; subst h0; exact hti_notS (by simpa [t] using hjS)
          obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq h0ne
          exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, by simp [hl, t]⟩
        · obtain ⟨hx_img, hxS⟩ := Finset.mem_inter.mp hx'
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx_img
          have hne_i : a.succ ≠ i := by
            intro heq; rw [← heq] at hti_notS; exact hti_notS (by simpa [t] using hxS)
          obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hne_i
          exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l, Finset.mem_univ _, by simp [hl, t]⟩, hxS⟩
      have hj_not_in : j ∉ Finset.univ.image e ∩ S := fun h => (Finset.mem_sdiff.mp hj).2 (Finset.mem_inter.mp h).1
      have hgt : r' < (Finset.univ.image (t ∘ i.succAbove) ∩ S).card := by
        calc r' < (insert j (Finset.univ.image e ∩ S)).card := by rw [Finset.card_insert_of_notMem hj_not_in, hcard_e]; omega
          _ ≤ (Finset.univ.image (t ∘ i.succAbove) ∩ S).card := Finset.card_le_card hss
      exact he'_nz (hB_dep _ hgt)
    have he'_out : Finset.univ.image (t ∘ i.succAbove) \ S = E_out := by
      rw [← he_out]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨l, rfl⟩, hxS⟩
        have hne0 : i.succAbove l ≠ 0 := by
          intro h0; exact hxS (by simp only [Function.comp_apply, h0, t, Fin.cons_zero]; exact hjS)
        obtain ⟨a, ha⟩ := Fin.exists_succ_eq_of_ne_zero hne0
        exact ⟨⟨a, by simp only [Function.comp_apply, ← ha, t, Fin.cons_succ]⟩, hxS⟩
      · rintro ⟨⟨a, rfl⟩, hxS⟩
        have hne_i : a.succ ≠ i := by
          intro heq; rw [← heq] at hti_inS; exact hxS (by simpa [t] using hti_inS)
        obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hne_i
        exact ⟨⟨l, by simp [t, hl]⟩, hxS⟩
    have sub : bad (t ∘ i.succAbove) ⊆ bad e := by
      intro a ha'
      obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha'
      have hne : a ≠ t i := fun eq => ha2 (eq.symm ▸ hk_int)
      exact Finset.mem_filter.mpr ⟨(out_exchange (e := e) (j := j) (i := i) ha1 hne).1, ha2⟩
    apply not_lt_of_ge (he_min _ ⟨he'_nz, he'_out⟩)
    apply Finset.card_lt_card
    apply (Finset.ssubset_iff_of_subset sub).mpr
    refine ⟨j, Finset.mem_filter.mpr ⟨hj, hjf⟩, ?_⟩
    intro hbad
    have hne : j ≠ t i := fun eq => hjf (eq.symm ▸ hk_int)
    exact (out_exchange (e := e) (j := j) (i := i) (Finset.mem_filter.mp hbad).1 hne).2 rfl
  obtain ⟨e, he_nz, he_out, he_in⟩ := hex_good_e
  have hde_ge2 : 2 ≤ |minor B e| := by
    by_contra hlt
    have h1 : |minor B e| = 1 := by have := abs_pos.mpr he_nz; omega
    have hall := whole_of_unit hv he_in h1
    choose w hw using hall
    have hw_ker : ∀ i, ∑ j, B i j * w j = 0 := by
      intro i; have := hv i; simp_rw [hw] at this; exact_mod_cast this
    have hw_box : ∀ j, 0 ≤ w j ∧ w j ≤ ⌈v j⌉ := fun j => by
      rw [hw j, Int.ceil_intCast]
      exact ⟨by exact_mod_cast (hw j ▸ hv_nn j), le_rfl⟩
    have h0 := ha w hw_ker hw_box
    apply hv_nz; funext j; simp [hw, h0]
  let ι_out : Fin (r - r') ≃ E_out := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hE_out_card])).symm
  let e_out : Fin (r - r') → Fin s := fun a => (ι_out a).1
  have he_out_mem : ∀ a, e_out a ∈ E_out := fun a => (ι_out a).2
  have he_out_notS : ∀ a, e_out a ∉ S := fun a => (Finset.mem_sdiff.mp (he_out_mem a)).2
  have he_out_inj : Function.Injective e_out := fun a₁ a₂ h => ι_out.injective (Subtype.ext h)
  let combine (fS : Fin (r' + 1) → Fin m) : Fin (r + 1) → Fin s := fun l =>
    if h : l.val < r' + 1 then emb (fS ⟨l.val, h⟩) else e_out ⟨l.val - (r' + 1), by omega⟩
  have hex_j_star : ∃ j_star ∈ (Finset.univ \ Finset.univ.image e) ∩ S,
      minor M (Fin.cons j_star e) ≠ 0 := by
    by_contra hall; push Not at hall
    have hcs := cramer_sum hv c e
    have hsum0 : ∑ j ∈ (Finset.univ \ Finset.univ.image e), (minor M (Fin.cons j e) : ℝ) * v j = 0 := by
      apply Finset.sum_eq_zero; intro j hj
      by_cases hjS : j ∈ S
      · rw [hall j (Finset.mem_inter.mpr ⟨hj, hjS⟩), Int.cast_zero, zero_mul]
      · rw [hv_zero_out j hjS, mul_zero]
    change (minor B e : ℝ) * (∑ j, (c j : ℝ) * v j) =
      ∑ j ∈ (Finset.univ \ Finset.univ.image e), (minor M (Fin.cons j e) : ℝ) * v j at hcs
    rw [hsum0] at hcs
    have hne : (minor B e : ℝ) ≠ 0 := by exact_mod_cast he_nz
    have := (mul_eq_zero.mp hcs).resolve_left hne
    linarith only [this, hcv_pos]
  obtain ⟨j_star, hj_star_mem, hj_star_nz⟩ := hex_j_star
  have hcons_perm : ∀ j ∈ (Finset.univ \ Finset.univ.image e) ∩ S,
      ∃ fS : Fin (r' + 1) → Fin m, |minor M (Fin.cons j e)| = |minor M (combine fS)| := by
    intro j hj
    obtain ⟨hj_out, hjS⟩ := Finset.mem_inter.mp hj
    have hcard_eS : (Finset.univ.image e ∩ S).card = r' := by
      have h1 := Finset.card_sdiff_add_card_inter (Finset.univ.image e) S
      have h2 : (Finset.univ.image e).card = r := by
        rw [Finset.card_image_of_injective _ (minor_inj he_nz), Finset.card_fin]
      rw [he_out, hE_out_card] at h1; omega
    let S_e : Finset (Fin s) := insert j (Finset.univ.image e ∩ S)
    have hj_not_eS : j ∉ Finset.univ.image e ∩ S := fun h => (Finset.mem_sdiff.mp hj_out).2 (Finset.mem_inter.mp h).1
    have hS_e_card : S_e.card = r' + 1 := by rw [Finset.card_insert_of_notMem hj_not_eS, hcard_eS]
    have hS_e_sub : S_e ⊆ S := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hjS
      · exact (Finset.mem_inter.mp hx').2
    let eq_Se : Fin (r' + 1) ≃ S_e := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS_e_card])).symm
    let fS : Fin (r' + 1) → Fin m := fun a => ι.symm ⟨(eq_Se a).1, hS_e_sub (eq_Se a).2⟩
    refine ⟨fS, ?_⟩
    have hinj1 : Function.Injective (Fin.cons j e : Fin (r + 1) → Fin s) :=
      Fin.cons_injective_of_injective (mem_out.mp hj_out) (minor_inj he_nz)
    have hinj2 : Function.Injective (combine fS) := by
      intro a₁ a₂ heq
      dsimp only [combine] at heq
      split_ifs at heq with h1 h2 h2
      · have hval : (eq_Se ⟨a₁.val, h1⟩).1 = (eq_Se ⟨a₂.val, h2⟩).1 :=
          congrArg (fun x : S => x.1) (ι.symm.injective (hemb_inj heq))
        have h1' := eq_Se.injective (Subtype.ext hval)
        exact Fin.ext (congrArg (fun z : Fin (r' + 1) => z.val) h1')
      · exfalso; exact he_out_notS _ (heq ▸ hemb_mem _)
      · exfalso; exact he_out_notS _ (heq.symm ▸ hemb_mem _)
      · have h2' := he_out_inj heq
        exact Fin.ext (by have := congrArg (fun z : Fin (r - r') => z.val) h2'; dsimp at this; omega)
    have himg2_eq : Finset.univ.image (combine fS) = Finset.univ.image (Fin.cons j e : Fin (r + 1) → Fin s) := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hx
        dsimp only [combine]
        split_ifs with h1
        · have hx_Se : emb (fS ⟨l.val, h1⟩) ∈ S_e := by
            dsimp [emb, fS]
            have hval : (ι (ι.symm ⟨(eq_Se ⟨l.val, h1⟩).1, hS_e_sub (eq_Se ⟨l.val, h1⟩).2⟩)).1 = (eq_Se ⟨l.val, h1⟩).1 :=
              congrArg Subtype.val (ι.apply_symm_apply _)
            rw [hval]; exact (eq_Se ⟨l.val, h1⟩).2
          rcases Finset.mem_insert.mp hx_Se with heqj | hxe
          · rw [heqj]; exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
          · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hxe).1
            exact Finset.mem_image.mpr ⟨a.succ, Finset.mem_univ _, by simpa using ha⟩
        · have hx_out : e_out ⟨l.val - (r' + 1), by omega⟩ ∈ Finset.univ.image e :=
            (Finset.mem_sdiff.mp (he_out ▸ he_out_mem _)).1
          obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx_out
          exact Finset.mem_image.mpr ⟨a.succ, Finset.mem_univ _, by simpa using ha⟩
      · rw [Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2]
    have hex_σ : ∀ l : Fin (r + 1), ∃ l' : Fin (r + 1), combine fS l' = (Fin.cons j e : Fin (r + 1) → Fin s) l := by
      intro l
      have hmem : (Fin.cons j e : Fin (r + 1) → Fin s) l ∈ Finset.univ.image (combine fS) := by
        rw [himg2_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ l)
      obtain ⟨l', _, hl'⟩ := Finset.mem_image.mp hmem
      exact ⟨l', hl'⟩
    choose σf hσf using hex_σ
    have hσ_inj : Function.Injective σf := fun a b h => hinj1 (by rw [← hσf a, ← hσf b, h])
    let σ : Equiv.Perm (Fin (r + 1)) := Equiv.ofBijective σf (Finite.injective_iff_bijective.mp hσ_inj)
    have hcomp : (Fin.cons j e : Fin (r + 1) → Fin s) = combine fS ∘ σ := funext fun l => (hσf l).symm
    rw [hcomp]
    unfold minor
    have hsub : M.submatrix id (combine fS ∘ σ) = (M.submatrix id (combine fS)).submatrix id σ := rfl
    rw [hsub, Matrix.det_permute', abs_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
  obtain ⟨fS_star, hfS_star_eq⟩ := hcons_perm j_star hj_star_mem
  have hfS_star_nz : minor M (combine fS_star) ≠ 0 := fun h0 =>
    hj_star_nz (abs_eq_zero.mp (hfS_star_eq.trans (by rw [h0, abs_zero])))
  have hfS_star_inj : Function.Injective fS_star := fun a₁ a₂ h => by
    have hcomb_inj := minor_inj hfS_star_nz
    have h1 : combine fS_star ⟨a₁.val, by omega⟩ = combine fS_star ⟨a₂.val, by omega⟩ := by
      simp only [combine, dif_pos a₁.isLt, dif_pos a₂.isLt, h]
    exact Fin.ext (congrArg (fun x : Fin (r + 1) => x.val) (hcomb_inj h1))
  have hr'1_le_m : r' + 1 ≤ m := by
    have := Fintype.card_le_of_injective fS_star hfS_star_inj
    simpa using this
  -- Step 3: PID splitting of `K := ker_ℤ(MS)` and proof that `k = m - (r' + 1)`
  let K : Submodule ℤ (Fin m → ℤ) :=
    { carrier := {x | ∀ i : Fin (r + 1), ∑ a : Fin m, MS i a * x a = 0}
      add_mem' := fun hx hy i => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx i, hy i, add_zero]
      zero_mem' := fun i => by simp
      smul_mem' := fun c' x hx i => by
        simp only [Pi.smul_apply, smul_eq_mul]
        calc ∑ a, MS i a * (c' * x a) = c' * ∑ a, MS i a * x a := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
          _ = 0 := by rw [hx i, mul_zero] }
  have hK_sat : ∀ (n : ℤ) (x : Fin m → ℤ), n ≠ 0 → n • x ∈ K → x ∈ K := by
    intro n x hn hx i
    have h1 : n * ∑ a, MS i a * x a = 0 := by
      rw [Finset.mul_sum]; have := hx i; simpa only [Pi.smul_apply, smul_eq_mul, mul_left_comm] using this
    exact (mul_eq_zero.mp h1).resolve_left hn
  obtain ⟨k, hk_le_m, U, hU_det, hU_colK, hU_memK⟩ := pid_saturated_split K hK_sat
  have hU_unit : IsUnit U.det := Int.isUnit_iff.mpr (abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hU_det)
  have hU_mul_inv : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hU_unit
  have hU_inv_mul : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hU_unit
  have hUR_mul : (U.map (Int.castRingHom ℝ)) * (U⁻¹.map (Int.castRingHom ℝ)) = 1 := by
    change (Int.castRingHom ℝ).mapMatrix U * (Int.castRingHom ℝ).mapMatrix U⁻¹ = 1
    rw [← map_mul, hU_mul_inv, map_one]
  have hUR_inv : (U⁻¹.map (Int.castRingHom ℝ)) * (U.map (Int.castRingHom ℝ)) = 1 := by
    change (Int.castRingHom ℝ).mapMatrix U⁻¹ * (Int.castRingHom ℝ).mapMatrix U = 1
    rw [← map_mul, hU_inv_mul, map_one]
  have hk_le : k ≤ m - (r' + 1) := by
    let Out : Finset (Fin m) := Finset.univ \ Finset.univ.image fS_star
    have hOut_card : Out.card = m - (r' + 1) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injective _ hfS_star_inj]; simp
    let φ : (Fin k → ℝ) →ₗ[ℝ] (Out → ℝ) :=
      { toFun := fun t a => ∑ j : Fin k, (U a.1 ⟨j.val, by omega⟩ : ℝ) * t j
        map_add' := fun x y => by ext a; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c' x => by
          ext a; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _; ring }
    have hφ_inj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro t ht; rw [LinearMap.mem_ker] at ht
      let x : Fin m → ℝ := fun a => ∑ j : Fin k, (U a ⟨j.val, by omega⟩ : ℝ) * t j
      have hx_ker : ∀ i : Fin (r + 1), ∑ a : Fin m, (MS i a : ℝ) * x a = 0 := by
        intro i; simp_rw [x, Finset.mul_sum]; rw [Finset.sum_comm]
        apply Finset.sum_eq_zero; intro j _
        have hcol : ∑ a : Fin m, (MS i a : ℝ) * (U a ⟨j.val, by omega⟩ : ℝ) = 0 := by
          exact_mod_cast hU_colK ⟨j.val, by omega⟩ j.isLt i
        calc ∑ a : Fin m, (MS i a : ℝ) * ((U a ⟨j.val, by omega⟩ : ℝ) * t j)
            = (∑ a : Fin m, (MS i a : ℝ) * (U a ⟨j.val, by omega⟩ : ℝ)) * t j := by
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _; ring
          _ = 0 := by rw [hcol, zero_mul]
      have hx_out0 : ∀ a ∈ Out, x a = 0 := fun a ha => congrFun ht ⟨a, ha⟩
      let y : Fin (r + 1) → ℝ := fun l => if h : l.val < r' + 1 then x (fS_star ⟨l.val, h⟩) else 0
      have hy_ker : ((M.submatrix id (combine fS_star)).map (Int.castRingHom ℝ)) *ᵥ y = 0 := by
        funext i
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply, id,
          Int.coe_castRingHom, Pi.zero_apply]
        have hsum_y : ∑ l : Fin (r + 1), (M i (combine fS_star l) : ℝ) * y l =
            ∑ b : Fin (r' + 1), (MS i (fS_star b) : ℝ) * x (fS_star b) := by
          have hfilt : ∑ l : Fin (r + 1), (M i (combine fS_star l) : ℝ) * y l =
              ∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => l.val < r' + 1),
                (M i (combine fS_star l) : ℝ) * y l := by
            symm; apply Finset.sum_subset (Finset.filter_subset _ _)
            intro l _ hl
            have hnot : ¬ l.val < r' + 1 := fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)
            simp only [y, dif_neg hnot, mul_zero]
          rw [hfilt]; symm
          refine Finset.sum_nbij (fun b : Fin (r' + 1) => (⟨b.val, by omega⟩ : Fin (r + 1)))
            (fun b _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩)
            (fun b₁ _ b₂ _ h => Fin.ext (congrArg (fun z : Fin (r + 1) => z.val) h))
            (fun l hl => ⟨⟨l.val, (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2⟩,
              Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
            (fun b _ => by simp only [combine, y, dif_pos b.isLt, MS, Matrix.submatrix_apply, id])
        rw [hsum_y]
        have himg_sum : ∑ b : Fin (r' + 1), (MS i (fS_star b) : ℝ) * x (fS_star b) =
            ∑ a : Fin m, (MS i a : ℝ) * x a := by
          rw [← Finset.sum_image (f := fun a => (MS i a : ℝ) * x a) (fun a₁ _ a₂ _ h => hfS_star_inj h)]
          apply Finset.sum_subset (Finset.subset_univ _)
          intro a _ ha; rw [hx_out0 a (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩), mul_zero]
        rw [himg_sum, hx_ker i]
      have hy0 : y = 0 := by
        have hdetR : ((M.submatrix id (combine fS_star)).map (Int.castRingHom ℝ)).det ≠ 0 := by
          have : ((M.submatrix id (combine fS_star)).map (Int.castRingHom ℝ)).det =
              (minor M (combine fS_star) : ℝ) := by
            simpa [minor] using (RingHom.map_det (Int.castRingHom ℝ) (M.submatrix id (combine fS_star))).symm
          rw [this]; exact_mod_cast hfS_star_nz
        by_contra hne; exact hdetR (Matrix.exists_mulVec_eq_zero_iff.mp ⟨y, hne, hy_ker⟩)
      have hx0 : x = 0 := by
        funext a
        by_cases ha : a ∈ Finset.univ.image fS_star
        · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
          have h1 : y ⟨b.val, by omega⟩ = 0 := congrFun hy0 ⟨b.val, by omega⟩
          simp only [y, dif_pos b.isLt] at h1; exact h1
        · exact hx_out0 a (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩)
      let t_pad : Fin m → ℝ := fun j => if hj : j.val < k then t ⟨j.val, hj⟩ else 0
      have hUt : (U.map (Int.castRingHom ℝ)) *ᵥ t_pad = 0 := by
        funext a
        change ((U.map (Int.castRingHom ℝ)) *ᵥ t_pad) a = 0
        have hxa : x a = 0 := congrFun hx0 a
        rw [← hxa]
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom, x]
        have hfilt : ∑ j : Fin m, (U a j : ℝ) * t_pad j =
            ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < k), (U a j : ℝ) * t_pad j := by
          symm; apply Finset.sum_subset (Finset.filter_subset _ _)
          intro j _ hj; have hnot : ¬ j.val < k := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
          simp [t_pad, hnot]
        rw [hfilt]; symm
        refine Finset.sum_nbij (fun j : Fin k => (⟨j.val, by omega⟩ : Fin m))
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
          (fun j₁ _ j₂ _ h => Fin.ext (congrArg (fun z : Fin m => z.val) h))
          (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2⟩,
            Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
          (fun j _ => by simp only [t_pad, dif_pos j.isLt])
      have ht_pad0 : t_pad = 0 := by
        have := congrArg ((U⁻¹.map (Int.castRingHom ℝ)) *ᵥ ·) hUt
        rw [Matrix.mulVec_mulVec, hUR_inv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact this
      funext j
      have h1 : t_pad ⟨j.val, by omega⟩ = 0 := congrFun ht_pad0 ⟨j.val, by omega⟩
      simpa [t_pad, j.isLt] using h1
    have hle_rank := LinearMap.finrank_le_finrank_of_injective hφ_inj
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_fin, hOut_card] at hle_rank
    exact hle_rank
  have hk_ge : m - (r' + 1) ≤ k := by
    let Out : Finset (Fin m) := Finset.univ \ Finset.univ.image fS_star
    have hOut_card : Out.card = m - (r' + 1) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injective _ hfS_star_inj]; simp
    let Mf : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ := M.submatrix id (combine fS_star)
    let w_vec (a : Fin m) : Fin m → ℤ := fun b =>
      if b = a then Mf.det
      else if hb : b ∈ Finset.univ.image fS_star then
        -(∑ i : Fin (r + 1), Mf.adjugate ⟨(Finset.mem_image.mp hb).choose.val, by omega⟩ i * MS i a)
      else 0
    have hw_inK : ∀ a ∈ Out, w_vec a ∈ K := by
      intro a ha
      let col_a : Fin (r + 1) → ℤ := fun i => MS i a
      let y_full : Fin (r + 1) → ℤ := -(Mf.adjugate *ᵥ col_a)
      have hy_out0 : ∀ l : Fin (r + 1), r' + 1 ≤ l.val → y_full l = 0 := by
        intro l hl
        dsimp [y_full]; rw [neg_eq_zero]
        have hcr : (Mf.adjugate *ᵥ col_a) l = (Mf.updateCol l col_a).det := by
          rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply]
        rw [hcr]
        have hupd : Mf.updateCol l col_a = M.submatrix id (Function.update (combine fS_star) l (emb a)) := by
          ext i j; by_cases hjl : j = l <;> simp [Mf, col_a, MS, hjl]
        rw [hupd]
        apply hM_dep
        have hss : insert (emb a) (Finset.univ.image (emb ∘ fS_star)) ⊆
            Finset.univ.image (Function.update (combine fS_star) l (emb a)) ∩ S := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l, Finset.mem_univ _, by simp⟩, hemb_mem a⟩
          · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx'
            have hne_l : (⟨b.val, by omega⟩ : Fin (r + 1)) ≠ l := fun h => by
              have := congrArg (fun z : Fin (r + 1) => z.val) h; dsimp at this; omega
            refine Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨⟨b.val, by omega⟩, Finset.mem_univ _, ?_⟩, hemb_mem _⟩
            simp only [Function.update_of_ne hne_l, combine, dif_pos b.isLt, Fin.eta, Function.comp_apply]
        have ha_not : emb a ∉ Finset.univ.image (emb ∘ fS_star) := by
          intro hmem; obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hmem
          exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hemb_inj hb⟩)
        have hcard_img : (Finset.univ.image (emb ∘ fS_star)).card = r' + 1 := by
          rw [Finset.card_image_of_injective _ (hemb_inj.comp hfS_star_inj), Finset.card_fin]
        have hlt : r' + 1 < (insert (emb a) (Finset.univ.image (emb ∘ fS_star))).card := by
          rw [Finset.card_insert_of_notMem ha_not, hcard_img]; omega
        exact lt_of_lt_of_le hlt (Finset.card_le_card hss)
      intro i
      have hMf_mul : ∑ l : Fin (r + 1), Mf i l * y_full l = - Mf.det * col_a i := by
        have hmul := congrFun (congrArg (· *ᵥ col_a) (Matrix.mul_adjugate Mf)) i
        rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at hmul
        have hneg : (Mf *ᵥ y_full) i = -(Mf *ᵥ (Mf.adjugate *ᵥ col_a)) i := by simp [y_full, Matrix.mulVec_neg]
        rw [hmul] at hneg
        simpa [Matrix.mulVec, dotProduct] using hneg
      have hsum_w : ∑ b : Fin m, MS i b * w_vec a b =
          MS i a * Mf.det + ∑ l : Fin (r + 1), Mf i l * y_full l := by
        have ha_not_img : a ∉ Finset.univ.image fS_star := (Finset.mem_sdiff.mp ha).2
        have hsupp : ∑ b : Fin m, MS i b * w_vec a b =
            ∑ b ∈ insert a (Finset.univ.image fS_star), MS i b * w_vec a b := by
          symm; apply Finset.sum_subset (Finset.subset_univ _)
          intro b _ hb
          have hne_a : b ≠ a := fun h => hb (h ▸ Finset.mem_insert_self _ _)
          have hnot_img : b ∉ Finset.univ.image fS_star := fun h => hb (Finset.mem_insert_of_mem h)
          simp only [w_vec, if_neg hne_a, dif_neg hnot_img, mul_zero]
        rw [hsupp, Finset.sum_insert ha_not_img]
        have hwa : w_vec a a = Mf.det := by simp [w_vec]
        rw [hwa]; congr 1
        rw [Finset.sum_image (f := fun b => MS i b * w_vec a b) (fun b₁ _ b₂ _ h => hfS_star_inj h)]
        have hfilt : ∑ l : Fin (r + 1), Mf i l * y_full l =
            ∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => l.val < r' + 1), Mf i l * y_full l := by
          symm; apply Finset.sum_subset (Finset.filter_subset _ _)
          intro l _ hl
          have hge : r' + 1 ≤ l.val := not_lt.mp fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)
          rw [hy_out0 l hge, mul_zero]
        rw [hfilt]
        refine Finset.sum_nbij (fun idx : Fin (r' + 1) => (⟨idx.val, by omega⟩ : Fin (r + 1)))
          (fun idx _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, idx.isLt⟩)
          (fun a₁ _ a₂ _ h => Fin.ext (congrArg (fun z : Fin (r + 1) => z.val) h))
          (fun l hl => ⟨⟨l.val, (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2⟩,
            Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩) ?_
        intro idx _
        have hne_a : fS_star idx ≠ a := fun h => ha_not_img (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ idx))
        have hmem_img : fS_star idx ∈ Finset.univ.image fS_star := Finset.mem_image_of_mem _ (Finset.mem_univ idx)
        have hch : (Finset.mem_image.mp hmem_img).choose = idx :=
          hfS_star_inj (Finset.mem_image.mp hmem_img).choose_spec.2
        simp only [w_vec, if_neg hne_a, dif_pos hmem_img, hch]
        have hMf_eq : Mf i ⟨idx.val, by omega⟩ = MS i (fS_star idx) := by
          simp only [Mf, MS, Matrix.submatrix_apply, id, combine, dif_pos idx.isLt]
        rw [hMf_eq]; rfl
      rw [hsum_w, hMf_mul]; dsimp [col_a]; ring
    let ψ : (Out → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
      { toFun := fun c' j => ∑ a : Out, c' a * ((U⁻¹ *ᵥ w_vec a.1) ⟨j.val, by omega⟩ : ℝ)
        map_add' := fun x y => by ext j; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r' x => by
          ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro a _; ring }
    have hψ_inj : Function.Injective ψ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c' hc'; rw [LinearMap.mem_ker] at hc'
      have hcomb_inv : ∀ j : Fin m, ∑ a : Out, c' a * ((U⁻¹ *ᵥ w_vec a.1) j : ℝ) = 0 := by
        intro j
        by_cases hj : j.val < k
        · exact congrFun hc' ⟨j.val, hj⟩
        · apply Finset.sum_eq_zero; intro a _
          rw [(hU_memK (w_vec a.1)).mp (hw_inK a.1 a.2) j (not_lt.mp hj), Int.cast_zero, mul_zero]
      have hcomb_w : ∀ b : Fin m, ∑ a : Out, c' a * (w_vec a.1 b : ℝ) = 0 := by
        intro b
        have h1 : ∀ a : Out, (w_vec a.1 b : ℝ) = ∑ j : Fin m, (U b j : ℝ) * ((U⁻¹ *ᵥ w_vec a.1) j : ℝ) := by
          intro a
          have heqZ : w_vec a.1 b = (U *ᵥ (U⁻¹ *ᵥ w_vec a.1)) b := by
            rw [Matrix.mulVec_mulVec, hU_mul_inv, Matrix.one_mulVec]
          rw [heqZ]; simp [Matrix.mulVec, dotProduct]
        simp_rw [h1, Finset.mul_sum]; rw [Finset.sum_comm]
        apply Finset.sum_eq_zero; intro j _
        calc ∑ a : Out, c' a * ((U b j : ℝ) * ((U⁻¹ *ᵥ w_vec a.1) j : ℝ))
            = (U b j : ℝ) * ∑ a : Out, c' a * ((U⁻¹ *ᵥ w_vec a.1) j : ℝ) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
          _ = 0 := by rw [hcomb_inv j, mul_zero]
      funext a
      have h0 := hcomb_w a.1
      rw [Finset.sum_eq_single a] at h0
      · have hwa : w_vec a.1 a.1 = Mf.det := by simp [w_vec]
        rw [hwa] at h0
        have hne : (Mf.det : ℝ) ≠ 0 := by exact_mod_cast hfS_star_nz
        exact (mul_eq_zero.mp h0).resolve_right hne
      · intro a' _ hne
        have hne_val : a.1 ≠ a'.1 := fun h => hne (Subtype.ext h.symm)
        have ha_not_img : a.1 ∉ Finset.univ.image fS_star := (Finset.mem_sdiff.mp a.2).2
        simp only [w_vec, if_neg hne_val, dif_neg ha_not_img, Int.cast_zero, mul_zero]
      · intro h; exact (h (Finset.mem_univ a)).elim
    have hle_rank := LinearMap.finrank_le_finrank_of_injective hψ_inj
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_fin, hOut_card] at hle_rank
    exact hle_rank
  have hk_eq : k = m - (r' + 1) := le_antisymm hk_le hk_ge
  let A : Matrix (Fin m) (Fin k) ℤ := Matrix.of fun a j => U a ⟨j.val, by omega⟩
  let W : Matrix (Fin m) (Fin (r' + 1)) ℤ := Matrix.of fun a j => U a ⟨k + j.val, by omega⟩
  let C : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ := Matrix.of fun i j =>
    if h : j.val < r' + 1 then (MS * W) i ⟨j.val, h⟩ else M i (e_out ⟨j.val - (r' + 1), by omega⟩)
  -- Gale duality wrappers using `case2_gale_pair`
  have hgale_from_I : ∀ I : Fin k → Fin m,
      (A.submatrix I id).det = 0 ∨ ∃ fS : Fin (r' + 1) → Fin m, |C.det| * |(A.submatrix I id).det| = |minor M (combine fS)| := by
    intro I
    by_cases hinj : Function.Injective I
    · right
      let Comp : Finset (Fin m) := Finset.univ \ Finset.univ.image I
      have hComp_card : Comp.card = r' + 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injective _ hinj]; simp; omega
      let eqC : Fin (r' + 1) ≃ Comp := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hComp_card])).symm
      let fS : Fin (r' + 1) → Fin m := fun b => (eqC b).1
      have hfS_inj : Function.Injective fS := fun b₁ b₂ h => eqC.injective (Subtype.ext h)
      have hdisj : Disjoint (Finset.univ.image I) (Finset.univ.image fS) := by
        rw [Finset.disjoint_left]; intro x hxI hxfS
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hxfS
        exact (Finset.mem_sdiff.mp (eqC b).2).2 hxI
      exact ⟨fS, case2_gale_pair hr'_le hk_eq hr'1_le_m M emb e_out U hU_det hU_colK I fS hinj hfS_inj hdisj⟩
    · left
      unfold Function.Injective at hinj; push Not at hinj
      obtain ⟨a₁, a₂, heq, hne⟩ := hinj
      exact Matrix.det_zero_of_row_eq hne (funext fun j => by simp only [Matrix.submatrix_apply, heq])
  have hgale_from_fS : ∀ fS : Fin (r' + 1) → Fin m, Function.Injective fS →
      ∃ I : Fin k → Fin m, |C.det| * |(A.submatrix I id).det| = |minor M (combine fS)| := by
    intro fS hfS_inj
    let Comp : Finset (Fin m) := Finset.univ \ Finset.univ.image fS
    have hComp_card : Comp.card = k := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injective _ hfS_inj]; simp; omega
    let eqC : Fin k ≃ Comp := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hComp_card])).symm
    let I : Fin k → Fin m := fun a => (eqC a).1
    have hI_inj : Function.Injective I := fun a₁ a₂ h => eqC.injective (Subtype.ext h)
    have hdisj : Disjoint (Finset.univ.image I) (Finset.univ.image fS) := by
      rw [Finset.disjoint_left]; intro x hxI hxfS
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hxI
      exact (Finset.mem_sdiff.mp (eqC a).2).2 hxfS
    exact ⟨I, case2_gale_pair hr'_le hk_eq hr'1_le_m M emb e_out U hU_det hU_colK I fS hI_inj hfS_inj hdisj⟩
  -- `ker_ℝ(MS) ⊆ range(A_R)`
  have hker_eq_rangeA : ∀ x : Fin m → ℝ, (∀ i : Fin (r + 1), ∑ a : Fin m, (MS i a : ℝ) * x a = 0) →
      ∃ t : Fin k → ℝ, ∀ a : Fin m, x a = ∑ j : Fin k, (A a j : ℝ) * t j := by
    intro x hx
    let y : Fin m → ℝ := (U⁻¹.map (Int.castRingHom ℝ)) *ᵥ x
    have hx_eq : ∀ a : Fin m, x a = ∑ j : Fin m, (U a j : ℝ) * y j := fun a => by
      have h1 : x a = ((U.map (Int.castRingHom ℝ)) *ᵥ y) a := by
        rw [show y = (U⁻¹.map (Int.castRingHom ℝ)) *ᵥ x from rfl,
          Matrix.mulVec_mulVec, hUR_mul, Matrix.one_mulVec]
      simpa [Matrix.mulVec, dotProduct] using h1
    have hC_det_ne : C.det ≠ 0 := by
      obtain ⟨I_s, hIs⟩ := hgale_from_fS fS_star hfS_star_inj
      intro h0; rw [h0, abs_zero, zero_mul] at hIs
      exact hfS_star_nz (abs_eq_zero.mp hIs.symm)
    let CR : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := C.map (Int.castRingHom ℝ)
    let y_tail : Fin (r + 1) → ℝ := fun l => if h : l.val < r' + 1 then y ⟨k + l.val, by omega⟩ else 0
    have hCy : CR *ᵥ y_tail = 0 := by
      funext i
      simp only [CR, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom, Pi.zero_apply]
      have h1 : ∑ l : Fin (r + 1), (C i l : ℝ) * y_tail l =
          ∑ b : Fin (r' + 1), ((MS * W) i b : ℝ) * y ⟨k + b.val, by omega⟩ := by
        have hfilt : ∑ l : Fin (r + 1), (C i l : ℝ) * y_tail l =
            ∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => l.val < r' + 1), (C i l : ℝ) * y_tail l := by
          symm; apply Finset.sum_subset (Finset.filter_subset _ _)
          intro l _ hl
          have hnot : ¬ l.val < r' + 1 := fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)
          simp only [y_tail, dif_neg hnot, mul_zero]
        rw [hfilt]; symm
        refine Finset.sum_nbij (fun b : Fin (r' + 1) => (⟨b.val, by omega⟩ : Fin (r + 1)))
          (fun b _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩)
          (fun b₁ _ b₂ _ h => Fin.ext (congrArg (fun z : Fin (r + 1) => z.val) h))
          (fun l hl => ⟨⟨l.val, (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2⟩,
            Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
          (fun b _ => by simp only [C, y_tail, Matrix.of_apply, dif_pos b.isLt])
      rw [h1]
      have h2 : ∑ a : Fin m, (MS i a : ℝ) * x a =
          ∑ j : Fin m, (∑ a : Fin m, (MS i a : ℝ) * (U a j : ℝ)) * y j := by
        simp_rw [hx_eq, Finset.mul_sum]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _; ring
      have h0 := hx i; rw [h2] at h0; rw [← h0]
      have hfilt2 : ∑ j : Fin m, (∑ a : Fin m, (MS i a : ℝ) * (U a j : ℝ)) * y j =
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => ¬ j.val < k),
            (∑ a : Fin m, (MS i a : ℝ) * (U a j : ℝ)) * y j := by
        symm; apply Finset.sum_subset (Finset.filter_subset _ _)
        intro j _ hj
        have hlt : j.val < k := by by_contra hge; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hge⟩)
        have hcol0 : ∑ a : Fin m, (MS i a : ℝ) * (U a j : ℝ) = 0 := by exact_mod_cast hU_colK j hlt i
        rw [hcol0, zero_mul]
      rw [hfilt2]
      refine Finset.sum_nbij (fun b : Fin (r' + 1) => (⟨k + b.val, by omega⟩ : Fin m))
        (fun b _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun b₁ _ b₂ _ h => Fin.ext (by have := congrArg (fun z : Fin m => z.val) h; dsimp at this; omega))
        (fun j hj => ⟨⟨j.val - k, by have := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2; omega⟩,
          Finset.mem_coe.mpr (Finset.mem_univ _),
          Fin.ext (by have := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2; dsimp; omega)⟩)
        (fun b _ => by simp [Matrix.mul_apply, W])
    have hyt0 : y_tail = 0 := by
      have hdetR : CR.det ≠ 0 := by
        have : CR.det = (C.det : ℝ) := by simpa [CR] using (RingHom.map_det (Int.castRingHom ℝ) C).symm
        rw [this]; exact_mod_cast hC_det_ne
      by_contra hne; exact hdetR (Matrix.exists_mulVec_eq_zero_iff.mp ⟨y_tail, hne, hCy⟩)
    refine ⟨fun j => y ⟨j.val, by omega⟩, fun a => ?_⟩
    rw [hx_eq a]
    have hfilt : ∑ j : Fin m, (U a j : ℝ) * y j =
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < k), (U a j : ℝ) * y j := by
      symm; apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j _ hj
      have hge : k ≤ j.val := not_lt.mp fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
      have hlt : j.val - k < r' + 1 := by omega
      have hy0 : y_tail ⟨j.val - k, by omega⟩ = 0 := congrFun hyt0 ⟨j.val - k, by omega⟩
      have hidx : (⟨k + (j.val - k), by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
      simp only [y_tail, dif_pos hlt, hidx] at hy0
      rw [hy0, mul_zero]
    rw [hfilt]; symm
    refine Finset.sum_nbij (fun j : Fin k => (⟨j.val, by omega⟩ : Fin m))
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
      (fun j₁ _ j₂ _ h => Fin.ext (congrArg (fun z : Fin m => z.val) h))
      (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2⟩,
        Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
      (fun j _ => by simp [A])
  -- Stacked matrix `A2 = [A; -A]` and boundedness
  let A2 : Matrix (Fin (m + m)) (Fin k) ℤ := Matrix.of fun i j =>
    if h : i.val < m then A ⟨i.val, h⟩ j else -A ⟨i.val - m, by omega⟩ j
  have hA2_bdd : ∀ (b2 : Fin (m + m) → ℤ) (x d : Fin k → ℝ), d ≠ 0 →
      (∀ i ∈ (Finset.univ : Finset (Fin (m + m))), ∑ j, (A2 i j : ℝ) * x j ≤ b2 i) →
      ∃ i ∈ (Finset.univ : Finset (Fin (m + m))), 0 < ∑ j, (A2 i j : ℝ) * d j := by
    intro b2 x d hd _
    have hex_a : ∃ a : Fin m, ∑ j : Fin k, (A a j : ℝ) * d j ≠ 0 := by
      by_contra hall; push Not at hall
      let d_pad : Fin m → ℝ := fun j => if hj : j.val < k then d ⟨j.val, hj⟩ else 0
      have hUd0 : (U.map (Int.castRingHom ℝ)) *ᵥ d_pad = 0 := by
        funext a
        change ((U.map (Int.castRingHom ℝ)) *ᵥ d_pad) a = 0
        rw [← hall a]
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom]
        have hfilt : ∑ j : Fin m, (U a j : ℝ) * d_pad j =
            ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < k), (U a j : ℝ) * d_pad j := by
          symm; apply Finset.sum_subset (Finset.filter_subset _ _)
          intro j _ hj; have hnot : ¬ j.val < k := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
          simp [d_pad, hnot]
        rw [hfilt]; symm
        refine Finset.sum_nbij (fun j : Fin k => (⟨j.val, by omega⟩ : Fin m))
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
          (fun j₁ _ j₂ _ h => Fin.ext (congrArg (fun z : Fin m => z.val) h))
          (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2⟩,
            Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
          (fun j _ => by simp only [d_pad, A, Matrix.of_apply, dif_pos j.isLt])
      have hd_pad0 : d_pad = 0 := by
        have := congrArg ((U⁻¹.map (Int.castRingHom ℝ)) *ᵥ ·) hUd0
        rw [Matrix.mulVec_mulVec, hUR_inv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact this
      apply hd; funext j
      have h1 : d_pad ⟨j.val, by omega⟩ = 0 := congrFun hd_pad0 ⟨j.val, by omega⟩
      simpa [d_pad, j.isLt] using h1
    obtain ⟨a, ha_ne⟩ := hex_a
    rcases lt_or_gt_of_ne ha_ne with hneg | hpos
    · refine ⟨⟨m + a.val, by omega⟩, Finset.mem_univ _, ?_⟩
      have hnot : ¬ m + a.val < m := by omega
      have hsub : (⟨m + a.val - m, by omega⟩ : Fin m) = a := Fin.ext (by dsimp; omega)
      simp only [A2, Matrix.of_apply, dif_neg hnot, hsub, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
      linarith only [hneg]
    · refine ⟨⟨a.val, by omega⟩, Finset.mem_univ _, ?_⟩
      simp only [A2, Matrix.of_apply, dif_pos a.isLt]
      exact hpos
  have hcontra_int : ∀ (z₀ : Fin m → ℤ) (t_rhs : ℤ), 0 < t_rhs →
      (∑ a : Fin m, c (emb a) * z₀ a = t_rhs) →
      (∀ i : Fin r, ∑ a : Fin m, B i (emb a) * z₀ a = 0) →
      (∃ t_int : Fin k → ℤ, ∀ i : Fin (m + m),
        ∑ j : Fin k, A2 i j * t_int j ≤
          (if h : i.val < m then ⌈vS ⟨i.val, h⟩⌉ - z₀ ⟨i.val, h⟩ else z₀ ⟨i.val - m, by omega⟩)) →
      False := by
    intro z₀ t_rhs ht_pos hcz0 hBz0 ⟨t_int, ht_feas⟩
    let x_int : Fin m → ℤ := fun a => z₀ a + ∑ j : Fin k, A a j * t_int j
    have hx_ker : ∀ i : Fin r, ∑ j : Fin s, B i j * extZ x_int j = 0 := by
      intro i; rw [hextZ_sum]
      have hsum : ∑ a : Fin m, B i (emb a) * x_int a =
          (∑ a : Fin m, B i (emb a) * z₀ a) +
          ∑ j : Fin k, (∑ a : Fin m, B i (emb a) * A a j) * t_int j := by
        simp_rw [x_int, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _; ring
      rw [hsum, hBz0 i, zero_add]
      apply Finset.sum_eq_zero; intro j _
      have hcol := hU_colK ⟨j.val, by omega⟩ j.isLt i.succ
      simp only [MS, M, augment, Matrix.submatrix_apply, id, Matrix.of_apply, Fin.cons_succ] at hcol
      rw [show (∑ a : Fin m, B i (emb a) * A a j) = 0 from hcol, zero_mul]
    have hx_box : ∀ j : Fin s, 0 ≤ extZ x_int j ∧ extZ x_int j ≤ ⌈v j⌉ := by
      intro j
      by_cases hj : j ∈ S
      · let a : Fin m := ι.symm ⟨j, hj⟩
        have hemb_a : emb a = j := congrArg Subtype.val (ι.apply_symm_apply ⟨j, hj⟩)
        have hvS_a : vS a = v j := by simp [vS, hemb_a]
        have hup := ht_feas ⟨a.val, by omega⟩
        simp only [A2, Matrix.of_apply, dif_pos a.isLt, Fin.eta] at hup
        have hlo := ht_feas ⟨m + a.val, by omega⟩
        have hnot : ¬ m + a.val < m := by omega
        have hsub : (⟨m + a.val - m, by omega⟩ : Fin m) = a := Fin.ext (by dsimp; omega)
        simp only [A2, Matrix.of_apply, dif_neg hnot, hsub, neg_mul, Finset.sum_neg_distrib] at hlo
        simp only [extZ, dif_pos hj, ← hvS_a]
        change 0 ≤ x_int a ∧ x_int a ≤ ⌈vS a⌉
        dsimp only [x_int]
        omega
      · simp only [extZ, dif_neg hj, hv_zero_out j hj, Int.ceil_zero]
        exact ⟨le_rfl, le_rfl⟩
    have hx0 := ha (extZ x_int) hx_ker hx_box
    have hcx0 : ∑ j : Fin s, c j * extZ x_int j = 0 := by simp [hx0]
    rw [hextZ_sum] at hcx0
    have hcx_val : ∑ a : Fin m, c (emb a) * x_int a = t_rhs := by
      have hsum : ∑ a : Fin m, c (emb a) * x_int a =
          (∑ a : Fin m, c (emb a) * z₀ a) +
          ∑ j : Fin k, (∑ a : Fin m, c (emb a) * A a j) * t_int j := by
        simp_rw [x_int, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _; ring
      rw [hsum, hcz0]
      have h0 : ∑ j : Fin k, (∑ a : Fin m, c (emb a) * A a j) * t_int j = 0 := by
        apply Finset.sum_eq_zero; intro j _
        have hcol := hU_colK ⟨j.val, by omega⟩ j.isLt 0
        simp only [MS, M, augment, Matrix.submatrix_apply, id, Matrix.of_apply, Fin.cons_zero] at hcol
        rw [show (∑ a : Fin m, c (emb a) * A a j) = 0 from hcol, zero_mul]
      rw [h0, add_zero]
    omega
  -- Helper: `d_div ∣ C.det` whenever `∀ fS, d_div ∣ minor M (combine fS)`
  have hC_dvd : ∀ d_div : ℤ, (∀ fS : Fin (r' + 1) → Fin m, d_div ∣ minor M (combine fS)) → d_div ∣ C.det := by
    intro d_div hd_all
    let C₀ : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ := Matrix.of fun i j =>
      if h : j.val < r' + 1 then 0 else M i (e_out ⟨j.val - (r' + 1), by omega⟩)
    have hC_eq : C = Matrix.of fun i (j : Fin (r + 1)) =>
        if h : j.val < r' + 1 then (MS * W) i ⟨j.val, h⟩ else C₀ i j := by
      ext i j
      by_cases hj : j.val < r' + 1
      · simp only [C, C₀, Matrix.of_apply, dif_pos hj]
      · simp only [C, C₀, Matrix.of_apply, dif_neg hj]
    rw [hC_eq]
    apply det_dvd_mul_cols (by omega) hm_pos MS W C₀ d_div
    intro fS
    have hmat : (Matrix.of fun i (j : Fin (r + 1)) =>
        if h : j.val < r' + 1 then MS i (fS ⟨j.val, h⟩) else C₀ i j) = M.submatrix id (combine fS) := by
      ext i j
      by_cases hj : j.val < r' + 1
      · simp only [C₀, combine, MS, Matrix.of_apply, Matrix.submatrix_apply, id, dif_pos hj]
      · simp only [C₀, combine, MS, Matrix.of_apply, Matrix.submatrix_apply, id, dif_neg hj]
    rw [hmat]; exact hd_all fS
  -- Helper: given `z₀` with `MS z₀ = (t_rhs, 0, ..., 0)` and `scale * (c · v) = t_rhs`, build `t₀` with `A_R t₀ = scale • vS - z₀`
  have hbuild_t0 : ∀ (z₀ : Fin m → ℤ) (t_rhs : ℤ) (scale : ℝ),
      (∑ a : Fin m, c (emb a) * z₀ a = t_rhs) →
      (∀ i : Fin r, ∑ a : Fin m, B i (emb a) * z₀ a = 0) →
      scale * (∑ j : Fin s, (c j : ℝ) * v j) = (t_rhs : ℝ) →
      ∃ t₀ : Fin k → ℝ, ∀ a : Fin m, scale * vS a - (z₀ a : ℝ) = ∑ j : Fin k, (A a j : ℝ) * t₀ j := by
    intro z₀ t_rhs scale hcz0 hBz0 hsc_eq
    apply hker_eq_rangeA
    intro i
    have hsplit : ∑ a : Fin m, (MS i a : ℝ) * (scale * vS a - (z₀ a : ℝ)) =
        scale * (∑ a : Fin m, (MS i a : ℝ) * vS a) - (∑ a : Fin m, (MS i a : ℝ) * (z₀ a : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro a _; ring
    rw [hsplit]
    refine Fin.cases ?_ (fun i' => ?_) i
    · have h1 : ∑ a : Fin m, (MS 0 a : ℝ) * vS a = ∑ j : Fin s, (c j : ℝ) * v j := by
        simpa [MS, M, augment] using hvS_sum_eq (fun j => (c j : ℝ))
      have h2 : ∑ a : Fin m, (MS 0 a : ℝ) * (z₀ a : ℝ) = (t_rhs : ℝ) := by
        have hR : (∑ a : Fin m, (c (emb a) : ℝ) * (z₀ a : ℝ)) = (t_rhs : ℝ) := by exact_mod_cast hcz0
        simpa [MS, M, augment] using hR
      rw [h1, h2, hsc_eq, sub_self]
    · have h1 : ∑ a : Fin m, (MS i'.succ a : ℝ) * vS a = 0 := by
        have := hvS_sum_eq (fun j => (B i' j : ℝ))
        rw [hv i'] at this
        simpa [MS, M, augment] using this
      have h2 : ∑ a : Fin m, (MS i'.succ a : ℝ) * (z₀ a : ℝ) = 0 := by
        have hR : (∑ a : Fin m, (B i' (emb a) : ℝ) * (z₀ a : ℝ)) = 0 := by exact_mod_cast hBz0 i'
        simpa [MS, M, augment] using hR
      rw [h1, h2, mul_zero, sub_self]
  -- Step 4: Split on Subcase 2B (`∃ fS, |minor M (combine fS)| = q`) vs Subcase 2A (`∀ fS, |minor M (combine fS)| ≠ q`)!
  by_cases hex_q : ∃ fS : Fin (r' + 1) → Fin m, |minor M (combine fS)| = q
  · -- SUBCASE 2B
    obtain ⟨fS0, hfS0_q⟩ := hex_q
    have hfS0_nz : minor M (combine fS0) ≠ 0 := fun h0 => by rw [h0, abs_zero] at hfS0_q; omega
    have hfS0_inj : Function.Injective fS0 := fun a₁ a₂ h => by
      have hci := minor_inj hfS0_nz
      have h1 : combine fS0 ⟨a₁.val, by omega⟩ = combine fS0 ⟨a₂.val, by omega⟩ := by
        simp only [combine, dif_pos a₁.isLt, dif_pos a₂.isLt, h]
      exact Fin.ext (congrArg (fun z : Fin (r + 1) => z.val) (hci h1))
    have hq_dvd_C : q ∣ C.det := hC_dvd q fun fS => by
      rcases hbi (combine fS) with h0 | hq' | h2q'
      · rw [abs_eq_zero.mp h0]; exact dvd_zero q
      · rcases abs_eq hq.le |>.mp hq' with h' | h'
        · rw [h']
        · rw [h']; exact dvd_neg.mpr dvd_rfl
      · rcases abs_eq (by omega : 0 ≤ 2 * q) |>.mp h2q' with h' | h'
        · rw [h']; exact dvd_mul_left q 2
        · rw [h']; exact dvd_neg.mpr (dvd_mul_left q 2)
    have hC_abs_q : |C.det| = q := by
      obtain ⟨I0, hI0⟩ := hgale_from_fS fS0 hfS0_inj
      rw [hfS0_q] at hI0
      have hposC : 0 < |C.det| := by
        by_contra hle0
        have h0 : |C.det| = 0 := by have := abs_nonneg C.det; omega
        rw [h0, zero_mul] at hI0; omega
      have hq_dvd_abs : q ∣ |C.det| := by
        obtain ⟨u, hu⟩ := hq_dvd_C; rw [hu, abs_mul, abs_of_pos hq]; exact dvd_mul_right q _
      have hge_q : q ≤ |C.det| := Int.le_of_dvd hposC hq_dvd_abs
      have hposA : 1 ≤ |(A.submatrix I0 id).det| := by
        by_contra hlt1
        have h0 : |(A.submatrix I0 id).det| = 0 := by have := abs_nonneg (A.submatrix I0 id).det; omega
        rw [h0, mul_zero] at hI0; omega
      nlinarith only [hI0, hposC, hge_q, hposA]
    have hA_bi : ∀ I : Fin k → Fin m, |(A.submatrix I id).det| ≤ 2 := by
      intro I
      rcases hgale_from_I I with h0 | ⟨fS, hfS⟩
      · rw [h0, abs_zero]; norm_num
      · rw [hC_abs_q] at hfS
        rcases hbi (combine fS) with h0 | hq' | h2q'
        · rw [h0] at hfS; nlinarith only [hfS, hq]
        · rw [hq'] at hfS; nlinarith only [hfS, hq]
        · rw [h2q'] at hfS; nlinarith only [hfS, hq]
    obtain ⟨z₀, hcz0, hBz0⟩ := case2_cramer_z0 hr'_le B c S emb hemb_mem hemb_inj e_out hB_dep fS0 q hq hfS0_q
    have hcv_le_q : ∑ j, (c j : ℝ) * v j ≤ q := by
      by_contra hgt; push Not at hgt
      let scale : ℝ := (q : ℝ) / (∑ j, (c j : ℝ) * v j)
      have hqR : (0 : ℝ) < q := by exact_mod_cast hq
      have hsc_pos : 0 < scale := div_pos hqR hcv_pos
      have hsc_lt1 : scale < 1 := (div_lt_one hcv_pos).mpr hgt
      obtain ⟨t₀, ht₀⟩ := hbuild_t0 z₀ q scale hcz0 hBz0 (div_mul_cancel₀ _ hcv_pos.ne')
      let b2 : Fin (m + m) → ℤ := fun i =>
        if h : i.val < m then ⌈vS ⟨i.val, h⟩⌉ - z₀ ⟨i.val, h⟩ else z₀ ⟨i.val - m, by omega⟩
      have ht₀_strict : ∀ i ∈ (Finset.univ : Finset (Fin (m + m))),
          ∑ j : Fin k, (A2 i j : ℝ) * t₀ j < b2 i := by
        intro i _
        by_cases hi : i.val < m
        · let a : Fin m := ⟨i.val, hi⟩
          simp only [A2, b2, Matrix.of_apply, dif_pos hi]
          rw [← ht₀ a]; push_cast
          have h1 : scale * vS a < vS a := by nlinarith only [hsc_lt1, hvS_pos a]
          have h2 : vS a ≤ (⌈vS a⌉ : ℝ) := Int.le_ceil (vS a)
          linarith only [h1, h2]
        · let a : Fin m := ⟨i.val - m, by omega⟩
          simp only [A2, b2, Matrix.of_apply, dif_neg hi, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
          rw [← ht₀ a]
          have h1 : 0 < scale * vS a := mul_pos hsc_pos (hvS_pos a)
          linarith only [h1]
      obtain ⟨t_int, ht_int⟩ := bimodular_int_point k (m + m) A2 b2 Finset.univ
        (fun I _ => stack_neg_minor_le A 2 hA_bi I) (hA2_bdd b2) ⟨t₀, ht₀_strict⟩
      exact hcontra_int z₀ q hq hcz0 hBz0 ⟨t_int, fun i => ht_int i (Finset.mem_univ i)⟩
    by_cases hex_2q : ∃ f, |minor M f| = 2 * q
    · obtain ⟨f2, hf2⟩ := hex_2q
      have h2q_le_D : 2 * q ≤ (D : ℤ) := by have := hc f2; rw [← hf2]; exact this
      have h2g_le_D : 2 * (g : ℤ) ≤ (D : ℤ) := by have h1 := hb e; nlinarith only [h1, hde_ge2]
      have h2qR : (2 : ℝ) * q ≤ D := by exact_mod_cast h2q_le_D
      have h2gR : (2 : ℝ) * g ≤ D := by exact_mod_cast h2g_le_D
      linarith only [hcv_le_q, h2qR, h2gR]
    · push Not at hex_2q
      have hA_uni : ∀ I : Fin k → Fin m, |(A.submatrix I id).det| ≤ 1 := by
        intro I
        rcases hgale_from_I I with h0 | ⟨fS, hfS⟩
        · rw [h0, abs_zero]; norm_num
        · rw [hC_abs_q] at hfS
          rcases hbi (combine fS) with h0 | hq' | h2q'
          · rw [h0] at hfS; nlinarith only [hfS, hq]
          · rw [hq'] at hfS; nlinarith only [hfS, hq]
          · exact (hex_2q (combine fS) h2q').elim
      have hcv_lt_q : ∑ j, (c j : ℝ) * v j < q := by
        refine lt_of_le_of_ne hcv_le_q fun heq_q => ?_
        obtain ⟨t₀, ht₀⟩ := hbuild_t0 z₀ q 1 hcz0 hBz0 (by rw [one_mul, heq_q])
        let b2 : Fin (m + m) → ℤ := fun i =>
          if h : i.val < m then ⌈vS ⟨i.val, h⟩⌉ - z₀ ⟨i.val, h⟩ else z₀ ⟨i.val - m, by omega⟩
        have ht₀_feas : ∀ i ∈ (Finset.univ : Finset (Fin (m + m))),
            ∑ j : Fin k, (A2 i j : ℝ) * t₀ j ≤ b2 i := by
          intro i _
          by_cases hi : i.val < m
          · let a : Fin m := ⟨i.val, hi⟩
            simp only [A2, b2, Matrix.of_apply, dif_pos hi]
            rw [← ht₀ a, one_mul]; push_cast
            linarith only [Int.le_ceil (vS a)]
          · let a : Fin m := ⟨i.val - m, by omega⟩
            simp only [A2, b2, Matrix.of_apply, dif_neg hi, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
            rw [← ht₀ a, one_mul]; linarith only [hvS_pos a]
        obtain ⟨t_int, ht_int⟩ := unimodular_int_point A2 b2 Finset.univ
          (fun I _ => stack_neg_minor_le A 1 hA_uni I) (hA2_bdd b2) t₀ ht₀_feas
        exact hcontra_int z₀ q hq hcz0 hBz0 ⟨t_int, fun i => ht_int i (Finset.mem_univ i)⟩
      have hdiv_q : ∃ N : ℤ, (|(minor B e : ℝ)|) * (∑ j, (c j : ℝ) * v j) = (q : ℝ) * (N : ℝ) := by
        have hcs : (minor B e : ℝ) * (∑ j, (c j : ℝ) * v j) =
            ∑ j ∈ (Finset.univ \ Finset.univ.image e), (minor M (Fin.cons j e) : ℝ) * v j :=
          cramer_sum hv c e
        choose u hu using he_in
        have hsum_dvd : q ∣ ∑ j ∈ (Finset.univ \ Finset.univ.image e),
            minor M (Fin.cons j e) * (if hj : j ∈ (Finset.univ \ Finset.univ.image e) then u j hj else 0) := by
          apply Finset.dvd_sum; intro j _
          apply dvd_mul_of_dvd_left
          rcases hbi (Fin.cons j e) with h0 | hq' | h2q'
          · rw [abs_eq_zero.mp h0]; exact dvd_zero q
          · rcases abs_eq hq.le |>.mp hq' with h' | h'
            · rw [h']
            · rw [h']; exact dvd_neg.mpr dvd_rfl
          · exact (hex_2q (Fin.cons j e) h2q').elim
        obtain ⟨N, hN⟩ := hsum_dvd
        have hcs_eq : (minor B e : ℝ) * (∑ j, (c j : ℝ) * v j) = (q : ℝ) * (N : ℝ) := by
          rw [hcs]
          have hR : ∑ j ∈ (Finset.univ \ Finset.univ.image e), (minor M (Fin.cons j e) : ℝ) * v j =
              ((∑ j ∈ (Finset.univ \ Finset.univ.image e),
                minor M (Fin.cons j e) * (if hj : j ∈ (Finset.univ \ Finset.univ.image e) then u j hj else 0) : ℤ) : ℝ) := by
            push_cast; apply Finset.sum_congr rfl; intro j hj; rw [dif_pos hj, hu j hj]
          rw [hR, hN]; push_cast; ring
        rcases le_total 0 (minor B e) with hnn | hnp
        · exact ⟨N, by rw [abs_of_nonneg (by exact_mod_cast hnn)]; exact hcs_eq⟩
        · exact ⟨-N, by rw [abs_of_nonpos (by exact_mod_cast hnp)]; push_cast; linarith only [hcs_eq]⟩
      obtain ⟨N, hN⟩ := hdiv_q
      have hde_posR : (0 : ℝ) < |(minor B e : ℝ)| := abs_pos.mpr (by exact_mod_cast he_nz)
      have hqR : (0 : ℝ) < q := by exact_mod_cast hq
      have hN_lt : N < |minor B e| := by
        have h1 : (q : ℝ) * (N : ℝ) < (q : ℝ) * (|minor B e| : ℝ) := by
          have habs_cast : (|minor B e| : ℝ) = |(minor B e : ℝ)| := by exact_mod_cast rfl
          rw [← hN, habs_cast]; nlinarith only [hcv_lt_q, hde_posR]
        have h2 : (N : ℝ) < (|minor B e| : ℝ) := lt_of_mul_lt_mul_left h1 hqR.le
        exact_mod_cast h2
      have hN_le : N ≤ |minor B e| - 1 := by omega
      have hq_le_D : (q : ℝ) ≤ D := by have := hc (combine fS0); rw [hfS0_q] at this; exact_mod_cast this
      have hgd : (g : ℝ) * |(minor B e : ℝ)| ≤ D := by exact_mod_cast hb e
      have hN_leR : (N : ℝ) ≤ |(minor B e : ℝ)| - 1 := by
        have : (N : ℝ) ≤ ((|minor B e| - 1 : ℤ) : ℝ) := by exact_mod_cast hN_le
        push_cast at this; simpa using this
      have hN_nn : (0 : ℝ) ≤ N := by nlinarith only [hN, hde_posR, hcv_pos, hqR]
      apply le_of_mul_le_mul_left _ hde_posR
      rw [hN]
      nlinarith only [hqR, hq_le_D, hgd, hN_leR, hN_nn]
  · -- SUBCASE 2A
    push Not at hex_q
    have h2q_all : ∀ fS : Fin (r' + 1) → Fin m, |minor M (combine fS)| = 0 ∨ |minor M (combine fS)| = 2 * q := by
      intro fS
      rcases hbi (combine fS) with h0 | hq' | h2q'
      · exact Or.inl h0
      · exact (hex_q fS hq').elim
      · exact Or.inr h2q'
    have hfS_star_2q : |minor M (combine fS_star)| = 2 * q :=
      (h2q_all fS_star).resolve_left (fun h0 => hfS_star_nz (abs_eq_zero.mp h0))
    have h2q_le_D : (2 * q : ℤ) ≤ D := by have := hc (combine fS_star); rw [← hfS_star_2q]; exact this
    have h2q_dvd_C : (2 * q) ∣ C.det := hC_dvd (2 * q) fun fS => by
      rcases h2q_all fS with h0 | h2q'
      · rw [abs_eq_zero.mp h0]; exact dvd_zero _
      · rcases abs_eq (by omega : 0 ≤ 2 * q) |>.mp h2q' with h' | h'
        · rw [h']
        · rw [h']; exact dvd_neg.mpr dvd_rfl
    have hC_abs_2q : |C.det| = 2 * q := by
      obtain ⟨I_s, hIs⟩ := hgale_from_fS fS_star hfS_star_inj
      rw [hfS_star_2q] at hIs
      have hposC : 0 < |C.det| := by
        by_contra hle0
        have h0 : |C.det| = 0 := by have := abs_nonneg C.det; omega
        rw [h0, zero_mul] at hIs; omega
      have h2q_dvd_abs : (2 * q) ∣ |C.det| := by
        obtain ⟨u, hu⟩ := h2q_dvd_C; rw [hu, abs_mul, abs_of_pos (by omega : 0 < 2 * q)]; exact dvd_mul_right _ _
      have hge_2q : 2 * q ≤ |C.det| := Int.le_of_dvd hposC h2q_dvd_abs
      have hposA : 1 ≤ |(A.submatrix I_s id).det| := by
        by_contra hlt1
        have h0 : |(A.submatrix I_s id).det| = 0 := by have := abs_nonneg (A.submatrix I_s id).det; omega
        rw [h0, mul_zero] at hIs; omega
      nlinarith only [hIs, hposC, hge_2q, hposA]
    have hA_uni : ∀ I : Fin k → Fin m, |(A.submatrix I id).det| ≤ 1 := by
      intro I
      rcases hgale_from_I I with h0 | ⟨fS, hfS⟩
      · rw [h0, abs_zero]; norm_num
      · rw [hC_abs_2q] at hfS
        rcases h2q_all fS with h0 | h2q'
        · rw [h0] at hfS; nlinarith only [hfS, hq]
        · rw [h2q'] at hfS; nlinarith only [hfS, hq]
    obtain ⟨z₀, hcz0, hBz0⟩ := case2_cramer_z0 hr'_le B c S emb hemb_mem hemb_inj e_out hB_dep fS_star (2 * q) (by omega) hfS_star_2q
    have hcv_lt_2q : ∑ j, (c j : ℝ) * v j < (2 * q : ℤ) := by
      by_contra hge; push Not at hge
      let scale : ℝ := ((2 * q : ℤ) : ℝ) / (∑ j, (c j : ℝ) * v j)
      have h2qR : (0 : ℝ) < (2 * q : ℤ) := by exact_mod_cast (show 0 < 2 * q by omega)
      have hsc_pos : 0 < scale := div_pos h2qR hcv_pos
      have hsc_le1 : scale ≤ 1 := (div_le_one hcv_pos).mpr hge
      obtain ⟨t₀, ht₀⟩ := hbuild_t0 z₀ (2 * q) scale hcz0 hBz0 (div_mul_cancel₀ _ hcv_pos.ne')
      let b2 : Fin (m + m) → ℤ := fun i =>
        if h : i.val < m then ⌈vS ⟨i.val, h⟩⌉ - z₀ ⟨i.val, h⟩ else z₀ ⟨i.val - m, by omega⟩
      have ht₀_feas : ∀ i ∈ (Finset.univ : Finset (Fin (m + m))),
          ∑ j : Fin k, (A2 i j : ℝ) * t₀ j ≤ b2 i := by
        intro i _
        by_cases hi : i.val < m
        · let a : Fin m := ⟨i.val, hi⟩
          simp only [A2, b2, Matrix.of_apply, dif_pos hi]
          rw [← ht₀ a]; push_cast
          have h1 : scale * vS a ≤ vS a := by nlinarith only [hsc_le1, hvS_pos a]
          linarith only [h1, Int.le_ceil (vS a)]
        · let a : Fin m := ⟨i.val - m, by omega⟩
          simp only [A2, b2, Matrix.of_apply, dif_neg hi, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
          rw [← ht₀ a]
          have h1 : 0 ≤ scale * vS a := mul_nonneg hsc_pos.le (hvS_pos a).le
          linarith only [h1]
      obtain ⟨t_int, ht_int⟩ := unimodular_int_point A2 b2 Finset.univ
        (fun I _ => stack_neg_minor_le A 1 hA_uni I) (hA2_bdd b2) t₀ ht₀_feas
      exact hcontra_int z₀ (2 * q) (by omega) hcz0 hBz0 ⟨t_int, fun i => ht_int i (Finset.mem_univ i)⟩
    have hdiv_2q : ∃ N : ℤ, (|(minor B e : ℝ)|) * (∑ j, (c j : ℝ) * v j) = ((2 * q : ℤ) : ℝ) * (N : ℝ) := by
      have hcs : (minor B e : ℝ) * (∑ j, (c j : ℝ) * v j) =
          ∑ j ∈ (Finset.univ \ Finset.univ.image e), (minor M (Fin.cons j e) : ℝ) * v j :=
        cramer_sum hv c e
      choose u hu using he_in
      have hsum_dvd : (2 * q) ∣ ∑ j ∈ (Finset.univ \ Finset.univ.image e) ∩ S,
          minor M (Fin.cons j e) * (if hj : j ∈ (Finset.univ \ Finset.univ.image e) then u j hj else 0) := by
        apply Finset.dvd_sum; intro j hj
        apply dvd_mul_of_dvd_left
        obtain ⟨fS, hfS_eq⟩ := hcons_perm j hj
        rcases h2q_all fS with h0 | h2q'
        · rw [h0] at hfS_eq; rw [abs_eq_zero.mp hfS_eq]; exact dvd_zero _
        · rw [h2q'] at hfS_eq
          rcases abs_eq (by omega : 0 ≤ 2 * q) |>.mp hfS_eq with h' | h'
          · rw [h']
          · rw [h']; exact dvd_neg.mpr dvd_rfl
      obtain ⟨N, hN⟩ := hsum_dvd
      have hcs_eq : (minor B e : ℝ) * (∑ j, (c j : ℝ) * v j) = ((2 * q : ℤ) : ℝ) * (N : ℝ) := by
        rw [hcs]
        have hsub_S : ∑ j ∈ (Finset.univ \ Finset.univ.image e), (minor M (Fin.cons j e) : ℝ) * v j =
            ∑ j ∈ (Finset.univ \ Finset.univ.image e) ∩ S, (minor M (Fin.cons j e) : ℝ) * v j := by
          symm; apply Finset.sum_subset Finset.inter_subset_left
          intro j hj hnot
          have hjS : j ∉ S := fun h => hnot (Finset.mem_inter.mpr ⟨hj, h⟩)
          rw [hv_zero_out j hjS, mul_zero]
        rw [hsub_S]
        have hR : ∑ j ∈ (Finset.univ \ Finset.univ.image e) ∩ S, (minor M (Fin.cons j e) : ℝ) * v j =
            ((∑ j ∈ (Finset.univ \ Finset.univ.image e) ∩ S,
              minor M (Fin.cons j e) * (if hj : j ∈ (Finset.univ \ Finset.univ.image e) then u j hj else 0) : ℤ) : ℝ) := by
          push_cast; apply Finset.sum_congr rfl; intro j hj
          have hj1 : j ∈ (Finset.univ \ Finset.univ.image e) := (Finset.mem_inter.mp hj).1
          rw [dif_pos hj1, hu j hj1]
        rw [hR, hN]; push_cast; ring
      rcases le_total 0 (minor B e) with hnn | hnp
      · exact ⟨N, by rw [abs_of_nonneg (by exact_mod_cast hnn)]; exact hcs_eq⟩
      · exact ⟨-N, by rw [abs_of_nonpos (by exact_mod_cast hnp)]; push_cast at hcs_eq ⊢; linarith only [hcs_eq]⟩
    obtain ⟨N, hN⟩ := hdiv_2q
    have hde_posR : (0 : ℝ) < |(minor B e : ℝ)| := abs_pos.mpr (by exact_mod_cast he_nz)
    have h2q_posR : (0 : ℝ) < (2 * q : ℤ) := by exact_mod_cast (show 0 < 2 * q by omega)
    have hN_lt : N < |minor B e| := by
      have h1 : ((2 * q : ℤ) : ℝ) * (N : ℝ) < ((2 * q : ℤ) : ℝ) * (|minor B e| : ℝ) := by
        have habs_cast : (|minor B e| : ℝ) = |(minor B e : ℝ)| := by exact_mod_cast rfl
        rw [← hN, habs_cast]; nlinarith only [hcv_lt_2q, hde_posR]
      have h2 : (N : ℝ) < (|minor B e| : ℝ) := lt_of_mul_lt_mul_left h1 h2q_posR.le
      exact_mod_cast h2
    have hN_le : N ≤ |minor B e| - 1 := by omega
    have h2q_le_DR : ((2 * q : ℤ) : ℝ) ≤ D := by exact_mod_cast h2q_le_D
    have hgd : (g : ℝ) * |(minor B e : ℝ)| ≤ D := by exact_mod_cast hb e
    have hN_leR : (N : ℝ) ≤ |(minor B e : ℝ)| - 1 := by
      have : (N : ℝ) ≤ ((|minor B e| - 1 : ℤ) : ℝ) := by exact_mod_cast hN_le
      push_cast at this; simpa using this
    have hN_nn : (0 : ℝ) ≤ N := by nlinarith only [hN, hde_posR, hcv_pos, h2q_posR]
    apply le_of_mul_le_mul_left _ hde_posR
    rw [hN]
    nlinarith only [h2q_posR, h2q_le_DR, hgd, hN_leR, hN_nn]

/-! ### Final Theorem -/

theorem main : OMA.R_g_ip_proximity_delta_minus_1_R2_H3_R1.H3 := by
  intro r s g D B c _hg hle hr hb hc v hv hi ha _hr2 _hs hpair
  obtain ⟨B', c', v', hB_abs, hM_abs, hr', hb', hc', hv_nn, hcv_eq, hv', hi', ha'⟩ :=
    reduce_nonneg B c v hr hb hc hv hi ha
  rw [← hcv_eq]
  rcases hpair with ⟨q, hq, hbiB⟩ | ⟨q, hq, hbiM⟩
  · exact case1_bimodular_B B' c' v' hle hr' hb' hc' hv_nn hv' hi' ha' hq
      (fun f => by rw [hB_abs f]; exact hbiB f)
  · exact case2_bimodular_M B' c' v' hle hr' hb' hc' hv_nn hv' hi' ha' hq
      (fun f => by rw [hM_abs f]; exact hbiM f)

end OMA.IPProximityR2H3R1H3

theorem OMA.solution : OMA.R_g_ip_proximity_delta_minus_1_R2_H3_R1.H3 :=
  OMA.IPProximityR2H3R1H3.main
