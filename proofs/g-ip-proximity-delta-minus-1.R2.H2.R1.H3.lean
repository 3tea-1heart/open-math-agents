import OMAReductions.R_g_ip_proximity_delta_minus_1_R2_H2_R1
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
# Proof of `g-ip-proximity-delta-minus-1.R2.H2.R1.H3`

Author: Xavier Butler (with AI research assistance)

Two-magnitude (`|minor B e| ∈ {0, d, f}`) Hilbert-basis atom bound:
- Support-restricted Gale duality and elementary low-kernel bound (`k ≤ 2`).
- Case A (`d = f`): unimodularity forces `k = 1`.
- Case B (`f = 2d`, bimodular `B`): non-trivial vertex extraction on the atom spindle
  combined with the bimodular ray theorem (`bimodular_ray_exists`).
- Case C (`0 < d < f, f ≠ 2d`, non-bimodular two-magnitude `B`): rank-1 decomposition
  `D = D₀ + λ u vᵀ`, single-pivot inductive proof that `[[D₀, u], [vᵀ, 0]]` is totally
  unimodular, and Cramer vertex bound on the bounded slice polytope `Q_S`.
-/

namespace OMA.IPProximityR2H2R1H3

open OMA.S_g_ip_proximity_delta_minus_1
open OMA.R_g_ip_proximity_delta_minus_1_R2_H2_R1
open Matrix

/-! ### Section 1: Core Matrix, Basis, PID Splitting, Vertex Pushing, and Bimodular Ray Helpers -/

private def augment {r s : ℕ} (c : Fin s → ℤ) (B : Matrix (Fin r) (Fin s) ℤ) :
    Matrix (Fin (r + 1)) (Fin s) ℤ :=
  Matrix.of (Fin.cons c (fun i => B i))

section BasisHelpers
variable {r s : ℕ} {B : Matrix (Fin r) (Fin s) ℤ} {e : Fin r → Fin s} {f : Fin (r + 1) → Fin s} {v : Fin s → ℝ}
private lemma mem_out {j : Fin s} : j ∈ (Finset.univ \ Finset.univ.image e) ↔ j ∉ Set.range e := by
  simp [Set.mem_range]

private lemma minor_inj (he : minor B e ≠ 0) : Function.Injective e := by
  intro i j h
  by_contra hh
  apply he
  unfold minor
  apply Matrix.det_zero_of_column_eq hh
  intro k
  simp [h]

private lemma outside_card (he : minor B e ≠ 0) : ((Finset.univ \ Finset.univ.image e)).card = s - r := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_image_of_injective _ (minor_inj he)]
  simp

private lemma cof0 (B : Matrix (Fin r) (Fin s) ℤ) (e : Fin r → Fin s) (j : Fin s) :
    ((-1 : ℤ) ^ (0 : Fin (r + 1)).val * minor B ((Fin.cons j e : Fin (r + 1) → Fin s) ∘ (0 : Fin (r + 1)).succAbove)) = minor B e := by
  have h : (Fin.cons j e : Fin (r + 1) → Fin s) ∘ Fin.succ = e := by
    funext i
    simp
  simp [h]

private lemma step_at (hf : Function.Injective f) (B : Matrix (Fin r) (Fin s) ℤ)
    (i : Fin (r + 1)) : (∑ l : Fin (r + 1), if f l = (f i) then (-1 : ℤ) ^ l.val * minor B (f ∘ l.succAbove) else 0) = ((-1 : ℤ) ^ i.val * minor B (f ∘ i.succAbove)) := by
  simp [hf.eq_iff]

private lemma step_zero {k : Fin s} (hk : k ∉ Set.range f) (B : Matrix (Fin r) (Fin s) ℤ) :
    (∑ l : Fin (r + 1), if f l = k then (-1 : ℤ) ^ l.val * minor B (f ∘ l.succAbove) else 0) = 0 := by
  have h : ∀ i, f i ≠ k := fun i hi => hk ⟨i, hi⟩
  simp [h]

private lemma step_price (B : Matrix (Fin r) (Fin s) ℤ) (c : Fin s → ℤ)
    (f : Fin (r + 1) → Fin s) :
    ∑ k, c k * (∑ l : Fin (r + 1), if f l = k then (-1 : ℤ) ^ l.val * minor B (f ∘ l.succAbove) else 0) = minor (Matrix.of (Fin.cons c (fun i => B i))) f := by
  unfold minor
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Matrix.det_succ_row_zero]
  apply Finset.sum_congr rfl
  intro i _
  have h :
      ((Matrix.of (Fin.cons c (fun i => B i))).submatrix id f).submatrix Fin.succ i.succAbove =
        B.submatrix id (f ∘ i.succAbove) := by
    ext a b
    simp
  rw [h]
  simp [mul_ite, mul_comm, mul_assoc]

private lemma step_ker (B : Matrix (Fin r) (Fin s) ℤ) (f : Fin (r + 1) → Fin s) :
    ∀ i, ∑ j, B i j * (∑ l : Fin (r + 1), if f l = j then (-1 : ℤ) ^ l.val * minor B (f ∘ l.succAbove) else 0) = 0 := by
  intro i
  rw [step_price B (B i) f]
  unfold minor
  apply Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i)
  funext j
  simp

private lemma step_ker_real (B : Matrix (Fin r) (Fin s) ℤ) (f : Fin (r + 1) → Fin s) :
    ∀ i, ∑ j, (B i j : ℝ) * (((∑ l : Fin (r + 1), if f l = j then (-1 : ℤ) ^ l.val * minor B (f ∘ l.succAbove) else 0 : ℤ) : ℝ)) = 0 := by
  intro i
  exact_mod_cast step_ker B f i

private lemma border_eq (B : Matrix (Fin r) (Fin s) ℤ) (c : Fin s → ℤ)
    (e : Fin r → Fin s) (j : Fin s) :
    minor (Matrix.of (Fin.cons c (fun i => B i))) (Fin.cons j e) =
      ∑ i : Fin (r + 1), ((Matrix.of (Fin.cons c (fun i => B i))) i j) *
        ((-1 : ℤ) ^ i.val * ((Matrix.of (Fin.cons c (fun i => B i))).submatrix i.succAbove e).det) := by
  unfold minor
  rw [Matrix.det_succ_column_zero]
  apply Finset.sum_congr rfl
  intro i _
  have h :
      ((Matrix.of (Fin.cons c (fun i => B i))).submatrix id (Fin.cons j e)).submatrix i.succAbove Fin.succ =
        (Matrix.of (Fin.cons c (fun i => B i))).submatrix i.succAbove e := by
    ext a b
    simp
  rw [h]
  simp [mul_assoc, mul_left_comm]

private lemma border_zero (B : Matrix (Fin r) (Fin s) ℤ) (c : Fin s → ℤ)
    (e : Fin r → Fin s) {j : Fin s} (hj : j ∈ Set.range e) :
    minor (Matrix.of (Fin.cons c (fun i => B i))) (Fin.cons j e) = 0 := by
  obtain ⟨i, rfl⟩ := hj
  unfold minor
  apply Matrix.det_zero_of_column_eq (Fin.succ_ne_zero i)
  intro k
  simp

private lemma cramer_sum (hv : ∀ i, ∑ j, (B i j : ℝ) * v j = 0) (c : Fin s → ℤ) (e : Fin r → Fin s) :
    (minor B e : ℝ) * (∑ j, (c j : ℝ) * v j) =
      ∑ j ∈ (Finset.univ \ Finset.univ.image e), (minor (Matrix.of (Fin.cons c (fun i => B i))) (Fin.cons j e) : ℝ) * v j := by
  classical
  symm
  have vanish : ∀ j ∈ (Finset.univ : Finset (Fin s)), j ∉ (Finset.univ \ Finset.univ.image e) →
      (minor (Matrix.of (Fin.cons c (fun i => B i))) (Fin.cons j e) : ℝ) * v j = 0 := by
    intro j _ hj
    have h : j ∈ Set.range e := by simpa only [mem_out, not_not] using hj
    rw [border_zero B c e h, Int.cast_zero, zero_mul]
  rw [Finset.sum_subset (Finset.subset_univ _) vanish]
  let t : Fin (r + 1) → ℤ :=
    fun i => (-1 : ℤ) ^ i.val * ((Matrix.of (Fin.cons c (fun i => B i))).submatrix i.succAbove e).det
  have z : t 0 = minor B e := by
    have h : (Matrix.of (Fin.cons c (fun i => B i))).submatrix (0 : Fin (r + 1)).succAbove e =
        B.submatrix id e := by
      ext a b
      simp
    simp only [t, h, Fin.val_zero, pow_zero, one_mul, minor]
  simp only [border_eq, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  have term (i : Fin (r + 1)) :
      (∑ j, (((Matrix.of (Fin.cons c (fun i => B i))) i j : ℝ) * (t i : ℝ)) * v j) =
        (t i : ℝ) * ∑ j, ((Matrix.of (Fin.cons c (fun i => B i))) i j : ℝ) * v j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have recast (i : Fin (r + 1)) :
      (((-1 : ℤ) ^ i.val : ℤ) : ℝ) *
        (((Matrix.of (Fin.cons c (fun i => B i))).submatrix i.succAbove e).det : ℝ) = (t i : ℝ) := by
    simp only [t, Int.cast_mul]
  simp_rw [recast, term]
  rw [Fin.sum_univ_succ, z]
  have tail (i : Fin r) : (∑ j, ((Matrix.of (Fin.cons c (fun i => B i))) i.succ j : ℝ) * v j) = 0 := by
    simpa  using hv i
  simp only [tail, mul_zero, Finset.sum_const_zero, add_zero]
  simp

private lemma coord_sum (hv : ∀ i, ∑ j, (B i j : ℝ) * v j = 0) (e : Fin r → Fin s) (k : Fin s) :
    (minor B e : ℝ) * v k =
      ∑ j ∈ (Finset.univ \ Finset.univ.image e), ((∑ l : Fin (r + 1), if (Fin.cons j e : Fin (r + 1) → Fin s) l = k then (-1 : ℤ) ^ l.val * minor B ((Fin.cons j e : Fin (r + 1) → Fin s) ∘ l.succAbove) else 0 : ℤ) : ℝ) * v j := by
  let a : Fin s → ℤ := fun i => if i = k then 1 else 0
  have h (j : Fin s) : minor ((Matrix.of (Fin.cons a (fun i => B i)))) (Fin.cons j e) = (∑ l : Fin (r + 1), if (Fin.cons j e : Fin (r + 1) → Fin s) l = k then (-1 : ℤ) ^ l.val * minor B ((Fin.cons j e : Fin (r + 1) → Fin s) ∘ l.succAbove) else 0) := by
    rw [← step_price]
    simp [a]
  have t := cramer_sum hv a e
  simp_rw [h] at t
  simpa [a] using t

private lemma out_exchange {j : Fin s} {i : Fin (r + 1)} {k : Fin s}
    (hk : k ∈ (Finset.univ \ Finset.univ.image ((Fin.cons j e : Fin (r + 1) → Fin s) ∘ i.succAbove)))
    (hne : k ≠ (Fin.cons j e : Fin (r + 1) → Fin s) i) :
    k ∈ (Finset.univ \ Finset.univ.image e) ∧ k ≠ j := by
  let t : Fin (r + 1) → Fin s := Fin.cons j e
  have h : k ∉ Set.range t := by
    rintro ⟨p, hp⟩
    have hpi : p ≠ i := by
      rintro rfl
      exact hne hp.symm
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hpi
    apply mem_out.mp hk
    exact ⟨l, show t (i.succAbove l) = k by rw [hl, hp]⟩
  constructor
  · apply mem_out.mpr
    rintro ⟨a, ha⟩
    exact h ⟨a.succ, by simpa [t] using ha⟩
  · rintro rfl
    exact h ⟨0, by simp [t]⟩

private lemma complete_basis (hr : ∃ e, minor B e ≠ 0) (hi : ∀ d : Fin s → ℝ, (∀ i, ∑ j, (B i j : ℝ) * d j = 0) →
    (∀ j, (∃ a : ℤ, v j = a) → d j = 0) → d = 0) :
    ∃ e, minor B e ≠ 0 ∧ ∀ j ∈ (Finset.univ \ Finset.univ.image e), (∃ a : ℤ, (v j) = a) := by
  classical
  let bad := fun e : Fin r → Fin s => ((Finset.univ \ Finset.univ.image e)).filter fun j => ¬ (∃ a : ℤ, (v j) = a)
  obtain ⟨e, he, hm⟩ := OMA.R_g_ip_proximity_delta_minus_1_R2.least_weight (fun e => minor B e ≠ 0)
    (fun e => (bad e).card) hr
  refine ⟨e, he, ?_⟩
  intro j hj
  by_contra hjf
  let t : Fin (r + 1) → Fin s := Fin.cons j e
  have ht : Function.Injective t :=
    Fin.cons_injective_of_injective (mem_out.mp hj) (minor_inj he)
  have hn : (fun k => ((∑ l : Fin (r + 1), if t l = k then (-1 : ℤ) ^ l.val * minor B (t ∘ l.succAbove) else 0 : ℤ) : ℝ)) ≠ 0 := by
    intro h
    have hh : ((∑ l : Fin (r + 1), if t l = (t 0) then (-1 : ℤ) ^ l.val * minor B (t ∘ l.succAbove) else 0 : ℤ) : ℝ) = 0 := congrFun h (t 0)
    rw [step_at ht, show ((-1 : ℤ) ^ (0 : Fin (r + 1)).val * minor B (t ∘ (0 : Fin (r + 1)).succAbove)) = minor B e from cof0 B e j] at hh
    exact he (by exact_mod_cast hh)
  have witness : ∃ k, (∃ a : ℤ, (v k) = a) ∧ (∑ l : Fin (r + 1), if t l = k then (-1 : ℤ) ^ l.val * minor B (t ∘ l.succAbove) else 0) ≠ 0 := by
    by_contra hnone
    have hh : ∀ k, (∃ a : ℤ, v k = a) → (∑ l : Fin (r + 1), if t l = k then (-1 : ℤ) ^ l.val * minor B (t ∘ l.succAbove) else 0) = 0 :=
      fun k hk => Classical.byContradiction fun hnz => hnone ⟨k, hk, hnz⟩
    apply hn
    apply hi _ (step_ker_real B t)
    intro k hk
    rw [hh k hk, Int.cast_zero]
  obtain ⟨k, hk, hk'⟩ := witness
  have hmem : k ∈ Set.range t := by
    by_contra hn'
    exact hk' (step_zero hn' B)
  obtain ⟨i, rfl⟩ := hmem
  rw [step_at ht] at hk'
  have he' : minor B (t ∘ i.succAbove) ≠ 0 := by
    intro h
    exact hk' (by simp [h])
  have sub : bad (t ∘ i.succAbove) ⊆ bad e := by
    intro a ha
    obtain ⟨ha, ha'⟩ := Finset.mem_filter.mp ha
    have hne : a ≠ t i := fun eq => ha' (eq.symm ▸ hk)
    exact Finset.mem_filter.mpr ⟨(out_exchange (e := e) (j := j) (i := i) ha hne).1, ha'⟩
  apply (not_lt_of_ge (hm _ he'))
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset sub).mpr
  refine ⟨j, Finset.mem_filter.mpr ⟨hj, hjf⟩, ?_⟩
  intro hbad
  have hne : j ≠ t i := fun eq => hjf (eq.symm ▸ hk)
  exact (out_exchange (e := e) (j := j) (i := i)
    (Finset.mem_filter.mp hbad).1 hne).2 rfl

end BasisHelpers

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

private lemma scale_kernel {r s : ℕ} {B : Matrix (Fin r) (Fin s) ℤ} {x : Fin s → ℝ}
    (hx : ∀ i, ∑ j, (B i j : ℝ) * x j = 0) (t : ℝ) :
    ∀ i, ∑ j, (B i j : ℝ) * (t * x j) = 0 := by
  intro i
  have h : (∑ j, (B i j : ℝ) * (t * x j)) = t * ∑ j, (B i j : ℝ) * x j := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
  rw [h, hx i, mul_zero]

/-- Bimodular ray theorem: for a bimodular matrix `B` (`|minor B f| ∈ {0, q, 2q}`) and a
    nonzero nonnegative vertex `v ∈ ker_ℝ(B)` with no nonzero integral kernel vector in `[0, ⌈v⌉]`,
    there exists a basis `e'` with `|minor B e'| = 2q` and a unique index `j₀ ∉ im(e')` where
    `v j₀ = 1` and `v j = 0` for all other `j ∉ im(e')`. -/
private theorem bimodular_ray_exists {r s : ℕ}
    (B : Matrix (Fin r) (Fin s) ℤ) (v : Fin s → ℝ)
    (hr : ∃ e, minor B e ≠ 0)
    (hv_nn : ∀ j, 0 ≤ v j)
    (hv : ∀ i, ∑ j, (B i j : ℝ) * v j = 0)
    (hi : ∀ d : Fin s → ℝ, (∀ i, ∑ j, (B i j : ℝ) * d j = 0) →
      (∀ j, (∃ a : ℤ, v j = a) → d j = 0) → d = 0)
    (ha : ∀ x : Fin s → ℤ, (∀ i, ∑ j, B i j * x j = 0) →
      (∀ j, 0 ≤ x j ∧ x j ≤ ⌈v j⌉) → x = 0)
    (hv0 : v ≠ 0)
    {q : ℤ} (hq : 0 < q) (hbi : ∀ f, |minor B f| = 0 ∨ |minor B f| = q ∨ |minor B f| = 2 * q) :
    ∃ (e' : Fin r → Fin s) (j₀ : Fin s),
      |minor B e'| = 2 * q ∧ j₀ ∈ (Finset.univ \ Finset.univ.image e') ∧
      v j₀ = 1 ∧ ∀ j ∈ (Finset.univ \ Finset.univ.image e'), j ≠ j₀ → v j = 0 := by
  classical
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
  exact ⟨e', j₀, hdet', hj0_out, by rw [hv_eq_neg_dir j₀, hdir_j0, neg_neg],
    fun j hj hne => by rw [hv_eq_neg_dir j, hdir_out j hj hne, neg_zero]⟩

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


/-! ### Section 2: Support-Restricted Gale Duality and Low-Kernel Bound (`k ≤ 2`) -/

/-- Gale-duality block-determinant identity for `B`:
    `|C_B.det| * |(A.submatrix I id).det| = |minor B combB|`. -/
private lemma gale_pair_B {r s m r' k : ℕ}
    (hr'_le : r' ≤ r) (hk_eq : k = m - r') (hr'_le_m : r' ≤ m)
    (B : Matrix (Fin r) (Fin s) ℤ) (emb : Fin m → Fin s) (e_out : Fin (r - r') → Fin s)
    (U : Matrix (Fin m) (Fin m) ℤ) (hU_det : |U.det| = 1)
    (hU_colK : ∀ (j : Fin m), j.val < k → ∀ i : Fin r, ∑ a : Fin m, B i (emb a) * U a j = 0)
    (I : Fin k → Fin m) (fS : Fin r' → Fin m)
    (hI_inj : Function.Injective I) (hfS_inj : Function.Injective fS)
    (hdisj : Disjoint (Finset.univ.image I) (Finset.univ.image fS)) :
    let BS : Matrix (Fin r) (Fin m) ℤ := B.submatrix id emb
    let A : Matrix (Fin m) (Fin k) ℤ := Matrix.of fun a j => U a ⟨j.val, by omega⟩
    let W : Matrix (Fin m) (Fin r') ℤ := Matrix.of fun a j => U a ⟨k + j.val, by omega⟩
    let C_B : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j =>
      if h : j.val < r' then (BS * W) i ⟨j.val, h⟩ else B i (e_out ⟨j.val - r', by omega⟩)
    let combB : Fin r → Fin s := fun l =>
      if h : l.val < r' then emb (fS ⟨l.val, h⟩) else e_out ⟨l.val - r', by omega⟩
    |C_B.det| * |(A.submatrix I id).det| = |minor B combB| := by
  classical
  intro BS A W C_B combB
  have hIF_inj : Function.Injective (Sum.elim I fS) := by
    intro x y hxy
    cases x with
    | inl a₁ =>
      cases y with
      | inl a₂ => exact congrArg Sum.inl (hI_inj hxy)
      | inr b₂ =>
        exfalso
        change I a₁ = fS b₂ at hxy
        have h1 : I a₁ ∈ Finset.univ.image I := Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have h2 : I a₁ ∈ Finset.univ.image fS := by
          rw [hxy]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        exact Finset.disjoint_left.mp hdisj h1 h2
    | inr b₁ =>
      cases y with
      | inl a₂ =>
        exfalso
        change fS b₁ = I a₂ at hxy
        have h1 : I a₂ ∈ Finset.univ.image I := Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have h2 : I a₂ ∈ Finset.univ.image fS := by
          rw [← hxy]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        exact Finset.disjoint_left.mp hdisj h1 h2
      | inr b₂ => exact congrArg Sum.inr (hfS_inj hxy)
  have hcard_eq : Fintype.card (Fin k ⊕ Fin r') = Fintype.card (Fin m) := by simp; omega
  let e_IF : Fin k ⊕ Fin r' ≃ Fin m :=
    Equiv.ofBijective (Sum.elim I fS)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hIF_inj, hcard_eq⟩)
  let e_mid : Fin r ⊕ Fin k ≃ Fin m ⊕ Fin (r - r') :=
    { toFun := fun x => match x with
        | Sum.inl l => if h : l.val < r' then Sum.inl ⟨k + l.val, by omega⟩ else Sum.inr ⟨l.val - r', by omega⟩
        | Sum.inr a => Sum.inl ⟨a.val, by omega⟩
      invFun := fun y => match y with
        | Sum.inl j => if h : j.val < k then Sum.inr ⟨j.val, h⟩ else Sum.inl ⟨j.val - k, by omega⟩
        | Sum.inr b => Sum.inl ⟨r' + b.val, by omega⟩
      left_inv := fun x => by
        cases x with
        | inl l =>
          by_cases h : l.val < r'
          · simp only [dif_pos h]
            have hnot : ¬ k + l.val < k := by omega
            simp only [dif_neg hnot]
            exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
          · simp only [dif_neg h]
            exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
        | inr a => simp [a.isLt]
      right_inv := fun y => by
        cases y with
        | inl j =>
          by_cases h : j.val < k
          · simp [h]
          · simp only [dif_neg h]
            have hlt : j.val - k < r' := by omega
            simp only [dif_pos hlt]
            exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
        | inr b =>
          have hnot : ¬ r' + b.val < r' := by omega
          simp only [dif_neg hnot]
          exact congrArg Sum.inr (Fin.ext (by dsimp; omega)) }
  let L : Matrix (Fin r ⊕ Fin k) (Fin m ⊕ Fin (r - r')) ℤ :=
    Matrix.fromBlocks BS (B.submatrix id e_out)
      (Matrix.of fun a j => if I a = j then 1 else 0) 0
  let R_raw : Matrix (Fin m ⊕ Fin (r - r')) (Fin m ⊕ Fin (r - r')) ℤ := Matrix.fromBlocks U 0 0 1
  let R : Matrix (Fin m ⊕ Fin (r - r')) (Fin r ⊕ Fin k) ℤ := R_raw.submatrix id e_mid
  have hLR : L * R = Matrix.fromBlocks C_B 0 (Matrix.of fun a l =>
      if h : l.val < r' then W (I a) ⟨l.val, h⟩ else 0) (A.submatrix I id) := by
    ext row col
    cases row with
    | inl i =>
      cases col with
      | inl l =>
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, L, R, R_raw, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.submatrix_apply, id]
        by_cases hl : l.val < r'
        · simp only [e_mid, Equiv.coe_fn_mk, dif_pos hl, Matrix.fromBlocks_apply₁₁,
            Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
            C_B, Matrix.of_apply, Matrix.mul_apply, W]
        · simp only [e_mid, Equiv.coe_fn_mk, dif_neg hl, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add,
            C_B, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one]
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
        by_cases hl : l.val < r'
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
  have hdet1 : |(L * R).det| = |C_B.det| * |(A.submatrix I id).det| := by
    rw [hLR, Matrix.det_fromBlocks_zero₁₂, abs_mul]
  let L_sq : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℤ := L.submatrix id e_mid
  let R_sq : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℤ := R_raw.submatrix e_mid e_mid
  have hmul_sq : L * R = L_sq * R_sq := by
    ext x y
    simp only [Matrix.mul_apply, L_sq, R_sq, R, Matrix.submatrix_apply, id]
    exact (Equiv.sum_comp e_mid (fun z => L x z * R_raw z (e_mid y))).symm
  have hdet_Rsq : |R_sq.det| = 1 := by
    rw [show R_sq.det = R_raw.det from Matrix.det_submatrix_equiv_self e_mid R_raw,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
    exact hU_det
  let e_IF_full : Fin r ⊕ Fin k ≃ Fin m ⊕ Fin (r - r') :=
    { toFun := fun x => match x with
        | Sum.inl l => if h : l.val < r' then Sum.inl (fS ⟨l.val, h⟩) else Sum.inr ⟨l.val - r', by omega⟩
        | Sum.inr a => Sum.inl (I a)
      invFun := fun y => match y with
        | Sum.inl j => match e_IF.symm j with
          | Sum.inl a => Sum.inr a
          | Sum.inr b => Sum.inl ⟨b.val, by omega⟩
        | Sum.inr b => Sum.inl ⟨r' + b.val, by omega⟩
      left_inv := fun x => by
        cases x with
        | inl l =>
          by_cases h : l.val < r'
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
          have hnot : ¬ r' + b.val < r' := by omega
          simp only [dif_neg hnot]
          exact congrArg Sum.inr (Fin.ext (by dsimp; omega)) }
  let σ_col : Equiv.Perm (Fin r ⊕ Fin k) := e_IF_full.trans e_mid.symm
  have hL_perm : L_sq.submatrix id σ_col =
      Matrix.fromBlocks (B.submatrix id combB) (B.submatrix id (emb ∘ I)) 0 1 := by
    ext row col
    have he_eq : e_mid (σ_col col) = e_IF_full col := e_mid.apply_symm_apply (e_IF_full col)
    simp only [L_sq, Matrix.submatrix_apply, id, he_eq]
    cases row with
    | inl i =>
      cases col with
      | inl l =>
        by_cases hl : l.val < r'
        · simp only [L, e_IF_full, Equiv.coe_fn_mk, dif_pos hl, Matrix.fromBlocks_apply₁₁,
            combB, BS, Matrix.submatrix_apply, id]
        · simp only [L, e_IF_full, Equiv.coe_fn_mk, dif_neg hl, Matrix.fromBlocks_apply₁₁,
            Matrix.fromBlocks_apply₁₂, combB, Matrix.submatrix_apply, id]
      | inr a =>
        simp only [L, e_IF_full, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          BS, Matrix.submatrix_apply, id, Function.comp_apply]
    | inr a =>
      cases col with
      | inl l =>
        by_cases hl : l.val < r'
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
  have hdet_Lsq : |L_sq.det| = |minor B combB| := by
    have h1 : |(L_sq.submatrix id σ_col).det| = |L_sq.det| := by
      rw [Matrix.det_permute', abs_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ_col) with h | h <;> simp [h]
    rw [← h1, hL_perm, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    rfl
  rw [← hdet1, hmul_sq, Matrix.det_mul, abs_mul, hdet_Lsq, hdet_Rsq, mul_one]

/-- Gale-duality block-determinant identity for `M = [c; B]`:
    `|C_B.det| * |[γ; A_J].det| = |minor (augment c B) combM|`. -/
private lemma gale_pair_M {r s m r' k' : ℕ}
    (hr'_le : r' ≤ r) (hk_eq : k' + 1 = m - r') (hr'_le_m : r' ≤ m)
    (B : Matrix (Fin r) (Fin s) ℤ) (c : Fin s → ℤ)
    (emb : Fin m → Fin s) (e_out : Fin (r - r') → Fin s)
    (U : Matrix (Fin m) (Fin m) ℤ) (hU_det : |U.det| = 1)
    (hU_colK : ∀ (j : Fin m), j.val < k' + 1 → ∀ i : Fin r, ∑ a : Fin m, B i (emb a) * U a j = 0)
    (J : Fin k' → Fin m) (fS : Fin (r' + 1) → Fin m)
    (hJ_inj : Function.Injective J) (hfS_inj : Function.Injective fS)
    (hdisj : Disjoint (Finset.univ.image J) (Finset.univ.image fS)) :
    let BS : Matrix (Fin r) (Fin m) ℤ := B.submatrix id emb
    let A : Matrix (Fin m) (Fin (k' + 1)) ℤ := Matrix.of fun a j => U a ⟨j.val, by omega⟩
    let W : Matrix (Fin m) (Fin r') ℤ := Matrix.of fun a j => U a ⟨(k' + 1) + j.val, by omega⟩
    let C_B : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j =>
      if h : j.val < r' then (BS * W) i ⟨j.val, h⟩ else B i (e_out ⟨j.val - r', by omega⟩)
    let γ : Fin (k' + 1) → ℤ := fun j => ∑ a : Fin m, c (emb a) * A a j
    let G : Matrix (Fin (k' + 1)) (Fin (k' + 1)) ℤ := Matrix.of (Fin.cons γ (fun b => A (J b)))
    let combM : Fin (r + 1) → Fin s := fun l =>
      if h : l.val < r' + 1 then emb (fS ⟨l.val, h⟩) else e_out ⟨l.val - (r' + 1), by omega⟩
    |C_B.det| * |G.det| = |minor (augment c B) combM| := by
  classical
  intro BS A W C_B γ G combM
  let M : Matrix (Fin (r + 1)) (Fin s) ℤ := augment c B
  have hJF_inj : Function.Injective (Sum.elim J fS) := by
    intro x y hxy
    cases x with
    | inl a₁ =>
      cases y with
      | inl a₂ => exact congrArg Sum.inl (hJ_inj hxy)
      | inr b₂ =>
        exfalso
        change J a₁ = fS b₂ at hxy
        have h1 : J a₁ ∈ Finset.univ.image J := Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have h2 : J a₁ ∈ Finset.univ.image fS := by
          rw [hxy]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        exact Finset.disjoint_left.mp hdisj h1 h2
    | inr b₁ =>
      cases y with
      | inl a₂ =>
        exfalso
        change fS b₁ = J a₂ at hxy
        have h1 : J a₂ ∈ Finset.univ.image J := Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have h2 : J a₂ ∈ Finset.univ.image fS := by
          rw [← hxy]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        exact Finset.disjoint_left.mp hdisj h1 h2
      | inr b₂ => exact congrArg Sum.inr (hfS_inj hxy)
  have hcard_eq : Fintype.card (Fin k' ⊕ Fin (r' + 1)) = Fintype.card (Fin m) := by simp; omega
  let e_JF : Fin k' ⊕ Fin (r' + 1) ≃ Fin m :=
    Equiv.ofBijective (Sum.elim J fS)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hJF_inj, hcard_eq⟩)
  let e_mid : Fin r ⊕ Fin (k' + 1) ≃ Fin m ⊕ Fin (r - r') :=
    { toFun := fun x => match x with
        | Sum.inl l => if h : l.val < r' then Sum.inl ⟨(k' + 1) + l.val, by omega⟩ else Sum.inr ⟨l.val - r', by omega⟩
        | Sum.inr a => Sum.inl ⟨a.val, by omega⟩
      invFun := fun y => match y with
        | Sum.inl j => if h : j.val < k' + 1 then Sum.inr ⟨j.val, h⟩ else Sum.inl ⟨j.val - (k' + 1), by omega⟩
        | Sum.inr b => Sum.inl ⟨r' + b.val, by omega⟩
      left_inv := fun x => by
        cases x with
        | inl l =>
          by_cases h : l.val < r'
          · simp only [dif_pos h]
            have hnot : ¬ (k' + 1) + l.val < k' + 1 := by omega
            simp only [dif_neg hnot]
            exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
          · simp only [dif_neg h]
            exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
        | inr a => simp [a.isLt]
      right_inv := fun y => by
        cases y with
        | inl j =>
          by_cases h : j.val < k' + 1
          · simp [h]
          · simp only [dif_neg h]
            have hlt : j.val - (k' + 1) < r' := by omega
            simp only [dif_pos hlt]
            exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
        | inr b =>
          have hnot : ¬ r' + b.val < r' := by omega
          simp only [dif_neg hnot]
          exact congrArg Sum.inr (Fin.ext (by dsimp; omega)) }
  let L_bl : Matrix (Fin (k' + 1)) (Fin m) ℤ :=
    Matrix.of (Fin.cons (fun j => c (emb j)) (fun b j => if J b = j then 1 else 0))
  let L_br : Matrix (Fin (k' + 1)) (Fin (r - r')) ℤ :=
    Matrix.of (Fin.cons (fun b => c (e_out b)) (fun _ _ => 0))
  let L : Matrix (Fin r ⊕ Fin (k' + 1)) (Fin m ⊕ Fin (r - r')) ℤ :=
    Matrix.fromBlocks BS (B.submatrix id e_out) L_bl L_br
  let R_raw : Matrix (Fin m ⊕ Fin (r - r')) (Fin m ⊕ Fin (r - r')) ℤ := Matrix.fromBlocks U 0 0 1
  let R : Matrix (Fin m ⊕ Fin (r - r')) (Fin r ⊕ Fin (k' + 1)) ℤ := R_raw.submatrix id e_mid
  let LR_bl : Matrix (Fin (k' + 1)) (Fin r) ℤ := Matrix.of fun a l => (L * R) (Sum.inr a) (Sum.inl l)
  have hLR : L * R = Matrix.fromBlocks C_B 0 LR_bl G := by
    ext row col
    cases row with
    | inl i =>
      cases col with
      | inl l =>
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, L, R, R_raw, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.submatrix_apply, id]
        by_cases hl : l.val < r'
        · simp only [e_mid, Equiv.coe_fn_mk, dif_pos hl, Matrix.fromBlocks_apply₁₁,
            Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
            C_B, Matrix.of_apply, Matrix.mul_apply, W]
        · simp only [e_mid, Equiv.coe_fn_mk, dif_neg hl, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add,
            C_B, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one]
          simp
      | inr b =>
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, L, R, R_raw, e_mid, Equiv.coe_fn_mk,
          Matrix.submatrix_apply, id, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
        exact hU_colK ⟨b.val, by omega⟩ b.isLt i
    | inr a =>
      cases col with
      | inl l => simp [LR_bl]
      | inr b =>
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, L, R, R_raw, e_mid, Equiv.coe_fn_mk,
          Matrix.submatrix_apply, id, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
        refine Fin.cases ?_ (fun a' => ?_) a
        · simp [L_bl, G, γ, A]
        · simp [L_bl, G, A]
  have hdet1 : |(L * R).det| = |C_B.det| * |G.det| := by
    rw [hLR, Matrix.det_fromBlocks_zero₁₂, abs_mul]
  let L_sq : Matrix (Fin r ⊕ Fin (k' + 1)) (Fin r ⊕ Fin (k' + 1)) ℤ := L.submatrix id e_mid
  let R_sq : Matrix (Fin r ⊕ Fin (k' + 1)) (Fin r ⊕ Fin (k' + 1)) ℤ := R_raw.submatrix e_mid e_mid
  have hmul_sq : L * R = L_sq * R_sq := by
    ext x y
    simp only [Matrix.mul_apply, L_sq, R_sq, R, Matrix.submatrix_apply, id]
    exact (Equiv.sum_comp e_mid (fun z => L x z * R_raw z (e_mid y))).symm
  have hdet_Rsq : |R_sq.det| = 1 := by
    rw [show R_sq.det = R_raw.det from Matrix.det_submatrix_equiv_self e_mid R_raw,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
    exact hU_det
  let e_row : Fin (r + 1) ⊕ Fin k' ≃ Fin r ⊕ Fin (k' + 1) :=
    { toFun := fun x => match x with
        | Sum.inl i => Fin.cases (Sum.inr 0) (fun i' => Sum.inl i') i
        | Sum.inr b => Sum.inr b.succ
      invFun := fun y => match y with
        | Sum.inl i' => Sum.inl i'.succ
        | Sum.inr a => Fin.cases (Sum.inl 0) (fun b => Sum.inr b) a
      left_inv := fun x => by
        cases x with
        | inl i => refine Fin.cases ?_ (fun i' => ?_) i <;> simp
        | inr b => simp
      right_inv := fun y => by
        cases y with
        | inl i' => simp
        | inr a => refine Fin.cases ?_ (fun b => ?_) a <;> simp }
  let e_col_M : Fin (r + 1) ⊕ Fin k' ≃ Fin m ⊕ Fin (r - r') :=
    { toFun := fun x => match x with
        | Sum.inl l => if h : l.val < r' + 1 then Sum.inl (fS ⟨l.val, h⟩) else Sum.inr ⟨l.val - (r' + 1), by omega⟩
        | Sum.inr b => Sum.inl (J b)
      invFun := fun y => match y with
        | Sum.inl j => match e_JF.symm j with
          | Sum.inl b => Sum.inr b
          | Sum.inr a => Sum.inl ⟨a.val, by omega⟩
        | Sum.inr b => Sum.inl ⟨(r' + 1) + b.val, by omega⟩
      left_inv := fun x => by
        cases x with
        | inl l =>
          by_cases h : l.val < r' + 1
          · simp only [dif_pos h]
            have he : e_JF.symm (fS ⟨l.val, h⟩) = Sum.inr ⟨l.val, h⟩ := by
              apply e_JF.injective; simp [e_JF]
            rw [he]
          · simp only [dif_neg h]
            exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
        | inr b =>
          have he : e_JF.symm (J b) = Sum.inl b := by apply e_JF.injective; simp [e_JF]
          simp [he]
      right_inv := fun y => by
        cases y with
        | inl j =>
          cases he : e_JF.symm j with
          | inl b =>
            have hj : J b = j := by have := e_JF.apply_symm_apply j; rw [he] at this; simpa [e_JF] using this
            simp only [he, hj]
          | inr a =>
            have hj : fS a = j := by have := e_JF.apply_symm_apply j; rw [he] at this; simpa [e_JF] using this
            simp only [he, dif_pos a.isLt, Fin.eta, hj]
        | inr b =>
          have hnot : ¬ (r' + 1) + b.val < r' + 1 := by omega
          simp only [dif_neg hnot]
          exact congrArg Sum.inr (Fin.ext (by dsimp; omega)) }
  let σ_col : Equiv.Perm (Fin (r + 1) ⊕ Fin k') := (e_col_M.trans e_mid.symm).trans e_row.symm
  have hL_perm : (L_sq.submatrix e_row e_row).submatrix id σ_col =
      Matrix.fromBlocks (M.submatrix id combM) (M.submatrix id (emb ∘ J)) 0 1 := by
    ext row col
    have he_eq : e_mid (e_row (σ_col col)) = e_col_M col := by
      simp [σ_col]
    simp only [L_sq, Matrix.submatrix_apply, id, he_eq]
    cases row with
    | inl i =>
      refine Fin.cases ?_ (fun i' => ?_) i
      · cases col with
        | inl l =>
          by_cases hl : l.val < r' + 1
          · simp only [e_row, e_col_M, Equiv.coe_fn_mk, Fin.cases_zero, dif_pos hl, L, L_bl,
              Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₁₁, Matrix.of_apply, Fin.cons_zero,
              M, augment, combM, Matrix.submatrix_apply, id]
          · simp only [e_row, e_col_M, Equiv.coe_fn_mk, Fin.cases_zero, dif_neg hl, L, L_br,
              Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₁, Matrix.of_apply, Fin.cons_zero,
              M, augment, combM, Matrix.submatrix_apply, id]
        | inr b =>
          simp only [e_row, e_col_M, Equiv.coe_fn_mk, Fin.cases_zero, L, L_bl,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, Fin.cons_zero,
            M, augment, Matrix.submatrix_apply, id, Function.comp_apply]
      · cases col with
        | inl l =>
          by_cases hl : l.val < r' + 1
          · simp only [e_row, e_col_M, Equiv.coe_fn_mk, Fin.cases_succ, dif_pos hl, L, BS,
              Matrix.fromBlocks_apply₁₁, M, augment, combM, Matrix.submatrix_apply, id,
              Matrix.of_apply, Fin.cons_succ]
          · simp only [e_row, e_col_M, Equiv.coe_fn_mk, Fin.cases_succ, dif_neg hl, L,
              Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₁₁, M, augment, combM,
              Matrix.submatrix_apply, id, Matrix.of_apply, Fin.cons_succ]
        | inr b =>
          simp only [e_row, e_col_M, Equiv.coe_fn_mk, Fin.cases_succ, L, BS,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, M, augment,
            Matrix.submatrix_apply, id, Matrix.of_apply, Fin.cons_succ, Function.comp_apply]
    | inr a =>
      cases col with
      | inl l =>
        by_cases hl : l.val < r' + 1
        · simp only [e_row, e_col_M, Equiv.coe_fn_mk, dif_pos hl, L, L_bl,
            Matrix.fromBlocks_apply₂₁, Matrix.of_apply, Fin.cons_succ, Matrix.zero_apply,
            ite_eq_right_iff]
          intro heq
          exfalso
          have h1 : J a ∈ Finset.univ.image J := Finset.mem_image_of_mem _ (Finset.mem_univ _)
          have h2 : J a ∈ Finset.univ.image fS := by
            rw [heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          exact Finset.disjoint_left.mp hdisj h1 h2
        · simp only [e_row, e_col_M, Equiv.coe_fn_mk, dif_neg hl, L, L_br,
            Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₂₁, Matrix.of_apply, Fin.cons_succ,
            Matrix.zero_apply]
      | inr b =>
        simp only [e_row, e_col_M, Equiv.coe_fn_mk, L, L_bl, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Fin.cons_succ, hJ_inj.eq_iff, Matrix.one_apply]
  have hdet_Lsq : |L_sq.det| = |minor M combM| := by
    have h0 : (L_sq.submatrix e_row e_row).det = L_sq.det := Matrix.det_submatrix_equiv_self e_row L_sq
    have h1 : |((L_sq.submatrix e_row e_row).submatrix id σ_col).det| = |(L_sq.submatrix e_row e_row).det| := by
      rw [Matrix.det_permute', abs_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ_col) with h | h <;> simp [h]
    rw [← h0, ← h1, hL_perm, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    rfl
  rw [← hdet1, hmul_sq, Matrix.det_mul, abs_mul, hdet_Lsq, hdet_Rsq, mul_one]

/-- Support-restricted Gale-duality package for any atom `a` of `B`. -/
private structure AtomGale {r s : ℕ} (B : Matrix (Fin r) (Fin s) ℤ) (c a : Fin s → ℤ) where
  S : Finset (Fin s)
  m : ℕ
  r' : ℕ
  k : ℕ
  hm_pos : 0 < m
  hr'_le : r' ≤ r
  hr'_le_m : r' ≤ m
  hk_eq : k = m - r'
  hk_pos : 1 ≤ k
  emb : Fin m → Fin s
  hemb_mem : ∀ j, emb j ∈ S
  hemb_inj : Function.Injective emb
  hemb_surj : ∀ j ∈ S, ∃ l : Fin m, emb l = j
  haS_pos : ∀ j, 0 < a (emb j)
  ha_zero_out : ∀ j, j ∉ S → a j = 0
  e_out : Fin (r - r') → Fin s
  U : Matrix (Fin m) (Fin m) ℤ
  hU_det : |U.det| = 1
  hU_colK : ∀ (j : Fin m), j.val < k → ∀ i : Fin r, ∑ x : Fin m, B i (emb x) * U x j = 0
  hU_memK : ∀ (x : Fin m → ℤ), (∀ i : Fin r, ∑ l : Fin m, B i (emb l) * x l = 0) ↔
    ∀ j : Fin m, k ≤ j.val → (U⁻¹ *ᵥ x) j = 0
  C_B_det : ℤ
  hCB_ne : C_B_det ≠ 0
  t_a : Fin k → ℤ
  hta_ne : t_a ≠ 0
  ha_eq : ∀ j : Fin m, a (emb j) = ∑ l : Fin k, U j ⟨l.val, by omega⟩ * t_a l
  hgale_B : ∀ I : Fin k → Fin m,
    (Matrix.of fun (x : Fin k) (l : Fin k) => U (I x) ⟨l.val, by omega⟩).det = 0 ∨
    ∃ e : Fin r → Fin s,
      |C_B_det| * |(Matrix.of fun (x : Fin k) (l : Fin k) => U (I x) ⟨l.val, by omega⟩).det| = |minor B e|
  hgale_M : ∀ (k' : ℕ) (hk' : k = k' + 1) (J : Fin k' → Fin m), Function.Injective J →
    ∃ E : Fin (r + 1) → Fin s,
      |C_B_det| * |(Matrix.of (Fin.cons (fun l : Fin (k' + 1) => ∑ x : Fin m, c (emb x) * U x ⟨l.val, by omega⟩)
        (fun b (l : Fin (k' + 1)) => U (J b) ⟨l.val, by omega⟩))).det| = |minor (augment c B) E|
  hker_rangeA : ∀ x : Fin m → ℝ, (∀ i : Fin r, ∑ l : Fin m, (B i (emb l) : ℝ) * x l = 0) →
    ∃ t : Fin k → ℝ, ∀ j : Fin m, x j = ∑ l : Fin k, (U j ⟨l.val, by omega⟩ : ℝ) * t l

private noncomputable def extZ {r s : ℕ} {B : Matrix (Fin r) (Fin s) ℤ} {c a : Fin s → ℤ}
    (ag : AtomGale B c a) (w : Fin ag.m → ℤ) : Fin s → ℤ := fun j =>
  if hj : j ∈ ag.S then w (ag.hemb_surj j hj).choose else 0

private lemma extZ_emb {r s : ℕ} {B : Matrix (Fin r) (Fin s) ℤ} {c a : Fin s → ℤ}
    (ag : AtomGale B c a) (w : Fin ag.m → ℤ) (l : Fin ag.m) :
    extZ ag w (ag.emb l) = w l := by
  have hm := ag.hemb_mem l
  have hch : (ag.hemb_surj (ag.emb l) hm).choose = l :=
    ag.hemb_inj (ag.hemb_surj (ag.emb l) hm).choose_spec
  simp only [extZ, dif_pos hm, hch]

private lemma extZ_sum {r s : ℕ} {B : Matrix (Fin r) (Fin s) ℤ} {c a : Fin s → ℤ}
    (ag : AtomGale B c a) (row : Fin s → ℤ) (w : Fin ag.m → ℤ) :
    ∑ j : Fin s, row j * extZ ag w j = ∑ l : Fin ag.m, row (ag.emb l) * w l := by
  classical
  have h1 : ∑ j : Fin s, row j * extZ ag w j = ∑ j ∈ ag.S, row j * extZ ag w j := by
    symm; apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj; simp only [extZ, dif_neg hj, mul_zero]
  rw [h1]; symm
  refine Finset.sum_nbij ag.emb (fun l _ => ag.hemb_mem l) (fun x _ y _ h => ag.hemb_inj h)
    (fun j hj => ⟨(ag.hemb_surj j hj).choose, Finset.mem_coe.mpr (Finset.mem_univ _),
      (ag.hemb_surj j hj).choose_spec⟩)
    (fun l _ => by rw [extZ_emb])

private noncomputable def extR {r s : ℕ} {B : Matrix (Fin r) (Fin s) ℤ} {c a : Fin s → ℤ}
    (ag : AtomGale B c a) (w : Fin ag.m → ℝ) : Fin s → ℝ := fun j =>
  if hj : j ∈ ag.S then w (ag.hemb_surj j hj).choose else 0

private lemma extR_emb {r s : ℕ} {B : Matrix (Fin r) (Fin s) ℤ} {c a : Fin s → ℤ}
    (ag : AtomGale B c a) (w : Fin ag.m → ℝ) (l : Fin ag.m) :
    extR ag w (ag.emb l) = w l := by
  have hm := ag.hemb_mem l
  have hch : (ag.hemb_surj (ag.emb l) hm).choose = l :=
    ag.hemb_inj (ag.hemb_surj (ag.emb l) hm).choose_spec
  simp only [extR, dif_pos hm, hch]

private lemma extR_sum {r s : ℕ} {B : Matrix (Fin r) (Fin s) ℤ} {c a : Fin s → ℤ}
    (ag : AtomGale B c a) (row : Fin s → ℝ) (w : Fin ag.m → ℝ) :
    ∑ j : Fin s, row j * extR ag w j = ∑ l : Fin ag.m, row (ag.emb l) * w l := by
  classical
  have h1 : ∑ j : Fin s, row j * extR ag w j = ∑ j ∈ ag.S, row j * extR ag w j := by
    symm; apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj; simp only [extR, dif_neg hj, mul_zero]
  rw [h1]; symm
  refine Finset.sum_nbij ag.emb (fun l _ => ag.hemb_mem l) (fun x _ y _ h => ag.hemb_inj h)
    (fun j hj => ⟨(ag.hemb_surj j hj).choose, Finset.mem_coe.mpr (Finset.mem_univ _),
      (ag.hemb_surj j hj).choose_spec⟩)
    (fun l _ => by rw [extR_emb])

private lemma build_atom_gale {r s : ℕ} (B : Matrix (Fin r) (Fin s) ℤ) (c a : Fin s → ℤ)
    (hr : ∃ e, minor B e ≠ 0)
    (ha_ker : ∀ i, ∑ j, B i j * a j = 0) (ha_nn : ∀ j, 0 ≤ a j) (ha_nz : a ≠ 0) :
    Nonempty (AtomGale B c a) := by
  classical
  let S : Finset (Fin s) := Finset.univ.filter fun j => 0 < a j
  have hS_ne : S.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    apply ha_nz; funext j
    have hnot : ¬ 0 < a j := fun hp => by
      have : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩
      rw [h] at this; exact Finset.notMem_empty j this
    have := ha_nn j; change a j = 0; omega
  have ha_zero_out : ∀ j, j ∉ S → a j = 0 := fun j hj => by
    have hnot : ¬ 0 < a j := fun hp => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩)
    have := ha_nn j; omega
  let m : ℕ := S.card
  have hm_pos : 0 < m := Finset.card_pos.mpr hS_ne
  let ι : Fin m ≃ S := S.equivFin.symm
  let emb : Fin m → Fin s := fun j => (ι j).1
  have hemb_mem : ∀ j, emb j ∈ S := fun j => (ι j).2
  have hemb_inj : Function.Injective emb := fun x y h => ι.injective (Subtype.ext h)
  have haS_pos : ∀ j, 0 < a (emb j) := fun j => (Finset.mem_filter.mp (hemb_mem j)).2
  let BS : Matrix (Fin r) (Fin m) ℤ := B.submatrix id emb
  -- Pick basis `e_init` maximizing `|(image e) ∩ S|`
  let goodB : Finset (Fin r → Fin s) := Finset.univ.filter fun e => minor B e ≠ 0
  have hgoodB_ne : goodB.Nonempty := by
    obtain ⟨e, he⟩ := hr; exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩⟩
  obtain ⟨e_init, he_init_mem, hmax_inter⟩ :=
    Finset.exists_max_image goodB (fun e => (Finset.univ.image e ∩ S).card) hgoodB_ne
  have he_init : minor B e_init ≠ 0 := (Finset.mem_filter.mp he_init_mem).2
  let r' : ℕ := (Finset.univ.image e_init ∩ S).card
  let E_out : Finset (Fin s) := Finset.univ.image e_init \ S
  have hr'_le : r' ≤ r :=
    (Finset.card_le_card Finset.inter_subset_left).trans (by rw [Finset.card_image_of_injective _ (minor_inj he_init)]; simp)
  have hE_out_card : E_out.card = r - r' := by
    have hcard_e : (Finset.univ.image e_init).card = r := by
      rw [Finset.card_image_of_injective _ (minor_inj he_init)]; simp
    have hunion := Finset.card_sdiff_add_card_inter (Finset.univ.image e_init) S
    dsimp only [E_out, r']; omega
  have hB_dep : ∀ f : Fin r → Fin s, r' < (Finset.univ.image f ∩ S).card → minor B f = 0 := by
    intro f hlt; by_contra hnz
    have := hmax_inter f (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hnz⟩)
    omega
  let ι_out : Fin (r - r') ≃ E_out := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hE_out_card])).symm
  let e_out : Fin (r - r') → Fin s := fun j => (ι_out j).1
  have he_out_mem : ∀ j, e_out j ∈ E_out := fun j => (ι_out j).2
  have he_out_notS : ∀ j, e_out j ∉ S := fun j => (Finset.mem_sdiff.mp (he_out_mem j)).2
  have he_out_inj : Function.Injective e_out := fun x y h => ι_out.injective (Subtype.ext h)
  -- `fS_star : Fin r' → Fin m` enumerating `image e_init ∩ S`
  let eS_set : Finset (Fin s) := Finset.univ.image e_init ∩ S
  let ι_eS : Fin r' ≃ eS_set := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
  let fS_star : Fin r' → Fin m := fun j => ι.symm ⟨(ι_eS j).1, (Finset.mem_inter.mp (ι_eS j).2).2⟩
  have hfS_star_inj : Function.Injective fS_star := fun x y h =>
    ι_eS.injective (Subtype.ext (congrArg (fun z : S => z.1) (ι.symm.injective h)))
  have hr'_le_m : r' ≤ m := by
    have := Fintype.card_le_of_injective fS_star hfS_star_inj; simpa using this
  let combB : (Fin r' → Fin m) → Fin r → Fin s := fun fS l =>
    if h : l.val < r' then emb (fS ⟨l.val, h⟩) else e_out ⟨l.val - r', by omega⟩
  have hfS_star_nz : minor B (combB fS_star) ≠ 0 := by
    have hinj_c : Function.Injective (combB fS_star) := by
      intro x y hxy; dsimp only [combB] at hxy; split_ifs at hxy with h1 h2 h2
      · have hval := hfS_star_inj (hemb_inj hxy)
        exact Fin.ext (congrArg (fun z : Fin r' => z.val) hval)
      · exfalso; exact he_out_notS _ (hxy ▸ hemb_mem _)
      · exfalso; exact he_out_notS _ (hxy.symm ▸ hemb_mem _)
      · have hval := he_out_inj hxy
        exact Fin.ext (by have := congrArg (fun z : Fin (r - r') => z.val) hval; dsimp at this; omega)
    have himg : Finset.univ.image (combB fS_star) = Finset.univ.image e_init := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx; obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hx
        dsimp only [combB]; split_ifs with hl
        · have hval : emb (fS_star ⟨l.val, hl⟩) = (ι_eS ⟨l.val, hl⟩).1 :=
            congrArg Subtype.val (ι.apply_symm_apply _)
          rw [hval]; exact (Finset.mem_inter.mp (ι_eS ⟨l.val, hl⟩).2).1
        · exact (Finset.mem_sdiff.mp (he_out_mem _)).1
      · rw [Finset.card_image_of_injective _ hinj_c, Finset.card_image_of_injective _ (minor_inj he_init)]
    have hex_σ : ∀ l : Fin r, ∃ l' : Fin r, combB fS_star l' = e_init l := fun l => by
      have hm : e_init l ∈ Finset.univ.image (combB fS_star) := by
        rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ l)
      obtain ⟨l', _, hl'⟩ := Finset.mem_image.mp hm; exact ⟨l', hl'⟩
    choose σf hσf using hex_σ
    have hσ_inj : Function.Injective σf := fun x y h => minor_inj he_init (by rw [← hσf x, ← hσf y, h])
    let σ : Equiv.Perm (Fin r) := Equiv.ofBijective σf (Finite.injective_iff_bijective.mp hσ_inj)
    have hcomp : e_init = combB fS_star ∘ σ := funext fun l => (hσf l).symm
    intro h0; apply he_init; rw [hcomp]; unfold minor
    have hsub : B.submatrix id (combB fS_star ∘ σ) = (B.submatrix id (combB fS_star)).submatrix id σ := rfl
    rw [hsub, Matrix.det_permute']; change _ * minor B (combB fS_star) = 0; rw [h0, mul_zero]
  -- PID splitting of `K = ker_ℤ(BS)`
  let K : Submodule ℤ (Fin m → ℤ) :=
    { carrier := {x | ∀ i : Fin r, ∑ j : Fin m, BS i j * x j = 0}
      add_mem' := fun hx hy i => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx i, hy i, add_zero]
      zero_mem' := fun i => by simp
      smul_mem' := fun c' x hx i => by
        simp only [Pi.smul_apply, smul_eq_mul]
        calc ∑ j, BS i j * (c' * x j) = c' * ∑ j, BS i j * x j := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
          _ = 0 := by rw [hx i, mul_zero] }
  have hK_sat : ∀ (n : ℤ) (x : Fin m → ℤ), n ≠ 0 → n • x ∈ K → x ∈ K := by
    intro n x hn hx i
    have h1 : n * ∑ j, BS i j * x j = 0 := by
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
  -- Show `k = m - r'` (same rank proof as `case2_bimodular_M`)
  have hk_le : k ≤ m - r' := by
    let Out : Finset (Fin m) := Finset.univ \ Finset.univ.image fS_star
    have hOut_card : Out.card = m - r' := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injective _ hfS_star_inj]; simp
    let φ : (Fin k → ℝ) →ₗ[ℝ] (Out → ℝ) :=
      { toFun := fun t j => ∑ l : Fin k, (U j.1 ⟨l.val, by omega⟩ : ℝ) * t l
        map_add' := fun x y => by ext j; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c' x => by
          ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro l _; ring }
    have hφ_inj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro t ht; rw [LinearMap.mem_ker] at ht
      let x : Fin m → ℝ := fun j => ∑ l : Fin k, (U j ⟨l.val, by omega⟩ : ℝ) * t l
      have hx_ker : ∀ i : Fin r, ∑ j : Fin m, (BS i j : ℝ) * x j = 0 := by
        intro i; simp_rw [x, Finset.mul_sum]; rw [Finset.sum_comm]
        apply Finset.sum_eq_zero; intro l _
        have hcol : ∑ j : Fin m, (BS i j : ℝ) * (U j ⟨l.val, by omega⟩ : ℝ) = 0 := by
          exact_mod_cast hU_colK ⟨l.val, by omega⟩ l.isLt i
        calc ∑ j : Fin m, (BS i j : ℝ) * ((U j ⟨l.val, by omega⟩ : ℝ) * t l)
            = (∑ j : Fin m, (BS i j : ℝ) * (U j ⟨l.val, by omega⟩ : ℝ)) * t l := by
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
          _ = 0 := by rw [hcol, zero_mul]
      have hx_out0 : ∀ j ∈ Out, x j = 0 := fun j hj => congrFun ht ⟨j, hj⟩
      let y : Fin r → ℝ := fun l => if h : l.val < r' then x (fS_star ⟨l.val, h⟩) else 0
      have hy_ker : ((B.submatrix id (combB fS_star)).map (Int.castRingHom ℝ)) *ᵥ y = 0 := by
        funext i
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply, id,
          Int.coe_castRingHom, Pi.zero_apply]
        have hsum_y : ∑ l : Fin r, (B i (combB fS_star l) : ℝ) * y l =
            ∑ b : Fin r', (BS i (fS_star b) : ℝ) * x (fS_star b) := by
          have hfilt : ∑ l : Fin r, (B i (combB fS_star l) : ℝ) * y l =
              ∑ l ∈ Finset.univ.filter (fun l : Fin r => l.val < r'), (B i (combB fS_star l) : ℝ) * y l := by
            symm; apply Finset.sum_subset (Finset.filter_subset _ _)
            intro l _ hl
            have hnot : ¬ l.val < r' := fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)
            simp only [y, dif_neg hnot, mul_zero]
          rw [hfilt]; symm
          refine Finset.sum_nbij (fun b : Fin r' => (⟨b.val, by omega⟩ : Fin r))
            (fun b _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩)
            (fun b₁ _ b₂ _ h => Fin.ext (congrArg (fun z : Fin r => z.val) h))
            (fun l hl => ⟨⟨l.val, (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2⟩,
              Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
            (fun b _ => by simp only [combB, y, dif_pos b.isLt, BS, Matrix.submatrix_apply, id])
        rw [hsum_y]
        have himg_sum : ∑ b : Fin r', (BS i (fS_star b) : ℝ) * x (fS_star b) =
            ∑ j : Fin m, (BS i j : ℝ) * x j := by
          rw [← Finset.sum_image (f := fun j => (BS i j : ℝ) * x j) (fun a₁ _ a₂ _ h => hfS_star_inj h)]
          apply Finset.sum_subset (Finset.subset_univ _)
          intro j _ hj; rw [hx_out0 j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩), mul_zero]
        rw [himg_sum, hx_ker i]
      have hy0 : y = 0 := by
        have hdetR : ((B.submatrix id (combB fS_star)).map (Int.castRingHom ℝ)).det ≠ 0 := by
          have : ((B.submatrix id (combB fS_star)).map (Int.castRingHom ℝ)).det =
              (minor B (combB fS_star) : ℝ) := by
            simpa [minor] using (RingHom.map_det (Int.castRingHom ℝ) (B.submatrix id (combB fS_star))).symm
          rw [this]; exact_mod_cast hfS_star_nz
        by_contra hne; exact hdetR (Matrix.exists_mulVec_eq_zero_iff.mp ⟨y, hne, hy_ker⟩)
      have hx0 : x = 0 := by
        funext j
        by_cases hj : j ∈ Finset.univ.image fS_star
        · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj
          have h1 : y ⟨b.val, by omega⟩ = 0 := congrFun hy0 ⟨b.val, by omega⟩
          simp only [y, dif_pos b.isLt] at h1; exact h1
        · exact hx_out0 j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩)
      let t_pad : Fin m → ℝ := fun j => if hj : j.val < k then t ⟨j.val, hj⟩ else 0
      have hUt : (U.map (Int.castRingHom ℝ)) *ᵥ t_pad = 0 := by
        funext j
        change ((U.map (Int.castRingHom ℝ)) *ᵥ t_pad) j = 0
        have hxj : x j = 0 := congrFun hx0 j
        rw [← hxj]
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom, x]
        have hfilt : ∑ l : Fin m, (U j l : ℝ) * t_pad l =
            ∑ l ∈ Finset.univ.filter (fun l : Fin m => l.val < k), (U j l : ℝ) * t_pad l := by
          symm; apply Finset.sum_subset (Finset.filter_subset _ _)
          intro l _ hl; have hnot : ¬ l.val < k := fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)
          simp only [t_pad, dif_neg hnot, mul_zero]
        rw [hfilt]; symm
        refine Finset.sum_nbij (fun l : Fin k => (⟨l.val, by omega⟩ : Fin m))
          (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩)
          (fun l₁ _ l₂ _ h => Fin.ext (congrArg (fun z : Fin m => z.val) h))
          (fun l hl => ⟨⟨l.val, (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2⟩,
            Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
          (fun l _ => by simp only [t_pad, dif_pos l.isLt])
      have ht_pad0 : t_pad = 0 := by
        have := congrArg ((U⁻¹.map (Int.castRingHom ℝ)) *ᵥ ·) hUt
        rw [Matrix.mulVec_mulVec, hUR_inv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact this
      funext l
      have h1 : t_pad ⟨l.val, by omega⟩ = 0 := congrFun ht_pad0 ⟨l.val, by omega⟩
      simpa [t_pad, l.isLt] using h1
    have hle_rank := LinearMap.finrank_le_finrank_of_injective hφ_inj
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_fin, hOut_card] at hle_rank
    exact hle_rank
  have hk_ge : m - r' ≤ k := by
    let Out : Finset (Fin m) := Finset.univ \ Finset.univ.image fS_star
    have hOut_card : Out.card = m - r' := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injective _ hfS_star_inj]; simp
    let Bf : Matrix (Fin r) (Fin r) ℤ := B.submatrix id (combB fS_star)
    let w_vec (j₀ : Fin m) : Fin m → ℤ := fun b =>
      if b = j₀ then Bf.det
      else if hb : b ∈ Finset.univ.image fS_star then
        -(∑ i : Fin r, Bf.adjugate ⟨(Finset.mem_image.mp hb).choose.val, by omega⟩ i * BS i j₀)
      else 0
    have hw_inK : ∀ j₀ ∈ Out, w_vec j₀ ∈ K := by
      intro j₀ hj₀
      let col_j : Fin r → ℤ := fun i => BS i j₀
      let y_full : Fin r → ℤ := -(Bf.adjugate *ᵥ col_j)
      have hy_out0 : ∀ l : Fin r, r' ≤ l.val → y_full l = 0 := by
        intro l hl
        dsimp [y_full]; rw [neg_eq_zero]
        have hcr : (Bf.adjugate *ᵥ col_j) l = (Bf.updateCol l col_j).det := by
          rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply]
        rw [hcr]
        have hupd : Bf.updateCol l col_j = B.submatrix id (Function.update (combB fS_star) l (emb j₀)) := by
          ext i j; by_cases hjl : j = l <;> simp [Bf, col_j, BS, hjl]
        rw [hupd]
        apply hB_dep
        have hss : insert (emb j₀) (Finset.univ.image (emb ∘ fS_star)) ⊆
            Finset.univ.image (Function.update (combB fS_star) l (emb j₀)) ∩ S := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l, Finset.mem_univ _, by simp⟩, hemb_mem j₀⟩
          · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx'
            have hne_l : (⟨b.val, by omega⟩ : Fin r) ≠ l := fun h => by
              have := congrArg (fun z : Fin r => z.val) h; dsimp at this; omega
            refine Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨⟨b.val, by omega⟩, Finset.mem_univ _, ?_⟩, hemb_mem _⟩
            simp only [Function.update_of_ne hne_l, combB, dif_pos b.isLt, Fin.eta, Function.comp_apply]
        have hj₀_not : emb j₀ ∉ Finset.univ.image (emb ∘ fS_star) := by
          intro hmem; obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hmem
          exact (Finset.mem_sdiff.mp hj₀).2 (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hemb_inj hb⟩)
        have hcard_img : (Finset.univ.image (emb ∘ fS_star)).card = r' := by
          rw [Finset.card_image_of_injective _ (hemb_inj.comp hfS_star_inj), Finset.card_fin]
        have hlt : r' < (insert (emb j₀) (Finset.univ.image (emb ∘ fS_star))).card := by
          rw [Finset.card_insert_of_notMem hj₀_not, hcard_img]; omega
        exact lt_of_lt_of_le hlt (Finset.card_le_card hss)
      intro i
      have hBf_mul : ∑ l : Fin r, Bf i l * y_full l = - Bf.det * col_j i := by
        have hmul := congrFun (congrArg (· *ᵥ col_j) (Matrix.mul_adjugate Bf)) i
        rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at hmul
        have hneg : (Bf *ᵥ y_full) i = -(Bf *ᵥ (Bf.adjugate *ᵥ col_j)) i := by simp [y_full, Matrix.mulVec_neg]
        rw [hmul] at hneg
        simpa [Matrix.mulVec, dotProduct] using hneg
      have hsum_w : ∑ b : Fin m, BS i b * w_vec j₀ b =
          BS i j₀ * Bf.det + ∑ l : Fin r, Bf i l * y_full l := by
        have hj₀_not_img : j₀ ∉ Finset.univ.image fS_star := (Finset.mem_sdiff.mp hj₀).2
        have hsupp : ∑ b : Fin m, BS i b * w_vec j₀ b =
            ∑ b ∈ insert j₀ (Finset.univ.image fS_star), BS i b * w_vec j₀ b := by
          symm; apply Finset.sum_subset (Finset.subset_univ _)
          intro b _ hb
          have hne_a : b ≠ j₀ := fun h => hb (h ▸ Finset.mem_insert_self _ _)
          have hnot_img : b ∉ Finset.univ.image fS_star := fun h => hb (Finset.mem_insert_of_mem h)
          simp only [w_vec, if_neg hne_a, dif_neg hnot_img, mul_zero]
        rw [hsupp, Finset.sum_insert hj₀_not_img]
        have hwa : w_vec j₀ j₀ = Bf.det := by simp [w_vec]
        rw [hwa]; congr 1
        rw [Finset.sum_image (f := fun b => BS i b * w_vec j₀ b) (fun b₁ _ b₂ _ h => hfS_star_inj h)]
        have hfilt : ∑ l : Fin r, Bf i l * y_full l =
            ∑ l ∈ Finset.univ.filter (fun l : Fin r => l.val < r'), Bf i l * y_full l := by
          symm; apply Finset.sum_subset (Finset.filter_subset _ _)
          intro l _ hl
          have hge : r' ≤ l.val := not_lt.mp fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)
          rw [hy_out0 l hge, mul_zero]
        rw [hfilt]
        refine Finset.sum_nbij (fun idx : Fin r' => (⟨idx.val, by omega⟩ : Fin r))
          (fun idx _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, idx.isLt⟩)
          (fun a₁ _ a₂ _ h => Fin.ext (congrArg (fun z : Fin r => z.val) h))
          (fun l hl => ⟨⟨l.val, (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2⟩,
            Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩) ?_
        intro idx _
        have hne_a : fS_star idx ≠ j₀ := fun h => hj₀_not_img (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ idx))
        have hmem_img : fS_star idx ∈ Finset.univ.image fS_star := Finset.mem_image_of_mem _ (Finset.mem_univ idx)
        have hch : (Finset.mem_image.mp hmem_img).choose = idx :=
          hfS_star_inj (Finset.mem_image.mp hmem_img).choose_spec.2
        simp only [w_vec, if_neg hne_a, dif_pos hmem_img, hch]
        have hBf_eq : Bf i ⟨idx.val, by omega⟩ = BS i (fS_star idx) := by
          simp only [Bf, BS, Matrix.submatrix_apply, id, combB, dif_pos idx.isLt]
        rw [hBf_eq]; rfl
      rw [hsum_w, hBf_mul]; dsimp [col_j]; ring
    let ψ : (Out → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
      { toFun := fun c' j => ∑ x : Out, c' x * ((U⁻¹ *ᵥ w_vec x.1) ⟨j.val, by omega⟩ : ℝ)
        map_add' := fun x y => by ext j; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r' x => by
          ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro a _; ring }
    have hψ_inj : Function.Injective ψ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c' hc'; rw [LinearMap.mem_ker] at hc'
      have hcomb_inv : ∀ j : Fin m, ∑ x : Out, c' x * ((U⁻¹ *ᵥ w_vec x.1) j : ℝ) = 0 := by
        intro j
        by_cases hj : j.val < k
        · exact congrFun hc' ⟨j.val, hj⟩
        · apply Finset.sum_eq_zero; intro x _
          rw [(hU_memK (w_vec x.1)).mp (hw_inK x.1 x.2) j (not_lt.mp hj), Int.cast_zero, mul_zero]
      have hcomb_w : ∀ b : Fin m, ∑ x : Out, c' x * (w_vec x.1 b : ℝ) = 0 := by
        intro b
        have h1 : ∀ x : Out, (w_vec x.1 b : ℝ) = ∑ j : Fin m, (U b j : ℝ) * ((U⁻¹ *ᵥ w_vec x.1) j : ℝ) := by
          intro x
          have heqZ : w_vec x.1 b = (U *ᵥ (U⁻¹ *ᵥ w_vec x.1)) b := by
            rw [Matrix.mulVec_mulVec, hU_mul_inv, Matrix.one_mulVec]
          rw [heqZ]; simp [Matrix.mulVec, dotProduct]
        simp_rw [h1, Finset.mul_sum]; rw [Finset.sum_comm]
        apply Finset.sum_eq_zero; intro j _
        calc ∑ x : Out, c' x * ((U b j : ℝ) * ((U⁻¹ *ᵥ w_vec x.1) j : ℝ))
            = (U b j : ℝ) * ∑ x : Out, c' x * ((U⁻¹ *ᵥ w_vec x.1) j : ℝ) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
          _ = 0 := by rw [hcomb_inv j, mul_zero]
      funext x
      have h0 := hcomb_w x.1
      rw [Finset.sum_eq_single x] at h0
      · have hwa : w_vec x.1 x.1 = Bf.det := by simp [w_vec]
        rw [hwa] at h0
        have hne : (Bf.det : ℝ) ≠ 0 := by exact_mod_cast hfS_star_nz
        exact (mul_eq_zero.mp h0).resolve_right hne
      · intro x' _ hne
        have hne_val : x.1 ≠ x'.1 := fun h => hne (Subtype.ext h.symm)
        have hx_not_img : x.1 ∉ Finset.univ.image fS_star := (Finset.mem_sdiff.mp x.2).2
        simp only [w_vec, if_neg hne_val, dif_neg hx_not_img, Int.cast_zero, mul_zero]
      · intro h; exact (h (Finset.mem_univ x)).elim
    have hle_rank := LinearMap.finrank_le_finrank_of_injective hψ_inj
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_fin, hOut_card] at hle_rank
    exact hle_rank
  have hk_eq : k = m - r' := le_antisymm hk_le hk_ge
  -- `a_S ∈ K` and `a_S ≠ 0`, so `1 ≤ k` and `t_a = (U⁻¹ *ᵥ a_S)_{<k}`
  let aS : Fin m → ℤ := fun j => a (emb j)
  have haS_inK : aS ∈ K := by
    intro i
    have h1 : ∑ j : Fin s, B i j * a j = ∑ j ∈ S, B i j * a j := by
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj; rw [ha_zero_out j hj, mul_zero]
    have h2 : ∑ j ∈ S, B i j * a j = ∑ l : Fin m, BS i l * aS l := by
      symm
      refine Finset.sum_nbij emb (fun l _ => hemb_mem l) (fun x _ y _ h => hemb_inj h)
        (fun j hj => ⟨ι.symm ⟨j, hj⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
          congrArg Subtype.val (ι.apply_symm_apply ⟨j, hj⟩)⟩)
        (fun l _ => rfl)
    rw [← h2, ← h1]; exact ha_ker i
  have hUa : ∀ j : Fin m, k ≤ j.val → (U⁻¹ *ᵥ aS) j = 0 := (hU_memK aS).mp haS_inK
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_z : k = 0 := by omega
    have h0 : U⁻¹ *ᵥ aS = 0 := funext fun j => hUa j (by omega)
    have ha0 : aS = 0 := by
      have := congrArg (U *ᵥ ·) h0
      rw [Matrix.mulVec_mulVec, hU_mul_inv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact this
    have hpos := haS_pos ⟨0, hm_pos⟩
    have hz : aS ⟨0, hm_pos⟩ = 0 := congrFun ha0 ⟨0, hm_pos⟩
    dsimp [aS] at hz; omega
  let t_a : Fin k → ℤ := fun l => (U⁻¹ *ᵥ aS) ⟨l.val, by omega⟩
  have ha_eq : ∀ j : Fin m, a (emb j) = ∑ l : Fin k, U j ⟨l.val, by omega⟩ * t_a l := by
    intro j
    have h1 : aS j = (U *ᵥ (U⁻¹ *ᵥ aS)) j := by rw [Matrix.mulVec_mulVec, hU_mul_inv, Matrix.one_mulVec]
    change aS j = _
    rw [h1]
    change ∑ l : Fin m, U j l * (U⁻¹ *ᵥ aS) l = _
    have hfilt : ∑ l : Fin m, U j l * (U⁻¹ *ᵥ aS) l =
        ∑ l ∈ Finset.univ.filter (fun l : Fin m => l.val < k), U j l * (U⁻¹ *ᵥ aS) l := by
      symm; apply Finset.sum_subset (Finset.filter_subset _ _)
      intro l _ hl
      have hge : k ≤ l.val := not_lt.mp fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)
      rw [hUa l hge, mul_zero]
    rw [hfilt]; symm
    refine Finset.sum_nbij (fun l : Fin k => (⟨l.val, by omega⟩ : Fin m))
      (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩)
      (fun l₁ _ l₂ _ h => Fin.ext (congrArg (fun z : Fin m => z.val) h))
      (fun l hl => ⟨⟨l.val, (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2⟩,
        Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
      (fun l _ => rfl)
  have hta_ne : t_a ≠ 0 := by
    intro h0
    have h1 := ha_eq ⟨0, hm_pos⟩
    simp [h0] at h1
    have := haS_pos ⟨0, hm_pos⟩; omega
  let A : Matrix (Fin m) (Fin k) ℤ := Matrix.of fun x l => U x ⟨l.val, by omega⟩
  let W : Matrix (Fin m) (Fin r') ℤ := Matrix.of fun x l => U x ⟨k + l.val, by omega⟩
  let C_B : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j =>
    if h : j.val < r' then (BS * W) i ⟨j.val, h⟩ else B i (e_out ⟨j.val - r', by omega⟩)
  have hCB_ne : C_B.det ≠ 0 := by
    let Comp : Finset (Fin m) := Finset.univ \ Finset.univ.image fS_star
    have hComp_card : Comp.card = k := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injective _ hfS_star_inj]; simp; omega
    let eqC : Fin k ≃ Comp := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hComp_card])).symm
    let I0 : Fin k → Fin m := fun x => (eqC x).1
    have hI0_inj : Function.Injective I0 := fun x y h => eqC.injective (Subtype.ext h)
    have hdisj : Disjoint (Finset.univ.image I0) (Finset.univ.image fS_star) := by
      rw [Finset.disjoint_left]; intro x hxI hxfS
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxI
      exact (Finset.mem_sdiff.mp (eqC j).2).2 hxfS
    have hg := gale_pair_B hr'_le hk_eq hr'_le_m B emb e_out U hU_det hU_colK I0 fS_star hI0_inj hfS_star_inj hdisj
    dsimp only at hg
    intro h0; rw [h0, abs_zero, zero_mul] at hg
    exact hfS_star_nz (abs_eq_zero.mp hg.symm)
  have hker_rangeA : ∀ x : Fin m → ℝ, (∀ i : Fin r, ∑ l : Fin m, (B i (emb l) : ℝ) * x l = 0) →
      ∃ t : Fin k → ℝ, ∀ j : Fin m, x j = ∑ l : Fin k, (U j ⟨l.val, by omega⟩ : ℝ) * t l := by
    intro x hx
    let y : Fin m → ℝ := (U⁻¹.map (Int.castRingHom ℝ)) *ᵥ x
    have hx_eq : ∀ j : Fin m, x j = ∑ l : Fin m, (U j l : ℝ) * y l := fun j => by
      have h1 : x j = ((U.map (Int.castRingHom ℝ)) *ᵥ y) j := by
        rw [show y = (U⁻¹.map (Int.castRingHom ℝ)) *ᵥ x from rfl,
          Matrix.mulVec_mulVec, hUR_mul, Matrix.one_mulVec]
      simpa [Matrix.mulVec, dotProduct] using h1
    let CR : Matrix (Fin r) (Fin r) ℝ := C_B.map (Int.castRingHom ℝ)
    let y_tail : Fin r → ℝ := fun l => if h : l.val < r' then y ⟨k + l.val, by omega⟩ else 0
    have hCy : CR *ᵥ y_tail = 0 := by
      funext i
      simp only [CR, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom, Pi.zero_apply]
      have h1 : ∑ l : Fin r, (C_B i l : ℝ) * y_tail l =
          ∑ b : Fin r', ((BS * W) i b : ℝ) * y ⟨k + b.val, by omega⟩ := by
        have hfilt : ∑ l : Fin r, (C_B i l : ℝ) * y_tail l =
            ∑ l ∈ Finset.univ.filter (fun l : Fin r => l.val < r'), (C_B i l : ℝ) * y_tail l := by
          symm; apply Finset.sum_subset (Finset.filter_subset _ _)
          intro l _ hl
          have hnot : ¬ l.val < r' := fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)
          simp only [y_tail, dif_neg hnot, mul_zero]
        rw [hfilt]; symm
        refine Finset.sum_nbij (fun b : Fin r' => (⟨b.val, by omega⟩ : Fin r))
          (fun b _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩)
          (fun b₁ _ b₂ _ h => Fin.ext (congrArg (fun z : Fin r => z.val) h))
          (fun l hl => ⟨⟨l.val, (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2⟩,
            Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
          (fun b _ => by simp only [C_B, y_tail, Matrix.of_apply, dif_pos b.isLt])
      rw [h1]
      have h2 : ∑ j : Fin m, (BS i j : ℝ) * x j =
          ∑ l : Fin m, (∑ j : Fin m, (BS i j : ℝ) * (U j l : ℝ)) * y l := by
        simp_rw [hx_eq, Finset.mul_sum]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro l _
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
      have h0 : ∑ j : Fin m, (BS i j : ℝ) * x j = 0 := hx i
      rw [h2] at h0; rw [← h0]
      have hfilt2 : ∑ l : Fin m, (∑ j : Fin m, (BS i j : ℝ) * (U j l : ℝ)) * y l =
          ∑ l ∈ Finset.univ.filter (fun l : Fin m => ¬ l.val < k),
            (∑ j : Fin m, (BS i j : ℝ) * (U j l : ℝ)) * y l := by
        symm; apply Finset.sum_subset (Finset.filter_subset _ _)
        intro l _ hl
        have hlt : l.val < k := by by_contra hge; exact hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hge⟩)
        have hcol0 : ∑ j : Fin m, (BS i j : ℝ) * (U j l : ℝ) = 0 := by exact_mod_cast hU_colK l hlt i
        rw [hcol0, zero_mul]
      rw [hfilt2]
      refine Finset.sum_nbij (fun b : Fin r' => (⟨k + b.val, by omega⟩ : Fin m))
        (fun b _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun b₁ _ b₂ _ h => Fin.ext (by have := congrArg (fun z : Fin m => z.val) h; dsimp at this; omega))
        (fun l hl => ⟨⟨l.val - k, by have := (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2; omega⟩,
          Finset.mem_coe.mpr (Finset.mem_univ _),
          Fin.ext (by have := (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2; dsimp; omega)⟩)
        (fun b _ => by simp [Matrix.mul_apply, W])
    have hyt0 : y_tail = 0 := by
      have hdetR : CR.det ≠ 0 := by
        have : CR.det = (C_B.det : ℝ) := by simpa [CR] using (RingHom.map_det (Int.castRingHom ℝ) C_B).symm
        rw [this]; exact_mod_cast hCB_ne
      by_contra hne; exact hdetR (Matrix.exists_mulVec_eq_zero_iff.mp ⟨y_tail, hne, hCy⟩)
    refine ⟨fun l => y ⟨l.val, by omega⟩, fun j => ?_⟩
    rw [hx_eq j]
    have hfilt : ∑ l : Fin m, (U j l : ℝ) * y l =
        ∑ l ∈ Finset.univ.filter (fun l : Fin m => l.val < k), (U j l : ℝ) * y l := by
      symm; apply Finset.sum_subset (Finset.filter_subset _ _)
      intro l _ hl
      have hge : k ≤ l.val := not_lt.mp fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)
      have hlt : l.val - k < r' := by omega
      have hy0 : y_tail ⟨l.val - k, by omega⟩ = 0 := congrFun hyt0 ⟨l.val - k, by omega⟩
      have hidx : (⟨k + (l.val - k), by omega⟩ : Fin m) = l := Fin.ext (by dsimp; omega)
      simp only [y_tail, dif_pos hlt, hidx] at hy0
      rw [hy0, mul_zero]
    rw [hfilt]; symm
    refine Finset.sum_nbij (fun l : Fin k => (⟨l.val, by omega⟩ : Fin m))
      (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩)
      (fun l₁ _ l₂ _ h => Fin.ext (congrArg (fun z : Fin m => z.val) h))
      (fun l hl => ⟨⟨l.val, (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2⟩,
        Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
      (fun l _ => rfl)
  refine ⟨⟨S, m, r', k, hm_pos, hr'_le, hr'_le_m, hk_eq, hk_pos, emb, hemb_mem, hemb_inj,
    fun j hj => ⟨ι.symm ⟨j, hj⟩, congrArg Subtype.val (ι.apply_symm_apply ⟨j, hj⟩)⟩,
    haS_pos, ha_zero_out, e_out, U, hU_det, hU_colK, hU_memK, C_B.det, hCB_ne, t_a, hta_ne, ha_eq,
    ?_, ?_, hker_rangeA⟩⟩
  · intro I
    by_cases hinj : Function.Injective I
    · right
      let Comp : Finset (Fin m) := Finset.univ \ Finset.univ.image I
      have hComp_card : Comp.card = r' := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injective _ hinj]; simp; omega
      let eqC : Fin r' ≃ Comp := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hComp_card])).symm
      let fS : Fin r' → Fin m := fun b => (eqC b).1
      have hfS_inj : Function.Injective fS := fun b₁ b₂ h => eqC.injective (Subtype.ext h)
      have hdisj : Disjoint (Finset.univ.image I) (Finset.univ.image fS) := by
        rw [Finset.disjoint_left]; intro x hxI hxfS
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hxfS
        exact (Finset.mem_sdiff.mp (eqC b).2).2 hxI
      exact ⟨combB fS, gale_pair_B hr'_le hk_eq hr'_le_m B emb e_out U hU_det hU_colK I fS hinj hfS_inj hdisj⟩
    · left
      unfold Function.Injective at hinj; push Not at hinj
      obtain ⟨a₁, a₂, heq, hne⟩ := hinj
      exact Matrix.det_zero_of_row_eq hne (funext fun l => by simp [heq])
  · intro k' hk' J hJ_inj
    subst hk'
    let Comp : Finset (Fin m) := Finset.univ \ Finset.univ.image J
    have hComp_card : Comp.card = r' + 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injective _ hJ_inj]; simp; omega
    let eqC : Fin (r' + 1) ≃ Comp := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hComp_card])).symm
    let fS : Fin (r' + 1) → Fin m := fun b => (eqC b).1
    have hfS_inj : Function.Injective fS := fun b₁ b₂ h => eqC.injective (Subtype.ext h)
    have hdisj : Disjoint (Finset.univ.image J) (Finset.univ.image fS) := by
      rw [Finset.disjoint_left]; intro x hxJ hxfS
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hxfS
      exact (Finset.mem_sdiff.mp (eqC b).2).2 hxJ
    exact ⟨fun l => if h : l.val < r' + 1 then emb (fS ⟨l.val, h⟩) else e_out ⟨l.val - (r' + 1), by omega⟩,
      gale_pair_M hr'_le hk_eq hr'_le_m B c emb e_out U hU_det hU_colK J fS hJ_inj hfS_inj hdisj⟩

/-- Low-kernel atom bound: if `ag.k ≤ 2`, then `∃ E, c ⬝ᵥ a ≤ |minor [c; B] E|`. -/
private theorem kernel_dim_le_two {r s : ℕ} (B : Matrix (Fin r) (Fin s) ℤ) (c a : Fin s → ℤ)
    (ha_atom : ∀ y : Fin s → ℤ, ((∀ i, ∑ j, B i j * y j = 0) ∧ ∀ j, 0 ≤ y j ∧ y j ≤ a j) → y = 0 ∨ y = a)
    (hca : 0 < c ⬝ᵥ a) (ag : AtomGale B c a) (hk2 : ag.k ≤ 2) :
    ∃ E, c ⬝ᵥ a ≤ |minor (augment c B) E| := by
  classical
  have hk_le_m : ag.k ≤ ag.m := by have := ag.hk_eq; omega
  have hCB_ge1 : 1 ≤ |ag.C_B_det| := by
    have := abs_pos.mpr ag.hCB_ne; omega
  have hU_unit : IsUnit ag.U.det := Int.isUnit_iff.mpr (abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp ag.hU_det)
  have hU_inv_mul : ag.U⁻¹ * ag.U = 1 := Matrix.nonsing_inv_mul ag.U hU_unit
  let A : Matrix (Fin ag.m) (Fin ag.k) ℤ := Matrix.of fun x l => ag.U x ⟨l.val, by omega⟩
  have hA_inj : ∀ t : Fin ag.k → ℤ, (∀ j : Fin ag.m, ∑ l : Fin ag.k, A j l * t l = 0) → t = 0 := by
    intro t ht
    let t_pad : Fin ag.m → ℤ := fun j => if hj : j.val < ag.k then t ⟨j.val, hj⟩ else 0
    have hUt : ag.U *ᵥ t_pad = 0 := by
      funext j; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [← ht j]
      have hfilt : ∑ l : Fin ag.m, ag.U j l * t_pad l =
          ∑ l ∈ Finset.univ.filter (fun l : Fin ag.m => l.val < ag.k), ag.U j l * t_pad l := by
        symm; apply Finset.sum_subset (Finset.filter_subset _ _)
        intro l _ hl
        have hnot : ¬ l.val < ag.k := fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)
        simp only [t_pad, dif_neg hnot, mul_zero]
      rw [hfilt]; symm
      refine Finset.sum_nbij (fun l : Fin ag.k => (⟨l.val, by omega⟩ : Fin ag.m))
        (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩)
        (fun l₁ _ l₂ _ h => Fin.ext (congrArg (fun z : Fin ag.m => z.val) h))
        (fun l hl => ⟨⟨l.val, (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2⟩,
          Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
        (fun l _ => by simp only [t_pad, A, Matrix.of_apply, dif_pos l.isLt])
    have ht_pad0 : t_pad = 0 := by
      have := congrArg (ag.U⁻¹ *ᵥ ·) hUt
      rw [Matrix.mulVec_mulVec, hU_inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact this
    funext l
    have h1 : t_pad ⟨l.val, by omega⟩ = 0 := congrFun ht_pad0 ⟨l.val, by omega⟩
    simpa [t_pad, l.isLt] using h1
  have hAt_ker : ∀ t : Fin ag.k → ℤ, ∀ i : Fin r, ∑ j : Fin s, B i j * extZ ag (fun x => ∑ l, A x l * t l) j = 0 := by
    intro t i; rw [extZ_sum ag (fun j => B i j)]
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro l _
    calc ∑ x : Fin ag.m, B i (ag.emb x) * (A x l * t l)
        = (∑ x : Fin ag.m, B i (ag.emb x) * ag.U x ⟨l.val, by omega⟩) * t l := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x _; simp [A]; ring
      _ = 0 := by rw [ag.hU_colK ⟨l.val, by omega⟩ l.isLt i, zero_mul]
  -- Primitivity of `ag.t_a`: no integer `d ≥ 2` divides all coordinates of `ag.t_a`
  have hta_prim : ∀ d : ℤ, 2 ≤ d → ¬ (∀ l : Fin ag.k, d ∣ ag.t_a l) := by
    intro d hd hdiv
    choose q hq using hdiv
    let y : Fin s → ℤ := extZ ag (fun x => ∑ l : Fin ag.k, A x l * q l)
    have hdy : ∀ j : Fin s, d * y j = a j := by
      intro j
      by_cases hj : j ∈ ag.S
      · obtain ⟨x, rfl⟩ := ag.hemb_surj j hj
        dsimp only [y]; rw [extZ_emb, ag.ha_eq x, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro l _; rw [hq l]; simp [A]; ring
      · simp only [y, extZ, dif_neg hj, mul_zero, ag.ha_zero_out j hj]
    have hy_box : ∀ j : Fin s, 0 ≤ y j ∧ y j ≤ a j := by
      intro j
      have h1 := hdy j
      have ha_nn_j : 0 ≤ a j := by
        by_cases hj : j ∈ ag.S
        · obtain ⟨x, rfl⟩ := ag.hemb_surj j hj; exact (ag.haS_pos x).le
        · rw [ag.ha_zero_out j hj]
      constructor <;> nlinarith
    rcases ha_atom y ⟨hAt_ker q, hy_box⟩ with hy0 | hya
    · have h1 := hdy (ag.emb ⟨0, ag.hm_pos⟩)
      rw [hy0] at h1; simp only [Pi.zero_apply, mul_zero] at h1
      have := ag.haS_pos ⟨0, ag.hm_pos⟩; omega
    · have h1 := hdy (ag.emb ⟨0, ag.hm_pos⟩)
      rw [hya] at h1
      have := ag.haS_pos ⟨0, ag.hm_pos⟩; nlinarith
  have hca_S : c ⬝ᵥ a = ∑ j : Fin ag.m, c (ag.emb j) * a (ag.emb j) := by
    have h1 : a = extZ ag (fun j => a (ag.emb j)) := by
      funext j
      by_cases hj : j ∈ ag.S
      · obtain ⟨l, rfl⟩ := ag.hemb_surj j hj; exact (extZ_emb ag (fun j => a (ag.emb j)) l).symm
      · simp only [extZ, dif_neg hj, ag.ha_zero_out j hj]
    conv_lhs => rw [h1]
    exact extZ_sum ag c (fun j => a (ag.emb j))
  have hk_cases : ag.k = 1 ∨ ag.k = 2 := by have := ag.hk_pos; omega
  rcases hk_cases with hk1 | hk2_eq
  · -- Case `k = 1`: `|t_a 0| = 1`, direct from `hgale_M`
    let idx0 : Fin ag.k := ⟨0, by omega⟩
    have hta0_abs : |ag.t_a idx0| = 1 := by
      have hne : ag.t_a idx0 ≠ 0 := fun h0 => ag.hta_ne (funext fun l => by
        have : l = idx0 := Fin.ext (by omega)
        change ag.t_a l = 0; rw [this, h0])
      by_contra hne1
      have hge2 : 2 ≤ |ag.t_a idx0| := by have := abs_pos.mpr hne; omega
      apply hta_prim |ag.t_a idx0| hge2
      intro l
      have : l = idx0 := Fin.ext (by omega)
      rw [this]
      exact abs_dvd_self _
    obtain ⟨E, hE⟩ := ag.hgale_M 0 hk1 (Fin.elim0 : Fin 0 → Fin ag.m) (fun x => x.elim0)
    refine ⟨E, ?_⟩
    let γ0 : ℤ := ∑ x : Fin ag.m, c (ag.emb x) * ag.U x ⟨0, by omega⟩
    have hG_det : (Matrix.of (Fin.cons (fun l : Fin 1 => ∑ x : Fin ag.m, c (ag.emb x) * ag.U x ⟨l.val, by omega⟩)
        (fun b (l : Fin 1) => ag.U ((Fin.elim0 : Fin 0 → Fin ag.m) b) ⟨l.val, by omega⟩))).det = γ0 := by
      rw [Matrix.det_fin_one]; rfl
    rw [hG_det] at hE
    have hca_eq : c ⬝ᵥ a = γ0 * ag.t_a idx0 := by
      rw [hca_S]
      have hsum1 : ∀ x : Fin ag.m, a (ag.emb x) = ag.U x ⟨0, by omega⟩ * ag.t_a idx0 := fun x => by
        rw [ag.ha_eq x, Finset.sum_eq_single idx0]
        · intro l _ hne; exact (hne (Fin.ext (by omega))).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hsum1, γ0, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro x _; ring
    have hγ0_abs : |γ0| = c ⬝ᵥ a := by
      have := congrArg abs hca_eq
      rw [abs_mul, hta0_abs, mul_one, abs_of_pos hca] at this
      exact this.symm
    rw [hγ0_abs] at hE
    nlinarith only [hE, hCB_ge1, hca]
  · -- Case `k = 2`: Bézout `SL_2(ℤ)` basis change + 5-line elementary integer proof
    let i0 : Fin ag.k := ⟨0, by omega⟩
    let i1 : Fin ag.k := ⟨1, by omega⟩
    have hfin2 : ∀ l : Fin ag.k, l = i0 ∨ l = i1 := fun l => by
      have hl : l.val < 2 := hk2_eq ▸ l.isLt
      by_cases h : l.val = 0
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (by dsimp [i1]; omega))
    have hu2 : (Finset.univ : Finset (Fin ag.k)) = {i0, i1} := by
      ext l; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact hfin2 l
    have hi01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
    have hgcd1 : Int.gcd (ag.t_a i0) (ag.t_a i1) = 1 := by
      by_contra hne1
      have hpos : 0 < Int.gcd (ag.t_a i0) (ag.t_a i1) := by
        apply Nat.pos_of_ne_zero; intro h0
        have h00 := Int.gcd_eq_zero_iff.mp h0
        apply ag.hta_ne; funext l
        rcases hfin2 l with rfl | rfl
        · exact h00.1
        · exact h00.2
      have hge2 : (2 : ℤ) ≤ (Int.gcd (ag.t_a i0) (ag.t_a i1) : ℤ) := by omega
      apply hta_prim (Int.gcd (ag.t_a i0) (ag.t_a i1) : ℤ) hge2
      intro l
      rcases hfin2 l with rfl | rfl
      · exact Int.gcd_dvd_left _ _
      · exact Int.gcd_dvd_right _ _
    let p : ℤ := Int.gcdA (ag.t_a i0) (ag.t_a i1)
    let q : ℤ := Int.gcdB (ag.t_a i0) (ag.t_a i1)
    have hbez : ag.t_a i0 * p + ag.t_a i1 * q = 1 := by
      have h1 := Int.gcd_eq_gcd_ab (ag.t_a i0) (ag.t_a i1)
      rw [hgcd1, Nat.cast_one] at h1
      exact h1.symm
    let γ : Fin 2 → ℤ := fun l => ∑ x : Fin ag.m, c (ag.emb x) * ag.U x ⟨l.val, by omega⟩
    let γ0' : ℤ := γ 0 * ag.t_a i0 + γ 1 * ag.t_a i1
    let γ1' : ℤ := γ 0 * (-q) + γ 1 * p
    have hsum2 : ∀ x : Fin ag.m, a (ag.emb x) = A x i0 * ag.t_a i0 + A x i1 * ag.t_a i1 := fun x => by
      rw [ag.ha_eq x, hu2, Finset.sum_pair hi01]; rfl
    have hγ0'_eq : γ0' = c ⬝ᵥ a := by
      rw [hca_S]
      simp_rw [hsum2, γ0', γ, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1 <;> (apply Finset.sum_congr rfl; intro x _; simp [A, i0, i1]; ring)
    let w_col : Fin ag.m → ℤ := fun x => A x i0 * (-q) + A x i1 * p
    -- Key determinant identity: `γ0' * w_col j - γ1' * a (emb j) = G(j).det`
    have hdet_eq : ∀ j : Fin ag.m,
        (Matrix.of (Fin.cons (fun l : Fin 2 => ∑ x : Fin ag.m, c (ag.emb x) * ag.U x ⟨l.val, by omega⟩)
          (fun (_ : Fin 1) (l : Fin 2) => ag.U j ⟨l.val, by omega⟩))).det =
        γ0' * w_col j - γ1' * a (ag.emb j) := by
      intro j
      rw [Matrix.det_fin_two, hsum2 j]
      simp only [Matrix.of_apply, Fin.cons_zero]
      change γ 0 * A j i1 - γ 1 * A j i0 = γ0' * w_col j - γ1' * (A j i0 * ag.t_a i0 + A j i1 * ag.t_a i1)
      dsimp only [γ0', γ1', w_col]
      linear_combination -(γ 0 * A j i1 - γ 1 * A j i0) * hbez
    -- Elementary 5-line proof: `∃ j₀, γ0' ≤ |γ0' * w_col j₀ - γ1' * a (emb j₀)|`
    have hex_j0 : ∃ j₀ : Fin ag.m, γ0' ≤ |γ0' * w_col j₀ - γ1' * a (ag.emb j₀)| := by
      by_contra hall; push Not at hall
      have hγ0_pos : 0 < γ0' := hγ0'_eq ▸ hca
      let x₀ : ℤ := -(γ1' / γ0')
      let r₀ : ℤ := γ0' * x₀ + γ1'
      have hr₀_eq : r₀ = γ1' % γ0' := by
        have := Int.emod_add_mul_ediv γ1' γ0'
        dsimp [r₀, x₀]; linarith
      have hr₀_nn : 0 ≤ r₀ := hr₀_eq ▸ Int.emod_nonneg γ1' hγ0_pos.ne'
      have hr₀_lt : r₀ < γ0' := hr₀_eq ▸ Int.emod_lt_of_pos γ1' hγ0_pos
      let t_vec : Fin ag.k → ℤ := fun l =>
        if l.val = 0 then x₀ * ag.t_a i0 + (-q) else x₀ * ag.t_a i1 + p
      have hAt_val : ∀ j : Fin ag.m, ∑ l : Fin ag.k, A j l * t_vec l = x₀ * a (ag.emb j) + w_col j := by
        intro j
        rw [hu2, Finset.sum_pair hi01, hsum2 j]
        simp only [t_vec, i0, i1, w_col, ↓reduceIte, one_ne_zero]; ring
      have ht_ne0 : t_vec ≠ 0 := by
        intro h0
        have h00 : t_vec i0 = 0 := congrFun h0 i0
        have h01 : t_vec i1 = 0 := congrFun h0 i1
        simp only [t_vec, i0, i1, ↓reduceIte, one_ne_zero] at h00 h01
        have : ag.t_a i0 * p + ag.t_a i1 * q = 0 := by linear_combination ag.t_a i0 * h01 - ag.t_a i1 * h00
        omega
      have ht_ne_ta : t_vec ≠ ag.t_a := by
        intro heq
        have h00 : t_vec i0 = ag.t_a i0 := congrFun heq i0
        have h01 : t_vec i1 = ag.t_a i1 := congrFun heq i1
        simp only [t_vec, i0, i1, ↓reduceIte, one_ne_zero] at h00 h01
        have : ag.t_a i0 * p + ag.t_a i1 * q = 0 := by linear_combination ag.t_a i0 * h01 - ag.t_a i1 * h00
        omega
      by_cases hr0 : r₀ = 0
      · have hzero : ∀ j : Fin ag.m, ∑ l : Fin ag.k, A j l * t_vec l = 0 := by
          intro j; rw [hAt_val j]
          have hmul : γ0' * (x₀ * a (ag.emb j) + w_col j) = γ0' * w_col j - γ1' * a (ag.emb j) := by
            have : γ0' * x₀ = -γ1' := by dsimp [r₀] at hr0; linarith
            linear_combination a (ag.emb j) * this
          have hlt := hall j
          rw [← hmul, abs_mul, abs_of_pos hγ0_pos] at hlt
          have h1 : |x₀ * a (ag.emb j) + w_col j| < 1 := by nlinarith
          exact abs_eq_zero.mp (by have := abs_nonneg (x₀ * a (ag.emb j) + w_col j); omega)
        exact ht_ne0 (hA_inj t_vec hzero)
      · have hr0_ge1 : 1 ≤ r₀ := by omega
        let y : Fin s → ℤ := extZ ag (fun x => ∑ l : Fin ag.k, A x l * t_vec l)
        have hy_box : ∀ j : Fin s, 0 ≤ y j ∧ y j ≤ a j := by
          intro j
          by_cases hj : j ∈ ag.S
          · obtain ⟨x, rfl⟩ := ag.hemb_surj j hj
            dsimp only [y]; rw [extZ_emb, hAt_val x]
            have hmul : γ0' * (x₀ * a (ag.emb x) + w_col x) =
                r₀ * a (ag.emb x) + (γ0' * w_col x - γ1' * a (ag.emb x)) := by
              dsimp [r₀]; ring
            have hlt := abs_lt.mp (hall x)
            have hax := ag.haS_pos x
            constructor
            · have : -γ0' < γ0' * (x₀ * a (ag.emb x) + w_col x) := by nlinarith
              nlinarith
            · have : γ0' * (x₀ * a (ag.emb x) + w_col x) < γ0' * (a (ag.emb x) + 1) := by nlinarith
              nlinarith
          · simp only [y, extZ, dif_neg hj, ag.ha_zero_out j hj]; exact ⟨le_rfl, le_rfl⟩
        rcases ha_atom y ⟨hAt_ker t_vec, hy_box⟩ with hy0 | hya
        · apply ht_ne0; apply hA_inj
          intro x; have := congrFun hy0 (ag.emb x); simpa [y, extZ_emb] using this
        · apply ht_ne_ta
          have hdiff : ∀ x : Fin ag.m, ∑ l : Fin ag.k, A x l * (t_vec l - ag.t_a l) = 0 := by
            intro x
            have h1 : y (ag.emb x) = a (ag.emb x) := congrFun hya (ag.emb x)
            dsimp only [y] at h1; rw [extZ_emb, ag.ha_eq x] at h1
            simp_rw [mul_sub, Finset.sum_sub_distrib]
            simp only [A, Matrix.of_apply] at h1 ⊢
            linarith
          have h0 := hA_inj (fun l => t_vec l - ag.t_a l) hdiff
          funext l; have := congrFun h0 l; dsimp at this; linarith
    obtain ⟨j₀, hj₀⟩ := hex_j0
    obtain ⟨E, hE⟩ := ag.hgale_M 1 hk2_eq (fun _ => j₀) (fun x y _ => Subsingleton.elim x y)
    refine ⟨E, ?_⟩
    rw [hdet_eq j₀] at hE
    rw [← hγ0'_eq]
    nlinarith only [hE, hCB_ge1, hj₀, hγ0'_eq, hca]

/-! ### Section 3: Spindle Non-Trivial Vertex & Case A (`d = f`, Unimodular `B`) -/

/-- Whenever `ag.k ≥ 2`, the atom spindle `P = {t ∈ ℝ^k : 0 ≤ A t ≤ a_S}` has a basic feasible
    vertex `t₁ ∉ {0, ag.t_a}` with tight invertible `k × k` basis `I` of `A2 = [A; -A]`. -/
private lemma spindle_nontrivial_vertex {r s : ℕ} (B : Matrix (Fin r) (Fin s) ℤ) (c a : Fin s → ℤ)
    (ag : AtomGale B c a) (hk2 : 2 ≤ ag.k) :
    let A : Matrix (Fin ag.m) (Fin ag.k) ℤ := Matrix.of fun x l => ag.U x ⟨l.val, by have := ag.hk_eq; omega⟩
    let A2 : Matrix (Fin (ag.m + ag.m)) (Fin ag.k) ℤ := Matrix.of fun i l =>
      if h : i.val < ag.m then A ⟨i.val, h⟩ l else -A ⟨i.val - ag.m, by omega⟩ l
    let b2 : Fin (ag.m + ag.m) → ℤ := fun i =>
      if h : i.val < ag.m then a (ag.emb ⟨i.val, h⟩) else 0
    ∃ t₁ : Fin ag.k → ℝ,
      (∀ x : Fin ag.m, 0 ≤ ∑ l : Fin ag.k, (A x l : ℝ) * t₁ l ∧
        ∑ l : Fin ag.k, (A x l : ℝ) * t₁ l ≤ (a (ag.emb x) : ℝ)) ∧
      t₁ ≠ 0 ∧ (t₁ ≠ fun l => (ag.t_a l : ℝ)) ∧
      ∃ I : Fin ag.k → Fin (ag.m + ag.m), (A2.submatrix I id).det ≠ 0 ∧
        ∀ p : Fin ag.k, ∑ l : Fin ag.k, (A2 (I p) l : ℝ) * t₁ l = (b2 (I p) : ℝ) := by
  classical
  have hk_le_m : ag.k ≤ ag.m := by have := ag.hk_eq; omega
  intro A A2 b2
  have hU_unit : IsUnit ag.U.det := Int.isUnit_iff.mpr (abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp ag.hU_det)
  have hU_inv_mul : ag.U⁻¹ * ag.U = 1 := Matrix.nonsing_inv_mul ag.U hU_unit
  have hUR_inv : (ag.U⁻¹.map (Int.castRingHom ℝ)) * (ag.U.map (Int.castRingHom ℝ)) = 1 := by
    change (Int.castRingHom ℝ).mapMatrix ag.U⁻¹ * (Int.castRingHom ℝ).mapMatrix ag.U = 1
    rw [← map_mul, hU_inv_mul, map_one]
  have hA2_bdd : ∀ (x d : Fin ag.k → ℝ), d ≠ 0 →
      (∀ i ∈ (Finset.univ : Finset (Fin (ag.m + ag.m))), ∑ l, (A2 i l : ℝ) * x l ≤ b2 i) →
      ∃ i ∈ (Finset.univ : Finset (Fin (ag.m + ag.m))), 0 < ∑ l, (A2 i l : ℝ) * d l := by
    intro x d hd _
    have hex : ∃ j : Fin ag.m, ∑ l : Fin ag.k, (A j l : ℝ) * d l ≠ 0 := by
      by_contra hall; push Not at hall
      let d_pad : Fin ag.m → ℝ := fun j => if hj : j.val < ag.k then d ⟨j.val, hj⟩ else 0
      have hUd : (ag.U.map (Int.castRingHom ℝ)) *ᵥ d_pad = 0 := by
        funext j; change ((ag.U.map (Int.castRingHom ℝ)) *ᵥ d_pad) j = 0
        rw [← hall j]; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom]
        have hfilt : ∑ l : Fin ag.m, (ag.U j l : ℝ) * d_pad l =
            ∑ l ∈ Finset.univ.filter (fun l : Fin ag.m => l.val < ag.k), (ag.U j l : ℝ) * d_pad l := by
          symm; apply Finset.sum_subset (Finset.filter_subset _ _)
          intro l _ hl; have hnot : ¬ l.val < ag.k := fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)
          simp only [d_pad, dif_neg hnot, mul_zero]
        rw [hfilt]; symm
        refine Finset.sum_nbij (fun l : Fin ag.k => (⟨l.val, by omega⟩ : Fin ag.m))
          (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩)
          (fun l₁ _ l₂ _ h => Fin.ext (congrArg (fun z : Fin ag.m => z.val) h))
          (fun l hl => ⟨⟨l.val, (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2⟩,
            Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
          (fun l _ => by simp only [d_pad, A, Matrix.of_apply, dif_pos l.isLt])
      have hd_pad0 : d_pad = 0 := by
        have := congrArg ((ag.U⁻¹.map (Int.castRingHom ℝ)) *ᵥ ·) hUd
        rw [Matrix.mulVec_mulVec, hUR_inv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact this
      apply hd; funext l
      have h1 : d_pad ⟨l.val, by omega⟩ = 0 := congrFun hd_pad0 ⟨l.val, by omega⟩
      simpa [d_pad, l.isLt] using h1
    obtain ⟨j, hj_ne⟩ := hex
    rcases lt_or_gt_of_ne hj_ne with hneg | hpos
    · refine ⟨⟨ag.m + j.val, by omega⟩, Finset.mem_univ _, ?_⟩
      have hnot : ¬ ag.m + j.val < ag.m := by omega
      have hsub : (⟨ag.m + j.val - ag.m, by omega⟩ : Fin ag.m) = j := Fin.ext (by dsimp; omega)
      simp only [A2, Matrix.of_apply, dif_neg hnot, hsub, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
      linarith only [hneg]
    · refine ⟨⟨j.val, by omega⟩, Finset.mem_univ _, ?_⟩
      simp only [A2, Matrix.of_apply, dif_pos j.isLt]; exact hpos
  -- Build a nonzero `ℓ : Fin ag.k → ℝ` orthogonal to `ag.t_a`
  have hex_l0 : ∃ l₀ : Fin ag.k, ag.t_a l₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact ag.hta_ne (funext hall)
  obtain ⟨l₀, hl₀_ne⟩ := hex_l0
  have hex_l1 : ∃ l₁ : Fin ag.k, l₁ ≠ l₀ := by
    by_cases h0 : l₀.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
  obtain ⟨l₁, hl₁_ne⟩ := hex_l1
  let ℓ : Fin ag.k → ℝ := fun l =>
    if l = l₀ then (ag.t_a l₁ : ℝ) else if l = l₁ then -(ag.t_a l₀ : ℝ) else 0
  have hℓ_orth : ∑ l : Fin ag.k, ℓ l * (ag.t_a l : ℝ) = 0 := by
    have hsupp : ∑ l : Fin ag.k, ℓ l * (ag.t_a l : ℝ) =
        ∑ l ∈ ({l₀, l₁} : Finset (Fin ag.k)), ℓ l * (ag.t_a l : ℝ) := by
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro l _ hl
      have h0 : l ≠ l₀ := fun h => hl (h ▸ Finset.mem_insert_self _ _)
      have h1 : l ≠ l₁ := fun h => hl (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h))
      simp only [ℓ, if_neg h0, if_neg h1, zero_mul]
    rw [hsupp, Finset.sum_pair hl₁_ne.symm]
    simp only [ℓ, if_pos rfl, if_neg hl₁_ne, ↓reduceIte]; ring
  have hℓ_sq_pos : 0 < ∑ l : Fin ag.k, ℓ l * ℓ l := by
    refine Finset.sum_pos' (fun l _ => mul_self_nonneg (ℓ l)) ⟨l₁, Finset.mem_univ l₁, ?_⟩
    have h1 : ℓ l₁ = -(ag.t_a l₀ : ℝ) := by simp [ℓ, hl₁_ne]
    rw [h1]
    have hsq : (-(ag.t_a l₀ : ℝ)) * (-(ag.t_a l₀ : ℝ)) = (ag.t_a l₀ : ℝ) ^ 2 := by ring
    rw [hsq]
    have hneR : (ag.t_a l₀ : ℝ) ≠ 0 := by exact_mod_cast hl₀_ne
    positivity
  -- Perturb `(1/2) t_a` by `ε • ℓ` inside the interior of `P`
  let M : ℝ := ∑ x : Fin ag.m, ∑ l : Fin ag.k, |(A x l : ℝ) * ℓ l|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  let ε : ℝ := 1 / (2 * (1 + M))
  have hε_pos : 0 < ε := div_pos one_pos (by linarith)
  let t₀ : Fin ag.k → ℝ := fun l => (1 / 2 : ℝ) * (ag.t_a l : ℝ) + ε * ℓ l
  have hAt₀ : ∀ x : Fin ag.m, 0 ≤ ∑ l : Fin ag.k, (A x l : ℝ) * t₀ l ∧
      ∑ l : Fin ag.k, (A x l : ℝ) * t₀ l ≤ (a (ag.emb x) : ℝ) := by
    intro x
    have hsplit : ∑ l : Fin ag.k, (A x l : ℝ) * t₀ l =
        (1 / 2 : ℝ) * (a (ag.emb x) : ℝ) + ε * ∑ l : Fin ag.k, (A x l : ℝ) * ℓ l := by
      have haR : ∑ l : Fin ag.k, (A x l : ℝ) * (ag.t_a l : ℝ) = (a (ag.emb x) : ℝ) := by
        exact_mod_cast (ag.ha_eq x).symm
      rw [← haR, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro l _; dsimp [t₀]; ring
    rw [hsplit]
    have hbound_x : |∑ l : Fin ag.k, (A x l : ℝ) * ℓ l| ≤ M := by
      calc |∑ l : Fin ag.k, (A x l : ℝ) * ℓ l|
          ≤ ∑ l : Fin ag.k, |(A x l : ℝ) * ℓ l| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ M := Finset.single_le_sum (f := fun y => ∑ l : Fin ag.k, |(A y l : ℝ) * ℓ l|)
            (fun y _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ x)
    have hεM : ε * |∑ l : Fin ag.k, (A x l : ℝ) * ℓ l| ≤ 1 / 2 := by
      have h1 : ε * |∑ l : Fin ag.k, (A x l : ℝ) * ℓ l| ≤ ε * M := mul_le_mul_of_nonneg_left hbound_x hε_pos.le
      have h2 : ε * M < 1 / 2 := by
        dsimp [ε]; rw [div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ (by linarith) (by norm_num)]
        linarith
      linarith
    have hε_abs := abs_le.mp (by rw [← abs_of_pos hε_pos, ← abs_mul] at hεM; exact hεM)
    have ha1 : (1 : ℝ) ≤ (a (ag.emb x) : ℝ) := by exact_mod_cast ag.haS_pos x
    constructor <;> linarith
  have ht₀_feas : ∀ i ∈ (Finset.univ : Finset (Fin (ag.m + ag.m))), ∑ l, (A2 i l : ℝ) * t₀ l ≤ b2 i := by
    intro i _
    by_cases hi : i.val < ag.m
    · simp only [A2, b2, Matrix.of_apply, dif_pos hi]; exact (hAt₀ ⟨i.val, hi⟩).2
    · simp only [A2, b2, Matrix.of_apply, dif_neg hi, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, Int.cast_zero]
      linarith [(hAt₀ ⟨i.val - ag.m, by omega⟩).1]
  obtain ⟨t₁, ht₁_feas, ht₁_obj, I, _, hI_det, hI_eq⟩ :=
    push_to_vertex A2 b2 Finset.univ (fun l => -ℓ l) hA2_bdd t₀ ht₀_feas
  have hℓ_t₀ : ∑ l : Fin ag.k, (-ℓ l) * t₀ l < 0 := by
    have h1 : ∑ l : Fin ag.k, (-ℓ l) * t₀ l = -(1 / 2 : ℝ) * (∑ l, ℓ l * (ag.t_a l : ℝ)) - ε * ∑ l, ℓ l * ℓ l := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro l _; dsimp [t₀]; ring
    rw [h1, hℓ_orth, mul_zero, zero_sub]
    have := mul_pos hε_pos hℓ_sq_pos; linarith
  have hℓ_t₁ : ∑ l : Fin ag.k, (-ℓ l) * t₁ l < 0 := lt_of_le_of_lt ht₁_obj hℓ_t₀
  refine ⟨t₁, fun x => ⟨?_, ?_⟩, ?_, ?_, I, hI_det, hI_eq⟩
  · have hlo := ht₁_feas ⟨ag.m + x.val, by omega⟩ (Finset.mem_univ _)
    have hnot : ¬ ag.m + x.val < ag.m := by omega
    have hsub : (⟨ag.m + x.val - ag.m, by omega⟩ : Fin ag.m) = x := Fin.ext (by dsimp; omega)
    simp only [A2, b2, Matrix.of_apply, dif_neg hnot, hsub, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, Int.cast_zero] at hlo
    linarith
  · have hup := ht₁_feas ⟨x.val, by omega⟩ (Finset.mem_univ _)
    simp only [A2, b2, Matrix.of_apply, dif_pos x.isLt, Fin.eta] at hup
    exact hup
  · intro h0; rw [h0] at hℓ_t₁; simp at hℓ_t₁
  · intro hta; rw [hta] at hℓ_t₁
    have : ∑ l : Fin ag.k, (-ℓ l) * (ag.t_a l : ℝ) = -(∑ l, ℓ l * (ag.t_a l : ℝ)) := by
      simp [neg_mul, Finset.sum_neg_distrib]
    rw [this, hℓ_orth, neg_zero] at hℓ_t₁; linarith

/-- Case A (`d = f`, unimodular up to `d`): all nonzero `r × r` minors of `B` equal `d`. -/
private theorem caseA_unimodular {r s : ℕ} (B : Matrix (Fin r) (Fin s) ℤ) (c a : Fin s → ℤ)
    (hr : ∃ e, minor B e ≠ 0)
    (ha_ker : ∀ i, ∑ j, B i j * a j = 0) (ha_nn : ∀ j, 0 ≤ a j) (ha_nz : a ≠ 0)
    (ha_atom : ∀ y : Fin s → ℤ, ((∀ i, ∑ j, B i j * y j = 0) ∧ ∀ j, 0 ≤ y j ∧ y j ≤ a j) → y = 0 ∨ y = a)
    (hca : 0 < c ⬝ᵥ a) {d : ℤ} (hd : 0 < d) (huni : ∀ e, minor B e ≠ 0 → |minor B e| = d) :
    ∃ E, c ⬝ᵥ a ≤ |minor (augment c B) E| := by
  classical
  obtain ⟨ag⟩ := build_atom_gale B c a hr ha_ker ha_nn ha_nz
  by_cases hk1 : ag.k ≤ 2
  · exact kernel_dim_le_two B c a ha_atom hca ag hk1
  · exfalso
    have hk_ge2 : 2 ≤ ag.k := by omega
    have hk_le_m : ag.k ≤ ag.m := by have := ag.hk_eq; omega
    let A : Matrix (Fin ag.m) (Fin ag.k) ℤ := Matrix.of fun x l => ag.U x ⟨l.val, by omega⟩
    have hU_unit : IsUnit ag.U.det := Int.isUnit_iff.mpr (abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp ag.hU_det)
    have hU_inv_mul : ag.U⁻¹ * ag.U = 1 := Matrix.nonsing_inv_mul ag.U hU_unit
    -- Show `|ag.C_B_det| = d` and `∀ I, |(A.submatrix I id).det| ≤ 1`
    have hex_I1 : ∃ I : Fin ag.k → Fin ag.m, (A.submatrix I id).det ≠ 0 := by
      -- Since `U⁻¹_top * A = I_k`, if all `k × k` minors of `A` vanished then `det(I_k) = 0`!
      by_contra hall; push Not at hall
      let Utop : Matrix (Fin ag.k) (Fin ag.m) ℤ := Matrix.of fun l x => ag.U⁻¹ ⟨l.val, by omega⟩ x
      have hprod : Utop * A = 1 := by
        ext l₁ l₂
        have h1 := congrFun (congrFun hU_inv_mul ⟨l₁.val, by omega⟩) ⟨l₂.val, by omega⟩
        simp only [Matrix.mul_apply, Matrix.one_apply, Utop, A, Matrix.of_apply] at h1 ⊢
        simpa [Fin.ext_iff] using h1
      have h0dvd : (0 : ℤ) ∣ (A.transpose * Utop.transpose).det := by
        have hres : (0 : ℤ) ∣ (Matrix.of fun i (j : Fin ag.k) =>
            if h : j.val < ag.k then (A.transpose * Utop.transpose) i ⟨j.val, h⟩ else (0 : Matrix (Fin ag.k) (Fin ag.k) ℤ) i j).det := by
          apply det_dvd_mul_cols le_rfl ag.hm_pos A.transpose Utop.transpose 0 0
          intro fS
          have hmat : (Matrix.of fun i (j : Fin ag.k) =>
              if h : j.val < ag.k then A.transpose i (fS ⟨j.val, h⟩) else (0 : Matrix (Fin ag.k) (Fin ag.k) ℤ) i j) =
              (A.submatrix fS id).transpose := by
            ext i j; simp [Matrix.transpose_apply]
          rw [hmat, Matrix.det_transpose, hall fS]
        have heq : (Matrix.of fun i (j : Fin ag.k) =>
            if h : j.val < ag.k then (A.transpose * Utop.transpose) i ⟨j.val, h⟩ else (0 : Matrix (Fin ag.k) (Fin ag.k) ℤ) i j) =
            A.transpose * Utop.transpose := by
          ext i j; simp
        rw [heq] at hres; exact hres
      have hdet1 : (A.transpose * Utop.transpose).det = 1 := by
        rw [← Matrix.det_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.transpose_transpose, hprod, Matrix.det_one]
      rw [hdet1] at h0dvd
      exact absurd (zero_dvd_iff.mp h0dvd) one_ne_zero
    obtain ⟨I₀, hI₀_ne⟩ := hex_I1
    have hCB_eq_d : |ag.C_B_det| = d := by
      rcases ag.hgale_B I₀ with h0 | ⟨e₀, he₀⟩
      · exact (hI₀_ne h0).elim
      · have he₀_ne : minor B e₀ ≠ 0 := fun h0 => by
          rw [h0, abs_zero] at he₀
          rcases mul_eq_zero.mp he₀ with h1 | h1
          · exact ag.hCB_ne (abs_eq_zero.mp h1)
          · exact hI₀_ne (abs_eq_zero.mp h1)
        rw [huni e₀ he₀_ne] at he₀
        -- Every nonzero `k × k` minor of `A` equals `m₀ := |(A.submatrix I₀ id).det|`, hence `m₀ ∣ 1`!
        let m₀ : ℤ := |(A.submatrix I₀ id).det|
        have hm₀_pos : 0 < m₀ := abs_pos.mpr hI₀_ne
        have hm₀_dvd_all : ∀ I : Fin ag.k → Fin ag.m, m₀ ∣ (A.submatrix I id).det := by
          intro I
          rcases ag.hgale_B I with h0 | ⟨e, he⟩
          · rw [show (A.submatrix I id).det = 0 from h0]; exact dvd_zero _
          · by_cases hI0 : (A.submatrix I id).det = 0
            · rw [hI0]; exact dvd_zero _
            · have he_ne : minor B e ≠ 0 := fun h0 => by
                rw [h0, abs_zero] at he
                rcases mul_eq_zero.mp he with h1 | h1
                · exact ag.hCB_ne (abs_eq_zero.mp h1)
                · exact hI0 (abs_eq_zero.mp h1)
              rw [huni e he_ne] at he
              have hposC : 0 < |ag.C_B_det| := abs_pos.mpr ag.hCB_ne
              have habs_eq : |(A.submatrix I id).det| = m₀ := by
                have : |ag.C_B_det| * |(A.submatrix I id).det| = |ag.C_B_det| * m₀ := he.trans he₀.symm
                exact mul_left_cancel₀ hposC.ne' this
              rw [← habs_eq]
              exact abs_dvd_self _
        let Utop : Matrix (Fin ag.k) (Fin ag.m) ℤ := Matrix.of fun l x => ag.U⁻¹ ⟨l.val, by omega⟩ x
        have hprod : Utop * A = 1 := by
          ext l₁ l₂
          have h1 := congrFun (congrFun hU_inv_mul ⟨l₁.val, by omega⟩) ⟨l₂.val, by omega⟩
          simp only [Matrix.mul_apply, Matrix.one_apply, Utop, A, Matrix.of_apply] at h1 ⊢
          simpa [Fin.ext_iff] using h1
        have hm₀_dvd_1 : m₀ ∣ 1 := by
          have hres : m₀ ∣ (Matrix.of fun i (j : Fin ag.k) =>
              if h : j.val < ag.k then (A.transpose * Utop.transpose) i ⟨j.val, h⟩ else (0 : Matrix (Fin ag.k) (Fin ag.k) ℤ) i j).det := by
            apply det_dvd_mul_cols le_rfl ag.hm_pos A.transpose Utop.transpose 0 m₀
            intro fS
            have hmat : (Matrix.of fun i (j : Fin ag.k) =>
                if h : j.val < ag.k then A.transpose i (fS ⟨j.val, h⟩) else (0 : Matrix (Fin ag.k) (Fin ag.k) ℤ) i j) =
                (A.submatrix fS id).transpose := by
              ext i j; simp [Matrix.transpose_apply]
            rw [hmat, Matrix.det_transpose]; exact hm₀_dvd_all fS
          have heq : (Matrix.of fun i (j : Fin ag.k) =>
              if h : j.val < ag.k then (A.transpose * Utop.transpose) i ⟨j.val, h⟩ else (0 : Matrix (Fin ag.k) (Fin ag.k) ℤ) i j) =
              A.transpose * Utop.transpose := by ext i j; simp
          rw [heq, ← Matrix.det_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.transpose_transpose, hprod, Matrix.det_one] at hres
          exact hres
        have hm₀_eq1 : m₀ = 1 := by
          have hle := Int.le_of_dvd one_pos hm₀_dvd_1; omega
        change |ag.C_B_det| * m₀ = d at he₀
        rw [hm₀_eq1, mul_one] at he₀
        exact he₀
    have hA_uni : ∀ I : Fin ag.k → Fin ag.m, |(A.submatrix I id).det| ≤ 1 := by
      intro I
      rcases ag.hgale_B I with h0 | ⟨e, he⟩
      · rw [show (A.submatrix I id).det = 0 from h0, abs_zero]; norm_num
      · by_cases he0 : minor B e = 0
        · rw [he0, abs_zero] at he
          have h0 := (mul_eq_zero.mp he).resolve_left (abs_pos.mpr ag.hCB_ne).ne'
          rw [show |(A.submatrix I id).det| = 0 from h0]; norm_num
        · rw [hCB_eq_d, huni e he0] at he
          change d * |(A.submatrix I id).det| = d at he
          have h1 : |(A.submatrix I id).det| = 1 := by nlinarith only [he, hd]
          omega
    -- Non-trivial vertex `t₁` of `0 ≤ A t ≤ a_S` MUST be integral by unimodularity!
    obtain ⟨t₁, ht₁_box, ht₁_ne0, ht₁_neta, I, hI_det, hI_eq⟩ := spindle_nontrivial_vertex B c a ag hk_ge2
    let A2 : Matrix (Fin (ag.m + ag.m)) (Fin ag.k) ℤ := Matrix.of fun i l =>
      if h : i.val < ag.m then A ⟨i.val, h⟩ l else -A ⟨i.val - ag.m, by omega⟩ l
    let b2 : Fin (ag.m + ag.m) → ℤ := fun i =>
      if h : i.val < ag.m then a (ag.emb ⟨i.val, h⟩) else 0
    have hI_abs1 : |(A2.submatrix I id).det| = 1 := by
      have hle : |(A2.submatrix I id).det| ≤ 1 := stack_neg_minor_le A 1 hA_uni I
      have hne : (A2.submatrix I id).det ≠ 0 := hI_det
      have hpos := abs_pos.mpr hne; omega
    have ht₁_int : ∀ l : Fin ag.k, ∃ z : ℤ, t₁ l = (z : ℝ) := by
      intro l
      obtain ⟨z, hz⟩ := cramer_vertex_clear A2 b2 I t₁ hI_eq l
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hI_abs1 with h1 | h1
      · exact ⟨z, by rw [h1, Int.cast_one, one_mul] at hz; exact hz⟩
      · exact ⟨-z, by rw [h1, Int.cast_neg, Int.cast_one, neg_one_mul] at hz; push_cast; linarith⟩
    choose z hz using ht₁_int
    let y : Fin s → ℤ := extZ ag (fun x => ∑ l : Fin ag.k, A x l * z l)
    have hy_ker : ∀ i : Fin r, ∑ j : Fin s, B i j * y j = 0 := by
      intro i; dsimp only [y]; rw [extZ_sum ag (fun j => B i j)]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro l _
      calc ∑ x : Fin ag.m, B i (ag.emb x) * (A x l * z l)
          = (∑ x : Fin ag.m, B i (ag.emb x) * ag.U x ⟨l.val, by omega⟩) * z l := by
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x _; simp [A]; ring
        _ = 0 := by rw [ag.hU_colK ⟨l.val, by omega⟩ l.isLt i, zero_mul]
    have hy_box : ∀ j : Fin s, 0 ≤ y j ∧ y j ≤ a j := by
      intro j
      by_cases hj : j ∈ ag.S
      · obtain ⟨x, rfl⟩ := ag.hemb_surj j hj
        dsimp only [y]; rw [extZ_emb]
        have hbox := ht₁_box x
        simp_rw [hz] at hbox
        exact ⟨by exact_mod_cast hbox.1, by exact_mod_cast hbox.2⟩
      · simp only [y, extZ, dif_neg hj, ag.ha_zero_out j hj]; exact ⟨le_rfl, le_rfl⟩
    have hA_inj : ∀ t : Fin ag.k → ℤ, (∀ j : Fin ag.m, ∑ l : Fin ag.k, A j l * t l = 0) → t = 0 := by
      intro t ht
      let t_pad : Fin ag.m → ℤ := fun j => if hj : j.val < ag.k then t ⟨j.val, hj⟩ else 0
      have hUt : ag.U *ᵥ t_pad = 0 := by
        funext j; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]; rw [← ht j]
        have hfilt : ∑ l : Fin ag.m, ag.U j l * t_pad l =
            ∑ l ∈ Finset.univ.filter (fun l : Fin ag.m => l.val < ag.k), ag.U j l * t_pad l := by
          symm; apply Finset.sum_subset (Finset.filter_subset _ _)
          intro l _ hl; have hnot : ¬ l.val < ag.k := fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)
          simp only [t_pad, dif_neg hnot, mul_zero]
        rw [hfilt]; symm
        refine Finset.sum_nbij (fun l : Fin ag.k => (⟨l.val, by omega⟩ : Fin ag.m))
          (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩)
          (fun l₁ _ l₂ _ h => Fin.ext (congrArg (fun w : Fin ag.m => w.val) h))
          (fun l hl => ⟨⟨l.val, (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2⟩,
            Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
          (fun l _ => by simp only [t_pad, A, Matrix.of_apply, dif_pos l.isLt])
      have ht_pad0 : t_pad = 0 := by
        have := congrArg (ag.U⁻¹ *ᵥ ·) hUt
        rw [Matrix.mulVec_mulVec, hU_inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact this
      funext l; have h1 : t_pad ⟨l.val, by omega⟩ = 0 := congrFun ht_pad0 ⟨l.val, by omega⟩
      simpa [t_pad, l.isLt] using h1
    rcases ha_atom y ⟨hy_ker, hy_box⟩ with hy0 | hya
    · have hz0 : z = 0 := hA_inj z fun x => by have := congrFun hy0 (ag.emb x); simpa [y, extZ_emb] using this
      apply ht₁_ne0; funext l; rw [hz l, hz0]; simp
    · have hza : z = ag.t_a := by
        have hdiff : ∀ x : Fin ag.m, ∑ l : Fin ag.k, A x l * (z l - ag.t_a l) = 0 := by
          intro x; have h1 : y (ag.emb x) = a (ag.emb x) := congrFun hya (ag.emb x)
          dsimp only [y] at h1; rw [extZ_emb, ag.ha_eq x] at h1
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          simp only [A, Matrix.of_apply] at h1 ⊢; linarith
        have h0 := hA_inj (fun l => z l - ag.t_a l) hdiff
        funext l; have := congrFun h0 l; dsimp at this; linarith
      apply ht₁_neta; funext l; rw [hz l, hza]

/-! ### Section 4: Case B (`f = 2d`, Bimodular `B`) -/

private theorem caseB_bimodular {r s : ℕ} (B : Matrix (Fin r) (Fin s) ℤ) (c a : Fin s → ℤ)
    (hr : ∃ e, minor B e ≠ 0)
    (ha_ker : ∀ i, ∑ j, B i j * a j = 0) (ha_nn : ∀ j, 0 ≤ a j) (ha_nz : a ≠ 0)
    (ha_atom : ∀ y : Fin s → ℤ, ((∀ i, ∑ j, B i j * y j = 0) ∧ ∀ j, 0 ≤ y j ∧ y j ≤ a j) → y = 0 ∨ y = a)
    (hca : 0 < c ⬝ᵥ a) {d : ℤ} (hd : 0 < d)
    (hbi : ∀ e, |minor B e| = 0 ∨ |minor B e| = d ∨ |minor B e| = 2 * d) :
    ∃ E, c ⬝ᵥ a ≤ |minor (augment c B) E| := by
  classical
  obtain ⟨ag⟩ := build_atom_gale B c a hr ha_ker ha_nn ha_nz
  by_cases hk2 : ag.k ≤ 2
  · exact kernel_dim_le_two B c a ha_atom hca ag hk2
  · have hk_ge2 : 2 ≤ ag.k := by omega
    have hk_le_m : ag.k ≤ ag.m := by have := ag.hk_eq; omega
    let A : Matrix (Fin ag.m) (Fin ag.k) ℤ := Matrix.of fun x l => ag.U x ⟨l.val, by omega⟩
    let A2 : Matrix (Fin (ag.m + ag.m)) (Fin ag.k) ℤ := Matrix.of fun i l =>
      if h : i.val < ag.m then A ⟨i.val, h⟩ l else -A ⟨i.val - ag.m, by omega⟩ l
    let b2 : Fin (ag.m + ag.m) → ℤ := fun i =>
      if h : i.val < ag.m then a (ag.emb ⟨i.val, h⟩) else 0
    obtain ⟨t₁, ht₁_box, ht₁_ne0, ht₁_neta, I, hI_det, hI_eq⟩ := spindle_nontrivial_vertex B c a ag hk_ge2
    -- Choose `t* ∈ {t₁, t_a - t₁}` with `c · (A t*) ≥ (1/2) (c · a) > 0`
    let w1_raw : Fin s → ℝ := extR ag (fun x => ∑ l : Fin ag.k, (A x l : ℝ) * t₁ l)
    let w2_raw : Fin s → ℝ := extR ag (fun x => ∑ l : Fin ag.k, (A x l : ℝ) * ((ag.t_a l : ℝ) - t₁ l))
    have hw_sum : ∀ j : Fin s, w1_raw j + w2_raw j = (a j : ℝ) := by
      intro j
      by_cases hj : j ∈ ag.S
      · obtain ⟨x, rfl⟩ := ag.hemb_surj j hj
        simp only [w1_raw, w2_raw, extR_emb, ← Finset.sum_add_distrib]
        have haR : (a (ag.emb x) : ℝ) = ∑ l : Fin ag.k, (A x l : ℝ) * (ag.t_a l : ℝ) := by
          exact_mod_cast ag.ha_eq x
        rw [haR]; apply Finset.sum_congr rfl; intro l _; ring
      · simp only [w1_raw, w2_raw, extR, dif_neg hj, add_zero, ag.ha_zero_out j hj, Int.cast_zero]
    have hcw_sum : (∑ j : Fin s, (c j : ℝ) * w1_raw j) + (∑ j : Fin s, (c j : ℝ) * w2_raw j) = ((c ⬝ᵥ a : ℤ) : ℝ) := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ j : Fin s, (c j : ℝ) * w1_raw j + (c j : ℝ) * w2_raw j = ((c j * a j : ℤ) : ℝ) := fun j => by
        rw [← mul_add, hw_sum j]; push_cast; ring
      simp_rw [h1]; rw [← Int.cast_sum]; rfl
    have hex_tstar : ∃ tstar : Fin ag.k → ℝ,
        (∀ x : Fin ag.m, 0 ≤ ∑ l : Fin ag.k, (A x l : ℝ) * tstar l ∧
          ∑ l : Fin ag.k, (A x l : ℝ) * tstar l ≤ (a (ag.emb x) : ℝ)) ∧
        tstar ≠ 0 ∧ (tstar ≠ fun l => (ag.t_a l : ℝ)) ∧
        (((c ⬝ᵥ a : ℤ) : ℝ) ≤ 2 * ∑ j : Fin s, (c j : ℝ) * extR ag (fun x => ∑ l, (A x l : ℝ) * tstar l) j) ∧
        ∃ I' : Fin ag.k → Fin (ag.m + ag.m), (A2.submatrix I' id).det ≠ 0 ∧
          ∀ p : Fin ag.k, ∑ l : Fin ag.k, (A2 (I' p) l : ℝ) * tstar l = (b2 (I' p) : ℝ) := by
      by_cases h12 : ∑ j : Fin s, (c j : ℝ) * w2_raw j ≤ ∑ j : Fin s, (c j : ℝ) * w1_raw j
      · exact ⟨t₁, ht₁_box, ht₁_ne0, ht₁_neta, by linarith, I, hI_det, hI_eq⟩
      · refine ⟨fun l => (ag.t_a l : ℝ) - t₁ l, fun x => ?_, ?_, ?_, by linarith,
          fun p => if h : (I p).val < ag.m then ⟨ag.m + (I p).val, by omega⟩ else ⟨(I p).val - ag.m, by omega⟩, ?_, ?_⟩
        · have hsub : ∑ l : Fin ag.k, (A x l : ℝ) * ((ag.t_a l : ℝ) - t₁ l) =
              (a (ag.emb x) : ℝ) - ∑ l : Fin ag.k, (A x l : ℝ) * t₁ l := by
            have haR : (a (ag.emb x) : ℝ) = ∑ l : Fin ag.k, (A x l : ℝ) * (ag.t_a l : ℝ) := by
              exact_mod_cast ag.ha_eq x
            rw [haR, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro l _; ring
          rw [hsub]; constructor <;> linarith [(ht₁_box x).1, (ht₁_box x).2]
        · intro h0; apply ht₁_neta; funext l; have := congrFun h0 l; dsimp at this; linarith
        · intro hta; apply ht₁_ne0; funext l
          have : (ag.t_a l : ℝ) - t₁ l = (ag.t_a l : ℝ) := congrFun hta l
          change t₁ l = 0; linarith
        · have hneg : A2.submatrix (fun p => if h : (I p).val < ag.m then ⟨ag.m + (I p).val, by omega⟩ else ⟨(I p).val - ag.m, by omega⟩) id =
              -(A2.submatrix I id) := by
            ext p l
            by_cases h : (I p).val < ag.m
            · have hnot : ¬ ag.m + (I p).val < ag.m := by omega
              have hsub : (⟨ag.m + (I p).val - ag.m, by omega⟩ : Fin ag.m) = ⟨(I p).val, h⟩ := Fin.ext (by dsimp; omega)
              simp only [Matrix.submatrix_apply, id, Matrix.neg_apply, dif_pos h, A2, Matrix.of_apply, dif_neg hnot, hsub]
            · have hlt : (I p).val - ag.m < ag.m := by omega
              simp only [Matrix.submatrix_apply, id, Matrix.neg_apply, dif_neg h, A2, Matrix.of_apply, dif_pos hlt, neg_neg]
          rw [hneg, Matrix.det_neg]; intro h0; apply hI_det
          rcases mul_eq_zero.mp h0 with hpow | hdet
          · exact absurd hpow (pow_ne_zero _ (by norm_num))
          · exact hdet
        · intro p
          have hp : ∑ l : Fin ag.k, (A2 (I p) l : ℝ) * t₁ l = (b2 (I p) : ℝ) := hI_eq p
          by_cases h : (I p).val < ag.m
          · have hnot : ¬ ag.m + (I p).val < ag.m := by omega
            have hsub : (⟨ag.m + (I p).val - ag.m, by omega⟩ : Fin ag.m) = ⟨(I p).val, h⟩ := Fin.ext (by dsimp; omega)
            simp only [dif_pos h, A2, b2, Matrix.of_apply, dif_neg hnot, hsub, Int.cast_neg, neg_mul,
              Finset.sum_neg_distrib, Int.cast_zero] at hp ⊢
            have haR : (a (ag.emb ⟨(I p).val, h⟩) : ℝ) = ∑ l : Fin ag.k, (A ⟨(I p).val, h⟩ l : ℝ) * (ag.t_a l : ℝ) := by
              exact_mod_cast ag.ha_eq ⟨(I p).val, h⟩
            have hdiff : ∑ l : Fin ag.k, (A ⟨(I p).val, h⟩ l : ℝ) * ((ag.t_a l : ℝ) - t₁ l) =
                (a (ag.emb ⟨(I p).val, h⟩) : ℝ) - ∑ l : Fin ag.k, (A ⟨(I p).val, h⟩ l : ℝ) * t₁ l := by
              rw [haR, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro l _; ring
            linarith
          · have hlt : (I p).val - ag.m < ag.m := by omega
            simp only [dif_neg h, A2, b2, Matrix.of_apply, dif_pos hlt, Int.cast_neg, neg_mul,
              Finset.sum_neg_distrib, Int.cast_zero] at hp ⊢
            have haR : (a (ag.emb ⟨(I p).val - ag.m, hlt⟩) : ℝ) =
                ∑ l : Fin ag.k, (A ⟨(I p).val - ag.m, hlt⟩ l : ℝ) * (ag.t_a l : ℝ) := by
              exact_mod_cast ag.ha_eq ⟨(I p).val - ag.m, hlt⟩
            have hdiff : ∑ l : Fin ag.k, (A ⟨(I p).val - ag.m, hlt⟩ l : ℝ) * ((ag.t_a l : ℝ) - t₁ l) =
                (a (ag.emb ⟨(I p).val - ag.m, hlt⟩) : ℝ) - ∑ l : Fin ag.k, (A ⟨(I p).val - ag.m, hlt⟩ l : ℝ) * t₁ l := by
              rw [haR, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro l _; ring
            linarith
    obtain ⟨tstar, ht_box, ht_ne0, ht_neta, hcost, I', hI'_det, hI'_eq⟩ := hex_tstar
    let w : Fin s → ℝ := extR ag (fun x => ∑ l : Fin ag.k, (A x l : ℝ) * tstar l)
    have hw_nn : ∀ j, 0 ≤ w j := fun j => by
      by_cases hj : j ∈ ag.S
      · obtain ⟨x, rfl⟩ := ag.hemb_surj j hj; dsimp only [w]; rw [extR_emb]; exact (ht_box x).1
      · simp only [w, extR, dif_neg hj, le_rfl]
    have hw_ker : ∀ i : Fin r, ∑ j : Fin s, (B i j : ℝ) * w j = 0 := by
      intro i; dsimp only [w]; rw [extR_sum ag (fun j => (B i j : ℝ))]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro l _
      have hcol : ∑ x : Fin ag.m, (B i (ag.emb x) : ℝ) * (A x l : ℝ) = 0 := by
        exact_mod_cast ag.hU_colK ⟨l.val, by omega⟩ l.isLt i
      calc ∑ x : Fin ag.m, (B i (ag.emb x) : ℝ) * ((A x l : ℝ) * tstar l)
          = (∑ x : Fin ag.m, (B i (ag.emb x) : ℝ) * (A x l : ℝ)) * tstar l := by
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x _; ring
        _ = 0 := by rw [hcol, zero_mul]
    have hw_nz : w ≠ 0 := by
      intro h0
      have h0' : ∑ j : Fin s, (c j : ℝ) * w j = 0 := by simp [h0]
      change ((c ⬝ᵥ a : ℤ) : ℝ) ≤ 2 * ∑ j : Fin s, (c j : ℝ) * w j at hcost
      rw [h0'] at hcost
      have hcaR : (0 : ℝ) < ((c ⬝ᵥ a : ℤ) : ℝ) := by exact_mod_cast hca
      linarith
    -- Vertex condition `hi` for `w`
    have hw_hi : ∀ dir : Fin s → ℝ, (∀ i, ∑ j, (B i j : ℝ) * dir j = 0) →
        (∀ j, (∃ z : ℤ, w j = z) → dir j = 0) → dir = 0 := by
      intro dir hdir_ker hdir_int
      have hdir_out : ∀ j, j ∉ ag.S → dir j = 0 := fun j hj =>
        hdir_int j ⟨0, by simp [w, extR, hj]⟩
      have hdir_S_ker : ∀ i : Fin r, ∑ x : Fin ag.m, (B i (ag.emb x) : ℝ) * dir (ag.emb x) = 0 := by
        intro i
        have h1 : ∑ j : Fin s, (B i j : ℝ) * dir j = ∑ j ∈ ag.S, (B i j : ℝ) * dir j := by
          symm; apply Finset.sum_subset (Finset.subset_univ _); intro j _ hj; rw [hdir_out j hj, mul_zero]
        have h2 : ∑ j ∈ ag.S, (B i j : ℝ) * dir j = ∑ x : Fin ag.m, (B i (ag.emb x) : ℝ) * dir (ag.emb x) := by
          symm
          refine Finset.sum_nbij ag.emb (fun x _ => ag.hemb_mem x) (fun x _ y _ h => ag.hemb_inj h)
            (fun j hj => ⟨(ag.hemb_surj j hj).choose, Finset.mem_coe.mpr (Finset.mem_univ _),
              (ag.hemb_surj j hj).choose_spec⟩) (fun _ _ => rfl)
        rw [← h2, ← h1]; exact hdir_ker i
      obtain ⟨δ, hδ⟩ := ag.hker_rangeA (fun x => dir (ag.emb x)) hdir_S_ker
      have hA2δ : ((A2.submatrix I' id).map (Int.castRingHom ℝ)) *ᵥ δ = 0 := by
        funext p
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply, id,
          Int.coe_castRingHom, Pi.zero_apply]
        have hp := hI'_eq p
        by_cases h : (I' p).val < ag.m
        · let x : Fin ag.m := ⟨(I' p).val, h⟩
          simp only [A2, b2, Matrix.of_apply, dif_pos h] at hp ⊢
          have hw_int : ∃ z : ℤ, w (ag.emb x) = z := ⟨a (ag.emb x), by dsimp only [w]; rw [extR_emb]; exact hp⟩
          have hd0 : dir (ag.emb x) = 0 := hdir_int (ag.emb x) hw_int
          rw [← hd0]; exact (hδ x).symm
        · let x : Fin ag.m := ⟨(I' p).val - ag.m, by omega⟩
          simp only [A2, b2, Matrix.of_apply, dif_neg h, Int.cast_neg, neg_mul, Finset.sum_neg_distrib,
            Int.cast_zero] at hp ⊢
          have hw_int : ∃ z : ℤ, w (ag.emb x) = z := ⟨0, by dsimp only [w, x]; rw [extR_emb]; push_cast; linarith⟩
          have hd0 : dir (ag.emb x) = 0 := hdir_int (ag.emb x) hw_int
          have h0 : ∑ l : Fin ag.k, (A x l : ℝ) * δ l = 0 := by rw [← hd0]; exact (hδ x).symm
          linarith
      have hδ0 : δ = 0 := by
        have hdetR : ((A2.submatrix I' id).map (Int.castRingHom ℝ)).det ≠ 0 := by
          have : ((A2.submatrix I' id).map (Int.castRingHom ℝ)).det = ((A2.submatrix I' id).det : ℝ) := by
            simpa using (RingHom.map_det (Int.castRingHom ℝ) (A2.submatrix I' id)).symm
          rw [this]; exact_mod_cast hI'_det
        by_contra hne; exact hdetR (Matrix.exists_mulVec_eq_zero_iff.mp ⟨δ, hne, hA2δ⟩)
      funext j
      by_cases hj : j ∈ ag.S
      · obtain ⟨x, rfl⟩ := ag.hemb_surj j hj; rw [hδ x, hδ0]; simp
      · exact hdir_out j hj
    -- Box minimality `ha` for `w`: at least one tight constraint of `I'` must be tight at `0`!
    have hex_zero : ∃ x₀ : Fin ag.m, w (ag.emb x₀) = 0 := by
      by_contra hall; push Not at hall
      -- Every row in `I'` must have `(I' p).val < ag.m` (tight at `a_S`)!
      have hall_up : ∀ p : Fin ag.k, (I' p).val < ag.m := by
        intro p; by_contra hge
        have hp := hI'_eq p
        simp only [A2, b2, Matrix.of_apply, dif_neg hge, Int.cast_neg, neg_mul, Finset.sum_neg_distrib,
          Int.cast_zero] at hp
        apply hall ⟨(I' p).val - ag.m, by omega⟩
        dsimp only [w]; rw [extR_emb]; linarith
      -- Then `(A2.submatrix I' id) *ᵥ (tstar - t_a) = 0`, forcing `tstar = t_a`!
      have hdiff0 : ((A2.submatrix I' id).map (Int.castRingHom ℝ)) *ᵥ (fun l => tstar l - (ag.t_a l : ℝ)) = 0 := by
        funext p
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply, id,
          Int.coe_castRingHom, Pi.zero_apply]
        have hp := hI'_eq p
        have hlt := hall_up p
        simp only [A2, b2, Matrix.of_apply, dif_pos hlt] at hp ⊢
        have haR : ∑ l : Fin ag.k, (A ⟨(I' p).val, hlt⟩ l : ℝ) * (ag.t_a l : ℝ) = (a (ag.emb ⟨(I' p).val, hlt⟩) : ℝ) := by
          exact_mod_cast (ag.ha_eq ⟨(I' p).val, hlt⟩).symm
        simp_rw [mul_sub, Finset.sum_sub_distrib]; linarith
      have hdetR : ((A2.submatrix I' id).map (Int.castRingHom ℝ)).det ≠ 0 := by
        have : ((A2.submatrix I' id).map (Int.castRingHom ℝ)).det = ((A2.submatrix I' id).det : ℝ) := by
          simpa using (RingHom.map_det (Int.castRingHom ℝ) (A2.submatrix I' id)).symm
        rw [this]; exact_mod_cast hI'_det
      have hzero : (fun l => tstar l - (ag.t_a l : ℝ)) = 0 := by
        by_contra hne; exact hdetR (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hne, hdiff0⟩)
      apply ht_neta; funext l; have := congrFun hzero l; dsimp at this; linarith
    obtain ⟨x₀, hx₀⟩ := hex_zero
    have hw_ha : ∀ y : Fin s → ℤ, (∀ i, ∑ j, B i j * y j = 0) →
        (∀ j, 0 ≤ y j ∧ y j ≤ ⌈w j⌉) → y = 0 := by
      intro y hy_ker hy_box
      have hy_le_a : ∀ j, 0 ≤ y j ∧ y j ≤ a j := fun j => by
        refine ⟨(hy_box j).1, (hy_box j).2.trans (Int.ceil_le.mpr ?_)⟩
        by_cases hj : j ∈ ag.S
        · obtain ⟨x, rfl⟩ := ag.hemb_surj j hj; dsimp only [w]; rw [extR_emb]; exact (ht_box x).2
        · simp only [w, extR, dif_neg hj, ag.ha_zero_out j hj, Int.cast_zero, le_rfl]
      rcases ha_atom y ⟨hy_ker, hy_le_a⟩ with hy0 | hya
      · exact hy0
      · exfalso
        have hle := (hy_box (ag.emb x₀)).2
        rw [hya, hx₀, Int.ceil_zero] at hle
        have := ag.haS_pos x₀; omega
    -- Apply `bimodular_ray_exists` to `w`!
    obtain ⟨e', j₀, hdet', hj0_out, hw_j0, hw_out⟩ :=
      bimodular_ray_exists B w hr hw_nn hw_ker hw_hi hw_ha hw_nz hd hbi
    refine ⟨Fin.cons j₀ e', ?_⟩
    have hcs : (minor B e' : ℝ) * (∑ j : Fin s, (c j : ℝ) * w j) =
        ∑ j ∈ (Finset.univ \ Finset.univ.image e'), (minor (augment c B) (Fin.cons j e') : ℝ) * w j :=
      cramer_sum hw_ker c e'
    rw [Finset.sum_eq_single_of_mem j₀ hj0_out
      (fun j hj hne => by rw [hw_out j hj hne, mul_zero]), hw_j0, mul_one] at hcs
    have habs := congrArg abs hcs
    rw [abs_mul] at habs
    have hcw_pos : 0 < ∑ j : Fin s, (c j : ℝ) * w j := by
      have hcaR : (0 : ℝ) < ((c ⬝ᵥ a : ℤ) : ℝ) := by exact_mod_cast hca
      linarith
    rw [abs_of_pos hcw_pos] at habs
    have hdet'R : |(minor B e' : ℝ)| = ((2 * d : ℤ) : ℝ) := by exact_mod_cast hdet'
    rw [hdet'R] at habs
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hfinalR : ((c ⬝ᵥ a : ℤ) : ℝ) ≤ |(minor (augment c B) (Fin.cons j₀ e') : ℤ)| := by
      have hMabs : |(minor (augment c B) (Fin.cons j₀ e') : ℝ)| =
          ((|minor (augment c B) (Fin.cons j₀ e')| : ℤ) : ℝ) := by exact_mod_cast rfl
      rw [← hMabs]; push_cast at habs
      nlinarith only [hcost, habs, hd1, hcw_pos]
    exact_mod_cast hfinalR

/-! ### Section 5: Case C (`0 < d < f`, `f ≠ 2d`, Non-Bimodular Two-Magnitude `B`) -/

/-- Reindexing helper: move `p₁` to index `0`, shifting all other indices via `p₁.succAbove`. -/
private noncomputable def finMoveFirst {k : ℕ} (p₁ : Fin (k + 1)) : Fin (k + 1) ≃ Fin (k + 1) :=
  Equiv.ofBijective (Fin.cases p₁ p₁.succAbove) <| by
    rw [← Finite.injective_iff_bijective]
    intro a b
    refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b <;> intro hab
    · rfl
    · simp only [Fin.cases_zero, Fin.cases_succ] at hab
      exact absurd hab.symm (p₁.succAbove_ne b')
    · simp only [Fin.cases_zero, Fin.cases_succ] at hab
      exact absurd hab (p₁.succAbove_ne a')
    · simp only [Fin.cases_succ] at hab
      exact congrArg Fin.succ (p₁.succAbove_right_injective hab)

private lemma finMoveFirst_zero {k : ℕ} (p₁ : Fin (k + 1)) :
    finMoveFirst p₁ 0 = p₁ := rfl

private lemma finMoveFirst_succ {k : ℕ} (p₁ : Fin (k + 1)) (p : Fin k) :
    finMoveFirst p₁ p.succ = p₁.succAbove p := rfl

private lemma abs_det_submatrix_equiv {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (σr σc : Fin n ≃ Fin n) :
    |(M.submatrix σr σc).det| = |M.det| := by
  have h1 : (M.submatrix σr σc).det = ((M.submatrix σr id).submatrix id σc).det := rfl
  rw [h1]
  have hcol : ∀ (A : Matrix (Fin n) (Fin n) R), |(A.submatrix id σc).det| = |A.det| := fun A => by
    rw [Matrix.det_permute' σc A, abs_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σc) with h | h <;> rw [h] <;> simp
  rw [hcol (M.submatrix σr id), ← Matrix.det_transpose (M.submatrix σr id)]
  have ht : (M.submatrix σr id).transpose = M.transpose.submatrix id σr := rfl
  rw [ht, Matrix.det_permute' σr M.transpose, abs_mul, Matrix.det_transpose]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σr) with h | h <;> rw [h] <;> simp

/-- Exact unit-pivot Schur complement determinant identity over any ordered commutative ring:
    if `M p₁ q₁ = ε` with `ε = 1 ∨ ε = -1`, then `|M.det| = |M'.det|`. -/
private lemma det_schur_unit_pivot {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (p₁ q₁ : Fin (k + 1)) {ε : R}
    (hε : ε = 1 ∨ ε = -1) (hpiv : M p₁ q₁ = ε) :
    |M.det| = |(Matrix.of fun (p q : Fin k) =>
      M (p₁.succAbove p) (q₁.succAbove q) - ε * M (p₁.succAbove p) q₁ * M p₁ (q₁.succAbove q)).det| := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  let N : Matrix (Fin (k + 1)) (Fin (k + 1)) R := M.submatrix (finMoveFirst p₁) (finMoveFirst q₁)
  have hMN : |N.det| = |M.det| := abs_det_submatrix_equiv M (finMoveFirst p₁) (finMoveFirst q₁)
  have hN00 : N 0 0 = ε := by
    simp only [N, Matrix.submatrix_apply, finMoveFirst_zero, hpiv]
  let L : Matrix (Fin (k + 1)) (Fin (k + 1)) R := Matrix.of fun i j =>
    if i = j then 1 else if j = 0 then -ε * N i 0 else 0
  have hL_tri : L.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hlt : i < j := hij
    have hne : i ≠ j := ne_of_lt hlt
    have hj0 : j ≠ 0 := by intro h0; subst h0; exact absurd hlt (Fin.not_lt_zero i)
    simp [L, hne, hj0]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    apply Finset.prod_eq_one; intro i _; simp [L]
  let P : Matrix (Fin (k + 1)) (Fin (k + 1)) R := L * N
  have hP0 : ∀ j : Fin (k + 1), P 0 j = N 0 j := fun j => by
    simp only [P, Matrix.mul_apply]
    rw [Finset.sum_eq_single (0 : Fin (k + 1))]
    · simp [L]
    · intro t _ ht
      have h0t : (0 : Fin (k + 1)) ≠ t := ht.symm
      simp [L, h0t, ht]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hP_succ : ∀ (p : Fin k) (j : Fin (k + 1)),
      P p.succ j = N p.succ j - ε * N p.succ 0 * N 0 j := fun p j => by
    simp only [P, Matrix.mul_apply]
    have hne0 : p.succ ≠ 0 := Fin.succ_ne_zero p
    rw [Finset.sum_eq_add (0 : Fin (k + 1)) p.succ]
    · simp only [L, Matrix.of_apply, hne0, ↓reduceIte, one_mul]
      ring
    · exact hne0.symm
    · intro t _ ht
      have hne : p.succ ≠ t := fun h => ht.2 h.symm
      simp [L, hne, ht.1]
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hP_col0 : ∀ p : Fin k, P p.succ 0 = 0 := fun p => by
    rw [hP_succ p 0, hN00]
    calc N p.succ 0 - ε * N p.succ 0 * ε = N p.succ 0 * (1 - ε * ε) := by ring
      _ = 0 := by rw [hε2, sub_self, mul_zero]
  have hP_det : P.det = ε * (P.submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.det_succ_column_zero P]
    rw [Finset.sum_eq_single (0 : Fin (k + 1))]
    · simp only [Fin.val_zero, pow_zero, one_mul, hP0 0, hN00, Fin.succAbove_zero]
    · intro i _ hi
      obtain ⟨p, rfl⟩ := Fin.eq_succ_of_ne_zero hi
      rw [hP_col0 p, mul_zero, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hP_sub : P.submatrix Fin.succ Fin.succ =
      Matrix.of fun (p q : Fin k) =>
        M (p₁.succAbove p) (q₁.succAbove q) - ε * M (p₁.succAbove p) q₁ * M p₁ (q₁.succAbove q) := by
    ext p q
    simp only [Matrix.submatrix_apply, hP_succ p q.succ, Matrix.of_apply, N,
      finMoveFirst_succ, finMoveFirst_zero]
  have hPN : P.det = N.det := by
    simp only [P, Matrix.det_mul, hL_det, one_mul]
  rw [← hMN, ← hPN, hP_det, hP_sub, abs_mul, hε_abs, one_mul]

/-- Corollary: expanding a matrix along a standard-basis column (`1` at `p₁`, `0` elsewhere). -/
private lemma abs_det_unit_col {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (p₁ q₁ : Fin (k + 1))
    (hcol : ∀ i : Fin (k + 1), M i q₁ = if i = p₁ then 1 else 0) :
    |M.det| = |(M.submatrix p₁.succAbove q₁.succAbove).det| := by
  have hpiv : M p₁ q₁ = 1 := by simp [hcol p₁]
  rw [det_schur_unit_pivot M p₁ q₁ (Or.inl rfl) hpiv]
  congr 2; ext p q
  simp only [Matrix.of_apply, Matrix.submatrix_apply, hcol (p₁.succAbove p),
    p₁.succAbove_ne p, ↓reduceIte, mul_zero, zero_mul, sub_zero]

/-- Any `m × m` matrix whose columns are drawn from `[I_r | D]` (restricted to injective rows `I_rows`)
    has `|det|` equal to either `0` or `|(D.submatrix I J).det|` for some square submatrix of `D`. -/
private lemma det_cols_from_id_and_D {r n : ℕ} (D : Matrix (Fin r) (Fin n) ℚ) :
    ∀ (m : ℕ) (I_rows : Fin m → Fin r) (K : Matrix (Fin m) (Fin m) ℚ),
      Function.Injective I_rows →
      (∀ q : Fin m, (∃ a : Fin r, ∀ p : Fin m, K p q = if I_rows p = a then 1 else 0) ∨
        (∃ b : Fin n, ∀ p : Fin m, K p q = D (I_rows p) b)) →
      K.det = 0 ∨ ∃ (k : ℕ) (I : Fin k → Fin r) (J : Fin k → Fin n), |K.det| = |(D.submatrix I J).det| := by
  intro m
  induction m with
  | zero =>
    intro _ K _ _
    right
    refine ⟨0, Fin.elim0, Fin.elim0, ?_⟩
    simp [Matrix.det_fin_zero]
  | succ m ih =>
    intro I_rows K hI_inj hcols
    by_cases hex : ∃ q₁ : Fin (m + 1), ∃ a : Fin r, ∀ p : Fin (m + 1), K p q₁ = if I_rows p = a then 1 else 0
    · obtain ⟨q₁, a, hq₁⟩ := hex
      by_cases ha : ∃ p₁ : Fin (m + 1), I_rows p₁ = a
      · obtain ⟨p₁, hp₁⟩ := ha
        have hunit : ∀ p : Fin (m + 1), K p q₁ = if p = p₁ then 1 else 0 := fun p => by
          rw [hq₁ p]
          by_cases hpp : p = p₁
          · subst hpp; simp [hp₁]
          · have hne : I_rows p ≠ a := fun heq => hpp (hI_inj (heq.trans hp₁.symm))
            simp [hpp, hne]
        have habs := abs_det_unit_col K p₁ q₁ hunit
        have hI' : Function.Injective (I_rows ∘ p₁.succAbove) := hI_inj.comp p₁.succAbove_right_injective
        have hcols' : ∀ q : Fin m,
            (∃ a' : Fin r, ∀ p : Fin m, (K.submatrix p₁.succAbove q₁.succAbove) p q =
              if (I_rows ∘ p₁.succAbove) p = a' then 1 else 0) ∨
            (∃ b : Fin n, ∀ p : Fin m, (K.submatrix p₁.succAbove q₁.succAbove) p q =
              D ((I_rows ∘ p₁.succAbove) p) b) := fun q => by
          rcases hcols (q₁.succAbove q) with ⟨a', ha'⟩ | ⟨b, hb⟩
          · left; exact ⟨a', fun p => ha' (p₁.succAbove p)⟩
          · right; exact ⟨b, fun p => hb (p₁.succAbove p)⟩
        rcases ih (I_rows ∘ p₁.succAbove) (K.submatrix p₁.succAbove q₁.succAbove) hI' hcols' with h0 | ⟨k, I, J, hk⟩
        · left; rw [h0, abs_zero] at habs; exact abs_eq_zero.mp habs
        · right; exact ⟨k, I, J, habs.trans hk⟩
      · left
        apply Matrix.det_eq_zero_of_column_eq_zero q₁
        intro p
        have hne : I_rows p ≠ a := fun heq => ha ⟨p, heq⟩
        simp [hq₁ p, hne]
    · push Not at hex
      have hall : ∀ q : Fin (m + 1), ∃ b : Fin n, ∀ p : Fin (m + 1), K p q = D (I_rows p) b := fun q =>
        (hcols q).resolve_left (fun ⟨a, ha⟩ => let ⟨p, hp⟩ := hex q a; hp (ha p))
      choose J hJ using hall
      right
      refine ⟨m + 1, I_rows, J, ?_⟩
      congr 2; ext p q; exact hJ q p

/-- Conversely, for `e` basic with `minor B e ≠ 0` and `D = B_e⁻¹ * B_{\bar e}`, every square
    subdeterminant of `D` equals `± minor B e' / minor B e` for some column selection `e'`. -/
private lemma det_submatrix_D_eq_minor {r s n : ℕ} (B : Matrix (Fin r) (Fin s) ℤ)
    (e : Fin r → Fin s) (he : minor B e ≠ 0)
    (col : Fin n → Fin s) :
    let B_e : Matrix (Fin r) (Fin r) ℚ := (B.submatrix id e).map (Int.castRingHom ℚ)
    let D : Matrix (Fin r) (Fin n) ℚ := B_e⁻¹ * (B.submatrix id col).map (Int.castRingHom ℚ)
    ∀ (k : ℕ) (I : Fin k → Fin r) (J : Fin k → Fin n),
      (D.submatrix I J).det = 0 ∨
      ∃ e' : Fin r → Fin s, |(D.submatrix I J).det| * |(minor B e : ℚ)| = |(minor B e' : ℚ)| := by
  classical
  intro B_e D k I J
  by_cases hI : Function.Injective I
  · let e' : Fin r → Fin s := fun i =>
      if h : ∃ p : Fin k, I p = i then col (J h.choose) else e i
    have hBe_det : B_e.det = (minor B e : ℚ) := by
      simpa [B_e, minor] using (RingHom.map_det (Int.castRingHom ℚ) (B.submatrix id e)).symm
    have hBe_ne : B_e.det ≠ 0 := by rw [hBe_det]; exact_mod_cast he
    have hBe_unit : IsUnit B_e.det := isUnit_iff_ne_zero.mpr hBe_ne
    let K : Matrix (Fin r) (Fin r) ℚ := B_e⁻¹ * (B.submatrix id e').map (Int.castRingHom ℚ)
    -- Compute each column of `K`: `e_i` for `i ∉ range I`, `D · (J p)` for `i = I p`.
    have hK_col_out : ∀ i : Fin r, (¬ ∃ p : Fin k, I p = i) →
        ∀ a : Fin r, K a i = if a = i then 1 else 0 := by
      intro i hnot a
      have hcol : (fun t => ((B.submatrix id e').map (Int.castRingHom ℚ)) t i) =
          (fun t => B_e t i) := by
        funext t; simp [B_e, e', hnot]
      have hmul : B_e⁻¹ * B_e = 1 := Matrix.nonsing_inv_mul B_e hBe_unit
      have h1 : (B_e⁻¹ * B_e) a i = (1 : Matrix (Fin r) (Fin r) ℚ) a i := congrFun (congrFun hmul a) i
      simp only [K, Matrix.mul_apply, Matrix.one_apply] at h1 ⊢
      calc ∑ t, B_e⁻¹ a t * ((B.submatrix id e').map (Int.castRingHom ℚ)) t i
          = ∑ t, B_e⁻¹ a t * B_e t i := by
            apply Finset.sum_congr rfl; intro t _; rw [congrFun hcol t]
        _ = if a = i then 1 else 0 := h1
    have hK_col_in : ∀ p : Fin k, ∀ a : Fin r, K a (I p) = D a (J p) := by
      intro p a
      have hex : ∃ p' : Fin k, I p' = I p := ⟨p, rfl⟩
      have hch : hex.choose = p := hI hex.choose_spec
      simp only [K, D, Matrix.mul_apply]
      apply Finset.sum_congr rfl; intro t _
      simp [e', hex, hch]
    -- Peel off all `i ∉ range I` columns via induction on `Finset.card`!
    have hpeel : ∀ (m : ℕ) (S : Finset (Fin r)) (f : Fin m ≃ S),
        (∀ p : Fin k, I p ∈ S) →
        |(K.submatrix (fun x => (f x).val) (fun x => (f x).val)).det| = |(D.submatrix I J).det| := by
      intro m
      induction m with
      | zero =>
        intro S f hIS
        have hk0 : k = 0 := by
          by_contra hne
          have hmem := hIS ⟨0, Nat.pos_of_ne_zero hne⟩
          exact Fin.elim0 (f.symm ⟨I ⟨0, Nat.pos_of_ne_zero hne⟩, hmem⟩)
        subst hk0; simp [Matrix.det_fin_zero]
      | succ m ih =>
        intro S f hIS
        by_cases hall : ∀ x : Fin (m + 1), ∃ p : Fin k, I p = (f x).val
        · -- Every element of `S` is in `range I`, so `p ↦ f.symm ⟨I p, hIS p⟩` is a bijection `Fin k ≃ Fin (m + 1)`!
          have hcard : k = m + 1 := by
            have h1 : (Finset.univ.image I).card = k := by
              rw [Finset.card_image_of_injective _ hI, Finset.card_univ, Fintype.card_fin]
            have h2 : Finset.univ.image I = S := by
              ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨p, rfl⟩; exact hIS p
              · intro ha; obtain ⟨p, hp⟩ := hall (f.symm ⟨a, ha⟩)
                exact ⟨p, by simpa using hp⟩
            have h3 : S.card = m + 1 := by
              rw [← Fintype.card_coe]; exact (Fintype.card_congr f.symm).trans (Fintype.card_fin _)
            rw [h2] at h1; omega
          subst hcard
          let σ : Fin (m + 1) ≃ Fin (m + 1) := Equiv.ofBijective (fun p => f.symm ⟨I p, hIS p⟩) <| by
            rw [← Finite.injective_iff_bijective]
            intro p₁ p₂ h
            have h' := congrArg (fun x => (f x).val) h
            simp only [Equiv.apply_symm_apply] at h'
            exact hI h'
          have hsub : (K.submatrix (fun x => (f x).val) (fun x => (f x).val)).submatrix σ σ =
              D.submatrix I J := by
            ext p q
            simp only [Matrix.submatrix_apply, σ, Equiv.ofBijective_apply, Equiv.apply_symm_apply]
            exact hK_col_in q (I p)
          rw [← hsub, abs_det_submatrix_equiv]
        · push Not at hall
          obtain ⟨x₁, hx₁⟩ := hall
          have hunit : ∀ x : Fin (m + 1), (K.submatrix (fun y => (f y).val) (fun y => (f y).val)) x x₁ =
              if x = x₁ then 1 else 0 := fun x => by
            simp only [Matrix.submatrix_apply, hK_col_out (f x₁).val (fun ⟨p, hp⟩ => hx₁ p hp) (f x).val]
            by_cases hxx : x = x₁
            · subst hxx; simp
            · have hne : (f x).val ≠ (f x₁).val := fun h => hxx (f.injective (Subtype.ext h))
              simp [hxx, hne]
          rw [abs_det_unit_col _ x₁ x₁ hunit]
          let S' : Finset (Fin r) := S.erase (f x₁).val
          let f' : Fin m ≃ S' := Equiv.ofBijective
            (fun y => ⟨(f (x₁.succAbove y)).val, Finset.mem_erase.mpr
              ⟨fun h => x₁.succAbove_ne y (f.injective (Subtype.ext h)), (f (x₁.succAbove y)).property⟩⟩) <| by
            have hcardS' : Fintype.card S' = m := by
              rw [Fintype.card_coe, Finset.card_erase_of_mem (f x₁).property]
              have hcardS : S.card = m + 1 := by
                rw [← Fintype.card_coe]; exact (Fintype.card_congr f.symm).trans (Fintype.card_fin _)
              omega
            refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by rw [Fintype.card_fin, hcardS']⟩
            intro y₁ y₂ h
            exact x₁.succAbove_right_injective (f.injective (Subtype.ext (congrArg (fun z : S' => z.val) h)))
          have hIS' : ∀ p : Fin k, I p ∈ S' := fun p =>
            Finset.mem_erase.mpr ⟨fun h => hx₁ p h, hIS p⟩
          exact ih S' f' hIS'
    let f_all : Fin r ≃ (Finset.univ : Finset (Fin r)) :=
      { toFun := fun i => ⟨i, Finset.mem_univ i⟩
        invFun := fun x => x.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hK_eq : |(D.submatrix I J).det| = |K.det| := by
      have h := hpeel r Finset.univ f_all (fun p => Finset.mem_univ (I p))
      exact h.symm
    right
    refine ⟨e', ?_⟩
    have hK_det : K.det = B_e.det⁻¹ * (minor B e' : ℚ) := by
      simp only [K, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      congr 1
      simpa [minor] using (RingHom.map_det (Int.castRingHom ℚ) (B.submatrix id e')).symm
    rw [hK_eq, hK_det, abs_mul, abs_inv, hBe_det]
    have hne : |(minor B e : ℚ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast he)
    rw [mul_comm |(minor B e : ℚ)|⁻¹ _, mul_assoc, inv_mul_cancel₀ hne, mul_one]
  · left
    -- Repeated row in `I` gives determinant `0`
    have hne_pair : ∃ p₁ p₂ : Fin k, p₁ ≠ p₂ ∧ I p₁ = I p₂ := by
      by_contra hall; push Not at hall; exact hI fun p₁ p₂ h => by_contra fun hne => hall p₁ p₂ hne h
    obtain ⟨p₁, p₂, hne, heq⟩ := hne_pair
    exact Matrix.det_zero_of_row_eq hne (funext fun q => by simp [Matrix.submatrix_apply, heq])

/-- Single-entry pivot of a rational matrix `D` on `D i₁ j₁ = ε ∈ {1, -1}` preserves the
    set of subdeterminant magnitudes `{0, 1, λ}`! -/
private lemma pivot_subdet_in {r n : ℕ} (D : Matrix (Fin r) (Fin n) ℚ) {lam : ℚ}
    (hD_sub : ∀ (m : ℕ) (I : Fin m → Fin r) (J : Fin m → Fin n),
      |(D.submatrix I J).det| = 0 ∨ |(D.submatrix I J).det| = 1 ∨ |(D.submatrix I J).det| = lam)
    (i₁ : Fin r) (j₁ : Fin n) {ε : ℚ} (hε : ε = 1 ∨ ε = -1) (hpiv : D i₁ j₁ = ε) :
    let D_new : Matrix (Fin r) (Fin n) ℚ := Matrix.of fun i j =>
      if i = i₁ then (if j = j₁ then ε else ε * D i₁ j)
      else (if j = j₁ then -ε * D i j₁ else D i j - ε * D i j₁ * D i₁ j)
    ∀ (m : ℕ) (I : Fin m → Fin r) (J : Fin m → Fin n),
      |(D_new.submatrix I J).det| = 0 ∨ |(D_new.submatrix I J).det| = 1 ∨ |(D_new.submatrix I J).det| = lam := by
  classical
  intro D_new m I J
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  by_cases hI : Function.Injective I
  · -- Elementary pivot matrix `E`: identity with column `i₁` replaced by column `j₁` of `D`.
    let E : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun i t =>
      if t = i₁ then D i j₁ else if i = t then 1 else 0
    have hE_det : E.det = ε := by
      rw [Matrix.det_apply]
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin r))]
      · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id]
        rw [Finset.prod_eq_single i₁]
        · simp [E, hpiv]
        · intro t _ ht; simp [E, ht]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro σ _ hσ
        have hex : ∃ t : Fin r, t ≠ i₁ ∧ σ t ≠ t := by
          by_contra hall; push Not at hall
          apply hσ; apply Equiv.ext; intro t
          by_cases ht : t = i₁
          · rw [ht]
            by_contra hne
            have h1 : σ (σ i₁) = σ i₁ := hall (σ i₁) hne
            exact hne (σ.injective h1)
          · exact hall t ht
        obtain ⟨t, ht1, ht2⟩ := hex
        have hzero : E (σ t) t = 0 := by simp [E, ht1, ht2]
        have hprod0 : ∏ i : Fin r, E (σ i) i = 0 := Finset.prod_eq_zero (Finset.mem_univ t) hzero
        rw [hprod0, smul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    -- Verify `E * D_new = D_swap` (where col `j₁` is `e_{i₁}` and other cols are cols of `D`)!
    have hED : ∀ (i : Fin r) (j : Fin n), (E * D_new) i j =
        if j = j₁ then (if i = i₁ then 1 else 0) else D i j := by
      intro i j
      simp only [Matrix.mul_apply]
      by_cases hi : i = i₁
      · rw [hi, Finset.sum_eq_single i₁]
        · by_cases hj : j = j₁
          · rw [hj]; simp [E, D_new, hpiv, hε2]
          · simp only [E, D_new, Matrix.of_apply, ↓reduceIte, hj, hpiv]
            calc ε * (ε * D i₁ j) = (ε * ε) * D i₁ j := by ring
              _ = D i₁ j := by rw [hε2, one_mul]
        · intro t _ ht; simp [E, ht, ht.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_add i₁ i]
        · by_cases hj : j = j₁
          · rw [hj]
            simp only [E, D_new, Matrix.of_apply, ↓reduceIte, hi]
            ring
          · simp only [E, D_new, Matrix.of_apply, ↓reduceIte, hi, hj, one_mul]
            ring
        · exact Ne.symm hi
        · intro t _ ht; simp [E, ht.1, Ne.symm ht.2]
        · intro h; exact (h (Finset.mem_univ _)).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
    -- Build `K_new : Matrix (Fin r) (Fin r) ℚ` whose `I p` col is `D_new · (J p)` and `t ∉ range I` col is `e_t`.
    let K_new : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun a t =>
      if h : ∃ p : Fin m, I p = t then D_new a (J h.choose) else if a = t then 1 else 0
    -- Peel identity columns of `K_new` (exact same induction as `det_submatrix_D_eq_minor`)!
    have hK_det_eq : |(D_new.submatrix I J).det| = |K_new.det| := by
      have hpeel : ∀ (k : ℕ) (S : Finset (Fin r)) (f : Fin k ≃ S),
          (∀ p : Fin m, I p ∈ S) →
          |(K_new.submatrix (fun x => (f x).val) (fun x => (f x).val)).det| = |(D_new.submatrix I J).det| := by
        intro k
        induction k with
        | zero =>
          intro S f hIS
          have hm0 : m = 0 := by
            by_contra hne
            exact Fin.elim0 (f.symm ⟨I ⟨0, Nat.pos_of_ne_zero hne⟩, hIS ⟨0, Nat.pos_of_ne_zero hne⟩⟩)
          subst hm0; simp [Matrix.det_fin_zero]
        | succ k ih =>
          intro S f hIS
          by_cases hall : ∀ x : Fin (k + 1), ∃ p : Fin m, I p = (f x).val
          · have hcard : m = k + 1 := by
              have h1 : (Finset.univ.image I).card = m := by
                rw [Finset.card_image_of_injective _ hI, Finset.card_univ, Fintype.card_fin]
              have h2 : Finset.univ.image I = S := by
                ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and]
                exact ⟨fun ⟨p, hp⟩ => hp ▸ hIS p, fun ha => by
                  obtain ⟨p, hp⟩ := hall (f.symm ⟨a, ha⟩); exact ⟨p, by simpa using hp⟩⟩
              have h3 : S.card = k + 1 := by
                rw [← Fintype.card_coe]; exact (Fintype.card_congr f.symm).trans (Fintype.card_fin _)
              rw [h2] at h1; omega
            subst hcard
            let σ : Fin (k + 1) ≃ Fin (k + 1) := Equiv.ofBijective (fun p => f.symm ⟨I p, hIS p⟩) <| by
              rw [← Finite.injective_iff_bijective]
              intro p₁ p₂ h
              have h' := congrArg (fun x => (f x).val) h
              simp only [Equiv.apply_symm_apply] at h'
              exact hI h'
            have hsub : (K_new.submatrix (fun x => (f x).val) (fun x => (f x).val)).submatrix σ σ =
                D_new.submatrix I J := by
              ext p q
              simp only [Matrix.submatrix_apply, σ, Equiv.ofBijective_apply, Equiv.apply_symm_apply,
                K_new, Matrix.of_apply]
              have hex : ∃ p' : Fin (k + 1), I p' = I q := ⟨q, rfl⟩
              rw [dif_pos hex, hI hex.choose_spec]
            rw [← hsub, abs_det_submatrix_equiv]
          · push Not at hall
            obtain ⟨x₁, hx₁⟩ := hall
            have hunit : ∀ x : Fin (k + 1), (K_new.submatrix (fun y => (f y).val) (fun y => (f y).val)) x x₁ =
                if x = x₁ then 1 else 0 := fun x => by
              simp only [Matrix.submatrix_apply, K_new, Matrix.of_apply,
                dif_neg (show ¬∃ p : Fin m, I p = (f x₁).val from fun ⟨p, hp⟩ => hx₁ p hp)]
              by_cases hxx : x = x₁
              · subst hxx; simp
              · have hne : (f x).val ≠ (f x₁).val := fun h => hxx (f.injective (Subtype.ext h))
                simp [hxx, hne]
            rw [abs_det_unit_col _ x₁ x₁ hunit]
            let S' : Finset (Fin r) := S.erase (f x₁).val
            let f' : Fin k ≃ S' := Equiv.ofBijective
              (fun y => ⟨(f (x₁.succAbove y)).val, Finset.mem_erase.mpr
                ⟨fun h => x₁.succAbove_ne y (f.injective (Subtype.ext h)), (f (x₁.succAbove y)).property⟩⟩) <| by
              have hcardS' : Fintype.card S' = k := by
                rw [Fintype.card_coe, Finset.card_erase_of_mem (f x₁).property]
                have hcardS : S.card = k + 1 := by
                  rw [← Fintype.card_coe]; exact (Fintype.card_congr f.symm).trans (Fintype.card_fin _)
                omega
              refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by rw [Fintype.card_fin, hcardS']⟩
              intro y₁ y₂ h
              exact x₁.succAbove_right_injective (f.injective (Subtype.ext (congrArg (fun z : S' => z.val) h)))
            exact ih S' f' (fun p => Finset.mem_erase.mpr ⟨fun h => hx₁ p h, hIS p⟩)
      let f_all : Fin r ≃ (Finset.univ : Finset (Fin r)) :=
        { toFun := fun i => ⟨i, Finset.mem_univ i⟩, invFun := Subtype.val,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      exact (hpeel r Finset.univ f_all (fun p => Finset.mem_univ (I p))).symm
    -- Now every column of `E * K_new` is drawn from `[I_r | D]`!
    have hEK_cols : ∀ t : Fin r,
        (∃ a : Fin r, ∀ i : Fin r, (E * K_new) i t = if i = a then 1 else 0) ∨
        (∃ b : Fin n, ∀ i : Fin r, (E * K_new) i t = D i b) := by
      intro t
      by_cases ht : ∃ p : Fin m, I p = t
      · have hcol : ∀ i : Fin r, (E * K_new) i t = (E * D_new) i (J ht.choose) := fun i => by
          simp only [Matrix.mul_apply]
          apply Finset.sum_congr rfl; intro a _; simp [K_new, ht]
        by_cases hj : J ht.choose = j₁
        · left; refine ⟨i₁, fun i => ?_⟩; rw [hcol i, hED i (J ht.choose), if_pos hj]
        · right; refine ⟨J ht.choose, fun i => ?_⟩; rw [hcol i, hED i (J ht.choose), if_neg hj]
      · have hcol : ∀ i : Fin r, (E * K_new) i t = E i t := fun i => by
          simp only [Matrix.mul_apply]
          rw [Finset.sum_eq_single t]
          · simp [K_new, ht]
          · intro a _ hat; simp [K_new, ht, hat]
          · intro h; exact (h (Finset.mem_univ _)).elim
        by_cases ht1 : t = i₁
        · right; refine ⟨j₁, fun i => ?_⟩; rw [hcol i]; simp [E, ht1]
        · left; refine ⟨t, fun i => ?_⟩; rw [hcol i]; simp [E, ht1]
    have hdet_eq : |(E * K_new).det| = |K_new.det| := by
      rw [Matrix.det_mul, hE_det, abs_mul, hε_abs, one_mul]
    rw [hK_det_eq, ← hdet_eq]
    rcases det_cols_from_id_and_D D r id (E * K_new) Function.injective_id hEK_cols with h0 | ⟨k, I', J', hk⟩
    · left; rw [h0, abs_zero]
    · rw [hk]; exact hD_sub k I' J'
  · left
    have hne_pair : ∃ p₁ p₂ : Fin m, p₁ ≠ p₂ ∧ I p₁ = I p₂ := by
      by_contra hall; push Not at hall; exact hI fun p₁ p₂ h => by_contra fun hne => hall p₁ p₂ hne h
    obtain ⟨p₁, p₂, hne, heq⟩ := hne_pair
    rw [Matrix.det_zero_of_row_eq hne (funext fun q => by simp [Matrix.submatrix_apply, heq]), abs_zero]

/-- Elementary irrationality facts in `ℚ`: `λ² ≠ 2` and `(2λ - 1)² ≠ 5`. -/
private lemma rat_sq_ne_two (lam : ℚ) : lam * lam ≠ 2 := by
  intro h
  have hq : (lam.den : ℚ) ≠ 0 := by exact_mod_cast lam.pos.ne'
  have h1 : (lam.num : ℚ) * (lam.num : ℚ) = 2 * ((lam.den : ℚ) * (lam.den : ℚ)) := by
    have hmul := congrArg (fun x : ℚ => x * (lam.den : ℚ) * (lam.den : ℚ)) h
    have hnum : lam * (lam.den : ℚ) = (lam.num : ℚ) := Rat.mul_den_eq_num lam
    have hL : lam * lam * (lam.den : ℚ) * (lam.den : ℚ) = (lam.num : ℚ) * (lam.num : ℚ) := by
      calc lam * lam * (lam.den : ℚ) * (lam.den : ℚ)
          = (lam * (lam.den : ℚ)) * (lam * (lam.den : ℚ)) := by ring
        _ = (lam.num : ℚ) * (lam.num : ℚ) := by rw [hnum]
    linarith
  have hZ : lam.num * lam.num = 2 * ((lam.den : ℤ) * (lam.den : ℤ)) := by exact_mod_cast h1
  have hN : lam.num.natAbs * lam.num.natAbs = 2 * (lam.den * lam.den) := by
    have := congrArg Int.natAbs hZ
    simpa [Int.natAbs_mul] using this
  have h2num : 2 ∣ lam.num.natAbs :=
    ((Nat.Prime.dvd_mul Nat.prime_two).mp ⟨lam.den * lam.den, hN⟩).elim id id
  obtain ⟨k, hk⟩ := h2num
  have h2den : 2 ∣ lam.den := by
    have hN2 : lam.den * lam.den = 2 * (k * k) := by rw [hk] at hN; linarith
    exact ((Nat.Prime.dvd_mul Nat.prime_two).mp ⟨k * k, hN2⟩).elim id id
  have hcop : Nat.Coprime lam.num.natAbs lam.den := lam.reduced
  have h21 : 2 ∣ 1 := hcop ▸ Nat.dvd_gcd ⟨k, hk⟩ h2den
  omega

private lemma rat_quad_ne_five (lam : ℚ) : (2 * lam - 1) * (2 * lam - 1) ≠ 5 := by
  intro h
  have hnum : lam * (lam.den : ℚ) = (lam.num : ℚ) := Rat.mul_den_eq_num lam
  have h1 : (2 * (lam.num : ℚ) - (lam.den : ℚ)) * (2 * (lam.num : ℚ) - (lam.den : ℚ)) =
      5 * ((lam.den : ℚ) * (lam.den : ℚ)) := by
    have hmul := congrArg (fun x : ℚ => x * (lam.den : ℚ) * (lam.den : ℚ)) h
    have hL : (2 * lam - 1) * (2 * lam - 1) * (lam.den : ℚ) * (lam.den : ℚ) =
        (2 * (lam.num : ℚ) - (lam.den : ℚ)) * (2 * (lam.num : ℚ) - (lam.den : ℚ)) := by
      calc (2 * lam - 1) * (2 * lam - 1) * (lam.den : ℚ) * (lam.den : ℚ)
          = (2 * (lam * (lam.den : ℚ)) - (lam.den : ℚ)) * (2 * (lam * (lam.den : ℚ)) - (lam.den : ℚ)) := by ring
        _ = (2 * (lam.num : ℚ) - (lam.den : ℚ)) * (2 * (lam.num : ℚ) - (lam.den : ℚ)) := by rw [hnum]
    linarith
  have hZ : (2 * lam.num - (lam.den : ℤ)) * (2 * lam.num - (lam.den : ℤ)) =
      5 * ((lam.den : ℤ) * (lam.den : ℤ)) := by exact_mod_cast h1
  let w : ℕ := (2 * lam.num - (lam.den : ℤ)).natAbs
  have hN : w * w = 5 * (lam.den * lam.den) := by
    have := congrArg Int.natAbs hZ
    simpa [w, Int.natAbs_mul] using this
  have h5p : Nat.Prime 5 := by decide
  have h5w : 5 ∣ w := ((h5p.dvd_mul).mp ⟨lam.den * lam.den, hN⟩).elim id id
  obtain ⟨k, hk⟩ := h5w
  have h5den : 5 ∣ lam.den := by
    have hN2 : lam.den * lam.den = 5 * (k * k) := by rw [hk] at hN; linarith
    exact ((h5p.dvd_mul).mp ⟨k * k, hN2⟩).elim id id
  have h5wZ : (5 : ℤ) ∣ (2 * lam.num - (lam.den : ℤ)) := by
    rw [← Int.dvd_natAbs]; exact Int.ofNat_dvd.mpr ⟨k, hk⟩
  have h5denZ : (5 : ℤ) ∣ (lam.den : ℤ) := by exact_mod_cast h5den
  have h5_2num : (5 : ℤ) ∣ 2 * lam.num := by
    have := dvd_add h5wZ h5denZ; simpa using this
  have h5num : 5 ∣ lam.num.natAbs := by
    have h5_2N : 5 ∣ 2 * lam.num.natAbs := by
      have h1 : (5 : ℤ) ∣ ((2 * lam.num).natAbs : ℤ) := Int.dvd_natAbs.mpr h5_2num
      have h2 : 5 ∣ (2 * lam.num).natAbs := Int.ofNat_dvd.mp h1
      simpa [Int.natAbs_mul] using h2
    rcases h5p.dvd_mul.mp h5_2N with h52 | h5n
    · omega
    · exact h5n
  have h51 : 5 ∣ 1 := lam.reduced ▸ Nat.dvd_gcd h5num h5den
  omega

/-- For rational `λ > 1, λ ≠ 2`, if all four entries of a `2 × 2` matrix are in `{±1, ±λ}`
    and its determinant is in `{0, ±1, ±λ}`, then its determinant MUST be `0`. -/
private lemma all_nonzero_2x2_det_zero {lam a b c d : ℚ} (hlam1 : 1 < lam) (hlam2 : lam ≠ 2)
    (ha : |a| = 1 ∨ |a| = lam) (hb : |b| = 1 ∨ |b| = lam)
    (hc : |c| = 1 ∨ |c| = lam) (hd : |d| = 1 ∨ |d| = lam)
    (hdet : |a * d - b * c| = 0 ∨ |a * d - b * c| = 1 ∨ |a * d - b * c| = lam) :
    a * d - b * c = 0 := by
  by_contra hne
  have hlam0 : 0 < lam := by linarith
  have hsq2 : lam * lam ≠ 2 := rat_sq_ne_two lam
  have hq5 : (2 * lam - 1) * (2 * lam - 1) ≠ 5 := rat_quad_ne_five lam
  have hdet_nz : |a * d - b * c| = 1 ∨ |a * d - b * c| = lam :=
    hdet.resolve_left (abs_ne_zero.mpr hne)
  -- Check `|a*d| ∈ {1, lam, lam*lam}` and `|b*c| ∈ {1, lam, lam*lam}`!
  have had : a * d = 1 ∨ a * d = -1 ∨ a * d = lam ∨ a * d = -lam ∨ a * d = lam * lam ∨ a * d = -(lam * lam) := by
    rcases ha with ha | ha <;> rcases hd with hd | hd
    · have : |a * d| = 1 := by rw [abs_mul, ha, hd, mul_one]
      rcases abs_eq (by norm_num : (0 : ℚ) ≤ 1) |>.mp this with h | h <;> simp [h]
    · have : |a * d| = lam := by rw [abs_mul, ha, hd, one_mul]
      rcases abs_eq hlam0.le |>.mp this with h | h <;> simp [h]
    · have : |a * d| = lam := by rw [abs_mul, ha, hd, mul_one]
      rcases abs_eq hlam0.le |>.mp this with h | h <;> simp [h]
    · have : |a * d| = lam * lam := by rw [abs_mul, ha, hd]
      rcases abs_eq (mul_nonneg hlam0.le hlam0.le) |>.mp this with h | h <;> simp [h]
  have hbc : b * c = 1 ∨ b * c = -1 ∨ b * c = lam ∨ b * c = -lam ∨ b * c = lam * lam ∨ b * c = -(lam * lam) := by
    rcases hb with hb | hb <;> rcases hc with hc | hc
    · have : |b * c| = 1 := by rw [abs_mul, hb, hc, mul_one]
      rcases abs_eq (by norm_num : (0 : ℚ) ≤ 1) |>.mp this with h | h <;> simp [h]
    · have : |b * c| = lam := by rw [abs_mul, hb, hc, one_mul]
      rcases abs_eq hlam0.le |>.mp this with h | h <;> simp [h]
    · have : |b * c| = lam := by rw [abs_mul, hb, hc, mul_one]
      rcases abs_eq hlam0.le |>.mp this with h | h <;> simp [h]
    · have : |b * c| = lam * lam := by rw [abs_mul, hb, hc]
      rcases abs_eq (mul_nonneg hlam0.le hlam0.le) |>.mp this with h | h <;> simp [h]
  have hval : a * d - b * c = 1 ∨ a * d - b * c = -1 ∨ a * d - b * c = lam ∨ a * d - b * c = -lam := by
    rcases hdet_nz with h | h
    · rcases abs_eq (by norm_num : (0 : ℚ) ≤ 1) |>.mp h with h1 | h1 <;> simp [h1]
    · rcases abs_eq hlam0.le |>.mp h with h1 | h1 <;> simp [h1]
  rcases had with h1 | h1 | h1 | h1 | h1 | h1 <;>
    rcases hbc with h2 | h2 | h2 | h2 | h2 | h2 <;>
    rw [h1, h2] at hval <;>
    rcases hval with h3 | h3 | h3 | h3 <;>
    first | nlinarith | (apply hlam2; nlinarith) | (apply hsq2; nlinarith) | (apply hq5; nlinarith)

/-- Rank-1 decomposition of a matrix `D` whose `1 × 1` and `2 × 2` subdeterminants lie in `{0, ±1, ±λ}`
    with rational `λ > 1, λ ≠ 2`: `D = D₀ + λ u vᵀ` with `{0, ±1}` entries and disjoint support. -/
private lemma D_rank1_decomp {r n : ℕ} (D : Matrix (Fin r) (Fin n) ℚ) {lam : ℚ}
    (hlam1 : 1 < lam) (hlam2 : lam ≠ 2)
    (hD_sub : ∀ (m : ℕ) (I : Fin m → Fin r) (J : Fin m → Fin n),
      |(D.submatrix I J).det| = 0 ∨ |(D.submatrix I J).det| = 1 ∨ |(D.submatrix I J).det| = lam) :
    ∃ (D₀ : Matrix (Fin r) (Fin n) ℤ) (u : Fin r → ℤ) (v : Fin n → ℤ),
      (∀ i j, D₀ i j = 0 ∨ D₀ i j = 1 ∨ D₀ i j = -1) ∧
      (∀ i, u i = 0 ∨ u i = 1 ∨ u i = -1) ∧
      (∀ j, v j = 0 ∨ v j = 1 ∨ v j = -1) ∧
      (∀ i j, u i ≠ 0 → v j ≠ 0 → D₀ i j = 0) ∧
      (((∃ i₀, u i₀ ≠ 0) ∧ (∃ j₀, v j₀ ≠ 0)) ∨ (u = 0 ∧ v = 0)) ∧
      (∀ i j, D i j = (D₀ i j : ℚ) + lam * (u i : ℚ) * (v j : ℚ)) := by
  classical
  have h1 : ∀ i j, |D i j| = 0 ∨ |D i j| = 1 ∨ |D i j| = lam := fun i j => by
    simpa [Matrix.det_fin_one] using hD_sub 1 (fun _ => i) (fun _ => j)
  have h2 : ∀ i₁ i₂ j₁ j₂,
      |D i₁ j₁ * D i₂ j₂ - D i₁ j₂ * D i₂ j₁| = 0 ∨
      |D i₁ j₁ * D i₂ j₂ - D i₁ j₂ * D i₂ j₁| = 1 ∨
      |D i₁ j₁ * D i₂ j₂ - D i₁ j₂ * D i₂ j₁| = lam := fun i₁ i₂ j₁ j₂ => by
    have hd := hD_sub 2 ![i₁, i₂] ![j₁, j₂]
    rw [Matrix.det_fin_two] at hd
    simpa [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using hd
  have hlam0 : 0 < lam := by linarith
  by_cases hex : ∃ i₀ j₀, |D i₀ j₀| = lam
  · obtain ⟨i₀, j₀, h0⟩ := hex
    let s₀ : ℤ := if D i₀ j₀ = lam then 1 else -1
    have hs₀_eq : D i₀ j₀ = (s₀ : ℚ) * lam := by
      rcases abs_eq hlam0.le |>.mp h0 with h | h
      · simp [s₀, h]
      · simp [s₀, h]
    have hs₀_sq : (s₀ : ℚ) * (s₀ : ℚ) = 1 := by
      dsimp [s₀]; split_ifs <;> norm_num
    let u : Fin r → ℤ := fun i =>
      if D i j₀ = lam then 1 else if D i j₀ = -lam then -1 else 0
    let v : Fin n → ℤ := fun j =>
      if D i₀ j = (s₀ : ℚ) * lam then 1 else if D i₀ j = -((s₀ : ℚ) * lam) then -1 else 0
    have hu_vals : ∀ i, u i = 0 ∨ u i = 1 ∨ u i = -1 := fun i => by
      dsimp [u]; split_ifs <;> simp
    have hv_vals : ∀ j, v j = 0 ∨ v j = 1 ∨ v j = -1 := fun j => by
      dsimp [v]; split_ifs <;> simp
    have hu_nz : ∀ i, u i ≠ 0 ↔ |D i j₀| = lam := fun i => by
      dsimp [u]; split_ifs with hA hB
      · simp [hA, abs_of_pos hlam0]
      · simp [hB, abs_neg, abs_of_pos hlam0]
      · constructor
        · intro h; exact (h rfl).elim
        · intro habs; rcases abs_eq hlam0.le |>.mp habs with h | h
          · exact (hA h).elim
          · exact (hB h).elim
    have hv_nz : ∀ j, v j ≠ 0 ↔ |D i₀ j| = lam := fun j => by
      have hs0_abs : |(s₀ : ℚ) * lam| = lam := by
        dsimp [s₀]; split_ifs <;> simp [abs_of_pos hlam0]
      dsimp [v]; split_ifs with hA hB
      · simp [hA, hs0_abs]
      · simp [hB, abs_neg, hs0_abs]
      · constructor
        · intro h; exact (h rfl).elim
        · intro habs
          have hpm : D i₀ j = (s₀ : ℚ) * lam ∨ D i₀ j = -((s₀ : ℚ) * lam) := by
            rcases abs_eq hlam0.le |>.mp habs with h | h <;> dsimp [s₀] at hA hB ⊢ <;> split_ifs <;> simp [h]
          rcases hpm with h | h
          · exact (hA h).elim
          · exact (hB h).elim
    have hu_eq : ∀ i, u i ≠ 0 → D i j₀ = (u i : ℚ) * lam := fun i hne => by
      dsimp [u] at hne ⊢; split_ifs at hne ⊢ with hA hB
      · simp [hA]
      · simp [hB]
      · exact (hne rfl).elim
    have hv_eq : ∀ j, v j ≠ 0 → D i₀ j = (v j : ℚ) * (s₀ : ℚ) * lam := fun j hne => by
      dsimp [v] at hne ⊢; split_ifs at hne ⊢ with hA hB
      · simp [hA]
      · simp [hB]
      · exact (hne rfl).elim
    -- Key rectangle property: `|D i j| = lam ↔ u i ≠ 0 ∧ v j ≠ 0`, and then `D i j = lam * u i * v j`!
    have hrect_fwd : ∀ i j, u i ≠ 0 → v j ≠ 0 → D i j = lam * (u i : ℚ) * (v j : ℚ) := by
      intro i j hui hvj
      have hDi : |D i j₀| = lam := (hu_nz i).mp hui
      have hDj : |D i₀ j| = lam := (hv_nz j).mp hvj
      have hDij_ne0 : D i j ≠ 0 := by
        intro hzero
        have hd := h2 i₀ i j₀ j
        rw [hzero, mul_zero, zero_sub, abs_neg, abs_mul, hDj, hDi] at hd
        rcases hd with h | h | h <;> nlinarith
      have hDij_nz : |D i j| = 1 ∨ |D i j| = lam := (h1 i j).resolve_left (abs_ne_zero.mpr hDij_ne0)
      have hdet0 := all_nonzero_2x2_det_zero hlam1 hlam2 (Or.inr h0) (Or.inr hDj) (Or.inr hDi) hDij_nz (h2 i₀ i j₀ j)
      rw [hs₀_eq, hu_eq i hui, hv_eq j hvj] at hdet0
      have hmul : (s₀ : ℚ) * lam * (D i j - lam * (u i : ℚ) * (v j : ℚ)) = 0 := by linarith
      have hs0_ne : (s₀ : ℚ) ≠ 0 := by dsimp [s₀]; split_ifs <;> norm_num
      have h0' := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hs0_ne hlam0.ne')
      linarith
    have hrect_bwd : ∀ i j, |D i j| = lam → u i ≠ 0 ∧ v j ≠ 0 := by
      intro i j hDij
      have hDi_ne0 : D i j₀ ≠ 0 := by
        intro hzero
        have hd := h2 i₀ i j₀ j
        rw [hzero, mul_zero, sub_zero, abs_mul, h0, hDij] at hd
        rcases hd with h | h | h <;> nlinarith
      have hDj_ne0 : D i₀ j ≠ 0 := by
        intro hzero
        have hd := h2 i₀ i j₀ j
        rw [hzero, zero_mul, sub_zero, abs_mul, h0, hDij] at hd
        rcases hd with h | h | h <;> nlinarith
      have hDi_nz : |D i j₀| = 1 ∨ |D i j₀| = lam := (h1 i j₀).resolve_left (abs_ne_zero.mpr hDi_ne0)
      have hDj_nz : |D i₀ j| = 1 ∨ |D i₀ j| = lam := (h1 i₀ j).resolve_left (abs_ne_zero.mpr hDj_ne0)
      have hdet0 := all_nonzero_2x2_det_zero hlam1 hlam2 (Or.inr h0) hDj_nz hDi_nz (Or.inr hDij) (h2 i₀ i j₀ j)
      have habs : lam * lam = |D i₀ j| * |D i j₀| := by
        have heq : D i₀ j₀ * D i j = D i₀ j * D i j₀ := by linarith
        have := congrArg abs heq
        simpa [abs_mul, h0, hDij] using this
      have hDi_eq : |D i j₀| = lam := by
        rcases hDi_nz with hA | hA <;> rcases hDj_nz with hB | hB <;> rw [hA, hB] at habs <;> nlinarith
      have hDj_eq : |D i₀ j| = lam := by
        rcases hDi_nz with hA | hA <;> rcases hDj_nz with hB | hB <;> rw [hA, hB] at habs <;> nlinarith
      exact ⟨(hu_nz i).mpr hDi_eq, (hv_nz j).mpr hDj_eq⟩
    let D₀ : Matrix (Fin r) (Fin n) ℤ := Matrix.of fun i j =>
      if u i ≠ 0 ∧ v j ≠ 0 then 0
      else if D i j = 1 then 1
      else if D i j = -1 then -1
      else 0
    refine ⟨D₀, u, v, ?_, hu_vals, hv_vals, ?_, Or.inl ⟨⟨i₀, (hu_nz i₀).mpr h0⟩, ⟨j₀, (hv_nz j₀).mpr h0⟩⟩, ?_⟩
    · intro i j; dsimp [D₀]; split_ifs <;> simp
    · intro i j hui hvj; simp [D₀, hui, hvj]
    · intro i j
      by_cases huv : u i ≠ 0 ∧ v j ≠ 0
      · simp only [D₀, Matrix.of_apply, if_pos huv, Int.cast_zero, zero_add]
        exact hrect_fwd i j huv.1 huv.2
      · have huv0 : (u i : ℚ) * (v j : ℚ) = 0 := by
          by_cases hu0 : u i = 0
          · simp [hu0]
          · have hv0 : v j = 0 := by tauto
            simp [hv0]
        have hnotlam : |D i j| ≠ lam := fun h => huv (hrect_bwd i j h)
        have hD01 : |D i j| = 0 ∨ |D i j| = 1 := (h1 i j).elim Or.inl (fun h => h.elim Or.inr (fun h' => absurd h' hnotlam))
        have hterm : lam * (u i : ℚ) * (v j : ℚ) = 0 := by
          rw [mul_assoc, huv0, mul_zero]
        rw [hterm, add_zero]
        simp only [D₀, Matrix.of_apply, if_neg huv]
        rcases hD01 with hzero | hone
        · have hz : D i j = 0 := abs_eq_zero.mp hzero
          simp [hz]
        · rcases abs_eq (by norm_num : (0 : ℚ) ≤ 1) |>.mp hone with hA | hB
          · simp [hA]
          · simp [hB]
  · push Not at hex
    let D₀ : Matrix (Fin r) (Fin n) ℤ := Matrix.of fun i j =>
      if D i j = 1 then 1 else if D i j = -1 then -1 else 0
    refine ⟨D₀, 0, 0, ?_, fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun _ _ h => (h rfl).elim,
      Or.inr ⟨rfl, rfl⟩, ?_⟩
    · intro i j; dsimp [D₀]; split_ifs <;> simp
    · intro i j
      simp only [Pi.zero_apply, Int.cast_zero, mul_zero, add_zero, D₀, Matrix.of_apply]
      have hD01 : |D i j| = 0 ∨ |D i j| = 1 := (h1 i j).elim Or.inl (fun h => h.elim Or.inr (fun h' => absurd h' (hex i j)))
      rcases hD01 with hzero | hone
      · have hz : D i j = 0 := abs_eq_zero.mp hzero
        simp [hz]
      · rcases abs_eq (by norm_num : (0 : ℚ) ≤ 1) |>.mp hone with hA | hB
        · simp [hA]
        · simp [hB]

/-- Bordered integer matrix `H = [[D₀, u], [vᵀ, 0]] : Matrix (Fin (r + 1)) (Fin (n + 1)) ℤ`. -/
private def borderH {r n : ℕ} (D₀ : Matrix (Fin r) (Fin n) ℤ) (u : Fin r → ℤ) (v : Fin n → ℤ) :
    Matrix (Fin (r + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j =>
    Fin.lastCases
      (Fin.lastCases 0 v j)
      (fun i' => Fin.lastCases (u i') (fun j' => D₀ i' j') j)
      i

/-- **Inductive Single-Pivot TU Theorem:** If `D = D₀ + λ u vᵀ` (with `λ ∈ ℚ, λ > 1, λ ≠ 2`,
    entries of `D₀, u, v` in `{0, ±1}`, disjoint support, and either `u ≠ 0 ∧ v ≠ 0` or `u = 0 ∧ v = 0`)
    has all subdeterminants in `{0, ±1, ±λ}`, then `H = [[D₀, u], [vᵀ, 0]]` is totally unimodular! -/
private theorem tu_decomp_induction (k : ℕ) :
    ∀ {r n : ℕ} (D₀ : Matrix (Fin r) (Fin n) ℤ) (u : Fin r → ℤ) (v : Fin n → ℤ) {lam : ℚ},
      1 < lam → lam ≠ 2 →
      (∀ i j, D₀ i j = 0 ∨ D₀ i j = 1 ∨ D₀ i j = -1) →
      (∀ i, u i = 0 ∨ u i = 1 ∨ u i = -1) →
      (∀ j, v j = 0 ∨ v j = 1 ∨ v j = -1) →
      (∀ i j, u i ≠ 0 → v j ≠ 0 → D₀ i j = 0) →
      (((∃ i₀, u i₀ ≠ 0) ∧ (∃ j₀, v j₀ ≠ 0)) ∨ (u = 0 ∧ v = 0)) →
      (∀ (m : ℕ) (I : Fin m → Fin r) (J : Fin m → Fin n),
        let D : Matrix (Fin r) (Fin n) ℚ := Matrix.of fun i j => (D₀ i j : ℚ) + lam * (u i : ℚ) * (v j : ℚ)
        |(D.submatrix I J).det| = 0 ∨ |(D.submatrix I J).det| = 1 ∨ |(D.submatrix I J).det| = lam) →
      ∀ (I : Fin k → Fin (r + 1)) (J : Fin k → Fin (n + 1)),
        |((borderH D₀ u v).submatrix I J).det| ≤ 1 := by
  classical
  induction k with
  | zero =>
    intro r n D₀ u v lam _ _ _ _ _ _ _ _ I J
    simp [Matrix.det_fin_zero]
  | succ k ih =>
    intro r n D₀ u v lam hlam1 hlam2 hD0 hu hv hdisj huv_nz hD_sub I J
    let H := borderH D₀ u v
    let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := H.submatrix I J
    let D : Matrix (Fin r) (Fin n) ℚ := Matrix.of fun i j => (D₀ i j : ℚ) + lam * (u i : ℚ) * (v j : ℚ)
    by_cases hIJ : Function.Injective I ∧ Function.Injective J
    · obtain ⟨hI_inj, hJ_inj⟩ := hIJ
      -- Check if `M` contains a nonzero `D₀` entry!
      by_cases hpiv : ∃ (p₁ q₁ : Fin (k + 1)) (i₁ : Fin r) (j₁ : Fin n),
          I p₁ = i₁.castSucc ∧ J q₁ = j₁.castSucc ∧ D₀ i₁ j₁ ≠ 0
      · obtain ⟨p₁, q₁, i₁, j₁, hIp₁, hJq₁, hD0_ne⟩ := hpiv
        let ε : ℤ := D₀ i₁ j₁
        have hε : ε = 1 ∨ ε = -1 := (hD0 i₁ j₁).resolve_left hD0_ne
        have hεQ : (ε : ℚ) = 1 ∨ (ε : ℚ) = -1 := by rcases hε with h | h <;> simp [h]
        have hε2 : ε * ε = 1 := by rcases hε with h | h <;> simp [h]
        have huv1 : u i₁ = 0 ∨ v j₁ = 0 := by
          by_contra hboth; push Not at hboth; exact hD0_ne (hdisj i₁ j₁ hboth.1 hboth.2)
        have hD_piv : D i₁ j₁ = (ε : ℚ) := by
          simp only [D, Matrix.of_apply]
          rcases huv1 with hu0 | hv0
          · simp [hu0, ε]
          · simp [hv0, ε]
        -- Define explicit integer Schur-complement pivot `(D₀_new, u_new, v_new)`
        let D₀_new : Matrix (Fin r) (Fin n) ℤ := Matrix.of fun i j =>
          if i = i₁ then (if j = j₁ then ε else ε * D₀ i₁ j)
          else (if j = j₁ then -ε * D₀ i j₁ else D₀ i j - ε * D₀ i j₁ * D₀ i₁ j)
        let u_new : Fin r → ℤ := fun i =>
          if i = i₁ then ε * u i₁ else u i - ε * D₀ i j₁ * u i₁
        let v_new : Fin n → ℤ := fun j =>
          if j = j₁ then -ε * v j₁ else v j - ε * D₀ i₁ j * v j₁
        -- Algebraic identity: `D_new` from `pivot_subdet_in` equals `D₀_new + λ u_new v_newᵀ`!
        let D_new : Matrix (Fin r) (Fin n) ℚ := Matrix.of fun i j =>
          if i = i₁ then (if j = j₁ then (ε : ℚ) else (ε : ℚ) * D i₁ j)
          else (if j = j₁ then -(ε : ℚ) * D i j₁ else D i j - (ε : ℚ) * D i j₁ * D i₁ j)
        have hD_new_eq : ∀ i j, D_new i j = (D₀_new i j : ℚ) + lam * (u_new i : ℚ) * (v_new j : ℚ) := by
          intro i j
          simp only [D_new, D₀_new, u_new, v_new, D, Matrix.of_apply]
          by_cases hi : i = i₁ <;> by_cases hj : j = j₁
          · subst hi; subst hj; simp only [↓reduceIte]
            rcases huv1 with hu0 | hv0
            · simp [hu0]
            · simp [hv0]
          · subst hi; simp only [↓reduceIte, hj]
            rcases huv1 with hu0 | hv0
            · simp [hu0]
            · simp [hv0]; ring
          · subst hj; simp only [hi, ↓reduceIte]
            rcases huv1 with hu0 | hv0
            · simp [hu0]; ring
            · simp [hv0]
          · simp only [hi, hj, ↓reduceIte]
            rcases huv1 with hu0 | hv0
            · simp [hu0]; ring
            · simp [hv0]; ring
        have hD_new_sub : ∀ (m : ℕ) (I' : Fin m → Fin r) (J' : Fin m → Fin n),
            |(D_new.submatrix I' J').det| = 0 ∨ |(D_new.submatrix I' J').det| = 1 ∨ |(D_new.submatrix I' J').det| = lam :=
          pivot_subdet_in D hD_sub i₁ j₁ hεQ hD_piv
        -- Verify entries of `D₀_new, u_new, v_new` lie in `{0, 1, -1}`!
        have hD0_new_vals : ∀ i j, D₀_new i j = 0 ∨ D₀_new i j = 1 ∨ D₀_new i j = -1 := by
          intro i j
          dsimp only [D₀_new, Matrix.of_apply]
          by_cases hi : i = i₁ <;> by_cases hj : j = j₁
          · simp only [hi, hj, ↓reduceIte]; rcases hε with h | h <;> simp [h]
          · simp only [hi, hj, ↓reduceIte]; rcases hε with h | h <;> rcases hD0 i₁ j with h' | h' | h' <;> simp [h, h']
          · simp only [hi, hj, ↓reduceIte]; rcases hε with h | h <;> rcases hD0 i j₁ with h' | h' | h' <;> simp [h, h']
          · simp only [hi, hj, ↓reduceIte]
            by_cases h1 : D₀ i j = 0 ∨ D₀ i j₁ = 0 ∨ D₀ i₁ j = 0
            · rcases h1 with h | h | h
              · rcases hε with h' | h' <;> rcases hD0 i j₁ with h2 | h2 | h2 <;> rcases hD0 i₁ j with h3 | h3 | h3 <;> simp [h, h', h2, h3]
              · rcases hD0 i j with h2 | h2 | h2 <;> simp [h, h2]
              · rcases hD0 i j with h2 | h2 | h2 <;> simp [h, h2]
            · push Not at h1
              -- All 4 entries of `D₀` on `(i₁, i) × (j₁, j)` are nonzero → all 4 `u*v` are `0`!
              have h0_ij : u i * v j = 0 := by
                by_contra hne; exact h1.1 (hdisj i j (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne))
              have h0_ij1 : u i * v j₁ = 0 := by
                by_contra hne; exact h1.2.1 (hdisj i j₁ (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne))
              have h0_i1j : u i₁ * v j = 0 := by
                by_contra hne; exact h1.2.2 (hdisj i₁ j (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne))
              have hdet2 : |(D.submatrix ![i₁, i] ![j₁, j]).det| = 0 ∨
                  |(D.submatrix ![i₁, i] ![j₁, j]).det| = 1 ∨ |(D.submatrix ![i₁, i] ![j₁, j]).det| = lam :=
                hD_sub 2 ![i₁, i] ![j₁, j]
              have hdet_eq : (D.submatrix ![i₁, i] ![j₁, j]).det = (ε : ℚ) * ((D₀ i j - ε * D₀ i j₁ * D₀ i₁ j : ℤ) : ℚ) := by
                simp only [Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                  D, Matrix.of_apply]
                have hq_ij : (u i : ℚ) * (v j : ℚ) = 0 := by exact_mod_cast h0_ij
                have hq_ij1 : (u i : ℚ) * (v j₁ : ℚ) = 0 := by exact_mod_cast h0_ij1
                have hq_i1j : (u i₁ : ℚ) * (v j : ℚ) = 0 := by exact_mod_cast h0_i1j
                have hq_i1j1 : (u i₁ : ℚ) * (v j₁ : ℚ) = 0 := by rcases huv1 with h | h <;> simp [h]
                simp only [mul_assoc, hq_ij, hq_ij1, hq_i1j, hq_i1j1, mul_zero, add_zero]
                push_cast
                have hε2Q : (ε : ℚ) * (ε : ℚ) = 1 := by exact_mod_cast hε2
                calc (D₀ i₁ j₁ : ℚ) * (D₀ i j : ℚ) - (D₀ i₁ j : ℚ) * (D₀ i j₁ : ℚ)
                    = (ε : ℚ) * (D₀ i j : ℚ) - ((ε : ℚ) * (ε : ℚ)) * (D₀ i j₁ : ℚ) * (D₀ i₁ j : ℚ) := by
                      rw [hε2Q]; change (ε : ℚ) * _ - _ = _; ring
                  _ = (ε : ℚ) * ((D₀ i j : ℚ) - (ε : ℚ) * (D₀ i j₁ : ℚ) * (D₀ i₁ j : ℚ)) := by ring
                  _ = (ε : ℚ) * ((D₀ i j : ℚ) - (ε : ℚ) * ((D₀ i j₁ : ℚ) * (D₀ i₁ j : ℚ))) := by ring
              rw [hdet_eq, abs_mul] at hdet2
              have hε_absQ : |(ε : ℚ)| = 1 := by rcases hεQ with h | h <;> simp [h]
              rw [hε_absQ, one_mul] at hdet2
              -- Since `D₀ i j - ε D₀ i j₁ D₀ i₁ j ∈ {-2, 0, 2}` and `λ ≠ 2`, it cannot be `±2`!
              rcases hε with hE | hE <;> rcases hD0 i j with hA | hA | hA <;>
                rcases hD0 i j₁ with hB | hB | hB <;> rcases hD0 i₁ j with hC | hC | hC <;>
                (simp only [hE, hA, hB, hC] at hdet2 ⊢; norm_num at hdet2 ⊢)
              all_goals rcases hdet2 with h | h | h
              all_goals first | linarith | (apply hlam2; linarith)
        have hu_new_vals : ∀ i, u_new i = 0 ∨ u_new i = 1 ∨ u_new i = -1 := by
          intro i
          dsimp only [u_new]
          by_cases hi : i = i₁
          · simp only [hi, ↓reduceIte]; rcases hε with h | h <;> rcases hu i₁ with h' | h' | h' <;> simp [h, h']
          · simp only [hi, ↓reduceIte]
            by_cases h0 : u i₁ = 0 ∨ u i = 0 ∨ D₀ i j₁ = 0
            · rcases h0 with h | h | h
              · rcases hu i with h' | h' | h' <;> simp [h, h']
              · rcases hε with h' | h' <;> rcases hu i₁ with h2 | h2 | h2 <;> rcases hD0 i j₁ with h3 | h3 | h3 <;> simp [h, h', h2, h3]
              · rcases hu i with h' | h' | h' <;> simp [h, h']
            · push Not at h0
              -- `u i₁ ≠ 0` forces `v j₁ = 0` and `∃ j₀, v j₀ ≠ 0`!
              have hvj1 : v j₁ = 0 := huv1.resolve_left h0.1
              have hj0_ex : ∃ j₀ : Fin n, v j₀ ≠ 0 := by
                rcases huv_nz with ⟨_, hj0⟩ | ⟨hu0, _⟩
                · exact hj0
                · exact absurd (congrFun hu0 i₁) h0.1
              obtain ⟨j₀, hvj0⟩ := hj0_ex
              have hD0_i1j0 : D₀ i₁ j₀ = 0 := hdisj i₁ j₀ h0.1 hvj0
              have hD0_ij0 : D₀ i j₀ = 0 := hdisj i j₀ h0.2.1 hvj0
              have hdet2 : |(D.submatrix ![i₁, i] ![j₁, j₀]).det| = 0 ∨
                  |(D.submatrix ![i₁, i] ![j₁, j₀]).det| = 1 ∨ |(D.submatrix ![i₁, i] ![j₁, j₀]).det| = lam :=
                hD_sub 2 ![i₁, i] ![j₁, j₀]
              have hdet_eq : (D.submatrix ![i₁, i] ![j₁, j₀]).det =
                  (ε : ℚ) * lam * (v j₀ : ℚ) * ((u i - ε * D₀ i j₁ * u i₁ : ℤ) : ℚ) := by
                simp only [Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                  D, Matrix.of_apply, hvj1, hD0_i1j0, hD0_ij0, Int.cast_zero, mul_zero,
                  add_zero, zero_add]
                push_cast
                have hε2Q : (ε : ℚ) * (ε : ℚ) = 1 := by exact_mod_cast hε2
                calc (D₀ i₁ j₁ : ℚ) * (lam * (u i : ℚ) * (v j₀ : ℚ)) - (lam * (u i₁ : ℚ) * (v j₀ : ℚ)) * (D₀ i j₁ : ℚ)
                    = (ε : ℚ) * lam * (v j₀ : ℚ) * (u i : ℚ) - ((ε : ℚ) * (ε : ℚ)) * lam * (v j₀ : ℚ) * (D₀ i j₁ : ℚ) * (u i₁ : ℚ) := by
                      rw [hε2Q]; change (ε : ℚ) * _ - _ = _; ring
                  _ = (ε : ℚ) * lam * (v j₀ : ℚ) * ((u i : ℚ) - (ε : ℚ) * (D₀ i j₁ : ℚ) * (u i₁ : ℚ)) := by ring
              rw [hdet_eq, abs_mul, abs_mul, abs_mul] at hdet2
              have hε_absQ : |(ε : ℚ)| = 1 := by rcases hεQ with h | h <;> simp [h]
              have hv0_absQ : |(v j₀ : ℚ)| = 1 := by rcases (hv j₀).resolve_left hvj0 with h | h <;> simp [h]
              rw [hε_absQ, hv0_absQ, one_mul, mul_one, abs_of_pos (by linarith : 0 < lam)] at hdet2
              rcases hε with hE | hE <;> rcases hu i with hA | hA | hA <;>
                rcases hu i₁ with hB | hB | hB <;> rcases hD0 i j₁ with hC | hC | hC <;>
                simp only [hE, hA, hB, hC] at hdet2 ⊢ <;> norm_num at hdet2 ⊢
              all_goals rcases hdet2 with h | h | h <;> linarith
        have hv_new_vals : ∀ j, v_new j = 0 ∨ v_new j = 1 ∨ v_new j = -1 := by
          intro j
          dsimp only [v_new]
          by_cases hj : j = j₁
          · simp only [hj, ↓reduceIte]; rcases hε with h | h <;> rcases hv j₁ with h' | h' | h' <;> simp [h, h']
          · simp only [hj, ↓reduceIte]
            by_cases h0 : v j₁ = 0 ∨ v j = 0 ∨ D₀ i₁ j = 0
            · rcases h0 with h | h | h
              · rcases hv j with h' | h' | h' <;> simp [h, h']
              · rcases hε with h' | h' <;> rcases hv j₁ with h2 | h2 | h2 <;> rcases hD0 i₁ j with h3 | h3 | h3 <;> simp [h, h', h2, h3]
              · rcases hv j with h' | h' | h' <;> simp [h, h']
            · push Not at h0
              have hui1 : u i₁ = 0 := huv1.resolve_right h0.1
              have hi0_ex : ∃ i₀ : Fin r, u i₀ ≠ 0 := by
                rcases huv_nz with ⟨hi0, _⟩ | ⟨_, hv0⟩
                · exact hi0
                · exact absurd (congrFun hv0 j₁) h0.1
              obtain ⟨i₀, hui0⟩ := hi0_ex
              have hD0_i0j1 : D₀ i₀ j₁ = 0 := hdisj i₀ j₁ hui0 h0.1
              have hD0_i0j : D₀ i₀ j = 0 := hdisj i₀ j hui0 h0.2.1
              have hdet2 : |(D.submatrix ![i₁, i₀] ![j₁, j]).det| = 0 ∨
                  |(D.submatrix ![i₁, i₀] ![j₁, j]).det| = 1 ∨ |(D.submatrix ![i₁, i₀] ![j₁, j]).det| = lam :=
                hD_sub 2 ![i₁, i₀] ![j₁, j]
              have hdet_eq : (D.submatrix ![i₁, i₀] ![j₁, j]).det =
                  (ε : ℚ) * lam * (u i₀ : ℚ) * ((v j - ε * D₀ i₁ j * v j₁ : ℤ) : ℚ) := by
                simp only [Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                  D, Matrix.of_apply, hui1, hD0_i0j1, hD0_i0j, Int.cast_zero, mul_zero,
                  zero_mul, add_zero, zero_add]
                push_cast
                have hε2Q : (ε : ℚ) * (ε : ℚ) = 1 := by exact_mod_cast hε2
                calc (D₀ i₁ j₁ : ℚ) * (lam * (u i₀ : ℚ) * (v j : ℚ)) - (D₀ i₁ j : ℚ) * (lam * (u i₀ : ℚ) * (v j₁ : ℚ))
                    = (ε : ℚ) * lam * (u i₀ : ℚ) * (v j : ℚ) - ((ε : ℚ) * (ε : ℚ)) * lam * (u i₀ : ℚ) * (D₀ i₁ j : ℚ) * (v j₁ : ℚ) := by
                      rw [hε2Q]; change (ε : ℚ) * _ - _ = _; ring
                  _ = (ε : ℚ) * lam * (u i₀ : ℚ) * ((v j : ℚ) - (ε : ℚ) * (D₀ i₁ j : ℚ) * (v j₁ : ℚ)) := by ring
              rw [hdet_eq, abs_mul, abs_mul, abs_mul] at hdet2
              have hε_absQ : |(ε : ℚ)| = 1 := by rcases hεQ with h | h <;> simp [h]
              have hu0_absQ : |(u i₀ : ℚ)| = 1 := by rcases (hu i₀).resolve_left hui0 with h | h <;> simp [h]
              rw [hε_absQ, hu0_absQ, one_mul, mul_one, abs_of_pos (by linarith : 0 < lam)] at hdet2
              rcases hε with hE | hE <;> rcases hv j with hA | hA | hA <;>
                rcases hv j₁ with hB | hB | hB <;> rcases hD0 i₁ j with hC | hC | hC <;>
                simp only [hE, hA, hB, hC] at hdet2 ⊢ <;> norm_num at hdet2 ⊢
              all_goals rcases hdet2 with h | h | h <;> linarith
        have hdisj_new : ∀ i j, u_new i ≠ 0 → v_new j ≠ 0 → D₀_new i j = 0 := by
          intro i j hui hvj
          have h1 := hD_new_sub 1 (fun _ => i) (fun _ => j)
          simp only [Matrix.det_fin_one, Matrix.submatrix_apply, hD_new_eq i j] at h1
          rcases hD0_new_vals i j with hD | hD | hD
          · exact hD
          · exfalso
            rcases (hu_new_vals i).resolve_left hui with hU | hU <;>
              rcases (hv_new_vals j).resolve_left hvj with hV | hV <;>
              simp only [hD, hU, hV, Int.cast_one, Int.cast_neg, mul_one, mul_neg] at h1
            · rw [abs_of_pos (by linarith)] at h1; rcases h1 with h | h | h <;> linarith
            · rw [abs_of_neg (by linarith)] at h1; rcases h1 with h | h | h <;> first | linarith | (apply hlam2; linarith)
            · rw [abs_of_neg (by linarith)] at h1; rcases h1 with h | h | h <;> first | linarith | (apply hlam2; linarith)
            · rw [abs_of_pos (by linarith)] at h1; rcases h1 with h | h | h <;> linarith
          · exfalso
            rcases (hu_new_vals i).resolve_left hui with hU | hU <;>
              rcases (hv_new_vals j).resolve_left hvj with hV | hV <;>
              simp only [hD, hU, hV, Int.cast_one, Int.cast_neg, mul_one, mul_neg] at h1
            · rw [abs_of_pos (by linarith)] at h1; rcases h1 with h | h | h <;> first | linarith | (apply hlam2; linarith)
            · rw [abs_of_neg (by linarith)] at h1; rcases h1 with h | h | h <;> linarith
            · rw [abs_of_neg (by linarith)] at h1; rcases h1 with h | h | h <;> linarith
            · rw [abs_of_pos (by linarith)] at h1; rcases h1 with h | h | h <;> first | linarith | (apply hlam2; linarith)
        have huv_new_nz : ((∃ i₀, u_new i₀ ≠ 0) ∧ (∃ j₀, v_new j₀ ≠ 0)) ∨ (u_new = 0 ∧ v_new = 0) := by
          rcases huv_nz with ⟨⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩⟩ | ⟨hu0, hv0⟩
          · left
            rcases huv1 with hui1 | hvj1
            · constructor
              · refine ⟨i₀, ?_⟩
                have hne : i₀ ≠ i₁ := fun h => hi₀ (h ▸ hui1)
                simp [u_new, hne, hui1, hi₀]
              · by_cases hv1 : v j₁ = 0
                · refine ⟨j₀, ?_⟩
                  have hne : j₀ ≠ j₁ := fun h => hj₀ (h ▸ hv1)
                  simp [v_new, hne, hv1, hj₀]
                · refine ⟨j₁, ?_⟩
                  simp only [v_new, ↓reduceIte]
                  rcases hε with h | h <;> simp [h, hv1]
            · constructor
              · by_cases hu1 : u i₁ = 0
                · refine ⟨i₀, ?_⟩
                  have hne : i₀ ≠ i₁ := fun h => hi₀ (h ▸ hu1)
                  simp [u_new, hne, hu1, hi₀]
                · refine ⟨i₁, ?_⟩
                  simp only [u_new, ↓reduceIte]
                  rcases hε with h | h <;> simp [h, hu1]
              · refine ⟨j₀, ?_⟩
                have hne : j₀ ≠ j₁ := fun h => hj₀ (h ▸ hvj1)
                simp [v_new, hne, hvj1, hj₀]
          · right
            constructor <;> funext x <;> simp [u_new, v_new, hu0, hv0]
        -- Schur complement of `M` on `(p₁, q₁)` equals `(borderH D₀_new u_new v_new).submatrix (I ∘ p₁.succAbove) (J ∘ q₁.succAbove)`!
        have hMpiv : M p₁ q₁ = ε := by
          simp [M, H, borderH, hIp₁, hJq₁, ε]
        have hschur := det_schur_unit_pivot M p₁ q₁ hε hMpiv
        have hM'_eq : (Matrix.of fun (p q : Fin k) =>
            M (p₁.succAbove p) (q₁.succAbove q) - ε * M (p₁.succAbove p) q₁ * M p₁ (q₁.succAbove q)) =
            (borderH D₀_new u_new v_new).submatrix (I ∘ p₁.succAbove) (J ∘ q₁.succAbove) := by
          ext p q
          have hp_ne : I (p₁.succAbove p) ≠ i₁.castSucc := fun h => p₁.succAbove_ne p (hI_inj (h.trans hIp₁.symm))
          have hq_ne : J (q₁.succAbove q) ≠ j₁.castSucc := fun h => q₁.succAbove_ne q (hJ_inj (h.trans hJq₁.symm))
          simp only [Matrix.of_apply, Matrix.submatrix_apply, Function.comp_apply, M, H, borderH, hIp₁, hJq₁]
          generalize hIp : I (p₁.succAbove p) = ip at hp_ne ⊢
          generalize hJq : J (q₁.succAbove q) = jq at hq_ne ⊢
          revert hp_ne hq_ne
          refine Fin.lastCases ?_ (fun i => ?_) ip <;> refine Fin.lastCases ?_ (fun j => ?_) jq <;> intro hp_ne' hq_ne'
          · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
            rcases huv1 with hu0 | hv0
            · simp [hu0]
            · simp [hv0]
          · have hj : j ≠ j₁ := fun h => hq_ne' (by rw [h])
            simp only [Fin.lastCases_last, Fin.lastCases_castSucc, v_new, if_neg hj]; ring
          · have hi : i ≠ i₁ := fun h => hp_ne' (by rw [h])
            simp only [Fin.lastCases_last, Fin.lastCases_castSucc, u_new, if_neg hi]
          · have hi : i ≠ i₁ := fun h => hp_ne' (by rw [h])
            have hj : j ≠ j₁ := fun h => hq_ne' (by rw [h])
            simp only [Fin.lastCases_castSucc, D₀_new, Matrix.of_apply, if_neg hi, if_neg hj]
        rw [hschur, hM'_eq]
        apply ih D₀_new u_new v_new hlam1 hlam2 hD0_new_vals hu_new_vals hv_new_vals hdisj_new huv_new_nz
        intro m' I' J'
        have hmat : (Matrix.of fun i j => (D₀_new i j : ℚ) + lam * (u_new i : ℚ) * (v_new j : ℚ)) = D_new := by
          ext i j; exact (hD_new_eq i j).symm
        rw [hmat]; exact hD_new_sub m' I' J'
      · -- Case 2: Every `(I p, J q)` with `I p ≠ last r` and `J q ≠ last n` has `M p q = 0`!
        push Not at hpiv
        have hM_zero : ∀ p q : Fin (k + 1), I p ≠ Fin.last r → J q ≠ Fin.last n → M p q = 0 := by
          intro p q hp hq
          obtain ⟨i, hi⟩ := Fin.eq_castSucc_of_ne_last hp
          obtain ⟨j, hj⟩ := Fin.eq_castSucc_of_ne_last hq
          simp only [M, Matrix.submatrix_apply, H, borderH, Matrix.of_apply, ← hi, ← hj, Fin.lastCases_castSucc]
          exact hpiv p q i j hi.symm hj.symm
        have hM_last : ∀ p q : Fin (k + 1), I p = Fin.last r → J q = Fin.last n → M p q = 0 := by
          intro p q hp hq
          simp [M, H, borderH, hp, hq]
        have hM_vals : ∀ p q : Fin (k + 1), |M p q| ≤ 1 := by
          intro p q
          simp only [M, Matrix.submatrix_apply, H, borderH, Matrix.of_apply]
          refine Fin.lastCases ?_ (fun i => ?_) (I p) <;> refine Fin.lastCases ?_ (fun j => ?_) (J q)
          · simp
          · rcases hv j with h | h | h <;> simp [h]
          · rcases hu i with h | h | h <;> simp [h]
          · rcases hD0 i j with h | h | h <;> simp [h]
        cases k with
        | zero =>
          rw [Matrix.det_fin_one]; exact hM_vals 0 0
        | succ k' =>
          cases k' with
          | zero =>
            -- `2 × 2` matrix: at least one of `M 0 0 * M 1 1` and `M 0 1 * M 1 0` is `0`!
            rw [Matrix.det_fin_two]
            have h01 : (0 : Fin 2) ≠ 1 := by decide
            have hI01 : I 0 ≠ I 1 := fun h => h01 (hI_inj h)
            have hJ01 : J 0 ≠ J 1 := fun h => h01 (hJ_inj h)
            have hone_zero : M 0 0 * M 1 1 = 0 ∨ M 0 1 * M 1 0 = 0 := by
              by_cases hI0 : I 0 = Fin.last r
              · have hI1 : I 1 ≠ Fin.last r := fun h => hI01 (hI0.trans h.symm)
                by_cases hJ0 : J 0 = Fin.last n
                · left; rw [hM_last 0 0 hI0 hJ0, zero_mul]
                · by_cases hJ1 : J 1 = Fin.last n
                  · right; rw [hM_last 0 1 hI0 hJ1, zero_mul]
                  · left; rw [hM_zero 1 1 hI1 hJ1, mul_zero]
              · by_cases hJ0 : J 0 = Fin.last n
                · have hJ1 : J 1 ≠ Fin.last n := fun h => hJ01 (hJ0.trans h.symm)
                  right; rw [hM_zero 0 1 hI0 hJ1, zero_mul]
                · left; rw [hM_zero 0 0 hI0 hJ0, zero_mul]
            rcases hone_zero with hz | hz
            · rw [hz, zero_sub, abs_neg, abs_mul]
              have h1 := hM_vals 0 1; have h2 := hM_vals 1 0; nlinarith [abs_nonneg (M 0 1), abs_nonneg (M 1 0)]
            · rw [hz, sub_zero, abs_mul]
              have h1 := hM_vals 0 0; have h2 := hM_vals 1 1; nlinarith [abs_nonneg (M 0 0), abs_nonneg (M 1 1)]
          | succ k'' =>
            -- Size `k'' + 3 ≥ 3`: EVERY term in Leibniz formula `Matrix.det_apply` is `0`!
            have hM0 : M.det = 0 := by
              rw [Matrix.det_apply]
              apply Finset.sum_eq_zero; intro σ _
              -- Among `0, 1, 2 : Fin (k'' + 3)`, at least TWO have `J q ≠ Fin.last n`!
              let q0 : Fin (k'' + 3) := ⟨0, by omega⟩
              let q1 : Fin (k'' + 3) := ⟨1, by omega⟩
              let q2 : Fin (k'' + 3) := ⟨2, by omega⟩
              have h01 : q0 ≠ q1 := Fin.ne_of_val_ne (by show (0 : ℕ) ≠ 1; omega)
              have h02 : q0 ≠ q2 := Fin.ne_of_val_ne (by show (0 : ℕ) ≠ 2; omega)
              have h12 : q1 ≠ q2 := Fin.ne_of_val_ne (by show (1 : ℕ) ≠ 2; omega)
              have hpair : ∃ a b : Fin (k'' + 3), a ≠ b ∧ J a ≠ Fin.last n ∧ J b ≠ Fin.last n := by
                by_cases h0 : J q0 = Fin.last n
                · exact ⟨q1, q2, h12, fun h => h01 (hJ_inj (h0.trans h.symm)),
                    fun h => h02 (hJ_inj (h0.trans h.symm))⟩
                · by_cases h1 : J q1 = Fin.last n
                  · exact ⟨q0, q2, h02, h0, fun h => h12 (hJ_inj (h1.trans h.symm))⟩
                  · exact ⟨q0, q1, h01, h0, h1⟩
              obtain ⟨a, b, hab, hJa, hJb⟩ := hpair
              have hprod0 : ∏ q : Fin (k'' + 3), M (σ q) q = 0 := by
                by_cases hIa : I (σ a) = Fin.last r
                · have hIb : I (σ b) ≠ Fin.last r := fun h => hab (σ.injective (hI_inj (hIa.trans h.symm)))
                  exact Finset.prod_eq_zero (Finset.mem_univ b) (hM_zero (σ b) b hIb hJb)
                · exact Finset.prod_eq_zero (Finset.mem_univ a) (hM_zero (σ a) a hIa hJa)
              rw [hprod0, smul_zero]
            rw [hM0, abs_zero]; norm_num
    · have hM0 : M.det = 0 := by
        by_cases hI : Function.Injective I
        · have hJ : ¬ Function.Injective J := fun h => hIJ ⟨hI, h⟩
          have hpair : ∃ q₁ q₂ : Fin (k + 1), q₁ ≠ q₂ ∧ J q₁ = J q₂ := by
            by_contra hall; push Not at hall; exact hJ fun a b h => by_contra fun hne => hall a b hne h
          obtain ⟨q₁, q₂, hne, heq⟩ := hpair
          exact Matrix.det_zero_of_column_eq hne (fun p => by simp [M, Matrix.submatrix_apply, heq])
        · have hpair : ∃ p₁ p₂ : Fin (k + 1), p₁ ≠ p₂ ∧ I p₁ = I p₂ := by
            by_contra hall; push Not at hall; exact hI fun a b h => by_contra fun hne => hall a b hne h
          obtain ⟨p₁, p₂, hne, heq⟩ := hpair
          exact Matrix.det_zero_of_row_eq hne (funext fun q => by simp [M, Matrix.submatrix_apply, heq])
      rw [hM0, abs_zero]; norm_num

/-- Any square submatrix of `[I_r, D₀; 0, vᵀ]` (indexed directly on `Fin s` via `e` and `col`)
    has `|det| ≤ 1` whenever `borderH D₀ u v` is TU. -/
private lemma H_sys_subdet_le_one {r s n : ℕ} (e : Fin r → Fin s)
    (col : Fin n → Fin s)
    (hpart : ∀ j : Fin s, (∃ i : Fin r, e i = j) ∨ (∃ l : Fin n, col l = j))
    (D₀ : Matrix (Fin r) (Fin n) ℤ) (u : Fin r → ℤ) (v : Fin n → ℤ)
    (hH_tu : ∀ (k : ℕ) (I : Fin k → Fin (r + 1)) (J : Fin k → Fin (n + 1)),
      |((borderH D₀ u v).submatrix I J).det| ≤ 1)
    (H_sys : Matrix (Fin (r + 1)) (Fin s) ℤ)
    (hH_e : ∀ (i' : Fin (r + 1)) (i : Fin r), H_sys i' (e i) = if i' = i.castSucc then 1 else 0)
    (hH_c : ∀ (i' : Fin (r + 1)) (l : Fin n), H_sys i' (col l) = borderH D₀ u v i' l.castSucc) :
    ∀ (k : ℕ) (I : Fin k → Fin (r + 1)) (J : Fin k → Fin s),
      |(H_sys.submatrix I J).det| ≤ 1 := by
  classical
  intro k
  induction k with
  | zero =>
    intro I J; simp [Matrix.det_fin_zero]
  | succ k ih =>
    intro I J
    by_cases hI : Function.Injective I
    · by_cases hex : ∃ q₁ : Fin (k + 1), ∃ i : Fin r, e i = J q₁
      · obtain ⟨q₁, i, hJq₁⟩ := hex
        by_cases hi : ∃ p₁ : Fin (k + 1), I p₁ = i.castSucc
        · obtain ⟨p₁, hp₁⟩ := hi
          have hunit : ∀ p : Fin (k + 1), (H_sys.submatrix I J) p q₁ = if p = p₁ then 1 else 0 := fun p => by
            simp only [Matrix.submatrix_apply, ← hJq₁, hH_e (I p) i]
            by_cases hpp : p = p₁
            · subst hpp; simp [hp₁]
            · have hne : I p ≠ i.castSucc := fun h => hpp (hI (h.trans hp₁.symm))
              simp [hpp, hne]
          rw [abs_det_unit_col _ p₁ q₁ hunit]
          exact ih (I ∘ p₁.succAbove) (J ∘ q₁.succAbove)
        · have h0 : (H_sys.submatrix I J).det = 0 := by
            apply Matrix.det_eq_zero_of_column_eq_zero q₁
            intro p
            simp only [Matrix.submatrix_apply, ← hJq₁, hH_e (I p) i]
            have hne : I p ≠ i.castSucc := fun h => hi ⟨p, h⟩
            simp [hne]
          rw [h0, abs_zero]; norm_num
      · push Not at hex
        have hall : ∀ q : Fin (k + 1), ∃ l : Fin n, col l = J q := fun q =>
          (hpart (J q)).resolve_left (fun ⟨i, hi⟩ => hex q i hi)
        choose L hL using hall
        have hmat : H_sys.submatrix I J = (borderH D₀ u v).submatrix I (fun q => (L q).castSucc) := by
          ext p q; simp only [Matrix.submatrix_apply, ← hL q, hH_c]
        rw [hmat]
        exact hH_tu (k + 1) I (fun q => (L q).castSucc)
    · have hpair : ∃ p₁ p₂ : Fin (k + 1), p₁ ≠ p₂ ∧ I p₁ = I p₂ := by
        by_contra hall; push Not at hall; exact hI fun a b h => by_contra fun hne => hall a b hne h
      obtain ⟨p₁, p₂, hne, heq⟩ := hpair
      rw [Matrix.det_zero_of_row_eq hne (funext fun q => by simp [Matrix.submatrix_apply, heq]), abs_zero]
      norm_num

/-- Stacking `[H_sys; -H_sys; I_s; -I_s]` preserves total unimodularity for all `s × s` bases! -/
private lemma tu_stack_eq_box {m s : ℕ} (A : Matrix (Fin m) (Fin s) ℤ)
    (hA_tu : ∀ (k : ℕ) (I : Fin k → Fin m) (J : Fin k → Fin s), |(A.submatrix I J).det| ≤ 1) :
    let M_sys : Matrix (Fin (m + m + s + s)) (Fin s) ℤ := Matrix.of fun i j =>
      if h1 : i.val < m then A ⟨i.val, h1⟩ j
      else if h2 : i.val < m + m then -A ⟨i.val - m, by omega⟩ j
      else if h3 : i.val < m + m + s then (if j.val = i.val - (m + m) then 1 else 0)
      else (if j.val = i.val - (m + m + s) then -1 else 0)
    ∀ I : Fin s → Fin (m + m + s + s), |(M_sys.submatrix I id).det| ≤ 1 := by
  classical
  intro M_sys I
  -- Prove stronger claim for ANY square submatrix `(M_sys.submatrix I J).det` by induction on `k`!
  suffices h : ∀ (k : ℕ) (I : Fin k → Fin (m + m + s + s)) (J : Fin k → Fin s),
      |(M_sys.submatrix I J).det| ≤ 1 from h s I id
  intro k
  induction k with
  | zero => intro _ _; simp [Matrix.det_fin_zero]
  | succ k ih =>
    intro I J
    by_cases hJ : Function.Injective J
    · -- If any row `p₁` comes from the `±I_s` blocks (`m + m ≤ (I p₁).val`), expand along row `p₁`!
      by_cases hex : ∃ p₁ : Fin (k + 1), m + m ≤ (I p₁).val
      · obtain ⟨p₁, hp₁⟩ := hex
        let j_tgt : ℕ := if (I p₁).val < m + m + s then (I p₁).val - (m + m) else (I p₁).val - (m + m + s)
        let ε : ℤ := if (I p₁).val < m + m + s then 1 else -1
        have hε : ε = 1 ∨ ε = -1 := by dsimp [ε]; split_ifs <;> simp
        have hrow : ∀ q : Fin (k + 1), (M_sys.submatrix I J) p₁ q = if (J q).val = j_tgt then ε else 0 := fun q => by
          simp only [Matrix.submatrix_apply, M_sys, Matrix.of_apply, j_tgt, ε]
          have h1 : ¬ (I p₁).val < m := by omega
          have h2 : ¬ (I p₁).val < m + m := by omega
          simp only [dif_neg h1, dif_neg h2]
          split_ifs <;> rfl
        by_cases hq : ∃ q₁ : Fin (k + 1), (J q₁).val = j_tgt
        · obtain ⟨q₁, hq₁⟩ := hq
          have hpiv : (M_sys.submatrix I J) p₁ q₁ = ε := by rw [hrow q₁, if_pos hq₁]
          rw [det_schur_unit_pivot (M_sys.submatrix I J) p₁ q₁ hε hpiv]
          have hsub : (Matrix.of fun (p q : Fin k) =>
              (M_sys.submatrix I J) (p₁.succAbove p) (q₁.succAbove q) -
              ε * (M_sys.submatrix I J) (p₁.succAbove p) q₁ * (M_sys.submatrix I J) p₁ (q₁.succAbove q)) =
              M_sys.submatrix (I ∘ p₁.succAbove) (J ∘ q₁.succAbove) := by
            ext p q
            have hne : (J (q₁.succAbove q)).val ≠ j_tgt := fun h =>
              q₁.succAbove_ne q (hJ (Fin.ext (h.trans hq₁.symm)))
            have hzero : M_sys (I p₁) (J (q₁.succAbove q)) = 0 := by
              simpa [Matrix.submatrix_apply, hne] using hrow (q₁.succAbove q)
            simp [Matrix.submatrix_apply, hzero]
          rw [hsub]
          exact ih (I ∘ p₁.succAbove) (J ∘ q₁.succAbove)
        · have h0 : (M_sys.submatrix I J).det = 0 := by
            apply Matrix.det_eq_zero_of_row_eq_zero p₁
            intro q; rw [hrow q, if_neg (fun h => hq ⟨q, h⟩)]
          rw [h0, abs_zero]; norm_num
      · push Not at hex
        -- Every row `I p` is from `[A; -A]` (`(I p).val < m + m`)!
        let I' : Fin (k + 1) → Fin m := fun p =>
          if h : (I p).val < m then ⟨(I p).val, h⟩ else ⟨(I p).val - m, by have := hex p; omega⟩
        let sgn : Fin (k + 1) → ℤ := fun p => if (I p).val < m then 1 else -1
        have hrow_eq : M_sys.submatrix I J = Matrix.diagonal sgn * (A.submatrix I' J) := by
          ext p q
          simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.diagonal_apply]
          rw [Finset.sum_eq_single p]
          · simp only [↓reduceIte, M_sys, Matrix.of_apply, I', sgn]
            have hlt2 := hex p
            by_cases h1 : (I p).val < m
            · simp [h1]
            · simp [h1, hlt2]
          · intro t _ htp; simp [htp.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hrow_eq, Matrix.det_mul, Matrix.det_diagonal, abs_mul]
        have hsgn_abs : |∏ p : Fin (k + 1), sgn p| = 1 := by
          rw [Finset.abs_prod]
          apply Finset.prod_eq_one; intro p _; dsimp [sgn]; split_ifs <;> simp
        rw [hsgn_abs, one_mul]
        exact hA_tu (k + 1) I' J
    · have hpair : ∃ q₁ q₂ : Fin (k + 1), q₁ ≠ q₂ ∧ J q₁ = J q₂ := by
        by_contra hall; push Not at hall; exact hJ fun a b h => by_contra fun hne => hall a b hne h
      obtain ⟨q₁, q₂, hne, heq⟩ := hpair
      rw [Matrix.det_zero_of_column_eq hne (fun p => by simp [Matrix.submatrix_apply, heq]), abs_zero]
      norm_num

/-- Reusable TU integer vertex extraction: any feasible point `x₀` of `{A x = rhs, 0 ≤ x ≤ hi}`
    for a totally unimodular `A` can be pushed to an integral point `z` with `f · z ≤ f · x₀`. -/
private lemma tu_polytope_int_vertex {m s : ℕ} (A : Matrix (Fin m) (Fin s) ℤ)
    (hA_tu : ∀ (k : ℕ) (I : Fin k → Fin m) (J : Fin k → Fin s), |(A.submatrix I J).det| ≤ 1)
    (rhs : Fin m → ℤ) (hi : Fin s → ℤ) (f : Fin s → ℝ)
    (x₀ : Fin s → ℝ) (hx₀_eq : ∀ i, ∑ j, (A i j : ℝ) * x₀ j = (rhs i : ℝ))
    (hx₀_box : ∀ j, 0 ≤ x₀ j ∧ x₀ j ≤ (hi j : ℝ)) :
    ∃ z : Fin s → ℤ,
      (∀ i, ∑ j, A i j * z j = rhs i) ∧
      (∀ j, 0 ≤ z j ∧ z j ≤ hi j) ∧
      ∑ j, f j * (z j : ℝ) ≤ ∑ j, f j * x₀ j := by
  classical
  let M_sys : Matrix (Fin (m + m + s + s)) (Fin s) ℤ := Matrix.of fun i j =>
    if h1 : i.val < m then A ⟨i.val, h1⟩ j
    else if h2 : i.val < m + m then -A ⟨i.val - m, by omega⟩ j
    else if h3 : i.val < m + m + s then (if j.val = i.val - (m + m) then 1 else 0)
    else (if j.val = i.val - (m + m + s) then -1 else 0)
  let b_sys : Fin (m + m + s + s) → ℤ := fun i =>
    if h1 : i.val < m then rhs ⟨i.val, h1⟩
    else if h2 : i.val < m + m then -rhs ⟨i.val - m, by omega⟩
    else if h3 : i.val < m + m + s then hi ⟨i.val - (m + m), by omega⟩
    else 0
  have hbdd : ∀ (x d : Fin s → ℝ), d ≠ 0 → (∀ i ∈ (Finset.univ : Finset (Fin (m + m + s + s))),
      ∑ j, (M_sys i j : ℝ) * x j ≤ b_sys i) →
      ∃ i ∈ (Finset.univ : Finset (Fin (m + m + s + s))), 0 < ∑ j, (M_sys i j : ℝ) * d j := by
    intro _ d hd _
    have hex : ∃ j₀ : Fin s, d j₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hd (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    rcases lt_or_gt_of_ne hj₀ with hlt | hgt
    · refine ⟨⟨m + m + s + j₀.val, by omega⟩, Finset.mem_univ _, ?_⟩
      rw [Finset.sum_eq_single j₀]
      · have h1 : ¬ m + m + s + j₀.val < m := by omega
        have h2 : ¬ m + m + s + j₀.val < m + m := by omega
        have h3 : ¬ m + m + s + j₀.val < m + m + s := by omega
        have heq : j₀.val = m + m + s + j₀.val - (m + m + s) := by omega
        simp only [M_sys, Matrix.of_apply, dif_neg h1, dif_neg h2, dif_neg h3, if_pos heq,
          Int.cast_neg, Int.cast_one, neg_one_mul]
        linarith
      · intro j _ hj
        have h1 : ¬ m + m + s + j₀.val < m := by omega
        have h2 : ¬ m + m + s + j₀.val < m + m := by omega
        have h3 : ¬ m + m + s + j₀.val < m + m + s := by omega
        have hne : j.val ≠ m + m + s + j₀.val - (m + m + s) := fun h => hj (Fin.ext (by omega))
        simp only [M_sys, Matrix.of_apply, dif_neg h1, dif_neg h2, dif_neg h3, if_neg hne, Int.cast_zero, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · refine ⟨⟨m + m + j₀.val, by omega⟩, Finset.mem_univ _, ?_⟩
      rw [Finset.sum_eq_single j₀]
      · have h1 : ¬ m + m + j₀.val < m := by omega
        have h2 : ¬ m + m + j₀.val < m + m := by omega
        have h3 : m + m + j₀.val < m + m + s := by omega
        have heq : j₀.val = m + m + j₀.val - (m + m) := by omega
        simp only [M_sys, Matrix.of_apply, dif_neg h1, dif_neg h2, dif_pos h3, if_pos heq, Int.cast_one, one_mul, hgt]
      · intro j _ hj
        have h1 : ¬ m + m + j₀.val < m := by omega
        have h2 : ¬ m + m + j₀.val < m + m := by omega
        have h3 : m + m + j₀.val < m + m + s := by omega
        have hne : j.val ≠ m + m + j₀.val - (m + m) := fun h => hj (Fin.ext (by omega))
        simp only [M_sys, Matrix.of_apply, dif_neg h1, dif_neg h2, dif_pos h3, if_neg hne, Int.cast_zero, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hx₀_feas : ∀ i ∈ (Finset.univ : Finset (Fin (m + m + s + s))),
      ∑ j, (M_sys i j : ℝ) * x₀ j ≤ (b_sys i : ℝ) := by
    intro i _
    dsimp only [M_sys, b_sys, Matrix.of_apply]
    by_cases h1 : i.val < m
    · simp only [dif_pos h1]; exact (hx₀_eq ⟨i.val, h1⟩).le
    · by_cases h2 : i.val < m + m
      · simp only [dif_neg h1, dif_pos h2, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
        linarith [hx₀_eq ⟨i.val - m, by omega⟩]
      · by_cases h3 : i.val < m + m + s
        · let j₀ : Fin s := ⟨i.val - (m + m), by omega⟩
          simp only [dif_neg h1, dif_neg h2, dif_pos h3]
          rw [Finset.sum_eq_single j₀]
          · simp [j₀, (hx₀_box j₀).2]
          · intro j _ hj; have hne : j.val ≠ i.val - (m + m) := fun h => hj (Fin.ext h); simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · let j₀ : Fin s := ⟨i.val - (m + m + s), by omega⟩
          simp only [dif_neg h1, dif_neg h2, dif_neg h3, Int.cast_zero]
          rw [Finset.sum_eq_single j₀]
          · simp only [j₀, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_one_mul]; linarith [(hx₀_box j₀).1]
          · intro j _ hj; have hne : j.val ≠ i.val - (m + m + s) := fun h => hj (Fin.ext h); simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
  obtain ⟨u, hu_feas, hu_obj, I, _, hI_det, hI_eq⟩ :=
    push_to_vertex M_sys b_sys Finset.univ f hbdd x₀ hx₀_feas
  have hI_abs1 : |(M_sys.submatrix I id).det| = 1 := by
    have hle : |(M_sys.submatrix I id).det| ≤ 1 := tu_stack_eq_box A hA_tu I
    have hpos := abs_pos.mpr hI_det
    omega
  have hu_int : ∀ j : Fin s, ∃ z : ℤ, u j = (z : ℝ) := fun j => by
    obtain ⟨z, hz⟩ := cramer_vertex_clear M_sys b_sys I u hI_eq j
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hI_abs1 with h1 | h1
    · exact ⟨z, by rw [h1, Int.cast_one, one_mul] at hz; exact hz⟩
    · exact ⟨-z, by rw [h1, Int.cast_neg, Int.cast_one, neg_one_mul] at hz; push_cast; linarith⟩
  choose z hz using hu_int
  refine ⟨z, ?_, ?_, ?_⟩
  · intro i
    have hle1 : ∑ j, (A i j : ℝ) * u j ≤ (rhs i : ℝ) := by
      have := hu_feas ⟨i.val, by omega⟩ (Finset.mem_univ _)
      simpa [M_sys, b_sys, i.isLt] using this
    have hle2 : -(∑ j, (A i j : ℝ) * u j) ≤ -(rhs i : ℝ) := by
      have := hu_feas ⟨m + i.val, by omega⟩ (Finset.mem_univ _)
      have h1 : ¬ m + i.val < m := by omega
      have h2 : m + i.val < m + m := by omega
      have hsub : (⟨m + i.val - m, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
      simpa [M_sys, b_sys, dif_neg h1, dif_pos h2, hsub, Int.cast_neg, neg_mul, Finset.sum_neg_distrib] using this
    have heqR : ∑ j, (A i j : ℝ) * (z j : ℝ) = (rhs i : ℝ) := by
      simp_rw [← hz]; linarith
    exact_mod_cast heqR
  · intro j
    have hup : u j ≤ (hi j : ℝ) := by
      have := hu_feas ⟨m + m + j.val, by omega⟩ (Finset.mem_univ _)
      have h1 : ¬ m + m + j.val < m := by omega
      have h2 : ¬ m + m + j.val < m + m := by omega
      have h3 : m + m + j.val < m + m + s := by omega
      have hsub : (⟨m + m + j.val - (m + m), by omega⟩ : Fin s) = j := Fin.ext (by dsimp; omega)
      simp only [M_sys, b_sys, Matrix.of_apply, dif_neg h1, dif_neg h2, dif_pos h3, hsub] at this
      rw [Finset.sum_eq_single j] at this
      · simp only [if_pos (show j.val = m + m + j.val - (m + m) by omega), Int.cast_one, one_mul] at this
        exact this
      · intro j' _ hj'; have hne : j'.val ≠ m + m + j.val - (m + m) := fun h => hj' (Fin.ext (by omega))
        simp only [if_neg hne, Int.cast_zero, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hlo : 0 ≤ u j := by
      have := hu_feas ⟨m + m + s + j.val, by omega⟩ (Finset.mem_univ _)
      have h1 : ¬ m + m + s + j.val < m := by omega
      have h2 : ¬ m + m + s + j.val < m + m := by omega
      have h3 : ¬ m + m + s + j.val < m + m + s := by omega
      simp only [M_sys, b_sys, Matrix.of_apply, dif_neg h1, dif_neg h2, dif_neg h3, Int.cast_zero] at this
      rw [Finset.sum_eq_single j] at this
      · simp only [if_pos (show j.val = m + m + s + j.val - (m + m + s) by omega),
          Int.cast_neg, Int.cast_one, neg_one_mul] at this
        linarith
      · intro j' _ hj'; have hne : j'.val ≠ m + m + s + j.val - (m + m + s) := fun h => hj' (Fin.ext (by omega))
        simp only [if_neg hne, Int.cast_zero, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hz j] at hlo hup
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hup⟩
  · simpa only [hz] using hu_obj

/-- Elementary Cramer's rule over `ℝ`: `(M.updateCol l (M *ᵥ x)).det = x l * M.det`. -/
private lemma det_updateCol_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (l : Fin n) :
    (M.updateCol l (M *ᵥ x)).det = x l * M.det := by
  have hcol : M *ᵥ x = fun i => ∑ l' : Fin n, x l' • M i l' := by
    funext i; simp [Matrix.mulVec, dotProduct, smul_eq_mul, mul_comm]
  rw [hcol, Matrix.det_updateCol_sum]
  exact smul_eq_mul _ _

/-- Case C, Subcase C1 (`t_star = 0`, `H_sys *ᵥ a = 0`): proves `ag.k ≤ 2` via TU vertex separation,
    then finishes by `kernel_dim_le_two`. -/
private lemma caseC_t0 {r s : ℕ} (B : Matrix (Fin r) (Fin s) ℤ) (c a : Fin s → ℤ)
    (hr : ∃ e, minor B e ≠ 0)
    (ha_ker : ∀ i, ∑ j, B i j * a j = 0) (ha_nn : ∀ j, 0 ≤ a j) (ha_nz : a ≠ 0)
    (ha_atom : ∀ y : Fin s → ℤ, ((∀ i, ∑ j, B i j * y j = 0) ∧ ∀ j, 0 ≤ y j ∧ y j ≤ a j) → y = 0 ∨ y = a)
    (hca : 0 < c ⬝ᵥ a)
    (H_sys : Matrix (Fin (r + 1)) (Fin s) ℤ)
    (hH_tu : ∀ (k : ℕ) (I : Fin k → Fin (r + 1)) (J : Fin k → Fin s), |(H_sys.submatrix I J).det| ≤ 1)
    (hH_to_B_int0 : ∀ z : Fin s → ℤ, (∀ i', ∑ j, H_sys i' j * z j = 0) → ∀ i, ∑ j, B i j * z j = 0)
    (hB_to_H_top : ∀ x : Fin s → ℝ, (∀ i, ∑ j, (B i j : ℝ) * x j = 0) →
      (∑ j, (H_sys (Fin.last r) j : ℝ) * x j = 0) →
      ∀ i : Fin r, ∑ j, (H_sys i.castSucc j : ℝ) * x j = 0)
    (ha_H0 : ∀ i' : Fin (r + 1), ∑ j : Fin s, H_sys i' j * a j = 0) :
    ∃ E, c ⬝ᵥ a ≤ |minor (augment c B) E| := by
  classical
  obtain ⟨ag⟩ := build_atom_gale B c a hr ha_ker ha_nn ha_nz
  by_cases hk2 : ag.k ≤ 2
  · exact kernel_dim_le_two B c a ha_atom hca ag hk2
  · exfalso
    have hk3 : 3 ≤ ag.k := by omega
    have hk_le_m : ag.k ≤ ag.m := by have := ag.hk_eq; omega
    let A : Matrix (Fin ag.m) (Fin ag.k) ℤ := Matrix.of fun x l => ag.U x ⟨l.val, by omega⟩
    have hU_unit : IsUnit ag.U.det := isUnit_iff_dvd_one.mpr <| by
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp ag.hU_det with h | h
      · rw [h]
      · rw [h]; exact neg_dvd.mpr dvd_rfl
    have hU_inv_mul : ag.U⁻¹ * ag.U = 1 := Matrix.nonsing_inv_mul ag.U hU_unit
    have hA_injR : ∀ t : Fin ag.k → ℝ, (∀ x : Fin ag.m, ∑ l : Fin ag.k, (A x l : ℝ) * t l = 0) → t = 0 := by
      intro t ht
      let t_pad : Fin ag.m → ℝ := fun idx => if h : idx.val < ag.k then t ⟨idx.val, h⟩ else 0
      have hUt : ag.U.map (Int.castRingHom ℝ) *ᵥ t_pad = 0 := by
        funext x
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom, Pi.zero_apply]
        have hsum : ∑ idx : Fin ag.m, (ag.U x idx : ℝ) * t_pad idx =
            ∑ l : Fin ag.k, (A x l : ℝ) * t l := by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun l : Fin ag.k => (⟨l.val, by omega⟩ : Fin ag.m)))]
          · rw [Finset.sum_image (f := fun idx => (ag.U x idx : ℝ) * t_pad idx)
              (g := fun l : Fin ag.k => (⟨l.val, by omega⟩ : Fin ag.m))
              (fun l₁ _ l₂ _ h => Fin.ext (congrArg (fun z : Fin ag.m => z.val) h))]
            apply Finset.sum_congr rfl; intro l _; simp [t_pad, l.isLt, A]
          · intro idx _ hnot
            have hge : ¬ idx.val < ag.k := fun hlt => hnot (Finset.mem_image.mpr ⟨⟨idx.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            simp [t_pad, hge]
        rw [hsum]; exact ht x
      have hinvR : (ag.U⁻¹.map (Int.castRingHom ℝ)) * (ag.U.map (Int.castRingHom ℝ)) = 1 := by
        ext i j
        have h1 := congrFun (congrFun hU_inv_mul i) j
        simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, Int.coe_castRingHom] at h1 ⊢
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte] at h1 ⊢; exact_mod_cast h1
        · simp only [hij, ↓reduceIte] at h1 ⊢; exact_mod_cast h1
      have ht_pad0 : t_pad = 0 := by
        calc t_pad = (1 : Matrix (Fin ag.m) (Fin ag.m) ℝ) *ᵥ t_pad := (Matrix.one_mulVec t_pad).symm
          _ = (ag.U⁻¹.map (Int.castRingHom ℝ) * ag.U.map (Int.castRingHom ℝ)) *ᵥ t_pad := by rw [hinvR]
          _ = ag.U⁻¹.map (Int.castRingHom ℝ) *ᵥ (ag.U.map (Int.castRingHom ℝ) *ᵥ t_pad) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hUt, Matrix.mulVec_zero]
      funext l; have := congrFun ht_pad0 ⟨l.val, by omega⟩; simpa [t_pad, l.isLt] using this
    have hex_l1 : ∃ l₁ : Fin ag.k, ag.t_a l₁ ≠ 0 := by
      by_contra hall; push Not at hall; exact ag.hta_ne (funext hall)
    obtain ⟨l₁, hl₁⟩ := hex_l1
    have hex_l23 : ∃ l₂ l₃ : Fin ag.k, l₂ ≠ l₁ ∧ l₃ ≠ l₁ ∧ l₂ ≠ l₃ := by
      have hcard : (Finset.univ.erase l₁ : Finset (Fin ag.k)).card ≥ 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ l₁), Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨l₂, hl₂, l₃, hl₃, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.erase l₁).card)
      exact ⟨l₂, l₃, (Finset.mem_erase.mp hl₂).1, (Finset.mem_erase.mp hl₃).1, hne⟩
    obtain ⟨l₂, l₃, hl21, hl31, hl23⟩ := hex_l23
    let φ : (Fin ag.k → ℝ) → ℝ := fun t =>
      ∑ j : Fin s, (H_sys (Fin.last r) j : ℝ) * extR ag (fun x => ∑ l, (A x l : ℝ) * t l) j
    let e₂ : Fin ag.k → ℝ := fun l => if l = l₂ then 1 else 0
    let e₃ : Fin ag.k → ℝ := fun l => if l = l₃ then 1 else 0
    let dir_t : Fin ag.k → ℝ :=
      if φ e₂ = 0 then e₂ else fun l => φ e₃ * e₂ l - φ e₂ * e₃ l
    have hdir_ne0 : dir_t ≠ 0 := by
      dsimp only [dir_t]; split_ifs with h0
      · intro h; have := congrFun h l₂; simp [e₂] at this
      · intro h; have := congrFun h l₃; simp [e₂, e₃, hl23.symm] at this; exact h0 this
    have hdir_l1 : dir_t l₁ = 0 := by
      dsimp only [dir_t]; split_ifs <;> simp [e₂, e₃, hl21.symm, hl31.symm]
    have hφ_lin : ∀ (α β : ℝ) (t₁ t₂ : Fin ag.k → ℝ),
        φ (fun l => α * t₁ l + β * t₂ l) = α * φ t₁ + β * φ t₂ := fun α β t₁ t₂ => by
      simp only [φ, extR_sum]
      have h1 : ∀ x : Fin ag.m, ∑ l : Fin ag.k, (A x l : ℝ) * (α * t₁ l + β * t₂ l) =
          α * (∑ l : Fin ag.k, (A x l : ℝ) * t₁ l) + β * (∑ l : Fin ag.k, (A x l : ℝ) * t₂ l) := fun x => by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro l _; ring
      simp_rw [h1, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> (apply Finset.sum_congr rfl; intro x _; ring)
    have hdir_φ0 : φ dir_t = 0 := by
      dsimp only [dir_t]; split_ifs with h0
      · exact h0
      · have h := hφ_lin (φ e₃) (-φ e₂) e₂ e₃
        have heq : (fun l => φ e₃ * e₂ l - φ e₂ * e₃ l) = (fun l => φ e₃ * e₂ l + (-φ e₂) * e₃ l) := by
          funext l; ring
        rw [heq, h]; ring
    let d_vec : Fin s → ℝ := extR ag (fun x => ∑ l, (A x l : ℝ) * dir_t l)
    have hd_kerB : ∀ i : Fin r, ∑ j : Fin s, (B i j : ℝ) * d_vec j = 0 := by
      intro i; dsimp only [d_vec]; rw [extR_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro l _
      have hcol : ∑ x : Fin ag.m, (B i (ag.emb x) : ℝ) * (A x l : ℝ) = 0 := by
        exact_mod_cast ag.hU_colK ⟨l.val, by omega⟩ l.isLt i
      calc ∑ x : Fin ag.m, (B i (ag.emb x) : ℝ) * ((A x l : ℝ) * dir_t l)
          = (∑ x : Fin ag.m, (B i (ag.emb x) : ℝ) * (A x l : ℝ)) * dir_t l := by
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x _; ring
        _ = 0 := by rw [hcol, zero_mul]
    have hd_H : ∀ i' : Fin (r + 1), ∑ j : Fin s, (H_sys i' j : ℝ) * d_vec j = 0 := fun i' =>
      Fin.lastCases hdir_φ0 (fun i => hB_to_H_top d_vec hd_kerB hdir_φ0 i) i'
    have hd_not_mult : ¬ ∃ α : ℝ, ∀ x : Fin ag.m, d_vec (ag.emb x) = α * (a (ag.emb x) : ℝ) := by
      rintro ⟨α, hα⟩
      have hdiff : ∀ x : Fin ag.m, ∑ l : Fin ag.k, (A x l : ℝ) * (dir_t l - α * (ag.t_a l : ℝ)) = 0 := fun x => by
        have h1 := hα x
        dsimp only [d_vec] at h1; rw [extR_emb] at h1
        have haR : (a (ag.emb x) : ℝ) = ∑ l : Fin ag.k, (A x l : ℝ) * (ag.t_a l : ℝ) := by exact_mod_cast ag.ha_eq x
        rw [haR, Finset.mul_sum] at h1
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        have h2 : ∑ l : Fin ag.k, (A x l : ℝ) * (α * (ag.t_a l : ℝ)) = ∑ l : Fin ag.k, α * ((A x l : ℝ) * (ag.t_a l : ℝ)) := by
          apply Finset.sum_congr rfl; intro l _; ring
        linarith
      have h0 := hA_injR _ hdiff
      have hl1_eq : dir_t l₁ - α * (ag.t_a l₁ : ℝ) = 0 := congrFun h0 l₁
      rw [hdir_l1, zero_sub, neg_eq_zero] at hl1_eq
      have hα0 : α = 0 := (mul_eq_zero.mp hl1_eq).resolve_right (by exact_mod_cast hl₁)
      apply hdir_ne0; funext l
      have := congrFun h0 l; rw [hα0, zero_mul, sub_zero] at this; exact this
    have hex_pair : ∃ x₁ x₂ : Fin ag.m,
        d_vec (ag.emb x₁) * (a (ag.emb x₂) : ℝ) ≠ d_vec (ag.emb x₂) * (a (ag.emb x₁) : ℝ) := by
      by_contra hall; push Not at hall
      have x0 : Fin ag.m := ⟨0, ag.hm_pos⟩
      have ha0_pos : (0 : ℝ) < (a (ag.emb x0) : ℝ) := by exact_mod_cast ag.haS_pos x0
      apply hd_not_mult
      refine ⟨d_vec (ag.emb x0) / (a (ag.emb x0) : ℝ), fun x => ?_⟩
      rw [div_mul_eq_mul_div, eq_div_iff ha0_pos.ne']
      exact hall x x0
    obtain ⟨x₁, x₂, hx12⟩ := hex_pair
    let j₁ : Fin s := ag.emb x₁
    let j₂ : Fin s := ag.emb x₂
    have hj12 : j₁ ≠ j₂ := fun h => hx12 (by rw [ag.hemb_inj h])
    let f_obj : Fin s → ℝ := fun j =>
      if j = j₁ then (a j₂ : ℝ) else if j = j₂ then -(a j₁ : ℝ) else 0
    have hf_a : ∑ j : Fin s, f_obj j * (a j : ℝ) = 0 := by
      rw [Finset.sum_eq_add j₁ j₂]
      · simp [f_obj, hj12.symm]; ring
      · exact hj12
      · intro j _ hj; simp [f_obj, hj.1, hj.2]
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hf_d : ∑ j : Fin s, f_obj j * d_vec j ≠ 0 := by
      rw [Finset.sum_eq_add j₁ j₂]
      · simp only [f_obj, ↓reduceIte, hj12.symm]
        intro h; apply hx12; linarith
      · exact hj12
      · intro j _ hj; simp [f_obj, hj.1, hj.2]
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    let M_bnd : ℝ := 1 + ∑ j : Fin s, |d_vec j|
    have hM_pos : 0 < M_bnd := by
      have : 0 ≤ ∑ j : Fin s, |d_vec j| := Finset.sum_nonneg fun j _ => abs_nonneg _
      linarith
    let step : ℝ := if 0 < ∑ j : Fin s, f_obj j * d_vec j then -(1 / (2 * M_bnd)) else 1 / (2 * M_bnd)
    have hstep_abs : |step| = 1 / (2 * M_bnd) := by
      dsimp [step]; split_ifs
      · rw [abs_neg, abs_of_pos (by positivity)]
      · rw [abs_of_pos (by positivity)]
    let x₀ : Fin s → ℝ := fun j => (1 / 2 : ℝ) * (a j : ℝ) + step * d_vec j
    have hx₀_H : ∀ i' : Fin (r + 1), ∑ j : Fin s, (H_sys i' j : ℝ) * x₀ j = ((0 : Fin (r + 1) → ℤ) i' : ℝ) := by
      intro i'
      have haH : ∑ j : Fin s, (H_sys i' j : ℝ) * (a j : ℝ) = 0 := by exact_mod_cast ha_H0 i'
      simp only [Pi.zero_apply, Int.cast_zero, x₀]
      calc ∑ j : Fin s, (H_sys i' j : ℝ) * ((1 / 2 : ℝ) * (a j : ℝ) + step * d_vec j)
          = (1 / 2 : ℝ) * (∑ j : Fin s, (H_sys i' j : ℝ) * (a j : ℝ)) +
            step * (∑ j : Fin s, (H_sys i' j : ℝ) * d_vec j) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro j _; ring
        _ = 0 := by rw [haH, hd_H i']; ring
    have hx₀_box : ∀ j : Fin s, 0 ≤ x₀ j ∧ x₀ j ≤ (a j : ℝ) := fun j => by
      by_cases hj : j ∈ ag.S
      · obtain ⟨x, rfl⟩ := ag.hemb_surj j hj
        have ha1 : (1 : ℝ) ≤ (a (ag.emb x) : ℝ) := by exact_mod_cast ag.haS_pos x
        have hd_le : |d_vec (ag.emb x)| ≤ M_bnd := by
          have h1 : |d_vec (ag.emb x)| ≤ ∑ j' : Fin s, |d_vec j'| :=
            Finset.single_le_sum (f := fun j' => |d_vec j'|) (fun j' _ => abs_nonneg _) (Finset.mem_univ (ag.emb x))
          linarith
        have hprod : |step * d_vec (ag.emb x)| ≤ (1 / 2 : ℝ) := by
          rw [abs_mul, hstep_abs]
          calc (1 / (2 * M_bnd)) * |d_vec (ag.emb x)| ≤ (1 / (2 * M_bnd)) * M_bnd := by
                apply mul_le_mul_of_nonneg_left hd_le (by positivity)
            _ = 1 / 2 := by field_simp [hM_pos.ne']
        have hlo := neg_abs_le (step * d_vec (ag.emb x))
        have hhi := le_abs_self (step * d_vec (ag.emb x))
        dsimp only [x₀]; constructor <;> linarith
      · have hd0 : d_vec j = 0 := by simp [d_vec, extR, hj]
        simp [x₀, hd0, ag.ha_zero_out j hj]
    have hfx₀_neg : ∑ j : Fin s, f_obj j * x₀ j < 0 := by
      calc ∑ j : Fin s, f_obj j * x₀ j
          = (1 / 2 : ℝ) * (∑ j : Fin s, f_obj j * (a j : ℝ)) + step * (∑ j : Fin s, f_obj j * d_vec j) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro j _; dsimp [x₀]; ring
        _ = step * (∑ j : Fin s, f_obj j * d_vec j) := by rw [hf_a, mul_zero, zero_add]
        _ < 0 := by
          dsimp [step]; split_ifs with hpos
          · have hpos2 : 0 < 1 / (2 * M_bnd) := by positivity
            nlinarith
          · have hlt : ∑ j : Fin s, f_obj j * d_vec j < 0 := lt_of_le_of_ne (not_lt.mp hpos) hf_d
            have hpos2 : 0 < 1 / (2 * M_bnd) := by positivity
            nlinarith
    obtain ⟨z, hz_H, hz_box, hz_obj⟩ := tu_polytope_int_vertex H_sys hH_tu 0 a f_obj x₀ hx₀_H hx₀_box
    have hz_ker : ∀ i : Fin r, ∑ j : Fin s, B i j * z j = 0 := hH_to_B_int0 z hz_H
    rcases ha_atom z ⟨hz_ker, hz_box⟩ with rfl | rfl
    · simp only [Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero] at hz_obj; linarith
    · linarith

/-- Case C, Subcase C2, Steps 4–5: given vertex `g ∈ Q_S` supported on basis `E_H` of `H_sys`,
    derive the Cramer identity `|g (E_H l)| * d = q * |minor B (E_H ∘ l.succAbove)|` and conclude. -/
private lemma caseC_t_ne0_cramer {r s : ℕ} (B : Matrix (Fin r) (Fin s) ℤ) (c a : Fin s → ℤ)
    (hca : 0 < c ⬝ᵥ a) {d p q : ℤ} (hd : 0 < d) (hq_pos : 0 < q) (hq_le_d : q ≤ d)
    (e : Fin r → Fin s) (he_abs : |minor B e| = d)
    (u : Fin r → ℤ) (H_sys : Matrix (Fin (r + 1)) (Fin s) ℤ)
    (rhs : Fin (r + 1) → ℤ) (hrhs_cast : ∀ i : Fin r, rhs i.castSucc = -p * u i) (hrhs_last : rhs (Fin.last r) = q)
    (hH_comb : ∀ (i : Fin r) (j : Fin s),
      (H_sys i.castSucc j : ℝ) + ((p : ℝ) / (q : ℝ)) * (u i : ℝ) * (H_sys (Fin.last r) j : ℝ) =
      ((((B.submatrix id e).map (Int.castRingHom ℚ))⁻¹ * B.map (Int.castRingHom ℚ)) i j : ℚ))
    (g : Fin s → ℝ) (hg_nn : ∀ j, 0 ≤ g j) (hg_H : ∀ i', ∑ j, (H_sys i' j : ℝ) * g j = (rhs i' : ℝ))
    (hg_kerB : ∀ i, ∑ j, (B i j : ℝ) * g j = 0)
    (hcg_ge : ((c ⬝ᵥ a : ℤ) : ℝ) ≤ ∑ j, (c j : ℝ) * g j)
    (E_H : Fin (r + 1) → Fin s) (hEH_ne : minor H_sys E_H ≠ 0) (hEH_abs1 : |minor H_sys E_H| = 1)
    (hg_out : ∀ j, j ∉ Set.range E_H → g j = 0) :
    ∃ E, c ⬝ᵥ a ≤ |minor (augment c B) E| := by
  classical
  let B_e : Matrix (Fin r) (Fin r) ℚ := (B.submatrix id e).map (Int.castRingHom ℚ)
  have hBe_det : B_e.det = (minor B e : ℚ) := by
    simpa [B_e, minor] using (RingHom.map_det (Int.castRingHom ℚ) (B.submatrix id e)).symm
  have hcramer_g : ∀ l : Fin (r + 1),
      |g (E_H l)| * (d : ℝ) = (q : ℝ) * |(minor B (E_H ∘ l.succAbove) : ℝ)| := by
    intro l
    let M_E : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := (H_sys.submatrix id E_H).map (Int.castRingHom ℝ)
    have hME_g : M_E *ᵥ (g ∘ E_H) = fun i' => (rhs i' : ℝ) := by
      funext i'
      simp only [M_E, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply, id,
        Int.coe_castRingHom, Function.comp_apply]
      have hsum_range : ∑ l' : Fin (r + 1), (H_sys i' (E_H l') : ℝ) * g (E_H l') =
          ∑ j : Fin s, (H_sys i' j : ℝ) * g j := by
        rw [← Finset.sum_image (f := fun j => (H_sys i' j : ℝ) * g j) (g := E_H)
          (fun a _ b _ h => minor_inj hEH_ne h)]
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        have hnot : j ∉ Set.range E_H := by
          rintro ⟨l', rfl⟩; exact hj (Finset.mem_image.mpr ⟨l', Finset.mem_univ _, rfl⟩)
        rw [hg_out j hnot, mul_zero]
      rw [hsum_range]; exact hg_H i'
    have hdet_cr : (M_E.updateCol l (fun i' => (rhs i' : ℝ))).det = g (E_H l) * M_E.det := by
      rw [← hME_g]; exact det_updateCol_mulVec M_E (g ∘ E_H) l
    let L_op : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := Matrix.of fun i₁ i₂ =>
      if i₁ = i₂ then 1
      else if i₂ = Fin.last r then
        Fin.lastCases 0 (fun i => ((p : ℝ) / (q : ℝ)) * (u i : ℝ)) i₁
      else 0
    have hLop_tri : L_op.BlockTriangular id := by
      intro i₁ i₂ hlt
      have hne : i₁ ≠ i₂ := ne_of_gt hlt
      have hne_last : i₂ ≠ Fin.last r := fun h => by
        subst h; exact not_lt_of_ge (Fin.le_last i₁) hlt
      simp [L_op, hne, hne_last]
    have hLop_det : L_op.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular hLop_tri]
      apply Finset.prod_eq_one; intro i' _; simp [L_op]
    let W : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := L_op * (M_E.updateCol l (fun i' => (rhs i' : ℝ)))
    have hW_entry : ∀ i₁ i₂, W i₁ i₂ =
        Fin.lastCases
          ((M_E.updateCol l (fun i' => (rhs i' : ℝ))) (Fin.last r) i₂)
          (fun i => (M_E.updateCol l (fun i' => (rhs i' : ℝ))) i.castSucc i₂ +
            ((p : ℝ) / (q : ℝ)) * (u i : ℝ) * (M_E.updateCol l (fun i' => (rhs i' : ℝ))) (Fin.last r) i₂)
          i₁ := by
      intro i₁ i₂
      simp only [W, Matrix.mul_apply]
      refine Fin.lastCases ?_ (fun i => ?_) i₁
      · rw [Finset.sum_eq_single (Fin.last r)]
        · simp [L_op]
        · intro t _ ht; simp [L_op, ht.symm, ht]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_add i.castSucc (Fin.last r)]
        · simp [L_op, Fin.castSucc_ne_last i]
        · exact Fin.castSucc_ne_last i
        · intro t _ ht; simp [L_op, Ne.symm ht.1, ht.2]
        · intro h; exact (h (Finset.mem_univ _)).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
    have hW_col_l : ∀ i₁ : Fin (r + 1), W i₁ l = if i₁ = Fin.last r then (q : ℝ) else 0 := fun i₁ => by
      rw [hW_entry i₁ l]
      refine Fin.lastCases ?_ (fun i => ?_) i₁
      · simp [hrhs_last]
      · simp only [Fin.lastCases_castSucc, Fin.castSucc_ne_last i, ↓reduceIte,
          Matrix.updateCol_apply, hrhs_cast i, hrhs_last]
        have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
        push_cast; field_simp [hqR]; ring
    have hW_top_other : ∀ (i : Fin r) (l' : Fin r),
        W i.castSucc (l.succAbove l') = (((B_e⁻¹ * B.map (Int.castRingHom ℚ)) i (E_H (l.succAbove l')) : ℚ) : ℝ) := by
      intro i l'
      rw [hW_entry i.castSucc (l.succAbove l')]
      simp only [Fin.lastCases_castSucc, Matrix.updateCol_apply, l.succAbove_ne l', ↓reduceIte,
        M_E, Matrix.map_apply, Matrix.submatrix_apply, id, Int.coe_castRingHom]
      exact hH_comb i (E_H (l.succAbove l'))
    let W_unit : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
      W.updateCol l (fun i₁ => if i₁ = Fin.last r then 1 else 0)
    have hW_eq_q : W = W_unit.updateCol l ((q : ℝ) • (fun i₁ => if i₁ = Fin.last r then 1 else 0)) := by
      ext i₁ i₂
      by_cases h2 : i₂ = l
      · subst h2; simp [W_unit, hW_col_l i₁]
      · simp [W_unit, h2]
    have hW_det : |W.det| = (q : ℝ) * |(W_unit.submatrix (Fin.last r).succAbove l.succAbove).det| := by
      rw [hW_eq_q, Matrix.det_updateCol_smul]
      have hWu : W_unit.updateCol l (fun i₁ => if i₁ = Fin.last r then 1 else 0) = W_unit := by
        ext i₁ i₂; by_cases h : i₂ = l <;> simp [W_unit, h]
      rw [hWu, abs_mul, abs_of_pos (by exact_mod_cast hq_pos : (0 : ℝ) < (q : ℝ))]
      congr 1
      exact abs_det_unit_col W_unit (Fin.last r) l (fun i₁ => by simp [W_unit])
    have hW_sub_eq : W_unit.submatrix (Fin.last r).succAbove l.succAbove =
        ((B_e⁻¹ * (B.submatrix id (E_H ∘ l.succAbove)).map (Int.castRingHom ℚ)).map (Rat.castHom ℝ)) := by
      ext i l'
      simp only [Matrix.submatrix_apply, Fin.succAbove_last, W_unit, Matrix.updateCol_apply,
        l.succAbove_ne l', ↓reduceIte, hW_top_other i l', Matrix.map_apply, Rat.coe_castHom]
      simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.submatrix_apply, id, Function.comp_apply]
    have hW_sub_det : |(W_unit.submatrix (Fin.last r).succAbove l.succAbove).det| * (d : ℝ) =
        |(minor B (E_H ∘ l.succAbove) : ℝ)| := by
      rw [hW_sub_eq]
      have hmap : ((B_e⁻¹ * (B.submatrix id (E_H ∘ l.succAbove)).map (Int.castRingHom ℚ)).map (Rat.castHom ℝ)).det =
          (((B_e⁻¹ * (B.submatrix id (E_H ∘ l.succAbove)).map (Int.castRingHom ℚ)).det : ℚ) : ℝ) := by
        simpa using (RingHom.map_det (Rat.castHom ℝ)
          (B_e⁻¹ * (B.submatrix id (E_H ∘ l.succAbove)).map (Int.castRingHom ℚ))).symm
      rw [hmap]
      have hQ : (B_e⁻¹ * (B.submatrix id (E_H ∘ l.succAbove)).map (Int.castRingHom ℚ)).det =
          (minor B e : ℚ)⁻¹ * (minor B (E_H ∘ l.succAbove) : ℚ) := by
        rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hBe_det]
        congr 1
        simpa [minor] using (RingHom.map_det (Int.castRingHom ℚ) (B.submatrix id (E_H ∘ l.succAbove))).symm
      rw [hQ]; push_cast
      rw [abs_mul, abs_inv]
      have habs_eR : |(minor B e : ℝ)| = (d : ℝ) := by exact_mod_cast he_abs
      rw [habs_eR, mul_comm (d : ℝ)⁻¹ _, mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hd.ne'), mul_one]
    have hME_abs : |M_E.det| = 1 := by
      have hmap : M_E.det = (minor H_sys E_H : ℝ) := by
        simpa [M_E, minor] using (RingHom.map_det (Int.castRingHom ℝ) (H_sys.submatrix id E_H)).symm
      rw [hmap]; exact_mod_cast hEH_abs1
    have hW_abs_g : |W.det| = |g (E_H l)| := by
      simp only [W, Matrix.det_mul, hLop_det, one_mul, hdet_cr, abs_mul, hME_abs, mul_one]
    rw [← hW_abs_g, hW_det, mul_assoc, hW_sub_det]
  have hex_l0 : ∃ l₀ : Fin (r + 1), 0 < g (E_H l₀) := by
    by_contra hall; push Not at hall
    have hg0 : g = 0 := funext fun j => by
      by_cases hj : j ∈ Set.range E_H
      · obtain ⟨l, rfl⟩ := hj; exact le_antisymm (hall l) (hg_nn (E_H l))
      · exact hg_out j hj
    rw [hg0] at hcg_ge
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hcg_ge
    have hcaR : (0 : ℝ) < ((c ⬝ᵥ a : ℤ) : ℝ) := by exact_mod_cast hca
    linarith
  obtain ⟨l₀, hl₀⟩ := hex_l0
  let e' : Fin r → Fin s := E_H ∘ l₀.succAbove
  let j₀ : Fin s := E_H l₀
  have hj0_out : j₀ ∈ Finset.univ \ Finset.univ.image e' := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
    obtain ⟨l', _, hl'⟩ := Finset.mem_image.mp hmem
    exact l₀.succAbove_ne l' (minor_inj hEH_ne hl')
  have hg_out_e' : ∀ j ∈ (Finset.univ \ Finset.univ.image e'), j ≠ j₀ → g j = 0 := by
    intro j hj hne
    apply hg_out j
    rintro ⟨l, rfl⟩
    by_cases hll : l = l₀
    · exact hne (by rw [hll])
    · obtain ⟨l', hl'⟩ := Fin.exists_succAbove_eq hll
      have hmem : E_H l ∈ Finset.univ.image e' := Finset.mem_image.mpr ⟨l', Finset.mem_univ _, by simp [e', hl']⟩
      exact (Finset.mem_sdiff.mp hj).2 hmem
  have hcs : (minor B e' : ℝ) * (∑ j : Fin s, (c j : ℝ) * g j) =
      (minor (augment c B) (Fin.cons j₀ e') : ℝ) * g j₀ := by
    have h := cramer_sum hg_kerB c e'
    rw [Finset.sum_eq_single_of_mem j₀ hj0_out (fun j hj hne => by rw [hg_out_e' j hj hne, mul_zero])] at h
    exact h
  have hcr0 := hcramer_g l₀
  rw [abs_of_pos hl₀] at hcr0
  have he'_ne : |(minor B e' : ℝ)| ≠ 0 := by
    intro h0
    change g j₀ * (d : ℝ) = (q : ℝ) * |(minor B e' : ℝ)| at hcr0
    rw [h0, mul_zero] at hcr0
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    nlinarith
  have hcg_pos : 0 < ∑ j : Fin s, (c j : ℝ) * g j := by
    have hcaR : (0 : ℝ) < ((c ⬝ᵥ a : ℤ) : ℝ) := by exact_mod_cast hca
    linarith
  have habs_cs := congrArg abs hcs
  rw [abs_mul, abs_mul, abs_of_pos hcg_pos, abs_of_pos hl₀] at habs_cs
  have hmul_d : |(minor B e' : ℝ)| * ((∑ j : Fin s, (c j : ℝ) * g j) * (d : ℝ)) =
      |(minor B e' : ℝ)| * ((q : ℝ) * |(minor (augment c B) (Fin.cons j₀ e') : ℝ)|) := by
    calc |(minor B e' : ℝ)| * ((∑ j : Fin s, (c j : ℝ) * g j) * (d : ℝ))
        = (|(minor B e' : ℝ)| * (∑ j : Fin s, (c j : ℝ) * g j)) * (d : ℝ) := by ring
      _ = (|(minor (augment c B) (Fin.cons j₀ e') : ℝ)| * g j₀) * (d : ℝ) := by rw [habs_cs]
      _ = |(minor (augment c B) (Fin.cons j₀ e') : ℝ)| * (g j₀ * (d : ℝ)) := by ring
      _ = |(minor (augment c B) (Fin.cons j₀ e') : ℝ)| * ((q : ℝ) * |(minor B e' : ℝ)|) := by rw [hcr0]
      _ = |(minor B e' : ℝ)| * ((q : ℝ) * |(minor (augment c B) (Fin.cons j₀ e') : ℝ)|) := by ring
  have hcancel := mul_left_cancel₀ he'_ne hmul_d
  have hq_le_dR : (q : ℝ) ≤ (d : ℝ) := by exact_mod_cast hq_le_d
  have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hM_nonneg : 0 ≤ |(minor (augment c B) (Fin.cons j₀ e') : ℝ)| := abs_nonneg _
  have hfinalR : ((c ⬝ᵥ a : ℤ) : ℝ) ≤ |(minor (augment c B) (Fin.cons j₀ e') : ℤ)| := by
    have hMabs : |(minor (augment c B) (Fin.cons j₀ e') : ℝ)| =
        ((|minor (augment c B) (Fin.cons j₀ e')| : ℤ) : ℝ) := by exact_mod_cast rfl
    rw [← hMabs]
    nlinarith
  exact ⟨Fin.cons j₀ e', by exact_mod_cast hfinalR⟩

/-- Case C, Subcase C2 (`1 ≤ t_star`): proves `t_star = 1`, boundedness of `Q_S`,
    extracts vertex `g` via `push_to_vertex`, and delegates to `caseC_t_ne0_cramer`. -/
private lemma caseC_t_ne0 {r s : ℕ} (B : Matrix (Fin r) (Fin s) ℤ) (c a : Fin s → ℤ)
    (ha_nn : ∀ j, 0 ≤ a j)
    (ha_atom : ∀ y : Fin s → ℤ, ((∀ i, ∑ j, B i j * y j = 0) ∧ ∀ j, 0 ≤ y j ∧ y j ≤ a j) → y = 0 ∨ y = a)
    (hca : 0 < c ⬝ᵥ a) {d p q : ℤ} (hd : 0 < d) (hq_pos : 0 < q) (hq_le_d : q ≤ d)
    (e : Fin r → Fin s) (he_abs : |minor B e| = d)
    (u : Fin r → ℤ) (H_sys : Matrix (Fin (r + 1)) (Fin s) ℤ)
    (hr_H : ∃ e_H : Fin (r + 1) → Fin s, minor H_sys e_H ≠ 0)
    (hH_tu : ∀ (k : ℕ) (I : Fin k → Fin (r + 1)) (J : Fin k → Fin s), |(H_sys.submatrix I J).det| ≤ 1)
    (hH_to_B_real : ∀ x : Fin s → ℝ,
      (∀ i : Fin r, (∑ j, (H_sys i.castSucc j : ℝ) * x j) +
        ((p : ℝ) / (q : ℝ)) * (u i : ℝ) * (∑ j, (H_sys (Fin.last r) j : ℝ) * x j) = 0) →
      ∀ i : Fin r, ∑ j : Fin s, (B i j : ℝ) * x j = 0)
    (hH_to_B_int : ∀ (z : Fin s → ℤ) (t : ℤ),
      (∀ i : Fin r, ∑ j, H_sys i.castSucc j * z j = -p * t * u i) →
      (∑ j, H_sys (Fin.last r) j * z j = q * t) →
      ∀ i : Fin r, ∑ j, B i j * z j = 0)
    (hH_comb : ∀ (i : Fin r) (j : Fin s),
      (H_sys i.castSucc j : ℝ) + ((p : ℝ) / (q : ℝ)) * (u i : ℝ) * (H_sys (Fin.last r) j : ℝ) =
      ((((B.submatrix id e).map (Int.castRingHom ℚ))⁻¹ * B.map (Int.castRingHom ℚ)) i j : ℚ))
    {t_star : ℤ} (ht_ge1 : 1 ≤ t_star)
    (ha_H_bot : ∑ j : Fin s, H_sys (Fin.last r) j * a j = q * t_star)
    (ha_H_top : ∀ i : Fin r, ∑ j : Fin s, H_sys i.castSucc j * a j = -p * t_star * u i) :
    ∃ E, c ⬝ᵥ a ≤ |minor (augment c B) E| := by
  classical
  let rhs : Fin (r + 1) → ℤ := Fin.snoc (fun i => -p * u i) q
  have hrhs_cast : ∀ i : Fin r, rhs i.castSucc = -p * u i := fun i => Fin.snoc_castSucc _ _ i
  have hrhs_last : rhs (Fin.last r) = q := Fin.snoc_last _ _
  -- Step 1: Prove `t_star = 1`!
  have ht_eq1 : t_star = 1 := by
    by_contra hne1
    have ht_ge2 : 2 ≤ t_star := by omega
    have htR_pos : (0 : ℝ) < (t_star : ℝ) := by exact_mod_cast ht_ge1
    let x₁ : Fin s → ℝ := fun j => (a j : ℝ) / (t_star : ℝ)
    have hx₁_H : ∀ i' : Fin (r + 1), ∑ j : Fin s, (H_sys i' j : ℝ) * x₁ j = (rhs i' : ℝ) := by
      intro i'
      have h1 : ∑ j : Fin s, (H_sys i' j : ℝ) * x₁ j =
          (∑ j : Fin s, (H_sys i' j : ℝ) * (a j : ℝ)) / (t_star : ℝ) := by
        rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro j _; dsimp [x₁]; ring
      rw [h1, div_eq_iff htR_pos.ne']
      refine Fin.lastCases ?_ (fun i => ?_) i'
      · rw [hrhs_last]
        have hR : ∑ j : Fin s, (H_sys (Fin.last r) j : ℝ) * (a j : ℝ) = ((q * t_star : ℤ) : ℝ) := by
          exact_mod_cast ha_H_bot
        rw [hR]; push_cast; ring
      · rw [hrhs_cast i]
        have hR : ∑ j : Fin s, (H_sys i.castSucc j : ℝ) * (a j : ℝ) = ((-p * t_star * u i : ℤ) : ℝ) := by
          exact_mod_cast ha_H_top i
        rw [hR]; push_cast; ring
    have hx₁_box : ∀ j : Fin s, 0 ≤ x₁ j ∧ x₁ j ≤ (a j : ℝ) := fun j => by
      have haj : (0 : ℝ) ≤ (a j : ℝ) := by exact_mod_cast ha_nn j
      have ht1 : (1 : ℝ) ≤ (t_star : ℝ) := by exact_mod_cast ht_ge1
      exact ⟨div_nonneg haj htR_pos.le, div_le_self haj ht1⟩
    obtain ⟨z, hz_H, hz_box, _⟩ := tu_polytope_int_vertex H_sys hH_tu rhs a 0 x₁ hx₁_H hx₁_box
    have hz_ker : ∀ i : Fin r, ∑ j : Fin s, B i j * z j = 0 :=
      hH_to_B_int z 1 (fun i => by simpa [hrhs_cast i] using hz_H i.castSucc)
        (by simpa [hrhs_last] using hz_H (Fin.last r))
    rcases ha_atom z ⟨hz_ker, hz_box⟩ with rfl | rfl
    · have hq0 := hz_H (Fin.last r); simp [hrhs_last] at hq0; omega
    · have hq1 := hz_H (Fin.last r); rw [ha_H_bot, hrhs_last] at hq1; nlinarith
  -- Step 2: Boundedness of `Q_S`
  let mH := r + 1
  let M_Q : Matrix (Fin (mH + mH + s + s)) (Fin s) ℤ := Matrix.of fun i j =>
    if h1 : i.val < mH then H_sys ⟨i.val, h1⟩ j
    else if h2 : i.val < mH + mH then -H_sys ⟨i.val - mH, by omega⟩ j
    else if h3 : i.val < mH + mH + s then (if j.val = i.val - (mH + mH) then 1 else 0)
    else (if j.val = i.val - (mH + mH + s) then -1 else 0)
  let b_Q : Fin (mH + mH + s + s) → ℤ := fun i =>
    if h1 : i.val < mH then rhs ⟨i.val, h1⟩
    else if h2 : i.val < mH + mH then -rhs ⟨i.val - mH, by omega⟩
    else 0
  let S_Q : Finset (Fin (mH + mH + s + s)) := Finset.univ.filter fun i =>
    i.val < mH + mH ∨ mH + mH + s ≤ i.val ∨
    (∃ h3 : i.val < mH + mH + s, ∃ _ : ¬ i.val < mH + mH, a ⟨i.val - (mH + mH), by omega⟩ = 0)
  have hbdd_Q : ∀ (x d : Fin s → ℝ), d ≠ 0 →
      (∀ i ∈ S_Q, ∑ j, (M_Q i j : ℝ) * x j ≤ b_Q i) →
      ∃ i ∈ S_Q, 0 < ∑ j, (M_Q i j : ℝ) * d j := by
    intro _ d hd _
    by_contra hall; push Not at hall
    have hd_H : ∀ i' : Fin (r + 1), ∑ j : Fin s, (H_sys i' j : ℝ) * d j = 0 := fun i' => by
      have hi' : i'.val < mH := i'.isLt
      have h1 := hall ⟨i'.val, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (by dsimp; omega)⟩)
      have h2 := hall ⟨mH + i'.val, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (by dsimp; omega)⟩)
      have hle1 : ∑ j : Fin s, (H_sys i' j : ℝ) * d j ≤ 0 := by simpa [M_Q, dif_pos hi'] using h1
      have hle2 : -(∑ j : Fin s, (H_sys i' j : ℝ) * d j) ≤ 0 := by
        have ha1 : ¬ mH + i'.val < mH := by omega
        have ha2 : mH + i'.val < mH + mH := by omega
        have hsub : (⟨mH + i'.val - mH, by omega⟩ : Fin mH) = i' := Fin.ext (by dsimp; omega)
        simpa [M_Q, dif_neg ha1, dif_pos ha2, hi', hsub, Int.cast_neg, neg_mul, Finset.sum_neg_distrib] using h2
      linarith
    have hd_nn : ∀ j : Fin s, 0 ≤ d j := fun j => by
      have h := hall ⟨mH + mH + s + j.val, by omega⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl (by dsimp; omega))⟩)
      have h1 : ¬ mH + mH + s + j.val < mH := by omega
      have h2 : ¬ mH + mH + s + j.val < mH + mH := by omega
      have h3 : ¬ mH + mH + s + j.val < mH + mH + s := by omega
      simp only [M_Q, Matrix.of_apply, dif_neg h1, dif_neg h2, dif_neg h3] at h
      rw [Finset.sum_eq_single j] at h
      · simp only [if_pos (show j.val = mH + mH + s + j.val - (mH + mH + s) by omega),
          Int.cast_neg, Int.cast_one, neg_one_mul] at h; linarith
      · intro j' _ hj'; have hne : j'.val ≠ mH + mH + s + j.val - (mH + mH + s) := fun h => hj' (Fin.ext (by omega))
        simp only [if_neg hne, Int.cast_zero, zero_mul]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    have hd_out : ∀ j : Fin s, a j = 0 → d j = 0 := fun j haj => by
      have hmem : (⟨mH + mH + j.val, by omega⟩ : Fin (mH + mH + s + s)) ∈ S_Q :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega, by
          have hsub : (⟨mH + mH + j.val - (mH + mH), by omega⟩ : Fin s) = j := Fin.ext (by dsimp; omega)
          rw [hsub]; exact haj⟩)⟩
      have h := hall ⟨mH + mH + j.val, by omega⟩ hmem
      have h1 : ¬ mH + mH + j.val < mH := by omega
      have h2 : ¬ mH + mH + j.val < mH + mH := by omega
      have h3 : mH + mH + j.val < mH + mH + s := by omega
      simp only [M_Q, Matrix.of_apply, dif_neg h1, dif_neg h2, dif_pos h3] at h
      rw [Finset.sum_eq_single j] at h
      · simp only [if_pos (show j.val = mH + mH + j.val - (mH + mH) by omega), Int.cast_one, one_mul] at h
        linarith [hd_nn j]
      · intro j' _ hj'; have hne : j'.val ≠ mH + mH + j.val - (mH + mH) := fun h => hj' (Fin.ext (by omega))
        simp only [if_neg hne, Int.cast_zero, zero_mul]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    let S_d : ℝ := ∑ j : Fin s, d j
    have hSd_pos : 0 < S_d := by
      have hex : ∃ j₀ : Fin s, d j₀ ≠ 0 := by by_contra h0; push Not at h0; exact hd (funext h0)
      obtain ⟨j₀, hj₀⟩ := hex
      have hpos : 0 < d j₀ := lt_of_le_of_ne (hd_nn j₀) hj₀.symm
      exact lt_of_lt_of_le hpos (Finset.single_le_sum (f := d) (fun j _ => hd_nn j) (Finset.mem_univ j₀))
    let d' : Fin s → ℝ := fun j => d j / S_d
    have hd'_H : ∀ i' : Fin (r + 1), ∑ j : Fin s, (H_sys i' j : ℝ) * d' j = ((0 : Fin (r + 1) → ℤ) i' : ℝ) := fun i' => by
      simp only [Pi.zero_apply, Int.cast_zero, d']
      calc ∑ j : Fin s, (H_sys i' j : ℝ) * (d j / S_d)
          = (∑ j : Fin s, (H_sys i' j : ℝ) * d j) / S_d := by rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro j _; ring
        _ = 0 := by rw [hd_H i', zero_div]
    have hd'_box : ∀ j : Fin s, 0 ≤ d' j ∧ d' j ≤ (a j : ℝ) := fun j => by
      by_cases haj : a j = 0
      · simp [d', hd_out j haj, haj]
      · have ha1 : (1 : ℝ) ≤ (a j : ℝ) := by have := ha_nn j; exact_mod_cast (by omega : 1 ≤ a j)
        have hle1 : d j / S_d ≤ 1 := (div_le_one hSd_pos).mpr (Finset.single_le_sum (f := d) (fun j' _ => hd_nn j') (Finset.mem_univ j))
        exact ⟨div_nonneg (hd_nn j) hSd_pos.le, hle1.trans ha1⟩
    obtain ⟨y, hy_H, hy_box, hy_obj⟩ :=
      tu_polytope_int_vertex H_sys hH_tu 0 a (fun _ => -1) d' hd'_H hd'_box
    have hy_ker : ∀ i : Fin r, ∑ j : Fin s, B i j * y j = 0 :=
      hH_to_B_int y 0 (fun i => by simpa using hy_H i.castSucc) (by simpa using hy_H (Fin.last r))
    rcases ha_atom y ⟨hy_ker, hy_box⟩ with rfl | rfl
    · have hsum1 : ∑ j : Fin s, (-1 : ℝ) * d' j = -1 := by
        simp only [neg_one_mul, Finset.sum_neg_distrib, d', ← Finset.sum_div]
        change -(S_d / S_d) = -1; rw [div_self hSd_pos.ne']
      simp only [Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero] at hy_obj
      linarith
    · have hq0 := hy_H (Fin.last r); rw [ha_H_bot, ht_eq1, mul_one] at hq0; simp at hq0; omega
  -- Step 3: Push `a ∈ Q_S` via `push_to_vertex` maximizing `c · x`!
  have ha_Q : ∀ i ∈ S_Q, ∑ j : Fin s, (M_Q i j : ℝ) * (a j : ℝ) ≤ (b_Q i : ℝ) := by
    intro i hi
    rcases (Finset.mem_filter.mp hi).2 with hlt | hge | ⟨h3, hge2, haj0⟩
    · by_cases h1 : i.val < mH
      · simp only [M_Q, b_Q, Matrix.of_apply, dif_pos h1]
        let i' : Fin (r + 1) := ⟨i.val, h1⟩
        have hZ : ∑ j : Fin s, H_sys i' j * a j = rhs i' := by
          refine Fin.lastCases ?_ (fun t => ?_) i'
          · rw [ha_H_bot, ht_eq1, mul_one, hrhs_last]
          · rw [ha_H_top t, ht_eq1, hrhs_cast t]; ring
        exact (by exact_mod_cast hZ : ∑ j : Fin s, (H_sys i' j : ℝ) * (a j : ℝ) = (rhs i' : ℝ)).le
      · simp only [M_Q, b_Q, Matrix.of_apply, dif_neg h1, dif_pos hlt, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
        let i' : Fin (r + 1) := ⟨i.val - mH, by omega⟩
        have hZ : ∑ j : Fin s, H_sys i' j * a j = rhs i' := by
          refine Fin.lastCases ?_ (fun t => ?_) i'
          · rw [ha_H_bot, ht_eq1, mul_one, hrhs_last]
          · rw [ha_H_top t, ht_eq1, hrhs_cast t]; ring
        have hR : ∑ j : Fin s, (H_sys i' j : ℝ) * (a j : ℝ) = (rhs i' : ℝ) := by exact_mod_cast hZ
        linarith
    · have h1 : ¬ i.val < mH := by omega
      have h2 : ¬ i.val < mH + mH := by omega
      have h3 : ¬ i.val < mH + mH + s := by omega
      let j₀ : Fin s := ⟨i.val - (mH + mH + s), by omega⟩
      simp only [M_Q, b_Q, Matrix.of_apply, dif_neg h1, dif_neg h2, dif_neg h3, Int.cast_zero]
      rw [Finset.sum_eq_single j₀]
      · simp only [j₀, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_one_mul]
        have : (0 : ℝ) ≤ (a j₀ : ℝ) := by exact_mod_cast ha_nn j₀
        linarith
      · intro j _ hj; have hne : j.val ≠ i.val - (mH + mH + s) := fun h => hj (Fin.ext h)
        simp only [if_neg hne, Int.cast_zero, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have h1 : ¬ i.val < mH := by omega
      let j₀ : Fin s := ⟨i.val - (mH + mH), by omega⟩
      simp only [M_Q, b_Q, Matrix.of_apply, dif_neg h1, dif_neg hge2, dif_pos h3, Int.cast_zero]
      rw [Finset.sum_eq_single j₀]
      · simp [j₀, haj0]
      · intro j _ hj; have hne : j.val ≠ i.val - (mH + mH) := fun h => hj (Fin.ext h)
        simp only [if_neg hne, Int.cast_zero, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
  obtain ⟨g, hg_feas, hg_obj, I_g, hIg_mem, hIg_det, hIg_eq⟩ :=
    push_to_vertex M_Q b_Q S_Q (fun j => -(c j : ℝ)) hbdd_Q (fun j => (a j : ℝ)) ha_Q
  have hg_H : ∀ i' : Fin (r + 1), ∑ j : Fin s, (H_sys i' j : ℝ) * g j = (rhs i' : ℝ) := fun i' => by
    have hi' : i'.val < mH := i'.isLt
    have h1 := hg_feas ⟨i'.val, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (by dsimp; omega)⟩)
    have h2 := hg_feas ⟨mH + i'.val, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (by dsimp; omega)⟩)
    have hle1 : ∑ j : Fin s, (H_sys i' j : ℝ) * g j ≤ (rhs i' : ℝ) := by simpa [M_Q, b_Q, dif_pos hi'] using h1
    have hle2 : -(∑ j : Fin s, (H_sys i' j : ℝ) * g j) ≤ -(rhs i' : ℝ) := by
      have ha1 : ¬ mH + i'.val < mH := by omega
      have ha2 : mH + i'.val < mH + mH := by omega
      have hsub : (⟨mH + i'.val - mH, by omega⟩ : Fin mH) = i' := Fin.ext (by dsimp; omega)
      simpa [M_Q, b_Q, dif_neg ha1, dif_pos ha2, hi', hsub, Int.cast_neg, neg_mul, Finset.sum_neg_distrib] using h2
    linarith
  have hg_nn : ∀ j : Fin s, 0 ≤ g j := fun j => by
    have h := hg_feas ⟨mH + mH + s + j.val, by omega⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl (by dsimp; omega))⟩)
    have h1 : ¬ mH + mH + s + j.val < mH := by omega
    have h2 : ¬ mH + mH + s + j.val < mH + mH := by omega
    have h3 : ¬ mH + mH + s + j.val < mH + mH + s := by omega
    simp only [M_Q, b_Q, Matrix.of_apply, dif_neg h1, dif_neg h2, dif_neg h3, Int.cast_zero] at h
    rw [Finset.sum_eq_single j] at h
    · simp only [if_pos (show j.val = mH + mH + s + j.val - (mH + mH + s) by omega),
        Int.cast_neg, Int.cast_one, neg_one_mul] at h; linarith
    · intro j' _ hj'; have hne : j'.val ≠ mH + mH + s + j.val - (mH + mH + s) := fun h => hj' (Fin.ext (by omega))
      simp only [if_neg hne, Int.cast_zero, zero_mul]
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  have hcg_ge : ((c ⬝ᵥ a : ℤ) : ℝ) ≤ ∑ j : Fin s, (c j : ℝ) * g j := by
    have hca_eq : ((c ⬝ᵥ a : ℤ) : ℝ) = ∑ j : Fin s, (c j : ℝ) * (a j : ℝ) := by simp [dotProduct]
    simp only [neg_mul, Finset.sum_neg_distrib] at hg_obj
    linarith
  have hg_kerB : ∀ i : Fin r, ∑ j : Fin s, (B i j : ℝ) * g j = 0 := by
    apply hH_to_B_real g
    intro i
    rw [hg_H i.castSucc, hg_H (Fin.last r), hrhs_cast i, hrhs_last]
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
    push_cast; field_simp [hqR]; ring
  let T_g : Finset (Fin s) := Finset.univ.filter fun j => g j = 0
  have hT_g : ∀ dir : Fin s → ℝ, (∀ i' : Fin (r + 1), ∑ j : Fin s, (H_sys i' j : ℝ) * dir j = 0) →
      (∀ j ∈ T_g, dir j = 0) → dir = 0 := by
    intro dir hdir_H hdir_T
    have hMdir : ((M_Q.submatrix I_g id).map (Int.castRingHom ℝ)) *ᵥ dir = 0 := by
      funext p
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply, id,
        Int.coe_castRingHom, Pi.zero_apply]
      have hmem := hIg_mem p
      have heq := hIg_eq p
      rcases (Finset.mem_filter.mp hmem).2 with hlt | hge | ⟨h3, hge2, _⟩
      · by_cases h1 : (I_g p).val < mH
        · simp only [M_Q, Matrix.of_apply, dif_pos h1]; exact hdir_H ⟨(I_g p).val, h1⟩
        · simp only [M_Q, Matrix.of_apply, dif_neg h1, dif_pos hlt, Int.cast_neg, neg_mul,
            Finset.sum_neg_distrib, hdir_H ⟨(I_g p).val - mH, by omega⟩, neg_zero]
      · have h1 : ¬ (I_g p).val < mH := by omega
        have h2 : ¬ (I_g p).val < mH + mH := by omega
        have h3 : ¬ (I_g p).val < mH + mH + s := by omega
        let j₀ : Fin s := ⟨(I_g p).val - (mH + mH + s), by omega⟩
        simp only [M_Q, b_Q, Matrix.of_apply, dif_neg h1, dif_neg h2, dif_neg h3, Int.cast_zero] at heq ⊢
        rw [Finset.sum_eq_single j₀] at heq ⊢
        · simp only [j₀, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_one_mul] at heq ⊢
          have hg0 : g j₀ = 0 := by linarith
          rw [hdir_T j₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg0⟩), neg_zero]
        · intro j _ hj; have hne : j.val ≠ (I_g p).val - (mH + mH + s) := fun h => hj (Fin.ext h)
          simp only [if_neg hne, Int.cast_zero, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
        · intro j _ hj; have hne : j.val ≠ (I_g p).val - (mH + mH + s) := fun h => hj (Fin.ext h)
          simp only [if_neg hne, Int.cast_zero, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · have h1 : ¬ (I_g p).val < mH := by omega
        let j₀ : Fin s := ⟨(I_g p).val - (mH + mH), by omega⟩
        simp only [M_Q, b_Q, Matrix.of_apply, dif_neg h1, dif_neg hge2, dif_pos h3, Int.cast_zero] at heq ⊢
        rw [Finset.sum_eq_single j₀] at heq ⊢
        · simp only [j₀, ↓reduceIte, Int.cast_one, one_mul] at heq ⊢
          exact hdir_T j₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
        · intro j _ hj; have hne : j.val ≠ (I_g p).val - (mH + mH) := fun h => hj (Fin.ext h)
          simp only [if_neg hne, Int.cast_zero, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
        · intro j _ hj; have hne : j.val ≠ (I_g p).val - (mH + mH) := fun h => hj (Fin.ext h)
          simp only [if_neg hne, Int.cast_zero, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
    have hdetR : ((M_Q.submatrix I_g id).map (Int.castRingHom ℝ)).det ≠ 0 := by
      have : ((M_Q.submatrix I_g id).map (Int.castRingHom ℝ)).det = ((M_Q.submatrix I_g id).det : ℝ) := by
        simpa using (RingHom.map_det (Int.castRingHom ℝ) (M_Q.submatrix I_g id)).symm
      rw [this]; exact_mod_cast hIg_det
    by_contra hne
    exact hdetR (Matrix.exists_mulVec_eq_zero_iff.mp ⟨dir, hne, hMdir⟩)
  obtain ⟨E_H, hEH_ne, hEH_out⟩ := complete_basis_in hr_H hT_g
  have hEH_abs1 : |minor H_sys E_H| = 1 := by
    have hle := hH_tu (r + 1) id E_H
    have hpos := abs_pos.mpr hEH_ne
    change |minor H_sys E_H| ≤ 1 at hle; omega
  have hg_out : ∀ j : Fin s, j ∉ Set.range E_H → g j = 0 := fun j hj =>
    (Finset.mem_filter.mp (hEH_out (mem_out.mpr hj))).2
  exact caseC_t_ne0_cramer B c a hca hd hq_pos hq_le_d e he_abs u H_sys rhs
    hrhs_cast hrhs_last hH_comb g hg_nn hg_H hg_kerB hcg_ge E_H hEH_ne hEH_abs1 hg_out

/-- Case C (`0 < d < f`, `f ≠ 2d`): complete proof via rank-1 TU decomposition and slice polytope `Q_S`. -/
private theorem caseC_nonbimodular {r s : ℕ} (B : Matrix (Fin r) (Fin s) ℤ) (c a : Fin s → ℤ)
    (hr : ∃ e, minor B e ≠ 0)
    (ha_ker : ∀ i, ∑ j, B i j * a j = 0) (ha_nn : ∀ j, 0 ≤ a j) (ha_nz : a ≠ 0)
    (ha_atom : ∀ y : Fin s → ℤ, ((∀ i, ∑ j, B i j * y j = 0) ∧ ∀ j, 0 ≤ y j ∧ y j ≤ a j) → y = 0 ∨ y = a)
    (hca : 0 < c ⬝ᵥ a) {d f : ℤ} (hd : 0 < d) (hdf : d < f) (hf2d : f ≠ 2 * d)
    (h2 : ∀ e, minor B e ≠ 0 → |minor B e| = d ∨ |minor B e| = f) :
    ∃ E, c ⬝ᵥ a ≤ |minor (augment c B) E| := by
  classical
  -- If no basis achieves `d`, every nonzero minor equals `f` → Case A!
  by_cases hex_d : ∃ e : Fin r → Fin s, |minor B e| = d
  · obtain ⟨e, he_abs⟩ := hex_d
    have he_ne : minor B e ≠ 0 := fun h0 => by rw [h0, abs_zero] at he_abs; omega
    have he_inj : Function.Injective e := minor_inj he_ne
    let N_set : Finset (Fin s) := Finset.univ \ Finset.univ.image e
    let n : ℕ := N_set.card
    let e_bar : Fin n ≃ N_set := (Fintype.equivFinOfCardEq (by simp [n])).symm
    let col : Fin n → Fin s := fun l => (e_bar l).val
    have hdisj_col : ∀ (i : Fin r) (l : Fin n), e i ≠ col l := fun i l heq => by
      have hmem : col l ∈ N_set := (e_bar l).property
      have hnot : col l ∉ Finset.univ.image e := (Finset.mem_sdiff.mp hmem).2
      exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩)
    have hpart : ∀ j : Fin s, (∃ i : Fin r, e i = j) ∨ (∃ l : Fin n, col l = j) := fun j => by
      by_cases hj : j ∈ Finset.univ.image e
      · left; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hj; exact ⟨i, hi⟩
      · right; refine ⟨e_bar.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩, ?_⟩
        simp [col]
    have hcol_inj : Function.Injective col := fun l₁ l₂ h => e_bar.injective (Subtype.ext h)
    let B_e : Matrix (Fin r) (Fin r) ℚ := (B.submatrix id e).map (Int.castRingHom ℚ)
    let D : Matrix (Fin r) (Fin n) ℚ := B_e⁻¹ * (B.submatrix id col).map (Int.castRingHom ℚ)
    have hBe_det : B_e.det = (minor B e : ℚ) := by
      simpa [B_e, minor] using (RingHom.map_det (Int.castRingHom ℚ) (B.submatrix id e)).symm
    have hBe_ne : B_e.det ≠ 0 := by rw [hBe_det]; exact_mod_cast he_ne
    have hBe_unit : IsUnit B_e.det := isUnit_iff_ne_zero.mpr hBe_ne
    have hdQ : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
    let lam : ℚ := (f : ℚ) / (d : ℚ)
    have hlam1 : 1 < lam := (one_lt_div hdQ).mpr (by exact_mod_cast hdf)
    have hlam2 : lam ≠ 2 := fun h => hf2d <| by
      have hmul : (f : ℚ) = 2 * (d : ℚ) := by
        have := (div_eq_iff hdQ.ne').mp h; linarith
      exact_mod_cast hmul
    have hD_sub : ∀ (m : ℕ) (I : Fin m → Fin r) (J : Fin m → Fin n),
        |(D.submatrix I J).det| = 0 ∨ |(D.submatrix I J).det| = 1 ∨ |(D.submatrix I J).det| = lam := by
      intro m I J
      rcases det_submatrix_D_eq_minor B e he_ne col m I J with h0 | ⟨e', he'⟩
      · left; rw [h0, abs_zero]
      · have habs_e : |(minor B e : ℚ)| = (d : ℚ) := by exact_mod_cast he_abs
        rw [habs_e] at he'
        by_cases he'0 : minor B e' = 0
        · left; rw [he'0, Int.cast_zero, abs_zero] at he'
          exact (mul_eq_zero.mp he').resolve_right hdQ.ne'
        · rcases h2 e' he'0 with hEq | hEq
          · right; left
            have he'Q : |(minor B e' : ℚ)| = (d : ℚ) := by exact_mod_cast hEq
            rw [he'Q] at he'
            exact mul_right_cancel₀ hdQ.ne' (he'.trans (one_mul _).symm)
          · right; right
            have he'Q : |(minor B e' : ℚ)| = (f : ℚ) := by exact_mod_cast hEq
            rw [he'Q] at he'
            exact (eq_div_iff hdQ.ne').mpr he'
    obtain ⟨D₀, u₀, v₀, hD0_vals, hu0_vals, hv0_vals, hdisj0, huv0_nz, hD_eq0⟩ :=
      D_rank1_decomp D hlam1 hlam2 hD_sub
    -- If `u₀ = 0 ∧ v₀ = 0`, then `D = D₀` is TU, forcing ALL nonzero minors of `B` to equal `d` → Case A!
    rcases huv0_nz with ⟨⟨i₀_u, hi₀_u⟩, ⟨j₀_v, hj₀_v⟩⟩ | ⟨hu0_zero, hv0_zero⟩
    · -- Genuine rank-1 component: `u₀ ≠ 0` and `v₀ ≠ 0`!
      -- Coprime reduction `p / q = f / d`
      let g_df : ℤ := (Int.gcd d f : ℤ)
      have hg_pos : 0 < g_df := Nat.cast_pos.mpr (Int.gcd_pos_of_ne_zero_left f hd.ne')
      have hg_dvd_d : g_df ∣ d := Int.gcd_dvd_left d f
      have hg_dvd_f : g_df ∣ f := Int.gcd_dvd_right d f
      let p : ℤ := f / g_df
      let q : ℤ := d / g_df
      have hq_mul : q * g_df = d := Int.ediv_mul_cancel hg_dvd_d
      have hp_mul : p * g_df = f := Int.ediv_mul_cancel hg_dvd_f
      have hq_pos : 0 < q := by nlinarith
      have hq_le_d : q ≤ d := by nlinarith
      have hp_pos : 0 < p := by nlinarith
      have hpq_lam : (p : ℚ) / (q : ℚ) = lam := by
        have hgQ : (g_df : ℚ) ≠ 0 := by exact_mod_cast hg_pos.ne'
        have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast hq_pos.ne'
        rw [div_eq_div_iff hqQ hdQ.ne']
        have h1 : (p : ℚ) * (d : ℚ) = (f : ℚ) * (q : ℚ) := by
          have hZ : p * d = f * q := by nlinarith
          exact_mod_cast hZ
        exact h1
      have hpq_cop : IsCoprime p q := by
        have hgcd1 : Int.gcd p q = 1 := by
          have h1 : Int.gcd (p * g_df) (q * g_df) = Int.gcd p q * g_df.natAbs :=
            Int.gcd_mul_right p g_df q
          rw [hp_mul, hq_mul, Int.gcd_comm] at h1
          have hg_nat : g_df.natAbs = Int.gcd d f := by simp [g_df]
          rw [hg_nat] at h1
          have hg_nat_pos : 0 < Int.gcd d f := Int.gcd_pos_of_ne_zero_left f hd.ne'
          nlinarith
        exact Int.isCoprime_iff_gcd_eq_one.mpr hgcd1
      -- Helper to evaluate `B_e⁻¹ * B` on any column `j : Fin s`!
      have hBe_inv_B : ∀ (i : Fin r) (j : Fin s),
          (B_e⁻¹ * B.map (Int.castRingHom ℚ)) i j =
          if h : ∃ i' : Fin r, e i' = j then (if i = h.choose then 1 else 0)
          else D i (e_bar.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, fun hm => by
            obtain ⟨i', _, hi'⟩ := Finset.mem_image.mp hm; exact h ⟨i', hi'⟩⟩⟩) := by
        intro i j
        by_cases hj : ∃ i' : Fin r, e i' = j
        · rw [dif_pos hj]
          have hmul : B_e⁻¹ * B_e = 1 := Matrix.nonsing_inv_mul B_e hBe_unit
          have h1 := congrFun (congrFun hmul i) hj.choose
          simp only [Matrix.mul_apply, Matrix.one_apply, B_e, Matrix.map_apply, Matrix.submatrix_apply,
            id, hj.choose_spec] at h1 ⊢
          exact h1
        · rw [dif_neg hj]
          let l : Fin n := e_bar.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, fun hm => by
            obtain ⟨i', _, hi'⟩ := Finset.mem_image.mp hm; exact hj ⟨i', hi'⟩⟩⟩
          have hl : col l = j := by simp [col, l]
          dsimp only [l] at hl
          simp only [D, Matrix.mul_apply, Matrix.map_apply, Matrix.submatrix_apply, id, hl]
      -- Compute `v₀ · a_N` and normalize sign `sgn ∈ {1, -1}` so `t_star ≥ 0`!
      let a_v0 : ℤ := ∑ l : Fin n, v₀ l * a (col l)
      have hker_decomp0 : ∀ (x : Fin s → ℤ) (i : Fin r),
          (∀ i', ∑ j, B i' j * x j = 0) →
          q * (x (e i) + ∑ l : Fin n, D₀ i l * x (col l)) + p * u₀ i * (∑ l : Fin n, v₀ l * x (col l)) = 0 := by
        intro x i hx
        have hQ : ∑ j : Fin s, (B_e⁻¹ * B.map (Int.castRingHom ℚ)) i j * (x j : ℚ) = 0 := by
          have h1 : ∀ t : Fin r, ∑ j : Fin s, (B t j : ℚ) * (x j : ℚ) = 0 := fun t => by
            exact_mod_cast hx t
          calc ∑ j : Fin s, (B_e⁻¹ * B.map (Int.castRingHom ℚ)) i j * (x j : ℚ)
              = ∑ j : Fin s, (∑ t : Fin r, B_e⁻¹ i t * (B t j : ℚ)) * (x j : ℚ) := by
                apply Finset.sum_congr rfl; intro j _; simp [Matrix.mul_apply]
            _ = ∑ t : Fin r, B_e⁻¹ i t * (∑ j : Fin s, (B t j : ℚ) * (x j : ℚ)) := by
                simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro t _; apply Finset.sum_congr rfl; intro j _; ring
            _ = 0 := by simp [h1]
        -- Split `∑ j : Fin s` into `Finset.univ.image e` and `N_set`!
        have hsplit : ∀ (F : Fin s → ℚ), ∑ j : Fin s, F j = (∑ i' : Fin r, F (e i')) + ∑ l : Fin n, F (col l) := by
          intro F
          have hdisj_sets : Disjoint (Finset.univ.image e) N_set := Finset.disjoint_sdiff
          have hunion : Finset.univ.image e ∪ N_set = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
          rw [← hunion, Finset.sum_union hdisj_sets]
          congr 1
          · rw [Finset.sum_image (fun a _ b _ h => he_inj h)]
          · symm
            refine Finset.sum_nbij col (fun l _ => (e_bar l).property) (fun l₁ _ l₂ _ h => hcol_inj h)
              (fun j hj => ⟨e_bar.symm ⟨j, hj⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by simp [col]⟩)
              (fun _ _ => rfl)
        rw [hsplit] at hQ
        have hsum_e : ∑ i' : Fin r, (B_e⁻¹ * B.map (Int.castRingHom ℚ)) i (e i') * (x (e i') : ℚ) = (x (e i) : ℚ) := by
          rw [Finset.sum_eq_single i]
          · have h1 := hBe_inv_B i (e i)
            have hex : ∃ i' : Fin r, e i' = e i := ⟨i, rfl⟩
            rw [dif_pos hex, he_inj hex.choose_spec, if_pos rfl] at h1
            rw [h1, one_mul]
          · intro i' _ hne
            have h1 := hBe_inv_B i (e i')
            have hex : ∃ i'' : Fin r, e i'' = e i' := ⟨i', rfl⟩
            rw [dif_pos hex, he_inj hex.choose_spec, if_neg hne.symm] at h1
            rw [h1, zero_mul]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hsum_N : ∑ l : Fin n, (B_e⁻¹ * B.map (Int.castRingHom ℚ)) i (col l) * (x (col l) : ℚ) =
            (∑ l : Fin n, (D₀ i l : ℚ) * (x (col l) : ℚ)) +
            ((p : ℚ) / (q : ℚ)) * (u₀ i : ℚ) * (∑ l : Fin n, (v₀ l : ℚ) * (x (col l) : ℚ)) := by
          have hterm : ∀ l : Fin n, (B_e⁻¹ * B.map (Int.castRingHom ℚ)) i (col l) * (x (col l) : ℚ) =
              (D₀ i l : ℚ) * (x (col l) : ℚ) + ((p : ℚ) / (q : ℚ)) * (u₀ i : ℚ) * ((v₀ l : ℚ) * (x (col l) : ℚ)) := by
            intro l
            have hnot : ¬ ∃ i' : Fin r, e i' = col l := fun ⟨i', hi'⟩ => hdisj_col i' l hi'
            have h1 := hBe_inv_B i (col l)
            rw [dif_neg hnot] at h1
            have heq_l : e_bar.symm ⟨col l, _⟩ = l := e_bar.symm_apply_apply l
            rw [heq_l, hD_eq0 i l, ← hpq_lam] at h1
            rw [h1]; ring
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hsum_e, hsum_N] at hQ
        have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast hq_pos.ne'
        have hmulQ := congrArg (fun z : ℚ => (q : ℚ) * z) hQ
        simp only [mul_zero] at hmulQ
        have hclear : (q : ℚ) * ((x (e i) : ℚ) + ∑ l : Fin n, (D₀ i l : ℚ) * (x (col l) : ℚ)) +
            (p : ℚ) * (u₀ i : ℚ) * (∑ l : Fin n, (v₀ l : ℚ) * (x (col l) : ℚ)) = 0 := by
          have hdiv : (q : ℚ) * ((p : ℚ) / (q : ℚ)) = (p : ℚ) := mul_div_cancel₀ _ hqQ
          calc (q : ℚ) * ((x (e i) : ℚ) + ∑ l : Fin n, (D₀ i l : ℚ) * (x (col l) : ℚ)) +
                (p : ℚ) * (u₀ i : ℚ) * (∑ l : Fin n, (v₀ l : ℚ) * (x (col l) : ℚ))
              = (q : ℚ) * ((x (e i) : ℚ) + (∑ l : Fin n, (D₀ i l : ℚ) * (x (col l) : ℚ)) +
                ((p : ℚ) / (q : ℚ)) * (u₀ i : ℚ) * (∑ l : Fin n, (v₀ l : ℚ) * (x (col l) : ℚ))) := by
                linear_combination -hdiv * (u₀ i : ℚ) * (∑ l : Fin n, (v₀ l : ℚ) * (x (col l) : ℚ))
            _ = 0 := by rw [← add_assoc] at hmulQ; exact hmulQ
        exact_mod_cast hclear
      have hq_dvd_a : q ∣ a_v0 := by
        have h0 := hker_decomp0 a i₀_u ha_ker
        have hdvd1 : q ∣ p * u₀ i₀_u * a_v0 := ⟨-(a (e i₀_u) + ∑ l, D₀ i₀_u l * a (col l)), by linarith⟩
        have hdvd2 : q ∣ p * a_v0 := by
          rcases (hu0_vals i₀_u).resolve_left hi₀_u with h1 | h1
          · simpa [h1] using hdvd1
          · rw [h1, mul_neg_one, neg_mul] at hdvd1; exact dvd_neg.mp hdvd1
        exact hpq_cop.symm.dvd_of_dvd_mul_left hdvd2
      let t_raw : ℤ := a_v0 / q
      have ht_raw_eq : q * t_raw = a_v0 := Int.mul_ediv_cancel' hq_dvd_a
      -- Orient `(u, v)` so `t_star ≥ 0`!
      let sgn : ℤ := if t_raw < 0 then -1 else 1
      have hsgn_sq : sgn * sgn = 1 := by dsimp [sgn]; split_ifs <;> norm_num
      let u : Fin r → ℤ := fun i => sgn * u₀ i
      let v : Fin n → ℤ := fun l => sgn * v₀ l
      let t_star : ℤ := sgn * t_raw
      have ht_star_nn : 0 ≤ t_star := by dsimp [t_star, sgn]; split_ifs <;> omega
      have hu_vals : ∀ i, u i = 0 ∨ u i = 1 ∨ u i = -1 := fun i => by
        dsimp [u, sgn]; split_ifs <;> rcases hu0_vals i with h | h | h <;> simp [h]
      have hv_vals : ∀ l, v l = 0 ∨ v l = 1 ∨ v l = -1 := fun l => by
        dsimp [v, sgn]; split_ifs <;> rcases hv0_vals l with h | h | h <;> simp [h]
      have hdisj : ∀ i l, u i ≠ 0 → v l ≠ 0 → D₀ i l = 0 := fun i l hui hvl => by
        apply hdisj0 i l
        · intro h0; apply hui; simp [u, h0]
        · intro h0; apply hvl; simp [v, h0]
      have huv_nz : (∃ i₀, u i₀ ≠ 0) ∧ (∃ j₀, v j₀ ≠ 0) := by
        refine ⟨⟨i₀_u, ?_⟩, ⟨j₀_v, ?_⟩⟩ <;> dsimp [u, v, sgn] <;> split_ifs <;> simp [hi₀_u, hj₀_v]
      have hD_eq : ∀ i l, D i l = (D₀ i l : ℚ) + lam * (u i : ℚ) * (v l : ℚ) := fun i l => by
        rw [hD_eq0 i l]
        have hsqQ : (sgn : ℚ) * (sgn : ℚ) = 1 := by exact_mod_cast hsgn_sq
        simp only [u, v, Int.cast_mul]
        calc (D₀ i l : ℚ) + lam * (u₀ i : ℚ) * (v₀ l : ℚ)
            = (D₀ i l : ℚ) + ((sgn : ℚ) * (sgn : ℚ)) * lam * (u₀ i : ℚ) * (v₀ l : ℚ) := by rw [hsqQ, one_mul]
          _ = (D₀ i l : ℚ) + lam * ((sgn : ℚ) * (u₀ i : ℚ)) * ((sgn : ℚ) * (v₀ l : ℚ)) := by ring
      -- TU theorem for `borderH D₀ u v` and `H_sys`!
      have hH_tu_border : ∀ (k : ℕ) (I : Fin k → Fin (r + 1)) (J : Fin k → Fin (n + 1)),
          |((borderH D₀ u v).submatrix I J).det| ≤ 1 := fun k =>
        tu_decomp_induction k D₀ u v hlam1 hlam2 hD0_vals hu_vals hv_vals hdisj (Or.inl huv_nz) <| by
          intro m I J
          have hmat : (Matrix.of fun i l => (D₀ i l : ℚ) + lam * (u i : ℚ) * (v l : ℚ)) = D := by
            ext i l; exact (hD_eq i l).symm
          rw [hmat]; exact hD_sub m I J
      let H_sys : Matrix (Fin (r + 1)) (Fin s) ℤ := Matrix.of fun i' j =>
        if h : ∃ i : Fin r, e i = j then (if i' = h.choose.castSucc then 1 else 0)
        else borderH D₀ u v i' (e_bar.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, fun hm => by
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm; exact h ⟨i, hi⟩⟩⟩).castSucc
      have hH_e : ∀ (i' : Fin (r + 1)) (i : Fin r), H_sys i' (e i) = if i' = i.castSucc then 1 else 0 := by
        intro i' i
        have hex : ∃ i'' : Fin r, e i'' = e i := ⟨i, rfl⟩
        simp only [H_sys, Matrix.of_apply, dif_pos hex, he_inj hex.choose_spec]
      have hH_c : ∀ (i' : Fin (r + 1)) (l : Fin n), H_sys i' (col l) = borderH D₀ u v i' l.castSucc := by
        intro i' l
        have hnot : ¬ ∃ i : Fin r, e i = col l := fun ⟨i, hi⟩ => hdisj_col i l hi
        simp only [H_sys, Matrix.of_apply, dif_neg hnot]
        have heq_l : e_bar.symm ⟨col l, _⟩ = l := e_bar.symm_apply_apply l
        rw [heq_l]
      have hH_tu : ∀ (k : ℕ) (I : Fin k → Fin (r + 1)) (J : Fin k → Fin s),
          |(H_sys.submatrix I J).det| ≤ 1 :=
        H_sys_subdet_le_one e col hpart D₀ u v hH_tu_border H_sys hH_e hH_c
      -- Split-sum helper for `Fin s → ℝ` and `Fin s → ℤ`
      have hsplitZ : ∀ (F : Fin s → ℤ), ∑ j : Fin s, F j = (∑ i' : Fin r, F (e i')) + ∑ l : Fin n, F (col l) := by
        intro F
        have hdisj_sets : Disjoint (Finset.univ.image e) N_set := Finset.disjoint_sdiff
        have hunion : Finset.univ.image e ∪ N_set = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
        rw [← hunion, Finset.sum_union hdisj_sets]
        congr 1
        · rw [Finset.sum_image (fun a _ b _ h => he_inj h)]
        · symm
          refine Finset.sum_nbij col (fun l _ => (e_bar l).property) (fun l₁ _ l₂ _ h => hcol_inj h)
            (fun j hj => ⟨e_bar.symm ⟨j, hj⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by simp [col]⟩)
            (fun _ _ => rfl)
      have hsplitR : ∀ (F : Fin s → ℝ), ∑ j : Fin s, F j = (∑ i' : Fin r, F (e i')) + ∑ l : Fin n, F (col l) := by
        intro F
        have hdisj_sets : Disjoint (Finset.univ.image e) N_set := Finset.disjoint_sdiff
        have hunion : Finset.univ.image e ∪ N_set = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
        rw [← hunion, Finset.sum_union hdisj_sets]
        congr 1
        · rw [Finset.sum_image (fun a _ b _ h => he_inj h)]
        · symm
          refine Finset.sum_nbij col (fun l _ => (e_bar l).property) (fun l₁ _ l₂ _ h => hcol_inj h)
            (fun j hj => ⟨e_bar.symm ⟨j, hj⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by simp [col]⟩)
            (fun _ _ => rfl)
      -- Explicit formulas for `H_sys *ᵥ x` on top `r` rows and bottom row `last r`!
      have hH_topZ : ∀ (x : Fin s → ℤ) (i : Fin r),
          ∑ j : Fin s, H_sys i.castSucc j * x j = x (e i) + ∑ l : Fin n, D₀ i l * x (col l) := fun x i => by
        rw [hsplitZ]
        congr 1
        · rw [Finset.sum_eq_single i]
          · simp [hH_e]
          · intro i' _ hne
            have hne' : i.castSucc ≠ i'.castSucc := fun h => hne (Fin.castSucc_injective r h).symm
            simp [hH_e, hne']
          · intro h; exact (h (Finset.mem_univ _)).elim
        · apply Finset.sum_congr rfl; intro l _; simp [hH_c, borderH]
      have hH_botZ : ∀ (x : Fin s → ℤ),
          ∑ j : Fin s, H_sys (Fin.last r) j * x j = ∑ l : Fin n, v l * x (col l) := fun x => by
        rw [hsplitZ]
        have h1 : ∑ i' : Fin r, H_sys (Fin.last r) (e i') * x (e i') = 0 := by
          apply Finset.sum_eq_zero; intro i' _
          simp [hH_e, Fin.castSucc_ne_last i' |>.symm]
        rw [h1, zero_add]
        apply Finset.sum_congr rfl; intro l _; simp [hH_c, borderH]
      have hH_topR : ∀ (x : Fin s → ℝ) (i : Fin r),
          ∑ j : Fin s, (H_sys i.castSucc j : ℝ) * x j = x (e i) + ∑ l : Fin n, (D₀ i l : ℝ) * x (col l) := fun x i => by
        rw [hsplitR]
        congr 1
        · rw [Finset.sum_eq_single i]
          · simp [hH_e]
          · intro i' _ hne
            have hne' : i.castSucc ≠ i'.castSucc := fun h => hne (Fin.castSucc_injective r h).symm
            simp [hH_e, hne']
          · intro h; exact (h (Finset.mem_univ _)).elim
        · apply Finset.sum_congr rfl; intro l _; simp [hH_c, borderH]
      have hH_botR : ∀ (x : Fin s → ℝ),
          ∑ j : Fin s, (H_sys (Fin.last r) j : ℝ) * x j = ∑ l : Fin n, (v l : ℝ) * x (col l) := fun x => by
        rw [hsplitR]
        have h1 : ∑ i' : Fin r, (H_sys (Fin.last r) (e i') : ℝ) * x (e i') = 0 := by
          apply Finset.sum_eq_zero; intro i' _
          simp [hH_e, (Fin.castSucc_ne_last i').symm]
        rw [h1, zero_add]
        apply Finset.sum_congr rfl; intro l _; simp [hH_c, borderH]
      -- Bridge: `H_sys *ᵥ x = t • (-p u, q)` (over `ℝ` or `ℤ`) implies `B *ᵥ x = 0`!
      have hH_to_B_real : ∀ (x : Fin s → ℝ),
          (∀ i : Fin r, (∑ j, (H_sys i.castSucc j : ℝ) * x j) +
            ((p : ℝ) / (q : ℝ)) * (u i : ℝ) * (∑ j, (H_sys (Fin.last r) j : ℝ) * x j) = 0) →
          ∀ i : Fin r, ∑ j : Fin s, (B i j : ℝ) * x j = 0 := by
        intro x hH i
        -- Rewrite `B = B_e * (B_e⁻¹ * B)` over `ℝ`!
        let B_eR : Matrix (Fin r) (Fin r) ℝ := (B.submatrix id e).map (Int.castRingHom ℝ)
        have hBe_mul : B_e * (B_e⁻¹ * B.map (Int.castRingHom ℚ)) = B.map (Int.castRingHom ℚ) := by
          rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv B_e hBe_unit, Matrix.one_mul]
        have hBeR_eq : ∀ t : Fin r, ∑ j : Fin s, (((B_e⁻¹ * B.map (Int.castRingHom ℚ)) t j : ℚ) : ℝ) * x j = 0 := by
          intro t
          rw [hsplitR]
          have h1 : ∑ i' : Fin r, (((B_e⁻¹ * B.map (Int.castRingHom ℚ)) t (e i') : ℚ) : ℝ) * x (e i') = x (e t) := by
            rw [Finset.sum_eq_single t]
            · have hb := hBe_inv_B t (e t)
              have hex : ∃ i'' : Fin r, e i'' = e t := ⟨t, rfl⟩
              rw [dif_pos hex, he_inj hex.choose_spec, if_pos rfl] at hb
              rw [hb]; simp
            · intro i' _ hne
              have hb := hBe_inv_B t (e i')
              have hex : ∃ i'' : Fin r, e i'' = e i' := ⟨i', rfl⟩
              rw [dif_pos hex, he_inj hex.choose_spec, if_neg hne.symm] at hb
              rw [hb]; simp
            · intro h; exact (h (Finset.mem_univ _)).elim
          have h2 : ∑ l : Fin n, (((B_e⁻¹ * B.map (Int.castRingHom ℚ)) t (col l) : ℚ) : ℝ) * x (col l) =
              (∑ l : Fin n, (D₀ t l : ℝ) * x (col l)) +
              ((p : ℝ) / (q : ℝ)) * (u t : ℝ) * (∑ l : Fin n, (v l : ℝ) * x (col l)) := by
            have hterm : ∀ l : Fin n, (((B_e⁻¹ * B.map (Int.castRingHom ℚ)) t (col l) : ℚ) : ℝ) * x (col l) =
                (D₀ t l : ℝ) * x (col l) + ((p : ℝ) / (q : ℝ)) * (u t : ℝ) * ((v l : ℝ) * x (col l)) := by
              intro l
              have hnot : ¬ ∃ i' : Fin r, e i' = col l := fun ⟨i', hi'⟩ => hdisj_col i' l hi'
              have hb := hBe_inv_B t (col l)
              rw [dif_neg hnot] at hb
              have heq_l : e_bar.symm ⟨col l, _⟩ = l := e_bar.symm_apply_apply l
              rw [heq_l, hD_eq t l, ← hpq_lam] at hb
              rw [hb]; push_cast; ring
            simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [h1, h2]
          have ht := hH t
          rw [hH_topR x t, hH_botR x] at ht
          linarith
        have hB_entry : ∀ j : Fin s, (B i j : ℝ) =
            ∑ t : Fin r, (B i (e t) : ℝ) * (((B_e⁻¹ * B.map (Int.castRingHom ℚ)) t j : ℚ) : ℝ) := fun j => by
          have hQ := congrFun (congrFun hBe_mul i) j
          rw [Matrix.mul_apply] at hQ
          have hR := congrArg (Rat.cast : ℚ → ℝ) hQ
          simpa [B_e, Matrix.map_apply, Matrix.submatrix_apply] using hR.symm
        calc ∑ j : Fin s, (B i j : ℝ) * x j
            = ∑ j : Fin s, (∑ t : Fin r, (B i (e t) : ℝ) * (((B_e⁻¹ * B.map (Int.castRingHom ℚ)) t j : ℚ) : ℝ)) * x j := by
              apply Finset.sum_congr rfl; intro j _; rw [hB_entry j]
          _ = ∑ t : Fin r, (B i (e t) : ℝ) * (∑ j : Fin s, (((B_e⁻¹ * B.map (Int.castRingHom ℚ)) t j : ℚ) : ℝ) * x j) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro t _; apply Finset.sum_congr rfl; intro j _; ring
          _ = 0 := by simp_rw [hBeR_eq, mul_zero, Finset.sum_const_zero]
      have hH_to_B_int : ∀ (z : Fin s → ℤ) (t : ℤ),
          (∀ i : Fin r, ∑ j, H_sys i.castSucc j * z j = -p * t * u i) →
          (∑ j, H_sys (Fin.last r) j * z j = q * t) →
          ∀ i : Fin r, ∑ j, B i j * z j = 0 := by
        intro z t htop hbot i
        have hR : ∑ j : Fin s, (B i j : ℝ) * (z j : ℝ) = 0 := by
          apply hH_to_B_real (fun j => (z j : ℝ))
          intro i'
          have h1 : ∑ j : Fin s, (H_sys i'.castSucc j : ℝ) * (z j : ℝ) = ((-p * t * u i' : ℤ) : ℝ) := by exact_mod_cast htop i'
          have h2 : ∑ j : Fin s, (H_sys (Fin.last r) j : ℝ) * (z j : ℝ) = ((q * t : ℤ) : ℝ) := by exact_mod_cast hbot
          rw [h1, h2]
          have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
          push_cast; field_simp [hqR]; ring
        exact_mod_cast hR
      -- Evaluate `H_sys *ᵥ a` explicitly!
      have ha_H_bot : ∑ j : Fin s, H_sys (Fin.last r) j * a j = q * t_star := by
        rw [hH_botZ a]
        calc ∑ l : Fin n, (sgn * v₀ l) * a (col l)
            = sgn * ∑ l : Fin n, v₀ l * a (col l) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro l _; ring
          _ = sgn * (q * t_raw) := by rw [ht_raw_eq]
          _ = q * t_star := by dsimp [t_star]; ring
      have ha_H_top : ∀ i : Fin r, ∑ j : Fin s, H_sys i.castSucc j * a j = -p * t_star * u i := by
        intro i
        rw [hH_topZ a i]
        have h0 := hker_decomp0 a i ha_ker
        change q * (a (e i) + ∑ l : Fin n, D₀ i l * a (col l)) + p * u₀ i * a_v0 = 0 at h0
        rw [← ht_raw_eq] at h0
        have hsq : u i * t_star = u₀ i * t_raw := by
          calc (sgn * u₀ i) * (sgn * t_raw) = (sgn * sgn) * (u₀ i * t_raw) := by ring
            _ = u₀ i * t_raw := by rw [hsgn_sq, one_mul]
        have h1 : q * (a (e i) + ∑ l : Fin n, D₀ i l * a (col l) + p * t_star * u i) = 0 := by
          calc q * (a (e i) + ∑ l : Fin n, D₀ i l * a (col l) + p * t_star * u i)
              = q * (a (e i) + ∑ l : Fin n, D₀ i l * a (col l)) + q * p * (u i * t_star) := by ring
            _ = q * (a (e i) + ∑ l : Fin n, D₀ i l * a (col l)) + q * p * (u₀ i * t_raw) := by rw [hsq]
            _ = q * (a (e i) + ∑ l : Fin n, D₀ i l * a (col l)) + p * u₀ i * (q * t_raw) := by ring
            _ = 0 := h0
        have h2 := (mul_eq_zero.mp h1).resolve_left hq_pos.ne'
        linarith
      -- Shared linear combination identity: `(H_sys i.castSucc j) + (p/q) u_i (H_sys (last r) j) = (B_e⁻¹ * B) i j`
      have hH_comb : ∀ (i : Fin r) (j : Fin s),
          (H_sys i.castSucc j : ℝ) + ((p : ℝ) / (q : ℝ)) * (u i : ℝ) * (H_sys (Fin.last r) j : ℝ) =
          (((B_e⁻¹ * B.map (Int.castRingHom ℚ)) i j : ℚ) : ℝ) := by
        intro i j
        have hcol_val := hBe_inv_B i j
        by_cases hj : ∃ t : Fin r, e t = j
        · obtain ⟨t, ht⟩ := hj
          have hex : ∃ t' : Fin r, e t' = j := ⟨t, ht⟩
          rw [dif_pos hex, he_inj (hex.choose_spec.trans ht.symm)] at hcol_val
          rw [hcol_val, ← ht, hH_e, hH_e]
          have hne : Fin.last r ≠ t.castSucc := (Fin.castSucc_ne_last t).symm
          simp only [hne, ↓reduceIte, Int.cast_zero, mul_zero, add_zero]
          by_cases hit : i = t
          · subst hit; simp
          · have hne' : i.castSucc ≠ t.castSucc := fun h => hit (Fin.castSucc_injective r h)
            simp [hit, hne']
        · rw [dif_neg hj] at hcol_val
          let l_n : Fin n := e_bar.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => by
            obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hm; exact hj ⟨t, ht⟩⟩⟩
          have hl_eq : col l_n = j := by simp [col, l_n]
          rw [hcol_val, hD_eq i l_n, ← hpq_lam, ← hl_eq, hH_c, hH_c]
          simp only [borderH, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]
          push_cast; ring
      -- Split on `t_star = 0` vs `1 ≤ t_star`!
      by_cases ht0 : t_star = 0
      · have hB_to_H_top : ∀ x : Fin s → ℝ, (∀ i, ∑ j, (B i j : ℝ) * x j = 0) →
            (∑ j, (H_sys (Fin.last r) j : ℝ) * x j = 0) →
            ∀ i : Fin r, ∑ j, (H_sys i.castSucc j : ℝ) * x j = 0 := by
          intro x hxB hx_bot i
          have hBe_x : ∑ j : Fin s, (((B_e⁻¹ * B.map (Int.castRingHom ℚ)) i j : ℚ) : ℝ) * x j = 0 := by
            calc ∑ j : Fin s, (((B_e⁻¹ * B.map (Int.castRingHom ℚ)) i j : ℚ) : ℝ) * x j
                = ∑ j : Fin s, (∑ t : Fin r, ((B_e⁻¹ i t : ℚ) : ℝ) * (B t j : ℝ)) * x j := by
                  apply Finset.sum_congr rfl; intro j _
                  have h1 : (B_e⁻¹ * B.map (Int.castRingHom ℚ)) i j = ∑ t : Fin r, B_e⁻¹ i t * (B t j : ℚ) := by
                    simp [Matrix.mul_apply]
                  rw [h1]; push_cast; rfl
              _ = ∑ t : Fin r, ((B_e⁻¹ i t : ℚ) : ℝ) * (∑ j : Fin s, (B t j : ℝ) * x j) := by
                  simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
                  apply Finset.sum_congr rfl; intro t _; apply Finset.sum_congr rfl; intro j _; ring
              _ = 0 := by simp_rw [hxB, mul_zero, Finset.sum_const_zero]
          have hcomb : ∑ j : Fin s, (((B_e⁻¹ * B.map (Int.castRingHom ℚ)) i j : ℚ) : ℝ) * x j =
              (∑ j : Fin s, (H_sys i.castSucc j : ℝ) * x j) +
              ((p : ℝ) / (q : ℝ)) * (u i : ℝ) * (∑ j : Fin s, (H_sys (Fin.last r) j : ℝ) * x j) := by
            simp_rw [← hH_comb i, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1; apply Finset.sum_congr rfl; intro j _; ring
          rw [hcomb, hx_bot, mul_zero, add_zero] at hBe_x
          exact hBe_x
        have ha_H0 : ∀ i' : Fin (r + 1), ∑ j : Fin s, H_sys i' j * a j = 0 := fun i' =>
          Fin.lastCases (by rw [ha_H_bot, ht0, mul_zero]) (fun i => by rw [ha_H_top i, ht0]; ring) i'
        exact caseC_t0 B c a hr ha_ker ha_nn ha_nz ha_atom hca H_sys hH_tu
          (fun z hz => hH_to_B_int z 0 (fun i => by simpa using hz i.castSucc) (by simpa using hz (Fin.last r)))
          hB_to_H_top ha_H0
      · have hr_H : ∃ e_H : Fin (r + 1) → Fin s, minor H_sys e_H ≠ 0 := by
          let e_H : Fin (r + 1) → Fin s := Fin.snoc e (col j₀_v)
          refine ⟨e_H, ?_⟩
          have htri : (H_sys.submatrix id e_H).BlockTriangular id := by
            intro i₁ i₂ hlt
            have hne_last : i₂ ≠ Fin.last r := fun h => by
              subst h; exact not_lt_of_ge (Fin.le_last i₁) hlt
            obtain ⟨t, ht⟩ := Fin.eq_castSucc_of_ne_last hne_last
            simp only [Matrix.submatrix_apply, id, e_H, ← ht, Fin.snoc_castSucc, hH_e]
            have hne : i₁ ≠ t.castSucc := by rw [ht]; exact ne_of_gt hlt
            simp [hne]
          have hdet : minor H_sys e_H = v j₀_v := by
            unfold minor
            rw [Matrix.det_of_isUpperTriangular htri]
            rw [Finset.prod_eq_single (Fin.last r)]
            · simp [e_H, hH_c, borderH]
            · intro i' _ hne
              obtain ⟨t, ht⟩ := Fin.eq_castSucc_of_ne_last hne
              simp [← ht, e_H, hH_e]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hdet]
          dsimp [v, sgn]; split_ifs <;> simp [hj₀_v]
        exact caseC_t_ne0 B c a ha_nn ha_atom hca hd hq_pos hq_le_d e he_abs u H_sys hr_H hH_tu
          hH_to_B_real hH_to_B_int hH_comb (by omega : 1 ≤ t_star) ha_H_bot ha_H_top
    · -- `u₀ = 0 ∧ v₀ = 0`: `D = D₀` is TU, so EVERY nonzero minor of `B` equals `d` → Case A!
      have hD0_tu : ∀ (k : ℕ) (I : Fin k → Fin r) (J : Fin k → Fin n), |(D₀.submatrix I J).det| ≤ 1 := by
        intro k I J
        have h := tu_decomp_induction k D₀ u₀ v₀ hlam1 hlam2 hD0_vals hu0_vals hv0_vals hdisj0
          (Or.inr ⟨hu0_zero, hv0_zero⟩) (by
            intro m I' J'
            have hmat : (Matrix.of fun i l => (D₀ i l : ℚ) + lam * (u₀ i : ℚ) * (v₀ l : ℚ)) = D := by
              ext i l; exact (hD_eq0 i l).symm
            rw [hmat]; exact hD_sub m I' J') (fun p => (I p).castSucc) (fun q => (J q).castSucc)
        have hsub : (borderH D₀ u₀ v₀).submatrix (fun p => (I p).castSucc) (fun q => (J q).castSucc) =
            D₀.submatrix I J := by ext p q; simp [borderH]
        rw [hsub] at h; exact h
      have huni : ∀ e' : Fin r → Fin s, minor B e' ≠ 0 → |minor B e'| = d := by
        intro e' he'
        let K : Matrix (Fin r) (Fin r) ℚ := B_e⁻¹ * (B.submatrix id e').map (Int.castRingHom ℚ)
        have hK_cols : ∀ q : Fin r,
            (∃ a' : Fin r, ∀ p : Fin r, K p q = if p = a' then 1 else 0) ∨
            (∃ b' : Fin n, ∀ p : Fin r, K p q = D p b') := by
          intro q
          rcases hpart (e' q) with ⟨i, hi⟩ | ⟨l, hl⟩
          · left; refine ⟨i, fun p => ?_⟩
            have hmul : B_e⁻¹ * B_e = 1 := Matrix.nonsing_inv_mul B_e hBe_unit
            have h1 := congrFun (congrFun hmul p) i
            simp only [K, B_e, Matrix.mul_apply, Matrix.one_apply, Matrix.map_apply, Matrix.submatrix_apply,
              id, ← hi] at h1 ⊢
            exact h1
          · right; refine ⟨l, fun p => ?_⟩
            simp only [K, D, Matrix.mul_apply, Matrix.map_apply, Matrix.submatrix_apply, id, ← hl]
        have hK_le1 : |K.det| ≤ 1 := by
          rcases det_cols_from_id_and_D D r id K Function.injective_id hK_cols with h0 | ⟨k, I, J, hk⟩
          · rw [h0, abs_zero]; norm_num
          · rw [hk]
            have hD_eq_D0 : D.submatrix I J = (D₀.submatrix I J).map (Int.castRingHom ℚ) := by
              ext p q; simp [hD_eq0, hu0_zero, hv0_zero]
            rw [hD_eq_D0]
            have hmap : ((D₀.submatrix I J).map (Int.castRingHom ℚ)).det = ((D₀.submatrix I J).det : ℚ) := by
              simpa using (RingHom.map_det (Int.castRingHom ℚ) (D₀.submatrix I J)).symm
            rw [hmap]; exact_mod_cast hD0_tu k I J
        have hK_det : |K.det| * (d : ℚ) = |(minor B e' : ℚ)| := by
          have h1 : K.det = (minor B e : ℚ)⁻¹ * (minor B e' : ℚ) := by
            rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hBe_det]
            congr 1; simpa [minor] using (RingHom.map_det (Int.castRingHom ℚ) (B.submatrix id e')).symm
          have habs_e : |(minor B e : ℚ)| = (d : ℚ) := by exact_mod_cast he_abs
          rw [h1, abs_mul, abs_inv, habs_e, mul_comm (d : ℚ)⁻¹ _, mul_assoc, inv_mul_cancel₀ hdQ.ne', mul_one]
        rcases h2 e' he' with hEq | hEq
        · exact hEq
        · exfalso
          have hEqQ : |(minor B e' : ℚ)| = (f : ℚ) := by exact_mod_cast hEq
          rw [hEqQ] at hK_det
          have hdfQ : (d : ℚ) < (f : ℚ) := by exact_mod_cast hdf
          nlinarith
      exact caseA_unimodular B c a hr ha_ker ha_nn ha_nz ha_atom hca hd huni
  · push Not at hex_d
    have huni_f : ∀ e : Fin r → Fin s, minor B e ≠ 0 → |minor B e| = f := fun e he =>
      (h2 e he).resolve_left (hex_d e)
    exact caseA_unimodular B c a hr ha_ker ha_nn ha_nz ha_atom hca (by omega) huni_f

/-! ### Section 6: Main Theorem `g-ip-proximity-delta-minus-1.R2.H2.R1.H3` -/

private theorem main : OMA.R_g_ip_proximity_delta_minus_1_R2_H2_R1.H3 := by
  dsimp only [OMA.R_g_ip_proximity_delta_minus_1_R2_H2_R1.H3]
  intro r s B c _hr2 _hs4 ⟨d₀, f₀, h2₀⟩ hr a ⟨ha_ker, ha_nn, ha_nz, ha_atom⟩ hca
  -- Reduce to canonical `0 < d ≤ f` (or single magnitude `d`)!
  have ⟨e₀, he₀⟩ := hr
  have hex_pos : ∃ d f : ℤ, 0 < d ∧ d ≤ f ∧ ∀ e, minor B e ≠ 0 → |minor B e| = d ∨ |minor B e| = f := by
    by_cases h1 : ∀ e, minor B e ≠ 0 → |minor B e| = |minor B e₀|
    · exact ⟨|minor B e₀|, |minor B e₀|, abs_pos.mpr he₀, le_rfl, fun e he => Or.inl (h1 e he)⟩
    · push Not at h1
      obtain ⟨e₁, he₁, hne⟩ := h1
      have hmin_pos : 0 < min |minor B e₀| |minor B e₁| := lt_min (abs_pos.mpr he₀) (abs_pos.mpr he₁)
      refine ⟨min |minor B e₀| |minor B e₁|, max |minor B e₀| |minor B e₁|, hmin_pos, min_le_max, ?_⟩
      intro e he
      rcases h2₀ e₀ he₀ with h0 | h0 <;> rcases h2₀ e₁ he₁ with h1' | h1'
      · exact absurd (h0.trans h1'.symm) hne.symm
      · rcases h2₀ e he with heq | heq
        · rw [heq, ← h0]; rcases le_total |minor B e₀| |minor B e₁| with hle | hle
          · left; exact (min_eq_left hle).symm
          · right; exact (max_eq_left hle).symm
        · rw [heq, ← h1']; rcases le_total |minor B e₀| |minor B e₁| with hle | hle
          · right; exact (max_eq_right hle).symm
          · left; exact (min_eq_right hle).symm
      · rcases h2₀ e he with heq | heq
        · rw [heq, ← h1']; rcases le_total |minor B e₀| |minor B e₁| with hle | hle
          · right; exact (max_eq_right hle).symm
          · left; exact (min_eq_right hle).symm
        · rw [heq, ← h0]; rcases le_total |minor B e₀| |minor B e₁| with hle | hle
          · left; exact (min_eq_left hle).symm
          · right; exact (max_eq_left hle).symm
      · exact absurd (h0.trans h1'.symm) hne.symm
  obtain ⟨d, f, hd, hdf_le, h2⟩ := hex_pos
  have hgoal : ∃ E, c ⬝ᵥ a ≤ |minor (augment c B) E| := by
    by_cases hdf_eq : d = f
    · exact caseA_unimodular B c a hr ha_ker ha_nn ha_nz ha_atom hca hd
        (fun e he => by rcases h2 e he with h | h; exact h; rw [← hdf_eq] at h; exact h)
    · have hdf : d < f := lt_of_le_of_ne hdf_le hdf_eq
      by_cases hf2d : f = 2 * d
      · exact caseB_bimodular B c a hr ha_ker ha_nn ha_nz ha_atom hca hd fun e => by
          by_cases he : minor B e = 0
          · left; simp [he]
          · rcases h2 e he with h | h
            · right; left; exact h
            · right; right; rw [← hf2d]; exact h
      · exact caseC_nonbimodular B c a hr ha_ker ha_nn ha_nz ha_atom hca hd hdf hf2d h2
  exact hgoal

end OMA.IPProximityR2H2R1H3

theorem OMA.solution : OMA.R_g_ip_proximity_delta_minus_1_R2_H2_R1.H3 :=
  OMA.IPProximityR2H2R1H3.main
