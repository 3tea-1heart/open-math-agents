import OMAReductions.R_g_ip_proximity_delta_minus_1_R2
import Mathlib

-- Credit: @Qwert-ly
-- First remove light bases and kernels of dimension at most one.
-- The first three obligations collect the row, plane and two-size arguments.
-- The last is the normalized estimate on the remaining heavy bases.
namespace OMA.R_g_ip_proximity_delta_minus_1_R2_H3_R1

open OMA.S_g_ip_proximity_delta_minus_1

-- One row, with at least two independent kernel directions.
def H1 : Prop :=
  ∀ (r s g D : ℕ) (B : Matrix (Fin r) (Fin s) ℤ) (c : Fin s → ℤ),
    0 < g → g ≤ D → (∃ e, minor B e ≠ 0) →
      (∀ e, (g : ℤ) * |minor B e| ≤ D) →
      (∀ e, |minor (Matrix.of (Fin.cons c (fun i => B i))) e| ≤ D) →
    ∀ v : Fin s → ℝ, (∀ i, ∑ j, (B i j : ℝ) * v j = 0) →
      (∀ d : Fin s → ℝ, (∀ i, ∑ j, (B i j : ℝ) * d j = 0) →
        (∀ j, (∃ a : ℤ, v j = a) → d j = 0) → d = 0) →
      (∀ x : Fin s → ℤ, (∀ i, ∑ j, B i j * x j = 0) →
        (∀ j, ⌊min 0 (v j)⌋ ≤ x j ∧ x j ≤ ⌈max 0 (v j)⌉) → x = 0) →
      r = 1 → r + 2 ≤ s →
      (∑ j, (c j : ℝ) * v j) ≤ (D : ℝ) - g

-- The planar kernel case.
def H2 : Prop :=
  ∀ (r s g D : ℕ) (B : Matrix (Fin r) (Fin s) ℤ) (c : Fin s → ℤ),
    0 < g → g ≤ D → (∃ e, minor B e ≠ 0) →
      (∀ e, (g : ℤ) * |minor B e| ≤ D) →
      (∀ e, |minor (Matrix.of (Fin.cons c (fun i => B i))) e| ≤ D) →
    ∀ v : Fin s → ℝ, (∀ i, ∑ j, (B i j : ℝ) * v j = 0) →
      (∀ d : Fin s → ℝ, (∀ i, ∑ j, (B i j : ℝ) * d j = 0) →
        (∀ j, (∃ a : ℤ, v j = a) → d j = 0) → d = 0) →
      (∀ x : Fin s → ℤ, (∀ i, ∑ j, B i j * x j = 0) →
        (∀ j, ⌊min 0 (v j)⌋ ≤ x j ∧ x j ≤ ⌈max 0 (v j)⌉) → x = 0) →
      2 ≤ r → s = r + 2 →
      (∑ j, (c j : ℝ) * v j) ≤ (D : ℝ) - g

-- Two possible nonzero minor magnitudes in either matrix.
def H3 : Prop :=
  ∀ (r s g D : ℕ) (B : Matrix (Fin r) (Fin s) ℤ) (c : Fin s → ℤ),
    0 < g → g ≤ D → (∃ e, minor B e ≠ 0) →
      (∀ e, (g : ℤ) * |minor B e| ≤ D) →
      (∀ e, |minor (Matrix.of (Fin.cons c (fun i => B i))) e| ≤ D) →
    ∀ v : Fin s → ℝ, (∀ i, ∑ j, (B i j : ℝ) * v j = 0) →
      (∀ d : Fin s → ℝ, (∀ i, ∑ j, (B i j : ℝ) * d j = 0) →
        (∀ j, (∃ a : ℤ, v j = a) → d j = 0) → d = 0) →
      (∀ x : Fin s → ℤ, (∀ i, ∑ j, B i j * x j = 0) →
        (∀ j, ⌊min 0 (v j)⌋ ≤ x j ∧ x j ≤ ⌈max 0 (v j)⌉) → x = 0) →
      2 ≤ r → r + 3 ≤ s →
      ((∃ q : ℤ, 0 < q ∧ ∀ f, |minor B f| = 0 ∨ |minor B f| = q ∨ |minor B f| = 2 * q) ∨
       (∃ q : ℤ, 0 < q ∧ ∀ f,
         |minor (Matrix.of (Fin.cons c (fun i => B i))) f| = 0 ∨
         |minor (Matrix.of (Fin.cons c (fun i => B i))) f| = q ∨
         |minor (Matrix.of (Fin.cons c (fun i => B i))) f| = 2 * q)) →
      (∑ j, (c j : ℝ) * v j) ≤ (D : ℝ) - g

-- Normalize by the largest basis determinant. Every basis fails the mass test.
def H4 : Prop :=
  ∀ (r s D : ℕ) (B : Matrix (Fin r) (Fin s) ℤ) (c : Fin s → ℤ) (δ : ℤ),
    2 ≤ r → r + 3 ≤ s → 3 ≤ δ → (∀ f, |minor B f| ≤ δ) →
    (∀ f, |minor (Matrix.of (Fin.cons c (fun i => B i))) f| ≤ D) →
    ¬ ((∃ q : ℤ, 0 < q ∧ ∀ f, |minor B f| = 0 ∨ |minor B f| = q ∨ |minor B f| = 2 * q) ∨
       (∃ q : ℤ, 0 < q ∧ ∀ f,
         |minor (Matrix.of (Fin.cons c (fun i => B i))) f| = 0 ∨
         |minor (Matrix.of (Fin.cons c (fun i => B i))) f| = q ∨
         |minor (Matrix.of (Fin.cons c (fun i => B i))) f| = 2 * q)) →
    ∀ v : Fin s → ℝ, (∀ i, ∑ j, (B i j : ℝ) * v j = 0) →
      (∀ x : Fin s → ℤ, (∀ i, ∑ j, B i j * x j = 0) →
        (∀ j, ⌊min 0 (v j)⌋ ≤ x j ∧ x j ≤ ⌈max 0 (v j)⌉) → x = 0) →
    ∀ e : Fin r → Fin s, 2 ≤ |minor B e| →
      (∀ j ∈ Finset.univ \ Finset.univ.image e, ∃ a : ℤ, v j = a) →
      (∀ k, ∃ a : ℤ, (minor B e : ℝ) * v k = a) →
      (∀ f, minor B f ≠ 0 →
        |(minor B f : ℝ)| - 1 < ∑ j ∈ Finset.univ \ Finset.univ.image f, |v j|) →
      (δ : ℝ) * (∑ j, (c j : ℝ) * v j) ≤ ((δ : ℝ) - 1) * D

variable {r s : ℕ}

variable {B : Matrix (Fin r) (Fin s) ℤ}
variable {e : Fin r → Fin s} {f : Fin (r + 1) → Fin s}
variable {v : Fin s → ℝ}

lemma mem_out {j : Fin s} : j ∈ (Finset.univ \ Finset.univ.image e) ↔ j ∉ Set.range e := by
  simp [Set.mem_range]

lemma minor_inj (he : minor B e ≠ 0) : Function.Injective e := by
  intro i j h
  by_contra hh
  apply he
  unfold minor
  apply Matrix.det_zero_of_column_eq hh
  intro k
  simp [h]

lemma outside_card (he : minor B e ≠ 0) : ((Finset.univ \ Finset.univ.image e)).card = s - r := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_image_of_injective _ (minor_inj he)]
  simp

lemma cof0 (B : Matrix (Fin r) (Fin s) ℤ) (e : Fin r → Fin s) (j : Fin s) :
    ((-1 : ℤ) ^ (0 : Fin (r + 1)).val * minor B ((Fin.cons j e : Fin (r + 1) → Fin s) ∘ (0 : Fin (r + 1)).succAbove)) = minor B e := by
  have h : (Fin.cons j e : Fin (r + 1) → Fin s) ∘ Fin.succ = e := by
    funext i
    simp
  simp [h]

lemma step_at (hf : Function.Injective f) (B : Matrix (Fin r) (Fin s) ℤ)
    (i : Fin (r + 1)) : (∑ l : Fin (r + 1), if f l = (f i) then (-1 : ℤ) ^ l.val * minor B (f ∘ l.succAbove) else 0) = ((-1 : ℤ) ^ i.val * minor B (f ∘ i.succAbove)) := by
  simp [hf.eq_iff]

lemma step_zero {k : Fin s} (hk : k ∉ Set.range f) (B : Matrix (Fin r) (Fin s) ℤ) :
    (∑ l : Fin (r + 1), if f l = k then (-1 : ℤ) ^ l.val * minor B (f ∘ l.succAbove) else 0) = 0 := by
  have h : ∀ i, f i ≠ k := fun i hi => hk ⟨i, hi⟩
  simp [h]

lemma step_price (B : Matrix (Fin r) (Fin s) ℤ) (c : Fin s → ℤ)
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

lemma step_ker (B : Matrix (Fin r) (Fin s) ℤ) (f : Fin (r + 1) → Fin s) :
    ∀ i, ∑ j, B i j * (∑ l : Fin (r + 1), if f l = j then (-1 : ℤ) ^ l.val * minor B (f ∘ l.succAbove) else 0) = 0 := by
  intro i
  rw [step_price B (B i) f]
  unfold minor
  apply Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i)
  funext j
  simp

lemma step_ker_real (B : Matrix (Fin r) (Fin s) ℤ) (f : Fin (r + 1) → Fin s) :
    ∀ i, ∑ j, (B i j : ℝ) * (((∑ l : Fin (r + 1), if f l = j then (-1 : ℤ) ^ l.val * minor B (f ∘ l.succAbove) else 0 : ℤ) : ℝ)) = 0 := by
  intro i
  exact_mod_cast step_ker B f i

lemma border_eq (B : Matrix (Fin r) (Fin s) ℤ) (c : Fin s → ℤ)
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

lemma border_zero (B : Matrix (Fin r) (Fin s) ℤ) (c : Fin s → ℤ)
    (e : Fin r → Fin s) {j : Fin s} (hj : j ∈ Set.range e) :
    minor (Matrix.of (Fin.cons c (fun i => B i))) (Fin.cons j e) = 0 := by
  obtain ⟨i, rfl⟩ := hj
  unfold minor
  apply Matrix.det_zero_of_column_eq (Fin.succ_ne_zero i)
  intro k
  simp

lemma cramer_sum (hv : ∀ i, ∑ j, (B i j : ℝ) * v j = 0) (c : Fin s → ℤ) (e : Fin r → Fin s) :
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

lemma coord_sum (hv : ∀ i, ∑ j, (B i j : ℝ) * v j = 0) (e : Fin r → Fin s) (k : Fin s) :
    (minor B e : ℝ) * v k =
      ∑ j ∈ (Finset.univ \ Finset.univ.image e), ((∑ l : Fin (r + 1), if (Fin.cons j e : Fin (r + 1) → Fin s) l = k then (-1 : ℤ) ^ l.val * minor B ((Fin.cons j e : Fin (r + 1) → Fin s) ∘ l.succAbove) else 0 : ℤ) : ℝ) * v j := by
  let a : Fin s → ℤ := fun i => if i = k then 1 else 0
  have h (j : Fin s) : minor ((Matrix.of (Fin.cons a (fun i => B i)))) (Fin.cons j e) = (∑ l : Fin (r + 1), if (Fin.cons j e : Fin (r + 1) → Fin s) l = k then (-1 : ℤ) ^ l.val * minor B ((Fin.cons j e : Fin (r + 1) → Fin s) ∘ l.succAbove) else 0) := by
    rw [← step_price]
    simp [a]
  have t := cramer_sum hv a e
  simp_rw [h] at t
  simpa [a] using t

lemma clear_denom (hv : ∀ i, ∑ j, (B i j : ℝ) * v j = 0) (hin : ∀ j ∈ (Finset.univ \ Finset.univ.image e), (∃ a : ℤ, (v j) = a)) (k : Fin s) :
    (∃ a : ℤ, ((minor B e : ℝ) * v k) = a) := by
  rw [coord_sum hv e k]
  let u : Fin s → ℤ := fun j => ⌊v j⌋
  have eq : ∀ j ∈ (Finset.univ \ Finset.univ.image e), v j = (u j : ℝ) := by
    intro j hj
    obtain ⟨a, ha⟩ := hin j hj
    simp [u, ha]
  refine ⟨∑ j ∈ (Finset.univ \ Finset.univ.image e), (∑ l : Fin (r + 1), if (Fin.cons j e : Fin (r + 1) → Fin s) l = k then (-1 : ℤ) ^ l.val * minor B ((Fin.cons j e : Fin (r + 1) → Fin s) ∘ l.succAbove) else 0) * u j, ?_⟩
  simp only [Int.cast_sum, Int.cast_mul]
  exact Finset.sum_congr rfl fun j hj => by rw [eq j hj]

lemma whole_neg {x : ℝ} (h : (∃ a : ℤ, (-x) = a)) : (∃ a : ℤ, x = a) := by
  obtain ⟨z, hz⟩ := h
  exact ⟨-z, by rw [Int.cast_neg, ← hz, neg_neg]⟩

lemma whole_of_unit (hv : ∀ i, ∑ j, (B i j : ℝ) * v j = 0) (hin : ∀ j ∈ (Finset.univ \ Finset.univ.image e), (∃ a : ℤ, (v j) = a))
    (he : |minor B e| = 1) : ∀ k, (∃ a : ℤ, (v k) = a) := by
  intro k
  have h := clear_denom hv hin k
  rcases le_total 0 (minor B e) with hpos | hneg
  · rw [abs_of_nonneg hpos] at he
    simpa [he] using h
  · rw [abs_of_nonpos hneg, neg_eq_iff_eq_neg] at he
    apply whole_neg
    simpa [he] using h

lemma whole_zero (hv : ∀ i, ∑ j, (B i j : ℝ) * v j = 0) (ha : ∀ x : Fin s → ℤ, (∀ i, ∑ j, B i j * x j = 0) →
    (∀ j, ⌊min 0 (v j)⌋ ≤ x j ∧ x j ≤ ⌈max 0 (v j)⌉) → x = 0) (hi : ∀ j, (∃ a : ℤ, (v j) = a)) : v = 0 := by
  choose w hw using hi
  have kw : ∀ i, ∑ j, B i j * w j = 0 := by
    intro i
    have h := hv i
    simp_rw [hw] at h
    exact_mod_cast h
  have wz := ha w kw (by
    intro j
    rw [hw j]
    constructor
    · exact (Int.floor_le_floor (min_le_right _ _)).trans_eq (Int.floor_intCast _)
    · exact (Int.ceil_intCast (w j) (R := ℝ)).symm.le.trans
        (Int.ceil_le_ceil (le_max_right _ _)))
  funext j
  simp [hw, wz]

lemma out_exchange {j : Fin s} {i : Fin (r + 1)} {k : Fin s}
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

lemma complete_basis (hr : ∃ e, minor B e ≠ 0) (hi : ∀ d : Fin s → ℝ, (∀ i, ∑ j, (B i j : ℝ) * d j = 0) →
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

lemma basis_bound {g D : ℕ} (c : Fin s → ℤ)
    (hb : ∀ e, (g : ℤ) * |minor B e| ≤ D)
    (hc : ∀ f, |minor (Matrix.of (Fin.cons c (fun i => B i))) f| ≤ (D : ℤ))
    (hv : ∀ i, ∑ j, (B i j : ℝ) * v j = 0) (he : minor B e ≠ 0)
    (hm : (∑ j ∈ (Finset.univ \ Finset.univ.image e), |v j|) ≤ |(minor B e : ℝ)| - 1) :
    (∑ j, (c j : ℝ) * v j) ≤ (D : ℝ) - g := by
  have hd : (0 : ℝ) < |(minor B e : ℝ)| := abs_pos.mpr (by exact_mod_cast he)
  have ht : (g : ℝ) * |(minor B e : ℝ)| ≤ D := by exact_mod_cast hb e
  apply le_of_mul_le_mul_left _ hd
  calc
    _ ≤ |(minor B e : ℝ)| * |∑ j, (c j : ℝ) * v j| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hd.le
    _ = |∑ j ∈ (Finset.univ \ Finset.univ.image e), (minor (Matrix.of (Fin.cons c (fun i => B i))) (Fin.cons j e) : ℝ) * v j| := by
      rw [← abs_mul, cramer_sum hv c e]
    _ ≤ ∑ j ∈ (Finset.univ \ Finset.univ.image e), |(minor (Matrix.of (Fin.cons c (fun i => B i))) (Fin.cons j e) : ℝ) * v j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ (D : ℝ) * ∑ j ∈ (Finset.univ \ Finset.univ.image e), |v j| := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      exact_mod_cast hc (Fin.cons j e)
    _ ≤ (D : ℝ) * (|(minor B e : ℝ)| - 1) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ ≤ _ := by linarith only [ht]

lemma scale_kernel {x : Fin s → ℝ} (hx : ∀ i, ∑ j, (B i j : ℝ) * x j = 0) (t : ℝ) :
    ∀ i, ∑ j, (B i j : ℝ) * (t * x j) = 0 := by
  intro i
  calc
    _ = t * ∑ j, (B i j : ℝ) * x j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = 0 := by rw [hx i, mul_zero]

lemma inside_zero {x : Fin s → ℝ} (ha : ∀ x : Fin s → ℤ, (∀ i, ∑ j, B i j * x j = 0) →
    (∀ j, ⌊min 0 (v j)⌋ ≤ x j ∧ x j ≤ ⌈max 0 (v j)⌉) → x = 0) (hx : ∀ i, ∑ j, (B i j : ℝ) * x j = 0)
    (hw : ∀ j, (∃ a : ℤ, (x j) = a))
    (hm : ∀ j, (⌊min 0 (v j)⌋ : ℝ) ≤ x j ∧ x j ≤ (⌈max 0 (v j)⌉ : ℝ)) :
    x = 0 := by
  choose w he using hw
  have kw : ∀ i, ∑ j, B i j * w j = 0 := by
    intro i
    have h := hx i
    simp_rw [he] at h
    exact_mod_cast h
  have h0 := ha w kw (by
    intro j
    have h := hm j
    rw [he] at h
    exact_mod_cast h)
  funext j
  rw [he, h0]
  simp

lemma one_outside {j : Fin s} {g D : ℕ} (c : Fin s → ℤ)
    (hb : ∀ e, (g : ℤ) * |minor B e| ≤ D)
    (hc : ∀ f, |minor (Matrix.of (Fin.cons c (fun i => B i))) f| ≤ (D : ℤ))
    (hv : ∀ i, ∑ j, (B i j : ℝ) * v j = 0) (ha : ∀ x : Fin s → ℤ, (∀ i, ∑ j, B i j * x j = 0) →
    (∀ j, ⌊min 0 (v j)⌋ ≤ x j ∧ x j ≤ ⌈max 0 (v j)⌉) → x = 0) (he : minor B e ≠ 0)
    (hin : ∀ j ∈ (Finset.univ \ Finset.univ.image e), (∃ a : ℤ, (v j) = a))
    (hj : j ∈ (Finset.univ \ Finset.univ.image e)) (hs : ∀ k ∈ (Finset.univ \ Finset.univ.image e), k ≠ j → v k = 0) :
    (∑ k, (c k : ℝ) * v k) ≤ (D : ℝ) - g := by
  have eh (k : Fin s) :
      (minor B e : ℝ) * v k = ((∑ l : Fin (r + 1), if (Fin.cons j e : Fin (r + 1) → Fin s) l = k then (-1 : ℤ) ^ l.val * minor B ((Fin.cons j e : Fin (r + 1) → Fin s) ∘ l.succAbove) else 0 : ℤ) : ℝ) * v j := by
    rw [coord_sum hv e k, Finset.sum_eq_single_of_mem j hj]
    intro l hl hne
    rw [hs l hl hne, mul_zero]
  have hsmall : |v j| < |(minor B e : ℝ)| := by
    by_contra! hlarge
    have hm : (minor B e : ℝ) ≠ 0 := by exact_mod_cast he
    have hpos := (abs_pos.mpr hm).trans_le hlarge
    have hn := abs_pos.mp hpos
    let t := |(minor B e : ℝ)| / |v j|
    have ht : 0 < t := div_pos (abs_pos.mpr hm) hpos
    have ht' : t ≤ 1 := (div_le_one hpos).mpr hlarge
    have hwhole (k : Fin s) : (∃ a : ℤ, (t * v k) = a) := by
      let w := (∑ l : Fin (r + 1), if (Fin.cons j e : Fin (r + 1) → Fin s) l = k then (-1 : ℤ) ^ l.val * minor B ((Fin.cons j e : Fin (r + 1) → Fin s) ∘ l.succAbove) else 0)
      have h : |t * v k| = |(w : ℝ)| := by
        rw [abs_mul, abs_of_pos ht]
        unfold t
        rw [div_mul_eq_mul_div, div_eq_iff hpos.ne', ← abs_mul, ← abs_mul]
        exact congrArg abs (eh k)
      rcases (abs_eq_abs.mp h) with h' | h'
      · exact ⟨w, h'⟩
      · exact ⟨-w, by rw [Int.cast_neg]; exact h'⟩
    have hz : (fun k => t * v k) = 0 := by
      apply inside_zero ha (scale_kernel hv t) hwhole
      intro k
      refine ⟨(Int.floor_le _).trans ?_, le_trans ?_ (Int.le_ceil _)⟩
      · rcases le_total 0 (v k) with hk | hk
        · exact (min_le_left _ _).trans (mul_nonneg ht.le hk)
        · exact (min_le_right _ _).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr ht') (neg_nonneg.mpr hk)])
      · rcases le_total 0 (v k) with hk | hk
        · exact le_trans (by nlinarith [mul_nonneg (sub_nonneg.mpr ht') hk] :
            t * v k ≤ v k) (le_max_right _ _)
        · exact (mul_nonpos_of_nonneg_of_nonpos ht.le hk).trans (le_max_left _ _)
    exact (mul_ne_zero ht.ne' hn) (congrFun hz j)
  apply basis_bound c hb hc hv he
  rw [Finset.sum_eq_single_of_mem j hj]
  · obtain ⟨a, ha'⟩ := hin j hj
    rw [ha'] at hsmall ⊢
    have h : |a| < |minor B e| := by exact_mod_cast hsmall
    have h' : |a| ≤ |minor B e| - 1 := by omega
    exact_mod_cast h'
  · intro k hk hne
    rw [hs k hk hne, abs_zero]

lemma codim_one {g D : ℕ} (c : Fin s → ℤ)
    (hr : ∃ e, minor B e ≠ 0)
    (hb : ∀ e, (g : ℤ) * |minor B e| ≤ D)
    (hc : ∀ f, |minor (Matrix.of (Fin.cons c (fun i => B i))) f| ≤ (D : ℤ))
    (hv : ∀ i, ∑ j, (B i j : ℝ) * v j = 0) (hi : ∀ d : Fin s → ℝ, (∀ i, ∑ j, (B i j : ℝ) * d j = 0) →
    (∀ j, (∃ a : ℤ, v j = a) → d j = 0) → d = 0) (ha : ∀ x : Fin s → ℤ, (∀ i, ∑ j, B i j * x j = 0) →
    (∀ j, ⌊min 0 (v j)⌋ ≤ x j ∧ x j ≤ ⌈max 0 (v j)⌉) → x = 0)
    (hs : s ≤ r + 1) :
    (∑ j, (c j : ℝ) * v j) ≤ (D : ℝ) - g := by
  obtain ⟨e, he, hin⟩ := complete_basis hr hi
  have hcard : ((Finset.univ \ Finset.univ.image e)).card ≤ 1 := by rw [outside_card he]; omega
  by_cases h : ((Finset.univ \ Finset.univ.image e)).Nonempty
  · obtain ⟨j, hj⟩ := h
    exact one_outside c hb hc hv ha he hin hj
      (fun k hk hne => (hne (Finset.card_le_one.mp hcard k hk j hj)).elim)
  · apply basis_bound c hb hc hv he
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty, sub_nonneg]
    have hp : 1 ≤ |minor B e| := by
      have hh := abs_pos.mpr he
      omega
    exact_mod_cast hp

theorem main : H1 → H2 → H3 → H4 → OMA.R_g_ip_proximity_delta_minus_1_R2.H3 := by
  intro row plane duo core r s g D B c hg hle hr hb hc v hv hi ha
  have hgd : (g : ℝ) ≤ D := by exact_mod_cast hle
  by_cases hz : v = 0
  · simpa [hz] using sub_nonneg.mpr hgd
  obtain ⟨e, he, hin⟩ := complete_basis hr hi
  have hdet : 2 ≤ |minor B e| := by
    by_contra h
    have hu : |minor B e| = 1 := by have := abs_pos.mpr he; omega
    exact hz (whole_zero hv ha (whole_of_unit hv hin hu))
  have hrpos : 0 < r := by
    by_contra! h
    have : r = 0 := by omega
    subst r
    simp [minor] at hdet
  by_cases small : s ≤ r + 1
  · exact codim_one c hr hb hc hv hi ha small
  by_cases one : r = 1
  · exact row r s g D B c hg hle hr hb hc v hv hi ha one (by omega)
  have hr2 : 2 ≤ r := by omega
  by_cases two : s = r + 2
  · exact plane r s g D B c hg hle hr hb hc v hv hi ha hr2 two
  have hs : r + 3 ≤ s := by omega
  by_cases pair : (∃ q : ℤ, 0 < q ∧ ∀ f, |minor B f| = 0 ∨ |minor B f| = q ∨ |minor B f| = 2 * q) ∨
       (∃ q : ℤ, 0 < q ∧ ∀ f,
         |minor (Matrix.of (Fin.cons c (fun i => B i))) f| = 0 ∨
         |minor (Matrix.of (Fin.cons c (fun i => B i))) f| = q ∨
         |minor (Matrix.of (Fin.cons c (fun i => B i))) f| = 2 * q)
  · exact duo r s g D B c hg hle hr hb hc v hv hi ha hr2 hs pair
  obtain ⟨b, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun f => |minor B f|) ⟨e, Finset.mem_univ _⟩
  have hbound : ∀ f, |minor B f| ≤ |minor B b| := fun f => hmax f (Finset.mem_univ _)
  have hbig : 3 ≤ |minor B b| := by
    by_contra h
    apply pair
    left
    refine ⟨1, by norm_num, fun f => ?_⟩
    have := hbound f
    have := abs_nonneg (minor B f)
    omega
  by_cases light : ∃ f, minor B f ≠ 0 ∧
      (∑ j ∈ Finset.univ \ Finset.univ.image f, |v j|) ≤ |(minor B f : ℝ)| - 1
  · obtain ⟨f, hf, hmass⟩ := light
    exact basis_bound c hb hc hv hf hmass
  have h := core r s D B c |minor B b| hr2 hs hbig hbound hc pair v hv ha e hdet hin
    (clear_denom hv hin) (fun f hf => lt_of_not_ge fun hm => light ⟨f, hf, hm⟩)
  have hp : (0 : ℝ) < ↑|minor B b| := by exact_mod_cast (show 0 < |minor B b| by omega)
  have hd : (g : ℝ) * ↑|minor B b| ≤ D := by exact_mod_cast hb b
  apply le_of_mul_le_mul_left _ hp
  linarith only [h, hd]

end OMA.R_g_ip_proximity_delta_minus_1_R2_H3_R1
