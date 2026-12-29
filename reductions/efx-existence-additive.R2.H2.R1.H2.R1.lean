import OMAReductions.R_efx_existence_additive_R2_H2_R1
import Mathlib

-- Reduction efx-existence-additive.R2.H2.R1.H2.R1 of step efx-existence-additive.R2.H2.R1.H2
-- Credit: @winsid96

namespace OMA.R_efx_existence_additive_R2_H2_R1_H2_R1

open Finset

-- Each remaining range is a finite search for fixed m. The small range
-- with at most n goods is discharged directly below.
def H1 : Prop :=
  ∀ (n m : ℕ) (u : Fin n → Fin m → ℕ), 0 < n →
    (∀ i g, 0 < u i g ∧ u i g ≤ Nat.factorial m) →
    (∀ i, Function.Injective (fun A : Finset (Fin m) => ∑ g ∈ A, u i g)) →
    ∀ S : Finset (Fin m), n < S.card → S.card ≤ 2 * n →
    (¬ ∃ a ∈ S, ∃ b ∈ S, ∀ i, (∀ x ∈ S, u i a ≤ u i x) ∨ (∀ x ∈ S, u i b ≤ u i x)) →
    ∃ B : Fin n → Finset (Fin m),
      (∀ g, g ∈ S ↔ ∃ j, g ∈ B j) ∧
      (∀ g i j, g ∈ B i → g ∈ B j → i = j) ∧
      ∀ i j g, g ∈ B j → (∑ x ∈ (B j).erase g, u i x) ≤ ∑ x ∈ B i, u i x

def H2 : Prop :=
  ∀ (n m : ℕ) (u : Fin n → Fin m → ℕ), 0 < n →
    (∀ i g, 0 < u i g ∧ u i g ≤ Nat.factorial m) →
    (∀ i, Function.Injective (fun A : Finset (Fin m) => ∑ g ∈ A, u i g)) →
    ∀ S : Finset (Fin m), n < S.card → 2 * n < S.card →
    (¬ ∃ a ∈ S, ∃ b ∈ S, ∀ i, (∀ x ∈ S, u i a ≤ u i x) ∨ (∀ x ∈ S, u i b ≤ u i x)) →
    ∃ B : Fin n → Finset (Fin m),
      (∀ g, g ∈ S ↔ ∃ j, g ∈ B j) ∧
      (∀ g i j, g ∈ B i → g ∈ B j → i = j) ∧
      ∀ i j g, g ∈ B j → (∑ x ∈ (B j).erase g, u i x) ≤ ∑ x ∈ B i, u i x

variable {m : ℕ} {ι : Type}

-- A proper span leaves a direction in which all active rows are constant.
-- Unit rows ensure that one of the two signs can reach another constraint.
lemma free_direction (r : ι → Fin m → ℝ) (T : Finset ι)
    (unit : ∀ j, ∃ i, ∀ y : Fin m → ℝ, r i ⬝ᵥ y = y j)
    (h : Submodule.span ℝ (r '' (T : Set ι)) ≠ ⊤) :
    ∃ d : Fin m → ℝ, (∀ i ∈ T, r i ⬝ᵥ d = 0) ∧ ∃ i, 0 < r i ⬝ᵥ d := by
  obtain ⟨f, hf, hker⟩ := (Submodule.span ℝ (r '' (T : Set ι))).exists_le_ker_of_lt_top
    (lt_top_iff_ne_top.mpr h)
  obtain ⟨d, rfl⟩ := (dotProductEquiv ℝ (Fin m)).surjective f
  have zero : ∀ i ∈ T, r i ⬝ᵥ d = 0 := by
    intro i hi
    rw [dotProduct_comm]
    exact LinearMap.mem_ker.mp (hker (Submodule.subset_span ⟨i, hi, rfl⟩))
  have hd : d ≠ 0 := fun e => hf (by rw [e, map_zero])
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hd
  obtain ⟨i, hi⟩ := unit j
  rcases lt_or_gt_of_ne (show d j ≠ 0 from hj) with hj | hj
  · refine ⟨-d, fun k hk => ?_, i, ?_⟩
    · rw [dotProduct_neg, zero k hk, neg_zero]
    · rw [dotProduct_neg, hi]
      exact neg_pos.mpr hj
  · exact ⟨d, zero, i, by rw [hi]; exact hj⟩

-- Maximize the number of tight inequalities, then move to the first new
-- equality if the tight rows do not already span.
lemma tight_span [Fintype ι] (r : ι → Fin m → ℝ)
    (unit : ∀ j, ∃ i, ∀ y : Fin m → ℝ, r i ⬝ᵥ y = y j)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < r i ⬝ᵥ w) :
    ∃ x : Fin m → ℝ, (∀ i, 1 ≤ r i ⬝ᵥ x) ∧
      ∃ T : Finset ι, (∀ i ∈ T, r i ⬝ᵥ x = 1) ∧ Submodule.span ℝ (r '' (T : Set ι)) = ⊤ := by
  classical
  obtain ⟨D, hD⟩ := (Set.finite_range (fun i => 1 / (r i ⬝ᵥ w))).bddAbove
  have start : ∀ i, 1 ≤ r i ⬝ᵥ (D • w) := by
    intro i
    rw [dotProduct_smul, smul_eq_mul]
    exact (div_le_iff₀ (hw i)).mp (hD (Set.mem_range_self i))
  let T (x : Fin m → ℝ) := univ.filter fun i => r i ⬝ᵥ x = 1
  let C := (univ : Finset (Finset ι)).filter fun t =>
    ∃ x : Fin m → ℝ, (∀ i, 1 ≤ r i ⬝ᵥ x) ∧ T x = t
  have hC (x) (hx : ∀ i, 1 ≤ r i ⬝ᵥ x) : T x ∈ C :=
    mem_filter.mpr ⟨mem_univ _, x, hx, rfl⟩
  obtain ⟨t, ht, hmax⟩ := exists_max_image C Finset.card ⟨_, hC _ start⟩
  obtain ⟨x, hx, rfl⟩ := (mem_filter.mp ht).2
  refine ⟨x, hx, T x, fun i hi => (mem_filter.mp hi).2, ?_⟩
  by_contra h
  obtain ⟨d, hd, i, hi⟩ := free_direction r (T x) unit h
  let P := univ.filter fun k => 0 < r k ⬝ᵥ d
  let gap (k : ι) := (r k ⬝ᵥ x - 1) / (r k ⬝ᵥ d)
  obtain ⟨k, hk, hmin⟩ := exists_min_image P gap ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have pos : 0 < r k ⬝ᵥ d := (mem_filter.mp hk).2
  have step : 0 ≤ gap k := div_nonneg (sub_nonneg.mpr (hx k)) pos.le
  let y := x - gap k • d
  have move (j) : r j ⬝ᵥ y = r j ⬝ᵥ x - gap k * (r j ⬝ᵥ d) := by
    rw [show y = x - gap k • d from rfl, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hy (j) : 1 ≤ r j ⬝ᵥ y := by
    rw [move]
    rcases le_or_gt (r j ⬝ᵥ d) 0 with hj | hj
    · linarith only [hx j, mul_nonpos_of_nonneg_of_nonpos step hj]
    · have hb := (le_div_iff₀ hj).mp (hmin j (mem_filter.mpr ⟨mem_univ _, hj⟩))
      linarith only [hb]
  have grow : T x ⊂ T y := by
    constructor
    · intro j hj
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [move, hd j hj, mul_zero, sub_zero]
      exact (mem_filter.mp hj).2
    · intro hsub
      apply pos.ne'
      apply hd k
      apply hsub
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [move]
      unfold gap
      rw [div_mul_cancel₀ _ pos.ne', sub_sub_cancel]
  exact (card_lt_card grow).not_ge (hmax _ (hC y hy))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b6cac29eb1cfec51e169ef3eca793532607a994d/proofs/Arxiv.2610.08796.exists_isPolyTime_bayesNash.R2.H2.R1.H1.R1.H2.lean#L4905-L5232 (via LTS Wiki)
lemma select_rows (r : ι → Fin m → ℝ) (T : Finset ι)
    (h : Submodule.span ℝ (r '' (T : Set ι)) = ⊤) :
    ∃ σ : Fin m → ι, (∀ i, σ i ∈ T) ∧ LinearIndependent ℝ (fun i => r (σ i)) := by
  classical
  obtain ⟨s, hs, hb⟩ := exists_linearIndependent ℝ (r '' (T : Set ι))
  have span : Submodule.span ℝ s = ⊤ := by rw [hb.1, h]
  have fin : s.Finite := (T.finite_toSet.image r).subset hs
  let _ : Fintype s := fin.fintype
  let b : Module.Basis s ℝ (Fin m → ℝ) :=
    Module.Basis.mk hb.2 (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, span])
  have card : Fintype.card s = m := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  let e : Fin m ≃ s := (Fintype.equivFinOfCardEq card).symm
  have pick (i : Fin m) : ∃ k ∈ T, r k = (e i).1 := hs (e i).2
  choose σ hσ he using pick
  refine ⟨σ, hσ, ?_⟩
  rw [show (fun i => r (σ i)) = (fun v : s => v.1) ∘ e from funext he]
  exact hb.2.comp e e.injective

-- The denominator can be removed simultaneously from all the coordinates.
-- Replacing one column by ones still leaves all entries of absolute value ≤ 1.
lemma small_solution [Fintype ι] (A : ι → Fin m → ℤ)
    (bound : ∀ i j, |A i j| ≤ 1)
    (unit : ∀ j, ∃ i, ∀ y : Fin m → ℝ, (fun k => (A i k : ℝ)) ⬝ᵥ y = y j)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < (fun k => (A i k : ℝ)) ⬝ᵥ w) :
    ∃ u : Fin m → ℕ, (∀ j, 0 < u j ∧ u j ≤ Nat.factorial m) ∧
      ∀ i, 0 < (fun k => (A i k : ℝ)) ⬝ᵥ (fun j => (u j : ℝ)) := by
  let r := fun i k => (A i k : ℝ)
  obtain ⟨x, hx, T, ht, hs⟩ := tight_span r unit w hw
  obtain ⟨σ, hσ, hli⟩ := select_rows r T hs
  have xp (j) : 0 < x j := by
    obtain ⟨i, hi⟩ := unit j
    rw [← hi x]
    exact lt_of_lt_of_le zero_lt_one (hx i)
  let Z : Matrix (Fin m) (Fin m) ℤ := fun i j => A (σ i) j
  let M := Z.map (Int.castRingHom ℝ)
  have hM : IsUnit M := Matrix.linearIndependent_rows_iff_isUnit.mp hli
  have nz : M.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  have eq : M.mulVec x = fun _ => 1 := funext fun i => ht _ (hσ i)
  have cr : M.cramer (fun _ => 1) = M.det • x := by
    rw [← eq, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  let u := fun j => (Z.cramer (fun _ => 1) j).natAbs
  have same (j) : (u j : ℝ) = |M.det| * x j := by
    have cast : (Z.cramer (fun _ => 1) j : ℝ) = M.cramer (fun _ => 1) j := by
      rw [Matrix.cramer_apply, Matrix.cramer_apply]
      change (Int.castRingHom ℝ) _ = _
      rw [RingHom.map_det]
      change ((Z.updateCol j (fun _ => 1)).map (Int.castRingHom ℝ)).det = _
      rw [Matrix.map_updateCol]
      simp only [Function.comp_def, map_one, M]
    unfold u
    rw [Nat.cast_natAbs, Int.cast_abs, cast, cr, Pi.smul_apply, smul_eq_mul,
      abs_mul, abs_of_pos (xp j)]
  refine ⟨u, ?_, ?_⟩
  · intro j
    constructor
    · have hp : 0 < (u j : ℝ) := by rw [same]; exact mul_pos (abs_pos.mpr nz) (xp j)
      exact_mod_cast hp
    · have hdet := Matrix.det_le (A := Z.updateCol j (fun _ => 1))
        (abv := (AbsoluteValue.abs : AbsoluteValue ℤ ℤ)) (x := 1) (by
          intro i k
          change |Z.updateCol j (fun _ => 1) i k| ≤ 1
          rw [Matrix.updateCol_apply]
          split
          · simp
          · exact bound (σ i) k)
      rw [← Nat.cast_le (α := ℤ)]
      unfold u
      rw [Nat.cast_natAbs, Matrix.cramer_apply]
      simpa using hdet
  · intro i
    have hu : (fun j => (u j : ℝ)) = |M.det| • x := funext same
    rw [hu, dotProduct_smul, smul_eq_mul]
    exact mul_pos (abs_pos.mpr nz) (lt_of_lt_of_le zero_lt_one (hx i))

-- Index the system by ordered pairs of bundles. Comparison with the
-- empty bundle supplies each unit row, even when m = 1.
lemma bounded_row (w : Fin m → ℝ) (hp : ∀ j, 0 < w j) :
    ∃ u : Fin m → ℕ, (∀ j, 0 < u j ∧ u j ≤ Nat.factorial m) ∧
      ∀ A B : Finset (Fin m), (∑ j ∈ A, w j) < ∑ j ∈ B, w j →
        (∑ j ∈ A, u j) < ∑ j ∈ B, u j := by
  classical
  let I := {p : Finset (Fin m) × Finset (Fin m) // (∑ j ∈ p.1, w j) < ∑ j ∈ p.2, w j}
  let A (p : I) (j : Fin m) :=
    (if j ∈ p.val.2 then (1 : ℤ) else 0) - (if j ∈ p.val.1 then 1 else 0)
  have hA (p : I) (j) : |A p j| ≤ 1 := by
    unfold A
    split_ifs <;> norm_num
  have dot (p : I) (y : Fin m → ℝ) :
      (fun j => (A p j : ℝ)) ⬝ᵥ y = (∑ j ∈ p.val.2, y j) - ∑ j ∈ p.val.1, y j := by
    simp [dotProduct, A, sub_mul, ite_mul, sum_sub_distrib]
  have unit (j) : ∃ p : I, ∀ y : Fin m → ℝ, (fun k => (A p k : ℝ)) ⬝ᵥ y = y j := by
    refine ⟨⟨(∅, {j}), by simp [hp j]⟩, fun y => ?_⟩
    rw [dot]
    simp
  have hw (p : I) : 0 < (fun k => (A p k : ℝ)) ⬝ᵥ w := by
    rw [dot]
    exact sub_pos.mpr p.property
  obtain ⟨u, hu, h⟩ := small_solution A hA unit w hw
  refine ⟨u, hu, ?_⟩
  intro B C hBC
  have hlt := h ⟨(B, C), hBC⟩
  rw [dot, sub_pos] at hlt
  change (∑ j ∈ B, (u j : ℝ)) < ∑ j ∈ C, (u j : ℝ) at hlt
  exact_mod_cast hlt

lemma singletons {n : ℕ} (w : Fin n → Fin m → ℝ) (hp : ∀ i j, 0 < w i j)
    (S : Finset (Fin m)) (h : S.card ≤ n) :
    ∃ B : Fin n → Finset (Fin m),
      (∀ g, g ∈ S ↔ ∃ j, g ∈ B j) ∧
      (∀ g i j, g ∈ B i → g ∈ B j → i = j) ∧
      ∀ i j g, g ∈ B j → (∑ x ∈ B j, w i x) ≤ (∑ x ∈ B i, w i x) + w i g := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := ↥S) (β := Fin n) (by simpa using h)
  let B (j : Fin n) := S.filter fun g => ∃ hg : g ∈ S, f ⟨g, hg⟩ = j
  refine ⟨B, ?_, ?_, ?_⟩
  · intro g
    exact ⟨fun hg => ⟨_, mem_filter.mpr ⟨hg, hg, rfl⟩⟩,
      fun ⟨_, hg⟩ => (mem_filter.mp hg).1⟩
  · intro g i j hgi hgj
    obtain ⟨hi, ei⟩ := (mem_filter.mp hgi).2
    obtain ⟨hj, ej⟩ := (mem_filter.mp hgj).2
    exact ei.symm.trans ej
  · intro i j g hg
    have one : B j = {g} := by
      apply eq_singleton_iff_unique_mem.mpr
      refine ⟨hg, ?_⟩
      intro k hk
      obtain ⟨_, ek⟩ := (mem_filter.mp hk).2
      obtain ⟨_, eg⟩ := (mem_filter.mp hg).2
      exact congrArg Subtype.val (f.injective (ek.trans eg.symm))
    rw [one, sum_singleton]
    exact le_add_of_nonneg_left (sum_nonneg fun x _ => (hp i x).le)

theorem main : H1 → H2 → OMA.R_efx_existence_additive_R2_H2_R1.H2 := by
  intro small large n m w hn hp inj S _ _ pair
  rcases le_or_gt S.card n with few | many
  · exact singletons w hp S few
  choose u bound forward using fun i => bounded_row (w i) (hp i)
  have back (i) (A B : Finset (Fin m)) (h : (∑ g ∈ A, u i g) ≤ ∑ g ∈ B, u i g) :
      (∑ g ∈ A, w i g) ≤ ∑ g ∈ B, w i g :=
    le_of_not_gt fun hgt => h.not_gt (forward i B A hgt)
  have distinct (i) : Function.Injective (fun A : Finset (Fin m) => ∑ g ∈ A, u i g) := by
    intro A B e
    exact inj i (le_antisymm (back i A B e.le) (back i B A e.ge))
  have least (i a) (h : ∀ x ∈ S, u i a ≤ u i x) : ∀ x ∈ S, w i a ≤ w i x := by
    intro x hx
    simpa using back i {a} {x} (by simpa using h x hx)
  have diff : ¬ ∃ a ∈ S, ∃ b ∈ S, ∀ i, (∀ x ∈ S, u i a ≤ u i x) ∨
      (∀ x ∈ S, u i b ≤ u i x) := by
    rintro ⟨a, ha, b, hb, h⟩
    exact pair ⟨a, ha, b, hb, fun i => (h i).imp (least i a) (least i b)⟩
  obtain ⟨B, cover, disjoint, fair⟩ := (le_or_gt S.card (2 * n)).elim
    (fun h => small n m u hn bound distinct S many h diff)
    (fun h => large n m u hn bound distinct S many h diff)
  refine ⟨B, cover, disjoint, ?_⟩
  intro i j g hg
  rw [← sum_erase_add (B j) (w i) hg]
  exact add_le_add_left (back i _ _ (fair i j g hg)) _

end OMA.R_efx_existence_additive_R2_H2_R1_H2_R1
