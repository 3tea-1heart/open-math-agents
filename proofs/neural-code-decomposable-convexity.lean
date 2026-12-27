import OMAStatements.S_neural_code_decomposable_convexity
import Mathlib

namespace OMA_H_O
open OMA.S_neural_code_decomposable_convexity

/-- The working space: ambient coordinates, embedded coordinates, and a height. -/
abbrev FF (d2 d1 : ℕ) := (EuclideanSpace ℝ (Fin d2) × EuclideanSpace ℝ (Fin d1)) × ℝ

/-- A realization in a finite dimensional real normed space gives one in a Euclidean space. -/
lemma transport {n : ℕ} (C : Set (Finset (Fin n))) (F : Type) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (S : Fin n → Set F)
    (hS : ∀ σ : Finset (Fin n), σ ∈ C ↔ ∃ x : F, ∀ i, x ∈ S i ↔ i ∈ σ)
    (ho : ∀ i, IsOpen (S i) ∧ Convex ℝ (S i)) : IsConvexCode C := by
  let Φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) ≃L[ℝ] F :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin
  refine ⟨Module.finrank ℝ F, fun i => Φ ⁻¹' S i,
    ⟨fun i => (ho i).1.preimage Φ.continuous, ?_⟩, ?_⟩
  · intro σ
    rw [hS σ]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨Φ.symm x, fun i => ?_⟩
      rw [Set.mem_preimage, ContinuousLinearEquiv.apply_symm_apply]
      exact hx i
    · rintro ⟨x, hx⟩
      exact ⟨Φ x, fun i => hx i⟩
  · intro i x hx y hy a b ha hb hab
    show Φ (a • x + b • y) ∈ S i
    rw [map_add, map_smul, map_smul]
    exact (ho i).2 hx hy ha hb hab

/-- The open cone with apex at height 2 above `w`. -/
lemma cvxK {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [AddCommGroup B] [Module ℝ B]
    (w : A) (ρ : ℝ) : Convex ℝ {q : (A × B) × ℝ | ‖q.1.1 - w‖ < ρ * (2 - q.2)} := by
  intro x hx y hy a b ha hb hab
  have hx' : ‖x.1.1 - w‖ < ρ * (2 - x.2) := hx
  have hy' : ‖y.1.1 - w‖ < ρ * (2 - y.2) := hy
  show ‖a • x.1.1 + b • y.1.1 - w‖ < ρ * (2 - (a * x.2 + b * y.2))
  have h1 : a • (x.1.1 - w) + b • (y.1.1 - w) = a • x.1.1 + b • y.1.1 - (a + b) • w := by
    rw [smul_sub, smul_sub, add_smul]
    abel
  have e : a • x.1.1 + b • y.1.1 - w = a • (x.1.1 - w) + b • (y.1.1 - w) := by
    rw [h1, hab, one_smul]
  have h3 : ‖a • (x.1.1 - w) + b • (y.1.1 - w)‖ ≤ a * ‖x.1.1 - w‖ + b * ‖y.1.1 - w‖ := by
    calc ‖a • (x.1.1 - w) + b • (y.1.1 - w)‖
        ≤ ‖a • (x.1.1 - w)‖ + ‖b • (y.1.1 - w)‖ := norm_add_le _ _
      _ = a * ‖x.1.1 - w‖ + b * ‖y.1.1 - w‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have h4 : ρ * (2 - (a * x.2 + b * y.2)) = a * (ρ * (2 - x.2)) + b * (ρ * (2 - y.2)) := by
    have hb' : b = 1 - a := by linarith
    rw [hb']
    ring
  rw [e, h4]
  have hab' : 0 < a ∨ 0 < b := by
    by_contra h
    push_neg at h
    linarith [h.1, h.2]
  rcases hab' with h | h
  · nlinarith [mul_lt_mul_of_pos_left hx' h, mul_le_mul_of_nonneg_left hy'.le hb]
  · nlinarith [mul_lt_mul_of_pos_left hy' h, mul_le_mul_of_nonneg_left hx'.le ha]

lemma cvxY {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    {s : Set A} (hs : Convex ℝ s) : Convex ℝ {q : (A × B) × ℝ | q.1.1 ∈ s} := by
  intro x hx y hy a b ha hb hab
  exact hs (show x.1.1 ∈ s from hx) (show y.1.1 ∈ s from hy) ha hb hab

lemma cvxZ {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    {s : Set B} (hs : Convex ℝ s) : Convex ℝ {q : (A × B) × ℝ | q.1.2 ∈ s} := by
  intro x hx y hy a b ha hb hab
  exact hs (show x.1.2 ∈ s from hx) (show y.1.2 ∈ s from hy) ha hb hab

lemma cvxLt {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B] :
    Convex ℝ {q : (A × B) × ℝ | q.2 < 1} := by
  intro x hx y hy a b ha hb hab
  exact convex_Iio (1 : ℝ) (show x.2 ∈ Set.Iio (1 : ℝ) from hx)
    (show y.2 ∈ Set.Iio (1 : ℝ) from hy) ha hb hab

lemma cvxGt {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B] :
    Convex ℝ {q : (A × B) × ℝ | 1 < q.2} := by
  intro x hx y hy a b ha hb hab
  exact convex_Ioi (1 : ℝ) (show x.2 ∈ Set.Ioi (1 : ℝ) from hx)
    (show y.2 ∈ Set.Ioi (1 : ℝ) from hy) ha hb hab

def Kset {d2 d1 : ℕ} (w : EuclideanSpace ℝ (Fin d2)) (ρ : ℝ) : Set (FF d2 d1) :=
  {q | ‖q.1.1 - w‖ < ρ * (2 - q.2)}

/-- The regions of the glued realization. Below height 1 the ambient code lives in the slices
of the cone; from height 1 on the cone lies inside the regions of `ψ`, the other ambient regions
stop, and above height 1 the embedded code is switched on. -/
def SS {n d2 d1 : ℕ} (φ ψ : Finset (Fin n)) (U : Fin n → Set (EuclideanSpace ℝ (Fin d2)))
    (W : Fin n → Set (EuclideanSpace ℝ (Fin d1))) (w : EuclideanSpace ℝ (Fin d2)) (ρ : ℝ)
    (i : Fin n) : Set (FF d2 d1) :=
  if i ∈ φ then Kset w ρ ∩ ({q | q.1.2 ∈ W i} ∩ {q | 1 < q.2})
  else if i ∈ ψ then Kset w ρ ∩ {q | q.1.1 ∈ U i}
  else Kset w ρ ∩ ({q | q.1.1 ∈ U i} ∩ {q | q.2 < 1})

lemma mem_SS_phi {n d2 d1 : ℕ} {φ ψ : Finset (Fin n)}
    {U : Fin n → Set (EuclideanSpace ℝ (Fin d2))} {W : Fin n → Set (EuclideanSpace ℝ (Fin d1))}
    {w : EuclideanSpace ℝ (Fin d2)} {ρ : ℝ} {i : Fin n} (hi : i ∈ φ) (q : FF d2 d1) :
    q ∈ SS φ ψ U W w ρ i ↔ (‖q.1.1 - w‖ < ρ * (2 - q.2) ∧ q.1.2 ∈ W i ∧ 1 < q.2) := by
  unfold SS
  rw [if_pos hi]
  rfl

lemma mem_SS_psi {n d2 d1 : ℕ} {φ ψ : Finset (Fin n)}
    {U : Fin n → Set (EuclideanSpace ℝ (Fin d2))} {W : Fin n → Set (EuclideanSpace ℝ (Fin d1))}
    {w : EuclideanSpace ℝ (Fin d2)} {ρ : ℝ} {i : Fin n} (hi : i ∉ φ) (hj : i ∈ ψ)
    (q : FF d2 d1) :
    q ∈ SS φ ψ U W w ρ i ↔ (‖q.1.1 - w‖ < ρ * (2 - q.2) ∧ q.1.1 ∈ U i) := by
  unfold SS
  rw [if_neg hi, if_pos hj]
  rfl

lemma mem_SS_else {n d2 d1 : ℕ} {φ ψ : Finset (Fin n)}
    {U : Fin n → Set (EuclideanSpace ℝ (Fin d2))} {W : Fin n → Set (EuclideanSpace ℝ (Fin d1))}
    {w : EuclideanSpace ℝ (Fin d2)} {ρ : ℝ} {i : Fin n} (hi : i ∉ φ) (hj : i ∉ ψ)
    (q : FF d2 d1) :
    q ∈ SS φ ψ U W w ρ i ↔ (‖q.1.1 - w‖ < ρ * (2 - q.2) ∧ q.1.1 ∈ U i ∧ q.2 < 1) := by
  unfold SS
  rw [if_neg hi, if_neg hj]
  rfl

lemma SS_open_convex {n d2 d1 : ℕ} {φ ψ : Finset (Fin n)}
    {U : Fin n → Set (EuclideanSpace ℝ (Fin d2))} {W : Fin n → Set (EuclideanSpace ℝ (Fin d1))}
    {w : EuclideanSpace ℝ (Fin d2)} {ρ : ℝ}
    (hU : ∀ i, IsOpen (U i) ∧ Convex ℝ (U i)) (hW : ∀ i, IsOpen (W i) ∧ Convex ℝ (W i))
    (i : Fin n) : IsOpen (SS φ ψ U W w ρ i) ∧ Convex ℝ (SS φ ψ U W w ρ i) := by
  have hKo : IsOpen (Kset w ρ : Set (FF d2 d1)) := by
    unfold Kset
    exact isOpen_lt (by fun_prop) (by fun_prop)
  have hKc : Convex ℝ (Kset w ρ : Set (FF d2 d1)) := cvxK w ρ
  have hYo : IsOpen {q : FF d2 d1 | q.1.1 ∈ U i} :=
    (hU i).1.preimage (by fun_prop : Continuous fun q : FF d2 d1 => q.1.1)
  have hZo : IsOpen {q : FF d2 d1 | q.1.2 ∈ W i} :=
    (hW i).1.preimage (by fun_prop : Continuous fun q : FF d2 d1 => q.1.2)
  have hLo : IsOpen {q : FF d2 d1 | q.2 < 1} := isOpen_lt (by fun_prop) (by fun_prop)
  have hGo : IsOpen {q : FF d2 d1 | 1 < q.2} := isOpen_lt (by fun_prop) (by fun_prop)
  unfold SS
  split_ifs
  · exact ⟨hKo.inter (hZo.inter hGo), hKc.inter ((cvxZ (hW i).2).inter cvxGt)⟩
  · exact ⟨hKo.inter hYo, hKc.inter (cvxY (hU i).2)⟩
  · exact ⟨hKo.inter (hYo.inter hLo), hKc.inter ((cvxY (hU i).2).inter cvxLt)⟩

theorem key (n : ℕ) (C : Set (Finset (Fin n))) (h0 : ∅ ∈ C) (φ ψ : Finset (Fin n))
    (hd : Disjoint φ ψ) (hψ : ψ ∈ C)
    (hdec : ∀ c ∈ C, (c ∩ φ).Nonempty → ∃ e ⊆ φ, c = e ∪ ψ)
    (h1 : IsConvexCode (restrict C φ)) (h2 : IsConvexCode (restrict C φᶜ)) :
    IsConvexCode C := by
  classical
  obtain ⟨d1, W, ⟨hWo, hW⟩, hWc⟩ := h1
  obtain ⟨d2, U, ⟨hUo, hU⟩, hUc⟩ := h2
  have hWoc : ∀ i, IsOpen (W i) ∧ Convex ℝ (W i) := fun i => ⟨hWo i, hWc i⟩
  have hUoc : ∀ i, IsOpen (U i) ∧ Convex ℝ (U i) := fun i => ⟨hUo i, hUc i⟩
  have hdis : ∀ i, i ∈ φ → i ∉ ψ := fun i hi => Finset.disjoint_left.1 hd hi
  have L1 : ∀ τ, τ ∈ restrict C φᶜ → τ ∈ C ∧ ∀ i ∈ τ, i ∉ φ := by
    rintro τ ⟨c, hc, rfl⟩
    refine ⟨?_, fun i hi => Finset.mem_compl.1 (Finset.mem_inter.1 hi).2⟩
    by_cases hne : (c ∩ φ).Nonempty
    · obtain ⟨e, he, rfl⟩ := hdec c hc hne
      have : (e ∪ ψ) ∩ φᶜ = ψ := by
        ext i
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
        constructor
        · rintro ⟨h | h, h'⟩
          · exact absurd (he h) h'
          · exact h
        · intro h
          exact ⟨Or.inr h, fun h' => hdis i h' h⟩
      rw [this]
      exact hψ
    · have : c ∩ φᶜ = c := by
        ext i
        simp only [Finset.mem_inter, Finset.mem_compl]
        constructor
        · exact fun h => h.1
        · intro h
          exact ⟨h, fun h' => hne ⟨i, Finset.mem_inter.2 ⟨h, h'⟩⟩⟩
      rw [this]
      exact hc
  have L2 : ∀ τ, τ ∈ restrict C φ → τ ∪ ψ ∈ C ∧ ∀ i ∈ τ, i ∈ φ := by
    rintro τ ⟨c, hc, rfl⟩
    refine ⟨?_, fun i hi => (Finset.mem_inter.1 hi).2⟩
    by_cases hne : (c ∩ φ).Nonempty
    · obtain ⟨e, he, rfl⟩ := hdec c hc hne
      have : (e ∪ ψ) ∩ φ ∪ ψ = e ∪ ψ := by
        ext i
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro (⟨h, -⟩ | h)
          · exact h
          · exact Or.inr h
        · rintro (h | h)
          · exact Or.inl ⟨Or.inl h, he h⟩
          · exact Or.inr h
      rw [this]
      exact hc
    · have : c ∩ φ ∪ ψ = ψ := by
        rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.empty_union]
      rw [this]
      exact hψ
  have hψr : ψ ∈ restrict C φᶜ := by
    refine ⟨ψ, hψ, ?_⟩
    ext i
    simp only [Finset.mem_inter, Finset.mem_compl]
    exact ⟨fun h => ⟨h, fun h' => hdis i h' h⟩, fun h => h.1⟩
  obtain ⟨w, hw⟩ := (hU ψ).1 hψr
  have hZo : IsOpen (⋂ j ∈ ψ, U j) := isOpen_biInter_finset (fun j _ => (hUoc j).1)
  have hwZ : w ∈ ⋂ j ∈ ψ, U j := by
    simp only [Set.mem_iInter]
    exact fun j hj => (hw j).2 hj
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hZo w hwZ
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have hballU : ∀ y : EuclideanSpace ℝ (Fin d2), ‖y - w‖ < ρ → ∀ j ∈ ψ, y ∈ U j := by
    intro y hy j hj
    have hmem : y ∈ ⋂ j ∈ ψ, U j := hball (by rw [Metric.mem_ball, dist_eq_norm]; exact hy)
    simp only [Set.mem_iInter] at hmem
    exact hmem j hj
  refine transport C (FF d2 d1) (SS φ ψ U W w ρ) ?_ (SS_open_convex hUoc hWoc)
  intro σ
  constructor
  · intro hσ
    by_cases hne : (σ ∩ φ).Nonempty
    · obtain ⟨e, he, rfl⟩ := hdec σ hσ hne
      have heq : (e ∪ ψ) ∩ φ = e := by
        ext i
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨h | h, h'⟩
          · exact h
          · exact absurd h (hdis i h')
        · exact fun h => ⟨Or.inl h, he h⟩
      have her : e ∈ restrict C φ := ⟨e ∪ ψ, hσ, heq.symm⟩
      obtain ⟨z, hz⟩ := (hW e).1 her
      have hK : ‖w - w‖ < ρ * (2 - (3 / 2 : ℝ)) := by
        rw [sub_self, norm_zero]
        exact mul_pos hρ (by norm_num)
      refine ⟨((w, z), 3 / 2), fun i => ?_⟩
      by_cases hi : i ∈ φ
      · rw [mem_SS_phi hi, Finset.mem_union]
        constructor
        · rintro ⟨-, h, -⟩
          exact Or.inl ((hz i).1 h)
        · rintro (h | h)
          · exact ⟨hK, (hz i).2 h, show (1 : ℝ) < 3 / 2 by norm_num⟩
          · exact absurd h (hdis i hi)
      · by_cases hj : i ∈ ψ
        · rw [mem_SS_psi hi hj, Finset.mem_union]
          exact ⟨fun _ => Or.inr hj, fun _ => ⟨hK, (hw i).2 hj⟩⟩
        · rw [mem_SS_else hi hj, Finset.mem_union]
          constructor
          · rintro ⟨-, -, h⟩
            have h' : (3 / 2 : ℝ) < 1 := h
            norm_num at h'
          · rintro (h | h)
            · exact absurd (he h) hi
            · exact absurd h hj
    · have hσr : σ ∈ restrict C φᶜ := by
        refine ⟨σ, hσ, ?_⟩
        ext i
        simp only [Finset.mem_inter, Finset.mem_compl]
        exact ⟨fun h => ⟨h, fun h' => hne ⟨i, Finset.mem_inter.2 ⟨h, h'⟩⟩⟩, fun h => h.1⟩
      obtain ⟨y, hy⟩ := (hU σ).1 hσr
      have hnn : 0 ≤ ‖y - w‖ / ρ := div_nonneg (norm_nonneg (y - w)) hρ.le
      have hcancel : ρ * (‖y - w‖ / ρ) = ‖y - w‖ := by
        field_simp
      have hK : ‖y - w‖ < ρ * (2 - (-(‖y - w‖ / ρ))) := by
        have e : ρ * (2 - (-(‖y - w‖ / ρ))) = 2 * ρ + ρ * (‖y - w‖ / ρ) := by ring
        rw [e, hcancel]
        linarith
      refine ⟨((y, 0), -(‖y - w‖ / ρ)), fun i => ?_⟩
      by_cases hi : i ∈ φ
      · rw [mem_SS_phi hi]
        constructor
        · rintro ⟨-, -, h⟩
          have h' : (1 : ℝ) < -(‖y - w‖ / ρ) := h
          linarith
        · intro h
          exact absurd ⟨i, Finset.mem_inter.2 ⟨h, hi⟩⟩ hne
      · by_cases hj : i ∈ ψ
        · rw [mem_SS_psi hi hj]
          exact ⟨fun h => (hy i).1 h.2, fun h => ⟨hK, (hy i).2 h⟩⟩
        · rw [mem_SS_else hi hj]
          exact ⟨fun h => (hy i).1 h.2.1, fun h => ⟨hK, (hy i).2 h,
            show -(‖y - w‖ / ρ) < 1 by linarith⟩⟩
  · rintro ⟨q, hq⟩
    by_cases hK : ‖q.1.1 - w‖ < ρ * (2 - q.2)
    · by_cases ht : q.2 < 1
      · have hσ' : (Finset.univ.filter fun i => q.1.1 ∈ U i) ∈ restrict C φᶜ :=
          (hU _).2 ⟨q.1.1, fun i => by simp⟩
        obtain ⟨hc, hsub⟩ := L1 _ hσ'
        have hEq : σ = Finset.univ.filter fun i => q.1.1 ∈ U i := by
          ext i
          rw [← hq i, Finset.mem_filter]
          by_cases hi : i ∈ φ
          · rw [mem_SS_phi hi]
            constructor
            · rintro ⟨-, -, h⟩
              linarith
            · rintro ⟨-, h⟩
              exact absurd hi (hsub i (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩))
          · by_cases hj : i ∈ ψ
            · rw [mem_SS_psi hi hj]
              exact ⟨fun h => ⟨Finset.mem_univ i, h.2⟩, fun h => ⟨hK, h.2⟩⟩
            · rw [mem_SS_else hi hj]
              exact ⟨fun h => ⟨Finset.mem_univ i, h.2.1⟩, fun h => ⟨hK, h.2, ht⟩⟩
        rw [hEq]
        exact hc
      · have ht' : 1 ≤ q.2 := not_lt.1 ht
        have hyball : ‖q.1.1 - w‖ < ρ := by
          have h5 : ρ * (2 - q.2) ≤ ρ * 1 := mul_le_mul_of_nonneg_left (by linarith) hρ.le
          linarith
        have hyψ := hballU q.1.1 hyball
        have hτ' : (Finset.univ.filter fun i => q.1.2 ∈ W i) ∈ restrict C φ :=
          (hW _).2 ⟨q.1.2, fun i => by simp⟩
        obtain ⟨hc, hsub⟩ := L2 _ hτ'
        by_cases ht1 : 1 < q.2
        · have hEq : σ = (Finset.univ.filter fun i => q.1.2 ∈ W i) ∪ ψ := by
            ext i
            rw [← hq i, Finset.mem_union, Finset.mem_filter]
            by_cases hi : i ∈ φ
            · rw [mem_SS_phi hi]
              constructor
              · rintro ⟨-, h, -⟩
                exact Or.inl ⟨Finset.mem_univ i, h⟩
              · rintro (⟨-, h⟩ | h)
                · exact ⟨hK, h, ht1⟩
                · exact absurd h (hdis i hi)
            · by_cases hj : i ∈ ψ
              · rw [mem_SS_psi hi hj]
                exact ⟨fun _ => Or.inr hj, fun _ => ⟨hK, hyψ i hj⟩⟩
              · rw [mem_SS_else hi hj]
                constructor
                · rintro ⟨-, -, h⟩
                  exact absurd h ht
                · rintro (⟨-, h⟩ | h)
                  · exact absurd (hsub i (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)) hi
                  · exact absurd h hj
          rw [hEq]
          exact hc
        · have hEq : σ = ψ := by
            ext i
            rw [← hq i]
            by_cases hi : i ∈ φ
            · rw [mem_SS_phi hi]
              constructor
              · rintro ⟨-, -, h⟩
                exact absurd h ht1
              · intro h
                exact absurd h (hdis i hi)
            · by_cases hj : i ∈ ψ
              · rw [mem_SS_psi hi hj]
                exact ⟨fun _ => hj, fun _ => ⟨hK, hyψ i hj⟩⟩
              · rw [mem_SS_else hi hj]
                constructor
                · rintro ⟨-, -, h⟩
                  exact absurd h ht
                · intro h
                  exact absurd h hj
          rw [hEq]
          exact hψ
    · have hEq : σ = ∅ := by
        refine Finset.not_nonempty_iff_eq_empty.1 ?_
        rintro ⟨i, hi⟩
        have hi' := (hq i).2 hi
        by_cases hiφ : i ∈ φ
        · exact hK ((mem_SS_phi hiφ q).1 hi').1
        · by_cases hj : i ∈ ψ
          · exact hK ((mem_SS_psi hiφ hj q).1 hi').1
          · exact hK ((mem_SS_else hiφ hj q).1 hi').1
      rw [hEq]
      exact h0

end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_neural_code_decomposable_convexity.main := by
  intro n C h0 φ ψ hd _ _ _ hψ hdec h1 h2
  exact OMA_H_O.key n C h0 φ ψ hd hψ hdec h1 h2
