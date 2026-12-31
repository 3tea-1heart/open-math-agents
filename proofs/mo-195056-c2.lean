import OMAStatements.S_mo_195056_c2
import Mathlib

namespace OMA.P_mo_195056_c2

open OMA.S_mo_195056_c2

private def e0 (q : ℕ) : ↑(stdSimplex ℝ (Fin (q + 1))) :=
  ⟨fun j => if j.val = 0 then (1 : ℝ) else 0,
   ⟨fun j => by dsimp only; split_ifs <;> norm_num,
    by rw [Finset.sum_eq_single (0 : Fin (q + 1))] <;> simp⟩⟩

private def e1 : ↑(stdSimplex ℝ (Fin 2)) :=
  ⟨fun i : Fin 2 => if i = 1 then (1 : ℝ) else 0,
   ⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]⟩⟩

private def tailSum {q : ℕ} (t : Fin (1 + q + 1) → ℝ) : ℝ :=
  ∑ j : Fin (q + 1), if j.val = 0 then 0 else t ⟨1 + j.val, by omega⟩

private lemma tailSum_nonneg {q : ℕ} {t : ↑(stdSimplex ℝ (Fin (1 + q + 1)))} :
    0 ≤ tailSum t.1 :=
  Finset.sum_nonneg fun j _ => by split_ifs <;> [exact le_rfl; exact t.2.1 _]

private lemma sum_eq_head_add_tail {q : ℕ} (t : Fin (1 + q + 1) → ℝ) :
    ∑ i : Fin (1 + q + 1), t i = t ⟨0, by omega⟩ + t ⟨1, by omega⟩ + tailSum t := by
  have hconv : ∑ i : Fin (1 + q + 1), t i = ∑ i : Fin (q + 2), t ⟨i.val, by omega⟩ :=
    Fintype.sum_equiv (finCongr (by omega)) _ _ fun _ => rfl
  have htail : ∑ k : Fin q, t ⟨k.val + 2, by omega⟩ = tailSum t := by
    dsimp only [tailSum]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    exact congrArg t (Fin.ext (by dsimp; omega))
  rw [hconv, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h0 : t ⟨(0 : Fin (q + 2)).val, by omega⟩ = t ⟨0, by omega⟩ := rfl
  have h1 : t ⟨(0 : Fin (q + 1)).succ.val, by omega⟩ = t ⟨1, by omega⟩ := rfl
  have h2 : ∑ i : Fin q, t ⟨i.succ.succ.val, by omega⟩ = ∑ k : Fin q, t ⟨k.val + 2, by omega⟩ :=
    Finset.sum_congr rfl fun k _ => rfl
  rw [h0, h1, h2, htail]
  ring

private lemma tailSum_le_one {q : ℕ} (t : ↑(stdSimplex ℝ (Fin (1 + q + 1)))) :
    tailSum t.1 ≤ 1 := by
  have hsum := sum_eq_head_add_tail t.1
  rw [t.2.2] at hsum
  have h0 : 0 ≤ t.1 ⟨0, by omega⟩ := t.2.1 ⟨0, by omega⟩
  have h1 : 0 ≤ t.1 ⟨1, by omega⟩ := t.2.1 ⟨1, by omega⟩
  linarith

private lemma tailSum_continuous (q : ℕ) :
    Continuous (fun t : ↑(stdSimplex ℝ (Fin (1 + q + 1))) => tailSum t.1) := by
  refine continuous_finsetSum _ fun j _ => ?_
  split_ifs
  · exact continuous_const
  · exact (continuous_apply _).comp continuous_subtype_val

private lemma clamp01_mem (r : ℝ) :
    (fun i : Fin 2 => if i = 0 then max 0 (min 1 r) else 1 - max 0 (min 1 r)) ∈
      stdSimplex ℝ (Fin 2) := by
  refine ⟨fun i => ?_, by simp [Fin.sum_univ_two]⟩
  fin_cases i
  · simp
  · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, sub_nonneg]
    exact max_le (by norm_num) (min_le_left 1 r)

private noncomputable def leftMap (q : ℕ) (t : ↑(stdSimplex ℝ (Fin (1 + q + 1)))) :
    ↑(stdSimplex ℝ (Fin 2)) :=
  let r := t.1 0 - tailSum t.1
  ⟨fun i : Fin 2 => if i = 0 then max 0 (min 1 r) else 1 - max 0 (min 1 r), clamp01_mem r⟩

private lemma leftMap_continuous (q : ℕ) : Continuous (leftMap q) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  have hr : Continuous (fun t : ↑(stdSimplex ℝ (Fin (1 + q + 1))) => t.1 0 - tailSum t.1) :=
    ((continuous_apply 0).comp continuous_subtype_val).sub (tailSum_continuous q)
  have hc : Continuous (fun t : ↑(stdSimplex ℝ (Fin (1 + q + 1))) =>
      max 0 (min 1 (t.1 0 - tailSum t.1))) :=
    continuous_const.max (continuous_const.min hr)
  fin_cases i
  · exact hc
  · exact continuous_const.sub hc

private noncomputable def rightCoord (q : ℕ) (t : ↑(stdSimplex ℝ (Fin (1 + q + 1))))
    (j : Fin (q + 1)) : ℝ :=
  if j.val = 0 then
    1 - ∑ k : Fin (q + 1), if k.val = 0 then 0 else
      if tailSum t.1 = 0 then 0
      else (max 0 (tailSum t.1 - t.1 0) / tailSum t.1) * t.1 ⟨1 + k.val, by omega⟩
  else
    if tailSum t.1 = 0 then 0
    else (max 0 (tailSum t.1 - t.1 0) / tailSum t.1) * t.1 ⟨1 + j.val, by omega⟩

private lemma rightCoord_mem (q : ℕ) (t : ↑(stdSimplex ℝ (Fin (1 + q + 1)))) :
    rightCoord q t ∈ stdSimplex ℝ (Fin (q + 1)) := by
  have hw_nn : 0 ≤ tailSum t.1 := tailSum_nonneg
  have hu_nn : 0 ≤ t.1 0 := t.2.1 0
  have hfac_nn : 0 ≤ (if tailSum t.1 = 0 then (0 : ℝ)
      else max 0 (tailSum t.1 - t.1 0) / tailSum t.1) := by
    split_ifs
    · exact le_rfl
    · exact div_nonneg (le_max_left _ _) hw_nn
  have hfac_le1 : (if tailSum t.1 = 0 then (0 : ℝ)
      else max 0 (tailSum t.1 - t.1 0) / tailSum t.1) ≤ 1 := by
    split_ifs with hw0
    · norm_num
    · have hw_pos : 0 < tailSum t.1 := lt_of_le_of_ne hw_nn (Ne.symm hw0)
      rw [div_le_one hw_pos]
      exact max_le hw_nn (by linarith)
  refine ⟨fun j => ?_, ?_⟩
  · dsimp only [rightCoord]
    split_ifs with hj0 hw0
    · simp
    · rw [sub_nonneg]
      calc ∑ k : Fin (q + 1), (if k.val = 0 then (0 : ℝ) else
              max 0 (tailSum t.1 - t.1 0) / tailSum t.1 * t.1 ⟨1 + k.val, by omega⟩)
          ≤ ∑ k : Fin (q + 1), (if k.val = 0 then (0 : ℝ) else t.1 ⟨1 + k.val, by omega⟩) := by
            refine Finset.sum_le_sum fun k _ => ?_
            split_ifs with hk0
            · exact le_rfl
            · exact mul_le_of_le_one_left (t.2.1 _) (by
                have hw_pos : 0 < tailSum t.1 := lt_of_le_of_ne hw_nn (Ne.symm hw0)
                rw [div_le_one hw_pos]; exact max_le hw_nn (by linarith))
        _ = tailSum t.1 := rfl
        _ ≤ 1 := tailSum_le_one t
    · exact le_rfl
    · exact mul_nonneg (div_nonneg (le_max_left _ _) hw_nn) (t.2.1 _)
  · rw [Fin.sum_univ_succ]
    dsimp only [rightCoord]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, zero_add, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    ring

private noncomputable def rightMap (q : ℕ) (t : ↑(stdSimplex ℝ (Fin (1 + q + 1)))) :
    ↑(stdSimplex ℝ (Fin (q + 1))) :=
  ⟨rightCoord q t, rightCoord_mem q t⟩

private lemma rightMap_continuous (q : ℕ) : Continuous (rightMap q) := by
  have hcomp_tail : ∀ k : Fin (q + 1), k.val ≠ 0 →
      Continuous (fun t : ↑(stdSimplex ℝ (Fin (1 + q + 1))) =>
        if tailSum t.1 = 0 then (0 : ℝ)
        else (max 0 (tailSum t.1 - t.1 0) / tailSum t.1) * t.1 ⟨1 + k.val, by omega⟩) := by
    intro k hk
    rw [continuous_iff_continuousAt]
    intro t
    by_cases hwt : tailSum t.1 = 0
    · have htk : t.1 ⟨1 + k.val, by omega⟩ = 0 := by
        have hle : t.1 ⟨1 + k.val, by omega⟩ ≤ tailSum t.1 := by
          have := Finset.single_le_sum
            (f := fun j : Fin (q + 1) => if j.val = 0 then (0 : ℝ) else t.1 ⟨1 + j.val, by omega⟩)
            (fun j _ => by split_ifs <;> [exact le_rfl; exact t.2.1 _])
            (Finset.mem_univ k)
          simpa [tailSum, hk] using this
        linarith [t.2.1 ⟨1 + k.val, by omega⟩]
      have hval : (if tailSum t.1 = 0 then (0 : ℝ)
          else (max 0 (tailSum t.1 - t.1 0) / tailSum t.1) * t.1 ⟨1 + k.val, by omega⟩) = 0 := by
        rw [if_pos hwt]
      rw [ContinuousAt, hval]
      refine squeeze_zero (g := fun s : ↑(stdSimplex ℝ (Fin (1 + q + 1))) => s.1 ⟨1 + k.val, by omega⟩)
        (fun s => ?_) (fun s => ?_) ?_
      · split_ifs
        · exact le_rfl
        · exact mul_nonneg (div_nonneg (le_max_left _ _) tailSum_nonneg) (s.2.1 _)
      · by_cases hs : tailSum s.1 = 0
        · rw [if_pos hs]; exact s.2.1 _
        · rw [if_neg hs]
          have hw_pos : 0 < tailSum s.1 := lt_of_le_of_ne tailSum_nonneg (Ne.symm hs)
          exact mul_le_of_le_one_left (s.2.1 _) (by
            rw [div_le_one hw_pos]; exact max_le tailSum_nonneg (by linarith [s.2.1 0]))
      · have hc : ContinuousAt (fun s : ↑(stdSimplex ℝ (Fin (1 + q + 1))) =>
            s.1 ⟨1 + k.val, by omega⟩) t :=
          ((continuous_apply _).comp continuous_subtype_val).continuousAt
        simpa [htk] using hc.tendsto
    · have hcont : ContinuousAt (fun s : ↑(stdSimplex ℝ (Fin (1 + q + 1))) =>
          (max 0 (tailSum s.1 - s.1 0) / tailSum s.1) * s.1 ⟨1 + k.val, by omega⟩) t := by
        refine ContinuousAt.mul ?_ ((continuous_apply _).comp continuous_subtype_val).continuousAt
        refine ContinuousAt.div ?_ (tailSum_continuous q).continuousAt hwt
        exact continuousAt_const.max
          ((tailSum_continuous q).continuousAt.sub ((continuous_apply 0).comp continuous_subtype_val).continuousAt)
      have hev : (fun s : ↑(stdSimplex ℝ (Fin (1 + q + 1))) =>
          if tailSum s.1 = 0 then (0 : ℝ)
          else (max 0 (tailSum s.1 - s.1 0) / tailSum s.1) * s.1 ⟨1 + k.val, by omega⟩) =ᶠ[nhds t]
          (fun s => (max 0 (tailSum s.1 - s.1 0) / tailSum s.1) * s.1 ⟨1 + k.val, by omega⟩) := by
        have hopen : IsOpen {s : ↑(stdSimplex ℝ (Fin (1 + q + 1))) | tailSum s.1 ≠ 0} :=
          isOpen_ne.preimage (tailSum_continuous q)
        filter_upwards [hopen.mem_nhds hwt] with s hs
        exact if_neg hs
      exact hcont.congr hev.symm
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  dsimp only [rightCoord]
  split_ifs with hj0
  · refine continuous_const.sub (continuous_finsetSum _ fun k _ => ?_)
    split_ifs with hk0
    · exact continuous_const
    · exact hcomp_tail k hk0
  · exact hcomp_tail j hj0

private noncomputable def glue {X : Type*} [TopologicalSpace X] {q : ℕ}
    (γ : Simplex X 1) (σ : Simplex X q) (hgl : γ e1 = σ (e0 q)) :
    Simplex X (1 + q) :=
  ⟨fun t => if tailSum t.1 ≤ t.1 0 then γ (leftMap q t) else σ (rightMap q t), by
    classical
    refine Continuous.if_le (γ.continuous.comp (leftMap_continuous q))
      (σ.continuous.comp (rightMap_continuous q))
      (tailSum_continuous q) ((continuous_apply 0).comp continuous_subtype_val) ?_
    intro t ht
    have hL : leftMap q t = e1 := by
      apply Subtype.ext; funext i
      fin_cases i
      · simp [leftMap, e1, ht]
      · simp [leftMap, e1, ht]
    have hR : rightMap q t = e0 q := by
      apply Subtype.ext; funext j
      dsimp only [rightMap, rightCoord, e0]
      by_cases hj0 : j.val = 0
      · rw [if_pos hj0, if_pos hj0]
        have hs : ∑ k : Fin (q + 1), (if k.val = 0 then (0 : ℝ) else
            if tailSum t.1 = 0 then 0
            else max 0 (tailSum t.1 - t.1 0) / tailSum t.1 * t.1 ⟨1 + k.val, by omega⟩) = 0 :=
          Finset.sum_eq_zero fun k _ => by split_ifs <;> simp [ht]
        rw [hs, sub_zero]
      · rw [if_neg hj0, if_neg hj0]
        split_ifs <;> simp [ht]
    rw [hL, hR, hgl]⟩

private lemma glue_front {X : Type*} [TopologicalSpace X] {q : ℕ}
    (γ : Simplex X 1) (σ : Simplex X q) (hgl : γ e1 = σ (e0 q)) :
    (glue γ σ hgl).comp (faceMap (front 1 q)) = γ := by
  ext s
  change (if tailSum (stdSimplex.map (front 1 q) s).1 ≤ (stdSimplex.map (front 1 q) s).1 0
      then γ (leftMap q (stdSimplex.map (front 1 q) s))
      else σ (rightMap q (stdSimplex.map (front 1 q) s))) = γ s
  have hval : ∀ k : Fin (1 + q + 1),
      (stdSimplex.map (front 1 q) s).1 k =
        if k.val = 0 then s.1 0 else if k.val = 1 then s.1 1 else 0 := by
    intro k
    change (FunOnFinite.linearMap ℝ ℝ (front 1 q) s.1) k = _
    rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_two]
    have h0 : (front 1 q 0 = k) ↔ k.val = 0 := by
      constructor
      · intro h; rw [← h]; rfl
      · intro h; ext; exact h.symm
    have h1 : (front 1 q 1 = k) ↔ k.val = 1 := by
      constructor
      · intro h; rw [← h]; rfl
      · intro h; ext; exact h.symm
    by_cases hk0 : k.val = 0
    · simp [h0.mpr hk0, mt h1.mp (by omega), hk0]
    · by_cases hk1 : k.val = 1
      · simp [mt h0.mp hk0, h1.mpr hk1, hk1]
      · simp [mt h0.mp hk0, mt h1.mp hk1, hk0, hk1]
  have hwt : tailSum (stdSimplex.map (front 1 q) s).1 = 0 := by
    dsimp only [tailSum]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hj0
    · rfl
    · rw [hval, if_neg (show 1 + j.val ≠ 0 by omega), if_neg (show 1 + j.val ≠ 1 by omega)]
  have hu : (stdSimplex.map (front 1 q) s).1 0 = s.1 0 := by rw [hval]; simp
  rw [if_pos (by rw [hwt, hu]; exact s.2.1 0)]
  congr 1
  apply Subtype.ext; funext i
  have hsum : s.1 0 + s.1 1 = 1 := by simpa [Fin.sum_univ_two] using s.2.2
  have hs0_le1 : s.1 0 ≤ 1 := by linarith [s.2.1 1]
  fin_cases i
  · dsimp only [leftMap]
    rw [hwt, hu, sub_zero]
    simp [min_eq_right hs0_le1, max_eq_right (s.2.1 0)]
  · dsimp only [leftMap]
    rw [hwt, hu, sub_zero]
    simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, min_eq_right hs0_le1, max_eq_right (s.2.1 0)]
    linarith

private lemma glue_back {X : Type*} [TopologicalSpace X] {q : ℕ}
    (γ : Simplex X 1) (σ : Simplex X q) (hgl : γ e1 = σ (e0 q)) :
    (glue γ σ hgl).comp (faceMap (back 1 q)) = σ := by
  ext s
  change (if tailSum (stdSimplex.map (back 1 q) s).1 ≤ (stdSimplex.map (back 1 q) s).1 0
      then γ (leftMap q (stdSimplex.map (back 1 q) s))
      else σ (rightMap q (stdSimplex.map (back 1 q) s))) = σ s
  have hval : ∀ k : Fin (1 + q + 1),
      (stdSimplex.map (back 1 q) s).1 k =
        if h : k.val = 0 then 0 else s.1 ⟨k.val - 1, by omega⟩ := by
    intro k
    change (FunOnFinite.linearMap ℝ ℝ (back 1 q) s.1) k = _
    rw [FunOnFinite.linearMap_apply_apply]
    split_ifs with hk0
    · refine Finset.sum_eq_zero fun i hi => ?_
      have heq := congrArg Fin.val (Finset.mem_filter.mp hi).2
      dsimp only [back] at heq; omega
    · rw [Finset.sum_eq_single ⟨k.val - 1, by omega⟩]
      · intro i hi hne
        have heq := congrArg Fin.val (Finset.mem_filter.mp hi).2
        dsimp only [back] at heq
        exact absurd (Fin.ext (by dsimp; omega)) hne
      · intro hnot
        exfalso; apply hnot
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by dsimp only [back]; omega)⟩
  have hu : (stdSimplex.map (back 1 q) s).1 0 = 0 := by rw [hval]; simp
  have hw : tailSum (stdSimplex.map (back 1 q) s).1 =
      ∑ j : Fin (q + 1), if j.val = 0 then 0 else s.1 j := by
    dsimp only [tailSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj0
    · rfl
    · rw [hval, dif_neg (show 1 + j.val ≠ 0 by omega)]
      exact congrArg s.1 (Fin.ext (by dsimp; omega))
  by_cases hw0 : tailSum (stdSimplex.map (back 1 q) s).1 = 0
  · rw [if_pos (by rw [hw0, hu])]
    have hL : leftMap q (stdSimplex.map (back 1 q) s) = e1 := by
      apply Subtype.ext; funext i
      fin_cases i <;> simp [leftMap, e1, hw0, hu]
    rw [hL, hgl]
    congr 1
    apply Subtype.ext; funext j
    have hsj_zero : ∀ k : Fin (q + 1), k.val ≠ 0 → s.1 k = 0 := by
      intro k hk
      have hle : s.1 k ≤ tailSum (stdSimplex.map (back 1 q) s).1 := by
        rw [hw]
        have := Finset.single_le_sum
          (f := fun j : Fin (q + 1) => if j.val = 0 then (0 : ℝ) else s.1 j)
          (fun j _ => by split_ifs <;> [exact le_rfl; exact s.2.1 _])
          (Finset.mem_univ k)
        simpa [hk] using this
      linarith [s.2.1 k]
    dsimp only [e0]
    split_ifs with hj0
    · have hj : j = 0 := Fin.ext hj0
      subst hj
      have hsum := s.2.2
      rw [Fin.sum_univ_succ] at hsum
      have hz : ∑ k : Fin q, s.1 k.succ = 0 :=
        Finset.sum_eq_zero fun k _ => hsj_zero k.succ (by simp)
      linarith
    · exact (hsj_zero j hj0).symm
  · rw [if_neg (by rw [hu]; intro hle; exact hw0 (le_antisymm hle tailSum_nonneg))]
    congr 1
    apply Subtype.ext; funext j
    have hw_pos : 0 < tailSum (stdSimplex.map (back 1 q) s).1 :=
      lt_of_le_of_ne tailSum_nonneg (Ne.symm hw0)
    have hsimp : ∀ k : Fin (q + 1), k.val ≠ 0 →
        (max 0 (tailSum (stdSimplex.map (back 1 q) s).1 - (stdSimplex.map (back 1 q) s).1 0) /
          tailSum (stdSimplex.map (back 1 q) s).1) *
          (stdSimplex.map (back 1 q) s).1 ⟨1 + k.val, by omega⟩ = s.1 k := by
      intro k hk
      rw [hu, sub_zero, max_eq_right tailSum_nonneg, div_self hw0, one_mul, hval,
        dif_neg (show 1 + k.val ≠ 0 by omega)]
      exact congrArg s.1 (Fin.ext (by dsimp; omega))
    dsimp only [rightMap, rightCoord]
    by_cases hj0 : j.val = 0
    · rw [if_pos hj0]
      have hsum_s : ∑ k : Fin (q + 1),
          (if k.val = 0 then (0 : ℝ) else
            if tailSum (stdSimplex.map (back 1 q) s).1 = 0 then 0
            else (max 0 (tailSum (stdSimplex.map (back 1 q) s).1 - (stdSimplex.map (back 1 q) s).1 0) /
              tailSum (stdSimplex.map (back 1 q) s).1) *
              (stdSimplex.map (back 1 q) s).1 ⟨1 + k.val, by omega⟩) =
          ∑ k : Fin (q + 1), if k.val = 0 then (0 : ℝ) else s.1 k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk0 : k.val = 0
        · simp [hk0]
        · simp only [if_neg hk0, if_neg hw0]
          exact hsimp k hk0
      rw [hsum_s]
      have hj : j = 0 := Fin.ext hj0
      subst hj
      have htot := s.2.2
      rw [Fin.sum_univ_succ] at htot ⊢
      simp only [Fin.val_zero, ↓reduceIte, zero_add, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
        and_false]
      linarith
    · rw [if_neg hj0, if_neg hw0]
      exact hsimp j hj0

end OMA.P_mo_195056_c2

theorem OMA.solution : type_of% @OMA.S_mo_195056_c2.main := by
  intro X _ _ _ n α β hnv hcup
  have hβ0 : β = 0 := by
    funext σ
    obtain ⟨γ, hγend, hαν⟩ := hnv (σ (OMA.P_mo_195056_c2.e0 (1 + n)))
    let τ := OMA.P_mo_195056_c2.glue γ σ hγend
    have h0 : OMA.S_mo_195056_c2.cup α β τ = 0 := congrFun hcup τ
    dsimp only [OMA.S_mo_195056_c2.cup, τ] at h0
    rw [OMA.P_mo_195056_c2.glue_front γ σ hγend, OMA.P_mo_195056_c2.glue_back γ σ hγend] at h0
    exact (mul_eq_zero.mp h0).resolve_left hαν
  refine ⟨hβ0, fun _ => 0, ?_⟩
  funext s
  simp [hβ0, OMA.S_mo_195056_c2.cup]
