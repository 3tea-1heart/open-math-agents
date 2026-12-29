import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @ordinarybob
-- Credit: @GuillaumeBAUD-coder
/-! Extend `Erdos1182.erdos_1182.variants.small_values.R2.H2.R2.H4.R1.H4.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2` (t = 0, (3,4,1) k=(2,3) m=(0,1,3,0)) with common neighbor w3 of 2 and 5 and split into 3 subcases. -/

open SimpleGraph
open scoped Classical

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1

private theorem h11_iff : ∀ i : Fin 11,
    (i.val = 9 ∨ i.val = 3 ∨ (4 ≤ i.val ∧ i.val < 6) ∨ (6 ≤ i.val ∧ i.val < 9)) ↔
    ((11 = 9 ∧ i.val < 3) ∨ (11 = 10 ∧ (i.val < 1 ∨ (3 ≤ i.val ∧ i.val < 6))) ∨
     (11 = 11 ∧ (i.val = 9 ∨ (3 ≤ i.val ∧ i.val < 9))) ∨
     (11 = 12 ∧ (i.val = 10 ∨ i.val = 1 ∨ i.val = 2 ∨ (6 ≤ i.val ∧ i.val < 9)))) := by decide

private theorem h12_iff : ∀ i : Fin 12,
    (i.val = 10 ∨ i.val = 1 ∨ (0 = 1 ∧ i.val = 11) ∨ (2 ≤ i.val ∧ i.val < 2 + 1) ∨
     (0 = 0 ∧ 6 ≤ i.val ∧ i.val < 6 + 3) ∨ (9 ≤ i.val ∧ i.val < 9 + 0)) ↔
    ((12 = 9 ∧ i.val < 3) ∨ (12 = 10 ∧ (i.val < 1 ∨ (3 ≤ i.val ∧ i.val < 6))) ∨
     (12 = 11 ∧ (i.val = 9 ∨ (3 ≤ i.val ∧ i.val < 9))) ∨
     (12 = 12 ∧ (i.val = 10 ∨ i.val = 1 ∨ i.val = 2 ∨ (6 ≤ i.val ∧ i.val < 9)))) := by decide

private theorem hno_cn_2_5 : ∀ w : Fin 13, ¬ (((max 2 w.val = 9 ∧ min 2 w.val < 3) ∨ (max 2 w.val = 10 ∧ (min 2 w.val < 1 ∨ (3 ≤ min 2 w.val ∧ min 2 w.val < 6))) ∨ (max 2 w.val = 11 ∧ (min 2 w.val = 9 ∨ (3 ≤ min 2 w.val ∧ min 2 w.val < 9))) ∨ (max 2 w.val = 12 ∧ (min 2 w.val = 10 ∨ min 2 w.val = 1 ∨ min 2 w.val = 2 ∨ (6 ≤ min 2 w.val ∧ min 2 w.val < 9)))) ∧ ((max 5 w.val = 9 ∧ min 5 w.val < 3) ∨ (max 5 w.val = 10 ∧ (min 5 w.val < 1 ∨ (3 ≤ min 5 w.val ∧ min 5 w.val < 6))) ∨ (max 5 w.val = 11 ∧ (min 5 w.val = 9 ∨ (3 ≤ min 5 w.val ∧ min 5 w.val < 9))) ∨ (max 5 w.val = 12 ∧ (min 5 w.val = 10 ∨ min 5 w.val = 1 ∨ min 5 w.val = 2 ∨ (6 ≤ min 5 w.val ∧ min 5 w.val < 9))))) := by decide

private theorem hcls_inv : ∀ u v w : Fin 13,
    (u.val = v.val ∨ (3 ≤ u.val ∧ u.val < 5 ∧ 3 ≤ v.val ∧ v.val < 5) ∨
     (6 ≤ u.val ∧ u.val < 9 ∧ 6 ≤ v.val ∧ v.val < 9)) →
    (((max u.val w.val = 9 ∧ min u.val w.val < 3) ∨ (max u.val w.val = 10 ∧ (min u.val w.val < 1 ∨ (3 ≤ min u.val w.val ∧ min u.val w.val < 6))) ∨ (max u.val w.val = 11 ∧ (min u.val w.val = 9 ∨ (3 ≤ min u.val w.val ∧ min u.val w.val < 9))) ∨ (max u.val w.val = 12 ∧ (min u.val w.val = 10 ∨ min u.val w.val = 1 ∨ min u.val w.val = 2 ∨ (6 ≤ min u.val w.val ∧ min u.val w.val < 9)))) ↔ ((max v.val w.val = 9 ∧ min v.val w.val < 3) ∨ (max v.val w.val = 10 ∧ (min v.val w.val < 1 ∨ (3 ≤ min v.val w.val ∧ min v.val w.val < 6))) ∨ (max v.val w.val = 11 ∧ (min v.val w.val = 9 ∨ (3 ≤ min v.val w.val ∧ min v.val w.val < 9))) ∨ (max v.val w.val = 12 ∧ (min v.val w.val = 10 ∨ min v.val w.val = 1 ∨ min v.val w.val = 2 ∨ (6 ≤ min v.val w.val ∧ min v.val w.val < 9))))) := by decide

/-- C_341_23 subcase a = 0 -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
    ¬ (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 1 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    (∀ (J V : Finset (Fin 23)) (u v : Fin 23),
      J.card = 9 → C.IsIndepSet (J : Set (Fin 23)) →
      V.card = 0 → (∀ w ∈ V, ∀ z ∈ J, C.Adj w z) →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v →
      (J.filter (C.Adj u)).card ≤ 4 → (J.filter (C.Adj v)).card ≤ 4 →
      7 ≤ (J.filter (C.Adj u)).card + (J.filter (C.Adj v)).card ∧ ((J.filter (C.Adj u)).card + (J.filter (C.Adj v)).card = 7 → (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card = 1)) →
    ∀ (f3 : Fin 23 ≃ Fin 23) (a b c3 d6 : ℕ),
      a ≤ 1 → b ≤ 1 → c3 ≤ 2 → d6 ≤ 3 →
      (∀ i j : Fin 23, i < j → j.val < 14 → (C.Adj (f3 i) (f3 j) ↔
        (j.val = 9 ∧ i.val < 3) ∨
        (j.val = 10 ∧ (i.val < 1 ∨ (3 ≤ i.val ∧ i.val < 6))) ∨
        (j.val = 11 ∧ (i.val = 9 ∨ (3 ≤ i.val ∧ i.val < 9))) ∨
        (j.val = 12 ∧ (i.val = 10 ∨ i.val = 1 ∨ i.val = 2 ∨ (6 ≤ i.val ∧ i.val < 9))) ∨
        (j.val = 13 ∧ (i.val = 2 ∨ i.val = 5 ∨ (a = 1 ∧ i.val = 0) ∨ (b = 1 ∧ i.val = 1) ∨
          (3 ≤ i.val ∧ i.val < 3 + c3) ∨ (6 ≤ i.val ∧ i.val < 6 + d6))))) →
      a = 0 →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (40564825856395375891792278241302 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- C_341_23 subcase a = 1 and c3 = 0 -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
    ¬ (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 1 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    (∀ (J V : Finset (Fin 23)) (u v : Fin 23),
      J.card = 9 → C.IsIndepSet (J : Set (Fin 23)) →
      V.card = 0 → (∀ w ∈ V, ∀ z ∈ J, C.Adj w z) →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v →
      (J.filter (C.Adj u)).card ≤ 4 → (J.filter (C.Adj v)).card ≤ 4 →
      7 ≤ (J.filter (C.Adj u)).card + (J.filter (C.Adj v)).card ∧ ((J.filter (C.Adj u)).card + (J.filter (C.Adj v)).card = 7 → (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card = 1)) →
    ∀ (f3 : Fin 23 ≃ Fin 23) (a b c3 d6 : ℕ),
      a ≤ 1 → b ≤ 1 → c3 ≤ 2 → d6 ≤ 3 →
      (∀ i j : Fin 23, i < j → j.val < 14 → (C.Adj (f3 i) (f3 j) ↔
        (j.val = 9 ∧ i.val < 3) ∨
        (j.val = 10 ∧ (i.val < 1 ∨ (3 ≤ i.val ∧ i.val < 6))) ∨
        (j.val = 11 ∧ (i.val = 9 ∨ (3 ≤ i.val ∧ i.val < 9))) ∨
        (j.val = 12 ∧ (i.val = 10 ∨ i.val = 1 ∨ i.val = 2 ∨ (6 ≤ i.val ∧ i.val < 9))) ∨
        (j.val = 13 ∧ (i.val = 2 ∨ i.val = 5 ∨ (a = 1 ∧ i.val = 0) ∨ (b = 1 ∧ i.val = 1) ∨
          (3 ≤ i.val ∧ i.val < 3 + c3) ∨ (6 ≤ i.val ∧ i.val < 6 + d6))))) →
      a = 1 ∧ c3 = 0 →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (40564825856395375891792278241302 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- C_341_23 subcase a = 1 and c3 ≠ 0 -/
def H3 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
    ¬ (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 1 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    (∀ (J V : Finset (Fin 23)) (u v : Fin 23),
      J.card = 9 → C.IsIndepSet (J : Set (Fin 23)) →
      V.card = 0 → (∀ w ∈ V, ∀ z ∈ J, C.Adj w z) →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v →
      (J.filter (C.Adj u)).card ≤ 4 → (J.filter (C.Adj v)).card ≤ 4 →
      7 ≤ (J.filter (C.Adj u)).card + (J.filter (C.Adj v)).card ∧ ((J.filter (C.Adj u)).card + (J.filter (C.Adj v)).card = 7 → (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card = 1)) →
    ∀ (f3 : Fin 23 ≃ Fin 23) (a b c3 d6 : ℕ),
      a ≤ 1 → b ≤ 1 → c3 ≤ 2 → d6 ≤ 3 →
      (∀ i j : Fin 23, i < j → j.val < 14 → (C.Adj (f3 i) (f3 j) ↔
        (j.val = 9 ∧ i.val < 3) ∨
        (j.val = 10 ∧ (i.val < 1 ∨ (3 ≤ i.val ∧ i.val < 6))) ∨
        (j.val = 11 ∧ (i.val = 9 ∨ (3 ≤ i.val ∧ i.val < 9))) ∨
        (j.val = 12 ∧ (i.val = 10 ∨ i.val = 1 ∨ i.val = 2 ∨ (6 ≤ i.val ∧ i.val < 9))) ∨
        (j.val = 13 ∧ (i.val = 2 ∨ i.val = 5 ∨ (a = 1 ∧ i.val = 0) ∨ (b = 1 ∧ i.val = 1) ∨
          (3 ≤ i.val ∧ i.val < 3 + c3) ∨ (6 ≤ i.val ∧ i.val < 6 + d6))))) →
      a = 1 ∧ c3 ≠ 0 →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (40564825856395375891792278241302 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 h3 C hC hM hmax hno hmin_s f2 e12 m1 m2 m3 he12 hm1 hm2 hm3 hf2 hw1' hw2' ⟨he0, hm1_1, hm2_3, hm3_0⟩
  subst he0; subst hm1_1; subst hm2_3; subst hm3_0
  have no_tri : ∀ {x y z : Fin 23}, C.Adj x z → C.Adj y z → ¬ C.Adj x y := fun {x y z} hx hy h =>
    hC {x, y, z} (is3Clique_triple_iff.mpr ⟨h, hx, hy⟩)
  have hf2_ord : ∀ i j : Fin 23, i < j → j.val < 13 → (C.Adj (f2 i) (f2 j) ↔
      ((j.val = 9 ∧ i.val < 3) ∨
       (j.val = 10 ∧ (i.val < 1 ∨ (3 ≤ i.val ∧ i.val < 6))) ∨
       (j.val = 11 ∧ (i.val = 9 ∨ (3 ≤ i.val ∧ i.val < 9))) ∨
       (j.val = 12 ∧ (i.val = 10 ∨ i.val = 1 ∨ i.val = 2 ∨ (6 ≤ i.val ∧ i.val < 9))))) := by
    intro i j hij hj
    by_cases h1 : j.val < 11
    · rw [hf2 i j hij h1]; simp [show ¬(11 ≤ j.val) by omega, show j.val ≠ 11 by omega, show j.val ≠ 12 by omega]
    · by_cases h2 : j.val = 11
      · have hi_lt : i.val < 11 := by have := Fin.lt_def.mp hij; omega
        have hjeq : j = ⟨11, by omega⟩ := Fin.ext (by dsimp only; exact h2)
        rw [hjeq, hw1' i hi_lt]; exact h11_iff ⟨i.val, hi_lt⟩
      · have hi_lt : i.val < 12 := by have := Fin.lt_def.mp hij; omega
        have hjeq : j = ⟨12, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hjeq, hw2' i hi_lt]; exact h12_iff ⟨i.val, hi_lt⟩
  have hf2_sym : ∀ i j : Fin 23, i ≠ j → max i.val j.val < 13 → (C.Adj (f2 i) (f2 j) ↔ ((max i.val j.val = 9 ∧ min i.val j.val < 3) ∨ (max i.val j.val = 10 ∧ (min i.val j.val < 1 ∨ (3 ≤ min i.val j.val ∧ min i.val j.val < 6))) ∨ (max i.val j.val = 11 ∧ (min i.val j.val = 9 ∨ (3 ≤ min i.val j.val ∧ min i.val j.val < 9))) ∨ (max i.val j.val = 12 ∧ (min i.val j.val = 10 ∨ min i.val j.val = 1 ∨ min i.val j.val = 2 ∨ (6 ≤ min i.val j.val ∧ min i.val j.val < 9))))) := by
    intro i j hij hm
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : i.val ≤ j.val := hlt.le
      rw [max_eq_right hle, min_eq_left hle]; exact hf2_ord i j hlt (by omega)
    · have hle : j.val ≤ i.val := hgt.le
      rw [max_eq_left hle, min_eq_right hle, C.adj_comm]; exact hf2_ord j i hgt (by omega)
  have h2_5 : ¬ C.Adj (f2 (2 : Fin 23)) (f2 (5 : Fin 23)) := by
    rw [hf2_ord (2 : Fin 23) (5 : Fin 23) (by decide) (by decide)]; decide
  have hne_2_5 : f2 (2 : Fin 23) ≠ f2 (5 : Fin 23) := fun e => by
    have := congrArg Fin.val (f2.injective e); simp at this
  obtain ⟨w, hw2, hw5⟩ := hM _ _ hne_2_5 h2_5
  let wi : Fin 23 := f2.symm w
  have hfwi : f2 wi = w := f2.apply_symm_apply w
  have hwi_ge : 13 ≤ wi.val := by
    by_contra hlt; push Not at hlt
    by_cases hwi2 : wi = (2 : Fin 23)
    · exact C.irrefl ((congrArg f2 hwi2 |>.symm.trans hfwi) ▸ hw2)
    · by_cases hwi5 : wi = (5 : Fin 23)
      · exact C.irrefl ((congrArg f2 hwi5 |>.symm.trans hfwi) ▸ hw5)
      · have hA := (hf2_sym (2 : Fin 23) wi (fun e => hwi2 e.symm) (by change max 2 wi.val < 13; omega)).mp (hfwi.symm ▸ hw2)
        have hB := (hf2_sym (5 : Fin 23) wi (fun e => hwi5 e.symm) (by change max 5 wi.val < 13; omega)).mp (hfwi.symm ▸ hw5)
        exact hno_cn_2_5 ⟨wi.val, hlt⟩ ⟨hA, hB⟩
  let f3 : Fin 23 ≃ Fin 23 := (Equiv.swap (13 : Fin 23) wi).trans f2
  have hf3_lt : ∀ i : Fin 23, i.val < 13 → f3 i = f2 i := by
    intro i hi; dsimp [f3]; rw [Equiv.swap_apply_of_ne_of_ne]
    · intro e; have := congrArg Fin.val e; change i.val = 13 at this; omega
    · intro e; have := congrArg Fin.val e; omega
  have hf3_13 : f3 (13 : Fin 23) = w := by dsimp [f3]; rw [Equiv.swap_apply_left]; exact hfwi
  obtain ⟨π1, c3, hc3, hπ1_out, hπ1_in, hπ1_P⟩ :=
    M3A9Size.perm_split 3 5 (by omega) (by omega) (fun u => C.Adj (f3 u) (f3 (13 : Fin 23)))
  obtain ⟨π2, d6, hd6, hπ2_out, hπ2_in, hπ2_P⟩ :=
    M3A9Size.perm_split 6 9 (by omega) (by omega) (fun u => C.Adj (f3 u) (f3 (13 : Fin 23)))
  let π : Fin 23 ≃ Fin 23 := π2.trans π1
  let f4 : Fin 23 ≃ Fin 23 := π.trans f3
  have hπ_35 : ∀ u : Fin 23, 3 ≤ u.val → u.val < 5 → π u = π1 u ∧ 3 ≤ (π u).val ∧ (π u).val < 5 := by
    intro u hu1 hu2
    have h2 : π2 u = u := hπ2_out u (by omega)
    have h1 := hπ1_in u hu1 hu2
    exact ⟨by dsimp [π]; rw [h2], by dsimp [π]; rw [h2]; exact h1⟩
  have hπ_69 : ∀ u : Fin 23, 6 ≤ u.val → u.val < 9 → π u = π2 u ∧ 6 ≤ (π u).val ∧ (π u).val < 9 := by
    intro u hu1 hu2
    have h2 := hπ2_in u hu1 hu2
    have h1 : π1 (π2 u) = π2 u := hπ1_out (π2 u) (by omega)
    exact ⟨by dsimp [π]; rw [h1], by dsimp [π]; rw [h1]; exact h2⟩
  have hπ_fix : ∀ u : Fin 23, (u.val < 3 ∨ u.val = 5 ∨ 9 ≤ u.val) → π u = u := by
    intro u hu; dsimp [π]; rw [hπ2_out u (by omega), hπ1_out u (by omega)]
  have hπ_cls : ∀ u : Fin 23, (π u).val = u.val ∨
      (3 ≤ (π u).val ∧ (π u).val < 5 ∧ 3 ≤ u.val ∧ u.val < 5) ∨
      (6 ≤ (π u).val ∧ (π u).val < 9 ∧ 6 ≤ u.val ∧ u.val < 9) := by
    intro u
    by_cases hA : 3 ≤ u.val ∧ u.val < 5
    · have := (hπ_35 u hA.1 hA.2).2; exact Or.inr (Or.inl ⟨this.1, this.2, hA.1, hA.2⟩)
    · by_cases hB : 6 ≤ u.val ∧ u.val < 9
      · have := (hπ_69 u hB.1 hB.2).2; exact Or.inr (Or.inr ⟨this.1, this.2, hB.1, hB.2⟩)
      · exact Or.inl (congrArg Fin.val (hπ_fix u (by omega)))
  let a : ℕ := if C.Adj (f4 (0 : Fin 23)) (f4 (13 : Fin 23)) then 1 else 0
  let b : ℕ := if C.Adj (f4 (1 : Fin 23)) (f4 (13 : Fin 23)) then 1 else 0
  have ha_le : a ≤ 1 := by dsimp [a]; split_ifs <;> omega
  have hb_le : b ≤ 1 := by dsimp [b]; split_ifs <;> omega
  have hf4_2 : C.Adj (f4 (2 : Fin 23)) (f4 (13 : Fin 23)) := by
    dsimp [f4]; rw [hπ_fix (2 : Fin 23) (by decide), hπ_fix (13 : Fin 23) (by decide), hf3_lt (2 : Fin 23) (by decide), hf3_13]; exact hw2
  have hf4_5 : C.Adj (f4 (5 : Fin 23)) (f4 (13 : Fin 23)) := by
    dsimp [f4]; rw [hπ_fix (5 : Fin 23) (by decide), hπ_fix (13 : Fin 23) (by decide), hf3_lt (5 : Fin 23) (by decide), hf3_13]; exact hw5
  have hf4_lt13 : ∀ i j : Fin 23, i < j → j.val < 13 → (C.Adj (f4 i) (f4 j) ↔
      ((j.val = 9 ∧ i.val < 3) ∨
       (j.val = 10 ∧ (i.val < 1 ∨ (3 ≤ i.val ∧ i.val < 6))) ∨
       (j.val = 11 ∧ (i.val = 9 ∨ (3 ≤ i.val ∧ i.val < 9))) ∨
       (j.val = 12 ∧ (i.val = 10 ∨ i.val = 1 ∨ i.val = 2 ∨ (6 ≤ i.val ∧ i.val < 9))))) := by
    intro i j hij hj
    dsimp [f4]
    have hi13 : i.val < 13 := by have := Fin.lt_def.mp hij; omega
    have hpi13 : (π i).val < 13 := by rcases hπ_cls i with h | ⟨_, h, _, _⟩ | ⟨_, h, _, _⟩ <;> omega
    have hpj13 : (π j).val < 13 := by rcases hπ_cls j with h | ⟨_, h, _, _⟩ | ⟨_, h, _, _⟩ <;> omega
    rw [hf3_lt _ hpi13, hf3_lt _ hpj13, hf2_sym (π i) (π j) (fun e => ne_of_lt hij (π.injective e)) (by omega)]
    have s1 := hcls_inv ⟨(π i).val, hpi13⟩ ⟨i.val, hi13⟩ ⟨(π j).val, hpj13⟩ (hπ_cls i)
    have s2 := hcls_inv ⟨(π j).val, hpj13⟩ ⟨j.val, hj⟩ ⟨i.val, hi13⟩ (hπ_cls j)
    dsimp only at s1 s2
    rw [s1, max_comm i.val (π j).val, min_comm i.val (π j).val, s2, max_comm j.val i.val, min_comm j.val i.val]
    have hle : i.val ≤ j.val := hij.le
    rw [max_eq_right hle, min_eq_left hle]
  have hf4_13 : ∀ i : Fin 23, i.val < 13 → (C.Adj (f4 i) (f4 (13 : Fin 23)) ↔
      (i.val = 2 ∨ i.val = 5 ∨ (a = 1 ∧ i.val = 0) ∨ (b = 1 ∧ i.val = 1) ∨
       (3 ≤ i.val ∧ i.val < 3 + c3) ∨ (6 ≤ i.val ∧ i.val < 6 + d6))) := by
    intro i hi
    by_cases h0 : i.val = 0
    · rw [show i = (0 : Fin 23) from Fin.ext h0]; dsimp [a]; split_ifs with h <;> simp [h]
    · by_cases h1 : i.val = 1
      · rw [show i = (1 : Fin 23) from Fin.ext h1]; dsimp [b]; split_ifs with h <;> simp [h]
      · by_cases h2 : i.val = 2
        · rw [show i = (2 : Fin 23) from Fin.ext h2]; exact iff_of_true hf4_2 (Or.inl rfl)
        · by_cases h35 : 3 ≤ i.val ∧ i.val < 5
          · dsimp [f4]; rw [(hπ_35 i h35.1 h35.2).1, hπ_fix (13 : Fin 23) (by decide), hπ1_P i h35.1 h35.2]
            simp [show i.val ≠ 2 by omega, show i.val ≠ 5 by omega, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega, show ¬(6 ≤ i.val) by omega, h35.1]
          · by_cases h5 : i.val = 5
            · rw [show i = (5 : Fin 23) from Fin.ext h5]; exact iff_of_true hf4_5 (Or.inr (Or.inl rfl))
            · by_cases h69 : 6 ≤ i.val ∧ i.val < 9
              · dsimp [f4]; rw [(hπ_69 i h69.1 h69.2).1, hπ_fix (13 : Fin 23) (by decide), hπ2_P i h69.1 h69.2]
                simp [show i.val ≠ 2 by omega, show i.val ≠ 5 by omega, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega, show ¬(i.val < 3 + c3) by omega, h69.1]
              · have hnot : ¬ C.Adj (f4 i) (f4 (13 : Fin 23)) := by
                  have h912 : i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 := by omega
                  rcases h912 with h9 | h10 | h11 | h12
                  · rw [show i = (9 : Fin 23) from Fin.ext h9]
                    exact fun ha => no_tri hf4_2 ha ((hf4_lt13 (2 : Fin 23) (9 : Fin 23) (by decide) (by decide)).mpr (by decide))
                  · rw [show i = (10 : Fin 23) from Fin.ext h10]
                    exact fun ha => no_tri hf4_5 ha ((hf4_lt13 (5 : Fin 23) (10 : Fin 23) (by decide) (by decide)).mpr (by decide))
                  · rw [show i = (11 : Fin 23) from Fin.ext h11]
                    exact fun ha => no_tri hf4_5 ha ((hf4_lt13 (5 : Fin 23) (11 : Fin 23) (by decide) (by decide)).mpr (by decide))
                  · rw [show i = (12 : Fin 23) from Fin.ext h12]
                    exact fun ha => no_tri hf4_2 ha ((hf4_lt13 (2 : Fin 23) (12 : Fin 23) (by decide) (by decide)).mpr (by decide))
                constructor
                · intro ha; exact absurd ha hnot
                · intro h; rcases h with h | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hf4_all : ∀ i j : Fin 23, i < j → j.val < 14 → (C.Adj (f4 i) (f4 j) ↔
      (j.val = 9 ∧ i.val < 3) ∨
      (j.val = 10 ∧ (i.val < 1 ∨ (3 ≤ i.val ∧ i.val < 6))) ∨
      (j.val = 11 ∧ (i.val = 9 ∨ (3 ≤ i.val ∧ i.val < 9))) ∨
      (j.val = 12 ∧ (i.val = 10 ∨ i.val = 1 ∨ i.val = 2 ∨ (6 ≤ i.val ∧ i.val < 9))) ∨
      (j.val = 13 ∧ (i.val = 2 ∨ i.val = 5 ∨ (a = 1 ∧ i.val = 0) ∨ (b = 1 ∧ i.val = 1) ∨
        (3 ≤ i.val ∧ i.val < 3 + c3) ∨ (6 ≤ i.val ∧ i.val < 6 + d6)))) := by
    intro i j hij hj
    by_cases hj13 : j.val < 13
    · rw [hf4_lt13 i j hij hj13]; simp [show j.val ≠ 13 by omega]
    · have hi_lt : i.val < 13 := by have := Fin.lt_def.mp hij; omega
      have hjeq : j = (13 : Fin 23) := Fin.ext (by change j.val = 13; omega)
      rw [hjeq, hf4_13 i hi_lt]; simp [show ¬(13 = 9) by omega, show ¬(13 = 10) by omega, show ¬(13 = 11) by omega, show ¬(13 = 12) by omega]
  by_cases ha0 : a = 0
  · exact h1 C hC hM hmax hno hmin_s f4 a b c3 d6 ha_le hb_le hc3 hd6 hf4_all ha0
  · have ha1 : a = 1 := by omega
    by_cases hc0 : c3 = 0
    · exact h2 C hC hM hmax hno hmin_s f4 a b c3 d6 ha_le hb_le hc3 hd6 hf4_all ⟨ha1, hc0⟩
    · exact h3 C hC hM hmax hno hmin_s f4 a b c3 d6 ha_le hb_le hc3 hd6 hf4_all ⟨ha1, hc0⟩

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
