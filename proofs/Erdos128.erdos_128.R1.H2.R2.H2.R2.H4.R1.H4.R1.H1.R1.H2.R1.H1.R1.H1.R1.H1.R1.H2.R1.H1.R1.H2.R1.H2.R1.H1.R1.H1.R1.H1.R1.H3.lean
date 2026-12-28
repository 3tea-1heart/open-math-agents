import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-! Rotate the seven cycle cells to put the distinguished triple at 0, 2, 4.
The two orders give finite lists of positive masses. The arithmetic checks use
the triple bounds, the total edge count, and half cuts with one partial cell. -/

open Finset
open scoped BigOperators

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  classical
  intro n e m B i
  dsimp only
  intro hn _he₀ he₁ hm hpos _ha _ha₁ _hab _habb _hr₀ _hr₁ _hk₀ _hk₁ hmax
    hB hdiag hcycle htotal _hdegrees _hroots _hrcaps _htrcaps _hpair hP hPorder hJ₀ _hJ₁ _hJ
    ht _hbudget hcut
  let c : Fin 9 ≃ (Fin 2 ⊕ Fin 7) :=
    (finSumFinEquiv (m := 7) (n := 2)).symm.trans
      ((Equiv.sumCongr (Equiv.addLeft i) (Equiv.refl (Fin 2))).trans (Equiv.sumComm _ _))
  have hc := c.bijective
  let M (j : Fin 9) := m (c j)
  let G (j l : Fin 9) := B (c j) (c l)
  let X (j : Fin 9) := G j 7
  let Y (j : Fin 9) := G j 8
  let t := G 7 8
  have sum9 (g : Fin 9 → ℕ) : (∑ j, g j) = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc] <;> rfl
  have hM : (∑ j, M j) = n := (Fintype.sum_bijective c hc M m (fun _ => rfl)).trans hm
  rw [sum9] at hM
  have hG : (∑ j, ∑ l, G j l) = 2 * e := by
    calc
      _ = ∑ j, ∑ z, B (c j) z := by
        exact Finset.sum_congr rfl (fun j _ => Fintype.sum_bijective c hc (G j) (B (c j)) (fun _ => rfl))
      _ = ∑ x, ∑ z, B x z :=
        Fintype.sum_bijective c hc (fun j : Fin 9 => ∑ z, B (c j) z)
          (fun x : Fin 2 ⊕ Fin 7 => ∑ z, B x z) (fun _ => rfl)
      _ = _ := htotal
  have hcut' (j : Fin 9) (S : Finset (Fin 9)) (hj : j ∉ S)
      (h₁ : (∑ l ∈ S, M l) ≤ n/2) (h₂ : n/2 ≤ M j + (∑ l ∈ S, M l)) :
      n^2 * M j < 25 * (M j * (∑ l ∈ S, ∑ z ∈ S, G l z) +
        2 * (n/2 - (∑ l ∈ S, M l)) * (∑ l ∈ S, G j l)) := by
    let emb : Fin 9 ↪ (Fin 2 ⊕ Fin 7) := ⟨c, hc.injective⟩
    have hj' : c j ∉ S.map emb := by
      intro h
      obtain ⟨l, hl, he⟩ := Finset.mem_map.mp h
      exact hj (hc.injective he ▸ hl)
    have hh := hcut (c j) (S.map emb) hj'
    simp only [Finset.sum_map] at hh
    exact hh h₁ h₂
  change ((n = 25 ∧ M 7 = 6 ∧ M 8 = 7 ∧
    m (.inr i) + m (.inr (i+2)) + m (.inr (i+4)) = 7) ∨
    (n = 29 ∧ M 7 = 7 ∧ M 8 = 8 ∧
    m (.inr i) + m (.inr (i+2)) + m (.inr (i+4)) = 8)) at hn
  have hM0 : M 0 = m (.inr i) := by change m (.inr (i + 0)) = _; rw [add_zero]
  have hX0 : X 0 = B (.inl 0) (.inr i) := by
    change B (.inr (i+0)) (.inl 0) = _
    rw [add_zero]
    exact (hB _ _).1
  have hY0 : Y 0 = B (.inl 1) (.inr i) := by
    change B (.inr (i+0)) (.inl 1) = _
    rw [add_zero]
    exact (hB _ _).1
  have hX2 : X 2 = B (.inl 0) (.inr (i+2)) := (hB _ _).1
  have hX4 : X 4 = B (.inl 0) (.inr (i+4)) := (hB _ _).1
  have hY2 : Y 2 = B (.inl 1) (.inr (i+2)) := (hB _ _).1
  have hY4 : Y 4 = B (.inl 1) (.inr (i+4)) := (hB _ _).1
  have hM1 : M 1 = m (.inr (i+1)) := rfl
  have hM2 : M 2 = m (.inr (i+2)) := rfl
  have hM3 : M 3 = m (.inr (i+3)) := rfl
  have hM4 : M 4 = m (.inr (i+4)) := rfl
  have hM5 : M 5 = m (.inr (i+5)) := rfl
  have hM6 : M 6 = m (.inr (i+6)) := rfl
  have hM7 : M 7 = m (.inl 0) := rfl
  have hM8 : M 8 = m (.inl 1) := rfl
  rw [← hM0, ← hM2, ← hM4] at hn
  have p0 : 0 < M 0 := hpos (i+0)
  have p1 : 0 < M 1 := hpos (i+1)
  have m1 : M 1 + M 3 + M 5 ≤ M 0 + M 2 + M 4 := by
    have hh := (hmax (i+1)).1
    have he₂ : (1 : Fin 7) + 2 = 3 := by decide
    have he₄ : (1 : Fin 7) + 4 = 5 := by decide
    simp only [add_assoc, he₂, he₄, add_zero] at hh
    rw [← hM0, ← hM1, ← hM2, ← hM3, ← hM4, ← hM5 ] at hh
    simpa only [add_assoc] using hh
  have p2 : 0 < M 2 := hpos (i+2)
  have m2 : M 2 + M 4 + M 6 ≤ M 0 + M 2 + M 4 := by
    have hh := (hmax (i+2)).1
    have he₂ : (2 : Fin 7) + 2 = 4 := by decide
    have he₄ : (2 : Fin 7) + 4 = 6 := by decide
    simp only [add_assoc, he₂, he₄, add_zero] at hh
    rw [← hM0, ← hM2, ← hM4, ← hM6 ] at hh
    simpa only [add_assoc] using hh
  have p3 : 0 < M 3 := hpos (i+3)
  have m3 : M 3 + M 5 + M 0 ≤ M 0 + M 2 + M 4 := by
    have hh := (hmax (i+3)).1
    have he₂ : (3 : Fin 7) + 2 = 5 := by decide
    have he₄ : (3 : Fin 7) + 4 = 0 := by decide
    simp only [add_assoc, he₂, he₄, add_zero] at hh
    rw [← hM0, ← hM2, ← hM3, ← hM4, ← hM5 ] at hh
    simpa only [add_assoc] using hh
  have p4 : 0 < M 4 := hpos (i+4)
  have m4 : M 4 + M 6 + M 1 ≤ M 0 + M 2 + M 4 := by
    have hh := (hmax (i+4)).1
    have he₂ : (4 : Fin 7) + 2 = 6 := by decide
    have he₄ : (4 : Fin 7) + 4 = 1 := by decide
    simp only [add_assoc, he₂, he₄, add_zero] at hh
    rw [← hM0, ← hM1, ← hM2, ← hM4, ← hM6 ] at hh
    simpa only [add_assoc] using hh
  have p5 : 0 < M 5 := hpos (i+5)
  have m5 : M 5 + M 0 + M 2 ≤ M 0 + M 2 + M 4 := by
    have hh := (hmax (i+5)).1
    have he₂ : (5 : Fin 7) + 2 = 0 := by decide
    have he₄ : (5 : Fin 7) + 4 = 2 := by decide
    simp only [add_assoc, he₂, he₄, add_zero] at hh
    rw [← hM0, ← hM2, ← hM4, ← hM5 ] at hh
    simpa only [add_assoc] using hh
  have p6 : 0 < M 6 := hpos (i+6)
  have m6 : M 6 + M 1 + M 3 ≤ M 0 + M 2 + M 4 := by
    have hh := (hmax (i+6)).1
    have he₂ : (6 : Fin 7) + 2 = 1 := by decide
    have he₄ : (6 : Fin 7) + 4 = 3 := by decide
    simp only [add_assoc, he₂, he₄, add_zero] at hh
    rw [← hM0, ← hM1, ← hM2, ← hM3, ← hM4, ← hM6 ] at hh
    simpa only [add_assoc] using hh
  have g00 : G 0 0 = 0 := by
    have hh : (¬ ((i + 0) + 1 = i + 0 ∨ (i + 0) + 1 = i + 0)) := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+0) (i+0)).trans (if_neg hh)
  have g01 : G 0 1 = M 0 * M 1 := by
    have hh : (i + 0) + 1 = i + 1 ∨ (i + 1) + 1 = i + 0 := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+0) (i+1)).trans (if_pos hh)
  have g02 : G 0 2 = 0 := by
    have hh : (¬ ((i + 0) + 1 = i + 2 ∨ (i + 2) + 1 = i + 0)) := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+0) (i+2)).trans (if_neg hh)
  have g03 : G 0 3 = 0 := by
    have hh : (¬ ((i + 0) + 1 = i + 3 ∨ (i + 3) + 1 = i + 0)) := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+0) (i+3)).trans (if_neg hh)
  have g04 : G 0 4 = 0 := by
    have hh : (¬ ((i + 0) + 1 = i + 4 ∨ (i + 4) + 1 = i + 0)) := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+0) (i+4)).trans (if_neg hh)
  have g05 : G 0 5 = 0 := by
    have hh : (¬ ((i + 0) + 1 = i + 5 ∨ (i + 5) + 1 = i + 0)) := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+0) (i+5)).trans (if_neg hh)
  have g06 : G 0 6 = M 6 * M 0 := by
    have hh : (i + 0) + 1 = i + 6 ∨ (i + 6) + 1 = i + 0 := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    have heq := (hcycle (i+0) (i+6)).trans (if_pos hh)
    exact heq.trans (mul_comm (M 0) (M 6))
  have g07 : G 0 7 = X 0 := rfl
  have g08 : G 0 8 = Y 0 := rfl
  have g10 : G 1 0 = M 0 * M 1 := by
    have hh : (i + 1) + 1 = i + 0 ∨ (i + 0) + 1 = i + 1 := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    have heq := (hcycle (i+1) (i+0)).trans (if_pos hh)
    exact heq.trans (mul_comm (M 1) (M 0))
  have g11 : G 1 1 = 0 := by
    have hh : (¬ ((i + 1) + 1 = i + 1 ∨ (i + 1) + 1 = i + 1)) := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+1) (i+1)).trans (if_neg hh)
  have g12 : G 1 2 = M 1 * M 2 := by
    have hh : (i + 1) + 1 = i + 2 ∨ (i + 2) + 1 = i + 1 := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+1) (i+2)).trans (if_pos hh)
  have g13 : G 1 3 = 0 := by
    have hh : (¬ ((i + 1) + 1 = i + 3 ∨ (i + 3) + 1 = i + 1)) := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+1) (i+3)).trans (if_neg hh)
  have g14 : G 1 4 = 0 := by
    have hh : (¬ ((i + 1) + 1 = i + 4 ∨ (i + 4) + 1 = i + 1)) := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+1) (i+4)).trans (if_neg hh)
  have g15 : G 1 5 = 0 := by
    have hh : (¬ ((i + 1) + 1 = i + 5 ∨ (i + 5) + 1 = i + 1)) := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+1) (i+5)).trans (if_neg hh)
  have g16 : G 1 6 = 0 := by
    have hh : (¬ ((i + 1) + 1 = i + 6 ∨ (i + 6) + 1 = i + 1)) := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+1) (i+6)).trans (if_neg hh)
  have g17 : G 1 7 = X 1 := rfl
  have g18 : G 1 8 = Y 1 := rfl
  have g20 : G 2 0 = 0 := by
    have hh : (¬ ((i + 2) + 1 = i + 0 ∨ (i + 0) + 1 = i + 2)) := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+2) (i+0)).trans (if_neg hh)
  have g21 : G 2 1 = M 1 * M 2 := by
    have hh : (i + 2) + 1 = i + 1 ∨ (i + 1) + 1 = i + 2 := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    have heq := (hcycle (i+2) (i+1)).trans (if_pos hh)
    exact heq.trans (mul_comm (M 2) (M 1))
  have g22 : G 2 2 = 0 := by
    have hh : (¬ ((i + 2) + 1 = i + 2 ∨ (i + 2) + 1 = i + 2)) := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+2) (i+2)).trans (if_neg hh)
  have g23 : G 2 3 = M 2 * M 3 := by
    have hh : (i + 2) + 1 = i + 3 ∨ (i + 3) + 1 = i + 2 := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+2) (i+3)).trans (if_pos hh)
  have g24 : G 2 4 = 0 := by
    have hh : (¬ ((i + 2) + 1 = i + 4 ∨ (i + 4) + 1 = i + 2)) := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+2) (i+4)).trans (if_neg hh)
  have g25 : G 2 5 = 0 := by
    have hh : (¬ ((i + 2) + 1 = i + 5 ∨ (i + 5) + 1 = i + 2)) := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+2) (i+5)).trans (if_neg hh)
  have g26 : G 2 6 = 0 := by
    have hh : (¬ ((i + 2) + 1 = i + 6 ∨ (i + 6) + 1 = i + 2)) := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+2) (i+6)).trans (if_neg hh)
  have g27 : G 2 7 = X 2 := rfl
  have g28 : G 2 8 = Y 2 := rfl
  have g30 : G 3 0 = 0 := by
    have hh : (¬ ((i + 3) + 1 = i + 0 ∨ (i + 0) + 1 = i + 3)) := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+3) (i+0)).trans (if_neg hh)
  have g31 : G 3 1 = 0 := by
    have hh : (¬ ((i + 3) + 1 = i + 1 ∨ (i + 1) + 1 = i + 3)) := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+3) (i+1)).trans (if_neg hh)
  have g32 : G 3 2 = M 2 * M 3 := by
    have hh : (i + 3) + 1 = i + 2 ∨ (i + 2) + 1 = i + 3 := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    have heq := (hcycle (i+3) (i+2)).trans (if_pos hh)
    exact heq.trans (mul_comm (M 3) (M 2))
  have g33 : G 3 3 = 0 := by
    have hh : (¬ ((i + 3) + 1 = i + 3 ∨ (i + 3) + 1 = i + 3)) := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+3) (i+3)).trans (if_neg hh)
  have g34 : G 3 4 = M 3 * M 4 := by
    have hh : (i + 3) + 1 = i + 4 ∨ (i + 4) + 1 = i + 3 := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+3) (i+4)).trans (if_pos hh)
  have g35 : G 3 5 = 0 := by
    have hh : (¬ ((i + 3) + 1 = i + 5 ∨ (i + 5) + 1 = i + 3)) := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+3) (i+5)).trans (if_neg hh)
  have g36 : G 3 6 = 0 := by
    have hh : (¬ ((i + 3) + 1 = i + 6 ∨ (i + 6) + 1 = i + 3)) := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+3) (i+6)).trans (if_neg hh)
  have g37 : G 3 7 = X 3 := rfl
  have g38 : G 3 8 = Y 3 := rfl
  have g40 : G 4 0 = 0 := by
    have hh : (¬ ((i + 4) + 1 = i + 0 ∨ (i + 0) + 1 = i + 4)) := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+4) (i+0)).trans (if_neg hh)
  have g41 : G 4 1 = 0 := by
    have hh : (¬ ((i + 4) + 1 = i + 1 ∨ (i + 1) + 1 = i + 4)) := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+4) (i+1)).trans (if_neg hh)
  have g42 : G 4 2 = 0 := by
    have hh : (¬ ((i + 4) + 1 = i + 2 ∨ (i + 2) + 1 = i + 4)) := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+4) (i+2)).trans (if_neg hh)
  have g43 : G 4 3 = M 3 * M 4 := by
    have hh : (i + 4) + 1 = i + 3 ∨ (i + 3) + 1 = i + 4 := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    have heq := (hcycle (i+4) (i+3)).trans (if_pos hh)
    exact heq.trans (mul_comm (M 4) (M 3))
  have g44 : G 4 4 = 0 := by
    have hh : (¬ ((i + 4) + 1 = i + 4 ∨ (i + 4) + 1 = i + 4)) := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+4) (i+4)).trans (if_neg hh)
  have g45 : G 4 5 = M 4 * M 5 := by
    have hh : (i + 4) + 1 = i + 5 ∨ (i + 5) + 1 = i + 4 := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+4) (i+5)).trans (if_pos hh)
  have g46 : G 4 6 = 0 := by
    have hh : (¬ ((i + 4) + 1 = i + 6 ∨ (i + 6) + 1 = i + 4)) := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+4) (i+6)).trans (if_neg hh)
  have g47 : G 4 7 = X 4 := rfl
  have g48 : G 4 8 = Y 4 := rfl
  have g50 : G 5 0 = 0 := by
    have hh : (¬ ((i + 5) + 1 = i + 0 ∨ (i + 0) + 1 = i + 5)) := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+5) (i+0)).trans (if_neg hh)
  have g51 : G 5 1 = 0 := by
    have hh : (¬ ((i + 5) + 1 = i + 1 ∨ (i + 1) + 1 = i + 5)) := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+5) (i+1)).trans (if_neg hh)
  have g52 : G 5 2 = 0 := by
    have hh : (¬ ((i + 5) + 1 = i + 2 ∨ (i + 2) + 1 = i + 5)) := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+5) (i+2)).trans (if_neg hh)
  have g53 : G 5 3 = 0 := by
    have hh : (¬ ((i + 5) + 1 = i + 3 ∨ (i + 3) + 1 = i + 5)) := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+5) (i+3)).trans (if_neg hh)
  have g54 : G 5 4 = M 4 * M 5 := by
    have hh : (i + 5) + 1 = i + 4 ∨ (i + 4) + 1 = i + 5 := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    have heq := (hcycle (i+5) (i+4)).trans (if_pos hh)
    exact heq.trans (mul_comm (M 5) (M 4))
  have g55 : G 5 5 = 0 := by
    have hh : (¬ ((i + 5) + 1 = i + 5 ∨ (i + 5) + 1 = i + 5)) := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+5) (i+5)).trans (if_neg hh)
  have g56 : G 5 6 = M 5 * M 6 := by
    have hh : (i + 5) + 1 = i + 6 ∨ (i + 6) + 1 = i + 5 := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+5) (i+6)).trans (if_pos hh)
  have g57 : G 5 7 = X 5 := rfl
  have g58 : G 5 8 = Y 5 := rfl
  have g60 : G 6 0 = M 6 * M 0 := by
    have hh : (i + 6) + 1 = i + 0 ∨ (i + 0) + 1 = i + 6 := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+6) (i+0)).trans (if_pos hh)
  have g61 : G 6 1 = 0 := by
    have hh : (¬ ((i + 6) + 1 = i + 1 ∨ (i + 1) + 1 = i + 6)) := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+6) (i+1)).trans (if_neg hh)
  have g62 : G 6 2 = 0 := by
    have hh : (¬ ((i + 6) + 1 = i + 2 ∨ (i + 2) + 1 = i + 6)) := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+6) (i+2)).trans (if_neg hh)
  have g63 : G 6 3 = 0 := by
    have hh : (¬ ((i + 6) + 1 = i + 3 ∨ (i + 3) + 1 = i + 6)) := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+6) (i+3)).trans (if_neg hh)
  have g64 : G 6 4 = 0 := by
    have hh : (¬ ((i + 6) + 1 = i + 4 ∨ (i + 4) + 1 = i + 6)) := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+6) (i+4)).trans (if_neg hh)
  have g65 : G 6 5 = M 5 * M 6 := by
    have hh : (i + 6) + 1 = i + 5 ∨ (i + 5) + 1 = i + 6 := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    have heq := (hcycle (i+6) (i+5)).trans (if_pos hh)
    exact heq.trans (mul_comm (M 6) (M 5))
  have g66 : G 6 6 = 0 := by
    have hh : (¬ ((i + 6) + 1 = i + 6 ∨ (i + 6) + 1 = i + 6)) := by
      simp only [add_assoc, add_left_cancel_iff]
      decide
    exact (hcycle (i+6) (i+6)).trans (if_neg hh)
  have g67 : G 6 7 = X 6 := rfl
  have g68 : G 6 8 = Y 6 := rfl
  have g70 : G 7 0 = X 0 := by
    exact (hB _ _).1
  have g71 : G 7 1 = X 1 := by
    exact (hB _ _).1
  have g72 : G 7 2 = X 2 := by
    exact (hB _ _).1
  have g73 : G 7 3 = X 3 := by
    exact (hB _ _).1
  have g74 : G 7 4 = X 4 := by
    exact (hB _ _).1
  have g75 : G 7 5 = X 5 := by
    exact (hB _ _).1
  have g76 : G 7 6 = X 6 := by
    exact (hB _ _).1
  have g77 : G 7 7 = 0 := by
    exact hdiag 0
  have g78 : G 7 8 = t := rfl
  have g80 : G 8 0 = Y 0 := by
    exact (hB _ _).1
  have g81 : G 8 1 = Y 1 := by
    exact (hB _ _).1
  have g82 : G 8 2 = Y 2 := by
    exact (hB _ _).1
  have g83 : G 8 3 = Y 3 := by
    exact (hB _ _).1
  have g84 : G 8 4 = Y 4 := by
    exact (hB _ _).1
  have g85 : G 8 5 = Y 5 := by
    exact (hB _ _).1
  have g86 : G 8 6 = Y 6 := by
    exact (hB _ _).1
  have g87 : G 8 7 = t := by
    exact (hB _ _).1
  have g88 : G 8 8 = 0 := by
    exact hdiag 1
  simp only [sum9, g00, g01, g02, g03, g04, g05, g06, g07, g08, g10, g11, g12, g13, g14, g15, g16, g17, g18, g20, g21, g22, g23, g24, g25, g26, g27, g28, g30, g31, g32, g33, g34, g35, g36, g37, g38, g40, g41, g42, g43, g44, g45, g46, g47, g48, g50, g51, g52, g53, g54, g55, g56, g57, g58, g60, g61, g62, g63, g64, g65, g66, g67, g68, g70, g71, g72, g73, g74, g75, g76, g77, g78, g80, g81, g82, g83, g84, g85, g86, g87, g88, add_zero, zero_add] at hG
  have hE : 9 * (M 0 * M 1 + M 1 * M 2 + M 2 * M 3 + M 3 * M 4 + M 4 * M 5 + M 5 * M 6 + M 6 * M 0 + X 0 + X 1 + X 2 + X 3 + X 4 + X 5 + X 6 + Y 0 + Y 1 + Y 2 + Y 3 + Y 4 + Y 5 + Y 6 + t) ≤ n^2 := by
    clear * - hG he₁
    omega
  have hP0 : n^2 * (M 0 + M 2 + M 4) < 50 * (X 0 + X 2 + X 4) * (n/2 - M 8) := by
    simpa only [← hM0, ← hM2, ← hM4, ← hM8, ← hX0, ← hX2, ← hX4] using hP 0
  have hP1 : n^2 * (M 0 + M 2 + M 4) < 50 * (Y 0 + Y 2 + Y 4) * (n/2 - M 8) := by
    simpa only [← hM0, ← hM2, ← hM4, ← hM8, ← hY0, ← hY2, ← hY4] using hP 1
  have hOrd : Y 0 + Y 2 + Y 4 < X 0 + X 2 + X 4 := by
    simpa only [← hX0, ← hX2, ← hX4, ← hY0, ← hY2, ← hY4] using hPorder
  have hJ : (X 0 + X 2 + X 4) + (M 0 * M 1 + M 1 * M 2 + M 2 * M 3 + M 3 * M 4 + M 4 * M 5 + M 6 * M 0) ≤ (M 0 + M 2 + M 4) * ((n-1)/2 - M 8) := by
    have hh := hJ₀
    have hJval : m (.inr i) * (m (.inr (i+1)) + m (.inr (i-1))) +
        m (.inr (i+2)) * (m (.inr ((i+2)+1)) + m (.inr ((i+2)-1))) +
        m (.inr (i+4)) * (m (.inr ((i+4)+1)) + m (.inr ((i+4)-1))) =
        M 0 * (M 1 + M 6) + M 2 * (M 3 + M 1) + M 4 * (M 5 + M 3) := by
      simp only [sub_eq_add_neg, add_assoc, ← hM0] <;> rfl
    rw [hJval, ← hM0, ← hM2, ← hM4, ← hM8, ← hX0, ← hX2, ← hX4] at hh
    simp only [Nat.mul_add] at hh
    rw [mul_comm (M 0) (M 6), mul_comm (M 2) (M 1), mul_comm (M 4) (M 3)] at hh
    clear * - hh
    omega
  change n^2 * M 7 < 50 * t * (n/2 - M 8) at ht
  have cut0 (hu : M 0 + M 2 + M 3 + M 5 ≤ n/2) (hl : n/2 ≤ M 7 + (M 0 + M 2 + M 3 + M 5)) :
      n^2 * M 7 < 25 * (M 7 * (M 2 * M 3 + M 2 * M 3) +
        2 * (n/2 - (M 0 + M 2 + M 3 + M 5)) * (X 0 + X 2 + X 3 + X 5)) := by
    have hh := hcut' 7 ({0, 2, 3, 5} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g00, g02, g03, g05, g20, g22, g23, g25, g30, g32, g33, g35, g50, g52, g53, g55, g70, g72, g73, g75, add_assoc] using hh
  have cut1 (hu : M 0 + M 2 + M 3 + M 8 ≤ n/2) (hl : n/2 ≤ M 7 + (M 0 + M 2 + M 3 + M 8)) :
      n^2 * M 7 < 25 * (M 7 * (Y 0 + M 2 * M 3 + Y 2 + M 2 * M 3 + Y 3 + Y 0 + Y 2 + Y 3) +
        2 * (n/2 - (M 0 + M 2 + M 3 + M 8)) * (X 0 + X 2 + X 3 + t)) := by
    have hh := hcut' 7 ({0, 2, 3, 8} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g00, g02, g03, g08, g20, g22, g23, g28, g30, g32, g33, g38, g70, g72, g73, g78, g80, g82, g83, g88, add_assoc] using hh
  have cut2 (hu : M 0 + M 2 + M 4 ≤ n/2) (hl : n/2 ≤ M 7 + (M 0 + M 2 + M 4)) :
      n^2 * M 7 < 25 * (M 7 * (0) +
        2 * (n/2 - (M 0 + M 2 + M 4)) * (X 0 + X 2 + X 4)) := by
    have hh := hcut' 7 ({0, 2, 4} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g00, g02, g04, g20, g22, g24, g40, g42, g44, g70, g72, g74, add_assoc] using hh
  have cut3 (hu : M 0 + M 2 + M 4 + M 5 ≤ n/2) (hl : n/2 ≤ M 7 + (M 0 + M 2 + M 4 + M 5)) :
      n^2 * M 7 < 25 * (M 7 * (M 4 * M 5 + M 4 * M 5) +
        2 * (n/2 - (M 0 + M 2 + M 4 + M 5)) * (X 0 + X 2 + X 4 + X 5)) := by
    have hh := hcut' 7 ({0, 2, 4, 5} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g00, g02, g04, g05, g20, g22, g24, g25, g40, g42, g44, g45, g50, g52, g54, g55, g70, g72, g74, g75, add_assoc] using hh
  have cut4 (hu : M 0 + M 2 + M 4 + M 6 ≤ n/2) (hl : n/2 ≤ M 7 + (M 0 + M 2 + M 4 + M 6)) :
      n^2 * M 7 < 25 * (M 7 * (M 6 * M 0 + M 6 * M 0) +
        2 * (n/2 - (M 0 + M 2 + M 4 + M 6)) * (X 0 + X 2 + X 4 + X 6)) := by
    have hh := hcut' 7 ({0, 2, 4, 6} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g00, g02, g04, g06, g20, g22, g24, g26, g40, g42, g44, g46, g60, g62, g64, g66, g70, g72, g74, g76, add_assoc] using hh
  have cut5 (hu : M 0 + M 2 + M 5 ≤ n/2) (hl : n/2 ≤ M 7 + (M 0 + M 2 + M 5)) :
      n^2 * M 7 < 25 * (M 7 * (0) +
        2 * (n/2 - (M 0 + M 2 + M 5)) * (X 0 + X 2 + X 5)) := by
    have hh := hcut' 7 ({0, 2, 5} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g00, g02, g05, g20, g22, g25, g50, g52, g55, g70, g72, g75, add_assoc] using hh
  have cut6 (hu : M 0 + M 3 + M 5 ≤ n/2) (hl : n/2 ≤ M 7 + (M 0 + M 3 + M 5)) :
      n^2 * M 7 < 25 * (M 7 * (0) +
        2 * (n/2 - (M 0 + M 3 + M 5)) * (X 0 + X 3 + X 5)) := by
    have hh := hcut' 7 ({0, 3, 5} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g00, g03, g05, g30, g33, g35, g50, g53, g55, g70, g73, g75, add_assoc] using hh
  have cut7 (hu : M 0 + M 3 + M 5 + M 8 ≤ n/2) (hl : n/2 ≤ M 7 + (M 0 + M 3 + M 5 + M 8)) :
      n^2 * M 7 < 25 * (M 7 * (Y 0 + Y 3 + Y 5 + Y 0 + Y 3 + Y 5) +
        2 * (n/2 - (M 0 + M 3 + M 5 + M 8)) * (X 0 + X 3 + X 5 + t)) := by
    have hh := hcut' 7 ({0, 3, 5, 8} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g00, g03, g05, g08, g30, g33, g35, g38, g50, g53, g55, g58, g70, g73, g75, g78, g80, g83, g85, g88, add_assoc] using hh
  have cut8 (hu : M 1 + M 2 + M 4 + M 6 ≤ n/2) (hl : n/2 ≤ M 7 + (M 1 + M 2 + M 4 + M 6)) :
      n^2 * M 7 < 25 * (M 7 * (M 1 * M 2 + M 1 * M 2) +
        2 * (n/2 - (M 1 + M 2 + M 4 + M 6)) * (X 1 + X 2 + X 4 + X 6)) := by
    have hh := hcut' 7 ({1, 2, 4, 6} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g11, g12, g14, g16, g21, g22, g24, g26, g41, g42, g44, g46, g61, g62, g64, g66, g71, g72, g74, g76, add_assoc] using hh
  have cut9 (hu : M 1 + M 2 + M 4 + M 8 ≤ n/2) (hl : n/2 ≤ M 7 + (M 1 + M 2 + M 4 + M 8)) :
      n^2 * M 7 < 25 * (M 7 * (M 1 * M 2 + Y 1 + M 1 * M 2 + Y 2 + Y 4 + Y 1 + Y 2 + Y 4) +
        2 * (n/2 - (M 1 + M 2 + M 4 + M 8)) * (X 1 + X 2 + X 4 + t)) := by
    have hh := hcut' 7 ({1, 2, 4, 8} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g11, g12, g14, g18, g21, g22, g24, g28, g41, g42, g44, g48, g71, g72, g74, g78, g81, g82, g84, g88, add_assoc] using hh
  have cut10 (hu : M 1 + M 3 + M 5 + M 8 ≤ n/2) (hl : n/2 ≤ M 7 + (M 1 + M 3 + M 5 + M 8)) :
      n^2 * M 7 < 25 * (M 7 * (Y 1 + Y 3 + Y 5 + Y 1 + Y 3 + Y 5) +
        2 * (n/2 - (M 1 + M 3 + M 5 + M 8)) * (X 1 + X 3 + X 5 + t)) := by
    have hh := hcut' 7 ({1, 3, 5, 8} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g11, g13, g15, g18, g31, g33, g35, g38, g51, g53, g55, g58, g71, g73, g75, g78, g81, g83, g85, g88, add_assoc] using hh
  have cut11 (hu : M 1 + M 3 + M 6 + M 8 ≤ n/2) (hl : n/2 ≤ M 7 + (M 1 + M 3 + M 6 + M 8)) :
      n^2 * M 7 < 25 * (M 7 * (Y 1 + Y 3 + Y 6 + Y 1 + Y 3 + Y 6) +
        2 * (n/2 - (M 1 + M 3 + M 6 + M 8)) * (X 1 + X 3 + X 6 + t)) := by
    have hh := hcut' 7 ({1, 3, 6, 8} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g11, g13, g16, g18, g31, g33, g36, g38, g61, g63, g66, g68, g71, g73, g76, g78, g81, g83, g86, g88, add_assoc] using hh
  have cut12 (hu : M 1 + M 3 + M 8 ≤ n/2) (hl : n/2 ≤ M 7 + (M 1 + M 3 + M 8)) :
      n^2 * M 7 < 25 * (M 7 * (Y 1 + Y 3 + Y 1 + Y 3) +
        2 * (n/2 - (M 1 + M 3 + M 8)) * (X 1 + X 3 + t)) := by
    have hh := hcut' 7 ({1, 3, 8} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g11, g13, g18, g31, g33, g38, g71, g73, g78, g81, g83, g88, add_assoc] using hh
  have cut13 (hu : M 1 + M 4 + M 6 ≤ n/2) (hl : n/2 ≤ M 7 + (M 1 + M 4 + M 6)) :
      n^2 * M 7 < 25 * (M 7 * (0) +
        2 * (n/2 - (M 1 + M 4 + M 6)) * (X 1 + X 4 + X 6)) := by
    have hh := hcut' 7 ({1, 4, 6} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g11, g14, g16, g41, g44, g46, g61, g64, g66, g71, g74, g76, add_assoc] using hh
  have cut14 (hu : M 1 + M 4 + M 6 + M 8 ≤ n/2) (hl : n/2 ≤ M 7 + (M 1 + M 4 + M 6 + M 8)) :
      n^2 * M 7 < 25 * (M 7 * (Y 1 + Y 4 + Y 6 + Y 1 + Y 4 + Y 6) +
        2 * (n/2 - (M 1 + M 4 + M 6 + M 8)) * (X 1 + X 4 + X 6 + t)) := by
    have hh := hcut' 7 ({1, 4, 6, 8} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g11, g14, g16, g18, g41, g44, g46, g48, g61, g64, g66, g68, g71, g74, g76, g78, g81, g84, g86, g88, add_assoc] using hh
  have cut15 (hu : M 1 + M 8 ≤ n/2) (hl : n/2 ≤ M 7 + (M 1 + M 8)) :
      n^2 * M 7 < 25 * (M 7 * (Y 1 + Y 1) +
        2 * (n/2 - (M 1 + M 8)) * (X 1 + t)) := by
    have hh := hcut' 7 ({1, 8} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g11, g18, g71, g78, g81, g88, add_assoc] using hh
  have cut16 (hu : M 2 + M 4 + M 6 ≤ n/2) (hl : n/2 ≤ M 7 + (M 2 + M 4 + M 6)) :
      n^2 * M 7 < 25 * (M 7 * (0) +
        2 * (n/2 - (M 2 + M 4 + M 6)) * (X 2 + X 4 + X 6)) := by
    have hh := hcut' 7 ({2, 4, 6} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g22, g24, g26, g42, g44, g46, g62, g64, g66, g72, g74, g76, add_assoc] using hh
  have cut17 (hu : M 3 + M 8 ≤ n/2) (hl : n/2 ≤ M 7 + (M 3 + M 8)) :
      n^2 * M 7 < 25 * (M 7 * (Y 3 + Y 3) +
        2 * (n/2 - (M 3 + M 8)) * (X 3 + t)) := by
    have hh := hcut' 7 ({3, 8} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g33, g38, g73, g78, g83, g88, add_assoc] using hh
  have cut18 (hu : M 8 ≤ n/2) (hl : n/2 ≤ M 7 + (M 8)) :
      n^2 * M 7 < 25 * (M 7 * (0) +
        2 * (n/2 - (M 8)) * (t)) := by
    have hh := hcut' 7 ({8} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g78, g88, add_assoc] using hh
  have cut19 (hu : M 0 + M 1 + M 3 + M 5 ≤ n/2) (hl : n/2 ≤ M 8 + (M 0 + M 1 + M 3 + M 5)) :
      n^2 * M 8 < 25 * (M 8 * (M 0 * M 1 + M 0 * M 1) +
        2 * (n/2 - (M 0 + M 1 + M 3 + M 5)) * (Y 0 + Y 1 + Y 3 + Y 5)) := by
    have hh := hcut' 8 ({0, 1, 3, 5} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g00, g01, g03, g05, g10, g11, g13, g15, g30, g31, g33, g35, g50, g51, g53, g55, g80, g81, g83, g85, add_assoc] using hh
  have cut20 (hu : M 0 + M 1 + M 3 + M 5 + M 7 ≤ n/2) (hl : n/2 ≤ M 8 + (M 0 + M 1 + M 3 + M 5 + M 7)) :
      n^2 * M 8 < 25 * (M 8 * (M 0 * M 1 + X 0 + M 0 * M 1 + X 1 + X 3 + X 5 + X 0 + X 1 + X 3 + X 5) +
        2 * (n/2 - (M 0 + M 1 + M 3 + M 5 + M 7)) * (Y 0 + Y 1 + Y 3 + Y 5 + t)) := by
    have hh := hcut' 8 ({0, 1, 3, 5, 7} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g00, g01, g03, g05, g07, g10, g11, g13, g15, g17, g30, g31, g33, g35, g37, g50, g51, g53, g55, g57, g70, g71, g73, g75, g77, g80, g81, g83, g85, g87, add_assoc] using hh
  have cut21 (hu : M 0 + M 2 ≤ n/2) (hl : n/2 ≤ M 8 + (M 0 + M 2)) :
      n^2 * M 8 < 25 * (M 8 * (0) +
        2 * (n/2 - (M 0 + M 2)) * (Y 0 + Y 2)) := by
    have hh := hcut' 8 ({0, 2} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g00, g02, g20, g22, g80, g82, add_assoc] using hh
  have cut22 (hu : M 0 + M 2 + M 3 ≤ n/2) (hl : n/2 ≤ M 8 + (M 0 + M 2 + M 3)) :
      n^2 * M 8 < 25 * (M 8 * (M 2 * M 3 + M 2 * M 3) +
        2 * (n/2 - (M 0 + M 2 + M 3)) * (Y 0 + Y 2 + Y 3)) := by
    have hh := hcut' 8 ({0, 2, 3} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g00, g02, g03, g20, g22, g23, g30, g32, g33, g80, g82, g83, add_assoc] using hh
  have cut23 (hu : M 0 + M 2 + M 3 + M 5 ≤ n/2) (hl : n/2 ≤ M 8 + (M 0 + M 2 + M 3 + M 5)) :
      n^2 * M 8 < 25 * (M 8 * (M 2 * M 3 + M 2 * M 3) +
        2 * (n/2 - (M 0 + M 2 + M 3 + M 5)) * (Y 0 + Y 2 + Y 3 + Y 5)) := by
    have hh := hcut' 8 ({0, 2, 3, 5} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g00, g02, g03, g05, g20, g22, g23, g25, g30, g32, g33, g35, g50, g52, g53, g55, g80, g82, g83, g85, add_assoc] using hh
  have cut24 (hu : M 0 + M 2 + M 3 + M 5 + M 7 ≤ n/2) (hl : n/2 ≤ M 8 + (M 0 + M 2 + M 3 + M 5 + M 7)) :
      n^2 * M 8 < 25 * (M 8 * (X 0 + M 2 * M 3 + X 2 + M 2 * M 3 + X 3 + X 5 + X 0 + X 2 + X 3 + X 5) +
        2 * (n/2 - (M 0 + M 2 + M 3 + M 5 + M 7)) * (Y 0 + Y 2 + Y 3 + Y 5 + t)) := by
    have hh := hcut' 8 ({0, 2, 3, 5, 7} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g00, g02, g03, g05, g07, g20, g22, g23, g25, g27, g30, g32, g33, g35, g37, g50, g52, g53, g55, g57, g70, g72, g73, g75, g77, g80, g82, g83, g85, g87, add_assoc] using hh
  have cut25 (hu : M 0 + M 2 + M 4 ≤ n/2) (hl : n/2 ≤ M 8 + (M 0 + M 2 + M 4)) :
      n^2 * M 8 < 25 * (M 8 * (0) +
        2 * (n/2 - (M 0 + M 2 + M 4)) * (Y 0 + Y 2 + Y 4)) := by
    have hh := hcut' 8 ({0, 2, 4} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g00, g02, g04, g20, g22, g24, g40, g42, g44, g80, g82, g84, add_assoc] using hh
  have cut26 (hu : M 0 + M 2 + M 4 + M 5 ≤ n/2) (hl : n/2 ≤ M 8 + (M 0 + M 2 + M 4 + M 5)) :
      n^2 * M 8 < 25 * (M 8 * (M 4 * M 5 + M 4 * M 5) +
        2 * (n/2 - (M 0 + M 2 + M 4 + M 5)) * (Y 0 + Y 2 + Y 4 + Y 5)) := by
    have hh := hcut' 8 ({0, 2, 4, 5} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g00, g02, g04, g05, g20, g22, g24, g25, g40, g42, g44, g45, g50, g52, g54, g55, g80, g82, g84, g85, add_assoc] using hh
  have cut27 (hu : M 0 + M 2 + M 4 + M 6 ≤ n/2) (hl : n/2 ≤ M 8 + (M 0 + M 2 + M 4 + M 6)) :
      n^2 * M 8 < 25 * (M 8 * (M 6 * M 0 + M 6 * M 0) +
        2 * (n/2 - (M 0 + M 2 + M 4 + M 6)) * (Y 0 + Y 2 + Y 4 + Y 6)) := by
    have hh := hcut' 8 ({0, 2, 4, 6} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g00, g02, g04, g06, g20, g22, g24, g26, g40, g42, g44, g46, g60, g62, g64, g66, g80, g82, g84, g86, add_assoc] using hh
  have cut28 (hu : M 0 + M 2 + M 5 ≤ n/2) (hl : n/2 ≤ M 8 + (M 0 + M 2 + M 5)) :
      n^2 * M 8 < 25 * (M 8 * (0) +
        2 * (n/2 - (M 0 + M 2 + M 5)) * (Y 0 + Y 2 + Y 5)) := by
    have hh := hcut' 8 ({0, 2, 5} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g00, g02, g05, g20, g22, g25, g50, g52, g55, g80, g82, g85, add_assoc] using hh
  have cut29 (hu : M 0 + M 2 + M 5 + M 7 ≤ n/2) (hl : n/2 ≤ M 8 + (M 0 + M 2 + M 5 + M 7)) :
      n^2 * M 8 < 25 * (M 8 * (X 0 + X 2 + X 5 + X 0 + X 2 + X 5) +
        2 * (n/2 - (M 0 + M 2 + M 5 + M 7)) * (Y 0 + Y 2 + Y 5 + t)) := by
    have hh := hcut' 8 ({0, 2, 5, 7} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g00, g02, g05, g07, g20, g22, g25, g27, g50, g52, g55, g57, g70, g72, g75, g77, g80, g82, g85, g87, add_assoc] using hh
  have cut30 (hu : M 0 + M 3 + M 5 ≤ n/2) (hl : n/2 ≤ M 8 + (M 0 + M 3 + M 5)) :
      n^2 * M 8 < 25 * (M 8 * (0) +
        2 * (n/2 - (M 0 + M 3 + M 5)) * (Y 0 + Y 3 + Y 5)) := by
    have hh := hcut' 8 ({0, 3, 5} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g00, g03, g05, g30, g33, g35, g50, g53, g55, g80, g83, g85, add_assoc] using hh
  have cut31 (hu : M 0 + M 3 + M 5 + M 7 ≤ n/2) (hl : n/2 ≤ M 8 + (M 0 + M 3 + M 5 + M 7)) :
      n^2 * M 8 < 25 * (M 8 * (X 0 + X 3 + X 5 + X 0 + X 3 + X 5) +
        2 * (n/2 - (M 0 + M 3 + M 5 + M 7)) * (Y 0 + Y 3 + Y 5 + t)) := by
    have hh := hcut' 8 ({0, 3, 5, 7} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g00, g03, g05, g07, g30, g33, g35, g37, g50, g53, g55, g57, g70, g73, g75, g77, g80, g83, g85, g87, add_assoc] using hh
  have cut32 (hu : M 1 + M 2 + M 3 + M 5 ≤ n/2) (hl : n/2 ≤ M 8 + (M 1 + M 2 + M 3 + M 5)) :
      n^2 * M 8 < 25 * (M 8 * (M 1 * M 2 + M 1 * M 2 + M 2 * M 3 + M 2 * M 3) +
        2 * (n/2 - (M 1 + M 2 + M 3 + M 5)) * (Y 1 + Y 2 + Y 3 + Y 5)) := by
    have hh := hcut' 8 ({1, 2, 3, 5} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g11, g12, g13, g15, g21, g22, g23, g25, g31, g32, g33, g35, g51, g52, g53, g55, g81, g82, g83, g85, add_assoc] using hh
  have cut33 (hu : M 1 + M 2 + M 3 + M 6 ≤ n/2) (hl : n/2 ≤ M 8 + (M 1 + M 2 + M 3 + M 6)) :
      n^2 * M 8 < 25 * (M 8 * (M 1 * M 2 + M 1 * M 2 + M 2 * M 3 + M 2 * M 3) +
        2 * (n/2 - (M 1 + M 2 + M 3 + M 6)) * (Y 1 + Y 2 + Y 3 + Y 6)) := by
    have hh := hcut' 8 ({1, 2, 3, 6} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g11, g12, g13, g16, g21, g22, g23, g26, g31, g32, g33, g36, g61, g62, g63, g66, g81, g82, g83, g86, add_assoc] using hh
  have cut34 (hu : M 1 + M 2 + M 4 ≤ n/2) (hl : n/2 ≤ M 8 + (M 1 + M 2 + M 4)) :
      n^2 * M 8 < 25 * (M 8 * (M 1 * M 2 + M 1 * M 2) +
        2 * (n/2 - (M 1 + M 2 + M 4)) * (Y 1 + Y 2 + Y 4)) := by
    have hh := hcut' 8 ({1, 2, 4} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g11, g12, g14, g21, g22, g24, g41, g42, g44, g81, g82, g84, add_assoc] using hh
  have cut35 (hu : M 1 + M 2 + M 4 + M 6 ≤ n/2) (hl : n/2 ≤ M 8 + (M 1 + M 2 + M 4 + M 6)) :
      n^2 * M 8 < 25 * (M 8 * (M 1 * M 2 + M 1 * M 2) +
        2 * (n/2 - (M 1 + M 2 + M 4 + M 6)) * (Y 1 + Y 2 + Y 4 + Y 6)) := by
    have hh := hcut' 8 ({1, 2, 4, 6} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g11, g12, g14, g16, g21, g22, g24, g26, g41, g42, g44, g46, g61, g62, g64, g66, g81, g82, g84, g86, add_assoc] using hh
  have cut36 (hu : M 1 + M 2 + M 4 + M 6 + M 7 ≤ n/2) (hl : n/2 ≤ M 8 + (M 1 + M 2 + M 4 + M 6 + M 7)) :
      n^2 * M 8 < 25 * (M 8 * (M 1 * M 2 + X 1 + M 1 * M 2 + X 2 + X 4 + X 6 + X 1 + X 2 + X 4 + X 6) +
        2 * (n/2 - (M 1 + M 2 + M 4 + M 6 + M 7)) * (Y 1 + Y 2 + Y 4 + Y 6 + t)) := by
    have hh := hcut' 8 ({1, 2, 4, 6, 7} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g11, g12, g14, g16, g17, g21, g22, g24, g26, g27, g41, g42, g44, g46, g47, g61, g62, g64, g66, g67, g71, g72, g74, g76, g77, g81, g82, g84, g86, g87, add_assoc] using hh
  have cut37 (hu : M 1 + M 3 + M 4 + M 6 ≤ n/2) (hl : n/2 ≤ M 8 + (M 1 + M 3 + M 4 + M 6)) :
      n^2 * M 8 < 25 * (M 8 * (M 3 * M 4 + M 3 * M 4) +
        2 * (n/2 - (M 1 + M 3 + M 4 + M 6)) * (Y 1 + Y 3 + Y 4 + Y 6)) := by
    have hh := hcut' 8 ({1, 3, 4, 6} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g11, g13, g14, g16, g31, g33, g34, g36, g41, g43, g44, g46, g61, g63, g64, g66, g81, g83, g84, g86, add_assoc] using hh
  have cut38 (hu : M 1 + M 3 + M 4 + M 6 + M 7 ≤ n/2) (hl : n/2 ≤ M 8 + (M 1 + M 3 + M 4 + M 6 + M 7)) :
      n^2 * M 8 < 25 * (M 8 * (X 1 + M 3 * M 4 + X 3 + M 3 * M 4 + X 4 + X 6 + X 1 + X 3 + X 4 + X 6) +
        2 * (n/2 - (M 1 + M 3 + M 4 + M 6 + M 7)) * (Y 1 + Y 3 + Y 4 + Y 6 + t)) := by
    have hh := hcut' 8 ({1, 3, 4, 6, 7} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g11, g13, g14, g16, g17, g31, g33, g34, g36, g37, g41, g43, g44, g46, g47, g61, g63, g64, g66, g67, g71, g73, g74, g76, g77, g81, g83, g84, g86, g87, add_assoc] using hh
  have cut39 (hu : M 1 + M 3 + M 5 + M 6 ≤ n/2) (hl : n/2 ≤ M 8 + (M 1 + M 3 + M 5 + M 6)) :
      n^2 * M 8 < 25 * (M 8 * (M 5 * M 6 + M 5 * M 6) +
        2 * (n/2 - (M 1 + M 3 + M 5 + M 6)) * (Y 1 + Y 3 + Y 5 + Y 6)) := by
    have hh := hcut' 8 ({1, 3, 5, 6} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g11, g13, g15, g16, g31, g33, g35, g36, g51, g53, g55, g56, g61, g63, g65, g66, g81, g83, g85, g86, add_assoc] using hh
  have cut40 (hu : M 1 + M 3 + M 5 + M 6 + M 7 ≤ n/2) (hl : n/2 ≤ M 8 + (M 1 + M 3 + M 5 + M 6 + M 7)) :
      n^2 * M 8 < 25 * (M 8 * (X 1 + X 3 + M 5 * M 6 + X 5 + M 5 * M 6 + X 6 + X 1 + X 3 + X 5 + X 6) +
        2 * (n/2 - (M 1 + M 3 + M 5 + M 6 + M 7)) * (Y 1 + Y 3 + Y 5 + Y 6 + t)) := by
    have hh := hcut' 8 ({1, 3, 5, 6, 7} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g11, g13, g15, g16, g17, g31, g33, g35, g36, g37, g51, g53, g55, g56, g57, g61, g63, g65, g66, g67, g71, g73, g75, g76, g77, g81, g83, g85, g86, g87, add_assoc] using hh
  have cut41 (hu : M 1 + M 3 + M 5 + M 7 ≤ n/2) (hl : n/2 ≤ M 8 + (M 1 + M 3 + M 5 + M 7)) :
      n^2 * M 8 < 25 * (M 8 * (X 1 + X 3 + X 5 + X 1 + X 3 + X 5) +
        2 * (n/2 - (M 1 + M 3 + M 5 + M 7)) * (Y 1 + Y 3 + Y 5 + t)) := by
    have hh := hcut' 8 ({1, 3, 5, 7} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g11, g13, g15, g17, g31, g33, g35, g37, g51, g53, g55, g57, g71, g73, g75, g77, g81, g83, g85, g87, add_assoc] using hh
  have cut42 (hu : M 1 + M 3 + M 6 + M 7 ≤ n/2) (hl : n/2 ≤ M 8 + (M 1 + M 3 + M 6 + M 7)) :
      n^2 * M 8 < 25 * (M 8 * (X 1 + X 3 + X 6 + X 1 + X 3 + X 6) +
        2 * (n/2 - (M 1 + M 3 + M 6 + M 7)) * (Y 1 + Y 3 + Y 6 + t)) := by
    have hh := hcut' 8 ({1, 3, 6, 7} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g11, g13, g16, g17, g31, g33, g36, g37, g61, g63, g66, g67, g71, g73, g76, g77, g81, g83, g86, g87, add_assoc] using hh
  have cut43 (hu : M 1 + M 4 + M 6 ≤ n/2) (hl : n/2 ≤ M 8 + (M 1 + M 4 + M 6)) :
      n^2 * M 8 < 25 * (M 8 * (0) +
        2 * (n/2 - (M 1 + M 4 + M 6)) * (Y 1 + Y 4 + Y 6)) := by
    have hh := hcut' 8 ({1, 4, 6} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g11, g14, g16, g41, g44, g46, g61, g64, g66, g81, g84, g86, add_assoc] using hh
  have cut44 (hu : M 1 + M 4 + M 6 + M 7 ≤ n/2) (hl : n/2 ≤ M 8 + (M 1 + M 4 + M 6 + M 7)) :
      n^2 * M 8 < 25 * (M 8 * (X 1 + X 4 + X 6 + X 1 + X 4 + X 6) +
        2 * (n/2 - (M 1 + M 4 + M 6 + M 7)) * (Y 1 + Y 4 + Y 6 + t)) := by
    have hh := hcut' 8 ({1, 4, 6, 7} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g11, g14, g16, g17, g41, g44, g46, g47, g61, g64, g66, g67, g71, g74, g76, g77, g81, g84, g86, g87, add_assoc] using hh
  have cut45 (hu : M 1 + M 5 + M 7 ≤ n/2) (hl : n/2 ≤ M 8 + (M 1 + M 5 + M 7)) :
      n^2 * M 8 < 25 * (M 8 * (X 1 + X 5 + X 1 + X 5) +
        2 * (n/2 - (M 1 + M 5 + M 7)) * (Y 1 + Y 5 + t)) := by
    have hh := hcut' 8 ({1, 5, 7} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g11, g15, g17, g51, g55, g57, g71, g75, g77, g81, g85, g87, add_assoc] using hh
  have cut46 (hu : M 2 + M 4 ≤ n/2) (hl : n/2 ≤ M 8 + (M 2 + M 4)) :
      n^2 * M 8 < 25 * (M 8 * (0) +
        2 * (n/2 - (M 2 + M 4)) * (Y 2 + Y 4)) := by
    have hh := hcut' 8 ({2, 4} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g22, g24, g42, g44, g82, g84, add_assoc] using hh
  have cut47 (hu : M 2 + M 4 + M 6 ≤ n/2) (hl : n/2 ≤ M 8 + (M 2 + M 4 + M 6)) :
      n^2 * M 8 < 25 * (M 8 * (0) +
        2 * (n/2 - (M 2 + M 4 + M 6)) * (Y 2 + Y 4 + Y 6)) := by
    have hh := hcut' 8 ({2, 4, 6} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g22, g24, g26, g42, g44, g46, g62, g64, g66, g82, g84, g86, add_assoc] using hh
  have cut48 (hu : M 2 + M 4 + M 6 + M 7 ≤ n/2) (hl : n/2 ≤ M 8 + (M 2 + M 4 + M 6 + M 7)) :
      n^2 * M 8 < 25 * (M 8 * (X 2 + X 4 + X 6 + X 2 + X 4 + X 6) +
        2 * (n/2 - (M 2 + M 4 + M 6 + M 7)) * (Y 2 + Y 4 + Y 6 + t)) := by
    have hh := hcut' 8 ({2, 4, 6, 7} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g22, g24, g26, g27, g42, g44, g46, g47, g62, g64, g66, g67, g72, g74, g76, g77, g82, g84, g86, g87, add_assoc] using hh
  have cut49 (hu : M 3 + M 6 + M 7 ≤ n/2) (hl : n/2 ≤ M 8 + (M 3 + M 6 + M 7)) :
      n^2 * M 8 < 25 * (M 8 * (X 3 + X 6 + X 3 + X 6) +
        2 * (n/2 - (M 3 + M 6 + M 7)) * (Y 3 + Y 6 + t)) := by
    have hh := hcut' 8 ({3, 6, 7} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g33, g36, g37, g63, g66, g67, g73, g76, g77, g83, g86, g87, add_assoc] using hh
  have cut50 (hu : M 5 + M 7 ≤ n/2) (hl : n/2 ≤ M 8 + (M 5 + M 7)) :
      n^2 * M 8 < 25 * (M 8 * (X 5 + X 5) +
        2 * (n/2 - (M 5 + M 7)) * (Y 5 + t)) := by
    have hh := hcut' 8 ({5, 7} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g55, g57, g75, g77, g85, g87, add_assoc] using hh
  have cut51 (hu : M 6 + M 7 ≤ n/2) (hl : n/2 ≤ M 8 + (M 6 + M 7)) :
      n^2 * M 8 < 25 * (M 8 * (X 6 + X 6) +
        2 * (n/2 - (M 6 + M 7)) * (Y 6 + t)) := by
    have hh := hcut' 8 ({6, 7} : Finset (Fin 9)) (by decide)
      (by simpa [Finset.sum_insert, add_assoc] using hu) (by simpa [Finset.sum_insert, add_assoc] using hl)
    simpa [Finset.sum_insert, g66, g67, g76, g77, g86, g87, add_assoc] using hh
  clear * - hn hM hP0 hP1 hOrd hJ hE ht p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 cut0 cut1 cut2 cut3 cut4 cut5 cut6 cut7 cut8 cut9 cut10 cut11 cut12 cut13 cut14 cut15 cut16 cut17 cut18 cut19 cut20 cut21 cut22 cut23 cut24 cut25 cut26 cut27 cut28 cut29 cut30 cut31 cut32 cut33 cut34 cut35 cut36 cut37 cut38 cut39 cut40 cut41 cut42 cut43 cut44 cut45 cut46 cut47 cut48 cut49 cut50 cut51
  clear_value M X Y t
  obtain ⟨hn, ha, hb, hK⟩ | ⟨hn, ha, hb, hK⟩ := hn
  ·
    by_cases b0 : M 0 ≤ 2
    ·
      by_cases b1 : M 0 ≤ 1
      ·
        by_cases b2 : M 2 ≤ 2
        ·
          by_cases b3 : M 2 ≤ 1
          ·
            by_cases b4 : M 3 ≤ 1
            ·
              have hmasses : M 0 = 1 ∧ M 1 = 1 ∧ M 2 = 1 ∧ M 3 = 1 ∧ M 4 = 5 ∧ M 5 = 2 ∧ M 6 = 1 := by
                clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4
                exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
              obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
              norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
              clear * - hJ hP0
              omega
            ·
              have hmasses : M 0 = 1 ∧ M 1 = 1 ∧ M 2 = 1 ∧ M 3 = 2 ∧ M 4 = 5 ∧ M 5 = 1 ∧ M 6 = 1 := by
                clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4
                exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
              obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
              norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
              clear * - hJ hP0
              omega
          ·
            by_cases b4 : M 1 ≤ 1
            ·
              by_cases b5 : M 3 ≤ 1
              ·
                have hmasses : M 0 = 1 ∧ M 1 = 1 ∧ M 2 = 2 ∧ M 3 = 1 ∧ M 4 = 4 ∧ M 5 = 2 ∧ M 6 = 1 := by
                  clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5
                  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                clear * - hJ hOrd hP1
                omega
              ·
                have hmasses : M 0 = 1 ∧ M 1 = 1 ∧ M 2 = 2 ∧ M 3 = 2 ∧ M 4 = 4 ∧ M 5 = 1 ∧ M 6 = 1 := by
                  clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5
                  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                clear * - hJ hP0
                omega
            ·
              have hmasses : M 0 = 1 ∧ M 1 = 2 ∧ M 2 = 2 ∧ M 3 = 1 ∧ M 4 = 4 ∧ M 5 = 1 ∧ M 6 = 1 := by
                clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4
                exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
              obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
              norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
              clear * - hJ hOrd hP1
              omega
        ·
          by_cases b3 : M 1 ≤ 1
          ·
            by_cases b4 : M 2 ≤ 3
            ·
              by_cases b5 : M 3 ≤ 1
              ·
                have hmasses : M 0 = 1 ∧ M 1 = 1 ∧ M 2 = 3 ∧ M 3 = 1 ∧ M 4 = 3 ∧ M 5 = 2 ∧ M 6 = 1 := by
                  clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5
                  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                clear * - hJ hOrd hP1
                omega
              ·
                have hmasses : M 0 = 1 ∧ M 1 = 1 ∧ M 2 = 3 ∧ M 3 = 2 ∧ M 4 = 3 ∧ M 5 = 1 ∧ M 6 = 1 := by
                  clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5
                  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                clear * - hJ hP0
                omega
            ·
              by_cases b5 : M 2 ≤ 4
              ·
                by_cases b6 : M 3 ≤ 1
                ·
                  have hmasses : M 0 = 1 ∧ M 1 = 1 ∧ M 2 = 4 ∧ M 3 = 1 ∧ M 4 = 2 ∧ M 5 = 2 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE hOrd hP1 ht
                  clear * - hE hOrd hP1 ht
                  omega
                ·
                  have hmasses : M 0 = 1 ∧ M 1 = 1 ∧ M 2 = 4 ∧ M 3 = 2 ∧ M 4 = 2 ∧ M 5 = 1 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                  clear * - hJ hP0
                  omega
              ·
                have hmasses : M 0 = 1 ∧ M 1 = 1 ∧ M 2 = 5 ∧ M 3 = 2 ∧ M 4 = 1 ∧ M 5 = 1 ∧ M 6 = 1 := by
                  clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5
                  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                clear * - hJ hP0
                omega
          ·
            by_cases b4 : M 2 ≤ 3
            ·
              have hmasses : M 0 = 1 ∧ M 1 = 2 ∧ M 2 = 3 ∧ M 3 = 1 ∧ M 4 = 3 ∧ M 5 = 1 ∧ M 6 = 1 := by
                clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4
                exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
              obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
              norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
              clear * - hJ hOrd hP1
              omega
            ·
              by_cases b5 : M 2 ≤ 4
              ·
                have hmasses : M 0 = 1 ∧ M 1 = 2 ∧ M 2 = 4 ∧ M 3 = 1 ∧ M 4 = 2 ∧ M 5 = 1 ∧ M 6 = 1 := by
                  clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5
                  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                clear * - hJ hP0
                omega
              ·
                have hmasses : M 0 = 1 ∧ M 1 = 2 ∧ M 2 = 5 ∧ M 3 = 1 ∧ M 4 = 1 ∧ M 5 = 1 ∧ M 6 = 1 := by
                  clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5
                  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                clear * - hJ hP0
                omega
      ·
        by_cases b2 : M 2 ≤ 2
        ·
          by_cases b3 : M 2 ≤ 1
          ·
            by_cases b4 : M 1 ≤ 1
            ·
              by_cases b5 : M 3 ≤ 1
              ·
                by_cases b6 : M 5 ≤ 1
                ·
                  have hmasses : M 0 = 2 ∧ M 1 = 1 ∧ M 2 = 1 ∧ M 3 = 1 ∧ M 4 = 4 ∧ M 5 = 1 ∧ M 6 = 2 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE hOrd hP1 ht
                  clear * - hE hOrd hP1 ht
                  omega
                ·
                  have hmasses : M 0 = 2 ∧ M 1 = 1 ∧ M 2 = 1 ∧ M 3 = 1 ∧ M 4 = 4 ∧ M 5 = 2 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                  clear * - hJ hOrd hP1
                  omega
              ·
                have hmasses : M 0 = 2 ∧ M 1 = 1 ∧ M 2 = 1 ∧ M 3 = 2 ∧ M 4 = 4 ∧ M 5 = 1 ∧ M 6 = 1 := by
                  clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5
                  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                clear * - hJ hP0
                omega
            ·
              have hmasses : M 0 = 2 ∧ M 1 = 2 ∧ M 2 = 1 ∧ M 3 = 1 ∧ M 4 = 4 ∧ M 5 = 1 ∧ M 6 = 1 := by
                clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4
                exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
              obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
              norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
              clear * - hJ hOrd hP1
              omega
          ·
            by_cases b4 : M 1 ≤ 1
            ·
              by_cases b5 : M 3 ≤ 1
              ·
                by_cases b6 : M 5 ≤ 1
                ·
                  have hmasses : M 0 = 2 ∧ M 1 = 1 ∧ M 2 = 2 ∧ M 3 = 1 ∧ M 4 = 3 ∧ M 5 = 1 ∧ M 6 = 2 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE hOrd hP1 ht
                  clear * - hE hOrd hP1 ht
                  omega
                ·
                  have hmasses : M 0 = 2 ∧ M 1 = 1 ∧ M 2 = 2 ∧ M 3 = 1 ∧ M 4 = 3 ∧ M 5 = 2 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                  clear * - hJ hOrd hP1
                  omega
              ·
                have hmasses : M 0 = 2 ∧ M 1 = 1 ∧ M 2 = 2 ∧ M 3 = 2 ∧ M 4 = 3 ∧ M 5 = 1 ∧ M 6 = 1 := by
                  clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5
                  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                clear * - hJ hP0
                omega
            ·
              have hmasses : M 0 = 2 ∧ M 1 = 2 ∧ M 2 = 2 ∧ M 3 = 1 ∧ M 4 = 3 ∧ M 5 = 1 ∧ M 6 = 1 := by
                clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4
                exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
              obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
              norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
              clear * - hJ hOrd hP1
              omega
        ·
          by_cases b3 : M 2 ≤ 3
          ·
            by_cases b4 : M 1 ≤ 1
            ·
              by_cases b5 : M 3 ≤ 1
              ·
                by_cases b6 : M 5 ≤ 1
                ·
                  have hmasses : M 0 = 2 ∧ M 1 = 1 ∧ M 2 = 3 ∧ M 3 = 1 ∧ M 4 = 2 ∧ M 5 = 1 ∧ M 6 = 2 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE hOrd hP1 ht
                  clear * - hE hOrd hP1 ht
                  omega
                ·
                  have hmasses : M 0 = 2 ∧ M 1 = 1 ∧ M 2 = 3 ∧ M 3 = 1 ∧ M 4 = 2 ∧ M 5 = 2 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE hOrd hP1 ht
                  clear * - hE hOrd hP1 ht
                  omega
              ·
                have hmasses : M 0 = 2 ∧ M 1 = 1 ∧ M 2 = 3 ∧ M 3 = 2 ∧ M 4 = 2 ∧ M 5 = 1 ∧ M 6 = 1 := by
                  clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5
                  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                clear * - hJ hP0
                omega
            ·
              have hmasses : M 0 = 2 ∧ M 1 = 2 ∧ M 2 = 3 ∧ M 3 = 1 ∧ M 4 = 2 ∧ M 5 = 1 ∧ M 6 = 1 := by
                clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4
                exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
              obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
              norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
              clear * - hJ hP0
              omega
          ·
            by_cases b4 : M 1 ≤ 1
            ·
              by_cases b5 : M 3 ≤ 1
              ·
                have hmasses : M 0 = 2 ∧ M 1 = 1 ∧ M 2 = 4 ∧ M 3 = 1 ∧ M 4 = 1 ∧ M 5 = 1 ∧ M 6 = 2 := by
                  clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5
                  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE hOrd hP1 ht
                clear * - hE hOrd hP1 ht
                omega
              ·
                have hmasses : M 0 = 2 ∧ M 1 = 1 ∧ M 2 = 4 ∧ M 3 = 2 ∧ M 4 = 1 ∧ M 5 = 1 ∧ M 6 = 1 := by
                  clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5
                  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                clear * - hJ hP0
                omega
            ·
              have hmasses : M 0 = 2 ∧ M 1 = 2 ∧ M 2 = 4 ∧ M 3 = 1 ∧ M 4 = 1 ∧ M 5 = 1 ∧ M 6 = 1 := by
                clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4
                exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
              obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
              norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
              clear * - hJ hP0
              omega
    ·
      by_cases b1 : M 2 ≤ 1
      ·
        by_cases b2 : M 0 ≤ 3
        ·
          by_cases b3 : M 1 ≤ 1
          ·
            by_cases b4 : M 3 ≤ 1
            ·
              by_cases b5 : M 5 ≤ 1
              ·
                have hmasses : M 0 = 3 ∧ M 1 = 1 ∧ M 2 = 1 ∧ M 3 = 1 ∧ M 4 = 3 ∧ M 5 = 1 ∧ M 6 = 2 := by
                  clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5
                  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                clear * - hJ hOrd hP1
                omega
              ·
                have hmasses : M 0 = 3 ∧ M 1 = 1 ∧ M 2 = 1 ∧ M 3 = 1 ∧ M 4 = 3 ∧ M 5 = 2 ∧ M 6 = 1 := by
                  clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5
                  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                clear * - hJ hOrd hP1
                omega
            ·
              have hmasses : M 0 = 3 ∧ M 1 = 1 ∧ M 2 = 1 ∧ M 3 = 2 ∧ M 4 = 3 ∧ M 5 = 1 ∧ M 6 = 1 := by
                clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4
                exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
              obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
              norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
              clear * - hJ hOrd hP1
              omega
          ·
            have hmasses : M 0 = 3 ∧ M 1 = 2 ∧ M 2 = 1 ∧ M 3 = 1 ∧ M 4 = 3 ∧ M 5 = 1 ∧ M 6 = 1 := by
              clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3
              exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
            obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
            norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
            clear * - hJ hOrd hP1
            omega
        ·
          by_cases b3 : M 0 ≤ 4
          ·
            by_cases b4 : M 1 ≤ 1
            ·
              by_cases b5 : M 3 ≤ 1
              ·
                by_cases b6 : M 5 ≤ 1
                ·
                  have hmasses : M 0 = 4 ∧ M 1 = 1 ∧ M 2 = 1 ∧ M 3 = 1 ∧ M 4 = 2 ∧ M 5 = 1 ∧ M 6 = 2 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                  clear * - hJ hOrd hP1
                  omega
                ·
                  have hmasses : M 0 = 4 ∧ M 1 = 1 ∧ M 2 = 1 ∧ M 3 = 1 ∧ M 4 = 2 ∧ M 5 = 2 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE hOrd hP1 ht
                  clear * - hE hOrd hP1 ht
                  omega
              ·
                have hmasses : M 0 = 4 ∧ M 1 = 1 ∧ M 2 = 1 ∧ M 3 = 2 ∧ M 4 = 2 ∧ M 5 = 1 ∧ M 6 = 1 := by
                  clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5
                  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                clear * - hJ hOrd hP1
                omega
            ·
              have hmasses : M 0 = 4 ∧ M 1 = 2 ∧ M 2 = 1 ∧ M 3 = 1 ∧ M 4 = 2 ∧ M 5 = 1 ∧ M 6 = 1 := by
                clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4
                exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
              obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
              norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
              clear * - hJ hP0
              omega
          ·
            by_cases b4 : M 1 ≤ 1
            ·
              have hmasses : M 0 = 5 ∧ M 1 = 1 ∧ M 2 = 1 ∧ M 3 = 1 ∧ M 4 = 1 ∧ M 5 = 1 ∧ M 6 = 2 := by
                clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4
                exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
              obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
              norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
              clear * - hJ hP0
              omega
            ·
              have hmasses : M 0 = 5 ∧ M 1 = 2 ∧ M 2 = 1 ∧ M 3 = 1 ∧ M 4 = 1 ∧ M 5 = 1 ∧ M 6 = 1 := by
                clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4
                exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
              obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
              norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
              clear * - hJ hP0
              omega
      ·
        by_cases b2 : M 4 ≤ 1
        ·
          by_cases b3 : M 0 ≤ 3
          ·
            by_cases b4 : M 1 ≤ 1
            ·
              by_cases b5 : M 3 ≤ 1
              ·
                have hmasses : M 0 = 3 ∧ M 1 = 1 ∧ M 2 = 3 ∧ M 3 = 1 ∧ M 4 = 1 ∧ M 5 = 1 ∧ M 6 = 2 := by
                  clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5
                  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                clear * - hJ hOrd hP1
                omega
              ·
                have hmasses : M 0 = 3 ∧ M 1 = 1 ∧ M 2 = 3 ∧ M 3 = 2 ∧ M 4 = 1 ∧ M 5 = 1 ∧ M 6 = 1 := by
                  clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5
                  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                clear * - hJ hOrd hP1
                omega
            ·
              have hmasses : M 0 = 3 ∧ M 1 = 2 ∧ M 2 = 3 ∧ M 3 = 1 ∧ M 4 = 1 ∧ M 5 = 1 ∧ M 6 = 1 := by
                clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4
                exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
              obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
              norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
              clear * - hJ hP0
              omega
          ·
            by_cases b4 : M 1 ≤ 1
            ·
              by_cases b5 : M 3 ≤ 1
              ·
                have hmasses : M 0 = 4 ∧ M 1 = 1 ∧ M 2 = 2 ∧ M 3 = 1 ∧ M 4 = 1 ∧ M 5 = 1 ∧ M 6 = 2 := by
                  clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5
                  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                clear * - hJ hOrd hP1
                omega
              ·
                have hmasses : M 0 = 4 ∧ M 1 = 1 ∧ M 2 = 2 ∧ M 3 = 2 ∧ M 4 = 1 ∧ M 5 = 1 ∧ M 6 = 1 := by
                  clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5
                  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                clear * - hJ hOrd hP1
                omega
            ·
              have hmasses : M 0 = 4 ∧ M 1 = 2 ∧ M 2 = 2 ∧ M 3 = 1 ∧ M 4 = 1 ∧ M 5 = 1 ∧ M 6 = 1 := by
                clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4
                exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
              obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
              norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
              clear * - hJ hP0
              omega
        ·
          by_cases b3 : M 1 ≤ 1
          ·
            by_cases b4 : M 3 ≤ 1
            ·
              by_cases b5 : M 5 ≤ 1
              ·
                have hmasses : M 0 = 3 ∧ M 1 = 1 ∧ M 2 = 2 ∧ M 3 = 1 ∧ M 4 = 2 ∧ M 5 = 1 ∧ M 6 = 2 := by
                  clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5
                  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                clear * - hJ hOrd hP1
                omega
              ·
                have hmasses : M 0 = 3 ∧ M 1 = 1 ∧ M 2 = 2 ∧ M 3 = 1 ∧ M 4 = 2 ∧ M 5 = 2 ∧ M 6 = 1 := by
                  clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5
                  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE hOrd hP1 ht
                clear * - hE hOrd hP1 ht
                omega
            ·
              have hmasses : M 0 = 3 ∧ M 1 = 1 ∧ M 2 = 2 ∧ M 3 = 2 ∧ M 4 = 2 ∧ M 5 = 1 ∧ M 6 = 1 := by
                clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4
                exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
              obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
              norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
              clear * - hJ hOrd hP1
              omega
          ·
            have hmasses : M 0 = 3 ∧ M 1 = 2 ∧ M 2 = 2 ∧ M 3 = 1 ∧ M 4 = 2 ∧ M 5 = 1 ∧ M 6 = 1 := by
              clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3
              exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
            obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
            norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
            clear * - hJ hP0
            omega
  ·
    by_cases b0 : M 0 ≤ 2
    ·
      by_cases b1 : M 3 ≤ 1
      ·
        by_cases b2 : M 4 ≤ 3
        ·
          by_cases b3 : M 4 ≤ 2
          ·
            by_cases b4 : M 1 ≤ 2
            ·
              by_cases b5 : M 2 ≤ 4
              ·
                by_cases b6 : M 1 ≤ 1
                ·
                  have hmasses : M 0 = 2 ∧ M 1 = 1 ∧ M 2 = 4 ∧ M 3 = 1 ∧ M 4 = 2 ∧ M 5 = 2 ∧ M 6 = 2 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  have u28 := cut28 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u16 := cut16 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u47 := cut47 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u37 := cut37 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u20 := cut20 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u16 u18 u20 u28 u37 u47
                  clear * - hE u16 u18 u20 u28 u37 u47
                  omega
                ·
                  by_cases b7 : M 5 ≤ 1
                  ·
                    have hmasses : M 0 = 2 ∧ M 1 = 2 ∧ M 2 = 4 ∧ M 3 = 1 ∧ M 4 = 2 ∧ M 5 = 1 ∧ M 6 = 2 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    have u25 := cut25 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u39 := cut39 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u29 := cut29 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u38 := cut38 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u18 u25 u29 u38 u39
                    clear * - hE u18 u25 u29 u38 u39
                    omega
                  ·
                    have hmasses : M 0 = 2 ∧ M 1 = 2 ∧ M 2 = 4 ∧ M 3 = 1 ∧ M 4 = 2 ∧ M 5 = 2 ∧ M 6 = 1 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    have u2 := cut2 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u25 := cut25 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u28 := cut28 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u37 := cut37 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u40 := cut40 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u18 u2 u25 u28 u37 u40
                    clear * - hE u18 u2 u25 u28 u37 u40
                    omega
              ·
                by_cases b6 : M 0 ≤ 1
                ·
                  have hmasses : M 0 = 1 ∧ M 1 = 2 ∧ M 2 = 5 ∧ M 3 = 1 ∧ M 4 = 2 ∧ M 5 = 2 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  have u4 := cut4 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u27 := cut27 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u41 := cut41 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u10 := cut10 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u10 u18 u27 u4 u41
                  clear * - hE u10 u18 u27 u4 u41
                  omega
                ·
                  have hmasses : M 0 = 2 ∧ M 1 = 2 ∧ M 2 = 5 ∧ M 3 = 1 ∧ M 4 = 1 ∧ M 5 = 1 ∧ M 6 = 2 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                  clear * - hJ hOrd hP1
                  omega
            ·
              by_cases b5 : M 0 ≤ 1
              ·
                by_cases b6 : M 2 ≤ 5
                ·
                  have hmasses : M 0 = 1 ∧ M 1 = 3 ∧ M 2 = 5 ∧ M 3 = 1 ∧ M 4 = 2 ∧ M 5 = 1 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                  clear * - hJ hP0
                  omega
                ·
                  have hmasses : M 0 = 1 ∧ M 1 = 3 ∧ M 2 = 6 ∧ M 3 = 1 ∧ M 4 = 1 ∧ M 5 = 1 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                  clear * - hJ hP0
                  omega
              ·
                by_cases b6 : M 2 ≤ 4
                ·
                  have hmasses : M 0 = 2 ∧ M 1 = 3 ∧ M 2 = 4 ∧ M 3 = 1 ∧ M 4 = 2 ∧ M 5 = 1 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                  clear * - hJ hP0
                  omega
                ·
                  have hmasses : M 0 = 2 ∧ M 1 = 3 ∧ M 2 = 5 ∧ M 3 = 1 ∧ M 4 = 1 ∧ M 5 = 1 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                  clear * - hJ hP0
                  omega
          ·
            by_cases b4 : M 0 ≤ 1
            ·
              by_cases b5 : M 1 ≤ 1
              ·
                have hmasses : M 0 = 1 ∧ M 1 = 1 ∧ M 2 = 4 ∧ M 3 = 1 ∧ M 4 = 3 ∧ M 5 = 3 ∧ M 6 = 1 := by
                  clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5
                  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                have u19 := cut19 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                have u16 := cut16 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                have u47 := cut47 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                have u20 := cut20 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u16 u18 u19 u20 u47
                clear * - hE u16 u18 u19 u20 u47
                omega
              ·
                by_cases b6 : M 1 ≤ 2
                ·
                  have hmasses : M 0 = 1 ∧ M 1 = 2 ∧ M 2 = 4 ∧ M 3 = 1 ∧ M 4 = 3 ∧ M 5 = 2 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  have u4 := cut4 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u27 := cut27 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u41 := cut41 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u10 := cut10 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u10 u18 u27 u4 u41
                  clear * - hE u10 u18 u27 u4 u41
                  omega
                ·
                  have hmasses : M 0 = 1 ∧ M 1 = 3 ∧ M 2 = 4 ∧ M 3 = 1 ∧ M 4 = 3 ∧ M 5 = 1 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                  clear * - hJ hOrd hP1
                  omega
            ·
              by_cases b5 : M 1 ≤ 1
              ·
                by_cases b6 : M 5 ≤ 2
                ·
                  have hmasses : M 0 = 2 ∧ M 1 = 1 ∧ M 2 = 3 ∧ M 3 = 1 ∧ M 4 = 3 ∧ M 5 = 2 ∧ M 6 = 2 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  have u28 := cut28 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u43 := cut43 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u29 := cut29 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u44 := cut44 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u38 := cut38 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u17 := cut17 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u17 u18 u28 u29 u38 u43 u44
                  clear * - hE u17 u18 u28 u29 u38 u43 u44
                  omega
                ·
                  have hmasses : M 0 = 2 ∧ M 1 = 1 ∧ M 2 = 3 ∧ M 3 = 1 ∧ M 4 = 3 ∧ M 5 = 3 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  have u30 := cut30 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u47 := cut47 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u31 := cut31 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u20 := cut20 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u48 := cut48 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u15 := cut15 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u15 u18 u20 u30 u31 u47 u48
                  clear * - hE u15 u18 u20 u30 u31 u47 u48
                  omega
              ·
                by_cases b6 : M 1 ≤ 2
                ·
                  by_cases b7 : M 5 ≤ 1
                  ·
                    have hmasses : M 0 = 2 ∧ M 1 = 2 ∧ M 2 = 3 ∧ M 3 = 1 ∧ M 4 = 3 ∧ M 5 = 1 ∧ M 6 = 2 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    have u28 := cut28 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u43 := cut43 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u29 := cut29 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u24 := cut24 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u44 := cut44 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u17 := cut17 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u17 u18 u24 u28 u29 u43 u44
                    clear * - hE u17 u18 u24 u28 u29 u43 u44
                    omega
                  ·
                    have hmasses : M 0 = 2 ∧ M 1 = 2 ∧ M 2 = 3 ∧ M 3 = 1 ∧ M 4 = 3 ∧ M 5 = 2 ∧ M 6 = 1 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    have u28 := cut28 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u43 := cut43 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u29 := cut29 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u44 := cut44 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u38 := cut38 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u17 := cut17 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u17 u18 u28 u29 u38 u43 u44
                    clear * - hE u17 u18 u28 u29 u38 u43 u44
                    omega
                ·
                  have hmasses : M 0 = 2 ∧ M 1 = 3 ∧ M 2 = 3 ∧ M 3 = 1 ∧ M 4 = 3 ∧ M 5 = 1 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                  clear * - hJ hOrd hP1
                  omega
        ·
          by_cases b3 : M 1 ≤ 1
          ·
            by_cases b4 : M 0 ≤ 1
            ·
              by_cases b5 : M 2 ≤ 1
              ·
                have hmasses : M 0 = 1 ∧ M 1 = 1 ∧ M 2 = 1 ∧ M 3 = 1 ∧ M 4 = 6 ∧ M 5 = 3 ∧ M 6 = 1 := by
                  clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5
                  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                clear * - hJ hP0
                omega
              ·
                by_cases b6 : M 2 ≤ 2
                ·
                  have hmasses : M 0 = 1 ∧ M 1 = 1 ∧ M 2 = 2 ∧ M 3 = 1 ∧ M 4 = 5 ∧ M 5 = 3 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                  clear * - hJ hOrd hP1
                  omega
                ·
                  have hmasses : M 0 = 1 ∧ M 1 = 1 ∧ M 2 = 3 ∧ M 3 = 1 ∧ M 4 = 4 ∧ M 5 = 3 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE hOrd hP1 ht
                  clear * - hE hOrd hP1 ht
                  omega
            ·
              by_cases b5 : M 2 ≤ 1
              ·
                by_cases b6 : M 5 ≤ 2
                ·
                  have hmasses : M 0 = 2 ∧ M 1 = 1 ∧ M 2 = 1 ∧ M 3 = 1 ∧ M 4 = 5 ∧ M 5 = 2 ∧ M 6 = 2 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE hOrd hP1 ht
                  clear * - hE hOrd hP1 ht
                  omega
                ·
                  have hmasses : M 0 = 2 ∧ M 1 = 1 ∧ M 2 = 1 ∧ M 3 = 1 ∧ M 4 = 5 ∧ M 5 = 3 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                  clear * - hJ hOrd hP1
                  omega
              ·
                by_cases b6 : M 5 ≤ 2
                ·
                  have hmasses : M 0 = 2 ∧ M 1 = 1 ∧ M 2 = 2 ∧ M 3 = 1 ∧ M 4 = 4 ∧ M 5 = 2 ∧ M 6 = 2 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  have u19 := cut19 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u47 := cut47 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u24 := cut24 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u44 := cut44 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u18 u19 u24 u44 u47
                  clear * - hE u18 u19 u24 u44 u47
                  omega
                ·
                  have hmasses : M 0 = 2 ∧ M 1 = 1 ∧ M 2 = 2 ∧ M 3 = 1 ∧ M 4 = 4 ∧ M 5 = 3 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE hOrd hP1 ht
                  clear * - hE hOrd hP1 ht
                  omega
          ·
            by_cases b4 : M 0 ≤ 1
            ·
              by_cases b5 : M 1 ≤ 2
              ·
                by_cases b6 : M 2 ≤ 2
                ·
                  have hmasses : M 0 = 1 ∧ M 1 = 2 ∧ M 2 = 2 ∧ M 3 = 1 ∧ M 4 = 5 ∧ M 5 = 2 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  have u4 := cut4 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u27 := cut27 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u41 := cut41 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u10 := cut10 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u10 u18 u27 u4 u41
                  clear * - hE u10 u18 u27 u4 u41
                  omega
                ·
                  have hmasses : M 0 = 1 ∧ M 1 = 2 ∧ M 2 = 3 ∧ M 3 = 1 ∧ M 4 = 4 ∧ M 5 = 2 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  have u4 := cut4 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u27 := cut27 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u41 := cut41 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u10 := cut10 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u10 u18 u27 u4 u41
                  clear * - hE u10 u18 u27 u4 u41
                  omega
              ·
                have hmasses : M 0 = 1 ∧ M 1 = 3 ∧ M 2 = 3 ∧ M 3 = 1 ∧ M 4 = 4 ∧ M 5 = 1 ∧ M 6 = 1 := by
                  clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5
                  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                have u2 := cut2 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                have u25 := cut25 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                have u39 := cut39 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                have u40 := cut40 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u18 u2 u25 u39 u40
                clear * - hE u18 u2 u25 u39 u40
                omega
            ·
              by_cases b5 : M 5 ≤ 1
              ·
                by_cases b6 : M 1 ≤ 2
                ·
                  have hmasses : M 0 = 2 ∧ M 1 = 2 ∧ M 2 = 2 ∧ M 3 = 1 ∧ M 4 = 4 ∧ M 5 = 1 ∧ M 6 = 2 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  have u2 := cut2 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u25 := cut25 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u23 := cut23 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u43 := cut43 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u40 := cut40 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u18 u2 u23 u25 u40 u43
                  clear * - hE u18 u2 u23 u25 u40 u43
                  omega
                ·
                  have hmasses : M 0 = 2 ∧ M 1 = 3 ∧ M 2 = 2 ∧ M 3 = 1 ∧ M 4 = 4 ∧ M 5 = 1 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  have u2 := cut2 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u25 := cut25 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u39 := cut39 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u40 := cut40 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u18 u2 u25 u39 u40
                  clear * - hE u18 u2 u25 u39 u40
                  omega
              ·
                by_cases b6 : M 2 ≤ 1
                ·
                  have hmasses : M 0 = 2 ∧ M 1 = 2 ∧ M 2 = 1 ∧ M 3 = 1 ∧ M 4 = 5 ∧ M 5 = 2 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  have u23 := cut23 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u13 := cut13 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u43 := cut43 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u24 := cut24 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u13 u18 u23 u24 u43
                  clear * - hE u13 u18 u23 u24 u43
                  omega
                ·
                  have hmasses : M 0 = 2 ∧ M 1 = 2 ∧ M 2 = 2 ∧ M 3 = 1 ∧ M 4 = 4 ∧ M 5 = 2 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  have u25 := cut25 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u39 := cut39 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u24 := cut24 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u44 := cut44 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u18 u24 u25 u39 u44
                  clear * - hE u18 u24 u25 u39 u44
                  omega
      ·
        by_cases b2 : M 0 ≤ 1
        ·
          by_cases b3 : M 2 ≤ 3
          ·
            by_cases b4 : M 2 ≤ 2
            ·
              by_cases b5 : M 2 ≤ 1
              ·
                by_cases b6 : M 3 ≤ 2
                ·
                  have hmasses : M 0 = 1 ∧ M 1 = 1 ∧ M 2 = 1 ∧ M 3 = 2 ∧ M 4 = 6 ∧ M 5 = 2 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                  clear * - hJ hP0
                  omega
                ·
                  have hmasses : M 0 = 1 ∧ M 1 = 1 ∧ M 2 = 1 ∧ M 3 = 3 ∧ M 4 = 6 ∧ M 5 = 1 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                  clear * - hJ hP0
                  omega
              ·
                by_cases b6 : M 1 ≤ 1
                ·
                  by_cases b7 : M 3 ≤ 2
                  ·
                    have hmasses : M 0 = 1 ∧ M 1 = 1 ∧ M 2 = 2 ∧ M 3 = 2 ∧ M 4 = 5 ∧ M 5 = 2 ∧ M 6 = 1 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                    clear * - hJ hP0
                    omega
                  ·
                    have hmasses : M 0 = 1 ∧ M 1 = 1 ∧ M 2 = 2 ∧ M 3 = 3 ∧ M 4 = 5 ∧ M 5 = 1 ∧ M 6 = 1 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                    clear * - hJ hP0
                    omega
                ·
                  have hmasses : M 0 = 1 ∧ M 1 = 2 ∧ M 2 = 2 ∧ M 3 = 2 ∧ M 4 = 5 ∧ M 5 = 1 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                  clear * - hJ hOrd hP1
                  omega
            ·
              by_cases b5 : M 1 ≤ 1
              ·
                by_cases b6 : M 3 ≤ 2
                ·
                  have hmasses : M 0 = 1 ∧ M 1 = 1 ∧ M 2 = 3 ∧ M 3 = 2 ∧ M 4 = 4 ∧ M 5 = 2 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                  clear * - hJ hP0
                  omega
                ·
                  have hmasses : M 0 = 1 ∧ M 1 = 1 ∧ M 2 = 3 ∧ M 3 = 3 ∧ M 4 = 4 ∧ M 5 = 1 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                  clear * - hJ hP0
                  omega
              ·
                have hmasses : M 0 = 1 ∧ M 1 = 2 ∧ M 2 = 3 ∧ M 3 = 2 ∧ M 4 = 4 ∧ M 5 = 1 ∧ M 6 = 1 := by
                  clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5
                  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                clear * - hJ hP0
                omega
          ·
            by_cases b4 : M 1 ≤ 1
            ·
              by_cases b5 : M 2 ≤ 4
              ·
                by_cases b6 : M 3 ≤ 2
                ·
                  have hmasses : M 0 = 1 ∧ M 1 = 1 ∧ M 2 = 4 ∧ M 3 = 2 ∧ M 4 = 3 ∧ M 5 = 2 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                  clear * - hJ hOrd hP1
                  omega
                ·
                  have hmasses : M 0 = 1 ∧ M 1 = 1 ∧ M 2 = 4 ∧ M 3 = 3 ∧ M 4 = 3 ∧ M 5 = 1 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                  clear * - hJ hP0
                  omega
              ·
                by_cases b6 : M 2 ≤ 5
                ·
                  by_cases b7 : M 3 ≤ 2
                  ·
                    have hmasses : M 0 = 1 ∧ M 1 = 1 ∧ M 2 = 5 ∧ M 3 = 2 ∧ M 4 = 2 ∧ M 5 = 2 ∧ M 6 = 1 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                    clear * - hJ hOrd hP1
                    omega
                  ·
                    have hmasses : M 0 = 1 ∧ M 1 = 1 ∧ M 2 = 5 ∧ M 3 = 3 ∧ M 4 = 2 ∧ M 5 = 1 ∧ M 6 = 1 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                    clear * - hJ hP0
                    omega
                ·
                  have hmasses : M 0 = 1 ∧ M 1 = 1 ∧ M 2 = 6 ∧ M 3 = 3 ∧ M 4 = 1 ∧ M 5 = 1 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                  clear * - hJ hP0
                  omega
            ·
              by_cases b5 : M 2 ≤ 4
              ·
                have hmasses : M 0 = 1 ∧ M 1 = 2 ∧ M 2 = 4 ∧ M 3 = 2 ∧ M 4 = 3 ∧ M 5 = 1 ∧ M 6 = 1 := by
                  clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5
                  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                clear * - hJ hP0
                omega
              ·
                by_cases b6 : M 2 ≤ 5
                ·
                  have hmasses : M 0 = 1 ∧ M 1 = 2 ∧ M 2 = 5 ∧ M 3 = 2 ∧ M 4 = 2 ∧ M 5 = 1 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                  clear * - hJ hP0
                  omega
                ·
                  have hmasses : M 0 = 1 ∧ M 1 = 2 ∧ M 2 = 6 ∧ M 3 = 2 ∧ M 4 = 1 ∧ M 5 = 1 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                  clear * - hJ hP0
                  omega
        ·
          by_cases b3 : M 2 ≤ 2
          ·
            by_cases b4 : M 2 ≤ 1
            ·
              by_cases b5 : M 1 ≤ 1
              ·
                by_cases b6 : M 3 ≤ 2
                ·
                  by_cases b7 : M 5 ≤ 1
                  ·
                    have hmasses : M 0 = 2 ∧ M 1 = 1 ∧ M 2 = 1 ∧ M 3 = 2 ∧ M 4 = 5 ∧ M 5 = 1 ∧ M 6 = 2 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    have u8 := cut8 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u35 := cut35 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u31 := cut31 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u7 := cut7 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u18 u31 u35 u7 u8
                    clear * - hE u18 u31 u35 u7 u8
                    omega
                  ·
                    have hmasses : M 0 = 2 ∧ M 1 = 1 ∧ M 2 = 1 ∧ M 3 = 2 ∧ M 4 = 5 ∧ M 5 = 2 ∧ M 6 = 1 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                    clear * - hJ hP0
                    omega
                ·
                  have hmasses : M 0 = 2 ∧ M 1 = 1 ∧ M 2 = 1 ∧ M 3 = 3 ∧ M 4 = 5 ∧ M 5 = 1 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                  clear * - hJ hP0
                  omega
              ·
                have hmasses : M 0 = 2 ∧ M 1 = 2 ∧ M 2 = 1 ∧ M 3 = 2 ∧ M 4 = 5 ∧ M 5 = 1 ∧ M 6 = 1 := by
                  clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5
                  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                clear * - hJ hOrd hP1
                omega
            ·
              by_cases b5 : M 1 ≤ 1
              ·
                by_cases b6 : M 3 ≤ 2
                ·
                  by_cases b7 : M 5 ≤ 1
                  ·
                    have hmasses : M 0 = 2 ∧ M 1 = 1 ∧ M 2 = 2 ∧ M 3 = 2 ∧ M 4 = 4 ∧ M 5 = 1 ∧ M 6 = 2 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    have u2 := cut2 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u25 := cut25 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u19 := cut19 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u47 := cut47 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u40 := cut40 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u18 u19 u2 u25 u40 u47
                    clear * - hE u18 u19 u2 u25 u40 u47
                    omega
                  ·
                    have hmasses : M 0 = 2 ∧ M 1 = 1 ∧ M 2 = 2 ∧ M 3 = 2 ∧ M 4 = 4 ∧ M 5 = 2 ∧ M 6 = 1 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                    clear * - hJ hOrd hP1
                    omega
                ·
                  have hmasses : M 0 = 2 ∧ M 1 = 1 ∧ M 2 = 2 ∧ M 3 = 3 ∧ M 4 = 4 ∧ M 5 = 1 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                  clear * - hJ hP0
                  omega
              ·
                have hmasses : M 0 = 2 ∧ M 1 = 2 ∧ M 2 = 2 ∧ M 3 = 2 ∧ M 4 = 4 ∧ M 5 = 1 ∧ M 6 = 1 := by
                  clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5
                  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                clear * - hJ hOrd hP1
                omega
          ·
            by_cases b4 : M 2 ≤ 3
            ·
              by_cases b5 : M 1 ≤ 1
              ·
                by_cases b6 : M 3 ≤ 2
                ·
                  by_cases b7 : M 5 ≤ 1
                  ·
                    have hmasses : M 0 = 2 ∧ M 1 = 1 ∧ M 2 = 3 ∧ M 3 = 2 ∧ M 4 = 3 ∧ M 5 = 1 ∧ M 6 = 2 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    have u46 := cut46 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u2 := cut2 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u25 := cut25 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u28 := cut28 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u43 := cut43 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u16 := cut16 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u47 := cut47 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u45 := cut45 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u20 := cut20 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u7 := cut7 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u11 := cut11 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u11 u16 u18 u2 u20 u25 u28 u43 u45 u46 u47 u7
                    clear * - hE u11 u16 u18 u2 u20 u25 u28 u43 u45 u46 u47 u7
                    omega
                  ·
                    have hmasses : M 0 = 2 ∧ M 1 = 1 ∧ M 2 = 3 ∧ M 3 = 2 ∧ M 4 = 3 ∧ M 5 = 2 ∧ M 6 = 1 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                    clear * - hJ hOrd hP1
                    omega
                ·
                  have hmasses : M 0 = 2 ∧ M 1 = 1 ∧ M 2 = 3 ∧ M 3 = 3 ∧ M 4 = 3 ∧ M 5 = 1 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                  clear * - hJ hP0
                  omega
              ·
                have hmasses : M 0 = 2 ∧ M 1 = 2 ∧ M 2 = 3 ∧ M 3 = 2 ∧ M 4 = 3 ∧ M 5 = 1 ∧ M 6 = 1 := by
                  clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5
                  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                clear * - hJ hP0
                omega
            ·
              by_cases b5 : M 2 ≤ 4
              ·
                by_cases b6 : M 1 ≤ 1
                ·
                  by_cases b7 : M 3 ≤ 2
                  ·
                    by_cases b8 : M 5 ≤ 1
                    ·
                      have hmasses : M 0 = 2 ∧ M 1 = 1 ∧ M 2 = 4 ∧ M 3 = 2 ∧ M 4 = 2 ∧ M 5 = 1 ∧ M 6 = 2 := by
                        clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7 b8
                        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                      obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                      have u25 := cut25 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                      have u16 := cut16 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                      have u47 := cut47 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                      have u39 := cut39 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                      have u20 := cut20 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                      have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                      norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u16 u18 u20 u25 u39 u47
                      clear * - hE u16 u18 u20 u25 u39 u47
                      omega
                    ·
                      have hmasses : M 0 = 2 ∧ M 1 = 1 ∧ M 2 = 4 ∧ M 3 = 2 ∧ M 4 = 2 ∧ M 5 = 2 ∧ M 6 = 1 := by
                        clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7 b8
                        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                      obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                      have u25 := cut25 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                      have u39 := cut39 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                      have u20 := cut20 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                      have u48 := cut48 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                      have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                      norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u18 u20 u25 u39 u48
                      clear * - hE u18 u20 u25 u39 u48
                      omega
                  ·
                    have hmasses : M 0 = 2 ∧ M 1 = 1 ∧ M 2 = 4 ∧ M 3 = 3 ∧ M 4 = 2 ∧ M 5 = 1 ∧ M 6 = 1 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                    clear * - hJ hP0
                    omega
                ·
                  have hmasses : M 0 = 2 ∧ M 1 = 2 ∧ M 2 = 4 ∧ M 3 = 2 ∧ M 4 = 2 ∧ M 5 = 1 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                  clear * - hJ hP0
                  omega
              ·
                by_cases b6 : M 1 ≤ 1
                ·
                  by_cases b7 : M 3 ≤ 2
                  ·
                    have hmasses : M 0 = 2 ∧ M 1 = 1 ∧ M 2 = 5 ∧ M 3 = 2 ∧ M 4 = 1 ∧ M 5 = 1 ∧ M 6 = 2 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    have u3 := cut3 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u26 := cut26 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u42 := cut42 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u11 := cut11 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u11 u18 u26 u3 u42
                    clear * - hE u11 u18 u26 u3 u42
                    omega
                  ·
                    have hmasses : M 0 = 2 ∧ M 1 = 1 ∧ M 2 = 5 ∧ M 3 = 3 ∧ M 4 = 1 ∧ M 5 = 1 ∧ M 6 = 1 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                    clear * - hJ hP0
                    omega
                ·
                  have hmasses : M 0 = 2 ∧ M 1 = 2 ∧ M 2 = 5 ∧ M 3 = 2 ∧ M 4 = 1 ∧ M 5 = 1 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                  clear * - hJ hP0
                  omega
    ·
      by_cases b1 : M 0 ≤ 3
      ·
        by_cases b2 : M 1 ≤ 1
        ·
          by_cases b3 : M 3 ≤ 1
          ·
            by_cases b4 : M 5 ≤ 1
            ·
              by_cases b5 : M 2 ≤ 2
              ·
                by_cases b6 : M 2 ≤ 1
                ·
                  have hmasses : M 0 = 3 ∧ M 1 = 1 ∧ M 2 = 1 ∧ M 3 = 1 ∧ M 4 = 4 ∧ M 5 = 1 ∧ M 6 = 3 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  have u23 := cut23 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u13 := cut13 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u43 := cut43 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u24 := cut24 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u13 u18 u23 u24 u43
                  clear * - hE u13 u18 u23 u24 u43
                  omega
                ·
                  have hmasses : M 0 = 3 ∧ M 1 = 1 ∧ M 2 = 2 ∧ M 3 = 1 ∧ M 4 = 3 ∧ M 5 = 1 ∧ M 6 = 3 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  have u28 := cut28 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u43 := cut43 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u29 := cut29 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u24 := cut24 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u44 := cut44 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u17 := cut17 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u17 u18 u24 u28 u29 u43 u44
                  clear * - hE u17 u18 u24 u28 u29 u43 u44
                  omega
              ·
                by_cases b6 : M 2 ≤ 3
                ·
                  have hmasses : M 0 = 3 ∧ M 1 = 1 ∧ M 2 = 3 ∧ M 3 = 1 ∧ M 4 = 2 ∧ M 5 = 1 ∧ M 6 = 3 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  have u28 := cut28 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u43 := cut43 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u29 := cut29 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u44 := cut44 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u38 := cut38 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u17 := cut17 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u17 u18 u28 u29 u38 u43 u44
                  clear * - hE u17 u18 u28 u29 u38 u43 u44
                  omega
                ·
                  have hmasses : M 0 = 3 ∧ M 1 = 1 ∧ M 2 = 4 ∧ M 3 = 1 ∧ M 4 = 1 ∧ M 5 = 1 ∧ M 6 = 3 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  have u5 := cut5 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u28 := cut28 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u37 := cut37 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u38 := cut38 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u18 u28 u37 u38 u5
                  clear * - hE u18 u28 u37 u38 u5
                  omega
            ·
              by_cases b5 : M 2 ≤ 1
              ·
                by_cases b6 : M 5 ≤ 2
                ·
                  have hmasses : M 0 = 3 ∧ M 1 = 1 ∧ M 2 = 1 ∧ M 3 = 1 ∧ M 4 = 4 ∧ M 5 = 2 ∧ M 6 = 2 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE hOrd hP1 ht
                  clear * - hE hOrd hP1 ht
                  omega
                ·
                  have hmasses : M 0 = 3 ∧ M 1 = 1 ∧ M 2 = 1 ∧ M 3 = 1 ∧ M 4 = 4 ∧ M 5 = 3 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE hOrd hP1 ht
                  clear * - hE hOrd hP1 ht
                  omega
              ·
                by_cases b6 : M 2 ≤ 2
                ·
                  by_cases b7 : M 5 ≤ 2
                  ·
                    have hmasses : M 0 = 3 ∧ M 1 = 1 ∧ M 2 = 2 ∧ M 3 = 1 ∧ M 4 = 3 ∧ M 5 = 2 ∧ M 6 = 2 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    have u28 := cut28 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u30 := cut30 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u43 := cut43 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u47 := cut47 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u29 := cut29 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u31 := cut31 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u44 := cut44 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u48 := cut48 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u38 := cut38 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u12 := cut12 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u12 u18 u28 u29 u30 u31 u38 u43 u44 u47 u48
                    clear * - hE u12 u18 u28 u29 u30 u31 u38 u43 u44 u47 u48
                    omega
                  ·
                    have hmasses : M 0 = 3 ∧ M 1 = 1 ∧ M 2 = 2 ∧ M 3 = 1 ∧ M 4 = 3 ∧ M 5 = 3 ∧ M 6 = 1 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    have u30 := cut30 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u47 := cut47 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u31 := cut31 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u48 := cut48 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u36 := cut36 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u15 := cut15 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u15 u18 u30 u31 u36 u47 u48
                    clear * - hE u15 u18 u30 u31 u36 u47 u48
                    omega
                ·
                  have hmasses : M 0 = 3 ∧ M 1 = 1 ∧ M 2 = 3 ∧ M 3 = 1 ∧ M 4 = 2 ∧ M 5 = 2 ∧ M 6 = 2 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  have u30 := cut30 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u47 := cut47 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u31 := cut31 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u20 := cut20 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u48 := cut48 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u15 := cut15 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u15 u18 u20 u30 u31 u47 u48
                  clear * - hE u15 u18 u20 u30 u31 u47 u48
                  omega
          ·
            by_cases b4 : M 2 ≤ 2
            ·
              by_cases b5 : M 2 ≤ 1
              ·
                by_cases b6 : M 3 ≤ 2
                ·
                  by_cases b7 : M 5 ≤ 1
                  ·
                    have hmasses : M 0 = 3 ∧ M 1 = 1 ∧ M 2 = 1 ∧ M 3 = 2 ∧ M 4 = 4 ∧ M 5 = 1 ∧ M 6 = 2 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    have u30 := cut30 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u35 := cut35 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u24 := cut24 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u44 := cut44 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u18 u24 u30 u35 u44
                    clear * - hE u18 u24 u30 u35 u44
                    omega
                  ·
                    have hmasses : M 0 = 3 ∧ M 1 = 1 ∧ M 2 = 1 ∧ M 3 = 2 ∧ M 4 = 4 ∧ M 5 = 2 ∧ M 6 = 1 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                    clear * - hJ hOrd hP1
                    omega
                ·
                  have hmasses : M 0 = 3 ∧ M 1 = 1 ∧ M 2 = 1 ∧ M 3 = 3 ∧ M 4 = 4 ∧ M 5 = 1 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                  clear * - hJ hOrd hP1
                  omega
              ·
                by_cases b6 : M 3 ≤ 2
                ·
                  by_cases b7 : M 5 ≤ 1
                  ·
                    have hmasses : M 0 = 3 ∧ M 1 = 1 ∧ M 2 = 2 ∧ M 3 = 2 ∧ M 4 = 3 ∧ M 5 = 1 ∧ M 6 = 2 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    have u2 := cut2 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u25 := cut25 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u34 := cut34 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u28 := cut28 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u30 := cut30 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u43 := cut43 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u47 := cut47 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u45 := cut45 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u31 := cut31 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u20 := cut20 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u48 := cut48 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u11 := cut11 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u11 u18 u2 u20 u25 u28 u30 u31 u34 u43 u45 u47 u48
                    clear * - hE u11 u18 u2 u20 u25 u28 u30 u31 u34 u43 u45 u47 u48
                    omega
                  ·
                    have hmasses : M 0 = 3 ∧ M 1 = 1 ∧ M 2 = 2 ∧ M 3 = 2 ∧ M 4 = 3 ∧ M 5 = 2 ∧ M 6 = 1 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    have u25 := cut25 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u39 := cut39 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u31 := cut31 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u36 := cut36 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u18 u25 u31 u36 u39
                    clear * - hE u18 u25 u31 u36 u39
                    omega
                ·
                  have hmasses : M 0 = 3 ∧ M 1 = 1 ∧ M 2 = 2 ∧ M 3 = 3 ∧ M 4 = 3 ∧ M 5 = 1 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                  clear * - hJ hOrd hP1
                  omega
            ·
              by_cases b5 : M 2 ≤ 3
              ·
                by_cases b6 : M 3 ≤ 2
                ·
                  by_cases b7 : M 5 ≤ 1
                  ·
                    have hmasses : M 0 = 3 ∧ M 1 = 1 ∧ M 2 = 3 ∧ M 3 = 2 ∧ M 4 = 2 ∧ M 5 = 1 ∧ M 6 = 2 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    have u30 := cut30 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u47 := cut47 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u31 := cut31 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u20 := cut20 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u48 := cut48 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u15 := cut15 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u15 u18 u20 u30 u31 u47 u48
                    clear * - hE u15 u18 u20 u30 u31 u47 u48
                    omega
                  ·
                    have hmasses : M 0 = 3 ∧ M 1 = 1 ∧ M 2 = 3 ∧ M 3 = 2 ∧ M 4 = 2 ∧ M 5 = 2 ∧ M 6 = 1 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    have u30 := cut30 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u47 := cut47 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u31 := cut31 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u48 := cut48 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u36 := cut36 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u15 := cut15 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u15 u18 u30 u31 u36 u47 u48
                    clear * - hE u15 u18 u30 u31 u36 u47 u48
                    omega
                ·
                  have hmasses : M 0 = 3 ∧ M 1 = 1 ∧ M 2 = 3 ∧ M 3 = 3 ∧ M 4 = 2 ∧ M 5 = 1 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                  clear * - hJ hOrd hP1
                  omega
              ·
                by_cases b6 : M 3 ≤ 2
                ·
                  have hmasses : M 0 = 3 ∧ M 1 = 1 ∧ M 2 = 4 ∧ M 3 = 2 ∧ M 4 = 1 ∧ M 5 = 1 ∧ M 6 = 2 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  have u3 := cut3 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u26 := cut26 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u42 := cut42 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u11 := cut11 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u11 u18 u26 u3 u42
                  clear * - hE u11 u18 u26 u3 u42
                  omega
                ·
                  have hmasses : M 0 = 3 ∧ M 1 = 1 ∧ M 2 = 4 ∧ M 3 = 3 ∧ M 4 = 1 ∧ M 5 = 1 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                  clear * - hJ hOrd hP1
                  omega
        ·
          by_cases b3 : M 2 ≤ 2
          ·
            by_cases b4 : M 2 ≤ 1
            ·
              by_cases b5 : M 1 ≤ 2
              ·
                by_cases b6 : M 3 ≤ 1
                ·
                  by_cases b7 : M 5 ≤ 1
                  ·
                    have hmasses : M 0 = 3 ∧ M 1 = 2 ∧ M 2 = 1 ∧ M 3 = 1 ∧ M 4 = 4 ∧ M 5 = 1 ∧ M 6 = 2 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    have u23 := cut23 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u13 := cut13 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u43 := cut43 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u24 := cut24 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u13 u18 u23 u24 u43
                    clear * - hE u13 u18 u23 u24 u43
                    omega
                  ·
                    have hmasses : M 0 = 3 ∧ M 1 = 2 ∧ M 2 = 1 ∧ M 3 = 1 ∧ M 4 = 4 ∧ M 5 = 2 ∧ M 6 = 1 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    have u28 := cut28 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u30 := cut30 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u32 := cut32 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u43 := cut43 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u47 := cut47 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u50 := cut50 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u24 := cut24 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u44 := cut44 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u1 := cut1 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u1 u18 u24 u28 u30 u32 u43 u44 u47 u50
                    clear * - hE u1 u18 u24 u28 u30 u32 u43 u44 u47 u50
                    omega
                ·
                  have hmasses : M 0 = 3 ∧ M 1 = 2 ∧ M 2 = 1 ∧ M 3 = 2 ∧ M 4 = 4 ∧ M 5 = 1 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                  clear * - hJ hOrd hP1
                  omega
              ·
                have hmasses : M 0 = 3 ∧ M 1 = 3 ∧ M 2 = 1 ∧ M 3 = 1 ∧ M 4 = 4 ∧ M 5 = 1 ∧ M 6 = 1 := by
                  clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5
                  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                have u2 := cut2 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                have u25 := cut25 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                have u39 := cut39 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                have u40 := cut40 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u18 u2 u25 u39 u40
                clear * - hE u18 u2 u25 u39 u40
                omega
            ·
              by_cases b5 : M 1 ≤ 2
              ·
                by_cases b6 : M 3 ≤ 1
                ·
                  by_cases b7 : M 5 ≤ 1
                  ·
                    have hmasses : M 0 = 3 ∧ M 1 = 2 ∧ M 2 = 2 ∧ M 3 = 1 ∧ M 4 = 3 ∧ M 5 = 1 ∧ M 6 = 2 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    have u25 := cut25 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u39 := cut39 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u24 := cut24 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u44 := cut44 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u18 u24 u25 u39 u44
                    clear * - hE u18 u24 u25 u39 u44
                    omega
                  ·
                    have hmasses : M 0 = 3 ∧ M 1 = 2 ∧ M 2 = 2 ∧ M 3 = 1 ∧ M 4 = 3 ∧ M 5 = 2 ∧ M 6 = 1 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    have u22 := cut22 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u2 := cut2 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u25 := cut25 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u28 := cut28 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u30 := cut30 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u43 := cut43 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u47 := cut47 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u29 := cut29 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u49 := cut49 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u44 := cut44 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u38 := cut38 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u10 := cut10 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u10 u18 u2 u22 u25 u28 u29 u30 u38 u43 u44 u47 u49
                    clear * - hE u10 u18 u2 u22 u25 u28 u29 u30 u38 u43 u44 u47 u49
                    omega
                ·
                  have hmasses : M 0 = 3 ∧ M 1 = 2 ∧ M 2 = 2 ∧ M 3 = 2 ∧ M 4 = 3 ∧ M 5 = 1 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                  clear * - hJ hOrd hP1
                  omega
              ·
                have hmasses : M 0 = 3 ∧ M 1 = 3 ∧ M 2 = 2 ∧ M 3 = 1 ∧ M 4 = 3 ∧ M 5 = 1 ∧ M 6 = 1 := by
                  clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5
                  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                clear * - hJ hOrd hP1
                omega
          ·
            by_cases b4 : M 2 ≤ 3
            ·
              by_cases b5 : M 1 ≤ 2
              ·
                by_cases b6 : M 3 ≤ 1
                ·
                  by_cases b7 : M 5 ≤ 1
                  ·
                    have hmasses : M 0 = 3 ∧ M 1 = 2 ∧ M 2 = 3 ∧ M 3 = 1 ∧ M 4 = 2 ∧ M 5 = 1 ∧ M 6 = 2 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                    clear * - hJ hOrd hP1
                    omega
                  ·
                    have hmasses : M 0 = 3 ∧ M 1 = 2 ∧ M 2 = 3 ∧ M 3 = 1 ∧ M 4 = 2 ∧ M 5 = 2 ∧ M 6 = 1 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    have u21 := cut21 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u2 := cut2 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u25 := cut25 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u5 := cut5 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u28 := cut28 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u30 := cut30 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u47 := cut47 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u49 := cut49 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u40 := cut40 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u10 := cut10 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u14 := cut14 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u10 u14 u18 u2 u21 u25 u28 u30 u40 u47 u49 u5
                    clear * - hE u10 u14 u18 u2 u21 u25 u28 u30 u40 u47 u49 u5
                    omega
                ·
                  have hmasses : M 0 = 3 ∧ M 1 = 2 ∧ M 2 = 3 ∧ M 3 = 2 ∧ M 4 = 2 ∧ M 5 = 1 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                  clear * - hJ hP0
                  omega
              ·
                have hmasses : M 0 = 3 ∧ M 1 = 3 ∧ M 2 = 3 ∧ M 3 = 1 ∧ M 4 = 2 ∧ M 5 = 1 ∧ M 6 = 1 := by
                  clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5
                  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                clear * - hJ hP0
                omega
            ·
              by_cases b5 : M 1 ≤ 2
              ·
                by_cases b6 : M 3 ≤ 1
                ·
                  have hmasses : M 0 = 3 ∧ M 1 = 2 ∧ M 2 = 4 ∧ M 3 = 1 ∧ M 4 = 1 ∧ M 5 = 1 ∧ M 6 = 2 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                  clear * - hJ hOrd hP1
                  omega
                ·
                  have hmasses : M 0 = 3 ∧ M 1 = 2 ∧ M 2 = 4 ∧ M 3 = 2 ∧ M 4 = 1 ∧ M 5 = 1 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                  clear * - hJ hP0
                  omega
              ·
                have hmasses : M 0 = 3 ∧ M 1 = 3 ∧ M 2 = 4 ∧ M 3 = 1 ∧ M 4 = 1 ∧ M 5 = 1 ∧ M 6 = 1 := by
                  clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5
                  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                clear * - hJ hP0
                omega
      ·
        by_cases b2 : M 1 ≤ 1
        ·
          by_cases b3 : M 2 ≤ 1
          ·
            by_cases b4 : M 0 ≤ 4
            ·
              by_cases b5 : M 3 ≤ 1
              ·
                by_cases b6 : M 5 ≤ 1
                ·
                  have hmasses : M 0 = 4 ∧ M 1 = 1 ∧ M 2 = 1 ∧ M 3 = 1 ∧ M 4 = 3 ∧ M 5 = 1 ∧ M 6 = 3 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE hOrd hP1 ht
                  clear * - hE hOrd hP1 ht
                  omega
                ·
                  by_cases b7 : M 5 ≤ 2
                  ·
                    have hmasses : M 0 = 4 ∧ M 1 = 1 ∧ M 2 = 1 ∧ M 3 = 1 ∧ M 4 = 3 ∧ M 5 = 2 ∧ M 6 = 2 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE hOrd hP1 ht
                    clear * - hE hOrd hP1 ht
                    omega
                  ·
                    have hmasses : M 0 = 4 ∧ M 1 = 1 ∧ M 2 = 1 ∧ M 3 = 1 ∧ M 4 = 3 ∧ M 5 = 3 ∧ M 6 = 1 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    have u6 := cut6 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u30 := cut30 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u35 := cut35 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u36 := cut36 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u18 u30 u35 u36 u6
                    clear * - hE u18 u30 u35 u36 u6
                    omega
              ·
                by_cases b6 : M 3 ≤ 2
                ·
                  by_cases b7 : M 5 ≤ 1
                  ·
                    have hmasses : M 0 = 4 ∧ M 1 = 1 ∧ M 2 = 1 ∧ M 3 = 2 ∧ M 4 = 3 ∧ M 5 = 1 ∧ M 6 = 2 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    have u28 := cut28 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u30 := cut30 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u33 := cut33 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u43 := cut43 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u47 := cut47 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u31 := cut31 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u51 := cut51 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u36 := cut36 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u9 := cut9 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u18 u28 u30 u31 u33 u36 u43 u47 u51 u9
                    clear * - hE u18 u28 u30 u31 u33 u36 u43 u47 u51 u9
                    omega
                  ·
                    have hmasses : M 0 = 4 ∧ M 1 = 1 ∧ M 2 = 1 ∧ M 3 = 2 ∧ M 4 = 3 ∧ M 5 = 2 ∧ M 6 = 1 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    have u6 := cut6 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u30 := cut30 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u35 := cut35 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u36 := cut36 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u18 u30 u35 u36 u6
                    clear * - hE u18 u30 u35 u36 u6
                    omega
                ·
                  have hmasses : M 0 = 4 ∧ M 1 = 1 ∧ M 2 = 1 ∧ M 3 = 3 ∧ M 4 = 3 ∧ M 5 = 1 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  have u25 := cut25 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u6 := cut6 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u30 := cut30 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u39 := cut39 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u36 := cut36 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u18 u25 u30 u36 u39 u6
                  clear * - hE u18 u25 u30 u36 u39 u6
                  omega
            ·
              by_cases b5 : M 6 ≤ 2
              ·
                by_cases b6 : M 3 ≤ 1
                ·
                  have hmasses : M 0 = 5 ∧ M 1 = 1 ∧ M 2 = 1 ∧ M 3 = 1 ∧ M 4 = 2 ∧ M 5 = 2 ∧ M 6 = 2 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE hOrd hP1 ht
                  clear * - hE hOrd hP1 ht
                  omega
                ·
                  have hmasses : M 0 = 5 ∧ M 1 = 1 ∧ M 2 = 1 ∧ M 3 = 2 ∧ M 4 = 2 ∧ M 5 = 1 ∧ M 6 = 2 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  have u6 := cut6 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u30 := cut30 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u35 := cut35 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u36 := cut36 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u18 u30 u35 u36 u6
                  clear * - hE u18 u30 u35 u36 u6
                  omega
              ·
                by_cases b6 : M 0 ≤ 5
                ·
                  have hmasses : M 0 = 5 ∧ M 1 = 1 ∧ M 2 = 1 ∧ M 3 = 1 ∧ M 4 = 2 ∧ M 5 = 1 ∧ M 6 = 3 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                  clear * - hJ hOrd hP1
                  omega
                ·
                  have hmasses : M 0 = 6 ∧ M 1 = 1 ∧ M 2 = 1 ∧ M 3 = 1 ∧ M 4 = 1 ∧ M 5 = 1 ∧ M 6 = 3 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                  clear * - hJ hP0
                  omega
          ·
            by_cases b4 : M 4 ≤ 1
            ·
              by_cases b5 : M 0 ≤ 4
              ·
                by_cases b6 : M 3 ≤ 1
                ·
                  have hmasses : M 0 = 4 ∧ M 1 = 1 ∧ M 2 = 3 ∧ M 3 = 1 ∧ M 4 = 1 ∧ M 5 = 1 ∧ M 6 = 3 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE hOrd hP1 ht
                  clear * - hE hOrd hP1 ht
                  omega
                ·
                  by_cases b7 : M 3 ≤ 2
                  ·
                    have hmasses : M 0 = 4 ∧ M 1 = 1 ∧ M 2 = 3 ∧ M 3 = 2 ∧ M 4 = 1 ∧ M 5 = 1 ∧ M 6 = 2 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    have u3 := cut3 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u26 := cut26 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u42 := cut42 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u11 := cut11 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u11 u18 u26 u3 u42
                    clear * - hE u11 u18 u26 u3 u42
                    omega
                  ·
                    have hmasses : M 0 = 4 ∧ M 1 = 1 ∧ M 2 = 3 ∧ M 3 = 3 ∧ M 4 = 1 ∧ M 5 = 1 ∧ M 6 = 1 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    have u2 := cut2 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u25 := cut25 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u39 := cut39 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u40 := cut40 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u18 u2 u25 u39 u40
                    clear * - hE u18 u2 u25 u39 u40
                    omega
              ·
                by_cases b6 : M 3 ≤ 1
                ·
                  have hmasses : M 0 = 5 ∧ M 1 = 1 ∧ M 2 = 2 ∧ M 3 = 1 ∧ M 4 = 1 ∧ M 5 = 1 ∧ M 6 = 3 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                  clear * - hJ hOrd hP1
                  omega
                ·
                  have hmasses : M 0 = 5 ∧ M 1 = 1 ∧ M 2 = 2 ∧ M 3 = 2 ∧ M 4 = 1 ∧ M 5 = 1 ∧ M 6 = 2 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  have u3 := cut3 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u26 := cut26 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u42 := cut42 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u11 := cut11 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u11 u18 u26 u3 u42
                  clear * - hE u11 u18 u26 u3 u42
                  omega
            ·
              by_cases b5 : M 3 ≤ 1
              ·
                by_cases b6 : M 5 ≤ 1
                ·
                  have hmasses : M 0 = 4 ∧ M 1 = 1 ∧ M 2 = 2 ∧ M 3 = 1 ∧ M 4 = 2 ∧ M 5 = 1 ∧ M 6 = 3 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE hOrd hP1 ht
                  clear * - hE hOrd hP1 ht
                  omega
                ·
                  have hmasses : M 0 = 4 ∧ M 1 = 1 ∧ M 2 = 2 ∧ M 3 = 1 ∧ M 4 = 2 ∧ M 5 = 2 ∧ M 6 = 2 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  have u28 := cut28 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u37 := cut37 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u31 := cut31 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u36 := cut36 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u18 u28 u31 u36 u37
                  clear * - hE u18 u28 u31 u36 u37
                  omega
              ·
                by_cases b6 : M 3 ≤ 2
                ·
                  by_cases b7 : M 5 ≤ 1
                  ·
                    have hmasses : M 0 = 4 ∧ M 1 = 1 ∧ M 2 = 2 ∧ M 3 = 2 ∧ M 4 = 2 ∧ M 5 = 1 ∧ M 6 = 2 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    have u25 := cut25 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u39 := cut39 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u31 := cut31 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u36 := cut36 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u18 u25 u31 u36 u39
                    clear * - hE u18 u25 u31 u36 u39
                    omega
                  ·
                    have hmasses : M 0 = 4 ∧ M 1 = 1 ∧ M 2 = 2 ∧ M 3 = 2 ∧ M 4 = 2 ∧ M 5 = 2 ∧ M 6 = 1 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    have u25 := cut25 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u6 := cut6 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u30 := cut30 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u39 := cut39 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u36 := cut36 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u18 u25 u30 u36 u39 u6
                    clear * - hE u18 u25 u30 u36 u39 u6
                    omega
                ·
                  have hmasses : M 0 = 4 ∧ M 1 = 1 ∧ M 2 = 2 ∧ M 3 = 3 ∧ M 4 = 2 ∧ M 5 = 1 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  have u2 := cut2 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u25 := cut25 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u39 := cut39 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u40 := cut40 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u18 u2 u25 u39 u40
                  clear * - hE u18 u2 u25 u39 u40
                  omega
        ·
          by_cases b3 : M 2 ≤ 1
          ·
            by_cases b4 : M 0 ≤ 4
            ·
              by_cases b5 : M 1 ≤ 2
              ·
                by_cases b6 : M 3 ≤ 1
                ·
                  by_cases b7 : M 5 ≤ 1
                  ·
                    have hmasses : M 0 = 4 ∧ M 1 = 2 ∧ M 2 = 1 ∧ M 3 = 1 ∧ M 4 = 3 ∧ M 5 = 1 ∧ M 6 = 2 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                    clear * - hJ hOrd hP1
                    omega
                  ·
                    have hmasses : M 0 = 4 ∧ M 1 = 2 ∧ M 2 = 1 ∧ M 3 = 1 ∧ M 4 = 3 ∧ M 5 = 2 ∧ M 6 = 1 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    have u23 := cut23 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u43 := cut43 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u31 := cut31 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u36 := cut36 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u18 u23 u31 u36 u43
                    clear * - hE u18 u23 u31 u36 u43
                    omega
                ·
                  have hmasses : M 0 = 4 ∧ M 1 = 2 ∧ M 2 = 1 ∧ M 3 = 2 ∧ M 4 = 3 ∧ M 5 = 1 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                  clear * - hJ hOrd hP1
                  omega
              ·
                have hmasses : M 0 = 4 ∧ M 1 = 3 ∧ M 2 = 1 ∧ M 3 = 1 ∧ M 4 = 3 ∧ M 5 = 1 ∧ M 6 = 1 := by
                  clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5
                  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                clear * - hJ hOrd hP1
                omega
            ·
              by_cases b5 : M 0 ≤ 5
              ·
                by_cases b6 : M 1 ≤ 2
                ·
                  by_cases b7 : M 3 ≤ 1
                  ·
                    by_cases b8 : M 5 ≤ 1
                    ·
                      have hmasses : M 0 = 5 ∧ M 1 = 2 ∧ M 2 = 1 ∧ M 3 = 1 ∧ M 4 = 2 ∧ M 5 = 1 ∧ M 6 = 2 := by
                        clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7 b8
                        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                      obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                      norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                      clear * - hJ hP0
                      omega
                    ·
                      have hmasses : M 0 = 5 ∧ M 1 = 2 ∧ M 2 = 1 ∧ M 3 = 1 ∧ M 4 = 2 ∧ M 5 = 2 ∧ M 6 = 1 := by
                        clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7 b8
                        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                      obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                      have u0 := cut0 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                      have u23 := cut23 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                      have u44 := cut44 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                      have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                      have u14 := cut14 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                      norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u0 u14 u18 u23 u44
                      clear * - hE u0 u14 u18 u23 u44
                      omega
                  ·
                    have hmasses : M 0 = 5 ∧ M 1 = 2 ∧ M 2 = 1 ∧ M 3 = 2 ∧ M 4 = 2 ∧ M 5 = 1 ∧ M 6 = 1 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                    clear * - hJ hOrd hP1
                    omega
                ·
                  have hmasses : M 0 = 5 ∧ M 1 = 3 ∧ M 2 = 1 ∧ M 3 = 1 ∧ M 4 = 2 ∧ M 5 = 1 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                  clear * - hJ hP0
                  omega
              ·
                by_cases b6 : M 1 ≤ 2
                ·
                  have hmasses : M 0 = 6 ∧ M 1 = 2 ∧ M 2 = 1 ∧ M 3 = 1 ∧ M 4 = 1 ∧ M 5 = 1 ∧ M 6 = 2 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                  clear * - hJ hP0
                  omega
                ·
                  have hmasses : M 0 = 6 ∧ M 1 = 3 ∧ M 2 = 1 ∧ M 3 = 1 ∧ M 4 = 1 ∧ M 5 = 1 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                  clear * - hJ hP0
                  omega
          ·
            by_cases b4 : M 4 ≤ 1
            ·
              by_cases b5 : M 0 ≤ 4
              ·
                by_cases b6 : M 1 ≤ 2
                ·
                  by_cases b7 : M 3 ≤ 1
                  ·
                    have hmasses : M 0 = 4 ∧ M 1 = 2 ∧ M 2 = 3 ∧ M 3 = 1 ∧ M 4 = 1 ∧ M 5 = 1 ∧ M 6 = 2 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                    clear * - hJ hP0
                    omega
                  ·
                    have hmasses : M 0 = 4 ∧ M 1 = 2 ∧ M 2 = 3 ∧ M 3 = 2 ∧ M 4 = 1 ∧ M 5 = 1 ∧ M 6 = 1 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                    clear * - hJ hP0
                    omega
                ·
                  have hmasses : M 0 = 4 ∧ M 1 = 3 ∧ M 2 = 3 ∧ M 3 = 1 ∧ M 4 = 1 ∧ M 5 = 1 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                  clear * - hJ hP0
                  omega
              ·
                by_cases b6 : M 1 ≤ 2
                ·
                  by_cases b7 : M 3 ≤ 1
                  ·
                    have hmasses : M 0 = 5 ∧ M 1 = 2 ∧ M 2 = 2 ∧ M 3 = 1 ∧ M 4 = 1 ∧ M 5 = 1 ∧ M 6 = 2 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                    clear * - hJ hP0
                    omega
                  ·
                    have hmasses : M 0 = 5 ∧ M 1 = 2 ∧ M 2 = 2 ∧ M 3 = 2 ∧ M 4 = 1 ∧ M 5 = 1 ∧ M 6 = 1 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                    clear * - hJ hOrd hP1
                    omega
                ·
                  have hmasses : M 0 = 5 ∧ M 1 = 3 ∧ M 2 = 2 ∧ M 3 = 1 ∧ M 4 = 1 ∧ M 5 = 1 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                  clear * - hJ hP0
                  omega
            ·
              by_cases b5 : M 1 ≤ 2
              ·
                by_cases b6 : M 3 ≤ 1
                ·
                  by_cases b7 : M 5 ≤ 1
                  ·
                    have hmasses : M 0 = 4 ∧ M 1 = 2 ∧ M 2 = 2 ∧ M 3 = 1 ∧ M 4 = 2 ∧ M 5 = 1 ∧ M 6 = 2 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                    clear * - hJ hOrd hP1
                    omega
                  ·
                    have hmasses : M 0 = 4 ∧ M 1 = 2 ∧ M 2 = 2 ∧ M 3 = 1 ∧ M 4 = 2 ∧ M 5 = 2 ∧ M 6 = 1 := by
                      clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6 b7
                      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                    obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                    have u25 := cut25 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u5 := cut5 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u28 := cut28 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u39 := cut39 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u38 := cut38 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    have u18 := cut18 (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6]) (by norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6])
                    norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hE u18 u25 u28 u38 u39 u5
                    clear * - hE u18 u25 u28 u38 u39 u5
                    omega
                ·
                  have hmasses : M 0 = 4 ∧ M 1 = 2 ∧ M 2 = 2 ∧ M 3 = 2 ∧ M 4 = 2 ∧ M 5 = 1 ∧ M 6 = 1 := by
                    clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5 b6
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                  norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hOrd hP1
                  clear * - hJ hOrd hP1
                  omega
              ·
                have hmasses : M 0 = 4 ∧ M 1 = 3 ∧ M 2 = 2 ∧ M 3 = 1 ∧ M 4 = 2 ∧ M 5 = 1 ∧ M 6 = 1 := by
                  clear * - hM hK hn ha hb p0 p1 p2 p3 p4 p5 p6 m1 m2 m3 m4 m5 m6 b0 b1 b2 b3 b4 b5
                  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := hmasses
                norm_num [hn, ha, hb, q0, q1, q2, q3, q4, q5, q6] at hJ hP0
                clear * - hJ hP0
                omega
