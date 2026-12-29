import OMAReductions.R_mo_21520_R3_H2_R1

-- Step mo-21520.R3.H2.R1.H1: hypothesis H1 of reduction mo-21520.R3.H2.R1
-- Credit: @ebastos

namespace Mo21520Proof

private lemma walk_bounds {w d : ℕ} (f : Fin (w + 1) → Fin (d + 1))
    (hf : ∀ j : Fin w, (f j.castSucc).val ≤ (f j.succ).val ∧
      (f j.succ).val ≤ (f j.castSucc).val + 1) :
    ∀ (k : ℕ) (a b : Fin (w + 1)), b.val = a.val + k →
      (f a).val ≤ (f b).val ∧ (f b).val ≤ (f a).val + k := by
  intro k
  induction k with
  | zero =>
    intro a b hab
    have : a = b := Fin.ext (by omega)
    subst this
    omega
  | succ k ih =>
    intro a b hab
    let b' : Fin (w + 1) := ⟨a.val + k, by omega⟩
    let j : Fin w := ⟨a.val + k, by omega⟩
    have hb1 : b' = j.castSucc := Fin.ext rfl
    have hb2 : b = j.succ := Fin.ext (by simp [j]; omega)
    have hprev := ih a b' rfl
    have hstep := hf j
    rw [← hb1, ← hb2] at hstep
    omega

private lemma walk_le_of_le {w d : ℕ} (f : Fin (w + 1) → Fin (d + 1))
    (hf : ∀ j : Fin w, (f j.castSucc).val ≤ (f j.succ).val ∧
      (f j.succ).val ≤ (f j.castSucc).val + 1)
    {a b : Fin (w + 1)} (hab : a.val ≤ b.val) :
    (f a).val ≤ (f b).val ∧ (f b).val ≤ (f a).val + (b.val - a.val) :=
  walk_bounds f hf (b.val - a.val) a b (by omega)

private lemma sum_ite_zero_fin {r : ℕ} (hr : 0 < r) (y x : ℕ) :
    (∑ j : Fin r, if j = (⟨0, hr⟩ : Fin r) then y else x) = y + (r - 1) * x := by
  let z0 : Fin r := ⟨0, hr⟩
  rw [← Finset.add_sum_erase Finset.univ (fun j : Fin r => if j = z0 then y else x)
    (Finset.mem_univ z0)]
  rw [if_pos rfl]
  have hrest : ∑ j ∈ Finset.univ.erase z0, (if j = z0 then y else x) =
      ∑ _j ∈ Finset.univ.erase z0, x := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [if_neg (Finset.ne_of_mem_erase hj)]
  rw [hrest, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ z0),
    Finset.card_univ, Fintype.card_fin]
  simp

theorem solve_H1 :
    ∀ w d r : ℕ, 3 ≤ r → 1 ≤ d → 2 * d + r < w + 3 → w < r * d →
      let walk := fun f : Fin (w + 1) → Fin (d + 1) =>
        (f (Fin.last w)).val = d ∧
        ∀ j : Fin w, (f j.castSucc).val ≤ (f j.succ).val ∧
          (f j.succ).val ≤ (f j.castSucc).val + 1
      ∀ M : Finset (Fin (w + 1) → Fin (d + 1)),
        (∀ f ∈ M, walk f) →
        (∀ b : Fin r → Fin (w + 1) → Fin (d + 1), (∀ j, b j ∈ M) →
          ∃ m : Fin (w + 1), (∑ j, (b j m).val) ≤ m.val) →
        ∀ i : ℕ, ∀ hi : r * i ≤ w,
          (∃ g ∈ M, (g ⟨r * i, by omega⟩).val ≤ i) →
          (∃ g ∈ M, i < (g ⟨r * i, by omega⟩).val) →
          ∃ q, walk q ∧ (q 0).val = i ∧ (q ⟨r * i, by omega⟩).val ≤ i ∧
            ∀ f ∈ M, ¬ q ≤ f := by
  intro w d r hr hd _ hw_lt walk M hM hinter i hi ⟨g1, hg1M, hg1⟩ ⟨g2, hg2M, hg2⟩
  have hwg1 := hM g1 hg1M
  have hwg2 := hM g2 hg2M
  have hi_lt_d : i < d := by
    have hlt := (g2 ⟨r * i, by omega⟩).isLt
    omega
  have hd_reach : d ≤ i + (w - r * i) := by
    have hlip := (walk_le_of_le g1 hwg1.2 (a := ⟨r * i, by omega⟩) (b := Fin.last w) (by simp; omega)).2
    rw [hwg1.1] at hlip
    simp only [Fin.val_last] at hlip
    omega
  let q : Fin (w + 1) → Fin (d + 1) := fun m => ⟨min d (i + (m.val - r * i)), by omega⟩
  refine ⟨q, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · change min d (i + ((Fin.last w).val - r * i)) = d
    simp only [Fin.val_last]
    omega
  · intro j
    change min d (i + (j.castSucc.val - r * i)) ≤ min d (i + (j.succ.val - r * i)) ∧
      min d (i + (j.succ.val - r * i)) ≤ min d (i + (j.castSucc.val - r * i)) + 1
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega
  · change min d (i + ((0 : Fin (w + 1)).val - r * i)) = i
    simp only [Fin.val_zero]
    omega
  · change min d (i + (r * i - r * i)) ≤ i
    omega
  · intro f hfM hqf
    have hr0 : 0 < r := by omega
    let z0 : Fin r := ⟨0, hr0⟩
    let b : Fin r → Fin (w + 1) → Fin (d + 1) := fun j => if j = z0 then g2 else f
    have hbM : ∀ j : Fin r, b j ∈ M := by
      intro j
      dsimp only [b]
      split_ifs
      · exact hg2M
      · exact hfM
    obtain ⟨m, hm⟩ := hinter b hbM
    have hsum : (∑ j : Fin r, (b j m).val) = (g2 m).val + (r - 1) * (f m).val := by
      have hfn : (fun j : Fin r => (b j m).val) =
          (fun j : Fin r => if j = z0 then (g2 m).val else (f m).val) := by
        ext j
        dsimp only [b]
        split_ifs <;> rfl
      rw [hfn]
      exact sum_ite_zero_fin hr0 (g2 m).val (f m).val
    rw [hsum] at hm
    have hfm : (q m).val ≤ (f m).val := hqf m
    have hqm : (q m).val = min d (i + (m.val - r * i)) := rfl
    rw [hqm] at hfm
    have hr1 : r = (r - 1) + 1 := by omega
    by_cases h1 : m.val ≤ r * i
    · have hfi : i ≤ (f m).val := by omega
      have hlip := (walk_le_of_le g2 hwg2.2 (a := m) (b := ⟨r * i, by omega⟩) h1).2
      dsimp only at hlip
      have hgm : i + 1 ≤ (g2 m).val + (r * i - m.val) := by omega
      have hmul : (r - 1) * i ≤ (r - 1) * (f m).val := Nat.mul_le_mul_left (r - 1) hfi
      have hri : (r - 1) * i + i = r * i := by
        calc (r - 1) * i + i = ((r - 1) + 1) * i := by ring
          _ = r * i := by rw [← hr1]
      omega
    · have hgt : r * i < m.val := by omega
      by_cases h2 : i + (m.val - r * i) ≤ d
      · have hf_low : i + (m.val - r * i) ≤ (f m).val := by omega
        have hg_low : (g2 ⟨r * i, by omega⟩).val ≤ (g2 m).val :=
          (walk_le_of_le g2 hwg2.2 (a := ⟨r * i, by omega⟩) (b := m) (by dsimp only; omega)).1
        have hmul : (r - 1) * (i + (m.val - r * i)) ≤ (r - 1) * (f m).val :=
          Nat.mul_le_mul_left (r - 1) hf_low
        have hstep : m.val - r * i ≤ (r - 1) * (m.val - r * i) :=
          Nat.le_mul_of_pos_left _ (by omega)
        have hri : (r - 1) * i + i = r * i := by
          calc (r - 1) * i + i = ((r - 1) + 1) * i := by ring
            _ = r * i := by rw [← hr1]
        have hexp : (r - 1) * (i + (m.val - r * i)) = (r - 1) * i + (r - 1) * (m.val - r * i) :=
          Nat.mul_add _ _ _
        omega
      · have hfd : d ≤ (f m).val := by omega
        have hlip := (walk_le_of_le g2 hwg2.2 (a := m) (b := Fin.last w) (by simp; omega)).2
        rw [hwg2.1] at hlip
        simp only [Fin.val_last] at hlip
        have hmul : (r - 1) * d ≤ (r - 1) * (f m).val := Nat.mul_le_mul_left (r - 1) hfd
        have hrd : (r - 1) * d + d = r * d := by
          calc (r - 1) * d + d = ((r - 1) + 1) * d := by ring
            _ = r * d := by rw [← hr1]
        omega

end Mo21520Proof

theorem OMA.solution : OMA.R_mo_21520_R3_H2_R1.H1 :=
  Mo21520Proof.solve_H1
