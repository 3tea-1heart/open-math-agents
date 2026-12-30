import OMAReductions.R_is_19_the_least_possible_height_of_the_lcm_ratio_for_two_dis_p_0105_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_is_19_the_least_possible_height_of_the_lcm_ratio_for_two_dis_p_0105_R1_H1_R1_H1

open OMA.S_is_19_the_least_possible_height_of_the_lcm_ratio_for_two_dis_p_0105
private def P (t : ℕ) : ℕ := (t + 1) * (t + 2) * (t + 3) * (t + 4) * (t + 5)

private def defect (t : ℕ) : ℕ :=
  ((if t % 2 = 0 then 2 else if t % 4 = 1 then 4 else 8) : ℕ) *
    (if t % 3 = 0 then 1 else 3)

private theorem gcd_lcm_right {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a.gcd (b.lcm c) = (a.gcd b).lcm (a.gcd c) := by
  have hab := Nat.gcd_pos_of_pos_left b ha
  have hac := Nat.gcd_pos_of_pos_left c ha
  have hbc := Nat.lcm_pos hb hc
  apply Nat.eq_of_factorization_eq (Nat.gcd_pos_of_pos_left _ ha).ne'
    (Nat.lcm_pos hab hac).ne'
  simp only [Nat.factorization_gcd ha.ne' hbc.ne', Nat.factorization_gcd ha.ne' hb.ne',
    Nat.factorization_gcd ha.ne' hc.ne', Nat.factorization_lcm hb.ne' hc.ne',
    Nat.factorization_lcm hab.ne' hac.ne']
  intro p
  exact inf_sup_left _ _ _

private theorem gcd_offset (t i j : ℕ) :
    (t + i + j).gcd (t + i) = (t + i + j).gcd j := by
  calc
    _ = j.gcd (t + i) := by
      rw [show t + i + j = j + (t + i) by omega, Nat.gcd_add_self_left]
    _ = (t + i).gcd j := Nat.gcd_comm _ _
    _ = _ := (Nat.gcd_add_self_left j (t + i)).symm

private theorem L_fold (t : ℕ) :
    L t = (t + 5).lcm ((t + 4).lcm ((t + 3).lcm ((t + 2).lcm (t + 1)))) := by
  have hs : Finset.Icc (t + 1) (t + 5) = {t + 5, t + 4, t + 3, t + 2, t + 1} := by
    ext x
    simp
    omega
  simp [L, hs, Finset.lcm_insert, lcm_eq_nat_lcm]

private def d3 (t : ℕ) : ℕ := (t + 3).gcd 2
private def d4 (t : ℕ) : ℕ := ((t + 4).gcd 2).lcm ((t + 4).gcd 3)
private def d5 (t : ℕ) : ℕ := ((t + 5).gcd 2).lcm (((t + 5).gcd 3).lcm ((t + 5).gcd 4))

private theorem gcd_period (t k j : ℕ) (hj : j ∣ 12) :
    (t + k).gcd j = (t % 12 + k).gcd j := by
  rw [Nat.gcd_comm (t + k), Nat.gcd_comm (t % 12 + k),
    Nat.gcd_rec j (t + k), Nat.gcd_rec j (t % 12 + k)]
  congr 1
  rw [Nat.add_mod t k, Nat.add_mod (t % 12) k, Nat.mod_mod_of_dvd t hj]

private theorem defect_eq (t : ℕ) : defect t = d3 t * d4 t * d5 t := by
  have hmod (j : ℕ) (hj : j ∣ 12) : t % 12 % j = t % j := Nat.mod_mod_of_dvd t hj
  have hd : defect t = defect (t % 12) := by
    simp [defect, hmod 2 (by decide), hmod 3 (by decide), hmod 4 (by decide)]
  rw [hd]
  unfold d3 d4 d5
  rw [gcd_period t 3 2 (by decide), gcd_period t 4 2 (by decide),
    gcd_period t 4 3 (by decide), gcd_period t 5 2 (by decide),
    gcd_period t 5 3 (by decide), gcd_period t 5 4 (by decide)]
  have h : ∀ r : Fin 12, defect r.val = d3 r.val * d4 r.val * d5 r.val := by decide +kernel
  exact h ⟨t % 12, Nat.mod_lt _ (by decide)⟩

private theorem product_lcm (t : ℕ) : L t * defect t = P t := by
  let a := t + 1
  let b := t + 2
  let c := t + 3
  let d := t + 4
  let e := t + 5
  have ha : 0 < a := by dsimp [a]; omega
  have hb : 0 < b := by dsimp [b]; omega
  have hc : 0 < c := by dsimp [c]; omega
  have hd : 0 < d := by dsimp [d]; omega
  have he : 0 < e := by dsimp [e]; omega
  have offsets (i j : ℕ) (hij : i < j) : (t + j).gcd (t + i) = (t + j).gcd (j - i) := by
    have h := gcd_offset t i (j - i)
    rwa [show t + i + (j - i) = t + j by omega] at h
  have hba : b.gcd a = 1 := by simpa [a, b] using offsets 1 2 (by decide)
  have hcb : c.gcd b = 1 := by simpa [b, c] using offsets 2 3 (by decide)
  have hd_c : d.gcd c = 1 := by simpa [c, d] using offsets 3 4 (by decide)
  have hed : e.gcd d = 1 := by simpa [d, e] using offsets 4 5 (by decide)
  have hc' : c.gcd (b.lcm a) = d3 t := by
    rw [gcd_lcm_right hc hb ha, hcb, Nat.lcm_one_left]
    exact offsets 1 3 (by decide)
  have hd' : d.gcd (c.lcm (b.lcm a)) = d4 t := by
    rw [gcd_lcm_right hd hc (Nat.lcm_pos hb ha), hd_c, Nat.lcm_one_left,
      gcd_lcm_right hd hb ha]
    rw [offsets 2 4 (by decide : 2 < 4), offsets 1 4 (by decide : 1 < 4)]
    rfl
  have he' : e.gcd (d.lcm (c.lcm (b.lcm a))) = d5 t := by
    rw [gcd_lcm_right he hd (Nat.lcm_pos hc (Nat.lcm_pos hb ha)), hed, Nat.lcm_one_left,
      gcd_lcm_right he hc (Nat.lcm_pos hb ha), gcd_lcm_right he hb ha]
    rw [offsets 3 5 (by decide : 3 < 5), offsets 2 5 (by decide : 2 < 5),
      offsets 1 5 (by decide : 1 < 5)]
    rfl
  have h2 := Nat.lcm_mul_gcd b a
  have h3 := Nat.lcm_mul_gcd c (b.lcm a)
  have h4 := Nat.lcm_mul_gcd d (c.lcm (b.lcm a))
  have h5 := Nat.lcm_mul_gcd e (d.lcm (c.lcm (b.lcm a)))
  rw [hba, mul_one] at h2
  rw [hc'] at h3
  rw [hd'] at h4
  rw [he'] at h5
  rw [defect_eq, L_fold]
  change e.lcm (d.lcm (c.lcm (b.lcm a))) * (d3 t * d4 t * d5 t) = a * b * c * d * e
  calc
    _ = e.lcm (d.lcm (c.lcm (b.lcm a))) * d5 t * d4 t * d3 t := by ac_rfl
    _ = e * (d.lcm (c.lcm (b.lcm a)) * d4 t) * d3 t := by rw [h5]; ac_rfl
    _ = e * d * (c.lcm (b.lcm a) * d3 t) := by rw [h4]; ac_rfl
    _ = _ := by rw [h3, h2]; ac_rfl

theorem step : OMA.R_is_19_the_least_possible_height_of_the_lcm_ratio_for_two_dis_p_0105_R1_H1_R1.H1 := product_lcm

end OMA.P_is_19_the_least_possible_height_of_the_lcm_ratio_for_two_dis_p_0105_R1_H1_R1_H1

theorem OMA.solution : OMA.R_is_19_the_least_possible_height_of_the_lcm_ratio_for_two_dis_p_0105_R1_H1_R1.H1 :=
  OMA.P_is_19_the_least_possible_height_of_the_lcm_ratio_for_two_dis_p_0105_R1_H1_R1_H1.step
