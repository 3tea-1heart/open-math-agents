import OMAReductions.R_oeis_a211384_R1_H2_R1

namespace OMA.P_oeis_a211384_R1_H2_R1_H1

open OMA.S_oeis_a211384

private theorem terms_size (k : ℕ) : (terms k).size = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem terms_getElem?_eq_of_le {j k : ℕ} (hj : j ≤ k + 2) :
    (terms k)[j]? = (terms (j - 2))[j]? := by
  induction k with
  | zero =>
    have : j - 2 = 0 := by omega
    rw [this]
  | succ k ih =>
    by_cases h : j = k + 3
    · subst h
      rfl
    · have hlt : j < (terms k).size := by rw [terms_size]; omega
      rw [terms, Array.getElem?_push_lt hlt]
      simpa only [getElem?_pos (terms k) j hlt] using ih (by omega)

private theorem terms_getElem?_getD_one {j k : ℕ} (hj : j ≤ k + 2) :
    (terms k)[j]?.getD 1 = a j := by
  rw [terms_getElem?_eq_of_le hj, a]
  have hlt : j < (terms (j - 2)).size := by rw [terms_size]; omega
  rw [getElem?_pos (terms (j - 2)) j hlt]
  rfl

private def stepFn (n : ℕ) (xs : Array ℕ) (acc d : ℕ) : ℕ :=
  if 0 < d ∧ n % d = 0 then Nat.lcm acc (xs[d]?.getD 1) else acc

private theorem fold_preserves_dvd {b n : ℕ} (xs : Array ℕ) (ds : List ℕ)
    (acc : ℕ) (hacc : b ∣ acc) : b ∣ ds.foldl (stepFn n xs) acc := by
  induction ds generalizing acc with
  | nil => exact hacc
  | cons d ds ih =>
    rw [List.foldl_cons]
    apply ih
    unfold stepFn
    split
    · exact dvd_trans hacc (Nat.dvd_lcm_left _ _)
    · exact hacc

private theorem fold_mem_dvd {n d : ℕ} (xs : Array ℕ) (ds : List ℕ)
    (hd : d ∈ ds) (hpos : 0 < d) (hmod : n % d = 0) (acc : ℕ) :
    xs[d]?.getD 1 ∣ ds.foldl (stepFn n xs) acc := by
  induction ds generalizing acc with
  | nil => cases hd
  | cons x ds ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hd with rfl | hmem
    · apply fold_preserves_dvd
      unfold stepFn
      simp [hpos, hmod, Nat.dvd_lcm_right]
    · exact ih hmem _

private theorem pushed_value (xs : Array ℕ) (i x : ℕ) (hi : i = xs.size) :
    (xs.push x)[i]?.getD 0 = x := by
  subst i
  rw [getElem?_pos (xs.push x) xs.size (by simp), Array.getElem_push_eq]
  rfl

theorem a_dvd_a {d m : ℕ} (hm : 3 ≤ m) (hd0 : 0 < d) (hdm : d < m) (hdvd : d ∣ m) :
    a d ∣ a m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have hcurr : k + 3 - 2 = k + 1 := by omega
  have ha : a (k + 3) =
      ((terms k)[k + 3 - 1]?.getD 0 /
        ((List.range (k + 3)).foldl (stepFn (k + 3) (terms k)) 1) + 1) *
        ((List.range (k + 3)).foldl (stepFn (k + 3) (terms k)) 1) := by
    rw [a, hcurr, terms]
    exact pushed_value (terms k) (k + 3) _ (terms_size k).symm
  rw [ha]
  apply dvd_trans _ (dvd_mul_left _ _)
  rw [← terms_getElem?_getD_one (j := d) (k := k) (by omega)]
  exact fold_mem_dvd (terms k) (List.range (k + 3)) (List.mem_range.mpr hdm) hd0
    (Nat.mod_eq_zero_of_dvd hdvd) 1

end OMA.P_oeis_a211384_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a211384_R1_H2_R1.H1 := by
  intro n hn _ _ ⟨d, e, hd0, hdn, hdd, he0, hen, hed, hgcd⟩
  have h1 : OMA.S_oeis_a211384.a d ∣ OMA.S_oeis_a211384.a n :=
    OMA.P_oeis_a211384_R1_H2_R1_H1.a_dvd_a (by omega) hd0 hdn hdd
  have h2 : OMA.S_oeis_a211384.a e ∣ OMA.S_oeis_a211384.a (n - 1) :=
    OMA.P_oeis_a211384_R1_H2_R1_H1.a_dvd_a (by omega) he0 hen hed
  have hg1 : Nat.gcd (OMA.S_oeis_a211384.a d) (OMA.S_oeis_a211384.a e) ∣
      OMA.S_oeis_a211384.a n := dvd_trans (Nat.gcd_dvd_left _ _) h1
  have hg2 : Nat.gcd (OMA.S_oeis_a211384.a d) (OMA.S_oeis_a211384.a e) ∣
      OMA.S_oeis_a211384.a (n - 1) := dvd_trans (Nat.gcd_dvd_right _ _) h2
  intro heq
  rw [heq] at hg1
  have h1dvd : Nat.gcd (OMA.S_oeis_a211384.a d) (OMA.S_oeis_a211384.a e) ∣ 1 :=
    (Nat.dvd_add_right hg2).mp hg1
  have hle : Nat.gcd (OMA.S_oeis_a211384.a d) (OMA.S_oeis_a211384.a e) ≤ 1 :=
    Nat.le_of_dvd (by omega) h1dvd
  omega
