import OMAReductions.R_oeis_a211384_R1_H2_R1

section OeisA211384R1H2R1H1

open OMA.S_oeis_a211384

private lemma terms_size (s : ℕ) : (terms s).size = s + 3 := by
  induction s with
  | zero => decide
  | succ s ih =>
    simp only [terms, Array.size_push, ih]

private lemma terms_getElem?_succ_of_lt (s j : ℕ) (hj : j < s + 3) :
    (terms (s + 1))[j]? = (terms s)[j]? := by
  have hlt : j < (terms s).size := by rw [terms_size]; exact hj
  simp only [terms]
  rw [Array.getElem?_push_lt hlt, getElem?_pos (terms s) j hlt]

private lemma terms_getElem?_mono (s t j : ℕ) (hst : s ≤ t) (hj : j < s + 3) :
    (terms t)[j]? = (terms s)[j]? := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ t hst ih =>
    rw [terms_getElem?_succ_of_lt t j (by omega), ih]

private lemma terms_getElem?_eq_some_a (s d : ℕ) (hd : d < s + 3) :
    (terms s)[d]? = some (a d) := by
  have hle : d - 2 ≤ s := by omega
  have hd_lt : d < (d - 2) + 3 := by omega
  rw [terms_getElem?_mono (d - 2) s d hle hd_lt]
  have hlt : d < (terms (d - 2)).size := by rw [terms_size]; exact hd_lt
  have hpos : (terms (d - 2))[d]? = some (terms (d - 2))[d] := getElem?_pos (terms (d - 2)) d hlt
  simp only [a, hpos, Option.getD_some]

private lemma foldl_lcm_dvd_init (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℕ)
    (L : List ℕ) (acc : ℕ) :
    acc ∣ L.foldl (fun a d => if P d then Nat.lcm a (f d) else a) acc := by
  induction L generalizing acc with
  | nil => exact dvd_refl _
  | cons x xs ih =>
    simp only [List.foldl_cons]
    by_cases hx : P x
    · rw [if_pos hx]
      exact dvd_trans (Nat.dvd_lcm_left acc (f x)) (ih _)
    · rw [if_neg hx]
      exact ih acc

private lemma foldl_lcm_dvd_mem (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℕ)
    (L : List ℕ) (acc d : ℕ) (hd : d ∈ L) (hP : P d) :
    f d ∣ L.foldl (fun a x => if P x then Nat.lcm a (f x) else a) acc := by
  induction L generalizing acc with
  | nil => cases hd
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hd with rfl | hxs
    · rw [if_pos hP]
      exact dvd_trans (Nat.dvd_lcm_right acc (f d)) (foldl_lcm_dvd_init P f xs _)
    · exact ih _ hxs

private lemma a_dvd_a_of_dvd {n d : ℕ} (hn : 3 ≤ n) (hd0 : 0 < d) (hdn : d < n) (hdvd : d ∣ n) :
    a d ∣ a n := by
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 3 := ⟨n - 3, by omega⟩
  have ha_eq : a (s + 3) =
      let prev := terms s
      let multiple := (List.range (s + 3)).foldl (fun acc x =>
        if 0 < x ∧ (s + 3) % x = 0 then Nat.lcm acc (prev[x]?.getD 1) else acc) 1
      let last := prev[s + 3 - 1]?.getD 0
      (last / multiple + 1) * multiple := by
    have hsub : s + 3 - 2 = s + 1 := by omega
    unfold a
    rw [hsub]
    simp only [terms]
    have hsz : (terms s).size = s + 3 := terms_size s
    rw [← hsz, Array.getElem?_push_size, hsz]
    simp only [Option.getD_some]
  rw [ha_eq]
  refine dvd_trans ?_ (dvd_mul_left _ _)
  have hprev : (terms s)[d]?.getD 1 = a d := by
    rw [terms_getElem?_eq_some_a s d hdn]
    rfl
  rw [← hprev]
  exact foldl_lcm_dvd_mem (fun x => 0 < x ∧ (s + 3) % x = 0) (fun x => (terms s)[x]?.getD 1)
    (List.range (s + 3)) 1 d (List.mem_range.mpr hdn) ⟨hd0, Nat.mod_eq_zero_of_dvd hdvd⟩

theorem OMA.solution : OMA.R_oeis_a211384_R1_H2_R1.H1 := by
  intro n hn _ _ ⟨d, e, hd0, hdn, hdvd, he0, hen, hevd, hgcd⟩ heq
  have hd_dvd : a d ∣ a n := a_dvd_a_of_dvd (by omega) hd0 hdn hdvd
  have he_dvd : a e ∣ a (n - 1) := a_dvd_a_of_dvd (by omega) he0 hen hevd
  have hg1 : Nat.gcd (a d) (a e) ∣ a n := dvd_trans (Nat.gcd_dvd_left _ _) hd_dvd
  have hg2 : Nat.gcd (a d) (a e) ∣ a (n - 1) := dvd_trans (Nat.gcd_dvd_right _ _) he_dvd
  rw [heq] at hg1
  have hg_one : Nat.gcd (a d) (a e) ∣ 1 := (Nat.dvd_add_right hg2).mp hg1
  have hle : Nat.gcd (a d) (a e) ≤ 1 := Nat.le_of_dvd Nat.one_pos hg_one
  omega

end OeisA211384R1H2R1H1
