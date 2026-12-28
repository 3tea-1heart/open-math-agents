import OMAReductions.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R3_H2_R1

-- Credit: @bigdegenenergy

namespace OMA.P_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R3_H2_R1_H1

open OMA.S_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049
open Finset

private theorem pad {N : ℕ} (hN : 0 < N) (s : Stack N)
    (hs : IsBalanced s) (hb : HasSingleBase s) :
    ∃ t : Stack (N + 1), IsBalanced t ∧ HasSingleBase t ∧
      overhang hN s ≤ overhang (Nat.zero_lt_succ N) t := by
  obtain ⟨hv, F, P, nn, edge, force, moment⟩ := hs
  obtain ⟨b, base, only⟩ := hb
  have active (i : Fin N) (nz : F i none ≠ 0) : i = b :=
    only i (by simpa [supportLayer] using (edge i none nz).1)
  have bottom (j : Fin N) : F b (some j) = 0 := by
    by_contra nz
    have hl : s.layer b = s.layer j + 1 := (edge b (some j) nz).1
    have := (hv.1 j).1
    omega
  have bn : F b none ≠ 0 := by
    have h := force b
    simp only [Fintype.sum_option, bottom, sum_const_zero, add_zero] at h
    have hh : 0 ≤ ∑ j, F j (some b) := sum_nonneg fun _ _ => nn _ _
    linarith
  let q := P b none
  have hq : q ≤ 0 := (edge b none bn).2.2
  let T : ℝ := 1 + ∑ i, F i none
  have tp : 0 < T := by
    have hh : 0 ≤ ∑ i, F i none := sum_nonneg fun _ _ => nn _ _
    dsimp [T]
    linarith
  let t : Stack (N + 1) := ⟨Fin.cases q s.x, Fin.cases 1 (fun i => s.layer i + 1)⟩
  let f : Fin (N + 1) → Option (Fin (N + 1)) → ℝ :=
    Fin.cases (fun j => if j = none then T else 0)
      (fun i j => j.elim 0 (Fin.cases (F i none) (fun k => F i (some k))))
  let p : Fin (N + 1) → Option (Fin (N + 1)) → ℝ :=
    Fin.cases (fun _ => q)
      (fun i j => j.elim q (Fin.cases (P i none) (fun k => P i (some k))))
  have hl (i : Fin N) : 1 < t.layer i.succ := by
    change 1 < s.layer i + 1
    have := (hv.1 i).1
    omega
  refine ⟨t, ⟨⟨?_, ?_⟩, f, p, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change 1 ≤ 1 ∧ 1 ≤ N + 1
      omega
    · change 1 ≤ s.layer j + 1 ∧ s.layer j + 1 ≤ N + 1
      have := hv.1 j
      omega
  · intro i j
    refine Fin.cases ?_ (fun a => ?_) i
    · refine Fin.cases (fun ne _ => (ne rfl).elim) (fun b _ eq => ?_) j
      exact ((ne_of_gt (hl b)) eq.symm).elim
    · refine Fin.cases (fun _ eq => ?_) (fun b ne eq => ?_) j
      · exact ((ne_of_gt (hl a)) eq).elim
      · exact hv.2 a b (fun e => ne (congrArg Fin.succ e)) (Nat.add_right_cancel eq)
  · intro i j
    refine Fin.cases ?_ (fun a => ?_) i
    · cases j <;> simp [f, tp.le]
    · cases j with
      | none => simp [f]
      | some j =>
        exact Fin.cases (nn a none) (fun k => nn a (some k)) j
  · intro i j
    refine Fin.cases ?_ (fun a => ?_) i
    · cases j with
      | none =>
        intro _
        change 1 = 0 + 1 ∧ q ∈ Set.Icc (q - 1/2) (q + 1/2) ∧ q ≤ 0
        exact ⟨rfl, ⟨by linarith, by linarith⟩, hq⟩
      | some j => simp [f]
    · cases j with
      | none => simp [f]
      | some j =>
        refine Fin.cases ?_ (fun k => ?_) j
        · intro nz
          have ha : a = b := active a nz
          subst a
          change s.layer b + 1 = 1 + 1 ∧
            q ∈ Set.Icc (s.x b - 1/2) (s.x b + 1/2) ∧
            q ∈ Set.Icc (q - 1/2) (q + 1/2)
          exact ⟨congrArg (fun x => x + 1) base, (edge b none nz).2.1, by constructor <;> linarith⟩
        · intro nz
          have ⟨le, hi, hj⟩ := edge a (some k) nz
          change s.layer a + 1 = s.layer k + 1 + 1 ∧
            P a (some k) ∈ Set.Icc (s.x a - 1/2) (s.x a + 1/2) ∧
            P a (some k) ∈ Set.Icc (s.x k - 1/2) (s.x k + 1/2)
          exact ⟨congrArg (fun x => x + 1) le, hi, hj⟩
  · intro i
    refine Fin.cases ?_ (fun a => ?_) i
    · simp [f, T, Fin.sum_univ_succ]
    · simpa [f, Fintype.sum_option, Fin.sum_univ_succ] using force a
  · intro i
    refine Fin.cases ?_ (fun a => ?_) i
    · have hm (j : Fin N) : F j none * P j none = F j none * q := by
        by_cases hz : F j none = 0
        · simp [hz]
        · rw [active j hz]
      simp only [f, p, t, Fintype.sum_option, Fin.sum_univ_succ, Fin.cases_zero,
        Fin.cases_succ, Option.elim_some, reduceCtorEq,
        if_false, zero_mul, sum_const_zero, add_zero, zero_add, hm]
      rw [← sum_mul]
      dsimp [T]
      ring
    · simpa [f, p, t, Fintype.sum_option, Fin.sum_univ_succ] using moment a
  · refine ⟨0, rfl, fun a => ?_⟩
    refine Fin.cases (fun _ => rfl) (fun j eq => ?_) a
    exact ((ne_of_gt (hl j)) eq).elim
  · apply sup'_le
    intro i _
    exact le_sup' (fun j : Fin (N + 1) => t.x j + 1/2) (mem_univ i.succ)

end OMA.P_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R3_H2_R1_H1

theorem OMA.solution : OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R3_H2_R1.H1 :=
  fun _ hN s hs hb =>
    OMA.P_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R3_H2_R1_H1.pad hN s hs hb
