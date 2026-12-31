import OMAStatements.S_mo_242304_c2

open OMA.S_mo_242304_c2
open Filter

theorem OMA.solution : type_of% @OMA.S_mo_242304_c2.main := by
  classical
  intro ⟨c, hc, N, h⟩
  have hg := (tendsto_exp_mul_div_rpow_atTop c (Real.log 2)
    (Real.log_pos (by norm_num))).comp tendsto_natCast_atTop_atTop
  obtain ⟨K, hK⟩ := eventually_atTop.1 (tendsto_atTop.1 hg (2 : ℝ))
  let n := max (N + 1) K
  have hn : N ≤ n := (Nat.le_succ N).trans (le_max_left _ _)
  have hnpos : 0 < n := (Nat.succ_pos N).trans_le (le_max_left _ _)
  have hpow : (n : ℝ) ^ c < (2 : ℝ) ^ n := by
    have hh := hK n (le_max_right (N + 1) K)
    change 2 ≤ Real.exp (Real.log 2 * (n : ℝ)) / (n : ℝ) ^ c at hh
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)] at hh
    have hp : 0 < (n : ℝ) ^ c := Real.rpow_pos_of_pos (by exact_mod_cast hnpos) _
    have hh' := (le_div_iff₀ hp).mp hh
    linarith
  let m := 2 ^ (n + 1) - 1
  have hnexp : n ≤ 2 ^ n := n.lt_two_pow_self.le
  have hm : 2 ^ n ≤ m := by
    dsimp [m]
    rw [pow_succ]
    have hp : 0 < 2 ^ n := pow_pos (by decide) _
    omega
  have hcard : Fintype.card (Fin (n + 1) → Bool) = m + 1 := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    dsimp [m]
    have hp : 0 < 2 ^ (n + 1) := pow_pos (by decide) _
    omega
  let e : Fin (m + 1) ≃ (Fin (n + 1) → Bool) :=
    (finCongr hcard.symm).trans (Fintype.equivFin _).symm
  let f := e.trans (Equiv.swap (e (Fin.last m)) (fun _ => true))
  have hf : f (Fin.last m) = fun _ => true := by
    exact Equiv.swap_apply_left _ _
  refine h n m hn (hn.trans (hnexp.trans hm))
    (hpow.trans_le (by exact_mod_cast hm)) ?_
  refine ⟨fun i j => f j i, ?_, f.injective, ?_, ?_⟩
  · intro i k hik
    obtain ⟨j, hj⟩ := f.surjective (fun a => decide (a = i))
    have hh := congrFun hik j
    change f j i = f j k at hh
    simpa [hj, eq_comm] using hh.symm
  · exact ⟨Fin.last m, congrFun hf _⟩
  · exact ⟨Fin.last n, congrFun hf _⟩
