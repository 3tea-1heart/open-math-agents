import OMAStatements.S_oeis_a329454_c2

open OMA.S_oeis_a329454_c2

namespace OMA.P_oeis_a329454_c2

theorem extend (x y : ℕ) (hxy : x < y) :
    ∃ z, y < z ∧ 2 < y + z ∧ (y + z).Prime ∧ ¬ (x + z).Prime := by
  obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (y + 2)
  have hc : (y - x).Coprime q := by
    apply Nat.Coprime.symm
    apply hqp.coprime_iff_not_dvd.mpr
    intro hd
    have := Nat.le_of_dvd (show 0 < y - x by omega) hd
    omega
  obtain ⟨p, hlarge, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (2 * y + q) hqp.ne_zero hc
  have hd := (Nat.modEq_iff_dvd' (show y - x ≤ p by omega)).mp hmod.symm
  refine ⟨p - y, by omega, by omega, ?_, ?_⟩
  · rwa [Nat.add_sub_of_le (show y ≤ p by omega)]
  · intro hprime
    have heq : x + (p - y) = p - (y - x) := by omega
    have hdiv : q ∣ x + (p - y) := heq ▸ hd
    rcases hprime.eq_one_or_self_of_dvd q hdiv with h | h <;> omega

noncomputable def next (x y : ℕ) : ℕ :=
  if h : x < y then Classical.choose (extend x y h) else 0

theorem next_spec {x y : ℕ} (h : x < y) :
    y < next x y ∧ 2 < y + next x y ∧ (y + next x y).Prime ∧
      ¬ (x + next x y).Prime := by
  simpa only [next, dif_pos h] using Classical.choose_spec (extend x y h)

noncomputable def seq : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | 2 => 4
  | n + 3 => next (seq n) (seq (n + 2))

theorem rising (n : ℕ) : seq n < seq (n + 1) ∧ seq (n + 1) < seq (n + 2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    exact ⟨ih.2, (next_spec (ih.1.trans ih.2)).1⟩

theorem adjacent (n : ℕ) : 2 < seq n + seq (n + 1) ∧ (seq n + seq (n + 1)).Prime := by
  match n with
  | 0 => decide
  | 1 => decide
  | n + 2 =>
    exact ⟨(next_spec ((rising n).1.trans (rising n).2)).2.1,
      (next_spec ((rising n).1.trans (rising n).2)).2.2.1⟩

theorem gap_two (n : ℕ) : ¬ (seq n + seq (n + 2)).Prime := by
  have h₁ := (adjacent n).2.eq_two_or_odd.resolve_left (by have := (adjacent n).1; omega)
  have h₂ := (adjacent (n + 1)).2.eq_two_or_odd.resolve_left
    (by have := (adjacent (n + 1)).1; omega)
  change (seq (n + 1) + seq (n + 2)) % 2 = 1 at h₂
  have hl := (adjacent n).1
  have hm := (rising n).2
  intro hp
  rcases hp.eq_two_or_odd with h | h <;> omega

theorem gap_three (n : ℕ) : ¬ (seq n + seq (n + 3)).Prime :=
  (next_spec ((rising n).1.trans (rising n).2)).2.2.2

end OMA.P_oeis_a329454_c2

open OMA.P_oeis_a329454_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a329454_c2.main := by
  refine ⟨seq, (strictMono_nat_of_lt_succ fun n => (rising n).1).injective, fun n => ?_⟩
  have h01 : (seq n + seq (n + 1)).Prime := (adjacent n).2
  have h12 : (seq (n + 1) + seq (n + 2)).Prime := (adjacent (n + 1)).2
  have h23 : (seq (n + 2) + seq (n + 3)).Prime := (adjacent (n + 2)).2
  have h02 : ¬ (seq n + seq (n + 2)).Prime := gap_two n
  have h13 : ¬ (seq (n + 1) + seq (n + 3)).Prime := gap_two (n + 1)
  have h03 : ¬ (seq n + seq (n + 3)).Prime := gap_three n
  unfold primeSumCount
  have hf : Finset.univ.filter (fun ij : Fin 4 × Fin 4 =>
      ij.1 < ij.2 ∧ (seq (n + ij.1.val) + seq (n + ij.2.val)).Prime) =
      {(0, 1), (1, 2), (2, 3)} := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, Fin.lt_def] <;>
      norm_num [h01, h12, h23, h02, h13, h03] <;> decide
  rw [hf]
  decide
