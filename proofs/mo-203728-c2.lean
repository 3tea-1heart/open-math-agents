import OMAStatements.S_mo_203728_c2

namespace OMA.P_mo_203728_c2
open OMA.S_mo_203728_c2

/-- suffix count with a natural number start -/
def L {n : ℕ} (ρ : Equiv.Perm (Fin n)) (i : ℕ) : ℕ :=
  ∑ j : Fin n, if i ≤ j.val ∧ ∀ k : Fin n, i ≤ k.val → k < j → ρ j < ρ k then 1 else 0

lemma L_eq {n : ℕ} (ρ : Equiv.Perm (Fin n)) (i : Fin n) : suffixMinima ρ i = L ρ i.val := by
  unfold suffixMinima L
  rw [Finset.card_filter]
  rfl

/-- insert the value `p` at position `q` -/
def ins {n : ℕ} (q p : Fin (n + 1)) (e : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquiv' q).trans ((Equiv.optionCongr e).trans (finSuccEquiv' p).symm)

lemma ins_self {n : ℕ} (q p : Fin (n + 1)) (e : Equiv.Perm (Fin n)) : ins q p e q = p := by
  simp [ins]

lemma ins_succAbove {n : ℕ} (q p : Fin (n + 1)) (e : Equiv.Perm (Fin n)) (k : Fin n) :
    ins q p e (q.succAbove k) = p.succAbove (e k) := by
  simp [ins]

lemma ins_bij {n : ℕ} (q : Fin (n + 1)) :
    Function.Bijective (fun x : Fin (n + 1) × Equiv.Perm (Fin n) => ins q x.1 x.2) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨p, e⟩ ⟨p', e'⟩ h
    simp only at h
    have h1 : p = p' := by rw [← ins_self q p e, h, ins_self]
    subst h1
    have h2 : e = e' := by
      ext k
      have := ins_succAbove q p e k
      rw [h, ins_succAbove] at this
      rw [Fin.succAbove_right_injective this]
    rw [h2]
  · simp [Fintype.card_perm, Nat.factorial_succ]

lemma sum_ins {n : ℕ} (q : Fin (n + 1)) (f : Equiv.Perm (Fin (n + 1)) → ℝ) :
    ∑ ρ, f ρ = ∑ p : Fin (n + 1), ∑ e : Equiv.Perm (Fin n), f (ins q p e) := by
  rw [← Fintype.sum_prod_type']
  exact ((ins_bij q).sum_comp f).symm

lemma L_front {n : ℕ} (p : Fin (n + 1)) (e : Equiv.Perm (Fin n)) (i : ℕ) :
    L (ins 0 p e) (i + 1) = L e i := by
  unfold L
  rw [Fin.sum_univ_succ]
  have h (k : Fin n) : ins 0 p e k.succ = p.succAbove (e k) := by
    simpa using ins_succAbove 0 p e k
  simp [Fin.forall_fin_succ, h]

lemma L_last {n : ℕ} (p : Fin (n + 1)) (e : Equiv.Perm (Fin n)) :
    L (ins (Fin.last n) p e) 0 = L e 0 + if p = 0 then 1 else 0 := by
  unfold L
  rw [Fin.sum_univ_castSucc]
  have h (k : Fin n) : ins (Fin.last n) p e k.castSucc = p.succAbove (e k) := by
    simpa using ins_succAbove (Fin.last n) p e k
  have key : (∀ k : Fin n, p < p.succAbove (e k)) ↔ p = 0 := by
    constructor
    · intro hk
      by_contra hp
      obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq (Ne.symm hp)
      have := hk (e.symm m)
      rw [Equiv.apply_symm_apply, hm] at this
      exact absurd this (Fin.not_lt_zero p)
    · rintro rfl k
      simp
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [Fin.forall_fin_succ', h, Fin.castSucc_lt_last, (Fin.castSucc_lt_last _).not_gt]
  · simp [Fin.forall_fin_succ', h, ins_self, Fin.castSucc_lt_last, key]

lemma sum_L (n : ℕ) :
    ∑ ρ : Equiv.Perm (Fin n), (L ρ 0 : ℝ) = n.factorial * (harmonic n : ℝ) := by
  induction n with
  | zero => simp [L]
  | succ n ih =>
    rw [sum_ins (Fin.last n)]
    simp only [L_last, Nat.cast_add, Finset.sum_add_distrib, ih, harmonic_succ]
    simp [Fintype.card_perm, Nat.factorial_succ]
    field_simp

lemma sum_exp (n i : ℕ) :
    ∑ ρ : Equiv.Perm (Fin n), Real.exp (L ρ i) ≤
      n.factorial * Real.exp ((Real.exp 1 - 1) * (harmonic n : ℝ)) := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  induction n generalizing i with
  | zero => simp [L]
  | succ n ih =>
    have hh : (harmonic (n + 1) : ℝ) = harmonic n + 1 / ((n : ℝ) + 1) := by
      rw [harmonic_succ]; push_cast; ring
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpos : 0 ≤ (Real.exp 1 - 1) * (1 / ((n : ℝ) + 1)) :=
      mul_nonneg (by linarith) (by positivity)
    rw [hh, mul_add, Real.exp_add, Nat.factorial_succ]
    push_cast
    cases i with
    | succ i =>
      rw [sum_ins 0]
      simp only [L_front]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      have h1 := Real.one_le_exp hpos
      calc ((n : ℝ) + 1) * ∑ e : Equiv.Perm (Fin n), Real.exp (L e i)
          ≤ ((n : ℝ) + 1) * (n.factorial * Real.exp ((Real.exp 1 - 1) * (harmonic n : ℝ))) :=
            mul_le_mul_of_nonneg_left (ih i) hn.le
        _ ≤ ((n : ℝ) + 1) * (n.factorial * Real.exp ((Real.exp 1 - 1) * (harmonic n : ℝ)))
              * Real.exp ((Real.exp 1 - 1) * (1 / ((n : ℝ) + 1))) :=
            le_mul_of_one_le_right (by positivity) h1
        _ = _ := by ring
    | zero =>
      rw [sum_ins (Fin.last n)]
      simp only [L_last, Nat.cast_add, Real.exp_add]
      simp_rw [← Finset.sum_mul]
      rw [← Finset.mul_sum, Fin.sum_univ_succ]
      simp only [Fin.succ_ne_zero, if_true, if_false, Nat.cast_one, Nat.cast_zero, Real.exp_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have h1 : Real.exp 1 + n ≤
          ((n : ℝ) + 1) * Real.exp ((Real.exp 1 - 1) * (1 / ((n : ℝ) + 1))) := by
        have := mul_le_mul_of_nonneg_left
          (Real.add_one_le_exp ((Real.exp 1 - 1) * (1 / ((n : ℝ) + 1)))) hn.le
        refine le_trans (le_of_eq ?_) this
        field_simp
        ring
      calc (∑ e : Equiv.Perm (Fin n), Real.exp (L e 0)) * (Real.exp 1 + n)
          ≤ (n.factorial * Real.exp ((Real.exp 1 - 1) * (harmonic n : ℝ))) *
            (((n : ℝ) + 1) * Real.exp ((Real.exp 1 - 1) * (1 / ((n : ℝ) + 1)))) :=
            mul_le_mul (ih 0) h1 (by positivity) (by positivity)
        _ = _ := by ring

lemma lower (n : ℕ) (hn : 1 ≤ n) : (harmonic n : ℝ) ≤ expectedMax n := by
  unfold expectedMax
  rw [le_div_iff₀ (by positivity), mul_comm, ← sum_L]
  refine Finset.sum_le_sum fun ρ _ => ?_
  have h : suffixMinima ρ ⟨0, hn⟩ ≤ maxSuffixMinima ρ :=
    Finset.le_sup (f := suffixMinima ρ) (Finset.mem_univ _)
  rw [L_eq] at h
  exact_mod_cast h

lemma exp_max {n : ℕ} (hn : 1 ≤ n) (ρ : Equiv.Perm (Fin n)) :
    Real.exp (maxSuffixMinima ρ) ≤ ∑ i : Fin n, Real.exp (L ρ i.val) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (suffixMinima ρ)
  unfold maxSuffixMinima
  rw [hi, L_eq]
  exact Finset.single_le_sum (f := fun i : Fin n => Real.exp (L ρ i.val))
    (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i)

lemma upper (n : ℕ) (hn : 1 ≤ n) : expectedMax n ≤ Real.exp 1 * (harmonic n : ℝ) := by
  set H : ℝ := (harmonic n : ℝ) with hH
  set a : ℝ := Real.exp 1 * H with ha
  have hf : (0 : ℝ) < n.factorial := by positivity
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∑ ρ : Equiv.Perm (Fin n), Real.exp (maxSuffixMinima ρ) ≤
      n * (n.factorial * Real.exp ((Real.exp 1 - 1) * H)) := by
    calc _ ≤ ∑ ρ : Equiv.Perm (Fin n), ∑ i : Fin n, Real.exp (L ρ i.val) :=
          Finset.sum_le_sum fun ρ _ => exp_max hn ρ
      _ = ∑ i : Fin n, ∑ ρ : Equiv.Perm (Fin n), Real.exp (L ρ i.val) := Finset.sum_comm
      _ ≤ ∑ _i : Fin n, (n.factorial * Real.exp ((Real.exp 1 - 1) * H)) :=
          Finset.sum_le_sum fun i _ => sum_exp n i.val
      _ = _ := by simp
  have h2 : (n : ℝ) ≤ Real.exp H := by
    have h3 := log_add_one_le_harmonic n
    calc (n : ℝ) = Real.exp (Real.log n) := (Real.exp_log hnpos).symm
      _ ≤ Real.exp H := Real.exp_le_exp.2
          ((Real.log_le_log hnpos (by push_cast; linarith)).trans h3)
  have h4 : ∑ ρ : Equiv.Perm (Fin n), Real.exp (maxSuffixMinima ρ) ≤ n.factorial * Real.exp a := by
    refine h1.trans ?_
    have : Real.exp a = Real.exp H * Real.exp ((Real.exp 1 - 1) * H) := by
      rw [← Real.exp_add]; congr 1; rw [ha]; ring
    rw [this]
    have h5 := mul_le_mul_of_nonneg_right h2
      (show 0 ≤ (n.factorial : ℝ) * Real.exp ((Real.exp 1 - 1) * H) by positivity)
    refine h5.trans (le_of_eq (by ring))
  have h6 : ∑ ρ : Equiv.Perm (Fin n), (((maxSuffixMinima ρ : ℝ) - a + 1) * Real.exp a) ≤
      n.factorial * Real.exp a := by
    refine le_trans (Finset.sum_le_sum fun ρ _ => ?_) h4
    have := mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp ((maxSuffixMinima ρ : ℝ) - a)) (Real.exp_pos a).le
    rwa [← Real.exp_add, sub_add_cancel] at this
  rw [← Finset.sum_mul] at h6
  have h7 := le_of_mul_le_mul_right h6 (Real.exp_pos a)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one] at h7
  unfold expectedMax
  rw [div_le_iff₀ hf]
  linarith

end OMA.P_mo_203728_c2

open OMA.P_mo_203728_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_203728_c2.main := by
  refine ⟨?_, fun n hn => ⟨lower n hn, upper n hn⟩⟩
  refine Asymptotics.IsBigO.of_bound (Real.exp 1) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have h0 : (0 : ℝ) ≤ (harmonic n : ℝ) := by
    have h := Real.log_nonneg (show (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
    exact h.trans (log_add_one_le_harmonic n)
  rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (h0.trans (lower n hn))]
  exact upper n hn
