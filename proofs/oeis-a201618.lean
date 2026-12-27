import OMAStatements.S_oeis_a201618

namespace OMA.S_oeis_a201618

open PowerSeries





/-- Number of columns of length m that pass the scan from the state (p, s). -/
def N (p : Fin 4) (s : Bool) (m : ℕ) : ℕ :=
  ∑ y : Fin m → Fin 4, if ok p s (List.ofFn y) = true then 1 else 0

theorem sum_cons (m : ℕ) (f : List (Fin 4) → ℕ) :
    ∑ x : Fin (m + 1) → Fin 4, f (List.ofFn x) =
      ∑ c : Fin 4, ∑ y : Fin m → Fin 4, f (c :: List.ofFn y) := by
  rw [← (Fin.consEquiv fun _ => Fin 4).sum_comp, Fintype.sum_prod_type]
  simp [List.ofFn_succ]

theorem N_zero (p : Fin 4) (s : Bool) : N p s 0 = if s = true then 1 else 0 := by
  cases s <;> simp [N, ok]

theorem N_succ (p : Fin 4) (s : Bool) (m : ℕ) :
    N p s (m + 1) = ∑ c : Fin 4, if p ≤ c then (if c = p then N c true m else
      (if s = true then N c false m else 0)) else 0 := by
  have h := sum_cons m (fun l => if ok p s l = true then 1 else 0)
  unfold N
  rw [h]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hpc : p ≤ c
  · by_cases hc : c = p
    · subst hc
      simp [ok]
    · cases s <;> simp [ok, hpc, hc]
  · simp [ok, hpc]

/-- Counts by state: t i from (i, true) and f i from (i, false). -/
structure S where
  t0 : ℕ
  t1 : ℕ
  t2 : ℕ
  t3 : ℕ
  f0 : ℕ
  f1 : ℕ
  f2 : ℕ
  f3 : ℕ

def st : ℕ → S
  | 0 => ⟨1, 1, 1, 1, 0, 0, 0, 0⟩
  | m + 1 =>
    let s := st m
    ⟨s.t0 + s.f1 + s.f2 + s.f3, s.t1 + s.f2 + s.f3, s.t2 + s.f3, s.t3, s.t0, s.t1, s.t2, s.t3⟩

def Tv (m : ℕ) (p : Fin 4) : ℕ :=
  if p = 0 then (st m).t0 else if p = 1 then (st m).t1 else if p = 2 then (st m).t2 else (st m).t3

def Fv (m : ℕ) (p : Fin 4) : ℕ :=
  if p = 0 then (st m).f0 else if p = 1 then (st m).f1 else if p = 2 then (st m).f2 else (st m).f3

theorem N_eq (m : ℕ) : ∀ p, N p true m = Tv m p ∧ N p false m = Fv m p := by
  induction m with
  | zero => intro p; fin_cases p <;> simp [N_zero, Tv, Fv, st]
  | succ m ih =>
    intro p
    have ht : ∀ q, N q true m = Tv m q := fun q => (ih q).1
    have hf : ∀ q, N q false m = Fv m q := fun q => (ih q).2
    constructor
    · rw [N_succ]
      fin_cases p <;> simp [Fin.sum_univ_four, ht, hf, Tv, Fv, st]
    · rw [N_succ]
      fin_cases p <;> simp [Fin.sum_univ_four, ht, Tv, Fv, st]

/-- The sum over the first element. -/
def T (m : ℕ) : ℕ := (st m).f0 + (st m).f1 + (st m).f2 + (st m).f3

theorem a_succ (n : ℕ) : a (n + 1) = T n := by
  have h := sum_cons n (fun l => if valid l = true then 1 else 0)
  unfold a
  rw [Finset.card_filter, h, Fin.sum_univ_four]
  have e : ∀ c : Fin 4,
      (∑ y : Fin n → Fin 4, if valid (c :: List.ofFn y) = true then 1 else 0) = N c false n :=
    fun c => rfl
  rw [e 0, e 1, e 2, e 3, (N_eq n 0).2, (N_eq n 1).2, (N_eq n 2).2, (N_eq n 3).2]
  simp [Fv, T]

theorem T_rec (m : ℕ) :
    (T (m + 8) : ℤ) = 4 * T (m + 7) - 6 * T (m + 6) + 4 * T (m + 5) - T (m + 4) := by
  simp only [T, st]
  push_cast
  ring

theorem recurrence (n : ℕ) (hn : 8 < n) :
    (a n : ℤ) = 4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 9 ≤ n)
  have e := T_rec m
  simp only [← a_succ] at e
  exact e

theorem a_vals : a 1 = 0 ∧ a 2 = 4 ∧ a 3 = 4 ∧ a 4 = 10 ∧ a 5 = 16 ∧ a 6 = 26 ∧ a 7 = 40 ∧
    a 8 = 59 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [a_succ] <;> rfl

end OMA.S_oeis_a201618

open PowerSeries OMA.S_oeis_a201618 in
theorem OMA.solution : type_of% @OMA.S_oeis_a201618.main := by
  refine ⟨(PowerSeries.eq_mul_inv_iff_mul_eq (by simp)).2 ?_, recurrence⟩
  ring_nf
  ext (_|_|_|_|_|_|_|_|_|m) <;>
    simp [gf,← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,a_vals] <;> try norm_num
  have h := recurrence (m+9) (by omega)
  qify at h
  simp at h
  linear_combination h
