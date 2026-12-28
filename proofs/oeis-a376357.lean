import OMAStatements.S_oeis_a376357

-- Problem: A376357: Positions of numbers in A007961 that end in 0.
-- Upstream: formal-conjectures statements/oeis-a376357.lean:0 (declaration OMA.S_oeis_a376357.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: D r b is the remainder of r after the greedy steps for the place values
-- (b+1)^2, ..., 2^2. For n >= 1 the last decimal digit of A007961(n) is D n n, which is at most 3,
-- and D (n+1) (n+1) is either D n n + 1 or 0. So every four consecutive numbers after any n
-- contain a term, which bounds the gaps by 4; the gaps 1, 2, 3, 4 occur at 8-9, 34-36, 13-16
-- and 4-8.

namespace S07A376357

open OMA.S_oeis_a376357

/-- D r b: the remainder of r after the greedy steps for the place values (b+1)^2, ..., 2^2. -/
def D : ℕ → ℕ → ℕ
  | r, 0 => r
  | r, b + 1 => D (r % (b + 2) ^ 2) b

theorem zero (b : ℕ) : D 0 b = 0 := by
  induction b <;> simp_all [D]

theorem bound : ∀ b r : ℕ, D r (b+1) < 4
  | 0, r => Nat.mod_lt r (by decide)
  | b+1, r => bound b _

theorem step : ∀ b r : ℕ, D (r+1) b = D r b + 1 ∨ D (r+1) b = 0
  | 0, _ => .inl rfl
  | b+1, r => by
    rw [D,D,← Nat.mod_add_mod r ((b+2)^2) 1]
    rcases lt_or_eq_of_le (show r % (b+2)^2 + 1 ≤ (b+2)^2 from Nat.mod_lt _ (by positivity)) with h|h
    · rw [Nat.mod_eq_of_lt h]
      exact step b _
    · simp [h,zero]

theorem D_stable (r b : ℕ) (hr : r < (b + 2) ^ 2) {c : ℕ} (hbc : b ≤ c) :
    D r c = D r b := by
  induction c, hbc using Nat.le_induction with
  | base => rfl
  | succ c hbc ih =>
    have h : (b + 2) ^ 2 ≤ (c + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    rw [D, Nat.mod_eq_of_lt (hr.trans_le h), ih]

theorem rep_mod : ∀ b r : ℕ, rep r (b + 1) % 10 = D r b % 10
  | 0, r => by simp [rep, D]
  | b + 1, r => by
    rw [rep, pow_succ (10 : ℕ) b, ← mul_assoc, Nat.mul_add_mod', D, rep_mod]

abbrev P (m : ℕ) : Prop := 1 ≤ m ∧ A007961 m % 10 = 0

theorem window (n : ℕ) : ∃ j, n < j ∧ j ≤ n+4 ∧ P j := by
  have r (m : ℕ) : D (m+1) (m+1) = D m m + 1 ∨ D (m+1) (m+1) = 0 := by
    rw [← D_stable m m (by nlinarith) (Nat.le_succ m)]
    exact step _ _
  have : ∃ j, n < j ∧ j ≤ n+4 ∧ D j j = 0 := by
    have := bound (n+3) (n+4)
    have := r n
    have := r (n+1)
    have := r (n+2)
    have := r (n+3)
    by_contra! h
    have := h (n+1) (by omega) (by omega)
    have := h (n+2) (by omega) (by omega)
    have := h (n+3) (by omega) (by omega)
    have := h (n+4) (by omega) (by omega)
    simp only [Nat.add_assoc,Nat.reduceAdd] at *
    omega
  obtain ⟨j,h,k,p⟩ := this
  refine ⟨j,h,k,by omega,?_⟩
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sqrt_pos.mpr (show 0 < j by omega)).ne'
  have := Nat.sqrt_le_self j
  rw [A007961,hb,rep_mod,← D_stable j b (Nat.sqrt_lt'.mp (by omega)) (show b ≤ j by omega),p]

end S07A376357

open OMA.S_oeis_a376357 S07A376357 in
theorem OMA.solution : type_of% @OMA.S_oeis_a376357.main := by
  have inf : (Set.ofPred P).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro n
    obtain ⟨j,h,-,p⟩ := window n
    exact ⟨j,p,h⟩
  ext d
  simp only [Set.mem_ofPred_eq,Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_|n,hn,rfl⟩
    · omega
    simp only [a,Nat.add_sub_cancel]
    have : Nat.nth P n < Nat.nth P (n+1) := Nat.nth_strictMono inf (Nat.lt_succ_self n)
    obtain ⟨j,h,k,p⟩ := window (Nat.nth P n)
    have : Nat.nth P (n+1) ≤ j := le_of_not_gt fun h' => h.not_ge (Nat.le_nth_of_lt_nth_succ h' p)
    unfold P at *
    omega
  · intro hd
    let u : Fin 4 → ℕ := ![8,34,13,4]
    have v : ∀ i : Fin 4, P (u i) ∧ P (u i+i.val+1) ∧
        Nat.count P (u i+i.val+1) = Nat.count P (u i)+1 := by decide +kernel
    let i : Fin 4 := ⟨d-1,by omega⟩
    obtain ⟨p,q,h⟩ := v i
    refine ⟨Nat.count P (u i)+1,by omega,?_⟩
    change Nat.nth P (Nat.count P (u i)+1) - Nat.nth P (Nat.count P (u i)) = d
    rw [← h,Nat.nth_count p,Nat.nth_count q]
    simp [i]; omega
