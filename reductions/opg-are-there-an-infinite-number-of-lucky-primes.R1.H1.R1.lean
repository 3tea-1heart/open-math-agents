import OMAReductions.R_opg_are_there_an_infinite_number_of_lucky_primes_R1

/-!
For a block of ranks [N, 2N), both members of each adjacent pair stabilize
by stage N. The deletion denominators are at least 2k + 2 at step k, so
the square of the index inflation is bounded by the telescoping product
of (2k + 3)/(2k + 1). With N = t^4 the first member is below (2t^2)^3.

Keep gaps of two whose lower endpoint has least prime factor above 2t^2.
The count asks for more than t^3 such ranks on arbitrarily large blocks.
The signed sum asks for an eventual upper bound of t^3 on the excess of
composites over primes there. The cube bound makes this interpretation
exact even for prime squares. No condition on factors of the upper
endpoint is needed.
-/

namespace OMA.R_opg_are_there_an_infinite_number_of_lucky_primes_R1_H1_R1

open OMA.S_opg_are_there_an_infinite_number_of_lucky_primes ArithmeticFunction Finset

/-- Arbitrarily large blocks contain many gap-two starts after sieving out
small factors of the first member. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ t : ℕ, B < t ∧
    let f := luckyStage (t ^ 4)
    t ^ 3 < ((Ico (t ^ 4) (2 * t ^ 4)).filter fun i =>
      f (i + 1) = f i + 2 ∧ 2 * t ^ 2 < (f i).minFac).card

/-- A one-sided parity estimate on the same finite sieve. -/
def H2 : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
    let f := luckyStage (t ^ 4)
    (∑ i ∈ (Ico (t ^ 4) (2 * t ^ 4)).filter (fun i =>
      f (i + 1) = f i + 2 ∧ 2 * t ^ 2 < (f i).minFac), liouville (f i)) ≤ (t : ℤ) ^ 3

lemma stage_lower (k i : ℕ) : 2 * i + 1 ≤ luckyStage k i := by
  induction k generalizing i with
  | zero => simp [luckyStage]
  | succ k ih =>
    rw [luckyStage]
    exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_add_right i _)) 1) (ih _)

lemma stage_nested (k : ℕ) :
    Set.range (luckyStage (k + 1)) ⊆ Set.range (luckyStage k) := by
  rintro _ ⟨i, rfl⟩
  rw [luckyStage]
  exact ⟨_, rfl⟩

lemma stable (k i : ℕ) (hi : i ≤ 2 * k + 1) :
    luckyStage (k + 1) i = luckyStage k i := by
  have h := stage_lower k (k + 1)
  simp only [luckyStage, Nat.div_eq_of_lt (show i < luckyStage k (k + 1) - 1 by omega), add_zero]

lemma survives (k i : ℕ) (hi : i ≤ 2 * k + 1) : IsLucky (luckyStage k i) := by
  intro j
  rcases le_total j k with hj | hj
  · have hsub : Set.range (luckyStage k) ⊆ Set.range (luckyStage j) := by
      clear hi
      induction k, hj using Nat.le_induction with
      | base => exact Set.Subset.rfl
      | succ m _ ih => exact (stage_nested m).trans ih
    exact hsub ⟨i, rfl⟩
  · refine ⟨i, ?_⟩
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ m _ ih => rw [stable m i (by omega), ih]

/-- The squared index inflation telescopes across the deletion stages. -/
lemma stage_upper (k i : ℕ) :
    luckyStage k i ^ 2 ≤ (2 * i + 1) ^ 2 * (2 * k + 1) := by
  induction k generalizing i with
  | zero => simp [luckyStage]
  | succ k ih =>
    let d := luckyStage k (k + 1) - 1
    have hd : 2 * k + 2 ≤ d := by
      have := stage_lower k (k + 1)
      unfold d
      omega
    let j := i + i / d
    have hdiv : i / d * (2 * k + 2) ≤ i :=
      (Nat.mul_le_mul_left _ hd).trans (Nat.div_mul_le_self i d)
    have hj : (2 * j + 1) * (2 * k + 2) ≤ (2 * i + 1) * (2 * k + 3) := by
      unfold j
      nlinarith
    rw [luckyStage]
    refine (ih j).trans ?_
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (2 * k + 2) ^ 2 by positivity)
    calc
      _ = ((2 * j + 1) * (2 * k + 2)) ^ 2 * (2 * k + 1) := by ring
      _ ≤ ((2 * i + 1) * (2 * k + 3)) ^ 2 * (2 * k + 1) := by gcongr
      _ ≤ _ := by
        have ht : (2 * k + 3) * (2 * k + 1) ≤ (2 * k + 2) ^ 2 := by nlinarith
        convert Nat.mul_le_mul_left ((2 * i + 1) ^ 2 * (2 * k + 3)) ht using 1 <;> ring

lemma block_bound {t i : ℕ} (ht : 0 < t) (hi : i < 2 * t ^ 4) :
    luckyStage (t ^ 4) i < (2 * t ^ 2) ^ 3 := by
  have h : 0 < t ^ 4 := by positivity
  apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    _ ≤ (2 * i + 1) ^ 2 * (2 * t ^ 4 + 1) := stage_upper _ _
    _ ≤ (4 * t ^ 4) ^ 2 * (3 * t ^ 4) := by
      have h₁ : 2 * i + 1 ≤ 4 * t ^ 4 := by omega
      have h₂ : 2 * t ^ 4 + 1 ≤ 3 * t ^ 4 := by omega
      exact Nat.mul_le_mul (Nat.pow_le_pow_left h₁ _) h₂
    _ = 48 * t ^ 12 := by ring
    _ < 64 * t ^ 12 := by gcongr; norm_num
    _ = _ := by ring

/-- Below the cube of the sieving threshold, a surviving composite has
exactly two prime factors, counted with multiplicity. -/
lemma parity_of_composite {n z : ℕ} (hn : 1 < n) (hz : z < n.minFac)
    (hs : n < z ^ 3) (hc : ¬ n.Prime) : liouville n = 1 := by
  have hp := Nat.minFac_prime hn.ne'
  obtain ⟨m, hm⟩ := Nat.minFac_dvd n
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by
    intro he
    rw [he, mul_zero] at hm
    omega)
  have hm1 : m ≠ 1 := by
    intro he
    rw [he, mul_one] at hm
    exact hc (hm.symm ▸ hp)
  have hq : m.Prime := by
    by_contra h
    have hd : m ∣ n := ⟨n.minFac, hm.trans (mul_comm _ _)⟩
    have hle := Nat.minFac_le_of_dvd (Nat.minFac_prime hm1).two_le
      ((Nat.minFac_dvd m).trans hd)
    apply hs.not_ge
    calc
      z ^ 3 = z * z ^ 2 := by ring
      _ ≤ n.minFac * m.minFac ^ 2 :=
        Nat.mul_le_mul hz.le (Nat.pow_le_pow_left (hz.le.trans hle) _)
      _ ≤ n.minFac * m := Nat.mul_le_mul_left _ (Nat.minFac_sq_le_self hm0 h)
      _ = n := hm.symm
  have hfac : cardFactors n = 2 := by
    conv_lhs => rw [hm]
    rw [cardFactors_mul hp.ne_zero hq.ne_zero, cardFactors_apply_prime hp,
      cardFactors_apply_prime hq]
  rw [liouville_apply (by omega), hfac]
  norm_num

theorem main : H1 → H2 → OMA.R_opg_are_there_an_infinite_number_of_lucky_primes_R1.H1 := by
  rintro hcount ⟨T, hsum⟩
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨t, ht, hmany⟩ := hcount (max B T)
  have ht0 : 0 < t := by omega
  have hlarge := Nat.le_self_pow (by decide : 4 ≠ 0) t
  let f := luckyStage (t ^ 4)
  let S := (Ico (t ^ 4) (2 * t ^ 4)).filter fun i =>
    f (i + 1) = f i + 2 ∧ 2 * t ^ 2 < (f i).minFac
  change t ^ 3 < S.card at hmany
  have hsum' : (∑ i ∈ S, liouville (f i)) ≤ (t : ℤ) ^ 3 := hsum t (by omega)
  have hex : ∃ i ∈ S, (f i).Prime := by
    by_contra! hnone
    have hone : ∀ i ∈ S, liouville (f i) = 1 := by
      intro i hi
      obtain ⟨hmem, _, hrough⟩ := mem_filter.mp hi
      obtain ⟨hlo, hup⟩ := mem_Ico.mp hmem
      have hl : 2 * i + 1 ≤ f i := stage_lower _ _
      exact parity_of_composite (by omega) hrough (block_bound ht0 hup) (hnone i hi)
    rw [sum_congr rfl hone, sum_const, nsmul_eq_mul, mul_one] at hsum'
    exact (not_le.mpr hmany) (by exact_mod_cast hsum')
  obtain ⟨i, hi, hp⟩ := hex
  obtain ⟨hmem, hgap, _⟩ := mem_filter.mp hi
  obtain ⟨hlo, hup⟩ := mem_Ico.mp hmem
  have hl : 2 * i + 1 ≤ f i := stage_lower _ _
  refine ⟨f i, ⟨hp, survives _ _ (by omega), ?_⟩, by omega⟩
  rw [← hgap]
  exact survives _ _ (by omega)

end OMA.R_opg_are_there_an_infinite_number_of_lucky_primes_R1_H1_R1

