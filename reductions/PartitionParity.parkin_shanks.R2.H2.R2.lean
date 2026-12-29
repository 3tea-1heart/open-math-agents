import OMAReductions.R_PartitionParity_parkin_shanks_R2

-- Reduction PartitionParity.parkin_shanks.R2.H2.R2 of step PartitionParity.parkin_shanks.R2.H2
-- Credit: @dchaplinsky

namespace OMA.R_PartitionParity_parkin_shanks_R2_H2_R2

/- Count occurrences in the output of a binary filter of length at most L⁶
applied to the partition sequence. This includes changes at positive
lags d ≤ 2L³ - 2 via F = 1 + X^d. H1 controls pairs at distance at most L. H2 asks for
cancellation only in the remaining pairs. Cauchy–Schwarz on the cyclic
group then controls the signed imbalance of the whole prefix.

A route to H1 is to multiply the filtered sequence by (1 + X) and then
Euler's pentagonal series. For L ≥ 2 and L³ ≤ i < 4L³ the coefficient at the
pentagonal number g(i) vanishes. The constant term must therefore be
cancelled using a positive index r = g(i) - g(j). A fixed r can witness
at most τ(2r) such cancellations since i-j divides 2r and determines i.
This gives a lower bound of order L^(3-ε) for either output bit. -/

open Finset

/-- At scale W = L³ a linear combination with constant coefficient 1
takes each value more often than any fixed multiple of the near-diagonal width. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ M : ℕ, ∀ L ≥ M, ∀ F : PowerSeries (ZMod 2), F.coeff 0 ≠ 0 →
    (∀ n : ℕ, (L^3)^2 ≤ n → F.coeff n = 0) → ∀ c : ZMod 2,
    let P := PowerSeries.mk (fun n : ℕ => (Fintype.card (Nat.Partition n) : ZMod 2))
    let T := (Ico (2*L^3-2) (24*(L^3)^2)).filter (fun n => (F*P).coeff n ≠ c)
    k * (2*L+1) ≤ T.card

/-- For each sufficiently long prefix, one choice of filter, bit and
scale satisfies a one-sided bound on signed cyclic autocorrelations.
Only pairs with ordinary distance above L are tested in aggregate. -/
def H2 : Prop :=
  ∀ k M : ℕ, ∃ N : ℕ, ∀ b ≥ N, ∃ L ≥ M, 24*(L^3)^2 ≤ b ∧
    ∃ F : PowerSeries (ZMod 2), F.coeff 0 ≠ 0 ∧
    (∀ n : ℕ, (L^3)^2 ≤ n → F.coeff n = 0) ∧ ∃ c : ZMod 2,
    let P := PowerSeries.mk (fun n : ℕ => (Fintype.card (Nat.Partition n) : ZMod 2))
    let T := (Ico (2*L^3-2) (24*(L^3)^2)).filter (fun n => (F*P).coeff n ≠ c)
    let s (n : ℕ) : ℤ := if Even (Nat.partitionNumber n) then 1 else -1
    (k : ℤ) * (∑ i ∈ T, ∑ j ∈ T with L < Nat.dist i j,
      ∑ n ∈ range b, s ((n+i)%b) * s ((n+j)%b)) ≤ (b : ℤ) * (T.card : ℤ)^2

theorem estimate145 (u b m a r z : ℤ) (_hu : 0 < u) (hb : 0 < b) (hm : 0 < m)
    (h1 : u^2 * a ≤ m) (h2 : u^2 * r ≤ b * m^2)
    (bound : (m*z)^2 ≤ b * (r + b*m*a)) : u * |z| < 2*b := by
  have sq : m^2 * (u * |z|)^2 ≤ 2 * b^2 * m^2 := by
    calc
      _ = u^2 * (m*z)^2 := by rw [mul_pow u, sq_abs]; ring
      _ ≤ u^2 * (b * (r + b*m*a)) :=
        mul_le_mul_of_nonneg_left bound (sq_nonneg _)
      _ = b * (u^2 * r) + (b^2*m) * (u^2 * a) := by ring
      _ ≤ b * (b*m^2) + (b^2*m) * m := add_le_add
        (mul_le_mul_of_nonneg_left h2 hb.le) (mul_le_mul_of_nonneg_left h1 (by positivity))
      _ = _ := by ring
  have hh : (u * |z|)^2 ≤ 2 * b^2 :=
    le_of_mul_le_mul_left (by rw [mul_comm (m^2) (2 * b^2)]; exact sq) (by positivity : 0 < m^2)
  nlinarith [sq_pos_of_pos hb]

theorem signed145 (b : ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    (∑ n ∈ range b, if Q n then (1:ℤ) else -1) =
      2 * ((({n : ℕ | Q n} ∩ Set.Iio b).ncard : ℕ) : ℤ) - 1 * (b:ℤ) := by
  have hset : {n : ℕ | Q n} ∩ Set.Iio b = ↑((range b).filter Q) := by
    ext x
    simp [and_comm]
  rw [hset, Set.ncard_coe_finset]
  calc
    _ = ∑ n ∈ range b, ((if Q n then (2:ℤ) else 0) - 1) := by
      exact sum_congr rfl fun n _ => by split <;> norm_num
    _ = _ := by rw [sum_sub_distrib, ← sum_filter]; simp [mul_comm]

theorem cyclic145 (b : ℕ) (hb : 0 < b) (s : ℕ → ℤ) (T : Finset ℕ) :
    ((T.card : ℤ) * (∑ n ∈ range b, s n))^2 ≤
      (b : ℤ) * ∑ i ∈ T, ∑ j ∈ T, ∑ n ∈ range b, s ((n+i)%b) * s ((n+j)%b) := by
  let : NeZero b := ⟨hb.ne'⟩
  have shift (i : ℕ) : ∑ n ∈ range b, s ((n+i)%b) = ∑ n ∈ range b, s n := by
    rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    simpa only [Equiv.coe_addRight, Fin.val_add, Nat.add_mod_mod] using
      Equiv.sum_comp (Equiv.addRight (⟨i%b, Nat.mod_lt i hb⟩ : Fin b)) (fun n : Fin b => s n.val)
  let F (n : ℕ) := ∑ i ∈ T, s ((n+i)%b)
  have total : ∑ n ∈ range b, F n = (T.card : ℤ) * ∑ n ∈ range b, s n := by
    unfold F
    rw [sum_comm]
    simp only [shift, sum_const, nsmul_eq_mul]
  have square : ∑ n ∈ range b, F n ^ 2 =
      ∑ i ∈ T, ∑ j ∈ T, ∑ n ∈ range b, s ((n+i)%b) * s ((n+j)%b) := by
    simp_rw [F, sq, sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have cs := sq_sum_le_card_mul_sum_sq (s := range b) (f := F)
  rwa [card_range, total, square] at cs

theorem distant145 (b L : ℕ) (s : ℕ → ℤ) (hs : ∀ n : ℕ, |s n| ≤ 1) (T : Finset ℕ) :
    (∑ i ∈ T, ∑ j ∈ T, ∑ n ∈ range b, s ((n+i)%b) * s ((n+j)%b)) ≤
      (∑ i ∈ T, ∑ j ∈ T with L < Nat.dist i j, ∑ n ∈ range b,
        s ((n+i)%b) * s ((n+j)%b)) + (b : ℤ) * T.card * (2*(L:ℤ)+1) := by
  let c (i j : ℕ) := ∑ n ∈ range b, s ((n+i)%b) * s ((n+j)%b)
  have hc (i j : ℕ) : c i j ≤ (b : ℤ) := by
    calc
      _ ≤ ∑ _n ∈ range b, (1 : ℤ) := by
        apply sum_le_sum
        intro n _
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_one₀ (hs _) (abs_nonneg _) (hs _)
      _ = _ := by simp
  have near (i : ℕ) : (∑ j ∈ T with ¬ L < Nat.dist i j, c i j) ≤ b * (2*(L:ℤ)+1) := by
    let U := T.filter (fun j => ¬ L < Nat.dist i j)
    have sub : U ⊆ Icc (i-L) (i+L) := by
      intro j hj
      have hh := (mem_filter.mp hj).2
      unfold Nat.dist at hh
      rw [mem_Icc]
      omega
    have card : (U.card : ℤ) ≤ 2*(L:ℤ)+1 := by
      have h := card_le_card sub
      rw [Nat.card_Icc] at h
      omega
    calc
      _ ≤ ∑ _j ∈ U, (b : ℤ) := sum_le_sum fun j _ => hc i j
      _ = (b : ℤ) * U.card := by simp [mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left card (by positivity)
  calc
    _ ≤ ∑ i ∈ T, ((∑ j ∈ T with L < Nat.dist i j, c i j) + b * (2*(L:ℤ)+1)) := by
      apply sum_le_sum
      intro i _
      change (∑ j ∈ T, c i j) ≤ _
      rw [← sum_filter_add_sum_filter_not T (fun j => L < Nat.dist i j) (c i)]
      exact add_le_add le_rfl (near i)
    _ = _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      congr 1
      ring

theorem balanced145 (h1 : H1) (h2 : H2) (k : ℕ) :
    ∃ N : ℕ, ∀ b ≥ N, ((k : ℤ) + 1) *
      |∑ n ∈ range b, if Even (Nat.partitionNumber n) then (1:ℤ) else -1| < 2 * (b:ℤ) := by
  obtain ⟨M, hM⟩ := h1 ((k+1)^2)
  obtain ⟨N, hN⟩ := h2 ((k+1)^2) M
  refine ⟨N+1, ?_⟩
  intro b hb
  obtain ⟨L, hL, _, F, h0, hf, c, far⟩ := hN b (by omega)
  let P := PowerSeries.mk (fun n : ℕ => (Fintype.card (Nat.Partition n) : ZMod 2))
  let T := (Ico (2*L^3-2) (24*(L^3)^2)).filter (fun n => (F*P).coeff n ≠ c)
  let s (n : ℕ) : ℤ := if Even (Nat.partitionNumber n) then 1 else -1
  have size : (k+1)^2 * (2*L+1) ≤ T.card := hM L hL F h0 hf c
  have pos : 0 < T.card := lt_of_lt_of_le (by positivity) size
  have hb' : 0 < b := by omega
  have hs : ∀ n : ℕ, |s n| ≤ 1 := fun n => by unfold s; split <;> norm_num
  have cs := (cyclic145 b hb' s T).trans
    (mul_le_mul_of_nonneg_left (distant145 b L s hs T) (by positivity))
  dsimp only at far
  push_cast at far
  exact estimate145 _ _ _ _ _ _ (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast size) far cs

theorem main : H1 → H2 → OMA.R_PartitionParity_parkin_shanks_R2.H2 := by
  intro h1 h2
  constructor
  · intro k
    obtain ⟨N, hN⟩ := balanced145 h1 h2 k
    refine ⟨N, fun b hb => ?_⟩
    rw [← signed145 b (fun n => Even (Nat.partitionNumber n))]
    exact hN b hb
  · intro k
    obtain ⟨N, hN⟩ := balanced145 h1 h2 k
    refine ⟨N, fun b hb => ?_⟩
    have comp : (∑ n ∈ range b, if Odd (Nat.partitionNumber n) then (1:ℤ) else -1) =
        -(∑ n ∈ range b, if Even (Nat.partitionNumber n) then (1:ℤ) else -1) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro n _
      by_cases he : Even (Nat.partitionNumber n) <;> simp [← Nat.not_even_iff_odd, he]
    rw [← signed145 b (fun n => Odd (Nat.partitionNumber n)), comp, abs_neg]
    exact hN b hb

end OMA.R_PartitionParity_parkin_shanks_R2_H2_R2
