import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R2_H3_R1

/-
There are no odd abundant numbers in (10000, 10300], so the hypothesis holds vacuously.
-/

private def divSumFast (n : ℕ) : ℕ :=
  let rec go (d s : ℕ) : ℕ → ℕ
    | 0 => s
    | fuel + 1 =>
      if d * d > n then s
      else if n % d == 0 then
        let q := n / d
        go (d + 1) (s + d + if d * d == n then 0 else q) fuel
      else go (d + 1) s fuel
  go 1 0 105

private lemma divSumFast_go_eq (n : ℕ) :
    ∀ fuel d s, d ≥ 1 → n < (d + fuel) * (d + fuel) →
      divSumFast.go n d s fuel =
        s + ((Finset.Icc d (d + fuel - 1)).filter (fun k => k * k ≤ n ∧ k ∣ n)).sum
          (fun k => k + if k * k = n then 0 else n / k) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d s hd _
    have hempty : Finset.Icc d (d + 0 - 1) = ∅ := by
      ext k; simp; omega
    rw [hempty]; simp [divSumFast.go]
  | succ fuel ih =>
    intro d s hd hbound
    rw [divSumFast.go]
    by_cases hgt : d * d > n
    · simp only [hgt, ↓reduceIte]
      symm
      have hempty : (Finset.Icc d (d + (fuel + 1) - 1)).filter (fun k => k * k ≤ n ∧ k ∣ n) = ∅ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
        intro hk hle _
        have : d * d ≤ k * k := Nat.mul_le_mul hk.1 hk.1
        omega
      rw [hempty, Finset.sum_empty, Nat.add_zero]
    · simp only [hgt, ↓reduceIte]
      have hle : d * d ≤ n := Nat.le_of_not_lt hgt
      have hIcc : Finset.Icc d (d + (fuel + 1) - 1) = insert d (Finset.Icc (d + 1) (d + 1 + fuel - 1)) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hbound' : n < (d + 1 + fuel) * (d + 1 + fuel) := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hbound
      by_cases hdvd : n % d = 0
      · have hdvd' : d ∣ n := Nat.dvd_of_mod_eq_zero hdvd
        simp only [beq_iff_eq, hdvd, ↓reduceIte]
        rw [ih (d + 1) _ (by omega) hbound', hIcc, Finset.filter_insert]
        simp only [hle, hdvd', and_self, ↓reduceIte]
        rw [Finset.sum_insert (by simp)]
        omega
      · have hdvd' : ¬ d ∣ n := fun h => hdvd (Nat.mod_eq_zero_of_dvd h)
        simp only [beq_iff_eq, hdvd, ↓reduceIte]
        rw [ih (d + 1) _ (by omega) hbound', hIcc, Finset.filter_insert]
        simp only [hle, hdvd', and_false, ↓reduceIte]

private lemma sum_divisors_eq_divSumFast (n : ℕ) (hn1 : 1 ≤ n) (hn2 : n ≤ 10300) :
    ∑ d ∈ n.divisors, d = divSumFast n := by
  have hbound : n < (1 + 105) * (1 + 105) := by omega
  rw [divSumFast, divSumFast_go_eq n 105 1 0 (by omega) hbound, Nat.zero_add]
  set S := (Finset.Icc 1 (1 + 105 - 1)).filter (fun k => k * k ≤ n ∧ k ∣ n)
  have hpart : n.divisors = S ∪ (S.filter (fun k => k * k ≠ n)).image (fun k => n / k) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_Icc, S]
    constructor
    · rintro ⟨hd, hne⟩
      have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (by omega)
      by_cases hsq : d * d ≤ n
      · left
        refine ⟨⟨hdpos, ?_⟩, hsq, hd⟩
        nlinarith
      · right
        have hlt : n / d < d := (Nat.div_lt_iff_lt_mul hdpos).2 (by omega)
        have hsq' : (n / d) * (n / d) ≤ n :=
          le_trans (Nat.mul_le_mul_left (n / d) (le_of_lt hlt)) (Nat.div_mul_le_self n d)
        refine ⟨n / d, ⟨⟨⟨?_, ?_⟩, hsq', Nat.div_dvd_of_dvd hd⟩, ?_⟩, Nat.div_div_self hd hne⟩
        · exact Nat.div_pos (Nat.le_of_dvd (by omega) hd) hdpos
        · nlinarith
        · intro heq
          have hmul : (n / d) * d = n := Nat.div_mul_cancel hd
          have hlt2 : (n / d) * (n / d) < (n / d) * d :=
            Nat.mul_lt_mul_of_pos_left hlt (Nat.div_pos (Nat.le_of_dvd (by omega) hd) hdpos)
          omega
    · rintro (⟨_, _, hd⟩ | ⟨k, ⟨⟨⟨hk1, _⟩, _, hkd⟩, _⟩, rfl⟩)
      · exact ⟨hd, by omega⟩
      · exact ⟨Nat.div_dvd_of_dvd hkd, by omega⟩
  have hdisj : Disjoint S ((S.filter (fun k => k * k ≠ n)).image (fun k => n / k)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, S] at hx1 hx2
    rcases hx2 with ⟨k, ⟨⟨⟨hk1, _⟩, hksq, hkd⟩, hkneq⟩, rfl⟩
    have hmul : (n / k) * k = n := Nat.div_mul_cancel hkd
    have hlt : k < n / k := by
      by_contra hle
      have hle : n / k ≤ k := Nat.le_of_not_lt hle
      have : (n / k) * k ≤ k * k := Nat.mul_le_mul_right k hle
      omega
    have : k * k < (n / k) * (n / k) := Nat.mul_lt_mul'' hlt hlt
    have : (n / k) * k < (n / k) * (n / k) := Nat.mul_lt_mul_of_pos_left hlt (by omega)
    omega
  have hinj : Set.InjOn (fun k => n / k) (S.filter (fun k => k * k ≠ n) : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, S] at ha hb
    have hma : (n / a) * a = n := Nat.div_mul_cancel ha.1.2.2
    have hmb : (n / b) * b = n := Nat.div_mul_cancel hb.1.2.2
    have hpos : 0 < n / a := Nat.div_pos (Nat.le_of_dvd (by omega) ha.1.2.2) ha.1.1.1
    rw [hab] at hma
    exact Nat.eq_of_mul_eq_mul_left (by omega) (hma.trans hmb.symm)
  rw [hpart, Finset.sum_union hdisj, Finset.sum_image hinj]
  have hsum :
      (∑ k ∈ S, (k + if k * k = n then 0 else n / k)) =
        (∑ k ∈ S, k) + ∑ k ∈ S, (if k * k = n then 0 else n / k) := Finset.sum_add_distrib
  rw [hsum]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  by_cases h : k * k = n <;> simp [h]

private def allNotAbundant : Bool :=
  (List.range 150).all fun i =>
    let n := 10001 + 2 * i
    decide (divSumFast n ≤ 2 * n)

private lemma allNotAbundant_true : allNotAbundant = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R2_H3_R1.H1 := by
  intro n hgt hle _ hodd hab
  rcases hodd with ⟨k, rfl⟩
  have hk_lo : 5000 ≤ k := by omega
  have hk_hi : k ≤ 5149 := by omega
  have hi : k - 5000 < 150 := by omega
  have hcheck := List.all_eq_true.1 allNotAbundant_true (k - 5000) (List.mem_range.2 hi)
  have hle2 : divSumFast (2 * k + 1) ≤ 2 * (2 * k + 1) := by
    have heq : 10001 + 2 * (k - 5000) = 2 * k + 1 := by omega
    simpa [heq] using hcheck
  have hsum := sum_divisors_eq_divSumFast (2 * k + 1) (by omega) hle
  have hsplit : ∑ d ∈ (2 * k + 1).divisors, d = (∑ d ∈ (2 * k + 1).properDivisors, d) + (2 * k + 1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have hab' : 2 * k + 1 < ∑ d ∈ (2 * k + 1).properDivisors, d := hab
  omega
