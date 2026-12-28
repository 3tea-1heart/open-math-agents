import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! If two classes are partial, move to an endpoint of their fixed-total quota interval. -/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro n T m A
  let fit (k : Fin 4 → ℕ) := (∀ i, k i ≤ m i) ∧ n ≤ 2 * (∑ i, k i) + 1
  let cost (k : Fin 4 → ℕ) := ∑ i, ∑ j, A i j *
    ∏ t, if i = t ∨ j = t then k t else max 1 (m t)
  change (∀ k, fit k → T ≤ cost k) ↔ _
  constructor
  · intro full k hk _
    exact full k hk
  intro boundary k
  let partials (q : Fin 4 → ℕ) := Finset.univ.filter fun t => 0 < q t ∧ q t < m t
  suffices ∀ d (q : Fin 4 → ℕ), (partials q).card = d → fit q → T ≤ cost q by
    exact this _ k rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro q hcard hq
    by_cases hb : ∀ i j, (0 < q i ∧ q i < m i) → (0 < q j ∧ q j < m j) → i = j
    · exact boundary q hq hb
    push Not at hb
    obtain ⟨i, j, hi, hj, hij⟩ := hb
    have hji : j ≠ i := Ne.symm hij
    -- The endpoints keep the combined quota fixed and saturate one class.
    let lo := min (q i) (m j - q j)
    let hi' := min (m i - q i) (q j)
    have hlq : lo ≤ q i := min_le_left ..
    have hlm : lo ≤ m j - q j := min_le_right ..
    have hrq : hi' ≤ q j := min_le_right ..
    have hrm : hi' ≤ m i - q i := min_le_left ..
    have hlo : 0 < lo := lt_min hi.1 (by omega)
    have hhi : 0 < hi' := lt_min (by omega) hj.1
    let L (t : Fin 4) := if t = i then q i - lo else if t = j then q j + lo else q t
    let R (t : Fin 4) := if t = i then q i + hi' else if t = j then q j - hi' else q t
    have hLi : L i = q i - lo := by simp [L]
    have hLj : L j = q j + lo := by simp [L, hji]
    have hRi : R i = q i + hi' := by simp [R]
    have hRj : R j = q j - hi' := by simp [R, hji]
    have hfit (p : Fin 4 → ℕ) (hpi : p i ≤ m i) (hpj : p j ≤ m j)
        (hpij : p i + p j = q i + q j)
        (hp : ∀ t, t ≠ i → t ≠ j → p t = q t) : fit p := by
      refine ⟨?_, ?_⟩
      · intro t
        by_cases hti : t = i
        · simpa [hti] using hpi
        by_cases htj : t = j
        · simpa [htj] using hpj
        rw [hp t hti htj]
        exact hq.1 t
      have hsum (f : Fin 4 → ℕ) : (∑ t, f t) =
          (∑ t ∈ (Finset.univ.erase i).erase j, f t) + f j + f i := by
        rw [Finset.sum_erase_add _ f (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩),
          Finset.sum_erase_add _ f (Finset.mem_univ _)]
      have hrest : (∑ t ∈ (Finset.univ.erase i).erase j, p t) =
          (∑ t ∈ (Finset.univ.erase i).erase j, q t) := by
        apply Finset.sum_congr rfl
        intro t ht
        exact hp t (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1 (Finset.mem_erase.mp ht).1
      have hs : (∑ t, p t) = ∑ t, q t := by
        rw [hsum p, hsum q, hrest]
        omega
      rw [hs]
      exact hq.2
    have Lfit : fit L := hfit L (by rw [hLi]; omega) (by rw [hLj]; omega)
      (by rw [hLi, hLj]; omega) (fun t hti htj => by simp [L, hti, htj])
    have Rfit : fit R := hfit R (by rw [hRi]; omega) (by rw [hRj]; omega)
      (by rw [hRi, hRj]; omega) (fun t hti htj => by simp [R, hti, htj])
    have smaller (p : Fin 4 → ℕ) (he : ∀ t, t ≠ i → t ≠ j → p t = q t)
        (hs : ∃ t ∈ partials q, t ∉ partials p) : (partials p).card < d := by
      rw [← hcard]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro t ht
        by_cases hti : t = i
        · simpa [partials, hti] using hi
        by_cases htj : t = j
        · simpa [partials, htj] using hj
        simpa [partials, he t hti htj] using ht
      · obtain ⟨t, ht, hn⟩ := hs
        exact fun h => hn (h.symm ▸ ht)
    have Lsmall : (partials L).card < d := by
      apply smaller L (fun t hti htj => by simp [L, hti, htj])
      rcases le_total (q i) (m j - q j) with h | h
      · refine ⟨i, by simpa [partials] using hi, ?_⟩
        simp [partials, hLi, lo, min_eq_left h]
      · refine ⟨j, by simpa [partials] using hj, ?_⟩
        have he : L j = m j := by rw [hLj, show lo = m j - q j from min_eq_right h]; omega
        simp [partials, he]
    have Rsmall : (partials R).card < d := by
      apply smaller R (fun t hti htj => by simp [R, hti, htj])
      rcases le_total (m i - q i) (q j) with h | h
      · refine ⟨i, by simpa [partials] using hi, ?_⟩
        have he : R i = m i := by rw [hRi, show hi' = m i - q i from min_eq_left h]; omega
        simp [partials, he]
      · refine ⟨j, by simpa [partials] using hj, ?_⟩
        simp [partials, hRj, hi', min_eq_right h]
    have hL := ih _ Lsmall L rfl Lfit
    have hR := ih _ Rsmall R rfl Rfit
    have hlinear (a : Fin 4) : hi' * L a + lo * R a = (hi' + lo) * q a := by
      by_cases hai : a = i
      · subst a
        rw [hLi, hRi]
        zify [hlq]
        ring
      by_cases haj : a = j
      · subst a
        rw [hLj, hRj]
        zify [hrq]
        ring
      simp only [L, R, if_neg hai, if_neg haj, Nat.add_mul]
    -- The edge between the two moving classes contributes a concave term.
    have cross :
        hi' * (L i * L j) + lo * (R i * R j) ≤ (hi' + lo) * (q i * q j) := by
      rw [hLi, hLj, hRi, hRj]
      zify [hlq, hrq]
      have hpos : 0 ≤ (hi' : ℤ) * lo * ((hi' : ℤ) + lo) := by positivity
      nlinarith only [hpos]
    have fixedRight (a b : Fin 4) (hbi : b ≠ i) (hbj : b ≠ j) :
        hi' * (L a * L b) + lo * (R a * R b) = (hi' + lo) * (q a * q b) := by
      have hl : L b = q b := by simp only [L, if_neg hbi, if_neg hbj]
      have hr : R b = q b := by simp only [R, if_neg hbi, if_neg hbj]
      rw [hl, hr]
      calc
        _ = (hi' * L a + lo * R a) * q b := by ring
        _ = _ := by rw [hlinear]; ring
    have hpair (a b : Fin 4) (hab : a ≠ b) :
        hi' * (L a * L b) + lo * (R a * R b) ≤ (hi' + lo) * (q a * q b) := by
      by_cases hbi : b = i
      · subst b
        by_cases haj : a = j
        · subst a
          simpa only [Nat.mul_comm (L i) (L j), Nat.mul_comm (R i) (R j),
            Nat.mul_comm (q i) (q j)] using cross
        rw [Nat.mul_comm (L a) (L i), Nat.mul_comm (R a) (R i), Nat.mul_comm (q a) (q i)]
        exact (fixedRight i a hab haj).le
      by_cases hbj : b = j
      · subst b
        by_cases hai : a = i
        · simpa only [hai] using cross
        rw [Nat.mul_comm (L a) (L j), Nat.mul_comm (R a) (R j), Nat.mul_comm (q a) (q j)]
        exact (fixedRight j a hai hab).le
      exact (fixedRight a b hbi hbj).le
    let P (k : Fin 4 → ℕ) (a b : Fin 4) := ∏ t, if a = t ∨ b = t then k t else max 1 (m t)
    have hproduct (a b : Fin 4) :
        hi' * P L a b + lo * P R a b ≤ (hi' + lo) * P q a b := by
      by_cases hab : a = b
      · subst b
        have he (k : Fin 4 → ℕ) : P k a a =
            k a * ∏ t ∈ Finset.univ.erase a, max 1 (m t) := by
          change (∏ t, if a = t ∨ a = t then k t else max 1 (m t)) = _
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
          simp only [or_self]
          congr 1
          apply Finset.prod_congr rfl
          intro t ht
          simp [Ne.symm (Finset.mem_erase.mp ht).1]
        simp only [he, ← Nat.mul_assoc, ← Nat.add_mul, hlinear, le_refl]
      · have he (k : Fin 4 → ℕ) : P k a b =
            (k a * k b) * ∏ t ∈ (Finset.univ.erase a).erase b, max 1 (m t) := by
          change (∏ t, if a = t ∨ b = t then k t else max 1 (m t)) = _
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩)]
          simp only [true_or, or_true]
          rw [← Nat.mul_assoc]
          congr 1
          apply Finset.prod_congr rfl
          intro t ht
          have htb := (Finset.mem_erase.mp ht).1
          have hta := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
          simp [Ne.symm hta, Ne.symm htb]
        simp only [he, ← Nat.mul_assoc, ← Nat.add_mul]
        simpa only [← Nat.mul_assoc] using Nat.mul_le_mul_right
          (∏ t ∈ (Finset.univ.erase a).erase b, max 1 (m t)) (hpair a b hab)
    have hcost : hi' * cost L + lo * cost R ≤ (hi' + lo) * cost q := by
      simp only [cost, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      change hi' * (A a b * P L a b) + lo * (A a b * P R a b) ≤
        (hi' + lo) * (A a b * P q a b)
      calc
        _ = A a b * (hi' * P L a b + lo * P R a b) := by ring
        _ ≤ A a b * ((hi' + lo) * P q a b) := Nat.mul_le_mul_left _ (hproduct a b)
        _ = _ := by ring
    have hle : (hi' + lo) * T ≤ (hi' + lo) * cost q := by
      rw [Nat.add_mul]
      exact (Nat.add_le_add (Nat.mul_le_mul_left hi' hL) (Nat.mul_le_mul_left lo hR)).trans hcost
    exact Nat.le_of_mul_le_mul_left hle (by omega)
