import OMAReductions.R_mo_338748_R1

namespace OMA.Proof_mo_338748_R1_H1

open Finset OMA.S_mo_338748

private lemma inv_lt {p : ℕ} (hp : p.Prime) (i : ℕ) : inv p i < p := by
  have : Fact p.Prime := ⟨hp⟩
  exact ZMod.val_lt ((i : ZMod p)⁻¹)

private lemma inv_zero {p : ℕ} (hp : p.Prime) : inv p 0 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  unfold inv
  simp

private lemma inv_inv_of_lt {p : ℕ} (hp : p.Prime) {i : ℕ} (hi : i < p) :
    inv p (inv p i) = i := by
  have : Fact p.Prime := ⟨hp⟩
  unfold inv
  rw [ZMod.natCast_zmod_val, inv_inv, ZMod.val_natCast_of_lt hi]

private lemma inv_eq_zero_iff {p : ℕ} (hp : p.Prime) {i : ℕ} (hi : i < p) :
    inv p i = 0 ↔ i = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro h
    have h2 := inv_inv_of_lt hp hi
    rw [h, inv_zero hp] at h2
    exact h2.symm
  · rintro rfl; exact inv_zero hp

private lemma inv_fix_iff {p : ℕ} (hp : p.Prime) (h5 : 5 < p) {i : ℕ} (hi : i < p) :
    inv p i = i ↔ i = 0 ∨ i = 1 ∨ i = p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro h
    by_cases h0 : i = 0
    · exact Or.inl h0
    · right
      have hcast : ((i : ZMod p)⁻¹) = (i : ZMod p) := by
        have h1 := congrArg (fun n : ℕ => (n : ZMod p)) h
        simpa [inv, ZMod.natCast_zmod_val] using h1
      have hne : (i : ZMod p) ≠ 0 := by
        intro hz
        have hdvd : p ∣ i := (ZMod.natCast_eq_zero_iff i p).mp hz
        have : i = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hi
        exact h0 this
      have hsq : (i : ZMod p) ^ 2 = 1 := by
        calc (i : ZMod p) ^ 2 = (i : ZMod p) * (i : ZMod p) := sq _
          _ = (i : ZMod p)⁻¹ * (i : ZMod p) := by rw [hcast]
          _ = 1 := inv_mul_cancel₀ hne
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · left
        have hv := congrArg ZMod.val h1
        rw [ZMod.val_natCast_of_lt hi, ZMod.val_one] at hv
        exact hv
      · right
        have hpm1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one, ZMod.natCast_self, zero_sub]
        rw [← hpm1] at hm1
        have hv := congrArg ZMod.val hm1
        rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt (by omega)] at hv
        exact hv
  · rintro (rfl | rfl | rfl)
    · exact inv_zero hp
    · unfold inv
      rw [Nat.cast_one, inv_one, ZMod.val_one]
    · unfold inv
      have hpm1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one, ZMod.natCast_self, zero_sub]
      rw [hpm1, inv_neg, inv_one, ← hpm1, ZMod.val_natCast_of_lt (by omega)]

private lemma inv_inj_of_lt {p : ℕ} (hp : p.Prime) {i j : ℕ} (hi : i < p) (hj : j < p)
    (h : inv p i = inv p j) : i = j := by
  have h1 := congrArg (inv p) h
  rwa [inv_inv_of_lt hp hi, inv_inv_of_lt hp hj] at h1

private theorem main_H1 : OMA.R_mo_338748_R1.H1 := by
  intro p hp h5
  let u := inv p
  let s := range p
  let P : Finset (ℕ × ℕ) := (s ×ˢ s).filter fun ij => ij.1 < ij.2
  have hu_lt : ∀ i, u i < p := inv_lt hp
  have hu_inv : ∀ {i}, i < p → u (u i) = i := fun hi => inv_inv_of_lt hp hi
  have hu_zero : u 0 = 0 := inv_zero hp
  have hu_one : u 1 = 1 := (inv_fix_iff hp h5 (by omega)).mpr (Or.inr (Or.inl rfl))
  have hu_pm1 : u (p - 1) = p - 1 := (inv_fix_iff hp h5 (by omega)).mpr (Or.inr (Or.inr rfl))
  have hRHS : ∑ i ∈ s, |(i : ℤ) - u i| =
      ∑ ij ∈ P, ((if ij.2 ≤ u ij.1 then (1 : ℤ) else 0) +
        (if u ij.2 ≤ ij.1 then (1 : ℤ) else 0)) := by
    rw [Finset.sum_add_distrib]
    have h1 : (∑ ij ∈ P, if ij.2 ≤ u ij.1 then (1 : ℤ) else 0) =
        ∑ i ∈ s, if i < u i then (u i : ℤ) - i else 0 := by
      have hfilt : P = (s ×ˢ s).filter fun ij => ij.1 < ij.2 := rfl
      rw [hfilt, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_lt : i < p := mem_range.mp hi
      have hui_lt : u i < p := hu_lt i
      have hsum : (∑ j ∈ s, if i < j then (if j ≤ u i then (1 : ℤ) else 0) else 0) =
          ((s.filter fun j => i < j ∧ j ≤ u i).card : ℤ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hlt : i < j <;> by_cases hle : j ≤ u i <;> simp [hlt, hle]
      rw [hsum]
      have hset : (s.filter fun j => i < j ∧ j ≤ u i) = Finset.Ioc i (u i) := by
        ext j
        simp only [s, mem_filter, mem_range, mem_Ioc]
        omega
      rw [hset, Nat.card_Ioc]
      split_ifs with hlt
      · omega
      · have : u i - i = 0 := by omega
        rw [this]; simp
    have h2 : (∑ ij ∈ P, if u ij.2 ≤ ij.1 then (1 : ℤ) else 0) =
        ∑ j ∈ s, if u j < j then (j : ℤ) - u j else 0 := by
      have hfilt : P = (s ×ˢ s).filter fun ij => ij.1 < ij.2 := rfl
      rw [hfilt, Finset.sum_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < p := mem_range.mp hj
      have huj_lt : u j < p := hu_lt j
      have hsum : (∑ i ∈ s, if i < j then (if u j ≤ i then (1 : ℤ) else 0) else 0) =
          ((s.filter fun i => u j ≤ i ∧ i < j).card : ℤ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hlt : i < j <;> by_cases hle : u j ≤ i <;> simp [hlt, hle]
      rw [hsum]
      have hset : (s.filter fun i => u j ≤ i ∧ i < j) = Finset.Ico (u j) j := by
        ext i
        simp only [s, mem_filter, mem_range, mem_Ico]
        omega
      rw [hset, Nat.card_Ico]
      split_ifs with hlt
      · omega
      · have : j - u j = 0 := by omega
        rw [this]; simp
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hlt : i < u i
    · have hngt : ¬ u i < i := by omega
      simp only [hlt, hngt, ↓reduceIte, add_zero]
      rw [abs_of_neg (by omega)]; omega
    · by_cases hgt : u i < i
      · simp only [hlt, hgt, ↓reduceIte, zero_add]
        rw [abs_of_pos (by omega)]
      · have heq : (i : ℤ) = (u i : ℤ) := by omega
        simp only [hlt, hgt, ↓reduceIte, add_zero]
        rw [sub_eq_zero.mpr heq, abs_zero]
  have hcr : (cr p : ℤ) = ∑ ij ∈ P,
      if (ij.2 ≤ u ij.1 ∧ u ij.1 < u ij.2) ∨ (u ij.1 < u ij.2 ∧ u ij.2 < ij.1)
      then (1 : ℤ) else 0 := by
    unfold cr
    have hset : ((Finset.Icc 1 (p - 1) ×ˢ Finset.Icc 1 (p - 1)).filter fun ij =>
        ij.1 < ij.2 ∧ ((ij.2 ≤ u ij.1 ∧ u ij.1 < u ij.2) ∨
          (u ij.1 < u ij.2 ∧ u ij.2 < ij.1))) =
        P.filter fun ij => (ij.2 ≤ u ij.1 ∧ u ij.1 < u ij.2) ∨
          (u ij.1 < u ij.2 ∧ u ij.2 < ij.1) := by
      ext ⟨i, j⟩
      simp only [P, s, mem_filter, mem_product, mem_Icc, mem_range]
      constructor
      · rintro ⟨⟨⟨hi1, hip⟩, ⟨hj1, hjp⟩⟩, hlt, hcond⟩
        exact ⟨⟨⟨by omega, by omega⟩, hlt⟩, hcond⟩
      · rintro ⟨⟨⟨hi, hj⟩, hlt⟩, hcond⟩
        have hi0 : i ≠ 0 := by
          rintro rfl
          rcases hcond with ⟨h1, _⟩ | ⟨_, h2⟩
          · rw [hu_zero] at h1; omega
          · omega
        exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hlt, hcond⟩
    change ((_ : Finset (ℕ × ℕ)).card : ℤ) = _
    rw [hset, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun ij _ => ?_
    split_ifs <;> simp
  have hT : (((p - 3) / 2 : ℕ) : ℤ) = ∑ ij ∈ P, if u ij.1 = ij.2 then (1 : ℤ) else 0 := by
    have hcard : (P.filter fun ij => u ij.1 = ij.2).card = (p - 3) / 2 := by
      let S1 := (Finset.Icc 2 (p - 2)).filter fun i => i < u i
      let S2 := (Finset.Icc 2 (p - 2)).filter fun i => u i < i
      have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun i hi1 hi2 => by
        have h1 := (mem_filter.mp hi1).2
        have h2 := (mem_filter.mp hi2).2
        omega
      have hunion : S1 ∪ S2 = Finset.Icc 2 (p - 2) := by
        ext i
        simp only [S1, S2, mem_union, mem_filter, mem_Icc]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hi
          have hne : u i ≠ i := by
            intro hfix
            rcases (inv_fix_iff hp h5 (by omega)).mp hfix with rfl | rfl | rfl <;> omega
          by_cases hlt : i < u i
          · exact Or.inl ⟨hi, hlt⟩
          · exact Or.inr ⟨hi, by omega⟩
      have hcard_eq : S1.card = S2.card := by
        refine Finset.card_bij (fun i _ => u i) ?_ ?_ ?_
        · intro i hi
          obtain ⟨hIcc, hlt⟩ := mem_filter.mp hi
          have hi_lt : i < p := by rw [mem_Icc] at hIcc; omega
          have hui_lt : u i < p := hu_lt i
          have hui_ne : u i ≠ 0 ∧ u i ≠ 1 ∧ u i ≠ p - 1 := by
            refine ⟨?_, ?_, ?_⟩
            · intro h; have := (inv_eq_zero_iff hp hi_lt).mp h; rw [mem_Icc] at hIcc; omega
            · intro h
              have h1 := congrArg u h
              rw [hu_inv hi_lt, hu_one] at h1
              rw [mem_Icc] at hIcc; omega
            · intro h
              have h1 := congrArg u h
              rw [hu_inv hi_lt, hu_pm1] at h1
              rw [mem_Icc] at hIcc; omega
          rw [mem_filter, mem_Icc]
          exact ⟨⟨by omega, by omega⟩, by rw [hu_inv hi_lt]; exact hlt⟩
        · intro i₁ hi₁ i₂ hi₂ heq
          have h1 : i₁ < p := by have := (mem_filter.mp hi₁).1; rw [mem_Icc] at this; omega
          have h2 : i₂ < p := by have := (mem_filter.mp hi₂).1; rw [mem_Icc] at this; omega
          exact inv_inj_of_lt hp h1 h2 heq
        · intro j hj
          obtain ⟨hIcc, hlt⟩ := mem_filter.mp hj
          have hj_lt : j < p := by rw [mem_Icc] at hIcc; omega
          have huj_lt : u j < p := hu_lt j
          have huj_ne : u j ≠ 0 ∧ u j ≠ 1 ∧ u j ≠ p - 1 := by
            refine ⟨?_, ?_, ?_⟩
            · intro h; have := (inv_eq_zero_iff hp hj_lt).mp h; rw [mem_Icc] at hIcc; omega
            · intro h
              have h1 := congrArg u h
              rw [hu_inv hj_lt, hu_one] at h1
              rw [mem_Icc] at hIcc; omega
            · intro h
              have h1 := congrArg u h
              rw [hu_inv hj_lt, hu_pm1] at h1
              rw [mem_Icc] at hIcc; omega
          refine ⟨u j, ?_, hu_inv hj_lt⟩
          rw [mem_filter, mem_Icc]
          exact ⟨⟨by omega, by omega⟩, by rw [hu_inv hj_lt]; exact hlt⟩
      have hS1_card : S1.card = (p - 3) / 2 := by
        have htot := congrArg Finset.card hunion
        rw [Finset.card_union_of_disjoint hdisj, hcard_eq, Nat.card_Icc] at htot
        omega
      rw [← hS1_card]
      refine Finset.card_bij (fun ij _ => ij.1) ?_ ?_ ?_
      · intro ⟨i, j⟩ hij
        simp only [P, s, mem_filter, mem_product, mem_range] at hij
        obtain ⟨⟨⟨hi, hj⟩, hlt⟩, heq⟩ := hij
        have hi_ne : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ p - 1 := by
          refine ⟨?_, ?_, ?_⟩
          · rintro rfl; rw [hu_zero] at heq; omega
          · rintro rfl; rw [hu_one] at heq; omega
          · rintro rfl; omega
        rw [mem_filter, mem_Icc]
        exact ⟨⟨by omega, by omega⟩, by rw [heq]; exact hlt⟩
      · intro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 heq
        simp only [mem_filter] at h1 h2
        dsimp only at heq
        ext
        · exact heq
        · rw [← h1.2, ← h2.2, heq]
      · intro i hi
        obtain ⟨hIcc, hlt⟩ := mem_filter.mp hi
        have hi_lt : i < p := by rw [mem_Icc] at hIcc; omega
        refine ⟨(i, u i), ?_, rfl⟩
        simp only [P, s, mem_filter, mem_product, mem_range]
        exact ⟨⟨⟨hi_lt, hu_lt i⟩, hlt⟩, trivial⟩
    rw [← hcard, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun ij _ => ?_
    split_ifs <;> simp
  have hInv : (∑ i ∈ s, ∑ j ∈ s, if i < j ∧ u j < u i then (1 : ℤ) else 0) =
      ∑ ij ∈ P.filter fun ij => u ij.2 < u ij.1, (1 : ℤ) := by
    rw [Finset.sum_filter]
    have hfilt : P = (s ×ˢ s).filter fun ij => ij.1 < ij.2 := rfl
    rw [hfilt, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : i < j <;> by_cases h2 : u j < u i <;> simp [h1, h2]
  have hpair : ∑ ij ∈ P.filter fun ij => u ij.2 < u ij.1,
        ((if ij.2 ≤ u ij.1 then (1 : ℤ) else 0) + (if u ij.2 < ij.1 then (1 : ℤ) else 0)) =
      ∑ ij ∈ P.filter fun ij => u ij.2 < u ij.1, (1 : ℤ) := by
    let Inv := P.filter fun ij => u ij.2 < u ij.1
    let f : ℕ × ℕ → ℤ := fun ij =>
      (if ij.2 ≤ u ij.1 then (1 : ℤ) else 0) + (if u ij.2 < ij.1 then (1 : ℤ) else 0)
    have hmaps : ∀ ij ∈ Inv, (u ij.2, u ij.1) ∈ Inv := by
      intro ⟨i, j⟩ hij
      simp only [Inv, P, s, mem_filter, mem_product, mem_range] at hij ⊢
      obtain ⟨⟨⟨hi, hj⟩, hlt⟩, hinv⟩ := hij
      exact ⟨⟨⟨hu_lt j, hu_lt i⟩, hinv⟩, by rw [hu_inv hi, hu_inv hj]; exact hlt⟩
    have htwice : ∀ ij ∈ Inv, (u (u ij.1), u (u ij.2)) = ij := by
      intro ⟨i, j⟩ hij
      simp only [Inv, P, s, mem_filter, mem_product, mem_range] at hij
      ext
      · exact hu_inv hij.1.1.1
      · exact hu_inv hij.1.1.2
    have hsym : ∑ ij ∈ Inv, f ij = ∑ ij ∈ Inv, f (u ij.2, u ij.1) :=
      Finset.sum_bij' (fun ij _ => (u ij.2, u ij.1)) (fun ij _ => (u ij.2, u ij.1))
        hmaps hmaps htwice htwice (fun ij hij => by dsimp only; rw [htwice ij hij])
    have hsum2 : ∑ ij ∈ Inv, (f ij + f (u ij.2, u ij.1)) = ∑ ij ∈ Inv, (2 : ℤ) := by
      refine Finset.sum_congr rfl fun ij hij => ?_
      rcases ij with ⟨i, j⟩
      simp only [Inv, P, s, mem_filter, mem_product, mem_range] at hij
      have hi : i < p := hij.1.1.1
      have hj : j < p := hij.1.1.2
      dsimp only [f]
      rw [hu_inv hi, hu_inv hj]
      have hiff : j = u i ↔ u j = i := by
        constructor
        · intro h; rw [h, hu_inv hi]
        · intro h; rw [← h, hu_inv hj]
      by_cases heq : j = u i
      · simp [heq, hu_inv hi]
      · have heq' : u j ≠ i := fun h => heq (hiff.mpr h)
        split_ifs <;> omega
    have h2eq : (2 : ℤ) * ∑ ij ∈ Inv, f ij = (2 : ℤ) * ∑ ij ∈ Inv, (1 : ℤ) := by
      calc (2 : ℤ) * ∑ ij ∈ Inv, f ij
          = (∑ ij ∈ Inv, f ij) + (∑ ij ∈ Inv, f (u ij.2, u ij.1)) := by rw [← hsym]; ring
        _ = ∑ ij ∈ Inv, (f ij + f (u ij.2, u ij.1)) := (Finset.sum_add_distrib).symm
        _ = ∑ ij ∈ Inv, (2 : ℤ) := hsum2
        _ = (2 : ℤ) * ∑ ij ∈ Inv, (1 : ℤ) := by rw [Finset.mul_sum]; simp
    linarith
  have hdiff : ∑ ij ∈ P,
      (((if ij.2 ≤ u ij.1 then (1 : ℤ) else 0) + (if u ij.2 ≤ ij.1 then (1 : ℤ) else 0)) -
        (if (ij.2 ≤ u ij.1 ∧ u ij.1 < u ij.2) ∨ (u ij.1 < u ij.2 ∧ u ij.2 < ij.1)
          then (1 : ℤ) else 0) -
        (if u ij.1 = ij.2 then (1 : ℤ) else 0)) =
      ∑ ij ∈ P.filter fun ij => u ij.2 < u ij.1,
        ((if ij.2 ≤ u ij.1 then (1 : ℤ) else 0) + (if u ij.2 < ij.1 then (1 : ℤ) else 0)) := by
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rcases ij with ⟨i, j⟩
    simp only [P, s, mem_filter, mem_product, mem_range] at hij
    obtain ⟨⟨hi, hj⟩, hlt⟩ := hij
    dsimp only
    have hune : u i ≠ u j := fun h => by have := inv_inj_of_lt hp hi hj h; omega
    have hiff : u i = j ↔ u j = i := by
      constructor
      · intro h; rw [← h, hu_inv hi]
      · intro h; rw [← h, hu_inv hj]
    by_cases h3 : u j = i
    · have h3' : u i = j := hiff.mpr h3
      split_ifs <;> omega
    · have h3' : u i ≠ j := fun h => h3 (hiff.mp h)
      split_ifs <;> omega
  change (cr p : ℤ) + (∑ i ∈ s, ∑ j ∈ s, if i < j ∧ u j < u i then (1 : ℤ) else 0) +
    (((p - 3) / 2 : ℕ) : ℤ) = ∑ i ∈ s, |(i : ℤ) - u i|
  rw [hRHS, hcr, hT, hInv]
  simp only [Finset.sum_sub_distrib] at hdiff
  linarith

end OMA.Proof_mo_338748_R1_H1

theorem OMA.solution : OMA.R_mo_338748_R1.H1 :=
  OMA.Proof_mo_338748_R1_H1.main_H1
