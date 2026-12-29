import OMAReductions.R_PartitionParity_parkin_shanks_R2_H2_R2

/- Proof of `PartitionParity.parkin_shanks.R2.H2.R2.H1` via Euler's pentagonal number theorem
modulo 2 (Franklin's involution) and an elementary fourth-root divisor bound. -/

-- Credit: @Marwangasser1

namespace OMA.Proof_PartitionParity_parkin_shanks_R2_H2_R2_H1

open Finset

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

private lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl h
  · rfl

private lemma zmod2_one_add_ne_self (a : ZMod 2) : 1 + a ≠ a := by
  intro h
  have h1 : (1 : ZMod 2) + a = 0 + a := by simpa using h
  exact one_ne_zero (add_right_cancel h1)

/- ### Generalized pentagonal numbers -/

private def isPent (n : ℕ) : Prop :=
  ∃ m : ℤ, 2 * (n : ℤ) = m * (3 * m - 1)

private lemma pent_int_unique {m₁ m₂ : ℤ} (h : m₁ * (3 * m₁ - 1) = m₂ * (3 * m₂ - 1)) :
    m₁ = m₂ := by
  have hsq : (6 * m₁ - 1) ^ 2 = (6 * m₂ - 1) ^ 2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2 <;> omega

private lemma two_mul_pent_nat (i : ℕ) : 2 * (i * (3 * i - 1) / 2) = i * (3 * i - 1) := by
  cases i with
  | zero => simp
  | succ j =>
    have hev : Even ((j + 1) * (3 * (j + 1) - 1)) := by
      rcases Nat.even_or_odd j with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · refine ⟨(2 * q + 1) * (3 * q + 1), ?_⟩
        have h : 3 * (q + q + 1) - 1 = 2 * (3 * q + 1) := by omega
        rw [h]; ring
      · refine ⟨(q + 1) * (6 * q + 5), ?_⟩
        have h : 3 * (2 * q + 1 + 1) - 1 = 6 * q + 5 := by omega
        rw [h]; ring
    obtain ⟨t, ht⟩ := hev
    omega

private lemma isPent_pos (i : ℕ) : isPent (i * (3 * i - 1) / 2) := by
  cases i with
  | zero => exact ⟨0, by simp⟩
  | succ j =>
    refine ⟨(j + 1 : ℕ), ?_⟩
    have hnat := two_mul_pent_nat (j + 1)
    have hsub : ((3 * (j + 1) - 1 : ℕ) : ℤ) = 3 * ((j + 1 : ℕ) : ℤ) - 1 := by omega
    have hcast : 2 * (((j + 1) * (3 * (j + 1) - 1) / 2 : ℕ) : ℤ) =
        ((j + 1 : ℕ) : ℤ) * ((3 * (j + 1) - 1 : ℕ) : ℤ) := by exact_mod_cast hnat
    rw [hcast, hsub]

private lemma pent_gap {i r : ℕ} {j : ℤ} (hi : 1 ≤ i) (hr : 1 ≤ r)
    (hri : r ≤ i * (3 * i - 1) / 2)
    (hj : 2 * ((i * (3 * i - 1) / 2 - r : ℕ) : ℤ) = j * (3 * j - 1)) :
    2 * i - 1 ≤ r ∧ 1 - (i : ℤ) ≤ j ∧ j ≤ (i : ℤ) - 1 := by
  have hnat := two_mul_pent_nat i
  have hsub3 : ((3 * i - 1 : ℕ) : ℤ) = 3 * (i : ℤ) - 1 := by omega
  have hg : 2 * ((i * (3 * i - 1) / 2 : ℕ) : ℤ) = (i : ℤ) * (3 * (i : ℤ) - 1) := by
    have hc : 2 * ((i * (3 * i - 1) / 2 : ℕ) : ℤ) = (i : ℤ) * ((3 * i - 1 : ℕ) : ℤ) := by
      exact_mod_cast hnat
    rw [hc, hsub3]
  have hsubr : ((i * (3 * i - 1) / 2 - r : ℕ) : ℤ) =
      ((i * (3 * i - 1) / 2 : ℕ) : ℤ) - (r : ℤ) := by omega
  have heq : j * (3 * j - 1) = (i : ℤ) * (3 * (i : ℤ) - 1) - 2 * (r : ℤ) := by linarith
  have hiZ : (1 : ℤ) ≤ i := by exact_mod_cast hi
  have hrZ : (1 : ℤ) ≤ r := by exact_mod_cast hr
  have hsq1 : (6 * j - 1) ^ 2 < (6 * (i : ℤ) - 1) ^ 2 := by
    have hid : (6 * (i : ℤ) - 1) ^ 2 - (6 * j - 1) ^ 2 = 24 * (r : ℤ) := by linarith
    omega
  have hlt1 : -(6 * (i : ℤ) - 1) < 6 * j - 1 := by
    by_contra h
    have hprod : 0 ≤ (-(6 * j - 1) - (6 * (i : ℤ) - 1)) *
        (-(6 * j - 1) + (6 * (i : ℤ) - 1)) := mul_nonneg (by omega) (by omega)
    linarith
  have hlt2 : 6 * j - 1 < 6 * (i : ℤ) - 1 := by
    by_contra h
    have hprod : 0 ≤ ((6 * j - 1) - (6 * (i : ℤ) - 1)) *
        ((6 * j - 1) + (6 * (i : ℤ) - 1)) := mul_nonneg (by omega) (by omega)
    linarith
  have hj1 : 1 - (i : ℤ) ≤ j := by omega
  have hj2 : j ≤ (i : ℤ) - 1 := by omega
  have hsq2 : (6 * j - 1) ^ 2 ≤ (6 * (i : ℤ) - 5) ^ 2 := by
    have hprod : 0 ≤ ((6 * (i : ℤ) - 5) - (6 * j - 1)) *
        ((6 * (i : ℤ) - 5) + (6 * j - 1)) := mul_nonneg (by omega) (by omega)
    linarith
  have hrlow : 2 * (i : ℤ) - 1 ≤ (r : ℤ) := by
    have hid : 24 * (r : ℤ) = (6 * (i : ℤ) - 1) ^ 2 - (6 * j - 1) ^ 2 := by linarith
    have hid2 : (6 * (i : ℤ) - 1) ^ 2 - (6 * (i : ℤ) - 5) ^ 2 = 48 * (i : ℤ) - 24 := by ring
    linarith
  exact ⟨by omega, hj1, hj2⟩

private lemma pent_factor {i r : ℕ} {j : ℤ} (hi : 1 ≤ i) (hr : 1 ≤ r)
    (hri : r ≤ i * (3 * i - 1) / 2)
    (hj : 2 * ((i * (3 * i - 1) / 2 - r : ℕ) : ℤ) = j * (3 * j - 1)) :
    ∃ a b : ℕ, 1 ≤ a ∧ a * b = 2 * r ∧ 3 * a + b = 6 * i - 1 := by
  obtain ⟨_, hj1, hj2⟩ := pent_gap hi hr hri hj
  have hnat := two_mul_pent_nat i
  have hsub3 : ((3 * i - 1 : ℕ) : ℤ) = 3 * (i : ℤ) - 1 := by omega
  have hg : 2 * ((i * (3 * i - 1) / 2 : ℕ) : ℤ) = (i : ℤ) * (3 * (i : ℤ) - 1) := by
    have hc : 2 * ((i * (3 * i - 1) / 2 : ℕ) : ℤ) = (i : ℤ) * ((3 * i - 1 : ℕ) : ℤ) := by
      exact_mod_cast hnat
    rw [hc, hsub3]
  have hsubr : ((i * (3 * i - 1) / 2 - r : ℕ) : ℤ) =
      ((i * (3 * i - 1) / 2 : ℕ) : ℤ) - (r : ℤ) := by omega
  have heq : j * (3 * j - 1) = (i : ℤ) * (3 * (i : ℤ) - 1) - 2 * (r : ℤ) := by linarith
  let a : ℕ := ((i : ℤ) - j).toNat
  let b : ℕ := (3 * (i : ℤ) + 3 * j - 1).toNat
  have haZ : (a : ℤ) = (i : ℤ) - j := by omega
  have hbZ : (b : ℤ) = 3 * (i : ℤ) + 3 * j - 1 := by omega
  refine ⟨a, b, by omega, ?_, ?_⟩
  · have hmul : (a : ℤ) * (b : ℤ) = 2 * (r : ℤ) := by rw [haZ, hbZ]; linarith
    exact_mod_cast hmul
  · omega

/- ### Euler's pentagonal number theorem modulo 2 via Franklin's involution -/

open scoped Classical in
private noncomputable def Φ : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n ↦ if isPent n then 1 else 0

private noncomputable def Pseries : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n ↦ (Fintype.card (Nat.Partition n) : ZMod 2)

private noncomputable def geom (m : ℕ) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n ↦ if m ∣ n then 1 else 0

private lemma coeff_mul_X_pow (φ : PowerSeries (ZMod 2)) (m n : ℕ) :
    (φ * PowerSeries.X ^ m).coeff n = if m ≤ n then φ.coeff (n - m) else 0 := by
  rw [PowerSeries.coeff_mul]
  by_cases h : m ≤ n
  · rw [if_pos h]
    refine (Finset.sum_eq_single (n - m, m) ?_ ?_).trans ?_
    · intro ab hab hne
      have hs : ab.1 + ab.2 = n := HasAntidiagonal.mem_antidiagonal.mp hab
      have h2 : ab.2 ≠ m := fun he ↦ hne (Prod.ext (by omega) he)
      rw [PowerSeries.coeff_X_pow, if_neg h2, mul_zero]
    · intro hnot
      exact absurd (HasAntidiagonal.mem_antidiagonal.mpr (by omega)) hnot
    · rw [PowerSeries.coeff_X_pow, if_pos rfl, mul_one]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have hs : ab.1 + ab.2 = n := HasAntidiagonal.mem_antidiagonal.mp hab
    have h2 : ab.2 ≠ m := by omega
    rw [PowerSeries.coeff_X_pow, if_neg h2, mul_zero]

private lemma coeff_X_pow_mul (φ : PowerSeries (ZMod 2)) (m n : ℕ) :
    (PowerSeries.X ^ m * φ).coeff n = if m ≤ n then φ.coeff (n - m) else 0 := by
  rw [mul_comm, coeff_mul_X_pow]

private lemma coeff_one_add_X_mul (φ : PowerSeries (ZMod 2)) (n : ℕ) :
    ((1 + PowerSeries.X) * φ).coeff n = φ.coeff n + if 1 ≤ n then φ.coeff (n - 1) else 0 := by
  rw [add_mul, one_mul, map_add]
  have h := coeff_X_pow_mul φ 1 n
  simp only [pow_one] at h
  rw [h]

private lemma one_add_X_pow_mul_geom {m : ℕ} (hm : 0 < m) :
    (1 + PowerSeries.X ^ m) * geom m = 1 := by
  ext n
  rw [add_mul, one_mul, map_add, coeff_X_pow_mul, PowerSeries.coeff_one]
  simp only [geom, PowerSeries.coeff_mk]
  by_cases h : m ≤ n
  · have hn0 : n ≠ 0 := by omega
    have hiff : m ∣ n ↔ m ∣ n - m := by
      constructor
      · intro hd; exact Nat.dvd_sub hd (dvd_refl m)
      · intro hd
        have hadd := dvd_add hd (dvd_refl m)
        rwa [Nat.sub_add_cancel h] at hadd
    simp only [h, hn0, ↓reduceIte, hiff]
    exact zmod2_add_self _
  · rw [if_neg h, add_zero]
    have hiff : m ∣ n ↔ n = 0 := by
      constructor
      · intro hd
        by_contra hz
        exact h (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hd)
      · rintro rfl; exact dvd_zero m
    simp [hiff]

private noncomputable def Ptrunc : ℕ → PowerSeries (ZMod 2)
  | 0 => 1
  | N + 1 => Ptrunc N * geom (N + 1)

private noncomputable def Etrunc : ℕ → PowerSeries (ZMod 2)
  | 0 => 1
  | N + 1 => Etrunc N * (1 + PowerSeries.X ^ (N + 1))

private lemma Etrunc_mul_Ptrunc (N : ℕ) : Etrunc N * Ptrunc N = 1 := by
  induction N with
  | zero => simp [Etrunc, Ptrunc]
  | succ N ih =>
    calc
      Etrunc (N + 1) * Ptrunc (N + 1)
          = Etrunc N * Ptrunc N * ((1 + PowerSeries.X ^ (N + 1)) * geom (N + 1)) := by
            simp only [Etrunc, Ptrunc]; ring
      _ = 1 * 1 := by rw [ih, one_add_X_pow_mul_geom (Nat.succ_pos N)]
      _ = 1 := one_mul 1

private lemma coeff_mul_geom (φ : PowerSeries (ZMod 2)) (m n : ℕ) (hm : 0 < m) :
    (φ * geom m).coeff n = ∑ j ∈ range (n / m + 1), φ.coeff (n - j * m) := by
  rw [PowerSeries.coeff_mul]
  trans ∑ ab ∈ (HasAntidiagonal.antidiagonal n).filter (fun ab ↦ m ∣ ab.2), φ.coeff ab.1
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    simp only [geom, PowerSeries.coeff_mk]
    split_ifs <;> simp
  · symm
    refine Finset.sum_nbij (fun j ↦ (n - j * m, j * m)) ?_ ?_ ?_ ?_
    · intro j hj
      rw [mem_range] at hj
      have hjm : j * m ≤ n := by
        have := Nat.mul_le_mul_right m (Nat.lt_succ_iff.mp hj)
        exact this.trans (Nat.div_mul_le_self n m)
      exact mem_filter.mpr ⟨HasAntidiagonal.mem_antidiagonal.mpr (by omega), ⟨j, by ring⟩⟩
    · intro j₁ _ j₂ _ heq
      have h2 : j₁ * m = j₂ * m := congrArg Prod.snd heq
      exact Nat.eq_of_mul_eq_mul_right hm h2
    · intro ab hab
      obtain ⟨hsum, j, hj⟩ := mem_filter.mp (mem_coe.mp hab)
      have hsum' : ab.1 + ab.2 = n := HasAntidiagonal.mem_antidiagonal.mp hsum
      have hj' : j * m = ab.2 := by rw [← mul_comm m j]; exact hj.symm
      have hjle : j ≤ n / m := (Nat.le_div_iff_mul_le hm).mpr (by omega)
      refine ⟨j, mem_coe.mpr (mem_range.mpr (Nat.lt_succ_of_le hjle)), ?_⟩
      apply Prod.ext <;> dsimp <;> omega
    · intro _ _; rfl

private lemma Ptrunc_coeff (N n : ℕ) :
    (Ptrunc N).coeff n =
      ((Finset.univ.filter (fun p : Nat.Partition n ↦ ∀ x ∈ p.parts, x ≤ N)).card : ZMod 2) := by
  induction N generalizing n with
  | zero =>
    rw [Ptrunc, PowerSeries.coeff_one]
    cases n with
    | zero =>
      have hcard : (Finset.univ.filter
          (fun p : Nat.Partition 0 ↦ ∀ x ∈ p.parts, x ≤ 0)).card = 1 := by
        have heq : Finset.univ.filter
            (fun p : Nat.Partition 0 ↦ ∀ x ∈ p.parts, x ≤ 0) =
            {⟨0, by simp, by simp⟩} := by
          ext p
          simp only [mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          · intro _
            apply Nat.Partition.ext
            exact Multiset.eq_zero_of_forall_notMem fun x hx ↦ by
              have hle := Multiset.le_sum_of_mem hx
              have hpos := p.parts_pos hx
              have hsum := p.parts_sum
              omega
          · rintro rfl _ hx; simp at hx
        rw [heq, card_singleton]
      rw [hcard]; simp
    | succ k =>
      have hcard : (Finset.univ.filter
          (fun p : Nat.Partition (k + 1) ↦ ∀ x ∈ p.parts, x ≤ 0)).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro p _ hle
        have hz : p.parts.sum = 0 := Multiset.sum_eq_zero fun x hx ↦
          Nat.le_zero.mp (hle x hx)
        have := p.parts_sum
        omega
      rw [hcard]; simp
  | succ N ih =>
    rw [Ptrunc, coeff_mul_geom _ (N + 1) n (Nat.succ_pos N)]
    let S := Finset.univ.filter (fun p : Nat.Partition n ↦ ∀ x ∈ p.parts, x ≤ N + 1)
    have hpart : S.card =
        ∑ j ∈ range (n / (N + 1) + 1),
          (S.filter (fun p ↦ p.parts.count (N + 1) = j)).card := by
      refine Finset.card_eq_sum_card_fiberwise fun p _ ↦ ?_
      rw [mem_coe, mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le (Nat.succ_pos N)]
      have hsub : Multiset.replicate (p.parts.count (N + 1)) (N + 1) ≤ p.parts :=
        Multiset.le_count_iff_replicate_le.mp le_rfl
      calc
        p.parts.count (N + 1) * (N + 1)
            = (Multiset.replicate (p.parts.count (N + 1)) (N + 1)).sum := by
              rw [Multiset.sum_replicate, smul_eq_mul]
        _ ≤ p.parts.sum := by
            obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hsub
            conv_rhs => rw [ht, Multiset.sum_add]
            exact Nat.le_add_right _ _
        _ = n := p.parts_sum
    have hfib : ∀ j ∈ range (n / (N + 1) + 1),
        (S.filter (fun p ↦ p.parts.count (N + 1) = j)).card =
          (Finset.univ.filter
            (fun q : Nat.Partition (n - j * (N + 1)) ↦ ∀ x ∈ q.parts, x ≤ N)).card := by
      intro j hj
      rw [mem_range, Nat.lt_succ_iff] at hj
      have hjm : j * (N + 1) ≤ n :=
        (Nat.mul_le_mul_right (N + 1) hj).trans (Nat.div_mul_le_self n (N + 1))
      refine Finset.card_bij
        (fun p hp ↦ (⟨p.parts.filter (· ≠ N + 1),
          fun hx ↦ p.parts_pos (Multiset.mem_of_mem_filter hx),
          by
            have hc : p.parts.count (N + 1) = j := (mem_filter.mp hp).2
            have hsplit := Multiset.filter_add_not (· = N + 1) p.parts
            have hsum := congrArg Multiset.sum hsplit
            rw [Multiset.sum_add, p.parts_sum] at hsum
            have heq : p.parts.filter (· = N + 1) =
                Multiset.replicate j (N + 1) := by
              rw [← hc]
              exact Multiset.filter_eq' p.parts (N + 1)
            rw [heq, Multiset.sum_replicate, smul_eq_mul] at hsum
            have hfil : (p.parts.filter fun x ↦ ¬x = N + 1) =
                p.parts.filter (· ≠ N + 1) := rfl
            rw [hfil] at hsum
            omega⟩ : Nat.Partition (n - j * (N + 1))))
        ?_ ?_ ?_
      · intro p hp
        simp only [mem_filter, mem_univ, true_and]
        intro x hx
        obtain ⟨hx_mem, hx_ne⟩ := Multiset.mem_filter.mp hx
        have hx_le := (mem_filter.mp (mem_filter.mp hp).1).2 x hx_mem
        omega
      · intro p₁ hp₁ p₂ hp₂ heq
        have hc₁ : p₁.parts.count (N + 1) = j := (mem_filter.mp hp₁).2
        have hc₂ : p₂.parts.count (N + 1) = j := (mem_filter.mp hp₂).2
        have hf : p₁.parts.filter (· ≠ N + 1) = p₂.parts.filter (· ≠ N + 1) :=
          congrArg Nat.Partition.parts heq
        apply Nat.Partition.ext
        have h1 := Multiset.filter_add_not (· = N + 1) p₁.parts
        have h2 := Multiset.filter_add_not (· = N + 1) p₂.parts
        rw [Multiset.filter_eq' p₁.parts (N + 1), hc₁] at h1
        rw [Multiset.filter_eq' p₂.parts (N + 1), hc₂] at h2
        rw [← h1, ← h2]
        exact congrArg (Multiset.replicate j (N + 1) + ·) hf
      · intro q hq
        have hqle : ∀ x ∈ q.parts, x ≤ N := (mem_filter.mp hq).2
        let p : Nat.Partition n :=
          ⟨q.parts + Multiset.replicate j (N + 1),
            fun hx ↦ by
              rcases Multiset.mem_add.mp hx with hm | hr
              · exact q.parts_pos hm
              · rw [Multiset.eq_of_mem_replicate hr]; exact Nat.succ_pos N,
            by
              rw [Multiset.sum_add, q.parts_sum, Multiset.sum_replicate, smul_eq_mul]
              omega⟩
        have hnot_q : N + 1 ∉ q.parts := fun hm ↦ by
          have := hqle _ hm; omega
        have hp_mem : p ∈ S.filter (fun p ↦ p.parts.count (N + 1) = j) := by
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun x hx ↦ ?_⟩, ?_⟩
          · rcases Multiset.mem_add.mp hx with hm | hr
            · exact Nat.le_succ_of_le (hqle x hm)
            · rw [Multiset.eq_of_mem_replicate hr]
          · simp only [p, Multiset.count_add, Multiset.count_eq_zero.mpr hnot_q,
              Multiset.count_replicate_self, zero_add]
        refine ⟨p, hp_mem, ?_⟩
        apply Nat.Partition.ext
        change (q.parts + Multiset.replicate j (N + 1)).filter (· ≠ N + 1) = q.parts
        rw [Multiset.filter_add,
          Multiset.filter_eq_self.mpr fun x hx ↦ by have := hqle x hx; omega,
          Multiset.filter_eq_nil.mpr fun x hx ↦ by
            simp [Multiset.eq_of_mem_replicate hx],
          add_zero]
    calc
      ∑ j ∈ range (n / (N + 1) + 1), (Ptrunc N).coeff (n - j * (N + 1))
          = ∑ j ∈ range (n / (N + 1) + 1),
              ((Finset.univ.filter
                (fun q : Nat.Partition (n - j * (N + 1)) ↦ ∀ x ∈ q.parts, x ≤ N)).card : ZMod 2) :=
            Finset.sum_congr rfl fun j _ ↦ ih (n - j * (N + 1))
      _ = ∑ j ∈ range (n / (N + 1) + 1),
              ((S.filter (fun p ↦ p.parts.count (N + 1) = j)).card : ZMod 2) :=
            Finset.sum_congr rfl fun j hj ↦ congrArg Nat.cast (hfib j hj).symm
      _ = (S.card : ZMod 2) := by rw [← Nat.cast_sum, ← hpart]

private lemma Ptrunc_coeff_eq_P {N n : ℕ} (hn : n ≤ N) :
    (Ptrunc N).coeff n = Pseries.coeff n := by
  rw [Ptrunc_coeff, Pseries, PowerSeries.coeff_mk]
  congr 1
  have hfilt : Finset.univ.filter (fun p : Nat.Partition n ↦ ∀ x ∈ p.parts, x ≤ N) =
      Finset.univ := by
    ext p
    simp only [mem_filter, mem_univ, true_and, iff_true]
    intro x hx
    exact (Nat.Partition.le_of_mem_parts hx).trans hn
  rw [hfilt, Finset.card_univ]

private lemma Etrunc_coeff (N n : ℕ) :
    (Etrunc N).coeff n =
      (((Icc 1 N).powerset.filter (fun S ↦ S.sum id = n)).card : ZMod 2) := by
  induction N generalizing n with
  | zero =>
    rw [Etrunc, PowerSeries.coeff_one]
    have hempty : Icc 1 0 = ∅ := by simp
    rw [hempty, powerset_empty]
    have hcard : (({∅} : Finset (Finset ℕ)).filter fun S ↦ S.sum id = n).card =
        if n = 0 then 1 else 0 := by
      by_cases h : n = 0
      · subst h; rw [filter_eq_self.mpr (by simp), card_singleton]; simp
      · have hne : (0 : ℕ) ≠ n := Ne.symm h
        simp [h, hne]
    rw [hcard]
    split_ifs <;> simp
  | succ N ih =>
    rw [Etrunc, mul_add, mul_one, map_add, coeff_mul_X_pow, ih n]
    let A := (Icc 1 N).powerset.filter (fun S ↦ S.sum id = n)
    let B := (Icc 1 (N + 1)).powerset.filter (fun S ↦ S.sum id = n)
    have hsplit : B.card = (B.filter (fun S ↦ N + 1 ∉ S)).card +
        (B.filter (fun S ↦ N + 1 ∈ S)).card := by
      have := Finset.card_filter_add_card_filter_not (s := B) (p := fun S ↦ N + 1 ∈ S)
      omega
    have hno : B.filter (fun S ↦ N + 1 ∉ S) = A := by
      ext S
      simp only [A, B, mem_filter, mem_powerset]
      constructor
      · rintro ⟨⟨hsub, hsum⟩, hnot⟩
        refine ⟨fun x hx ↦ ?_, hsum⟩
        have hx' := mem_Icc.mp (hsub hx)
        exact mem_Icc.mpr ⟨hx'.1, by have : x ≠ N + 1 := fun he ↦ hnot (he ▸ hx); omega⟩
      · rintro ⟨hsub, hsum⟩
        refine ⟨⟨fun x hx ↦ mem_Icc.mpr ⟨(mem_Icc.mp (hsub hx)).1,
          Nat.le_succ_of_le (mem_Icc.mp (hsub hx)).2⟩, hsum⟩, ?_⟩
        intro hmem
        have := (mem_Icc.mp (hsub hmem)).2
        omega
    by_cases hle : N + 1 ≤ n
    · rw [if_pos hle, ih (n - (N + 1))]
      have hyes : (B.filter (fun S ↦ N + 1 ∈ S)).card =
          ((Icc 1 N).powerset.filter (fun S ↦ S.sum id = n - (N + 1))).card := by
        refine Finset.card_nbij (fun S ↦ S.erase (N + 1)) ?_ ?_ ?_
        · intro S hS
          obtain ⟨hSB, hmem⟩ := mem_filter.mp (mem_coe.mp hS)
          obtain ⟨hsub, hsum⟩ := mem_filter.mp hSB
          rw [mem_coe, mem_filter, mem_powerset]
          refine ⟨fun x hx ↦ ?_, ?_⟩
          · obtain ⟨hne, hxS⟩ := mem_erase.mp hx
            have hx' := mem_Icc.mp (mem_powerset.mp hsub hxS)
            exact mem_Icc.mpr ⟨hx'.1, by omega⟩
          · have hsum_eq := Finset.add_sum_erase S id hmem
            rw [hsum] at hsum_eq
            change N + 1 + (S.erase (N + 1)).sum id = n at hsum_eq
            dsimp only
            omega
        · intro S₁ h₁ S₂ h₂ heq
          have hm₁ := (mem_filter.mp (mem_coe.mp h₁)).2
          have hm₂ := (mem_filter.mp (mem_coe.mp h₂)).2
          have := congrArg (insert (N + 1)) heq
          rwa [insert_erase hm₁, insert_erase hm₂] at this
        · intro S hS
          obtain ⟨hsub, hsum⟩ := mem_filter.mp (mem_coe.mp hS)
          have hnot : N + 1 ∉ S := fun hm ↦ by
            have := (mem_Icc.mp (mem_powerset.mp hsub hm)).2; omega
          refine ⟨insert (N + 1) S, ?_, erase_insert hnot⟩
          rw [mem_coe, mem_filter, mem_filter]
          refine ⟨⟨mem_powerset.mpr fun x hx ↦ ?_, ?_⟩, mem_insert_self _ _⟩
          · rcases mem_insert.mp hx with rfl | hxS
            · exact mem_Icc.mpr ⟨Nat.succ_pos N, le_rfl⟩
            · have hx' := mem_Icc.mp (mem_powerset.mp hsub hxS)
              exact mem_Icc.mpr ⟨hx'.1, Nat.le_succ_of_le hx'.2⟩
          · rw [sum_insert hnot]; change N + 1 + S.sum id = n; omega
      change (A.card : ZMod 2) +
          (((Icc 1 N).powerset.filter (fun S ↦ S.sum id = n - (N + 1))).card : ZMod 2) =
          (B.card : ZMod 2)
      rw [hsplit, hno, hyes, Nat.cast_add]
    · rw [if_neg hle, add_zero]
      have hyes : (B.filter (fun S ↦ N + 1 ∈ S)).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro S hS hmem
        have hsum := (mem_filter.mp hS).2
        have hle' : N + 1 ≤ S.sum id :=
          Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hmem
        omega
      change (A.card : ZMod 2) = (B.card : ZMod 2)
      rw [hsplit, hno, hyes, add_zero]

/- ### Franklin's involution on partitions into distinct parts -/

private def topRunAux (S : Finset ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => if m + 1 ∈ S then topRunAux S m + 1 else 0

private lemma topRunAux_le (S : Finset ℕ) (m : ℕ) : topRunAux S m ≤ m := by
  induction m with
  | zero => simp [topRunAux]
  | succ m ih =>
    simp only [topRunAux]
    split_ifs <;> omega

private lemma mem_of_topRunAux (S : Finset ℕ) {m x : ℕ}
    (h1 : m - topRunAux S m < x) (h2 : x ≤ m) : x ∈ S := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [topRunAux] at h1
    split_ifs at h1 with hm
    · by_cases hx : x = m + 1
      · rwa [hx]
      · exact ih (by omega) (by omega)
    · omega

private lemma not_mem_topRunAux (S : Finset ℕ) (h0 : 0 ∉ S) (m : ℕ) :
    m - topRunAux S m ∉ S := by
  induction m with
  | zero => simpa [topRunAux] using h0
  | succ m ih =>
    simp only [topRunAux]
    split_ifs with hm
    · have := topRunAux_le S m
      have heq : m + 1 - (topRunAux S m + 1) = m - topRunAux S m := by omega
      rwa [heq]
    · simpa using hm

private lemma topRunAux_eq_iff (S : Finset ℕ) (h0 : 0 ∉ S) (m t : ℕ) :
    topRunAux S m = t ↔
      t ≤ m ∧ m - t ∉ S ∧ ∀ x, m - t < x → x ≤ m → x ∈ S := by
  constructor
  · rintro rfl
    exact ⟨topRunAux_le S m, not_mem_topRunAux S h0 m, fun x h1 h2 ↦ mem_of_topRunAux S h1 h2⟩
  · induction m generalizing t with
    | zero =>
      rintro ⟨ht, _, _⟩
      simp [topRunAux]; omega
    | succ m ih =>
      rintro ⟨ht, hnot, hmem⟩
      simp only [topRunAux]
      split_ifs with hm
      · cases t with
        | zero =>
          exfalso; exact hnot (by simpa using hm)
        | succ t' =>
          have hsub : m + 1 - (t' + 1) = m - t' := by omega
          rw [hsub] at hnot hmem
          have hih := ih t' ⟨by omega, hnot, fun x h1 h2 ↦ hmem x h1 (by omega)⟩
          omega
      · cases t with
        | zero => rfl
        | succ t' =>
          exfalso
          exact hm (hmem (m + 1) (by omega) le_rfl)

private def Dist (n : ℕ) : Finset (Finset ℕ) :=
  (Icc 1 n).powerset.filter fun S ↦ S.sum id = n

private lemma dist_nonempty {n : ℕ} (hn : 1 ≤ n) {S : Finset ℕ} (hS : S ∈ Dist n) :
    S.Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have := (mem_filter.mp hS).2
  simp [h] at this
  omega

private lemma dist_zero_not_mem {n : ℕ} {S : Finset ℕ} (hS : S ∈ Dist n) : 0 ∉ S := by
  intro h0
  have := (mem_Icc.mp (mem_powerset.mp (mem_filter.mp hS).1 h0)).1
  omega

private lemma dist_card_ge_topRun {n : ℕ} (hn : 1 ≤ n) {S : Finset ℕ} (hS : S ∈ Dist n) :
    let m := S.max' (dist_nonempty hn hS)
    topRunAux S m ≤ S.card := by
  intro m
  have hsub : Ioc (m - topRunAux S m) m ⊆ S := fun x hx ↦
    mem_of_topRunAux S (mem_Ioc.mp hx).1 (mem_Ioc.mp hx).2
  have hle := topRunAux_le S m
  calc
    topRunAux S m = (Ioc (m - topRunAux S m) m).card := by rw [Nat.card_Ioc]; omega
    _ ≤ S.card := card_le_card hsub

private lemma dist_topRun_pos {n : ℕ} (hn : 1 ≤ n) {S : Finset ℕ} (hS : S ∈ Dist n) :
    1 ≤ topRunAux S (S.max' (dist_nonempty hn hS)) := by
  set hne := dist_nonempty hn hS
  set m := S.max' hne
  have hm_pos : 1 ≤ m := (mem_Icc.mp (mem_powerset.mp (mem_filter.mp hS).1 (max'_mem S hne))).1
  have hm_mem : m ∈ S := max'_mem S hne
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hk' : k + 1 ∈ S := by change k.succ ∈ S; rwa [← hk]
  rw [hk, topRunAux, if_pos hk']
  omega

private def sMin (S : Finset ℕ) : ℕ :=
  if h : S.Nonempty then S.min' h else 0

private def sMax (S : Finset ℕ) : ℕ :=
  if h : S.Nonempty then S.max' h else 0

private def sTop (S : Finset ℕ) : ℕ :=
  topRunAux S (sMax S)

private lemma mem_of_sTop (S : Finset ℕ) {x : ℕ}
    (h1 : sMax S - sTop S < x) (h2 : x ≤ sMax S) : x ∈ S :=
  mem_of_topRunAux S h1 h2

private def DistA (n : ℕ) : Finset (Finset ℕ) :=
  (Dist n).filter fun S ↦ sMin S < sTop S ∨ (sMin S = sTop S ∧ sMin S < S.card)

private def DistB (n : ℕ) : Finset (Finset ℕ) :=
  (Dist n).filter fun S ↦ sTop S + 1 < sMin S ∨ (sMin S = sTop S + 1 ∧ sTop S < S.card)

private def DistFix (n : ℕ) : Finset (Finset ℕ) :=
  (Dist n).filter fun S ↦
    (sMin S = sTop S ∧ S.card = sMin S) ∨ (sMin S = sTop S + 1 ∧ S.card = sTop S)

private def moveA (S : Finset ℕ) : Finset ℕ :=
  insert (sMax S + 1) ((S.erase (sMin S)).erase (sMax S - sMin S + 1))

private def moveB (S : Finset ℕ) : Finset ℕ :=
  insert (sTop S) (insert (sMax S - sTop S) (S.erase (sMax S)))

private lemma dist_card_split {n : ℕ} (hn : 1 ≤ n) :
    (Dist n).card = (DistA n).card + (DistB n).card + (DistFix n).card := by
  have hpart : ∀ S ∈ Dist n,
      (sMin S < sTop S ∨ (sMin S = sTop S ∧ sMin S < S.card)) ∨
      (sTop S + 1 < sMin S ∨ (sMin S = sTop S + 1 ∧ sTop S < S.card)) ∨
      ((sMin S = sTop S ∧ S.card = sMin S) ∨ (sMin S = sTop S + 1 ∧ S.card = sTop S)) := by
    intro S hS
    have hge : sTop S ≤ S.card := by
      simpa only [sTop, sMax, dif_pos (dist_nonempty hn hS)] using dist_card_ge_topRun hn hS
    omega
  have hdAB : Disjoint (DistA n) (DistB n) := by
    rw [DistA, DistB, Finset.disjoint_filter]; intro S _ hA hB; omega
  have hdAF : Disjoint (DistA n) (DistFix n) := by
    rw [DistA, DistFix, Finset.disjoint_filter]; intro S _ hA hF; omega
  have hdBF : Disjoint (DistB n) (DistFix n) := by
    rw [DistB, DistFix, Finset.disjoint_filter]; intro S _ hB hF; omega
  have hu : Dist n = DistA n ∪ DistB n ∪ DistFix n := by
    ext S
    simp only [mem_union, DistA, DistB, DistFix, mem_filter]
    constructor
    · intro hS
      rcases hpart S hS with hA | hB | hF
      · exact Or.inl (Or.inl ⟨hS, hA⟩)
      · exact Or.inl (Or.inr ⟨hS, hB⟩)
      · exact Or.inr ⟨hS, hF⟩
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  rw [hu, card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdAF, hdBF⟩),
    card_union_of_disjoint hdAB]

private lemma moveA_props {n : ℕ} (hn : 1 ≤ n) {S : Finset ℕ} (hS : S ∈ DistA n) :
    moveA S ∈ DistB n ∧ sMin (moveA S) > sMin S ∧ sMax (moveA S) = sMax S + 1 ∧
      sTop (moveA S) = sMin S := by
  obtain ⟨hD, hA⟩ := mem_filter.mp hS
  have hne := dist_nonempty hn hD
  have h0 := dist_zero_not_mem hD
  have hs_eq : sMin S = S.min' hne := dif_pos hne
  have hm_eq : sMax S = S.max' hne := dif_pos hne
  have hs_mem : sMin S ∈ S := hs_eq ▸ min'_mem S hne
  have hm_mem : sMax S ∈ S := hm_eq ▸ max'_mem S hne
  have hs_pos : 1 ≤ sMin S := (mem_Icc.mp (mem_powerset.mp (mem_filter.mp hD).1 hs_mem)).1
  have ht_pos : 1 ≤ sTop S := by
    simpa only [sTop, hm_eq] using dist_topRun_pos hn hD
  have ht_le_m : sTop S ≤ sMax S := topRunAux_le S (sMax S)
  have ht_le_c : sTop S ≤ S.card := by
    simpa only [sTop, hm_eq] using dist_card_ge_topRun hn hD
  have hst : sMin S ≤ sTop S := by omega
  have hsm : sMin S ≤ sMax S := hs_eq ▸ hm_eq ▸ min'_le_max' S hne
  have hmin_le : ∀ x ∈ S, sMin S ≤ x := fun x hx ↦ hs_eq ▸ min'_le S x hx
  have hmax_ge : ∀ x ∈ S, x ≤ sMax S := fun x hx ↦ hm_eq ▸ le_max' S x hx
  have hk_mem : sMax S - sMin S + 1 ∈ S :=
    mem_of_sTop S (by omega) (by omega)
  have hk_gt_s : sMin S < sMax S - sMin S + 1 := by
    by_contra hle
    have hkeq : sMax S - sMin S + 1 = sMin S := by
      have := hmin_le _ hk_mem; omega
    have hsub : S ⊆ Ico (sMin S) (sMax S + 1) := fun x hx ↦
      mem_Ico.mpr ⟨hmin_le x hx, Nat.lt_succ_of_le (hmax_ge x hx)⟩
    have hcard_le : S.card ≤ sMin S := calc
      S.card ≤ (Ico (sMin S) (sMax S + 1)).card := card_le_card hsub
      _ = sMax S + 1 - sMin S := Nat.card_Ico _ _
      _ = sMin S := by omega
    omega
  have hm1_not : sMax S + 1 ∉ S := fun hm1 ↦ by
    have := hmax_ge _ hm1; omega
  let S' := moveA S
  have hS'_def : S' = insert (sMax S + 1) ((S.erase (sMin S)).erase (sMax S - sMin S + 1)) := rfl
  have hcard' : S'.card = S.card - 1 := by
    have hk_in : sMax S - sMin S + 1 ∈ S.erase (sMin S) :=
      mem_erase.mpr ⟨by omega, hk_mem⟩
    have hm1_in : sMax S + 1 ∉ (S.erase (sMin S)).erase (sMax S - sMin S + 1) :=
      fun h ↦ hm1_not (mem_of_mem_erase (mem_of_mem_erase h))
    rw [hS'_def, card_insert_of_notMem hm1_in, card_erase_of_mem hk_in,
      card_erase_of_mem hs_mem]
    have : 2 ≤ S.card := by
      have : ({sMin S, sMax S - sMin S + 1} : Finset ℕ) ⊆ S := by
        intro x hx; rcases mem_insert.mp hx with rfl | hx
        · exact hs_mem
        · rw [mem_singleton.mp hx]; exact hk_mem
      have := card_le_card this
      rw [card_pair (by omega)] at this
      exact this
    omega
  have hsum' : S'.sum id = n := by
    have hk_in : sMax S - sMin S + 1 ∈ S.erase (sMin S) :=
      mem_erase.mpr ⟨by omega, hk_mem⟩
    have hm1_in : sMax S + 1 ∉ (S.erase (sMin S)).erase (sMax S - sMin S + 1) :=
      fun h ↦ hm1_not (mem_of_mem_erase (mem_of_mem_erase h))
    have h1 := Finset.add_sum_erase S id hs_mem
    have h2 := Finset.add_sum_erase (S.erase (sMin S)) id hk_in
    rw [hS'_def, sum_insert hm1_in]
    have hsumS : S.sum id = n := (mem_filter.mp hD).2
    change (sMax S + 1) + ((S.erase (sMin S)).erase (sMax S - sMin S + 1)).sum id = n
    change sMin S + (S.erase (sMin S)).sum id = S.sum id at h1
    change (sMax S - sMin S + 1) +
      ((S.erase (sMin S)).erase (sMax S - sMin S + 1)).sum id =
      (S.erase (sMin S)).sum id at h2
    omega
  have hne' : S'.Nonempty := ⟨sMax S + 1, mem_insert_self _ _⟩
  have hD' : S' ∈ Dist n := by
    refine mem_filter.mpr ⟨mem_powerset.mpr fun x hx ↦ ?_, hsum'⟩
    have hx_le : x ≤ n :=
      (Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hx).trans hsum'.le
    rw [hS'_def] at hx
    rcases mem_insert.mp hx with rfl | hx1
    · exact mem_Icc.mpr ⟨by omega, hx_le⟩
    · have hxS := mem_of_mem_erase (mem_of_mem_erase hx1)
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_powerset.mp (mem_filter.mp hD).1 hxS)).1, hx_le⟩
  have hs'_gt : sMin S < sMin S' := by
    rw [show sMin S' = S'.min' hne' from dif_pos hne']
    have hmem :
        S'.min' hne' ∈ insert (sMax S + 1) ((S.erase (sMin S)).erase (sMax S - sMin S + 1)) := by
      rw [← hS'_def]; exact min'_mem S' hne'
    rcases mem_insert.mp hmem with h | h
    · omega
    · obtain ⟨_, h'⟩ := mem_erase.mp h
      obtain ⟨hne_s, hS_in⟩ := mem_erase.mp h'
      have := hmin_le _ hS_in
      omega
  have hm'_eq : sMax S' = sMax S + 1 := by
    rw [show sMax S' = S'.max' hne' from dif_pos hne']
    apply le_antisymm
    · apply max'_le
      intro x hx
      rw [hS'_def] at hx
      rcases mem_insert.mp hx with rfl | hx1
      · exact le_rfl
      · exact Nat.le_succ_of_le (hmax_ge _ (mem_of_mem_erase (mem_of_mem_erase hx1)))
    · exact le_max' S' _ (mem_insert_self _ _)
  have ht'_eq : sTop S' = sMin S := by
    rw [sTop, hm'_eq, topRunAux_eq_iff S' (dist_zero_not_mem hD')]
    refine ⟨by omega, ?_, fun x h1 h2 ↦ ?_⟩
    · rw [show sMax S + 1 - sMin S = sMax S - sMin S + 1 by omega, hS'_def]
      intro hmem
      rcases mem_insert.mp hmem with h | h
      · omega
      · exact (mem_erase.mp h).1 rfl
    · by_cases hx : x = sMax S + 1
      · rw [hx]; exact mem_insert_self _ _
      · have hxS : x ∈ S := mem_of_sTop S (by omega) (by omega)
        exact mem_insert_of_mem (mem_erase.mpr ⟨by omega, mem_erase.mpr ⟨by omega, hxS⟩⟩)
  have hB' : S' ∈ DistB n := by
    refine mem_filter.mpr ⟨hD', ?_⟩
    rw [ht'_eq]
    by_cases heq : sMin S' = sMin S + 1
    · right
      refine ⟨heq, ?_⟩
      have hmem_s1 : sMin S + 1 ∈ S' := by
        have := min'_mem S' hne'
        rwa [← show sMin S' = S'.min' hne' from dif_pos hne', heq] at this
      have hlt_k : sMin S + 1 < sMax S - sMin S + 1 := by
        by_contra hge
        have hne_k : sMin S + 1 ≠ sMax S - sMin S + 1 := by
          intro hkk
          rw [hkk, hS'_def] at hmem_s1
          rcases mem_insert.mp hmem_s1 with h | h
          · omega
          · exact (mem_erase.mp h).1 rfl
        have hbig : sMax S - sMin S + 1 < sMin S + 1 := by omega
        have hmem_s1' := hmem_s1
        rw [hS'_def] at hmem_s1'
        rcases mem_insert.mp hmem_s1' with h | h
        · omega
        · have hxS := mem_of_mem_erase (mem_of_mem_erase h)
          have := hmax_ge _ hxS
          omega
      have hsub : insert (sMin S + 1) (Ioc (sMax S - sMin S + 1) (sMax S + 1)) ⊆ S' := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx2
        · exact hmem_s1
        · obtain ⟨h1, h2⟩ := mem_Ioc.mp hx2
          by_cases hx3 : x = sMax S + 1
          · rw [hx3]; exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_erase.mpr ⟨by omega,
              mem_erase.mpr ⟨by omega, mem_of_sTop S (by omega) (by omega)⟩⟩)
      have hnot_in : sMin S + 1 ∉ Ioc (sMax S - sMin S + 1) (sMax S + 1) := by
        rw [mem_Ioc]; omega
      calc
        sMin S < sMin S + 1 := Nat.lt_succ_self _
        _ = (insert (sMin S + 1) (Ioc (sMax S - sMin S + 1) (sMax S + 1))).card := by
            rw [card_insert_of_notMem hnot_in, Nat.card_Ioc]; omega
        _ ≤ S'.card := card_le_card hsub
    · left; omega
  exact ⟨hB', hs'_gt, hm'_eq, ht'_eq⟩

private lemma moveB_props {n : ℕ} (hn : 1 ≤ n) {S : Finset ℕ} (hS : S ∈ DistB n) :
    moveB S ∈ DistA n ∧ sMin (moveB S) = sTop S ∧ sMax (moveB S) = sMax S - 1 := by
  obtain ⟨hD, hB⟩ := mem_filter.mp hS
  have hne := dist_nonempty hn hD
  have h0 := dist_zero_not_mem hD
  have hs_eq : sMin S = S.min' hne := dif_pos hne
  have hm_eq : sMax S = S.max' hne := dif_pos hne
  have hs_mem : sMin S ∈ S := hs_eq ▸ min'_mem S hne
  have hm_mem : sMax S ∈ S := hm_eq ▸ max'_mem S hne
  have ht_pos : 1 ≤ sTop S := by
    simpa only [sTop, hm_eq] using dist_topRun_pos hn hD
  have ht_le_m : sTop S ≤ sMax S := topRunAux_le S (sMax S)
  have hmin_le : ∀ x ∈ S, sMin S ≤ x := fun x hx ↦ hs_eq ▸ min'_le S x hx
  have hmax_ge : ∀ x ∈ S, x ≤ sMax S := fun x hx ↦ hm_eq ▸ le_max' S x hx
  have hmt_not : sMax S - sTop S ∉ S := not_mem_topRunAux S h0 (sMax S)
  have ht_lt_mt : sTop S < sMax S - sTop S := by
    rcases hB with hlt | ⟨heq, hcard_gt⟩
    · have hsm : sMin S ≤ sMax S - sTop S + 1 := by
        by_contra h
        have hgt : sMax S - sTop S + 1 < sMin S := by omega
        have := mem_of_sTop S (x := sMax S - sTop S + 1) (by omega) (by omega)
        have := hmin_le _ this
        omega
      omega
    · have hnot_sub : ¬ S ⊆ Ioc (sMax S - sTop S) (sMax S) := by
        intro hsub
        have := card_le_card hsub
        rw [Nat.card_Ioc] at this
        omega
      obtain ⟨x, hxS, hxnot⟩ := Finset.not_subset.mp hnot_sub
      have hxle : x ≤ sMax S - sTop S := by
        have := hmax_ge x hxS
        rw [mem_Ioc] at hxnot
        omega
      have hxlt : x < sMax S - sTop S := lt_of_le_of_ne hxle fun h ↦ hmt_not (h ▸ hxS)
      have := hmin_le x hxS
      omega
  have ht_not : sTop S ∉ S := fun hm ↦ by
    have := hmin_le _ hm; omega
  let S' := moveB S
  have hS'_def : S' = insert (sTop S) (insert (sMax S - sTop S) (S.erase (sMax S))) := rfl
  have hmt_not_e : sMax S - sTop S ∉ S.erase (sMax S) := fun h ↦ hmt_not (mem_of_mem_erase h)
  have ht_not_i : sTop S ∉ insert (sMax S - sTop S) (S.erase (sMax S)) := by
    rw [mem_insert]; push Not; exact ⟨by omega, fun h ↦ ht_not (mem_of_mem_erase h)⟩
  have hcard' : S'.card = S.card + 1 := by
    rw [hS'_def, card_insert_of_notMem ht_not_i, card_insert_of_notMem hmt_not_e,
      card_erase_of_mem hm_mem]
    have : 1 ≤ S.card := card_pos.mpr hne
    omega
  have hsum' : S'.sum id = n := by
    have h1 := Finset.add_sum_erase S id hm_mem
    have hsumS : S.sum id = n := (mem_filter.mp hD).2
    rw [hS'_def, sum_insert ht_not_i, sum_insert hmt_not_e]
    change sTop S + ((sMax S - sTop S) + (S.erase (sMax S)).sum id) = n
    change sMax S + (S.erase (sMax S)).sum id = S.sum id at h1
    omega
  have hne' : S'.Nonempty := ⟨sTop S, mem_insert_self _ _⟩
  have hD' : S' ∈ Dist n := by
    refine mem_filter.mpr ⟨mem_powerset.mpr fun x hx ↦ ?_, hsum'⟩
    have hx_le : x ≤ n :=
      (Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hx).trans hsum'.le
    rw [hS'_def] at hx
    rcases mem_insert.mp hx with rfl | hx1
    · exact mem_Icc.mpr ⟨ht_pos, hx_le⟩
    · rcases mem_insert.mp hx1 with rfl | hx2
      · exact mem_Icc.mpr ⟨by omega, hx_le⟩
      · exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_powerset.mp (mem_filter.mp hD).1
          (mem_of_mem_erase hx2))).1, hx_le⟩
  have hs'_eq : sMin S' = sTop S := by
    rw [show sMin S' = S'.min' hne' from dif_pos hne']
    apply le_antisymm
    · exact min'_le S' _ (mem_insert_self _ _)
    · apply le_min'
      intro x hx
      rw [hS'_def] at hx
      rcases mem_insert.mp hx with rfl | hx1
      · exact le_rfl
      · rcases mem_insert.mp hx1 with rfl | hx2
        · omega
        · have := hmin_le _ (mem_of_mem_erase hx2); omega
  have hm1_mem : sMax S - 1 ∈ S' := by
    by_cases ht1 : sTop S = 1
    · rw [show sMax S - 1 = sMax S - sTop S by omega]
      exact mem_insert_of_mem (mem_insert_self _ _)
    · have : sMax S - 1 ∈ S := mem_of_sTop S (by omega) (by omega)
      exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨by omega, this⟩))
  have hm'_eq : sMax S' = sMax S - 1 := by
    rw [show sMax S' = S'.max' hne' from dif_pos hne']
    apply le_antisymm
    · apply max'_le
      intro x hx
      rw [hS'_def] at hx
      rcases mem_insert.mp hx with rfl | hx1
      · omega
      · rcases mem_insert.mp hx1 with rfl | hx2
        · omega
        · obtain ⟨hne_m, hxS⟩ := mem_erase.mp hx2
          have := hmax_ge _ hxS
          omega
    · exact le_max' S' _ hm1_mem
  have ht'_ge : sTop S ≤ sTop S' := by
    by_contra hlt
    have hlt' : sTop S' < sTop S := by omega
    have hle' : sTop S' ≤ sMax S - 1 := by
      rw [sTop, hm'_eq]; exact topRunAux_le S' (sMax S - 1)
    have hnot' : sMax S - 1 - sTop S' ∉ S' := by
      rw [sTop, hm'_eq]; exact not_mem_topRunAux S' (dist_zero_not_mem hD') (sMax S - 1)
    apply hnot'
    by_cases heq : sMax S - 1 - sTop S' = sMax S - sTop S
    · rw [heq]; exact mem_insert_of_mem (mem_insert_self _ _)
    · have hxS : sMax S - 1 - sTop S' ∈ S := mem_of_sTop S (by omega) (by omega)
      exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨by omega, hxS⟩))
  have hA' : S' ∈ DistA n := by
    refine mem_filter.mpr ⟨hD', ?_⟩
    rw [hs'_eq]
    by_cases heq : sTop S = sTop S'
    · right
      refine ⟨heq, ?_⟩
      have ht_le_c : sTop S ≤ S.card := by
        simpa only [sTop, hm_eq] using dist_card_ge_topRun hn hD
      omega
    · left; omega
  exact ⟨hA', hs'_eq, hm'_eq⟩

private lemma card_DistA_eq_DistB {n : ℕ} (hn : 1 ≤ n) :
    (DistA n).card = (DistB n).card := by
  refine Finset.card_nbij' moveA moveB ?_ ?_ ?_ ?_
  · intro S hS; exact mem_coe.mpr (moveA_props hn (mem_coe.mp hS)).1
  · intro S hS; exact mem_coe.mpr (moveB_props hn (mem_coe.mp hS)).1
  · intro S hS
    have hSA : S ∈ DistA n := mem_coe.mp hS
    obtain ⟨hB', _, hm'_eq, ht'_eq⟩ := moveA_props hn hSA
    obtain ⟨hD, hA⟩ := mem_filter.mp hSA
    have hne := dist_nonempty hn hD
    have hs_eq : sMin S = S.min' hne := dif_pos hne
    have hm_eq : sMax S = S.max' hne := dif_pos hne
    have hs_mem : sMin S ∈ S := hs_eq ▸ min'_mem S hne
    have hs_pos : 1 ≤ sMin S := (mem_Icc.mp (mem_powerset.mp (mem_filter.mp hD).1 hs_mem)).1
    have hsm : sMin S ≤ sMax S := hs_eq ▸ hm_eq ▸ min'_le_max' S hne
    have ht_le_m : sTop S ≤ sMax S := topRunAux_le S (sMax S)
    have ht_le_c : sTop S ≤ S.card := by
      simpa only [sTop, hm_eq] using dist_card_ge_topRun hn hD
    have hst : sMin S ≤ sTop S := by omega
    have hk_mem : sMax S - sMin S + 1 ∈ S :=
      mem_of_sTop S (by omega) (by omega)
    have hm1_not : sMax S + 1 ∉ S := fun hm1 ↦ by
      have : sMax S + 1 ≤ S.max' hne := le_max' S _ hm1
      omega
    have hm1_not_e : sMax S + 1 ∉ (S.erase (sMin S)).erase (sMax S - sMin S + 1) :=
      fun h ↦ hm1_not (mem_of_mem_erase (mem_of_mem_erase h))
    dsimp only [moveB]
    rw [ht'_eq, hm'_eq]
    dsimp only [moveA]
    rw [show sMax S + 1 - sMin S = sMax S - sMin S + 1 by omega, erase_insert hm1_not_e]
    ext x
    simp only [mem_insert, mem_erase]
    constructor
    · rintro (rfl | rfl | ⟨_, _, hx⟩)
      · exact hs_mem
      · exact hk_mem
      · exact hx
    · intro hx
      by_cases h1 : x = sMin S
      · exact Or.inl h1
      · by_cases h2 : x = sMax S - sMin S + 1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨h2, h1, hx⟩)
  · intro S hS
    have hSB : S ∈ DistB n := mem_coe.mp hS
    obtain ⟨_, hs'_eq, hm'_eq⟩ := moveB_props hn hSB
    obtain ⟨hD, hB⟩ := mem_filter.mp hSB
    have hne := dist_nonempty hn hD
    have h0 := dist_zero_not_mem hD
    have hs_eq : sMin S = S.min' hne := dif_pos hne
    have hm_eq : sMax S = S.max' hne := dif_pos hne
    have hm_mem : sMax S ∈ S := hm_eq ▸ max'_mem S hne
    have ht_pos : 1 ≤ sTop S := by
      simpa only [sTop, hm_eq] using dist_topRun_pos hn hD
    have ht_le_m : sTop S ≤ sMax S := topRunAux_le S (sMax S)
    have hmin_le : ∀ x ∈ S, sMin S ≤ x := fun x hx ↦ hs_eq ▸ min'_le S x hx
    have hmax_ge : ∀ x ∈ S, x ≤ sMax S := fun x hx ↦ hm_eq ▸ le_max' S x hx
    have hmt_not : sMax S - sTop S ∉ S := not_mem_topRunAux S h0 (sMax S)
    have ht_lt_mt : sTop S < sMax S - sTop S := by
      rcases hB with hlt | ⟨heq, hcard_gt⟩
      · have hsm : sMin S ≤ sMax S - sTop S + 1 := by
          by_contra h
          have := mem_of_sTop S (x := sMax S - sTop S + 1) (by omega) (by omega)
          have := hmin_le _ this
          omega
        omega
      · have hnot_sub : ¬ S ⊆ Ioc (sMax S - sTop S) (sMax S) := by
          intro hsub
          have := card_le_card hsub
          rw [Nat.card_Ioc] at this
          omega
        obtain ⟨x, hxS, hxnot⟩ := Finset.not_subset.mp hnot_sub
        rw [mem_Ioc] at hxnot
        have hxle : x ≤ sMax S - sTop S := by have := hmax_ge x hxS; omega
        have hxlt : x < sMax S - sTop S := lt_of_le_of_ne hxle fun h ↦ hmt_not (h ▸ hxS)
        have := hmin_le x hxS
        omega
    have ht_not : sTop S ∉ S := fun hm ↦ by have := hmin_le _ hm; omega
    dsimp only [moveA]
    rw [hm'_eq, hs'_eq]
    dsimp only [moveB]
    rw [show sMax S - 1 + 1 = sMax S by omega,
      show sMax S - 1 - sTop S + 1 = sMax S - sTop S by omega]
    ext x
    simp only [mem_insert, mem_erase]
    constructor
    · rintro (rfl | ⟨_, _, rfl | rfl | ⟨_, hx⟩⟩)
      · exact hm_mem
      · contradiction
      · contradiction
      · exact hx
    · intro hx
      by_cases h1 : x = sMax S
      · exact Or.inl h1
      · exact Or.inr ⟨fun h ↦ hmt_not (h ▸ hx), fun h ↦ ht_not (h ▸ hx),
          Or.inr (Or.inr ⟨h1, hx⟩)⟩

private lemma sum_Ico_double (t : ℕ) : 2 * (Ico t (2 * t)).sum id = t * (3 * t - 1) := by
  have h : (Ico t (2 * t)).sum id = ∑ i ∈ range t, (t + i) := by
    refine Finset.sum_nbij (fun x ↦ x - t) ?_ ?_ ?_ ?_
    · intro x hx; rw [mem_Ico] at hx; rw [mem_range]; omega
    · intro x hx y hy hxy; rw [mem_coe, mem_Ico] at hx hy; dsimp only at hxy; omega
    · intro i hi; rw [mem_coe, mem_range] at hi
      exact ⟨t + i, mem_coe.mpr (mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
    · intro x hx; rw [mem_Ico] at hx; change x = t + (x - t); omega
  rw [h, sum_add_distrib, sum_const, card_range, smul_eq_mul]
  have hr := Finset.sum_range_id_mul_two t
  have h2s : 2 * ∑ i ∈ range t, i = t * (t - 1) := by rw [mul_comm]; exact hr
  cases t with
  | zero => simp
  | succ k =>
    have hs1 : k + 1 - 1 = k := by omega
    have hs2 : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
    rw [hs1] at h2s; rw [hs2]; linarith

private lemma sum_Ico_double_succ (t : ℕ) :
    2 * (Ico (t + 1) (2 * t + 1)).sum id = t * (3 * t + 1) := by
  have h : (Ico (t + 1) (2 * t + 1)).sum id = ∑ i ∈ range t, (t + 1 + i) := by
    refine Finset.sum_nbij (fun x ↦ x - (t + 1)) ?_ ?_ ?_ ?_
    · intro x hx; rw [mem_Ico] at hx; rw [mem_range]; omega
    · intro x hx y hy hxy; rw [mem_coe, mem_Ico] at hx hy; dsimp only at hxy; omega
    · intro i hi; rw [mem_coe, mem_range] at hi
      exact ⟨t + 1 + i, mem_coe.mpr (mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
    · intro x hx; rw [mem_Ico] at hx; change x = t + 1 + (x - (t + 1)); omega
  rw [h, sum_add_distrib, sum_const, card_range, smul_eq_mul]
  have hr := Finset.sum_range_id_mul_two t
  have h2s : 2 * ∑ i ∈ range t, i = t * (t - 1) := by rw [mul_comm]; exact hr
  cases t with
  | zero => simp
  | succ k =>
    have hs1 : k + 1 - 1 = k := by omega
    rw [hs1] at h2s; linarith

private lemma distFix_char {n : ℕ} (hn : 1 ≤ n) {S : Finset ℕ} (hS : S ∈ DistFix n) :
    ∃ m : ℤ, 2 * (n : ℤ) = m * (3 * m - 1) ∧
      ((0 < m ∧ S = Ico m.toNat (2 * m.toNat)) ∨
        (m < 0 ∧ S = Ico ((-m).toNat + 1) (2 * (-m).toNat + 1))) := by
  obtain ⟨hD, hF⟩ := mem_filter.mp hS
  have hne := dist_nonempty hn hD
  have hs_eq : sMin S = S.min' hne := dif_pos hne
  have hm_eq : sMax S = S.max' hne := dif_pos hne
  have ht_pos : 1 ≤ sTop S := by simpa only [sTop, hm_eq] using dist_topRun_pos hn hD
  have ht_le_m : sTop S ≤ sMax S := topRunAux_le S (sMax S)
  have hsub_run : Ioc (sMax S - sTop S) (sMax S) ⊆ S := fun x hx ↦
    mem_of_topRunAux S (mem_Ioc.mp hx).1 (mem_Ioc.mp hx).2
  have hcard_run : (Ioc (sMax S - sTop S) (sMax S)).card = sTop S := by
    rw [Nat.card_Ioc]; omega
  rcases hF with ⟨hst, hcs⟩ | ⟨hst, hct⟩
  · have hSeq : S = Ioc (sMax S - sTop S) (sMax S) :=
      (eq_of_subset_of_card_le hsub_run (by rw [hcard_run]; omega)).symm
    have hmin_run : sMin S = sMax S - sTop S + 1 := by
      rw [hs_eq]
      apply le_antisymm
      · exact min'_le S _ (hsub_run (mem_Ioc.mpr ⟨by omega, by omega⟩))
      · apply le_min'; intro x hx; rw [hSeq, mem_Ioc] at hx; omega
    have hm_val : sMax S = 2 * sTop S - 1 := by omega
    have hIco : S = Ico (sTop S) (2 * sTop S) := by
      nth_rw 1 [hSeq]; ext x; simp only [mem_Ioc, mem_Ico]; omega
    have hsum : n = (Ico (sTop S) (2 * sTop S)).sum id := by
      rw [← hIco]; exact (mem_filter.mp hD).2.symm
    have h2sum : 2 * n = sTop S * (3 * sTop S - 1) := by
      rw [hsum]; exact sum_Ico_double (sTop S)
    refine ⟨(sTop S : ℤ), ?_, Or.inl ⟨by omega, by simpa using hIco⟩⟩
    have hc : 2 * (n : ℤ) = (sTop S : ℤ) * ((3 * sTop S - 1 : ℕ) : ℤ) := by exact_mod_cast h2sum
    rw [hc]; congr 1; omega
  · have hSeq : S = Ioc (sMax S - sTop S) (sMax S) :=
      (eq_of_subset_of_card_le hsub_run (by rw [hcard_run]; omega)).symm
    have hmin_run : sMin S = sMax S - sTop S + 1 := by
      rw [hs_eq]
      apply le_antisymm
      · exact min'_le S _ (hsub_run (mem_Ioc.mpr ⟨by omega, by omega⟩))
      · apply le_min'; intro x hx; rw [hSeq, mem_Ioc] at hx; omega
    have hm_val : sMax S = 2 * sTop S := by omega
    have hIco : S = Ico (sTop S + 1) (2 * sTop S + 1) := by
      nth_rw 1 [hSeq]; ext x; simp only [mem_Ioc, mem_Ico]; omega
    have hsum : n = (Ico (sTop S + 1) (2 * sTop S + 1)).sum id := by
      rw [← hIco]; exact (mem_filter.mp hD).2.symm
    have h2sum : 2 * n = sTop S * (3 * sTop S + 1) := by
      rw [hsum]; exact sum_Ico_double_succ (sTop S)
    refine ⟨-(sTop S : ℤ), ?_, Or.inr ⟨by omega, by simpa using hIco⟩⟩
    have hc : 2 * (n : ℤ) = (sTop S : ℤ) * (3 * (sTop S : ℤ) + 1) := by exact_mod_cast h2sum
    linarith

open scoped Classical in
private lemma distFix_card_eq (n : ℕ) (hn : 1 ≤ n) :
    (DistFix n).card = if isPent n then 1 else 0 := by
  by_cases hp : isPent n
  · rw [if_pos hp]
    obtain ⟨m, hm⟩ := hp
    have hmne : m ≠ 0 := by rintro rfl; simp at hm; omega
    let S₀ : Finset ℕ :=
      if 0 < m then Ico m.toNat (2 * m.toNat)
      else Ico ((-m).toNat + 1) (2 * (-m).toNat + 1)
    have hS₀ : S₀ ∈ DistFix n := by
      have hcard : S₀.card = (if 0 < m then m.toNat else (-m).toNat) := by
        dsimp [S₀]; split_ifs <;> simp [Nat.card_Ico] <;> omega
      have hsum : S₀.sum id = n := by
        dsimp [S₀]
        split_ifs with hpos
        · have ht := sum_Ico_double m.toNat
          have hcast : 2 * (((Ico m.toNat (2 * m.toNat)).sum id : ℕ) : ℤ) =
              m * (3 * m - 1) := by
            have : ((m.toNat : ℕ) : ℤ) = m := by omega
            have hc : 2 * (((Ico m.toNat (2 * m.toNat)).sum id : ℕ) : ℤ) =
                (m.toNat : ℤ) * ((3 * m.toNat - 1 : ℕ) : ℤ) := by exact_mod_cast ht
            rw [hc, this]; congr 1; omega
          have h := hcast.trans hm.symm
          exact_mod_cast (mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0) h)
        · let t := (-m).toNat
          have ht := sum_Ico_double_succ t
          have hcast : 2 * (((Ico (t + 1) (2 * t + 1)).sum id : ℕ) : ℤ) = m * (3 * m - 1) := by
            have : ((t : ℕ) : ℤ) = -m := by omega
            have hc : 2 * (((Ico (t + 1) (2 * t + 1)).sum id : ℕ) : ℤ) =
                (t : ℤ) * (3 * (t : ℤ) + 1) := by exact_mod_cast ht
            rw [hc, this]; ring
          have h := hcast.trans hm.symm
          exact_mod_cast (mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0) h)
      have hD₀ : S₀ ∈ Dist n := by
        refine mem_filter.mpr ⟨mem_powerset.mpr fun x hx ↦ ?_, hsum⟩
        have hxle : x ≤ n :=
          (Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hx).trans hsum.le
        dsimp [S₀] at hx
        split_ifs at hx <;> rw [mem_Ico] at hx <;> exact mem_Icc.mpr ⟨by omega, hxle⟩
      have hne₀ := dist_nonempty hn hD₀
      refine mem_filter.mpr ⟨hD₀, ?_⟩
      dsimp [S₀] at hcard hne₀ ⊢
      split_ifs with hpos
      · left
        rw [if_pos hpos] at hne₀
        have ht : 1 ≤ m.toNat := by omega
        have hmin0 : sMin (Ico m.toNat (2 * m.toNat)) = m.toNat := by
          rw [sMin, dif_pos hne₀]
          apply le_antisymm
          · exact min'_le _ _ (mem_Ico.mpr ⟨le_rfl, by omega⟩)
          · apply le_min'; intro x hx; exact (mem_Ico.mp hx).1
        have hmax0 : sMax (Ico m.toNat (2 * m.toNat)) = 2 * m.toNat - 1 := by
          rw [sMax, dif_pos hne₀]
          apply le_antisymm
          · apply max'_le; intro x hx; rw [mem_Ico] at hx; omega
          · exact le_max' _ _ (mem_Ico.mpr ⟨by omega, by omega⟩)
        have htop0 : sTop (Ico m.toNat (2 * m.toNat)) = m.toNat := by
          rw [sTop, hmax0, topRunAux_eq_iff _ (by rw [mem_Ico]; omega)]
          refine ⟨by omega, ?_, fun x h1 h2 ↦ mem_Ico.mpr ⟨by omega, by omega⟩⟩
          rw [mem_Ico]; omega
        rw [hmin0, htop0]; exact ⟨rfl, by simpa [hpos] using hcard⟩
      · right
        rw [if_neg hpos] at hne₀
        let t := (-m).toNat
        have ht : 1 ≤ t := by omega
        have hmin0 : sMin (Ico (t + 1) (2 * t + 1)) = t + 1 := by
          rw [sMin, dif_pos hne₀]
          apply le_antisymm
          · exact min'_le _ _ (mem_Ico.mpr ⟨le_rfl, by omega⟩)
          · apply le_min'; intro x hx; exact (mem_Ico.mp hx).1
        have hmax0 : sMax (Ico (t + 1) (2 * t + 1)) = 2 * t := by
          rw [sMax, dif_pos hne₀]
          apply le_antisymm
          · apply max'_le; intro x hx; rw [mem_Ico] at hx; omega
          · exact le_max' _ _ (mem_Ico.mpr ⟨by omega, by omega⟩)
        have htop0 : sTop (Ico (t + 1) (2 * t + 1)) = t := by
          rw [sTop, hmax0, topRunAux_eq_iff _ (by rw [mem_Ico]; omega)]
          refine ⟨by omega, ?_, fun x h1 h2 ↦ mem_Ico.mpr ⟨by omega, by omega⟩⟩
          rw [mem_Ico]; omega
        rw [hmin0, htop0]; exact ⟨rfl, by simpa [hpos] using hcard⟩
    have heq : DistFix n = {S₀} := by
      ext S
      simp only [mem_singleton]
      constructor
      · intro hS
        obtain ⟨m', hm', hcase⟩ := distFix_char hn hS
        have hmeq : m' = m := pent_int_unique (hm'.symm.trans hm)
        subst hmeq
        dsimp [S₀]
        rcases hcase with ⟨hpos, h⟩ | ⟨hneg, h⟩
        · simp [hpos, h]
        · simp [not_lt.mpr hneg.le, h]
      · rintro rfl; exact hS₀
    rw [heq, card_singleton]
  · rw [if_neg hp, card_eq_zero, eq_empty_iff_forall_notMem]
    intro S hS
    obtain ⟨m, hm, _⟩ := distFix_char hn hS
    exact hp ⟨m, hm⟩

open scoped Classical in
private lemma Etrunc_coeff_eq_Phi {N n : ℕ} (hn : n ≤ N) :
    (Etrunc N).coeff n = Φ.coeff n := by
  rw [Etrunc_coeff, Φ, PowerSeries.coeff_mk]
  have hdist : (Icc 1 N).powerset.filter (fun S ↦ S.sum id = n) = Dist n := by
    ext S
    simp only [Dist, mem_filter, mem_powerset]
    constructor
    · rintro ⟨hsub, hsum⟩
      refine ⟨fun x hx ↦ ?_, hsum⟩
      have hx1 := (mem_Icc.mp (hsub hx)).1
      have hxn : x ≤ n :=
        (Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hx).trans hsum.le
      exact mem_Icc.mpr ⟨hx1, hxn⟩
    · rintro ⟨hsub, hsum⟩
      exact ⟨fun x hx ↦ mem_Icc.mpr ⟨(mem_Icc.mp (hsub hx)).1,
        (mem_Icc.mp (hsub hx)).2.trans hn⟩, hsum⟩
  rw [hdist]
  cases n with
  | zero =>
    have hD0 : Dist 0 = {∅} := by
      ext S
      simp only [Dist, mem_filter, mem_powerset, mem_singleton]
      constructor
      · rintro ⟨hsub, _⟩
        exact eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
          have := mem_Icc.mp (hsub hx); omega
      · rintro rfl; simp
    have hp0 : isPent 0 := ⟨0, by simp⟩
    simp [hD0, hp0]
  | succ k =>
    have hk : 1 ≤ k + 1 := Nat.succ_pos k
    rw [dist_card_split hk, card_DistA_eq_DistB hk, distFix_card_eq (k + 1) hk]
    rw [show (DistB (k + 1)).card + (DistB (k + 1)).card +
        (if isPent (k + 1) then 1 else 0) =
        2 * (DistB (k + 1)).card + (if isPent (k + 1) then 1 else 0) by ring]
    rw [Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by rfl, zero_mul, zero_add]
    split_ifs <;> simp

open scoped Classical in
private lemma Phi_mul_Pseries : Φ * Pseries = 1 := by
  ext n
  have heq : (Φ * Pseries).coeff n = (Etrunc n * Ptrunc n).coeff n := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have hsum : ab.1 + ab.2 = n := HasAntidiagonal.mem_antidiagonal.mp hab
    rw [Etrunc_coeff_eq_Phi (by omega), Ptrunc_coeff_eq_P (by omega)]
  rw [heq, Etrunc_mul_Ptrunc]

/- ### Elementary divisor bound -/

private def S_small : Finset ℕ := {2, 3, 5, 7, 11, 13}

private lemma pow4_le_41_mul_two_pow (e : ℕ) : (e + 1) ^ 4 ≤ 41 * 2 ^ e := by
  by_cases h : e ≤ 6
  · interval_cases e <;> norm_num
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show 6 ≤ e by omega)
    clear h
    induction d with
    | zero => norm_num
    | succ d ih =>
      have h1 : (6 + (d + 1) + 1) ^ 4 ≤ 2 * (6 + d + 1) ^ 4 := by
        have hgap : 2 * (d + 7) ^ 4 =
            (d + 8) ^ 4 + (d ^ 4 + 24 * d ^ 3 + 204 * d ^ 2 + 696 * d + 706) := by ring
        rw [show 6 + d + 1 = d + 7 by omega, show 6 + (d + 1) + 1 = d + 8 by omega]
        omega
      calc
        (6 + (d + 1) + 1) ^ 4 ≤ 2 * (6 + d + 1) ^ 4 := h1
        _ ≤ 2 * (41 * 2 ^ (6 + d)) := Nat.mul_le_mul_left 2 ih
        _ = 41 * 2 ^ (6 + (d + 1)) := by
            rw [show 6 + (d + 1) = (6 + d) + 1 by omega, pow_succ]; ring

private lemma pow4_le_16_pow (e : ℕ) : (e + 1) ^ 4 ≤ 16 ^ e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    have hle : e + 2 ≤ 2 * (e + 1) := by omega
    calc
      (e + 1 + 1) ^ 4 ≤ (2 * (e + 1)) ^ 4 := Nat.pow_le_pow_left hle 4
      _ = 16 * (e + 1) ^ 4 := by ring
      _ ≤ 16 * 16 ^ e := Nat.mul_le_mul_left 16 ih
      _ = 16 ^ (e + 1) := by rw [pow_succ]; ring

private lemma sixteen_le_of_prime_not_small {p : ℕ} (hp : p.Prime) (hn : p ∉ S_small) :
    16 ≤ p := by
  by_contra h
  have hlt : p ≤ 15 := by omega
  interval_cases p <;> simp_all [S_small] <;> norm_num at hp

private lemma card_divisors_pow4_aux (m : ℕ) (hm : m ≠ 0) :
    m.divisors.card ^ 4 ≤ (∏ p ∈ m.primeFactors with p ∈ S_small, 41) * m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h1 : m = 1
    · subst h1; simp
    have hm_gt : 1 < m := by omega
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime h1
    have hpm : p ∣ m := Nat.minFac_dvd m
    let e := m.factorization p
    have he_pos : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp hm hpm
    have hdvd : p ^ e ∣ m := Nat.ordProj_dvd m p
    let q := m / p ^ e
    have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
    have hmul : p ^ e * q = m := Nat.mul_div_cancel' hdvd
    have hq_ne : q ≠ 0 := by intro hz; rw [hz, mul_zero] at hmul; exact hm hmul.symm
    have hp_not_q : ¬ p ∣ q := by
      intro hdpq
      have hbad : p ^ (e + 1) ∣ m := by
        rw [← hmul, pow_succ]
        exact mul_dvd_mul_left (p ^ e) hdpq
      have hle := (hp.pow_dvd_iff_le_factorization hm).mp hbad
      omega
    have hcop : (p ^ e).Coprime q := hp.coprime_iff_not_dvd.mpr hp_not_q |>.pow_left e
    have hcard_mul : m.divisors.card = (e + 1) * q.divisors.card := by
      rw [← hmul, hcop.card_divisors_mul, Nat.divisors_prime_pow hp, card_map, card_range]
    have hq_lt : q < m := by
      have : 2 ≤ p ^ e := calc
        2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he_pos
      have h2q : 2 * q ≤ p ^ e * q := Nat.mul_le_mul_right q this
      have hqpos : 0 < q := Nat.pos_of_ne_zero hq_ne
      omega
    have hpf : m.primeFactors = insert p q.primeFactors := by
      rw [← hmul, Nat.primeFactors_mul hpe_pos.ne' hq_ne,
        Nat.primeFactors_prime_pow (by omega : e ≠ 0) hp]
      simp
    have hp_not_pf : p ∉ q.primeFactors := fun h ↦
      hp_not_q (Nat.dvd_of_mem_primeFactors h)
    have hprod_eq : (∏ r ∈ m.primeFactors with r ∈ S_small, 41) =
        (if p ∈ S_small then 41 else 1) * (∏ r ∈ q.primeFactors with r ∈ S_small, 41) := by
      rw [hpf, filter_insert]
      split_ifs with hs
      · rw [prod_insert (by simp [hp_not_pf])]
      · simp
    have hfac : (e + 1) ^ 4 ≤ (if p ∈ S_small then 41 else 1) * p ^ e := by
      split_ifs with hs
      · exact (pow4_le_41_mul_two_pow e).trans
          (Nat.mul_le_mul_left 41 (Nat.pow_le_pow_left hp.two_le e))
      · rw [one_mul]
        exact (pow4_le_16_pow e).trans
          (Nat.pow_le_pow_left (sixteen_le_of_prime_not_small hp hs) e)
    calc
      m.divisors.card ^ 4 = (e + 1) ^ 4 * q.divisors.card ^ 4 := by rw [hcard_mul, mul_pow]
      _ ≤ ((if p ∈ S_small then 41 else 1) * p ^ e) *
          ((∏ r ∈ q.primeFactors with r ∈ S_small, 41) * q) :=
          Nat.mul_le_mul hfac (ih q hq_lt hq_ne)
      _ = ((if p ∈ S_small then 41 else 1) * ∏ r ∈ q.primeFactors with r ∈ S_small, 41) *
          (p ^ e * q) := by ring
      _ = (∏ r ∈ m.primeFactors with r ∈ S_small, 41) * m := by rw [hprod_eq, hmul]

private lemma divisors_card_pow4_le {m : ℕ} (hm : m ≠ 0) :
    m.divisors.card ^ 4 ≤ 41 ^ 6 * m := by
  have hsub : m.primeFactors.filter (· ∈ S_small) ⊆ S_small := fun x hx ↦ (mem_filter.mp hx).2
  have hprod : (∏ p ∈ m.primeFactors with p ∈ S_small, 41) ≤ 41 ^ 6 := calc
    (∏ p ∈ m.primeFactors with p ∈ S_small, 41)
        ≤ ∏ _p ∈ S_small, 41 :=
          Finset.prod_le_prod_of_subset_of_one_le' hsub fun _ _ _ ↦ by norm_num
    _ = 41 ^ S_small.card := by simp
    _ = 41 ^ 6 := rfl
  exact (card_divisors_pow4_aux m hm).trans (Nat.mul_le_mul_right m hprod)

/- ### Main proof of `H1` -/

open scoped Classical in
private lemma h1_proof : OMA.R_PartitionParity_parkin_shanks_R2_H2_R2.H1 := by
  intro k
  by_cases hk0 : k = 0
  · refine ⟨0, fun L _ F _ _ c ↦ ?_⟩
    subst hk0; simp
  refine ⟨2000000 * k ^ 2 + 2, fun L hL F hF0 hFdeg c ↦ ?_⟩
  have hL2 : 2 ≤ L := by omega
  have hLpos : 0 < L := by omega
  let P : PowerSeries (ZMod 2) := Pseries
  let T : Finset ℕ := (Ico (2 * L ^ 3 - 2) (24 * (L ^ 3) ^ 2)).filter fun n ↦ (F * P).coeff n ≠ c
  show k * (2 * L + 1) ≤ T.card
  let Q : PowerSeries (ZMod 2) := F * P
  let H : PowerSeries (ZMod 2) := (1 + PowerSeries.X) * Q + PowerSeries.C c
  have hF0_one : F.coeff 0 = 1 := zmod2_eq_one_of_ne_zero hF0
  have hP0_one : P.coeff 0 = 1 := by
    have h0 : P.coeff 0 = (Fintype.card (Nat.Partition 0) : ZMod 2) := by
      simp [P, Pseries]
    have hc : Fintype.card (Nat.Partition 0) = 1 := by
      rw [← Finset.card_univ]
      have : (Finset.univ : Finset (Nat.Partition 0)) = {⟨0, by simp, by simp⟩} := by
        ext p
        simp only [mem_univ, mem_singleton, true_iff]
        apply Nat.Partition.ext
        exact Multiset.eq_zero_of_forall_notMem fun x hx ↦ by
          have hle := Multiset.le_sum_of_mem hx
          have hpos := p.parts_pos hx
          have hsum := p.parts_sum
          omega
      rw [this, card_singleton]
    rw [h0, hc]; simp
  have hQ0 : Q.coeff 0 = 1 := by
    have := PowerSeries.coeff_mul 0 F P
    simpa [Q, hF0_one, hP0_one] using this
  have hH0 : H.coeff 0 = 1 + c := by
    rw [show H = (1 + PowerSeries.X) * Q + PowerSeries.C c from rfl,
      map_add, coeff_one_add_X_mul, PowerSeries.coeff_C]
    simp [hQ0]
  have hHr : ∀ r : ℕ, 1 ≤ r → H.coeff r = Q.coeff r + Q.coeff (r - 1) := by
    intro r hr
    rw [show H = (1 + PowerSeries.X) * Q + PowerSeries.C c from rfl,
      map_add, coeff_one_add_X_mul, PowerSeries.coeff_C, if_pos hr, if_neg (by omega), add_zero]
  let S : Finset ℕ := (Ico (2 * L ^ 3 - 1) (24 * (L ^ 3) ^ 2)).filter fun r ↦ H.coeff r ≠ 0
  have hS_sub : S ⊆ T ∪ T.image (· + 1) := by
    intro r hr
    obtain ⟨hrI, hrH⟩ := mem_filter.mp hr
    obtain ⟨hr1, hr2⟩ := mem_Ico.mp hrI
    have hr_pos : 1 ≤ r := by
      have : 8 ≤ L ^ 3 := calc 8 = 2 ^ 3 := by norm_num
        _ ≤ L ^ 3 := Nat.pow_le_pow_left hL2 3
      omega
    rw [hHr r hr_pos] at hrH
    have hor : Q.coeff r ≠ c ∨ Q.coeff (r - 1) ≠ c := by
      by_contra h
      push Not at h
      exact hrH (by rw [h.1, h.2, zmod2_add_self])
    rw [mem_union]
    rcases hor with h1 | h2
    · left; exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, hr2⟩, h1⟩
    · right
      exact mem_image.mpr ⟨r - 1, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, h2⟩, by omega⟩
  have hS_card : S.card ≤ 2 * T.card := calc
    S.card ≤ (T ∪ T.image (· + 1)).card := card_le_card hS_sub
    _ ≤ T.card + (T.image (· + 1)).card := card_union_le _ _
    _ ≤ T.card + T.card := Nat.add_le_add_left card_image_le _
    _ = 2 * T.card := by ring
  have hHPhi : H * Φ = (1 + PowerSeries.X) * F + PowerSeries.C c * Φ := by
    calc
      H * Φ = ((1 + PowerSeries.X) * (F * P) + PowerSeries.C c) * Φ := rfl
      _ = (1 + PowerSeries.X) * F * (Φ * P) + PowerSeries.C c * Φ := by ring
      _ = (1 + PowerSeries.X) * F * 1 + PowerSeries.C c * Φ := by
          rw [show Φ * P = 1 from Phi_mul_Pseries]
      _ = (1 + PowerSeries.X) * F + PowerSeries.C c * Φ := by rw [mul_one]
  let I : Finset ℕ := Ico (L ^ 3) (4 * L ^ 3)
  have hL3_ge : 8 ≤ L ^ 3 := calc
    8 = 2 ^ 3 := by norm_num
    _ ≤ L ^ 3 := Nat.pow_le_pow_left hL2 3
  have hex : ∀ i ∈ I, ∃ r ∈ S,
      ∃ a b : ℕ, 1 ≤ a ∧ a * b = 2 * r ∧ 3 * a + b = 6 * i - 1 := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := mem_Ico.mp hi
    let g := i * (3 * i - 1) / 2
    have h2g := two_mul_pent_nat i
    have h3i : 3 * L ^ 3 - 1 ≤ 3 * i - 1 := by omega
    have hmul1 : L ^ 3 * (3 * L ^ 3 - 1) ≤ i * (3 * i - 1) := Nat.mul_le_mul hi1 h3i
    have hsubw : L ^ 3 * (3 * L ^ 3 - 1) + L ^ 3 = 3 * (L ^ 3) ^ 2 := by
      have h1 : 3 * L ^ 3 - 1 + 1 = 3 * L ^ 3 := by omega
      have h2 : L ^ 3 * (3 * L ^ 3 - 1) + L ^ 3 = L ^ 3 * (3 * L ^ 3 - 1 + 1) := by ring
      rw [h2, h1]; ring
    have hw2 : 8 * L ^ 3 ≤ (L ^ 3) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_right (L ^ 3) hL3_ge
    have hg_low : (L ^ 3) ^ 2 + 1 ≤ g := by omega
    have hmul2 : i * (3 * i - 1) < (4 * L ^ 3) * (12 * L ^ 3) :=
      Nat.mul_lt_mul_of_lt_of_le hi2 (by omega) (by omega)
    have h48 : (4 * L ^ 3) * (12 * L ^ 3) = 48 * (L ^ 3) ^ 2 := by ring
    have hg_hi : g < 24 * (L ^ 3) ^ 2 := by omega
    have hvan : ((1 + PowerSeries.X) * F).coeff g = 0 := by
      rw [coeff_one_add_X_mul, if_pos (by omega), hFdeg g (by omega), hFdeg (g - 1) (by omega),
        add_zero]
    have hΦg : Φ.coeff g = 1 := by
      have hg_pent : isPent g := isPent_pos i
      rw [Φ, PowerSeries.coeff_mk, if_pos hg_pent]
    have hCg : (H * Φ).coeff g = c := by
      rw [hHPhi, map_add, hvan, zero_add, PowerSeries.coeff_C_mul, hΦg, mul_one]
    have hsum : (H * Φ).coeff g =
        (1 + c) + ∑ r ∈ Icc 1 g, H.coeff r * Φ.coeff (g - r) := by
      rw [PowerSeries.coeff_mul]
      have hre : ∑ ab ∈ HasAntidiagonal.antidiagonal g, H.coeff ab.1 * Φ.coeff ab.2 =
          ∑ r ∈ range (g + 1), H.coeff r * Φ.coeff (g - r) := by
        refine Finset.sum_nbij Prod.fst ?_ ?_ ?_ ?_
        · intro ab hab
          have := HasAntidiagonal.mem_antidiagonal.mp hab
          exact mem_range.mpr (by omega)
        · intro a₁ h₁ a₂ h₂ heq
          have s₁ := HasAntidiagonal.mem_antidiagonal.mp (mem_coe.mp h₁)
          have s₂ := HasAntidiagonal.mem_antidiagonal.mp (mem_coe.mp h₂)
          apply Prod.ext heq; omega
        · intro r hr
          rw [mem_coe, mem_range] at hr
          exact ⟨(r, g - r), mem_coe.mpr (HasAntidiagonal.mem_antidiagonal.mpr (by omega)), rfl⟩
        · intro ab hab
          have := HasAntidiagonal.mem_antidiagonal.mp hab
          rw [show ab.2 = g - ab.1 by omega]
      rw [hre]
      have hsplit : range (g + 1) = insert 0 (Icc 1 g) := by
        ext r; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [hsplit, sum_insert (by simp), Nat.sub_zero, hH0, hΦg, mul_one]
    have hnz : ∃ r ∈ Icc 1 g, H.coeff r * Φ.coeff (g - r) ≠ 0 := by
      by_contra hall
      push Not at hall
      have hz : ∑ r ∈ Icc 1 g, H.coeff r * Φ.coeff (g - r) = 0 := Finset.sum_eq_zero hall
      rw [hsum, hz, add_zero] at hCg
      exact zmod2_one_add_ne_self c hCg
    obtain ⟨r, hrI, hrne⟩ := hnz
    obtain ⟨hr1, hrg⟩ := mem_Icc.mp hrI
    have hrH : H.coeff r ≠ 0 := fun h ↦ hrne (by simp [h])
    have hrΦ : Φ.coeff (g - r) ≠ 0 := fun h ↦ hrne (by simp [h])
    have hpent : isPent (g - r) := by
      by_contra hnp
      exact hrΦ (by simp [Φ, hnp])
    obtain ⟨j, hj⟩ := hpent
    obtain ⟨hrlow, _, _⟩ := pent_gap (by omega) hr1 hrg hj
    have hrS : r ∈ S := mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hrH⟩
    exact ⟨r, hrS, pent_factor (by omega) hr1 hrg hj⟩
  let f : ℕ → ℕ := fun i ↦ if hi : i ∈ I then Classical.choose (hex i hi) else 0
  have hf_mem : ∀ i ∈ I, f i ∈ S := fun i hi ↦ by
    simp only [f, dif_pos hi]; exact (Classical.choose_spec (hex i hi)).1
  have hf_fac : ∀ i ∈ I, ∃ a b : ℕ, 1 ≤ a ∧ a * b = 2 * f i ∧ 3 * a + b = 6 * i - 1 :=
    fun i hi ↦ by simp only [f, dif_pos hi]; exact (Classical.choose_spec (hex i hi)).2
  have hfib : ∀ r ∈ S, (I.filter (fun i ↦ f i = r)).card ≤ (2 * r).divisors.card := by
    intro r hrS
    have hr_pos : 1 ≤ r := by
      have := (mem_Ico.mp (mem_filter.mp hrS).1).1; omega
    let aOf : ℕ → ℕ := fun i ↦ if hi : i ∈ I then Classical.choose (hf_fac i hi) else 0
    refine Finset.card_le_card_of_injOn aOf ?_ ?_
    · intro i hi
      obtain ⟨hiI, heq⟩ := mem_filter.mp hi
      obtain ⟨b, _, hab, _⟩ := Classical.choose_spec (hf_fac i hiI)
      have hab' : aOf i * b = 2 * r := by
        simp only [aOf, dif_pos hiI]
        exact hab.trans (congrArg (2 * ·) heq)
      exact Nat.mem_divisors.mpr ⟨⟨b, hab'.symm⟩, by omega⟩
    · intro i₁ h₁ i₂ h₂ haeq
      obtain ⟨hi₁, hf₁⟩ := mem_filter.mp h₁
      obtain ⟨hi₂, hf₂⟩ := mem_filter.mp h₂
      let a₁ := Classical.choose (hf_fac i₁ hi₁)
      let a₂ := Classical.choose (hf_fac i₂ hi₂)
      obtain ⟨b₁, ha1, hab₁, hlin₁⟩ := Classical.choose_spec (hf_fac i₁ hi₁)
      obtain ⟨b₂, _, hab₂, hlin₂⟩ := Classical.choose_spec (hf_fac i₂ hi₂)
      have ha1' : 1 ≤ a₁ := ha1
      have hab₁' : a₁ * b₁ = 2 * r := hab₁.trans (congrArg (2 * ·) hf₁)
      have hab₂' : a₂ * b₂ = 2 * r := hab₂.trans (congrArg (2 * ·) hf₂)
      have hlin₁' : 3 * a₁ + b₁ = 6 * i₁ - 1 := hlin₁
      have hlin₂' : 3 * a₂ + b₂ = 6 * i₂ - 1 := hlin₂
      have haeq' : a₁ = a₂ := by simpa only [aOf, dif_pos hi₁, dif_pos hi₂] using haeq
      rw [haeq'] at hab₁' hlin₁'
      have hb_eq : b₁ = b₂ := Nat.eq_of_mul_eq_mul_left (haeq' ▸ ha1') (hab₁'.trans hab₂'.symm)
      have hi1_pos : 1 ≤ i₁ := by have := (mem_Ico.mp hi₁).1; omega
      have hi2_pos : 1 ≤ i₂ := by have := (mem_Ico.mp hi₂).1; omega
      omega
  have hI_card : I.card = 3 * L ^ 3 := by rw [Nat.card_Ico]; omega
  have hsum_div : 3 * L ^ 3 ≤ ∑ r ∈ S, (2 * r).divisors.card := by
    calc
      3 * L ^ 3 = I.card := hI_card.symm
      _ = ∑ r ∈ S, (I.filter (fun i ↦ f i = r)).card :=
          Finset.card_eq_sum_card_fiberwise fun i hi ↦ mem_coe.mpr (hf_mem i hi)
      _ ≤ ∑ r ∈ S, (2 * r).divisors.card := Finset.sum_le_sum hfib
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, sum_empty] at hsum_div
    omega
  obtain ⟨r₀, hr₀S, hr₀max⟩ :=
    Finset.exists_max_image S (fun r ↦ (2 * r).divisors.card) hS_ne
  let D := (2 * r₀).divisors.card
  have hlin : 3 * L ^ 3 ≤ S.card * D := calc
    3 * L ^ 3 ≤ ∑ r ∈ S, (2 * r).divisors.card := hsum_div
    _ ≤ ∑ _r ∈ S, D := Finset.sum_le_sum hr₀max
    _ = S.card * D := by simp
  have hr₀_pos : 2 * r₀ ≠ 0 := by
    have := (mem_Ico.mp (mem_filter.mp hr₀S).1).1; omega
  have hr₀_hi : 2 * r₀ ≤ 48 * L ^ 6 := by
    have := (mem_Ico.mp (mem_filter.mp hr₀S).1).2
    have h6 : (L ^ 3) ^ 2 = L ^ 6 := by ring
    omega
  have hD4 : D ^ 4 ≤ 48 * 41 ^ 6 * L ^ 6 := calc
    D ^ 4 ≤ 41 ^ 6 * (2 * r₀) := divisors_card_pow4_le hr₀_pos
    _ ≤ 41 ^ 6 * (48 * L ^ 6) := Nat.mul_le_mul_left _ hr₀_hi
    _ = 48 * 41 ^ 6 * L ^ 6 := by ring
  have hpow : 81 * L ^ 12 ≤ 768 * 41 ^ 6 * L ^ 6 * T.card ^ 4 := calc
    81 * L ^ 12 = (3 * L ^ 3) ^ 4 := by ring
    _ ≤ (S.card * D) ^ 4 := Nat.pow_le_pow_left hlin 4
    _ = S.card ^ 4 * D ^ 4 := mul_pow _ _ _
    _ ≤ (2 * T.card) ^ 4 * (48 * 41 ^ 6 * L ^ 6) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hS_card 4) hD4
    _ = 768 * 41 ^ 6 * L ^ 6 * T.card ^ 4 := by ring
  have hcancel : 81 * L ^ 6 ≤ 768 * 41 ^ 6 * T.card ^ 4 := by
    have hL6 : 0 < L ^ 6 := pow_pos hLpos 6
    exact Nat.le_of_mul_le_mul_left
      (by linarith : L ^ 6 * (81 * L ^ 6) ≤ L ^ 6 * (768 * 41 ^ 6 * T.card ^ 4)) hL6
  by_contra hlt
  have hTle : T.card ≤ 3 * k * L := by
    have h1 : T.card < k * (2 * L + 1) := Nat.lt_of_not_ge hlt
    have h2 : k * (2 * L + 1) ≤ 3 * k * L := calc
      k * (2 * L + 1) ≤ k * (3 * L) := Nat.mul_le_mul_left k (by omega)
      _ = 3 * k * L := by ring
    exact h1.le.trans h2
  have hT4 : T.card ^ 4 ≤ 81 * k ^ 4 * L ^ 4 := calc
    T.card ^ 4 ≤ (3 * k * L) ^ 4 := Nat.pow_le_pow_left hTle 4
    _ = 81 * k ^ 4 * L ^ 4 := by ring
  have hbad : 81 * L ^ 4 * L ^ 2 ≤ 81 * L ^ 4 * (768 * 41 ^ 6 * k ^ 4) := calc
    81 * L ^ 4 * L ^ 2 = 81 * L ^ 6 := by ring
    _ ≤ 768 * 41 ^ 6 * T.card ^ 4 := hcancel
    _ ≤ 768 * 41 ^ 6 * (81 * k ^ 4 * L ^ 4) := Nat.mul_le_mul_left _ hT4
    _ = 81 * L ^ 4 * (768 * 41 ^ 6 * k ^ 4) := by ring
  have hL2_le : L ^ 2 ≤ 768 * 41 ^ 6 * k ^ 4 :=
    Nat.le_of_mul_le_mul_left hbad (by positivity)
  have hconst : 768 * 41 ^ 6 < 2000000 ^ 2 := by norm_num
  have hL2_gt : 768 * 41 ^ 6 * k ^ 4 < L ^ 2 := calc
    768 * 41 ^ 6 * k ^ 4 < 2000000 ^ 2 * k ^ 4 :=
        Nat.mul_lt_mul_of_pos_right hconst (pow_pos (Nat.pos_of_ne_zero hk0) 4)
    _ = (2000000 * k ^ 2) ^ 2 := by ring
    _ ≤ L ^ 2 := Nat.pow_le_pow_left (by omega) 2
  exact (not_lt_of_ge hL2_le) hL2_gt

end OMA.Proof_PartitionParity_parkin_shanks_R2_H2_R2_H1

theorem OMA.solution : OMA.R_PartitionParity_parkin_shanks_R2_H2_R2.H1 :=
  OMA.Proof_PartitionParity_parkin_shanks_R2_H2_R2_H1.h1_proof
