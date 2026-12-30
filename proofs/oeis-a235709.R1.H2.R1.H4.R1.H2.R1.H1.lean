import OMAReductions.R_oeis_a235709_R1_H2_R1_H4_R1_H2_R1

namespace OMA.P_oeis_a235709_R1_H2_R1_H4_R1_H2_R1_H1

private def hasNoDiv (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
      if n < d * d then true
      else if n % d == 0 then false
      else hasNoDiv n (d + 1) fuel

private def isPrimeBool (n : ℕ) : Bool :=
  if n < 2 || 2700 ≤ n then false else hasNoDiv n 2 50

private lemma hasNoDiv_sound {n d fuel : ℕ} (h : hasNoDiv n d fuel = true)
    (hf : n < (d + fuel) * (d + fuel)) {k : ℕ} (hk1 : d ≤ k) (hk2 : k * k ≤ n) : ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero =>
    have h1 : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
    simp only [Nat.add_zero] at hf
    omega
  | succ fuel ih =>
    simp only [hasNoDiv] at h
    by_cases h1 : n < d * d
    · have h3 : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
      omega
    · rw [if_neg h1] at h
      by_cases h2 : (n % d == 0) = true
      · rw [if_pos h2] at h
        exact Bool.noConfusion h
      · rw [if_neg h2] at h
        have hmod : n % d ≠ 0 := by simpa using h2
        by_cases hkd : k = d
        · subst hkd
          intro hdvd
          exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
        · have hf' : n < (d + 1 + fuel) * (d + 1 + fuel) := by
            have heq : d + 1 + fuel = d + (fuel + 1) := by omega
            rw [heq]; exact hf
          exact ih h hf' (by omega)

private lemma isPrimeBool_sound {n : ℕ} (h : isPrimeBool n = true) : n.Prime := by
  unfold isPrimeBool at h
  by_cases hbad : n < 2 || 2700 ≤ n
  · rw [if_pos hbad] at h
    exact Bool.noConfusion h
  · rw [if_neg hbad] at h
    have hbounds : 2 ≤ n ∧ n < 2700 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_le] at hbad
      exact hbad
    refine Nat.prime_def.mpr ⟨hbounds.1, fun m hm => ?_⟩
    obtain ⟨k, hk⟩ := hm
    by_cases hm0 : m = 0
    · subst hm0; omega
    by_cases hm1 : m = 1
    · exact Or.inl hm1
    by_cases hk0 : k = 0
    · subst hk0; simp at hk; omega
    by_cases hk1 : k = 1
    · subst hk1; simp at hk; exact Or.inr hk.symm
    exfalso
    have hm2 : 2 ≤ m := by omega
    have hk2 : 2 ≤ k := by omega
    have hf : n < (2 + 50) * (2 + 50) := by omega
    by_cases hmk : m ≤ k
    · exact hasNoDiv_sound h hf hm2 (by nlinarith) ⟨k, hk⟩
    · exact hasNoDiv_sound h hf hk2 (by nlinarith) ⟨m, by linarith⟩

private lemma hasNoDiv_complete {n : ℕ} (hp : n.Prime) :
    ∀ fuel d : ℕ, 2 ≤ d → hasNoDiv n d fuel = true
  | 0, _, _ => rfl
  | fuel + 1, d, hd => by
    simp only [hasNoDiv]
    by_cases h1 : n < d * d
    · rw [if_pos h1]
    · rw [if_neg h1]
      by_cases h2 : (n % d == 0) = true
      · exfalso
        have hmod : n % d = 0 := by simpa using h2
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
        rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl
        · omega
        · have : d * 2 ≤ d * d := Nat.mul_le_mul_left d hd
          omega
      · rw [if_neg h2]
        exact hasNoDiv_complete hp fuel (d + 1) (by omega)

private lemma isPrimeBool_complete {n : ℕ} (hp : n.Prime) (hlt : n < 2700) :
    isPrimeBool n = true := by
  unfold isPrimeBool
  have hbad : ¬ (n < 2 || 2700 ≤ n) = true := by
    have := hp.two_le
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  rw [if_neg hbad]
  exact hasNoDiv_complete hp 50 2 (le_refl 2)

private def allInRangeFuel : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, hi, f => if lo ≤ hi then f lo else true
  | fuel + 1, lo, hi, f =>
      if hi < lo then true
      else if lo == hi then f lo
      else
        let mid := (lo + hi) / 2
        allInRangeFuel fuel lo mid f && allInRangeFuel fuel (mid + 1) hi f

private lemma allInRangeFuel_spec :
    ∀ fuel lo hi (f : ℕ → Bool), hi - lo < 2 ^ fuel →
      allInRangeFuel fuel lo hi f = true →
      ∀ p, lo ≤ p → p ≤ hi → f p = true
  | 0, lo, hi, f, hspan, h, p, hlo, hhi => by
    have heq : p = lo := by simp at hspan; omega
    subst heq
    have hle : p ≤ hi := hhi
    simpa [allInRangeFuel, hle] using h
  | fuel + 1, lo, hi, f, hspan, h, p, hlo, hhi => by
    simp only [allInRangeFuel] at h
    have hnotlt : ¬ hi < lo := by omega
    rw [if_neg hnotlt] at h
    by_cases heq : lo = hi
    · have hbeq : (lo == hi) = true := beq_iff_eq.mpr heq
      rw [if_pos hbeq] at h
      have hp : p = lo := by omega
      rwa [hp]
    · have hbeq : (lo == hi) = false := beq_false_of_ne heq
      rw [if_neg (by simp [hbeq])] at h
      simp only [Bool.and_eq_true] at h
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      by_cases hmid : p ≤ (lo + hi) / 2
      · exact allInRangeFuel_spec fuel lo ((lo + hi) / 2) f (by omega) h.1 p hlo hmid
      · exact allInRangeFuel_spec fuel ((lo + hi) / 2 + 1) hi f (by omega) h.2 p (by omega) hhi

private def passesFilter (p : ℕ) : Bool :=
  isPrimeBool p &&
  (p % 12 == 5 || p % 12 == 7) &&
  ((p % 4 == 1 && (p % 7 == 3 || p % 7 == 5 || p % 7 == 6)) ||
   (p % 4 == 3 && (p % 7 == 1 || p % 7 == 2 || p % 7 == 4))) &&
  ((p % 4 == 1 && [3, 6, 11, 12, 13, 15, 17, 21, 22, 23, 24, 26, 27, 29, 30].contains (p % 31)) ||
   (p % 4 == 3 && [1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 18, 19, 20, 25, 28].contains (p % 31)))

private def table : List (ℕ × ℕ × ℕ) :=
  [(1013, 7, 487), (1049, 11, 489), (1051, 17, 191), (1087, 11, 490), (1097, 7, 100),
   (1109, 11, 264), (1181, 7, 223), (1193, 7, 270), (1277, 13, 23), (1301, 7, 496),
   (1303, 7, 319), (1327, 7, 630), (1423, 11, 400), (1471, 11, 24), (1553, 11, 60),
   (1663, 7, 153), (1697, 23, 378), (1723, 11, 18), (1831, 7, 390), (1889, 11, 580),
   (1949, 7, 626)]

private def checkRow (p : ℕ) (e : ℕ × ℕ × ℕ) : Bool :=
  let (p', q, x) := e
  p' == p && isPrimeBool q && decide (q < p) &&
  ((2 ^ q - 1) % p != 0) && ((x * x) % p == (2 ^ q - 1) % p)

private def checkAll : Bool :=
  allInRangeFuel 10 1001 2000 fun p =>
    if passesFilter p then table.any (checkRow p) else true

private lemma checkAll_ok : checkAll = true := by decide

private lemma passesFilter_of_hyps {p : ℕ} (hp : p.Prime) (hlt : p < 2700)
    (h12 : p % 12 = 5 ∨ p % 12 = 7)
    (h7 : (p % 4 = 1 ∧ p % 7 ∈ ({3, 5, 6} : Finset ℕ)) ∨
          (p % 4 = 3 ∧ p % 7 ∈ ({1, 2, 4} : Finset ℕ)))
    (h31 : (p % 4 = 1 ∧
            p % 31 ∈ ({3, 6, 11, 12, 13, 15, 17, 21, 22, 23, 24, 26, 27, 29, 30} : Finset ℕ)) ∨
           (p % 4 = 3 ∧
            p % 31 ∈ ({1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 18, 19, 20, 25, 28} : Finset ℕ))) :
    passesFilter p = true := by
  unfold passesFilter
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem,
    decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨⟨⟨isPrimeBool_complete hp hlt, h12⟩, ?_⟩, ?_⟩
  · rcases h7 with ⟨h4, hm⟩ | ⟨h4, hm⟩
    · left; refine ⟨h4, ?_⟩; simpa [or_assoc] using hm
    · right; refine ⟨h4, ?_⟩; simpa [or_assoc] using hm
  · rcases h31 with ⟨h4, hm⟩ | ⟨h4, hm⟩
    · left; refine ⟨h4, ?_⟩; simpa [or_assoc] using hm
    · right; refine ⟨h4, ?_⟩; simpa [or_assoc] using hm

end OMA.P_oeis_a235709_R1_H2_R1_H4_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a235709_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro p hlo hhi hp h12 h7 h31
  have hrow := OMA.P_oeis_a235709_R1_H2_R1_H4_R1_H2_R1_H1.allInRangeFuel_spec 10 1001 2000 _
    (by decide) OMA.P_oeis_a235709_R1_H2_R1_H4_R1_H2_R1_H1.checkAll_ok p (by omega) hhi
  have hf := OMA.P_oeis_a235709_R1_H2_R1_H4_R1_H2_R1_H1.passesFilter_of_hyps hp (by omega) h12 h7 h31
  simp only [hf, ↓reduceIte] at hrow
  obtain ⟨⟨p', q, x⟩, _, hchk⟩ := List.any_eq_true.mp hrow
  simp only [OMA.P_oeis_a235709_R1_H2_R1_H4_R1_H2_R1_H1.checkRow, Bool.and_eq_true, beq_iff_eq,
    bne_iff_ne, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨_, hqp⟩, hqlt⟩, hndvd⟩, hsq⟩
  refine ⟨q, OMA.P_oeis_a235709_R1_H2_R1_H4_R1_H2_R1_H1.isPrimeBool_sound hqp, hqlt, ?_, x, ?_⟩
  · intro hd
    exact hndvd (Nat.mod_eq_zero_of_dvd hd)
  · change x ^ 2 % p = (2 ^ q - 1) % p
    rw [sq]
    exact hsq
