import OMAReductions.R_oeis_a100571_R1_H1_R1

/-!
Proof of `oeis-a100571.R1.H1.R1.H1`:
for each of the 13 even integers `m` with `25 ≤ m ≤ 50`, exhibit an explicit index `i`
such that `s = ∑_{j < m - 1} p_{i+j}` satisfies `s + p_{i+m-2} < m^3` and `m^3 - s` is prime.
Verified using a two-tier prime sieve (primes `≤ 19` certify all primes `≤ 359`, giving both
`Nat.nth Nat.Prime k` for `k < 72` and trial-division primality certification up to `128,881`).

Agent: Antigravity
Model: Gemini
-/

namespace OMA.P_oeis_a100571_R1_H1_R1_H1

private def tinyPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19]

private lemma tinyPrimes_prime : ∀ q ∈ tinyPrimes, q.Prime := by
  intro q hq
  simp only [tinyPrimes, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def isTinyPrimeB (n : ℕ) : Bool :=
  2 ≤ n && tinyPrimes.all (fun q => q * q > n || n % q != 0)

private lemma isTinyPrimeB_iff {n : ℕ} (hn : n ≤ 360) :
    isTinyPrimeB n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [isTinyPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨h2, hall⟩ := h
    by_contra hnp
    have hmin := Nat.minFac_prime (by omega : n ≠ 1)
    have hle : n.minFac * n.minFac ≤ n := by
      simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
    have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hm_le : n.minFac ≤ 19 := by nlinarith
    have hmem : n.minFac ∈ tinyPrimes := by
      have hcases : ∀ m : ℕ, m ≤ 19 → m.Prime → m ∈ tinyPrimes := by
        intro m hm hmp
        interval_cases m <;>
          first
          | (simp only [tinyPrimes, List.mem_cons, List.not_mem_nil, or_false]; decide)
          | (exfalso; norm_num at hmp)
      exact hcases n.minFac hm_le hmin
    rcases hall n.minFac hmem with hgt | hne
    · omega
    · exact hne (Nat.mod_eq_zero_of_dvd hdvd)
  · intro hp
    simp only [isTinyPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, bne_iff_ne, ne_eq]
    refine ⟨hp.two_le, fun q hq => ?_⟩
    by_cases hgt : q * q > n
    · exact Or.inl hgt
    · right
      intro hmod
      have hdvd : q ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hqp := tinyPrimes_prime q hq
      have hqeq : q = n := (hp.eq_one_or_self_of_dvd q hdvd).resolve_left hqp.ne_one
      have hq2 := hqp.two_le
      nlinarith

private def pTable : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359]

private lemma pTable_len : pTable.length = 72 := rfl

private lemma pTable_check_0 : pTable[0]! = 2 := by decide
private lemma pTable_check_1 : ∀ i : ℕ, i < 72 → isTinyPrimeB (pTable[i]!) = true ∧ pTable[i]! ≤ 359 := by decide
private lemma pTable_check_2 : ∀ i : ℕ, i < 71 → pTable[i]! < pTable[i + 1]! := by decide
private lemma pTable_check :
    pTable[0]! = 2 ∧
    (∀ i : ℕ, i < 72 → isTinyPrimeB (pTable[i]!) = true ∧ pTable[i]! ≤ 359) ∧
    (∀ i : ℕ, i + 1 < 72 → pTable[i]! < pTable[i + 1]!) :=
  ⟨pTable_check_0, pTable_check_1, fun i hi => pTable_check_2 i (by omega)⟩

private lemma pTable_cov_0 : ∀ k : ℕ, k < 40 → (isTinyPrimeB (0 + k) = false ∨ (0 + k) ∈ pTable) := by decide
private lemma pTable_cov_1 : ∀ k : ℕ, k < 40 → (isTinyPrimeB (40 + k) = false ∨ (40 + k) ∈ pTable) := by decide
private lemma pTable_cov_2 : ∀ k : ℕ, k < 40 → (isTinyPrimeB (80 + k) = false ∨ (80 + k) ∈ pTable) := by decide
private lemma pTable_cov_3 : ∀ k : ℕ, k < 40 → (isTinyPrimeB (120 + k) = false ∨ (120 + k) ∈ pTable) := by decide
private lemma pTable_cov_4 : ∀ k : ℕ, k < 40 → (isTinyPrimeB (160 + k) = false ∨ (160 + k) ∈ pTable) := by decide
private lemma pTable_cov_5 : ∀ k : ℕ, k < 40 → (isTinyPrimeB (200 + k) = false ∨ (200 + k) ∈ pTable) := by decide
private lemma pTable_cov_6 : ∀ k : ℕ, k < 40 → (isTinyPrimeB (240 + k) = false ∨ (240 + k) ∈ pTable) := by decide
private lemma pTable_cov_7 : ∀ k : ℕ, k < 40 → (isTinyPrimeB (280 + k) = false ∨ (280 + k) ∈ pTable) := by decide
private lemma pTable_cov_8 : ∀ k : ℕ, k < 40 → (isTinyPrimeB (320 + k) = false ∨ (320 + k) ∈ pTable) := by decide

private lemma pTable_cov : ∀ x : ℕ, x ≤ 359 → isTinyPrimeB x = true → x ∈ pTable := by
  intro x hx hp
  by_cases h0 : x < 40
  · have h := pTable_cov_0 (x - 0) (by omega)
    rw [show 0 + (x - 0) = x by omega] at h
    rcases h with hf | hm
    · rw [hf] at hp; exact Bool.noConfusion hp
    · exact hm
  by_cases h1 : x < 80
  · have h := pTable_cov_1 (x - 40) (by omega)
    rw [show 40 + (x - 40) = x by omega] at h
    rcases h with hf | hm
    · rw [hf] at hp; exact Bool.noConfusion hp
    · exact hm
  by_cases h2 : x < 120
  · have h := pTable_cov_2 (x - 80) (by omega)
    rw [show 80 + (x - 80) = x by omega] at h
    rcases h with hf | hm
    · rw [hf] at hp; exact Bool.noConfusion hp
    · exact hm
  by_cases h3 : x < 160
  · have h := pTable_cov_3 (x - 120) (by omega)
    rw [show 120 + (x - 120) = x by omega] at h
    rcases h with hf | hm
    · rw [hf] at hp; exact Bool.noConfusion hp
    · exact hm
  by_cases h4 : x < 200
  · have h := pTable_cov_4 (x - 160) (by omega)
    rw [show 160 + (x - 160) = x by omega] at h
    rcases h with hf | hm
    · rw [hf] at hp; exact Bool.noConfusion hp
    · exact hm
  by_cases h5 : x < 240
  · have h := pTable_cov_5 (x - 200) (by omega)
    rw [show 200 + (x - 200) = x by omega] at h
    rcases h with hf | hm
    · rw [hf] at hp; exact Bool.noConfusion hp
    · exact hm
  by_cases h6 : x < 280
  · have h := pTable_cov_6 (x - 240) (by omega)
    rw [show 240 + (x - 240) = x by omega] at h
    rcases h with hf | hm
    · rw [hf] at hp; exact Bool.noConfusion hp
    · exact hm
  by_cases h7 : x < 320
  · have h := pTable_cov_7 (x - 280) (by omega)
    rw [show 280 + (x - 280) = x by omega] at h
    rcases h with hf | hm
    · rw [hf] at hp; exact Bool.noConfusion hp
    · exact hm
  · have h := pTable_cov_8 (x - 320) (by omega)
    rw [show 320 + (x - 320) = x by omega] at h
    rcases h with hf | hm
    · rw [hf] at hp; exact Bool.noConfusion hp
    · exact hm

private lemma pTable_get_eq_nth : ∀ i : ℕ, i < 72 →
    Nat.nth Nat.Prime i = pTable[i]! := by
  have hmono : ∀ i j : ℕ, i < j → j < 72 → pTable[i]! < pTable[j]! := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
        have hstep := pTable_check.2.2 j (by omega)
        by_cases heq : i = j
        · subst heq; exact hstep
        · exact lt_trans (ih (by omega) (by omega)) hstep
  have hcount : ∀ i : ℕ, i < 72 → Nat.count Nat.Prime (pTable[i]!) = i := by
    intro i hi
    have hfin : (Finset.range (pTable[i]!)).filter Nat.Prime =
        (Finset.range i).image (fun j => pTable[j]!) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · intro ⟨hxl, hxp⟩
        have hpi_le : pTable[i]! ≤ 359 := (pTable_check.2.1 i hi).2
        have hx_le : x ≤ 359 := by omega
        have hxm : x ∈ pTable := pTable_cov x hx_le ((isTinyPrimeB_iff (by omega)).mpr hxp)
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hxm
        have hjeq' : pTable[j]! = x := by
          simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
          exact hjeq
        refine ⟨j, ?_, hjeq'⟩
        by_contra hge
        have hjlt : j < 72 := by rw [← pTable_len]; exact hj
        by_cases he : i = j
        · subst he; omega
        · have := hmono i j (by omega) hjlt
          omega
      · rintro ⟨j, hj, rfl⟩
        have hjlt : j < 72 := by omega
        refine ⟨hmono j i hj hi, ?_⟩
        have ⟨hpb, hle⟩ := pTable_check.2.1 j hjlt
        exact (isTinyPrimeB_iff (by omega)).mp hpb
    rw [Nat.count_eq_card_filter_range, hfin, Finset.card_image_of_injOn]
    · simp
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · dsimp only at hab; have := hmono a b hlt (by omega); omega
      · dsimp only at hab; have := hmono b a hgt (by omega); omega
  intro i hi
  have ⟨hpb, hle⟩ := pTable_check.2.1 i hi
  have hpr : (pTable[i]!).Prime := (isTinyPrimeB_iff (by omega)).mp hpb
  have hcn := hcount i hi
  have hnth := Nat.nth_count hpr
  rwa [hcn] at hnth

private def isPrimeBig (n : ℕ) : Bool :=
  2 ≤ n && pTable.all (fun q => q * q > n || n % q != 0)

private lemma isPrimeBig_prime {n : ℕ} (hn : n ≤ 125000) (h : isPrimeBig n = true) : n.Prime := by
  simp only [isPrimeBig, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨h2, hall⟩ := h
  by_contra hnp
  have hmin := Nat.minFac_prime (by omega : n ≠ 1)
  have hle : n.minFac * n.minFac ≤ n := by
    simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hm_le : n.minFac ≤ 359 := by nlinarith
  have hmem : n.minFac ∈ pTable :=
    pTable_cov n.minFac hm_le ((isTinyPrimeB_iff (by omega)).mpr hmin)
  rcases hall n.minFac hmem with hgt | hne
  · omega
  · exact hne (Nat.mod_eq_zero_of_dvd hdvd)

private lemma sum_nth_eq_sum (i len : ℕ) (hbound : i + len ≤ 72) :
    ∑ j ∈ Finset.range len, Nat.nth Nat.Prime (i + j) =
      ∑ j ∈ Finset.range len, pTable[i + j]! := by
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  exact pTable_get_eq_nth (i + j) (by omega)

private lemma solve_witness (m i : ℕ) (hbound : i + (m - 1) ≤ 72) (hm2 : 2 ≤ m)
    (hm3 : m ^ 3 ≤ 125000)
    (hlt : (∑ j ∈ Finset.range (m - 1), pTable[i + j]!) + pTable[i + m - 2]! < m ^ 3)
    (hpb : isPrimeBig (m ^ 3 - ∑ j ∈ Finset.range (m - 1), pTable[i + j]!) = true) :
    ∃ i : ℕ,
      let s := ∑ j ∈ Finset.range (m - 1), Nat.nth Nat.Prime (i + j)
      s + Nat.nth Nat.Prime (i + m - 2) < m ^ 3 ∧ (m ^ 3 - s).Prime := by
  refine ⟨i, ?_⟩
  dsimp only
  rw [sum_nth_eq_sum i (m - 1) hbound, pTable_get_eq_nth (i + m - 2) (by omega)]
  exact ⟨hlt, isPrimeBig_prime (by omega) hpb⟩

theorem main_proof : OMA.R_oeis_a100571_R1_H1_R1.H1 := by
  intro m hlo hhi hev
  have hcases : m = 26 ∨ m = 28 ∨ m = 30 ∨ m = 32 ∨ m = 34 ∨ m = 36 ∨ m = 38 ∨
      m = 40 ∨ m = 42 ∨ m = 44 ∨ m = 46 ∨ m = 48 ∨ m = 50 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact solve_witness 26 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact solve_witness 28 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact solve_witness 30 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact solve_witness 32 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact solve_witness 34 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact solve_witness 36 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact solve_witness 38 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact solve_witness 40 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact solve_witness 42 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact solve_witness 44 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact solve_witness 46 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact solve_witness 48 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact solve_witness 50 7 (by decide) (by decide) (by decide) (by decide) (by decide)

end OMA.P_oeis_a100571_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a100571_R1_H1_R1.H1 :=
  OMA.P_oeis_a100571_R1_H1_R1_H1.main_proof
