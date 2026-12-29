-- Credit: @longvvy
import OMAReductions.R_oeis_a351386_R2

namespace OMA.Proof_oeis_a351386_R2_H3
open OMA.S_oeis_a351386 OMA.R_oeis_a351386_R2 Finset Real
open ArithmeticFunction hiding log id
open scoped Chebyshev Nat.Prime

/-! ## Section 1: Exact evaluation of `state 23` and grouping `H3` by `k = n / p` -/

private def primes24 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

private def posList24 : ℕ → List ℕ
  | 0 => []
  | 1 => []
  | 2 => []
  | 3 => []
  | 4 => []
  | 5 => []
  | 6 => []
  | 7 => [7]
  | 8 => [7]
  | 9 => []
  | 10 => []
  | 11 => [11]
  | 12 => [11]
  | 13 => [11]
  | 14 => [11]
  | 15 => []
  | 16 => []
  | 17 => [17]
  | 18 => [17]
  | 19 => [17, 19]
  | 20 => [17, 19]
  | 21 => [17]
  | 22 => [17]
  | 23 => [17]
  | _ => []

private def liou24 : ℕ → Bool
  | 0 => false
  | 1 => true
  | 2 => false
  | 3 => false
  | 4 => true
  | 5 => false
  | 6 => true
  | 7 => false
  | 8 => false
  | 9 => true
  | 10 => true
  | 11 => false
  | 12 => false
  | 13 => false
  | 14 => true
  | 15 => true
  | 16 => true
  | 17 => false
  | 18 => false
  | 19 => false
  | 20 => false
  | 21 => true
  | 22 => true
  | 23 => false
  | 24 => true
  | _ => false

private def liouSum24 (j : ℕ) : ℤ :=
  ((List.range j).map fun idx => if liou24 (idx + 1) then (1 : ℤ) else -1).sum

private lemma prime_mem_primes24 {p : ℕ} (hle : p ≤ 24) : p.Prime ↔ p ∈ primes24 := by
  interval_cases p <;> decide

private lemma liou24_eq : ∀ i, 1 ≤ i → i ≤ 24 →
    decide (Even i.primeFactorsList.length) = liou24 i := by
  intro i; induction i using Nat.strongRecOn with
  | ind i ih =>
    intro h1 hle
    by_cases hi1 : i = 1
    · subst hi1; simp [liou24]
    · have hi2 : 2 ≤ i := by omega
      set p := i.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hdvd : p ∣ i := Nat.minFac_dvd i
      set q := i / p
      have hmul : p * q = i := Nat.mul_div_cancel' hdvd
      have hq1 : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hp.pos
      have hqlt : q < i := Nat.div_lt_self (by omega) hp.one_lt
      have hperm := Nat.perm_primeFactorsList_mul hp.ne_zero (by omega : q ≠ 0)
      rw [hmul, Nat.primeFactorsList_prime hp] at hperm
      have hlen : i.primeFactorsList.length = q.primeFactorsList.length + 1 := by simpa using hperm.length_eq
      have hih := ih q hqlt hq1 (by omega)
      have hstep : liou24 i = !liou24 q := by
        have hmf : p = if i % 2 = 0 then 2 else if i % 3 = 0 then 3 else i := by
          by_cases d2 : i % 2 = 0
          · simp only [d2, ↓reduceIte]; exact le_antisymm (Nat.minFac_le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero d2)) hp.two_le
          · simp only [d2, ↓reduceIte]; by_cases d3 : i % 3 = 0
            · simp only [d3, ↓reduceIte]; apply le_antisymm
              · exact Nat.minFac_le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero d3)
              · have hp2 := hp.two_le; by_contra! hlt; have : p = 2 := by omega
                rw [this] at hdvd; exact d2 (Nat.mod_eq_zero_of_dvd hdvd)
            · simp only [d3, ↓reduceIte]; apply le_antisymm (Nat.minFac_le (by omega))
              by_contra! hlt; have hnp : ¬ i.Prime := fun h => by rw [h.minFac_eq] at hlt; omega
              have hsq := Nat.minFac_sq_le_self (by omega) hnp
              have hple4 : p ≤ 4 := by nlinarith
              have hp2 := hp.two_le
              interval_cases p
              · exact d2 (Nat.mod_eq_zero_of_dvd hdvd)
              · exact d3 (Nat.mod_eq_zero_of_dvd hdvd)
              · exact absurd hp (by decide)
        have hqeq : q = i / (if i % 2 = 0 then 2 else if i % 3 = 0 then 3 else i) := by rw [← hmf]
        rw [hqeq]; interval_cases i <;> decide
      rw [hstep, ← hih, hlen]
      by_cases he : Even q.primeFactorsList.length <;> simp [he, Nat.even_add_one, ← Nat.not_even_iff_odd]

private lemma liouSum24_eq {j : ℕ} (hj : j ≤ 24) :
    (∑ i ∈ Icc 1 j, (if decide (Even i.primeFactorsList.length) then (1 : ℤ) else -1)) =
      liouSum24 j := by
  have hcongr : (∑ i ∈ Icc 1 j, (if decide (Even i.primeFactorsList.length) then (1 : ℤ) else -1)) =
      ∑ i ∈ Icc 1 j, (if liou24 i then (1 : ℤ) else -1) := by
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨h1, h2⟩ := mem_Icc.mp hi
    rw [liou24_eq i h1 (by omega)]
  rw [hcongr]
  interval_cases j <;> decide

private def stateAgrees24 (k : ℕ) (S : Finset ℕ) : Prop :=
  ∃ f, state k = some f ∧ ∀ p, p.Prime → p ≤ k + 1 → f p = decide (p ∈ S)

private lemma discrepancy_of_agree24 {g : ℕ → Bool} {j : ℕ} (hj : j ≤ 24) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ j ∧ j < 2 * p)
    (hag : ∀ p, p.Prime → p ≤ j → g p = decide (p ∈ S)) :
    (∑ i ∈ Icc 1 j, (if digit g i then (1 : ℤ) else -1)) = liouSum24 j + 2 * (S.card : ℤ) := by
  rw [← liouSum24_eq hj]
  have hdiff : ∀ i ∈ Icc 1 j,
      (if digit g i then (1 : ℤ) else -1) =
        (if decide (Even i.primeFactorsList.length) then (1 : ℤ) else -1) +
          if i ∈ S then (2 : ℤ) else 0 := by
    intro i hi
    obtain ⟨h1, hle⟩ := mem_Icc.mp hi
    by_cases hiS : i ∈ S
    · obtain ⟨hip, _, _⟩ := hS i hiS
      have hd : digit g i = true := by
        rw [one_prime g hip, hag i hip hle]; simp [hiS]
      have hlen : i.primeFactorsList.length = 1 := by simp [Nat.primeFactorsList_prime hip]
      simp [hd, hiS, hlen]
    · have hd : digit g i = decide (Even i.primeFactorsList.length) := by
        unfold digit
        have hflt : i.primeFactorsList.filter (fun p => decide (g p = false)) =
            i.primeFactorsList := by
          rw [List.filter_eq_self]
          intro p hp
          have hpp : p.Prime := Nat.prime_of_mem_primeFactorsList hp
          have hdvd : p ∣ i := Nat.dvd_of_mem_primeFactorsList hp
          have hple : p ≤ j := (Nat.le_of_dvd (by omega) hdvd).trans hle
          have hpnotS : p ∉ S := by
            intro hpS
            obtain ⟨_, _, hbig⟩ := hS p hpS
            obtain ⟨t, ht⟩ := hdvd
            have htpos : 1 ≤ t := by by_contra!; simp [show t = 0 by omega] at ht; omega
            have htlt : t < 2 := by by_contra!; have := Nat.mul_le_mul_left p this; omega
            have ht1 : t = 1 := by omega
            simp only [ht1, mul_one] at ht
            exact hiS (ht ▸ hpS)
          simp [hag p hpp hple, hpnotS]
        rw [hflt]
      simp [hd, hiS]
  rw [sum_congr rfl hdiff, sum_add_distrib]
  congr 1
  simp only [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
  have hsub : (Icc 1 j).filter (fun x => x ∈ S) = S := by
    ext x; simp only [mem_filter, mem_Icc, and_iff_right_iff_imp]
    intro hx; obtain ⟨hp, hle, _⟩ := hS x hx; exact ⟨hp.pos, hle⟩
  rw [hsub, mul_comm]

private lemma sum_flip_large24 (g : ℕ → Bool) {j p : ℕ} (hp : p.Prime) (hle : p ≤ j) (hbig : j < 2 * p) :
    (∑ i ∈ Icc 1 j, (if digit (flip g p) i then (1 : ℤ) else -1)) =
      (∑ i ∈ Icc 1 j, (if digit g i then (1 : ℤ) else -1)) - if g p then 2 else -2 := by
  have h : ∀ i ∈ Icc 1 j,
      (if digit (flip g p) i then (1 : ℤ) else -1) =
        (if digit g i then (1 : ℤ) else -1) - if i = p then (if g p then (2 : ℤ) else -2) else 0 := by
    intro i hi
    by_cases eq : i = p
    · subst eq; rw [if_pos rfl, one_prime (flip g i) hp, one_prime g hp]
      unfold OMA.S_oeis_a351386.flip; rw [Function.update_self]; cases g i <;> simp
    · have hsame : digit (flip g p) i = digit g i := by
        apply same; intro q hq
        have hne : q ≠ p := by
          rintro rfl; obtain ⟨t, ht⟩ := Nat.dvd_of_mem_primeFactorsList hq
          obtain ⟨h1, hup⟩ := mem_Icc.mp hi
          have htlt : t < 2 := by by_contra! hz; have := Nat.mul_le_mul_left q hz; omega
          interval_cases t <;> simp_all
        exact Function.update_of_ne hne _ _
      rw [hsame, if_neg eq, sub_zero]
  rw [sum_congr rfl h, sum_sub_distrib]; simp [mem_Icc.mpr ⟨hp.pos, hle⟩]

private def checkStateStep24 (k : ℕ) : Bool :=
  let j := k + 2
  let S := posList24 k
  let S' := posList24 (k + 1)
  let s : ℤ := liouSum24 j + 2 * (S.length : ℤ)
  S.Nodup &&
  S.all (fun p => decide (p ∈ primes24 ∧ p ≤ k + 1 ∧ j < 2 * p)) &&
  (if decide (|s| ≤ 1) then
    decide (S' = S)
  else if decide (s = -2) then
    S'.all (fun p => decide (p ∈ primes24 ∧ p ≤ j ∧ j < 2 * p)) &&
    primes24.any fun p0 =>
      decide (p0 ≤ j ∧ j < 2 * p0 ∧ p0 ∉ S ∧
        (∀ q ∈ primes24, p0 < q → q ≤ j → q ∈ S) ∧
        (∀ x ∈ S', x ∈ p0 :: S) ∧ (∀ x ∈ p0 :: S, x ∈ S'))
  else if decide (s = 2) then
    primes24.any fun p0 =>
      decide (p0 ≤ j ∧ j < 2 * p0 ∧ p0 ∈ S ∧
        (∀ q ∈ primes24, p0 < q → q ≤ j → q ∉ S) ∧
        (∀ x ∈ S', x ∈ S.erase p0) ∧ (∀ x ∈ S.erase p0, x ∈ S'))
  else false)

private lemma checkStateStep24_all : (List.range 23).all checkStateStep24 = true := by decide

private lemma stateAgrees24_step {k : ℕ} (hk : k < 23)
    (hprev : stateAgrees24 k (posList24 k).toFinset) :
    stateAgrees24 (k + 1) (posList24 (k + 1)).toFinset := by
  classical
  have hchk := (List.all_eq_true.mp checkStateStep24_all) k (List.mem_range.mpr hk)
  unfold checkStateStep24 at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hnd, hSraw⟩, hbranch⟩
  set j := k + 2
  have hj_le : j ≤ 24 := by omega
  have hS : ∀ p ∈ (posList24 k).toFinset, p.Prime ∧ p ≤ j ∧ j < 2 * p := by
    intro p hp; obtain ⟨hp24, hple, hbig⟩ := hSraw p (List.mem_toFinset.mp hp)
    exact ⟨(prime_mem_primes24 (by omega)).mpr (by simpa using hp24), by omega, hbig⟩
  obtain ⟨f, sf, hfag⟩ := hprev
  let g := if j.Prime then Function.update f j false else f
  have hgj : ∀ p, p.Prime → p ≤ j → g p = decide (p ∈ (posList24 k).toFinset) := by
    intro p hp hle
    by_cases heq : p = j
    · subst heq
      have hnotS : j ∉ (posList24 k).toFinset := by
        intro hjS; have := (hSraw j (List.mem_toFinset.mp hjS)).2.1; omega
      simp [g, hp, hnotS]
    · have hg_eq : g p = f p := by unfold g; split_ifs; exact Function.update_of_ne heq _ _; rfl
      rw [hg_eq, hfag p hp (by omega)]
  have hdisc := discrepancy_of_agree24 hj_le hS hgj
  rw [List.toFinset_card_of_nodup hnd] at hdisc
  have hbal_eq : OMA.S_oeis_a351386.Balanced g j ↔
      |liouSum24 j + 2 * ((posList24 k).length : ℤ)| ≤ 1 := by
    unfold OMA.S_oeis_a351386.Balanced; rw [← discrepancy g j, hdisc]
  unfold stateAgrees24; rw [OMA.S_oeis_a351386.state.eq_def]; dsimp only; rw [sf]
  change ∃ b, (if OMA.S_oeis_a351386.Balanced g j then some g else
    if ∃ p, p.Prime ∧ p ≤ j ∧ OMA.S_oeis_a351386.Balanced (flip g p) j then
      some (flip g (Nat.findGreatest (fun p => p.Prime ∧ OMA.S_oeis_a351386.Balanced (flip g p) j) j))
    else none) = some b ∧ ∀ p, p.Prime → p ≤ j → b p = decide (p ∈ (posList24 (k + 1)).toFinset)
  by_cases hbal : |liouSum24 j + 2 * ((posList24 k).length : ℤ)| ≤ 1
  · simp only [if_pos hbal, decide_eq_true_eq] at hbranch
    refine ⟨g, by rw [if_pos (hbal_eq.mpr hbal)], fun p hp hle => by rw [hbranch]; exact hgj p hp hle⟩
  · simp only [if_neg hbal] at hbranch
    by_cases hm2 : liouSum24 j + 2 * ((posList24 k).length : ℤ) = -2
    · simp only [if_pos hm2, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at hbranch
      obtain ⟨_, p0, hp0_24, hp0_le, hp0_big, hp0_notS, hgt_S, hsub1, hsub2⟩ := hbranch
      have hp0_prime : p0.Prime := (prime_mem_primes24 (by omega)).mpr hp0_24
      have hp0_bal : OMA.S_oeis_a351386.Balanced (flip g p0) j := by
        unfold OMA.S_oeis_a351386.Balanced
        rw [← discrepancy (flip g p0) j, sum_flip_large24 g hp0_prime hp0_le hp0_big, hdisc, hm2,
          hgj p0 hp0_prime hp0_le]; simp [hp0_notS]
      have hfg : Nat.findGreatest (fun p => p.Prime ∧ OMA.S_oeis_a351386.Balanced (flip g p) j) j = p0 := by
        apply le_antisymm
        · by_contra! hgt
          set q := Nat.findGreatest (fun p => p.Prime ∧ OMA.S_oeis_a351386.Balanced (flip g p) j) j
          have hspec := Nat.findGreatest_spec (P := fun p => p.Prime ∧ OMA.S_oeis_a351386.Balanced (flip g p) j)
            hp0_le ⟨hp0_prime, hp0_bal⟩
          have hqle : q ≤ j := Nat.findGreatest_le j
          have hqS : q ∈ posList24 k := hgt_S q ((prime_mem_primes24 (by omega)).mp hspec.1) hgt hqle
          have hqb : OMA.S_oeis_a351386.Balanced (flip g q) j := hspec.2
          change |2 * (ones (flip g q) j : ℤ) - j| ≤ 1 at hqb
          rw [← discrepancy (flip g q) j, sum_flip_large24 g hspec.1 hqle (by omega), hdisc, hm2,
            hgj q hspec.1 hqle] at hqb; simp [hqS] at hqb
        · exact Nat.le_findGreatest (P := fun p => p.Prime ∧ OMA.S_oeis_a351386.Balanced (flip g p) j)
            hp0_le ⟨hp0_prime, hp0_bal⟩
      refine ⟨flip g p0, by rw [if_neg (by rwa [hbal_eq]), if_pos ⟨p0, hp0_prime, hp0_le, hp0_bal⟩, hfg], ?_⟩
      intro p hp hle
      have hmem_iff : p ∈ (posList24 (k + 1)).toFinset ↔ p = p0 ∨ p ∈ (posList24 k).toFinset := by
        simp only [List.mem_toFinset]; exact ⟨fun hx => by simpa using hsub1 p hx, fun hx => hsub2 p (by simpa using hx)⟩
      by_cases heq : p = p0
      · subst heq; unfold OMA.S_oeis_a351386.flip; rw [Function.update_self, hgj p hp hle]; simp [hp0_notS, hmem_iff]
      · unfold OMA.S_oeis_a351386.flip; rw [Function.update_of_ne heq, hgj p hp hle]; simp [hmem_iff, heq]
    · simp only [if_neg hm2] at hbranch
      by_cases hp2 : liouSum24 j + 2 * ((posList24 k).length : ℤ) = 2
      · simp only [if_pos hp2, List.any_eq_true, decide_eq_true_eq] at hbranch
        obtain ⟨p0, hp0_24, hp0_le, hp0_big, hp0_inS, hgt_notS, hsub1, hsub2⟩ := hbranch
        have hp0_prime : p0.Prime := (prime_mem_primes24 (by omega)).mpr hp0_24
        have hp0_bal : OMA.S_oeis_a351386.Balanced (flip g p0) j := by
          unfold OMA.S_oeis_a351386.Balanced
          rw [← discrepancy (flip g p0) j, sum_flip_large24 g hp0_prime hp0_le hp0_big, hdisc, hp2,
            hgj p0 hp0_prime hp0_le]; simp [hp0_inS]
        have hfg : Nat.findGreatest (fun p => p.Prime ∧ OMA.S_oeis_a351386.Balanced (flip g p) j) j = p0 := by
          apply le_antisymm
          · by_contra! hgt
            set q := Nat.findGreatest (fun p => p.Prime ∧ OMA.S_oeis_a351386.Balanced (flip g p) j) j
            have hspec := Nat.findGreatest_spec (P := fun p => p.Prime ∧ OMA.S_oeis_a351386.Balanced (flip g p) j)
              hp0_le ⟨hp0_prime, hp0_bal⟩
            have hqle : q ≤ j := Nat.findGreatest_le j
            have hqnotS : q ∉ posList24 k := hgt_notS q ((prime_mem_primes24 (by omega)).mp hspec.1) hgt hqle
            have hqb : OMA.S_oeis_a351386.Balanced (flip g q) j := hspec.2
            change |2 * (ones (flip g q) j : ℤ) - j| ≤ 1 at hqb
            rw [← discrepancy (flip g q) j, sum_flip_large24 g hspec.1 hqle (by omega), hdisc, hp2,
              hgj q hspec.1 hqle] at hqb; simp [hqnotS] at hqb
          · exact Nat.le_findGreatest (P := fun p => p.Prime ∧ OMA.S_oeis_a351386.Balanced (flip g p) j)
              hp0_le ⟨hp0_prime, hp0_bal⟩
        refine ⟨flip g p0, by rw [if_neg (by rwa [hbal_eq]), if_pos ⟨p0, hp0_prime, hp0_le, hp0_bal⟩, hfg], ?_⟩
        intro p hp hle
        have hmem_iff : p ∈ (posList24 (k + 1)).toFinset ↔ p ≠ p0 ∧ p ∈ (posList24 k).toFinset := by
          simp only [List.mem_toFinset]
          exact ⟨fun hx => hnd.mem_erase_iff.mp (hsub1 p hx), fun hx => hsub2 p (List.mem_erase_of_ne hx.1 |>.mpr hx.2)⟩
        by_cases heq : p = p0
        · subst heq; unfold OMA.S_oeis_a351386.flip; rw [Function.update_self, hgj p hp hle]; simp [hp0_inS, hmem_iff]
        · unfold OMA.S_oeis_a351386.flip; rw [Function.update_of_ne heq, hgj p hp hle]; simp [hmem_iff, heq]
      · simp [if_neg hp2] at hbranch

private lemma state23_false_le12 {f : ℕ → Bool} (hf : state 23 = some f) :
    ∀ p, p.Prime → p ≤ 12 → f p = false := by
  have h0 : stateAgrees24 0 (posList24 0).toFinset := by
    refine ⟨fun _ => true, rfl, fun p hp hle => ?_⟩; have := hp.two_le; omega
  have hrec : ∀ k ≤ 23, stateAgrees24 k (posList24 k).toFinset := by
    intro k hk; induction k with
    | zero => exact h0
    | succ m ih => exact stateAgrees24_step (by omega) (ih (by omega))
  obtain ⟨f0, hf0, hag⟩ := hrec 23 le_rfl
  rw [hf] at hf0; cases hf0
  intro p hp hle
  have := hag p hp (by omega)
  have hnot : p ∉ (posList24 23).toFinset := by simp [posList24]; omega
  simpa [hnot] using this

private def weightK : ℕ → ℤ
  | 3 => 1 | 5 => 1 | 7 => 1 | 8 => 2 | 9 => 1 | 11 => 1 | 12 => 2 | _ => 0

private lemma abs_sum_eq_weightK {f : ℕ → Bool} (hf : ∀ p, p.Prime → p ≤ 12 → f p = false)
    {k : ℕ} (hk2 : 2 ≤ k) (hk12 : k ≤ 12) :
    |(∑ i ∈ Icc 1 k, (if digit f i then (1 : ℤ) else -1))| = weightK k := by
  have hdig : ∀ i ∈ Icc 1 k, digit f i = liou24 i := by
    intro i hi; obtain ⟨h1, hle⟩ := mem_Icc.mp hi
    rw [← liou24_eq i h1 (by omega)]; unfold digit
    have hflt : i.primeFactorsList.filter (fun p => decide (f p = false)) = i.primeFactorsList := by
      rw [List.filter_eq_self]; intro p hp
      have hpp := Nat.prime_of_mem_primeFactorsList hp
      have hple : p ≤ 12 := (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactorsList hp)).trans (by omega)
      simp [hf p hpp hple]
    rw [hflt]
  rw [sum_congr rfl (fun i hi => by rw [hdig i hi])]
  interval_cases k <;> decide

private lemma card_primes_Icc_eq (a b : ℕ) (hab : a ≤ b) :
    (((Icc (a + 1) b).filter Nat.Prime).card : ℤ) =
      (Nat.primeCounting b : ℤ) - (Nat.primeCounting a : ℤ) := by
  have hpc : ∀ m : ℕ, ((Icc 1 m).filter Nat.Prime).card = Nat.primeCounting m := by
    intro m
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    congr 1; ext p; simp only [mem_filter, mem_Icc, mem_range]
    exact ⟨fun ⟨⟨_, h2⟩, hp⟩ => ⟨by omega, hp⟩, fun ⟨h1, hp⟩ => ⟨⟨hp.pos, by omega⟩, hp⟩⟩
  have hunion : (Icc 1 b).filter Nat.Prime = (Icc 1 a).filter Nat.Prime ∪ (Icc (a + 1) b).filter Nat.Prime := by
    ext p; simp only [mem_union, mem_filter, mem_Icc]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; by_cases hpa : p ≤ a
      · exact Or.inl ⟨⟨h1, hpa⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
  have hdisj : Disjoint ((Icc 1 a).filter Nat.Prime) ((Icc (a + 1) b).filter Nat.Prime) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    have := (mem_Icc.mp (mem_filter.mp hp1).1).2; have := (mem_Icc.mp (mem_filter.mp hp2).1).1; omega
  have hcard := card_union_of_disjoint hdisj
  rw [← hunion, hpc b, hpc a] at hcard; omega

private lemma group_H3_lhs {n : ℕ} (_hn : 256 ≤ n) {f : ℕ → Bool} (hf : state 23 = some f) :
    (∑ p ∈ ((Icc (n / 13 + 1) (n / 2)).filter Nat.Prime),
        |(∑ i ∈ Icc 1 (n / p), (if digit f i then (1 : ℤ) else -1))|) =
      ((Nat.primeCounting (n / 3) : ℤ) - Nat.primeCounting (n / 4)) +
      ((Nat.primeCounting (n / 5) : ℤ) - Nat.primeCounting (n / 6)) +
      ((Nat.primeCounting (n / 7) : ℤ) - Nat.primeCounting (n / 8)) +
      2 * ((Nat.primeCounting (n / 8) : ℤ) - Nat.primeCounting (n / 9)) +
      ((Nat.primeCounting (n / 9) : ℤ) - Nat.primeCounting (n / 10)) +
      ((Nat.primeCounting (n / 11) : ℤ) - Nat.primeCounting (n / 12)) +
      2 * ((Nat.primeCounting (n / 12) : ℤ) - Nat.primeCounting (n / 13)) := by
  have hf12 := state23_false_le12 hf
  have hmem : ∀ p ∈ ((Icc (n / 13 + 1) (n / 2)).filter Nat.Prime), 2 ≤ n / p ∧ n / p ≤ 12 := by
    intro p hp; obtain ⟨hI, hpr⟩ := mem_filter.mp hp; obtain ⟨hlo, hhi⟩ := mem_Icc.mp hI
    have h1 : 2 ≤ n / p := (Nat.le_div_iff_mul_le hpr.pos).2 (by omega)
    have h2 : n / p < 13 := (Nat.div_lt_iff_lt_mul hpr.pos).2 (by omega)
    omega
  have hcongr : (∑ p ∈ ((Icc (n / 13 + 1) (n / 2)).filter Nat.Prime),
      |(∑ i ∈ Icc 1 (n / p), (if digit f i then (1 : ℤ) else -1))|) =
      ∑ p ∈ ((Icc (n / 13 + 1) (n / 2)).filter Nat.Prime), weightK (n / p) := by
    refine sum_congr rfl fun p hp => abs_sum_eq_weightK hf12 (hmem p hp).1 (hmem p hp).2
  rw [hcongr]
  have hfiber : ∀ k ∈ Icc 2 12,
      (((Icc (n / 13 + 1) (n / 2)).filter Nat.Prime).filter (fun p => n / p = k)) =
        (Icc (n / (k + 1) + 1) (n / k)).filter Nat.Prime := by
    intro k hk; obtain ⟨hk2, hk12⟩ := mem_Icc.mp hk
    ext p; simp only [mem_filter, mem_Icc]; constructor
    · rintro ⟨⟨⟨hlo, hhi⟩, hp⟩, hdiv⟩
      have h1 : k * p ≤ n := (Nat.le_div_iff_mul_le hp.pos).1 (by omega)
      have h2 : n < (k + 1) * p := (Nat.div_lt_iff_lt_mul hp.pos).1 (by omega)
      have hp_hi : p ≤ n / k := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact h1)
      have hp_lo : n / (k + 1) < p := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [mul_comm]; exact h2)
      exact ⟨⟨by omega, hp_hi⟩, hp⟩
    · rintro ⟨⟨hlo, hhi⟩, hp⟩
      have h1 : p * k ≤ n := (Nat.le_div_iff_mul_le (by omega)).1 hhi
      have h2 : n < p * (k + 1) := (Nat.div_lt_iff_lt_mul (by omega)).1 (by omega)
      have hd1 : k ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).2 (by rw [mul_comm]; exact h1)
      have hd2 : n / p < k + 1 := (Nat.div_lt_iff_lt_mul hp.pos).2 (by rw [mul_comm]; exact h2)
      have hdiv : n / p = k := by omega
      have hlo' : n / 13 < p := lt_of_le_of_lt (Nat.div_le_div_left (a := n) (by omega : k + 1 ≤ 13) (by omega)) (by omega)
      have hhi' : p ≤ n / 2 := hhi.trans (Nat.div_le_div_left (a := n) (by omega : 2 ≤ k) (by omega))
      exact ⟨⟨⟨by omega, hhi'⟩, hp⟩, hdiv⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => n / p) (t := Icc 2 12)
      (fun p hp => mem_Icc.mpr (hmem p hp))]
  have hterm : ∀ k ∈ Icc 2 12,
      (∑ p ∈ ((Icc (n / 13 + 1) (n / 2)).filter Nat.Prime) with n / p = k, weightK (n / p)) =
        weightK k * ((Nat.primeCounting (n / k) : ℤ) - Nat.primeCounting (n / (k + 1))) := by
    intro k hk; obtain ⟨hk2, hk12⟩ := mem_Icc.mp hk
    rw [hfiber k hk]
    have hsub : ∀ p ∈ ((Icc (n / (k + 1) + 1) (n / k)).filter Nat.Prime), weightK (n / p) = weightK k := by
      intro p hp
      have := hfiber k hk ▸ hp
      rw [(mem_filter.mp this).2]
    rw [sum_congr rfl hsub, sum_const, nsmul_eq_mul, mul_comm]
    rw [card_primes_Icc_eq _ _ (Nat.div_le_div_left (a := n) (by omega : k ≤ k + 1) (by omega))]
  rw [sum_congr rfl hterm]
  repeat rw [Finset.sum_Icc_succ_top (by omega)]
  simp only [Finset.Icc_eq_empty (by omega : ¬(2 ≤ 1)), Finset.sum_empty, weightK]
  ring

/-! ## Section 2: Kernel-verified prime table on `[0, 65730)` via Wheel-210 + Pocklington -/

private def wheel210 : List ℕ := [1, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 121, 127, 131, 137, 139, 143, 149, 151, 157, 163, 167, 169, 173, 179, 181, 187, 191, 193, 197, 199, 209]

private def smallP_g0 : ℕ → ℕ
  | 0 => 11
  | 1 => 13
  | 2 => 17
  | 3 => 19
  | 4 => 23
  | 5 => 29
  | 6 => 31
  | 7 => 37
  | _ => 1
private def smallP_g1 : ℕ → ℕ
  | 0 => 41
  | 1 => 43
  | 2 => 47
  | 3 => 53
  | 4 => 59
  | 5 => 61
  | 6 => 67
  | 7 => 71
  | _ => 1
private def smallP_g2 : ℕ → ℕ
  | 0 => 73
  | 1 => 79
  | 2 => 83
  | 3 => 89
  | 4 => 97
  | 5 => 101
  | 6 => 103
  | 7 => 107
  | _ => 1
private def smallP_g3 : ℕ → ℕ
  | 0 => 109
  | 1 => 113
  | 2 => 127
  | 3 => 131
  | 4 => 137
  | 5 => 139
  | 6 => 149
  | 7 => 151
  | _ => 1
private def smallP_g4 : ℕ → ℕ
  | 0 => 157
  | 1 => 163
  | 2 => 167
  | 3 => 173
  | 4 => 179
  | 5 => 181
  | 6 => 191
  | 7 => 193
  | _ => 1
private def smallP_g5 : ℕ → ℕ
  | 0 => 197
  | 1 => 199
  | 2 => 211
  | 3 => 223
  | 4 => 227
  | 5 => 229
  | 6 => 233
  | 7 => 239
  | _ => 1
private def smallP_g6 : ℕ → ℕ
  | 0 => 241
  | 1 => 251
  | 2 => 257
  | _ => 1
private def smallP (i : ℕ) : ℕ := match i / 8 with
  | 0 => smallP_g0 (i % 8)
  | 1 => smallP_g1 (i % 8)
  | 2 => smallP_g2 (i % 8)
  | 3 => smallP_g3 (i % 8)
  | 4 => smallP_g4 (i % 8)
  | 5 => smallP_g5 (i % 8)
  | 6 => smallP_g6 (i % 8)
  | _ => 1

private def blockMask210_g0 : ℕ → ℕ
  | 0 => 0xa28028208820a00a08800228a20208828828208a20a08a28ac
  | 1 => 0x200808808220820208a00820008a20008028828208200a08a2002
  | 2 => 0xa20828208020a08200820000a00208808808008a2020882802
  | 3 => 0x200a28028008020008808820220820200808020208800a0822802
  | 4 => 0x200828028220020808208800208220200808800008a20008a2000
  | 5 => 0x200800828208800808208020200a00000820808208a2000082802
  | 6 => 0x828808228800200800020208200000000828008a20a08a0000
  | 7 => 0xa20800008020a08a08800220220208820020200200208a2802
  | 8 => 0x200a28820008000808008020028820000820820200a00200a2000
  | 9 => 0x200a28008200800200a00820228820208000028000a0000820800
  | 10 => 0x200220820228000808a00020208800000800020200a20a0002800
  | 11 => 0x20000008820200208800208200208828820008220a0800002
  | 12 => 0x200828808228820808a00800200220200028008000020a0880802
  | 13 => 0x20020080820802020000882020880020002882800802000880802
  | 14 => 0x200028020000208800820020220008808028000000a0822000
  | 15 => 0x200220028220820a00000020028a00000808808200220800a2000
  | _ => 0
private def blockMask210_g1 : ℕ → ℕ
  | 0 => 0xa00828228020800808000028a20200020000208000a0002802
  | 1 => 0x200a08000020820200808820008a0020002082020882000802802
  | 2 => 0x200000800008800a08a08800020220008028800200a0000822000
  | 3 => 0x800028800208a00020020a00208000828000020a0822800
  | 4 => 0x200208000200820200a00800000020208028028200a00a00a0802
  | 5 => 0x20820200020800a0000022882000802800020822080002800
  | 6 => 0x220028228800000808000220a00008008008200820a08a0002
  | 7 => 0x200028028220820008a00820208a0020082000800820080000002
  | 8 => 0x22880002002020080880020800000082082800822000080800
  | 9 => 0x828820028820208208000000220008020008208000a0800800
  | 10 => 0x200a28828000800000008020220820000008828008a00008a0800
  | 11 => 0x200a0882822002080820802022000000082880000820080882000
  | 12 => 0x20082080020882020000880000820000002000800880000820002
  | 13 => 0x200200828208020000808820228000008020020200a0080800802
  | 14 => 0x8020220000a0000082000002020082082820082020820802
  | 15 => 0x200828028020800a08000800020020200008828200a2000080800
  | _ => 0
private def blockMask210_g2 : ℕ → ℕ
  | 0 => 0x208808000800a08200020228800008028028000a0000022000
  | 1 => 0xa08008200000200800800220020208008820208220a00a0000
  | 2 => 0x20002802002802000800000020882020082880020802000080800
  | 3 => 0x200a08808208020200a0880002820000800082000080000080002
  | 4 => 0xa20020008820008808820220000208800020008800a0822002
  | 5 => 0x2002800882020020800022882000800800820800000880000
  | 6 => 0x808820008000008208020228200200820008000020a0002000
  | 7 => 0xa00808200800000800820008a20008820000208a00a0080002
  | 8 => 0x200a00020200800008a00820200200000000820008800a0880000
  | 9 => 0x200220000220000808208820020820208808808200020800a2000
  | 10 => 0x200028828000000a08008020220800000020800008a00200a0802
  | 11 => 0x20020800822002080800882000882000082002000002020082800
  | 12 => 0xa28028200820800208000020a20008808000200a2000020002
  | 13 => 0x82002822080080020000000022020800802000820020822800
  | 14 => 0xa08008220020808008820028000208820028000020200a0002
  | 15 => 0x200a08000028000000a0000000082000080802820002080022002
  | _ => 0
private def blockMask210_g3 : ℕ → ℕ
  | 0 => 0x20002880820880000800800020022020880802820000080882800
  | 1 => 0x200200800228800008a00000020200000800800208a0080802800
  | 2 => 0x200008800008820800808800208220200000808000000a0002002
  | 3 => 0x820028200020a0820082000000020080802000080020882002
  | 4 => 0xa20000208800a00a00800008000008020808200020200a0000
  | 5 => 0x808820020020208008820220000008000800008a00a0080002
  | 6 => 0x200000808000820a0800880000882000800800820080020002800
  | 7 => 0x20020028000a0080880000800000800880000882020000002
  | 8 => 0x200820028208800208200800008800000828820208200208a0000
  | 9 => 0x28808200000208a08800000a0000082880000022000020802
  | 10 => 0xa2000000880020800002002022020802802800800080820000
  | 11 => 0x820808000820a0020082020822020800082000880080880802
  | 12 => 0x20080802000082000880002020082020000800820822000082802
  | 13 => 0xa2800022082020800800022822020880000000080080082800
  | 14 => 0x200a0000000882080880880000820020882000000080020822000
  | 15 => 0x882002800080020000002822000880082000002020080800
  | _ => 0
private def blockMask210_g4 : ℕ → ℕ
  | 0 => 0x20002080820002080020080020002000802000800802020820802
  | 1 => 0x200008028000020200808000228200000828028008a20a0080000
  | 2 => 0x208000220000a00a00000008800000028020208a00008a2000
  | 3 => 0x2820000080020080000880020882000000002000022802
  | 4 => 0x200800020028020808808820028000200000820008a0000802002
  | 5 => 0x200020008008800208a08000000a0000002882820880020002000
  | 6 => 0x20880802800080800882020002000880880820822080822000
  | 7 => 0x20802020880080800002000880000002000800822020082000
  | 8 => 0x200820808028020a08800020208020000820800200200200a0802
  | 9 => 0x200020008800008208020220020008008020208800a0080002
  | 10 => 0x200a28800000000008808820028a00200800820000a0020080802
  | 11 => 0x200000800220820800a0880002000000002080820822000820800
  | 12 => 0x28008000808208800228a2000002000000820080002800
  | 13 => 0x828008020800200008000000820008800028208000008a2000
  | 14 => 0x2082020800020080000020822000002880020822080000002
  | 15 => 0x200000220020800800000220a00008008828000a0020022000
  | _ => 0
private def blockMask210_g5 : ℕ → ℕ
  | 0 => 0x20828000800008208820000a00208808000000800a0800800
  | 1 => 0xa20028200020200000800208020208000800000820808a0802
  | 2 => 0xa0002022882000080802020822000082800000002000080800
  | 3 => 0x220008028000a0880002002000020080082820822000082002
  | 4 => 0xa00800008000a08000020028020200020800000a00200a0000
  | 5 => 0x200a28000000800000a0882002800020082802820020080002002
  | 6 => 0x20022800022082080080802002000020802882800002020020002
  | 7 => 0x8820220820008008800020220008008008000a20800a0000
  | 8 => 0x808020000020000200000208800000020028000a2000802002
  | 9 => 0x20000000802000020000000020882000800080820020020800802
  | 10 => 0x828220000800208000220200000820008008000000a2800
  | 11 => 0x200808008000820200800820020a20000028000208000a0000800
  | 12 => 0x820020820a08200820228a2000800882820000000002000
  | 13 => 0x20020080802802080000800000000000082080020820020802802
  | 14 => 0x200200808200000a00000820200a0000082002020002000882800
  | 15 => 0xa20008208820800800020200220000828020008a0020802800
  | _ => 0
private def blockMask210_g6 : ℕ → ℕ
  | 0 => 0x200a2082020880000020080002020020002800800020000822002
  | 1 => 0x20028200800800a0000022800000002802000022020880000
  | 2 => 0x200028008228800800a0080020020000800002800800080082000
  | 3 => 0x28000220020200808000228020208000808000000000a0000
  | 4 => 0x28808020820208800020008200200000828000000808a2802
  | 5 => 0x20020882022800000020800022880000002080800002000020802
  | 6 => 0x228028028020208a00000020a2000882882000800000002000
  | 7 => 0x200008800220020008200820028020008008000200800800a0000
  | 8 => 0xa0880020082080020002000082020000800020020080880802
  | 9 => 0x200200008000000008800020028820008820028000a0020822002
  | 10 => 0x200020820200000200208020028000208000000008800808a2800
  | 11 => 0x200800020228000a08000000000a2000082802000020080002800
  | 12 => 0x208028200000000208800008820200008028008220200a0800
  | 13 => 0x200208020228800a00a0882020080000802800020800080020800
  | 14 => 0x228008020000800000800020a2020002080800080080020000
  | 15 => 0x80080000080020020002000800020000002800800020820802
  | _ => 0
private def blockMask210_g7 : ℕ → ℕ
  | 0 => 0x800000028020a08000000228800208820020008a20200a0800
  | 1 => 0x800828020820208800800000a2020800800800082080822800
  | 2 => 0x22002022882080820802002080020880082020022080020000
  | 3 => 0x200000808008000000008000000220200820000208000a0080002
  | 4 => 0x880020802020080002022000000880002820800080082800
  | 5 => 0x22000800080000080082020820020000002020020000800002
  | 6 => 0x200a08800200800008a0080002002000080882000020020082002
  | 7 => 0x820028200820000208820008020008000800008a0000800000
  | 8 => 0x200008000208020208800020028a0000000002020882020080000
  | 9 => 0x82800822800080000880020000000000002820882020002002
  | 10 => 0x80002820000080880082020002000802000820802000882002
  | 11 => 0x808800228000800800020220a00208020008000820000a0800
  | 12 => 0x20020080002080020820802020020000082880800080000002002
  | 13 => 0x20080082020802020820002000802020000880800880000022802
  | 14 => 0x20000082020800000020800020022000080000020022020080000
  | 15 => 0x200028008020800808008000208000200000828208a00a0822800
  | _ => 0
private def blockMask210_g8 : ℕ → ℕ
  | 0 => 0x22082800080080020800020820000082880000820000802802
  | 1 => 0x200028820020800a00000020008200200000000200020000a2002
  | 2 => 0x20000082800002020020880002802000000082000002020000000
  | 3 => 0x8828000800008200020008200000028000000200a00a0000
  | 4 => 0xa00020200800000008800008820208828008208800a08a2000
  | 5 => 0x2002802802080080082000022020000880020002080822800
  | 6 => 0x200000008028020208a00000000000200808020000a0000800800
  | 7 => 0x200a0880000880020800080020002020880002820082000000002
  | 8 => 0x828000020800808200800020a2020800882800882080082800
  | 9 => 0x20000800800082080080800002022020002080000882000880002
  | 10 => 0x820800208020a08000020000020008800000208a2020000000
  | 11 => 0x200a20000200020208200020208020000800020200200800a0802
  | 12 => 0x80082022800000020880000020000802000020082020800802
  | 13 => 0x200020008000000a0800800020800000002002820000080880002
  | 14 => 0x20002800002080000080080000822000000002820880080022000
  | 15 => 0x2002020802080080800002880020882082800020020020000
  | _ => 0
private def blockMask210_g9 : ℕ → ℕ
  | 0 => 0x200008800000800a00000800008200008820800200000a0082002
  | 1 => 0x820820000000008000800028800200800808008a00000a0000
  | 2 => 0x20082802802002020800002020082000000080020882020020802
  | 3 => 0x20082002002080020800000020820000080882000020000800802
  | 4 => 0x208808228020808800000220a20000828808000a0000000802
  | 5 => 0x808808000000000000000008a20200000800008820a0020000
  | 6 => 0x800800008820208000800008200008020800008a0080022800
  | 7 => 0x200020200800200a00000008000208000028000200800a2800
  | 8 => 0xa00008020820208a0800002800020800802020082000000000
  | 9 => 0x22800822800000000882000880000802002820080020002800
  | 10 => 0x228000008820800800800000a00208028020000220a0882002
  | 11 => 0x80000002882000820000000082000800802820002020882800
  | 12 => 0x200200028200020a00000800020000008828000000a2020880800
  | 13 => 0x200008028000000208200020200a0000880080820080020822002
  | 14 => 0x200008228800a0020802002800000000080000080080880802
  | 15 => 0x200a0880820002000880800020082020080880000002000882002
  | _ => 0
private def blockMask210_g10 : ℕ → ℕ
  | 0 => 0x200208000228020a00800020200800000800000008220208a2002
  | 1 => 0x200000800000020800008820200200008800020208200000a0002
  | 2 => 0x228000000800800a0082002880000000000000022000082800
  | 3 => 0x200808000200000800a08020008020208028800200820a0800002
  | 4 => 0x200008000208800a08000000020820000828028008800a0020000
  | 5 => 0xa2800002002000000800022802020080800020082020820002
  | 6 => 0x200828000008800000000020000a0020080000820002000820800
  | 7 => 0x20020082000002080000800000020020880800800822020082800
  | 8 => 0x2002802000880082020020000802000800882080000802
  | 9 => 0x820000000000000800208a00008800000208a20800a0002
  | 10 => 0xa00008020800800a08000020a20000008008208000a0000000
  | 11 => 0xa00800200820800000800008a2020802080820020000802002
  | 12 => 0x82080820002020800802002002020000880000020080020800
  | 13 => 0xa20000008800208a0082000080000000000820080000802800
  | 14 => 0x20080002022002080820800020082020000080800880080880802
  | 15 => 0x220028220800a00200820008020008008008000a20a0020800
  | _ => 0
private def blockMask210_g11 : ℕ → ℕ
  | 0 => 0x80000800082000020080000022020080002820082000082000
  | 1 => 0x200828800028000808a00000008800008020000208000a0080802
  | 2 => 0x20082882002802020020882022080000800082000080020020000
  | 3 => 0x200028000000020000000800020a0000002080820080020020002
  | 4 => 0x22880000882080000000000802020080802020800080002800
  | 5 => 0x20000880820802000880000002080000002000800082020000002
  | 6 => 0x200020800008000228220008800820200200000a0800
  | 7 => 0x200800028200800000a08800200000000008000000000a08a0002
  | 8 => 0x820020000800808000800028020208028808200020a0002800
  | 9 => 0x22800022000000800082002080000802880020020000820802
  | 10 => 0x8028228020200808020000a2000082000820882020080000
  | 11 => 0x8020220000200800800200a2020002800020880080800000
  | 12 => 0x808808000000808800800000200208008020000200a0880000
  | 13 => 0x220808208020a00a0800002020020080800800082020082000
  | 14 => 0x820800000800000a0800022000020880800020002020000002
  | 15 => 0x8208000008008820000800008800808200a00000a2002
  | _ => 0
private def blockMask210_g12 : ℕ → ℕ
  | 0 => 0x20080080820880080080000022880000000080000022080800000
  | 1 => 0x20000000802880000000000002802000080082020800020002002
  | 2 => 0x20082080000082000880080022820020882002000800080880800
  | 3 => 0x82802000880000000880000822020002082000080000800800
  | 4 => 0x208020200000000800020020820008028820200a00208a0002
  | 5 => 0x200000008220000a08200020020020008020000000a00200a0800
  | 6 => 0x208028000020200800000008200200808820008220a0822000
  | 7 => 0x20002800802882080020002020882020002002820000000880800
  | 8 => 0x200220828020020000808000000200208028020000800008a2000
  | 9 => 0xa2082002080020080082020002020802800000800020022800
  | 10 => 0x8000020020a00200000200000200808800208a2080822000
  | 11 => 0x20080800000882000820002020802020082880820802000082800
  | 12 => 0x20020000820080020080082020082020800002800000000882002
  | 13 => 0x80020002080080080002020000800080020080000022002
  | 14 => 0x208020008000808a0800000000000000802820000080800802
  | 15 => 0x808028000820008a0082002880000002800000800020020800
  | _ => 0
private def blockMask210_g13 : ℕ → ℕ
  | 0 => 0x200000800200000000000020228a2000082000000022080000800
  | 1 => 0xa00020020800800a0880000822000882802020080000800002
  | 2 => 0x20028228820200000020008a00200808008000000a0880802
  | 3 => 0x20020882020000000880000000800000082802000820000000000
  | 4 => 0x200008028008800000208820200a2000000080800080020822800
  | 5 => 0x200200808000820200200020220000200800808008a0000800800
  | 6 => 0xa0882800000000820002020000000002080000880080882000
  | 7 => 0x28808028020008808000220020008000000008200a0000800
  | 8 => 0x20022002020080000820802000000000082080020080020020002
  | 9 => 0x200220820008000000200820008820200008020000800200a0000
  | 10 => 0x200808008220800000000000208000208020020208a2000000000
  | 11 => 0x200228020000820808000000220a0000800802800002080000000
  | 12 => 0x800020000000a0020080002820000082802000002020080000
  | 13 => 0x200008028000820200800000200220200800820008220a0000002
  | 14 => 0x200a08800000000a0020880000880000800882800080020882000
  | 15 => 0x80000880000000080000080020000800800802080800002
  | _ => 0
private def blockMask210_g14 : ℕ → ℕ
  | 0 => 0x200020008000200000020028820208808000208000000a0802
  | 1 => 0x200008020028020000a08000200a0020000080820882020080002
  | 2 => 0xa2000802080020080802002080000802082020822080000000
  | 3 => 0x800800208000200a00820028000000028800008a00a0000800
  | 4 => 0x82000002000020820000000022020800880820002080800002
  | 5 => 0x200008020020020200008000008820200020800000200a0080002
  | 6 => 0x20882820080020020000022802000800800020022000002800
  | 7 => 0x28800800a00000220200008800020200000a0822000
  | 8 => 0x800020800a00a00800000a2020080082800822080002800
  | 9 => 0x200028808200000800800800208a0020082002800080000820000
  | 10 => 0x828000008020000a00020200000008008828200020a0020000
  | 11 => 0x200a00828200000200008800220200008800828000a00000a2000
  | 12 => 0x20082800800080020002002880000082080020082000000000
  | 13 => 0x800228020a00000020008200008020020200220800a2000
  | 14 => 0x200008208000a08808020208020200028800200a0000082800
  | 15 => 0x22080022000080880802000022000802800000022080020000
  | _ => 0
private def blockMask210_g15 : ℕ → ℕ
  | 0 => 0x828820000000a0880080020082000000002800020000820800
  | 1 => 0x800882000800800020002000002002000022000020000
  | 2 => 0x20220000a0020800002080020002800020802020082002
  | 3 => 0x200800800228800000800820008a00000800000000200a0022002
  | 4 => 0x200a08828208000008000020028a0020000080000880000820002
  | 5 => 0x200200820000820208008800200200200008820200020a0800800
  | 6 => 0x20082000802802000820080002800020000002820000080882000
  | 7 => 0xa00820000020800800020008a0000080800800082020800002
  | 8 => 0x200000808220020008000020020a2000802080000820000800002
  | 9 => 0x80000000880000800000000022020082800000000080800802
  | 10 => 0x200208000208000000808800020000008808820200a0020020802
  | 11 => 0x200028008220000a0000080000882000002000800802000820802
  | 12 => 0x20022002022802020000880000002000880002020882080020000
  | 13 => 0x220008020000a00a00000020a00000008808000a00800a0000
  | 14 => 0x20000080000880000080000020022000080882000022000082000
  | 15 => 0x200000020028000208008000008800208820828008a0000080002
  | _ => 0
private def blockMask210_g16 : ℕ → ℕ
  | 0 => 0x808008008820000a0882000022020000800820000080822000
  | 1 => 0x220020020800800008020200000200800800000a0080820000
  | 2 => 0x20882000800080880800020802020000800000002000002002
  | 3 => 0x28800220020a00008800228800000800008208000a0882800
  | 4 => 0x800808208000800000820220000000820800008000a0820002
  | 5 => 0x80800022080020080800002802000000880800020000880000
  | 6 => 0x200a20820000000808000800008020208000008200220a0000002
  | 7 => 0x200000020020000808000020228a0000800002000000020082000
  | 8 => 0x82802802080020080000000820020000802000800020020002
  | 9 => 0x82080822882020820000020000000800882000820080822800
  | 10 => 0x20028000000208200800008000200028820000a2020000800
  | 11 => 0xa20008028000000a00800020220000800020200800a0820800
  | 12 => 0x200a2080020082080020002020082020080000020000080080000
  | 13 => 0x208020220000008800020028200000800000200a2020082800
  | 14 => 0x20022800020002000800082022800000882080000802080002802
  | 15 => 0x20020080800880020020880000000020882000020820080082802
  | _ => 0
private def blockMask210_g17 : ℕ → ℕ
  | 0 => 0x200000020008800a00808020000a0000802800820080020880800
  | 1 => 0xa00000200820000200800000020008000808200820000a0002
  | 2 => 0x208808220020200800800220220000000020208000800a0000
  | 3 => 0x220000208000a00008000020820200800008200a2080800002
  | 4 => 0x200028800020000a0080000020822020800880020000080022000
  | 5 => 0x200a2000000800080880000000020000002082800822020880002
  | 6 => 0x82080002082000000800000022000002802800802080802800
  | 7 => 0xa0002020800080820002002082020000880000020000802800
  | 8 => 0x20020800800880000820002022822020000000000000080000000
  | 9 => 0x200a00800200020200808000220820008020808200a0000082802
  | 10 => 0xa00808208020200a0802020000000000002020080000882002
  | 11 => 0xa08820000000800208800020000008800800000a2000822800
  | 12 => 0x20000020020800808000208800208000808200000a0880800
  | 13 => 0x880800880020000802000820000080800000002020002000
  | 14 => 0xa08000000820200000000028200200820800008a00a0820000
  | 15 => 0x80820002000800080020080000802082000800000880002
  | _ => 0
private def blockMask210_g18 : ℕ → ℕ
  | 0 => 0x20080002802802080820882002000000000000800820020022000
  | 1 => 0x200a0000802000000000802000080020802880000882020002000
  | 2 => 0x808000000020808008800008200000000020200820008a2002
  | 3 => 0x820200000808000020200200000000008000a0080080800
  | 4 => 0x808800208800a0800002000002020800002800082000882800
  | 5 => 0x820800200020808200820208220008820000200000a0822000
  | 6 => 0x20002080002000000080802000082000082000000020000020800
  | 7 => 0x28828020000200008020008820200000820200220a0020800
  | 8 => 0x8800008800808a00000200000000020008208200a0000800
  | 9 => 0x2000802080000020880020882020000000020800080002000
  | 10 => 0x2002020080080800002000880000082000820802000820802
  | 11 => 0xa28028000000200a0800020800000880802000002020000802
  | 12 => 0xa00008000000200008800200820000820808000000a0000000
  | 13 => 0x200800828008020808200820008a0020000880000002080000002
  | 14 => 0x20020882802802000080002020820000082080020880000880002
  | 15 => 0x200020008220800808008000208020200820828000220200a0000
  | _ => 0
private def blockMask210_g19 : ℕ → ℕ
  | 0 => 0x22000820802000020000002000020002082000000000822002
  | 1 => 0x820208000000a00020008a0000002000800020080022000
  | 2 => 0x28008200000008800020200000000020808000a0000880800
  | 3 => 0x20022800000082080880802002802000800000000080020082000
  | 4 => 0xa08000220000000208000200a0000800080000002020002000
  | 5 => 0x200800020200800008a00020208000000800020008020a0000802
  | 6 => 0x20002080002802000080000020080000882880000820020880802
  | 7 => 0x200000800020000000a0080022082000800802000880000022000
  | 8 => 0x200a20828008020000208800220020200800828000820808a0002
  | _ => 0
private def blockMask210 (blk : ℕ) : ℕ := match blk / 16 with
  | 0 => blockMask210_g0 (blk % 16)
  | 1 => blockMask210_g1 (blk % 16)
  | 2 => blockMask210_g2 (blk % 16)
  | 3 => blockMask210_g3 (blk % 16)
  | 4 => blockMask210_g4 (blk % 16)
  | 5 => blockMask210_g5 (blk % 16)
  | 6 => blockMask210_g6 (blk % 16)
  | 7 => blockMask210_g7 (blk % 16)
  | 8 => blockMask210_g8 (blk % 16)
  | 9 => blockMask210_g9 (blk % 16)
  | 10 => blockMask210_g10 (blk % 16)
  | 11 => blockMask210_g11 (blk % 16)
  | 12 => blockMask210_g12 (blk % 16)
  | 13 => blockMask210_g13 (blk % 16)
  | 14 => blockMask210_g14 (blk % 16)
  | 15 => blockMask210_g15 (blk % 16)
  | 16 => blockMask210_g16 (blk % 16)
  | 17 => blockMask210_g17 (blk % 16)
  | 18 => blockMask210_g18 (blk % 16)
  | 19 => blockMask210_g19 (blk % 16)
  | _ => 0
private def blockComp_g0 : ℕ → ℕ
  | 0 => 0x1000
  | 1 => 0x42043002001080041
  | 2 => 0x20430010c1102002040003
  | 3 => 0xc00810030400840c2040100
  | 4 => 0x810c2100181101002143040105
  | 5 => 0x50021020050030460800c0101140
  | 6 => 0x11800421000431c5103081180043181
  | 7 => 0x40010860041c30041401c2003
  | 8 => 0x890c01821010011480870021410c8
  | 9 => 0x60c50040432400011c31412020c4006
  | 10 => 0x52461c11022860401c8040083001140
  | 11 => 0x44200283047100180203144081081100
  | 12 => 0x70800c01c90c4045182001242
  | 13 => 0x1471080402410ca0830052c0282006201
  | 14 => 0x2890462c00450c00872400811062050c0040042
  | 15 => 0x204a18700308504220b001106003144
  | _ => 0
private def blockComp_g1 : ℕ → ℕ
  | 0 => 0x2402c1006040304003284001203242180
  | 1 => 0xb0401031cd2801410c12000c404c1c2
  | 2 => 0x10814008730018a08100b084009007045083
  | 3 => 0x4c2ca1c90040080440023410860401c50c1
  | 4 => 0x2c420114200324d14318c040002183200
  | 5 => 0x60022410c408a1430440403800883440090c0
  | 6 => 0xd0800810c038a0052c21c124604c200
  | 7 => 0x28014308100004204c38300624404714a
  | 8 => 0x1411020480053c60431cb00428300100734118f
  | 9 => 0x2c13400020c818400b0d008128e0020040cc
  | 10 => 0x24108818f0401470ce1841401c4080049
  | 11 => 0x4300700b10540100008c14120004b
  | 12 => 0x3010101070c100204b18928e3000c10863440c23c9
  | 13 => 0x334000144210100810718d280080148182
  | 14 => 0x439024100510008a20c0012431c11000813cc
  | 15 => 0x31c800c3421431c10800c015118128d002
  | _ => 0
private def blockComp_g2 : ℕ → ℕ
  | 0 => 0x100638d48f0430480c20010013852420042c0
  | 1 => 0x200118a2034001c400605124a14308b005
  | 2 => 0x2000813ce1071430012c00460c40093ce042107
  | 3 => 0x30900013060850090812060010d200a40b1c2
  | 4 => 0x8434f00c00124044a0420450c400f00e
  | 5 => 0x110460d00424c800b04214a002201407140049183
  | 6 => 0x304020614244a00400c20048100510f04b0c0344
  | 7 => 0x1d208004d08318100b0c908010740324504c
  | 8 => 0x10061000490920ce28014108d1c90111000ca046
  | 9 => 0x1010cc00e1800c10041830400882d31d1
  | 10 => 0x14f0930012820444401cc14009204308b1c0
  | 11 => 0x10134214e2d320110004300d18524a040480
  | 12 => 0x141080120802810ce20f08740130a0c0
  | 13 => 0x4018430114b2403424000c80531870402c3081
  | 14 => 0xf3090460022141412401cf002193004083
  | 15 => 0x1530c10111c024240150e0800441cd0ca1000c1008
  | _ => 0
private def blockComp_g3 : ℕ → ℕ
  | 0 => 0x32461c504b00231510d0804012c5380102
  | 1 => 0x802870c62c00801551c3054009040444081008
  | 2 => 0x10c200c04a1050015840cf50030d2c148808e044
  | 3 => 0x3410020104831d118500354920100a18100408f
  | 4 => 0x620508004004934021058454215100350a18108e
  | 5 => 0x8a0494c010530308a0160400840ce2c10cf001
  | 6 => 0x4830481421c11100570800d5001303192007200
  | 7 => 0x608c0070c11000405d324d0d614c08120e1cf109180
  | 8 => 0x20510894006060053c204b00a04d443
  | 9 => 0xc910534b00e09724a0401822c400d20004e0c4
  | 10 => 0x14d228200b0405180460c03c11c10800c5013401
  | 11 => 0x2481010831520031411c008c1060800d1
  | 12 => 0xe00304b64220028500f5010060cb00a090040
  | 13 => 0x2880060c110008e1c10113420c13c51c8544
  | 14 => 0x4002893910013021030010445800901c0181485
  | 15 => 0x1304518004c0022451830403832ca507001113141095
  | _ => 0
private def blockComp_g4 : ℕ → ℕ
  | 0 => 0x40492c600d5c21c83c20c501200c044594043240
  | 1 => 0xd6151012031c10842823001803c04410c0
  | 2 => 0x810035411d70023c04cd1020502c3181142012
  | 3 => 0x180c00812c510920c3410040401c644e04f143016304090
  | 4 => 0x62050835002811c34002d2199040580211086
  | 5 => 0x1c32c10805d400a0c204014d042010044013089
  | 6 => 0x8a2c45d348600730164310014400828d
  | 7 => 0x114019108101520101210224b0013c20010ce600241
  | 8 => 0x8d00808055150118e10008914c1180c7
  | 9 => 0x82c300c0470026441812400420d04c00c0056384
  | 10 => 0x110031192000453400c204e0c6007111296
  | 11 => 0x2075c34c200110c15548004a3c0054089181003
  | 12 => 0xc05c518e05a10f4c20403490801d238108c003040
  | 13 => 0x101230214300a1090034082cf1d8046043094016
  | 14 => 0x2cc0101413c434148008500b25560808034a103047
  | 15 => 0x5d60540c620100314911008c00144301a0401c204a
  | _ => 0
private def blockComp_g5 : ℕ → ℕ
  | 0 => 0x104c40403c318008104700d2950440c201900e08b
  | 1 => 0xe58521305b08004d1c260f1000c90591c2005
  | 2 => 0x500405a14050200108300c00710634804a2400c2
  | 3 => 0x608e4401502400942c14ca092100543046417
  | 4 => 0x10803d62800c110505820064705318004400809a0c1
  | 5 => 0x8100e1c900a20300115b44300518335708b
  | 6 => 0xcf08101b6060421c800e00c0c9111055002
  | 7 => 0x803070d60592112c608300c04011004500a540
  | 8 => 0xcf00a1021561810091c40050811833810895174812c0
  | 9 => 0x10044496416022921c33801810034dc15008800d50b04c
  | 10 => 0x143c13421000897112c448600220d04e003045004688
  | 11 => 0x95045400470010cf28040219a0c55c0203006045
  | 12 => 0x31b14160254100b04301708304700448d05d
  | 13 => 0x60004408a01604f0090484053831000800c4086640
  | 14 => 0x1a18300908154c5801844d244900504a41b08b103
  | 15 => 0x300120054f2c90811801411c048004320f
  | _ => 0
private def blockComp_g6 : ℕ → ℕ
  | 0 => 0x2801400c444b58200110a1876500804c3341084
  | 1 => 0x139b14d0c00424015863005086405c60427040c04c1
  | 2 => 0x4430530c275a09c0440100d700a2022c7009300
  | 3 => 0x1d1803810c42400810020481841433921cc29804f002
  | 4 => 0x68200c18d0440072402821570431c100b602
  | 5 => 0x110900042016c70d25400d73414c014b440382043
  | 6 => 0x24108064010504d01c2980402434c8001146
  | 7 => 0x48174264f0c41402825861c20016042c1280304094
  | 8 => 0x200350130004668014a08700408300d2516c3001
  | 9 => 0xc110700f08150b79100838708100210304f141
  | 10 => 0x70800c020215024134100c45311c48100b140199
  | 11 => 0xdb09d00100405430300e5c20c605500a3de489644
  | 12 => 0x29c4c14002c80871437c4040040344686050007
  | 13 => 0x20a08319805268058030b0845410061c0
  | 14 => 0x400608b241380083040744501083051402543345001
  | 15 => 0x1400cf05210b08614a6c010c00121378339650d0031c2212
  | _ => 0
private def blockComp_g7 : ℕ → ℕ
  | 0 => 0x34711b7dc04300c20e04a040196080001549
  | 1 => 0x73ca0c01001570991801412c7081004003
  | 2 => 0x354c11304020e745040056085006042253
  | 3 => 0x540151414886030025de0010c269100b340241083100407
  | 4 => 0x44804900b0dc69700328908d1c42c00440461470c2
  | 5 => 0x3c20032d800544c0c118210009380320f0167c040238404a
  | 6 => 0x5800d0405d414700879d04414c0c0581242701
  | 7 => 0x194c109d0061080410c400600f0c11d115b69308010e
  | 8 => 0x1838b08810154140308801b09a1c00491007c3080
  | 9 => 0x50205c734014c0010865042413c249018114c280
  | 10 => 0x40122db0970de40900004508a18408d00e641183
  | 11 => 0x422c31800520c40551c004c0c20192000d6241
  | 12 => 0xc708180040200a7110013027c950301315b3803d8
  | 13 => 0xb19c045342004048243042640485354200058
  | 14 => 0x2c30050864490401ce00384655d00124800404230f00458a
  | 15 => 0x1439700229d04201a40d20304610a00205e
  | _ => 0
private def blockComp_g8 : ℕ → ℕ
  | 0 => 0x5810010020df3486417002de30500404008f1c1
  | 1 => 0x504071401940384200c3c61551200430802411ca0c8
  | 2 => 0x5c60c748100550110244e00d7401956021070df4c2300184
  | 3 => 0xb0160434c141d0896c510f2c3008280443242301002040
  | 4 => 0x58100489134a1400530010891c1088003
  | 5 => 0xc400d1a00493810050040981c81015404900c2
  | 6 => 0x224520168400308430304a3460014ce8403c3002147297
  | 7 => 0x258a00314018d0cf7801c4254810015042003651
  | 8 => 0x5e08814c1010c00442d8040047015081
  | 9 => 0x3120040562430057008823810027c06832921805c2
  | 10 => 0x284600159f1c024128309a0480801993ce04a5d12d0
  | 11 => 0x51090067817580d20020d004508004400d6c3
  | 12 => 0x50956800801411982c01038411c805109300c0c110e
  | 13 => 0x120248605400308f7db05924034210038c2817845c1003
  | 14 => 0x11c36d38060840c53511e310008588f00140300b100
  | 15 => 0xe22800816160142c02452863830971087c100c
  | _ => 0
private def blockComp_g9 : ℕ → ℕ
  | 0 => 0xd00114308a0591021c051a0031010a020601704b441
  | 1 => 0x10305864e08068f1c140b0c17000db101009005188487
  | 2 => 0xc60014100304808500350f31044604028d007
  | 3 => 0xa4c134720338054574204a8d2040802243181002393
  | 4 => 0xe1802600031002013c00210852c10dc002
  | 5 => 0x440c042148f0447822c005354609c0510171010a36c4641
  | 6 => 0x1c52000510c018508a5954000c611b1c0740205242
  | 7 => 0x3023438803da01f2c205d00a1410921cd2440192c2043
  | 8 => 0xc285428e0014245860150011590464c90836001dc
  | 9 => 0x1000244948304c1080d688100604010b0c5001080
  | 10 => 0x10021810cb00a0c00873e1084905741040
  | 11 => 0x807050cf1092c35002074c009668e0811c0046149
  | 12 => 0x41922810c00623866cf10c0805c210700b010065
  | 13 => 0x20204f0060428006511030090630c270004d001
  | 14 => 0x8c510135008a00305211708544020126279d3004c3
  | 15 => 0x30710108004011d0d70180012c53950c401a
  | _ => 0
private def blockComp_g10 : ℕ → ℕ
  | 0 => 0x102810020c80131411ce18c05f01b214402043
  | 1 => 0x3c61c00c808034b1430925c1008606083014009044786
  | 2 => 0x10d11001a408029a04079810e0564138cb04010244c541
  | 3 => 0x2315a04320085c18708d1010002c27c9144014
  | 4 => 0xcc19304b15f3e50426240400c008510009b280
  | 5 => 0xd1541c60420032520040ca05e58d059447080
  | 6 => 0x54e1cb1038010864403080100529412ca38008474124f
  | 7 => 0x641d505b8802047023417da142019203001003042
  | 8 => 0x40810d114c00400f5c2240202643101313002240285
  | 9 => 0x15368218b0c195524580100491e50328024640300205b
  | 10 => 0x1e00308b14110040064c34100748a00658174400f043
  | 11 => 0xd10407d825718100470194200122059a4831c2
  | 12 => 0x21001806c10d504e0c200520b09400d30500728f108
  | 13 => 0x34c04502308098300148241104431309f0072015a10ca
  | 14 => 0x26040d00020c91cd38100b003182120441740
  | 15 => 0x400890c144706615c24004401b046012500
  | _ => 0
private def blockComp_g11 : ℕ → ℕ
  | 0 => 0x40b50004f5dc0890041406c35410850cd1213ca196004
  | 1 => 0x80571e13800531000520e788418c01a141203
  | 2 => 0xb1020018020c701328108500110201978d745
  | 3 => 0x1051d79003420c00541463891c004855d044340982140183
  | 4 => 0x2604384125c0c03120811a215f2400c205180060c056
  | 5 => 0x304095030600724008e2842c60086410020c16100802a7
  | 6 => 0x4962173e70030446c205300610315e015092385122047
  | 7 => 0xc10040012888c20c24c02cc04351d70d0056110801c1
  | 8 => 0x2cf048007a1f0110427120020c604054a10e142
  | 9 => 0x74258418004324c68108a8400840220540c7302280
  | 10 => 0x17007081359a0378904b0016000cd0401084c0
  | 11 => 0x14d0c059929344080600b0440dd1ce0c40550a1023
  | 12 => 0x405020c62050448c0a420061030473c3045009690081
  | 13 => 0x264304400d1482c204018249a0113807cc143
  | 14 => 0x354a78100258800510118060110f093189300401024897
  | 15 => 0x48c22263092823816808831db44634010204370038b
  | _ => 0
private def blockComp_g12 : ℕ → ℕ
  | 0 => 0x1800950c20091030074810803c604078a1e580100b18d
  | 1 => 0x5d9c90c00440834ce01060152421f08300704564a5c404f
  | 2 => 0x101f0a10035862041405070400c204030b49b
  | 3 => 0x4441800810044010a53800cd1d30846c09025c92cf046
  | 4 => 0x20c0633870064585563600de140040293042001
  | 5 => 0xa130451d021b04a0810ce64094500108448a0c0140
  | 6 => 0x81c025260114004b9008ca40f3440425c2009
  | 7 => 0x290010c50831008808417880c200c7c10d4084
  | 8 => 0x31a578035908559010204f00511c00309a001254
  | 9 => 0x580c018100808154008504e2090450122e0001
  | 10 => 0x2820c97012261d41800a00cf1015420c01170067cc
  | 11 => 0x6402860446a400334045f04001d3c7141013
  | 12 => 0x9c41c200814304b01414e1220405cc04370b261090
  | 13 => 0x2534c48009d0044412831440960019021410c03c800e103042
  | 14 => 0x204310005c8c048904018259b98e4c30870010c5419058
  | 15 => 0x18129e0c20252cc2000c95000550cf2c1748120005
  | _ => 0
private def blockComp_g13 : ℕ → ℕ
  | 0 => 0x240310d06108c2c80452673c05ce0029954046004c7040
  | 1 => 0x108069d0422800111050593cba018870c4240
  | 2 => 0xc18004e09f04600a0409c284504e6c01c3806
  | 3 => 0xa9820d100b8c40431e01891130055a904008d0152540da110
  | 4 => 0xa143410042400cc0810060560c260520008102a
  | 5 => 0x92215448c0871006460576842003ca0d3080405548
  | 6 => 0x40a1124404e00d0400d71901470010c00811889c0441
  | 7 => 0xe55c00d6535000c28811c318801614b0894290860e1
  | 8 => 0x1401c100b10f0a30472030016ca1652c009200304408c
  | 9 => 0x738078b0c005b0891000983e604a5890023066910e9
  | 10 => 0x10624300f1010ca0861686020010010c4343841200142
  | 11 => 0x35c0465458670970460801100080c198201d064800
  | 12 => 0x1084003453a4f7c07970050ce2060621166c148264700a
  | 13 => 0x1a00508704a5414c08c30259c310b19400c14204d
  | 14 => 0x422d03c100554324248300108b00414101e044
  | 15 => 0x26c63012c50090c061704e7c505000f8893421018c300a011746
  | _ => 0
private def blockComp_g14 : ℕ → ℕ
  | 0 => 0x751e41210608160814004954d0800830681245800ea
  | 1 => 0x10200124a09701201a0446400c74400c12007e2
  | 2 => 0x100850035022a5004641a4309c003381591a051c6
  | 3 => 0x5f10060c0060427013c010784204c001007589201
  | 4 => 0xdb2cf0401445c024620d1001ca0694660028c40ea292
  | 5 => 0x2582c40420100dd0850470e000e002913187682050016
  | 6 => 0x9003c308a06730344850501504070704508602a0c0
  | 7 => 0xe2d91801254c804068200d8c110304608c10a24101d
  | 8 => 0x6410083115c10c76c004a0201cc502005442052
  | 9 => 0x1004e1c502608674f9430040c1002044023182622
  | 10 => 0xd59719e0012801011430801082c348555c02a001120
  | 11 => 0x15c404e18c24008d0c2a0101068a043014042
  | 12 => 0x20080048ac348010108004b09b0060056675429090130c5
  | 13 => 0x117142280a410c501d21218b2904400c11980c238f
  | 14 => 0x60db00158022511304034166100300124609f
  | 15 => 0x152120801c900f30e02404370214660a02605e10d08b
  | _ => 0
private def blockComp_g15 : ℕ → ℕ
  | 0 => 0x10c758d00c0540432c20050c0088601350185a9a001
  | 1 => 0x130045474412421270c66543880420218cc0041641d3440a04ac0
  | 2 => 0x8427450013820c06c100668131811f0920e5a81140
  | 3 => 0x2509220204d40302900509105c1c3284040ac33c9
  | 4 => 0xd50160819922864c00831011490032808815cb
  | 5 => 0x496420083c011104a0060c5b0e0c40400012c4
  | 6 => 0x4374a085a1600e2c41e640c18008115e042006843
  | 7 => 0x301110f04234005b780b0c82b01a8807271020c0045
  | 8 => 0x43418800530c54406020c40490040872811972cc641
  | 9 => 0x29018051c3c4024b480560c408135f012201002a4c2406420e7
  | 10 => 0x1f10374018100708d0550062047890c10176cb142
  | 11 => 0x82606c0071422092c45410070402936433c2044380
  | 12 => 0x8c415840a5021650c10870280c01aa040889200
  | 13 => 0x8f0137eb7010010c01dd083681489048442103001
  | 14 => 0x1c00a905831035e4d12c06a7003044206397a000d20ad188
  | 15 => 0xc3eb34204600948b1c199610100500801b042143
  | _ => 0
private def blockComp_g16 : ℕ → ℕ
  | 0 => 0x54614020290060c25803440810d70630040c0087
  | 1 => 0x20c81a31496412c034a20211d0660013d44c32c0047106
  | 2 => 0x1c0400c108638014006e0c2005b020109ea04c11f39200a
  | 3 => 0x3d1040a130841800c51200d7001085047218
  | 4 => 0x41e000500408b0436adb000d209e10a0062d5027054
  | 5 => 0x738125a00100290472101324109b3c74800c18c561004c
  | 6 => 0x4252d01d1090436ce045a400074c604b08310a019
  | 7 => 0x90e07ce086054442044a0d0031420013221830900151c0
  | 8 => 0x400308b10078d94040138304c24a0ea6581411c6100
  | 9 => 0x4800c620a00224005aa177445822c0b81903
  | 10 => 0x4d14421c264001445042ad499700906900700508f301
  | 11 => 0x226950402cc0023894830014ee1064070800c008a
  | 12 => 0x1e6c10ca4020030426418001c558b11f0a90010c8944
  | 13 => 0x19200334b94704008800408f1400611009c1146002
  | 14 => 0xa100414355d059002251058006a8390409b049
  | 15 => 0x4200704078931305a0c400a603b04001014081
  | _ => 0
private def blockComp_g17 : ℕ → ℕ
  | 0 => 0x6047ac20043008c60c07d3143281a8004d3820ef
  | 1 => 0x211146426c100ab415474023c344038070d165583212002
  | 2 => 0x8006804318771510230016008b02f4cf04400e040
  | 3 => 0x220400cb08544005718004a09f2ce08114320d280
  | 4 => 0xc02ca347053501005c0019a6c204300631610715e
  | 5 => 0x8110322c0021698d43e20550c008119d004006490
  | 6 => 0x80c780601a01725d8480c5100b8c08ba8f1c0040111
  | 7 => 0x11492c238805f0013ca443101013ac1982106005581
  | 8 => 0x2003410980e200218004051908700fb520c509331b01611a
  | 9 => 0x40b00110228e78004518164700341c08904e
  | 10 => 0x3830260090440912007046860c1a950010c09e41cd
  | 11 => 0x1180035cd1000483c20051cc04b801203080507056
  | 12 => 0x1404b0c5848040442984301780180a85b02047481003
  | 13 => 0x30015239ca1050afac734289f01018095d1d3541b800db180
  | 14 => 0x1301730506d0c01c211d003089720311283401002
  | 15 => 0xa0200158d0c1ac41a71406c08d008115212400804a083101
  | _ => 0
private def blockComp_g18 : ℕ → ℕ
  | 0 => 0x2820436c00c10492850073c40df981005400095c06
  | 1 => 0x5c408500304f01268c04d2210064ce4410c021800255c
  | 2 => 0x2d7a4109682346c20039d0812e53c10800c828c781002
  | 3 => 0x87540322b853e800440a0050485030090a76c01842816400c4
  | 4 => 0x1b1c01308120004910a0ef0811400816090c6481
  | 5 => 0x170800440160874a82c026d18201d38400d0c7
  | 6 => 0x13008301519600ca4324101a1010aa6431053401a1ac305f1c5
  | 7 => 0x3431440248c11852842ed00200160c04a146008
  | 8 => 0xa01a106092815062a4d40f0c40403980402421c0054440
  | 9 => 0x10d000f0441965400802640e820215e8417421094c1014
  | 10 => 0x738020451b08978330040f003b85ac604700109c30b
  | 11 => 0x40f4418000d90422c660d02c1ef080183480117941
  | 12 => 0x6045904025052700b960c2ac04c1a4c0c23840010c014d071
  | 13 => 0x210c1c0d6820140441620c005f2022430072c40a6
  | 14 => 0x1900305f0020560027432008c0042117380b5c
  | 15 => 0x54830406ec1090161c10950402472012c6102
  | _ => 0
private def blockComp_g19 : ℕ → ℕ
  | 0 => 0xc20094001533587022a21810090942110251676801010ce
  | 1 => 0x4a202b007a00032440450121063011d43410170dd091141
  | 2 => 0x1102420430041c814f0c632604076d1c011b41766f2c2024
  | 3 => 0xc205a1d80c40421810020ee00a8d9786c4b00c080
  | 4 => 0x1401d10cd101c002ed00e0aabc60505480c130d85310600f
  | 5 => 0x1df30608e1670404405820652620425d5005741288
  | 6 => 0x109850504010f2d31c304da190030840012c0043
  | 7 => 0x1804609124022e08038518c01e0847c16e10150eb4404b0
  | 8 => 0x49010c250100815ca820171232c0043
  | _ => 0
private def blockComp (blk : ℕ) : ℕ := match blk / 16 with
  | 0 => blockComp_g0 (blk % 16)
  | 1 => blockComp_g1 (blk % 16)
  | 2 => blockComp_g2 (blk % 16)
  | 3 => blockComp_g3 (blk % 16)
  | 4 => blockComp_g4 (blk % 16)
  | 5 => blockComp_g5 (blk % 16)
  | 6 => blockComp_g6 (blk % 16)
  | 7 => blockComp_g7 (blk % 16)
  | 8 => blockComp_g8 (blk % 16)
  | 9 => blockComp_g9 (blk % 16)
  | 10 => blockComp_g10 (blk % 16)
  | 11 => blockComp_g11 (blk % 16)
  | 12 => blockComp_g12 (blk % 16)
  | 13 => blockComp_g13 (blk % 16)
  | 14 => blockComp_g14 (blk % 16)
  | 15 => blockComp_g15 (blk % 16)
  | 16 => blockComp_g16 (blk % 16)
  | 17 => blockComp_g17 (blk % 16)
  | 18 => blockComp_g18 (blk % 16)
  | 19 => blockComp_g19 (blk % 16)
  | _ => 0
private def blockPrim_g0 : ℕ → ℕ
  | 0 => 0x1858800000e2000001140000262000281880000b22000015880000a620000018800001a20000028c00004a200000b88000022200000688000e0630000010c000006300001a8800002220000028800000450000058800005220000068800000620002838800001620001028800003a20000068800002e20000038800000430000018800060a30000038800001620000018800000430000010800000a2
  | 1 => 0x16262000108ac00000a20001858c0000c2200005f88000006200000f8800007a200005988000004300000e8800015a200038114000a1630000278800041a700000f8800062250000248800005e20003810c00002e20000018800008620000418800000430000028c00000470000088800003a2000009880000e2200001288000a0e2
  | 2 => 0xce20001058c00062220000328800000a200068b8800004a28000928800000450002898c00008e280008c88000116200038688000006200000e8800041a300003f880001f620000298800000e2000001880001de200007488000e16200000b8800042650000010c001a22200002488000006300001588000a0e2
  | 3 => 0x8000d18800062e200001d8800011220000148800000630000328800018e20000418800018220000011c00042630003818800000a200001a88000052200001e8800001628000b388000076200038288000a2e200000f8c00001a200000114000a162000017880001462000889880000d620000010c000e063
  | 4 => 0x418800015a2000015880000ce20002888a0003fa200058b8c000604b0000298800061628000f58800007a200003088000e2e20001088c00005620000178800061a20000010c00220650003868800012e28000dd8800000e20005810c00009228000d78800161a20000358800008e2
  | 5 => 0x4a20006811c0000ce20000148a00026620000178800000430000328800040ab00004a8a0004a2200001d8800061a2000029880000045000b828800005e20005888800063e280008a8800263a300004488000e1a20000368800016a200002c88000076200001a88000e0a2
  | 6 => 0x6300000588000a3a20000788a00059e200005988000e223000b8f8800009e20000010c0001d2200028b8800000e28001558800042230006888800041678001498a00051a200038f88001a0a200000188000056200010b8e00050220000238800163a2
  | 7 => 0x11620000038a00022a200018b8e000332280008788000006280019488001a3e30000218800009220000010c000e2620000388a00020e200004e8800063a2000014880000c220000158a00020220001888a0005f2200004b880000d628000ba8800043e780017388001a2620001128c00000e2
  | 8 => 0x76280009c88000086200068114001622280009b88000a3e20000238800007a28001c78800016a20001828c00012a20000178800000620001129600024a2000024880000c2200028e8a000362200039488000056200001e8a000236200001a8800005e2
  | 9 => 0x2000832200018e8c00012a28000ad88001a0430000178a00080e20009818a0007f620000068a0007ea20001811400008620005868800064a38000f9880000a628000a588002e56200088e88001a0a28000f388000e2e2000060880001de28001dc8800260a2
  | 10 => 0x80012088000452300005f880000fe20001099c00008e2000001880000ce20000028800007628000ba88001a5620002928800009e28002278a0002de2000005880004067800086880006223000035880000b22000023880004263000001140001a62
  | 11 => 0x1162800135880000ce20000448a00099a28002638800007a200038e8800015a200004b880001e2200003688001a2e20000638a00031a20003888800160620000278800263e20002978c00222e20001869400014e200001a88000e162
  | 12 => 0x58f8800012e20000388a00021e20005948800008e280015088000004d0000278800012a200006f880000b220000058a00037620000298800060e20001178c000106200003688000146200000188000e4a28002848800008e200088288001a0e2000f948800065e200058b880004071
  | 13 => 0x388800162620000018e0005ae28002d58800016a20006928a000b3e200058688000422500098288003a0e28001628800007628002c08a0003a620001028c0001d2200018f8c00225228000ad8a00039a20000010c0001ca200004488000e1a3
  | 14 => 0x10c001a04780030b88000e4a30000608800008620000018800009220001888c0000fe20009810c00162e28002f38a0003ee20003958800000a28002ed88001606500011a8e000b922800171880006523
  | 15 => 0x9220000778a00045a20001928c000004300004b8800009e200010b9400263a20005828c0000c220000368800016a20005928a00021e20000028e00021a200038b8800008628000c88a000c82200058e8c000076200029a8800160478003178800223e2
  | _ => 0
private def blockPrim_g1 : ℕ → ℕ
  | 0 => 0x800128880000fe200006288000a76300001e8a0006e6200018388005256280009288001a06200059a8a0002ba20000088a000d8a28001208800015a20000011600035e20005868a0006aa2000041880000e220000058a00023228000a888000e04d
  | 1 => 0x2000ec2200004e8a00021a20001178c0000b2280009b880000062000006880000ce20002928800160450001948a00072e20008818a0002de2000f9d8a0004be2000032880000162800389880000e220003958a0004b228000e08800018e200005988000e222
  | 2 => 0x8001f28a00052a28003da8800009220000418a0003d6200129a8a00051a200002c8800222e200018f8800000650000308800222628003c5880000d620005828a00050228000ef88001a0e200005f8a000eda20000248800009e2
  | 3 => 0x10e9400160628002078800015a280040a8a00081220001159e00101e20000448a000556200058f8a00033228003fb8a0003fa200000688000006300010b8c00167a20000218800520e200089d8a000fa62000b8e8800000a2
  | 4 => 0x98e8800013a28000db8a00088a280016b88000016280021f880001e22800087880000ce200005988000086280042e880000b2200039e8c00008e28004288a00084e20000328800046a30001978800012e20009928800223e28000d28800040ab
  | 5 => 0x1a7628000bf8800220620000278a0005f22000109ae0002f6280047088002226300007d8a0008d22000117960005de2800231880000a620000010c0000c22800116880000b220006898800044a700002188001a223
  | 6 => 0x1158e00032220002811e0012be280012b8800062628004ac8a00063a200069e8800000a30000068c00018a280018988000476380049788000e8628004918800009220001928c0000c2200028f880000a620000698a00060a200099e88000e162
  | 7 => 0x7288000006200007d8800014e280009c8800527a20008838c000004580008a880000e22000b818800017e200039d8800160a28000b08a0004d220000448800223a28004cd8a000332200099588001a5e2000b9a8a0003ce200000188000e2e2
  | 8 => 0x588880000da280010588001a86200010fae00036228002888a0006be2000597880006523000b810c0000a628001aa8800068eb000b928800220a28004fa8a0013de200003f8800065e280008c880000ca2
  | 9 => 0x718a00071620008810c00012e200005a88000656380015288001652200089a8a00151628000a88a00150a2800086880000d620000018c003e5628001bb8a000a5e20000788a00029620005811c001a3a28001498a00020e2
  | 10 => 0x3688002e5220000328800013a20000388a00075a20001179e00160628001d488001a56200018f8c00018e2000e81340000ce28000e78800009e28000998800042e700002c8a00158220000418800000a280055a880000a620000128a0004462
  | 11 => 0x20016f620000518a00034628000928800047a500068288002256200003f8800011628001e5880000c228002d68a0016ae200028e88000182200039d880000d628000ef8800163a2000394880001de28002ca8a00047620009828a000b1e20000278a0007662
  | 12 => 0x80017c8a0007ea200058b8a0002a2200002c8a00179e200099a8e0003ee20000448a0004b2200058688005292200068b8c003e0458005cc8a0017262000197880001c620005a18800040eb
  | 13 => 0x5e8628000e08a00041620005898a000c3e20000328800222e28000ad8800015a280009b8800044a5000b818a00037628002048a000c1a28003038800009e2000294880000a620003a48a0004ca20001888800017e200029e88000e3a2
  | 14 => 0x167620000018a000652200058388000a56200010f8c002206300003588001a52280031e8a00084e200019d8a00084a200011a9c00002228000c68800012e2000581140000e220000368a000c56280013b8800060a5
  | 15 => 0x2001a3e20006958a0008ba20002a1880001be20009810c00066a30000458800064a38006808a000cfe20003a78a00089e28000b78a0019c620003978800011220001a48a00066a20000608800061a20000418a00088620000011c0001462
  | _ => 0
private def blockPrim_g2 : ℕ → ℕ
  | 0 => 0x1a2628001598a0008fe28006bc88003e4a2000072880000ca20017a48a0006b220001898800047a380011c8a001aaa28000bd88000166280008d880000c220000388a001a7a2000b838800001a28000d2880016222
  | 1 => 0x5818a0003fa200002c8a000de22001aa18a001ba6200098f8800040e58000fb8800222e280024988000016280036c8800000a200059a880001d228006d1880000da200089488005606500010e9c000e8e30000608800012e2
  | 2 => 0x5388001a5e280016e8800047a700018e8a00023220000011600029620012838a001c4e20008a38800068620000458a000322280012c880000ce280025888003a3e280070488001a2e280025488001a0a2
  | 3 => 0x2001d8620008928800000e200068e8800013a28001d68a001d6228003ab88000116200005188001a04700006288001622200002c880000e220000748800012a28001d0880000ce200068988001604580009988000a0e3
  | 4 => 0x8000d78a00022a200088988000656380078b88001a0638001418a001e1628002818a000602200019e88000004d0000448800068e20000778a001dda20009a1880000fe280076d8800016a200058b8a00021e200006f8a000766280013b88000406d
  | 5 => 0x2000a5e200029a8a000f8620000010e00052a2800294880000d62001da188000a9e2800119880000ca200005988005204500098b8800012e2000103980000ce28007a38a0007a228000f3880016762
  | 6 => 0x3a5e20009958a000aa220008811e001fd220000418a000fda280019588000a0650000088a0002a2280009b880000ca28003f08800229e200059e8a001f662000053880006b270005868800064a2
  | 7 => 0x748a0004ae28000ae8a000416200003888003a0458000ad88001606380008a8800227a28001598a00067a28002b28800045e300069a88000006280009e88003a8e20000038a00066e20000448a00049620009818800061a7
  | 8 => 0x200021a28002cc8a00026620005868e0010be28002c98a00215e28002c7880000c22000e838800048eb0009811400000a30008a98800065e200003388000686280008c8800560e280083988002e7a2
  | 9 => 0x80089c8800224a20000518a00224e20005898800049318001118a00222a200098b88001a0450000308a000b5a20000058a000b56280087e8800526a200005a8800043e30000788800018a2001ea38800010620001813a00059e20000718a0003be2
  | 10 => 0x129e8a0005de200089a8800269e20000028a000332200068b8800267628008c088000166200004a8800163a2000f812e000b9e20006898a000b92200068f880001a628000dd8800049e38000f58800005e28001b98800060e2
  | 11 => 0x12a28001498a00039a280023f880000d620001a48a000bf620008818a0011ea2000072880000da200029e8a000476280017c8800001a200058b88004a5220000328a000bce280014388001a3a2000044880000e22
  | 12 => 0x1628000a8880001062000b948800013a280008a8800016a280030f88003a06280009c8a00024a28001d48800265220000568a0003a628000c28800769e28003088800260e200003288001a222000e810e00060a20006ac880e0416d
  | 13 => 0x1219e000c8e200003588003aa6280008d880001ca20001ac88000004d80095c8800017e2001295880001f628004a788000422380009e8a00094620006a48a00054a20000010e0024fa20009a9880016562
  | 14 => 0x3e6a20000010c00018a280099b8a00099a20006818a00033220000368800001a20005ac880001d220000518800164a28000808a00130a28009838a00043a28001958800000630000388c0000ca20000568a000c9a200149d88000e2e2
  | 15 => 0x8009d78a00068e28001678a0003ee20000778800018220000458a002716280008a8800012e280019e88000e8e28000a5880022923000005880000fe20005828a00269e2001e8188000e5e2
  | _ => 0
private def blockPrim_g3 : ℕ → ℕ
  | 0 => 0x2000506200003588001a9e2000e9d880001be2000074880000da280011c8a00021a28001fe8800040e38000fe88006a045000f948e0027b2280034e88000a3a200000688000112200004a8a0002a228009dd88002206200000e8a0007e22
  | 1 => 0x5a880000d620001b08a0028de20001a98a000a3620006a18c00014620005a78a00032228003628a00081e20000012e0006be2800a198800260430001948e00081220001159e000a1220008b2880000ce2
  | 2 => 0x20014ea2800216880001122800a6a8a000de2200011294000a8e20000628a00084e200058b8a0002f62800a5b88000a6a28001b98a0014ae28001258a00293e20006818c00045e30001249400000a2
  | 3 => 0x1b288002e9e20000058a000aa22800aa08a000e26200005a88007ab2280054c8800223a2000195880000262800a8b88003a3e20005838a0002ce200000114001a76280053d8800012a280037d880006222
  | 4 => 0xda38000c68a00039e200179d880001e2280039b880006522800567880026c228001598a00020e200004a8a002afa20000728a000e4e28000f9880001a620005a98800222e280038f8a000aae2
  | 5 => 0x1d811e0002362000b9488001a3a2800086880026063800b038a000b0228001198800048650000029c00169228003a88a0015e6280009b880000fe20009838a0008ba200018f8e00063a28001d088000e6a2
  | 6 => 0x200168e20000388a00037620023818a0003be28000bf8a0002ce2800b3688003e4a30006838c0076c238003b98a0007722800b2788000146200004588000004380008788003a0e2000595880001c62
  | 7 => 0x9b38800222e200018f88003aca20006828e002db228000f388000492300004588003e5e280016b88000ea62000005880001be200018b8a000f16280019d8800160a2
  | 8 => 0x8810e000f9220001299400018e200003f8800013a20021ac8a000f8620000728a00043a28002e78a00023628000ae8a00052628003da8800223a20000068800920620000628a0017122800b8788000a7628000d288000112200004b880000043
  | 9 => 0x8003f58800000438001fa8a0017ba28000e9880092a6280017a8a0007e22800bd2880000163000181160003ee20008a3880001f6200006f88000456300089d8e0009622000b8e8a00039a280012b88000626a
  | 10 => 0x200101e20006888a00080e2800c0e880000162000ba188007aca200029488000004b8000998800163e28005fd8a002fe628001fe8800000a20001089c0001a62800bf08800164a2800bea8a0017d22
  | 11 => 0x80020c880001d220000418a000c4628001058800225220005898a0030fa2800c3b8800012a20000458800265e30001238e0009c228004108a0002de280030b8800015a20002a98a00184a2000112a8002e065000eb58800165e200028f88000e762
  | 12 => 0x2000c8220027819e0009fe20001a38a00058a28002138a00022a20000608800046ad00007188003a92200000b8800047a300005a8a003172280062d8a00316620001278c000006280015e8a00083620006b08800060a2
  | 13 => 0x8000878a00074220000628800000a2800cad880006ce2000b978a0010e2200098f8a000ca6280014388001a8e28004348a00193a2800285880001de2800c988a00024a20000598800220650001359e00085a280042c8a0005022
  | 14 => 0x8006758a001136200011d8e0002b620000068800067a38000db8a00336a20008958a00020e280009c8a00334620014810c003ae22800ccb88004a7638002218a00026e20000748a0032f2280065d8800016a2
  | 15 => 0x167a20006958800012a200058e8800018a200006f8800014630009818a000d062000f958a00115a20000010e0008aa280008a8a00037620005a18a0007662000b811e0002962
  | _ => 0
private def blockPrim_g4 : ℕ → ℕ
  | 0 => 0x20006aa2000123960005ea2800135880052a620005b38800012e28003508800222620000058c00045e5800d348a00046628000c68a0004ca280023188001a4a200003f8800003a280008688000004b
  | 1 => 0x68800015a28000e68a001b02200069d8a0035e628000bf88001a6a28001eb8a0011ea200005a8800000a5000681460011de20000038a000392200004a8800000430000518800004a28004748800042678001e8880022863
  | 2 => 0x1f6280008c8a0006da20000538a0003a620008b38a00123a28006d58a00368e200005988005606200006388003a0470012978a00033228000a588000116280013b8a00020228006c6880000222
  | 3 => 0xa30000448a0037a220001a78a00377e20000068a000376280024e8a00374e2000e9e88000106280049a8a00125e2800dc18a00125620000010c000e862
  | 4 => 0x2000e26200003f880001e22000115ac0001d228000c888001a4a2800e15880006b220000418800000e20002812c0016da2800e0c8a000382280018e880001de200098e8800163e30000598a0037de28000c6880004233
  | 5 => 0x800e5a8a00131e2000060880001ca20005928a0004662000f9d88002e6a20023b388002256200000116000b66280019488001a04680025e88000ac2280071a8a00052a2000ba78800015a200089e8a0012e22
  | 6 => 0x9838a000ba2280019d8800015a200019d8a003a1220002818800016a28002e58a0002c220006898800002e20000448a00030a280019a880001a62000bb58800013a28000e6880092ca20005a18a00026628000f58a000362280008d8a0004ca2
  | 7 => 0x1aa6200004b8a0003ee2800eba8a001d72200004e880001f62001aa38800014e28003aa8800011620000718a000e9e280074d88002e0a300179a880016c2280009b8a00067a2
  | 8 => 0x8000ef88002e4a200010e960013ee2800ef088001a0e2800eed8800268628000fe8a0002b628001258a0013de200003f8800000438000a58a00027a200004a880001a628004f18a001da228000bd8a00043a200000e8800045630008ac88000406b
  | 9 => 0x20008aa20005978800012a28002858a00078e20009928e00060a20002b38e00089e2000fa98a0006b228007868800160a20009818a003c16200000f8800067a20000011e000892280027f88000e922
  | 10 => 0xfe200159e8a000232200098b88001a16280051e8a003d4220006a18a000c3e28000ba8800063a20000518a003d1e20005a78800222e28007a18800011220000088800040a700039a9400265220000458a001442280009b88000e4a2
  | 11 => 0x27b2880004a658000d18a0002f62000688880001e2200029a8a00029620000068a00031a20003818e0006e228000928a00052620009810e003dba28000b38a000c5628001b68a001ece2800f658800018a2
  | 12 => 0x8000868a003f0a280016e8800016620029b08a0003ee28003248a0002fe20014838c001ace280008a8a0014ea20005a48c0001be20000538800012e20000010c001a5220000058a000c7a2
  | 13 => 0x10f9c0006ca28000cc88007a8628000c28a000aa220000638800014620001389600152e20000778a00054a280010e8a001fb22800fd78a000fd62000b811400268e2800fce88003a3e3
  | 14 => 0x8002b2880001f6200010b9e00102a28010288a00081228005608800263e2801019880004ce38002ae8a00039220002979600156a20001278c00017e280019a880006045800111880e061a2
  | 15 => 0x5b68800002220009838a0015ce200018f8c002252280025488002e1620006b58a000d0a28001048800220e28000ad88000a4a280041088001606280033f8a00094620000098a00159e2
  | _ => 0
private def blockPrim_g5 : ℕ → ℕ
  | 0 => 0x476500004a8a00023628001468a000202200006288003a92280034e88001a3e20001979600027220000068a00107e28000b788003ac220000788a00032220005888e0004b22800143880000522
  | 1 => 0x1de280026688005e7a200005f8a00219220023858a00165a28000ba8800042258002638a00030a28005918800a6ce28008588a000b1e2000e838a00076620001239e0010a220005958e0042822000b92880000062
  | 2 => 0x20016ae280009b88000a3a380021f88002e0628010fa8a0016a2200005a8a00020e28000ad8800002228001358a0043ae28000d888001a4a200000f8800170620006898a00059e20000068a000d762
  | 3 => 0x20009d620005ac88003e8e28000d188006aa628000928800225e200005f8800047a70002818c004a9e38000e68a000b6620000018800166a28002228a00444a28000808a000da620014a38e0005ae200098188000ea62
  | 4 => 0x20007be20000038a00173628000998a0004a228008af8a0004162000112ac00223a28000e98a0005c6280008a8800065220000718a00034a20001088e0004ee20001b68e00113e2
  | 5 => 0x8011a288005e04780028488003ec220005948800269e28002ed8800002e2000e8f880004d6580012b8800529220000218a00461220001a988003ace20000010c00018e20012858a0045ee280037e8800012a20000728800220a2
  | 6 => 0x8008eb8800014620000068800920a200159a88003e0e28005ee8800162e380012f8a0002a220008b5880006ca280017a8a0002ba20000608a000bce20012838800266a200004b8a0046c6200010e9400222628008d388000e562
  | 7 => 0x6a38a00060220002948e00480a28000db8800000450012a98a0023f620002810c00069238001fe8800014e28005fa88003e4a20003c188003a9e200013696000e4e20001b8ac000a7a200013f9c0001be2
  | 8 => 0x200023628003a58a00026e28003088800016620001298e00489a20000518a00060a20001b38c002e3e30000038a00039e28003038800003a3000ba188001604d
  | 9 => 0x20006b62001aac8a00038228012658800229e20012bf8c003a063000fb2880000262800104880056da280124d8a000ea2200005f8a001246200088288000eb22
  | 10 => 0x20018da200019a8e004a86200004a880001c620002bf8a00252e200005688000ec220001815c00260a280062d8800223e28012838a004a02280020d8a0024f2200006288003e7a2
  | 11 => 0x20005ce28003248800018228004b58800169220000068e004b3a28000c8880001ca28001408a0019062800320880022e230005b08800011620003c488001a86280095a8800163a28002ab880001de2
  | 12 => 0x80065988001a0a2000e812c00017e280010e88001676200004e8a00020e20000010e00039e20000018a0002b628003298a0006e620006a98a00079628001948800b2da280008a8a0002ce20008898a004bb22000053880001662
  | 13 => 0x23c58a000b022000f9a8a0002f620003a18a00099e200006088000452b8001eb88002656200018588002e8e280131f8a00131e20009b3880016fe20001178e00197228001e88800063e7
  | 14 => 0x20026f6200012c8c00000628000d8880027062000688880004e230005958a00029628001628a0019d62000f810e0002de20006bf8800160a280026a880004ce500007888004ab2280019b88009e0a2
  | 15 => 0x2e9228002cf8a0002ea20001128e004e9a20017b58a000346280022e88000a862000f81880001be28002cc8a00032228000808a000d0a20017a38800161a2000b8e8a00270e20008838a000f9e28002c98a002702280022a8a0003e62
  | _ => 0
private def blockPrim_g6 : ℕ → ℕ
  | 0 => 0x9a18800063a580016b88006a04580069f880006e2200088b8e004f662800234880056762000b838a00046628001fa8a0013c6280008c8800002238001cb88000aca28013b5880004c2300001488000604d
  | 1 => 0x12a20002c48a0003a6280140f88003a7620009818a000d5a28014068800260e58006aa8a0027fe28006a78800049230000718800013a200005988003e5e28004fa8a000d462
  | 2 => 0x200289a280012088003e8620030b58a000a22200068988002e5238006c08a000566280023f8a002876200088e8a0005c620005978a0050b620001159e0004be2801424880001ca28006b488001a045
  | 3 => 0x8000868a000832200006f8a0003e628006d18800002620001369e00041628002ea8800000628001468800007620006a48a00146220005a78e000a2e20000088800cace2
  | 4 => 0x8001b98800014620005b58a0052ba20001838e001b8e20014958a00026e200000f8a00021e20005814400015a20000698a00052628006db88001a0638014908a00057a28000e488003ee220012a3880022ce200005f8800040ab
  | 5 => 0x20053aa20005c588000ad6380037b88002e3e28014e18a0003fa20000538a00066a20005b08a000be6200088988000092200128116001bb620000628a00033228006ea8a0052ea280021288000eca2
  | 6 => 0x608a000e1228004388800060478015178a000202200007d88003a3e28000a88a00543a28007048a00027a200068b880001a6280008688000146280019d8a001bfe20000638a00026628006fe8800016628014f68800265e2
  | 7 => 0x598a00088620001b28a0007be20000568a001c5e2800aa18a00550620012838c003a0a280071388001a2620008a388002e76200028f8a00024a20001958800002620001149c009f122
  | 8 => 0x2001cb228001898a001136280072b8a002afe200006088001a5e280016e88005286200019e88002e6a28000e48a00156a280009c8a00034a28001118800000628001418a001c762000b8288001a04b
  | 9 => 0x8000b3880001c62800ada8800269220000158a0005c628002678800017e20006a38a001cd628000fb8a00039a2800266880016863800acb8a00020e2000017880026a62000fac88002276280072e88000a0e3
  | 10 => 0x531228003a788003a5620005888a00057a28005788a0003fa280045f8a0002ea2000074880001a6200004b8a00574628001258800067628001738a0006b220017a78a002b822000001140023062
  | 11 => 0xb8e8a000ec2200004b8a00587220000038a002c36200068e8a00020e2800b0a88002606300129e8a001d6228003ab880000222000b838a0005de28004658800000a28002708a0002322
  | 12 => 0x9958a0011de20001bf8a00081e200006288003e0438004748800016a28016408a001daa20006a48a000b1e20006828a0002f628016348a00081220001238e0004ee280019588001ac2380058a8a0011ba2
  | 13 => 0x2005a3a20008b08a00048228001808a0006ee200019e8c00050630008b888000004b80167f880026ca28000c68a0008fe200014494001a762000f9a8a0003be2800b37880056b220001148e00599e200179e8800017e28001b8880001ca2
  | 14 => 0x10e00050e20008c48800cee2380008a88003e0a20003a78a00078e280028488003a0438003c68800223e28003c588001a06280169d8800263a28000808a002d262
  | 15 => 0x800146880016b220000518a00027a28001348800168e28005b78a005b66200099488002efe2800b678a000d0628000998800d6da200059a8800064a3
  | _ => 0
private def blockPrim_g7 : ℕ → ℕ
  | 0 => 0x1da18800065e28001c78a000f6a280008388007ac2280171b880001a620000598a005c4a2000fbf880001c6280170c88002e0638001eb88000706380170388001622200098f88001b2e300000e8a001ea628002df8800016a2
  | 1 => 0x20007ca28003e48a00063a20015c58a000472200005a8a000a5e28017518a0002ea20008818800048e58000a58a00129e20000098a005d0a2800ba08800220a280009c8a00023620000748800040678005cc8a0002fe28002938a0009462
  | 2 => 0x200035e28003ed8800068620001448c00520e280016288001ace200007d8800169228017848a00039e2000ea98a00032220000538a001f4e2800bbb8a005dd628007d18a001f422000102ae00176e20005b688004a06300089788006ae22
  | 3 => 0x8001408800001a28005f08a002f7e280012f8800c20a38000e08a005eae28001508a0002de28017a28a00020e200068f8800013a200099a88002e0a2
  | 4 => 0x8000f58a001ff62800bfa8a005fce20000718a00045a28002a888002204b00098b8a000fee20032858a001fd220005928a00034a28000b38a005f562800087880001de28001528a00130a2
  | 5 => 0xe9e8a00203e2800086880001ca2000ea38800000e280019b8800525620000638a00134628018148a00066a28001d988002ed62000e9a88001a067
  | 6 => 0x800c338800016a200006f880001c620009a48a00185e280081e8a0005ba280081c8a0030aa28001288800227a28001598a000aca20002a3880052ca2000b818800229228000dd8a00204a280020488000e762
  | 7 => 0x200106628002bb8a00068e20001058e0004462000141940016fe28001718800053a300068b8c003e06280062088004ae2280030f88003a04580011c8800052a58004e38800001a2
  | 8 => 0x8000c68a0013d62800c638a00090228004208a00318228018bf880052ce20000698800264a58018b68a0020f22000b828e00034a2001db58a000796280012c8a00057a200089a8a0003a62
  | 9 => 0x5b08c0001f620000010e0031fa28018fb88003a0e2000bc58800068e280027e88002604580038f8a0002362800c6f8a00036e2001295880006ca280084888002e9e200006f88000e162
  | 10 => 0x200029620002958a0064c62000f810e0006b628002498800000638001328806161a38001cb8a0010be200005a8a0010ba28000ad8a001912280009c8a00085a280190a8a002162200012c94000e7a2
  | 11 => 0x788a000a2a28000878a0065922800135880086c228000d88a00043a2000056880022da20005c18e0010e228005108a00653e20014a78a000b3e28001948800040ea8000ef8a0002ce280193d880022262
  | 12 => 0x608a0007522000f978c001a04b8000c68a003326200099a8a000332280051c880004dad8000e98a000a3628002d58800000458000ba880001ca280197c88002e0670000538800043ed
  | 13 => 0x200675a200098e8a00113628001b88a000962200013f8c00014620000628a0019c620000538a00024a280012b8a00224e28001fa8800045e30008958e00336220000568a000272280011d8a000b6620006b28800000a2
  | 14 => 0x1db88a0022b220001129e001a022801a0088007ada280053188001a9220001298e00114a28008a38a000cf22001a8288002e0450005958a000b7e2
  | 15 => 0xb32e20012858800229e28001a38800068e20001159400072a2800d1788000a8628003bc8a001a2628001898a00045a20000018e00020228000d78a00342e200019a8a0014de20002ac8a000ee62800d088a00097a28008af88002e3a2
  | _ => 0
private def blockPrim_g8 : ℕ → ℕ
  | 0 => 0x8001e388005e0458000ad8800165220029d18a002336200089a8a00026620012a4880001e220033c18800268e28008c68a0008c620002838a0003e62801a4b8a0005422801a45880006a6580054088000004b
  | 1 => 0x2006aa228008e18800043e3800470880006ca200059d8a0005ea20000718a006a6628001c58a000416280054f8800d6fe28000a588001712200007d8a0069e228008d2880006562
  | 2 => 0xb8a0003fa20000728a0009c220006811c005e922000009880001a628001468a00047620000608a0005f228008e88800260470008a188007a043
  | 3 => 0x200022a280012088001a8e28006c28a000902200006f8a0004b228000998a0006be200007d8a0023ea200006288000a3a5000881960002322000f928a006b862
  | 4 => 0x65e28001f288000a3e28000b78a000c1a280011688001a222801b2c8a00243a200099e8800049e3801b26880052e220000608a00031a200099588006b062801b1d8a00052a20012828e0007be20006b088002e8628006c58a00120e2
  | 5 => 0x15b68a0007522800db9880001be28000db88003f2e2000101c600124620001539400220a28005798800015a2801b5c8800040a380048e8a00066e2001da7880001d228003698800b33a2800918880016fe2
  | 6 => 0x20002ea2801ba78a0002a22801ba48800070630008810c00016628003118a00373a2800dc88a0024be200068f88000a5e200059e8a000b022801b808a0004662
  | 7 => 0xdb06200069e8a000fee28002c988003a522800dec880004065801bd48a00034620001b8880026d628000d7880001e2280037888002ece28001d988006a8628002858800001a20009a988000a065
  | 8 => 0x80095c8a0004ae20000028800260628009598800163a20038bf880001a628001558a0012aa280008c8a000b3220000638a001bfa2801bf88a00033228000b78800066a38000ae8a006fbe20000718a00129e28001dc8a00036228004a68a0016522
  | 9 => 0x801c4c8800016a2800e228a0012d62800323880001e220005a48800002228009668a00168e280008d8a000266200098b880006b228003848800000e28009608800767a28004af88000f122
  | 10 => 0x2000caa20006888a0025fa28001c788002676280012f8a00079628000a58a0071c220002b08a0012ee280029488003b4e200005f8a0004ee28001598a000b56200068f88004a0e2
  | 11 => 0x801cb588003e9e2800419880076a6280008a880086922801ca68a00394a2000f958a0007a22000b838a000e4e280032d8a00021e20006828a00723a20012a78a0003ce28002608a0006b620002a488000f163
  | 12 => 0x200268a28009a18800223a3800e7088001604d801cdf8800048e38005c48800264a2001d828a00732a28000998800018e280015e880001be280020d8a000272200005688000a0e2
  | 13 => 0x20006da28009b38a00054a2000f812e00743e28007438a000b9e20000608800262e20008b088002e562800e7c8a0073de20006898a00039e280019b8800065e3
  | 14 => 0x800ea98800527a28005dc8800220e28000838a0027022000b8f8a0008fe20008810e00022a20001a98a0074b628003a58800db1220001a79400018e2800e91880016e22
  | 15 => 0x2e92200099a8a0075fa2800ebe8800065658000fb8a000346200010e8e00273e280075b8800000630000128a00075a200006088003b5a200010994002276280075888003ec220009b88800016a2
  | _ => 0
private def blockPrim_g9 : ℕ → ℕ
  | 0 => 0x55a30000598a00039a28001198a0007ea20023b5880001e22801da288004a522801d9c88003f4628000d28a0027762800eca8a0007e22000b978c00005228004ec88000604b
  | 1 => 0x80027e8a0027e62000b928a0007fa20000778800040e58000e78a003bae20009a18a00774a2001a81360013de28000838a00077220001858e0017d228004f58a0077022
  | 2 => 0x2003c4a20012c58a0006b228001348a00020228001c58a0002de200013596001e162801e148800260620003ce8e000d5a20000748a00047228000ae8a00093a20008958a0009fe20001448e003bea28005fd88000e922
  | 3 => 0x20002f628001af88003f4e20002819a0005c628000d78a0009522800f248a00114a20000010c002746280050988001a2228002848a00080e280008c8a003c5620000608800000e2
  | 4 => 0x20008ba2001a9d880001822801e868a0004b2200010fc600072e20009c48a0002b6200007488005616280011688002ee22800a268a000c2e28000d88a000482200011d94000ab220000598a0079a220006898a00030a28006128800044ab
  | 5 => 0x11e000626200159e8a003d7620017d3880004da50015a48a0028de280010e88001a8628007a68a0002ea20000718800063a280045e8a000b1e2
  | 6 => 0x8001258a002942200006f8a000dbe2800293880004563800260880001f62801edd88000a9e2801ed78a0006da2800a468a007b3a2800177880026a6280020d8a003d8e20006b288002f122
  | 7 => 0x159a8a00084e28001a38800a60458001d48a000a5e2801f19880052c238002638a000f8628000b08800002620002bf8800002e280014a8a000446280009b88001a7a2
  | 8 => 0x1ab288003e4a28002d98800017e2800a71880000062800fa888002e5220006c48a001f4e28001408800233a20000778a001f422801f408a00039220006948a003e72280017c8a0014ce2
  | 9 => 0x200120a2800a85880004ca30000628a00041228001808a0002de28003268800000450015828e003ef620008a78a003eea280037e88003a4a28001358a007db628000bf8a0011f228000f38a000c8e2
  | 10 => 0x3a98a00152e280065a8a007efa2800a948a00054a20000098a002a4a28001828a002a3e2800195880086163000e9588004a9228000e788000a0638003298800268e30006a98800002228002df8a002a2228000a88800160e2
  | 11 => 0x800554880026522800ff988003a5e2000ba78a0005ce280008a8a0007162800aa08a001fde20000748a00087e28001fd8a007f5a2800a9b88001b6638000ef88002e7620000018800044a3
  | 12 => 0x200027a20005b58c00067a28000bf8a00405220000698a00089228000d888003a0620005a98a00804a28000d28800060450003a18800168e20001148e00071e28002498a000376280012f88003ae22
  | 13 => 0x80009c8a00067a20008828a0040be280011d8a00205628020548a00089e20008c58800046a58006758a00408e20000018e00158228000b38800269e20001c19600126a28002038a0080da200007788000f3a2
  | 14 => 0x14a8e000a0628000bd8a00031a28020908a002b6a20005b28a00104628010448a001a0620002928800269220008ac8a000e6e20003b888005206280027e8a0003ee280067b88000e9e2
  | 15 => 0xd73a280009b8a0012be2000ba48a000aee280020c8800c35a2800aeb8800a6ca20005bf8a00034628004ac8a0015ce2800ae68a0006e22800572880001de20008948a0004d6280105088003a0478000928800066a2
  | _ => 0
private def blockPrim_g10 : ℕ → ℕ
  | 0 => 0x200108220008a38c003eda280107d8800068638020f988003ac2200000288001a762800afb8a00023220015838800531228003a78a00836e200000e8a0015e628002588a00835628000d78800017e280057888000a04b
  | 1 => 0x748a00162220001928a0002362800350880004ca500068e8a0012ee280069f880001ca28000b08a0008d228021118800002e28001528a001606280028a88002e0e2
  | 2 => 0x1a5e28005918a00026e2000069880022862800b1e8a0042b628000878a00047220001a78800e32e200178588001b06200059588003e7a3800162880052a62
  | 3 => 0x200020220009cb8a000d7220033d38800017e20001599e00863e28001ad880001ca20001128e000ee628021838a0021822800b2a8800000e28002ca8a000232200088116002c9e280011d8a00131e28010b988000f462
  | 4 => 0x7a8e28006c38a0003fa20000058800929e28002408a00438e28021c58a00167e20009b28a000b3e28001058a00059e200088e94002e0a28000b78a000322280019a8a0002fe2800267880076922
  | 5 => 0x41670009c18a002d5e20006a18a00067a2800b5488004a5e200005f8a000f1628010f88a002d3e28003158a000b4e2000f810e00878e200039d8800525e28004d68800018a28021da8800160a2
  | 6 => 0x200063a2800b6988002efe280015e880001a628000e08800166a2800b618800262e28011108a00050e20008a78a000886280016b8800d74628011078a00027a2
  | 7 => 0x80011c880001ca20006b888005e0a20009b38a00049620002810e001b7a28022558800001a2000eb2880001f628008938a00449628006db8a002db62000bb68800225628003ce8a0006da2
  | 8 => 0x18a20000698a0003be28005c48800018e2800b878a000232200029d8800049e3000e9e8a008a2228000f58a008a0a28002078800003a20001b6940016d628006e48800040f1
  | 9 => 0x8001ef88003a52200011a960013de28001948a000b9628006f38a00457a2000109ae000aae28004568800065e20008898800017e20012811e00021a28000d888000e1a5
  | 10 => 0x18228001408a008c26200039e8800571620000778800176a20000088a001bfe28000ba8800220670002d98800273a20003a48e00075a20014b68a00024a28000c68800043a3
  | 11 => 0x89d8a001426200000116008cf220001d38a002ef6280012c8806161a28004658a001772280008a8a0002c228000db8a00033228003e78a000bb6280008c8a008c7a28001678a0005662800bb1880026062
  | 12 => 0x2002f4a20008ac8a000fc22802372880001a628005e78a0046d628023698800000a200014bae00179628000fb88003e92200059788004b4620001388c0001e228008d28a001c3a2
  | 13 => 0x80017c8a00146228003f68a0011d228005f088002e7a20017b08a0007ea280239c88003e0e20000018800042e580019d8a008e1e28000d888000004380015088002e9e2
  | 14 => 0x20047c620006ce8800220638000b08800262e20005c58a00098e28023d288006b5a20000608800220e20000628800568e28011e28a002faa280013b8a000cfe20006a188002e6a20032da8a00054a20002958800063a3
  | 15 => 0xe8388005f0628002678a000482280240e8a00024a280018088000a5228001e58a00901628000db8a00099a280008788002eb2280023f8a00020e20015b588000692380008d8a002fe6280013288004a8e28001288a00072e2
  | _ => 0
private def blockPrim_g11 : ℕ → ℕ
  | 0 => 0x2000466280012b8a00021a28002038a00243a28001b9880022da20000608a00034a2800c0e8a0004d2200006f8a0003ce28001b88a0018162800c0988001a9e2
  | 1 => 0x8003518800075a38000ef8a0003a6280008d88000efe38000b38a00026e2001a810e00184a28001958a0048ce280030888008716280040a8a0003ee280024588000a3e38005308a0008122000586880006763
  | 2 => 0x200496a2800c3b88003eca20000088a00104e280009c8800072a28024aa88002e0458009298800a6e22000f858800265e200000288001ace2000123ce0030ce28024958800009e20006812c00000630001538e00490a2
  | 3 => 0x8024e98a00106628003b0880001d228000e088007ace28000ae8a001d722800c428a000416200015a8c003a762000001160014fe28024b988000f662
  | 4 => 0x2e76280031788003b0628000f38a00039e20001928a0018b62000b828a000d762800315880000043001db58a00043a280013b8a0049ee2003fca88001ac22000bc48800018e2
  | 5 => 0x18a20002df8a00084a28012a58a0008c628002548a0031b2200007d880000222800c688a00031a28001208a00026620001cb8e0002ea200068988000f6a2
  | 6 => 0x80095f88001a52280027f88000a7630000128a000c7a280256d8a0003be2000fb38a000d9a28000f58a00058a200058e88002e0438003bc8a0031ca20027858a001dde2
  | 7 => 0x8025bb88003a4a20006818c0026fe28025b28800048658003238a000db220000788800220628005608800160a28001408800528628012c6880006b228000cc8800067a2
  | 8 => 0x800ca48a0006522800143880001be28000d78a00977e20006a38a00193a28025d68a00021a30017b38a0007f6280032688000e9e5800c998a000dbe280011c8a00024a28002848a000aca280064a8a00060a2
  | 9 => 0x800572880001e22001e810c00db6628001d08a00130a2000e811600036220015cb8a00043a28013028a0003e620001458c002e5e28000b78a001e6220015b88a0097d22000ea188000a4a2
  | 10 => 0xb3a20001b68e0006aa28001328a0003a6280037b880026562000e8688005f1628007a78a00051a2001eb5880016b2200007d8a0004a2280021f8a0098ce280098c8a0098c220000038800076a38000ae88001b4e2
  | 11 => 0x2000f6a280008388004a52280009c8a0099fa280019a88000e862000eb0880023822000fbf88000006380037e88009ea6280008c8a00999a280133288000406a0002c19400265e2
  | 12 => 0x8000c28a001efe280012c880001f628002948a000e122000fa388002e5228003dd8a00135220041cb88000ae238001498800260438000db880022a63802693880001c62
  | 13 => 0x4a0e20000088a0019f628013778a000832200179a880001ca2000129ae009b9e280067b8a009b9220005da880006863000bd68a009b62280033c8800048e380010588001656280044f8a00162a28002278a0003fa2
  | 14 => 0x5346280008088002306280012f8a003422280138c8a001f4628002ca8a000d0628001808a009c2e28004568a0004762000071880000045000b8f8800260a2
  | 15 => 0x20009d628003938a004eaa28000ad8a0003ee28000ef8800072a280022e8800000430008e288003e0628009ce8a0003a6200007788000a9220009811e009cbe280017388000f7e2
  | _ => 0
private def blockPrim_g12 : ℕ → ℕ
  | 0 => 0x8ca8a00119620015ce8a009e322001adf8a00051a20006d68800268e280013288000026280023188003a522800d2888006afe28001f88800267628000868a0006da2
  | 1 => 0x8027c88a004f8220008898a0027be280069f8a00041228013d788004a7a2000117ac00238e20005948800cf8a280009e8a0016a2200007488000f822
  | 2 => 0x20002c22800d538a0002f628000b38a000322200012396009fb2280017a88000f1628002d988002e4a28003118a0007fa2001dd68a009f762800d4988002766200028136009f5220001cb880001ca2800d4488000b462
  | 3 => 0x1bf8a00359220008858a000392280010e8a00047620006a78800074628002818a00066a2800d5c88000022200159a8a000d5a28002ab8800047a5801401880000043
  | 4 => 0x698a000676200069a8a0050ba2800d7188005604d0009da8800002e20001df8a00097a28001ad8800263e2800d6b880001ca280141f880006da30002b38e000b7e28000ae8a00359e2800a0d8800000e3
  | 5 => 0x200a26a20008978a00a2462000b958800055ab80288b8a00288a28028888a00039a200006f8a0035fe20000788a0035f6200088e880052ca28005c68a001af2280286a8a00102a2
  | 6 => 0x8000ba8a0020a22000e811e00a31e20012978800000438000cc8a00089228001048a0007662001ac188000a0e280013b8a0002b628003208a001042200000888002692280017388003e7a280144f8a000d8a2
  | 7 => 0x2ea62800daa8a001066200159e88004a06280013488002e045800da7880001d228028f1880016fe20014a48a0028ea28006d188001b6628028e58a003682200018f960028de28028dc8a0051aa20001219c00260a2
  | 8 => 0x2000a4e20005c48a00024a20027ac8800264a2802930880001f628002498a00124a28000bf8a00034a2800a468a00031a280036c8a0004b2280015e88001a0e280290988005f2a20001328e00030a2
  | 9 => 0x98f880001d220012df8a001b9a20001ce8a0007e220005b58e00a57628006e48800040e50008a98a00179e28001408a00a53a20030b688000006200014b8c00271628000d78a0003d620000718a00107e2
  | 10 => 0x8008528800061a28001bb88001656280009c8a00531e20000038a00530628001898a0004be20024b08a00297a28002708a0002a220005e088003a7a280008d8a00a5ca2000033880022045
  | 11 => 0x8029d5880056a6280042e8a00066e280037b8a00129220000088e00a70e20009828800568e28005378a0037a22000f9a8a001bce280014388000a7a380012888003a0438029ae880001c628001118a000de22000bb3880004523
  | 12 => 0x800a8288003a6a20044ce8a00540228004aa8a0007a2200098e8800163e2000159ac001a7628000d28a000dfa280053d8a000f3e2000682880001e228001718a00129a28006f988040622d
  | 13 => 0x20009622802a358a0002f620001815c00767a28000808a00383228001af8a00020e28007048a00075220009818e0002c22800e0488000a522
  | 14 => 0x4c230002a78800056a7802a688a000b4e2802a628a0012d6280011d8a0021e628001358800002620005d98a001526200069288002686280087388000ece2
  | 15 => 0x80025e88004a7620002b088003e0430001b28a00052a280154b88002e9e2802a958800075a28002d68a00021a28000d18a001c5e200149d8a00026e2000b95880001de280027f8a00087e2
  | _ => 0
private def blockPrim_g13 : ℕ → ℕ
  | 0 => 0x698a00130a280012088000a92200088b880052b22802ac28a00390220005e38800000450006888a000e3e28002228a001c762000f978a0002023
  | 1 => 0x5d388005e8620006b88a000832280072b8a0002de28002638a00abfa2000fa388000506580014388006aa62800e518a0055e220000728a00035e200014e8e00024a2003fd68a00041628000f9880e16262
  | 2 => 0x2001cd620001948801061a28005678800223e2802b3a8a00133628000e68a002b3620005a18800003e2001ac58800220a380159388004b8e280013b8a00ac7e28002df8800058a38003508800065628000c888000a0e2
  | 3 => 0x200ade620000088800b20a20001b38a000b9628001e38a0056d228000e78a0002b620001c48a000472280009e8800223a28001aa8a0006ee2
  | 4 => 0x800aeb8a00020e20002ca8a00ae9a2802ba38a00054a280057388000a5e280021388003e05380018e88004a862000bb08800161a28004d68a00059e280021288004a562802b7f8a00024a280026a88007a922
  | 5 => 0x802be28a00191220009e28800ceda2000e958a003a72280024e8a00af422000b828a001906200179a8a00af1228003a58a001d2a28015de88003b8220006948c004a1638005768a00117a2
  | 6 => 0x800eb18800043e38008d088002eda20017811e000a5e2802c068800777e28001778a000c922000f858a00048228000878800060e28002ed8a00afa22001dbf8a000ea22
  | 7 => 0x1ca280046d8a000ec2280058888001aa628016208a00068e20021868800224a280008d88006a7a28000c68a003aea28000808a00584628008d3880001f628000e68a0008d22
  | 8 => 0x10e000cb620001249400162e380163b8a0002322802c6f88005e1628008e28a0002f62800eca8a0004ee20021b88a0058b22000b978a000caa280016288000406b
  | 9 => 0x20003ce28000e98a00020e2000f9488007a0a3800b2a8a00b28a200088116000be6280012c8800175a200159d8a0004d220001518c00061a20001da8a0019722000ec18a0007be2
  | 10 => 0x80167488009ec228008fa8a00105228000b38a000446200098f8800172a2802ccf8a00599628001f28a001dda200015f9e0002a228004118a0008862000ea788002ea62
  | 11 => 0x200b47628006718800576628004828800000638001408a003c1628001808a0004be20012ac88001b8a2000bd38a00034628000dd88005e0e28000998a000b3e28004fe88001a762
  | 12 => 0x9928a00060a20002b38e005a8620000010e00089e20000718801121a28000e78a0006b220000788a00052a28000808a001e1a20006bf8a003c2e2
  | 13 => 0x1b4630000748a000c2228001328a001e5220006e38a00b5de28000d78a0019f628009158a0002a228000ad88001b2a28002858a000c1a2800b578a0007422800f1e880006565000fb58c001a222
  | 14 => 0x8000fe8800002220009810c003f2e28000868a000c2e20012a78a005b52200088288000e6a28000bf8a0004ae280026688002e3a200007d8a00030a2802d95880016ca20000039600b632280050f88003a862
  | 15 => 0x200051a28000bd880004b250006958e001e8e2802dd188000a863800b728a005b8e20024b58800168e300089a880001be2
  | _ => 0
private def blockPrim_g14 : ℕ → ℕ
  | 0 => 0x1e228001898a00b866200007d8800070628007ac8a0010be20000018a0003d620015c48a00b8122800f568a0005422001ee08a000e262000b8f8800235a28001d688000e04d
  | 1 => 0x8000c28a0004a2200088f8a0008d22800b938a003dba28000b388003a562000bb38800238e28003da8a0007662802e3a8a001ece28017198a0002c228001718a00046620012a38a00026620006b28800060a5
  | 2 => 0x5e1a2000b92880000262802e85880000065800f808a00043a2800f7e8a00252e200069e8a0007be2800f7b8a0010e22000074880000b2200018146002e662802e648800000a38003dd8a000c5e2
  | 3 => 0x8007ca8a0007ca28002758a005d6e2802eb2880004a6700149a8a0004722001d8196003e3628002ea880092da200058f8800220630027cb8800048e58000b788000a6a28006a78800052a3
  | 4 => 0x8005378a000fa6205868146005dce280039b8a00177228004af8a000f9e28002ed8a00bb5a20002c488007b0628004418a00041220000058a000c7a280011688040626d
  | 5 => 0xf948800228e28003248a0002fe20008958a00021e28004b58a005e22200007d8a0014ea20008b68a0002ba28007d68a00259a28000c88a0003d620009e9880001ca2
  | 6 => 0x8000d88a0002ea2800fc8880004ca7802f57880092a620014e28a0005ea28017a68800260e28003f08a00bd1620012b68a000b1e28001598a000bce28004b88800266a200059e8a0025be2
  | 7 => 0x99e8a00023620001069600065628003f58a000e9e2000bcb88004a92280097e8a0017ba28007e88a000ca62802f6c8a00065228006c58a00089e280027e8a003f2e2
  | 8 => 0x689880006c22800fe98800076a28001418a0003be2000fe28a00091620027b38a00131220001b88e002faa280054b88005f5a28000878800003a280014988002e6a20000778800000a2000fc18a0003762
  | 9 => 0x200026e28005548a00026628007fe8a005fea2802ff38a0003322000e97880004925000fb888002e5220000718a00264e2802fde8a0007fa2800ff388002e8e28000a58800166a2000ee98a00bf322
  | 10 => 0x200156a28008078a00268a280008a8800049e50015df8800c2fe280019a8a000dbe28030118800264a2001dc588000a5238002d388001a5628001558800172a28000db8a0060022
  | 11 => 0x20002ba28008108a001ba6200158114001afe20014cb8a00119628030568a0009aa200098f8e001b9a280101988000a5650012d38a000aba2000ea388007a0620000010c00000e28000e08800221628030358a0003622
  | 12 => 0x2000de228010318a00067a28003bc8800002e280033c8a000c222000b818e002056280028d88003eb228010288800045e58001cb88009f3a280024e8a00204a2
  | 13 => 0xbda8a00c3162000e948a0018622001ace88000005380046e8a000cfe28000a88a0026f620033858800068e20005cb8a0006b628000928a00159e20002a98a00039a2000fa48a0040d22
  | 14 => 0x438001948a0030fa28030f88a00045a20000788a000a4e28010508a00272620002d38a000dfa280009e88001ad62801872880056c220006828a00036e2001a9d8a00031a200149e8a00050228004118a00270e2
  | 15 => 0x767a280009b8a0010662004a86880016da28001a38a00624e20000748800224a200069588005ed620000088a000c46280105c8a0002ce28009cf8a0005f22000f81ae000f162
  | _ => 0
private def blockPrim_g15 : ℕ → ℕ
  | 0 => 0x20007522000f811600278628010778a00023228000a88a0062ba28001558a0041ce28000c88800045238000dd8a00020e200000e8a00c51a20006b08a000b962000bc48800008e2
  | 1 => 0x200633228001208a00210e280108688007a04300159d8a001c4e280009c8a0041fe28001198a0007ea28000b78a000ba22
  | 2 => 0x220a38006398a0004be28003518a00022a28018e18a0007f628002128800065220006ac8a002122280016b8a0031ae28001b688001b462000071880001ca28000b088000e162
  | 3 => 0x8c48a000b1e20001309600c8022000b9a8e0063fe2002781880004527000e8394000a3e30017810e00214a28009fc8a00214628009f988002e4a28001048a00c76620017da880000063
  | 4 => 0x1db68a0042fa20005d388004b1628005948a0006b228001118a00646a28032338a0008ba2000135ae00030a28032248800578e20008cb8a00032228000fb8a00c85620005928800002620015ca8800047ad
  | 5 => 0x80023188003e0e38000a58a000d72200088b88005e7a28032638a00326228005098a0002662000ebf8a00080e28000b088002e0430000018c0022ca28004928a00430a20185868e001cba280064888003ea62
  | 6 => 0x801953880056862000eca8a00ca7e28001348a00ca7220008bf8a00036e280011988000712380016788001b6a280017c8a00035e28002a888000004380035d8a00c9e22000e818a0010d22
  | 7 => 0x20021e62800743880001e228000ad88002e3a20000088800178a3800362880092b22001ea38a00289a200019288000e6a3800cad880006ce20014e98a0002a2280195688001a262
  | 8 => 0x5604380008c88003a6a28019838a00026e28002d58a00cbfe200028e8a0021fa20006ef8a001462280021f8a001286200149a8a0016a228000c28a000a2e20000778800043f1
  | 9 => 0x188009ea62000f9788003ae22000f868a00443628033268a00088628005ae8804162230001369e0003ee2800105880006a63
  | 10 => 0x20066f228001d68a0003be280019b8a000c1a280008d8a00022a20003d988000512b8000d788002efe28001778a00447220001249e00335220001c588004a8e20003a18a0005662001dac8800000a3
  | 11 => 0x8033ad8a0016f6200000b8a0004b220044e08a0009d628001b8880026d620008928a0019ca20001d18a00054a28000e7880004c230036858800772a28019bf8a0005062800149880001f62
  | 12 => 0x3bca28000878a00114a200029d8a0007fa2000127cc0026fe28008a38a0067a628002128a00034a20000178a00cf0a20024858a0006e620009948a0002ea20006b08a000b7e28000b08a0003fa2
  | 13 => 0x200024a280115b8a00681e20017818800044ab80030f88002f8228034048a0003a6280022a8a002996200098288001a3e28019f8880007a628000cc8a00037620015b38a00cf9a2
  | 14 => 0x8002608a00065628001af880001e228005cd88002ea620001538c007a92280009988000eda200019588000ab220008ce88000516580115e880026062
  | 15 => 0x200d1fe20001e38a0009fe28002048a00d1c228000d88800047a38000b08a00020e28004078a00034620014b68a000296280022e8a000df62800d168a0068ae200058e880001d22000f811c00220a2
  | _ => 0
private def blockPrim_g16 : ℕ → ℕ
  | 0 => 0x2e20002a988012b6a28000e48800265628008c68a0005662800d288a00027a28002818a0003822800542880022045001abf8a00060228000bd8a00098e20005d18a00d21628006908a0023022
  | 1 => 0x6a92200019d8800002628002848a0002b620005948a00043a280012c8a001e2e2004bd98a00046620009a78a00050628000f58800060a38000c68a00d2e22
  | 2 => 0x20007962800a9e8800225220001cb96000752280038988013b5a280019b8a002a6e280008a8a00d40e28008d58a0069fe2000f82880001f62800234880006562
  | 3 => 0x80019d8a00155228000bd8a00d52228000d88a00470620001b288004a862000e978800167620008f28a00024a20001418c0001de20008ac880052a620051d38a00036e28001c588002e1a2001eef8a0011b628011b588000a043
  | 4 => 0x200475a28000c68a0003822801abe8801178a20024828a000a2e20009812e0007a220017b08a00057a20008a18a0017ba28000998a0004be28003cf8a0006e22800d5588001a0a2
  | 5 => 0x57e70000028e0005ce20008838a0003fa28035ab880001e220014a1880000063801ad08a00477e20000038a00021a2000e958a0008922000bca8a000be62
  | 6 => 0x801af78a0047e6200088e880056d628005fd88000a0478001328a00d77a20006b28a00050228002fd8a0004ae28035cf8a00d726280035c8a0015822000f928a0002de28001eb88000f062
  | 7 => 0x8001058a000e6e280029388001a8e20036bf880006527001da18a0003222800d8288003a6a28000fb8a001b0220009b08a001ed6280023f88003e062
  | 8 => 0x80008c8800267a3800add880006ce28036508a00029628006088a00085a2001dce8a00d8fa280056c8a0004ee200069e88004a0a280362f8a0002362800362880616053
  | 9 => 0x6d9880053c620001979600066a20009b88a0003762800da08a00245620023c18a00097a280009e8a00d9ea280011c8a006cda20001638e0024462800135880000762800ae088003a04b800d978a0010ba280121e88002e162
  | 10 => 0x1d68a0003a628036b98a0036b228036b08a006d5e2000f958a00da9e20023e28800769e2000897880001de20001749c00001620002958800231228000f988004b2e3
  | 11 => 0x200041228007d98a00494220027ac88001ace280019d8a0009262004ed9880007be7800618880053122000b928a00248e28003a78a0013ee20001539400220a58007d38a0002f628001e38a00057a2
  | 12 => 0x200026628012628a000fc220006da8a00188228002818a000332280092f88002606200149588000a5e200099a8a00496a20000018a00021e2000fb28a006e0628003aa8a0006aa2
  | 13 => 0x8007e888001ada28003b08a00056620009a38a00374e20006858800224a280126c8a006e8a2800b0d8a00126a280033f8a0005422800b0a8a00499a28000b78a00022a20015a48800e20a3
  | 14 => 0x8000ad880004fe38000d78a002c722800de288002ece28000928800165228001d98a000fda28000838a00dde62000eac8a0049ee20009a98a0049ea28003428800058a5000f9e880023162001ab588000a062
  | 15 => 0x8037c78a001fde200069e88000004380017788003a52280012f8a0014422000b8f88000ec228037a98800051238003178a004a3228002ed8a0003d620002a188001a92280012888006b6628002c78a00021e2
  | _ => 0
private def blockPrim_g17 : ℕ → ℕ
  | 0 => 0x2001bfe20002df8e00dfc628012a588002ea620033c58a0018da20002f28800066a20000088a00165a28001828a00129e200099588002ee22801bea8a000aa220006ce8a00df362002cb588003b8a2
  | 1 => 0x225e28001258a00e09e280031e88001a8628000f38800260628001198a00039e28009578a007016280044f8a000556280063988000006280010e88001a0e2
  | 2 => 0x800203880001f628002168a00e176280070b880007ca280012c8a00385628012c68a000aba2000ea38a00096220005c18a000c8220000011e000272280383c880026ca2001ada8a00706a2
  | 3 => 0x80081588003a4a28038908a00711e20002e08a00e22a28002d38a004b5628003238a00026e20005f788007a9e280070e8a00e1ca200158116002d2628012cf880006d630006b28800160a2
  | 4 => 0x80014a8a0012ee28002458a0006e22000156b4001b2a20024e38a00034a200089e8a00e2d228005ab8800527628001c58a00e2ba280019e8a0003fa2801c538a000f1a2800e278a0025be2
  | 5 => 0x88800000478000bd88008f12280038f8800000620012e2880056e23800b618a0004762000be98a00050e2801c6e8a0002fe2800b5e8800b2da280081e8a001c6a28000ba8a00022a2
  | 6 => 0x20005de280032d880057c620008948a0006ee28000878a002db620008958a000376280098388000b4e58000f38a0003be20041ef8a000982200059d8a00e42228001958a002d9e2
  | 7 => 0x2e8e20008898a00051a28005378a00031a20005ac8a0072b62803959880026ce280021f88008692280131a8a00e53628000d18800045e50006948a00727a28013138a00024a2
  | 8 => 0x8000e68800000e38000ad8a00063a28039958a00027a280046d88006b1628000f58a00020e28009968a00e61a200028f8a00033228000d888004a6a2
  | 9 => 0x8001fe8a00134628008428a00268a2003ff48800275a280054088003e6a28005c6880052ce2001dd38a00066a280133d8800229e30015f28a0004462801cd78a00e6b620009928a00093a280099b8a00088a20006f18a0002322
  | 10 => 0x8006728a00084a28013568a000da620000010e000a16280026a8800536a280017c8800268e280025188002e5620006d1880004267000ff7880022a6280030b8a00089228001348800065e2
  | 11 => 0x8009b48a00214628000878800040658003e18a0002962000ea78a000ba228001628a004d8620015d68800063a50012a188000476580009c8800226a2002cd38a00e83628013598a0005ce2
  | 12 => 0x200022a200012cac00172e28003e48800000650015c5880016c23803a588a0019ee280074a8a0011f22000fb58a000c462801d258800220628004298a000a222001ed18a0009522
  | 13 => 0x269e28009c58a0002ba2000f858a000d0620041f28a00176e28003e78a00090220002b6880017c620001358e0008aa20017838a0007162
  | 14 => 0x29858a00021a20002f88e004e6a20006e08c006a8e2000bb68a00038220000010e000aae28000808a00272628001c78a0005ba2001a818a0004b228003e988003a4a28005558a00051a2
  | 15 => 0x5f28a000ec228001418a0002ea28002ae8a00059e20009f18800065620014810c00b2e228000d18a000fb628001bb8a0075c2200014e9c00520e2
  | _ => 0
private def blockPrim_g18 : ℕ → ℕ
  | 0 => 0x8007688a001a5628000a88a00123a20000098a00ece62000fd18800565e280037b8a003b32200098e88001a4a20002b2880022062803b1e8a00047620008ac8a0010e220009e38800008e2
  | 1 => 0x803b7888005676280087e8a0076e220001838e0017c228003f58800232a2803b5a8a0076b2200099488003e0e2001ea98800049230001f88a0002ba28008788800872e2
  | 2 => 0x80012b8800532a2001a8114000a4a38002978a0002ce28002d688005e762001e828c0004fe78000c88a000b5628004f58a0002de20006a38800c33a200178194000a3a2
  | 3 => 0x80027e880007c6380049a8a0007fa2801de888001b3a280088a8a002fd228007778800040e58002638a0007f6280008d8800057e3
  | 4 => 0x200501a2800c03880006862801e068a00036228014038a00055620005bf8a00030a20000012e0006aa20001328e0015ce200058f8a00efc228000f38a0027f22803be78a004fde28000868a002fea2
  | 5 => 0x20005062003f8194004b162803c4188002f2a28000808e0004a228005798a0002de20002c488004a0e28001958a003026280140f880093a620008cb8a00503628001778800260658008968a001e0e2803c1a8a00020e2
  | 6 => 0x8001c78a00031a28014288800168628014248a00021a28002038a0007522800a108a00507e20008b28a0018222801e278800260a2
  | 7 => 0x80143a88001bde28001af880026da28000b08800223a28000fe8800c204380040a8a003c9a2800a198a0002fe2803c9588002604500069a8a00085a2800c1b8a0050b62800204880027d22803c838a000c1a2
  | 8 => 0x3a56280144b8a001622200089788003e862803cd78a001b0a280012b8800051638005108a0012b220033cb8a000cca280009b8a00056628004568a0030922
  | 9 => 0x80145d8a00066e28002e8880007822803d0a8800000a2000f81160022de2801e818800271228000b38800234e300000b88005ea620002811e0002322
  | 10 => 0x20028de280010588004a6a280146c8800225228005918800260a28004b58a0002a2200001d88002fc62803d2b8a003d2a20056da8a001462280008a8a007a42280011c88000f2a2
  | 11 => 0xeda8a00033228006d588005e8628004198a00039e2803d768800262e28000d788001a1628008c68a001eb6280008788003e1a28000e08a000346280008d8a00050220002ce88001a2e2
  | 12 => 0x2001b6e200129e8a0007f62801ed5880076d620001d38c00000e2800194880017de28014888800049258000e48a00060220005df8a0011962
  | 13 => 0x20006b228002948a000496280042088002e6a20008f48800776620005814e003dde280034188001a3a280041f8a000b3e28002938a0003ce2803dd0880004e23800a4c8800a6fe200088f8800560e2
  | 14 => 0x2007c4620023810e0031b228014b488000a6a2803e1b8a0005ea2803e188a0006e620001b58a0002c2280046e8a000aca28000c68a00045a20006928a001b8e28007bf8a00131228002f38a00f7d220030b688000f2e2
  | 15 => 0x200043a28001e38a0007ca2000ba48800000e28000dd8a00084e20035ca8a00063a2000ece8a00020220009958a00f8e62800a5e8a001ba628002978800178228000d18a0031be20041818a00238620008811e00020e2
  | _ => 0
private def blockPrim_g19 : ℕ → ℕ
  | 0 => 0x80047788003a045803e848a00099e2803e818a0029aa280016b880000922001ec18a0014ce28014cd88000a8e58001af8a000266280009c88002604b
  | 1 => 0x1ab28a0010ba20051e28a0002ba280037b8a0003be2000b8f8a0002ea20000018e000a0628014df88003e5e200088e880004b2780009b8a001bce2
  | 2 => 0x14c18a000a122000eb28e001f7628004d68a0053da2000e9288002616280037d88008f2e2803ecf8a000bf628001418a00fb1a28006f98a0032362
  | 3 => 0x20003762000fca8a00067a2001a9e8a00150a28015098a0002ce28001168a00054220009828a0010d220017f28a0007e220008e98a003f0a20000011600021e280053f8a0007a22
  | 4 => 0x20007ae28000a58a0003e6280010588000582d8007e98a0032a220006ac8800767a20014a78a00fcfa20001b696002a2228004838a0004ae2
  | 5 => 0x200021a20001389c0007e22803f8988001b1628001718a002a56200149e8800178a28009118a007ef228005498a0003622800fda8a001c2e280010e8a00243a200029d880006ce3
  | 6 => 0x20004662800aa088003e0620012838a00fef2280054f8800a70620008c48a0054e62000bb68800068e2800a9b8800000e28015368a00fe7a280065c8a0009162803f988a0054ca28000bf88000a3e2
  | 7 => 0x525e28005548a000c2e20001b28a0005f220009948a002482280154b88002e9e28001ef88007a8628000e98a0011062801fe98a00030a28000b78800277e2
  | 8 => 0x49e38002608a001256200001288005fd220002a48a00026628040258a00034a280008d88000aca28001048a00024a280038f8a000aae2001dc58800003a28001418a00088a280400a88000fbe280012f88002e0a28040018a00029620000010c061a051
  | _ => 0
private def blockPrim (blk : ℕ) : ℕ := match blk / 16 with
  | 0 => blockPrim_g0 (blk % 16)
  | 1 => blockPrim_g1 (blk % 16)
  | 2 => blockPrim_g2 (blk % 16)
  | 3 => blockPrim_g3 (blk % 16)
  | 4 => blockPrim_g4 (blk % 16)
  | 5 => blockPrim_g5 (blk % 16)
  | 6 => blockPrim_g6 (blk % 16)
  | 7 => blockPrim_g7 (blk % 16)
  | 8 => blockPrim_g8 (blk % 16)
  | 9 => blockPrim_g9 (blk % 16)
  | 10 => blockPrim_g10 (blk % 16)
  | 11 => blockPrim_g11 (blk % 16)
  | 12 => blockPrim_g12 (blk % 16)
  | 13 => blockPrim_g13 (blk % 16)
  | 14 => blockPrim_g14 (blk % 16)
  | 15 => blockPrim_g15 (blk % 16)
  | 16 => blockPrim_g16 (blk % 16)
  | 17 => blockPrim_g17 (blk % 16)
  | 18 => blockPrim_g18 (blk % 16)
  | 19 => blockPrim_g19 (blk % 16)
  | _ => 0
private def piBlkPrefix_g0 : ℕ → ℕ
  | 0 => 0
  | 1 => 46
  | 2 => 81
  | 3 => 114
  | 4 => 146
  | 5 => 176
  | 6 => 205
  | 7 => 232
  | 8 => 263
  | 9 => 290
  | 10 => 317
  | 11 => 343
  | 12 => 368
  | 13 => 398
  | 14 => 424
  | 15 => 446
  | _ => 0
private def piBlkPrefix_g1 : ℕ → ℕ
  | 0 => 473
  | 1 => 499
  | 2 => 526
  | 3 => 550
  | 4 => 574
  | 5 => 600
  | 6 => 623
  | 7 => 649
  | 8 => 675
  | 9 => 697
  | 10 => 721
  | 11 => 747
  | 12 => 774
  | 13 => 794
  | 14 => 819
  | 15 => 842
  | _ => 0
private def piBlkPrefix_g2 : ℕ → ℕ
  | 0 => 867
  | 1 => 890
  | 2 => 914
  | 3 => 936
  | 4 => 959
  | 5 => 985
  | 6 => 1006
  | 7 => 1027
  | 8 => 1051
  | 9 => 1072
  | 10 => 1098
  | 11 => 1122
  | 12 => 1145
  | 13 => 1170
  | 14 => 1192
  | 15 => 1217
  | _ => 0
private def piBlkPrefix_g3 : ℕ → ℕ
  | 0 => 1237
  | 1 => 1262
  | 2 => 1284
  | 3 => 1305
  | 4 => 1327
  | 5 => 1348
  | 6 => 1370
  | 7 => 1391
  | 8 => 1409
  | 9 => 1435
  | 10 => 1457
  | 11 => 1478
  | 12 => 1504
  | 13 => 1527
  | 14 => 1551
  | 15 => 1573
  | _ => 0
private def piBlkPrefix_g4 : ℕ → ℕ
  | 0 => 1592
  | 1 => 1613
  | 2 => 1637
  | 3 => 1658
  | 4 => 1675
  | 5 => 1698
  | 6 => 1720
  | 7 => 1746
  | 8 => 1765
  | 9 => 1791
  | 10 => 1812
  | 11 => 1837
  | 12 => 1859
  | 13 => 1879
  | 14 => 1899
  | 15 => 1919
  | _ => 0
private def piBlkPrefix_g5 : ℕ → ℕ
  | 0 => 1939
  | 1 => 1960
  | 2 => 1983
  | 3 => 2004
  | 4 => 2027
  | 5 => 2046
  | 6 => 2070
  | 7 => 2094
  | 8 => 2116
  | 9 => 2133
  | 10 => 2150
  | 11 => 2169
  | 12 => 2190
  | 13 => 2214
  | 14 => 2234
  | 15 => 2255
  | _ => 0
private def piBlkPrefix_g6 : ℕ → ℕ
  | 0 => 2280
  | 1 => 2302
  | 2 => 2321
  | 3 => 2342
  | 4 => 2360
  | 5 => 2384
  | 6 => 2405
  | 7 => 2429
  | 8 => 2449
  | 9 => 2470
  | 10 => 2492
  | 11 => 2513
  | 12 => 2533
  | 13 => 2555
  | 14 => 2580
  | 15 => 2598
  | _ => 0
private def piBlkPrefix_g7 : ℕ → ℕ
  | 0 => 2614
  | 1 => 2638
  | 2 => 2663
  | 3 => 2688
  | 4 => 2704
  | 5 => 2724
  | 6 => 2740
  | 7 => 2762
  | 8 => 2781
  | 9 => 2801
  | 10 => 2821
  | 11 => 2842
  | 12 => 2864
  | 13 => 2884
  | 14 => 2907
  | 15 => 2923
  | _ => 0
private def piBlkPrefix_g8 : ℕ → ℕ
  | 0 => 2948
  | 1 => 2970
  | 2 => 2989
  | 3 => 3005
  | 4 => 3022
  | 5 => 3047
  | 6 => 3069
  | 7 => 3086
  | 8 => 3107
  | 9 => 3133
  | 10 => 3153
  | 11 => 3172
  | 12 => 3194
  | 13 => 3213
  | 14 => 3230
  | 15 => 3248
  | _ => 0
private def piBlkPrefix_g9 : ℕ → ℕ
  | 0 => 3269
  | 1 => 3288
  | 2 => 3306
  | 3 => 3329
  | 4 => 3348
  | 5 => 3373
  | 6 => 3389
  | 7 => 3409
  | 8 => 3427
  | 9 => 3447
  | 10 => 3468
  | 11 => 3492
  | 12 => 3512
  | 13 => 3533
  | 14 => 3555
  | 15 => 3575
  | _ => 0
private def piBlkPrefix_g10 : ℕ → ℕ
  | 0 => 3598
  | 1 => 3621
  | 2 => 3639
  | 3 => 3656
  | 4 => 3679
  | 5 => 3700
  | 6 => 3721
  | 7 => 3738
  | 8 => 3758
  | 9 => 3777
  | 10 => 3795
  | 11 => 3814
  | 12 => 3836
  | 13 => 3855
  | 14 => 3873
  | 15 => 3896
  | _ => 0
private def piBlkPrefix_g11 : ℕ → ℕ
  | 0 => 3920
  | 1 => 3937
  | 2 => 3959
  | 3 => 3982
  | 4 => 3998
  | 5 => 4017
  | 6 => 4034
  | 7 => 4052
  | 8 => 4070
  | 9 => 4092
  | 10 => 4112
  | 11 => 4135
  | 12 => 4154
  | 13 => 4172
  | 14 => 4195
  | 15 => 4212
  | _ => 0
private def piBlkPrefix_g12 : ℕ → ℕ
  | 0 => 4231
  | 1 => 4249
  | 2 => 4265
  | 3 => 4288
  | 4 => 4306
  | 5 => 4328
  | 6 => 4347
  | 7 => 4369
  | 8 => 4392
  | 9 => 4413
  | 10 => 4435
  | 11 => 4455
  | 12 => 4479
  | 13 => 4499
  | 14 => 4514
  | 15 => 4531
  | _ => 0
private def piBlkPrefix_g13 : ℕ → ℕ
  | 0 => 4551
  | 1 => 4567
  | 2 => 4589
  | 3 => 4612
  | 4 => 4627
  | 5 => 4649
  | 6 => 4669
  | 7 => 4687
  | 8 => 4706
  | 9 => 4724
  | 10 => 4743
  | 11 => 4761
  | 12 => 4780
  | 13 => 4796
  | 14 => 4817
  | 15 => 4839
  | _ => 0
private def piBlkPrefix_g14 : ℕ → ℕ
  | 0 => 4852
  | 1 => 4871
  | 2 => 4893
  | 3 => 4914
  | 4 => 4934
  | 5 => 4952
  | 6 => 4970
  | 7 => 4990
  | 8 => 5008
  | 9 => 5030
  | 10 => 5051
  | 11 => 5070
  | 12 => 5093
  | 13 => 5110
  | 14 => 5130
  | 15 => 5153
  | _ => 0
private def piBlkPrefix_g15 : ℕ → ℕ
  | 0 => 5172
  | 1 => 5191
  | 2 => 5204
  | 3 => 5223
  | 4 => 5243
  | 5 => 5265
  | 6 => 5287
  | 7 => 5307
  | 8 => 5326
  | 9 => 5345
  | 10 => 5359
  | 11 => 5380
  | 12 => 5400
  | 13 => 5421
  | 14 => 5440
  | 15 => 5456
  | _ => 0
private def piBlkPrefix_g16 : ℕ → ℕ
  | 0 => 5477
  | 1 => 5498
  | 2 => 5515
  | 3 => 5532
  | 4 => 5556
  | 5 => 5575
  | 6 => 5592
  | 7 => 5612
  | 8 => 5628
  | 9 => 5646
  | 10 => 5670
  | 11 => 5688
  | 12 => 5709
  | 13 => 5728
  | 14 => 5748
  | 15 => 5770
  | _ => 0
private def piBlkPrefix_g17 : ℕ → ℕ
  | 0 => 5792
  | 1 => 5813
  | 2 => 5830
  | 3 => 5850
  | 4 => 5870
  | 5 => 5890
  | 6 => 5910
  | 7 => 5929
  | 8 => 5948
  | 9 => 5964
  | 10 => 5988
  | 11 => 6008
  | 12 => 6028
  | 13 => 6047
  | 14 => 6062
  | 15 => 6082
  | _ => 0
private def piBlkPrefix_g18 : ℕ → ℕ
  | 0 => 6098
  | 1 => 6118
  | 2 => 6136
  | 3 => 6154
  | 4 => 6168
  | 5 => 6189
  | 6 => 6212
  | 7 => 6226
  | 8 => 6248
  | 9 => 6265
  | 10 => 6281
  | 11 => 6300
  | 12 => 6320
  | 13 => 6335
  | 14 => 6356
  | 15 => 6379
  | _ => 0
private def piBlkPrefix_g19 : ℕ → ℕ
  | 0 => 6402
  | 1 => 6418
  | 2 => 6434
  | 3 => 6450
  | 4 => 6469
  | 5 => 6484
  | 6 => 6503
  | 7 => 6524
  | 8 => 6541
  | _ => 0
private def piBlkPrefix (blk : ℕ) : ℕ := match blk / 16 with
  | 0 => piBlkPrefix_g0 (blk % 16)
  | 1 => piBlkPrefix_g1 (blk % 16)
  | 2 => piBlkPrefix_g2 (blk % 16)
  | 3 => piBlkPrefix_g3 (blk % 16)
  | 4 => piBlkPrefix_g4 (blk % 16)
  | 5 => piBlkPrefix_g5 (blk % 16)
  | 6 => piBlkPrefix_g6 (blk % 16)
  | 7 => piBlkPrefix_g7 (blk % 16)
  | 8 => piBlkPrefix_g8 (blk % 16)
  | 9 => piBlkPrefix_g9 (blk % 16)
  | 10 => piBlkPrefix_g10 (blk % 16)
  | 11 => piBlkPrefix_g11 (blk % 16)
  | 12 => piBlkPrefix_g12 (blk % 16)
  | 13 => piBlkPrefix_g13 (blk % 16)
  | 14 => piBlkPrefix_g14 (blk % 16)
  | 15 => piBlkPrefix_g15 (blk % 16)
  | 16 => piBlkPrefix_g16 (blk % 16)
  | 17 => piBlkPrefix_g17 (blk % 16)
  | 18 => piBlkPrefix_g18 (blk % 16)
  | 19 => piBlkPrefix_g19 (blk % 16)
  | _ => 0

private def isPrimeTbl (n : ℕ) : Bool :=
  if n < 11 then n == 2 || n == 3 || n == 5 || n == 7
  else if n % 2 == 0 || n % 3 == 0 || n % 5 == 0 || n % 7 == 0 then false
  else ((blockMask210 (n / 210)) / (2 ^ (n % 210))) % 2 == 1

private def myGcd (a b : ℕ) : ℕ → ℕ
  | 0 => b
  | fuel + 1 => if b == 0 then a else myGcd b (a % b) fuel

private def modPow17 (b e m : ℕ) : ℕ :=
  let r := 1
  let r := if e % 2 == 1 then (r * b) % m else r; let b := (b * b) % m; let e := e / 2
  let r := if e % 2 == 1 then (r * b) % m else r; let b := (b * b) % m; let e := e / 2
  let r := if e % 2 == 1 then (r * b) % m else r; let b := (b * b) % m; let e := e / 2
  let r := if e % 2 == 1 then (r * b) % m else r; let b := (b * b) % m; let e := e / 2
  let r := if e % 2 == 1 then (r * b) % m else r; let b := (b * b) % m; let e := e / 2
  let r := if e % 2 == 1 then (r * b) % m else r; let b := (b * b) % m; let e := e / 2
  let r := if e % 2 == 1 then (r * b) % m else r; let b := (b * b) % m; let e := e / 2
  let r := if e % 2 == 1 then (r * b) % m else r; let b := (b * b) % m; let e := e / 2
  let r := if e % 2 == 1 then (r * b) % m else r; let b := (b * b) % m; let e := e / 2
  let r := if e % 2 == 1 then (r * b) % m else r; let b := (b * b) % m; let e := e / 2
  let r := if e % 2 == 1 then (r * b) % m else r; let b := (b * b) % m; let e := e / 2
  let r := if e % 2 == 1 then (r * b) % m else r; let b := (b * b) % m; let e := e / 2
  let r := if e % 2 == 1 then (r * b) % m else r; let b := (b * b) % m; let e := e / 2
  let r := if e % 2 == 1 then (r * b) % m else r; let b := (b * b) % m; let e := e / 2
  let r := if e % 2 == 1 then (r * b) % m else r; let b := (b * b) % m; let e := e / 2
  let r := if e % 2 == 1 then (r * b) % m else r; let b := (b * b) % m; let e := e / 2
  let r := if e % 2 == 1 then (r * b) % m else r
  r

private def stripPow (m q : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc => if m % q == 0 then stripPow (m / q) q k (acc * q) else acc

private def checkQ (n a q : ℕ) : Bool :=
  if q == 0 then true
  else q < n && isPrimeTbl q && ((n - 1) % q == 0) &&
    myGcd (modPow17 a ((n - 1) / q) n - 1) n 24 == 1

private def checkPock (n entry : ℕ) : Bool :=
  let a := entry % 32
  let big := (entry / 536870912) % 2
  if big == 1 then
    let q1 := (entry / 32) % 65536
    let F := stripPow (n - 1) q1 4 1
    2 ≤ q1 && F * F > n && modPow17 a (n - 1) n == 1 && checkQ n a q1
  else
    let q1 := (entry / 32) % 256
    let q2 := (entry / 8192) % 256
    let q3 := (entry / 2097152) % 256
    let F1 := stripPow (n - 1) q1 16 1
    let F2 := if q2 == 0 then 1 else stripPow (n - 1) q2 10 1
    let F3 := if q3 == 0 then 1 else stripPow (n - 1) q3 6 1
    let F := F1 * F2 * F3
    2 ≤ q1 && ((n - 1) % F == 0) && F * F > n && modPow17 a (n - 1) n == 1 &&
    checkQ n a q1 && checkQ n a q2 && checkQ n a q3

private def checkWheel (base mask comp prim : ℕ) : List ℕ → Bool
  | [] => true
  | r :: rs =>
    let n := base + r
    if n < 11 then checkWheel base mask comp prim rs
    else if (mask / (2 ^ r)) % 2 == 1 then
      checkPock n (prim % 1073741824) && checkWheel base mask comp (prim / 1073741824) rs
    else
      let d := smallP (comp % 64)
      (2 ≤ d) && (d < n) && (n % d == 0) && checkWheel base mask (comp / 64) prim rs

private def checkBlock (blk : ℕ) : Bool :=
  checkWheel (blk * 210) (blockMask210 blk) (blockComp blk) (blockPrim blk) wheel210

private def checkBlockRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => checkBlock lo && checkBlockRange (lo + 1) k

set_option maxHeartbeats 1600000 in
private def checkBlockRange_0 : PLift (checkBlockRange 0 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private def checkBlockRange_1 : PLift (checkBlockRange 16 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private def checkBlockRange_2 : PLift (checkBlockRange 32 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private def checkBlockRange_3 : PLift (checkBlockRange 48 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private def checkBlockRange_4 : PLift (checkBlockRange 64 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private def checkBlockRange_5 : PLift (checkBlockRange 80 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private def checkBlockRange_6 : PLift (checkBlockRange 96 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private def checkBlockRange_7 : PLift (checkBlockRange 112 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private def checkBlockRange_8 : PLift (checkBlockRange 128 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private def checkBlockRange_9 : PLift (checkBlockRange 144 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private def checkBlockRange_10 : PLift (checkBlockRange 160 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private def checkBlockRange_11 : PLift (checkBlockRange 176 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private def checkBlockRange_12 : PLift (checkBlockRange 192 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private def checkBlockRange_13 : PLift (checkBlockRange 208 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private def checkBlockRange_14 : PLift (checkBlockRange 224 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private def checkBlockRange_15 : PLift (checkBlockRange 240 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private def checkBlockRange_16 : PLift (checkBlockRange 256 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private def checkBlockRange_17 : PLift (checkBlockRange 272 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private def checkBlockRange_18 : PLift (checkBlockRange 288 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private def checkBlockRange_19 : PLift (checkBlockRange 304 9 = true) := ⟨by decide +kernel⟩

private lemma checkBlock_of_lt {blk : ℕ} (hblk : blk < 313) : checkBlock blk = true := by
  have hgo : ∀ lo len, checkBlockRange lo len = true → ∀ b, lo ≤ b → b < lo + len → checkBlock b = true := by
    intro lo len; induction len generalizing lo with
    | zero => intro _ b h1 h2; omega
    | succ k ih =>
      intro h b h1 h2; unfold checkBlockRange at h; simp only [Bool.and_eq_true] at h
      by_cases heq : b = lo
      · subst heq; exact h.1
      · exact ih (lo + 1) h.2 b (by omega) (by omega)
  if h0 : blk < 16 then exact hgo 0 16 checkBlockRange_0.down blk (by omega) h0
  else
  if h1 : blk < 32 then exact hgo 16 16 checkBlockRange_1.down blk (by omega) h1
  else
  if h2 : blk < 48 then exact hgo 32 16 checkBlockRange_2.down blk (by omega) h2
  else
  if h3 : blk < 64 then exact hgo 48 16 checkBlockRange_3.down blk (by omega) h3
  else
  if h4 : blk < 80 then exact hgo 64 16 checkBlockRange_4.down blk (by omega) h4
  else
  if h5 : blk < 96 then exact hgo 80 16 checkBlockRange_5.down blk (by omega) h5
  else
  if h6 : blk < 112 then exact hgo 96 16 checkBlockRange_6.down blk (by omega) h6
  else
  if h7 : blk < 128 then exact hgo 112 16 checkBlockRange_7.down blk (by omega) h7
  else
  if h8 : blk < 144 then exact hgo 128 16 checkBlockRange_8.down blk (by omega) h8
  else
  if h9 : blk < 160 then exact hgo 144 16 checkBlockRange_9.down blk (by omega) h9
  else
  if h10 : blk < 176 then exact hgo 160 16 checkBlockRange_10.down blk (by omega) h10
  else
  if h11 : blk < 192 then exact hgo 176 16 checkBlockRange_11.down blk (by omega) h11
  else
  if h12 : blk < 208 then exact hgo 192 16 checkBlockRange_12.down blk (by omega) h12
  else
  if h13 : blk < 224 then exact hgo 208 16 checkBlockRange_13.down blk (by omega) h13
  else
  if h14 : blk < 240 then exact hgo 224 16 checkBlockRange_14.down blk (by omega) h14
  else
  if h15 : blk < 256 then exact hgo 240 16 checkBlockRange_15.down blk (by omega) h15
  else
  if h16 : blk < 272 then exact hgo 256 16 checkBlockRange_16.down blk (by omega) h16
  else
  if h17 : blk < 288 then exact hgo 272 16 checkBlockRange_17.down blk (by omega) h17
  else
  if h18 : blk < 304 then exact hgo 288 16 checkBlockRange_18.down blk (by omega) h18
  else
  exact hgo 304 9 checkBlockRange_19.down blk (by omega) hblk

private lemma myGcd_eq_one_coprime : ∀ fuel a b, myGcd a b fuel = 1 → Nat.Coprime a b := by
  intro fuel; induction fuel with
  | zero => intro a b h; simp [myGcd] at h; rw [h]; exact Nat.coprime_one_right a
  | succ k ih =>
    intro a b h; unfold myGcd at h
    by_cases hb : b = 0
    · simp [hb] at h; rw [hb, h]; exact Nat.coprime_one_left 0
    · simp [hb] at h
      have hcop := ih b (a % b) h
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm] at hcop
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec]; exact hcop

private lemma modPow17_eq {b e m : ℕ} (hm : 2 ≤ m) (he : e < 2 ^ 17) :
    modPow17 b e m = b ^ e % m := by
  have hstep : ∀ (r b e : ℕ),
      ((if e % 2 == 1 then (r * b) % m else r) * ((b * b) % m) ^ (e / 2)) % m =
        (r * b ^ e) % m := by
    intro r b e
    have hmul : (b * b) ^ (e / 2) = b ^ (2 * (e / 2)) := by rw [← pow_two, ← pow_mul]
    by_cases ho : e % 2 = 1
    · simp only [ho, beq_self_eq_true, ↓reduceIte]
      calc ((r * b) % m * ((b * b) % m) ^ (e / 2)) % m
          = (r * b * (b * b) ^ (e / 2)) % m := by
              rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        _ = (r * b ^ (2 * (e / 2) + 1)) % m := by rw [hmul, pow_succ, mul_assoc, mul_comm b]
        _ = (r * b ^ e) % m := by rw [show 2 * (e / 2) + 1 = e by omega]
    · have hev : e % 2 = 0 := by omega
      simp only [hev, show (0 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]
      calc (r * ((b * b) % m) ^ (e / 2)) % m
          = (r * (b * b) ^ (e / 2)) % m := by
              rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        _ = (r * b ^ (2 * (e / 2))) % m := by rw [hmul]
        _ = (r * b ^ e) % m := by rw [show 2 * (e / 2) = e by omega]
  have hlt : ∀ r, r < m → (r * b ^ (0 : ℕ)) % m = r := by
    intro r hr; simp [Nat.mod_eq_of_lt hr]
  unfold modPow17
  have h1 : (1 : ℕ) < m := by omega
  have hr : ∀ x y, x < m → (if y % 2 == 1 then (x * b) % m else x) < m := by
    intro x y hx; split_ifs; exact Nat.mod_lt _ (by omega); exact hx
  -- Track invariant (r * b^e) % m = b^e_0 % m through all 17 bits!
  have hlast : e / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 = 0 := by omega
  set r0 : ℕ := 1; set b0 := b; set e0 := e
  have hr0 : r0 < m := h1
  have inv0 : (r0 * b0 ^ e0) % m = b ^ e % m := by simp [r0, b0, e0]
  set r1 := if e0 % 2 == 1 then (r0 * b0) % m else r0
  set b1 := (b0 * b0) % m; set e1 := e0 / 2
  have hr1 : r1 < m := by dsimp only [r1]; split_ifs; exact Nat.mod_lt _ (by omega); exact hr0
  have inv1 : (r1 * b1 ^ e1) % m = b ^ e % m := by
    rw [← inv0]; exact hstep r0 b0 e0
  set r2 := if e1 % 2 == 1 then (r1 * b1) % m else r1
  set b2 := (b1 * b1) % m; set e2 := e1 / 2
  have hr2 : r2 < m := by dsimp only [r2]; split_ifs; exact Nat.mod_lt _ (by omega); exact hr1
  have inv2 : (r2 * b2 ^ e2) % m = b ^ e % m := by
    rw [← inv1]; exact hstep r1 b1 e1
  set r3 := if e2 % 2 == 1 then (r2 * b2) % m else r2
  set b3 := (b2 * b2) % m; set e3 := e2 / 2
  have hr3 : r3 < m := by dsimp only [r3]; split_ifs; exact Nat.mod_lt _ (by omega); exact hr2
  have inv3 : (r3 * b3 ^ e3) % m = b ^ e % m := by
    rw [← inv2]; exact hstep r2 b2 e2
  set r4 := if e3 % 2 == 1 then (r3 * b3) % m else r3
  set b4 := (b3 * b3) % m; set e4 := e3 / 2
  have hr4 : r4 < m := by dsimp only [r4]; split_ifs; exact Nat.mod_lt _ (by omega); exact hr3
  have inv4 : (r4 * b4 ^ e4) % m = b ^ e % m := by
    rw [← inv3]; exact hstep r3 b3 e3
  set r5 := if e4 % 2 == 1 then (r4 * b4) % m else r4
  set b5 := (b4 * b4) % m; set e5 := e4 / 2
  have hr5 : r5 < m := by dsimp only [r5]; split_ifs; exact Nat.mod_lt _ (by omega); exact hr4
  have inv5 : (r5 * b5 ^ e5) % m = b ^ e % m := by
    rw [← inv4]; exact hstep r4 b4 e4
  set r6 := if e5 % 2 == 1 then (r5 * b5) % m else r5
  set b6 := (b5 * b5) % m; set e6 := e5 / 2
  have hr6 : r6 < m := by dsimp only [r6]; split_ifs; exact Nat.mod_lt _ (by omega); exact hr5
  have inv6 : (r6 * b6 ^ e6) % m = b ^ e % m := by
    rw [← inv5]; exact hstep r5 b5 e5
  set r7 := if e6 % 2 == 1 then (r6 * b6) % m else r6
  set b7 := (b6 * b6) % m; set e7 := e6 / 2
  have hr7 : r7 < m := by dsimp only [r7]; split_ifs; exact Nat.mod_lt _ (by omega); exact hr6
  have inv7 : (r7 * b7 ^ e7) % m = b ^ e % m := by
    rw [← inv6]; exact hstep r6 b6 e6
  set r8 := if e7 % 2 == 1 then (r7 * b7) % m else r7
  set b8 := (b7 * b7) % m; set e8 := e7 / 2
  have hr8 : r8 < m := by dsimp only [r8]; split_ifs; exact Nat.mod_lt _ (by omega); exact hr7
  have inv8 : (r8 * b8 ^ e8) % m = b ^ e % m := by
    rw [← inv7]; exact hstep r7 b7 e7
  set r9 := if e8 % 2 == 1 then (r8 * b8) % m else r8
  set b9 := (b8 * b8) % m; set e9 := e8 / 2
  have hr9 : r9 < m := by dsimp only [r9]; split_ifs; exact Nat.mod_lt _ (by omega); exact hr8
  have inv9 : (r9 * b9 ^ e9) % m = b ^ e % m := by
    rw [← inv8]; exact hstep r8 b8 e8
  set r10 := if e9 % 2 == 1 then (r9 * b9) % m else r9
  set b10 := (b9 * b9) % m; set e10 := e9 / 2
  have hr10 : r10 < m := by dsimp only [r10]; split_ifs; exact Nat.mod_lt _ (by omega); exact hr9
  have inv10 : (r10 * b10 ^ e10) % m = b ^ e % m := by
    rw [← inv9]; exact hstep r9 b9 e9
  set r11 := if e10 % 2 == 1 then (r10 * b10) % m else r10
  set b11 := (b10 * b10) % m; set e11 := e10 / 2
  have hr11 : r11 < m := by dsimp only [r11]; split_ifs; exact Nat.mod_lt _ (by omega); exact hr10
  have inv11 : (r11 * b11 ^ e11) % m = b ^ e % m := by
    rw [← inv10]; exact hstep r10 b10 e10
  set r12 := if e11 % 2 == 1 then (r11 * b11) % m else r11
  set b12 := (b11 * b11) % m; set e12 := e11 / 2
  have hr12 : r12 < m := by dsimp only [r12]; split_ifs; exact Nat.mod_lt _ (by omega); exact hr11
  have inv12 : (r12 * b12 ^ e12) % m = b ^ e % m := by
    rw [← inv11]; exact hstep r11 b11 e11
  set r13 := if e12 % 2 == 1 then (r12 * b12) % m else r12
  set b13 := (b12 * b12) % m; set e13 := e12 / 2
  have hr13 : r13 < m := by dsimp only [r13]; split_ifs; exact Nat.mod_lt _ (by omega); exact hr12
  have inv13 : (r13 * b13 ^ e13) % m = b ^ e % m := by
    rw [← inv12]; exact hstep r12 b12 e12
  set r14 := if e13 % 2 == 1 then (r13 * b13) % m else r13
  set b14 := (b13 * b13) % m; set e14 := e13 / 2
  have hr14 : r14 < m := by dsimp only [r14]; split_ifs; exact Nat.mod_lt _ (by omega); exact hr13
  have inv14 : (r14 * b14 ^ e14) % m = b ^ e % m := by
    rw [← inv13]; exact hstep r13 b13 e13
  set r15 := if e14 % 2 == 1 then (r14 * b14) % m else r14
  set b15 := (b14 * b14) % m; set e15 := e14 / 2
  have hr15 : r15 < m := by dsimp only [r15]; split_ifs; exact Nat.mod_lt _ (by omega); exact hr14
  have inv15 : (r15 * b15 ^ e15) % m = b ^ e % m := by
    rw [← inv14]; exact hstep r14 b14 e14
  set r16 := if e15 % 2 == 1 then (r15 * b15) % m else r15
  set b16 := (b15 * b15) % m; set e16 := e15 / 2
  have hr16 : r16 < m := by dsimp only [r16]; split_ifs; exact Nat.mod_lt _ (by omega); exact hr15
  have inv16 : (r16 * b16 ^ e16) % m = b ^ e % m := by
    rw [← inv15]; exact hstep r15 b15 e15
  set r17 := if e16 % 2 == 1 then (r16 * b16) % m else r16
  have hr17 : r17 < m := by dsimp only [r17]; split_ifs; exact Nat.mod_lt _ (by omega); exact hr16
  have inv17 : (r17 * ((b16 * b16) % m) ^ (e16 / 2)) % m = b ^ e % m := by
    rw [← inv16]; exact hstep r16 b16 e16
  have he16 : e16 / 2 = 0 := hlast
  rw [he16, pow_zero, mul_one, Nat.mod_eq_of_lt hr17] at inv17
  exact inv17

private lemma stripPow_spec : ∀ k m q acc, 2 ≤ q →
    (∃ t, stripPow m q k acc = acc * q ^ t ∧ (q ^ t) ∣ m) := by
  intro k; induction k with
  | zero => intro m q acc _; exact ⟨0, by simp [stripPow], one_dvd m⟩
  | succ k ih =>
    intro m q acc hq; unfold stripPow
    by_cases hd : m % q = 0
    · simp only [hd, beq_self_eq_true, ↓reduceIte]
      obtain ⟨t, h1, h2⟩ := ih (m / q) q (acc * q) hq
      refine ⟨t + 1, ?_, ?_⟩
      · rw [h1, pow_succ', mul_assoc]
      · have hmq : q * (m / q) = m := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)
        rw [pow_succ', ← hmq]; exact Nat.mul_dvd_mul_left q h2
    · simp only [beq_iff_eq, hd, ↓reduceIte]
      exact ⟨0, by simp, one_dvd m⟩

private lemma pocklington {n F a : ℕ} (hn : 2 ≤ n) (hF : F ∣ n - 1) (hsq : n < F * F)
    (hpow : a ^ (n - 1) % n = 1)
    (hq : ∀ q, q.Prime → q ∣ F → Nat.Coprime (a ^ ((n - 1) / q) % n - 1) n) :
    n.Prime := by
  by_contra hnp
  have hFpos : 0 < F := by by_contra!; simp [show F = 0 by omega] at hsq
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpn : p ∣ n := Nat.minFac_dvd n
  have hpsq : p * p ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hpF : p < F := by nlinarith
  have : Fact p.Prime := ⟨hp⟩
  have hap : ((a : ZMod p) ^ (n - 1)) = 1 := by
    have h1 : (a ^ (n - 1) : ℕ) % p = 1 % p := by
      have := congrArg (· % p) hpow
      rwa [Nat.mod_mod_of_dvd _ hpn] at this
    rw [← Nat.cast_pow]; simpa using (ZMod.natCast_eq_natCast_iff' (a ^ (n - 1)) 1 p).mpr h1
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega : n - 1 ≠ 0)] at hap; exact zero_ne_one hap
  let u : (ZMod p)ˣ := Units.mk0 (a : ZMod p) ha0
  have hu : u ^ (n - 1) = 1 := by ext; simpa [u] using hap
  set d := orderOf u
  have hd_dvd : d ∣ n - 1 := orderOf_dvd_of_pow_eq_one hu
  have hd_ne : d ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hd_dvd (by omega))
  have hFd : F ∣ d := by
    rw [← Nat.factorization_le_iff_dvd hFpos.ne' hd_ne]
    intro q
    by_cases hqF : F.factorization q = 0
    · rw [hqF]; exact Nat.zero_le _
    · have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hqF)
      have hq_dvd_F : q ∣ F := Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hqF)
      by_contra! hlt
      have hdn1 : d ∣ (n - 1) / q := by
        have hq_dvd_n1 : q ∣ n - 1 := hq_dvd_F.trans hF
        have hne : (n - 1) / q ≠ 0 := by
          have := Nat.div_pos (Nat.le_of_dvd (by omega) hq_dvd_n1) hq_prime.pos; omega
        rw [← Nat.factorization_le_iff_dvd hd_ne hne]
        intro r
        have hfn1 := (Nat.factorization_le_iff_dvd hd_ne (by omega : n - 1 ≠ 0)).mpr hd_dvd r
        have hdiv_fac : ((n - 1) / q).factorization = (n - 1).factorization - q.factorization := by
          rw [Nat.factorization_div hq_dvd_n1]
        rw [hdiv_fac, Finsupp.tsub_apply, hq_prime.factorization]
        by_cases hrq : r = q
        · subst hrq; simp only [Finsupp.single_eq_same]
          have hFn1 := (Nat.factorization_le_iff_dvd hFpos.ne' (by omega : n - 1 ≠ 0)).mpr hF r
          omega
        · rw [Finsupp.single_apply, if_neg (Ne.symm hrq), tsub_zero]; exact hfn1
      have huq : u ^ ((n - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdn1
      have haq : ((a : ZMod p) ^ ((n - 1) / q)) = 1 := by
        have := congrArg Units.val huq; simpa [u] using this
      set x := a ^ ((n - 1) / q) % n
      have hxp : (x : ZMod p) = 1 := by
        have h1 : x % p = (a ^ ((n - 1) / q)) % p := Nat.mod_mod_of_dvd _ hpn
        have h2 : (x : ZMod p) = ((a ^ ((n - 1) / q) : ℕ) : ZMod p) :=
          (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h1
        rw [h2, Nat.cast_pow]; exact haq
      have hxpos : 1 ≤ x := by
        by_contra! hx0; have hx0' : x = 0 := by omega
        rw [hx0', Nat.cast_zero] at hxp; exact zero_ne_one hxp
      have hpx1 : p ∣ x - 1 := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hxpos, hxp, Nat.cast_one, sub_self]
      have hcop := hq q hq_prime hq_dvd_F
      have hp1 : p ∣ 1 := by
        have := Nat.dvd_gcd hpx1 hpn; rwa [hcop.gcd_eq_one] at this
      exact hp.not_dvd_one hp1
  have hd_card : d ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
  rw [ZMod.card_units] at hd_card
  have hp2 := hp.two_le
  have hle : F ≤ p - 1 := (Nat.le_of_dvd (by omega) hFd).trans (Nat.le_of_dvd (by omega) hd_card)
  omega

private lemma mem_wheel210_of_coprime {r : ℕ} (hr : r < 210)
    (h2 : r % 2 ≠ 0) (h3 : r % 3 ≠ 0) (h5 : r % 5 ≠ 0) (h7 : r % 7 ≠ 0) :
    r ∈ wheel210 := by
  have hall : (List.range 210).all (fun r =>
      if r % 2 == 0 || r % 3 == 0 || r % 5 == 0 || r % 7 == 0 then true else decide (r ∈ wheel210)) = true := by decide +kernel
  have h := (List.all_eq_true.mp hall) r (List.mem_range.mpr hr)
  have hbf : (r % 2 == 0 || r % 3 == 0 || r % 5 == 0 || r % 7 == 0) = false := by simp [h2, h3, h5, h7]
  simpa [hbf] using h

private lemma checkWheel_mem {base mask comp prim : ℕ} {rs : List ℕ}
    (hchk : checkWheel base mask comp prim rs = true) {r : ℕ} (hmem : r ∈ rs)
    (h11 : 11 ≤ base + r) :
    if (mask / (2 ^ r)) % 2 == 1 then ∃ entry, checkPock (base + r) entry = true
    else ∃ d, 2 ≤ d ∧ d < base + r ∧ (base + r) % d = 0 := by
  induction rs generalizing comp prim with
  | nil => simp at hmem
  | cons r0 rs ih =>
    unfold checkWheel at hchk
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · simp only [show ¬(base + r < 11) by omega, ↓reduceIte] at hchk ⊢
      split_ifs at hchk ⊢ with hbit
      · simp only [Bool.and_eq_true] at hchk; exact ⟨prim % 1073741824, hchk.1⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
        exact ⟨smallP (comp % 64), hchk.1.1.1, hchk.1.1.2, hchk.1.2⟩
    · by_cases hlt : base + r0 < 11
      · simp only [hlt, ↓reduceIte] at hchk; exact ih hchk hmem'
      · simp only [hlt, ↓reduceIte] at hchk
        by_cases hbit : ((mask / 2 ^ r0) % 2 == 1) = true
        · simp only [hbit, ↓reduceIte, Bool.and_eq_true] at hchk; exact ih hchk.2 hmem'
        · have hbf : ((mask / 2 ^ r0) % 2 == 1) = false := Bool.eq_false_iff.mpr hbit
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk; exact ih hchk.2 hmem'

private lemma prime_iff_isPrimeTbl : ∀ n < 65730, n.Prime ↔ isPrimeTbl n = true := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h11 : n < 11
    · interval_cases n <;> decide
    · have h11' : 11 ≤ n := by omega
      set blk := n / 210; set r := n % 210
      have hblk : blk < 313 := by omega
      have hr : r < 210 := Nat.mod_lt n (by omega)
      have hnr : blk * 210 + r = n := by omega
      unfold isPrimeTbl; simp only [show ¬n < 11 by omega, ↓reduceIte]
      by_cases hdiv : n % 2 = 0 ∨ n % 3 = 0 ∨ n % 5 = 0 ∨ n % 7 = 0
      · have hb : (n % 2 == 0 || n % 3 == 0 || n % 5 == 0 || n % 7 == 0) = true := by
          rcases hdiv with h | h | h | h <;> simp [h]
        simp only [hb, ↓reduceIte, Bool.false_eq_true, iff_false]
        intro hp
        rcases hdiv with h2 | h3 | h5 | h7
        · have : 2 ∣ n := Nat.dvd_of_mod_eq_zero h2
          rcases hp.eq_one_or_self_of_dvd 2 this with h | h <;> omega
        · have : 3 ∣ n := Nat.dvd_of_mod_eq_zero h3
          rcases hp.eq_one_or_self_of_dvd 3 this with h | h <;> omega
        · have : 5 ∣ n := Nat.dvd_of_mod_eq_zero h5
          rcases hp.eq_one_or_self_of_dvd 5 this with h | h <;> omega
        · have : 7 ∣ n := Nat.dvd_of_mod_eq_zero h7
          rcases hp.eq_one_or_self_of_dvd 7 this with h | h <;> omega
      · push Not at hdiv
        obtain ⟨h2, h3, h5, h7⟩ := hdiv
        have hb : (n % 2 == 0 || n % 3 == 0 || n % 5 == 0 || n % 7 == 0) = false := by
          simp [h2, h3, h5, h7]
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        have hr_mem : r ∈ wheel210 := mem_wheel210_of_coprime hr (by omega) (by omega) (by omega) (by omega)
        have hcw := checkWheel_mem (checkBlock_of_lt hblk) hr_mem (by omega)
        rw [hnr] at hcw
        change n.Prime ↔ ((blockMask210 blk / (2 ^ r)) % 2 == 1) = true
        by_cases hbit : ((blockMask210 blk / (2 ^ r)) % 2 == 1) = true
        · simp only [hbit, ↓reduceIte] at hcw
          simp only [hbit, iff_true]
          obtain ⟨entry, hpock⟩ := hcw
          unfold checkPock at hpock; dsimp only at hpock
          have hq_ok : ∀ q a, checkQ n a q = true → q ≠ 0 →
              q.Prime ∧ Nat.Coprime (a ^ ((n - 1) / q) % n - 1) n := by
            intro q a hcq hq0; unfold checkQ at hcq
            simp only [beq_iff_eq, hq0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcq
            refine ⟨(ih q hcq.1.1.1 (by omega)).mpr hcq.1.1.2, ?_⟩
            have hdivlt : (n - 1) / q < 2 ^ 17 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
            have hpowq := modPow17_eq (b := a) (e := (n - 1) / q) (m := n) (by omega) hdivlt
            rw [← hpowq]; exact myGcd_eq_one_coprime 24 _ n hcq.2
          by_cases hbig : ((entry / 536870912) % 2 == 1) = true
          · simp only [hbig, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpock
            obtain ⟨⟨⟨hq1_2, hFsq⟩, hpow1⟩, hcq1⟩ := hpock
            set a := entry % 32; set q1 := (entry / 32) % 65536
            obtain ⟨t1, hF1, hd1⟩ := stripPow_spec 4 (n - 1) q1 1 hq1_2
            rw [one_mul] at hF1; rw [hF1] at hFsq
            obtain ⟨hq1_p, hcop1⟩ := hq_ok q1 a hcq1 (by omega)
            refine pocklington (a := a) (by omega) hd1 hFsq ?_ ?_
            · rwa [← modPow17_eq (by omega) (by omega)]
            · intro q hqp hqd
              have : q = q1 := (Nat.prime_dvd_prime_iff_eq hqp hq1_p).mp (hqp.dvd_of_dvd_pow hqd)
              subst this; exact hcop1
          · have hbigf : ((entry / 536870912) % 2 == 1) = false := Bool.eq_false_iff.mpr hbig
            simp only [hbigf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpock
            obtain ⟨⟨⟨⟨⟨⟨hq1_2, hFdvd⟩, hFsq⟩, hpow1⟩, hcq1⟩, hcq2⟩, hcq3⟩ := hpock
            set a := entry % 32; set q1 := (entry / 32) % 256
            set q2 := (entry / 8192) % 256; set q3 := (entry / 2097152) % 256
            obtain ⟨t1, hF1, _⟩ := stripPow_spec 16 (n - 1) q1 1 hq1_2
            rw [one_mul] at hF1
            obtain ⟨hq1_p, hcop1⟩ := hq_ok q1 a hcq1 (by omega)
            have hq2_div : ∀ q, q.Prime → q ∣ (if q2 = 0 then 1 else stripPow (n - 1) q2 10 1) →
                Nat.Coprime (a ^ ((n - 1) / q) % n - 1) n := by
              intro q hqp hqd; by_cases h0 : q2 = 0
              · simp [h0] at hqd; exact absurd hqd hqp.ne_one
              · simp [h0] at hqd
                obtain ⟨hq2_p, hcop2⟩ := hq_ok q2 a hcq2 h0
                obtain ⟨t2, hF2, _⟩ := stripPow_spec 10 (n - 1) q2 1 hq2_p.two_le
                rw [one_mul] at hF2; rw [hF2] at hqd
                have : q = q2 := (Nat.prime_dvd_prime_iff_eq hqp hq2_p).mp (hqp.dvd_of_dvd_pow hqd)
                subst this; exact hcop2
            have hq3_div : ∀ q, q.Prime → q ∣ (if q3 = 0 then 1 else stripPow (n - 1) q3 6 1) →
                Nat.Coprime (a ^ ((n - 1) / q) % n - 1) n := by
              intro q hqp hqd; by_cases h0 : q3 = 0
              · simp [h0] at hqd; exact absurd hqd hqp.ne_one
              · simp [h0] at hqd
                obtain ⟨hq3_p, hcop3⟩ := hq_ok q3 a hcq3 h0
                obtain ⟨t3, hF3, _⟩ := stripPow_spec 6 (n - 1) q3 1 hq3_p.two_le
                rw [one_mul] at hF3; rw [hF3] at hqd
                have : q = q3 := (Nat.prime_dvd_prime_iff_eq hqp hq3_p).mp (hqp.dvd_of_dvd_pow hqd)
                subst this; exact hcop3
            refine pocklington (a := a) (by omega) (Nat.dvd_of_mod_eq_zero hFdvd) hFsq ?_ ?_
            · rwa [← modPow17_eq (by omega) (by omega)]
            · intro q hqp hqd
              rcases hqp.dvd_mul.mp hqd with h12 | h3
              · rcases hqp.dvd_mul.mp h12 with h1 | h2
                · rw [hF1] at h1
                  have : q = q1 := (Nat.prime_dvd_prime_iff_eq hqp hq1_p).mp (hqp.dvd_of_dvd_pow h1)
                  subst this; exact hcop1
                · exact hq2_div q hqp h2
              · exact hq3_div q hqp h3
        · have hbf : ((blockMask210 blk / (2 ^ r)) % 2 == 1) = false := Bool.eq_false_iff.mpr hbit
          simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hcw
          simp only [hbf, Bool.false_eq_true, iff_false]
          obtain ⟨d, hd2, hdlt, hdmod⟩ := hcw
          intro hp
          rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdmod) with h | h <;> omega

/-! ### Fast verified `π(n)` via `popMask` and 115-chunk `H3` check on `[256, 65536)` -/

private def pop8 (b : ℕ) : ℕ :=
  b % 2 + (b / 2) % 2 + (b / 4) % 2 + (b / 8) % 2 +
  (b / 16) % 2 + (b / 32) % 2 + (b / 64) % 2 + (b / 128) % 2

private def popMask : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, m => pop8 (m % 256) + popMask k (m / 256)

private def nonWheelMask210 : ℕ := 0x1ff5d77d7dd77df5f75f77dfdd75dfdf77d77d7df75df5f75d7fd
private def pow2_210 : ℕ := 0x40000000000000000000000000000000000000000000000000000

private def piFast (n : ℕ) : ℕ :=
  piBlkPrefix (n / 210) + popMask 27 (blockMask210 (n / 210) % 2 ^ (n % 210 + 1))

private def checkPiClean : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, blk =>
    let m := blockMask210 blk
    let pm := popMask 27 m
    (if blk == 312 then true else piBlkPrefix blk + pm == piBlkPrefix (blk + 1)) &&
    (if blk == 0 then true else decide (m < pow2_210) && (popMask 27 (m + nonWheelMask210) == pm + 162)) &&
    checkPiClean k (blk + 1)

private lemma blockMask0_lt : blockMask210 0 < 2 ^ 210 := by decide
private lemma nonWheelMask210_lt : nonWheelMask210 < 2 ^ 210 := by decide
private lemma pow2_210_eq : pow2_210 = 2 ^ 210 := by decide
private lemma nonWheelMask210_pop : popMask 27 nonWheelMask210 = 162 := by decide +kernel
private lemma blockMask0_ok : (List.range 210).all (fun r => isPrimeTbl r == ((blockMask210 0 / 2 ^ r) % 2 == 1)) = true := by decide +kernel
private lemma nonWheelMask210_ok : (List.range 210).all (fun r =>
    if r % 2 == 0 || r % 3 == 0 || r % 5 == 0 || r % 7 == 0 then (nonWheelMask210 / 2 ^ r) % 2 == 1 else true) = true := by decide +kernel
set_option maxHeartbeats 1600000 in
private def checkPiClean_0 : PLift (checkPiClean 79 0 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private def checkPiClean_1 : PLift (checkPiClean 78 79 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private def checkPiClean_2 : PLift (checkPiClean 78 157 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private def checkPiClean_3 : PLift (checkPiClean 78 235 = true) := ⟨by decide +kernel⟩
private lemma piBlkPrefix_zero : piBlkPrefix 0 = 0 := by decide

private lemma pop8_eq (b : ℕ) :
    pop8 b = ((Finset.range 8).filter (fun i => (b / 2 ^ i) % 2 = 1)).card := by
  have hcard : ∀ n, ((Finset.range n).filter (fun i => (b / 2 ^ i) % 2 = 1)).card =
      ∑ i ∈ Finset.range n, (b / 2 ^ i) % 2 := by
    intro n; rw [Finset.card_filter]; refine Finset.sum_congr rfl fun i _ => ?_
    have hlt : (b / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    split_ifs <;> omega
  rw [hcard 8]; unfold pop8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num

private lemma popMask_eq : ∀ k m, m < 2 ^ (8 * k) →
    popMask k m = ((Finset.range (8 * k)).filter (fun i => (m / 2 ^ i) % 2 = 1)).card := by
  intro k; induction k with
  | zero => intro m hm; simp [popMask]
  | succ k ih =>
    intro m hm; unfold popMask
    have hm256 : m / 256 < 2 ^ (8 * k) := by
      have : 2 ^ (8 * (k + 1)) = 2 ^ (8 * k) * 256 := by rw [show 8 * (k + 1) = 8 * k + 8 by omega, pow_add]; norm_num
      rw [this] at hm; exact Nat.div_lt_of_lt_mul (by linarith)
    rw [ih (m / 256) hm256, pop8_eq]
    have hlow : ((Finset.range 8).filter (fun i => ((m % 256) / 2 ^ i) % 2 = 1)) =
        ((Finset.range 8).filter (fun i => (m / 2 ^ i) % 2 = 1)) := by
      ext i; simp only [mem_filter, mem_range]; constructor <;> rintro ⟨hi, hb⟩ <;> refine ⟨hi, ?_⟩
      · have hdiv : m / 2 ^ i = (m / 256) * 2 ^ (8 - i) + (m % 256) / 2 ^ i := by
          have h1 : 256 = 2 ^ i * 2 ^ (8 - i) := by rw [← pow_add, show i + (8 - i) = 8 by omega]; norm_num
          have h3 : m = 2 ^ i * (m / 256 * 2 ^ (8 - i)) + m % 256 :=
            (Nat.div_add_mod m 256).symm.trans (by rw [h1]; ring)
          conv_lhs => rw [h3]
          rw [Nat.mul_add_div (by positivity : 0 < 2 ^ i)]
        have hev : (m / 256 * 2 ^ (8 - i)) % 2 = 0 := by
          have : 2 ∣ 2 ^ (8 - i) := dvd_pow_self 2 (by omega)
          exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right this _)
        rw [hdiv]; omega
      · have hdiv : m / 2 ^ i = (m / 256) * 2 ^ (8 - i) + (m % 256) / 2 ^ i := by
          have h1 : 256 = 2 ^ i * 2 ^ (8 - i) := by rw [← pow_add, show i + (8 - i) = 8 by omega]; norm_num
          have h3 : m = 2 ^ i * (m / 256 * 2 ^ (8 - i)) + m % 256 :=
            (Nat.div_add_mod m 256).symm.trans (by rw [h1]; ring)
          conv_lhs => rw [h3]
          rw [Nat.mul_add_div (by positivity : 0 < 2 ^ i)]
        have hev : (m / 256 * 2 ^ (8 - i)) % 2 = 0 := by
          have : 2 ∣ 2 ^ (8 - i) := dvd_pow_self 2 (by omega)
          exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right this _)
        rw [hdiv] at hb; omega
    rw [hlow]
    have hhi : ((Finset.range (8 * k)).filter (fun i => ((m / 256) / 2 ^ i) % 2 = 1)).card =
        (((Finset.range (8 * (k + 1))).filter (fun i => (m / 2 ^ i) % 2 = 1)) \ ((Finset.range 8).filter (fun i => (m / 2 ^ i) % 2 = 1))).card := by
      refine Finset.card_bij (fun i _ => i + 8) ?_ ?_ ?_
      · intro i hi; simp only [mem_filter, mem_range, mem_sdiff] at hi ⊢
        have hdiv : m / 2 ^ (i + 8) = (m / 256) / 2 ^ i := by rw [pow_add, mul_comm, ← Nat.div_div_eq_div_mul]; norm_num
        exact ⟨⟨by omega, by rw [hdiv]; exact hi.2⟩, fun h => by omega⟩
      · intro i1 _ i2 _ h; omega
      · intro y hy; simp only [mem_sdiff, mem_filter, mem_range] at hy
        have hy8 : 8 ≤ y := by by_contra!; exact hy.2 ⟨this, hy.1.2⟩
        have hdiv : (m / 256) / 2 ^ (y - 8) = m / 2 ^ y := by
          rw [Nat.div_div_eq_div_mul, show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_add, show 8 + (y - 8) = y by omega]
        exact ⟨y - 8, mem_filter.mpr ⟨mem_range.mpr (by omega), by rw [hdiv]; exact hy.1.2⟩, by omega⟩
    rw [hhi, Finset.card_sdiff_of_subset]
    · have hle : ((Finset.range 8).filter (fun i => (m / 2 ^ i) % 2 = 1)).card ≤ ((Finset.range (8 * (k + 1))).filter (fun i => (m / 2 ^ i) % 2 = 1)).card :=
        Finset.card_le_card (fun x hx => by simp only [mem_filter, mem_range] at hx ⊢; exact ⟨by omega, hx.2⟩)
      omega
    · intro x hx; simp only [mem_filter, mem_range] at hx ⊢; exact ⟨by omega, hx.2⟩

private lemma popBits_add_carry : ∀ k a b c, a < 2 ^ k → b < 2 ^ k → c ≤ 1 →
    (∑ i ∈ Finset.range (k + 1), ((a + b + c) / 2 ^ i) % 2) ≤
      (∑ i ∈ Finset.range k, (a / 2 ^ i) % 2) + (∑ i ∈ Finset.range k, (b / 2 ^ i) % 2) + c ∧
    (∀ r < k, (a / 2 ^ r) % 2 = 1 → (b / 2 ^ r) % 2 = 1 →
      (∑ i ∈ Finset.range (k + 1), ((a + b + c) / 2 ^ i) % 2) <
        (∑ i ∈ Finset.range k, (a / 2 ^ i) % 2) + (∑ i ∈ Finset.range k, (b / 2 ^ i) % 2) + c) := by
  intro k; induction k with
  | zero =>
    intro a b c ha hb hc
    have ha0 : a = 0 := by simp at ha; omega
    have hb0 : b = 0 := by simp at hb; omega
    subst ha0; subst hb0; simp; omega
  | succ k ih =>
    intro a b c ha hb hc
    set c' := (a % 2 + b % 2 + c) / 2
    have hc' : c' ≤ 1 := by omega
    have ha2 : a / 2 < 2 ^ k := by rw [pow_succ'] at ha; omega
    have hb2 : b / 2 < 2 ^ k := by rw [pow_succ'] at hb; omega
    have hdiv2 : (a + b + c) / 2 = a / 2 + b / 2 + c' := by omega
    have hmod2 : (a + b + c) % 2 + 2 * c' = a % 2 + b % 2 + c := by omega
    have hsplit : ∀ n x, ∑ i ∈ Finset.range (n + 1), (x / 2 ^ i) % 2 =
        x % 2 + ∑ i ∈ Finset.range n, ((x / 2) / 2 ^ i) % 2 := by
      intro n x; rw [Finset.sum_range_succ']; simp only [pow_zero, Nat.div_one, add_comm]
      congr 1; refine Finset.sum_congr rfl fun i _ => by rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [hsplit (k + 1) (a + b + c), hsplit k a, hsplit k b, hdiv2]
    obtain ⟨hle, hlt⟩ := ih (a / 2) (b / 2) c' ha2 hb2 hc'
    refine ⟨by omega, fun r hr har hbr => ?_⟩
    cases r with
    | zero =>
      simp only [pow_zero, Nat.div_one] at har hbr
      have hc'1 : c' = 1 := by omega
      omega
    | succ r' =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul] at har hbr
      have hst := hlt r' (by omega) har hbr; omega

private lemma checkPiClean_of_lt {blk : ℕ} (hblk : blk < 313) :
    (blk < 312 → piBlkPrefix blk + popMask 27 (blockMask210 blk) = piBlkPrefix (blk + 1)) ∧
    (blk ≠ 0 → blockMask210 blk < 2 ^ 210 ∧
      popMask 27 (blockMask210 blk + nonWheelMask210) = popMask 27 (blockMask210 blk) + 162) := by
  have hgo : ∀ k lo, checkPiClean k lo = true → ∀ b, lo ≤ b → b < lo + k →
      (b < 312 → piBlkPrefix b + popMask 27 (blockMask210 b) = piBlkPrefix (b + 1)) ∧
      (b ≠ 0 → blockMask210 b < 2 ^ 210 ∧
        popMask 27 (blockMask210 b + nonWheelMask210) = popMask 27 (blockMask210 b) + 162) := by
    intro k; induction k with
    | zero => intro _ _ _ h1 h2; omega
    | succ m ih =>
      intro lo h b h1 h2; unfold checkPiClean at h; simp only [Bool.and_eq_true] at h
      by_cases heq : b = lo
      · subst heq; constructor
        · intro hlt; have h1' := h.1.1; simp only [beq_iff_eq, show b ≠ 312 by omega, ↓reduceIte] at h1'; exact h1'
        · intro hne; have h2' := h.1.2; simp only [beq_iff_eq, hne, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, pow2_210_eq] at h2'; exact h2'
      · exact ih (lo + 1) h.2 b (by omega) (by omega)
  if h0 : blk < 79 then exact hgo 79 0 checkPiClean_0.down blk (by omega) h0
  else if h1 : blk < 157 then exact hgo 78 79 checkPiClean_1.down blk (by omega) h1
  else if h2 : blk < 235 then exact hgo 78 157 checkPiClean_2.down blk (by omega) h2
  else exact hgo 78 235 checkPiClean_3.down blk (by omega) hblk

private lemma blockMask_spec {blk : ℕ} (hblk : blk < 313) :
    blockMask210 blk < 2 ^ 210 ∧
    ∀ r < 210, ((blockMask210 blk / 2 ^ r) % 2 = 1) ↔ isPrimeTbl (blk * 210 + r) = true := by
  by_cases hb0 : blk = 0
  · subst hb0; refine ⟨blockMask0_lt, fun r hr => ?_⟩
    have h := (List.all_eq_true.mp blockMask0_ok) r (List.mem_range.mpr hr)
    simp only [beq_iff_eq] at h
    simp only [zero_mul, zero_add]
    rw [h]; simp
  · obtain ⟨hlt, hpop⟩ := (checkPiClean_of_lt hblk).2 hb0
    refine ⟨hlt, fun r hr => ?_⟩
    set n := blk * 210 + r
    have hn11 : ¬(n < 11) := by omega
    have hndiv : n / 210 = blk := by omega
    have hnmod : n % 210 = r := by omega
    unfold isPrimeTbl; simp only [hn11, ↓reduceIte, hndiv, hnmod]
    by_cases hdiv : (n % 2 == 0 || n % 3 == 0 || n % 5 == 0 || n % 7 == 0) = true
    · simp only [hdiv, ↓reduceIte, Bool.false_eq_true, iff_false]
      have hrdiv : (r % 2 == 0 || r % 3 == 0 || r % 5 == 0 || r % 7 == 0) = true := by
        have h2 : n % 2 = r % 2 := by omega
        have h3 : n % 3 = r % 3 := by omega
        have h5 : n % 5 = r % 5 := by omega
        have h7 : n % 7 = r % 7 := by omega
        rwa [h2, h3, h5, h7] at hdiv
      have hnw := (List.all_eq_true.mp nonWheelMask210_ok) r (List.mem_range.mpr hr)
      simp only [hrdiv, ↓reduceIte, beq_iff_eq] at hnw
      intro hbit1
      have hcard_eq : ∀ k m, m < 2 ^ k → k ≤ 216 →
          popMask 27 m = ∑ i ∈ Finset.range k, (m / 2 ^ i) % 2 := by
        intro k m hmk hk216
        have hm216 : m < 2 ^ (8 * 27) := lt_of_lt_of_le hmk (Nat.pow_le_pow_right (by norm_num) (by omega))
        rw [popMask_eq 27 m hm216, Finset.card_filter]
        have hite : ∀ i, (if (m / 2 ^ i) % 2 = 1 then 1 else 0) = (m / 2 ^ i) % 2 := by
          intro i; have := Nat.mod_lt (m / 2 ^ i) (by norm_num : 0 < 2); split_ifs <;> omega
        simp only [hite]
        symm; refine Finset.sum_subset (Finset.range_mono (by omega : k ≤ 8 * 27)) ?_
        intro i _ hik; simp only [mem_range] at hik
        have h0 : m / 2 ^ i = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hmk (Nat.pow_le_pow_right (by norm_num) (by omega)))
        simp [h0]
      have hsum_lt : blockMask210 blk + nonWheelMask210 < 2 ^ 211 := by
        have : 2 ^ 211 = 2 ^ 210 + 2 ^ 210 := by rw [pow_succ]; ring
        linarith [hlt, nonWheelMask210_lt]
      have hp1 := hcard_eq 210 (blockMask210 blk) hlt (by omega)
      have hp2 := hcard_eq 210 nonWheelMask210 nonWheelMask210_lt (by omega)
      have hp3 := hcard_eq 211 (blockMask210 blk + nonWheelMask210) hsum_lt (by omega)
      have hst := (popBits_add_carry 210 (blockMask210 blk) nonWheelMask210 0 hlt nonWheelMask210_lt (by omega)).2 r hr hbit1 hnw
      simp only [add_zero] at hst
      change (∑ i ∈ Finset.range 211, ((blockMask210 blk + nonWheelMask210) / 2 ^ i) % 2) < _ at hst
      rw [nonWheelMask210_pop] at hp2
      omega
    · have hdivf := Bool.eq_false_iff.mpr hdiv
      simp only [hdivf, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]

private lemma popMask_mod_eq (m len : ℕ) (hlen : len ≤ 210) :
    popMask 27 (m % 2 ^ len) = ((Finset.range len).filter (fun i => (m / 2 ^ i) % 2 = 1)).card := by
  have hlt : m % 2 ^ len < 2 ^ (8 * 27) :=
    lt_of_lt_of_le (Nat.mod_lt m (by positivity)) (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [popMask_eq 27 (m % 2 ^ len) hlt]
  congr 1; ext i; simp only [mem_filter, mem_range]; constructor
  · rintro ⟨hi, hb⟩
    by_cases hilen : i < len
    · refine ⟨hilen, ?_⟩
      have hdiv : m / 2 ^ i = (m / 2 ^ len) * 2 ^ (len - i) + (m % 2 ^ len) / 2 ^ i := by
        have h1 : 2 ^ len = 2 ^ i * 2 ^ (len - i) := by rw [← pow_add, show i + (len - i) = len by omega]
        have h3 : m = 2 ^ i * (m / 2 ^ len * 2 ^ (len - i)) + m % 2 ^ len :=
          (Nat.div_add_mod m (2 ^ len)).symm.trans (by rw [h1]; ring)
        conv_lhs => rw [h3]
        rw [Nat.mul_add_div (by positivity : 0 < 2 ^ i)]
      have hev : (m / 2 ^ len * 2 ^ (len - i)) % 2 = 0 := by
        have : 2 ∣ 2 ^ (len - i) := dvd_pow_self 2 (by omega)
        exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right this _)
      rw [hdiv]; omega
    · have h0 : (m % 2 ^ len) / 2 ^ i = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt m (by positivity)) (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [h0] at hb; omega
  · rintro ⟨hilen, hb⟩
    refine ⟨by omega, ?_⟩
    have hdiv : m / 2 ^ i = (m / 2 ^ len) * 2 ^ (len - i) + (m % 2 ^ len) / 2 ^ i := by
      have h1 : 2 ^ len = 2 ^ i * 2 ^ (len - i) := by rw [← pow_add, show i + (len - i) = len by omega]
      have h3 : m = 2 ^ i * (m / 2 ^ len * 2 ^ (len - i)) + m % 2 ^ len :=
        (Nat.div_add_mod m (2 ^ len)).symm.trans (by rw [h1]; ring)
      conv_lhs => rw [h3]
      rw [Nat.mul_add_div (by positivity : 0 < 2 ^ i)]
    have hev : (m / 2 ^ len * 2 ^ (len - i)) % 2 = 0 := by
      have : 2 ∣ 2 ^ (len - i) := dvd_pow_self 2 (by omega)
      exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right this _)
    rw [hdiv] at hb; omega

private lemma popMask_blk_eq {blk len : ℕ} (hblk : blk < 313) (hlen : len ≤ 210) :
    popMask 27 (blockMask210 blk % 2 ^ len) = ((Finset.range len).filter (fun k => (blk * 210 + k).Prime)).card := by
  rw [popMask_mod_eq _ len hlen]
  congr 1; ext k; simp only [mem_filter, mem_range]
  refine and_congr_right fun hk => ?_
  rw [(blockMask_spec hblk).2 k (by omega), ← prime_iff_isPrimeTbl (blk * 210 + k) (by omega)]

private lemma primeCounting_add_eq (a len : ℕ) :
    Nat.primeCounting (a + len - 1) - (if a = 0 then 0 else Nat.primeCounting (a - 1)) =
      ((Finset.range len).filter (fun k => (a + k).Prime)).card := by
  have hcard : ∀ m : ℕ, Nat.primeCounting m = ((Finset.range (m + 1)).filter Nat.Prime).card := by
    intro m; rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  cases len with
  | zero =>
    by_cases ha : a = 0 <;> simp [ha]
  | succ k =>
    have h1 : a + (k + 1) - 1 + 1 = a + (k + 1) := by omega
    by_cases ha : a = 0
    · subst ha; simp [hcard]
    · simp only [ha, ↓reduceIte, hcard, h1, show a - 1 + 1 = a by omega]
      have hbij : ((Finset.range (k + 1)).filter (fun j => (a + j).Prime)).card =
          (((Finset.range (a + (k + 1))).filter Nat.Prime) \ ((Finset.range a).filter Nat.Prime)).card := by
        refine Finset.card_bij (fun j _ => a + j) ?_ ?_ ?_
        · intro j hj; simp only [mem_filter, mem_range, mem_sdiff] at hj ⊢
          exact ⟨⟨by omega, hj.2⟩, fun h => by omega⟩
        · intro j1 _ j2 _ h; omega
        · intro y hy; simp only [mem_sdiff, mem_filter, mem_range] at hy
          have hya : a ≤ y := by by_contra!; exact hy.2 ⟨this, hy.1.2⟩
          exact ⟨y - a, mem_filter.mpr ⟨mem_range.mpr (by omega), by rw [Nat.add_sub_cancel' hya]; exact hy.1.2⟩, Nat.add_sub_cancel' hya⟩
      rw [hbij, Finset.card_sdiff_of_subset]
      intro x hx; simp only [mem_filter, mem_range] at hx ⊢; exact ⟨by omega, hx.2⟩

private lemma piBlkPrefix_eq {blk : ℕ} (hblk : blk < 313) :
    piBlkPrefix blk = if blk = 0 then 0 else Nat.primeCounting (blk * 210 - 1) := by
  induction blk with
  | zero => simp [piBlkPrefix_zero]
  | succ b ih =>
    have hs := (checkPiClean_of_lt (by omega : b < 313)).1 (by omega)
    have hmod : blockMask210 b % 2 ^ 210 = blockMask210 b := Nat.mod_eq_of_lt (blockMask_spec (by omega)).1
    rw [← hs, ih (by omega), ← hmod, popMask_blk_eq (by omega) le_rfl]
    have hpc := primeCounting_add_eq (b * 210) 210
    have heq2 : b * 210 + 210 - 1 = (b + 1) * 210 - 1 := by omega
    rw [heq2] at hpc
    by_cases hb : b = 0
    · subst hb; simp only [↓reduceIte, zero_mul, zero_add, tsub_zero, one_ne_zero] at hpc ⊢; omega
    · have hne : b * 210 ≠ 0 := by omega
      simp only [hb, hne, ↓reduceIte, Nat.succ_ne_zero] at hpc ⊢
      have hmono : Nat.primeCounting (b * 210 - 1) ≤ Nat.primeCounting ((b + 1) * 210 - 1) :=
        Nat.monotone_primeCounting (show b * 210 - 1 ≤ (b + 1) * 210 - 1 by omega)
      omega

private lemma piFast_eq {n : ℕ} (hn : n < 65536) : piFast n = Nat.primeCounting n := by
  unfold piFast
  set blk := n / 210; set r := n % 210
  have hblk : blk < 313 := by omega
  have hnr : blk * 210 + (r + 1) - 1 = n := by omega
  rw [piBlkPrefix_eq hblk, popMask_blk_eq hblk (by omega)]
  have hpc := primeCounting_add_eq (blk * 210) (r + 1)
  rw [hnr] at hpc
  by_cases hb : blk = 0
  · simp only [hb, ↓reduceIte, zero_mul, zero_add, tsub_zero] at hpc ⊢; omega
  · have hne : blk * 210 ≠ 0 := by omega
    simp only [hb, hne, ↓reduceIte] at hpc ⊢
    have hmono : Nat.primeCounting (blk * 210 - 1) ≤ Nat.primeCounting n :=
      Nat.monotone_primeCounting (show blk * 210 - 1 ≤ n by omega)
    omega

private def checkH3Chunk (A B : ℕ) : Bool :=
  let pos := 3 * (piFast (B / 3) + piFast (B / 5) + piFast (B / 7) + 2 * piFast (B / 8) +
    piFast (B / 9) + piFast (B / 11) + 2 * piFast (B / 12)) + 2 * piFast (B / 2)
  let neg := 2 * piFast A + 3 * (piFast (A / 4) + piFast (A / 6) + piFast (A / 8) +
    2 * piFast (A / 9) + piFast (A / 10) + piFast (A / 12) + 2 * piFast (A / 13))
  decide (pos ≤ neg)

private def h3Chunks_0 : List (ℕ × ℕ) := [(256, 264), (265, 277), (278, 294), (295, 313), (314, 328), (329, 338), (339, 345), (346, 347), (348, 354), (355, 364), (365, 370), (371, 375), (376, 386), (387, 410), (411, 443), (444, 476), (477, 500), (501, 516), (517, 534), (535, 552), (553, 565), (566, 582), (583, 590), (591, 613), (614, 648), (649, 686), (687, 717), (718, 754), (755, 788)]
private def h3Chunks_1 : List (ℕ × ℕ) := [(789, 814), (815, 851), (852, 875), (876, 908), (909, 947), (948, 992), (993, 1047), (1048, 1114), (1115, 1191), (1192, 1252), (1253, 1305), (1306, 1350), (1351, 1396), (1397, 1464), (1465, 1534), (1535, 1621), (1622, 1713), (1714, 1802), (1803, 1898), (1899, 1990), (1991, 2075), (2076, 2167), (2168, 2258), (2259, 2358), (2359, 2486), (2487, 2614), (2615, 2778), (2779, 2946), (2947, 3092)]
private def h3Chunks_2 : List (ℕ × ℕ) := [(3093, 3227), (3228, 3364), (3365, 3511), (3512, 3687), (3688, 3897), (3898, 4134), (4135, 4382), (4383, 4617), (4618, 4862), (4863, 5096), (5097, 5330), (5331, 5593), (5594, 5872), (5873, 6183), (6184, 6563), (6564, 6937), (6938, 7322), (7323, 7710), (7711, 8096), (8097, 8503), (8504, 8920), (8921, 9440), (9441, 9985), (9986, 10571), (10572, 11198), (11199, 11793), (11794, 12416), (12417, 13088), (13089, 13811)]
private def h3Chunks_3 : List (ℕ × ℕ) := [(13812, 14582), (14583, 15453), (15454, 16372), (16373, 17363), (17364, 18371), (18372, 19335), (19336, 20421), (20422, 21560), (21561, 22811), (22812, 24203), (24204, 25671), (25672, 27203), (27204, 28813), (28814, 30467), (30468, 32167), (32168, 33964), (33965, 35980), (35981, 38138), (38139, 40434), (40435, 42961), (42962, 45481), (45482, 48096), (48097, 50845), (50846, 53836), (53837, 57092), (57093, 60611), (60612, 64420), (64421, 65535)]
private def h3Chunks : List (ℕ × ℕ) := h3Chunks_0 ++ h3Chunks_1 ++ h3Chunks_2 ++ h3Chunks_3

private def checkChunksCover (cur : ℕ) : List (ℕ × ℕ) → Bool
  | [] => cur == 65536
  | (a, b) :: rest => (a == cur) && decide (a ≤ b) && checkChunksCover (b + 1) rest

private lemma h3Chunks_cover : checkChunksCover 256 h3Chunks = true := by decide
set_option maxHeartbeats 1600000 in
private def h3Chunks_ok_0 : PLift (h3Chunks_0.all (fun p => checkH3Chunk p.1 p.2) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private def h3Chunks_ok_1 : PLift (h3Chunks_1.all (fun p => checkH3Chunk p.1 p.2) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private def h3Chunks_ok_2 : PLift (h3Chunks_2.all (fun p => checkH3Chunk p.1 p.2) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private def h3Chunks_ok_3 : PLift (h3Chunks_3.all (fun p => checkH3Chunk p.1 p.2) = true) := ⟨by decide +kernel⟩
private lemma h3Chunks_ok : h3Chunks.all (fun p => checkH3Chunk p.1 p.2) = true := by
  simp only [h3Chunks, List.all_append, h3Chunks_ok_0.down, h3Chunks_ok_1.down, h3Chunks_ok_2.down, h3Chunks_ok_3.down, Bool.and_self]

private lemma H3_of_chunk {n A B : ℕ} (hA : A ≤ n) (hB : n ≤ B) (hBlt : B < 65536)
    (hchk : checkH3Chunk A B = true) :
    3 * (((Nat.primeCounting (n / 3) : ℤ) - Nat.primeCounting (n / 4)) +
      ((Nat.primeCounting (n / 5) : ℤ) - Nat.primeCounting (n / 6)) +
      ((Nat.primeCounting (n / 7) : ℤ) - Nat.primeCounting (n / 8)) +
      2 * ((Nat.primeCounting (n / 8) : ℤ) - Nat.primeCounting (n / 9)) +
      ((Nat.primeCounting (n / 9) : ℤ) - Nat.primeCounting (n / 10)) +
      ((Nat.primeCounting (n / 11) : ℤ) - Nat.primeCounting (n / 12)) +
      2 * ((Nat.primeCounting (n / 12) : ℤ) - Nat.primeCounting (n / 13))) ≤
    2 * ((Nat.primeCounting n : ℤ) - Nat.primeCounting (n / 2)) := by
  unfold checkH3Chunk at hchk; simp only [decide_eq_true_eq] at hchk
  rw [piFast_eq (by omega), piFast_eq (by omega), piFast_eq (by omega), piFast_eq (by omega),
      piFast_eq (by omega), piFast_eq (by omega), piFast_eq (by omega), piFast_eq (by omega),
      piFast_eq (by omega), piFast_eq (by omega), piFast_eq (by omega), piFast_eq (by omega),
      piFast_eq (by omega), piFast_eq (by omega), piFast_eq (by omega), piFast_eq (by omega)] at hchk
  have hchkZ : (3 * ((Nat.primeCounting (B / 3) : ℤ) + Nat.primeCounting (B / 5) + Nat.primeCounting (B / 7) +
      2 * Nat.primeCounting (B / 8) + Nat.primeCounting (B / 9) + Nat.primeCounting (B / 11) +
      2 * Nat.primeCounting (B / 12)) + 2 * Nat.primeCounting (B / 2)) ≤
      2 * Nat.primeCounting A + 3 * (Nat.primeCounting (A / 4) + Nat.primeCounting (A / 6) + Nat.primeCounting (A / 8) +
      2 * Nat.primeCounting (A / 9) + Nat.primeCounting (A / 10) + Nat.primeCounting (A / 12) + 2 * Nat.primeCounting (A / 13)) := by
    exact_mod_cast hchk
  have hm : ∀ x y, x ≤ y → (Nat.primeCounting x : ℤ) ≤ Nat.primeCounting y :=
    fun x y hxy => Int.ofNat_le.mpr (Nat.monotone_primeCounting hxy)
  have h1 := hm A n hA
  have h2 := hm (n / 2) (B / 2) (Nat.div_le_div_right hB)
  have h3 := hm (n / 3) (B / 3) (Nat.div_le_div_right hB)
  have h4 := hm (A / 4) (n / 4) (Nat.div_le_div_right hA)
  have h5 := hm (n / 5) (B / 5) (Nat.div_le_div_right hB)
  have h6 := hm (A / 6) (n / 6) (Nat.div_le_div_right hA)
  have h7 := hm (n / 7) (B / 7) (Nat.div_le_div_right hB)
  have h8a := hm (A / 8) (n / 8) (Nat.div_le_div_right hA)
  have h8b := hm (n / 8) (B / 8) (Nat.div_le_div_right hB)
  have h9a := hm (A / 9) (n / 9) (Nat.div_le_div_right hA)
  have h9b := hm (n / 9) (B / 9) (Nat.div_le_div_right hB)
  have h10 := hm (A / 10) (n / 10) (Nat.div_le_div_right hA)
  have h11 := hm (n / 11) (B / 11) (Nat.div_le_div_right hB)
  have h12a := hm (A / 12) (n / 12) (Nat.div_le_div_right hA)
  have h12b := hm (n / 12) (B / 12) (Nat.div_le_div_right hB)
  have h13 := hm (A / 13) (n / 13) (Nat.div_le_div_right hA)
  linarith

private lemma H3_finite {n : ℕ} (hlo : 256 ≤ n) (hhi : n < 65536) (_hev : Even n) :
    3 * (((Nat.primeCounting (n / 3) : ℤ) - Nat.primeCounting (n / 4)) +
      ((Nat.primeCounting (n / 5) : ℤ) - Nat.primeCounting (n / 6)) +
      ((Nat.primeCounting (n / 7) : ℤ) - Nat.primeCounting (n / 8)) +
      2 * ((Nat.primeCounting (n / 8) : ℤ) - Nat.primeCounting (n / 9)) +
      ((Nat.primeCounting (n / 9) : ℤ) - Nat.primeCounting (n / 10)) +
      ((Nat.primeCounting (n / 11) : ℤ) - Nat.primeCounting (n / 12)) +
      2 * ((Nat.primeCounting (n / 12) : ℤ) - Nat.primeCounting (n / 13))) ≤
    2 * ((Nat.primeCounting n : ℤ) - Nat.primeCounting (n / 2)) := by
  have hcov : ∀ l cur, checkChunksCover cur l = true → ∀ m, cur ≤ m → m < 65536 →
      ∃ p ∈ l, p.1 ≤ m ∧ m ≤ p.2 ∧ p.2 < 65536 := by
    intro l; induction l with
    | nil => intro cur h m h1 h2; unfold checkChunksCover at h; simp only [beq_iff_eq] at h; omega
    | cons ab rest ih =>
      intro cur h m h1 h2; unfold checkChunksCover at h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      have hbound : ∀ l' c', checkChunksCover c' l' = true → c' ≤ 65536 := by
        intro l'; induction l' with
        | nil => intro c' hc; unfold checkChunksCover at hc; simp only [beq_iff_eq] at hc; omega
        | cons xy rs ihr =>
          intro c' hc; unfold checkChunksCover at hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          have := ihr (xy.2 + 1) hc.2; omega
      by_cases hle : m ≤ ab.2
      · have hlt : ab.2 < 65536 := by have := hbound rest (ab.2 + 1) h.2; omega
        exact ⟨ab, List.mem_cons_self .., by omega, hle, hlt⟩
      · obtain ⟨p, hmem, hp1, hp2, hp3⟩ := ih (ab.2 + 1) h.2 m (by omega) h2
        exact ⟨p, List.mem_cons_of_mem _ hmem, hp1, hp2, hp3⟩
  obtain ⟨p, hmem, hA, hB, hBlt⟩ := hcov h3Chunks 256 h3Chunks_cover n hlo hhi
  exact H3_of_chunk hA hB hBlt ((List.all_eq_true.mp h3Chunks_ok) p hmem)

/-! ## Section 3: Verified 32-interval `log` bounds and `ψ(x)` base case on `[0, 65536)` -/

private lemma log_one_add_bounds {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ Real.log (1 + u) ∧ Real.log (1 + u) ≤ u - u ^ 2 / 2 + u ^ 3 / 3 := by
  constructor
  · have hmono : MonotoneOn (fun t : ℝ => Real.log (1 + t) - (t - t ^ 2 / 2)) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · refine ContinuousOn.sub ?_ (by fun_prop)
        exact ContinuousOn.log (by fun_prop) (fun t ht => by linarith [Set.mem_Ici.mp ht])
      · intro t ht; rw [interior_Ici] at ht; have ht0 : 0 < t := ht
        exact (((hasDerivAt_id t).const_add 1 |>.log (by dsimp; linarith)).sub
          ((hasDerivAt_id t).sub (((hasDerivAt_pow 2 t).div_const 2)))).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Ici] at ht; have ht0 : 0 < t := ht
        have hd := (((hasDerivAt_id t).const_add 1).log (by dsimp; linarith)).sub
          ((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2))
        change HasDerivAt (fun s : ℝ => Real.log (1 + s) - (s - s ^ 2 / 2)) _ t at hd
        rw [hd.deriv]; dsimp only [id]; push_cast
        have hpos : 0 < 1 + t := by linarith
        have : 1 / (1 + t) - (1 - 2 * t ^ (2 - 1) / 2) = t ^ 2 / (1 + t) := by field_simp; ring
        rw [this]; positivity
    have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
    simp only [add_zero, Real.log_one, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero] at this
    linarith
  · have hmono : MonotoneOn (fun t : ℝ => (t - t ^ 2 / 2 + t ^ 3 / 3) - Real.log (1 + t)) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · refine ContinuousOn.sub (by fun_prop) ?_
        exact ContinuousOn.log (by fun_prop) (fun t ht => by linarith [Set.mem_Ici.mp ht])
      · intro t ht; rw [interior_Ici] at ht; have ht0 : 0 < t := ht
        exact ((((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 3 t).div_const 3)).sub
          (((hasDerivAt_id t).const_add 1).log (by dsimp; linarith))).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Ici] at ht; have ht0 : 0 < t := ht
        have hd := (((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 3 t).div_const 3)).sub (((hasDerivAt_id t).const_add 1).log (by dsimp; linarith))
        change HasDerivAt (fun s : ℝ => s - s ^ 2 / 2 + s ^ 3 / 3 - Real.log (1 + s)) _ t at hd
        rw [hd.deriv]; dsimp only [id]; push_cast
        have hpos : 0 < 1 + t := by linarith
        have : (1 - 2 * t ^ (2 - 1) / 2 + 3 * t ^ (3 - 1) / 3) - 1 / (1 + t) = t ^ 3 / (1 + t) := by field_simp; ring
        rw [this]; positivity
    have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
    simp only [add_zero, Real.log_one, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
      zero_div, sub_zero, add_zero] at this
    linarith

private lemma log_ratio_bounds {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 3) :
    2 * v + 2 * v ^ 3 / 3 ≤ Real.log ((1 + v) / (1 - v)) ∧
      Real.log ((1 + v) / (1 - v)) ≤ 2 * v + 2 * v ^ 3 / 3 + v ^ 5 := by
  have hlog : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 3 → Real.log ((1 + t) / (1 - t)) = Real.log (1 + t) - Real.log (1 - t) := by
    intro t ht0 ht1; exact Real.log_div (by linarith) (by linarith)
  constructor
  · have hmono : MonotoneOn (fun t : ℝ => Real.log (1 + t) - Real.log (1 - t) - (2 * t + 2 * t ^ 3 / 3)) (Set.Icc 0 (1 / 3)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3))
      · refine ContinuousOn.sub (ContinuousOn.sub ?_ ?_) (by fun_prop)
        · exact ContinuousOn.log (by fun_prop) (fun t ht => by linarith [ht.1])
        · exact ContinuousOn.log (by fun_prop) (fun t ht => by linarith [ht.2])
      · intro t ht; rw [interior_Icc] at ht
        have hd1 := ((hasDerivAt_id t).const_add 1).log (by dsimp; linarith [ht.1])
        have hd2 := ((hasDerivAt_id t).const_sub 1).log (by dsimp; linarith [ht.2])
        have hd3 := ((hasDerivAt_id t).const_mul 2).add (((hasDerivAt_pow 3 t).const_mul 2).div_const 3)
        exact ((hd1.sub hd2).sub hd3).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht
        have hd1 := ((hasDerivAt_id t).const_add 1).log (by dsimp; linarith [ht.1])
        have hd2 := ((hasDerivAt_id t).const_sub 1).log (by dsimp; linarith [ht.2])
        have hd3 := ((hasDerivAt_id t).const_mul 2).add (((hasDerivAt_pow 3 t).const_mul 2).div_const 3)
        have hd := (hd1.sub hd2).sub hd3
        change HasDerivAt (fun s : ℝ => Real.log (1 + s) - Real.log (1 - s) - (2 * s + 2 * s ^ 3 / 3)) _ t at hd
        rw [hd.deriv]; dsimp only [id]; push_cast
        have hp1 : 0 < 1 + t := by linarith [ht.1]
        have hp2 : 0 < 1 - t := by linarith [ht.2]
        have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        have : 1 / (1 + t) - (-1) / (1 - t) - (2 * 1 + 2 * (3 * t ^ (3 - 1)) / 3) = 2 * t ^ 4 / (1 - t ^ 2) := by
          field_simp; ring
        rw [this]; positivity
    have := hmono ⟨le_rfl, by norm_num⟩ ⟨hv0, hv1⟩ hv0
    rw [hlog v hv0 hv1]; simp at this; linarith
  · have hmono : MonotoneOn (fun t : ℝ => (2 * t + 2 * t ^ 3 / 3 + t ^ 5) - (Real.log (1 + t) - Real.log (1 - t))) (Set.Icc 0 (1 / 3)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3))
      · refine ContinuousOn.sub (by fun_prop) (ContinuousOn.sub ?_ ?_)
        · exact ContinuousOn.log (by fun_prop) (fun t ht => by linarith [ht.1])
        · exact ContinuousOn.log (by fun_prop) (fun t ht => by linarith [ht.2])
      · intro t ht; rw [interior_Icc] at ht
        have hd1 := ((hasDerivAt_id t).const_add 1).log (by dsimp; linarith [ht.1])
        have hd2 := ((hasDerivAt_id t).const_sub 1).log (by dsimp; linarith [ht.2])
        have hd3 := (((hasDerivAt_id t).const_mul 2).add (((hasDerivAt_pow 3 t).const_mul 2).div_const 3)).add (hasDerivAt_pow 5 t)
        exact (hd3.sub (hd1.sub hd2)).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht
        have hd1 := ((hasDerivAt_id t).const_add 1).log (by dsimp; linarith [ht.1])
        have hd2 := ((hasDerivAt_id t).const_sub 1).log (by dsimp; linarith [ht.2])
        have hd3 := (((hasDerivAt_id t).const_mul 2).add (((hasDerivAt_pow 3 t).const_mul 2).div_const 3)).add (hasDerivAt_pow 5 t)
        have hd := hd3.sub (hd1.sub hd2)
        change HasDerivAt (fun s : ℝ => 2 * s + 2 * s ^ 3 / 3 + s ^ 5 - (Real.log (1 + s) - Real.log (1 - s))) _ t at hd
        rw [hd.deriv]; dsimp only [id]; push_cast
        have hp1 : 0 < 1 + t := by linarith [ht.1]
        have hp2 : 0 < 1 - t := by linarith [ht.2]
        have h1 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        have h2 : 0 ≤ 3 - 5 * t ^ 2 := by nlinarith [ht.1, ht.2]
        have : (2 * 1 + 2 * (3 * t ^ (3 - 1)) / 3 + 5 * t ^ (5 - 1)) - (1 / (1 + t) - (-1) / (1 - t)) =
            t ^ 4 * (3 - 5 * t ^ 2) / (1 - t ^ 2) := by field_simp; ring
        rw [this]; positivity
    have := hmono ⟨le_rfl, by norm_num⟩ ⟨hv0, hv1⟩ hv0
    rw [hlog v hv0 hv1]; simp at this; linarith

private def logkLo : ℕ → ℕ
  | 32 => 0
  | 33 => 30771
  | 34 => 60624
  | 35 => 89612
  | 36 => 117783
  | 37 => 145182
  | 38 => 171850
  | 39 => 197825
  | 40 => 223143
  | 41 => 247836
  | 42 => 271933
  | 43 => 295464
  | 44 => 318453
  | 45 => 340926
  | 46 => 362905
  | 47 => 384411
  | 48 => 405465
  | 49 => 426084
  | 50 => 446287
  | 51 => 466089
  | 52 => 485507
  | 53 => 504556
  | 54 => 523248
  | 55 => 541597
  | 56 => 559615
  | 57 => 577315
  | 58 => 594707
  | 59 => 611801
  | 60 => 628608
  | 61 => 645137
  | 62 => 661398
  | 63 => 677398
  | _ => 0

private def logkHi : ℕ → ℕ
  | 32 => 0
  | 33 => 30772
  | 34 => 60625
  | 35 => 89613
  | 36 => 117784
  | 37 => 145183
  | 38 => 171851
  | 39 => 197826
  | 40 => 223144
  | 41 => 247837
  | 42 => 271934
  | 43 => 295465
  | 44 => 318454
  | 45 => 340927
  | 46 => 362906
  | 47 => 384412
  | 48 => 405466
  | 49 => 426085
  | 50 => 446288
  | 51 => 466090
  | 52 => 485508
  | 53 => 504557
  | 54 => 523249
  | 55 => 541598
  | 56 => 559616
  | 57 => 577316
  | 58 => 594708
  | 59 => 611802
  | 60 => 628609
  | 61 => 645138
  | 62 => 661399
  | 63 => 677399
  | _ => 0

private lemma logk_bounds {k : ℕ} (hk1 : 32 ≤ k) (hk2 : k < 64) :
    (logkLo k : ℝ) / 1000000 ≤ Real.log ((k : ℝ) / 32) ∧
      Real.log ((k : ℝ) / 32) ≤ (logkHi k : ℝ) / 1000000 := by
  have hstep : ∀ j : ℕ, 32 ≤ j →
      (2 : ℝ) / (2 * j + 1) + 2 / (3 * (2 * j + 1 : ℝ) ^ 3) ≤ Real.log (((j + 1 : ℕ) : ℝ) / j) ∧
      Real.log (((j + 1 : ℕ) : ℝ) / j) ≤ 2 / (2 * j + 1) + 2 / (3 * (2 * j + 1 : ℝ) ^ 3) + 1 / (2 * j + 1 : ℝ) ^ 5 := by
    intro j hj
    set v : ℝ := 1 / (2 * (j : ℝ) + 1)
    have hv0 : 0 ≤ v := by positivity
    have hv1 : v ≤ 1 / 3 := by dsimp [v]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [show (32 : ℝ) ≤ j by exact_mod_cast hj]
    have hrat : (1 + v) / (1 - v) = ((j + 1 : ℕ) : ℝ) / j := by
      dsimp [v]; push_cast
      have : (j : ℝ) ≠ 0 := by positivity
      have : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    have hb := log_ratio_bounds hv0 hv1; rw [hrat] at hb
    have h1 : 2 * v + 2 * v ^ 3 / 3 = 2 / (2 * j + 1) + 2 / (3 * (2 * j + 1 : ℝ) ^ 3) := by
      dsimp [v]; have : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    have h2 : v ^ 5 = 1 / (2 * j + 1 : ℝ) ^ 5 := by
      dsimp [v]; have : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [h1, h2] at hb; exact hb
  -- Sum from 32 to k using exact rational cumulative sums:
  have hsum : ∀ m : ℕ, m < 32 →
      (∑ j ∈ Ico 32 (32 + m), ((2 : ℝ) / (2 * j + 1) + 2 / (3 * (2 * j + 1 : ℝ) ^ 3))) ≤ Real.log (((32 + m : ℕ) : ℝ) / 32) ∧
      Real.log (((32 + m : ℕ) : ℝ) / 32) ≤ ∑ j ∈ Ico 32 (32 + m), ((2 : ℝ) / (2 * j + 1) + 2 / (3 * (2 * j + 1 : ℝ) ^ 3) + 1 / (2 * j + 1 : ℝ) ^ 5) := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      obtain ⟨hl, hu⟩ := ih (by omega)
      obtain ⟨hsl, hsu⟩ := hstep (32 + m) (by omega)
      have hlogadd : Real.log (((32 + (m + 1) : ℕ) : ℝ) / 32) =
          Real.log (((32 + m : ℕ) : ℝ) / 32) + Real.log (((32 + m + 1 : ℕ) : ℝ) / (32 + m : ℕ)) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1; push_cast
        have : (32 : ℝ) + m ≠ 0 := by positivity
        field_simp; ring
      have heq_m : 32 + (m + 1) = (32 + m) + 1 := by omega
      rw [heq_m, Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega), ← heq_m, hlogadd]
      exact ⟨by linarith, by linarith⟩
  have hmk : 32 + (k - 32) = k := by omega
  obtain ⟨hl, hu⟩ := hsum (k - 32) (by omega)
  rw [hmk] at hl hu
  -- Compare via pure ℕ 10^-11 integer bounds (instant, zero ℚ GCD!):
  let stepLo11 : ℕ → ℕ := fun j => (2 * 100000000000) / (2 * j + 1) + (2 * 100000000000) / (3 * (2 * j + 1) ^ 3)
  let stepHi11 : ℕ → ℕ := fun j => (2 * 100000000000 + (2 * j + 1) - 1) / (2 * j + 1) +
    (2 * 100000000000 + 3 * (2 * j + 1) ^ 3 - 1) / (3 * (2 * j + 1) ^ 3) +
    (100000000000 + (2 * j + 1) ^ 5 - 1) / ((2 * j + 1) ^ 5)
  have hq : (List.range 32).all (fun m =>
      decide (logkLo (32 + m) * 100000 ≤ ((List.range m).map (fun i => stepLo11 (32 + i))).sum ∧
      ((List.range m).map (fun i => stepHi11 (32 + i))).sum ≤ logkHi (32 + m) * 100000)) = true := by decide +kernel
  have hqk := decide_eq_true_eq.mp ((List.all_eq_true.mp hq) (k - 32) (List.mem_range.mpr (by omega)))
  have hlist_eq : ∀ (f : ℕ → ℕ) (m : ℕ), ((List.range m).map (fun i => f (32 + i))).sum = ∑ j ∈ Ico 32 (32 + m), f j := by
    intro f m; induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton, List.sum_singleton,
        show 32 + (m + 1) = (32 + m) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
  rw [hlist_eq stepLo11, hlist_eq stepHi11, hmk] at hqk
  have hnat_div_le : ∀ a d : ℕ, 0 < d → ((a / d : ℕ) : ℝ) ≤ (a : ℝ) / (d : ℝ) := by
    intro a d hd; rw [le_div_iff₀ (by exact_mod_cast hd)]; exact_mod_cast Nat.div_mul_le_self a d
  have hnat_le_ceil : ∀ a d : ℕ, 0 < d → (a : ℝ) / (d : ℝ) ≤ (((a + d - 1) / d : ℕ) : ℝ) := by
    intro a d hd; rw [div_le_iff₀ (by exact_mod_cast hd)]
    have h1 : a ≤ ((a + d - 1) / d) * d := by
      have hmod := Nat.div_add_mod (a + d - 1) d; have hlt := Nat.mod_lt (a + d - 1) hd; rw [mul_comm]; omega
    exact_mod_cast h1
  have h1 : (logkLo k : ℝ) / 1000000 ≤ ∑ j ∈ Ico 32 k, ((2 : ℝ) / (2 * j + 1) + 2 / (3 * (2 * j + 1 : ℝ) ^ 3)) := by
    have hsum_le : ((∑ j ∈ Ico 32 k, stepLo11 j : ℕ) : ℝ) / 100000000000 ≤
        ∑ j ∈ Ico 32 k, ((2 : ℝ) / (2 * j + 1) + 2 / (3 * (2 * j + 1 : ℝ) ^ 3)) := by
      rw [Nat.cast_sum, Finset.sum_div]; refine Finset.sum_le_sum fun j _ => ?_
      dsimp [stepLo11]; rw [Nat.cast_add, add_div]
      have ha := div_le_div_of_nonneg_right (hnat_div_le (2 * 100000000000) (2 * j + 1) (by omega)) (by norm_num : (0 : ℝ) ≤ 100000000000)
      have hb := div_le_div_of_nonneg_right (hnat_div_le (2 * 100000000000) (3 * (2 * j + 1) ^ 3) (by positivity)) (by norm_num : (0 : ℝ) ≤ 100000000000)
      push_cast at ha hb
      have ha' : (2 * 100000000000 : ℝ) / (2 * (j : ℝ) + 1) / 100000000000 = 2 / (2 * (j : ℝ) + 1) := by ring
      have hb' : (2 * 100000000000 : ℝ) / (3 * (2 * (j : ℝ) + 1) ^ 3) / 100000000000 = 2 / (3 * (2 * (j : ℝ) + 1) ^ 3) := by ring
      linarith
    have hqk1 : (logkLo k : ℝ) * 100000 ≤ ((∑ j ∈ Ico 32 k, stepLo11 j : ℕ) : ℝ) := by exact_mod_cast hqk.1
    linarith
  have h2 : ∑ j ∈ Ico 32 k, ((2 : ℝ) / (2 * j + 1) + 2 / (3 * (2 * j + 1 : ℝ) ^ 3) + 1 / (2 * j + 1 : ℝ) ^ 5) ≤ (logkHi k : ℝ) / 1000000 := by
    have hsum_ge : ∑ j ∈ Ico 32 k, ((2 : ℝ) / (2 * j + 1) + 2 / (3 * (2 * j + 1 : ℝ) ^ 3) + 1 / (2 * j + 1 : ℝ) ^ 5) ≤
        ((∑ j ∈ Ico 32 k, stepHi11 j : ℕ) : ℝ) / 100000000000 := by
      rw [Nat.cast_sum, Finset.sum_div]; refine Finset.sum_le_sum fun j _ => ?_
      dsimp [stepHi11]; rw [Nat.cast_add, Nat.cast_add, add_div, add_div]
      have ha := div_le_div_of_nonneg_right (hnat_le_ceil 200000000000 (2 * j + 1) (by omega)) (by norm_num : (0 : ℝ) ≤ 100000000000)
      have hb := div_le_div_of_nonneg_right (hnat_le_ceil 200000000000 (3 * (2 * j + 1) ^ 3) (by positivity)) (by norm_num : (0 : ℝ) ≤ 100000000000)
      have hc := div_le_div_of_nonneg_right (hnat_le_ceil 100000000000 ((2 * j + 1) ^ 5) (by positivity)) (by norm_num : (0 : ℝ) ≤ 100000000000)
      have heq1 : 200000000000 + (2 * j + 1) - 1 = 200000000000 + 2 * j := by omega
      rw [heq1] at ha
      push_cast at ha hb hc
      have ha' : (200000000000 : ℝ) / (2 * (j : ℝ) + 1) / 100000000000 = 2 / (2 * (j : ℝ) + 1) := by ring
      have hb' : (200000000000 : ℝ) / (3 * (2 * (j : ℝ) + 1) ^ 3) / 100000000000 = 2 / (3 * (2 * (j : ℝ) + 1) ^ 3) := by ring
      have hc' : (100000000000 : ℝ) / (2 * (j : ℝ) + 1) ^ 5 / 100000000000 = 1 / (2 * (j : ℝ) + 1) ^ 5 := by ring
      linarith
    have hqk2 : ((∑ j ∈ Ico 32 k, stepHi11 j : ℕ) : ℝ) ≤ (logkHi k : ℝ) * 100000 := by exact_mod_cast hqk.2
    linarith
  exact ⟨h1.trans hl, hu.trans h2⟩

private def natLog2 (p : ℕ) : ℕ :=
  if p < 2 then 0 else if p < 4 then 1 else if p < 8 then 2 else if p < 16 then 3
  else if p < 32 then 4 else if p < 64 then 5 else if p < 128 then 6 else if p < 256 then 7
  else if p < 512 then 8 else if p < 1024 then 9 else if p < 2048 then 10 else if p < 4096 then 11
  else if p < 8192 then 12 else if p < 16384 then 13 else if p < 32768 then 14 else 15

private lemma natLog2_spec {p : ℕ} (hp2 : 2 ≤ p) (hplt : p < 65536) :
    2 ^ natLog2 p ≤ p ∧ p < 2 ^ (natLog2 p + 1) := by
  unfold natLog2
  have h0 : ¬(p < 2) := by omega
  simp only [h0, ↓reduceIte]
  by_cases h1 : p < 4
  · simp only [h1, ↓reduceIte]; omega
  simp only [h1, ↓reduceIte]
  by_cases h2 : p < 8
  · simp only [h2, ↓reduceIte]; omega
  simp only [h2, ↓reduceIte]
  by_cases h3 : p < 16
  · simp only [h3, ↓reduceIte]; omega
  simp only [h3, ↓reduceIte]
  by_cases h4 : p < 32
  · simp only [h4, ↓reduceIte]; omega
  simp only [h4, ↓reduceIte]
  by_cases h5 : p < 64
  · simp only [h5, ↓reduceIte]; omega
  simp only [h5, ↓reduceIte]
  by_cases h6 : p < 128
  · simp only [h6, ↓reduceIte]; omega
  simp only [h6, ↓reduceIte]
  by_cases h7 : p < 256
  · simp only [h7, ↓reduceIte]; omega
  simp only [h7, ↓reduceIte]
  by_cases h8 : p < 512
  · simp only [h8, ↓reduceIte]; omega
  simp only [h8, ↓reduceIte]
  by_cases h9 : p < 1024
  · simp only [h9, ↓reduceIte]; omega
  simp only [h9, ↓reduceIte]
  by_cases h10 : p < 2048
  · simp only [h10, ↓reduceIte]; omega
  simp only [h10, ↓reduceIte]
  by_cases h11 : p < 4096
  · simp only [h11, ↓reduceIte]; omega
  simp only [h11, ↓reduceIte]
  by_cases h12 : p < 8192
  · simp only [h12, ↓reduceIte]; omega
  simp only [h12, ↓reduceIte]
  by_cases h13 : p < 16384
  · simp only [h13, ↓reduceIte]; omega
  simp only [h13, ↓reduceIte]
  by_cases h14 : p < 32768
  · simp only [h14, ↓reduceIte]; omega
  simp only [h14, ↓reduceIte]
  omega

private def logLo (p : ℕ) : ℕ :=
  let e := natLog2 p
  let pow2 := 2 ^ e
  let k := (32 * p) / pow2
  let num := 32 * p - k * pow2
  let den := k * pow2
  let loU := (1000000 * num * (2 * den - num)) / (2 * den * den)
  e * 693147 + logkLo k + loU

private def logHi (p : ℕ) : ℕ :=
  let e := natLog2 p
  let pow2 := 2 ^ e
  let k := (32 * p) / pow2
  let num := 32 * p - k * pow2
  let den := k * pow2
  let hiUNum := 1000000 * (num * (6 * den * den - 3 * den * num) + 2 * num * num * num)
  let hiUDen := 6 * den * den * den
  let hiU := (hiUNum + hiUDen - 1) / hiUDen
  e * 693148 + logkHi k + hiU

private lemma logLo_le_log_le_logHi {p : ℕ} (hp2 : 2 ≤ p) (hplt : p < 65536) :
    (logLo p : ℝ) / 1000000 ≤ Real.log p ∧ Real.log p ≤ (logHi p : ℝ) / 1000000 := by
  obtain ⟨hpow_le, hpow_lt⟩ := natLog2_spec hp2 hplt
  set e := natLog2 p; set pow2 := 2 ^ e
  have hpow_pos : 0 < pow2 := Nat.pos_of_ne_zero (by positivity)
  set k := (32 * p) / pow2
  have hk1 : 32 ≤ k := (Nat.le_div_iff_mul_le hpow_pos).2 (by omega)
  have hpow_lt' : p < 2 * pow2 := by simpa [pow2, pow_succ'] using hpow_lt
  have hk2 : k < 64 := (Nat.div_lt_iff_lt_mul hpow_pos).2 (by omega)
  set num := 32 * p - k * pow2; set den := k * pow2
  have hden_pos : 0 < den := Nat.mul_pos (by omega) hpow_pos
  have hle_32p : k * pow2 ≤ 32 * p := Nat.div_mul_le_self (32 * p) pow2
  have hnum_lt : num < pow2 := by
    have hmod := Nat.mod_lt (32 * p) hpow_pos
    have hdm := Nat.div_add_mod (32 * p) pow2
    have hmul : k * pow2 = pow2 * k := mul_comm k pow2
    dsimp only [num, k] at hmul ⊢; omega
  have hnum_le_den : num ≤ den := by dsimp [den]; nlinarith
  set u : ℝ := (num : ℝ) / (den : ℝ)
  have hu0 : 0 ≤ u := by positivity
  have hp_eq : (p : ℝ) = (2 : ℝ) ^ e * ((k : ℝ) / 32) * (1 + u) := by
    dsimp [u, num, den, pow2]
    have h1 : (num : ℝ) = 32 * (p : ℝ) - (k : ℝ) * (2 : ℝ) ^ e := by
      have : num + k * pow2 = 32 * p := Nat.sub_add_cancel hle_32p
      have hR : (num : ℝ) + (k : ℝ) * (pow2 : ℝ) = 32 * (p : ℝ) := by exact_mod_cast this
      have hpowR : (pow2 : ℝ) = (2 : ℝ) ^ e := by simp [pow2]
      rw [hpowR] at hR; linarith
    have hdenR : (den : ℝ) = (k : ℝ) * (2 : ℝ) ^ e := by simp [den, pow2]
    have hkne : (k : ℝ) ≠ 0 := by positivity
    have h2ne : (2 : ℝ) ^ e ≠ 0 := by positivity
    rw [h1, hdenR]; field_simp; ring
  have hlogp : Real.log (p : ℝ) = (e : ℝ) * Real.log 2 + Real.log ((k : ℝ) / 32) + Real.log (1 + u) := by
    rw [hp_eq, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hlog2_lo : (693147 : ℝ) / 1000000 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 ≤ (693148 : ℝ) / 1000000 := by linarith [Real.log_two_lt_d9]
  obtain ⟨hkl, hku⟩ := logk_bounds hk1 hk2
  obtain ⟨hul, huu⟩ := log_one_add_bounds hu0
  have hloU : ((1000000 * num * (2 * den - num) / (2 * den * den) : ℕ) : ℝ) / 1000000 ≤ u - u ^ 2 / 2 := by
    have hdiv : ((1000000 * num * (2 * den - num) / (2 * den * den) : ℕ) : ℝ) ≤
        (1000000 * (num : ℝ) * (2 * (den : ℝ) - (num : ℝ))) / (2 * (den : ℝ) * (den : ℝ)) := by
      have hnat : (1000000 * num * (2 * den - num) / (2 * den * den)) * (2 * den * den) ≤ 1000000 * num * (2 * den - num) :=
        Nat.div_mul_le_self _ _
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (den : ℝ) * (den : ℝ))]
      have hsub : ((2 * den - num : ℕ) : ℝ) = 2 * (den : ℝ) - (num : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← hsub]; exact_mod_cast hnat
    have hsub : u - u ^ 2 / 2 = ((1000000 * (num : ℝ) * (2 * (den : ℝ) - (num : ℝ))) / (2 * (den : ℝ) * (den : ℝ))) / 1000000 := by
      dsimp [u]
      have : (den : ℝ) ≠ 0 := by positivity
      field_simp
    rw [hsub]; exact div_le_div_of_nonneg_right hdiv (by norm_num)
  have hhiU : u - u ^ 2 / 2 + u ^ 3 / 3 ≤
      (((1000000 * (num * (6 * den * den - 3 * den * num) + 2 * num * num * num) + 6 * den * den * den - 1) / (6 * den * den * den) : ℕ) : ℝ) / 1000000 := by
    set A := 1000000 * (num * (6 * den * den - 3 * den * num) + 2 * num * num * num)
    set D := 6 * den * den * den
    have hDpos : 0 < D := by dsimp [D]; positivity
    have hceil : A ≤ ((A + D - 1) / D) * D := by
      have hmod := Nat.div_add_mod (A + D - 1) D
      have hlt := Nat.mod_lt (A + D - 1) hDpos
      rw [mul_comm]; omega
    have hceilR : (A : ℝ) / (D : ℝ) ≤ (((A + D - 1) / D : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by exact_mod_cast hDpos)]; exact_mod_cast hceil
    have hsub : 3 * den * num ≤ 6 * den * den := by nlinarith
    have hAR : (A : ℝ) = 1000000 * ((num : ℝ) * (6 * (den : ℝ) * (den : ℝ) - 3 * (den : ℝ) * (num : ℝ)) + 2 * (num : ℝ) * (num : ℝ) * (num : ℝ)) := by
      dsimp [A]; rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hsub]; push_cast; ring
    have hDR : (D : ℝ) = 6 * (den : ℝ) * (den : ℝ) * (den : ℝ) := by simp [D]
    have halg : u - u ^ 2 / 2 + u ^ 3 / 3 = ((A : ℝ) / (D : ℝ)) / 1000000 := by
      rw [hAR, hDR]; dsimp [u]
      have : (den : ℝ) ≠ 0 := by positivity
      field_simp; ring
    rw [halg]; exact div_le_div_of_nonneg_right hceilR (by norm_num)
  unfold logLo logHi; dsimp only
  rw [hlogp]
  push_cast
  constructor
  · have h1 : (e : ℝ) * 693147 / 1000000 ≤ (e : ℝ) * Real.log 2 := by nlinarith
    linarith
  · have h1 : (e : ℝ) * Real.log 2 ≤ (e : ℝ) * 693148 / 1000000 := by nlinarith
    linarith

private inductive PpTree : Type
  | empty : PpTree
  | node : ℕ → ℕ → PpTree → PpTree → PpTree

private def PpTree.lookup : PpTree → ℕ → ℕ
  | .empty, _ => 0
  | .node k v l r, m => if m == k then v else if m < k then l.lookup m else r.lookup m

private def PpTree.toList : PpTree → List (ℕ × ℕ)
  | .empty => []
  | .node k v l r => (k, v) :: (l.toList ++ r.toList)

private def ppTree : PpTree := (PpTree.node 6859 19 (PpTree.node 841 29 (PpTree.node 125 5 (PpTree.node 27 3 (PpTree.node 9 3 (PpTree.node 8 2 (PpTree.node 4 2 PpTree.empty PpTree.empty) PpTree.empty) (PpTree.node 25 5 (PpTree.node 16 2 PpTree.empty PpTree.empty) PpTree.empty)) (PpTree.node 64 2 (PpTree.node 49 7 (PpTree.node 32 2 PpTree.empty PpTree.empty) PpTree.empty) (PpTree.node 121 11 (PpTree.node 81 3 PpTree.empty PpTree.empty) PpTree.empty))) (PpTree.node 343 7 (PpTree.node 243 3 (PpTree.node 169 13 (PpTree.node 128 2 PpTree.empty PpTree.empty) PpTree.empty) (PpTree.node 289 17 (PpTree.node 256 2 PpTree.empty PpTree.empty) PpTree.empty)) (PpTree.node 529 23 (PpTree.node 512 2 (PpTree.node 361 19 PpTree.empty PpTree.empty) PpTree.empty) (PpTree.node 729 3 (PpTree.node 625 5 PpTree.empty PpTree.empty) PpTree.empty)))) (PpTree.node 2809 53 (PpTree.node 1849 43 (PpTree.node 1331 11 (PpTree.node 1024 2 (PpTree.node 961 31 PpTree.empty PpTree.empty) PpTree.empty) (PpTree.node 1681 41 (PpTree.node 1369 37 PpTree.empty PpTree.empty) PpTree.empty)) (PpTree.node 2197 13 (PpTree.node 2187 3 (PpTree.node 2048 2 PpTree.empty PpTree.empty) PpTree.empty) (PpTree.node 2401 7 (PpTree.node 2209 47 PpTree.empty PpTree.empty) PpTree.empty))) (PpTree.node 4913 17 (PpTree.node 3721 61 (PpTree.node 3481 59 (PpTree.node 3125 5 PpTree.empty PpTree.empty) PpTree.empty) (PpTree.node 4489 67 (PpTree.node 4096 2 PpTree.empty PpTree.empty) PpTree.empty)) (PpTree.node 6241 79 (PpTree.node 5329 73 (PpTree.node 5041 71 PpTree.empty PpTree.empty) PpTree.empty) (PpTree.node 6561 3 PpTree.empty PpTree.empty))))) (PpTree.node 24649 157 (PpTree.node 15625 5 (PpTree.node 10609 103 (PpTree.node 8192 2 (PpTree.node 7921 89 (PpTree.node 6889 83 PpTree.empty PpTree.empty) PpTree.empty) (PpTree.node 10201 101 (PpTree.node 9409 97 PpTree.empty PpTree.empty) PpTree.empty)) (PpTree.node 12167 23 (PpTree.node 11881 109 (PpTree.node 11449 107 PpTree.empty PpTree.empty) PpTree.empty) (PpTree.node 14641 11 (PpTree.node 12769 113 PpTree.empty PpTree.empty) PpTree.empty))) (PpTree.node 19321 139 (PpTree.node 16807 7 (PpTree.node 16384 2 (PpTree.node 16129 127 PpTree.empty PpTree.empty) PpTree.empty) (PpTree.node 18769 137 (PpTree.node 17161 131 PpTree.empty PpTree.empty) PpTree.empty)) (PpTree.node 22801 151 (PpTree.node 22201 149 (PpTree.node 19683 3 PpTree.empty PpTree.empty) PpTree.empty) (PpTree.node 24389 29 PpTree.empty PpTree.empty)))) (PpTree.node 39601 199 (PpTree.node 32041 179 (PpTree.node 28561 13 (PpTree.node 27889 167 (PpTree.node 26569 163 PpTree.empty PpTree.empty) PpTree.empty) (PpTree.node 29929 173 (PpTree.node 29791 31 PpTree.empty PpTree.empty) PpTree.empty)) (PpTree.node 36481 191 (PpTree.node 32768 2 (PpTree.node 32761 181 PpTree.empty PpTree.empty) PpTree.empty) (PpTree.node 38809 197 (PpTree.node 37249 193 PpTree.empty PpTree.empty) PpTree.empty))) (PpTree.node 54289 233 (PpTree.node 50653 37 (PpTree.node 49729 223 (PpTree.node 44521 211 PpTree.empty PpTree.empty) PpTree.empty) (PpTree.node 52441 229 (PpTree.node 51529 227 PpTree.empty PpTree.empty) PpTree.empty)) (PpTree.node 59049 3 (PpTree.node 58081 241 (PpTree.node 57121 239 PpTree.empty PpTree.empty) PpTree.empty) (PpTree.node 63001 251 PpTree.empty PpTree.empty))))))

private def ppBase (m : ℕ) : ℕ := ppTree.lookup m

private def lamBase (m : ℕ) : ℕ :=
  if isPrimeTbl m then m else ppBase m

private lemma ppTree_lookup_mem : ∀ (t : PpTree) (m : ℕ), t.lookup m ≠ 0 → (m, t.lookup m) ∈ t.toList := by
  intro t; induction t with
  | empty => intro m h; simp [PpTree.lookup] at h
  | node k v l r ihl ihr =>
    intro m h; unfold PpTree.lookup at h ⊢; unfold PpTree.toList
    by_cases heq : m = k
    · subst heq; simp
    · simp only [beq_iff_eq, heq, ↓reduceIte] at h ⊢
      by_cases hlt : m < k
      · simp only [hlt, ↓reduceIte] at h ⊢; exact List.mem_cons_of_mem _ (List.mem_append_left _ (ihl m h))
      · simp only [hlt, ↓reduceIte] at h ⊢; exact List.mem_cons_of_mem _ (List.mem_append_right _ (ihr m h))

private lemma ppBase_sound : ∀ pair ∈ ppTree.toList,
    let (pk, p) := pair
    isPrimeTbl p = true ∧ ∃ k ∈ List.range 16, 2 ≤ k ∧ p ^ k = pk := by
  decide +kernel

private lemma ppBase_complete :
    (List.range 256).all (fun p => if isPrimeTbl p then
      (List.range 16).all (fun k => if k < 2 || p ^ k ≥ 65536 then true else ppBase (p ^ k) == p)
    else true) = true := by decide +kernel

private lemma vonMangoldt_eq_lamBase {m : ℕ} (hm : m < 65536) :
    (lamBase m = 0 → Λ m = 0) ∧ (lamBase m ≠ 0 → Λ m = Real.log (lamBase m) ∧ 2 ≤ lamBase m ∧ lamBase m < 65536) := by
  unfold lamBase
  by_cases hp : isPrimeTbl m = true
  · have hmp : m.Prime := (prime_iff_isPrimeTbl m (by omega)).mpr hp
    simp only [hp, ↓reduceIte]
    exact ⟨fun h0 => by have := hmp.two_le; omega, fun _ => ⟨ArithmeticFunction.vonMangoldt_apply_prime hmp, hmp.two_le, hm⟩⟩
  · have hmf : isPrimeTbl m = false := Bool.eq_false_iff.mpr hp
    have hnp : ¬ m.Prime := fun h => hp ((prime_iff_isPrimeTbl m (by omega)).mp h)
    simp only [hmf, Bool.false_eq_true, ↓reduceIte]
    by_cases hpp : ppBase m = 0
    · simp only [hpp, true_implies, ne_eq, not_true_eq_false, false_implies, and_true]
      rw [ArithmeticFunction.vonMangoldt_eq_zero_iff]
      intro hpow
      rcases hpow with ⟨p, k, hpp_p, hkpos, rfl⟩
      have hp_nat : p.Prime := Nat.prime_iff.mpr hpp_p
      have hk2 : 2 ≤ k := by
        by_contra!
        have hk1 : k = 1 := by omega
        subst hk1; simp at hnp; exact hnp hp_nat
      have hp256 : p < 256 := by
        by_contra! hge
        have h1 : 256 * 256 ≤ p ^ 2 := by nlinarith
        have h2 : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp_nat.pos hk2
        omega
      have hk16 : k < 16 := by
        by_contra! hge
        have h1 : 2 ^ 16 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hge
        have h2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp_nat.two_le k
        omega
      have hc1 := (List.all_eq_true.mp ppBase_complete) p (List.mem_range.mpr hp256)
      have hpt : isPrimeTbl p = true := (prime_iff_isPrimeTbl p (by omega)).mp hp_nat
      simp only [hpt, ↓reduceIte] at hc1
      have hc2 := (List.all_eq_true.mp hc1) k (List.mem_range.mpr hk16)
      have hbf : (decide (k < 2) || decide (p ^ k ≥ 65536)) = false := by
        simp [show ¬(k < 2) by omega, show ¬(p ^ k ≥ 65536) by omega]
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hc2
      have := hp_nat.two_le; omega
    · refine ⟨fun h => absurd h hpp, fun _ => ?_⟩
      have hmem := ppTree_lookup_mem ppTree m hpp
      obtain ⟨hpt, k, _, hk2, hpk⟩ := ppBase_sound (m, ppBase m) hmem
      have hplt : ppBase m < 65536 := by
        by_contra! hge; have h1 : 65536 ≤ (ppBase m) ^ 2 := by nlinarith
        have h2 : (ppBase m) ^ 2 ≤ (ppBase m) ^ k := Nat.pow_le_pow_right (by omega) hk2; omega
      have hp_nat : (ppBase m).Prime := (prime_iff_isPrimeTbl (ppBase m) (by omega)).mpr hpt
      refine ⟨?_, hp_nat.two_le, hplt⟩
      conv_lhs => rw [← hpk]
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega : k ≠ 0),
        ArithmeticFunction.vonMangoldt_apply_prime hp_nat]

private def psiLoPrefix_g0 : ℕ → ℕ
  | 0 => 0
  | 1 => 206145746
  | 2 => 415876155
  | 3 => 627594975
  | 4 => 839716339
  | 5 => 1052846111
  | 6 => 1257268606
  | 7 => 1458150997
  | 8 => 1686244586
  | 9 => 1895937708
  | 10 => 2101924719
  | 11 => 2309659772
  | 12 => 2506191822
  | 13 => 2742477344
  | 14 => 2953117950
  | 15 => 3131147821
  | _ => 0
private def psiLoPrefix_g1 : ℕ → ℕ
  | 0 => 3349552464
  | 1 => 3565585194
  | 2 => 3791328740
  | 3 => 3989676675
  | 4 => 4189911742
  | 5 => 4407392570
  | 6 => 4605120135
  | 7 => 4825062983
  | 8 => 5049081407
  | 9 => 5241358240
  | 10 => 5451753304
  | 11 => 5676000240
  | 12 => 5909918506
  | 13 => 6083895202
  | 14 => 6306565575
  | 15 => 6508090998
  | _ => 0
private def psiLoPrefix_g2 : ℕ → ℕ
  | 0 => 6729143892
  | 1 => 6939572402
  | 2 => 7152150421
  | 3 => 7347696204
  | 4 => 7552847526
  | 5 => 7785391841
  | 6 => 7978297624
  | 7 => 8167261511
  | 8 => 8384500308
  | 9 => 8574530084
  | 10 => 8810416227
  | 11 => 9028732774
  | 12 => 9238506832
  | 13 => 9471673840
  | 14 => 9673290695
  | 15 => 9902961895
  | _ => 0
private def psiLoPrefix_g3 : ℕ → ℕ
  | 0 => 10087111060
  | 1 => 10322443742
  | 2 => 10525922208
  | 3 => 10725218919
  | 4 => 10929572194
  | 5 => 11125050273
  | 6 => 11330241698
  | 7 => 11531170873
  | 8 => 11699713580
  | 9 => 11948326272
  | 10 => 12158240349
  | 11 => 12355977883
  | 12 => 12601231743
  | 13 => 12823290573
  | 14 => 13050496285
  | 15 => 13259115902
  | _ => 0
private def psiLoPrefix_g4 : ℕ → ℕ
  | 0 => 13439579550
  | 1 => 13639360913
  | 2 => 13868048485
  | 3 => 14068462382
  | 4 => 14230953366
  | 5 => 14451159285
  | 6 => 14664503851
  | 7 => 14914165090
  | 8 => 15096885484
  | 9 => 15347292396
  | 10 => 15549810951
  | 11 => 15792872354
  | 12 => 16005637499
  | 13 => 16204167104
  | 14 => 16398110158
  | 15 => 16593002871
  | _ => 0
private def psiLoPrefix_g5 : ℕ → ℕ
  | 0 => 16787447731
  | 1 => 16993837226
  | 2 => 17222902351
  | 3 => 17427877387
  | 4 => 17652624579
  | 5 => 17838518241
  | 6 => 18073617068
  | 7 => 18309000231
  | 8 => 18525013488
  | 9 => 18692111964
  | 10 => 18864319105
  | 11 => 19051513195
  | 12 => 19258653402
  | 13 => 19500581645
  | 14 => 19699375526
  | 15 => 19907183838
  | _ => 0
private def psiLoPrefix_g6 : ℕ → ℕ
  | 0 => 20154840259
  | 1 => 20373017187
  | 2 => 20561629434
  | 3 => 20770325171
  | 4 => 20949383998
  | 5 => 21188352011
  | 6 => 21397673287
  | 7 => 21637138314
  | 8 => 21836878366
  | 9 => 22046800792
  | 10 => 22271915254
  | 11 => 22482229467
  | 12 => 22682726675
  | 13 => 22908479606
  | 14 => 23159571800
  | 15 => 23340514461
  | _ => 0
private def psiLoPrefix_g7 : ℕ → ℕ
  | 0 => 23501480474
  | 1 => 23743148052
  | 2 => 23995118360
  | 3 => 24247319716
  | 4 => 24408853894
  | 5 => 24614315361
  | 6 => 24781189375
  | 7 => 25003879366
  | 8 => 25196368211
  | 9 => 25399145527
  | 10 => 25602087210
  | 11 => 25815339910
  | 12 => 26038935136
  | 13 => 26242368084
  | 14 => 26476495563
  | 15 => 26644589573
  | _ => 0
private def psiLoPrefix_g8 : ℕ → ℕ
  | 0 => 26899459093
  | 1 => 27123924101
  | 2 => 27317934682
  | 3 => 27481440649
  | 4 => 27655284700
  | 5 => 27916229780
  | 6 => 28141532100
  | 7 => 28315762327
  | 8 => 28531148364
  | 9 => 28800554844
  | 10 => 29005966786
  | 11 => 29201253528
  | 12 => 29427527115
  | 13 => 29623078606
  | 14 => 29801599380
  | 15 => 29992266321
  | _ => 0
private def psiLoPrefix_g9 : ℕ → ℕ
  | 0 => 30208848631
  | 1 => 30404930533
  | 2 => 30590818912
  | 3 => 30828506875
  | 4 => 31024987314
  | 5 => 31283685759
  | 6 => 31449351156
  | 7 => 31656566934
  | 8 => 31843178390
  | 9 => 32055860980
  | 10 => 32273860244
  | 11 => 32523147329
  | 12 => 32731012900
  | 13 => 32955305919
  | 14 => 33184242997
  | 15 => 33392501554
  | _ => 0
private def psiLoPrefix_g10 : ℕ → ℕ
  | 0 => 33632147862
  | 1 => 33871929741
  | 2 => 34059693012
  | 3 => 34237137434
  | 4 => 34477342790
  | 5 => 34696791825
  | 6 => 34916366374
  | 7 => 35094222884
  | 8 => 35303578671
  | 9 => 35502579944
  | 10 => 35691204472
  | 11 => 35890440049
  | 12 => 36121255866
  | 13 => 36320713049
  | 14 => 36515028452
  | 15 => 36756734306
  | _ => 0
private def psiLoPrefix_g11 : ℕ → ℕ
  | 0 => 37009089281
  | 1 => 37187931846
  | 2 => 37424771677
  | 3 => 37667014626
  | 4 => 37835607090
  | 5 => 38035922727
  | 6 => 38215250433
  | 7 => 38405211439
  | 8 => 38595280473
  | 9 => 38832982371
  | 10 => 39044382053
  | 11 => 39287621436
  | 12 => 39488657625
  | 13 => 39684501854
  | 14 => 39928110955
  | 15 => 40108256477
  | _ => 0
private def psiLoPrefix_g12 : ℕ → ℕ
  | 0 => 40309684944
  | 1 => 40500622126
  | 2 => 40670416976
  | 3 => 40914621357
  | 4 => 41105832557
  | 5 => 41339633258
  | 6 => 41541656217
  | 7 => 41775682503
  | 8 => 42020474997
  | 9 => 42244084345
  | 10 => 42478451709
  | 11 => 42691598632
  | 12 => 42947502756
  | 13 => 43160856538
  | 14 => 43320941200
  | 15 => 43502456171
  | _ => 0
private def psiLoPrefix_g13 : ℕ → ℕ
  | 0 => 43716105518
  | 1 => 43887096146
  | 2 => 44122318003
  | 3 => 44368338636
  | 4 => 44528865847
  | 5 => 44769750051
  | 6 => 44983966595
  | 7 => 45176845632
  | 8 => 45380531746
  | 9 => 45573578857
  | 10 => 45777439070
  | 11 => 45970652078
  | 12 => 46174690470
  | 13 => 46346577402
  | 14 => 46572274483
  | 15 => 46808820104
  | _ => 0
private def psiLoPrefix_g14 : ℕ → ℕ
  | 0 => 46948649226
  | 1 => 47153101566
  | 2 => 47389939436
  | 3 => 47616109184
  | 4 => 47831592725
  | 5 => 48025604275
  | 6 => 48219697413
  | 7 => 48435448452
  | 8 => 48629693555
  | 9 => 48867200220
  | 10 => 49094010480
  | 11 => 49299295680
  | 12 => 49547900876
  | 13 => 49737134069
  | 14 => 49953475661
  | 15 => 50202368131
  | _ => 0
private def psiLoPrefix_g15 : ℕ → ℕ
  | 0 => 50408058788
  | 1 => 50613829189
  | 2 => 50758282023
  | 3 => 50964200892
  | 4 => 51181046745
  | 5 => 51419672455
  | 6 => 51663806596
  | 7 => 51880898679
  | 8 => 52087210230
  | 9 => 52293600265
  | 10 => 52451161613
  | 11 => 52679439490
  | 12 => 52896930700
  | 13 => 53125383169
  | 14 => 53332149638
  | 15 => 53506329926
  | _ => 0
private def psiLoPrefix_g16 : ℕ → ℕ
  | 0 => 53735023326
  | 1 => 53963803291
  | 2 => 54149071799
  | 3 => 54339861047
  | 4 => 54601599935
  | 5 => 54808882490
  | 6 => 54994414849
  | 7 => 55212763982
  | 8 => 55387503065
  | 9 => 55584155596
  | 10 => 55846446157
  | 11 => 56043228034
  | 12 => 56272887909
  | 13 => 56480755479
  | 14 => 56699626372
  | 15 => 56940468136
  | _ => 0
private def psiLoPrefix_g17 : ℕ → ℕ
  | 0 => 57181389389
  | 1 => 57416913206
  | 2 => 57603203364
  | 3 => 57822448193
  | 4 => 58041758994
  | 5 => 58266632289
  | 6 => 58486088271
  | 7 => 58694639238
  | 8 => 58903262915
  | 9 => 59079009791
  | 10 => 59343800457
  | 11 => 59563618804
  | 12 => 59783503843
  | 13 => 59992458259
  | 14 => 60157480942
  | 15 => 60377574648
  | _ => 0
private def psiLoPrefix_g18 : ℕ → ℕ
  | 0 => 60553705803
  | 1 => 60773946491
  | 2 => 60972220652
  | 3 => 61170552190
  | 4 => 61324860617
  | 5 => 61556397103
  | 6 => 61810063532
  | 7 => 61964518498
  | 8 => 62207304411
  | 9 => 62394969152
  | 10 => 62571650577
  | 11 => 62781518010
  | 12 => 63002505341
  | 13 => 63173819968
  | 14 => 63405998965
  | 15 => 63660363473
  | _ => 0
private def psiLoPrefix_g19 : ℕ → ℕ
  | 0 => 63914800376
  | 1 => 64091852389
  | 2 => 64268956765
  | 3 => 64446112460
  | 4 => 64656553088
  | 5 => 64822738055
  | 6 => 65033296998
  | 7 => 65266084577
  | 8 => 65454588186
  | _ => 0
private def psiLoPrefix (blk : ℕ) : ℕ := match blk / 16 with
  | 0 => psiLoPrefix_g0 (blk % 16)
  | 1 => psiLoPrefix_g1 (blk % 16)
  | 2 => psiLoPrefix_g2 (blk % 16)
  | 3 => psiLoPrefix_g3 (blk % 16)
  | 4 => psiLoPrefix_g4 (blk % 16)
  | 5 => psiLoPrefix_g5 (blk % 16)
  | 6 => psiLoPrefix_g6 (blk % 16)
  | 7 => psiLoPrefix_g7 (blk % 16)
  | 8 => psiLoPrefix_g8 (blk % 16)
  | 9 => psiLoPrefix_g9 (blk % 16)
  | 10 => psiLoPrefix_g10 (blk % 16)
  | 11 => psiLoPrefix_g11 (blk % 16)
  | 12 => psiLoPrefix_g12 (blk % 16)
  | 13 => psiLoPrefix_g13 (blk % 16)
  | 14 => psiLoPrefix_g14 (blk % 16)
  | 15 => psiLoPrefix_g15 (blk % 16)
  | 16 => psiLoPrefix_g16 (blk % 16)
  | 17 => psiLoPrefix_g17 (blk % 16)
  | 18 => psiLoPrefix_g18 (blk % 16)
  | 19 => psiLoPrefix_g19 (blk % 16)
  | _ => 0
private def psiHiPrefix_g0 : ℕ → ℕ
  | 0 => 0
  | 1 => 206146125
  | 2 => 415876933
  | 3 => 627596150
  | 4 => 839717892
  | 5 => 1052848024
  | 6 => 1257270915
  | 7 => 1458153674
  | 8 => 1686247658
  | 9 => 1895941131
  | 10 => 2101928490
  | 11 => 2309663950
  | 12 => 2506196357
  | 13 => 2742482317
  | 14 => 2953123295
  | 15 => 3131153470
  | _ => 0
private def psiHiPrefix_g1 : ℕ → ℕ
  | 0 => 3349558482
  | 1 => 3565591568
  | 2 => 3791335491
  | 3 => 3989683746
  | 4 => 4189919140
  | 5 => 4407400394
  | 6 => 4605128342
  | 7 => 4825071593
  | 8 => 5049090423
  | 9 => 5241367619
  | 10 => 5451763038
  | 11 => 5676010365
  | 12 => 5909929037
  | 13 => 6083906027
  | 14 => 6306576786
  | 15 => 6508102547
  | _ => 0
private def psiHiPrefix_g2 : ℕ → ℕ
  | 0 => 6729155805
  | 1 => 6939584670
  | 2 => 7152163034
  | 3 => 7347709134
  | 4 => 7552860794
  | 5 => 7785405480
  | 6 => 7978311574
  | 7 => 8167275764
  | 8 => 8384514926
  | 9 => 8574545072
  | 10 => 8810431675
  | 11 => 9028748628
  | 12 => 9238523090
  | 13 => 9471690527
  | 14 => 9673307746
  | 15 => 9902979355
  | _ => 0
private def psiHiPrefix_g3 : ℕ → ℕ
  | 0 => 10087128857
  | 1 => 10322461954
  | 2 => 10525940785
  | 3 => 10725237836
  | 4 => 10929591462
  | 5 => 11125069881
  | 6 => 11330261663
  | 7 => 11531191192
  | 8 => 11699734183
  | 9 => 11948347281
  | 10 => 12158261709
  | 11 => 12355999579
  | 12 => 12601253858
  | 13 => 12823313058
  | 14 => 13050519146
  | 15 => 13259139109
  | _ => 0
private def psiHiPrefix_g4 : ℕ → ℕ
  | 0 => 13439603052
  | 1 => 13639384741
  | 2 => 13868072688
  | 3 => 14068486909
  | 4 => 14230978152
  | 5 => 14451184425
  | 6 => 14664529339
  | 7 => 14914190982
  | 8 => 15096911675
  | 9 => 15347318985
  | 10 => 15549837859
  | 11 => 15792899647
  | 12 => 16005665130
  | 13 => 16204195054
  | 14 => 16398138414
  | 15 => 16593031434
  | _ => 0
private def psiHiPrefix_g5 : ℕ → ℕ
  | 0 => 16787476639
  | 1 => 16993866536
  | 2 => 17222932060
  | 3 => 17427907546
  | 4 => 17652655113
  | 5 => 17838549130
  | 6 => 18073648391
  | 7 => 18309031969
  | 8 => 18525045652
  | 9 => 18692144404
  | 10 => 18864351869
  | 11 => 19051546287
  | 12 => 19258686853
  | 13 => 19500615565
  | 14 => 19699409777
  | 15 => 19907218482
  | _ => 0
private def psiHiPrefix_g6 : ℕ → ℕ
  | 0 => 20154875315
  | 1 => 20373052628
  | 2 => 20561665220
  | 3 => 20770361303
  | 4 => 20949420474
  | 5 => 21188388873
  | 6 => 21397710514
  | 7 => 21637175959
  | 8 => 21836916339
  | 9 => 22046839145
  | 10 => 22271953971
  | 11 => 22482268548
  | 12 => 22682766093
  | 13 => 22908519398
  | 14 => 23159612037
  | 15 => 23340554990
  | _ => 0
private def psiHiPrefix_g7 : ℕ → ℕ
  | 0 => 23501521280
  | 1 => 23743189256
  | 2 => 23995159978
  | 3 => 24247361765
  | 4 => 24408896202
  | 5 => 24614358025
  | 6 => 24781232308
  | 7 => 25003922669
  | 8 => 25196411834
  | 9 => 25399189475
  | 10 => 25602131506
  | 11 => 25815384543
  | 12 => 26038980136
  | 13 => 26242413417
  | 14 => 26476541273
  | 15 => 26644635566
  | _ => 0
private def psiHiPrefix_g8 : ℕ → ℕ
  | 0 => 26899505489
  | 1 => 27123970867
  | 2 => 27317981762
  | 3 => 27481487991
  | 4 => 27655332330
  | 5 => 27916277823
  | 6 => 28141580512
  | 7 => 28315811013
  | 8 => 28531197396
  | 9 => 28800604323
  | 10 => 29006016589
  | 11 => 29201303655
  | 12 => 29427577595
  | 13 => 29623129401
  | 14 => 29801650464
  | 15 => 29992317706
  | _ => 0
private def psiHiPrefix_g9 : ℕ → ℕ
  | 0 => 30208900372
  | 1 => 30404982579
  | 2 => 30590871257
  | 3 => 30828559598
  | 4 => 31025040347
  | 5 => 31283739210
  | 6 => 31449404865
  | 7 => 31656620974
  | 8 => 31843232724
  | 9 => 32055915650
  | 10 => 32273915262
  | 11 => 32523202733
  | 12 => 32731068634
  | 13 => 32955362000
  | 14 => 33184299435
  | 15 => 33392558340
  | _ => 0
private def psiHiPrefix_g10 : ℕ → ℕ
  | 0 => 33632205105
  | 1 => 33871987514
  | 2 => 34059751091
  | 3 => 34237195808
  | 4 => 34477401589
  | 5 => 34696851061
  | 6 => 34916426082
  | 7 => 35094282883
  | 8 => 35303639015
  | 9 => 35502640640
  | 10 => 35691265532
  | 11 => 35890501526
  | 12 => 36121317719
  | 13 => 36320775236
  | 14 => 36515090986
  | 15 => 36756797316
  | _ => 0
private def psiHiPrefix_g11 : ℕ → ℕ
  | 0 => 37009152777
  | 1 => 37187995632
  | 2 => 37424835857
  | 3 => 37667079243
  | 4 => 37835672036
  | 5 => 38035988046
  | 6 => 38215316043
  | 7 => 38405277365
  | 8 => 38595346733
  | 9 => 38833049097
  | 10 => 39044449154
  | 11 => 39287688928
  | 12 => 39488725450
  | 13 => 39684570027
  | 14 => 39928179611
  | 15 => 40108325433
  | _ => 0
private def psiHiPrefix_g12 : ℕ → ℕ
  | 0 => 40309754224
  | 1 => 40500691721
  | 2 => 40670486873
  | 3 => 40914691740
  | 4 => 41105903246
  | 5 => 41339704322
  | 6 => 41541727617
  | 7 => 41775754319
  | 8 => 42020547294
  | 9 => 42244156999
  | 10 => 42478524742
  | 11 => 42691672018
  | 12 => 42947576596
  | 13 => 43160930778
  | 14 => 43321015695
  | 15 => 43502530957
  | _ => 0
private def psiHiPrefix_g13 : ℕ → ℕ
  | 0 => 43716180661
  | 1 => 43887171594
  | 2 => 44122393885
  | 3 => 44368414913
  | 4 => 44528942384
  | 5 => 44769826989
  | 6 => 44984043912
  | 7 => 45176923286
  | 8 => 45380609724
  | 9 => 45573657147
  | 10 => 45777517703
  | 11 => 45970731059
  | 12 => 46174769795
  | 13 => 46346656999
  | 14 => 46572354443
  | 15 => 46808900461
  | _ => 0
private def psiHiPrefix_g14 : ℕ → ℕ
  | 0 => 46948729830
  | 1 => 47153182513
  | 2 => 47390020761
  | 3 => 47616190869
  | 4 => 47831674769
  | 5 => 48025686666
  | 6 => 48219780123
  | 7 => 48435531503
  | 8 => 48629776917
  | 9 => 48867283981
  | 10 => 49094094647
  | 11 => 49299380170
  | 12 => 49547985757
  | 13 => 49737219255
  | 14 => 49953561211
  | 15 => 50202454122
  | _ => 0
private def psiHiPrefix_g15 : ℕ → ℕ
  | 0 => 50408145102
  | 1 => 50613915827
  | 2 => 50758368893
  | 3 => 50964288103
  | 4 => 51181134334
  | 5 => 51419760418
  | 6 => 51663894944
  | 7 => 51880987373
  | 8 => 52087299270
  | 9 => 52293689659
  | 10 => 52451251255
  | 11 => 52679529495
  | 12 => 52897021054
  | 13 => 53125473903
  | 14 => 53332240720
  | 15 => 53506421280
  | _ => 0
private def psiHiPrefix_g16 : ℕ → ℕ
  | 0 => 53735115040
  | 1 => 53963895375
  | 2 => 54149164192
  | 3 => 54339953749
  | 4 => 54601693046
  | 5 => 54808975927
  | 6 => 54994508583
  | 7 => 55212858086
  | 8 => 55387597449
  | 9 => 55584250287
  | 10 => 55846541261
  | 11 => 56043323453
  | 12 => 56272983712
  | 13 => 56480851609
  | 14 => 56699722842
  | 15 => 56940564985
  | _ => 0
private def psiHiPrefix_g17 : ℕ → ℕ
  | 0 => 57181486624
  | 1 => 57417010836
  | 2 => 57603301285
  | 3 => 57822546455
  | 4 => 58041857600
  | 5 => 58266731261
  | 6 => 58486187607
  | 7 => 58694738897
  | 8 => 58903362897
  | 9 => 59079110054
  | 10 => 59343901145
  | 11 => 59563719855
  | 12 => 59783605234
  | 13 => 59992559974
  | 14 => 60157582919
  | 15 => 60377676980
  | _ => 0
private def psiHiPrefix_g18 : ℕ → ℕ
  | 0 => 60553808423
  | 1 => 60774049452
  | 2 => 60972323920
  | 3 => 61170655768
  | 4 => 61324964442
  | 5 => 61556501300
  | 6 => 61810168120
  | 7 => 61964623325
  | 8 => 62207409618
  | 9 => 62395074661
  | 10 => 62571756365
  | 11 => 62781624122
  | 12 => 63002611795
  | 13 => 63173926691
  | 14 => 63406106066
  | 15 => 63660470973
  | _ => 0
private def psiHiPrefix_g19 : ℕ → ℕ
  | 0 => 63914908267
  | 1 => 64091960554
  | 2 => 64269065210
  | 3 => 64446221193
  | 4 => 64656662147
  | 5 => 64822847369
  | 6 => 65033406637
  | 7 => 65266194585
  | 8 => 65454698499
  | _ => 0
private def psiHiPrefix (blk : ℕ) : ℕ := match blk / 16 with
  | 0 => psiHiPrefix_g0 (blk % 16)
  | 1 => psiHiPrefix_g1 (blk % 16)
  | 2 => psiHiPrefix_g2 (blk % 16)
  | 3 => psiHiPrefix_g3 (blk % 16)
  | 4 => psiHiPrefix_g4 (blk % 16)
  | 5 => psiHiPrefix_g5 (blk % 16)
  | 6 => psiHiPrefix_g6 (blk % 16)
  | 7 => psiHiPrefix_g7 (blk % 16)
  | 8 => psiHiPrefix_g8 (blk % 16)
  | 9 => psiHiPrefix_g9 (blk % 16)
  | 10 => psiHiPrefix_g10 (blk % 16)
  | 11 => psiHiPrefix_g11 (blk % 16)
  | 12 => psiHiPrefix_g12 (blk % 16)
  | 13 => psiHiPrefix_g13 (blk % 16)
  | 14 => psiHiPrefix_g14 (blk % 16)
  | 15 => psiHiPrefix_g15 (blk % 16)
  | 16 => psiHiPrefix_g16 (blk % 16)
  | 17 => psiHiPrefix_g17 (blk % 16)
  | 18 => psiHiPrefix_g18 (blk % 16)
  | 19 => psiHiPrefix_g19 (blk % 16)
  | _ => 0

private def wheelSteps : List (ℕ × ℕ) := [(1, 2), (11, 1024), (13, 4), (17, 16), (19, 4), (23, 16), (29, 64), (31, 4), (37, 64), (41, 16), (43, 4), (47, 16), (53, 64), (59, 64), (61, 4), (67, 64), (71, 16), (73, 4), (79, 64), (83, 16), (89, 64), (97, 256), (101, 16), (103, 4), (107, 16), (109, 4), (113, 16), (121, 256), (127, 64), (131, 16), (137, 64), (139, 4), (143, 16), (149, 64), (151, 4), (157, 64), (163, 64), (167, 16), (169, 4), (173, 16), (179, 64), (181, 4), (187, 64), (191, 16), (193, 4), (197, 16), (199, 4), (209, 1024)]
private def ppChunk_0 : List (ℕ × ℕ) := [(4, 2), (8, 2), (9, 3), (16, 2), (25, 5), (27, 3), (32, 2), (49, 7), (64, 2), (81, 3), (121, 11), (125, 5), (128, 2), (169, 13), (243, 3), (256, 2), (289, 17), (343, 7), (361, 19), (512, 2), (529, 23), (625, 5), (729, 3), (841, 29), (961, 31), (1024, 2), (1331, 11), (1369, 37), (1681, 41), (1849, 43), (2048, 2), (2187, 3), (2197, 13), (2209, 47), (2401, 7), (2809, 53), (3125, 5), (3481, 59)]
private def ppChunk_1 : List (ℕ × ℕ) := [(3721, 61), (4096, 2), (4489, 67), (4913, 17), (5041, 71), (5329, 73), (6241, 79), (6561, 3), (6859, 19), (6889, 83)]
private def ppChunk_2 : List (ℕ × ℕ) := [(7921, 89), (8192, 2), (9409, 97), (10201, 101), (10609, 103), (11449, 107), (11881, 109), (12167, 23), (12769, 113), (14641, 11)]
private def ppChunk_3 : List (ℕ × ℕ) := [(15625, 5), (16129, 127), (16384, 2), (16807, 7), (17161, 131), (18769, 137), (19321, 139), (19683, 3), (22201, 149), (22801, 151)]
private def ppChunk_4 : List (ℕ × ℕ) := [(24389, 29), (24649, 157), (26569, 163), (27889, 167), (28561, 13), (29791, 31), (29929, 173), (32041, 179)]
private def ppChunk_5 : List (ℕ × ℕ) := [(32761, 181), (32768, 2), (36481, 191), (37249, 193), (38809, 197), (39601, 199)]
private def ppChunk_6 : List (ℕ × ℕ) := [(44521, 211)]
private def ppChunk_7 : List (ℕ × ℕ) := [(49729, 223), (50653, 37), (51529, 227), (52441, 229), (54289, 233), (57121, 239)]
private def ppChunk_8 : List (ℕ × ℕ) := [(58081, 241), (59049, 3), (63001, 251)]
private def ppAll : List (ℕ × ℕ) := ppChunk_0 ++ ppChunk_1 ++ ppChunk_2 ++ ppChunk_3 ++ ppChunk_4 ++ ppChunk_5 ++ ppChunk_6 ++ ppChunk_7 ++ ppChunk_8

private def checkWheelSteps (prev : ℕ) : List (ℕ × ℕ) → List ℕ → Bool
  | [], [] => true
  | (r, sh) :: rs, w :: ws => (r == w) && decide (prev ≤ r) && (sh == 2 ^ (r - prev)) && checkWheelSteps r rs ws
  | _, _ => false

private lemma wheelSteps_ok : checkWheelSteps 0 wheelSteps wheel210 = true := by decide
private lemma wheel210_nodup : wheel210.Nodup := by decide
private lemma wheel210_lt : ∀ r ∈ wheel210, r < 210 := by
  intro r hr; have : wheel210.all (fun x => decide (x < 210)) = true := by decide
  exact decide_eq_true_eq.mp ((List.all_eq_true.mp this) r hr)

private lemma ppAll_sound : ppAll.all (fun q => (ppBase q.1 == q.2) && decide (q.2 ≠ 0) && (isPrimeTbl q.1 == false)) = true := by decide +kernel
private lemma ppAll_complete : ppTree.toList.all (fun q => decide (q ∈ ppAll)) = true := by decide +kernel

private def sweepSmall : ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → Option (ℕ × ℕ × List (ℕ × ℕ))
  | 0, _, _, slo, shi, pps => some (slo, shi, pps)
  | len + 1, n, mask, slo, shi, pps =>
    let (b, pps') :=
      if mask % 2 == 1 then (n, pps)
      else match pps with
        | (pk, p) :: rest => if pk == n then (p, rest) else (0, pps)
        | [] => (0, [])
    let slo' := if b == 0 then slo else slo + logLo b
    let shi' := if b == 0 then shi else shi + logHi b
    if 968000 * (n + 1) ≤ slo' + 4600000 && shi' ≤ 1032000 * n + 850000 then
      sweepSmall len (n + 1) (mask / 2) slo' shi' pps'
    else none

private def checkSmallRange (stepLen : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | _, 0, pps => pps.isEmpty
  | blk, k + 1, pps =>
    match sweepSmall stepLen (blk * 210) (blockMask210 blk) (psiLoPrefix blk) (psiHiPrefix blk) pps with
    | none => false
    | some (slo', shi', pps') =>
      (slo' == psiLoPrefix (blk + 1)) && (shi' == psiHiPrefix (blk + 1)) &&
      checkSmallRange stepLen (blk + 1) k pps'

private def sumWheel (base : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ × ℕ
  | [], _, slo, shi => (slo, shi)
  | (r, sh) :: rest, mask, slo, shi =>
    let m' := mask / sh
    let n := base + r
    if n < 65536 && m' % 2 == 1 then
      sumWheel base rest m' (slo + logLo n) (shi + logHi n)
    else
      sumWheel base rest m' slo shi

private def addPPBlk (hiLim : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ × ℕ × List (ℕ × ℕ)
  | [], slo, shi => (slo, shi, [])
  | (pk, p) :: rest, slo, shi =>
    if pk < hiLim then addPPBlk hiLim rest (slo + logLo p) (shi + logHi p)
    else (slo, shi, (pk, p) :: rest)

private def checkLargeRange : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | _, 0, pps => pps.isEmpty
  | blk, k + 1, pps =>
    let base := blk * 210
    let hiLim := if base + 210 ≤ 65536 then base + 210 else 65536
    let slo0 := psiLoPrefix blk
    let shi0 := psiHiPrefix blk
    let (slo1, shi1) := sumWheel base wheelSteps (blockMask210 blk) slo0 shi0
    let (slo2, shi2, pps') := addPPBlk hiLim pps slo1 shi1
    if 968000 * hiLim ≤ slo0 + 4600000 && shi2 ≤ 1032000 * base + 850000 &&
       (if blk == 312 then true else slo2 == psiLoPrefix (blk + 1) && shi2 == psiHiPrefix (blk + 1)) then
      checkLargeRange (blk + 1) k pps'
    else false

set_option maxHeartbeats 1600000 in
private def checkPsi_0 : PLift (checkSmallRange 210 0 17 ppChunk_0 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private def checkPsi_1 : PLift (checkSmallRange 210 17 16 ppChunk_1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private def checkPsi_2 : PLift (checkLargeRange 33 40 ppChunk_2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private def checkPsi_3 : PLift (checkLargeRange 73 40 ppChunk_3 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private def checkPsi_4 : PLift (checkLargeRange 113 40 ppChunk_4 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private def checkPsi_5 : PLift (checkLargeRange 153 40 ppChunk_5 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private def checkPsi_6 : PLift (checkLargeRange 193 40 ppChunk_6 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private def checkPsi_7 : PLift (checkLargeRange 233 40 ppChunk_7 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1600000 in
private def checkPsi_8 : PLift (checkLargeRange 273 40 ppChunk_8 = true) := ⟨by decide +kernel⟩

private lemma psiPrefix_zero : psiLoPrefix 0 = 0 ∧ psiHiPrefix 0 = 0 := by decide

private def isStrictInc {α : Type} (key : α → ℕ) : List α → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (key a < key b) && isStrictInc key (b :: rest)

private lemma isStrictInc_pairwise {α : Type} (key : α → ℕ) :
    ∀ l : List α, isStrictInc key l = true → l.Pairwise (fun a b => key a < key b) := by
  intro l; induction l with
  | nil => intro _; exact List.Pairwise.nil
  | cons a rest ih =>
    cases rest with
    | nil => intro _; exact List.pairwise_singleton _ _
    | cons b tl =>
      intro h; unfold isStrictInc at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have htl := ih h.2
      refine List.pairwise_cons.mpr ⟨?_, htl⟩
      intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
      · exact h.1
      · exact lt_trans h.1 ((List.pairwise_cons.mp htl).1 x hx')

private lemma ppChunk_in_range {lo hi : ℕ} {l : List (ℕ × ℕ)}
    (hsub : ∀ q ∈ l, q ∈ ppAll)
    (hcov : ∀ q ∈ ppAll, lo ≤ q.1 → q.1 < hi → q ∈ l) :
    (∀ q ∈ l, ppBase q.1 = q.2 ∧ q.2 ≠ 0 ∧ isPrimeTbl q.1 = false) ∧
    (∀ m, lo ≤ m → m < hi → ppBase m ≠ 0 → (m, ppBase m) ∈ l) := by
  constructor
  · intro q hq
    have hs := (List.all_eq_true.mp ppAll_sound) q (hsub q hq)
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
    exact ⟨hs.1.1, hs.1.2, hs.2⟩
  · intro m h1 h2 hpp
    have hmem := ppTree_lookup_mem ppTree m hpp
    have hin := decide_eq_true_eq.mp ((List.all_eq_true.mp ppAll_complete) (m, ppBase m) hmem)
    exact hcov (m, ppBase m) hin h1 h2

private lemma sweepSmall_sound {blk len r mask slo shi slo_end shi_end : ℕ} {pps pps_end : List (ℕ × ℕ)}
    (hblk : blk < 33) (hrlen : r + len ≤ 210) (hmask : mask = blockMask210 blk / 2 ^ r)
    (hpw : pps.Pairwise (fun a b => a.1 < b.1))
    (hge : ∀ q ∈ pps, blk * 210 + r ≤ q.1)
    (hsnd : ∀ q ∈ pps, ppBase q.1 = q.2 ∧ q.2 ≠ 0 ∧ isPrimeTbl q.1 = false)
    (hcmp : ∀ m, blk * 210 + r ≤ m → m < blk * 210 + r + len → ppBase m ≠ 0 → (m, ppBase m) ∈ pps)
    (hstep : sweepSmall len (blk * 210 + r) mask slo shi pps = some (slo_end, shi_end, pps_end))
    (hinv_lo : (slo : ℝ) / 1000000 ≤ ∑ m ∈ Finset.range (blk * 210 + r), Λ m)
    (hinv_hi : ∑ m ∈ Finset.range (blk * 210 + r), Λ m ≤ (shi : ℝ) / 1000000) :
    (slo_end : ℝ) / 1000000 ≤ ∑ m ∈ Finset.range (blk * 210 + r + len), Λ m ∧
    ∑ m ∈ Finset.range (blk * 210 + r + len), Λ m ≤ (shi_end : ℝ) / 1000000 ∧
    pps_end.Pairwise (fun a b => a.1 < b.1) ∧ (∀ q ∈ pps_end, blk * 210 + r + len ≤ q.1) ∧
    (∀ q ∈ pps_end, q ∈ pps) ∧ (∀ q ∈ pps, blk * 210 + r + len ≤ q.1 → q ∈ pps_end) ∧
    (∀ n, blk * 210 + r ≤ n → n < blk * 210 + r + len →
      (968 : ℝ) / 1000 * ((n + 1 : ℕ) : ℝ) - 46 / 10 ≤ ψ n ∧
      ψ n ≤ (1032 : ℝ) / 1000 * (n : ℝ) + 85 / 100) := by
  induction len generalizing r mask slo shi pps with
  | zero =>
    simp only [sweepSmall, Option.some.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨rfl, rfl, rfl⟩
    refine ⟨by simpa using hinv_lo, by simpa using hinv_hi, hpw, by simpa using hge, fun _ h => h, fun _ h _ => h, fun n h1 h2 => by omega⟩
  | succ k ih =>
    unfold sweepSmall at hstep; dsimp only at hstep
    set n0 := blk * 210 + r
    have hiff := (blockMask_spec (by omega : blk < 313)).2 r (by omega)
    have hstep_b : ∃ pps', (if mask % 2 == 1 then (n0, pps) else match pps with | (pk, p) :: rest => if pk == n0 then (p, rest) else (0, pps) | [] => (0, [])) = (lamBase n0, pps') ∧
        pps'.Pairwise (fun a b => a.1 < b.1) ∧ (∀ q ∈ pps', n0 + 1 ≤ q.1) ∧
        (∀ q ∈ pps', q ∈ pps) ∧ (∀ q ∈ pps, n0 + 1 ≤ q.1 → q ∈ pps') := by
      by_cases hm1 : (mask % 2 == 1) = true
      · have hpt : isPrimeTbl n0 = true := hiff.mp (by rw [← hmask]; exact beq_iff_eq.mp hm1)
        have hlam : lamBase n0 = n0 := by unfold lamBase; simp [hpt]
        refine ⟨pps, by simp [hm1, hlam], hpw, ?_, fun _ h => h, fun _ h _ => h⟩
        intro q hq; have hge_q := hge q hq; have hne_q : q.1 ≠ n0 := by
          intro heq; have := (hsnd q hq).2.2; rw [heq, hpt] at this; exact Bool.noConfusion this
        omega
      · have hmf : (mask % 2 == 1) = false := Bool.eq_false_iff.mpr hm1
        have hpf : isPrimeTbl n0 = false := Bool.eq_false_iff.mpr (fun h => hm1 (beq_iff_eq.mpr (by rw [hmask]; exact hiff.mpr h)))
        have hlam : lamBase n0 = ppBase n0 := by unfold lamBase; simp [hpf]
        cases pps with
        | nil =>
          have hpp0 : ppBase n0 = 0 := by
            by_contra hne; have := hcmp n0 le_rfl (by omega) hne; cases this
          exact ⟨[], by simp [hmf, hlam, hpp0], List.Pairwise.nil, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h _ => nomatch h)⟩
        | cons hd rest =>
          rcases hd with ⟨pk, p⟩
          obtain ⟨hpw_hd, hpw_tl⟩ := List.pairwise_cons.mp hpw
          by_cases heq : pk = n0
          · subst heq
            have hpp : ppBase n0 = p := (hsnd (n0, p) (List.mem_cons_self ..)).1
            refine ⟨rest, by simp [hmf, hlam, hpp], hpw_tl, fun q hq => by have := hpw_hd q hq; omega,
              fun q hq => List.mem_cons_of_mem _ hq, fun q hq hqge => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hr
            · omega
            · exact hr
          · have hpp0 : ppBase n0 = 0 := by
              by_contra hne; have hmem := hcmp n0 le_rfl (by omega) hne
              rcases List.mem_cons.mp hmem with h1 | h2
              · exact heq (Prod.mk.inj h1).1.symm
              · have hge_hd := hge (pk, p) (List.mem_cons_self ..); have := hpw_hd _ h2; omega
            have hge_hd := hge (pk, p) (List.mem_cons_self ..)
            refine ⟨(pk, p) :: rest, by simp [hmf, beq_iff_eq, heq, hlam, hpp0], hpw, ?_, fun _ h => h, fun _ h _ => h⟩
            intro q hq; rcases List.mem_cons.mp hq with rfl | hr
            · omega
            · have := hpw_hd q hr; omega
    obtain ⟨pps', hp_eq, hpw', hge', hsub', hsup'⟩ := hstep_b
    rw [hp_eq] at hstep; dsimp only at hstep
    set b := lamBase n0
    set slo' := if b == 0 then slo else slo + logLo b
    set shi' := if b == 0 then shi else shi + logHi b
    by_cases hcond : (968000 * (n0 + 1) ≤ slo' + 4600000 && shi' ≤ 1032000 * n0 + 850000) = true
    · simp only [hcond, ↓reduceIte] at hstep
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hlam := vonMangoldt_eq_lamBase (m := n0) (by omega)
      have hlo' : (slo' : ℝ) / 1000000 ≤ ∑ m ∈ Finset.range (n0 + 1), Λ m := by
        rw [Finset.sum_range_succ]
        by_cases hb : b = 0
        · simp only [slo', hb, beq_self_eq_true, ↓reduceIte, hlam.1 hb, add_zero]; exact hinv_lo
        · obtain ⟨hl, hb2, hblt⟩ := hlam.2 hb
          have hlg := (logLo_le_log_le_logHi hb2 hblt).1
          simp only [slo', beq_iff_eq, hb, ↓reduceIte, Nat.cast_add, add_div, hl]; linarith
      have hhi' : ∑ m ∈ Finset.range (n0 + 1), Λ m ≤ (shi' : ℝ) / 1000000 := by
        rw [Finset.sum_range_succ]
        by_cases hb : b = 0
        · simp only [shi', hb, beq_self_eq_true, ↓reduceIte, hlam.1 hb, add_zero]; exact hinv_hi
        · obtain ⟨hl, hb2, hblt⟩ := hlam.2 hb
          have hlg := (logLo_le_log_le_logHi hb2 hblt).2
          simp only [shi', beq_iff_eq, hb, ↓reduceIte, Nat.cast_add, add_div, hl]; linarith
      have hpsi_eq : ψ (n0 : ℝ) = ∑ m ∈ Finset.range (n0 + 1), Λ m := by
        rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
        refine sum_congr ?_ (fun _ _ => rfl); ext m; simp
      have hmask' : mask / 2 = blockMask210 blk / 2 ^ (r + 1) := by
        rw [hmask, Nat.div_div_eq_div_mul, pow_succ]
      have hih := ih (r := r + 1) (mask := mask / 2) (slo := slo') (shi := shi') (pps := pps')
        (by omega) hmask' hpw' (by simpa [show blk * 210 + (r + 1) = n0 + 1 by omega] using hge')
        (fun q hq => hsnd q (hsub' q hq))
        (fun m hm1 hm2 hpp => hsup' (m, ppBase m) (hcmp m (by omega) (by omega) hpp) (by omega))
        (by simpa [show blk * 210 + (r + 1) = n0 + 1 by omega] using hstep)
        (by simpa [show blk * 210 + (r + 1) = n0 + 1 by omega] using hlo')
        (by simpa [show blk * 210 + (r + 1) = n0 + 1 by omega] using hhi')
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hih
      have hadd : blk * 210 + (r + 1) + k = blk * 210 + r + (k + 1) := by omega
      rw [hadd] at h1 h2 h4 h6
      refine ⟨h1, h2, h3, h4, fun q hq => hsub' q (h5 q hq), fun q hq hqge => h6 q (hsup' q hq (by omega)) hqge, fun n hn1 hn2 => ?_⟩
      by_cases heq : n = n0
      · rw [heq, hpsi_eq]
        have h1R : (968000 : ℝ) * ((n0 + 1 : ℕ) : ℝ) ≤ (slo' : ℝ) + 4600000 := by exact_mod_cast hcond.1
        have h2R : (shi' : ℝ) ≤ 1032000 * (n0 : ℝ) + 850000 := by exact_mod_cast hcond.2
        exact ⟨by linarith, by linarith⟩
      · exact h7 n (by omega) (by omega)
    · have hbf : (968000 * (n0 + 1) ≤ slo' + 4600000 && shi' ≤ 1032000 * n0 + 850000) = false := Bool.eq_false_iff.mpr hcond
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep

private lemma sumWheel_eq {blk : ℕ} (steps : List (ℕ × ℕ)) (ws : List ℕ) (prev m slo shi : ℕ)
    (hok : checkWheelSteps prev steps ws = true) (hm : m = blockMask210 blk / 2 ^ prev) :
    let flt := ws.filter (fun r => decide (blk * 210 + r < 65536) && ((blockMask210 blk / 2 ^ r) % 2 == 1))
    sumWheel (blk * 210) steps m slo shi = (slo + (flt.map (fun r => logLo (blk * 210 + r))).sum,
      shi + (flt.map (fun r => logHi (blk * 210 + r))).sum) := by
  induction steps generalizing ws prev m slo shi with
  | nil =>
    cases ws with
    | nil => simp [sumWheel]
    | cons _ _ => simp [checkWheelSteps] at hok
  | cons hd rest ih =>
    rcases hd with ⟨r, sh⟩
    cases ws with
    | nil => simp [checkWheelSteps] at hok
    | cons w ws' =>
      unfold checkWheelSteps at hok; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨rfl, hpr⟩, rfl⟩, hok'⟩ := hok
      have hm' : m / 2 ^ (r - prev) = blockMask210 blk / 2 ^ r := by
        rw [hm, Nat.div_div_eq_div_mul, ← pow_add, show prev + (r - prev) = r by omega]
      unfold sumWheel; dsimp only; rw [hm']
      by_cases hc : (decide (blk * 210 + r < 65536) && ((blockMask210 blk / 2 ^ r) % 2 == 1)) = true
      · simp only [hc, ↓reduceIte, List.filter_cons, List.map_cons, List.sum_cons]
        rw [ih ws' r (blockMask210 blk / 2 ^ r) (slo + logLo (blk * 210 + r)) (shi + logHi (blk * 210 + r)) hok' rfl]
        ext <;> ring
      · have hcf : (decide (blk * 210 + r < 65536) && ((blockMask210 blk / 2 ^ r) % 2 == 1)) = false := Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
        exact ih ws' r (blockMask210 blk / 2 ^ r) slo shi hok' rfl

private lemma addPPBlk_spec (hiLim : ℕ) (pps : List (ℕ × ℕ)) (slo shi : ℕ)
    (hpw : pps.Pairwise (fun a b => a.1 < b.1)) :
    let res := addPPBlk hiLim pps slo shi
    let pref := pps.filter (fun q => decide (q.1 < hiLim))
    res.1 = slo + (pref.map (fun q => logLo q.2)).sum ∧
    res.2.1 = shi + (pref.map (fun q => logHi q.2)).sum ∧
    res.2.2 = pps.filter (fun q => decide (hiLim ≤ q.1)) := by
  induction pps generalizing slo shi with
  | nil => simp [addPPBlk]
  | cons hd rest ih =>
    rcases hd with ⟨pk, p⟩
    obtain ⟨hpw_hd, hpw_tl⟩ := List.pairwise_cons.mp hpw
    unfold addPPBlk; dsimp only
    by_cases hlt : pk < hiLim
    · simp only [hlt, ↓reduceIte, List.filter_cons, decide_eq_true_eq, show ¬(hiLim ≤ pk) by omega, decide_false, List.map_cons, List.sum_cons]
      obtain ⟨h1, h2, h3⟩ := ih (slo + logLo p) (shi + logHi p) hpw_tl
      exact ⟨by rw [h1]; ring, by rw [h2]; ring, h3⟩
    · have hge : hiLim ≤ pk := by omega
      have hfl1 : rest.filter (fun q => decide (q.1 < hiLim)) = [] := by
        rw [List.filter_eq_nil_iff]; intro q hq; simp only [decide_eq_true_eq]; have := hpw_hd q hq; omega
      have hfl2 : rest.filter (fun q => decide (hiLim ≤ q.1)) = rest := by
        rw [List.filter_eq_self]; intro q hq; simp only [decide_eq_true_eq]; have := hpw_hd q hq; omega
      simp [hlt, hge, hfl1, hfl2]

private lemma largeBlk_sound {blk slo0 shi0 : ℕ} {pps : List (ℕ × ℕ)}
    (hblk1 : 33 ≤ blk) (hblk2 : blk < 313)
    (hpw : pps.Pairwise (fun a b => a.1 < b.1))
    (hge : ∀ q ∈ pps, blk * 210 ≤ q.1)
    (hsnd : ∀ q ∈ pps, ppBase q.1 = q.2 ∧ q.2 ≠ 0 ∧ isPrimeTbl q.1 = false)
    (hcmp : ∀ m, blk * 210 ≤ m → m < min (blk * 210 + 210) 65536 → ppBase m ≠ 0 → (m, ppBase m) ∈ pps)
    (hinv_lo : (slo0 : ℝ) / 1000000 ≤ ∑ m ∈ Finset.range (blk * 210), Λ m)
    (hinv_hi : ∑ m ∈ Finset.range (blk * 210), Λ m ≤ (shi0 : ℝ) / 1000000) :
    let base := blk * 210
    let hiLim := if base + 210 ≤ 65536 then base + 210 else 65536
    let p1 := sumWheel base wheelSteps (blockMask210 blk) slo0 shi0
    let p2 := addPPBlk hiLim pps p1.1 p1.2
    (p2.1 : ℝ) / 1000000 ≤ ∑ m ∈ Finset.range hiLim, Λ m ∧
    ∑ m ∈ Finset.range hiLim, Λ m ≤ (p2.2.1 : ℝ) / 1000000 := by
  dsimp only
  set base := blk * 210
  set hiLim := if base + 210 ≤ 65536 then base + 210 else 65536
  have hhi_eq : hiLim = min (base + 210) 65536 := by dsimp [hiLim]; split_ifs <;> omega
  have hbase_le : base ≤ hiLim := by omega
  have hhi_le : hiLim ≤ 65536 := by omega
  have hsw := sumWheel_eq (blk := blk) wheelSteps wheel210 0 (blockMask210 blk) slo0 shi0 wheelSteps_ok (by simp)
  set fltW := wheel210.filter (fun r => decide (base + r < 65536) && ((blockMask210 blk / 2 ^ r) % 2 == 1))
  have hsw1 : (sumWheel base wheelSteps (blockMask210 blk) slo0 shi0).1 = slo0 + (fltW.map (fun r => logLo (base + r))).sum := by rw [hsw]
  have hsw2 : (sumWheel base wheelSteps (blockMask210 blk) slo0 shi0).2 = shi0 + (fltW.map (fun r => logHi (base + r))).sum := by rw [hsw]
  have happ := addPPBlk_spec hiLim pps (sumWheel base wheelSteps (blockMask210 blk) slo0 shi0).1 (sumWheel base wheelSteps (blockMask210 blk) slo0 shi0).2 hpw
  set fltP := pps.filter (fun q => decide (q.1 < hiLim))
  have hrange_split : ∑ m ∈ Finset.range hiLim, Λ m = (∑ m ∈ Finset.range base, Λ m) + ∑ m ∈ Finset.Ico base hiLim, Λ m := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 => by simp only [mem_range, mem_Ico] at hx1 hx2; omega)]
    congr 1; ext x; simp only [mem_range, mem_union, mem_Ico]; omega
  have hico_split : ∑ m ∈ Finset.Ico base hiLim, Λ m =
      (∑ m ∈ (Finset.Ico base hiLim).filter (fun m => isPrimeTbl m = true), Λ m) +
      (∑ m ∈ (Finset.Ico base hiLim).filter (fun m => ¬ isPrimeTbl m = true), Λ m) := (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hprime_bnds : (((fltW.map (fun r => logLo (base + r))).sum : ℕ) : ℝ) / 1000000 ≤
      ∑ m ∈ (Finset.Ico base hiLim).filter (fun m => isPrimeTbl m = true), Λ m ∧
      ∑ m ∈ (Finset.Ico base hiLim).filter (fun m => isPrimeTbl m = true), Λ m ≤
      (((fltW.map (fun r => logHi (base + r))).sum : ℕ) : ℝ) / 1000000 := by
    have hnd : fltW.Nodup := wheel210_nodup.filter _
    have hsum_lo : (fltW.map (fun r => logLo (base + r))).sum = ∑ r ∈ fltW.toFinset, logLo (base + r) := (List.sum_toFinset _ hnd).symm
    have hsum_hi : (fltW.map (fun r => logHi (base + r))).sum = ∑ r ∈ fltW.toFinset, logHi (base + r) := (List.sum_toFinset _ hnd).symm
    rw [hsum_lo, hsum_hi, Nat.cast_sum, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
    have hbij : ∑ m ∈ (Finset.Ico base hiLim).filter (fun m => isPrimeTbl m = true), Λ m = ∑ r ∈ fltW.toFinset, Λ (base + r) := by
      symm; refine Finset.sum_bij (fun r _ => base + r) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro r hr; simp only [List.mem_toFinset, fltW, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
        have hr210 := wheel210_lt r hr.1
        simp only [mem_filter, mem_Ico]
        exact ⟨⟨by omega, by omega⟩, (blockMask_spec hblk2).2 r hr210 |>.mp hr.2.2⟩
      · intro r1 _ r2 _ h; omega
      · intro m hm; simp only [mem_filter, mem_Ico] at hm
        set r := m - base
        have hr210 : r < 210 := by omega
        have hmr : base + r = m := by omega
        have hbit : (blockMask210 blk / 2 ^ r) % 2 = 1 := ((blockMask_spec hblk2).2 r hr210).mpr (by rw [hmr]; exact hm.2)
        have hrw : r ∈ wheel210 := by
          have hmpt := hm.2; unfold isPrimeTbl at hmpt
          have hm11 : ¬(m < 11) := by omega
          simp only [hm11, ↓reduceIte] at hmpt
          have hndiv : ¬((m % 2 == 0 || m % 3 == 0 || m % 5 == 0 || m % 7 == 0) = true) := by
            intro hc; simp [hc] at hmpt
          refine mem_wheel210_of_coprime hr210 ?_ ?_ ?_ ?_
          · intro h; exact hndiv (by simp [show m % 2 = 0 by omega])
          · intro h; exact hndiv (by simp [show m % 3 = 0 by omega])
          · intro h; exact hndiv (by simp [show m % 5 = 0 by omega])
          · intro h; exact hndiv (by simp [show m % 7 = 0 by omega])
        refine ⟨r, ?_, hmr⟩
        simp only [List.mem_toFinset, fltW, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact ⟨hrw, by omega, hbit⟩
    rw [hbij]; constructor <;> refine Finset.sum_le_sum fun r hr => ?_
    · simp only [List.mem_toFinset, fltW, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
      have hpt : isPrimeTbl (base + r) = true := ((blockMask_spec hblk2).2 r (wheel210_lt r hr.1)).mp hr.2.2
      have hlam : lamBase (base + r) = base + r := by unfold lamBase; simp [hpt]
      obtain ⟨hl, h2, hlt⟩ := (vonMangoldt_eq_lamBase hr.2.1).2 (by rw [hlam]; omega)
      rw [hlam] at hl h2 hlt; rw [hl]; exact (logLo_le_log_le_logHi h2 hlt).1
    · simp only [List.mem_toFinset, fltW, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
      have hpt : isPrimeTbl (base + r) = true := ((blockMask_spec hblk2).2 r (wheel210_lt r hr.1)).mp hr.2.2
      have hlam : lamBase (base + r) = base + r := by unfold lamBase; simp [hpt]
      obtain ⟨hl, h2, hlt⟩ := (vonMangoldt_eq_lamBase hr.2.1).2 (by rw [hlam]; omega)
      rw [hlam] at hl h2 hlt; rw [hl]; exact (logLo_le_log_le_logHi h2 hlt).2
  have hpp_bnds : (((fltP.map (fun q => logLo q.2)).sum : ℕ) : ℝ) / 1000000 ≤
      ∑ m ∈ (Finset.Ico base hiLim).filter (fun m => ¬ isPrimeTbl m = true), Λ m ∧
      ∑ m ∈ (Finset.Ico base hiLim).filter (fun m => ¬ isPrimeTbl m = true), Λ m ≤
      (((fltP.map (fun q => logHi q.2)).sum : ℕ) : ℝ) / 1000000 := by
    have hpwP : fltP.Pairwise (fun a b => a.1 < b.1) := hpw.filter _
    have hndP : fltP.Nodup := hpwP.imp (fun h => by intro heq; rw [heq] at h; exact lt_irrefl _ h)
    have hsum_lo : (fltP.map (fun q => logLo q.2)).sum = ∑ q ∈ fltP.toFinset, logLo q.2 := (List.sum_toFinset _ hndP).symm
    have hsum_hi : (fltP.map (fun q => logHi q.2)).sum = ∑ q ∈ fltP.toFinset, logHi q.2 := (List.sum_toFinset _ hndP).symm
    rw [hsum_lo, hsum_hi, Nat.cast_sum, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
    have hzero : ∑ m ∈ (Finset.Ico base hiLim).filter (fun m => ¬ isPrimeTbl m = true), Λ m =
        ∑ m ∈ (Finset.Ico base hiLim).filter (fun m => ¬ isPrimeTbl m = true ∧ ppBase m ≠ 0), Λ m := by
      symm; refine Finset.sum_subset (fun x hx => by simp only [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1⟩) ?_
      intro m hm1 hm2; simp only [mem_filter, mem_Ico] at hm1 hm2
      have hpp0 : ppBase m = 0 := by by_contra h; exact hm2 ⟨hm1.1, hm1.2, h⟩
      have hpf : isPrimeTbl m = false := Bool.eq_false_iff.mpr hm1.2
      exact (vonMangoldt_eq_lamBase (by omega)).1 (by unfold lamBase; simp [hpf, hpp0])
    have hbij : ∑ m ∈ (Finset.Ico base hiLim).filter (fun m => ¬ isPrimeTbl m = true ∧ ppBase m ≠ 0), Λ m =
        ∑ q ∈ fltP.toFinset, Λ q.1 := by
      symm; refine Finset.sum_bij (fun q _ => q.1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro q hq; simp only [List.mem_toFinset, fltP, List.mem_filter, decide_eq_true_eq] at hq
        have hs := hsnd q hq.1; have hgeq := hge q hq.1
        simp only [mem_filter, mem_Ico]; exact ⟨⟨hgeq, hq.2⟩, by simp [hs.2.2], by rw [hs.1]; exact hs.2.1⟩
      · intro q1 hq1 q2 hq2 heq
        simp only [List.mem_toFinset, fltP, List.mem_filter, decide_eq_true_eq] at hq1 hq2
        have h1 := (hsnd q1 hq1.1).1; have h2 := (hsnd q2 hq2.1).1
        exact Prod.ext heq (by rw [← h1, ← h2, heq])
      · intro m hm; simp only [mem_filter, mem_Ico] at hm
        have hmem := hcmp m hm.1.1 (by omega) hm.2.2
        refine ⟨(m, ppBase m), ?_, rfl⟩
        simp only [List.mem_toFinset, fltP, List.mem_filter, decide_eq_true_eq]; exact ⟨hmem, hm.1.2⟩
    rw [hzero, hbij]; constructor <;> refine Finset.sum_le_sum fun q hq => ?_
    · simp only [List.mem_toFinset, fltP, List.mem_filter, decide_eq_true_eq] at hq
      have hs := hsnd q hq.1
      have hlam : lamBase q.1 = q.2 := by unfold lamBase; simp [hs.2.2, hs.1]
      obtain ⟨hl, h2, hlt⟩ := (vonMangoldt_eq_lamBase (m := q.1) (by have := hq.2; omega)).2 (by rw [hlam]; exact hs.2.1)
      rw [hlam] at hl h2 hlt; rw [hl]; exact (logLo_le_log_le_logHi h2 hlt).1
    · simp only [List.mem_toFinset, fltP, List.mem_filter, decide_eq_true_eq] at hq
      have hs := hsnd q hq.1
      have hlam : lamBase q.1 = q.2 := by unfold lamBase; simp [hs.2.2, hs.1]
      obtain ⟨hl, h2, hlt⟩ := (vonMangoldt_eq_lamBase (m := q.1) (by have := hq.2; omega)).2 (by rw [hlam]; exact hs.2.1)
      rw [hlam] at hl h2 hlt; rw [hl]; exact (logLo_le_log_le_logHi h2 hlt).2
  rw [hrange_split, hico_split, happ.1, happ.2.1, hsw1, hsw2]
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, add_div, add_div, add_div, add_div]
  exact ⟨by linarith [hinv_lo, hprime_bnds.1, hpp_bnds.1], by linarith [hinv_hi, hprime_bnds.2, hpp_bnds.2]⟩

private lemma smallRange_sound : ∀ stepLen len blk pps, stepLen = 210 → blk + len ≤ 33 → checkSmallRange stepLen blk len pps = true →
    pps.Pairwise (fun a b => a.1 < b.1) → (∀ q ∈ pps, blk * 210 ≤ q.1) →
    (∀ q ∈ pps, ppBase q.1 = q.2 ∧ q.2 ≠ 0 ∧ isPrimeTbl q.1 = false) →
    (∀ m, blk * 210 ≤ m → m < (blk + len) * 210 → ppBase m ≠ 0 → (m, ppBase m) ∈ pps) →
    (psiLoPrefix blk : ℝ) / 1000000 ≤ ∑ m ∈ Finset.range (blk * 210), Λ m →
    ∑ m ∈ Finset.range (blk * 210), Λ m ≤ (psiHiPrefix blk : ℝ) / 1000000 →
    ((psiLoPrefix (blk + len) : ℝ) / 1000000 ≤ ∑ m ∈ Finset.range ((blk + len) * 210), Λ m ∧
     ∑ m ∈ Finset.range ((blk + len) * 210), Λ m ≤ (psiHiPrefix (blk + len) : ℝ) / 1000000 ∧
     ∀ n, blk * 210 ≤ n → n < (blk + len) * 210 →
       (968 : ℝ) / 1000 * ((n + 1 : ℕ) : ℝ) - 46 / 10 ≤ ψ n ∧ ψ n ≤ (1032 : ℝ) / 1000 * (n : ℝ) + 85 / 100) := by
  intro stepLen len; induction len with
  | zero => intro blk pps _ _ _ _ _ _ _ hlo hhi; exact ⟨by simpa using hlo, by simpa using hhi, fun n h1 h2 => by omega⟩
  | succ k ih =>
    intro blk pps hstepLen hle hchk hpw hge hsnd hcmp hlo hhi
    unfold checkSmallRange at hchk
    generalize hst : sweepSmall stepLen (blk * 210) (blockMask210 blk) (psiLoPrefix blk) (psiHiPrefix blk) pps = opt at hchk
    cases opt with
    | none => simp at hchk
    | some res =>
      rcases res with ⟨slo', shi', pps'⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      have hs := sweepSmall_sound (blk := blk) (len := stepLen) (r := 0) (mask := blockMask210 blk) (by omega) (by omega) (by simp) hpw
        (by simpa using hge) hsnd (fun m h1 h2 => hcmp m (by omega) (by omega))
        (by rw [Nat.add_zero]; exact hst) (by simpa using hlo) (by simpa using hhi)
      clear hst
      obtain ⟨hlo1, hhi1, hpw', hge', hsub', hsup', hbnd0⟩ := hs
      rw [hchk.1.1] at hlo1; rw [hchk.1.2] at hhi1
      have hmul : blk * 210 + 0 + stepLen = (blk + 1) * 210 := by omega
      rw [hmul] at hlo1 hhi1 hge' hsup'
      obtain ⟨hlo2, hhi2, hbnd1⟩ := ih (blk + 1) pps' hstepLen (by omega) hchk.2 hpw' hge'
        (fun q hq => hsnd q (hsub' q hq))
        (fun m h1 h2 hpp => hsup' (m, ppBase m) (hcmp m (by omega) (by omega) hpp) h1) hlo1 hhi1
      have hadd : blk + 1 + k = blk + (k + 1) := by omega
      rw [hadd] at hlo2 hhi2 hbnd1
      refine ⟨hlo2, hhi2, fun n h1 h2 => ?_⟩
      by_cases hlt : n < (blk + 1) * 210
      · exact hbnd0 n (by omega) (by omega)
      · exact hbnd1 n (by omega) h2

set_option maxRecDepth 2000 in
private lemma largeRange_sound : ∀ len blk pps, 33 ≤ blk → blk + len ≤ 313 → checkLargeRange blk len pps = true →
    pps.Pairwise (fun a b => a.1 < b.1) → (∀ q ∈ pps, blk * 210 ≤ q.1) →
    (∀ q ∈ pps, ppBase q.1 = q.2 ∧ q.2 ≠ 0 ∧ isPrimeTbl q.1 = false) →
    (∀ m, blk * 210 ≤ m → m < min ((blk + len) * 210) 65536 → ppBase m ≠ 0 → (m, ppBase m) ∈ pps) →
    (psiLoPrefix blk : ℝ) / 1000000 ≤ ∑ m ∈ Finset.range (blk * 210), Λ m →
    ∑ m ∈ Finset.range (blk * 210), Λ m ≤ (psiHiPrefix blk : ℝ) / 1000000 →
    ((blk + len < 313 → (psiLoPrefix (blk + len) : ℝ) / 1000000 ≤ ∑ m ∈ Finset.range ((blk + len) * 210), Λ m ∧
       ∑ m ∈ Finset.range ((blk + len) * 210), Λ m ≤ (psiHiPrefix (blk + len) : ℝ) / 1000000) ∧
     ∀ n, blk * 210 ≤ n → n < min ((blk + len) * 210) 65536 →
       (968 : ℝ) / 1000 * ((n + 1 : ℕ) : ℝ) - 46 / 10 ≤ ψ n ∧ ψ n ≤ (1032 : ℝ) / 1000 * (n : ℝ) + 85 / 100) := by
  intro len; induction len with
  | zero => intro blk pps _ _ _ _ _ _ _ hlo hhi; exact ⟨fun _ => ⟨by simpa using hlo, by simpa using hhi⟩, fun n h1 h2 => by omega⟩
  | succ k ih =>
    intro blk pps h33 hle hchk hpw hge hsnd hcmp hlo hhi
    unfold checkLargeRange at hchk; dsimp only at hchk
    obtain ⟨hlo1, hhi1⟩ := largeBlk_sound h33 (by omega) hpw hge hsnd (fun m h1 h2 => hcmp m h1 (by omega)) hlo hhi
    have happ := addPPBlk_spec (if blk * 210 + 210 ≤ 65536 then blk * 210 + 210 else 65536) pps
      (sumWheel (blk * 210) wheelSteps (blockMask210 blk) (psiLoPrefix blk) (psiHiPrefix blk)).1
      (sumWheel (blk * 210) wheelSteps (blockMask210 blk) (psiLoPrefix blk) (psiHiPrefix blk)).2 hpw
    generalize hhi_def : (if blk * 210 + 210 ≤ 65536 then blk * 210 + 210 else 65536) = hiLim at hchk hlo1 hhi1 happ
    generalize hp1 : sumWheel (blk * 210) wheelSteps (blockMask210 blk) (psiLoPrefix blk) (psiHiPrefix blk) = p1 at hchk hlo1 hhi1 happ
    generalize hp2 : addPPBlk hiLim pps p1.1 p1.2 = p2 at hchk hlo1 hhi1 happ
    clear hp1 hp2
    have hhi_le : hiLim ≤ 65536 := by rw [← hhi_def]; split_ifs <;> omega
    have hbase_le : blk * 210 ≤ hiLim := by rw [← hhi_def]; split_ifs <;> omega
    by_cases hcond : (968000 * hiLim ≤ psiLoPrefix blk + 4600000 && p2.2.1 ≤ 1032000 * (blk * 210) + 850000 &&
        (if blk == 312 then true else p2.1 == psiLoPrefix (blk + 1) && p2.2.1 == psiHiPrefix (blk + 1))) = true
    · simp only [hcond, ↓reduceIte] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hbnd0 : ∀ n, blk * 210 ≤ n → n < hiLim →
          (968 : ℝ) / 1000 * ((n + 1 : ℕ) : ℝ) - 46 / 10 ≤ ψ n ∧ ψ n ≤ (1032 : ℝ) / 1000 * (n : ℝ) + 85 / 100 := by
        intro n hn1 hn2
        have hpsi_eq : ψ (n : ℝ) = ∑ m ∈ Finset.range (n + 1), Λ m := by
          rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]; refine sum_congr ?_ (fun _ _ => rfl); ext m; simp
        have hmono1 : ∑ m ∈ Finset.range (blk * 210), Λ m ≤ ∑ m ∈ Finset.range (n + 1), Λ m :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        have hmono2 : ∑ m ∈ Finset.range (n + 1), Λ m ≤ ∑ m ∈ Finset.range hiLim, Λ m :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        have h1R : (968000 : ℝ) * (hiLim : ℝ) ≤ (psiLoPrefix blk : ℝ) + 4600000 := by exact_mod_cast hcond.1.1
        have h2R : (p2.2.1 : ℝ) ≤ 1032000 * ((blk * 210 : ℕ) : ℝ) + 850000 := by exact_mod_cast hcond.1.2
        have hn_le : ((n + 1 : ℕ) : ℝ) ≤ (hiLim : ℝ) := by exact_mod_cast (show n + 1 ≤ hiLim by omega)
        have hb_le : ((blk * 210 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        rw [hpsi_eq]; exact ⟨by linarith, by linarith⟩
      by_cases h312 : blk = 312
      · have hk0 : k = 0 := by omega
        subst hk0; subst h312
        have hhi312 : hiLim = 65536 := by rw [← hhi_def]; norm_num
        refine ⟨fun h => by omega, fun n h1 h2 => hbnd0 n h1 (by omega)⟩
      · have hpre := hcond.2
        simp only [beq_iff_eq, h312, ↓reduceIte, Bool.and_eq_true] at hpre
        have hhi_eq : hiLim = (blk + 1) * 210 := by rw [← hhi_def]; split_ifs <;> omega
        rw [hpre.1, hhi_eq] at hlo1
        rw [hpre.2, hhi_eq] at hhi1
        have hpps'_eq : p2.2.2 = pps.filter (fun q => decide (hiLim ≤ q.1)) := happ.2.2
        have hpw' : p2.2.2.Pairwise (fun a b => a.1 < b.1) := by rw [hpps'_eq]; exact hpw.filter _
        have hge' : ∀ q ∈ p2.2.2, (blk + 1) * 210 ≤ q.1 := by
          intro q hq; rw [hpps'_eq, List.mem_filter] at hq; simp only [decide_eq_true_eq] at hq; omega
        have hsnd' : ∀ q ∈ p2.2.2, ppBase q.1 = q.2 ∧ q.2 ≠ 0 ∧ isPrimeTbl q.1 = false := by
          intro q hq; rw [hpps'_eq, List.mem_filter] at hq; exact hsnd q hq.1
        have hcmp' : ∀ m, (blk + 1) * 210 ≤ m → m < min ((blk + 1 + k) * 210) 65536 → ppBase m ≠ 0 → (m, ppBase m) ∈ p2.2.2 := by
          intro m hm1 hm2 hpp; rw [hpps'_eq, List.mem_filter]
          have hm2' : m < min ((blk + (k + 1)) * 210) 65536 := by rwa [show blk + (k + 1) = blk + 1 + k by omega]
          refine ⟨hcmp m (by omega) hm2' hpp, ?_⟩
          simp only [decide_eq_true_eq]; omega
        obtain ⟨hpref_next, hbnd_next⟩ := ih (blk + 1) p2.2.2 (by omega) (by omega) hchk hpw' hge' hsnd' hcmp' hlo1 hhi1
        have hadd : blk + 1 + k = blk + (k + 1) := by omega
        rw [hadd] at hpref_next hbnd_next
        refine ⟨hpref_next, fun n h1 h2 => ?_⟩
        by_cases hlt : n < hiLim
        · exact hbnd0 n h1 hlt
        · exact hbnd_next n (by omega) h2
    · have hbf := Bool.eq_false_iff.mpr hcond; simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hchk

private lemma psi_base_bounds {x : ℝ} (hx0 : 0 ≤ x) (hxlt : x < 65536) :
    (968 : ℝ) / 1000 * x - 46 / 10 ≤ ψ x ∧ ψ x ≤ (1032 : ℝ) / 1000 * x + 85 / 100 := by
  have hpp_0 : (∀ q ∈ ppChunk_0, ppBase q.1 = q.2 ∧ q.2 ≠ 0 ∧ isPrimeTbl q.1 = false) ∧
      (∀ m, 0 ≤ m → m < 3570 → ppBase m ≠ 0 → (m, ppBase m) ∈ ppChunk_0) := by
    refine ppChunk_in_range (lo := 0) (hi := 3570)
      (fun q hq => by unfold ppAll; simp [hq]) (fun q hq h1 h2 => ?_)
    have hmem : ppAll.all (fun p => if 0 ≤ p.1 && p.1 < 3570 then decide (p ∈ ppChunk_0) else true) = true := by decide +kernel
    have hq' := (List.all_eq_true.mp hmem) q hq
    simp only [show (0 ≤ q.1 && q.1 < 3570) = true by simp [h1, h2], ↓reduceIte, decide_eq_true_eq] at hq'; exact hq'
  have hpp_1 : (∀ q ∈ ppChunk_1, ppBase q.1 = q.2 ∧ q.2 ≠ 0 ∧ isPrimeTbl q.1 = false) ∧
      (∀ m, 3570 ≤ m → m < 6930 → ppBase m ≠ 0 → (m, ppBase m) ∈ ppChunk_1) := by
    refine ppChunk_in_range (lo := 3570) (hi := 6930)
      (fun q hq => by unfold ppAll; simp [hq]) (fun q hq h1 h2 => ?_)
    have hmem : ppAll.all (fun p => if 3570 ≤ p.1 && p.1 < 6930 then decide (p ∈ ppChunk_1) else true) = true := by decide +kernel
    have hq' := (List.all_eq_true.mp hmem) q hq
    simp only [show (3570 ≤ q.1 && q.1 < 6930) = true by simp [h1, h2], ↓reduceIte, decide_eq_true_eq] at hq'; exact hq'
  have hpp_2 : (∀ q ∈ ppChunk_2, ppBase q.1 = q.2 ∧ q.2 ≠ 0 ∧ isPrimeTbl q.1 = false) ∧
      (∀ m, 6930 ≤ m → m < 15330 → ppBase m ≠ 0 → (m, ppBase m) ∈ ppChunk_2) := by
    refine ppChunk_in_range (lo := 6930) (hi := 15330)
      (fun q hq => by unfold ppAll; simp [hq]) (fun q hq h1 h2 => ?_)
    have hmem : ppAll.all (fun p => if 6930 ≤ p.1 && p.1 < 15330 then decide (p ∈ ppChunk_2) else true) = true := by decide +kernel
    have hq' := (List.all_eq_true.mp hmem) q hq
    simp only [show (6930 ≤ q.1 && q.1 < 15330) = true by simp [h1, h2], ↓reduceIte, decide_eq_true_eq] at hq'; exact hq'
  have hpp_3 : (∀ q ∈ ppChunk_3, ppBase q.1 = q.2 ∧ q.2 ≠ 0 ∧ isPrimeTbl q.1 = false) ∧
      (∀ m, 15330 ≤ m → m < 23730 → ppBase m ≠ 0 → (m, ppBase m) ∈ ppChunk_3) := by
    refine ppChunk_in_range (lo := 15330) (hi := 23730)
      (fun q hq => by unfold ppAll; simp [hq]) (fun q hq h1 h2 => ?_)
    have hmem : ppAll.all (fun p => if 15330 ≤ p.1 && p.1 < 23730 then decide (p ∈ ppChunk_3) else true) = true := by decide +kernel
    have hq' := (List.all_eq_true.mp hmem) q hq
    simp only [show (15330 ≤ q.1 && q.1 < 23730) = true by simp [h1, h2], ↓reduceIte, decide_eq_true_eq] at hq'; exact hq'
  have hpp_4 : (∀ q ∈ ppChunk_4, ppBase q.1 = q.2 ∧ q.2 ≠ 0 ∧ isPrimeTbl q.1 = false) ∧
      (∀ m, 23730 ≤ m → m < 32130 → ppBase m ≠ 0 → (m, ppBase m) ∈ ppChunk_4) := by
    refine ppChunk_in_range (lo := 23730) (hi := 32130)
      (fun q hq => by unfold ppAll; simp [hq]) (fun q hq h1 h2 => ?_)
    have hmem : ppAll.all (fun p => if 23730 ≤ p.1 && p.1 < 32130 then decide (p ∈ ppChunk_4) else true) = true := by decide +kernel
    have hq' := (List.all_eq_true.mp hmem) q hq
    simp only [show (23730 ≤ q.1 && q.1 < 32130) = true by simp [h1, h2], ↓reduceIte, decide_eq_true_eq] at hq'; exact hq'
  have hpp_5 : (∀ q ∈ ppChunk_5, ppBase q.1 = q.2 ∧ q.2 ≠ 0 ∧ isPrimeTbl q.1 = false) ∧
      (∀ m, 32130 ≤ m → m < 40530 → ppBase m ≠ 0 → (m, ppBase m) ∈ ppChunk_5) := by
    refine ppChunk_in_range (lo := 32130) (hi := 40530)
      (fun q hq => by unfold ppAll; simp [hq]) (fun q hq h1 h2 => ?_)
    have hmem : ppAll.all (fun p => if 32130 ≤ p.1 && p.1 < 40530 then decide (p ∈ ppChunk_5) else true) = true := by decide +kernel
    have hq' := (List.all_eq_true.mp hmem) q hq
    simp only [show (32130 ≤ q.1 && q.1 < 40530) = true by simp [h1, h2], ↓reduceIte, decide_eq_true_eq] at hq'; exact hq'
  have hpp_6 : (∀ q ∈ ppChunk_6, ppBase q.1 = q.2 ∧ q.2 ≠ 0 ∧ isPrimeTbl q.1 = false) ∧
      (∀ m, 40530 ≤ m → m < 48930 → ppBase m ≠ 0 → (m, ppBase m) ∈ ppChunk_6) := by
    refine ppChunk_in_range (lo := 40530) (hi := 48930)
      (fun q hq => by unfold ppAll; simp [hq]) (fun q hq h1 h2 => ?_)
    have hmem : ppAll.all (fun p => if 40530 ≤ p.1 && p.1 < 48930 then decide (p ∈ ppChunk_6) else true) = true := by decide +kernel
    have hq' := (List.all_eq_true.mp hmem) q hq
    simp only [show (40530 ≤ q.1 && q.1 < 48930) = true by simp [h1, h2], ↓reduceIte, decide_eq_true_eq] at hq'; exact hq'
  have hpp_7 : (∀ q ∈ ppChunk_7, ppBase q.1 = q.2 ∧ q.2 ≠ 0 ∧ isPrimeTbl q.1 = false) ∧
      (∀ m, 48930 ≤ m → m < 57330 → ppBase m ≠ 0 → (m, ppBase m) ∈ ppChunk_7) := by
    refine ppChunk_in_range (lo := 48930) (hi := 57330)
      (fun q hq => by unfold ppAll; simp [hq]) (fun q hq h1 h2 => ?_)
    have hmem : ppAll.all (fun p => if 48930 ≤ p.1 && p.1 < 57330 then decide (p ∈ ppChunk_7) else true) = true := by decide +kernel
    have hq' := (List.all_eq_true.mp hmem) q hq
    simp only [show (48930 ≤ q.1 && q.1 < 57330) = true by simp [h1, h2], ↓reduceIte, decide_eq_true_eq] at hq'; exact hq'
  have hpp_8 : (∀ q ∈ ppChunk_8, ppBase q.1 = q.2 ∧ q.2 ≠ 0 ∧ isPrimeTbl q.1 = false) ∧
      (∀ m, 57330 ≤ m → m < 65730 → ppBase m ≠ 0 → (m, ppBase m) ∈ ppChunk_8) := by
    refine ppChunk_in_range (lo := 57330) (hi := 65730)
      (fun q hq => by unfold ppAll; simp [hq]) (fun q hq h1 h2 => ?_)
    have hmem : ppAll.all (fun p => if 57330 ≤ p.1 && p.1 < 65730 then decide (p ∈ ppChunk_8) else true) = true := by decide +kernel
    have hq' := (List.all_eq_true.mp hmem) q hq
    simp only [show (57330 ≤ q.1 && q.1 < 65730) = true by simp [h1, h2], ↓reduceIte, decide_eq_true_eq] at hq'; exact hq'
  have hpre0 : (psiLoPrefix 0 : ℝ) / 1000000 ≤ ∑ m ∈ Finset.range (0 * 210), Λ m ∧
      ∑ m ∈ Finset.range (0 * 210), Λ m ≤ (psiHiPrefix 0 : ℝ) / 1000000 := by simp [psiPrefix_zero.1, psiPrefix_zero.2]
  have hge_0 : ∀ q ∈ ppChunk_0, 0 * 210 ≤ q.1 := fun q hq => decide_eq_true_eq.mp ((List.all_eq_true.mp (show ppChunk_0.all (fun p => decide (0 * 210 ≤ p.1)) = true by decide)) q hq)
  obtain ⟨hlo_1, hhi_1, hbnd_0⟩ := smallRange_sound 210 17 0 ppChunk_0 rfl (by omega) checkPsi_0.down (isStrictInc_pairwise Prod.fst ppChunk_0 (by decide)) hge_0 hpp_0.1 hpp_0.2 hpre0.1 hpre0.2
  have hpre1 : (psiLoPrefix 17 : ℝ) / 1000000 ≤ ∑ m ∈ Finset.range (17 * 210), Λ m ∧ ∑ m ∈ Finset.range (17 * 210), Λ m ≤ (psiHiPrefix 17 : ℝ) / 1000000 := ⟨hlo_1, hhi_1⟩
  have hge_1 : ∀ q ∈ ppChunk_1, 17 * 210 ≤ q.1 := fun q hq => decide_eq_true_eq.mp ((List.all_eq_true.mp (show ppChunk_1.all (fun p => decide (17 * 210 ≤ p.1)) = true by decide)) q hq)
  obtain ⟨hlo_2, hhi_2, hbnd_1⟩ := smallRange_sound 210 16 17 ppChunk_1 rfl (by omega) checkPsi_1.down (isStrictInc_pairwise Prod.fst ppChunk_1 (by decide)) hge_1 hpp_1.1 hpp_1.2 hpre1.1 hpre1.2
  have hpre2 : (psiLoPrefix 33 : ℝ) / 1000000 ≤ ∑ m ∈ Finset.range (33 * 210), Λ m ∧ ∑ m ∈ Finset.range (33 * 210), Λ m ≤ (psiHiPrefix 33 : ℝ) / 1000000 := ⟨hlo_2, hhi_2⟩
  have hge_2 : ∀ q ∈ ppChunk_2, 33 * 210 ≤ q.1 := fun q hq => decide_eq_true_eq.mp ((List.all_eq_true.mp (show ppChunk_2.all (fun p => decide (33 * 210 ≤ p.1)) = true by decide)) q hq)
  obtain ⟨hpref_3, hbnd_2⟩ := largeRange_sound 40 33 ppChunk_2 (by omega) (by omega) checkPsi_2.down (isStrictInc_pairwise Prod.fst ppChunk_2 (by decide)) hge_2 hpp_2.1 (fun m h1 h2 => hpp_2.2 m h1 (by omega)) hpre2.1 hpre2.2
  have hpre3 : (psiLoPrefix 73 : ℝ) / 1000000 ≤ ∑ m ∈ Finset.range (73 * 210), Λ m ∧ ∑ m ∈ Finset.range (73 * 210), Λ m ≤ (psiHiPrefix 73 : ℝ) / 1000000 := hpref_3 (by omega)
  have hge_3 : ∀ q ∈ ppChunk_3, 73 * 210 ≤ q.1 := fun q hq => decide_eq_true_eq.mp ((List.all_eq_true.mp (show ppChunk_3.all (fun p => decide (73 * 210 ≤ p.1)) = true by decide)) q hq)
  obtain ⟨hpref_4, hbnd_3⟩ := largeRange_sound 40 73 ppChunk_3 (by omega) (by omega) checkPsi_3.down (isStrictInc_pairwise Prod.fst ppChunk_3 (by decide)) hge_3 hpp_3.1 (fun m h1 h2 => hpp_3.2 m h1 (by omega)) hpre3.1 hpre3.2
  have hpre4 : (psiLoPrefix 113 : ℝ) / 1000000 ≤ ∑ m ∈ Finset.range (113 * 210), Λ m ∧ ∑ m ∈ Finset.range (113 * 210), Λ m ≤ (psiHiPrefix 113 : ℝ) / 1000000 := hpref_4 (by omega)
  have hge_4 : ∀ q ∈ ppChunk_4, 113 * 210 ≤ q.1 := fun q hq => decide_eq_true_eq.mp ((List.all_eq_true.mp (show ppChunk_4.all (fun p => decide (113 * 210 ≤ p.1)) = true by decide)) q hq)
  obtain ⟨hpref_5, hbnd_4⟩ := largeRange_sound 40 113 ppChunk_4 (by omega) (by omega) checkPsi_4.down (isStrictInc_pairwise Prod.fst ppChunk_4 (by decide)) hge_4 hpp_4.1 (fun m h1 h2 => hpp_4.2 m h1 (by omega)) hpre4.1 hpre4.2
  have hpre5 : (psiLoPrefix 153 : ℝ) / 1000000 ≤ ∑ m ∈ Finset.range (153 * 210), Λ m ∧ ∑ m ∈ Finset.range (153 * 210), Λ m ≤ (psiHiPrefix 153 : ℝ) / 1000000 := hpref_5 (by omega)
  have hge_5 : ∀ q ∈ ppChunk_5, 153 * 210 ≤ q.1 := fun q hq => decide_eq_true_eq.mp ((List.all_eq_true.mp (show ppChunk_5.all (fun p => decide (153 * 210 ≤ p.1)) = true by decide)) q hq)
  obtain ⟨hpref_6, hbnd_5⟩ := largeRange_sound 40 153 ppChunk_5 (by omega) (by omega) checkPsi_5.down (isStrictInc_pairwise Prod.fst ppChunk_5 (by decide)) hge_5 hpp_5.1 (fun m h1 h2 => hpp_5.2 m h1 (by omega)) hpre5.1 hpre5.2
  have hpre6 : (psiLoPrefix 193 : ℝ) / 1000000 ≤ ∑ m ∈ Finset.range (193 * 210), Λ m ∧ ∑ m ∈ Finset.range (193 * 210), Λ m ≤ (psiHiPrefix 193 : ℝ) / 1000000 := hpref_6 (by omega)
  have hge_6 : ∀ q ∈ ppChunk_6, 193 * 210 ≤ q.1 := fun q hq => decide_eq_true_eq.mp ((List.all_eq_true.mp (show ppChunk_6.all (fun p => decide (193 * 210 ≤ p.1)) = true by decide)) q hq)
  obtain ⟨hpref_7, hbnd_6⟩ := largeRange_sound 40 193 ppChunk_6 (by omega) (by omega) checkPsi_6.down (isStrictInc_pairwise Prod.fst ppChunk_6 (by decide)) hge_6 hpp_6.1 (fun m h1 h2 => hpp_6.2 m h1 (by omega)) hpre6.1 hpre6.2
  have hpre7 : (psiLoPrefix 233 : ℝ) / 1000000 ≤ ∑ m ∈ Finset.range (233 * 210), Λ m ∧ ∑ m ∈ Finset.range (233 * 210), Λ m ≤ (psiHiPrefix 233 : ℝ) / 1000000 := hpref_7 (by omega)
  have hge_7 : ∀ q ∈ ppChunk_7, 233 * 210 ≤ q.1 := fun q hq => decide_eq_true_eq.mp ((List.all_eq_true.mp (show ppChunk_7.all (fun p => decide (233 * 210 ≤ p.1)) = true by decide)) q hq)
  obtain ⟨hpref_8, hbnd_7⟩ := largeRange_sound 40 233 ppChunk_7 (by omega) (by omega) checkPsi_7.down (isStrictInc_pairwise Prod.fst ppChunk_7 (by decide)) hge_7 hpp_7.1 (fun m h1 h2 => hpp_7.2 m h1 (by omega)) hpre7.1 hpre7.2
  have hpre8 : (psiLoPrefix 273 : ℝ) / 1000000 ≤ ∑ m ∈ Finset.range (273 * 210), Λ m ∧ ∑ m ∈ Finset.range (273 * 210), Λ m ≤ (psiHiPrefix 273 : ℝ) / 1000000 := hpref_8 (by omega)
  have hge_8 : ∀ q ∈ ppChunk_8, 273 * 210 ≤ q.1 := fun q hq => decide_eq_true_eq.mp ((List.all_eq_true.mp (show ppChunk_8.all (fun p => decide (273 * 210 ≤ p.1)) = true by decide)) q hq)
  obtain ⟨hpref_9, hbnd_8⟩ := largeRange_sound 40 273 ppChunk_8 (by omega) (by omega) checkPsi_8.down (isStrictInc_pairwise Prod.fst ppChunk_8 (by decide)) hge_8 hpp_8.1 (fun m h1 h2 => hpp_8.2 m h1 (by omega)) hpre8.1 hpre8.2
  set n := ⌊x⌋₊
  have hnlt : n < 65536 := (Nat.floor_lt hx0).mpr hxlt
  have hbnd : (968 : ℝ) / 1000 * ((n + 1 : ℕ) : ℝ) - 46 / 10 ≤ ψ n ∧ ψ n ≤ (1032 : ℝ) / 1000 * (n : ℝ) + 85 / 100 := by
    if h0 : n < 3570 then exact hbnd_0 n (by omega) (by omega)
    else
    if h1 : n < 6930 then exact hbnd_1 n (by omega) (by omega)
    else
    if h2 : n < 15330 then exact hbnd_2 n (by omega) (by omega)
    else
    if h3 : n < 23730 then exact hbnd_3 n (by omega) (by omega)
    else
    if h4 : n < 32130 then exact hbnd_4 n (by omega) (by omega)
    else
    if h5 : n < 40530 then exact hbnd_5 n (by omega) (by omega)
    else
    if h6 : n < 48930 then exact hbnd_6 n (by omega) (by omega)
    else
    if h7 : n < 57330 then exact hbnd_7 n (by omega) (by omega)
    else
    exact hbnd_8 n (by omega) (by omega)
  rw [Chebyshev.psi_eq_psi_coe_floor]
  have hfl1 : (n : ℝ) ≤ x := Nat.floor_le hx0
  have hfl2 : x < ((n + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one x
  exact ⟨by linarith [hbnd.1], by linarith [hbnd.2]⟩

/-! ## Section 4: Diamond-Erdős `N = 46` strong induction for all `x ≥ 0` -/

private noncomputable def Tfun (x : ℝ) : ℝ := ∑ m ∈ Icc 1 ⌊x⌋₊, Real.log m

private lemma Tfun_eq_sum_vonMangoldt {x : ℝ} (_hx : 0 ≤ x) :
    Tfun x = ∑ d ∈ Ioc 0 ⌊x⌋₊, (⌊x / (d : ℝ)⌋₊ : ℝ) * Λ d := by
  unfold Tfun
  have h1 : (∑ m ∈ Icc 1 ⌊x⌋₊, Real.log (m : ℝ)) = ∑ m ∈ Ioc 0 ⌊x⌋₊, ∑ d ∈ m.divisors, Λ d := by
    have hset : Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ := by ext m; simp; omega
    rw [hset]; refine sum_congr rfl fun m _ => (ArithmeticFunction.vonMangoldt_sum).symm
  rw [h1]
  have h2 : (∑ m ∈ Ioc 0 ⌊x⌋₊, ∑ d ∈ m.divisors, Λ d) =
      ∑ m ∈ Ioc 0 ⌊x⌋₊, ∑ d ∈ Ioc 0 ⌊x⌋₊, if d ∣ m then Λ d else 0 := by
    refine sum_congr rfl fun m hm => ?_
    obtain ⟨hm0, hmle⟩ := mem_Ioc.mp hm
    rw [← sum_filter]; refine sum_congr ?_ (fun _ _ => rfl)
    ext d; simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
    exact ⟨fun ⟨hd, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd hm0, (Nat.le_of_dvd hm0 hd).trans hmle⟩, hd⟩,
           fun ⟨_, hd⟩ => ⟨hd, by omega⟩⟩
  rw [h2, sum_comm]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨hd0, _⟩ := mem_Ioc.mp hd
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  congr 1
  have hcard : ((Ioc 0 ⌊x⌋₊).filter (fun m => d ∣ m)).card = ⌊x⌋₊ / d := by
    have hbij : ((Ioc 0 ⌊x⌋₊).filter (fun m => d ∣ m)).card = (Finset.range (⌊x⌋₊ / d)).card := by
      refine Finset.card_bij (fun m _ => m / d - 1) ?_ ?_ ?_
      · intro m hm; simp only [mem_filter, mem_Ioc, mem_range] at hm ⊢
        have hpos : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd hm.1.1 hm.2) hd0
        have hle : m / d ≤ ⌊x⌋₊ / d := Nat.div_le_div_right hm.1.2
        omega
      · intro m1 hm1 m2 hm2 heq
        have hd1 := (mem_filter.mp hm1).2; have hd2 := (mem_filter.mp hm2).2
        have hp1 : 1 ≤ m1 / d := Nat.div_pos (Nat.le_of_dvd (mem_Ioc.mp (mem_filter.mp hm1).1).1 hd1) hd0
        have hp2 : 1 ≤ m2 / d := Nat.div_pos (Nat.le_of_dvd (mem_Ioc.mp (mem_filter.mp hm2).1).1 hd2) hd0
        have hdiv : m1 / d = m2 / d := by omega
        rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, hdiv]
      · intro k hk; have hklt := mem_range.mp hk
        refine ⟨d * (k + 1), mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hd0 (by omega), ?_⟩, dvd_mul_right d (k + 1)⟩, by rw [Nat.mul_div_cancel_left (k + 1) hd0]; omega⟩
        exact (Nat.le_div_iff_mul_le hd0).1 (by omega : k + 1 ≤ ⌊x⌋₊ / d) |> fun h => by rwa [mul_comm] at h
    rw [hbij, Finset.card_range]
  rw [hcard, Nat.floor_div_natCast]

private lemma stirling_nat_upper : ∀ k : ℕ, 1 ≤ k →
    Tfun (k : ℝ) ≤ (k : ℝ) * Real.log k - k + Real.log k / 2 + 1 := by
  intro k hk; induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [Tfun]
    | succ m =>
      set j := m + 1
      have hj : 1 ≤ j := by omega
      have hih := ih hj
      have hT : Tfun ((j + 1 : ℕ) : ℝ) = Tfun (j : ℝ) + Real.log ((j + 1 : ℕ) : ℝ) := by
        unfold Tfun; simp only [Nat.floor_natCast, Finset.sum_Icc_succ_top (by omega : 1 ≤ j + 1)]
      rw [hT]
      set v : ℝ := 1 / (2 * (j : ℝ) + 1)
      have hv0 : 0 ≤ v := by positivity
      have hv1 : v ≤ 1 / 3 := by dsimp [v]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [show (1 : ℝ) ≤ j by exact_mod_cast hj]
      have hlb := (log_ratio_bounds hv0 hv1).1
      have hrat : (1 + v) / (1 - v) = ((j + 1 : ℕ) : ℝ) / j := by
        dsimp [v]; push_cast
        have : (j : ℝ) ≠ 0 := by positivity
        have : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
        field_simp; ring
      rw [hrat, Real.log_div (by positivity) (by positivity)] at hlb
      have h1 : 1 ≤ ((j : ℝ) + 1 / 2) * (Real.log ((j + 1 : ℕ) : ℝ) - Real.log j) := by
        have hpos : 0 < (j : ℝ) + 1 / 2 := by positivity
        have h2 : 2 * v * ((j : ℝ) + 1 / 2) = 1 := by dsimp [v]; field_simp
        have h3 : 2 * v ≤ Real.log ((j + 1 : ℕ) : ℝ) - Real.log j := by linarith [show (0 : ℝ) ≤ 2 * v ^ 3 / 3 by positivity]
        nlinarith
      push_cast at h1 ⊢; linarith

private lemma stirling_nat_lower : ∀ k : ℕ, 1 ≤ k →
    (k : ℝ) * Real.log k - k + Real.log k / 2 + 1 / 2 + 1 / (4 * (k : ℝ)) ≤ Tfun (k : ℝ) := by
  intro k hk; induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [Tfun]; norm_num
    | succ m =>
      set j := m + 1
      have hj : 1 ≤ j := by omega
      have hih := ih hj
      have hT : Tfun ((j + 1 : ℕ) : ℝ) = Tfun (j : ℝ) + Real.log ((j + 1 : ℕ) : ℝ) := by
        unfold Tfun; simp only [Nat.floor_natCast, Finset.sum_Icc_succ_top (by omega : 1 ≤ j + 1)]
      rw [hT]
      set v : ℝ := 1 / (2 * (j : ℝ) + 1)
      have hv0 : 0 ≤ v := by positivity
      have hv1 : v ≤ 1 / 3 := by dsimp [v]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [show (1 : ℝ) ≤ j by exact_mod_cast hj]
      have hub := (log_ratio_bounds hv0 hv1).2
      have hrat : (1 + v) / (1 - v) = ((j + 1 : ℕ) : ℝ) / j := by
        dsimp [v]; push_cast
        have : (j : ℝ) ≠ 0 := by positivity
        have : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
        field_simp; ring
      rw [hrat, Real.log_div (by positivity) (by positivity)] at hub
      have h1 : ((j : ℝ) + 1 / 2) * (Real.log ((j + 1 : ℕ) : ℝ) - Real.log j) - 1 ≤ 1 / (4 * (j : ℝ)) - 1 / (4 * ((j + 1 : ℕ) : ℝ)) := by
        have hpos : 0 < (j : ℝ) + 1 / 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hub hpos.le
        have h2 : ((j : ℝ) + 1 / 2) * (2 * v + 2 * v ^ 3 / 3 + v ^ 5) - 1 = v ^ 2 / 3 + v ^ 4 / 2 := by
          dsimp [v]
          have : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
          field_simp; ring
        have h3 : v ^ 2 / 3 + v ^ 4 / 2 ≤ 1 / (4 * (j : ℝ)) - 1 / (4 * ((j + 1 : ℕ) : ℝ)) := by
          have hrhs : 1 / (4 * (j : ℝ)) - 1 / (4 * ((j + 1 : ℕ) : ℝ)) = 1 / (4 * (j : ℝ) * ((j : ℝ) + 1)) := by
            push_cast
            have : (j : ℝ) ≠ 0 := by positivity
            have : (j : ℝ) + 1 ≠ 0 := by positivity
            field_simp; ring
          rw [hrhs]; dsimp [v]
          have hden1 : 0 < (2 * (j : ℝ) + 1) ^ 4 := by positivity
          have hden2 : 0 < 4 * (j : ℝ) * ((j : ℝ) + 1) := by positivity
          have hrew : (1 / (2 * (j : ℝ) + 1)) ^ 2 / 3 + (1 / (2 * (j : ℝ) + 1)) ^ 4 / 2 =
              (2 * (2 * (j : ℝ) + 1) ^ 2 + 3) / (6 * (2 * (j : ℝ) + 1) ^ 4) := by field_simp; ring
          rw [hrew, div_le_div_iff₀ (by positivity) hden2]
          nlinarith [show (1 : ℝ) ≤ j by exact_mod_cast hj]
        linarith
      push_cast at h1 ⊢; linarith

private lemma stirling_real_bounds {x : ℝ} (hx : 1 ≤ x) :
    x * Real.log x - x - Real.log x / 2 + 1 / 2 ≤ Tfun x ∧
      Tfun x ≤ x * Real.log x - x + Real.log x / 2 + 1 := by
  set k := ⌊x⌋₊
  have hk1 : 1 ≤ k := (Nat.one_le_floor_iff x).mpr hx
  have hkx : (k : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxk1 : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
  have hTk : Tfun x = Tfun (k : ℝ) := by unfold Tfun; simp [k]
  rw [hTk]
  constructor
  · by_cases hk2 : k = 1
    · have hx2 : x ≤ 2 := by rw [hk2] at hxk1; push_cast at hxk1; linarith
      have hT1 : Tfun (k : ℝ) = 0 := by rw [hk2]; simp [Tfun]
      rw [hT1]
      have hlg : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos (by linarith)
      nlinarith
    · have hk2' : 2 ≤ k := by omega
      have hmono : MonotoneOn (fun t : ℝ => t * Real.log t - t - Real.log t / 2 + 1 / 2) (Set.Ici 2) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 2)
        · refine ContinuousOn.add (ContinuousOn.sub (ContinuousOn.sub ?_ continuousOn_id) ?_) continuousOn_const
          · exact continuousOn_id.mul (ContinuousOn.log continuousOn_id (fun t ht => ne_of_gt (by linarith [Set.mem_Ici.mp ht])))
          · exact (ContinuousOn.log continuousOn_id (fun t ht => ne_of_gt (by dsimp; linarith [Set.mem_Ici.mp ht]))).div_const 2
        · intro t ht; rw [interior_Ici] at ht; have ht0 : (t : ℝ) ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
          exact ((((hasDerivAt_id t).mul (Real.hasDerivAt_log ht0)).sub (hasDerivAt_id t)).sub
            ((Real.hasDerivAt_log ht0).div_const 2) |>.add (hasDerivAt_const t _)).differentiableAt.differentiableWithinAt
        · intro t ht; rw [interior_Ici] at ht; have ht2 : 2 < t := ht; have ht0 : t ≠ 0 := by linarith
          have hd := ((((hasDerivAt_id t).mul (Real.hasDerivAt_log ht0)).sub (hasDerivAt_id t)).sub
            ((Real.hasDerivAt_log ht0).div_const 2)).add (hasDerivAt_const t (1 / 2 : ℝ))
          change HasDerivAt (fun s : ℝ => s * Real.log s - s - Real.log s / 2 + 1 / 2) _ t at hd
          rw [hd.deriv]; dsimp only [id]
          have hinv : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0
          have hl2 : (1 / 2 : ℝ) < Real.log t := lt_trans (by linarith [Real.log_two_gt_d9]) (Real.log_lt_log (by norm_num) ht2)
          have htinv : t⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
          linarith
      have hle1 := hmono (Set.mem_Ici.mpr (by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk2']))
        (Set.mem_Ici.mpr (by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk2'])) hxk1.le
      -- Show f_lo(k + 1) <= f_nat_lo(k) <= Tfun(k):
      have hstep_gap : ((k : ℝ) + 1) * Real.log ((k : ℝ) + 1) - ((k : ℝ) + 1) - Real.log ((k : ℝ) + 1) / 2 + 1 / 2 ≤
          (k : ℝ) * Real.log k - k + Real.log k / 2 + 1 / 2 + 1 / (4 * (k : ℝ)) := by
        set v : ℝ := 1 / (2 * (k : ℝ) + 1)
        have hv0 : 0 ≤ v := by positivity
        have hv1 : v ≤ 1 / 3 := by dsimp [v]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk2']
        have hub := (log_ratio_bounds hv0 hv1).2
        have hrat : (1 + v) / (1 - v) = ((k : ℝ) + 1) / k := by
          dsimp [v]
          have : (k : ℝ) ≠ 0 := by positivity
          have : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp; ring
        rw [hrat, Real.log_div (by positivity) (by positivity)] at hub
        have hpos : 0 < (k : ℝ) + 1 / 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hub hpos.le
        have h2 : ((k : ℝ) + 1 / 2) * (2 * v + 2 * v ^ 3 / 3 + v ^ 5) - 1 = v ^ 2 / 3 + v ^ 4 / 2 := by
          dsimp [v]
          have : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp; ring
        have h3 : v ^ 2 / 3 + v ^ 4 / 2 ≤ 1 / (4 * (k : ℝ)) := by
          dsimp [v]; have hden : 0 < 6 * (2 * (k : ℝ) + 1) ^ 4 := by positivity
          have hrew : (1 / (2 * (k : ℝ) + 1)) ^ 2 / 3 + (1 / (2 * (k : ℝ) + 1)) ^ 4 / 2 =
              (2 * (2 * (k : ℝ) + 1) ^ 2 + 3) / (6 * (2 * (k : ℝ) + 1) ^ 4) := by field_simp; ring
          rw [hrew, div_le_div_iff₀ hden (by positivity)]; nlinarith [show (2 : ℝ) ≤ k by exact_mod_cast hk2']
        linarith
      exact hle1.trans (hstep_gap.trans (stirling_nat_lower k hk1))
  · have hmono : MonotoneOn (fun t : ℝ => t * Real.log t - t + Real.log t / 2 + 1) (Set.Ici 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
      · refine ContinuousOn.add (ContinuousOn.add (ContinuousOn.sub ?_ continuousOn_id) ?_) continuousOn_const
        · exact continuousOn_id.mul (ContinuousOn.log continuousOn_id (fun t ht => ne_of_gt (by linarith [Set.mem_Ici.mp ht])))
        · exact (ContinuousOn.log continuousOn_id (fun t ht => ne_of_gt (by dsimp; linarith [Set.mem_Ici.mp ht]))).div_const 2
      · intro t ht; rw [interior_Ici] at ht; have ht0 : t ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
        exact ((((hasDerivAt_id t).mul (Real.hasDerivAt_log ht0)).sub (hasDerivAt_id t)).add
          ((Real.hasDerivAt_log ht0).div_const 2) |>.add (hasDerivAt_const t _)).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Ici] at ht; have ht1 : 1 < t := ht; have ht0 : t ≠ 0 := by linarith
        have hd := ((((hasDerivAt_id t).mul (Real.hasDerivAt_log ht0)).sub (hasDerivAt_id t)).add
          ((Real.hasDerivAt_log ht0).div_const 2)).add (hasDerivAt_const t (1 : ℝ))
        change HasDerivAt (fun s : ℝ => s * Real.log s - s + Real.log s / 2 + 1) _ t at hd
        rw [hd.deriv]; dsimp only [id]
        have hinv : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0
        have hlog0 : 0 ≤ Real.log t := Real.log_nonneg ht1.le
        have htinv : 0 ≤ t⁻¹ := by positivity
        linarith
    exact (stirling_nat_upper k hk1).trans (hmono (Set.mem_Ici.mpr (by exact_mod_cast hk1)) (Set.mem_Ici.mpr hx) hkx)

private lemma int_ediv_le_div {a d : ℤ} (hd : 0 < d) : ((Int.ediv a d : ℤ) : ℚ) ≤ (a : ℚ) / (d : ℚ) := by
  have h1 : Int.ediv a d * d ≤ a := Int.ediv_mul_le a hd.ne'
  rw [le_div_iff₀ (by exact_mod_cast hd)]; exact_mod_cast h1

private lemma div_le_int_ediv_ceil {a d : ℤ} (hd : 0 < d) : (a : ℚ) / (d : ℚ) ≤ ((Int.ediv (a + d - 1) d : ℤ) : ℚ) := by
  have h0 : (a + d - 1) - d < Int.ediv (a + d - 1) d * d := Int.lt_ediv_mul (a + d - 1) hd
  have h1 : a ≤ Int.ediv (a + d - 1) d * d := by omega
  rw [div_le_iff₀ (by exact_mod_cast hd)]; exact_mod_cast h1

private def c47Q : ℚ := -(471268139330407 : ℚ) / 13082761331670030
private def suppMu : List (ℕ × ℤ) :=
  [(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (13, -1), (14, 1), (15, 1), (17, -1), (19, -1), (21, 1), (22, 1), (23, -1), (26, 1), (29, -1), (30, -1), (31, -1), (33, 1), (34, 1), (35, 1), (37, -1), (38, 1), (39, 1), (41, -1), (42, -1), (43, -1), (46, 1)]
private def suppDE : List (ℕ × ℚ) :=
  [(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (11, -1), (13, -1), (14, 1), (15, 1), (17, -1), (19, -1), (21, 1), (22, 1), (23, -1), (26, 1), (29, -1), (30, -1), (31, -1), (33, 1), (34, 1), (35, 1), (37, -1), (38, 1), (39, 1), (41, -1), (42, -1), (43, -1), (46, 1), (47, c47Q)]
private lemma suppDE_eq : suppDE = suppMu.map (fun p => (p.1, (p.2 : ℚ))) ++ [(47, c47Q)] := rfl

private lemma sum_c_div_d_eq_zero : (suppDE.map (fun p => p.2 / (p.1 : ℚ))).sum = 0 := by
  norm_num [suppDE, c47Q]

private lemma c47Q_bounds : (-36023 : ℚ) / 1000000 ≤ c47Q ∧ c47Q ≤ (-36022 : ℚ) / 1000000 := by
  norm_num [c47Q]

private noncomputable def Ufun (x : ℝ) : ℝ :=
  (suppDE.map (fun p => (p.2 : ℝ) * Tfun (x / (p.1 : ℝ)))).sum

private def gFunQ (k : ℕ) : ℚ :=
  (suppDE.map (fun p => p.2 * ((k / p.1 : ℕ) : ℚ))).sum

private lemma Ufun_eq_sum_gFun {x : ℝ} (hx : 0 ≤ x) :
    Ufun x = ∑ n ∈ Ioc 0 ⌊x⌋₊, (gFunQ ⌊x / (n : ℝ)⌋₊ : ℝ) * Λ n := by
  -- Expand each Tfun (x / d) as sum over Ioc 0 ⌊x⌋₊ (terms with d_n > ⌊x/d⌋₊ have floor 0!)
  have hT : ∀ p ∈ suppDE,
      (p.2 : ℝ) * Tfun (x / (p.1 : ℝ)) =
        ∑ n ∈ Ioc 0 ⌊x⌋₊, ((p.2 : ℝ) * ((⌊x / (n : ℝ)⌋₊ / p.1 : ℕ) : ℝ)) * Λ n := by
    intro p hp
    have hp1 : 1 ≤ p.1 := by
      have : suppDE.all (fun q => decide (1 ≤ q.1)) = true := by decide
      exact decide_eq_true_eq.mp ((List.all_eq_true.mp this) p hp)
    rw [Tfun_eq_sum_vonMangoldt (by positivity), Finset.mul_sum]
    have hsub : Ioc 0 ⌊x / (p.1 : ℝ)⌋₊ ⊆ Ioc 0 ⌊x⌋₊ := by
      intro n hn; obtain ⟨h1, h2⟩ := mem_Ioc.mp hn
      refine mem_Ioc.mpr ⟨h1, h2.trans (Nat.floor_mono ?_)⟩
      exact div_le_self hx (by exact_mod_cast hp1)
    rw [← Finset.sum_subset hsub]
    · refine sum_congr rfl fun n hn => ?_
      have hn0 : 0 < n := (mem_Ioc.mp hn).1
      have hfl : ⌊x / (p.1 : ℝ) / (n : ℝ)⌋₊ = ⌊x / (n : ℝ)⌋₊ / p.1 := by
        rw [div_div, mul_comm (p.1 : ℝ), ← div_div, Nat.floor_div_natCast]
      rw [hfl]; ring
    · intro n hn hnot; simp only [mem_Ioc] at hn hnot
      have hfl0 : ⌊x / (n : ℝ)⌋₊ / p.1 = 0 := by
        rw [← Nat.floor_div_natCast, div_div, mul_comm (n : ℝ), ← div_div]
        rw [Nat.floor_eq_zero]; rw [div_lt_one (by exact_mod_cast hn.1)]
        have : ⌊x / (p.1 : ℝ)⌋₊ < n := by omega
        exact lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast this)
      simp [hfl0]
  unfold Ufun
  have hmap : suppDE.map (fun p => (p.2 : ℝ) * Tfun (x / (p.1 : ℝ))) =
      suppDE.map (fun p => ∑ n ∈ Ioc 0 ⌊x⌋₊, ((p.2 : ℝ) * ((⌊x / (n : ℝ)⌋₊ / p.1 : ℕ) : ℝ)) * Λ n) :=
    List.map_congr_left hT
  rw [hmap]
  -- Interchange List.sum and Finset.sum:
  have hinter : ∀ (l : List (ℕ × ℚ)),
      (l.map (fun p => ∑ n ∈ Ioc 0 ⌊x⌋₊, ((p.2 : ℝ) * ((⌊x / (n : ℝ)⌋₊ / p.1 : ℕ) : ℝ)) * Λ n)).sum =
        ∑ n ∈ Ioc 0 ⌊x⌋₊, (((l.map (fun p => p.2 * ((⌊x / (n : ℝ)⌋₊ / p.1 : ℕ) : ℚ))).sum : ℚ) : ℝ) * Λ n := by
    intro l; induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, ih, ← Finset.sum_add_distrib]
      refine sum_congr rfl fun n _ => ?_; push_cast; ring
  exact hinter suppDE

private lemma gFunQ_universal_bounds (k : ℕ) :
    (-14 : ℚ) ≤ gFunQ k ∧ gFunQ k ≤ 1604 / 100 := by
  have hzero : (suppDE.map (fun p => p.2 * ((k : ℚ) / (p.1 : ℚ)))).sum = 0 := by
    have : suppDE.map (fun p => p.2 * ((k : ℚ) / (p.1 : ℚ))) =
        suppDE.map (fun p => (k : ℚ) * (p.2 / (p.1 : ℚ))) := by
      refine List.map_congr_left fun p _ => by ring
    rw [this, List.sum_map_mul_left, sum_c_div_d_eq_zero, mul_zero]
  have hrew : gFunQ k = -(suppDE.map (fun p => p.2 * ((k : ℚ) / (p.1 : ℚ) - ((k / p.1 : ℕ) : ℚ)))).sum := by
    have hdiff : ∀ (l : List (ℕ × ℚ)),
        (l.map (fun p => p.2 * ((k / p.1 : ℕ) : ℚ))).sum +
        (l.map (fun p => p.2 * ((k : ℚ) / (p.1 : ℚ) - ((k / p.1 : ℕ) : ℚ)))).sum =
        (l.map (fun p => p.2 * ((k : ℚ) / (p.1 : ℚ)))).sum := by
      intro l; induction l with
      | nil => simp
      | cons a t ih => simp only [List.map_cons, List.sum_cons]; linarith
    unfold gFunQ; linarith [hdiff suppDE]
  have hfrac : ∀ p ∈ suppDE, (0 : ℚ) ≤ (k : ℚ) / (p.1 : ℚ) - ((k / p.1 : ℕ) : ℚ) ∧
      (k : ℚ) / (p.1 : ℚ) - ((k / p.1 : ℕ) : ℚ) ≤ 1 := by
    intro p hp
    have hp1 : 1 ≤ p.1 := by
      have : suppDE.all (fun q => decide (1 ≤ q.1)) = true := by decide
      exact decide_eq_true_eq.mp ((List.all_eq_true.mp this) p hp)
    have h1 : (k / p.1) * p.1 ≤ k := Nat.div_mul_le_self k p.1
    have h2 : k ≤ (k / p.1 + 1) * p.1 := by have := Nat.lt_div_mul_add (a := k) (by omega : 0 < p.1); nlinarith
    have h1q : ((k / p.1 : ℕ) : ℚ) ≤ (k : ℚ) / (p.1 : ℚ) := by
      rw [le_div_iff₀ (by exact_mod_cast (show 0 < p.1 by omega))]; exact_mod_cast h1
    have h2q : (k : ℚ) / (p.1 : ℚ) ≤ ((k / p.1 : ℕ) : ℚ) + 1 := by
      rw [div_le_iff₀ (by exact_mod_cast (show 0 < p.1 by omega))]; exact_mod_cast h2
    exact ⟨by linarith, by linarith⟩
  have hterm : ∀ (l : List (ℕ × ℚ)), (∀ p ∈ l, p ∈ suppDE) →
      (l.map (fun p => if p.2 < 0 then p.2 else 0)).sum ≤
        (l.map (fun p => p.2 * ((k : ℚ) / (p.1 : ℚ) - ((k / p.1 : ℕ) : ℚ)))).sum ∧
      (l.map (fun p => p.2 * ((k : ℚ) / (p.1 : ℚ) - ((k / p.1 : ℕ) : ℚ)))).sum ≤
        (l.map (fun p => if 0 < p.2 then p.2 else 0)).sum := by
    intro l hl; induction l with
    | nil => simp
    | cons a t ih =>
      obtain ⟨hlo, hhi⟩ := ih (fun p hp => hl p (List.mem_cons_of_mem a hp))
      obtain ⟨hf0, hf1⟩ := hfrac a (hl a (List.mem_cons_self ..))
      simp only [List.map_cons, List.sum_cons]
      split_ifs <;> constructor <;> nlinarith
  obtain ⟨hneg, hpos⟩ := hterm suppDE (fun _ h => h)
  have hpos_val : (suppDE.map (fun p => if 0 < p.2 then p.2 else 0)).sum = 14 := by norm_num [suppDE, c47Q]
  have hneg_val : (-1604 : ℚ) / 100 ≤ (suppDE.map (fun p => if p.2 < 0 then p.2 else 0)).sum := by norm_num [suppDE, c47Q]
  rw [hrew]; exact ⟨by linarith, by linarith⟩

private lemma Ufun_stirling_bounds {x : ℝ} (hx : 47 ≤ x) :
    (1000876 : ℝ) / 1000000 * x - (300361 : ℝ) / 20000 * Real.log x + 33 ≤ Ufun x ∧
    Ufun x ≤ (1000884 : ℝ) / 1000000 * x + (300361 : ℝ) / 20000 * Real.log x - 36 := by
  -- For each (d, c) in suppDE: x / d >= 1, apply stirling_real_bounds!
  -- Also use logLo/logHi for log d when d >= 2!
  have hterm : ∀ p ∈ suppDE,
      (p.2 : ℝ) * (x / p.1 * (Real.log x - Real.log p.1) - x / p.1) +
      (if 0 ≤ p.2 then (p.2 : ℝ) * (-(Real.log x - Real.log p.1) / 2 + 1 / 2)
       else (p.2 : ℝ) * ((Real.log x - Real.log p.1) / 2 + 1)) ≤ (p.2 : ℝ) * Tfun (x / p.1) ∧
      (p.2 : ℝ) * Tfun (x / p.1) ≤
      (p.2 : ℝ) * (x / p.1 * (Real.log x - Real.log p.1) - x / p.1) +
      (if 0 ≤ p.2 then (p.2 : ℝ) * ((Real.log x - Real.log p.1) / 2 + 1)
       else (p.2 : ℝ) * (-(Real.log x - Real.log p.1) / 2 + 1 / 2)) := by
    intro p hp
    have hp_rng : 1 ≤ p.1 ∧ p.1 ≤ 47 := by
      have : suppDE.all (fun q => decide (1 ≤ q.1 ∧ q.1 ≤ 47)) = true := by decide
      exact decide_eq_true_eq.mp ((List.all_eq_true.mp this) p hp)
    have hppos : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr (by omega)
    have hxd : 1 ≤ x / (p.1 : ℝ) := by
      rw [one_le_div hppos]; linarith [show (p.1 : ℝ) ≤ 47 by exact_mod_cast hp_rng.2]
    obtain ⟨hsl, hsu⟩ := stirling_real_bounds hxd
    rw [Real.log_div (by linarith) hppos.ne'] at hsl hsu
    split_ifs with hpos
    · have hposR : (0 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hpos
      exact ⟨by nlinarith, by nlinarith⟩
    · have hnegR : (p.2 : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hpos)
      exact ⟨by nlinarith, by nlinarith⟩
  -- Sum over suppDE using exact rational arithmetic for x*log x, x, log x, and log d:
  have hlogd : ∀ p ∈ suppDE,
      ((if p.1 = 1 then 0 else logLo p.1 : ℕ) : ℝ) / 1000000 ≤ Real.log (p.1 : ℝ) ∧
      Real.log (p.1 : ℝ) ≤ ((if p.1 = 1 then 0 else logHi p.1 : ℕ) : ℝ) / 1000000 := by
    intro p hp
    have hp_rng : 1 ≤ p.1 ∧ p.1 ≤ 47 := by
      have : suppDE.all (fun q => decide (1 ≤ q.1 ∧ q.1 ≤ 47)) = true := by decide
      exact decide_eq_true_eq.mp ((List.all_eq_true.mp this) p hp)
    by_cases h1 : p.1 = 1
    · simp [h1]
    · simp only [h1, ↓reduceIte]; exact logLo_le_log_le_logHi (by omega) (by omega)
  -- Bound each term by linear expr in x, x*log x, log x with rational coeffs:
  let aX : ℕ × ℚ → ℚ := fun p => -p.2 / p.1 * ((if p.1 = 1 then 0 else if -p.2 / p.1 ≥ 0 then logLo p.1 else logHi p.1 : ℕ) : ℚ) / 1000000
  let bX : ℕ × ℚ → ℚ := fun p => -p.2 / p.1 * ((if p.1 = 1 then 0 else if -p.2 / p.1 ≥ 0 then logHi p.1 else logLo p.1 : ℕ) : ℚ) / 1000000
  let cLo : ℕ × ℚ → ℚ := fun p => |p.2| / 2 * ((if p.1 = 1 then 0 else logLo p.1 : ℕ) : ℚ) / 1000000 + (if 0 ≤ p.2 then p.2 / 2 else p.2)
  let cHi : ℕ × ℚ → ℚ := fun p => -|p.2| / 2 * ((if p.1 = 1 then 0 else logLo p.1 : ℕ) : ℚ) / 1000000 + (if 0 ≤ p.2 then p.2 else p.2 / 2)
  have hstep : ∀ (l : List (ℕ × ℚ)), (∀ p ∈ l, p ∈ suppDE) →
      (l.map (fun p => (p.2 : ℝ) / p.1 * (x * Real.log x - x) + (aX p : ℝ) * x - (|p.2| : ℝ) / 2 * Real.log x + (cLo p : ℝ))).sum ≤
        (l.map (fun p => (p.2 : ℝ) * Tfun (x / p.1))).sum ∧
      (l.map (fun p => (p.2 : ℝ) * Tfun (x / p.1))).sum ≤
        (l.map (fun p => (p.2 : ℝ) / p.1 * (x * Real.log x - x) + (bX p : ℝ) * x + (|p.2| : ℝ) / 2 * Real.log x + (cHi p : ℝ))).sum := by
    intro l hl; induction l with
    | nil => simp
    | cons p t ih =>
      obtain ⟨ihl, ihu⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem p hq))
      have hp := hl p (List.mem_cons_self ..)
      obtain ⟨htl, htu⟩ := hterm p hp
      obtain ⟨hll, hlu⟩ := hlogd p hp
      simp only [List.map_cons, List.sum_cons]
      have hx0 : 0 ≤ x := by linarith
      have ha : (aX p : ℝ) * x ≤ -(p.2 : ℝ) / p.1 * Real.log p.1 * x := by
        dsimp [aX]; split_ifs with h1 h2
        · simp [h1]
        · have h2R : (0 : ℝ) ≤ -(p.2 : ℝ) / p.1 := by exact_mod_cast h2
          push_cast; simp only [h1, ↓reduceIte] at hll
          have hr1 : -(p.2 : ℝ) / p.1 * (logLo p.1 : ℝ) / 1000000 * x = (-(p.2 : ℝ) / p.1 * x) * ((logLo p.1 : ℝ) / 1000000) := by ring
          have hr2 : -(p.2 : ℝ) / p.1 * Real.log p.1 * x = (-(p.2 : ℝ) / p.1 * x) * Real.log p.1 := by ring
          rw [hr1, hr2]; exact mul_le_mul_of_nonneg_left hll (by nlinarith)
        · have h2R : -(p.2 : ℝ) / p.1 ≤ 0 := by exact_mod_cast (le_of_not_ge h2)
          push_cast; simp only [h1, ↓reduceIte] at hlu
          have hr1 : -(p.2 : ℝ) / p.1 * (logHi p.1 : ℝ) / 1000000 * x = (-(p.2 : ℝ) / p.1 * x) * ((logHi p.1 : ℝ) / 1000000) := by ring
          have hr2 : -(p.2 : ℝ) / p.1 * Real.log p.1 * x = (-(p.2 : ℝ) / p.1 * x) * Real.log p.1 := by ring
          have hneg : -(p.2 : ℝ) / p.1 * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h2R hx0
          rw [hr1, hr2]; exact mul_le_mul_of_nonpos_left hlu hneg
      have hb : -(p.2 : ℝ) / p.1 * Real.log p.1 * x ≤ (bX p : ℝ) * x := by
        dsimp [bX]; split_ifs with h1 h2
        · simp [h1]
        · have h2R : (0 : ℝ) ≤ -(p.2 : ℝ) / p.1 := by exact_mod_cast h2
          push_cast; simp only [h1, ↓reduceIte] at hlu
          have hr1 : -(p.2 : ℝ) / p.1 * (logHi p.1 : ℝ) / 1000000 * x = (-(p.2 : ℝ) / p.1 * x) * ((logHi p.1 : ℝ) / 1000000) := by ring
          have hr2 : -(p.2 : ℝ) / p.1 * Real.log p.1 * x = (-(p.2 : ℝ) / p.1 * x) * Real.log p.1 := by ring
          rw [hr1, hr2]; exact mul_le_mul_of_nonneg_left hlu (by nlinarith)
        · have h2R : -(p.2 : ℝ) / p.1 ≤ 0 := by exact_mod_cast (le_of_not_ge h2)
          push_cast; simp only [h1, ↓reduceIte] at hll
          have hr1 : -(p.2 : ℝ) / p.1 * (logLo p.1 : ℝ) / 1000000 * x = (-(p.2 : ℝ) / p.1 * x) * ((logLo p.1 : ℝ) / 1000000) := by ring
          have hr2 : -(p.2 : ℝ) / p.1 * Real.log p.1 * x = (-(p.2 : ℝ) / p.1 * x) * Real.log p.1 := by ring
          have hneg : -(p.2 : ℝ) / p.1 * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h2R hx0
          rw [hr1, hr2]; exact mul_le_mul_of_nonpos_left hll hneg
      have hc1 : (cLo p : ℝ) ≤ (if 0 ≤ p.2 then (p.2 : ℝ) * (Real.log p.1 / 2 + 1 / 2) else (p.2 : ℝ) * (-Real.log p.1 / 2 + 1)) := by
        dsimp [cLo]
        by_cases h1 : p.1 = 1
        · simp only [h1, ↓reduceIte, Nat.cast_one, Real.log_one, zero_div, zero_add, neg_zero]
          split_ifs <;> push_cast <;> linarith
        · simp only [h1, ↓reduceIte] at hll ⊢
          by_cases h0 : 0 ≤ p.2
          · simp only [h0, ↓reduceIte, abs_of_nonneg h0]; push_cast
            have h0R : (0 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast h0
            have hmul := mul_le_mul_of_nonneg_left hll (by linarith : (0 : ℝ) ≤ (p.2 : ℝ) / 2)
            have hrew1 : (p.2 : ℝ) / 2 * (logLo p.1 : ℝ) / 1000000 = (p.2 : ℝ) / 2 * ((logLo p.1 : ℝ) / 1000000) := by ring
            have hrew2 : (p.2 : ℝ) * (Real.log p.1 / 2 + 1 / 2) = (p.2 : ℝ) / 2 * Real.log p.1 + (p.2 : ℝ) / 2 := by ring
            linarith
          · simp only [h0, ↓reduceIte, abs_of_nonpos (le_of_not_ge h0)]; push_cast
            have h0R : (p.2 : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge h0)
            have hmul := mul_le_mul_of_nonneg_left hll (by linarith : (0 : ℝ) ≤ -(p.2 : ℝ) / 2)
            have hrew1 : -(p.2 : ℝ) / 2 * (logLo p.1 : ℝ) / 1000000 = -(p.2 : ℝ) / 2 * ((logLo p.1 : ℝ) / 1000000) := by ring
            have hrew2 : (p.2 : ℝ) * (-Real.log p.1 / 2 + 1) = -(p.2 : ℝ) / 2 * Real.log p.1 + (p.2 : ℝ) := by ring
            linarith
      have hc2 : (if 0 ≤ p.2 then (p.2 : ℝ) * (-Real.log p.1 / 2 + 1) else (p.2 : ℝ) * (Real.log p.1 / 2 + 1 / 2)) ≤ (cHi p : ℝ) := by
        dsimp [cHi]
        by_cases h1 : p.1 = 1
        · simp only [h1, ↓reduceIte, Nat.cast_one, Real.log_one, zero_div, zero_add, neg_zero]
          split_ifs <;> push_cast <;> linarith
        · simp only [h1, ↓reduceIte] at hll ⊢
          by_cases h0 : 0 ≤ p.2
          · simp only [h0, ↓reduceIte, abs_of_nonneg h0]; push_cast
            have h0R : (0 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast h0
            have hmul := mul_le_mul_of_nonneg_left hll (by linarith : (0 : ℝ) ≤ (p.2 : ℝ) / 2)
            have hrew1 : -(p.2 : ℝ) / 2 * (logLo p.1 : ℝ) / 1000000 = -((p.2 : ℝ) / 2 * ((logLo p.1 : ℝ) / 1000000)) := by ring
            have hrew2 : (p.2 : ℝ) * (-Real.log p.1 / 2 + 1) = -((p.2 : ℝ) / 2 * Real.log p.1) + (p.2 : ℝ) := by ring
            linarith
          · simp only [h0, ↓reduceIte, abs_of_nonpos (le_of_not_ge h0)]; push_cast
            have h0R : (p.2 : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge h0)
            have hmul := mul_le_mul_of_nonneg_left hll (by linarith : (0 : ℝ) ≤ -(p.2 : ℝ) / 2)
            have hrew1 : -(-(p.2 : ℝ)) / 2 * (logLo p.1 : ℝ) / 1000000 = -(-(p.2 : ℝ) / 2 * ((logLo p.1 : ℝ) / 1000000)) := by ring
            have hrew2 : (p.2 : ℝ) * (Real.log p.1 / 2 + 1 / 2) = -(-(p.2 : ℝ) / 2 * Real.log p.1) + (p.2 : ℝ) / 2 := by ring
            linarith
      have hrew1 : (p.2 : ℝ) * (x / p.1 * (Real.log x - Real.log p.1) - x / p.1) =
          (p.2 : ℝ) / p.1 * (x * Real.log x - x) + (-(p.2 : ℝ) / p.1 * Real.log p.1 * x) := by ring
      constructor
      · have hpart : (p.2 : ℝ) / p.1 * (x * Real.log x - x) + (aX p : ℝ) * x - (|p.2| : ℝ) / 2 * Real.log x + (cLo p : ℝ) ≤
            (p.2 : ℝ) * Tfun (x / p.1) := by
          rw [hrew1] at htl
          by_cases h0 : 0 ≤ p.2
          · simp only [h0, ↓reduceIte] at htl hc1
            have h0R : (0 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast h0
            rw [abs_of_nonneg h0R]; linarith
          · simp only [h0, ↓reduceIte] at htl hc1
            have h0R : (p.2 : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge h0)
            rw [abs_of_nonpos h0R]; linarith
        linarith
      · have hpart : (p.2 : ℝ) * Tfun (x / p.1) ≤
            (p.2 : ℝ) / p.1 * (x * Real.log x - x) + (bX p : ℝ) * x + (|p.2| : ℝ) / 2 * Real.log x + (cHi p : ℝ) := by
          rw [hrew1] at htu
          by_cases h0 : 0 ≤ p.2
          · simp only [h0, ↓reduceIte] at htu hc2
            have h0R : (0 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast h0
            rw [abs_of_nonneg h0R]; linarith
          · simp only [h0, ↓reduceIte] at htu hc2
            have h0R : (p.2 : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge h0)
            rw [abs_of_nonpos h0R]; linarith
        linarith
  obtain ⟨hUlo, hUhi⟩ := hstep suppDE (fun _ h => h)
  -- Pull out sums of rational constants:
  have hsum_split : ∀ (f1 f2 f3 f4 : ℕ × ℚ → ℝ) (l : List (ℕ × ℚ)),
      (l.map (fun p => f1 p + f2 p + f3 p + f4 p)).sum =
        (l.map f1).sum + (l.map f2).sum + (l.map f3).sum + (l.map f4).sum := by
    intro f1 f2 f3 f4 l; induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hsum_split_sub : ∀ (f1 f2 f3 f4 : ℕ × ℚ → ℝ) (l : List (ℕ × ℚ)),
      (l.map (fun p => f1 p + f2 p - f3 p + f4 p)).sum =
        (l.map f1).sum + (l.map f2).sum - (l.map f3).sum + (l.map f4).sum := by
    intro f1 f2 f3 f4 l; induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [hsum_split_sub] at hUlo; rw [hsum_split] at hUhi
  have hzeroR : (suppDE.map (fun p => (p.2 : ℝ) / (p.1 : ℝ) * (x * Real.log x - x))).sum = 0 := by
    have : (suppDE.map (fun p => (p.2 : ℝ) / (p.1 : ℝ) * (x * Real.log x - x))).sum =
        ((suppDE.map (fun p => p.2 / (p.1 : ℚ))).sum : ℝ) * (x * Real.log x - x) := by
      have hgo : ∀ (l : List (ℕ × ℚ)), (l.map (fun p => (p.2 : ℝ) / (p.1 : ℝ) * (x * Real.log x - x))).sum =
          ((l.map (fun p => p.2 / (p.1 : ℚ))).sum : ℝ) * (x * Real.log x - x) := by
        intro l; induction l with
        | nil => simp
        | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; push_cast; ring
      exact hgo suppDE
    rw [this, sum_c_div_d_eq_zero]; simp
  have hpull : ∀ (f : ℕ × ℚ → ℚ) (y : ℝ), (suppDE.map (fun p => (f p : ℝ) * y)).sum = ((suppDE.map f).sum : ℝ) * y := by
    intro f y
    have hgo : ∀ (l : List (ℕ × ℚ)), (l.map (fun p => (f p : ℝ) * y)).sum = ((l.map f).sum : ℝ) * y := by
      intro l; induction l with
      | nil => simp
      | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; push_cast; ring
    exact hgo suppDE
  have hpull0 : ∀ (f : ℕ × ℚ → ℚ), (suppDE.map (fun p => (f p : ℝ))).sum = ((suppDE.map f).sum : ℝ) := by
    intro f; simpa using hpull f 1
  have hlogLo47 : logLo 47 = 3850146 := by decide
  have hlogHi47 : logHi 47 = 3850152 := by decide
  have hmu_pos : ∀ p ∈ suppMu, 1 ≤ p.1 := by
    intro p hp; have : suppMu.all (fun q => decide (1 ≤ q.1)) = true := by decide
    exact decide_eq_true_eq.mp ((List.all_eq_true.mp this) p hp)
  let aX_lo9 : ℕ × ℤ → ℤ := fun p => Int.ediv ((-p.2) * 1000 * (if p.1 = 1 then 0 else if p.2 ≤ 0 then (logLo p.1 : ℤ) else (logHi p.1 : ℤ))) (p.1 : ℤ)
  let bX_hi9 : ℕ × ℤ → ℤ := fun p => Int.ediv ((-p.2) * 1000 * (if p.1 = 1 then 0 else if p.2 ≤ 0 then (logHi p.1 : ℤ) else (logLo p.1 : ℤ)) + (p.1 : ℤ) - 1) (p.1 : ℤ)
  let cLo_i6 : ℕ × ℤ → ℤ := fun p => |p.2| * (if p.1 = 1 then 0 else (logLo p.1 : ℤ)) + (if 0 ≤ p.2 then p.2 * 1000000 else p.2 * 2000000)
  let cHi_i6 : ℕ × ℤ → ℤ := fun p => -|p.2| * (if p.1 = 1 then 0 else (logLo p.1 : ℤ)) + (if 0 ≤ p.2 then p.2 * 2000000 else p.2 * 1000000)
  have haX_mu : ((suppMu.map aX_lo9).sum : ℚ) / 1000000000 ≤ (suppMu.map (fun p => aX (p.1, (p.2 : ℚ)))).sum := by
    have hgo : ∀ (l : List (ℕ × ℤ)), (∀ p ∈ l, 1 ≤ p.1) → ((l.map aX_lo9).sum : ℚ) / 1000000000 ≤ (l.map (fun p => aX (p.1, (p.2 : ℚ)))).sum := by
      intro l hl; induction l with
      | nil => simp
      | cons p t ih =>
        have hp1 := hl p (List.mem_cons_self ..)
        have hih := ih (fun q hq => hl q (List.mem_cons_of_mem p hq))
        simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div]
        have hpt : (aX_lo9 p : ℚ) / 1000000000 ≤ aX (p.1, (p.2 : ℚ)) := by
          dsimp [aX_lo9, aX]
          by_cases h1 : p.1 = 1
          · simp [h1, show Int.ediv 0 1 = 0 from rfl]
          · have hdpos : (0 : ℤ) < (p.1 : ℤ) := by omega
            have hstep := div_le_div_of_nonneg_right (int_ediv_le_div (a := (-p.2) * 1000 * (if p.1 = 1 then 0 else if p.2 ≤ 0 then (logLo p.1 : ℤ) else (logHi p.1 : ℤ))) hdpos) (by norm_num : (0 : ℚ) ≤ 1000000000)
            simp only [h1, ↓reduceIte] at hstep ⊢
            by_cases hc : p.2 ≤ 0
            · have hq : (0 : ℚ) ≤ -(p.2 : ℚ) / (p.1 : ℚ) := div_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ -p.2 by omega)) (by positivity)
              simp only [hc, hq, ↓reduceIte] at hstep ⊢; push_cast at hstep
              exact hstep.trans_eq (by ring)
            · have hq : ¬((0 : ℚ) ≤ -(p.2 : ℚ) / (p.1 : ℚ)) := by
                rw [not_le]; exact div_neg_of_neg_of_pos (by exact_mod_cast (show -p.2 < 0 by omega)) (by positivity)
              simp only [hc, hq, ↓reduceIte] at hstep ⊢; push_cast at hstep
              exact hstep.trans_eq (by ring)
        linarith
    exact hgo suppMu hmu_pos
  have hbX_mu : (suppMu.map (fun p => bX (p.1, (p.2 : ℚ)))).sum ≤ ((suppMu.map bX_hi9).sum : ℚ) / 1000000000 := by
    have hgo : ∀ (l : List (ℕ × ℤ)), (∀ p ∈ l, 1 ≤ p.1) → (l.map (fun p => bX (p.1, (p.2 : ℚ)))).sum ≤ ((l.map bX_hi9).sum : ℚ) / 1000000000 := by
      intro l hl; induction l with
      | nil => simp
      | cons p t ih =>
        have hp1 := hl p (List.mem_cons_self ..)
        have hih := ih (fun q hq => hl q (List.mem_cons_of_mem p hq))
        simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div]
        have hpt : bX (p.1, (p.2 : ℚ)) ≤ (bX_hi9 p : ℚ) / 1000000000 := by
          dsimp [bX_hi9, bX]
          by_cases h1 : p.1 = 1
          · simp [h1, show Int.ediv 0 1 = 0 from rfl]
          · have hdpos : (0 : ℤ) < (p.1 : ℤ) := by omega
            have hstep := div_le_div_of_nonneg_right (div_le_int_ediv_ceil (a := (-p.2) * 1000 * (if p.1 = 1 then 0 else if p.2 ≤ 0 then (logHi p.1 : ℤ) else (logLo p.1 : ℤ))) hdpos) (by norm_num : (0 : ℚ) ≤ 1000000000)
            simp only [h1, ↓reduceIte] at hstep ⊢
            by_cases hc : p.2 ≤ 0
            · have hq : (0 : ℚ) ≤ -(p.2 : ℚ) / (p.1 : ℚ) := div_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ -p.2 by omega)) (by positivity)
              simp only [hc, hq, ↓reduceIte] at hstep ⊢; push_cast at hstep
              exact (by ring : -(p.2 : ℚ) / (p.1 : ℚ) * (logHi p.1 : ℚ) / 1000000 = _).trans_le hstep
            · have hq : ¬((0 : ℚ) ≤ -(p.2 : ℚ) / (p.1 : ℚ)) := by
                rw [not_le]; exact div_neg_of_neg_of_pos (by exact_mod_cast (show -p.2 < 0 by omega)) (by positivity)
              simp only [hc, hq, ↓reduceIte] at hstep ⊢; push_cast at hstep
              exact (by ring : -(p.2 : ℚ) / (p.1 : ℚ) * (logLo p.1 : ℚ) / 1000000 = _).trans_le hstep
        linarith
    exact hgo suppMu hmu_pos
  have hcLo_mu : (suppMu.map (fun p => cLo (p.1, (p.2 : ℚ)))).sum = ((suppMu.map cLo_i6).sum : ℚ) / 2000000 := by
    have hgo : ∀ (l : List (ℕ × ℤ)), (l.map (fun p => cLo (p.1, (p.2 : ℚ)))).sum = ((l.map cLo_i6).sum : ℚ) / 2000000 := by
      intro l; induction l with
      | nil => simp
      | cons p t ih =>
        simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div, ih]; congr 1
        dsimp [cLo, cLo_i6]; by_cases h1 : p.1 = 1 <;> by_cases h0 : 0 ≤ p.2 <;> simp [h1, h0] <;> ring
    exact hgo suppMu
  have hcHi_mu : (suppMu.map (fun p => cHi (p.1, (p.2 : ℚ)))).sum = ((suppMu.map cHi_i6).sum : ℚ) / 2000000 := by
    have hgo : ∀ (l : List (ℕ × ℤ)), (l.map (fun p => cHi (p.1, (p.2 : ℚ)))).sum = ((l.map cHi_i6).sum : ℚ) / 2000000 := by
      intro l; induction l with
      | nil => simp
      | cons p t ih =>
        simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div, ih]; congr 1
        dsimp [cHi, cHi_i6]; by_cases h1 : p.1 = 1 <;> by_cases h0 : 0 ≤ p.2 <;> simp [h1, h0] <;> ring
    exact hgo suppMu
  have haX_sum_i : (suppMu.map aX_lo9).sum = 997925181 := by decide +kernel
  have hbX_sum_i : (suppMu.map bX_hi9).sum = 997933015 := by decide +kernel
  have hcLo_sum_i : (suppMu.map cLo_i6).sum = 66792024 := by decide +kernel
  have hcHi_sum_i : (suppMu.map cHi_i6).sum = -72792024 := by decide +kernel
  rw [haX_sum_i] at haX_mu; rw [hbX_sum_i] at hbX_mu; rw [hcLo_sum_i] at hcLo_mu; rw [hcHi_sum_i] at hcHi_mu
  have haX_q : (1000876 : ℚ) / 1000000 ≤ (suppDE.map aX).sum := by
    rw [suppDE_eq, List.map_append, List.sum_append, List.map_map, List.map_singleton, List.sum_singleton]
    have h47 : aX (47, c47Q) = -c47Q / 47 * (3850146 : ℚ) / 1000000 := by
      dsimp [aX]; norm_num [c47Q, hlogLo47]
    have h47v : (1000876 : ℚ) / 1000000 ≤ (997925181 : ℚ) / 1000000000 + aX (47, c47Q) := by
      rw [h47]; norm_num [c47Q]
    have hmu' : (997925181 : ℚ) / 1000000000 ≤ (suppMu.map (aX ∘ fun p => (p.1, (p.2 : ℚ)))).sum := by
      simpa [Function.comp_def] using haX_mu
    linarith
  have hbX_q : (suppDE.map bX).sum ≤ (1000884 : ℚ) / 1000000 := by
    rw [suppDE_eq, List.map_append, List.sum_append, List.map_map, List.map_singleton, List.sum_singleton]
    have h47 : bX (47, c47Q) = -c47Q / 47 * (3850152 : ℚ) / 1000000 := by
      dsimp [bX]; norm_num [c47Q, hlogHi47]
    have h47v : (997933015 : ℚ) / 1000000000 + bX (47, c47Q) ≤ (1000884 : ℚ) / 1000000 := by
      rw [h47]; norm_num [c47Q]
    have hmu' : (suppMu.map (bX ∘ fun p => (p.1, (p.2 : ℚ)))).sum ≤ (997933015 : ℚ) / 1000000000 := by
      simpa [Function.comp_def] using hbX_mu
    linarith
  have hl1_q : (suppDE.map (fun p => |p.2| / 2)).sum ≤ (300361 : ℚ) / 20000 := by
    norm_num [suppDE, c47Q]
  have hcLo_q : (33 : ℚ) ≤ (suppDE.map cLo).sum := by
    rw [suppDE_eq, List.map_append, List.sum_append, List.map_map, List.map_singleton, List.sum_singleton]
    have hmu' : (suppMu.map (cLo ∘ fun p => (p.1, (p.2 : ℚ)))).sum = (66792024 : ℚ) / 2000000 := by
      simpa [Function.comp_def] using hcLo_mu
    rw [hmu']; dsimp [cLo]; norm_num [c47Q, hlogLo47]
  have hcHi_q : (suppDE.map cHi).sum ≤ (-36 : ℚ) := by
    rw [suppDE_eq, List.map_append, List.sum_append, List.map_map, List.map_singleton, List.sum_singleton]
    have hmu' : (suppMu.map (cHi ∘ fun p => (p.1, (p.2 : ℚ)))).sum = (-72792024 : ℚ) / 2000000 := by
      simpa [Function.comp_def] using hcHi_mu
    rw [hmu']; dsimp [cHi]; norm_num [c47Q, hlogLo47]
  have hl1_map : (suppDE.map (fun p => (|p.2| : ℝ) / 2 * Real.log x)).sum =
      (((suppDE.map (fun p => |p.2| / (2 : ℚ))).sum : ℚ) : ℝ) * Real.log x := by
    have : suppDE.map (fun p => (|p.2| : ℝ) / 2 * Real.log x) = suppDE.map (fun p => ((|p.2| / (2 : ℚ) : ℚ) : ℝ) * Real.log x) := by
      refine List.map_congr_left fun p _ => by push_cast; ring
    rw [this, hpull]
  rw [hzeroR, zero_add, hpull aX x, hl1_map, hpull0 cLo] at hUlo
  rw [hzeroR, zero_add, hpull bX x, hl1_map, hpull0 cHi] at hUhi
  have haXR : (1000876 : ℝ) / 1000000 ≤ ((suppDE.map aX).sum : ℝ) := by simpa using Rat.cast_le (K := ℝ).mpr haX_q
  have hbXR : ((suppDE.map bX).sum : ℝ) ≤ (1000884 : ℝ) / 1000000 := by simpa using Rat.cast_le (K := ℝ).mpr hbX_q
  have hl1R : (((suppDE.map (fun p => |p.2| / (2 : ℚ))).sum : ℚ) : ℝ) ≤ (300361 : ℝ) / 20000 := by simpa using Rat.cast_le (K := ℝ).mpr hl1_q
  have hcLoR : (33 : ℝ) ≤ ((suppDE.map cLo).sum : ℝ) := by simpa using Rat.cast_le (K := ℝ).mpr hcLo_q
  have hcHiR : ((suppDE.map cHi).sum : ℝ) ≤ -36 := by simpa using Rat.cast_le (K := ℝ).mpr hcHi_q
  have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  exact ⟨by unfold Ufun; nlinarith, by unfold Ufun; nlinarith⟩

private def uJumps : List (ℕ × ℤ) := [(47, 97), (55, -100), (57, -100), (61, 100), (62, -100), (67, 100), (71, 100), (73, 100), (85, -100), (86, -100), (91, -100), (93, -100), (94, -4), (101, 100), (103, 100), (105, 100), (107, 100), (109, 100), (115, -100), (116, -100), (119, -100), (139, 100), (140, 100), (141, -3), (143, -100), (198, 96), (199, 100), (203, -100), (205, -100), (215, -100), (234, 100), (239, 96), (241, 100), (246, -100), (247, -100), (281, 100), (283, 97), (285, -100), (287, -100), (315, 100), (317, 100), (319, -100), (323, -100), (325, -4), (367, 100), (369, -3), (423, -4), (470, -4), (661, 86), (1330, 50), (1879, 60), (2663, 39), (10001, 1105)]
private def lJumps : List (ℕ × ℤ) := [(47, 96), (51, -100), (57, -100), (58, -100), (59, 100), (65, -100), (66, 100), (70, 100), (71, 100), (77, -100), (78, 100), (86, -100), (87, -100), (93, -100), (94, -4), (95, -100), (97, 100), (101, 100), (103, 100), (105, 100), (107, 100), (116, -100), (119, -100), (123, -100), (124, -100), (131, 100), (137, 97), (148, -100), (156, 100), (172, -100), (187, -100), (188, -4), (191, 100), (193, 100), (209, -100), (221, -100), (222, -100), (223, 100), (227, 100), (233, 96), (255, -100), (259, -100), (261, -100), (263, 100), (264, 100), (269, 97), (299, -100), (301, -100), (311, 96), (345, -100), (349, 97), (437, -4), (483, -4), (518, -3), (592, -4), (629, -3), (667, -4), (715, -4), (779, -3), (817, -4), (820, -100), (903, -7), (1045, -11), (1085, -3), (1276, -15), (1316, -3), (1480, -11), (1776, -22), (2236, -36), (10001, -1130)]

private def evalStep100 (jumps : List (ℕ × ℤ)) (k : ℕ) : ℤ :=
  100 + (jumps.map (fun p => if p.1 ≤ k then p.2 else 0)).sum

private def evalS46Pos (k : ℕ) : ℕ :=
  k + k / 6 + k / 10 + k / 14 + k / 15 + k / 21 + k / 22 + k / 26 + k / 33 + k / 34 + k / 35 + k / 38 + k / 39 + k / 46
private def evalS46Neg (k : ℕ) : ℕ :=
  k / 2 + k / 3 + k / 5 + k / 7 + k / 11 + k / 13 + k / 17 + k / 19 + k / 23 + k / 29 + k / 30 + k / 31 + k / 37 + k / 41 + k / 42 + k / 43

private def evalS46 (k : ℕ) : ℤ := (evalS46Pos k : ℤ) - (evalS46Neg k : ℤ)

private def uJumpsN : List (ℕ × ℕ × ℕ) := [(47, 97, 0), (55, 0, 100), (57, 0, 100), (61, 100, 0), (62, 0, 100), (67, 100, 0), (71, 100, 0), (73, 100, 0), (85, 0, 100), (86, 0, 100), (91, 0, 100), (93, 0, 100), (94, 0, 4), (101, 100, 0), (103, 100, 0), (105, 100, 0), (107, 100, 0), (109, 100, 0), (115, 0, 100), (116, 0, 100), (119, 0, 100), (139, 100, 0), (140, 100, 0), (141, 0, 3), (143, 0, 100), (198, 96, 0), (199, 100, 0), (203, 0, 100), (205, 0, 100), (215, 0, 100), (234, 100, 0), (239, 96, 0), (241, 100, 0), (246, 0, 100), (247, 0, 100), (281, 100, 0), (283, 97, 0), (285, 0, 100), (287, 0, 100), (315, 100, 0), (317, 100, 0), (319, 0, 100), (323, 0, 100), (325, 0, 4), (367, 100, 0), (369, 0, 3), (423, 0, 4), (470, 0, 4), (661, 86, 0), (1330, 50, 0), (1879, 60, 0), (2663, 39, 0), (10001, 1105, 0)]
private def lJumpsN : List (ℕ × ℕ × ℕ) := [(47, 96, 0), (51, 0, 100), (57, 0, 100), (58, 0, 100), (59, 100, 0), (65, 0, 100), (66, 100, 0), (70, 100, 0), (71, 100, 0), (77, 0, 100), (78, 100, 0), (86, 0, 100), (87, 0, 100), (93, 0, 100), (94, 0, 4), (95, 0, 100), (97, 100, 0), (101, 100, 0), (103, 100, 0), (105, 100, 0), (107, 100, 0), (116, 0, 100), (119, 0, 100), (123, 0, 100), (124, 0, 100), (131, 100, 0), (137, 97, 0), (148, 0, 100), (156, 100, 0), (172, 0, 100), (187, 0, 100), (188, 0, 4), (191, 100, 0), (193, 100, 0), (209, 0, 100), (221, 0, 100), (222, 0, 100), (223, 100, 0), (227, 100, 0), (233, 96, 0), (255, 0, 100), (259, 0, 100), (261, 0, 100), (263, 100, 0), (264, 100, 0), (269, 97, 0), (299, 0, 100), (301, 0, 100), (311, 96, 0), (345, 0, 100), (349, 97, 0), (437, 0, 4), (483, 0, 4), (518, 0, 3), (592, 0, 4), (629, 0, 3), (667, 0, 4), (715, 0, 4), (779, 0, 3), (817, 0, 4), (820, 0, 100), (903, 0, 7), (1045, 0, 11), (1085, 0, 3), (1276, 0, 15), (1316, 0, 3), (1480, 0, 11), (1776, 0, 22), (2236, 0, 36), (10001, 0, 1130)]

private def advanceStep (k cur : ℕ) : List (ℕ × ℕ × ℕ) → Option (ℕ × List (ℕ × ℕ × ℕ))
  | [] => some (cur, [])
  | (m, a, s) :: rest =>
    if m == k then
      if s ≤ cur + a then some (cur + a - s, rest) else none
    else some (cur, (m, a, s) :: rest)

private def sweepG : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ) → Bool
  | 0, _, _, _, _, _ => true
  | len + 1, k, curL, curU, remL, remU =>
    match advanceStep k curL remL, advanceStep k curU remU with
    | some (curL', remL'), some (curU', remU') =>
      let pos := evalS46Pos k
      let neg := evalS46Neg k
      let q := k / 47
      decide (10000 * curL' + 1000000 * neg + 36023 * q ≤ 1000000 * pos + 20000000) &&
      decide (1000000 * pos + 20000000 ≤ 10000 * curU' + 1000000 * neg + 36022 * q) &&
      sweepG len (k + 1) curL' curU' remL' remU'
    | _, _ => false

private def lRem_0 : List (ℕ × ℕ × ℕ) := [(47, 96, 0), (51, 0, 100), (57, 0, 100), (58, 0, 100), (59, 100, 0), (65, 0, 100), (66, 100, 0), (70, 100, 0), (71, 100, 0), (77, 0, 100), (78, 100, 0), (86, 0, 100), (87, 0, 100), (93, 0, 100), (94, 0, 4), (95, 0, 100), (97, 100, 0), (101, 100, 0), (103, 100, 0), (105, 100, 0), (107, 100, 0), (116, 0, 100), (119, 0, 100), (123, 0, 100), (124, 0, 100), (131, 100, 0), (137, 97, 0), (148, 0, 100), (156, 100, 0), (172, 0, 100), (187, 0, 100), (188, 0, 4), (191, 100, 0), (193, 100, 0), (209, 0, 100), (221, 0, 100), (222, 0, 100), (223, 100, 0), (227, 100, 0), (233, 96, 0), (255, 0, 100), (259, 0, 100), (261, 0, 100), (263, 100, 0), (264, 100, 0), (269, 97, 0), (299, 0, 100), (301, 0, 100), (311, 96, 0), (345, 0, 100), (349, 97, 0), (437, 0, 4), (483, 0, 4), (518, 0, 3), (592, 0, 4), (629, 0, 3), (667, 0, 4), (715, 0, 4), (779, 0, 3), (817, 0, 4), (820, 0, 100), (903, 0, 7), (1045, 0, 11), (1085, 0, 3), (1276, 0, 15), (1316, 0, 3), (1480, 0, 11), (1776, 0, 22), (2236, 0, 36), (10001, 0, 1130)]
private def uRem_0 : List (ℕ × ℕ × ℕ) := [(47, 97, 0), (55, 0, 100), (57, 0, 100), (61, 100, 0), (62, 0, 100), (67, 100, 0), (71, 100, 0), (73, 100, 0), (85, 0, 100), (86, 0, 100), (91, 0, 100), (93, 0, 100), (94, 0, 4), (101, 100, 0), (103, 100, 0), (105, 100, 0), (107, 100, 0), (109, 100, 0), (115, 0, 100), (116, 0, 100), (119, 0, 100), (139, 100, 0), (140, 100, 0), (141, 0, 3), (143, 0, 100), (198, 96, 0), (199, 100, 0), (203, 0, 100), (205, 0, 100), (215, 0, 100), (234, 100, 0), (239, 96, 0), (241, 100, 0), (246, 0, 100), (247, 0, 100), (281, 100, 0), (283, 97, 0), (285, 0, 100), (287, 0, 100), (315, 100, 0), (317, 100, 0), (319, 0, 100), (323, 0, 100), (325, 0, 4), (367, 100, 0), (369, 0, 3), (423, 0, 4), (470, 0, 4), (661, 86, 0), (1330, 50, 0), (1879, 60, 0), (2663, 39, 0), (10001, 1105, 0)]
private def lPref_0 : List (ℕ × ℕ × ℕ) := []
private def uPref_0 : List (ℕ × ℕ × ℕ) := []
set_option maxHeartbeats 1600000 in
private def sweepG_0 : PLift (sweepG 2500 1 2100 2100 lRem_0 uRem_0 = true) := ⟨by decide +kernel⟩
private def lRem_1 : List (ℕ × ℕ × ℕ) := [(10001, 0, 1130)]
private def uRem_1 : List (ℕ × ℕ × ℕ) := [(2663, 39, 0), (10001, 1105, 0)]
private def lPref_1 : List (ℕ × ℕ × ℕ) := [(47, 96, 0), (51, 0, 100), (57, 0, 100), (58, 0, 100), (59, 100, 0), (65, 0, 100), (66, 100, 0), (70, 100, 0), (71, 100, 0), (77, 0, 100), (78, 100, 0), (86, 0, 100), (87, 0, 100), (93, 0, 100), (94, 0, 4), (95, 0, 100), (97, 100, 0), (101, 100, 0), (103, 100, 0), (105, 100, 0), (107, 100, 0), (116, 0, 100), (119, 0, 100), (123, 0, 100), (124, 0, 100), (131, 100, 0), (137, 97, 0), (148, 0, 100), (156, 100, 0), (172, 0, 100), (187, 0, 100), (188, 0, 4), (191, 100, 0), (193, 100, 0), (209, 0, 100), (221, 0, 100), (222, 0, 100), (223, 100, 0), (227, 100, 0), (233, 96, 0), (255, 0, 100), (259, 0, 100), (261, 0, 100), (263, 100, 0), (264, 100, 0), (269, 97, 0), (299, 0, 100), (301, 0, 100), (311, 96, 0), (345, 0, 100), (349, 97, 0), (437, 0, 4), (483, 0, 4), (518, 0, 3), (592, 0, 4), (629, 0, 3), (667, 0, 4), (715, 0, 4), (779, 0, 3), (817, 0, 4), (820, 0, 100), (903, 0, 7), (1045, 0, 11), (1085, 0, 3), (1276, 0, 15), (1316, 0, 3), (1480, 0, 11), (1776, 0, 22), (2236, 0, 36)]
private def uPref_1 : List (ℕ × ℕ × ℕ) := [(47, 97, 0), (55, 0, 100), (57, 0, 100), (61, 100, 0), (62, 0, 100), (67, 100, 0), (71, 100, 0), (73, 100, 0), (85, 0, 100), (86, 0, 100), (91, 0, 100), (93, 0, 100), (94, 0, 4), (101, 100, 0), (103, 100, 0), (105, 100, 0), (107, 100, 0), (109, 100, 0), (115, 0, 100), (116, 0, 100), (119, 0, 100), (139, 100, 0), (140, 100, 0), (141, 0, 3), (143, 0, 100), (198, 96, 0), (199, 100, 0), (203, 0, 100), (205, 0, 100), (215, 0, 100), (234, 100, 0), (239, 96, 0), (241, 100, 0), (246, 0, 100), (247, 0, 100), (281, 100, 0), (283, 97, 0), (285, 0, 100), (287, 0, 100), (315, 100, 0), (317, 100, 0), (319, 0, 100), (323, 0, 100), (325, 0, 4), (367, 100, 0), (369, 0, 3), (423, 0, 4), (470, 0, 4), (661, 86, 0), (1330, 50, 0), (1879, 60, 0)]
set_option maxHeartbeats 1600000 in
private def sweepG_1 : PLift (sweepG 2500 2501 1730 2460 lRem_1 uRem_1 = true) := ⟨by decide +kernel⟩
private def lRem_2 : List (ℕ × ℕ × ℕ) := [(10001, 0, 1130)]
private def uRem_2 : List (ℕ × ℕ × ℕ) := [(10001, 1105, 0)]
private def lPref_2 : List (ℕ × ℕ × ℕ) := [(47, 96, 0), (51, 0, 100), (57, 0, 100), (58, 0, 100), (59, 100, 0), (65, 0, 100), (66, 100, 0), (70, 100, 0), (71, 100, 0), (77, 0, 100), (78, 100, 0), (86, 0, 100), (87, 0, 100), (93, 0, 100), (94, 0, 4), (95, 0, 100), (97, 100, 0), (101, 100, 0), (103, 100, 0), (105, 100, 0), (107, 100, 0), (116, 0, 100), (119, 0, 100), (123, 0, 100), (124, 0, 100), (131, 100, 0), (137, 97, 0), (148, 0, 100), (156, 100, 0), (172, 0, 100), (187, 0, 100), (188, 0, 4), (191, 100, 0), (193, 100, 0), (209, 0, 100), (221, 0, 100), (222, 0, 100), (223, 100, 0), (227, 100, 0), (233, 96, 0), (255, 0, 100), (259, 0, 100), (261, 0, 100), (263, 100, 0), (264, 100, 0), (269, 97, 0), (299, 0, 100), (301, 0, 100), (311, 96, 0), (345, 0, 100), (349, 97, 0), (437, 0, 4), (483, 0, 4), (518, 0, 3), (592, 0, 4), (629, 0, 3), (667, 0, 4), (715, 0, 4), (779, 0, 3), (817, 0, 4), (820, 0, 100), (903, 0, 7), (1045, 0, 11), (1085, 0, 3), (1276, 0, 15), (1316, 0, 3), (1480, 0, 11), (1776, 0, 22), (2236, 0, 36)]
private def uPref_2 : List (ℕ × ℕ × ℕ) := [(47, 97, 0), (55, 0, 100), (57, 0, 100), (61, 100, 0), (62, 0, 100), (67, 100, 0), (71, 100, 0), (73, 100, 0), (85, 0, 100), (86, 0, 100), (91, 0, 100), (93, 0, 100), (94, 0, 4), (101, 100, 0), (103, 100, 0), (105, 100, 0), (107, 100, 0), (109, 100, 0), (115, 0, 100), (116, 0, 100), (119, 0, 100), (139, 100, 0), (140, 100, 0), (141, 0, 3), (143, 0, 100), (198, 96, 0), (199, 100, 0), (203, 0, 100), (205, 0, 100), (215, 0, 100), (234, 100, 0), (239, 96, 0), (241, 100, 0), (246, 0, 100), (247, 0, 100), (281, 100, 0), (283, 97, 0), (285, 0, 100), (287, 0, 100), (315, 100, 0), (317, 100, 0), (319, 0, 100), (323, 0, 100), (325, 0, 4), (367, 100, 0), (369, 0, 3), (423, 0, 4), (470, 0, 4), (661, 86, 0), (1330, 50, 0), (1879, 60, 0), (2663, 39, 0)]
set_option maxHeartbeats 1600000 in
private def sweepG_2 : PLift (sweepG 2500 5001 1730 2499 lRem_2 uRem_2 = true) := ⟨by decide +kernel⟩
private def lRem_3 : List (ℕ × ℕ × ℕ) := [(10001, 0, 1130)]
private def uRem_3 : List (ℕ × ℕ × ℕ) := [(10001, 1105, 0)]
private def lPref_3 : List (ℕ × ℕ × ℕ) := [(47, 96, 0), (51, 0, 100), (57, 0, 100), (58, 0, 100), (59, 100, 0), (65, 0, 100), (66, 100, 0), (70, 100, 0), (71, 100, 0), (77, 0, 100), (78, 100, 0), (86, 0, 100), (87, 0, 100), (93, 0, 100), (94, 0, 4), (95, 0, 100), (97, 100, 0), (101, 100, 0), (103, 100, 0), (105, 100, 0), (107, 100, 0), (116, 0, 100), (119, 0, 100), (123, 0, 100), (124, 0, 100), (131, 100, 0), (137, 97, 0), (148, 0, 100), (156, 100, 0), (172, 0, 100), (187, 0, 100), (188, 0, 4), (191, 100, 0), (193, 100, 0), (209, 0, 100), (221, 0, 100), (222, 0, 100), (223, 100, 0), (227, 100, 0), (233, 96, 0), (255, 0, 100), (259, 0, 100), (261, 0, 100), (263, 100, 0), (264, 100, 0), (269, 97, 0), (299, 0, 100), (301, 0, 100), (311, 96, 0), (345, 0, 100), (349, 97, 0), (437, 0, 4), (483, 0, 4), (518, 0, 3), (592, 0, 4), (629, 0, 3), (667, 0, 4), (715, 0, 4), (779, 0, 3), (817, 0, 4), (820, 0, 100), (903, 0, 7), (1045, 0, 11), (1085, 0, 3), (1276, 0, 15), (1316, 0, 3), (1480, 0, 11), (1776, 0, 22), (2236, 0, 36)]
private def uPref_3 : List (ℕ × ℕ × ℕ) := [(47, 97, 0), (55, 0, 100), (57, 0, 100), (61, 100, 0), (62, 0, 100), (67, 100, 0), (71, 100, 0), (73, 100, 0), (85, 0, 100), (86, 0, 100), (91, 0, 100), (93, 0, 100), (94, 0, 4), (101, 100, 0), (103, 100, 0), (105, 100, 0), (107, 100, 0), (109, 100, 0), (115, 0, 100), (116, 0, 100), (119, 0, 100), (139, 100, 0), (140, 100, 0), (141, 0, 3), (143, 0, 100), (198, 96, 0), (199, 100, 0), (203, 0, 100), (205, 0, 100), (215, 0, 100), (234, 100, 0), (239, 96, 0), (241, 100, 0), (246, 0, 100), (247, 0, 100), (281, 100, 0), (283, 97, 0), (285, 0, 100), (287, 0, 100), (315, 100, 0), (317, 100, 0), (319, 0, 100), (323, 0, 100), (325, 0, 4), (367, 100, 0), (369, 0, 3), (423, 0, 4), (470, 0, 4), (661, 86, 0), (1330, 50, 0), (1879, 60, 0), (2663, 39, 0)]
set_option maxHeartbeats 1600000 in
private def sweepG_3 : PLift (sweepG 2500 7501 1730 2499 lRem_3 uRem_3 = true) := ⟨by decide +kernel⟩

private lemma evalS46_eq_gFunQ (k : ℕ) :
    gFunQ k = (evalS46 k : ℚ) + c47Q * ((k / 47 : ℕ) : ℚ) := by
  unfold gFunQ evalS46 evalS46Pos evalS46Neg suppDE
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.div_one,
    Int.cast_sub, Int.cast_natCast]
  simp only [Nat.cast_add]
  ring

private lemma gFunQ_envelope_bounds {k : ℕ} (hk : 1 ≤ k) :
    (evalStep100 lJumps k : ℚ) / 100 ≤ gFunQ k ∧ gFunQ k ≤ (evalStep100 uJumps k : ℚ) / 100 := by
  by_cases hbig : 10001 ≤ k
  · have hu_tail : evalStep100 uJumps k = 1604 := by
      unfold evalStep100
      have hle : ∀ p ∈ uJumps, p.1 ≤ k := by
        intro p hp; have : uJumps.all (fun q => decide (q.1 ≤ 10001)) = true := by decide
        have := decide_eq_true_eq.mp ((List.all_eq_true.mp this) p hp); omega
      have hmap : uJumps.map (fun p => if p.1 ≤ k then p.2 else 0) = uJumps.map (fun p => p.2) :=
        List.map_congr_left (fun p hp => if_pos (hle p hp))
      rw [hmap]; decide
    have hl_tail : evalStep100 lJumps k = -1400 := by
      unfold evalStep100
      have hle : ∀ p ∈ lJumps, p.1 ≤ k := by
        intro p hp; have : lJumps.all (fun q => decide (q.1 ≤ 10001)) = true := by decide
        have := decide_eq_true_eq.mp ((List.all_eq_true.mp this) p hp); omega
      have hmap : lJumps.map (fun p => if p.1 ≤ k then p.2 else 0) = lJumps.map (fun p => p.2) :=
        List.map_congr_left (fun p hp => if_pos (hle p hp))
      rw [hmap]; decide
    rw [hu_tail, hl_tail]
    have := gFunQ_universal_bounds k; exact ⟨by linarith, by linarith⟩
  · have hadv : ∀ (jumps : List (ℕ × ℤ)) (k cur cur' : ℕ) (rem rem' : List (ℕ × ℕ × ℕ)),
        advanceStep k cur rem = some (cur', rem') →
        rem.Pairwise (fun a b => a.1 < b.1) → (∀ t ∈ rem, k ≤ t.1) →
        (∀ m, k ≤ m → (cur : ℤ) + (rem.map (fun t => if t.1 ≤ m then (t.2.1 : ℤ) - (t.2.2 : ℤ) else 0)).sum = 2000 + evalStep100 jumps m) →
        ((cur' : ℤ) = 2000 + evalStep100 jumps k) ∧
        rem'.Pairwise (fun a b => a.1 < b.1) ∧ (∀ t ∈ rem', k + 1 ≤ t.1) ∧
        (∀ m, k + 1 ≤ m → (cur' : ℤ) + (rem'.map (fun t => if t.1 ≤ m then (t.2.1 : ℤ) - (t.2.2 : ℤ) else 0)).sum = 2000 + evalStep100 jumps m) := by
      intro jumps k cur cur' rem rem' ha hpw hge hinv
      cases rem with
      | nil =>
        unfold advanceStep at ha; simp only [Option.some.injEq, Prod.mk.injEq] at ha
        rcases ha with ⟨rfl, rfl⟩
        refine ⟨by simpa using hinv k le_rfl, List.Pairwise.nil, (fun _ h => nomatch h), fun m hm => hinv m (by omega)⟩
      | cons h0 rest =>
        rcases h0 with ⟨m0, a0, s0⟩
        unfold advanceStep at ha
        obtain ⟨hpw_hd, hpw_tl⟩ := List.pairwise_cons.mp hpw
        have hm0 : k ≤ m0 := hge _ (List.mem_cons_self ..)
        by_cases heq : m0 = k
        · simp only [heq, beq_self_eq_true, ↓reduceIte] at ha
          by_cases hle : s0 ≤ cur + a0
          · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at ha
            rcases ha with ⟨rfl, rfl⟩
            have hsub : ((cur + a0 - s0 : ℕ) : ℤ) = (cur : ℤ) + (a0 : ℤ) - (s0 : ℤ) := by omega
            have hzero_k : (rest.map (fun t => if t.1 ≤ k then (t.2.1 : ℤ) - (t.2.2 : ℤ) else 0)).sum = 0 := by
              have : rest.map (fun t => if t.1 ≤ k then (t.2.1 : ℤ) - (t.2.2 : ℤ) else 0) = rest.map (fun _ => (0 : ℤ)) := by
                refine List.map_congr_left fun t ht => if_neg (by have := hpw_hd t ht; omega)
              rw [this]; simp
            have hinv_k := hinv k le_rfl
            simp only [List.map_cons, List.sum_cons, heq, le_refl, ↓reduceIte, hzero_k, add_zero] at hinv_k
            refine ⟨by linarith, hpw_tl, fun t ht => by have := hpw_hd t ht; omega, fun m hm => ?_⟩
            have hinv_m := hinv m (by omega)
            simp only [List.map_cons, List.sum_cons, heq, show k ≤ m by omega, ↓reduceIte] at hinv_m
            linarith
          · simp only [hle, ↓reduceIte] at ha; cases ha
        · simp only [beq_iff_eq, heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at ha
          rcases ha with ⟨rfl, rfl⟩
          have hzero_k : (((m0, a0, s0) :: rest).map (fun t => if t.1 ≤ k then (t.2.1 : ℤ) - (t.2.2 : ℤ) else 0)).sum = 0 := by
            have hlt : ∀ t ∈ (m0, a0, s0) :: rest, ¬(t.1 ≤ k) := by
              intro t ht; rcases List.mem_cons.mp ht with rfl | ht'
              · omega
              · have := hpw_hd t ht'; omega
            have : ((m0, a0, s0) :: rest).map (fun t => if t.1 ≤ k then (t.2.1 : ℤ) - (t.2.2 : ℤ) else 0) = ((m0, a0, s0) :: rest).map (fun _ => (0 : ℤ)) :=
              List.map_congr_left fun t ht => if_neg (hlt t ht)
            rw [this]; simp
          have hinv_k := hinv k le_rfl; rw [hzero_k, add_zero] at hinv_k
          refine ⟨hinv_k, hpw, fun t ht => ?_, fun m hm => hinv m (by omega)⟩
          rcases List.mem_cons.mp ht with rfl | ht'
          · omega
          · have := hpw_hd t ht'; omega
    have hsweep : ∀ len k0 curL curU remL remU, sweepG len k0 curL curU remL remU = true →
        remL.Pairwise (fun a b => a.1 < b.1) → (∀ t ∈ remL, k0 ≤ t.1) →
        (∀ m, k0 ≤ m → (curL : ℤ) + (remL.map (fun t => if t.1 ≤ m then (t.2.1 : ℤ) - (t.2.2 : ℤ) else 0)).sum = 2000 + evalStep100 lJumps m) →
        remU.Pairwise (fun a b => a.1 < b.1) → (∀ t ∈ remU, k0 ≤ t.1) →
        (∀ m, k0 ≤ m → (curU : ℤ) + (remU.map (fun t => if t.1 ≤ m then (t.2.1 : ℤ) - (t.2.2 : ℤ) else 0)).sum = 2000 + evalStep100 uJumps m) →
        ∀ m, k0 ≤ m → m < k0 + len →
          10000 * evalStep100 lJumps m ≤ 1000000 * evalS46 m - 36023 * ((m / 47 : ℕ) : ℤ) ∧
          1000000 * evalS46 m - 36022 * ((m / 47 : ℕ) : ℤ) ≤ 10000 * evalStep100 uJumps m := by
      intro len; induction len with
      | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ m h1 h2; omega
      | succ len' ih =>
        intro k0 curL curU remL remU hsw hpwL hgeL hinvL hpwU hgeU hinvU m h1 h2
        unfold sweepG at hsw
        cases haL : advanceStep k0 curL remL with
        | none => simp [haL] at hsw
        | some pL =>
          rcases pL with ⟨curL', remL'⟩
          cases haU : advanceStep k0 curU remU with
          | none => simp [haL, haU] at hsw
          | some pU =>
            rcases pU with ⟨curU', remU'⟩
            simp only [haL, haU, Bool.and_eq_true, decide_eq_true_eq] at hsw
            obtain ⟨hcurL, hpwL', hgeL', hinvL'⟩ := hadv lJumps k0 curL curL' remL remL' haL hpwL hgeL hinvL
            obtain ⟨hcurU, hpwU', hgeU', hinvU'⟩ := hadv uJumps k0 curU curU' remU remU' haU hpwU hgeU hinvU
            by_cases heq : m = k0
            · subst heq
              have hL1 : (10000 * (curL' : ℤ) + 1000000 * (evalS46Neg m : ℤ) + 36023 * ((m / 47 : ℕ) : ℤ)) ≤
                  1000000 * (evalS46Pos m : ℤ) + 20000000 := by exact_mod_cast hsw.1.1
              have hU1 : (1000000 * (evalS46Pos m : ℤ) + 20000000) ≤
                  10000 * (curU' : ℤ) + 1000000 * (evalS46Neg m : ℤ) + 36022 * ((m / 47 : ℕ) : ℤ) := by exact_mod_cast hsw.1.2
              unfold evalS46; exact ⟨by linarith, by linarith⟩
            · exact ih (k0 + 1) curL' curU' remL' remU' hsw.2 hpwL' hgeL' hinvL' hpwU' hgeU' hinvU' m (by omega) (by omega)
    have hzip : ∀ (l1 : List (ℕ × ℤ)) (l2 : List (ℕ × ℕ × ℕ)),
        l2 = l1.map (fun p => (p.1, if 0 ≤ p.2 then p.2.toNat else 0, if 0 ≤ p.2 then 0 else (-p.2).toNat)) →
        ∀ m, (2100 : ℤ) + (l2.map (fun t => if t.1 ≤ m then (t.2.1 : ℤ) - (t.2.2 : ℤ) else 0)).sum = 2000 + evalStep100 l1 m := by
      intro l1 l2 hl2 m; subst hl2; unfold evalStep100
      have : ∀ (l : List (ℕ × ℤ)), ((l.map (fun p => (p.1, if 0 ≤ p.2 then p.2.toNat else 0, if 0 ≤ p.2 then 0 else (-p.2).toNat))).map
          (fun t => if t.1 ≤ m then (t.2.1 : ℤ) - (t.2.2 : ℤ) else 0)).sum = (l.map (fun p => if p.1 ≤ m then p.2 else 0)).sum := by
        intro l; induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons, ih]; congr 1
          by_cases hm : a.1 ≤ m
          · simp only [hm, ↓reduceIte]; split_ifs <;> omega
          · simp [hm]
      rw [this l1]; ring
    have hzip_at : ∀ (l1 : List (ℕ × ℤ)) (l2 pref rem : List (ℕ × ℕ × ℕ)) (k0 cur0 : ℕ),
        l2 = l1.map (fun p => (p.1, if 0 ≤ p.2 then p.2.toNat else 0, if 0 ≤ p.2 then 0 else (-p.2).toNat)) →
        l2 = pref ++ rem → (∀ t ∈ pref, t.1 < k0) →
        (cur0 : ℤ) = 2100 + (pref.map (fun t => (t.2.1 : ℤ) - (t.2.2 : ℤ))).sum →
        ∀ m, k0 ≤ m → (cur0 : ℤ) + (rem.map (fun t => if t.1 ≤ m then (t.2.1 : ℤ) - (t.2.2 : ℤ) else 0)).sum = 2000 + evalStep100 l1 m := by
      intro l1 l2 pref rem k0 cur0 hl2 hcat hplt hcur0 m hm
      have h1 := hzip l1 l2 hl2 m
      rw [hcat, List.map_append, List.sum_append] at h1
      have hpmap : pref.map (fun t => if t.1 ≤ m then (t.2.1 : ℤ) - (t.2.2 : ℤ) else 0) = pref.map (fun t => (t.2.1 : ℤ) - (t.2.2 : ℤ)) :=
        List.map_congr_left fun t ht => if_pos (by have := hplt t ht; omega)
      rw [hpmap] at h1; linarith
    have hlN_eq : lJumpsN = lJumps.map (fun p => (p.1, if 0 ≤ p.2 then p.2.toNat else 0, if 0 ≤ p.2 then 0 else (-p.2).toNat)) := by decide
    have huN_eq : uJumpsN = uJumps.map (fun p => (p.1, if 0 ≤ p.2 then p.2.toNat else 0, if 0 ≤ p.2 then 0 else (-p.2).toNat)) := by decide
    have hchk : 10000 * evalStep100 lJumps k ≤ 1000000 * evalS46 k - 36023 * ((k / 47 : ℕ) : ℤ) ∧
        1000000 * evalS46 k - 36022 * ((k / 47 : ℕ) : ℤ) ≤ 10000 * evalStep100 uJumps k := by
      if h0 : k < 2501 then
        exact hsweep 2500 1 2100 2100 lRem_0 uRem_0 sweepG_0.down
          (isStrictInc_pairwise Prod.fst lRem_0 (by decide))
          (fun t ht => decide_eq_true_eq.mp ((List.all_eq_true.mp (show lRem_0.all (fun q => decide (1 ≤ q.1)) = true by decide)) t ht))
          (hzip_at lJumps lJumpsN lPref_0 lRem_0 1 2100 hlN_eq (by decide) (fun t ht => decide_eq_true_eq.mp ((List.all_eq_true.mp (show lPref_0.all (fun q => decide (q.1 < 1)) = true by decide)) t ht)) (by decide))
          (isStrictInc_pairwise Prod.fst uRem_0 (by decide))
          (fun t ht => decide_eq_true_eq.mp ((List.all_eq_true.mp (show uRem_0.all (fun q => decide (1 ≤ q.1)) = true by decide)) t ht))
          (hzip_at uJumps uJumpsN uPref_0 uRem_0 1 2100 huN_eq (by decide) (fun t ht => decide_eq_true_eq.mp ((List.all_eq_true.mp (show uPref_0.all (fun q => decide (q.1 < 1)) = true by decide)) t ht)) (by decide)) k (by omega) h0
      else
      if h1 : k < 5001 then
        exact hsweep 2500 2501 1730 2460 lRem_1 uRem_1 sweepG_1.down
          (isStrictInc_pairwise Prod.fst lRem_1 (by decide))
          (fun t ht => decide_eq_true_eq.mp ((List.all_eq_true.mp (show lRem_1.all (fun q => decide (2501 ≤ q.1)) = true by decide)) t ht))
          (hzip_at lJumps lJumpsN lPref_1 lRem_1 2501 1730 hlN_eq (by decide) (fun t ht => decide_eq_true_eq.mp ((List.all_eq_true.mp (show lPref_1.all (fun q => decide (q.1 < 2501)) = true by decide)) t ht)) (by decide))
          (isStrictInc_pairwise Prod.fst uRem_1 (by decide))
          (fun t ht => decide_eq_true_eq.mp ((List.all_eq_true.mp (show uRem_1.all (fun q => decide (2501 ≤ q.1)) = true by decide)) t ht))
          (hzip_at uJumps uJumpsN uPref_1 uRem_1 2501 2460 huN_eq (by decide) (fun t ht => decide_eq_true_eq.mp ((List.all_eq_true.mp (show uPref_1.all (fun q => decide (q.1 < 2501)) = true by decide)) t ht)) (by decide)) k (by omega) h1
      else
      if h2 : k < 7501 then
        exact hsweep 2500 5001 1730 2499 lRem_2 uRem_2 sweepG_2.down
          (isStrictInc_pairwise Prod.fst lRem_2 (by decide))
          (fun t ht => decide_eq_true_eq.mp ((List.all_eq_true.mp (show lRem_2.all (fun q => decide (5001 ≤ q.1)) = true by decide)) t ht))
          (hzip_at lJumps lJumpsN lPref_2 lRem_2 5001 1730 hlN_eq (by decide) (fun t ht => decide_eq_true_eq.mp ((List.all_eq_true.mp (show lPref_2.all (fun q => decide (q.1 < 5001)) = true by decide)) t ht)) (by decide))
          (isStrictInc_pairwise Prod.fst uRem_2 (by decide))
          (fun t ht => decide_eq_true_eq.mp ((List.all_eq_true.mp (show uRem_2.all (fun q => decide (5001 ≤ q.1)) = true by decide)) t ht))
          (hzip_at uJumps uJumpsN uPref_2 uRem_2 5001 2499 huN_eq (by decide) (fun t ht => decide_eq_true_eq.mp ((List.all_eq_true.mp (show uPref_2.all (fun q => decide (q.1 < 5001)) = true by decide)) t ht)) (by decide)) k (by omega) h2
      else
      exact hsweep 2500 7501 1730 2499 lRem_3 uRem_3 sweepG_3.down
        (isStrictInc_pairwise Prod.fst lRem_3 (by decide))
        (fun t ht => decide_eq_true_eq.mp ((List.all_eq_true.mp (show lRem_3.all (fun q => decide (7501 ≤ q.1)) = true by decide)) t ht))
        (hzip_at lJumps lJumpsN lPref_3 lRem_3 7501 1730 hlN_eq (by decide) (fun t ht => decide_eq_true_eq.mp ((List.all_eq_true.mp (show lPref_3.all (fun q => decide (q.1 < 7501)) = true by decide)) t ht)) (by decide))
        (isStrictInc_pairwise Prod.fst uRem_3 (by decide))
        (fun t ht => decide_eq_true_eq.mp ((List.all_eq_true.mp (show uRem_3.all (fun q => decide (7501 ≤ q.1)) = true by decide)) t ht))
        (hzip_at uJumps uJumpsN uPref_3 uRem_3 7501 2499 huN_eq (by decide) (fun t ht => decide_eq_true_eq.mp ((List.all_eq_true.mp (show uPref_3.all (fun q => decide (q.1 < 7501)) = true by decide)) t ht)) (by decide)) k (by omega) (by omega)
    rw [evalS46_eq_gFunQ]
    obtain ⟨hc1, hc2⟩ := c47Q_bounds
    have hq0 : (0 : ℚ) ≤ ((k / 47 : ℕ) : ℚ) := by positivity
    have h1q : (10000 : ℚ) * (evalStep100 lJumps k : ℚ) ≤ 1000000 * (evalS46 k : ℚ) - 36023 * ((k / 47 : ℕ) : ℚ) := by
      have := Int.cast_le (R := ℚ).mpr hchk.1; push_cast at this; exact this
    have h2q : (1000000 : ℚ) * (evalS46 k : ℚ) - 36022 * ((k / 47 : ℕ) : ℚ) ≤ 10000 * (evalStep100 uJumps k : ℚ) := by
      have := Int.cast_le (R := ℚ).mpr hchk.2; push_cast at this; exact this
    exact ⟨by nlinarith, by nlinarith⟩

private lemma sum_step_eq_psi {x : ℝ} (hx : 0 ≤ x) (jumps : List (ℕ × ℤ))
    (hpos : ∀ p ∈ jumps, 1 ≤ p.1) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, ((evalStep100 jumps ⌊x / (n : ℝ)⌋₊ : ℝ) / 100) * Λ n) =
      ψ x + (jumps.map (fun p => ((p.2 : ℝ) / 100) * ψ (x / (p.1 : ℝ)))).sum := by
  have hexp : ∀ n ∈ Ioc 0 ⌊x⌋₊,
      ((evalStep100 jumps ⌊x / (n : ℝ)⌋₊ : ℝ) / 100) * Λ n =
        Λ n + (jumps.map (fun p => if p.1 ≤ ⌊x / (n : ℝ)⌋₊ then ((p.2 : ℝ) / 100) * Λ n else 0)).sum := by
    intro n _; unfold evalStep100
    have hgo : ∀ (l : List (ℕ × ℤ)),
        (((l.map (fun p => if p.1 ≤ ⌊x / (n : ℝ)⌋₊ then p.2 else 0)).sum : ℤ) : ℝ) / 100 * Λ n =
          (l.map (fun p => if p.1 ≤ ⌊x / (n : ℝ)⌋₊ then ((p.2 : ℝ) / 100) * Λ n else 0)).sum := by
      intro l; induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div, add_mul, ih]
        split_ifs <;> simp
    rw [Int.cast_add, Int.cast_ofNat, add_div, show (100 : ℝ) / 100 = 1 by norm_num, add_mul, one_mul, hgo]
  rw [sum_congr rfl hexp, sum_add_distrib]
  congr 1
  -- Interchange Finset.sum and List.sum:
  have hinter : ∀ (l : List (ℕ × ℤ)), (∀ p ∈ l, 1 ≤ p.1) →
      (∑ n ∈ Ioc 0 ⌊x⌋₊, (l.map (fun p => if p.1 ≤ ⌊x / (n : ℝ)⌋₊ then ((p.2 : ℝ) / 100) * Λ n else 0)).sum) =
        (l.map (fun p => ((p.2 : ℝ) / 100) * ψ (x / (p.1 : ℝ)))).sum := by
    intro l hl; induction l with
    | nil => simp
    | cons p t ih =>
      simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih (fun q hq => hl q (List.mem_cons_of_mem p hq))]
      congr 1
      have hp1 : 1 ≤ p.1 := hl p (List.mem_cons_self ..)
      rw [← sum_filter, ← Finset.mul_sum]; unfold Chebyshev.psi; congr 1
      refine sum_congr ?_ (fun _ _ => rfl)
      ext n; simp only [mem_filter, mem_Ioc]; constructor
      · rintro ⟨⟨hn0, _⟩, hle⟩
        refine ⟨hn0, (Nat.le_floor_iff (by positivity)).2 ?_⟩
        have h1 : (p.1 : ℝ) ≤ x / (n : ℝ) := (Nat.le_floor_iff (by positivity)).1 hle
        rw [le_div_iff₀ (by exact_mod_cast hn0)] at h1
        rw [le_div_iff₀ (by exact_mod_cast (show 0 < p.1 by omega))]; linarith
      · rintro ⟨hn0, hle⟩
        have h1 : (n : ℝ) ≤ x / (p.1 : ℝ) := (Nat.le_floor_iff (by positivity)).1 hle
        have h2 : (n : ℝ) ≤ x := h1.trans (div_le_self hx (by exact_mod_cast hp1))
        refine ⟨⟨hn0, (Nat.le_floor_iff hx).2 h2⟩, (Nat.le_floor_iff (by positivity)).2 ?_⟩
        rw [le_div_iff₀ (by exact_mod_cast (show 0 < p.1 by omega))] at h1
        rw [le_div_iff₀ (by exact_mod_cast hn0)]; linarith
  exact hinter jumps hpos

private lemma psi_global_bounds : ∀ x : ℝ, 0 ≤ x →
    (968 : ℝ) / 1000 * x - 46 / 10 ≤ ψ x ∧ ψ x ≤ (1032 : ℝ) / 1000 * x + 85 / 100 := by
  -- Strong induction on N = ⌊x⌋₊:
  have hmain : ∀ N : ℕ, ∀ x : ℝ, 0 ≤ x → ⌊x⌋₊ = N →
      (968 : ℝ) / 1000 * x - 46 / 10 ≤ ψ x ∧ ψ x ≤ (1032 : ℝ) / 1000 * x + 85 / 100 := by
    intro N
    induction N using Nat.strongRecOn with
    | ind N ih =>
      intro x hx hN
      by_cases hlt : x < 65536
      · exact psi_base_bounds hx hlt
      · have hx65 : 65536 ≤ x := le_of_not_gt hlt
        have hN65 : 65536 ≤ N := by rw [← hN]; exact (Nat.le_floor_iff hx).2 hx65
        have hu_pos : ∀ p ∈ uJumps, 47 ≤ p.1 := by
          intro p hp; have : uJumps.all (fun q => decide (47 ≤ q.1)) = true := by decide
          exact decide_eq_true_eq.mp ((List.all_eq_true.mp this) p hp)
        have hl_pos : ∀ p ∈ lJumps, 47 ≤ p.1 := by
          intro p hp; have : lJumps.all (fun q => decide (47 ≤ q.1)) = true := by decide
          exact decide_eq_true_eq.mp ((List.all_eq_true.mp this) p hp)
        -- Step-envelope inequalities on Ufun x:
        have hU_le : Ufun x ≤ ψ x + (uJumps.map (fun p => ((p.2 : ℝ) / 100) * ψ (x / (p.1 : ℝ)))).sum := by
          rw [Ufun_eq_sum_gFun hx, ← sum_step_eq_psi hx uJumps (fun p hp => by have := hu_pos p hp; omega)]
          refine Finset.sum_le_sum fun n hn => ?_
          obtain ⟨hn0, hnle⟩ := mem_Ioc.mp hn
          have hfl1 : 1 ≤ ⌊x / (n : ℝ)⌋₊ := by
            rw [Nat.one_le_floor_iff, one_le_div (by exact_mod_cast hn0)]
            exact (Nat.le_floor_iff hx).1 hnle
          have hgb : (gFunQ ⌊x / (n : ℝ)⌋₊ : ℝ) ≤ (evalStep100 uJumps ⌊x / (n : ℝ)⌋₊ : ℝ) / 100 := by
            exact_mod_cast (gFunQ_envelope_bounds hfl1).2
          exact mul_le_mul_of_nonneg_right hgb ArithmeticFunction.vonMangoldt_nonneg
        have hU_ge : ψ x + (lJumps.map (fun p => ((p.2 : ℝ) / 100) * ψ (x / (p.1 : ℝ)))).sum ≤ Ufun x := by
          rw [Ufun_eq_sum_gFun hx, ← sum_step_eq_psi hx lJumps (fun p hp => by have := hl_pos p hp; omega)]
          refine Finset.sum_le_sum fun n hn => ?_
          obtain ⟨hn0, hnle⟩ := mem_Ioc.mp hn
          have hfl1 : 1 ≤ ⌊x / (n : ℝ)⌋₊ := by
            rw [Nat.one_le_floor_iff, one_le_div (by exact_mod_cast hn0)]
            exact (Nat.le_floor_iff hx).1 hnle
          have hgb : (evalStep100 lJumps ⌊x / (n : ℝ)⌋₊ : ℝ) / 100 ≤ (gFunQ ⌊x / (n : ℝ)⌋₊ : ℝ) := by
            exact_mod_cast (gFunQ_envelope_bounds hfl1).1
          exact mul_le_mul_of_nonneg_right hgb ArithmeticFunction.vonMangoldt_nonneg
        -- Apply IH to each jump term (since p.1 >= 47 implies ⌊x / p.1⌋₊ < N!):
        have hIH_jump : ∀ p : ℕ × ℤ, 47 ≤ p.1 →
            (968 : ℝ) / 1000 * (x / p.1) - 46 / 10 ≤ ψ (x / p.1) ∧
            ψ (x / p.1) ≤ (1032 : ℝ) / 1000 * (x / p.1) + 85 / 100 := by
          intro p hp47
          have hfl_lt : ⌊x / (p.1 : ℝ)⌋₊ < N := by
            rw [Nat.floor_lt (by positivity), div_lt_iff₀ (by exact_mod_cast (show 0 < p.1 by omega))]
            have hlt1 : x < (N : ℝ) + 1 := by rw [← hN]; exact Nat.lt_floor_add_one x
            have hpR : (47 : ℝ) ≤ p.1 := by exact_mod_cast hp47
            have hNR : (65536 : ℝ) ≤ N := by exact_mod_cast hN65
            nlinarith
          exact ih ⌊x / (p.1 : ℝ)⌋₊ hfl_lt (x / p.1) (by positivity) rfl
        -- Sum jump bounds linearly in x:
        let jumpSlopeU : ℕ × ℤ → ℚ := fun p => if 0 ≤ p.2 then (p.2 : ℚ) / 100 * (1032 / 1000) / p.1 else (p.2 : ℚ) / 100 * (968 / 1000) / p.1
        let jumpConstU : ℕ × ℤ → ℚ := fun p => if 0 ≤ p.2 then (p.2 : ℚ) / 100 * (85 / 100) else (p.2 : ℚ) / 100 * (-46 / 10)
        let jumpSlopeL : ℕ × ℤ → ℚ := fun p => if 0 ≤ p.2 then (p.2 : ℚ) / 100 * (968 / 1000) / p.1 else (p.2 : ℚ) / 100 * (1032 / 1000) / p.1
        let jumpConstL : ℕ × ℤ → ℚ := fun p => if 0 ≤ p.2 then (p.2 : ℚ) / 100 * (-46 / 10) else (p.2 : ℚ) / 100 * (85 / 100)
        have hsumU : (uJumps.map (fun p => ((p.2 : ℝ) / 100) * ψ (x / p.1))).sum ≤
            ((uJumps.map jumpSlopeU).sum : ℝ) * x + ((uJumps.map jumpConstU).sum : ℝ) := by
          have hgo : ∀ (l : List (ℕ × ℤ)), (∀ p ∈ l, 47 ≤ p.1) →
              (l.map (fun p => ((p.2 : ℝ) / 100) * ψ (x / p.1))).sum ≤
                ((l.map jumpSlopeU).sum : ℝ) * x + ((l.map jumpConstU).sum : ℝ) := by
            intro l hl; induction l with
            | nil => simp
            | cons p t ih =>
              have ht := ih (fun q hq => hl q (List.mem_cons_of_mem p hq))
              obtain ⟨hlp, hup⟩ := hIH_jump p (hl p (List.mem_cons_self ..))
              simp only [List.map_cons, List.sum_cons, Rat.cast_add, add_mul]
              have hhead : ((p.2 : ℝ) / 100) * ψ (x / p.1) ≤ (jumpSlopeU p : ℝ) * x + (jumpConstU p : ℝ) := by
                dsimp [jumpSlopeU, jumpConstU]; split_ifs with h0
                · have h0R : (0 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast h0
                  have hmul := mul_le_mul_of_nonneg_left hup (by linarith : (0 : ℝ) ≤ (p.2 : ℝ) / 100)
                  push_cast
                  have hrew : (p.2 : ℝ) / 100 * (1032 / 1000 * (x / p.1) + 85 / 100) =
                      (p.2 : ℝ) / 100 * (1032 / 1000) / p.1 * x + (p.2 : ℝ) / 100 * (85 / 100) := by ring
                  linarith
                · have h0R : (p.2 : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge h0)
                  have hmul := mul_le_mul_of_nonpos_left hlp (by linarith : (p.2 : ℝ) / 100 ≤ 0)
                  push_cast
                  have hrew : (p.2 : ℝ) / 100 * (968 / 1000 * (x / p.1) - 46 / 10) =
                      (p.2 : ℝ) / 100 * (968 / 1000) / p.1 * x + (p.2 : ℝ) / 100 * (-46 / 10) := by ring
                  linarith
              linarith
          exact hgo uJumps hu_pos
        have hsumL : ((lJumps.map jumpSlopeL).sum : ℝ) * x + ((lJumps.map jumpConstL).sum : ℝ) ≤
            (lJumps.map (fun p => ((p.2 : ℝ) / 100) * ψ (x / p.1))).sum := by
          have hgo : ∀ (l : List (ℕ × ℤ)), (∀ p ∈ l, 47 ≤ p.1) →
              ((l.map jumpSlopeL).sum : ℝ) * x + ((l.map jumpConstL).sum : ℝ) ≤
                (l.map (fun p => ((p.2 : ℝ) / 100) * ψ (x / p.1))).sum := by
            intro l hl; induction l with
            | nil => simp
            | cons p t ih =>
              have ht := ih (fun q hq => hl q (List.mem_cons_of_mem p hq))
              obtain ⟨hlp, hup⟩ := hIH_jump p (hl p (List.mem_cons_self ..))
              simp only [List.map_cons, List.sum_cons, Rat.cast_add, add_mul]
              have hhead : (jumpSlopeL p : ℝ) * x + (jumpConstL p : ℝ) ≤ ((p.2 : ℝ) / 100) * ψ (x / p.1) := by
                dsimp [jumpSlopeL, jumpConstL]; split_ifs with h0
                · have h0R : (0 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast h0
                  have hmul := mul_le_mul_of_nonneg_left hlp (by linarith : (0 : ℝ) ≤ (p.2 : ℝ) / 100)
                  push_cast
                  have hrew : (p.2 : ℝ) / 100 * (968 / 1000 * (x / p.1) - 46 / 10) =
                      (p.2 : ℝ) / 100 * (968 / 1000) / p.1 * x + (p.2 : ℝ) / 100 * (-46 / 10) := by ring
                  linarith
                · have h0R : (p.2 : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge h0)
                  have hmul := mul_le_mul_of_nonpos_left hup (by linarith : (p.2 : ℝ) / 100 ≤ 0)
                  push_cast
                  have hrew : (p.2 : ℝ) / 100 * (1032 / 1000 * (x / p.1) + 85 / 100) =
                      (p.2 : ℝ) / 100 * (1032 / 1000) / p.1 * x + (p.2 : ℝ) / 100 * (85 / 100) := by ring
                  linarith
              linarith
          exact hgo lJumps hl_pos
        -- Exact rational inequalities on jump slopes/constants via pure ℤ arithmetic:
        let jumpSlopeU_hi9 : ℕ × ℤ → ℤ := fun p => Int.ediv ((if 0 ≤ p.2 then p.2 * 10320000 else p.2 * 9680000) + (p.1 : ℤ) - 1) (p.1 : ℤ)
        let jumpConstU_i4 : ℕ × ℤ → ℤ := fun p => if 0 ≤ p.2 then p.2 * 85 else p.2 * (-460)
        let jumpSlopeL_lo9 : ℕ × ℤ → ℤ := fun p => Int.ediv (if 0 ≤ p.2 then p.2 * 9680000 else p.2 * 10320000) (p.1 : ℤ)
        let jumpConstL_i4 : ℕ × ℤ → ℤ := fun p => if 0 ≤ p.2 then p.2 * (-460) else p.2 * 85
        have hjsU_q : (uJumps.map jumpSlopeU).sum ≤ (28011 : ℚ) / 1000000 := by
          have hgo : ∀ (l : List (ℕ × ℤ)), (∀ p ∈ l, 47 ≤ p.1) → (l.map jumpSlopeU).sum ≤ ((l.map jumpSlopeU_hi9).sum : ℚ) / 1000000000 := by
            intro l hl; induction l with
            | nil => simp
            | cons p t ih =>
              have hp47 := hl p (List.mem_cons_self ..)
              have hih := ih (fun q hq => hl q (List.mem_cons_of_mem p hq))
              simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div]
              have hpt : jumpSlopeU p ≤ (jumpSlopeU_hi9 p : ℚ) / 1000000000 := by
                dsimp [jumpSlopeU, jumpSlopeU_hi9]
                have hdpos : (0 : ℤ) < (p.1 : ℤ) := by omega
                have hstep := div_le_div_of_nonneg_right (div_le_int_ediv_ceil (a := if 0 ≤ p.2 then p.2 * 10320000 else p.2 * 9680000) hdpos) (by norm_num : (0 : ℚ) ≤ 1000000000)
                split_ifs at hstep ⊢ <;> (push_cast at hstep; exact (by ring : _ = _).trans_le hstep)
              linarith
          have hsum_i : (uJumps.map jumpSlopeU_hi9).sum ≤ 28011000 := by decide +kernel
          have hsum_q : ((uJumps.map jumpSlopeU_hi9).sum : ℚ) ≤ (28011000 : ℚ) := by exact_mod_cast hsum_i
          linarith [hgo uJumps hu_pos]
        have hjcU_q : (uJumps.map jumpConstU).sum ≤ (12299 : ℚ) / 100 := by
          have hgo : ∀ (l : List (ℕ × ℤ)), (l.map jumpConstU).sum = ((l.map jumpConstU_i4).sum : ℚ) / 10000 := by
            intro l; induction l with
            | nil => simp
            | cons p t ih =>
              simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div, ih]; congr 1
              dsimp [jumpConstU, jumpConstU_i4]; split_ifs <;> push_cast <;> ring
          have hsum_i : (uJumps.map jumpConstU_i4).sum ≤ 1229900 := by decide +kernel
          have hsum_q : ((uJumps.map jumpConstU_i4).sum : ℚ) ≤ (1229900 : ℚ) := by exact_mod_cast hsum_i
          rw [hgo uJumps]; linarith
        have hjsL_q : (-26920 : ℚ) / 1000000 ≤ (lJumps.map jumpSlopeL).sum := by
          have hgo : ∀ (l : List (ℕ × ℤ)), (∀ p ∈ l, 47 ≤ p.1) → ((l.map jumpSlopeL_lo9).sum : ℚ) / 1000000000 ≤ (l.map jumpSlopeL).sum := by
            intro l hl; induction l with
            | nil => simp
            | cons p t ih =>
              have hp47 := hl p (List.mem_cons_self ..)
              have hih := ih (fun q hq => hl q (List.mem_cons_of_mem p hq))
              simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div]
              have hpt : (jumpSlopeL_lo9 p : ℚ) / 1000000000 ≤ jumpSlopeL p := by
                dsimp [jumpSlopeL, jumpSlopeL_lo9]
                have hdpos : (0 : ℤ) < (p.1 : ℤ) := by omega
                have hstep := div_le_div_of_nonneg_right (int_ediv_le_div (a := if 0 ≤ p.2 then p.2 * 9680000 else p.2 * 10320000) hdpos) (by norm_num : (0 : ℚ) ≤ 1000000000)
                split_ifs at hstep ⊢ <;> (push_cast at hstep; exact hstep.trans_eq (by ring))
              linarith
          have hsum_i : -26920000 ≤ (lJumps.map jumpSlopeL_lo9).sum := by decide +kernel
          have hsum_q : (-26920000 : ℚ) ≤ ((lJumps.map jumpSlopeL_lo9).sum : ℚ) := by exact_mod_cast hsum_i
          linarith [hgo lJumps hl_pos]
        have hjcL_q : (-14241 : ℚ) / 100 ≤ (lJumps.map jumpConstL).sum := by
          have hgo : ∀ (l : List (ℕ × ℤ)), (l.map jumpConstL).sum = ((l.map jumpConstL_i4).sum : ℚ) / 10000 := by
            intro l; induction l with
            | nil => simp
            | cons p t ih =>
              simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div, ih]; congr 1
              dsimp [jumpConstL, jumpConstL_i4]; split_ifs <;> push_cast <;> ring
          have hsum_i : -1424100 ≤ (lJumps.map jumpConstL_i4).sum := by decide +kernel
          have hsum_q : (-1424100 : ℚ) ≤ ((lJumps.map jumpConstL_i4).sum : ℚ) := by exact_mod_cast hsum_i
          rw [hgo lJumps]; linarith
        have hjsUR : ((uJumps.map jumpSlopeU).sum : ℝ) ≤ (28011 : ℝ) / 1000000 := by simpa using Rat.cast_le (K := ℝ).mpr hjsU_q
        have hjcUR : ((uJumps.map jumpConstU).sum : ℝ) ≤ (12299 : ℝ) / 100 := by simpa using Rat.cast_le (K := ℝ).mpr hjcU_q
        have hjsLR : (-26920 : ℝ) / 1000000 ≤ ((lJumps.map jumpSlopeL).sum : ℝ) := by simpa using Rat.cast_le (K := ℝ).mpr hjsL_q
        have hjcLR : (-14241 : ℝ) / 100 ≤ ((lJumps.map jumpConstL).sum : ℝ) := by simpa using Rat.cast_le (K := ℝ).mpr hjcL_q
        obtain ⟨hSt_lo, hSt_hi⟩ := Ufun_stirling_bounds (by linarith : 47 ≤ x)
        have hlogx_lin : Real.log x ≤ 10091 / 1000 + x / 65536 := by
          have h1 : Real.log (x / 65536) ≤ x / 65536 - 1 := Real.log_le_sub_one_of_pos (by positivity)
          rw [Real.log_div (by linarith) (by norm_num)] at h1
          have h2 : Real.log (65536 : ℝ) = 16 * Real.log 2 := by
            rw [show (65536 : ℝ) = (2 : ℝ) ^ (16 : ℕ) by norm_num, Real.log_pow]; ring
          linarith [Real.log_two_lt_d9]
        constructor <;> nlinarith
  intro x hx; exact hmain ⌊x⌋₊ x hx rfl

/-! ## Section 5: Interval Abel summation + Costa-Pereira for `n ≥ 65536` -/

private lemma psi_17_ge_16 : (16 : ℝ) ≤ ψ 17 := by
  have hsub : ({2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17} : Finset ℕ) ⊆ Ioc 0 17 := by decide
  have hge : ∑ m ∈ ({2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17} : Finset ℕ), Λ m ≤ ψ 17 := by
    unfold Chebyshev.psi
    rw [show ⌊(17 : ℝ)⌋₊ = 17 by norm_num]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hsum : ∑ m ∈ ({2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17} : Finset ℕ), Λ m =
      4 * Real.log 2 + 2 * Real.log 3 + Real.log 5 + Real.log 7 + Real.log 11 + Real.log 13 + Real.log 17 := by
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    have h2 : Λ 2 = Real.log 2 := ArithmeticFunction.vonMangoldt_apply_prime (by decide)
    have h3 : Λ 3 = Real.log 3 := ArithmeticFunction.vonMangoldt_apply_prime (by decide)
    have h5 : Λ 5 = Real.log 5 := ArithmeticFunction.vonMangoldt_apply_prime (by decide)
    have h7 : Λ 7 = Real.log 7 := ArithmeticFunction.vonMangoldt_apply_prime (by decide)
    have h11 : Λ 11 = Real.log 11 := ArithmeticFunction.vonMangoldt_apply_prime (by decide)
    have h13 : Λ 13 = Real.log 13 := ArithmeticFunction.vonMangoldt_apply_prime (by decide)
    have h17 : Λ 17 = Real.log 17 := ArithmeticFunction.vonMangoldt_apply_prime (by decide)
    have h4 : Λ 4 = Real.log 2 := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num), h2]
    have h8 : Λ 8 = Real.log 2 := by rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num), h2]
    have h16 : Λ 16 = Real.log 2 := by rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num), h2]
    have h9 : Λ 9 = Real.log 3 := by rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num), h3]
    rw [h2, h3, h4, h5, h7, h8, h9, h11, h13, h16, h17]; ring
  have hlog_eq : 4 * Real.log 2 + 2 * Real.log 3 + Real.log 5 + Real.log 7 + Real.log 11 + Real.log 13 + Real.log 17 =
      Real.log (12252240 : ℝ) := by
    rw [show (12252240 : ℝ) = (2 : ℝ) ^ 4 * (3 : ℝ) ^ 2 * 5 * 7 * 11 * 13 * 17 by norm_num]
    repeat rw [Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_pow, Real.log_pow]; ring
  have hpow : (2 : ℝ) ^ (47 : ℕ) ≤ (12252240 : ℝ) ^ (2 : ℕ) := by norm_num
  have hlg := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlg; norm_num at hlg
  linarith [Real.log_two_gt_d9]

private lemma theta_bounds_large {x : ℝ} (hx : 5041 ≤ x) :
    (968 : ℝ) / 1000 * x - 1373 / 1000 * Real.sqrt x - 73 / 10 ≤ θ x ∧
    θ x ≤ (1032 : ℝ) / 1000 * x - 968 / 1000 * Real.sqrt x - 105 / 10 := by
  have hx0 : 0 ≤ x := by linarith
  obtain ⟨hpl, hpu⟩ := psi_global_bounds x hx0
  have hsq_pos : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hsq_rpow : x ^ ((2 : ℝ)⁻¹) = Real.sqrt x := by rw [Real.sqrt_eq_rpow, one_div]
  constructor
  · have hcp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
    have h2 := (psi_global_bounds (x ^ ((2 : ℝ)⁻¹)) (by positivity)).2
    have h3 := (psi_global_bounds (x ^ ((3 : ℝ)⁻¹)) (by positivity)).2
    have h5 := (psi_global_bounds (x ^ ((5 : ℝ)⁻¹)) (by positivity)).2
    have hr3 : x ^ ((3 : ℝ)⁻¹) ≤ (25 : ℝ) / 100 * Real.sqrt x := by
      rw [← hsq_rpow]
      have hpow : (x ^ ((3 : ℝ)⁻¹)) ^ (6 : ℕ) ≤ ((25 : ℝ) / 100 * x ^ ((2 : ℝ)⁻¹)) ^ (6 : ℕ) := by
        rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx0, ← Real.rpow_mul hx0]
        rw [show (3 : ℝ)⁻¹ * (6 : ℕ) = (2 : ℕ) by norm_num, show (2 : ℝ)⁻¹ * (6 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
        have h1 : (1 : ℝ) ≤ ((25 : ℝ) / 100) ^ 6 * x := by norm_num; linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ x ^ 2)
        linarith [show x ^ 2 * (((25 : ℝ) / 100) ^ 6 * x) = ((25 : ℝ) / 100) ^ 6 * x ^ 3 by ring]
      exact le_of_pow_le_pow_left₀ (by norm_num : 6 ≠ 0) (by positivity) hpow
    have hr5 : x ^ ((5 : ℝ)⁻¹) ≤ (8 : ℝ) / 100 * Real.sqrt x := by
      rw [← hsq_rpow]
      have hpow : (x ^ ((5 : ℝ)⁻¹)) ^ (10 : ℕ) ≤ ((8 : ℝ) / 100 * x ^ ((2 : ℝ)⁻¹)) ^ (10 : ℕ) := by
        rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx0, ← Real.rpow_mul hx0]
        rw [show (5 : ℝ)⁻¹ * (10 : ℕ) = (2 : ℕ) by norm_num, show (2 : ℝ)⁻¹ * (10 : ℕ) = (5 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
        have hx3 : (5041 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx 3
        have h1 : (1 : ℝ) ≤ ((8 : ℝ) / 100) ^ 10 * x ^ 3 := by norm_num at hx3 ⊢; linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ x ^ 2)
        linarith [show x ^ 2 * (((8 : ℝ) / 100) ^ 10 * x ^ 3) = ((8 : ℝ) / 100) ^ 10 * x ^ 5 by ring]
      exact le_of_pow_le_pow_left₀ (by norm_num : 10 ≠ 0) (by positivity) hpow
    rw [hsq_rpow] at hcp h2; linarith
  · have hcp := Chebyshev.psi_sub_theta_ge_psi_add_psi_add_psi hx0
    have h2 := (psi_global_bounds (x ^ ((2 : ℝ)⁻¹)) (by positivity)).1
    rw [hsq_rpow] at hcp h2
    have h17 : (17 : ℝ) ≤ x ^ ((3 : ℝ)⁻¹) := by
      have hpow : (17 : ℝ) ^ (3 : ℕ) ≤ (x ^ ((3 : ℝ)⁻¹)) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx0, show (3 : ℝ)⁻¹ * (3 : ℕ) = (1 : ℕ) by norm_num, Real.rpow_natCast, pow_one]
        norm_num; linarith
      exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) hpow
    have h3 : (16 : ℝ) ≤ ψ (x ^ ((3 : ℝ)⁻¹)) := psi_17_ge_16.trans (Chebyshev.psi_mono h17)
    have h7 : 0 ≤ ψ (x ^ ((7 : ℝ)⁻¹)) := Chebyshev.psi_nonneg _
    linarith

private lemma primeCounting_diff_abel {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (Nat.primeCounting ⌊b⌋₊ : ℝ) - (Nat.primeCounting ⌊a⌋₊ : ℝ) =
      θ b / Real.log b - θ a / Real.log a + ∫ t in a..b, θ t / (t * Real.log t ^ 2) := by
  rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral (ha.trans hab),
      Chebyshev.primeCounting_eq_theta_div_log_add_integral ha]
  have hint1 : IntervalIntegrable (fun t => θ t / (t * Real.log t ^ 2)) MeasureTheory.volume 2 a := by
    rw [intervalIntegrable_iff, Set.uIoc_of_le ha]
    exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq a).mono_set Set.Ioc_subset_Icc_self
  have hint2 : IntervalIntegrable (fun t => θ t / (t * Real.log t ^ 2)) MeasureTheory.volume a b := by
    rw [intervalIntegrable_iff, Set.uIoc_of_le hab]
    exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq b).mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc ha le_rfl))
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]; ring

private lemma int_theta_le {a b C : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hC : ∀ t ∈ Set.Icc a b, θ t ≤ C * t) :
    ∫ t in a..b, θ t / (t * Real.log t ^ 2) ≤ C * (b - a) / Real.log a ^ 2 := by
  have hint1 : IntervalIntegrable (fun t => θ t / (t * Real.log t ^ 2)) MeasureTheory.volume a b := by
    rw [intervalIntegrable_iff, Set.uIoc_of_le hab]
    exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq b).mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc ha le_rfl))
  have hmono : ∫ t in a..b, θ t / (t * Real.log t ^ 2) ≤ ∫ _ in a..b, C / Real.log a ^ 2 := by
    refine intervalIntegral.integral_mono_on hab hint1 intervalIntegrable_const fun t ht => ?_
    have ht0 : 0 < t := by linarith [ht.1]
    have hla : 0 < Real.log a := Real.log_pos (by linarith)
    have hlt : Real.log a ≤ Real.log t := Real.log_le_log (by linarith) ht.1
    calc θ t / (t * Real.log t ^ 2) ≤ (C * t) / (t * Real.log t ^ 2) := by
            exact div_le_div_of_nonneg_right (hC t ht) (by positivity)
      _ = C / Real.log t ^ 2 := by field_simp
      _ ≤ C / Real.log a ^ 2 := by
            have hC0 : 0 ≤ C := by
              have := (Chebyshev.theta_nonneg t).trans (hC t ht); nlinarith
            exact div_le_div_of_nonneg_left hC0 (by positivity) (pow_le_pow_left₀ hla.le hlt 2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  linarith [show (b - a) * (C / Real.log a ^ 2) = C * (b - a) / Real.log a ^ 2 by ring]

private lemma int_theta_ge {a b C : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (hC0 : 0 ≤ C)
    (hC : ∀ t ∈ Set.Icc a b, C * t ≤ θ t) :
    C * (b - a) / Real.log b ^ 2 ≤ ∫ t in a..b, θ t / (t * Real.log t ^ 2) := by
  have hint1 : IntervalIntegrable (fun t => θ t / (t * Real.log t ^ 2)) MeasureTheory.volume a b := by
    rw [intervalIntegrable_iff, Set.uIoc_of_le hab]
    exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq b).mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc ha le_rfl))
  have hmono : ∫ _ in a..b, C / Real.log b ^ 2 ≤ ∫ t in a..b, θ t / (t * Real.log t ^ 2) := by
    refine intervalIntegral.integral_mono_on hab intervalIntegrable_const hint1 fun t ht => ?_
    have ht0 : 0 < t := by linarith [ht.1]
    have hlt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have hlb : Real.log t ≤ Real.log b := Real.log_le_log ht0 ht.2
    calc C / Real.log b ^ 2 ≤ C / Real.log t ^ 2 := by
            exact div_le_div_of_nonneg_left hC0 (by positivity) (pow_le_pow_left₀ hlt.le hlb 2)
      _ = (C * t) / (t * Real.log t ^ 2) := by field_simp
      _ ≤ θ t / (t * Real.log t ^ 2) := by
            exact div_le_div_of_nonneg_right (hC t ht) (by positivity)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  linarith [show (b - a) * (C / Real.log b ^ 2) = C * (b - a) / Real.log b ^ 2 by ring]

private lemma inv_one_sub_bounds {t M : ℝ} (ht0 : 0 ≤ t) (htM : t ≤ M) (hM1 : M < 1) :
    1 + t + t ^ 2 + t ^ 3 ≤ 1 / (1 - t) ∧ 1 / (1 - t) ≤ 1 + t + t ^ 2 + t ^ 3 / (1 - M) := by
  have h1t : 0 < 1 - t := by linarith
  have h1M : 0 < 1 - M := by linarith
  constructor
  · rw [le_div_iff₀ h1t]; nlinarith [pow_nonneg ht0 4]
  · rw [div_le_iff₀ h1t]
    have : (1 + t + t ^ 2 + t ^ 3 / (1 - M)) * (1 - t) - 1 = t ^ 3 * (M - t) / (1 - M) := by
      field_simp; ring
    have hnn : 0 ≤ t ^ 3 * (M - t) / (1 - M) := by
      have : 0 ≤ M - t := by linarith
      positivity
    linarith

private lemma boundary_pos_lower {n : ℕ} (hn : 65536 ≤ n) {k : ℕ} (hk1 : 1 ≤ k) (hk13 : k ≤ 13)
    {lkl lkh sqlo : ℝ} (hlkl : lkl ≤ Real.log k) (hlkh : Real.log k ≤ lkh) (hlkl0 : 0 ≤ lkl)
    (hsqlo : sqlo ≤ Real.sqrt k) (hsqlo0 : 0 < sqlo) (hlkh_lt : lkh / (1109035 / 100000 : ℝ) < 1) :
    ((968 : ℝ) / 1000 / k * (1 + lkl / Real.log n + (lkl / Real.log n) ^ 2 + (lkl / Real.log n) ^ 3)) * ((n : ℝ) / Real.log n) -
    (1373 / 1000 / sqlo / (1 - lkh / (1109035 / 100000))) * (Real.sqrt n / Real.log n) -
    (73 / 10 / (1 - lkh / (1109035 / 100000))) * (1 / Real.log n) ≤
    θ ((n : ℝ) / k) / Real.log ((n : ℝ) / k) := by
  set L := Real.log (n : ℝ)
  have hnR : (65536 : ℝ) ≤ n := by exact_mod_cast hn
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk13R : (k : ℝ) ≤ 13 := by exact_mod_cast hk13
  have hL0 : (1109035 : ℝ) / 100000 ≤ L := by
    have h1 : Real.log (65536 : ℝ) ≤ L := Real.log_le_log (by norm_num) hnR
    have h2 : Real.log (65536 : ℝ) = 16 * Real.log 2 := by
      rw [show (65536 : ℝ) = (2 : ℝ) ^ (16 : ℕ) by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hLpos : 0 < L := by linarith
  have hxk : 5041 ≤ (n : ℝ) / k := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have hth := (theta_bounds_large hxk).1
  have hlog_div : Real.log ((n : ℝ) / k) = L * (1 - Real.log k / L) := by
    rw [Real.log_div (by positivity) (by positivity)]
    change L - Real.log k = L * (1 - Real.log k / L); field_simp
  have ht0 : 0 ≤ Real.log k / L := div_nonneg (Real.log_nonneg hkR) hLpos.le
  have htM : Real.log k / L ≤ lkh / (1109035 / 100000) := by
    calc Real.log k / L ≤ lkh / L := div_le_div_of_nonneg_right hlkh hLpos.le
      _ ≤ lkh / (1109035 / 100000) := div_le_div_of_nonneg_left (by linarith [Real.log_nonneg hkR]) (by norm_num) hL0
  have h1t : 0 < 1 - Real.log k / L := by linarith
  have hlog_pos : 0 < Real.log ((n : ℝ) / k) := by rw [hlog_div]; positivity
  have hinv_ge : 1 + lkl / L + (lkl / L) ^ 2 + (lkl / L) ^ 3 ≤ 1 / (1 - Real.log k / L) := by
    have h1 := (inv_one_sub_bounds ht0 htM hlkh_lt).1
    have h2 : lkl / L ≤ Real.log k / L := div_le_div_of_nonneg_right hlkl hLpos.le
    have h3 : 0 ≤ lkl / L := div_nonneg hlkl0 hLpos.le
    have hp2 : (lkl / L) ^ 2 ≤ (Real.log k / L) ^ 2 := pow_le_pow_left₀ h3 h2 2
    have hp3 : (lkl / L) ^ 3 ≤ (Real.log k / L) ^ 3 := pow_le_pow_left₀ h3 h2 3
    linarith
  have hinv_le : 1 / (1 - Real.log k / L) ≤ 1 / (1 - lkh / (1109035 / 100000)) := by
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have hsq_eq : Real.sqrt ((n : ℝ) / k) = Real.sqrt n / Real.sqrt k := Real.sqrt_div (by positivity) k
  have hsq_le : Real.sqrt ((n : ℝ) / k) ≤ Real.sqrt n / sqlo := by
    rw [hsq_eq]; exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hsqlo0 hsqlo
  have hstep1 : ((968 : ℝ) / 1000 * ((n : ℝ) / k) - 1373 / 1000 * (Real.sqrt n / sqlo) - 73 / 10) / Real.log ((n : ℝ) / k) ≤
      θ ((n : ℝ) / k) / Real.log ((n : ℝ) / k) := by
    exact div_le_div_of_nonneg_right (by linarith) hlog_pos.le
  rw [hlog_div] at hstep1
  have hrew : ((968 : ℝ) / 1000 * ((n : ℝ) / k) - 1373 / 1000 * (Real.sqrt n / sqlo) - 73 / 10) / (L * (1 - Real.log k / L)) =
      (968 / 1000 / k) * (1 / (1 - Real.log k / L)) * ((n : ℝ) / L) -
      (1373 / 1000 / sqlo) * (1 / (1 - Real.log k / L)) * (Real.sqrt n / L) -
      (73 / 10) * (1 / (1 - Real.log k / L)) * (1 / L) := by field_simp
  rw [hrew] at hstep1
  have hp_nL : 0 ≤ (n : ℝ) / L := by positivity
  have hp_sL : 0 ≤ Real.sqrt n / L := by positivity
  have hp_1L : 0 ≤ 1 / L := by positivity
  have hA : (968 / 1000 / (k : ℝ) * (1 + lkl / L + (lkl / L) ^ 2 + (lkl / L) ^ 3)) * ((n : ℝ) / L) ≤
      (968 / 1000 / (k : ℝ)) * (1 / (1 - Real.log k / L)) * ((n : ℝ) / L) := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_ge (by positivity)) hp_nL
  have hB : (1373 / 1000 / sqlo) * (1 / (1 - Real.log k / L)) * (Real.sqrt n / L) ≤
      (1373 / 1000 / sqlo / (1 - lkh / (1109035 / 100000))) * (Real.sqrt n / L) := by
    have heq : (1373 : ℝ) / 1000 / sqlo / (1 - lkh / (1109035 / 100000)) =
        (1373 / 1000 / sqlo) * (1 / (1 - lkh / (1109035 / 100000))) := by ring
    rw [heq]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le (by positivity)) hp_sL
  have hC : (73 / 10) * (1 / (1 - Real.log k / L)) * (1 / L) ≤
      (73 / 10 / (1 - lkh / (1109035 / 100000))) * (1 / L) := by
    have heq : (73 : ℝ) / 10 / (1 - lkh / (1109035 / 100000)) =
        (73 / 10) * (1 / (1 - lkh / (1109035 / 100000))) := by ring
    rw [heq]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le (by positivity)) hp_1L
  rw [hlog_div]; linarith

private lemma boundary_neg_upper {n : ℕ} (hn : 65536 ≤ n) {k : ℕ} (hk1 : 1 ≤ k) (hk13 : k ≤ 13)
    {lkh sqhi : ℝ} (hlkh : Real.log k ≤ lkh) (hsqhi : Real.sqrt k ≤ sqhi) (hsqhi0 : 0 < sqhi)
    (hlkh_lt : lkh / (1109035 / 100000 : ℝ) < 1) :
    θ ((n : ℝ) / k) / Real.log ((n : ℝ) / k) ≤
    ((1032 : ℝ) / 1000 / k * (1 + lkh / Real.log n + (lkh / Real.log n) ^ 2 + (lkh / Real.log n) ^ 3 / (1 - lkh / (1109035 / 100000)))) * ((n : ℝ) / Real.log n) -
    (968 / 1000 / sqhi) * (Real.sqrt n / Real.log n) -
    (105 / 10) * (1 / Real.log n) := by
  set L := Real.log (n : ℝ)
  have hnR : (65536 : ℝ) ≤ n := by exact_mod_cast hn
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk13R : (k : ℝ) ≤ 13 := by exact_mod_cast hk13
  have hL0 : (1109035 : ℝ) / 100000 ≤ L := by
    have h1 : Real.log (65536 : ℝ) ≤ L := Real.log_le_log (by norm_num) hnR
    have h2 : Real.log (65536 : ℝ) = 16 * Real.log 2 := by
      rw [show (65536 : ℝ) = (2 : ℝ) ^ (16 : ℕ) by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hLpos : 0 < L := by linarith
  have hxk : 5041 ≤ (n : ℝ) / k := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have hth := (theta_bounds_large hxk).2
  have hlog_div : Real.log ((n : ℝ) / k) = L * (1 - Real.log k / L) := by
    rw [Real.log_div (by positivity) (by positivity)]
    change L - Real.log k = L * (1 - Real.log k / L); field_simp
  have ht0 : 0 ≤ Real.log k / L := div_nonneg (Real.log_nonneg hkR) hLpos.le
  have hlkh0 : 0 ≤ lkh := (Real.log_nonneg hkR).trans hlkh
  have htM : Real.log k / L ≤ lkh / (1109035 / 100000) := by
    calc Real.log k / L ≤ lkh / L := div_le_div_of_nonneg_right hlkh hLpos.le
      _ ≤ lkh / (1109035 / 100000) := div_le_div_of_nonneg_left hlkh0 (by norm_num) hL0
  have h1t : 0 < 1 - Real.log k / L := by linarith
  have hlog_pos : 0 < Real.log ((n : ℝ) / k) := by rw [hlog_div]; positivity
  have hinv_le : 1 / (1 - Real.log k / L) ≤ 1 + lkh / L + (lkh / L) ^ 2 + (lkh / L) ^ 3 / (1 - lkh / (1109035 / 100000)) := by
    have h1 := (inv_one_sub_bounds ht0 htM hlkh_lt).2
    have h2 : Real.log k / L ≤ lkh / L := div_le_div_of_nonneg_right hlkh hLpos.le
    have hp2 : (Real.log k / L) ^ 2 ≤ (lkh / L) ^ 2 := pow_le_pow_left₀ ht0 h2 2
    have hp3 : (Real.log k / L) ^ 3 ≤ (lkh / L) ^ 3 := pow_le_pow_left₀ ht0 h2 3
    have h1M : 0 < 1 - lkh / (1109035 / 100000) := by linarith
    have hp3d : (Real.log k / L) ^ 3 / (1 - lkh / (1109035 / 100000)) ≤ (lkh / L) ^ 3 / (1 - lkh / (1109035 / 100000)) :=
      div_le_div_of_nonneg_right hp3 h1M.le
    linarith
  have hinv_ge1 : 1 ≤ 1 / (1 - Real.log k / L) := by rw [le_div_iff₀ h1t]; linarith
  have hsq_eq : Real.sqrt ((n : ℝ) / k) = Real.sqrt n / Real.sqrt k := Real.sqrt_div (by positivity) k
  have hsq_ge : Real.sqrt n / sqhi ≤ Real.sqrt ((n : ℝ) / k) := by
    rw [hsq_eq]; exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (by positivity)) hsqhi
  have hstep1 : θ ((n : ℝ) / k) / Real.log ((n : ℝ) / k) ≤
      ((1032 : ℝ) / 1000 * ((n : ℝ) / k) - 968 / 1000 * (Real.sqrt n / sqhi) - 105 / 10) / Real.log ((n : ℝ) / k) := by
    exact div_le_div_of_nonneg_right (by linarith) hlog_pos.le
  rw [hlog_div] at hstep1
  have hrew : ((1032 : ℝ) / 1000 * ((n : ℝ) / k) - 968 / 1000 * (Real.sqrt n / sqhi) - 105 / 10) / (L * (1 - Real.log k / L)) =
      (1032 / 1000 / k) * (1 / (1 - Real.log k / L)) * ((n : ℝ) / L) -
      (968 / 1000 / sqhi) * (1 / (1 - Real.log k / L)) * (Real.sqrt n / L) -
      (105 / 10) * (1 / (1 - Real.log k / L)) * (1 / L) := by field_simp
  rw [hrew] at hstep1
  have hp_nL : 0 ≤ (n : ℝ) / L := by positivity
  have hp_sL : 0 ≤ Real.sqrt n / L := by positivity
  have hp_1L : 0 ≤ 1 / L := by positivity
  have hA : (1032 / 1000 / (k : ℝ)) * (1 / (1 - Real.log k / L)) * ((n : ℝ) / L) ≤
      (1032 / 1000 / (k : ℝ) * (1 + lkh / L + (lkh / L) ^ 2 + (lkh / L) ^ 3 / (1 - lkh / (1109035 / 100000)))) * ((n : ℝ) / L) := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le (by positivity)) hp_nL
  have hB : (968 / 1000 / sqhi) * (Real.sqrt n / L) ≤ (968 / 1000 / sqhi) * (1 / (1 - Real.log k / L)) * (Real.sqrt n / L) := by
    simpa [mul_one] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_ge1 (by positivity : (0 : ℝ) ≤ 968 / 1000 / sqhi)) hp_sL
  have hC : (105 / 10) * (1 / L) ≤ (105 / 10) * (1 / (1 - Real.log k / L)) * (1 / L) := by
    simpa [mul_one] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_ge1 (by norm_num : (0 : ℝ) ≤ 105 / 10)) hp_1L
  rw [hlog_div]; linarith

private lemma int_neg_upper {n : ℕ} (hn : 65536 ≤ n) {k : ℕ} (hk3 : 3 ≤ k) (hk12 : k ≤ 12)
    {lkh : ℝ} (hlkh : Real.log ((k + 1 : ℕ) : ℝ) ≤ lkh) (hlkh_lt : lkh / (1109035 / 100000 : ℝ) < 1) :
    ∫ t in ((n : ℝ) / (k + 1 : ℕ))..((n : ℝ) / k), θ t / (t * Real.log t ^ 2) ≤
      (10322 / 10000 * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) / (1 - lkh / (1109035 / 100000)) ^ 2) * ((n : ℝ) / Real.log n ^ 2) := by
  set L := Real.log (n : ℝ)
  have hnR : (65536 : ℝ) ≤ n := by exact_mod_cast hn
  have hL0 : (1109035 : ℝ) / 100000 ≤ L := by
    have h1 : Real.log (65536 : ℝ) ≤ L := Real.log_le_log (by norm_num) hnR
    have h2 : Real.log (65536 : ℝ) = 16 * Real.log 2 := by
      rw [show (65536 : ℝ) = (2 : ℝ) ^ (16 : ℕ) by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hLpos : 0 < L := by linarith
  have ha5041 : 5041 ≤ (n : ℝ) / (k + 1 : ℕ) := by
    rw [le_div_iff₀ (by positivity)]; push_cast; nlinarith [show (k : ℝ) ≤ 12 by exact_mod_cast hk12]
  have hab : (n : ℝ) / (k + 1 : ℕ) ≤ (n : ℝ) / k := by
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast (show k ≤ k + 1 by omega))
  have hth_le : ∀ t ∈ Set.Icc ((n : ℝ) / (k + 1 : ℕ)) ((n : ℝ) / k), θ t ≤ (10322 : ℝ) / 10000 * t := by
    intro t ht; have ht5 : 5041 ≤ t := ha5041.trans ht.1
    have h1 := Chebyshev.theta_le_psi t
    have h2 := (psi_global_bounds t (by linarith)).2
    linarith
  have hint := int_theta_le (by linarith : 2 ≤ (n : ℝ) / (k + 1 : ℕ)) hab hth_le
  have hlog_ge : L * (1 - lkh / (1109035 / 100000)) ≤ Real.log ((n : ℝ) / (k + 1 : ℕ)) := by
    rw [Real.log_div (by positivity) (by positivity)]
    have hlkh0 : 0 ≤ lkh := (Real.log_nonneg (by exact_mod_cast (show 1 ≤ k + 1 by omega))).trans hlkh
    have h1 : Real.log ((k + 1 : ℕ) : ℝ) / L ≤ lkh / (1109035 / 100000) := by
      calc Real.log ((k + 1 : ℕ) : ℝ) / L ≤ lkh / L := div_le_div_of_nonneg_right hlkh hLpos.le
        _ ≤ lkh / (1109035 / 100000) := div_le_div_of_nonneg_left hlkh0 (by norm_num) hL0
    have h2 : Real.log ((k + 1 : ℕ) : ℝ) ≤ L * (lkh / (1109035 / 100000)) := by
      rwa [div_le_iff₀ hLpos, mul_comm] at h1
    linarith
  have hpos_den : 0 < L * (1 - lkh / (1109035 / 100000)) := by
    have : 0 < 1 - lkh / (1109035 / 100000) := by linarith
    positivity
  have hsq_le : (L * (1 - lkh / (1109035 / 100000))) ^ 2 ≤ Real.log ((n : ℝ) / (k + 1 : ℕ)) ^ 2 :=
    pow_le_pow_left₀ hpos_den.le hlog_ge 2
  have hdiff : (n : ℝ) / k - (n : ℝ) / (k + 1 : ℕ) = (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) * n := by ring
  calc ∫ t in ((n : ℝ) / (k + 1 : ℕ))..((n : ℝ) / k), θ t / (t * Real.log t ^ 2)
      ≤ (10322 / 10000) * ((n : ℝ) / k - (n : ℝ) / (k + 1 : ℕ)) / Real.log ((n : ℝ) / (k + 1 : ℕ)) ^ 2 := hint
    _ ≤ (10322 / 10000) * ((n : ℝ) / k - (n : ℝ) / (k + 1 : ℕ)) / (L * (1 - lkh / (1109035 / 100000))) ^ 2 := by
          have hdn : 0 ≤ (n : ℝ) / k - (n : ℝ) / (k + 1 : ℕ) := by linarith
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_le
    _ = (10322 / 10000 * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) / (1 - lkh / (1109035 / 100000)) ^ 2) * ((n : ℝ) / L ^ 2) := by
          rw [hdiff, mul_pow, ← div_div]; ring

private lemma int_pos_half_lower {n : ℕ} (hn : 65536 ≤ n) :
    (960 : ℝ) / 1000 * ((n : ℝ) / Real.log n ^ 2) + (960 : ℝ) / 1000 * (287 / 1000) * ((n : ℝ) / Real.log n ^ 3) ≤
      2 * ∫ t in ((n : ℝ) / 2)..(n : ℝ), θ t / (t * Real.log t ^ 2) := by
  set L := Real.log (n : ℝ)
  have hnR : (65536 : ℝ) ≤ n := by exact_mod_cast hn
  have hLpos : 0 < L := Real.log_pos (by linarith)
  have hth_ge : ∀ t ∈ Set.Icc ((n : ℝ) / 2) (n : ℝ), (960 : ℝ) / 1000 * t ≤ θ t := by
    intro t ht
    have ht32 : 32768 ≤ t := by linarith [ht.1]
    have h1 := (theta_bounds_large (by linarith : 5041 ≤ t)).1
    have hsq : Real.sqrt t ≤ t / 181 := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    linarith
  have hint1 : IntervalIntegrable (fun t => θ t / (t * Real.log t ^ 2)) MeasureTheory.volume ((n : ℝ) / 2) (3 * (n : ℝ) / 4) := by
    rw [intervalIntegrable_iff, Set.uIoc_of_le (by linarith)]
    exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq _).mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc (by linarith) le_rfl))
  have hint2 : IntervalIntegrable (fun t => θ t / (t * Real.log t ^ 2)) MeasureTheory.volume (3 * (n : ℝ) / 4) (n : ℝ) := by
    rw [intervalIntegrable_iff, Set.uIoc_of_le (by linarith)]
    exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq _).mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc (by linarith) le_rfl))
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hI1 := int_theta_ge (by linarith : 2 ≤ (n : ℝ) / 2) (by linarith : (n : ℝ) / 2 ≤ 3 * (n : ℝ) / 4)
    (by norm_num) (fun t ht => hth_ge t ⟨ht.1, by linarith [ht.2]⟩)
  have hI2 := int_theta_ge (by linarith : 2 ≤ 3 * (n : ℝ) / 4) (by linarith : 3 * (n : ℝ) / 4 ≤ n)
    (by norm_num) (fun t ht => hth_ge t ⟨by linarith [ht.1], ht.2⟩)
  -- Bound 1 / log(3n/4)^2 >= (1 + 2 * 0.287 / L) / L^2:
  have hlog43 : (287 : ℝ) / 1000 ≤ Real.log (4 / 3 : ℝ) := by
    have h1 := (log_ratio_bounds (v := 1 / 7) (by norm_num) (by norm_num)).1
    rw [show (1 + (1 : ℝ) / 7) / (1 - 1 / 7) = 4 / 3 by norm_num] at h1; linarith
  have hlog34 : Real.log (3 * (n : ℝ) / 4) ≤ L - 287 / 1000 := by
    have : 3 * (n : ℝ) / 4 = (n : ℝ) / (4 / 3) := by ring
    rw [this, Real.log_div (by positivity) (by norm_num)]; linarith
  have hlog34_pos : 0 < Real.log (3 * (n : ℝ) / 4) := Real.log_pos (by linarith)
  have hsq34 : Real.log (3 * (n : ℝ) / 4) ^ 2 ≤ (L - 287 / 1000) ^ 2 := by
    exact pow_le_pow_left₀ hlog34_pos.le hlog34 2
  have hinv34 : (1 + 2 * (287 / 1000) / L) / L ^ 2 ≤ 1 / Real.log (3 * (n : ℝ) / 4) ^ 2 := by
    have hL2 : 2 ≤ L := by
      have := Real.log_le_log (by norm_num) hnR
      have h2 : Real.log (65536 : ℝ) = 16 * Real.log 2 := by
        rw [show (65536 : ℝ) = (2 : ℝ) ^ (16 : ℕ) by norm_num, Real.log_pow]; ring
      linarith [Real.log_two_gt_d9]
    have h1 : (1 + 2 * (287 / 1000) / L) / L ^ 2 ≤ 1 / (L - 287 / 1000) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by nlinarith)]
      have hrew : (1 + 2 * (287 / 1000) / L) * (L - 287 / 1000) ^ 2 =
          L ^ 2 - (287 / 1000) ^ 2 * (3 - 2 * (287 / 1000) / L) := by field_simp; ring
      rw [hrew]; have : 0 ≤ 3 - 2 * (287 / 1000) / L := by
        have : 2 * (287 / 1000) / L ≤ 1 := by rw [div_le_one hLpos]; linarith
        linarith
      nlinarith
    exact h1.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq34)
  have hI1' : (480 : ℝ) / 1000 * ((n : ℝ) / L ^ 2) + (960 : ℝ) / 1000 * (287 / 1000) * ((n : ℝ) / L ^ 3) ≤
      2 * ((960 : ℝ) / 1000 * (3 * (n : ℝ) / 4 - (n : ℝ) / 2) / Real.log (3 * (n : ℝ) / 4) ^ 2) := by
    have hrew1 : 2 * ((960 : ℝ) / 1000 * (3 * (n : ℝ) / 4 - (n : ℝ) / 2) / Real.log (3 * (n : ℝ) / 4) ^ 2) =
        (480 / 1000 * n) * (1 / Real.log (3 * (n : ℝ) / 4) ^ 2) := by ring
    have hrew2 : (480 : ℝ) / 1000 * ((n : ℝ) / L ^ 2) + (960 : ℝ) / 1000 * (287 / 1000) * ((n : ℝ) / L ^ 3) =
        (480 / 1000 * n) * ((1 + 2 * (287 / 1000) / L) / L ^ 2) := by field_simp; ring
    rw [hrew1, hrew2]; exact mul_le_mul_of_nonneg_left hinv34 (by positivity)
  have hI2' : (480 : ℝ) / 1000 * ((n : ℝ) / L ^ 2) = 2 * ((960 : ℝ) / 1000 * ((n : ℝ) - 3 * (n : ℝ) / 4) / L ^ 2) := by ring
  linarith

set_option maxHeartbeats 800000 in
private lemma H3_large {n : ℕ} (hn : 65536 ≤ n) :
    3 * (((Nat.primeCounting (n / 3) : ℤ) - Nat.primeCounting (n / 4)) +
      ((Nat.primeCounting (n / 5) : ℤ) - Nat.primeCounting (n / 6)) +
      ((Nat.primeCounting (n / 7) : ℤ) - Nat.primeCounting (n / 8)) +
      2 * ((Nat.primeCounting (n / 8) : ℤ) - Nat.primeCounting (n / 9)) +
      ((Nat.primeCounting (n / 9) : ℤ) - Nat.primeCounting (n / 10)) +
      ((Nat.primeCounting (n / 11) : ℤ) - Nat.primeCounting (n / 12)) +
      2 * ((Nat.primeCounting (n / 12) : ℤ) - Nat.primeCounting (n / 13))) ≤
    2 * ((Nat.primeCounting n : ℤ) - Nat.primeCounting (n / 2)) := by
  -- Cast to ℝ and apply exact interval Abel summation:
  suffices hR : (0 : ℝ) ≤
      2 * ((Nat.primeCounting n : ℝ) - Nat.primeCounting (n / 2)) -
      3 * (((Nat.primeCounting (n / 3) : ℝ) - Nat.primeCounting (n / 4)) +
        ((Nat.primeCounting (n / 5) : ℝ) - Nat.primeCounting (n / 6)) +
        ((Nat.primeCounting (n / 7) : ℝ) - Nat.primeCounting (n / 8)) +
        2 * ((Nat.primeCounting (n / 8) : ℝ) - Nat.primeCounting (n / 9)) +
        ((Nat.primeCounting (n / 9) : ℝ) - Nat.primeCounting (n / 10)) +
        ((Nat.primeCounting (n / 11) : ℝ) - Nat.primeCounting (n / 12)) +
        2 * ((Nat.primeCounting (n / 12) : ℝ) - Nat.primeCounting (n / 13))) by
    have hcast : (0 : ℝ) ≤ ((2 * ((Nat.primeCounting n : ℤ) - Nat.primeCounting (n / 2)) -
        3 * (((Nat.primeCounting (n / 3) : ℤ) - Nat.primeCounting (n / 4)) +
          ((Nat.primeCounting (n / 5) : ℤ) - Nat.primeCounting (n / 6)) +
          ((Nat.primeCounting (n / 7) : ℤ) - Nat.primeCounting (n / 8)) +
          2 * ((Nat.primeCounting (n / 8) : ℤ) - Nat.primeCounting (n / 9)) +
          ((Nat.primeCounting (n / 9) : ℤ) - Nat.primeCounting (n / 10)) +
          ((Nat.primeCounting (n / 11) : ℤ) - Nat.primeCounting (n / 12)) +
          2 * ((Nat.primeCounting (n / 12) : ℤ) - Nat.primeCounting (n / 13))) : ℤ) : ℝ) := by
      push_cast; linarith
    rw [← Int.cast_zero (R := ℝ), Int.cast_le] at hcast
    linarith
  have hfl : ∀ k : ℕ, 1 ≤ k → (Nat.primeCounting (n / k) : ℝ) = Nat.primeCounting ⌊(n : ℝ) / k⌋₊ := by
    intro k _; rw [Nat.floor_div_eq_div]
  have hnR : (65536 : ℝ) ≤ n := by exact_mod_cast hn
  have hfl1 : (Nat.primeCounting n : ℝ) = Nat.primeCounting ⌊(n : ℝ)⌋₊ := by simp
  rw [hfl1, hfl 2 (by omega), hfl 3 (by omega), hfl 4 (by omega), hfl 5 (by omega),
      hfl 6 (by omega), hfl 7 (by omega), hfl 8 (by omega), hfl 9 (by omega),
      hfl 10 (by omega), hfl 11 (by omega), hfl 12 (by omega), hfl 13 (by omega)]
  simp only [Nat.cast_ofNat]
  rw [primeCounting_diff_abel (by linarith : 2 ≤ (n : ℝ) / 2) (by linarith),
      primeCounting_diff_abel (by linarith : 2 ≤ (n : ℝ) / 4) (by linarith),
      primeCounting_diff_abel (by linarith : 2 ≤ (n : ℝ) / 6) (by linarith),
      primeCounting_diff_abel (by linarith : 2 ≤ (n : ℝ) / 8) (by linarith),
      primeCounting_diff_abel (by linarith : 2 ≤ (n : ℝ) / 9) (by linarith),
      primeCounting_diff_abel (by linarith : 2 ≤ (n : ℝ) / 10) (by linarith),
      primeCounting_diff_abel (by linarith : 2 ≤ (n : ℝ) / 12) (by linarith),
      primeCounting_diff_abel (by linarith : 2 ≤ (n : ℝ) / 13) (by linarith)]
  -- Log bounds for k = 2..13 from our verified logLo/logHi:
  have hlg2 : (693147 : ℝ) / 1000000 ≤ Real.log (2 : ℕ) ∧ Real.log (2 : ℕ) ≤ (693148 : ℝ) / 1000000 := by
    have := logLo_le_log_le_logHi (p := 2) (by omega) (by omega)
    have hlo : logLo 2 = 693147 := by decide
    have hhi : logHi 2 = 693148 := by decide
    rwa [hlo, hhi] at this
  have hlg3 : (1098612 : ℝ) / 1000000 ≤ Real.log (3 : ℕ) ∧ Real.log (3 : ℕ) ≤ (1098614 : ℝ) / 1000000 := by
    have := logLo_le_log_le_logHi (p := 3) (by omega) (by omega)
    have hlo : logLo 3 = 1098612 := by decide
    have hhi : logHi 3 = 1098614 := by decide
    rwa [hlo, hhi] at this
  have hlg4 : (1386294 : ℝ) / 1000000 ≤ Real.log (4 : ℕ) ∧ Real.log (4 : ℕ) ≤ (1386296 : ℝ) / 1000000 := by
    have := logLo_le_log_le_logHi (p := 4) (by omega) (by omega)
    have hlo : logLo 4 = 1386294 := by decide
    have hhi : logHi 4 = 1386296 := by decide
    rwa [hlo, hhi] at this
  have hlg5 : (1609437 : ℝ) / 1000000 ≤ Real.log (5 : ℕ) ∧ Real.log (5 : ℕ) ≤ (1609440 : ℝ) / 1000000 := by
    have := logLo_le_log_le_logHi (p := 5) (by omega) (by omega)
    have hlo : logLo 5 = 1609437 := by decide
    have hhi : logHi 5 = 1609440 := by decide
    rwa [hlo, hhi] at this
  have hlg6 : (1791759 : ℝ) / 1000000 ≤ Real.log (6 : ℕ) ∧ Real.log (6 : ℕ) ≤ (1791762 : ℝ) / 1000000 := by
    have := logLo_le_log_le_logHi (p := 6) (by omega) (by omega)
    have hlo : logLo 6 = 1791759 := by decide
    have hhi : logHi 6 = 1791762 := by decide
    rwa [hlo, hhi] at this
  have hlg7 : (1945909 : ℝ) / 1000000 ≤ Real.log (7 : ℕ) ∧ Real.log (7 : ℕ) ≤ (1945912 : ℝ) / 1000000 := by
    have := logLo_le_log_le_logHi (p := 7) (by omega) (by omega)
    have hlo : logLo 7 = 1945909 := by decide
    have hhi : logHi 7 = 1945912 := by decide
    rwa [hlo, hhi] at this
  have hlg8 : (2079441 : ℝ) / 1000000 ≤ Real.log (8 : ℕ) ∧ Real.log (8 : ℕ) ≤ (2079444 : ℝ) / 1000000 := by
    have := logLo_le_log_le_logHi (p := 8) (by omega) (by omega)
    have hlo : logLo 8 = 2079441 := by decide
    have hhi : logHi 8 = 2079444 := by decide
    rwa [hlo, hhi] at this
  have hlg9 : (2197224 : ℝ) / 1000000 ≤ Real.log (9 : ℕ) ∧ Real.log (9 : ℕ) ≤ (2197228 : ℝ) / 1000000 := by
    have := logLo_le_log_le_logHi (p := 9) (by omega) (by omega)
    have hlo : logLo 9 = 2197224 := by decide
    have hhi : logHi 9 = 2197228 := by decide
    rwa [hlo, hhi] at this
  have hlg10 : (2302584 : ℝ) / 1000000 ≤ Real.log (10 : ℕ) ∧ Real.log (10 : ℕ) ≤ (2302588 : ℝ) / 1000000 := by
    have := logLo_le_log_le_logHi (p := 10) (by omega) (by omega)
    have hlo : logLo 10 = 2302584 := by decide
    have hhi : logHi 10 = 2302588 := by decide
    rwa [hlo, hhi] at this
  have hlg11 : (2397894 : ℝ) / 1000000 ≤ Real.log (11 : ℕ) ∧ Real.log (11 : ℕ) ≤ (2397898 : ℝ) / 1000000 := by
    have := logLo_le_log_le_logHi (p := 11) (by omega) (by omega)
    have hlo : logLo 11 = 2397894 := by decide
    have hhi : logHi 11 = 2397898 := by decide
    rwa [hlo, hhi] at this
  have hlg12 : (2484906 : ℝ) / 1000000 ≤ Real.log (12 : ℕ) ∧ Real.log (12 : ℕ) ≤ (2484910 : ℝ) / 1000000 := by
    have := logLo_le_log_le_logHi (p := 12) (by omega) (by omega)
    have hlo : logLo 12 = 2484906 := by decide
    have hhi : logHi 12 = 2484910 := by decide
    rwa [hlo, hhi] at this
  have hlg13 : (2564948 : ℝ) / 1000000 ≤ Real.log (13 : ℕ) ∧ Real.log (13 : ℕ) ≤ (2564952 : ℝ) / 1000000 := by
    have := logLo_le_log_le_logHi (p := 13) (by omega) (by omega)
    have hlo : logLo 13 = 2564948 := by decide
    have hhi : logHi 13 = 2564952 := by decide
    rwa [hlo, hhi] at this
  -- Sqrt bounds for k = 1..13:
  have hsq1l : (1 : ℝ) / 1 ≤ Real.sqrt 1 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsq1h : Real.sqrt 1 ≤ (1 : ℝ) / 1 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsq2l : (707 : ℝ) / 500 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsq2h : Real.sqrt 2 ≤ (283 : ℝ) / 200 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsq3l : (433 : ℝ) / 250 ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsq3h : Real.sqrt 3 ≤ (1733 : ℝ) / 1000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsq4l : (2 : ℝ) / 1 ≤ Real.sqrt 4 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsq4h : Real.sqrt 4 ≤ (2 : ℝ) / 1 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsq5l : (559 : ℝ) / 250 ≤ Real.sqrt 5 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsq5h : Real.sqrt 5 ≤ (2237 : ℝ) / 1000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsq6l : (2449 : ℝ) / 1000 ≤ Real.sqrt 6 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsq6h : Real.sqrt 6 ≤ (49 : ℝ) / 20 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsq7l : (529 : ℝ) / 200 ≤ Real.sqrt 7 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsq7h : Real.sqrt 7 ≤ (1323 : ℝ) / 500 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsq8l : (707 : ℝ) / 250 ≤ Real.sqrt 8 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsq8h : Real.sqrt 8 ≤ (2829 : ℝ) / 1000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsq9l : (3 : ℝ) / 1 ≤ Real.sqrt 9 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsq9h : Real.sqrt 9 ≤ (3 : ℝ) / 1 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsq10l : (1581 : ℝ) / 500 ≤ Real.sqrt 10 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsq10h : Real.sqrt 10 ≤ (3163 : ℝ) / 1000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsq11l : (829 : ℝ) / 250 ≤ Real.sqrt 11 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsq11h : Real.sqrt 11 ≤ (3317 : ℝ) / 1000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsq12l : (433 : ℝ) / 125 ≤ Real.sqrt 12 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsq12h : Real.sqrt 12 ≤ (693 : ℝ) / 200 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsq13l : (721 : ℝ) / 200 ≤ Real.sqrt 13 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsq13h : Real.sqrt 13 ≤ (1803 : ℝ) / 500 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  -- Apply boundary_pos_lower / boundary_neg_upper to k = 1..13:
  have hb1 := boundary_pos_lower hn (k := 1) (by omega) (by omega) (lkl := 0) (lkh := 0) (sqlo := 1)
    (by simp) (by simp) le_rfl (by simp) (by norm_num) (by norm_num)
  simp only [Nat.cast_one, div_one] at hb1
  have hb2 := boundary_neg_upper hn (k := 2) (by omega) (by omega)
    (lkh := 693148 / 1000000) (sqhi := 283 / 200)
    hlg2.2 hsq2h (by norm_num) (by norm_num)
  norm_cast at hb2
  have hb3 := boundary_neg_upper hn (k := 3) (by omega) (by omega)
    (lkh := 1098614 / 1000000) (sqhi := 1733 / 1000)
    hlg3.2 hsq3h (by norm_num) (by norm_num)
  norm_cast at hb3
  have hb4 := boundary_pos_lower hn (k := 4) (by omega) (by omega)
    (lkl := 1386294 / 1000000) (lkh := 1386296 / 1000000) (sqlo := 2 / 1)
    hlg4.1 hlg4.2 (by norm_num) hsq4l (by norm_num) (by norm_num)
  norm_cast at hb4
  have hb5 := boundary_neg_upper hn (k := 5) (by omega) (by omega)
    (lkh := 1609440 / 1000000) (sqhi := 2237 / 1000)
    hlg5.2 hsq5h (by norm_num) (by norm_num)
  norm_cast at hb5
  have hb6 := boundary_pos_lower hn (k := 6) (by omega) (by omega)
    (lkl := 1791759 / 1000000) (lkh := 1791762 / 1000000) (sqlo := 2449 / 1000)
    hlg6.1 hlg6.2 (by norm_num) hsq6l (by norm_num) (by norm_num)
  norm_cast at hb6
  have hb7 := boundary_neg_upper hn (k := 7) (by omega) (by omega)
    (lkh := 1945912 / 1000000) (sqhi := 1323 / 500)
    hlg7.2 hsq7h (by norm_num) (by norm_num)
  norm_cast at hb7
  have hb8 := boundary_neg_upper hn (k := 8) (by omega) (by omega)
    (lkh := 2079444 / 1000000) (sqhi := 2829 / 1000)
    hlg8.2 hsq8h (by norm_num) (by norm_num)
  norm_cast at hb8
  have hb9 := boundary_pos_lower hn (k := 9) (by omega) (by omega)
    (lkl := 2197224 / 1000000) (lkh := 2197228 / 1000000) (sqlo := 3 / 1)
    hlg9.1 hlg9.2 (by norm_num) hsq9l (by norm_num) (by norm_num)
  norm_cast at hb9
  have hb10 := boundary_pos_lower hn (k := 10) (by omega) (by omega)
    (lkl := 2302584 / 1000000) (lkh := 2302588 / 1000000) (sqlo := 1581 / 500)
    hlg10.1 hlg10.2 (by norm_num) hsq10l (by norm_num) (by norm_num)
  norm_cast at hb10
  have hb11 := boundary_neg_upper hn (k := 11) (by omega) (by omega)
    (lkh := 2397898 / 1000000) (sqhi := 3317 / 1000)
    hlg11.2 hsq11h (by norm_num) (by norm_num)
  norm_cast at hb11
  have hb12 := boundary_neg_upper hn (k := 12) (by omega) (by omega)
    (lkh := 2484910 / 1000000) (sqhi := 693 / 200)
    hlg12.2 hsq12h (by norm_num) (by norm_num)
  norm_cast at hb12
  have hb13 := boundary_pos_lower hn (k := 13) (by omega) (by omega)
    (lkl := 2564948 / 1000000) (lkh := 2564952 / 1000000) (sqlo := 721 / 200)
    hlg13.1 hlg13.2 (by norm_num) hsq13l (by norm_num) (by norm_num)
  norm_cast at hb13
  -- Apply integral bounds:
  have hIpos := int_pos_half_lower hn
  have hIn3 : ∫ t in ((n : ℝ) / 4)..((n : ℝ) / 3), θ t / (t * Real.log t ^ 2) ≤ (253912659830089 : ℝ) / 2260047936837984 * ((n : ℝ) / Real.log n ^ 2) := by
    have h := int_neg_upper hn (k := 3) (by omega) (by omega) (lkh := 1386296 / 1000000) (by norm_cast; exact hlg4.2) (by norm_num)
    simp only [Nat.reduceAdd, Nat.cast_ofNat] at h; exact h.trans_eq (by ring)
  have hIn5 : ∫ t in ((n : ℝ) / 6)..((n : ℝ) / 5), θ t / (t * Real.log t ^ 2) ≤ (19531743063853 : ℝ) / 399063409817280 * ((n : ℝ) / Real.log n ^ 2) := by
    have h := int_neg_upper hn (k := 5) (by omega) (by omega) (lkh := 1791762 / 1000000) (by norm_cast; exact hlg6.2) (by norm_num)
    simp only [Nat.reduceAdd, Nat.cast_ofNat] at h; exact h.trans_eq (by ring)
  have hIn7 : ∫ t in ((n : ℝ) / 8)..((n : ℝ) / 7), θ t / (t * Real.log t ^ 2) ≤ (253912659830089 : ℝ) / 9093999817373632 * ((n : ℝ) / Real.log n ^ 2) := by
    have h := int_neg_upper hn (k := 7) (by omega) (by omega) (lkh := 2079444 / 1000000) (by norm_cast; exact hlg8.2) (by norm_num)
    simp only [Nat.reduceAdd, Nat.cast_ofNat] at h; exact h.trans_eq (by ring)
  have hIn8 : ∫ t in ((n : ℝ) / 9)..((n : ℝ) / 8), θ t / (t * Real.log t ^ 2) ≤ (253912659830089 : ℝ) / 11388617122591296 * ((n : ℝ) / Real.log n ^ 2) := by
    have h := int_neg_upper hn (k := 8) (by omega) (by omega) (lkh := 2197228 / 1000000) (by norm_cast; exact hlg9.2) (by norm_num)
    simp only [Nat.reduceAdd, Nat.cast_ofNat] at h; exact h.trans_eq (by ring)
  have hIn9 : ∫ t in ((n : ℝ) / 10)..((n : ℝ) / 9), θ t / (t * Real.log t ^ 2) ≤ (253912659830089 : ℝ) / 13900456974355920 * ((n : ℝ) / Real.log n ^ 2) := by
    have h := int_neg_upper hn (k := 9) (by omega) (by omega) (lkh := 2302588 / 1000000) (by norm_cast; exact hlg10.2) (by norm_num)
    simp only [Nat.reduceAdd, Nat.cast_ofNat] at h; exact h.trans_eq (by ring)
  have hIn11 : ∫ t in ((n : ℝ) / 12)..((n : ℝ) / 11), θ t / (t * Real.log t ^ 2) ≤ (253912659830089 : ℝ) / 19550149764710400 * ((n : ℝ) / Real.log n ^ 2) := by
    have h := int_neg_upper hn (k := 11) (by omega) (by omega) (lkh := 2484910 / 1000000) (by norm_cast; exact hlg12.2) (by norm_num)
    simp only [Nat.reduceAdd, Nat.cast_ofNat] at h; exact h.trans_eq (by ring)
  have hIn12 : ∫ t in ((n : ℝ) / 13)..((n : ℝ) / 12), θ t / (t * Real.log t ^ 2) ≤ (19531743063853 : ℝ) / 1744377865401696 * ((n : ℝ) / Real.log n ^ 2) := by
    have h := int_neg_upper hn (k := 12) (by omega) (by omega) (lkh := 2564952 / 1000000) (by norm_cast; exact hlg13.2) (by norm_num)
    simp only [Nat.reduceAdd, Nat.cast_ofNat] at h; exact h.trans_eq (by ring)
  -- Now assemble linearly in n/L, n/L^2, n/L^3, n/L^4, sqrt(n)/L, 1/L!
  set L := Real.log (n : ℝ)
  have hL0 : (1109035 : ℝ) / 100000 ≤ L := by
    have h1 : Real.log (65536 : ℝ) ≤ L := Real.log_le_log (by norm_num) hnR
    have h2 : Real.log (65536 : ℝ) = 16 * Real.log 2 := by
      rw [show (65536 : ℝ) = (2 : ℝ) ^ (16 : ℕ) by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hLpos : 0 < L := by linarith
  have h_nL2 : (n : ℝ) / L ^ 2 ≤ (100000 / 1109035 : ℝ) * ((n : ℝ) / L) := by
    have : 1 / L ≤ 100000 / 1109035 := by rw [div_le_div_iff₀ hLpos (by norm_num)]; linarith
    have heq : (n : ℝ) / L ^ 2 = (1 / L) * ((n : ℝ) / L) := by ring
    rw [heq]; exact mul_le_mul_of_nonneg_right this (by positivity)
  have h_nL3 : (n : ℝ) / L ^ 3 ≤ ((100000 / 1109035 : ℝ) ^ 2) * ((n : ℝ) / L) := by
    have : 1 / L ≤ 100000 / 1109035 := by rw [div_le_div_iff₀ hLpos (by norm_num)]; linarith
    have hsq : (1 / L) ^ 2 ≤ (100000 / 1109035 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
    have heq : (n : ℝ) / L ^ 3 = (1 / L) ^ 2 * ((n : ℝ) / L) := by ring
    rw [heq]; exact mul_le_mul_of_nonneg_right hsq (by positivity)
  have h_nL4 : (n : ℝ) / L ^ 4 ≤ ((100000 / 1109035 : ℝ) ^ 3) * ((n : ℝ) / L) := by
    have : 1 / L ≤ 100000 / 1109035 := by rw [div_le_div_iff₀ hLpos (by norm_num)]; linarith
    have hcb : (1 / L) ^ 3 ≤ (100000 / 1109035 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) this 3
    have heq : (n : ℝ) / L ^ 4 = (1 / L) ^ 3 * ((n : ℝ) / L) := by ring
    rw [heq]; exact mul_le_mul_of_nonneg_right hcb (by positivity)
  have h_sqL : Real.sqrt n / L ≤ (1 / 256 : ℝ) * ((n : ℝ) / L) := by
    have hsq : Real.sqrt n ≤ (n : ℝ) / 256 := by rw [Real.sqrt_le_left (by positivity)]; nlinarith only [hnR]
    have heq : (1 / 256 : ℝ) * ((n : ℝ) / L) = ((n : ℝ) / 256) / L := by ring
    rw [heq]; exact div_le_div_of_nonneg_right hsq hLpos.le
  have h_1L : (0 : ℝ) ≤ 1 / L := by positivity
  have h_nL : (0 : ℝ) ≤ (n : ℝ) / L := by positivity
  -- Combine all 13 boundary bounds + 8 integral bounds into one linear combination!
  have hcomb : (0 : ℝ) ≤
      2 * (θ n / L) - 2 * (θ ((n : ℝ) / 2) / Real.log ((n : ℝ) / 2)) -
      3 * (θ ((n : ℝ) / 3) / Real.log ((n : ℝ) / 3)) + 3 * (θ ((n : ℝ) / 4) / Real.log ((n : ℝ) / 4)) -
      3 * (θ ((n : ℝ) / 5) / Real.log ((n : ℝ) / 5)) + 3 * (θ ((n : ℝ) / 6) / Real.log ((n : ℝ) / 6)) -
      3 * (θ ((n : ℝ) / 7) / Real.log ((n : ℝ) / 7)) - 3 * (θ ((n : ℝ) / 8) / Real.log ((n : ℝ) / 8)) +
      3 * (θ ((n : ℝ) / 9) / Real.log ((n : ℝ) / 9)) + 3 * (θ ((n : ℝ) / 10) / Real.log ((n : ℝ) / 10)) -
      3 * (θ ((n : ℝ) / 11) / Real.log ((n : ℝ) / 11)) - 3 * (θ ((n : ℝ) / 12) / Real.log ((n : ℝ) / 12)) +
      6 * (θ ((n : ℝ) / 13) / Real.log ((n : ℝ) / 13)) +
      2 * (∫ t in ((n : ℝ) / 2)..(n : ℝ), θ t / (t * Real.log t ^ 2)) -
      3 * (∫ t in ((n : ℝ) / 4)..((n : ℝ) / 3), θ t / (t * Real.log t ^ 2)) -
      3 * (∫ t in ((n : ℝ) / 6)..((n : ℝ) / 5), θ t / (t * Real.log t ^ 2)) -
      3 * (∫ t in ((n : ℝ) / 8)..((n : ℝ) / 7), θ t / (t * Real.log t ^ 2)) -
      6 * (∫ t in ((n : ℝ) / 9)..((n : ℝ) / 8), θ t / (t * Real.log t ^ 2)) -
      3 * (∫ t in ((n : ℝ) / 10)..((n : ℝ) / 9), θ t / (t * Real.log t ^ 2)) -
      3 * (∫ t in ((n : ℝ) / 12)..((n : ℝ) / 11), θ t / (t * Real.log t ^ 2)) -
      6 * (∫ t in ((n : ℝ) / 13)..((n : ℝ) / 12), θ t / (t * Real.log t ^ 2)) := by
    have hb1' : (968 / 1000 : ℝ) * ((n : ℝ) / L) - (1373 / 1000) * (Real.sqrt n / L) - (73 / 10) * (1 / L) ≤ θ n / L := by
      convert hb1 using 1; ring
    have hb2' : θ ((n : ℝ) / 2) / Real.log ((n : ℝ) / 2) ≤
        (129 : ℝ) / 250 * ((n : ℝ) / L) + (22354023 : ℝ) / 62500000 * ((n : ℝ) / L ^ 2) +
        (3873661583601 : ℝ) / 15625000000000 * ((n : ℝ) / L ^ 3) + (49629700333771309694003 : ℝ) / 270760468750000000000000 * ((n : ℝ) / L ^ 4) -
        (968 : ℝ) / 1415 * (Real.sqrt n / L) - (21 : ℝ) / 2 * (1 / L) := by
      convert hb2 using 1; ring
    have hb3' : θ ((n : ℝ) / 3) / Real.log ((n : ℝ) / 3) ≤
        (43 : ℝ) / 125 * ((n : ℝ) / L) + (23620201 : ℝ) / 62500000 * ((n : ℝ) / L ^ 2) +
        (12974741750707 : ℝ) / 31250000000000 * ((n : ℝ) / L ^ 3) + (1580844322163842298138543 : ℝ) / 3122417500000000000000000 * ((n : ℝ) / L ^ 4) -
        (968 : ℝ) / 1733 * (Real.sqrt n / L) - (21 : ℝ) / 2 * (1 / L) := by
      convert hb3 using 1; ring
    have hb4' : (121 : ℝ) / 500 * ((n : ℝ) / L) + (83870787 : ℝ) / 250000000 * ((n : ℝ) / L ^ 2) +
        (58134784396689 : ℝ) / 125000000000000 * ((n : ℝ) / L ^ 3) + (40295951400211790283 : ℝ) / 62500000000000000000 * ((n : ℝ) / L ^ 4) -
        (304541011 : ℝ) / 388162160 * (Real.sqrt n / L) - (80959555 : ℝ) / 9704054 * (1 / L) ≤ θ ((n : ℝ) / 4) / Real.log ((n : ℝ) / 4) := by
      convert hb4 using 1; ring
    have hb5' : θ ((n : ℝ) / 5) / Real.log ((n : ℝ) / 5) ≤
        (129 : ℝ) / 625 * ((n : ℝ) / L) + (1297611 : ℝ) / 3906250 * ((n : ℝ) / L ^ 2) +
        (13052669049 : ℝ) / 24414062500 * ((n : ℝ) / L ^ 3) + (29122548865976771037 : ℝ) / 28933441162109375000 * ((n : ℝ) / L ^ 4) -
        (968 : ℝ) / 2237 * (Real.sqrt n / L) - (21 : ℝ) / 2 * (1 / L) := by
      convert hb5 using 1; ring
    have hb6' : (121 : ℝ) / 750 * ((n : ℝ) / L) + (72267613 : ℝ) / 250000000 * ((n : ℝ) / L ^ 2) +
        (129486146001267 : ℝ) / 250000000000000 * ((n : ℝ) / L ^ 3) + (232007967473084158653 : ℝ) / 250000000000000000000 * ((n : ℝ) / L ^ 4) -
        (7613525275 : ℝ) / 11386121006 * (Real.sqrt n / L) - (80959555 : ℝ) / 9298588 * (1 / L) ≤ θ ((n : ℝ) / 6) / Real.log ((n : ℝ) / 6) := by
      convert hb6 using 1; ring
    have hb7' : θ ((n : ℝ) / 7) / Real.log ((n : ℝ) / 7) ≤
        (129 : ℝ) / 875 * ((n : ℝ) / L) + (31377831 : ℝ) / 109375000 * ((n : ℝ) / L ^ 2) +
        (7632312234609 : ℝ) / 13671875000000 * ((n : ℝ) / L ^ 3) + (137259790387867875007219 : ℝ) / 104184677734375000000000 * ((n : ℝ) / L ^ 4) -
        (484 : ℝ) / 1323 * (Real.sqrt n / L) - (21 : ℝ) / 2 * (1 / L) := by
      convert hb7 using 1; ring
    have hb8' : θ ((n : ℝ) / 8) / Real.log ((n : ℝ) / 8) ≤
        (129 : ℝ) / 1000 * ((n : ℝ) / L) + (67062069 : ℝ) / 250000000 * ((n : ℝ) / L ^ 2) +
        (34862954252409 : ℝ) / 62500000000000 * ((n : ℝ) / L ^ 3) + (4020005727035476085214243 : ℝ) / 2815908125000000000000000 * ((n : ℝ) / L ^ 4) -
        (968 : ℝ) / 2829 * (Real.sqrt n / L) - (21 : ℝ) / 2 * (1 / L) := by
      convert hb8 using 1; ring
    have hb9' : (121 : ℝ) / 1125 * ((n : ℝ) / L) + (3692557 : ℝ) / 15625000 * ((n : ℝ) / L ^ 2) +
        (1014171857721 : ℝ) / 1953125000000 * ((n : ℝ) / L ^ 3) + (278545343238645813 : ℝ) / 244140625000000000 * ((n : ℝ) / L ^ 4) -
        (304541011 : ℝ) / 533587320 * (Real.sqrt n / L) - (80959555 : ℝ) / 8893122 * (1 / L) ≤ θ ((n : ℝ) / 9) / Real.log ((n : ℝ) / 9) := by
      convert hb9 using 1; ring
    have hb10' : (121 : ℝ) / 1250 * ((n : ℝ) / L) + (34826583 : ℝ) / 156250000 * ((n : ℝ) / L ^ 2) +
        (10023891598809 : ℝ) / 19531250000000 * ((n : ℝ) / L ^ 3) + (2885106551644002807 : ℝ) / 2441406250000000000 * ((n : ℝ) / L ^ 4) -
        (7613525275 : ℝ) / 13893451722 * (Real.sqrt n / L) - (80959555 : ℝ) / 8787762 * (1 / L) ≤ θ ((n : ℝ) / 10) / Real.log ((n : ℝ) / 10) := by
      convert hb10 using 1; ring
    have hb11' : θ ((n : ℝ) / 11) / Real.log ((n : ℝ) / 11) ≤
        (129 : ℝ) / 1375 * ((n : ℝ) / L) + (154664421 : ℝ) / 687500000 * ((n : ℝ) / L ^ 2) +
        (185434752893529 : ℝ) / 343750000000000 * ((n : ℝ) / L ^ 3) + (16437881029597647164121649 : ℝ) / 9960101250000000000000000 * ((n : ℝ) / L ^ 4) -
        (968 : ℝ) / 3317 * (Real.sqrt n / L) - (21 : ℝ) / 2 * (1 / L) := by
      convert hb11 using 1; ring
    have hb12' : θ ((n : ℝ) / 12) / Real.log ((n : ℝ) / 12) ≤
        (43 : ℝ) / 500 * ((n : ℝ) / L) + (10685113 : ℝ) / 50000000 * ((n : ℝ) / L ^ 2) +
        (2655154414483 : ℝ) / 5000000000000 * ((n : ℝ) / L ^ 3) + (146344260663970930001471 : ℝ) / 86054400000000000000000 * ((n : ℝ) / L ^ 4) -
        (88 : ℝ) / 315 * (Real.sqrt n / L) - (21 : ℝ) / 2 * (1 / L) := by
      convert hb12 using 1; ring
    have hb13' : (121 : ℝ) / 1625 * ((n : ℝ) / L) + (77589677 : ℝ) / 406250000 * ((n : ℝ) / L ^ 2) +
        (49753371710449 : ℝ) / 101562500000000 * ((n : ℝ) / L ^ 3) + (31903702815493185413 : ℝ) / 25390625000000000000 * ((n : ℝ) / L ^ 4) -
        (1522705055 : ℝ) / 3073405979 * (Real.sqrt n / L) - (80959555 : ℝ) / 8525398 * (1 / L) ≤ θ ((n : ℝ) / 13) / Real.log ((n : ℝ) / 13) := by
      convert hb13 using 1; ring
    linarith only [hb1', hb2', hb3', hb4', hb5', hb6', hb7', hb8', hb9', hb10', hb11', hb12', hb13', hIpos, hIn3, hIn5, hIn7, hIn8, hIn9, hIn11, hIn12, h_nL2, h_nL3, h_nL4, h_sqL, h_1L, h_nL]
  linarith only [hcomb]

/-! ## Final Theorem: `OMA.solution : OMA.R_oeis_a351386_R2.H3` -/

theorem H3_proof : OMA.R_oeis_a351386_R2.H3 := by
  intro n hn hev r f hf
  rw [show r = n / 13 from rfl, group_H3_lhs hn hf, card_primes_Icc_eq (n / 2) n (by omega)]
  by_cases hsmall : n < 65536
  · exact H3_finite hn hsmall hev
  · exact H3_large (by omega)

end OMA.Proof_oeis_a351386_R2_H3

theorem OMA.solution : OMA.R_oeis_a351386_R2.H3 :=
  OMA.Proof_oeis_a351386_R2_H3.H3_proof
