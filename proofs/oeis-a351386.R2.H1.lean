import OMAReductions.R_oeis_a351386_R2

/-!
# Proof of `oeis-a351386.R2.H1`

Author: Xavier Butler (with AI research assistance)

Verifies the finite initial-range budget (`4 ≤ n < 256`, `Even n`) for Rejmer's balanced
multiplicative binary word reduction `oeis-a351386.R2`.

All states needed for `n < 256` have index `min (2 * max ⌊√n⌋ ⌊n/13⌋) (n - 1) - 1 ≤ 37`,
so only primes `≤ 38` ever change sign. We represent prime-sign functions as `ℕ` bitmasks,
prove kernel-checked prime-table and `primeFactorsList` characterizations on `[1, 255]` via
`Nat.primeFactorsList_unique`, step-verify `state k` for `0 ≤ k ≤ 37`, and verify the exact
combined budget inequality for all 126 even `n ∈ [4, 254]` purely inside Lean's kernel using
binary-splitting sums of logarithmic depth.
-/

namespace OMA.A351386R2H1

open OMA.S_oeis_a351386 OMA.R_oeis_a351386_R2 Finset

/-- Structurally recursive binary-splitting range check (logarithmic depth for kernel `decide`). -/
private def allPow2 : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, p => p lo
  | d + 1, lo, p => allPow2 d lo p && allPow2 d (lo + 2 ^ d) p

private lemma allPow2_sound :
    ∀ (d lo : ℕ) (p : ℕ → Bool), allPow2 d lo p = true →
      ∀ x, lo ≤ x → x < lo + 2 ^ d → p x = true
  | 0, lo, p, hall, x, hlo, hhi => by
    have : x = lo := by omega
    subst this
    exact hall
  | d + 1, lo, p, hall, x, hlo, hhi => by
    simp only [allPow2, Bool.and_eq_true] at hall
    by_cases hx : x < lo + 2 ^ d
    · exact allPow2_sound d lo p hall.1 x hlo hx
    · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      exact allPow2_sound d (lo + 2 ^ d) p hall.2 x (by omega) (by omega)

/-- Structurally recursive binary-splitting sum over `ℤ`. -/
private def sumPow2Int : ℕ → ℕ → (ℕ → ℤ) → ℤ
  | 0, lo, f => f lo
  | d + 1, lo, f => sumPow2Int d lo f + sumPow2Int d (lo + 2 ^ d) f

private lemma sumPow2Int_eq (d lo : ℕ) (f : ℕ → ℤ) :
    sumPow2Int d lo f = ∑ i ∈ Finset.Ico lo (lo + 2 ^ d), f i := by
  induction d generalizing lo with
  | zero => simp [sumPow2Int]
  | succ d ih =>
    simp only [sumPow2Int, ih]
    rw [← Finset.sum_union]
    · congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_Ico]
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      omega
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Ico] at hx1 hx2
      omega

/-- Structurally recursive binary-splitting sum over `ℕ`. -/
private def sumPow2Nat : ℕ → ℕ → (ℕ → ℕ) → ℕ
  | 0, lo, f => f lo
  | d + 1, lo, f => sumPow2Nat d lo f + sumPow2Nat d (lo + 2 ^ d) f

private lemma sumPow2Nat_eq (d lo : ℕ) (f : ℕ → ℕ) :
    sumPow2Nat d lo f = ∑ i ∈ Finset.Ico lo (lo + 2 ^ d), f i := by
  induction d generalizing lo with
  | zero => simp [sumPow2Nat]
  | succ d ih =>
    simp only [sumPow2Nat, ih]
    rw [← Finset.sum_union]
    · congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_Ico]
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      omega
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Ico] at hx1 hx2
      omega

/-- Bitmask of primes `< 256`. -/
private def primeMask256 : ℕ :=
  3622934801701902697686555901643181168549895964810913375391936802953324275884

private def isPrime256 (n : ℕ) : Bool :=
  primeMask256.testBit n

private lemma prime_iff_small_divisors {n : ℕ} (hn : n < 256) :
    n.Prime ↔ 2 ≤ n ∧ ∀ d ∈ ([2, 3, 5, 7, 11, 13] : List ℕ), d < n → ¬ d ∣ n := by
  constructor
  · intro hp
    refine ⟨hp.two_le, fun d hd hdn hdvd => ?_⟩
    have hd2 : 2 ≤ d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      omega
    rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega
  · rintro ⟨h2, hnd⟩
    by_contra hnp
    have hmf_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hmf_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hmf_lt : n.minFac < n := by
      rcases lt_or_eq_of_le (Nat.minFac_le (n := n) (by omega)) with hlt | heq
      · exact hlt
      · exact absurd (heq ▸ hmf_prime) hnp
    have hmf_le : n.minFac ≤ 15 := by
      by_contra hgt
      have hge16 : 16 ≤ n.minFac := by omega
      have hsq16 : 256 ≤ n.minFac ^ 2 := by
        calc 256 = 16 ^ 2 := by decide
        _ ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hge16 2
      omega
    have hmf_mem : n.minFac ∈ ([2, 3, 5, 7, 11, 13] : List ℕ) := by
      have h2' := hmf_prime.two_le
      have hcases : n.minFac = 2 ∨ n.minFac = 3 ∨ n.minFac = 4 ∨ n.minFac = 5 ∨
          n.minFac = 6 ∨ n.minFac = 7 ∨ n.minFac = 8 ∨ n.minFac = 9 ∨
          n.minFac = 10 ∨ n.minFac = 11 ∨ n.minFac = 12 ∨ n.minFac = 13 ∨
          n.minFac = 14 ∨ n.minFac = 15 := by omega
      rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        rw [h] at hmf_prime ⊢ <;> first | (simp; done) | exact absurd hmf_prime (by norm_num)
    exact hnd n.minFac hmf_mem hmf_lt hmf_dvd

private def trialPrime256 (n : ℕ) : Bool :=
  decide (2 ≤ n) && ([2, 3, 5, 7, 11, 13] : List ℕ).all (fun d => decide (n ≤ d ∨ n % d ≠ 0))

private lemma trialPrime256_all :
    allPow2 8 0 (fun n => trialPrime256 n == isPrime256 n) = true := by
  decide

private lemma trialPrime256_eq_isPrime256 {n : ℕ} (hn : n < 256) :
    trialPrime256 n = isPrime256 n :=
  beq_iff_eq.mp (allPow2_sound 8 0 _ trialPrime256_all n (Nat.zero_le _) hn)

private lemma prime_iff_isPrime256 {n : ℕ} (hn : n < 256) :
    n.Prime ↔ isPrime256 n = true := by
  rw [← trialPrime256_eq_isPrime256 hn, prime_iff_small_divisors hn]
  simp only [trialPrime256, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨h2, hnd⟩
    refine ⟨h2, fun d hd => ?_⟩
    by_cases hle : n ≤ d
    · exact Or.inl hle
    · exact Or.inr (fun hmod => hnd d hd (by omega) (Nat.dvd_of_mod_eq_zero hmod))
  · rintro ⟨h2, hall⟩
    refine ⟨h2, fun d hd hlt hdvd => ?_⟩
    rcases hall d hd with hle | hne
    · omega
    · exact hne (Nat.mod_eq_zero_of_dvd hdvd)

private def pfRow (hi : ℕ) : List (List ℕ) :=
  match hi with
  | 0 => [[], [], [2], [3], [2, 2], [5], [2, 3], [7], [2, 2, 2], [3, 3], [2, 5], [11], [2, 2, 3], [13], [2, 7], [3, 5]]
  | 1 => [[2, 2, 2, 2], [17], [2, 3, 3], [19], [2, 2, 5], [3, 7], [2, 11], [23], [2, 2, 2, 3], [5, 5], [2, 13], [3, 3, 3], [2, 2, 7], [29], [2, 3, 5], [31]]
  | 2 => [[2, 2, 2, 2, 2], [3, 11], [2, 17], [5, 7], [2, 2, 3, 3], [37], [2, 19], [3, 13], [2, 2, 2, 5], [41], [2, 3, 7], [43], [2, 2, 11], [3, 3, 5], [2, 23], [47]]
  | 3 => [[2, 2, 2, 2, 3], [7, 7], [2, 5, 5], [3, 17], [2, 2, 13], [53], [2, 3, 3, 3], [5, 11], [2, 2, 2, 7], [3, 19], [2, 29], [59], [2, 2, 3, 5], [61], [2, 31], [3, 3, 7]]
  | 4 => [[2, 2, 2, 2, 2, 2], [5, 13], [2, 3, 11], [67], [2, 2, 17], [3, 23], [2, 5, 7], [71], [2, 2, 2, 3, 3], [73], [2, 37], [3, 5, 5], [2, 2, 19], [7, 11], [2, 3, 13], [79]]
  | 5 => [[2, 2, 2, 2, 5], [3, 3, 3, 3], [2, 41], [83], [2, 2, 3, 7], [5, 17], [2, 43], [3, 29], [2, 2, 2, 11], [89], [2, 3, 3, 5], [7, 13], [2, 2, 23], [3, 31], [2, 47], [5, 19]]
  | 6 => [[2, 2, 2, 2, 2, 3], [97], [2, 7, 7], [3, 3, 11], [2, 2, 5, 5], [101], [2, 3, 17], [103], [2, 2, 2, 13], [3, 5, 7], [2, 53], [107], [2, 2, 3, 3, 3], [109], [2, 5, 11], [3, 37]]
  | 7 => [[2, 2, 2, 2, 7], [113], [2, 3, 19], [5, 23], [2, 2, 29], [3, 3, 13], [2, 59], [7, 17], [2, 2, 2, 3, 5], [11, 11], [2, 61], [3, 41], [2, 2, 31], [5, 5, 5], [2, 3, 3, 7], [127]]
  | 8 => [[2, 2, 2, 2, 2, 2, 2], [3, 43], [2, 5, 13], [131], [2, 2, 3, 11], [7, 19], [2, 67], [3, 3, 3, 5], [2, 2, 2, 17], [137], [2, 3, 23], [139], [2, 2, 5, 7], [3, 47], [2, 71], [11, 13]]
  | 9 => [[2, 2, 2, 2, 3, 3], [5, 29], [2, 73], [3, 7, 7], [2, 2, 37], [149], [2, 3, 5, 5], [151], [2, 2, 2, 19], [3, 3, 17], [2, 7, 11], [5, 31], [2, 2, 3, 13], [157], [2, 79], [3, 53]]
  | 10 => [[2, 2, 2, 2, 2, 5], [7, 23], [2, 3, 3, 3, 3], [163], [2, 2, 41], [3, 5, 11], [2, 83], [167], [2, 2, 2, 3, 7], [13, 13], [2, 5, 17], [3, 3, 19], [2, 2, 43], [173], [2, 3, 29], [5, 5, 7]]
  | 11 => [[2, 2, 2, 2, 11], [3, 59], [2, 89], [179], [2, 2, 3, 3, 5], [181], [2, 7, 13], [3, 61], [2, 2, 2, 23], [5, 37], [2, 3, 31], [11, 17], [2, 2, 47], [3, 3, 3, 7], [2, 5, 19], [191]]
  | 12 => [[2, 2, 2, 2, 2, 2, 3], [193], [2, 97], [3, 5, 13], [2, 2, 7, 7], [197], [2, 3, 3, 11], [199], [2, 2, 2, 5, 5], [3, 67], [2, 101], [7, 29], [2, 2, 3, 17], [5, 41], [2, 103], [3, 3, 23]]
  | 13 => [[2, 2, 2, 2, 13], [11, 19], [2, 3, 5, 7], [211], [2, 2, 53], [3, 71], [2, 107], [5, 43], [2, 2, 2, 3, 3, 3], [7, 31], [2, 109], [3, 73], [2, 2, 5, 11], [13, 17], [2, 3, 37], [223]]
  | 14 => [[2, 2, 2, 2, 2, 7], [3, 3, 5, 5], [2, 113], [227], [2, 2, 3, 19], [229], [2, 5, 23], [3, 7, 11], [2, 2, 2, 29], [233], [2, 3, 3, 13], [5, 47], [2, 2, 59], [3, 79], [2, 7, 17], [239]]
  | 15 => [[2, 2, 2, 2, 3, 5], [241], [2, 11, 11], [3, 3, 3, 3, 3], [2, 2, 61], [5, 7, 7], [2, 3, 41], [13, 19], [2, 2, 2, 31], [3, 83], [2, 5, 5, 5], [251], [2, 2, 3, 3, 7], [11, 23], [2, 127], [3, 5, 17]]
  | _ => []

private def pf256 (n : ℕ) : List ℕ :=
  (pfRow (n / 16)).getD (n % 16) []

private def isSortedNat : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a ≤ b) && isSortedNat (b :: t)

private lemma isSortedNat_imp_pairwise : ∀ l : List ℕ, isSortedNat l = true → l.Pairwise (· ≤ ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: t, h => by
    simp only [isSortedNat, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := isSortedNat_imp_pairwise (b :: t) h.2
    refine List.pairwise_cons.mpr ⟨?_, ih⟩
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hxt
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp ih).1 x hxt)

private def pfValid (n : ℕ) : Bool :=
  if n == 0 then true
  else
    (pf256 n).all (fun p => decide (p < 256) && isPrime256 p) &&
    isSortedNat (pf256 n) &&
    ((pf256 n).prod == n)

private lemma pfValid_all : allPow2 8 0 pfValid = true := by
  decide

private lemma primeFactorsList_eq_pf256 {n : ℕ} (h1 : 1 ≤ n) (h256 : n < 256) :
    n.primeFactorsList = pf256 n := by
  have hv := allPow2_sound 8 0 pfValid pfValid_all n (Nat.zero_le _) h256
  have hne : (n == 0) = false := beq_false_of_ne (by omega)
  unfold pfValid at hv
  rw [hne] at hv
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hv
  have hperm : (pf256 n).Perm n.primeFactorsList :=
    Nat.primeFactorsList_unique hv.2 fun p hp => by
      have hmem := (List.all_eq_true.mp hv.1.1) p hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
      exact (prime_iff_isPrime256 hmem.1).mpr hmem.2
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (Nat.primeFactorsList_sorted n).pairwise (isSortedNat_imp_pairwise _ hv.1.2) hperm.symm

/-- Convert a prime-false bitmask into a prime-sign function `ℕ → Bool`. -/
private def maskToFn (m : ℕ) : ℕ → Bool :=
  fun p => !m.testBit p

private lemma maskToFn_zero : maskToFn 0 = fun _ => true := by
  funext p
  simp [maskToFn]

private lemma testBit_one_shiftLeft (p x : ℕ) :
    (1 <<< p).testBit x = decide (x = p) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hxp : x = p
  · subst hxp
    simp
  · by_cases hle : p ≤ x
    · have hne : x - p ≠ 0 := by omega
      have h0 : (1 : ℕ).testBit (x - p) = false := by
        cases hb : (1 : ℕ).testBit (x - p)
        · rfl
        · exfalso
          exact hne (Nat.testBit_one_eq_true_iff_self_eq_zero.mp hb)
      simp [hxp, hle, h0]
    · simp [hxp, hle]

private lemma update_maskToFn_false (m p : ℕ) :
    Function.update (maskToFn m) p false = maskToFn (m ||| (1 <<< p)) := by
  funext x
  by_cases hx : x = p
  · subst hx
    rw [Function.update_self, maskToFn, Nat.testBit_or, testBit_one_shiftLeft]
    simp
  · rw [Function.update_of_ne hx, maskToFn, maskToFn, Nat.testBit_or, testBit_one_shiftLeft]
    simp [hx]

private lemma flip_maskToFn (m p : ℕ) :
    S_oeis_a351386.flip (maskToFn m) p = maskToFn (m ^^^ (1 <<< p)) := by
  funext x
  unfold S_oeis_a351386.flip
  by_cases hx : x = p
  · subst hx
    rw [Function.update_self, maskToFn, maskToFn, Nat.testBit_xor, testBit_one_shiftLeft]
    simp
  · rw [Function.update_of_ne hx, maskToFn, maskToFn, Nat.testBit_xor, testBit_one_shiftLeft]
    simp [hx]

private def digitC (m i : ℕ) : Bool :=
  ((pf256 i).countP (fun p => m.testBit p)) % 2 == 0

private lemma digit_maskToFn {m i : ℕ} (h1 : 1 ≤ i) (h256 : i < 256) :
    digit (maskToFn m) i = digitC m i := by
  unfold digit digitC
  rw [primeFactorsList_eq_pf256 h1 h256]
  have hlen : ((pf256 i).filter (fun p => decide (maskToFn m p = false))).length =
      (pf256 i).countP (fun p => m.testBit p) := by
    rw [List.countP_eq_length_filter]
    congr 1
    refine List.filter_congr fun p _ => ?_
    simp [maskToFn]
  rw [hlen]
  cases h : ((pf256 i).countP (fun p => m.testBit p) % 2) <;> simp [Nat.even_iff, h]

private def onesC (m j : ℕ) : ℕ :=
  sumPow2Nat 6 0 (fun i => if 1 ≤ i && i ≤ j && digitC m i then 1 else 0)

private lemma ones_maskToFn {m j : ℕ} (hj : j < 64) :
    ones (maskToFn m) j = onesC m j := by
  unfold ones onesC
  rw [sumPow2Nat_eq]
  rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext i
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, Bool.and_eq_true,
    decide_eq_true_eq, Nat.zero_le, true_and]
  constructor
  · rintro ⟨⟨h1, hij⟩, hd⟩
    refine ⟨by omega, ⟨h1, hij⟩, ?_⟩
    rwa [← digit_maskToFn h1 (by omega)]
  · rintro ⟨hi64, ⟨h1, hij⟩, hd⟩
    refine ⟨⟨h1, hij⟩, ?_⟩
    rwa [digit_maskToFn h1 (by omega)]

private def balancedC (m j : ℕ) : Bool :=
  decide ((2 * (onesC m j : ℤ) - (j : ℤ)).natAbs ≤ 1)

private lemma balanced_maskToFn {m j : ℕ} (hj : j < 64) :
    S_oeis_a351386.Balanced (maskToFn m) j ↔ balancedC m j = true := by
  unfold S_oeis_a351386.Balanced balancedC
  rw [ones_maskToFn hj, decide_eq_true_eq, Int.abs_eq_natAbs]
  exact_mod_cast Iff.rfl

private def findFlip (g j : ℕ) : Option ℕ :=
  ((List.range (j + 1)).reverse).find? (fun p => isPrime256 p && balancedC (g ^^^ (1 <<< p)) j)

private def stepMask (k m : ℕ) : Option ℕ :=
  let j := k + 2
  let g := if isPrime256 j then m ||| (1 <<< j) else m
  if balancedC g j then some g
  else match findFlip g j with
    | some p => some (g ^^^ (1 <<< p))
    | none => none

open Classical in
private lemma findGreatest_eq_of_findFlip {g j p : ℕ} (hj : j < 64)
    (hfind : findFlip g j = some p) :
    (∃ q, q.Prime ∧ q ≤ j ∧ S_oeis_a351386.Balanced (S_oeis_a351386.flip (maskToFn g) q) j) ∧
    Nat.findGreatest (fun q => q.Prime ∧ S_oeis_a351386.Balanced (S_oeis_a351386.flip (maskToFn g) q) j) j = p := by
  unfold findFlip at hfind
  have hp_mem : p ∈ (List.range (j + 1)).reverse := List.mem_of_find?_eq_some hfind
  have hsplit := List.find?_eq_some_iff_append.mp hfind
  have hp_pred : (isPrime256 p && balancedC (g ^^^ (1 <<< p)) j) = true := hsplit.1
  simp only [List.mem_reverse, List.mem_range] at hp_mem
  simp only [Bool.and_eq_true] at hp_pred
  have hp_le : p ≤ j := by omega
  have hp_prime : p.Prime := (prime_iff_isPrime256 (by omega)).mpr hp_pred.1
  have hp_bal : S_oeis_a351386.Balanced (S_oeis_a351386.flip (maskToFn g) p) j := by
    rw [flip_maskToFn]
    exact (balanced_maskToFn hj).mpr hp_pred.2
  refine ⟨⟨p, hp_prime, hp_le, hp_bal⟩, ?_⟩
  refine Nat.findGreatest_eq_iff.mpr ⟨hp_le, ?_, ?_⟩
  · intro _
    exact ⟨hp_prime, hp_bal⟩
  · intro q hq_gt hq_le
    rintro ⟨hq_prime, hq_bal⟩
    rw [flip_maskToFn] at hq_bal
    have hq_pred : (isPrime256 q && balancedC (g ^^^ (1 <<< q)) j) = true := by
      simp only [Bool.and_eq_true]
      exact ⟨(prime_iff_isPrime256 (by omega)).mp hq_prime, (balanced_maskToFn hj).mp hq_bal⟩
    obtain ⟨_, as, bs, heq, hnone⟩ := hsplit
    have hq_mem_rev : q ∈ (List.range (j + 1)).reverse := by
      simp only [List.mem_reverse, List.mem_range]; omega
    have hpw : ((List.range (j + 1)).reverse).Pairwise (· > ·) := by
      rw [List.pairwise_reverse]
      exact List.pairwise_lt_range
    rw [heq] at hpw
    have hq_in : q ∈ as ∨ q = p ∨ q ∈ bs := by
      rw [heq] at hq_mem_rev
      simpa [List.mem_append, List.mem_cons] using hq_mem_rev
    rcases hq_in with hqa | rfl | hqb
    · have := hnone q hqa
      simp [hq_pred] at this
    · omega
    · have hlt := (List.pairwise_append.mp hpw).2.1
      have hpb := (List.pairwise_cons.mp hlt).1 q hqb
      omega

private lemma state_step {k m m' : ℕ} (hk : k + 2 < 64)
    (hs : state k = some (maskToFn m)) (hstep : stepMask k m = some m') :
    state (k + 1) = some (maskToFn m') := by
  unfold state
  rw [hs]
  dsimp only
  unfold stepMask at hstep
  dsimp only at hstep
  set j := k + 2
  have hg : (if j.Prime then Function.update (maskToFn m) j false else maskToFn m) =
      maskToFn (if isPrime256 j then m ||| (1 <<< j) else m) := by
    by_cases hp : j.Prime
    · have hp' : isPrime256 j = true := (prime_iff_isPrime256 (by omega)).mp hp
      simp [hp, hp', update_maskToFn_false]
    · have hp' : isPrime256 j = false := by
        cases h : isPrime256 j
        · rfl
        · exact absurd ((prime_iff_isPrime256 (by omega)).mpr h) hp
      simp [hp, hp']
  rw [hg]
  set g := if isPrime256 j then m ||| (1 <<< j) else m
  by_cases hb : balancedC g j = true
  · simp only [hb, ↓reduceIte, Option.some.injEq] at hstep
    subst hstep
    rw [if_pos ((balanced_maskToFn hk).mpr hb)]
  · have hbf : balancedC g j = false := Bool.eq_false_iff.mpr hb
    simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hstep
    rw [if_neg (fun h => hb ((balanced_maskToFn hk).mp h))]
    cases hff : findFlip g j with
    | none => simp [hff] at hstep
    | some p =>
      simp only [hff, Option.some.injEq] at hstep
      subst hstep
      obtain ⟨hex, hfg⟩ := findGreatest_eq_of_findFlip hk hff
      rw [if_pos hex, hfg, flip_maskToFn]

private def masks38 : List ℕ :=
  [0, 4, 12, 12, 44, 44, 172, 44, 44, 172, 2220, 172, 8364, 8364, 8364, 10412, 141484, 10412, 534700, 10412, 10412, 534700, 8923308, 8923308, 8923308, 9054380, 9054380, 665772, 537536684, 665772, 2148149420, 665772, 665772, 2148149420, 2148149420, 2685020332, 140123973804, 140123973804]

private lemma masks38_step_all :
    allPow2 6 0 (fun k => if k < 37 then stepMask k (masks38.getD k 0) == some (masks38.getD (k + 1) 0) else true) = true := by
  decide

private lemma state_eq_masks38 :
    ∀ k : ℕ, k ≤ 37 → state k = some (maskToFn (masks38.getD k 0)) := by
  intro k hk
  induction k with
  | zero =>
    change state 0 = some (maskToFn 0)
    simp [state, maskToFn_zero]
  | succ k ih =>
    have hstep := allPow2_sound 6 0 _ masks38_step_all k (Nat.zero_le _) (by omega)
    have hklt : k < 37 := by omega
    simp only [hklt, ↓reduceIte, beq_iff_eq] at hstep
    exact state_step (by omega) (ih (by omega)) hstep

/-- Computable integer square root for `n < 256`. -/
private def isqrt256 (n : ℕ) : ℕ :=
  ((List.range 16).reverse.find? (fun s => decide (s * s ≤ n))).getD 0

private lemma isqrt256_bounds_all :
    allPow2 8 0 (fun n =>
      let s := isqrt256 n
      decide (s * s ≤ n ∧ n < (s + 1) * (s + 1))) = true := by
  decide

private lemma isqrt256_eq_sqrt {n : ℕ} (hn : n < 256) : isqrt256 n = n.sqrt := by
  have hb := decide_eq_true_eq.mp (allPow2_sound 8 0 _ isqrt256_bounds_all n (Nat.zero_le _) hn)
  exact Nat.eq_sqrt.mpr hb

/-- Computable verifier for the `H1` inequality at a single `n < 256` using logarithmic-depth sums. -/
private def checkH1 (n : ℕ) : Bool :=
  let r := max (isqrt256 n) (n / 13)
  let k := min (2 * r) (n - 1) - 1
  let m := masks38.getD k 0
  let s1 : ℤ := sumPow2Int 8 0 (fun i =>
    if 1 ≤ i && i ≤ n && (pf256 i).all (fun q => decide (q ≤ r))
    then (if digitC m i then 1 else -1) else 0)
  let s2 : ℕ := sumPow2Nat 7 0 (fun p =>
    if r + 1 ≤ p && p ≤ n / 2 && isPrime256 p then
      (sumPow2Int 4 0 (fun i =>
        if 1 ≤ i && i ≤ n / p then (if digitC m i then 1 else -1) else 0)).natAbs
    else 0)
  let rhs : ℕ := sumPow2Nat 8 0 (fun p =>
    if n / 2 + 1 ≤ p && p ≤ n && isPrime256 p then 1 else 0)
  decide (s1.natAbs + s2 ≤ rhs)

private lemma checkH1_chunk0 :
    allPow2 5 0 (fun t => checkH1 (2 * t + 4)) = true := by
  decide

private lemma checkH1_chunk1 :
    allPow2 5 32 (fun t => checkH1 (2 * t + 4)) = true := by
  decide

private lemma checkH1_chunk2 :
    allPow2 5 64 (fun t => checkH1 (2 * t + 4)) = true := by
  decide

private lemma checkH1_chunk3 :
    allPow2 5 96 (fun t => if t < 126 then checkH1 (2 * t + 4) else true) = true := by
  decide

private lemma checkH1_all {t : ℕ} (ht : t < 126) : checkH1 (2 * t + 4) = true := by
  by_cases h0 : t < 32
  · exact allPow2_sound 5 0 _ checkH1_chunk0 t (Nat.zero_le _) h0
  · by_cases h1 : t < 64
    · exact allPow2_sound 5 32 _ checkH1_chunk1 t (by omega) h1
    · by_cases h2 : t < 96
      · exact allPow2_sound 5 64 _ checkH1_chunk2 t (by omega) h2
      · have h := allPow2_sound 5 96 _ checkH1_chunk3 t (by omega) (by omega)
        simpa [ht] using h

private lemma checkH1_sound {n : ℕ} (h4 : 4 ≤ n) (h256 : n < 256) (hc : checkH1 n = true) :
    let r := max n.sqrt (n / 13)
    ∀ f, state (min (2 * r) (n - 1) - 1) = some f →
      |(∑ i ∈ Icc 1 n with (∀ q ∈ i.primeFactorsList, q ≤ r), (if digit f i then (1 : ℤ) else -1))| +
        (∑ p ∈ ((Icc (r + 1) (n / 2)).filter Nat.Prime),
          |(∑ i ∈ Icc 1 (n / p), (if digit f i then (1 : ℤ) else -1))|)
        ≤ (((Icc (n / 2 + 1) n).filter Nat.Prime).card : ℤ) := by
  intro r f hsf
  have hsq : n.sqrt ≤ 15 := by
    have : n.sqrt < 16 := Nat.sqrt_lt'.mpr (by omega)
    omega
  have hr_le : r ≤ 19 := by omega
  have hk_le : min (2 * r) (n - 1) - 1 ≤ 37 := by omega
  have hst := state_eq_masks38 (min (2 * r) (n - 1) - 1) hk_le
  rw [hst] at hsf
  injection hsf with hfeq
  subst hfeq
  set m := masks38.getD (min (2 * r) (n - 1) - 1) 0
  unfold checkH1 at hc
  rw [isqrt256_eq_sqrt h256] at hc
  dsimp only at hc
  rw [decide_eq_true_eq] at hc
  set s1C : ℤ := sumPow2Int 8 0 (fun i =>
    if 1 ≤ i && i ≤ n && (pf256 i).all (fun q => decide (q ≤ r))
    then (if digitC m i then 1 else -1) else 0)
  set s2C : ℕ := sumPow2Nat 7 0 (fun p =>
    if r + 1 ≤ p && p ≤ n / 2 && isPrime256 p then
      (sumPow2Int 4 0 (fun i =>
        if 1 ≤ i && i ≤ n / p then (if digitC m i then 1 else -1) else 0)).natAbs
    else 0)
  set rhsC : ℕ := sumPow2Nat 8 0 (fun p =>
    if n / 2 + 1 ≤ p && p ≤ n && isPrime256 p then 1 else 0)
  have hc' : s1C.natAbs + s2C ≤ rhsC := hc
  have hs1 : (∑ i ∈ Icc 1 n with (∀ q ∈ i.primeFactorsList, q ≤ r),
      (if digit (maskToFn m) i then (1 : ℤ) else -1)) = s1C := by
    dsimp only [s1C]
    rw [sumPow2Int_eq, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun i hi => ?_
    · ext i
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, Bool.and_eq_true,
        decide_eq_true_eq, Nat.zero_le, true_and]
      constructor
      · rintro ⟨⟨h1, hin⟩, hall⟩
        refine ⟨by omega, ⟨h1, hin⟩, ?_⟩
        rw [List.all_eq_true]
        intro q hq
        rw [decide_eq_true_eq]
        exact hall q (by rwa [primeFactorsList_eq_pf256 h1 (by omega)])
      · rintro ⟨hi256, ⟨h1, hin⟩, hall⟩
        refine ⟨⟨h1, hin⟩, fun q hq => ?_⟩
        rw [primeFactorsList_eq_pf256 h1 (by omega)] at hq
        exact decide_eq_true_eq.mp ((List.all_eq_true.mp hall) q hq)
    · simp only [Finset.mem_filter, Finset.mem_Ico, Bool.and_eq_true, decide_eq_true_eq] at hi
      rw [digit_maskToFn hi.2.1.1 (by omega)]
  have hs2 : (∑ p ∈ ((Icc (r + 1) (n / 2)).filter Nat.Prime),
      |(∑ i ∈ Icc 1 (n / p), (if digit (maskToFn m) i then (1 : ℤ) else -1))|) = (s2C : ℤ) := by
    dsimp only [s2C]
    rw [sumPow2Nat_eq, ← Finset.sum_filter]
    push_cast
    refine Finset.sum_congr ?_ fun p hp => ?_
    · ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, Bool.and_eq_true,
        decide_eq_true_eq, Nat.zero_le, true_and]
      constructor
      · rintro ⟨⟨hrp, hpn⟩, hpr⟩
        exact ⟨by omega, ⟨hrp, hpn⟩, (prime_iff_isPrime256 (by omega)).mp hpr⟩
      · rintro ⟨hp128, ⟨hrp, hpn⟩, hpr⟩
        exact ⟨⟨hrp, hpn⟩, (prime_iff_isPrime256 (by omega)).mpr hpr⟩
    · simp only [Finset.mem_filter, Finset.mem_Ico, Bool.and_eq_true, decide_eq_true_eq] at hp
      congr 1
      rw [sumPow2Int_eq, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun i hi => ?_
      · ext i
        simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ico, Bool.and_eq_true,
          decide_eq_true_eq, Nat.zero_le, true_and]
        have hnp_lt : n / p < 16 := by
          have hr_ge_sqrt : n.sqrt ≤ r := le_max_left _ _
          have hlt_sq : n < (n.sqrt + 1) * (n.sqrt + 1) := Nat.lt_succ_sqrt n
          have hp_ge : n.sqrt + 1 ≤ p := by omega
          have hmul : n < 16 * p := by
            have : (n.sqrt + 1) ≤ 16 := by omega
            nlinarith
          exact Nat.div_lt_of_lt_mul (by linarith)
        constructor
        · rintro ⟨h1, hle⟩
          exact ⟨by omega, h1, hle⟩
        · rintro ⟨_, h1, hle⟩
          exact ⟨h1, hle⟩
      · simp only [Finset.mem_filter, Finset.mem_Ico, Bool.and_eq_true, decide_eq_true_eq] at hi
        have hle_n : n / p ≤ n := Nat.div_le_self _ _
        rw [digit_maskToFn hi.2.1 (by omega)]
  have hrhs : (((Icc (n / 2 + 1) n).filter Nat.Prime).card : ℤ) = (rhsC : ℤ) := by
    dsimp only [rhsC]
    congr 1
    rw [sumPow2Nat_eq, Finset.card_eq_sum_ones, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, Bool.and_eq_true,
      decide_eq_true_eq, Nat.zero_le, true_and]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hpr⟩
      exact ⟨by omega, ⟨hlo, hhi⟩, (prime_iff_isPrime256 (by omega)).mp hpr⟩
    · rintro ⟨hp256, ⟨hlo, hhi⟩, hpr⟩
      exact ⟨⟨hlo, hhi⟩, (prime_iff_isPrime256 (by omega)).mpr hpr⟩
  rw [hs1, hs2, hrhs, Int.abs_eq_natAbs]
  exact_mod_cast hc'

end OMA.A351386R2H1

theorem OMA.solution : OMA.R_oeis_a351386_R2.H1 := by
  intro n h4 h256 heven
  obtain ⟨k, hk⟩ := heven
  have ht : k - 2 < 126 := by omega
  have hn : n = 2 * (k - 2) + 4 := by omega
  have hc := OMA.A351386R2H1.checkH1_all ht
  rw [← hn] at hc
  exact OMA.A351386R2H1.checkH1_sound h4 h256 hc

