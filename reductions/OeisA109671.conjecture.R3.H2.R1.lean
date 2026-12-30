import OMAReductions.R_OeisA109671_conjecture_R3

-- Reduction OeisA109671.conjecture.R3.H2.R1 of step OeisA109671.conjecture.R3.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_OeisA109671_conjecture_R3_H2_R1

/-!
A test at the right neighbours of doubled indices, and an unconditional family.
Write S n for the sum before n. Say m has bound c if for every 0 < i < m,
2 a(i) + S(i+1) ≤ S(m) + c. The bound is updated by c ↦ max (2 a(m)) (c - a(m)).
It controls a(2m-1). At an index of value 2 with bound 10 the next right neighbour
a(2m+1) can only be 1, 3, 5 or 7. Remainder zero forces 3 and preserves bound 10
at 2m. Remainder two forces 5 and hence walk entry 4.

H1 asks for arbitrarily long runs of zeros modulo 3 followed by either nonzero
digit. H2 compares attainable lengths. A zero run of length d ending in one
should be matched somewhere by a zero run of length floor(d/2) ending in two.
Both assertions are open. Allowing the loss of half the length suffices since
one can start at twice the requested depth.
The d right neighbours force the full block of length 2^d - 1 by odd induction.

Independently of H1 and H2, the certificate below gives B = 79383267840 for
N = 256. The three terms 2,1,1 at an aligned index with bound 2 recur at
arbitrarily large indices. Their doubled intervals copy both the block and the
next odd term, giving arbitrarily large B for each N ≤ 256.

The walk and odd induction build on R3 by @doncan-orozco, including the
tripling and focusing arguments credited there to @kyka776, @amp2600 and
@perturbedmuffin, following Daniel Larsen, Focusing Sequences and Self-Similarity,
Fibonacci Quarterly 58 (2020), 231-240.
-/

open OeisA109671 Finset
open OMA.R_OeisA109671_conjecture_R3 (a_even a_odd)

private theorem a_one : a 1 = 1 := by rw [a.eq_def]; decide

private theorem entry_value {f : ℕ → ℕ} (hz : f 0 = 0)
    (hs : ∀ k, f (k+1) = if a (k+1) ≤ f k then f k - a (k+1) else f k + a (k+1))
    (n : ℕ) : a (2*n+1) = f n + 1 := by
  induction n with
  | zero => simpa [hz] using a_one
  | succ n ih =>
    rw [hs, a_odd _ (by omega), show 2*(n+1)-1 = 2*n+1 by omega, ih]
    split <;> split <;> omega

-- Extend along the even subsequence, then induct on the odd positions.
private theorem extend_prefix {b n : ℕ}
    (tail : ∀ j, 0 < j → j < n → a (b+j) = 3*a j) (first : a (2*b+1) = 3) :
    ∀ j, 0 < j → j < 2*n → a (2*b+j) = 3*a j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj hn
    obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' j
    · rw [← mul_add, a_even, a_even, tail t (by omega) (by omega)]
    · rcases Nat.eq_zero_or_pos t with rfl | ht
      · rw [show 2*0+1 = 1 by decide, first, a_one]
      rw [show 2*b+(2*t+1)=2*(b+t)+1 by omega, a_odd _ (by omega), a_odd _ ht,
        show 2*(b+t)-1=2*b+(2*t-1) by omega,
        ih (2*t-1) (by omega) (by omega) (by omega), tail t ht (by omega)]
      split <;> split <;> omega

private theorem many_doubles (m : ℕ) :
    ∀ d : ℕ, (∀ i : ℕ, i < d → a (2*(2^i*m)+1) = 3) →
      ∀ k, 0 < k → k < 2^d → a (2^d*m+k) = 3*a k := by
  intro d
  induction d with
  | zero =>
    intro _ k hk hlim
    norm_num at hlim
    omega
  | succ d ih =>
    intro h
    rw [pow_succ', mul_assoc]
    exact extend_prefix (ih (fun i hi => h i (by omega)))
      (h d (by omega))


-- Subtraction consumes part of the remaining sum. An addition is at most
-- twice the step, so the bound also controls that case.
private theorem cap_last {s : ℕ → ℕ} (suc : ∀ i, s (i+1) = s i + a i)
    {m c : ℕ} (hm : 0 < m) (hc : 0 < c)
    (cap : ∀ i, 0 < i → i < m → 2*a i + s (i+1) ≤ s m + c) :
    a (2*m-1) ≤ c := by
  have walk (i : ℕ) (hi : i < m) : a (2*i+1) + s (i+1) ≤ s m + c := by
    induction i with
    | zero =>
      have mono : Monotone s :=
        monotone_nat_of_le_succ (fun n => by rw [suc]; omega)
      have := mono (show 1 ≤ m by omega)
      rw [show 2*0+1=1 by decide, a_one]
      omega
    | succ i ih =>
      have left := ih (by omega)
      have right := cap (i+1) (by omega) hi
      have eq := suc (i+1)
      rw [a_odd _ (by omega), show 2*(i+1)-1 = 2*i+1 by omega]
      split <;> omega
  have h := walk (m-1) (by omega)
  rw [show 2*(m-1)+1=2*m-1 by omega, Nat.sub_add_cancel hm] at h
  omega

private theorem gap_even {s : ℕ → ℕ} (suc : ∀ i, s (i+1) = s i + a i)
    (i m : ℕ) (hi : i ≤ m) : s (2*i) + s m ≤ s (2*m) + s i := by
  induction m, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega, suc (2*m+1), suc (2*m), a_even, suc m]
    omega

-- The even terms are inherited. Each preceding odd term is at most the sum
-- of the next two entries. Induct from the right endpoint.
private theorem cap_double {s : ℕ → ℕ} (suc : ∀ i, s (i+1) = s i + a i)
    {m c : ℕ} (cap : ∀ i, 0 < i → i < m → 2*a i + s (i+1) ≤ s m + c)
    (endpt : 2*a (2*m-1) ≤ c) :
    ∀ i, 0 < i → i < 2*m → 2*a i + s (i+1) ≤ s (2*m) + c := by
  have mid (t : ℕ) (ht : 0 < t) (hm : t < m) :
      2*a t + s (2*t+1+1) ≤ s (2*m) + c := by
    have lo := gap_even suc (t+1) m hm
    rw [show 2*(t+1)=2*t+1+1 by omega] at lo
    have hi := cap t ht hm
    omega
  intro i hi him
  generalize hd : 2*m-i = d
  induction d using Nat.strong_induction_on generalizing i with
  | h d ih =>
    rcases eq_or_ne i (2*m-1) with he | he
    · subst i
      rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*m)]
      omega
    obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' i
    · have h := mid t (by omega) (by omega)
      rw [suc (2*t+1)] at h
      rw [a_even]
      omega
    · let k := t+1
      have kpos : 0 < k := by unfold k; omega
      have eq : 2*t+1 = 2*k-1 := by unfold k; omega
      have h := mid k kpos (by omega)
      have h' := ih (2*m-(2*k+1)) (by omega) (2*k+1) (by omega) (by omega) rfl
      have below : a (2*k-1) ≤ a (2*k+1) + a k := by
        rw [a_odd _ kpos]
        split <;> omega
      have sum := suc (2*k+1)
      have sum' := suc (2*k)
      rw [a_even] at sum'
      rw [eq, Nat.sub_add_cancel (by omega : 1 ≤ 2*k)]
      omega

private theorem value_mod_two (m : ℕ) (hm : 0 < m) :
    a m % 2 = if m % 3 = 0 then 0 else 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' m
    · rw [a_even, ih t (by omega) (by omega)]
      split <;> split <;> omega
    · by_cases ht : t = 0
      · subst t
        simp [a_one]
      have h1 := ih (2*t-1) (by omega) (by omega)
      have h2 := ih t (by omega) (by omega)
      rw [a_odd t (by omega)]
      obtain h | h | h : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
      all_goals split_ifs at h1 h2 ⊢ <;> omega

private theorem odd_above_two (m : ℕ) (hm : 0 < m) (ha : a m = 2) :
    a (2*m-1) % 2 = 1 := by
  have h := value_mod_two m hm
  have k := value_mod_two (2*m-1) (by omega)
  split_ifs at h k <;> omega

private theorem boundary_digits {s : ℕ → ℕ} (suc : ∀ i, s (i+1) = s i + a i)
    {m : ℕ} (hm : 0 < m) (ha : a m = 2)
    (cap : ∀ i, 0 < i → i < m → 2*a i + s (i+1) ≤ s m + 10) :
    (3 ∣ a (2*m+1) → a (2*m+1) = 3 ∧
      ∀ i, 0 < i → i < 2*m → 2*a i + s (i+1) ≤ s (2*m) + 10) ∧
    (a (2*m+1) % 3 = 2 → a (2*m+1) = 5) := by
  have ho := odd_above_two m hm ha
  have hb := cap_last suc hm (by decide : 0 < 10) cap
  have eq := a_odd m hm
  rw [ha] at eq
  have limits : a (2*m+1) ≤ 7 ∧ a (2*m+1) % 2 = 1 := by
    split at eq <;> omega
  constructor
  · intro h
    have val : a (2*m+1) = 3 := by omega
    refine ⟨val, cap_double suc cap ?_⟩
    split at eq <;> omega
  · intro h
    omega

-- The argument x of the fold is the odd value immediately before this interval.
private theorem row_generate (b n : ℕ) (hb : 0 < b) :
    (((List.range' b n).map a).foldr
      (fun y g x => let z := if x > y then x-y else x+y
                    y :: z :: g z) (fun _ => [])) (a (2*b-1)) =
      (List.range' (2*b) (2*n)).map a := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, List.foldr_cons, Nat.mul_succ,
      List.range'_succ, List.range'_succ, List.map_cons, List.map_cons, a_even, a_odd _ hb]
    specialize ih (b+1) (by omega)
    rw [show 2*(b+1)-1 = 2*b+1 by omega,
      show 2*(b+1) = 2*b+1+1 by omega, a_odd _ hb] at ih
    exact congrArg (fun l => a b :: _ :: l) ih

private theorem cut_row {n m : ℕ} (b : ℕ) (hm : m ≤ n) :
    ((List.range' b n).map a).take m = (List.range' b m).map a := by
  rw [← List.map_take]
  rw [show n = m + (n-m) by omega]
  rw [← List.range'_append, List.take_left' (by simp)]

private theorem cap_move {s : ℕ → ℕ} (suc : ∀ i, s (i+1) = s i + a i)
    {b c : ℕ} (hb : 0 < b) (cap : ∀ i, 0 < i → i < b → 2*a i + s (i+1) ≤ s b + c)
    (n : ℕ) :
    ∀ i, 0 < i → i < b+n → 2*a i + s (i+1) ≤ s (b+n) +
      ((List.range' b n).map a).foldl (fun v y => max (2*y) (v-y)) c := by
  induction n generalizing b c with
  | zero => simpa using cap
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, List.foldl_cons,
      show b + (n+1) = b+1+n by omega]
    apply ih (by omega)
    intro i hi hlt
    rw [suc b]
    have lo := le_max_left (2*a b) (c-a b)
    have high := le_max_right (2*a b) (c-a b)
    rcases eq_or_ne i b with he | he
    · subst i; rw [suc]; omega
    · have := cap i hi (by omega)
      omega

-- Consider every possible incoming odd value using its bound and parity.
-- All must give exactly the claimed slice and a valid bound at its start.
private theorem row_step {s : ℕ → ℕ} (suc : ∀ i, s (i+1) = s i + a i)
    {b n c : ℕ} {xs : List ℕ}
    (old : (∀ i, 0 < i → i < b → 2*a i + s (i+1) ≤ s b + c) ∧
      (List.range' b n).map a = xs)
    {j r d : ℕ} {ys : List ℕ}
    (shape : 0 < b ∧ 0 < c ∧ 2*b ≤ j ∧ j+r ≤ 2*(b+n))
    (cert : ∀ x ∈ List.range (c+1), x % 2 = (if (2*b-1) % 3 = 0 then 0 else 1) →
      let row := xs.foldr (fun y g t => let z := if t > y then t-y else t+y
                                        y :: z :: g z) (fun _ => []) x
      ((row.drop (j-2*b)).take r = ys ∧
       (row.take (j-2*b)).foldl (fun v y => max (2*y) (v-y)) (max c (2*x)) ≤ d)) :
    (∀ i, 0 < i → i < j → 2*a i + s (i+1) ≤ s j + d) ∧
      (List.range' j r).map a = ys := by
  obtain ⟨hb, hc, hlo, hhi⟩ := shape
  have h := cap_last suc hb hc old.1
  have par := value_mod_two (2*b-1) (by omega)
  specialize cert (a (2*b-1)) (List.mem_range.mpr (by omega)) par
  dsimp only at cert
  rw [← old.2, row_generate b n hb] at cert
  obtain ⟨hseq, hcap⟩ := cert
  rw [← List.map_drop, List.drop_range', mul_one, Nat.add_sub_of_le hlo,
    cut_row j (by omega)] at hseq
  rw [cut_row (2*b) (by omega)] at hcap
  refine ⟨?_, hseq⟩
  have hold : ∀ i, 0 < i → i < b → 2*a i + s (i+1) ≤ s b + max c (2*a (2*b-1)) := by
    intro i hi hl
    have := old.1 i hi hl
    omega
  have start := cap_double suc hold (by omega)
  have pass := cap_move suc (by omega) start (j-2*b)
  rw [Nat.add_sub_of_le hlo] at pass
  intro i hi hij
  exact le_trans (pass i hi hij) (Nat.add_le_add_left hcap _)

private theorem at_one {n : ℕ} {xs ys : List ℕ} (h : (List.range' 1 n).map a = xs)
    (cert : 1 :: ((xs.foldr (fun y g x => let z := if x > y then x-y else x+y
                                          y :: z :: g z) (fun _ => [])) 1) = ys) :
    (List.range' 1 (2*n+1)).map a = ys := by
  have step := row_generate 1 n (by decide)
  rw [h, show 2*1-1=1 by decide, a_one] at step
  rw [List.range'_succ, List.map_cons, a_one]
  rw [step] at cert
  exact cert

private theorem row_last {b n x : ℕ} {xs : List ℕ} (h : (List.range' b n).map a = xs)
    (hc : xs.getLast? = some x) : a (b+n-1) = x := by
  rw [← h, List.getLast?_map, List.getLast?_range'] at hc
  split at hc
  · contradiction
  · exact Option.some.inj hc

-- Each xs computes one candidate slice. Each w checks it for every admissible
-- input. Only coordinates, initial choices and bounds are supplied to the kernel.
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem fixture {s : ℕ → ℕ} (suc : ∀ i, s (i+1) = s i + a i) :
    (∀ k, 0 < k → k < 256 → a (79383267840+k) = 3*a k) ∧ a 158766535681 = 5 := by
  let Window (b n c : ℕ) (xs : List ℕ) : Prop :=
    (∀ i, 0 < i → i < b → 2*a i + s (i+1) ≤ s b + c) ∧ (List.range' b n).map a = xs
  let sweep (xs : List ℕ) (x : ℕ) : List ℕ :=
    xs.foldr (fun y g t => let z := if t > y then t-y else t+y; y :: z :: g z) (fun _ => []) x
  let xs0 := [1,1,2]
  have init1 : (List.range' 1 1).map a = [1] := by simp [List.range'_succ, a_one]
  have w0 : Window 1 3 1 xs0 :=
    ⟨by intro i hi h; omega, at_one init1 (by decide +kernel)⟩
  let xs1 := ((sweep xs0 1).drop 1).take 2
  have w1 : Window 3 2 2 xs1 :=
    row_step suc w0 (by decide) (by decide +kernel)
  let xs2 := ((sweep xs1 1).drop 0).take 4
  have w2 : Window 6 4 2 xs2 :=
    row_step suc w1 (by decide) (by decide +kernel)
  let xs3 := ((sweep xs2 1).drop 0).take 7
  have w3 : Window 12 7 2 xs3 :=
    row_step suc w2 (by decide) (by decide +kernel)
  let xs4 := ((sweep xs3 1).drop 0).take 13
  have w4 : Window 24 13 2 xs4 :=
    row_step suc w3 (by decide) (by decide +kernel)
  let xs5 := ((sweep xs4 1).drop 0).take 26
  have w5 : Window 48 26 2 xs5 :=
    row_step suc w4 (by decide) (by decide +kernel)
  let xs6 := ((sweep xs5 1).drop 24).take 28
  have w6 : Window 120 28 6 xs6 :=
    row_step suc w5 (by decide) (by decide +kernel)
  let xs7 := ((sweep xs6 1).drop 40).take 16
  have w7 : Window 280 16 4 xs7 :=
    row_step suc w6 (by decide) (by decide +kernel)
  let xs8 := ((sweep xs7 1).drop 11).take 21
  have w8 : Window 571 21 4 xs8 :=
    row_step suc w7 (by decide) (by decide +kernel)
  let xs9 := ((sweep xs8 1).drop 25).take 16
  have w9 : Window 1167 16 2 xs9 :=
    row_step suc w8 (by decide) (by decide +kernel)
  let xs10 := ((sweep xs9 1).drop 0).take 32
  have w10 : Window 2334 32 2 xs10 :=
    row_step suc w9 (by decide) (by decide +kernel)
  let xs11 := ((sweep xs10 1).drop 0).take 64
  have w11 : Window 4668 64 2 xs11 :=
    row_step suc w10 (by decide) (by decide +kernel)
  let xs12 := ((sweep xs11 1).drop 36).take 92
  have w12 : Window 9372 92 2 xs12 :=
    row_step suc w11 (by decide) (by decide +kernel)
  let xs13 := ((sweep xs12 1).drop 0).take 183
  have w13 : Window 18744 183 2 xs13 :=
    row_step suc w12 (by decide) (by decide +kernel)
  let xs14 := ((sweep xs13 1).drop 0).take 365
  have w14 : Window 37488 365 2 xs14 :=
    row_step suc w13 (by decide) (by decide +kernel)
  let xs15 := ((sweep xs14 1).drop 468).take 262
  have w15 : Window 75444 262 6 xs15 :=
    row_step suc w14 (by decide) (by decide +kernel)
  let xs16 := ((sweep xs15 1).drop 384).take 140
  have w16 : Window 151272 140 5 xs16 :=
    row_step suc w15 (by decide) (by decide +kernel)
  let xs17 := ((sweep xs16 1).drop 249).take 31
  have w17 : Window 302793 31 6 xs17 :=
    row_step suc w16 (by decide) (by decide +kernel)
  let xs18 := ((sweep xs17 1).drop 30).take 31
  have w18 : Window 605616 31 2 xs18 :=
    row_step suc w17 (by decide) (by decide +kernel)
  let xs19 := ((sweep xs18 1).drop 0).take 61
  have w19 : Window 1211232 61 2 xs19 :=
    row_step suc w18 (by decide) (by decide +kernel)
  let xs20 := ((sweep xs19 1).drop 0).take 122
  have w20 : Window 2422464 122 2 xs20 :=
    row_step suc w19 (by decide) (by decide +kernel)
  let xs21 := ((sweep xs20 1).drop 0).take 243
  have w21 : Window 4844928 243 2 xs21 :=
    row_step suc w20 (by decide) (by decide +kernel)
  let xs22 := ((sweep xs21 1).drop 0).take 485
  have w22 : Window 9689856 485 2 xs22 :=
    row_step suc w21 (by decide) (by decide +kernel)
  let xs23 := ((sweep xs22 1).drop 864).take 105
  have w23 : Window 19380576 105 3 xs23 :=
    row_step suc w22 (by decide) (by decide +kernel)
  let xs24 := ((sweep xs23 1).drop 36).take 174
  have w24 : Window 38761188 174 3 xs24 :=
    row_step suc w23 (by decide) (by decide +kernel)
  let xs25 := ((sweep xs24 1).drop 24).take 323
  have w25 : Window 77522400 323 2 xs25 :=
    row_step suc w24 (by decide) (by decide +kernel)
  let xs26 := ((sweep xs25 1).drop 348).take 298
  have w26 : Window 155045148 298 3 xs26 :=
    row_step suc w25 (by decide) (by decide +kernel)
  let xs27 := ((sweep xs26 1).drop 243).take 352
  have w27 : Window 310090539 352 2 xs27 :=
    row_step suc w26 (by decide) (by decide +kernel)
  let xs28 := ((sweep xs27 1).drop 449).take 255
  have w28 : Window 620181527 255 6 xs28 :=
    row_step suc w27 (by decide) (by decide +kernel)
  let xs29 := ((sweep xs28 2).drop 68).take 440
  have w29 : Window 1240363122 440 2 xs29 :=
    row_step suc w28 (by decide) (by decide +kernel)
  let xs30 := ((sweep xs29 1).drop 744).take 134
  have w30 : Window 2480726988 134 10 xs30 :=
    row_step suc w29 (by decide) (by decide +kernel)
  let xs31 := ((sweep xs30 1).drop 138).take 128
  have w31 : Window 4961454114 128 6 xs31 :=
    row_step suc w30 (by decide) (by decide +kernel)
  let xs32 := ((sweep xs31 1).drop 84).take 170
  have w32 : Window 9922908312 170 2 xs32 :=
    row_step suc w31 (by decide) (by decide +kernel)
  let xs33 := ((sweep xs32 1).drop 0).take 338
  have w33 : Window 19845816624 338 2 xs33 :=
    row_step suc w32 (by decide) (by decide +kernel)
  let xs34 := ((sweep xs33 1).drop 400).take 274
  have w34 : Window 39691633648 274 4 xs34 :=
    row_step suc w33 (by decide) (by decide +kernel)
  let xs35 := ((sweep xs34 1).drop 412).take 134
  have w35 : Window 79383267708 134 6 xs35 :=
    row_step suc w34 (by decide) (by decide +kernel)
  let xs36 := ((sweep xs35 1).drop 265).take 1
  have w36 : Window 158766535681 1 12 xs36 :=
    row_step suc w35 (by decide) (by decide +kernel)
  refine ⟨?_, row_last w36.2 (by decide +kernel)⟩
  apply many_doubles 310090890 8
  intro i hi
  interval_cases i
  · exact row_last w28.2 (by decide +kernel)
  · exact row_last w29.2 (by decide +kernel)
  · exact row_last w30.2 (by decide +kernel)
  · exact row_last w31.2 (by decide +kernel)
  · exact row_last w32.2 (by decide +kernel)
  · exact row_last w33.2 (by decide +kernel)
  · exact row_last w34.2 (by decide +kernel)
  · exact row_last w35.2 (by decide +kernel)

private theorem transfer {f : ℕ → ℕ} {b : ℕ} (hx : a (2*b+1) = 5)
    (hz : f 0 = 0)
    (hs : ∀ k, f (k+1) = if a (k+1) ≤ f k then f k - a (k+1) else f k + a (k+1)) :
    f b = 4 ∨ f b = 10 := by
  have := entry_value hz hs b
  left
  omega

private theorem seed_image {s : ℕ → ℕ} (suc : ∀ i, s (i+1) = s i + a i)
    {b : ℕ} (hb : 0 < b) (h3 : 3 ∣ b)
    (hcap : ∀ i, 0 < i → i < b → 2*a i + s (i+1) ≤ s b + 2)
    (hseq : (List.range' b 3).map a = [2,1,1]) (j : ℕ) :
    (∀ i, 0 < i → i < 2^j*b → 2*a i + s (i+1) ≤ s (2^j*b) + 2) ∧
    (List.range' (2^j*b) (2^j*3)).map a =
      (fun xs : List ℕ => xs.foldr
        (fun y g x => let z := if x > y then x-y else x+y; y :: z :: g z)
        (fun _ => []) 1)^[j] [2,1,1] := by
  induction j with
  | zero => simpa using And.intro hcap hseq
  | succ j ih =>
    have pos : 0 < 2^j*b := by positivity
    have div : 3 ∣ 2^j*b := dvd_mul_of_dvd_right h3 _
    have odd := value_mod_two (2*(2^j*b)-1) (by omega)
    rw [if_neg (by omega)] at odd
    have bound := cap_last suc pos (by decide) ih.1
    have one : a (2*(2^j*b)-1) = 1 := by omega
    rw [pow_succ', mul_assoc, mul_assoc]
    refine ⟨cap_double suc ih.1 (by omega), ?_⟩
    rw [← row_generate _ _ pos, ih.2, one, Function.iterate_succ_apply']

private theorem first_seed {s : ℕ → ℕ} (suc : ∀ i, s (i+1) = s i + a i) :
    (∀ i, 0 < i → i < 3 → 2*a i + s (i+1) ≤ s 3 + 2) ∧
      (List.range' 3 3).map a = [2,1,1] := by
  have h1 : (List.range' 1 1).map a = [1] := by simp [List.range'_succ, a_one]
  have h3 : (List.range' 1 3).map a = [1,1,2] :=
    at_one h1 (by decide +kernel)
  exact row_step suc (b := 1) (c := 1)
    ⟨by intro i hi h; omega, h3⟩ (by decide) (by decide +kernel)

-- Three doublings suffice. The last three entries reproduce the input
-- at 8*b+21, with the same bound.
private theorem seed_repeats {s : ℕ → ℕ} (suc : ∀ i, s (i+1) = s i + a i)
    (L : ℕ) :
    ∃ b : ℕ, L ≤ b ∧ 0 < b ∧ 3 ∣ b ∧
      (∀ i, 0 < i → i < b → 2*a i + s (i+1) ≤ s b + 2) ∧
      (List.range' b 3).map a = [2,1,1] := by
  let W (b n : ℕ) (xs : List ℕ) : Prop :=
    (∀ i, 0 < i → i < b → 2*a i + s (i+1) ≤ s b + 2) ∧
      (List.range' b n).map a = xs
  induction L with
  | zero => exact ⟨3, by decide, by decide, by decide, first_seed suc⟩
  | succ L ih =>
    obtain ⟨b, hL, hb, h3, cap, seq⟩ := ih
    have next : W (4*b) 12 [2,3,3,6,1,5,2,3,1,2,1,1] :=
      seed_image suc hb h3 cap seq 2
    refine ⟨8*b+21, by omega, by omega, by omega, ?_⟩
    refine row_step suc next (by omega) ?_
    intro x hx hp
    rw [List.mem_range] at hx
    rw [if_neg (by omega)] at hp
    obtain rfl : x = 1 := by omega
    rw [show 8*b+21 - 2*(4*b) = 21 by omega]
    decide +kernel

private theorem repeated_rows {s : ℕ → ℕ} (suc : ∀ i, s (i+1) = s i + a i)
    (L : ℕ) :
    ∃ b, L ≤ b ∧ ∀ j k : ℕ, k < 2^j * 3 →
      a (2^j*b+k) = a (2^j*3+k) := by
  obtain ⟨b, hL, hb, h3, hcap, hseq⟩ := seed_repeats suc L
  obtain ⟨cap, seq⟩ := first_seed suc
  refine ⟨b, hL, ?_⟩
  intro j k hk
  have left := (seed_image suc hb h3 hcap hseq j).2
  have right := (seed_image suc (by decide : 0 < 3)
    (by decide) cap seq j).2
  have fetch := congrArg (fun xs : List ℕ => xs[k]?) (left.trans right.symm)
  simpa only [List.getElem?_map, List.getElem?_range' hk, one_mul, Option.map_some,
    Option.some.injEq] using fetch

-- Levels 34 and 35 give the block and the entrance value at the same shift.
private theorem many_small {s : ℕ → ℕ} (suc : ∀ i, s (i+1) = s i + a i)
    (L : ℕ) :
    ∃ B : ℕ, L ≤ B ∧ (∀ k, 0 < k → k < 256 → a (B+k) = 3*a k) ∧
      a (2*B+1) = 5 := by
  obtain ⟨b, hb, eq⟩ := repeated_rows suc L
  obtain ⟨mainRow, exitRow⟩ := fixture suc
  refine ⟨17179869184*b + 27843660288, by omega, ?_, ?_⟩
  · intro k hk hl
    have h := eq 34 (27843660288+k) (by norm_num; omega)
    rw [add_assoc]
    rw [← add_assoc (2^34*3)] at h
    exact h.trans (mainRow k hk hl)
  · have h := eq 35 55687320577 (by decide)
    rw [show 2*(17179869184*b + 27843660288)+1 = 2^35*b + 55687320577 by ring]
    exact h.trans exitRow

private theorem lift_digits {s : ℕ → ℕ} (suc : ∀ i, s (i+1) = s i + a i)
    {m d : ℕ} (hm : 0 < m) (ha : a m = 2)
    (cap : ∀ i, 0 < i → i < m → 2*a i + s (i+1) ≤ s m + 10)
    (run : ∀ i, i < d → 3 ∣ a (2*(2^i*m)+1))
    (last : a (2*(2^d*m)+1) % 3 = 2) :
    (∀ k, 0 < k → k < 2^d → a (2^d*m+k) = 3*a k) ∧
    a (2*(2^d*m)+1) = 5 := by
  have inv (i : ℕ) (hi : i ≤ d) : a (2^i*m) = 2 ∧
      ∀ k, 0 < k → k < 2^i*m → 2*a k + s (k+1) ≤ s (2^i*m) + 10 := by
    induction i with
    | zero => simpa using And.intro ha cap
    | succ i ih =>
      obtain ⟨heq, hold⟩ := ih (by omega)
      rw [pow_succ', mul_assoc, a_even]
      exact ⟨heq, ((boundary_digits suc (by positivity)
        heq hold).1 (run i hi)).2⟩
  constructor
  · apply many_doubles
    intro i hi
    obtain ⟨heq, hold⟩ := inv i hi.le
    exact ((boundary_digits suc (by positivity)
      heq hold).1 (run i hi)).1
  · obtain ⟨heq, hold⟩ := inv d le_rfl
    exact (boundary_digits suc (by positivity) heq hold).2 last

/-- Arbitrarily late first nonzero remainders, with either exit allowed. -/
def H1 : Prop :=
  ∀ L : ℕ, ∃ d m : ℕ, L ≤ d ∧ 0 < m ∧ a m = 2 ∧
    (∀ i, 0 < i → i < m →
      2*a i + (∑ t ∈ range (i+1), a t) ≤ (∑ t ∈ range m, a t) + 10) ∧
    (∀ i < d, 3 ∣ a (2*(2^i*m)+1)) ∧ a (2*(2^d*m)+1) % 3 ≠ 0

/-- Compare attainable delays. A run ending in one only needs a run
ending in two of half its length, possibly at a different index. -/
def H2 : Prop :=
  ∀ d m : ℕ, 0 < m → a m = 2 →
    (∀ i, 0 < i → i < m →
      2*a i + (∑ t ∈ range (i+1), a t) ≤ (∑ t ∈ range m, a t) + 10) →
    (∀ i < d, 3 ∣ a (2*(2^i*m)+1)) → a (2*(2^d*m)+1) % 3 = 1 →
    ∃ t : ℕ, 0 < t ∧ a t = 2 ∧
      (∀ i, 0 < i → i < t →
        2*a i + (∑ j ∈ range (i+1), a j) ≤ (∑ j ∈ range t, a j) + 10) ∧
      (∀ i < d/2, 3 ∣ a (2*(2^i*t)+1)) ∧ a (2*(2^(d/2)*t)+1) % 3 = 2

theorem main : H1 → H2 → OMA.R_OeisA109671_conjecture_R3.H2 := by
  intro active compareDelays N
  have choose_column (L : ℕ) :
      ∃ d m : ℕ, L ≤ d ∧ 0 < m ∧ a m = 2 ∧
        (∀ i, 0 < i → i < m →
          2*a i + (∑ t ∈ range (i+1), a t) ≤ (∑ t ∈ range m, a t) + 10) ∧
        (∀ i < d, 3 ∣ a (2*(2^i*m)+1)) ∧ a (2*(2^d*m)+1) % 3 = 2 := by
    obtain ⟨d, m, hd, hm, ha, cap, run, last⟩ := active (2*L)
    by_cases ok : a (2*(2^d*m)+1) % 3 = 2
    · exact ⟨d, m, by omega, hm, ha, cap, run, ok⟩
    obtain ⟨t, ht, hval, hcap, hrun, hend⟩ :=
      compareDelays d m hm ha cap run (by omega)
    exact ⟨d/2, t, by omega, ht, hval, hcap, hrun, hend⟩
  have all_blocks (N L : ℕ) :
      ∃ B : ℕ, L ≤ B ∧ (∀ k, 0 < k → k < N → a (B+k) = 3*a k) ∧
        a (2*B+1) = 5 := by
    by_cases small : N ≤ 256
    · obtain ⟨B, hB, row, last⟩ := many_small
        (s := fun n => ∑ j ∈ range n, a j) (sum_range_succ a) L
      exact ⟨B, hB, fun k hk hkn => row k hk (by omega), last⟩
    obtain ⟨d, m, hd, hm, ha, cap, run, last⟩ := choose_column (max N L)
    obtain ⟨row, exitVal⟩ := lift_digits
      (s := fun n => ∑ j ∈ range n, a j) (sum_range_succ a) hm ha cap run last
    have big : d < 2^d := Nat.lt_two_pow_self
    have far := Nat.le_mul_of_pos_right (2^d) hm
    exact ⟨2^d*m, by omega, fun k hk hkn => row k hk (by omega), exitVal⟩
  obtain ⟨B, _, row, last⟩ := all_blocks N 0
  refine ⟨B, row, ?_⟩
  apply transfer (b := B) last
  · rfl
  · intro k; rfl

end OMA.R_OeisA109671_conjecture_R3_H2_R1
