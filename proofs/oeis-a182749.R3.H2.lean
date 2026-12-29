import OMAReductions.R_oeis_a182749_R3
import Mathlib

-- Credit: @xor2k for the original proof and all 147 Proth certificates.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/686dce0d3ca4de441c9603f987aa58a6a43a9f95/proofs/oeis-a182749.R3.H2.lean (via LTS Wiki)
-- Credit: @FransDevelopment for reconstructing the allocation from (p,m).
namespace A182749Finite

open OMA.S_oeis_a182749
open OMA.R_oeis_a182749_R1 (candidate_of_prime_power_window)

/-- Binary exponentiation with reduction modulo `q` at each step. -/
private def powModAux (q a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % q
  | fuel + 1, n =>
    let b := powModAux q a fuel (n / 2)
    if n % 2 = 0 then b ^ 2 % q else (b ^ 2 * a) % q

private theorem powModAux_spec (q a fuel n : ℕ) (hn : n < 2 ^ fuel) :
    powModAux q a fuel n = a ^ n % q := by
  induction fuel generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [powModAux, this]
  | succ fuel ih =>
    have hhalf : n / 2 < 2 ^ fuel :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by simpa [pow_succ] using hn)
    rw [powModAux, ih _ hhalf]
    split
    · rename_i h
      have he : n = (n / 2) * 2 := by omega
      rw [← Nat.pow_mod, ← pow_mul, ← he]
    · rename_i h
      have he : n = (n / 2) * 2 + 1 := by omega
      calc
        _ = ((a ^ (n / 2) % q) ^ 2 % q * (a % q)) % q := Nat.mul_mod _ _ _
        _ = ((a ^ (n / 2)) ^ 2 % q * (a % q)) % q := by rw [← Nat.pow_mod]
        _ = ((a ^ (n / 2)) ^ 2 * a) % q := (Nat.mul_mod _ _ _).symm
        _ = _ := by rw [← pow_mul, ← pow_succ, ← he]

private def powMod (q a n : ℕ) : ℕ := powModAux q a (n.log2 + 1) n

private theorem powMod_spec (q a n : ℕ) : powMod q a n = a ^ n % q := by
  apply powModAux_spec
  by_cases hn : n = 0
  · subst n
    decide
  · exact (Nat.log2_lt hn).mp (Nat.lt_succ_self _)

private def power (a n : ℕ) : ℕ := powMod 0 a n

private theorem power_spec (a n : ℕ) : power a n = a ^ n := by
  simp [power, powMod_spec]

/-- In Proth's test, the half-power congruence forces `a ^ k` to have order
`2 ^ (s + 1)` modulo the least prime divisor. -/
private theorem prime_of_proth {k s a : ℕ} (hk : 0 < k) (hbound : k < 2 ^ (s + 1))
    (hmod : a ^ (k * 2 ^ s) % (k * 2 ^ (s + 1) + 1) = k * 2 ^ (s + 1) + 1 - 1) :
    (k * 2 ^ (s + 1) + 1).Prime := by
  let n := k * 2 ^ (s + 1) + 1
  change n.Prime
  change _ % n = n - 1 at hmod
  have hn : 1 < n := by
    have : 0 < k * 2 ^ (s + 1) := by positivity
    dsimp [n]
    omega
  by_contra hnprime
  let r := n.minFac
  have hrprime : r.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have hrdvd : r ∣ n := Nat.minFac_dvd n
  have hr : 2 < r := by
    have := hrprime.two_le
    by_contra! h
    have he : r = 2 := by omega
    rw [he] at hrdvd
    have hnodd : n = (k * 2 ^ s) * 2 + 1 := by
      dsimp [n]
      rw [pow_succ, Nat.mul_assoc]
    omega
  let : Fact r.Prime := ⟨hrprime⟩
  let : Fact (2 < r) := ⟨hr⟩
  let u := (a : ZMod r) ^ k
  have hcast : ((a ^ (k * 2 ^ s) : ℕ) : ZMod r) = ((n - 1 : ℕ) : ZMod r) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by rw [← hmod, Nat.mod_mod_of_dvd _ hrdvd])
  have hminus : ((n - 1 : ℕ) : ZMod r) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    rw [← (Nat.cast_one : ((1 : ℕ) : ZMod r) = 1), ← Nat.cast_add,
      Nat.sub_add_cancel (by omega : 1 ≤ n)]
    exact (ZMod.natCast_eq_zero_iff n r).mpr hrdvd
  have hhalf : u ^ (2 ^ s) = -1 := by
    simpa only [u, ← pow_mul, Nat.cast_pow] using hcast.trans hminus
  have hwhole : u ^ (2 ^ (s + 1)) = 1 := by
    rw [pow_succ 2 s, pow_mul, hhalf]
    simp
  have hne : u ^ (2 ^ s) ≠ 1 := hhalf.symm ▸ ZMod.neg_one_ne_one
  have hu : u ≠ 0 := by
    intro he
    rw [he, zero_pow (by positivity : (2 : ℕ) ^ (s + 1) ≠ 0)] at hwhole
    exact zero_ne_one hwhole
  obtain ⟨i, hi, horder⟩ :=
    (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hwhole)
  have his : i = s + 1 := by
    by_contra h
    apply hne
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [horder]
    exact Nat.pow_dvd_pow _ (by omega)
  have hdvd := ZMod.orderOf_dvd_card_sub_one hu
  rw [horder, his] at hdvd
  have hle : 2 ^ (s + 1) ≤ r - 1 := Nat.le_of_dvd (by omega) hdvd
  have hrle : 2 ^ (s + 1) + 1 ≤ r := by omega
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hnprime
  have hlt : n < (2 ^ (s + 1) + 1) ^ 2 := by
    have hpos : 0 < (2 : ℕ) ^ (s + 1) := by positivity
    have hmul := Nat.mul_lt_mul_of_pos_right hbound hpos
    dsimp only [n]
    nlinarith
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hrle 2).trans hsq)) hlt

private def base (factors : List (ℕ × ℕ)) : ℕ :=
  (factors.map fun r => power r.1 r.2).prod

private def divisorProduct (factors : List (ℕ × ℕ)) : ℕ :=
  (factors.map fun r => r.2 + 1).prod

private def checkFactors : List (ℕ × ℕ) → Bool
  | [] => true
  | (r, e) :: tail =>
    decide (r.Prime ∧ (power r e).Coprime (base tail)) && checkFactors tail

private theorem base_card {factors : List (ℕ × ℕ)} (h : checkFactors factors = true) :
    (base factors).divisors.card = divisorProduct factors := by
  induction factors with
  | nil => simp [base, divisorProduct]
  | cons head tail ih =>
    obtain ⟨r, e⟩ := head
    simp only [checkFactors, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hp, hcop⟩, htail⟩ := h
    change (power r e * base tail).divisors.card = (e + 1) * divisorProduct tail
    rw [hcop.card_divisors_mul, ih htail, power_spec, ← ArithmeticFunction.sigma_zero_apply,
      ArithmeticFunction.sigma_zero_apply_prime_pow hp]

/-- All composite cofactors here are below 396 and coprime to 6.
Try the possible prime divisors below 20, with the input as fallback. -/
private def least (n : ℕ) : ℕ :=
  ([5, 7, 11, 13, 17, 19].find? fun r => n % r == 0).getD n

/-- Reconstruct the base from the index. In the off-diagonal case m
has at most three prime factors with multiplicity. The base is on p
alone, on two primes, or on three distinct primes. The generic check
below verifies every factorization, so no completeness assumption
about this reconstruction enters the proof. -/
private def allocation (p m : ℕ) : List (ℕ × ℕ) :=
  let a := least m
  let b := m / a
  let r := least b
  let s := b / r
  if b = 1 ∨ r = p ∧ (s = 1 ∨ s = p) then [(p, m-1)]
  else if a ≠ p ∨ r = s then [(p, r-1), (r, m/r-1)]
  else if s = 1 ∨ r = p then [(p, b-1), ((if r = p then s else r), p-1)]
  else [(p, s-1), (r, r-1), (s, p-1)]

private structure Row where
  p : ℕ
  m : ℕ
  coefficient : ℕ
  shift : ℕ
  witness : ℕ

private def checkRow (row : Row) : Bool :=
  let n := row.p * row.m
  let fs := allocation row.p row.m
  let b := base fs
  let q := row.coefficient * power 2 (row.shift + 1) + 1
  let W := b * power q (row.p - 1)
  checkFactors fs &&
    decide (0 < row.p ∧ n ∣ b ∧ divisorProduct fs = row.m ∧ b.Coprime q ∧
      0 < row.coefficient ∧ row.coefficient < power 2 (row.shift + 1) ∧
      powMod q row.witness (row.coefficient * power 2 row.shift) = q - 1 ∧
      power 10 (n - 1) ≤ W ∧ W < power 10 n)

private theorem checked_candidate {row : Row} (h : checkRow row = true) :
    ∃ W, Candidate (row.p * row.m) W := by
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hf, hp, hd, hc, hcop, hk, hbound, hmod, hlo, hhi⟩ := h
  have hq : (row.coefficient * power 2 (row.shift + 1) + 1).Prime := by
    simp only [power_spec, powMod_spec] at hbound hmod ⊢
    exact prime_of_proth hk hbound hmod
  exact ⟨_, candidate_of_prime_power_window hp rfl hd ((base_card hf).trans hc) hq hcop
    (by simpa only [power_spec] using hlo) (by simpa only [power_spec] using hhi)⟩

/-- Each row records the index and a Proth certificate. The divisor data are derived. -/
private def small : List Row := [
  -- Diagonal indices.
  ⟨5, 5, 61, 11, 3⟩,
  ⟨7, 7, 455, 14, 3⟩,
  ⟨11, 11, 43421, 20, 3⟩,
  ⟨13, 13, 57339, 26, 5⟩,
  ⟨17, 17, 107025, 38, 7⟩,
  ⟨19, 19, 74809, 45, 3⟩,
  ⟨23, 23, 75441, 58, 11⟩,
  ⟨29, 29, 114159, 77, 5⟩,
  ⟨31, 31, 83481, 84, 5⟩,
  ⟨37, 37, 66935, 104, 3⟩,
  ⟨41, 41, 73513, 117, 3⟩,
  ⟨43, 43, 109473, 123, 11⟩,
  ⟨47, 47, 122615, 136, 3⟩,
  ⟨53, 53, 103391, 156, 3⟩,
  ⟨59, 59, 88545, 176, 7⟩,
  ⟨61, 61, 66901, 183, 3⟩,
  ⟨67, 67, 116159, 202, 3⟩,
  ⟨71, 71, 67689, 216, 7⟩,
  ⟨73, 73, 101625, 222, 7⟩,
  ⟨79, 79, 89751, 242, 7⟩,
  ⟨83, 83, 104181, 255, 5⟩,
  ⟨89, 89, 92641, 275, 3⟩,
  ⟨97, 97, 126979, 301, 3⟩,
  ⟨101, 101, 74493, 315, 7⟩,
  ⟨103, 103, 113719, 321, 3⟩,
  ⟨107, 107, 67615, 335, 3⟩,
  ⟨109, 109, 102463, 341, 3⟩,
  ⟨113, 113, 121137, 354, 5⟩,
  ⟨127, 127, 76297, 401, 3⟩,
  ⟨131, 131, 90329, 414, 3⟩,
  ⟨137, 137, 82371, 434, 7⟩,
  ⟨139, 139, 126815, 440, 3⟩,
  ⟨149, 149, 68885, 474, 3⟩,
  ⟨151, 151, 107403, 480, 5⟩,
  ⟨157, 157, 97491, 500, 5⟩,
  ⟨163, 163, 89601, 520, 5⟩,
  ⟨167, 167, 106797, 533, 7⟩,
  ⟨173, 173, 98083, 553, 3⟩,
  ⟨179, 179, 90805, 573, 3⟩,
  ⟨181, 181, 139713, 579, 13⟩,
  ⟨191, 191, 77433, 613, 5⟩,
  ⟨193, 193, 119661, 619, 5⟩,
  ⟨197, 197, 71397, 633, 13⟩,
  ⟨199, 199, 110415, 639, 13⟩
]

private def middle : List Row := [
  ⟨211, 211, 94497, 679, 5⟩,
  ⟨223, 223, 162647, 718, 3⟩,
  ⟨227, 227, 97643, 732, 3⟩,
  ⟨229, 229, 75697, 739, 3⟩,
  ⟨233, 233, 90891, 752, 5⟩,
  ⟨239, 239, 84249, 772, 7⟩,
  ⟨241, 241, 131099, 778, 3⟩,
  ⟨251, 251, 73295, 812, 3⟩,
  ⟨257, 257, 136575, 831, 11⟩,
  ⟨263, 263, 126807, 851, 5⟩,
  ⟨269, 269, 118101, 871, 5⟩,
  ⟨271, 271, 183169, 877, 3⟩,
  ⟨277, 277, 171655, 897, 3⟩,
  ⟨281, 281, 102811, 911, 3⟩,
  ⟨283, 283, 79821, 918, 23⟩,
  ⟨293, 293, 90283, 951, 3⟩,
  ⟨307, 307, 244281, 996, 5⟩,
  ⟨311, 311, 293289, 1009, 5⟩,
  ⟨313, 313, 114489, 1017, 5⟩,
  ⟨317, 317, 68773, 1031, 3⟩
]

private def large : List Row := [
  ⟨331, 331, 187301, 1076, 3⟩,
  ⟨337, 337, 87397, 1097, 3⟩,
  ⟨347, 347, 98877, 1130, 5⟩,
  ⟨349, 349, 77103, 1137, 5⟩,
  ⟨353, 353, 185439, 1149, 5⟩,
  ⟨359, 359, 173713, 1169, 3⟩,
  ⟨367, 367, 126929, 1196, 3⟩,
  ⟨373, 373, 238275, 1215, 7⟩,
  ⟨379, 379, 223291, 1235, 3⟩,
  ⟨383, 383, 134805, 1249, 13⟩,
  ⟨389, 389, 126627, 1269, 11⟩
]

private def off : List Row := [
  -- Off-diagonal indices.
  ⟨5, 25, 67799, 72, 3⟩,
  ⟨5, 35, 38001, 122, 7⟩,
  ⟨5, 49, 63329, 178, 3⟩,
  ⟨5, 55, 40149, 202, 5⟩,
  ⟨5, 65, 43731, 242, 7⟩,
  ⟨5, 85, 55377, 322, 5⟩,
  ⟨5, 95, 63477, 362, 5⟩,
  ⟨5, 115, 43527, 443, 5⟩,
  ⟨5, 121, 73605, 470, 13⟩,
  ⟨5, 125, 39105, 430, 7⟩,
  ⟨5, 145, 73417, 563, 3⟩,
  ⟨5, 155, 44285, 604, 3⟩,
  ⟨5, 169, 59775, 666, 7⟩,
  ⟨5, 175, 40501, 687, 3⟩,
  ⟨5, 185, 39735, 725, 11⟩,
  ⟨5, 205, 59737, 805, 3⟩,
  ⟨5, 215, 72963, 845, 5⟩,
  ⟨5, 235, 54885, 926, 7⟩,
  ⟨5, 245, 73571, 972, 3⟩,
  ⟨5, 265, 51343, 1047, 3⟩,
  ⟨5, 275, 40767, 1090, 5⟩,
  ⟨5, 289, 49213, 1157, 3⟩,
  ⟨5, 295, 48989, 1168, 3⟩,
  ⟨5, 305, 61611, 1208, 5⟩,
  ⟨5, 325, 59361, 1291, 5⟩,
  ⟨5, 335, 59787, 1329, 17⟩,
  ⟨5, 343, 39789, 1370, 5⟩,
  ⟨5, 355, 46487, 1410, 3⟩,
  ⟨5, 361, 52431, 1452, 5⟩,
  ⟨5, 365, 58857, 1450, 5⟩,
  ⟨5, 385, 43083, 1568, 5⟩,
  ⟨5, 395, 58353, 1571, 19⟩,
  ⟨7, 49, 61101, 150, 17⟩,
  ⟨7, 77, 54339, 273, 5⟩,
  ⟨7, 91, 57557, 326, 3⟩,
  ⟨7, 119, 68861, 432, 3⟩,
  ⟨7, 121, 63463, 441, 3⟩,
  ⟨7, 133, 77575, 485, 3⟩,
  ⟨7, 161, 50133, 592, 5⟩,
  ⟨7, 169, 87441, 624, 5⟩,
  ⟨7, 203, 77011, 751, 3⟩,
  ⟨7, 217, 46207, 805, 3⟩,
  ⟨7, 259, 73919, 964, 3⟩,
  ⟨7, 287, 52981, 1071, 3⟩,
  ⟨7, 289, 70823, 1084, 3⟩,
  ⟨7, 301, 62763, 1124, 5⟩,
  ⟨7, 329, 88935, 1230, 17⟩,
  ⟨7, 343, 55941, 1152, 5⟩,
  ⟨7, 361, 85605, 1360, 11⟩,
  ⟨7, 371, 78161, 1390, 3⟩,
  ⟨11, 121, 81117, 383, 5⟩,
  ⟨11, 143, 83917, 497, 3⟩,
  ⟨11, 169, 101317, 591, 3⟩,
  ⟨11, 187, 84555, 656, 7⟩,
  ⟨11, 209, 61491, 736, 5⟩,
  ⟨11, 253, 67143, 895, 17⟩,
  ⟨11, 289, 102285, 1026, 7⟩,
  ⟨11, 319, 57005, 1134, 3⟩,
  ⟨11, 341, 86269, 1213, 3⟩,
  ⟨11, 361, 62919, 1288, 7⟩,
  ⟨13, 169, 70791, 539, 5⟩,
  ⟨13, 221, 67497, 769, 7⟩,
  ⟨13, 247, 57879, 862, 5⟩,
  ⟨13, 289, 86405, 1012, 3⟩,
  ⟨13, 299, 91377, 1047, 5⟩,
  ⟨13, 361, 63531, 1270, 11⟩,
  ⟨13, 377, 63971, 1326, 3⟩,
  ⟨17, 289, 79539, 929, 5⟩,
  ⟨17, 323, 65447, 1114, 3⟩,
  ⟨17, 361, 98557, 1247, 3⟩,
  ⟨17, 391, 106755, 1352, 7⟩,
  ⟨19, 361, 108271, 1163, 3⟩
]

private def rows := small ++ middle ++ large ++ off

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem rows_checked : rows.all checkRow = true := by
  simp only [rows, List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  all_goals as_aux_lemma => rfl

private def covered (p m : ℕ) : Bool :=
  rows.any fun row => decide (row.p = p ∧ row.m = m)

private theorem covered_candidate {p m : ℕ} (h : covered p m = true) :
    ∃ W, Candidate (p * m) W := by
  obtain ⟨row, hrow, hmatch⟩ := List.any_eq_true.mp h
  obtain ⟨hp, hm⟩ := of_decide_eq_true hmatch
  simpa only [hp, hm] using checked_candidate (List.all_eq_true.mp rows_checked row hrow)

/-- If `0 < m` and `m < 396`, every square divisor `r * r` has `r < 20`. -/
private def admissible (p m : ℕ) : Bool :=
  decide (5 ≤ p ∧ p ≤ m ∧ p.Prime) &&
    ((List.range p).all (fun d => decide (2 ≤ d → ¬ d ∣ m)) &&
      (decide (p ∣ m) || (List.range 20).any (fun r => decide (2 ≤ r ∧ r * r ∣ m))))

private theorem admissible_of_conditions {p m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hpm : p ≤ m) (hm : m < 396) (hmin : p ≤ m.minFac)
    (hrepeated : p ∣ m ∨ ¬ Squarefree m) : admissible p m = true := by
  simp only [admissible, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.any_eq_true,
    decide_eq_true_eq]
  refine ⟨⟨hp5, hpm, hp⟩, ?_, ?_⟩
  · intro d hd hd2 hdiv
    exact (not_lt_of_ge (hmin.trans (Nat.minFac_le_of_dvd hd2 hdiv))) (List.mem_range.mp hd)
  · rcases hrepeated with hd | hs
    · exact Or.inl hd
    · right
      rw [Nat.squarefree_iff_prime_squarefree] at hs
      push Not at hs
      obtain ⟨r, hr, hdiv⟩ := hs
      have hr20 : r < 20 := by
        by_contra! h
        have hle : r * r ≤ m := Nat.le_of_dvd (by omega) hdiv
        have h400 : 400 ≤ r * r := Nat.mul_le_mul h h
        omega
      exact ⟨r, List.mem_range.mpr hr20, hr.two_le, hdiv⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem diagonal_coverage :
    ((List.range 396).all fun p => !decide (5 ≤ p ∧ p.Prime) || covered p p) = true := by
  rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem small_coverage :
    ((List.range 20).all fun p =>
      (List.range 396).all fun m => !admissible p m || covered p m) = true := by
  rfl

private theorem finite_candidate {p m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hpm : p ≤ m)
    (hm : m < 396) (hleast : ∀ q ∈ (p * m).primeFactors, p ≤ q)
    (hns : ¬ Squarefree (p * m)) : ∃ W, Candidate (p * m) W := by
  apply covered_candidate
  by_cases he : p = m
  · subst m
    have hc := List.all_eq_true.mp diagonal_coverage p (List.mem_range.mpr hm)
    simpa [hp5, hp] using hc
  have hmin : p ≤ m.minFac :=
    hleast _ (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega),
      dvd_mul_of_dvd_right (Nat.minFac_dvd m) p, Nat.mul_ne_zero hp.ne_zero (by omega)⟩)
  have hrepeated : p ∣ m ∨ ¬ Squarefree m := by
    by_cases hd : p ∣ m
    · exact Or.inl hd
    · exact Or.inr fun hs =>
        hns ((Nat.squarefree_mul (hp.coprime_iff_not_dvd.mpr hd)).mpr ⟨hp.prime.squarefree, hs⟩)
  -- Off the diagonal, m is composite, so p² ≤ m.
  have hp20 : p < 20 := by
    have hnprime : ¬ m.Prime := by
      intro hmprime
      rcases hrepeated with hd | hs
      · exact he ((Nat.prime_dvd_prime_iff_eq hp hmprime).mp hd)
      · exact hs hmprime.prime.squarefree
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < m) hnprime
    by_contra! h
    have h400 : 400 ≤ m.minFac ^ 2 := Nat.pow_le_pow_left (h.trans hmin) 2
    omega
  have hc := List.all_eq_true.mp (List.all_eq_true.mp small_coverage p (List.mem_range.mpr hp20))
    m (List.mem_range.mpr hm)
  simpa [admissible_of_conditions hp hp5 hpm hm hmin hrepeated] using hc

end A182749Finite

theorem OMA.solution : OMA.R_oeis_a182749_R3.H2 := by
  intro p m hp hp5 hpm hm hleast hns
  exact A182749Finite.finite_candidate hp hp5 hpm hm hleast hns
