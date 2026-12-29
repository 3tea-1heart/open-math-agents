import OMAStatements.S_oeis_a263427

/-! Segmented sieve adapted from OMA.A237598Certificate, proofs/oeis-a237598.lean. -/
-- Same certified interval counts as in PR #269685. The adjacent endpoints
-- are inferred at each join, preserving the original binary addition tree.
-- The current proof on main is also credited to @l0rinc.
namespace A263Sieve

-- A bit is set when the corresponding integer is not prime.
def period (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | l + 1 =>
    let m := period p l
    m ||| (m <<< (p * 2 ^ l))

lemma period_spec (p : ℕ) (hp : 0 < p) (l i : ℕ) :
    (period p l).testBit i = true ↔ i < p * 2 ^ l ∧ p ∣ i := by
  induction l generalizing i with
  | zero =>
    simp only [period, pow_zero, mul_one, Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro rfl
      exact ⟨hp, Nat.dvd_zero p⟩
    · rintro ⟨hi, hd⟩
      by_contra hn
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
      omega
  | succ l ih =>
    simp only [period, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih, pow_succ, ← Nat.mul_assoc]
    have hd : p ∣ p * 2 ^ l := Nat.dvd_mul_right p _
    constructor
    · rintro (⟨hi, hv⟩ | ⟨hg, hi, hv⟩)
      · exact ⟨by omega, hv⟩
      · refine ⟨by omega, ?_⟩
        have hh := Nat.dvd_add hd hv
        have he : p * 2 ^ l + (i - p * 2 ^ l) = i := by omega
        rw [he] at hh
        exact hh
    · rintro ⟨hi, hv⟩
      by_cases hh : i < p * 2 ^ l
      · exact Or.inl ⟨hh, hv⟩
      · exact Or.inr ⟨by omega, by omega, Nat.dvd_sub hv hd⟩

def fuel (p : ℕ) : ℕ := 19 - p.log2

set_option maxRecDepth 10000 in
def ps : List ℕ := eval% ((List.range 8375).filter (fun p => decide p.Prime))

set_option maxRecDepth 10000 in
lemma ps_bounds : ∀ p ∈ ps, 2 ≤ p ∧ p < 8375 := by decide +kernel

lemma ps_good (p : ℕ) (h : p ∈ ps) : 2 ≤ p ∧ 262144 + p ≤ p * 2 ^ fuel p := by
  obtain ⟨hp, hb⟩ := ps_bounds p h
  have pn : p ≠ 0 := by omega
  have hh : p.log2 < 14 := (Nat.log2_lt pn).mpr (by omega)
  have he : p.log2 + fuel p = 19 := by unfold fuel; omega
  have hl := Nat.mul_le_mul_right (2^fuel p) (Nat.log2_self_le pn)
  rw [← pow_add, he] at hl
  exact ⟨hp, by omega⟩

def maskOf : List ℕ → ℕ
  | [] => 0
  | p :: rest => (1 <<< p) ||| maskOf rest

lemma maskOf_spec (l : List ℕ) (q : ℕ) : (maskOf l).testBit q = true ↔ q ∈ l := by
  induction l with
  | nil => simp [maskOf]
  | cons p rest ih =>
    rw [maskOf, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons, Nat.one_shiftLeft,
      Nat.testBit_two_pow, decide_eq_true_eq]
    exact or_congr eq_comm Iff.rfl

set_option maxRecDepth 10000 in
def primeMask : ℕ := eval% maskOf ps

set_option maxRecDepth 10000 in
lemma mask_eq : maskOf ps = primeMask := by decide +kernel

/-- A seven-bit divisor field for each composite in the base sieve. -/
def factors : ℕ := eval% ((List.range 8375).foldr
  (fun i z => 128*z + (if i.Prime then 0 else i.minFac)) 0)

def covered (q : ℕ) : Bool :=
  let d := (factors >>> (7*q)) % 128
  (q < 2) || primeMask.testBit q || (decide (2 ≤ d) && decide (d < q) && (q%d == 0))

def allCovered : ℕ → Bool
  | 0 => true
  | n+1 => covered n && allCovered n

lemma allCovered_spec (n q : ℕ) (hq : q < n) (h : allCovered n = true) : covered q = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [allCovered, Bool.and_eq_true] at h
    obtain hlt | rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hq)
    · exact ih hlt h.2
    · exact h.1

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma complete_mask : allCovered 8375 = true := by decide +kernel

lemma ps_complete (p : ℕ) (hp : p.Prime) (hb : p < 8375) : p ∈ ps := by
  have h := allCovered_spec 8375 p hb complete_mask
  simp only [covered, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with (hlt | hm) | ⟨⟨hd, hlt⟩, hv⟩
  · have := hp.two_le
    omega
  · exact (maskOf_spec ps p).mp (mask_eq ▸ hm)
  · have heq := (Nat.dvd_prime_two_le hp hd).mp (Nat.dvd_of_mod_eq_zero hv)
    omega

-- In an interval beginning at a, mark multiples of p other than p itself.
def mark (a w p : ℕ) : ℕ :=
  ((period p (fuel p) >>> (a % p)) % 2 ^ w) &&& ((2 ^ w - 1) <<< (2 * p - a))

lemma mark_spec (a w p i : ℕ) (hp : 0 < p)
    (hf : w + p ≤ p * 2 ^ fuel p) (hi : i < w) :
    (mark a w p).testBit i = true ↔ p ∣ a + i ∧ 2 * p ≤ a + i := by
  unfold mark
  simp only [Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true,
    decide_eq_true_eq, period_spec p hp]
  have hrem : a % p < p := Nat.mod_lt _ hp
  have hrange : a % p + i < p * 2 ^ fuel p := by omega
  have hrewrite : a + i = p * (a / p) + (a % p + i) := by
    have h := Nat.mod_add_div a p
    omega
  have hdiv : p ∣ a % p + i ↔ p ∣ a + i := by
    rw [hrewrite]
    have hm : p ∣ p * (a / p) := Nat.dvd_mul_right p _
    constructor
    · exact Nat.dvd_add hm
    · intro hd
      have hh := Nat.dvd_sub hd hm
      have he : p * (a / p) + (a % p + i) - p * (a / p) = a % p + i := by omega
      rw [he] at hh
      exact hh
  constructor
  · rintro ⟨⟨_, _, hd⟩, hg, _⟩
    exact ⟨hdiv.mp hd, by omega⟩
  · rintro ⟨hd, hg⟩
    exact ⟨⟨hi, hrange, hdiv.mpr hd⟩, by omega, by omega⟩

def combine (a w : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: rest => mark a w p ||| combine a w rest

lemma combine_spec (a w i : ℕ) (l : List ℕ)
    (h : ∀ p ∈ l, 2 ≤ p ∧ w + p ≤ p * 2 ^ fuel p) (hi : i < w) :
    (combine a w l).testBit i = true ↔ ∃ p ∈ l, p ∣ a + i ∧ 2 * p ≤ a + i := by
  induction l with
  | nil => simp [combine]
  | cons p rest ih =>
    have hp := h p (by simp)
    have hr : ∀ q ∈ rest, 2 ≤ q ∧ w + q ≤ q * 2 ^ fuel q := by
      intro q hq
      exact h q (List.mem_cons_of_mem p hq)
    rw [combine, Nat.testBit_or, Bool.or_eq_true,
      mark_spec a w p i (by omega) hp.2 hi, ih hr]
    constructor
    · rintro (⟨hd, hb⟩ | ⟨q, hq, hd, hb⟩)
      · exact ⟨p, by simp, hd, hb⟩
      · exact ⟨q, List.mem_cons_of_mem p hq, hd, hb⟩
    · rintro ⟨q, hq, hd, hb⟩
      rcases List.mem_cons.mp hq with hqp | hqr
      · subst q
        exact Or.inl ⟨hd, hb⟩
      · exact Or.inr ⟨q, hqr, hd, hb⟩

def sieve (a w : ℕ) : ℕ := (if a = 1 then 1 else 0) ||| combine a w ps

lemma sieve_spec (a w i : ℕ) (ha : 1 ≤ a) (hw : w ≤ 262144)
    (hi : i < w) (hmax : a + i ≤ 70117700) :
    (sieve a w).testBit i = false ↔ (a + i).Prime := by
  have hps : ∀ p ∈ ps, 2 ≤ p ∧ w + p ≤ p * 2 ^ fuel p := by
    intro p hp
    have hh := ps_good p hp
    exact ⟨hh.1, by omega⟩
  have hone : (if a = 1 then 1 else 0 : ℕ).testBit i = true ↔ a + i = 1 := by
    by_cases h : a = 1
    · simp only [if_pos h, Nat.testBit_one_eq_true_iff_self_eq_zero]
      omega
    · simp only [if_neg h, Nat.zero_testBit, Bool.false_eq_true, false_iff]
      omega
  have hs : (sieve a w).testBit i = true ↔ ¬ (a + i).Prime := by
    unfold sieve
    rw [Nat.testBit_or, Bool.or_eq_true, hone, combine_spec a w i ps hps hi]
    constructor
    · rintro (hh | ⟨p, hp, hd, hb⟩)
      · rw [hh]
        exact Nat.not_prime_one
      · intro hn
        have he := (Nat.dvd_prime_two_le hn (ps_good p hp).1).mp hd
        have hp2 := (ps_good p hp).1
        omega
    · intro hn
      by_cases hh : a + i = 1
      · exact Or.inl hh
      · have hpos : 0 < a + i := by omega
        let p := (a + i).minFac
        have hp : p.Prime := Nat.minFac_prime hh
        have hsq : p * p ≤ a + i := by
          simpa only [p, pow_two] using Nat.minFac_sq_le_self hpos hn
        have hb : p < 8375 := by
          by_contra! hc
          have hm : 8375 * 8375 ≤ p * p := Nat.mul_le_mul hc hc
          omega
        have hmem := ps_complete p hp hb
        have hd : p ∣ a + i := Nat.minFac_dvd _
        have htwo : 2 * p ≤ a + i := le_trans (Nat.mul_le_mul_right p hp.two_le) hsq
        exact Or.inr ⟨p, hmem, hd, htwo⟩
  constructor
  · intro hb
    by_contra hn
    have ht := hs.mpr hn
    simp [hb] at ht
  · intro hp
    cases hb : (sieve a w).testBit i with
    | false => rfl
    | true => exact False.elim ((hs.mp hb) hp)

end A263Sieve

namespace A263Sieve

lemma digit_sum_mod {b : ℕ} (hb : 2 < b) (n v : ℕ) (hv : v < b^n) :
    v ≡ (∑ i ∈ Finset.range n, v/b^i%b) [MOD b - 1] := by
  have hb' : b ≡ 1 [MOD b - 1] := by
    have he : b = (b - 1)+1 := by omega
    change b%(b - 1)=1%(b - 1)
    nth_rw 1 [he]
    rw [Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_mod]
  induction n generalizing v with
  | zero =>
    have hv0 : v=0 := by simpa using hv
    simp [hv0,Nat.ModEq]
  | succ n ih =>
    have hq : v/b < b^n := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [pow_succ] using hv)
    have h := (Nat.ModEq.refl (v%b)).add (hb'.mul (ih (v/b) hq))
    simpa only [Nat.mod_add_div,Nat.one_mul,Finset.sum_range_succ',pow_zero,Nat.div_one,
      pow_succ',←Nat.div_div_eq_div_mul,Nat.add_comm] using h

lemma flag_residue {b n v : ℕ} (hb : 2 < b) (hn : n < b - 1) (hv : v < b^n)
    (flag : ℕ → Prop) [DecidablePred flag]
    (hd : ∀ i < n, v/b^i%b = if flag i then 1 else 0) :
    v%(b - 1) = ((Finset.range n).filter flag).card := by
  have h := digit_sum_mod hb n v hv
  change v%(b - 1) = _%(b - 1) at h
  have eq : (∑ i ∈ Finset.range n, v/b^i%b) = ((Finset.range n).filter flag).card := by
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun i hi => hd i (Finset.mem_range.mp hi)
  have hh : ((Finset.range n).filter flag).card < b - 1 :=
    (Finset.card_filter_le _ _).trans_lt (by simpa using hn)
  rwa [eq,Nat.mod_eq_of_lt hh] at h

def column (m k j : ℕ) : ℕ :=
  let u := period 32 k
  u ^^^ ((m >>> j) &&& u)

lemma column_bit (m k j t : ℕ) : (column m k j).testBit t = true ↔
    t < 32 * 2^k ∧ 32 ∣ t ∧ m.testBit (j+t) = false := by
  have hp := period_spec 32 (by decide) k t
  simp only [column, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight]
  cases h : (period 32 k).testBit t <;> cases b : m.testBit (j+t) <;> simp_all

lemma column_spec (m k j : ℕ) (hk : k ≤ 13) :
    column m k j % (2^32-1) =
      ((Finset.range (2^k)).filter (fun i => m.testBit (32*i+j) = false)).card := by
  have hk' : 2^k ≤ 8192 := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  apply flag_residue (by decide : 2 < 2^32) (by omega)
  · rw [← pow_mul]
    apply Nat.lt_pow_two_of_testBit
    intro t ht
    cases h : (column m k j).testBit t
    · rfl
    · exact False.elim ((Nat.not_lt_of_ge ht) ((column_bit _ _ _ _).mp h).1)
  · intro i hi
    apply Nat.eq_of_testBit_eq
    intro t
    rw [← pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight]
    by_cases hz : t = 0
    · subst t
      simp only [Nat.add_zero, Nat.zero_lt_succ, decide_true, Bool.true_and]
      have h := column_bit m k j (32*i)
      have hr : 32*i < 32*2^k := by omega
      have hd : 32 ∣ 32*i := dvd_mul_right .. 
      rw [Nat.add_comm j] at h
      cases hb : m.testBit (32*i+j) <;> simp_all
    · have hnot : ¬ (t < 32 ∧ (column m k j).testBit (32*i+t) = true) := by
        rintro ⟨hb, hp⟩
        have hd := ((column_bit _ _ _ _).mp hp).2.1
        omega
      have hh : (decide (t < 32) && (column m k j).testBit (32*i+t)) = false := by
        cases hh : (decide (t < 32) && (column m k j).testBit (32*i+t)) <;> simp_all
      rw [hh]
      have h1 : (1:ℕ).testBit t = false := by
        cases hh : (1:ℕ).testBit t
        · rfl
        · exact False.elim (hz (Nat.testBit_one_eq_true_iff_self_eq_zero.mp hh))
      split <;> simp [h1]

def wide (m k : ℕ) : ℕ := ∑ j ∈ Finset.range 32, column m k j % (2^32-1)

lemma sum_columns (m n : Nat) :
    (∑ j ∈ Finset.range 32,
      ((Finset.range n).filter (fun i => m.testBit (32*i+j) = false)).card) =
      Nat.count (fun t => m.testBit t = false) (32*n) := by
  rw [Nat.count_eq_card_filter_range, Finset.card_filter]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rw [show 32 * (n + 1) = 32*n + 32 by omega, Finset.sum_range_add]
    rw [← ih]


lemma wide_spec (m k : ℕ) (hk : k ≤ 13) :
    wide m k = Nat.count (fun t => m.testBit t = false) (32*2^k) := by
  unfold wide
  simp_rw [column_spec m k _ hk]
  exact sum_columns m (2^k)

end A263Sieve

/-! Byte-wise mask counting adapted from OMA.A237598Certificate in proofs/oeis-a237598.lean. -/
namespace PrimeMask263427

lemma count_congr_local (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (n : ℕ) (h : ∀ i < n, P i ↔ Q i) : Nat.count P n = Nat.count Q n := by
  apply le_antisymm
  · exact Nat.count_mono_left (fun i hi => (h i hi).mp)
  · exact Nat.count_mono_left (fun i hi => (h i hi).mpr)

lemma count_shift (m a b : ℕ) :
    Nat.count (fun i => m.testBit i = false) (a + b) =
      Nat.count (fun i => m.testBit i = false) a +
        Nat.count (fun i => (m >>> a).testBit i = false) b := by
  rw [Nat.count_add]
  simp only [Nat.testBit_shiftRight]

def byteZeros (x : ℕ) : ℕ := (0x112122312232334122323342334344512232334233434452334344534454556122323342334344523343445344545562334344534454556344545564556566712232334233434452334344534454556233434453445455634454556455656672334344534454556344545564556566734454556455656674556566756676778 >>> (4 * x)) % 16

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma byteZeros_check : ∀ x ∈ List.range 256,
    byteZeros x = Nat.count (fun i => x.testBit i = false) 8 := by
  decide +kernel

lemma byteZeros_spec (x : ℕ) (hx : x < 256) :
    byteZeros x = Nat.count (fun i => x.testBit i = false) 8 :=
  byteZeros_check x (List.mem_range.mpr hx)

lemma count_byte_mod (m : ℕ) :
    Nat.count (fun i => (m % 256).testBit i = false) 8 =
      Nat.count (fun i => m.testBit i = false) 8 := by
  apply count_congr_local
  intro i hi
  rw [show (256 : ℕ) = 2 ^ 8 by decide, Nat.testBit_mod_two_pow]
  simp [hi]

def zeroBytes : ℕ → ℕ → ℕ
  | _, 0 => 0
  | m, b + 1 => byteZeros (m % 256) + zeroBytes (m >>> 8) b

lemma zeroBytes_spec (m b : ℕ) :
    zeroBytes m b = Nat.count (fun i => m.testBit i = false) (8 * b) := by
  induction b generalizing m with
  | zero => simp [zeroBytes]
  | succ b ih =>
    rw [zeroBytes, byteZeros_spec _ (Nat.mod_lt _ (by decide : 0 < 256)), count_byte_mod, ih]
    rw [show 8 * (b + 1) = 8 + 8 * b by omega, count_shift]

def zeroCount (m w : ℕ) : ℕ := zeroBytes m (w / 8) +
  Nat.count (fun i => (m >>> (8 * (w / 8))).testBit i = false) (w % 8)

lemma zeroCount_spec (m w : ℕ) :
    zeroCount m w = Nat.count (fun i => m.testBit i = false) w := by
  rw [zeroCount, zeroBytes_spec, ← count_shift]
  have he : 8 * (w / 8) + w % 8 = w := by omega
  rw [he]

/-- Divide-and-conquer zero count on blocks of `8 * 2^k` bits. -/
def fastZeros (m : ℕ) : ℕ → ℕ
  | 0 => byteZeros (m % 256)
  | k + 1 =>
    let w := 8 * 2^k
    fastZeros (m % 2^w) k + fastZeros (m >>> w) k

lemma fastZeros_spec (m k : ℕ) :
    fastZeros m k = Nat.count (fun i => m.testBit i = false) (8 * 2^k) := by
  induction k generalizing m with
  | zero =>
    simp only [fastZeros, pow_zero, mul_one]
    rw [byteZeros_spec _ (Nat.mod_lt _ (by decide : 0 < 256)), count_byte_mod]
  | succ k ih =>
    simp only [fastZeros, ih]
    have he : 8 * 2^(k+1) = 8*2^k + 8*2^k := by rw [pow_succ]; ring
    rw [he, count_shift]
    congr 1
    apply count_congr_local
    intro i hi
    rw [Nat.testBit_mod_two_pow]
    simp [hi]

lemma primeCounting'_of_zeroCount (mask n c : ℕ)
    (hmask : ∀ i < n, mask.testBit i = false ↔ i.Prime)
    (hc : zeroCount mask n = c) : Nat.primeCounting' n = c := by
  rw [zeroCount_spec] at hc
  change Nat.count Nat.Prime n = c
  rw [← hc]
  exact (count_congr_local _ _ n hmask).symm

lemma primeCounting_of_zeroCount (mask n c : ℕ)
    (hmask : ∀ i < n + 1, mask.testBit i = false ↔ i.Prime)
    (hc : zeroCount mask (n + 1) = c) : Nat.primeCounting n = c :=
  primeCounting'_of_zeroCount mask (n + 1) c hmask hc

lemma primeCount_interval (mask base width c : ℕ)
    (hmask : ∀ i < width, mask.testBit i = false ↔ (base + i).Prime)
    (hc : zeroCount mask width = c) :
    Nat.count Nat.Prime (base + width) = Nat.count Nat.Prime base + c := by
  rw [Nat.count_add, ← hc, zeroCount_spec]
  congr 1
  exact (count_congr_local _ _ width hmask).symm

end PrimeMask263427

namespace A263Sieve
open PrimeMask263427

def score (a d : ℕ) : ℕ :=
  let m := sieve a (2^d)
  if d < 5 then zeroCount m (2^d) else wide m (d-5)

lemma score_eq (a d : ℕ) (hd : d ≤ 18) : score a d = zeroCount (sieve a (2^d)) (2^d) := by
  unfold score
  split
  · rfl
  · rename_i h
    rw [wide_spec _ _ (by omega), zeroCount_spec]
    have he : 5 + (d - 5) = d := by omega
    rw [show (32:ℕ) = 2^5 by decide, ← pow_add, he]

def span : List ℕ → ℕ
  | [] => 0
  | d :: ds => 2^d + span ds

def scores (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => score a d + scores (a+2^d) ds

lemma scores_eq (ds : List ℕ) (a : ℕ) (ha : 1 ≤ a)
    (hmax : a + span ds ≤ 70117700) (he : ∀ d ∈ ds, d ≤ 18) :
    Nat.count Nat.Prime (a + span ds) = Nat.count Nat.Prime a + scores a ds := by
  induction ds generalizing a with
  | nil => simp [span, scores]
  | cons d ds ih =>
    have hd := he d (List.mem_cons_self ..)
    have hw : 2^d ≤ 262144 := Nat.pow_le_pow_right (by decide : 0 < 2) hd
    change a + (2^d + span ds) ≤ _ at hmax
    have hs := primeCount_interval (sieve a (2^d)) a (2^d) (score a d)
      (fun i hi => sieve_spec a (2^d) i ha hw hi (by omega)) (score_eq a d hd).symm
    rw [span, scores, ← Nat.add_assoc, ih (a+2^d) (ha.trans (Nat.le_add_right _ _)) (by omega)
      (fun e he' => he e (List.mem_cons_of_mem _ he')), hs, Nat.add_assoc]

structure Interval (a b c : ℕ) : Prop where
  count_eq : Nat.count Nat.Prime b = Nat.count Nat.Prime a + c

lemma certify (a b c : ℕ) (ds : List ℕ) (ha : 1 ≤ a) (hb : b = a + span ds)
    (hmax : b ≤ 70117700) (he : ∀ d ∈ ds, d ≤ 18) (hc : scores a ds = c) : Interval a b c := by
  subst b
  exact ⟨(scores_eq ds a ha hmax he).trans (congrArg (Nat.count Nat.Prime a + ·) hc)⟩

lemma join {a b c d e : ℕ} (h₁ : Interval a b c) (h₂ : Interval b d e) :
    Interval a d (c+e) :=
  ⟨h₂.count_eq.trans ((congrArg (· + e) h₁.count_eq).trans (Nat.add_assoc _ _ _))⟩

end A263Sieve

namespace A263Final
open OMA.S_oeis_a263427

/-- The arithmetic counterexample, conditional only on the two exclusive prime counts. -/
lemma disproof_of_counts
    (h1 : Nat.count Nat.Prime 70116679 = 4124502)
    (h2 : Nat.count Nat.Prime 70117699 = 4124562) :
    ¬ (type_of% @OMA.S_oeis_a263427.main) := by
  have ha : Nat.Prime 70116679 := by norm_num
  have hb : Nat.Prime 70117699 := by norm_num
  have hp : Nat.Prime 4124503 := by norm_num
  have hq : Nat.Prime 4124563 := by norm_num
  have hn1 : nthPrime 4124503 = 70116679 := by
    unfold nthPrime
    simpa [h1] using Nat.nth_count ha
  have hn2 : nthPrime 4124563 = 70117699 := by
    unfold nthPrime
    simpa [h2] using Nat.nth_count hb
  have heq : r 8 4124503 = r 8 4124563 := by
    unfold r
    rw [hn1, hn2]
    norm_num
  intro h
  have := h 8 (by decide) 4124503 4124563 hp hq heq
  omega

end A263Final

namespace A263Sieve

lemma block (a b c d : ℕ) (ha : 1 ≤ a := by decide) (hb : b = a + 2^d := by decide)
    (hmax : b ≤ 70117700 := by decide) (he : d ≤ 18 := by decide)
    (hc : score a d = c := by decide +kernel) : Interval a b c := by
  apply certify a b c [d] ha (by simpa [span] using hb) hmax
    (by simpa using he)
  simpa [scores] using hc

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma counts : Nat.count Nat.Prime 70116679 = 4124502 ∧
    Nat.count Nat.Prime 70117699 = 4124562 := by
  have start : Nat.count Nat.Prime 1 = 0 := by decide
  have h : Interval 1 70116679 4124502 := (join (join (join (join (join (join (join (join (block 1 262145 23000 18) (block 262145 524289 20390 18)) (join (block 524289 786433 19556 18) (block 786433 1048577 19079 18))) (join (join (block 1048577 1310721 18761 18) (block 1310721 1572865 18482 18)) (join (block 1572865 1835009 18256 18) (block 1835009 2097153 18087 18)))) (join (join (join (block 2097153 2359297 17903 18) (block 2359297 2621441 17794 18)) (join (block 2621441 2883585 17706 18) (block 2883585 3145729 17535 18))) (join (join (block 3145729 3407873 17520 18) (block 3407873 3670017 17309 18)) (join (block 3670017 3932161 17359 18) (join (block 3932161 4194305 17210 18) (block 4194305 4456449 17138 18)))))) (join (join (join (join (block 4456449 4718593 17092 18) (block 4718593 4980737 17082 18)) (join (block 4980737 5242881 16936 18) (block 5242881 5505025 16918 18))) (join (join (block 5505025 5767169 16793 18) (block 5767169 6029313 16865 18)) (join (block 6029313 6291457 16731 18) (block 6291457 6553601 16680 18)))) (join (join (join (block 6553601 6815745 16699 18) (block 6815745 7077889 16734 18)) (join (block 7077889 7340033 16562 18) (block 7340033 7602177 16528 18))) (join (join (block 7602177 7864321 16547 18) (block 7864321 8126465 16460 18)) (join (block 8126465 8388609 16451 18) (join (block 8388609 8650753 16456 18) (block 8650753 8912897 16397 18))))))) (join (join (join (join (join (block 8912897 9175041 16318 18) (block 9175041 9437185 16352 18)) (join (block 9437185 9699329 16319 18) (block 9699329 9961473 16221 18))) (join (join (block 9961473 10223617 16200 18) (block 10223617 10485761 16290 18)) (join (block 10485761 10747905 16260 18) (block 10747905 11010049 16152 18)))) (join (join (join (block 11010049 11272193 16159 18) (block 11272193 11534337 16114 18)) (join (block 11534337 11796481 16148 18) (block 11796481 12058625 16103 18))) (join (join (block 12058625 12320769 16086 18) (block 12320769 12582913 16011 18)) (join (block 12582913 12845057 16096 18) (join (block 12845057 13107201 15887 18) (block 13107201 13369345 16003 18)))))) (join (join (join (join (block 13369345 13631489 15907 18) (block 13631489 13893633 16006 18)) (join (block 13893633 14155777 15904 18) (block 14155777 14417921 15960 18))) (join (join (block 14417921 14680065 15839 18) (block 14680065 14942209 15879 18)) (join (block 14942209 15204353 15799 18) (join (block 15204353 15466497 15811 18) (block 15466497 15728641 15893 18))))) (join (join (join (block 15728641 15990785 15834 18) (block 15990785 16252929 15757 18)) (join (block 16252929 16515073 15777 18) (block 16515073 16777217 15770 18))) (join (join (block 16777217 17039361 15834 18) (block 17039361 17301505 15671 18)) (join (block 17301505 17563649 15833 18) (join (block 17563649 17825793 15670 18) (block 17825793 18087937 15653 18)))))))) (join (join (join (join (join (join (block 18087937 18350081 15735 18) (block 18350081 18612225 15617 18)) (join (block 18612225 18874369 15685 18) (block 18874369 19136513 15604 18))) (join (join (block 19136513 19398657 15625 18) (block 19398657 19660801 15545 18)) (join (block 19660801 19922945 15668 18) (block 19922945 20185089 15640 18)))) (join (join (join (block 20185089 20447233 15455 18) (block 20447233 20709377 15640 18)) (join (block 20709377 20971521 15484 18) (block 20971521 21233665 15526 18))) (join (join (block 21233665 21495809 15626 18) (block 21495809 21757953 15491 18)) (join (block 21757953 22020097 15566 18) (join (block 22020097 22282241 15400 18) (block 22282241 22544385 15445 18)))))) (join (join (join (join (block 22544385 22806529 15501 18) (block 22806529 23068673 15528 18)) (join (block 23068673 23330817 15459 18) (block 23330817 23592961 15401 18))) (join (join (block 23592961 23855105 15378 18) (block 23855105 24117249 15471 18)) (join (block 24117249 24379393 15475 18) (block 24379393 24641537 15381 18)))) (join (join (join (block 24641537 24903681 15426 18) (block 24903681 25165825 15357 18)) (join (block 25165825 25427969 15262 18) (block 25427969 25690113 15387 18))) (join (join (block 25690113 25952257 15411 18) (block 25952257 26214401 15333 18)) (join (block 26214401 26476545 15368 18) (join (block 26476545 26738689 15354 18) (block 26738689 27000833 15339 18))))))) (join (join (join (join (join (block 27000833 27262977 15301 18) (block 27262977 27525121 15285 18)) (join (block 27525121 27787265 15339 18) (block 27787265 28049409 15325 18))) (join (join (block 28049409 28311553 15286 18) (block 28311553 28573697 15246 18)) (join (block 28573697 28835841 15211 18) (block 28835841 29097985 15244 18)))) (join (join (join (block 29097985 29360129 15293 18) (block 29360129 29622273 15183 18)) (join (block 29622273 29884417 15252 18) (block 29884417 30146561 15364 18))) (join (join (block 30146561 30408705 15276 18) (block 30408705 30670849 15236 18)) (join (block 30670849 30932993 15198 18) (join (block 30932993 31195137 15050 18) (block 31195137 31457281 15180 18)))))) (join (join (join (join (block 31457281 31719425 15159 18) (block 31719425 31981569 15198 18)) (join (block 31981569 32243713 15149 18) (block 32243713 32505857 15201 18))) (join (join (block 32505857 32768001 15167 18) (block 32768001 33030145 15141 18)) (join (block 33030145 33292289 15161 18) (join (block 33292289 33554433 15129 18) (block 33554433 33816577 15154 18))))) (join (join (join (block 33816577 34078721 15019 18) (block 34078721 34340865 14997 18)) (join (block 34340865 34603009 15113 18) (block 34603009 34865153 14998 18))) (join (join (block 34865153 35127297 15082 18) (block 35127297 35389441 15116 18)) (join (block 35389441 35651585 15087 18) (join (block 35651585 35913729 15024 18) (block 35913729 36175873 15076 18))))))))) (join (join (join (join (join (join (join (block 36175873 36438017 15098 18) (block 36438017 36700161 15028 18)) (join (block 36700161 36962305 14952 18) (block 36962305 37224449 15150 18))) (join (join (block 37224449 37486593 14991 18) (block 37486593 37748737 15081 18)) (join (block 37748737 38010881 14947 18) (block 38010881 38273025 15116 18)))) (join (join (join (block 38273025 38535169 15041 18) (block 38535169 38797313 15030 18)) (join (block 38797313 39059457 14997 18) (block 39059457 39321601 15104 18))) (join (join (block 39321601 39583745 15005 18) (block 39583745 39845889 15012 18)) (join (block 39845889 40108033 14908 18) (join (block 40108033 40370177 15043 18) (block 40370177 40632321 14867 18)))))) (join (join (join (join (block 40632321 40894465 15050 18) (block 40894465 41156609 14935 18)) (join (block 41156609 41418753 14884 18) (block 41418753 41680897 14876 18))) (join (join (block 41680897 41943041 14931 18) (block 41943041 42205185 14935 18)) (join (block 42205185 42467329 14961 18) (block 42467329 42729473 14913 18)))) (join (join (join (block 42729473 42991617 14843 18) (block 42991617 43253761 14913 18)) (join (block 43253761 43515905 14939 18) (block 43515905 43778049 14839 18))) (join (join (block 43778049 44040193 14911 18) (block 44040193 44302337 14898 18)) (join (block 44302337 44564481 14840 18) (join (block 44564481 44826625 14962 18) (block 44826625 45088769 14907 18))))))) (join (join (join (join (join (block 45088769 45350913 14938 18) (block 45350913 45613057 14924 18)) (join (block 45613057 45875201 14850 18) (block 45875201 46137345 14831 18))) (join (join (block 46137345 46399489 14820 18) (block 46399489 46661633 14884 18)) (join (block 46661633 46923777 14862 18) (block 46923777 47185921 14820 18)))) (join (join (join (block 47185921 47448065 14792 18) (block 47448065 47710209 14787 18)) (join (block 47710209 47972353 14848 18) (block 47972353 48234497 14689 18))) (join (join (block 48234497 48496641 14841 18) (block 48496641 48758785 14735 18)) (join (block 48758785 49020929 14835 18) (join (block 49020929 49283073 14820 18) (block 49283073 49545217 14872 18)))))) (join (join (join (join (block 49545217 49807361 14825 18) (block 49807361 50069505 14770 18)) (join (block 50069505 50331649 14810 18) (block 50331649 50593793 14807 18))) (join (join (block 50593793 50855937 14803 18) (block 50855937 51118081 14703 18)) (join (block 51118081 51380225 14774 18) (join (block 51380225 51642369 14771 18) (block 51642369 51904513 14797 18))))) (join (join (join (block 51904513 52166657 14716 18) (block 52166657 52428801 14726 18)) (join (block 52428801 52690945 14747 18) (block 52690945 52953089 14752 18))) (join (join (block 52953089 53215233 14733 18) (block 53215233 53477377 14733 18)) (join (block 53477377 53739521 14685 18) (join (block 53739521 54001665 14727 18) (block 54001665 54263809 14656 18)))))))) (join (join (join (join (join (join (block 54263809 54525953 14657 18) (block 54525953 54788097 14744 18)) (join (block 54788097 55050241 14685 18) (block 55050241 55312385 14718 18))) (join (join (block 55312385 55574529 14658 18) (block 55574529 55836673 14777 18)) (join (block 55836673 56098817 14701 18) (block 56098817 56360961 14744 18)))) (join (join (join (block 56360961 56623105 14614 18) (block 56623105 56885249 14739 18)) (join (block 56885249 57147393 14722 18) (block 57147393 57409537 14749 18))) (join (join (block 57409537 57671681 14626 18) (block 57671681 57933825 14591 18)) (join (block 57933825 58195969 14633 18) (join (block 58195969 58458113 14669 18) (block 58458113 58720257 14682 18)))))) (join (join (join (join (block 58720257 58982401 14695 18) (block 58982401 59244545 14567 18)) (join (block 59244545 59506689 14620 18) (block 59506689 59768833 14651 18))) (join (join (block 59768833 60030977 14650 18) (block 60030977 60293121 14599 18)) (join (block 60293121 60555265 14659 18) (block 60555265 60817409 14696 18)))) (join (join (join (block 60817409 61079553 14673 18) (block 61079553 61341697 14476 18)) (join (block 61341697 61603841 14569 18) (block 61603841 61865985 14624 18))) (join (join (block 61865985 62128129 14655 18) (block 62128129 62390273 14608 18)) (join (block 62390273 62652417 14506 18) (join (block 62652417 62914561 14676 18) (block 62914561 63176705 14551 18))))))) (join (join (join (join (join (block 63176705 63438849 14627 18) (block 63438849 63700993 14588 18)) (join (block 63700993 63963137 14696 18) (block 63963137 64225281 14578 18))) (join (join (block 64225281 64487425 14560 18) (block 64487425 64749569 14470 18)) (join (block 64749569 65011713 14547 18) (block 65011713 65273857 14535 18)))) (join (join (join (block 65273857 65536001 14636 18) (block 65536001 65798145 14469 18)) (join (block 65798145 66060289 14674 18) (block 66060289 66322433 14639 18))) (join (join (block 66322433 66584577 14550 18) (block 66584577 66846721 14538 18)) (join (block 66846721 67108865 14573 18) (join (block 67108865 67371009 14570 18) (block 67371009 67633153 14563 18)))))) (join (join (join (join (block 67633153 67895297 14560 18) (block 67895297 68157441 14541 18)) (join (block 68157441 68419585 14524 18) (block 68419585 68681729 14494 18))) (join (join (block 68681729 68943873 14468 18) (block 68943873 69206017 14514 18)) (join (block 69206017 69468161 14582 18) (join (block 69468161 69730305 14577 18) (block 69730305 69992449 14419 18))))) (join (join (join (block 69992449 70057985 3646 16) (block 70057985 70090753 1792 15)) (join (block 70090753 70107137 932 14) (block 70107137 70115329 442 13))) (join (join (block 70115329 70116353 54 10) (block 70116353 70116609 10 8)) (join (block 70116609 70116673 4 6) (join (block 70116673 70116677 0 2) (block 70116677 70116679 1 1))))))))))
  have tail : Interval 70116679 70117699 60 := (join (join (join (block 70116679 70117191 33 9) (block 70117191 70117447 13 8)) (join (block 70117447 70117575 5 7) (block 70117575 70117639 5 6))) (join (join (block 70117639 70117671 1 5) (block 70117671 70117687 1 4)) (join (block 70117687 70117695 2 3) (block 70117695 70117699 0 2))))
  have h₁ := h.count_eq.trans (congrArg (· + 4124502) start)
  exact ⟨h₁, tail.count_eq.trans (congrArg (· + 60) h₁)⟩

end A263Sieve

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a263427.main) :=
  A263Final.disproof_of_counts A263Sieve.counts.1 A263Sieve.counts.2
