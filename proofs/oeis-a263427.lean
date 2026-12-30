import OMAStatements.S_oeis_a263427

/-! Segmented sieve adapted from OMA.A237598Certificate, proofs/oeis-a237598.lean. -/
-- Check the adjacent intervals of PR #269685 in short groups. Each group
-- has its own kernel-checked sum, keeping the size of each computation bounded.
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

lemma chunk (i c : ℕ) (hi : i < 89 := by decide)
    (hc : scores (1 + 786432*i) [18,18,18] = c := by decide +kernel) :
    Interval (1 + 786432*i) (1 + 786432*(i+1)) c :=
  certify _ _ _ [18,18,18] (by omega)
    (by change 1 + 786432*(i+1) = 1 + 786432*i + 786432; omega) (by omega) (by simp) hc

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma counts : Nat.count Nat.Prime 70116679 = 4124502 ∧
    Nat.count Nat.Prime 70117699 = 4124562 := by
  have start : Nat.count Nat.Prime 1 = 0 := by decide
  have h : Interval 1 70116679 4124502 :=
    (join (join (join (join (join (join (chunk 0 62946) (join (chunk 1 56322) (chunk 2 54246))) (join (chunk 3 53035) (join (chunk 4 52188) (chunk 5 51440))))
    (join (join (chunk 6 50936) (join (chunk 7 50389) (chunk 8 50113))) (join (chunk 9 49637) (join (chunk 10 49367) (chunk 11 49067)))))
    (join (join (join (chunk 12 48740) (join (chunk 13 48702) (chunk 14 48421))) (join (chunk 15 48200) (join (chunk 16 47986) (chunk 17 47817))))
    (join (join (chunk 18 47678) (join (chunk 19 47503) (chunk 20 47368))) (join (chunk 21 47275) (join (chunk 22 47156) (chunk 23 47037))))))
    (join (join (join (join (chunk 24 46774) (join (chunk 25 46763) (chunk 26 46650))) (join (chunk 27 46683) (join (chunk 28 46346) (chunk 29 46388))))
    (join (join (chunk 30 46324) (join (chunk 31 46164) (chunk 32 46060))) (join (chunk 33 46055) (join (chunk 34 45925) (chunk 35 45950)))))
    (join (join (join (chunk 36 45701) (join (chunk 37 45728) (chunk 38 45876))) (join (chunk 39 45428) (join (chunk 40 45506) (chunk 41 45509))))
    (join (join (chunk 42 45444) (join (chunk 43 45129) (chunk 44 45196))) (join (join (chunk 45 45187) (chunk 46 45078)) (join (chunk 47 45222) (chunk 48 45104)))))))
    (join (join (join (join (join (chunk 49 45131) (join (chunk 50 44925) (chunk 51 44960))) (join (chunk 52 44695) (join (chunk 53 44827) (chunk 54 44669))))
    (join (join (chunk 55 44689) (join (chunk 56 44700) (chunk 57 44769))) (join (chunk 58 44501) (join (chunk 59 44566) (chunk 60 44427)))))
    (join (join (join (chunk 61 44265) (join (chunk 62 44527) (chunk 63 44405))) (join (chunk 64 44313) (join (chunk 65 44342) (chunk 66 44189))))
    (join (join (chunk 67 44218) (join (chunk 68 44068) (chunk 69 44086))) (join (chunk 70 44153) (join (chunk 71 44059) (chunk 72 44210))))))
    (join (join (join (join (chunk 73 43850) (join (chunk 74 44046) (chunk 75 43838))) (join (chunk 76 43908) (join (chunk 77 43845) (chunk 78 43848))))
    (join (join (chunk 79 43790) (join (chunk 80 43766) (chunk 81 43834))) (join (chunk 82 43552) (join (chunk 83 43779) (chunk 84 43727)))))
    (join (join (join (chunk 85 43706) (join (chunk 86 43625) (chunk 87 43476))) (join (chunk 88 43578) (join (block 69992449 70057985 3646 16) (block 70057985 70090753 1792 15))))
    (join (join (block 70090753 70107137 932 14) (join (block 70107137 70115329 442 13) (block 70115329 70116353 54 10))) (join (join (block 70116353 70116609 10 8) (block 70116609 70116673 4 6)) (join (block 70116673 70116677 0 2) (block 70116677 70116679 1 1))))))))
  have tail : Interval 70116679 70117699 60 := (join (join (join (block 70116679 70117191 33 9) (block 70117191 70117447 13 8)) (join (block 70117447 70117575 5 7) (block 70117575 70117639 5 6))) (join (join (block 70117639 70117671 1 5) (block 70117671 70117687 1 4)) (join (block 70117687 70117695 2 3) (block 70117695 70117699 0 2))))
  have h₁ := h.count_eq.trans (congrArg (· + 4124502) start)
  exact ⟨h₁, tail.count_eq.trans (congrArg (· + 60) h₁)⟩

end A263Sieve

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a263427.main) :=
  A263Final.disproof_of_counts A263Sieve.counts.1 A263Sieve.counts.2
