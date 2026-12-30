import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @RodimusGPT
-- Checker and soundness adapted from @bigdegenenergy and @jmillertasirio (Apache-2.0,
-- based on Michael Siebert's Green14.W_3_15 propagation checker).

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 16) * d < N ∧
    ∀ t : Fin 17, t.val ≤ (if b then 2 else 16) → c (a + t.val * d) = b
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma pow_dbl (n : Nat) : 2 ^ (560 * 2 ^ (n + 1)) = 2 ^ (560 * 2 ^ n) * 2 ^ (560 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 560 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 560 n = 560 * 2 ^ n := by
  change 560 <<< n = 560 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 560) : tiles n m < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (560 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 560 * (2 ^ n * 2) = 560 * 2 ^ n + 560 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 560) (hj : j < 2 ^ n) (hx : x < 560) :
    Bit (tiles n m) (560 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 560 * j + x < 560 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 560 * 2 ^ n ≤ 560 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (560 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 560 * j + x - 560 * 2 ^ n = 560 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (560 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 560 → ¬ AtBit j m x
lemma low_lt_512 {N : Nat} (hN : N ≤ 279) : low N < 2 ^ 560 := by
  change (1 <<< N) - 1 < 2 ^ 560
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 279 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 279 < 2 ^ 560 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 279) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 279) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 279) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 279) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (560 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 560 * j + x - k = 560 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (560 + x - k) (by omega) (by omega) (by omega) hb)
-- Each lane has 279 usable bits and 281 padding bits. For red triples
-- it suffices to mask once after gathering all differences. To use
-- an unmasked shift we check the padding on the source, including
-- the previous lane when a left shift crosses a lane boundary.
lemma right_bit {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (560 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma left_bit {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 560 * j + x - k = 560 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (560 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (d r : Nat) : Nat :=
  let d2 := Nat.add d d
  let near := Nat.shiftRight r d
  let far := Nat.shiftRight r d2
  Nat.lor (Nat.lor (Nat.land near far)
                   (Nat.shiftLeft (Nat.land r far) d))
          (Nat.shiftLeft (Nat.land r near) d2)
lemma force3_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rw [show Nat.add d d = 2 * d from (two_mul d).symm] at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := right_bit hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := right_bit hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := left_bit hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := right_bit hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := left_bit hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := right_bit hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 279) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma st15_need {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17) :
    Need N c j d 17 (shR1 (tiles g (low N)) (16 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)
lemma need_right {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 279) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 281) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
lemma need_one {N c j d s} (hs : Need N c j d 1 s) : Fact N c true j s := by
  intro x hx h
  obtain ⟨_, t, ht, hct⟩ := hs x hx h
  have ht0 : t = 0 := by omega
  simpa [ht0] using hct
def forceBlue17 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let b16 := Nat.land b8 (shR1 M d8 b8)
  let st17 := shR1 M d16 M
  let f1 := shL1 M d16 (Nat.land st17 b16)
  let st16 := Nat.land st17 (shR1 M d16 b)
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor f1 (Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b)))
lemma forceBlue17_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (forceBlue17 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let b16 := Nat.land b8 (shR1 M (8 * d) b8)
  let st17 := shR1 M (16 * d) M
  let st16 := Nat.land st17 (shR1 M (16 * d) b)
  let st8 := Nat.lor (Nat.land st16 (shR1 M (8 * d) b8)) (shL1 M (8 * d) (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M (4 * d) b4)) (shL1 M (4 * d) (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M (2 * d) b2)) (shL1 M (2 * d) (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have hr16 : Run N c j d 16 b16 :=
    run_join hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 hr8 hr8
  have h17 : Need N c j d 17 st17 := st15_need hN hj hn hd hd'
  have hm17 : Masked N g st17 := masked_shR1 hN
  have h1 : Need N c j d 1 (shL1 M (16 * d) (Nat.land st17 b16)) :=
    need_right hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hm17 h17 hr16
  have h16 : Need N c j d 16 st16 :=
    need_left hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hmb h17 hr1
  have hm16 : Masked N g st16 := masked_and_left hm17
  have h8 : Need N c j d 8 st8 := need_or
    (need_left hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h16 hr8)
    (need_right hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hm16 h16 hr8)
  have hm8 : Masked N g st8 := masked_or (masked_and_left hm16) (masked_shL1 hN)
  have h4 : Need N c j d 4 st4 := need_or
    (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
    (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4)
  have hm4 : Masked N g st4 := masked_or (masked_and_left hm8) (masked_shL1 hN)
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or (need_one h1) (force2_ok hN hj (by omega) hm2 hmb h2 fb)
def twoBlue17At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let u16 := Nat.lor (Nat.land u8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 u8))
  let t16 := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let r := Nat.lor (Nat.land t16 (shR1 M d16 b)) (Nat.land u16 (shR1 M d16 u))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u (Nat.lor m8 (shL1 M d16 r))
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
lemma twoBlue17At_sub {M u b d i} (h : Bit (twoBlue17At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => twoBlue17At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc twoBlue17At_sub) h
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 d s.1) 139 s.2) M
  let r := Nat.land (gatherAcc (fun d => forceBlue17 M d b) 17 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 d s.1) 139 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 139 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => forceBlue17 M d b) 17 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 17 s.1
    (fun d hd1 hd15 => forceBlue17_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]
lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy
lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz
lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]
lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (560 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 279) < 2 ^ (560 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (560 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (560 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 279)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 279)) (560 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 279) + tiles n (Nat.shiftLeft 1 279) * 2 ^ (560 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 279)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (560 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (560 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (560 * 2 ^ n)) * 2 ^ (560 * 2 ^ n) := by
  set S := 560 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 279) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 279)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]
lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 560) (hx : x < 2 ^ (560 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 279) := by
      have : 1 ≤ Nat.shiftLeft 1 279 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 279)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 560 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (560 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (560 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hle : S ≤ 560 * j + y := by omega
      have hle2 : S ≤ 560 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 560 * j + y - S = 560 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 560 * j + z - S = 560 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 279 < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 560 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 279, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega
lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢ <;> omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega
lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 279 →
    (Bit (Nat.sub (Nat.shiftLeft h 279) h) (560 * j + x) ↔ Bit h (560 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 279) 1 = low 279 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 560 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (560 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (560 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 560 * 2 ^ n - 560 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 279 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 279 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 279 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 279 ≤ tiles n 1 * 2 ^ 279 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 279) h =
        Nat.sub (Nat.shiftLeft h1 279) h1 + Nat.sub (Nat.shiftLeft h2 279) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 279 = Nat.shiftLeft h1 279 + Nat.shiftLeft h2 279 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
            ← shl_eq h1 279, ← shl_eq h2 279]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 279) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 560 * j + x < S := by omega
      have h0ltS : 560 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (560 * j) ↔ Bit h1 (560 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hleS : S ≤ 560 * j + x := by omega
      have h0leS : S ≤ 560 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 279) h2) (560 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 560 * j + x - S = 560 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (560 * j) ↔ Bit h2 (560 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (560 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 560 * j - S = 560 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
/-- Keep the higher-priority candidates in each lane that has any.
Else retain the other candidates in that lane. The outer intersection
makes the subset property independent of how the priorities are computed. -/
private def favor (g M pool priority : Nat) : Nat :=
  let flags := Nat.land (diffuse 9 (Nat.land pool priority)) (tiles g 1)
  let full := Nat.sub (Nat.shiftLeft flags 279) flags
  Nat.land pool (Nat.lor priority (Nat.xor M full))

/-- Prefer the central interval [85,194) when breaking ties. -/
private def band (g : Nat) : Nat := tiles g 0x3ffffffffffffffffffffffffffe000000000000000000000

def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => twoBlue17At M u s.2 d) 17 0
  let m2 := firstPerLane g M (favor g M pool2 (band g))
  let mu := firstPerLane g M (favor g M u (band g))
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => twoBlue17At M u s.2 d) 17 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (bit_and.mp (firstPerLane_sub hm2)).1
  · exact hu_sub i (bit_and.mp (firstPerLane_sub (bit_and.mp hmu).1)).1
lemma pickMask_props {N g : Nat} (hN : N ≤ 279) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (560 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => twoBlue17At M u s.2 d) 17 0
  let m2 := firstPerLane g M (favor g M pool2 (band g))
  let mu := firstPerLane g M (favor g M u (band g))
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (560 * j)
  · have hf_y : Bit full2 (560 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (560 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (560 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + y) = true from hmy, show full2.testBit (560 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (560 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + z) = true from hmz, show full2.testBit (560 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) (lt_of_le_of_lt Nat.and_le_left hp_lt) hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 512, ¬ Bit m2 (560 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 9 m2 (560 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) (lt_of_le_of_lt Nat.and_le_left hu_lt) hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 560 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 279) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (560 * 2 ^ g)) (h2lt : s.2 < 2 ^ (560 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 560 * 2 ^ g
  have hoff : Nat.shiftLeft 560 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 560 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 560 * k := Nat.mul_le_mul_left 560 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 560 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 560 * k + x - off = 560 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 560 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 560 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)
-- Split cells in order of decreasing frequency. A short index
-- names the most common cells. The last 8 indices also take four
-- more bits. Soundness of the case split holds for every cell.
def choices : Nat := 0x522592a9449a411c8c45221088341205007c3d1d0e66c3589c3e1d0d86430170a85026110803c1a0c058281208038180a040180802007fbe1ee331689446210e058250071b846230178a4500e7a39c4c2079bc5caeb768c856240d3e9ecf074079fcec748ec54f220b745822773446e396ab7c7e3d1d0d5b6487211470d34d8d07c2e70389b8436ba6478446b3a9bcd81b3991e7f3eb51b44923a45a44d2a939b25321305a0cf2e100ba4a44a359acb653089ecc602c18cc74330ca4463c2fd8a4c64ad578502c12cd092459e4dc5a4ea80ae562a289308756a9d70bd2fa7cc6ce301c572b15bb210a7238165349e57a84caab28a70ec7b4ba8cccc42f190fc5b5b1dd5cb35d9a558b459294c4be549a8eaba3799cc26d

def indexOf (a : Nat) : Nat := Nat.land (Nat.shiftRight a 1) 127

def splitCell (a : Nat) : Nat :=
  let i := indexOf a
  let j := if Nat.ble 120 i then Nat.add i (Nat.mul 8 (Nat.land (Nat.shiftRight a 8) 15)) else i
  Nat.land (Nat.shiftRight choices (Nat.mul j 9)) 511

def nextCode (a : Nat) : Nat :=
  Nat.shiftRight a (if Nat.ble 120 (indexOf a) then 12 else 8)

structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := splitCell code
      let bit := Nat.shiftLeft 1 p
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 560 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := splitCell code
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (nextCode code) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))


lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 279 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 279 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 279 s :=
  branch p h1 h2

lemma one_bit {p x : Nat} (h : Bit (Nat.shiftLeft 1 p) x) : x = p := by
  obtain ⟨hle, hb1⟩ := bit_up.mp h
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  omega
lemma fact_bit {c : Nat → Bool} {v : Bool} {a p : Nat} (ha : Fact 279 c v 0 a) (hp : c p = v) :
    Fact 279 c v 0 (Nat.lor a (Nat.shiftLeft 1 p)) := by
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact ha x hx h
  · have hxp : x = p := one_bit (by simpa using h)
    rw [hxp]; exact hp
lemma fact_zero {c : Nat → Bool} {v : Bool} : Fact 279 c v 0 0 := by
  intro x _ h
  simp [AtBit, Bit] at h
lemma not_goal {c : Nat → Bool}
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal 279 c := by
  rintro ⟨b, a, d, hd, hbd, hap⟩
  refine havoid b a d hd hbd fun t ht => hap ⟨t, ?_⟩ ht
  cases b <;> simp at ht <;> omega


def prescribed (c : Nat → Bool) (l : List (Nat × Bool)) : Prop :=
  ∀ p ∈ l, c p.1 = p.2

def mask (b : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | (p, v) :: rest => if v = b then Nat.lor (mask b rest) (Nat.shiftLeft 1 p) else mask b rest

theorem mask_fact {c : Nat → Bool} {l : List (Nat × Bool)} (hl : prescribed c l) (b : Bool) :
    Fact 279 c b 0 (mask b l) := by
  induction l with
  | nil => exact fact_zero
  | cons head tail ih =>
    obtain ⟨p, v⟩ := head
    have hTail : prescribed c tail := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    by_cases he : v = b
    · have hp : c p = b := (hl (p, v) (List.mem_cons_self ..)).trans he
      simpa only [mask, if_pos he] using fact_bit (ih hTail) hp
    · simpa only [mask, if_neg he] using ih hTail

theorem close_prescribed {c : Nat → Bool} {l : List (Nat × Bool)} (hl : prescribed c l)
    (hn : ¬ Goal 279 c) (hc : ClosedState 279 (mask true l, mask false l)) : False :=
  hc c hn (mask_fact hl true) (mask_fact hl false)

theorem opposite {x y : Bool} (h : x ≠ y) : y = !x := by
  cases x <;> cases y <;> simp_all


-- After each propagation pass, repack the lanes that have not closed yet.
private structure Lanes where
  count : Nat
  red : Nat
  blue : Nat

private def compact : Nat → Nat → (Nat × Nat) → Lanes
  | 0, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false => ⟨1, s.1, s.2⟩
  | g + 1, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false =>
      let off := Nat.shiftLeft 560 g
      let keep := low off
      let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
      let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
      ⟨Nat.add l.count r.count, joinBits (Nat.mul 560 l.count) l.red r.red,
        joinBits (Nat.mul 560 l.count) l.blue r.blue⟩

private lemma nonzero_mask {a i : Nat} (h : Bit a i) : Nat.beq a 0 = false := by
  cases e : Nat.beq a 0 with
  | false => rfl
  | true =>
    have hz := Nat.beq_eq.mp e
    simp [hz, Bit] at h

private lemma compact_cover {c : Nat → Bool} :
    ∀ (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → Bit a (560 * j) →
      Fact 279 c true j s.1 → Fact 279 c false j s.2 →
      ∃ k < (compact g a s).count, Fact 279 c true k (compact g a s).red ∧
        Fact 279 c false k (compact g a s).blue := by
  intro g
  induction g with
  | zero =>
    intro a s j hj ha hr hb
    rw [compact, nonzero_mask ha]
    exact ⟨j, by simpa using hj, hr, hb⟩
  | succ g ih =>
    intro a s j hj ha hr hb
    let off := Nat.shiftLeft 560 g
    let keep := low off
    let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
    let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
    have hoff : off = 560 * 2 ^ g := tiles_shift_eq g
    rw [compact, nonzero_mask ha]
    change ∃ k < l.count + r.count, Fact 279 c true k (joinBits (560*l.count) l.red r.red) ∧
      Fact 279 c false k (joinBits (560*l.count) l.blue r.blue)
    by_cases hleft : j < 2 ^ g
    · have ha' : Bit (Nat.land a keep) (560*j) := bit_and.mpr ⟨ha, bit_low.mpr (by omega)⟩
      obtain ⟨k,hk,hfr,hfb⟩ :=
        ih _ (Nat.land s.1 keep, Nat.land s.2 keep) j hleft ha' (fact_and_left hr) (fact_and_left hb)
      change k < l.count at hk
      refine ⟨k, by omega, ?_, ?_⟩
      · intro x hx h
        exact hfr x hx ((join_lo (by omega : 560*k+x < 560*l.count)).mp h)
      · intro x hx h
        exact hfb x hx ((join_lo (by omega : 560*k+x < 560*l.count)).mp h)
    · let j' := j - 2 ^ g
      have hj' : j' < 2 ^ g := by
        rw [Nat.pow_succ] at hj
        dsimp [j']
        omega
      have hshift (x : Nat) : 560*j' + x + off = 560*j + x := by
        dsimp [j']
        omega
      have ha' : Bit (Nat.shiftRight a off) (560*j') :=
        bit_down.mpr (by simpa only [Nat.add_zero] using (hshift 0).symm ▸ ha)
      have shiftFact {v : Bool} {m : Nat} (hf : Fact 279 c v j m) :
          Fact 279 c v j' (Nat.shiftRight m off) := by
        intro x hx h
        have hx' := bit_down.mp h
        change Bit m (560*j'+x+off) at hx'
        rw [hshift] at hx'
        exact hf x hx hx'
      obtain ⟨k,hk,hfr,hfb⟩ := ih _ (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off) j' hj' ha'
        (shiftFact hr) (shiftFact hb)
      change k < r.count at hk
      refine ⟨l.count+k, by omega, ?_, ?_⟩
      · intro x hx h
        have hc := (join_hi (by omega : 560*l.count ≤ 560*(l.count+k)+x)).mp h
        exact hfr x hx (by
          change Bit r.red (560*(l.count+k)+x-560*l.count) at hc
          rwa [show 560*(l.count+k)+x-560*l.count = 560*k+x by omega] at hc)
      · intro x hx h
        have hc := (join_hi (by omega : 560*l.count ≤ 560*(l.count+k)+x)).mp h
        exact hfb x hx (by
          change Bit r.blue (560*(l.count+k)+x-560*l.count) at hc
          rwa [show 560*(l.count+k)+x-560*l.count = 560*k+x by omega] at hc)

private def width (n : Nat) : Nat :=
  match Nat.ble n 1 with
  | true => 0
  | false => Nat.succ (Nat.log2 (Nat.sub n 1))

private lemma width_ge (n : Nat) : n ≤ 2 ^ width n := by
  by_cases hn : n ≤ 1
  · simpa [width, Nat.ble_eq.mpr hn] using hn
  · have hn' : Nat.ble n 1 = false := by
      cases h : Nat.ble n 1
      · rfl
      · exact False.elim (hn (Nat.ble_eq.mp h))
    have hlt := (Nat.log2_lt (n := n-1) (by omega)).mp (Nat.lt_succ_self (n-1).log2)
    simpa [width, hn'] using (show n ≤ 2 ^ ((n-1).log2+1) by omega)

private def active (g n : Nat) : Nat := Nat.land (tiles g 1) (low (Nat.mul 560 n))

private lemma active_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (active g n) (560*j) := by
  refine bit_and.mpr ⟨?_, bit_low.mpr (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 560))⟩
  exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 560)).mpr
    (by simp [Bit] : Bit 1 0)

private def unresolved (a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (diffuse 9 (Nat.land s.1 s.2)))

private lemma unresolved_bit {g j c a s} (hj : j < 2 ^ g) (hs : StateOk 279 g j c s)
    (ha : Bit a (560 * j)) : Bit (unresolved a s) (560 * j) := by
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  unfold Bit
  rw [testBit_xor', show a.testBit (560 * j) = true from ha]
  cases eq : (diffuse 9 (Nat.land s.1 s.2)).testBit (560 * j) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨x, hx, hb⟩ := (diffuse_bit 9 (Nat.land s.1 s.2) (560 * j)).mp eq
    obtain ⟨hr, hb⟩ := bit_and.mp hb
    have hlt : x < 279 := by
      by_contra! h
      exact hs.2.2.1 j x hj h (by omega) hr
    exact Bool.noConfusion ((hs.1 x hlt hr).symm.trans (hs.2.1 x hlt hb))

private def clipped (g : Nat) (r b : Nat) : Nat × Nat :=
  let M := tiles g (low 279)
  (Nat.land r M, Nat.land b M)

private lemma clip_sound {c : Nat → Bool} {g j r b : Nat}
    (hr : Fact 279 c true j r) (hb : Fact 279 c false j b) :
    StateOk 279 g j c (clipped g r b) := by
  have hM := tiles_bound g (low_lt_512 (by decide : 279 ≤ 279))
  exact ⟨fact_and_left hr, fact_and_left hb, masked_and_M (by decide),
    masked_and_M (by decide), land_lt_of_lt hM, land_lt_of_lt hM⟩

private def trail : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | fuel :: tail, g, a, s =>
    let t := advance (tiles g (low 279)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let u := active g' z.count
      trail tail (Nat.add g' 1) (Nat.lor u (Nat.shiftLeft u (Nat.shiftLeft 560 g')))
        (splitLanes g' (tiles g' (low 279)) (clipped g' z.red z.blue))

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal 279 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 279 g j c s → Bit a (560 * j) →
      trail rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    simp [trail] at h
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance (tiles g (low 279)) fuel s
    let a' := unresolved a t
    let z := compact g a' t
    let g' := width z.count
    let u := active g' z.count
    have ht : StateOk 279 g j c t := advance_sound (by decide) hj hn fuel s hs
    have ha' : Bit a' (560 * j) := unresolved_bit hj ht ha
    obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
    change k < z.count at hk
    have hk' : k < 2 ^ g' := lt_of_lt_of_le hk (width_ge z.count)
    have hclip : StateOk 279 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
    obtain ⟨k', hk'', hbound, hst⟩ :=
      splitLanes_sound (by decide) hk' hclip hclip.2.2.1 hclip.2.2.2.1
        hclip.2.2.2.2.1 hclip.2.2.2.2.2
    have hact := active_step hk'' (active_bit hk' hk)
    rw [← tiles_shift_eq] at hact
    change (match Nat.beq a' 0 with | true => true | false => _) = true at h
    rw [nonzero_mask ha'] at h
    exact ih _ _ _ _ hbound hst hact h

private def rejectFast (g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail [3, 2, 2, 2, 2, 2, 2, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast g h code s = true) : ClosedState 279 s := by
  intro c hn fr fb
  obtain ⟨hz, htrail⟩ := Bool.and_eq_true_iff.mp hchk
  let z := collect (h + 1) code s
  have hsize : z.size ≤ 2 ^ g := by
    have hshift : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hz
    simpa [Nat.shiftLeft_eq] using hshift
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover (by decide : 279 ≤ 279) (h+1) code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ g := lt_of_lt_of_le hj hsize
  exact trail_sound hn [3, 2, 2, 2, 2, 2, 2, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

private theorem k (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h code s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok


set_option maxHeartbeats 0 in
theorem closedAll : ClosedState 279 (0x30001104000000000000000000000000000000, 0x49400e00000000000000000000000000000000) ∧ ClosedState 279 (0x30801100000000000000000000000000000000, 0x49400e04000000000000000000000000000000) ∧ ClosedState 279 (0x8000032001100000000000000000000000000000000, 0x49c00e04000000000000000000000000000000) ∧ ClosedState 279 (0x8000030001100000000000000000000000000000000, 0x4bc00e04000000000000000000000000000000) :=
  ⟨(br 155
(br 154
(br 126
(k 1 1 0x59)
(br 106
(k 5 9 0x3791dda178e454b21ca081c82a087eac4aa143f564eac83d42a376ac5e3b411b)
(k 7 16 0x3a364a0b1c8725d10ac8722a01d1fbc92556366b0546b3f2505378ba3bdd03613290b02ac14bc223aa32ebc9ca080aaadac1e0a8d904156a0da1cb2de0d8541e09818ec2c1c6f2486c6b04daaab458da0822db6aa2c921b1585)))
(br 98
(br 159
(k 2 2 0x1615)
(br 190
(k 6 9 0x666f108241fa02cde51075902d7e79094665645b54670a2382c6a5986279a10ec2866093cacc0c1c640b37546f20a9645904859b8660b6aa2e146f058656a5145816b309071b)
(br 186
(br 102
(k 4 7 0x1fd2140f1e290a7747677)
(br 126
(k 4 5 0x769841a12a142a0719)
(k 6 16 0x3f251d01ee9e2ef072651e29513b84a0c6690a96442df9f054582f94a82b7416211d3d20864870d2f0c6b22f02cc659874c702363d3b)))
(k 2 3 0x3cda15))))
(br 184
(k 8 15 0x53148681c298697836762140e32660a9040e0b01c64593482c699de32a8fdb94154fb6c391a8bc8215193eb09da591a854d20799842a31178ccd832ab299dc8e42038dc57850b236191fb36d320f5558b5190f11f716419099b324851903d52e090ca0816410c874d22ac24a8241b533b91c84440eb1a04162bd84128135412228201c74ba4759024594b8266c04ef9783904ef80e0b32472db362390d583a071782c2f05b78ba0b0383504726961162d56d8db34123911c8444662485068e59a2165)
(br 160
(k 7 14 0x94720b2e9463363a3ca20e37a6e145e00e4a2b2980e3a1e57076075501607291587f8568703cdac855248e9a4512e81caca64201fa3e590ac2c1a070ff10a380d038cb6c07e82c7d1d84243b23da80e2b199440b2f0a625198e5b4de215707e8dc5101c8536121a42c72198243a510721c0e5d2b5911)
(br 156
(k 8 16 0xe4520b2f37894410a95cb26f1081902338503cdea60585b0bdb0c2c52f1da145910819527b2b8f8e91c334580c3aa602c7cae952d92902790668b1f0f71276c1a058390f776d797884629982d82928e4a91d2f51b0c498a6319a8d064283fe2c47129798443563630886d405428bc76148685edb1d924250581c3c2bbe2483dcf22fc3fc6f0a83c74bc2f0bddcce441d8a32f248ecc4a61e5c94db63b1b9b0060b51cf94db605b2d243342816dd2f1db781d1b156127cd2472109)
(br 172
(br 186
(k 6 13 0xae0b0c8cc0b0700e061f068e89f16bc89116c48dc525e0f864de6628ac41f3ff11104ec940e8dcbc1a3bdb0324a5da08dc1a02ad41c168e1b9bcdd1bcd8f29f168741ac2b553)
(k 8 15 0x2da982e5d5e331295c2c8594c0b251c9b91e51198a44a1d45838a6250ea05330a1fc0b476eaec610c25f151795341059470b1c94c4a15370ccf28b8511064b20fdb50ae631e49416a25d0385250c0984743903879052507614190f964a4cc110ae5936c65246ad8b6c5ee2233df11c862c02a1474ba199282d6a5a5983f4107e8523f0f83c65464a0c95c062d0e8821bab948597c480a87ab6c3dd162f0d))
(br 158
(k 8 16 0x59743a03428de21238291651071982dd8b2ca22f050158207168ac5f060b0144a0b03a1552df5e178446230db81d5487f83cebd360943d0a14a38589561188852245c281dbc240f306e227f0b1865d064b9a883071b87d122fc3a3e128e1283a0e45c2885bd5c253341e0e0440963e28289614092b1503c220780e8e1203df8e564852987d9457a982c4a030495e622bc3ec61450516c3051488215251c82e2423ac42c5787d8c6329534395863988621ee0a048c41ee060e0e81c16548c4228b41094548b6f85024209282e2472872f19)
(br 186
(k 6 13 0x2a8551f152c91c820f0aa6a41a50bd160f70e4ba1a071fb1b65e072c5556a0f7910a4874281cacd202a991c841581d1e1ee511788e820ac7c55841118952cd0898454a50f9b)
(k 7 16 0x47aa52a3926c0e1e4710984de438621e2a559845d5481d6ac11440f928b17c78c6912dc060f252ea140e6603977340f37a140e4201e60a0da9094563ecd078a82a73120393a9533216fc721740e0399e491651bf374e403298ac2f3121410aca28b23cbcd440a5cc51e5d0fb348707159048b85150bc61156680e85216f11)))))))))
(br 145
(br 139
(br 113
(k 6 13 0x451880c76050046a4e17088a21b4b0681b450328a27090b84496050697a825984b4660d413902e27453eaa4866dc3)
(br 121
(k 5 10 0x10411638ccf62a20854ecd21bd564b0bab82e4b411f866c93d8a8687e698b)
(k 8 16 0x22daae0b822173f590492c8d6180c848c77dfd46f846a4da7e05db65c5e22a3d9a84e192d5f4123505c170c91cf6122a1a12cdb1a7b12c4b7b0d03f71fea5cd4db1a523f4112c2e9705d920bf59fa3586359368d3d8c45c8d3d848aa28331682d19209a92c33618b4194db0d5c54ac17208551415209160d2a05df482450a4d43102e5645c3150552c34451a9642b16724a92c2a268fc020341050054b12c2e4111cee1205152286a89d2d0412418cc122a457b0deda7b0481416a589c8a827e022f543)))
(br 143
(br 117
(k 7 13 0x18aacab99004062f0c4068f99271663e89e64bc24760251a3a13689720913904fc270481882022ac24c727051d9e844208d4f6061f8e4f6b30fc0c7506054822e018fc9cca352d2b)
(br 109
(k 7 14 0x2089d4a1504835528249cab17992acab414189b2d884fccc1095c6d4a47379049cab6482a72127a0750633570cd94ab3d0ee3d2f1de0c3d334108e19209b46adf6b9270643f109e8d42741092906d5629b51bc8e55b255c6d0b96c6aca150b5720fb20c662e13a7c1f612821a11)
(k 7 16 0x2b9046c6f01a36174105399526b034d62eca7d228366b528570f09264520917082090c9586c8a2a7f054827a7d1642a4109d160d16229047d275a857452081f35a95149d6a3a8b2d4787d07854825e2d3071c19e08bc1e590d8d21b15c3055ec5a9f7047d2f2936586ef8b0d39)))
(br 123
(br 103
(k 7 13 0xc9e405abbf9941b350d44e17d4bd2c57408259e332912c2a8379413e966175085e1783458ccf20425e33270bbe83a0915dae961e3c8cc541383cbd8e333ca0c30a4d427b2f45a0c662e827a084f432093483cfa34a75ae2a650292f09449a8f6cf048cc5997b1c523a3f410d)
(br 106
(k 8 14 0x7c45ce8c807deca570c3aae4eb24320c89dae0c8fafcd7c9570f09c32090bc2e277d591643e1e864d33a09c1261ab348655c6c1b0f46673170528a4e174524e168ba589f4509410ba3e6920b640c904042bd7572d4121b9d1041d37c8b86d7573fb06c2e095a92dec549d188528b572080e8a465b69f0f7074525e126d89c63126a22b1c275a86c2e46a0c04610feb051a7e52688a574365a68a2e27c365)
(br 100
(k 7 13 0x2cf24f61f0c95c1f3c90456ca03a7b7914a09ae1d2b351652a6122be8f636cbc4e8319a28b23fa083c571507e6b0105b2958b8ae074f6f2291621e1f1a93a08022b8e857597d074d4010595d3a2a56120a413abc74f6f2821aeae9d150053a17412b4b05e2974e994544e7fb5)
(br 109
(br 92
(k 5 9 0x594cb5cf7bc0f479f4bc078d49f540a8d427049eef882526611)
(br 104
(k 5 7 0x7b6792c4b13a2948b2651a856241b0787783173d)
(br 102
(k 6 10 0x82590789d15208883241079649c152283c5c590545c360ba3c6624488b83c127a04e79561b05645570f0451e821929)
(br 105
(k 5 8 0x15ca5862248235a903cfe3506d560f3d05c1e8a41572f)
(br 94
(br 169
(k 3 6 0x151ab5cac7a45)
(br 160
(k 4 6 0x15e446a151e8571745)
(k 6 16 0xd9948a3f02f93bb0e4506193d8fd145752884f62aa931506822e05d042a1fea29f8832892086c091fa2c78322935)))
(k 4 8 0x9d153f8172b6a89d15126502a564583))))))
(k 7 14 0x892c9041e8f87a6cbca0817138677c3c2109cf52afa104ad126b52159e43d1a86c4f422c8d4321b1f26c8a208f57e45c090b89dae1e0249c2e3d09d15f55c048d617450f0d88a89190f3de3bcc86a129f4116a1b04abaa47779469ed98e82cc6bbe3b123d03e17570794c58b24115d144ca28b67a2e1183)))))
(br 103
(k 8 16 0x2c8544a555c891080416b206cd64b0bc285e22189150f43dab184a60d2f419be0d3324c2e05bf9b42b12358aa5d058d81fb8f06a46ac55358d6165e28aacba8535bc8ed2c470d92e692b8b8cc0b05e14546f3081e6d696223145e6620ec4c2ab2aa2c5e3609a2c5e8301108692aaac6c425d4282f1d9f9ec04130b4b274110c013d3c821469f9ec661a4790c1a295d12a6b410dc288216008cc2a2115e69498d8843594aa8cd052a138ce14332d868b84e411091c2b12ca0bc762a121463c1e2f2e8ccf21891e120667412411893a2e148b47a7c662f048685e29238ba0b278935)
(k 6 12 0x204cd1e22827451e8d92283164f64e82020fd1a660823f2a9b4cc5c361fb8b850348641a458e02ba0fd828922904b4264310443099445c6c1584c5cfa83010b)))))
(br 110
(br 133
(br 151
(k 8 16 0xd2970692277170d8f22716844422933c1a02398fa2718909150c458bcf2311135df44201219a34a7e4fa441ea270b8475293a286d6a490acf20d7563590440a43294fc3f16c849ac6028fc1152aec9f3badb1ba83f2682a95fc1f88a9576da8210915d64109c2e47268b6470f89d14594a8a22eea164444ede410db1ab9a21b239c23f268a48a86108b2fa9f0d8b513acb34424547632ed3e470565)
(br 103
(k 5 9 0x1f96c8e248cc65248c91a333aada64269fa181b0fd8a22ea4732bca08e6750d)
(k 7 16 0x186525d25c45412c95cea11c368a2f5a844eaf2164fa7f6b32b94b18ea2b9d58d86089d43f50c753686c38a3431dc5a3ed184eb5472b0bc36a37909c2e470d03fc435c87d3dc334107c560f9ad063441068da75010058e940b95be94b28744a8a4cc36238b9cc9f650642e412286dd4227d114a3688a434220219802827d1deb)))
(br 103
(br 175
(k 2 3 0xdc6aeb)
(br 105
(k 6 10 0x9c2e490846a0d95023324c94834c50abc8bc3500f5975044c9e4914c83e4f25e720a904021feb3d)
(br 91
(k 7 13 0x3f8647f7d1a83c2c95df4173e8d41e332a0644efa491a9890c2db3c1e4d391f41c18c68517dcf198627d07590b24d391a83d5cca6e0668546468bd45e1f21a1d4e5d66509c62fa7a265347e1392464089d4fc3f19a34f602b65d41)
(k 7 14 0x174a8926b0b9880da68fce57e6e1ca08347a1986cb22c8b2350ace86b2a0885d04e4370adf8f44c85c930e06454e40b9ace5046a63b21c8d4da65164d26537208364ff5f9e8ab20988342d9c9e83f1e8e6ec395b6bec84132bc88259311e9f9a686a1b1e82da69ca0995841b078d4ca1ca0cd81a411b8f435189046e3d3f321270b29ac31f866c527eb))))
(br 111
(br 106
(k 6 14 0x769e7864d273a831f787c8a5450e91c3ede42cdae4f4a5aa55f42a1b1a8821f12386c6a0732a306cd6a31708faa8d3c948c3239385daeef10ed71b8d48e4faaa38b)
(br 118
(k 6 12 0xc30221523e283ede42c56a4e7577819678722a3248533211ca5662483c221523e187ec63777)
(br 97
(br 82
(k 5 8 0x1b208885c2fac8a48b5171e8321b4507d4563d490fb18efceb3f)
(br 102
(k 5 8 0x4e7dc518b22561f48e1b20e287dc5277911c521b3d)
(k 8 16 0x562f31ead43ec1f22906a4e1b3ae2837d2ae4429d152091c75c7fca88a471b3642b6ca6b5f14153d9b29a75352357e3f5082f50f9d5299903c2a2483ec6e15352ac6c1b1f8565fe990bfd3c6c43d3aa542e17f8ea3ee0c89c2e150f71b0dc2f34ca49d4d7bc3fb0a83a3617fa647e536a528d4275abe8ab111b03dc360fb1716ac2354454256174cbae2c8822ca86c521b9acd4a51a9f7149c2a2849e2324e9fc6a36270422a590cbe8894a1947e8d52f33f9a3c40ae65444e6b1fd2fc2a1d0de28fc440ca89ac7ec5a17579)))
(k 5 9 0xd72686c92bf09e7223abbe181f2770c9985920a28d4eb1699))))
(br 105
(br 123
(k 6 12 0x1e1b369e84e5b4133dd42f208c948751e905b4fc311101e3f31046b6614b0d6adb2254acc9b32566185cf2992cc2e5e290d)
(k 6 16 0xf41a196d1b42d878546a273ade85757a453277139d4a4c68a11c365241319e829751789c2f990deb0ac1580b68013f228037a2beb0b2f4db7e5d))
(br 113
(br 139
(k 6 12 0x23472752947f66d54acc8e5299011239680de4a93691ca5043ba288e82861a9d4016d19926f403f6cc8f86410d)
(k 7 16 0x3faa33b87b77431ec86660a43d772289db58c27471f48eca11d8cd532208b3679dcca3545194321146a091ca5a20ee52794523b182e192388ec77a5a3e8291f8de90c7e79633b02d1713ad40f93d949c868522b03))
(br 117
(br 97
(k 6 11 0x11c8abd09cd67508958d2455291c82234ad8c574c9041b1a906345707fb04d28e523e91c9a7a228a9b8151aa2b44451ede86f2c91c7a6e688a958b641054b256453feb)
(br 118
(k 5 12 0x1b3ead42c9395c1e7d104443608a39b9480f126984621b29218f58c63eb)
(k 8 15 0xda4722b44f611f1422a3770560fe9798f546ef7a6c86d238f515ff57e1e905467f2518f5dca51616459229486d5c2a159144e636d23995d78611a62c311e2c68dc507c9dc471f43e4ee7a521391452773f2f1dc8d13a2822273e94cc87f5e8bb0c8eb304e1777027370d914839e599fa690c0f598fe0f59a2e19c82b5e9a91c6d0d94a821523836150ba29bbd832430fd9341715dd514a52da08da352086cfaca2d5ac6d2724877752095c1e2e05d65f4362c904562c9a4827e7b13eddc44dc46904ae6e8e5216a49a36287e21fb51845dcac910d46e47c130492ee2b29632d)))
(br 123
(br 106
(k 7 11 0xdaacd67b18d66f28a2d9f4aa1b1ac1f24ac58c948fa1e70c792917a2972d19b30c0229eb11b1eabb21c0129a521270270f9c30a90c3683e94fa1b2353a32609694b66d4c128e2c1f66ca85de5e9917)
(br 94
(k 6 12 0x114ee329dc6d9dd022e274515cee82523084e62774306c4e3bd58ee6905c2a7d26a2f7a06642d08bc956410d8ab45189dc5d6a1f7648a2907c8fb3277273d)
(br 100
(k 7 14 0x171385bc32b9642eea2d9d4321e52a74d6956d1a8776b8090d862a566d82e566d939a46937898c79334690d64ca0a75c024357195dc0b959d4d21b0090c54dc0ac7c47e2b312532756794a68172b13808270bbba1817290a49cea2db49fa082a7d0c81e1f529f4324e35a94321575164ae218c832fa151745)
(k 8 16 0x3c6a219ad6a8b190dc369522ac88661a354ac5457509ee9a3da1a08833206bae7b1f843aa165ae7f236f08fe8c6b330f7aa334307e9d4ab68fecf6b3022fab507acc3e70cac11359d4170d8441fd752d5462c9b70c648322679d62c1b368daab0786d5cca0b8fd9e8275c5290c55e1b06722c50a8b9d5141f8cc9ac303fa9e65322d545939666b0fc1e1fd28545c22229b46a0fd328f49ddc249d515aec52683f38d3d9484e17779901))))
(br 143
(k 7 12 0xbd18cf4106659ef6b36198c1a8e19a444e751aacc0d0b9d58d14089b41e7b2f33a87a7e9967bb83d3a8b83c6a1b1d504757d2457a411989d6a75192f46d41110642708ab81e45414729)
(br 159
(k 5 10 0x2e7b2386b1096c325606939141757a3b180f90d1ec8e2e6d29)
(br 137
(k 5 9 0xd618d93b91dec2d8448e8259293706d10a09d4211f99b4f4a4860d63)
(br 139
(br 106
(k 5 10 0x35229b49c064db1a633d9591452ea6183e41f69917)
(br 91
(k 5 7 0x47064828a0c904aeda188f6066a01ba875632c81f386457d)
(br 101
(k 5 9 0x1d445268dc54454107e80fd7736e8820a297985a56d91d41faeef603f4ea414563)
(k 6 16 0x3b8923b8b8f64e5e608e927d3a9b4b245631f4b4636891b22060b635a277c3269826183f49a03a31dcb5ecac1b96892663e9d70f3c7d0912b1f9c697a157b22818d1772f99))))
(k 6 11 0x17151a9b4ac9f15b8d5dc8e2089d6a6b0884eda751a948da350a91dec6b088eeea0846222192d41fa8e03f4849c750ba2b686d108649c92753563))))))))))))
(br 105
(br 123
(br 103
(k 7 13 0xfe733a92cd91533c66520455c9225a0832da259ad3e5b209a9d40fea64bc171ab3ccc4b7915890825e14282993c824bc545d8242bbe36905b27f3e2d85c2a667a09c2eb53097b3c66fa0c90556110a924a16298b8e62eb8a4cc1162b1c96f20e12a5e351f81f283b24f7148ea410aad48d17c97e38633983ed6c2a4b790d)
(k 8 14 0x890cf78329211c70fa9a3e8fc2c8a1903e49b1275844320f90f5f4a4bc1f48bb23f0b1bf1a0452a097d0787c8c9be9a5608964fa2283c2a7d1acb823644bc1f6d7269581cc12919333987e369482a350d5b634025d4a4b30115dd61e9a2b9d4fe35008190f1a8df5736948542c333cb985b7587aec21011aa6a28ae6d6b8e61e7f4316c2a679661e0a59f666a33cb6563f014d05dcd041fb3c8a2912c8af366352dca968450f4a9827917bfacc09139a8c62f0a96c7c369146d0d97acca4593686dfc19011d4b31f358d0be532a112de42e33730d))
(br 111
(br 89
(k 6 10 0x82bd3443241eb0107641bf07d98760d2902ab205565b21e7f2547a34c32bba915bf2482b5c293f80233bd35)
(k 8 14 0x1480856068508ebd21208d43520f598e135fbac04198190cef13619e4ec4899b1d263cacc8516138504d1ab317a86b79ae29093422f5c708da1c75991a531613244260bfc3e71c04508bfccd8e13142350f914bc818d76887ca3452350d190041185149246b88aac2e290fc999326b0fde466493b0cc35cc33035eda268811d13d908326b411a898a41ae8449992f5057171c1a9045566f20fcf6260d0571c1f44454113f0122b8a1b791047a67d64a86c7a1509c2eab0ca547adb7e124252a294705))
(br 143
(k 7 14 0xde32597f02242ea090d87e088da085b1b11636523f3d025f4452088a412d07e560548ab51bc2a7af2991f87c8663f73030062a1fa5c82208a9e8292839a08680f3ab9936f44d1b42a471d42e820a7a179351404009a8a9011a9fd141f8540c027a1f8b4ac3b0827e632f050b)
(br 119
(br 103
(k 7 13 0x2581f62a3f09ccc17ca6543a2b3284b41524e3882a13f31ccc3f02a6a414699bcc284ca5ad44ca2469047d0a892a141df12617413f2f0d217b1caa83be369fb44cc1f95cda47208a8cde4f40aa345f2778be6647e5e267647ea26182a352f1f998663f7989)
(br 117
(k 7 11 0x1ab04471aa486c2a05611993b968fcbd1e8fcee26064fbb2469f644209145c1e7d991147a413f2f1146b8e020a812c72481f14fc8d645a22a56083325e493d1de2445344de11413f03)
(k 8 16 0xfc5a1f80815048f826da0a9ac28028559896f2820a926f40a9277c8a8b0d8e17b3b9e4cd223b264bc33428093360bca640d9e90441453f031438eb319a441799e6840c02104ac86792f192143b17c8b787c81217558027e0a9041e3b11da24101bd07e1fe297a6426078d4821319809585a8608a859e4ca844c6d2085cccef0ae604ef28a31822337a379588abd6f82a868e41064ea417f1bcda47209fcec1b0f4451747379b40c8b8323fa8237d98de1904d04fc457d01054360882a451705492096f022f2363e0de6172d1e47f423e732840232b341858d)))
(br 103
(k 8 15 0x684e01108cc1214a4ad85e0928a046640c48963379111ac128e0b8442949190ae191991e24af0d8cc329f4111c2a93be9eb68ea270092466091e502131988891409d9258e333443e22791504492271908492330083e311115df419e39a204e2c09ec4b18bc8a833ef359e464d41108402fa44904cc7a199e455b6141e85604a20a865423d131271c3d0f4fcbc19290361585054f415896d0938e24856040ac0b1c152f8906c02526a09282093d470b09c2f093682f0084c9c2aab3dbf)
(k 6 12 0x2451a7337c29343fb0ac5e297b23acc2cba5e95c271786df83210232913787c8eee70a5d0ec292f0d8581b7eda53))))))
(br 90
(br 123
(k 6 11 0x2290cb5ae290a8372d8b448ac0a96cac8a353f81323e29b172b153708a0fdf0fd864b6c1290b224d72d9344e1ac4d08fa527905)
(br 143
(k 6 12 0x4c8ecf5e9144e0a958227b318d545a28b04c4e20a388e15179e8288e1f8cc3f3d904dcc6799f53)
(br 103
(k 8 15 0x452a49592382d51844d1109fac9ecc73e0cc42b2576d09204421094903fd2eea6e06c664e933a9ecf8925b05c4e6e0f35a3a087abb0f5f4324765234c60307851734309d5e093d05446efb3d1c4e5589c17473da10ec4e28a18fa3b0a9e89836378916c6e234dcca5b078d5f467a08f4df47983ccfe13747290b174759f0ac3805be95c8e6e151edf86a15dd4928210b28cc1a9386a92333c8c8763f0586d109385d95f4753588221110b83aad4bd4ed16268d1585)
(k 8 15 0x3c83d5aa39f4136f269b8f2cac60dccac652a23799460b18c88665151f42a31a19dc284945428937a292157a791481819792388f7a661051cfa8609d14a629274b235159b47afa9f0d479218a4930e5347633d82d53428ec4729650aae85ec12d97a2b473e90c26124a51247958fa093b11a772d850a4295ea381b18da22b186f370ef84ca4a2431bcdc2c16c90ca2130b426f68b0062fd290884c8a91634708a133196cf9b9162f150b))))
(br 160
(br 114
(k 8 16 0x8e193a89709958dc54b22ca28136f0b8068e5905d141cba229646f5a9d46f23b183c8885c14deb26e2bad54ada0ac662e19655308a476303f58c3478a95c090c9154c5705250ea153704cac0a8ba28562905d141cba05c1949088bcf2061e829286d1937934199b8f4154f5c1e8090c4a1297486f20c9cccc0e1290c0e22750940e933e0ac5c07158884a5d31a108e15378d4026e08f58943d050b)
(br 194
(br 190
(k 6 9 0x1d44c218571426c7d528daa7604c4e190855c1c6e10c94ba2af201e6db3c8c49454320fd2f)
(br 178
(k 3 7 0x1e61e23d218641a27)
(k 7 16 0x18ed74690cc602e35ae2604968261a264123d010280dae0fcc681e8fc808144c1a06832125bde0643d75048548eba0292a06a31483875131891c85169383ccba290d7902c1a4784cc70121472290d04c2c9f54374a86e4a18b6c9c16908162947093b03d431994040a0b0843f2de7a190423d151b91c390d092f)))
(br 190
(br 94
(k 7 15 0x6c94aa67e394f808ec1889e353e162c9bc16795703f050b01e6cd2d87cfc16d70182494722a0495c2a25330a62d6ba7c66b232494163915096542102c72b2128605c9b2e0aa74c6572cb785a3236a989126cb89d4ac8984cd21268c9c8ae7b398248d0a8c89519379cccc946d1b4ae148d4946f2206a02b314c884c9a5a43004912d630b2b)
(k 8 16 0x298122609a84cc13168ccac071d4072e81d085e61f94290c1fb992d2671d4621ea82a03a7dd5aaf21bcb215793083f4cc251658c86268b2de153303f4b21519804b4ac8703a542e210843dc271443518ac0fc8241c072b26456190287b8983f24c87e4121ef8e9e63566403d08edaa130f1198751f50798de1e219790bb1e330c86613518675c2ca3d32c50126c6a130b2d2b0846a72b4c3239108ab089f299082b2159096b))
(br 178
(br 94
(k 7 14 0x168392b0de5622a64561e2b201e6ca56ae25cac8a2a15cf65663759cc24519c98dd61080f3e56da764594de7a3687252572193aa54da1dc656320202564ae15219227a190f4064a0a3183cc1219228126e1f8e4c631aa51457378d15c994515d1a190a9584a47092d01e33209050125a8607bb6c12079b6c9d2b8f98240b227a1606634ca056331a72050d)
(br 74
(k 4 5 0x49752437428f4cc330d)
(br 184
(k 6 9 0x6a3c2635e3c531c894b42656c7034192b0368426048671c61068643e4cc6d87d456ea5927)
(k 7 16 0x5a0d0851e263d13c41a2941a0b8d2bb0c5700b0c94b4090b4851e26563787dde329a5367fe628798058f28407218a852cb8a488643e584ef553331402d5cdc15252d0954a071499a480b491389b164aecd2de29480c8e7786404ac120040a09c58f1243209c70da652b8581c32a113b6c12260a964b616b287a0a73057de2919330f7))))
(br 158
(k 7 14 0x2cac52850290d2a3363833078f0acba33c108616858cd14bc1908e025d1286e160a9663c0e5b864cc776216404160e416b26e0c82cc24d3988462865e124b9bc32590481490c0a3212312f27)
(br 162
(k 7 12 0x2d0bfc1ee1ee39e42b2def03dc0a4783dd438e79184b714390d0ba34879835e49f36c34161f52731446c784f5c3900894130b2d2b254edac30c28064323c4c3580969585a1c83d4ca1f758b083cc4e1a0b4acc32a320190c16059681c26358331a2d0d014051f506bc80f304f2c3e6190f727094d2273b09)
(br 186
(br 182
(k 7 13 0xa1913264263300a5ee192def07b3975e587c108ed96b2352382823a94a459239590c040a0d193ac6a63148dc478d0290d3e4c9685978b21a91c14ef168ed1e1632c143e251652eeb0b2fc5)
(k 8 16 0x235ae5d0390c916b89847b1359631a1a26864192c8dc8e165886968139105b220f963ac7bc0cac4340d5d12e096e0a64773590787be282d0fdc79da61c563a7c472ca7c3e5accc2b03f43ff156101c4a05494143dc5d1988e598d094b4ed9f6b1d60c967648e136b148681146495741b82f210c528e35079d621c7fbe0a9b9ec373da6bae5c2b218a47e21cdd65cca54e8b23307c9484a2c9c9588e5943190105472469e90c37218e67c191f83c94141484dd6e6190283205390d03c470dc8e5a56758dcfc3711c4b1a051646e472d290dc8e86165e3ac3c428d07c0e8e0b0521607593b))
(br 184
(k 5 10 0x15585348d1375885bc9d42b691c6f07ab6c162b59)
(br 64
(k 7 10 0x5bb8cac626107c167a1e9843cc33db02c1fa652c89a0b3d02c1fa651e87984d6a958f76c3dc1847aeb6f1848eeb650110c3e26d3a3d0121b29286e3d318a45a430b0ae693719866db3d052f)
(k 8 15 0x1f91902f55b626634ac07998b2cca19c701e6192b3f98ec0aa12d1a4a52a9940105abb683c3d4702d96b215834c2311904d8e31c050aa13302c0c0f2c83d41e6198c968593742828f43dfbc3d0ae21acb78211fb91a7e9d2b1bc42475293a631fc6a7cf59404761e8dc1f9630dd2ea529132294eab966353e430acc25a161b6b257348ccdc10ac842de33239de338d004673e7a0a1ae4e8cc9d30ed8db2f224bb8e3c040fcc890c2c5a56053c8c832eb3284302cf985ae72bf0d2f))))))))))
(br 165
(br 100
(br 103
(k 6 11 0xe442470fd050c0b9b4ca7e7b468cc8d639e49614176c82f0b0578d0b171321494333da39b84a4789)
(k 8 16 0x2b2d5ec2b19a14f6021984b26bc8cdec3a864ac5e3311c0692030e655f821b7995a2737709202433c817b53799492192b8d0bd9e01bbd9f16a13cbd83f167c68e7a20485d7a1ac49e5ec2f51a9bce606664390f0c943b8cc730c889d407ac4705cd611a11783e010f89043f18d00cdc6a4a0b914018648f1a5635eb0b35c020302c3c0b411aae80f20a1a84253725875374501707da86449650106e6f87a681f86431a85958c32b0d39))
(br 80
(br 94
(k 8 16 0xe66505c124744af47a4b83c7e23c49323fbd0fda26f721f86e16650f5be94d968837d1379f880c8d3bef8e73237864e67e820da64326a4a4b9be2cb7f0cee3f17234096fd37e5c823202497172b0987e4a77bd012324d452d4366f0e2086413f47e6162ada83c5cca0907e31a5aea83c64ac468d5123265df01256c36ccc9c86e0de6e453f0937c127a1cc948ac399eb1bf0e657580f1ea24191108a326f17011cc0c94365123202d73933234822f56f81b25008c5b6092481ebf4b3f2643bc6ce6410903e4a6918b6c5cfcdc01e3e04a09f9283f254b23c48191e92d8639257905)
(br 102
(k 7 12 0x45ec9a0642e1b07d77080f0c8492419113143fa2e02008e649c58f1243d448b889089e47ec3251f1638a497310e3601708d5d6c1190302419349045c921101ee1211248822f8a0a049cc09493b)
(k 8 14 0x1b4e4a3874b0a951da9ca1f04ac92770627725a4812373bc7146560ca4a843dd50174219066d5ab1e1d47e2bc5779dc96f20d824ec49638ecd56095808320f239044b3531cf23b255d030bd4a51a904211bcd4825ea061d4bd4ec46bbdbc2ba38707606ee09e61ee0c8849e76a8721c172ff772b0deea313992cec4b1dc7a4b1fdd5011321444d0927156a24a252c9912d271c2152c234226399d4960241c6f8e762247a9603ec96cf209f8e4f78aef7905)))
(br 120
(br 158
(k 5 9 0x957dda3c1e071c87a0ca280b8f070304b1e334c8123d2f05)
(k 8 16 0x478d86403818e4471e82a5a2444838e434031e84a430f8e416068da5eab088b6180819071b9330e02c320e5da1030dd12225d4620f31fb45a8c2680c1c86260a220c4ef1e13090ea77358ee47b53bc6a32732248a3d1bc7a0e4325031c872430d0de4abaf223914a33990c07a1c827ec3052517aafc053911532430b3b8251b9dc041639b450c7239872860a225a8340d6b08a5978ba250284c238081444198933))
(k 8 16 0x69b4f611462326384ed46d3db78ae9a026892e6f6f867a27b01371ddbe7b1fb0cc30b83c6f399f8644d8e0f48a3708b0e7e06a21f80c87011da18a361a347c22c3a14640342b7b446b164a519bce642c69346f39a349b4a1d49209088c98643b50fdb2032cb781f2228c86c869b0ed109ade7300c1a3319350718e3b1a82e668b0d29a8b0d071cc451901eb1b403255d0d20e4b2387c3dbf2e81f439f928286ab9935865a934325ec70325666020121e190b8bcad420f9cd2c34a10971c1a330539))))
(br 100
(br 175
(br 103
(k 5 8 0x318a6ae7b14d94293c9ed04104131a167b43618c32589)
(k 8 14 0x2ed90894c32c4af40fd2495e18de730306589c35ec5928357e21cac63890681fa19079fed40907e904324906b9856891bb786895904b22e05c6e4a4e335864a92ca0212452ee3f317e92f6c30564a2965430661a432348682bd2f4824a651946577290124b455a9466f32c4832b53285ef4733294b1ae8378d2eb64370f88931a860310f0c45469046520afcd26e6d7b1a8cf619de3d821b0acc11784a480924b3ceeb24104cd2b5573704e37209dc2e922495b294811091251e2b9b9040fc9b9a46a125208de8123509d461949114966d32b0f7c45c72b63059170da29fc6a41eb0b))
(br 180
(br 106
(k 6 13 0x412b52b1984fd487dd4820f1a9b5864e65035a32b22c6a4e79630eb423aadc12b52b23cf2a12739)
(br 126
(k 7 13 0x6d1aa35de318a5945e0242e1a83c3dc3efde236c68c469c98e3c111a8251ed65184ed487cf194fe350d51a7ba32f010e49209194daeb1c8241fb50a8d9e9e362648047e3904b58c639b50fc02092f0b)
(br 86
(k 6 12 0x1fa7e206111dec125094ca393082f30f70944a296a2cd1483de4e295d052d9631c9ec7e0a2f)
(k 8 16 0x2143da2af40a8517072c2234200a41b145d0a8c07bb7887e704bd3da7c723f02f785e6db0cb0abdef208faa4800de80b0f8ba290d84bc21685de2f61270523f26630d167b00916436503dc141f507b92a4adc1a9d6148a4322dde3ea4eb5cf07d452170263f2ef270880105de81a83d148216520528d0cbc35b06145239330904ec115d4a4167a48f6632f1b46d8d332502e92331782f2e8f805524eca20884ca6d0db42b5271accc252f0589))))
(br 120
(k 7 15 0x9cca735d17433048e4daeb3f04e655d794501137a49d4ca02b5370652522808cabb7a1761f1bb29b412a35a83c9624609add48f2725804a15a9e4e4340f06553d11c9b86f0786d244e2f3c92a181341369140f3681e7b01a08d420a180cdc9427eb09d8c2ce107964533f09809088fd84c411f97a186d258905)
(br 117
(k 7 13 0x1f124121e24829cd5480514630f06d5e3e028a41e824a3d8ac2b10436524a42a2414d424b0ca4c645028c6de591a83e82ca03e52693f824b28a1b1a821a28ad5c3c0943ca4020541390fc56bdeb)
(k 8 16 0x5627036090bb0514de750790d4c3a915ec7337afd7ac63f0e6575ea49648b0e351041e0b9365d6a73391d56a208d49d7aca3a8ca4fd6021f9ecbd8705c8ac607ce66f5abd84b412bc38962b1985c4ec61a012174913b1c584e1705c04c62494b2c2882171057a0fd61886c3496f00682331f12421adc3e4e933aa08d161808cc5d941b07da928c6653b894ec6508265017b0cb462928e24f2c61a496820bb2bad0e595f9f84a72c305)))))
(br 106
(k 7 14 0xca1a8cbd6630106419479a8f56a65072180f70a2b5c6a1f32ad4e43911cb6ca35050040a1b0781c42390dc86519c81d143903b98d4240317c84c3f22d87c0a3f625436350760827c339a101bef35a990c72c179750011913a28d57b120fad45e7315c6a41078281ad29540a5b270aa05275abac386d87104b60aa6474b)
(br 103
(br 102
(k 5 7 0x678fe59369f85e154b67e4e03c427e39093d1863f2589)
(k 8 16 0x1f944a65d403baa58d689188641356022a6a21fb2247f8a08a5a488e5b0c9249c2717c42296259891c3f1cc482534ba924de84110fe87e4d72388e5b3d4487a2586463129a031bd0c5912048f6ac4b11a311c4e258648f42492d4dc1924c4c88324b012213d21938308c684dc860911130ae6104ad46cca55b9406592b82c36af02c4a129213472212703c8e391084804c5fab3ef4136964424e9325436298788424fc36cb80cb20923ef9e8044335609413f61994091b8591ac311a82693f25364968d39432f))
(br 133
(k 7 13 0x94f675b18020318c067e7a1f99451144fd8c3f0309a2c7333679b80fd3280c3dc30199022c62f11445630319bc80f903f42f418d399284910b7ad4e66e1e49d6a7565431ae66438186563435d)
(br 97
(k 7 14 0x1320c86a092b85a8c6712208fc666f79126136f059e8730c83f4163f4143251cd46635e87a473d98c2d7e6e49ad412a307e63f3a8de2990b06d463519a12d433ab1eef1d48f271e8244c1a8845fa508bfdde321f25fa6832ef5ad19cde41c079d47509070cc795d00847090745002324507de8ea6f3787)
(k 8 16 0x2ac4bd52489ca309ce4ca6af5a68de511949a6f8f4304411d50e5244f862ac931eef13b186d19268824a63758653975cc8b539759944a4706527049f8cc9d60b129f83cf4773d8826d0792de83f119399bc3f34d32a1847108d4e612770ca4a9245372f03292378729a1ab9848320648e638f59b29bc9cbd13889982613999aa2728d34c613e18cc04010da037a371ccdf32792f87))))))))))))),
  (br 162
(br 126
(br 118
(k 6 10 0xd59c0f11eb8b4d11b8d4be430b10ca24a2a33a5c125b0786a031acb6092a878a8e80eb30e83a1f7f71)
(br 117
(k 7 14 0x34a6c3e0c98db43ba4c396b170c8a86b175703e24d3931ac904551c96cb26f11bf849a5c64826e0bd4fda6ce152d874d417ab398cfe0e9aa78b21f47859c10fcb42c9ff3e685e22c8fb399a07090aa274dab914b26e15cdd042aa4d8a9b170c9ad3ab52c94ae105d4b1ad1cd1501cde7720812b33583dccd3596c64544e984329315233503)
(br 119
(k 5 10 0x544104855c4de071cc74db5f006111d14c38a30f2280c5e241379945f1a8de2a391d2d)
(br 123
(br 106
(k 6 11 0x4532884820fb303d8c5907904a914908270438ed90f4a0f23274120f1088c82079958d6c0f0e81cce4315)
(k 7 16 0x1e1766844f603e34370f8444d9bb688566138799ea3173de18b24503ed55c07b581f6a2a0f83c2e465a63a3c2c8fc8a0f830f645309fd91a7e325ad19943a5a0e03d676a270885c037b5c58351e1934b4ce03f5ca3c333b187983182529a2d1d4f))
(br 112
(k 7 13 0x148d59c3460c9a29d53d9dc0c0183cdc2a70b3e182a0d1659c0ab781803208a59d341c2d3381d8c01b3803718f134e2b3154310e03148d59c088de4e088a6d5821f24d8f1682e0f6b8d4066f151d)
(br 114
(br 106
(k 5 11 0x28c53ce4c8e91e995f50c63508c6d1185e34a79c86148d4742a1f616c2a4617a1)
(br 88
(k 5 8 0x356707f26a3a0e08a1aad43e452323b0e2358c6f0c8a4294d1d53)
(br 165
(k 4 9 0xcd0b8659d060e237341e21e70e8329335)
(k 7 16 0x2e1f619088fc0f0b8845e2e20c85d3306371c49983296320c4c710ab6a08c187c57618786a32231547ab26384cee2fce3160c1c0c28c7e410314b8a1811148d41255031d15cb2430e81c6ace0390cce1d87))))
(br 111
(br 106
(k 4 7 0xde83151a2676c96a3d8c2901b6d42834d)
(br 100
(k 8 15 0xa9b46e0f1b2130a8e87c486284271e066704cfc019848497349a84235c5319f88c8061648a0fc31641fae0b819b9ae291a91a6e164dc2e3e27b1648a35030643cfc354382fae2185c0c5417a81b3c187e870fdfc6a528644ee68d42e2a061d1b2321ede3b4640c90f25b30e339e5b2c601bbc2147b8cf28d0197a81e0363b50dc2e1f99d1f1a0300cd5de8c21338213f7f148d4458f65)
(k 7 15 0x10b349a67190e8ce3183a42556699d32523bb168d4c1af54bdc2e5098aa14fb910d4dea8fb0b8fe64aa628fe8ca31a8a59c0c73a446ec62950b5cce1d4383a06518d4571c77132196717f91a7e418bfcfec71418668c830c8fe4d40c717394898e2150912f501b890e3a77138f)))
(br 105
(k 5 13 0xa72299608fc1a7b290fc523503216b829031ab38d10315)
(k 7 16 0x4d0a40c842081822b26e109bc32596b9a46f0b9461759a516444fc1f113434e20fc847ab2573d82c96d4c8416909b4dc1f861643426908fcb2a60b452421e356307f599085e347a0f1ecbd212303f0cc1570f5640f9c3145e39a21078225b0c9a85c0c54ce1f9652e190fcceb3035fc2f51f99c0c52e21543)))))))))
(br 106
(br 161
(k 6 11 0xd68b3fb04cd5d86c270486c1c51433654abb390130e7f708e836093580cf83a0ff0f9944f0d8a54c063b288360f015b004728315)
(br 186
(k 6 13 0x9f2a9f4390a90da9836351d45979cf84c458d4bcc266b073ebc8fa3e898fb7255349d872074f8215500e3921cb7d27)
(br 133
(k 6 13 0x1186c634f039446f5486c2e02334055b15c6cda037060f73cb1b05667c9e1370c0fce51370ab2ab5cf93ca2230d655278d8b452015b41)
(br 112
(k 6 8 0x518b9823660d58e2810536bcfaa0da040f55985f5e4390e982459c83ac1e71b3045e0c26f08a5963527)
(br 105
(k 6 13 0xe1da0c044cac503063b5081ee8f13bc803bea942e42390d919ce119ce0846172aa884e2a6658306027a1567c693085c54e2168d43629072cd0e293916c9a379348c76830141)
(br 98
(k 7 14 0x13e13567860d8d58c051e8de7f9ca3468fa8def0193a27c331d1a9914852ce5a9b93e368f4d13e6e670da3d8ca108e7c0bb096c58390c6312e7e636503ed32632f84e5f2f93b11efa6aa8cb41c67c301)
(br 91
(br 109
(k 5 7 0x26882db13b89165f60c199c389f98c2707e7)
(k 7 16 0xfe353f1f4b6421b1177a57370db07f87d679c1e07be8de6d95b3d8ae270785a5907a2cc6275b20cdafa6e2d906fa369676c4e7a41391d82e2331964ae11b49c544693089c4bac9ff6c2b9b734fe0f20b889a517d07))
(k 6 9 0x3383be86501e7004599d20cf8ca5b2c904e40829f354d071cd08fed7164fece2d1479c86439fce4144df0cce0fc15ae1abf8b30e0e16c0e6e4139a169))))))))
(br 118
(br 161
(k 5 7 0x587402004523ab665b140180965ac37063596406358d8256b4115)
(br 186
(k 7 12 0x881e1f7110e7cfa43904712d9543c5f148187cfa3a1059a35b30023a064f9b8e23e0e8a4c63f03bedc80307b83cab222f87dc41f2f8e83efa4a35c1c0b129ae0e55088a82137d987cb63a7d6907c1e5503dc3e0f2acf96aa94bad96a1f155021e0b7d27)
(br 151
(k 6 14 0x52695927c841e07adb1334ac9728234807d24222279a4699f930d22a9f1b036c6032893d6c5b0886d269f010b13d0fa80e0300d296e0c05008694b9e90bead49c0d8b4544e7d25)
(br 171
(k 6 11 0x1d0525f1d870430e010d57decc13804aa6a0621d72691380444c92aa1c02d61bbb02527c995cd62a00ad8b63596f4d544e1e2a8256b1b1f)
(k 8 14 0x3e8846b10aaa94fc360366a213f2c83c3546a9442062a3ea7c06021290c0f379a44a276daa8b9051341c861d358de6b251500706153881c84712756c25151b084369310c7d40f1f8acc4f320f10da0f71084366b1541af80de8b26f2d85927551f53e1f83874b666b8908cd0755c46da418be3a9f2127d061d6f010236208954f21ee231b022cd9316d9a55088d8a9e8112a8d89e69089089ecd6d9a5bc0b07b80d643f14ad871438a47413db348f8212a80ddc466695562de7482c863e592767)))))
(br 114
(br 161
(k 4 6 0x1d14805aa008540e155842a011983)
(br 186
(k 7 12 0xe202ba4033e7d00e3d134c9843489f29542f73786572b10ee1e2c209f287d054c8a5ce01551fb111c43210be88d7d3899c19138f1f432063e867a47d01d8632521a4642ca4c7d2f374a3d8e7ccf4627cef966987886437e9ae432a3ed1179)
(br 171
(k 7 15 0x16695c8b21f1d12828572d9643e0fe98e8af7225031543e9e20c6f58f5516cae2dcf9b8574fbc984854c030f60cce9f0260e831d011c4439f074040f15930533090804aaa583004d31113d55c44380461499540c44698315171263fa0a8b8d41e1f23)
(br 151
(k 7 14 0x1e45295d4c26698314b06c29f00e4300dc8ae5b530290e530280ab6d222426a84a4f0f107d76114199d3ec24380c070190d3c0a25791913ee5112d9a4195327ac83c149579c3205265ca55339a46761111f6ac9901403722c96caea616ca40a99698317)
(k 8 15 0x15051c506064f27c04351f42a14c1f4823670bc46a2a0a4183235334841d6f610de9e10a943e6f1d790302f72038e8460a11857a6648320c3ac20982e3b32037a08a4c5fd6aa0c012791e1f008e8a48702ba43f722ab2c3ed2220e87cd32642394aa0fb494c4526b24189f6100c9b79ce293b4c21d0099c44e916ca403062e668853ee70459b060f8e805696719d3e8301233d)))))
(br 110
(br 161
(k 8 15 0x691a4bed2e57e91fd0e531166e4d1f9499a572a81838633f9693c1f2b9540c2c278d8e8aa9d6689d28c7c1f86148395cb457e9279c8c2572f80836030dc3e0f1f81e1f03c3e9f86721d03663e92787e5f030b3a54c2fb18a472648d83c8202b609cb6576351837d217dacae270c80cf8018398c0b6d371c8059a35bfd280e2d008010027eabb9b22f3464390e8056cd2361fb5c5a2f80a8487208bd4aa06d6006c25b34d883c42bb08c9dad6551715)
(br 133
(k 7 12 0x16d92a510d5cdb861f80c113c8290d644b99e0f14cac932a503c50427e2aacbb8399a4d01806ae0b86c7eed36480d6c172d8b6270bcc8225b13bc97d658c00a1874f24f2f80c079680f8bca34454a5506cd67e06a30725c3a712941)
(br 111
(k 7 13 0xf3db5d9a09a68743f0b23f697706e7d3f0fd34a41e1b86e17079f938993f268981f9151f8e828210b864dc149bcb84f73759021692cbb8a41713084b2c5319387f7d0bce8a537413f0462909dc8824e1e5a2a87ec5a107e9f6a3339482fd1fcca44be3a265465ea4d1303)
(br 171
(k 5 11 0x4f39086171483c6a9e051d01877099b93c1327874be0616098a43d67a787e4d1d01)
(br 156
(k 8 15 0x2180d3c1fd189855a3290e8e73ff690a4b1184aaee8bb907c3ad22207ce252130e8024f0e8a81fe1f2ab2d561157044b6d236668741d112bb68a1ed2a80a1f01da83e370180f1b545ed83ed222b213c05d269002051d2a9a46dbc6907a8420895c04feeed7183c5dc0f134c58375b0f83e605213a5bc5b6900a42590dd6f8ec5ca2e16a53d214ad59206044841d1b0507ddb602462ec2934e9a6874a997669d23e0fb340cdb17b9543f0e955dca9b16d00ccd016f3348c3f5548aaa5cd5904239b11727)
(br 141
(br 105
(k 4 6 0x21338540dae1083d325f01)
(br 109
(k 5 10 0x231083ccd0a864460f10898b6030b8841e4e67a784f7cf29)
(k 7 16 0xbe02e5b9e7e7b118ab1a0abd27d1a9485b109484cdc9e0f6308d4211ba4a4261527818064fc3042ee272644c9e2c86446212901b38421480d9c773f0aa18ee670a86a6d079a23515e70500c0a01a7b8846a31693c23030b)))
(k 7 13 0x590bae5dc5910cb2eea12719d862b987424e218b216e7772d0285761842352d83ddc9c045915e840c1b1385cee4307882e0bb0a873c059ad3cc0081444c21713bb81663c1990057c4c16d8d6434b1ab9ec6916d365cc307934d3ce2b8b2b56797c23b62bb489ce40a03cda7202521221751e2a2f0cee3ba18c309ce56c1e59cf1ec295186f0cb209bc627c339794f)))))))
(br 112
(k 6 13 0xb618360e00e45192086d8754050587e4c6c33bc3c40f1070592d86fbed5167a29218880e4527981f96adaac59a7a4e17f87e5468f1146e8f8b79)
(br 109
(k 8 13 0x59147e43c4190feafa64361661eeb7219146436c20425b375e904193783a82c23f22445f2a30be63c1c3f61220af5727381673b91fb9916ca6216ab6cf44432ddc7e5ca20b2cde19611626f52748a33de07c645dcd6be03dd6d4a0fc83cd66c3218c8574b87b90df424110b9e939729936c32c22d85a995f10d442c211bd0c22a5b08a081d33de9057c612ff39b60fc82df45b4ca5c9a0b113d23)
(br 117
(k 7 12 0x8d0cbd0441b2bb089cdc139b9fd14825a3862c0dde8b20e2d964f4612d8f5323f64cd08881277271047a460a1bc8213904dc0e450b90d8477609166417f87f4444ea30444627a13d01c3a270903)
(br 111
(k 8 16 0x1bc4436170c9158412791523fb28cfdb3de670e9dc461b1468b791388c370f1e09c32451f103c3a6a39ad61cfe16b3222065cd46f20c915844e6e5a739c4e78f3078c61f14f70f412193e82259119e41e2a079fdc4fc0d8f4125ea07a09110bc7bb8e8b27f1c4fe7e374d051863f33b54f25a092687e0f26f383d049f83c9afa168149ae2520baf46e379e8249f32350cd5509e85c5404a35bce6051d0149a297111e2d6aa8d84f2091903)
(k 6 11 0xe7388f65a738ee0f018a9045a0a028b4063a04e1f906c8cf42343082649ccc6b5592d889b8280a02a090c5a451d9f))))))))))
(br 126
(br 186
(br 161
(k 6 13 0xc84e76548ec3b0b81928e886d1318321f648f88cb1a964740ca3b34540c59d6854ec6e160d054862505a54e4a607)
(br 133
(k 0 0 0x0)
(br 163
(k 6 16 0x8c2381b74b622ce064211503e70bc4948f0facd0e2f4153796d02b33f0b36c324a06d70bd225f409d8a474660d07f2a70314e069707864540c818ec741ae707)
(k 7 16 0x188d23b35a20666a04321708f39a30e0ea1c9544721f964b9599050c09c6a884a67178b44d120a185e23f1d030b18ad10f881999a628b1c190f98fec4451c524451b5a3030709416070441e46762383c861d0b3ba07a04e63a1fb88d0ece43391d8061f3070d15))))
(br 163
(br 119
(k 4 7 0x1ced7016d7151d2886b898a9448c1d27)
(k 7 16 0x318742a651ba0629418230a8188a8832274f00dd93b61557818b49e32338a22b5a2200c1eececd064826e4e02206ce3259c2a3a33c1826632d230b084210c83e5450612ea23283111051e3f2787006a71314627036701e5a29c644627038302632411d06826a327834cbce29c32065106b5ca76d823398654e062651111507))
(br 165
(br 174
(k 7 13 0xebd12d28a50b12e880b03dca96341128a0c032d4b51ed70685c1c0d3900c5a17258734476830bc482170316862a106a0ca30e7120c314eb3434e7744138b9cd113a43d15ca3482063b16858620b6682e3307c50c0c951c8359b9ce206b1441178968ec1c2d0b9296a0d390f)
(br 178
(br 145
(k 5 9 0x1666768882a503418418d33968a30e28965c4338b42dae30d1a5e1a4d39)
(k 8 16 0xa5d14699c59e18b38326a7834e4450fc5367e8d0ff5c4d0d1353c1cb30985facd599c20ff8d0f88aecd134d03882ce33a7858b64a19cb459710b2cfce1d6b9ae4a8e20c9a721d2198a0d27838943c2fa0f4cb24701c0712d28f883f2db342c3bad4fc7f60e6983466832db357647a58d13c2f1668598b0619d10222d35b142c326f41a08a283239bc840c0d17c5f41d49ae223a4d9be4830ca6ea4830c93dae220e2587))
(k 8 14 0x3340c390f1883451128ec0ee20e43c0bdd9739c722a8390839108e81c1ae6017bacdad3d48a0c3943894bd1d04c1cdd5c89472077103c2503c38d7bb2e54875ce3900c1c84642e48206b300c74ad2d0b0cdae21c4c7494b5085ac871904dae5b0647821b5569cc411084d6a320600e8f5c1c11c0e87b5a339d5aa10cc0a78d1472d96410a340f9d0e071288edd01e1c03819b8c81d12c38061d47ad5111)))
(br 161
(k 7 15 0x94760b09c130d7462e27070e53cb96687c26614d8af4d9bb340c1f7f13858c8163d02c7254a54b61a4e3184103070dc2c722549e0d439c94d6c5e0c1901eb6191c938390e56cb5522e3a0fd9a2e2a51e3f275685e1ca641adc1a30e0c2f0d1739dd20c3a3b05c9430b342c2b904b4946e8b8349e3d821645ca6253747)
(br 159
(k 7 16 0x1b3bad708c5b9563345ba8116b5c07d9185f64a48652864826ea9432461682e190648d4d0c2cc32469a436b834e46b94d8f9e0c60a68dd5d866d42fae5689c2ea6138e35a190ba18a51385cdacfce9e46a050608f74e217834fc2314b3a1b9d44762182341319699a7656a785afe16250fe7e0b6b9346bd688f9c1654cfe5a4f268c89e4d2907)
(br 169
(k 6 13 0x846621b5ce439595687217190723256ad91c8cd70688dce03288ec4a0708ce5cc13c649a722505a320e59370e502dd41)
(br 171
(k 6 13 0x5a5c64108e4060b11304a2171454c274795582170b034e7740ea78ec4a077104aaa374702357a889140908dc5d46c1032782e1b067a73)
(br 167
(k 8 15 0x690d0e1679d4c43438590c949ec86a6a22198d3c119ac088fd64dcb42973a0c4e170b54a461a3386f869e723b1fc4f16f385a0d832a52abb2c9fc5953278c8385e433381152aed521f191feb34635903f2e5711bf968ec2cb31688f552cc0e66217f0de190683a0d664f16a98217f2f842e601ca2fe3247290342e3fb0342e08864110ccd85c7d3252721d91e1c743b0c93c2d33858760d59dd)
(k 8 16 0x5c84745a85d8c3a0ea8a98e20e0b1282d0b00d2ed36ea55449b4a838340307e3f72c81c190c76418b42c4a5283e680c87ca54c863b0b4941a568341ccc2d91d4b060d1685983e720c9aa50b4641a0e3b210835ae78b6210880f625ad79ac6119172d02f5b294a9420fbdd418cd0ed990cb434e4648fdc0b0891822ae591f01646172ad280e320a503268360c3a1707216f7f)))))))))
(br 118
(br 186
(br 161
(k 6 11 0x3a42a7d167b2593e8e8159f408b23b2e0bcd73e815f27d028e00686b3814f8742c1d0742c7c9b07accc6c903a9b57648fc82150110d666328858c6b90f88e1f33649a4a295e9dd)
(br 160
(k 7 15 0x3dd20aec6291087802e921cbd185b3b874841e2d869189a918e2039c4c4d2429507cd8281d0103c52e2e94d03d020d03c472e4a9a5d20f7179dd3a07a74172c2a87ab6d49c2718a54b65756854568e8ce63010d055721d43dd03cd22903c423a38874946ae91f0d5a65b3480e572d9183a31218a858e206c6874710b15caa3102f2c9c0eb899dd20b1f47)
(br 169
(k 4 8 0x10fa0af40e25074aa813891c4a3115)
(k 8 16 0x18d1c024f85826050f82dc40e2387c744a3b546db0fb04e6f4702d6e041d2389c636f1c47e7c0b07995a3ea3111b0109f8dd9226e2181c0c1a4086e160f138ed8b51b11dc898ee0e20bb59f089198816430690ed7076900c3101808430318f4862030b21d651c5c91c62820f10fc0ed281122be430b1d0fc3a208fc0c6e4a2a038c4b60c4452e2c44c4a1d2f88e44aa076b41b022a07c741d0f8348c5db787cb64f3e1057cde0b471042aa7c34043e0bdd35))))
(br 182
(br 106
(k 6 10 0x1934ca0f15466fa54934337d1d19c8a2299c39ae9f07406d704d8c9afa71072183fd50fc9a676caf84c0383ed041d63388fe6468eea7ce25f2c701)
(br 194
(k 5 9 0xe9640e81735684611aaeb43253e48cc5f4360de02671f501eac97d2d98b755a1b65)
(br 90
(k 7 12 0x228421b239e87d4301814677a3f1156403668ad7d114828e6e19adedd3d08e5b379ebe8d59c238bcf4ae361607c367aad07a571b0b1d19c36ca10b341ee1b074da410d8f80c2086c15949538d9b5afa0f71)
(br 98
(k 8 16 0x22f49c44a019c41e0e0d4fa07232dc1e733eab9c43bc1875ba4707444116d8a5f4f407da446bba1ab347a431481df5941164a0808b265194fb5a95164c69503a1d9a1d04452027a41670c41e529f73c353e87c8cdd4f8448e731a99418c3a2f901039ebe87a8476e4205f34e2f3d1195cca3613ec3522d28630146adc185a59471b67a577d3731d222fa7d224648d880e65b6cfd225f7733)
(k 4 7 0x168a4d4ca450aa667a79)))))
(br 174
(br 106
(k 6 11 0x7e291981f3d325f4741a908cc2b0e319c407dbea0c2f9632f89b646768a4c71209f534741d17c906fa4738904a404830143a34bf83dc49b3383a420119be80126898823a691507)
(br 194
(k 7 11 0x19400be8866305b2e688436748b905712945a4a1d150217d0a9b7344d2cc39fc1788a87838ab389a734072117c3efe3889594360f950ab0998461314f90a705f47f4a87f6cdb5b9fdc622f711ad)
(br 202
(k 5 9 0x15add02c860712b295afe0db6c0d89cf83e5107a889e94add1a8f4c4070f)
(br 114
(k 7 14 0x661e4140613338cc54716e8624715db2543e18c167a690f4f2951f50cd31f1e983fb669adcb0179f62ab03f36b94e884c7077298be807b8cf8f2c9d1f708ef2339324cc417c99c4dc638874cef25e5687c635e225e9e4863bb553279079f)
(br 74
(k 6 12 0x2a7d0db0ab4620da7c6686d36c23ef1806c71f5cb5881ea627a199480206c2a0d85506de2c20082f3c6200a56b6f47709806bd14c18740bc73ddb)
(br 210
(k 6 11 0x194032696454be198225b0116cbe35088ade8650721802bf2a1f5847d01339b42a62438d4111f117c045f14b38ceb40399c1f79a4e9ba9d418883ecb6027a2d8227a951b)
(k 8 14 0x150d9ac2225016d2256ff0235a0896dba7e21ee0e8e33e7487c42b060e96846ccad375e506419e818b6111a4b75a3e5c96c5aad0f01fbd21b087f10fece99de433e9d699a058899cf5f45b07b34d207cbabc350ab081b790f8880fadb0845f46b0d91c970f0f845044701f3ec75e93ec22a09f26a3ee4111006420f5e87df4c41b04a1d5b1f19ac28e0fb35f47d238fa02621f78c62227a1ea0896c18a083a710597eb47d0780c1c545b66a555e2f98cef06489dc440763a44526321be8082a9f32904b6953e85a5fad03fa62032d9f53e113d67244be9f331f5)))))))
(k 7 12 0xb7451a8d271108a3db28a044454076511c0dad5b83a2387504444c89a044c89a05060c43038043a2a7a1a88e11156b01c4206808dc011b81c1b5611034212b8a35a226f3d01c865691cdc695cce89d071a5727a21ae4dc445405856d595f45b9e8ae69058f56c8e02d061f3d2bab40e226538d3aad15034ad06874552a65b51b))))
(br 114
(br 174
(br 106
(k 7 12 0x374fe059f18d56fa73b48dd02be8da411e8f82a1e6ebf85f2631f5a4821f351d1c5ce6db9ad40eb9be8ab208e8f8151c239a79d0e1a4d52a0f42238353287ded8e7cd01c8467423fe81d56b89a556630be0be949ba1d7391c50ee9baa59f73b283cfe0953)
(br 91
(br 186
(k 5 10 0xdd1f98cd21f07dba6a0f1340add71208ce58a395cd2109a50c950773)
(br 171
(k 4 7 0x3748e6e99c3a6d010883218ac572225321)
(br 156
(k 5 10 0x526b752e2d894ceca08d26e9cb9091c836536b1906111843ece0e81dce42cd69)
(k 7 16 0x71011099ccd4a8314701079b442739a9843380b2de81952e05950b9a66d6a32a0cd232a0cd25ef3afa1f98cd24227484054abf9b46a225ea54953f34e8c8423532b0838e74d0859a32010281d008bd34218d0f815f41f02b9c321e02b692e1d029a8017165ad))))
(br 111
(k 7 14 0x32652561c9a20c9a4207715bc830c81241e2c38a9cc6f3d1078a1e15a2242fe41ca81907cb38323a8335031fcde4b9a4826a04cfa0c2b4752e42321086a7f07a54bdc1d6f7d07f4de733fb887e8f019642e1bda63a4d019a8c51aa747f43c541403d3dcfe0a4d04c9bce135de7cce344147f07b981e354d0158e7d991d01)
(br 101
(k 7 13 0x16411091a4d41a1dba7e153753e666703c82711c48e424383c546ebb91cf2ce0a4192a7f20b899a3105894547167030bd770520ded0e20cbd8e7b6311ca69fd102a4147670107f0e531d)
(br 141
(k 7 13 0x1e9b4fa1501237a559c661d7d0f2476741874666a0e908b93f2e464b910b8874822a02c3efa7a061a9640f0f9846a03dc46a9ea661e9c43899cbddf4240f748d454144d0781468ccc199c834f842ceee1a8f4351ee696c1e8e3e82a7d5f71ab6d266985482214d1d01)
(k 7 16 0x11f74ca1f0787423844546b0e329294c019299c02738044a7e05f3e8d5323422011300f9cce832391ae72380c958c2988b7402368848e11631d0c7d22573875060867c211d4199c15a40e8fe6f5c9fb7c0c0a37d8cce02166e99d060891c0400cfa0ccf92044ce9f0121413d))))))
(br 134
(br 156
(k 6 12 0x33904151e01018880e0b00874adb701c020b1b61eb5a22fa0040141019f4460c0b00ba40b47804d2e91115004068e00e110300814523a6709)
(k 8 14 0xe9418740e2a81d04b28a059a4b1411babc54070ab280b153282ae20345604228180452051dad0e33faab2551e47b7a94013791cded4013887483071701c3a6d110594a9d15c8e6e1d0695193c3d6b444349b8b8d20b45150140e0b657d05b2feb04a54b5a3683c1c338041cd40705b28822a05ba42a03e60c0514670a8c73c818390c9e41828ce028137190163aad0040e3202c0c1a013a4162e0e9153601191500e326a00834d28f7109))
(br 110
(k 7 14 0x152dea6405ac9bb683b80de80259370f065f46f30af59401028065c8043a0ae9bd150045337086a60b0a405943b808780601154110200859a4540134ba5bc2380a09e9d203017839a0c9946357208083a3bb1404066602cc6ae05ac9a4dc01748aa289951a98543b8f4cc0f210f413348c9f4dc2a0a0c68d32130307)
(br 102
(k 7 12 0xfcc32748141a3f6479dc4ccf06e084a56904125200934060e07da34068627a8435c401268a432229cc191561002ff3c626a3453820c9fc440103fb1e7705131d0ae41329a43a7498cfd141d009e8e330a980406130ea181f68f6386ee83f05218da43870fc33d22683452030767)
(br 190
(k 7 14 0x3104862aa1e9564c1fad0322a092b412fa0a9ef68fd8196e9bcb6120f13e8dd2d8a9e8fa410c5ba2a1b9f42a7a084b62a13ca36dcafa6d34c8e6910a9454154ba08c6b44c14a7a1fad7d0dd5a1c41402e9973a40220894d26ea50b02c0243dd0c464578c99188555a3d1f42aad1e97da842049a5b6025bdbab5e53756b365e90464543e7f61)
(k 8 16 0x1d2089b0501932165ef49d20d2aee9ba322a733f99a15652289e4722b6c3beeb1c3ec048de8d8e3231c9ec61b93d0c0a3881435f405279caed0d81014ca1b9883f6c10d4c88ac342b5ab3b46d8a9cd856a0482bc647da8dd0f16d83467651e9b62a11ef40b31ab854e213da1cb328f1327b6c3dca51f8dcce1b868e27309ab7d186e7016681d45091b841cf670c4c20922afa812fa164dcde41308a8c81ee06a65fc47a01a99e37f17f91bc47a0d7f32641a190f906e0a3f6148f532274210d6a6777012ce370a97c81f14333e283e4ed8f01eebfe0f999812f))))))
(br 119
(k 0 0 0x0)
(br 134
(br 117
(k 8 15 0xe825320a83f5a0ae2e2a654107e8f598a84a1812be0547b0622946b3193e85e2b31c8aa1f481d0a9642711964de7a353f04c570aa2cc81d153f8d546be026366f3d2e454fa1fa3c2a8a860605f3d5ec30e8122a0aa0815839908adb153e91c8b419c9bec65baec8e827a11d04413d02e00d5e2e2b221d0262f068a56bf8ce83355f010011fb788cda1b2c91cf43f0e91c1b65410488e40a5d04d4140b86c2a8a0aa0a78278a8d4631a93df48a0219cd4354f2f81814358307)
(br 112
(k 7 16 0xe8030cbe8b26f6543208822a22c38063680d9ccd4b934060b99884ce018b4ceae657d03dae03088062e2a0ab8806c3b5d34de051d072943a078386eda038742e8a03b3cd437218de0f0b839fcda06232831745570c686070ea0837b50b6320f568b8a8094a573f964da2b965146a15e9)
(br 127
(k 6 13 0x2a5a8a311a436470fdf418b1b68d44680c8e8a6f0d9b55c3180c035b23a280adab23e8d48c692351454294fc02da6f0d88c8e153d83)
(br 111
(br 105
(k 6 10 0x2d0cc1a91098b4be0215df41a011f43ca4078485e22118be9067a41a28a40c5080c441a189a4323d7d05)
(br 165
(k 6 11 0x1721e5c83cd4876db0c9a350d06419b92f934043f0d83746468d5a6de38a6899111185e0c3206260080c128a0fc50ed73f0b914350d69)
(k 8 15 0x8a35114b4350b818826d1a85c441489c260a0997c0c078fc402569e40cda006dd144c2fa28b8276a652d009033532b38c82620d2e7e0a7375c35118cd348a0f0d0ca1b8fc65cfc172ba2813232b879680c85e8c4c27118f41bae6703226452d010dc7e23288c66014f726866230f051926dd2b78290d0fc5f28d338cc4c2e4611eade6e330099d5c2559a9b529b91a7e01338cc4c2e3206fa668a49a0f0029a6f572541e63988c9a466934040a033d71)))
(k 8 15 0x430e97c6d2b90446209e9488a2ff13532d71fadc47824cd19687d11b499c2315a233f6d2083c349186c820f5b08c1efa5203d6c3d7d048fa653f21a28ca23d908a4107ad87b0646a0df474208e9146e0f150d09cfe0f0fe6d0794c1864292688c298309c65f45a26ab41e41048647407875b62d5b0b87afa14786431f97e0c2d8b968bb2b8b8e8c82514190b63209451501)))))
(br 174
(br 106
(br 123
(br 165
(k 3 4 0x37474d271)
(br 189
(k 4 8 0x1f57284c9d9951ba71ad2dbf86c826d)
(br 105
(k 6 9 0x2d0bdf6b40796df424212d8b67d084b67dab3f36d26e27a2c83ce66d6315a27dd2d87ce60f41)
(k 7 16 0x3e966559c0e411bafe653e8c718ae5fce65ca74b6ca568253a957d3683cb2e216afe730cfbaca9d1c5b76ce513ae412b60c7045efa7e3745aca0f10df4dac621a0948c6a52d814b18fd941fa94c5ff74ab318fdf4dd41d9))))
(br 111
(k 7 11 0x27319d944d0e9a9fc953fa1c6a3f8d79c871ac1d28024d399fc1ee2024d4520fca46a9a188e24d130d47471559480866670080226048044252c6fa1a85a3983cbe4d010d80203269a899920c4050474876915)
(br 120
(k 8 15 0x6cbe8486c36ee91ca642150b621536c9fc8e239ab381fd0a3c8f17c83ec4dc45b23a98287d079b4093386f641b36a3f3a1c952573482472d572db4e91c6c66b269433dd07c48594e60f530426d1335630b33f8b4fd1e15131b441328841e6ddd239fd4d0cbd0a9c4821c282f6178c48ec6189fcff646f239a24165399b41ea6021fc3e472107b8ae1f1b0fc1e17c80de8540f0d8d40f1a87a8cc2a3e8546ad2121a9cf24091b5362a5b1089a0253411d)
(k 6 16 0x194fe353e84734b24b25309e083ec7a6d2f8fe59369fe6865c3052473d631946a6f33f0e8d8543ea0c5ac631b646d53149f854831d01))))
(br 171
(k 5 8 0x3078382c0203ee405313491c5c730c43ecb6e53)
(k 8 15 0xe4171cbe9941e619a4193904ca62965078d57c35328ca9503e4da6a0f14808160119c0263348a4d41e65cd0fbd26611c3a6a03210041e028d41eee01805c435190e8ade87d0884c33be8d61ca49507ad4533f83c5c774389968b21d0d454174a8d8f2660a07e2633084662efa084c5fc2a350307274694ff64a544aa959a061f374e2627d06d9a3ea18802018d8e8627d292f3b8d2db1888da80fb030080a9e203ec376ae317fa64440d8282e84008597898e917908ccdb14808e419899d372db23d881111d8484e75291f356a6205875562ddc8b7b6691b173d)))
(br 102
(k 7 14 0x261bb0437348548b1622b9714c5bd032af2aa28ae6e1fde87b81e2af2280e8be5398798c50f727cf03f039683e6c516133ba8c392c4339e3fc1613a4e20080e7542050040b9e46a18ee7e073d2f42a0e8a58277390a4ee13075f)
(br 111
(k 7 12 0x1f48b3b83667d70b2ceb562a2e8d4c209b8842a0e8d83f77619edbd4371086c2b4620844d2370a86c4c141b1f8956d3f86d645332a09ae2a2989c3c8b31b14fa15452d01bef358a5469a149158ca33da348b161a114fa15b1055576a2935a8ca3c503)
(br 171
(k 6 14 0x87502528024d218765c455708a3ea1ac045a1e2314093ebc22b7c8fd3a7a408a9c83e2590fcee13012758aa109968373d0a818869e160a8dc143753)
(br 161
(k 8 14 0x18c02d12742d40802be5f6af392dcc22197d027209858765c012bce48d1896e5cf40b0c6a90b3712ec629010e8c68109df49b13ad8865f19395707e1f0fd6c3272530ae5e2d318a9015b0c85b28578658c772901bd0fe870ffa4e43625d361b2af48c6161d0b52aa3391923ac836430641b3745e386b6726e96c2c4f0daa475a46f9019a41e20580dd239192f4065f8123406e93f15)
(br 156
(br 173
(k 4 8 0x2acd0087e623a740ac669e900c02163f)
(k 7 16 0x3e9b66b884416ab09e521d09d784eaedb1c416575b045b6b201687816df196da44d96d1a0321859c4e93f0283a0b27ba604b521d4a6243adb48a902051f9a5f4078ac502ae695297a211547))
(k 7 12 0x164dc5795579bc8e086630581564ddb4370dd6417252726e32af0f00221032970581564ddb6f4034b6732abd6512a9717d8c9943351ef53a059bab8721afa7482cdb35c087e8102bb8164306a78168d473a416056900c4705204623f0cf493c011dbd15))))))))))))),
  (br 123
(br 110
(k 7 16 0x6845823093442731ccfe1ff16e08fe1d0ff85427188fd8fe310a909cc342246158748a1e8342d06959a43a150b514bf419546154d5498c05020506964c4655885a33450a8af143053a2735af8a4660267168141ae61f8c4739d2317)
(br 106
(k 8 15 0x742a3d0d9a55a0c87cd25e06c3ebb5f10963262daa43eca4087d3e574527cd49c2289cbf49f62e048328150979627b178f46a3eeb706704ac5516a0402eccf8b2053daa4f4ce548b43eae27caaed13d58c93cce87d846d82179aa462812a87ec12d2c9cc5c1f0a9653e129624cbe2fea82739e38b6175feda113a653f85584e6210e94ab74e8ff84e0f0bc3a3e7f0bc983fe1531190c45e27398c696a105fb20a688ecf8962b148df2bbcb3c57c71d2d23)
(br 146
(br 112
(k 6 10 0x89e82233308d801bb40938ae5b2fc8b6931123568ce291ec5293183beceba2b446668b17a05348163102ce633f1f)
(br 187
(k 0 0 0x0)
(k 7 16 0xb8099133d988b1622cce139dc53225e810505d1e116a84b91a319e7b4d012771388ecc238f08c5e44d93de8999478e27b8762c1f935a21fe9f888aa95c89caa2e198fe63e44d9268462e8f1d2f0122cc6330e8661d053ccf845335d)))
(k 8 16 0x154f829e13db3e2c5a04f66a11d478af25d5e4e10a748d74f65a429ee2c26b662c15e46facc74231381ebe0a688b4ce16792f08c222d01f967b2f40a7859d9689345f274fc0b227188c1e522d0102f225185c96ce0fcc5f67114e7670a246cc91672f1d268ce7b408961740afae80796644221909274b2af0788cd69612c4722111ac645c91689ec9a8f0746cb7db1447224d688b84d910f2f05c963da68f7a25a689eedc04b74089d822308c1e554b4f2b2dd02276088c599ecce1d850541e590117848027b005bec3580e288c912f1733))))
(br 133
(br 159
(k 6 12 0x1a2f0995202550291f89c18ab498d8cc423f00868af5587e7462630c64c95215123518292a98c6605830c26681126c2ab1b188da42418ccc23155510c6a9012a8ba01212b17)
(br 161
(k 0 0 0x0)
(br 110
(k 3 3 0x18c0d0523)
(br 155
(k 7 12 0x498496231984d109192c343306958221b2391eba290035fa7e8bd5cf611a3b1842088d92c699846c11212318436330c88c24154411d8c3310828683a04869752e7c3087e1d111b5680a510691847632b4f)
(k 8 15 0x568449e56844a908a7a8083a812e8346c06aeaa85d3e011408d98a771199806253d3e008cc1b230b8c2aaa20a489aa7b2d06922be1787c4aa184fd0c2ba9424362301512cd1e1ac46112f1ec34067c0922c5a0d551385f030f89085f111189c05745f218fd9e2317c24210d89837020fcbc348106805742106c4621d3284aa1f88b0812170848dbd441440af8342f512eb1a58460da8a7c2100ae8be0d2e836af51056d)))))
(br 121
(br 178
(k 7 16 0x28422a9114043a090c8ca092d1557e010daac4716458a8462b84636fe45048541f9ec14c6078ab88c36ae4ae0a2a05848122d1b4b328988a572589c551e8242a0a63169941916918682abf89d0e6304cd2ca45048569ccc69939ed82090d85604015b98d3a65034ae3318aa83e12368349a01152b)
(br 154
(br 106
(k 5 9 0x8402151680a551545ace01272a53ac92b9749d050ff848631ff17c9a27051b)
(br 103
(k 6 10 0x48a644c1f9dbc827210fc242b028b1224d3b519220fb3dbc9229f0a8c63f3d84898272102c242b0366548b418919ac4e42551ac462b421b)
(k 7 16 0xb32b8e87f167b0453cba1759f248b27aa857548e93d162a3d9161331011523a012e848b4360fe855673107ebeed50d9eecc1384484113589c04aa1b6d16b1863149ac84aa05a7424bb1b1ff)))
(br 186
(k 6 13 0xb92a49c225486422562a4ac76620a92734b7bb38f8572b0b53e461a04c343b312a4af0e055c8a8aeb91d976b32e87c5ac954a74b30f958ee1d142b2fcc4050d1ff)
(br 190
(k 6 11 0xbb09f761f1b569a4621dc4c9c631e87fd6e1085604210a899584e6b3b23c1ffbb188213103fd763e1096f243d41f56db85669e323)
(k 8 15 0x13192052a9883e57189a862b92e462aa1310b287ea5745190d4355fb028fe42bfad1021a360c832910ddb91e991dc083fe455683fe361b561aa1b1f5910c8b542570ffc1b5d8faa86043306c67036e1e8369082842ce3331898e35b90afe04aa7606626008cc5b6f92194527b0c89adc84aa56156c4764b86aae33a74586939c62ff00256052d0842a13cfff8e840f50f87fd42029698cec639f16c5a0ca7cbee9d21cc6052d0ffe48b33bbf13e1931210ddb81b1f2ba74d22b99d3a691e9b43119d92e31f348ac38262165234952b8e8ff8598ff8c836210e9a67c5ac6138c4d215050d23)))))
(br 137
(br 178
(k 4 7 0xa2b9058ba3d05a1c54e67f)
(br 182
(k 4 8 0x5d0d02e9c1fb382cecd4e21bcbe1a7a6d)
(br 186
(k 5 6 0x51058743fe0367c2291230d43fe4307fc0243ad3b)
(k 7 16 0xb353f87fc6b56d589e011d944444f508740f18c186d1d339c4ec4f0ff83ff4e3bb707fcba1761cf418b898d0d440c9a59da283599ec6d9f345667b1ff1493e3b4311c7b1d278f652ba1884c52020ff9b40229630d23))))
(br 117
(br 165
(k 7 11 0xd24f0265e114b13c02435108e13430093e9c69698a22f432305c47061e9d89d090b57c7e34ac55232562473aad892a9a8d3113093c46024d65e1111a5822230bd1ec2a225896be3d3b05)
(br 186
(k 7 12 0x8ec5ab6538bc764e538ed54189849c033443c3b315b0894e3b55050a58d2c690ce5e13271a48c472b8b42f168659cac1391c62ce5d01e525f1782d38ee5711a88c66703ec5a5131959d9a8a22b2fbaec2b0f1891229031d8ff8ae8953a7c765145)
(br 172
(k 7 16 0x4c498e84c9e5ec20e93c0fb9afbc5e2622d504c9e13a0a3513d36a9186ad22b88c2f899e9b49c8a17f549e8102e0a1f2f1a43e26454b01121c78961e170518cf681218062c010e84cc6452442652142520b3232a1979122921a7d38e35b9187a57008b40623178333c69498448c6949954da2e4b12d0c136aa04132f8912c2e831848cf4034551)
(k 8 15 0x313270445ab7230064ebb0445b5a0891c485e6b3545e22233185a2f3588c220a9611e1365d1176c613a4d9cd48925944761dd982a7a8d6ab0f55a2f8908912311580a7a9601e0a013392cbc895bd3896762b47a0c9cc7194bc2b2d0184b2f44944145d54328d5be08a9c4613a587aa31ec605622238c48c5f19259ac8925ae8ff846278b57594110d6264e5bc997c07c27a6bb2789356729c13232887e5f4b0b40fedd9a64b0312ecd9c358643d6693018905c9))))
(br 113
(br 165
(k 7 15 0x23dcda23bd896b902e5651419798912b2582f729a1f995a8e3e2024ae4c0c170488e7b3491823548c412f65f40a586846810494e7911a5968460908d263e6d3b12d02194f08e9d3d9a434220b42246ad8911c3a126a02459bca84da2296074f63b4b10d448c23048695a93048c2224eb6c4a0c1f99ad2c51af0d874896d1705)
(br 186
(k 7 16 0x1d83e10afb8443e22d2e6a410844ab0e052f78d0844e9d324067b05770ad4e6113902761396d785b97c5e5ca8906969edda1123145473e96069a48d29d8cf6ee0f9ec1a3a37baa40d7b034bd4d21d11cd2011db1958ce054e9eca4d44754b24c92594634c9148e8065c87d1cc716d9b19ed1408c35ec511d8cc1a29030622b0eb39ec7b0dc91ff)
(br 178
(br 172
(k 5 10 0x454e1a55f4e61088f5442fd6280c5b060e914cc4b23)
(br 200
(k 5 9 0x1560308a8807068915856835585b2e1a1178c067333)
(k 6 16 0x7b018fe40698c150e663198e33652bd2e115588d16810f446a151418cc1437b8f89b61c83228a4560617d8f46623418684611c18cd020d2d21)))
(br 154
(k 7 15 0x338222d210565ee97554f85115a0484f40d29c763e223414f6638f0863d3b2f8c65a0d672727c22168459c0d3da453e2debc1a5a07dde4a22242461344f710ff814ce7b318068f16afbc85b4e25d3e4f025588d44811381e6272897c5a8111ce9a43e1a362741a2d23034c64e2f8b5ac511101)
(br 182
(k 6 15 0x76ce296395876538859c03029e45a668f0dc080a031b4f21a8447a612a8cc9a0b1e40814062d6714802999aa5c7a361980c494e8116a5ca7331ea2cc910804365f230d)
(k 8 13 0xcc9e7313c66310cd44655a2046c321a1fc8466010044533190cc56d60e914af4cb48ddb85622adccc2b671488a29011e8675500a4c159ad55276f5a499a48a13cbf5e22b5a4c3ec237120293c16e7db9440c9593c8e9d348680a4f01476a24e8b42b0fb99db92a9d4986e489eb72883404935b8930d4f01b3a8e691b19431cf10619311fda54434a74621d2fc18621b19168690918321f71c6dcc9812881b35a70db5e932324cda1ff13d9caa278d8fe6d018911))))))
(br 135
(br 118
(k 6 12 0xa23f088ae6b1182f033d2108cfe660f988cd600c9c467a65089460d28aa81a233305011135192cf42c9ad2d7c4b118680846050f8a80601964744faf834b2022a8f9a61f1509)
(br 120
(k 7 12 0x9c467e83198121519c483f09ec80d12335f0967e1a06846019e9b41f6420348c54511b01a2a124884d9e81448363c27048bc1a66862385ed514444469601b3c0a0f44938c50609c12234b0d01)
(br 112
(k 7 10 0x1121498aafe1546c68a7f95c852c089086c7b2384d945109bf822550da5a180d2f769926110356e467a11bf8aa0f04c0c1a960a04624268332846fe0889c46054b010a20d2308d2c2308d2c04045441a464b0515)
(br 114
(k 7 14 0x1b3f30fe6d2fb19a5c2a7ee26dc89629069b4feae05c627b153fb786d3fabb84153fdc82619c7e0696653d9fd841080dbe3314dce98da7f096ce331f97846d50d9fc0cfcc7f03e2a7f2f06b7a18460273cae7711a58931b7f1d06c46268374c035083584268845c471b11b283c05c4669931b7f1ec136f700c9ab96ce98a82e7f6f05)
(k 7 16 0x9d1889d5a112ed52114f50b554bb4eaa4540bdda9429972d844bf4b219c0c4b049cdec177f24c4eda591b4fe6b0c92c2e112cb14125fa7ee0685ce65b955fcd52f834552d4b0c22e0b888a8255c1fbadd3a2e39938240b8c4556e0919b90a98f24d52112a8b834622a7b05dfc18c8954f5bc1099c0c1a19a1823135b8342e0f0103423011583)))))
(br 109
(k 8 16 0x2ad455a6b1ac4d6e090251409272749dd90f9b252c4b1383fd520a812517b9fb12ca20ff33a763dc0ab3e482613a5b69f880f645064e07dcacdaa7110fd6e350a9b48c4c3b08a7d2c1491865441db057ca2088996424c40629613138253f43f936ce864ac599f08c96a31e3d93c0a9142411189acd52d4ea5adcac228ae2b1a1d2589815096084cccdf1f8a4867b0ac8629675109e0c0c1a9bcda3b4f9381916a7cd42a126491c7a15369184229294129d238c48c471493a5868421fba74c2961faa751408b6abc322a5911c0aa524cf4e6089ecb296455117)
(br 178
(k 4 8 0x1c24718582ce33884fcc0d6d084daae0551)
(br 186
(k 5 10 0xaa2b90805d35995c3e2a11c0ba6c9353247ee8a0848c2b86a5cf83e57259cc6a4551)
(k 7 16 0xda26b70795c84aa0d2707aaf212b8aad6962b45466212303e2a35368426d81110461a1dc08441f478522b0306a5a790213068ed4e110d4da46150dc1813184421a462f8461a973e10864150dd38421b4b06967028a86c1f2b86db409a0c144b57212351))))))))))),
  (br 155
(br 154
(br 173
(k 7 11 0xaa0192811728a956141a03c52ec211210bc4aa601dfc4a538c702e5852144aa692055acb6a54a9a436b9614449f396942202aed92a5533d909186f705976070a205170bca0d1ca9106974437792289745d7b2dc144aa65909)
(br 117
(k 7 12 0xc52ed60900e556b2b9526b08c78c5fc2b11aad5e02b7e8fd51c1dbfdd81123054aa396b2ec24370a06cae18b48762f557f04c0e5f17a38130a061591c6f9354eaa128e50a1d894166ca713090948ec902462af133855e9aa75b0f)
(br 175
(k 3 4 0x32e99c0305)
(br 201
(k 7 14 0x13ca27e268384f0b636313b358297c747f08c624a8fc3414e4051faec9469089b40514caae89e2d5d8b66169a6c44614d84c424d084720a46204e42a1334c85ac8b31a7c268104eec6c2a87984356136ad0236029186c290a55079ac52a32614c95daf18872b14a91872132e928783a0d8687b1d045a60aa2248d636119ac7f242c95d046112482c283f052553)
(br 103
(k 8 16 0x15cb653b2c1e61472c1e66149af188629b5b9361e62ae594e0181c3ce555212012311087fca92acb13d6c3c8c5d278880e4aaeb58362326c24d6038fcaa152488c23088fdc2b667ea27442461da49549b09312bcd94d84826461e2447ef21f898791fc8c081842152046c1b1091936121b0a1ac12231fad993e628f178a7309e5ac12230d08c1e61e72428fc1d4f98c723f31478c6151f81803090f03caeb64a27cbb964d83cc514f9096c22234901feab95184473a571556c6c12a153e7e601a6cb6c25f0901255854f8bc4a5b6b53)
(k 7 13 0x8d5ea95d01aba914fa998e672ea2c230486c293c723b9741ecda52baa6599b4090db1d165d29850af04a4846141c5d00c749409ba7b3068e821b3072e93614e4368a4b36785388064a12c5879851d80d742486c130a14ae4b21e03071663a2b390539f6b1889f85149741e46090dcb5f))))))
(br 186
(br 180
(k 6 13 0x168792a6b6582f9b649ff8180b3754dc91cb7358bec0e99a88033308aea98114aa98948e92178545225039880785298bca2560d10aa9371c80f07288bcac160341c5e6247a7)
(br 173
(k 6 13 0x2546e044ec854080cee5d0ea4834c46117992373b3254494310685a6e7b179596e31569ada41d40b253e37cacc5e2c95d2cc0b0a2553)
(br 117
(k 6 11 0x1c218ad97552288b57631470af2903a38943b2b0f0112f4088e252d49288d2b9189d85a512b370946209dd83c4928a38186e27c8cd6a93103c6ea92b85)
(br 103
(br 134
(k 4 8 0x3a25615761fe07998964d247)
(k 6 16 0x9b07adec40777119461e64fc08bd96019740e394fa049b0197c493e262aa048e08b085b53129ba88cb9f0d1a5ca1b022466b18c2894252a9a41891879cd9d8624759))
(k 7 13 0x34060f0e974072ea55c41b35aa40d3101e52570a18e14f65d148bc6e079242d3b032505d2695c28dc4a722e8953e0d530b5462f4284c18c280c03078e8060f5d3b03c52532c974acc14f87cc3412655760f1583974a6248ae14729a00c3ed3e2f51cb)))))
(br 134
(br 175
(k 4 6 0xa2288e8264903d440e1689)
(br 117
(k 6 10 0x233586c6b2d898e11ba904c9e3b7f09e45dbd18326b0dc081967066fc2a478d8144e142a9481c722788d56551c97c145e490f)
(br 123
(k 5 11 0x42c5a0c5e622b107023a6911a2415c2a07168e8c464194a8b48c47a04150636690d)
(br 121
(br 106
(k 5 8 0xe574089e660ea3502360d9e8a92b254747a1bab12a322d23)
(k 7 16 0x33a78740225277318b278b431168ac0fd31a7dbd186216958f4650c8d874050dbb41b1903cb48c0f4363f9126838a46663338c6b9478cc14029fa8e92223378421d718c988889829099df84760297cde3acf81))
(k 7 11 0x8c36a20640f1891a79f81b249d80d3da0c6c32114f06f058f0683d447405254a41e0ec1a6b370786d34b3338a42124878e8385a0d13c230d16ca89e2d0f0ec07e86a04a4fe511dbf)))))
(br 158
(br 114
(k 7 16 0x2920cbd8c3d948e8942a4232e7e5b079367b1d052a34d1f83c0f1d7115e9d1fc454cd2475d0381e161f96c1e1d250503f6f8f4443f4d8da554c523fa54520f1d0742ca31486e295183f7c940b0a6591905efa38181d535f81c4a9e12ab4bf2e8943a22233b)
(br 90
(k 7 13 0x1de544f90d48952da98b63a4f1b13c068518d687ea57ca82aaf31190beba4f0dc2caf8511044ec0b2993cbcaf1c81bbb078588e0283c069aba9f890f44d8788f43d5222fc9540b2e8fb916be2364ca7c6e29608f6bc1d37a0c1656769885631adb7)
(k 8 14 0x2d8bf5e76d683ee221293c6433a797c1956969585d051480c9e5383044ec531d93cbc5694cb42345998692d0754e0c230d8c4ec3b278b43bcb0ac76de214cc76ca1b8c49b2b0b458422986e6e0f040f355ac44a610b46176998a63183af016bba6a2c3fc57c18b4847761ada32ad5e331d88db8035d1784f035d82d691593cdc0a0f0b0578f2dafb8ff761f96cdc1e2b9a4223484495570cef819283a0a14d33519ec146e9e7234844b68e0d8bf5e2a6755e321118c23054f1bebe0517406325b255389)))
(br 174
(br 114
(k 7 16 0xc292525422a647395061e5d08e0f196ab30adca54cb927556a61a3206cf88e531114e0c6c2e80cca6f41a9e4807993c6c2931ca83f0531974454c84129743c540f298a60f4d14e0c760bbf)
(br 106
(k 7 13 0x4f0fe9a03071bd6e41935263616908e8b301ca83d7401484935b9846e7c1941a78362164aea98691883974673d8ae19072eca8ba1e14a9df8423b4a86c3f0653cb31d6703a3617a874541427accda3236ace7d8c673196c29b21d13cf62b188b41b16c183a2b5f7f13c3b0a1fc47e9ca8e93c140541879c883bf47)
(k 8 15 0x227f1ac22b1bb38e548e0f00f585078a884c41d2143a9a0b0183efc13f4f6912b9bc0c5a0e1d0294e0c329341c3a711282d06532b04a83c1c4c0c9e348c4260a5303f5611b648857e5f8784205313b2445a194181e29638ec6683c114d060b132bb71753e07414bb2a278783f1487e111b03c5414149983d96152548e55878c9c21b0a82819281f8d829929e26ae8110521530bb1b05149269d27526361e160fc9a1d053989)))
(br 118
(k 2 3 0xbca2ad)
(br 126
(k 5 14 0x8e220dc8e711c894456e0f569683310aea0d4c5141d5809bbd68643ef0a0d)
(br 198
(k 6 11 0x3c655a4a2b452668128844748e0e9746486b332896cdc6494370b03007191d34ab41d39238685b8cab4cd1649832c265a6ae85536adccc05ad5153)
(br 190
(k 6 11 0x971f874c60cab5c41b15a0ae29e2893c034bb845b3f050e9283f2507204c22980d45742e8d9542e96c16ec2527972fe6903144eea900c940300c66e4d26e160ea04954f39)
(br 206
(br 156
(k 5 10 0x279c4be2f128e40e5d0580ac92782c8e0393)
(br 180
(k 6 16 0x8d31874e206b5b29318fca21f82a982f97a8be532387e805951b9f9986e7f2150317c5a3f90a8e9280a9546e06a9259f0385493f56e66a6295d0066e1639)
(k 6 12 0x1781a5c7e0a00c1474129c4145e4d4f2881c17a7834e40d1ac8e66ba2c44ca21b83a065ed50b)))
(k 6 10 0x2b53e0d6062d251ad4cba391903619130aa3337da014aa36268852613ad14d161319116360e6755e93ad06e4a3919790f3)))))))))))
(br 110
(br 162
(br 190
(br 133
(k 7 15 0x3586c11f2cd83faa1278b49b09a045a3f21e201ec4a21b96c5e6eec25f86c07318a3072b88f2c071dc7e0a632fb32d853e42084921b055f8dd34050181c47366589fde9f01d3f8a1b8fddc0293c523ee6d23917901cc638874c60216cb20363039b95801771484e0772b580e3f235f)
(br 112
(k 5 9 0x431d00af41616c2e030290b887e721317fc021323)
(br 126
(k 7 15 0x3a434b82fa44c6ba1d2d936ec6e592c4aa2e021f21cc64cb14be91016489b5cb88a8165b372c8375197b99c1c359440f329155030b25b7702f7032dc6a5c0e39b17288c16d544e1eae56b2d)
(br 182
(k 7 12 0x426118442feeaa30e5bb8f2c5006913d4ff1e47a420043e7a260fa5d86c4038fd43e371c82837991799e43765e2ac40cbe0dc27320fc87f57c047dc3c8f414022d14a062c032fd9e41fd1f56b)
(k 8 16 0xdcb4264bdc360e060ddc4142896cdc2e030107cfe2f6ec3e0a3d87ca4bd170080537838187b2aacc1c87c4f60ebdbb0e4263e0a2c8029bc85e5225f098381806023ee3a3f8ec2101c742606038ecb60584c0cdc0f534521d0186e26e20a0986e17612f8081711949cdc897171b8612a92536b907e642134dc382cde0e01ca5740cb1728d6aa7604efc6109858c2ba5a00e3a10ae80cb30e0a07414be2d2b854469f3969)))))
(br 165
(k 7 13 0x13c26450e23761115556c4f2e5855c1baef8c3e556916c05018043ee3a1dc5aaa5b2b00e742b36a74b6d20e4030e0b2e81d15accb108690d158f89d34f2b2d62d6461c46e2d02834374f00d88b969b087883769e5114d2d62293c032b5517)
(br 185
(k 7 12 0xaa9507842462a8561f70ef8d5642d6278d8c255138033e1483c024607804b43507ab9c8d6430e8464ab280de83a29168e6fc019a836391f1c43c2c430089f2bb18a4a2773727ddab71388cee6b0553)
(br 195
(br 174
(k 7 16 0x5e22769aac34764e89c7d43481c721b6fca17f56e1cddcad8800c723ea3b3f501cc37607dc8592070d950de7ea36ddb4e5824839c6554c075c9cb3a1e2dd24074356ece723e34c0e42395f8a61f178b08a60149170032736df8e4a6016b)
(k 8 14 0x613d1a80101b147dd17ca01c726e0129872bf2e8131f9074b80e546b620dc0e53a9551a60329aa873622acb8f8161091404a62e852951a8687e5d10914b4bb07accec2122a980c3f968ec520329aa838011ca695627210e4028a0189cf97e8d5d8dc7287989c8469b98d4425300aacbb58aa610f984e8704d4cc20d019cc0d018b43c4733d84c06d64394c06aa0e29ae44d805242161b1399c649271cdac6139aacb8098193c1a3080d8aac4f0f13d17))
(br 120
(k 7 14 0x13d40e1329ae4d396e504edc3b068a21f348d5a756e4e93a45cb611b1b4ab212ad15ac0092473960f50041a0f51f331517ca64aac26d64e2985f0189b58210fc9272dca6b1c93801068fb8f986dc48b01a07ab3de534532100d15ac79509acee8b2755)
(k 8 15 0x38c724907d3a1fe1c95d3a29ddf28ee3bd595c491f1f305af6ab0e47ec429bb8ac9eaa1866c5506853725327ab93627aa8f8614f9d1b116770dc1c279625dbf42607b122cb19de50814f1b12ec1eeec507b620bdc7ee57cb77629966c3d0fb83eeef5601924723e3e6004341f3085ec40093cdc0abb1d83c3e308bbb82e1f8b552734c72535c836cb57138ae27ab06e742f75b84c7c9d0e6541b1f0ff2302772068b4065610a987b019092e6e392703a531580c847fa9d3687f83ee271352e7312e9a73cf1f506932574b81cee2d2b556b))))))
(br 178
(br 165
(k 7 16 0x8e030671a69b2f14d019593dc49722c3808020300cdc2c0d13404363a2783cd2470f80d744f0689ad108abf667b0109e9a4337074861e721f82647010e90ebd4f3586f3591c3f7aba0e9c8280f23914b4314bc4369a1d1f9748e0a1f9440a48e288a367b0307)
(br 161
(k 6 11 0xd804f70e0b14c16ca5705681af1981eae720b4065f068d90e92390706b015503c4aa921f14d940e8e21)
(br 175
(k 6 11 0x1b8040a2fcaa0e0507c4b2bf298060e3381cb2166efe19c02b200ae88d9426c0a070307964dcf4b12a8c446050c4aa9fe00a1f253b12a8c405588c48e6c31730c54a070f149)
(br 190
(k 7 15 0xe33595f8720702cb94a6128826862b2f8032b9a42d7e53370b26e5507ea21d53052e8134897d4c13159680c1c9b569540521309c8be0c958726246fe0260281028bc9c2880959a5724f03340a693226213093816a28b0be611b2f0326c1fe7190a74a2613134cbe1b18ac48cf44c93cbfc032997a9f0227ab4be665e80ca6011787a0c98cd89b5898ae5a653215149)
(br 180
(br 158
(k 6 9 0x144466216437721fb10c554af2c45e625591005a92981cc403988b45eaf5f006075311944ae6c3173)
(k 7 16 0x4884c1c2b0999862ab09cb80a01cbe6d4e8dafd4c9e2b188458c41e6cde6e0c457367227922622b557f12a294fc5e1eab3081e3b725f81a722f2a9892ad3188bc4dcc3fd0632fe9a69654d7a0d8cd74011b858aa0b26838af2aa04c4564f3965))
(br 195
(br 156
(k 5 11 0x14a55530e308bf4b2e103c4627ee6f688084d4ab8ae82b2fd184c446724588c1a0307)
(k 8 16 0x2a87cc7f37989cc18a029a30d494cc4316b0f98798537f39d58ab6b3087cc3939aad541acc26e654380974ce1d0dce6733fe660a4057e2faa4c62789c62a9309b8597421189b46b18bf9cce415a4c38e28d1b98c130fc04baca7f539707f9b4884d46a669a557615594b145a4a983c2b09bf968ca730d0d6557f24a4562060e4a81c319127f86f07fa552ea9012114562ad9b0627218884aa0efe00cc44ee603826a60165af1c61f52b0b9e307987d526c556610070ff10a4988bf736b23))
(br 200
(k 7 12 0xad069840103974ce1d2b0a41a359fcaea6369380d4d1fe83cba571a0b41a2ebfa9589c3a5fa27fa6c4261bd0ac0e15a48181a15cd695290e81c060db90349dcc5f1328a607970e6a20f54b8becae070f131)
(br 205
(k 6 12 0x7f32aa49a0f1e9520f4d81e9a9f21766da66d3294c060f212b47a0f10fab04315790c7a2b29806530f1d3042862b6f09126ec809625abe9260956b75797c74cb171af8ca23611b)
(k 8 16 0x4d9353aa913a7a6d6f901c9d3d079b6fc18ae4c2b79569aa40a530780c841f34aad5a18cd92e5965078627a6e07c3d47a1591addc61e8aebc698dcde563d2fd88ae690f1056292fa683b52530398a49dad30f4bf5e56abedc6db1308d85a00afc73366f01e755e3097d363655ae52e390fa743669908375eca4d8b442075f94c36b16d078034eae5bfc378080c1a00aea68060e7a5885b5e4da752eb93d0788811794534a60731491f3)))))))))
(br 182
(br 106
(k 7 14 0xdc725f0725761005bc07019b8aebf622053cceca127856ab99074c61e95ce4951a83af9425a38afcbf1486d7473034e299c47102cb8da9729994e247076b0babe1fb8684022d8b074b63d2b93c9a8d2f102d6639f0721d03d286cb70fa7462320281c3a8e7306d9239651083ea310d87c8e7a6d23)
(br 98
(k 7 16 0x3c8e05168e29e0b17e37770c4213d01ea8e5b0021eb4b4e0c55ee51683c3d4bca523d88e2d79e10e0f5215f87c6e03a508879836bf813b06542031b6ec0f51f01c0a011a9c43c21310160765b723298536311cda37875989ab707b886eb36701fab703d3d4046e5b83c84a41bc8a640c372d2b)
(k 7 14 0x2b4621686276d68b005219b87c62ee1db594ccb188862cbdc4d9cc8a535b0dca6971897ee96c40ec0a0129ada481cca188a6cb4a4d9a918353991954642b87acd4a370ee574f9c9783e0f1bb3c1a83c6e576e1f517a790e43acc52ba0a4d42c8e0f388dcec312c87c1e21c3af46e390513e33b70c55a1927f8c3eb8a58f7876d62f03092372b5381)))
(br 158
(br 114
(k 8 15 0x6a9646e07030754c6a9659c04d31b867d319cdd3cc1431298b23129a799780e4ca54adb2149743a63531dd320233c7aee3dbbd02cf9914d9f460a14c3b325e9a2d85452a50c6b436190c45257d6862321b0f30bb190c56d4b4756528635a1b0c89f533b8754b565e2e81c2dc39480737818e80a43875a2863731803374e949460ea6220c4525e46421591c620bc3c4152da94c4575e1791b98473dc381f14a982cf6ca0745)
(br 90
(k 7 12 0xef461a8c52a1f3b17f43e1dd7cca6621f32f0a6b6550b6530fd8d7aac5e361d8bc31212a4628b5a17f862ada314c9e5e3201b64521d8bddc791ea794c44034c94c4f608789826200c523729878a4444ab1b0ac6245adb7)
(k 8 14 0x2a5b0f6587c15528b6155f3310ed52350f85b29bb98d89638214cc4bcc107ec5162f17cca607311903ecabc5178ab9e2f35797e0b389ea646c65aac62ee8b19716310ff578bc0f35586462af728bc84771781d16b4774cabc5e2d9646e429b198885b38a7889a213980253cf7700cb671c100476c10f117cc298156d4a3bcf0040acf1dd88be782621141feb61f72a869712a96c8abe2362bca7828b2bc3e1ea5583d4633601eadee9757d28a62b18ad9095e072da2d68023b0c41e1f0ff00e5d2d1d8046c948054e9400959a4a6b65c9a4695f15680f0116c1606564f298c7048cd52c4cd5aaf11b7)))
(br 174
(br 114
(k 6 13 0xc40701c521b7f1080e2a0ab990e0b3d0307a06268a4c41e022d854225b86c22265e83ee4150db491c620a14814caa65c87a8e5c9a48e2907a7a93462532f)
(br 202
(k 7 13 0xd35c8c4360d8ec211ccfdd8212b014c405531913621070b402734afe3fa547f02a54a69fbb01ba6315c94c643e02c0e9a2987d752f4aca3482f7078c405924d984e418b39ec737f4a5f82926b0a9c275a326a4a82c3e0f0194d6c2b00856ad3511)
(br 106
(k 7 15 0x2d94abb4a91c952ba74b65eed96494c041f8c4f6077f274b61f3d11cd4db7e34976e20d5a43e0f00a746195a513d96b9189cc64655b391ad3a6906596c902ac47c0cac66d3a8e4e8140e1c40a9a075c87a988a81f7009c54a19014720715312103297328d42a5b0652a53cb58cd9ac2394d8674131c53cb653e306b96d22794cd247ab1b)
(k 7 14 0x548e875f80a0b0d4fe470f5a10761dd9a85c4008bd8c2c0e054d69a008e96e1eec474e9fc2a351fc2a35071769d1f52b53ae35d88a861c914c829325e06075c43b16838660a2d8146c3cbf64814ad2f8af8c7cbf3687a3287a93b7e028aa6b545f81814520e1e9957e7f2131014e26553))))
(k 8 16 0x725f5a1b03a4f1b2d82b18d197c678c8d2a80ec22f2780e1ea0de5c0e18ab8c8d27a278648ec9468d8686e028c93236a20786a0d011b81e3725c1655355b0acfee24c8ac1a2d730341fa0fccc2b57039a8720b65034168703a28c81e2291a570d191a48ab6376e1893cee99198ad0fba85221f65f3b816ad0ca7d80e5fef198983f0fab4d61b1b9d8643905815b81b94c380544588994e6b4084c6bc6b70d42aa22980c6b408ee194089f1872011adb842550aa8d6818a744c3105a88089905975440c9e393d2b11))))))
(br 120
(br 146
(br 106
(k 5 9 0x2591c0e098cc6e860100a4e1388d2d42191fc3e3545344f23a72bd)
(br 109
(k 7 14 0x3c9c4aafa591dc4030fcd90f5d80c0fdb324cd627355f2511c4ace23864dc6c9b31eb31bafa2ce42392d7c9a2ad2f547a55824ea3d0c91c468c1d269140e91b04250e9348a271f54f13644a1db7064d6ef3647fe1d23378fc89116a4cda4a451ed19997a4551)
(br 123
(k 4 8 0x136849c35a6a589b462316cb2661d)
(br 103
(br 102
(k 5 9 0x18c6a1fd4b858a47b84ced12d519287a03238d6231371)
(k 7 16 0x8a482246a125bb8932525b7c424d8f1d47a1ad7b1e0190c7a77258ee8b7515164b619371082444671682c0e1d47e424424e338b4160703c3e2383c3f662f107e50cda2a0fc848848c4c495580f84a54211135a58128e21898426f329ca55048f80c9dc4ab049242d508249c9b0a99d2c03138985c085e88898220aba929563d4725896ab09a3))
(br 97
(k 6 16 0x1443351a4c4323c3e4d507c96e098b08d18b4641a8b54666be4abd07cbea30c8d4192f92ae922c61d08e0f24914491bbf8c9341cde08c5413670485a9231c084a13370b)
(k 5 12 0x4988c3dc574f614766ba43253181e161d1fc6a0f07092163337))))))
(br 158
(br 114
(k 7 14 0x134bf58c3a0fce2109bc6994f66326874bc39b8974c61d0328a732523c3279071e818424d0b642df26a987e4a05ddf8f6c83c96f437d0d4ccebd00c94dc04532108fcbbb44018ff7e3d4c1c11119328f253d0523c26a980c1e8611ce68667375e91437a99e808e20748af20e633b)
(br 162
(k 5 8 0x110860a2d776086c50828b62c13915dc77233b)
(br 90
(k 7 13 0xaa1788abc631cec9dcab578454c05318c88f91daf97ec111d80cf49c3954a28161b872221cdcbb8051cbb816191c97a2c9c2eb9a391421934154c2409136210f548824367357b48427372885b1459e938774882a9db808af82916244be212681a1b88912f8298d4c00c4491550a82c285f05394b)
(br 154
(k 7 13 0x74b64303a0101af87e1f80c3bbe4539a19299c1f0060ae61cd220a4d0e64309015f7100882934257c86670b01507af829c80f86d5e2704af828475f07176bf0a00f561af138061f095f713b)
(br 202
(k 5 7 0xc56596236af07c23052684b040244eef9ec13b)
(k 7 16 0x1ff9639e8b60a7882fc7a7d97f8441be34ee7b1f97c7202139dc8e2510d4c14bf218e4a63a3644ab33f2f90c8a160082c724d228751e128e43c07874b24d051f094ee6e009343f26828754f3c399289f6e2392ff14c059345e239014fbc12f1c4cf07122be2f053b))))))
(br 162
(br 118
(k 7 14 0x19cdadf77489e40910d44cb4eadc22e5230b6114ff409b486d6260981c6e0dc1efc370080c0b0189b898ee40aab75f39308bb9441b088ff264618c060b268143fd2e650fb5b483632f8dca1f6b1adca125590c5f22d3ba0522aa963947116a0522aa5f0fa59dc04dd9572ccb23155960b3287dac9c6f81c030e6545)
(br 182
(k 7 14 0x86033f338171e39022ce32cd776549ae94224202c44b671bf048989d3490a5c4dab308dec91cf2824353884dcb14dbd2e38a5c7d2cbf339c62c650fb5aa86b4b92e711f552555297e555d283ea6b5b0e4e24381c02c3b39c472963e61a37a5ce6652d8e6537101)
(br 174
(k 7 15 0x2926ef8f23cd6e50172dc6be0db2ccb0dd0add840347bc9c6219e584b44c77018043d8f4c9e54426c725734ae6556eabe53c8a555ca95c2a5d855a4396494c7f2c5b34adc6cd61ec537921e583e6961930d)
(k 8 15 0x362d2ac53b94416c0e1ea264c835446c8b3bb142a81a8982c519544be36288a21a12f20168d164bb251a712d8681b02910556b6086d0806731ac711f0d48bcd585f21a2c5a3f60dc420a034284a030145a03210b59c122197e3d2c428788bcc9347af81243196479fda34157c7eddc0fb8930542878af825cad60cfc30a2d06c7e4d048fe80e2c4c2ffa2d46c24789826838dc068f13a101f899341c6e0a011fb02a129bbba04269900a1a88077735a2c0399c4a098f9340c038f517911))))
(br 182
(br 118
(k 7 12 0x3d1dc5a0b4398c5e0857c2f16cb87dc52c9121cc6a521089c4662621886d9018e6aace2198c846b179946d7e33810cdaa8127880e0532b58ce0503ace0531805030e967083fae1a52397eb64600b88690e6f059c43e294b6bb6f1547cd4074509)
(br 154
(k 8 16 0x2c30845520a0ea2c7c6726885bc4d0b3d0949a71058022173430910fd8898c11053d8082436210fc9110935be431e9b405c57c6702297015f04414e42ac381c4303a85c45b2388ed60a02484b67123af8aa2ecaa02e26306c028f0714ce2039c694b6be05970140133c38b9017119ce5cc53388e47cd5218251e0104d7ff856709a67478381485bc34070182c91670bee29109085076f2f804ddc3b99c40a425d91c122fc88846c4c2a96c149721b88de7333ae8092a86c142c0dcbc280a853981)
(k 5 8 0x1f0d91c198e91c266a4d87c21a52396d94211c83c12e60fa94b64761)))
(br 154
(br 190
(k 7 12 0x233f458574d02808612982934743f0b012e35ff08c02a1c721fed091fb5f00a6aafb8874c62f87e03052509a02053905a18be03354f49d4d97c8c236ae48464794d7c1182846bf960188dbc84169670a3f60e82cbc244c1f099346f4b9341c0fc149a5e13435113e4852f8b48663478e47ec02c54427a091381)
(br 174
(k 8 16 0x6a9bce64d7082d420382e3c04b782ce61d4590c0c91108860910ad9c48e0a184bcc125a7186b58abf8c6233b08257c070e60e05852182c4c1b72884be0960969c4ec431e8ee0a3b00a64212681e3d4418b885a4a632993ac90b69d611b18884f46a8b4941fb398593405535f2f0da211d0841c0a384841b04a6842de10825cc0b0a038db4a5b02a980e4de59cc3e2fa9ac760ae21a3849d04d285442be65825cc0a2682a3f052f39)
(br 186
(k 7 14 0xf86a444d008e4162cc061f71318022d01928e22531a980f0539430b6031083d522c24f903d4010f82ce6e21c21fe1f39b88bf5be0a02c8f6af80e81794430e3072c6160b997dc4721a5e0690c1fb1230a712e80d857c7100c262f0503566035fcb11426610b01c16039747e59876f02ce2431f3b)
(k 8 16 0xf517b954578bc3fc552fe587cec72abd3a1f152a472e23faa52e1887a89715af210950f924721c871f12b2442b60f85e1fc90eec555856e8103fc3e453096c1fb30b8c844b8681a3eab5601a5fb6b2aabcec0d0343e76a31785b2f758abc3e0bd51ad360298c1a3b098f9769b2121c02250694d0ab61ea5796c16bf65883d55e26974e23ea2c21ddb9c6610bdda4ab08f98d6950f82c0b35a543fc60ff6dd98202b387a07a3428a3976587c3554439c4bca20d10c0e0d5547ab1b))))
(br 174
(br 106
(k 7 16 0x655d8649a70a5c722a0912673ed1cd27c65ff1790c509fcbffc69a24c9a1931c10c40f9269cc3d45ef25c8c44202bfb08e80a2dc8412c6bf16e421b0a8257e0e0a9cc7a6d8711e0ae22642a1c051f06cf4e61ceed4afe9500a2abb356906d4a02bf8310fa6c32a500a6a1594715b5319c02c90d8e22a03b84023521df8e61f0947)
(k 7 14 0x281e212f11e4f4da430e2fe951a8c22a08b8d6e3ed20a82cc61083afce37216c06bf617280b1519afc7d51c215f87102c1d8454c1328faadcc44c470787ce34983c14623787c85053509073379345439839bc4afe35134f40c43319d87e27332934bc2f30fc83e4d26d03826991783c4a8606c94f41405014364d3d328254c1883d0cda530c422473d0151))
(k 4 8 0xa0b1d5c91c1f08b48160707c748e6a45)))))))
(br 175
(br 90
(br 133
(k 5 12 0x4812172fa1c3fc32920d1599449089740a030ea78a5110da4c3205c126e0a6551)
(br 137
(k 5 8 0x170680e848f9ccec0bb98646ea24f0dcce350b)
(k 8 16 0x39828661b650c87f11138aa1b4b006292f9cd2c242e24417245dd9e523dd3284863d189d82e5b1883a0f678b55c7abe922f9ac762a1d94e2215938450913a582b8c57c8a1211493512418a95255e2eca04972731566c621680d72732b84a48ac3984c5c130908a89b8584f1d04d26154309c03491ea6c9b1549ae89b4b2ac5c090ba481237270b0b2164305c92baca05a12b118a4a9c170242e92ba054242ea2e6e2024222ac7d7ce653aace6a23a1927806068cc33248489c2e3e198a212490bb985a0306b3c66af195d87)))
(br 159
(k 7 11 0x16c4a920716c8c03f644940f120dc46510b038984f00ae8ba495917136235d0d124160044a0b27119256c06d0d3c1724a3404765785ac8510d8293c2f8d868ec8d6380aeb880e538340092c4938ba070594c8c0f9a4952400a28920538ac8452b0b093198953ae83c446af172d)
(br 117
(br 100
(k 7 11 0x304a4be432285f03a498526453b0d46e2f498868a1bb09580f2301cce291b958998e4317cce432f10c4c454d95a58679490cbe234909c4c154946e3f61b97d4a92270bd847b358dc5226672b17)
(br 80
(k 6 10 0x23703958115f178169c07609c46e760fa8ac6e3b0ac7622348ec0507d3848e67f0a8d4012b0441e76462608ca4be0045e4f491c5fc8a15a70bace1d2b17)
(k 8 15 0x1aa36310c964df1b888574907ed58521916c448c49004ad4e07d844ec2411844d6292f954d40e2c96c065f054b0140e1654456070301fd0563a95449e6b6097d757e2e5f846173d0a8b6960fd12dfc4c0b8c556095f0a4049e165241208a852cbcd1008157a018bd7e8637510242a1ba882aa14b130dea5e1bafc122676e21484486490865e0f45e524349118454401142be2f97944169c0092958122f2f9d819253880c9592c94e206631d8bebd05131d)))
(br 187
(br 133
(k 5 10 0xba2b0680a1f14696cb20f05c5f088342e7aba097105c12131d)
(br 137
(k 4 6 0x248e85c27a1875c45237)
(k 8 16 0x448961fb848344b0b866062f068ec22a20b8353c17288342585e3c9e0d1d0f2432fa5834b5761c1cd3affe1303034a4a75cc2606932d8aab21506c6e154f4307eebd24d642b1a499bfc291030550c16a4ccc3b77b313d5264492ca20a1552c349ef6ba0f43409099d9449e3ae20ce63e12b8150c892598cf6710ec965a3d8aae89921b39464b3997c2e5a2584c2e1a45fac273491a4245715710ec961734b18140c051ccbe2f81812513b0287628924167dd3d4510b979849398492c2b198b968a217931d25)))
(br 152
(br 118
(k 5 7 0x5885a1a09406ce964e490b4bf508b44c1a5123)
(k 8 14 0x8c0102d3805a7170e2020496a8c0a2604cf23a3caa879032ab8a597e1d2588c340340c0d0980b899cac0169c5c2bcd6f2232d4b15856168142496170b48c35742d0dc065e0e99c064ea95526933170124e0eb54065e9600c8c3705e1ded2a8640c242f00a595928075281afcba019759c315290c7403e54b462903338745ec2078abc0517a9c56158345e3a188becae3317855c5540f1308bc15710bec2a3a03854c46424005763c8bc0c1aaa1296018cc260d01a0933248e8072b9dc0a92336703a325ea11729412af2bc5c0d14d082f0685d841f5b1192351))
(br 180
(br 114
(k 6 13 0x15dc2051a9240c1553ae80700a48d46f7e5904c6e0990efdfc1fa00d0dc2012e8144d8198eba6f806fcb29209a4dfdc422c38d44a03f46bbe2cabc2e8aa70f937c26a7051d)
(k 8 15 0x26dc43a33965249b2b88dfc8a3522c231711492230ea8c230469d0315718905c26099188ad6561146a020ba24b40b4e2fd261b23339122315228d4341c530b80717d88caf157133c491205a71c4ce0ad382a461a055c452633395ae8ae2f0b844467b1759c61548442eab2a8e9a2570280abb018e9921e0180422ba2a044543f45d8244e2a8b96806011d55a29261113823088a8de24551b99c1f315170d42a1256018446171338748a1b8cf9227090ff53a5888c1fe45d3174925049bf8548c342b3f9145c2b494f))
(br 103
(br 215
(k 6 14 0x12c0ca27090c1d945fd76341698422ab890485a6b288b876ab2a96d2c2880f7d2474c60b5742e9180c56f40e24824110be662f492d53)
(k 7 16 0x12c899c232d2a9ac9304a672362c8bc8d6af49d186ea3111760f088e80cc65e24423122497848ec111681c9e2d83c1276271304476ab044b6092307ed2544095599c4e1a0ec5f229b0044c03254b))
(br 215
(k 7 12 0x46172500d7e0e5d04bb3068a4ecba2284c2e0d4492c1cc61d817df0449649b36c80811248485c96064a3a47856492585c041b848ba7f1fab852cec2585e84359c5d1784925299585dcf3b538ad0880243089192974235383c48461a64a6d5e1127536af0892a58ae4ff6c924ba53172d)
(k 7 16 0x74a602ae2351187494041d070043aba1bb385e1f3088480208c04a6562608c2212a13b07663146024a079aaa303072ec884a129dd083a5d488132db89fa8899d2ca10d08c3a112184602072e8111789e24338dc04a656123b22582230d2d)))))))))
(br 165
(br 90
(br 151
(k 5 10 0x21a2c1a170ec1ae244806a22f04c127616015a4e46205a24a2564f)
(br 103
(k 8 15 0x728506962131b03424d6ea2782a8b80e14430b27a5825ae65cb61d018583501dc92d7624bd2195a176f2f532433cbaa8888c94b0e8d21d01ae84b8b2f8583a0eb79d544312f45cea9e921cc22966b068de4d512f13c4f09c49accc2784ea43e690d816b934889ac3480d36911088ab4624f49134030f898060d04c7da40306dc8c4240f880c4eb88f82c240f82c26bc366b0c4d626734b3b)
(k 8 14 0x2789e01c497c2c4f7081a893a819a496ba0c424920d3a92e143a86877158c424ad0883a2d09490688b31159ec5c494b88616960749e92eb0a13486565d05cea4b8517896750d27879c8911d9a4563149ae93c8b6893c2d2440c9eba390f710fcdc20cb390c19166922b25a9c5abe3a0b82e72750d01ee133812111f4b8e81e86762485cea069d4e4173a834753c715187)))
(br 80
(br 162
(k 8 14 0x170488c1cba0608c2e118880af926cb32c8c225a0f83c2e2308a78770ad460e5a3b8362308afb1c043a08a8d3e240a3980a4a5d01cbabe2ed2d26258b48c251c88a7bc83f0780c140785c6e5a05e1ce61b030060f1fc38283807253bb54d92d0b60311bb828581d2d8597c110b958b3128894ab117230475404230b816229e260ffdda5f37734ec4b11ff8f89213769da55b1090bccf2252f997d8a499a44ab91bd88886c2c4abda12961261f5f90dd883f9611233b)
(br 146
(k 8 16 0x15e55498baa41e08c153c5c899a49e27804d46e0ee462f508993c142c00a7de81f9793cf20a3a0885c088e8fc060a0c88a2e04844f24b05cfc16a4028480282c061e726b10b5545c02c996d3a09230f044962741422466a1a2577b1f82c9e061f80c147c5b0c8245799816562e0196c44dc9422858165f54928970b479a8165f02cb49e1e1f98e3f0780934174f3707c51a573798bf40b3534dbc0c3f1dc960608c06a1130b26874141c4988c3766118bb54a76a9b86a230b9991e372f6386e9e2d89e9a2f8cce1791d0539)
(br 178
(k 7 14 0x77b922822d24f08a5f0b279790a5f069e518b787cbe4615e0a0f0183d082d019293cbd2c2a95e5518a4bbb1408f2918192361184ee2601a4caa27874160599d353e40c8082d840c8082c4cbcac1f0d864726f25cde190643f375983cb41c396881e9737866346172919cb8a020787d74131c90c15c1c4c042c0580978190891a785e4f55a7)
(br 154
(k 8 16 0x3b0181405570f93c315d87d84551783f3d8081cfc4178b2cd5522fb30ec5e628f04c762f030780f04c0cecc22f0500a4a390e40aba3e1215f3ab117d625aedbb0e2b69d0f02d7927928e42b1dae8f87112898ec5e128f936098be743fda62463088c615b3480acb0913ced2a928e45f5d1f1b04a390117c5f0116a3c1c9e5d04a12e9975bc0c2f974fd462184c40687278944c5e0a074064a5d1f11)
(k 7 12 0x5483c3e5c88a8c2f9142cbc1117fb05460183202168dc2cbcac2ff608bcb9b11886cc108919d81e370d83e0b1108a025e2f9dd38310d87d4610487d4b42246214062f190490e59864d405c983a850583864c42d0c8784a710593a61091f232b01e3ea3786416378fa888021d1cc1c070b09a713)))))
(br 100
(br 103
(k 8 13 0x2e93c08a4a84090b0da58ee4a2e8950a0248c3c253d81e25e43ba64d62227895e44cd081f6117359e422460d41e6b0f918614d8945c3e220f895e52c5085896244c0bf426c72f8e87e432fa58be0f490b17c3746a64be1677142b3891d252f1b20f17894245d428945c9e11e77689e4743e4a0789332ec3e0f878770f0f86c1a87e4d62461284dac0f511752e44a07ed27626b7503c3e26125983a0b1f15442090f4b3b)
(br 151
(k 7 13 0x9c2bd90c1c72012781236404164f1281cc570818020b12978b9580307348349e50b540311158585b013390da20590c0c9624851c8949e5487c36090bb086b131113c0ec51923fd4bc996dacadd4098243611753b)
(br 139
(k 7 10 0x7c3212804442517802072b0069c388947cec24039187607091306c9223048d61197076016b2942246096f13c7d2c0fb09ac2211844d6932b09e2500b783a9a262f8e2674d3b750643b15ba856692317dc61f07c241f234b0d)
(br 123
(k 6 11 0x7d5a192143e6220e88a5e228be9c190587cac2450c285e020f0fa589b4d0c97c160c82e140b0f07cc7c5c0f09ad52199c22165f0f95ba85f0fa59143a2b0d)
(k 8 15 0x1164f0ac5e01c48585e4b278089eba4783e21a358643c2e0b818230d0bb68262586c32092485d9d1b9e08c342e379cc4dec0f6a914352b00c6a0f131d8584927c28121f7e0e469eda217925a24507e976a41fb17e8923ee934d9cc2611936563324b44043c5d218f86f059ece65f012e9a91a2f504d0c1fd13dc286faf864e60b3524c26730f0b8df3c9cccd32130e82c7c0fdcae3f12f6159cc267903c3e73d51da1819281a2b1d894030d67fa7e367844b2e4b87c4169a4b81c9e730597892e7b1f9360b4da912c1aba0238534be9b2782c760583b444f5d344942b030f71)))))
(br 105
(br 190
(br 89
(k 4 4 0xee1c7b17808765105)
(br 103
(k 6 16 0x790facdc27b855c82c4a039ed1e254b03fa4a0789130ee268f3d89fae13dbc81d4451330d33497eae5d4121e9b56626761d97d121d82c1310b7ea5ea4bd108f89123b932f)
(k 7 14 0x6ff2fea5363aa264c1464c6a0609fa2f13a949809360fe57c06433d8992e14943b01a14a70f92654259a85b275049d8bc06015f05c12330e42804e400a8a24261ee15bc01018063fa435f07)))
(br 180
(k 7 13 0x30c41e1f5124cb61b324d4d60e4bb264d1f18868d61f188870091806e1009990e5ea25480426562e002ce43a16a44a072b090e41b8701e0246438020e134e0f80c0a3100cbc54c780c3ea20080c0a26978ba484ac9096a43c8246ca10b836a4140600c024a070f89)
(br 200
(k 7 13 0x141ea17b08561e6b1162af612a40e4d0f31b03e24d2f21c0e563b21e9c240f03aa40f14b00406051d80a0b2f09026b52424de5840fc29441a70818049e561ccd64d793b9d805511da2d25d42da4c42ad0482817e978285c48de4d43806251f0ee6b330e4164d2f0517)
(br 70
(k 7 14 0x7438361f130d43e1b0d10e5d2681c34054380d47b400cc484b6ed1a4b6360147c49a0280c1dad2c0d162f2772f9d8ac1f2c553da1f36101f26212d87c158364cb7da46588b69376b08d80d230349a56709db5ba83e63dbb48ceaad491265b0501c0c570387c49c203c14074d81a152ca725c7fab99358893ed611b0bf70a215841417944141685eda917)
(k 7 12 0x1e6549e45637d380ea902a4848a7091b499622b1d925d4330bd245f9a7158b833850ac660244d984b0bb79cc160619828de4d028e4344b248255e7609a0d1f3782c4b050912c361d86c961289af05fe2b034edd54e89930e41605171f30fb)))))
(br 95
(br 180
(k 7 12 0x3a88031ba89280e1887c2246371245d3c1f0b8980151098d62f428493c03178b9582e01178d501179582e374fa71521f34d8c5961f26d261f548b9361f1891958171886c8d3c34070b6c9012b06e06012589)
(br 190
(k 8 16 0xec1e1c511780a145137285663704c920218a846e76be05de981c3afc1c0b84c967b072193d170a038dd526d16cda4f711ee1404009a63703130dc2e51932500c25015d6f02b26a640e3f033516c0454a75920e7b21c290a6e160dc2c2674c0c0359a1928e413526e225035d14e12158b84e147c1d894023905ad87649929a616060954476335d1c22633851750a394d05)
(br 200
(k 7 14 0xac05804adda1ea611c21a8b0d4bc0a1e6b102c3e3c828d83b458bd2c3300aa50e370f958022f0587e9c2415805440f14b002a23b45856662f091435231ad4909450b5402a22786b084a4f3b2483e0fb83ee3f2606805acadd41b858ae4d2d8849625050561639028947e2449178ac66428585e33050ac9e251f17)
(br 70
(k 8 15 0x4390a5d1581dac014d5441f18868bb2101674b62e8fa58be0d1b05e0b43b840aa2429740e97da46068377687cd84ed3b15d48c23b174ac7c1a72d769d350fd4e230c987dd621772d63da3e46498931f3611b09456d6ea01f54ba8dc3e61b61935680d3524c149d5296fb48e243303ab42f45a584f2354ab624b175490e44a07386144d82e140a1f4b18461931b0c2e5852e814bf059743385eda917)
(k 7 11 0x14f46261ac134656249d8232b028681f9d5293a46274921e20ff28486d2ca705892962e25b8c2f15a9c92121b499460495ac4363b24ba8922b0fe9c5c25166a9028352c2475258d83b07cac3eeea099329c922b170fb1f3)))))
(br 103
(k 7 15 0x699d6ec6e93268bb52268b811bba88ec1a620d623a10d2a8311c81cbac223791cca23900934bc03269d84d4da88165e229607c7e46f173aa2411374c9e4862683c4325818385b01888965e0f05c0e43230b0255a230f444ec4c17248123e6038e4165d1d96c443ba492c1aaad2449e411448348c1189ba92c4b3b4f)
(br 97
(k 7 11 0x1fec510fb0103a84ba17684071d974457c708bc3c3b04844dc2c4d848250f89126a22b1713a7ea5d5c9184a08c3a48c8462ab5892622f11bb98ae7b278ae9d0b13536089552c624f34a4d744f218bf4ba57251f)
(k 8 15 0x21c9e39058940c5aa33e11faed4417259d4269e072687e4d0d13c226e8626c1f4d958693d74024cd8e0488c4c760d1acae1b04a58162e048562e3e61f6398de7305c79ec3db847e1604b79cd265e2492d4f8e258c4121361a432b2587da6aa817288340d609463c1735af9524305d35aa5e560ac622e23130bad3170784c949e320ac4a4b0dee4ad2aa4cc5372e0dc77a669a6cac491d989dcd305a5d2d34379b82d6ca95d1101))))))))
(br 180
(br 90
(br 114
(k 3 5 0x993ebcae1d)
(k 7 16 0x4c575384cb433c12bf0e36b18332ba4828e83a53824ac2e1a0499c02c38e95a1b0754653bb4a84ead111885c2967874ce33094944826c2b395ae81d05114ce1d04a481337049583a0fa70b05b8269d1217138dc34cc4909d9c3aae7205cbd82578bc2e92134f))
(br 114
(br 95
(k 7 13 0x67abc0fd570488c0e5909a92a711827648d36abc49230343e31570140666018a50e0e24c8cd4741101c662f4901cfe0081d9492465398423178cd245d3c0d8246e1611a9c057e5f9b4ca35071306c628904803aec0dcc9e92249fc0e49818b89b032d9b9286503808b6573701cdb0e2193c2e0602474b65d352b)
(k 8 15 0x4d01806a922c860701989498e1f80c9a0a5d0858e4d430a58e430183a980256178b6a61981cae064a2d974532e80634530093ebc0114d0c4a5d3306c02532e91b286600cde2ead37006432901c86a62b12a480659268d89e0dbf7f0421b230ba2422da0d85c3c22a5d5e237b1255cda06c2e2b7f0040692e226853122b0b81ee60093cf22901a48028a35071b4a63694e358c54a48bc07032504d121710842a72a8c42e61731a87326c791e1f01bc89a5e920a00253cf19a483c2514a28a631019141e3507091d))
(br 95
(br 146
(k 6 11 0x1744a07094b22e8aebc0f52194da020d1cca84e12a48285d19948260a0d1f005592b8596c4a6e2e8cc4a0703007032ed523a5d257f)
(br 158
(k 6 9 0x578cc0e5619a2c314783a78945e278b416e79784a4f3317d8e2d118669bb12b170ac25138bccca70b8c4068f0709)
(br 186
(k 4 7 0xbae30d17938c42e8bc3a66072b)
(k 8 16 0x499263eefe49adcd4126fe65d31a838983eead49807615592b4a1f49bf93a935b9aa78cb58adcd4e66d2717e21073100e2f8a4bec5f1ba7cd487c23310052b9b93984498c4d48d3c3a034af0a1a8382c3883d434624626a30955d9a898881605817a69e0693837076a9885f62316c4c0d2701a0e5b3135b710a6e0dcc5945e9c00e390fad4b2aeca7179a87c9c0fb293a93351266a3ea212305a331f51787c0680f24424626a300e0b13d769cd64a87c8c0684c8cd624614bb4e5b35b71ad6e2f2145e1d1336888662ac282642964dc230165172b))))
(br 105
(br 158
(k 7 12 0x17c388a57cf64fc1678050b2a4624a4f2f00e850b4973c02c29748b0712af9980629278b58e11a9d7cac2d6384585d4c1cba391299806f205c064a532f8903517c7dd80c2214a145ca6388145e252fb02266792fa2c62a70709)
(k 7 15 0x59804294d029c42d499c962b730b997e4d0d9a9be4d185cc6a0e5fc6b6e3f8d44c068e5fc84174726a1a1a899b49c351104a2f35aa8e4260084d145c398d425389797d849582d178b81a2db70982e9555b683f41205af66d870586d97579c95c1b17c2602079483a2d388f638a413b3458341d822f0580a720281e020381928a61fa004940e394589))
(br 135
(k 7 14 0x118ba250b25b01279744a2a8846e5f6562e82e9c1b02aed2a1f96c04a646ca0f0e402310446e219c85e6b552b7f0954e2e81cac25299780708aa49c3e1180d4c57aa43e66275d01cba1f2b2ec031f5492c480ea91894c335d00e2d01998065e4a2e80c4a009684d2ed3af958b82d97928ac2f80c862715ae8221f253322c62a7070949)
(br 146
(k 7 15 0x1fa526333218460dd671a3f93303c8a0fd5f11446177b01384c60f050be6623032506e0307c68372503d8e5c37571247e095181e5b2b8244c1402a49fc060f230b1b44309a7888a09c5114da116b152114f349458926d230a601451143c4903250fe060f2285838616b4588c340298d4c8a47b454602b8406f24a295d)
(k 8 15 0x4f50d8841cba3911e33128e6dc21c51796e06a7a8e4424638cdc42221b4dc6b17f1ade8c63198ca7235984dc4db08663903f18c2d60cc73c64db097aa8b81799928e4160701cd62f35092b05d03a293c008695db8444e039740f0fa15149e2b1706e1b06c5c1c0a295f89826028a4ba66228384d3962c102c9e5ea700f62a72b04b9e58af93c229294c9e5ea70ae9bb15790b4e562e058159e5d0b762a71c8bccc8b070949)))))))
(br 185
(br 105
(br 119
(k 6 13 0x2f9bc020b12cea0a04a24460087c44bcc028ec02ea0083c723d23016264c12caa092b10c4d131ec10144666098465e02392d17c020b49)
(br 123
(k 6 10 0x14e050d422730296e574981124460ac2c3c245f40815d401890ea23339c5cc1ab38f86a75050d)
(br 163
(k 6 12 0x4faa3ca48f010a47e06ce408a481892884c14571d4921119892273a9fa826048457d5c7593670127649c084c660d0585012e60695d7d2e0ec66292f8343fc161c33499d4ae7bbf)
(br 103
(k 8 16 0x538b4ef0226cf60f18a84069650822a12375085427a260250292663a92c34d90f9026ff2f334502048cc4d223e26486c13260983c3e5a3a896759503fc3c4b069d4263ee20d884e6490483e0d4b8703c0404a49d6f4ec03c24b21f0da581e9212542eeea0c445b2233992c930e248cc8d210f466494d184eba21e89a98eb7aa248802ea29a4a9c0d38a5a78e625d3a258e2264496a739c08911f12f29ce6a20061f478f8a58d20900ba8a71388c222f1b3d132c809751ec9902132d0b)
(k 7 13 0x14d2e092020f3b5f17c264d0ce9aa23e4f2eca714b443c0197eb847c2c3d4a94dbc18834043ee6488f41a4b2c8a75142bd81ae233c681f01a3ece573b034ce574f4d24c4619834cf0a119240f573b731428508a5924128f00834491241ebf3b00ab80d87d2c1e493b715f87)))))
(br 135
(br 119
(k 6 11 0xaa0149c48ec221325cde0d8e4263eea004862d01af85e20d9543c2c3b2a84c7d2cca1886c3e2f82cf6010ff49)
(br 117
(k 6 10 0x49126275b9ea44c40601a34f6178b38e42d7080c121305bb0b49e5113c3f70a5829c269828184c7c45945248b008aa5a962712d4e9e3a84e12bf130f)
(br 123
(k 5 11 0x92089589c1275024c41e19596735c8c4a4d22b00868ca754f)
(k 8 14 0x692c6e4916892755f1b29b8d135c2f72e254d6557524b98ea112cb78d61888eed2aca0c4d2308849acf53491340db788343ec2d34b1dd2e5711ba8a629019cc531f0a61239a486c131f4b14c6e1b86c26971f75430a6225c8ac267337ba8974d02446e6054b078087511828ea230165510ea8609c220ff7508c4e114b19a9c145588c26a719828f86ede04c9c42a7118273a9ba186202ca9e098ebb23fa8c4960f0b527b24a812624b1f10626eb95904c7cfc25a8c26ee511a41f14b0484e041304834cd343f2f8340c3d092be050ff17c4b0526cb8eade1647f2ce4d65013b))))
(br 117
(k 7 13 0xbd5c2f7b12c126ac49124b1303f12092f2b496010484d266b2b6723c490323c060224b247c2b1388c921e4a04c4a3ad0dd84b2f51a043b1f898783f4b3a88c25491f0464b138f0504e110488cac8175390ec921d47d765f6af112131f2365)
(k 8 13 0x4c43a72350e674b31826750112e5727114c74e4b95d2c66230d1946e0f6596f4bc382749089d4dcca025612cd4ea370a446ca328081405535fa7806a583c8a2359cc66a088c60949398eeea6e3a93681690f84c960a099a40a6314b2c29d866631b8864b298662ba31f06ace8f008cc6e496f124464306e498d33914067b015f1121f3a83fd249613051243710c7dd446ca4a19add02a704502562332ce612750acea230d39))))
(br 190
(br 105
(br 117
(k 8 16 0x1025a3b288132d1dbf91e4f093120929d2cbc771ec097aea04925028f17a887f48a6604ea093b02423179e8982849119b552092586746894daa917892f2245f1fa59d449aecdb1e310b98cac4c15c798e2ea2189dacc042f09b4409944925e63fc98b4943d3a8249617a4828185a030ad845080c471211958ec89159ee0644511d8ae4c813da680aa92b926973d8b7245f1b5f899a8493a8b527021695902753b23c173a92c14c6a11385)
(br 173
(br 119
(k 5 7 0x2cc1fa288ec3b755505e963b3a808d35b87d2c570fba8480480cbc6651df49)
(k 7 16 0x2693852fd8cbf28b694c3d9b466492e93de4be549b6f4a71a8249211a35d416a5d5226970a0a5485f0300aa5d4da188edfc01815660be4beea02bf1d44612264780544012b199163328a4a982104812ea6d13158ec7904d38cc8b1d9d526141335070122353154460a3b144563b0115c0e03a980524144c4049e3b7f71))
(br 187
(k 8 15 0x538acbe29c9d5a2bb713642ac4cd4e2f1298524611e958b90a589d8bc4a572b4566a0fd3084821a44b5e5022b134a70524a785a4a961c82455049590a3949c0936930495c4676ea299b51a29828ea9947c83c4622b368fb8353a8f4151a0664a5305df6100ca68d1483d3ad494c166c35128164c249c41456df218a69c352f47a0a9aa22699209568286d308db2412715f9d83d19828093b47af928da255082775539b4753d058513)
(br 89
(k 7 14 0xd4fe76070cc7613010720224802134b05cf64f00a6dd61c0735076e2357f972242e5100e7e63b0bc76519749145025e89ba85e514b0c4d4511dbf8286a4b12c023b0d44c6766288cc5e4492c2766a11a8268905bb125fc132898e58ba7f1761cc603a8243ec7f4f6f2ef199245ea24f0553)
(br 96
(k 8 15 0xa1284145a0347873121ca3c856704810a589e4404ac4b924ba07478628d1265c462e89a100d38d9458ba3c5600a1c0604926a4172d499297871a71e85fe9b489229b9749122cb49093307c4666394c040146a849fa358f14c53755394f1e02a1d93423385158ee3f63a140aa112c3fb1e33251308c365f98923660d4fe1eb4206ecc010ddd80c92ea3a849d8129315d2e7f23d0f4ecba3981)
(br 118
(k 6 11 0x5e7a35289242d48baa0412599445e81429241088c7f49900af645d4fd425038ea811ec2818920931)
(br 162
(k 6 13 0x9e3c85307dcd27b70cd8a6c206c7de4de4bf42486c1267794cefa882f947a642e024d848d6361185c7ac90d825457a1e88c61c90086c130a2513122ee3d81)
(k 8 15 0x13de43d13c5e75e8f5112649252897a04071e89812660630a4f2e9469c53892041b2a88544511cd39e877814bb2d12409dc7a9765a884a5e921298e0340873327a4780ca6f2288033d909b412260e0463d210489c2a5e984b4f0969f020b494a6812f198273685b0a254b1980f4e265ee08c2ea75109f1218a6c4210e9a89e8d47f429e3c4953bca884b4992944bccb0252c973532cf44c495085c2666c21789635428944d02336b))))))))
(br 113
(br 167
(k 4 7 0x1690c66518706c66a60ed7cde3301)
(br 156
(k 5 9 0x4b4593c4f1552de48b4993e0440a98944e660cc14034e0093cac813b)
(k 7 16 0x949e770088c1347e7b792180c02235312a884e4f3b004975f2b0bea62f82cb43d908293c55108184f2b2880a5830a6c9b2cc68fa585f7703b489c8b2fa98268fa6c161d6621a2443811a69cb4af3ca04af51038184a63a8a9c0427129da48b34081c8604afa98be4a2733)))
(br 137
(k 5 11 0x98cc750a4b475099fcec5f03070f813010b1c83a9b4162602a24f)
(br 177
(k 7 14 0x97578cc3fab4620a011fc3e00b7d784b18828363143972b4cd4475138c456274152c018280a9a1fe15926134da992c4b3197092a6871b8c42b18bfb7838963139012ea039fc266d692586e03270dc1262160983e965692d4e137f18a782b1fda4dc07fa489c0c3e313b)
(br 97
(k 7 14 0x3f87a1d92c92331ee9808a233219fc1c3b0ecfe4b075f0ae4d4904dd44d4b13413ae5d4867f1319838ea7f3b1d4fe4b4f05135a6568cc3719a684d264984c67a68628812273309b4d264a3b278f82377c434d4da48f42775498f9fc26459445e1d9445e266e08c7a4b37d27840ad1d30b)
(k 8 16 0x495c8c49601218269b24862fe6d0152c1c1892c260a0c5bc0a021619a9c965518a7802b9124c4ec138c4049e72438a433011d80b01132502c0b2784d0c2524d4f8e0ddb216262cdbd0cbe1b83e4871a02004ab4e930982f089e568c43a958957c3759b780837010b04cd2310c4d2163925896754f050050e37074f79705f2e5f199bc469b8c46fd37f1ec533f9d4960a2b9dc964934dfc05443d3a9fcbb598c404ec439da3cd313f764040a438ea0b3626c1476fe0e259d462720ea6e2909839370a524467f25e99685e774683ec5a237847ea3a88dbc5239d3010b4d))))))
(br 174
(br 230
(k 7 14 0x4c0f512957602aec3c750692cbdc2e3101025058fc49162e3125896310b494bcaf0ba8a48160b8c41e020501434e45101a0e291cd283c3f7e3940f0fd7ae562921447cb905059ac6bb14b18848af04cd87dc96059949406bfdc912a72583e052f2744e1a09bb1b)
(br 100
(br 195
(k 5 9 0xcefe659bc76392ea68063912934bae62e8a5947f008e40f090b)
(k 7 16 0x94363ab2c0d538cd7476393fa68014910b785e330e435cc4f1d895943b0985826751962414271d8e456250585c17b982d2c240b1d42609050f25402058165c008a5cc6c9ede57a89148282c7426dfc96023905a68960d12c660a32ca805743fa681a09730ec2d2a0649804660fb2d244b090f0ff))
(k 7 12 0xf2a4a80e5dbb052989e0d390bd24c73b0065d1f0e40f2a0fbf11e0a031d93c5e65ac56eab0d0ecb713aac345f7636329bc1f0195b554e4b63895015941e1b24c489e965e3a92cec730195c4e9d2553d42e014060e4f2107c177e265395f124b498ea93049d83e5f86c73af498b99f6e3b04998920f24d562e3b0149e9603ebc6293092f5fd91)))
(br 186
(br 162
(k 7 15 0x5ac5489ccde07c3e64e2b5d17456013b1244e16298ec943d8280c5f16879ab4b22c9c062b5d14516132f9cc0a6f010060a013b04c9616298ec944b058941a3bcf2fb0060f3629964e491d8acb44b288ac8b0693aa82b05c4ec43b09a5c8838d607cd220fb0bc8ed2ccb0f944d656078954c2ae5881558b2757)
(br 152
(k 7 12 0x229519982b8a4c456aaa25f095225e0e974720b8129c0e5a2882c2f8b57416250ba3e22d05aa4bee3481168160128dd851955485c511f55af094815105ab801b1d554522132f8347906964065a0e00c1c720ba54b)
(br 154
(k 8 15 0xd838bec29a566d5c2d0f9d78035d1cc085f62fa9cc23baf2b81e4d29cd63b59071245e3b031ac7670aa5b27b1fa6e3401e447cc5703aa98936e5308ff5bec3b0381879828c2308280a078f9c8891268c406570555cb026272d0e572072b8083e618aa828551681c3c0c2c3103e2a229218c44aaa5d81625550ff43f3082eec0529aa97dc693627094a20b5557274511294e16ab5e0723a0b55a51f)
(k 7 13 0x5f5322d4e0a31516a6272d0be2db1458186f2f958bc045d15e3e0f018e8de5f01189d99e07f95453188f9bd975e2a9a4cd44018742f611f2f928695c83e3a252fb1a63a3113896bc2c0e8a5526228958164e25570ecbe16d3a2c6f5107))))
(br 162
(br 184
(k 5 9 0xe40e1c81cb439968e471ac4b6949d5609c3403868b4ad5413ae8e604210081a1f553b)
(br 172
(k 7 11 0xc296559853c4a22c4aaa4912eab5628895855c12e651f36107fcdca87193eac510fbaed866c035dce8a20b0aea2a61d129aa9eaa3e01cf6a228b085503a897eae4c0949eaa3eb94a896ae933b)
(br 178
(k 6 11 0x30713288164f375f8e45f87ed44ed0040e3f61a3b89556ac2a87c074bd8a2c3416a2e4dcab11327174724081caea2920997c5a0303f625f28a480e6e391943e4f2897a1a03552b)
(br 182
(k 7 15 0x1020084cec1a4f3734cb2a62a5261de58e414e66537ca96201d63369355e582c3c3b2ad24723e2747c45d1d8ae2fbcb2c556e66f4b9080521a2c9f960b39a5c3e6e008ed2473760726e4b834ca02038954ea45fb780cca73950e47e948b6a89ec72b13e0427d8a2c0e1a398724f03868ce0b278e6052c0282d2c931f3b55)
(k 7 13 0xa21f307aa407a8aa8a6032693cdc4a3906e1f130694c29d487e943e622de512aa516117e1f510e49e070086956ac17c3c843e16a940e4f371c81a2d58aa842950183c3ea1512b1561bd4adcaa1f06e05a92943d6e550f87abb83f2a507d72ab623ca04aa1f513b)))))
(br 154
(br 184
(k 7 11 0x1c8c2b91b1cc0642005b405210ff004434a0281a5ee2d0b45e0d029c81fe611bed05a050189d74163b09c081653008760a1f0bcc23b15bb8a6010b45e0b730eca64a0518cb83b058943cc251d836ad62ae538ed2a050755)
(br 172
(k 8 14 0x168bc1ac101cbac201b367b00ae80281511d90e3b48838a201e84372d345533e6c4e579a4ed9b1541aedab13e98ab0ff17834bdc4f17d4345e512445e06c2042aa270f136f281268680cec14ab5d89caf58aad22275f903cc2f2753742c265938f98a94dab9644fda13801879ce83d536c21dd796813c69e406ba139dc0af94e0183d5cbb01939649b690b38c497197e6ac5771e5abcc20ae4e6157a740c40ae9454eec5127a9c12cbabc7ba671e081a762bf4d2a9761551f)
(br 182
(k 7 14 0x27a6c761d8180eb9310c45e02392480d2981cc406aa2e90c01071c8021c8b40376be1882cb8722f1d8343b1ca697c17aac84923919c72015fbb22c5e5582aae585a55068c25f0680574722573154315d8080c011c97c261e1613c06253ff72aa40a074ec9e2505b385a4f029c84a3b491f)
(k 8 15 0x18adc5aa90bc022d1d8a9ab5bac81eae3e607aa40f54add66940b21806eca907aa80b05409445a0b574760b28dd85a3b0a65f6c289550b6947c02a4502973158b94588c40b36c255a05cc489849a5e8101abe569f205abe5114a5a9b28f187cebcd360f29165f61145021e21743e250382d025a51b1490075eab3094a3172aac9b6197003af5f30aad360a16a04a213068bdcc84578c41e20749073a50f8143d4634e448354b561cc3f56558b6c584432e94a314d095a65d1f2b5517))))
(br 158
(br 114
(k 7 12 0x308f97f5121b03ceb46200c62530f1588b806c71842eaf639ff8ac62ff65180501aad68c20fa9841f51f7551b0d20a530acd2062e3486cec3ec1dab4031795c6d5462dea0bea44317948ec430e80c9b292b8ac5c031dd68d21d1b81)
(br 90
(k 6 10 0x22cbf46a61f9e427219ee2c8b1386d7c14694383c1757add4d365a05c625fd30d8b40c1b1480c13c497d5ead5b968583e2a8d8c55a178c49c214c86d36ad1383a6203b73b)
(k 8 16 0x56a7108a6050f9894163e67922c716958020b60d3db8009997c4b52058147e2444c58ae1681da43e66061891f332511712be362bc4266071125a072e87cac154b625a41f3092d68c4004aa665881cba030f82c4a5a5f0b62e249c18ade09d34b2ca02072b6085629a714c06018b49c56690032b911466f3295b3c7e5a02156c4e6a707162c27325333040f115eee27b13300b4200968c69cb116894ba56be5383c562312a8045b162e138c44348a842739bbdaa5a163982f420796929783e210dab45e1680346308845b82a729eb43627b73b)))
(br 182
(k 7 14 0x5e0d890b8c2371d85d408ed3694ab2e2e85655011793c4a028dc0276de1281a611b1c84aaa2e93cad4e156dcec7c1b2aa042600d384d81018042676160e54a9e4d1d94e3b0985876132511255055d095aa2ca34bc5b9b8aa59172b188ec2d178a4342602134b213012ea9b28316f0f82c554bb4c539552e3b29950265e20253656d02c56e60f)
(br 146
(k 6 11 0xd05aa8032e8fb0aad02286deb4a7348a64f13c7c42c236059340a4f9185623603922020321170040a158e42e95aa894d3211709b2c95894040b5aca0845c36536d)
(br 178
(br 156
(k 4 7 0x132fec880d09a69943e3e681)
(br 126
(br 169
(k 3 4 0x154721397)
(k 5 16 0x234d6574d188081c3a0e93dbc3e2501aa80d5f397f09116a69640472250b25f015d65))
(k 7 11 0x17e1b06d9586840d185c61f6662b694aeaf18affb40d1486cbc1086cbc2702194cc5f52f1898554511c866570c4041f829bc3e9e76a8544289497c2616fe1c97c161e278e4165d65a7)))
(k 6 13 0x1020b1d804070580a76015507a3a650725d6505b493c6c1c82cbaca3dad1a4622b6b02dcc05c09545701a52d20347a07050587c74914f1b39855691893eb473638ed02556bab)))))))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  obtain ⟨hcl0, hcl1, hcl2, hcl3⟩ := closedAll
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  ·
    let fixed : List (Nat × Bool) := [(122, true), (128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x30001104000000000000000000000000000000, 0x49400e00000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact hcl0)
  ·
    let fixed : List (Nat × Bool) := [(143, true), (122, false), (128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x30801100000000000000000000000000000000, 0x49400e04000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact hcl1)
  ·
    let fixed : List (Nat × Bool) := [(145, true), (171, true), (143, false), (122, false), (128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x8000032001100000000000000000000000000000000, 0x49c00e04000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact hcl2)
  ·
    let fixed : List (Nat × Bool) := [(145, false), (171, true), (143, false), (122, false), (128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x8000030001100000000000000000000000000000000, 0x4bc00e04000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact hcl3)

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1.result
