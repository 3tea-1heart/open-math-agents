import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @RodimusGPT
-- Checker and soundness adapted from @bigdegenenergy and @jmillertasirio (Apache-2.0,
-- based on Michael Siebert's Green14.W_3_15 propagation checker).

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2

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
def choices : Nat := 0x532912c954a24d208f4723114884220d0481401f0f474399b0d66513894461f0e06c32170b05426110803c1a0c0582410070301408030100401087f3edeef1778c452210e860281205419d228073d9e826103c9e0e718069dae87237c5a2a123e9d635763945e2c718dc662e11079a2ee708ec703415b71ccdd6c0e4823c75115c0de193887ed46d8e87cda6b8d890cc1e92486d56836480d34eb35ac47629718044679298e4d2e930aa4f6314d96ca5c1609c573b11884c84c9a112bf5e178ac8d45a1992b66192d309a69150a07831b04b49b2933944713f96584b1302e8ccbe62215609e3ea48c2b95ead522bb5697d529c3ca8d0e77289c93e6a3da5d64a7502b142643816cfc6e571bcceb7312d14aaf599d4d26d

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
theorem closedAll : ClosedState 279 (0x30001100000020000000000000000000000000, 0x8000049c00e04000000000000000000000000000000) ∧ ClosedState 279 (0x2030001100000000000000000000000000000000, 0x8000049c00e04000020000000000000000000000000) ∧ ClosedState 279 (0x30001100000000400000000000000000000000, 0x8002049c00e04000020000000000000000000000000) ∧ ClosedState 279 (0x30001100000000008000000000000000000000, 0x8002049c00e04000020400000000000000000000000) :=
  ⟨(br 123
(br 154
(br 120
(k 6 11 0x460b0ba340385c0406da430dcdaed21898da6f659247eaa8b1ccb2230596e0b11b7d7cdd05b0d0d16f602c2ec3132188c178b31)
(br 169
(k 5 8 0x981516c3054260e09a488b9f24894e74217)
(k 7 16 0xb3a314106c8d2483fa268b31730421a674426b7703dc0e9f67011cd6e6907b81d3e628b02949641345842b30504cc45c14908fc6206275bc7b368854a7e2ccdac30b27e2ef831b4a8561703844d20460db6754a274fd4b2a1210ef1b8310c58083924cd85c011c9b6744c1faa85ad161724986266216164847e7b084f63197349bc0a4923)))
(br 106
(br 105
(k 5 10 0x1b3285c92d91448d86089142361949a28162a4c692ac3193b4233490c523a218b)
(br 161
(k 7 15 0x44d24312ca882b108959be11731bee69d4a8ad2616805be9d110d31d26110e6df1586deca5d58d4d81ff73b30e7620c9692a01331cc4544841a4b654ea0ca74acca4e0886c192f95832e6164e97d5421b7dda6ff7adda336bf0ca2c694880416aa9d81)
(br 120
(k 3 4 0x3aaa85c139d)
(k 8 16 0xacbf2a11c35b83da8a34be59dbb449d6c10864049a496f9a456e624a7cb70d138651a8b290e6652728a1817d834ec8b6a8d6a884322e30c04869772867d66905ca4921668ce82eb33491652736f94adf3481a552503eca2912963536e68b0661a2e46b7c2e469a40bb987d87b82edf9f45949d81f61b10e54d517346749c52b9acc2e751cc862f8689c1c4317885e5516322963448c6ac4171fd9b05dbf66423a39b7c2e8b4a8d69d01aa25f134022d69950fe9d45356345c9c1b0b82eea1289c2f2a8b19022e6950bcf819e18a432360be8a290d0ccb9162645b0c26192d0bc9))))
(br 146
(k 7 15 0x16a2b2fa7436151c922144ccfa2e25399060f706d660e2b291dce629094e6261d0510a2901711f4b273149c9d9ba28a345f6917ec72c513e834cc7d1290a1ee5220cc30a0e349b4b463529f8727b1f9b44c2c2b129cd061481cbe02461f8520b118b40599b2c0e2916ae58c04270203)
(br 162
(br 126
(k 6 12 0x2e59aac740b436f828ef0d198a9092ece199b45a83ec8416830bb3808923a82806da772705cda2b21a6c7185c9c3a88f8d24233685d0c56422dc2e4e432dc2e56670119)
(br 119
(k 0 0 0x0)
(br 110
(k 7 16 0x51218ad345a411fcda271b4ac8613d562ac9ed2431fbe31d5ad6ea52ad1ada5a0ba9504740bb1475220ab2d158ef185e0c4896c5e480bc510c5621845442b0b210444921844847d08924212b21868e81121a883416024603)
(k 4 6 0x21a50574bc6130e9166d03))))
(br 126
(br 94
(k 7 16 0x3bc1914650b86de933834ace50ba182233c313e83369a41a5601caca40681cda562e069a41e6ca763b81a0b2b142170b28a190820845dc07349b4cc1a56652701057062310819667776875be0a7b)
(br 109
(k 7 16 0xb9aeac27588a486ee61b8c16ab066071d90c52fe375882ddc059fc78c9e204542b1236581d863ee119b562ef0a5605b14b0965724e437738c07e999dc073b8cc28ef065609ced958c3b95994ab8361da82719b7c5c8605864291477dd6660d2b01756d607d89d94199a49c2b2305823b72921bb908323b10c2c50858ed94d601f6073b4194964461585ad40b437767)
(k 7 13 0x330584e2bdf04e29ab2fc8e82229430ccb2290222e6cb8da45223df09ca28676858282905030ccc3430acee33df1500c77270550c523b856d427218a4723a7b97066a21ad66772128466297b0b22856b33d8a49c3d8a42c4ee26c87cc8a29033f)))
(br 174
(k 6 12 0x138ca2c2189c036d038c8c5108cca875059444f029380a863356d600d4a1b8143ef0a67108c8190189d0674720059c8239632b00cda2b3a81cbe390043a6f6302c86219565)
(br 110
(k 8 15 0x3cf2fb580d7b5f9dee44f04d7d22660ccf772212302377b9309ada4230eed6824a08944770d4300c02230b34cbe03ad85b854185a112f90c4e0d059188716215727e20eee3697cb60705a2c0b5de27690882dbc8dec279692406435097c4e0b05a411d0190cbe2705b683e667076b590692d1d4889c91290b516075f13d225f1ddd41ee0103922072f88ad8871d4881cbe824313c0a7b13cea834ae4858068dec434a88347442aacbfe75bc375f86ed241088224e3199c34160227814d2111382c1a4246032b)
(k 8 14 0x2115995b2ea2f90c5610d944a2b05833683b850e838872b329661a044149c13808142c8c0b0e50cda36b5c092e0638d0a022780f0c45018e8764561a0c56039d0e50623776316c869d016267102c2b24054e8e871214e99d0233a752e16461fa740dec2118cbe64804bed24e244ca760d250be4e861ed3aca75158662b0454e02a2109ec9c8c2b0540b76c91c42a054e91808869580858673f1ec56429d0395))))))))
(br 119
(br 91
(k 7 12 0x1308a9c0a399075e5a2146d620204651118d02acad48b068cd4ec606c156257928c7428dacd376a39a25b25791a2d642acea6d5e5a420cc4e1788794d6a36351b24e292a9045d1399a2d8ced02b7ca62ea896d64ec1a9981476a7274ee6357a7c93a8957c193a2157932a7638b45)
(br 99
(k 6 13 0xcce65a432e8fc3bd783f0d06024522b8b419cc33834e706aa3544a283559489cd124e8dd8ac36f8103c0f4dd7818aa45aca240fb51542289c34e8e6891f3b)
(br 139
(br 105
(k 6 13 0x1126b53834e6292244a3729ebcc60d39c181a462255e7383d100b219cebc3644cec18e62b23319659c0b12a9c6e630dcc6ceb50f05312af3986eaf35079c683308fd5eb5638b)
(k 8 16 0x4da7624770de756a0f0a8d8378904c6e431704c6e2d21b9d79c67757b19620f17f86e3f29855628e2890c4407abcdc5e65313c330c0fd8d2c86cb105c8e0d098c2130b0a886231a6a008d4ee0f538ef06c64e58924a6338921e05cec481b994344e471483c2967011b017b29f07a2cd44727c1e2b29858a482356304f3a08824355a98d3aebb20bc58e2d64ec770993712594e834275a88c734309d62022180634ce491b164526727a9c5a1690c46e75e4206f5e2484e242c3557b98358d03616af39bb84d3e41b166373a3baad8c329dc2ce75f060ec4e6a2944a9ce6af8b45))
(br 187
(br 75
(k 7 12 0x4e731281b59e183665430b13a46d945ac914052d0ca4e6f8184466329f486cf10c442133090e237c318cca0f1470d0c5a175e36516b22d2740a8b08a28e21630c86161a83c9d026e2637c526a63088e666ba03ff670baf0ee16c6270ca2b63033f)
(k 8 13 0x27324eacc7ccaf389bac4059a816333758938de0b298142702166163e6599dd6b8e1b1645a0ab1211dc6e051663e21602a453e4225893a630b06c9a66118b4513e0f3522d8c5539a241e3e3886c84ecdf76b0c423183cfc0a0614d9c1f36310ca66e0558836af2703f32388ccdc07b38dc7cd6202c666eb127c311216079cc14ba06f12339d1a89c08330db385a5941b056a59bb8283762425998c7d768a20b06e0d163e66606e0d17624182a281e2101f3c1671bd793a0a3503eb))
(br 203
(br 75
(br 121
(k 4 8 0x3745633728b42c4e03)
(k 7 16 0x60a94596fb1852596fce866df0f3054a32c5febe1495ce856552cb18372b0f0b2193a6539c080d0f32964e64e728a433096f8c30b03c05bf8206c12168602cca364e6cac908861390ca4412c89c0b0f35f88625a70919b7ebc410a412431537e4c431118e9c66ba02886163713164e6218a88e25398ac6e661a98d5e16052d))
(br 105
(k 2 3 0x2bda205)
(br 85
(k 5 10 0x9c1b4e86853168dd621657cc8559c388bd4556237770ba5ea1f3768af0b139f8a20b3733)
(k 7 16 0x1a06cc602c51cebc0d84a9a745ace579cc862d770e23e637131543617052bc4a66079dc264e2d4a616966741416bb8cc545399675121687d95e9dd9671dccf624241ad41b8999c66b30f4d80a5919ce98cb13581))))
(k 6 12 0x29c5a19814652ed38b41b02a284802226741e27023985c1311888210dbe9c4cd4e3f270847e37030122919ae85b4885c56365503dccb249824cca1df013b))))))
(br 111
(br 99
(k 8 16 0x36d51ccca1b5987a6cc62c81e350157c686aafc306e2f564986d2ba01378c90da39acce0f411c6b74abbb54012d4da361e0ddddaa365dd86ba6d4d83cd49c30d74d42e8b5dca3c15a87b985fe6728cfb82470486e636f290110dbb8d49c823bacdcc730f448f9d827088cc12b561ae8718a4bfc12ee3e356294602af450092321a2cacc241a2c46b20dc865fe0f6288dcc30968cc6b15984270c03707128b879cf14628ddccc786118ac37730ed658609776f03ce75e3203d55123503c0b5e0181)
(br 139
(br 169
(k 6 11 0x4208a4d7e4104d94652fd271dc6a650d105265b0346c5b1705cb6b20d8dc1a25650b064190da45764e0446cb216e6058949a032b)
(br 161
(k 6 11 0x82329646a5b00cac344a8d4347561adc563619448482b1901b9819435cafb762de5b3c0f309038326dc70b)
(br 165
(k 7 16 0xb41a1b2efac6bcf065d7ca10d89bc06895f42615896ec72a384d760f2601c22360f0440f1a34c563612a6c3cc9b73470365f1fb1287c35a2670e383c920c563673078c8b21913530848a0711c0ea6c320f445303c689b531337004e0a144ace0d83094120d2d909142b29834e633463997c015a87abd120d0d339a24fa2207531b06ce63eda2d59cda1903)
(br 175
(br 156
(k 3 3 0x2c8deaf19)
(k 6 16 0x294678b5dc1fad64ab280d96ddc0225530f80cd4192b0d064562e0ca8cfa031106a7516ceb2a1b488ac342b173a456033e8886a3e8db29382f12d3))
(k 8 13 0xb22289269282e4d214365d070ba0e17268ac0c29878d47736b1c6c326494c4437b24061e350d86534edcc37b24ec45128dab5078dd9276e6894706c1fa0f86cb6ee0d87cd44d3eb283e1b2b0188a2b2cd4cda07d14d41b1901b9868ca1a9ad720db28ca0c87ba8ac5c8d3684c06019a9260f2e80c640d0c9b46dcc0f1a864c603658323e8397e8bfeb7e9110d41e0fa54561b488686a0f2e4b90f751bcfa562e06684756583cda531b730bf4e6cb114727)))))
(br 179
(br 105
(k 4 9 0x339820f4a86c846a1f0c9be43af)
(br 95
(k 6 13 0x120b3849a2d3b5318a6504bb87d6a31a9829935cc64aa89e30dd134aba176cc36354a808aac54082513beaf)
(br 135
(br 97
(k 6 8 0x1f425642b1a9a49c2b59865cc0c9bc4c22710b11275b301a42d51b03f40909859cc3c04ac9cc1e0b191641625638d)
(k 8 16 0x4483c6e02c4e73851cc3d12377703ed40587a24e32ca26f7140f02f534b98796934592a8486d124223582378f90bd50a1b04a382d69518f98086d1b8b5470a094a9543989e14d435890da62aaef46e8da337878be0ba6c9da44c373497b26398686e26208dd1c7c379f4dce21b8bf5a465304cac20d0b825647d3486cc605c4cd49c4d2cc4ae87106b94d2ba0dc64c6de3390a678d0129))
(br 120
(k 5 9 0x537308ebc0994c42e60df04db5e1e136155e5e898b2026a29804de13552bc355d89)
(k 8 16 0x4c48a6ca0d218a6e62b0d2024310cc6a732119c46e536f0770f358ae54133bb98cb5e429ddc63604dcd5e63214770f6a8eec6bb1a4e0bceccb34d85c34132990c2c3bae8a6434dadc2e1e4c93c66121590c2d540b891640f3b8ac9c230b04817472a2990c4e09af1dcca3b86886123642399be0fe9bd3217158d5cc3c398ddbe145939ae86c1bc286e1e2303c771b886168c213b982852f305ce78a4287ae9380b87908ee3b8d8ee1ea60789868278788dbca6430d858350d0a6d65194cac6a3e61b0919)))))
(br 75
(br 159
(k 5 7 0xe6630d81e631aaecdc169d6ec342157b04e21399)
(br 151
(k 7 15 0x4294c02af2045b149393e8773044ec3c290448e2927094ee44a3028ec2413a381e9902a8da6121d81ad3097d3981a86064c6a639cc8142c5548a7d5e5376238a502091d83b472181243593993eaf29bb0ff0b22a9480f4d8d5a422e7c23ea8c8e29399462376ba0445305bb23)
(k 8 13 0x1369507dd976226ee8cba3e60994c559903d743cc233181621a3155d2115d5fb08402451b1d645530982982df016facb608240b6f827840405d18bcc8e09eeda447376f898bb69105be121b89cb24160a3ae85912f09f4e101a25bb7d09b942c5d2ccc776d20d8d41e1931802630d432635913f08482e735089413bea6762aa24e618eef0c1196d75bec3212cc0df84ec16270f1dc1e6a63037e13b1b01005bec3af03502191386e728dc02c3bb0b1329)))
(br 83
(br 105
(k 3 4 0x1f22c32ba6d)
(br 95
(k 4 6 0x1fdf2e8040486466ba010ff)
(br 219
(k 5 8 0xb54dabc1b3babc8459318c84832048a466ba99c3013a3111867d5951b7c24a3293b)
(k 8 16 0x1706c4e421484486324dc082b359cd12d2170883581331484f08919b4b487861551221673b84cd23e9a41e6bf330d41e1f3190d8142472864da267d21b0c022d0b02f46518484ed237586262d0b174a4ec169390c0acca6e716f008b4861606c9c352aa240b020f99dc36420286c6424635a8dc45b7b7c2f52d1b9087c09398a46eba3689c357786422e647eb95de6d0b133be1))))
(k 6 13 0x1e1b0b5a213270465211968c80f1a95512522196c085aa30b0e25d673b8ee0b0f701a42811302d1c321b0910219090641e5a0a348bd46e2301232815d332bc3e2103))))))
(br 139
(br 118
(br 145
(k 6 13 0x4486652096c460279492498798dc3f51a84c49239bb281349bddb8ca0941218698db086e436509adb3c01f0452091b0a4de130f3170b)
(br 165
(k 7 16 0x1d464324892434fb03cc027b0900ca45a2490c192180424193d8d4a46e2dbd11b062547dd06431084349518b79e218881e612298d68864431bb681e0841a24fe343fac713a6318c699c3206374501e67b318feb1c77619bb78350fe8787cf66092462418913)
(k 7 12 0x82211b914252d97d46456588c0d4e458ca6b0b90e641905c325247105653c0651606b2431111619009191c866ba7091820635a4c8e650328212b20b94a9d842d26a9c08838a42e4d0373)))
(br 113
(k 8 14 0x46523214a58450d0bcc9c19318484e0491c5223197f4f09418d941941590c4173527090baca2747175344487d3e822eb291c311a802329ae6188646a20b1949d85b2681d6409272181a8b290259646338641a6127d04ca23730303e1d7312807488c856c65210b056a29298623e8e14adc190d2304119249585675148b8959e13320a6cf24848825b2716d1c0967a1ca80e3500c3ac12991c4a231921b98c24789a7)
(br 121
(k 7 15 0x212708e2b27148352c2109d82629e0572a891f3983c6d0b9cd1262167b12ce6112f616623fa319125d3108ac10b88d1262171a4298e947b0b625111491c46961489d15fc2298d1c86112d88a730d07d1a328d81ee61689a7294626320cc7a23d830897048acac6ce18c627b0b1281712234b0c4c65228816294b0f1cc86298b03)
(br 127
(k 7 13 0x1146e0b11934215906d9b41890da1ee61140e4e291289a7f3d88f060bc581c12b20ac1c17128ad043e9799b49e9a53731040695cc93c4f73230c607bd93c1a56172c882e60ac92e646163265)
(br 112
(br 105
(k 5 9 0xac62730349f2559cd13065b1d4e647a2138a4bd588581712234b086891126c3231736d)
(br 145
(k 5 8 0x2e25148348e761382486473a88800b58d8625b1702e3623890b)
(br 100
(k 5 10 0x164311816b921aacd636171dd645987f562833688c641ee689)
(k 8 15 0x226b39a9c7f4c8dd4e73010982c11bfa9c2c8a446737f1ce9c041605a643fa263baac52231dc2d4e27aaadcec46448869248e189ac1ecb08ad88e072b0b8b651308c12db58d8a2b12f94c32565e94562312d8dc5c188b898584a8209ac53e03a842249844d46253d9344ee37830049e220ec41c64770f7302c9a2500e2515b9bb81627121aacd3e7d2ccb34fbe8327f7da3b9b949d82d1885964fea71485a4186e884e0b1fe8b25aee2649c1700859654e89471a25d9b1880e4d23a9d3659777305eb0a1fd0fcdd76295190dc3fa991345))))
(br 114
(br 105
(k 6 8 0x36370ddfc7653a2ce9120be880e7511a58e7166208ac52a230a48b1a29c2422b114c5852234b1d)
(br 133
(k 6 12 0x14e1ec0e9e8d03c0e22a7270acd61701a9309838ca1147035342ee6025b2ea5e97aa61307591f5d2d3293b16453639fdcc46a719)
(br 103
(k 6 10 0x4c93c1705c9c070b399d8be1fd27a640b139cc9a7643c90172714dcced621e1d082161cc4aca4d3b89)
(br 137
(k 0 0 0x0)
(br 135
(k 8 15 0x184ca36144caa6315b27c1e29a7f4c0f4fa495856145841a199d034324b53188b88e095f96c5b6503d1607239585c9c45c28a392110b6ee2cdaa36850706d93b2214262d4c138b8248b32e4ce819458483e85e2d4d26223ab216d263aa725092ca1705d3e0383d3eca162526c489f354c408b550a0e1715a98d84fa99352517120654c3c15a993475cc2fce875d207a7c0e567329)
(k 7 12 0x22292f8b5624a88c110bc5942170aca40b0903812073fa38a673118d27164467308dfc0a46ce71a16b11cc4b4e32429f5620d8750b327f11c4a7344d3a284703c6ac5767f0a48e14d881ab10b114b))))))
(br 105
(k 3 6 0x832c9cc741631)
(br 109
(k 8 16 0x4e2e2146e6706a9b98ce0d13849342b01cbeca170c4561707938c98d7185dcd1c499f5cda60ca085ca46511ca21a590ec9a456784e450c94b9bf8c3238ecfe4e066c4feb2cf10ab35367a4cc3b13fb9844a5bfac4a44406b3d26e6110dc4e520684cc873292884e2904cc9181223358228e5489cb119064ce8a13a3b9d3803a991c53e5e48bd44fb678481ee3f5038e79e224f86e1e070310f377d0888ca63472e594c127691d1a5229a9c5223b229bad9246948def43652a42ee9d079b4444ceaae0c5abb8b6627344d9a147767450b)
(k 5 7 0x108398ca611582a66885cc42c10b2c1c1d6d5929c2eeb29c2ec6024ed64a7455d)))))))))
(br 151
(br 165
(k 7 13 0x561f0952b39c297a2f7b44c02b10f1ce04517294c26159cf847cec18abef51a1f3f05539d88f84d1bd601e26459d5988ab33539962451920d3e7322d782815878cabc465f064a2754a9945633458c295158e63e651fa0411af49bd6f)
(br 121
(k 6 11 0x4092a8e01cf65947271184e51730e62b27154b302fe04c228f97f83af42913862af817f4f3243e0391a1a4257938af7301d6604ccaf3ba14af0f05)
(br 117
(br 99
(k 6 12 0x591184d790a0d10422af616e95e12320ac640f398fc1832749d49e34af0c8d514aa08c1f5e5581)
(k 8 16 0x9d851a87c730f3b04ca6290f7244f6b34fa288c1a84ac41a848aa3e8a23046196986a048609bbeb033222aac43c12064241ea61290cd255399ec8b3d848126a398789859091249c0f984b2516bc471a128a41d6cc1e6d0531b3a5355234227503cac642d90ac8d434a1148561ee7194c1ee9ee4e60a14f616e153a3d8cac83c6522d66bc1f983c1f6f61935090699d59078b26a1b4641e35128ca4f769730cd54ec45b4a8ca619451d))
(br 118
(k 6 13 0x638663f537046f61b98c3cca07bf9381388ce622417f1459c129861c826e3211c0914090889d02020c93265090e78e4e01a3)
(br 120
(k 7 16 0x1a249fd3c651980e3e9443482039fda40d335d1fd3d1c1a4660e755d25218d20707e669bd53109160d208cc6b1a995a5740441a763334c69fd7a02194ec9e32945a68c24373f8ccde460d6855d130a4860530a1ff611280ed60cc220f6eba64974a61351a78c8f69b162ba5300c29a80ca0e6ab74fa2e6c32ba620c807196f2307619133787b9820c0e12b2733b55)
(br 127
(br 110
(k 8 16 0x24a89accc42844c67d5d81ccd1c1125245d6495e885089ad45fda42534a081ba14c6bb24a89d2de60ff331f49a491458c1fe07fa78ed321a052fe49871843fda427068075e926c40d28bf9188861992983dcbe8256249041a5b0cc941f6914450bfa39a60c0ff144cc1a41088ac1c0d8b0c61a1fcac440d15b491ac83f31d714ce3d99c3a52896c6ae1c51244cc9e990c2a12281cfa777f3b4fa3a13916f5a41d5599d523faf43ade63ea849a610ff2b184a614693d99c85339986b488bcd447093cd6a2da2854456d2237f0d6a25311d88884f0894c1c4a30b48920f72b4173)
(k 5 8 0x39837552c9cc730d211a4fa23aab7c82733b022332ac56d32a7327))
(br 112
(k 7 12 0xdc331bde84e5939bf8c827179e38dd627f450aa0f4ee38dd66b1211cc0e7f9931c1a89cc844277fa30510ead88e093495894cc1b86844a669159380934ca8a64e259100e8e25410fe8e34a6c0e215b550fe3e944226929838c8d4350f733b)
(br 135
(k 7 15 0x17a1d1a41a1d1300ca81a69d90029d65004362c0e428445d490d2ba090700e6d5d7f47590261e850e812691b56c113583ac86307b489e5d03aec446b0d2b022073195b293831009f980e26b49b56201851a40e3481cad74010f0ba920ff5d8e998695d1a474bbdf328956933250d5071280e1fe03b656622ba2e8a60894ca2ba56698504c1106b4885192b0f73)
(k 7 11 0x7f1fd3d62110accc0711ded8658b0d3c2b110c6072b3327012661fc8c2f72f8343da40711846077f111a466074bf7f692336ac91a33046511d09e39fc11e384cfe22e632309cc7f27228ea07099910a0f04ac46296575fc640945a3)))))))))
(br 127
(br 165
(br 187
(k 7 12 0x5c5619952f80a950c848749d5947cebce61ec34054a86f5eca0946432f1d7b98f6634e85ee751b8c95918652985c65732f8298c1b97e1446320dc1e7821bce9cebc3c0f104b2950b95846af07b98f81e172088c32ac8375fb599a6741f02710417b6af18833761916748141e0d7846171f89)
(br 179
(k 7 12 0xa220b0a7824460bef6466135825645f4e87f2a0f0ce460927d7b28a1612f824698497d945c37279447b0f0486e4f2308c9e172fb88fc0f30793c7737098f9582b1f06427aa464ac1a46e60994cb217609ec1e3f3886707c08e65f831c63f5ef17d4deebc377194426171f89)
(k 7 13 0x1f4483c122da242e6505d121225a24442332844121744f7ee85b590c85d7c128cad32a34ac834511739da82342ca85c378939a981e0dc9e4642878c8850ba94658c091984654ac370d67b5b22d9654a135824ca10f421eea51170ca69090fac88c04dec3e63bef5ab0624015787c32237303727919ec64190f3187e65952be1)))
(br 154
(k 7 12 0x8d8e11bf8f82f5e221049452170500a82296904ab2294e88c7f038fe5247410fe82555783c5c171283c520291b4c083e0115e2b7f6907d3c693b8feeb0ba09aa5923050906e535abd95e250b87b98b29d07a94599285c1229050089b411f0f669732c8825217713b)
(br 118
(k 8 16 0xfe8e616c4482f6817f2071c213dcc82411c0944f609251bac1231fc0a4e13b9b282e41145cc4a6d8e76e950bb29788a617dfcc2323585c9c23810ef0e653585c69c71984e690bbf84ac827076f8a4492f304f33ba2fa846949513af0c14b488d2c16f052c5b20939984e11904ca96c340bf9b82991875ec1e271225b049391d94b2176313c0a03bf8e67f1f116ff921d45)
(br 162
(br 98
(k 5 9 0xe6585094143e1585c3b3f93c911591a641c4a324c81a2733088ec1b9a53223197f01)
(k 8 16 0x759016cd3610677363e810a60a71065e35d01e154a4588c3a0a0e9f9c565ec459b4c212ba8ac332ea8bf88a92228e8612acbf49340e5956530b95944ec7d289993c1c489dc9e0e29142295ec28756e1713c2e0e562c85fe6e922287526172729cc80fb85648742791615921d3f120d569b1f0d275617700ea1992983dc2e56822981fe6629038b2921592444535e81e0417ba947fa93e874acb92492856b75f83b7c17b80267a52b11512319))
(br 110
(br 158
(k 7 14 0xba7661138343308958241b844adbd4490ac5c0683945d67f47044d29a3ba096c7fc36d00e8e124cc6e6903a68128541830078564cc85c1316035a65b0fd0b65f02f1a143e53a4f116c12077709467724998cd21113822690918c22490d2b23)
(k 8 14 0x480e223f94c6ed2df00245110b7720f955b4938b92e56d8c5b372e4f64a66299dc2534b5a08224d18cda3711ca29a024a2c6011c4965117c241d6ccc03934cc1a69df145c653026640693cfefaa9370dc37bd034126908bf808bf1b98da6662fd44449e0e461d78ca253252650a318064c530091444111b8393846118c20f323da746ea6009146ebe82562481c56318de640103ad81b8098c3cd62b27244940d1d837075bdf148852b4117))
(br 120
(k 6 13 0x1366326d92820dc9e0fbe0decd6a0f31a6c8c215a84f136ae824075ec29166d05118da23a57b0f62605459b4473a0497446c69b59)
(br 113
(k 6 10 0x66eeab11a944211b380eacbb8663711cdaa90a1d138bc46e4508c66aa1b8660e19de87407118769565ec1481cec17270ee76b23b81d7a092f40e96273363)
(br 109
(k 3 3 0x2122882953b)
(k 8 16 0x18c8a3705c22074d06eb7be09e3fc8e090ee473b0ac4a37c310ad998114b10918264e8fe8e963b84c240fb97b868360b182f6a419b8bf911480eb6174b109988a37df0944246aa0dc844eb201a114b2332849238bc43a76822709d142108c9e6bd37759155424ce87422e7566128a2708cee307ac091d9d210744e2d8488ded641417208340bcccc82ff4a5a85c520a21228451f2704222a53d8f60a33593f)))))))))
(br 159
(br 117
(k 7 13 0x124b059ba0b1a4e21239d62a71f04c7f0a38b054e362d86d4e53a7984a283e9d6f81e260f83d3cced2407d5e96c1450d53a813dabc1e5783c4ab54b13bd07b097134944b33b8646a7b4b1f80949a70e6afef608217539959280485c848a0f3d8d846d5079ee56d43b22819412d88c427b09591d0fc35178a580b8d9052d0273b50fd3a4e0acaa963f457f)
(br 121
(k 7 15 0xd94eb11f2e8ee0f9fac28b11f429741c29f046c633dc2975931a0046cba1f1242b078a24d450081d6c3106b4c565207d55722b07abc622e07c1f2a4a963887c0faf03c049c172a98c1e11d795eb302fe0c55e5981175ed0a2eabc171a263dacc51212bcc60780938aa776a8854a0f3d83e67b634b1d)
(br 118
(k 4 6 0x7d2705a04047b098c6177f4b)
(br 141
(k 7 13 0x29c7d022129ca2122cad562c9148e85114ac5967d8d06b4e7d5eb2dc28a53a4d42e13e84a7311e794f62297f38562293e8e809823f82e2b7d17762cf096580812451d7101e92c9193da09511b9b4290480805a4c287c3a097113)
(br 133
(br 162
(k 6 14 0x7f8d5c6177d2b1d42e2b910a42e92b72dc0f49070ea02710f8d49c4f0384434070650edd49658746a388d49c593ab2e04114f83fc9f0ba486a69022123)
(br 158
(k 6 11 0x388c240e8c91442022d81c3185cacd626bd848c67b0d7101309190740734ad9d9a88303b0c46123e0b80e9a2381)
(k 8 16 0x3d99c097f31823e30780e455f1f0d2561d0531a69024d2fe134fa523a761593856469899d1414916348437318298d010ad0a4698d0a1e2f4040e12fe18ca4075b428e8568b45190056a1faac41894825631a49450acf6fe138eb884704835ac61bf914ac7c6c1d1d4ec2b2710862ed4510a3a310c514642b16c641e0392cda19311f07cce1d01c4e091918b88b80692dd34203a698c08073b6180e1a410feb1a90ec4e119fd7a3202238244f27070b6324a3f91a76270cb1958024d18c9f017f0989427048341c31a589a7d0d0380ec3271d1735)))
(br 113
(k 7 12 0x7c1f1084842074d0ef0a250f90a1fcb1a4243703a6899822b2c534fa01c6c01ca614d2facb04c6808365e908aa171f234040c8087c8d214506a555aa5614121f134b20d6a6718c7319850acaad51a848aa354b08eee55398ee963efe188327b3f8d494313dda91455488c43202211d)
(br 120
(k 4 7 0x3cc45c014d98c62aa18b98024159)
(br 112
(k 7 14 0x9b7c577a00bf8c601228e80e2a9f892404afb04923191138b61379cb6a22aae46ba66084c3a0700c7d8b92a4abfe048acd94903c1315b041cfd40bd576d25153809144a3a07b7c3a0760de8f9837b104a9c1e6c83cfd4ed3e84b4e3a59813da0f0969dfc635a9bfc1ea7bdc309a5a8ac25fdbe13470c5669b0c17f1b2ac18260e00ec802b50f73)
(k 7 13 0x2f51adf0e8161d3129cfa2594e4f55f360b2c125382b0b94b7df413c2539f4520f1a5d8521721c1ee56fa3ea590a630b91da407517f1a49a14d38e808139b80e8a36551143e60f0ee5b2b7783c5b3593c681597ddd3a171b3543dfc6d7789c73128a69c7404e10e9860f490241cdd077bc92aa2481d344c04b840b493f81d7a3629d14c6011d3135)))))))))
(br 135
(br 91
(br 117
(k 5 9 0x1be1096c826909590d49c195a83c532a99542d2df7328c1eb529)
(br 112
(br 162
(k 3 6 0x1dc77d94f84c320f)
(br 160
(k 4 7 0x1064902ed2294b0addc2b189af443513)
(br 167
(k 4 8 0xe91ab65060d12c31d13b8fd8ee1e9f)
(k 5 16 0x62190d6b34f96d845e28310892ef0d16f4401228caec260685c824bbea7))))
(k 8 15 0x2d888625983cc3da49a1de2c249c1707b9812b222c1ad208c9926079acda40f74ff4be9a28ba72900f188bb981e52428a58c954502f166d59190314d2d809144f83534b64a16c4576a1034322e34864d9348646a9ed962d4c51348984ac8561702f166b098486904a7bad80f2b0b96d8c36826018b69194d6125b593642e5b4527314f6770c81b2f1139845625354340d138b86404d915a2d640b8ae2db28ae609c1a96770ca7c15889f62d4e2ab18738b4fa293e19252935)))
(br 99
(br 158
(k 6 13 0x19cc6a55ab158224cfa69699441d3ac3369a8830234b153a32254d5bb691a562c10728cd22264ac4de6690901)
(k 8 15 0x63779dc7d02114c53a320b994220719424072b0107755598c47c32952506a62034241707a58f8c269a09546a34a453e8307a2d67121702217892b010aa171f158d70ca432ce869b546b453ab33110a96324ca5e2837732452118d0f0174b3114e6908cabb83c7c954d9edc5022d9845b26b0e544503844c656328b9a938174d84a373500ec1777118a254d188cae877598641ebac31f1aa0e69088a4519f41cd201cad34dd3e88807dbb9a8c48d0f00eba32b32ff5f311a1f0f1a865aa9ea0799c6a1f408ba3119e109ac5208c836620fc10173))
(br 83
(br 157
(k 5 11 0x6ea6312240ff17079dc171583c64260d868320f731f00f0ff5b1646cd40f84cf60f5b05)
(br 167
(k 5 9 0x4206512428b18e08ce8bc31dc811ab4c34ce1945ae8aa40e98ac0a194b)
(br 162
(k 6 10 0x1587c320e511fd8361f1aa2444b307e08e207d8287c320d43e220f83ee8982f567b04aa650dd8251530706bc26581dc2aa65695d)
(k 8 16 0xf82b0ff07ce2816b33a2f0cc90f8c7040a0c83160908d9c4890b955820a44954a13eb4c5dc62a83d7c7d2c8544a045b068ac7c0a1883c56322fa2419bb17d2cdc0f36a7d164e814323bb1acc24d54c350d4622e0ff4d6742f9d4ff5862ab890ab11f9b1445632260c281388641c192b4b04832264ea6d6631318652a4a04c1c122e825d00ec15d02cd2071318d4ca509c08dac31a47759b1655b28b36a98770736ae9a8e5175bd54c2629a760d162eb68c809348982ac8695310806623b82e96131f4080915a98daba1304f0cd4350527))))
(br 75
(br 117
(k 6 11 0x581eca272085513a5b7c8402d24b205ddc28599d3d9ce44350909216098913aed0b0f13073552096e149d0bace2419109ec5e2120f53)
(br 113
(k 7 14 0x1669850aa164113848166958c49861f31644e5b209ccab0a89010ab0a0dded36c12ac4908892aa55dc04acbd8410f9848c84185635302e16290c39b0b489cc521789310a4c10902f0cc300ecb2b2fb044f0a8300e525f15bbd9c0424858ce313d98daa1218b8cff2c107354e73ea636214b6751aa48ca5b071a465077301cd21a9a4249c552d9489231415d)
(br 120
(k 6 12 0x296f8b824b04a607650901cda415d1ee15643528c3d0ae600e75412505dcc41290d308ce8bacc48314db98538564aca24012955)
(br 114
(br 133
(k 6 11 0x5c1ad5071a413b26d0940761b64dab258808ddcc090b81217652d9380f75b12ef8aa5b29)
(br 106
(k 5 10 0x5365856174913962492cd4dcc52df1b30c52df1589449651edcc2e0966d3a171389)
(br 103
(k 6 13 0x1644e138f9b7c2b2d916070894cd2b2276f9ce14273984f779201d24a6558932586b12989dbe730f)
(br 97
(k 6 16 0x1920f0d144ea2e0bc48ca113ab14be563e82493865b0e52884524fa1645848227d59838aad2039a56c176d5912856690b8d263598496c9c0b8346f7c0ae15aa59bb8d83c1b8973)
(k 6 13 0x36c9ef7683c56296f817069946c9c768a46d12090248544b242dbe2908e1734c297faf84714b7cd2be6091a72c0f399b784b114839589ebde0685c12114c9940e5b2701)))))
(k 8 16 0x1f5967294d26c12b0b0b81ae9089cacf0b10a1e67189b5ccb2cb53a38a6272c8481147698242fbe3e92d32a708a7cd26c1049484f502f94125ea0242e4e6eb982f3c08ee9420d09139646718b9a99666303ccc4cf6234d2d4e1bba5f526520e0dd42b61715829b383c620e1715b98d3488fd94e4b08f49222ba11ccce6e5239ef8736731acf08e3732c8eec11c25d7707e97a9be590bb87b45da703f4ee6e41f19b4040dc52455d60925cc09248580e6d596f9086d21689881fd60924da830af8c2c6d418510715f1b980fd83175319)))))
(br 179
(br 103
(k 7 13 0x1a65b20acbd84f2a059cc640585e24ba622789ec629d024ba8502edd13824a6ca859d5910ae659198105c1a652d824890782e89852d8592a2b0b9380f2e8fc845ccd4188b8ad122c66c627707a849ae61a9cc9c0f1886e8519411f)
(br 97
(k 7 14 0x1de770ca4d390ae21f3088ee375d0c60b352ce04e21fd909efa0b34c174e1f3065a2e3620fa044a409dc32b373064da5d27ac85f2010652c2f041a834334ebb15894b3272c97424c15886963710dcc6b32144b06d9a2967626a0684e738b0952e044b0c5ca1a2b138948273608f98239946cc425d192ff)
(br 133
(k 6 9 0x853699c0b938a4d429810c5c43e3bb8cca2680802a540a7564388d9cc9c10a7402365b2694a2881732c9c40f9c46caa4d29c1)
(k 8 15 0x7c07d88e2d922a09024e2902e8e6105c1a5b0b1486a17271f05227350f83e2b4f33b58a65459d09d02710c90a58292ff27a85612cdd665ffc21b8a5343759ee89651a79848413296cab20b98a42e361a9dc3227a8653ce1415858a435270ee36350cb98f916652f82c2f1202cac622729c7d474f309b11b22f38576accd229c96692ff76af996659a79f090a1f76e5a280831553996512398c4b225ac43f574949b4053a031b164e61b448a41b01a24c4191fa90b88e62f82c64730d238320c82d7cdd20d23848ea0c83c190b9fab999e8eb94d1fc1))))
(br 59
(k 7 14 0x6f9ccaa0bc4988629d0c83c4c312e8d946148cb12034512d867330cc38901a2ac4c4ba2c82c42e1d191562266a049a4820b39a247b0c9084d8b4f84f2a264590ae6415d71062159ad34362e6ca7c630c8ad1d0512a7364940b8841a2587beca7c1e521dc9613951a83c9c770c83dcc7c194e87dbe1a5db2a0f1305)
(k 8 14 0x55398369bc483cc432859d4620589ce6a65d14c1382d4c62c76202c2b12c49de1f31b5345350e60f53189746425158649aa734889c1529886339da8c575c42cd3b120f22a454c14b509c9f70ad10283cc3773984113b1ad477689a8ee0f37b10efb20ae74ef061dc9d125085896551402c4aea730d03d3e6ec3c11f00f3899d1886460a742c3c5903dda1607d191412c08e70a0b373511c8b4a94ad2b2428d5cc4e2a8ad1216e24ea546a0f0526c1f68303ec641e951f13)))))))
(k 8 12 0x1a3b8acd6120c8c5147374984564e020ab261a960b80f010eb992d134603c6d4600ed432a31f5788360834b6554b45053049b31b4e041b31b4c345fa6da6d58906a5881891710a0f73271161a272b3f235625e9b87403e39126e1883c7c89159ccd5634604a245b159542c0b04935a48307b8633e8b2c47665c4c7204331a0706a81c711279461125d8ae80b7302e24bd248dc3a45550503ed364f1cc2e314d85abcaf053f13))))))))),
  (br 162
(br 163
(k 8 16 0x28fc11188bc931f81a887d11288fc11a15717639a181092c2088bc9e30944ce6d0355045024fa1070033a8ab0a389e511891d34e75b883559f5d863ba0631f3e3e888722f492ec1c7e24964498f4d570ce0523924260991d26bb27cd89f3f135006cd54e75ba687c5845c531368730d08220f8aa1c49212b82a06ea7e3a85c929a24cfd02b20e4a7426a27a1c425701a352628a682a93278050342621a214c22a2480d5e61298a62a0187d764f0398a68c8495bab82ac2108fec93510b22a396dd0868320316e5ea253070067249471b)
(br 123
(br 161
(k 7 13 0x1ba4834742a62393557e02050874d8542fb4ddb868d964f6420f622870d145240a0603492626f00c0952754394a5628936dcd727b040e4a08855622b128c72d0a845636e4206a3c223e2dc0e5b88e38223a47b3ac404676f19)
(br 126
(k 7 14 0xd2616b159362e05c57060701190ed96c7618d2076585536c75a8f818fc01daf843f0080dd43306864ac6b07465360cb9c1a6b75171a6dc152dc64729b01a6908a246868ad6e17034175b8ce3ad43485c937a4262038ac03211d9c40734adc331715834c7544335c3256070b8c1218b56a024243adc1a751583e22e623f67)
(k 8 14 0x2054a098f83e062b8929a3f89135b26919c26ae1984c9c4266adcd60cca29a6b098bc389a270eb9302214f1d566068b81aad9b1f09f2ea134342660a48b822493063427360103056173b4088f4935a68fe24c41f0280d562a80f1d1a64c0a25ec6b989241d87f4d21131bb08f1d074f00e621880819ae65838f8d66f098926987008260880a940c775988b9aa51f411a56e5b84411359296e87766b9d53c52a890c56691f2d19)))
(br 179
(br 105
(k 6 12 0x13d36261e2393cda190649e6de11b09c566119c8e1957c78623f4f34a08261d1a8c211348431e1e3117a6b8d238d93c116d5511c1d2b8fe3d8e9a23)
(br 159
(k 6 11 0x571c02098555c0ad0a3ca27e03cfc32768fc3a62042311757551f204aa4d388427b409fa7826550e9c6ec0648afa69154095c1f18874fce2ba3495c108a99c3a7e711b)
(br 111
(k 8 16 0x1743e0893c8cb25e81e548bddad6eba36394e2ea2e099dd5e1b06e1e313bdd68e0dbb95e2642078d426318d272244605c3c62ba3684d3e0413aa41a0768cd2712987b8df1ebd6ea788c35e354dba4791ae88fc7189ba8d531b1907c814f448a60f188fce35538aea28b34d878d43722a6c85aa3113aa51a22a9452bba343c17310d1f4e218b85a41f4046c45b47d1588cc15d6717a362358837213787a94ce088e94a626d1917486710f844da691357)
(k 6 11 0xdd46011ce6b098269f627e1a8ac3ebb2ec3aa23f3e87e012357153021f690cfce20b583455069444cbb0048d121b84c7e13b8a7d886aaf00a04ce0faa9348271c76f))))
(br 187
(k 7 14 0x8a130062e01a38ad040fbe80c6caf50ac8ae030d4076a1b4d24c463f09c8b8e40aa53c0dad5f42640ac914140f4188d521449a36af59228189a76720e46c2b8baa856cb579f934cc14526113b2984c851f022a645355707c9e1b0788d3e0a3f06c6a7203ca60c8f8d69e1b1182af4355d692d)
(br 195
(br 127
(k 6 13 0xf87b89fe9b1868411510f4f969020d55075346b0ca088219268021f20945f5b6591711a153085c3c4135126512d20854655207b854eab2565d904ba3f448ba7120855123f8d47)
(k 8 16 0x69593e9360da92e596a234945522be10032b5175144faa96c8a3268e2b9456e9f0c53e61691dc3e548c99cac2a46cac341b0aa3d087d288fa611917064ac0d80974031f27d535e8e822382a5333aec3b46238558223f5e79f534192c82849a7cda3a76bd06a361f5703f600db8d61a9f1d0513ed7c73eaf4548ddb84fa8da4dac3e2222a04454fc0f9dac4ce5322a341b0f8421e02184361a0f15b832b2a915054fc1f1d46c9e0f054f9593e010751a0f8fd8d61e30cf88c142308ea53ebad25a3e8ba3b0d9522a8e1f552363d9f9599e7d27a680a5d114fc2a9f2d33))
(br 203
(br 105
(k 5 8 0x16a412a9340e8c99c51a8a096a3500a8d348e7623)
(k 8 16 0x128e9462609474048e3484411531a87c0e9f64c2e6901238d81f54422323a0b8ac4c8e8219c0401134d03c14a533837412c9544ca52a88c1455016f0b7078b6e4d44af1aa683e3528cde01b1112789e0a5b94c2604d3e3a021f0da260f3514a3515ec53f56e224f03fb49b0d08c2224f052b21969c400888220a20934ec5a72142512b0b83e6052e8e9c40e809c4e46c470eaa8941a8994250de8753e02050d4e44f252d33))
(br 211
(k 8 14 0x251581f250c5a50e4495d082fd00474a2d636089ad341f88944464f284a2234fb489e0cd095935bc018fc44762a44e2212a7c1e2cf51431655206d0ea9008841684ac9a720a88c5143174614f828545d1188958a2150561cba2369054761d864ac511ca189f1529805a6f4b40fa61413b37a8b9c2c8f888a01e76b0ee7c5c0e93c946ea1e853e4f2b35c5c9a66138270cd0b784e013347)
(br 91
(br 159
(k 5 8 0x1746226a84644e2b14a323593d48a12b0b8263976a69d89a7d51)
(br 105
(k 3 4 0x7504aa91141)
(br 199
(k 6 10 0x4521a8cba511c968d751088251106b5d428607b49d98e209db7843189443208934ec948d2e84ede51690ff)
(k 8 16 0x948676e9348d20a09d3d52252180f098041a231913b487f851519f4a31b9b49415c9a19d87625e901373f481eefa7671692788903dcbdc1afa59165bc87084260a4f2d06d1352394a228c48e4da764a430642709c5b86576f28b487fd085a6b9d9744d1693c07ec6c5a77265e6449749e1a8173b2b8a8164db407ba7e895b617358343937e38154454a0803420508482553931ca25a86289641b0c61e845d2896b48a23937918fc575a89c7510cfa1a276b87554b5cad5cd65a2caa45917129c9ae750faa930a0a8934596b3b0ff11))))
(k 5 8 0x234344e5709832511189c272bd0b782b1b4542531a10d9d8aa0c42657422533)))))))))
(br 159
(br 146
(br 120
(k 5 12 0xe3143855361229178010917a080e3244c8a01638bce239cf0240e49388bc721a0517)
(br 175
(k 6 10 0x18e63b0cd4023184c3a0d8083dd90e93515c43da28626a22b897e314e8343602ae2d162e2723186cd20715)
(br 125
(k 7 12 0x8022d46f093a4e8f8c4bc0f0f8e436921a85402210686c1c07c7251491463c51db451449a0200854e2098f8c4bc1f1a854360d8560c1b2106c341c5c850d4021e390f86c1897885762680824a284da6966d07173d)
(br 180
(k 6 12 0x35318c45a18804ea4781c2a3f00a286a15c95f1ec6a3a8022e0a26cfcd27d108a8793c711a82abd211b1f45a0104fb19f9c4fa928a2f39)
(k 7 16 0xb81b5b05631370d8b9f87a720b86c020a0f43d469ecc54a1d098071f6f0f69d31529785e0853d8c36e23384d4a0f10828be9d1880ad8260f5143aa507a6e8d09989f8049f2f83e63872f04cd41f10f7e3a21710fa1e0119d3b060090828e22f108d8b80517804620f3daf97e0538dd80f01388846c214f2b4b)))))
(br 134
(k 8 16 0x5d85e66d4911c121712d780928aec74923e54844be510381282670d4ce215287f1dbc1b8b47c2667570d84a451b8b1639ec746e6218c6eb6ce0495c8a31410db884f490be8a7113c4c1c1f3189c5c83a88e84e09d1e0ecf6b0be8a5652471e826945173c0f0fafc1c17cdd7e0e3a1b1707d1a57253f1143d250b99c12826f48a09a48fa17128ea084a273f0d828c1371699c82139ec9e14442c30f4be07279bad84f2fad95894289b8b8e9882b0385c421e9370cc46c0a09a3a62213186caee23f2f)
(br 178
(br 126
(k 7 14 0x1b4bc4043e211d0045a7e5d19dc4ae11e1ebd06908658603c04692157048a8288d65aa104813c31a349b47404ec648e9b2021538851bd418845b67029c42aae2893ab6ea388541cbc3ea0cbd21078218d758241ace1d010a926511f8258c6a7139)
(br 121
(k 3 5 0x5d2faec5e1f)
(br 174
(k 5 10 0x1c64370bcbe76bf3589c49358d6be251912ca26d89414d504188f80ebe394d)
(k 8 16 0x449e87039280a8e03af80a12178220927ba9b44f2e83825050f1b42f2ba8968495e89414ba04af46e8d710055c072b97b3ad84f75039b41e2bb1c512f2d11e075f2783d9d346f3881f2bb2f94414072f978125f57410be8b714695c5f279d4ae0f83a2cbcc423cae6e0d5d01d7c9e2b81405850f048a8ea2f91281c0f619b4ba07378328f052b8ae725ea3c0e3481c740401228e58cb41cce804050795c649f63411b40204b897445573115c13191535))))
(br 174
(br 121
(k 6 13 0x3c9cae1f0016bab0743c841143c0109b5938de0109a352d035e0f514260359d622f9b84c3d150f09574248f5147d761b11502212f31)
(br 106
(k 7 13 0x251a1d095762616c1e97aa687c26ba47a3e6e8a130dab8325713a041a2fcdc765c9343407138357d763a3481cb66b81d345b26a8a7c4d0d1f274eb275a4423a365e1b53e26a3e1d2c63079b1d623e268480e6d178db8826255d1745737388240903b48021b6d15)
(k 7 14 0x5c9ac0e0f03c14228e58c02073518c0207af0721e010b6511d05f1d0fa16741fad604a3a0a570f1912c8a573881f8a0653ede572e9b8ae1905354116cbb04b583cba1c9aebd9c5f17c357e050ae45370644f7e811f48a012696c34d41cafc9d0209af151ace18d03e676212e8e8c635389c8190f6a857039b9a484546b5c86bab212f1b)))
(k 6 10 0xa8240e1c9c48f29238124b07178683138854bc06b3a7442020f04871068e8240915075b0c4029d41)))))
(br 180
(br 178
(br 187
(k 7 13 0xb4ce3903c5aa91b1f80a7117aa81cba8a46c310d85e723b4d4f8c6290c4bd545ca16906c8aa3014ae392d2a8488d498932783c48474147e4d1358e4f036420a0339348313d80a364201945347e5e4b23)
(br 123
(k 7 14 0x21e4d449a462a48c36d24f234aea9039d74f253487f90c01064630e008fc1d032f913ab71b0c908322a0c53a1b2aeb8aaa22e3a8fc5a552517dac6b431103718854ce46358461f2feb9681f26b33a68c810ceeb9341e25f5b9060f16d8656f526b855ac6c4193bae2303554f9483e190a26b111b2f80f724f5c6caa9f2934836d745916be9f438f)
(br 195
(k 7 14 0x518fc548dc9954a95f0d21aafceb4742009d552be3095d54249a1486b466d064042f9645237155702aa94313a84ea9f14828fcb4595483231a11aca228484ce150c8d5640f76b9d48f527d1b1ae9f3aba4240f728aa5ae9f432d1f552574d3b11a6d27b183c9a5f1685a0967054020a8493d54173f6f)
(br 91
(k 8 15 0x1a40a2e53d520153c9a465488c4ed21fe4683e353b14cb4721c93d3dc4e17cc14ba570142a03dcae2a9eede47421d414ba1500b5c9ee5a964c6de1a9c89326c380c9e1687f8e47e27aa92888a2636b8109deb87f8763f07f854450c4d2a83f752a8fa2f95f0ff1700c0a0280f11a918a80c44a92f8b4ecd21ada6845f519553c08c2aea6b5fd082a2f91d9fd8710fef580cd2210ad487f84822050c82a39630fc22a104554941ac362b27b666954375202968579302bd23fb2a64c14064d17cd60dd4888a3a13b4f729)
(k 6 9 0x211a87e2e250547e0a8fc45bc2aac88c2f9a1046a4240186c32a9151bc7e220529126a11b3b)))))
(br 174
(br 146
(br 123
(k 6 11 0x294c60766cc6de1c874be261cce91e5f60934047d1459e12888a4151283a7c0c3ea580e4a4d4f00d3e5117c8a0e291d310c4279935626205528e86c263949)
(br 179
(k 6 10 0xe84c5206b13f2b804253091e1de5304ea36718043a315f2780f049081e3104a2ae9ba312f85d1f92ff29f55c541f9bada2a016f)
(br 187
(k 4 8 0x571f8b21305162cf1fa7814e4fa29)
(k 7 16 0x12ce26f5f2ea4cc20573cbe054303a0aa24d17c9fe717c3ab29e1849fe7cf2c815d728814c24a26b9d7a1d2197cc2dd393788926188a814e7112f93c0893c943937b1de82a358893d140227804be3a52185ae1bde73dba2a01b74ae5d219bc9622054b2f21d4f09075f40a815e45d2fb78751509268025f3c824be4096eac8be4f7d8f))))
(br 121
(k 7 15 0x101cda1e01c3dac5410b1804e433e69789e1303f21b6087c9e5b2f8380e5b4f9e9345408a3c9a12a3c9b8213030061f25108abc8b64d15ac91eba96c9a9e35af86c3e5e621e47ac66b59)
(br 181
(br 123
(k 6 11 0x64011b33e68be4f4790e0f15c97c11249159e8f75d717e015c97dd4ae5c9275d6c495113c2f9111d49e0f78f6b31)
(k 7 16 0x5181f0797cc4a31d0d9d86a188621ff469e299b4960327b8c408731d71fb1c929ac49abac8130f8a83ea5f5c98d1bc88812d46f3ae2207f746f29e12cf06c3e516b9ac38d1964aef235c54247d33ae4d6df1e00672371b006b50f5c94c542d8195c9e627a2b8f42b9886cec673949))
(br 126
(k 7 12 0x6ae71164140317dd6048a47404ec21298c43b049e58c09012c9f47a108c4ba0e2a0e854420a4ce3a2100cf4046a720033a676a8ce196b18cbeb5b9cd3ad8e631d5725f35da87f21f535b38845f10ea887d72d97c0e5aba8bedd6b9d312f)
(k 8 14 0x5200824527d1d11c527a4095c8a0e149b63cd4353599c6737878c91e6b3e81cdb1f511cd607178087f67d1791cf4c4728159b7203b580a1e07b38425d358ce5d0f1535cceb23a5247a28888de390e4be58c1ca4b5c223d59395f4e5010384f2990de47a09c8a3e532e8380e022a6a1a95ce224ca40e4900e110364a58875c97d247d5c88972e535a7c1c74425e0893cfa0717484540bd7ca40e0227cbc2f113e81157153d315b)))))
(br 158
(br 194
(k 7 12 0xd20b4bd34761c8bd3c3927d083e03278bc1c3b298d25a4d13c02aa1087c1b0f8d5e42b87cd474540d934aa0633d1888ae3b0188b3515389be3c8f2b9bc1c241c4d4ea2a4e169347e1b0da329d1a8fd836354eba86a658fd848ba1f0dc79fec1697d747e1b0747)
(br 90
(k 6 13 0xa2bad934211b0ce06053f03ed204ab8231a884244a47055180a7e5a11824220547b792617e1cfcce230d9e8239b34d7edd3093d6d3a5f0846c5f0846ccf0e552f)
(br 114
(k 7 14 0x131c9397c92348f93c3d1ca99748f21dca69128e8240e8140e269e2b8f8e4b4031c93ca15d0f536075301c3d1f927af8096893c72ee5d5b1140e1a5155c063e2a2e81d5d008a8f47235454d2056f2317cba0aab8e40a1c818ba9eaa018a676d500d8e15391b)
(k 8 13 0x191d436c60f566823630f12d83d63a507336279747356639d18c3e1b02a691c47236c65f0f16a8325f18c33573a00b382d39388fc5e1d8f45eb61f0e4fe6178059c3bd50f8d8f22da48f45d23178c83b6308c0c3d1d80867012f0fcee6c3802af43fc06144e4065d790449e5e00c614f1500a741c94019c89e8f71008c63481c074a2a120a8056c052e8028101838bb1e9d4755))))
(br 146
(br 123
(k 6 12 0x9d00863c94f1c862711d0d801bf23004cd00a74c40c15009bda4ea6e8b4316ece807118b58ee40b6747e40ed60387222ea16b09280ed75b)
(br 187
(k 4 7 0x31ce21171c9e724e91414c275)
(br 179
(k 7 11 0x9ae86112874262903279f80429185ca0623af88e5b14af46c75232781e6104a94311aa94c6bd030ce21e72943c128aba5f88cea250d412c2ae2a09a047e1751c5236918245409016f)
(k 8 15 0x1c889287e013892c1300819490c279c8ae2a010912651149c95c7e1c8fce2388e4a408984267e7147031845f0d9bd1d421c99e455f189486253091515d7e1b69054063138a78131f968ea214e94d9e1b01a39ca3901928289d1300cbe0f0486c54d205437910c169190c24032900c232194c5443391d4fc44290c494fa2d4f0a47943051e4025f98425a47406263bf3596a1801318a80a5a5231a75b208879c51402bca38032295c5424bf54804c60f0fabe5d476f8f))))
(br 194
(k 8 13 0x4250855e51e0c6c4763923c54b7479bd48a91d47808cb26da87e030aaf8cd5f5b9351e01ce989780c8423a0c88404bc01051c8564c2b9e454fcb45f17c545a0e009f42139126ae392d0765a7d0c4421083df455e4748041ee0a2b844547e044547ea900c9c7872af8a8391607478421d1cb2c294780c984247b34040fa62fb2c5f01110a97a19522d1d9f47e0fcda5aa93e8a9531e1b4ba2a0e3947)
(k 7 15 0xf5318323d6ac382f755c8bec3c41e9d43e6dc0f99d03e4ea1e8ebb607e22a03b5318721900ed87c87a87a07b70280a4a62a0263833aad40e1e201ad40f3a1e03ed729039791cb69d7b1d43d7d0085715070a4ea5a3935))))))
(br 177
(br 161
(k 7 14 0x15954a9074988f1d2a8aaba5a2e4b2550140157338023110a895a24441885f95ae4043aa28f190010ea89590a04b4273186454bc055792a17958c8a92b054440eae61c08bf5907adc192083cac9c15096f)
(br 123
(br 160
(k 6 9 0x439ec1b950364f5b590364108736e45cb75f97651458be0e130a8b9883b1b13c3e052d459162a412b)
(br 169
(k 5 9 0x3859ecb0a8b22b40d49e4b7159d8be2b4f96859795b)
(k 7 16 0x5295a4f97e74c63e71408046783aec45510652b0e3887c331e82358269ecf4d09e924aafad8962126804279e40e9689109343a8a279240e262885b4d13476fc44c418ad9d86201004211f31864648eb64c444188e93a0276364d8c4c6188c86c544b028de1508c98044ada8649f548d72a622b4d1120e8213d2a62b62787c192b18a7caa952d25)))
(br 151
(k 7 12 0xbe0f04abc3e81036095903d3e472b150b222130a2bfaed4fc7b84598d010240e8550c4a47190d62b418487c1f5cadac8424f1647d02aa03c24f2049e4546c1423c1cd4350789c8e56238d9541f159550226ba055746b698f81fc701c3e032a03e8ef2815517d7a0ff359580f2b8f6f)
(br 127
(br 176
(k 6 10 0x173eafde40e590b30e4f0383e4f088194f5c838bed82e1f0781c9e4e0b83fcf2075f15251075d)
(k 7 16 0x24d8e498d62107e38b91c43a5a4cd601d2cd61317239a8a533a7577b62b0ad2607514d6bebb108b91c1454a85b53e57710084f17812040235e3848121291e24672b0d6071723a045600456d612aa35864190723aa44ebe2a0152cc25d4382502191584b8f3589681358641cbb091715e194b54a3827838b8ac9d040b966d41d8e85cacbe274d))
(br 135
(k 8 14 0x810789ae24948e875c97e872b138e12547984e113c3dd16b2188641e5623dc22e2b54af8a809298c87c238ad8cafa9065640c09013527d8f1842fc2791b4f28e2a2842b5f0a9527d24cbe8fd71e032a92b5ba1aec5f272ec1947984fbc25f171d011b0ac3e86eec5c2b0b8548967254d02619350a8be620ae782a31633ea54632b8546c050c95c36670d49e2ab202e31e11d015b)
(k 7 14 0x1431a2d832598d131bab95217c9be5424a308be4df2a10f2f82f8f84c422e709be422a125451c26b5092aa4b23a4e9857e172cad828095483c14e2360b9aca15912870df86c323a8f570574212b597c14339083662078644c27abcd61e890c952beb50d8298de41ab9cc65b16c361e078cb0a045917d1e2e4e1ac5cb2191b442191b570715))))))
(br 174
(br 135
(br 176
(k 7 13 0x1a8e854098eabc96620652428a6884c42b9e0fabc72078a80f4387c5f23a6a1aabcd51310854c58c951889605e10626be107f97c443918a4be818898f8d418935e43a2b462bc2ea4a54239b7213a1c326a108d8556404e318706572315f111d011726b1d085aa3610a3427993464876b1d008229613312f)
(br 111
(k 7 16 0x7d2986f16298c4645300b68b2753ca383e865acb22c984321fe3ae14f86219290640a120c68c8a597901431198f1646a19379e51d7c51b5a7c192927c24198f2e4568e82639aecf8b0370ed18d64af2267d1167ee931d586fa79474d)
(br 126
(k 7 11 0xbd0563e8b1b41e471963065640f8321f537d06442b2ae18d4ce4498be49a148c28e4deb8f18251932f824376c9b24208b6f0c68324b0245245dda3cbb188cafd98e933e9647d29eb04e2224c46ecbb7d6d1d011246b2f4c4029619b8e0200908c464318b2f)
(k 8 16 0x512f1ab3d5e3e267878a041d2541e0601ab8c801eb944bd2c0f83c3a11183462f4967eb892a2092d4c6079bdd81ed62640c58375897c74128b010d687108640c028e018041bc0899063e0021d24b0828e5021e1c9b66c010998c7d0087d78010f5298e54372b8492f984dc2197cc2fa13518e8784a8f2f91cac64214db3a07ea74c22b1d4d8cb58c6af4093e0c8f81832ae08a3d0e01a483e035114806876b096e509d6a1d033e5e078da44888a4741247013141))))
(br 126
(br 119
(k 7 14 0x8b11d1a2b631e88e296b9347a0210854291e80ab88b3593404c6592495cc758874158d0293484240500a343a268480a92a2238243e8893c0a924e085646387562ce476302bc8c2511380589124acd64d212f)
(br 111
(k 6 11 0x238f4da14814da07108f55c01cdc864253188c8298c464613ea38c24d47c583938620f18c9eda1923815e422c1d74010509)
(br 123
(k 8 16 0x960290de47a01004e20e0291e06711f8424bcf005cf5725984f42f9108387e1f38bce083596c157a42192b5122113934c400864625f22f5b202891890838e2211896c0e193d1c43138a6945e6c41d0281d57138086ec9ab842f20387c5845b039381972310aedd311084372b64eb546215b9c85ac2fd884742101d70041d2c1096dae074b6ea3cc2277d2192639c3e30e35ad462423aa207c0730b38198c02018057a42313f11062ae188c8c25b2108432317929)
(k 5 7 0x91d03570c43ae22c8741419c445206053f))))
(br 117
(br 175
(k 3 6 0x4900a7ca21541)
(br 111
(k 5 11 0x4a0110c528114c53cf1290d6af21e219f4ae5f591385b79af0f4528f19)
(br 156
(k 5 8 0x924554483289112f06502276f0262f57a0432c25729)
(br 121
(k 7 14 0x7fa057610abe3c2541e0f885248f9e1855f9f1e16a3eea2caf96c45142123b7843251379045cf475d81fcf49a492a495796d764761278beb52493d2c4a9d5156b1e7a1251e9612ad5e4552157a04a41840d9c3e212f)
(k 8 16 0x45b28aa6498dc8ad9078985e184dd0a6d6ca28f8b2251d01f3a2288a1e1d1f0443a25114f54c511300a593a6d0228f4500878180f929143daa67018f2a63548b3a0f135704b289b4a61d45791c8bc0f030e50a1d4a8a2450f1300c18926f0119f574992cf461290dca62990c949d5979210041e13811445533888f25710842cf9e1cbe83a39378f5645113808cd1d2754a1f552f5b)))))
(br 123
(br 189
(k 7 11 0x1880309b5a241580c65122a07baec07c87b8815f8f138384e8747b598a686738a96551210a04a24584c9cc4fc0cb59444b0e94449124de1c950393884c4c2b6204c4a53398c839d5990e81314b1af0e814955)
(br 81
(k 7 13 0x6f098a5ac56825cad8422a3252886549d0a87c674ea044c92aa0092c4e0392582510f5146b4592442521526c4c0c1e49a07454b00e8a32290a84c7c135dafc523a624584c4e9344de4098c4420e494b89)
(k 8 15 0x12c4e4d0fd3e5b16e1f29a060c8f8625b05f03310f9f806854787c55ac5f0beca261030becc23eaa2a9c93a2fb408849b1067586245287d033619c074b24aab1806c952ca88133a0964b73a2b81ca21d0440e260fa271d1f934440e96208fc514d13a483a1f6b3103588988e81103988ad3457359e452075b0a8c81f04c9649630e6cd5403950ca744d2584a4d2492c0c270c8f9881f9b204c53b121eb7e00e553a4ec48264b3581ca2495522cd62a1ac9201a943f13360f24d1325925558c3cb3a96540029683125b9dbf1f3)))
(br 81
(br 111
(k 7 16 0x8e8b23d163222e3cab0223c655ca431abc4cda8b2386baf158d46207af9381fbc7935c27d6e9851d1607a349e270233c624e2e8863d5e471904232ae0e10d264d27b68b6431488726189653c4c6f2988462322c98c9a6147791ba265715c6461473d)
(k 7 11 0x2dd54b624a8e4c1fb0a78e25700776a388e4d24c7a2a4c8d133f7912c699f96d1c924d07e8b1e04cfe4c099fa79e84271408ce71791482140804ce715512d063c2683a3c7a133883e813fb16f))
(br 189
(br 111
(k 7 13 0x8b578381aad934be4507190756b5c8ac6a31072709e041d0194c0e39c1c195fa30922c7e0c8fc8a812ab68326b6f8f08f7513d18ce0e51b596e620c832d60f18ad832315f2a8193089cda03638621fc12f98768e4de4213684d26193d)
(k 7 16 0x58d1835b17104c8a389143a15a875caecc5c46b63469a55791e879099c53413b88ea4c355791438aa935e44e5790a071dbc2740826f238a4cfa0e8859d17622a819c822a58847d0218426967a291c8c230a3cf43d39033f))
(br 111
(br 198
(k 6 15 0x12af2a8ac5731146e979678ae8107130eaf2095287c131b6cd555e635c84e2041db4d79c4398abdac18abc314d27d1286f20d462f2812b94c989a9314c580735578c4310f519)
(k 8 14 0x22d260f99b2a8d55e148f4351883ab946594584c8b078106a0e31270447129838d64a4516cbf46f25181c076726a3c312aa3d06d68b090d6e7459490c8b093e91645948d68b0923f08aa6b459464d458491cdf1e2681ff1333afa2c3f519c4af1a975845fdd8128d16121aebc1f51ae4c46a4e18a24188999c0ce2ae0e3741253134991cf4090797c623583cc637aa81e662ce70b04be01a34a6c13f37a3bc81e3119cf))
(k 8 16 0x2f40e1d04c027e2b97546523387f9e193d28de43f7499f4a23f3916c5b2adf831075da1c03af4fce2aa1841d6f3c5724c9817cd6b91128899f96c9a2aabce25798c627f7e0931a449859cc908984ed0f30f9a59fa8ce225866c73de42bac47ee9a0ce4bcf450c231269273c4cfd2649a8c0e3a7a2c84d89159acaa35458a257bc9264efc469e492293f1ac4270848a4f2ab9e72061c4aa4d790e20103ce0442aa2683e0e1d414986a210d5022704a096c9a1d116f084b62726874cf791e49a490339c7))))))))
(br 156
(br 178
(k 7 14 0x5715c272782464360a3f014ae094789cb1028cb78c28f1ac9c0713cbede8f1911ca605091506c8e19048186b47af82414476ec154f0f9b70e4a4923c2a8e12924131209c048e238a80c6cec452488a492f917e223b2510c369328969c80cb78854441f2d274c6610706d0e4e139441b318c4a2270c88872924618d3e0f1514302a329f8f2f)
(br 190
(k 7 16 0x1db3c0ca94c61b770aebe81892a9782a9e178ed24a300a049f2fe6c0a7b1a83c0c01c48d49f2a1740cfa3f1b578a907819f554445519cfdc3619358d71e28c541b2a97e786a6b0c9f4362206454069e0e014769e03178293b1c81c5e36038bcbaaab613c0ae20ca342605030901c5209178063b01f943b4f14c76122f9525)
(br 160
(k 5 9 0x13c76112191e031da38af3b044b44f6f1ad0e5eb61780c9e0e0995)
(br 126
(k 4 7 0x5ac2a390386263258653a5e7b)
(br 110
(k 5 8 0x4f28a1c233103e45f931250070307b3c9e4a8f6b)
(k 8 16 0x6a224f59ed85f77e26c1c81444beefe74a9508964e9d8155222014021f0ea6ced45d45f8a93c1ca94d97e624d0c53a0e5e00674a202805b6526d8048a124d1ec4bbf073a8478481c96ea8f3e2480a86028551c5e02805112f2a4f6ae87288224f092555012523ea191e15470541c6d5d93c9a810ec0a4f0900a933b510392d7802ab9791e126e444ec120483b02bda1efca43b470062f5727802631448e4d0311cc4054f3b0ec8e050925950f64d572893ab327aa8772a23a0c470d44316bdca97d83b47879f6b0672f08ab93c4f3b0c4242bb78e42a2f555b))))))
(br 178
(br 172
(k 6 12 0x1abdab82a2d0ea6227974b42b263da7512ce76338a2aa3f15cb42a0a0ba76612d188ba0f0194d9c2a0a8285a6730a786a2d3aa88c85e051f85eaa354b)
(br 169
(k 6 9 0xd9ad522a004547205552dd1b2f570421b2f2fc5e72a206a0f1d053851e2a39090840f318a88f6b23dbb42078a883352362fa84028497ea4a25a2f3b)
(br 175
(k 6 12 0x6cec7235d6c621b3f715d0e3f7078ac815592a818eabf3386caa3116a881a8eb8414ba459c80ade014323a2a2c8b5248d464b)
(br 161
(k 7 13 0x2108280c2a0c53a367b029783e67b0d8420a038ad4819571fb1c3683c74140283d6e311d038a81524bb80221194596e0a5e1a9c8c6196f270fd8e0c63ade20c8161c018d81484bc3f1781e013382b78350d828bce54401318e39d191737e1b1f9a1cf6620d86484191a98d866d6f4b)
(k 7 16 0x14c05378fc19029ac553c1e0f8c4492d0d5bc2a4a97c38323f5d11a512f1b0d41e6b3915410978e55236036021f2f379742739154141933814362a0d8155df42ac680ea91dafa2c1b05002363509954e40c03029541d018da585e098bc0c727e098322a3fa329)))))
(br 160
(k 7 15 0xfa8313dc387d56c6a028c43b430ec060184cbc0a3f15bb909d5f5bf1ec2f950a60500bbabcd5b617816747f0e0131d5f5f9a8fa99ad50859a7b854adcac8622d0b55cde238a4067e378fc143f478b4bc050194451298540639470390c433f596b0062a3f4a802070d454033b1c8d81e03e1cc70e8043207351b2961)
(br 176
(k 8 16 0x199e745711c38762897988a631169a83a47168ec065f00c0557259186ee427e89fb9a7b1ed7c571f50469e0511c0b3ef3a0098c3e03952746f190f83f032bcde321f7bdb8700c151d8d8ae72a536d2abe0295c8ee414de406574ec389e071186c648715c766f09e9a75ec11c3a49aac83f727a980d265d0a6210f4f9f4e4033e9790e7e02805369e8e40c1b2123a882a00e1d140e0f9790e5d255715c250d9f414632786cbd2c79bf02ae7132392496bf0955004031f9781c7955092a317c393c518be1d7e541b476b)
(br 172
(br 146
(k 7 14 0x438065d178f8fc092b8a896573515c2a4324c7a4d0e4625d67238186313239f8065e2b83e5e979e00d5cba04d4acd23819f8ba6a0fa9406672f7b05a1d054fdd42a6109b64c1d3f019762124de55224cfb3a5987571529f892b47d764eb6e1d2c078ba977b6b903b3ab3875107e46ab303c3e77876741d358714eec5ac20a02b9c6d030143f3d184bd2c2a094f)
(k 7 14 0x17546510082693409264993f6fd9ef22a4dafd421e496ddbf02ba9f82a00d9ce47e3a973365e9a4487c9e050c84702a4e1c2994432091d0f9a8a28727dc968060500decae7e6baa5a667ba85b725c97a6ac98e2f15d6342018f20305278bcfc2f0f83c514f0496ca86a3f508123f9561))
(br 158
(k 7 11 0x2872cb1b1e454a34d09af2813f1bd54191d80c570ca04bdcbe1d9a877122ba3c748143f636bb2d0e57742d6861d544f4a31f80c791e43cc190515014e415018e4ec19279e86a0aa686a7b2b814b4575115c926f550961)
(k 7 16 0x8e3b5f8244b57836af436b08e07178d8b5843c984376e0d8391f8140c3f4b552bc72152eced0267aed84969a2582b474225918af2585e01314d0ec5f03150260579259f88e7ca41b0282a37808bb01b72309154628f21d9ef2491841c153787e151f33d8020b6e1b470ec0e2f4389)))))))))))),
  (br 106
(br 120
(br 151
(k 0 0 0x0)
(br 154
(k 7 15 0x45009fc36899fca601144943700c885d0c349b44536928a6a128db898041312e84a22e160990446cb29114164302cd2ae5d790d216470a4267523c88167f289d49a2f2e2b9e84b00d28976711e4896031ee5846917516e6e170799d441278a4179226452f)
(br 174
(k 6 16 0x120647099390ca24d3a8a21609746ed032e9d20589abbc95a012e944ec2692d5c2f9f535d2ba01333144a330589a2f8dc4eb4862182c0cbc0492804ba4b2913206013d)
(k 0 0 0x0))))
(br 110
(k 8 16 0x59a638cc765a629282c11b26943b4461ee4c8b387d83f41290c16065e9188dcb758ee885b20b3e69938a1e896b4bc37668767905818f82303058c700899111d2d04a01369990cec06148cd8efe1304c0616ae1981a4f035a48c23410581d64998be824f059560f53d93cd2474a02f5cea349181c7c412f82c52ad21a340b031ec8f14bcac3f105ffae0fb3fac427c74f925c7ac10e8ac3fa0e2c57c44d1e8ac1cda061db055cba04c33218f4756256b3514bc649782404bb4a04e5e01c72283efe25ca22b4d4c8ec82065dd1056337f2882c288ac163e25ece6486eeb03c517)
(br 109
(br 160
(k 7 15 0xe7459bdc1eb221712d94330b83d4ac179b15921ea4885c1f5655e6da805facd2763316b6af593a25aa1ecc8d4b8744b4564879807c6874ec0bbf9e8565d8f4125f17330dd665aae194d6648b9661707dda83cdaa1a1a72428b4e683a03174b05cccbc0e88c3656018cc7a3b1735)
(k 7 13 0x115920cc7a8a44974cb7ac9b515c661e6a56a85e0f0372e118f5865e961a236599183ccbc0885cbc74349982e7a297f570a4ba1b0583cec8b4b852460b1e8184b17159542b2a85ca426562ea2e7a0780caa162eacdaaa50799fea2869a2351923d65b0d2c4fb6cb540cbc61a5998120f2d046e8b146c2b230f40d125eae1a86c1e760d8368935451f7))
(br 114
(k 7 14 0x8b368a613b0c08e192ccc6523cea2e893d450ad121713bf9aa3a2cef42b2aa34ca8a12e38da3a5aae688c7160b8ad13aa9b22da28b2e0a52c8e3d459b68c4ba188c522d19ae98a0953f12171f705c561de8d681f60bcd8b43cc5d1e99434f62713)
(br 112
(br 89
(k 5 10 0x8a7b638168904a1d172aa25e44f2aa24f4f60653)
(k 7 16 0x45358694b2097d226b2d9ed54410593466d13471c450d00e8a25d8938b9a21789159120f4d2661ea59b9ec16e882513b7fa5e394c790561ba27b04e5e963aae14d5d748e648f51229c16b50ea2b0d364a85c561a47d10756200717752393904162a9ea284627058272fcbc94b03))
(br 154
(k 6 10 0x947b962b344bf4cd6899c79058982b0b89e4a16234bad0a52223208799b15f2d947a2584c2c358595d486553af50c462f99c26163d7b)
(br 174
(k 7 14 0x2c0c033d07a4f4b3c82c2cd3e967927c0cf44b3c9983616ea1982d44330595d68f23d268aa4dad345aa363a4f4863a058f40c34d1628ca135ab1724c5ad32586c55a8185fe35a1f9cca3a1b8069109a8ea83a072b27)
(k 8 14 0x4c8a0372c56524684c9c4a03644f416218f44d252084a672182caeb4149d843a75711a1e6d1271d1a4a729218acca25058189a433f8115fb758e9a44e0b19c0c8c01d94566687503b2e8ad938967f01918271d1693456522284e4934892d62b4b0b11a15a452c3baa86115aa1a1ed1e51456a9aa1b227a3601896f225874cc79019484b030b1a4960b019185b4b119227b03538cc5b0b3d55))))))))
(br 110
(br 174
(br 96
(k 6 10 0x1bc02570184d288f8979743310da67527a68162f5b0cc5e91279285e29199bd05ac0295cba6697218bc520b2b)
(br 156
(k 7 13 0x6f008bc25751645e4ff0f889544b64d07ccdc568a0c19c39a4ab278edb43701b360c0ea21297c0119939a356ea856b002ad098e9066e0fc416ac184954633148ec17146112eea616fd850f0ea9e051d5fc6f1bceb0a6e6a07d81da2a503a379be68f81fa1383078758f01c24d6615f17e060f0f9849e6b252b)
(k 8 15 0x5f2f00974b2035d4f45201a5e072e99b580245289d40e09c04b30a0093cb2071fee29a845139f880f8a1e08a9b039ebf9ac57330065c0eb682c6e536f06e161ba293d462607c466431eaf8032917a93f144f5b0b70a19814fe3d1493f15a26a19925af4c4d2480e4509804cc490b026664e435115c9e0d20d0a1e75a15a26d351bc921a83cec531e9bcdc2d160584c8a3857c05a2664283e5066b277509c048a61c1e1f03d0e4f1f15bb4eac072b92e8f03984de16044dfada08a3d5dae075934af84e05c52b99)))
(br 114
(br 178
(k 8 14 0x331d2cafaacea2f812576b81d3c4eb3214825752b81ccd6c1607fc072f74f1559d4bf0746e14af9d4169e256d5968660702d7e112d0ba6627218eadc283399002252b814cc0f36b4866591290c44b42d7515a0f2d0bc52142ceb81ceb33a20b6ac0f9809a4be4f117a030a3a011017f334b80a7f2d05e281616c2b14067f589b918612d08c6608f15fc6e02168283a0668894da536f41)
(k 7 12 0x110441cae03869b44f688b607851a4863a1e8ec0e643d93c57c51d0d2c20295c0eb70a024348eba6d2d00cbe43048060e6d410b4d205199bcba3780f2dd23461cda69077a4346f02a5c82032501fd08e281c3ade3d02cba0d97d323))
(br 178
(br 156
(k 7 11 0x31d0a3aab0ed7a6e094b2431d094ec0c29859ae0f430491c7f1a5b659128e99892bb024c28d1d0a7425921bf96828da009b55ace038b48a251d02c075f119b875039b40b2367536f0981d1f1b8d2bf9102e1c690590c11038d03d556bf03d556bfd74890e0f55fba81d448f1acea070b5f13f46908a882c6927232f)
(br 96
(k 8 16 0x15cfa0705b1bb7c681cfe1d010750a4b2b81cbc5b178ba5f9ed84121a474125d0d2d290bd052e9983449149b87d8d2798741107ebf808116f07044ab0d2b8127f6582968d32e0bebf48b484544044049b9a0fd3d868a2965e460025706af8a34cc11292507f052d17a5c768602974053d999327621834ab233d97a5d64ab0fc93c128513c12b61060fdbd298040ede971791a64f6030b)
(br 161
(br 76
(k 6 12 0x1129ec3307a814f6fe53014b40642b4d1a0bdda696220bdd7e9308b4c05a4167b2f06efeba97)
(br 81
(k 6 10 0x43b74fe17804fe9617e4492055105e43b79757c777500a5d2d3780eac340694dbc8519b1c52ff3217ca6de2d05abefe26924de5ed200e02536f0b)
(k 7 16 0x2f0bc140e02414ba2901cb2de5b9d4be51279fd7e7b2f0ab589095cb4129ec14fede5d00a5c06368850e5e1a0421200a8802960a12c3fc027b2f2e9986f2b80c5e008bd3fd23560095c5ebed23a4b8de0201ad32fd5b7a5d643d8eaac9e0e0b99)))
(br 165
(k 6 9 0x2b53c12589ec0a3e1087802138507c9e2f78413bb1a4eb1ebe378156cdc2f3de295614dbc8a133704dec06c599)
(k 8 15 0xf2141e6e01ed25259198870797e8b8f1bcae5d0d292c8ccdd7c595491c272c8fe4248625516d252034945e06ac90c523ea0490c0284da45e52bf56239441227750bc93244bda4252188e28020731556c7098ab931b869686e0704d1c072ad8abf03be849980e0362ac8573d8ed7a5a16bfa5c268662aad2e4e3e81c8e3713bacc80112964141d61c0e4f5fa880e967b2f2e98e3fb1b83a9795e1d7ea25a04a960a6d2e83f27b2701d6451298cc4a592d1118a7554802136d2b81ccc08a4c1406574b84c9c19ab81daeb332435b)))))
(br 98
(k 6 10 0x10a3741a1d8a4297d8a692d094022d231567f1fee2a14d31f95b0746e0ffa1c7fb8a254131c419baad8a852d0150420c1aad0ac52395)
(br 182
(k 7 14 0x128b5320d628fa866d3068461e99b4c1a1f2be57964a6032eb3833068b2258707cf192b0a35c7533a22b88c8d6dc51659da6b61bc8a8e27c98ada0fb41928a4372308aa316ca8fa81d0443148be4353824662714cc852252184e2521a896866074a91e455d8ef7b8303a551c4e13b2da6528209db40e9990427218cfa5a72ab6d675)
(br 134
(k 7 12 0x5ed666469ecbe4e3d334f6850f6d68708812663a1edac7b66c3e2843148e8243e13c2d5968db5b02c661686d590f9ace0e894be0249a7f2852fb086602ded848f0e094b63a0342b5a08375b05e2d5b0746e1b0e3bb143e40e2523)
(k 8 13 0x1068e2fb847560fe9449acb238464965e9b38686f4b9180a6f1448d04942f3794c065d084deec533b684d2497974dee907ff4d9646b63150b7e16f4c5f17d6cba1b562156c2d894746e826997d7e8512e280d2d4c9b4051791abeae1ddc2d2093411d599c340188d045717b39285e0e99d5c6f74b2c8c01f1b15b56c099bd046f17a5cba47a6268be1a253174ce368b4d8a855b076065d670f97b25c5e1b40e05470490c0ce1c9e3a090f92968850380d1c87322140ebe1f018585ee378074cd202804263b4310e07278e92e3b29818a2611f251bc6f2547416b)))))))
(br 120
(br 154
(br 161
(k 6 13 0x149b482070882cd20233d2b780b34808ce072e20adcca590154e4a124956e5f0b39244b212934be117521a9421bb59c966d032f)
(br 156
(k 8 15 0x10c12694b8bf6513cd20101b585f66ba925124d601814a4d2349b51e444bee8251e2e2442e020490c2e261b9940c1c03a19526b2548843010184c5cbc048080c5e396109602009780ce7650040a0300bd6ca121d8263501942ca16029aea91fce4d429f6bb285fc44010284c9703508486f01098027f099780c1c94494781cfe175271e4900cdce51dd439028d2369a49452090d24a8e1ac0e0f6543130293733cb97407b644ce40a0611ce4de6d35cb004ce3735c1e171254a013f929d8723381cb809804ec72ea1cb28582e0e6151)
(k 5 8 0x6a502e722f590040e32b34eccb2f43148539ce9a94f4529797402536d)))
(br 174
(k 7 13 0x7dc4c02034d83a9ca44049ea5019a626b21c89e0d131926d19e2a6cbb1d8f5974c9b018349ea2177d6266d00d64664f753509e6f1eb2b18e76535809655121d5aea21f36bc260f1e4de391486f9e0985f47751748e4b36a8a78cc37629dec59b5a85fe70fb07945fcd504129c8bccd003a64f654d1ea6426af67)
(br 182
(k 6 11 0x25414d8846f1e81c4f179fc8cce3581cce33d5a0b28539917826536762809288994cc67f417b00263992088c067f22a6ebc079a0a6c8aa30f)
(br 158
(k 8 15 0xbc2f0bc2202136b0863d11348bd94f63285e4734cea0a9e0cc1a6901086223306aba8c0a12289f54a0d0351c6533aac6aa509b48cc35d35d3353635558122533219c968bd2189814025e8f40e9e1446e8e4d1ac2635250d50ce4491e81c0e64031c837289c80d0eea0193f34f62fc9e06d600dd27d26a387f5d1ca188d3384ca6ea8301814240eca1bcd4f60b0d40605092eb0a086900d049e4a008bc3417a9c9bc2d03d881a4331a94066d1a4127f05a91bc0e8234a78865eca028bca6f601abafe62a9882c901018d2536d3523)
(k 6 11 0x11426834d8129a98c6c8480a08764f0493e493209938763541418781ba08f65cfe45034280a6f23)))))
(br 118
(br 90
(k 6 12 0x59628e9b4141b169063a6f452988a6f6cbf99cc636a2dd237265b20d99e0c6c9450db4ecd97f0e92e4ba0875168a061686e3a0cb330a138ea260c9920c223a89bd10406896d13)
(br 160
(k 8 15 0x5a7f0a44c3506e83750cc268b0f144d45c1711ac8268b9100b171162e0b08accc8b5ac3535d366141a340c036b10ca6030f4dc3d2494c2c4d94e491026126965244ca04816ea265a23b2cea03ce36441d522da0203651b0129165410069fed15b9948d098799a656b173b32cea171d40f3911d522ca17012457e43b44ca2e826b4b01e8a21018ea1704af47a29199fe6448878d4ca82488108ead82c12ca5a168a47f0798d45c7f91114f20596b28d88c143d148ca472182cd20084c5c07b285cf4533210ac777652143c63b28080965052da3)
(br 100
(k 7 15 0x1324896cb4391b0143f40dd0c3a061d9bcfe0a014029bcb53e7248a9b0185a7223ab6502d1d1d8912d45051320a169b898e41db28723623030f0b6c58703fccc6818f2430588c1496ca950daef02cc8be683721982431b11818143b1389)
(br 80
(k 7 15 0x2f80ac50f9106c5cca0485d0ab2890123d1705cec368bcb845878b994b33223168587a05198b5143d1990c469611a24911b1f05c523d219649102f12249c9e52e8624595127a2281437390b1b0eb390b19a76b23d99075c4b3a2ce48c0c1e90ca23b10e2e16428ecb43c59770ee244c0d92ceeca9163)
(k 8 15 0x4d8bed2a228b40a7f117da6d2ab64aa2dad7e25047566b910040a2194c0a3623890414d87c36ee0d9a9d803860ec04ce414b041d11b8da6c3a0da6ddd14416a87d86450f14c41104ce52760099d361320a58038635a2c414d874d4d94db143e1e8a7fa4d8741fa1045ff8a1e06c20789905598f84485d3e0f038d9d8b4298d80a5a8a02104c2393b61b38361748b18f23b1b82cce1703e65122645a5c0a3b06cb6ce25814ce82337651607990e48c411061c46430f031f7)))))
(br 114
(br 90
(k 6 15 0x159166ede033bc36fe1d112a6a72b9fc260315fbc079b455c06360bd51bc656c29b8063a8a569b21b7f1740fb855ab444ef47f0ee280613378dc03c56d)
(br 160
(br 174
(k 7 13 0x5d2b8e4450661d4536829740323cb8e46c331c9b40e81914026d13990c21d390da8a39198241435cb8081d0417dafc6cdb0fad92e1319866391b1a4da13990f9358032e8e56a6d6b4112cda8b35b2a8807410d8d61a652b)
(br 178
(k 7 15 0x2571c815320083c1107c9a41e5ef56028e40f3b02d5d5a0d71aad0182c3dae5799c5026162b84812572e8e4770284e140587ca2c3cb49a076513c5216814440503858ae0733014ba336d5b0345736814b407b0c960b0101cb8220b39231b4390fb1843cd703b5a0805bd0190a0745368160d32bfb87d17b904226d87985f94ffc51f12d81faab0d0f1b)
(k 7 14 0x4cf49a431acda8e6911a01039e81a8e098143ed25a2e95c0a395b1740203368148c97248b40b0d12e393c879b51c03369741c395b0965b0681e8e6d0111cda3b030281e0d39cb00cf22b968f472a2044cb1f8c687a8fe390fd1b472054580a6d25a34a2a6649b404050092c3c3ccbd22e6f8c9b079b7144b2ea5cf23985651b)))
(br 70
(br 178
(k 6 10 0x132161b80c8d1208dfc41f60f5f114236ff046eafee1688c3a1f560182d6c750783ef1404a281e054b1a32e06820b47633751b)
(br 154
(k 6 9 0x610b218a2d1738b84721c4c96163a9beda62e4a05a7c3d0e52e2ea6360e452c2048b90e1f90b92a089601da82c392523)
(br 174
(k 7 12 0x1a61a4a00c121aea1b8520a1dab868a4a984ce42c392b814cc57018e4033451414f40d1a276260336a2c133300a8a031155cf664e315c1c867d0ea3d5525318e80a971d8576c9e90c16063900a7aa63627c0e7d5f54397c25753090e615141)
(br 198
(k 0 0 0x0)
(k 7 16 0x3039e8a4029b42d6c824380ec2072f23b25952d33f108a0a3be500c73862ddb0722d698245fa870b5380a0341105ce22ea0a53fc028ec07a3a63aa0b0928166339cbe9fe1c8d8b44a0e4e5278b414baf2570598607b6238f45a098b42d856c256883cc088ec064a778140613258580646ea1d8e4060184c961629610d55)))))
(br 50
(br 174
(k 6 13 0x2b858f49e2b828b2294791cbed568868f287174061a4f02f48c55324974c20d51012070195fa44351990a68a62b441ba621a88d8f26100233875141)
(k 8 16 0x4111b2a7c6b548ae9f11c3843149c97406230d1740639410728a570e40c27c3834bfa6b63f222857875b065b5d92b80c461a5f60b4261602a3426012d40c3e4a4d8064f25b442c521a0081505842d4d802a31c8140737450e4ba01c30045a9922936390fb087a7b28b039d88d4cb646ec54da985a02ae1c8f426050e52e219d81e640c0102872068201402ae032359014d22f743b4c058992c0a07b81c5fa864765194953e2591897650fc872296141890496144a2c960d03e1a5a413c80116b5afccd1442a292c3711b241e9b589140e5c38c3512020690d4c067611d160d53391b))
(br 180
(br 30
(k 7 14 0x259965200a182ca61c8044b65948a6396387f42d84390031a7a1c9180a396387f42d940082cc792008a4277a454d80b198a48672c92e88c37a2009141663d5550057a4506cbf362a802365dd10f83a4300ea9a6510f473265f0f4beea4d144390997cace66d45c45078eb56199d4ca2285cc80503c042c0122998d8743fab92c3a63232b)
(br 10
(k 7 15 0x15699156ae460314c261f07c0e6c3b0187c740f507e816004c6031f92cd5a6c53469fc061ebaa2f888caeef558747f29ea9961314de82737c611aa4334b2788a46d0e80cbd40fab0da26161e6098e4aec3018021331f78cb3f99bd15503f45102dd43cc3f9d13bd7a9be300c266d23cc8010f30f8e8b8612f4da2e650fd55acc03299977a01cdf185f98d0580b030f55987357aa1f1b)
(br 102
(k 4 6 0xf96874232b0b992392280cd51d55)
(k 8 16 0xb4a41d330f4391d87ab29a26594b08bd228081472030b38da20101e38060590c06ac1c824a60332c065243790a45a46099f402661288c861b094ffaeb566880f1c010980c03cde54ce42d549b63aac13790e44a092993cec230b156721d4515469230e9740c3eb22c91ac7332f52e490b0cc862904c1e2921d5b1c0f0f85968010eab92c06462980c231987c8922319ba83c6cac1982c0e3d04925d42f943afa6c0f018e40bdd0e8269227af9742fe9974a486aa25f45c65d2ac3ed171808d83d099e7bc92032e80229435b17))))
(br 190
(k 8 16 0x538763909814491d06ec7470284d6425b4c5d4e7a65948091eab8148902898268d390b550a45617004da390985cc8722e95c72b23d1481e165a0dd6676573c81472079680f2b290e4ae05ad85c967a36368a6050786c0f36e1bc80268899a20a8a3a83d520b4b4100a16538a4d10b1b0151a7f09804c51d0183c3e4a3f8ec063c8e457028e46d325b072369951748584a5f2d8f21b59a64b65fd33d2d4ba5f1756ca45c470280a131c858a401028e447029e8a46e2412cea0f358d859589ea70d98a0a00d4fb2070792806130283605d329413fd)
(k 7 12 0x700c465b62b2816450167c391180c7f29b10eeb8a1f2506c530280e1419b5e1c7c2b97de2adaa853038580a233d0147213432383d2688c8eea11904bee7c051da1c3f24b1206daa01c76fea3f9d14580b199946dbd43e44b394c5873306c260dc385ba803858da2cdb2f76b2b)))))))
(br 119
(br 154
(br 161
(k 5 10 0x4902a2ccb02925440124d454e4257015944cacf2e062fadca22b4f8087c97210b)
(br 156
(k 6 12 0x129842b21858523085b38148e052433b670291c8b4a7f0f8219b9142c4c0932c115104c0a124a0994984430a64db2248a4dc2c20c4c9a927f4703)
(k 8 15 0x2f71100a02a4c26f2224a3d538060524a9c2b48824a29f114334d260188948431104c42925920c4224b2c4286ca099267cc22984c1329a495802130184858a23382c451b8bc4c048981d68060b0a407a61495945840105efe21a84a26e26228bd243f0610c431d051fc4c7f67211705e371333c431103538a53f884523d23bc99ebf092183f779109845c27c450c1215949da9d9d34269e86e3d05ca65c23cb845420927c9fe927cae56522ba7c0b0b91e0cf4eb044ad661484516479f0ba1809fc2f028560bc7aca174301211b)))
(br 126
(br 102
(k 7 16 0xd101052433b018c1008931a1a3301b06ce42aa61344836709c433e9856e16f29242c0324918f4340d41a7cea8eca03e4ea1623138c24d10a4807c60c057a162691b393e0d549d51e91219051c1197a37834f809995846118bcc8642218096c63925949c3b13b44553ac1914ac6eee08c8e3d01b2c5820c1a613d031db39068e1d89e2cee4553)
(br 105
(k 7 14 0x2b970ac025238e5c42864cb642411149e44e090a42209230d052433702c87322302c5ed9214920c4608c3407442182c49e590c46e1292342404375305016468ac9a526693808372189c3d54d1c0a7d70602499d7b242a71542165934ac8c3290bcb38231b842616768875688ba39221acaab037650582878b6210056a2d85b3b4554f44338c2c7a14a347a02ab8b)
(br 99
(k 3 5 0x1dad50b7245e645)
(br 100
(k 7 11 0x3e8f434661388f1cb45e64b042c538e85e65a8a5e8bc7a4985e9326a880d996c8580a0d232b00d48c9948f45e8bd44cc05232d11aeb8f48aecc36c9785c7a86149dc470688cac0d652701)
(br 160
(k 6 12 0x1f56e4d748513373a2c1a11145962920b08ea51170f0a41a4d28845dc0260c7dc1e18f063b0e8485e2c21e385e161aca0588c525b8880f7d2899846b5079d4348f472b)
(k 8 15 0x1beca2c1e2306e53219842f553aca643650d1448e820cccb511185e86375fb265b2219b94c47d656187ac3d04a84533e2e1e8865354e68a6aa30a0d9c1886b7148443d119787a08c2e1a5e6e1e9228329a72a5061460c5c4d048f43414c699c6e56662a41a092699d8ab81724cac53208ac4717970adb25e160b91c0e8de0c1a9f2b3322c2e9f0693e0de90dc7d332b2920d3e67479dc8e0d433b0fa050ba2c56520fb94f061d331331e970b11c2e33589e87a290d45))))))
(br 158
(br 152
(k 6 11 0xb8f486b3428e99c0e99a64760b010842dab33b184243058983d0d30824012691c16439934c092b2303)
(br 161
(k 6 12 0x1f15b4a02c221a027f5708f55159dc2b650d0ccee674f0eec6677f059c6aaf3474ce0a420859c2497d94490495954340a06058066300692561a0527)
(br 125
(k 7 12 0x30d3f83cc4c0d010dc2ec71f00c0a420ec0400aa8267f01a686802b32d935841589d687f068156c033fac534859c5116d1bda02a18dc7410d299cfe033b41115a189cc85e056a266b6199282465432d)
(k 8 13 0x581b9fd94d14340fbc82c12cd1568a575a628dc49990302cfa0eb1533da0321264165301938fe3b085867f1d8f23b93ed0ec4e6e35805962b0855a271fb430c601209db0c4ea61043d21825544c07dd564382430ac435a025347a329d5e54d9c098d03d929437218c2c6a561bc8094889486128ac8732027f529d879635281a0513ad0ee2b990ce1a5a12a445612ba45651068baa80905cfc83e269ba8bb28251587bb4d0c84432383e25603e4357e652d270fb))))
(br 105
(k 7 15 0x4813068480d6710a4c269af20251e8209bca180d0850c4d865333c0a532188a3c0233e654e8f090b01a910889b0cb5012193456013a60d08adc4c0243268af5c1326879480901298148c1702c0b0f75313cfe42118dc1425028d93fbcb741261108b817370b133d)
(br 100
(k 7 16 0x145827d21824521a3384c4505170893de463b1926ef0116cb4cc133a45e6fa16a882605430b05113228a23a0ab110dfcf409058355a0ea1974291e8020d0bcb1b64f3d058340d05d6975469c050cc224f2b144941690c14c12eb1804343181524028f0b23)
(br 103
(k 7 14 0x932f33258e8637486cbbb145243fb0b9e9b86ec75320c430a50437289945c140de0ca4bc10cb5b38e288a22e5b093de1a32d821a2885e0d5a866e2174ca283530b16c16093314c45e40b1e8165e6048947bda05845327f4331cfea6ae028f23d058163d5137014c6375345)
(k 8 15 0x8f1482504d70681a2e28849986e6593ed92f3b0333733dd856a78f3bdb22d1197c18583729968240b231345626b845c460b049990d5c57029e9060d0e894520b1ea28cebd0dd4c43092a6162903cccec0f46bc816469dc661e8a23a50a616431185a16893173d1190cdc3b3c85eac451d05162c7911482cad1bad906370e9587a638de0c5ccc4187aaac6eee3e0ccec8afe19c662b068094c33a0982431254c2c83159482b4fa0c04ccec094878e37ad1dcfe658313c37492180b1fd844ca7d6b94494861aa6f22993e1a334563)))))))
(br 112
(br 154
(k 7 14 0xb019dc9205d0c437910ca414029d9155c573d0a40b3d0ad062e5e088d27e2b5608ac2ede304a60e091d8ae77029485e7f02ced0c7a470140295d3f41f25243239589305239b4289d52cda4783108b8d8ea018bd8453250cb2f833da183ee83219eddc1290dec1402cbe0cf60537b691d0427c56165e05ab8966d6f23)
(br 158
(k 8 16 0x17e42ebe1b8756c4c87456b79a0dc0a5a77816641b9690e2b995f014335f1d7b0662196afb58bf2b321c1f2f60dded66beee0ea5f2d6b4f101f71099ad8224a10a38d206091dc8e2bb5ccd62097b0cd260ccd2afa6030bdb2221ea0cda6116f2e8bc06c6008bc2c2f0e80a779780eb4052117551fc5e1d074860a028bc2c00ec8740a120e81412068209c439a0bd14a60320c422eaa779b)
(br 134
(br 146
(k 6 13 0x15c0a231bc060529014027a4312c2d428dd8e3d21ab814060b5b18c066115c0a6301859a26d35985a4940299806050b2b)
(br 161
(k 4 6 0x508afc378cd5c06052b)
(k 7 16 0x1843cd62b198011f700f9038a49c7a0b14e090893df9ac86023c90c7a0b057708e76032b8761605199583387cd1b0a4863d0885616058f5b411348a47a1165c7a1602149dcda3d6f02b690893894f23d7f084ae7f332d)))
(br 146
(br 174
(k 7 12 0x24814ec0133006ae053d0ac5279198f40afe11414331e8095c740b3c8f27a1282c7a03d515ae92965e198f43d030cc55a29e8286e68e3815bc6f1e5a65081c2c66964d00a3745019b4f4beb46d0741428a7cecf2090b014a67f0e8057936e99e9043fa383f6925d29104ad8401379fc3a5d21805009982d440b12d5a7aea2b21)
(br 178
(k 6 11 0x4180814ec068e0147fd2200ab8073b4715c24cc110755c122f01919b625169a50c759a44276610880ca4c72985a025e8280c4180d8605012f0b)
(br 176
(k 7 14 0x1e90c16ae0700a030062d3d058955e1c7dc050592c12032990c14cda0a87259e82c8616b05a666aef6259a38e378b46f16eda44140b128b408b4d144a0b21ed88722ae5d0aef2075a3fb2c3742b1d5c2d050083f24a0e8b596524307e40153896230e7a1e47a8abd0b210d201825a6824a2900785a73d0052fa29e896c12f0b61)
(br 172
(k 8 15 0x48b5449e1f901f907ac1ab52c83248295ada41ad5ef4c16926a4cb1f90143fb658fcb9f4e7c493489e2de90bed44418fc83c8a76ea48fa3a6348a2163d9f87084212fb1480a030085a5e164387dcf60728a0b5828c98269c2911022965104a0c882f379e47a2905a58deda00bb83a5ff72b04146f02a3b09a68703b4e49b4d0405018bc2c1d11344da6b878310f4e05a09a91ff438590e22378bc5fa8741ad1a70e416100a030b2175)
(k 6 14 0x34cea6b0fe5ed7d45e6fb002a1199bd1c0b098702452c20853db1d5cfe2b809984896093d02806051b40a7f6f014cc7a8e0ec068e050bfa6660056a663d4b291a45a514391)))))
(br 178
(k 7 12 0x2715ca48617919fc0b119fc93a208c861f27501752d6ee2f43a4322979060b0a41653452d0500d270390c8222858080c0a8e0bc0eb15e914042db0c8a02097f162c92d768041409038e9982e430588c232090cae5e85968d20b1190c8f2e229ed621d336d)
(k 7 14 0x52431e8d2091690c1425ab85a0a7f3320dc61a4f80a3ea0747115b40b09c820b4b02c148e23b6b085b0685e05238fbc3852069e87ca6ddc178f65ed596948a603028bc2c03a380e16093310c2f0b0db9666755b34cf66b81c6d03bd99c88057b30a0b584704998022f018142c87411ed6f34210bec3e20d0353ee7ad07c60cd106ba8ad3305a881fd014671ea0f3836bcd17))))))
(br 117
(br 126
(br 97
(k 4 9 0x18ab30fb89d060d3f86e7f0307a8a7f2d)
(br 109
(k 7 13 0x830191442034ac9c830189c4204822b6273291c1609d6a9603171943514f43d218da4e1e9a41715858562329022752b3b93c187a10ca44f066d0305256773690978371dc9cef1185c183d3fd0ba5de138e8351411bf8dc5e42662c724daab078243b87de0c1e6d17993806b1da4866d8310858da3d452d)
(k 8 16 0x461d4f50f9b04bc0b074f4228a0dd948f28aa4cc4183c3432869e822f2330d21e4e6a849b4b4231b8199596f59b6c4c90770d230ca1a2708da6292195c19a7aa5afe0b0ad56770ca910fb9583f4ef062af05da3b4fa0d0b489a42b48a196866891d6d2f0b60914835f4a2a77581708944cc16291e95a2b75d080fb9dfbd5a7a6e96155127b820f452aa7789c561e65448e80b14be9a40b6d0ca557d3d2d4521)))
(br 154
(br 161
(k 4 11 0x1489121a7d6e214b248a47a5e6f)
(br 156
(k 6 12 0x3733899b402090dc539536928da1d24a180b22898046e1d6f3f813008590cbc037480913cb29)
(br 100
(k 5 10 0x1761608a453e174301f9255482d25ba074feca174fa1bc82e1d05d0cf415eb84a1e4529)
(br 109
(k 3 7 0x3495b0aa416523d)
(k 6 16 0x6483cb219c4a69cb248674979178442c8e3482cc14b290235ac1299e80bad2f6a4f686148a616338cad72185c1e2653790a4170b21a5d2852609e90c7921a586ea6067f)))))
(br 134
(k 7 15 0x30441e010188a663a1e9e4161b8784733094667a26058081606aa3295a7b07a38a4c2079289e078dd1cad07a19d88a121edac1e4e0a6441e09a50f24f34886526e530312225239d85e067f048863a1d844124e028237a94063323)
(br 158
(br 105
(k 5 6 0x43154bc5b21bc93209b3874f43d58918462b09)
(br 161
(k 6 14 0x4695c4e5b09d1ed2252d0dcfa0b63a22ae32a882dbc24b296c4a7a4303d651d33849094c778f51e2d21824842b2701)
(br 175
(k 6 12 0xac11334f642011d114493a8980411219d446915ab564684734f642011d0427f2b672d002ce1d41)
(br 91
(k 7 14 0x4199d6665429068521594ce1fa16c7a652d2185a6f2187d84ee710d95b42d968f4656f54509c5643458865b2dd5ab2ac99172d9942dd585cf4879a2c44365c97b07b08a2af5064a2f88a922e270342e113d0ec427913a189848a19d85a3d2701)
(k 7 15 0xa5219d8515533909324e154553bb38f205b78b4863d3b9b8ce3c9a436ac4e261285a653d0b45626158b4cf224210422671690cec8a270b4ce4113c880e481721a45542d139eeac450de3d55833709c044cd58de6e48a2a0c84211545706bd67851bc249bc6732559692242b548b5648914dd54bd7b1da56793db389806c893d55326721ad)))))
(br 105
(k 6 14 0x46dd3044f91c862e1788944370b13305fc174c88e6d370ea29e8fe2f19617613d2194896ed02e4f3d1d104221d328f57ca603d6e65373f906d5368ea1bc853793b)
(br 161
(k 5 10 0x1495b2ca6431e8081125892110d6f198f4754896908fe431eab8020a22b83012f0b)
(br 109
(k 6 15 0x1a5ebb0b2390d1e293b228f4158b4cc86291ec885e2d2452c1490e0daa764520c8a430a258ec16858ee0c4b229fc342d1985a7a421e148b4863d1d)
(br 104
(k 6 10 0x9e16c89921f303d914b10baaf88f2210590cce376d12c8a052791e879accdd84169bbbeb40997deac13ef210f)
(br 100
(k 7 15 0xe85d9e228451d7287a4576477d548b407dd9280f1445b2222930a2229e28b2d822d08a2d870f0da8a2d1bc8ad91c285152cf21428a966d499f7a45cf44513fbc927d1172c562d2905ac13f8aeec2d288ee450c145de29130dd15622b0f1e4963d4f0b)
(k 8 15 0x142e15d8f42c692f0cc52431e969140b1485a6f83218f4dc1f7569ec8a0590c523d1688f10f5328f4de0c0b0a465bd648f4dc5b770a11c5a6604582534b3d218a644bd089146e4b0b6ec6922a08cc452912c5a7a197ac6e2d431d08229058b7141e9b8745ad58f30ef299290de437259e8a4666288e2b47b9b8590e91194acb60c8d208173084504524a12c7a6e1615874b6b416e2b56ac370e8565a650b4ca09e2bee6e1706d50d0f))))))))))
(br 154
(br 100
(k 5 13 0xce56525d11ac93685cec8d0b9b4bd0c8e971e8d8430b8da13573b1eaa8ba9723)
(br 125
(k 5 9 0xb02c2e51430482ede3d0246d05c565e094302c2e523d1b0a5164b23)
(k 8 16 0x2306f7a6493ec4646ecaf423949bc19b4931be185816c936818168b2e0467c2e759a4ad926d284568a4fa4cd24fa2a0c2ee90166943c19142e56520d3a6513acba692b052d78d9f0bc182eda8676229e85236906e90442e5652590d6cf6713ec22698d0985d4a0bb6a19d84a6934d0c072b1a4359b4ecac2e131eaa807089a42f06bd50942174314306da360191858d220ed407099585c2c244da56220758b3c8c6ba7d7f1acf0b813ef4cd6d78d679422f063623434b2f)))
(br 158
(k 7 15 0x4f38502466437f214ba6e031e85f2dbf8f42ec69db38863d1d1a4161111a8508998f5fc3a46214ec853310b7ab11d874ca6e5a558d21f7068b90c17348ad560baf82e691d219070aae2f8580d0882cd2ae463361cee2b10691692d0448cd64e06b14ce0f991a14841a4221705b39590c4e23032f)
(br 146
(br 123
(k 7 14 0x12dbb060d0f881a06a5ad8941716a2e967a5a8eebe06897a456525881bdec5558be412d996dd31d7c3419c6b1cce0d479581715c1949066d1a4da1a5a362ed7ad51f70ac5a0b9dc1a9e142c2b1285495add0e6605b3cd21aae2a5626550835ae563d4b230460e17d6a2bcb2694826293d03)
(br 127
(k 4 6 0x78ac21170483706b4a9c8c333d)
(br 125
(k 6 12 0x8503566370499d62850dd0a6709ac4b42c4616e34bd85098b6c94288ec4ce0577a5a6e037bc0bc1809478b90834ad6afe66539aecf04cff2217333d)
(k 7 16 0x4721804bf81c564fb5d9e8706a914985041a1585334c19ae6935f1d4e476d215668a0e24c2e17994cae36ec2cec3a425420d14a282c1702ebe1a1089f659b4d2bf06a923434ac3fc1da9d8833f874ad6a96660382429868590cba5a3d))))
(br 174
(k 8 15 0x15c18ea08b691c1a2b01c124d11c11072b3b270c28501a281a12132dd70c6dd9c2122f839da842c274307536b2822564e196842cbc87308844703e5d7a2f2b291356e08a7e0c1a025fc3a2fe92885f8317c3556216b2341a510a31a8abd09c1afe1449c1a3a1e0510f438f8a7cd70635a7d1eb72103b42115f8d36e4e1d4bfca9f0d2b3320c1a26add064186ba9ae66e99d4831099ba67558b391d943fba8348e330f3d)
(br 134
(br 156
(k 4 5 0x21b591c2510c0c230b0eed6cd272f)
(br 161
(k 6 11 0x7d2b1e8b43b8682c3eb5c1a167f34ac4ae5c2701a69571080d94ee058ae3f8882e4ca11497c066b888695978349b98afeb1576f)
(br 91
(k 5 11 0x5a1681eb651048b622a7270bc22a743328941bab956272f3d)
(br 96
(k 5 9 0x2d0bcca8618a2b1f720ddd9a3616cbc12061617d941f7913d)
(k 8 16 0x76c90a486ae0b078242d158d2470483e45b28827340d0f5581ecd1124c8ec7178b716c9889b6750fed2770f901f252512f0d2b2738493069581a06ad5ace11a5a68f419b91f260d2b973b4a66d59b840d0da560dd997035668a1595ef4b45b3588f6b0695978580e0dc8e6d41914ac090d9706e6d70a5e357a45479681a5eca1dc566b070ae3c6b10616565e863fa9c4706cb8cd0d2f3d1b)))))
(br 178
(br 159
(k 7 13 0xbc0fd64bf8745145114fe1d17f48474208e34ce0842246feae1f6342325bf823832f229420f1d5e9494236abd897a1095c7722419fd7a2f0e94ac4dc36979060f10bf8af7a4502475a47f03e58d1e1d08ca463690d)
(k 8 16 0xd2295c03da40eda142762f6903d2614e1c3f22fd91114b00c5ec703cee52750d2841a07472721816c1885966d20db22120db786346b3a8755b9ddac961e21b691c1cd9152d67583097b229a0dd71a1e0b4224e836d20cda750d970340d1ba155c1ba5a4c1ac397bd12e2de92392d0a570680d144b11ed649a5c18977a0b63db41a0d2eb08b5c1a197858290f9a654269588ea1b2e0595cb451059a4750d2f2306e16091190c2d058ec87261d8b46e2d97f2c0b4bf60d0dac4789d0e76694741))
(br 186
(k 8 16 0x35d2d260d045425e08823960f3b17b260d179680e110780e112f5b15cea1d60c1e760edfec34247d65824226e8241dc20448ad2092d81f92faa5cf96450486cb8a2cb0881b2ee1036f51e5a1a49c1f8b9f2c5aa10d2f0b0750d974719c8e0d0b416a7574c9224980d221a5e7a0365c0fccb95cb4111a4b4bc8c0d70a3c47e5939fc5a3d0a21a52c5b226b0f4a90b3586c1891289da84222d6d2f43)
(k 8 16 0x34224116d3e411f70534e228b42c27690a44e1a1f2076d22f5258440347a64a49c25cb9fd6cb50d1262d26a865c223b048a5043c53cb8821f510634ec11119047a962188db43d8b05ea411ff11a411ff8307dd070e213331d1a8710ad4364403c8a572d0d2d8d7038be47288243e453e23869964b048356ccc03a5d7a4180d145e1a3b8cc5e535b0b0690ec3d842c3329ad89f3b47410827616885fc5e86d6034a486832085b0349c3e482c37e0524b17998fa075e8bd9397192ebb32f0b02d0c342fa1e0d040d5bcd)))))))))))))))),
  (br 178
(br 165
(br 110
(k 7 14 0x127b298dc1e2294c0629b387c25804ecc96f019ba083e031b83c71078040682622f54d1a13009761f0094c14450094dbd2e31324267b1887cbcb403b25bc6218cb862212f2315c3729b780e8a015180c5e899f402537199012ee251b8c4231b9081471028ddbc0303dc946e235315)
(br 106
(k 7 13 0x711785426e6178ee256e35144a68d018be28d29894540d01388931bb89d9126b6497ca82fc905442061a8f83e21009db182a1b9fb82a1a7327896010fcb812350f8841e761d884e65e2e7b)
(br 114
(k 7 14 0xa69700b1401199bc726e018e4393700b18024baecdd8a4623cdc1f22b0cde574f01147b0b288dcc2fb54232e1a2a214d60f378142aa6298da53951f4b8042614d1a236f09804dac67b2d)
(br 90
(k 6 10 0x178fa940652b98e21f8fa96244c8842609af94c7c2f33d280d643f1785e2988dc54a035563)
(br 162
(k 6 9 0x1b80613991f8b4ce1523c221c855053201814ce133f23c0a3f2896b0825751483f03aedd4ce159917)
(br 102
(k 7 12 0x354b225885547212c7eaa4b82e531519ac83e711989a7897378f80e1351af4de971508c06e2393707e2dab055942100b38bc0e6acfc5e14b2f562a0b8054aceb21c6420139168545eaa1a2ed26991bb882f2984c42aa3e0f0a6aa21393b)
(k 7 13 0x1a021d67e01048b4261eaab1f076ca0d0146e3b5956908c310acd28a6298a80a0d01155574a0a9547e0b94d1b5a4207aa1ceecd0aa050aa288d4a02834feac30885545c7c072a0981432b080537128b8a82a3b03d43e028ab0a080a46258941a7f511e2a051d8e43e1c87d8721fad610140639024545d5401c920d3f2985c7c6d0b94cee8d068a80c3b338551a5305950f)))))))
(br 162
(br 110
(br 161
(k 6 13 0x188741d1fcdc0e5b888021166b3905bc52298045106aa5bc0a5a0300e4253188a84228a6b74de1443fc22b7012f004061597)
(br 126
(k 6 14 0x57021072680874ec452909320a8a156e11012dc146a5a05c1c054196a986e31298a8066d11d4e5c6d288422eb72f)
(k 8 15 0xa6a33f31085ea6e6683c13851dc13851f503cbdc1baf881175511fab10a2f3aa78ab0f191c5002662903a5d521dc0f5210f12a47e70a37a5c92071775003bb0ea5eac7d43d884fccbdc4f4880ca697c59912ea6669ec7427915345a5985042530f15bc883d9ca330c071337a5d3c132a4864485529dc6a3a0d4946e770f12267ad07a9859128dc4ca69903151764f48a68331d71264a6c70885cda3e030796e4d0ba944a03153103b9717b2c93ae47afc9f4203cdfa1e3221dc7e41ee590dc4aea615f87c499298553c478788bf44f220e15c025a05075225e4f5112651bb09ca29e9111004de154741)))
(br 106
(k 7 13 0x5d0f8d45e7627082760f8d45e4e46944ba1d1387ddf85a2f0189aa500aa43e2f3b31c9e442a388bc2a350d18e7607a8548406270ec4e1f66fd00c21339d89e441e362b41eab552b341e761343f17d6e684a1e1a0e83c3eca30aa5c5e01270947fc92117)
(br 90
(k 5 9 0xf652ad9d8a16a08285e6f52b89122ca087d5563e0f83c464135)
(br 114
(k 6 12 0x1b20bb83d0ad56281ec5ad05c364e0081e5a413541e368a0351623971481553390307c0f1b3b)
(br 98
(k 7 13 0x3c47c06558444d12448a82603cc8545a04cfc2a2d2645abeeeac2094543303826053f0344e2aea2e1c8fc2a279105a3e051c854068207e5a451bb355c76ce054bdc1e20a80c223e2528543ed943b8dc6522868ee1d571525cda063b1b)
(br 96
(k 4 8 0x192235d6421d87e914ee02174eca61d71)
(br 92
(k 4 9 0x51343ae30d238a9092e067f)
(br 100
(br 82
(k 4 5 0x150f54280a37892143e154d)
(br 62
(k 4 6 0x11c1a1f94414478bc3a1a3f15)
(br 50
(k 4 8 0x2f5522a011c998bcc905)
(k 6 16 0x2968bc76390aa1564150bf492224f8bf5530b221d68d1680874062e8a814730602a283b92142762d830280db45f5664af43a1687c066c95d0a2a3b59ad))))
(k 4 7 0x165561f74495a598500756adb50343ee5977)))))))))
(br 161
(br 123
(k 7 12 0xa2c6d51880a1d529ec6242189920221294a29a15190b43a7b0f83602ae5506d4a0da95252e960089ea42008fc196f26938da05084fa026f122427ea206c04a543884c431108ca583a4b269ec3e192d9671b012aab88836ad2b58c112494211510a8c83e310cb549c089543602d55741)
(br 139
(k 5 10 0x300936ec0fe1d3d247229048327f1c83e191ca7854128208202151999)
(br 119
(k 5 10 0x5365afd5a6a1b00877550d97a1d6300908011b03d1a6335270fc6a0103)
(br 151
(k 7 12 0x855868c8224ede0d83c3e298846402528d58e66ae14c03a99a83a531f574f01aae135ae1a9ee13d5eed7a0700eae122a0fe5e61a0f80492ae054021a4e7e0fac708a4a343a53571249cfe0663242010905)
(br 111
(k 6 14 0x25432ae07f9043ddba2b8889a114c948325733001b752a546a1b2c868cc638b02864244f5489c8b0907)
(br 105
(k 2 2 0x224d)
(k 7 16 0x7c42ba3107cfc0a0db344b4c8dc64c6311a814040052dc40a42908fcba3a0281227068f8ce530244ec6e2318087f4b1393cbf7b164c6226a15c0a532083466b225044660e6304920bf9eca6b2073180664250698c0d01671fcc669cc83a4d5086a921a1fd96bd4b13a09b8cb787e052a4c6010d0020f1aab98c710086526050d0147e22997f29)))))))
(br 167
(k 8 16 0x971c8392e9395df40a0a934aa06268d4aa312ea584e7ea30649a6303c9a623f0bc7e9335c3e41e362a5426315268fe2caa1a2540e675b1747f5e9143a02051c8d8ba4d4589a9f03a2c04267f31174024a865f45454828e42aaa03d2a7d5f15caa728b3f330c41a0f891cce0f8a7ccc1a363e824320fa24fc71518fc3f4b310be4fa2f358dd0832310547efa0c8ec1c1b188ee257c02bf8ecc20f88480538a58342a66aa2e116023204988096306412025f22b86ea40e5512a8e640bc022fc78768d90864141f0043e32353b41e36af261a8153f462b8fdd327e1a7d2d)
(br 154
(k 6 10 0x5d7e7b17fba0f74d03c6a22568146a7b51438390925a4d1cc21545ee2225699340299ca2362e4759)
(br 172
(br 159
(k 6 14 0x1643a01cb60f71f0e93c640a950c4d472054be28d0b8c98a01351f87f2aae134540f8fddb4b47e1f934c5321a076449e9521cd45d278d4c4c93f4b)
(k 8 16 0x156051f8354d1507472a5670bc2a3901aa83e06a35ec6169b1cc83e0f80dec2101b18072a0a9a8c507896854ce32223a80c45018687f2a192a8d4762e308bc2a019c4760294adeaaf61c88e3e0e8726d51308540c2f01ab42296c60e893910ecaf0e9a4985d0ea2050b52e3754c2e0e514f0a29e8e03c4a2755fc88a2174f1108e6e1d4b81854640a81464961e01c7c5e15169883f8380a22ae4b3541))
(br 159
(br 175
(k 7 11 0x3781c54622ec54fe395d06c767f768085a2f305174620104c0e0165cc88a310c41c5413008c475c4050081c228f814263100802310799004b54401ce20c98ce2fe36551897c818be81dc402051d4b)
(br 173
(k 7 13 0x7e01004643f3e8049c0500a88e46c809c4723f8d26499711c8e2516f31f414de17522b271279ba4f0d1ad224e6e87e012d514f70c6375d0c8cea96f0c4aa0376fe3646e6d3f8082a015d1c8141c9c59c2ade036950d489224efa4ad49fc78156f1bdc4351886ee9168d84e356f0106cf64f3f07)
(br 174
(k 8 14 0x88fc352a8c5160c92d8c36ee8627e19248ba314bdb2ec968b5c8e2391f87e41918dba4bed08624b2f95436458ba390dbf84f76497d6b12cfa2295c2ebea5a4cf84f808d8d4133111ebfe55da7d54458081f8f24aecfc2100a7ce41a865d5bc0f14d7d5107e491d5a61b4a908be321a23d341b1a955255c551a86cecbb6d9acea3184d4a190f1515915c4e3b032317f004ec2a1f112f4f941f8779492388547e3e29f1b0ec2a258060c310e9bc2615195f07)
(k 8 15 0xd4321569a544a8d49c71108e426b88e6a4ec33b885464099fcbae296c6388c49612b1e49a90a293b67e5d45084670e8d8d447ba83dc67571d4746404154c631009763c012e9fba3476da0d57f422e96384c37c7ab8c402a217e54fcb4953a8e44a908ee3ea51c47ef635570e46f71009d80da49fd5c1ee1d195907e511f06a3bdd0fd2c4e8f03a3f1f1514f1ca11010a8227e3607c5ca1519165eda6a95f07))))
(br 160
(br 174
(k 7 14 0x178ec1a0f1ab3288e490481c3b1783ec72c60145eea3e1d8e43e03ec7c58c3f41f1014847dc1502878d8970486e1e20f4125c4f4283824540881f14d072f0bc2a93971b1901c12bf1d58a7e24e5c1f3b178dca8074d1b67f028f8a080d0f8da8650a366535019752f238ca45978885e7f284420f3b0d876151346c3c41cbf28a8ce2130931)
(k 8 15 0x334391b24cd534299453c633538c6a151b0700f31c3afe5487019742a6a1453c95910420f9115190545e0f9ec646a6203e5cc64538ca25e36359c88835a7a6857018c86c466418c440e6a0f063b76d8d4446c62ca3eafd461b07d5f8c8d4622a559d4a3312d1768f5fd094292019f57fae36990d1ac9231014fa2ba89697e0d1446e644414442632d0aac831a98c44292511b6500a71378546419354109025766f0642b2e08462ea0f490640a4b8a897953f4c8a147ca864c4b91b0d0380f7503c615c6390040e15479bc6407354147))
(br 158
(br 175
(k 7 14 0x80c421d0c80619971444272110286f0988ad86f1ca48de8e0d874a20a8214d5c8a191fc263e20844a202a31b2a6a3052d0342e24b6cd6178f092729e0188aa9ca23c6a2ed6472ec9ebd15d431e14cb5425daf9575c34630c80663328885e2c190515)
(k 7 14 0x611ec63501108d8e497248760324e9806ca07990de190651a02051c9d872a2821d81fe0d884ecde397f264ce391f87c372e064de2a1b2ac787603e50d2d54a1f0bc221b23a5484063517c670a8bcde1a3206caa35115700f12f8cc7838550d9375dca0f8d44ff87496d83963528d46f190f15125c9213378854a051043632004de32a5294841c6a1d3b17))
(k 6 13 0x3606c1c7c13519f46402e750763438d8171b838c80814070492c2e03a64646ade0050e511901402125a06c0a122a39))))))))))
(br 192
(br 154
(br 174
(k 6 14 0x373c89eda27b38ca4d8b151547e063b1547e21328287c3c17484547249259c45f5109847e6c32a4c9ac209c0854d46707e8ce5d29d685105509b49a6725908d429611b)
(k 8 15 0x210f8043500b7a5c028881c5481308473e2fa8447220292426671242612820099c1f09249769ca40f40884413a854f281b30d4eb7e00613bf3a8f8842a359b0d4eaca1450654940524ac87ea3119023380436a2790706cce1308c1546124900a134e7a025150f094d47e029081e1f10d9ba9943284c54e21f04cd4a9024924235750e6de6c14c556a1e22cce6515212495a83710fca24b924947e540fa7c4dc7e150484552510fc2a09655ba4d84e70ceab96611197c923b590b))
(br 174
(br 114
(k 7 16 0x615683d23a980426258a4de1d1e89409129340d565fad2e8b52504c02660fa85964341ca3cf2166793cf49ac2aa019e4266d4583a32078add10f8766c2a9bdab54341f412bb611c5bc4a1612ac8a4130c9e8b28b1d4f1f4cc7945966fc540e81aa61f00864f51607ea6daa19591b)
(br 186
(k 5 12 0x7e393d1d82c3cc60507616b92fca8f207e83c846d16408fe415b90d9552a5f59)
(br 194
(k 5 10 0x90cd345532492d8c8ab3f2dca8cdb90687dc523607e6d661b55)
(br 202
(k 6 10 0x17c330f184492f99cc99a0f19ad83f284b62a672a17906963e81c021a03804646a86865079a1f8143cc2361082a3f6305721008d97c6483134f23d5596cbe339a8159)
(k 8 15 0x3f4530989a075a2f16a87d2687ec3612b9cbea7fe5d1e47bb70609e967a1c854cc259b8e2393b27859b2259360de6b58c0fd0a8262997456b59c3c81672156304c9baa0fc9a1d630307e8030e97522c61b1f52f8680aa99be6c1f9beb58c2702092163d04cbace819b0dacd845307a7e5d1e412a61d15018331ee08ba52260e84c143e824cced0b1295a7a095b67fe0242c7b5adf604c12163d611f03ea613f2dcfa4906985540a99af96e541f53083ea162f998a40fd5587a33752157c54330cc543ab667190394733a340a193d1b0f)))))
(br 182
(k 8 15 0x120281cec2a1c9c402150142a3f00a051cdb2fad998013b0483502029c52c5a52068960d092311c5130b6e045300a0406133d8480a1781444a6967a12ca4b614d2cf43d16a3834150a4120a410f00cc61f0147fe1e2b738bd80509258d5090052cf48eca0256e4d2594b58d96e10a143cd6011917c5a03a5c2a2d090655a8e6107c573f4b84c422a904f65a4b291f4150284812bfa07c24436a048122a132d0450e86879ec32be672a1d95c1a23806710cad935ecca6b59)
(br 126
(k 8 15 0x2e8040a531f8541207168e45bbb83e4f6352dcb65b9061c710c87dec498a88e06050c878012ea08b4d5848f498ba011fad83496b7550ba4704935ba1ab71689a2d416b291dc6a0f90fa92e2f25dc8152e80425724155230852e7b1792c2a25c5b29b6013099a7b6ab28d43f8b072190287ae40f6a9a869e85a07178f436c0f343f69536d2a1f20380cd4aa08b2dac3415658351086a64f4154719006215d0281a8f88434f5e42f1a94cf6ae108b432038b5965f013b59)
(br 158
(br 165
(k 7 12 0x4f6588cbe0d2d8460188c341080f6d6dec5f2d834674ab545b63cd0067e4111bdc38396301877633f0662f7b319dc7c852f898ee616d97c0554cf15d3c720509e0e1113d6c6aaf868a8ed1ea984c02aa37a5c8cd47b1d8723fe5b0f62f70342838cebeca06845ba6512e10838f92e0639496b)
(br 186
(k 5 12 0xe4359d855744240bd8074d248f40cbe01caa388c3b984d442955b)
(br 194
(k 6 10 0x255662780c7533069a885023db380394504ce3a030f8c8192a8f8929e389546a155d0ec7e063947)
(br 114
(k 7 12 0x75558061d9b0d0ba031cb1461b5411ecc21f7598f98a0cbb8743f3602ad40511068ed54941fe4f6eeae031d83e5f6a868663be8a1464c2b60f9025d2f864062a04585542280cf6f2194147)
(k 8 14 0x2d894c608c9ab62d8449a4a47007c7f5a7f23feb6ab634a83b40b184b94c5e8f235b2389466e7340a93c1f22f410e4ec9b2083a233091e1c410f99504a470f1104470a0e90446153f9ad8cbb8611f8c29e514100d3441339361c1fb919c0d5f269e83e0f884061ea034323f9a955b10432030f902190fdca3bd85e1138854720519a00b392ab80c0111d8c0e761bc028e23810027b6721c3fe5fcd0d55)))))
(br 110
(k 6 11 0x14cca608b2c66251dcf635bf230a65f7707eab5042f8a48c8e0b2b4be826e02cfcc662302c66b6128a43b92b5afd04be2a2487eac2167)
(br 134
(br 186
(k 5 8 0xde3f008e2030a8047b210b02a21090856d72460d42a1e2125)
(br 100
(k 5 10 0x128a8039b0fd054048acdbb99c018242c4a335b21c5b0b68d0b089687b0ae4467b)
(k 8 16 0x23a1c120480eb4151f806e42484a4c07b380c6a49048022252516100a15471f85a355f9ac0116aa9485515388d402030b0d03577bf5c91861004beaa520bb7334f6ad1197203309ec1fac60746e454b94c54061e018ef0a6ab65c8ee0d551dc2301d69576a6a2cc1eaad3b83f55609874bc454553a9a879282d791e552db25c92756b0f27555610b1189b558fa999725c97b9d4465caf8eb561a04d5c2d04a292cbe17ee44b5a538b4a42580ee48c03b5858970b615b1f)))
(br 198
(k 6 11 0x7b1a80c012f998125fd1697471493097c6a521998504d70341c961c85a12cb0d472010ab2f6d725f335b)
(br 190
(k 7 14 0x3f61ea9b3d81ebda6cea1ea3e126750f51f15cf22a030521ea0a1eb300a153e8f45222099363e010b3503ef69b42acc4781c2cd56cb36d83c4053502a070f6dacc4f029a928f6b3014fa6a528207acedc39388041694db82ced5364af21c85426010b350d)
(br 214
(k 7 16 0x290146a1fa1d1a00c7c023f6d02cf61fb4385e710ed6a596a1a8f43a2f0a9c6b4f60f131c59d8c0f3384c6ac59b250bc55a6721c058a50fa23e72894de3d0e92eb4568fbd99d8d6c87b7)
(k 7 16 0x16c6a8520c3e3ea104464a539e81ab7726503f4b91f3b83d2ddc83c4ee0f542b18fc8091ab9eb4beb900f11b343f6ee0ec5e15772fb5cc1808bb8fdae6a50e02c7a2f02c067205b886e2ac621c7c06151248203050fad02ac6b5b307d8a62c39a928be4d388040eb18541e12145ae5d249c42a2f6309272132b8143c940780c248c0fa97c7ecd6160476a4a25854261f50b350d75)))))))))))
(br 185
(br 174
(br 123
(k 7 12 0xfc82ab35934ca0d83e1d111d4d64903b5534c41918928051d6e954de189f8321b07166b5550046c493384c0e629ae61f894025083fb94907c335a9a111ac9d64188952c9a6f1cbc81f399f864b6310b)
(br 106
(k 6 11 0x1cc16d50268c09874127697030019b47de494e6975d105aa090589927449049b2e023312c4732a787c1f24859760724a093401d2c421e01d146d923b51576c91f333f)
(br 121
(k 6 11 0x165120b335560b02c3d123e20a2d120f030635905a247c02de0051cce03469c8962613826960746c495aaa8db495a878f81ee6334aaab1f9533)
(br 141
(k 6 11 0x44740e13848f80b1f2781c1f551649ec6319149e07058cb780b552c81609518c83302051303301827746407088246c1b27010d6592081c1632650e465271b97)
(br 181
(k 6 11 0x1ac8a3937900ce4276ab1dbc8f2481c7f0e9240e3603984720140826011941458395523bc9d8676f1fc26ae109c9ba270133)
(k 8 14 0xc63e5d008740987c3a0a03048cf355d790d4332e049f40266048c6271d4b804e4b90e524fa611e4722ea1cca24a1cba6ab203804cc74012e8e59d6c03b0adcf25919866962587403b9b78cc33479cbe86a811cc6619884c23e816f0163e130eab8a6131bc424ba102e4c3a0a6194c3a7292125ceb2330901af2493e98412529c89373bc91cfa732c8f805755449038243a2e8dc03b3c064e5c2e8240de40a00d4c4220809c87250a4c3a0901331b))))))
(br 154
(k 7 13 0x3e010ec3bad07e6c3b4b92463229500a311126bc9281b1bc7e4a0903889356424d387222b700c721cd39291848a7c8caa2220436caa7074791cf44133802cb1b1267e7a6f01426a8524e4de8e378fc621ded92b982603618047a391272e014a98504de1ca5c010f838264a7e255240abb03918b723cb9e44a3b310b)
(br 162
(br 173
(k 6 13 0x4d612ca4524dd188091e495d0141885a3dd250a79fc267e7a014021f27aa80b63a4cc83e013f6f07c7e19110f4996f0fe363ec8964fccc6f00cca7e4133802363539)
(br 182
(k 4 7 0x1b169521b7536d426dba8883fcca81)
(br 198
(k 4 6 0x763e1260432464f0d4a60103)
(br 126
(k 6 12 0x3f0d40272089781f1da9874334c9044d65adc82613b0107c026104e22667e0307cf43f06e326d012f07)
(br 110
(k 7 15 0x5e1764a071d0610747add5d462f4f1ec3c1fd6ac9408ba838f968308f93c060f3214c944f07088cc05a996eae012d1bc3a012f231340f5300874359855c025a0e88cbd0401c7c9e232f0d65e020331)
(k 8 15 0x1f0854a1f59014022ed256a3e5d610c23ea54080c130d9b00b4b6600e4d6102c82b2ab1f2040a130ed280dec853b83e41105decc668f87e0613ad02736055989b251f32ed80a031fa64ca411683e0e0fa6b08787a110e43a922b80406610e839341a1ea7806ba0c29ea6128740b6f1d8f9fc26a300974b405b78e40a5d0080c8c5d248e504d45d09e7a333f0095a5e1d9745e1792806a31d8bcbb363d8d43e2fb3db31))))))
(br 165
(k 8 15 0x6f178147e01188073f189847c3f3c818de2f0281c8c1f805d4ca1fb9584011fa38c2572787613051785e0f3f0088c060d68730a4a9b0c4f3f009c929ca4f07a05dbad0ec060131298ae2f2d3e97c72bc8bc5a07615b06a57009680639cb0630e957d0c4462f1c84d24310d6b57c35541e8bd54820f80e64358f80cfc2f19918358f80c727e17c1d9646238e466bb99e500c32db15434992a8eab6fa35938f2071cb0e787e3d01c58393f2a839871a9548c5f414959)
(br 172
(br 186
(k 5 9 0x1b6722f1ab183d0102c880a011ab0aa8221d8145e820c46a0501869180a2f7995)
(br 153
(k 5 10 0xc3a378fbc8ce0d359c8f401189781f3d0e94c020aaa19)
(br 183
(k 7 12 0x31a8e45e59828c20d39c7c722f02bc8a51aba952756141024614f0c45ef20145e01b913d843231419516c3ea19c15545541910bfe01a38e41ee1c87881433724c96c5b0fbd956672d8cc38471f1c815542d2d9542d873559)
(br 141
(k 4 7 0x408141d8e53c92c60253c1aaa31)
(br 180
(k 6 9 0x339564daaddd8c40a959dec6ab21785e463f1563e2f1acd8f26b31950fc0605568e42482862872b978e40646074b2ba6f00ce40a2f7955)
(k 6 16 0x3b0183e394fb900cae0dc4cec0af6184ec5e87008fc72031ec149eaa0f0cd87770a70ef60f80c974f6b19188a34b8e53c0a55350625e35004147e4b8c47e061fa5c76054f95))))))
(br 163
(br 180
(k 7 14 0x518144988dbc022f029b9aa7b3f0fc5f3603cfc6a630f9883e2f114040a36178145c9780406351c8146d943f1c8143f2681a040d9a9ec0326b2d941a80e1c03650ffb6d3de2c190f98c931c87e3963774087e130f8e4070e029aa4ac887db07f2a0f80c6deca3028722d1b0f014b2390040a36ca318bc3e178040636628191)
(k 7 15 0x551883e2461a80c6d953e3095424108b61cbe6507c06351c8155407d2c0b72351b06c642a81e4c1902dcacad8011b18954154729fadb7f3d8aa0f0500a7b018676c6236b722498448b018159449979bc8a053099432914041c132a018e45eaa73924188d95426469c1f0d804b20c80322de009641427390496e0e661524f2140c8964590fc9e01916f155020a3947))
(br 173
(br 159
(k 6 9 0x2e482b71d43605550fc0b2a1f934de010f8e4051c8fd72e55b59102fe8f1d88f1f40865bc5518808020a3991)
(k 7 16 0x196de99028240602834ec0d9d814061d868241f9688bf85d2d4f1c8324ca2d221a04b28363f1a8e4465c117932c6ea126c79240d4021a5a590028e46cb23f4caeee43e222c22f8b4f2620e6e41e16ca8c644312543e2911153a65ac9c3e86c7cca05204951300968b22c8fa04761902bc8fc593941))
(br 175
(k 7 13 0x51b9135994315ba4435408e49605650b5548c008c457168d47216808c56cd6aa408e4620100462372202ca9988b35408e40a1a83dc0a491541ee4902b080a02e7b2a45048b014c6551c9192e4bb596888ae390280457009acf605913359)
(k 8 14 0x328ca312f3c8c67232ac86324d9e22b26a379724f309041c4f0bd04b44897ee44654353286a025d1f89724b2c0f2a32c45643f02b2b780e4aa482195310c50e22652f00c491b006b26a722782f27c781f1d0e15c5f2a59112496918de1f06cbe0239028fc1f1f815ec09f7876132d35032de0f84d5c62078bebf313f02ca88a3f0286c050fc0af6b201254c644cc2d0386e073fb1dbc8a24ab8ae6a20874fe6307fc84fc452c8287e721694ad55f01044263b3155)))))))))
(br 199
(br 154
(br 175
(k 6 11 0xa031bc545745a8c9605c1055c41b0a88c064b6d8d6bf6f11f0222a4d2089867029087cde4111ee876130a9b2152688c3a797131)
(br 165
(br 158
(k 3 4 0x17c4224b08aa4947)
(br 190
(k 5 10 0x1f01a09c4379c5ad162a509d4be8f3f0be7e55470cf3f07111267f6e1f9c42a8b65)
(k 7 16 0x46a12083ff662a4824b373799546aea1f9ecd61ff20ca8608c4fc823caabaa385511bab6c467c132aa4d42230463ff3e4b926269e099547e224a152071ff755f0811daccc4a99b43ba8310191e427e4b91cadb8a905485d4313885654213a80b2a4a8165)))
(k 7 14 0x2dc08899241c071ea3815179884c8f09df88ec2142c2e62094882cd4712d680ac8985047b66598104c0a038bc942903d3ab92c02928f5e42683dd5261133784d310069a0f80c1d04f24a593b)))
(br 162
(br 165
(k 8 14 0x3384c050f84d3e6680c264a1e2a88c5ac53512e6e55408d43508cf894c44916b6d5a3b8274a850f0aa266a0f83c97031198cd80d6b5d536413b878211abaaa986119f8ec5e0131b3046811798db95a01a95ec3f9b598b40f9e9469913104cb2e6f014265b906b485b5609f92e3f2d0f194051c9bc02821caa8b4d58431009bc0e0045e1507089bc0f0893c944f0084585040f884dec24b9b41e00818c43421189bc1d6f32078da93255b844b4249d4624a11231909e971d9bc72c21f9d4aa1a20888aa1f81aec1cca2359)
(br 135
(k 6 11 0xc8d5265099835755f806329a1324d7101a9d24209b8d6a34d8f174df2606463332e8e064e20118c8802c7388f86d5189878da37178931b80b88d8aa410671d0a350307)
(br 160
(k 7 13 0x71c887d1551d0a04a39301f460303de4c0f1c46c076e1883e448200c74922f4d29088973786e1f324b988ba005d5272e361be45051c91650c43a370a836150e8640c2615a62018c8ad19c41b2f0dc8a716f07)
(br 105
(k 6 11 0x7dda4c9207235764d0e8643f2687426190715033020a845023f0d0fd84192688c94498fd844d408fc34a65c353286c0dc38620f1a8a87e221a81002c21b193d136420139)
(br 110
(k 6 11 0x1bc0e00a5c8f154d0225e154b8d81e48c7852c282038344b9481c9bbb322086c3706cca4861210a44a021f3782a0e5a28c6e2a1281cbc02638cd261547b8988628f23)
(k 8 16 0x706db49b973257a9b078ad14b04bb1ec33717a1d4787d18a8365e1f974b2639b46c7c419b46c3e022a86e6d1b05154367238a942a83cfcccde0506c720f2ec685a070c5360f3f0fc029717b689a2fa33892eba2a1aaccb29b0de38aa0becc3e621891c7a370e0a8c455039f87a07a70fc025da311450262352ac826ee04c721f6ad35026a5208d5843566d68786a3f38cd9b6a51e8bc8fbf04d9a2f1ed687e2f9b3181))))))
(br 158
(br 165
(k 7 12 0x3d8d44955611339a6b1ac63339fbd8d4010997c92aa1a2084c2a352aa14551f81838be5520848ee1bc704bedb554a83e2b818067ef628c73de27355b1323d3c818e435770263f03072d82594110392e6f109ec924f6523)
(br 175
(k 6 12 0x13c660f53c5d150f4f21d331db88442aa6c3a8d0d099043b72a395a3206075766665194662203230ca2a350ca2a223ba3)
(br 161
(k 4 7 0xfc069222335b1040e8125)
(br 186
(k 5 11 0x882a03205ec15018d8d52a0e58c363f3d8d52ab63880c7e0e7a4d)
(br 163
(k 5 9 0xc727d518fc44388e4813f018561c1b169a869028f33)
(br 172
(k 6 10 0x2464d7ecf0733d342f1fa84cf4d4c8ba350a8e406aa1a4091d3c3883e7e923e8feec3a2dbc999265b3a9260718504b675b91a8f2035511)
(br 173
(br 159
(k 4 6 0xdd0097d760dae2b6f23f)
(k 6 16 0xcd0ba39e56b1a87d227b0ec9f761d9bcab1e0307e361f01838062d1745b9ef21a099e406409fa8c443b0c91e079141))
(k 5 12 0xd43201a9279132e9bc3ae215008fc2681c341a9ec72067d1127))))))))
(br 126
(br 186
(k 6 11 0x8d4621d1101e390ac5814240449c063f0700a31a73880c2a12028046a9617b446a01018721c9c40c5ec6228fce203150d3d12e124b23)
(br 161
(k 4 8 0x188cc9722552915466124b82233915b)
(br 163
(k 6 12 0x1826ac98b4221a08ad8b7438c6f60f1a86a9c07110d56d844b16c1e21a1f9c406f6019822a019c878e22f0f61a7e0307e7101868a87e15018898c88150907e22615b55)
(br 159
(k 6 10 0x4698c2a1a411381a5725c88150c4e28f3f451747e1d0a9e58c02b61f8158d1fdd9e51c712643a622eb197a021509)
(k 7 16 0x142a3f1c82b8bc1f18804abdb26189e4aae25598caa7e4b1540c76c98fc8d31910d0148e18c991e47499b8324702818fd0421179e69ca41101d85224d054e20525c0e2d00b0801079d8142a971cc8a38319106e0319248148e82992903431910927)))))
(br 182
(k 8 16 0x1d8cc330624e3d08afc66be2a0748e661d4beb90d3d129f862110bc0a113d0fc3f0a9899ad8473d8c4766613c422f0d51804f40f3d91a62525a01c44091892ccc8c0182854023104a08960c4028a7102824967a068ec9594111892412228040181018fc0a15470254e4b292345e5a10f520286a4815630ecb48b1e010e88f4b292388a57074042a12660492c8c4793d2cc2a70440665258e424f5542d1183fe875b2099c1699a9c82d616c3ee4f61384446a70247682333119)
(br 110
(k 6 13 0x7a33058223d3383a660b5b06a3127128f57211094127d33058a816251ebb46f008bcdd465a0181c22252f8243147412dc4a0446eb625b923)
(br 146
(br 180
(k 6 12 0x9b24875c45d0880ce45e0500a2f38bc87e5a523a98457028d42a1e25e48041509002bb153c81802721618c47755ca78263f0fc6a150b2d8a43d7e169f4740084f3c0be50933)
(br 172
(k 7 15 0x1340e6d3b2b80c071f80d84121c9262f38815e4ae0a48e5d936104d38214fba9ac5b870d50ec22b8c4133f2ec543c3f10a9ce44603184d613090b01db699c0bb6165702d179f8590584129e0042616108152af2090f3b6b98710e090fced9745a0d43d0e3aa1cbf41e292c2ca2797405378c69c3d028e40c018e42616573f11)
(k 7 16 0x23f018543b650063500afaed8413259caeabf3298424030481526520540b5a350d40302b935a54f68e6782c220b4cca10b3f905a6629208222f0b9505e790385831c3a4d24129f330e50e05024ccf43311db0160320cab584b6db94cee47285b287b1fa090e21599ec6a162591d267a6561062130e8547e1fa28045a6607bf5b)))
(br 186
(k 6 11 0x2ed3c050f0e869e4150908d150287a14b51aa4c6e153c81831e5090b096055b1bc248c0143c06161110424f22325)
(k 8 16 0x844b415284eb0e352ec1f2db90449661072e51cf416a1c6a508b6fc17d083f151796b5869483d0d3300a350b5b6311f0d5b80cb70386b0d3f0fc025ac2160f466a1150913cdb17d0ec231826fc9c221f99c93439c476622d1acf63516b08bc2c8f0b5243a0fc631e1dbf3321c167a1e8457e25a4dca6772b65f93d720598816033f0bc1f0b074cc221d82d3cb40b278d6c2b64a27876061114ec20b2dafc1c0f12422065ca7928766f0087601b91fa3825044b01a5c0eb7128210190466b625b923)))))))))
(br 154
(br 163
(k 6 13 0x11ca37901eb51ab28be1f3f0fcc43f5517c060f9f82f21312a8387e15110b1bc6739388c45e1082a8c0a8fcce1e13c566c3f2787c5e21312b4d42c5d22338aa161709a8d4e0509)
(br 161
(k 6 12 0xae0501902e6a7250893e491257c6f0adb86f178c5242f0aaee84942c15244920a0a9bc1bce2939e4a655b8142c67a70421f0e804e4de4b1109)
(br 162
(k 7 14 0x9604ae3e9942c394100c0a131c9f874ad05b38164d3b013150724815830787d4a21248583a971c9240c074885d5a4d109dcd9026102cae56c08a9a84a2b416179701c924d2f810742605b284a1745a69d988211899c1c22471b)
(br 165
(k 7 14 0x52894069b01c6e01cb8e4d4390f0843e131c4262e09af57612010d43e0e02e115349284240272389f5e4132f551f4c2175b92e4a0084cde1e614d272edd3e91681092aa792e7736a2c266f370131e7905150a117038240913009da5c13d7e5c54491285c265e6219e2f2eb7178130f02fbab7310f8bd15098bc841c4f839f4c22208b754231253f)
(k 7 12 0x17eb742a40d4838050980dbe4653eb5c75420280c54240f054247f1ac0888720a8e302030925a38350480349049880a2a072fe155fc98ed345c1f04cbc721f5bb7ecf1512692156e8288bc972dd408fc356119edd24b284836760256604878909363e3b52a046a2e0fa2a6704815023f112559)))))
(br 106
(br 162
(br 165
(k 6 9 0x19415372a9e83e230840c032e0f88cbc24a5cfa3e013b0ec5e232a804b41f508b446bb17942b33b25)
(br 160
(k 7 15 0x1279a810033f51804f4c96792402139707d02762684cbc1d331702a0ec91d804e21d01897073e8b47c5ed6bf2342a0117899519e99e1397204ec3b38999921d0113516132f17911ce0f5265)
(br 135
(k 6 11 0x1744ae20300c3a020fa365d01175c407032f50040312b8a0704030ed480771018176383898f8098ba682601072f)
(br 120
(k 5 10 0x8fc073599492004fa2e074d11cb82e5493d74cc19039682e252f)
(k 7 16 0x3e978cc922e6b85abfa4d12822254b839541f8dc227a4d12a8c54155d244041b0f975c4439243f637089e9344a5e0b5347a0bc56a253f307a6cfc0fb5280846251b979094acd54942110af385e1516a692615b90bd244d249982d0388c225e4a3205546111f9e842b597030d)))))
(br 165
(br 146
(k 6 12 0x3309a840e092493cf2048962621009d8bc67a59e47101854245a388fc462f10a4868ad710a86d2f1284222fad1f1183c790325)
(k 7 16 0x5b8947fa87559f8046a3b179c4710c8f80c211185e4bc91e44a370307b2ab467a846e4f7100c9ea13f00d920f0c87c4c0200c3e7e090247a2100838a8da0f9f80c3d4092c4c1f33c540613370346e032e01cfce2660067a219724bc83e2847ca10971009d8ad389247e9e1f2f17))
(br 161
(k 6 15 0x7a83c4356e5b0321e2b738848150d2d8e212ca0390e92084c7727aa732844064b1c4244b01928ce546a258cc5e8155)
(br 160
(br 186
(k 5 11 0x2d82a1203f2033d3f389cef28106c1e1b8741e7362a0d874bc4f0917)
(k 8 16 0x21258ff81a7a1c42a662f0553c12bfb7012e70f31098c4d978b34c77204df8075b3c8f28e036fc269c1fd0398ce23b0a824ce54034c9f5460dc1cfa635aa641da3151461fd319e8970ae79341c2607f43c26c9333f2d43ca58fc2a13048743b4d07054f2030e8f2123da30f43a152783e874d7d7106f8ab5079b3c9a4b8ec0d921d0652a1202469f4325093f245f0712c32074d09e0750a5935e426e489978b8663887d1c330903c761d0f99e810f866fa199f9c4025e2388743f1fcd2f5921d38b341f6a2f176b))
(br 159
(k 7 16 0x3d0480832e233d6d16d6151b0bac90e8084c1424d4b47a2982f236269e4240d56ae83ee68052d6a373c8eb881a5d3c8dc545c56875c42aaa0b63d05eb52c4a0904b9ab51d710aca82e6483c4b2a5501f2a5521031a85ba4d0881d146c130f648b8248449a8a360f27a456c108792a587f17813f)
(br 163
(br 146
(k 4 6 0x1c45e0b8945e229621)
(br 186
(k 5 12 0x258f21504a549eb73b978c384507ca8f2150c76a06361a0dd322a08834fc5e42a9)
(br 182
(k 6 13 0xa31753807319f8365e710085ea7519c5363216a9e8f3f17a8c841d3896a36061a0c9461a5188a9c241f88d48cf5697a8438c7a84340be7a853c1b23d0ea93f114b)
(k 7 16 0x370798a86b2611318685e5f06a9ea22a75b12942a306e5e0112808839f9c4021b97a8c4a8a01c4a7e2f009080e1d38a8c4a061a2499e063eb5cbc27a87bb3e3c2f87ec0e7e27a8d888251b97d08e2679f90e2638d0a7a584d51819c4371506e361f2f7900ce2135192c99250917))))
(k 4 9 0x174ec5c0f8ba8c44ca71024554e2f)))))))
(br 114
(br 174
(k 7 15 0x166cd62a6c5f2d96a361a628c812cf459cc4a1f50d9550e4131464ffc9f50826791c8580a6f1c9e8fa4d0e84c06251eb982645333757e23c24fa254b8599e6786894f45d33204325701d2e16e62a1e8cc3ab61b8149e734107cba12c327a3b531bad0f4094669a5f150cd360f1b0d18a2a199e46c64b34d834be4f810f2338141b9)
(br 162
(k 7 13 0x5a011981c541553a8c440e8f95a6f530082488b08ee1a3325571bc0e3d4b8ae252d0084c2c134365c973900f0d1b0e9e818dee0387634478503e920116859d8c20f03c2d1301d69644580e4d129b5d75ac5530e4766f2ebbcdc081610a9e0f0186c3a010706c9e8ec211874361a13492460f2519)
(br 158
(k 7 14 0x9a1260b0f5b507d9c6c60fcd868c61f4d8cc824a2cc1f66307e6c347d42d894710d03a280e332a4530d090221fa90692ab81a161f56c0e25059dbb89b07a25150f46ed43e1bb63b84d4671046341f26c44828a1f40a220892ab8beb501504aa16059d80f6d455b2e36287a87fb3606c22cd6a9b6181)
(br 126
(k 5 9 0x7b0806ca1a32ad9040787c7a1a412d8648c5d33)
(k 8 16 0x7a1a332f801610f8f43a330241f111e82c664a5a00e3d16b085a9c13335b09594650494e6f5a8dc0a0300b0812028192a080a8055c16030d09425b91900c4b5a4617c2c3ea018b466452382a130bad2cc2a1300b0ae4738491cca61410571c8143eb0e615a8881308ae7441e56accc36a1a651940e0908985040f0a80c2d049847c9607b144c02160192c8c94395389622653d55)))))
(br 162
(br 110
(br 174
(k 6 12 0x4e0d8bc820ddd249f45fcc90437ce738ce410f02c1ae7cd12bfe84ca5c05462f25c664e0d9e9f44a7fe3ea0088466249f4279e9bc664f320664ebfe2a25b9)
(br 172
(k 5 9 0xa65a295dd5a20e698474611dc1e20f51518504ce1e0319a678383c684fa6ea687f2774923)
(k 8 16 0x15651c98442b4243854075212615775ceea3c772739c1133774f4098864d0292679ac42152a696e43442a78423652a15dc338ab1c82850f03c7d022954cfaa75188826010f8740d840e855defc1c378043e9950b088c3694c7c1e6b9acc20f9933854c300818de21230d0b06f4b9394c711b9855292039914d2e36519146e2a09ddd051c11119049a15338bff560f15a1ff0fd9fca3d5207b082145518051e1423cfe4c27ff4a11eb49a610f191)))
(br 126
(k 7 13 0x13b68341c56ae4ed1c5c8b88a41a6c0c34f4c219a6b450d2b80e76ee24f6c198dc0437198a80c1c6b6e9564e032341f64d8f9d8e51c0d08925ce199243ed36198447d4571d8e4660517936b42756a6ee45c84213340eae3b671dcca03914341d0bab80c00d3cf4662d050f)
(br 98
(br 105
(k 4 7 0xfcaac2170f50e40a3fad03d47e2ad9b)
(k 7 16 0x41ad09db6058baae104dc664e1de0d6a3f61827a1a1112ed87a936b56b115460b5a89451e087a9fb641a0442b5b9171de1454210dc163b8dd5c8a2a1dc3eca69b81a52b5220f4341f93932928e56ae45d3c910ba08282a4d0897dc825500e4d1e86a7c3d03a5c948e1100a4a9f206e6d684a5f7208774acdb3077b7223b89db61dd2cd87a27068942706896e411db171f))
(k 6 11 0x3081149b09286145098b42c761843d41f6cd4299b5ace27ca141f42b590842874ed841a21a50e54b02359248554dc84261a5b3))))
(br 110
(br 82
(k 6 11 0x85688dc23198940b370c30eb35f89454fcc0911894be47412fc4b8a12d583d0d0f4bea708ad8cd7e14c1e2b70d29c1a4e41610421d336b1b)
(k 8 16 0xffc36209344e251716c1a6b002031b23c1a03154c8052b85e0236099bc547d5191e649d165d934367d2f92ccc5c4625b90dc5b2ac94741f9ab45e2118f48434660b153390428c9c16339914637131035a25028dd4c269b9084e331d15338331ff07c8943ea822e1145a42361e0f4f2d10e8dc3466255f882330589420894b699339ff8fa83e1e0789c76330063e1b8086ea61782f2b8fbc938cc6c27458ec6733722e3387572034cc6daf34ad42884361f61))
(br 98
(br 126
(k 6 13 0x828d11824667903a666d3b984ca1de7aa60e43fa7a233f2e868464119848ba17048755cf22a1f8184e3f3c80c05c12373d1f4cc469e4b2105)
(br 134
(k 8 14 0xc33138f44cef0991406a61d057673f20d4c2d1289876b4138f48fde8d09c4c3f33210446309c3d47a9e1b44e5e24531a8c341e91cfd461e60fc7a1a0f32505e242452b9bbb8a815530e87a33138987e1d0184eb43f098664125770067e23b505096050d0122ac75598d4e4e2e47a090286918125b069243f612a8580a0ff815ac636102357298a8147e1a015e425aa8583444940723844fa490a9544a138947d479b9171f)
(k 7 15 0x630192c8c1502a3806151084ccd319f92c2c3309876054712c0a7b2229c22f20b52884061182c54033f0280a964a07883f775cb2a4439038fc943f12b0a080b258bc50e05904ab4f81c7fd0f5a612508c7b223e258144b029e8fa09413b4053d1080a961625034423ea02cf2df61c814843f2598267021fdb17)))
(br 126
(br 96
(k 6 9 0x6330ab429974f2e22283ec955391c7b06020491cf20aee1dc35060f4ee1a830131843824f2bee205adcd)
(br 100
(k 7 13 0x89e8687279178021507014f20281c021a1ba59e82a051c998b84926f396d645b05fde7b904835b6b2d6054720533069644d0484904edab4cc3902ab4f45d540fb6507e61a01e21fb3d0d088258466550032a4d07c954b6b2092050d089e8250a0688c4f6eca04a6c7292cf2121a5b6b77)
(k 8 13 0x1b6aad1709c96792df1adc3325ab479e3688688bd6c3e688e4d2280c967911896793d550ffc71018e4f21e8ba794b23b44fc73594c220964c2650b4a600938e296793d083209d92c04333c9c8542446b0c66023f2e9e56ddc1e86876b6592084e0d1d8b82e25d6c39acd1069a20d09c1a7a4117439aeac00ca75a0920b6c5c73bc82564c2aa25482b60fcd0e0f9950d01f21ab26b771f)))
(br 146
(br 78
(k 6 13 0x1288c663d059020b42bb87fe1edc9dc04791563234ee074725d04b043477371508c663d0585c0496420588e11059285d820a0285461105dc2f02215920a5d2ace45d1521a5)
(br 82
(br 172
(k 6 15 0x2aba1d0baf23b0fc02167219e2f6309a4a7d4e19e4b2fd4904a0826633fa9c44c23e0c23f6ad0f535adc63cd670ba1a61a50462a3b3c8e40a4a9ad4a160497444841186a0c426165)
(k 7 16 0x40a38e2810900442152054a212319d9aa535885642faeae51c2360ce45a3c9c45aa502a98c6421315c26010a8497c2c3438a956485215651c39099f442b1848b42d941f2088ecac21c42a2b854e246136e3d))
(br 102
(br 202
(k 5 11 0x488ba3f49411e9651d6e23054723b04476964a0e4464a490d)
(br 214
(k 6 14 0x980e998f42b1e11913293d6e124892c710e8542438a5872f27a2e2780c10a49f47c65410b1e476094f823539cf42b708d697d8169f3297e8397911872150b2102c1211a925)
(k 8 16 0x1e2b24d02a13224fa840b6520d054e4ab7073560fb02a790192824724983668683ae70de202cf39e0e9dafa87887c41d1e9027d04afacf80959198f44f0be717054390a9988c73aa52cf64471018e43acd0e43a3f1988c5e9a19824130b11a48682a1d1c88c2580c5cf6dc3b1e412820b08a9c3702d9c112c82c461a720b826163d53b885d0d1525ad1c63f64f8f8ba8340b8c3f9a13f06e71754876a9911428e4b3392adc8d3c90815258b5e51e2f0d3ff1f5)))
(k 5 8 0x7e444941297dcf5a2e04eb4c2cea506e2a1f21))))
(k 8 15 0x3917b449c5d4b7202e1ab667328023f4090225d14687e4f33b9cd3090a5b2943b252dd58339296d4a1a411d8b6161f213dc8392e984fa6884878b2bb906b521d0b9a1c42a46850ebb80d0b1280dd131c22a7059f98dee0b56cd85aa28589eaddc2d896e42f9a3e01500ac83e4353eb7770ee1ad604c35943f2d9041ea63616701ea0e88c1f2b90d77a504685150080f59b1f2195)))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  obtain ⟨hcl0, hcl1, hcl2, hcl3⟩ := closedAll
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  ·
    let fixed : List (Nat × Bool) := [(101, true), (171, false), (143, false), (122, false), (128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x30001100000020000000000000000000000000, 0x8000049c00e04000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact hcl0)
  ·
    let fixed : List (Nat × Bool) := [(157, true), (101, false), (171, false), (143, false), (122, false), (128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x2030001100000000000000000000000000000000, 0x8000049c00e04000020000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact hcl1)
  ·
    let fixed : List (Nat × Bool) := [(94, true), (157, false), (101, false), (171, false), (143, false), (122, false), (128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x30001100000000400000000000000000000000, 0x8002049c00e04000020000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact hcl2)
  ·
    let fixed : List (Nat × Bool) := [(87, true), (94, false), (157, false), (101, false), (171, false), (143, false), (122, false), (128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x30001100000000008000000000000000000000, 0x8002049c00e04000020400000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact hcl3)

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2.result
